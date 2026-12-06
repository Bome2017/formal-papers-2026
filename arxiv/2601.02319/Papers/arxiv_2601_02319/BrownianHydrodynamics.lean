module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumyabrata Saha, Sandeep Jangid, Thibaut
   Arnoulx de Pirey, Juliane U. Klamser, Tridib Sadhu, "A bottom-up approach to fluctuating
   hydrodynamics: Coarse-graining of stochastic lattice gases and the Dean-Kawasaki equation",
   arXiv:2601.02319 (v1), https://arxiv.org/abs/2601.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02319.DeanKawasaki
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2601_02319.CoarseGraining
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Coarse-Grained Brownian Hydrodynamics, Hard Rods, and WCA Virial (`arXiv:2601.02319v1`)

This module formalizes the coarse-grained Dean–Kawasaki hydrodynamic action, virial pressure
equation of state, hard-rod (Tonks gas) specialization, and Weeks–Chandler–Andersen (WCA)
virial specialization from Sections 3 and 4.2 of Saha, Jangid, Arnoulx de Pirey, Klamser, and
Sadhu (`arXiv:2601.02319v1`).

## Main declarations

- **Virial pressure & Einstein–Smoluchowski rescaling** (`virialPressure`,
  `einsteinSmoluchowski_stress_eq_pressure`, `hasDerivAt_virialPressure`,
  `brownianDiffusivity`, `brownianDiffusivity_virialPressure`, `brownianMobility`,
  `deanKawasakiHydroHamiltonian`, `deanKawasaki_coarseGrained_action`,
  `deanKawasakiHydroHamiltonian_eq`, `brownian_fdr_pressure_compressibility`): coarse-grained
  diffusivity `D(ρ) = β P'(ρ)` and collective mobility `σ(ρ) = 2 ρ`.
- **Hard-rod (Tonks gas) specialization** (`hardRodPotential`, `tonksBetaPressure`,
  `hasDerivAt_tonksBetaPressure`, `tonksDiffusivity_eq`, `tonksDiffusivity_eq_of_ne_zero`).
- **WCA virial specialization** (`wcaPotential`, `wcaPotential_zero`, `wcaPotential_eq_coe`,
  `wcaPotential_even`, `wcaPotential_eq_zero_of_le`, `wcaPotential_nonneg`,
  `wcaPotential_toReal_even`, `differentiableAt_wcaPotential_toReal`,
  `wca_empirical_microDKHamiltonian_eq_irvingKirkwood`, `wcaVirialPressure`,
  `hasDerivAt_wcaVirialPressure`, `wcaDiffusivity_eq`).

## Source correspondence (`manuscript.tex`, `arXiv:2601.02319v1`)

- Section 1, Table 1 (`tab:trans_params`): Brownian hard rods and short-range interacting
  Brownian particles.
- Section 3 (`sec:continuum`): `eq:brownian_path_int`, `eq:action_hydro_DK1`, `eq:brownian_fhd`,
  and `eq:HardRod_pot`.
- Section 4.2: `eq:WCA_pot` and three-term virial pressure/diffusivity.

## Axioms

All results are proved unconditionally using only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2601_02319

open MeasureTheory Filter Topology

private lemma hasCompactSupport_deriv_of_hasCompactSupport' {f : ℝ → ℝ}
    (hf_supp : HasCompactSupport f) :
    HasCompactSupport (deriv f) :=
  HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact support_deriv_subset

private lemma hasCompactSupport_eventually_eq_zero_atBot' {f : ℝ → ℝ}
    (hf_supp : HasCompactSupport f) :
    f =ᶠ[Filter.atBot] 0 := by
  obtain ⟨B, hB⟩ := hf_supp.isCompact.bddBelow
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨Set.Iio B, Filter.Iio_mem_atBot B, fun x hx ↦ ?_⟩
  by_cases hmem : x ∈ tsupport f
  · exact absurd (hB hmem) (not_le.mpr hx)
  · exact image_eq_zero_of_notMem_tsupport hmem

private lemma hasCompactSupport_eventually_eq_zero_atTop' {f : ℝ → ℝ}
    (hf_supp : HasCompactSupport f) :
    f =ᶠ[Filter.atTop] 0 := by
  obtain ⟨B, hB⟩ := hf_supp.isCompact.bddAbove
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨Set.Ioi B, Filter.Ioi_mem_atTop B, fun x hx ↦ ?_⟩
  by_cases hmem : x ∈ tsupport f
  · exact absurd (hB hmem) (not_le.mpr hx)
  · exact image_eq_zero_of_notMem_tsupport hmem

private lemma hasCompactSupport_sq' {f : ℝ → ℝ} (hf_supp : HasCompactSupport f) :
    HasCompactSupport (f ^ 2) := by
  have hfun : f ^ 2 = f * f := sq f
  rw [hfun]
  exact hf_supp.mul_right

/-! ### 1. Diffusive Rescaling and Einstein–Smoluchowski Relation -/

/-- Equilibrium virial equation of state for the pressure:
`P(ρ) = β⁻¹ (ρ - (β / 2) ∫ Y V'(Y) ρ^{(2)}[ρ](Y) dY)`. -/
@[expose] def virialPressure (β : ℝ) (V : ℝ → ℝ) (rho2 : ℝ → ℝ → ℝ) (ρ : ℝ) : ℝ :=
  β⁻¹ * (ρ - (β / 2) * ∫ Y : ℝ, Y * deriv V Y * rho2 ρ Y)

/-- Unapplied definition of `virialPressure`. -/
theorem virialPressure_def (β : ℝ) (V : ℝ → ℝ) (rho2 : ℝ → ℝ → ℝ) :
    virialPressure β V rho2 =
      fun ρ ↦ β⁻¹ * (ρ - (β / 2) * ∫ Y : ℝ, Y * deriv V Y * rho2 ρ Y) :=
  rfl

/-- Evaluation of `virialPressure`. -/
@[simp]
theorem virialPressure_apply (β : ℝ) (V : ℝ → ℝ) (rho2 : ℝ → ℝ → ℝ) (ρ : ℝ) :
    virialPressure β V rho2 ρ =
      β⁻¹ * (ρ - (β / 2) * ∫ Y : ℝ, Y * deriv V Y * rho2 ρ Y) :=
  rfl

/-- Under the Einstein–Smoluchowski relation `D_0 = μ / β`, the rescaled homogeneous stress
potential equals `β P(ρ)` for the density-dependent pair correlation `ρ^{(2)}[ρ](Y)`. -/
theorem einsteinSmoluchowski_stress_eq_pressure {D0 μ β ρ : ℝ} {V : ℝ → ℝ}
    {rho2 : ℝ → ℝ → ℝ}
    (hES : D0 = μ / β) (hD0 : D0 ≠ 0) (hβ : β ≠ 0) :
    D0⁻¹ * (D0 * ρ - (μ / 2) * ∫ Y : ℝ, deriv V Y * Y * ∫ _lam in (0 : ℝ)..1, rho2 ρ Y) =
      β * virialPressure β V rho2 ρ := by
  have hint_eq :
      (∫ Y : ℝ, deriv V Y * Y * ∫ _lam in (0 : ℝ)..1, rho2 ρ Y) =
        ∫ Y : ℝ, Y * deriv V Y * rho2 ρ Y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y ↦ ?_)
    simp [mul_comm]
  rw [hint_eq, virialPressure_apply, hES]
  field_simp [hD0, hβ, show μ ≠ 0 by intro hμ; rw [hμ, zero_div] at hES; exact hD0 hES]

/-- Differentiability of the density-dependent virial equation of state `P(ρ)` with respect to
density `ρ`, yielding `P'(ρ) = β⁻¹ (1 - (β / 2) ∫ Y V'(Y) ∂_ρ ρ^{(2)}[ρ](Y) dY)`. -/
theorem hasDerivAt_virialPressure {β ρ₀ δ : ℝ} {V : ℝ → ℝ}
    {rho2 drho2 : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} (hδ : 0 < δ)
    (h_meas : ∀ ρ ∈ Metric.ball ρ₀ δ,
      AEStronglyMeasurable (fun Y : ℝ ↦ Y * deriv V Y * rho2 ρ Y) volume)
    (h_int : Integrable (fun Y : ℝ ↦ Y * deriv V Y * rho2 ρ₀ Y))
    (h_meas' : AEStronglyMeasurable (fun Y : ℝ ↦ Y * deriv V Y * drho2 ρ₀ Y) volume)
    (h_bound : ∀ᵐ Y : ℝ, ∀ ρ ∈ Metric.ball ρ₀ δ,
      ‖Y * deriv V Y * drho2 ρ Y‖ ≤ bound Y)
    (h_int_bound : Integrable bound)
    (h_deriv : ∀ᵐ Y : ℝ, ∀ ρ ∈ Metric.ball ρ₀ δ,
      HasDerivAt (fun r ↦ rho2 r Y) (drho2 ρ Y) ρ) :
    HasDerivAt (virialPressure β V rho2)
      (β⁻¹ * (1 - (β / 2) * ∫ Y : ℝ, Y * deriv V Y * drho2 ρ₀ Y)) ρ₀ := by
  have hI : HasDerivAt (fun ρ : ℝ ↦ ∫ Y : ℝ, Y * deriv V Y * rho2 ρ Y)
      (∫ Y : ℝ, Y * deriv V Y * drho2 ρ₀ Y) ρ₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds ρ₀ hδ)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds ρ₀ hδ) h_meas)
      h_int h_meas' h_bound h_int_bound ?_).2
    filter_upwards [h_deriv] with Y hY ρ hρ
    exact (hY ρ hρ).const_mul (Y * deriv V Y)
  rw [virialPressure_def]
  exact ((hasDerivAt_id ρ₀).sub (hI.const_mul (β / 2))).const_mul β⁻¹

/-- Macroscopic diffusivity `D(ρ) = β P'(ρ)` for interacting Brownian particles. -/
@[expose] def brownianDiffusivity (β : ℝ) (P : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  β * deriv P ρ

/-- Unapplied definition of `brownianDiffusivity`. -/
theorem brownianDiffusivity_def (β : ℝ) (P : ℝ → ℝ) :
    brownianDiffusivity β P = fun ρ ↦ β * deriv P ρ := rfl

/-- Evaluation of `brownianDiffusivity`. -/
@[simp] theorem brownianDiffusivity_apply (β : ℝ) (P : ℝ → ℝ) (ρ : ℝ) :
    brownianDiffusivity β P ρ = β * deriv P ρ := rfl

/-- Macroscopic diffusivity `D(ρ) = β P'(ρ)` evaluated for the density-dependent virial equation
of state `virialPressure β V rho2` (`β ≠ 0`). -/
theorem brownianDiffusivity_virialPressure {β ρ₀ δ : ℝ} (hβ : β ≠ 0) {V : ℝ → ℝ}
    {rho2 drho2 : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} (hδ : 0 < δ)
    (h_meas : ∀ ρ ∈ Metric.ball ρ₀ δ,
      AEStronglyMeasurable (fun Y : ℝ ↦ Y * deriv V Y * rho2 ρ Y) volume)
    (h_int : Integrable (fun Y : ℝ ↦ Y * deriv V Y * rho2 ρ₀ Y))
    (h_meas' : AEStronglyMeasurable (fun Y : ℝ ↦ Y * deriv V Y * drho2 ρ₀ Y) volume)
    (h_bound : ∀ᵐ Y : ℝ, ∀ ρ ∈ Metric.ball ρ₀ δ,
      ‖Y * deriv V Y * drho2 ρ Y‖ ≤ bound Y)
    (h_int_bound : Integrable bound)
    (h_deriv : ∀ᵐ Y : ℝ, ∀ ρ ∈ Metric.ball ρ₀ δ,
      HasDerivAt (fun r ↦ rho2 r Y) (drho2 ρ Y) ρ) :
    brownianDiffusivity β (virialPressure β V rho2) ρ₀ =
      1 - (β / 2) * ∫ Y : ℝ, Y * deriv V Y * drho2 ρ₀ Y := by
  have hd := (hasDerivAt_virialPressure (β := β) hδ h_meas h_int h_meas'
    h_bound h_int_bound h_deriv).deriv
  rw [brownianDiffusivity, hd]
  field_simp [hβ]

/-- Macroscopic collective mobility `σ(ρ) = 2 ρ` for interacting Brownian particles. -/
@[expose] def brownianMobility (ρ : ℝ) : ℝ :=
  2 * ρ

/-- Unapplied definition of `brownianMobility`. -/
theorem brownianMobility_def : brownianMobility = fun ρ ↦ 2 * ρ := rfl

/-- Evaluation of `brownianMobility`. -/
@[simp] theorem brownianMobility_apply (ρ : ℝ) :
    brownianMobility ρ = 2 * ρ := rfl

/-- Coarse-grained fluctuating hydrodynamic Hamiltonian `H[ρ, ρ̂]` with diffusivity `D(ρ) = β P'(ρ)`
and mobility `σ(ρ) = 2 ρ`. -/
@[expose] def deanKawasakiHydroHamiltonian (β : ℝ) (P ρHat ρ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, deriv ρHat x *
    ((brownianMobility (ρ x) / 2) * deriv ρHat x - brownianDiffusivity β P (ρ x) * deriv ρ x)

/-- Unapplied definition of `deanKawasakiHydroHamiltonian`. -/
theorem deanKawasakiHydroHamiltonian_def (β : ℝ) (P : ℝ → ℝ) :
    deanKawasakiHydroHamiltonian β P = fun ρHat ρ ↦ ∫ x : ℝ, deriv ρHat x *
      ((brownianMobility (ρ x) / 2) * deriv ρHat x - brownianDiffusivity β P (ρ x) * deriv ρ x) :=
  rfl

/-- Integration by parts in the coarse-grained Dean–Kawasaki action, converting
`-∂_x^2 ρ̂ · (β P(ρ))` into `β P'(ρ) ∂_x ρ̂ ∂_x ρ`. -/
theorem deanKawasaki_coarseGrained_action {β : ℝ} {P ρHat ρ dtρ : ℝ → ℝ}
    (hP : ContDiff ℝ 1 P) (hρHat : ContDiff ℝ 2 ρHat) (hρHat_supp : HasCompactSupport ρHat)
    (hρ : ContDiff ℝ 1 ρ) (hdtρ : Integrable (fun x : ℝ ↦ ρHat x * dtρ x)) :
    ∫ x : ℝ, (ρHat x * dtρ x - deriv (deriv ρHat) x * (β * P (ρ x)) -
        (deriv ρHat x) ^ 2 * ρ x) =
      ∫ x : ℝ, (ρHat x * dtρ x + (β * deriv P (ρ x)) * deriv ρHat x * deriv ρ x -
        ρ x * (deriv ρHat x) ^ 2) := by
  have hd_ϱHat : ContDiff ℝ 1 (deriv ρHat) := hρHat.deriv'
  have hsupp_d1 : HasCompactSupport (deriv ρHat) :=
    hasCompactSupport_deriv_of_hasCompactSupport' hρHat_supp
  have hsupp_d2 : HasCompactSupport (deriv (deriv ρHat)) :=
    hasCompactSupport_deriv_of_hasCompactSupport' hsupp_d1
  have hsupp_prod : HasCompactSupport (deriv ρHat * fun x : ℝ ↦ β * P (ρ x)) :=
    hsupp_d1.mul_right
  have hcont_P : Continuous P := hP.continuous
  have hcont_dP : Continuous (deriv P) := hP.continuous_deriv le_rfl
  have hcont_ρ : Continuous ρ := hρ.continuous
  have hcont_dρ : Continuous (deriv ρ) := hρ.continuous_deriv le_rfl
  have hcont_d1 : Continuous (deriv ρHat) := hd_ϱHat.continuous
  have hcont_d2 : Continuous (deriv (deriv ρHat)) := hd_ϱHat.continuous_deriv le_rfl
  have hint_P : Integrable (fun x : ℝ ↦ deriv (deriv ρHat) x * (β * P (ρ x))) :=
    (by fun_prop : Continuous fun x : ℝ ↦ deriv (deriv ρHat) x * (β * P (ρ x)))
      |>.integrable_of_hasCompactSupport hsupp_d2.mul_right
  have hint_dP : Integrable (fun x : ℝ ↦ deriv ρHat x * (β * (deriv P (ρ x) * deriv ρ x))) :=
    (by fun_prop : Continuous fun x : ℝ ↦ deriv ρHat x * (β * (deriv P (ρ x) * deriv ρ x)))
      |>.integrable_of_hasCompactSupport hsupp_d1.mul_right
  have hint_mob : Integrable (fun x : ℝ ↦ (deriv ρHat x) ^ 2 * ρ x) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (deriv ρHat x) ^ 2 * ρ x)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_sq' hsupp_d1).mul_right
  have hibp := MeasureTheory.integral_deriv_mul_eq_sub
    (u := deriv ρHat) (v := fun x : ℝ ↦ β * P (ρ x))
    (u' := deriv (deriv ρHat)) (v' := fun x : ℝ ↦ β * (deriv P (ρ x) * deriv ρ x))
    (fun x _ ↦ (hd_ϱHat.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦
      (((hP.differentiable one_ne_zero (ρ x)).hasDerivAt.comp x
        (hρ.differentiable one_ne_zero x).hasDerivAt)).const_mul β)
    (by
      have hfun : deriv (deriv ρHat) * (fun x : ℝ ↦ β * P (ρ x)) +
          deriv ρHat * (fun x : ℝ ↦ β * (deriv P (ρ x) * deriv ρ x)) =
          fun x : ℝ ↦ deriv (deriv ρHat) x * (β * P (ρ x)) +
            deriv ρHat x * (β * (deriv P (ρ x) * deriv ρ x)) := rfl
      rw [hfun]
      exact hint_P.add hint_dP)
    (tendsto_nhds_of_eventually_eq (hasCompactSupport_eventually_eq_zero_atBot' hsupp_prod))
    (tendsto_nhds_of_eventually_eq (hasCompactSupport_eventually_eq_zero_atTop' hsupp_prod))
  rw [integral_add hint_P hint_dP, sub_self] at hibp
  have hibp_rearr :
      -(∫ x : ℝ, deriv (deriv ρHat) x * (β * P (ρ x))) =
        ∫ x : ℝ, (β * deriv P (ρ x)) * deriv ρHat x * deriv ρ x := by
    have hmul : (fun x : ℝ ↦ deriv ρHat x * (β * (deriv P (ρ x) * deriv ρ x))) =
        fun x : ℝ ↦ (β * deriv P (ρ x)) * deriv ρHat x * deriv ρ x := by
      ext x
      ring
    rw [hmul] at hibp
    linarith
  have hint12 : Integrable (fun x : ℝ ↦ ρHat x * dtρ x - deriv (deriv ρHat) x * (β * P (ρ x))) :=
    hdtρ.sub hint_P
  have hint_rhs1 :
      Integrable (fun x : ℝ ↦ ρHat x * dtρ x + β * deriv P (ρ x) * deriv ρHat x * deriv ρ x) := by
    have heq : (fun x : ℝ ↦ deriv ρHat x * (β * (deriv P (ρ x) * deriv ρ x))) =
        fun x : ℝ ↦ β * deriv P (ρ x) * deriv ρHat x * deriv ρ x := by
      ext x
      ring
    exact hdtρ.add (heq ▸ hint_dP)
  have hint_rhs2 : Integrable (fun x : ℝ ↦ ρ x * deriv ρHat x ^ 2) := by
    have heq : (fun x : ℝ ↦ deriv ρHat x ^ 2 * ρ x) = fun x : ℝ ↦ ρ x * deriv ρHat x ^ 2 := by
      ext x
      ring
    exact heq ▸ hint_mob
  rw [integral_sub hint12 hint_mob, integral_sub hdtρ hint_P, integral_sub hint_rhs1 hint_rhs2,
    integral_add hdtρ (by
      have heq : (fun x : ℝ ↦ deriv ρHat x * (β * (deriv P (ρ x) * deriv ρ x))) =
          fun x : ℝ ↦ β * deriv P (ρ x) * deriv ρHat x * deriv ρ x := by
        ext x
        ring
      exact heq ▸ hint_dP)]
  have hmob_eq :
      ∫ x : ℝ, ρ x * (deriv ρHat x) ^ 2 = ∫ x : ℝ, (deriv ρHat x) ^ 2 * ρ x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hmob_eq]
  linarith

/-- Expresses the spatial action integrand in terms of `deanKawasakiHydroHamiltonian`. -/
theorem deanKawasakiHydroHamiltonian_eq (β : ℝ) (P ρHat ρ : ℝ → ℝ) :
    deanKawasakiHydroHamiltonian β P ρHat ρ =
      ∫ x : ℝ, (ρ x * (deriv ρHat x) ^ 2 - (β * deriv P (ρ x)) * deriv ρHat x * deriv ρ x) := by
  rw [deanKawasakiHydroHamiltonian_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [brownianMobility_apply, brownianDiffusivity_apply]
  ring

/-- Fluctuation–dissipation, pressure, and isothermal compressibility relations for Brownian
hydrodynamics (`brownianDiffusivity` and `brownianMobility`) for `ρ ≠ 0`, `κ ≠ 0`. -/
theorem brownian_fdr_pressure_compressibility {f'' : ℝ → ℝ} (P : ℝ → ℝ) {ρ β κ : ℝ}
    (hρ : ρ ≠ 0) (hκ : κ ≠ 0)
    (hfdr : 2 * brownianDiffusivity β P ρ = brownianMobility ρ * f'' ρ)
    (hκ_eq : f'' ρ = β * (ρ ^ 2)⁻¹ * κ⁻¹) :
    2 * brownianDiffusivity β P ρ = β * ρ⁻¹ * brownianMobility ρ * deriv P ρ ∧
      2 * ρ ^ 2 * κ * brownianDiffusivity β P ρ = β * brownianMobility ρ := by
  refine ⟨?_, ?_⟩
  · rw [brownianDiffusivity_apply, brownianMobility_apply]
    field_simp [hρ]
  · have hP : f'' ρ = β * ρ⁻¹ * deriv P ρ := by
      have h1 : 2 * (β * deriv P ρ) = (2 * ρ) * f'' ρ := by
        simpa [brownianDiffusivity_apply, brownianMobility_apply] using hfdr
      have h2 : f'' ρ = ρ⁻¹ * (β * deriv P ρ) := by
        calc
          f'' ρ = ρ⁻¹ * (ρ * f'' ρ) := by field_simp [hρ]
          _ = ρ⁻¹ * (β * deriv P ρ) := by congr 1; linarith
      rw [h2]
      ring
    exact (diffusivity_pressure_compressibility hρ hκ hfdr hP hκ_eq 0 0).2.1

/-! ### 2. Hard-Rod (Tonks Gas) and WCA Virial Specializations -/

/-- Hard-rod pair interaction potential of rod length `a`. -/
def hardRodPotential (a r : ℝ) : EReal :=
  if |r| < a then ⊤ else 0

/-- Unapplied definition of `hardRodPotential`. -/
theorem hardRodPotential_def (a : ℝ) :
    hardRodPotential a = fun r ↦ if |r| < a then ⊤ else 0 := by
  unfold hardRodPotential
  rfl

/-- Symmetry of the hard-rod potential under reflection `r ↦ -r`. -/
theorem hardRodPotential_even (a r : ℝ) :
    hardRodPotential a (-r) = hardRodPotential a r := by
  simp [hardRodPotential, abs_neg]

/-- Vanishing of the hard-rod potential outside the core `|r| ≥ a`. -/
theorem hardRodPotential_eq_zero_of_le {a r : ℝ} (hr : a ≤ |r|) :
    hardRodPotential a r = 0 := by
  simp [hardRodPotential, not_lt.mpr hr]

/-- Reduced thermodynamic pressure `β P(ρ) = ρ / (1 - a ρ)` of 1D Brownian hard rods of length `a`
(Tonks equation of state). -/
@[expose] def tonksBetaPressure (a ρ : ℝ) : ℝ :=
  ρ / (1 - a * ρ)

/-- Unapplied definition of `tonksBetaPressure`. -/
theorem tonksBetaPressure_def (a : ℝ) :
    tonksBetaPressure a = fun ρ ↦ ρ / (1 - a * ρ) :=
  rfl

/-- Evaluation of `tonksBetaPressure`. -/
@[simp]
theorem tonksBetaPressure_apply (a ρ : ℝ) :
    tonksBetaPressure a ρ = ρ / (1 - a * ρ) :=
  rfl

/-- Derivative of the Tonks hard-rod reduced pressure:
`(d/dρ)(ρ / (1 - a ρ)) = 1 / (1 - a ρ)^2` for `1 - a ρ ≠ 0`. -/
theorem hasDerivAt_tonksBetaPressure {a ρ : ℝ} (hρ : 1 - a * ρ ≠ 0) :
    HasDerivAt (tonksBetaPressure a) (1 / (1 - a * ρ) ^ 2) ρ := by
  have hd_num : HasDerivAt (fun r : ℝ ↦ r) 1 ρ := hasDerivAt_id ρ
  have hd_den : HasDerivAt (fun r : ℝ ↦ 1 - a * r) (-a) ρ := by
    simpa using ((hasDerivAt_id ρ).const_mul a).const_sub 1
  exact (hd_num.div hd_den hρ).congr_deriv (by field_simp [hρ]; ring)

/-- Diffusivity `D(ρ) = 1 / (1 - a ρ)^2` of Brownian hard rods of length `a` at `β = 1`. -/
theorem tonksDiffusivity_eq {a ρ : ℝ} (hρ : 1 - a * ρ ≠ 0) :
    brownianDiffusivity 1 (tonksBetaPressure a) ρ = 1 / (1 - a * ρ) ^ 2 := by
  rw [brownianDiffusivity_apply, (hasDerivAt_tonksBetaPressure hρ).deriv, one_mul]

/-- Diffusivity `D(ρ) = β P'(ρ) = 1 / (1 - a ρ)^2` of Brownian hard rods of length `a` for any
inverse temperature `β ≠ 0` with `P(ρ) = β⁻¹ (ρ / (1 - a ρ))`. -/
theorem tonksDiffusivity_eq_of_ne_zero {β a ρ : ℝ} (hβ : β ≠ 0) (hρ : 1 - a * ρ ≠ 0) :
    brownianDiffusivity β (fun r ↦ β⁻¹ * tonksBetaPressure a r) ρ = 1 / (1 - a * ρ) ^ 2 := by
  have hd := (hasDerivAt_tonksBetaPressure hρ).const_mul β⁻¹
  rw [brownianDiffusivity_apply, hd.deriv]
  field_simp [hβ]

/-- Weeks–Chandler–Andersen (WCA) truncated repulsive Lennard-Jones potential in `EReal`:
returns `⊤` at `r = 0` inside the cutoff `0 < a`, `4ε[(a/r)^12 - (a/r)^6] + ε` for
`0 < |r| < 2^{1/6} a`, and `0` for `|r| ≥ 2^{1/6} a`. -/
def wcaPotential (ε a r : ℝ) : EReal :=
  if |r| < (2 : ℝ) ^ ((1 : ℝ) / 6) * a then
    if r = 0 then ⊤
    else ((4 * ε * ((a / r) ^ 12 - (a / r) ^ 6) + ε : ℝ) : EReal)
  else
    0

/-- Unapplied definition of `wcaPotential`. -/
theorem wcaPotential_def (ε a : ℝ) :
    wcaPotential ε a = fun r ↦
      if |r| < (2 : ℝ) ^ ((1 : ℝ) / 6) * a then
        if r = 0 then ⊤
        else ((4 * ε * ((a / r) ^ 12 - (a / r) ^ 6) + ε : ℝ) : EReal)
      else 0 := by
  unfold wcaPotential
  rfl

/-- Evaluation of `wcaPotential` at `r = 0` inside the cutoff `0 < a`. -/
theorem wcaPotential_zero {a : ℝ} (ha : 0 < a) (ε : ℝ) :
    wcaPotential ε a 0 = ⊤ := by
  have hpos : |(0 : ℝ)| < (2 : ℝ) ^ ((1 : ℝ) / 6) * a := by rw [abs_zero]; positivity
  simp only [wcaPotential, hpos, ↓reduceIte]

/-- Evaluation of `wcaPotential` for `r ≠ 0` inside the cutoff `|r| < 2^{1/6} a`. -/
theorem wcaPotential_eq_coe {ε a r : ℝ} (hr0 : r ≠ 0)
    (hr : |r| < (2 : ℝ) ^ ((1 : ℝ) / 6) * a) :
    wcaPotential ε a r = ((4 * ε * ((a / r) ^ 12 - (a / r) ^ 6) + ε : ℝ) : EReal) := by
  simp only [wcaPotential, hr, hr0, ↓reduceIte]

/-- Symmetry of the WCA potential under reflection `r ↦ -r`. -/
theorem wcaPotential_even (ε a r : ℝ) :
    wcaPotential ε a (-r) = wcaPotential ε a r := by
  have h12 : (a / -r) ^ 12 = (a / r) ^ 12 := by
    rw [div_neg, Even.neg_pow (by decide)]
  have h6 : (a / -r) ^ 6 = (a / r) ^ 6 := by
    rw [div_neg, Even.neg_pow (by decide)]
  simp [wcaPotential, abs_neg, neg_eq_zero, h12, h6]

/-- Vanishing of the WCA potential beyond the cutoff `|r| ≥ 2^{1/6} a`. -/
theorem wcaPotential_eq_zero_of_le {ε a r : ℝ} (hr : (2 : ℝ) ^ ((1 : ℝ) / 6) * a ≤ |r|) :
    wcaPotential ε a r = 0 := by
  rw [wcaPotential, ite_eq_right_iff]
  intro hlt
  exact absurd hr (not_le.mpr hlt)

/-- Non-negativity of the WCA repulsive potential for `0 ≤ ε` (`0 ≤ wcaPotential ε a r` in
`EReal`, including `⊤` at `r = 0`). -/
theorem wcaPotential_nonneg {ε : ℝ} (hε : 0 ≤ ε) (a r : ℝ) :
    (0 : EReal) ≤ wcaPotential ε a r := by
  rw [wcaPotential]
  split_ifs
  · exact le_top
  · have hid : 4 * ε * ((a / r) ^ 12 - (a / r) ^ 6) + ε =
        ε * (2 * (a / r) ^ 6 - 1) ^ 2 := by ring
    rw [hid]
    exact EReal.coe_nonneg.mpr (mul_nonneg hε (sq_nonneg _))
  · exact le_rfl

/-- Symmetry of the real-valued WCA potential `(wcaPotential ε a r).toReal` under reflection
`r ↦ -r`. -/
theorem wcaPotential_toReal_even (ε a r : ℝ) :
    (wcaPotential ε a (-r)).toReal = (wcaPotential ε a r).toReal := by
  rw [wcaPotential_even]

private lemma wca_hasDerivAt_core (ε a r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 4 * ε * ((a / t) ^ 12 - (a / t) ^ 6) + ε)
      (4 * ε * (12 * (a / r) ^ 11 * (-a / r ^ 2) - 6 * (a / r) ^ 5 * (-a / r ^ 2))) r := by
  have hinv : HasDerivAt (fun t : ℝ ↦ a / t) (-a / r ^ 2) r := by
    have hd := (hasDerivAt_inv hr).const_mul a
    simpa [div_eq_mul_inv, neg_div] using hd
  have h12 : HasDerivAt (fun t : ℝ ↦ (a / t) ^ 12) (12 * (a / r) ^ 11 * (-a / r ^ 2)) r := by
    convert hinv.pow 12
  have h6 : HasDerivAt (fun t : ℝ ↦ (a / t) ^ 6) (6 * (a / r) ^ 5 * (-a / r ^ 2)) r := by
    convert hinv.pow 6
  exact (((h12.sub h6).const_mul (4 * ε)).add_const ε)

private lemma differentiableAt_wcaPotential_toReal_pos (ε a : ℝ) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (fun t : ℝ ↦ (wcaPotential ε a t).toReal) r := by
  by_cases ha : a ≤ 0
  · have hzero : (fun t : ℝ ↦ (wcaPotential ε a t).toReal) = fun _ ↦ 0 := by
      ext t
      have hc : (2 : ℝ) ^ ((1 : ℝ) / 6) * a ≤ |t| :=
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) ha).trans (abs_nonneg t)
      rw [wcaPotential_eq_zero_of_le hc, EReal.toReal_zero]
    rw [hzero]
    exact differentiableAt_const 0
  · have ha_pos : 0 < a := lt_of_not_ge ha
    let c : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 6) * a
    have hc_pos : 0 < c := by positivity
    let f : ℝ → ℝ := fun t ↦ 4 * ε * ((a / t) ^ 12 - (a / t) ^ 6) + ε
    rcases lt_trichotomy r c with hlt | rfl | hgt
    · have hf_eq : (fun t : ℝ ↦ (wcaPotential ε a t).toReal) =ᶠ[𝓝 r] f := by
        filter_upwards [Ioo_mem_nhds hr hlt] with t ht
        rw [wcaPotential_eq_coe ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2), EReal.toReal_coe]
      exact (wca_hasDerivAt_core ε a r hr.ne').differentiableAt.congr_of_eventuallyEq hf_eq
    · have hpow6 : c ^ 6 = 2 * a ^ 6 := by
        dsimp [c]
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 6)) 6,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have ha6 : (a / c) ^ 6 = 1 / 2 := by
        rw [div_pow, hpow6]
        have ha_ne : a ^ 6 ≠ 0 := pow_ne_zero 6 ha_pos.ne'
        field_simp [ha_ne]
      have ha11_sub :
          12 * (a / c) ^ 11 * (-a / c ^ 2) - 6 * (a / c) ^ 5 * (-a / c ^ 2) = 0 := by
        have hcalc :
            12 * (a / c) ^ 11 * (-a / c ^ 2) - 6 * (a / c) ^ 5 * (-a / c ^ 2) =
              6 * (a / c) ^ 5 * (-a / c ^ 2) * (2 * (a / c) ^ 6 - 1) := by ring
        rw [hcalc, ha6]
        norm_num
      have hf_at_c : f c = 0 := by
        dsimp [f]
        have h12 : (a / c) ^ 12 = (a / c) ^ 6 * (a / c) ^ 6 := by ring
        rw [h12, ha6]
        ring
      have hdf_c : HasDerivAt f 0 c := by
        have hd := wca_hasDerivAt_core ε a c hr.ne'
        rwa [ha11_sub, mul_zero] at hd
      have hleft :
          HasDerivWithinAt (fun t : ℝ ↦ (wcaPotential ε a t).toReal) 0 (Set.Iic c) c := by
        refine hdf_c.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · have hmem : Set.Iic c ∩ Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Iic c] c :=
            inter_mem_nhdsWithin (Set.Iic c) (Ioi_mem_nhds hr)
          filter_upwards [hmem] with t ht
          rcases eq_or_lt_of_le ht.1 with rfl | htc
          · rw [wcaPotential_eq_zero_of_le (by rw [abs_of_pos hr]), EReal.toReal_zero, hf_at_c]
          · rw [wcaPotential_eq_coe ht.2.ne' (by rw [abs_of_pos ht.2]; exact htc),
              EReal.toReal_coe]
        · rw [wcaPotential_eq_zero_of_le (by rw [abs_of_pos hr]), EReal.toReal_zero, hf_at_c]
      have hright :
          HasDerivWithinAt (fun t : ℝ ↦ (wcaPotential ε a t).toReal) 0 (Set.Ici c) c := by
        refine (hasDerivAt_const c (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have hle : c ≤ |t| := ht.trans (le_abs_self t)
          rw [wcaPotential_eq_zero_of_le hle, EReal.toReal_zero]
        · rw [wcaPotential_eq_zero_of_le (by rw [abs_of_pos hr]), EReal.toReal_zero]
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      exact hunion.differentiableAt
    · have h0_eq : (fun t : ℝ ↦ (wcaPotential ε a t).toReal) =ᶠ[𝓝 r] fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds hgt] with t ht
        have hle : c ≤ |t| := ht.le.trans (le_abs_self t)
        rw [wcaPotential_eq_zero_of_le hle, EReal.toReal_zero]
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq h0_eq

/-- Smoothness off the origin (`r ≠ 0`) of the real-valued WCA pair potential
`r ↦ (wcaPotential ε a r).toReal`, including `C¹` matching at the cutoff `|r| = 2^{1/6} a`. -/
theorem differentiableAt_wcaPotential_toReal (ε a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (fun t : ℝ ↦ (wcaPotential ε a t).toReal) r := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have hpos := differentiableAt_wcaPotential_toReal_pos ε a (neg_pos.mpr hlt)
    have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ (wcaPotential ε a (-t)).toReal) r :=
      hpos.comp r (hasDerivAt_neg r).differentiableAt
    have heven : (fun t : ℝ ↦ (wcaPotential ε a (-t)).toReal) =
        fun t : ℝ ↦ (wcaPotential ε a t).toReal := funext (wcaPotential_toReal_even ε a)
    rwa [heven] at hcomp
  · exact differentiableAt_wcaPotential_toReal_pos ε a hgt

/-- **Microscopic Dean–Kawasaki Hamiltonian in Irving–Kirkwood Form for the Singular WCA
Potential**: specialization of `empirical_microDKHamiltonian_eq_irvingKirkwood_potential` to the
real-valued WCA potential `r ↦ (wcaPotential ε a r).toReal` on any non-overlapping `N`-particle
configuration (`Function.Injective X`). -/
theorem wca_empirical_microDKHamiltonian_eq_irvingKirkwood (D0 μ ε a : ℝ)
    {ϱHat : ℝ → ℝ} (hϱHat : ContDiff ℝ 2 ϱHat)
    {N : ℕ} {X : Fin N → ℝ} (hX : Function.Injective X) :
    D0 * ∑ i : Fin N, (deriv ϱHat (X i)) ^ 2 +
        D0 * ∑ i : Fin N, deriv (deriv ϱHat) (X i) +
        ∑ i : Fin N, deriv ϱHat (X i) *
          langevinDetDrift μ (fun r ↦ (wcaPotential ε a r).toReal) X i =
      D0 * ∑ i : Fin N, (deriv ϱHat (X i)) ^ 2 +
        weakIrvingKirkwoodStressPairing D0 μ
          (fun r ↦ if r = 0 then 0 else deriv (fun t ↦ (wcaPotential ε a t).toReal) r)
          (empiricalMeasure X) (deriv ϱHat) :=
  empirical_microDKHamiltonian_eq_irvingKirkwood_potential D0 μ
    (fun _ hr ↦ differentiableAt_wcaPotential_toReal ε a hr)
    (wcaPotential_toReal_even ε a) hϱHat hX

/-- Three-term virial pressure expansion `P(ρ) = ρ + 1.01561 ρ^2 + 1.02977 ρ^3` for the WCA
Brownian gas at `β = 1, ε = 1, a = 1`. -/
@[expose] def wcaVirialPressure (ρ : ℝ) : ℝ :=
  ρ + 1.01561 * ρ ^ 2 + 1.02977 * ρ ^ 3

/-- Unapplied definition of `wcaVirialPressure`. -/
theorem wcaVirialPressure_def :
    wcaVirialPressure = fun ρ ↦ ρ + 1.01561 * ρ ^ 2 + 1.02977 * ρ ^ 3 :=
  rfl

/-- Evaluation of `wcaVirialPressure`. -/
@[simp]
theorem wcaVirialPressure_apply (ρ : ℝ) :
    wcaVirialPressure ρ = ρ + 1.01561 * ρ ^ 2 + 1.02977 * ρ ^ 3 :=
  rfl

/-- Virial diffusivity derivative `P'(ρ) = 1 + 2.03122 ρ + 3.08931 ρ^2` for the WCA Brownian
gas at `β = 1`. -/
theorem hasDerivAt_wcaVirialPressure (ρ : ℝ) :
    HasDerivAt wcaVirialPressure (1 + 2.03122 * ρ + 3.08931 * ρ ^ 2) ρ := by
  have hd1 : HasDerivAt (fun r : ℝ ↦ r) 1 ρ := hasDerivAt_id ρ
  have hd2 : HasDerivAt (fun r : ℝ ↦ 1.01561 * r ^ 2) (1.01561 * (2 * ρ ^ 1)) ρ := by
    simpa using (hasDerivAt_pow 2 ρ).const_mul (1.01561 : ℝ)
  have hd3 : HasDerivAt (fun r : ℝ ↦ 1.02977 * r ^ 3) (1.02977 * (3 * ρ ^ 2)) ρ := by
    simpa using (hasDerivAt_pow 3 ρ).const_mul (1.02977 : ℝ)
  exact ((hd1.add hd2).add hd3).congr_deriv (by norm_num [pow_one]; ring)

/-- Diffusivity `D(ρ) = 1 + 2.03122 ρ + 3.08931 ρ^2` of the WCA Brownian gas at `β = 1`. -/
theorem wcaDiffusivity_eq (ρ : ℝ) :
    brownianDiffusivity 1 wcaVirialPressure ρ = 1 + 2.03122 * ρ + 3.08931 * ρ ^ 2 := by
  rw [brownianDiffusivity_apply, (hasDerivAt_wcaVirialPressure ρ).deriv, one_mul]

end Papers.arxiv_2601_02319
