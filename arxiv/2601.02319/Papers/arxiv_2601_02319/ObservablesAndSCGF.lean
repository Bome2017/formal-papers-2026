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

public import Papers.arxiv_2601_02319.CoarseGraining
public import Papers.arxiv_2601_02319.LatticeExclusion
public import Papers.arxiv_2601_02319.MultipleExclusionEquilibrium
public import Papers.arxiv_2601_02319.PartialExclusionAndTable1
public import Papers.arxiv_2601_02319.DeanKawasaki
public import Papers.arxiv_2601_02319.BrownianHydrodynamics
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Macroscopic Current & Tracer Observables, Large-Deviation SCGF, and External Drift

This module formalizes Section 4 (`sec:numeric_verify`, `tab:variance_formulae`) and Section 5
(`sec:concl`) of Soumyabrata Saha, Sandeep Jangid, Thibaut Arnoulx de Pirey, Juliane U. Klamser,
and Tridib Sadhu (`arXiv:2601.02319v1`).

## Main declarations

- **Single-file current and tagged-particle variance coefficients** (`singleFileCurrentVarCoeff`,
  `singleFileTracerVarCoeff`, `ssdep_table2_variances`, `sstep_table2_variances`,
  `ssmep_table2_variances`, `hardRod_table2_variances`, `brownian_table2_variances`): asymptotic
  `√T`-prefactors evaluated across all five models in Table 2.
- **SSPEP-to-SSEP action & transport rescaling** (`sspep_transport_rescaling`,
  `sspep_hydroActionDensity_rescaling`, `sspep_scaledActionDensity_rescaling`,
  `sspep_spatialAction_rescaling`): exact rescalings mapping SSPEP fluctuating hydrodynamics to
  SSEP.
- **Scaled cumulant-generating function of the current** (`ssepSCGF`, `sspepSCGF`,
  `integrable_log_ssepSCGF`, `ssepSCGF_gallavotti_cohen`, `sspepSCGF_gallavotti_cohen`,
  `hasDerivAt_ssepSCGF_zero`, `hasDerivAt_sspepSCGF_zero`, `hasDerivAt_deriv_ssepSCGF_zero`,
  `hasDerivAt_deriv_sspepSCGF_zero`): integrability, Gallavotti–Cohen symmetry, and cumulants.
- **External potential drift** (`driftHydroHamiltonianDensity`,
  `fdr_externalDrift_boltzmann_stationarity`): fluctuating hydrodynamic Hamiltonian with a
  smoothly varying external potential `U(x) = u(x / ℓ)`.

## Source correspondence (`manuscript.tex`, `arXiv:2601.02319v1`)

- Section 4 (`sec:numeric_verify`): `eq:var_current`, `tab:variance_formulae` (Table 2).
- Section 4.3: `eq:scgf` and SSPEP-to-SSEP current SCGF scaling.
- Section 5 (`sec:concl`): `eq:fhd_general_drift`.

## Axioms

All results are proved unconditionally using only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2601_02319

open MeasureTheory Filter Topology

/-! ### 1. Single-File Current and Tracer Variance Coefficients -/

/-- Asymptotic `√T`-variance prefactor `⟨Q_T^2⟩_c / √T = σ(ρ) / √(π D(ρ))` of the
time-integrated current `Q_T` across the origin on an infinite line at uniform density `ρ`. -/
@[expose] def singleFileCurrentVarCoeff (D σ : ℝ) : ℝ :=
  σ / Real.sqrt (Real.pi * D)

/-- Unapplied definition of `singleFileCurrentVarCoeff`. -/
theorem singleFileCurrentVarCoeff_def :
    singleFileCurrentVarCoeff = fun D σ ↦ σ / Real.sqrt (Real.pi * D) :=
  rfl

/-- Evaluation of `singleFileCurrentVarCoeff`. -/
@[simp]
theorem singleFileCurrentVarCoeff_apply (D σ : ℝ) :
    singleFileCurrentVarCoeff D σ = σ / Real.sqrt (Real.pi * D) :=
  rfl

/-- Asymptotic `√T`-variance prefactor `⟨X_T^2⟩_c / √T = σ(ρ) / (ρ^2 √(π D(ρ)))` of a tagged
particle displacement `X_T` on an infinite line at uniform density `ρ`. -/
@[expose] def singleFileTracerVarCoeff (ρ D σ : ℝ) : ℝ :=
  σ / (ρ ^ 2 * Real.sqrt (Real.pi * D))

/-- Unapplied definition of `singleFileTracerVarCoeff`. -/
theorem singleFileTracerVarCoeff_def :
    singleFileTracerVarCoeff = fun ρ D σ ↦ σ / (ρ ^ 2 * Real.sqrt (Real.pi * D)) :=
  rfl

/-- Evaluation of `singleFileTracerVarCoeff`. -/
@[simp]
theorem singleFileTracerVarCoeff_apply (ρ D σ : ℝ) :
    singleFileTracerVarCoeff ρ D σ = σ / (ρ ^ 2 * Real.sqrt (Real.pi * D)) :=
  rfl

/-- Relation `⟨X_T^2⟩_c / √T = (⟨Q_T^2⟩_c / √T) / ρ^2` between tracer and current variance
prefactors. -/
theorem singleFileTracerVarCoeff_eq_div_sq (ρ D σ : ℝ) :
    singleFileTracerVarCoeff ρ D σ = singleFileCurrentVarCoeff D σ / ρ ^ 2 := by
  simp only [singleFileTracerVarCoeff_apply, singleFileCurrentVarCoeff_apply, div_div, mul_comm]

/-- For general SSMEP (`M : ℕ`) with `0 < ρ` and `(M - 1) ρ < 1`, the current and tagged-particle
variance coefficients evaluate to `2ρ(1 - Mρ) / √π` and `2(1 - Mρ) / (√π ρ)`. -/
theorem ssmep_table2_variances (M : ℕ) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_lt : ((M : ℝ) - 1) * ρ < 1) :
    singleFileCurrentVarCoeff (ssmepDiffusivity M ρ) (ssmepMobility M ρ) =
      2 * ρ * (1 - (M : ℝ) * ρ) / Real.sqrt Real.pi ∧
    singleFileTracerVarCoeff ρ (ssmepDiffusivity M ρ) (ssmepMobility M ρ) =
      2 * (1 - (M : ℝ) * ρ) / (Real.sqrt Real.pi * ρ) := by
  have hden_pos : 0 < 1 - ((M : ℝ) - 1) * ρ := sub_pos.mpr hρ_lt
  have hden_ne : 1 - ((M : ℝ) - 1) * ρ ≠ 0 := hden_pos.ne'
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  have hsqrt : Real.sqrt (Real.pi * ssmepDiffusivity M ρ) =
      Real.sqrt Real.pi / (1 - ((M : ℝ) - 1) * ρ) := by
    rw [ssmepDiffusivity_apply, mul_one_div, Real.sqrt_div hpi_pos.le, Real.sqrt_sq hden_pos.le]
  have hQ : singleFileCurrentVarCoeff (ssmepDiffusivity M ρ) (ssmepMobility M ρ) =
      2 * ρ * (1 - (M : ℝ) * ρ) / Real.sqrt Real.pi := by
    rw [singleFileCurrentVarCoeff_apply, hsqrt, ssmepMobility_apply,
      div_div_div_cancel_right₀ hden_ne]
  refine ⟨hQ, ?_⟩
  rw [singleFileTracerVarCoeff_eq_div_sq, hQ]
  field_simp [hρ_ne, hsqrt_pi_ne]

/-- SSDEP (`M = 2`) current and tracer variance coefficients. -/
theorem ssdep_table2_variances {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) :
    singleFileCurrentVarCoeff (ssdepDiffusivity ρ) (ssdepMobility ρ) =
      2 * ρ * (1 - 2 * ρ) / Real.sqrt Real.pi ∧
    singleFileTracerVarCoeff ρ (ssdepDiffusivity ρ) (ssdepMobility ρ) =
      2 * (1 - 2 * ρ) / (Real.sqrt Real.pi * ρ) := by
  have h2 := ssmep_table2_variances 2 hρ_pos (by norm_num; linarith)
  have hD : ssmepDiffusivity 2 ρ = ssdepDiffusivity ρ := by
    rw [ssmepDiffusivity_apply, ssdepDiffusivity_apply]; norm_num
  have hS : ssmepMobility 2 ρ = ssdepMobility ρ := by
    rw [ssmepMobility_apply, ssdepMobility_apply]; norm_num
  rw [hD, hS] at h2
  exact h2

/-- SSTEP (`M = 3`) current and tracer variance coefficients. -/
theorem sstep_table2_variances {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : 2 * ρ < 1) :
    singleFileCurrentVarCoeff (sstepDiffusivity ρ) (sstepMobility ρ) =
      2 * ρ * (1 - 3 * ρ) / Real.sqrt Real.pi ∧
    singleFileTracerVarCoeff ρ (sstepDiffusivity ρ) (sstepMobility ρ) =
      2 * (1 - 3 * ρ) / (Real.sqrt Real.pi * ρ) := by
  have h3 := ssmep_table2_variances 3 hρ_pos (by norm_num; linarith)
  have hD : ssmepDiffusivity 3 ρ = sstepDiffusivity ρ := by
    rw [ssmepDiffusivity_apply, sstepDiffusivity_apply]; norm_num
  have hS : ssmepMobility 3 ρ = sstepMobility ρ := by
    rw [ssmepMobility_apply, sstepMobility_apply]; norm_num
  rw [hD, hS] at h3
  exact h3

/-- Brownian hard rods of length `a`: for `0 < ρ` and `a * ρ < 1`, current
and tracer variance coefficients evaluate to `2ρ(1 - aρ) / √π` and `2(1 - aρ) / (√π ρ)`. -/
theorem hardRod_table2_variances {a ρ : ℝ} (hρ_pos : 0 < ρ) (haρ : a * ρ < 1) :
    singleFileCurrentVarCoeff (brownianDiffusivity 1 (tonksBetaPressure a) ρ)
        (brownianMobility ρ) =
      2 * ρ * (1 - a * ρ) / Real.sqrt Real.pi ∧
    singleFileTracerVarCoeff ρ (brownianDiffusivity 1 (tonksBetaPressure a) ρ)
        (brownianMobility ρ) =
      2 * (1 - a * ρ) / (Real.sqrt Real.pi * ρ) := by
  have hden_pos : 0 < 1 - a * ρ := sub_pos.mpr haρ
  have hden_ne : 1 - a * ρ ≠ 0 := hden_pos.ne'
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  have hD : brownianDiffusivity 1 (tonksBetaPressure a) ρ = 1 / (1 - a * ρ) ^ 2 :=
    tonksDiffusivity_eq hden_ne
  have hsqrt : Real.sqrt (Real.pi * (1 / (1 - a * ρ) ^ 2)) = Real.sqrt Real.pi / (1 - a * ρ) := by
    rw [mul_one_div, Real.sqrt_div hpi_pos.le, Real.sqrt_sq hden_pos.le]
  have hQ : singleFileCurrentVarCoeff (brownianDiffusivity 1 (tonksBetaPressure a) ρ)
      (brownianMobility ρ) = 2 * ρ * (1 - a * ρ) / Real.sqrt Real.pi := by
    rw [singleFileCurrentVarCoeff_apply, hD, hsqrt, brownianMobility_apply]
    field_simp [hden_ne, hsqrt_pi_ne]
  refine ⟨hQ, ?_⟩
  rw [singleFileTracerVarCoeff_eq_div_sq, hQ]
  field_simp [hρ_ne, hsqrt_pi_ne]

/-- Short-range interacting Brownian particles: for `0 < ρ` and `0 < β P'(ρ)`, current and tracer
variance coefficients evaluate to `2ρ / √(π β P'(ρ))` and `2 / (√(π β P'(ρ)) ρ)`. -/
theorem brownian_table2_variances {β ρ : ℝ} {P : ℝ → ℝ} (hρ_pos : 0 < ρ)
    (hP_pos : 0 < β * deriv P ρ) :
    singleFileCurrentVarCoeff (brownianDiffusivity β P ρ) (brownianMobility ρ) =
      2 * ρ / Real.sqrt (Real.pi * (β * deriv P ρ)) ∧
    singleFileTracerVarCoeff ρ (brownianDiffusivity β P ρ) (brownianMobility ρ) =
      2 / (Real.sqrt (Real.pi * (β * deriv P ρ)) * ρ) := by
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hsqrt_ne : Real.sqrt (Real.pi * (β * deriv P ρ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hP_pos)).ne'
  have hQ : singleFileCurrentVarCoeff (brownianDiffusivity β P ρ) (brownianMobility ρ) =
      2 * ρ / Real.sqrt (Real.pi * (β * deriv P ρ)) := by
    rw [singleFileCurrentVarCoeff_apply, brownianDiffusivity_apply, brownianMobility_apply]
  refine ⟨hQ, ?_⟩
  rw [singleFileTracerVarCoeff_eq_div_sq, hQ]
  field_simp [hρ_ne, hsqrt_ne]

/-! ### 2. SSPEP-to-SSEP Hydrodynamic Rescaling (`eq:scgf`) -/

/-- Exact rescaling of SSPEP transport coefficients `D_N(ρ) = N` and `σ_N(ρ) = 2ρ(N - ρ)` in
terms of SSEP (`M = 1`) transport coefficients at rescaled density `ρ / N`. -/
theorem sspep_transport_rescaling {N : ℝ} (hN : N ≠ 0) (ρ : ℝ) :
    sspepDiffusivity N = N * ssmepDiffusivity 1 (ρ / N) ∧
    sspepMobility N ρ = N ^ 2 * ssmepMobility 1 (ρ / N) := by
  refine ⟨?_, ?_⟩
  · rw [sspepDiffusivity_apply, ssmepDiffusivity_apply]
    norm_num
  · rw [sspepMobility_apply, ssmepMobility_apply]
    norm_num
    field_simp [hN]

/-- Scaling invariance of the hydrodynamic MSRJD Lagrangian density under spatial and density
rescaling `ρ = N ρ̃`, `x = √N x̃`, `t = t̃` (`∂_t ρ = N ∂_{t̃} ρ̃`, `∂_x ρ = √N ∂_{x̃} ρ̃`,
`∂_x ρ̂ = (√N)⁻¹ ∂_{x̃} ρ̂`) for `0 < N`: the Lagrangian density scales by `N`, which together
with the spatial Jacobian `dx = √N dx̃` yields the `N^(3/2)` prefactor of the action. -/
theorem sspep_hydroActionDensity_rescaling {N : ℝ} (hN : 0 < N)
    (ρTil ρHat dtρTil dxρTil dxρHat : ℝ) :
    hydroActionDensity (fun _ ↦ sspepDiffusivity N) (sspepMobility N) (N * ρTil) ρHat
        (N * dtρTil) (Real.sqrt N * dxρTil) ((Real.sqrt N)⁻¹ * dxρHat) =
      N * hydroActionDensity (ssmepDiffusivity 1) (ssmepMobility 1) ρTil ρHat
        dtρTil dxρTil dxρHat := by
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  have hsq_inv : (Real.sqrt N)⁻¹ ^ 2 = N⁻¹ := by
    rw [inv_pow, hsq]
  have hN_ne : N ≠ 0 := hN.ne'
  have hsqrt_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  rw [hydroActionDensity_apply, hydroHamiltonianDensity_apply,
    hydroActionDensity_apply, hydroHamiltonianDensity_apply,
    sspepDiffusivity_apply, sspepMobility_apply, ssmepDiffusivity_apply, ssmepMobility_apply]
  simp only [Nat.cast_one, sub_self, zero_mul, sub_zero, one_pow, div_one, one_mul]
  calc
    ρHat * (N * dtρTil) - (Real.sqrt N)⁻¹ * dxρHat *
        (2 * (N * ρTil) * (N - N * ρTil) / 2 * ((Real.sqrt N)⁻¹ * dxρHat) -
          N * (Real.sqrt N * dxρTil))
      = N * (ρHat * dtρTil) -
          (N * (1 - ρTil) * ρTil * dxρHat ^ 2 * (N * (Real.sqrt N)⁻¹ ^ 2) -
            dxρHat * dxρTil * N * ((Real.sqrt N)⁻¹ * Real.sqrt N)) := by ring
    _ = N * (ρHat * dtρTil - dxρHat * (2 * ρTil * (1 - ρTil) / 2 * dxρHat - dxρTil)) := by
          rw [hsq_inv, mul_inv_cancel₀ hN_ne, inv_mul_cancel₀ hsqrt_ne]
          ring

private lemma sspep_spacetime_jacobian {N : ℝ} (hN : 0 < N) :
    N * Real.sqrt N = N ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow]
  conv_lhs =>
    lhs
    rw [← Real.rpow_one N]
  rw [← Real.rpow_add hN]
  norm_num

/-- Combined spatial Jacobian (`dx = √N dx̃`, `dt = dt̃`) and Lagrangian density rescaling
(`ℒ_SSPEP = N ℒ_SSEP`) yielding the `N^(3/2)` prefactor of the SSPEP hydrodynamic action under
`ρ = N ρ̃`, `x = √N x̃`, `t = t̃` for `0 < N`. -/
theorem sspep_scaledActionDensity_rescaling {N : ℝ} (hN : 0 < N)
    (ρTil ρHat dtρTil dxρTil dxρHat : ℝ) :
    Real.sqrt N * hydroActionDensity (fun _ ↦ sspepDiffusivity N) (sspepMobility N)
        (N * ρTil) ρHat (N * dtρTil) (Real.sqrt N * dxρTil) ((Real.sqrt N)⁻¹ * dxρHat) =
      N ^ ((3 : ℝ) / 2) * hydroActionDensity (ssmepDiffusivity 1) (ssmepMobility 1)
        ρTil ρHat dtρTil dxρTil dxρHat := by
  rw [sspep_hydroActionDensity_rescaling hN, ← mul_assoc, mul_comm (Real.sqrt N) N,
    sspep_spacetime_jacobian hN]

/-- Spatial action integration identity under `ρ(x) = N ρ̃(x / √N)`, `ρ̂(x) = ρ̂_s(x / √N)`, and
`∂_t ρ(x) = N ∂_t ρ̃(x / √N)` for `0 < N`: combining `dx = √N dx̃`, `dt = dt̃`, and
`ℒ_SSPEP = N ℒ_SSEP` yields `∫ x, ℒ_SSPEP(x) dx = N^(3/2) ∫ x̃, ℒ_SSEP(x̃) dx̃`. -/
theorem sspep_spatialAction_rescaling {N : ℝ} (hN : 0 < N)
    {ρTil ρHat dtρTil : ℝ → ℝ}
    (hρ : Differentiable ℝ ρTil) (hρHat : Differentiable ℝ ρHat) :
    (∫ x : ℝ, hydroActionDensity (fun _ ↦ sspepDiffusivity N) (sspepMobility N)
        (N * ρTil (x / Real.sqrt N)) (ρHat (x / Real.sqrt N))
        (N * dtρTil (x / Real.sqrt N))
        (deriv (fun y ↦ N * ρTil (y / Real.sqrt N)) x)
        (deriv (fun y ↦ ρHat (y / Real.sqrt N)) x)) =
      N ^ ((3 : ℝ) / 2) * ∫ xTil : ℝ,
        hydroActionDensity (ssmepDiffusivity 1) (ssmepMobility 1)
          (ρTil xTil) (ρHat xTil) (dtρTil xTil) (deriv ρTil xTil) (deriv ρHat xTil) := by
  set s : ℝ := Real.sqrt N
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hN
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hpoint : ∀ x : ℝ,
      hydroActionDensity (fun _ ↦ sspepDiffusivity N) (sspepMobility N)
        (N * ρTil (x / s)) (ρHat (x / s)) (N * dtρTil (x / s))
        (deriv (fun y ↦ N * ρTil (y / s)) x)
        (deriv (fun y ↦ ρHat (y / s)) x) =
      N * hydroActionDensity (ssmepDiffusivity 1) (ssmepMobility 1)
        (ρTil (x / s)) (ρHat (x / s)) (dtρTil (x / s))
        (deriv ρTil (x / s)) (deriv ρHat (x / s)) := by
    intro x
    have hd_div : HasDerivAt (fun y : ℝ ↦ y / s) s⁻¹ x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const s⁻¹
    have hdρ : HasDerivAt (fun y ↦ N * ρTil (y / s)) (s * deriv ρTil (x / s)) x := by
      have hc := ((hρ (x / s)).hasDerivAt.comp x hd_div).const_mul N
      refine hc.congr_deriv ?_
      have hNs : N * s⁻¹ = s := by
        rw [← Real.mul_self_sqrt hN.le]
        change (s * s) * s⁻¹ = s
        field_simp [hs_ne]
      calc
        N * (deriv ρTil (x / s) * s⁻¹) = (N * s⁻¹) * deriv ρTil (x / s) := by ring
        _ = s * deriv ρTil (x / s) := by rw [hNs]
    have hdρHat : HasDerivAt (fun y ↦ ρHat (y / s)) (s⁻¹ * deriv ρHat (x / s)) x := by
      exact ((hρHat (x / s)).hasDerivAt.comp x hd_div).congr_deriv (mul_comm _ _)
    rw [hdρ.deriv, hdρHat.deriv]
    exact sspep_hydroActionDensity_rescaling hN _ _ _ _ _
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul,
    Measure.integral_comp_div (fun u : ℝ ↦
      hydroActionDensity (ssmepDiffusivity 1) (ssmepMobility 1)
        (ρTil u) (ρHat u) (dtρTil u) (deriv ρTil u) (deriv ρHat u)) s,
    smul_eq_mul, abs_of_pos hs_pos, ← mul_assoc, sspep_spacetime_jacobian hN]

/-! ### 3. Scaled Cumulant-Generating Function of Current in SSEP & SSPEP -/

/-- Fugacity-density weight `ω(λ, ρ_a, ρ_b) = (e^λ - 1) ρ_a (1 - ρ_b) + (e^{-λ} - 1) ρ_b (1 - ρ_a)`
entering the SSEP current scaled cumulant-generating function. -/
@[expose] def ssepCumulantWeight (lam ρa ρb : ℝ) : ℝ :=
  (Real.exp lam - 1) * ρa * (1 - ρb) + (Real.exp (-lam) - 1) * ρb * (1 - ρa)

/-- Unapplied definition of `ssepCumulantWeight`. -/
theorem ssepCumulantWeight_def :
    ssepCumulantWeight = fun lam ρa ρb ↦
      (Real.exp lam - 1) * ρa * (1 - ρb) + (Real.exp (-lam) - 1) * ρb * (1 - ρa) := rfl

/-- Evaluation lemma for `ssepCumulantWeight`. -/
theorem ssepCumulantWeight_apply (lam ρa ρb : ℝ) :
    ssepCumulantWeight lam ρa ρb =
      (Real.exp lam - 1) * ρa * (1 - ρb) + (Real.exp (-lam) - 1) * ρb * (1 - ρa) := rfl

/-- Exact product factorization `1 + ω(λ, ρ_a, ρ_b) = (ρ_a e^λ + 1 - ρ_a)(ρ_b e^{-λ} + 1 - ρ_b)`. -/
theorem one_add_ssepCumulantWeight_eq (lam ρa ρb : ℝ) :
    1 + ssepCumulantWeight lam ρa ρb =
      (ρa * Real.exp lam + (1 - ρa)) * (ρb * Real.exp (-lam) + (1 - ρb)) := by
  have hexp : Real.exp lam * Real.exp (-lam) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [ssepCumulantWeight_apply]
  calc
    1 + ((Real.exp lam - 1) * ρa * (1 - ρb) + (Real.exp (-lam) - 1) * ρb * (1 - ρa))
      = ρa * ρb * (Real.exp lam * Real.exp (-lam)) +
          ρa * (1 - ρb) * Real.exp lam + (1 - ρa) * ρb * Real.exp (-lam) +
          (1 - ρa) * (1 - ρb) := by
          rw [hexp]
          ring
    _ = (ρa * Real.exp lam + (1 - ρa)) * (ρb * Real.exp (-lam) + (1 - ρb)) := by ring

/-- Strict positivity `1 + ω(λ, ρ_a, ρ_b) e^{-k^2} > 0` for all `0 < ρ_a, ρ_b < 1` and
`λ, k ∈ ℝ`. -/
theorem one_add_ssepCumulantWeight_pos {ρa ρb : ℝ}
    (hρa0 : 0 < ρa) (hρa1 : ρa < 1) (hρb0 : 0 < ρb) (hρb1 : ρb < 1) (lam k : ℝ) :
    0 < 1 + ssepCumulantWeight lam ρa ρb * Real.exp (-k ^ 2) := by
  have ha1 : 0 < 1 - ρa := sub_pos.mpr hρa1
  have hb1 : 0 < 1 - ρb := sub_pos.mpr hρb1
  have h1ω : 0 < 1 + ssepCumulantWeight lam ρa ρb := by
    rw [one_add_ssepCumulantWeight_eq]
    positivity
  have he_pos : 0 < Real.exp (-k ^ 2) := Real.exp_pos _
  have he_le : Real.exp (-k ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg k])
  by_cases hω : 0 ≤ ssepCumulantWeight lam ρa ρb
  · positivity
  · push Not at hω
    have hmul : ssepCumulantWeight lam ρa ρb * 1 ≤
        ssepCumulantWeight lam ρa ρb * Real.exp (-k ^ 2) :=
      mul_le_mul_of_nonpos_left he_le hω.le
    linarith

/-- Scaled cumulant-generating function `μ_SSEP(λ, ρ_a, ρ_b)` of the time-integrated current `Q_T`
in the SSEP with step initial densities `(ρ_a, ρ_b)` (Derrida–Gerschenfeld 2009 /
Mallick–Moriya–Sasamoto 2022). -/
@[expose] noncomputable def ssepSCGF (lam ρa ρb : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ k : ℝ, Real.log (1 + ssepCumulantWeight lam ρa ρb * Real.exp (-k ^ 2))

/-- Unapplied definition of `ssepSCGF`. -/
theorem ssepSCGF_def :
    ssepSCGF = fun lam ρa ρb ↦
      (1 / Real.pi) * ∫ k : ℝ, Real.log (1 + ssepCumulantWeight lam ρa ρb * Real.exp (-k ^ 2)) :=
  rfl

/-- Evaluation lemma for `ssepSCGF`. -/
theorem ssepSCGF_apply (lam ρa ρb : ℝ) :
    ssepSCGF lam ρa ρb =
      (1 / Real.pi) * ∫ k : ℝ, Real.log (1 + ssepCumulantWeight lam ρa ρb * Real.exp (-k ^ 2)) :=
  rfl

/-- Scaled cumulant-generating function `μ_SSPEP(λ, ρ_a, ρ_b) = N^{3/2} μ_SSEP(λ, ρ_a/N, ρ_b/N)`
of the time-integrated current in the SSPEP with site capacity `N`. -/
@[expose] noncomputable def sspepSCGF (N lam ρa ρb : ℝ) : ℝ :=
  N ^ ((3 : ℝ) / 2) * ssepSCGF lam (ρa / N) (ρb / N)

/-- Unapplied definition of `sspepSCGF`. -/
theorem sspepSCGF_def :
    sspepSCGF = fun N lam ρa ρb ↦ N ^ ((3 : ℝ) / 2) * ssepSCGF lam (ρa / N) (ρb / N) := rfl

/-- Evaluation lemma for `sspepSCGF`. -/
theorem sspepSCGF_apply (N lam ρa ρb : ℝ) :
    sspepSCGF N lam ρa ρb = N ^ ((3 : ℝ) / 2) * ssepSCGF lam (ρa / N) (ρb / N) := rfl

private lemma abs_log_one_add_le {δ u : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hu : -δ ≤ u) :
    |Real.log (1 + u)| ≤ (1 - δ)⁻¹ * |u| := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1u : 0 < 1 + u := by linarith
  by_cases hu0 : 0 ≤ u
  · have hpos : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg hpos, abs_of_nonneg hu0]
    have hle : Real.log (1 + u) ≤ u := by
      have := Real.log_le_sub_one_of_pos h1u
      linarith
    have h1 : (1 : ℝ) ≤ (1 - δ)⁻¹ := (one_le_inv₀ h1δ).mpr (by linarith)
    nlinarith
  · push Not at hu0
    have hneg : Real.log (1 + u) ≤ 0 := Real.log_nonpos h1u.le (by linarith)
    rw [abs_of_nonpos hneg, abs_of_neg hu0]
    have hinv_pos : 0 < (1 + u)⁻¹ := inv_pos.mpr h1u
    have hle_inv : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hle_inv
    have hsub : (1 + u)⁻¹ - 1 = (-u) / (1 + u) := by
      field_simp [h1u.ne']
      ring
    rw [hsub, div_eq_mul_inv] at hle_inv
    have hdiv : (-u) / (1 + u) ≤ (-u) / (1 - δ) :=
      div_le_div_of_nonneg_left (by linarith) h1δ (by linarith)
    simp_rw [div_eq_mul_inv] at hdiv
    rw [mul_comm (-u) (1 - δ)⁻¹] at hdiv
    linarith

/-- Gaussian-dominated integrability of `k ↦ log(1 + ω(λ, ρ_a, ρ_b) e^{-k^2})` on `ℝ` for all
`0 < ρ_a, ρ_b < 1` and `λ ∈ ℝ`. -/
theorem integrable_log_ssepSCGF {ρa ρb : ℝ}
    (hρa0 : 0 < ρa) (hρa1 : ρa < 1) (hρb0 : 0 < ρb) (hρb1 : ρb < 1) (lam : ℝ) :
    Integrable (fun k : ℝ ↦ Real.log (1 + ssepCumulantWeight lam ρa ρb * Real.exp (-k ^ 2))) := by
  have ha1 : 0 < 1 - ρa := sub_pos.mpr hρa1
  have hb1 : 0 < 1 - ρb := sub_pos.mpr hρb1
  have h1ω : 0 < 1 + ssepCumulantWeight lam ρa ρb := by
    rw [one_add_ssepCumulantWeight_eq]
    positivity
  set ω := ssepCumulantWeight lam ρa ρb
  set δ := max (-ω) 0
  have hδ0 : 0 ≤ δ := le_max_right _ _
  have hδ1 : δ < 1 := max_lt (by linarith) zero_lt_one
  have hcont : Continuous
      (fun k : ℝ ↦ Real.log (1 + ω * Real.exp (-k ^ 2))) := by
    refine Continuous.log ?_ fun k ↦ (one_add_ssepCumulantWeight_pos hρa0 hρa1 hρb0 hρb1 lam k).ne'
    fun_prop
  refine ((integrable_exp_neg_mul_sq zero_lt_one).const_mul ((1 - δ)⁻¹ * |ω|)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun k ↦ ?_)
  have he_pos : 0 < Real.exp (-k ^ 2) := Real.exp_pos _
  have he_le : Real.exp (-k ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg k])
  have hu : -δ ≤ ω * Real.exp (-k ^ 2) := by
    have hnegδ : -δ ≤ ω := by
      have : -ω ≤ δ := le_max_left _ _
      linarith
    have hnegδ0 : -δ ≤ 0 := by linarith
    calc
      -δ = (-δ) * 1 := by ring
      _ ≤ (-δ) * Real.exp (-k ^ 2) := mul_le_mul_of_nonpos_left he_le hnegδ0
      _ ≤ ω * Real.exp (-k ^ 2) := mul_le_mul_of_nonneg_right hnegδ he_pos.le
  rw [Real.norm_eq_abs]
  calc
    |Real.log (1 + ω * Real.exp (-k ^ 2))|
      ≤ (1 - δ)⁻¹ * |ω * Real.exp (-k ^ 2)| := abs_log_one_add_le hδ0 hδ1 hu
    _ = (1 - δ)⁻¹ * |ω| * Real.exp (-1 * k ^ 2) := by
          rw [abs_mul, abs_of_pos he_pos]
          ring

/-- Normalization `μ_SSEP(0, ρ_a, ρ_b) = 0` and `μ_SSPEP(N, 0, ρ_a, ρ_b) = 0` at `λ = 0`. -/
theorem ssepSCGF_zero (N ρa ρb : ℝ) :
    ssepSCGF 0 ρa ρb = 0 ∧ sspepSCGF N 0 ρa ρb = 0 := by
  refine ⟨by simp [ssepSCGF, ssepCumulantWeight], by simp [sspepSCGF, ssepSCGF, ssepCumulantWeight]⟩

/-- **Gallavotti–Cohen fluctuation symmetry** of `ssepSCGF`: for `0 < ρ_a, ρ_b < 1` and
thermodynamic affinity `E = log(ρ_a (1 - ρ_b) / (ρ_b (1 - ρ_a)))`,
`μ_SSEP(-λ - E, ρ_a, ρ_b) = μ_SSEP(λ, ρ_a, ρ_b)`. -/
theorem ssepSCGF_gallavotti_cohen {ρa ρb : ℝ}
    (hρa0 : 0 < ρa) (hρa1 : ρa < 1) (hρb0 : 0 < ρb) (hρb1 : ρb < 1) (lam : ℝ) :
    let E := Real.log ((ρa * (1 - ρb)) / (ρb * (1 - ρa)))
    ssepSCGF (-lam - E) ρa ρb = ssepSCGF lam ρa ρb := by
  intro E
  have ha1 : 0 < 1 - ρa := sub_pos.mpr hρa1
  have hb1 : 0 < 1 - ρb := sub_pos.mpr hρb1
  have hnum_pos : 0 < ρa * (1 - ρb) := mul_pos hρa0 hb1
  have hden_pos : 0 < ρb * (1 - ρa) := mul_pos hρb0 ha1
  have hratio_pos : 0 < (ρa * (1 - ρb)) / (ρb * (1 - ρa)) := div_pos hnum_pos hden_pos
  have hexpE : Real.exp E = (ρa * (1 - ρb)) / (ρb * (1 - ρa)) := Real.exp_log hratio_pos
  have hexpNegE : Real.exp (-E) = (ρb * (1 - ρa)) / (ρa * (1 - ρb)) := by
    rw [Real.exp_neg, hexpE, inv_div]
  have hw : ssepCumulantWeight (-lam - E) ρa ρb = ssepCumulantWeight lam ρa ρb := by
    rw [ssepCumulantWeight_apply, ssepCumulantWeight_apply]
    have h1 : Real.exp (-lam - E) = Real.exp (-lam) * Real.exp (-E) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have h2 : Real.exp (-(-lam - E)) = Real.exp lam * Real.exp E := by
      have : -(-lam - E) = lam + E := by ring
      rw [this, Real.exp_add]
    rw [h1, h2, hexpE, hexpNegE]
    field_simp [hnum_pos.ne', hden_pos.ne']
    ring
  simp only [ssepSCGF_apply, hw]

/-- **Gallavotti–Cohen fluctuation symmetry** of `sspepSCGF`: for `0 < N`, `0 < ρ_a, ρ_b < N`,
and affinity `E = log((ρ_a (N - ρ_b)) / (ρ_b (N - ρ_a)))`,
`μ_SSPEP(N, -λ - E, ρ_a, ρ_b) = μ_SSPEP(N, λ, ρ_a, ρ_b)`. -/
theorem sspepSCGF_gallavotti_cohen {N ρa ρb : ℝ} (hN : 0 < N)
    (hρa0 : 0 < ρa) (hρaN : ρa < N) (hρb0 : 0 < ρb) (hρbN : ρb < N) (lam : ℝ) :
    let E := Real.log ((ρa * (N - ρb)) / (ρb * (N - ρa)))
    sspepSCGF N (-lam - E) ρa ρb = sspepSCGF N lam ρa ρb := by
  have ha0 : 0 < ρa / N := div_pos hρa0 hN
  have ha1 : ρa / N < 1 := (div_lt_one hN).mpr hρaN
  have hb0 : 0 < ρb / N := div_pos hρb0 hN
  have hb1 : ρb / N < 1 := (div_lt_one hN).mpr hρbN
  have hE : Real.log ((ρa * (N - ρb)) / (ρb * (N - ρa))) =
      Real.log (((ρa / N) * (1 - ρb / N)) / ((ρb / N) * (1 - ρa / N))) := by
    congr 1
    field_simp [hN.ne']
  dsimp only
  rw [hE, sspepSCGF_apply, ssepSCGF_gallavotti_cohen ha0 ha1 hb0 hb1 lam, ← sspepSCGF_apply]

private lemma ssepCumulantWeight_uniform (lam ρ : ℝ) :
    ssepCumulantWeight lam ρ ρ = ρ * (1 - ρ) * (Real.exp lam + Real.exp (-lam) - 2) := by
  rw [ssepCumulantWeight_apply]
  ring

private lemma exp_add_exp_neg_sub_two_nonneg (lam : ℝ) :
    0 ≤ Real.exp lam + Real.exp (-lam) - 2 := by
  have h1 : lam + 1 ≤ Real.exp lam := Real.add_one_le_exp lam
  have h2 : -lam + 1 ≤ Real.exp (-lam) := Real.add_one_le_exp (-lam)
  linarith

private lemma hasDerivAt_ssepSCGF_uniform_ball {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {lam : ℝ} (hlam : lam ∈ Metric.ball (0 : ℝ) 1) :
    HasDerivAt (fun l ↦ ssepSCGF l ρ ρ)
      ((1 / Real.pi) * ∫ k : ℝ,
        (ρ * (1 - ρ) * (Real.exp lam - Real.exp (-lam)) * Real.exp (-k ^ 2)) /
          (1 + ssepCumulantWeight lam ρ ρ * Real.exp (-k ^ 2))) lam := by
  have hc : 0 < ρ * (1 - ρ) := mul_pos hρ0 (sub_pos.mpr hρ1)
  have hden_ge_one : ∀ (l k : ℝ), 1 ≤ 1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2) := by
    intro l k
    rw [ssepCumulantWeight_uniform]
    have h1 := exp_add_exp_neg_sub_two_nonneg l
    have h2 : 0 ≤ Real.exp (-k ^ 2) := (Real.exp_pos _).le
    nlinarith [mul_nonneg hc.le h1]
  let F : ℝ → ℝ → ℝ := fun l k ↦
    Real.log (1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2))
  let F' : ℝ → ℝ → ℝ := fun l k ↦
    (ρ * (1 - ρ) * (Real.exp l - Real.exp (-l)) * Real.exp (-k ^ 2)) /
      (1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2))
  have hF_meas : ∀ l : ℝ, AEStronglyMeasurable (F l) volume := by
    intro l
    refine (Continuous.log ?_ fun k ↦
      (one_add_ssepCumulantWeight_pos hρ0 hρ1 hρ0 hρ1 l k).ne').aestronglyMeasurable
    fun_prop
  have hF'_meas : AEStronglyMeasurable (F' lam) volume := by
    refine (Continuous.div ?_ ?_ fun k ↦
      (one_add_ssepCumulantWeight_pos hρ0 hρ1 hρ0 hρ1 lam k).ne').aestronglyMeasurable
    · fun_prop
    · fun_prop
  let C : ℝ := ρ * (1 - ρ) * (Real.exp 1 + Real.exp 1)
  have hbound_int : Integrable (fun k : ℝ ↦ C * Real.exp (-1 * k ^ 2)) :=
    (integrable_exp_neg_mul_sq zero_lt_one).const_mul C
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Metric.ball (0 : ℝ) 1) (Metric.isOpen_ball.mem_nhds hlam)
    (Filter.Eventually.of_forall hF_meas)
    (integrable_log_ssepSCGF hρ0 hρ1 hρ0 hρ1 lam)
    hF'_meas
    (Filter.Eventually.of_forall fun k l hl ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hl
      have hden1 : 1 ≤ 1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2) := hden_ge_one l k
      have hden_pos : 0 < 1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2) := by linarith
      have he1 : Real.exp l ≤ Real.exp 1 := Real.exp_le_exp.mpr ((le_abs_self l).trans hl.le)
      have he2 : Real.exp (-l) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr ((neg_le_abs l).trans hl.le)
      have hnum_le : |ρ * (1 - ρ) * (Real.exp l - Real.exp (-l)) * Real.exp (-k ^ 2)| ≤
          C * Real.exp (-1 * k ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (Real.exp_pos _)]
        have habs_sub : |Real.exp l - Real.exp (-l)| ≤ Real.exp 1 + Real.exp 1 := by
          calc
            |Real.exp l - Real.exp (-l)| ≤ |Real.exp l| + |Real.exp (-l)| := abs_sub _ _
            _ = Real.exp l + Real.exp (-l) := by
                  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
            _ ≤ Real.exp 1 + Real.exp 1 := add_le_add he1 he2
        have hk_eq : Real.exp (-k ^ 2) = Real.exp (-1 * k ^ 2) := by ring_nf
        rw [hk_eq]
        dsimp [C]
        gcongr
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
      have hdiv_le : |ρ * (1 - ρ) * (Real.exp l - Real.exp (-l)) * Real.exp (-k ^ 2)| /
          (1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2)) ≤
          |ρ * (1 - ρ) * (Real.exp l - Real.exp (-l)) * Real.exp (-k ^ 2)| :=
        div_le_self (abs_nonneg _) hden1
      exact hdiv_le.trans hnum_le)
    hbound_int
    (Filter.Eventually.of_forall fun k l _ ↦ by
      have hden_pos : 0 < 1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2) :=
        one_add_ssepCumulantWeight_pos hρ0 hρ1 hρ0 hρ1 l k
      have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp x + Real.exp (-x) - 2)
          (Real.exp l - Real.exp (-l)) l := by
        have h1 := Real.hasDerivAt_exp l
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-l)) l :=
          (hasDerivAt_neg l).exp.congr_deriv (by ring)
        exact ((h1.fun_add h2).sub_const 2).congr_deriv (by ring)
      have hd_arg : HasDerivAt (fun x : ℝ ↦ 1 + ssepCumulantWeight x ρ ρ * Real.exp (-k ^ 2))
          (ρ * (1 - ρ) * (Real.exp l - Real.exp (-l)) * Real.exp (-k ^ 2)) l := by
        have hfun : (fun x : ℝ ↦ 1 + ssepCumulantWeight x ρ ρ * Real.exp (-k ^ 2)) =
            fun x : ℝ ↦ 1 + ρ * (1 - ρ) * (Real.exp x + Real.exp (-x) - 2) *
              Real.exp (-k ^ 2) := by
          ext x
          rw [ssepCumulantWeight_uniform]
        rw [hfun]
        exact (((hd_exp.const_mul (ρ * (1 - ρ))).mul_const
          (Real.exp (-k ^ 2))).const_add 1).congr_deriv (by ring)
      exact hd_arg.log hden_pos.ne')
  exact (hres.2.const_mul (1 / Real.pi)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ rfl)

/-- **Vanishing of the first current cumulant** in equilibrium (`ρ_a = ρ_b = ρ ∈ (0, 1)`):
`∂_λ μ_SSEP(0, ρ, ρ) = 0`. -/
theorem hasDerivAt_ssepSCGF_zero {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (fun lam ↦ ssepSCGF lam ρ ρ) 0 0 := by
  have hd := hasDerivAt_ssepSCGF_uniform_ball hρ0 hρ1 (Metric.mem_ball_self zero_lt_one)
  refine hd.congr_deriv ?_
  simp

/-- **Vanishing of the first current cumulant** in SSPEP equilibrium (`0 < ρ < N`):
`∂_λ μ_SSPEP(N, 0, ρ, ρ) = 0`. -/
theorem hasDerivAt_sspepSCGF_zero {N ρ : ℝ} (hN : 0 < N) (hρ0 : 0 < ρ) (hρN : ρ < N) :
    HasDerivAt (fun lam ↦ sspepSCGF N lam ρ ρ) 0 0 := by
  have hssep := hasDerivAt_ssepSCGF_zero (div_pos hρ0 hN) ((div_lt_one hN).mpr hρN)
  simpa [sspepSCGF] using hssep.const_mul (N ^ ((3 : ℝ) / 2))

/-- **Second current cumulant from the SSEP scaled cumulant-generating function**:
for uniform density `ρ ∈ (0, 1)`, `∂_λ^2 μ_SSEP(0, ρ, ρ) = 2 ρ (1 - ρ) / √π`. -/
theorem hasDerivAt_deriv_ssepSCGF_zero {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (fun lam ↦ deriv (fun l ↦ ssepSCGF l ρ ρ) lam)
      (2 * ρ * (1 - ρ) / Real.sqrt Real.pi) 0 := by
  have hc : 0 < ρ * (1 - ρ) := mul_pos hρ0 (sub_pos.mpr hρ1)
  have hden_ge_one : ∀ (l k : ℝ), 1 ≤ 1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2) := by
    intro l k
    rw [ssepCumulantWeight_uniform]
    have h1 := exp_add_exp_neg_sub_two_nonneg l
    have h2 : 0 ≤ Real.exp (-k ^ 2) := (Real.exp_pos _).le
    nlinarith [mul_nonneg hc.le h1]
  let F' : ℝ → ℝ → ℝ := fun l k ↦
    (ρ * (1 - ρ) * (Real.exp l - Real.exp (-l)) * Real.exp (-k ^ 2)) /
      (1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2))
  let F'' : ℝ → ℝ → ℝ := fun l k ↦
    ((ρ * (1 - ρ) * (Real.exp l + Real.exp (-l)) * Real.exp (-k ^ 2)) *
        (1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2)) -
      (ρ * (1 - ρ) * (Real.exp l - Real.exp (-l)) * Real.exp (-k ^ 2)) ^ 2) /
      (1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2)) ^ 2
  have hF'_int0 : Integrable (F' 0) := by
    have hzero : F' 0 = fun _ ↦ 0 := by ext k; simp [F']
    rw [hzero]
    exact integrable_zero ℝ ℝ volume
  have hF''_meas : AEStronglyMeasurable (F'' 0) volume := by
    have hzero : F'' 0 = fun k ↦ 2 * (ρ * (1 - ρ)) * Real.exp (-k ^ 2) := by
      ext k
      simp [F'', ssepCumulantWeight]
      ring
    rw [hzero]
    fun_prop
  have hF'_meas : ∀ l : ℝ, AEStronglyMeasurable (F' l) volume := by
    intro l
    refine (Continuous.div ?_ ?_ fun k ↦
      (one_add_ssepCumulantWeight_pos hρ0 hρ1 hρ0 hρ1 l k).ne').aestronglyMeasurable
    · fun_prop
    · fun_prop
  let M : ℝ :=
    ρ * (1 - ρ) * (Real.exp 1 + Real.exp 1) * (1 + ρ * (1 - ρ) * (Real.exp 1 + Real.exp 1)) +
      (ρ * (1 - ρ) * (Real.exp 1 + Real.exp 1)) ^ 2
  have hbound_int : Integrable (fun k : ℝ ↦ M * Real.exp (-1 * k ^ 2)) :=
    (integrable_exp_neg_mul_sq zero_lt_one).const_mul M
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall hF'_meas)
    hF'_int0
    hF''_meas
    (Filter.Eventually.of_forall fun k l hl ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hl
      have hden1 : 1 ≤ 1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2) := hden_ge_one l k
      have hden_pos : 0 < 1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2) := by linarith
      have hden_sq1 : 1 ≤ (1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2)) ^ 2 :=
        one_le_pow₀ hden1
      have he1 : Real.exp l ≤ Real.exp 1 := Real.exp_le_exp.mpr ((le_abs_self l).trans hl.le)
      have he2 : Real.exp (-l) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr ((neg_le_abs l).trans hl.le)
      have hek_pos : 0 < Real.exp (-k ^ 2) := Real.exp_pos _
      have hek_le1 : Real.exp (-k ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg k])
      have hsum_nonneg : 0 ≤ Real.exp l + Real.exp (-l) - 2 :=
        exp_add_exp_neg_sub_two_nonneg l
      have hsum_le : Real.exp l + Real.exp (-l) - 2 ≤ Real.exp 1 + Real.exp 1 := by linarith
      have hden_upper : 1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2) ≤
          1 + ρ * (1 - ρ) * (Real.exp 1 + Real.exp 1) := by
        rw [ssepCumulantWeight_uniform]
        nlinarith [mul_nonneg hc.le hsum_nonneg]
      have hdiff_abs : |Real.exp l - Real.exp (-l)| ≤ Real.exp 1 + Real.exp 1 := by
        calc
          |Real.exp l - Real.exp (-l)| ≤ |Real.exp l| + |Real.exp (-l)| := abs_sub _ _
          _ = Real.exp l + Real.exp (-l) := by
                rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          _ ≤ Real.exp 1 + Real.exp 1 := add_le_add he1 he2
      have hk_eq : Real.exp (-k ^ 2) = Real.exp (-1 * k ^ 2) := by ring_nf
      dsimp only [F'']
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hden_pos)]
      have hdiv_le :=
        div_le_self (abs_nonneg ((ρ * (1 - ρ) * (Real.exp l + Real.exp (-l)) * Real.exp (-k ^ 2)) *
          (1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2)) -
          (ρ * (1 - ρ) * (Real.exp l - Real.exp (-l)) * Real.exp (-k ^ 2)) ^ 2)) hden_sq1
      have hnum_bound :
          |(ρ * (1 - ρ) * (Real.exp l + Real.exp (-l)) * Real.exp (-k ^ 2)) *
              (1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2)) -
            (ρ * (1 - ρ) * (Real.exp l - Real.exp (-l)) * Real.exp (-k ^ 2)) ^ 2| ≤
          M * Real.exp (-1 * k ^ 2) := by
        calc
          |(ρ * (1 - ρ) * (Real.exp l + Real.exp (-l)) * Real.exp (-k ^ 2)) *
                (1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2)) -
              (ρ * (1 - ρ) * (Real.exp l - Real.exp (-l)) * Real.exp (-k ^ 2)) ^ 2|
            ≤ |(ρ * (1 - ρ) * (Real.exp l + Real.exp (-l)) * Real.exp (-k ^ 2)) *
                  (1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2))| +
                |(ρ * (1 - ρ) * (Real.exp l - Real.exp (-l)) * Real.exp (-k ^ 2)) ^ 2| :=
              abs_sub _ _
          _ = (ρ * (1 - ρ) * (Real.exp l + Real.exp (-l)) * Real.exp (-k ^ 2)) *
                (1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2)) +
              (ρ * (1 - ρ) * |Real.exp l - Real.exp (-l)| * Real.exp (-k ^ 2)) *
                (ρ * (1 - ρ) * |Real.exp l - Real.exp (-l)| * Real.exp (-k ^ 2)) := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_mul, abs_mul, abs_mul,
                abs_of_pos hρ0, abs_of_pos (sub_pos.mpr hρ1),
                abs_of_pos (by positivity : 0 < Real.exp l + Real.exp (-l)),
                abs_of_pos hek_pos, abs_of_pos hden_pos]
              ring
          _ ≤ (ρ * (1 - ρ) * (Real.exp 1 + Real.exp 1) * Real.exp (-k ^ 2)) *
                (1 + ρ * (1 - ρ) * (Real.exp 1 + Real.exp 1)) +
              (ρ * (1 - ρ) * (Real.exp 1 + Real.exp 1) * 1) *
                (ρ * (1 - ρ) * (Real.exp 1 + Real.exp 1) * Real.exp (-k ^ 2)) := by
              gcongr
          _ = M * Real.exp (-1 * k ^ 2) := by
              rw [hk_eq]
              dsimp [M]
              ring
      exact hdiv_le.trans hnum_bound)
    hbound_int
    (Filter.Eventually.of_forall fun k l _ ↦ by
      have hden_pos : 0 < 1 + ssepCumulantWeight l ρ ρ * Real.exp (-k ^ 2) :=
        one_add_ssepCumulantWeight_pos hρ0 hρ1 hρ0 hρ1 l k
      have hd_diff : HasDerivAt (fun x : ℝ ↦ Real.exp x - Real.exp (-x))
          (Real.exp l + Real.exp (-l)) l := by
        have h1 := Real.hasDerivAt_exp l
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-l)) l :=
          (hasDerivAt_neg l).exp.congr_deriv (by ring)
        exact (h1.fun_sub h2).congr_deriv (by ring)
      have hd_num : HasDerivAt
          (fun x : ℝ ↦ ρ * (1 - ρ) * (Real.exp x - Real.exp (-x)) * Real.exp (-k ^ 2))
          (ρ * (1 - ρ) * (Real.exp l + Real.exp (-l)) * Real.exp (-k ^ 2)) l :=
        ((hd_diff.const_mul (ρ * (1 - ρ))).mul_const (Real.exp (-k ^ 2))).congr_deriv (by ring)
      have hd_exp_sum : HasDerivAt (fun x : ℝ ↦ Real.exp x + Real.exp (-x) - 2)
          (Real.exp l - Real.exp (-l)) l := by
        have h1 := Real.hasDerivAt_exp l
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-l)) l :=
          (hasDerivAt_neg l).exp.congr_deriv (by ring)
        exact ((h1.fun_add h2).sub_const 2).congr_deriv (by ring)
      have hd_den : HasDerivAt (fun x : ℝ ↦ 1 + ssepCumulantWeight x ρ ρ * Real.exp (-k ^ 2))
          (ρ * (1 - ρ) * (Real.exp l - Real.exp (-l)) * Real.exp (-k ^ 2)) l := by
        have hfun : (fun x : ℝ ↦ 1 + ssepCumulantWeight x ρ ρ * Real.exp (-k ^ 2)) =
            fun x : ℝ ↦ 1 + ρ * (1 - ρ) * (Real.exp x + Real.exp (-x) - 2) *
              Real.exp (-k ^ 2) := by
          ext x
          rw [ssepCumulantWeight_uniform]
        rw [hfun]
        exact (((hd_exp_sum.const_mul (ρ * (1 - ρ))).mul_const
          (Real.exp (-k ^ 2))).const_add 1).congr_deriv (by ring)
      exact (hd_num.div hd_den hden_pos.ne').congr_deriv (by
        dsimp [F'']
        ring))
  have hev : (fun lam ↦ deriv (fun l ↦ ssepSCGF l ρ ρ) lam) =ᶠ[𝓝 (0 : ℝ)]
      (fun lam ↦ (1 / Real.pi) * ∫ k : ℝ, F' lam k) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with lam hlam
    exact (hasDerivAt_ssepSCGF_uniform_ball hρ0 hρ1 hlam).deriv
  have hderiv_val : (1 / Real.pi) * ∫ k : ℝ, F'' 0 k =
      2 * ρ * (1 - ρ) / Real.sqrt Real.pi := by
    have hF''0 : F'' 0 = fun k : ℝ ↦ (2 * (ρ * (1 - ρ))) * Real.exp (-1 * k ^ 2) := by
      ext k
      simp [F'', ssepCumulantWeight]
      ring
    rw [hF''0, integral_const_mul, integral_gaussian (1 : ℝ), div_one]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    calc
      (1 / Real.pi) * (2 * (ρ * (1 - ρ)) * Real.sqrt Real.pi)
        = (2 * ρ * (1 - ρ) * Real.sqrt Real.pi) / (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
            rw [Real.mul_self_sqrt hpi_pos.le]
            ring
      _ = 2 * ρ * (1 - ρ) / Real.sqrt Real.pi := by
            field_simp [hsqrt_ne]
  rw [← hderiv_val]
  exact (hres.2.const_mul (1 / Real.pi)).congr_of_eventuallyEq hev

/-- **Second current cumulant in the SSPEP** via the `N^{3/2}` scaling relation:
for `0 < N` and `0 < ρ < N`, `∂_λ^2 μ_SSPEP(0, ρ, ρ) = 2ρ(N - ρ) / √(π N)`, matching
`singleFileCurrentVarCoeff (sspepDiffusivity N) (sspepMobility N ρ)`. -/
theorem hasDerivAt_deriv_sspepSCGF_zero {N ρ : ℝ} (hN : 0 < N) (hρ0 : 0 < ρ) (hρN : ρ < N) :
    HasDerivAt (fun lam ↦ deriv (fun l ↦ sspepSCGF N l ρ ρ) lam)
      (singleFileCurrentVarCoeff (sspepDiffusivity N) (sspepMobility N ρ)) 0 := by
  have hq0 : 0 < ρ / N := div_pos hρ0 hN
  have hq1 : ρ / N < 1 := (div_lt_one hN).mpr hρN
  have hssep := hasDerivAt_deriv_ssepSCGF_zero hq0 hq1
  have hderiv_eq : (fun lam ↦ deriv (fun l ↦ sspepSCGF N l ρ ρ) lam) =ᶠ[𝓝 (0 : ℝ)]
      fun lam ↦ N ^ ((3 : ℝ) / 2) * deriv (fun l ↦ ssepSCGF l (ρ / N) (ρ / N)) lam := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with lam hlam
    have hdiff : DifferentiableAt ℝ (fun l ↦ ssepSCGF l (ρ / N) (ρ / N)) lam :=
      (hasDerivAt_ssepSCGF_uniform_ball hq0 hq1 hlam).differentiableAt
    simp only [sspepSCGF_apply]
    exact deriv_const_mul (N ^ ((3 : ℝ) / 2)) hdiff
  refine (hssep.const_mul (N ^ ((3 : ℝ) / 2))).congr_of_eventuallyEq hderiv_eq |>.congr_deriv ?_
  have hN_ne : N ≠ 0 := hN.ne'
  have hsqrtN_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hsqrtPi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [← sspep_spacetime_jacobian hN, singleFileCurrentVarCoeff_apply, sspepDiffusivity_apply,
    sspepMobility_apply, Real.sqrt_mul Real.pi_pos.le]
  field_simp [hN_ne, hsqrtN_ne, hsqrtPi_ne]
  rw [Real.sq_sqrt hN.le]

/-! ### 4. Smoothly Varying External Potential Drift (`eq:fhd_general_drift`) -/

/-- Effective hydrodynamic MSRJD Hamiltonian density with a smoothly varying external potential
`U(x) = u(x / ℓ)`:
`ℋ_u(ρ, ∂_x ρ, ∂_x \hat{ρ}, u') = ∂_x \hat{ρ} ((σ(ρ)/2) ∂_x \hat{ρ} - D(ρ) ∂_x ρ - σ(ρ) u')`. -/
@[expose] def driftHydroHamiltonianDensity (D σ : ℝ → ℝ) (ρ dρ dρHat du : ℝ) : ℝ :=
  dρHat * ((σ ρ / 2) * dρHat - D ρ * dρ - σ ρ * du)

/-- Unapplied definition of `driftHydroHamiltonianDensity`. -/
theorem driftHydroHamiltonianDensity_def (D σ : ℝ → ℝ) :
    driftHydroHamiltonianDensity D σ =
      fun ρ dρ dρHat du ↦ dρHat * ((σ ρ / 2) * dρHat - D ρ * dρ - σ ρ * du) :=
  rfl

/-- Evaluation of `driftHydroHamiltonianDensity`. -/
@[simp]
theorem driftHydroHamiltonianDensity_apply (D σ : ℝ → ℝ) (ρ dρ dρHat du : ℝ) :
    driftHydroHamiltonianDensity D σ ρ dρ dρHat du =
      dρHat * ((σ ρ / 2) * dρHat - D ρ * dρ - σ ρ * du) :=
  rfl

/-- Reduction of `driftHydroHamiltonianDensity` to `hydroHamiltonianDensity` when `u'(x) = 0`. -/
theorem driftHydroHamiltonianDensity_zero (D σ : ℝ → ℝ) (ρ dρ dρHat : ℝ) :
    driftHydroHamiltonianDensity D σ ρ dρ dρHat 0 =
      hydroHamiltonianDensity D σ ρ dρ dρHat := by
  simp [driftHydroHamiltonianDensity_apply, hydroHamiltonianDensity_apply]

/-- Under the fluctuation-dissipation relation `2 D(ρ) = σ(ρ) f''(ρ)`, the deterministic external-
potential drift current factorizes as
`D(ρ) ∂_x ρ + σ(ρ) u'(x) = (σ(ρ) / 2) (f''(ρ) ∂_x ρ + 2 u'(x))`, so it vanishes identically at
the local chemical-potential equilibrium `∂_x (f'(ρ(x)) + 2 u(x)) = 0`. -/
theorem fdr_externalDrift_boltzmann_stationarity {D σ f' f'' ρ_x u : ℝ → ℝ}
    {x ρ dρ du : ℝ} (hρ : ρ_x x = ρ) (hfdr : 2 * D ρ = σ ρ * f'' ρ)
    (hf' : HasDerivAt f' (f'' ρ) ρ) (hρ_x : HasDerivAt ρ_x dρ x) (hu : HasDerivAt u du x) :
    D ρ * dρ + σ ρ * du = (σ ρ / 2) * (f'' ρ * dρ + 2 * du) ∧
      (HasDerivAt (fun y ↦ f' (ρ_x y) + 2 * u y) 0 x → D ρ * dρ + σ ρ * du = 0) := by
  have hfac : D ρ * dρ + σ ρ * du = (σ ρ / 2) * (f'' ρ * dρ + 2 * du) := by
    calc
      D ρ * dρ + σ ρ * du = ((2 * D ρ) / 2) * dρ + σ ρ * du := by ring
      _ = ((σ ρ * f'' ρ) / 2) * dρ + σ ρ * du := by rw [hfdr]
      _ = (σ ρ / 2) * (f'' ρ * dρ + 2 * du) := by ring
  refine ⟨hfac, fun hstat ↦ ?_⟩
  have h1 : HasDerivAt (fun y ↦ f' (ρ_x y)) (f'' ρ * dρ) x :=
    HasDerivAt.comp x (hρ ▸ hf') hρ_x
  have hcomp : HasDerivAt (fun y ↦ f' (ρ_x y) + 2 * u y) (f'' ρ * dρ + 2 * du) x :=
    h1.fun_add (hu.const_mul 2)
  have hzero : f'' ρ * dρ + 2 * du = 0 := hcomp.unique hstat
  rw [hfac, hzero, mul_zero]

end Papers.arxiv_2601_02319
