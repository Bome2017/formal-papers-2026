module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, "The Naito--Okuda--Ouyang Biconcave
   Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
   Residues", arXiv:2609.28278, https://arxiv.org/abs/2609.28278. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28278.ProfileAsymptotics

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Isothermal Coordinates, Unbranched Multiplicity, and Intrinsic Cone Geometry

Formalization of Section 3.2, Section 3.4 (branched Gauss--Bonnet multiplicity correction), and
Appendix B of Hao Wu, *The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile as a
Finite-Energy Unbranched Weak Immersion with Point-Force Residues*
(`JCP_rev10b-3-2-2.tex`, `arXiv:2609.28278`).

## Main declarations

- **Isothermal and intrinsic metric quantities**: `isothermalRadialFactor`, `isothermalRadius`,
  `isothermalConformalFactor`, `nooGeodesicRadius`, `nooCircumference`, `axisymPolarMetric`,
  `isothermalPolarMetric`.
- **Asymptotics and exact isothermal ODE**: `isBigO_inv_nooCosPsi_sub_one`,
  `intervalIntegrable_isothermalIntegrand`, `intervalIntegrable_inv_nooCosPsi`,
  `isBigO_isothermalRadialFactor`, `isBigO_log_isothermalRadius_div`,
  `isBigO_isothermalRadius_rel`, `tendsto_isothermalConformalFactor`,
  `tendsto_exp_isothermalConformalFactor`, `exists_bound_isothermalConformalFactor`,
  `hasDerivAt_isothermalRadius`, `fderiv_isothermalChart`, `pullback_isothermalPolarMetric_eq`.
- **Branch multiplicity `n = 1`, flat polar remark, and Gauss--Bonnet branch term**:
  `branchMultiplicity_eq_one`, `branchMultiplicity_nat_eq_one`, `fderiv_flatPolarLogChart`,
  `flatPolar_logRadius_metric`, `branchedGaussBonnet_rhs_eq_two_pi_mul_euler`.
- **Absence of an intrinsic cone defect (Appendix B)**: `isBigO_metric_rho_rho`,
  `isBigO_nooGeodesicRadius_sub`, `isBigO_circumference_div_geodesicRadius`,
  `tendsto_circumference_div_geodesicRadius`.

## Source correspondence

- Section 3.2 (`\label{sec:nobranch}`, lines 421–455): `\eqref{eq:isothermal}` through
  `\eqref{eq:branchform}` and flat polar coordinate remark.
- Section 3.4 (`\label{sec:weak}`, `\eqref{eq:branchedGB}`, lines 477–481):
  `branchedGaussBonnet_rhs_eq_two_pi_mul_euler`.
- Appendix B (lines 528–537, absence of an intrinsic cone defect):
  `isBigO_metric_rho_rho`, `isBigO_nooGeodesicRadius_sub`,
  `isBigO_circumference_div_geodesicRadius`, `tendsto_circumference_div_geodesicRadius`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_28278

open Asymptotics Filter MeasureTheory Set Topology
open scoped Matrix

/-! ### Definitions and basic evaluation API -/

/-- Logarithmic correction integral `∫₀^ρ ((1 / cos ψ(t) - 1) / t) dt`. -/
noncomputable def isothermalRadialFactor (c₀ ρB ρ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ρ, (1 / nooCosPsi c₀ ρB t - 1) / t

/-- Defining equation for `isothermalRadialFactor`. -/
theorem isothermalRadialFactor_def (c₀ ρB ρ : ℝ) :
    isothermalRadialFactor c₀ ρB ρ = ∫ t in (0 : ℝ)..ρ, (1 / nooCosPsi c₀ ρB t - 1) / t := by rfl

@[simp, grind =]
theorem isothermalRadialFactor_zero (c₀ ρB : ℝ) :
    isothermalRadialFactor c₀ ρB 0 = 0 := by
  simp [isothermalRadialFactor_def]

/-- Isothermal radius `r(ρ) = C ρ exp(isothermalRadialFactor c₀ ρB ρ)`. -/
noncomputable def isothermalRadius (c₀ ρB C ρ : ℝ) : ℝ :=
  C * ρ * Real.exp (isothermalRadialFactor c₀ ρB ρ)

/-- Defining equation for `isothermalRadius`. -/
theorem isothermalRadius_def (c₀ ρB C ρ : ℝ) :
    isothermalRadius c₀ ρB C ρ = C * ρ * Real.exp (isothermalRadialFactor c₀ ρB ρ) := by rfl

@[simp, grind =]
theorem isothermalRadius_zero (c₀ ρB C : ℝ) :
    isothermalRadius c₀ ρB C 0 = 0 := by
  simp [isothermalRadius_def]

/-- Positivity of `isothermalRadius` when `0 < C` and `0 < ρ`. -/
theorem isothermalRadius_pos {c₀ ρB C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) :
    0 < isothermalRadius c₀ ρB C ρ := by
  rw [isothermalRadius_def]
  exact mul_pos (mul_pos hC hρ) (Real.exp_pos _)

/-- Conformal factor `λ(ρ) = log(ρ / r(ρ))`, so `e^λ = ρ / r`. -/
noncomputable def isothermalConformalFactor (c₀ ρB C ρ : ℝ) : ℝ :=
  Real.log (ρ / isothermalRadius c₀ ρB C ρ)

/-- Defining equation for `isothermalConformalFactor`. -/
theorem isothermalConformalFactor_def (c₀ ρB C ρ : ℝ) :
    isothermalConformalFactor c₀ ρB C ρ = Real.log (ρ / isothermalRadius c₀ ρB C ρ) := by rfl

/-- Exact identity `exp(λ(ρ)) = ρ / r(ρ)` for `0 < C` and `0 < ρ`. -/
theorem exp_isothermalConformalFactor {c₀ ρB C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) :
    Real.exp (isothermalConformalFactor c₀ ρB C ρ) = ρ / isothermalRadius c₀ ρB C ρ := by
  rw [isothermalConformalFactor_def]
  exact Real.exp_log (div_pos hρ (isothermalRadius_pos hC hρ))

/-- Intrinsic geodesic radius `s(ρ) = ∫₀^ρ (1 / cos ψ(t)) dt`. -/
noncomputable def nooGeodesicRadius (c₀ ρB ρ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ρ, 1 / nooCosPsi c₀ ρB t

/-- Defining equation for `nooGeodesicRadius`. -/
theorem nooGeodesicRadius_def (c₀ ρB ρ : ℝ) :
    nooGeodesicRadius c₀ ρB ρ = ∫ t in (0 : ℝ)..ρ, 1 / nooCosPsi c₀ ρB t := by rfl

@[simp, grind =]
theorem nooGeodesicRadius_zero (c₀ ρB : ℝ) :
    nooGeodesicRadius c₀ ρB 0 = 0 := by
  simp [nooGeodesicRadius_def]

/-- Exact circumference `2π ρ` of the parallel circle of cylindrical radius `ρ`. -/
noncomputable def nooCircumference (ρ : ℝ) : ℝ :=
  2 * Real.pi * ρ

/-- Defining equation for `nooCircumference`. -/
theorem nooCircumference_def (ρ : ℝ) :
    nooCircumference ρ = 2 * Real.pi * ρ := by rfl

@[simp, grind =]
theorem nooCircumference_zero : nooCircumference 0 = 0 := by
  simp [nooCircumference_def]

/-- Axisymmetric metric tensor `diag(sec² ψ(ρ), ρ²)` in `(ρ, φ)` polar coordinates. -/
noncomputable def axisymPolarMetric (c₀ ρB ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 / (1 - nooQ c₀ ρB ρ ^ 2), ρ ^ 2]

/-- Defining equation for `axisymPolarMetric`. -/
theorem axisymPolarMetric_def (c₀ ρB ρ : ℝ) :
    axisymPolarMetric c₀ ρB ρ = Matrix.diagonal ![1 / (1 - nooQ c₀ ρB ρ ^ 2), ρ ^ 2] := by rfl

@[simp]
theorem axisymPolarMetric_zero_zero (c₀ ρB ρ : ℝ) :
    axisymPolarMetric c₀ ρB ρ 0 0 = 1 / (1 - nooQ c₀ ρB ρ ^ 2) := by
  simp [axisymPolarMetric_def]

@[simp]
theorem axisymPolarMetric_one_one (c₀ ρB ρ : ℝ) :
    axisymPolarMetric c₀ ρB ρ 1 1 = ρ ^ 2 := by
  simp [axisymPolarMetric_def]

@[simp]
theorem axisymPolarMetric_zero_one (c₀ ρB ρ : ℝ) :
    axisymPolarMetric c₀ ρB ρ 0 1 = 0 := by
  simp [axisymPolarMetric_def]

@[simp]
theorem axisymPolarMetric_one_zero (c₀ ρB ρ : ℝ) :
    axisymPolarMetric c₀ ρB ρ 1 0 = 0 := by
  simp [axisymPolarMetric_def]

/-- Conformal polar metric tensor `exp(2λ) • diag(1, r²)` in isothermal `(r, φ)` coordinates. -/
noncomputable def isothermalPolarMetric (c₀ ρB C ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp (2 * isothermalConformalFactor c₀ ρB C ρ) •
    Matrix.diagonal ![1, isothermalRadius c₀ ρB C ρ ^ 2]

/-- Defining equation for `isothermalPolarMetric`. -/
theorem isothermalPolarMetric_def (c₀ ρB C ρ : ℝ) :
    isothermalPolarMetric c₀ ρB C ρ =
      Real.exp (2 * isothermalConformalFactor c₀ ρB C ρ) •
        Matrix.diagonal ![1, isothermalRadius c₀ ρB C ρ ^ 2] := by rfl

/-! ### Private analytic helpers -/

private lemma measurable_nooCosPsi (c₀ ρB : ℝ) : Measurable (nooCosPsi c₀ ρB) := by
  have hq : Measurable (nooQ c₀ ρB) := by
    have hfn : nooQ c₀ ρB = fun t : ℝ ↦ c₀ * t * Real.log (t / ρB) :=
      funext fun t ↦ by rw [nooQ_def, nooLog_def]
    rw [hfn]
    exact (measurable_const.mul measurable_id).mul
      (Real.measurable_log.comp (measurable_id.div_const ρB))
  have hfn : nooCosPsi c₀ ρB = fun t ↦ Real.sqrt (1 - nooQ c₀ ρB t ^ 2) :=
    funext (nooCosPsi_def c₀ ρB)
  rw [hfn]
  exact Real.continuous_sqrt.measurable.comp (measurable_const.sub (hq.pow_const 2))

private lemma sq_le_quarter_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : x ^ 2 ≤ 1 / 4 := by
  rw [← sq_abs x]
  nlinarith [abs_nonneg x]

private lemma log_div_le_neg_one {ρ ρB : ℝ} (hρ : 0 < ρ) (hρB : 0 < ρB)
    (hρexp : ρ ≤ ρB * Real.exp (-1)) : nooLog ρB ρ ≤ -1 := by
  rw [nooLog_def]
  have hdiv : ρ / ρB ≤ Real.exp (-1) := (div_le_iff₀ hρB).2 (by linarith)
  calc
    Real.log (ρ / ρB) ≤ Real.log (Real.exp (-1)) := Real.log_le_log (div_pos hρ hρB) hdiv
    _ = -1 := Real.log_exp (-1)

private lemma tendsto_sq_mul_nooLog_sq_nhdsGT_zero {ρB : ℝ} (hρB : 0 < ρB) :
    Tendsto (fun ρ ↦ ρ ^ 2 * nooLog ρB ρ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hbase := tendsto_nooQ_zero 1 hρB
  have hsq : Tendsto (fun ρ ↦ nooQ 1 ρB ρ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hbase.pow 2
  refine hsq.congr fun ρ ↦ ?_
  rw [nooQ_def]
  ring

private lemma inv_sqrt_one_sub_sub_one_bounds {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 3 / 4) :
    0 ≤ 1 / Real.sqrt (1 - u) - 1 ∧ 1 / Real.sqrt (1 - u) - 1 ≤ 2 * u := by
  have hs_lo : (1 / 2 : ℝ) ≤ Real.sqrt (1 - u) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hs_pos : 0 < Real.sqrt (1 - u) := by linarith
  have hs_sq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have heq : 1 / Real.sqrt (1 - u) - 1 = u / (Real.sqrt (1 - u) * (1 + Real.sqrt (1 - u))) := by
    have hdenom : 1 + Real.sqrt (1 - u) ≠ 0 := by linarith
    field_simp [hs_pos.ne', hdenom]
    nlinarith [hs_sq]
  rw [heq]
  have hprod : (1 / 2 : ℝ) ≤ Real.sqrt (1 - u) * (1 + Real.sqrt (1 - u)) := by nlinarith
  refine ⟨div_nonneg hu₀ (by positivity), ?_⟩
  calc
    u / (Real.sqrt (1 - u) * (1 + Real.sqrt (1 - u)))
      ≤ u / (1 / 2) := div_le_div_of_nonneg_left hu₀ (by norm_num) hprod
    _ = 2 * u := by ring

private lemma inv_sqrt_one_sub_sub_one_le_of_le {u qmax : ℝ} (hu₀ : 0 ≤ u)
    (huq : u ≤ qmax ^ 2) (hqmax : qmax ^ 2 < 1) :
    0 ≤ 1 / Real.sqrt (1 - u) - 1 ∧
      1 / Real.sqrt (1 - u) - 1 ≤
        u / (Real.sqrt (1 - qmax ^ 2) * (1 + Real.sqrt (1 - qmax ^ 2))) := by
  have hm_pos : 0 < Real.sqrt (1 - qmax ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hs_ge : Real.sqrt (1 - qmax ^ 2) ≤ Real.sqrt (1 - u) := Real.sqrt_le_sqrt (by linarith)
  have hs_pos : 0 < Real.sqrt (1 - u) := by linarith
  have hs_sq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have heq : 1 / Real.sqrt (1 - u) - 1 = u / (Real.sqrt (1 - u) * (1 + Real.sqrt (1 - u))) := by
    have hdenom : 1 + Real.sqrt (1 - u) ≠ 0 := by linarith
    field_simp [hs_pos.ne', hdenom]
    nlinarith [hs_sq]
  rw [heq]
  have hprod : Real.sqrt (1 - qmax ^ 2) * (1 + Real.sqrt (1 - qmax ^ 2)) ≤
      Real.sqrt (1 - u) * (1 + Real.sqrt (1 - u)) := by nlinarith
  exact ⟨div_nonneg hu₀ (by positivity), div_le_div_of_nonneg_left hu₀ (by positivity) hprod⟩

private lemma mul_nooLog_sq_le {t ρ ρB : ℝ} (ht : 0 < t) (htρ : t ≤ ρ) (hρB : 0 < ρB) :
    t * nooLog ρB t ^ 2 ≤ 8 * (ρ ^ 2 / ρB + ρB) := by
  rw [nooLog_def]
  let u : ℝ := Real.sqrt (t / ρB)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos ht hρB)
  have hu_sq : u ^ 2 = t / ρB := Real.sq_sqrt (div_pos ht hρB).le
  have hlog : Real.log (t / ρB) = 2 * Real.log u := by
    rw [← hu_sq, Real.log_pow]; norm_num
  have hlog_abs : |Real.log u| ≤ u + u⁻¹ := by
    have h1 : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    have h2 : -Real.log u ≤ u⁻¹ := by
      rw [← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)).trans (by linarith)
    exact abs_le.mpr ⟨by linarith [hu_pos], by linarith [inv_pos.mpr hu_pos]⟩
  have hsq : Real.log (t / ρB) ^ 2 ≤ 8 * (t / ρB + ρB / t) := by
    have hsum_sq : (u + u⁻¹) ^ 2 ≤ 2 * (u ^ 2 + (u⁻¹) ^ 2) := by nlinarith [sq_nonneg (u - u⁻¹)]
    have h1 : Real.log (t / ρB) ^ 2 = 4 * |Real.log u| ^ 2 := by rw [hlog, sq_abs]; ring
    have h2 : |Real.log u| ^ 2 ≤ (u + u⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlog_abs 2
    have hinv_sq : (u⁻¹) ^ 2 = ρB / t := by rw [inv_pow, hu_sq, inv_div]
    linarith [h1, h2, hsum_sq, hu_sq, hinv_sq]
  have hmul : t * Real.log (t / ρB) ^ 2 ≤ 8 * (t ^ 2 / ρB + ρB) := by
    calc
      t * Real.log (t / ρB) ^ 2 ≤ t * (8 * (t / ρB + ρB / t)) :=
        mul_le_mul_of_nonneg_left hsq ht.le
      _ = 8 * (t ^ 2 / ρB + ρB) := by field_simp [ht.ne']
  have hdiv : t ^ 2 / ρB ≤ ρ ^ 2 / ρB :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.le htρ 2) hρB.le
  linarith

private lemma intervalIntegrable_sq_mul_nooLog_sq {ρB ρ : ℝ} (hρB : 0 < ρB) :
    IntervalIntegrable (fun t ↦ t ^ 2 * nooLog ρB t ^ 2) volume 0 ρ := by
  have hcont : Continuous (fun t : ℝ ↦ t ^ 2 * nooLog ρB t ^ 2) := by
    have hfn : (fun t : ℝ ↦ t ^ 2 * nooLog ρB t ^ 2) = fun t ↦ nooQ 1 ρB t ^ 2 := by
      ext t; rw [nooQ_def]; ring
    rw [hfn]
    exact (continuous_nooQ 1 hρB).pow 2
  exact hcont.intervalIntegrable 0 ρ

private lemma integral_sq_mul_nooLog_sq {ρB ρ : ℝ} (hρB : 0 < ρB) (hρ : 0 < ρ) :
    ∫ t in (0 : ℝ)..ρ, t ^ 2 * nooLog ρB t ^ 2 =
      ρ ^ 3 * (nooLog ρB ρ ^ 2 / 3 - 2 * nooLog ρB ρ / 9 + 2 / 27) := by
  let F : ℝ → ℝ := fun t ↦ t ^ 3 * (nooLog ρB t ^ 2 / 3 - 2 * nooLog ρB t / 9 + 2 / 27)
  have hderiv : ∀ t ∈ Ioo 0 ρ, HasDerivAt F (t ^ 2 * nooLog ρB t ^ 2) t := by
    intro t ht
    have hL := (hasDerivAt_nooLog hρB ht.1).congr_deriv (one_div t)
    have hL2 : HasDerivAt (fun x ↦ nooLog ρB x ^ 2) (2 * nooLog ρB t * t⁻¹) t :=
      (hL.fun_pow 2).congr_deriv (by norm_num)
    have hpoly := ((hL2.div_const 3).sub ((hL.const_mul 2).div_const 9)).add_const (2 / 27)
    have ht3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t :=
      (hasDerivAt_pow 3 t).congr_deriv (by norm_num)
    have hsimp : 3 * t ^ 2 * (nooLog ρB t ^ 2 / 3 - 2 * nooLog ρB t / 9 + 2 / 27) +
        t ^ 3 * ((2 * nooLog ρB t * t⁻¹) / 3 - 2 * t⁻¹ / 9) = t ^ 2 * nooLog ρB t ^ 2 := by
      field_simp [ht.1.ne']; ring
    exact (ht3.fun_mul hpoly).congr_deriv hsimp
  have hbase := tendsto_nooQ_zero 1 hρB
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
  have ha : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hrw : F = fun t ↦
        t * nooQ 1 ρB t ^ 2 / 3 - 2 * t ^ 2 * nooQ 1 ρB t / 9 + 2 * t ^ 3 / 27 :=
      funext fun t ↦ by dsimp only [F]; rw [nooQ_def]; ring
    rw [hrw]
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, zero_div,
      sub_zero, add_zero] using
      (((hid.mul (hbase.pow 2)).div_const 3).sub
        ((((hid.pow 2).const_mul 2).mul hbase).div_const 9)).add
        (((hid.pow 3).const_mul 2).div_const 27)
  have hcontF : ContinuousAt F ρ := by
    have hL := (hasDerivAt_nooLog hρB hρ).continuousAt
    exact (continuousAt_id.pow 3).mul
      ((((hL.pow 2).div_const 3).sub ((continuousAt_const.mul hL).div_const 9)).add
        continuousAt_const)
  simpa only [F, sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    hρ hderiv (intervalIntegrable_sq_mul_nooLog_sq hρB) ha hcontF.continuousWithinAt.tendsto

private lemma inv_nooCosPsi_sub_one_bounds {c₀ ρB R t : ℝ} (ht₀ : 0 ≤ t) (htR : t ≤ R)
    (hR : ∀ x ∈ Ioc 0 R, |nooQ c₀ ρB x| ≤ 1 / 2) :
    0 ≤ 1 / nooCosPsi c₀ ρB t - 1 ∧
      1 / nooCosPsi c₀ ρB t - 1 ≤ 2 * c₀ ^ 2 * (t ^ 2 * nooLog ρB t ^ 2) := by
  rcases ht₀.eq_or_lt with rfl | htpos
  · simp [nooCosPsi_zero]
  have hqt : nooQ c₀ ρB t ^ 2 ≤ 3 / 4 :=
    (sq_le_quarter_of_abs_le_half (hR t ⟨htpos, htR⟩)).trans (by norm_num)
  have hb := inv_sqrt_one_sub_sub_one_bounds (sq_nonneg _) hqt
  rw [nooCosPsi_def]
  refine ⟨hb.1, ?_⟩
  calc
    1 / Real.sqrt (1 - nooQ c₀ ρB t ^ 2) - 1 ≤ 2 * nooQ c₀ ρB t ^ 2 := hb.2
    _ = 2 * c₀ ^ 2 * (t ^ 2 * nooLog ρB t ^ 2) := by rw [nooQ_def]; ring

private lemma fderiv_radialChart_matrix {f : ℝ → ℝ} {f' ρ φ : ℝ} (hf : HasDerivAt f f' ρ) :
    LinearMap.toMatrix'
      ((fderiv ℝ (fun p : Fin 2 → ℝ ↦ ![f (p 0), p 1]) ![ρ, φ] :
        (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      Matrix.diagonal ![f', 1] := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (Matrix.toLin' (Matrix.diagonal ![f', 1])).toContinuousLinearMap
  have hf_fderiv : HasFDerivAt (fun p : Fin 2 → ℝ ↦ ![f (p 0), p 1]) L ![ρ, φ] := by
    rw [hasFDerivAt_pi', Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · have h0 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ f (p 0))
          (f' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) ![ρ, φ] :=
        hf.comp_hasFDerivAt ![ρ, φ]
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
      exact h0.congr_fderiv (by ext v; simp [L, Matrix.mulVec_diagonal])
    · have h1 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ p 1)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) ![ρ, φ] :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
      exact h1.congr_fderiv (by ext v; simp [L, Matrix.mulVec_diagonal])
  rw [hf_fderiv.fderiv]
  exact LinearMap.toMatrix'_toLin' (Matrix.diagonal ![f', 1])

/-! ### Asymptotics and exact isothermal ODE -/

/-- Asymptotic expansion `1 / cos ψ(ρ) - 1 = O(ρ² L(ρ)²)` as `ρ → 0⁺` when `ρB > 0`. -/
theorem isBigO_inv_nooCosPsi_sub_one (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) :
    (fun ρ ↦ 1 / nooCosPsi c₀ ρB ρ - 1) =O[𝓝[>] 0] fun ρ ↦ ρ ^ 2 * nooLog ρB ρ ^ 2 := by
  obtain ⟨R, hR0, hR⟩ := exists_nooRadius c₀ hρB (qmax := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine isBigO_iff.2 ⟨2 * c₀ ^ 2, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hR0] with ρ hρ
  have hbounds := inv_nooCosPsi_sub_one_bounds hρ.1.le hρ.2 hR
  rw [Real.norm_of_nonneg hbounds.1, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact hbounds.2

/-- Integrability of the isothermal integrand `(1 / cos ψ(t) - 1) / t` on `[0, ρ]` when
`0 < ρB`, `0 ≤ ρ ≤ R`, and `|q(t)| ≤ qmax < 1` on `(0, R]`. -/
theorem intervalIntegrable_isothermalIntegrand {c₀ ρB R qmax ρ : ℝ}
    (hρB : 0 < ρB) (hρ₀ : 0 ≤ ρ) (hρR : ρ ≤ R)
    (hq : ∀ t ∈ Ioc 0 R, |nooQ c₀ ρB t| ≤ qmax) (hqmax : qmax < 1) :
    IntervalIntegrable (fun t ↦ (1 / nooCosPsi c₀ ρB t - 1) / t) volume 0 ρ := by
  rcases hρ₀.eq_or_lt with rfl | hρpos
  · exact IntervalIntegrable.refl
  have hqmax_nn : 0 ≤ qmax := (abs_nonneg _).trans (hq ρ ⟨hρpos, hρR⟩)
  have hqmax2 : qmax ^ 2 < 1 := by nlinarith
  let denom : ℝ := Real.sqrt (1 - qmax ^ 2) * (1 + Real.sqrt (1 - qmax ^ 2))
  have hdenom_pos : 0 < denom := by
    have hs : 0 < Real.sqrt (1 - qmax ^ 2) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hmeas : Measurable (fun t : ℝ ↦ (1 / nooCosPsi c₀ ρB t - 1) / t) :=
    ((measurable_const.div (measurable_nooCosPsi c₀ ρB)).sub measurable_const).div measurable_id
  let C : ℝ := c₀ ^ 2 / denom * (8 * (ρ ^ 2 / ρB + ρB))
  refine (intervalIntegrable_const (c := C)).mono_fun' hmeas.aestronglyMeasurable ?_
  rw [uIoc_of_le hρ₀]
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
  have hqt : nooQ c₀ ρB t ^ 2 ≤ qmax ^ 2 := by
    rw [← sq_abs (nooQ c₀ ρB t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hq t ⟨ht.1, ht.2.trans hρR⟩) 2
  have hb := inv_sqrt_one_sub_sub_one_le_of_le (sq_nonneg _) hqt hqmax2
  dsimp only
  rw [nooCosPsi_def, Real.norm_of_nonneg (div_nonneg hb.1 ht.1.le)]
  calc
    (1 / Real.sqrt (1 - nooQ c₀ ρB t ^ 2) - 1) / t
      ≤ (nooQ c₀ ρB t ^ 2 / denom) / t := div_le_div_of_nonneg_right hb.2 ht.1.le
    _ = c₀ ^ 2 / denom * (t * nooLog ρB t ^ 2) := by
        rw [nooQ_def]; field_simp [ht.1.ne', hdenom_pos.ne']
    _ ≤ C := mul_le_mul_of_nonneg_left (mul_nooLog_sq_le ht.1 ht.2 hρB)
        (div_nonneg (sq_nonneg _) hdenom_pos.le)

/-- Integrability of `1 / cos ψ(t)` on `[0, ρ]` when `0 ≤ ρ ≤ R` and `|q(t)| ≤ qmax < 1` on
`(0, R]`. -/
theorem intervalIntegrable_inv_nooCosPsi {c₀ ρB R qmax ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρR : ρ ≤ R)
    (hq : ∀ t ∈ Ioc 0 R, |nooQ c₀ ρB t| ≤ qmax) (hqmax : qmax < 1) :
    IntervalIntegrable (fun t ↦ 1 / nooCosPsi c₀ ρB t) volume 0 ρ := by
  rcases hρ₀.eq_or_lt with rfl | hρpos
  · exact IntervalIntegrable.refl
  have hqmax_nn : 0 ≤ qmax := (abs_nonneg _).trans (hq ρ ⟨hρpos, hρR⟩)
  have hqmax2 : qmax ^ 2 < 1 := by nlinarith
  have hm_pos : 0 < Real.sqrt (1 - qmax ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hmeas : Measurable (fun t : ℝ ↦ 1 / nooCosPsi c₀ ρB t) :=
    measurable_const.div (measurable_nooCosPsi c₀ ρB)
  refine (intervalIntegrable_const (c := 1 / Real.sqrt (1 - qmax ^ 2))).mono_fun'
    hmeas.aestronglyMeasurable ?_
  rw [uIoc_of_le hρ₀]
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
  have hqt : nooQ c₀ ρB t ^ 2 ≤ qmax ^ 2 := by
    rw [← sq_abs (nooQ c₀ ρB t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hq t ⟨ht.1, ht.2.trans hρR⟩) 2
  have hlo : Real.sqrt (1 - qmax ^ 2) ≤ nooCosPsi c₀ ρB t := by
    rw [nooCosPsi_def]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 < nooCosPsi c₀ ρB t := lt_of_lt_of_le hm_pos hlo
  dsimp only
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr hpos.le)]
  exact one_div_le_one_div_of_le hm_pos hlo

/-- Asymptotic estimate `∫₀^ρ ((1 / cos ψ(t) - 1) / t) dt = O(ρ² L(ρ)²)` as `ρ → 0⁺`. -/
theorem isBigO_isothermalRadialFactor (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) :
    isothermalRadialFactor c₀ ρB =O[𝓝[>] 0] fun ρ ↦ ρ ^ 2 * nooLog ρB ρ ^ 2 := by
  obtain ⟨R, hRpos, hR⟩ := exists_nooRadius c₀ hρB (qmax := 1 / 2) ⟨by norm_num, by norm_num⟩
  let δ : ℝ := min R (ρB * Real.exp (-1))
  have hδpos : 0 < δ := lt_min hRpos (mul_pos hρB (Real.exp_pos _))
  refine isBigO_iff.2 ⟨5 / 2 * c₀ ^ 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδpos] with ρ hρ
  have hρR : ρ ≤ R := hρ.2.le.trans (min_le_left _ _)
  have hlog_le := log_div_le_neg_one hρ.1 hρB (hρ.2.le.trans (min_le_right _ _))
  have hf_int := intervalIntegrable_isothermalIntegrand hρB hρ.1.le hρR hR (by norm_num)
  have hg_int : IntervalIntegrable (fun t ↦ 2 * c₀ ^ 2 * (t * nooLog ρB t ^ 2)) volume 0 ρ := by
    have hbase : IntervalIntegrable (fun t ↦ t * |nooLog ρB t| ^ (2 : ℝ)) volume 0 ρ :=
      intervalIntegrable_mul_abs_nooLog_rpow (by norm_num) hρB hρ.1
    refine (hbase.const_mul (2 * c₀ ^ 2)).congr fun t _ ↦ ?_
    rw [Real.rpow_two, sq_abs]
  have hpt : ∀ t ∈ Icc 0 ρ,
      0 ≤ (1 / nooCosPsi c₀ ρB t - 1) / t ∧
        (1 / nooCosPsi c₀ ρB t - 1) / t ≤ 2 * c₀ ^ 2 * (t * nooLog ρB t ^ 2) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | htpos
    · simp only [div_zero, le_refl, zero_mul, mul_zero, and_self]
    have hb := inv_nooCosPsi_sub_one_bounds ht.1 (ht.2.trans hρR) hR
    refine ⟨div_nonneg hb.1 htpos.le, ?_⟩
    calc
      (1 / nooCosPsi c₀ ρB t - 1) / t
        ≤ (2 * c₀ ^ 2 * (t ^ 2 * nooLog ρB t ^ 2)) / t :=
          div_le_div_of_nonneg_right hb.2 htpos.le
      _ = 2 * c₀ ^ 2 * (t * nooLog ρB t ^ 2) := by field_simp [htpos.ne']
  have hnonneg : 0 ≤ isothermalRadialFactor c₀ ρB ρ := by
    rw [isothermalRadialFactor_def]
    exact intervalIntegral.integral_nonneg hρ.1.le fun t ht ↦ (hpt t ht).1
  have hle_int : isothermalRadialFactor c₀ ρB ρ ≤
      ∫ t in (0 : ℝ)..ρ, 2 * c₀ ^ 2 * (t * nooLog ρB t ^ 2) := by
    rw [isothermalRadialFactor_def]
    exact intervalIntegral.integral_mono_on hρ.1.le hf_int hg_int fun t ht ↦ (hpt t ht).2
  rw [intervalIntegral.integral_const_mul, integral_mul_nooLog_sq hρB hρ.1.le] at hle_int
  have hpoly_le : (ρ ^ 2 / 2) * (nooLog ρB ρ ^ 2 - nooLog ρB ρ + 1 / 2) ≤
      ρ ^ 2 * (5 / 4 * nooLog ρB ρ ^ 2) := by
    have hfac : nooLog ρB ρ ^ 2 / 2 - nooLog ρB ρ / 2 + 1 / 4 ≤ 5 / 4 * nooLog ρB ρ ^ 2 := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hfac (sq_nonneg ρ)
    linarith
  have h1 : 2 * c₀ ^ 2 * ((ρ ^ 2 / 2) * (nooLog ρB ρ ^ 2 - nooLog ρB ρ + 1 / 2)) ≤
      2 * c₀ ^ 2 * (ρ ^ 2 * (5 / 4 * nooLog ρB ρ ^ 2)) :=
    mul_le_mul_of_nonneg_left hpoly_le (by positivity)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  linarith

/-- Asymptotic expansion `log(r(ρ) / ρ) - log C = O(ρ² L(ρ)²)` as `ρ → 0⁺` for `0 < ρB` and
`0 < C`. -/
theorem isBigO_log_isothermalRadius_div (c₀ : ℝ) {ρB C : ℝ} (hρB : 0 < ρB) (hC : 0 < C) :
    (fun ρ ↦ Real.log (isothermalRadius c₀ ρB C ρ / ρ) - Real.log C) =O[𝓝[>] 0]
      fun ρ ↦ ρ ^ 2 * nooLog ρB ρ ^ 2 := by
  refine (isBigO_isothermalRadialFactor c₀ hρB).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [mem_Ioi] at hρ
  rw [isothermalRadius_def, mul_comm C ρ, mul_assoc, mul_div_cancel_left₀ _ hρ.ne',
    Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp, add_sub_cancel_left]

/-- Relative isothermal radius expansion `r(ρ) / (C ρ) - 1 = O(ρ² L(ρ)²)` as `ρ → 0⁺`. -/
theorem isBigO_isothermalRadius_rel (c₀ : ℝ) {ρB C : ℝ} (hρB : 0 < ρB) (hC : 0 < C) :
    (fun ρ ↦ isothermalRadius c₀ ρB C ρ / (C * ρ) - 1) =O[𝓝[>] 0]
      fun ρ ↦ ρ ^ 2 * nooLog ρB ρ ^ 2 := by
  have hexp_bigO : (fun x : ℝ ↦ Real.exp x - 1) =O[𝓝 0] (fun x : ℝ ↦ x) := by
    simpa only [Real.exp_zero, sub_zero] using (Real.hasDerivAt_exp 0).isBigO_sub
  have hrad_tendsto : Tendsto (isothermalRadialFactor c₀ ρB) (𝓝[>] 0) (𝓝 0) :=
    (isBigO_isothermalRadialFactor c₀ hρB).trans_tendsto (tendsto_sq_mul_nooLog_sq_nhdsGT_zero hρB)
  have hcomp := (hexp_bigO.comp_tendsto hrad_tendsto).trans (isBigO_isothermalRadialFactor c₀ hρB)
  refine hcomp.congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [mem_Ioi] at hρ
  rw [Function.comp_apply, isothermalRadius_def, mul_div_cancel_left₀ _ (mul_pos hC hρ).ne']

/-- Convergence `λ(ρ) → log(C⁻¹)` as `ρ → 0⁺` for `0 < ρB` and `0 < C`. -/
theorem tendsto_isothermalConformalFactor (c₀ : ℝ) {ρB C : ℝ} (hρB : 0 < ρB) (hC : 0 < C) :
    Tendsto (isothermalConformalFactor c₀ ρB C) (𝓝[>] 0) (𝓝 (Real.log C⁻¹)) := by
  have hrad : Tendsto (isothermalRadialFactor c₀ ρB) (𝓝[>] 0) (𝓝 0) :=
    (isBigO_isothermalRadialFactor c₀ hρB).trans_tendsto (tendsto_sq_mul_nooLog_sq_nhdsGT_zero hρB)
  have hlim : Tendsto (fun ρ ↦ Real.log C⁻¹ - isothermalRadialFactor c₀ ρB ρ)
      (𝓝[>] 0) (𝓝 (Real.log C⁻¹)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hrad
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [mem_Ioi] at hρ
  rw [isothermalConformalFactor_def, isothermalRadius_def]
  have hdiv : ρ / (C * ρ * Real.exp (isothermalRadialFactor c₀ ρB ρ)) =
      C⁻¹ * Real.exp (-isothermalRadialFactor c₀ ρB ρ) := by
    rw [Real.exp_neg]; field_simp [hρ.ne', hC.ne']
  rw [hdiv, Real.log_mul (inv_ne_zero hC.ne') (Real.exp_ne_zero _), Real.log_exp,
    ← sub_eq_add_neg]

/-- Convergence `exp(λ(ρ)) → C⁻¹ > 0` as `ρ → 0⁺` for `0 < ρB` and `0 < C`. -/
theorem tendsto_exp_isothermalConformalFactor (c₀ : ℝ) {ρB C : ℝ} (hρB : 0 < ρB) (hC : 0 < C) :
    Tendsto (fun ρ ↦ Real.exp (isothermalConformalFactor c₀ ρB C ρ)) (𝓝[>] 0) (𝓝 C⁻¹) := by
  have h := (Real.continuous_exp.tendsto (Real.log C⁻¹)).comp
    (tendsto_isothermalConformalFactor c₀ hρB hC)
  simpa only [Function.comp_def, Real.exp_log (inv_pos.mpr hC)] using h

/-- Boundedness of the conformal factor `λ(ρ)` on `(0, δ)` when `0 < ρB` and `0 < C`. -/
theorem exists_bound_isothermalConformalFactor (c₀ : ℝ) {ρB C : ℝ} (hρB : 0 < ρB) (hC : 0 < C) :
    ∃ M > 0, ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, |isothermalConformalFactor c₀ ρB C ρ| ≤ M := by
  let M : ℝ := |Real.log C⁻¹| + 1
  have hev : ∀ᶠ ρ in 𝓝[>] 0, |isothermalConformalFactor c₀ ρB C ρ| ≤ M := by
    have hball := (tendsto_isothermalConformalFactor c₀ hρB hC).eventually
      (Metric.ball_mem_nhds (Real.log C⁻¹) zero_lt_one)
    refine hball.mono fun ρ hρ ↦ ?_
    rw [Real.dist_eq] at hρ
    linarith [abs_sub_abs_le_abs_sub (isothermalConformalFactor c₀ ρB C ρ) (Real.log C⁻¹)]
  obtain ⟨δ, hδmem, hδ⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset one_pos).mp hev
  exact ⟨M, by positivity, δ, hδmem.1, hδ⟩

/-- Exact isothermal radius ODE `r'(ρ) = r(ρ) / (ρ cos ψ(ρ))` on `(0, R]` when `0 < ρB` and
`|q(t)| ≤ qmax < 1` on `(0, R]`. -/
theorem hasDerivAt_isothermalRadius {c₀ ρB C R qmax ρ : ℝ}
    (hρB : 0 < ρB) (hq : ∀ t ∈ Ioc 0 R, |nooQ c₀ ρB t| ≤ qmax)
    (hqmax : qmax < 1) (hρ₀ : 0 < ρ) (hρR : ρ ≤ R) :
    HasDerivAt (isothermalRadius c₀ ρB C)
      (isothermalRadius c₀ ρB C ρ / (ρ * nooCosPsi c₀ ρB ρ)) ρ := by
  have hqρ : |nooQ c₀ ρB ρ| ≤ qmax := hq ρ ⟨hρ₀, hρR⟩
  have hcos_pos : 0 < nooCosPsi c₀ ρB ρ :=
    nooCosPsi_pos_of_abs_lt_one (lt_of_le_of_lt hqρ hqmax)
  have hrad_int := intervalIntegrable_isothermalIntegrand hρB hρ₀.le hρR hq hqmax
  have hmeas : StronglyMeasurableAtFilter
      (fun t ↦ (1 / nooCosPsi c₀ ρB t - 1) / t) (𝓝 ρ) volume :=
    (((measurable_const.div (measurable_nooCosPsi c₀ ρB)).sub measurable_const).div
      measurable_id).stronglyMeasurable.stronglyMeasurableAtFilter
  have hcont : ContinuousAt (fun t ↦ (1 / nooCosPsi c₀ ρB t - 1) / t) ρ :=
    (((continuousAt_const.div (continuous_nooCosPsi c₀ hρB).continuousAt hcos_pos.ne').sub
      continuousAt_const).div continuousAt_id hρ₀.ne')
  have hF := intervalIntegral.integral_hasDerivAt_right hrad_int hmeas hcont
  have hlin : HasDerivAt (fun t ↦ C * t) C ρ :=
    ((hasDerivAt_id' ρ).const_mul C).congr_deriv (by ring)
  have hval : C * Real.exp (isothermalRadialFactor c₀ ρB ρ) +
      C * ρ * (Real.exp (isothermalRadialFactor c₀ ρB ρ) *
        ((1 / nooCosPsi c₀ ρB ρ - 1) / ρ)) =
      isothermalRadius c₀ ρB C ρ / (ρ * nooCosPsi c₀ ρB ρ) := by
    rw [isothermalRadius_def]; field_simp [hρ₀.ne', hcos_pos.ne']; ring
  refine ((hlin.fun_mul hF.exp).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv
    hval
  rw [isothermalRadius_def, isothermalRadialFactor_def]

/-- Jacobian matrix of `(ρ, φ) ↦ (r(ρ), φ)` at `(ρ, φ)` equals `diag(r'(ρ), 1)`. -/
theorem fderiv_isothermalChart {c₀ ρB C R qmax ρ φ : ℝ}
    (hρB : 0 < ρB) (hq : ∀ t ∈ Ioc 0 R, |nooQ c₀ ρB t| ≤ qmax)
    (hqmax : qmax < 1) (hρ₀ : 0 < ρ) (hρR : ρ ≤ R) :
    LinearMap.toMatrix'
      ((fderiv ℝ (fun p : Fin 2 → ℝ ↦ ![isothermalRadius c₀ ρB C (p 0), p 1]) ![ρ, φ] :
        (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      Matrix.diagonal ![deriv (isothermalRadius c₀ ρB C) ρ, 1] := by
  have hderiv := hasDerivAt_isothermalRadius (C := C) hρB hq hqmax hρ₀ hρR
  rw [hderiv.deriv]
  exact fderiv_radialChart_matrix hderiv

/-- Pullback of `isothermalPolarMetric` by the Jacobian `diag(r'(ρ), 1)` equals
`axisymPolarMetric`. -/
theorem pullback_isothermalPolarMetric_eq {c₀ ρB C R qmax ρ : ℝ}
    (hρB : 0 < ρB) (hC : 0 < C)
    (hq : ∀ t ∈ Ioc 0 R, |nooQ c₀ ρB t| ≤ qmax)
    (hqmax : qmax < 1) (hρ₀ : 0 < ρ) (hρR : ρ ≤ R) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![deriv (isothermalRadius c₀ ρB C) ρ, 1]
    Jᵀ * isothermalPolarMetric c₀ ρB C ρ * J = axisymPolarMetric c₀ ρB ρ := by
  intro J
  have hr_deriv := (hasDerivAt_isothermalRadius (C := C) hρB hq hqmax hρ₀ hρR).deriv
  have hr_pos : 0 < isothermalRadius c₀ ρB C ρ := isothermalRadius_pos hC hρ₀
  have hexp : Real.exp (2 * isothermalConformalFactor c₀ ρB C ρ) =
      ρ ^ 2 / isothermalRadius c₀ ρB C ρ ^ 2 := by
    rw [two_mul, Real.exp_add, exp_isothermalConformalFactor hC hρ₀]; ring
  have hqρ : |nooQ c₀ ρB ρ| < 1 := lt_of_le_of_lt (hq ρ ⟨hρ₀, hρR⟩) hqmax
  have hcos_pos : 0 < nooCosPsi c₀ ρB ρ := nooCosPsi_pos_of_abs_lt_one hqρ
  have hcos_sq : nooCosPsi c₀ ρB ρ ^ 2 = 1 - nooQ c₀ ρB ρ ^ 2 := by
    rw [nooCosPsi_def]
    have hq2 : nooQ c₀ ρB ρ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (nooQ c₀ ρB ρ)]
    exact Real.sq_sqrt (by linarith)
  rw [isothermalPolarMetric_def, axisymPolarMetric_def]
  dsimp only [J]
  rw [Matrix.diagonal_transpose, Matrix.mul_smul, Matrix.smul_mul, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, hr_deriv, hexp]
    rw [← hcos_sq]
    field_simp [hρ₀.ne', hr_pos.ne', hcos_pos.ne']
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, hexp]
    field_simp [hr_pos.ne']

/-! ### Branch multiplicity `n = 1`, flat polar remark, and Gauss--Bonnet branch term -/

/-- If `λ(ρ) = (n - 1) log r(ρ) + ω(ρ)` on `(0, δ)` with `n ∈ ℤ` and `ω` bounded near `0⁺`, then
`n = 1`. -/
theorem branchMultiplicity_eq_one {c₀ ρB C : ℝ} (hρB : 0 < ρB) (hC : 0 < C)
    {n : ℤ} {ω : ℝ → ℝ}
    (hω_bdd : ∃ M, ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, |ω ρ| ≤ M)
    (hform : ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ,
      isothermalConformalFactor c₀ ρB C ρ =
        ((n : ℝ) - 1) * Real.log (isothermalRadius c₀ ρB C ρ) + ω ρ) :
    n = 1 := by
  by_contra hn
  have hcoeff_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  obtain ⟨M₀, _, δ₀, hδ₀pos, hlam_bdd⟩ := exists_bound_isothermalConformalFactor c₀ hρB hC
  obtain ⟨M₁, δ₁, hδ₁pos, hω⟩ := hω_bdd
  obtain ⟨δ₂, hδ₂pos, hf⟩ := hform
  let δ : ℝ := min δ₀ (min δ₁ δ₂)
  have hδpos : 0 < δ := lt_min hδ₀pos (lt_min hδ₁pos hδ₂pos)
  have hprod_bdd : ∀ ρ ∈ Ioo 0 δ,
      |((n : ℝ) - 1) * Real.log (isothermalRadius c₀ ρB C ρ)| ≤ M₀ + M₁ := by
    intro ρ hρ
    have hρ₀ : ρ ∈ Ioo 0 δ₀ := ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
    have hρ₁ : ρ ∈ Ioo 0 δ₁ :=
      ⟨hρ.1, hρ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hρ₂ : ρ ∈ Ioo 0 δ₂ :=
      ⟨hρ.1, hρ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    have heq : ((n : ℝ) - 1) * Real.log (isothermalRadius c₀ ρB C ρ) =
        isothermalConformalFactor c₀ ρB C ρ - ω ρ := by linarith [hf ρ hρ₂]
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add (hlam_bdd ρ hρ₀) (hω ρ hρ₁))
  have hrad : Tendsto (isothermalRadialFactor c₀ ρB) (𝓝[>] 0) (𝓝 0) :=
    (isBigO_isothermalRadialFactor c₀ hρB).trans_tendsto (tendsto_sq_mul_nooLog_sq_nhdsGT_zero hρB)
  have hlogr_bot : Tendsto (fun ρ ↦ Real.log (isothermalRadius c₀ ρB C ρ)) (𝓝[>] 0) atBot := by
    have hsum : Tendsto (fun ρ ↦ Real.log C + Real.log ρ + isothermalRadialFactor c₀ ρB ρ)
        (𝓝[>] 0) atBot :=
      ((tendsto_const_nhds.add_atBot Real.tendsto_log_nhdsGT_zero).atBot_add hrad)
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [mem_Ioi] at hρ
    rw [isothermalRadius_def, Real.log_mul (mul_pos hC hρ).ne' (Real.exp_ne_zero _),
      Real.log_mul hC.ne' hρ.ne', Real.log_exp]
  have habs_top : Tendsto (fun ρ ↦ |((n : ℝ) - 1) * Real.log (isothermalRadius c₀ ρB C ρ)|)
      (𝓝[>] 0) atTop := by
    have hmul : Tendsto (fun ρ ↦ |(n : ℝ) - 1| * |Real.log (isothermalRadius c₀ ρB C ρ)|)
        (𝓝[>] 0) atTop :=
      (tendsto_abs_atBot_atTop.comp hlogr_bot).const_mul_atTop (abs_pos.mpr hcoeff_ne)
    simpa only [Function.comp_def, abs_mul] using hmul
  have hev_mem : ∀ᶠ ρ in 𝓝[>] 0, ρ ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδpos
  have hev_gt := habs_top.eventually_gt_atTop (M₀ + M₁)
  obtain ⟨ρ, hρ_mem, hρ_gt⟩ := (hev_mem.and hev_gt).exists
  linarith [hprod_bdd ρ hρ_mem]

/-- Natural-number specialization of `branchMultiplicity_eq_one`. -/
theorem branchMultiplicity_nat_eq_one {c₀ ρB C : ℝ} (hρB : 0 < ρB) (hC : 0 < C)
    {n : ℕ} {ω : ℝ → ℝ}
    (hω_bdd : ∃ M, ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ, |ω ρ| ≤ M)
    (hform : ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ,
      isothermalConformalFactor c₀ ρB C ρ =
        ((n : ℝ) - 1) * Real.log (isothermalRadius c₀ ρB C ρ) + ω ρ) :
    n = 1 := by
  have hz : (n : ℤ) = 1 := branchMultiplicity_eq_one hρB hC hω_bdd (by simpa using hform)
  exact_mod_cast hz

/-- Jacobian matrix of `(ρ, φ) ↦ (log ρ, φ)` for `ρ > 0` equals `diag(ρ⁻¹, 1)`. -/
theorem fderiv_flatPolarLogChart {ρ φ : ℝ} (hρ : 0 < ρ) :
    LinearMap.toMatrix'
      ((fderiv ℝ (fun p : Fin 2 → ℝ ↦ ![Real.log (p 0), p 1]) ![ρ, φ] :
        (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) =
      Matrix.diagonal ![deriv Real.log ρ, 1] := by
  have hderiv := Real.hasDerivAt_log hρ.ne'
  rw [hderiv.deriv]
  exact fderiv_radialChart_matrix hderiv

/-- Flat-disk polar coordinate remark: pulling back `exp(2t)(dt² + dφ²)` under `t = log ρ` yields
`dρ² + ρ² dφ²` for `ρ > 0`. -/
theorem flatPolar_logRadius_metric {ρ : ℝ} (hρ : 0 < ρ) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![deriv Real.log ρ, 1]
    Jᵀ * (Real.exp (2 * Real.log ρ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * J =
      Matrix.diagonal ![1, ρ ^ 2] := by
  intro J
  have hderiv : deriv Real.log ρ = ρ⁻¹ := (Real.hasDerivAt_log hρ.ne').deriv
  have hexp : Real.exp (2 * Real.log ρ) = ρ ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hρ, sq]
  dsimp only [J]
  rw [← Matrix.diagonal_one, Matrix.diagonal_transpose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, hderiv, hexp]
    field_simp [hρ.ne']
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, hexp]
    ring

/-- Generalized Gauss--Bonnet right-hand side `2π χ + 2π ∑_{j ∈ s} (n_j - 1)` reduces to `2π χ`
with zero branch correction whenever every marked point has branch multiplicity `n_j = 1`
(Section 3.4, `\eqref{eq:branchedGB}`). -/
theorem branchedGaussBonnet_rhs_eq_two_pi_mul_euler {ι : Type*} (s : Finset ι) (χ : ℤ)
    (mult : ι → ℤ) (hmult : ∀ j ∈ s, mult j = 1) :
    2 * Real.pi * (χ : ℝ) + 2 * Real.pi * ∑ j ∈ s, ((mult j : ℝ) - 1) =
      2 * Real.pi * (χ : ℝ) := by
  have hsum : (∑ j ∈ s, ((mult j : ℝ) - 1)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [hmult j hj]
  rw [hsum, mul_zero, add_zero]

/-! ### Appendix B: Absence of an intrinsic cone defect -/

/-- Radial metric expansion `g_{ρρ} = 1 + c₀² ρ² L(ρ)² + O(ρ⁴ L(ρ)⁴)` as `ρ → 0⁺`. -/
theorem isBigO_metric_rho_rho (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) :
    (fun ρ ↦ axisymPolarMetric c₀ ρB ρ 0 0 - (1 + c₀ ^ 2 * ρ ^ 2 * nooLog ρB ρ ^ 2)) =O[𝓝[>] 0]
      fun ρ ↦ ρ ^ 4 * nooLog ρB ρ ^ 4 := by
  obtain ⟨R, hR0, hR⟩ := exists_nooRadius c₀ hρB (qmax := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine isBigO_iff.2 ⟨2 * c₀ ^ 4, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hR0] with ρ hρ
  let u : ℝ := nooQ c₀ ρB ρ ^ 2
  have hu_le : u ≤ 1 / 4 := sq_le_quarter_of_abs_le_half (hR ρ hρ)
  have h1u : (1 / 2 : ℝ) ≤ 1 - u := by linarith
  have heq : axisymPolarMetric c₀ ρB ρ 0 0 - (1 + c₀ ^ 2 * ρ ^ 2 * nooLog ρB ρ ^ 2) =
      u ^ 2 / (1 - u) := by
    rw [axisymPolarMetric_zero_zero]
    have hu_eq : c₀ ^ 2 * ρ ^ 2 * nooLog ρB ρ ^ 2 = u := by dsimp only [u]; rw [nooQ_def]; ring
    rw [hu_eq]
    change 1 / (1 - u) - (1 + u) = u ^ 2 / (1 - u)
    field_simp [(by linarith : 1 - u ≠ 0)]; ring
  have hpow4 : 0 ≤ nooLog ρB ρ ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    exact sq_nonneg _
  rw [heq, Real.norm_of_nonneg (div_nonneg (sq_nonneg u) (by linarith)),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hρ.1.le 4) hpow4)]
  calc
    u ^ 2 / (1 - u) ≤ u ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) h1u
    _ = 2 * c₀ ^ 4 * (ρ ^ 4 * nooLog ρB ρ ^ 4) := by dsimp only [u]; rw [nooQ_def]; ring

/-- Geodesic radius asymptotic `s(ρ) - ρ = O(ρ³ L(ρ)²)` as `ρ → 0⁺` when `ρB > 0`. -/
theorem isBigO_nooGeodesicRadius_sub (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) :
    (fun ρ ↦ nooGeodesicRadius c₀ ρB ρ - ρ) =O[𝓝[>] 0]
      fun ρ ↦ ρ ^ 3 * nooLog ρB ρ ^ 2 := by
  obtain ⟨R, hRpos, hR⟩ := exists_nooRadius c₀ hρB (qmax := 1 / 2) ⟨by norm_num, by norm_num⟩
  let δ : ℝ := min R (ρB * Real.exp (-1))
  have hδpos : 0 < δ := lt_min hRpos (mul_pos hρB (Real.exp_pos _))
  refine isBigO_iff.2 ⟨2 * c₀ ^ 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδpos] with ρ hρ
  have hρR : ρ ≤ R := hρ.2.le.trans (min_le_left _ _)
  have hlog_le := log_div_le_neg_one hρ.1 hρB (hρ.2.le.trans (min_le_right _ _))
  have hinv_int := intervalIntegrable_inv_nooCosPsi hρ.1.le hρR hR (by norm_num)
  have hsub_eq : nooGeodesicRadius c₀ ρB ρ - ρ =
      ∫ t in (0 : ℝ)..ρ, (1 / nooCosPsi c₀ ρB t - 1) := by
    rw [nooGeodesicRadius_def]
    have h1 : ρ = ∫ _t in (0 : ℝ)..ρ, (1 : ℝ) := by simp
    nth_rw 2 [h1]
    exact (intervalIntegral.integral_sub hinv_int intervalIntegrable_const).symm
  have hf_int := hinv_int.sub (intervalIntegrable_const (c := (1 : ℝ)))
  have hg_int := (intervalIntegrable_sq_mul_nooLog_sq (ρ := ρ) hρB).const_mul (2 * c₀ ^ 2)
  have hpt : ∀ t ∈ Icc 0 ρ,
      0 ≤ 1 / nooCosPsi c₀ ρB t - 1 ∧
        1 / nooCosPsi c₀ ρB t - 1 ≤ 2 * c₀ ^ 2 * (t ^ 2 * nooLog ρB t ^ 2) :=
    fun _ ht ↦ inv_nooCosPsi_sub_one_bounds ht.1 (ht.2.trans hρR) hR
  have hnonneg : 0 ≤ nooGeodesicRadius c₀ ρB ρ - ρ := by
    rw [hsub_eq]
    exact intervalIntegral.integral_nonneg hρ.1.le fun t ht ↦ (hpt t ht).1
  have hle_int : nooGeodesicRadius c₀ ρB ρ - ρ ≤
      ∫ t in (0 : ℝ)..ρ, 2 * c₀ ^ 2 * (t ^ 2 * nooLog ρB t ^ 2) := by
    rw [hsub_eq]
    exact intervalIntegral.integral_mono_on hρ.1.le hf_int hg_int fun t ht ↦ (hpt t ht).2
  rw [intervalIntegral.integral_const_mul, integral_sq_mul_nooLog_sq hρB hρ.1] at hle_int
  have hpoly_le : nooLog ρB ρ ^ 2 / 3 - 2 * nooLog ρB ρ / 9 + 2 / 27 ≤ nooLog ρB ρ ^ 2 := by
    nlinarith
  have h1 : 2 * c₀ ^ 2 *
      (ρ ^ 3 * (nooLog ρB ρ ^ 2 / 3 - 2 * nooLog ρB ρ / 9 + 2 / 27)) ≤
      2 * c₀ ^ 2 * (ρ ^ 3 * nooLog ρB ρ ^ 2) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpoly_le (pow_nonneg hρ.1.le 3)) (by positivity)
  rw [Real.norm_of_nonneg hnonneg,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hρ.1.le 3) (sq_nonneg _))]
  linarith

/-- Absence of a cone-angle deficit: `2π ρ / s(ρ) = 2π + O(ρ² L(ρ)²)` as `ρ → 0⁺`. -/
theorem isBigO_circumference_div_geodesicRadius (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) :
    (fun ρ ↦ nooCircumference ρ / nooGeodesicRadius c₀ ρB ρ - 2 * Real.pi) =O[𝓝[>] 0]
      fun ρ ↦ ρ ^ 2 * nooLog ρB ρ ^ 2 := by
  obtain ⟨R, hRpos, hR⟩ := exists_nooRadius c₀ hρB (qmax := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hge_s : ∀ᶠ ρ in 𝓝[>] 0, ρ ≤ nooGeodesicRadius c₀ ρB ρ := by
    filter_upwards [Ioo_mem_nhdsGT hRpos] with ρ hρ
    have hinv_int := intervalIntegrable_inv_nooCosPsi hρ.1.le hρ.2.le hR (by norm_num)
    have hge : ∀ t ∈ Icc 0 ρ, (1 : ℝ) ≤ 1 / nooCosPsi c₀ ρB t := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | htpos
      · simp [nooCosPsi_zero]
      have hpos : 0 < nooCosPsi c₀ ρB t :=
        nooCosPsi_pos_of_abs_lt_one
          (lt_of_le_of_lt (hR t ⟨htpos, ht.2.trans hρ.2.le⟩) (by norm_num))
      have hle1 : nooCosPsi c₀ ρB t ≤ 1 := by
        rw [nooCosPsi_def]
        exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (nooQ c₀ ρB t)])
      exact (one_le_div hpos).mpr hle1
    have hint_ge := intervalIntegral.integral_mono_on hρ.1.le intervalIntegrable_const hinv_int hge
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      nooGeodesicRadius_def] using hint_ge
  have hstep1 : (fun ρ ↦ nooCircumference ρ / nooGeodesicRadius c₀ ρB ρ - 2 * Real.pi) =O[𝓝[>] 0]
      fun ρ ↦ (nooGeodesicRadius c₀ ρB ρ - ρ) * ρ⁻¹ := by
    refine isBigO_iff.2 ⟨2 * Real.pi, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hge_s] with ρ hρ hs
    rw [mem_Ioi] at hρ
    have hs_pos : 0 < nooGeodesicRadius c₀ ρB ρ := hρ.trans_le hs
    have heq : nooCircumference ρ / nooGeodesicRadius c₀ ρB ρ - 2 * Real.pi =
        (2 * Real.pi) * (ρ - nooGeodesicRadius c₀ ρB ρ) / nooGeodesicRadius c₀ ρB ρ := by
      rw [nooCircumference_def]; field_simp [hs_pos.ne']
    rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
      abs_mul (nooGeodesicRadius c₀ ρB ρ - ρ), abs_of_pos Real.pi_pos,
      show |(2 : ℝ)| = 2 by norm_num, abs_sub_comm, abs_of_pos hs_pos,
      abs_of_pos (inv_pos.mpr hρ), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hρ hs) (abs_nonneg _)
  have hstep2 : (fun ρ ↦ (nooGeodesicRadius c₀ ρB ρ - ρ) * ρ⁻¹) =O[𝓝[>] 0]
      fun ρ ↦ ρ ^ 2 * nooLog ρB ρ ^ 2 := by
    have hmul := (isBigO_nooGeodesicRadius_sub c₀ hρB).mul (isBigO_refl (fun ρ : ℝ ↦ ρ⁻¹) (𝓝[>] 0))
    refine hmul.congr' .rfl ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [mem_Ioi] at hρ
    field_simp [hρ.ne']
  exact hstep1.trans hstep2

/-- Convergence of the circumference-to-geodesic-radius ratio to `2π` as `ρ → 0⁺` when `ρB > 0`
(no intrinsic cone defect). -/
theorem tendsto_circumference_div_geodesicRadius (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) :
    Tendsto (fun ρ ↦ nooCircumference ρ / nooGeodesicRadius c₀ ρB ρ) (𝓝[>] 0)
      (𝓝 (2 * Real.pi)) := by
  have hsub : Tendsto (fun ρ ↦ nooCircumference ρ / nooGeodesicRadius c₀ ρB ρ - 2 * Real.pi)
      (𝓝[>] 0) (𝓝 0) :=
    (isBigO_circumference_div_geodesicRadius c₀ hρB).trans_tendsto
      (tendsto_sq_mul_nooLog_sq_nhdsGT_zero hρB)
  simpa only [sub_add_cancel, zero_add] using hsub.add (tendsto_const_nhds (x := 2 * Real.pi))

end Papers.arxiv_2609_28278
