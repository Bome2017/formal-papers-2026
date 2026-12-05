module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriella Bretti, Maurizio Ceseri,
   Elia Onofri, and Matteo Paoluzzi, "Structural Identifiability and Comparative Calibration of
   Water Retention Curves for Imbibition in Porous Media", arXiv:2602.23932 (v1, manuscript.tex),
   https://arxiv.org/abs/2602.23932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unified 1D Richards–Darcy Imbibition Framework and Multiplicative Scaling Laws

This module formalizes the continuous mathematical framework of `arXiv:2602.23932v1` for
one-dimensional capillary imbibition in variably saturated porous media under Darcy's law and the
gravity-free Richards equation. It covers:

1. Effective saturation and volumetric water content transformations, open-porosity fraction
   parametrizations, and logarithmic boundary exchange rates.
2. General constitutive water retention curves, Mualem's integral hydraulic conductivity
   functional, volumetric and effective-saturation nonlinear diffusivities, and the multiplicative
   diffusion scaling law separating `c = K_s ψ_b` from dimensionless retention shape.
3. Classical one-dimensional pressure-head, volumetric, and effective-saturation Richards PDE
   formulations, chain-rule equivalence theorems among them, the Robin–Dirichlet imbibition
   initial-boundary value problem and its multiplicative scale invariance, the continuous
   cumulative water uptake observable and fundamental-theorem-of-calculus boundary flux balance,
   and concrete parabolic and steady Robin–Dirichlet solution witnesses.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2602.23932».PorousMedium`:

* `effectiveSaturation`, `volumetricWaterContent`, `effectiveSaturationEquiv`: affine bijection
  between volumetric water content `θ ∈ [θ_r, θ_s]` and effective saturation `Θ ∈ [0, 1]`.
* `relResidualContent`, `relSaturatedContent`, `boundaryExchangeRate`: open-porosity fractions
  `a = θ_r / n_0`, `b = θ_s / n_0`, and Robin boundary exchange rate `K_w = 10^{\mathrm{klog}}`.
* `IsWaterRetentionCurve`, `IsWaterRetentionCurve.strictMonoOn_inv_Ioo`,
  `IsWaterRetentionCurve.deriv_inv_nonneg`: general constitutive water retention curve properties
  and monotonicity/nonnegative-derivative consequences for inverse capillary pressure.
* `volumetricDiffusivity`, `saturationDiffusivity`, `darcyDiffusivity`,
  `darcyDiffusivity_eq_volumetricDiffusivity_div_viscosity`: nonlinear diffusion coefficients and
  chain-rule transformation from volumetric to saturation form.
* `mualemConductivity`, `mualemConductivity_const_mul`, `diffusionScaling`,
  `darcyDiffusivity_scale`, `darcyDiffusivity_mualemConductivity_scale`: Mualem's hydraulic
  conductivity functional, its invariance under nonzero capillary pressure rescaling, and the
  multiplicative `c = K_s ψ_b` factorization of Darcy diffusivity.
* `IsRichardsPressureSol`, `IsRichardsVolumetricSol`, `IsRichardsSaturationSol`,
  `IsImbibitionIBVPSol`: classical 1D Richards PDE solution predicates and Robin–Dirichlet
  imbibition initial-boundary value problem.
* `isRichardsPressureSol_iff_isRichardsVolumetricSol`,
  `isRichardsVolumetricSol_volumetricWaterContent_iff`,
  `isImbibitionIBVPSol_mualem_scale_invariance`: chain-rule PDE equivalences and structural
  non-identifiability of `(K_s, ψ_b)` along constant `K_s ψ_b` hyperbolas.
* `cumulativeWaterUptake`, `uptake_rate_eq_boundary_flux_diff`,
  `uptake_rate_eq_robin_dirichlet_flux`: cumulative water uptake per unit area and 1D mass-balance
  flux identities.
* `isRichardsSaturationSol_exp_mul_sin`, `robinDirichletSteady`,
  `hasDerivWithinAt_robinDirichletSteady_top`: explicit parabolic heat-mode and affine
  Robin–Dirichlet steady-state solution witnesses.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2602.23932v1`):

* Section 1 (`\label{eq:Richards-pres}`, `\label{eq:Richards}`, `\label{eq:diffusion}`):
  `IsRichardsPressureSol`, `IsRichardsVolumetricSol`, `volumetricDiffusivity`, and
  `isRichardsPressureSol_iff_isRichardsVolumetricSol`.
* Section 3 introduction (`\label{sec:wrc}`, `\label{eq:sat_def}`, `\label{eq:Richards_sat}`,
  `\label{eq:diffusion_sat_new}`, `\label{DBC}`): `effectiveSaturation`, `volumetricWaterContent`,
  `effectiveSaturationEquiv`, `IsRichardsSaturationSol`, `saturationDiffusivity`,
  `darcyDiffusivity`, `boundaryExchangeRate`, and
  `isRichardsVolumetricSol_volumetricWaterContent_iff`.
* Section 3.1 (`\label{eg:general_wrc}`, `\label{eq:mualem}`): `IsWaterRetentionCurve` and
  `mualemConductivity`.
* Section 3.6 (`\label{sec:parameter_set}`, `\label{eq:a_b}`, `\label{eq:c}`,
  `\label{eq:effective_D}`): `relResidualContent`, `relSaturatedContent`, `diffusionScaling`,
  `darcyDiffusivity_scale`, and `darcyDiffusivity_mualemConductivity_scale`.
* Section 4.2 (`\label{sec:exp-setting}`, `\label{eq:diff-eq}`, `\label{IBC}`, and cumulative
  uptake equation at line 541): `IsImbibitionIBVPSol`, `cumulativeWaterUptake`,
  `uptake_rate_eq_boundary_flux_diff`, and `uptake_rate_eq_robin_dirichlet_flux`.
-/

namespace Papers.arxiv_2602_23932.PorousMedium

@[expose] public section

/-! ### 1. Effective saturation, porosity fractions, and boundary exchange rate -/

/-- Effective saturation `Θ = (θ - θ_r) / (θ_s - θ_r)` normalizing volumetric water content `θ`
between residual content `θr` and saturated content `θs`. -/
noncomputable def effectiveSaturation (θr θs θ : ℝ) : ℝ :=
  (θ - θr) / (θs - θr)

/-- Volumetric water content `θ = (θ_s - θ_r) Θ + θ_r` reconstructed from effective saturation `Θ`,
residual water content `θr`, and saturated water content `θs`. -/
def volumetricWaterContent (θr θs Θ : ℝ) : ℝ :=
  (θs - θr) * Θ + θr

theorem effectiveSaturation_def (θr θs θ : ℝ) :
    effectiveSaturation θr θs θ = (θ - θr) / (θs - θr) :=
  rfl

theorem volumetricWaterContent_def (θr θs Θ : ℝ) :
    volumetricWaterContent θr θs Θ = (θs - θr) * Θ + θr :=
  rfl

@[simp, grind =]
theorem effectiveSaturation_self_left (θr θs : ℝ) :
    effectiveSaturation θr θs θr = 0 := by
  simp [effectiveSaturation]

@[simp, grind =]
theorem effectiveSaturation_self_right {θr θs : ℝ} (hθ : θr ≠ θs) :
    effectiveSaturation θr θs θs = 1 := by
  have hsub : θs - θr ≠ 0 := sub_ne_zero.mpr hθ.symm
  exact div_self hsub

/-- At saturated water content `θs`, the effective saturation equals `1` whenever `θr < θs`. -/
theorem effectiveSaturation_self_right_of_lt {θr θs : ℝ} (hθ : θr < θs) :
    effectiveSaturation θr θs θs = 1 :=
  effectiveSaturation_self_right hθ.ne

@[simp, grind =]
theorem volumetricWaterContent_zero (θr θs : ℝ) :
    volumetricWaterContent θr θs 0 = θr := by
  simp [volumetricWaterContent]

@[simp, grind =]
theorem volumetricWaterContent_one (θr θs : ℝ) :
    volumetricWaterContent θr θs 1 = θs := by
  simp [volumetricWaterContent]

@[simp, grind =]
theorem effectiveSaturation_volumetricWaterContent {θr θs : ℝ} (hθ : θr < θs) (Θ : ℝ) :
    effectiveSaturation θr θs (volumetricWaterContent θr θs Θ) = Θ := by
  have hsub : θs - θr ≠ 0 := sub_ne_zero.mpr hθ.ne'
  simp [effectiveSaturation, volumetricWaterContent, mul_div_cancel_left₀ _ hsub]

@[simp, grind =]
theorem volumetricWaterContent_effectiveSaturation {θr θs : ℝ} (hθ : θr < θs) (θ : ℝ) :
    volumetricWaterContent θr θs (effectiveSaturation θr θs θ) = θ := by
  have hsub : θs - θr ≠ 0 := sub_ne_zero.mpr hθ.ne'
  simp [effectiveSaturation, volumetricWaterContent, mul_div_cancel₀ _ hsub]

/-- Affine equivalence `ℝ ≃ ℝ` between volumetric water content `θ` and effective saturation `Θ`
when `θr < θs`. -/
noncomputable def effectiveSaturationEquiv {θr θs : ℝ} (hθ : θr < θs) : ℝ ≃ ℝ where
  toFun := effectiveSaturation θr θs
  invFun := volumetricWaterContent θr θs
  left_inv := volumetricWaterContent_effectiveSaturation hθ
  right_inv := effectiveSaturation_volumetricWaterContent hθ

@[simp, grind =]
theorem effectiveSaturationEquiv_apply {θr θs : ℝ} (hθ : θr < θs) (θ : ℝ) :
    effectiveSaturationEquiv hθ θ = effectiveSaturation θr θs θ :=
  rfl

@[simp, grind =]
theorem effectiveSaturationEquiv_symm_apply {θr θs : ℝ} (hθ : θr < θs) (Θ : ℝ) :
    (effectiveSaturationEquiv hθ).symm Θ = volumetricWaterContent θr θs Θ :=
  rfl

/-- Effective saturation `θ ↦ (θ - θr) / (θs - θr)` is strictly increasing when `θr < θs`. -/
theorem strictMono_effectiveSaturation {θr θs : ℝ} (hθ : θr < θs) :
    StrictMono (effectiveSaturation θr θs) := by
  intro θ₁ θ₂ hlt
  have hpos : 0 < θs - θr := sub_pos.mpr hθ
  exact div_lt_div_of_pos_right (sub_lt_sub_right hlt θr) hpos

/-- Volumetric water content `Θ ↦ (θs - θr) * Θ + θr` is strictly increasing when `θr < θs`. -/
theorem strictMono_volumetricWaterContent {θr θs : ℝ} (hθ : θr < θs) :
    StrictMono (volumetricWaterContent θr θs) := by
  intro Θ₁ Θ₂ hlt
  have hpos : 0 < θs - θr := sub_pos.mpr hθ
  rw [volumetricWaterContent, volumetricWaterContent]
  linarith [mul_lt_mul_of_pos_left hlt hpos]

/-- Under `θr < θs`, volumetric water content lies in `[θr, θs]` if and only if effective
saturation lies in `[0, 1]`. -/
theorem effectiveSaturation_mem_Icc_iff {θr θs θ : ℝ} (hθ : θr < θs) :
    θ ∈ Set.Icc θr θs ↔ effectiveSaturation θr θs θ ∈ Set.Icc 0 1 := by
  have hpos : 0 < θs - θr := sub_pos.mpr hθ
  simp only [Set.mem_Icc, effectiveSaturation, div_nonneg_iff, div_le_one hpos]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨Or.inl ⟨sub_nonneg.mpr h₁, hpos.le⟩, sub_le_sub_right h₂ θr⟩
  · rintro ⟨h₁ | ⟨_, hfalse⟩, h₂⟩
    · exact ⟨sub_nonneg.mp h₁.1, by linarith⟩
    · linarith

/-- Under `θr < θs`, effective saturation lies in `[0, 1]` if and only if reconstructed volumetric
water content lies in `[θr, θs]`. -/
theorem volumetricWaterContent_mem_Icc_iff {θr θs Θ : ℝ} (hθ : θr < θs) :
    Θ ∈ Set.Icc 0 1 ↔ volumetricWaterContent θr θs Θ ∈ Set.Icc θr θs := by
  rw [effectiveSaturation_mem_Icc_iff hθ, effectiveSaturation_volumetricWaterContent hθ]

/-- Derivative of `effectiveSaturation θr θs` with respect to volumetric water content `θ`. -/
theorem hasDerivAt_effectiveSaturation (θr θs θ : ℝ) :
    HasDerivAt (effectiveSaturation θr θs) (θs - θr)⁻¹ θ := by
  rw [← one_div]
  exact ((hasDerivAt_id θ).sub_const θr).div_const (θs - θr)

/-- Derivative of `volumetricWaterContent θr θs` with respect to effective saturation `Θ`. -/
theorem hasDerivAt_volumetricWaterContent (θr θs Θ : ℝ) :
    HasDerivAt (volumetricWaterContent θr θs) (θs - θr) Θ := by
  have hd : HasDerivAt (fun y ↦ (θs - θr) * y) ((θs - θr) * 1) Θ :=
    (hasDerivAt_id Θ).const_mul (θs - θr)
  rw [mul_one] at hd
  exact hd.add_const θr

/-- Relative residual water content `a = θ_r / n_0` as a fraction of open porosity `n₀`. -/
noncomputable def relResidualContent (n₀ θr : ℝ) : ℝ :=
  θr / n₀

/-- Relative saturated water content `b = θ_s / n_0` as a fraction of open porosity `n₀`. -/
noncomputable def relSaturatedContent (n₀ θs : ℝ) : ℝ :=
  θs / n₀

theorem relResidualContent_def (n₀ θr : ℝ) :
    relResidualContent n₀ θr = θr / n₀ :=
  rfl

theorem relSaturatedContent_def (n₀ θs : ℝ) :
    relSaturatedContent n₀ θs = θs / n₀ :=
  rfl

@[simp, grind =]
theorem mul_relResidualContent {n₀ : ℝ} (hn₀ : n₀ ≠ 0) (θr : ℝ) :
    n₀ * relResidualContent n₀ θr = θr :=
  mul_div_cancel₀ θr hn₀

@[simp, grind =]
theorem mul_relSaturatedContent {n₀ : ℝ} (hn₀ : n₀ ≠ 0) (θs : ℝ) :
    n₀ * relSaturatedContent n₀ θs = θs :=
  mul_div_cancel₀ θs hn₀

@[simp, grind =]
theorem relResidualContent_mul_left {n₀ : ℝ} (hn₀ : n₀ ≠ 0) (a : ℝ) :
    relResidualContent n₀ (n₀ * a) = a :=
  mul_div_cancel_left₀ a hn₀

@[simp, grind =]
theorem relSaturatedContent_mul_left {n₀ : ℝ} (hn₀ : n₀ ≠ 0) (b : ℝ) :
    relSaturatedContent n₀ (n₀ * b) = b :=
  mul_div_cancel_left₀ b hn₀

/-- Active volumetric moisture capacity `θ_s - θ_r` factored via open porosity `n₀` and relative
contents `a, b` (`θ_r = n₀ * a`, `θ_s = n₀ * b`). -/
theorem sub_eq_porosity_mul_sub {n₀ θr θs a b : ℝ} (ha : θr = n₀ * a) (hb : θs = n₀ * b) :
    θs - θr = n₀ * (b - a) := by
  rw [ha, hb]
  ring

/-- Effective saturation (such as external boundary saturation `Θ_ext`) expressed in terms of open
porosity `n₀` and relative water contents `a, b`. -/
theorem effectiveSaturation_porosity_mul (n₀ a b θext : ℝ) :
    effectiveSaturation (n₀ * a) (n₀ * b) θext = (θext - n₀ * a) / (n₀ * (b - a)) := by
  rw [effectiveSaturation, sub_eq_porosity_mul_sub rfl rfl]

/-- Boundary moisture-exchange rate `K_w = 10^{\mathrm{klog}}` parametrized by logarithmic
calibration exponent `klog`. -/
noncomputable def boundaryExchangeRate (klog : ℝ) : ℝ :=
  (10 : ℝ) ^ klog

theorem boundaryExchangeRate_def (klog : ℝ) :
    boundaryExchangeRate klog = (10 : ℝ) ^ klog :=
  rfl

@[simp, grind =]
theorem boundaryExchangeRate_zero : boundaryExchangeRate 0 = 1 := by
  simp [boundaryExchangeRate]

/-- The boundary exchange rate `10^{\mathrm{klog}}` is strictly positive for all `klog : ℝ`. -/
theorem boundaryExchangeRate_pos (klog : ℝ) : 0 < boundaryExchangeRate klog :=
  Real.rpow_pos_of_pos (by norm_num) klog

/-- For `klog < 0`, the boundary exchange rate `10^{\mathrm{klog}}` is strictly less than `1`. -/
theorem boundaryExchangeRate_lt_one {klog : ℝ} (hk : klog < 0) :
    boundaryExchangeRate klog < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hk

@[simp, grind =]
theorem log_boundaryExchangeRate_div_log_ten (klog : ℝ) :
    Real.log (boundaryExchangeRate klog) / Real.log 10 = klog := by
  have hlog : Real.log (10 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [boundaryExchangeRate, Real.log_rpow (by norm_num)]
  exact mul_div_cancel_right₀ klog hlog

@[simp, grind =]
theorem logb_ten_boundaryExchangeRate (klog : ℝ) :
    Real.logb 10 (boundaryExchangeRate klog) = klog := by
  rw [Real.logb, log_boundaryExchangeRate_div_log_ten]

/-- The boundary exchange parametrization `klog ↦ 10^{\mathrm{klog}}` is strictly increasing. -/
theorem strictMono_boundaryExchangeRate : StrictMono boundaryExchangeRate :=
  fun _ _ hlt ↦ Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt

/-! ### 2. Constitutive water retention curves, diffusivities, and Mualem scaling -/

/-- Constitutive water retention curve `Θ = Θ(ψ)` relating pressure head `ψ` to effective
saturation `Θ`: monotone nondecreasing on the unsaturated regime `(-∞, 0]`, valued in `[0, 1]` for
`ψ ≤ 0`, and identically equal to `1` in the saturated regime `ψ > 0`. -/
def IsWaterRetentionCurve (Θf : ℝ → ℝ) : Prop :=
  MonotoneOn Θf (Set.Iic 0) ∧ (∀ ψ ≤ 0, Θf ψ ∈ Set.Icc 0 1) ∧ ∀ ψ > 0, Θf ψ = 1

theorem isWaterRetentionCurve_def (Θf : ℝ → ℝ) :
    IsWaterRetentionCurve Θf =
      (MonotoneOn Θf (Set.Iic 0) ∧ (∀ ψ ≤ 0, Θf ψ ∈ Set.Icc 0 1) ∧ ∀ ψ > 0, Θf ψ = 1) :=
  rfl

@[simp, grind =]
theorem isWaterRetentionCurve_iff {Θf : ℝ → ℝ} :
    IsWaterRetentionCurve Θf ↔
      MonotoneOn Θf (Set.Iic 0) ∧ (∀ ψ ≤ 0, Θf ψ ∈ Set.Icc 0 1) ∧ ∀ ψ > 0, Θf ψ = 1 :=
  Iff.rfl

/-- Every water retention curve takes values in `[0, 1]` at all pressure heads `ψ : ℝ`. -/
theorem IsWaterRetentionCurve.mem_Icc {Θf : ℝ → ℝ} (h : IsWaterRetentionCurve Θf) (ψ : ℝ) :
    Θf ψ ∈ Set.Icc 0 1 := by
  rcases le_or_gt ψ 0 with hψ | hψ
  · exact h.2.1 ψ hψ
  · rw [h.2.2 ψ hψ]
    exact ⟨zero_le_one, le_rfl⟩

/-- Every water retention curve is globally monotone nondecreasing on `ℝ`. -/
theorem IsWaterRetentionCurve.monotone {Θf : ℝ → ℝ} (h : IsWaterRetentionCurve Θf) :
    Monotone Θf := by
  intro ψ₁ ψ₂ hle
  rcases le_or_gt ψ₂ 0 with hψ₂ | hψ₂
  · exact h.1 (le_trans hle hψ₂) hψ₂ hle
  · rw [h.2.2 ψ₂ hψ₂]
    exact (h.mem_Icc ψ₁).2

/-- Any right inverse `ψf` of a water retention curve `Θf` on `Set.Ioo 0 1` takes nonpositive
(unsaturated) pressure values on `Set.Ioo 0 1`. -/
theorem IsWaterRetentionCurve.inv_nonpos_of_mem_Ioo {Θf ψf : ℝ → ℝ}
    (h : IsWaterRetentionCurve Θf) (hinv : ∀ Θ ∈ Set.Ioo (0 : ℝ) 1, Θf (ψf Θ) = Θ)
    {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo (0 : ℝ) 1) :
    ψf Θ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have heq : Θ = 1 := by
    rw [← hinv Θ hΘ, h.2.2 (ψf Θ) hpos]
  exact hΘ.2.ne heq

/-- If `Θf` is strictly increasing (or monotone) on a set `s` containing `ψf '' Set.Ioo 0 1` and
`ψf` is a right inverse of `Θf` on `Set.Ioo 0 1`, then `ψf` is strictly increasing on
`Set.Ioo 0 1`. -/
theorem strictMonoOn_inv_Ioo_of_strictMonoOn {Θf ψf : ℝ → ℝ} {s : Set ℝ}
    (hmono : StrictMonoOn Θf s) (hmem : ∀ Θ ∈ Set.Ioo (0 : ℝ) 1, ψf Θ ∈ s)
    (hinv : ∀ Θ ∈ Set.Ioo (0 : ℝ) 1, Θf (ψf Θ) = Θ) :
    StrictMonoOn ψf (Set.Ioo 0 1) := by
  intro Θ₁ hΘ₁ Θ₂ hΘ₂ hlt
  by_contra hge
  push Not at hge
  have hle : Θf (ψf Θ₂) ≤ Θf (ψf Θ₁) :=
    hmono.monotoneOn (hmem Θ₂ hΘ₂) (hmem Θ₁ hΘ₁) hge
  rw [hinv Θ₁ hΘ₁, hinv Θ₂ hΘ₂] at hle
  exact not_lt_of_ge hle hlt

/-- If `Θf` is a water retention curve and `ψf` is a right inverse of `Θf` on `Set.Ioo 0 1`, then
`ψf` is strictly increasing on `Set.Ioo 0 1`. -/
theorem IsWaterRetentionCurve.strictMonoOn_inv_Ioo {Θf ψf : ℝ → ℝ}
    (h : IsWaterRetentionCurve Θf) (hinv : ∀ Θ ∈ Set.Ioo (0 : ℝ) 1, Θf (ψf Θ) = Θ) :
    StrictMonoOn ψf (Set.Ioo 0 1) := by
  intro Θ₁ hΘ₁ Θ₂ hΘ₂ hlt
  by_contra hge
  push Not at hge
  have hle : Θf (ψf Θ₂) ≤ Θf (ψf Θ₁) := h.monotone hge
  rw [hinv Θ₁ hΘ₁, hinv Θ₂ hΘ₂] at hle
  exact not_lt_of_ge hle hlt

/-- If `Θf` is strictly increasing on a subinterval `s` containing `ψf '' Set.Ioo 0 1` and `ψf` is
its inverse on `Set.Ioo 0 1`, then `0 ≤ deriv ψf Θ` for all `Θ ∈ Set.Ioo 0 1`. -/
theorem deriv_inv_nonneg_of_strictMonoOn {Θf ψf : ℝ → ℝ} {s : Set ℝ}
    (hmono : StrictMonoOn Θf s) (hmem : ∀ Θ ∈ Set.Ioo (0 : ℝ) 1, ψf Θ ∈ s)
    (hinv : ∀ Θ ∈ Set.Ioo (0 : ℝ) 1, Θf (ψf Θ) = Θ)
    {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ deriv ψf Θ := by
  have hψmono := (strictMonoOn_inv_Ioo_of_strictMonoOn hmono hmem hinv).monotoneOn
  rw [← derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hΘ)]
  exact hψmono.derivWithin_nonneg

/-- For any water retention curve `Θf` and right inverse `ψf` on `Set.Ioo 0 1`, the capillary
pressure derivative satisfies `0 ≤ deriv ψf Θ` for every `Θ ∈ Set.Ioo 0 1`. -/
theorem IsWaterRetentionCurve.deriv_inv_nonneg {Θf ψf : ℝ → ℝ}
    (h : IsWaterRetentionCurve Θf) (hinv : ∀ Θ ∈ Set.Ioo (0 : ℝ) 1, Θf (ψf Θ) = Θ)
    {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ deriv ψf Θ := by
  rw [← derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hΘ)]
  exact (h.strictMonoOn_inv_Ioo hinv).monotoneOn.derivWithin_nonneg

/-- Volumetric nonlinear diffusivity `D(θ) = K(ψ(θ)) ∂_θ ψ(θ)` for pressure-dependent hydraulic
conductivity `K` and inverse retention curve `ψ`. -/
noncomputable def volumetricDiffusivity (K ψ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  K (ψ θ) * deriv ψ θ

/-- Saturation nonlinear diffusivity `D(Θ) = (K(ψ(Θ)) / (μ (θ_s - θ_r))) ∂_Θ ψ(Θ)` incorporating
liquid viscosity `μ` and active pore capacity `θs - θr`. -/
noncomputable def saturationDiffusivity (K_psi ψ : ℝ → ℝ) (μ θr θs Θ : ℝ) : ℝ :=
  K_psi (ψ Θ) / (μ * (θs - θr)) * deriv ψ Θ

/-- Direct Darcy nonlinear diffusivity `D(Θ) = (K(Θ) / (μ (θ_s - θ_r))) ∂_Θ ψ(Θ)` reconstructed
from independently specified saturation conductivity `K(Θ)` and capillary pressure `ψ(Θ)`. -/
noncomputable def darcyDiffusivity (K ψ : ℝ → ℝ) (μ θr θs Θ : ℝ) : ℝ :=
  K Θ / (μ * (θs - θr)) * deriv ψ Θ

theorem volumetricDiffusivity_def (K ψ : ℝ → ℝ) (θ : ℝ) :
    volumetricDiffusivity K ψ θ = K (ψ θ) * deriv ψ θ :=
  rfl

theorem saturationDiffusivity_def (K_psi ψ : ℝ → ℝ) (μ θr θs Θ : ℝ) :
    saturationDiffusivity K_psi ψ μ θr θs Θ = K_psi (ψ Θ) / (μ * (θs - θr)) * deriv ψ Θ :=
  rfl

theorem darcyDiffusivity_def (K ψ : ℝ → ℝ) (μ θr θs Θ : ℝ) :
    darcyDiffusivity K ψ μ θr θs Θ = K Θ / (μ * (θs - θr)) * deriv ψ Θ :=
  rfl

@[simp, grind =]
theorem saturationDiffusivity_eq_darcyDiffusivity (K_psi ψ : ℝ → ℝ) (μ θr θs Θ : ℝ) :
    saturationDiffusivity K_psi ψ μ θr θs Θ =
      darcyDiffusivity (fun s ↦ K_psi (ψ s)) ψ μ θr θs Θ :=
  rfl

/-- Darcy diffusivity is nonnegative when conductivity `K Θ`, viscosity `μ`, active capacity
`θs - θr`, and pressure derivative `deriv ψ Θ` are nonnegative. -/
theorem darcyDiffusivity_nonneg {K ψ : ℝ → ℝ} {μ θr θs Θ : ℝ}
    (hK : 0 ≤ K Θ) (hμ : 0 < μ) (hθ : θr < θs) (hd : 0 ≤ deriv ψ Θ) :
    0 ≤ darcyDiffusivity K ψ μ θr θs Θ := by
  have hden : 0 < μ * (θs - θr) := mul_pos hμ (sub_pos.mpr hθ)
  exact mul_nonneg (div_nonneg hK hden.le) hd

/-- Chain-rule bridge transforming volumetric diffusivity divided by liquid viscosity `μ` into
effective-saturation diffusivity under `ψ_vol(θ) = ψ_sat((θ - θ_r) / (θ_s - θ_r))`. -/
theorem darcyDiffusivity_eq_volumetricDiffusivity_div_viscosity
    {K_psi ψ_vol ψ_sat : ℝ → ℝ} {μ θr θs Θ : ℝ}
    (hψ : ∀ θ, ψ_vol θ = ψ_sat (effectiveSaturation θr θs θ))
    (hθ : θr < θs) (hdiff : DifferentiableAt ℝ ψ_sat Θ) :
    volumetricDiffusivity K_psi ψ_vol (volumetricWaterContent θr θs Θ) / μ =
      saturationDiffusivity K_psi ψ_sat μ θr θs Θ := by
  set θ₀ := volumetricWaterContent θr θs Θ
  have hΘ₀ : effectiveSaturation θr θs θ₀ = Θ :=
    effectiveSaturation_volumetricWaterContent hθ Θ
  have hcomp : HasDerivAt (fun θ ↦ ψ_sat (effectiveSaturation θr θs θ))
      (deriv ψ_sat Θ * (θs - θr)⁻¹) θ₀ := by
    have hd_sat : HasDerivAt ψ_sat (deriv ψ_sat Θ) (effectiveSaturation θr θs θ₀) := by
      rw [hΘ₀]
      exact hdiff.hasDerivAt
    exact hd_sat.comp θ₀ (hasDerivAt_effectiveSaturation θr θs θ₀)
  have hfun : ψ_vol = fun θ ↦ ψ_sat (effectiveSaturation θr θs θ) := funext hψ
  have hderiv : deriv ψ_vol θ₀ = deriv ψ_sat Θ * (θs - θr)⁻¹ := by
    rw [hfun]
    exact hcomp.deriv
  rw [volumetricDiffusivity, saturationDiffusivity, hψ θ₀, hΘ₀, hderiv]
  rw [← mul_assoc, ← div_eq_mul_inv, div_div, mul_comm (θs - θr) μ, mul_div_right_comm]

/-- Mualem's hydraulic conductivity functional
`K(Θ) = K_s Θ^{1/2} ((∫_0^Θ (ψ(s))⁻¹ ds) / (∫_0^1 (ψ(s))⁻¹ ds))^2`. -/
noncomputable def mualemConductivity (Ks : ℝ) (ψ : ℝ → ℝ) (Θ : ℝ) : ℝ :=
  Ks * Θ ^ ((1 : ℝ) / 2) * ((∫ s in (0 : ℝ)..Θ, (ψ s)⁻¹) / (∫ s in (0 : ℝ)..1, (ψ s)⁻¹)) ^ 2

theorem mualemConductivity_def (Ks : ℝ) (ψ : ℝ → ℝ) (Θ : ℝ) :
    mualemConductivity Ks ψ Θ =
      Ks * Θ ^ ((1 : ℝ) / 2) *
        ((∫ s in (0 : ℝ)..Θ, (ψ s)⁻¹) / (∫ s in (0 : ℝ)..1, (ψ s)⁻¹)) ^ 2 :=
  rfl

@[simp, grind =]
theorem mualemConductivity_zero (Ks : ℝ) (ψ : ℝ → ℝ) :
    mualemConductivity Ks ψ 0 = 0 := by
  simp [mualemConductivity]

@[simp, grind =]
theorem mualemConductivity_one (Ks : ℝ) (ψ : ℝ → ℝ)
    (hI : ∫ s in (0 : ℝ)..1, (ψ s)⁻¹ ≠ 0) :
    mualemConductivity Ks ψ 1 = Ks := by
  simp [mualemConductivity, div_self hI]

/-- Mualem conductivity is nonnegative whenever `0 ≤ Ks` and `0 ≤ Θ`. -/
theorem mualemConductivity_nonneg {Ks Θ : ℝ} (hKs : 0 ≤ Ks) (hΘ : 0 ≤ Θ) (ψ : ℝ → ℝ) :
    0 ≤ mualemConductivity Ks ψ Θ := by
  rw [mualemConductivity]
  exact mul_nonneg (mul_nonneg hKs (Real.rpow_nonneg hΘ _)) (sq_nonneg _)

/-- Mualem conductivity scales linearly with saturated hydraulic conductivity `Ks`. -/
theorem mualemConductivity_eq_mul_one (Ks : ℝ) (ψ : ℝ → ℝ) (Θ : ℝ) :
    mualemConductivity Ks ψ Θ = Ks * mualemConductivity 1 ψ Θ := by
  simp [mualemConductivity, mul_assoc]

/-- Scale invariance of Mualem conductivity under nonzero capillary pressure rescaling `ψ_b ≠ 0`:
the factor `ψ_b⁻¹` cancels identically between numerator and denominator integrals. -/
@[simp]
theorem mualemConductivity_const_mul (Ks : ℝ) {ψb : ℝ} (hψb : ψb ≠ 0) (ψhat : ℝ → ℝ) (Θ : ℝ) :
    mualemConductivity Ks (fun s ↦ ψb * ψhat s) Θ = mualemConductivity Ks ψhat Θ := by
  have hinv_ne : ψb⁻¹ ≠ 0 := inv_ne_zero hψb
  have hfun : (fun s ↦ (ψb * ψhat s)⁻¹) = fun s ↦ ψb⁻¹ * (ψhat s)⁻¹ := by
    ext s
    rw [mul_inv_rev, mul_comm]
  simp only [mualemConductivity, hfun, intervalIntegral.integral_const_mul,
    mul_div_mul_left _ _ hinv_ne]

/-- Combined diffusion scaling parameter `c = K_s ψ_b` governing overall moisture transport
strength. -/
def diffusionScaling (Ks ψb : ℝ) : ℝ :=
  Ks * ψb

theorem diffusionScaling_def (Ks ψb : ℝ) :
    diffusionScaling Ks ψb = Ks * ψb :=
  rfl

/-- General multiplicative factorization `D(Θ) = (K_s ψ_b) \widehat{D}(Θ)` of Darcy diffusivity
under conductivity scaling `K(Θ) = K_s \widehat{K}(Θ)` and capillary pressure scaling
`ψ(Θ) = ψ_b \widehat{ψ}(Θ)`. -/
theorem darcyDiffusivity_scale {K Khat ψhat : ℝ → ℝ} {Ks ψb μ θr θs Θ : ℝ}
    (hK : K Θ = Ks * Khat Θ) :
    darcyDiffusivity K (fun s ↦ ψb * ψhat s) μ θr θs Θ =
      diffusionScaling Ks ψb * darcyDiffusivity Khat ψhat μ θr θs Θ := by
  rw [darcyDiffusivity, darcyDiffusivity, diffusionScaling, hK, deriv_const_mul_field]
  ring

/-- Mualem–Darcy multiplicative scaling law: for `ψ_b ≠ 0`, rescaling capillary pressure by `ψ_b`
and saturated conductivity by `K_s` factors Darcy diffusivity as `c \widehat{D}(Θ)` with
`c = diffusionScaling Ks ψb` and unit-scale Mualem diffusivity `\widehat{D}`. -/
theorem darcyDiffusivity_mualemConductivity_scale {Ks ψb μ θr θs Θ : ℝ} (hψb : ψb ≠ 0)
    (ψhat : ℝ → ℝ) :
    darcyDiffusivity (mualemConductivity Ks (fun s ↦ ψb * ψhat s)) (fun s ↦ ψb * ψhat s)
        μ θr θs Θ =
      diffusionScaling Ks ψb *
        darcyDiffusivity (mualemConductivity 1 ψhat) ψhat μ θr θs Θ := by
  apply darcyDiffusivity_scale
  rw [mualemConductivity_const_mul Ks hψb ψhat Θ, mualemConductivity_eq_mul_one]

/-- Any two parameter pairs `(Ks₁, ψb₁)` and `(Ks₂, ψb₂)` with nonzero pressure scales and equal
product `K_{s,1} ψ_{b,1} = K_{s,2} ψ_{b,2}` generate the exact same Mualem–Darcy diffusivity
curve. -/
theorem darcyDiffusivity_mualemConductivity_congr_of_diffusionScaling_eq
    {Ks₁ ψb₁ Ks₂ ψb₂ μ θr θs Θ : ℝ}
    (hc : diffusionScaling Ks₁ ψb₁ = diffusionScaling Ks₂ ψb₂)
    (hψb₁ : ψb₁ ≠ 0) (hψb₂ : ψb₂ ≠ 0) (ψhat : ℝ → ℝ) :
    darcyDiffusivity (mualemConductivity Ks₁ (fun s ↦ ψb₁ * ψhat s)) (fun s ↦ ψb₁ * ψhat s)
        μ θr θs Θ =
      darcyDiffusivity (mualemConductivity Ks₂ (fun s ↦ ψb₂ * ψhat s)) (fun s ↦ ψb₂ * ψhat s)
        μ θr θs Θ := by
  rw [darcyDiffusivity_mualemConductivity_scale hψb₁,
    darcyDiffusivity_mualemConductivity_scale hψb₂, hc]

/-! ### 3. 1D Richards PDE equivalence, IBVP, cumulative uptake, and witnesses -/

/-- Classical 1D pressure-head Richards PDE solution on `(0, L) × (0, T)`:
`∂_t (θ(ψ(z, t))) = ∂_z (K(ψ(z, t)) ∂_z ψ(z, t))`, with explicit temporal and spatial
differentiability on the interior cylinder. -/
def IsRichardsPressureSol (θ_wrc K : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (L T : ℝ) : Prop :=
  ∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
    DifferentiableAt ℝ (fun τ ↦ θ_wrc (ψ z τ)) t ∧
    DifferentiableAt ℝ (fun ζ ↦ ψ ζ t) z ∧
    HasDerivAt (fun ζ ↦ K (ψ ζ t) * deriv (fun ξ ↦ ψ ξ t) ζ)
      (deriv (fun τ ↦ θ_wrc (ψ z τ)) t) z

/-- Classical 1D volumetric diffusion-form Richards PDE solution on `(0, L) × (0, T)`:
`∂_t θ(z, t) = ∂_z (D(θ(z, t)) ∂_z θ(z, t))`. -/
def IsRichardsVolumetricSol (D : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (L T : ℝ) : Prop :=
  ∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
    DifferentiableAt ℝ (fun τ ↦ θ z τ) t ∧
    DifferentiableAt ℝ (fun ζ ↦ θ ζ t) z ∧
    HasDerivAt (fun ζ ↦ D (θ ζ t) * deriv (fun ξ ↦ θ ξ t) ζ)
      (deriv (fun τ ↦ θ z τ) t) z

/-- Classical 1D effective-saturation Richards PDE solution on `(0, L) × (0, T)`:
`∂_t Θ(z, t) = ∂_z (D(Θ(z, t)) ∂_z Θ(z, t))`. -/
def IsRichardsSaturationSol (D : ℝ → ℝ) (Θ : ℝ → ℝ → ℝ) (L T : ℝ) : Prop :=
  ∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
    DifferentiableAt ℝ (fun τ ↦ Θ z τ) t ∧
    DifferentiableAt ℝ (fun ζ ↦ Θ ζ t) z ∧
    HasDerivAt (fun ζ ↦ D (Θ ζ t) * deriv (fun ξ ↦ Θ ξ t) ζ)
      (deriv (fun τ ↦ Θ z τ) t) z

/-- Classical solution of the 1D capillary imbibition initial-boundary value problem on
`[0, L] × [0, T]` with uniform initial saturation `Θ₀` on `(0, L]`, bottom Dirichlet saturation
`Θ(0, t) = 1` on `[0, T]`, and top Robin moisture-exchange boundary condition
`∂_z Θ(L, t) = K_w (Θ_ext - Θ(L, t))` on `[0, T]`. -/
def IsImbibitionIBVPSol (D : ℝ → ℝ) (L T Θ₀ Kw Θext : ℝ) (Θ : ℝ → ℝ → ℝ) : Prop :=
  IsRichardsSaturationSol D Θ L T ∧
  (∀ z ∈ Set.Ioc 0 L, Θ z 0 = Θ₀) ∧
  (∀ t ∈ Set.Icc 0 T, Θ 0 t = 1) ∧
  ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun z ↦ Θ z t) (Kw * (Θext - Θ L t)) (Set.Icc 0 L) L

theorem isRichardsPressureSol_def (θ_wrc K : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (L T : ℝ) :
    IsRichardsPressureSol θ_wrc K ψ L T =
      (∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun τ ↦ θ_wrc (ψ z τ)) t ∧
        DifferentiableAt ℝ (fun ζ ↦ ψ ζ t) z ∧
        HasDerivAt (fun ζ ↦ K (ψ ζ t) * deriv (fun ξ ↦ ψ ξ t) ζ)
          (deriv (fun τ ↦ θ_wrc (ψ z τ)) t) z) :=
  rfl

@[simp, grind =]
theorem isRichardsPressureSol_iff {θ_wrc K : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {L T : ℝ} :
    IsRichardsPressureSol θ_wrc K ψ L T ↔
      ∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun τ ↦ θ_wrc (ψ z τ)) t ∧
        DifferentiableAt ℝ (fun ζ ↦ ψ ζ t) z ∧
        HasDerivAt (fun ζ ↦ K (ψ ζ t) * deriv (fun ξ ↦ ψ ξ t) ζ)
          (deriv (fun τ ↦ θ_wrc (ψ z τ)) t) z :=
  Iff.rfl

theorem isRichardsVolumetricSol_def (D : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) (L T : ℝ) :
    IsRichardsVolumetricSol D θ L T =
      (∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun τ ↦ θ z τ) t ∧
        DifferentiableAt ℝ (fun ζ ↦ θ ζ t) z ∧
        HasDerivAt (fun ζ ↦ D (θ ζ t) * deriv (fun ξ ↦ θ ξ t) ζ)
          (deriv (fun τ ↦ θ z τ) t) z) :=
  rfl

@[simp, grind =]
theorem isRichardsVolumetricSol_iff {D : ℝ → ℝ} {θ : ℝ → ℝ → ℝ} {L T : ℝ} :
    IsRichardsVolumetricSol D θ L T ↔
      ∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun τ ↦ θ z τ) t ∧
        DifferentiableAt ℝ (fun ζ ↦ θ ζ t) z ∧
        HasDerivAt (fun ζ ↦ D (θ ζ t) * deriv (fun ξ ↦ θ ξ t) ζ)
          (deriv (fun τ ↦ θ z τ) t) z :=
  Iff.rfl

theorem isRichardsSaturationSol_def (D : ℝ → ℝ) (Θ : ℝ → ℝ → ℝ) (L T : ℝ) :
    IsRichardsSaturationSol D Θ L T =
      (∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun τ ↦ Θ z τ) t ∧
        DifferentiableAt ℝ (fun ζ ↦ Θ ζ t) z ∧
        HasDerivAt (fun ζ ↦ D (Θ ζ t) * deriv (fun ξ ↦ Θ ξ t) ζ)
          (deriv (fun τ ↦ Θ z τ) t) z) :=
  rfl

@[simp, grind =]
theorem isRichardsSaturationSol_iff {D : ℝ → ℝ} {Θ : ℝ → ℝ → ℝ} {L T : ℝ} :
    IsRichardsSaturationSol D Θ L T ↔
      ∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun τ ↦ Θ z τ) t ∧
        DifferentiableAt ℝ (fun ζ ↦ Θ ζ t) z ∧
        HasDerivAt (fun ζ ↦ D (Θ ζ t) * deriv (fun ξ ↦ Θ ξ t) ζ)
          (deriv (fun τ ↦ Θ z τ) t) z :=
  Iff.rfl

theorem isImbibitionIBVPSol_def (D : ℝ → ℝ) (L T Θ₀ Kw Θext : ℝ) (Θ : ℝ → ℝ → ℝ) :
    IsImbibitionIBVPSol D L T Θ₀ Kw Θext Θ =
      (IsRichardsSaturationSol D Θ L T ∧
        (∀ z ∈ Set.Ioc 0 L, Θ z 0 = Θ₀) ∧
        (∀ t ∈ Set.Icc 0 T, Θ 0 t = 1) ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun z ↦ Θ z t) (Kw * (Θext - Θ L t)) (Set.Icc 0 L) L) :=
  rfl

@[simp, grind =]
theorem isImbibitionIBVPSol_iff {D : ℝ → ℝ} {L T Θ₀ Kw Θext : ℝ} {Θ : ℝ → ℝ → ℝ} :
    IsImbibitionIBVPSol D L T Θ₀ Kw Θext Θ ↔
      IsRichardsSaturationSol D Θ L T ∧
        (∀ z ∈ Set.Ioc 0 L, Θ z 0 = Θ₀) ∧
        (∀ t ∈ Set.Icc 0 T, Θ 0 t = 1) ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun z ↦ Θ z t) (Kw * (Θext - Θ L t)) (Set.Icc 0 L) L :=
  Iff.rfl

/-- Chain-rule equivalence between the pressure-head Richards equation
`∂_t(θ(ψ)) = ∂_z(K(ψ) ∂_z ψ)` and the volumetric diffusion-form Richards equation
`∂_t θ = ∂_z(D(θ) ∂_z θ)` with `D = volumetricDiffusivity K ψ_inv`. -/
theorem isRichardsPressureSol_iff_isRichardsVolumetricSol
    {θ_wrc K ψ_inv : ℝ → ℝ} {ψ θ_sol : ℝ → ℝ → ℝ} {L T : ℝ}
    (hinv : ∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, θ_wrc (ψ_inv (θ_sol z t)) = θ_sol z t)
    (hψ : ∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, ψ z t = ψ_inv (θ_sol z t))
    (hψ_diff : ∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ ψ_inv (θ_sol z t))
    (hθ_diff : ∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ θ_wrc (ψ z t)) :
    IsRichardsPressureSol θ_wrc K ψ L T ↔
      IsRichardsVolumetricSol (volumetricDiffusivity K ψ_inv) θ_sol L T := by
  have ht_eq : ∀ z ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
      (fun τ ↦ θ_wrc (ψ z τ)) =ᶠ[nhds t] (fun τ ↦ θ_sol z τ) := by
    intro z hz t ht
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    rw [hψ z hz τ hτ, hinv z hz τ hτ]
  have hz_ψ_eq : ∀ t ∈ Set.Ioo 0 T, ∀ ζ ∈ Set.Ioo 0 L,
      (fun ξ ↦ ψ ξ t) =ᶠ[nhds ζ] (fun ξ ↦ ψ_inv (θ_sol ξ t)) := by
    intro t ht ζ hζ
    filter_upwards [isOpen_Ioo.mem_nhds hζ] with ξ hξ
    exact hψ ξ hξ t ht
  have hz_θ_eq : ∀ t ∈ Set.Ioo 0 T, ∀ ζ ∈ Set.Ioo 0 L,
      (fun ξ ↦ θ_sol ξ t) =ᶠ[nhds ζ] (fun ξ ↦ θ_wrc (ψ ξ t)) := by
    intro t ht ζ hζ
    filter_upwards [isOpen_Ioo.mem_nhds hζ] with ξ hξ
    rw [hψ ξ hξ t ht, hinv ξ hξ t ht]
  constructor
  · intro hpres z hz t ht
    have hθ_z_all : ∀ ζ ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun ξ ↦ θ_sol ξ t) ζ := by
      intro ζ hζ
      exact (hz_θ_eq t ht ζ hζ).differentiableAt_iff.mpr
        ((hθ_diff ζ hζ t ht).comp ζ (hpres ζ hζ t ht).2.1)
    have hflux : (fun ζ ↦ K (ψ ζ t) * deriv (fun ξ ↦ ψ ξ t) ζ) =ᶠ[nhds z]
        (fun ζ ↦ volumetricDiffusivity K ψ_inv (θ_sol ζ t) * deriv (fun ξ ↦ θ_sol ξ t) ζ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with ζ hζ
      have hd_ψ : deriv (fun ξ ↦ ψ ξ t) ζ =
          deriv ψ_inv (θ_sol ζ t) * deriv (fun ξ ↦ θ_sol ξ t) ζ := by
        rw [(hz_ψ_eq t ht ζ hζ).deriv_eq]
        exact deriv_comp ζ (hψ_diff ζ hζ t ht) (hθ_z_all ζ hζ)
      rw [hψ ζ hζ t ht, hd_ψ, volumetricDiffusivity, mul_assoc]
    obtain ⟨hdt, _, hpde⟩ := hpres z hz t ht
    refine ⟨(ht_eq z hz t ht).differentiableAt_iff.mp hdt, hθ_z_all z hz, ?_⟩
    rw [← (ht_eq z hz t ht).deriv_eq]
    exact hflux.hasDerivAt_iff.mp hpde
  · intro hvol z hz t ht
    have hψ_z_all : ∀ ζ ∈ Set.Ioo 0 L, DifferentiableAt ℝ (fun ξ ↦ ψ ξ t) ζ := by
      intro ζ hζ
      exact (hz_ψ_eq t ht ζ hζ).differentiableAt_iff.mpr
        ((hψ_diff ζ hζ t ht).comp ζ (hvol ζ hζ t ht).2.1)
    have hflux : (fun ζ ↦ K (ψ ζ t) * deriv (fun ξ ↦ ψ ξ t) ζ) =ᶠ[nhds z]
        (fun ζ ↦ volumetricDiffusivity K ψ_inv (θ_sol ζ t) * deriv (fun ξ ↦ θ_sol ξ t) ζ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with ζ hζ
      have hd_ψ : deriv (fun ξ ↦ ψ ξ t) ζ =
          deriv ψ_inv (θ_sol ζ t) * deriv (fun ξ ↦ θ_sol ξ t) ζ := by
        rw [(hz_ψ_eq t ht ζ hζ).deriv_eq]
        exact deriv_comp ζ (hψ_diff ζ hζ t ht) (hvol ζ hζ t ht).2.1
      rw [hψ ζ hζ t ht, hd_ψ, volumetricDiffusivity, mul_assoc]
    obtain ⟨hdt, _, hpde⟩ := hvol z hz t ht
    refine ⟨(ht_eq z hz t ht).differentiableAt_iff.mpr hdt, hψ_z_all z hz, ?_⟩
    rw [(ht_eq z hz t ht).deriv_eq]
    exact hflux.hasDerivAt_iff.mpr hpde

private lemma differentiableAt_volumetricWaterContent_comp {θr θs x : ℝ} (hθ : θr < θs)
    (f : ℝ → ℝ) :
    DifferentiableAt ℝ (fun s ↦ volumetricWaterContent θr θs (f s)) x ↔
      DifferentiableAt ℝ f x := by
  have hc : θs - θr ≠ 0 := sub_ne_zero.mpr hθ.ne'
  constructor
  · intro hd
    have hsub : DifferentiableAt ℝ (fun s ↦ (θs - θr)⁻¹ *
        (volumetricWaterContent θr θs (f s) - θr)) x :=
      (hd.sub_const θr).const_mul (θs - θr)⁻¹
    simpa [volumetricWaterContent, inv_mul_cancel_left₀ hc] using hsub
  · intro hd
    exact (hd.const_mul (θs - θr)).add_const θr

private lemma deriv_volumetricWaterContent_comp (θr θs x : ℝ) (f : ℝ → ℝ) :
    deriv (fun s ↦ volumetricWaterContent θr θs (f s)) x = (θs - θr) * deriv f x := by
  simp only [volumetricWaterContent, deriv_add_const, deriv_const_mul_field]

/-- Equivalence between the 1D volumetric diffusion-form Richards equation for
`θ(z, t) = (θ_s - θ_r) Θ(z, t) + θ_r` and the 1D effective-saturation Richards equation for `Θ`
when `θr < θs`. -/
theorem isRichardsVolumetricSol_volumetricWaterContent_iff
    {θr θs L T : ℝ} (hθ : θr < θs) (D_vol : ℝ → ℝ) (Θ : ℝ → ℝ → ℝ) :
    IsRichardsVolumetricSol D_vol (fun z t ↦ volumetricWaterContent θr θs (Θ z t)) L T ↔
      IsRichardsSaturationSol (fun u ↦ D_vol (volumetricWaterContent θr θs u)) Θ L T := by
  have hc : θs - θr ≠ 0 := sub_ne_zero.mpr hθ.ne'
  have hflux_fn : ∀ t,
      (fun ζ ↦ D_vol (volumetricWaterContent θr θs (Θ ζ t)) *
          deriv (fun ξ ↦ volumetricWaterContent θr θs (Θ ξ t)) ζ) =
        fun ζ ↦ (θs - θr) * ((fun u ↦ D_vol (volumetricWaterContent θr θs u)) (Θ ζ t) *
          deriv (fun ξ ↦ Θ ξ t) ζ) := by
    intro t
    ext ζ
    rw [deriv_volumetricWaterContent_comp]
    ring
  constructor
  · intro hvol z hz t ht
    obtain ⟨hdt, hdz, hpde⟩ := hvol z hz t ht
    refine ⟨(differentiableAt_volumetricWaterContent_comp hθ _).mp hdt,
      (differentiableAt_volumetricWaterContent_comp hθ _).mp hdz, ?_⟩
    rw [hflux_fn t, deriv_volumetricWaterContent_comp] at hpde
    have hpde' := hpde.const_mul (θs - θr)⁻¹
    rw [inv_mul_cancel_left₀ hc] at hpde'
    have hcancel : (fun y ↦ (θs - θr)⁻¹ *
        ((θs - θr) * ((fun u ↦ D_vol (volumetricWaterContent θr θs u)) (Θ y t) *
          deriv (fun ξ ↦ Θ ξ t) y))) =
        fun ζ ↦ D_vol (volumetricWaterContent θr θs (Θ ζ t)) * deriv (fun ξ ↦ Θ ξ t) ζ := by
      ext ζ
      exact inv_mul_cancel_left₀ hc _
    rwa [hcancel] at hpde'
  · intro hsat z hz t ht
    obtain ⟨hdt, hdz, hpde⟩ := hsat z hz t ht
    refine ⟨(differentiableAt_volumetricWaterContent_comp hθ _).mpr hdt,
      (differentiableAt_volumetricWaterContent_comp hθ _).mpr hdz, ?_⟩
    rw [hflux_fn t, deriv_volumetricWaterContent_comp]
    exact hpde.const_mul (θs - θr)

/-- Pointwise diffusivity congruence for `IsRichardsSaturationSol`. -/
theorem isRichardsSaturationSol_congr {D₁ D₂ : ℝ → ℝ} {Θ : ℝ → ℝ → ℝ} {L T : ℝ}
    (hD : ∀ u, D₁ u = D₂ u) :
    IsRichardsSaturationSol D₁ Θ L T ↔ IsRichardsSaturationSol D₂ Θ L T := by
  have hfun : D₁ = D₂ := funext hD
  rw [hfun]

/-- Pointwise diffusivity congruence for the imbibition IBVP `IsImbibitionIBVPSol`. -/
theorem isImbibitionIBVPSol_congr {D₁ D₂ : ℝ → ℝ} {L T Θ₀ Kw Θext : ℝ} {Θ : ℝ → ℝ → ℝ}
    (hD : ∀ u, D₁ u = D₂ u) :
    IsImbibitionIBVPSol D₁ L T Θ₀ Kw Θext Θ ↔ IsImbibitionIBVPSol D₂ L T Θ₀ Kw Θext Θ := by
  have hfun : D₁ = D₂ := funext hD
  rw [hfun]

/-- Structural non-identifiability of `(K_s, ψ_b)` in the imbibition IBVP: any two parameter pairs
`(Ks₁, ψb₁)` and `(Ks₂, ψb₂)` with `diffusionScaling Ks₁ ψb₁ = diffusionScaling Ks₂ ψb₂` yield
equivalent imbibition initial-boundary value problems. -/
theorem isImbibitionIBVPSol_scale_invariance
    {Khat ψhat : ℝ → ℝ} {Ks₁ ψb₁ Ks₂ ψb₂ μ θr θs L T Θ₀ Kw Θext : ℝ} {Θ : ℝ → ℝ → ℝ}
    (hc : diffusionScaling Ks₁ ψb₁ = diffusionScaling Ks₂ ψb₂) :
    IsImbibitionIBVPSol
        (darcyDiffusivity (fun s ↦ Ks₁ * Khat s) (fun s ↦ ψb₁ * ψhat s) μ θr θs)
        L T Θ₀ Kw Θext Θ ↔
      IsImbibitionIBVPSol
        (darcyDiffusivity (fun s ↦ Ks₂ * Khat s) (fun s ↦ ψb₂ * ψhat s) μ θr θs)
        L T Θ₀ Kw Θext Θ := by
  apply isImbibitionIBVPSol_congr
  intro u
  rw [darcyDiffusivity_scale rfl, darcyDiffusivity_scale rfl, hc]

/-- Structural non-identifiability of `(K_s, ψ_b)` in the Mualem–Darcy imbibition IBVP: for
`ψb₁ ≠ 0` and `ψb₂ ≠ 0` with `K_{s,1} ψ_{b,1} = K_{s,2} ψ_{b,2}`, the full imbibition IBVP has
identical solution sets. -/
theorem isImbibitionIBVPSol_mualem_scale_invariance
    {ψhat : ℝ → ℝ} {Ks₁ ψb₁ Ks₂ ψb₂ μ θr θs L T Θ₀ Kw Θext : ℝ} {Θ : ℝ → ℝ → ℝ}
    (hc : diffusionScaling Ks₁ ψb₁ = diffusionScaling Ks₂ ψb₂)
    (hψb₁ : ψb₁ ≠ 0) (hψb₂ : ψb₂ ≠ 0) :
    IsImbibitionIBVPSol
        (darcyDiffusivity (mualemConductivity Ks₁ (fun s ↦ ψb₁ * ψhat s))
          (fun s ↦ ψb₁ * ψhat s) μ θr θs)
        L T Θ₀ Kw Θext Θ ↔
      IsImbibitionIBVPSol
        (darcyDiffusivity (mualemConductivity Ks₂ (fun s ↦ ψb₂ * ψhat s))
          (fun s ↦ ψb₂ * ψhat s) μ θr θs)
        L T Θ₀ Kw Θext Θ :=
  isImbibitionIBVPSol_congr fun u ↦
    darcyDiffusivity_mualemConductivity_congr_of_diffusionScaling_eq (Θ := u) hc hψb₁ hψb₂ ψhat

/-- Continuous cumulative water uptake per unit cross-sectional area
`Q(t) = ρ ∫_0^L Θ(z, t) dz`. -/
noncomputable def cumulativeWaterUptake (ρ L : ℝ) (Θ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ρ * ∫ z in (0 : ℝ)..L, Θ z t

theorem cumulativeWaterUptake_def (ρ L : ℝ) (Θ : ℝ → ℝ → ℝ) (t : ℝ) :
    cumulativeWaterUptake ρ L Θ t = ρ * ∫ z in (0 : ℝ)..L, Θ z t :=
  rfl

@[simp, grind =]
theorem cumulativeWaterUptake_zero_length (ρ : ℝ) (Θ : ℝ → ℝ → ℝ) (t : ℝ) :
    cumulativeWaterUptake ρ 0 Θ t = 0 := by
  simp [cumulativeWaterUptake]

@[simp, grind =]
theorem cumulativeWaterUptake_zero_density (L : ℝ) (Θ : ℝ → ℝ → ℝ) (t : ℝ) :
    cumulativeWaterUptake 0 L Θ t = 0 := by
  simp [cumulativeWaterUptake]

/-- One-dimensional mass-balance / FTC flux identity on `[0, L]`: when the Darcy moisture flux
`q(z) = D(Θ(z, t)) ∂_z Θ(z, t)` is continuous on `[0, L]` and has spatial derivative `∂_t Θ(z, t)`
on `(0, L)` with interval-integrable `z ↦ ∂_t Θ(z, t)` on `0..L`, the integrated moisture
accumulation rate equals `ρ (q(L) - q(0))`. -/
theorem uptake_rate_eq_boundary_flux_diff
    {ρ L t : ℝ} {D : ℝ → ℝ} {Θ : ℝ → ℝ → ℝ} (hL : 0 < L)
    (hcont : ContinuousOn (fun z ↦ D (Θ z t) * deriv (fun ζ ↦ Θ ζ t) z) (Set.Icc 0 L))
    (hpde : ∀ z ∈ Set.Ioo 0 L,
      HasDerivAt (fun ζ ↦ D (Θ ζ t) * deriv (fun ξ ↦ Θ ξ t) ζ)
        (deriv (fun τ ↦ Θ z τ) t) z)
    (hint : IntervalIntegrable (fun z ↦ deriv (fun τ ↦ Θ z τ) t) MeasureTheory.volume 0 L) :
    ρ * ∫ z in (0 : ℝ)..L, deriv (fun τ ↦ Θ z τ) t =
      ρ * (D (Θ L t) * deriv (fun ζ ↦ Θ ζ t) L - D (Θ 0 t) * deriv (fun ζ ↦ Θ ζ t) 0) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hcont hpde hint]

/-- Under the top Robin boundary condition `∂_z Θ(L, t) = K_w (Θ_ext - Θ(L, t))` and bottom
Dirichlet saturation condition `Θ(0, t) = 1`, the integrated moisture accumulation rate equals the
net top-minus-bottom boundary flux `ρ (D(Θ(L, t)) K_w (Θ_ext - Θ(L, t)) - D(1) ∂_z Θ(0, t))`. -/
theorem uptake_rate_eq_robin_dirichlet_flux
    {ρ L Kw Θext t : ℝ} {D : ℝ → ℝ} {Θ : ℝ → ℝ → ℝ} (hL : 0 < L)
    (hcont : ContinuousOn (fun z ↦ D (Θ z t) * deriv (fun ζ ↦ Θ ζ t) z) (Set.Icc 0 L))
    (hpde : ∀ z ∈ Set.Ioo 0 L,
      HasDerivAt (fun ζ ↦ D (Θ ζ t) * deriv (fun ξ ↦ Θ ξ t) ζ)
        (deriv (fun τ ↦ Θ z τ) t) z)
    (hint : IntervalIntegrable (fun z ↦ deriv (fun τ ↦ Θ z τ) t) MeasureTheory.volume 0 L)
    (hRobin : deriv (fun ζ ↦ Θ ζ t) L = Kw * (Θext - Θ L t))
    (hBot : Θ 0 t = 1) :
    ρ * ∫ z in (0 : ℝ)..L, deriv (fun τ ↦ Θ z τ) t =
      ρ * (D (Θ L t) * Kw * (Θext - Θ L t) - D 1 * deriv (fun ζ ↦ Θ ζ t) 0) := by
  rw [uptake_rate_eq_boundary_flux_diff hL hcont hpde hint, hRobin, hBot]
  ring

/-- Boundary flux balance specialized directly to any classical solution `Θ` of
`IsImbibitionIBVPSol` at an interior time `t ∈ Set.Ioo 0 T` when `z ↦ Θ(z, t)` is differentiable
at the upper boundary `z = L`. -/
theorem IsImbibitionIBVPSol.uptake_rate_eq_flux
    {D : ℝ → ℝ} {ρ L T Θ₀ Kw Θext t : ℝ} {Θ : ℝ → ℝ → ℝ}
    (hibvp : IsImbibitionIBVPSol D L T Θ₀ Kw Θext Θ)
    (hL : 0 < L) (ht : t ∈ Set.Ioo 0 T)
    (hcont : ContinuousOn (fun z ↦ D (Θ z t) * deriv (fun ζ ↦ Θ ζ t) z) (Set.Icc 0 L))
    (hint : IntervalIntegrable (fun z ↦ deriv (fun τ ↦ Θ z τ) t) MeasureTheory.volume 0 L)
    (hdiffL : DifferentiableAt ℝ (fun ζ ↦ Θ ζ t) L) :
    ρ * ∫ z in (0 : ℝ)..L, deriv (fun τ ↦ Θ z τ) t =
      ρ * (D (Θ L t) * Kw * (Θext - Θ L t) - D 1 * deriv (fun ζ ↦ Θ ζ t) 0) := by
  have ht_Icc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 L) L :=
    uniqueDiffOn_Icc hL L (Set.right_mem_Icc.mpr hL.le)
  have hRobin : deriv (fun ζ ↦ Θ ζ t) L = Kw * (Θext - Θ L t) :=
    (hdiffL.hasDerivAt.hasDerivWithinAt.derivWithin huniq).symm.trans
      ((hibvp.2.2.2 t ht_Icc).derivWithin huniq)
  exact uptake_rate_eq_robin_dirichlet_flux hL hcont
    (fun z hz ↦ (hibvp.1 z hz t ht).2.2) hint hRobin (hibvp.2.2.1 t ht_Icc)

/-! ### 4. Concrete parabolic and Robin–Dirichlet non-vacuity witnesses -/

private lemma hasDerivAt_exp_neg_mul_sin (D₀ z t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (-D₀ * τ) * Real.sin z)
      (Real.exp (-D₀ * t) * (-D₀) * Real.sin z) t := by
  have hlin : HasDerivAt (fun τ ↦ -D₀ * τ) (-D₀) t := by
    have h := (hasDerivAt_id t).const_mul (-D₀)
    rw [mul_one] at h
    exact h
  exact ((Real.hasDerivAt_exp (-D₀ * t)).comp t hlin).mul_const (Real.sin z)

/-- The genuine time-dependent parabolic heat mode `Θ(z, t) = exp(-D₀ t) sin(z)` satisfies the 1D
Richards saturation equation `IsRichardsSaturationSol (fun _ ↦ D₀)` on `(0, L) × (0, T)`. -/
theorem isRichardsSaturationSol_exp_mul_sin (D₀ L T : ℝ) :
    IsRichardsSaturationSol (fun _ ↦ D₀) (fun z t ↦ Real.exp (-D₀ * t) * Real.sin z) L T := by
  intro z _ t _
  have hdt := hasDerivAt_exp_neg_mul_sin D₀ z t
  have hdz_all : ∀ ζ, HasDerivAt (fun ξ ↦ Real.exp (-D₀ * t) * Real.sin ξ)
      (Real.exp (-D₀ * t) * Real.cos ζ) ζ :=
    fun ζ ↦ (Real.hasDerivAt_sin ζ).const_mul (Real.exp (-D₀ * t))
  have hflux_eq : (fun ζ ↦ D₀ * deriv (fun ξ ↦ Real.exp (-D₀ * t) * Real.sin ξ) ζ) =
      fun ζ ↦ D₀ * Real.exp (-D₀ * t) * Real.cos ζ := by
    ext ζ
    rw [(hdz_all ζ).deriv, mul_assoc]
  have hflux_deriv : HasDerivAt (fun ζ ↦ D₀ * Real.exp (-D₀ * t) * Real.cos ζ)
      (D₀ * Real.exp (-D₀ * t) * (-Real.sin z)) z :=
    (Real.hasDerivAt_cos z).const_mul (D₀ * Real.exp (-D₀ * t))
  refine ⟨hdt.differentiableAt, (hdz_all z).differentiableAt, ?_⟩
  rw [hflux_eq, hdt.deriv]
  convert hflux_deriv using 1
  ring

/-- Non-vacuity witness for `IsRichardsSaturationSol`: for any `0 < L`, `0 < T`, and `D₀ ≠ 0`, the
heat mode `Θ(z, t) = exp(-D₀ t) sin(z)` solves `IsRichardsSaturationSol (fun _ ↦ D₀) Θ L T` and has
strictly nonzero time derivative at an interior point `(z, t) ∈ (0, L) × (0, T)`. -/
theorem exists_nontrivial_isRichardsSaturationSol {D₀ L T : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hD₀ : D₀ ≠ 0) :
    ∃ (Θ : ℝ → ℝ → ℝ) (z t : ℝ),
      z ∈ Set.Ioo 0 L ∧ t ∈ Set.Ioo 0 T ∧
      IsRichardsSaturationSol (fun _ ↦ D₀) Θ L T ∧
      deriv (fun τ ↦ Θ z τ) t ≠ 0 := by
  refine ⟨fun z t ↦ Real.exp (-D₀ * t) * Real.sin z, min (L / 2) 1, T / 2, ?_, ?_,
    isRichardsSaturationSol_exp_mul_sin D₀ L T, ?_⟩
  · refine ⟨lt_min (half_pos hL) zero_lt_one, ?_⟩
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hL)
  · exact ⟨half_pos hT, half_lt_self hT⟩
  · set z₀ := min (L / 2) 1
    set t₀ := T / 2
    rw [(hasDerivAt_exp_neg_mul_sin D₀ z₀ t₀).deriv]
    have hz_pos : 0 < z₀ := lt_min (half_pos hL) zero_lt_one
    have hz_lt_pi : z₀ < Real.pi :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi])
    have hsin : Real.sin z₀ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hz_pos hz_lt_pi).ne'
    exact mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' (neg_ne_zero.mpr hD₀)) hsin

/-- Exact affine Robin–Dirichlet steady saturation profile
`Θ(z, t) = 1 + (K_w (Θ_ext - 1) / (1 + K_w L)) z`. -/
noncomputable def robinDirichletSteady (L Kw Θext : ℝ) : ℝ → ℝ → ℝ :=
  fun z _ ↦ 1 + Kw * (Θext - 1) / (1 + Kw * L) * z

theorem robinDirichletSteady_def (L Kw Θext z t : ℝ) :
    robinDirichletSteady L Kw Θext z t = 1 + Kw * (Θext - 1) / (1 + Kw * L) * z :=
  rfl

@[simp, grind =]
theorem robinDirichletSteady_zero_left (L Kw Θext t : ℝ) :
    robinDirichletSteady L Kw Θext 0 t = 1 := by
  simp [robinDirichletSteady]

/-- The affine Robin–Dirichlet steady profile satisfies the 1D Richards saturation equation
`IsRichardsSaturationSol (fun _ ↦ D₀)` on `(0, L) × (0, T)`. -/
theorem isRichardsSaturationSol_robinDirichletSteady (D₀ L T Kw Θext : ℝ) :
    IsRichardsSaturationSol (fun _ ↦ D₀) (robinDirichletSteady L Kw Θext) L T := by
  set m := Kw * (Θext - 1) / (1 + Kw * L)
  intro z _ t _
  have hdt : HasDerivAt (fun τ ↦ robinDirichletSteady L Kw Θext z τ) 0 t :=
    hasDerivAt_const t (1 + m * z)
  have hdz_all : ∀ ζ, HasDerivAt (fun ξ ↦ robinDirichletSteady L Kw Θext ξ t) m ζ := by
    intro ζ
    have hm_id : HasDerivAt (fun ξ ↦ m * ξ) (m * 1) ζ := (hasDerivAt_id ζ).const_mul m
    rw [mul_one] at hm_id
    exact hm_id.const_add 1
  have hflux : (fun ζ ↦ D₀ * deriv (fun ξ ↦ robinDirichletSteady L Kw Θext ξ t) ζ) =
      fun _ ↦ D₀ * m := by
    ext ζ
    rw [(hdz_all ζ).deriv]
  refine ⟨hdt.differentiableAt, (hdz_all z).differentiableAt, ?_⟩
  rw [hflux, hdt.deriv]
  exact hasDerivAt_const z (D₀ * m)

/-- For `0 < L` and `0 ≤ Kw`, the affine steady profile `robinDirichletSteady L Kw Θext` satisfies
the top Robin boundary condition `∂_z Θ(L, t) = K_w (Θ_ext - Θ(L, t))` on `Set.Icc 0 L`. -/
theorem hasDerivWithinAt_robinDirichletSteady_top {L Kw : ℝ}
    (hL : 0 < L) (hKw : 0 ≤ Kw) (Θext t : ℝ) :
    HasDerivWithinAt (fun z ↦ robinDirichletSteady L Kw Θext z t)
      (Kw * (Θext - robinDirichletSteady L Kw Θext L t)) (Set.Icc 0 L) L := by
  set m := Kw * (Θext - 1) / (1 + Kw * L)
  have hden_pos : 0 < 1 + Kw * L := by
    have hmul : 0 ≤ Kw * L := mul_nonneg hKw hL.le
    linarith
  have hden : 1 + Kw * L ≠ 0 := hden_pos.ne'
  have hd : HasDerivAt (fun z ↦ robinDirichletSteady L Kw Θext z t) m L := by
    have hm_id : HasDerivAt (fun z ↦ m * z) (m * 1) L := (hasDerivAt_id L).const_mul m
    rw [mul_one] at hm_id
    exact hm_id.const_add 1
  have hm : m = Kw * (Θext - robinDirichletSteady L Kw Θext L t) := by
    simp only [robinDirichletSteady, m]
    field_simp [hden]
    ring
  rw [← hm]
  exact hd.hasDerivWithinAt

/-- Combined Robin–Dirichlet steady-state theorem: for `0 < L`, `0 < T`, and `0 ≤ Kw`,
`robinDirichletSteady L Kw Θext` solves `IsRichardsSaturationSol (fun _ ↦ D₀)` on `(0, L) × (0, T)`,
satisfies the bottom Dirichlet condition `Θ(0, t) = 1`, and satisfies the top Robin condition on
`Set.Icc 0 L` with uniquely determined boundary derivative on `[0, L]` at every `t ∈ [0, T]`. -/
theorem robinDirichletSteady_solves_pde_and_bc {L T Kw : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hKw : 0 ≤ Kw) (D₀ Θext : ℝ) :
    IsRichardsSaturationSol (fun _ ↦ D₀) (robinDirichletSteady L Kw Θext) L T ∧
    (Set.Ioo 0 L ×ˢ Set.Ioo 0 T).Nonempty ∧
    (∀ t ∈ Set.Icc 0 T, robinDirichletSteady L Kw Θext 0 t = 1) ∧
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun z ↦ robinDirichletSteady L Kw Θext z t)
        (Kw * (Θext - robinDirichletSteady L Kw Θext L t)) (Set.Icc 0 L) L :=
  ⟨isRichardsSaturationSol_robinDirichletSteady D₀ L T Kw Θext,
    ⟨(L / 2, T / 2), ⟨half_pos hL, half_lt_self hL⟩, ⟨half_pos hT, half_lt_self hT⟩⟩,
    fun t _ ↦ robinDirichletSteady_zero_left L Kw Θext t,
    fun t _ ↦ hasDerivWithinAt_robinDirichletSteady_top hL hKw Θext t⟩

/-- Full `IsImbibitionIBVPSol` equilibrium witness: at saturated ambient equilibrium `Θ_ext = 1`
and `Θ₀ = 1`, the constant saturation `Θ(z, t) = 1` solves `IsImbibitionIBVPSol D L T 1 Kw 1` for
any diffusivity `D : ℝ → ℝ`. -/
theorem isImbibitionIBVPSol_const_one (D : ℝ → ℝ) (L T Kw : ℝ) :
    IsImbibitionIBVPSol D L T 1 Kw 1 (fun _ _ ↦ 1) := by
  refine ⟨?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun t _ ↦ ?_⟩
  · intro z _ t _
    refine ⟨differentiableAt_const 1, differentiableAt_const 1, ?_⟩
    have hflux : (fun ζ ↦ D 1 * deriv (fun _ : ℝ ↦ (1 : ℝ)) ζ) = fun _ ↦ 0 := by
      ext ζ
      simp
    rw [hflux, deriv_const t (1 : ℝ)]
    exact hasDerivAt_const z 0
  · simpa using (hasDerivAt_const L (1 : ℝ)).hasDerivWithinAt

end

end PorousMedium

end arxiv_2602_23932

end Papers
