module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Constantin, Nicolas Gindrier, Otmar
   Scherzer, "Pressure beneath a periodic travelling water-wave in constant-vorticity flow over
   a flat bed", arXiv:2602.21077 (v3), https://arxiv.org/abs/2602.21077. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21077.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2602_21077.HyperbolicHelpers

/-!
# Dynamic Pressure Extrema in Irrotational and No-Flow-Reversal Regimes

Identities, boundary and critical-level evaluations, exact partial derivatives, surface-versus-bed
corner ratios, vertical monotonicity without flow reversal, and unique global extrema on the
half-wavelength periodicity box `[-1/4, 1/4] × [-1, 0]` for the linearized principal dynamic
pressure `principalDynPressure` in Section 2.1.3, Appendix 2, and Sections 3.1–3.3 of
`arXiv:2602.21077v3` (`cgs-revised.tex`).

## Main declarations

- `principalDynPressure_neg_left`, `principalDynPressure_top`, `principalDynPressure_bed`,
  `principalDynPressure_crest_top`, `principalDynPressure_trough_top`,
  `principalDynPressure_crest_bed`, `principalDynPressure_trough_bed`,
  `principalDynPressure_crest_critical`, `principalDynPressure_trough_critical`,
  `curriedPartialX_principalDynPressure`, `curriedPartialY_principalDynPressure`: symmetry,
  boundary/corner/critical-line evaluations, and partial derivatives of `principalDynPressure`.
- `bedToSurfaceRatio`, `bedToSurfaceRatio_irrotational`, `bedToSurfaceRatio_pos_plus`,
  `neg_one_lt_bedToSurfaceRatio_neg_plus_iff`, `bedToSurfaceRatio_neg_plus_lt_neg_one_iff`,
  `neg_one_lt_bedToSurfaceRatio_pos_minus_iff`, `bedToSurfaceRatio_pos_minus_lt_neg_one_iff`,
  `principalDynPressure_crest_vertical_strictMonotone`,
  `principalDynPressure_trough_vertical_strictMonotone`: surface-to-bed corner comparison and
  vertical monotonicity in the absence of flow reversal (Section 2.1.3 & Appendix 2).
- `irrotational_gamma_neg`, `irrotational_partialX_signs`, `irrotational_partialY_signs`,
  `irrotational_global_max_unique`, `irrotational_global_min_unique`: Section 3.1 analysis for
  irrotational waves (`ω = 0`).
- `posVorticity_noReversal_gamma_neg`, `posVorticity_noReversal_partialX_signs`,
  `posVorticity_noReversal_partialY_signs`, `posVorticity_noReversal_global_max_unique`,
  `posVorticity_noReversal_global_min_unique`: Section 3.2 analysis for positive vorticity
  without flow reversal (`ω > 0`, `ĉ = ĉ_+`).
- `negVorticity_horzFactor_pos`, `negVorticity_gamma_neg`, `negVorticity_partialY_signs`,
  `negVorticity_partialX_signs_of_pos`, `negVorticity_partialX_signs_of_zero`,
  `negVorticity_global_max_unique`, `negVorticity_global_min_unique`: Section 3.3 analysis for
  negative vorticity (`ω < 0`, `ĉ = ĉ_+ ≥ 0`).

## Source correspondence

- `\label{edpl}`, `\label{edpl-sur}`, `\label{edpl-bed}`, `\label{lptop}`, `\label{lpbed}`:
  `principalDynPressure_neg_left`, `principalDynPressure_top`, `principalDynPressure_bed`,
  `principalDynPressure_crest_top`, `principalDynPressure_trough_top`,
  `principalDynPressure_crest_bed`, `principalDynPressure_trough_bed`,
  `principalDynPressure_crest_critical`, `principalDynPressure_trough_critical`.
- `\label{lpx}`, `\label{lpy}`: `curriedPartialX_principalDynPressure`,
  `curriedPartialY_principalDynPressure`.
- `\label{clp2}`, `\label{clp3}`, `\label{clp4}`, `\label{bol}`, `\label{sshear}`:
  `bedToSurfaceRatio`, `bedToSurfaceRatio_irrotational`, `bedToSurfaceRatio_pos_plus`,
  `neg_one_lt_bedToSurfaceRatio_neg_plus_iff`, `bedToSurfaceRatio_neg_plus_lt_neg_one_iff`,
  `neg_one_lt_bedToSurfaceRatio_pos_minus_iff`, `bedToSurfaceRatio_pos_minus_lt_neg_one_iff`,
  `principalDynPressure_crest_vertical_strictMonotone`,
  `principalDynPressure_trough_vertical_strictMonotone`.
- `\label{derpzx}`, `\label{derpzyr}`, `\label{derpzyl}`: `irrotational_partialX_signs`,
  `irrotational_partialY_signs`, `irrotational_global_max_unique`,
  `irrotational_global_min_unique`.
- `\label{sec:cas2dyn}`, `\label{posnfr}`: `posVorticity_noReversal_gamma_neg`,
  `posVorticity_noReversal_partialX_signs`, `posVorticity_noReversal_partialY_signs`,
  `posVorticity_noReversal_global_max_unique`, `posVorticity_noReversal_global_min_unique`.
- `\label{sec:cas3dyn}`, `\label{y+n}`, `\label{derpxn}`, `\label{derpyn}`, `\label{derpx}`,
  `\label{derpy}`: `negVorticity_horzFactor_pos`, `negVorticity_gamma_neg`,
  `negVorticity_partialY_signs`, `negVorticity_partialX_signs_of_pos`,
  `negVorticity_partialX_signs_of_zero`, `negVorticity_global_max_unique`,
  `negVorticity_global_min_unique`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2602_21077

/-! ### General identities, boundary evaluations, and partial derivatives -/

/-- Odd symmetry of `principalDynPressure` in the horizontal coordinate `x`. -/
theorem principalDynPressure_neg_left (δ ω cHat γ₁ x y : ℝ) :
    principalDynPressure δ ω cHat γ₁ (-x) y = -principalDynPressure δ ω cHat γ₁ x y := by
  simp only [principalDynPressure_apply]
  rw [show 2 * Real.pi * -x = -(2 * Real.pi * x) by ring, Real.sin_neg]; ring

/-- Evaluation of `principalDynPressure` along the free surface `y = 0` (`\eqref{edpl-sur}`). -/
theorem principalDynPressure_top (δ ω cHat γ₁ x : ℝ) :
    principalDynPressure δ ω cHat γ₁ x 0 = principalSurfaceWave δ ω cHat γ₁ x := by
  simp only [principalDynPressure_apply, principalSurfaceWave_apply, principalAmplitude_def,
    zero_add, add_zero]; ring

/-- Evaluation of `principalDynPressure` along the flat bed `y = -1` (`\eqref{edpl-bed}`). -/
theorem principalDynPressure_bed {δ : ℝ} (hδ : 0 < δ) (ω cHat γ₁ x : ℝ) :
    principalDynPressure δ ω cHat γ₁ x (-1) = -δ * γ₁ * cHat * Real.sin (2 * Real.pi * x) := by
  have _ := hδ; simp only [principalDynPressure_apply]; norm_num

private lemma sin_two_pi_quarter : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
  rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]

private lemma sin_two_pi_neg_quarter : Real.sin (2 * Real.pi * (-1 / 4 : ℝ)) = -1 := by
  rw [show 2 * Real.pi * (-1 / 4 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]

private lemma cos_two_pi_quarter : Real.cos (2 * Real.pi * (1 / 4 : ℝ)) = 0 := by
  rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]

private lemma cos_two_pi_neg_quarter : Real.cos (2 * Real.pi * (-1 / 4 : ℝ)) = 0 := by
  rw [show 2 * Real.pi * (-1 / 4 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]

private lemma two_pi_delta_pos {δ : ℝ} (hδ : 0 < δ) : 0 < 2 * Real.pi * δ :=
  mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ

private lemma neg_two_pi_mul_pos {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    0 < -2 * Real.pi * a * b := by
  rw [show -2 * Real.pi * a * b = 2 * Real.pi * a * (-b) by ring]
  exact mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha) (neg_pos.mpr hb)

private lemma neg_two_pi_mul_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -2 * Real.pi * a * b < 0 := by
  rw [show -2 * Real.pi * a * b = -(2 * Real.pi * a * b) by ring]
  exact neg_lt_zero.mpr (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha) hb)

private lemma neg_mul_nonneg_of_pos_of_neg_of_nonneg {a b c : ℝ} (ha : 0 < a) (hb : b < 0)
    (hc : 0 ≤ c) : 0 ≤ -a * b * c := by
  rw [show -a * b * c = a * (-b) * c by ring]
  exact mul_nonneg (mul_nonneg (le_of_lt ha) (le_of_lt (neg_pos.mpr hb))) hc

/-- Dynamic pressure at the surface wave crest `(1/4, 0)` (`\eqref{lptop}`). -/
theorem principalDynPressure_crest_top {δ : ℝ} (hδ : 0 < δ) (ω cHat γ₁ : ℝ) :
    principalDynPressure δ ω cHat γ₁ (1 / 4) 0 = principalAmplitude δ ω cHat γ₁ := by
  have _ := hδ
  rw [principalDynPressure_top, principalSurfaceWave_apply, sin_two_pi_quarter, mul_one]

/-- Dynamic pressure at the surface wave trough `(-1/4, 0)` (`\eqref{lptop}`). -/
theorem principalDynPressure_trough_top {δ : ℝ} (hδ : 0 < δ) (ω cHat γ₁ : ℝ) :
    principalDynPressure δ ω cHat γ₁ (-1 / 4) 0 = -principalAmplitude δ ω cHat γ₁ := by
  have _ := hδ
  rw [principalDynPressure_top, principalSurfaceWave_apply, sin_two_pi_neg_quarter, mul_neg_one]

/-- Dynamic pressure at the bed point `(1/4, -1)` beneath the wave crest (`\eqref{lpbed}`). -/
theorem principalDynPressure_crest_bed {δ : ℝ} (hδ : 0 < δ) (ω cHat γ₁ : ℝ) :
    principalDynPressure δ ω cHat γ₁ (1 / 4) (-1) = -δ * γ₁ * cHat := by
  rw [principalDynPressure_bed hδ, sin_two_pi_quarter, mul_one]

/-- Dynamic pressure at the bed point `(-1/4, -1)` beneath the wave trough (`\eqref{lpbed}`). -/
theorem principalDynPressure_trough_bed {δ : ℝ} (hδ : 0 < δ) (ω cHat γ₁ : ℝ) :
    principalDynPressure δ ω cHat γ₁ (-1 / 4) (-1) = δ * γ₁ * cHat := by
  rw [principalDynPressure_bed hδ, sin_two_pi_neg_quarter]; ring

/-- Dynamic pressure at `(1/4, y₀)` on the critical level `y₀ = (ĉ - ω) / ω`. -/
theorem principalDynPressure_crest_critical {δ ω : ℝ} (hδ : 0 < δ) (hω : ω ≠ 0) (cHat γ₁ : ℝ) :
    principalDynPressure δ ω cHat γ₁ (1 / 4) (criticalLevel ω cHat) =
      -δ * γ₁ * (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * cHat / ω) := by
  have _ := hδ; simp only [principalDynPressure_apply, criticalLevel_def]
  have hshear : cHat - ω * (1 + (cHat - ω) / ω) = 0 := by field_simp [hω]; ring
  have harg : 2 * Real.pi * δ * ((cHat - ω) / ω + 1) = 2 * Real.pi * δ * cHat / ω := by
    field_simp [hω]; ring
  rw [hshear, harg, sin_two_pi_quarter]; ring

/-- Dynamic pressure at `(-1/4, y₀)` on the critical level `y₀ = (ĉ - ω) / ω`. -/
theorem principalDynPressure_trough_critical {δ ω : ℝ} (hδ : 0 < δ) (hω : ω ≠ 0) (cHat γ₁ : ℝ) :
    principalDynPressure δ ω cHat γ₁ (-1 / 4) (criticalLevel ω cHat) =
      -principalDynPressure δ ω cHat γ₁ (1 / 4) (criticalLevel ω cHat) := by
  have _ := hδ; have _ := hω
  rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, principalDynPressure_neg_left]

/-- Exact horizontal partial derivative `∂_x p̂(x, y)` (`\eqref{lpx}`). -/
theorem curriedPartialX_principalDynPressure (δ ω cHat γ₁ x y : ℝ) :
    curriedPartialX (principalDynPressure δ ω cHat γ₁) x y =
      -2 * Real.pi * δ * γ₁ *
        ((cHat - ω * (1 + y)) * Real.cosh (2 * Real.pi * δ * (y + 1)) +
          (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y + 1))) *
        Real.cos (2 * Real.pi * x) := by
  rw [curriedPartialX_apply]
  set C : ℝ := -δ * γ₁ * ((cHat - ω * (1 + y)) * Real.cosh (2 * Real.pi * δ * (y + 1)) +
    (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y + 1)))
  have hfun : (fun x' ↦ principalDynPressure δ ω cHat γ₁ x' y) =
      fun x' ↦ C * Real.sin (2 * Real.pi * x') := by
    ext x'; simp only [principalDynPressure_apply, C]
  rw [hfun]
  have harg : HasDerivAt (fun x' : ℝ ↦ 2 * Real.pi * x') (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hd : HasDerivAt (fun x' : ℝ ↦ C * Real.sin (2 * Real.pi * x'))
      (C * (Real.cos (2 * Real.pi * x) * (2 * Real.pi))) x :=
    (HasDerivAt.comp x (Real.hasDerivAt_sin (2 * Real.pi * x)) harg).const_mul C
  rw [hd.deriv]; simp only [C]; ring

/-- Exact vertical partial derivative `∂_y p̂(x, y)` (`\eqref{lpy}`). -/
theorem curriedPartialY_principalDynPressure (δ ω cHat γ₁ x y : ℝ) :
    curriedPartialY (principalDynPressure δ ω cHat γ₁) x y =
      -2 * Real.pi * δ ^ 2 * γ₁ * (cHat - ω * (1 + y)) *
        Real.sinh (2 * Real.pi * δ * (y + 1)) * Real.sin (2 * Real.pi * x) := by
  rw [curriedPartialY_apply]
  by_cases hδ : δ = 0
  · subst hδ
    have hfun : (fun y' ↦ principalDynPressure 0 ω cHat γ₁ x y') = fun _ ↦ 0 := by
      ext y'; simp only [principalDynPressure_apply]; ring
    rw [hfun, deriv_const]; ring
  · set s : ℝ := 2 * Real.pi * δ
    have hs_ne : s ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hδ
    set g : ℝ → ℝ := fun y' ↦
      (cHat - ω * (1 + y')) * Real.cosh (s * (y' + 1)) + (ω / s) * Real.sinh (s * (y' + 1))
    have hfun : (fun y' ↦ principalDynPressure δ ω cHat γ₁ x y') =
        fun y' ↦ -δ * γ₁ * Real.sin (2 * Real.pi * x) * g y' := by
      ext y'; simp only [principalDynPressure_apply, g, s]; ring
    rw [hfun]
    have hlin : HasDerivAt (fun y' : ℝ ↦ cHat - ω * (1 + y')) (-ω) y := by
      have h1 : HasDerivAt (fun y' : ℝ ↦ ω * (1 + y')) ω y := by
        simpa using ((hasDerivAt_id y).const_add (1 : ℝ)).const_mul ω
      simpa using (hasDerivAt_const y cHat).fun_sub h1
    have harg : HasDerivAt (fun y' : ℝ ↦ s * (y' + 1)) s y := by
      simpa using ((hasDerivAt_id y).add_const (1 : ℝ)).const_mul s
    have hcosh0 : HasDerivAt Real.cosh (Real.sinh (s * (y + 1))) (s * (y + 1)) :=
      Real.hasDerivAt_cosh _
    have hsinh0 : HasDerivAt Real.sinh (Real.cosh (s * (y + 1))) (s * (y + 1)) :=
      Real.hasDerivAt_sinh _
    have hg : HasDerivAt g
        ((-ω) * Real.cosh (s * (y + 1)) +
          (cHat - ω * (1 + y)) * (Real.sinh (s * (y + 1)) * s) +
          (ω / s) * (Real.cosh (s * (y + 1)) * s)) y :=
      (hlin.fun_mul (hcosh0.comp y harg)).fun_add ((hsinh0.comp y harg).const_mul (ω / s))
    have hd : HasDerivAt (fun y' ↦ -δ * γ₁ * Real.sin (2 * Real.pi * x) * g y')
        (-δ * γ₁ * Real.sin (2 * Real.pi * x) *
          ((-ω) * Real.cosh (s * (y + 1)) +
            (cHat - ω * (1 + y)) * (Real.sinh (s * (y + 1)) * s) +
            (ω / s) * (Real.cosh (s * (y + 1)) * s))) y :=
      hg.const_mul (-δ * γ₁ * Real.sin (2 * Real.pi * x))
    rw [hd.deriv]
    have hcancel : (ω / s) * (Real.cosh (s * (y + 1)) * s) = ω * Real.cosh (s * (y + 1)) := by
      field_simp [hs_ne]
    rw [hcancel]; simp only [s]; ring

/-! ### Section 2.1.3 & Appendix 2: Surface vs. bed corner ratio and vertical monotonicity
without flow reversal -/

/-- Ratio `ĉ / ((ĉ - ω) cosh(2π δ) + (ω / (2π δ)) sinh(2π δ))` comparing bed and surface
dynamic pressure extrema at `x = ±1/4`. -/
def bedToSurfaceRatio (δ ω cHat : ℝ) : ℝ :=
  cHat / ((cHat - ω) * Real.cosh (2 * Real.pi * δ) +
    (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ))

lemma bedToSurfaceRatio_def (δ ω cHat : ℝ) :
    bedToSurfaceRatio δ ω cHat =
      cHat / ((cHat - ω) * Real.cosh (2 * Real.pi * δ) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ)) :=
  rfl

/-- Relation `\eqref{lpbed}` expressing `p̂(1/4, -1)` as `A * bedToSurfaceRatio`. -/
theorem principalDynPressure_crest_bed_eq_amplitude_mul_ratio {δ : ℝ} (hδ : 0 < δ)
    (ω cHat γ₁ : ℝ)
    (hden : (cHat - ω) * Real.cosh (2 * Real.pi * δ) +
      (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ) ≠ 0) :
    principalDynPressure δ ω cHat γ₁ (1 / 4) (-1) =
      principalAmplitude δ ω cHat γ₁ * bedToSurfaceRatio δ ω cHat := by
  rw [principalDynPressure_crest_bed hδ, principalAmplitude_def, bedToSurfaceRatio_def]
  set D := (cHat - ω) * Real.cosh (2 * Real.pi * δ) +
    (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ)
  field_simp [hden]

private lemma bedToSurfaceRatio_plus_formula {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) :
    let s := 2 * Real.pi * δ
    let t := Real.tanh s / s
    let C := Real.cosh s
    let R := Real.sqrt ((ω * t) ^ 2 / 4 + t)
    bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) =
      (ω * (1 - t / 2) + R) / ((ω * t / 2 + R) * C) := by
  intro s t C R
  have hs := two_pi_delta_pos hδ
  have hC : C ≠ 0 := (cosh_pos s).ne'
  rw [bedToSurfaceRatio_def, nondimSpeedPlus_def, dispersionBranchPlus_def]
  have hsinh : (ω / s) * Real.sinh s = ω * t * C := by
    have htan : Real.tanh s = Real.sinh s / C := Real.tanh_eq_sinh_div_cosh s
    simp only [t, htan]; field_simp [hs.ne', hC]
  rw [hsinh]; congr 1 <;> ring

private lemma half_mul_add_sqrt_pos {s : ℝ} (hs : 0 < s) (ω : ℝ) :
    0 < ω * s / 2 + Real.sqrt ((ω * s) ^ 2 / 4 + s) := by
  have h := dispersionBranchPlus_pos hs (-ω)
  rw [dispersionBranchPlus_def] at h
  have hsq : (-ω * s) ^ 2 / 4 + s = (ω * s) ^ 2 / 4 + s := by ring
  have hneg : -(-ω * s) / 2 = ω * s / 2 := by ring
  rw [hsq, hneg] at h; exact h

/-- In the irrotational case `ω = 0` with `ĉ = ĉ_+`,
`bedToSurfaceRatio = (cosh(2π δ))⁻¹ ∈ (0, 1)`. -/
theorem bedToSurfaceRatio_irrotational {δ : ℝ} (hδ : 0 < δ) :
    bedToSurfaceRatio δ 0 (nondimSpeedPlus δ 0) = (Real.cosh (2 * Real.pi * δ))⁻¹ ∧
      bedToSurfaceRatio δ 0 (nondimSpeedPlus δ 0) ∈ Set.Ioo 0 1 := by
  have hs := two_pi_delta_pos hδ
  have hC1 : 1 < Real.cosh (2 * Real.pi * δ) := one_lt_cosh_of_ne_zero hs.ne'
  have hC0 : 0 < Real.cosh (2 * Real.pi * δ) := cosh_pos _
  have hR : 0 < Real.sqrt (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) :=
    Real.sqrt_pos.mpr (tanh_div_self_mem_Ioo hs).1
  have heq : bedToSurfaceRatio δ 0 (nondimSpeedPlus δ 0) =
      (Real.cosh (2 * Real.pi * δ))⁻¹ := by
    rw [bedToSurfaceRatio_plus_formula hδ 0]
    simp only [zero_mul, zero_div, zero_add, sq, mul_zero]; field_simp [hR.ne', hC0.ne']
  exact ⟨heq, by rw [heq]; exact ⟨inv_pos.mpr hC0, inv_lt_one_of_one_lt₀ hC1⟩⟩

/-- For `ω > 0` and `ĉ = ĉ_+`, `0 < bedToSurfaceRatio < 1` (`\eqref{posnfr}`). -/
theorem bedToSurfaceRatio_pos_plus {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω) :
    0 < bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) ∧
      bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) < 1 := by
  have hs := two_pi_delta_pos hδ
  set s := 2 * Real.pi * δ; set t := Real.tanh s / s; set C := Real.cosh s
  set R := Real.sqrt ((ω * t) ^ 2 / 4 + t)
  have ht0 := (tanh_div_self_mem_Ioo hs).1; have ht1 := (tanh_div_self_mem_Ioo hs).2
  have hC1 : 1 < C := one_lt_cosh_of_ne_zero hs.ne'; have hC0 : 0 < C := cosh_pos s
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (ω * t)])
  have hden_pos : 0 < (ω * t / 2 + R) * C := mul_pos (half_mul_add_sqrt_pos ht0 ω) hC0
  rw [bedToSurfaceRatio_plus_formula hδ ω]
  refine ⟨div_pos (by nlinarith) hden_pos, ?_⟩
  rw [div_lt_one hden_pos]
  have hR_gt : ω * t / 2 < R := by
    rw [← Real.sqrt_sq (by nlinarith : 0 ≤ ω * t / 2)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hCt : 1 < C * t := by
    have htan : Real.tanh s = Real.sinh s / C := Real.tanh_eq_sinh_div_cosh s
    have hCt_eq : C * t = Real.sinh s / s := by simp only [t, htan]; field_simp [hs.ne', hC0.ne']
    rw [hCt_eq, one_lt_div hs]; exact self_lt_sinh_of_pos hs
  nlinarith [mul_pos hω (sub_pos.mpr hCt)]

/-- For `ω < 0` and `ĉ = ĉ_+`, `bedToSurfaceRatio < 1` always holds. -/
theorem bedToSurfaceRatio_neg_plus_lt_one {δ ω : ℝ} (hδ : 0 < δ) (hω : ω < 0) :
    bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) < 1 := by
  have hs := two_pi_delta_pos hδ
  set s := 2 * Real.pi * δ; set t := Real.tanh s / s; set C := Real.cosh s
  set R := Real.sqrt ((ω * t) ^ 2 / 4 + t)
  have ht0 := (tanh_div_self_mem_Ioo hs).1; have ht1 := (tanh_div_self_mem_Ioo hs).2
  have hC1 : 1 < C := one_lt_cosh_of_ne_zero hs.ne'; have hC0 : 0 < C := cosh_pos s
  have hden_pos : 0 < (ω * t / 2 + R) * C := mul_pos (half_mul_add_sqrt_pos ht0 ω) hC0
  rw [bedToSurfaceRatio_plus_formula hδ ω, div_lt_one hden_pos]
  have hR_gt : (-ω) * t / 2 < R := by
    rw [← Real.sqrt_sq (by nlinarith : 0 ≤ (-ω) * t / 2)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  calc
    ω * (1 - t / 2) + R < ω * (1 - t / 2) + R + (C - 1) * (R - (-ω) * t / 2) := by
      linarith [mul_pos (sub_pos.mpr hC1) (sub_pos.mpr hR_gt)]
    _ = (ω * t / 2 + R) * C - (-ω) * (1 - t) := by ring
    _ < (ω * t / 2 + R) * C := by linarith [mul_pos (neg_pos.mpr hω) (sub_pos.mpr ht1)]

private lemma bol_den_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < 1 + (Real.cosh (2 * Real.pi * δ) - 1) *
      (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) -
      Real.cosh (2 * Real.pi * δ) *
        (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) ^ 2 := by
  have hs := two_pi_delta_pos hδ
  have hC : Real.cosh (2 * Real.pi * δ) ≠ 0 := (cosh_pos _).ne'
  have heq : 1 + (Real.cosh (2 * Real.pi * δ) - 1) *
      (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) -
      Real.cosh (2 * Real.pi * δ) *
        (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) ^ 2 =
      ((2 * Real.pi * δ * Real.cosh (2 * Real.pi * δ) - Real.sinh (2 * Real.pi * δ)) *
        (2 * Real.pi * δ + Real.sinh (2 * Real.pi * δ))) /
        ((2 * Real.pi * δ) ^ 2 * Real.cosh (2 * Real.pi * δ)) := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hs.ne', hC]; ring
  rw [heq]
  exact div_pos (mul_pos (mul_cosh_sub_sinh_pos_of_pos hs) (add_pos hs (sinh_pos_of_pos hs)))
    (mul_pos (sq_pos_of_pos hs) (cosh_pos _))

private lemma bedToSurfaceRatio_neg_plus_bol_sign {δ ω : ℝ} (hδ : 0 < δ) (hω : ω < 0) :
    ∃ D_pos > 0,
      D_pos * (bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) + 1) =
        bedSurfaceVorticitySq δ - ω ^ 2 := by
  have hs := two_pi_delta_pos hδ
  set s := 2 * Real.pi * δ; set t := Real.tanh s / s; set C := Real.cosh s
  set R := Real.sqrt ((ω * t) ^ 2 / 4 + t)
  have ht0 := (tanh_div_self_mem_Ioo hs).1
  have hC1 : 1 < C := one_lt_cosh_of_ne_zero hs.ne'; have hC0 : 0 < C := cosh_pos s
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (ω * t)])
  have hden_pos : 0 < (ω * t / 2 + R) * C := mul_pos (half_mul_add_sqrt_pos ht0 ω) hC0
  have hA_pos : 0 < (C + 1) * R := mul_pos (by linarith) hR_pos
  have hB_pos : 0 < (-ω) * (1 + (C - 1) * (t / 2)) := mul_pos (neg_pos.mpr hω) (by nlinarith)
  have hden_bol : 0 < 1 + (C - 1) * t - C * t ^ 2 := bol_den_pos hδ
  have hR_sq : R ^ 2 = (ω * t) ^ 2 / 4 + t :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (ω * t), ht0])
  have hsum : bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) + 1 =
      ((C + 1) * R - (-ω) * (1 + (C - 1) * (t / 2))) / ((ω * t / 2 + R) * C) := by
    rw [bedToSurfaceRatio_plus_formula hδ ω, div_add_one hden_pos.ne']
    congr 1; ring
  have hdiff_sq : ((C + 1) * R) ^ 2 - ((-ω) * (1 + (C - 1) * (t / 2))) ^ 2 =
      (1 + (C - 1) * t - C * t ^ 2) * (bedSurfaceVorticitySq δ - ω ^ 2) := by
    have hbol : bedSurfaceVorticitySq δ = ((C + 1) ^ 2 * t) / (1 + (C - 1) * t - C * t ^ 2) := rfl
    rw [hbol, mul_sub, mul_div_cancel₀ _ hden_bol.ne']
    calc
      ((C + 1) * R) ^ 2 - ((-ω) * (1 + (C - 1) * (t / 2))) ^ 2
          = (C + 1) ^ 2 * R ^ 2 - ω ^ 2 * (1 + (C - 1) * (t / 2)) ^ 2 := by ring
      _ = (C + 1) ^ 2 * ((ω * t) ^ 2 / 4 + t) - ω ^ 2 * (1 + (C - 1) * (t / 2)) ^ 2 := by
          rw [hR_sq]
      _ = (C + 1) ^ 2 * t - (1 + (C - 1) * t - C * t ^ 2) * ω ^ 2 := by ring
  set M := ((ω * t / 2 + R) * C) * ((C + 1) * R + (-ω) * (1 + (C - 1) * (t / 2))) /
    (1 + (C - 1) * t - C * t ^ 2)
  refine ⟨M, div_pos (mul_pos hden_pos (add_pos hA_pos hB_pos)) hden_bol, ?_⟩
  rw [hsum]
  simp only [M]
  have hfac : (((C + 1) * R - (-ω) * (1 + (C - 1) * (t / 2))) *
      ((C + 1) * R + (-ω) * (1 + (C - 1) * (t / 2)))) =
      ((C + 1) * R) ^ 2 - ((-ω) * (1 + (C - 1) * (t / 2))) ^ 2 := by ring
  calc
    ((ω * t / 2 + R) * C) * ((C + 1) * R + (-ω) * (1 + (C - 1) * (t / 2))) /
        (1 + (C - 1) * t - C * t ^ 2) *
        (((C + 1) * R - (-ω) * (1 + (C - 1) * (t / 2))) / ((ω * t / 2 + R) * C))
      = (((C + 1) * R - (-ω) * (1 + (C - 1) * (t / 2))) *
          ((C + 1) * R + (-ω) * (1 + (C - 1) * (t / 2)))) /
          (1 + (C - 1) * t - C * t ^ 2) := by
          rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hden_bol.ne' hden_pos.ne') hden_bol.ne']
          ring
    _ = ((1 + (C - 1) * t - C * t ^ 2) * (bedSurfaceVorticitySq δ - ω ^ 2)) /
          (1 + (C - 1) * t - C * t ^ 2) := by rw [hfac, hdiff_sq]
    _ = bedSurfaceVorticitySq δ - ω ^ 2 := mul_div_cancel_left₀ _ hden_bol.ne'

/-- For `ω < 0` and `ĉ = ĉ_+`, `-1 < bedToSurfaceRatio < 1` iff `ω^2 < bedSurfaceVorticitySq δ`
(`\eqref{clp3}`, `\eqref{bol}`, `\eqref{sshear}`). -/
theorem neg_one_lt_bedToSurfaceRatio_neg_plus_iff {δ ω : ℝ} (hδ : 0 < δ) (hω : ω < 0) :
    (-1 < bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) ∧
      bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) < 1) ↔
      ω ^ 2 < bedSurfaceVorticitySq δ := by
  obtain ⟨D, hD, hrel⟩ := bedToSurfaceRatio_neg_plus_bol_sign hδ hω
  refine ⟨fun h ↦ ?_, fun hω2 ↦ ⟨?_, bedToSurfaceRatio_neg_plus_lt_one hδ hω⟩⟩
  · have hprod : 0 < D * (bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) + 1) :=
      mul_pos hD (by linarith [h.1])
    linarith
  · have hprod : 0 < D * (bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) + 1) := by linarith
    linarith [pos_of_mul_pos_right hprod (le_of_lt hD)]

/-- For `ω < 0` and `ĉ = ĉ_+`, `bedToSurfaceRatio < -1` iff `bedSurfaceVorticitySq δ < ω^2`. -/
theorem bedToSurfaceRatio_neg_plus_lt_neg_one_iff {δ ω : ℝ} (hδ : 0 < δ) (hω : ω < 0) :
    bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) < -1 ↔
      bedSurfaceVorticitySq δ < ω ^ 2 := by
  obtain ⟨D, hD, hrel⟩ := bedToSurfaceRatio_neg_plus_bol_sign hδ hω
  refine ⟨fun h ↦ ?_, fun hω2 ↦ ?_⟩
  · have hprod : D * (bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) + 1) < 0 :=
      mul_neg_of_pos_of_neg hD (by linarith)
    linarith
  · have hprod : D * (bedToSurfaceRatio δ ω (nondimSpeedPlus δ ω) + 1) < 0 := by linarith
    linarith [neg_of_mul_neg_right hprod (le_of_lt hD)]

/-- Sign-reversal symmetry `bedToSurfaceRatio δ (-ω) (-ĉ) = bedToSurfaceRatio δ ω ĉ`. -/
theorem bedToSurfaceRatio_neg_symm (δ ω cHat : ℝ) :
    bedToSurfaceRatio δ (-ω) (-cHat) = bedToSurfaceRatio δ ω cHat := by
  simp only [bedToSurfaceRatio_def]
  have hden : (-cHat - -ω) * Real.cosh (2 * Real.pi * δ) +
      (-ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ) =
      -((cHat - ω) * Real.cosh (2 * Real.pi * δ) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ)) := by ring
  rw [hden, neg_div_neg_eq]

private lemma nondimSpeedMinus_eq_neg_plus (δ ω : ℝ) :
    nondimSpeedMinus δ ω = -nondimSpeedPlus δ (-ω) := by
  simp only [nondimSpeedMinus_def, nondimSpeedPlus_def, dispersionBranchMinus_def,
    dispersionBranchPlus_def]
  set t := Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)
  have hsq : (-ω * t) ^ 2 / 4 + t = (ω * t) ^ 2 / 4 + t := by ring
  rw [hsq]; ring

/-- For `ω > 0` and `ĉ = ĉ_-`, `-1 < bedToSurfaceRatio < 1` iff `ω^2 < bedSurfaceVorticitySq δ`. -/
theorem neg_one_lt_bedToSurfaceRatio_pos_minus_iff {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω) :
    (-1 < bedToSurfaceRatio δ ω (nondimSpeedMinus δ ω) ∧
      bedToSurfaceRatio δ ω (nondimSpeedMinus δ ω) < 1) ↔
      ω ^ 2 < bedSurfaceVorticitySq δ := by
  have hsymm : bedToSurfaceRatio δ ω (nondimSpeedMinus δ ω) =
      bedToSurfaceRatio δ (-ω) (nondimSpeedPlus δ (-ω)) := by
    rw [nondimSpeedMinus_eq_neg_plus, ← bedToSurfaceRatio_neg_symm δ (-ω) (nondimSpeedPlus δ (-ω)),
      neg_neg]
  rw [hsymm, neg_one_lt_bedToSurfaceRatio_neg_plus_iff hδ (neg_lt_zero.mpr hω)]; ring_nf

/-- For `ω > 0` and `ĉ = ĉ_-`, `bedToSurfaceRatio < -1` iff `bedSurfaceVorticitySq δ < ω^2`. -/
theorem bedToSurfaceRatio_pos_minus_lt_neg_one_iff {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω) :
    bedToSurfaceRatio δ ω (nondimSpeedMinus δ ω) < -1 ↔
      bedSurfaceVorticitySq δ < ω ^ 2 := by
  have hsymm : bedToSurfaceRatio δ ω (nondimSpeedMinus δ ω) =
      bedToSurfaceRatio δ (-ω) (nondimSpeedPlus δ (-ω)) := by
    rw [nondimSpeedMinus_eq_neg_plus, ← bedToSurfaceRatio_neg_symm δ (-ω) (nondimSpeedPlus δ (-ω)),
      neg_neg]
  rw [hsymm, bedToSurfaceRatio_neg_plus_lt_neg_one_iff hδ (neg_lt_zero.mpr hω)]; ring_nf

private lemma shear_constant_sign_on_Ioo (ω cHat : ℝ)
    (hno : ∀ y ∈ Set.Ioo (-1 : ℝ) 0, cHat - ω * (1 + y) ≠ 0) :
    (∀ y ∈ Set.Ioo (-1 : ℝ) 0, 0 < cHat - ω * (1 + y)) ∨
      (∀ y ∈ Set.Ioo (-1 : ℝ) 0, cHat - ω * (1 + y) < 0) := by
  have hcont : Continuous (fun y : ℝ ↦ cHat - ω * (1 + y)) :=
    continuous_const.sub (continuous_const.mul (continuous_const.add continuous_id))
  have hmid : (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 0 := by constructor <;> norm_num
  rcases lt_or_gt_of_ne (hno (-1 / 2) hmid) with hneg | hpos
  · right; intro y hy; by_contra hge; push Not at hge
    have hgt : 0 < cHat - ω * (1 + y) := lt_of_le_of_ne hge (Ne.symm (hno y hy))
    rcases le_total (-1 / 2) y with hle | hle
    · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hle hcont.continuousOn
        ⟨le_of_lt hneg, le_of_lt hgt⟩
      exact hno z ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩ hfz
    · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hle hcont.continuousOn
        ⟨le_of_lt hneg, le_of_lt hgt⟩
      exact hno z ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩ hfz
  · left; intro y hy; by_contra hle; push Not at hle
    have hlt : cHat - ω * (1 + y) < 0 := lt_of_le_of_ne hle (hno y hy)
    rcases le_total (-1 / 2) y with hle' | hle'
    · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hle' hcont.continuousOn
        ⟨le_of_lt hlt, le_of_lt hpos⟩
      exact hno z ⟨lt_of_lt_of_le hmid.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩ hfz
    · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hle' hcont.continuousOn
        ⟨le_of_lt hlt, le_of_lt hpos⟩
      exact hno z ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hmid.2⟩ hfz

private lemma continuous_principalDynPressure_y (δ ω cHat γ₁ x : ℝ) :
    Continuous (fun y ↦ principalDynPressure δ ω cHat γ₁ x y) := by
  have h1 : Continuous (fun y : ℝ ↦ cHat - ω * (1 + y)) :=
    continuous_const.sub (continuous_const.mul (continuous_const.add continuous_id))
  have h2 : Continuous (fun y : ℝ ↦ Real.cosh (2 * Real.pi * δ * (y + 1))) :=
    Real.continuous_cosh.comp (continuous_const.mul (continuous_id.add continuous_const))
  have h3 : Continuous (fun y : ℝ ↦ Real.sinh (2 * Real.pi * δ * (y + 1))) :=
    Real.continuous_sinh.comp (continuous_const.mul (continuous_id.add continuous_const))
  have hsum : Continuous (fun y : ℝ ↦
      (cHat - ω * (1 + y)) * Real.cosh (2 * Real.pi * δ * (y + 1)) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y + 1))) :=
    (h1.fun_mul h2).fun_add (continuous_const.mul h3)
  have hmul : Continuous (fun y : ℝ ↦
      -δ * γ₁ *
        ((cHat - ω * (1 + y)) * Real.cosh (2 * Real.pi * δ * (y + 1)) +
          (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y + 1))) *
        Real.sin (2 * Real.pi * x)) :=
    (continuous_const.fun_mul hsum).fun_mul
      (continuous_const : Continuous (fun _ : ℝ ↦ Real.sin (2 * Real.pi * x)))
  simpa [principalDynPressure_apply] using hmul

/-- In the absence of flow reversal (`ĉ - ω(1 + y) ≠ 0` on `(-1, 0)`), `y ↦ p̂(1/4, y)` is strictly
monotone on `[-1, 0]`. -/
theorem principalDynPressure_crest_vertical_strictMonotone {δ : ℝ} (hδ : 0 < δ)
    (ω cHat : ℝ) {γ₁ : ℝ} (hγ : γ₁ ≠ 0)
    (hno : ∀ y ∈ Set.Ioo (-1 : ℝ) 0, cHat - ω * (1 + y) ≠ 0) :
    StrictMonoOn (fun y ↦ principalDynPressure δ ω cHat γ₁ (1 / 4) y) (Set.Icc (-1) 0) ∨
      StrictAntiOn (fun y ↦ principalDynPressure δ ω cHat γ₁ (1 / 4) y) (Set.Icc (-1) 0) := by
  have hcont : ContinuousOn (fun y ↦ principalDynPressure δ ω cHat γ₁ (1 / 4) y)
      (Set.Icc (-1) 0) :=
    (continuous_principalDynPressure_y δ ω cHat γ₁ (1 / 4)).continuousOn
  have hderiv : ∀ y, deriv (fun y' ↦ principalDynPressure δ ω cHat γ₁ (1 / 4) y') y =
      -2 * Real.pi * δ ^ 2 * γ₁ * (cHat - ω * (1 + y)) *
        Real.sinh (2 * Real.pi * δ * (y + 1)) := fun y ↦ by
    rw [← curriedPartialY_apply, curriedPartialY_principalDynPressure, sin_two_pi_quarter, mul_one]
  rcases shear_constant_sign_on_Ioo ω cHat hno with hpos | hneg <;>
    rcases lt_or_gt_of_ne hγ with hγ_neg | hγ_pos
  · left; refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 0) hcont (fun y hy ↦ ?_)
    rw [interior_Icc] at hy; rw [hderiv]
    have hs := sinh_pos_of_pos (s := 2 * Real.pi * δ * (y + 1))
      (mul_pos (two_pi_delta_pos hδ) (by linarith [hy.1]))
    exact mul_pos (mul_pos (neg_two_pi_mul_pos (sq_pos_of_pos hδ) hγ_neg) (hpos y hy)) hs
  · right; refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 0) hcont (fun y hy ↦ ?_)
    rw [interior_Icc] at hy; rw [hderiv]
    have hs := sinh_pos_of_pos (s := 2 * Real.pi * δ * (y + 1))
      (mul_pos (two_pi_delta_pos hδ) (by linarith [hy.1]))
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (a := -2 * Real.pi * δ ^ 2 * γ₁)
      (b := cHat - ω * (1 + y)) (neg_two_pi_mul_neg (sq_pos_of_pos hδ) hγ_pos) (hpos y hy)) hs
  · right; refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 0) hcont (fun y hy ↦ ?_)
    rw [interior_Icc] at hy; rw [hderiv]
    have hs := sinh_pos_of_pos (s := 2 * Real.pi * δ * (y + 1))
      (mul_pos (two_pi_delta_pos hδ) (by linarith [hy.1]))
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (neg_two_pi_mul_pos (sq_pos_of_pos hδ) hγ_neg) (hneg y hy)) hs
  · left; refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 0) hcont (fun y hy ↦ ?_)
    rw [interior_Icc] at hy; rw [hderiv]
    have hs := sinh_pos_of_pos (s := 2 * Real.pi * δ * (y + 1))
      (mul_pos (two_pi_delta_pos hδ) (by linarith [hy.1]))
    exact mul_pos (mul_pos_of_neg_of_neg (a := -2 * Real.pi * δ ^ 2 * γ₁)
      (b := cHat - ω * (1 + y)) (neg_two_pi_mul_neg (sq_pos_of_pos hδ) hγ_pos) (hneg y hy)) hs

/-- In the absence of flow reversal (`ĉ - ω(1 + y) ≠ 0` on `(-1, 0)`), `y ↦ p̂(-1/4, y)` is strictly
monotone on `[-1, 0]`. -/
theorem principalDynPressure_trough_vertical_strictMonotone {δ : ℝ} (hδ : 0 < δ)
    (ω cHat : ℝ) {γ₁ : ℝ} (hγ : γ₁ ≠ 0)
    (hno : ∀ y ∈ Set.Ioo (-1 : ℝ) 0, cHat - ω * (1 + y) ≠ 0) :
    StrictMonoOn (fun y ↦ principalDynPressure δ ω cHat γ₁ (-1 / 4) y) (Set.Icc (-1) 0) ∨
      StrictAntiOn (fun y ↦ principalDynPressure δ ω cHat γ₁ (-1 / 4) y) (Set.Icc (-1) 0) := by
  have hneg : ∀ y, principalDynPressure δ ω cHat γ₁ (-1 / 4) y =
      -principalDynPressure δ ω cHat γ₁ (1 / 4) y := fun y ↦ by
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, principalDynPressure_neg_left]
  rcases principalDynPressure_crest_vertical_strictMonotone hδ ω cHat hγ hno with hm | ha
  · right; intro a ha' b hb' hab; dsimp only; rw [hneg a, hneg b]; exact neg_lt_neg (hm ha' hb' hab)
  · left; intro a ha' b hb' hab; dsimp only; rw [hneg a, hneg b]; exact neg_lt_neg (ha ha' hb' hab)

/-! ### Shared horizontal/vertical sign and unique global extrema lemmas -/

private lemma sin_two_pi_bounds_and_unique {x : ℝ} (hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)) :
    -1 ≤ Real.sin (2 * Real.pi * x) ∧ Real.sin (2 * Real.pi * x) ≤ 1 ∧
      (Real.sin (2 * Real.pi * x) = 1 ↔ x = 1 / 4) ∧
      (Real.sin (2 * Real.pi * x) = -1 ↔ x = -1 / 4) := by
  have harg_mem : 2 * Real.pi * x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩
  have hlo_mem : -(Real.pi / 2) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hhi_mem : Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hle1 : -1 ≤ Real.sin (2 * Real.pi * x) := by
    simpa [Real.sin_neg, Real.sin_pi_div_two] using
      Real.strictMonoOn_sin.monotoneOn hlo_mem harg_mem harg_mem.1
  have hle2 : Real.sin (2 * Real.pi * x) ≤ 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.strictMonoOn_sin.monotoneOn harg_mem hhi_mem harg_mem.2
  refine ⟨hle1, hle2, ?_, ?_⟩
  · refine ⟨fun heq ↦ ?_, fun hq ↦ by rw [hq, sin_two_pi_quarter]⟩
    by_contra hne
    have hslt := Real.strictMonoOn_sin harg_mem hhi_mem
      (by nlinarith [Real.pi_pos, lt_of_le_of_ne hx.2 hne])
    rw [Real.sin_pi_div_two] at hslt; linarith
  · refine ⟨fun heq ↦ ?_, fun hq ↦ by rw [hq, sin_two_pi_neg_quarter]⟩
    by_contra hne
    have hslt := Real.strictMonoOn_sin hlo_mem harg_mem
      (by nlinarith [Real.pi_pos, lt_of_le_of_ne hx.1 (Ne.symm hne)])
    rw [Real.sin_neg, Real.sin_pi_div_two] at hslt; linarith

private lemma partialX_signs_of_horz_pos {δ ω cHat γ₁ : ℝ} (hδ : 0 < δ) (hγ : γ₁ < 0)
    (hhorz : ∀ y ∈ Set.Icc (-1 : ℝ) 0,
      0 < (cHat - ω * (1 + y)) * Real.cosh (2 * Real.pi * δ * (y + 1)) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y + 1))) :
    (∀ q ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.Icc (-1 : ℝ) 0,
      0 < curriedPartialX (principalDynPressure δ ω cHat γ₁) q.1 q.2) ∧
    (∀ y : ℝ, curriedPartialX (principalDynPressure δ ω cHat γ₁) (1 / 4) y = 0) ∧
    (∀ y : ℝ, curriedPartialX (principalDynPressure δ ω cHat γ₁) (-1 / 4) y = 0) := by
  refine ⟨fun q hq ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · rcases hq with ⟨⟨hx1, hx2⟩, hy⟩
    rw [curriedPartialX_principalDynPressure]
    have hcos := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi * q.1)
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    exact mul_pos (mul_pos (neg_two_pi_mul_pos hδ hγ) (hhorz q.2 hy)) hcos
  · rw [curriedPartialX_principalDynPressure, cos_two_pi_quarter, mul_zero]
  · rw [curriedPartialX_principalDynPressure, cos_two_pi_neg_quarter, mul_zero]

private lemma partialY_signs_of_shear_pos {δ ω cHat γ₁ : ℝ} (hδ : 0 < δ) (hγ : γ₁ < 0)
    (hshear : ∀ y ∈ Set.Ioc (-1 : ℝ) 0, 0 < cHat - ω * (1 + y)) :
    (∀ q ∈ Set.Ioc (0 : ℝ) (1 / 4) ×ˢ Set.Ioc (-1 : ℝ) 0,
      0 < curriedPartialY (principalDynPressure δ ω cHat γ₁) q.1 q.2) ∧
    (∀ q ∈ Set.Ico (-1 / 4 : ℝ) 0 ×ˢ Set.Ioc (-1 : ℝ) 0,
      curriedPartialY (principalDynPressure δ ω cHat γ₁) q.1 q.2 < 0) ∧
    (∀ x : ℝ, curriedPartialY (principalDynPressure δ ω cHat γ₁) x (-1) = 0) ∧
    (∀ y : ℝ, curriedPartialY (principalDynPressure δ ω cHat γ₁) 0 y = 0) := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · rcases hq with ⟨⟨hx1, hx2⟩, hy⟩
    rw [curriedPartialY_principalDynPressure]
    have hsin := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * q.1)
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) hx1) (by nlinarith [Real.pi_pos])
    have hsinh := sinh_pos_of_pos (s := 2 * Real.pi * δ * (q.2 + 1))
      (mul_pos (two_pi_delta_pos hδ) (by linarith [hy.1]))
    exact mul_pos
      (mul_pos (mul_pos (neg_two_pi_mul_pos (sq_pos_of_pos hδ) hγ) (hshear q.2 hy)) hsinh) hsin
  · rcases hq with ⟨⟨hx1, hx2⟩, hy⟩
    rw [curriedPartialY_principalDynPressure]
    have hsin : Real.sin (2 * Real.pi * q.1) < 0 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * (-q.1))
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith)) (by nlinarith [Real.pi_pos])
      rw [show 2 * Real.pi * (-q.1) = -(2 * Real.pi * q.1) by ring, Real.sin_neg] at hpos; linarith
    have hsinh := sinh_pos_of_pos (s := 2 * Real.pi * δ * (q.2 + 1))
      (mul_pos (two_pi_delta_pos hδ) (by linarith [hy.1]))
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (neg_two_pi_mul_pos (sq_pos_of_pos hδ) hγ) (hshear q.2 hy)) hsinh) hsin
  · rw [curriedPartialY_principalDynPressure]; norm_num
  · rw [curriedPartialY_principalDynPressure]; norm_num

private lemma unique_extrema_of_vertical_profile {δ ω cHat γ₁ : ℝ} (hδ : 0 < δ) (hγ : γ₁ < 0)
    (hA : 0 < principalAmplitude δ ω cHat γ₁)
    (hshear : ∀ y ∈ Set.Ioc (-1 : ℝ) 0, 0 < cHat - ω * (1 + y))
    (hbed : 0 ≤ -δ * γ₁ * cHat) :
    (∀ q ∈ periodicityBox,
      principalDynPressure δ ω cHat γ₁ q.1 q.2 ≤
        principalDynPressure δ ω cHat γ₁ (1 / 4) 0 ∧
      (principalDynPressure δ ω cHat γ₁ q.1 q.2 =
        principalDynPressure δ ω cHat γ₁ (1 / 4) 0 ↔ q = (1 / 4, 0))) ∧
    (∀ q ∈ periodicityBox,
      principalDynPressure δ ω cHat γ₁ (-1 / 4) 0 ≤
        principalDynPressure δ ω cHat γ₁ q.1 q.2 ∧
      (principalDynPressure δ ω cHat γ₁ q.1 q.2 =
        principalDynPressure δ ω cHat γ₁ (-1 / 4) 0 ↔ q = (-1 / 4, 0))) := by
  set F : ℝ → ℝ := fun y ↦ principalDynPressure δ ω cHat γ₁ (1 / 4) y
  have hF_mono : StrictMonoOn F (Set.Icc (-1) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 0)
      (continuous_principalDynPressure_y δ ω cHat γ₁ (1 / 4)).continuousOn (fun y hy ↦ ?_)
    rw [interior_Icc] at hy
    rw [← curriedPartialY_apply, curriedPartialY_principalDynPressure, sin_two_pi_quarter, mul_one]
    have hsinh := sinh_pos_of_pos (s := 2 * Real.pi * δ * (y + 1))
      (mul_pos (two_pi_delta_pos hδ) (by linarith [hy.1]))
    exact mul_pos
      (mul_pos (neg_two_pi_mul_pos (sq_pos_of_pos hδ) hγ) (hshear y ⟨hy.1, le_of_lt hy.2⟩)) hsinh
  have hF_top : F 0 = principalAmplitude δ ω cHat γ₁ := principalDynPressure_crest_top hδ ω cHat γ₁
  have hF_bed : F (-1) = -δ * γ₁ * cHat := principalDynPressure_crest_bed hδ ω cHat γ₁
  have hP_eq : ∀ x y, principalDynPressure δ ω cHat γ₁ x y = F y * Real.sin (2 * Real.pi * x) :=
    fun x y ↦ by simp only [F, principalDynPressure_apply, sin_two_pi_quarter, mul_one]
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [mem_periodicityBox] at hq; rcases hq with ⟨hx1, hx2, hy1, hy2⟩
    have hFy_ge0 : 0 ≤ F q.2 := by
      linarith [hF_mono.monotoneOn (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Set.Icc (-1) 0)
        ⟨hy1, hy2⟩ hy1]
    have hFy_le : F q.2 ≤ F 0 :=
      hF_mono.monotoneOn ⟨hy1, hy2⟩ (⟨by norm_num, le_rfl⟩ : (0 : ℝ) ∈ Set.Icc (-1) 0) hy2
    obtain ⟨_, hsin_le, hsin_eq1, _⟩ := sin_two_pi_bounds_and_unique ⟨hx1, hx2⟩
    rw [hP_eq q.1 q.2]
    refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun hq_eq ↦ by rw [hq_eq, hP_eq]⟩⟩
    have hy0 : q.2 = 0 := by
      by_contra hne
      have hFlt := hF_mono ⟨hy1, hy2⟩ (⟨by norm_num, le_rfl⟩ : (0 : ℝ) ∈ Set.Icc (-1) 0)
        (lt_of_le_of_ne hy2 hne)
      nlinarith
    rw [hy0] at heq; change F 0 * Real.sin (2 * Real.pi * q.1) = F 0 at heq; rw [hF_top] at heq
    have h1 : principalAmplitude δ ω cHat γ₁ * (Real.sin (2 * Real.pi * q.1) - 1) = 0 := by
      linear_combination heq
    have hsin1 : Real.sin (2 * Real.pi * q.1) = 1 := by
      rcases mul_eq_zero.mp h1 with h0 | h0 <;> linarith
    exact Prod.ext (hsin_eq1.mp hsin1) hy0
  · rw [mem_periodicityBox] at hq; rcases hq with ⟨hx1, hx2, hy1, hy2⟩
    have hFy_ge0 : 0 ≤ F q.2 := by
      linarith [hF_mono.monotoneOn (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Set.Icc (-1) 0)
        ⟨hy1, hy2⟩ hy1]
    have hFy_le : F q.2 ≤ F 0 :=
      hF_mono.monotoneOn ⟨hy1, hy2⟩ (⟨by norm_num, le_rfl⟩ : (0 : ℝ) ∈ Set.Icc (-1) 0) hy2
    obtain ⟨hsin_ge, _, _, hsin_eqm1⟩ := sin_two_pi_bounds_and_unique ⟨hx1, hx2⟩
    have hmin_val : principalDynPressure δ ω cHat γ₁ (-1 / 4) 0 = -F 0 := by
      rw [hP_eq, sin_two_pi_neg_quarter]; ring
    rw [hmin_val, hP_eq q.1 q.2]
    refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun hq_eq ↦ by rw [hq_eq, sin_two_pi_neg_quarter]; ring⟩⟩
    have hy0 : q.2 = 0 := by
      by_contra hne
      have hFlt := hF_mono ⟨hy1, hy2⟩ (⟨by norm_num, le_rfl⟩ : (0 : ℝ) ∈ Set.Icc (-1) 0)
        (lt_of_le_of_ne hy2 hne)
      nlinarith
    rw [hy0] at heq; change F 0 * Real.sin (2 * Real.pi * q.1) = -F 0 at heq; rw [hF_top] at heq
    have h1 : principalAmplitude δ ω cHat γ₁ * (Real.sin (2 * Real.pi * q.1) + 1) = 0 := by
      linear_combination heq
    have hsinm1 : Real.sin (2 * Real.pi * q.1) = -1 := by
      rcases mul_eq_zero.mp h1 with h0 | h0 <;> linarith
    exact Prod.ext (hsin_eqm1.mp hsinm1) hy0

/-! ### Section 3.1: Irrotational flow (`ω = 0`) -/

private lemma irrotational_speed_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < nondimSpeedPlus δ 0 := by
  rw [nondimSpeedPlus_def]
  linarith [dispersionBranchPlus_pos (tanh_div_self_mem_Ioo (two_pi_delta_pos hδ)).1 0]

/-- In irrotational flow (`ω = 0`, `ĉ = ĉ_+`), `A > 0` implies `γ₁ < 0`. -/
theorem irrotational_gamma_neg {δ γ₁ : ℝ} (hδ : 0 < δ)
    (hA : 0 < principalAmplitude δ 0 (nondimSpeedPlus δ 0) γ₁) : γ₁ < 0 := by
  rw [principalAmplitude_def] at hA
  have hc := irrotational_speed_pos hδ; have hC : 0 < Real.cosh (2 * Real.pi * δ) := cosh_pos _
  have h1 : 0 < (-γ₁) * (δ * (nondimSpeedPlus δ 0 * Real.cosh (2 * Real.pi * δ))) := by
    convert hA using 1; ring
  exact neg_pos.mp (pos_of_mul_pos_left h1 (by positivity))

/-- Horizontal derivative signs `\eqref{derpzx}` in irrotational flow (`ω = 0`). -/
theorem irrotational_partialX_signs {δ γ₁ : ℝ} (hδ : 0 < δ)
    (hA : 0 < principalAmplitude δ 0 (nondimSpeedPlus δ 0) γ₁) :
    (∀ q ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.Icc (-1 : ℝ) 0,
      0 < curriedPartialX (principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁) q.1 q.2) ∧
    (∀ y : ℝ,
      curriedPartialX (principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁) (1 / 4) y = 0) ∧
    (∀ y : ℝ,
      curriedPartialX (principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁) (-1 / 4) y = 0) :=
  partialX_signs_of_horz_pos hδ (irrotational_gamma_neg hδ hA) (fun y _ ↦ by
    simpa using mul_pos (irrotational_speed_pos hδ) (cosh_pos (2 * Real.pi * δ * (y + 1))))

/-- Vertical derivative signs `\eqref{derpzyr}` and `\eqref{derpzyl}` in irrotational flow. -/
theorem irrotational_partialY_signs {δ γ₁ : ℝ} (hδ : 0 < δ)
    (hA : 0 < principalAmplitude δ 0 (nondimSpeedPlus δ 0) γ₁) :
    (∀ q ∈ Set.Ioc (0 : ℝ) (1 / 4) ×ˢ Set.Ioc (-1 : ℝ) 0,
      0 < curriedPartialY (principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁) q.1 q.2) ∧
    (∀ q ∈ Set.Ico (-1 / 4 : ℝ) 0 ×ˢ Set.Ioc (-1 : ℝ) 0,
      curriedPartialY (principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁) q.1 q.2 < 0) ∧
    (∀ x : ℝ, curriedPartialY (principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁) x (-1) = 0) ∧
    (∀ y : ℝ, curriedPartialY (principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁) 0 y = 0) :=
  partialY_signs_of_shear_pos hδ (irrotational_gamma_neg hδ hA)
    (fun _ _ ↦ by simpa using irrotational_speed_pos hδ)

/-- Unique global maximum of `principalDynPressure` at `(1/4, 0)` on `periodicityBox` (`ω = 0`). -/
theorem irrotational_global_max_unique {δ γ₁ : ℝ} (hδ : 0 < δ)
    (hA : 0 < principalAmplitude δ 0 (nondimSpeedPlus δ 0) γ₁) :
    ∀ q ∈ periodicityBox,
      principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁ q.1 q.2 ≤
        principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁ (1 / 4) 0 ∧
      (principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁ q.1 q.2 =
        principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁ (1 / 4) 0 ↔ q = (1 / 4, 0)) := by
  have hγ := irrotational_gamma_neg hδ hA; have hc := irrotational_speed_pos hδ
  exact (unique_extrema_of_vertical_profile hδ hγ hA (fun _ _ ↦ by simpa using hc)
    (neg_mul_nonneg_of_pos_of_neg_of_nonneg hδ hγ (le_of_lt hc))).1

/-- Unique global minimum of `principalDynPressure` at `(-1/4, 0)` on `periodicityBox` (`ω = 0`). -/
theorem irrotational_global_min_unique {δ γ₁ : ℝ} (hδ : 0 < δ)
    (hA : 0 < principalAmplitude δ 0 (nondimSpeedPlus δ 0) γ₁) :
    ∀ q ∈ periodicityBox,
      principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁ (-1 / 4) 0 ≤
        principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁ q.1 q.2 ∧
      (principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁ q.1 q.2 =
        principalDynPressure δ 0 (nondimSpeedPlus δ 0) γ₁ (-1 / 4) 0 ↔ q = (-1 / 4, 0)) := by
  have hγ := irrotational_gamma_neg hδ hA; have hc := irrotational_speed_pos hδ
  exact (unique_extrema_of_vertical_profile hδ hγ hA (fun _ _ ↦ by simpa using hc)
    (neg_mul_nonneg_of_pos_of_neg_of_nonneg hδ hγ (le_of_lt hc))).2

/-! ### Section 3.2: Positive vorticity without flow reversal -/

private lemma posVorticity_shear_pos {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    {y : ℝ} (hy : y ≤ 0) :
    0 < nondimSpeedPlus δ ω - ω * (1 + y) := by
  have hw : 0 < nondimSpeedPlus δ ω - ω := by
    rw [nondimSpeedPlus_def]
    linarith [dispersionBranchPlus_pos (tanh_div_self_mem_Ioo (two_pi_delta_pos hδ)).1 ω]
  nlinarith

/-- For `ω > 0` and `ĉ = ĉ_+`, `A > 0` implies `γ₁ < 0`. -/
theorem posVorticity_noReversal_gamma_neg {δ ω γ₁ : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedPlus δ ω) γ₁) : γ₁ < 0 := by
  have hs := two_pi_delta_pos hδ
  have hw : 0 < nondimSpeedPlus δ ω - ω := by simpa using posVorticity_shear_pos hδ hω le_rfl
  have hfac : 0 < (nondimSpeedPlus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
      (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ) :=
    add_pos (mul_pos hw (cosh_pos _)) (mul_pos (div_pos hω hs) (sinh_pos_of_pos hs))
  rw [principalAmplitude_def] at hA
  have h1 : 0 < (-γ₁) * (δ * ((nondimSpeedPlus δ ω - ω) * Real.cosh (2 * Real.pi * δ) +
      (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ))) := by
    convert hA using 1; ring
  exact neg_pos.mp (pos_of_mul_pos_left h1 (by positivity))

/-- Horizontal derivative signs `\eqref{derpzx}` for positive vorticity without flow reversal. -/
theorem posVorticity_noReversal_partialX_signs {δ ω γ₁ : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedPlus δ ω) γ₁) :
    (∀ q ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.Icc (-1 : ℝ) 0,
      0 < curriedPartialX (principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁) q.1 q.2) ∧
    (∀ y : ℝ,
      curriedPartialX (principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁) (1 / 4) y = 0) ∧
    (∀ y : ℝ,
      curriedPartialX (principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁) (-1 / 4) y = 0) :=
  partialX_signs_of_horz_pos hδ (posVorticity_noReversal_gamma_neg hδ hω hA) (fun y hy ↦ by
    have hs := two_pi_delta_pos hδ
    have hS := (Real.sinh_nonneg_iff (x := 2 * Real.pi * δ * (y + 1))).mpr
      (mul_nonneg (le_of_lt hs) (by linarith [hy.1]))
    exact add_pos_of_pos_of_nonneg (mul_pos (posVorticity_shear_pos hδ hω hy.2) (cosh_pos _))
      (mul_nonneg (div_nonneg (le_of_lt hω) (le_of_lt hs)) hS))

/-- Vertical derivative signs `\eqref{derpzyr}` and `\eqref{derpzyl}` for positive vorticity
without flow reversal. -/
theorem posVorticity_noReversal_partialY_signs {δ ω γ₁ : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedPlus δ ω) γ₁) :
    (∀ q ∈ Set.Ioc (0 : ℝ) (1 / 4) ×ˢ Set.Ioc (-1 : ℝ) 0,
      0 < curriedPartialY (principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁) q.1 q.2) ∧
    (∀ q ∈ Set.Ico (-1 / 4 : ℝ) 0 ×ˢ Set.Ioc (-1 : ℝ) 0,
      curriedPartialY (principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁) q.1 q.2 < 0) ∧
    (∀ x : ℝ, curriedPartialY (principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁) x (-1) = 0) ∧
    (∀ y : ℝ, curriedPartialY (principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁) 0 y = 0) :=
  partialY_signs_of_shear_pos hδ (posVorticity_noReversal_gamma_neg hδ hω hA)
    (fun _ hy ↦ posVorticity_shear_pos hδ hω hy.2)

/-- Unique global maximum of `principalDynPressure` at `(1/4, 0)` on `periodicityBox` for
positive vorticity without flow reversal. -/
theorem posVorticity_noReversal_global_max_unique {δ ω γ₁ : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedPlus δ ω) γ₁) :
    ∀ q ∈ periodicityBox,
      principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ q.1 q.2 ≤
        principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ (1 / 4) 0 ∧
      (principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ q.1 q.2 =
        principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ (1 / 4) 0 ↔ q = (1 / 4, 0)) := by
  have hγ := posVorticity_noReversal_gamma_neg hδ hω hA
  have hc : 0 < nondimSpeedPlus δ ω := by linarith [posVorticity_shear_pos hδ hω le_rfl]
  exact (unique_extrema_of_vertical_profile hδ hγ hA (fun _ hy ↦ posVorticity_shear_pos hδ hω hy.2)
    (neg_mul_nonneg_of_pos_of_neg_of_nonneg hδ hγ (le_of_lt hc))).1

/-- Unique global minimum of `principalDynPressure` at `(-1/4, 0)` on `periodicityBox` for
positive vorticity without flow reversal. -/
theorem posVorticity_noReversal_global_min_unique {δ ω γ₁ : ℝ} (hδ : 0 < δ) (hω : 0 < ω)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedPlus δ ω) γ₁) :
    ∀ q ∈ periodicityBox,
      principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ (-1 / 4) 0 ≤
        principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ q.1 q.2 ∧
      (principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ q.1 q.2 =
        principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ (-1 / 4) 0 ↔ q = (-1 / 4, 0)) := by
  have hγ := posVorticity_noReversal_gamma_neg hδ hω hA
  have hc : 0 < nondimSpeedPlus δ ω := by linarith [posVorticity_shear_pos hδ hω le_rfl]
  exact (unique_extrema_of_vertical_profile hδ hγ hA (fun _ hy ↦ posVorticity_shear_pos hδ hω hy.2)
    (neg_mul_nonneg_of_pos_of_neg_of_nonneg hδ hγ (le_of_lt hc))).2

/-! ### Section 3.3: Negative vorticity (`ω < 0`, `ĉ = ĉ_+ ≥ 0`) -/

private lemma negVorticity_horzFactor_strictMonoOn {δ ω cHat : ℝ} (hδ : 0 < δ) (hω : ω < 0) :
    StrictMonoOn
      (fun y ↦ cHat - ω * (1 + y) +
        (ω / (2 * Real.pi * δ)) * Real.tanh (2 * Real.pi * δ * (y + 1)))
      (Set.Ici (-1)) := by
  set s : ℝ := 2 * Real.pi * δ; have hs := two_pi_delta_pos hδ
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1)) ?_ ?_
  · intro y _
    refine ContinuousAt.continuousWithinAt ?_
    have htan0 : ContinuousAt Real.tanh (s * (y + 1)) := (hasDerivAt_tanh _).continuousAt
    have htan : ContinuousAt (fun y' ↦ Real.tanh (s * (y' + 1))) y :=
      ContinuousAt.comp (g := Real.tanh) (f := fun y' : ℝ ↦ s * (y' + 1)) htan0
        (continuousAt_const.fun_mul (continuousAt_id.fun_add continuousAt_const))
    exact (continuousAt_const.fun_sub (continuousAt_const.fun_mul
      (continuousAt_const.fun_add continuousAt_id))).fun_add (continuousAt_const.fun_mul htan)
  · intro y hy
    rw [interior_Ici, Set.mem_Ioi] at hy
    have hlin : HasDerivAt (fun y' : ℝ ↦ cHat - ω * (1 + y')) (-ω) y := by
      have h1 : HasDerivAt (fun y' : ℝ ↦ ω * (1 + y')) ω y := by
        simpa using ((hasDerivAt_id y).const_add (1 : ℝ)).const_mul ω
      simpa using (hasDerivAt_const y cHat).fun_sub h1
    have harg : HasDerivAt (fun y' : ℝ ↦ s * (y' + 1)) s y := by
      simpa using ((hasDerivAt_id y).add_const (1 : ℝ)).const_mul s
    have htan0 : HasDerivAt Real.tanh ((Real.cosh (s * (y + 1)))⁻¹ ^ 2) (s * (y + 1)) :=
      hasDerivAt_tanh _
    have htan : HasDerivAt (fun y' : ℝ ↦ (ω / s) * Real.tanh (s * (y' + 1)))
        ((ω / s) * ((Real.cosh (s * (y + 1)))⁻¹ ^ 2 * s)) y :=
      (htan0.comp y harg).const_mul (ω / s)
    rw [(hlin.fun_add htan).deriv]
    have hs_ne : s ≠ 0 := hs.ne'
    have hcancel : (ω / s) * ((Real.cosh (s * (y + 1)))⁻¹ ^ 2 * s) =
        ω * (Real.cosh (s * (y + 1)))⁻¹ ^ 2 := by field_simp [hs_ne]
    have hsimpl : -ω + ω * (Real.cosh (s * (y + 1)))⁻¹ ^ 2 =
        (-ω) * (Real.tanh (s * (y + 1))) ^ 2 := by
      have hsq : Real.cosh (s * (y + 1)) ^ 2 - Real.sinh (s * (y + 1)) ^ 2 = 1 :=
        Real.cosh_sq_sub_sinh_sq _
      have hC : Real.cosh (s * (y + 1)) ≠ 0 := (cosh_pos _).ne'
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hC]; linear_combination (-ω) * hsq
    rw [hcancel, hsimpl]
    exact mul_pos (neg_pos.mpr hω) (sq_pos_of_pos (tanh_pos_of_pos (mul_pos hs (by linarith))))

/-- Inequality `\eqref{y+n}` on `[-1, 0]` for negative vorticity `ω < 0` when `ĉ > 0`. -/
theorem negVorticity_horzFactor_pos {δ ω cHat : ℝ} (hδ : 0 < δ) (hω : ω < 0) (hc : 0 < cHat) :
    ∀ y ∈ Set.Icc (-1 : ℝ) 0,
      0 < cHat - ω * (1 + y) +
        (ω / (2 * Real.pi * δ)) * Real.tanh (2 * Real.pi * δ * (y + 1)) := by
  intro y hy
  have hm := (negVorticity_horzFactor_strictMonoOn (cHat := cHat) hδ hω).monotoneOn
    (le_rfl : (-1 : ℝ) ∈ Set.Ici (-1)) hy.1 hy.1
  have hm1 : cHat - ω * (1 + -1) +
      (ω / (2 * Real.pi * δ)) * Real.tanh (2 * Real.pi * δ * (-1 + 1)) = cHat := by norm_num
  linarith

/-- Strict positivity of `ĉ - ω(1 + y) + (ω / (2π δ)) tanh(2π δ(y + 1))` on `(-1, 0]` for
negative vorticity `ω < 0` and any `0 ≤ ĉ`. -/
theorem negVorticity_horzFactor_pos_Ioc {δ ω cHat : ℝ} (hδ : 0 < δ) (hω : ω < 0) (hc : 0 ≤ cHat) :
    ∀ y ∈ Set.Ioc (-1 : ℝ) 0,
      0 < cHat - ω * (1 + y) +
        (ω / (2 * Real.pi * δ)) * Real.tanh (2 * Real.pi * δ * (y + 1)) := by
  intro y hy
  have hm := negVorticity_horzFactor_strictMonoOn (cHat := cHat) hδ hω
    (le_rfl : (-1 : ℝ) ∈ Set.Ici (-1)) (le_of_lt hy.1) hy.1
  have hm1 : cHat - ω * (1 + -1) +
      (ω / (2 * Real.pi * δ)) * Real.tanh (2 * Real.pi * δ * (-1 + 1)) = cHat := by norm_num
  linarith

private lemma horz_combo_eq_cosh_mul_horzFactor (δ ω cHat y : ℝ) :
    (cHat - ω * (1 + y)) * Real.cosh (2 * Real.pi * δ * (y + 1)) +
      (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y + 1)) =
      Real.cosh (2 * Real.pi * δ * (y + 1)) *
        (cHat - ω * (1 + y) +
          (ω / (2 * Real.pi * δ)) * Real.tanh (2 * Real.pi * δ * (y + 1))) := by
  have hC : Real.cosh (2 * Real.pi * δ * (y + 1)) ≠ 0 := (cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hC]

/-- For negative vorticity `ω < 0` with `0 ≤ ĉ` and `A > 0`, we have `γ₁ < 0`. -/
theorem negVorticity_gamma_neg {δ ω cHat γ₁ : ℝ} (hδ : 0 < δ) (hω : ω < 0) (hc : 0 ≤ cHat)
    (hA : 0 < principalAmplitude δ ω cHat γ₁) : γ₁ < 0 := by
  have h0 := negVorticity_horzFactor_pos_Ioc hδ hω hc 0 ⟨by norm_num, le_rfl⟩
  have hcombo : 0 < (cHat - ω) * Real.cosh (2 * Real.pi * δ) +
      (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ) := by
    have h := horz_combo_eq_cosh_mul_horzFactor δ ω cHat 0
    norm_num at h; rw [h]; exact mul_pos (cosh_pos _) (by simpa using h0)
  rw [principalAmplitude_def] at hA
  have h1 : 0 < (-γ₁) * (δ * ((cHat - ω) * Real.cosh (2 * Real.pi * δ) +
      (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ))) := by
    convert hA using 1; ring
  exact neg_pos.mp (pos_of_mul_pos_left h1 (by positivity))

private lemma negVorticity_shear_pos_Ioc {ω cHat : ℝ} (hω : ω < 0) (hc : 0 ≤ cHat)
    {y : ℝ} (hy : y ∈ Set.Ioc (-1 : ℝ) 0) :
    0 < cHat - ω * (1 + y) := by
  have h1 : 0 < (-ω) * (1 + y) := mul_pos (neg_pos.mpr hω) (by linarith [hy.1]); linarith

/-- Vertical derivative signs `\eqref{derpyn}` / `\eqref{derpy}` for negative vorticity. -/
theorem negVorticity_partialY_signs {δ ω cHat γ₁ : ℝ} (hδ : 0 < δ) (hω : ω < 0) (hc : 0 ≤ cHat)
    (hA : 0 < principalAmplitude δ ω cHat γ₁) :
    (∀ q ∈ Set.Ioc (0 : ℝ) (1 / 4) ×ˢ Set.Ioc (-1 : ℝ) 0,
      0 < curriedPartialY (principalDynPressure δ ω cHat γ₁) q.1 q.2) ∧
    (∀ q ∈ Set.Ico (-1 / 4 : ℝ) 0 ×ˢ Set.Ioc (-1 : ℝ) 0,
      curriedPartialY (principalDynPressure δ ω cHat γ₁) q.1 q.2 < 0) ∧
    (∀ x : ℝ, curriedPartialY (principalDynPressure δ ω cHat γ₁) x (-1) = 0) ∧
    (∀ y : ℝ, curriedPartialY (principalDynPressure δ ω cHat γ₁) 0 y = 0) :=
  partialY_signs_of_shear_pos hδ (negVorticity_gamma_neg hδ hω hc hA)
    (fun _ hy ↦ negVorticity_shear_pos_Ioc hω hc hy)

/-- Horizontal derivative signs `\eqref{derpxn}` / `\eqref{derpx}` for negative vorticity when
`ĉ > 0`. -/
theorem negVorticity_partialX_signs_of_pos {δ ω cHat γ₁ : ℝ} (hδ : 0 < δ) (hω : ω < 0)
    (hc : 0 < cHat) (hA : 0 < principalAmplitude δ ω cHat γ₁) :
    (∀ q ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.Icc (-1 : ℝ) 0,
      0 < curriedPartialX (principalDynPressure δ ω cHat γ₁) q.1 q.2) ∧
    (∀ y : ℝ, curriedPartialX (principalDynPressure δ ω cHat γ₁) (1 / 4) y = 0) ∧
    (∀ y : ℝ, curriedPartialX (principalDynPressure δ ω cHat γ₁) (-1 / 4) y = 0) :=
  partialX_signs_of_horz_pos hδ (negVorticity_gamma_neg hδ hω (le_of_lt hc) hA) (fun y hy ↦ by
    rw [horz_combo_eq_cosh_mul_horzFactor]
    exact mul_pos (cosh_pos _) (negVorticity_horzFactor_pos hδ hω hc y hy))

/-- Horizontal derivative signs for stationary negative-vorticity waves (`ĉ = 0`): `∂_x p̂ = 0`
along the bed `y = -1` and `∂_x p̂ > 0` on `(-1/4, 1/4) × (-1, 0]`. -/
theorem negVorticity_partialX_signs_of_zero {δ ω γ₁ : ℝ} (hδ : 0 < δ) (hω : ω < 0)
    (hA : 0 < principalAmplitude δ ω 0 γ₁) :
    (∀ q ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.Ioc (-1 : ℝ) 0,
      0 < curriedPartialX (principalDynPressure δ ω 0 γ₁) q.1 q.2) ∧
    (∀ x : ℝ, curriedPartialX (principalDynPressure δ ω 0 γ₁) x (-1) = 0) ∧
    (∀ y : ℝ, curriedPartialX (principalDynPressure δ ω 0 γ₁) (1 / 4) y = 0) ∧
    (∀ y : ℝ, curriedPartialX (principalDynPressure δ ω 0 γ₁) (-1 / 4) y = 0) := by
  have hγ := negVorticity_gamma_neg hδ hω le_rfl hA
  refine ⟨fun q hq ↦ ?_, fun x ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · rcases hq with ⟨⟨hx1, hx2⟩, hy⟩
    rw [curriedPartialX_principalDynPressure, horz_combo_eq_cosh_mul_horzFactor]
    have hcos := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi * q.1)
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    exact mul_pos (mul_pos (neg_two_pi_mul_pos hδ hγ)
      (mul_pos (cosh_pos _) (negVorticity_horzFactor_pos_Ioc hδ hω le_rfl q.2 hy))) hcos
  · rw [curriedPartialX_principalDynPressure]; norm_num
  · rw [curriedPartialX_principalDynPressure, cos_two_pi_quarter, mul_zero]
  · rw [curriedPartialX_principalDynPressure, cos_two_pi_neg_quarter, mul_zero]

/-- Unique global maximum of `principalDynPressure` at `(1/4, 0)` on `periodicityBox` for
negative vorticity (`ω < 0`, `ĉ = ĉ_+ ≥ 0`). -/
theorem negVorticity_global_max_unique {δ ω γ₁ : ℝ} (hδ : 0 < δ) (hω : ω < 0)
    (hc : 0 ≤ nondimSpeedPlus δ ω)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedPlus δ ω) γ₁) :
    ∀ q ∈ periodicityBox,
      principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ q.1 q.2 ≤
        principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ (1 / 4) 0 ∧
      (principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ q.1 q.2 =
        principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ (1 / 4) 0 ↔ q = (1 / 4, 0)) := by
  have hγ := negVorticity_gamma_neg hδ hω hc hA
  exact (unique_extrema_of_vertical_profile hδ hγ hA
    (fun _ hy ↦ negVorticity_shear_pos_Ioc hω hc hy)
    (neg_mul_nonneg_of_pos_of_neg_of_nonneg hδ hγ hc)).1

/-- Unique global minimum of `principalDynPressure` at `(-1/4, 0)` on `periodicityBox` for
negative vorticity (`ω < 0`, `ĉ = ĉ_+ ≥ 0`). -/
theorem negVorticity_global_min_unique {δ ω γ₁ : ℝ} (hδ : 0 < δ) (hω : ω < 0)
    (hc : 0 ≤ nondimSpeedPlus δ ω)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedPlus δ ω) γ₁) :
    ∀ q ∈ periodicityBox,
      principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ (-1 / 4) 0 ≤
        principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ q.1 q.2 ∧
      (principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ q.1 q.2 =
        principalDynPressure δ ω (nondimSpeedPlus δ ω) γ₁ (-1 / 4) 0 ↔ q = (-1 / 4, 0)) := by
  have hγ := negVorticity_gamma_neg hδ hω hc hA
  exact (unique_extrema_of_vertical_profile hδ hγ hA
    (fun _ hy ↦ negVorticity_shear_pos_Ioc hω hc hy)
    (neg_mul_nonneg_of_pos_of_neg_of_nonneg hδ hγ hc)).2

end Papers.arxiv_2602_21077
