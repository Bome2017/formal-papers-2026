module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos Caravaca Gallego, Pini Gurfil, and Hector Rotstein, "Geometric Analysis of Doppler-Based
Navigation with Low Earth Orbit Satellites", arXiv:2609.11296 (v1),
https://arxiv.org/abs/2609.11296 (2026-09-10). Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_11296.SchurAnalysis

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Altitude Diversity and the Sensitivity--Decorrelation Tradeoff

Formalization of Section 6 of Carlos Caravaca Gallego, Pini Gurfil, and Hector Rotstein,
*Geometric Analysis of Doppler-Based Navigation with Low Earth Orbit Satellites*
(`arXiv:2609.11296v1`):

1. **Monotonicity of scaling parameters with orbital altitude**: strict decrease of both
   `posScale` (`γ`) and `clockScale` (`η`) as circular orbital radius `a_orb` increases above
   `R_E`.
2. **Zenith altitude degeneracy versus off-zenith sensitivity separation**: invariance of
   per-satellite sensitivity `c(1; β, χ) = -1` at zenith across all orbital altitudes and aspect
   angles versus strict separation across distinct circular LEO shells off zenith (under both
   common-reference normalization and per-satellite normalization), plus common-reference unit and
   satellite-count bound exceedance (`1 < |c_ref^j|`, `N < ∑ j, (c_ref^j)^2`).
3. **Lagrange identity for pairwise correlation and altitude-diversity decorrelation**: exact
   decomposition of `1 - r_{c,z}^2` over all satellite pairs `(j, k)`, showing `r_{c,z}^2 = 1` on
   any uniform single-shell constellation and `r_{c,z}^2 < 1` whenever two equal-elevation
   satellites above the horizon occupy distinct orbital altitudes.

## Main declarations

* `Papers.arxiv_2609_11296.posScale_lt_posScale_of_lt`,
  `Papers.arxiv_2609_11296.clockScale_lt_clockScale_of_lt`.
* `Papers.arxiv_2609_11296.zenith_altitude_degenerate`,
  `Papers.arxiv_2609_11296.zenith_ref_sensitivity_lt_of_lt`,
  `Papers.arxiv_2609_11296.abs_zenith_ref_sensitivity_gt_one_of_lt`,
  `Papers.arxiv_2609_11296.ref_sensitivity_lt_of_lt`,
  `Papers.arxiv_2609_11296.clockBiasSensitivity_horizon_lt_of_lt`,
  `Papers.arxiv_2609_11296.clockBiasSensitivityInPlane_lt_of_lt`,
  `Papers.arxiv_2609_11296.clockBiasSensitivityCrossTrack_lt_of_lt`,
  `Papers.arxiv_2609_11296.clockBiasSensitivity_offZenith_lt_of_lt`.
* `Constellation.abs_clockBiasColRef_gt_one_of_zenith`,
  `Constellation.card_lt_sum_sq_clockBiasColRef`,
  `Constellation.card_lt_sum_sq_clockBiasColRef_of_lt`,
  `Constellation.one_sub_velZClockBiasCorr_sq_eq`,
  `Constellation.velZClockBiasCorr_sq_eq_one_of_uniform`,
  `Constellation.velZClockBiasCorr_sq_lt_one_of_equal_elev_distinct_sensitivity`,
  `Constellation.velZClockBiasCorr_sq_lt_one_of_equal_elev_distinct_altitude`.

## Source correspondence

All references are to `main.tex` (`arXiv:2609.11296v1`):
* Section 6.1 (`\label{subsec:decorrelation_mech}`):
  `zenith_altitude_degenerate`, `clockBiasSensitivity_horizon_lt_of_lt`,
  `clockBiasSensitivityInPlane_lt_of_lt`, `clockBiasSensitivityCrossTrack_lt_of_lt`,
  `clockBiasSensitivity_offZenith_lt_of_lt`, `Constellation.one_sub_velZClockBiasCorr_sq_eq`,
  `Constellation.velZClockBiasCorr_sq_eq_one_of_uniform`,
  `Constellation.velZClockBiasCorr_sq_lt_one_of_equal_elev_distinct_sensitivity`,
  `Constellation.velZClockBiasCorr_sq_lt_one_of_equal_elev_distinct_altitude`.
* Section 6.2--6.3 (`\label{subsec:sd_tradeoff}`, `\label{subsec:implications}`, Table 1) and
  lines 380, 782:
  `posScale_lt_posScale_of_lt`, `clockScale_lt_clockScale_of_lt`,
  `zenith_ref_sensitivity_lt_of_lt`, `abs_zenith_ref_sensitivity_gt_one_of_lt`,
  `ref_sensitivity_lt_of_lt`, `Constellation.abs_clockBiasColRef_gt_one_of_zenith`,
  `Constellation.card_lt_sum_sq_clockBiasColRef`,
  `Constellation.card_lt_sum_sq_clockBiasColRef_of_lt`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2609_11296

/-! ### 1. Monotonicity of scaling parameters and altitude separation -/

/-- Strict decrease of the position scaling parameter `posScale μ a_orb R_E` as circular orbital
radius `a_orb` increases (`R_E < a₁ < a₂`). -/
theorem posScale_lt_posScale_of_lt {gravParam earthRadius a1 a2 : ℝ} (hμ : 0 < gravParam)
    (hRE : 0 < earthRadius) (h1 : earthRadius < a1) (h12 : a1 < a2) :
    posScale gravParam a2 earthRadius < posScale gravParam a1 earthRadius := by
  have ha1 : 0 < a1 := hRE.trans h1
  have ha2 : 0 < a2 := ha1.trans h12
  have h1_eq : posScale gravParam a1 earthRadius =
      Real.sqrt gravParam / ((a1 - earthRadius) * Real.sqrt a1) := by
    rw [posScale_def]
    have hsqrt_div :
        Real.sqrt (gravParam / a1 ^ 3) = Real.sqrt gravParam / (a1 * Real.sqrt a1) := by
      have hcube : a1 ^ 3 = a1 ^ 2 * a1 := by ring
      rw [Real.sqrt_div hμ.le, hcube, Real.sqrt_mul (sq_nonneg a1), Real.sqrt_sq ha1.le]
    rw [hsqrt_div]
    field_simp [ha1.ne', (sub_pos.mpr h1).ne', (Real.sqrt_pos.mpr ha1).ne']
  have h2_eq : posScale gravParam a2 earthRadius =
      Real.sqrt gravParam / ((a2 - earthRadius) * Real.sqrt a2) := by
    rw [posScale_def]
    have hsqrt_div :
        Real.sqrt (gravParam / a2 ^ 3) = Real.sqrt gravParam / (a2 * Real.sqrt a2) := by
      have hcube : a2 ^ 3 = a2 ^ 2 * a2 := by ring
      rw [Real.sqrt_div hμ.le, hcube, Real.sqrt_mul (sq_nonneg a2), Real.sqrt_sq ha2.le]
    rw [hsqrt_div]
    field_simp [ha2.ne', (sub_pos.mpr (h1.trans h12)).ne', (Real.sqrt_pos.mpr ha2).ne']
  rw [h1_eq, h2_eq]
  have hden_pos : 0 < (a1 - earthRadius) * Real.sqrt a1 :=
    mul_pos (sub_pos.mpr h1) (Real.sqrt_pos.mpr ha1)
  have hden_lt : (a1 - earthRadius) * Real.sqrt a1 < (a2 - earthRadius) * Real.sqrt a2 :=
    mul_lt_mul' (by linarith) (Real.sqrt_lt_sqrt ha1.le h12) (Real.sqrt_nonneg a1)
      (sub_pos.mpr (h1.trans h12))
  exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr hμ) hden_pos hden_lt

/-- Strict decrease of the clock-bias scaling parameter `clockScale μ a_orb R_E` as circular
orbital radius `a_orb` increases (`R_E < a₁ < a₂`). -/
theorem clockScale_lt_clockScale_of_lt {gravParam earthRadius a1 a2 : ℝ} (hμ : 0 < gravParam)
    (hRE : 0 < earthRadius) (h1 : earthRadius < a1) (h12 : a1 < a2) :
    clockScale gravParam a2 earthRadius < clockScale gravParam a1 earthRadius := by
  have ha1 : 0 < a1 := hRE.trans h1
  have ha2 : 0 < a2 := ha1.trans h12
  have h1_eq : clockScale gravParam a1 earthRadius =
      (gravParam * earthRadius) / ((a1 - earthRadius) * a1 ^ 2) := by
    rw [clockScale_def]
    field_simp [ha1.ne', (sub_pos.mpr h1).ne']
  have h2_eq : clockScale gravParam a2 earthRadius =
      (gravParam * earthRadius) / ((a2 - earthRadius) * a2 ^ 2) := by
    rw [clockScale_def]
    field_simp [ha2.ne', (sub_pos.mpr (h1.trans h12)).ne']
  rw [h1_eq, h2_eq]
  have hden_pos : 0 < (a1 - earthRadius) * a1 ^ 2 :=
    mul_pos (sub_pos.mpr h1) (sq_pos_of_pos ha1)
  have hsq_lt : a1 ^ 2 < a2 ^ 2 := by nlinarith
  have hden_lt : (a1 - earthRadius) * a1 ^ 2 < (a2 - earthRadius) * a2 ^ 2 :=
    mul_lt_mul' (by linarith) hsq_lt (sq_nonneg a1) (sub_pos.mpr (h1.trans h12))
  exact div_lt_div_of_pos_left (mul_pos hμ hRE) hden_pos hden_lt

/-- **Zenith Altitude Degeneracy**:
At zenith (`z = 1`), the per-satellite clock-bias sensitivity equals `-1` independently of circular
orbital radius `a_orb > R_E` and aspect angle `χ`. -/
theorem zenith_altitude_degenerate {earthRadius a1 a2 : ℝ} (hRE : 0 < earthRadius)
    (h1 : earthRadius < a1) (h2 : earthRadius < a2) (chi1 chi2 : ℝ) :
    clockBiasSensitivity 1 (earthRadius / a1) chi1 =
      clockBiasSensitivity 1 (earthRadius / a2) chi2 := by
  have ha1 : 0 < a1 := hRE.trans h1
  have ha2 : 0 < a2 := hRE.trans h2
  rw [clockBiasSensitivity_zenith ((div_lt_one ha1).mpr h1) chi1,
    clockBiasSensitivity_zenith ((div_lt_one ha2).mpr h2) chi2]

/-- Under common reference normalization `etaRef > 0`, a zenith satellite at lower circular orbital
radius `a₁ < a₂` carries strictly larger sensitivity magnitude than a zenith satellite at higher
orbital radius `a₂`. -/
theorem zenith_ref_sensitivity_lt_of_lt {gravParam etaRef earthRadius a1 a2 : ℝ}
    (hμ : 0 < gravParam) (hEta : 0 < etaRef) (hRE : 0 < earthRadius)
    (h1 : earthRadius < a1) (h12 : a1 < a2) (chi1 chi2 : ℝ) :
    (clockScale gravParam a1 earthRadius / etaRef) *
        clockBiasSensitivity 1 (earthRadius / a1) chi1 <
      (clockScale gravParam a2 earthRadius / etaRef) *
        clockBiasSensitivity 1 (earthRadius / a2) chi2 := by
  have ha1 : 0 < a1 := hRE.trans h1
  have ha2 : 0 < a2 := ha1.trans h12
  rw [clockBiasSensitivity_zenith ((div_lt_one ha1).mpr h1) chi1,
    clockBiasSensitivity_zenith ((div_lt_one ha2).mpr (h1.trans h12)) chi2,
    mul_neg_one, mul_neg_one, neg_lt_neg_iff]
  have hlt : clockScale gravParam a2 earthRadius < clockScale gravParam a1 earthRadius :=
    clockScale_lt_clockScale_of_lt hμ hRE h1 h12
  exact div_lt_div_of_pos_right hlt hEta

/-- **Common-Reference Unit-Bound Exceedance (`main.tex:380, 782`)**:
Under a common reference scale `eta_ref = clockScale μ a_ref R_E` at a strictly higher reference
altitude (`R_E < a_low < a_ref`), a zenith satellite at `a_low` attains rescaled sensitivity
magnitude strictly exceeding unity: `1 < |(η_low / η_ref) * c(1; R_E / a_low, χ)|`. -/
theorem abs_zenith_ref_sensitivity_gt_one_of_lt {gravParam earthRadius aLow aRef : ℝ}
    (hμ : 0 < gravParam) (hRE : 0 < earthRadius) (h1 : earthRadius < aLow) (h12 : aLow < aRef)
    (chi : ℝ) :
    1 < |(clockScale gravParam aLow earthRadius / clockScale gravParam aRef earthRadius) *
        clockBiasSensitivity 1 (earthRadius / aLow) chi| := by
  have haLow : 0 < aLow := hRE.trans h1
  have hEtaPos : 0 < clockScale gravParam aRef earthRadius :=
    clockScale_pos hμ hRE (h1.trans h12)
  have hlt : clockScale gravParam aRef earthRadius < clockScale gravParam aLow earthRadius :=
    clockScale_lt_clockScale_of_lt hμ hRE h1 h12
  have hratio : 1 < clockScale gravParam aLow earthRadius / clockScale gravParam aRef earthRadius :=
    (one_lt_div hEtaPos).mpr hlt
  rw [clockBiasSensitivity_zenith ((div_lt_one haLow).mpr h1) chi, mul_neg_one, abs_neg,
    abs_of_pos (one_pos.trans hratio)]
  exact hratio

private theorem normSlantRange_lt_of_lt {z beta1 beta2 : ℝ} (hz0 : 0 ≤ z)
    (hβ2 : 0 < beta2) (h12 : beta2 < beta1) (hβ1 : beta1 < 1) :
    normSlantRange z beta1 < normSlantRange z beta2 := by
  have hκ1_pos : 0 < normSlantRange z beta1 := normSlantRange_pos z (hβ2.trans h12) hβ1
  have hκ2_pos : 0 < normSlantRange z beta2 := normSlantRange_pos z hβ2 (h12.trans hβ1)
  have hid1 := normSlantRange_sq_identity z (by nlinarith : beta1 ^ 2 ≤ 1)
  have hid2 := normSlantRange_sq_identity z (by nlinarith : beta2 ^ 2 ≤ 1)
  by_contra hle
  push Not at hle
  have hsq_lt : beta2 ^ 2 < beta1 ^ 2 := by nlinarith
  have hκ_sq : normSlantRange z beta2 ^ 2 ≤ normSlantRange z beta1 ^ 2 := by nlinarith
  have hcross : 2 * beta2 * z * normSlantRange z beta2 ≤
      2 * beta1 * z * normSlantRange z beta1 :=
    mul_le_mul (by nlinarith) hle hκ2_pos.le
      (mul_nonneg (mul_nonneg (by positivity) (hβ2.trans h12).le) hz0)
  linarith

/-- **Common-Reference Altitude Separation**:
Under common reference normalization `etaRef > 0`, for any satellite not simultaneously at the
horizon and in-plane (`0 < z ∨ Real.sin chi ≠ 0`), a lower circular orbital radius `a₁ < a₂`
(`R_E < a₁ < a₂`) produces a strictly more negative common-reference sensitivity:
`(η(μ, a₁, R_E) / η_ref) * c(z; R_E / a₁, χ) < (η(μ, a₂, R_E) / η_ref) * c(z; R_E / a₂, χ)`.
-/
theorem ref_sensitivity_lt_of_lt {gravParam etaRef earthRadius a1 a2 z chi : ℝ}
    (hμ : 0 < gravParam) (hEta : 0 < etaRef) (hRE : 0 < earthRadius)
    (h1 : earthRadius < a1) (h12 : a1 < a2) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hoff : 0 < z ∨ Real.sin chi ≠ 0) :
    (clockScale gravParam a1 earthRadius / etaRef) *
        clockBiasSensitivity z (earthRadius / a1) chi <
      (clockScale gravParam a2 earthRadius / etaRef) *
        clockBiasSensitivity z (earthRadius / a2) chi := by
  have ha1 : 0 < a1 := hRE.trans h1
  have ha2 : 0 < a2 := ha1.trans h12
  set β1 : ℝ := earthRadius / a1
  set β2 : ℝ := earthRadius / a2
  have hβ2_pos : 0 < β2 := div_pos hRE ha2
  have hβ1_pos : 0 < β1 := div_pos hRE ha1
  have hβ12 : β2 < β1 := div_lt_div_of_pos_left hRE ha1 h12
  have hβ1_lt : β1 < 1 := (div_lt_one ha1).mpr h1
  have hβ2_lt : β2 < 1 := hβ12.trans hβ1_lt
  set κ1 : ℝ := normSlantRange z β1
  set κ2 : ℝ := normSlantRange z β2
  have hκ1_pos : 0 < κ1 := normSlantRange_pos z hβ1_pos hβ1_lt
  have hκ2_pos : 0 < κ2 := normSlantRange_pos z hβ2_pos hβ2_lt
  have hκ_lt : κ1 < κ2 := normSlantRange_lt_of_lt hz0 hβ2_pos hβ12 hβ1_lt
  set A : ℝ := z ^ 2 + (1 - z ^ 2) * Real.sin chi ^ 2
  have hA_nonneg : 0 ≤ A := by
    have h1z : 0 ≤ 1 - z ^ 2 := by nlinarith
    positivity
  have hrew : ∀ (a : ℝ) (ha : 0 < a) (hβ_lt : earthRadius / a < 1),
      (clockScale gravParam a earthRadius / etaRef) *
          clockBiasSensitivity z (earthRadius / a) chi =
        -(gravParam / (etaRef * earthRadius ^ 2)) *
          ((earthRadius / a) ^ 3 * z +
            (earthRadius / a) ^ 4 * A / normSlantRange z (earthRadius / a)) := by
    intro a ha hβ_lt
    have hβp : 0 < earthRadius / a := div_pos hRE ha
    have hκp : 0 < normSlantRange z (earthRadius / a) := normSlantRange_pos z hβp hβ_lt
    have haRE : a - earthRadius ≠ 0 := sub_ne_zero.mpr ((div_lt_one ha).mp hβ_lt).ne'
    rw [clockScale_def, clockBiasSensitivity_def]
    field_simp [hμ.ne', hEta.ne', hRE.ne', ha.ne', hβp.ne', haRE, hκp.ne']
    ring
  rw [hrew a1 ha1 hβ1_lt, hrew a2 ha2 hβ2_lt]
  have hpow3_lt : β2 ^ 3 < β1 ^ 3 := pow_lt_pow_left₀ hβ12 hβ2_pos.le (by norm_num)
  have hpow4_lt : β2 ^ 4 < β1 ^ 4 := pow_lt_pow_left₀ hβ12 hβ2_pos.le (by norm_num)
  have hsum_lt : β2 ^ 3 * z + β2 ^ 4 * A / κ2 < β1 ^ 3 * z + β1 ^ 4 * A / κ1 := by
    rcases hoff with hz_pos | hsin
    · have ht1 : β2 ^ 3 * z < β1 ^ 3 * z := mul_lt_mul_of_pos_right hpow3_lt hz_pos
      have ht2 : β2 ^ 4 * A / κ2 ≤ β1 ^ 4 * A / κ1 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hpow4_lt.le hA_nonneg)
          hκ1_pos hκ_lt.le
      linarith
    · have ht1 : β2 ^ 3 * z ≤ β1 ^ 3 * z := mul_le_mul_of_nonneg_right hpow3_lt.le hz0
      have hA_pos : 0 < A := by
        rcases eq_or_lt_of_le hz1 with rfl | hzlt
        · norm_num [A]
        · have h2 : 0 < (1 - z ^ 2) * Real.sin chi ^ 2 :=
            mul_pos (by nlinarith) (sq_pos_of_ne_zero hsin)
          linarith [sq_nonneg z]
      have ht2_a : β2 ^ 4 * A / κ2 < β1 ^ 4 * A / κ2 :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hpow4_lt hA_pos) hκ2_pos
      have ht2_b : β1 ^ 4 * A / κ2 ≤ β1 ^ 4 * A / κ1 :=
        div_le_div_of_nonneg_left (by positivity) hκ1_pos hκ_lt.le
      linarith
  have hpref_pos : 0 < gravParam / (etaRef * earthRadius ^ 2) := by positivity
  rw [neg_mul, neg_mul, neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_left hsum_lt hpref_pos

/-- **Off-Zenith Altitude Separation (Horizon Off-Plane Case)**:
At the horizon (`z = 0`), for any off-plane aspect angle (`Real.sin χ ≠ 0`), two distinct orbital
altitudes in the operational LEO regime (`3 / 4 ≤ β₂ < β₁ < 1`) produce strictly different
per-satellite clock-bias sensitivities (`c(0; β₂, χ) < c(0; β₁, χ)`). -/
theorem clockBiasSensitivity_horizon_lt_of_lt {beta1 beta2 chi : ℝ} (h34 : 3 / 4 ≤ beta2)
    (h12 : beta2 < beta1) (h1 : beta1 < 1) (hsin : Real.sin chi ≠ 0) :
    clockBiasSensitivity 0 beta2 chi < clockBiasSensitivity 0 beta1 chi := by
  have hβ2_pos : 0 < beta2 := by linarith
  have hβ1_pos : 0 < beta1 := hβ2_pos.trans h12
  rw [(clockBiasSensitivity_horizon hβ1_pos h1 chi).1,
    (clockBiasSensitivity_horizon hβ2_pos (h12.trans h1) chi).1,
    normSlantRange_horizon, normSlantRange_horizon]
  have hs1 : 0 < Real.sqrt (1 - beta1 ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hs2 : 0 < Real.sqrt (1 - beta2 ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hsin_pos : 0 < Real.sin chi ^ 2 := sq_pos_of_ne_zero hsin
  have hfrac_lt :
      ((1 - beta1) * beta1) / Real.sqrt (1 - beta1 ^ 2) <
        ((1 - beta2) * beta2) / Real.sqrt (1 - beta2 ^ 2) := by
    rw [div_lt_div_iff₀ hs1 hs2]
    have hnum1 : 0 ≤ (1 - beta1) * beta1 := mul_nonneg (sub_nonneg.mpr h1.le) hβ1_pos.le
    have hnum2 : 0 ≤ (1 - beta2) * beta2 :=
      mul_nonneg (sub_nonneg.mpr (h12.trans h1).le) hβ2_pos.le
    have hsq :
        ((1 - beta1) * beta1 * Real.sqrt (1 - beta2 ^ 2)) ^ 2 <
          ((1 - beta2) * beta2 * Real.sqrt (1 - beta1 ^ 2)) ^ 2 := by
      have hs2_sq : Real.sqrt (1 - beta2 ^ 2) ^ 2 = 1 - beta2 ^ 2 :=
        Real.sq_sqrt (by nlinarith)
      have hs1_sq : Real.sqrt (1 - beta1 ^ 2) ^ 2 = 1 - beta1 ^ 2 :=
        Real.sq_sqrt (by nlinarith)
      simp_rw [mul_pow, hs2_sq, hs1_sq]
      have hpos_brack :
          0 < beta1 * (beta1 + beta1 * beta2 - 1) + beta2 * (beta2 + beta1 * beta2 - 1) := by
        have hb1b2 : 9 / 16 < beta1 * beta2 := by nlinarith
        have ht1 : 0 < beta1 + beta1 * beta2 - 1 := by linarith
        have ht2 : 0 < beta2 + beta1 * beta2 - 1 := by linarith
        exact add_pos (mul_pos hβ1_pos ht1) (mul_pos hβ2_pos ht2)
      have hexact :
          (1 - beta2) ^ 2 * beta2 ^ 2 * (1 - beta1 ^ 2) -
            (1 - beta1) ^ 2 * beta1 ^ 2 * (1 - beta2 ^ 2) =
          (1 - beta1) * (1 - beta2) * (beta1 - beta2) *
            (beta1 * (beta1 + beta1 * beta2 - 1) + beta2 * (beta2 + beta1 * beta2 - 1)) := by
        ring
      rw [← sub_pos, hexact]
      exact mul_pos (mul_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr (h12.trans h1)))
        (sub_pos.mpr h12)) hpos_brack
    nlinarith [mul_nonneg hnum1 hs2.le, mul_nonneg hnum2 hs1.le]
  have hprod :
      (((1 - beta1) * beta1) / Real.sqrt (1 - beta1 ^ 2)) * Real.sin chi ^ 2 <
        (((1 - beta2) * beta2) / Real.sqrt (1 - beta2 ^ 2)) * Real.sin chi ^ 2 :=
    mul_lt_mul_of_pos_right hfrac_lt hsin_pos
  calc
    -((1 - beta2) * beta2 * Real.sin chi ^ 2) / Real.sqrt (1 - beta2 ^ 2)
      = -((((1 - beta2) * beta2) / Real.sqrt (1 - beta2 ^ 2)) * Real.sin chi ^ 2) := by ring
    _ < -((((1 - beta1) * beta1) / Real.sqrt (1 - beta1 ^ 2)) * Real.sin chi ^ 2) :=
        neg_lt_neg hprod
    _ = -((1 - beta1) * beta1 * Real.sin chi ^ 2) / Real.sqrt (1 - beta1 ^ 2) := by ring

private theorem clockBiasSensitivityInPlane_eq_neg_div (z : ℝ) {beta : ℝ}
    (hβ0 : 0 < beta) (hβ1 : beta < 1) :
    clockBiasSensitivityInPlane z beta =
      -(z * Real.sqrt (beta ^ 2 * z ^ 2 + (1 - beta ^ 2)) *
        (Real.sqrt (beta ^ 2 * z ^ 2 + (1 - beta ^ 2)) + beta * z) / (1 + beta)) := by
  set s : ℝ := Real.sqrt (beta ^ 2 * z ^ 2 + (1 - beta ^ 2))
  have hs_sq : s ^ 2 = beta ^ 2 * z ^ 2 + (1 - beta ^ 2) :=
    Real.sq_sqrt (by nlinarith [sq_nonneg z])
  have hκne : s - beta * z ≠ 0 := by
    rw [← normSlantRange_def z beta]
    exact (normSlantRange_pos z hβ0 hβ1).ne'
  have h1β : 1 - beta ≠ 0 := (sub_pos.mpr hβ1).ne'
  have h1pβ : 1 + beta ≠ 0 := by linarith
  rw [clockBiasSensitivityInPlane_def, normSlantRange_def]
  change -((1 - beta) * z * (beta * z + (s - beta * z)) / (s - beta * z)) =
    -(z * s * (s + beta * z) / (1 + beta))
  field_simp [h1β, h1pβ, hκne]
  rw [neg_inj]
  linear_combination -z * s * hs_sq

private theorem clockBiasSensitivityCrossTrack_eq_neg_div (z : ℝ) {beta : ℝ}
    (hβ0 : 0 < beta) (hβ1 : beta < 1) :
    clockBiasSensitivityCrossTrack z beta =
      -((z + beta * Real.sqrt (beta ^ 2 * z ^ 2 + (1 - beta ^ 2))) / (1 + beta)) := by
  set s : ℝ := Real.sqrt (beta ^ 2 * z ^ 2 + (1 - beta ^ 2))
  have hs_sq : s ^ 2 = beta ^ 2 * z ^ 2 + (1 - beta ^ 2) :=
    Real.sq_sqrt (by nlinarith [sq_nonneg z])
  have hκne : s - beta * z ≠ 0 := by
    rw [← normSlantRange_def z beta]
    exact (normSlantRange_pos z hβ0 hβ1).ne'
  have h1β : 1 - beta ≠ 0 := (sub_pos.mpr hβ1).ne'
  have h1pβ : 1 + beta ≠ 0 := by linarith
  rw [clockBiasSensitivityCrossTrack_def, normSlantRange_def]
  change -((1 - beta) * (z * (s - beta * z) + beta) / (s - beta * z)) =
    -((z + beta * s) / (1 + beta))
  field_simp [h1β, h1pβ, hκne]
  rw [neg_inj]
  linear_combination -beta * hs_sq

/-- **Off-Zenith Altitude Separation (In-Plane Envelope)**:
For every strictly off-zenith, above-horizon elevation `z ∈ (0, 1)` and distinct circular orbital
altitude ratios `0 < β₂ < β₁ < 1`, `c_ip(z; β₂) < c_ip(z; β₁)`. -/
theorem clockBiasSensitivityInPlane_lt_of_lt {z beta1 beta2 : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hβ2 : 0 < beta2) (h12 : beta2 < beta1) (hβ1 : beta1 < 1) :
    clockBiasSensitivityInPlane z beta2 < clockBiasSensitivityInPlane z beta1 := by
  have hβ1_pos : 0 < beta1 := hβ2.trans h12
  have hβ2_lt : beta2 < 1 := h12.trans hβ1
  rw [clockBiasSensitivityInPlane_eq_neg_div z hβ2 hβ2_lt,
    clockBiasSensitivityInPlane_eq_neg_div z hβ1_pos hβ1, neg_lt_neg_iff]
  set s1 : ℝ := Real.sqrt (beta1 ^ 2 * z ^ 2 + (1 - beta1 ^ 2))
  set s2 : ℝ := Real.sqrt (beta2 ^ 2 * z ^ 2 + (1 - beta2 ^ 2))
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg z])
  have h1z : 0 < 1 - z ^ 2 := by nlinarith
  have hb_sq : 0 < beta1 ^ 2 - beta2 ^ 2 := by nlinarith
  have h1b : 0 < 1 - beta1 ^ 2 := by nlinarith
  have hs_lt : s1 < s2 := Real.sqrt_lt_sqrt (by nlinarith [sq_nonneg z])
    (by nlinarith [mul_pos hb_sq h1z])
  have hz_lt_s1 : z < s1 := by
    rw [← Real.sqrt_sq hz0.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg z) (by nlinarith [mul_pos h1b h1z])
  have h1p1 : 0 < 1 + beta1 := by linarith
  have h1p2 : 0 < 1 + beta2 := by linarith
  have hlin : (s1 + beta1 * z) * (1 + beta2) < (s2 + beta2 * z) * (1 + beta1) := by
    have hdiff :
        (s2 + beta2 * z) * (1 + beta1) - (s1 + beta1 * z) * (1 + beta2) =
          (1 + beta1) * (s2 - s1) + (beta1 - beta2) * (s1 - z) := by
      ring
    nlinarith [mul_pos h1p1 (sub_pos.mpr hs_lt), mul_pos (sub_pos.mpr h12) (sub_pos.mpr hz_lt_s1)]
  have hprod : s1 * (s1 + beta1 * z) * (1 + beta2) < s2 * (s2 + beta2 * z) * (1 + beta1) := by
    have h1 : 0 < s1 + beta1 * z := by nlinarith
    calc
      s1 * (s1 + beta1 * z) * (1 + beta2)
        = s1 * ((s1 + beta1 * z) * (1 + beta2)) := by ring
      _ < s1 * ((s2 + beta2 * z) * (1 + beta1)) := mul_lt_mul_of_pos_left hlin hs1_pos
      _ < s2 * ((s2 + beta2 * z) * (1 + beta1)) :=
          mul_lt_mul_of_pos_right hs_lt (by nlinarith)
      _ = s2 * (s2 + beta2 * z) * (1 + beta1) := by ring
  have hdiv : s1 * (s1 + beta1 * z) / (1 + beta1) < s2 * (s2 + beta2 * z) / (1 + beta2) := by
    rw [div_lt_div_iff₀ h1p1 h1p2]
    exact hprod
  have hmul := mul_lt_mul_of_pos_left hdiv hz0
  simpa only [mul_div_assoc, mul_assoc] using hmul

/-- **Off-Zenith Altitude Separation (Cross-Track Envelope)**:
For every off-zenith elevation `z ∈ [0, 1)` and distinct circular orbital altitude ratios in the
operational LEO regime (`3 / 4 ≤ β₂ < β₁ < 1`), `c_xt(z; β₂) < c_xt(z; β₁)`. -/
theorem clockBiasSensitivityCrossTrack_lt_of_lt {z beta1 beta2 : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (h34 : 3 / 4 ≤ beta2) (h12 : beta2 < beta1) (hβ1 : beta1 < 1) :
    clockBiasSensitivityCrossTrack z beta2 < clockBiasSensitivityCrossTrack z beta1 := by
  have hβ2_pos : 0 < beta2 := by linarith
  have hβ1_pos : 0 < beta1 := hβ2_pos.trans h12
  have hβ2_lt : beta2 < 1 := h12.trans hβ1
  rw [clockBiasSensitivityCrossTrack_eq_neg_div z hβ2_pos hβ2_lt,
    clockBiasSensitivityCrossTrack_eq_neg_div z hβ1_pos hβ1, neg_lt_neg_iff]
  set s1 : ℝ := Real.sqrt (beta1 ^ 2 * z ^ 2 + (1 - beta1 ^ 2))
  set s2 : ℝ := Real.sqrt (beta2 ^ 2 * z ^ 2 + (1 - beta2 ^ 2))
  have hs1_sq : s1 ^ 2 = beta1 ^ 2 * z ^ 2 + (1 - beta1 ^ 2) :=
    Real.sq_sqrt (by nlinarith [sq_nonneg z])
  have hs2_sq : s2 ^ 2 = beta2 ^ 2 * z ^ 2 + (1 - beta2 ^ 2) :=
    Real.sq_sqrt (by nlinarith [sq_nonneg z])
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg z])
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg z])
  have h1z_nn : 0 ≤ 1 - z ^ 2 := by nlinarith
  have hs2_le_one : s2 ≤ 1 :=
    Real.sqrt_le_one.mpr (by nlinarith [mul_nonneg (sq_nonneg beta2) h1z_nn])
  have h1mβ1_lt : 1 - beta1 < (2 / 5 : ℝ) * s1 := by
    have hsq_gap : 0 < ((2 / 5 : ℝ) * s1) ^ 2 - (1 - beta1) ^ 2 := by
      have hid :
          ((2 / 5 : ℝ) * s1) ^ 2 - (1 - beta1) ^ 2 =
            (4 / 25 : ℝ) * beta1 ^ 2 * z ^ 2 +
              (1 - beta1) * ((29 * beta1 - 21) / 25) := by
        linear_combination (4 / 25 : ℝ) * hs1_sq
      have ht1 : 0 ≤ (4 / 25 : ℝ) * beta1 ^ 2 * z ^ 2 := by positivity
      have ht2 : 0 < (1 - beta1) * ((29 * beta1 - 21) / 25) :=
        mul_pos (sub_pos.mpr hβ1) (by linarith)
      linarith
    have hsum_pos : 0 < (2 / 5 : ℝ) * s1 + (1 - beta1) := by linarith [sub_pos.mpr hβ1]
    nlinarith [mul_pos hsq_gap (inv_pos.mpr hsum_pos)]
  have hcore : (1 - beta1 ^ 2) * (s2 + s1) <
      beta2 * (1 + beta1) * (beta1 + beta2) * (s1 + z) := by
    have hstep1 : (1 - beta1) * (s2 + s1) < beta2 * (beta1 + beta2) * (s1 + z) := by
      have ha : (1 - beta1) * s2 < (2 / 5 : ℝ) * s1 := by nlinarith
      have hb : (1 - beta1) * s1 < (1 / 4 : ℝ) * s1 := by nlinarith
      have hc : (13 / 20 : ℝ) * s1 < beta2 * (beta1 + beta2) * s1 :=
        mul_lt_mul_of_pos_right (by nlinarith) hs1_pos
      have hd : beta2 * (beta1 + beta2) * s1 ≤ beta2 * (beta1 + beta2) * (s1 + z) := by nlinarith
      linarith
    have h1p1 : 0 < 1 + beta1 := by linarith
    have hmul := mul_lt_mul_of_pos_left hstep1 h1p1
    have hL : (1 + beta1) * ((1 - beta1) * (s2 + s1)) = (1 - beta1 ^ 2) * (s2 + s1) := by ring
    have hR : (1 + beta1) * (beta2 * (beta1 + beta2) * (s1 + z)) =
        beta2 * (1 + beta1) * (beta1 + beta2) * (s1 + z) := by ring
    linarith
  have hden_pos : 0 < (s1 + z) * (s2 + s1) := mul_pos (by linarith) (by linarith)
  have hprod_pos :
      0 < ((z + beta2 * s2) * (1 + beta1) - (z + beta1 * s1) * (1 + beta2)) *
        ((s1 + z) * (s2 + s1)) := by
    have hid :
        ((z + beta2 * s2) * (1 + beta1) - (z + beta1 * s1) * (1 + beta2)) *
            ((s1 + z) * (s2 + s1)) =
          (beta1 - beta2) * (1 - z ^ 2) *
            (beta2 * (1 + beta1) * (beta1 + beta2) * (s1 + z) -
              (1 - beta1 ^ 2) * (s2 + s1)) := by
      linear_combination beta2 * (1 + beta1) * (s1 + z) * hs2_sq -
        (beta2 * (1 + beta1) * (s1 + z) + (beta1 - beta2) * (s2 + s1)) * hs1_sq
    rw [hid]
    exact mul_pos (mul_pos (sub_pos.mpr h12) (by nlinarith)) (sub_pos.mpr hcore)
  have hnum_lt : (z + beta1 * s1) * (1 + beta2) < (z + beta2 * s2) * (1 + beta1) := by
    nlinarith
  rw [div_lt_div_iff₀ (by linarith : 0 < 1 + beta1) (by linarith : 0 < 1 + beta2)]
  exact hnum_lt

/-- **Off-Zenith Altitude Separation (General Aspect Angle)**:
For every strictly off-zenith elevation `z ∈ [0, 1)` not simultaneously at the horizon and in-plane
(`0 < z ∨ Real.sin chi ≠ 0`), and every pair of distinct circular LEO altitude ratios in the
operational regime (`3 / 4 ≤ β₂ < β₁ < 1`), per-satellite clock-bias sensitivity strictly separates
across shells: `c(z; β₂, χ) < c(z; β₁, χ)`. -/
theorem clockBiasSensitivity_offZenith_lt_of_lt {z beta1 beta2 chi : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z < 1) (h34 : 3 / 4 ≤ beta2) (h12 : beta2 < beta1) (hβ1 : beta1 < 1)
    (hoff : 0 < z ∨ Real.sin chi ≠ 0) :
    clockBiasSensitivity z beta2 chi < clockBiasSensitivity z beta1 chi := by
  have hβ2_pos : 0 < beta2 := by linarith
  have hβ1_pos : 0 < beta1 := hβ2_pos.trans h12
  have hdecomp : ∀ (beta : ℝ),
      clockBiasSensitivity z beta chi =
        Real.cos chi ^ 2 * clockBiasSensitivityInPlane z beta +
          Real.sin chi ^ 2 * clockBiasSensitivityCrossTrack z beta := fun beta ↦ by
    have hsc : Real.sin chi ^ 2 + Real.cos chi ^ 2 = 1 := Real.sin_sq_add_cos_sq chi
    have h1 := clockBiasSensitivity_eq_inPlane_sub z beta chi
    have h2 := clockBiasSensitivity_eq_crossTrack_add z beta chi
    linear_combination Real.cos chi ^ 2 * h1 + Real.sin chi ^ 2 * h2 -
      clockBiasSensitivity z beta chi * hsc
  rw [hdecomp beta2, hdecomp beta1]
  have hxt : clockBiasSensitivityCrossTrack z beta2 < clockBiasSensitivityCrossTrack z beta1 :=
    clockBiasSensitivityCrossTrack_lt_of_lt hz0 hz1 h34 h12 hβ1
  have hip : clockBiasSensitivityInPlane z beta2 ≤ clockBiasSensitivityInPlane z beta1 := by
    rcases eq_or_lt_of_le hz0 with rfl | hz_pos
    · simp [clockBiasSensitivityInPlane_def]
    · exact (clockBiasSensitivityInPlane_lt_of_lt hz_pos hz1 hβ2_pos h12 hβ1).le
  have hcos_le : Real.cos chi ^ 2 * clockBiasSensitivityInPlane z beta2 ≤
      Real.cos chi ^ 2 * clockBiasSensitivityInPlane z beta1 :=
    mul_le_mul_of_nonneg_left hip (sq_nonneg _)
  rcases hoff with hz_pos | hsin
  · have hip_lt : clockBiasSensitivityInPlane z beta2 < clockBiasSensitivityInPlane z beta1 :=
      clockBiasSensitivityInPlane_lt_of_lt hz_pos hz1 hβ2_pos h12 hβ1
    have hsc : Real.sin chi ^ 2 + Real.cos chi ^ 2 = 1 := Real.sin_sq_add_cos_sq chi
    rcases eq_or_lt_of_le (sq_nonneg (Real.sin chi)) with hsin0 | hsin_pos
    · have hcos1 : Real.cos chi ^ 2 = 1 := by linarith
      rw [← hsin0, hcos1]
      linarith
    · have hsin_lt : Real.sin chi ^ 2 * clockBiasSensitivityCrossTrack z beta2 <
          Real.sin chi ^ 2 * clockBiasSensitivityCrossTrack z beta1 :=
        mul_lt_mul_of_pos_left hxt hsin_pos
      linarith
  · have hsin_pos : 0 < Real.sin chi ^ 2 := sq_pos_of_ne_zero hsin
    have hsin_lt : Real.sin chi ^ 2 * clockBiasSensitivityCrossTrack z beta2 <
        Real.sin chi ^ 2 * clockBiasSensitivityCrossTrack z beta1 :=
      mul_lt_mul_of_pos_left hxt hsin_pos
    linarith

/-! ### 2. Common-reference exceedance, Lagrange identity, and altitude-diversity decorrelation -/

namespace Constellation

/-- Under common-reference normalization `0 < etaRef < clockScale μ a_orb^j R_E`, any zenith
satellite (`C.elevSin j = 1`) has common-reference clock-bias sensitivity strictly exceeding unity:
`1 < |C.clockBiasColRef gravParam etaRef j|`. -/
theorem abs_clockBiasColRef_gt_one_of_zenith {N : ℕ} (C : Constellation N)
    {gravParam etaRef : ℝ} (hEta : 0 < etaRef) {j : Fin N} (hz : C.elevSin j = 1)
    (hScale : etaRef < clockScale gravParam (C.orbitalRadius j) C.earthRadius) :
    1 < |C.clockBiasColRef gravParam etaRef j| := by
  rw [C.clockBiasColRef_def, C.clockBiasCol_def, hz,
    clockBiasSensitivity_zenith (C.beta_mem_Ioo j).2 (C.aspectAngle j), mul_neg_one, abs_neg]
  have hgt : 1 < clockScale gravParam (C.orbitalRadius j) C.earthRadius / etaRef :=
    (one_lt_div hEta).mpr hScale
  rw [abs_of_pos (one_pos.trans hgt)]
  exact hgt

/-- **Common-Reference Aggregate Exceedance (`main.tex:380`)**:
For any nonempty zenith constellation (`[NeZero N]`, `∀ j, C.elevSin j = 1`) normalized by a
common reference scale `0 < etaRef < clockScale μ (C.orbitalRadius j) R_E`, the aggregate squared
clock-bias sensitivity strictly exceeds the satellite count:
`(N : ℝ) < ∑ j : Fin N, C.clockBiasColRef gravParam etaRef j ^ 2`. -/
theorem card_lt_sum_sq_clockBiasColRef {N : ℕ} [NeZero N] (C : Constellation N)
    {gravParam etaRef : ℝ} (hEta : 0 < etaRef)
    (hz : ∀ j : Fin N, C.elevSin j = 1)
    (hScale : ∀ j : Fin N, etaRef < clockScale gravParam (C.orbitalRadius j) C.earthRadius) :
    (N : ℝ) < ∑ j : Fin N, C.clockBiasColRef gravParam etaRef j ^ 2 := by
  have hterm : ∀ j : Fin N, (1 : ℝ) < C.clockBiasColRef gravParam etaRef j ^ 2 := fun j ↦ by
    have habs : 1 < |C.clockBiasColRef gravParam etaRef j| :=
      C.abs_clockBiasColRef_gt_one_of_zenith hEta (hz j) (hScale j)
    rw [← sq_abs]
    nlinarith [abs_nonneg (C.clockBiasColRef gravParam etaRef j)]
  have hsum : ∑ _j : Fin N, (1 : ℝ) < ∑ j : Fin N, C.clockBiasColRef gravParam etaRef j ^ 2 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hterm j
  simpa using hsum

/-- **Common-Reference Aggregate Exceedance Below Reference Shell**:
For any nonempty zenith constellation whose satellites all orbit strictly below a common reference
orbital radius `aRef` (`C.orbitalRadius j < aRef`), the common-reference total sensitivity
strictly exceeds `N` under `etaRef = clockScale gravParam aRef C.earthRadius`. -/
theorem card_lt_sum_sq_clockBiasColRef_of_lt {N : ℕ} [NeZero N] (C : Constellation N)
    {gravParam aRef : ℝ} (hμ : 0 < gravParam) (hz : ∀ j : Fin N, C.elevSin j = 1)
    (hAlt : ∀ j : Fin N, C.orbitalRadius j < aRef) :
    (N : ℝ) < ∑ j : Fin N,
      C.clockBiasColRef gravParam (clockScale gravParam aRef C.earthRadius) j ^ 2 := by
  have j0 : Fin N := 0
  have hRefGt : C.earthRadius < aRef := (C.earthRadius_lt_orbitalRadius j0).trans (hAlt j0)
  have hEta : 0 < clockScale gravParam aRef C.earthRadius :=
    clockScale_pos hμ C.earthRadius_pos hRefGt
  refine C.card_lt_sum_sq_clockBiasColRef hEta hz fun j ↦ ?_
  exact clockScale_lt_clockScale_of_lt hμ C.earthRadius_pos (C.earthRadius_lt_orbitalRadius j)
    (hAlt j)

private theorem lagrange_sum_identity {N : ℕ} (z c : Fin N → ℝ) :
    (∑ j : Fin N, ∑ k : Fin N, (z j * c k - z k * c j) ^ 2) =
      2 * ((∑ j : Fin N, z j ^ 2) * (∑ j : Fin N, c j ^ 2) -
        (∑ j : Fin N, z j * c j) ^ 2) := by
  have hexp :
      ∀ j k : Fin N,
        (z j * c k - z k * c j) ^ 2 =
          z j ^ 2 * c k ^ 2 + z k ^ 2 * c j ^ 2 - 2 * ((z j * c j) * (z k * c k)) := fun j k ↦ by
    ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rw [← Finset.mul_sum (s := Finset.univ) (f := fun k ↦ c k ^ 2)]
  ring

/-- **Exact Lagrange Pairwise Decomposition of `1 - r_{c,z}^2`**:
For any visible constellation with nonzero elevation-sine norm `∑ j, (z^j)^2 ≠ 0` and nonzero
total sensitivity `d = ∑ j, (c^j)^2 ≠ 0`,
`1 - r_{c,z}^2 = (∑ j, ∑ k, (z^j c^k - z^k c^j)^2) / (2 * (∑ j, (z^j)^2) * d)`. -/
theorem one_sub_velZClockBiasCorr_sq_eq {N : ℕ} (C : Constellation N)
    (hz : ∑ j : Fin N, C.elevSin j ^ 2 ≠ 0) (hd : C.totalClockBiasSensitivity ≠ 0) :
    1 - C.velZClockBiasCorr ^ 2 =
      (∑ j : Fin N, ∑ k : Fin N, (C.elevSin j * C.clockBiasCol k -
          C.elevSin k * C.clockBiasCol j) ^ 2) /
        (2 * (∑ j : Fin N, C.elevSin j ^ 2) * C.totalClockBiasSensitivity) := by
  have hz_nonneg : 0 ≤ ∑ j : Fin N, C.elevSin j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hd_nonneg : 0 ≤ C.totalClockBiasSensitivity := by
    rw [C.totalClockBiasSensitivity_eq_sum_sq]
    exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hlag := lagrange_sum_identity C.elevSin C.clockBiasCol
  rw [← C.totalClockBiasSensitivity_eq_sum_sq] at hlag
  rw [C.velZClockBiasCorr_def, div_pow, mul_pow, Real.sq_sqrt hz_nonneg, Real.sq_sqrt hd_nonneg]
  field_simp [hz, hd]
  linarith

/-- **Single-Shell Equal-Elevation Correlation Ceiling (`r_{c,z}^2 = 1`)**:
When `N ≥ 1` and every satellite shares a common strictly above-horizon elevation `z ∈ (0, 1]`,
altitude ratio `β ∈ (0, 1)`, and aspect angle `χ`, the pairwise correlation satisfies
`C.velZClockBiasCorr ^ 2 = 1`. -/
theorem velZClockBiasCorr_sq_eq_one_of_uniform {N : ℕ} [NeZero N] (C : Constellation N)
    {z beta chi : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (hβ0 : 0 < beta) (hβ1 : beta < 1)
    (hz : ∀ j : Fin N, C.elevSin j = z) (hβ : ∀ j : Fin N, C.beta j = beta)
    (hχ : ∀ j : Fin N, C.aspectAngle j = chi) :
    C.velZClockBiasCorr ^ 2 = 1 := by
  have hc_eq : ∀ j : Fin N, C.clockBiasCol j = clockBiasSensitivity z beta chi := fun j ↦ by
    rw [C.clockBiasCol_def, hz j, hβ j, hχ j]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hz_sum : ∑ j : Fin N, C.elevSin j ^ 2 = N * z ^ 2 := by
    simp [hz]
  have hd_sum : C.totalClockBiasSensitivity = N * clockBiasSensitivity z beta chi ^ 2 := by
    rw [C.totalClockBiasSensitivity_eq_sum_sq]
    simp [hc_eq]
  have hzne : ∑ j : Fin N, C.elevSin j ^ 2 ≠ 0 := by
    rw [hz_sum]
    exact mul_ne_zero hN.ne' (sq_pos_of_pos hz0).ne'
  have hcne : clockBiasSensitivity z beta chi ≠ 0 :=
    (clockBiasSensitivity_neg_of_pos hz0 hz1 hβ0 hβ1 chi).ne
  have hdne : C.totalClockBiasSensitivity ≠ 0 := by
    rw [hd_sum]
    exact mul_ne_zero hN.ne' (sq_pos_of_ne_zero hcne).ne'
  have hone := C.one_sub_velZClockBiasCorr_sq_eq hzne hdne
  have hzero : (∑ j : Fin N, ∑ k : Fin N,
      (C.elevSin j * C.clockBiasCol k - C.elevSin k * C.clockBiasCol j) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hz j, hz k, hc_eq j, hc_eq k, mul_comm z _, sub_self, sq, mul_zero]
  rw [hzero, zero_div] at hone
  linarith

/-- **Altitude-Diversity Decorrelation Theorem (`r_{c,z}^2 < 1`)**:
Whenever a constellation contains two satellites `j₁, j₂ : Fin N` at the same strictly
above-horizon elevation `C.elevSin j₁ = C.elevSin j₂ > 0` carrying distinct clock-bias
sensitivities `C.clockBiasCol j₁ ≠ C.clockBiasCol j₂` (for instance, due to distinct orbital
altitudes), the pairwise correlation strictly drops below unity: `C.velZClockBiasCorr ^ 2 < 1`.
-/
theorem velZClockBiasCorr_sq_lt_one_of_equal_elev_distinct_sensitivity {N : ℕ}
    (C : Constellation N) {j1 j2 : Fin N} (hz1 : 0 < C.elevSin j1)
    (heq : C.elevSin j1 = C.elevSin j2) (hc_ne : C.clockBiasCol j1 ≠ C.clockBiasCol j2) :
    C.velZClockBiasCorr ^ 2 < 1 := by
  have hz_pos : 0 < ∑ j : Fin N, C.elevSin j ^ 2 := by
    refine Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j1, Finset.mem_univ j1, sq_pos_of_pos hz1⟩
  have hdiff_ne : C.elevSin j1 * C.clockBiasCol j2 - C.elevSin j2 * C.clockBiasCol j1 ≠ 0 := by
    rw [← heq, ← mul_sub]
    exact mul_ne_zero hz1.ne' (sub_ne_zero.mpr hc_ne.symm)
  have hpair_pos :
      0 < ∑ j : Fin N, ∑ k : Fin N,
        (C.elevSin j * C.clockBiasCol k - C.elevSin k * C.clockBiasCol j) ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      ⟨j1, Finset.mem_univ j1, Finset.sum_pos' (fun k _ ↦ sq_nonneg _)
        ⟨j2, Finset.mem_univ j2, sq_pos_of_ne_zero hdiff_ne⟩⟩
  have hcd_ne : C.clockBiasCol j1 ≠ 0 ∨ C.clockBiasCol j2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hc_ne (h.1.trans h.2.symm)
  have hd_pos : 0 < C.totalClockBiasSensitivity := by
    rw [C.totalClockBiasSensitivity_eq_sum_sq]
    rcases hcd_ne with h1 | h2
    · exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j1, Finset.mem_univ j1, sq_pos_of_ne_zero h1⟩
    · exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j2, Finset.mem_univ j2, sq_pos_of_ne_zero h2⟩
  have hone := C.one_sub_velZClockBiasCorr_sq_eq hz_pos.ne' hd_pos.ne'
  have hden_pos : 0 < 2 * (∑ j : Fin N, C.elevSin j ^ 2) * C.totalClockBiasSensitivity := by
    positivity
  have hpos_gap : 0 < 1 - C.velZClockBiasCorr ^ 2 := by
    rw [hone]
    exact div_pos hpair_pos hden_pos
  linarith

/-- **Altitude-Diversity Decorrelation Theorem (Explicit Altitude Form)**:
Whenever a constellation contains two satellites `j₁, j₂ : Fin N` at a common strictly above-horizon
off-zenith elevation `0 < C.elevSin j₁ = C.elevSin j₂ < 1`, common aspect angle
`C.aspectAngle j₁ = C.aspectAngle j₂`, and distinct orbital radii in the operational circular LEO
regime (`C.earthRadius < C.orbitalRadius j₁ < C.orbitalRadius j₂ ≤ (4 / 3 : ℝ) * C.earthRadius`),
the pairwise correlation strictly drops below unity: `C.velZClockBiasCorr ^ 2 < 1`. -/
theorem velZClockBiasCorr_sq_lt_one_of_equal_elev_distinct_altitude {N : ℕ}
    (C : Constellation N) {j1 j2 : Fin N} (hz_pos : 0 < C.elevSin j1)
    (hz_lt : C.elevSin j1 < 1) (heq_z : C.elevSin j1 = C.elevSin j2)
    (heq_chi : C.aspectAngle j1 = C.aspectAngle j2)
    (h12 : C.orbitalRadius j1 < C.orbitalRadius j2)
    (h34 : C.orbitalRadius j2 ≤ (4 / 3 : ℝ) * C.earthRadius) :
    C.velZClockBiasCorr ^ 2 < 1 := by
  have ha1 : 0 < C.orbitalRadius j1 := C.earthRadius_pos.trans (C.earthRadius_lt_orbitalRadius j1)
  have ha2 : 0 < C.orbitalRadius j2 := ha1.trans h12
  have hβ1_lt : C.beta j1 < 1 := (C.beta_mem_Ioo j1).2
  have hβ12 : C.beta j2 < C.beta j1 := by
    rw [C.beta_def, C.beta_def]
    exact div_lt_div_of_pos_left C.earthRadius_pos ha1 h12
  have hβ2_ge : (3 / 4 : ℝ) ≤ C.beta j2 := by
    rw [C.beta_def, le_div_iff₀ ha2]
    linarith
  have hc_lt : C.clockBiasCol j2 < C.clockBiasCol j1 := by
    rw [C.clockBiasCol_def, C.clockBiasCol_def, ← heq_z, ← heq_chi]
    exact clockBiasSensitivity_offZenith_lt_of_lt hz_pos.le hz_lt hβ2_ge hβ12 hβ1_lt
      (Or.inl hz_pos)
  exact C.velZClockBiasCorr_sq_lt_one_of_equal_elev_distinct_sensitivity hz_pos heq_z hc_lt.ne'

end Constellation

end Papers.arxiv_2609_11296
