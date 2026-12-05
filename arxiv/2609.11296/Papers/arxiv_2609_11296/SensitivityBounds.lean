module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Caravaca Gallego, Pini Gurfil,
   Hector Rotstein, "Geometric Analysis of Doppler-Based Navigation with Low Earth Orbit
   Satellites", arXiv:2609.11296 (v1), https://arxiv.org/abs/2609.11296. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11296.Kinematics

import Mathlib.Tactic

/-!
# Latitude Independence, Sign Definiteness, and Unit Bounds on Clock-Bias Sensitivity

Formalization of Section 3.2 (`prop:latitude_independence`) and the per-satellite lemma of Section
4.2 (`lem:c_negative`) of Carlos Caravaca Gallego, Pini Gurfil, and Hector Rotstein, *Geometric
Analysis of Doppler-Based Navigation with Low Earth Orbit Satellites* (`arXiv:2609.11296v1`):

1. **Envelope bracketing and latitude independence**: `c_xt(z; β) ≤ c(z; β, χ) ≤ c_ip(z; β) ≤ 0`
   above the horizon (`z ∈ [0, 1]`, `β ∈ (0, 1)`), with bounding envelopes independent of receiver
   latitude, satellite azimuth, and orbital inclination (`latitude_independence_sensitivity_band`,
   `CircularOrbitKinematics.sensitivity_band_invariant`).
2. **Sign definiteness and boundary behavior (`lem:c_negative`)**: strict negativity
   `c(z; β, χ) < 0` for every satellite strictly above the horizon (`z ∈ (0, 1]`), horizon
   evaluation `c(0; β, χ) = -(1 - β) * β * sin χ ^ 2 / κ(0; β) ≤ 0` vanishing iff `sin χ = 0`
   (or `χ = 0` on `[0, π / 2]`), and zenith invariance `c(1; β, χ) = -1`.
3. **Sharp unit bound**: `|c(z; β, χ)| ≤ 1` for all `z ∈ [0, 1]`, `β ∈ (0, 1)`, and `χ`, with
   equality if and only if the satellite is at zenith (`z = 1`).

## Main declarations

* `Papers.arxiv_2609_11296.clockBiasSensitivity_eq_inPlane_sub`,
  `Papers.arxiv_2609_11296.clockBiasSensitivity_eq_crossTrack_add`,
  `Papers.arxiv_2609_11296.clockBiasSensitivity_nonpos`,
  `Papers.arxiv_2609_11296.clockBiasSensitivity_between_envelopes`.
* `Papers.arxiv_2609_11296.latitude_independence_sensitivity_band`,
  `Papers.arxiv_2609_11296.CircularOrbitKinematics.sensitivity_band_invariant`.
* `Papers.arxiv_2609_11296.clockBiasSensitivity_neg_of_pos`,
  `Papers.arxiv_2609_11296.clockBiasSensitivity_horizon`,
  `Papers.arxiv_2609_11296.clockBiasSensitivity_horizon_eq_zero_iff`,
  `Papers.arxiv_2609_11296.clockBiasSensitivity_horizon_eq_zero_iff_of_Icc`,
  `Papers.arxiv_2609_11296.clockBiasSensitivity_ne_zero`,
  `Papers.arxiv_2609_11296.clockBiasSensitivity_zenith`.
* `Papers.arxiv_2609_11296.abs_clockBiasSensitivityCrossTrack_lt_one`,
  `Papers.arxiv_2609_11296.abs_clockBiasSensitivity_le_one`,
  `Papers.arxiv_2609_11296.abs_clockBiasSensitivity_eq_one_iff`.

## Source correspondence

All references are to `main.tex` (`arXiv:2609.11296v1`):
* Section 3.2 (`\label{prop:latitude_independence}`):
  `latitude_independence_sensitivity_band`, `CircularOrbitKinematics.sensitivity_band_invariant`.
* Section 4.2 (`\label{lem:c_negative}`):
  `clockBiasSensitivity_neg_of_pos`, `clockBiasSensitivity_horizon`,
  `clockBiasSensitivity_horizon_eq_zero_iff`, `clockBiasSensitivity_horizon_eq_zero_iff_of_Icc`,
  `clockBiasSensitivity_ne_zero`, `clockBiasSensitivity_zenith`, `abs_clockBiasSensitivity_le_one`,
  `abs_clockBiasSensitivity_eq_one_iff`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2609_11296

/-- Exact decomposition `c(z; β, χ) = c_ip(z; β) - ((1 - β) * β * (1 - z ^ 2) / κ) * sin χ ^ 2`.
-/
theorem clockBiasSensitivity_eq_inPlane_sub (z beta chi : ℝ) :
    clockBiasSensitivity z beta chi =
      clockBiasSensitivityInPlane z beta -
        ((1 - beta) * beta * (1 - z ^ 2) / normSlantRange z beta) * Real.sin chi ^ 2 := by
  rw [clockBiasSensitivity_def, clockBiasSensitivityInPlane_def]
  ring

/-- Exact decomposition `c(z; β, χ) = c_xt(z; β) + ((1 - β) * β * (1 - z ^ 2) / κ) * cos χ ^ 2`.
-/
theorem clockBiasSensitivity_eq_crossTrack_add (z beta chi : ℝ) :
    clockBiasSensitivity z beta chi =
      clockBiasSensitivityCrossTrack z beta +
        ((1 - beta) * beta * (1 - z ^ 2) / normSlantRange z beta) * Real.cos chi ^ 2 := by
  have hsc : Real.sin chi ^ 2 + Real.cos chi ^ 2 = 1 := Real.sin_sq_add_cos_sq chi
  rw [clockBiasSensitivity_def, clockBiasSensitivityCrossTrack_def,
    show Real.sin chi ^ 2 = 1 - Real.cos chi ^ 2 by linarith]
  ring

/-- Nonpositivity of `clockBiasSensitivity z beta chi` for all above-horizon satellites
(`z ∈ [0, 1]`), all LEO altitudes (`beta ∈ (0, 1)`), and all aspect angles `chi`. -/
theorem clockBiasSensitivity_nonpos {z beta : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hβ0 : 0 < beta) (hβ1 : beta < 1) (chi : ℝ) :
    clockBiasSensitivity z beta chi ≤ 0 := by
  have hκpos : 0 < normSlantRange z beta := normSlantRange_pos z hβ0 hβ1
  have hsum : 0 < beta * z + normSlantRange z beta := add_normSlantRange_pos z hβ0 hβ1
  have hpref : 0 < (1 - beta) / normSlantRange z beta := div_pos (sub_pos.mpr hβ1) hκpos
  have hbrack : 0 ≤ z * (beta * z + normSlantRange z beta) +
      beta * (1 - z ^ 2) * Real.sin chi ^ 2 := by
    have h1 : 0 ≤ z * (beta * z + normSlantRange z beta) := mul_nonneg hz0 hsum.le
    have h2 : 0 ≤ beta * (1 - z ^ 2) * Real.sin chi ^ 2 :=
      mul_nonneg (mul_nonneg hβ0.le (by nlinarith)) (sq_nonneg _)
    linarith
  rw [clockBiasSensitivity_def]
  nlinarith

/-- Envelope ordering `c_xt(z; β) ≤ c(z; β, χ) ≤ c_ip(z; β) ≤ 0` for every satellite above the
horizon (`z ∈ [0, 1]`), every LEO altitude ratio `beta ∈ (0, 1)`, and every aspect angle `chi`. -/
theorem clockBiasSensitivity_between_envelopes {z beta : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hβ0 : 0 < beta) (hβ1 : beta < 1) (chi : ℝ) :
    clockBiasSensitivityCrossTrack z beta ≤ clockBiasSensitivity z beta chi ∧
      clockBiasSensitivity z beta chi ≤ clockBiasSensitivityInPlane z beta ∧
      clockBiasSensitivityInPlane z beta ≤ 0 := by
  have hκpos : 0 < normSlantRange z beta := normSlantRange_pos z hβ0 hβ1
  have hslop : 0 ≤ (1 - beta) * beta * (1 - z ^ 2) / normSlantRange z beta :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ1.le) hβ0.le) (by nlinarith)) hκpos.le
  have h1 : clockBiasSensitivityCrossTrack z beta ≤ clockBiasSensitivity z beta chi := by
    rw [clockBiasSensitivity_eq_crossTrack_add]
    linarith [mul_nonneg hslop (sq_nonneg (Real.cos chi))]
  have h2 : clockBiasSensitivity z beta chi ≤ clockBiasSensitivityInPlane z beta := by
    rw [clockBiasSensitivity_eq_inPlane_sub]
    linarith [mul_nonneg hslop (sq_nonneg (Real.sin chi))]
  have h3 : clockBiasSensitivityInPlane z beta ≤ 0 := by
    rw [← clockBiasSensitivity_zero_eq_inPlane]
    exact clockBiasSensitivity_nonpos hz0 hz1 hβ0 hβ1 0
  exact ⟨h1, h2, h3⟩

/-- **Proposition (Latitude Independence of the Sensitivity Band)**:
For every satellite above the horizon (`z ∈ [0, 1]`), every LEO altitude ratio `beta ∈ (0, 1)`,
and every aspect angle `chi`, the sensitivity magnitude is bracketed by
`|c_ip(z; β)| ≤ |c(z; β, χ)| ≤ |c_xt(z; β)|`, and both bounding envelopes
`clockBiasSensitivityInPlane` and `clockBiasSensitivityCrossTrack` depend solely on `(z, β)`
independently of receiver latitude, satellite azimuth, and orbital inclination. -/
theorem latitude_independence_sensitivity_band {z beta : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hβ0 : 0 < beta) (hβ1 : beta < 1) (chi : ℝ) :
    |clockBiasSensitivityInPlane z beta| ≤ |clockBiasSensitivity z beta chi| ∧
      |clockBiasSensitivity z beta chi| ≤ |clockBiasSensitivityCrossTrack z beta| := by
  obtain ⟨hxt, hip, h0⟩ := clockBiasSensitivity_between_envelopes hz0 hz1 hβ0 hβ1 chi
  have hc : clockBiasSensitivity z beta chi ≤ 0 := hip.trans h0
  have hxt0 : clockBiasSensitivityCrossTrack z beta ≤ 0 := hxt.trans hc
  refine ⟨?_, ?_⟩
  · rw [abs_of_nonpos h0, abs_of_nonpos hc]
    exact neg_le_neg hip
  · rw [abs_of_nonpos hc, abs_of_nonpos hxt0]
    exact neg_le_neg hxt

/-- **3D Geometric Invariance of the Sensitivity Band**:
For any two 3D circular-orbit configurations `k₁, k₂ : CircularOrbitKinematics` above the horizon
(`0 ≤ k₁.elevSin`) sharing the same local elevation sine `k₁.elevSin = k₂.elevSin` and altitude
ratio `k₁.beta = k₂.beta` (regardless of receiver latitude, satellite azimuth, and orbital
inclination), their realized normalized clock-bias sensitivities share the exact same `(z, β)`
in-plane and cross-track bounding envelopes. -/
theorem CircularOrbitKinematics.sensitivity_band_invariant
    (k₁ k₂ : CircularOrbitKinematics) (hz0 : 0 ≤ k₁.elevSin)
    (hz_eq : k₁.elevSin = k₂.elevSin) (hβ_eq : k₁.beta = k₂.beta) :
    |clockBiasSensitivityInPlane k₁.elevSin k₁.beta| ≤
        |(k₁.losUnit ⬝ᵥ k₁.relAccel + k₁.losRate ⬝ᵥ k₁.relVel) /
          clockScale k₁.gravParam k₁.orbitalRadius k₁.earthRadius| ∧
      |(k₁.losUnit ⬝ᵥ k₁.relAccel + k₁.losRate ⬝ᵥ k₁.relVel) /
          clockScale k₁.gravParam k₁.orbitalRadius k₁.earthRadius| ≤
        |clockBiasSensitivityCrossTrack k₁.elevSin k₁.beta| ∧
      |clockBiasSensitivityInPlane k₁.elevSin k₁.beta| ≤
        |(k₂.losUnit ⬝ᵥ k₂.relAccel + k₂.losRate ⬝ᵥ k₂.relVel) /
          clockScale k₂.gravParam k₂.orbitalRadius k₂.earthRadius| ∧
      |(k₂.losUnit ⬝ᵥ k₂.relAccel + k₂.losRate ⬝ᵥ k₂.relVel) /
          clockScale k₂.gravParam k₂.orbitalRadius k₂.earthRadius| ≤
        |clockBiasSensitivityCrossTrack k₁.elevSin k₁.beta| := by
  have hz1 : k₁.elevSin ≤ 1 := (le_abs_self _).trans k₁.abs_elevSin_le_one
  obtain ⟨hβ0, hβ1⟩ := k₁.beta_mem_Ioo
  have h1 := latitude_independence_sensitivity_band hz0 hz1 hβ0 hβ1 k₁.aspectAngle
  have h2 := latitude_independence_sensitivity_band hz0 hz1 hβ0 hβ1 k₂.aspectAngle
  rw [← k₁.relAccelProj_add_relVelProj_eq_clockBiasSensitivity] at h1
  rw [hz_eq, hβ_eq, ← k₂.relAccelProj_add_relVelProj_eq_clockBiasSensitivity,
    ← hz_eq, ← hβ_eq] at h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- **Lemma (Part 1 — Strict Negativity Above Horizon)**:
For every LEO altitude ratio `beta ∈ (0, 1)`, every satellite strictly above the horizon
`z ∈ (0, 1]`, and every aspect angle `chi`, `clockBiasSensitivity z beta chi < 0`. -/
theorem clockBiasSensitivity_neg_of_pos {z beta : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1)
    (hβ0 : 0 < beta) (hβ1 : beta < 1) (chi : ℝ) :
    clockBiasSensitivity z beta chi < 0 := by
  have hκpos : 0 < normSlantRange z beta := normSlantRange_pos z hβ0 hβ1
  have hsum : 0 < beta * z + normSlantRange z beta := add_normSlantRange_pos z hβ0 hβ1
  have hpref : 0 < (1 - beta) / normSlantRange z beta := div_pos (sub_pos.mpr hβ1) hκpos
  have hterm1 : 0 < z * (beta * z + normSlantRange z beta) := mul_pos hz0 hsum
  have hterm2 : 0 ≤ beta * (1 - z ^ 2) * Real.sin chi ^ 2 :=
    mul_nonneg (mul_nonneg hβ0.le (by nlinarith)) (sq_nonneg _)
  rw [clockBiasSensitivity_def]
  nlinarith

/-- **Lemma (Part 2a — Horizon Value)**:
At the horizon (`z = 0`), `clockBiasSensitivity 0 beta chi = -((1 - β) * β * sin χ ^ 2) / κ(0; β)`
and `clockBiasSensitivity 0 beta chi ≤ 0`. -/
theorem clockBiasSensitivity_horizon {beta : ℝ} (hβ0 : 0 < beta) (hβ1 : beta < 1) (chi : ℝ) :
    clockBiasSensitivity 0 beta chi =
      -((1 - beta) * beta * Real.sin chi ^ 2) / normSlantRange 0 beta ∧
      clockBiasSensitivity 0 beta chi ≤ 0 := by
  refine ⟨?_, clockBiasSensitivity_nonpos le_rfl zero_le_one hβ0 hβ1 chi⟩
  rw [clockBiasSensitivity_def]
  ring

/-- **Lemma (Part 2b — Horizon Vanishing Characterization)**:
At the horizon (`z = 0`), `clockBiasSensitivity 0 beta chi = 0` if and only if the LOS lies in the
orbital plane (`Real.sin chi = 0`). -/
theorem clockBiasSensitivity_horizon_eq_zero_iff {beta : ℝ} (hβ0 : 0 < beta) (hβ1 : beta < 1)
    (chi : ℝ) :
    clockBiasSensitivity 0 beta chi = 0 ↔ Real.sin chi = 0 := by
  have hκpos : 0 < normSlantRange 0 beta := normSlantRange_pos 0 hβ0 hβ1
  rw [(clockBiasSensitivity_horizon hβ0 hβ1 chi).1, div_eq_zero_iff]
  simp [hκpos.ne', (sub_pos.mpr hβ1).ne', hβ0.ne']

/-- At the horizon (`z = 0`), for an aspect angle `chi ∈ [0, π / 2]`,
`clockBiasSensitivity 0 beta chi = 0` if and only if the LOS lies in the orbital plane
(`chi = 0`). -/
theorem clockBiasSensitivity_horizon_eq_zero_iff_of_Icc {beta chi : ℝ} (hβ0 : 0 < beta)
    (hβ1 : beta < 1) (hχ0 : 0 ≤ chi) (hχ1 : chi ≤ Real.pi / 2) :
    clockBiasSensitivity 0 beta chi = 0 ↔ chi = 0 := by
  rw [clockBiasSensitivity_horizon_eq_zero_iff hβ0 hβ1 chi]
  refine ⟨fun hsin ↦ ?_, fun h0 ↦ by rw [h0, Real.sin_zero]⟩
  have h := congrArg Real.arcsin hsin
  rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hχ1, Real.arcsin_zero] at h

/-- Non-vanishing of `clockBiasSensitivity z beta chi` for every `z ∈ [0, 1]` and
`beta ∈ (0, 1)` away from the all-horizon in-plane locus (`0 < z ∨ Real.sin chi ≠ 0`). -/
theorem clockBiasSensitivity_ne_zero {z beta : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hβ0 : 0 < beta) (hβ1 : beta < 1) {chi : ℝ} (hne : 0 < z ∨ Real.sin chi ≠ 0) :
    clockBiasSensitivity z beta chi ≠ 0 := by
  rcases hne with hzpos | hsin
  · exact (clockBiasSensitivity_neg_of_pos hzpos hz1 hβ0 hβ1 chi).ne
  · rcases eq_or_lt_of_le hz0 with rfl | hzpos
    · exact (clockBiasSensitivity_horizon_eq_zero_iff hβ0 hβ1 chi).not.mpr hsin
    · exact (clockBiasSensitivity_neg_of_pos hzpos hz1 hβ0 hβ1 chi).ne

/-- **Lemma (Part 3 — Zenith Invariance)**:
At zenith (`z = 1`), `clockBiasSensitivity 1 beta chi = -1` for every LEO altitude ratio
`beta < 1` and every aspect angle `chi`. -/
theorem clockBiasSensitivity_zenith {beta : ℝ} (hβ1 : beta < 1) (chi : ℝ) :
    clockBiasSensitivity 1 beta chi = -1 := by
  have hκ1 : normSlantRange 1 beta = 1 - beta := normSlantRange_zenith beta
  rw [clockBiasSensitivity_def, hκ1]
  have h1β : 1 - beta ≠ 0 := (sub_pos.mpr hβ1).ne'
  field_simp [h1β]
  ring

private theorem crossTrack_gap_poly_identity (z beta : ℝ) :
    (beta ^ 2 * z ^ 2 + (1 - beta ^ 2)) * (1 - z + beta * z) ^ 2 -
        beta ^ 2 * (1 - beta + z * (1 - z + beta * z)) ^ 2 =
      (1 - beta) * (1 - z) *
        (2 * beta * (1 - beta + beta ^ 2) + (1 - beta) * (1 + beta ^ 2) * (1 - z)) := by
  ring

/-- Strict bound `|c_xt(z; β)| < 1` for all strictly sub-zenith elevations `z ∈ [0, 1)` and all LEO
altitude ratios `beta ∈ (0, 1)`. -/
theorem abs_clockBiasSensitivityCrossTrack_lt_one {z beta : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hβ0 : 0 < beta) (hβ1 : beta < 1) :
    |clockBiasSensitivityCrossTrack z beta| < 1 := by
  have hκpos : 0 < normSlantRange z beta := normSlantRange_pos z hβ0 hβ1
  have hxt_nonpos : clockBiasSensitivityCrossTrack z beta ≤ 0 :=
    (clockBiasSensitivity_between_envelopes hz0 hz1.le hβ0 hβ1 0).1.trans
      (clockBiasSensitivity_nonpos hz0 hz1.le hβ0 hβ1 0)
  rw [abs_of_nonpos hxt_nonpos, clockBiasSensitivityCrossTrack_def, neg_neg, div_lt_one hκpos]
  set s : ℝ := Real.sqrt (beta ^ 2 * z ^ 2 + (1 - beta ^ 2))
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = beta ^ 2 * z ^ 2 + (1 - beta ^ 2) :=
    Real.sq_sqrt (by nlinarith [sq_nonneg z])
  have hw : 0 < 1 - z + beta * z := by nlinarith
  have hdiff : 0 < (s * (1 - z + beta * z)) ^ 2 -
      (beta * (1 - beta + z * (1 - z + beta * z))) ^ 2 := by
    rw [mul_pow, mul_pow, hs_sq, crossTrack_gap_poly_identity]
    have hpoly : 0 < 2 * beta * (1 - beta + beta ^ 2) +
        (1 - beta) * (1 + beta ^ 2) * (1 - z) := by
      have htri : 0 < 1 - beta + beta ^ 2 := by nlinarith [sq_nonneg (1 - beta)]
      have hterm1 : 0 < 2 * beta * (1 - beta + beta ^ 2) := mul_pos (by linarith) htri
      have hterm2 : 0 ≤ (1 - beta) * (1 + beta ^ 2) * (1 - z) := by positivity
      linarith
    exact mul_pos (mul_pos (sub_pos.mpr hβ1) (sub_pos.mpr hz1)) hpoly
  have hlt : beta * (1 - beta + z * (1 - z + beta * z)) < s * (1 - z + beta * z) := by
    have hsum_pos : 0 < s * (1 - z + beta * z) +
        beta * (1 - beta + z * (1 - z + beta * z)) := by
      have h1 : 0 ≤ s * (1 - z + beta * z) := mul_nonneg hs_nonneg hw.le
      have h2 : 0 < beta * (1 - beta + z * (1 - z + beta * z)) :=
        mul_pos hβ0 (by nlinarith)
      linarith
    nlinarith [mul_pos hsum_pos (inv_pos.mpr hsum_pos),
      show (s * (1 - z + beta * z)) ^ 2 -
          (beta * (1 - beta + z * (1 - z + beta * z))) ^ 2 =
        (s * (1 - z + beta * z) + beta * (1 - beta + z * (1 - z + beta * z))) *
          (s * (1 - z + beta * z) - beta * (1 - beta + z * (1 - z + beta * z))) by ring]
  have hκ_eq : normSlantRange z beta = s - beta * z := normSlantRange_def z beta
  rw [hκ_eq]
  nlinarith [show s * (1 - z + beta * z) - beta * (1 - beta + z * (1 - z + beta * z)) =
    (s - beta * z) - (1 - beta) * (z * (s - beta * z) + beta) by ring]

/-- **Lemma (Part 4a — Unit Bound)**:
For every above-horizon elevation `z ∈ [0, 1]`, every LEO altitude ratio `beta ∈ (0, 1)`, and
every aspect angle `chi`, `|clockBiasSensitivity z beta chi| ≤ 1`. -/
theorem abs_clockBiasSensitivity_le_one {z beta : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hβ0 : 0 < beta) (hβ1 : beta < 1) (chi : ℝ) :
    |clockBiasSensitivity z beta chi| ≤ 1 := by
  rcases eq_or_lt_of_le hz1 with rfl | hzlt
  · rw [clockBiasSensitivity_zenith hβ1 chi, abs_neg, abs_one]
  · exact ((latitude_independence_sensitivity_band hz0 hz1 hβ0 hβ1 chi).2.trans_lt
      (abs_clockBiasSensitivityCrossTrack_lt_one hz0 hzlt hβ0 hβ1)).le

/-- **Lemma (Part 4b — Equality Only at Zenith)**:
For any `z ∈ [0, 1]`, `beta ∈ (0, 1)`, and `chi`, `|clockBiasSensitivity z beta chi| = 1` if and
only if the satellite is at zenith (`z = 1`). -/
theorem abs_clockBiasSensitivity_eq_one_iff {z beta : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hβ0 : 0 < beta) (hβ1 : beta < 1) (chi : ℝ) :
    |clockBiasSensitivity z beta chi| = 1 ↔ z = 1 := by
  refine ⟨fun heq ↦ by_contra fun hz1' ↦ ?_, ?_⟩
  · have hzlt : z < 1 := lt_of_le_of_ne hz1 hz1'
    have hlt : |clockBiasSensitivity z beta chi| < 1 :=
      (latitude_independence_sensitivity_band hz0 hz1 hβ0 hβ1 chi).2.trans_lt
        (abs_clockBiasSensitivityCrossTrack_lt_one hz0 hzlt hβ0 hβ1)
    linarith
  · rintro rfl
    rw [clockBiasSensitivity_zenith hβ1 chi, abs_neg, abs_one]

end Papers.arxiv_2609_11296
