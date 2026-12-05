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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-!
# Doppler Observation Model, Normalized Slant Range, and Sky-Plane Basis

Formalization of Sections 2.1 and 3.1 (measurement model, scaling parameters, ENU line-of-sight
parameterization, spherical Law of Cosines, normalized LOS-rate envelopes, sky-plane orthonormal
basis via `crossProduct`, and closed-form sensitivity definitions) of Carlos Caravaca Gallego,
Pini Gurfil, and Hector Rotstein, *Geometric Analysis of Doppler-Based Navigation with Low Earth
Orbit Satellites* (`arXiv:2609.11296v1`).

## Main declarations

* `Papers.arxiv_2609_11296.simplifiedDopplerObservable`,
  `Papers.arxiv_2609_11296.posScale`, `Papers.arxiv_2609_11296.clockScale`.
* `Papers.arxiv_2609_11296.losUnitVec`, `Papers.arxiv_2609_11296.zenithUnitVec`,
  `Papers.arxiv_2609_11296.northUnitVec`, `Papers.arxiv_2609_11296.normSlantRange`,
  `Papers.arxiv_2609_11296.law_of_cosines_slantRange`.
* `Papers.arxiv_2609_11296.normLosRate`, `Papers.arxiv_2609_11296.inPlaneNormLosRate`,
  `Papers.arxiv_2609_11296.normLosRate_zenith`, `Papers.arxiv_2609_11296.normLosRate_le_one`.
* `Papers.arxiv_2609_11296.skyHorizScale`, `Papers.arxiv_2609_11296.skyCrossTrackUnit`,
  `Papers.arxiv_2609_11296.skyAlongTrackUnit`, `Papers.arxiv_2609_11296.skyHeadingUnit`,
  `Papers.arxiv_2609_11296.skyCrossTrackUnit_eq_crossProduct`,
  `Papers.arxiv_2609_11296.skyAlongTrackUnit_eq_crossProduct`.
* `Papers.arxiv_2609_11296.clockBiasSensitivity`,
  `Papers.arxiv_2609_11296.clockBiasSensitivityInPlane`,
  `Papers.arxiv_2609_11296.clockBiasSensitivityCrossTrack`,
  `Papers.arxiv_2609_11296.atan2Nonneg`.

## Source correspondence

All references are to `main.tex` (`arXiv:2609.11296v1`):
* Section 2.1 (`\label{eq:simplified_doppler}`, `\label{eq:gamma_eta}`):
  `simplifiedDopplerObservable`, `posScale`, `clockScale`.
* Section 3.1 (`\label{eq:los_enu}`--`\label{eq:c_eq_zStilde}`, lines 233--294, 354--375):
  `losUnitVec`, `normSlantRange`, `normSlantRange_sq_identity`, `law_of_cosines_slantRange`,
  `normLosRate`, `inPlaneNormLosRate`, `normLosRate_zenith`, `inPlaneNormLosRate_le_normLosRate`,
  `normLosRate_le_crossTrack`, `normLosRate_le_one`, `skyCrossTrackUnit`, `skyAlongTrackUnit`,
  `skyHeadingUnit`, `clockBiasSensitivity`, `clockBiasSensitivityInPlane`,
  `clockBiasSensitivityCrossTrack`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2609_11296

/-! ### 1. Doppler observation model, scaling parameters, and slant-range geometry -/

/-- The simplified carrier Doppler observable
`losUnit ⬝ᵥ (satVel - recVel) + speedOfLight * recClockDrift - speedOfLight * satClockDrift`. -/
def simplifiedDopplerObservable (speedOfLight : ℝ) (losUnit satVel recVel : Fin 3 → ℝ)
    (recClockDrift satClockDrift : ℝ) : ℝ :=
  losUnit ⬝ᵥ (satVel - recVel) + speedOfLight * recClockDrift - speedOfLight * satClockDrift

/-- Definitional equation for `simplifiedDopplerObservable`. -/
theorem simplifiedDopplerObservable_def (speedOfLight : ℝ) (losUnit satVel recVel : Fin 3 → ℝ)
    (recClockDrift satClockDrift : ℝ) :
    simplifiedDopplerObservable speedOfLight losUnit satVel recVel recClockDrift satClockDrift =
      losUnit ⬝ᵥ (satVel - recVel) + speedOfLight * recClockDrift -
        speedOfLight * satClockDrift := by rfl

/-- Position-column nondimensionalization parameter
`γ = (1 - R_E / a_orb)⁻¹ * √(μ / a_orb ^ 3)`. -/
def posScale (gravParam orbitalRadius earthRadius : ℝ) : ℝ :=
  1 / (1 - earthRadius / orbitalRadius) * Real.sqrt (gravParam / orbitalRadius ^ 3)

/-- Definitional equation for `posScale`. -/
theorem posScale_def (gravParam orbitalRadius earthRadius : ℝ) :
    posScale gravParam orbitalRadius earthRadius =
      1 / (1 - earthRadius / orbitalRadius) * Real.sqrt (gravParam / orbitalRadius ^ 3) := by rfl

/-- Clock-bias nondimensionalization parameter
`η = ((R_E / a_orb) / (1 - R_E / a_orb)) * (μ / a_orb ^ 2)`. -/
def clockScale (gravParam orbitalRadius earthRadius : ℝ) : ℝ :=
  (earthRadius / orbitalRadius) / (1 - earthRadius / orbitalRadius) *
    (gravParam / orbitalRadius ^ 2)

/-- Definitional equation for `clockScale`. -/
theorem clockScale_def (gravParam orbitalRadius earthRadius : ℝ) :
    clockScale gravParam orbitalRadius earthRadius =
      (earthRadius / orbitalRadius) / (1 - earthRadius / orbitalRadius) *
        (gravParam / orbitalRadius ^ 2) := by rfl

/-- Strict positivity of `posScale` for circular LEO orbits (`0 < gravParam`,
`earthRadius < orbitalRadius`). -/
theorem posScale_pos {gravParam orbitalRadius earthRadius : ℝ} (hμ : 0 < gravParam)
    (hR : 0 < orbitalRadius) (hAlt : earthRadius < orbitalRadius) :
    0 < posScale gravParam orbitalRadius earthRadius := by
  have hβ : earthRadius / orbitalRadius < 1 := (div_lt_one hR).mpr hAlt
  rw [posScale_def]
  exact mul_pos (div_pos one_pos (sub_pos.mpr hβ))
    (Real.sqrt_pos.mpr (div_pos hμ (pow_pos hR 3)))

/-- Strict positivity of `clockScale` for circular LEO orbits (`0 < gravParam`,
`0 < earthRadius < orbitalRadius`). -/
theorem clockScale_pos {gravParam orbitalRadius earthRadius : ℝ} (hμ : 0 < gravParam)
    (hRE : 0 < earthRadius) (hAlt : earthRadius < orbitalRadius) :
    0 < clockScale gravParam orbitalRadius earthRadius := by
  have hR : 0 < orbitalRadius := hRE.trans hAlt
  have hβ : earthRadius / orbitalRadius < 1 := (div_lt_one hR).mpr hAlt
  rw [clockScale_def]
  exact mul_pos (div_pos (div_pos hRE hR) (sub_pos.mpr hβ))
    (div_pos hμ (pow_pos hR 2))

/-- Topocentric East--North--Up unit line-of-sight vector from receiver to satellite for elevation
angle `elev` and clockwise-from-North azimuth `azim`. -/
def losUnitVec (elev azim : ℝ) : Fin 3 → ℝ :=
  ![Real.cos elev * Real.sin azim, Real.cos elev * Real.cos azim, Real.sin elev]

/-- Definitional equation for `losUnitVec`. -/
theorem losUnitVec_def (elev azim : ℝ) :
    losUnitVec elev azim =
      ![Real.cos elev * Real.sin azim, Real.cos elev * Real.cos azim, Real.sin elev] := by rfl

@[simp, grind =]
theorem losUnitVec_zero (elev azim : ℝ) :
    losUnitVec elev azim 0 = Real.cos elev * Real.sin azim := by rfl

@[simp, grind =]
theorem losUnitVec_one (elev azim : ℝ) :
    losUnitVec elev azim 1 = Real.cos elev * Real.cos azim := by rfl

@[simp, grind =]
theorem losUnitVec_two (elev azim : ℝ) :
    losUnitVec elev azim 2 = Real.sin elev := by rfl

/-- The topocentric unit zenith vector `[0, 0, 1]ᵀ` in ENU coordinates. -/
def zenithUnitVec : Fin 3 → ℝ := ![0, 0, 1]

/-- Definitional equation for `zenithUnitVec`. -/
theorem zenithUnitVec_def : zenithUnitVec = ![0, 0, 1] := by rfl

/-- The topocentric local geographic North unit vector `[0, 1, 0]ᵀ` in ENU coordinates. -/
def northUnitVec : Fin 3 → ℝ := ![0, 1, 0]

/-- Definitional equation for `northUnitVec`. -/
theorem northUnitVec_def : northUnitVec = ![0, 1, 0] := by rfl

/-- Unit Euclidean norm `zenithUnitVec ⬝ᵥ zenithUnitVec = 1`. -/
theorem zenithUnitVec_dot_self : zenithUnitVec ⬝ᵥ zenithUnitVec = 1 := by
  rw [dotProduct, Fin.sum_univ_three]
  norm_num [zenithUnitVec_def]

/-- `losUnitVec elev azim` has unit Euclidean norm for all elevation and azimuth angles. -/
theorem losUnitVec_dot_self (elev azim : ℝ) :
    losUnitVec elev azim ⬝ᵥ losUnitVec elev azim = 1 := by
  have hsc1 : Real.cos elev ^ 2 + Real.sin elev ^ 2 = 1 := Real.cos_sq_add_sin_sq elev
  have hsc2 : Real.sin azim ^ 2 + Real.cos azim ^ 2 = 1 := Real.sin_sq_add_cos_sq azim
  rw [dotProduct, Fin.sum_univ_three, losUnitVec_zero, losUnitVec_one, losUnitVec_two]
  calc
    Real.cos elev * Real.sin azim * (Real.cos elev * Real.sin azim) +
        Real.cos elev * Real.cos azim * (Real.cos elev * Real.cos azim) +
        Real.sin elev * Real.sin elev
      = Real.cos elev ^ 2 * (Real.sin azim ^ 2 + Real.cos azim ^ 2) + Real.sin elev ^ 2 := by
        ring
    _ = Real.cos elev ^ 2 * 1 + Real.sin elev ^ 2 := by rw [hsc2]
    _ = 1 := by linarith

/-- The vertical component `losUnitVec elev azim ⬝ᵥ zenithUnitVec` equals `Real.sin elev`. -/
theorem losUnitVec_dot_zenith (elev azim : ℝ) :
    losUnitVec elev azim ⬝ᵥ zenithUnitVec = Real.sin elev := by
  rw [dotProduct, Fin.sum_univ_three, losUnitVec_zero, losUnitVec_one, losUnitVec_two,
    zenithUnitVec_def]
  norm_num

/-- Normalized slant range `κ(z; β) = √(β ^ 2 * z ^ 2 + (1 - β ^ 2)) - β * z` as a function of
elevation sine `z = sin ε` and altitude ratio `β = R_E / a_orb`. -/
def normSlantRange (z beta : ℝ) : ℝ :=
  Real.sqrt (beta ^ 2 * z ^ 2 + (1 - beta ^ 2)) - beta * z

/-- Definitional equation for `normSlantRange`. -/
theorem normSlantRange_def (z beta : ℝ) :
    normSlantRange z beta = Real.sqrt (beta ^ 2 * z ^ 2 + (1 - beta ^ 2)) - beta * z := by rfl

private theorem rad_arg_nonneg {z beta : ℝ} (hβ : beta ^ 2 ≤ 1) :
    0 ≤ beta ^ 2 * z ^ 2 + (1 - beta ^ 2) := by
  nlinarith [sq_nonneg z]

/-- Fundamental slant-range identity `1 = β ^ 2 + κ ^ 2 + 2 * β * z * κ`. -/
theorem normSlantRange_sq_identity (z : ℝ) {beta : ℝ} (hβ : beta ^ 2 ≤ 1) :
    1 = beta ^ 2 + normSlantRange z beta ^ 2 + 2 * beta * z * normSlantRange z beta := by
  have h := sub_eq_iff_eq_add.mpr (normSlantRange_def z beta)
  have hsq := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (rad_arg_nonneg hβ)] at hsq
  linear_combination -hsq

/-- Equivalent form `(β * z + κ) ^ 2 = 1 - β ^ 2 * (1 - z ^ 2)`. -/
theorem add_normSlantRange_sq (z : ℝ) {beta : ℝ} (hβ : beta ^ 2 ≤ 1) :
    (beta * z + normSlantRange z beta) ^ 2 = 1 - beta ^ 2 * (1 - z ^ 2) := by
  have hid := normSlantRange_sq_identity z hβ
  linear_combination -hid

/-- Strict positivity of `β * z + κ(z; β)` for `beta ∈ (0, 1)`. -/
theorem add_normSlantRange_pos (z : ℝ) {beta : ℝ} (hβ0 : 0 < beta) (hβ1 : beta < 1) :
    0 < beta * z + normSlantRange z beta := by
  rw [normSlantRange_def, add_sub_cancel]
  exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg z])

/-- Strict positivity of `κ(z; β)` for all `z` and `beta ∈ (0, 1)`. -/
theorem normSlantRange_pos (z : ℝ) {beta : ℝ} (hβ0 : 0 < beta) (hβ1 : beta < 1) :
    0 < normSlantRange z beta := by
  have habs_lt : |beta * z| < Real.sqrt (beta ^ 2 * z ^ 2 + (1 - beta ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  rw [normSlantRange_def]
  linarith [le_abs_self (beta * z)]

/-- Zenith lower bound `1 - β ≤ κ(z; β)` for all `z ≤ 1` and `beta ∈ [0, 1]`. -/
theorem normSlantRange_ge_one_sub {z beta : ℝ} (hz1 : z ≤ 1) (hβ0 : 0 ≤ beta) (hβ1 : beta ≤ 1) :
    1 - beta ≤ normSlantRange z beta := by
  rw [normSlantRange_def]
  have harg : (1 - beta + beta * z) ^ 2 ≤ beta ^ 2 * z ^ 2 + (1 - beta ^ 2) := by
    have hdiff : (beta ^ 2 * z ^ 2 + (1 - beta ^ 2)) - (1 - beta + beta * z) ^ 2 =
        2 * beta * (1 - beta) * (1 - z) := by ring
    have hnn : 0 ≤ 2 * beta * (1 - beta) * (1 - z) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hβ0) (sub_nonneg.mpr hβ1))
        (sub_nonneg.mpr hz1)
    linarith
  have hle : 1 - beta + beta * z ≤ Real.sqrt (beta ^ 2 * z ^ 2 + (1 - beta ^ 2)) := by
    rcases le_or_gt (1 - beta + beta * z) 0 with hneg | hpos
    · exact hneg.trans (Real.sqrt_nonneg _)
    · rw [← Real.sqrt_sq hpos.le]
      exact Real.sqrt_le_sqrt harg
  linarith

/-- Evaluation of `normSlantRange` at zenith (`z = 1`): `κ(1; β) = 1 - β`. -/
theorem normSlantRange_zenith (beta : ℝ) :
    normSlantRange 1 beta = 1 - beta := by
  rw [normSlantRange_def]
  have harg : beta ^ 2 * (1 : ℝ) ^ 2 + (1 - beta ^ 2) = 1 := by ring
  rw [harg, Real.sqrt_one, mul_one]

/-- Evaluation of `normSlantRange` at the horizon (`z = 0`): `κ(0; β) = √(1 - β ^ 2)`. -/
theorem normSlantRange_horizon (beta : ℝ) :
    normSlantRange 0 beta = Real.sqrt (1 - beta ^ 2) := by
  simp [normSlantRange_def]

/-- Spherical Law of Cosines for the Earth-center / receiver / satellite triangle: when
`ρ = a_orb * κ(z; R_E / a_orb)`, `a_orb ^ 2 = R_E ^ 2 + ρ ^ 2 + 2 * R_E * ρ * z`. -/
theorem law_of_cosines_slantRange {earthRadius orbitalRadius z : ℝ} (hRE : 0 < earthRadius)
    (hAlt : earthRadius ≤ orbitalRadius) :
    let rho := orbitalRadius * normSlantRange z (earthRadius / orbitalRadius)
    orbitalRadius ^ 2 = earthRadius ^ 2 + rho ^ 2 + 2 * earthRadius * rho * z := by
  intro rho
  have hR : 0 < orbitalRadius := hRE.trans_le hAlt
  have hβle : earthRadius / orbitalRadius ≤ 1 := (div_le_one hR).mpr hAlt
  have hβ0 : 0 ≤ earthRadius / orbitalRadius := div_nonneg hRE.le hR.le
  have hβsq : (earthRadius / orbitalRadius) ^ 2 ≤ 1 := by nlinarith
  have hid := normSlantRange_sq_identity z hβsq
  have hmult := congrArg (· * orbitalRadius ^ 2) hid
  dsimp only [rho]
  have hRne : orbitalRadius ≠ 0 := hR.ne'
  field_simp [hRne] at hmult ⊢
  linarith

/-- The Earth-center-to-satellite unit radial vector `β • zenithUnitVec + κ • losUnitVec` has unit
Euclidean norm whenever `1 = β ^ 2 + κ ^ 2 + 2 * β * z * κ`. -/
theorem radialUnit_dot_self (elev azim beta : ℝ) (hβ : beta ^ 2 ≤ 1) :
    let kappa := normSlantRange (Real.sin elev) beta
    let rHat := beta • zenithUnitVec + kappa • losUnitVec elev azim
    rHat ⬝ᵥ rHat = 1 := by
  intro kappa rHat
  have hid := normSlantRange_sq_identity (Real.sin elev) hβ
  have hzen := zenithUnitVec_dot_self
  have hlos := losUnitVec_dot_self elev azim
  have hdotcross := losUnitVec_dot_zenith elev azim
  have hcross : zenithUnitVec ⬝ᵥ losUnitVec elev azim = Real.sin elev := by
    rw [dotProduct_comm, hdotcross]
  dsimp only [rHat]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, hzen, hlos, hcross, hdotcross]
  linarith

/-! ### 2. Normalized LOS-rate magnitude, sky-plane basis, and clock-bias sensitivity -/

/-- Normalized LOS-rate magnitude
`S̃(z; β, χ) = (1 - β) * √(1 - β ^ 2 * (1 - z ^ 2) * cos χ ^ 2) / κ(z; β)`. -/
def normLosRate (z beta chi : ℝ) : ℝ :=
  (1 - beta) * Real.sqrt (1 - beta ^ 2 * (1 - z ^ 2) * Real.cos chi ^ 2) /
    normSlantRange z beta

/-- Definitional equation for `normLosRate`. -/
theorem normLosRate_def (z beta chi : ℝ) :
    normLosRate z beta chi =
      (1 - beta) * Real.sqrt (1 - beta ^ 2 * (1 - z ^ 2) * Real.cos chi ^ 2) /
        normSlantRange z beta := by rfl

/-- In-plane normalized LOS-rate magnitude `S̃_ip(z; β) = (1 - β) * (β * z + κ) / κ`. -/
def inPlaneNormLosRate (z beta : ℝ) : ℝ :=
  (1 - beta) * (beta * z + normSlantRange z beta) / normSlantRange z beta

/-- Definitional equation for `inPlaneNormLosRate`. -/
theorem inPlaneNormLosRate_def (z beta : ℝ) :
    inPlaneNormLosRate z beta =
      (1 - beta) * (beta * z + normSlantRange z beta) / normSlantRange z beta := by rfl

/-- `inPlaneNormLosRate z beta` equals `normLosRate z beta 0` for `beta ∈ (0, 1)`. -/
theorem inPlaneNormLosRate_eq_normLosRate_zero (z : ℝ) {beta : ℝ}
    (hβ0 : 0 < beta) (hβ1 : beta < 1) :
    inPlaneNormLosRate z beta = normLosRate z beta 0 := by
  have hβsq : beta ^ 2 ≤ 1 := by nlinarith
  have hsum_nonneg : 0 ≤ beta * z + normSlantRange z beta :=
    (add_normSlantRange_pos z hβ0 hβ1).le
  have hsqrt : Real.sqrt (1 - beta ^ 2 * (1 - z ^ 2) * Real.cos 0 ^ 2) =
      beta * z + normSlantRange z beta := by
    rw [Real.cos_zero, one_pow, mul_one, ← add_normSlantRange_sq z hβsq,
      Real.sqrt_sq hsum_nonneg]
  rw [inPlaneNormLosRate_def, normLosRate_def, hsqrt]

/-- At zenith (`z = 1`), `normLosRate 1 beta chi = 1` for every `beta < 1` and `chi`. -/
theorem normLosRate_zenith {beta : ℝ} (hβ1 : beta < 1) (chi : ℝ) :
    normLosRate 1 beta chi = 1 := by
  rw [normLosRate_def, normSlantRange_zenith]
  have hrad : 1 - beta ^ 2 * (1 - (1 : ℝ) ^ 2) * Real.cos chi ^ 2 = 1 := by ring
  rw [hrad, Real.sqrt_one, mul_one, div_self (sub_pos.mpr hβ1).ne']

/-- Cross-track normalized LOS-rate magnitude `normLosRate z beta (π / 2) = (1 - β) / κ(z; β)`. -/
theorem normLosRate_crossTrack (z beta : ℝ) :
    normLosRate z beta (Real.pi / 2) = (1 - beta) / normSlantRange z beta := by
  rw [normLosRate_def, Real.cos_pi_div_two]
  norm_num

/-- Lower envelope bound `inPlaneNormLosRate z beta ≤ normLosRate z beta chi` for `z ∈ [-1, 1]`
and `beta ∈ (0, 1)`. -/
theorem inPlaneNormLosRate_le_normLosRate {z beta : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1)
    (hβ0 : 0 < beta) (hβ1 : beta < 1) (chi : ℝ) :
    inPlaneNormLosRate z beta ≤ normLosRate z beta chi := by
  rw [inPlaneNormLosRate_eq_normLosRate_zero z hβ0 hβ1, normLosRate_def, normLosRate_def]
  have hκpos : 0 < normSlantRange z beta := normSlantRange_pos z hβ0 hβ1
  have h1z : 0 ≤ 1 - z ^ 2 := by nlinarith
  have hcos : Real.cos chi ^ 2 ≤ 1 := Real.cos_sq_le_one chi
  have hle : 1 - beta ^ 2 * (1 - z ^ 2) * Real.cos 0 ^ 2 ≤
      1 - beta ^ 2 * (1 - z ^ 2) * Real.cos chi ^ 2 := by
    rw [Real.cos_zero, one_pow, mul_one]
    have hm : beta ^ 2 * (1 - z ^ 2) * Real.cos chi ^ 2 ≤ beta ^ 2 * (1 - z ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hcos (by positivity)
    linarith
  refine div_le_div_of_nonneg_right ?_ hκpos.le
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (sub_pos.mpr hβ1).le

/-- Upper envelope bound `normLosRate z beta chi ≤ normLosRate z beta (π / 2)` for `z ∈ [-1, 1]`
and `beta ∈ (0, 1)`. -/
theorem normLosRate_le_crossTrack {z beta : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1)
    (hβ0 : 0 < beta) (hβ1 : beta < 1) (chi : ℝ) :
    normLosRate z beta chi ≤ normLosRate z beta (Real.pi / 2) := by
  rw [normLosRate_def, normLosRate_crossTrack]
  have hκpos : 0 < normSlantRange z beta := normSlantRange_pos z hβ0 hβ1
  have h1z : 0 ≤ 1 - z ^ 2 := by nlinarith
  have hrad : 1 - beta ^ 2 * (1 - z ^ 2) * Real.cos chi ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg beta) h1z) (sq_nonneg (Real.cos chi))]
  have hsq : Real.sqrt (1 - beta ^ 2 * (1 - z ^ 2) * Real.cos chi ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr hrad
  refine div_le_div_of_nonneg_right ?_ hκpos.le
  calc
    (1 - beta) * Real.sqrt (1 - beta ^ 2 * (1 - z ^ 2) * Real.cos chi ^ 2)
      ≤ (1 - beta) * 1 := mul_le_mul_of_nonneg_left hsq (sub_pos.mpr hβ1).le
    _ = 1 - beta := mul_one _

/-- Unit upper bound `normLosRate z beta chi ≤ 1` for all `z ∈ [-1, 1]`, `beta ∈ (0, 1)`, and
aspect angles `chi`. -/
theorem normLosRate_le_one {z beta : ℝ} (hz0 : -1 ≤ z) (hz1 : z ≤ 1)
    (hβ0 : 0 < beta) (hβ1 : beta < 1) (chi : ℝ) :
    normLosRate z beta chi ≤ 1 := by
  have hxt := normLosRate_le_crossTrack hz0 hz1 hβ0 hβ1 chi
  rw [normLosRate_crossTrack] at hxt
  have hκpos : 0 < normSlantRange z beta := normSlantRange_pos z hβ0 hβ1
  have hκge : 1 - beta ≤ normSlantRange z beta := normSlantRange_ge_one_sub hz1 hβ0.le hβ1.le
  exact hxt.trans ((div_le_one hκpos).mpr hκge)

/-- Sky-plane projection denominator `‖n₀ × ρ̂‖ = √(1 - (cos ε * cos α) ^ 2)`. -/
def skyHorizScale (elev azim : ℝ) : ℝ :=
  Real.sqrt (1 - (Real.cos elev * Real.cos azim) ^ 2)

/-- Definitional equation for `skyHorizScale`. -/
theorem skyHorizScale_def (elev azim : ℝ) :
    skyHorizScale elev azim = Real.sqrt (1 - (Real.cos elev * Real.cos azim) ^ 2) := by rfl

/-- In-sky cross-track unit vector `e = (n₀ × ρ̂) / ‖n₀ × ρ̂‖` perpendicular to `losUnitVec`. -/
def skyCrossTrackUnit (elev azim : ℝ) : Fin 3 → ℝ :=
  (1 / skyHorizScale elev azim) • ![Real.sin elev, 0, -(Real.cos elev * Real.sin azim)]

/-- Definitional equation for `skyCrossTrackUnit`. -/
theorem skyCrossTrackUnit_def (elev azim : ℝ) :
    skyCrossTrackUnit elev azim =
      (1 / skyHorizScale elev azim) • ![Real.sin elev, 0, -(Real.cos elev * Real.sin azim)] := by
  rfl

/-- In-sky along-track unit vector `n = ρ̂ × e` perpendicular to both `losUnitVec` and
`skyCrossTrackUnit`. -/
def skyAlongTrackUnit (elev azim : ℝ) : Fin 3 → ℝ :=
  (1 / skyHorizScale elev azim) •
    ![-(Real.cos elev ^ 2 * Real.sin azim * Real.cos azim),
      1 - (Real.cos elev * Real.cos azim) ^ 2,
      -(Real.sin elev * Real.cos elev * Real.cos azim)]

/-- Definitional equation for `skyAlongTrackUnit`. -/
theorem skyAlongTrackUnit_def (elev azim : ℝ) :
    skyAlongTrackUnit elev azim =
      (1 / skyHorizScale elev azim) •
        ![-(Real.cos elev ^ 2 * Real.sin azim * Real.cos azim),
          1 - (Real.cos elev * Real.cos azim) ^ 2,
          -(Real.sin elev * Real.cos elev * Real.cos azim)] := by rfl

/-- Unit apparent sky-motion direction `cos ψ • n + sin ψ • e` parameterized by apparent heading
`ψ` measured clockwise from North. -/
def skyHeadingUnit (elev azim heading : ℝ) : Fin 3 → ℝ :=
  Real.cos heading • skyAlongTrackUnit elev azim +
    Real.sin heading • skyCrossTrackUnit elev azim

/-- Definitional equation for `skyHeadingUnit`. -/
theorem skyHeadingUnit_def (elev azim heading : ℝ) :
    skyHeadingUnit elev azim heading =
      Real.cos heading • skyAlongTrackUnit elev azim +
        Real.sin heading • skyCrossTrackUnit elev azim := by rfl

/-- Cross-product realization `skyCrossTrackUnit elev azim = (skyHorizScale elev azim)⁻¹ •
(northUnitVec ⨯₃ losUnitVec elev azim)`. -/
theorem skyCrossTrackUnit_eq_crossProduct (elev azim : ℝ) :
    skyCrossTrackUnit elev azim =
      (1 / skyHorizScale elev azim) • (northUnitVec ⨯₃ losUnitVec elev azim) := by
  rw [skyCrossTrackUnit_def]
  congr 1
  ext i
  fin_cases i <;>
    simp [crossProduct, northUnitVec_def, losUnitVec_def]

/-- Cross-product realization `skyAlongTrackUnit elev azim =
losUnitVec elev azim ⨯₃ skyCrossTrackUnit elev azim`. -/
theorem skyAlongTrackUnit_eq_crossProduct (elev azim : ℝ) :
    skyAlongTrackUnit elev azim =
      losUnitVec elev azim ⨯₃ skyCrossTrackUnit elev azim := by
  have hsc1 : Real.cos elev ^ 2 + Real.sin elev ^ 2 = 1 := Real.cos_sq_add_sin_sq elev
  have hsc2 : Real.sin azim ^ 2 + Real.cos azim ^ 2 = 1 := Real.sin_sq_add_cos_sq azim
  rw [skyAlongTrackUnit_def, skyCrossTrackUnit_def, map_smul]
  congr 1
  ext i
  fin_cases i <;>
    simp [crossProduct, losUnitVec_def]
  · ring
  · linear_combination -hsc1 - (Real.cos elev ^ 2) * hsc2
  · ring

private theorem skyHorizScale_sq_eq (elev azim : ℝ) :
    skyHorizScale elev azim ^ 2 =
      Real.sin elev ^ 2 + (Real.cos elev * Real.sin azim) ^ 2 := by
  have hsc1 : Real.cos elev ^ 2 + Real.sin elev ^ 2 = 1 := Real.cos_sq_add_sin_sq elev
  have hsc2 : Real.sin azim ^ 2 + Real.cos azim ^ 2 = 1 := Real.sin_sq_add_cos_sq azim
  have hid : 1 - (Real.cos elev * Real.cos azim) ^ 2 =
      Real.sin elev ^ 2 + (Real.cos elev * Real.sin azim) ^ 2 := by
    linear_combination -hsc1 - (Real.cos elev ^ 2) * hsc2
  rw [skyHorizScale_def, Real.sq_sqrt (by rw [hid]; positivity), hid]

/-- Euclidean norm identity `skyHorizScale elev azim =
√((northUnitVec ⨯₃ losUnitVec elev azim) ⬝ᵥ (northUnitVec ⨯₃ losUnitVec elev azim))`. -/
theorem skyHorizScale_eq_norm_crossProduct (elev azim : ℝ) :
    skyHorizScale elev azim =
      Real.sqrt ((northUnitVec ⨯₃ losUnitVec elev azim) ⬝ᵥ
        (northUnitVec ⨯₃ losUnitVec elev azim)) := by
  have hcross : northUnitVec ⨯₃ losUnitVec elev azim =
      ![Real.sin elev, 0, -(Real.cos elev * Real.sin azim)] := by
    ext i
    fin_cases i <;> simp [crossProduct, northUnitVec_def, losUnitVec_def]
  rw [hcross, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsq : Real.sin elev * Real.sin elev + 0 * 0 +
      -(Real.cos elev * Real.sin azim) * -(Real.cos elev * Real.sin azim) =
      skyHorizScale elev azim ^ 2 := by
    rw [skyHorizScale_sq_eq]
    ring
  rw [hsq, Real.sqrt_sq (by rw [skyHorizScale_def]; exact Real.sqrt_nonneg _)]

/-- `skyCrossTrackUnit` has unit norm whenever `skyHorizScale elev azim ≠ 0`. -/
theorem skyCrossTrackUnit_dot_self {elev azim : ℝ} (h : skyHorizScale elev azim ≠ 0) :
    skyCrossTrackUnit elev azim ⬝ᵥ skyCrossTrackUnit elev azim = 1 := by
  have hsq := skyHorizScale_sq_eq elev azim
  rw [skyCrossTrackUnit_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hraw : Real.sin elev * Real.sin elev + 0 * 0 +
      -(Real.cos elev * Real.sin azim) * -(Real.cos elev * Real.sin azim) =
      skyHorizScale elev azim ^ 2 := by
    rw [hsq]
    ring
  rw [hraw]
  field_simp [h]

/-- `skyCrossTrackUnit` is orthogonal to `losUnitVec` for all `elev, azim`. -/
theorem skyCrossTrackUnit_dot_losUnit (elev azim : ℝ) :
    skyCrossTrackUnit elev azim ⬝ᵥ losUnitVec elev azim = 0 := by
  rw [skyCrossTrackUnit_def, smul_dotProduct, smul_eq_mul, dotProduct, Fin.sum_univ_three,
    losUnitVec_zero, losUnitVec_one, losUnitVec_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `skyAlongTrackUnit` has unit norm whenever `skyHorizScale elev azim ≠ 0`. -/
theorem skyAlongTrackUnit_dot_self {elev azim : ℝ} (h : skyHorizScale elev azim ≠ 0) :
    skyAlongTrackUnit elev azim ⬝ᵥ skyAlongTrackUnit elev azim = 1 := by
  have hsq := skyHorizScale_sq_eq elev azim
  have hsc1 : Real.cos elev ^ 2 + Real.sin elev ^ 2 = 1 := Real.cos_sq_add_sin_sq elev
  have hsc2 : Real.sin azim ^ 2 + Real.cos azim ^ 2 = 1 := Real.sin_sq_add_cos_sq azim
  have hid : 1 - (Real.cos elev * Real.cos azim) ^ 2 =
      Real.sin elev ^ 2 + (Real.cos elev * Real.sin azim) ^ 2 := by
    linear_combination -hsc1 - (Real.cos elev ^ 2) * hsc2
  rw [skyAlongTrackUnit_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hraw :
      -(Real.cos elev ^ 2 * Real.sin azim * Real.cos azim) *
          -(Real.cos elev ^ 2 * Real.sin azim * Real.cos azim) +
        (1 - (Real.cos elev * Real.cos azim) ^ 2) *
          (1 - (Real.cos elev * Real.cos azim) ^ 2) +
        -(Real.sin elev * Real.cos elev * Real.cos azim) *
          -(Real.sin elev * Real.cos elev * Real.cos azim) =
      skyHorizScale elev azim ^ 2 := by
    rw [hsq, ← hid]
    calc
      -(Real.cos elev ^ 2 * Real.sin azim * Real.cos azim) *
          -(Real.cos elev ^ 2 * Real.sin azim * Real.cos azim) +
        (1 - (Real.cos elev * Real.cos azim) ^ 2) *
          (1 - (Real.cos elev * Real.cos azim) ^ 2) +
        -(Real.sin elev * Real.cos elev * Real.cos azim) *
          -(Real.sin elev * Real.cos elev * Real.cos azim)
        = (Real.cos elev * Real.cos azim) ^ 2 *
            (Real.cos elev ^ 2 * Real.sin azim ^ 2 + Real.sin elev ^ 2) +
          (1 - (Real.cos elev * Real.cos azim) ^ 2) ^ 2 := by ring
      _ = (Real.cos elev * Real.cos azim) ^ 2 * (1 - (Real.cos elev * Real.cos azim) ^ 2) +
          (1 - (Real.cos elev * Real.cos azim) ^ 2) ^ 2 := by
            rw [show Real.cos elev ^ 2 * Real.sin azim ^ 2 + Real.sin elev ^ 2 =
              1 - (Real.cos elev * Real.cos azim) ^ 2 by
              linear_combination hsc1 + (Real.cos elev ^ 2) * hsc2]
      _ = 1 - (Real.cos elev * Real.cos azim) ^ 2 := by ring
  rw [hraw]
  field_simp [h]

/-- `skyAlongTrackUnit` is orthogonal to `losUnitVec` for all `elev, azim`. -/
theorem skyAlongTrackUnit_dot_losUnit (elev azim : ℝ) :
    skyAlongTrackUnit elev azim ⬝ᵥ losUnitVec elev azim = 0 := by
  have hsc1 : Real.cos elev ^ 2 + Real.sin elev ^ 2 = 1 := Real.cos_sq_add_sin_sq elev
  have hsc2 : Real.sin azim ^ 2 + Real.cos azim ^ 2 = 1 := Real.sin_sq_add_cos_sq azim
  rw [skyAlongTrackUnit_def, smul_dotProduct, smul_eq_mul, dotProduct, Fin.sum_univ_three,
    losUnitVec_zero, losUnitVec_one, losUnitVec_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hzero :
      -(Real.cos elev ^ 2 * Real.sin azim * Real.cos azim) * (Real.cos elev * Real.sin azim) +
        (1 - (Real.cos elev * Real.cos azim) ^ 2) * (Real.cos elev * Real.cos azim) +
        -(Real.sin elev * Real.cos elev * Real.cos azim) * Real.sin elev = 0 := by
    calc
      -(Real.cos elev ^ 2 * Real.sin azim * Real.cos azim) * (Real.cos elev * Real.sin azim) +
        (1 - (Real.cos elev * Real.cos azim) ^ 2) * (Real.cos elev * Real.cos azim) +
        -(Real.sin elev * Real.cos elev * Real.cos azim) * Real.sin elev
        = Real.cos elev * Real.cos azim *
            (1 - Real.cos elev ^ 2 * (Real.sin azim ^ 2 + Real.cos azim ^ 2) -
              Real.sin elev ^ 2) := by ring
      _ = Real.cos elev * Real.cos azim * (1 - Real.cos elev ^ 2 * 1 - Real.sin elev ^ 2) := by
            rw [hsc2]
      _ = 0 := by linear_combination -(Real.cos elev * Real.cos azim) * hsc1
  rw [hzero, mul_zero]

/-- `skyAlongTrackUnit` and `skyCrossTrackUnit` are mutually orthogonal. -/
theorem skyAlongTrackUnit_dot_skyCrossTrackUnit (elev azim : ℝ) :
    skyAlongTrackUnit elev azim ⬝ᵥ skyCrossTrackUnit elev azim = 0 := by
  rw [skyAlongTrackUnit_def, skyCrossTrackUnit_def, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `skyHeadingUnit` has unit Euclidean norm whenever `skyHorizScale elev azim ≠ 0`. -/
theorem skyHeadingUnit_dot_self {elev azim : ℝ} (h : skyHorizScale elev azim ≠ 0)
    (heading : ℝ) :
    skyHeadingUnit elev azim heading ⬝ᵥ skyHeadingUnit elev azim heading = 1 := by
  have hu := skyAlongTrackUnit_dot_self h
  have hv := skyCrossTrackUnit_dot_self h
  have huv := skyAlongTrackUnit_dot_skyCrossTrackUnit elev azim
  rw [skyHeadingUnit_def, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hu, hv, dotProduct_comm
    (skyCrossTrackUnit elev azim), huv]
  linear_combination Real.cos_sq_add_sin_sq heading

/-- `skyHeadingUnit` is orthogonal to `losUnitVec` for all `elev, azim, heading`. -/
theorem skyHeadingUnit_dot_losUnit (elev azim heading : ℝ) :
    skyHeadingUnit elev azim heading ⬝ᵥ losUnitVec elev azim = 0 := by
  rw [skyHeadingUnit_def, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, skyAlongTrackUnit_dot_losUnit, skyCrossTrackUnit_dot_losUnit]
  ring

/-- Closed-form clock-bias sensitivity
`c(z; β, χ) = -((1 - β) / κ(z; β)) * (z * (β * z + κ(z; β)) + β * (1 - z ^ 2) * sin χ ^ 2)`. -/
def clockBiasSensitivity (z beta chi : ℝ) : ℝ :=
  -((1 - beta) / normSlantRange z beta) *
    (z * (beta * z + normSlantRange z beta) + beta * (1 - z ^ 2) * Real.sin chi ^ 2)

/-- Definitional equation for `clockBiasSensitivity`. -/
theorem clockBiasSensitivity_def (z beta chi : ℝ) :
    clockBiasSensitivity z beta chi =
      -((1 - beta) / normSlantRange z beta) *
        (z * (beta * z + normSlantRange z beta) + beta * (1 - z ^ 2) * Real.sin chi ^ 2) := by rfl

/-- In-plane clock-bias sensitivity floor `c_ip(z; β) = -(1 - β) * z * (β * z + κ) / κ`. -/
def clockBiasSensitivityInPlane (z beta : ℝ) : ℝ :=
  -((1 - beta) * z * (beta * z + normSlantRange z beta) / normSlantRange z beta)

/-- Definitional equation for `clockBiasSensitivityInPlane`. -/
theorem clockBiasSensitivityInPlane_def (z beta : ℝ) :
    clockBiasSensitivityInPlane z beta =
      -((1 - beta) * z * (beta * z + normSlantRange z beta) / normSlantRange z beta) := by rfl

/-- Cross-track clock-bias sensitivity ceiling `c_xt(z; β) = -(1 - β) * (z * κ + β) / κ`. -/
def clockBiasSensitivityCrossTrack (z beta : ℝ) : ℝ :=
  -((1 - beta) * (z * normSlantRange z beta + beta) / normSlantRange z beta)

/-- Definitional equation for `clockBiasSensitivityCrossTrack`. -/
theorem clockBiasSensitivityCrossTrack_def (z beta : ℝ) :
    clockBiasSensitivityCrossTrack z beta =
      -((1 - beta) * (z * normSlantRange z beta + beta) / normSlantRange z beta) := by rfl

/-- In-plane sensitivity equals `clockBiasSensitivity z beta 0`. -/
theorem clockBiasSensitivity_zero_eq_inPlane (z beta : ℝ) :
    clockBiasSensitivity z beta 0 = clockBiasSensitivityInPlane z beta := by
  rw [clockBiasSensitivity_def, clockBiasSensitivityInPlane_def, Real.sin_zero]
  ring

/-- Cross-track sensitivity equals `clockBiasSensitivity z beta (Real.pi / 2)`. -/
theorem clockBiasSensitivity_pi_div_two_eq_crossTrack (z beta : ℝ) :
    clockBiasSensitivity z beta (Real.pi / 2) = clockBiasSensitivityCrossTrack z beta := by
  rw [clockBiasSensitivity_def, clockBiasSensitivityCrossTrack_def, Real.sin_pi_div_two]
  ring

/-- Relation `c_ip(z; β) = -z * S̃(z; β, 0)` between the in-plane clock-bias envelope and the
in-plane normalized LOS-rate magnitude. -/
theorem clockBiasSensitivityInPlane_eq_neg_mul_normLosRate (z : ℝ) {beta : ℝ}
    (hβ0 : 0 < beta) (hβ1 : beta < 1) :
    clockBiasSensitivityInPlane z beta = -z * normLosRate z beta 0 := by
  rw [← inPlaneNormLosRate_eq_normLosRate_zero z hβ0 hβ1, clockBiasSensitivityInPlane_def,
    inPlaneNormLosRate_def]
  ring

/-- First-quadrant angle `atan2(y, x) ∈ [0, π / 2]` for nonnegative components `y, x ≥ 0`. -/
def atan2Nonneg (y x : ℝ) : ℝ :=
  if x = 0 then (if y = 0 then 0 else Real.pi / 2) else Real.arctan (y / x)

/-- Definitional equation for `atan2Nonneg`. -/
theorem atan2Nonneg_def (y x : ℝ) :
    atan2Nonneg y x =
      if x = 0 then (if y = 0 then 0 else Real.pi / 2) else Real.arctan (y / x) := by rfl

/-- Range bound `atan2Nonneg y x ∈ [0, π / 2]` for `0 ≤ y` and `0 ≤ x`. -/
theorem atan2Nonneg_mem_Icc {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) :
    0 ≤ atan2Nonneg y x ∧ atan2Nonneg y x ≤ Real.pi / 2 := by
  rw [atan2Nonneg_def]
  split_ifs with hx0 hy0
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨by positivity, le_rfl⟩
  · have hpos : 0 ≤ y / x := div_nonneg hy hx
    exact ⟨Real.arctan_nonneg.mpr hpos, (Real.arctan_lt_pi_div_two (y / x)).le⟩

/-- Fundamental cosine-square identity `(x ^ 2 + y ^ 2) * cos(atan2Nonneg y x) ^ 2 = x ^ 2`. -/
theorem mul_cos_sq_atan2Nonneg (y x : ℝ) :
    (x ^ 2 + y ^ 2) * Real.cos (atan2Nonneg y x) ^ 2 = x ^ 2 := by
  rw [atan2Nonneg_def]
  split_ifs with hx0 hy0
  · simp [hx0, hy0]
  · simp [hx0, Real.cos_pi_div_two]
  · rw [Real.cos_sq_arctan]
    have hden : 0 < 1 + (y / x) ^ 2 := by positivity
    field_simp [hx0, hden.ne']

end Papers.arxiv_2609_11296
