module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos Caravaca Gallego, Pini Gurfil, and Hector Rotstein, "Geometric Analysis of Doppler-Based
Navigation with Low Earth Orbit Satellites", arXiv:2609.11296 (v1),
https://arxiv.org/abs/2609.11296 (2026-09-10). Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_11296.AltitudeDiversity

import Mathlib.Tactic

/-!
# Constructive Multi-Shell N = 8 LEO Constellation Witness

Formalization of the Section 7 constructive verification of Carlos Caravaca Gallego, Pini Gurfil,
and Hector Rotstein, *Geometric Analysis of Doppler-Based Navigation with Low Earth Orbit
Satellites* (`arXiv:2609.11296v1`):

1. **Explicit two-shell 8-satellite circular LEO constellation** (`multiShellConstellation`)
   spanning circular orbital radii `a_low = (13 / 12) * 6378` km and `a_high = (17 / 15) * 6378` km.
2. **Per-satellite normalization verification (`multiShellConstellation_verified`)**:
   joint positive definiteness `M_7 ≻ 0` and `M_8 ≻ 0`, strictly positive Schur complement
   `S > 0`, strict interior collinearity `0 < ζ² < 1`, agreement with orthogonal-projector
   quantities (`orthSchurComplement = schurComplement`,
   `orthCollinearityCoeff = collinearityCoeff`),
   strict GDOP inflation `GDOP_7 < GDOP_8`, the exact Schur inflation identity, permutation
   invariance of `GDOP_8` between unpermuted `A_GDOP` and reordered `H_8`, strict clock-bias
   variance lower bound `1 / d < σ_{δ_R}^2`, `r_{c,z}^2 ≤ ζ²`, and structural non-vanishing of
   position coupling `multiShellConstellation.couplingPos ≠ 0` (`main.tex:458`).
3. **Common-reference normalization verification (`multiShellConstellation_ref_verified`,
   `multiShellConstellation_ref_exceedance_verified`)**:
   joint positive definiteness of `gram7Ref` and `gram8Ref`, permutation invariance of
   `Tr(gram8Ref⁻¹)`, strict GDOP inflation under common reference normalization, and explicit
   witnesses for `1 < |c_ref^j|` and `8 < ∑ j, (c_ref^j)^2` (`main.tex:380, 782`).

## Main declarations

* `Papers.arxiv_2609_11296.sampleOrbitalRadius`, `Papers.arxiv_2609_11296.sampleElev`,
  `Papers.arxiv_2609_11296.sampleAzim`, `Papers.arxiv_2609_11296.sampleAspectAngle`,
  `Papers.arxiv_2609_11296.sampleLosRateUnit`.
* `Papers.arxiv_2609_11296.multiShellConstellation`.
* `Papers.arxiv_2609_11296.multiShellConstellation_verified`,
  `Papers.arxiv_2609_11296.multiShellConstellation_ref_verified`,
  `Papers.arxiv_2609_11296.multiShellConstellation_ref_exceedance_verified`.

## Source correspondence

All references are to `main.tex` (`arXiv:2609.11296v1`):
* Section 4.2 line 458 (`b_p ≠ 0`): `multiShellConstellation_verified`.
* Section 6.2 & Section 7 (`\label{sec:example}`, lines 380, 782):
  `multiShellConstellation`, `multiShellConstellation_verified`,
  `multiShellConstellation_ref_verified`, `multiShellConstellation_ref_exceedance_verified`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2609_11296

/-! ### 1. Multi-shell N = 8 LEO constellation parameters -/

/-- Orbital radii of the 8-satellite multi-shell witness constellation. -/
def sampleOrbitalRadius : Fin 8 → ℝ
  | 0 => (13 / 12 : ℝ) * 6378
  | 1 => (13 / 12 : ℝ) * 6378
  | 2 => (13 / 12 : ℝ) * 6378
  | 3 => (13 / 12 : ℝ) * 6378
  | 4 => (17 / 15 : ℝ) * 6378
  | 5 => (13 / 12 : ℝ) * 6378
  | 6 => (13 / 12 : ℝ) * 6378
  | 7 => (17 / 15 : ℝ) * 6378

/-- Definitional equation for `sampleOrbitalRadius`. -/
@[simp, grind =]
theorem sampleOrbitalRadius_def :
    sampleOrbitalRadius = fun j : Fin 8 ↦
      match j with
      | 0 => (13 / 12 : ℝ) * 6378
      | 1 => (13 / 12 : ℝ) * 6378
      | 2 => (13 / 12 : ℝ) * 6378
      | 3 => (13 / 12 : ℝ) * 6378
      | 4 => (17 / 15 : ℝ) * 6378
      | 5 => (13 / 12 : ℝ) * 6378
      | 6 => (13 / 12 : ℝ) * 6378
      | 7 => (17 / 15 : ℝ) * 6378 := by rfl

/-- Elevation angles of the 8-satellite multi-shell witness constellation. -/
def sampleElev : Fin 8 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => Real.arcsin 1
  | 6 => Real.arcsin 1
  | 7 => 0

/-- Definitional equation for `sampleElev`. -/
@[simp, grind =]
theorem sampleElev_def :
    sampleElev = fun j : Fin 8 ↦
      match j with
      | 0 => (0 : ℝ)
      | 1 => (0 : ℝ)
      | 2 => (0 : ℝ)
      | 3 => (0 : ℝ)
      | 4 => (0 : ℝ)
      | 5 => Real.arcsin 1
      | 6 => Real.arcsin 1
      | 7 => (0 : ℝ) := by rfl

/-- Azimuth angles of the 8-satellite multi-shell witness constellation. -/
def sampleAzim : Fin 8 → ℝ
  | 0 => Real.arcsin 1
  | 1 => 0
  | 2 => Real.arcsin (-1)
  | 3 => 0
  | 4 => Real.arcsin 1
  | 5 => Real.arcsin 1
  | 6 => Real.arcsin 1
  | 7 => 0

/-- Definitional equation for `sampleAzim`. -/
@[simp, grind =]
theorem sampleAzim_def :
    sampleAzim = fun j : Fin 8 ↦
      match j with
      | 0 => Real.arcsin 1
      | 1 => (0 : ℝ)
      | 2 => Real.arcsin (-1)
      | 3 => (0 : ℝ)
      | 4 => Real.arcsin 1
      | 5 => Real.arcsin 1
      | 6 => Real.arcsin 1
      | 7 => (0 : ℝ) := by rfl

/-- Velocity--LOS aspect angles of the 8-satellite multi-shell witness constellation. -/
def sampleAspectAngle : Fin 8 → ℝ
  | 0 => 0
  | 1 => Real.pi / 2
  | 2 => 0
  | 3 => Real.pi / 2
  | 4 => Real.pi / 2
  | 5 => 0
  | 6 => 0
  | 7 => Real.pi / 2

/-- Definitional equation for `sampleAspectAngle`. -/
@[simp, grind =]
theorem sampleAspectAngle_def :
    sampleAspectAngle = fun j : Fin 8 ↦
      match j with
      | 0 => (0 : ℝ)
      | 1 => Real.pi / 2
      | 2 => (0 : ℝ)
      | 3 => Real.pi / 2
      | 4 => Real.pi / 2
      | 5 => (0 : ℝ)
      | 6 => (0 : ℝ)
      | 7 => Real.pi / 2 := by rfl

/-- Apparent sky-motion unit vectors of the 8-satellite multi-shell witness constellation. -/
def sampleLosRateUnit : Fin 8 → Fin 3 → ℝ
  | 0 => ![0, 0, 1]
  | 1 => ![0, 0, 1]
  | 2 => ![0, 1, 0]
  | 3 => ![1, 0, 0]
  | 4 => ![0, 0, 1]
  | 5 => ![1, 0, 0]
  | 6 => ![0, 1, 0]
  | 7 => ![-1, 0, 0]

/-- Definitional equation for `sampleLosRateUnit`. -/
@[simp, grind =]
theorem sampleLosRateUnit_def :
    sampleLosRateUnit = fun j : Fin 8 ↦
      match j with
      | 0 => ![(0 : ℝ), 0, 1]
      | 1 => ![(0 : ℝ), 0, 1]
      | 2 => ![(0 : ℝ), 1, 0]
      | 3 => ![(1 : ℝ), 0, 0]
      | 4 => ![(0 : ℝ), 0, 1]
      | 5 => ![(1 : ℝ), 0, 0]
      | 6 => ![(0 : ℝ), 1, 0]
      | 7 => ![(-1 : ℝ), 0, 0] := by rfl

/-- Concrete 8-satellite multi-shell circular LEO constellation spanning two distinct circular
orbital shells (`a_low = (13 / 12) * 6378` km and `a_high = (17 / 15) * 6378` km). -/
def multiShellConstellation : Constellation 8 where
  earthRadius := 6378
  earthRadius_pos := by norm_num
  orbitalRadius := sampleOrbitalRadius
  earthRadius_lt_orbitalRadius j := by
    fin_cases j <;> simp only [sampleOrbitalRadius_def] <;> norm_num
  elev := sampleElev
  azim := sampleAzim
  aspectAngle := sampleAspectAngle
  losRateUnit := sampleLosRateUnit
  sin_elev_nonneg j := by
    fin_cases j <;> simp [sampleElev_def]
  losRateUnit_dot_self j := by
    fin_cases j <;>
      rw [dotProduct, Fin.sum_univ_three] <;>
      simp only [sampleLosRateUnit_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      norm_num
  losRateUnit_dot_losUnit j := by
    fin_cases j <;>
      simp [dotProduct, Fin.sum_univ_three, sampleLosRateUnit_def, sampleElev_def, sampleAzim_def]

@[simp, grind =]
theorem multiShellConstellation_earthRadius : multiShellConstellation.earthRadius = 6378 := by rfl

@[simp, grind =]
theorem multiShellConstellation_orbitalRadius :
    multiShellConstellation.orbitalRadius = sampleOrbitalRadius := by rfl

@[simp, grind =]
theorem multiShellConstellation_elev : multiShellConstellation.elev = sampleElev := by rfl

@[simp, grind =]
theorem multiShellConstellation_azim : multiShellConstellation.azim = sampleAzim := by rfl

@[simp, grind =]
theorem multiShellConstellation_aspectAngle :
    multiShellConstellation.aspectAngle = sampleAspectAngle := by rfl

@[simp, grind =]
theorem multiShellConstellation_losRateUnit :
    multiShellConstellation.losRateUnit = sampleLosRateUnit := by rfl

private theorem sample_normLosRate_0 :
    normLosRate 0 (12 / 13 : ℝ) 0 = 1 / 13 := by
  rw [normLosRate_def, normSlantRange_horizon, Real.cos_zero]
  have h1 : (1 - (12 / 13 : ℝ) ^ 2 * (1 - 0 ^ 2) * 1 ^ 2) = (5 / 13 : ℝ) ^ 2 := by norm_num
  have h2 : (1 - (12 / 13 : ℝ) ^ 2) = (5 / 13 : ℝ) ^ 2 := by norm_num
  rw [h1, h2, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem sample_normLosRate_cross13 :
    normLosRate 0 (12 / 13 : ℝ) (Real.pi / 2) = 1 / 5 := by
  rw [normLosRate_def, normSlantRange_horizon, Real.cos_pi_div_two]
  have h1 : (1 - (12 / 13 : ℝ) ^ 2 * (1 - 0 ^ 2) * 0 ^ 2) = (1 : ℝ) := by norm_num
  have h2 : (1 - (12 / 13 : ℝ) ^ 2) = (5 / 13 : ℝ) ^ 2 := by norm_num
  rw [h1, h2, Real.sqrt_one, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem sample_normLosRate_cross17 :
    normLosRate 0 (15 / 17 : ℝ) (Real.pi / 2) = 1 / 4 := by
  rw [normLosRate_def, normSlantRange_horizon, Real.cos_pi_div_two]
  have h1 : (1 - (15 / 17 : ℝ) ^ 2 * (1 - 0 ^ 2) * 0 ^ 2) = (1 : ℝ) := by norm_num
  have h2 : (1 - (15 / 17 : ℝ) ^ 2) = (8 / 17 : ℝ) ^ 2 := by norm_num
  rw [h1, h2, Real.sqrt_one, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem sample_normLosRate_zenith13 :
    normLosRate 1 (12 / 13 : ℝ) 0 = 1 := by
  rw [normLosRate_def, normSlantRange_zenith, Real.cos_zero]
  norm_num

private theorem sample_clock_0 :
    clockBiasSensitivity 0 (12 / 13 : ℝ) 0 = 0 := by
  rw [(clockBiasSensitivity_horizon (by norm_num) (by norm_num) 0).1, Real.sin_zero]
  ring

private theorem sample_clock_cross13 :
    clockBiasSensitivity 0 (12 / 13 : ℝ) (Real.pi / 2) = -12 / 65 := by
  rw [(clockBiasSensitivity_horizon (by norm_num) (by norm_num) (Real.pi / 2)).1,
    normSlantRange_horizon, Real.sin_pi_div_two]
  have h2 : (1 - (12 / 13 : ℝ) ^ 2) = (5 / 13 : ℝ) ^ 2 := by norm_num
  rw [h2, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem sample_clock_cross17 :
    clockBiasSensitivity 0 (15 / 17 : ℝ) (Real.pi / 2) = -15 / 68 := by
  rw [(clockBiasSensitivity_horizon (by norm_num) (by norm_num) (Real.pi / 2)).1,
    normSlantRange_horizon, Real.sin_pi_div_two]
  have h2 : (1 - (15 / 17 : ℝ) ^ 2) = (8 / 17 : ℝ) ^ 2 := by norm_num
  rw [h2, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem sample_clock_zenith13 :
    clockBiasSensitivity 1 (12 / 13 : ℝ) 0 = -1 :=
  clockBiasSensitivity_zenith (by norm_num) 0

private def shellPosScale (gLow gHigh : ℝ) : Fin 8 → ℝ
  | 0 => gLow
  | 1 => gLow
  | 2 => gLow
  | 3 => gLow
  | 4 => gHigh
  | 5 => gLow
  | 6 => gLow
  | 7 => gHigh

private def shellClockScale (eLow eHigh : ℝ) : Fin 8 → ℝ
  | 0 => eLow
  | 1 => eLow
  | 2 => eLow
  | 3 => eLow
  | 4 => eHigh
  | 5 => eLow
  | 6 => eLow
  | 7 => eHigh

private def scaledMultiShellJacobian (gLow gHigh eLow eHigh : ℝ) : Matrix (Fin 8) State8 ℝ :=
  Matrix.of fun r c ↦
    match c with
    | Sum.inl (Sum.inl (Sum.inl k)) =>
        shellPosScale gLow gHigh r *
          normLosRate (multiShellConstellation.elevSin r) (multiShellConstellation.beta r)
            (multiShellConstellation.aspectAngle r) * sampleLosRateUnit r k
    | Sum.inl (Sum.inl (Sum.inr k)) =>
        losUnitVec (sampleElev r) (sampleAzim r) k
    | Sum.inl (Sum.inr ()) => 1
    | Sum.inr () => shellClockScale eLow eHigh r * multiShellConstellation.clockBiasCol r

private theorem jacobian8_eq_scaledMultiShellJacobian :
    multiShellConstellation.jacobian8 = scaledMultiShellJacobian 1 1 1 1 := by
  ext r c
  rcases c with ((p | v) | u) | u
  · fin_cases r <;> simp [scaledMultiShellJacobian, shellPosScale]
  · fin_cases r <;> simp [scaledMultiShellJacobian]
  · cases u
    fin_cases r <;> simp [scaledMultiShellJacobian]
  · cases u
    fin_cases r <;>
      simp [Constellation.clockBiasCol_def, scaledMultiShellJacobian, shellClockScale]

private theorem jacobian8Ref_eq_scaledMultiShellJacobian (gravParam gammaRef etaRef : ℝ) :
    multiShellConstellation.jacobian8Ref gravParam gammaRef etaRef =
      scaledMultiShellJacobian
        (posScale gravParam ((13 / 12 : ℝ) * 6378) 6378 / gammaRef)
        (posScale gravParam ((17 / 15 : ℝ) * 6378) 6378 / gammaRef)
        (clockScale gravParam ((13 / 12 : ℝ) * 6378) 6378 / etaRef)
        (clockScale gravParam ((17 / 15 : ℝ) * 6378) 6378 / etaRef) := by
  ext r c
  rcases c with ((p | v) | u) | u
  · fin_cases r <;>
      simp [scaledMultiShellJacobian, shellPosScale, sampleOrbitalRadius_def]
  · fin_cases r <;> simp [scaledMultiShellJacobian]
  · cases u
    fin_cases r <;> simp [scaledMultiShellJacobian]
  · cases u
    fin_cases r <;>
      simp [Constellation.clockBiasColRef_def, scaledMultiShellJacobian, shellClockScale,
        sampleOrbitalRadius_def]

private theorem row_sum_scaledMultiShellJacobian (gLow gHigh eLow eHigh : ℝ)
    (x : State8 → ℝ) (r : Fin 8) :
    (∑ c : State8, x c * scaledMultiShellJacobian gLow gHigh eLow eHigh r c) =
      shellPosScale gLow gHigh r *
        normLosRate (multiShellConstellation.elevSin r) (multiShellConstellation.beta r)
          (multiShellConstellation.aspectAngle r) *
        (x (Sum.inl (Sum.inl (Sum.inl 0))) * sampleLosRateUnit r 0 +
          x (Sum.inl (Sum.inl (Sum.inl 1))) * sampleLosRateUnit r 1 +
          x (Sum.inl (Sum.inl (Sum.inl 2))) * sampleLosRateUnit r 2) +
      (x (Sum.inl (Sum.inl (Sum.inr 0))) * Real.cos (sampleElev r) * Real.sin (sampleAzim r) +
        x (Sum.inl (Sum.inl (Sum.inr 1))) * Real.cos (sampleElev r) * Real.cos (sampleAzim r) +
        x (Sum.inl (Sum.inl (Sum.inr 2))) * Real.sin (sampleElev r)) +
      x (Sum.inl (Sum.inr ())) +
      shellClockScale eLow eHigh r * multiShellConstellation.clockBiasCol r * x (Sum.inr ()) := by
  simp only [scaledMultiShellJacobian, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique,
    Fin.sum_univ_three, losUnitVec_zero, losUnitVec_one, losUnitVec_two]
  ring

private theorem colGram_scaledMultiShellJacobian_posDef {gLow gHigh eLow eHigh : ℝ}
    (hgLow : 0 < gLow) (hgHigh : 0 < gHigh) (heLow : 0 < eLow) (heHigh : 0 < eHigh)
    (hK : (12 / 65 : ℝ) * (68 / 15 : ℝ) * (eLow / eHigh) < 3 / 2) :
    (Matrix.colGram (scaledMultiShellJacobian gLow gHigh eLow eHigh)).PosDef := by
  rw [Matrix.colGram_posDef_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro x hx
  set p0 : ℝ := x (Sum.inl (Sum.inl (Sum.inl 0)))
  set p1 : ℝ := x (Sum.inl (Sum.inl (Sum.inl 1)))
  set p2 : ℝ := x (Sum.inl (Sum.inl (Sum.inl 2)))
  set v0 : ℝ := x (Sum.inl (Sum.inl (Sum.inr 0)))
  set v1 : ℝ := x (Sum.inl (Sum.inl (Sum.inr 1)))
  set v2 : ℝ := x (Sum.inl (Sum.inl (Sum.inr 2)))
  set d : ℝ := x (Sum.inl (Sum.inr ()))
  set b : ℝ := x (Sum.inr ())
  have hrow : ∀ r : Fin 8,
      (∑ c : State8, x c * scaledMultiShellJacobian gLow gHigh eLow eHigh r c) = 0 := fun r ↦ by
    have hr := congrFun hx r
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hr
  have heq0 : (1 / 13 : ℝ) * gLow * p2 + v0 + d = 0 := by
    have hr := hrow 0
    rw [row_sum_scaledMultiShellJacobian] at hr
    simp only [Constellation.elevSin_def, Constellation.beta_def, Constellation.clockBiasCol_def,
      multiShellConstellation_elev, multiShellConstellation_earthRadius,
      multiShellConstellation_orbitalRadius, multiShellConstellation_aspectAngle, sampleElev_def,
      sampleAzim_def, sampleAspectAngle_def, sampleOrbitalRadius_def, sampleLosRateUnit_def,
      shellPosScale, shellClockScale, Real.sin_zero, Real.cos_zero, Real.arcsin_one,
      Real.sin_pi_div_two, Real.cos_pi_div_two] at hr
    norm_num [sample_normLosRate_0, sample_clock_0] at hr
    linarith
  have heq1 : (1 / 5 : ℝ) * gLow * p2 + v1 + d - (12 / 65 : ℝ) * eLow * b = 0 := by
    have hr := hrow 1
    rw [row_sum_scaledMultiShellJacobian] at hr
    simp only [Constellation.elevSin_def, Constellation.beta_def, Constellation.clockBiasCol_def,
      multiShellConstellation_elev, multiShellConstellation_earthRadius,
      multiShellConstellation_orbitalRadius, multiShellConstellation_aspectAngle, sampleElev_def,
      sampleAzim_def, sampleAspectAngle_def, sampleOrbitalRadius_def, sampleLosRateUnit_def,
      shellPosScale, shellClockScale, Real.sin_zero, Real.cos_zero] at hr
    norm_num [sample_normLosRate_cross13, sample_clock_cross13] at hr
    linarith
  have heq2 : (1 / 13 : ℝ) * gLow * p1 - v0 + d = 0 := by
    have hr := hrow 2
    rw [row_sum_scaledMultiShellJacobian] at hr
    simp only [Constellation.elevSin_def, Constellation.beta_def, Constellation.clockBiasCol_def,
      multiShellConstellation_elev, multiShellConstellation_earthRadius,
      multiShellConstellation_orbitalRadius, multiShellConstellation_aspectAngle, sampleElev_def,
      sampleAzim_def, sampleAspectAngle_def, sampleOrbitalRadius_def, sampleLosRateUnit_def,
      shellPosScale, shellClockScale, Real.sin_zero, Real.cos_zero, Real.arcsin_neg,
      Real.arcsin_one, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two,
      Real.cos_pi_div_two] at hr
    norm_num [sample_normLosRate_0, sample_clock_0] at hr
    linarith
  have heq3 : (1 / 5 : ℝ) * gLow * p0 + v1 + d - (12 / 65 : ℝ) * eLow * b = 0 := by
    have hr := hrow 3
    rw [row_sum_scaledMultiShellJacobian] at hr
    simp only [Constellation.elevSin_def, Constellation.beta_def, Constellation.clockBiasCol_def,
      multiShellConstellation_elev, multiShellConstellation_earthRadius,
      multiShellConstellation_orbitalRadius, multiShellConstellation_aspectAngle, sampleElev_def,
      sampleAzim_def, sampleAspectAngle_def, sampleOrbitalRadius_def, sampleLosRateUnit_def,
      shellPosScale, shellClockScale, Real.sin_zero, Real.cos_zero] at hr
    norm_num [sample_normLosRate_cross13, sample_clock_cross13] at hr
    linarith
  have heq4 : (1 / 4 : ℝ) * gHigh * p2 + v0 + d - (15 / 68 : ℝ) * eHigh * b = 0 := by
    have hr := hrow 4
    rw [row_sum_scaledMultiShellJacobian] at hr
    simp only [Constellation.elevSin_def, Constellation.beta_def, Constellation.clockBiasCol_def,
      multiShellConstellation_elev, multiShellConstellation_earthRadius,
      multiShellConstellation_orbitalRadius, multiShellConstellation_aspectAngle, sampleElev_def,
      sampleAzim_def, sampleAspectAngle_def, sampleOrbitalRadius_def, sampleLosRateUnit_def,
      shellPosScale, shellClockScale, Real.sin_zero, Real.cos_zero, Real.arcsin_one,
      Real.sin_pi_div_two, Real.cos_pi_div_two] at hr
    norm_num [sample_normLosRate_cross17, sample_clock_cross17] at hr
    linarith
  have heq5 : gLow * p0 + v2 + d - eLow * b = 0 := by
    have hr := hrow 5
    rw [row_sum_scaledMultiShellJacobian] at hr
    simp only [Constellation.elevSin_def, Constellation.beta_def, Constellation.clockBiasCol_def,
      multiShellConstellation_elev, multiShellConstellation_earthRadius,
      multiShellConstellation_orbitalRadius, multiShellConstellation_aspectAngle, sampleElev_def,
      sampleAzim_def, sampleAspectAngle_def, sampleOrbitalRadius_def, sampleLosRateUnit_def,
      shellPosScale, shellClockScale, Real.arcsin_one, Real.sin_pi_div_two,
      Real.cos_pi_div_two] at hr
    norm_num [sample_normLosRate_zenith13, sample_clock_zenith13] at hr
    linarith
  have heq6 : gLow * p1 + v2 + d - eLow * b = 0 := by
    have hr := hrow 6
    rw [row_sum_scaledMultiShellJacobian] at hr
    simp only [Constellation.elevSin_def, Constellation.beta_def, Constellation.clockBiasCol_def,
      multiShellConstellation_elev, multiShellConstellation_earthRadius,
      multiShellConstellation_orbitalRadius, multiShellConstellation_aspectAngle, sampleElev_def,
      sampleAzim_def, sampleAspectAngle_def, sampleOrbitalRadius_def, sampleLosRateUnit_def,
      shellPosScale, shellClockScale, Real.arcsin_one, Real.sin_pi_div_two,
      Real.cos_pi_div_two] at hr
    norm_num [sample_normLosRate_zenith13, sample_clock_zenith13] at hr
    linarith
  have heq7 : (-1 / 4 : ℝ) * gHigh * p0 + v1 + d - (15 / 68 : ℝ) * eHigh * b = 0 := by
    have hr := hrow 7
    rw [row_sum_scaledMultiShellJacobian] at hr
    simp only [Constellation.elevSin_def, Constellation.beta_def, Constellation.clockBiasCol_def,
      multiShellConstellation_elev, multiShellConstellation_earthRadius,
      multiShellConstellation_orbitalRadius, multiShellConstellation_aspectAngle, sampleElev_def,
      sampleAzim_def, sampleAspectAngle_def, sampleOrbitalRadius_def, sampleLosRateUnit_def,
      shellPosScale, shellClockScale, Real.sin_zero, Real.cos_zero] at hr
    norm_num [sample_normLosRate_cross17, sample_clock_cross17] at hr
    linarith
  have hp01 : p0 = p1 := by
    have hdiff : gLow * (p0 - p1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hgLow.ne')
  have hp20 : p2 = p0 := by
    have hdiff : gLow * (p2 - p0) = 0 := by
      have h13 : (1 / 5 : ℝ) * (gLow * (p2 - p0)) = 0 := by linarith
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hgLow.ne')
  simp only [hp01, hp20] at heq0 heq1 heq2 heq3 heq4 heq7
  have hv0 : v0 = 0 := by linarith
  have hd_eq : d = -(1 / 13 : ℝ) * gLow * p1 := by linarith
  have hb_rel :
      (15 / 68 : ℝ) * (eHigh * b) = ((1 / 4 : ℝ) * gHigh - (1 / 13 : ℝ) * gLow) * p1 := by
    linarith
  have hb_eq : b = (68 / 15 : ℝ) * ((1 / 4 : ℝ) * gHigh - (1 / 13 : ℝ) * gLow) * p1 / eHigh := by
    field_simp [heHigh.ne']
    linarith
  set K : ℝ := (12 / 65 : ℝ) * (68 / 15 : ℝ) * (eLow / eHigh)
  have hK_pos : 0 < K := by positivity
  have hp1_prod : ((8 / 65 + K / 13) * gLow + (1 / 2 - K / 4) * gHigh) * p1 = 0 := by
    have hsub37 : ((1 / 5 : ℝ) * gLow + (1 / 4 : ℝ) * gHigh) * p1 -
        ((12 / 65 : ℝ) * eLow - (15 / 68 : ℝ) * eHigh) * b = 0 := by
      linarith
    rw [hb_eq] at hsub37
    have halg :
        ((1 / 5 : ℝ) * gLow + (1 / 4 : ℝ) * gHigh) * p1 -
            ((12 / 65 : ℝ) * eLow - (15 / 68 : ℝ) * eHigh) *
              ((68 / 15 : ℝ) * ((1 / 4 : ℝ) * gHigh - (1 / 13 : ℝ) * gLow) * p1 / eHigh) =
          ((8 / 65 + K / 13) * gLow + (1 / 2 - K / 4) * gHigh) * p1 := by
      dsimp only [K]
      field_simp [heHigh.ne']
      ring
    linarith
  have hcoeff_pos : 0 < (8 / 65 + K / 13) * gLow + (1 / 2 - K / 4) * gHigh := by
    have ht1 : 0 < (8 / 65 + K / 13) * gLow := mul_pos (by linarith) hgLow
    have ht2 : 0 < (1 / 2 - K / 4) * gHigh := mul_pos (by linarith) hgHigh
    linarith
  have hp1 : p1 = 0 := (mul_eq_zero.mp hp1_prod).resolve_left hcoeff_pos.ne'
  have hp0 : p0 = 0 := hp01.trans hp1
  have hp2 : p2 = 0 := (hp20.trans hp01).trans hp1
  rw [hp1, mul_zero, zero_add] at heq0
  rw [hp1, mul_zero] at hb_rel
  have hd : d = 0 := by linarith
  have heb0 : eHigh * b = 0 := by linarith
  have hb : b = 0 := (mul_eq_zero.mp heb0).resolve_left heHigh.ne'
  rw [hp1, mul_zero, zero_add, hd, add_zero, hb, mul_zero, sub_zero] at heq1
  have hv1 : v1 = 0 := heq1
  rw [hp0, mul_zero, zero_add, hd, add_zero, hb, mul_zero, sub_zero] at heq5
  have hv2 : v2 = 0 := heq5
  intro c
  rcases c with ((p | v) | ⟨⟩) | ⟨⟩
  · fin_cases p <;> [exact hp0; exact hp1; exact hp2]
  · fin_cases v <;> [exact hv0; exact hv1; exact hv2]
  · exact hd
  · exact hb

/-! ### 2. Main Section 7 multi-shell verification theorems -/

/-- Structural position-coupling witness (`main.tex:458`):
`multiShellConstellation.couplingPos 2 < 0`, showing `b_p = A_pᵀ *ᵥ c` is strictly nonzero. -/
theorem multiShellConstellation_couplingPos_ne_zero :
    multiShellConstellation.couplingPos ≠ 0 := by
  intro h0
  have h2 : multiShellConstellation.couplingPos 2 = 0 := congrFun h0 2
  rw [Constellation.couplingPos_eq_sum, Fin.sum_univ_eight] at h2
  have hb0 : multiShellConstellation.clockBiasCol 0 = 0 := by
    rw [Constellation.clockBiasCol_def, Constellation.elevSin_def, Constellation.beta_def]
    simp only [multiShellConstellation_elev, multiShellConstellation_earthRadius,
      multiShellConstellation_orbitalRadius, multiShellConstellation_aspectAngle, sampleElev_def,
      sampleOrbitalRadius_def, sampleAspectAngle_def, Real.sin_zero]
    norm_num [sample_clock_0]
  have hb1 : multiShellConstellation.clockBiasCol 1 = -12 / 65 := by
    rw [Constellation.clockBiasCol_def, Constellation.elevSin_def, Constellation.beta_def]
    simp only [multiShellConstellation_elev, multiShellConstellation_earthRadius,
      multiShellConstellation_orbitalRadius, multiShellConstellation_aspectAngle, sampleElev_def,
      sampleOrbitalRadius_def, sampleAspectAngle_def, Real.sin_zero]
    norm_num [sample_clock_cross13]
  have hb4 : multiShellConstellation.clockBiasCol 4 = -15 / 68 := by
    rw [Constellation.clockBiasCol_def, Constellation.elevSin_def, Constellation.beta_def]
    simp only [multiShellConstellation_elev, multiShellConstellation_earthRadius,
      multiShellConstellation_orbitalRadius, multiShellConstellation_aspectAngle, sampleElev_def,
      sampleOrbitalRadius_def, sampleAspectAngle_def, Real.sin_zero]
    norm_num [sample_clock_cross17]
  have hp1 : multiShellConstellation.posBlock 1 2 = 1 / 5 := by
    rw [Constellation.posBlock_apply, Constellation.elevSin_def, Constellation.beta_def]
    simp only [multiShellConstellation_elev, multiShellConstellation_earthRadius,
      multiShellConstellation_orbitalRadius, multiShellConstellation_aspectAngle,
      multiShellConstellation_losRateUnit, sampleElev_def, sampleOrbitalRadius_def,
      sampleAspectAngle_def, sampleLosRateUnit_def, Real.sin_zero]
    norm_num [sample_normLosRate_cross13]
  have hp4 : multiShellConstellation.posBlock 4 2 = 1 / 4 := by
    rw [Constellation.posBlock_apply, Constellation.elevSin_def, Constellation.beta_def]
    simp only [multiShellConstellation_elev, multiShellConstellation_earthRadius,
      multiShellConstellation_orbitalRadius, multiShellConstellation_aspectAngle,
      multiShellConstellation_losRateUnit, sampleElev_def, sampleOrbitalRadius_def,
      sampleAspectAngle_def, sampleLosRateUnit_def, Real.sin_zero]
    norm_num [sample_normLosRate_cross17]
  have hp2 : multiShellConstellation.posBlock 2 2 = 0 := by
    simp [Constellation.posBlock_apply, sampleLosRateUnit_def]
  have hp3 : multiShellConstellation.posBlock 3 2 = 0 := by
    simp [Constellation.posBlock_apply, sampleLosRateUnit_def]
  have hp5 : multiShellConstellation.posBlock 5 2 = 0 := by
    simp [Constellation.posBlock_apply, sampleLosRateUnit_def]
  have hp6 : multiShellConstellation.posBlock 6 2 = 0 := by
    simp [Constellation.posBlock_apply, sampleLosRateUnit_def]
  have hp7 : multiShellConstellation.posBlock 7 2 = 0 := by
    simp [Constellation.posBlock_apply, sampleLosRateUnit_def]
  rw [hb0, hb1, hb4, hp1, hp2, hp3, hp4, hp5, hp6, hp7] at h2
  norm_num at h2

/-- Complete joint non-vacuity and theoretical verification on `multiShellConstellation`
(per-satellite normalization): establishes that `multiShellConstellation` simultaneously has
positive-definite 7-state and 8-state information matrices `M_7 ≻ 0` and `M_8 ≻ 0`, strictly
positive Schur complement `S > 0`, strict interior collinearity `0 < ζ² < 1`, strict GDOP
inflation `GDOP_7 < GDOP_8`, the exact Schur inflation identity, permutation invariance of `GDOP_8`
between unpermuted `A_GDOP` and reordered `H_8`, strict clock-bias variance lower bound
`1 / d < σ_{δ_R}^2`, `r_{c,z}^2 ≤ ζ²`, and `couplingPos ≠ 0`. -/
theorem multiShellConstellation_verified :
    multiShellConstellation.gram7.PosDef ∧
    multiShellConstellation.gram8.PosDef ∧
    0 < multiShellConstellation.schurComplement ∧
    0 < multiShellConstellation.collinearityCoeff ∧
    multiShellConstellation.collinearityCoeff < 1 ∧
    multiShellConstellation.orthSchurComplement = multiShellConstellation.schurComplement ∧
    multiShellConstellation.orthCollinearityCoeff = multiShellConstellation.collinearityCoeff ∧
    multiShellConstellation.gdop7 < multiShellConstellation.gdop8 ∧
    multiShellConstellation.gdopSq8 - multiShellConstellation.gdopSq7 =
      (multiShellConstellation.lsCoeffs ⬝ᵥ multiShellConstellation.lsCoeffs + 1) /
        (multiShellConstellation.totalClockBiasSensitivity *
          (1 - multiShellConstellation.collinearityCoeff)) ∧
    multiShellConstellation.unpermutedGram8⁻¹.trace = multiShellConstellation.gdopSq8 ∧
    (∑ j : Fin 8, multiShellConstellation.clockBiasCol j ^ 2)⁻¹ <
      multiShellConstellation.clockBiasVariance ∧
    multiShellConstellation.velZClockBiasCorr ^ 2 ≤
      multiShellConstellation.collinearityCoeff ∧
    multiShellConstellation.couplingPos ≠ 0 := by
  have hM8 : multiShellConstellation.gram8.PosDef := by
    rw [Constellation.gram8_eq_colGram, jacobian8_eq_scaledMultiShellJacobian]
    exact colGram_scaledMultiShellJacobian_posDef one_pos one_pos one_pos one_pos
      (by norm_num)
  have hM8' : (Matrix.borderedGram multiShellConstellation.jacobian7
      multiShellConstellation.clockBiasCol).PosDef := by
    rwa [← Constellation.gram8_def]
  have hM7 : multiShellConstellation.gram7.PosDef := by
    rw [Constellation.gram7_def]
    exact ((Matrix.borderedGram_posDef_iff multiShellConstellation.jacobian7
      multiShellConstellation.clockBiasCol).mp hM8').1
  have hS : 0 < multiShellConstellation.schurComplement := by
    rw [Constellation.schurComplement_def, Constellation.gram7_def, Constellation.couplingVec_def,
      Constellation.totalClockBiasSensitivity_def]
    exact Matrix.schurComplement_colGram_pos_of_posDef hM8'
  have hAbove : ∃ j0 : Fin 8, 0 < Real.sin (multiShellConstellation.elev j0) :=
    ⟨5, by simp [sampleElev_def]⟩
  have hζ_pos : 0 < multiShellConstellation.collinearityCoeff :=
    multiShellConstellation.collinearityCoeff_pos_of_above_horizon hM7 hAbove
  have hζ_lt : multiShellConstellation.collinearityCoeff < 1 := by
    have hd_pos : 0 < multiShellConstellation.totalClockBiasSensitivity := by
      rw [Constellation.totalClockBiasSensitivity_eq_sum_sq]
      refine Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨5, Finset.mem_univ 5, ?_⟩
      have h5 : multiShellConstellation.clockBiasCol 5 = -1 := by
        rw [Constellation.clockBiasCol_def, Constellation.elevSin_def, Constellation.beta_def]
        simp only [multiShellConstellation_elev, multiShellConstellation_earthRadius,
          multiShellConstellation_orbitalRadius, multiShellConstellation_aspectAngle,
          sampleElev_def, sampleOrbitalRadius_def, sampleAspectAngle_def,
          Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)]
        norm_num [sample_clock_zenith13]
      rw [h5]
      norm_num
    rw [multiShellConstellation.schurComplement_eq_total_mul_one_sub_collinearityCoeff
      hd_pos.ne'] at hS
    have h1sub : 0 < 1 - multiShellConstellation.collinearityCoeff := by nlinarith
    linarith
  exact ⟨hM7, hM8, hS, hζ_pos, hζ_lt,
    multiShellConstellation.orthSchurComplement_eq_schurComplement hM7,
    multiShellConstellation.orthCollinearityCoeff_eq_collinearityCoeff hM7,
    multiShellConstellation.gdop7_lt_gdop8 hM8,
    multiShellConstellation.gdopSq8_sub_gdopSq7_eq_collinearityCoeff hM8,
    multiShellConstellation.trace_inv_unpermutedGram8_eq_gdopSq8,
    multiShellConstellation.inv_totalClockBiasSensitivity_lt_clockBiasVariance_of_above_horizon
      hM8 hAbove,
    multiShellConstellation.velZClockBiasCorr_sq_le_collinearityCoeff hM7,
    multiShellConstellation_couplingPos_ne_zero⟩

/-- Common-reference verification on `multiShellConstellation` for any gravitational parameter
`gravParam > 0` and positive reference scales `gammaRef > 0`, `etaRef > 0`: establishes joint
positive definiteness of `gram7Ref` and `gram8Ref`, permutation invariance of `Tr(gram8Ref⁻¹)`
between `unpermutedJacobian8Ref` and `jacobian8Ref`, and strict GDOP inflation under common
reference normalization. -/
theorem multiShellConstellation_ref_verified {gravParam gammaRef etaRef : ℝ}
    (hμ : 0 < gravParam) (hγ : 0 < gammaRef) (hη : 0 < etaRef) :
    (multiShellConstellation.gram7Ref gravParam gammaRef).PosDef ∧
    (multiShellConstellation.gram8Ref gravParam gammaRef etaRef).PosDef ∧
    (multiShellConstellation.unpermutedGram8Ref gravParam gammaRef etaRef)⁻¹.trace =
      (multiShellConstellation.gram8Ref gravParam gammaRef etaRef)⁻¹.trace ∧
    Real.sqrt (multiShellConstellation.gram7Ref gravParam gammaRef)⁻¹.trace <
      Real.sqrt (multiShellConstellation.gram8Ref gravParam gammaRef etaRef)⁻¹.trace := by
  set gLow : ℝ := posScale gravParam ((13 / 12 : ℝ) * 6378) 6378 / gammaRef
  set gHigh : ℝ := posScale gravParam ((17 / 15 : ℝ) * 6378) 6378 / gammaRef
  set eLow : ℝ := clockScale gravParam ((13 / 12 : ℝ) * 6378) 6378 / etaRef
  set eHigh : ℝ := clockScale gravParam ((17 / 15 : ℝ) * 6378) 6378 / etaRef
  have hgLow : 0 < gLow := div_pos (posScale_pos hμ (by norm_num) (by norm_num)) hγ
  have hgHigh : 0 < gHigh := div_pos (posScale_pos hμ (by norm_num) (by norm_num)) hγ
  have heLow : 0 < eLow := div_pos (clockScale_pos hμ (by norm_num) (by norm_num)) hη
  have heHigh : 0 < eHigh := div_pos (clockScale_pos hμ (by norm_num) (by norm_num)) hη
  have heRatio : eLow / eHigh = (8 / 5 : ℝ) * (68 / 65 : ℝ) ^ 2 := by
    dsimp only [eLow, eHigh]
    rw [clockScale_def, clockScale_def]
    field_simp [hμ.ne', hη.ne']
    ring
  have hK : (12 / 65 : ℝ) * (68 / 15 : ℝ) * (eLow / eHigh) < 3 / 2 := by
    rw [heRatio]
    norm_num
  have hM8 : (multiShellConstellation.gram8Ref gravParam gammaRef etaRef).PosDef := by
    rw [Constellation.gram8Ref_def, Matrix.borderedGram_def, ← Matrix.colGram_def,
      ← Constellation.jacobian8Ref_def, jacobian8Ref_eq_scaledMultiShellJacobian]
    exact colGram_scaledMultiShellJacobian_posDef hgLow hgHigh heLow heHigh hK
  have hM8' : (Matrix.borderedGram
      (multiShellConstellation.jacobian7Ref gravParam gammaRef)
      (multiShellConstellation.clockBiasColRef gravParam etaRef)).PosDef := by
    rwa [← Constellation.gram8Ref_def]
  have hM7 : (multiShellConstellation.gram7Ref gravParam gammaRef).PosDef := by
    rw [Constellation.gram7Ref_def]
    exact ((Matrix.borderedGram_posDef_iff
      (multiShellConstellation.jacobian7Ref gravParam gammaRef)
      (multiShellConstellation.clockBiasColRef gravParam etaRef)).mp hM8').1
  refine ⟨hM7, hM8,
    multiShellConstellation.trace_inv_unpermutedGram8Ref_eq_trace_inv_gram8Ref
      gravParam gammaRef etaRef, ?_⟩
  rw [Constellation.gram7Ref_def, Constellation.gram8Ref_def]
  exact Matrix.sqrt_trace_inv_colGram_lt hM8'

/-- Common-reference exceedance witness (`main.tex:380, 782`) on `multiShellConstellation`:
under the high-shell reference scale `η_ref = clockScale μ ((6 / 5) * 6378) 6378`, the zenith
low-shell entry exceeds unity (`1 < |c_ref^5|`) and the aggregate squared sensitivity strictly
exceeds the satellite count (`8 < ∑ j, (c_ref^j)^2`). -/
theorem multiShellConstellation_ref_exceedance_verified {gravParam : ℝ} (hμ : 0 < gravParam) :
    let etaRef := clockScale gravParam ((6 / 5 : ℝ) * 6378) 6378
    1 < |multiShellConstellation.clockBiasColRef gravParam etaRef 5| ∧
      (8 : ℝ) < ∑ j : Fin 8, multiShellConstellation.clockBiasColRef gravParam etaRef j ^ 2 := by
  intro etaRef
  have hEtaPos : 0 < etaRef := clockScale_pos hμ (by norm_num) (by norm_num)
  have hScaleLow :
      etaRef < clockScale gravParam (multiShellConstellation.orbitalRadius 5)
        multiShellConstellation.earthRadius := by
    dsimp only [etaRef]
    simp only [multiShellConstellation_orbitalRadius, multiShellConstellation_earthRadius,
      sampleOrbitalRadius_def]
    exact clockScale_lt_clockScale_of_lt hμ (by norm_num) (by norm_num) (by norm_num)
  have hz5 : multiShellConstellation.elevSin 5 = 1 := by
    rw [Constellation.elevSin_def]
    simp [sampleElev_def]
  have h1 : 1 < |multiShellConstellation.clockBiasColRef gravParam etaRef 5| :=
    multiShellConstellation.abs_clockBiasColRef_gt_one_of_zenith hEtaPos hz5 hScaleLow
  have hc5_sq : (4 : ℝ) < multiShellConstellation.clockBiasColRef gravParam etaRef 5 ^ 2 := by
    have hgt2 : (2 : ℝ) < |multiShellConstellation.clockBiasColRef gravParam etaRef 5| := by
      have hrat : clockScale gravParam ((13 / 12 : ℝ) * 6378) 6378 / etaRef =
          (12 * (12 / 13 : ℝ) ^ 2) / (5 * (5 / 6 : ℝ) ^ 2) := by
        dsimp only [etaRef]
        rw [clockScale_def, clockScale_def]
        field_simp [hμ.ne']
        ring
      rw [Constellation.clockBiasColRef_def, Constellation.clockBiasCol_def, hz5,
        clockBiasSensitivity_zenith (multiShellConstellation.beta_mem_Ioo 5).2
          (multiShellConstellation.aspectAngle 5), mul_neg_one, abs_neg]
      simp only [multiShellConstellation_orbitalRadius, multiShellConstellation_earthRadius,
        sampleOrbitalRadius_def]
      rw [abs_of_pos (div_pos (clockScale_pos hμ (by norm_num) (by norm_num)) hEtaPos), hrat]
      norm_num
    rw [← sq_abs]
    nlinarith [abs_nonneg (multiShellConstellation.clockBiasColRef gravParam etaRef 5)]
  have hc6_eq : multiShellConstellation.clockBiasColRef gravParam etaRef 6 =
      multiShellConstellation.clockBiasColRef gravParam etaRef 5 := by
    rw [Constellation.clockBiasColRef_def, Constellation.clockBiasColRef_def,
      Constellation.clockBiasCol_def, Constellation.clockBiasCol_def]
    have hz6 : multiShellConstellation.elevSin 6 = 1 := by
      rw [Constellation.elevSin_def]
      simp [sampleElev_def]
    rw [hz5, hz6, clockBiasSensitivity_zenith (multiShellConstellation.beta_mem_Ioo 5).2,
      clockBiasSensitivity_zenith (multiShellConstellation.beta_mem_Ioo 6).2]
    simp [sampleOrbitalRadius_def]
  have hsum : (8 : ℝ) < ∑ j : Fin 8,
      multiShellConstellation.clockBiasColRef gravParam etaRef j ^ 2 := by
    have hge :
        multiShellConstellation.clockBiasColRef gravParam etaRef 5 ^ 2 +
          multiShellConstellation.clockBiasColRef gravParam etaRef 6 ^ 2 ≤
        ∑ j : Fin 8, multiShellConstellation.clockBiasColRef gravParam etaRef j ^ 2 := by
      rw [Fin.sum_univ_eight]
      have h0 : 0 ≤ multiShellConstellation.clockBiasColRef gravParam etaRef 0 ^ 2 := sq_nonneg _
      have h1' : 0 ≤ multiShellConstellation.clockBiasColRef gravParam etaRef 1 ^ 2 := sq_nonneg _
      have h2 : 0 ≤ multiShellConstellation.clockBiasColRef gravParam etaRef 2 ^ 2 := sq_nonneg _
      have h3 : 0 ≤ multiShellConstellation.clockBiasColRef gravParam etaRef 3 ^ 2 := sq_nonneg _
      have h4 : 0 ≤ multiShellConstellation.clockBiasColRef gravParam etaRef 4 ^ 2 := sq_nonneg _
      have h7 : 0 ≤ multiShellConstellation.clockBiasColRef gravParam etaRef 7 ^ 2 := sq_nonneg _
      linarith
    rw [hc6_eq] at hge
    linarith
  exact ⟨h1, hsum⟩

end Papers.arxiv_2609_11296
