module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhe Zhang, Qizhen Hong, Xiaoyong Wang,
   Quanhua Sun, "RAPRAL v1.0: RAdiation Prediction using RAy tracing and Line-by-line methods
   for hypersonic air flows", arXiv:2604.11856 (v1), https://arxiv.org/abs/2604.11856v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2604_11856.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Radiative Transfer Equation and Atomic Spectral Coefficients for RAPRAL (`arXiv:2604.11856v1`)

Formalizes the steady-state radiative transfer equation (RTE) with angular scattering on $S^2$, its
local thermodynamic equilibrium (LTE) reduction, the Planck blackbody function, atomic bound-bound
emission and absorption coefficients, atomic line-broadening half-widths (Doppler, natural, Stark,
resonance, Van der Waals), Whiting's Voigt profile, and atomic bound-free and free-free continuum
coefficients under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_11856.generalRteRhs`: directional RTE right-hand side on
  `Quadrature.UnitSphere 2`, with `generalRteRhs_zero_scattering` and
  `generalRteRhs_isotropic_const`.
* `Papers.arxiv_2604_11856.planckBlackbody`,
  `Papers.arxiv_2604_11856.planckBlackbodyBoltzmann`: Planck blackbody radiance and its
  Boltzmann-ratio form (`planckBlackbody_pos`, `planckBlackbody_eq_boltzmann`).
* `Papers.arxiv_2604_11856.atomicBBEmiss`, `Papers.arxiv_2604_11856.atomicBBAbsorb`: atomic
  bound-bound emission and net absorption coefficients (`atomicBBAbsorb_eq_einstein`).
* `Papers.arxiv_2604_11856.dopplerHWHM`, `Papers.arxiv_2604_11856.naturalHWHM`,
  `Papers.arxiv_2604_11856.starkDeltaE`, `Papers.arxiv_2604_11856.starkHWHM`,
  `Papers.arxiv_2604_11856.resonanceOscillatorStrength`,
  `Papers.arxiv_2604_11856.resonanceHWHM`, `Papers.arxiv_2604_11856.vanDerWaalsHWHM`,
  `Papers.arxiv_2604_11856.lorentzHWHM`: atomic line-broadening HWHMs, instantiated on
  `sampleNitrogenBroadening`.
* `Papers.arxiv_2604_11856.voigtD`, `Papers.arxiv_2604_11856.voigtHWHM`,
  `Papers.arxiv_2604_11856.voigtProfile`: Whiting Voigt HWHM and line-shape profile, with pure
  Lorentz/Gaussian limits, HWHM bounds, center-maximum property, and positivity.
* `Papers.arxiv_2604_11856.atomicBFAbsorb`, `Papers.arxiv_2604_11856.atomicBFEmissionFactor`,
  `Papers.arxiv_2604_11856.atomicBFEmiss`, `Papers.arxiv_2604_11856.peachA1`,
  `Papers.arxiv_2604_11856.peachA2`, `Papers.arxiv_2604_11856.hydrogenicFFCrossSection`,
  `Papers.arxiv_2604_11856.sahaIonDensityRatio`, `Papers.arxiv_2604_11856.atomicFFAbsorb`,
  `Papers.arxiv_2604_11856.atomicFFEmiss`: atomic bound-free and free-free models, Kirchhoff's
  law, and positivity on `nitrogenPeachCoeffs` and `oxygenPeachCoeffs`.

## Source correspondence

* Section 2.2, Eqs. (24)–(25): `generalRteRhs`, `planckBlackbody`, `planckBlackbodyBoltzmann`.
* Section 2.2.1, Eqs. (26)–(34): `atomicBBEmiss`, `atomicBBAbsorb`, `voigtProfile`, `voigtHWHM`,
  `voigtD`, `dopplerHWHM`, `lorentzHWHM`, `naturalHWHM`, `starkDeltaE`, `starkHWHM`,
  `resonanceOscillatorStrength`, `resonanceHWHM`, `vanDerWaalsHWHM`.
* Section 2.2.1, Eqs. (35)–(44) & Table 3: `atomicBFAbsorb`, `atomicBFEmissionFactor`,
  `atomicBFEmiss`, `peachA1`, `peachA2`, `hydrogenicFFCrossSection`, `sahaIonDensityRatio`,
  `atomicFFAbsorb`, `atomicFFEmiss`.

## Formalization Notes

None in the spectral coefficient definitions of this module; see
`Papers.arxiv_2604_11856.Populations` (`sahaBoltzmann_si_cgs_conversion`) for the mixed SI/CGS
Saha–Boltzmann prefactor repeated in Eqs. (38), (39), and (43).
-/

@[expose] public section

namespace Papers.arxiv_2604_11856

/-! ### 1. General Scattering RTE on $S^2$ and LTE Reduction -/

/-- Right-hand side of the radiative transfer equation on `Quadrature.UnitSphere 2` with
normalized solid-angle probability measure `Quadrature.sphereProbMeasure 2`. -/
noncomputable def generalRteRhs (jLambda kappaLambda sigmaS intensity : ℝ)
    (phaseFn incomingIntensity : Quadrature.UnitSphere 2 → ℝ) : ℝ :=
  jLambda - kappaLambda * intensity - sigmaS * intensity +
    sigmaS * ∫ omega : Quadrature.UnitSphere 2,
      incomingIntensity omega * phaseFn omega ∂(Quadrature.sphereProbMeasure 2)

/-- Definitional unfolding of `generalRteRhs`. -/
lemma generalRteRhs_def (jLambda kappaLambda sigmaS intensity : ℝ)
    (phaseFn incomingIntensity : Quadrature.UnitSphere 2 → ℝ) :
    generalRteRhs jLambda kappaLambda sigmaS intensity phaseFn incomingIntensity =
      jLambda - kappaLambda * intensity - sigmaS * intensity +
        sigmaS * ∫ omega : Quadrature.UnitSphere 2,
          incomingIntensity omega * phaseFn omega ∂(Quadrature.sphereProbMeasure 2) := rfl

/-- Simplification rule for `generalRteRhs`. -/
@[simp, grind =]
lemma generalRteRhs_apply (jLambda kappaLambda sigmaS intensity : ℝ)
    (phaseFn incomingIntensity : Quadrature.UnitSphere 2 → ℝ) :
    generalRteRhs jLambda kappaLambda sigmaS intensity phaseFn incomingIntensity =
      jLambda - kappaLambda * intensity - sigmaS * intensity +
        sigmaS * ∫ omega : Quadrature.UnitSphere 2,
          incomingIntensity omega * phaseFn omega ∂(Quadrature.sphereProbMeasure 2) := rfl

/-- Under local thermodynamic equilibrium (`j_λ = κ_λ B_λ`) and zero scattering (`σ_{s,λ} = 0`),
`generalRteRhs` reduces to `κ_λ B_λ - κ_λ I_λ`. -/
theorem generalRteRhs_zero_scattering {jLambda kappaLambda sigmaS intensity bLambda : ℝ}
    {phaseFn incomingIntensity : Quadrature.UnitSphere 2 → ℝ}
    (hsigma : sigmaS = 0) (hlte : jLambda = kappaLambda * bLambda) :
    generalRteRhs jLambda kappaLambda sigmaS intensity phaseFn incomingIntensity =
      kappaLambda * bLambda - kappaLambda * intensity := by
  rw [generalRteRhs_apply, hsigma, hlte]
  ring

/-- When `incomingIntensity` is identically `intensity` and `phaseFn` integrates to `1` over
`Quadrature.sphereProbMeasure 2`, out-scattering and in-scattering cancel. -/
theorem generalRteRhs_isotropic_const {jLambda kappaLambda sigmaS intensity : ℝ}
    {phaseFn incomingIntensity : Quadrature.UnitSphere 2 → ℝ}
    (hinc : ∀ omega, incomingIntensity omega = intensity)
    (hphase : ∫ omega : Quadrature.UnitSphere 2,
      phaseFn omega ∂(Quadrature.sphereProbMeasure 2) = 1) :
    generalRteRhs jLambda kappaLambda sigmaS intensity phaseFn incomingIntensity =
      jLambda - kappaLambda * intensity := by
  rw [generalRteRhs_apply]
  simp_rw [hinc]
  rw [MeasureTheory.integral_const_mul, hphase]
  ring

/-! ### 2. Planck Blackbody Radiation Function -/

/-- Planck blackbody spectral radiance `B_λ` (in `W/cm²/sr/μm`) in terms of wavelength
`wavelengthNm` (nm) and electron-electronic temperature `tElec` (K). -/
noncomputable def planckBlackbody (C : RadiationConstants) (wavelengthNm tElec : ℝ) : ℝ :=
  (2 * C.h * C.c ^ 2) /
    (1e4 * (wavelengthNm * 1e-7) ^ 5 *
      (Real.exp (C.h * C.c / (wavelengthNm * 1e-7 * C.kB * tElec)) - 1))

/-- Definitional unfolding of `planckBlackbody`. -/
lemma planckBlackbody_def (C : RadiationConstants) (wavelengthNm tElec : ℝ) :
    planckBlackbody C wavelengthNm tElec =
      (2 * C.h * C.c ^ 2) /
        (1e4 * (wavelengthNm * 1e-7) ^ 5 *
          (Real.exp (C.h * C.c / (wavelengthNm * 1e-7 * C.kB * tElec)) - 1)) := rfl

/-- Simplification rule for `planckBlackbody`. -/
@[simp, grind =]
lemma planckBlackbody_apply (C : RadiationConstants) (wavelengthNm tElec : ℝ) :
    planckBlackbody C wavelengthNm tElec =
      (2 * C.h * C.c ^ 2) /
        (1e4 * (wavelengthNm * 1e-7) ^ 5 *
          (Real.exp (C.h * C.c / (wavelengthNm * 1e-7 * C.kB * tElec)) - 1)) := rfl

/-- Boltzmann-population representation of the Planck blackbody function. -/
noncomputable def planckBlackbodyBoltzmann
    (C : RadiationConstants) (wavelengthNm nLower nUpper gLower gUpper : ℝ) : ℝ :=
  (2 * C.h * C.c ^ 2) /
    (1e4 * (wavelengthNm * 1e-7) ^ 5 * ((nLower / nUpper) * (gUpper / gLower) - 1))

/-- Definitional unfolding of `planckBlackbodyBoltzmann`. -/
lemma planckBlackbodyBoltzmann_def
    (C : RadiationConstants) (wavelengthNm nLower nUpper gLower gUpper : ℝ) :
    planckBlackbodyBoltzmann C wavelengthNm nLower nUpper gLower gUpper =
      (2 * C.h * C.c ^ 2) /
        (1e4 * (wavelengthNm * 1e-7) ^ 5 * ((nLower / nUpper) * (gUpper / gLower) - 1)) := rfl

/-- Simplification rule for `planckBlackbodyBoltzmann`. -/
@[simp, grind =]
lemma planckBlackbodyBoltzmann_apply
    (C : RadiationConstants) (wavelengthNm nLower nUpper gLower gUpper : ℝ) :
    planckBlackbodyBoltzmann C wavelengthNm nLower nUpper gLower gUpper =
      (2 * C.h * C.c ^ 2) /
        (1e4 * (wavelengthNm * 1e-7) ^ 5 * ((nLower / nUpper) * (gUpper / gLower) - 1)) := rfl

/-- Strict positivity of `planckBlackbody` for positive constants, wavelength, and
temperature. -/
theorem planckBlackbody_pos {C : RadiationConstants} {wavelengthNm tElec : ℝ}
    (hC : C.IsPositive) (hw : 0 < wavelengthNm) (ht : 0 < tElec) :
    0 < planckBlackbody C wavelengthNm tElec := by
  rw [radiationConstants_isPositive_iff] at hC
  rcases hC with ⟨hh, hc, hkB, -, -, -, -⟩
  rw [planckBlackbody_apply]
  have hexp_arg : 0 < C.h * C.c / (wavelengthNm * 1e-7 * C.kB * tElec) := by positivity
  have hexp : 0 < Real.exp (C.h * C.c / (wavelengthNm * 1e-7 * C.kB * tElec)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hexp_arg)
  positivity

/-- Equivalence between `planckBlackbody` and `planckBlackbodyBoltzmann` under Boltzmann
equilibrium with transition wavenumber `deltaE = 1 / (wavelengthNm * 1e-7)`. -/
theorem planckBlackbody_eq_boltzmann
    {C : RadiationConstants} {wavelengthNm tElec nLower nUpper gLower gUpper deltaE : ℝ}
    (hgL : 0 < gLower) (hgU : 0 < gUpper)
    (hboltz : nUpper / nLower =
      (gUpper / gLower) * Real.exp (-C.h * C.c * deltaE / (C.kB * tElec)))
    (hlam : wavelengthNm * 1e-7 * deltaE = 1) :
    planckBlackbody C wavelengthNm tElec =
      planckBlackbodyBoltzmann C wavelengthNm nLower nUpper gLower gUpper := by
  have hx_eq : -C.h * C.c * deltaE / (C.kB * tElec) =
      -(C.h * C.c / (wavelengthNm * 1e-7 * C.kB * tElec)) := by
    rw [eq_one_div_of_mul_eq_one_right hlam]
    ring
  rw [hx_eq, Real.exp_neg] at hboltz
  have hexp_ne : Real.exp (C.h * C.c / (wavelengthNm * 1e-7 * C.kB * tElec)) ≠ 0 :=
    Real.exp_ne_zero _
  have hratio : (nLower / nUpper) * (gUpper / gLower) =
      Real.exp (C.h * C.c / (wavelengthNm * 1e-7 * C.kB * tElec)) := by
    calc (nLower / nUpper) * (gUpper / gLower)
        = (nUpper / nLower)⁻¹ * (gUpper / gLower) := by rw [inv_div]
      _ = ((gUpper / gLower) *
            (Real.exp (C.h * C.c / (wavelengthNm * 1e-7 * C.kB * tElec)))⁻¹)⁻¹ *
            (gUpper / gLower) := by rw [hboltz]
      _ = Real.exp (C.h * C.c / (wavelengthNm * 1e-7 * C.kB * tElec)) := by
            field_simp [hgL.ne', hgU.ne', hexp_ne]
  rw [planckBlackbody_apply, planckBlackbodyBoltzmann_apply, hratio]

/-! ### 3. Atomic Bound-Bound Emission and Absorption -/

/-- Spontaneous emission coefficient `j_λ^{b-b}` (in `W/cm³/sr/μm`) for an atomic bound-bound
transition. -/
noncomputable def atomicBBEmiss
    (C : RadiationConstants) (nUpper aUL wavelengthNm phiLambda : ℝ) : ℝ :=
  (C.h * C.c / (4 * Real.pi)) * (nUpper * aUL / (wavelengthNm * 1e-7)) * phiLambda

/-- Definitional unfolding of `atomicBBEmiss`. -/
lemma atomicBBEmiss_def (C : RadiationConstants) (nUpper aUL wavelengthNm phiLambda : ℝ) :
    atomicBBEmiss C nUpper aUL wavelengthNm phiLambda =
      (C.h * C.c / (4 * Real.pi)) * (nUpper * aUL / (wavelengthNm * 1e-7)) * phiLambda := rfl

/-- Simplification rule for `atomicBBEmiss`. -/
@[simp, grind =]
lemma atomicBBEmiss_apply (C : RadiationConstants) (nUpper aUL wavelengthNm phiLambda : ℝ) :
    atomicBBEmiss C nUpper aUL wavelengthNm phiLambda =
      (C.h * C.c / (4 * Real.pi)) * (nUpper * aUL / (wavelengthNm * 1e-7)) * phiLambda := rfl

/-- Net atomic bound-bound absorption coefficient `κ_λ^{b-b} = j_λ^{b-b} / B_λ` (in cm⁻¹). -/
noncomputable def atomicBBAbsorb
    (C : RadiationConstants) (nUpper aUL wavelengthNm phiLambda tElec : ℝ) : ℝ :=
  atomicBBEmiss C nUpper aUL wavelengthNm phiLambda / planckBlackbody C wavelengthNm tElec

/-- Definitional unfolding of `atomicBBAbsorb`. -/
lemma atomicBBAbsorb_def
    (C : RadiationConstants) (nUpper aUL wavelengthNm phiLambda tElec : ℝ) :
    atomicBBAbsorb C nUpper aUL wavelengthNm phiLambda tElec =
      atomicBBEmiss C nUpper aUL wavelengthNm phiLambda /
        planckBlackbody C wavelengthNm tElec := rfl

/-- Simplification rule for `atomicBBAbsorb`. -/
@[simp, grind =]
lemma atomicBBAbsorb_apply
    (C : RadiationConstants) (nUpper aUL wavelengthNm phiLambda tElec : ℝ) :
    atomicBBAbsorb C nUpper aUL wavelengthNm phiLambda tElec =
      atomicBBEmiss C nUpper aUL wavelengthNm phiLambda /
        planckBlackbody C wavelengthNm tElec := rfl

/-- Nonnegativity of the atomic bound-bound spontaneous emission coefficient. -/
theorem atomicBBEmiss_nonneg {C : RadiationConstants} {nUpper aUL wavelengthNm phiLambda : ℝ}
    (hC : C.IsPositive) (hnU : 0 ≤ nUpper) (ha : 0 ≤ aUL)
    (hw : 0 < wavelengthNm) (hphi : 0 ≤ phiLambda) :
    0 ≤ atomicBBEmiss C nUpper aUL wavelengthNm phiLambda := by
  rw [radiationConstants_isPositive_iff] at hC
  rcases hC with ⟨hh, hc, -, -, -, -, -⟩
  rw [atomicBBEmiss_apply]
  positivity

/-- Nonnegativity of the atomic bound-bound net absorption coefficient. -/
theorem atomicBBAbsorb_nonneg
    {C : RadiationConstants} {nUpper aUL wavelengthNm phiLambda tElec : ℝ}
    (hC : C.IsPositive) (hnU : 0 ≤ nUpper) (ha : 0 ≤ aUL)
    (hw : 0 < wavelengthNm) (hphi : 0 ≤ phiLambda) (ht : 0 < tElec) :
    0 ≤ atomicBBAbsorb C nUpper aUL wavelengthNm phiLambda tElec :=
  div_nonneg (atomicBBEmiss_nonneg hC hnU ha hw hphi) (planckBlackbody_pos hC hw ht).le

/-- Einstein absorption-minus-stimulated-emission identity under Boltzmann equilibrium. -/
theorem atomicBBAbsorb_eq_einstein
    {C : RadiationConstants}
    {nLower nUpper gLower gUpper aUL wavelengthNm phiLambda tElec deltaE : ℝ}
    (hC : C.IsPositive) (hw : 0 < wavelengthNm)
    (hnU : 0 < nUpper) (hgL : 0 < gLower) (hgU : 0 < gUpper)
    (hboltz : nUpper / nLower =
      (gUpper / gLower) * Real.exp (-C.h * C.c * deltaE / (C.kB * tElec)))
    (hlam : wavelengthNm * 1e-7 * deltaE = 1) :
    atomicBBAbsorb C nUpper aUL wavelengthNm phiLambda tElec =
      (1e4 * (wavelengthNm * 1e-7) ^ 4 / (8 * Real.pi * C.c)) *
        aUL * (nLower * (gUpper / gLower) - nUpper) * phiLambda := by
  rw [atomicBBAbsorb_apply, planckBlackbody_eq_boltzmann hgL hgU hboltz hlam,
    atomicBBEmiss_apply, planckBlackbodyBoltzmann_apply]
  rw [radiationConstants_isPositive_iff] at hC
  rcases hC with ⟨hh, hc, -, -, -, -, -⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hh.ne', hc.ne', hpi, hw.ne', hnU.ne', hgL.ne']
  ring

/-! ### 4. Line-Broadening Half-Widths and Whiting Voigt Profile -/

/-- Gaussian Doppler HWHM `λ^G = (7.16233e-7 / 2) λ (T_t / M̄)^{1/2}` (nm). -/
noncomputable def dopplerHWHM (s : BroadeningState) : ℝ :=
  (7.16233e-7 / 2) * s.wavelength * (s.tTrans / s.molarMass) ^ ((1 : ℝ) / 2)

/-- Definitional unfolding of `dopplerHWHM`. -/
lemma dopplerHWHM_def (s : BroadeningState) :
    dopplerHWHM s =
      (7.16233e-7 / 2) * s.wavelength * (s.tTrans / s.molarMass) ^ ((1 : ℝ) / 2) := rfl

/-- Simplification rule for `dopplerHWHM`. -/
@[simp, grind =]
lemma dopplerHWHM_apply (s : BroadeningState) :
    dopplerHWHM s =
      (7.16233e-7 / 2) * s.wavelength * (s.tTrans / s.molarMass) ^ ((1 : ℝ) / 2) := rfl

/-- Nonnegativity of `dopplerHWHM`. -/
theorem dopplerHWHM_nonneg {s : BroadeningState}
    (hw : 0 ≤ s.wavelength) (ht : 0 ≤ s.tTrans) (hm : 0 ≤ s.molarMass) :
    0 ≤ dopplerHWHM s := by
  rw [dopplerHWHM_apply]; positivity

/-- Strict positivity of `dopplerHWHM`. -/
theorem dopplerHWHM_pos {s : BroadeningState}
    (hw : 0 < s.wavelength) (ht : 0 < s.tTrans) (hm : 0 < s.molarMass) :
    0 < dopplerHWHM s := by
  rw [dopplerHWHM_apply]; positivity

/-- Constant natural broadening HWHM `λ^N = 5.9e-6` nm. -/
def naturalHWHM : ℝ := 5.9e-6

/-- Definitional unfolding of `naturalHWHM`. -/
lemma naturalHWHM_def : naturalHWHM = 5.9e-6 := rfl

/-- Simplification rule for `naturalHWHM`. -/
@[simp, grind =]
lemma naturalHWHM_eq : naturalHWHM = 5.9e-6 := rfl

/-- Strict positivity of `naturalHWHM`. -/
theorem naturalHWHM_pos : 0 < naturalHWHM := by
  rw [naturalHWHM_eq]; norm_num

/-- Effective ionization energy defect `ΔE_ionize = max(E_ionize - E_u, E_ionize^H / 25)`
(cm⁻¹) in the Stark broadening correlation. -/
noncomputable def starkDeltaE (s : BroadeningState) : ℝ :=
  max (s.eIonize - s.eUpper) (s.eIonizeH / 25)

/-- Definitional unfolding of `starkDeltaE`. -/
lemma starkDeltaE_def (s : BroadeningState) :
    starkDeltaE s = max (s.eIonize - s.eUpper) (s.eIonizeH / 25) := rfl

/-- Simplification rule for `starkDeltaE`. -/
@[simp, grind =]
lemma starkDeltaE_apply (s : BroadeningState) :
    starkDeltaE s = max (s.eIonize - s.eUpper) (s.eIonizeH / 25) := rfl

/-- Strict positivity of `starkDeltaE` whenever `0 < s.eIonizeH`, even when
`s.eIonize ≤ s.eUpper`. -/
theorem starkDeltaE_pos {s : BroadeningState} (hH : 0 < s.eIonizeH) :
    0 < starkDeltaE s := by
  rw [starkDeltaE_apply]
  exact lt_max_of_lt_right (div_pos hH (by norm_num))

/-- Stark broadening HWHM `λ^S` (nm). -/
noncomputable def starkHWHM (s : BroadeningState) : ℝ :=
  (1.69e3 * s.wavelength ^ 2 / (starkDeltaE s) ^ ((2623 : ℝ) / 1000)) *
    (s.tElec / 1e4) ^ ((33 : ℝ) / 100) * (s.electronDensity / 1e16)

/-- Definitional unfolding of `starkHWHM`. -/
lemma starkHWHM_def (s : BroadeningState) :
    starkHWHM s =
      (1.69e3 * s.wavelength ^ 2 / (starkDeltaE s) ^ ((2623 : ℝ) / 1000)) *
        (s.tElec / 1e4) ^ ((33 : ℝ) / 100) * (s.electronDensity / 1e16) := rfl

/-- Simplification rule for `starkHWHM`. -/
@[simp, grind =]
lemma starkHWHM_apply (s : BroadeningState) :
    starkHWHM s =
      (1.69e3 * s.wavelength ^ 2 / (starkDeltaE s) ^ ((2623 : ℝ) / 1000)) *
        (s.tElec / 1e4) ^ ((33 : ℝ) / 100) * (s.electronDensity / 1e16) := rfl

/-- Nonnegativity of `starkHWHM`. -/
theorem starkHWHM_nonneg {s : BroadeningState}
    (ht : 0 ≤ s.tElec) (hne : 0 ≤ s.electronDensity) (hH : 0 ≤ s.eIonizeH) :
    0 ≤ starkHWHM s := by
  rw [starkHWHM_apply]
  have hde : 0 ≤ starkDeltaE s := le_max_of_le_right (div_nonneg hH (by norm_num))
  positivity

/-- Strict positivity of `starkHWHM`. -/
theorem starkHWHM_pos {s : BroadeningState}
    (hw : 0 < s.wavelength) (ht : 0 < s.tElec)
    (hne : 0 < s.electronDensity) (hH : 0 < s.eIonizeH) :
    0 < starkHWHM s := by
  rw [starkHWHM_apply]
  have hde : 0 < starkDeltaE s := starkDeltaE_pos hH
  positivity

/-- Dimensionless absorption oscillator strength `f_{lu,r}` for resonance broadening. -/
noncomputable def resonanceOscillatorStrength
    (C : RadiationConstants) (s : BroadeningState) : ℝ :=
  (C.me * C.c * (s.wavelength * 1e-7) ^ 2 / (8 * Real.pi ^ 2 * C.eCharge ^ 2)) *
    (s.resGUpper / s.resGLower) * s.resEinsteinA

/-- Definitional unfolding of `resonanceOscillatorStrength`. -/
lemma resonanceOscillatorStrength_def (C : RadiationConstants) (s : BroadeningState) :
    resonanceOscillatorStrength C s =
      (C.me * C.c * (s.wavelength * 1e-7) ^ 2 / (8 * Real.pi ^ 2 * C.eCharge ^ 2)) *
        (s.resGUpper / s.resGLower) * s.resEinsteinA := rfl

/-- Simplification rule for `resonanceOscillatorStrength`. -/
@[simp, grind =]
lemma resonanceOscillatorStrength_apply (C : RadiationConstants) (s : BroadeningState) :
    resonanceOscillatorStrength C s =
      (C.me * C.c * (s.wavelength * 1e-7) ^ 2 / (8 * Real.pi ^ 2 * C.eCharge ^ 2)) *
        (s.resGUpper / s.resGLower) * s.resEinsteinA := rfl

/-- Nonnegativity of `resonanceOscillatorStrength`. -/
theorem resonanceOscillatorStrength_nonneg {C : RadiationConstants} {s : BroadeningState}
    (hme : 0 ≤ C.me) (hc : 0 ≤ C.c)
    (hgU : 0 ≤ s.resGUpper) (hgL : 0 ≤ s.resGLower) (hA : 0 ≤ s.resEinsteinA) :
    0 ≤ resonanceOscillatorStrength C s := by
  rw [resonanceOscillatorStrength_apply]; positivity

/-- Strict positivity of `resonanceOscillatorStrength`. -/
theorem resonanceOscillatorStrength_pos {C : RadiationConstants} {s : BroadeningState}
    (hC : C.IsPositive) (hw : 0 < s.wavelength)
    (hgU : 0 < s.resGUpper) (hgL : 0 < s.resGLower) (hA : 0 < s.resEinsteinA) :
    0 < resonanceOscillatorStrength C s := by
  rw [radiationConstants_isPositive_iff] at hC
  rcases hC with ⟨-, hc, -, hme, he, -, -⟩
  rw [resonanceOscillatorStrength_apply]; positivity

/-- Resonance broadening HWHM `λ^R` (nm). -/
noncomputable def resonanceHWHM (C : RadiationConstants) (s : BroadeningState) : ℝ :=
  (4.3e-28 * s.resWavelength * resonanceOscillatorStrength C s * s.groundDensity) *
    (s.gLower / s.gUpper) ^ ((1 : ℝ) / 2) * s.wavelength ^ 2

/-- Definitional unfolding of `resonanceHWHM`. -/
lemma resonanceHWHM_def (C : RadiationConstants) (s : BroadeningState) :
    resonanceHWHM C s =
      (4.3e-28 * s.resWavelength * resonanceOscillatorStrength C s * s.groundDensity) *
        (s.gLower / s.gUpper) ^ ((1 : ℝ) / 2) * s.wavelength ^ 2 := rfl

/-- Simplification rule for `resonanceHWHM`. -/
@[simp, grind =]
lemma resonanceHWHM_apply (C : RadiationConstants) (s : BroadeningState) :
    resonanceHWHM C s =
      (4.3e-28 * s.resWavelength * resonanceOscillatorStrength C s * s.groundDensity) *
        (s.gLower / s.gUpper) ^ ((1 : ℝ) / 2) * s.wavelength ^ 2 := rfl

/-- Nonnegativity of `resonanceHWHM`. -/
theorem resonanceHWHM_nonneg {C : RadiationConstants} {s : BroadeningState}
    (hme : 0 ≤ C.me) (hc : 0 ≤ C.c) (hwr : 0 ≤ s.resWavelength)
    (hrgU : 0 ≤ s.resGUpper) (hrgL : 0 ≤ s.resGLower) (hA : 0 ≤ s.resEinsteinA)
    (hn0 : 0 ≤ s.groundDensity) (hgL : 0 ≤ s.gLower) (hgU : 0 ≤ s.gUpper) :
    0 ≤ resonanceHWHM C s := by
  rw [resonanceHWHM_apply]
  have hf := resonanceOscillatorStrength_nonneg hme hc hrgU hrgL hA
  positivity

/-- Strict positivity of `resonanceHWHM`. -/
theorem resonanceHWHM_pos {C : RadiationConstants} {s : BroadeningState}
    (hC : C.IsPositive) (hw : 0 < s.wavelength) (hwr : 0 < s.resWavelength)
    (hrgU : 0 < s.resGUpper) (hrgL : 0 < s.resGLower) (hA : 0 < s.resEinsteinA)
    (hn0 : 0 < s.groundDensity) (hgL : 0 < s.gLower) (hgU : 0 < s.gUpper) :
    0 < resonanceHWHM C s := by
  rw [resonanceHWHM_apply]
  have hf := resonanceOscillatorStrength_pos hC hw hrgU hrgL hA
  positivity

/-- Van der Waals broadening HWHM `λ^W` (nm). -/
noncomputable def vanDerWaalsHWHM (s : BroadeningState) : ℝ :=
  (6.65e-29 * s.atomDensity * (2 * s.tTrans / s.molarMass) ^ ((1 : ℝ) / 2) +
    2.925e-29 * s.otherDensity * (2 * s.tTrans / s.otherMolarMass) ^ ((1 : ℝ) / 2)) *
    s.wavelength ^ 2

/-- Definitional unfolding of `vanDerWaalsHWHM`. -/
lemma vanDerWaalsHWHM_def (s : BroadeningState) :
    vanDerWaalsHWHM s =
      (6.65e-29 * s.atomDensity * (2 * s.tTrans / s.molarMass) ^ ((1 : ℝ) / 2) +
        2.925e-29 * s.otherDensity * (2 * s.tTrans / s.otherMolarMass) ^ ((1 : ℝ) / 2)) *
        s.wavelength ^ 2 := rfl

/-- Simplification rule for `vanDerWaalsHWHM`. -/
@[simp, grind =]
lemma vanDerWaalsHWHM_apply (s : BroadeningState) :
    vanDerWaalsHWHM s =
      (6.65e-29 * s.atomDensity * (2 * s.tTrans / s.molarMass) ^ ((1 : ℝ) / 2) +
        2.925e-29 * s.otherDensity * (2 * s.tTrans / s.otherMolarMass) ^ ((1 : ℝ) / 2)) *
        s.wavelength ^ 2 := rfl

/-- Nonnegativity of `vanDerWaalsHWHM`. -/
theorem vanDerWaalsHWHM_nonneg {s : BroadeningState}
    (hn : 0 ≤ s.atomDensity) (ht : 0 ≤ s.tTrans) (hm : 0 ≤ s.molarMass)
    (hno : 0 ≤ s.otherDensity) (hmo : 0 ≤ s.otherMolarMass) :
    0 ≤ vanDerWaalsHWHM s := by
  rw [vanDerWaalsHWHM_apply]; positivity

/-- Strict positivity of `vanDerWaalsHWHM`. -/
theorem vanDerWaalsHWHM_pos {s : BroadeningState}
    (hw : 0 < s.wavelength) (hn : 0 < s.atomDensity) (ht : 0 < s.tTrans) (hm : 0 < s.molarMass)
    (hno : 0 ≤ s.otherDensity) (hmo : 0 ≤ s.otherMolarMass) :
    0 < vanDerWaalsHWHM s := by
  rw [vanDerWaalsHWHM_apply]
  have h1 : 0 < 6.65e-29 * s.atomDensity * (2 * s.tTrans / s.molarMass) ^ ((1 : ℝ) / 2) := by
    positivity
  have h2 : 0 ≤ 2.925e-29 * s.otherDensity *
      (2 * s.tTrans / s.otherMolarMass) ^ ((1 : ℝ) / 2) := by positivity
  exact mul_pos (add_pos_of_pos_of_nonneg h1 h2) (by positivity)

/-- Total Lorentzian HWHM `λ^L = λ^N + λ^S + λ^R + λ^W` (nm). -/
noncomputable def lorentzHWHM (C : RadiationConstants) (s : BroadeningState) : ℝ :=
  naturalHWHM + starkHWHM s + resonanceHWHM C s + vanDerWaalsHWHM s

/-- Definitional unfolding of `lorentzHWHM`. -/
lemma lorentzHWHM_def (C : RadiationConstants) (s : BroadeningState) :
    lorentzHWHM C s = naturalHWHM + starkHWHM s + resonanceHWHM C s + vanDerWaalsHWHM s := rfl

/-- Simplification rule for `lorentzHWHM`. -/
@[simp, grind =]
lemma lorentzHWHM_apply (C : RadiationConstants) (s : BroadeningState) :
    lorentzHWHM C s = naturalHWHM + starkHWHM s + resonanceHWHM C s + vanDerWaalsHWHM s := rfl

/-- Strict positivity of `lorentzHWHM` for positive constants and nonnegative broadening
parameters. -/
theorem lorentzHWHM_pos {C : RadiationConstants} {s : BroadeningState}
    (hC : C.IsPositive) (ht : 0 ≤ s.tTrans) (hte : 0 ≤ s.tElec) (hm : 0 ≤ s.molarMass)
    (hn : 0 ≤ s.atomDensity) (hn0 : 0 ≤ s.groundDensity) (hne : 0 ≤ s.electronDensity)
    (hno : 0 ≤ s.otherDensity) (hmo : 0 ≤ s.otherMolarMass)
    (hgL : 0 ≤ s.gLower) (hgU : 0 ≤ s.gUpper) (hH : 0 ≤ s.eIonizeH)
    (hwr : 0 ≤ s.resWavelength) (hrgL : 0 ≤ s.resGLower) (hrgU : 0 ≤ s.resGUpper)
    (hA : 0 ≤ s.resEinsteinA) :
    0 < lorentzHWHM C s := by
  rw [radiationConstants_isPositive_iff] at hC
  rcases hC with ⟨-, hc, -, hme, -, -, -⟩
  rw [lorentzHWHM_apply]
  have hN := naturalHWHM_pos
  have hS := starkHWHM_nonneg hte hne hH
  have hR := resonanceHWHM_nonneg hme.le hc.le hwr hrgU hrgL hA hn0 hgL hgU
  have hW := vanDerWaalsHWHM_nonneg hn ht hm hno hmo
  linarith

/-- Dimensionless asymmetry parameter `d = (λ^L - λ^G) / (λ^L + λ^G)` in Whiting's Voigt HWHM. -/
noncomputable def voigtD (lambdaL lambdaG : ℝ) : ℝ :=
  (lambdaL - lambdaG) / (lambdaL + lambdaG)

/-- Definitional unfolding of `voigtD`. -/
lemma voigtD_def (lambdaL lambdaG : ℝ) :
    voigtD lambdaL lambdaG = (lambdaL - lambdaG) / (lambdaL + lambdaG) := rfl

/-- Simplification rule for `voigtD`. -/
@[simp, grind =]
lemma voigtD_apply (lambdaL lambdaG : ℝ) :
    voigtD lambdaL lambdaG = (lambdaL - lambdaG) / (lambdaL + lambdaG) := rfl

/-- `voigtD lambdaL lambdaG` lies in `[-1, 1]` whenever `0 ≤ lambdaL`, `0 ≤ lambdaG`, and
`0 < lambdaL + lambdaG`. -/
theorem voigtD_mem_Icc {lambdaL lambdaG : ℝ}
    (hL : 0 ≤ lambdaL) (hG : 0 ≤ lambdaG) (hsum : 0 < lambdaL + lambdaG) :
    voigtD lambdaL lambdaG ∈ Set.Icc (-1) 1 := by
  rw [Set.mem_Icc, voigtD_apply, le_div_iff₀ hsum, div_le_iff₀ hsum]
  constructor <;> linarith

/-- Whiting's analytical approximation for the Voigt HWHM `λ^V` (nm). -/
noncomputable def voigtHWHM (lambdaL lambdaG : ℝ) : ℝ :=
  (1 - 0.18121 * (1 - voigtD lambdaL lambdaG ^ 2) -
    (0.023665 * Real.exp (0.6 * voigtD lambdaL lambdaG) +
      0.00418 * Real.exp (-1.9 * voigtD lambdaL lambdaG)) *
    Real.sin (Real.pi * voigtD lambdaL lambdaG)) * (lambdaL + lambdaG)

/-- Definitional unfolding of `voigtHWHM`. -/
lemma voigtHWHM_def (lambdaL lambdaG : ℝ) :
    voigtHWHM lambdaL lambdaG =
      (1 - 0.18121 * (1 - voigtD lambdaL lambdaG ^ 2) -
        (0.023665 * Real.exp (0.6 * voigtD lambdaL lambdaG) +
          0.00418 * Real.exp (-1.9 * voigtD lambdaL lambdaG)) *
        Real.sin (Real.pi * voigtD lambdaL lambdaG)) * (lambdaL + lambdaG) := rfl

/-- Simplification rule for `voigtHWHM`. -/
@[simp, grind =]
lemma voigtHWHM_apply (lambdaL lambdaG : ℝ) :
    voigtHWHM lambdaL lambdaG =
      (1 - 0.18121 * (1 - voigtD lambdaL lambdaG ^ 2) -
        (0.023665 * Real.exp (0.6 * voigtD lambdaL lambdaG) +
          0.00418 * Real.exp (-1.9 * voigtD lambdaL lambdaG)) *
        Real.sin (Real.pi * voigtD lambdaL lambdaG)) * (lambdaL + lambdaG) := rfl

/-- Pure Lorentzian limit (`λ^G = 0`, `λ^L > 0`): `voigtHWHM lambdaL 0 = lambdaL`. -/
theorem voigtHWHM_pure_lorentz {lambdaL : ℝ} (hL : 0 < lambdaL) :
    voigtHWHM lambdaL 0 = lambdaL := by
  rw [voigtHWHM_apply, voigtD_apply, add_zero, sub_zero, div_self hL.ne']; simp

/-- Pure Gaussian limit (`λ^L = 0`, `λ^G > 0`): `voigtHWHM 0 lambdaG = lambdaG`. -/
theorem voigtHWHM_pure_gaussian {lambdaG : ℝ} (hG : 0 < lambdaG) :
    voigtHWHM 0 lambdaG = lambdaG := by
  rw [voigtHWHM_apply, voigtD_apply, zero_add, zero_sub, neg_div, div_self hG.ne']; simp

private lemma exp_point_six_le : Real.exp (0.6 : ℝ) ≤ 1.82275 := by
  have hb := Real.exp_bound (x := (0.6 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  rw [show |(0.6 : ℝ)| = 0.6 by norm_num,
    show (∑ m ∈ Finset.range 4, (0.6 : ℝ) ^ m / (m.factorial : ℝ)) = 1.816 by
      simp [Finset.sum_range_succ]; norm_num] at hb
  have hle : Real.exp 0.6 - 1.816 ≤
      (0.6 : ℝ) ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * (4 : ℕ))) :=
    le_trans (le_abs_self _) hb
  have hrem :
      (0.6 : ℝ) ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * (4 : ℕ))) = 0.00675 := by
    norm_num
  linarith

private lemma exp_neg_one_point_nine_le {d : ℝ} (hd : 0.98 ≤ d) :
    Real.exp (-1.9 * d) ≤ 0.15625 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (0.4655 : ℝ)) (by norm_num) 5
  have hexp_q : (1.5925 : ℝ) ≤ Real.exp 0.4655 :=
    le_trans (by simp [Finset.sum_range_succ]; norm_num) hsum
  have hpow : (Real.exp 0.4655) ^ 4 = Real.exp 1.862 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : (1.5925 : ℝ) ^ 4 ≤ Real.exp (1.9 * d) :=
    (pow_le_pow_left₀ (by norm_num) hexp_q 4).trans
      (hpow.symm ▸ Real.exp_le_exp.mpr (by linarith))
  rw [show -1.9 * d = -(1.9 * d) by ring, Real.exp_neg]
  exact le_trans (inv_anti₀ (by norm_num : (0 : ℝ) < 6.4) (le_trans (by norm_num) h4))
    (by norm_num)

private lemma voigt_factor_ge_nonpos {d : ℝ} (hd0 : -1 ≤ d) (hd1 : d ≤ 0) :
    (1 - d) / 2 ≤ 1 - 0.18121 * (1 - d ^ 2) -
      (0.023665 * Real.exp (0.6 * d) + 0.00418 * Real.exp (-1.9 * d)) *
        Real.sin (Real.pi * d) := by
  have hsin_nonpos : Real.sin (Real.pi * d) ≤ 0 := by
    have hpi := Real.pi_pos
    have hpos := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ -(Real.pi * d) by nlinarith) (show -(Real.pi * d) ≤ Real.pi by nlinarith)
    rw [Real.sin_neg] at hpos; linarith
  have hterm := mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ 0.023665 * Real.exp (0.6 * d) + 0.00418 * Real.exp (-1.9 * d))
    hsin_nonpos
  have hid : 1 - 0.18121 * (1 - d ^ 2) - (1 - d) / 2 =
      (1 + d) * (0.5 - 0.18121 * (1 - d)) := by ring
  have hpoly : 0 ≤ (1 + d) * (0.5 - 0.18121 * (1 - d)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private lemma voigt_factor_ge_nonneg_aux {d A : ℝ}
    (hd1 : d ≤ 1) (hA : A * 3.1416 ≤ 0.31879 - 0.18121 * d)
    (hprod : (0.023665 * Real.exp (0.6 * d) + 0.00418 * Real.exp (-1.9 * d)) *
        Real.sin (Real.pi * d) ≤ A * (3.1416 * (1 - d))) :
    (1 + d) / 2 ≤ 1 - 0.18121 * (1 - d ^ 2) -
      (0.023665 * Real.exp (0.6 * d) + 0.00418 * Real.exp (-1.9 * d)) *
        Real.sin (Real.pi * d) := by
  have hmul := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hd1)
  have hid : (1 - d) * (0.31879 - 0.18121 * d) =
      1 - 0.18121 * (1 - d ^ 2) - (1 + d) / 2 := by ring
  have hassoc : (1 - d) * (A * 3.1416) = A * (3.1416 * (1 - d)) := by ring
  linarith

private lemma voigt_factor_ge_nonneg {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (1 + d) / 2 ≤ 1 - 0.18121 * (1 - d ^ 2) -
      (0.023665 * Real.exp (0.6 * d) + 0.00418 * Real.exp (-1.9 * d)) *
        Real.sin (Real.pi * d) := by
  have hpi_pos := Real.pi_pos
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * d) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi_pos.le hd0)
      (mul_le_of_le_one_right hpi_pos.le hd1)
  have hsin_le : Real.sin (Real.pi * d) ≤ 3.1416 * (1 - d) := by
    have hsub : Real.sin (Real.pi * d) = Real.sin (Real.pi * (1 - d)) := by
      rw [← Real.sin_pi_sub (Real.pi * d), show Real.pi - Real.pi * d = Real.pi * (1 - d) by ring]
    have h1 := Real.sin_le (mul_nonneg hpi_pos.le (sub_nonneg.mpr hd1))
    have h2 := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (sub_nonneg.mpr hd1)
    linarith
  have hexp06 : Real.exp (0.6 * d) ≤ 1.82275 :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_point_six_le
  by_cases hd9 : d ≤ 0.9
  · have hexp19 : Real.exp (-1.9 * d) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact voigt_factor_ge_nonneg_aux (A := 0.023665 * 1.82275 + 0.00418) hd1 (by linarith)
      (mul_le_mul (by linarith) hsin_le hsin_nonneg (by norm_num))
  · push Not at hd9
    by_cases hd98 : d ≤ 0.98
    · have hexp_ge : (2.71 : ℝ) ≤ Real.exp (1.9 * d) := by
        have h1 := Real.add_one_le_exp (1.9 * d); linarith
      have hexp19 : Real.exp (-1.9 * d) ≤ (2.71 : ℝ)⁻¹ := by
        rw [show -1.9 * d = -(1.9 * d) by ring, Real.exp_neg]
        exact inv_anti₀ (by norm_num) hexp_ge
      exact voigt_factor_ge_nonneg_aux (A := 0.023665 * 1.82275 + 0.00418 * (2.71 : ℝ)⁻¹)
        hd1 (by linarith) (mul_le_mul (by linarith) hsin_le hsin_nonneg (by norm_num))
    · push Not at hd98
      have hexp19 : Real.exp (-1.9 * d) ≤ 0.15625 := exp_neg_one_point_nine_le hd98.le
      exact voigt_factor_ge_nonneg_aux (A := 0.023665 * 1.82275 + 0.00418 * 0.15625)
        hd1 (by linarith) (mul_le_mul (by linarith) hsin_le hsin_nonneg (by norm_num))

private lemma max_le_voigtHWHM {lambdaL lambdaG : ℝ}
    (hL : 0 ≤ lambdaL) (hG : 0 ≤ lambdaG) (hsum : 0 < lambdaL + lambdaG) :
    lambdaL ≤ voigtHWHM lambdaL lambdaG ∧ lambdaG ≤ voigtHWHM lambdaL lambdaG := by
  have hd_mem := voigtD_mem_Icc hL hG hsum
  rw [Set.mem_Icc] at hd_mem
  rcases hd_mem with ⟨hd_lo, hd_hi⟩
  set d := voigtD lambdaL lambdaG
  have hL_eq : lambdaL = ((1 + d) / 2) * (lambdaL + lambdaG) := by
    dsimp only [d]; rw [voigtD_apply]; field_simp [hsum.ne']; ring
  have hG_eq : lambdaG = ((1 - d) / 2) * (lambdaL + lambdaG) := by
    dsimp only [d]; rw [voigtD_apply]; field_simp [hsum.ne']; ring
  rw [voigtHWHM_apply]
  change lambdaL ≤ _ * (lambdaL + lambdaG) ∧ lambdaG ≤ _ * (lambdaL + lambdaG)
  rcases le_total d 0 with hd0 | hd0
  · have hf := voigt_factor_ge_nonpos hd_lo hd0
    have hfL : (1 + d) / 2 ≤ 1 - 0.18121 * (1 - d ^ 2) -
        (0.023665 * Real.exp (0.6 * d) + 0.00418 * Real.exp (-1.9 * d)) *
          Real.sin (Real.pi * d) := by linarith
    refine ⟨?_, ?_⟩
    · calc lambdaL = ((1 + d) / 2) * (lambdaL + lambdaG) := hL_eq
        _ ≤ _ := mul_le_mul_of_nonneg_right hfL hsum.le
    · calc lambdaG = ((1 - d) / 2) * (lambdaL + lambdaG) := hG_eq
        _ ≤ _ := mul_le_mul_of_nonneg_right hf hsum.le
  · have hf := voigt_factor_ge_nonneg hd0 hd_hi
    have hfG : (1 - d) / 2 ≤ 1 - 0.18121 * (1 - d ^ 2) -
        (0.023665 * Real.exp (0.6 * d) + 0.00418 * Real.exp (-1.9 * d)) *
          Real.sin (Real.pi * d) := by linarith
    refine ⟨?_, ?_⟩
    · calc lambdaL = ((1 + d) / 2) * (lambdaL + lambdaG) := hL_eq
        _ ≤ _ := mul_le_mul_of_nonneg_right hf hsum.le
    · calc lambdaG = ((1 - d) / 2) * (lambdaL + lambdaG) := hG_eq
        _ ≤ _ := mul_le_mul_of_nonneg_right hfG hsum.le

/-- Lorentzian HWHM `λ^L` is bounded above by `voigtHWHM λ^L λ^G`. -/
theorem lorentz_le_voigtHWHM {lambdaL lambdaG : ℝ}
    (hL : 0 ≤ lambdaL) (hG : 0 ≤ lambdaG) (hsum : 0 < lambdaL + lambdaG) :
    lambdaL ≤ voigtHWHM lambdaL lambdaG :=
  (max_le_voigtHWHM hL hG hsum).1

/-- Gaussian Doppler HWHM `λ^G` is bounded above by `voigtHWHM λ^L λ^G`. -/
theorem gaussian_le_voigtHWHM {lambdaL lambdaG : ℝ}
    (hL : 0 ≤ lambdaL) (hG : 0 ≤ lambdaG) (hsum : 0 < lambdaL + lambdaG) :
    lambdaG ≤ voigtHWHM lambdaL lambdaG :=
  (max_le_voigtHWHM hL hG hsum).2

/-- Strict positivity of `voigtHWHM λ^L λ^G` whenever `0 ≤ λ^L`, `0 ≤ λ^G`, and
`0 < λ^L + λ^G`. -/
theorem voigtHWHM_pos {lambdaL lambdaG : ℝ}
    (hL : 0 ≤ lambdaL) (hG : 0 ≤ lambdaG) (hsum : 0 < lambdaL + lambdaG) :
    0 < voigtHWHM lambdaL lambdaG := by
  have h1 := lorentz_le_voigtHWHM hL hG hsum
  have h2 := gaussian_le_voigtHWHM hL hG hsum
  linarith

/-- Whiting's analytical Voigt line-shape profile `φ_λ` (in μm⁻¹) for Lorentz HWHM `lambdaL`,
Doppler HWHM `lambdaG`, and nonnegative detuning `deltaLambda` (nm). -/
noncomputable def voigtProfile (lambdaL lambdaG deltaLambda : ℝ) : ℝ :=
  let lambdaV := voigtHWHM lambdaL lambdaG
  let r := lambdaL / lambdaV
  let u := deltaLambda / (2 * lambdaV)
  (1e3 / (2 * lambdaV * (1.065 + 0.447 * r + 0.058 * r ^ 2))) *
    ((1 - r) * Real.exp (-2.772 * u ^ 2) +
      lambdaL / (lambdaV * (1 + 4 * u ^ 2)) +
      0.016 * r * (1 - r) *
        (Real.exp (-0.4 * u ^ ((9 : ℝ) / 4)) - 1 / (1 + 0.1 * u ^ ((9 : ℝ) / 4))))

/-- Definitional unfolding of `voigtProfile`. -/
lemma voigtProfile_def (lambdaL lambdaG deltaLambda : ℝ) :
    voigtProfile lambdaL lambdaG deltaLambda =
      let lambdaV := voigtHWHM lambdaL lambdaG
      let r := lambdaL / lambdaV
      let u := deltaLambda / (2 * lambdaV)
      (1e3 / (2 * lambdaV * (1.065 + 0.447 * r + 0.058 * r ^ 2))) *
        ((1 - r) * Real.exp (-2.772 * u ^ 2) +
          lambdaL / (lambdaV * (1 + 4 * u ^ 2)) +
          0.016 * r * (1 - r) *
            (Real.exp (-0.4 * u ^ ((9 : ℝ) / 4)) - 1 / (1 + 0.1 * u ^ ((9 : ℝ) / 4)))) := rfl

/-- Simplification rule for `voigtProfile`. -/
@[simp, grind =]
lemma voigtProfile_apply (lambdaL lambdaG deltaLambda : ℝ) :
    voigtProfile lambdaL lambdaG deltaLambda =
      let lambdaV := voigtHWHM lambdaL lambdaG
      let r := lambdaL / lambdaV
      let u := deltaLambda / (2 * lambdaV)
      (1e3 / (2 * lambdaV * (1.065 + 0.447 * r + 0.058 * r ^ 2))) *
        ((1 - r) * Real.exp (-2.772 * u ^ 2) +
          lambdaL / (lambdaV * (1 + 4 * u ^ 2)) +
          0.016 * r * (1 - r) *
            (Real.exp (-0.4 * u ^ ((9 : ℝ) / 4)) - 1 / (1 + 0.1 * u ^ ((9 : ℝ) / 4)))) := rfl

/-- Line-center value of `voigtProfile` at zero detuning `deltaLambda = 0`. -/
theorem voigtProfile_center_eq (lambdaL lambdaG : ℝ) :
    voigtProfile lambdaL lambdaG 0 =
      1e3 / (2 * voigtHWHM lambdaL lambdaG *
        (1.065 + 0.447 * (lambdaL / voigtHWHM lambdaL lambdaG) +
          0.058 * (lambdaL / voigtHWHM lambdaL lambdaG) ^ 2)) := by
  rw [voigtProfile_apply]
  dsimp only
  rw [show (0 / (2 * voigtHWHM lambdaL lambdaG)) ^ ((9 : ℝ) / 4) = 0 by
    rw [zero_div, Real.zero_rpow (by norm_num)]]
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one, add_zero]
  ring

/-- Whiting's Voigt profile attains its maximum at line center `deltaLambda = 0` for all
nonnegative detunings `0 ≤ deltaLambda`. -/
theorem voigtProfile_center_max {lambdaL lambdaG deltaLambda : ℝ}
    (hL : 0 ≤ lambdaL) (hG : 0 ≤ lambdaG) (hsum : 0 < lambdaL + lambdaG)
    (hdelta : 0 ≤ deltaLambda) :
    voigtProfile lambdaL lambdaG deltaLambda ≤ voigtProfile lambdaL lambdaG 0 := by
  rw [voigtProfile_center_eq, voigtProfile_apply]
  dsimp only
  set lambdaV := voigtHWHM lambdaL lambdaG
  have hV : 0 < lambdaV := voigtHWHM_pos hL hG hsum
  set r := lambdaL / lambdaV
  have hr0 : 0 ≤ r := div_nonneg hL hV.le
  have hr1 : r ≤ 1 := (div_le_one hV).mpr (lorentz_le_voigtHWHM hL hG hsum)
  set u := deltaLambda / (2 * lambdaV)
  have hu0 : 0 ≤ u := div_nonneg hdelta (by positivity)
  have hpref : 0 ≤ 1e3 / (2 * lambdaV * (1.065 + 0.447 * r + 0.058 * r ^ 2)) := by positivity
  have hterm1 : (1 - r) * Real.exp (-2.772 * u ^ 2) ≤ 1 - r :=
    mul_le_of_le_one_right (sub_nonneg.mpr hr1)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
  have hterm2 : lambdaL / (lambdaV * (1 + 4 * u ^ 2)) ≤ r := by
    rw [div_mul_eq_div_div]
    exact div_le_self hr0 (le_add_of_nonneg_right (by positivity))
  have hterm3 : 0.016 * r * (1 - r) *
      (Real.exp (-0.4 * u ^ ((9 : ℝ) / 4)) - 1 / (1 + 0.1 * u ^ ((9 : ℝ) / 4))) ≤ 0 := by
    set y := u ^ ((9 : ℝ) / 4)
    have hy0 : 0 ≤ y := Real.rpow_nonneg hu0 _
    have hexp_ge : 1 + 0.1 * y ≤ Real.exp (0.4 * y) := by
      have h1 := Real.add_one_le_exp (0.4 * y); linarith
    have hexp_le : Real.exp (-0.4 * y) ≤ 1 / (1 + 0.1 * y) := by
      rw [show -0.4 * y = -(0.4 * y) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hexp_ge
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hexp_le)
  exact mul_le_of_le_one_right hpref (by linarith)

private lemma voigt_lorentz_mix_pos {r u : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hu0 : 0 ≤ u) :
    0 < r / (1 + 4 * u ^ 2) + 0.016 * r * (1 - r) *
      (Real.exp (-0.4 * u ^ ((9 : ℝ) / 4)) - 1 / (1 + 0.1 * u ^ ((9 : ℝ) / 4))) := by
  set y := u ^ ((9 : ℝ) / 4)
  have hy0 : 0 ≤ y := Real.rpow_nonneg hu0 _
  have hnum_pos : 0 < 1 + 0.1 * y - 0.016 * (1 + 4 * u ^ 2) := by
    rcases le_total u 1 with hu1 | hu1
    · have hu2 : u ^ 2 ≤ 1 := by nlinarith
      linarith
    · have hu2_le : u ^ 2 ≤ y :=
        (Real.rpow_two u).symm ▸ Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      linarith
  have hdiff : r / (1 + 4 * u ^ 2) - 0.016 * r / (1 + 0.1 * y) =
      r * (1 + 0.1 * y - 0.016 * (1 + 4 * u ^ 2)) /
        ((1 + 4 * u ^ 2) * (1 + 0.1 * y)) := by field_simp
  have hpos_diff : 0 < r / (1 + 4 * u ^ 2) - 0.016 * r / (1 + 0.1 * y) := by
    rw [hdiff]; positivity
  have hexp_pos : 0 < Real.exp (-0.4 * y) := Real.exp_pos _
  have h1 : -(1 / (1 + 0.1 * y)) ≤ Real.exp (-0.4 * y) - 1 / (1 + 0.1 * y) := by linarith
  have h2 : 0 ≤ 0.016 * r * (1 - r) := by positivity
  have h3 : 0.016 * r * (1 - r) ≤ 0.016 * r := by nlinarith
  have h4 : -(0.016 * r * (1 - r)) / (1 + 0.1 * y) ≤
      0.016 * r * (1 - r) * (Real.exp (-0.4 * y) - 1 / (1 + 0.1 * y)) := by
    have h4' : -(0.016 * r * (1 - r)) * (1 / (1 + 0.1 * y)) ≤
        0.016 * r * (1 - r) * (Real.exp (-0.4 * y) - 1 / (1 + 0.1 * y)) := by nlinarith
    have heq : -(0.016 * r * (1 - r)) / (1 + 0.1 * y) =
        -(0.016 * r * (1 - r)) * (1 / (1 + 0.1 * y)) := by ring
    linarith
  have h5 : -(0.016 * r) / (1 + 0.1 * y) ≤ -(0.016 * r * (1 - r)) / (1 + 0.1 * y) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h6 : -(0.016 * r) / (1 + 0.1 * y) = -(0.016 * r / (1 + 0.1 * y)) := by ring
  linarith

/-- Strict positivity of `voigtProfile` for all nonnegative detunings `0 ≤ deltaLambda` whenever
`0 ≤ λ^L`, `0 ≤ λ^G`, and `0 < λ^L + λ^G`. -/
theorem voigtProfile_pos {lambdaL lambdaG deltaLambda : ℝ}
    (hL : 0 ≤ lambdaL) (hG : 0 ≤ lambdaG) (hsum : 0 < lambdaL + lambdaG)
    (hdelta : 0 ≤ deltaLambda) :
    0 < voigtProfile lambdaL lambdaG deltaLambda := by
  rw [voigtProfile_apply]
  dsimp only
  set lambdaV := voigtHWHM lambdaL lambdaG
  have hV : 0 < lambdaV := voigtHWHM_pos hL hG hsum
  set r := lambdaL / lambdaV
  have hr0 : 0 ≤ r := div_nonneg hL hV.le
  have hr1 : r ≤ 1 := (div_le_one hV).mpr (lorentz_le_voigtHWHM hL hG hsum)
  set u := deltaLambda / (2 * lambdaV)
  have hu0 : 0 ≤ u := div_nonneg hdelta (by positivity)
  have hpref : 0 < 1e3 / (2 * lambdaV * (1.065 + 0.447 * r + 0.058 * r ^ 2)) := by positivity
  have hdiv : lambdaL / (lambdaV * (1 + 4 * u ^ 2)) = r / (1 + 4 * u ^ 2) :=
    div_mul_eq_div_div _ _ _
  rw [hdiv]
  refine mul_pos hpref ?_
  rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
  · rw [← hr_eq]
    simp only [sub_zero, one_mul, zero_div, mul_zero, zero_mul, add_zero]
    exact Real.exp_pos _
  · have h1 : 0 ≤ (1 - r) * Real.exp (-2.772 * u ^ 2) := by positivity
    have h23 := voigt_lorentz_mix_pos hr_pos hr1 hu0
    linarith

/-- Nonnegativity of `voigtProfile` for all nonnegative detunings `0 ≤ deltaLambda`. -/
theorem voigtProfile_nonneg {lambdaL lambdaG deltaLambda : ℝ}
    (hL : 0 ≤ lambdaL) (hG : 0 ≤ lambdaG) (hsum : 0 < lambdaL + lambdaG)
    (hdelta : 0 ≤ deltaLambda) :
    0 ≤ voigtProfile lambdaL lambdaG deltaLambda :=
  (voigtProfile_pos hL hG hsum hdelta).le

/-- Instantiation and strict positivity of all atomic line-broadening half-widths, Whiting Voigt
HWHM, and line-center Voigt profile on `sampleNitrogenBroadening` with `cgsConstants`. -/
theorem sampleNitrogenBroadening_widths_pos :
    0 < dopplerHWHM sampleNitrogenBroadening ∧
      0 < starkDeltaE sampleNitrogenBroadening ∧
      0 < starkHWHM sampleNitrogenBroadening ∧
      0 < resonanceOscillatorStrength cgsConstants sampleNitrogenBroadening ∧
      0 < resonanceHWHM cgsConstants sampleNitrogenBroadening ∧
      0 < vanDerWaalsHWHM sampleNitrogenBroadening ∧
      0 < lorentzHWHM cgsConstants sampleNitrogenBroadening ∧
      0 < voigtHWHM (lorentzHWHM cgsConstants sampleNitrogenBroadening)
        (dopplerHWHM sampleNitrogenBroadening) ∧
      0 < voigtProfile (lorentzHWHM cgsConstants sampleNitrogenBroadening)
        (dopplerHWHM sampleNitrogenBroadening) 0 := by
  have hC := isPositive_cgsConstants
  have hw : 0 < sampleNitrogenBroadening.wavelength := by change (0 : ℝ) < 746.83; norm_num
  have ht : 0 < sampleNitrogenBroadening.tTrans := by change (0 : ℝ) < 18069.1; norm_num
  have hte : 0 < sampleNitrogenBroadening.tElec := by change (0 : ℝ) < 17202.0; norm_num
  have hm : 0 < sampleNitrogenBroadening.molarMass := by change (0 : ℝ) < 14.007; norm_num
  have hn : 0 < sampleNitrogenBroadening.atomDensity := by
    change (0 : ℝ) < 1.6063272e18; norm_num
  have hn0 : 0 < sampleNitrogenBroadening.groundDensity := by change (0 : ℝ) < 1.5e18; norm_num
  have hne : 0 < sampleNitrogenBroadening.electronDensity := by
    change (0 : ℝ) < 1.6e17; norm_num
  have hno : 0 ≤ sampleNitrogenBroadening.otherDensity := by change (0 : ℝ) ≤ 1.0e17; norm_num
  have hmo : 0 ≤ sampleNitrogenBroadening.otherMolarMass := by change (0 : ℝ) ≤ 16.0; norm_num
  have hgL : 0 < sampleNitrogenBroadening.gLower := by change (0 : ℝ) < 4; norm_num
  have hgU : 0 < sampleNitrogenBroadening.gUpper := by change (0 : ℝ) < 2; norm_num
  have hH : 0 < sampleNitrogenBroadening.eIonizeH := by change (0 : ℝ) < 109678.77; norm_num
  have hwr : 0 < sampleNitrogenBroadening.resWavelength := by change (0 : ℝ) < 120.0; norm_num
  have hrgL : 0 < sampleNitrogenBroadening.resGLower := by change (0 : ℝ) < 4; norm_num
  have hrgU : 0 < sampleNitrogenBroadening.resGUpper := by change (0 : ℝ) < 6; norm_num
  have hA : 0 < sampleNitrogenBroadening.resEinsteinA := by change (0 : ℝ) < 4.0e8; norm_num
  have hD := dopplerHWHM_pos hw ht hm
  have hL := lorentzHWHM_pos hC ht.le hte.le hm.le hn.le hn0.le hne.le hno hmo
    hgL.le hgU.le hH.le hwr.le hrgL.le hrgU.le hA.le
  have hsum := add_pos hL hD
  exact ⟨hD, starkDeltaE_pos hH, starkHWHM_pos hw hte hne hH,
    resonanceOscillatorStrength_pos hC hw hrgU hrgL hA,
    resonanceHWHM_pos hC hw hwr hrgU hrgL hA hn0 hgL hgU,
    vanDerWaalsHWHM_pos hw hn ht hm hno hmo, hL, voigtHWHM_pos hL.le hD.le hsum,
    voigtProfile_pos hL.le hD.le hsum le_rfl⟩

/-! ### 5. Atomic Bound-Free and Free-Free Continuum Radiation -/

/-- Atomic bound-free absorption coefficient `κ_λ^{b-f} = N_i σ_λ^{b-f}` (cm⁻¹). -/
def atomicBFAbsorb (nBound sigmaBF : ℝ) : ℝ := nBound * sigmaBF

/-- Definitional unfolding of `atomicBFAbsorb`. -/
lemma atomicBFAbsorb_def (nBound sigmaBF : ℝ) :
    atomicBFAbsorb nBound sigmaBF = nBound * sigmaBF := rfl

/-- Simplification rule for `atomicBFAbsorb`. -/
@[simp, grind =]
lemma atomicBFAbsorb_apply (nBound sigmaBF : ℝ) :
    atomicBFAbsorb nBound sigmaBF = nBound * sigmaBF := rfl

/-- Nonnegativity of `atomicBFAbsorb`. -/
theorem atomicBFAbsorb_nonneg {nBound sigmaBF : ℝ} (hn : 0 ≤ nBound) (hs : 0 ≤ sigmaBF) :
    0 ≤ atomicBFAbsorb nBound sigmaBF := mul_nonneg hn hs

/-- Atomic bound-free radiative recombination emission factor `ξ_{λ,i}^{b-f}`
(in `W·cm³/sr/μm`). -/
noncomputable def atomicBFEmissionFactor
    (C : RadiationConstants)
    (wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon : ℝ) : ℝ :=
  planckBlackbody C wavelengthNm tElec * sigmaBF *
    (1e6 * (C.h ^ 2 / (2 * Real.pi * C.me * 1e-3 * C.kB * tElec)) ^ ((3 : ℝ) / 2) *
      (gLevel * Real.exp (-C.h * C.c * (eLevel - eIonize) / (C.kB * tElec)) / (2 * qIon)))

/-- Definitional unfolding of `atomicBFEmissionFactor`. -/
lemma atomicBFEmissionFactor_def
    (C : RadiationConstants) (wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon : ℝ) :
    atomicBFEmissionFactor C wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon =
      planckBlackbody C wavelengthNm tElec * sigmaBF *
        (1e6 * (C.h ^ 2 / (2 * Real.pi * C.me * 1e-3 * C.kB * tElec)) ^ ((3 : ℝ) / 2) *
          (gLevel * Real.exp (-C.h * C.c * (eLevel - eIonize) / (C.kB * tElec)) /
            (2 * qIon))) := rfl

/-- Simplification rule for `atomicBFEmissionFactor`. -/
@[simp, grind =]
lemma atomicBFEmissionFactor_apply
    (C : RadiationConstants) (wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon : ℝ) :
    atomicBFEmissionFactor C wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon =
      planckBlackbody C wavelengthNm tElec * sigmaBF *
        (1e6 * (C.h ^ 2 / (2 * Real.pi * C.me * 1e-3 * C.kB * tElec)) ^ ((3 : ℝ) / 2) *
          (gLevel * Real.exp (-C.h * C.c * (eLevel - eIonize) / (C.kB * tElec)) /
            (2 * qIon))) := rfl

/-- Nonnegativity of `atomicBFEmissionFactor`. -/
theorem atomicBFEmissionFactor_nonneg
    {C : RadiationConstants} {wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon : ℝ}
    (hC : C.IsPositive) (hw : 0 < wavelengthNm) (ht : 0 < tElec)
    (hs : 0 ≤ sigmaBF) (hg : 0 ≤ gLevel) (hq : 0 ≤ qIon) :
    0 ≤ atomicBFEmissionFactor C wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon := by
  have hB := (planckBlackbody_pos hC hw ht).le
  rw [radiationConstants_isPositive_iff] at hC
  rcases hC with ⟨hh, -, hkB, hme, -, -, -⟩
  rw [atomicBFEmissionFactor_apply]; positivity

/-- Atomic bound-free continuum emission coefficient `j_{λ,i}^{b-f} = N_+ N_{e^-} ξ_{λ,i}^{b-f}`
(in `W/cm³/sr/μm`). -/
noncomputable def atomicBFEmiss
    (C : RadiationConstants)
    (nIon nElec wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon : ℝ) : ℝ :=
  nIon * nElec * atomicBFEmissionFactor C wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon

/-- Definitional unfolding of `atomicBFEmiss`. -/
lemma atomicBFEmiss_def
    (C : RadiationConstants)
    (nIon nElec wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon : ℝ) :
    atomicBFEmiss C nIon nElec wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon =
      nIon * nElec *
        atomicBFEmissionFactor C wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon := rfl

/-- Simplification rule for `atomicBFEmiss`. -/
@[simp, grind =]
lemma atomicBFEmiss_apply
    (C : RadiationConstants)
    (nIon nElec wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon : ℝ) :
    atomicBFEmiss C nIon nElec wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon =
      nIon * nElec *
        atomicBFEmissionFactor C wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon := rfl

/-- Nonnegativity of `atomicBFEmiss`. -/
theorem atomicBFEmiss_nonneg
    {C : RadiationConstants}
    {nIon nElec wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon : ℝ}
    (hC : C.IsPositive) (hnI : 0 ≤ nIon) (hnE : 0 ≤ nElec)
    (hw : 0 < wavelengthNm) (ht : 0 < tElec)
    (hs : 0 ≤ sigmaBF) (hg : 0 ≤ gLevel) (hq : 0 ≤ qIon) :
    0 ≤ atomicBFEmiss C nIon nElec wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon :=
  mul_nonneg (mul_nonneg hnI hnE) (atomicBFEmissionFactor_nonneg hC hw ht hs hg hq)

/-- Kirchhoff's law for atomic bound-free radiation under Saha-Boltzmann equilibrium:
`j_{λ,i}^{b-f} = B_λ κ_{λ,i}^{b-f}`. -/
theorem atomicBF_kirchhoff_lte
    {C : RadiationConstants}
    {nBound nIon nElec wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon : ℝ}
    (hsaha : nBound = nIon * nElec *
      (1e6 * (C.h ^ 2 / (2 * Real.pi * C.me * 1e-3 * C.kB * tElec)) ^ ((3 : ℝ) / 2) *
        (gLevel * Real.exp (-C.h * C.c * (eLevel - eIonize) / (C.kB * tElec)) / (2 * qIon)))) :
    atomicBFEmiss C nIon nElec wavelengthNm sigmaBF tElec gLevel eLevel eIonize qIon =
      planckBlackbody C wavelengthNm tElec * atomicBFAbsorb nBound sigmaBF := by
  rw [atomicBFEmiss_apply, atomicBFEmissionFactor_apply, atomicBFAbsorb_apply, hsaha]
  ring

/-- Peach free-free fitting function `A_1(T_ee) = c_1 + c_2 exp(-c_3 T_ee)` (in cm⁵). -/
noncomputable def peachA1 (coeffs : PeachFitCoeffs) (tElec : ℝ) : ℝ :=
  coeffs.c1 + coeffs.c2 * Real.exp (-coeffs.c3 * tElec)

/-- Definitional unfolding of `peachA1`. -/
lemma peachA1_def (coeffs : PeachFitCoeffs) (tElec : ℝ) :
    peachA1 coeffs tElec = coeffs.c1 + coeffs.c2 * Real.exp (-coeffs.c3 * tElec) := rfl

/-- Simplification rule for `peachA1`. -/
@[simp, grind =]
lemma peachA1_apply (coeffs : PeachFitCoeffs) (tElec : ℝ) :
    peachA1 coeffs tElec = coeffs.c1 + coeffs.c2 * Real.exp (-coeffs.c3 * tElec) := rfl

/-- Peach free-free fitting function
`A_2(T_ee) = c_4 + c_5 exp(-c_6 T_ee) + c_7 exp(-c_8 T_ee)` (in cm⁵). -/
noncomputable def peachA2 (coeffs : PeachFitCoeffs) (tElec : ℝ) : ℝ :=
  coeffs.c4 + coeffs.c5 * Real.exp (-coeffs.c6 * tElec) +
    coeffs.c7 * Real.exp (-coeffs.c8 * tElec)

/-- Definitional unfolding of `peachA2`. -/
lemma peachA2_def (coeffs : PeachFitCoeffs) (tElec : ℝ) :
    peachA2 coeffs tElec =
      coeffs.c4 + coeffs.c5 * Real.exp (-coeffs.c6 * tElec) +
        coeffs.c7 * Real.exp (-coeffs.c8 * tElec) := rfl

/-- Simplification rule for `peachA2`. -/
@[simp, grind =]
lemma peachA2_apply (coeffs : PeachFitCoeffs) (tElec : ℝ) :
    peachA2 coeffs tElec =
      coeffs.c4 + coeffs.c5 * Real.exp (-coeffs.c6 * tElec) +
        coeffs.c7 * Real.exp (-coeffs.c8 * tElec) := rfl

/-- Hydrogenic free-free absorption cross section `σ_λ^{H,f-f}` (in cm⁵) with
`σ = 91.1267 / λ` and effective charge `z = l + 1`. -/
noncomputable def hydrogenicFFCrossSection
    (coeffs : PeachFitCoeffs) (z wavelengthNm tElec : ℝ) : ℝ :=
  let sigma := 91.1267 / wavelengthNm
  (peachA1 coeffs tElec / sigma + peachA2 coeffs tElec) / (z ^ 4 * sigma ^ 3 * 1e40)

/-- Definitional unfolding of `hydrogenicFFCrossSection`. -/
lemma hydrogenicFFCrossSection_def
    (coeffs : PeachFitCoeffs) (z wavelengthNm tElec : ℝ) :
    hydrogenicFFCrossSection coeffs z wavelengthNm tElec =
      let sigma := 91.1267 / wavelengthNm
      (peachA1 coeffs tElec / sigma + peachA2 coeffs tElec) / (z ^ 4 * sigma ^ 3 * 1e40) := rfl

/-- Simplification rule for `hydrogenicFFCrossSection`. -/
@[simp, grind =]
lemma hydrogenicFFCrossSection_apply
    (coeffs : PeachFitCoeffs) (z wavelengthNm tElec : ℝ) :
    hydrogenicFFCrossSection coeffs z wavelengthNm tElec =
      let sigma := 91.1267 / wavelengthNm
      (peachA1 coeffs tElec / sigma + peachA2 coeffs tElec) / (z ^ 4 * sigma ^ 3 * 1e40) := rfl

/-- Strict positivity of `hydrogenicFFCrossSection`. -/
theorem hydrogenicFFCrossSection_pos
    {coeffs : PeachFitCoeffs} {z wavelengthNm tElec : ℝ}
    (hz : 0 < z) (hw : 0 < wavelengthNm)
    (hA1 : 0 < peachA1 coeffs tElec) (hA2 : 0 < peachA2 coeffs tElec) :
    0 < hydrogenicFFCrossSection coeffs z wavelengthNm tElec := by
  rw [hydrogenicFFCrossSection_apply]
  have hsigma : 0 < 91.1267 / wavelengthNm := by positivity
  positivity

/-- Saha-Boltzmann equilibrium ion-to-parent density ratio `N_+ N_{e^-} / N_a` (in cm⁻³). -/
noncomputable def sahaIonDensityRatio
    (C : RadiationConstants) (tElec qUpper qLower eIonize : ℝ) : ℝ :=
  (1 / (1e6 * (C.h ^ 2 / (2 * Real.pi * C.me * 1e-3 * C.kB * tElec)) ^ ((3 : ℝ) / 2))) *
    (2 * qUpper / qLower) * Real.exp (-C.h * C.c * eIonize / (C.kB * tElec))

/-- Definitional unfolding of `sahaIonDensityRatio`. -/
lemma sahaIonDensityRatio_def
    (C : RadiationConstants) (tElec qUpper qLower eIonize : ℝ) :
    sahaIonDensityRatio C tElec qUpper qLower eIonize =
      (1 / (1e6 * (C.h ^ 2 / (2 * Real.pi * C.me * 1e-3 * C.kB * tElec)) ^ ((3 : ℝ) / 2))) *
        (2 * qUpper / qLower) * Real.exp (-C.h * C.c * eIonize / (C.kB * tElec)) := rfl

/-- Simplification rule for `sahaIonDensityRatio`. -/
@[simp, grind =]
lemma sahaIonDensityRatio_apply
    (C : RadiationConstants) (tElec qUpper qLower eIonize : ℝ) :
    sahaIonDensityRatio C tElec qUpper qLower eIonize =
      (1 / (1e6 * (C.h ^ 2 / (2 * Real.pi * C.me * 1e-3 * C.kB * tElec)) ^ ((3 : ℝ) / 2))) *
        (2 * qUpper / qLower) * Real.exp (-C.h * C.c * eIonize / (C.kB * tElec)) := rfl

/-- Strict positivity of `sahaIonDensityRatio`. -/
theorem sahaIonDensityRatio_pos
    {C : RadiationConstants} {tElec qUpper qLower eIonize : ℝ}
    (hC : C.IsPositive) (ht : 0 < tElec) (hqU : 0 < qUpper) (hqL : 0 < qLower) :
    0 < sahaIonDensityRatio C tElec qUpper qLower eIonize := by
  rw [radiationConstants_isPositive_iff] at hC
  rcases hC with ⟨hh, -, hkB, hme, -, -, -⟩
  rw [sahaIonDensityRatio_apply]; positivity

/-- Volumetric atomic free-free (bremsstrahlung) absorption coefficient `κ_λ^{f-f}` (in cm⁻¹). -/
noncomputable def atomicFFAbsorb
    (coeffs : PeachFitCoeffs)
    (nAtom nIon nElec z wavelengthNm tElec normFactorD : ℝ) : ℝ :=
  nAtom * ((nIon * nElec / nAtom) *
    hydrogenicFFCrossSection coeffs z wavelengthNm tElec * (1 + normFactorD))

/-- Definitional unfolding of `atomicFFAbsorb`. -/
lemma atomicFFAbsorb_def
    (coeffs : PeachFitCoeffs)
    (nAtom nIon nElec z wavelengthNm tElec normFactorD : ℝ) :
    atomicFFAbsorb coeffs nAtom nIon nElec z wavelengthNm tElec normFactorD =
      nAtom * ((nIon * nElec / nAtom) *
        hydrogenicFFCrossSection coeffs z wavelengthNm tElec * (1 + normFactorD)) := rfl

/-- Simplification rule for `atomicFFAbsorb`. -/
@[simp, grind =]
lemma atomicFFAbsorb_apply
    (coeffs : PeachFitCoeffs)
    (nAtom nIon nElec z wavelengthNm tElec normFactorD : ℝ) :
    atomicFFAbsorb coeffs nAtom nIon nElec z wavelengthNm tElec normFactorD =
      nAtom * ((nIon * nElec / nAtom) *
        hydrogenicFFCrossSection coeffs z wavelengthNm tElec * (1 + normFactorD)) := rfl

/-- Cancellation of the target-particle density `N_a` in `atomicFFAbsorb` when `N_a ≠ 0`. -/
theorem atomicFFAbsorb_cancel_neutral
    {coeffs : PeachFitCoeffs}
    {nAtom nIon nElec z wavelengthNm tElec normFactorD : ℝ} (hnA : nAtom ≠ 0) :
    atomicFFAbsorb coeffs nAtom nIon nElec z wavelengthNm tElec normFactorD =
      nIon * nElec * hydrogenicFFCrossSection coeffs z wavelengthNm tElec *
        (1 + normFactorD) := by
  rw [atomicFFAbsorb_apply]; field_simp [hnA]

/-- Representation of `atomicFFAbsorb` under Saha ionization equilibrium. -/
theorem atomicFFAbsorb_saha
    {C : RadiationConstants} {coeffs : PeachFitCoeffs}
    {nAtom nIon nElec z wavelengthNm tElec normFactorD qUpper qLower eIonize : ℝ}
    (hsaha : nIon * nElec / nAtom = sahaIonDensityRatio C tElec qUpper qLower eIonize) :
    atomicFFAbsorb coeffs nAtom nIon nElec z wavelengthNm tElec normFactorD =
      nAtom * sahaIonDensityRatio C tElec qUpper qLower eIonize *
        hydrogenicFFCrossSection coeffs z wavelengthNm tElec * (1 + normFactorD) := by
  rw [atomicFFAbsorb_apply, hsaha]; ring

/-- Nonnegativity of `atomicFFAbsorb`. -/
theorem atomicFFAbsorb_nonneg
    {coeffs : PeachFitCoeffs}
    {nAtom nIon nElec z wavelengthNm tElec normFactorD : ℝ}
    (hnA : 0 ≤ nAtom) (hnI : 0 ≤ nIon) (hnE : 0 ≤ nElec)
    (hsigma : 0 ≤ hydrogenicFFCrossSection coeffs z wavelengthNm tElec)
    (hD : 0 ≤ 1 + normFactorD) :
    0 ≤ atomicFFAbsorb coeffs nAtom nIon nElec z wavelengthNm tElec normFactorD := by
  rw [atomicFFAbsorb_apply]; positivity

/-- Atomic free-free continuum emission coefficient `j_λ^{f-f} = B_λ κ_λ^{f-f}`
(in `W/cm³/sr/μm`) via Kirchhoff's law. -/
noncomputable def atomicFFEmiss
    (C : RadiationConstants) (coeffs : PeachFitCoeffs)
    (nAtom nIon nElec z wavelengthNm tElec normFactorD : ℝ) : ℝ :=
  planckBlackbody C wavelengthNm tElec *
    atomicFFAbsorb coeffs nAtom nIon nElec z wavelengthNm tElec normFactorD

/-- Definitional unfolding of `atomicFFEmiss`. -/
lemma atomicFFEmiss_def
    (C : RadiationConstants) (coeffs : PeachFitCoeffs)
    (nAtom nIon nElec z wavelengthNm tElec normFactorD : ℝ) :
    atomicFFEmiss C coeffs nAtom nIon nElec z wavelengthNm tElec normFactorD =
      planckBlackbody C wavelengthNm tElec *
        atomicFFAbsorb coeffs nAtom nIon nElec z wavelengthNm tElec normFactorD := rfl

/-- Simplification rule for `atomicFFEmiss`. -/
@[simp, grind =]
lemma atomicFFEmiss_apply
    (C : RadiationConstants) (coeffs : PeachFitCoeffs)
    (nAtom nIon nElec z wavelengthNm tElec normFactorD : ℝ) :
    atomicFFEmiss C coeffs nAtom nIon nElec z wavelengthNm tElec normFactorD =
      planckBlackbody C wavelengthNm tElec *
        atomicFFAbsorb coeffs nAtom nIon nElec z wavelengthNm tElec normFactorD := rfl

/-- Nonnegativity of `atomicFFEmiss`. -/
theorem atomicFFEmiss_nonneg
    {C : RadiationConstants} {coeffs : PeachFitCoeffs}
    {nAtom nIon nElec z wavelengthNm tElec normFactorD : ℝ}
    (hC : C.IsPositive) (hw : 0 < wavelengthNm) (ht : 0 < tElec)
    (hnA : 0 ≤ nAtom) (hnI : 0 ≤ nIon) (hnE : 0 ≤ nElec)
    (hsigma : 0 ≤ hydrogenicFFCrossSection coeffs z wavelengthNm tElec)
    (hD : 0 ≤ 1 + normFactorD) :
    0 ≤ atomicFFEmiss C coeffs nAtom nIon nElec z wavelengthNm tElec normFactorD :=
  mul_nonneg (planckBlackbody_pos hC hw ht).le
    (atomicFFAbsorb_nonneg hnA hnI hnE hsigma hD)

/-- Strict positivity of Peach's `A_2(T_ee)` fit for atomic nitrogen (`nitrogenPeachCoeffs`). -/
theorem peachA2_nitrogen_pos (tElec : ℝ) : 0 < peachA2 nitrogenPeachCoeffs tElec := by
  rw [peachA2_apply, show nitrogenPeachCoeffs.c4 = 0.508 from rfl,
    show nitrogenPeachCoeffs.c5 = 1.046 from rfl, show nitrogenPeachCoeffs.c7 = 1.85 from rfl]
  positivity

/-- Strict positivity of Peach's `A_2(T_ee)` fit for atomic oxygen (`oxygenPeachCoeffs`). -/
theorem peachA2_oxygen_pos (tElec : ℝ) : 0 < peachA2 oxygenPeachCoeffs tElec := by
  rw [peachA2_apply, show oxygenPeachCoeffs.c4 = 0.4554 from rfl,
    show oxygenPeachCoeffs.c5 = 1.0238 from rfl, show oxygenPeachCoeffs.c7 = 1.7587 from rfl]
  positivity

/-- Strict positivity of Peach's `A_1(T_ee)` fit for atomic nitrogen (`nitrogenPeachCoeffs`)
for `5000 ≤ tElec`. -/
theorem peachA1_nitrogen_pos {tElec : ℝ} (ht : 5000 ≤ tElec) :
    0 < peachA1 nitrogenPeachCoeffs tElec := by
  rw [peachA1_apply, show nitrogenPeachCoeffs.c1 = 0.006805 from rfl,
    show nitrogenPeachCoeffs.c2 = -0.00934 from rfl,
    show nitrogenPeachCoeffs.c3 = 0.000116 from rfl]
  have hexp_ge : 1.58 ≤ Real.exp (0.000116 * tElec) := by
    have h1 := Real.add_one_le_exp (0.000116 * tElec); linarith
  have hexp_le : Real.exp (-0.000116 * tElec) ≤ (1.58 : ℝ)⁻¹ := by
    rw [show -0.000116 * tElec = -(0.000116 * tElec) by ring, Real.exp_neg]
    exact inv_anti₀ (by norm_num) hexp_ge
  linarith

/-- Strict positivity of Peach's `A_1(T_ee)` fit for atomic oxygen (`oxygenPeachCoeffs`)
for `15000 ≤ tElec`. -/
theorem peachA1_oxygen_pos {tElec : ℝ} (ht : 15000 ≤ tElec) :
    0 < peachA1 oxygenPeachCoeffs tElec := by
  rw [peachA1_apply, show oxygenPeachCoeffs.c1 = 0.001905 from rfl,
    show oxygenPeachCoeffs.c2 = -0.005105 from rfl,
    show oxygenPeachCoeffs.c3 = 8.176e-5 from rfl]
  have hexp_q : 1.3066 ≤ Real.exp (8.176e-5 * tElec / 4) := by
    have h1 := Real.add_one_le_exp (8.176e-5 * tElec / 4); linarith
  have hexp_pow : (2.9 : ℝ) ≤ Real.exp (8.176e-5 * tElec) := by
    have h4 : Real.exp (8.176e-5 * tElec) = (Real.exp (8.176e-5 * tElec / 4)) ^ 4 := by
      rw [← Real.exp_nat_mul]; ring_nf
    exact h4 ▸ le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hexp_q 4)
  have hexp_le : Real.exp (-8.176e-5 * tElec) ≤ (2.9 : ℝ)⁻¹ := by
    rw [show -8.176e-5 * tElec = -(8.176e-5 * tElec) by ring, Real.exp_neg]
    exact inv_anti₀ (by norm_num) hexp_pow
  linarith

/-- Strict positivity of hydrogenic free-free cross sections and continuum emission on
`nitrogenPeachCoeffs` and `oxygenPeachCoeffs` with `cgsConstants`. -/
theorem peach_nitrogen_oxygen_ff_pos
    {nAtom nIon nElec z wavelengthNm tElec normFactorD : ℝ}
    (hnA : 0 < nAtom) (hnI : 0 < nIon) (hnE : 0 < nElec)
    (hz : 0 < z) (hw : 0 < wavelengthNm) (ht : 15000 ≤ tElec) (hD : 0 < 1 + normFactorD) :
    0 < hydrogenicFFCrossSection nitrogenPeachCoeffs z wavelengthNm tElec ∧
      0 < hydrogenicFFCrossSection oxygenPeachCoeffs z wavelengthNm tElec ∧
      0 < atomicFFEmiss cgsConstants nitrogenPeachCoeffs
        nAtom nIon nElec z wavelengthNm tElec normFactorD ∧
      0 < atomicFFEmiss cgsConstants oxygenPeachCoeffs
        nAtom nIon nElec z wavelengthNm tElec normFactorD := by
  have ht_pos : 0 < tElec := by linarith
  have hN_cs := hydrogenicFFCrossSection_pos hz hw
    (peachA1_nitrogen_pos (by linarith)) (peachA2_nitrogen_pos tElec)
  have hO_cs := hydrogenicFFCrossSection_pos hz hw
    (peachA1_oxygen_pos ht) (peachA2_oxygen_pos tElec)
  have hB := planckBlackbody_pos isPositive_cgsConstants hw ht_pos
  have hN_abs : 0 < atomicFFAbsorb nitrogenPeachCoeffs
      nAtom nIon nElec z wavelengthNm tElec normFactorD := by
    rw [atomicFFAbsorb_apply]; positivity
  have hO_abs : 0 < atomicFFAbsorb oxygenPeachCoeffs
      nAtom nIon nElec z wavelengthNm tElec normFactorD := by
    rw [atomicFFAbsorb_apply]; positivity
  exact ⟨hN_cs, hO_cs,
    by rw [atomicFFEmiss_apply]; exact mul_pos hB hN_abs,
    by rw [atomicFFEmiss_apply]; exact mul_pos hB hO_abs⟩

end Papers.arxiv_2604_11856
