module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Kaptsov, "Inverse construction of
   exact atmospheric models and the 3.7--4.4\,mHz acoustic resonances", arXiv:2610.07073 (v1),
   https://arxiv.org/abs/2610.07073v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_07073/README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_07073.Formulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dissipation, WKB Cavity Quantisation, and Numerical Formulations

Formalizes Sections 6–7 and Appendix A of O. V. Kaptsov, *"Inverse construction of exact
atmospheric models
and the 3.7--4.4\,mHz acoustic resonances"* (`arXiv:2610.07073v1`):

1. **Horizontal-wavenumber shift and molecular dissipation**:
   - Perturbative frequency shift
     `\delta\omega = k^2 \langle c^2 (1 - N^2/\omega^2) \rangle / (2\omega)`.
   - Classical molecular absorption rate
     `\delta = \omega^2 (\frac{4}{3} \mu_v + (\gamma - 1) \kappa_T / c_p) / (2 \rho_0 c^2)`
     and modal acoustic energy density
     `E = \frac{1}{2} \rho_0 |w|^2 + \frac{1}{2} |p|^2 / (\rho_0 c^2)`.
   - Total quality factor
     `Q_{\mathrm{tot}}^{-1} = Q_{\mathrm{leak}}^{-1} + Q_{\mathrm{visc}}^{-1}`,
     establishing `Q_{\mathrm{tot}} < Q_{\mathrm{leak}}` and leakage dominance
     `Q_{\mathrm{leak}} / 2 < Q_{\mathrm{tot}}` when `0 < Q_{\mathrm{leak}} < Q_{\mathrm{visc}}`.
2. **WKB quantisation and lower-cavity fundamental frequency**:
   - WKB phase integral `\int_{\tau_g}^{\tau_t} (\omega^2 - Q(\tau))^{1/2}\,d\tau = \frac{3}{4}\pi`.
   - Constant-plateau lower-cavity formula
     `f_0 = \frac{1}{2\pi} [\omega_c^2 + (3\pi / (4\tau_c))^2]^{1/2}`, its
     exact equivalence with WKB quantisation on a uniform lower plateau `Q(\tau) = \omega_c^2`, and
     its ideal-gas temperature scaling `f_0(\alpha T) = \alpha^{-1/2} f_0(T)` with logarithmic
     derivative `(T / f_0(T)) \, df_0/dT = -1/2`.
3. **Riccati formulation and acoustic energy-flux conservation**:
   - Equivalence of the zero-energy Klein–Gordon equation `\ddot{\psi} = Q \psi` (`\psi \neq 0`)
     with the Riccati equation `\dot{y} = Q - y^2` for `y = \dot{\psi}/\psi`.
   - Conservation of the time-averaged vertical acoustic energy flux
     `\frac{1}{2} \mathrm{Re}(p \overline{w})` for time-harmonic solutions of the
     linearised inviscid Euler equations.

## Main declarations

* `Papers.arxiv_2610_07073.horizontalWavenumberShift`,
  `Papers.arxiv_2610_07073.classicalAbsorptionRate`,
  `Papers.arxiv_2610_07073.modalEnergyDensity`,
  `Papers.arxiv_2610_07073.totalQualityFactor`,
  `Papers.arxiv_2610_07073.totalQualityFactor_inv_eq`,
  `Papers.arxiv_2610_07073.totalQualityFactor_dominance`.
* `Papers.arxiv_2610_07073.wkbPhaseIntegral`,
  `Papers.arxiv_2610_07073.wkbQuantisationCond`,
  `Papers.arxiv_2610_07073.plateauFundamentalFreq`,
  `Papers.arxiv_2610_07073.plateauFundamentalFreq_iff_wkbQuantisationCond`,
  `Papers.arxiv_2610_07073.plateauFundamentalFreq_temp_scaling`,
  `Papers.arxiv_2610_07073.plateauFundamentalFreq_temp_deriv`.
* `Papers.arxiv_2610_07073.riccatiResidual`,
  `Papers.arxiv_2610_07073.riccati_iff_zeroEnergySol`,
  `Papers.arxiv_2610_07073.acousticEnergyFlux`,
  `Papers.arxiv_2610_07073.acousticEnergyFlux_deriv_eq_zero`.

## Source correspondence

* `resonances.tex`, `\label{sec:corrections}`:
  - Perturbative horizontal shift `\delta\omega`: `horizontalWavenumberShift`,
    `horizontalWavenumberShift_zero`.
  - Classical absorption `\delta`, modal energy density `E`, and quality factors:
    `classicalAbsorptionRate`, `modalEnergyDensity`, `totalQualityFactor`,
    `totalQualityFactor_inv_eq`, `totalQualityFactor_lt_leak`, `totalQualityFactor_dominance`.
* `resonances.tex`, `\label{sec:events}`:
  - `\label{eq:wkb}`: `wkbPhaseIntegral`, `wkbQuantisationCond`.
  - `\label{eq:simple}` and temperature scaling: `plateauFundamentalFreq`,
    `wkbPhaseIntegral_const_plateau`, `plateauFundamentalFreq_iff_wkbQuantisationCond`,
    `plateauFundamentalFreq_temp_scaling`, `plateauFundamentalFreq_temp_deriv`.
* `resonances.tex`, `\label{app:numerics}`:
  - Riccati equation `\dot{y} = Q - y^2`: `riccatiResidual`, `riccati_iff_zeroEnergySol`.
  - Time-harmonic vertical energy-flux conservation: `acousticEnergyFlux`,
    `acousticEnergyFlux_deriv_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set MeasureTheory intervalIntegral
open scoped Topology

namespace Papers.arxiv_2610_07073

/-! ### 1. Horizontal Wavenumber Shift and Molecular Dissipation -/

/-- Perturbative frequency shift
`\delta\omega = k^2 \langle c^2 (1 - N^2/\omega^2) \rangle / (2\omega)` for small horizontal
wavenumber `k`. -/
noncomputable def horizontalWavenumberShift (k ω cSqAvg NSqAvg : ℝ) : ℝ :=
  k ^ 2 * cSqAvg * (1 - NSqAvg / ω ^ 2) / (2 * ω)

/-- Definitional formula for `horizontalWavenumberShift`. -/
@[simp] theorem horizontalWavenumberShift_def (k ω cSqAvg NSqAvg : ℝ) :
    horizontalWavenumberShift k ω cSqAvg NSqAvg =
      k ^ 2 * cSqAvg * (1 - NSqAvg / ω ^ 2) / (2 * ω) := rfl

/-- The perturbative horizontal-wavenumber shift vanishes identically in the vertical limit
`k = 0`. -/
theorem horizontalWavenumberShift_zero (ω cSqAvg NSqAvg : ℝ) :
    horizontalWavenumberShift 0 ω cSqAvg NSqAvg = 0 := by
  simp [horizontalWavenumberShift]

/-- Classical molecular acoustic absorption rate
`\delta = \omega^2 (\frac{4}{3} \mu_v + (\gamma - 1) \kappa_T / c_p) / (2 \rho_0 c^2)`. -/
noncomputable def classicalAbsorptionRate (ω μ_v γ κ_T c_p ρ₀ cSq : ℝ) : ℝ :=
  ω ^ 2 * ((4 / 3 : ℝ) * μ_v + (γ - 1) * κ_T / c_p) / (2 * ρ₀ * cSq)

/-- Definitional formula for `classicalAbsorptionRate`. -/
@[simp] theorem classicalAbsorptionRate_def (ω μ_v γ κ_T c_p ρ₀ cSq : ℝ) :
    classicalAbsorptionRate ω μ_v γ κ_T c_p ρ₀ cSq =
      ω ^ 2 * ((4 / 3 : ℝ) * μ_v + (γ - 1) * κ_T / c_p) / (2 * ρ₀ * cSq) := rfl

/-- Modal acoustic energy density
`E = \frac{1}{2} \rho_0 |w|^2 + \frac{1}{2} |p|^2 / (\rho_0 c^2)`. -/
noncomputable def modalEnergyDensity (ρ₀ cSq : ℝ) (w p : ℂ) : ℝ :=
  (1 / 2 : ℝ) * ρ₀ * Complex.normSq w + (1 / 2 : ℝ) * Complex.normSq p / (ρ₀ * cSq)

/-- Definitional formula for `modalEnergyDensity`. -/
@[simp] theorem modalEnergyDensity_def (ρ₀ cSq : ℝ) (w p : ℂ) :
    modalEnergyDensity ρ₀ cSq w p =
      (1 / 2 : ℝ) * ρ₀ * Complex.normSq w + (1 / 2 : ℝ) * Complex.normSq p / (ρ₀ * cSq) := rfl

/-- Modal acoustic energy density is nonnegative whenever `\rho_0 \ge 0` and `c^2 \ge 0`. -/
theorem modalEnergyDensity_nonneg {ρ₀ cSq : ℝ} (hρ : 0 ≤ ρ₀) (hc : 0 ≤ cSq) (w p : ℂ) :
    0 ≤ modalEnergyDensity ρ₀ cSq w p := by
  rw [modalEnergyDensity_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ρ₀ * Complex.normSq w := by
    positivity [Complex.normSq_nonneg w]
  have h2 : 0 ≤ (1 / 2 : ℝ) * Complex.normSq p / (ρ₀ * cSq) := by
    positivity [Complex.normSq_nonneg p]
  linarith

/-- Total quality factor combining radiative leakage `Q_{\mathrm{leak}}` and molecular
dissipation `Q_{\mathrm{visc}}` via `Q_{\mathrm{tot}}^{-1} = Q_{\mathrm{leak}}^{-1} +
Q_{\mathrm{visc}}^{-1}`. -/
noncomputable def totalQualityFactor (Q_leak Q_visc : ℝ) : ℝ :=
  (Q_leak⁻¹ + Q_visc⁻¹)⁻¹

/-- Definitional formula for `totalQualityFactor`. -/
@[simp] theorem totalQualityFactor_def (Q_leak Q_visc : ℝ) :
    totalQualityFactor Q_leak Q_visc = (Q_leak⁻¹ + Q_visc⁻¹)⁻¹ := rfl

/-- Reciprocal addition law
`Q_{\mathrm{tot}}^{-1} = Q_{\mathrm{leak}}^{-1} + Q_{\mathrm{visc}}^{-1}`. -/
theorem totalQualityFactor_inv_eq (Q_leak Q_visc : ℝ) :
    (totalQualityFactor Q_leak Q_visc)⁻¹ = Q_leak⁻¹ + Q_visc⁻¹ := by
  rw [totalQualityFactor_def, inv_inv]

/-- Adding molecular dissipation strictly lowers the quality factor below the leakage value
`Q_{\mathrm{leak}}`. -/
theorem totalQualityFactor_lt_leak {Q_leak Q_visc : ℝ}
    (hleak : 0 < Q_leak) (hvisc : 0 < Q_visc) :
    totalQualityFactor Q_leak Q_visc < Q_leak := by
  rw [totalQualityFactor_def]
  have hsum_pos : 0 < Q_leak⁻¹ + Q_visc⁻¹ := by positivity
  have hlt : Q_leak⁻¹ < Q_leak⁻¹ + Q_visc⁻¹ := lt_add_of_pos_right _ (inv_pos.mpr hvisc)
  calc
    (Q_leak⁻¹ + Q_visc⁻¹)⁻¹ < (Q_leak⁻¹)⁻¹ := (inv_lt_inv₀ hsum_pos (inv_pos.mpr hleak)).mpr hlt
    _ = Q_leak := inv_inv Q_leak

/-- **Leakage dominance**: when `0 < Q_{\mathrm{leak}} < Q_{\mathrm{visc}}`, radiative leakage
accounts for more than half of the total damping, so
`Q_{\mathrm{leak}} / 2 < Q_{\mathrm{tot}} < Q_{\mathrm{leak}}`. -/
theorem totalQualityFactor_dominance {Q_leak Q_visc : ℝ}
    (hleak : 0 < Q_leak) (hlt : Q_leak < Q_visc) :
    Q_leak / 2 < totalQualityFactor Q_leak Q_visc := by
  have hvisc : 0 < Q_visc := hleak.trans hlt
  have hinv_lt : Q_visc⁻¹ < Q_leak⁻¹ := (inv_lt_inv₀ hvisc hleak).mpr hlt
  have hsum_pos : 0 < Q_leak⁻¹ + Q_visc⁻¹ := by positivity
  have hsum_lt : Q_leak⁻¹ + Q_visc⁻¹ < 2 * Q_leak⁻¹ := by linarith
  have htwo_pos : 0 < 2 * Q_leak⁻¹ := by positivity
  rw [totalQualityFactor_def]
  calc
    Q_leak / 2 = (2 * Q_leak⁻¹)⁻¹ := by field_simp
    _ < (Q_leak⁻¹ + Q_visc⁻¹)⁻¹ := (inv_lt_inv₀ htwo_pos hsum_pos).mpr hsum_lt

/-! ### 2. WKB Cavity Quantisation and Lower-Plateau Fundamental Frequency -/

/-- WKB phase integral `\int_{\tau_g}^{\tau_t} (\omega^2 - Q(\tau))^{1/2}\,d\tau` between the
rigid ground `\tau_g` and the lower turning point `\tau_t`. -/
noncomputable def wkbPhaseIntegral (Q : ℝ → ℝ) (ω τ_g τ_t : ℝ) : ℝ :=
  ∫ τ in τ_g..τ_t, Real.sqrt (ω ^ 2 - Q τ)

/-- Definitional formula for `wkbPhaseIntegral`. -/
@[simp] theorem wkbPhaseIntegral_def (Q : ℝ → ℝ) (ω τ_g τ_t : ℝ) :
    wkbPhaseIntegral Q ω τ_g τ_t = ∫ τ in τ_g..τ_t, Real.sqrt (ω ^ 2 - Q τ) := rfl

/-- WKB quantisation condition
`\int_{\tau_g}^{\tau_t} (\omega^2 - Q(\tau))^{1/2}\,d\tau = \frac{3}{4}\pi`
for a trapped cavity mode with a rigid-ground node and a turning-point Airy phase `\pi/4`. -/
def wkbQuantisationCond (Q : ℝ → ℝ) (ω τ_g τ_t : ℝ) : Prop :=
  wkbPhaseIntegral Q ω τ_g τ_t = (3 / 4 : ℝ) * Real.pi

/-- Definitional expansion of `wkbQuantisationCond`. -/
@[simp] theorem wkbQuantisationCond_def (Q : ℝ → ℝ) (ω τ_g τ_t : ℝ) :
    wkbQuantisationCond Q ω τ_g τ_t ↔
      wkbPhaseIntegral Q ω τ_g τ_t = (3 / 4 : ℝ) * Real.pi := Iff.rfl

/-- Constant-plateau lower-cavity fundamental frequency
`f_0 = \frac{1}{2\pi} [\omega_c^2 + (3\pi / (4 \tau_c))^2]^{1/2}`. -/
noncomputable def plateauFundamentalFreq (ω_c τ_c : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.sqrt (ω_c ^ 2 + (3 * Real.pi / (4 * τ_c)) ^ 2)

/-- Definitional formula for `plateauFundamentalFreq`. -/
@[simp] theorem plateauFundamentalFreq_def (ω_c τ_c : ℝ) :
    plateauFundamentalFreq ω_c τ_c =
      (1 / (2 * Real.pi)) * Real.sqrt (ω_c ^ 2 + (3 * Real.pi / (4 * τ_c)) ^ 2) := rfl

/-- Evaluation of the WKB phase integral on a constant lower-atmosphere plateau
`Q(\tau) = \omega_c^2` across `[\tau_g, \tau_t]`. -/
theorem wkbPhaseIntegral_const_plateau {Q : ℝ → ℝ} {ω ω_c τ_g τ_t : ℝ}
    (hle : τ_g ≤ τ_t) (hQ : ∀ τ ∈ Set.Icc τ_g τ_t, Q τ = ω_c ^ 2) :
    wkbPhaseIntegral Q ω τ_g τ_t = (τ_t - τ_g) * Real.sqrt (ω ^ 2 - ω_c ^ 2) := by
  rw [wkbPhaseIntegral_def]
  have hcongr : Set.EqOn (fun τ ↦ Real.sqrt (ω ^ 2 - Q τ))
      (fun _ ↦ Real.sqrt (ω ^ 2 - ω_c ^ 2)) (Set.uIcc τ_g τ_t) := by
    intro τ hτ
    rw [Set.uIcc_of_le hle] at hτ
    simp [hQ τ hτ]
  rw [integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]

/-- **Equivalence of WKB quantisation and the closed-form lower-cavity
fundamental frequency**: on a constant lower plateau `Q(\tau) = \omega_c^2`
of acoustic travel time `\tau_c = \tau_t - \tau_g > 0`, a nonnegative angular frequency `\omega`
satisfies the WKB quantisation condition if and only if
`f = \omega / (2\pi) = \frac{1}{2\pi} [\omega_c^2 + (3\pi / (4 \tau_c))^2]^{1/2}`. -/
theorem plateauFundamentalFreq_iff_wkbQuantisationCond {Q : ℝ → ℝ} {ω ω_c τ_g τ_t τ_c : ℝ}
    (hω : 0 ≤ ω) (hτc : 0 < τ_c) (hspan : τ_t - τ_g = τ_c)
    (hQ : ∀ τ ∈ Set.Icc τ_g τ_t, Q τ = ω_c ^ 2) :
    ω / (2 * Real.pi) = plateauFundamentalFreq ω_c τ_c ↔
      wkbQuantisationCond Q ω τ_g τ_t := by
  have hle : τ_g ≤ τ_t := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [wkbQuantisationCond_def, wkbPhaseIntegral_const_plateau hle hQ, hspan,
    plateauFundamentalFreq_def]
  have hfreq_eq : (ω / (2 * Real.pi) =
      (1 / (2 * Real.pi)) * Real.sqrt (ω_c ^ 2 + (3 * Real.pi / (4 * τ_c)) ^ 2)) ↔
      ω = Real.sqrt (ω_c ^ 2 + (3 * Real.pi / (4 * τ_c)) ^ 2) := by
    constructor
    · intro h
      have h' : ω * (2 * Real.pi)⁻¹ =
          Real.sqrt (ω_c ^ 2 + (3 * Real.pi / (4 * τ_c)) ^ 2) * (2 * Real.pi)⁻¹ := by
        simpa [div_eq_mul_inv, mul_comm] using h
      exact mul_right_cancel₀ (by positivity) h'
    · intro h
      rw [h]
      ring
  rw [hfreq_eq]
  constructor
  · intro hω_eq
    have hrad_nonneg : 0 ≤ ω_c ^ 2 + (3 * Real.pi / (4 * τ_c)) ^ 2 := by positivity
    have hω_sq : ω ^ 2 = ω_c ^ 2 + (3 * Real.pi / (4 * τ_c)) ^ 2 := by
      rw [hω_eq, Real.sq_sqrt hrad_nonneg]
    have hsub : ω ^ 2 - ω_c ^ 2 = (3 * Real.pi / (4 * τ_c)) ^ 2 := by linarith
    have hfrac_nonneg : 0 ≤ 3 * Real.pi / (4 * τ_c) := by positivity
    rw [hsub, Real.sqrt_sq hfrac_nonneg]
    field_simp
  · intro hwkb
    have hsqrt_eq : Real.sqrt (ω ^ 2 - ω_c ^ 2) = 3 * Real.pi / (4 * τ_c) := by
      have hmul : τ_c * Real.sqrt (ω ^ 2 - ω_c ^ 2) = τ_c * (3 * Real.pi / (4 * τ_c)) := by
        calc
          τ_c * Real.sqrt (ω ^ 2 - ω_c ^ 2) = (3 / 4 : ℝ) * Real.pi := hwkb
          _ = τ_c * (3 * Real.pi / (4 * τ_c)) := by field_simp
      exact mul_left_cancel₀ hτc.ne' hmul
    have hrad_pos : 0 < Real.sqrt (ω ^ 2 - ω_c ^ 2) := by
      rw [hsqrt_eq]
      positivity
    have hdiff_nonneg : 0 ≤ ω ^ 2 - ω_c ^ 2 := by
      by_contra hneg
      push Not at hneg
      rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hrad_pos
      exact lt_irrefl 0 hrad_pos
    have hdiff_eq : ω ^ 2 - ω_c ^ 2 = (3 * Real.pi / (4 * τ_c)) ^ 2 := by
      calc
        ω ^ 2 - ω_c ^ 2 = (Real.sqrt (ω ^ 2 - ω_c ^ 2)) ^ 2 := (Real.sq_sqrt hdiff_nonneg).symm
        _ = (3 * Real.pi / (4 * τ_c)) ^ 2 := by rw [hsqrt_eq]
    have hω_sq : ω ^ 2 = ω_c ^ 2 + (3 * Real.pi / (4 * τ_c)) ^ 2 := by linarith
    calc
      ω = Real.sqrt (ω ^ 2) := (Real.sqrt_sq hω).symm
      _ = Real.sqrt (ω_c ^ 2 + (3 * Real.pi / (4 * τ_c)) ^ 2) := by rw [hω_sq]

/-- Homogeneous scaling of the plateau fundamental frequency under `(\omega_c, \tau_c) \mapsto
(s \omega_c, \tau_c / s)` for `s > 0`. -/
theorem plateauFundamentalFreq_scale {s : ℝ} (hs : 0 < s) (ω_c τ_c : ℝ) :
    plateauFundamentalFreq (s * ω_c) (τ_c / s) = s * plateauFundamentalFreq ω_c τ_c := by
  rw [plateauFundamentalFreq_def, plateauFundamentalFreq_def]
  have hinner : (s * ω_c) ^ 2 + (3 * Real.pi / (4 * (τ_c / s))) ^ 2 =
      s ^ 2 * (ω_c ^ 2 + (3 * Real.pi / (4 * τ_c)) ^ 2) := by
    field_simp
  rw [hinner, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  ring

/-- **Ideal-gas temperature scaling of the lower-cavity fundamental frequency**: under a uniform
temperature scaling `T \mapsto \alpha T` (`\alpha > 0`)
where the acoustic cut-off scales as `\omega_c(T) = \omega_{c,0} / \sqrt{T}` and the cavity
travel time scales as `\tau_c(T) = \tau_{c,0} \sqrt{T}`, the fundamental frequency scales as
`f_0(\alpha T) = \alpha^{-1/2} f_0(T)`. -/
theorem plateauFundamentalFreq_temp_scaling {α T : ℝ} (hα : 0 < α) (hT : 0 < T)
    (ω_c0 τ_c0 : ℝ) :
    plateauFundamentalFreq (ω_c0 / Real.sqrt (α * T)) (τ_c0 * Real.sqrt (α * T)) =
      (Real.sqrt α)⁻¹ * plateauFundamentalFreq (ω_c0 / Real.sqrt T) (τ_c0 * Real.sqrt T) := by
  have hs : 0 < (Real.sqrt α)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hα)
  have hω_eq : ω_c0 / Real.sqrt (α * T) = (Real.sqrt α)⁻¹ * (ω_c0 / Real.sqrt T) := by
    rw [Real.sqrt_mul hα.le T]
    field_simp
  have hτ_eq : τ_c0 * Real.sqrt (α * T) = (τ_c0 * Real.sqrt T) / (Real.sqrt α)⁻¹ := by
    rw [Real.sqrt_mul hα.le T]
    field_simp
  rw [hω_eq, hτ_eq, plateauFundamentalFreq_scale hs]

/-- **Logarithmic temperature sensitivity `(T / f_0(T)) \, df_0/dT = -1/2`** for an ideal-gas
lower cavity (`\omega_c(T) = \omega_{c,0}/\sqrt{T}`, `\tau_c(T) = \tau_{c,0}\sqrt{T}`,
`T > 0`, `(\omega_{c,0}, \tau_{c,0}) \neq (0, 0)`), giving the ideal-gas baseline for the
paper's empirical sensitivity `\delta f_0 / f_0 \approx -0.44 \, \delta T / T`. -/
theorem plateauFundamentalFreq_temp_deriv {T : ℝ} (hT : 0 < T) {ω_c0 τ_c0 : ℝ}
    (hne : ω_c0 ≠ 0 ∨ τ_c0 ≠ 0) :
    let f₀ : ℝ → ℝ := fun θ ↦
      plateauFundamentalFreq (ω_c0 / Real.sqrt θ) (τ_c0 * Real.sqrt θ)
    T * deriv f₀ T / f₀ T = -(1 / 2 : ℝ) := by
  intro f₀
  let C₀ : ℝ := plateauFundamentalFreq ω_c0 τ_c0
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    rw [plateauFundamentalFreq_def]
    have hrad : 0 < ω_c0 ^ 2 + (3 * Real.pi / (4 * τ_c0)) ^ 2 := by
      rcases hne with hω | hτ
      · positivity
      · have hpi : 0 < Real.pi := Real.pi_pos
        positivity
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity [Real.sqrt_pos.mpr hrad]
  have hf₀_ev : f₀ =ᶠ[𝓝 T] fun θ ↦ C₀ * θ ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_gt_nhds hT] with θ hθ
    have hsqrt_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
    have hω_eq : ω_c0 / Real.sqrt θ = (Real.sqrt θ)⁻¹ * ω_c0 := by ring
    have hτ_eq : τ_c0 * Real.sqrt θ = τ_c0 / (Real.sqrt θ)⁻¹ := by
      rw [div_inv_eq_mul]
    have hpow : (Real.sqrt θ)⁻¹ = θ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hθ.le]
    dsimp only [f₀, C₀]
    rw [hω_eq, hτ_eq, plateauFundamentalFreq_scale (inv_pos.mpr hsqrt_pos), hpow, mul_comm]
  have hderiv : HasDerivAt (fun θ ↦ C₀ * θ ^ (-(1 / 2 : ℝ)))
      (C₀ * (-(1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ) - 1))) T :=
    (Real.hasDerivAt_rpow_const (Or.inl hT.ne')).const_mul C₀
  have hf₀_deriv : deriv f₀ T = C₀ * (-(1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ) - 1)) := by
    rw [hf₀_ev.deriv_eq]
    exact hderiv.deriv
  have hf₀_val : f₀ T = C₀ * T ^ (-(1 / 2 : ℝ)) := hf₀_ev.self_of_nhds
  rw [hf₀_deriv, hf₀_val]
  have hT_rpow_ne : T ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  have hT_split : T ^ (-(1 / 2 : ℝ) - 1) = T ^ (-(1 / 2 : ℝ)) * T⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hT, Real.rpow_neg_one]
  rw [hT_split]
  have hT_ne : T ≠ 0 := hT.ne'
  have hC₀_ne : C₀ ≠ 0 := hC₀_pos.ne'
  field_simp

/-! ### 3. Riccati Formulation and Vertical Acoustic Energy-Flux Conservation -/

/-- Riccati residual `\dot{y} - (Q - y^2)` for the logarithmic derivative `y = \dot{\psi}/\psi`. -/
noncomputable def riccatiResidual (Q y : ℝ → ℝ) (τ : ℝ) : ℝ :=
  deriv y τ - (Q τ - y τ ^ 2)

/-- Definitional formula for `riccatiResidual`. -/
@[simp] theorem riccatiResidual_def (Q y : ℝ → ℝ) (τ : ℝ) :
    riccatiResidual Q y τ = deriv y τ - (Q τ - y τ ^ 2) := rfl

/-- **Riccati equivalence**: for a twice-differentiable nowhere-vanishing
function `\psi` (`\psi(\tau) \neq 0`), `y = \dot{\psi}/\psi` solves the Riccati equation
`\dot{y} = Q - y^2` at `\tau` if and only if `\psi` solves the zero-energy Klein–Gordon equation
`-\ddot{\psi} + Q \psi = 0`. -/
theorem riccati_iff_zeroEnergySol {Q ψ : ℝ → ℝ} {τ : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ τ) (hψ_ne : ψ τ ≠ 0) :
    let y : ℝ → ℝ := fun s ↦ deriv ψ s / ψ s
    riccatiResidual Q y τ = 0 ↔ -deriv (deriv ψ) τ + Q τ * ψ τ = 0 := by
  intro y
  have hψ_diff : DifferentiableAt ℝ ψ τ := hψ.differentiableAt (by simp)
  have hψ'_diff : DifferentiableAt ℝ (deriv ψ) τ :=
    (hψ.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hy_deriv : HasDerivAt y
      ((deriv (deriv ψ) τ * ψ τ - deriv ψ τ * deriv ψ τ) / ψ τ ^ 2) τ :=
    hψ'_diff.hasDerivAt.div hψ_diff.hasDerivAt hψ_ne
  rw [riccatiResidual_def, hy_deriv.deriv]
  dsimp only [y]
  have hid : (deriv (deriv ψ) τ * ψ τ - deriv ψ τ * deriv ψ τ) / ψ τ ^ 2 -
      (Q τ - (deriv ψ τ / ψ τ) ^ 2) =
      -((-deriv (deriv ψ) τ + Q τ * ψ τ) / ψ τ) := by
    field_simp
    ring
  rw [hid, neg_eq_zero, div_eq_zero_iff]
  exact or_iff_left hψ_ne

/-- Time-averaged vertical acoustic energy flux
`\frac{1}{2} \mathrm{Re}(p \overline{w})` for complex time-harmonic pressure and vertical
velocity amplitudes `p, w : \mathbb{R} \to \mathbb{C}`. -/
noncomputable def acousticEnergyFlux (p w : ℝ → ℂ) (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p z * star (w z)).re

/-- Definitional formula for `acousticEnergyFlux`. -/
@[simp] theorem acousticEnergyFlux_def (p w : ℝ → ℂ) (z : ℝ) :
    acousticEnergyFlux p w z = (1 / 2 : ℝ) * (p z * star (w z)).re := rfl

/-- **Conservation of vertical acoustic energy flux**: for real angular
frequency `\omega \neq 0`, any `C^1` solution `(p, w)` of the time-harmonic vertically uniform
linearised inviscid Euler system (`\label{eq:lin}` with `\partial_t \mapsto -i\omega`),
`-i\omega \rho_0 w = -p_z + i (g/\omega) (\rho_0 w)_z` and
`-i\omega p = -\rho_0 c^2 w_z + \rho_0 g w`, has zero vertical derivative of the time-averaged
acoustic energy flux `\frac{1}{2} \mathrm{Re}(p \overline{w})`. -/
theorem acousticEnergyFlux_deriv_eq_zero {ω g : ℝ} (hω : ω ≠ 0)
    {ρ₀ cSq : ℝ → ℝ} {p w : ℝ → ℂ} {ρ₀' : ℝ} {p' w' : ℂ} {z : ℝ}
    (hp : HasDerivAt p p' z) (hw : HasDerivAt w w' z)
    (hmom : -Complex.I * (ω : ℂ) * (ρ₀ z : ℂ) * w z =
      -p' + Complex.I * ((g / ω : ℝ) : ℂ) * ((ρ₀' : ℂ) * w z + (ρ₀ z : ℂ) * w'))
    (hpress : -Complex.I * (ω : ℂ) * p z =
      -(ρ₀ z : ℂ) * (cSq z : ℂ) * w' + (ρ₀ z : ℂ) * (g : ℂ) * w z) :
    HasDerivAt (acousticEnergyFlux p w) 0 z := by
  have hprod : HasDerivAt (fun s ↦ p s * star (w s)) (p' * star (w z) + p z * star w') z :=
    hp.mul hw.star
  have hre : HasDerivAt (fun s ↦ (p s * star (w s)).re)
      (p' * star (w z) + p z * star w').re z :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hprod
  have hflux : HasDerivAt (acousticEnergyFlux p w)
      ((1 / 2 : ℝ) * (p' * star (w z) + p z * star w').re) z := by
    convert hre.const_mul (1 / 2 : ℝ)
    exact acousticEnergyFlux_def p w _
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hp'_eq : p' = Complex.I * (ω : ℂ) * (ρ₀ z : ℂ) * w z +
      Complex.I * ((g / ω : ℝ) : ℂ) * ((ρ₀' : ℂ) * w z + (ρ₀ z : ℂ) * w') := by
    linear_combination hmom
  have hp_eq : p z = (Complex.I / (ω : ℂ)) *
      (-(ρ₀ z : ℂ) * (cSq z : ℂ) * w' + (ρ₀ z : ℂ) * (g : ℂ) * w z) := by
    have hmul : (ω : ℂ) * p z = Complex.I *
        (-(ρ₀ z : ℂ) * (cSq z : ℂ) * w' + (ρ₀ z : ℂ) * (g : ℂ) * w z) := by
      calc
        (ω : ℂ) * p z = Complex.I * (-Complex.I * (ω : ℂ) * p z) := by
          calc
            (ω : ℂ) * p z = (-(Complex.I ^ 2)) * (ω : ℂ) * p z := by
              rw [Complex.I_sq]; ring
            _ = Complex.I * (-Complex.I * (ω : ℂ) * p z) := by ring
        _ = Complex.I * (-(ρ₀ z : ℂ) * (cSq z : ℂ) * w' + (ρ₀ z : ℂ) * (g : ℂ) * w z) := by
          rw [hpress]
    calc
      p z = ((ω : ℂ) * p z) / (ω : ℂ) := (mul_div_cancel_left₀ (p z) hω_c).symm
      _ = (Complex.I / (ω : ℂ)) *
            (-(ρ₀ z : ℂ) * (cSq z : ℂ) * w' + (ρ₀ z : ℂ) * (g : ℂ) * w z) := by
          rw [hmul]; ring
  have hsum_imag : p' * star (w z) + p z * star w' =
      Complex.I * (((ω * ρ₀ z * ‖w z‖ ^ 2 +
          (g / ω) * ρ₀' * ‖w z‖ ^ 2 -
          ρ₀ z * cSq z / ω * ‖w'‖ ^ 2 +
          2 * (g * ρ₀ z / ω) * (w' * star (w z)).re : ℝ) : ℂ)) := by
    have hw_nsq : w z * star (w z) = ((‖w z‖ ^ 2 : ℝ) : ℂ) := by
      simpa [RCLike.star_def, mul_comm] using Complex.conj_mul' (w z)
    have hw'_nsq : w' * star w' = ((‖w'‖ ^ 2 : ℝ) : ℂ) := by
      simpa [RCLike.star_def, mul_comm] using Complex.conj_mul' w'
    have hcross : w' * star (w z) + w z * star w' =
        ((2 * (w' * star (w z)).re : ℝ) : ℂ) := by
      have hconj : star (w' * star (w z)) = w z * star w' := by
        simp [mul_comm]
      calc
        w' * star (w z) + w z * star w' = w' * star (w z) + star (w' * star (w z)) := by
          rw [hconj]
        _ = ((2 * (w' * star (w z)).re : ℝ) : ℂ) := by
          simpa [RCLike.star_def] using Complex.add_conj (w' * star (w z))
    rw [hp'_eq, hp_eq]
    push_cast
    calc
      (Complex.I * (ω : ℂ) * (ρ₀ z : ℂ) * w z +
          Complex.I * ((g : ℂ) / (ω : ℂ)) * ((ρ₀' : ℂ) * w z + (ρ₀ z : ℂ) * w')) * star (w z) +
        Complex.I / (ω : ℂ) *
          (-(ρ₀ z : ℂ) * (cSq z : ℂ) * w' + (ρ₀ z : ℂ) * (g : ℂ) * w z) * star w'
        = Complex.I * ((ω : ℂ) * (ρ₀ z : ℂ) * (w z * star (w z)) +
            ((g : ℂ) / (ω : ℂ)) * (ρ₀' : ℂ) * (w z * star (w z)) -
            (ρ₀ z : ℂ) * (cSq z : ℂ) / (ω : ℂ) * (w' * star w') +
            ((g : ℂ) * (ρ₀ z : ℂ) / (ω : ℂ)) * (w' * star (w z) + w z * star w')) := by
          ring
      _ = Complex.I * ((ω : ℂ) * (ρ₀ z : ℂ) * ((‖w z‖ ^ 2 : ℝ) : ℂ) +
            ((g : ℂ) / (ω : ℂ)) * (ρ₀' : ℂ) * ((‖w z‖ ^ 2 : ℝ) : ℂ) -
            (ρ₀ z : ℂ) * (cSq z : ℂ) / (ω : ℂ) * ((‖w'‖ ^ 2 : ℝ) : ℂ) +
            ((g : ℂ) * (ρ₀ z : ℂ) / (ω : ℂ)) * ((2 * (w' * star (w z)).re : ℝ) : ℂ)) := by
          rw [hw_nsq, hw'_nsq, hcross]
      _ = Complex.I * ((ω : ℂ) * (ρ₀ z : ℂ) * ((‖w z‖ : ℂ) ^ 2) +
            (g : ℂ) / (ω : ℂ) * (ρ₀' : ℂ) * ((‖w z‖ : ℂ) ^ 2) -
            (ρ₀ z : ℂ) * (cSq z : ℂ) / (ω : ℂ) * ((‖w'‖ : ℂ) ^ 2) +
            2 * ((g : ℂ) * (ρ₀ z : ℂ) / (ω : ℂ)) * ((w' * star (w z)).re : ℂ)) := by
          simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
          ring
  have hre_zero : (1 / 2 : ℝ) * (p' * star (w z) + p z * star w').re = 0 := by
    rw [hsum_imag, Complex.I_mul_re, Complex.ofReal_im, neg_zero, mul_zero]
  rwa [hre_zero] at hflux

end Papers.arxiv_2610_07073
