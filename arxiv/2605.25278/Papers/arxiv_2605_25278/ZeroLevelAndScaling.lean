module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivang Rawat, Flaviano Morone, David J.
   Heeger, Stefano Martiniani, "Exact Variance and Fano Factor for Arbitrary Level Crossings in
   Stationary Gaussian Processes", arXiv:2605.25278, https://arxiv.org/abs/2605.25278. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25278.MainTheorem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.OwensT

/-!
# Zero-Level Crossing Formulae and Dimensional / Timescale Invariance

Appendices C and C2 of `arXiv:2605.25278`:
1. **Zero-level (`u = 0`) special formulae** (`arxiv.tex:1213-1270`): specialization of the
   arbitrary-level excess integrands, finite-time mean and variance (recovering the classical
   Steinberg 1955 / Leadbetter 1965 formula), long-time variance rates (`L¹` and Piterbarg), and
   asymptotic Fano factors for both strict upcrossings and total level crossings at `u = 0`.
2. **Dimensionality and timescale invariance** (`arxiv.tex:1271-1324`): exact scaling of the
   autocorrelation derivatives, correlation parameters `α, β, γ, δ`, excess integrands `I_up, I`,
   finite- and infinite-time variance integrals, and full scale / timescale invariance of the
   asymptotic Fano factors `fanoUpcrossing` and `fanoCrossing` under `r(t) = σ² g(t / τ)`.

## Main declarations

- `Papers.arxiv_2605_25278.corrGamma_zero_level`,
  `integrandUpcrossing_zero`, `expected_ncard_upcrossing_Ioc_zero`,
  `variance_ncard_upcrossing_Ioc_zero`, `tendsto_variance_div_T_upcrossing_zero_of_L1`,
  `tendsto_variance_div_T_upcrossing_zero_of_piterbarg`, `fanoUpcrossing_zero`
- `Papers.arxiv_2605_25278.integrandCrossing_zero`,
  `expected_ncard_levelSet_Ioc_zero`, `variance_ncard_levelSet_Ioc_zero`,
  `tendsto_variance_div_T_levelSet_zero_of_L1`,
  `tendsto_variance_div_T_levelSet_zero_of_piterbarg`, `fanoCrossing_zero`
- `Papers.arxiv_2605_25278.deriv_scaled_acf`, `deriv2_scaled_acf`,
  `corrAlpha_scaled`, `corrBeta_scaled`, `corrGamma_scaled`, `corrDelta_scaled`,
  `integrandUpcrossing_scaled`, `integrandCrossing_scaled`,
  `integral_Ioc_integrandUpcrossing_scaled`, `integral_Ioc_integrandCrossing_scaled`,
  `integral_Ioi_integrandUpcrossing_scaled`, `integral_Ioi_integrandCrossing_scaled`,
  `expected_ncard_upcrossing_Ioc_scaled`, `variance_ncard_upcrossing_Ioc_scaled`,
  `expected_ncard_levelSet_Ioc_scaled`, `variance_ncard_levelSet_Ioc_scaled`,
  `fanoUpcrossing_scaled`, `fanoCrossing_scaled`,
  `fanoUpcrossing_time_invariant`, `fanoCrossing_time_invariant`

## Source correspondence

- `arxiv.tex` (`arXiv:2605.25278`):
  `section:special_formulae_mean`, `section:mean_crossings`, Eqs. 1221–1268,
  and Section "Note About the Dimensionality", Eqs. 1275–1323.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2605_25278

/-! ### 1. Zero-Level (`u = 0`) Special Formulae (Appendix C) -/

section ZeroLevel

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}

/-- At the zero level `u = 0`, the threshold asymmetry parameter `γ(0, t)` vanishes identically
(`arxiv.tex:1231`). -/
theorem corrGamma_zero_level (r : ℝ → ℝ) (t : ℝ) : corrGamma r 0 t = 0 := by
  simp only [corrGamma_def, mul_zero]

/-- **Zero-level upcrossing integrand** (`arxiv.tex:1228`, Steinberg 1955 / Leadbetter 1965):
elementary `arctan` specialization of `integrandUpcrossing r 0 t`. -/
theorem integrandUpcrossing_zero (r : ℝ → ℝ) (t : ℝ) :
    integrandUpcrossing r 0 t =
      (8 * Real.pi ^ 2 * √(r 0 ^ 2 - r t ^ 2))⁻¹ *
          (1 / √(corrAlpha r t * corrBeta r t) +
            ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
              Real.arctan √(corrAlpha r t / corrBeta r t)) -
        (4 * Real.pi ^ 2)⁻¹ * ((-deriv^[2] r 0) / r 0) := by
  simp only [integrandUpcrossing_def, corrGamma_zero_level, zero_pow two_ne_zero, mul_zero,
    zero_mul, zero_div, neg_zero, Real.exp_zero, TauCeti.Real.erf_zero, add_zero, sub_zero,
    mul_one, Real.owensT_zero_left]
  set s : ℝ := √(r 0 ^ 2 - r t ^ 2)
  set a : ℝ := √(corrAlpha r t * corrBeta r t)
  set b : ℝ := ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
    Real.arctan √(corrAlpha r t / corrBeta r t)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : Real.pi * ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
      (Real.arctan √(corrAlpha r t / corrBeta r t) / (2 * Real.pi)) = 2⁻¹ * b := by
    dsimp only [b]; field_simp [hpi]
  have h2 : 1 / (2 * a) = 2⁻¹ * (1 / a) := by
    rw [one_div, one_div, mul_inv, mul_comm]
  have h3 : (1 / (4 * Real.pi ^ 2 * s)) * (2⁻¹ * (1 / a) + 2⁻¹ * b) =
      (8 * Real.pi ^ 2 * s)⁻¹ * (1 / a + b) := by
    rw [← mul_add, ← mul_assoc, one_div, ← mul_inv,
      show 4 * Real.pi ^ 2 * s * 2 = 8 * Real.pi ^ 2 * s by ring]
  rw [h1, h2, h3]
  simp only [one_div]

private lemma integrandUpcrossing_zero_eq_factor (r : ℝ → ℝ) (t : ℝ) :
    integrandUpcrossing r 0 t =
      (8 * Real.pi ^ 2)⁻¹ *
        ((√(r 0 ^ 2 - r t ^ 2))⁻¹ *
            (1 / √(corrAlpha r t * corrBeta r t) +
              ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
                Real.arctan √(corrAlpha r t / corrBeta r t)) -
          2 * ((-deriv^[2] r 0) / r 0)) := by
  rw [integrandUpcrossing_zero, mul_inv, mul_assoc, mul_sub]
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

private lemma integrandUpcrossing_zero_eq_fano_factor (r : ℝ → ℝ) (t : ℝ) :
    integrandUpcrossing r 0 t =
      (4 * Real.pi ^ 2)⁻¹ *
        ((2 * √(r 0 ^ 2 - r t ^ 2))⁻¹ *
            (1 / √(corrAlpha r t * corrBeta r t) +
              ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
                Real.arctan √(corrAlpha r t / corrBeta r t)) -
          (-deriv^[2] r 0) / r 0) := by
  rw [integrandUpcrossing_zero, mul_sub]
  congr 1
  rw [← mul_assoc, ← mul_inv,
    show 4 * Real.pi ^ 2 * (2 * √(r 0 ^ 2 - r t ^ 2)) =
      8 * Real.pi ^ 2 * √(r 0 ^ 2 - r t ^ 2) by ring]

/-- **Zero-level mean upcrossing count** (`arxiv.tex:1221`). -/
theorem expected_ncard_upcrossing_Ioc_zero (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    {U : Set ℝ} (hU : IsOpen U) {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) (hT : 0 ≤ T) :
    ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = 0 ∧ 0 < deriv (X · ω) t} : ℝ) ∂P =
      T * ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0)) := by
  simpa using expected_ncard_upcrossing_Ioc_eq hX hr_smooth hr_pos hr_lt hU h0T_U hpath hT 0

/-- **Zero-level finite-time upcrossing variance** (`arxiv.tex:1234`, Steinberg 1955 /
Leadbetter 1965). -/
theorem variance_ncard_upcrossing_Ioc_zero (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hT : 0 < T) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = 0 ∧ 0 < deriv (X · ω) t} : ℝ); P] =
      T * ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) +
        (4 * Real.pi ^ 2)⁻¹ * ∫ t in Set.Ioc 0 T, (1 - t / T) *
          ((√(r 0 ^ 2 - r t ^ 2))⁻¹ *
              (1 / √(corrAlpha r t * corrBeta r t) +
                ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
                  Real.arctan √(corrAlpha r t / corrBeta r t)) -
            2 * ((-deriv^[2] r 0) / r 0))) := by
  rw [variance_ncard_upcrossing_Ioc_eq_exact hX hr_smooth hr_pos hr_lt hr_tendsto hU h0T_U hpath
    hT₀ hgeman hT 0]
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
  simp_rw [integrandUpcrossing_zero_eq_factor, mul_left_comm (1 - _ / T) (8 * Real.pi ^ 2)⁻¹,
    integral_const_mul]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Zero-level long-time upcrossing variance rate (`L¹` assumptions)** (`arxiv.tex:1239`). -/
theorem tendsto_variance_div_T_upcrossing_zero_of_L1
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    (hdr_tendsto : Tendsto (deriv r) atTop (𝓝 0))
    (hd2r_tendsto : Tendsto (deriv^[2] r) atTop (𝓝 0))
    (hr_L1 : IntegrableOn r (Set.Ioi 0) volume) (hdr_L1 : IntegrableOn (deriv r) (Set.Ioi 0) volume)
    (hd2r_L1 : IntegrableOn (deriv^[2] r) (Set.Ioi 0) volume) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = 0 ∧ 0 < deriv (X · ω) t} : ℝ); P] / T)
      atTop (𝓝 ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) +
        (4 * Real.pi ^ 2)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
          ((√(r 0 ^ 2 - r t ^ 2))⁻¹ *
              (1 / √(corrAlpha r t * corrBeta r t) +
                ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
                  Real.arctan √(corrAlpha r t / corrBeta r t)) -
            2 * ((-deriv^[2] r 0) / r 0)))) := by
  have h := tendsto_variance_div_T_upcrossing_of_L1 hX hr_smooth hr_pos hr_lt hr_tendsto
    hdr_tendsto hd2r_tendsto hr_L1 hdr_L1 hd2r_L1 hU hIci_U hpath hT₀ hgeman 0
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h
  simp_rw [integrandUpcrossing_zero_eq_factor, integral_const_mul] at h
  convert h using 2
  field_simp [Real.pi_ne_zero]
  ring

/-- **Zero-level long-time upcrossing variance rate (Piterbarg assumptions)**
(`arxiv.tex:1239`). -/
theorem tendsto_variance_div_T_upcrossing_zero_of_piterbarg
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hpit : IsPiterbargIntegrable r) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = 0 ∧ 0 < deriv (X · ω) t} : ℝ); P] / T)
      atTop (𝓝 ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) +
        (4 * Real.pi ^ 2)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
          ((√(r 0 ^ 2 - r t ^ 2))⁻¹ *
              (1 / √(corrAlpha r t * corrBeta r t) +
                ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
                  Real.arctan √(corrAlpha r t / corrBeta r t)) -
            2 * ((-deriv^[2] r 0) / r 0)))) := by
  have h := tendsto_variance_div_T_upcrossing_of_piterbarg hX hr_smooth hr_pos hr_lt hU hIci_U
    hpath hT₀ hgeman hpit 0
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h
  simp_rw [integrandUpcrossing_zero_eq_factor, integral_const_mul] at h
  convert h using 2
  field_simp [Real.pi_ne_zero]
  ring

/-- **Zero-level asymptotic upcrossing Fano factor** (`arxiv.tex:1242`). -/
theorem fanoUpcrossing_zero (r : ℝ → ℝ) :
    fanoUpcrossing r 0 =
      1 + Real.pi⁻¹ * √(r 0 / (-deriv^[2] r 0)) *
        ∫ t in Set.Ioi (0 : ℝ),
          ((2 * √(r 0 ^ 2 - r t ^ 2))⁻¹ *
              (1 / √(corrAlpha r t * corrBeta r t) +
                ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
                  Real.arctan √(corrAlpha r t / corrBeta r t)) -
            (-deriv^[2] r 0) / r 0) := by
  rw [fanoUpcrossing_def]
  simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one]
  simp_rw [integrandUpcrossing_zero_eq_fano_factor, integral_const_mul]
  field_simp [Real.pi_ne_zero]

/-- **Zero-level total-crossing integrand** (`arxiv.tex:1256`): elementary `arctan` specialization
of `integrandCrossing r 0 t` via `arctan_sub_pi_div_four_eq`. -/
theorem integrandCrossing_zero (r : ℝ → ℝ) (t : ℝ) :
    integrandCrossing r 0 t =
      (2 * Real.pi ^ 2 * √(r 0 ^ 2 - r t ^ 2))⁻¹ *
          (1 / √(corrAlpha r t * corrBeta r t) +
            ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
              Real.arctan ((√(corrAlpha r t / corrBeta r t) - 1) /
                (√(corrAlpha r t / corrBeta r t) + 1))) -
        Real.pi⁻¹ ^ 2 * ((-deriv^[2] r 0) / r 0) := by
  simp only [integrandCrossing_def, corrGamma_zero_level, zero_pow two_ne_zero, mul_zero,
    zero_mul, zero_div, neg_zero, Real.exp_zero, TauCeti.Real.erf_zero, add_zero, sub_zero,
    mul_one, Real.owensT_zero_left]
  set s : ℝ := √(r 0 ^ 2 - r t ^ 2)
  set a : ℝ := √(corrAlpha r t * corrBeta r t)
  set b : ℝ := ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
    Real.arctan ((√(corrAlpha r t / corrBeta r t) - 1) /
      (√(corrAlpha r t / corrBeta r t) + 1))
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have harctan : 4 * Real.pi * ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
      (Real.arctan √(corrAlpha r t / corrBeta r t) / (2 * Real.pi) - 1 / 8) = 2 * b := by
    have hshift := arctan_sub_pi_div_four_eq (Real.sqrt_nonneg (corrAlpha r t / corrBeta r t))
    have hsub :
        4 * Real.pi * (Real.arctan √(corrAlpha r t / corrBeta r t) / (2 * Real.pi) - 1 / 8) =
          2 * (Real.arctan √(corrAlpha r t / corrBeta r t) - Real.pi / 4) := by
      field_simp [hpi]; ring
    dsimp only [b]
    rw [← hshift]
    calc 4 * Real.pi * ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
            (Real.arctan √(corrAlpha r t / corrBeta r t) / (2 * Real.pi) - 1 / 8)
        = ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
            (4 * Real.pi * (Real.arctan √(corrAlpha r t / corrBeta r t) / (2 * Real.pi) - 1 / 8)) :=
          by ring
      _ = 2 * (((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
            (Real.arctan √(corrAlpha r t / corrBeta r t) - Real.pi / 4)) := by rw [hsub]; ring
  have hpre : (1 / (4 * Real.pi ^ 2 * s)) * (2 / a + 2 * b) =
      (2 * Real.pi ^ 2 * s)⁻¹ * (1 / a + b) := by
    rw [show 2 / a + 2 * b = 2 * (1 / a + b) by ring, one_div,
      show 4 * Real.pi ^ 2 * s = 2 * (2 * Real.pi ^ 2 * s) by ring, mul_inv]
    ring
  rw [harctan, hpre, inv_pow]
  simp only [one_div]

private lemma integrandCrossing_zero_eq_factor (r : ℝ → ℝ) (t : ℝ) :
    integrandCrossing r 0 t =
      (2 * Real.pi ^ 2)⁻¹ *
        ((√(r 0 ^ 2 - r t ^ 2))⁻¹ *
            (1 / √(corrAlpha r t * corrBeta r t) +
              ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
                Real.arctan ((√(corrAlpha r t / corrBeta r t) - 1) /
                  (√(corrAlpha r t / corrBeta r t) + 1))) -
          2 * ((-deriv^[2] r 0) / r 0)) := by
  rw [integrandCrossing_zero, mul_inv, mul_assoc, mul_sub]
  congr 1
  field_simp [Real.pi_ne_zero]

private lemma integrandCrossing_zero_eq_half_factor (r : ℝ → ℝ) (t : ℝ) :
    integrandCrossing r 0 t =
      Real.pi⁻¹ ^ 2 *
        ((2 * √(r 0 ^ 2 - r t ^ 2))⁻¹ *
            (1 / √(corrAlpha r t * corrBeta r t) +
              ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
                Real.arctan ((√(corrAlpha r t / corrBeta r t) - 1) /
                  (√(corrAlpha r t / corrBeta r t) + 1))) -
          (-deriv^[2] r 0) / r 0) := by
  rw [integrandCrossing_zero, mul_sub]
  congr 1
  rw [← mul_assoc, inv_pow, ← mul_inv,
    show Real.pi ^ 2 * (2 * √(r 0 ^ 2 - r t ^ 2)) =
      2 * Real.pi ^ 2 * √(r 0 ^ 2 - r t ^ 2) by ring]

/-- **Zero-level mean total crossing count** (`arxiv.tex:1248`). -/
theorem expected_ncard_levelSet_Ioc_zero (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    {U : Set ℝ} (hU : IsOpen U) {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) (hT : 0 ≤ T) :
    ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = 0} : ℝ) ∂P =
      T * (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0)) := by
  simpa using expected_ncard_levelSet_Ioc_eq hX hr_smooth hr_pos hr_lt hU h0T_U hpath hT 0

/-- **Zero-level finite-time total-crossing variance** (`arxiv.tex:1261`). -/
theorem variance_ncard_levelSet_Ioc_zero (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hT : 0 < T) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = 0} : ℝ); P] =
      T * (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) +
        (2 / Real.pi ^ 2) * ∫ t in Set.Ioc 0 T, (1 - t / T) *
          ((2 * √(r 0 ^ 2 - r t ^ 2))⁻¹ *
              (1 / √(corrAlpha r t * corrBeta r t) +
                ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
                  Real.arctan ((√(corrAlpha r t / corrBeta r t) - 1) /
                    (√(corrAlpha r t / corrBeta r t) + 1))) -
            (-deriv^[2] r 0) / r 0)) := by
  rw [variance_ncard_levelSet_Ioc_eq_exact hX hr_smooth hr_pos hr_lt hr_tendsto hU h0T_U hpath
    hT₀ hgeman hT 0]
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
  simp_rw [integrandCrossing_zero_eq_half_factor, mul_left_comm (1 - _ / T) (Real.pi⁻¹ ^ 2),
    integral_const_mul]
  field_simp [Real.pi_ne_zero]

/-- **Zero-level long-time total-crossing variance rate (`L¹` assumptions)**
(`arxiv.tex:1265`). -/
theorem tendsto_variance_div_T_levelSet_zero_of_L1
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    (hdr_tendsto : Tendsto (deriv r) atTop (𝓝 0))
    (hd2r_tendsto : Tendsto (deriv^[2] r) atTop (𝓝 0))
    (hr_L1 : IntegrableOn r (Set.Ioi 0) volume) (hdr_L1 : IntegrableOn (deriv r) (Set.Ioi 0) volume)
    (hd2r_L1 : IntegrableOn (deriv^[2] r) (Set.Ioi 0) volume) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = 0} : ℝ); P] / T)
      atTop (𝓝 (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) +
        (Real.pi ^ 2)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
          ((√(r 0 ^ 2 - r t ^ 2))⁻¹ *
              (1 / √(corrAlpha r t * corrBeta r t) +
                ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
                  Real.arctan ((√(corrAlpha r t / corrBeta r t) - 1) /
                    (√(corrAlpha r t / corrBeta r t) + 1))) -
            2 * ((-deriv^[2] r 0) / r 0)))) := by
  have h := tendsto_variance_div_T_levelSet_of_L1 hX hr_smooth hr_pos hr_lt hr_tendsto
    hdr_tendsto hd2r_tendsto hr_L1 hdr_L1 hd2r_L1 hU hIci_U hpath hT₀ hgeman 0
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h
  simp_rw [integrandCrossing_zero_eq_factor, integral_const_mul] at h
  convert h using 2
  field_simp [Real.pi_ne_zero]

/-- **Zero-level long-time total-crossing variance rate (Piterbarg assumptions)**
(`arxiv.tex:1265`). -/
theorem tendsto_variance_div_T_levelSet_zero_of_piterbarg
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hpit : IsPiterbargIntegrable r) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = 0} : ℝ); P] / T)
      atTop (𝓝 (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) +
        (Real.pi ^ 2)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
          ((√(r 0 ^ 2 - r t ^ 2))⁻¹ *
              (1 / √(corrAlpha r t * corrBeta r t) +
                ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
                  Real.arctan ((√(corrAlpha r t / corrBeta r t) - 1) /
                    (√(corrAlpha r t / corrBeta r t) + 1))) -
            2 * ((-deriv^[2] r 0) / r 0)))) := by
  have h := tendsto_variance_div_T_levelSet_of_piterbarg hX hr_smooth hr_pos hr_lt hU hIci_U
    hpath hT₀ hgeman hpit 0
  simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h
  simp_rw [integrandCrossing_zero_eq_factor, integral_const_mul] at h
  convert h using 2
  field_simp [Real.pi_ne_zero]

/-- **Zero-level asymptotic total-crossing Fano factor** (`arxiv.tex:1268`). -/
theorem fanoCrossing_zero (r : ℝ → ℝ) :
    fanoCrossing r 0 =
      1 + (2 / Real.pi) * √(r 0 / (-deriv^[2] r 0)) *
        ∫ t in Set.Ioi (0 : ℝ),
          ((2 * √(r 0 ^ 2 - r t ^ 2))⁻¹ *
              (1 / √(corrAlpha r t * corrBeta r t) +
                ((corrAlpha r t - corrBeta r t) / (corrAlpha r t * corrBeta r t)) *
                  Real.arctan ((√(corrAlpha r t / corrBeta r t) - 1) /
                    (√(corrAlpha r t / corrBeta r t) + 1))) -
            (-deriv^[2] r 0) / r 0) := by
  rw [fanoCrossing_def]
  simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one]
  simp_rw [integrandCrossing_zero_eq_half_factor, integral_const_mul]
  field_simp [Real.pi_ne_zero]

end ZeroLevel

/-! ### 2. Dimensionality and Timescale Invariance (Appendix C2) -/

section Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω}

/-- First derivative of a scaled autocorrelation function `r(t) = σ² g(t / τ)`
(`arxiv.tex:1279`). -/
theorem deriv_scaled_acf {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (σ τ t : ℝ) :
    deriv (fun s ↦ σ ^ 2 * g (s / τ)) t = (σ ^ 2 / τ) * deriv g (t / τ) := by
  have hd_div : HasDerivAt (fun s : ℝ ↦ s / τ) (1 / τ) t := (hasDerivAt_id t).div_const τ
  have hd_g : HasDerivAt g (deriv g (t / τ)) (t / τ) :=
    (hg.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ σ ^ 2 * g (s / τ)) (σ ^ 2 * (deriv g (t / τ) * (1 / τ))) t :=
    (hd_g.comp t hd_div).const_mul (σ ^ 2)
  rw [hcomp.deriv]
  ring

/-- Second derivative of a scaled autocorrelation function `r(t) = σ² g(t / τ)`
(`arxiv.tex:1279, 1283`). -/
theorem deriv2_scaled_acf {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (σ τ t : ℝ) :
    deriv^[2] (fun s ↦ σ ^ 2 * g (s / τ)) t = (σ ^ 2 / τ ^ 2) * deriv^[2] g (t / τ) := by
  change deriv (deriv (fun s ↦ σ ^ 2 * g (s / τ))) t = (σ ^ 2 / τ ^ 2) * deriv (deriv g) (t / τ)
  have hfun : deriv (fun s ↦ σ ^ 2 * g (s / τ)) = fun s ↦ (σ ^ 2 / τ) * deriv g (s / τ) :=
    funext (deriv_scaled_acf hg σ τ)
  rw [hfun]
  have hd_div : HasDerivAt (fun s : ℝ ↦ s / τ) (1 / τ) t := (hasDerivAt_id t).div_const τ
  have hdg_diff : Differentiable ℝ (deriv g) := by
    simpa only [iteratedDeriv_one] using hg.differentiable_iteratedDeriv 1 (by norm_num)
  have hd_dg : HasDerivAt (deriv g) (deriv (deriv g) (t / τ)) (t / τ) :=
    hdg_diff.differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ (σ ^ 2 / τ) * deriv g (s / τ))
      ((σ ^ 2 / τ) * (deriv (deriv g) (t / τ) * (1 / τ))) t :=
    (hd_dg.comp t hd_div).const_mul (σ ^ 2 / τ)
  rw [hcomp.deriv]
  ring

/-- Scaling of `corrAlpha` under `r(t) = σ² g(t / τ)`: `α_r(t) = (τ² / σ²) α_g(t / τ)`
(`arxiv.tex:1294`). -/
theorem corrAlpha_scaled {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (t : ℝ) :
    corrAlpha (fun s ↦ σ ^ 2 * g (s / τ)) t = (τ ^ 2 / σ ^ 2) * corrAlpha g (t / τ) := by
  simp only [corrAlpha_def, zero_div, deriv_scaled_acf hg σ τ, deriv2_scaled_acf hg σ τ]
  have hnum : -(σ ^ 2 * g (t / τ) + σ ^ 2 * g 0) = σ ^ 2 * (-(g (t / τ) + g 0)) := by ring
  have hden : 2 * (((σ ^ 2 / τ) * deriv g (t / τ)) ^ 2 +
        (-((σ ^ 2 / τ ^ 2) * deriv^[2] g (t / τ)) - -((σ ^ 2 / τ ^ 2) * deriv^[2] g 0)) *
          (σ ^ 2 * g (t / τ) + σ ^ 2 * g 0)) =
      (σ ^ 4 / τ ^ 2) *
        (2 * (deriv g (t / τ) ^ 2 +
          (-deriv^[2] g (t / τ) - -deriv^[2] g 0) * (g (t / τ) + g 0))) := by ring
  rw [hnum, hden, mul_div_mul_comm]
  congr 1
  field_simp [hσ.ne', hτ.ne']

/-- Scaling of `corrBeta` under `r(t) = σ² g(t / τ)`: `β_r(t) = (τ² / σ²) β_g(t / τ)`
(`arxiv.tex:1298`). -/
theorem corrBeta_scaled {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (t : ℝ) :
    corrBeta (fun s ↦ σ ^ 2 * g (s / τ)) t = (τ ^ 2 / σ ^ 2) * corrBeta g (t / τ) := by
  simp only [corrBeta_def, zero_div, deriv_scaled_acf hg σ τ, deriv2_scaled_acf hg σ τ]
  have hnum : -(σ ^ 2 * g 0 - σ ^ 2 * g (t / τ)) = σ ^ 2 * (-(g 0 - g (t / τ))) := by ring
  have hden : 2 * (((σ ^ 2 / τ) * deriv g (t / τ)) ^ 2 +
        (-((σ ^ 2 / τ ^ 2) * deriv^[2] g (t / τ)) + -((σ ^ 2 / τ ^ 2) * deriv^[2] g 0)) *
          (σ ^ 2 * g (t / τ) - σ ^ 2 * g 0)) =
      (σ ^ 4 / τ ^ 2) *
        (2 * (deriv g (t / τ) ^ 2 +
          (-deriv^[2] g (t / τ) + -deriv^[2] g 0) * (g (t / τ) - g 0))) := by ring
  rw [hnum, hden, mul_div_mul_comm]
  congr 1
  field_simp [hσ.ne', hτ.ne']

/-- Scaling of `corrGamma` under `r(t) = σ² g(t / τ)`: `γ_r(u, t) = (σ / τ) γ_g(u / σ, t / τ)`
(`arxiv.tex:1298`). -/
theorem corrGamma_scaled {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {σ : ℝ} (hσ : 0 < σ) (τ u t : ℝ) :
    corrGamma (fun s ↦ σ ^ 2 * g (s / τ)) u t = (σ / τ) * corrGamma g (u / σ) (t / τ) := by
  simp only [corrGamma_def, zero_div, deriv_scaled_acf hg σ τ]
  have hnum : √2 * ((σ ^ 2 / τ) * deriv g (t / τ)) = (σ ^ 2 / τ) * (√2 * deriv g (t / τ)) := by
    ring
  have hden : σ ^ 2 * g (t / τ) + σ ^ 2 * g 0 = σ ^ 2 * (g (t / τ) + g 0) := by ring
  rw [hnum, hden, mul_div_mul_comm]
  have hrat : (σ ^ 2 / τ) / σ ^ 2 = 1 / τ := by field_simp [hσ.ne']
  rw [hrat]
  field_simp [hσ.ne']

/-- Scaling of `corrDelta` under `r(t) = σ² g(t / τ)`: `δ_r(t) = (1 / σ²) δ_g(t / τ)`
(`arxiv.tex:1298`). -/
theorem corrDelta_scaled (g : ℝ → ℝ) (σ τ t : ℝ) :
    corrDelta (fun s ↦ σ ^ 2 * g (s / τ)) t = (1 / σ ^ 2) * corrDelta g (t / τ) := by
  simp only [corrDelta_def, zero_div]
  rw [show σ ^ 2 * g (t / τ) + σ ^ 2 * g 0 = σ ^ 2 * (g (t / τ) + g 0) by ring, one_div_mul_one_div]

private lemma scaled_integrand_subterms {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (u t : ℝ) :
    let r : ℝ → ℝ := fun s ↦ σ ^ 2 * g (s / τ)
    let α := corrAlpha g (t / τ)
    let β := corrBeta g (t / τ)
    let γ := corrGamma g (u / σ) (t / τ)
    let δ := corrDelta g (t / τ)
    (-corrDelta r t * u ^ 2 = -δ * (u / σ) ^ 2) ∧
    (√((σ ^ 2 * g 0) ^ 2 - (σ ^ 2 * g (t / τ)) ^ 2) = σ ^ 2 * √(g 0 ^ 2 - g (t / τ) ^ 2)) ∧
    (-corrAlpha r t * corrGamma r u t ^ 2 = -α * γ ^ 2) ∧
    (√(corrAlpha r t * corrBeta r t) = (τ ^ 2 / σ ^ 2) * √(α * β)) ∧
    (√Real.pi * corrGamma r u t * √(corrAlpha r t + corrBeta r t) =
      √Real.pi * γ * √(α + β)) ∧
    (corrAlpha r t ^ 2 * corrGamma r u t ^ 2 / (corrAlpha r t + corrBeta r t) =
      α ^ 2 * γ ^ 2 / (α + β)) ∧
    (corrAlpha r t * corrGamma r u t / √(corrAlpha r t + corrBeta r t) =
      α * γ / √(α + β)) ∧
    ((corrAlpha r t - corrBeta r t - 2 * corrAlpha r t * corrBeta r t * corrGamma r u t ^ 2) /
        (corrAlpha r t * corrBeta r t) =
      (σ ^ 2 / τ ^ 2) * ((α - β - 2 * α * β * γ ^ 2) / (α * β))) ∧
    (corrGamma r u t * √(2 * corrAlpha r t * corrBeta r t / (corrAlpha r t + corrBeta r t)) =
      γ * √(2 * α * β / (α + β))) ∧
    (√(corrAlpha r t / corrBeta r t) = √(α / β)) ∧
    ((-deriv^[2] r 0) / (σ ^ 2 * g 0) = τ⁻¹ ^ 2 * ((-deriv^[2] g 0) / g 0)) ∧
    (-u ^ 2 / (σ ^ 2 * g 0) = -(u / σ) ^ 2 / g 0) := by
  intro r α β γ δ
  have hα := corrAlpha_scaled hg hσ hτ t
  have hβ := corrBeta_scaled hg hσ hτ t
  have hγ := corrGamma_scaled hg hσ τ u t
  have hδ := corrDelta_scaled g σ τ t
  have hc_pos : 0 < τ ^ 2 / σ ^ 2 := by positivity
  have hsq_c : √(τ ^ 2 / σ ^ 2) = τ / σ := by
    rw [show τ ^ 2 / σ ^ 2 = (τ / σ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hsum : √(corrAlpha r t + corrBeta r t) = (τ / σ) * √(α + β) := by
    rw [hα, hβ, ← mul_add, Real.sqrt_mul hc_pos.le, hsq_c]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hδ]; dsimp only [δ]; field_simp [hσ.ne']
  · rw [show (σ ^ 2 * g 0) ^ 2 - (σ ^ 2 * g (t / τ)) ^ 2 =
        (σ ^ 2) ^ 2 * (g 0 ^ 2 - g (t / τ) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg (σ ^ 2)), Real.sqrt_sq (sq_nonneg σ)]
  · rw [hα, hγ]; dsimp only [α, γ]; field_simp [hσ.ne', hτ.ne']
  · rw [hα, hβ, show (τ ^ 2 / σ ^ 2) * α * ((τ ^ 2 / σ ^ 2) * β) =
        (τ ^ 2 / σ ^ 2) ^ 2 * (α * β) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le]
  · rw [hsum, hγ]; dsimp only [γ]; field_simp [hσ.ne', hτ.ne']
  · rw [hα, hβ, hγ, ← mul_add]
    have hnum : ((τ ^ 2 / σ ^ 2) * α) ^ 2 * ((σ / τ) * γ) ^ 2 =
        (τ ^ 2 / σ ^ 2) * (α ^ 2 * γ ^ 2) := by field_simp [hσ.ne', hτ.ne']
    rw [hnum, mul_div_mul_left _ _ hc_pos.ne']
  · rw [hsum, hα, hγ]
    have hnum : (τ ^ 2 / σ ^ 2) * α * ((σ / τ) * γ) = (τ / σ) * (α * γ) := by
      field_simp [hσ.ne', hτ.ne']
    rw [hnum, mul_div_mul_left _ _ (by positivity)]
  · rw [hα, hβ, hγ]
    have hnum : (τ ^ 2 / σ ^ 2) * α - (τ ^ 2 / σ ^ 2) * β -
          2 * ((τ ^ 2 / σ ^ 2) * α) * ((τ ^ 2 / σ ^ 2) * β) * ((σ / τ) * γ) ^ 2 =
        (τ ^ 2 / σ ^ 2) * (α - β - 2 * α * β * γ ^ 2) := by field_simp [hσ.ne', hτ.ne']
    have hden : (τ ^ 2 / σ ^ 2) * α * ((τ ^ 2 / σ ^ 2) * β) =
        (τ ^ 2 / σ ^ 2) ^ 2 * (α * β) := by ring
    rw [hnum, hden, mul_div_mul_comm]; congr 1; field_simp [hσ.ne', hτ.ne']
  · rw [hα, hβ, hγ, ← mul_add]
    have hin : 2 * ((τ ^ 2 / σ ^ 2) * α) * ((τ ^ 2 / σ ^ 2) * β) /
          ((τ ^ 2 / σ ^ 2) * (α + β)) =
        (τ ^ 2 / σ ^ 2) * (2 * α * β / (α + β)) := by
      rw [show 2 * ((τ ^ 2 / σ ^ 2) * α) * ((τ ^ 2 / σ ^ 2) * β) =
          (τ ^ 2 / σ ^ 2) * ((τ ^ 2 / σ ^ 2) * (2 * α * β)) by ring,
        mul_div_mul_left _ _ hc_pos.ne', mul_div_assoc]
    rw [hin, Real.sqrt_mul hc_pos.le, hsq_c]; dsimp only [γ]; field_simp [hσ.ne', hτ.ne']
  · rw [hα, hβ, mul_div_mul_left _ _ hc_pos.ne']
  · simp only [r, deriv2_scaled_acf hg σ τ, zero_div]
    rw [show -((σ ^ 2 / τ ^ 2) * deriv^[2] g 0) = (σ ^ 2 / τ ^ 2) * (-deriv^[2] g 0) by ring,
      mul_div_mul_comm]; congr 1; field_simp [hσ.ne', hτ.ne']
  · rw [show -(u / σ) ^ 2 / g 0 = -((u ^ 2 / σ ^ 2) / g 0) by ring, div_div, mul_comm (σ ^ 2),
      ← div_div, neg_div]; ring

private lemma scaled_bracket_combine {σ τ E S A P B C T : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    (E / (4 * Real.pi ^ 2 * (σ ^ 2 * S))) *
        ((A / ((τ ^ 2 / σ ^ 2) * P)) * B + ((σ ^ 2 / τ ^ 2) * C) * T) =
      τ⁻¹ ^ 2 * ((E / (4 * Real.pi ^ 2 * S)) * ((A / P) * B + C * T)) := by
  have hpre : E / (4 * Real.pi ^ 2 * (σ ^ 2 * S)) = (1 / σ ^ 2) * (E / (4 * Real.pi ^ 2 * S)) := by
    rw [show 4 * Real.pi ^ 2 * (σ ^ 2 * S) = σ ^ 2 * (4 * Real.pi ^ 2 * S) by ring,
      ← div_div, div_eq_mul_inv, one_div]; ring
  have hfirst : A / ((τ ^ 2 / σ ^ 2) * P) = (σ ^ 2 / τ ^ 2) * (A / P) := by
    rw [← div_div, div_eq_mul_inv A, inv_div]; ring
  have hc : (1 / σ ^ 2) * (σ ^ 2 / τ ^ 2) = τ⁻¹ ^ 2 := by field_simp [hσ.ne', hτ.ne']
  rw [hpre, hfirst]
  calc (1 / σ ^ 2) * (E / (4 * Real.pi ^ 2 * S)) *
          ((σ ^ 2 / τ ^ 2) * (A / P) * B + (σ ^ 2 / τ ^ 2) * C * T)
      = ((1 / σ ^ 2) * (σ ^ 2 / τ ^ 2)) *
          ((E / (4 * Real.pi ^ 2 * S)) * ((A / P) * B + C * T)) := by ring
    _ = _ := by rw [hc]

/-- **Scaling of the upcrossing integrand** (`arxiv.tex:1302`):
`I_up(r, u, t) = τ⁻² I_up(g, u / σ, t / τ)` for `r(s) = σ² g(s / τ)`. -/
theorem integrandUpcrossing_scaled {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {σ τ : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ) (u t : ℝ) :
    integrandUpcrossing (fun s ↦ σ ^ 2 * g (s / τ)) u t =
      τ⁻¹ ^ 2 * integrandUpcrossing g (u / σ) (t / τ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    scaled_integrand_subterms hg hσ hτ u t
  simp only [integrandUpcrossing_def, zero_div]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  have h2mul : 2 * ((τ ^ 2 / σ ^ 2) * √(corrAlpha g (t / τ) * corrBeta g (t / τ))) =
      (τ ^ 2 / σ ^ 2) * (2 * √(corrAlpha g (t / τ) * corrBeta g (t / τ))) := by ring
  have hpi : Real.pi * ((σ ^ 2 / τ ^ 2) *
        ((corrAlpha g (t / τ) - corrBeta g (t / τ) -
            2 * corrAlpha g (t / τ) * corrBeta g (t / τ) * corrGamma g (u / σ) (t / τ) ^ 2) /
          (corrAlpha g (t / τ) * corrBeta g (t / τ)))) =
      (σ ^ 2 / τ ^ 2) * (Real.pi *
        ((corrAlpha g (t / τ) - corrBeta g (t / τ) -
            2 * corrAlpha g (t / τ) * corrBeta g (t / τ) * corrGamma g (u / σ) (t / τ) ^ 2) /
          (corrAlpha g (t / τ) * corrBeta g (t / τ)))) := by ring
  rw [h2mul, hpi, scaled_bracket_combine hσ hτ]
  ring

/-- **Scaling of the total-crossing integrand** (`arxiv.tex:1302`):
`I(r, u, t) = τ⁻² I(g, u / σ, t / τ)` for `r(s) = σ² g(s / τ)`. -/
theorem integrandCrossing_scaled {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {σ τ : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ) (u t : ℝ) :
    integrandCrossing (fun s ↦ σ ^ 2 * g (s / τ)) u t =
      τ⁻¹ ^ 2 * integrandCrossing g (u / σ) (t / τ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    scaled_integrand_subterms hg hσ hτ u t
  simp only [integrandCrossing_def, zero_div]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  have hpi : 4 * Real.pi * ((σ ^ 2 / τ ^ 2) *
        ((corrAlpha g (t / τ) - corrBeta g (t / τ) -
            2 * corrAlpha g (t / τ) * corrBeta g (t / τ) * corrGamma g (u / σ) (t / τ) ^ 2) /
          (corrAlpha g (t / τ) * corrBeta g (t / τ)))) =
      (σ ^ 2 / τ ^ 2) * (4 * Real.pi *
        ((corrAlpha g (t / τ) - corrBeta g (t / τ) -
            2 * corrAlpha g (t / τ) * corrBeta g (t / τ) * corrGamma g (u / σ) (t / τ) ^ 2) /
          (corrAlpha g (t / τ) * corrBeta g (t / τ)))) := by ring
  rw [hpi, scaled_bracket_combine hσ hτ]
  ring

private lemma setIntegral_Ioc_comp_div {f : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) (T : ℝ) :
    ∫ t in Set.Ioc 0 T, f (t / τ) = τ * ∫ s in Set.Ioc 0 (T / τ), f s := by
  rcases le_or_gt 0 T with hT | hT
  · have hT' : 0 ≤ T / τ := div_nonneg hT hτ.le
    rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_comp_div f hτ.ne',
      zero_div, intervalIntegral.integral_of_le hT', smul_eq_mul]
  · have hT' : T / τ < 0 := div_neg_of_neg_of_pos hT hτ
    rw [Set.Ioc_eq_empty_of_le hT.le, Set.Ioc_eq_empty_of_le hT'.le]
    simp

private lemma setIntegral_Ioi_comp_div {f : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) :
    ∫ t in Set.Ioi (0 : ℝ), f (t / τ) = τ * ∫ s in Set.Ioi (0 : ℝ), f s := by
  have h := MeasureTheory.integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hτ)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h
  simpa only [div_eq_inv_mul] using h

/-- **Finite-time change of variables for the upcrossing variance integral** (`arxiv.tex:1312`). -/
theorem integral_Ioc_integrandUpcrossing_scaled {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (u T : ℝ) :
    ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandUpcrossing (fun s ↦ σ ^ 2 * g (s / τ)) u t =
      τ⁻¹ * ∫ s in Set.Ioc 0 (T / τ), (1 - (τ / T) * s) * integrandUpcrossing g (u / σ) s := by
  have hpt : ∀ t : ℝ, (1 - t / T) * integrandUpcrossing (fun s ↦ σ ^ 2 * g (s / τ)) u t =
      τ⁻¹ ^ 2 * ((1 - (τ / T) * (t / τ)) * integrandUpcrossing g (u / σ) (t / τ)) := fun t ↦ by
    rw [integrandUpcrossing_scaled hg hσ hτ u t,
      show (τ / T) * (t / τ) = t / T by rw [div_mul_div_comm, mul_comm τ,
        mul_div_mul_right _ _ hτ.ne']]
    ring
  simp_rw [hpt, integral_const_mul]
  rw [setIntegral_Ioc_comp_div (f := fun s ↦ (1 - (τ / T) * s) * integrandUpcrossing g (u / σ) s)
    hτ T]
  field_simp [hτ.ne']

/-- **Finite-time change of variables for the total-crossing variance integral**
(`arxiv.tex:1312, 1323`). -/
theorem integral_Ioc_integrandCrossing_scaled {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (u T : ℝ) :
    ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandCrossing (fun s ↦ σ ^ 2 * g (s / τ)) u t =
      τ⁻¹ * ∫ s in Set.Ioc 0 (T / τ), (1 - (τ / T) * s) * integrandCrossing g (u / σ) s := by
  have hpt : ∀ t : ℝ, (1 - t / T) * integrandCrossing (fun s ↦ σ ^ 2 * g (s / τ)) u t =
      τ⁻¹ ^ 2 * ((1 - (τ / T) * (t / τ)) * integrandCrossing g (u / σ) (t / τ)) := fun t ↦ by
    rw [integrandCrossing_scaled hg hσ hτ u t,
      show (τ / T) * (t / τ) = t / T by rw [div_mul_div_comm, mul_comm τ,
        mul_div_mul_right _ _ hτ.ne']]
    ring
  simp_rw [hpt, integral_const_mul]
  rw [setIntegral_Ioc_comp_div (f := fun s ↦ (1 - (τ / T) * s) * integrandCrossing g (u / σ) s)
    hτ T]
  field_simp [hτ.ne']

/-- **Infinite-time change of variables for the upcrossing correlation integral**
(`arxiv.tex:1317, 1321`). -/
theorem integral_Ioi_integrandUpcrossing_scaled {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing (fun s ↦ σ ^ 2 * g (s / τ)) u t =
      τ⁻¹ * ∫ s in Set.Ioi (0 : ℝ), integrandUpcrossing g (u / σ) s := by
  simp_rw [integrandUpcrossing_scaled hg hσ hτ u, integral_const_mul]
  rw [setIntegral_Ioi_comp_div (f := fun s ↦ integrandUpcrossing g (u / σ) s) hτ]
  field_simp [hτ.ne']

/-- **Infinite-time change of variables for the total-crossing correlation integral**
(`arxiv.tex:1323`). -/
theorem integral_Ioi_integrandCrossing_scaled {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), integrandCrossing (fun s ↦ σ ^ 2 * g (s / τ)) u t =
      τ⁻¹ * ∫ s in Set.Ioi (0 : ℝ), integrandCrossing g (u / σ) s := by
  simp_rw [integrandCrossing_scaled hg hσ hτ u, integral_const_mul]
  rw [setIntegral_Ioi_comp_div (f := fun s ↦ integrandCrossing g (u / σ) s) hτ]
  field_simp [hτ.ne']

private lemma scaled_acf_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (σ τ : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ ↦ σ ^ 2 * g (s / τ)) :=
  contDiff_const.mul (hg.comp (contDiff_id.div_const τ))

private lemma scaled_acf_pos {g : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ) (hg_pos : 0 < g 0) (τ : ℝ) :
    0 < (fun s : ℝ ↦ σ ^ 2 * g (s / τ)) 0 := by
  simpa [zero_div] using mul_pos (sq_pos_of_pos hσ) hg_pos

private lemma scaled_acf_lt {g : ℝ → ℝ} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hg_lt : ∀ s ≠ 0, |g s| < g 0) :
    ∀ s ≠ 0, |(fun t : ℝ ↦ σ ^ 2 * g (t / τ)) s| < (fun t : ℝ ↦ σ ^ 2 * g (t / τ)) 0 := by
  intro s hs
  simp only [zero_div, abs_mul, abs_of_pos (sq_pos_of_pos hσ)]
  exact mul_lt_mul_of_pos_left (hg_lt (s / τ) (div_ne_zero hs hτ.ne')) (sq_pos_of_pos hσ)

private lemma scaled_acf_tendsto {g : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hg_tendsto : Tendsto g atTop (𝓝 0)) (σ : ℝ) :
    Tendsto (fun s : ℝ ↦ σ ^ 2 * g (s / τ)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun s : ℝ ↦ s / τ) atTop atTop :=
    tendsto_id.atTop_div_const hτ
  simpa using (hg_tendsto.comp hdiv).const_mul (σ ^ 2)

private lemma scaled_sqrt_ratio_inv {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) :
    √((-deriv^[2] (fun s ↦ σ ^ 2 * g (s / τ)) 0) / (σ ^ 2 * g 0)) =
      τ⁻¹ * √((-deriv^[2] g 0) / g 0) := by
  rw [deriv2_scaled_acf hg σ τ 0, zero_div]
  have hrat : -((σ ^ 2 / τ ^ 2) * deriv^[2] g 0) / (σ ^ 2 * g 0) =
      τ⁻¹ ^ 2 * ((-deriv^[2] g 0) / g 0) := by
    rw [show -((σ ^ 2 / τ ^ 2) * deriv^[2] g 0) = (σ ^ 2 / τ ^ 2) * (-deriv^[2] g 0) by ring,
      mul_div_mul_comm]
    congr 1
    field_simp [hσ.ne', hτ.ne']
  rw [hrat, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hτ.le)]

private lemma scaled_exp_level {g : ℝ → ℝ} (σ u : ℝ) :
    Real.exp (-u ^ 2 / (2 * (σ ^ 2 * g 0))) = Real.exp (-(u / σ) ^ 2 / (2 * g 0)) := by
  congr 1
  rw [show -(u / σ) ^ 2 / (2 * g 0) = -((u ^ 2 / σ ^ 2) / (2 * g 0)) by ring, div_div,
    show σ ^ 2 * (2 * g 0) = 2 * (σ ^ 2 * g 0) by ring, neg_div]

/-- **Dimensionless form of the mean upcrossing count** (`arxiv.tex:1306`). -/
theorem expected_ncard_upcrossing_Ioc_scaled {g : ℝ → ℝ} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hX : IsStationaryCenteredGaussianProcess X P (fun s ↦ σ ^ 2 * g (s / τ)))
    (hg : ContDiff ℝ 2 g) (hg_pos : 0 < g 0) (hg_lt : ∀ s ≠ 0, |g s| < g 0)
    {U : Set ℝ} (hU : IsOpen U) {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) (hT : 0 ≤ T) (u : ℝ) :
    ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P =
      (T / τ) * ((2 * Real.pi)⁻¹ * √((-deriv^[2] g 0) / g 0) *
        Real.exp (-(u / σ) ^ 2 / (2 * g 0))) := by
  rw [expected_ncard_upcrossing_Ioc_eq hX (scaled_acf_contDiff hg σ τ) (scaled_acf_pos hσ hg_pos τ)
    (scaled_acf_lt hσ hτ hg_lt) hU h0T_U hpath hT u]
  simp only [zero_div]
  rw [scaled_sqrt_ratio_inv hg hσ hτ, scaled_exp_level σ u]
  ring

/-- **Dimensionless form of the finite-time upcrossing variance** (`arxiv.tex:1312`). -/
theorem variance_ncard_upcrossing_Ioc_scaled {g : ℝ → ℝ} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hX : IsStationaryCenteredGaussianProcess X P (fun s ↦ σ ^ 2 * g (s / τ)))
    (hg : ContDiff ℝ 2 g) (hg_pos : 0 < g 0) (hg_lt : ∀ s ≠ 0, |g s| < g 0)
    (hg_tendsto : Tendsto g atTop (𝓝 0)) {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable (fun s ↦ σ ^ 2 * g (s / τ)) T₀)
    (hT : 0 < T) (u : ℝ) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] =
      (T / τ) * ((2 * Real.pi)⁻¹ * √((-deriv^[2] g 0) / g 0) *
          Real.exp (-(u / σ) ^ 2 / (2 * g 0)) +
        2 * ∫ s in Set.Ioc 0 (T / τ), (1 - (τ / T) * s) * integrandUpcrossing g (u / σ) s) := by
  rw [variance_ncard_upcrossing_Ioc_eq_exact hX (scaled_acf_contDiff hg σ τ)
    (scaled_acf_pos hσ hg_pos τ) (scaled_acf_lt hσ hτ hg_lt) (scaled_acf_tendsto hτ hg_tendsto σ)
    hU h0T_U hpath hT₀ hgeman hT u]
  simp only [zero_div]
  rw [scaled_sqrt_ratio_inv hg hσ hτ, scaled_exp_level σ u,
    integral_Ioc_integrandUpcrossing_scaled hg hσ hτ u T]
  ring

/-- **Dimensionless form of the mean total-crossing count** (`arxiv.tex:1323`). -/
theorem expected_ncard_levelSet_Ioc_scaled {g : ℝ → ℝ} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hX : IsStationaryCenteredGaussianProcess X P (fun s ↦ σ ^ 2 * g (s / τ)))
    (hg : ContDiff ℝ 2 g) (hg_pos : 0 < g 0) (hg_lt : ∀ s ≠ 0, |g s| < g 0)
    {U : Set ℝ} (hU : IsOpen U) {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) (hT : 0 ≤ T) (u : ℝ) :
    ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P =
      (T / τ) * (Real.pi⁻¹ * √((-deriv^[2] g 0) / g 0) * Real.exp (-(u / σ) ^ 2 / (2 * g 0))) := by
  rw [expected_ncard_levelSet_Ioc_eq hX (scaled_acf_contDiff hg σ τ) (scaled_acf_pos hσ hg_pos τ)
    (scaled_acf_lt hσ hτ hg_lt) hU h0T_U hpath hT u]
  simp only [zero_div]
  rw [scaled_sqrt_ratio_inv hg hσ hτ, scaled_exp_level σ u]
  ring

/-- **Dimensionless form of the finite-time total-crossing variance** (`arxiv.tex:1323`). -/
theorem variance_ncard_levelSet_Ioc_scaled {g : ℝ → ℝ} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hX : IsStationaryCenteredGaussianProcess X P (fun s ↦ σ ^ 2 * g (s / τ)))
    (hg : ContDiff ℝ 2 g) (hg_pos : 0 < g 0) (hg_lt : ∀ s ≠ 0, |g s| < g 0)
    (hg_tendsto : Tendsto g atTop (𝓝 0)) {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable (fun s ↦ σ ^ 2 * g (s / τ)) T₀)
    (hT : 0 < T) (u : ℝ) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] =
      (T / τ) * (Real.pi⁻¹ * √((-deriv^[2] g 0) / g 0) *
          Real.exp (-(u / σ) ^ 2 / (2 * g 0)) +
        2 * ∫ s in Set.Ioc 0 (T / τ), (1 - (τ / T) * s) * integrandCrossing g (u / σ) s) := by
  rw [variance_ncard_levelSet_Ioc_eq_exact hX (scaled_acf_contDiff hg σ τ)
    (scaled_acf_pos hσ hg_pos τ) (scaled_acf_lt hσ hτ hg_lt) (scaled_acf_tendsto hτ hg_tendsto σ)
    hU h0T_U hpath hT₀ hgeman hT u]
  simp only [zero_div]
  rw [scaled_sqrt_ratio_inv hg hσ hτ, scaled_exp_level σ u,
    integral_Ioc_integrandCrossing_scaled hg hσ hτ u T]
  ring

private lemma scaled_sqrt_ratio {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) :
    √((σ ^ 2 * g 0) / (-deriv^[2] (fun s ↦ σ ^ 2 * g (s / τ)) 0)) =
      τ * √(g 0 / (-deriv^[2] g 0)) := by
  rw [deriv2_scaled_acf hg σ τ 0, zero_div]
  have hrat : (σ ^ 2 * g 0) / (-((σ ^ 2 / τ ^ 2) * deriv^[2] g 0)) =
      τ ^ 2 * (g 0 / (-deriv^[2] g 0)) := by
    rw [show -((σ ^ 2 / τ ^ 2) * deriv^[2] g 0) = (σ ^ 2 / τ ^ 2) * (-deriv^[2] g 0) by ring,
      mul_div_mul_comm]
    congr 1
    field_simp [hσ.ne', hτ.ne']
  rw [hrat, Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ.le]

private lemma scaled_exp_pos_level {g : ℝ → ℝ} (σ u : ℝ) :
    Real.exp (u ^ 2 / (2 * (σ ^ 2 * g 0))) = Real.exp ((u / σ) ^ 2 / (2 * g 0)) := by
  congr 1
  rw [div_pow, div_div, show σ ^ 2 * (2 * g 0) = 2 * (σ ^ 2 * g 0) by ring]

/-- **Dimensional and timescale invariance of `fanoUpcrossing`** (`arxiv.tex:1321`):
`fanoUpcrossing (fun t ↦ σ² g(t / τ)) u = fanoUpcrossing g (u / σ)`, independent of `τ`. -/
theorem fanoUpcrossing_scaled {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {σ τ : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ) (u : ℝ) :
    fanoUpcrossing (fun t ↦ σ ^ 2 * g (t / τ)) u = fanoUpcrossing g (u / σ) := by
  simp only [fanoUpcrossing_def, zero_div]
  rw [scaled_sqrt_ratio hg hσ hτ, scaled_exp_pos_level σ u,
    integral_Ioi_integrandUpcrossing_scaled hg hσ hτ u]
  field_simp [hτ.ne']

/-- **Dimensional and timescale invariance of `fanoCrossing`** (`arxiv.tex:1323`):
`fanoCrossing (fun t ↦ σ² g(t / τ)) u = fanoCrossing g (u / σ)`, independent of `τ`. -/
theorem fanoCrossing_scaled {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {σ τ : ℝ} (hσ : 0 < σ)
    (hτ : 0 < τ) (u : ℝ) :
    fanoCrossing (fun t ↦ σ ^ 2 * g (t / τ)) u = fanoCrossing g (u / σ) := by
  simp only [fanoCrossing_def, zero_div]
  rw [scaled_sqrt_ratio hg hσ hτ, scaled_exp_pos_level σ u,
    integral_Ioi_integrandCrossing_scaled hg hσ hτ u]
  field_simp [hτ.ne']

/-- **Timescale invariance of `fanoUpcrossing`** (`arxiv.tex:1319-1321`): rescaling time
`t ↦ t / τ` (`0 < τ`) leaves `fanoUpcrossing` invariant. -/
theorem fanoUpcrossing_time_invariant {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {τ : ℝ} (hτ : 0 < τ)
    (u : ℝ) :
    fanoUpcrossing (fun t ↦ g (t / τ)) u = fanoUpcrossing g u := by
  simpa using fanoUpcrossing_scaled hg one_pos hτ u

/-- **Timescale invariance of `fanoCrossing`** (`arxiv.tex:1323`): rescaling time `t ↦ t / τ`
(`0 < τ`) leaves `fanoCrossing` invariant. -/
theorem fanoCrossing_time_invariant {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {τ : ℝ} (hτ : 0 < τ)
    (u : ℝ) :
    fanoCrossing (fun t ↦ g (t / τ)) u = fanoCrossing g u := by
  simpa using fanoCrossing_scaled hg one_pos hτ u

end Scaling

end Papers.arxiv_2605_25278

end
