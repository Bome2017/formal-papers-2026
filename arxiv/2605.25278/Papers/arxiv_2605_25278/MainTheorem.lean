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

public import Papers.arxiv_2605_25278.VarianceAsymptotics
public import Papers.arxiv_2605_25278.SmoothRealization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Main Theorems: Arbitrary-Level Crossing Mean, Variance, Long-Time Limits, and Fano Factors

Main results of Sections 2 and 3 of `arXiv:2605.25278` for stationary centered Gaussian processes
with `C¹` sample paths and `C²` autocorrelation function `r`:
1. **Level-sign parity**: `integrandUpcrossing_neg_level` and `integrandCrossing_neg_level`.
2. **Expectation formulas**: `expected_ncard_{upcrossing,downcrossing,levelSet}_{Ioc,Icc}_eq`.
3. **Finite-time exact variance formulas**:
   `variance_ncard_{upcrossing,downcrossing,levelSet}_{Ioc,Icc}_eq_exact` (Theorems 3.1 and 3.2,
   plus the matching downcrossing identity).
4. **Long-time asymptotics and Fano factors**: `fanoUpcrossing_eq_one_add_div`,
   `fanoCrossing_eq_one_add_div`, pure-DCT `L¹` convergence (`*_of_L1`), and Piterbarg
   convergence (`*_of_piterbarg`).
5. **Non-vacuity witness**: `exists_main_theorem_witness`, constructing a genuine `C¹`-path
   stationary centered Gaussian process with squared-exponential covariance `t ↦ exp (-t^2 / 2)`
   satisfying all joint hypotheses simultaneously.

## Main declarations

- `Papers.arxiv_2605_25278.integrandUpcrossing_neg_level`, `integrandCrossing_neg_level`,
  `fanoUpcrossing_neg_level`, `fanoCrossing_neg_level`
- `Papers.arxiv_2605_25278.expected_ncard_upcrossing_Icc_eq`,
  `expected_ncard_upcrossing_Ioc_eq`, `expected_ncard_downcrossing_Icc_eq`,
  `expected_ncard_downcrossing_Ioc_eq`, `expected_ncard_downcrossing_Ioc_eq_upcrossing`,
  `expected_ncard_levelSet_Icc_eq`, `expected_ncard_levelSet_Ioc_eq`,
  `expected_ncard_levelSet_Ioc_eq_two_mul_upcrossing`
- `Papers.arxiv_2605_25278.variance_ncard_upcrossing_Icc_eq_exact`,
  `variance_ncard_upcrossing_Ioc_eq_exact`, `variance_ncard_downcrossing_Icc_eq_exact`,
  `variance_ncard_downcrossing_Ioc_eq_exact`, `variance_ncard_levelSet_Icc_eq_exact`,
  `variance_ncard_levelSet_Ioc_eq_exact`
- `Papers.arxiv_2605_25278.fanoUpcrossing_eq_one_add_div`, `fanoCrossing_eq_one_add_div`,
  `tendsto_variance_div_T_upcrossing_of_L1`, `tendsto_variance_div_expected_upcrossing_of_L1`,
  `tendsto_variance_div_T_downcrossing_of_L1`, `tendsto_variance_div_expected_downcrossing_of_L1`,
  `tendsto_variance_div_T_levelSet_of_L1`, `tendsto_variance_div_expected_levelSet_of_L1`,
  `tendsto_variance_div_T_upcrossing_of_piterbarg`,
  `tendsto_variance_div_expected_upcrossing_of_piterbarg`,
  `tendsto_variance_div_T_downcrossing_of_piterbarg`,
  `tendsto_variance_div_expected_downcrossing_of_piterbarg`,
  `tendsto_variance_div_T_levelSet_of_piterbarg`,
  `tendsto_variance_div_expected_levelSet_of_piterbarg`
- `Papers.arxiv_2605_25278.exists_main_theorem_witness`

## Source correspondence

- `arxiv.tex` (`arXiv:2605.25278`):
  `section:description_of_problem`, `eq:rice_formula_specific_main`, `eq:rice_formula_gaussian`,
  `eq:rice_formula_gaussian_cross`, `eq:fano_factor_upcrossing_1_main`,
  `eq:fano_factor_upcrossing_1_main_cross`, `thrm:main_theorem_upcrossing`,
  `eq:variance_finite_time_final`, `eq:Iup_final_result_owensT`,
  `eq:variance_infinite_time_final`, `eq:fano_factor_final`, `thrm:main_theorem_crossing`,
  `eq:variance_finite_time_final_cross`, `eq:I_final_result_owensT_crossing_main`,
  `eq:variance_infinite_time_final_cross`, `eq:fano_factor_final_cross`,
  `section:variance_derivation1`, `section:crossings`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2605_25278

/-! ### 1. Level-Sign Parity and Symmetry -/

section LevelParity

private lemma corrGamma_neg_level (r : ℝ → ℝ) (u t : ℝ) :
    corrGamma r (-u) t = -corrGamma r u t := by
  simp only [corrGamma_def]; ring

/-- Level-sign parity `integrandUpcrossing r (-u) t = integrandUpcrossing r u t`. -/
theorem integrandUpcrossing_neg_level (r : ℝ → ℝ) (u t : ℝ) :
    integrandUpcrossing r (-u) t = integrandUpcrossing r u t := by
  simp only [integrandUpcrossing_def, corrGamma_neg_level, neg_sq]
  have hneg1 : corrAlpha r t * (-corrGamma r u t) / √(corrAlpha r t + corrBeta r t) =
      -(corrAlpha r t * corrGamma r u t / √(corrAlpha r t + corrBeta r t)) := by ring
  have hneg2 : -corrGamma r u t * √(2 * corrAlpha r t * corrBeta r t /
        (corrAlpha r t + corrBeta r t)) =
      -(corrGamma r u t * √(2 * corrAlpha r t * corrBeta r t /
        (corrAlpha r t + corrBeta r t))) := by ring
  rw [hneg1, hneg2, TauCeti.Real.erf_neg, Real.owensT_neg_left]
  ring

/-- Level-sign parity `integrandCrossing r (-u) t = integrandCrossing r u t`. -/
theorem integrandCrossing_neg_level (r : ℝ → ℝ) (u t : ℝ) :
    integrandCrossing r (-u) t = integrandCrossing r u t := by
  simp only [integrandCrossing_def, corrGamma_neg_level, neg_sq]
  have hneg1 : corrAlpha r t * (-corrGamma r u t) / √(corrAlpha r t + corrBeta r t) =
      -(corrAlpha r t * corrGamma r u t / √(corrAlpha r t + corrBeta r t)) := by ring
  have hneg2 : -corrGamma r u t * √(2 * corrAlpha r t * corrBeta r t /
        (corrAlpha r t + corrBeta r t)) =
      -(corrGamma r u t * √(2 * corrAlpha r t * corrBeta r t /
        (corrAlpha r t + corrBeta r t))) := by ring
  rw [hneg1, hneg2, TauCeti.Real.erf_neg, Real.owensT_neg_left]
  ring

/-- Level-sign symmetry `fanoUpcrossing r (-u) = fanoUpcrossing r u`. -/
theorem fanoUpcrossing_neg_level (r : ℝ → ℝ) (u : ℝ) :
    fanoUpcrossing r (-u) = fanoUpcrossing r u := by
  simp only [fanoUpcrossing_def, neg_sq, integrandUpcrossing_neg_level]

/-- Level-sign symmetry `fanoCrossing r (-u) = fanoCrossing r u`. -/
theorem fanoCrossing_neg_level (r : ℝ → ℝ) (u : ℝ) :
    fanoCrossing r (-u) = fanoCrossing r u := by
  simp only [fanoCrossing_def, neg_sq, integrandCrossing_neg_level]

end LevelParity

/-! ### 2. Stationary Kac–Rice Helpers and Expectation Theorems -/

section Expectations

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}

private lemma statKernel_cov_eq (hX : IsStationaryCenteredGaussianProcess X P r) (s t : ℝ) :
    statKernel r s t = ∫ ω, X s ω * X t ω ∂P := by
  rw [statKernel_apply, hX.cov_sub s t]

private lemma det_kacCovPair_statKernel_pos (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (s : ℝ) :
    0 < (kacCovPair (statKernel r) s).det := by
  rw [kacCovPair_statKernel_eq hX s, det_covMatP]
  exact mul_pos hr_pos (neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt)

private lemma posDef_kacCovQuad_statKernel (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {s t : ℝ} (hst : s ≠ t) :
    (kacCovQuad (statKernel r) s t).PosDef := by
  rw [show t = s + (t - s) by ring, kacCovQuad_statKernel_eq]
  exact posDef_covMatQ hX hr_smooth hr_pos hr_lt hr_tendsto (sub_ne_zero.mpr hst.symm)

private lemma isStationaryCenteredGaussianProcess_neg
    (hX : IsStationaryCenteredGaussianProcess X P r) :
    IsStationaryCenteredGaussianProcess (fun t ω ↦ -X t ω) P r := by
  rw [isStationaryCenteredGaussianProcess_iff]
  refine ⟨(hX.isGaussianProcess.smul (fun _ ↦ (-1 : ℝ))).congr
      (fun t ↦ Eventually.of_forall fun ω ↦ by simp),
    fun t ↦ by simp [integral_neg, hX.integral_eq_zero t],
    fun s t ↦ by
      simp only [neg_mul_neg]
      simpa using hX.cov_sub s (s + t)⟩

private lemma ae_ne_level_zero (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_pos : 0 < r 0) (u : ℝ) : ∀ᵐ ω ∂P, X 0 ω ≠ u := by
  have : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  have hvar0 : 0 < Var[X 0; P] := by
    rw [variance_eq_sub (hX.isGaussianProcess.hasGaussianLaw_eval 0).memLp_two,
      hX.integral_eq_zero 0, zero_pow two_ne_zero, sub_zero]
    have hsq : ∫ ω, (X 0 ^ 2) ω ∂P = r 0 := by
      have hc := hX.cov_sub 0 0; simp only [sub_self] at hc
      simpa [sq] using hc
    rwa [hsq]
  have h := ae_ne_level_countable (Y := X) (D := {(0 : ℝ)}) u (Set.countable_singleton 0)
    (fun t ht ↦ by
      rw [Set.mem_singleton_iff.1 ht]; exact hX.isGaussianProcess.hasGaussianLaw_eval 0)
    (fun t ht ↦ by rw [Set.mem_singleton_iff.1 ht]; exact hvar0)
  exact h.mono fun ω hω ↦ hω 0 rfl

/-- **Kac–Rice mean formula for strict upcrossings on `[0, T]`** (`eq:rice_formula_specific_main`,
`eq:rice_formula_gaussian`). -/
theorem expected_ncard_upcrossing_Icc_eq (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    {U : Set ℝ} (hU : IsOpen U) {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) (hT : 0 ≤ T) (u : ℝ) :
    ∫ ω, (Set.ncard {t ∈ Set.Icc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P =
      T * ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) := by
  have hq := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  rw [integral_ncard_upcrossing_Icc_eq hT u hX.isGaussianProcess hX.integral_eq_zero
    (statKernel_cov_eq hX) hU h0T_U hpath (contDiff_statKernel hr_smooth).contDiffOn
    fun s _ ↦ det_kacCovPair_statKernel_pos hX hr_smooth hr_pos hr_lt s]
  simp_rw [upcrossingDensity1_statKernel_eq hX hr_pos hq u]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- **Kac–Rice mean formula for strict upcrossings on `(0, T]`** (`eq:rice_formula_specific_main`,
`eq:rice_formula_gaussian`). -/
theorem expected_ncard_upcrossing_Ioc_eq (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    {U : Set ℝ} (hU : IsOpen U) {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) (hT : 0 ≤ T) (u : ℝ) :
    ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P =
      T * ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) := by
  have hq := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  rw [integral_ncard_upcrossing_Ioc_eq hT u hX.isGaussianProcess hX.integral_eq_zero
    (statKernel_cov_eq hX) hU h0T_U hpath (contDiff_statKernel hr_smooth).contDiffOn
    fun s _ ↦ det_kacCovPair_statKernel_pos hX hr_smooth hr_pos hr_lt s]
  simp_rw [upcrossingDensity1_statKernel_eq hX hr_pos hq u]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- **Kac–Rice mean formula for strict downcrossings on `[0, T]`**. -/
theorem expected_ncard_downcrossing_Icc_eq (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    {U : Set ℝ} (hU : IsOpen U) {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) (hT : 0 ≤ T) (u : ℝ) :
    ∫ ω, (Set.ncard {t ∈ Set.Icc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} : ℝ) ∂P =
      T * ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) := by
  have hq := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  rw [integral_ncard_downcrossing_Icc_eq hT u hX.isGaussianProcess hX.integral_eq_zero
    (statKernel_cov_eq hX) hU h0T_U hpath (contDiff_statKernel hr_smooth).contDiffOn
    fun s _ ↦ det_kacCovPair_statKernel_pos hX hr_smooth hr_pos hr_lt s]
  simp_rw [downcrossingDensity1_statKernel_eq hX hr_pos hq u]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- **Kac–Rice mean formula for strict downcrossings on `(0, T]`**. -/
theorem expected_ncard_downcrossing_Ioc_eq (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    {U : Set ℝ} (hU : IsOpen U) {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) (hT : 0 ≤ T) (u : ℝ) :
    ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} : ℝ) ∂P =
      T * ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) := by
  have hq := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  rw [integral_ncard_downcrossing_Ioc_eq hT u hX.isGaussianProcess hX.integral_eq_zero
    (statKernel_cov_eq hX) hU h0T_U hpath (contDiff_statKernel hr_smooth).contDiffOn
    fun s _ ↦ det_kacCovPair_statKernel_pos hX hr_smooth hr_pos hr_lt s]
  simp_rw [downcrossingDensity1_statKernel_eq hX hr_pos hq u]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Mean downcrossing count equals mean upcrossing count (`arxiv.tex:240`). -/
theorem expected_ncard_downcrossing_Ioc_eq_upcrossing
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) (hT : 0 ≤ T)
    (u : ℝ) :
    ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} : ℝ) ∂P =
      ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P := by
  rw [expected_ncard_downcrossing_Ioc_eq hX hr_smooth hr_pos hr_lt hU h0T_U hpath hT u,
    expected_ncard_upcrossing_Ioc_eq hX hr_smooth hr_pos hr_lt hU h0T_U hpath hT u]

/-- **Kac–Rice mean formula for total level crossings on `[0, T]`**
(`eq:rice_formula_gaussian_cross`, Eq. 279). -/
theorem expected_ncard_levelSet_Icc_eq (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    {U : Set ℝ} (hU : IsOpen U) {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) (hT : 0 ≤ T) (u : ℝ) :
    ∫ ω, (Set.ncard {t ∈ Set.Icc 0 T | X t ω = u} : ℝ) ∂P =
      T * (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) := by
  have hq := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  rw [integral_ncard_levelSet_Icc_eq hT u hX.isGaussianProcess hX.integral_eq_zero
    (statKernel_cov_eq hX) hU h0T_U hpath (contDiff_statKernel hr_smooth).contDiffOn
    fun s _ ↦ det_kacCovPair_statKernel_pos hX hr_smooth hr_pos hr_lt s]
  simp_rw [levelCrossingDensity1_statKernel_eq hX hr_pos hq u]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- **Kac–Rice mean formula for total level crossings on `(0, T]`**
(`eq:rice_formula_gaussian_cross`, Eq. 279). -/
theorem expected_ncard_levelSet_Ioc_eq (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    {U : Set ℝ} (hU : IsOpen U) {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) (hT : 0 ≤ T) (u : ℝ) :
    ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P =
      T * (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) := by
  have hq := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  rw [integral_ncard_levelSet_Ioc_eq hT u hX.isGaussianProcess hX.integral_eq_zero
    (statKernel_cov_eq hX) hU h0T_U hpath (contDiff_statKernel hr_smooth).contDiffOn
    fun s _ ↦ det_kacCovPair_statKernel_pos hX hr_smooth hr_pos hr_lt s]
  simp_rw [levelCrossingDensity1_statKernel_eq hX hr_pos hq u]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Mean total crossing count equals twice the mean upcrossing count (`arxiv.tex:277`). -/
theorem expected_ncard_levelSet_Ioc_eq_two_mul_upcrossing
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) (hT : 0 ≤ T)
    (u : ℝ) :
    ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P =
      2 * ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P := by
  rw [expected_ncard_levelSet_Ioc_eq hX hr_smooth hr_pos hr_lt hU h0T_U hpath hT u,
    expected_ncard_upcrossing_Ioc_eq hX hr_smooth hr_pos hr_lt hU h0T_U hpath hT u]
  ring

end Expectations

/-! ### 3. Exact Finite-Time Variance Theorems (Theorems 3.1 and 3.2) -/

section ExactVariance

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}

private lemma volume_diag_eq_zero :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  rw [Measure.volume_eq_prod,
    Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
  have hslice : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 :=
    fun x ↦ by
      rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} from by ext y; simp [eq_comm],
        Real.volume_singleton]
  simp_rw [hslice, lintegral_zero]

private lemma ae_offDiag_restrict (S : Set (ℝ × ℝ)) :
    ∀ᵐ p ∂(volume.restrict S), p.1 ≠ p.2 := by
  rw [ae_iff]
  simp only [not_ne_iff]
  exact measure_mono_null (fun _ h ↦ h) (le_antisymm
    (((Measure.restrict_le_self : volume.restrict S ≤ volume) _).trans_eq volume_diag_eq_zero)
    bot_le)

/-- **Theorem 3.1 (`thrm:main_theorem_upcrossing`) on `[0, T]`**: exact finite-time variance of
strict upcrossings (`eq:variance_finite_time_final`, `eq:Iup_final_result_owensT`). -/
theorem variance_ncard_upcrossing_Icc_eq_exact (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hT : 0 < T) (u : ℝ) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Icc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] =
      T * ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) +
        2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandUpcrossing r u t := by
  have hq := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  have hint₂ := integrableOn_upcrossingDensity2_of_geman hX hr_smooth hr_pos hr_lt hr_tendsto
    hT₀ hgeman hT.le u
  rw [variance_ncard_upcrossing_Icc_eq_prod hT.le u hX.isGaussianProcess hX.integral_eq_zero
    (statKernel_cov_eq hX) hU h0T_U hpath (contDiff_statKernel hr_smooth).contDiffOn
    (fun s _ ↦ det_kacCovPair_statKernel_pos hX hr_smooth hr_pos hr_lt s)
    (fun s _ t _ hst ↦ posDef_kacCovQuad_statKernel hX hr_smooth hr_pos hr_lt hr_tendsto hst)
    hint₂]
  have hmean : ∫ s in (0 : ℝ)..T, upcrossingDensity1 (statKernel r) u s =
      T * ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) := by
    simp_rw [upcrossingDensity1_statKernel_eq hX hr_pos hq u]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hbox : ∫ p in Set.Icc 0 T ×ˢ Set.Icc 0 T, (upcrossingDensity2 (statKernel r) u p.1 p.2 -
        upcrossingDensity1 (statKernel r) u p.1 * upcrossingDensity1 (statKernel r) u p.2) =
      ∫ p in Set.Icc 0 T ×ˢ Set.Icc 0 T,
        (if p.1 = p.2 then 0 else integrandUpcrossing r u (p.2 - p.1)) := by
    refine integral_congr_ae ((ae_offDiag_restrict _).mono fun p hp ↦ ?_)
    dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    exact upcrossingDensity2_sub_prod_eq_integrandUpcrossing hX hr_smooth hr_pos hr_lt hr_tendsto
      hp u
  rw [hmean, hbox, integral_Icc_prod_sub_eq hT (integrandUpcrossing_neg_lag hX u)
    (integrableOn_Ioc_integrandUpcrossing_of_geman hX hr_smooth hr_pos hr_lt hr_tendsto hT₀ hgeman
      u hT), add_comm]

/-- **Theorem 3.1 (`thrm:main_theorem_upcrossing`) on `(0, T]`**: exact finite-time variance of
strict upcrossings (`eq:variance_finite_time_final`, `eq:Iup_final_result_owensT`). -/
theorem variance_ncard_upcrossing_Ioc_eq_exact (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hT : 0 < T) (u : ℝ) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] =
      T * ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) +
        2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandUpcrossing r u t := by
  have hae := ae_ne_level_zero hX hr_pos u
  rw [variance_congr (hae.mono fun ω hω ↦ by rw [Real.ncard_upcrossing_Ioc_eq_Icc hω])]
  exact variance_ncard_upcrossing_Icc_eq_exact hX hr_smooth hr_pos hr_lt hr_tendsto hU h0T_U hpath
    hT₀ hgeman hT u

/-- Exact finite-time variance of strict downcrossings on `[0, T]` (`arxiv.tex:240`), derived by
sign reversal `Z := -X` at `-u` and `integrandUpcrossing_neg_level`. -/
theorem variance_ncard_downcrossing_Icc_eq_exact (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hT : 0 < T) (u : ℝ) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Icc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} : ℝ); P] =
      T * ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) +
        2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandUpcrossing r u t := by
  let Z : ℝ → Ω → ℝ := fun t ω ↦ -X t ω
  have hZ : IsStationaryCenteredGaussianProcess Z P r :=
    isStationaryCenteredGaussianProcess_neg hX
  have hmain := variance_ncard_upcrossing_Icc_eq_exact hZ
    hr_smooth hr_pos hr_lt hr_tendsto hU h0T_U (fun ω ↦ (hpath ω).neg) hT₀ hgeman hT (-u)
  simp_rw [show ∀ ω, {t ∈ Set.Icc 0 T | Z t ω = -u ∧ 0 < deriv (Z · ω) t} =
      {t ∈ Set.Icc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} from fun ω ↦ by
    ext t; simp [Z, deriv.fun_neg]] at hmain
  simpa [neg_sq, integrandUpcrossing_neg_level] using hmain

/-- Exact finite-time variance of strict downcrossings on `(0, T]` (`arxiv.tex:240`). -/
theorem variance_ncard_downcrossing_Ioc_eq_exact (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hT : 0 < T) (u : ℝ) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} : ℝ); P] =
      T * ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) +
        2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandUpcrossing r u t := by
  have hae := ae_ne_level_zero hX hr_pos u
  rw [variance_congr (hae.mono fun ω hω ↦ by rw [Real.ncard_downcrossing_Ioc_eq_Icc hω])]
  exact variance_ncard_downcrossing_Icc_eq_exact hX hr_smooth hr_pos hr_lt hr_tendsto hU h0T_U
    hpath hT₀ hgeman hT u

/-- **Theorem 3.2 (`thrm:main_theorem_crossing`) on `[0, T]`**: exact finite-time variance of
total level crossings (`eq:variance_finite_time_final_cross`,
`eq:I_final_result_owensT_crossing_main`). -/
theorem variance_ncard_levelSet_Icc_eq_exact (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hT : 0 < T) (u : ℝ) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Icc 0 T | X t ω = u} : ℝ); P] =
      T * (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) +
        2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandCrossing r u t := by
  have hq := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  have hint₂ := integrableOn_levelCrossingDensity2_of_geman hX hr_smooth hr_pos hr_lt hr_tendsto
    hT₀ hgeman hT.le u
  rw [variance_ncard_levelSet_Icc_eq_prod hT.le u hX.isGaussianProcess hX.integral_eq_zero
    (statKernel_cov_eq hX) hU h0T_U hpath (contDiff_statKernel hr_smooth).contDiffOn
    (fun s _ ↦ det_kacCovPair_statKernel_pos hX hr_smooth hr_pos hr_lt s)
    (fun s _ t _ hst ↦ posDef_kacCovQuad_statKernel hX hr_smooth hr_pos hr_lt hr_tendsto hst)
    hint₂]
  have hmean : ∫ s in (0 : ℝ)..T, levelCrossingDensity1 (statKernel r) u s =
      T * (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) := by
    simp_rw [levelCrossingDensity1_statKernel_eq hX hr_pos hq u]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hbox : ∫ p in Set.Icc 0 T ×ˢ Set.Icc 0 T, (levelCrossingDensity2 (statKernel r) u p.1 p.2 -
        levelCrossingDensity1 (statKernel r) u p.1 * levelCrossingDensity1 (statKernel r) u p.2) =
      ∫ p in Set.Icc 0 T ×ˢ Set.Icc 0 T,
        (if p.1 = p.2 then 0 else integrandCrossing r u (p.2 - p.1)) := by
    refine integral_congr_ae ((ae_offDiag_restrict _).mono fun p hp ↦ ?_)
    dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    exact levelCrossingDensity2_sub_prod_eq_integrandCrossing hX hr_smooth hr_pos hr_lt hr_tendsto
      hp u
  rw [hmean, hbox, integral_Icc_prod_sub_eq hT (integrandCrossing_neg_lag hX u)
    (integrableOn_Ioc_integrandCrossing_of_geman hX hr_smooth hr_pos hr_lt hr_tendsto hT₀ hgeman u
      hT), add_comm]

/-- **Theorem 3.2 (`thrm:main_theorem_crossing`) on `(0, T]`**: exact finite-time variance of
total level crossings (`eq:variance_finite_time_final_cross`,
`eq:I_final_result_owensT_crossing_main`). -/
theorem variance_ncard_levelSet_Ioc_eq_exact (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {U : Set ℝ} (hU : IsOpen U)
    {T : ℝ} (h0T_U : Set.Icc 0 T ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hT : 0 < T) (u : ℝ) :
    Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] =
      T * (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) +
        2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandCrossing r u t := by
  have hae := ae_ne_level_zero hX hr_pos u
  rw [variance_congr (hae.mono fun ω hω ↦ by rw [Real.ncard_levelSet_Ioc_eq_Icc hω])]
  exact variance_ncard_levelSet_Icc_eq_exact hX hr_smooth hr_pos hr_lt hr_tendsto hU h0T_U hpath
    hT₀ hgeman hT u

end ExactVariance

/-! ### 4. Long-Time Asymptotics and Fano Factors -/

section LongTimeAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}

private lemma fanoUpcrossing_ratio_coeff {r₀ q₀ : ℝ} (hr₀ : 0 < r₀) (hq₀ : 0 < q₀) (u : ℝ) :
    2 / ((2 * Real.pi)⁻¹ * √(q₀ / r₀) * Real.exp (-u ^ 2 / (2 * r₀))) =
      4 * Real.pi * √(r₀ / q₀) * Real.exp (u ^ 2 / (2 * r₀)) := by
  rw [Real.sqrt_div hq₀.le, Real.sqrt_div hr₀.le,
    show -u ^ 2 / (2 * r₀) = -(u ^ 2 / (2 * r₀)) by ring, Real.exp_neg]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hr₀).ne', (Real.sqrt_pos.mpr hq₀).ne',
    (Real.exp_pos (u ^ 2 / (2 * r₀))).ne']
  ring

private lemma fanoCrossing_ratio_coeff {r₀ q₀ : ℝ} (hr₀ : 0 < r₀) (hq₀ : 0 < q₀) (u : ℝ) :
    2 / (Real.pi⁻¹ * √(q₀ / r₀) * Real.exp (-u ^ 2 / (2 * r₀))) =
      2 * Real.pi * √(r₀ / q₀) * Real.exp (u ^ 2 / (2 * r₀)) := by
  rw [Real.sqrt_div hq₀.le, Real.sqrt_div hr₀.le,
    show -u ^ 2 / (2 * r₀) = -(u ^ 2 / (2 * r₀)) by ring, Real.exp_neg]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hr₀).ne', (Real.sqrt_pos.mpr hq₀).ne',
    (Real.exp_pos (u ^ 2 / (2 * r₀))).ne']

/-- **Density-ratio representation of `fanoUpcrossing`** (Eqs. 313 and 910,
`eq:fano_factor_upcrossing_1_main`). -/
theorem fanoUpcrossing_eq_one_add_div (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) (u : ℝ) :
    fanoUpcrossing r u =
      1 + (2 * ∫ t in Set.Ioi (0 : ℝ),
          (upcrossingDensity2 (statKernel r) u 0 t -
            upcrossingDensity1 (statKernel r) u 0 * upcrossingDensity1 (statKernel r) u t)) /
        upcrossingDensity1 (statKernel r) u 0 := by
  have hq := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ),
        (upcrossingDensity2 (statKernel r) u 0 t -
          upcrossingDensity1 (statKernel r) u 0 * upcrossingDensity1 (statKernel r) u t) =
      ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simpa only [sub_zero] using upcrossingDensity2_sub_prod_eq_integrandUpcrossing hX hr_smooth
      hr_pos hr_lt hr_tendsto ht.ne u
  rw [hint_eq, upcrossingDensity1_statKernel_eq hX hr_pos hq u 0, fanoUpcrossing_def]
  set μ : ℝ := (2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))
  have hdiv : 2 / μ = 4 * Real.pi * √(r 0 / (-deriv^[2] r 0)) * Real.exp (u ^ 2 / (2 * r 0)) :=
    fanoUpcrossing_ratio_coeff hr_pos hq u
  rw [show (2 * ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t) / μ =
      (2 / μ) * ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t by ring, hdiv]

/-- **Density-ratio representation of `fanoCrossing`** (Eqs. 323 and 1158,
`eq:fano_factor_upcrossing_1_main_cross`). -/
theorem fanoCrossing_eq_one_add_div (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) (u : ℝ) :
    fanoCrossing r u =
      1 + (2 * ∫ t in Set.Ioi (0 : ℝ),
          (levelCrossingDensity2 (statKernel r) u 0 t -
            levelCrossingDensity1 (statKernel r) u 0 *
              levelCrossingDensity1 (statKernel r) u t)) /
        levelCrossingDensity1 (statKernel r) u 0 := by
  have hq := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ),
        (levelCrossingDensity2 (statKernel r) u 0 t -
          levelCrossingDensity1 (statKernel r) u 0 *
            levelCrossingDensity1 (statKernel r) u t) =
      ∫ t in Set.Ioi (0 : ℝ), integrandCrossing r u t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simpa only [sub_zero] using levelCrossingDensity2_sub_prod_eq_integrandCrossing hX hr_smooth
      hr_pos hr_lt hr_tendsto ht.ne u
  rw [hint_eq, levelCrossingDensity1_statKernel_eq hX hr_pos hq u 0, fanoCrossing_def]
  set μ : ℝ := Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))
  have hdiv : 2 / μ = 2 * Real.pi * √(r 0 / (-deriv^[2] r 0)) * Real.exp (u ^ 2 / (2 * r 0)) :=
    fanoCrossing_ratio_coeff hr_pos hq u
  rw [show (2 * ∫ t in Set.Ioi (0 : ℝ), integrandCrossing r u t) / μ =
      (2 / μ) * ∫ t in Set.Ioi (0 : ℝ), integrandCrossing r u t by ring, hdiv]

private lemma tendsto_variance_div_T_upcrossing_aux
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {U : Set ℝ} (hU : IsOpen U) (hIci_U : Set.Ici (0 : ℝ) ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hgeman : IsGemanIntegrable r T₀) (u : ℝ)
    (hcesaro : Tendsto (fun T : ℝ ↦ ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandUpcrossing r u t)
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t))) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
          T)
      atTop (𝓝 ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) +
        2 * ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t)) := by
  refine (tendsto_const_nhds.add (hcesaro.const_mul 2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hvar := variance_ncard_upcrossing_Ioc_eq_exact hX hr_smooth hr_pos hr_lt hr_tendsto hU
    (Set.Icc_subset_Ici_self.trans hIci_U) hpath hT₀ hgeman hT u
  rw [hvar]
  field_simp [hT.ne']

private lemma tendsto_variance_div_expected_upcrossing_aux
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) (u : ℝ)
    (hdivT : Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
          T)
      atTop (𝓝 ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) +
        2 * ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t))) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
          ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P)
      atTop (𝓝 (fanoUpcrossing r u)) := by
  have hq := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  set μ : ℝ := (2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))
  have hμ : 0 < μ := by positivity
  have hlim_eq : (μ + 2 * ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t) / μ =
      fanoUpcrossing r u := by
    rw [fanoUpcrossing_def, add_div, div_self hμ.ne',
      show (2 * ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t) / μ =
        (2 / μ) * ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t by ring,
      fanoUpcrossing_ratio_coeff hr_pos hq u]
  refine hlim_eq ▸ (hdivT.div_const μ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [expected_ncard_upcrossing_Ioc_eq hX hr_smooth hr_pos hr_lt hU
    (Set.Icc_subset_Ici_self.trans hIci_U) hpath hT.le u, div_div]

private lemma tendsto_variance_div_T_levelSet_aux
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {U : Set ℝ} (hU : IsOpen U) (hIci_U : Set.Ici (0 : ℝ) ⊆ U)
    (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hgeman : IsGemanIntegrable r T₀) (u : ℝ)
    (hcesaro : Tendsto (fun T : ℝ ↦ ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandCrossing r u t)
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), integrandCrossing r u t))) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] / T)
      atTop (𝓝 (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) +
        2 * ∫ t in Set.Ioi (0 : ℝ), integrandCrossing r u t)) := by
  refine (tendsto_const_nhds.add (hcesaro.const_mul 2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hvar := variance_ncard_levelSet_Ioc_eq_exact hX hr_smooth hr_pos hr_lt hr_tendsto hU
    (Set.Icc_subset_Ici_self.trans hIci_U) hpath hT₀ hgeman hT u
  rw [hvar]
  field_simp [hT.ne']

private lemma tendsto_variance_div_expected_levelSet_aux
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U) (u : ℝ)
    (hdivT : Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] / T)
      atTop (𝓝 (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) +
        2 * ∫ t in Set.Ioi (0 : ℝ), integrandCrossing r u t))) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] /
          ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P)
      atTop (𝓝 (fanoCrossing r u)) := by
  have hq := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  set μ : ℝ := Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))
  have hμ : 0 < μ := by positivity
  have hlim_eq : (μ + 2 * ∫ t in Set.Ioi (0 : ℝ), integrandCrossing r u t) / μ =
      fanoCrossing r u := by
    rw [fanoCrossing_def, add_div, div_self hμ.ne',
      show (2 * ∫ t in Set.Ioi (0 : ℝ), integrandCrossing r u t) / μ =
        (2 / μ) * ∫ t in Set.Ioi (0 : ℝ), integrandCrossing r u t by ring,
      fanoCrossing_ratio_coeff hr_pos hq u]
  refine hlim_eq ▸ (hdivT.div_const μ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [expected_ncard_levelSet_Ioc_eq hX hr_smooth hr_pos hr_lt hU
    (Set.Icc_subset_Ici_self.trans hIci_U) hpath hT.le u, div_div]

/-- **Pure-DCT long-time upcrossing variance rate (`eq:variance_infinite_time_final`)** under
`L¹(0, ∞)` and vanishing-at-infinity assumptions on `r, r', r''`. -/
theorem tendsto_variance_div_T_upcrossing_of_L1 (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) (hdr_tendsto : Tendsto (deriv r) atTop (𝓝 0))
    (hd2r_tendsto : Tendsto (deriv^[2] r) atTop (𝓝 0))
    (hr_L1 : IntegrableOn r (Set.Ioi 0) volume) (hdr_L1 : IntegrableOn (deriv r) (Set.Ioi 0) volume)
    (hd2r_L1 : IntegrableOn (deriv^[2] r) (Set.Ioi 0) volume) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (u : ℝ) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
          T)
      atTop (𝓝 ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) +
        2 * ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t)) :=
  tendsto_variance_div_T_upcrossing_aux hX hr_smooth hr_pos hr_lt hr_tendsto hU hIci_U hpath hT₀
    hgeman u (tendsto_cesaro_integral_of_integrableOn (integrableOn_integrandUpcrossing_of_L1
      hX hr_smooth hr_pos hr_lt hr_tendsto hdr_tendsto hd2r_tendsto hr_L1 hdr_L1 hd2r_L1 hT₀
      hgeman u))

/-- **Pure-DCT upcrossing Fano factor convergence (`eq:fano_factor_final`)** under `L¹(0, ∞)` and
vanishing-at-infinity assumptions on `r, r', r''`. -/
theorem tendsto_variance_div_expected_upcrossing_of_L1
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    (hdr_tendsto : Tendsto (deriv r) atTop (𝓝 0))
    (hd2r_tendsto : Tendsto (deriv^[2] r) atTop (𝓝 0))
    (hr_L1 : IntegrableOn r (Set.Ioi 0) volume) (hdr_L1 : IntegrableOn (deriv r) (Set.Ioi 0) volume)
    (hd2r_L1 : IntegrableOn (deriv^[2] r) (Set.Ioi 0) volume) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (u : ℝ) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
          ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P)
      atTop (𝓝 (fanoUpcrossing r u)) :=
  tendsto_variance_div_expected_upcrossing_aux hX hr_smooth hr_pos hr_lt hU hIci_U hpath u
    (tendsto_variance_div_T_upcrossing_of_L1 hX hr_smooth hr_pos hr_lt hr_tendsto hdr_tendsto
      hd2r_tendsto hr_L1 hdr_L1 hd2r_L1 hU hIci_U hpath hT₀ hgeman u)

/-- **Pure-DCT long-time downcrossing variance rate** under `L¹(0, ∞)` and vanishing assumptions on
`r, r', r''`. -/
theorem tendsto_variance_div_T_downcrossing_of_L1
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    (hdr_tendsto : Tendsto (deriv r) atTop (𝓝 0))
    (hd2r_tendsto : Tendsto (deriv^[2] r) atTop (𝓝 0))
    (hr_L1 : IntegrableOn r (Set.Ioi 0) volume) (hdr_L1 : IntegrableOn (deriv r) (Set.Ioi 0) volume)
    (hd2r_L1 : IntegrableOn (deriv^[2] r) (Set.Ioi 0) volume) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (u : ℝ) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} : ℝ); P] /
          T)
      atTop (𝓝 ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) +
        2 * ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t)) := by
  let Z : ℝ → Ω → ℝ := fun t ω ↦ -X t ω
  have hZ : IsStationaryCenteredGaussianProcess Z P r :=
    isStationaryCenteredGaussianProcess_neg hX
  have hmain := tendsto_variance_div_T_upcrossing_of_L1
    hZ hr_smooth hr_pos hr_lt hr_tendsto hdr_tendsto
    hd2r_tendsto hr_L1 hdr_L1 hd2r_L1 hU hIci_U (fun ω ↦ (hpath ω).neg) hT₀ hgeman (-u)
  simp_rw [show ∀ T ω, {t ∈ Set.Ioc 0 T | Z t ω = -u ∧ 0 < deriv (Z · ω) t} =
      {t ∈ Set.Ioc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} from fun T ω ↦ by
    ext t; simp [Z, deriv.fun_neg]] at hmain
  simpa [neg_sq, integrandUpcrossing_neg_level] using hmain

/-- **Pure-DCT downcrossing Fano factor convergence** under `L¹(0, ∞)` and vanishing assumptions on
`r, r', r''`. -/
theorem tendsto_variance_div_expected_downcrossing_of_L1
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    (hdr_tendsto : Tendsto (deriv r) atTop (𝓝 0))
    (hd2r_tendsto : Tendsto (deriv^[2] r) atTop (𝓝 0))
    (hr_L1 : IntegrableOn r (Set.Ioi 0) volume) (hdr_L1 : IntegrableOn (deriv r) (Set.Ioi 0) volume)
    (hd2r_L1 : IntegrableOn (deriv^[2] r) (Set.Ioi 0) volume) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (u : ℝ) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} : ℝ); P] /
          ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} : ℝ) ∂P)
      atTop (𝓝 (fanoUpcrossing r u)) := by
  let Z : ℝ → Ω → ℝ := fun t ω ↦ -X t ω
  have hZ : IsStationaryCenteredGaussianProcess Z P r :=
    isStationaryCenteredGaussianProcess_neg hX
  have hmain := tendsto_variance_div_expected_upcrossing_of_L1
    hZ hr_smooth hr_pos hr_lt hr_tendsto hdr_tendsto
    hd2r_tendsto hr_L1 hdr_L1 hd2r_L1 hU hIci_U (fun ω ↦ (hpath ω).neg) hT₀ hgeman (-u)
  simp_rw [show ∀ T ω, {t ∈ Set.Ioc 0 T | Z t ω = -u ∧ 0 < deriv (Z · ω) t} =
      {t ∈ Set.Ioc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} from fun T ω ↦ by
    ext t; simp [Z, deriv.fun_neg]] at hmain
  simpa [fanoUpcrossing_neg_level] using hmain

/-- **Pure-DCT long-time total-crossing variance rate (`eq:variance_infinite_time_final_cross`)**
under `L¹(0, ∞)` and vanishing-at-infinity assumptions on `r, r', r''`. -/
theorem tendsto_variance_div_T_levelSet_of_L1 (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) (hdr_tendsto : Tendsto (deriv r) atTop (𝓝 0))
    (hd2r_tendsto : Tendsto (deriv^[2] r) atTop (𝓝 0))
    (hr_L1 : IntegrableOn r (Set.Ioi 0) volume) (hdr_L1 : IntegrableOn (deriv r) (Set.Ioi 0) volume)
    (hd2r_L1 : IntegrableOn (deriv^[2] r) (Set.Ioi 0) volume) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (u : ℝ) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] / T)
      atTop (𝓝 (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) +
        2 * ∫ t in Set.Ioi (0 : ℝ), integrandCrossing r u t)) :=
  tendsto_variance_div_T_levelSet_aux hX hr_smooth hr_pos hr_lt hr_tendsto hU hIci_U hpath hT₀
    hgeman u (tendsto_cesaro_integral_of_integrableOn (integrableOn_integrandCrossing_of_L1 hX
      hr_smooth hr_pos hr_lt hr_tendsto hdr_tendsto hd2r_tendsto hr_L1 hdr_L1 hd2r_L1 hT₀ hgeman
      u))

/-- **Pure-DCT total-crossing Fano factor convergence (`eq:fano_factor_final_cross`)** under
`L¹(0, ∞)` and vanishing-at-infinity assumptions on `r, r', r''`. -/
theorem tendsto_variance_div_expected_levelSet_of_L1
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    (hdr_tendsto : Tendsto (deriv r) atTop (𝓝 0))
    (hd2r_tendsto : Tendsto (deriv^[2] r) atTop (𝓝 0))
    (hr_L1 : IntegrableOn r (Set.Ioi 0) volume) (hdr_L1 : IntegrableOn (deriv r) (Set.Ioi 0) volume)
    (hd2r_L1 : IntegrableOn (deriv^[2] r) (Set.Ioi 0) volume) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (u : ℝ) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] /
          ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P)
      atTop (𝓝 (fanoCrossing r u)) :=
  tendsto_variance_div_expected_levelSet_aux hX hr_smooth hr_pos hr_lt hU hIci_U hpath u
    (tendsto_variance_div_T_levelSet_of_L1 hX hr_smooth hr_pos hr_lt hr_tendsto hdr_tendsto
      hd2r_tendsto hr_L1 hdr_L1 hd2r_L1 hU hIci_U hpath hT₀ hgeman u)

/-- **Piterbarg long-time upcrossing variance rate (`eq:variance_infinite_time_final`)**, via
explicit Cesàro splitting and vanishing first-moment remainder. -/
theorem tendsto_variance_div_T_upcrossing_of_piterbarg
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hpit : IsPiterbargIntegrable r)
    (u : ℝ) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
          T)
      atTop (𝓝 ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) +
        2 * ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t)) := by
  have hint := integrableOn_integrandUpcrossing_of_piterbarg hX hr_smooth hr_pos hr_lt hT₀ hgeman
    hpit u
  have hmul := integrableOn_mul_integrandUpcrossing_of_piterbarg hX hr_smooth hr_pos hr_lt hT₀
    hgeman hpit u
  obtain ⟨hsplit, hrem⟩ := cesaro_integral_split_of_mul_integrableOn hint hmul
  have hcesaro := (tendsto_integral_Ioc_of_integrableOn hint).sub hrem
  rw [sub_zero] at hcesaro
  exact tendsto_variance_div_T_upcrossing_aux hX hr_smooth hr_pos hr_lt
    (tendsto_zero_of_piterbarg hX hr_smooth hpit).1 hU hIci_U hpath hT₀ hgeman u
    (hcesaro.congr fun T ↦ (hsplit T).symm)

/-- **Piterbarg upcrossing Fano factor convergence (`eq:fano_factor_final`)**. -/
theorem tendsto_variance_div_expected_upcrossing_of_piterbarg
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hpit : IsPiterbargIntegrable r)
    (u : ℝ) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
          ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P)
      atTop (𝓝 (fanoUpcrossing r u)) :=
  tendsto_variance_div_expected_upcrossing_aux hX hr_smooth hr_pos hr_lt hU hIci_U hpath u
    (tendsto_variance_div_T_upcrossing_of_piterbarg hX hr_smooth hr_pos hr_lt hU hIci_U hpath hT₀
      hgeman hpit u)

/-- **Piterbarg long-time downcrossing variance rate**. -/
theorem tendsto_variance_div_T_downcrossing_of_piterbarg
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hpit : IsPiterbargIntegrable r)
    (u : ℝ) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} : ℝ); P] /
          T)
      atTop (𝓝 ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) +
        2 * ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t)) := by
  let Z : ℝ → Ω → ℝ := fun t ω ↦ -X t ω
  have hZ : IsStationaryCenteredGaussianProcess Z P r :=
    isStationaryCenteredGaussianProcess_neg hX
  have hmain := tendsto_variance_div_T_upcrossing_of_piterbarg
    hZ hr_smooth hr_pos hr_lt hU hIci_U (fun ω ↦ (hpath ω).neg) hT₀ hgeman hpit (-u)
  simp_rw [show ∀ T ω, {t ∈ Set.Ioc 0 T | Z t ω = -u ∧ 0 < deriv (Z · ω) t} =
      {t ∈ Set.Ioc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} from fun T ω ↦ by
    ext t; simp [Z, deriv.fun_neg]] at hmain
  simpa [neg_sq, integrandUpcrossing_neg_level] using hmain

/-- **Piterbarg downcrossing Fano factor convergence**. -/
theorem tendsto_variance_div_expected_downcrossing_of_piterbarg
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hpit : IsPiterbargIntegrable r)
    (u : ℝ) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} : ℝ); P] /
          ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} : ℝ) ∂P)
      atTop (𝓝 (fanoUpcrossing r u)) := by
  let Z : ℝ → Ω → ℝ := fun t ω ↦ -X t ω
  have hZ : IsStationaryCenteredGaussianProcess Z P r :=
    isStationaryCenteredGaussianProcess_neg hX
  have hmain := tendsto_variance_div_expected_upcrossing_of_piterbarg
    hZ hr_smooth hr_pos hr_lt hU hIci_U (fun ω ↦ (hpath ω).neg) hT₀ hgeman hpit (-u)
  simp_rw [show ∀ T ω, {t ∈ Set.Ioc 0 T | Z t ω = -u ∧ 0 < deriv (Z · ω) t} =
      {t ∈ Set.Ioc 0 T | X t ω = u ∧ deriv (X · ω) t < 0} from fun T ω ↦ by
    ext t; simp [Z, deriv.fun_neg]] at hmain
  simpa [fanoUpcrossing_neg_level] using hmain

/-- **Piterbarg long-time total-crossing variance rate (`eq:variance_infinite_time_final_cross`)**,
via explicit Cesàro splitting and vanishing first-moment remainder. -/
theorem tendsto_variance_div_T_levelSet_of_piterbarg
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hpit : IsPiterbargIntegrable r)
    (u : ℝ) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] / T)
      atTop (𝓝 (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) +
        2 * ∫ t in Set.Ioi (0 : ℝ), integrandCrossing r u t)) := by
  have hint := integrableOn_integrandCrossing_of_piterbarg hX hr_smooth hr_pos hr_lt hT₀ hgeman
    hpit u
  have hmul := integrableOn_mul_integrandCrossing_of_piterbarg hX hr_smooth hr_pos hr_lt hT₀
    hgeman hpit u
  obtain ⟨hsplit, hrem⟩ := cesaro_integral_split_of_mul_integrableOn hint hmul
  have hcesaro := (tendsto_integral_Ioc_of_integrableOn hint).sub hrem
  rw [sub_zero] at hcesaro
  exact tendsto_variance_div_T_levelSet_aux hX hr_smooth hr_pos hr_lt
    (tendsto_zero_of_piterbarg hX hr_smooth hpit).1 hU hIci_U hpath hT₀ hgeman u
    (hcesaro.congr fun T ↦ (hsplit T).symm)

/-- **Piterbarg total-crossing Fano factor convergence (`eq:fano_factor_final_cross`)**. -/
theorem tendsto_variance_div_expected_levelSet_of_piterbarg
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) {U : Set ℝ} (hU : IsOpen U)
    (hIci_U : Set.Ici (0 : ℝ) ⊆ U) (hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) U)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (hpit : IsPiterbargIntegrable r)
    (u : ℝ) :
    Tendsto (fun T : ℝ ↦
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] /
          ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P)
      atTop (𝓝 (fanoCrossing r u)) :=
  tendsto_variance_div_expected_levelSet_aux hX hr_smooth hr_pos hr_lt hU hIci_U hpath u
    (tendsto_variance_div_T_levelSet_of_piterbarg hX hr_smooth hr_pos hr_lt hU hIci_U hpath hT₀
      hgeman hpit u)

end LongTimeAsymptotics

/-! ### 5. Joint-Hypothesis Non-Vacuity Witness (`t ↦ exp (-t^2 / 2)`) -/

section NonVacuity

private lemma integrableOn_Ioi_of_piterbarg_and_cont {g : ℝ → ℝ} (hg : Continuous g)
    (h_tail : IntegrableOn g (Set.Ioi 1) volume) : IntegrableOn g (Set.Ioi 0) volume := by
  rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun ht ↦ (le_or_gt _ 1).imp (⟨ht, ·⟩) id, fun h ↦ h.elim And.left one_pos.trans⟩]
  exact (hg.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).union h_tail

/-- **Joint-hypothesis non-vacuity witness** for `MainTheorem`: constructs a genuine `C¹`-path
stationary centered Gaussian process `(Ω, P, X)` with squared-exponential autocorrelation
`r(t) = exp (-t^2 / 2)` satisfying all hypotheses simultaneously (non-trivial probability space,
stationarity, centered Gaussianity, `C¹` sample paths, `C²` `r`, `0 < r 0`, `|r s| < r 0` for
`s ≠ 0`, `L¹` decay of `r, r', r''`, local Geman integrability, and Piterbarg integrability)
with the finite-time variance and Fano factor convergence conclusions at every level `u`. -/
theorem exists_main_theorem_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ)
      (r : ℝ → ℝ),
      r = (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) ∧
      IsProbabilityMeasure P ∧ IsStationaryCenteredGaussianProcess X P r ∧
      (∀ ω, ContDiff ℝ 1 (X · ω)) ∧ ContDiff ℝ 2 r ∧ 0 < r 0 ∧ (∀ s ≠ 0, |r s| < r 0) ∧
      Tendsto r atTop (𝓝 0) ∧ Tendsto (deriv r) atTop (𝓝 0) ∧
      Tendsto (deriv^[2] r) atTop (𝓝 0) ∧
      IntegrableOn r (Set.Ioi 0) volume ∧ IntegrableOn (deriv r) (Set.Ioi 0) volume ∧
      IntegrableOn (deriv^[2] r) (Set.Ioi 0) volume ∧
      IsGemanIntegrable r 1 ∧ IsPiterbargIntegrable r ∧
      (∀ u : ℝ, ∀ T : ℝ, 0 < T →
        0 < ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] =
          T * ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) +
            2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandUpcrossing r u t ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] =
          T * (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) +
            2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandCrossing r u t) ∧
      (∀ u : ℝ,
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦
                (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P)
          atTop (𝓝 (fanoUpcrossing r u)) ∧
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P)
          atTop (𝓝 (fanoCrossing r u))) := by
  let r : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  have hr_eq : r = fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) := by
    ext t; dsimp [r]; congr 1; ring
  have hr3 : ContDiff ℝ 3 r := ((contDiff_const.mul (contDiff_id.pow 2)).exp)
  have hr2 : ContDiff ℝ 2 r := hr3.of_le (by norm_num)
  have hK : IsCovarianceKernel (jointJetKernel r) :=
    isCovarianceKernel_jointJetKernel_of_sqExp (a := 1 / 2) (by positivity)
  obtain ⟨Ω, _, P, X, hP, hX, hpath_cd⟩ := exists_smooth_stationaryCenteredGaussianProcess
    hK hr2 (localLipschitz_deriv2_of_contDiff_three hr3)
  have hr_pos : 0 < r 0 := by simp [r]
  have hnt : Nontrivial Ω := by
    by_contra hns
    rw [not_nontrivial_iff_subsingleton] at hns
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
    have hconst : ∀ ω, X 0 ω = X 0 ω₀ := fun ω ↦ congrArg (X 0) (Subsingleton.elim ω ω₀)
    have hx0 : X 0 ω₀ = 0 := by
      have hi := hX.integral_eq_zero 0
      simp_rw [hconst] at hi
      simpa using hi
    have hr0 : r 0 = 0 := by
      have hc := hX.cov_sub 0 0; simp only [sub_self] at hc; rw [← hc]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ by
        simp [hconst ω, hx0])
    linarith
  have hr_lt : ∀ s ≠ 0, |r s| < r 0 := fun s hs ↦ by
    have h0 : r 0 = 1 := by simp [r]
    rw [h0, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hs)
  have hdr_eq : ∀ t : ℝ, deriv r t = -t * r t := fun t ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) (-t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ)) using 1; ring
    simpa [r, mul_comm] using hd.exp.deriv
  have hd2r_eq : ∀ t : ℝ, deriv^[2] r t = (t ^ 2 - 1) * r t := fun t ↦ by
    change deriv (deriv r) t = _
    rw [show deriv r = fun x : ℝ ↦ -x * r x from funext hdr_eq]
    have hd1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id t).neg
    have hd2 : HasDerivAt r (-t * r t) t := by
      have h : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) (-t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ)) using 1; ring
      simpa [r, mul_comm] using h.exp
    convert (hd1.mul hd2).deriv using 1; ring
  have hgeman : IsGemanIntegrable r 1 := isGemanIntegrable_of_contDiff_three hr3 one_pos
  have hdr_cont : Continuous (deriv r) := by
    rw [show deriv r = fun x ↦ -x * r x from funext hdr_eq]; fun_prop
  have hd2r_cont : Continuous (deriv^[2] r) := by
    rw [show deriv^[2] r = fun x ↦ (x ^ 2 - 1) * r x from funext hd2r_eq]; fun_prop
  have hpit : IsPiterbargIntegrable r := by
    rw [isPiterbargIntegrable_iff]
    have hcont : Continuous (fun t : ℝ ↦ t * (|r t| + |deriv r t| + |deriv^[2] r t|)) :=
      continuous_id.mul ((hr2.continuous.abs.add hdr_cont.abs).add hd2r_cont.abs)
    have hdom : IntegrableOn (fun t : ℝ ↦ (195 : ℝ) * Real.exp (-(1 / 4 : ℝ) * t ^ 2))
        (Set.Ioi 0) volume :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 195).integrableOn
    refine hdom.mono' hcont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    have ht0 : 0 ≤ t := ht.le
    have hrt_nn : 0 ≤ r t := (Real.exp_pos _).le
    have hdr_bd : |deriv r t| = t * r t := by
      rw [hdr_eq, abs_mul, abs_neg, abs_of_nonneg ht0, abs_of_pos (Real.exp_pos _)]
    have hd2r_bd : |deriv^[2] r t| ≤ (t ^ 2 + 1) * r t := by
      rw [hd2r_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub (t ^ 2) 1).trans (by rw [abs_of_nonneg (sq_nonneg t), abs_one])) hrt_nn
    have hpoly : t * (2 + t + t ^ 2) ≤ 3 * (1 + t ^ 4) := by
      nlinarith [sq_nonneg (t - 1), sq_nonneg (t * (t - 1)), sq_nonneg (t ^ 2 - 1)]
    have hexp_t4 : t ^ 4 ≤ 64 * Real.exp ((1 / 4 : ℝ) * t ^ 2) := by
      have h1 : (1 / 8 : ℝ) * t ^ 2 ≤ Real.exp ((1 / 8 : ℝ) * t ^ 2) := by
        linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * t ^ 2)]
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rw [← Real.exp_nat_mul, show (2 : ℕ) * ((1 / 8 : ℝ) * t ^ 2) = (1 / 4 : ℝ) * t ^ 2 by
        push_cast; ring] at hsq
      linarith
    have h1_le : 1 ≤ Real.exp ((1 / 4 : ℝ) * t ^ 2) := Real.one_le_exp (by positivity)
    rw [Real.norm_of_nonneg (mul_nonneg ht0 (by positivity)), abs_of_pos (Real.exp_pos _)]
    calc t * (r t + |deriv r t| + |deriv^[2] r t|)
        ≤ t * (r t + t * r t + (t ^ 2 + 1) * r t) := by
          gcongr; rw [hdr_bd]
      _ = t * (2 + t + t ^ 2) * r t := by ring
      _ ≤ 3 * (1 + t ^ 4) * r t := mul_le_mul_of_nonneg_right hpoly hrt_nn
      _ ≤ 3 * (Real.exp ((1 / 4 : ℝ) * t ^ 2) + 64 * Real.exp ((1 / 4 : ℝ) * t ^ 2)) *
            Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by gcongr
      _ = 195 * (Real.exp ((1 / 4 : ℝ) * t ^ 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by ring
      _ = 195 * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  obtain ⟨hr_lim, hdr_lim, hd2r_lim⟩ := tendsto_zero_of_piterbarg hX hr2 hpit
  obtain ⟨hr_tail, hdr_tail, hd2r_tail⟩ := integrableOn_components_of_piterbarg hr2 hpit one_pos
  have hr_L1 : IntegrableOn r (Set.Ioi 0) volume :=
    integrableOn_Ioi_of_piterbarg_and_cont hr2.continuous hr_tail
  have hdr_L1 : IntegrableOn (deriv r) (Set.Ioi 0) volume :=
    integrableOn_Ioi_of_piterbarg_and_cont hdr_cont hdr_tail
  have hd2r_L1 : IntegrableOn (deriv^[2] r) (Set.Ioi 0) volume :=
    integrableOn_Ioi_of_piterbarg_and_cont hd2r_cont hd2r_tail
  have hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) Set.univ := fun ω ↦ (hpath_cd ω).contDiffOn
  have hq_pos : 0 < -deriv^[2] r 0 := neg_deriv2_r_zero_pos hX hr2 hr_pos hr_lt
  refine ⟨Ω, inferInstance, hnt, P, X, r, hr_eq, hP, hX, hpath_cd, hr2, hr_pos, hr_lt, hr_lim,
    hdr_lim, hd2r_lim, hr_L1, hdr_L1, hd2r_L1, hgeman, hpit, fun u T hT ↦ ?_, fun u ↦ ?_⟩
  · refine ⟨?_,
      variance_ncard_upcrossing_Ioc_eq_exact hX hr2 hr_pos hr_lt hr_lim isOpen_univ
        (Set.subset_univ _) hpath one_pos hgeman hT u,
      variance_ncard_levelSet_Ioc_eq_exact hX hr2 hr_pos hr_lt hr_lim isOpen_univ
        (Set.subset_univ _) hpath one_pos hgeman hT u⟩
    rw [expected_ncard_upcrossing_Ioc_eq hX hr2 hr_pos hr_lt isOpen_univ (Set.subset_univ _)
      hpath hT.le u]
    positivity
  · exact ⟨tendsto_variance_div_expected_upcrossing_of_piterbarg hX hr2 hr_pos hr_lt isOpen_univ
      (Set.subset_univ _) hpath one_pos hgeman hpit u,
      tendsto_variance_div_expected_levelSet_of_piterbarg hX hr2 hr_pos hr_lt isOpen_univ
        (Set.subset_univ _) hpath one_pos hgeman hpit u⟩

end NonVacuity

end Papers.arxiv_2605_25278

end
