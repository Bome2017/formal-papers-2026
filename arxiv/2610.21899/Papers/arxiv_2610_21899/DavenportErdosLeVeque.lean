module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralf Stephan, "Isaac's Condition (TU) is
   false", arXiv:2610.21899 (v1), https://arxiv.org/abs/2610.21899v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_21899/README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Basic
public import PaperLib.NumberTheory.NormalNumber.Basic
public import Papers.arxiv_2610_21899.Defs
public import Papers.arxiv_2610_21899.Setting
import PaperLib.NumberTheory.Equidistribution.FourierDecayNormality
import PaperLib.NumberTheory.Equidistribution.MetricSpectrum
import PaperLib.NumberTheory.Equidistribution.WeylCriterion

/-!
# Davenport–Erdős–LeVeque Criterion and Normality from Power Fourier Decay

This module recalls the Davenport–Erdős–LeVeque $L^2$ Weyl equidistribution theorem for finite
Borel measures and its consequence that polynomial Fourier decay of a Borel probability measure on
$\mathbb{R}$ implies almost-everywhere equidistribution of $2^n z \bmod 1$, base-$2$ normality,
and simple normality to base $2$, for Ralf Stephan, *"Isaac's Condition (TU) is false"*
(`arXiv:2610.21899v1`), under standard Lean axioms, via `PaperLib`'s
`MetricSpectrum` and `FourierDecayNormality` modules.

## Main declarations

* `Papers.arxiv_2610_21899.ae_tendsto_weylAvg_zero_of_summable_div`: general
  Davenport–Erdős–LeVeque $L^2$ Weyl criterion for any finite measure under
  $\sum_{N \ge 1} N^{-1} I(N) < \infty$.
* `Papers.arxiv_2610_21899.ae_isEquidistributedModOne_of_summable_div`: almost-everywhere
  equidistribution modulo $1$ under the Davenport–Erdős–LeVeque $L^2$ summability condition for
  every positive integer frequency.
* `Papers.arxiv_2610_21899.ae_tendsto_weylAvg_zero_of_l2_bound`: $O(1 / N)$ mean-square
  specialization of the Davenport–Erdős–LeVeque criterion.
* `Papers.arxiv_2610_21899.integral_norm_sq_dyadic_weylAvg_le`: $O(1 / N)$ mean-square bound for
  dyadic Weyl sums under power Fourier decay.
* `Papers.arxiv_2610_21899.ae_isEquidistributedModOne_two_pow_of_fourierDecay`: almost-everywhere
  equidistribution modulo $1$ of $n \mapsto 2^n z$ under power Fourier decay.
* `Papers.arxiv_2610_21899.tendsto_freq_of_isEquidistributedModOne_two_pow`: equidistribution of
  $n \mapsto 2^n z$ modulo $1$ implies `freq z N → 1 / 2`.
* `Papers.arxiv_2610_21899.ae_tendsto_freq_of_fourierDecay`,
  `Papers.arxiv_2610_21899.ae_simplyNormal_of_fourierDecay`,
  `Papers.arxiv_2610_21899.ae_isNormalInBase_two_of_fourierDecay`: almost-everywhere simple
  normality and full normality to base $2$ under power Fourier decay.

## Source correspondence

* `paper-Isaac-TU.tex`:
  * Remark following `\label{thm:del}` — `ae_tendsto_weylAvg_zero_of_summable_div`,
    `ae_isEquidistributedModOne_of_summable_div`, `ae_tendsto_weylAvg_zero_of_l2_bound`,
    `integral_norm_sq_dyadic_weylAvg_le`, `ae_isEquidistributedModOne_two_pow_of_fourierDecay`,
    `ae_isNormalInBase_two_of_fourierDecay`.
  * `\label{thm:del}` — `ae_tendsto_freq_of_fourierDecay`, `ae_simplyNormal_of_fourierDecay`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21899

open Filter Finset MeasureTheory
open scoped ENNReal Topology

/-! ### General Davenport–Erdős–LeVeque $L^2$ Weyl criterion -/

/-- General Davenport–Erdős–LeVeque $L^2$ Weyl criterion for any finite measure: if the weighted
mean-square series `∑ N, (N + 1)⁻¹ * ∫ ‖W_{N + 1}(x)‖² dμ(x)` converges, then the Weyl averages
`W_N(x) = N⁻¹ ∑_{1 ≤ n ≤ N} e(s_n(x))` converge to `0` for `μ`-almost every `x`. -/
theorem ae_tendsto_weylAvg_zero_of_summable_div {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {s : ℕ → α → ℝ} (hs : ∀ n, Measurable (s n))
    (hsum : Summable fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹ *
        ∫ x, ‖((N + 1 : ℕ) : ℂ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 (N + 1), CircleMethod.stdExp (s n x)‖ ^ 2 ∂μ)) :
    ∀ᵐ x ∂μ, Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (s n x))
      Filter.atTop (nhds 0) := by
  refine Real.tendsto_stdExp_avg_zero_ae_of_summable μ hs ?_
  rw [← summable_nat_add_iff 1]
  simpa using hsum

/-- General Davenport–Erdős–LeVeque equidistribution theorem for any finite measure: if for every
integer frequency `h ≥ 1`, the weighted mean-square Weyl series converges, then `n ↦ s n x` is
equidistributed modulo `1` for `μ`-almost every `x`. -/
theorem ae_isEquidistributedModOne_of_summable_div {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {s : ℕ → α → ℝ} (hs : ∀ n, Measurable (s n))
    (hsum : ∀ h : ℕ, 1 ≤ h → Summable fun N : ℕ ↦
      ((N + 1 : ℝ)⁻¹ *
        ∫ x, ‖((N + 1 : ℕ) : ℂ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 (N + 1),
            CircleMethod.stdExp ((h : ℝ) * s n x)‖ ^ 2 ∂μ)) :
    ∀ᵐ x ∂μ, Real.IsEquidistributedModOne (fun n ↦ s n x) := by
  refine Real.isEquidistributedModOne_ae_of_summable μ (fun n ↦ hs n) fun h hh ↦ ?_
  rw [← summable_nat_add_iff 1]
  simpa using hsum h hh

/-- $O(1 / N)$ mean-square specialization of the Davenport–Erdős–LeVeque Weyl criterion for any
finite measure. -/
theorem ae_tendsto_weylAvg_zero_of_l2_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {s : ℕ → α → ℝ} (hs : ∀ n, Measurable (s n))
    {C : ℝ}
    (hbound : ∀ N : ℕ, 1 ≤ N →
      ∫ x, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (s n x)‖ ^ 2 ∂μ ≤
        C / (N : ℝ)) :
    ∀ᵐ x ∂μ, Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (s n x))
      Filter.atTop (nhds 0) :=
  Real.ae_tendsto_weylAvg_zero_of_l2_bound hs hbound

/-! ### Mean-square Weyl bound, equidistribution, and normality from power Fourier decay -/

/-- Under polynomial Fourier decay `‖fourierStieltjes μ u‖ ≤ C * |u| ^ (-σ)` (`σ > 0`), the
mean-square dyadic Weyl averages at every positive integer frequency `h ≥ 1` decay as `O(1 / N)`. -/
theorem integral_norm_sq_dyadic_weylAvg_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {σ C : ℝ} (hσ : 0 < σ)
    (hdecay : ∀ u : ℝ, 1 ≤ |u| → ‖fourierStieltjes μ u‖ ≤ C * |u| ^ (-σ))
    {h : ℕ} (hh : 1 ≤ h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      ∫ x, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        CircleMethod.stdExp ((h : ℝ) * ((2 : ℝ) ^ n * x))‖ ^ 2 ∂μ ≤ K / (N : ℝ) := by
  simpa using Real.integral_norm_sq_geom_weylAvg_le hσ hdecay (r := 2) (by omega)
    (by exact_mod_cast hh : (1 : ℝ) ≤ (h : ℝ))

/-- Under polynomial Fourier decay of a Borel probability measure `μ` on `ℝ`, the dyadic orbit
`n ↦ 2 ^ n * z` is equidistributed modulo `1` for `μ`-almost every `z`. -/
theorem ae_isEquidistributedModOne_two_pow_of_fourierDecay {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {σ C : ℝ} (hσ : 0 < σ)
    (hdecay : ∀ u : ℝ, 1 ≤ |u| → ‖fourierStieltjes μ u‖ ≤ C * |u| ^ (-σ)) :
    ∀ᵐ z ∂μ, Real.IsEquidistributedModOne (fun n ↦ (2 : ℝ) ^ n * z) := by
  simpa using Real.ae_isEquidistributedModOne_pow_of_fourierDecay hσ hdecay (r := 2) (by omega)

/-- If the dyadic orbit `n ↦ 2 ^ n * z` is equidistributed modulo `1`, then the relative frequency
`freq z N` of `1`s in the dyadic expansion of `z` converges to `1 / 2`. -/
theorem tendsto_freq_of_isEquidistributedModOne_two_pow {z : ℝ}
    (hz : Real.IsEquidistributedModOne (fun n ↦ (2 : ℝ) ^ n * z)) :
    Filter.Tendsto (freq z) Filter.atTop (nhds (1 / 2)) := by
  have hshift : Real.IsEquidistributedModOne (fun k ↦ (2 : ℝ) ^ (k - 1) * z) := by
    rw [← Real.isEquidistributedModOne_shift_iff 1]
    simpa using hz
  have hlim := (Real.isEquidistributedModOne_iff _).mp hshift (1 / 2) 1
    (by norm_num) (by norm_num) le_rfl
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [freq_def, cnt_eq_card_fract_Icc, Int.cast_natCast]

/-- Under polynomial Fourier decay of a Borel probability measure `μ` on `ℝ`, the dyadic relative
frequency `freq z N` converges to `1 / 2` for `μ`-almost every `z`. -/
theorem ae_tendsto_freq_of_fourierDecay {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {σ C : ℝ} (hσ : 0 < σ)
    (hdecay : ∀ u : ℝ, 1 ≤ |u| → ‖fourierStieltjes μ u‖ ≤ C * |u| ^ (-σ)) :
    ∀ᵐ z ∂μ, Filter.Tendsto (freq z) Filter.atTop (nhds (1 / 2)) := by
  filter_upwards [ae_isEquidistributedModOne_two_pow_of_fourierDecay hσ hdecay] with z hz
  exact tendsto_freq_of_isEquidistributedModOne_two_pow hz

/-- Under polynomial Fourier decay of a Borel probability measure `μ` on `ℝ`, `μ`-almost every real
number `z` is simply normal in base `2`. -/
theorem ae_simplyNormal_of_fourierDecay {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {σ C : ℝ} (hσ : 0 < σ)
    (hdecay : ∀ u : ℝ, 1 ≤ |u| → ‖fourierStieltjes μ u‖ ≤ C * |u| ^ (-σ)) :
    ∀ᵐ z ∂μ, Real.IsSimplyNormal 2 z :=
  Real.ae_isSimplyNormal_of_fourierDecay hσ hdecay (r := 2) (by omega)

/-- Under polynomial Fourier decay of a Borel probability measure `μ` on `ℝ`, `μ`-almost every real
number `z` is normal in base `2`. -/
theorem ae_isNormalInBase_two_of_fourierDecay {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {σ C : ℝ} (hσ : 0 < σ)
    (hdecay : ∀ u : ℝ, 1 ≤ |u| → ‖fourierStieltjes μ u‖ ≤ C * |u| ^ (-σ)) :
    ∀ᵐ z ∂μ, Real.IsNormalInBase 2 z :=
  Real.ae_isNormalInBase_of_fourierDecay hσ hdecay (r := 2) (by omega)

end Papers.arxiv_2610_21899
