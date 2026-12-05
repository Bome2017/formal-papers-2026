module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Ntontin, Symeon Chatzinotas,
   "A Tight Channel-Capacity Lower Bound for the Simultaneous Wireless Information and Power
   Transfer Integrated Receiver", arXiv:2604.18986 (v1), https://arxiv.org/abs/2604.18986v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.NoncentralLimit
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Asymptotic Normality and Skewness Decay of Noncentral Chi-Squared Laws (arXiv:2604.18986v1)

This module formalizes Section III, **Lemma 1** and its specializations in
*A Tight Channel-Capacity Lower Bound for the Simultaneous Wireless Information and Power Transfer
Integrated Receiver* (`arXiv:2604.18986v1`, Ntontin & Chatzinotas, 2026), under standard Lean
axioms from `PaperLib.Probability.Distributions.NoncentralLimit`,
`PaperLib.Statistics.Nonparametric.EmpiricalCdf`, and
`TauCeti.Probability.Distributions.NoncentralChiSquared.Moments`.

## Main declarations

* `Papers.arxiv_2604_18986.lemmaOne_mean`, `Papers.arxiv_2604_18986.lemmaOne_variance`,
  `Papers.arxiv_2604_18986.lemmaOne_thirdCentralMoment`
* `Papers.arxiv_2604_18986.lemmaOne_skewness`,
  `Papers.arxiv_2604_18986.lemmaOne_skewness_tendsto_zero`
* `Papers.arxiv_2604_18986.lemmaOne_weak_convergence`,
  `Papers.arxiv_2604_18986.lemmaOne_hasLaw_tendstoInDistribution`,
  `Papers.arxiv_2604_18986.lemmaOne_kolmogorovSmirnov_tendsto_zero`,
  `Papers.arxiv_2604_18986.lemmaOne_cdf_tendsto_zero`
* `Papers.arxiv_2604_18986.lemmaOne_cdf_abs_sub_le_std_ks`,
  `Papers.arxiv_2604_18986.lemmaOne_kolmogorovSmirnov_eq_std`,
  `Papers.arxiv_2604_18986.lemmaOne_cdf_two_abs_sub_le`,
  `Papers.arxiv_2604_18986.lemmaOne_sq_cdf_two_sub_tendsto_zero`,
  `Papers.arxiv_2604_18986.lemmaOne_mean_two`,
  `Papers.arxiv_2604_18986.lemmaOne_variance_two`,
  `Papers.arxiv_2604_18986.lemmaOne_mean_one`,
  `Papers.arxiv_2604_18986.lemmaOne_variance_one`,
  `Papers.arxiv_2604_18986.lemmaOne_sharpness_two_zero`

## Source correspondence

* Compiled source `WPTCE_2026_Submission_without_ACK.tex`
  (`arXiv:2604.18986v1`), Section III, Lemma 1 (lines 382–387), Fig. 5 (lines 388–396), and
  Proposition 1 stages $k = 2$ and $k = 1$ (lines 397–416 and Appendix lines 498–517).

## Formalization Notes

* None in Lemma 1 itself (line 386 has the minor TeX brace typo `2^(\frac{3}{2})` for $2^{3/2}$,
  and asymptotic normality is proved rigorously via standardized MGF convergence rather than
  skewness decay alone).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real TauCeti.Probability Topology
open scoped NNReal

namespace Papers.arxiv_2604_18986

/-! ### 1. Mean, variance, third central moment, and skewness -/

/-- Mean of a noncentral chi-squared law with degree `k ≥ 0` and noncentrality `s ≥ 0`. -/
theorem lemmaOne_mean {k : ℝ} (hk : 0 ≤ k) (s : ℝ≥0) :
    ∫ x : ℝ, x ∂noncentralChiSquaredMeasure k s = k + s :=
  integral_id_noncentralChiSquaredMeasure hk s

/-- Mean of a random variable distributed as `noncentralChiSquaredMeasure k s`. -/
theorem lemmaOne_mean_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {k : ℝ} (hk : 0 ≤ k) {s : ℝ≥0} (hX : HasLaw X (noncentralChiSquaredMeasure k s) P) :
    ∫ ω, X ω ∂P = k + s :=
  integral_of_hasLaw_noncentralChiSquaredMeasure hk hX

/-- Variance of a noncentral chi-squared law with degree `k ≥ 0` and noncentrality `s ≥ 0`. -/
theorem lemmaOne_variance {k : ℝ} (hk : 0 ≤ k) (s : ℝ≥0) :
    variance id (noncentralChiSquaredMeasure k s) = 2 * (k + 2 * s) :=
  variance_id_noncentralChiSquaredMeasure hk s

/-- Variance of a random variable distributed as `noncentralChiSquaredMeasure k s`. -/
theorem lemmaOne_variance_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {k : ℝ} (hk : 0 ≤ k) {s : ℝ≥0} (hX : HasLaw X (noncentralChiSquaredMeasure k s) P) :
    variance X P = 2 * (k + 2 * s) :=
  variance_of_hasLaw_noncentralChiSquaredMeasure hk hX

/-- Third central moment of a noncentral chi-squared law with `k ≥ 0` and `s ≥ 0`. -/
theorem lemmaOne_thirdCentralMoment {k : ℝ} (hk : 0 ≤ k) (s : ℝ≥0) :
    centralMoment id 3 (noncentralChiSquaredMeasure k s) = 8 * (k + 3 * s) :=
  centralMoment_three_noncentralChiSquaredMeasure hk s

/-- Exact skewness of a noncentral chi-squared law with `k ≥ 0` and `s ≥ 0`. -/
theorem lemmaOne_skewness {k : ℝ} (hk : 0 ≤ k) (s : ℝ≥0) :
    skewness id (noncentralChiSquaredMeasure k s) =
      2 ^ (3 / 2 : ℝ) * (k + 3 * s) / (k + 2 * s) ^ (3 / 2 : ℝ) :=
  skewness_noncentralChiSquaredMeasure hk s

/-- Explicit $O(s^{-1/2})$ upper bound on the skewness of `noncentralChiSquaredMeasure k s`
for `k ≥ 0` and positive noncentrality `s > 0`. -/
theorem lemmaOne_skewness_le_of_pos {k : ℝ} (hk : 0 ≤ k) {s : ℝ≥0} (hs : 0 < s) :
    skewness id (noncentralChiSquaredMeasure k s) ≤
      (k + 3 * (s : ℝ)) / (s : ℝ) ^ (3 / 2 : ℝ) := by
  rw [lemmaOne_skewness hk s]
  have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  have hden_ge : (2 * (s : ℝ)) ^ (3 / 2 : ℝ) ≤ (k + 2 * (s : ℝ)) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hpow : (2 * (s : ℝ)) ^ (3 / 2 : ℝ) = 2 ^ (3 / 2 : ℝ) * (s : ℝ) ^ (3 / 2 : ℝ) :=
    Real.mul_rpow zero_le_two hs_pos.le
  have h2ne : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hsne : (s : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
  calc 2 ^ (3 / 2 : ℝ) * (k + 3 * (s : ℝ)) / (k + 2 * (s : ℝ)) ^ (3 / 2 : ℝ)
      ≤ 2 ^ (3 / 2 : ℝ) * (k + 3 * (s : ℝ)) / (2 * (s : ℝ)) ^ (3 / 2 : ℝ) := by gcongr
    _ = (k + 3 * (s : ℝ)) / (s : ℝ) ^ (3 / 2 : ℝ) := by rw [hpow]; field_simp [h2ne, hsne]

/-- Skewness of `noncentralChiSquaredMeasure k s` tends to `0` as `s → ∞` for fixed `k ≥ 0`. -/
theorem lemmaOne_skewness_tendsto_zero {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (fun s : ℝ≥0 ↦ skewness id (noncentralChiSquaredMeasure k s)) atTop (𝓝 0) :=
  tendsto_skewness_noncentralChiSquaredMeasure hk

/-! ### 2. Asymptotic normality of noncentral chi-squared laws -/

/-- Standardized noncentral chi-squared probability measures converge weakly in
`ProbabilityMeasure ℝ` to `gaussianReal 0 1` as `s : ℝ≥0 → ∞`. -/
theorem lemmaOne_weak_convergence {k : ℝ} (hk : 0 ≤ k) :
    Tendsto
      (fun s : ℝ≥0 ↦ @Measure.toProbabilityMeasure ℝ _
        ((noncentralChiSquaredMeasure k s).map (noncentralChiSquaredStd k s))
        (isProbabilityMeasure_map_noncentralChiSquaredStd hk s))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) :=
  tendsto_probabilityMeasure_noncentralChiSquaredStd hk

/-- Sequential `HasLaw` / `TendstoInDistribution` central limit theorem whenever `k n ≥ 0` and
`k n + 2 * s n → ∞`. -/
theorem lemmaOne_hasLaw_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ} {k : ℕ → ℝ} {s : ℕ → ℝ≥0}
    (hk : ∀ n, 0 ≤ k n)
    (hX : ∀ n, HasLaw (X n) (noncentralChiSquaredMeasure (k n) (s n)) (P n))
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hlim : Tendsto (fun n ↦ k n + 2 * (s n : ℝ)) atTop atTop) :
    TendstoInDistribution (fun n ω ↦ noncentralChiSquaredStd (k n) (s n) (X n ω))
      atTop Z P P' :=
  tendstoInDistribution_hasLaw_noncentralChiSquaredStd hk hX hZ hlim

/-- Uniform Kolmogorov–Smirnov convergence of `noncentralChiSquaredMeasure k s` to
`gaussianReal (k + s) (2 * (k + 2 * s)).toNNReal` as `s → ∞`. -/
theorem lemmaOne_kolmogorovSmirnov_tendsto_zero {k : ℝ} (hk : 0 ≤ k) :
    Tendsto
      (fun s : ℝ≥0 ↦ kolmogorovSmirnovDist (noncentralChiSquaredMeasure k s)
        (gaussianReal (k + s) (2 * (k + 2 * s)).toNNReal))
      atTop (𝓝 0) :=
  tendsto_kolmogorovSmirnovDist_noncentralChiSquared_gaussianReal hk

/-- Pointwise CDF approximation error `|F_{nccs}(x) - F_{normal}(x)|` converges to `0` as
`s → ∞` for any `k ≥ 0` and `x : ℝ`. -/
theorem lemmaOne_cdf_tendsto_zero {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    Tendsto
      (fun s : ℝ≥0 ↦ |cdf (noncentralChiSquaredMeasure k s) x -
        cdf (gaussianReal (k + s) (2 * (k + 2 * s)).toNNReal) x|)
      atTop (𝓝 0) :=
  tendsto_cdf_noncentralChiSquared_sub_gaussianReal hk x

/-! ### 3. Standardization identities and uniform CDF bounds -/

/-- Exact equality between the unstandardized CDF difference at `x` and the standardized CDF
difference at `noncentralChiSquaredStd k s x` whenever `0 ≤ k` and `0 < k + 2 * s`. -/
theorem lemmaOne_cdf_sub_gaussianReal_eq_std {k : ℝ} (hk : 0 ≤ k) {s : ℝ≥0}
    (hpos : 0 < k + 2 * (s : ℝ)) (x : ℝ) :
    cdf (noncentralChiSquaredMeasure k s) x -
        cdf (gaussianReal (k + s) (2 * (k + 2 * s)).toNNReal) x =
      cdf ((noncentralChiSquaredMeasure k s).map (noncentralChiSquaredStd k s))
          (noncentralChiSquaredStd k s x) -
        cdf (gaussianReal 0 1) (noncentralChiSquaredStd k s x) := by
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hk s
  let _ := isProbabilityMeasure_map_noncentralChiSquaredStd hk s
  have hσ_pos : 0 < √(2 * (k + 2 * (s : ℝ))) := Real.sqrt_pos.mpr (by positivity)
  have h1 :
      cdf ((noncentralChiSquaredMeasure k s).map (noncentralChiSquaredStd k s))
          (noncentralChiSquaredStd k s x) =
        cdf (noncentralChiSquaredMeasure k s) x := by
    rw [Measure.cdf_map _ _ (measurable_noncentralChiSquaredStd k s).aemeasurable, cdf_eq_real]
    congr 1; ext z; simp only [Set.mem_preimage, Set.mem_Iic, noncentralChiSquaredStd_def]
    exact (div_le_div_iff_of_pos_right hσ_pos).trans (sub_le_sub_iff_right _)
  have hv_pos : 0 < 2 * (k + 2 * (s : ℝ)) := by positivity
  have hv_ne : (2 * (k + 2 * (s : ℝ))).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  have h2 :
      cdf (gaussianReal (k + s) (2 * (k + 2 * s)).toNNReal) x =
        cdf (gaussianReal 0 1) (noncentralChiSquaredStd k s x) := by
    rw [cdf_gaussianReal_eq_cdf_zero_one (k + s) hv_ne x,
      Real.coe_toNNReal _ hv_pos.le, ← noncentralChiSquaredStd_def]
  rw [h1, h2]

/-- Exact invariance of the Kolmogorov–Smirnov distance under affine standardization whenever
`0 ≤ k` and `0 < k + 2 * s`. -/
theorem lemmaOne_kolmogorovSmirnov_eq_std {k : ℝ} (hk : 0 ≤ k) {s : ℝ≥0}
    (hpos : 0 < k + 2 * (s : ℝ)) :
    kolmogorovSmirnovDist (noncentralChiSquaredMeasure k s)
        (gaussianReal (k + s) (2 * (k + 2 * s)).toNNReal) =
      kolmogorovSmirnovDist
        ((noncentralChiSquaredMeasure k s).map (noncentralChiSquaredStd k s))
        (gaussianReal 0 1) := by
  let σ : ℝ := √(2 * (k + 2 * (s : ℝ)))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  rw [kolmogorovSmirnovDist_def, kolmogorovSmirnovDist_def]
  congr 1; ext r; simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨noncentralChiSquaredStd k s x, by rw [lemmaOne_cdf_sub_gaussianReal_eq_std hk hpos x]⟩
  · rintro ⟨y, rfl⟩
    refine ⟨k + s + σ * y, ?_⟩
    have hy : noncentralChiSquaredStd k s (k + s + σ * y) = y := by
      simp only [noncentralChiSquaredStd_def]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hσ_pos.ne']
    conv_rhs => rw [← hy, ← lemmaOne_cdf_sub_gaussianReal_eq_std hk hpos (k + s + σ * y)]

/-- Pointwise CDF approximation error is uniformly bounded by the standardized
Kolmogorov–Smirnov distance whenever `0 ≤ k` and `0 < k + 2 * s`. -/
theorem lemmaOne_cdf_abs_sub_le_std_ks {k : ℝ} (hk : 0 ≤ k) {s : ℝ≥0}
    (hpos : 0 < k + 2 * (s : ℝ)) (x : ℝ) :
    |cdf (noncentralChiSquaredMeasure k s) x -
        cdf (gaussianReal (k + s) (2 * (k + 2 * s)).toNNReal) x| ≤
      kolmogorovSmirnovDist
        ((noncentralChiSquaredMeasure k s).map (noncentralChiSquaredStd k s))
        (gaussianReal 0 1) := by
  rw [lemmaOne_cdf_sub_gaussianReal_eq_std hk hpos x]
  exact abs_cdf_sub_le_kolmogorovSmirnovDist _ _ _

/-! ### 4. Degrees-of-freedom specializations (`k = 2`, `k = 1`) and sharpness -/

private lemma toNNReal_two_mul_two (s : ℝ≥0) :
    (2 * ((2 : ℝ) + 2 * (s : ℝ))).toNNReal = 2 * (2 + 2 * s) := by
  ext; simp [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * ((2 : ℝ) + 2 * (s : ℝ)))]

private lemma toNNReal_two_mul_one (s : ℝ≥0) :
    (2 * ((1 : ℝ) + 2 * (s : ℝ))).toNNReal = 2 * (1 + 2 * s) := by
  ext; simp [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * ((1 : ℝ) + 2 * (s : ℝ)))]

/-- Mean of $\chi'^2_2(s)$ equals `2 + s`. -/
theorem lemmaOne_mean_two (s : ℝ≥0) :
    ∫ x : ℝ, x ∂noncentralChiSquaredMeasure 2 s = 2 + s :=
  lemmaOne_mean zero_le_two s

/-- Variance of $\chi'^2_2(s)$ equals `2 * (2 + 2 * s)`. -/
theorem lemmaOne_variance_two (s : ℝ≥0) :
    variance id (noncentralChiSquaredMeasure 2 s) = 2 * (2 + 2 * s) :=
  lemmaOne_variance zero_le_two s

/-- Exact skewness of $\chi'^2_2(s)$. -/
theorem lemmaOne_skewness_two (s : ℝ≥0) :
    skewness id (noncentralChiSquaredMeasure 2 s) =
      2 ^ (3 / 2 : ℝ) * (2 + 3 * s) / (2 + 2 * s) ^ (3 / 2 : ℝ) :=
  lemmaOne_skewness zero_le_two s

/-- Skewness of $\chi'^2_2(s)$ converges to `0` as `s → ∞`. -/
theorem lemmaOne_skewness_two_tendsto_zero :
    Tendsto (fun s : ℝ≥0 ↦ skewness id (noncentralChiSquaredMeasure 2 s)) atTop (𝓝 0) :=
  lemmaOne_skewness_tendsto_zero zero_le_two

/-- Weak convergence of standardized $\chi'^2_2(s)$ to `gaussianReal 0 1` as `s → ∞`. -/
theorem lemmaOne_weak_convergence_two :
    Tendsto
      (fun s : ℝ≥0 ↦ @Measure.toProbabilityMeasure ℝ _
        ((noncentralChiSquaredMeasure 2 s).map (noncentralChiSquaredStd 2 s))
        (isProbabilityMeasure_map_noncentralChiSquaredStd zero_le_two s))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) :=
  lemmaOne_weak_convergence zero_le_two

/-- Standardized CDF difference bound at `k = 2`. -/
theorem lemmaOne_cdf_two_abs_sub_le (s : ℝ≥0) (x : ℝ) :
    |cdf (noncentralChiSquaredMeasure 2 s) x -
        cdf (gaussianReal (2 + s) (2 * (2 + 2 * s))) x| ≤
      kolmogorovSmirnovDist
        ((noncentralChiSquaredMeasure 2 s).map (noncentralChiSquaredStd 2 s))
        (gaussianReal 0 1) := by
  rw [← toNNReal_two_mul_two s]
  exact lemmaOne_cdf_abs_sub_le_std_ks zero_le_two (by positivity) x

/-- Uniform Kolmogorov–Smirnov convergence of $\chi'^2_2(s)$ to
`gaussianReal (2 + s) (2 * (2 + 2 * s))` as `s → ∞`. -/
theorem lemmaOne_kolmogorovSmirnov_two_tendsto_zero :
    Tendsto
      (fun s : ℝ≥0 ↦ kolmogorovSmirnovDist (noncentralChiSquaredMeasure 2 s)
        (gaussianReal (2 + s) (2 * (2 + 2 * s))))
      atTop (𝓝 0) := by
  simp_rw [← toNNReal_two_mul_two]
  exact lemmaOne_kolmogorovSmirnov_tendsto_zero zero_le_two

/-- Pointwise CDF convergence of $\chi'^2_2(s)$ to `gaussianReal (2 + s) (2 * (2 + 2 * s))` as
`s → ∞`. -/
theorem lemmaOne_cdf_two_tendsto_zero (x : ℝ) :
    Tendsto
      (fun s : ℝ≥0 ↦ |cdf (noncentralChiSquaredMeasure 2 s) x -
        cdf (gaussianReal (2 + s) (2 * (2 + 2 * s))) x|)
      atTop (𝓝 0) := by
  simp_rw [← toNNReal_two_mul_two]
  exact lemmaOne_cdf_tendsto_zero zero_le_two x

/-- Pointwise convergence to `0` of the squared CDF discrepancy at `k = 2`. -/
theorem lemmaOne_sq_cdf_two_sub_tendsto_zero (x : ℝ) :
    Tendsto
      (fun s : ℝ≥0 ↦ |cdf (noncentralChiSquaredMeasure 2 s) x -
        cdf (gaussianReal (2 + s) (2 * (2 + 2 * s))) x| ^ 2)
      atTop (𝓝 0) := by
  simpa using (lemmaOne_cdf_two_tendsto_zero x).pow 2

/-- Mean of $\chi'^2_1(s)$ equals `1 + s`. -/
theorem lemmaOne_mean_one (s : ℝ≥0) :
    ∫ x : ℝ, x ∂noncentralChiSquaredMeasure 1 s = 1 + s :=
  lemmaOne_mean zero_le_one s

/-- Variance of $\chi'^2_1(s)$ equals `2 * (1 + 2 * s)`. -/
theorem lemmaOne_variance_one (s : ℝ≥0) :
    variance id (noncentralChiSquaredMeasure 1 s) = 2 * (1 + 2 * s) :=
  lemmaOne_variance zero_le_one s

/-- Exact skewness of $\chi'^2_1(s)$. -/
theorem lemmaOne_skewness_one (s : ℝ≥0) :
    skewness id (noncentralChiSquaredMeasure 1 s) =
      2 ^ (3 / 2 : ℝ) * (1 + 3 * s) / (1 + 2 * s) ^ (3 / 2 : ℝ) :=
  lemmaOne_skewness zero_le_one s

/-- Skewness of $\chi'^2_1(s)$ converges to `0` as `s → ∞`. -/
theorem lemmaOne_skewness_one_tendsto_zero :
    Tendsto (fun s : ℝ≥0 ↦ skewness id (noncentralChiSquaredMeasure 1 s)) atTop (𝓝 0) :=
  lemmaOne_skewness_tendsto_zero zero_le_one

/-- Weak convergence of standardized $\chi'^2_1(s)$ to `gaussianReal 0 1` as `s → ∞`. -/
theorem lemmaOne_weak_convergence_one :
    Tendsto
      (fun s : ℝ≥0 ↦ @Measure.toProbabilityMeasure ℝ _
        ((noncentralChiSquaredMeasure 1 s).map (noncentralChiSquaredStd 1 s))
        (isProbabilityMeasure_map_noncentralChiSquaredStd zero_le_one s))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) :=
  lemmaOne_weak_convergence zero_le_one

/-- Uniform Kolmogorov–Smirnov convergence of $\chi'^2_1(s)$ to
`gaussianReal (1 + s) (2 * (1 + 2 * s))` as `s → ∞`. -/
theorem lemmaOne_kolmogorovSmirnov_one_tendsto_zero :
    Tendsto
      (fun s : ℝ≥0 ↦ kolmogorovSmirnovDist (noncentralChiSquaredMeasure 1 s)
        (gaussianReal (1 + s) (2 * (1 + 2 * s))))
      atTop (𝓝 0) := by
  simp_rw [← toNNReal_two_mul_one]
  exact lemmaOne_kolmogorovSmirnov_tendsto_zero zero_le_one

/-- Pointwise CDF convergence of $\chi'^2_1(s)$ to `gaussianReal (1 + s) (2 * (1 + 2 * s))` as
`s → ∞`. -/
theorem lemmaOne_cdf_one_tendsto_zero (x : ℝ) :
    Tendsto
      (fun s : ℝ≥0 ↦ |cdf (noncentralChiSquaredMeasure 1 s) x -
        cdf (gaussianReal (1 + s) (2 * (1 + 2 * s))) x|)
      atTop (𝓝 0) := by
  simp_rw [← toNNReal_two_mul_one]
  exact lemmaOne_cdf_tendsto_zero zero_le_one x

/-- Sharpness witness at `k = 2, s = 0`: the central $\chi^2_2$ law has skewness `2 ≠ 0`,
fails to converge weakly under standardization to `gaussianReal 0 1`, and has strictly positive
Kolmogorov–Smirnov distance from `gaussianReal 2 4`. -/
theorem lemmaOne_sharpness_two_zero :
    skewness id (noncentralChiSquaredMeasure 2 0) = 2 ∧
      ¬ Tendsto
        (fun _ : ℕ ↦ @Measure.toProbabilityMeasure ℝ _
          ((noncentralChiSquaredMeasure 2 0).map (noncentralChiSquaredStd 2 0))
          (isProbabilityMeasure_map_noncentralChiSquaredStd zero_le_two 0))
        atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) ∧
      0 < kolmogorovSmirnovDist (noncentralChiSquaredMeasure 2 0) (gaussianReal 2 4) := by
  refine ⟨not_tendsto_noncentralChiSquaredStd_const.1,
    not_tendsto_noncentralChiSquaredStd_const.2, ?_⟩
  rw [show (gaussianReal (2 : ℝ) 4 : Measure ℝ) =
      gaussianReal (2 + ((0 : ℝ≥0) : ℝ)) (2 * (2 + 2 * ((0 : ℝ≥0) : ℝ))).toNNReal from by
        norm_num,
    lemmaOne_kolmogorovSmirnov_eq_std zero_le_two (by positivity)]
  refine lt_of_le_of_ne (kolmogorovSmirnovDist_nonneg _ _) (fun hzero ↦ ?_)
  let _ := isProbabilityMeasure_map_noncentralChiSquaredStd zero_le_two 0
  have hp : @Measure.toProbabilityMeasure ℝ _
      ((noncentralChiSquaredMeasure 2 0).map (noncentralChiSquaredStd 2 0))
      (isProbabilityMeasure_map_noncentralChiSquaredStd zero_le_two 0) =
      (gaussianReal 0 1).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (kolmogorovSmirnovDist_eq_zero_iff.mp hzero.symm)
  exact not_tendsto_noncentralChiSquaredStd_const.2 (by
    simpa only [hp] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (gaussianReal 0 1).toProbabilityMeasure)
        atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure)))

end Papers.arxiv_2604_18986
