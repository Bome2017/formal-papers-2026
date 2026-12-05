module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Aman Kumbhakar, Juliane U.
   Klamser, Tridib Sadhu, "Current fluctuations in a gas of active Ornstein-Uhlenbeck
   particles", arXiv:2608.25916 (v1), https://arxiv.org/abs/2608.25916. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Papers.arxiv_2608_25916.Defs
public import Papers.arxiv_2608_25916.MicroscopicDerivation
public import Papers.arxiv_2608_25916.PropagatorAndRegimes
public import Papers.arxiv_2608_25916.TwoTimeCorrelations
public import Papers.arxiv_2608_25916.TwoTimePropagators

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fractional Brownian Motion Regimes and Multi-Time Current Statistics for AOUPs

This module formalizes the fractional Brownian motion (fBm) covariance scaling of the two-time
annealed current correlations across all three dynamical regimes (`Main.tex` lines 201–203) and
the multi-time current generating functional, canonical velocity-averaged Gaussian AOUP trajectory
law, and ordered-simplex Dyson expansion (`Main.tex` Section "Multi-time statistics", lines
332–349, Eqs. (27)–(29)):

1. **Fractional Brownian Motion Covariance Scaling (`Main.tex` lines 201–203)**:
   * `tendsto_twoTimeCorrAnAn_shortTime_fbmCov`: short-time diffusive regime (`t_i = ε s_i`,
     `ε → 0⁺`) converges to `ProbabilityTheory.fbmCov (1 / 4) s t` (`H = 1 / 4`).
   * `tendsto_twoTimeCorrAnAn_intermediate_fbmCov`: intermediate ballistic regime
     (`t_i = τ \mathrm{Pe}^{-α} s_i`, `0 < α < 2`, `\mathrm{Pe} → +∞`) converges to
     `ProbabilityTheory.fbmCov (1 / 2) s t` (`H = 1 / 2`).
   * `tendsto_twoTimeCorrAnAn_atTop_fbmCov`: long-time active-diffusive regime (`t_i = Λ s_i`,
     `Λ → +∞`) converges to `ProbabilityTheory.fbmCov (1 / 4) s t` (`H = 1 / 4`).

2. **Canonical Velocity-Averaged Multi-Time Gaussian AOUP Process (`Main.tex` lines 344–349)**:
   * `annealedPosKernel`, `annealedPosKernel_eq_annealedCov12`,
     `isCovarianceKernel_annealedPosKernel` — positive semidefiniteness of the velocity-averaged
     AOUP position covariance kernel `\tilde{\Sigma}(s, t) = \frac{1}{2}(\tilde{\sigma}_s^2 +
     \tilde{\sigma}_t^2 - \tilde{\sigma}_{|t - s|}^2)` on `ℝ≥0`.
   * `aoupDisplacementLaw`, `isGaussianProcess_aoupDisplacementLaw`,
     `integral_eval_aoupDisplacementLaw`, `covariance_eval_aoupDisplacementLaw`,
     `variance_eval_aoupDisplacementLaw` — canonical Gaussian path-space probability measure on
     `ℝ≥0 → ℝ` via `ProbabilityTheory.gaussianProcessLaw`.

3. **Multi-Time Generating Functional and Dyson Series (`Main.tex` Eqs. (27)–(29))**:
   * `multiTimePathFactor`, `multiTimeGeneratingFunctional_pi` — single-particle path functional
     `F(\lambda_t, y, u)` (`eq:Ft pw`) and exact `N`-particle `Measure.pi` factorization
     (`eq:t123 gf`).
   * `orderedSimplex`, `setIntegral_orderedSimplex_symm`, `multiTimePathFactor_dyson_nonpos`,
     `multiTimePathFactor_dyson_pos` — ordered `n`-simplex `\Delta_n(T)` and the exact Dyson
     series expansion (`Main.tex` Eq. (29)).

## Source correspondence

* `Main.tex` (`arXiv:2608.25916v1`), Section "Main results" (lines 201–203) and Section
  "Multi-time statistics" (`eq:t123 gf`, `eq:Ft pw`, Eq. (29), lines 332–349).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2608_25916

/-! ### 1. Fractional Brownian motion covariance scaling in the three dynamical regimes -/

section FbmRegimeScaling

private lemma fbmCov_quarter_eq {s t : ℝ≥0} (hst : s ≤ t) :
    ProbabilityTheory.fbmCov (1 / 4) s t =
      (√(s : ℝ) + √(t : ℝ) - √((t : ℝ) - (s : ℝ))) / 2 := by
  rw [ProbabilityTheory.fbmCov_apply]
  have hexp : 2 * (1 / 4 : ℝ) = 1 / 2 := by norm_num
  have hsub : |(t : ℝ) - (s : ℝ)| = (t : ℝ) - (s : ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
  rw [hexp, hsub, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  ring

private lemma fbmCov_half_eq {s t : ℝ≥0} (hst : s ≤ t) :
    ProbabilityTheory.fbmCov (1 / 2) s t =
      ((s : ℝ) + (t : ℝ) - ((t : ℝ) - (s : ℝ))) / 2 := by
  rw [ProbabilityTheory.fbmCov_apply]
  have hexp : 2 * (1 / 2 : ℝ) = 1 := by norm_num
  have hsub : |(t : ℝ) - (s : ℝ)| = (t : ℝ) - (s : ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
  rw [hexp, hsub, Real.rpow_one, Real.rpow_one, Real.rpow_one]
  ring

private lemma tendsto_annealedStd_div_shortTime_mul {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun ε : ℝ => annealedStd D τ pe (ε * u) / √(2 * D * ε))
      (𝓝[>] 0) (𝓝 (√u)) := by
  have hmul_gt : Tendsto (fun ε : ℝ => ε * u) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun ε : ℝ => ε * u) (𝓝 0) (𝓝 (0 * u)) := tendsto_id.mul_const u
      rw [zero_mul] at h0
      exact tendsto_nhdsWithin_of_tendsto_nhds h0
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact mul_pos hε hu
  have hvar := (tendsto_annealedVar_div_shortTime hD hτ pe).comp hmul_gt
  have hsqrt := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hvar
  rw [Real.sqrt_one] at hsqrt
  have hprod := hsqrt.mul_const (√u)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [Function.comp_apply]
  rw [annealedStd_apply, Real.sqrt_div (annealedVar_pos hD hτ pe (mul_pos hε hu)).le,
    show 2 * D * (ε * u) = (2 * D * ε) * u by ring, Real.sqrt_mul (by positivity)]
  field_simp [(Real.sqrt_pos.mpr hu).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * D * ε)).ne']

private lemma fbm_time_pos_bounds {s t : ℝ≥0} (hs : 0 < s) (hst : s < t) :
    0 < (s : ℝ) ∧ (s : ℝ) < (t : ℝ) ∧ 0 < (t : ℝ) ∧ 0 < (t : ℝ) - (s : ℝ) :=
  ⟨NNReal.coe_pos.mpr hs, NNReal.coe_lt_coe.mpr hst,
    (NNReal.coe_pos.mpr hs).trans (NNReal.coe_lt_coe.mpr hst),
    sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)⟩

private lemma correlationPrefactor_pos {ρa ρb : ℝ} (hρ : 0 < ρa + ρb) :
    0 < correlationPrefactor ρa ρb := by
  rw [correlationPrefactor_apply]
  exact div_pos hρ (Real.sqrt_pos.mpr (by positivity))

/-- Short-time (`\varepsilon \to 0^+`) scaling of `twoTimeCorrAnAn` to fractional Brownian motion
covariance with Hurst exponent `H = 1 / 4` (`Main.tex` lines 201–203). -/
theorem tendsto_twoTimeCorrAnAn_shortTime_fbmCov {D τ ρa ρb : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hρ : 0 < ρa + ρb) (pe : ℝ) {s t : ℝ≥0} (hs : 0 < s) (hst : s < t) :
    Tendsto
      (fun ε : ℝ =>
        twoTimeCorrAnAn D τ pe ρa ρb (ε * (s : ℝ)) (ε * (t : ℝ)) /
          (2 * correlationPrefactor ρa ρb * √(2 * D * ε)))
      (𝓝[>] 0) (𝓝 (ProbabilityTheory.fbmCov (1 / 4) s t)) := by
  obtain ⟨hs_pos, hst_lt, ht_pos, hdiff_pos⟩ := fbm_time_pos_bounds hs hst
  have hpref_pos := correlationPrefactor_pos hρ
  have h1 := tendsto_annealedStd_div_shortTime_mul hD hτ pe hs_pos
  have h2 := tendsto_annealedStd_div_shortTime_mul hD hτ pe ht_pos
  have h3 := tendsto_annealedStd_div_shortTime_mul hD hτ pe hdiff_pos
  have hcomb := ((h1.add h2).sub h3).div_const 2
  rw [← fbmCov_quarter_eq hst.le] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have ht1 : 0 < ε * (s : ℝ) := mul_pos hε hs_pos
  have ht12 : ε * (s : ℝ) < ε * (t : ℝ) := mul_lt_mul_of_pos_left hst_lt hε
  rw [twoTimeCorrAnAn_eq hD hτ pe ρa ρb ht1 ht12,
    show ε * (t : ℝ) - ε * (s : ℝ) = ε * ((t : ℝ) - (s : ℝ)) by ring]
  have hden : √(2 * D * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hpref_pos.ne', hden]

private lemma tendsto_annealedStd_div_intermediate_mul {D τ α : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hα0 : 0 < α) (hα2 : α < 2) {u : ℝ} (hu : 0 < u) :
    Tendsto
      (fun pe : ℝ =>
        annealedStd D τ pe (τ * pe ^ (-α) * u) / (√(D * τ) * pe ^ (1 - α)))
      atTop (𝓝 u) := by
  have hvar : Tendsto
      (fun pe : ℝ =>
        annealedVar D τ pe (τ * pe ^ (-α) * u) /
          ((D * pe ^ 2 / τ) * (τ * pe ^ (-α) * u) ^ 2))
      atTop (𝓝 1) := by
    have hg : Tendsto (fun pe : ℝ => (2 / u) * pe ^ (-(2 - α)) + (u / 3) * pe ^ (-α))
        atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 - α)).const_mul (2 / u)).add
        ((tendsto_rpow_neg_atTop hα0).const_mul (u / 3))
    have hsub0 : Tendsto
        (fun pe : ℝ =>
          (annealedVar D τ pe (τ * pe ^ (-α) * u) -
            (D * pe ^ 2 / τ) * (τ * pe ^ (-α) * u) ^ 2) /
            ((D * pe ^ 2 / τ) * (τ * pe ^ (-α) * u) ^ 2))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hg
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with pe hpe
      set tu : ℝ := τ * pe ^ (-α) * u
      have htu : 0 < tu := mul_pos (mul_pos hτ (Real.rpow_pos_of_pos hpe (-α))) hu
      have hden : 0 < (D * pe ^ 2 / τ) * tu ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, div_le_iff₀ hden]
      have hb := abs_le.mp (annealedVar_sub_diffusive_bound (D := D) (τ := τ) hD.le hτ pe htu.le)
      have htri : |annealedVar D τ pe tu - (D * pe ^ 2 / τ) * tu ^ 2| ≤
          2 * D * tu + (D * pe ^ 2 / (3 * τ ^ 2)) * tu ^ 3 :=
        abs_le.mpr ⟨by linarith [hb.1, show 0 ≤ 2 * D * tu by positivity],
          by linarith [hb.2, show 0 ≤ 2 * D * tu by positivity]⟩
      have hrpow_id : pe ^ (-(2 - α)) * pe ^ (2 : ℕ) * (pe ^ (-α)) ^ 2 = pe ^ (-α) := by
        rw [← Real.rpow_natCast pe 2, ← Real.rpow_natCast (pe ^ (-α)) 2, ← Real.rpow_mul hpe.le,
          ← Real.rpow_add hpe, ← Real.rpow_add hpe]
        congr 1; push_cast; ring
      have halg : ((2 / u) * pe ^ (-(2 - α)) + (u / 3) * pe ^ (-α)) *
          ((D * pe ^ 2 / τ) * tu ^ 2) =
          2 * D * tu + (D * pe ^ 2 / (3 * τ ^ 2)) * tu ^ 3 := by
        dsimp only [tu]
        have h1 : ((2 / u) * pe ^ (-(2 - α)) + (u / 3) * pe ^ (-α)) *
            ((D * pe ^ 2 / τ) * (τ * pe ^ (-α) * u) ^ 2) =
            2 * D * τ * u * (pe ^ (-(2 - α)) * pe ^ (2 : ℕ) * (pe ^ (-α)) ^ 2) +
              (D * pe ^ 2 / (3 * τ ^ 2)) * (τ * pe ^ (-α) * u) ^ 3 := by
          field_simp [hu.ne', hτ.ne']
        rw [h1, hrpow_id]; ring
      linarith
    have hadd := hsub0.add_const 1
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with pe hpe
    set tu : ℝ := τ * pe ^ (-α) * u
    have htu : 0 < tu := mul_pos (mul_pos hτ (Real.rpow_pos_of_pos hpe (-α))) hu
    have hden : (D * pe ^ 2 / τ) * tu ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hsqrt := ((Real.continuous_sqrt.tendsto (1 : ℝ)).comp hvar).mul_const u
  rw [Real.sqrt_one, one_mul] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with pe hpe
  dsimp only [Function.comp_apply]
  set tu : ℝ := τ * pe ^ (-α) * u
  have htu : 0 < tu := mul_pos (mul_pos hτ (Real.rpow_pos_of_pos hpe (-α))) hu
  have hscale_sq : (D * pe ^ 2 / τ) * tu ^ 2 = (√(D * τ) * pe ^ (1 - α) * u) ^ 2 := by
    dsimp only [tu]
    have hp_eq : pe * pe ^ (-α) = pe ^ (1 - α) := by
      nth_rw 1 [← Real.rpow_one pe]
      rw [← Real.rpow_add hpe, sub_eq_add_neg]
    calc (D * pe ^ 2 / τ) * (τ * pe ^ (-α) * u) ^ 2
        = (D * τ) * (pe * pe ^ (-α)) ^ 2 * u ^ 2 := by field_simp [hτ.ne']
      _ = √(D * τ) ^ 2 * (pe ^ (1 - α)) ^ 2 * u ^ 2 := by
          rw [Real.sq_sqrt (by positivity), hp_eq]
      _ = (√(D * τ) * pe ^ (1 - α) * u) ^ 2 := by ring
  have hbase_pos : 0 < √(D * τ) * pe ^ (1 - α) * u :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos hD hτ)) (Real.rpow_pos_of_pos hpe _)) hu
  rw [hscale_sq, Real.sqrt_div (annealedVar_pos hD hτ pe htu).le, Real.sqrt_sq hbase_pos.le,
    ← annealedStd_apply]
  field_simp [hu.ne', (Real.sqrt_pos.mpr (mul_pos hD hτ)).ne',
    (Real.rpow_pos_of_pos hpe (1 - α)).ne']

/-- Intermediate ballistic regime (`t_i = \tau \mathrm{Pe}^{-\alpha} s_i` with `0 < \alpha < 2`,
`\mathrm{Pe} \to +\infty`) scaling of `twoTimeCorrAnAn` to fractional Brownian motion covariance
with Hurst exponent `H = 1 / 2` (`Main.tex` lines 201–203). -/
theorem tendsto_twoTimeCorrAnAn_intermediate_fbmCov {D τ α ρa ρb : ℝ}
    (hD : 0 < D) (hτ : 0 < τ) (hα0 : 0 < α) (hα2 : α < 2) (hρ : 0 < ρa + ρb)
    {s t : ℝ≥0} (hs : 0 < s) (hst : s < t) :
    Tendsto
      (fun pe : ℝ =>
        twoTimeCorrAnAn D τ pe ρa ρb (τ * pe ^ (-α) * (s : ℝ)) (τ * pe ^ (-α) * (t : ℝ)) /
          (2 * correlationPrefactor ρa ρb * √(D * τ) * pe ^ (1 - α)))
      atTop (𝓝 (ProbabilityTheory.fbmCov (1 / 2) s t)) := by
  obtain ⟨hs_pos, hst_lt, ht_pos, hdiff_pos⟩ := fbm_time_pos_bounds hs hst
  have hpref_pos := correlationPrefactor_pos hρ
  have h1 := tendsto_annealedStd_div_intermediate_mul hD hτ hα0 hα2 hs_pos
  have h2 := tendsto_annealedStd_div_intermediate_mul hD hτ hα0 hα2 ht_pos
  have h3 := tendsto_annealedStd_div_intermediate_mul hD hτ hα0 hα2 hdiff_pos
  have hcomb := ((h1.add h2).sub h3).div_const 2
  rw [← fbmCov_half_eq hst.le] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with pe hpe
  have hsc_pos : 0 < τ * pe ^ (-α) := mul_pos hτ (Real.rpow_pos_of_pos hpe (-α))
  have ht1 : 0 < τ * pe ^ (-α) * (s : ℝ) := mul_pos hsc_pos hs_pos
  have ht12 : τ * pe ^ (-α) * (s : ℝ) < τ * pe ^ (-α) * (t : ℝ) :=
    mul_lt_mul_of_pos_left hst_lt hsc_pos
  rw [twoTimeCorrAnAn_eq hD hτ pe ρa ρb ht1 ht12,
    show τ * pe ^ (-α) * (t : ℝ) - τ * pe ^ (-α) * (s : ℝ) =
      τ * pe ^ (-α) * ((t : ℝ) - (s : ℝ)) by ring]
  field_simp [hpref_pos.ne', (Real.sqrt_pos.mpr (mul_pos hD hτ)).ne',
    (Real.rpow_pos_of_pos hpe (1 - α)).ne']

private lemma tendsto_annealedStd_div_atTop_mul {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (pe : ℝ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun Λ : ℝ => annealedStd D τ pe (Λ * u) / √(2 * D * (1 + pe ^ 2) * Λ))
      atTop (𝓝 (√u)) := by
  have hmul_top : Tendsto (fun Λ : ℝ => Λ * u) atTop atTop :=
    tendsto_id.atTop_mul_const hu
  have hvar := (tendsto_annealedVar_div_atTop hD hτ pe).comp hmul_top
  have hsqrt := ((Real.continuous_sqrt.tendsto (1 : ℝ)).comp hvar).mul_const (√u)
  rw [Real.sqrt_one, one_mul] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
  dsimp only [Function.comp_apply]
  rw [annealedStd_apply, Real.sqrt_div (annealedVar_pos hD hτ pe (mul_pos hΛ hu)).le,
    show 2 * D * (1 + pe ^ 2) * (Λ * u) = (2 * D * (1 + pe ^ 2) * Λ) * u by ring,
    Real.sqrt_mul (by positivity)]
  field_simp [(Real.sqrt_pos.mpr hu).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * D * (1 + pe ^ 2) * Λ)).ne']

/-- Long-time (`\Lambda \to +\infty`) scaling of `twoTimeCorrAnAn` to fractional Brownian motion
covariance with Hurst exponent `H = 1 / 4` (`Main.tex` lines 201–203). -/
theorem tendsto_twoTimeCorrAnAn_atTop_fbmCov {D τ ρa ρb : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (hρ : 0 < ρa + ρb) (pe : ℝ) {s t : ℝ≥0} (hs : 0 < s) (hst : s < t) :
    Tendsto
      (fun Λ : ℝ =>
        twoTimeCorrAnAn D τ pe ρa ρb (Λ * (s : ℝ)) (Λ * (t : ℝ)) /
          (2 * correlationPrefactor ρa ρb * √(2 * D * (1 + pe ^ 2) * Λ)))
      atTop (𝓝 (ProbabilityTheory.fbmCov (1 / 4) s t)) := by
  obtain ⟨hs_pos, hst_lt, ht_pos, hdiff_pos⟩ := fbm_time_pos_bounds hs hst
  have hpref_pos := correlationPrefactor_pos hρ
  have h1 := tendsto_annealedStd_div_atTop_mul hD hτ pe hs_pos
  have h2 := tendsto_annealedStd_div_atTop_mul hD hτ pe ht_pos
  have h3 := tendsto_annealedStd_div_atTop_mul hD hτ pe hdiff_pos
  have hcomb := ((h1.add h2).sub h3).div_const 2
  rw [← fbmCov_quarter_eq hst.le] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
  have ht1 : 0 < Λ * (s : ℝ) := mul_pos hΛ hs_pos
  have ht12 : Λ * (s : ℝ) < Λ * (t : ℝ) := mul_lt_mul_of_pos_left hst_lt hΛ
  rw [twoTimeCorrAnAn_eq hD hτ pe ρa ρb ht1 ht12,
    show Λ * (t : ℝ) - Λ * (s : ℝ) = Λ * ((t : ℝ) - (s : ℝ)) by ring]
  have hden : √(2 * D * (1 + pe ^ 2) * Λ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hpref_pos.ne', hden]

end FbmRegimeScaling

/-! ### 2. Canonical velocity-averaged Gaussian AOUP process (`Main.tex` lines 344–349) -/

section CanonicalAOUPProcess

/-- Symmetric multi-time covariance kernel
`\tilde{\Sigma}(s, t) = \frac{1}{2}(\tilde{\sigma}_s^2 + \tilde{\sigma}_t^2 -
\tilde{\sigma}_{|t - s|}^2)` of a velocity-averaged AOUP on `ℝ≥0` (`Main.tex` Eq. `eq:tidleC12`).
-/
def annealedPosKernel (D τ pe : ℝ) (s t : ℝ≥0) : ℝ :=
  (annealedVar D τ pe (s : ℝ) + annealedVar D τ pe (t : ℝ) -
    annealedVar D τ pe |(t : ℝ) - (s : ℝ)|) / 2

@[simp]
theorem annealedPosKernel_apply (D τ pe : ℝ) (s t : ℝ≥0) :
    annealedPosKernel D τ pe s t =
      (annealedVar D τ pe (s : ℝ) + annealedVar D τ pe (t : ℝ) -
        annealedVar D τ pe |(t : ℝ) - (s : ℝ)|) / 2 := (rfl)

/-- For `s ≤ t`, `annealedPosKernel D τ pe s t` agrees with `annealedCov12 D τ pe s t`. -/
theorem annealedPosKernel_eq_annealedCov12 (D τ pe : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    annealedPosKernel D τ pe s t = annealedCov12 D τ pe (s : ℝ) (t : ℝ) := by
  rw [annealedPosKernel_apply, annealedCov12_apply,
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]

/-- Diagonal value `annealedPosKernel D τ pe t t = annealedVar D τ pe t`. -/
theorem annealedPosKernel_self (D τ pe : ℝ) (t : ℝ≥0) :
    annealedPosKernel D τ pe t t = annealedVar D τ pe (t : ℝ) := by
  rw [annealedPosKernel_apply, sub_self, abs_zero]
  have h0 : annealedVar D τ pe 0 = 0 := by simp [annealedVar_apply]
  rw [h0]; ring

private def activeMemoryProfile (a r : ℝ) : ℝ :=
  if r ≤ a then 1 - Real.exp (-(a - r)) else 0

private lemma continuous_activeMemoryProfile (a : ℝ) :
    Continuous (activeMemoryProfile a) := by
  unfold activeMemoryProfile
  refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
  intro r hr
  subst hr
  simp

private lemma intervalIntegral_activeMemoryProfile_mul {a b M : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbM : b ≤ M) :
    2 * (∫ r in (0 : ℝ)..M, activeMemoryProfile a r * activeMemoryProfile b r) +
      (1 - Real.exp (-a)) * (1 - Real.exp (-b)) =
      2 * a - (1 - Real.exp (-a) - Real.exp (-b) + Real.exp (-(b - a))) := by
  have haM : a ≤ M := hab.trans hbM
  have hprod_cont : Continuous (fun r : ℝ => activeMemoryProfile a r * activeMemoryProfile b r) :=
    Continuous.mul (continuous_activeMemoryProfile a) (continuous_activeMemoryProfile b)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (f := fun r : ℝ => activeMemoryProfile a r * activeMemoryProfile b r)
    (a := 0) (b := a) (c := M)
    (hprod_cont.intervalIntegrable (μ := volume) 0 a)
    (hprod_cont.intervalIntegrable (μ := volume) a M)
  have htail0 : ∫ r in a..M, activeMemoryProfile a r * activeMemoryProfile b r = 0 := by
    rw [intervalIntegral.integral_of_le haM]
    have h0 : EqOn (fun r => activeMemoryProfile a r * activeMemoryProfile b r) 0 (Ioc a M) := by
      intro r hr
      simp [activeMemoryProfile, not_le.mpr hr.1]
    rw [setIntegral_congr_fun measurableSet_Ioc h0]
    simp
  have hhead : ∫ r in (0 : ℝ)..a, activeMemoryProfile a r * activeMemoryProfile b r =
      ∫ r in (0 : ℝ)..a, (1 - Real.exp (-(a - r))) * (1 - Real.exp (-(b - r))) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ha0] at hr
    have hra : r ≤ a := hr.2
    have hrb : r ≤ b := hra.trans hab
    simp [activeMemoryProfile, hra, hrb]
  let F : ℝ → ℝ := fun r =>
    r - Real.exp (-(a - r)) - Real.exp (-(b - r)) + (1 / 2) * Real.exp (-((a - r) + (b - r)))
  have hF_deriv : ∀ r ∈ uIcc (0 : ℝ) a,
      HasDerivAt F ((1 - Real.exp (-(a - r))) * (1 - Real.exp (-(b - r)))) r := by
    intro r _
    have hd1 : HasDerivAt (fun x : ℝ => -(a - x)) 1 r := by
      rw [show (fun x : ℝ => -(a - x)) = fun x => x - a from funext fun _ => by ring]
      simpa using (hasDerivAt_id r).sub_const a
    have hd2 : HasDerivAt (fun x : ℝ => -(b - x)) 1 r := by
      rw [show (fun x : ℝ => -(b - x)) = fun x => x - b from funext fun _ => by ring]
      simpa using (hasDerivAt_id r).sub_const b
    have hd12 : HasDerivAt (fun x : ℝ => -((a - x) + (b - x))) 2 r := by
      have hlin : (fun x : ℝ => -((a - x) + (b - x))) = fun x => 2 * x - (a + b) :=
        funext fun _ => by ring
      rw [hlin]
      simpa using ((hasDerivAt_id r).const_mul (2 : ℝ)).sub_const (a + b)
    have htot := (((hasDerivAt_id r).sub hd1.exp).sub hd2.exp).add (hd12.exp.const_mul (1 / 2))
    refine htot.congr_deriv ?_
    have hexp_mul : Real.exp (-(a - r)) * Real.exp (-(b - r)) =
        Real.exp (-((a - r) + (b - r))) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [mul_sub (1 : ℝ) (Real.exp (-(a - r))) (Real.exp (-(b - r))),
      sub_mul (1 : ℝ) (Real.exp (-(a - r))) (1 - Real.exp (-(b - r)))]
  have hval : ∫ r in (0 : ℝ)..a, (1 - Real.exp (-(a - r))) * (1 - Real.exp (-(b - r))) =
      F a - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 a)
  rw [← hsplit, htail0, add_zero, hhead, hval]
  dsimp only [F]
  have h0a : -(a - a) = 0 := by ring
  have h0ab : -((a - a) + (b - a)) = -(b - a) := by ring
  have h_sum0 : -(a + b) = (-a) + (-b) := by ring
  rw [h0a, h0ab, sub_zero, sub_zero, h_sum0, Real.exp_zero, Real.exp_add]
  ring

private lemma isCovarianceKernel_activeScaled :
    ProbabilityTheory.IsCovarianceKernel
      (fun a b : ℝ≥0 =>
        2 * min (a : ℝ) (b : ℝ) -
          (1 - Real.exp (-(a : ℝ)) - Real.exp (-(b : ℝ)) +
            Real.exp (-|(b : ℝ) - (a : ℝ)|))) := by
  intro I
  let K : ℝ≥0 → ℝ≥0 → ℝ := fun a b =>
    2 * min (a : ℝ) (b : ℝ) -
      (1 - Real.exp (-(a : ℝ)) - Real.exp (-(b : ℝ)) + Real.exp (-|(b : ℝ) - (a : ℝ)|))
  have hsymm : ∀ a b : ℝ≥0, K a b = K b a := fun a b => by
    dsimp only [K]; rw [min_comm, abs_sub_comm]; ring
  let M : ℝ := ((I.sup id : ℝ≥0) : ℝ)
  have hM_nn : 0 ≤ M := NNReal.coe_nonneg _
  have hle_M : ∀ i : I, (i.1 : ℝ) ≤ M := fun i =>
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := id) i.2)
  have hentry : ∀ i j : I, K i.1 j.1 =
      2 * (∫ r in (0 : ℝ)..M,
          activeMemoryProfile (i.1 : ℝ) r * activeMemoryProfile (j.1 : ℝ) r) +
        (1 - Real.exp (-(i.1 : ℝ))) * (1 - Real.exp (-(j.1 : ℝ))) := by
    intro i j
    rcases le_total i.1 j.1 with hij | hji
    · have hij_r : (i.1 : ℝ) ≤ (j.1 : ℝ) := NNReal.coe_le_coe.mpr hij
      rw [intervalIntegral_activeMemoryProfile_mul i.1.coe_nonneg hij_r (hle_M j)]
      dsimp only [K]
      rw [min_eq_left hij_r, abs_of_nonneg (sub_nonneg.mpr hij_r)]
    · have hji_r : (j.1 : ℝ) ≤ (i.1 : ℝ) := NNReal.coe_le_coe.mpr hji
      have hcomm : (∫ r in (0 : ℝ)..M,
          activeMemoryProfile (i.1 : ℝ) r * activeMemoryProfile (j.1 : ℝ) r) =
          ∫ r in (0 : ℝ)..M,
            activeMemoryProfile (j.1 : ℝ) r * activeMemoryProfile (i.1 : ℝ) r :=
        intervalIntegral.integral_congr fun r _ => mul_comm _ _
      rw [hsymm i.1 j.1, hcomm, mul_comm (1 - Real.exp (-(i.1 : ℝ))),
        intervalIntegral_activeMemoryProfile_mul j.1.coe_nonneg hji_r (hle_M i)]
      dsimp only [K]
      rw [min_eq_left hji_r, abs_of_nonneg (sub_nonneg.mpr hji_r)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j => by simpa [K] using hsymm j.1 i.1) fun c => ?_
  have hquad : star c ⬝ᵥ ((Matrix.of fun i j : I => K i.1 j.1) *ᵥ c) =
      2 * (∫ r in (0 : ℝ)..M, (∑ i : I, c i * activeMemoryProfile (i.1 : ℝ) r) ^ 2) +
        (∑ i : I, c i * (1 - Real.exp (-(i.1 : ℝ)))) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
    simp_rw [hentry, Finset.mul_sum]
    have hsum_int : ∫ r in (0 : ℝ)..M, (∑ i : I, c i * activeMemoryProfile (i.1 : ℝ) r) ^ 2 =
        ∑ i : I, ∑ j : I, c i * c j *
          ∫ r in (0 : ℝ)..M,
            activeMemoryProfile (i.1 : ℝ) r * activeMemoryProfile (j.1 : ℝ) r := by
      have hexp_sq : (fun r : ℝ => (∑ i : I, c i * activeMemoryProfile (i.1 : ℝ) r) ^ 2) =
          fun r => ∑ i : I, ∑ j : I,
            (c i * c j) *
              (activeMemoryProfile (i.1 : ℝ) r * activeMemoryProfile (j.1 : ℝ) r) := by
        ext r; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hexp_sq, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
        · intro j _
          exact (((continuous_activeMemoryProfile _).mul
            (continuous_activeMemoryProfile _)).const_mul _).intervalIntegrable (μ := volume) 0 M
      · intro i _
        exact (continuous_finsetSum _ fun j _ =>
          ((continuous_activeMemoryProfile _).mul
            (continuous_activeMemoryProfile _)).const_mul _).intervalIntegrable (μ := volume) 0 M
    have hsq_fin : (∑ i : I, c i * (1 - Real.exp (-(i.1 : ℝ)))) ^ 2 =
        ∑ i : I, ∑ j : I,
          c i * (1 - Real.exp (-(i.1 : ℝ))) * (c j * (1 - Real.exp (-(j.1 : ℝ)))) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hsum_int, hsq_fin, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hquad]
  have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..M, (∑ i : I, c i * activeMemoryProfile (i.1 : ℝ) r) ^ 2 :=
    intervalIntegral.integral_nonneg hM_nn fun r _ => sq_nonneg _
  linarith [sq_nonneg (∑ i : I, c i * (1 - Real.exp (-(i.1 : ℝ))))]

/-- Positive semidefiniteness of `annealedPosKernel D τ pe` on `ℝ≥0` for `D ≥ 0` and `τ > 0`. -/
theorem isCovarianceKernel_annealedPosKernel {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ) (pe : ℝ) :
    ProbabilityTheory.IsCovarianceKernel (annealedPosKernel D τ pe) := by
  let τnn : ℝ≥0 := Real.toNNReal τ
  have hτnn : (τnn : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  have h1 := ProbabilityTheory.isCovarianceKernel_min.smul (mul_nonneg zero_le_two hD)
  have h2 := (isCovarianceKernel_activeScaled.comp (fun s : ℝ≥0 => s / τnn)).smul
    (c := D * τ * pe ^ 2) (by positivity)
  have heq : (fun s t : ℝ≥0 =>
      2 * D * min (s : ℝ) (t : ℝ) +
        D * τ * pe ^ 2 *
          (2 * min ((s / τnn : ℝ≥0) : ℝ) ((t / τnn : ℝ≥0) : ℝ) -
            (1 - Real.exp (-((s / τnn : ℝ≥0) : ℝ)) - Real.exp (-((t / τnn : ℝ≥0) : ℝ)) +
              Real.exp (-|((t / τnn : ℝ≥0) : ℝ) - ((s / τnn : ℝ≥0) : ℝ)|)))) =
      annealedPosKernel D τ pe := by
    ext s t
    rw [annealedPosKernel_apply, annealedVar_apply, annealedVar_apply, annealedVar_apply]
    simp only [NNReal.coe_div, hτnn]
    have hmin_add : (s : ℝ) + (t : ℝ) - |(t : ℝ) - (s : ℝ)| = 2 * min (s : ℝ) (t : ℝ) := by
      rcases le_total (s : ℝ) (t : ℝ) with hst | hts
      · rw [min_eq_left hst, abs_of_nonneg (sub_nonneg.mpr hst)]; ring
      · rw [min_eq_right hts, abs_of_nonpos (sub_nonpos.mpr hts)]; ring
    have hmin_div : min ((s : ℝ) / τ) ((t : ℝ) / τ) = min (s : ℝ) (t : ℝ) / τ := by
      rcases le_total (s : ℝ) (t : ℝ) with hst | hts
      · rw [min_eq_left hst, min_eq_left (div_le_div_of_nonneg_right hst hτ.le)]
      · rw [min_eq_right hts, min_eq_right (div_le_div_of_nonneg_right hts hτ.le)]
    have habs_div : |(t : ℝ) / τ - (s : ℝ) / τ| = |(t : ℝ) - (s : ℝ)| / τ := by
      rw [← sub_div, abs_div, abs_of_pos hτ]
    have hns : -((s : ℝ) / τ) = -(s : ℝ) / τ := (neg_div _ _).symm
    have hnt : -((t : ℝ) / τ) = -(t : ℝ) / τ := (neg_div _ _).symm
    have hnd : -(|(t : ℝ) - (s : ℝ)| / τ) = -|(t : ℝ) - (s : ℝ)| / τ := (neg_div _ _).symm
    rw [hmin_div, habs_div, hns, hnt, hnd]
    calc 2 * D * min (s : ℝ) (t : ℝ) +
          D * τ * pe ^ 2 *
            (2 * (min (s : ℝ) (t : ℝ) / τ) -
              (1 - Real.exp (-(s : ℝ) / τ) - Real.exp (-(t : ℝ) / τ) +
                Real.exp (-|(t : ℝ) - (s : ℝ)| / τ)))
        = D * (1 + pe ^ 2) * (2 * min (s : ℝ) (t : ℝ)) -
            D * τ * pe ^ 2 *
              (1 - Real.exp (-(s : ℝ) / τ) - Real.exp (-(t : ℝ) / τ) +
                Real.exp (-|(t : ℝ) - (s : ℝ)| / τ)) := by field_simp [hτ.ne']; ring
      _ = _ := by rw [← hmin_add]; ring
  exact heq ▸ h1.add h2

/-- Canonical path-space probability law on `ℝ≥0 → ℝ` of the velocity-averaged AOUP position
process starting at `y`, constructed via `ProbabilityTheory.gaussianProcessLaw` (`Main.tex`
lines 344–349). -/
def aoupDisplacementLaw {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ) (pe y : ℝ) :
    Measure (ℝ≥0 → ℝ) :=
  ProbabilityTheory.gaussianProcessLaw (fun _ : ℝ≥0 => y) (annealedPosKernel D τ pe)
    (isCovarianceKernel_annealedPosKernel hD hτ pe)

instance instIsProbabilityMeasureAoupDisplacementLaw {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ)
    (pe y : ℝ) : IsProbabilityMeasure (aoupDisplacementLaw hD hτ pe y) := by
  unfold aoupDisplacementLaw; infer_instance

/-- Coordinate evaluations under `aoupDisplacementLaw` form a Gaussian stochastic process. -/
theorem isGaussianProcess_aoupDisplacementLaw {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ) (pe y : ℝ) :
    IsGaussianProcess (fun t (ω : ℝ≥0 → ℝ) => ω t) (aoupDisplacementLaw hD hτ pe y) :=
  ProbabilityTheory.isGaussianProcess_eval_gaussianProcessLaw _ _ _

/-- Mean position `\mathbb{E}[\omega_t] = y` under `aoupDisplacementLaw`. -/
@[simp]
theorem integral_eval_aoupDisplacementLaw {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ)
    (pe y : ℝ) (t : ℝ≥0) :
    (∫ ω : ℝ≥0 → ℝ, ω t ∂aoupDisplacementLaw hD hτ pe y) = y :=
  ProbabilityTheory.integral_eval_gaussianProcessLaw _ _ _ t

/-- Two-time covariance `\mathrm{Cov}(\omega_s, \omega_t) = \tilde{\Sigma}(s, t)` under
`aoupDisplacementLaw`. -/
@[simp]
theorem covariance_eval_aoupDisplacementLaw {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ)
    (pe y : ℝ) (s t : ℝ≥0) :
    cov[fun ω : ℝ≥0 → ℝ => ω s, fun ω : ℝ≥0 → ℝ => ω t;
      aoupDisplacementLaw hD hτ pe y] = annealedPosKernel D τ pe s t :=
  ProbabilityTheory.covariance_eval_gaussianProcessLaw _ _ _ s t

/-- Marginal variance `\mathrm{Var}(\omega_t) = \tilde{\sigma}_t^2` under `aoupDisplacementLaw`. -/
@[simp]
theorem variance_eval_aoupDisplacementLaw {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ)
    (pe y : ℝ) (t : ℝ≥0) :
    Var[fun ω : ℝ≥0 → ℝ => ω t; aoupDisplacementLaw hD hτ pe y] =
      annealedVar D τ pe (t : ℝ) := by
  rw [aoupDisplacementLaw, ProbabilityTheory.variance_eval_gaussianProcessLaw,
    annealedPosKernel_self]

/-- One-time marginal law of `aoupDisplacementLaw` at `t` is
`gaussianReal y (Real.toNNReal (annealedVar D τ pe t))`, matching `\tilde{g}_t(x \mid y)`. -/
theorem map_eval_aoupDisplacementLaw {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ)
    (pe y : ℝ) (t : ℝ≥0) :
    (aoupDisplacementLaw hD hτ pe y).map (fun ω : ℝ≥0 → ℝ => ω t) =
      gaussianReal y (Real.toNNReal (annealedVar D τ pe (t : ℝ))) := by
  rw [aoupDisplacementLaw, ProbabilityTheory.map_eval_gaussianProcessLaw, annealedPosKernel_self]

end CanonicalAOUPProcess

/-! ### 3. Multi-time generating functional and Dyson series (`Main.tex` Eqs. (27)–(29)) -/

section MultiTimeDysonSeries

/-- Single-particle multi-time current generating functional `F(\lambda_t, y, u)` on `[0, T]`
for a single-particle trajectory law `P` with position process `X` (`Main.tex` Eq. `eq:Ft pw`):
for `y ≤ 0` it averages `\exp(\int_0^T \lambda_t \mathbf{1}_{(0, \infty)}(X_t)\,dt)`, and for
`y > 0` it averages `\exp(-\int_0^T \lambda_t \mathbf{1}_{(-\infty, 0]}(X_t)\,dt)`. -/
def multiTimePathFactor {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ → Ω → ℝ) (T : ℝ) (lam : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ ω : Ω, Real.exp (∫ t in Icc 0 T, lam t * crossingCurrent y (X t ω)) ∂P

/-- Piecewise characterization of `multiTimePathFactor` matching `Main.tex` Eq. `eq:Ft pw`. -/
theorem multiTimePathFactor_eq_cases {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ → Ω → ℝ) (T : ℝ) (lam : ℝ → ℝ) (y : ℝ) :
    multiTimePathFactor P X T lam y =
      if y ≤ 0 then
        ∫ ω : Ω, Real.exp (∫ t in Icc 0 T,
          lam t * (Ioi (0 : ℝ)).indicator 1 (X t ω)) ∂P
      else
        ∫ ω : Ω, Real.exp (-(∫ t in Icc 0 T,
          lam t * (Iic (0 : ℝ)).indicator 1 (X t ω))) ∂P := by
  rw [multiTimePathFactor]
  by_cases hy : y ≤ 0
  · rw [ite_eq_left hy]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun t _ => by
      rw [crossingCurrent_of_nonpos hy]
  · have hy' : 0 < y := lt_of_not_ge hy
    rw [ite_eq_right hy]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    congr 1
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Icc fun t _ => by
      rw [crossingCurrent_of_pos hy', mul_neg]

/-- Exact `N`-particle multi-time generating-functional factorization (`Main.tex` Eq. `eq:t123 gf`):
`\langle \exp(\int_0^T \lambda_t Q_t\,dt) \rangle = \prod_{i=1}^N F(\lambda_t, y_i, u_i)` for
independent particle trajectory laws `P i` with jointly measurable coordinate processes `X i` and
integrable `lam` on `[0, T]`. -/
theorem multiTimeGeneratingFunctional_pi {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (P : Fin N → Measure Ω) [∀ i, SigmaFinite (P i)]
    (X : Fin N → ℝ → Ω → ℝ) (hX : ∀ i, Measurable (Function.uncurry (X i)))
    (T : ℝ) {lam : ℝ → ℝ} (hlam : IntegrableOn lam (Icc 0 T)) (y : Fin N → ℝ) :
    (∫ ω : Fin N → Ω,
        Real.exp (∫ t in Icc 0 T, lam t * totalCurrent N y (fun i => X i t (ω i)))
        ∂Measure.pi P) =
      ∏ i : Fin N, multiTimePathFactor (P i) (X i) T lam (y i) := by
  have hint_single : ∀ (i : Fin N) (w : Ω),
      IntegrableOn (fun t : ℝ => lam t * crossingCurrent (y i) (X i t w)) (Icc 0 T) := by
    intro i w
    have hm_t : Measurable (fun t : ℝ => crossingCurrent (y i) (X i t w)) :=
      (measurable_crossingCurrent (y i)).comp ((hX i).comp (measurable_id.prodMk measurable_const))
    refine hlam.norm.mono' (hlam.aestronglyMeasurable.mul hm_t.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_crossingCurrent_le_one (y i) (X i t w))
  have hprod_pt : ∀ ω : Fin N → Ω,
      Real.exp (∫ t in Icc 0 T, lam t * totalCurrent N y (fun i => X i t (ω i))) =
        ∏ i : Fin N, Real.exp (∫ t in Icc 0 T, lam t * crossingCurrent (y i) (X i t (ω i))) := by
    intro ω
    have hsum_fn : (fun t : ℝ => lam t * totalCurrent N y (fun i => X i t (ω i))) =
        fun t => ∑ i : Fin N, lam t * crossingCurrent (y i) (X i t (ω i)) :=
      funext fun t => by rw [totalCurrent_apply, Finset.mul_sum]
    rw [hsum_fn, integral_finsetSum Finset.univ fun i _ => hint_single i (ω i), Real.exp_sum]
  simp_rw [hprod_pt]
  exact MeasureTheory.integral_fintype_prod_eq_prod
    (fun i w => Real.exp (∫ t in Icc 0 T, lam t * crossingCurrent (y i) (X i t w)))

/-! #### Ordered `n`-simplex `\Delta_n(T)` and Dyson series (`Main.tex` Eq. (29)) -/

/-- Ordered `n`-simplex `\Delta_n(T) = \{ (t_1, \dots, t_n) \in [0, T]^n \mid
0 \le t_1 \le \dots \le t_n \le T \}`. -/
def orderedSimplex (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) :=
  {t | (∀ k : Fin n, 0 ≤ t k ∧ t k ≤ T) ∧ Monotone t}

/-- Measurability of `orderedSimplex n T`. -/
theorem measurableSet_orderedSimplex (n : ℕ) (T : ℝ) : MeasurableSet (orderedSimplex n T) := by
  have heq : orderedSimplex n T =
      (⋂ k : Fin n, {t : Fin n → ℝ | 0 ≤ t k} ∩ {t : Fin n → ℝ | t k ≤ T}) ∩
        ⋂ i : Fin n, ⋂ j : Fin n, {t : Fin n → ℝ | i ≤ j → t i ≤ t j} := by
    ext t; simp [orderedSimplex, Monotone]
  rw [heq]
  refine (MeasurableSet.iInter fun k =>
    (measurableSet_le measurable_const (measurable_pi_apply k)).inter
      (measurableSet_le (measurable_pi_apply k) measurable_const)).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i ≤ j
  · simp only [hij, forall_true_left]
    exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  · simp [hij]

private lemma strictMono_perm_eq_one {n : ℕ} {τp : Equiv.Perm (Fin n)} (hτp : StrictMono τp) :
    τp = 1 := by
  have hge_id : ∀ {f : Fin n → Fin n}, StrictMono f → ∀ a : Fin n, a ≤ f a := by
    intro f hf a
    obtain ⟨m, hm⟩ := a
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | m
      · exact Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
      · have hm' : m < n := Nat.lt_of_succ_lt hm
        have h1 : (⟨m, hm'⟩ : Fin n) ≤ f ⟨m, hm'⟩ := ih m (Nat.lt_succ_self m) hm'
        have hlt : (⟨m, hm'⟩ : Fin n) < ⟨m + 1, hm⟩ := Fin.lt_def.mpr (Nat.lt_succ_self m)
        have h2 : f ⟨m, hm'⟩ < f ⟨m + 1, hm⟩ := hf hlt
        exact Fin.le_iff_val_le_val.mpr
          (Nat.succ_le_of_lt (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp h1)
            (Fin.lt_def.mp h2)))
  have hsymm : StrictMono τp.symm := by
    intro a b hab
    by_contra hnot
    have hle : τp.symm b ≤ τp.symm a := not_lt.mp hnot
    have hba : b ≤ a := by simpa using hτp.monotone hle
    exact not_le_of_gt hab hba
  ext k
  exact le_antisymm (by simpa using hge_id hsymm (τp k)) (hge_id hτp k)

private lemma volume_hyperplane_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (volume : Measure (Fin n → ℝ)) {t | t i = t j} = 0 := by
  rcases n with _ | m
  · exact Fin.elim0 i
  · have hex_k : ∃ k : Fin m, i.succAbove k = j := by
      rcases lt_or_gt_of_ne hij.symm with hji | hij'
      · refine ⟨⟨j.1, lt_of_lt_of_le (Fin.lt_def.mp hji) (Nat.le_of_lt_succ i.isLt)⟩, ?_⟩
        have hlt : Fin.castSucc
            (⟨j.1, lt_of_lt_of_le (Fin.lt_def.mp hji) (Nat.le_of_lt_succ i.isLt)⟩ : Fin m) < i :=
          Fin.lt_def.mpr (Fin.lt_def.mp hji)
        rw [Fin.succAbove_of_castSucc_lt i _ hlt]
        ext; rfl
      · have hj_pos : 1 ≤ j.1 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le i.1)
          (Fin.lt_def.mp hij'))
        refine ⟨⟨j.1 - 1, Nat.sub_lt_right_of_lt_add hj_pos
          (by simpa [Nat.add_comm] using j.isLt)⟩, ?_⟩
        have hle : i ≤ Fin.castSucc
            (⟨j.1 - 1, Nat.sub_lt_right_of_lt_add hj_pos
              (by simpa [Nat.add_comm] using j.isLt)⟩ : Fin m) :=
          Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (Fin.lt_def.mp hij'))
        rw [Fin.succAbove_of_le_castSucc i _ hle]
        ext; dsimp; omega
    obtain ⟨k, hk⟩ := hex_k
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i
    let H : Set (ℝ × (Fin m → ℝ)) := {p | p.1 = p.2 k}
    have hH_m : MeasurableSet H :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
    have hpre : {t : Fin (m + 1) → ℝ | t i = t j} = e ⁻¹' H := by
      ext t
      simp [H, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth_apply, hk]
    change (Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ)) {t | t i = t j} = 0
    rw [hpre, hmp.measure_preimage hH_m.nullMeasurableSet]
    rw [Measure.prod_apply_symm hH_m]
    have hslice : ∀ y : Fin m → ℝ, (volume : Measure ℝ) ((fun x : ℝ => (x, y)) ⁻¹' H) = 0 := by
      intro y
      have hset : ((fun x : ℝ => (x, y)) ⁻¹' H : Set ℝ) = {y k} := by ext x; simp [H]
      rw [hset, Real.volume_singleton]
    simp [hslice]

/-- Symmetric-function reduction from `[0, T]^n` to `orderedSimplex n T`: for any integrable
permutation-invariant function `F : (Fin n → ℝ) → ℝ` on `[0, T]^n`,
`\int_{[0, T]^n} F(t)\,dt = n! \int_{\Delta_n(T)} F(t)\,dt`. -/
theorem setIntegral_orderedSimplex_symm {n : ℕ} {T : ℝ}
    {F : (Fin n → ℝ) → ℝ}
    (hF_int : IntegrableOn F (Set.pi univ fun _ : Fin n => Icc 0 T) volume)
    (hF_symm : ∀ (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ), F (t ∘ σ) = F t) :
    (∫ t in Set.pi univ (fun _ : Fin n => Icc 0 T), F t) =
      (n ! : ℝ) * ∫ t in orderedSimplex n T, F t := by
  let S : Equiv.Perm (Fin n) → Set (Fin n → ℝ) :=
    fun σ => (fun t : Fin n → ℝ => t ∘ σ) ⁻¹' orderedSimplex n T
  have hS_m : ∀ σ, MeasurableSet (S σ) := fun σ =>
    (measurableSet_orderedSimplex n T).preimage
      (measurable_pi_iff.mpr fun k => measurable_pi_apply (σ k))
  have hunion : (⋃ σ : Equiv.Perm (Fin n), S σ) = Set.pi univ (fun _ : Fin n => Icc 0 T) := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, S,
      Set.mem_preimage, orderedSimplex, Set.mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro ⟨σ, h1, _⟩ k
      simpa using h1 (σ.symm k)
    · intro ht
      exact ⟨Tuple.sort t, fun k => ht (Tuple.sort t k), Tuple.monotone_sort t⟩
  have hdisj : Pairwise (AEDisjoint (volume : Measure (Fin n → ℝ)) on S) := by
    intro σ1 σ2 hne
    change volume (S σ1 ∩ S σ2) = 0
    let Diag : Set (Fin n → ℝ) :=
      ⋃ i : Fin n, ⋃ j : {j : Fin n // i ≠ j}, {t : Fin n → ℝ | t i = t j.1}
    have hsub : S σ1 ∩ S σ2 ⊆ Diag := by
      intro t ⟨ht1, ht2⟩
      by_contra hnot
      have hinj : Function.Injective t := by
        intro i j hij
        by_contra hne_ij
        exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨j, hne_ij⟩, hij⟩⟩)
      have hsm1 : StrictMono (t ∘ σ1) := ht1.2.strictMono_of_injective (hinj.comp σ1.injective)
      have hsm2 : StrictMono (t ∘ σ2) := ht2.2.strictMono_of_injective (hinj.comp σ2.injective)
      let τp : Equiv.Perm (Fin n) := σ2.trans σ1.symm
      have hτp_sm : StrictMono τp := by
        intro a b hab
        have hlt : (t ∘ σ1) (τp a) < (t ∘ σ1) (τp b) := by
          simpa [τp, Function.comp_apply] using hsm2 hab
        by_contra hle
        exact not_le_of_gt hlt (ht1.2 (not_lt.mp hle))
      have hτp1 := strictMono_perm_eq_one hτp_sm
      refine hne (Equiv.ext fun k => ?_)
      have hk := Equiv.congr_fun hτp1 k
      exact (by simpa [τp] using congrArg σ1 hk : σ2 k = σ1 k).symm
    have hDiag0 : (volume : Measure (Fin n → ℝ)) Diag = 0 :=
      measure_iUnion_null fun i => measure_iUnion_null fun j => volume_hyperplane_eq_zero j.2
    exact measure_mono_null hsub hDiag0
  rw [← hunion, integral_iUnion_ae (fun σ => (hS_m σ).nullMeasurableSet) hdisj
    (by rwa [hunion]), tsum_fintype]
  have hpiece : ∀ σ : Equiv.Perm (Fin n),
      (∫ t in S σ, F t) = ∫ t in orderedSimplex n T, F t := fun σ => by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
    have he : (⇑e : (Fin n → ℝ) → (Fin n → ℝ)) = fun t => t ∘ σ := by
      ext t k
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq,
        Equiv.symm_symm, Function.comp_apply]
    have hmp : MeasurePreserving e volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm
    rw [← integral_indicator (hS_m σ), ← integral_indicator (measurableSet_orderedSimplex n T)]
    have hcomp : (S σ).indicator F =
        ((orderedSimplex n T).indicator F) ∘ e := by
      rw [he]
      ext t
      by_cases ht : (t ∘ σ) ∈ orderedSimplex n T
      · have ht' : t ∈ S σ := ht
        simp [ht, ht', hF_symm σ t]
      · have ht' : t ∉ S σ := ht
        simp [ht, ht']
    rw [hcomp]
    exact hmp.integral_comp e.measurableEmbedding ((orderedSimplex n T).indicator F)
  simp_rw [hpiece, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]

private lemma dyson_series_indicator {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ) (hX : Measurable (Function.uncurry X))
    {Sx : Set ℝ} (hSx : MeasurableSet Sx)
    {T : ℝ} (hT : 0 ≤ T) {lam' : ℝ → ℝ} (hlam_m : Measurable lam')
    {M : ℝ} (hM : 0 ≤ M) (hlam_bdd : ∀ s ∈ Icc 0 T, |lam' s| ≤ M) :
    (∫ ω : Ω, Real.exp (∫ t in Icc 0 T, lam' t * Sx.indicator 1 (X t ω)) ∂P) =
      1 + ∑' n : ℕ, ∫ t in orderedSimplex (n + 1) T,
        (∏ k : Fin (n + 1), lam' (t k)) *
          P.real {ω : Ω | ∀ k : Fin (n + 1), X (t k) ω ∈ Sx} := by
  let g : ℝ → Ω → ℝ := fun s ω => lam' s * Sx.indicator 1 (X s ω)
  have hg_m : Measurable (Function.uncurry g) :=
    (hlam_m.comp measurable_fst).mul ((measurable_const.indicator hSx).comp hX)
  have hg_bdd : ∀ s ∈ Icc 0 T, ∀ ω : Ω, |g s ω| ≤ M := fun s hs ω => by
    dsimp only [g]
    rw [abs_mul]
    have hi : |Sx.indicator (1 : ℝ → ℝ) (X s ω)| ≤ 1 := by
      by_cases hx : X s ω ∈ Sx <;> simp [hx]
    exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans (hlam_bdd s hs)
  let A : Ω → ℝ := fun ω => ∫ s in Icc 0 T, g s ω
  have hA_m : Measurable A :=
    (hg_m.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Icc 0 T))).measurable
  have hA_bdd : ∀ ω : Ω, |A ω| ≤ M * T := fun ω => by
    dsimp only [A]
    have hg_int : IntegrableOn (fun s => g s ω) (Icc 0 T) :=
      IntegrableOn.of_bound (by simp [Real.volume_Icc])
        (hg_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable M
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs =>
          (Real.norm_eq_abs _).trans_le (hg_bdd s hs ω))
    rw [← Real.norm_eq_abs]
    calc ‖∫ s in Icc 0 T, g s ω‖
        ≤ ∫ s in Icc 0 T, ‖g s ω‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Icc 0 T, M :=
          setIntegral_mono_on hg_int.norm
            (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Icc fun s hs => (Real.norm_eq_abs _).trans_le (hg_bdd s hs ω)
      _ = M * T := by
          rw [setIntegral_const, measureReal_def, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal hT, smul_eq_mul, mul_comm]
  have hexp_pt : ∀ ω : Ω, Real.exp (A ω) = ∑' m : ℕ, A ω ^ m / (m ! : ℝ) := fun ω => by
    rw [Real.exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp (A ω)).tsum_eq]
  simp_rw [show ∀ ω : Ω, (∫ t in Icc 0 T, lam' t * Sx.indicator 1 (X t ω)) = A ω
    from fun _ => rfl, hexp_pt]
  have hterm_int : ∀ m : ℕ, Integrable (fun ω : Ω => A ω ^ m / (m ! : ℝ)) P := fun m =>
    Integrable.of_bound ((hA_m.pow_const m).div_const _).aestronglyMeasurable
      ((M * T) ^ m / (m ! : ℝ)) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_div, abs_pow,
          abs_of_pos (a := (m ! : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos m))]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hA_bdd ω) m)
          (by positivity))
  have hsum_norm : Summable (fun m : ℕ => ∫ ω : Ω, ‖A ω ^ m / (m ! : ℝ)‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
      (fun m => ?_) (NormedSpace.expSeries_div_hasSum_exp (M * T)).summable
    have hc : ∫ _ : Ω, (M * T) ^ m / (m ! : ℝ) ∂P = (M * T) ^ m / (m ! : ℝ) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hc]
    exact integral_mono (hterm_int m).norm (integrable_const _) fun ω => by
      rw [Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (a := (m ! : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos m))]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hA_bdd ω) m)
        (by positivity)
  rw [← integral_tsum_of_summable_integral_norm hterm_int hsum_norm]
  have hsum_terms : Summable (fun m : ℕ => ∫ ω : Ω, A ω ^ m / (m ! : ℝ) ∂P) :=
    Summable.of_norm_bounded hsum_norm fun m => norm_integral_le_integral_norm _
  rw [hsum_terms.tsum_eq_zero_add]
  have h0_term : (∫ ω : Ω, A ω ^ 0 / ((0 : ℕ)! : ℝ) ∂P) = 1 := by
    simp [probReal_univ]
  rw [h0_term]
  congr 1
  refine tsum_congr fun n => ?_
  set m := n + 1
  let Cube : Set (Fin m → ℝ) := Set.pi univ (fun _ : Fin m => Icc 0 T)
  have hCube_m : MeasurableSet Cube := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hCube_vol : volume Cube = ENNReal.ofReal (T ^ m) := by
    change (Measure.pi fun _ : Fin m => (volume : Measure ℝ)) Cube = _
    rw [Measure.pi_pi]
    simp [Real.volume_Icc, ENNReal.ofReal_pow hT]
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  have : IsFiniteMeasure μT := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (volume.restrict Cube) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hCube_vol]
    exact ENNReal.ofReal_lt_top⟩
  have hpi_eq : Measure.pi (fun _ : Fin m => μT) = volume.restrict Cube := by
    symm
    exact Measure.restrict_pi_pi (fun _ => volume) (fun _ => Icc 0 T)
  let H : (Fin m → ℝ) × Ω → ℝ :=
    fun p => Cube.indicator (fun t => ∏ k : Fin m, g (t k) p.2) p.1
  have hH_m : Measurable H := by
    classical
    have hprod_m : Measurable (fun p : (Fin m → ℝ) × Ω => ∏ k : Fin m, g (p.1 k) p.2) :=
      Finset.measurable_prod Finset.univ fun k _ =>
        hg_m.comp (f := fun p : (Fin m → ℝ) × Ω => (p.1 k, p.2))
          (((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd)
    have hite : H = fun p => if p.1 ∈ Cube then ∏ k : Fin m, g (p.1 k) p.2 else 0 := by
      ext p; by_cases hp : p.1 ∈ Cube <;> simp [H, hp]
    rw [hite]
    exact Measurable.ite (hCube_m.preimage measurable_fst) hprod_m measurable_const
  have hH_bdd : ∀ p : (Fin m → ℝ) × Ω, ‖H p‖ ≤ M ^ m := fun p => by
    by_cases hp : p.1 ∈ Cube
    · simp only [H, indicator_of_mem hp, Real.norm_eq_abs, Finset.abs_prod]
      calc (∏ k : Fin m, |g (p.1 k) p.2|)
          ≤ ∏ _k : Fin m, M :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ =>
              hg_bdd (p.1 k) (hp k trivial) p.2
        _ = M ^ m := by simp
    · simp [H, hp, pow_nonneg hM m]
  have hH_int : Integrable H ((volume.restrict Cube).prod P) :=
    Integrable.of_bound hH_m.aestronglyMeasurable (M ^ m) (ae_of_all _ hH_bdd)
  have hAm_eq : ∀ ω : Ω, A ω ^ m = ∫ t in Cube, H (t, ω) := fun ω => by
    have hp := MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin m)
      (f := fun s => g s ω) (μ := μT)
    rw [Fintype.card_fin, hpi_eq] at hp
    rw [← hp]
    exact setIntegral_congr_fun hCube_m fun t ht =>
      (indicator_of_mem ht (fun t => ∏ k : Fin m, g (t k) ω)).symm
  let F : (Fin m → ℝ) → ℝ := fun t =>
    (∏ k : Fin m, lam' (t k)) * P.real {ω : Ω | ∀ k : Fin m, X (t k) ω ∈ Sx}
  have hinner_P : ∀ t ∈ Cube, (∫ ω : Ω, H (t, ω) ∂P) = F t := fun t ht => by
    have hE_m : MeasurableSet {ω : Ω | ∀ k : Fin m, X (t k) ω ∈ Sx} := by
      have heq : {ω : Ω | ∀ k : Fin m, X (t k) ω ∈ Sx} =
          ⋂ k : Fin m, (fun ω : Ω => X (t k) ω) ⁻¹' Sx := by ext ω; simp
      rw [heq]
      exact MeasurableSet.iInter fun k =>
        hSx.preimage (hX.comp (measurable_const.prodMk measurable_id))
    have hpt : ∀ ω : Ω, H (t, ω) =
        (∏ k : Fin m, lam' (t k)) *
          ({ω : Ω | ∀ k : Fin m, X (t k) ω ∈ Sx}).indicator 1 ω := fun ω => by
      simp only [H, indicator_of_mem ht, g]
      by_cases hall : ∀ k : Fin m, X (t k) ω ∈ Sx
      · simp [hall]
      · obtain ⟨k0, hk0⟩ := not_forall.mp hall
        have h0 : (∏ k : Fin m, lam' (t k) * Sx.indicator 1 (X (t k) ω)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])
        simp [hall, h0]
    simp_rw [hpt]
    rw [integral_const_mul, integral_indicator_one hE_m]
  have hF_Cube : IntegrableOn F Cube volume :=
    IntegrableOn.congr_fun hH_int.integral_prod_left hinner_P hCube_m
  have hF_symm : ∀ (σ : Equiv.Perm (Fin m)) (t : Fin m → ℝ), F (t ∘ σ) = F t := fun σ t => by
    dsimp only [F, Function.comp_apply]
    have hprod_s : (∏ k : Fin m, lam' (t (σ k))) = ∏ k : Fin m, lam' (t k) :=
      Equiv.prod_comp σ (fun k => lam' (t k))
    have hset_s : {ω : Ω | ∀ k : Fin m, X (t (σ k)) ω ∈ Sx} =
        {ω : Ω | ∀ k : Fin m, X (t k) ω ∈ Sx} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h k => by simpa using h (σ.symm k), fun h k => h (σ k)⟩
    rw [hprod_s, hset_s]
  have hfub : (∫ ω : Ω, A ω ^ m ∂P) = ∫ t in Cube, F t := by
    simp_rw [hAm_eq]
    rw [← integral_prod_symm H hH_int, integral_prod H hH_int]
    exact setIntegral_congr_fun hCube_m hinner_P
  rw [integral_div, hfub, setIntegral_orderedSimplex_symm hF_Cube hF_symm,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

/-- Ordered-simplex Dyson series for `multiTimePathFactor` when `y ≤ 0` (`Main.tex` Eq. (29)):
for any probability law `P` with jointly measurable position process `X`, `0 ≤ T`, and bounded
measurable fugacity `lam` on `[0, T]`,
`F(\lambda_t, y) = 1 + \sum_{n=0}^\infty \int_{\Delta_{n+1}(T)} (\prod_k \lambda(t_k))
P(\forall k, X_{t_k} > 0)\,dt`. -/
theorem multiTimePathFactor_dyson_nonpos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ) (hX : Measurable (Function.uncurry X))
    {T : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ} (hlam_m : Measurable lam)
    {M : ℝ} (hM : 0 ≤ M) (hlam_bdd : ∀ s ∈ Icc 0 T, |lam s| ≤ M)
    {y : ℝ} (hy : y ≤ 0) :
    multiTimePathFactor P X T lam y =
      1 + ∑' n : ℕ, ∫ t in orderedSimplex (n + 1) T,
        (∏ k : Fin (n + 1), lam (t k)) *
          P.real {ω : Ω | ∀ k : Fin (n + 1), 0 < X (t k) ω} := by
  rw [multiTimePathFactor_eq_cases, ite_eq_left hy]
  exact dyson_series_indicator P X hX measurableSet_Ioi hT hlam_m hM hlam_bdd

/-- Ordered-simplex Dyson series for `multiTimePathFactor` when `0 < y` (`Main.tex` line 348):
obtained from Eq. (29) by replacing `\lambda \mapsto -\lambda` and `(0, \infty) \mapsto
(-\infty, 0]`. -/
theorem multiTimePathFactor_dyson_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ) (hX : Measurable (Function.uncurry X))
    {T : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ} (hlam_m : Measurable lam)
    {M : ℝ} (hM : 0 ≤ M) (hlam_bdd : ∀ s ∈ Icc 0 T, |lam s| ≤ M)
    {y : ℝ} (hy : 0 < y) :
    multiTimePathFactor P X T lam y =
      1 + ∑' n : ℕ, ∫ t in orderedSimplex (n + 1) T,
        (∏ k : Fin (n + 1), (-lam (t k))) *
          P.real {ω : Ω | ∀ k : Fin (n + 1), X (t k) ω ≤ 0} := by
  rw [multiTimePathFactor_eq_cases, ite_eq_right (not_le.mpr hy)]
  have hneg_eq : ∀ ω : Ω,
      -(∫ t in Icc 0 T, lam t * (Iic (0 : ℝ)).indicator 1 (X t ω)) =
        ∫ t in Icc 0 T, (-lam t) * (Iic (0 : ℝ)).indicator 1 (X t ω) := fun ω => by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Icc fun t _ => by ring
  simp_rw [hneg_eq]
  exact dyson_series_indicator P X hX measurableSet_Iic hT hlam_m.neg hM
    fun s hs => by rw [abs_neg]; exact hlam_bdd s hs

end MultiTimeDysonSeries

end Papers.arxiv_2608_25916
