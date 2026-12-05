module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aamir Mahmood, "Average Finite-Blocklength
Packet Error Rate over Nakagami-$m$ Fading via a Logistic--Lerch Approximation", arXiv:2608.21564
(v1), https://arxiv.org/abs/2608.21564v1. Original paper copyright (c) 2026 Aamir Mahmood, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2608_21564/README.md. -/

public import Papers.arxiv_2608_21564.ClosedForm
public import Papers.arxiv_2608_21564.NormingConstants
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Analytical Error Bound, Closed-Form Baselines, and Non-Vacuity Witnesses

This module formalizes Section VI (`sec:results`) of Aamir Mahmood, *"Average Finite-Blocklength
Packet Error Rate over Nakagami-$m$ Fading via a Logistic--Lerch Approximation"*,
`arXiv:2608.21564v1`, proved under standard Lean axioms:

## Main declarations

* `Papers.arxiv_2608_21564.abs_avgPer_sub_le_sup` and
  `Papers.arxiv_2608_21564.abs_avgPerNA_sub_closed_le_sup`: analytical pointwise-to-average
  error bound
  $\lvert \bar P_e - \bar P_e^{\mathrm{log}} \rvert \le \sup_{\gamma \ge 0}
  \lvert \acute P_e^{\mathrm{NA}}(\gamma) - \acute P_e^{\mathrm{log}}(\gamma) \rvert$.
* `Papers.arxiv_2608_21564.condPerOutage`,
  `Papers.arxiv_2608_21564.avgPerOutage_eq_regularizedGamma`, and
  `Papers.arxiv_2608_21564.tendsto_avgPerLogisticClosed_atTop_blocklength`: step outage
  approximation $\mathbbm{1}[\gamma < \gamma^\star]$, its Nakagami-$m$ average
  $P(m, m\gamma^\star / \bar\gamma)$, and blocklength limit as $N \to \infty$.
* `Papers.arxiv_2608_21564.condPerLinear`,
  `Papers.arxiv_2608_21564.condPerLinear_at_threshold`,
  `Papers.arxiv_2608_21564.hasDerivAt_condPerLinear_at_threshold`,
  `Papers.arxiv_2608_21564.deriv_condPerLinear_eq_deriv_condPerNA`, and
  `Papers.arxiv_2608_21564.avgPerLinear_eq_closed`: three-segment piecewise-linear error curve,
  its value and slope matching to the normal-approximation waterfall at $\gamma^\star = 2^R - 1$,
  and its closed-form Nakagami-$m$ average via regularized lower incomplete gamma functions of
  orders $m$ and $m + 1$.
* `Papers.arxiv_2608_21564.condPerCDS`, `Papers.arxiv_2608_21564.condPerCDS_lt_one`,
  `Papers.arxiv_2608_21564.condPerCDS_zero_ne_gaussianQ_zero`, and
  `Papers.arxiv_2608_21564.avgPerCDS_classical_eq`: Chiani--Dardari--Simon (CDS) exponential-sum
  $Q$-approximation, its $(0, 1)$ bounds and origin mismatch $Q_{\mathrm{CDS}}(0) = 1/3 \ne Q(0)$,
  and its closed-form Nakagami-$m$ average for classical linear SNR arguments $x = \sqrt{k\gamma}$.
* `Papers.arxiv_2608_21564.witness_subRayleigh_nonempty`,
  `Papers.arxiv_2608_21564.witness_nakagami_envelope_closed`, and
  `Papers.arxiv_2608_21564.witness_joint_error_baseline_operating_point`: concrete
  intended-domain non-vacuity and multi-regime witnesses at sub-Rayleigh ($m = 0.7$) and Nakagami
  ($m = 2$) operating points ($N = 128$, $R = 1$, $\bar\gamma = 10$).

## Source correspondence

Formalizes Section VI (`sec:results`, Eqs. (12)--(13)) of `arXiv:2608.21564v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2608_21564

/-! ### Pointwise-to-average supremum error bound -/

/-- **Analytical Error Bound:**
For any two bounded measurable conditional PER curves `pe1` and `pe2`, the absolute difference
between their Nakagami-`m` averages is bounded above by the supremum pointwise error over
`[0, ∞)`:
`|avgPer pe1 m γBar - avgPer pe2 m γBar| ≤ sSup ((fun γ ↦ |pe1 γ - pe2 γ|) '' Ici 0)`. -/
theorem abs_avgPer_sub_le_sup {m γBar M1 M2 : ℝ} (hm : 0 < m) (hγBar : 0 < γBar)
    {pe1 pe2 : ℝ → ℝ}
    (hmeas1 : AEStronglyMeasurable pe1 (volume.restrict (Ioi (0 : ℝ))))
    (hmeas2 : AEStronglyMeasurable pe2 (volume.restrict (Ioi (0 : ℝ))))
    (hbdd1 : ∀ γ ∈ Ici (0 : ℝ), |pe1 γ| ≤ M1)
    (hbdd2 : ∀ γ ∈ Ici (0 : ℝ), |pe2 γ| ≤ M2) :
    |avgPer pe1 m γBar - avgPer pe2 m γBar| ≤
      sSup ((fun γ : ℝ ↦ |pe1 γ - pe2 γ|) '' Ici 0) := by
  set S : ℝ := sSup ((fun γ : ℝ ↦ |pe1 γ - pe2 γ|) '' Ici 0)
  have hne : ((fun γ : ℝ ↦ |pe1 γ - pe2 γ|) '' Ici 0).Nonempty :=
    ⟨|pe1 0 - pe2 0|, 0, mem_Ici.mpr le_rfl, rfl⟩
  have hbdd_above : BddAbove ((fun γ : ℝ ↦ |pe1 γ - pe2 γ|) '' Ici 0) := by
    refine ⟨M1 + M2, ?_⟩
    rintro _ ⟨γ, hγ, rfl⟩
    exact (abs_sub (pe1 γ) (pe2 γ)).trans (add_le_add (hbdd1 γ hγ) (hbdd2 γ hγ))
  have hint1 : IntegrableOn (fun γ ↦ pe1 γ * nakagamiSnrPDF m γBar γ) (Ioi (0 : ℝ)) := by
    refine integrableOn_mul_nakagamiSnrPDF_of_bdd (M := M1) hm hγBar hmeas1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
    exact hbdd1 γ (Ioi_subset_Ici_self hγ)
  have hint2 : IntegrableOn (fun γ ↦ pe2 γ * nakagamiSnrPDF m γBar γ) (Ioi (0 : ℝ)) := by
    refine integrableOn_mul_nakagamiSnrPDF_of_bdd (M := M2) hm hγBar hmeas2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
    exact hbdd2 γ (Ioi_subset_Ici_self hγ)
  rw [avgPer_def, avgPer_def, ← integral_sub hint1 hint2]
  have habs_int :
      |∫ γ in Ioi (0 : ℝ), (pe1 γ * nakagamiSnrPDF m γBar γ - pe2 γ * nakagamiSnrPDF m γBar γ)| ≤
        ∫ γ in Ioi (0 : ℝ), |pe1 γ - pe2 γ| * nakagamiSnrPDF m γBar γ := by
    calc
      |∫ γ in Ioi (0 : ℝ), (pe1 γ * nakagamiSnrPDF m γBar γ - pe2 γ * nakagamiSnrPDF m γBar γ)|
        ≤ ∫ γ in Ioi (0 : ℝ),
            ‖pe1 γ * nakagamiSnrPDF m γBar γ - pe2 γ * nakagamiSnrPDF m γBar γ‖ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun γ ↦ pe1 γ * nakagamiSnrPDF m γBar γ - pe2 γ * nakagamiSnrPDF m γBar γ)
      _ = ∫ γ in Ioi (0 : ℝ), |pe1 γ - pe2 γ| * nakagamiSnrPDF m γBar γ := by
          refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
          rw [← sub_mul, norm_mul, Real.norm_eq_abs,
            Real.norm_of_nonneg (nakagamiSnrPDF_nonneg hm hγBar γ)]
  have hint_diff :
      IntegrableOn (fun γ ↦ |pe1 γ - pe2 γ| * nakagamiSnrPDF m γBar γ) (Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun (hint1.sub hint2).abs (fun γ _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]
    rw [← sub_mul, abs_mul, abs_of_nonneg (nakagamiSnrPDF_nonneg hm hγBar γ)]
  have hmono :
      ∫ γ in Ioi (0 : ℝ), |pe1 γ - pe2 γ| * nakagamiSnrPDF m γBar γ ≤
        ∫ γ in Ioi (0 : ℝ), S * nakagamiSnrPDF m γBar γ := by
    refine setIntegral_mono_on hint_diff
      ((integrable_nakagamiSnrPDF hm hγBar).integrableOn.const_mul S)
      measurableSet_Ioi fun γ hγ ↦ ?_
    have hleS : |pe1 γ - pe2 γ| ≤ S := le_csSup hbdd_above ⟨γ, Ioi_subset_Ici_self hγ, rfl⟩
    exact mul_le_mul_of_nonneg_right hleS (nakagamiSnrPDF_nonneg hm hγBar γ)
  rw [integral_const_mul, integral_Ioi_nakagamiSnrPDF hm hγBar, mul_one] at hmono
  exact habs_int.trans hmono

/-- Measurability of `condPerNA N R`. -/
@[fun_prop]
theorem measurable_condPerNA (N R : ℝ) : Measurable (condPerNA N R) := by
  have hcap : Measurable awgnCapacity := by
    rw [show awgnCapacity = fun γ : ℝ ↦ Real.log (1 + γ) / Real.log 2 from
      funext fun γ ↦ awgnCapacity_def γ]
    exact (Real.measurable_log.comp (measurable_const.add measurable_id)).div_const _
  have hdisp : Measurable awgnDispersion := by
    rw [show awgnDispersion =
        fun γ : ℝ ↦ (1 - (1 + γ)⁻¹ ^ 2) * (Real.logb 2 (Real.exp 1)) ^ 2 from
      funext awgnDispersion_def]
    exact (measurable_const.sub ((measurable_const.add measurable_id).inv.pow_const 2)).mul_const _
  have hpos : Measurable fun γ : ℝ ↦
      gaussianQ ((awgnCapacity γ - R) / √(awgnDispersion γ / N)) :=
    continuous_gaussianQ.measurable.comp
      ((hcap.sub_const R).div (Real.continuous_sqrt.measurable.comp (hdisp.div_const N)))
  rw [show condPerNA N R = fun γ : ℝ ↦
      if γ ≤ 0 then (if 0 < R then 1 else if R < 0 then 0 else 1 / 2)
      else gaussianQ ((awgnCapacity γ - R) / √(awgnDispersion γ / N)) from
    funext (condPerNA_def N R)]
  exact Measurable.ite measurableSet_Iic measurable_const hpos

/-- Specialization of `abs_avgPer_sub_le_sup` to the normal-approximation PER `condPerNA N R` and
its logistic approximation `condPerLogistic (logisticLoc R) (logisticScale R N)`. -/
theorem abs_avgPerNA_sub_closed_le_sup {m γBar R N : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (hR : 0 < R) (hN : 0 < N) :
    |avgPer (condPerNA N R) m γBar -
        avgPerLogisticClosed m γBar (logisticLoc R) (logisticScale R N)| ≤
      sSup ((fun γ : ℝ ↦ |condPerNA N R γ -
        condPerLogistic (logisticLoc R) (logisticScale R N) γ|) '' Ici 0) := by
  have hb : 0 < logisticScale R N := logisticScale_pos hR hN
  rw [← avgPerLogistic_eq_closed hm hγBar hb (logisticLoc R)]
  exact abs_avgPer_sub_le_sup hm hγBar
    (measurable_condPerNA N R).aestronglyMeasurable
    (continuous_condPerLogistic (logisticLoc R) (logisticScale R N)).aestronglyMeasurable
    (fun γ _ ↦ by
      rw [abs_of_nonneg (condPerNA_nonneg N R γ)]
      exact condPerNA_le_one N R γ)
    (fun γ _ ↦ by
      rw [abs_of_pos (condPerLogistic_pos _ _ γ)]
      exact (condPerLogistic_lt_one _ _ γ).le)

/-! ### Classical outage (step) baseline -/

/-- Outage step conditional PER `P_e^out(R, γ) = 1` if `γ < 2 ^ R - 1` else `0`. -/
def condPerOutage (R γ : ℝ) : ℝ :=
  if γ < 2 ^ R - 1 then 1 else 0

/-- Unfolding lemma for `condPerOutage`. -/
theorem condPerOutage_def (R γ : ℝ) :
    condPerOutage R γ = if γ < 2 ^ R - 1 then 1 else 0 := by
  rfl

/-- **Outage Average PER Baseline:**
Over Nakagami-`m` fading, the outage step conditional PER averages to the regularized lower
incomplete gamma function `TauCeti.regularizedGamma m (m * (2 ^ R - 1) / γBar)`. -/
theorem avgPerOutage_eq_regularizedGamma {m γBar R : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (hR : 0 ≤ R) :
    avgPer (condPerOutage R) m γBar =
      TauCeti.regularizedGamma m (m * (2 ^ R - 1) / γBar) := by
  have hs : 0 < m / γBar := div_pos hm hγBar
  have hp : IsProbabilityMeasure (gammaMeasure m (m / γBar)) :=
    isProbabilityMeasure_gammaMeasure hm hs
  have hγStar : 0 ≤ (2 : ℝ) ^ R - 1 := by
    linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hR]
  rw [avgPer_eq_integral_gammaMeasure hm hγBar]
  have hae : (fun γ : ℝ ↦ condPerOutage R γ) =ᵐ[gammaMeasure m (m / γBar)]
      (Iic ((2 : ℝ) ^ R - 1)).indicator (fun _ ↦ (1 : ℝ)) := by
    have hns : (gammaMeasure m (m / γBar)) {(2 : ℝ) ^ R - 1} = 0 :=
      measure_singleton ((2 : ℝ) ^ R - 1)
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun γ hγ ↦ ?_) hns
    simp only [Set.mem_ofPred_eq, mem_singleton_iff] at hγ ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hγ
      rw [condPerOutage_def, ite_eq_left hlt, indicator_of_mem hlt.le]
    · apply hγ
      rw [condPerOutage_def, ite_eq_right (not_lt.mpr hgt.le),
        indicator_of_notMem (not_le.mpr hgt)]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Iic, integral_const,
    smul_eq_mul, mul_one, Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def,
    TauCeti.Probability.measureReal_Iic_gammaMeasure hm hs ((2 : ℝ) ^ R - 1),
    div_mul_eq_mul_div]

/-- **Blocklength Outage Limit (`N → ∞`):**
For `m > 0`, `γBar > 0`, and `R > 0`, as blocklength `N → ∞`, the logistic closed-form average PER
converges to the classical Nakagami-`m` outage probability `avgPer (condPerOutage R) m γBar`. -/
theorem tendsto_avgPerLogisticClosed_atTop_blocklength {m γBar R : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (hR : 0 < R) :
    Tendsto (fun N : ℕ ↦ avgPerLogisticClosed m γBar (logisticLoc R) (logisticScale R N))
      atTop (𝓝 (avgPer (condPerOutage R) m γBar)) := by
  rw [avgPerOutage_eq_regularizedGamma hm hγBar hR.le, ← logisticLoc_def R]
  have hb_gt : Tendsto (fun N : ℕ ↦ logisticScale R N) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_logisticScale_atTop hR.le) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact logisticScale_pos hR (Nat.cast_pos.mpr hN)
  exact (tendsto_avgPerLogisticClosed_nhdsGT_zero hm hγBar (logisticLoc R)).comp hb_gt

/-! ### Three-segment piecewise-linear baseline -/

/-- Three-segment piecewise-linear conditional PER with threshold slope `μ = fblThresholdSlope R N`:
`1` for `γ < γ^\star - 1 / (2μ)`, `1/2 - μ(γ - γ^\star)` on `[γ^\star - 1/(2μ), γ^\star + 1/(2μ)]`,
and `0` for `γ > γ^\star + 1 / (2μ)`. -/
def condPerLinear (N R γ : ℝ) : ℝ :=
  if γ < logisticLoc R - (2 * fblThresholdSlope R N)⁻¹ then 1
  else if γ ≤ logisticLoc R + (2 * fblThresholdSlope R N)⁻¹ then
    1 / 2 - fblThresholdSlope R N * (γ - logisticLoc R)
  else 0

/-- Unfolding lemma for `condPerLinear`. -/
theorem condPerLinear_def (N R γ : ℝ) :
    condPerLinear N R γ =
      if γ < logisticLoc R - (2 * fblThresholdSlope R N)⁻¹ then 1
      else if γ ≤ logisticLoc R + (2 * fblThresholdSlope R N)⁻¹ then
        1 / 2 - fblThresholdSlope R N * (γ - logisticLoc R)
      else 0 := by
  rfl

/-- `condPerLinear N R` is everywhere nonnegative. -/
theorem condPerLinear_nonneg (N R γ : ℝ) : 0 ≤ condPerLinear N R γ := by
  rw [condPerLinear_def]
  split_ifs with h1 h2
  · exact zero_le_one
  · by_cases hμ : 0 ≤ fblThresholdSlope R N
    · have hle : fblThresholdSlope R N * (γ - logisticLoc R) ≤ 1 / 2 := by
        rcases eq_or_lt_of_le hμ with h0 | hpos
        · rw [← h0, zero_mul]
          norm_num
        · have hsub : γ - logisticLoc R ≤ (2 * fblThresholdSlope R N)⁻¹ := by linarith
          calc
            fblThresholdSlope R N * (γ - logisticLoc R)
              ≤ fblThresholdSlope R N * (2 * fblThresholdSlope R N)⁻¹ :=
                mul_le_mul_of_nonneg_left hsub hμ
            _ = 1 / 2 := by field_simp
      linarith
    · push Not at hμ
      have hinv_neg : (2 * fblThresholdSlope R N)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      have hle_a : logisticLoc R - (2 * fblThresholdSlope R N)⁻¹ ≤ γ := not_lt.mp h1
      linarith
  · exact le_rfl

/-- `condPerLinear N R` is bounded above by `1` everywhere. -/
theorem condPerLinear_le_one (N R γ : ℝ) : condPerLinear N R γ ≤ 1 := by
  rw [condPerLinear_def]
  split_ifs with h1 h2
  · exact le_rfl
  · by_cases hμ : 0 ≤ fblThresholdSlope R N
    · have hge : -(1 / 2 : ℝ) ≤ fblThresholdSlope R N * (γ - logisticLoc R) := by
        rcases eq_or_lt_of_le hμ with h0 | hpos
        · rw [← h0, zero_mul]
          norm_num
        · have hsub : -(2 * fblThresholdSlope R N)⁻¹ ≤ γ - logisticLoc R := by linarith
          calc
            -(1 / 2 : ℝ)
              = fblThresholdSlope R N * -(2 * fblThresholdSlope R N)⁻¹ := by field_simp
            _ ≤ fblThresholdSlope R N * (γ - logisticLoc R) :=
                mul_le_mul_of_nonneg_left hsub hμ
      linarith
    · push Not at hμ
      have hinv_neg : (2 * fblThresholdSlope R N)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      have hle_a : logisticLoc R - (2 * fblThresholdSlope R N)⁻¹ ≤ γ := not_lt.mp h1
      linarith
  · exact zero_le_one

/-- At the Shannon rate threshold `γ^\star = 2 ^ R - 1` (`R > 0`, `N > 0`), the piecewise-linear
conditional PER evaluates to `1 / 2`. -/
theorem condPerLinear_at_threshold {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    condPerLinear N R (2 ^ R - 1) = 1 / 2 := by
  have hμ : 0 < fblThresholdSlope R N := fblThresholdSlope_pos hR hN
  have hinv : 0 < (2 * fblThresholdSlope R N)⁻¹ := inv_pos.mpr (by linarith)
  rw [← logisticLoc_def R, condPerLinear_def]
  split_ifs with h1 h2
  · linarith
  · ring
  · linarith

/-- Derivative of the piecewise-linear conditional PER at `γ^\star = 2 ^ R - 1` (`R > 0`, `N > 0`):
`HasDerivAt (condPerLinear N R) (-fblThresholdSlope R N) (2 ^ R - 1)`. -/
theorem hasDerivAt_condPerLinear_at_threshold {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    HasDerivAt (condPerLinear N R) (-fblThresholdSlope R N) (2 ^ R - 1) := by
  rw [← logisticLoc_def R]
  set a := logisticLoc R
  set μ := fblThresholdSlope R N
  have hμ : 0 < μ := fblThresholdSlope_pos hR hN
  have hinv : 0 < (2 * μ)⁻¹ := inv_pos.mpr (by linarith)
  have hlin : HasDerivAt (fun γ : ℝ ↦ 1 / 2 - μ * (γ - a)) (-μ) a :=
    ((((hasDerivAt_id a).sub_const a).const_mul μ).const_sub (1 / 2 : ℝ)).congr_deriv (by ring)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : a - (2 * μ)⁻¹ < a)
    (by linarith : a < a + (2 * μ)⁻¹)] with γ hγ
  rw [condPerLinear_def]
  split_ifs with h1 h2
  · linarith [hγ.1]
  · rfl
  · linarith [hγ.2]

/-- Slope matching between the piecewise-linear baseline and the normal-approximation FBL curve at
the threshold `γ^\star = 2 ^ R - 1`. -/
theorem deriv_condPerLinear_eq_deriv_condPerNA {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    deriv (condPerLinear N R) (2 ^ R - 1) = deriv (condPerNA N R) (2 ^ R - 1) := by
  rw [(hasDerivAt_condPerLinear_at_threshold hR hN).deriv, ← logisticLoc_def R,
    (hasDerivAt_condPerNA_at_threshold hR hN).deriv, fblThresholdSlope_def]
  ring

private lemma Ioi_inter_Ioc_of_le {a b : ℝ} (ha : 0 ≤ a) :
    Ioi (0 : ℝ) ∩ Ioc a b = Ioc a b := by
  ext x
  simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ha.trans_lt h.1, h⟩⟩

private lemma setIntegral_Ioc_gammaPDFReal {m r a b : ℝ}
    (hm : 0 < m) (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ γ in Ioc a b, ProbabilityTheory.gammaPDFReal m r γ =
      TauCeti.regularizedGamma m (r * b) - TauCeti.regularizedGamma m (r * a) := by
  have h1 : ∫ γ in Ioc a b, ProbabilityTheory.gammaPDFReal m r γ =
      ∫ γ, (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) γ ∂(gammaMeasure m r) := by
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hm hr]
    have hcongr : ∫ x in Ioi (0 : ℝ),
          (r ^ m / Real.Gamma m * x ^ (m - 1) * Real.exp (-(r * x))) •
            (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) x =
        ∫ x in Ioi (0 : ℝ), (Ioc a b).indicator (ProbabilityTheory.gammaPDFReal m r) x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      by_cases hmem : x ∈ Ioc a b
      · rw [indicator_of_mem hmem, indicator_of_mem hmem, smul_eq_mul, mul_one,
          ProbabilityTheory.gammaPDFReal, ite_eq_left (mem_Ioi.mp hx).le]
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, smul_zero]
    rw [hcongr, setIntegral_indicator measurableSet_Ioc, Ioi_inter_Ioc_of_le ha]
  rw [h1, integral_indicator measurableSet_Ioc, integral_const, smul_eq_mul, mul_one,
    Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def,
    TauCeti.Probability.measureReal_Ioc_gammaMeasure hm hr hab]

/-- Helper identity: the first moment of the Nakagami-`m` SNR density over an interval `(a, b]`
with `0 ≤ a ≤ b` evaluates to `γBar * (P(m + 1, s * b) - P(m + 1, s * a))`. -/
private lemma setIntegral_Ioc_mul_nakagamiSnrPDF {m γBar a b : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ γ in Ioc a b, γ * nakagamiSnrPDF m γBar γ =
      γBar * (TauCeti.regularizedGamma (m + 1) (m / γBar * b) -
        TauCeti.regularizedGamma (m + 1) (m / γBar * a)) := by
  have hs : 0 < m / γBar := div_pos hm hγBar
  have hm1 : 0 < m + 1 := by linarith
  have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
  have hGm1 : Real.Gamma (m + 1) = m * Real.Gamma m := Real.Gamma_add_one hm.ne'
  have hcongr : ∫ γ in Ioc a b, γ * nakagamiSnrPDF m γBar γ =
      γBar * ∫ γ in Ioc a b, ProbabilityTheory.gammaPDFReal (m + 1) (m / γBar) γ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun γ hγ ↦ ?_
    have hγ0 : 0 < γ := ha.trans_lt hγ.1
    rw [nakagamiSnrPDF_def, ProbabilityTheory.gammaPDFReal, ProbabilityTheory.gammaPDFReal,
      ite_eq_left hγ0.le, ite_eq_left hγ0.le, hGm1]
    have hpow1 : (m / γBar) ^ (m + 1) = (m / γBar) ^ m * (m / γBar) := by
      rw [Real.rpow_add hs, Real.rpow_one]
    have hpow2 : γ ^ (m + 1 - 1) = γ * γ ^ (m - 1) := by
      rw [add_sub_cancel_right]
      conv_rhs =>
        arg 1
        rw [← Real.rpow_one γ]
      rw [← Real.rpow_add hγ0, add_sub_cancel]
    rw [hpow1, hpow2]
    field_simp
  rw [hcongr, setIntegral_Ioc_gammaPDFReal hm1 hs ha hab]

private lemma setIntegral_Ioc_nakagamiSnrPDF {m γBar a b : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ γ in Ioc a b, nakagamiSnrPDF m γBar γ =
      TauCeti.regularizedGamma m (m / γBar * b) -
        TauCeti.regularizedGamma m (m / γBar * a) := by
  rw [show nakagamiSnrPDF m γBar = ProbabilityTheory.gammaPDFReal m (m / γBar) from
    funext (nakagamiSnrPDF_def m γBar)]
  exact setIntegral_Ioc_gammaPDFReal hm (div_pos hm hγBar) ha hab

private lemma integrableOn_mul_nakagamiSnrPDF_Ioc {m γBar a b : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (ha : 0 ≤ a) :
    IntegrableOn (fun γ ↦ γ * nakagamiSnrPDF m γBar γ) (Ioc a b) := by
  have hmeas_pdf : Measurable (nakagamiSnrPDF m γBar) := by
    rw [show nakagamiSnrPDF m γBar = ProbabilityTheory.gammaPDFReal m (m / γBar) from
      funext (nakagamiSnrPDF_def m γBar)]
    exact ProbabilityTheory.measurable_gammaPDFReal m (m / γBar)
  have hmeas : Measurable (fun γ : ℝ ↦ γ * nakagamiSnrPDF m γBar γ) :=
    measurable_id.mul hmeas_pdf
  refine ((integrable_nakagamiSnrPDF hm hγBar).integrableOn.const_mul b).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with γ hγ
  have hpdf : 0 ≤ nakagamiSnrPDF m γBar γ := nakagamiSnrPDF_nonneg hm hγBar γ
  rw [Real.norm_of_nonneg (mul_nonneg (ha.trans hγ.1.le) hpdf)]
  exact mul_le_mul_of_nonneg_right hγ.2 hpdf

/-- **Closed-Form Linearization Baseline:**
For `m > 0`, `γBar > 0`, `R > 0`, and `N > 0`, the Nakagami-`m` average of `condPerLinear N R`
evaluates in closed form in terms of `TauCeti.regularizedGamma m` and
`TauCeti.regularizedGamma (m + 1)`. -/
theorem avgPerLinear_eq_closed {m γBar R N : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (hR : 0 < R) (hN : 0 < N) :
    let γ1 := max 0 (logisticLoc R - (2 * fblThresholdSlope R N)⁻¹)
    let γ2 := logisticLoc R + (2 * fblThresholdSlope R N)⁻¹
    let s := m / γBar
    let μ := fblThresholdSlope R N
    avgPer (condPerLinear N R) m γBar =
      TauCeti.regularizedGamma m (s * γ1) +
        (1 / 2 + μ * logisticLoc R) *
          (TauCeti.regularizedGamma m (s * γ2) - TauCeti.regularizedGamma m (s * γ1)) -
        μ * γBar *
          (TauCeti.regularizedGamma (m + 1) (s * γ2) -
            TauCeti.regularizedGamma (m + 1) (s * γ1)) := by
  intro γ1 γ2 s μ
  have hs : 0 < s := div_pos hm hγBar
  have hμ : 0 < μ := fblThresholdSlope_pos hR hN
  have hγ1_nonneg : 0 ≤ γ1 := le_max_left 0 _
  have hγ1_le_γ2 : γ1 ≤ γ2 := by
    refine max_le (by linarith [logisticLoc_pos hR, inv_pos.mpr (by linarith : 0 < 2 * μ)]) ?_
    linarith [inv_pos.mpr (by linarith : 0 < 2 * μ)]
  let f1 : ℝ → ℝ := (Ioc 0 γ1).indicator (nakagamiSnrPDF m γBar)
  let f2 : ℝ → ℝ := (Ioc γ1 γ2).indicator
    (fun γ ↦ (1 / 2 + μ * logisticLoc R - μ * γ) * nakagamiSnrPDF m γBar γ)
  have hint1 : IntegrableOn f1 (Ioi (0 : ℝ)) :=
    (integrable_nakagamiSnrPDF hm hγBar).integrableOn.indicator measurableSet_Ioc
  have hconst_Ioc : IntegrableOn
      (fun γ ↦ (1 / 2 + μ * logisticLoc R) * nakagamiSnrPDF m γBar γ) (Ioc γ1 γ2) :=
    (integrable_nakagamiSnrPDF hm hγBar).integrableOn.const_mul _
  have hlin_Ioc : IntegrableOn (fun γ ↦ γ * nakagamiSnrPDF m γBar γ) (Ioc γ1 γ2) :=
    integrableOn_mul_nakagamiSnrPDF_Ioc hm hγBar hγ1_nonneg
  have hint2 : IntegrableOn f2 (Ioi (0 : ℝ)) := by
    have hdiff : IntegrableOn
        (fun γ ↦ (1 / 2 + μ * logisticLoc R - μ * γ) * nakagamiSnrPDF m γBar γ) (Ioc γ1 γ2) := by
      refine IntegrableOn.congr_fun (hconst_Ioc.sub (hlin_Ioc.const_mul μ))
        (fun γ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
    rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet, inter_comm,
      Ioi_inter_Ioc_of_le hγ1_nonneg]
    exact hdiff
  have hae : (fun γ ↦ condPerLinear N R γ * nakagamiSnrPDF m γBar γ) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] fun γ ↦ f1 γ + f2 γ := by
    have hnull : volume ({γ1, γ2} : Set ℝ) = 0 := by
      rw [← singleton_union]
      exact measure_union_null (measure_singleton γ1) (measure_singleton γ2)
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    refine ae_iff.mpr (measure_mono_null (fun γ hγ ↦ ?_) hnull)
    simp only [Set.mem_ofPred_eq, not_forall] at hγ
    obtain ⟨hγ_pos, hneq⟩ := hγ
    by_contra hnot_mem
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot_mem
    obtain ⟨hne1, hne2⟩ := hnot_mem
    apply hneq
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · have hlt_a : γ < logisticLoc R - (2 * μ)⁻¹ := by
        rcases lt_max_iff.mp hlt1 with hlt0 | hlt_a
        · exact absurd (mem_Ioi.mp hγ_pos) (not_lt.mpr hlt0.le)
        · exact hlt_a
      have hm1 : γ ∈ Ioc 0 γ1 := ⟨hγ_pos, hlt1.le⟩
      have hm2 : γ ∉ Ioc γ1 γ2 := fun h ↦ absurd h.1 (not_lt.mpr hlt1.le)
      dsimp only [f1, f2]
      rw [condPerLinear_def, ite_eq_left hlt_a, indicator_of_mem hm1, indicator_of_notMem hm2,
        one_mul, add_zero]
    · have hm1 : γ ∉ Ioc 0 γ1 := fun h ↦ absurd h.2 (not_le.mpr hgt1)
      have hnlt_a : ¬ (γ < logisticLoc R - (2 * μ)⁻¹) :=
        not_lt_of_gt ((le_max_right (0 : ℝ) _).trans_lt hgt1)
      rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · have hm2 : γ ∈ Ioc γ1 γ2 := ⟨hgt1, hlt2.le⟩
        dsimp only [f1, f2]
        rw [condPerLinear_def, ite_eq_right hnlt_a, ite_eq_left hlt2.le, indicator_of_notMem hm1,
          indicator_of_mem hm2, zero_add]
        ring
      · have hm2 : γ ∉ Ioc γ1 γ2 := fun h ↦ absurd h.2 (not_le.mpr hgt2)
        dsimp only [f1, f2]
        rw [condPerLinear_def, ite_eq_right hnlt_a, ite_eq_right (not_le.mpr hgt2),
          indicator_of_notMem hm1, indicator_of_notMem hm2, zero_mul, add_zero]
  rw [avgPer_def,
    setIntegral_congr_ae measurableSet_Ioi (ae_restrict_iff' measurableSet_Ioi |>.mp hae),
    integral_add hint1 hint2]
  have hi1 : ∫ γ in Ioi (0 : ℝ), f1 γ = TauCeti.regularizedGamma m (s * γ1) := by
    dsimp only [f1]
    rw [setIntegral_indicator measurableSet_Ioc, Ioi_inter_Ioc_of_le le_rfl,
      setIntegral_Ioc_nakagamiSnrPDF hm hγBar le_rfl hγ1_nonneg, mul_zero,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right m le_rfl, sub_zero]
  have hi2 : ∫ γ in Ioi (0 : ℝ), f2 γ =
      (1 / 2 + μ * logisticLoc R) *
        (TauCeti.regularizedGamma m (s * γ2) - TauCeti.regularizedGamma m (s * γ1)) -
      μ * γBar *
        (TauCeti.regularizedGamma (m + 1) (s * γ2) -
          TauCeti.regularizedGamma (m + 1) (s * γ1)) := by
    dsimp only [f2]
    rw [setIntegral_indicator measurableSet_Ioc, Ioi_inter_Ioc_of_le hγ1_nonneg]
    have hsplit :
        ∫ γ in Ioc γ1 γ2, (1 / 2 + μ * logisticLoc R - μ * γ) * nakagamiSnrPDF m γBar γ =
        (∫ γ in Ioc γ1 γ2, (1 / 2 + μ * logisticLoc R) * nakagamiSnrPDF m γBar γ) -
          ∫ γ in Ioc γ1 γ2, μ * (γ * nakagamiSnrPDF m γBar γ) := by
      rw [← integral_sub hconst_Ioc (hlin_Ioc.const_mul μ)]
      refine setIntegral_congr_fun measurableSet_Ioc fun γ _ ↦ ?_
      ring
    rw [hsplit, integral_const_mul, integral_const_mul,
      setIntegral_Ioc_nakagamiSnrPDF hm hγBar hγ1_nonneg hγ1_le_γ2,
      setIntegral_Ioc_mul_nakagamiSnrPDF hm hγBar hγ1_nonneg hγ1_le_γ2]
    ring
  rw [hi1, hi2]
  ring

/-! ### Chiani--Dardari--Simon (CDS) exponential-sum Q-approximation -/

/-- Chiani--Dardari--Simon (CDS) two-exponential approximation to the Gaussian Q-function:
`Q_CDS(x) = (1 / 12) * exp(-x^2 / 2) + (1 / 4) * exp(-2 * x^2 / 3)`. -/
def condPerCDS (x : ℝ) : ℝ :=
  (1 / 12) * Real.exp (-x ^ 2 / 2) + (1 / 4) * Real.exp (-2 * x ^ 2 / 3)

/-- Unfolding lemma for `condPerCDS`. -/
theorem condPerCDS_def (x : ℝ) :
    condPerCDS x = (1 / 12) * Real.exp (-x ^ 2 / 2) + (1 / 4) * Real.exp (-2 * x ^ 2 / 3) := by
  rfl

/-- `condPerCDS x` is strictly positive everywhere. -/
theorem condPerCDS_pos (x : ℝ) : 0 < condPerCDS x := by
  rw [condPerCDS_def]
  positivity

/-- `condPerCDS x` is strictly less than `1` everywhere. -/
theorem condPerCDS_lt_one (x : ℝ) : condPerCDS x < 1 := by
  rw [condPerCDS_def]
  have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have h2 : Real.exp (-2 * x ^ 2 / 3) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  linarith

/-- At `x = 0`, `condPerCDS 0 = 1 / 3` (whereas `Q(0) = 1 / 2`). -/
@[simp]
theorem condPerCDS_zero : condPerCDS 0 = 1 / 3 := by
  rw [condPerCDS_def]
  norm_num

/-- At `x = 0`, the CDS exponential-sum approximation `condPerCDS 0 = 1 / 3` does not match
`gaussianQ 0 = 1 / 2`. -/
theorem condPerCDS_zero_ne_gaussianQ_zero :
    condPerCDS 0 ≠ ProbabilityTheory.gaussianQ 0 := by
  rw [condPerCDS_zero, ProbabilityTheory.gaussianQ_zero]
  norm_num

private lemma integrableOn_exp_neg_mul_nakagamiSnrPDF {m γBar c : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (hc : 0 ≤ c) :
    IntegrableOn (fun γ : ℝ ↦ Real.exp (-(c * γ)) * nakagamiSnrPDF m γBar γ) (Ioi (0 : ℝ)) := by
  refine integrableOn_mul_nakagamiSnrPDF_of_bdd (M := 1) hm hγBar (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
  have hnonneg : 0 ≤ c * γ := mul_nonneg hc (mem_Ioi.mp hγ).le
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  linarith

private lemma integral_Ioi_exp_neg_mul_nakagamiSnrPDF {m γBar c : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (hc : 0 ≤ c) :
    ∫ γ in Ioi (0 : ℝ), Real.exp (-(c * γ)) * nakagamiSnrPDF m γBar γ =
      (m / (m + c * γBar)) ^ m := by
  have hs : 0 < m / γBar := div_pos hm hγBar
  have hsc : 0 < m / γBar + c := by linarith
  have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
  have hcongr : ∫ γ in Ioi (0 : ℝ), Real.exp (-(c * γ)) * nakagamiSnrPDF m γBar γ =
      ((m / γBar) ^ m / Real.Gamma m) *
        ∫ γ in Ioi (0 : ℝ), γ ^ (m - 1) * Real.exp (-((m / γBar + c) * γ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ hγ ↦ ?_
    rw [nakagamiSnrPDF_def, ProbabilityTheory.gammaPDFReal, ite_eq_left (mem_Ioi.mp hγ).le]
    have hexp : Real.exp (-((m / γBar + c) * γ)) =
        Real.exp (-(c * γ)) * Real.exp (-(m / γBar * γ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hm hsc]
  calc
    (m / γBar) ^ m / Real.Gamma m * ((1 / (m / γBar + c)) ^ m * Real.Gamma m)
      = (m / γBar) ^ m / (m / γBar + c) ^ m := by
          rw [one_div, Real.inv_rpow hsc.le]
          field_simp
    _ = ((m / γBar) / (m / γBar + c)) ^ m := (Real.div_rpow hs.le hsc.le m).symm
    _ = (m / (m + c * γBar)) ^ m := by
          congr 1
          field_simp

/-- **Closed-Form CDS Average for Classical Linear-Argument SNR (`x = √(k * γ)`):**
For the classical argument `x(γ) = √(k * γ)` (`k > 0`), `condPerCDS (√(k * γ))` is purely
exponential in `γ` on `[0, ∞)` and averages in closed form over Nakagami-`m` fading to
`(1 / 12) * (m / (m + k * γBar / 2)) ^ m + (1 / 4) * (m / (m + 2 * k * γBar / 3)) ^ m`. -/
theorem avgPerCDS_classical_eq {m γBar k : ℝ} (hm : 0 < m) (hγBar : 0 < γBar) (hk : 0 < k) :
    avgPer (fun γ ↦ condPerCDS (√(k * γ))) m γBar =
      (1 / 12) * (m / (m + k * γBar / 2)) ^ m +
        (1 / 4) * (m / (m + 2 * k * γBar / 3)) ^ m := by
  have hint1 : IntegrableOn (fun γ : ℝ ↦
      (1 / 12) * (Real.exp (-(k / 2 * γ)) * nakagamiSnrPDF m γBar γ)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_mul_nakagamiSnrPDF hm hγBar (by positivity)).const_mul _
  have hint2 : IntegrableOn (fun γ : ℝ ↦
      (1 / 4) * (Real.exp (-(2 * k / 3 * γ)) * nakagamiSnrPDF m γBar γ)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_mul_nakagamiSnrPDF hm hγBar (by positivity)).const_mul _
  have hcongr : ∫ γ in Ioi (0 : ℝ), condPerCDS (√(k * γ)) * nakagamiSnrPDF m γBar γ =
      (∫ γ in Ioi (0 : ℝ), (1 / 12) * (Real.exp (-(k / 2 * γ)) * nakagamiSnrPDF m γBar γ)) +
        ∫ γ in Ioi (0 : ℝ), (1 / 4) * (Real.exp (-(2 * k / 3 * γ)) * nakagamiSnrPDF m γBar γ) := by
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ hγ ↦ ?_
    have hsq : √(k * γ) ^ 2 = k * γ := Real.sq_sqrt (mul_pos hk (mem_Ioi.mp hγ)).le
    rw [condPerCDS_def, hsq]
    have h1 : -(k * γ) / 2 = -(k / 2 * γ) := by ring
    have h2 : -2 * (k * γ) / 3 = -(2 * k / 3 * γ) := by ring
    rw [h1, h2]
    ring
  rw [avgPer_def, hcongr, integral_const_mul, integral_const_mul,
    integral_Ioi_exp_neg_mul_nakagamiSnrPDF hm hγBar (by positivity),
    integral_Ioi_exp_neg_mul_nakagamiSnrPDF hm hγBar (by positivity)]
  congr 2 <;> ring_nf

/-! ### Concrete intended-domain non-vacuity and multi-regime witnesses -/

/-- Non-vacuity and closed-form agreement witness at sub-Rayleigh fading `m = 0.7 = 7 / 10`,
blocklength `N = 128`, rate `R = 1`, and average SNR `γBar = 10` (`10 dB`). -/
theorem witness_subRayleigh_nonempty :
    0 < avgPerLogisticClosed (7 / 10) 10 (logisticLoc 1) (logisticScale 1 128) ∧
      avgPerLogisticClosed (7 / 10) 10 (logisticLoc 1) (logisticScale 1 128) ≤ 1 := by
  have hb := logisticScale_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 128)
  exact ⟨avgPerLogisticClosed_pos (by norm_num) (by norm_num) hb _,
    avgPerLogisticClosed_le_one (by norm_num) (by norm_num) hb _⟩

/-- Non-vacuity and closed-form agreement witness at Nakagami (`m = 2`) fading for `N = 128`,
`R = 1`, `γBar = 10`, verifying that the Nakagami-`m` envelope expectation coincides with the
Lerch closed form. -/
theorem witness_nakagami_envelope_closed :
    (∫ h, condPerLogistic (logisticLoc 1) (logisticScale 1 128) (h ^ 2)
        ∂(TauCeti.Probability.nakagamiMeasure 2 10)) =
      avgPerLogisticClosed 2 10 (logisticLoc 1) (logisticScale 1 128) := by
  have hb := logisticScale_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 128)
  rw [← avgPer_eq_integral_nakagamiMeasure (by norm_num) (by norm_num)
      (continuous_condPerLogistic _ _).measurable,
    avgPerLogistic_eq_closed (by norm_num) (by norm_num) hb _]

/-- Joint intended-domain operating-point witness at `m = 2`, `N = 128`, `R = 1`, and
`γBar = 10` (`10 dB`), verifying simultaneously strict `(0, 1)` closed-form PER bounds and the
pointwise-to-average analytical error bound against the normal-approximation reference. -/
theorem witness_joint_error_baseline_operating_point :
    0 < avgPerLogisticClosed 2 10 (logisticLoc 1) (logisticScale 1 128) ∧
      avgPerLogisticClosed 2 10 (logisticLoc 1) (logisticScale 1 128) < 1 ∧
      |avgPer (condPerNA 128 1) 2 10 -
          avgPerLogisticClosed 2 10 (logisticLoc 1) (logisticScale 1 128)| ≤
        sSup ((fun γ : ℝ ↦ |condPerNA 128 1 γ -
          condPerLogistic (logisticLoc 1) (logisticScale 1 128) γ|) '' Ici 0) := by
  have hb : 0 < logisticScale 1 128 :=
    logisticScale_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 128)
  exact ⟨avgPerLogisticClosed_pos (by norm_num) (by norm_num) hb _,
    avgPerLogisticClosed_lt_one (by norm_num) (by norm_num) hb _,
    abs_avgPerNA_sub_closed_le_sup (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2608_21564
