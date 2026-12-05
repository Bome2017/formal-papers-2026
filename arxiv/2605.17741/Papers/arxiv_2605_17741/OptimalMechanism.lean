module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumin Ma, Daniel Zhuoyu Long, Lijian Lu,
   "From Optimization to Satisficing: Robust Screening under Distributional Ambiguity",
   arXiv:2605.17741, https://arxiv.org/abs/2605.17741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17741/README.md.
-/

public import Papers.arxiv_2605_17741.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Iso-Revenue Constructions, Fragility-Adjusted Revenue, and Optimal Mechanism Core API

Definitions and foundational properties for the iso-revenue Wasserstein functional `isoRevDist`,
worst-case iso-revenue distribution `isoRevMeasure`, robust monopoly posted revenue
`roMaxPostedRev` / `piROPP`, fragility-adjusted objective `fragilityAdjRev` / `minFragilityAdjRev`
(including strict convexity and uniqueness of `piStar`), and the candidate optimal
randomized-pricing mechanism `optimalDirectMech`, formalized under standard Lean axioms.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_17741

/-! ### 1. Truncated iso-revenue CCDF, measure, and Wasserstein distance -/

/-- The iso-revenue Wasserstein functional
$d(\pi) = \int_0^1 (\bar{P}_0(x) - \pi / x)^+ \, dx$. -/
noncomputable def isoRevDist (P₀ : Measure ℝ) (pi : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, max (ccdf P₀ x - pi / x) 0

/-- Definitional unfolding of `isoRevDist`. -/
theorem isoRevDist_def (P₀ : Measure ℝ) (pi : ℝ) :
    isoRevDist P₀ pi = ∫ x in (0 : ℝ)..1, max (ccdf P₀ x - pi / x) 0 := rfl

/-- `ccdf P` is measurable for every measure `P`. -/
theorem measurable_ccdf (P : Measure ℝ) : Measurable (ccdf P) := by
  rw [show ccdf P = fun y ↦ 1 - ProbabilityTheory.cdf P y from funext (ccdf_def P)]
  exact measurable_const.sub (ProbabilityTheory.cdf P).mono.measurable

/-- The iso-revenue integrand `x ↦ max (ccdf P₀ x - pi / x) 0` is interval integrable on
`[0, 1]` whenever `0 ≤ pi`. -/
theorem intervalIntegrable_isoRevIntegrand (P₀ : Measure ℝ) {pi : ℝ} (hpi : 0 ≤ pi) :
    IntervalIntegrable (fun x ↦ max (ccdf P₀ x - pi / x) 0) volume (0 : ℝ) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
  · exact ((measurable_ccdf P₀).sub (measurable_const.div measurable_id)).max measurable_const
      |>.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [ccdf_le_one P₀ x, div_nonneg hpi hx.1.le]) zero_le_one

/-- `isoRevDist P₀ pi` is nonnegative. -/
theorem isoRevDist_nonneg (P₀ : Measure ℝ) (pi : ℝ) : 0 ≤ isoRevDist P₀ pi :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ le_max_right _ _

/-- At `pi = 0`, `isoRevDist P₀ 0 = distMean P₀` whenever `IsUnitDist P₀`. -/
theorem isoRevDist_zero {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) :
    isoRevDist P₀ 0 = distMean P₀ := by
  rw [isoRevDist, distMean_eq_integral_ccdf hP₀]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [zero_div, sub_zero, max_eq_left (ccdf_nonneg P₀ x)]

/-- `isoRevDist P₀ pi ≤ 1` for `0 ≤ pi`. -/
theorem isoRevDist_le_one (P₀ : Measure ℝ) {pi : ℝ} (hpi : 0 ≤ pi) :
    isoRevDist P₀ pi ≤ 1 := by
  rw [isoRevDist]
  refine (intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_isoRevIntegrand P₀ hpi) (intervalIntegrable_const (c := (1 : ℝ)))
    fun x hx ↦ ?_).trans_eq (by simp)
  exact max_le (by linarith [ccdf_le_one P₀ x, div_nonneg hpi hx.1]) zero_le_one

/-- `isoRevDist P₀` is antitone on `[0, ∞)`. -/
theorem antitoneOn_isoRevDist (P₀ : Measure ℝ) : AntitoneOn (isoRevDist P₀) (Ici (0 : ℝ)) := by
  intro pi₁ hpi₁ pi₂ hpi₂ hle
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_isoRevIntegrand P₀ hpi₂) (intervalIntegrable_isoRevIntegrand P₀ hpi₁)
    fun x hx ↦ ?_
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right hle hx0.le) _) le_rfl

/-- For `0 ≤ pi`, `isoRevDist P₀ pi ≤ distMean P₀` when `IsUnitDist P₀`. -/
theorem isoRevDist_le_distMean {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {pi : ℝ} (hpi : 0 ≤ pi) :
    isoRevDist P₀ pi ≤ distMean P₀ :=
  (antitoneOn_isoRevDist P₀ le_rfl hpi hpi).trans_eq (isoRevDist_zero hP₀)

/-- For `pi ≥ maxPostedRevenue P₀`, `isoRevDist P₀ pi = 0`. -/
theorem isoRevDist_eq_zero_of_maxPostedRevenue_le {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {pi : ℝ} (hpi : maxPostedRevenue P₀ ≤ pi) : isoRevDist P₀ pi = 0 := by
  have := hP₀.isProbabilityMeasure
  rw [isoRevDist, intervalIntegral.integral_of_le zero_le_one]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have h1 : x * ccdf P₀ x ≤ x * leftCcdf P₀ x :=
    mul_le_mul_of_nonneg_left (ccdf_le_leftCcdf P₀ x) hx.1.le
  have h2 : x * leftCcdf P₀ x ≤ pi := (le_maxPostedRevenue P₀ hxIcc).trans hpi
  have h3 : ccdf P₀ x ≤ pi / x := (le_div_iff₀ hx.1).mpr (by linarith)
  simp [max_eq_right (sub_nonpos.mpr h3)]

/-- `isoRevDist P₀` is continuous on `[0, ∞)`. -/
theorem continuousOn_isoRevDist (P₀ : Measure ℝ) : ContinuousOn (isoRevDist P₀) (Ici (0 : ℝ)) := by
  intro pi₀ _
  have heq : isoRevDist P₀ = fun pi ↦ ∫ x in Ioc (0 : ℝ) 1, max (ccdf P₀ x - pi / x) 0 := by
    funext pi; rw [isoRevDist, intervalIntegral.integral_of_le zero_le_one]
  rw [ContinuousWithinAt, heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with pi _
    exact (((measurable_ccdf P₀).sub (measurable_const.div measurable_id)).max
      measurable_const).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with pi hpi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [ccdf_le_one P₀ x, div_nonneg hpi hx.1.le]) zero_le_one
  · exact integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
    exact ((continuous_const.sub (continuous_id.div_const x)).max continuous_const)
      |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Right-continuous CDF of the truncated iso-revenue distribution at level `pi`. -/
noncomputable def isoRevCdfFun (P₀ : Measure ℝ) (pi x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x = 0 then (if 0 < pi then ProbabilityTheory.cdf P₀ 0 else 1)
  else if x < 1 then 1 - min (ccdf P₀ x) (pi / x)
  else 1

private lemma isoRevCdfFun_nonneg (P₀ : Measure ℝ) {pi : ℝ} (x : ℝ) :
    0 ≤ isoRevCdfFun P₀ pi x := by
  unfold isoRevCdfFun
  split_ifs
  · exact le_rfl
  · exact cdf_nonneg P₀ 0
  · exact zero_le_one
  · linarith [min_le_left (ccdf P₀ x) (pi / x), ccdf_le_one P₀ x]
  · exact zero_le_one

private lemma isoRevCdfFun_le_one (P₀ : Measure ℝ) {pi : ℝ} (hpi : 0 ≤ pi) (x : ℝ) :
    isoRevCdfFun P₀ pi x ≤ 1 := by
  unfold isoRevCdfFun
  split_ifs with h0 h0eq _ _
  · exact zero_le_one
  · exact cdf_le_one P₀ 0
  · exact le_rfl
  · have hx0 : 0 < x := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h0eq)
    linarith [le_min (ccdf_nonneg P₀ x) (div_nonneg hpi hx0.le)]
  · exact le_rfl

/-- `isoRevCdfFun P₀ pi` is monotone when `0 ≤ pi`. -/
theorem monotone_isoRevCdfFun (P₀ : Measure ℝ) {pi : ℝ} (hpi : 0 ≤ pi) :
    Monotone (isoRevCdfFun P₀ pi) := by
  intro x y hxy
  rcases lt_or_ge x 0 with hx0 | hx0
  · simp only [isoRevCdfFun, hx0, ↓reduceIte]
    exact isoRevCdfFun_nonneg P₀ y
  · rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · rcases eq_or_lt_of_le hxy with rfl | hy_pos
      · exact le_rfl
      · rcases lt_or_ge y 1 with hy1 | hy1
        · have hxval : isoRevCdfFun P₀ pi 0 = if 0 < pi then ProbabilityTheory.cdf P₀ 0 else 1 := by
            simp [isoRevCdfFun]
          have hyval : isoRevCdfFun P₀ pi y = 1 - min (ccdf P₀ y) (pi / y) := by
            simp [isoRevCdfFun, hy_pos.not_gt, hy_pos.ne', hy1]
          rw [hxval, hyval]
          split_ifs with hpi_pos
          · have hcdf : ProbabilityTheory.cdf P₀ 0 ≤ ProbabilityTheory.cdf P₀ y :=
              (ProbabilityTheory.cdf P₀).mono hy_pos.le
            have hccdf : ccdf P₀ y = 1 - ProbabilityTheory.cdf P₀ y := ccdf_def P₀ y
            linarith [min_le_left (ccdf P₀ y) (pi / y)]
          · have hpi0 : pi = 0 := le_antisymm (not_lt.mp hpi_pos) hpi
            simp [hpi0, min_eq_right (ccdf_nonneg P₀ y)]
        · exact (isoRevCdfFun_le_one P₀ hpi 0).trans_eq
            (by simp [isoRevCdfFun, (zero_lt_one.trans_le hy1).not_gt,
              (zero_lt_one.trans_le hy1).ne', hy1.not_gt])
    · rcases lt_or_ge x 1 with hx1 | hx1
      · rcases lt_or_ge y 1 with hy1 | hy1
        · have hy_pos : 0 < y := hx_pos.trans_le hxy
          have hxval : isoRevCdfFun P₀ pi x = 1 - min (ccdf P₀ x) (pi / x) := by
            simp [isoRevCdfFun, hx_pos.not_gt, hx_pos.ne', hx1]
          have hyval : isoRevCdfFun P₀ pi y = 1 - min (ccdf P₀ y) (pi / y) := by
            simp [isoRevCdfFun, hy_pos.not_gt, hy_pos.ne', hy1]
          rw [hxval, hyval]
          exact sub_le_sub_left (min_le_min (antitone_ccdf P₀ hxy)
            (div_le_div_of_nonneg_left hpi hx_pos hxy)) 1
        · exact (isoRevCdfFun_le_one P₀ hpi x).trans_eq
            (by simp [isoRevCdfFun, (zero_lt_one.trans_le hy1).not_gt,
              (zero_lt_one.trans_le hy1).ne', hy1.not_gt])
      · have hy1 : 1 ≤ y := hx1.trans hxy
        simp [isoRevCdfFun, (zero_lt_one.trans_le hx1).not_gt, (zero_lt_one.trans_le hx1).ne',
          hx1.not_gt, (zero_lt_one.trans_le hy1).not_gt, (zero_lt_one.trans_le hy1).ne',
          hy1.not_gt]

/-- `isoRevCdfFun P₀ pi` is right-continuous everywhere when `0 ≤ pi`. -/
theorem continuousWithinAt_isoRevCdfFun (P₀ : Measure ℝ) {pi : ℝ} (hpi : 0 ≤ pi)
    (x : ℝ) : ContinuousWithinAt (isoRevCdfFun P₀ pi) (Ici x) x := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx_pos
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
      (by simp [isoRevCdfFun, hx0])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx0)] with y hy
    have hy0 : y < 0 := mem_Iio.mp hy
    simp [isoRevCdfFun, hy0]
  · rcases eq_or_lt_of_le hpi with rfl | hpi_pos
    · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_
        (by simp [isoRevCdfFun])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
        with y hy0 hy1
      rcases eq_or_lt_of_le (mem_Ici.mp hy0) with rfl | hy_pos
      · simp [isoRevCdfFun]
      · simp [isoRevCdfFun, hy_pos.not_gt, hy_pos.ne', mem_Iio.mp hy1,
          min_eq_right (ccdf_nonneg P₀ y)]
    · refine ((ProbabilityTheory.cdf P₀).right_continuous 0).congr_of_eventuallyEq ?_
        (by simp [isoRevCdfFun, hpi_pos])
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (lt_min zero_lt_one hpi_pos))] with y hy0 hy_lt
      rcases eq_or_lt_of_le (mem_Ici.mp hy0) with rfl | hy_pos
      · simp [isoRevCdfFun, hpi_pos]
      · have hy_lt' : y < min 1 pi := mem_Iio.mp hy_lt
        have hy1 : y < 1 := hy_lt'.trans_le (min_le_left _ _)
        have hypi : y < pi := hy_lt'.trans_le (min_le_right _ _)
        have hccdf_le : ccdf P₀ y ≤ pi / y :=
          (ccdf_le_one P₀ y).trans ((one_le_div hy_pos).mpr hypi.le)
        simp only [isoRevCdfFun, hy_pos.not_gt, hy_pos.ne', hy1, ↓reduceIte]
        rw [min_eq_left hccdf_le, ccdf_def]
        ring
  · rcases lt_or_ge x 1 with hx1 | hx1
    · have hcont : ContinuousWithinAt (fun y ↦ 1 - min (ccdf P₀ y) (pi / y)) (Ici x) x := by
        simp_rw [ccdf_def]
        exact continuousWithinAt_const.sub
          ((continuousWithinAt_const.sub ((ProbabilityTheory.cdf P₀).right_continuous x)).min
            (continuousWithinAt_const.div continuousWithinAt_id hx_pos.ne'))
      refine hcont.congr_of_eventuallyEq ?_
        (by simp [isoRevCdfFun, hx_pos.not_gt, hx_pos.ne', hx1])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx1)] with y hyx hy1
      have hy_pos : 0 < y := hx_pos.trans_le (mem_Ici.mp hyx)
      simp [isoRevCdfFun, hy_pos.not_gt, hy_pos.ne', mem_Iio.mp hy1]
    · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_
        (by simp [isoRevCdfFun, hx_pos.not_gt, hx_pos.ne', hx1.not_gt])
      filter_upwards [self_mem_nhdsWithin] with y hyx
      have hy1 : 1 ≤ y := hx1.trans (mem_Ici.mp hyx)
      have hy_pos : 0 < y := zero_lt_one.trans_le hy1
      simp [isoRevCdfFun, hy_pos.not_gt, hy_pos.ne', hy1.not_gt]

/-- Stieltjes CDF object for the truncated iso-revenue distribution when `0 ≤ pi`. -/
noncomputable def isoRevStieltjes (P₀ : Measure ℝ) {pi : ℝ} (hpi : 0 ≤ pi) :
    StieltjesFunction ℝ where
  toFun := isoRevCdfFun P₀ pi
  mono' := monotone_isoRevCdfFun P₀ hpi
  right_continuous' := continuousWithinAt_isoRevCdfFun P₀ hpi

/-- The truncated iso-revenue probability distribution $P_\pi$ on `[0, 1]`. -/
noncomputable def isoRevMeasure (P₀ : Measure ℝ) (pi : ℝ) : Measure ℝ :=
  if h : 0 ≤ pi then (isoRevStieltjes P₀ h).measure else Measure.dirac 0

private lemma isoRevMeasure_eq {P₀ : Measure ℝ} {pi : ℝ} (hpi : 0 ≤ pi) :
    isoRevMeasure P₀ pi = (isoRevStieltjes P₀ hpi).measure := by simp [isoRevMeasure, hpi]

private lemma isoRevStieltjes_bot (P₀ : Measure ℝ) {pi : ℝ} (hpi : 0 ≤ pi) :
    Tendsto (isoRevStieltjes P₀ hpi) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [Iio_mem_atBot (0 : ℝ)] with x hx
    have hx0 : x < 0 := mem_Iio.mp hx
    simp [isoRevStieltjes, isoRevCdfFun, hx0])

private lemma isoRevStieltjes_top (P₀ : Measure ℝ) {pi : ℝ} (hpi : 0 ≤ pi) :
    Tendsto (isoRevStieltjes P₀ hpi) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
    have hx1 : 1 ≤ x := mem_Ici.mp hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    simp [isoRevStieltjes, isoRevCdfFun, hx0.not_gt, hx0.ne', hx1.not_gt])

/-- For any `P₀` and `0 ≤ pi`, `isoRevMeasure P₀ pi` is supported on `[0, 1]`. -/
theorem isUnitDist_isoRevMeasure (P₀ : Measure ℝ) {pi : ℝ} (hpi : 0 ≤ pi) :
    IsUnitDist (isoRevMeasure P₀ pi) := by
  let F := isoRevStieltjes P₀ hpi
  have hbot := isoRevStieltjes_bot P₀ hpi
  have htop := isoRevStieltjes_top P₀ hpi
  have hprob : IsProbabilityMeasure F.measure := F.isProbabilityMeasure hbot htop
  have hIio : F.measure (Iio 0) = 0 := by
    have hleft : Function.leftLim F 0 = 0 := leftLim_eq_of_tendsto (tendsto_const_nhds.congr'
      (by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : x < 0 := mem_Iio.mp hx
        simp [F, isoRevStieltjes, isoRevCdfFun, hx0]))
    rw [StieltjesFunction.measure_Iio F hbot 0, hleft, sub_zero, ENNReal.ofReal_zero]
  have hIoi : F.measure (Ioi 1) = 0 := by
    have hF1 : F 1 = 1 := by simp [F, isoRevStieltjes, isoRevCdfFun]
    rw [StieltjesFunction.measure_Ioi F htop 1, hF1, sub_self, ENNReal.ofReal_zero]
  rw [isoRevMeasure_eq hpi]
  exact ⟨hprob, measure_mono_null
    (fun x hx ↦ by rwa [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx)
    (measure_union_null hIio hIoi)⟩

/-- CDF of `isoRevMeasure P₀ pi` matches `isoRevCdfFun P₀ pi` everywhere. -/
theorem cdf_isoRevMeasure (P₀ : Measure ℝ) {pi : ℝ} (hpi : 0 ≤ pi) (x : ℝ) :
    ProbabilityTheory.cdf (isoRevMeasure P₀ pi) x = isoRevCdfFun P₀ pi x := by
  let F := isoRevStieltjes P₀ hpi
  have hbot := isoRevStieltjes_bot P₀ hpi
  have htop := isoRevStieltjes_top P₀ hpi
  have hprob : IsProbabilityMeasure F.measure := F.isProbabilityMeasure hbot htop
  rw [isoRevMeasure_eq hpi, cdf_eq_real, measureReal_def,
    StieltjesFunction.measure_Iic F hbot x, sub_zero]
  change (ENNReal.ofReal (isoRevCdfFun P₀ pi x)).toReal = isoRevCdfFun P₀ pi x
  exact ENNReal.toReal_ofReal (isoRevCdfFun_nonneg P₀ x)

/-- On `(0, 1)`, `ccdf (isoRevMeasure P₀ pi) x = min (ccdf P₀ x) (pi / x)`. -/
theorem ccdf_isoRevMeasure (P₀ : Measure ℝ) {pi : ℝ} (hpi : 0 ≤ pi) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    ccdf (isoRevMeasure P₀ pi) x = min (ccdf P₀ x) (pi / x) := by
  rw [ccdf_def, cdf_isoRevMeasure P₀ hpi x]
  simp [isoRevCdfFun, hx.1.not_gt, hx.1.ne', hx.2]

/-- On `(0, 1]`, `leftCcdf (isoRevMeasure P₀ pi) x = min (leftCcdf P₀ x) (pi / x)`. -/
theorem leftCcdf_isoRevMeasure (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {pi : ℝ} (hpi : 0 ≤ pi)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    leftCcdf (isoRevMeasure P₀ pi) x = min (leftCcdf P₀ x) (pi / x) := by
  have := (isUnitDist_isoRevMeasure P₀ hpi).isProbabilityMeasure
  have htend : Tendsto (ccdf (isoRevMeasure P₀ pi)) (𝓝[<] x)
      (𝓝 (min (leftCcdf P₀ x) (pi / x))) := by
    have hlim : Tendsto (fun y ↦ min (ccdf P₀ y) (pi / y)) (𝓝[<] x)
        (𝓝 (min (leftCcdf P₀ x) (pi / x))) :=
      (tendsto_ccdf_nhdsLT P₀ x).min
        (tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) hx.1.ne')
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds hx.1)] with y hy_lt hy_pos
    exact (ccdf_isoRevMeasure P₀ hpi ⟨hy_pos, (mem_Iio.mp hy_lt).trans_le hx.2⟩).symm
  exact tendsto_nhds_unique (tendsto_ccdf_nhdsLT (isoRevMeasure P₀ pi) x) htend

/-- Posted-price revenue of `isoRevMeasure P₀ pi` on `[0, 1]` equals
`min (postedRevenue P₀ x) pi`. -/
theorem postedRevenue_isoRevMeasure (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {pi : ℝ}
    (hpi : 0 ≤ pi) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    postedRevenue (isoRevMeasure P₀ pi) x = min (postedRevenue P₀ x) pi := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp [postedRevenue_def, hpi]
  · rw [postedRevenue_def, postedRevenue_def, leftCcdf_isoRevMeasure P₀ hpi ⟨hx_pos, hx.2⟩,
      mul_min_of_nonneg _ _ hx_pos.le, mul_div_cancel₀ _ hx_pos.ne']

/-- Maximum posted-price revenue of `isoRevMeasure P₀ pi` is at most `pi`. -/
theorem maxPostedRevenue_isoRevMeasure_le (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {pi : ℝ}
    (hpi : 0 ≤ pi) : maxPostedRevenue (isoRevMeasure P₀ pi) ≤ pi := by
  have := (isUnitDist_isoRevMeasure P₀ hpi).isProbabilityMeasure
  refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [postedRevenue_isoRevMeasure P₀ hpi hx]
  exact min_le_right _ _

/-- For `0 ≤ pi ≤ maxPostedRevenue P₀`, `maxPostedRevenue (isoRevMeasure P₀ pi) = pi`. -/
theorem maxPostedRevenue_isoRevMeasure (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] {pi : ℝ}
    (hpi0 : 0 ≤ pi) (hpi1 : pi ≤ maxPostedRevenue P₀) :
    maxPostedRevenue (isoRevMeasure P₀ pi) = pi := by
  have := (isUnitDist_isoRevMeasure P₀ hpi0).isProbabilityMeasure
  refine le_antisymm (maxPostedRevenue_isoRevMeasure_le P₀ hpi0) ?_
  obtain ⟨x₀, hx₀, hmax⟩ := exists_isGreatest_postedRevenue P₀
  have hx₀_eq : postedRevenue P₀ x₀ = maxPostedRevenue P₀ := hmax.csSup_eq.symm
  have hpi_le_rev : postedRevenue (isoRevMeasure P₀ pi) x₀ = pi := by
    rw [postedRevenue_isoRevMeasure P₀ hpi0 hx₀, hx₀_eq, min_eq_right hpi1]
  have hle := le_maxPostedRevenue (isoRevMeasure P₀ pi) hx₀
  linarith

/-- Exact Wasserstein distance between `isoRevMeasure P₀ pi` and `P₀`:
`wassersteinDist (isoRevMeasure P₀ pi) P₀ = isoRevDist P₀ pi` for all `0 ≤ pi`. -/
theorem wassersteinDist_isoRevMeasure (P₀ : Measure ℝ) {pi : ℝ} (hpi : 0 ≤ pi) :
    wassersteinDist (isoRevMeasure P₀ pi) P₀ = isoRevDist P₀ pi := by
  rw [wassersteinDist_def, isoRevDist]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  have hIoo : (Ioo (0 : ℝ) 1) =ᵐ[volume] (Ioc (0 : ℝ) 1) := Ioo_ae_eq_Ioc
  rw [← Measure.restrict_congr_set hIoo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [ccdf_isoRevMeasure P₀ hpi hx]
  have hmin_le : min (ccdf P₀ x) (pi / x) ≤ ccdf P₀ x := min_le_left _ _
  rw [abs_of_nonpos (sub_nonpos.mpr hmin_le), neg_sub]
  rcases le_total (ccdf P₀ x) (pi / x) with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

/-! ### 2. Strict monotonicity of `isoRevDist` and Chen's Lemma (`Lm_chen`) -/

/-- On `[0, maxPostedRevenue P₀]`, `isoRevDist P₀` is strictly decreasing. -/
theorem strictAntiOn_isoRevDist {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) :
    StrictAntiOn (isoRevDist P₀) (Icc (0 : ℝ) (maxPostedRevenue P₀)) := by
  have := hP₀.isProbabilityMeasure
  intro pi₁ h1 pi₂ h2 hlt
  obtain ⟨x₀, hx₀, hmax⟩ := exists_isGreatest_postedRevenue P₀
  have hx₀_eq : postedRevenue P₀ x₀ = maxPostedRevenue P₀ := hmax.csSup_eq.symm
  have hx₀_pos : 0 < x₀ := by
    by_contra hx0
    have hx0_eq0 : x₀ = 0 := le_antisymm (not_lt.mp hx0) hx₀.1
    have hrev0 : maxPostedRevenue P₀ = 0 := by
      rw [← hx₀_eq, postedRevenue_def, hx0_eq0, zero_mul]
    linarith [h1.1, h2.2, hlt]
  have hpi₂_pos : 0 < pi₂ := h1.1.trans_lt hlt
  let a : ℝ := (pi₁ / pi₂) * x₀
  have ha_nonneg : 0 ≤ a := mul_nonneg (div_nonneg h1.1 hpi₂_pos.le) hx₀_pos.le
  have ha_lt : a < x₀ := mul_lt_of_lt_one_left hx₀_pos ((div_lt_one hpi₂_pos).mpr hlt)
  let m : ℝ := (a + x₀) / 2
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hm_lt : m < x₀ := by dsimp only [m]; linarith
  let c : ℝ := min (pi₂ - pi₁) (pi₂ / x₀ - pi₁ / m)
  have hc_pos : 0 < c := by
    refine lt_min (sub_pos.mpr hlt) (sub_pos.mpr ?_)
    have hpi1_mul : pi₁ * x₀ < pi₂ * m := by
      have hm_eq : m * pi₂ = (pi₁ * x₀ + pi₂ * x₀) / 2 := by
        dsimp only [m, a]; field_simp [hpi₂_pos.ne']
      linarith [mul_lt_mul_of_pos_right hlt hx₀_pos]
    exact (div_lt_div_iff₀ hm_pos hx₀_pos).mpr hpi1_mul
  have hpi2_rev : pi₂ / x₀ ≤ leftCcdf P₀ x₀ := by
    refine (div_le_iff₀ hx₀_pos).mpr ?_
    rw [mul_comm, ← postedRevenue_def, hx₀_eq]; exact h2.2
  let f : ℝ → ℝ := fun x ↦ max (ccdf P₀ x - pi₁ / x) 0 - max (ccdf P₀ x - pi₂ / x) 0
  have hf_int : IntegrableOn f (Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_isoRevIntegrand P₀ h1.1)).sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_isoRevIntegrand P₀ (h1.1.trans hlt.le)))
  have hf_nonneg : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ f x := fun x hx ↦
    sub_nonneg.mpr (max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right hlt.le hx.1.le) _)
      le_rfl)
  have hf_sub : ∀ x ∈ Ioo m x₀, c ≤ f x := by
    intro x hx
    have hccdf_lo : pi₂ / x₀ ≤ ccdf P₀ x := hpi2_rev.trans (by
      rw [leftCcdf_def, ccdf_eq_measureReal_Ioi]
      exact measureReal_mono (Ici_subset_Ioi.mpr hx.2))
    have hx_le1 : x ≤ 1 := hx.2.le.trans hx₀.2
    have hpi1_le : pi₁ / x ≤ pi₁ / m := div_le_div_of_nonneg_left h1.1 hm_pos hx.1.le
    have hpi1_lt_ccdf : pi₁ / x ≤ ccdf P₀ x :=
      hpi1_le.trans (le_trans (sub_pos.mp (hc_pos.trans_le (min_le_right _ _))).le hccdf_lo)
    dsimp only [f]
    rw [max_eq_left (sub_nonneg.mpr hpi1_lt_ccdf)]
    rcases le_total (pi₂ / x) (ccdf P₀ x) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      have hdiv_ge : pi₂ - pi₁ ≤ (pi₂ - pi₁) / x :=
        (le_div_iff₀ (hm_pos.trans hx.1)).mpr
          (mul_le_of_le_one_right (sub_nonneg.mpr hlt.le) hx_le1)
      have hfx : (pi₂ - pi₁) / x = (ccdf P₀ x - pi₁ / x) - (ccdf P₀ x - pi₂ / x) := by ring
      exact (min_le_left _ _).trans (hdiv_ge.trans_eq hfx)
    · rw [max_eq_right (sub_nonpos.mpr h), sub_zero]
      exact (min_le_right _ _).trans (by linarith)
  have hf_ge_ind : ∀ x ∈ Ioc (0 : ℝ) 1, (Ioo m x₀).indicator (fun _ ↦ c) x ≤ f x := by
    intro x hx
    by_cases hx_mem : x ∈ Ioo m x₀
    · rw [Set.indicator_of_mem hx_mem]; exact hf_sub x hx_mem
    · rw [Set.indicator_of_notMem hx_mem]; exact hf_nonneg x hx
  have hind_int : IntegrableOn ((Ioo m x₀).indicator (fun _ ↦ c)) (Ioc 0 1) volume :=
    (integrableOn_const (C := c) (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioo
  have hmono_int : ∫ x in Ioc (0 : ℝ) 1, (Ioo m x₀).indicator (fun _ ↦ c) x ≤
      ∫ x in Ioc (0 : ℝ) 1, f x :=
    setIntegral_mono_on hind_int hf_int measurableSet_Ioc hf_ge_ind
  have hind_pos : 0 < ∫ x in Ioc (0 : ℝ) 1, (Ioo m x₀).indicator (fun _ ↦ c) x := by
    rw [MeasureTheory.integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo]
    have hsub : Ioo m x₀ ∩ Ioc 0 1 = Ioo m x₀ := inter_eq_left.mpr fun x hx ↦
      ⟨hm_pos.trans hx.1, hx.2.le.trans hx₀.2⟩
    rw [hsub, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
      max_eq_left (sub_nonneg.mpr hm_lt.le)]
    exact mul_pos (sub_pos.mpr hm_lt) hc_pos
  have hdiff_pos : 0 < isoRevDist P₀ pi₁ - isoRevDist P₀ pi₂ := by
    rw [isoRevDist, isoRevDist, ← intervalIntegral.integral_sub
      (intervalIntegrable_isoRevIntegrand P₀ h1.1)
      (intervalIntegrable_isoRevIntegrand P₀ (h1.1.trans hlt.le)),
      intervalIntegral.integral_of_le zero_le_one]
    exact hind_pos.trans_le hmono_int
  linarith

/-- Lower bound for Chen's minimax monopoly pricing lemma: for any `P ∈ unitDistSet` and `pi ≥ 0`,
if `maxPostedRevenue P ≤ pi`, then `isoRevDist P₀ pi ≤ wassersteinDist P P₀`. -/
theorem isoRevDist_le_wassersteinDist_of_maxPostedRevenue_le {P₀ P : Measure ℝ}
    (hP : IsUnitDist P) {pi : ℝ} (hpi : 0 ≤ pi) (hrev : maxPostedRevenue P ≤ pi) :
    isoRevDist P₀ pi ≤ wassersteinDist P P₀ := by
  have := hP.isProbabilityMeasure
  rw [isoRevDist, wassersteinDist_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_isoRevIntegrand P₀ hpi))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (((antitone_ccdf P).intervalIntegrable.sub (antitone_ccdf P₀).intervalIntegrable).norm))
    measurableSet_Ioc fun x hx ↦ ?_
  have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hccdf_le : ccdf P x ≤ pi / x := (le_div_iff₀ hx.1).mpr (by
    have h1 : x * ccdf P x ≤ x * leftCcdf P x :=
      mul_le_mul_of_nonneg_left (ccdf_le_leftCcdf P x) hx.1.le
    have h2 : x * leftCcdf P x ≤ pi := (le_maxPostedRevenue P hxIcc).trans hrev
    linarith)
  refine max_le ?_ (abs_nonneg _)
  calc
    ccdf P₀ x - pi / x ≤ ccdf P₀ x - ccdf P x := sub_le_sub_left hccdf_le _
    _ ≤ |ccdf P₀ x - ccdf P x| := le_abs_self _
    _ = |ccdf P x - ccdf P₀ x| := abs_sub_comm _ _

/-- Contrapositive of `isoRevDist_le_wassersteinDist_of_maxPostedRevenue_le`:
if `wassersteinDist P P₀ < isoRevDist P₀ pi`, then `pi < maxPostedRevenue P`. -/
theorem lt_maxPostedRevenue_of_wassersteinDist_lt_isoRevDist {P₀ P : Measure ℝ}
    (hP : IsUnitDist P) {pi : ℝ} (hpi : 0 ≤ pi)
    (hdist : wassersteinDist P P₀ < isoRevDist P₀ pi) : pi < maxPostedRevenue P := by
  by_contra hle
  exact hdist.not_ge (isoRevDist_le_wassersteinDist_of_maxPostedRevenue_le hP hpi (not_lt.mp hle))

/-- The minimax posted-price revenue $\Pi_{RO}^{PP}(r)$ on `[0, maxPostedRevenue P₀]`, solving
`isoRevDist P₀ pi = r` for `0 ≤ r < distMean P₀` (and `0` for `r ≥ distMean P₀`). -/
noncomputable def piROPP (P₀ : Measure ℝ) (r : ℝ) : ℝ :=
  if r ≤ 0 then maxPostedRevenue P₀
  else if r < distMean P₀ then
    sSup {pi ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) | r ≤ isoRevDist P₀ pi}
  else 0

/-- Definitional unfolding of `piROPP`. -/
theorem piROPP_def (P₀ : Measure ℝ) (r : ℝ) :
    piROPP P₀ r = if r ≤ 0 then maxPostedRevenue P₀
      else if r < distMean P₀ then
        sSup {pi ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) | r ≤ isoRevDist P₀ pi}
      else 0 := rfl

/-- `piROPP P₀ r ∈ [0, maxPostedRevenue P₀]` whenever `IsUnitDist P₀`. -/
theorem piROPP_mem_Icc {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) (r : ℝ) :
    piROPP P₀ r ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) := by
  have := hP₀.isProbabilityMeasure
  have hmax_nn := maxPostedRevenue_nonneg P₀
  rw [piROPP]
  split_ifs with hr0 hr_mu
  · exact ⟨hmax_nn, le_rfl⟩
  · refine ⟨le_csSup ⟨maxPostedRevenue P₀, fun _ h ↦ h.1.2⟩ ⟨⟨le_rfl, hmax_nn⟩, ?_⟩, ?_⟩
    · rw [isoRevDist_zero hP₀]; exact hr_mu.le
    · exact csSup_le ⟨0, ⟨le_rfl, hmax_nn⟩, by rw [isoRevDist_zero hP₀]; exact hr_mu.le⟩
        fun _ h ↦ h.1.2
  · exact ⟨le_rfl, hmax_nn⟩

/-- For `0 ≤ r ≤ distMean P₀`, `isoRevDist P₀ (piROPP P₀ r) = r` and `piROPP P₀ r` is the unique
solution in `[0, maxPostedRevenue P₀]`. -/
theorem isoRevDist_piROPP_eq {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ distMean P₀) :
    isoRevDist P₀ (piROPP P₀ r) = r := by
  have := hP₀.isProbabilityMeasure
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp only [piROPP, le_rfl, ↓reduceIte]
    exact isoRevDist_eq_zero_of_maxPostedRevenue_le hP₀ le_rfl
  · rcases eq_or_lt_of_le hr1 with rfl | hr_lt
    · simp only [piROPP, hr_pos.not_ge, ↓reduceIte, lt_irrefl]
      exact isoRevDist_zero hP₀
    · have hcont : ContinuousOn (isoRevDist P₀) (Icc (0 : ℝ) (maxPostedRevenue P₀)) :=
        (continuousOn_isoRevDist P₀).mono fun _ h ↦ h.1
      have h0 : isoRevDist P₀ 0 = distMean P₀ := isoRevDist_zero hP₀
      have hmax : isoRevDist P₀ (maxPostedRevenue P₀) = 0 :=
        isoRevDist_eq_zero_of_maxPostedRevenue_le hP₀ le_rfl
      have hivt : r ∈ Icc (isoRevDist P₀ (maxPostedRevenue P₀)) (isoRevDist P₀ 0) :=
        ⟨hmax ▸ hr0, h0 ▸ hr1⟩
      obtain ⟨pi, hpi_mem, hpi_eq⟩ :=
        intermediate_value_Icc' (maxPostedRevenue_nonneg P₀) hcont hivt
      have hpi_eq_sSup :
          pi = sSup {x ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) | r ≤ isoRevDist P₀ x} := by
        refine le_antisymm ?_ ?_
        · exact le_csSup ⟨maxPostedRevenue P₀, fun _ h ↦ h.1.2⟩ ⟨hpi_mem, hpi_eq.ge⟩
        · refine csSup_le ⟨0, ⟨le_rfl, maxPostedRevenue_nonneg P₀⟩, h0 ▸ hr_lt.le⟩ ?_
          rintro x ⟨hx_mem, hx_ge⟩
          by_contra hlt
          have hlt' : pi < x := not_le.mp hlt
          have := strictAntiOn_isoRevDist hP₀ hpi_mem hx_mem hlt'
          linarith
      simpa only [piROPP, hr_pos.not_ge, ↓reduceIte, hr_lt, ← hpi_eq_sSup] using hpi_eq

/-- Uniqueness of the root of `isoRevDist P₀ pi = r` on `[0, maxPostedRevenue P₀]`. -/
theorem eq_piROPP_of_isoRevDist_eq {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {r pi : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ distMean P₀)
    (hpi : pi ∈ Icc (0 : ℝ) (maxPostedRevenue P₀)) (heq : isoRevDist P₀ pi = r) :
    pi = piROPP P₀ r := by
  have hpi0 := piROPP_mem_Icc hP₀ r
  have heq0 := isoRevDist_piROPP_eq hP₀ hr0 hr1
  rcases lt_trichotomy pi (piROPP P₀ r) with hlt | rfl | hgt
  · exact absurd (heq0 ▸ heq ▸ strictAntiOn_isoRevDist hP₀ hpi hpi0 hlt) (lt_irrefl _)
  · rfl
  · exact absurd (heq ▸ heq0 ▸ strictAntiOn_isoRevDist hP₀ hpi0 hpi hgt) (lt_irrefl _)

/-- **Lemma 1 (`Lm_chen`) — Attained minimax monopoly pricing**:
for `0 ≤ r < distMean P₀`, `isoRevMeasure P₀ (piROPP P₀ r)` achieves the exact infimum
`sInf (maxPostedRevenue '' wassersteinBall P₀ r) = piROPP P₀ r`, and in fact for all `0 ≤ r`
the minimax posted-price revenue equals `piROPP P₀ r`. -/
theorem minimaxMonopolyPricing_eq_piROPP {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {r : ℝ} (hr : 0 ≤ r) :
    sInf (maxPostedRevenue '' wassersteinBall P₀ r) = piROPP P₀ r := by
  have := hP₀.isProbabilityMeasure
  rcases le_or_gt r (distMean P₀) with hr_le | hr_gt
  · let Pstar := isoRevMeasure P₀ (piROPP P₀ r)
    have hmem := piROPP_mem_Icc hP₀ r
    have hPstar_ball : Pstar ∈ wassersteinBall P₀ r := by
      refine ⟨isUnitDist_isoRevMeasure P₀ hmem.1, ?_⟩
      rw [wassersteinDist_isoRevMeasure P₀ hmem.1, isoRevDist_piROPP_eq hP₀ hr hr_le]
    have hPstar_rev : maxPostedRevenue Pstar = piROPP P₀ r :=
      maxPostedRevenue_isoRevMeasure P₀ hmem.1 hmem.2
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨Pstar, hPstar_ball, hPstar_rev⟩
      rintro _ ⟨P, hP, rfl⟩; have := hP.1.isProbabilityMeasure; exact maxPostedRevenue_nonneg P
    · refine le_csInf ⟨maxPostedRevenue P₀, P₀, self_mem_wassersteinBall hP₀ hr, rfl⟩ ?_
      rintro _ ⟨P, hP, rfl⟩
      by_contra hlt
      have hlt' : maxPostedRevenue P < piROPP P₀ r := not_le.mp hlt
      have hstrict : r < isoRevDist P₀ (maxPostedRevenue P) := by
        have hP_nn : 0 ≤ maxPostedRevenue P := by
          have := hP.1.isProbabilityMeasure; exact maxPostedRevenue_nonneg P
        have hP_le : maxPostedRevenue P ≤ maxPostedRevenue P₀ := hlt'.le.trans hmem.2
        rw [← isoRevDist_piROPP_eq hP₀ hr hr_le]
        exact strictAntiOn_isoRevDist hP₀ ⟨hP_nn, hP_le⟩ hmem hlt'
      have hwd_ge : isoRevDist P₀ (maxPostedRevenue P) ≤ wassersteinDist P P₀ :=
        isoRevDist_le_wassersteinDist_of_maxPostedRevenue_le hP.1 (by
          have := hP.1.isProbabilityMeasure; exact maxPostedRevenue_nonneg P) le_rfl
      linarith [hP.2]
  · have hpi0 : piROPP P₀ r = 0 := by
      simp [piROPP, (distMean_nonneg hP₀ |>.trans_lt hr_gt).not_ge, hr_gt.not_gt]
    rw [hpi0]
    have hdirac : Measure.dirac (0 : ℝ) ∈ wassersteinBall P₀ r := by
      refine ⟨isUnitDist_dirac ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [wassersteinDist_dirac_zero_left hP₀]
      exact hr_gt.le
    have hdirac_rev : maxPostedRevenue (Measure.dirac (0 : ℝ)) = 0 := by
      refine le_antisymm (csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_)
        (maxPostedRevenue_nonneg _)
      rintro _ ⟨x, hx, rfl⟩
      rw [postedRevenue_def, leftCcdf_def, measureReal_def,
        Measure.dirac_apply' _ measurableSet_Ici]
      by_cases hx0 : (0 : ℝ) ∈ Ici x
      · have hx_eq0 : x = 0 := le_antisymm (mem_Ici.mp hx0) hx.1
        simp [hx_eq0]
      · simp [Set.indicator_of_notMem hx0]
    refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨Measure.dirac 0, hdirac, hdirac_rev⟩)
      (le_csInf ⟨maxPostedRevenue P₀, P₀, self_mem_wassersteinBall hP₀ hr, rfl⟩ ?_)
    · rintro _ ⟨P, hP, rfl⟩; have := hP.1.isProbabilityMeasure; exact maxPostedRevenue_nonneg P
    · rintro _ ⟨P, hP, rfl⟩; have := hP.1.isProbabilityMeasure; exact maxPostedRevenue_nonneg P

/-- Exact attainment of minimax monopoly pricing (`Lm_chen`) by `isoRevMeasure P₀ (piROPP P₀ r)`
for `0 ≤ r ≤ distMean P₀`. -/
theorem isLeast_minimaxMonopolyPricing {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ distMean P₀) :
    IsLeast (maxPostedRevenue '' wassersteinBall P₀ r) (piROPP P₀ r) := by
  have := hP₀.isProbabilityMeasure
  have hmem := piROPP_mem_Icc hP₀ r
  refine ⟨⟨isoRevMeasure P₀ (piROPP P₀ r), ⟨isUnitDist_isoRevMeasure P₀ hmem.1, ?_⟩, ?_⟩, ?_⟩
  · rw [wassersteinDist_isoRevMeasure P₀ hmem.1, isoRevDist_piROPP_eq hP₀ hr0 hr1]
  · exact maxPostedRevenue_isoRevMeasure P₀ hmem.1 hmem.2
  · rw [← minimaxMonopolyPricing_eq_piROPP hP₀ hr0]
    rintro _ h
    exact csInf_le ⟨0, by
      rintro _ ⟨P, hP, rfl⟩; have := hP.1.isProbabilityMeasure; exact maxPostedRevenue_nonneg P⟩ h

/-! ### 3. Fragility-adjusted revenue and strict convexity
(`Lm_pricing`, `Prop_robustpricing`) -/

/-- Fragility-adjusted revenue $\rho(\pi, k) = \pi + k \cdot d(\pi)$. -/
noncomputable def fragilityAdjRev (P₀ : Measure ℝ) (pi k : ℝ) : ℝ :=
  pi + k * isoRevDist P₀ pi

/-- Definitional unfolding of `fragilityAdjRev`. -/
theorem fragilityAdjRev_def (P₀ : Measure ℝ) (pi k : ℝ) :
    fragilityAdjRev P₀ pi k = pi + k * isoRevDist P₀ pi := rfl

/-- Minimum fragility-adjusted revenue
$\rho^*(k) = \min_{\pi \in [0, \Pi_0]} \rho(\pi, k)$. -/
noncomputable def minFragilityAdjRev (P₀ : Measure ℝ) (k : ℝ) : ℝ :=
  sInf ( (fun pi ↦ fragilityAdjRev P₀ pi k) '' Icc (0 : ℝ) (maxPostedRevenue P₀) )

/-- Definitional unfolding of `minFragilityAdjRev`. -/
theorem minFragilityAdjRev_def (P₀ : Measure ℝ) (k : ℝ) :
    minFragilityAdjRev P₀ k =
      sInf ( (fun pi ↦ fragilityAdjRev P₀ pi k) '' Icc (0 : ℝ) (maxPostedRevenue P₀) ) := rfl

/-- `isoRevDist P₀` is strictly convex on `[0, maxPostedRevenue P₀]`. -/
theorem strictConvexOn_isoRevDist {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) :
    StrictConvexOn ℝ (Icc (0 : ℝ) (maxPostedRevenue P₀)) (isoRevDist P₀) := by
  have := hP₀.isProbabilityMeasure
  refine ⟨convex_Icc _ _, fun pi₁ h1 pi₂ h2 hne a b ha hb hab ↦ ?_⟩
  wlog hlt : pi₁ < pi₂ generalizing pi₁ pi₂ a b
  · have hgt : pi₂ < pi₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hthis := this pi₂ h2 pi₁ h1 hne.symm b a hb ha (by linarith) hgt
    simpa only [add_comm, smul_eq_mul] using hthis
  have hcomb : a • pi₁ + b • pi₂ ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) :=
    convex_Icc _ _ h1 h2 ha.le hb.le hab
  have hpi_mid_lt : a * pi₁ + b * pi₂ < pi₂ := by
    have h1lt : a * pi₁ < a * pi₂ := mul_lt_mul_of_pos_left hlt ha
    have hsum_pi2 : a * pi₂ + b * pi₂ = pi₂ := by rw [← add_mul, hab, one_mul]
    linarith
  obtain ⟨x₀, hx₀, hmax⟩ := exists_isGreatest_postedRevenue P₀
  have hx₀_eq : postedRevenue P₀ x₀ = maxPostedRevenue P₀ := hmax.csSup_eq.symm
  have hx₀_pos : 0 < x₀ := by
    by_contra hx0
    have hx0_eq0 : x₀ = 0 := le_antisymm (not_lt.mp hx0) hx₀.1
    have hrev0 : maxPostedRevenue P₀ = 0 := by
      rw [← hx₀_eq, postedRevenue_def, hx0_eq0, zero_mul]
    linarith [h1.1, h2.2, hlt]
  have hpi₂_pos : 0 < pi₂ := h1.1.trans_lt hlt
  let pmid : ℝ := a * pi₁ + b * pi₂
  let Mset : Set ℝ := {x ∈ Ioc (0 : ℝ) 1 | pi₂ ≤ x * leftCcdf P₀ x}
  have hx₀_mem : x₀ ∈ Mset := ⟨⟨hx₀_pos, hx₀.2⟩, by
    rw [← postedRevenue_def, hx₀_eq]; exact h2.2⟩
  have hMset_bdd : BddBelow Mset := ⟨pi₂, fun x hx ↦
    hx.2.trans (mul_le_of_le_one_right hx.1.1.le (leftCcdf_le_one P₀ x))⟩
  let z : ℝ := sInf Mset
  have hz_ge : pi₂ ≤ z := le_csInf ⟨x₀, hx₀_mem⟩ fun x hx ↦
    hx.2.trans (mul_le_of_le_one_right hx.1.1.le (leftCcdf_le_one P₀ x))
  have hz_pos : 0 < z := hpi₂_pos.trans_le hz_ge
  have hz_le1 : z ≤ 1 := (csInf_le hMset_bdd hx₀_mem).trans hx₀.2
  let m₁ : ℝ := (((pmid / pi₂) * z) + z) / 2
  have hm₁_lt_z : m₁ < z := by
    have hpz_lt : (pmid / pi₂) * z < z :=
      mul_lt_of_lt_one_left hz_pos ((div_lt_one hpi₂_pos).mpr hpi_mid_lt)
    dsimp only [m₁]; linarith
  have hm₁_pos : 0 < m₁ := by
    have hpz_nn : 0 ≤ (pmid / pi₂) * z := mul_nonneg (div_nonneg hcomb.1 hpi₂_pos.le) hz_pos.le
    dsimp only [m₁]; linarith
  have hzm_bound : z < (pi₂ / pmid) * m₁ ∨ pmid = 0 := by
    rcases eq_or_lt_of_le hcomb.1 with hp0 | hp_pos
    · right; exact hp0.symm
    · left
      have hmid : (pmid / pi₂) * z < m₁ := by
        have hpz_lt : (pmid / pi₂) * z < z :=
          mul_lt_of_lt_one_left hz_pos ((div_lt_one hpi₂_pos).mpr hpi_mid_lt)
        dsimp only [m₁]; linarith
      have hcancel : (pi₂ / pmid) * ((pmid / pi₂) * z) = z := by
        change 0 < pmid at hp_pos
        rw [← mul_assoc, div_mul_div_cancel₀ (ne_of_gt hp_pos), div_self hpi₂_pos.ne', one_mul]
      rw [← hcancel]
      exact mul_lt_mul_of_pos_left hmid (div_pos hpi₂_pos hp_pos)
  obtain ⟨y, hy_mem, hy_bound⟩ : ∃ y ∈ Mset, (pmid = 0 ∨ y < (pi₂ / pmid) * m₁) := by
    rcases hzm_bound with hlt_z | hp0
    · obtain ⟨y, hy_mem, hy_lt⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀_mem⟩ hlt_z
      exact ⟨y, hy_mem, Or.inr hy_lt⟩
    · exact ⟨x₀, hx₀_mem, Or.inl hp0⟩
  have hzy : z ≤ y := csInf_le hMset_bdd hy_mem
  let lhs : ℝ → ℝ := fun x ↦ max (ccdf P₀ x - pmid / x) 0
  let rhs : ℝ → ℝ := fun x ↦
    a * max (ccdf P₀ x - pi₁ / x) 0 + b * max (ccdf P₀ x - pi₂ / x) 0
  have hlhs_int : IntegrableOn lhs (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_isoRevIntegrand P₀ hcomb.1)
  have hrhs_int : IntegrableOn rhs (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (((intervalIntegrable_isoRevIntegrand P₀ h1.1).const_mul a).add
        ((intervalIntegrable_isoRevIntegrand P₀ h2.1).const_mul b))
  have hpt_le : ∀ x ∈ Ioc (0 : ℝ) 1, lhs x ≤ rhs x := fun x _ ↦ by
    dsimp only [lhs, rhs]
    have heq : ccdf P₀ x - pmid / x =
        a * (ccdf P₀ x - pi₁ / x) + b * (ccdf P₀ x - pi₂ / x) := by
      dsimp only [pmid]
      calc ccdf P₀ x - (a * pi₁ + b * pi₂) / x
        _ = (a + b) * ccdf P₀ x - (a * (pi₁ / x) + b * (pi₂ / x)) := by rw [hab, one_mul]; ring
        _ = a * (ccdf P₀ x - pi₁ / x) + b * (ccdf P₀ x - pi₂ / x) := by ring
    rw [heq]
    exact max_le
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb.le))
      (add_nonneg (mul_nonneg ha.le (le_max_right _ _)) (mul_nonneg hb.le (le_max_right _ _)))
  have hpt_lt : ∀ x ∈ Ioo m₁ z, lhs x < rhs x := by
    intro x hx
    have hx_pos : 0 < x := hm₁_pos.trans hx.1
    have hx_le1 : x ≤ 1 := hx.2.le.trans hz_le1
    have hnot_mem : x ∉ Mset := fun hm ↦ hx.2.not_ge (csInf_le hMset_bdd hm)
    have hlt_pi₂ : x * leftCcdf P₀ x < pi₂ := by
      by_contra hge
      exact hnot_mem ⟨⟨hx_pos, hx_le1⟩, not_lt.mp hge⟩
    have hccdf_lt_pi₂ : ccdf P₀ x < pi₂ / x := (lt_div_iff₀ hx_pos).mpr (by
      have hmul : x * ccdf P₀ x ≤ x * leftCcdf P₀ x :=
        mul_le_mul_of_nonneg_left (ccdf_le_leftCcdf P₀ x) hx_pos.le
      linarith)
    have hccdf_gt_pmid : pmid / x < ccdf P₀ x := by
      have hccdf_ge_y : pi₂ / y ≤ ccdf P₀ x := by
        have h1 : pi₂ / y ≤ leftCcdf P₀ y := (div_le_iff₀ hy_mem.1.1).mpr (by linarith [hy_mem.2])
        have h2 : leftCcdf P₀ y ≤ ccdf P₀ x := by
          rw [leftCcdf_def, ccdf_eq_measureReal_Ioi]
          exact measureReal_mono (Ici_subset_Ioi.mpr (hx.2.trans_le hzy))
        exact h1.trans h2
      rcases hy_bound with hp0 | hy_lt
      · rw [hp0, zero_div]
        exact (div_pos hpi₂_pos hy_mem.1.1).trans_le hccdf_ge_y
      · have hp_pos : 0 < pmid := by
          by_contra hle0
          have hp0 : pmid = 0 := le_antisymm (not_lt.mp hle0) hcomb.1
          rw [hp0, div_zero, zero_mul] at hy_lt
          exact hy_mem.1.1.not_ge hy_lt.le
        have h1 : pmid / x < pmid / m₁ := div_lt_div_of_pos_left hp_pos hm₁_pos hx.1
        have h2 : pmid / m₁ < pi₂ / y := (div_lt_div_iff₀ hm₁_pos hy_mem.1.1).mpr (by
          have := mul_lt_mul_of_pos_left hy_lt hp_pos
          have hcancel : pmid * ((pi₂ / pmid) * m₁) = pi₂ * m₁ := by
            rw [← mul_assoc, mul_div_cancel₀ _ hp_pos.ne']
          linarith)
        exact (h1.trans h2).trans_le hccdf_ge_y
    have hpi1_lt_pmid : pi₁ / x < pmid / x :=
      div_lt_div_of_pos_right (by nlinarith [hlt, ha, hb, hab]) hx_pos
    dsimp only [lhs, rhs]
    rw [max_eq_right (sub_nonpos.mpr hccdf_lt_pi₂.le), mul_zero, add_zero,
      max_eq_left (sub_nonneg.mpr hccdf_gt_pmid.le),
      max_eq_left (sub_nonneg.mpr (hpi1_lt_pmid.le.trans hccdf_gt_pmid.le))]
    have heq_diff :
        a * (ccdf P₀ x - pi₁ / x) - (ccdf P₀ x - pmid / x) = b * (pi₂ / x - ccdf P₀ x) := by
      dsimp only [pmid]
      calc a * (ccdf P₀ x - pi₁ / x) - (ccdf P₀ x - (a * pi₁ + b * pi₂) / x)
        _ = (a - 1) * ccdf P₀ x + b * (pi₂ / x) := by ring
        _ = (-b) * ccdf P₀ x + b * (pi₂ / x) := by rw [show a - 1 = -b by linarith]
        _ = b * (pi₂ / x - ccdf P₀ x) := by ring
    linarith [mul_pos hb (sub_pos.mpr hccdf_lt_pi₂)]
  have hdiff_pos : 0 < ∫ x in Ioc (0 : ℝ) 1, (rhs x - lhs x) := by
    have hsub_int : IntegrableOn (fun x ↦ rhs x - lhs x) (Ioc 0 1) volume := hrhs_int.sub hlhs_int
    have hsub_oo : Ioo m₁ z ⊆ Ioc 0 1 := fun x hx ↦ ⟨hm₁_pos.trans hx.1, hx.2.le.trans hz_le1⟩
    let d : ℝ → ℝ := fun x ↦ rhs x - lhs x
    have hmono_oo : ∫ x in Ioo m₁ z, d x ≤ ∫ x in Ioc (0 : ℝ) 1, d x := by
      refine setIntegral_mono_set hsub_int ?_ (Eventually.of_forall hsub_oo)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact sub_nonneg.mpr (hpt_le x hx)
    have hpos_oo : 0 < ∫ x in Ioo m₁ z, d x := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ (hsub_int.mono_set hsub_oo)]
      · have hsup : Ioo m₁ z ⊆ Function.support d ∩ Ioo m₁ z := fun x hx ↦
          ⟨(sub_pos.mpr (hpt_lt x hx)).ne', hx⟩
        refine lt_of_lt_of_le ?_ (measure_mono hsup)
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hm₁_lt_z)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact (sub_pos.mpr (hpt_lt x hx)).le
    exact hpos_oo.trans_le hmono_oo
  rw [integral_sub hrhs_int hlhs_int,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one] at hdiff_pos
  have hrhs_eq : (∫ x in (0 : ℝ)..1, rhs x) = a • isoRevDist P₀ pi₁ + b • isoRevDist P₀ pi₂ := by
    dsimp only [rhs]
    rw [intervalIntegral.integral_add ((intervalIntegrable_isoRevIntegrand P₀ h1.1).const_mul a)
        ((intervalIntegrable_isoRevIntegrand P₀ h2.1).const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  have hlhs_eq : (∫ x in (0 : ℝ)..1, lhs x) = isoRevDist P₀ (a • pi₁ + b • pi₂) := rfl
  linarith

/-- For any `k > 0`, `pi ↦ fragilityAdjRev P₀ pi k` is strictly convex on
`[0, maxPostedRevenue P₀]`. -/
theorem strictConvexOn_fragilityAdjRev {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {k : ℝ}
    (hk : 0 < k) :
    StrictConvexOn ℝ (Icc (0 : ℝ) (maxPostedRevenue P₀)) (fun pi ↦ fragilityAdjRev P₀ pi k) := by
  refine ⟨convex_Icc _ _, fun pi₁ h1 pi₂ h2 hne a b ha hb hab ↦ ?_⟩
  have hsc := (strictConvexOn_isoRevDist hP₀).2 h1 h2 hne ha hb hab
  simp only [fragilityAdjRev, smul_eq_mul] at hsc ⊢
  nlinarith [mul_lt_mul_of_pos_left hsc hk]

/-- For any `k : ℝ`, `pi ↦ fragilityAdjRev P₀ pi k` is continuous on `[0, ∞)`. -/
theorem continuousOn_fragilityAdjRev (P₀ : Measure ℝ) (k : ℝ) :
    ContinuousOn (fun pi ↦ fragilityAdjRev P₀ pi k) (Ici (0 : ℝ)) :=
  continuousOn_id.add (continuousOn_const.mul (continuousOn_isoRevDist P₀))

/-- Unique minimizer $\pi^*(k) \in [0, \Pi_0]$ of `fragilityAdjRev P₀ · k`. -/
noncomputable def piStar (P₀ : Measure ℝ) (k : ℝ) : ℝ :=
  if h : 0 ≤ maxPostedRevenue P₀ then
    Classical.choose <|
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h)
        ((continuousOn_fragilityAdjRev P₀ k).mono Icc_subset_Ici_self)
  else 0

/-- Definitional unfolding of `piStar`. -/
theorem piStar_def (P₀ : Measure ℝ) (k : ℝ) :
    piStar P₀ k =
      if h : 0 ≤ maxPostedRevenue P₀ then
        Classical.choose <|
          isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h)
            ((continuousOn_fragilityAdjRev P₀ k).mono Icc_subset_Ici_self)
      else 0 := rfl

/-- When `IsUnitDist P₀`, `piStar P₀ k` belongs to `[0, maxPostedRevenue P₀]`. -/
theorem piStar_mem_Icc {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) (k : ℝ) :
    piStar P₀ k ∈ Icc (0 : ℝ) (maxPostedRevenue P₀) := by
  have := hP₀.isProbabilityMeasure
  have hmax := maxPostedRevenue_nonneg P₀
  unfold piStar
  split_ifs
  exact (Classical.choose_spec
    (isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hmax)
      ((continuousOn_fragilityAdjRev P₀ k).mono Icc_subset_Ici_self))).1

/-- `piStar P₀ k` minimizes `fragilityAdjRev P₀ · k` on `[0, maxPostedRevenue P₀]`. -/
theorem isMinOn_piStar {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) (k : ℝ) :
    IsMinOn (fun pi ↦ fragilityAdjRev P₀ pi k) (Icc (0 : ℝ) (maxPostedRevenue P₀))
      (piStar P₀ k) := by
  have := hP₀.isProbabilityMeasure
  have hmax := maxPostedRevenue_nonneg P₀
  unfold piStar
  split_ifs
  exact (Classical.choose_spec
    (isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hmax)
      ((continuousOn_fragilityAdjRev P₀ k).mono Icc_subset_Ici_self))).2

/-- `fragilityAdjRev P₀ (piStar P₀ k) k = minFragilityAdjRev P₀ k`. -/
theorem fragilityAdjRev_piStar {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) (k : ℝ) :
    fragilityAdjRev P₀ (piStar P₀ k) k = minFragilityAdjRev P₀ k := by
  have := hP₀.isProbabilityMeasure
  rw [minFragilityAdjRev]
  refine le_antisymm ?_ ?_
  · refine le_csInf ((nonempty_Icc.mpr (maxPostedRevenue_nonneg P₀)).image _) ?_
    rintro _ ⟨pi, hpi, rfl⟩
    exact isMinOn_piStar hP₀ k hpi
  · have hbdd : BddBelow ((fun pi ↦ fragilityAdjRev P₀ pi k) '' Icc 0 (maxPostedRevenue P₀)) :=
      (isCompact_Icc.image_of_continuousOn
        ((continuousOn_fragilityAdjRev P₀ k).mono Icc_subset_Ici_self)).bddBelow
    exact csInf_le hbdd ⟨piStar P₀ k, piStar_mem_Icc hP₀ k, rfl⟩

/-- **Uniqueness of the minimizer $\pi^*(k)$**: if `pi ∈ [0, maxPostedRevenue P₀]` minimizes
`fragilityAdjRev P₀ · k` for `k > 0`, then `pi = piStar P₀ k`. -/
theorem eq_piStar_of_isMinOn {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) {k pi : ℝ} (hk : 0 < k)
    (hpi : pi ∈ Icc (0 : ℝ) (maxPostedRevenue P₀))
    (hmin : IsMinOn (fun x ↦ fragilityAdjRev P₀ x k) (Icc (0 : ℝ) (maxPostedRevenue P₀)) pi) :
    pi = piStar P₀ k := by
  by_contra hne
  have hpiStar := piStar_mem_Icc hP₀ k
  have hmid_mem : (1 / 2 : ℝ) • pi + (1 / 2 : ℝ) • piStar P₀ k ∈
      Icc (0 : ℝ) (maxPostedRevenue P₀) :=
    convex_Icc _ _ hpi hpiStar (by norm_num) (by norm_num) (by norm_num)
  have hsc := (strictConvexOn_fragilityAdjRev hP₀ hk).2 hpi hpiStar hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hval : fragilityAdjRev P₀ pi k = fragilityAdjRev P₀ (piStar P₀ k) k :=
    le_antisymm (hmin hpiStar) (isMinOn_piStar hP₀ k hpi)
  have hmin_mid := hmin hmid_mem
  change fragilityAdjRev P₀ pi k ≤
      fragilityAdjRev P₀ ((1 / 2 : ℝ) • pi + (1 / 2 : ℝ) • piStar P₀ k) k at hmin_mid
  simp only [smul_eq_mul] at hsc hmin_mid
  linarith

end Papers.arxiv_2605_17741
