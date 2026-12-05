module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satya N. Majumdar, Sanjib Sabhapandit,
   Gregory Schehr, "Emergence of Correlations Between Records and Maximum in Random Time
   Series", arXiv:2610.23217 (v1), https://arxiv.org/abs/2610.23217. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23217.Defs
public import Papers.arxiv_2610_23217.ShapeTransition
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Random Record Scaling Limit for the Uniform Distribution

This module formalizes the closed-form random-record-model covariance `C(t)` for the uniform
wet-day distribution `TauCeti.Probability.uniformPDFReal 0 1` together with its small-`t` and
large-`t` asymptotic expansions from Majumdar, Sabhapandit, and Schehr (`arXiv:2610.23217v1`).

## Main declarations

- `Papers.«arxiv-2610.23217».randomRecordCov_uniformPDFReal_eq`: closed-form representation
  `C(t) = (2 / t) e^{-t} ∫_0^t (cosh x - 1) / x dx` for `t > 0` (`\label{C_cont_unif4}`).
- `Papers.«arxiv-2610.23217».isBigO_randomRecordCov_uniformPDFReal_small`,
  `Papers.«arxiv-2610.23217».tendsto_randomRecordCov_uniformPDFReal_small`: small-`t` asymptotic
  expansion `C(t) = t / 2 - t^2 / 2 + O(t^3)` and `C(t) → 0` as `t → 0⁺` (`\label{Ct_asympt}`).
- `Papers.«arxiv-2610.23217».isBigO_randomRecordCov_uniformPDFReal_atTop`,
  `Papers.«arxiv-2610.23217».tendsto_mul_sq_randomRecordCov_uniformPDFReal_atTop`: large-`t`
  asymptotic expansion `C(t) = 1 / t^2 + O(t^{-3})` and `t^2 C(t) → 1` as `t → +∞`
  (`\label{Ct_asympt}`).

## Source correspondence

- `Draft_prl_sub.tex`, End Matter §1D (`\label{C_cont_unif4}`, `\label{Ct_asympt}`,
  lines 470–486).

-/

public section

noncomputable section

open Asymptotics Finset Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_23217

/-! ### 1. Local `einFunc` Analytic Prerequisites -/

private lemma one_sub_exp_neg_div_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1 - Real.exp (-u)) / u :=
  div_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]) hu

private lemma one_sub_exp_neg_div_le_one {u : ℝ} (hu : 0 < u) :
    (1 - Real.exp (-u)) / u ≤ 1 := by
  rw [div_le_one hu]; linarith [Real.add_one_le_exp (-u)]

private lemma integrableOn_einKernel (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (Set.Ioc 0 x) := by
  by_cases hx : x ≤ 0
  · simp [Set.Ioc_eq_empty_of_le hx]
  · push Not at hx
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (one_sub_exp_neg_div_nonneg hu.1.le)]
    exact one_sub_exp_neg_div_le_one hu.1

private lemma hasDerivAt_einFunc {x : ℝ} (hx : 0 < x) :
    HasDerivAt einFunc ((1 - Real.exp (-x)) / x) x := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr (integrableOn_einKernel x)
  have hev : (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, (1 - Real.exp (-u)) / u) =ᶠ[𝓝 x] einFunc := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [einFunc_def, intervalIntegral.integral_of_le hy.le]
  have hcont : ContinuousAt (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) x := by
    have hne : x ≠ 0 := hx.ne'; fun_prop (disch := assumption)
  have hsm : StronglyMeasurableAtFilter (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝 x) volume :=
    (by fun_prop : Measurable fun u : ℝ ↦ (1 - Real.exp (-u)) / u).stronglyMeasurable
      |>.stronglyMeasurableAtFilter
  exact (intervalIntegral.integral_hasDerivAt_right hint hsm hcont).congr_of_eventuallyEq hev.symm

private lemma einFunc_nonneg (x : ℝ) : 0 ≤ einFunc x := by
  rw [einFunc_def]
  exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ one_sub_exp_neg_div_nonneg hu.1.le

private lemma einFunc_le_self {x : ℝ} (hx : 0 ≤ x) : einFunc x ≤ x := by
  rw [einFunc_def]
  calc
    ∫ u in Set.Ioc 0 x, (1 - Real.exp (-u)) / u ≤ ∫ _ in Set.Ioc 0 x, (1 : ℝ) :=
      setIntegral_mono_on (integrableOn_einKernel x)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        fun u hu ↦ one_sub_exp_neg_div_le_one hu.1
    _ = x := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hx, smul_eq_mul, mul_one]

private lemma continuous_einFunc : Continuous einFunc := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ContinuousAt, einFunc_of_nonpos hx.le]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [Iio_mem_nhds hx] with y hy; exact (einFunc_of_nonpos hy.le).symm)
  · rw [ContinuousAt, einFunc_of_nonpos le_rfl]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Ioo_mem_nhds (by linarith : -ε < 0) hε] with y hy
    rw [Real.dist_eq, sub_zero]
    by_cases hy0 : y ≤ 0
    · rw [einFunc_of_nonpos hy0, abs_zero]; exact hε
    · push Not at hy0
      rw [abs_of_nonneg (einFunc_nonneg y)]
      exact (einFunc_le_self hy0.le).trans_lt hy.2
  · exact (hasDerivAt_einFunc hx).continuousAt

/-! ### 2. Uniform Distribution Closed Form (`\label{C_cont_unif4}`) -/

private lemma cosh_sub_one_div_eq {x : ℝ} (hx : x ≠ 0) :
    2 * ((Real.cosh x - 1) / x) = (Real.exp x - 1) / x - (1 - Real.exp (-x)) / x := by
  rw [Real.cosh_eq]; field_simp [hx]; ring

private lemma integrableOn_exp_sub_one_div (t : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (Real.exp x - 1) / x) (Set.Ioc 0 t) := by
  by_cases ht : t ≤ 0
  · simp [Set.Ioc_eq_empty_of_le ht]
  · push Not at ht
    refine (integrableOn_const (C := Real.exp t) (hs := measure_Ioc_lt_top.ne)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hlo : 0 ≤ (Real.exp x - 1) / x :=
      div_nonneg (sub_nonneg.mpr (Real.one_le_exp hx0.le)) hx0.le
    have hhi : (Real.exp x - 1) / x ≤ Real.exp t := by
      rw [div_le_iff₀ hx0]
      have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      have hexp_le : Real.exp x ≤ Real.exp t := Real.exp_le_exp.mpr hx.2
      nlinarith
    rw [Real.norm_of_nonneg hlo]; exact hhi

private lemma integrableOn_cosh_sub_one_div (t : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (Real.cosh x - 1) / x) (Set.Ioc 0 t) := by
  have hsub : IntegrableOn (fun x : ℝ ↦ ((Real.exp x - 1) / x - (1 - Real.exp (-x)) / x) / 2)
      (Set.Ioc 0 t) :=
    ((integrableOn_exp_sub_one_div t).sub (integrableOn_einKernel t)).div_const 2
  refine hsub.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
  linarith [cosh_sub_one_div_eq hx.1.ne']

/-- Closed-form random-record-model covariance for the uniform distribution
`TauCeti.Probability.uniformPDFReal 0 1` (`\label{C_cont_unif4}`): for `0 < t`,
`C(t) = (2 / t) e^{-t} ∫_0^t (cosh x - 1) / x dx`. -/
theorem randomRecordCov_uniformPDFReal_eq {t : ℝ} (ht : 0 < t) :
    randomRecordCov (TauCeti.Probability.uniformPDFReal 0 1) t =
      (2 / t) * Real.exp (-t) * ∫ x in Set.Ioc 0 t, (Real.cosh x - 1) / x := by
  rw [randomRecordCov_def, (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  have hint1 :
      IntegrableOn (fun M : ℝ ↦
        Real.exp (-t * wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M) *
          (einFunc t - einFunc ((1 - wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M) *
            t))) (Set.Ioc 0 1) := by
    have hcont : Continuous (fun M : ℝ ↦
        Real.exp (-t * (1 - M)) * (einFunc t - einFunc (t * M))) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (continuous_const.sub (continuous_einFunc.comp (continuous_const.mul continuous_id)))
    refine hcont.integrableOn_Ioc.congr_fun (fun M hM ↦ ?_) measurableSet_Ioc
    rw [wetSurvival_uniformPDFReal hM.1.le, max_eq_right (sub_nonneg.mpr hM.2)]; ring_nf
  have hint2 :
      IntegrableOn (fun M : ℝ ↦
        Real.exp (-t * wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M) *
          (einFunc t - einFunc ((1 - wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M) *
            t))) (Set.Ioi 1) :=
    integrableOn_zero.congr_fun (fun M hM ↦ by
      rw [wetSurvival_uniformPDFReal (zero_le_one.trans hM.out.le),
        max_eq_left (sub_nonpos.mpr hM.out.le)]; simp) measurableSet_Ioi
  rw [setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2]
  have hI2 :
      ∫ M in Set.Ioi (1 : ℝ),
        Real.exp (-t * wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M) *
          (einFunc t - einFunc ((1 - wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M) *
            t)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun M hM ↦ by
      rw [wetSurvival_uniformPDFReal (zero_le_one.trans hM.out.le),
        max_eq_left (sub_nonpos.mpr hM.out.le)]; simp
  have hI1 :
      ∫ M in Set.Ioc (0 : ℝ) 1,
        Real.exp (-t * wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M) *
          (einFunc t - einFunc ((1 - wetSurvival (TauCeti.Probability.uniformPDFReal 0 1) M) *
            t)) =
        Real.exp (-t) * ∫ M in (0 : ℝ)..1, Real.exp (t * M) * (einFunc t - einFunc (t * M)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun M hM ↦ ?_
    rw [wetSurvival_uniformPDFReal hM.1.le, max_eq_right (sub_nonneg.mpr hM.2)]
    have hexp : Real.exp (-t * (1 - M)) = Real.exp (-t) * Real.exp (t * M) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp, show (1 - (1 - M)) * t = t * M by ring]; ring
  rw [hI1, hI2, add_zero]
  have hsub : ∫ M in (0 : ℝ)..1, Real.exp (t * M) * (einFunc t - einFunc (t * M)) =
      t⁻¹ * ∫ u in (0 : ℝ)..t, Real.exp u * (einFunc t - einFunc u) := by
    simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ Real.exp u * (einFunc t - einFunc u)) ht.ne' (a := 0) (b := 1)
  have hibp : ∫ u in (0 : ℝ)..t, Real.exp u * (einFunc t - einFunc u) =
      2 * ∫ x in Set.Ioc 0 t, (Real.cosh x - 1) / x := by
    have hv_deriv : ∀ x ∈ Set.Ioo (min (0 : ℝ) t) (max (0 : ℝ) t),
        HasDerivAt (fun u : ℝ ↦ einFunc t - einFunc u) (-(1 - Real.exp (-x)) / x) x := by
      intro x hx; rw [min_eq_left ht.le] at hx
      exact ((hasDerivAt_const x (einFunc t)).sub (hasDerivAt_einFunc hx.1)).congr_deriv (by ring)
    have hv_int : IntervalIntegrable (fun u : ℝ ↦ -(1 - Real.exp (-u)) / u) volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
        (integrableOn_einKernel t)).neg.congr fun u _ ↦ by rw [Pi.neg_apply, neg_div]
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      Real.continuous_exp.continuousOn (continuous_const.sub continuous_einFunc).continuousOn
      (fun x _ ↦ Real.hasDerivAt_exp x) hv_deriv
      (Real.continuous_exp.intervalIntegrable 0 t) hv_int
    have hsimpl : ∫ x in (0 : ℝ)..t, Real.exp x * (-(1 - Real.exp (-x)) / x) =
        -∫ x in (0 : ℝ)..t, (Real.exp x - 1) / x := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hexp : Real.exp x * Real.exp (-x) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc
          Real.exp x * (-(1 - Real.exp (-x)) / x)
            = (-(Real.exp x - Real.exp x * Real.exp (-x))) / x := by ring
          _ = -((Real.exp x - 1) / x) := by rw [hexp]; ring
    rw [hsimpl] at hparts
    simp only [Pi.sub_apply, sub_self, mul_zero, Real.exp_zero, one_mul,
      einFunc_of_nonpos le_rfl, sub_zero] at hparts
    have hein : einFunc t = ∫ x in (0 : ℝ)..t, (1 - Real.exp (-x)) / x := by
      rw [einFunc_def, intervalIntegral.integral_of_le ht.le]
    have heq_int : ∫ u in (0 : ℝ)..t, Real.exp u * (einFunc t - einFunc u) =
        ∫ x in Set.Ioc 0 t, ((Real.exp x - 1) / x - (1 - Real.exp (-x)) / x) := by
      rw [← intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_sub
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
            (integrableOn_exp_sub_one_div t))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
            (integrableOn_einKernel t))]
      linarith [hparts, hein]
    rw [heq_int, ← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ (cosh_sub_one_div_eq hx.1.ne').symm
  rw [hsub, hibp]; ring

/-! ### 3. Small-`t` and Large-`t` Asymptotics for Uniform `[0, 1]` (`\label{Ct_asympt}`) -/

private lemma cosh_sub_one_div_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x / 2 ≤ (Real.cosh x - 1) / x ∧ (Real.cosh x - 1) / x ≤ x / 2 + x ^ 3 := by
  have hexp_lo : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx0.le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h; linarith
  have hexp_hi : Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * 5 / 96 := by
    have h := Real.exp_bound' hx0.le hx1 (by decide : 0 < 4)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h; linarith
  have hexp_prod : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_neg_lo : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos x); rw [hexp_prod]
    have hnn : 0 ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 := by
      nlinarith [sq_nonneg x, pow_nonneg hx0.le 3]
    exact (mul_le_mul_of_nonneg_left hexp_hi hnn).trans (by
      nlinarith [sq_nonneg x, pow_nonneg hx0.le 3, pow_nonneg hx0.le 4])
  have hexp_neg_hi : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 := by
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos x); rw [hexp_prod]
    have hnn : 0 ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 := by
      nlinarith [sq_nonneg x, pow_nonneg hx0.le 3, pow_nonneg hx0.le 4]
    exact (by nlinarith [sq_nonneg x, pow_nonneg hx0.le 3, pow_nonneg hx0.le 4] :
      1 ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6)).trans
      (mul_le_mul_of_nonneg_left hexp_lo hnn)
  have hcosh_lo : x ^ 2 / 2 ≤ Real.cosh x - 1 := by rw [Real.cosh_eq]; linarith
  have hcosh_hi : Real.cosh x - 1 ≤ x ^ 2 / 2 + x ^ 4 := by rw [Real.cosh_eq]; linarith
  exact ⟨(le_div_iff₀ hx0).mpr (by linarith), (div_le_iff₀ hx0).mpr (by linarith)⟩

private lemma integral_Ioc_pow_zero (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Set.Ioc 0 t, x ^ n = t ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  rw [← intervalIntegral.integral_of_le ht, integral_pow]; simp

private lemma randomRecordCov_uniformPDFReal_small_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t / 2 - t ^ 2 / 2 ≤ randomRecordCov (TauCeti.Probability.uniformPDFReal 0 1) t ∧
      randomRecordCov (TauCeti.Probability.uniformPDFReal 0 1) t ≤ t / 2 - t ^ 2 / 2 + t ^ 3 := by
  have hint_lo : t ^ 2 / 4 ≤ ∫ x in Set.Ioc 0 t, (Real.cosh x - 1) / x := by
    have h1 := setIntegral_mono_on (by fun_prop : Continuous fun x : ℝ ↦ x / 2).integrableOn_Ioc
      (integrableOn_cosh_sub_one_div t) measurableSet_Ioc
      fun x hx ↦ (cosh_sub_one_div_bounds hx.1 (hx.2.trans ht1)).1
    have h2 : ∫ x in Set.Ioc 0 t, x / 2 = t ^ 2 / 4 := by
      rw [MeasureTheory.integral_div]; have := integral_Ioc_pow_zero 1 ht0.le
      simp at this; linarith
    linarith
  have hint_hi : ∫ x in Set.Ioc 0 t, (Real.cosh x - 1) / x ≤ t ^ 2 / 4 + t ^ 4 / 4 := by
    have h1 := setIntegral_mono_on (integrableOn_cosh_sub_one_div t)
      (by fun_prop : Continuous fun x : ℝ ↦ x / 2 + x ^ 3).integrableOn_Ioc measurableSet_Ioc
      fun x hx ↦ (cosh_sub_one_div_bounds hx.1 (hx.2.trans ht1)).2
    have h2 : ∫ x in Set.Ioc 0 t, (x / 2 + x ^ 3) = t ^ 2 / 4 + t ^ 4 / 4 := by
      rw [MeasureTheory.integral_add (by fun_prop : Continuous fun x : ℝ ↦ x / 2).integrableOn_Ioc
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ 3).integrableOn_Ioc, MeasureTheory.integral_div]
      have h1' := integral_Ioc_pow_zero 1 ht0.le; simp at h1'
      have h3' := integral_Ioc_pow_zero 3 ht0.le; simp at h3'; linarith
    linarith
  have hexp_lo : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hexp_hi : Real.exp (-t) ≤ 1 - t + t ^ 2 := by
    have hprod : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos t); rw [hprod]
    have hnn : 0 ≤ 1 - t + t ^ 2 := by nlinarith [sq_nonneg t]
    exact (by nlinarith [pow_nonneg ht0.le 3] : 1 ≤ (1 - t + t ^ 2) * (1 + t)).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t]) hnn)
  rw [randomRecordCov_uniformPDFReal_eq ht0]
  have hint_nn : 0 ≤ ∫ x in Set.Ioc 0 t, (Real.cosh x - 1) / x :=
    (by positivity : 0 ≤ t ^ 2 / 4).trans hint_lo
  refine ⟨?_, ?_⟩
  · have h1 : (2 / t) * (1 - t) * (t ^ 2 / 4) ≤
        (2 / t) * Real.exp (-t) * ∫ x in Set.Ioc 0 t, (Real.cosh x - 1) / x := by gcongr
    have h2 : (2 / t) * (1 - t) * (t ^ 2 / 4) = t / 2 - t ^ 2 / 2 := by field_simp [ht0.ne']; ring
    linarith
  · have h1 : (2 / t) * Real.exp (-t) * ∫ x in Set.Ioc 0 t, (Real.cosh x - 1) / x ≤
        (2 / t) * (1 - t + t ^ 2) * (t ^ 2 / 4 + t ^ 4 / 4) := by gcongr
    have h2 : (2 / t) * (1 - t + t ^ 2) * (t ^ 2 / 4 + t ^ 4 / 4) =
        t / 2 - t ^ 2 / 2 + t ^ 3 * (1 - t / 2 + t ^ 2 / 2) := by field_simp [ht0.ne']; ring
    have h3 : t ^ 3 * (1 - t / 2 + t ^ 2 / 2) ≤ t ^ 3 := by
      nlinarith [pow_nonneg ht0.le 3, sq_nonneg t]
    linarith

/-- Small-`t` asymptotic expansion `C(t) = t / 2 - t^2 / 2 + O(t^3)` as `t → 0⁺`
for `TauCeti.Probability.uniformPDFReal 0 1` (`\label{Ct_asympt}`, line 482). -/
theorem isBigO_randomRecordCov_uniformPDFReal_small :
    IsBigO (𝓝[>] 0)
      (fun t : ℝ ↦
        randomRecordCov (TauCeti.Probability.uniformPDFReal 0 1) t - (t / 2 - t ^ 2 / 2))
      (fun t : ℝ ↦ t ^ 3) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  obtain ⟨hlo, hhi⟩ := randomRecordCov_uniformPDFReal_small_bounds ht.1 ht.2.le
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hlo),
    Real.norm_of_nonneg (pow_nonneg ht.1.le 3), one_mul]
  linarith

/-- Small-`t` limit `C(t) → 0` as `t → 0⁺` for `TauCeti.Probability.uniformPDFReal 0 1`. -/
theorem tendsto_randomRecordCov_uniformPDFReal_small :
    Tendsto (randomRecordCov (TauCeti.Probability.uniformPDFReal 0 1)) (𝓝[>] 0) (nhds 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ (t / 2 - t ^ 2 / 2) + t ^ 3) (𝓝[>] 0) (nhds 0) := by
    have hc : Continuous (fun t : ℝ ↦ (t / 2 - t ^ 2 / 2) + t ^ 3) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun t : ℝ ↦ (t / 2 - t ^ 2 / 2) - t ^ 3) (𝓝[>] 0) (nhds 0) := by
    have hc : Continuous (fun t : ℝ ↦ (t / 2 - t ^ 2 / 2) - t ^ 3) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h0 ?_ ?_ <;>
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    obtain ⟨hlo, hhi⟩ := randomRecordCov_uniformPDFReal_small_bounds ht.1 ht.2.le
    have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht.1.le 3
    linarith

private lemma exp_neg_le_24_div_pow4 {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 24 / y ^ 4 := by
  have hsum : y ^ 4 / 24 ≤ Real.exp y := by
    have h := Real.sum_le_exp_of_nonneg hy.le 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    have : 0 ≤ y + y ^ 2 / 2 + y ^ 3 / 6 := by positivity
    linarith
  rw [Real.exp_neg, le_div_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr (Real.exp_pos y).le)
  rw [mul_inv_cancel₀ (Real.exp_pos y).ne'] at h1
  linarith

private lemma integral_exp_div_ibp {t : ℝ} (ht : 1 ≤ t) :
    ∫ x in (1 : ℝ)..t, Real.exp x / x =
      Real.exp t / t + Real.exp t / t ^ 2 - 2 * Real.exp 1 +
        2 * ∫ x in (1 : ℝ)..t, Real.exp x / x ^ 3 := by
  have hint_exp : IntervalIntegrable Real.exp volume 1 t :=
    Real.continuous_exp.intervalIntegrable 1 t
  have hne : ∀ x ∈ Set.uIcc (1 : ℝ) t, x ≠ 0 := fun x hx ↦ by
    rw [Set.uIcc_of_le ht] at hx; linarith [hx.1]
  have hd1 : ∀ x ∈ Set.uIcc (1 : ℝ) t, HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(x ^ 2)⁻¹) x :=
    fun x hx ↦ hasDerivAt_inv (hne x hx)
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ -(x ^ 2)⁻¹) volume 1 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (((continuousOn_inv₀.comp (continuous_pow 2).continuousOn
        fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1])).neg).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hd1 (fun x _ ↦ Real.hasDerivAt_exp x) hint1 hint_exp
  have hd2 : ∀ x ∈ Set.uIcc (1 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-2 * (x ^ 3)⁻¹) x := fun x hx ↦
    (((by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x) x).inv
      (pow_ne_zero 2 (hne x hx)))).congr_deriv (by field_simp [hne x hx])
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ -2 * (x ^ 3)⁻¹) volume 1 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      ((continuous_const.continuousOn.mul (continuousOn_inv₀.comp (continuous_pow 3).continuousOn
        fun x hx ↦ pow_ne_zero 3 (by linarith [hx.1]))).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hd2 (fun x _ ↦ Real.hasDerivAt_exp x) hint2 hint_exp
  have h1_rew : ∫ x in (1 : ℝ)..t, x⁻¹ * Real.exp x = ∫ x in (1 : ℝ)..t, Real.exp x / x :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [div_eq_mul_inv, mul_comm]
  have h2_rew : ∫ x in (1 : ℝ)..t, -(x ^ 2)⁻¹ * Real.exp x =
      -∫ x in (1 : ℝ)..t, (x ^ 2)⁻¹ * Real.exp x := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have h3_rew : ∫ x in (1 : ℝ)..t, -2 * (x ^ 3)⁻¹ * Real.exp x =
      -2 * ∫ x in (1 : ℝ)..t, Real.exp x / x ^ 3 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [div_eq_mul_inv]; ring
  rw [h1_rew, h2_rew] at hibp1; rw [h3_rew] at hibp2
  norm_num at hibp1 hibp2
  rw [div_eq_mul_inv, mul_comm (Real.exp t) t⁻¹,
    div_eq_mul_inv (Real.exp t) (t ^ 2), mul_comm (Real.exp t) (t ^ 2)⁻¹]
  linarith

private lemma exp_neg_mul_integral_exp_div_cube_le {t : ℝ} (ht : 2 ≤ t) :
    0 ≤ Real.exp (-t) * ∫ x in (1 : ℝ)..t, Real.exp x / x ^ 3 ∧
    Real.exp (-t) * ∫ x in (1 : ℝ)..t, Real.exp x / x ^ 3 ≤
      t * Real.exp (-t / 2) + 8 / t ^ 3 := by
  have ht0 : 0 < t := by linarith
  have h1t2 : 1 ≤ t / 2 := by linarith
  have ht2t : t / 2 ≤ t := by linarith
  have hcont3 : ContinuousOn (fun x : ℝ ↦ Real.exp x / x ^ 3) (Set.Icc 1 t) :=
    Real.continuous_exp.continuousOn.div (continuous_pow 3).continuousOn
      fun x hx ↦ pow_ne_zero 3 (by linarith [hx.1])
  have hint3 : IntervalIntegrable (fun x : ℝ ↦ Real.exp x / x ^ 3) volume 1 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      ((hcont3.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self)
  have hpos : 0 ≤ ∫ x in (1 : ℝ)..t, Real.exp x / x ^ 3 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_nonneg measurableSet_Ioc fun x hx ↦
      div_nonneg (Real.exp_pos x).le (pow_nonneg (by linarith [hx.1]) 3)
  refine ⟨mul_nonneg (Real.exp_pos (-t)).le hpos, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint3.mono_set (by
      rw [Set.uIcc_of_le h1t2, Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_right ht2t))
    (hint3.mono_set (by
      rw [Set.uIcc_of_le ht2t, Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_left h1t2))]
  have hleft : ∫ x in (1 : ℝ)..(t / 2), Real.exp x / x ^ 3 ≤ t * Real.exp (t / 2) := by
    rw [intervalIntegral.integral_of_le h1t2]
    have h1 := setIntegral_mono_on
      (((hcont3.mono (Set.Icc_subset_Icc_right ht2t)).integrableOn_Icc (μ := volume)).mono_set
        Set.Ioc_subset_Icc_self)
      (integrableOn_const (C := Real.exp (t / 2)) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun x hx ↦
        (div_le_div_of_nonneg_left (Real.exp_pos x).le zero_lt_one
          (one_le_pow₀ hx.1.le)).trans ((div_one _).le.trans (Real.exp_le_exp.mpr hx.2))
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h1
    nlinarith [Real.exp_pos (t / 2)]
  have hright : ∫ x in (t / 2)..t, Real.exp x / x ^ 3 ≤ (8 / t ^ 3) * Real.exp t := by
    rw [intervalIntegral.integral_of_le ht2t]
    have h1 := setIntegral_mono_on
      (((hcont3.mono (Set.Icc_subset_Icc_left h1t2)).integrableOn_Icc (μ := volume)).mono_set
        Set.Ioc_subset_Icc_self)
      ((Real.continuous_exp.integrableOn_Ioc).const_mul (8 / t ^ 3))
      measurableSet_Ioc fun x hx ↦ by
        have hx3 : (t / 2) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by linarith) hx.1.le 3
        exact (div_le_div_of_nonneg_left (Real.exp_pos x).le (by positivity) hx3).trans_eq
          (by field_simp [ht0.ne']; ring)
    rw [MeasureTheory.integral_const_mul] at h1
    simp_rw [← intervalIntegral.integral_of_le ht2t] at h1
    rw [integral_exp] at h1
    rw [← intervalIntegral.integral_of_le ht2t]
    exact h1.trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (t / 2)]) (by positivity))
  have hexp_split : Real.exp (-t) * Real.exp (t / 2) = Real.exp (-t / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hexp_cancel : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    Real.exp (-t) * ((∫ x in (1 : ℝ)..(t / 2), Real.exp x / x ^ 3) +
        ∫ x in (t / 2)..t, Real.exp x / x ^ 3)
      ≤ Real.exp (-t) * (t * Real.exp (t / 2) + (8 / t ^ 3) * Real.exp t) :=
        mul_le_mul_of_nonneg_left (add_le_add hleft hright) (Real.exp_pos (-t)).le
    _ = t * Real.exp (-t / 2) + 8 / t ^ 3 := by
        linear_combination t * hexp_split + (8 / t ^ 3) * hexp_cancel

/-- Large-`t` asymptotic expansion `C(t) = 1 / t^2 + O(t^{-3})` as `t → +∞`
for `TauCeti.Probability.uniformPDFReal 0 1` (`\label{Ct_asympt}`, line 484). -/
theorem isBigO_randomRecordCov_uniformPDFReal_atTop :
    IsBigO atTop
      (fun t : ℝ ↦ randomRecordCov (TauCeti.Probability.uniformPDFReal 0 1) t - 1 / t ^ 2)
      (fun t : ℝ ↦ t ^ (-3 : ℝ)) := by
  set c0 : ℝ := |∫ x in Set.Ioc (0 : ℝ) 1, (Real.cosh x - 1) / x|
  refine IsBigO.of_bound (24 * c0 + 24 * Real.exp 1 + 417) ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with t (ht : 2 ≤ t)
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hcont_inv : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Set.Icc 1 t) :=
    continuousOn_inv₀.mono fun x hx ↦ (by linarith [hx.1] : x ≠ 0)
  have hint_exp1 : IntegrableOn (fun x : ℝ ↦ Real.exp x / x) (Set.Ioc 1 t) :=
    ((Real.continuous_exp.continuousOn.mul hcont_inv).integrableOn_Icc (μ := volume)
      |>.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun x _ ↦ by simp [div_eq_mul_inv]) measurableSet_Ioc
  have hint_rem1 : IntegrableOn (fun x : ℝ ↦ (Real.exp (-x) - 2) / x) (Set.Ioc 1 t) :=
    ((((Real.continuous_exp.comp continuous_neg).sub
      (continuous_const : Continuous fun _ : ℝ ↦ (2 : ℝ))).continuousOn.mul
        hcont_inv).integrableOn_Icc (μ := volume) |>.mono_set
      Set.Ioc_subset_Icc_self).congr_fun (fun x _ ↦ by simp [div_eq_mul_inv]) measurableSet_Ioc
  have hsplit_1t : 2 * ∫ x in Set.Ioc 1 t, (Real.cosh x - 1) / x =
      (∫ x in (1 : ℝ)..t, Real.exp x / x) + ∫ x in Set.Ioc 1 t, (Real.exp (-x) - 2) / x := by
    rw [← MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le ht1,
      ← MeasureTheory.integral_add hint_exp1 hint_rem1]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      rw [cosh_sub_one_div_eq (by linarith [hx.1])]; ring
  let T1 : ℝ := (2 / t) * Real.exp (-t) * (∫ x in Set.Ioc 0 1, (Real.cosh x - 1) / x)
  let T2 : ℝ := (1 / t) * Real.exp (-t) * (∫ x in Set.Ioc 1 t, (Real.exp (-x) - 2) / x)
  let T3 : ℝ := 1 / t ^ 3
  let T4 : ℝ := (2 * Real.exp 1) * (Real.exp (-t) / t)
  let T5 : ℝ := (2 / t) * (Real.exp (-t) * ∫ x in (1 : ℝ)..t, Real.exp x / x ^ 3)
  have hdecomp :
      randomRecordCov (TauCeti.Probability.uniformPDFReal 0 1) t - 1 / t ^ 2 =
        T1 + T2 + T3 - T4 + T5 := by
    dsimp only [T1, T2, T3, T4, T5]
    rw [randomRecordCov_uniformPDFReal_eq ht0, ← Set.Ioc_union_Ioc_eq_Ioc zero_le_one ht1,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (integrableOn_cosh_sub_one_div 1)
        ((integrableOn_cosh_sub_one_div t).mono_set (Set.Ioc_subset_Ioc_left zero_le_one))]
    have hmul_eq : (2 / t) * Real.exp (-t) *
        ((∫ x in Set.Ioc 0 1, (Real.cosh x - 1) / x) +
          ∫ x in Set.Ioc 1 t, (Real.cosh x - 1) / x) =
        (2 / t) * Real.exp (-t) * (∫ x in Set.Ioc 0 1, (Real.cosh x - 1) / x) +
        (1 / t) * Real.exp (-t) * (2 * ∫ x in Set.Ioc 1 t, (Real.cosh x - 1) / x) := by ring
    rw [hmul_eq, hsplit_1t, integral_exp_div_ibp ht1]
    have hexp_cancel : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    set I0 : ℝ := ∫ x in Set.Ioc 0 1, (Real.cosh x - 1) / x
    set I1 : ℝ := ∫ x in (1 : ℝ)..t, Real.exp x / x ^ 3
    set I2 : ℝ := ∫ x in Set.Ioc 1 t, (Real.exp (-x) - 2) / x
    have halg :
        (2 / t) * Real.exp (-t) * I0 +
            (1 / t) * Real.exp (-t) *
              ((Real.exp t / t + Real.exp t / t ^ 2 - 2 * Real.exp 1 + 2 * I1) + I2) -
            1 / t ^ 2 =
          (2 / t) * Real.exp (-t) * I0 + (1 / t) * Real.exp (-t) * I2 +
            (Real.exp (-t) * Real.exp t) / t ^ 2 + (Real.exp (-t) * Real.exp t) / t ^ 3 -
            (2 * Real.exp 1) * (Real.exp (-t) / t) + (2 / t) * (Real.exp (-t) * I1) -
            1 / t ^ 2 := by
      field_simp [ht0.ne']; ring
    change
      (2 / t) * Real.exp (-t) * I0 +
          (1 / t) * Real.exp (-t) *
            ((Real.exp t / t + Real.exp t / t ^ 2 - 2 * Real.exp 1 + 2 * I1) + I2) -
          1 / t ^ 2 =
        (2 / t) * Real.exp (-t) * I0 + (1 / t) * Real.exp (-t) * I2 + 1 / t ^ 3 -
          2 * Real.exp 1 * (Real.exp (-t) / t) + 2 / t * (Real.exp (-t) * I1)
    rw [halg, hexp_cancel]; ring
  have hrem1_norm : ‖∫ x in Set.Ioc 1 t, (Real.exp (-x) - 2) / x‖ ≤ 2 * t := by
    calc
      ‖∫ x in Set.Ioc 1 t, (Real.exp (-x) - 2) / x‖ ≤ ∫ _ in Set.Ioc (1 : ℝ) t, (2 : ℝ) := by
        refine norm_integral_le_of_norm_le
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hx1 : 1 ≤ x := hx.1.le
        have hlo : -2 ≤ (Real.exp (-x) - 2) / x := by
          rw [le_div_iff₀ (by linarith)]; nlinarith [Real.exp_pos (-x)]
        have hhi : (Real.exp (-x) - 2) / x ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (by linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]) (by linarith)
        rw [Real.norm_eq_abs, abs_le]; exact ⟨hlo, by linarith⟩
      _ = 2 * (t - 1) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
      _ ≤ 2 * t := by linarith
  have hexp_t : Real.exp (-t) ≤ 24 / t ^ 4 := exp_neg_le_24_div_pow4 ht0
  have hexp_half : Real.exp (-t / 2) ≤ 384 / t ^ 4 := by
    have h := exp_neg_le_24_div_pow4 (by linarith : 0 < t / 2)
    rw [show -(t / 2) = -t / 2 by ring] at h
    exact h.trans_eq (by field_simp [ht0.ne']; ring)
  obtain ⟨hcube_lo, hcube_hi⟩ := exp_neg_mul_integral_exp_div_cube_le ht
  have hrpow : ‖t ^ (-3 : ℝ)‖ = t⁻¹ ^ 3 := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le,
      Real.rpow_natCast, inv_pow]
  rw [hdecomp, hrpow, Real.norm_eq_abs]
  have hinv_nn : 0 ≤ t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr ht0.le) 3
  have ht2 : 4 ≤ t ^ 2 := by nlinarith
  have h48_t2 : 48 / t ^ 2 ≤ 24 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hc0_nn : 0 ≤ c0 := abs_nonneg _
  have h1_bnd : |T1| ≤ 24 * c0 * t⁻¹ ^ 3 := by
    dsimp only [T1]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / t),
      abs_of_pos (Real.exp_pos (-t))]
    calc
      (2 / t) * Real.exp (-t) * c0 ≤ (2 / t) * (24 / t ^ 4) * c0 := by gcongr
      _ = (48 / t ^ 2) * c0 * t⁻¹ ^ 3 := by field_simp [ht0.ne']; ring
      _ ≤ 24 * c0 * t⁻¹ ^ 3 := by gcongr
  have h2_bnd : |T2| ≤ 24 * t⁻¹ ^ 3 := by
    dsimp only [T2]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / t),
      abs_of_pos (Real.exp_pos (-t)), ← Real.norm_eq_abs]
    have h48_t : 48 / t ≤ 24 := by rw [div_le_iff₀ ht0]; linarith
    calc
      (1 / t) * Real.exp (-t) * ‖∫ x in Set.Ioc 1 t, (Real.exp (-x) - 2) / x‖
        ≤ (1 / t) * (24 / t ^ 4) * (2 * t) := by gcongr
      _ = (48 / t) * t⁻¹ ^ 3 := by field_simp [ht0.ne']; ring
      _ ≤ 24 * t⁻¹ ^ 3 := by gcongr
  have h3_bnd : |T3| = t⁻¹ ^ 3 := by
    dsimp only [T3]; rw [abs_of_pos (by positivity), div_eq_mul_inv, one_mul, inv_pow]
  have h4_bnd : |T4| ≤ (24 * Real.exp 1) * t⁻¹ ^ 3 := by
    dsimp only [T4]; rw [abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    calc
      2 * Real.exp 1 * (Real.exp (-t) / t) ≤ 2 * Real.exp 1 * ((24 / t ^ 4) / t) := by gcongr
      _ = (48 / t ^ 2) * Real.exp 1 * t⁻¹ ^ 3 := by field_simp [ht0.ne']; ring
      _ ≤ 24 * Real.exp 1 * t⁻¹ ^ 3 := by gcongr
  have h5_bnd : |T5| ≤ 392 * t⁻¹ ^ 3 := by
    dsimp only [T5]; rw [abs_of_nonneg (mul_nonneg (by positivity) hcube_lo)]
    have h784 : 768 / t + 16 / t ≤ 392 := by rw [← add_div, div_le_iff₀ ht0]; linarith
    calc
      (2 / t) * (Real.exp (-t) * ∫ x in (1 : ℝ)..t, Real.exp x / x ^ 3)
        ≤ (2 / t) * (t * Real.exp (-t / 2) + 8 / t ^ 3) :=
          mul_le_mul_of_nonneg_left hcube_hi (by positivity)
      _ ≤ (2 / t) * (t * (384 / t ^ 4) + 8 / t ^ 3) := by gcongr
      _ = (768 / t + 16 / t) * t⁻¹ ^ 3 := by field_simp [ht0.ne']; ring
      _ ≤ 392 * t⁻¹ ^ 3 := by gcongr
  have htri : |T1 + T2 + T3 - T4 + T5| ≤ |T1| + |T2| + |T3| + |T4| + |T5| := by
    linarith [abs_add_le (T1 + T2 + T3 - T4) T5, abs_sub (T1 + T2 + T3) T4,
      abs_add_le (T1 + T2) T3, abs_add_le T1 T2]
  nlinarith

/-- Large-`t` power-law limit `t^2 C(t) → 1` as `t → +∞`
for `TauCeti.Probability.uniformPDFReal 0 1`. -/
theorem tendsto_mul_sq_randomRecordCov_uniformPDFReal_atTop :
    Tendsto (fun t : ℝ ↦ t ^ 2 * randomRecordCov (TauCeti.Probability.uniformPDFReal 0 1) t)
      atTop (nhds 1) := by
  obtain ⟨C, hC⟩ := isBigO_randomRecordCov_uniformPDFReal_atTop.bound
  have hlo : Tendsto (fun t : ℝ ↦ 1 - C * t⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul C)
  have hhi : Tendsto (fun t : ℝ ↦ 1 + C * t⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
  · filter_upwards [hC, Filter.eventually_gt_atTop (0 : ℝ)] with t hb (ht : 0 < t)
    have hrpow : ‖t ^ (-3 : ℝ)‖ = t⁻¹ ^ 3 := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
        show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le,
        Real.rpow_natCast, inv_pow]
    rw [hrpow, Real.norm_eq_abs, abs_le] at hb
    have hmul1 := mul_le_mul_of_nonneg_left hb.1 (sq_nonneg t)
    have hmul2 := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg t)
    have h1 : t ^ 2 * (-(C * t⁻¹ ^ 3)) = -(C * t⁻¹) := by field_simp [ht.ne']
    have h2 :
        t ^ 2 * (randomRecordCov (TauCeti.Probability.uniformPDFReal 0 1) t - 1 / t ^ 2) =
          t ^ 2 * randomRecordCov (TauCeti.Probability.uniformPDFReal 0 1) t - 1 := by
      field_simp [ht.ne']
    have h3 : t ^ 2 * (C * t⁻¹ ^ 3) = C * t⁻¹ := by field_simp [ht.ne']
    linarith

end Papers.arxiv_2610_23217
