module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Jiao, Sijie Luo, and Lian Wu,
   "The Sharp Scale Inequality for the Schatten Trace Class", arXiv:2610.21445,
   https://arxiv.org/abs/2610.21445. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Density

/-!
# Differentiable Smoothing Kernel, Product Score, and Uniform Rounding

Formalization of the compactly supported $C^1$ smoothing kernel $\psi$, its product density $\rho$,
score variables $\xi_j$, and the uniform ternary rounding property from Section 5 of Yong Jiao,
Sijie Luo, and Lian Wu, *The Sharp Scale Inequality for the Schatten Trace Class*
(`arXiv:2610.21445`).

## Main declarations

- **One-dimensional kernel**: `MeasureTheory.smoothMixKernel`,
  `MeasureTheory.smoothMixKernelDeriv`, `MeasureTheory.hasDerivAt_smoothMixKernel`,
  `MeasureTheory.contDiff_smoothMixKernel_one`, `MeasureTheory.hasCompactSupport_smoothMixKernel`,
  `MeasureTheory.deriv_smoothMixKernel_eq_zero_of_eq_zero`,
  `MeasureTheory.integral_smoothMixKernel`, `MeasureTheory.integral_abs_mul_smoothMixKernel`,
  `MeasureTheory.integral_deriv_smoothMixKernel_sq_div`,
  `MeasureTheory.integral_if_deriv_smoothMixKernel_sq_div`,
  `MeasureTheory.integrable_abs_deriv_smoothMixKernel`.
- **Product density and measure**: `MeasureTheory.smoothMixDensity`,
  `MeasureTheory.hasCompactSupport_smoothMixDensity`,
  `MeasureTheory.contDiff_smoothMixDensity_one`, `MeasureTheory.fderiv_smoothMixDensity_single`,
  `MeasureTheory.fderiv_smoothMixDensity_eq_zero_of_not_mem`,
  `MeasureTheory.smoothMixCoordMeasure`, `MeasureTheory.smoothMixMeasure`,
  `MeasureTheory.integral_smoothMixCoordMeasure`, `MeasureTheory.integral_smoothMixMeasure`,
  `MeasureTheory.integral_smoothMixMeasure_smul`, `MeasureTheory.integrable_smoothMixMeasure_iff`.
- **Score variables**: `MeasureTheory.smoothMixScore`,
  `MeasureTheory.neg_fderiv_smoothMixDensity_single`, `MeasureTheory.memLp_smoothMixScore_two`,
  `MeasureTheory.integrable_smoothMixScore`, `MeasureTheory.integral_smoothMixScore_eq_zero`,
  `MeasureTheory.integral_smoothMixScore_mul`.
- **Uniform rounding**: `MeasureTheory.unitCubeCoordMeasure`, `MeasureTheory.unitCubeMeasure`,
  `MeasureTheory.prod_unitCubeMeasure_smoothMixMeasure_floor_eq`,
  `MeasureTheory.prod_unitCubeMeasure_smoothMixMeasure_floor_real_eq`.

## Source correspondence

Corresponds to Section 5 of `Schatten-class-geometry-JLW.tex`:
- `\label{lem:kernel}`: `MeasureTheory.smoothMixKernel` and its regularity,
  symmetry, support, and derivative properties.
- `\label{eq:kernelmoments}`: `MeasureTheory.integral_smoothMixKernel`,
  `MeasureTheory.integral_abs_mul_smoothMixKernel`, and
  `MeasureTheory.integral_deriv_smoothMixKernel_sq_div`.
- `\label{eq:xidef}` and `\label{eq:kernelcovariance}`: `MeasureTheory.smoothMixScore`,
  `MeasureTheory.memLp_smoothMixScore_two`, `MeasureTheory.integral_smoothMixScore_eq_zero`, and
  `MeasureTheory.integral_smoothMixScore_mul`.
- `\label{eq:productrounding}`: `MeasureTheory.prod_unitCubeMeasure_smoothMixMeasure_floor_eq` and
  `MeasureTheory.prod_unitCubeMeasure_smoothMixMeasure_floor_real_eq`.
- Product density calculus in Proposition `prop:smoothing`:
  `MeasureTheory.smoothMixDensity`, `MeasureTheory.contDiff_smoothMixDensity_one`,
  `MeasureTheory.fderiv_smoothMixDensity_single`,
  `MeasureTheory.neg_fderiv_smoothMixDensity_single`, and
  `MeasureTheory.integrable_abs_deriv_smoothMixKernel`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_21445

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. The one-dimensional smoothing kernel `ψ` -/

/-- The compactly supported $C^1$ probability density kernel
$\psi(t) = 84 |t|^5 (1 - |t|)^2 \mathbf{1}_{[-1, 1]}(t)$. -/
def smoothMixKernel (t : ℝ) : ℝ :=
  if |t| ≤ 1 then 84 * |t| ^ 5 * (1 - |t|) ^ 2 else 0

/-- Definitional unfolding of `smoothMixKernel`. -/
theorem smoothMixKernel_def (t : ℝ) :
    smoothMixKernel t = if |t| ≤ 1 then 84 * |t| ^ 5 * (1 - |t|) ^ 2 else 0 := rfl

private lemma smoothMixKernel_of_abs_le {t : ℝ} (ht : |t| ≤ 1) :
    smoothMixKernel t = 84 * |t| ^ 5 * (1 - |t|) ^ 2 := by
  simp [smoothMixKernel_def, ht]

private lemma smoothMixKernel_eq_min (t : ℝ) :
    smoothMixKernel t = 84 * (min |t| 1) ^ 5 * (1 - min |t| 1) ^ 2 := by
  by_cases ht : |t| ≤ 1
  · simp [smoothMixKernel_def, ht]
  · have hlt : 1 ≤ |t| := (lt_of_not_ge ht).le
    simp [smoothMixKernel_def, ht, min_eq_right hlt]

/-- Nonnegativity of `smoothMixKernel`. -/
theorem smoothMixKernel_nonneg (t : ℝ) : 0 ≤ smoothMixKernel t := by
  by_cases ht : |t| ≤ 1
  · rw [smoothMixKernel_of_abs_le ht]; positivity
  · simp [smoothMixKernel_def, ht]

/-- Evenness of `smoothMixKernel`. -/
theorem smoothMixKernel_even (t : ℝ) : smoothMixKernel (-t) = smoothMixKernel t := by
  simp [smoothMixKernel_def, abs_neg]

/-- `smoothMixKernel` vanishes whenever `|t| ≥ 1`. -/
theorem smoothMixKernel_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) :
    smoothMixKernel t = 0 := by
  rcases eq_or_lt_of_le ht with h | h
  · simp [smoothMixKernel_def, h]
  · simp [smoothMixKernel_def, not_le.mpr h]

/-- Positivity locus of `smoothMixKernel`: `0 < smoothMixKernel t ↔ t ≠ 0 ∧ |t| < 1`. -/
theorem smoothMixKernel_pos_iff (t : ℝ) :
    0 < smoothMixKernel t ↔ t ≠ 0 ∧ |t| < 1 := by
  constructor
  · intro ht
    have hlt : |t| < 1 := by
      by_contra hge
      exact ht.ne' (smoothMixKernel_eq_zero_of_one_le (not_lt.mp hge))
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp [smoothMixKernel_def] at ht
    exact ⟨ht0, hlt⟩
  · rintro ⟨ht0, ht1⟩
    rw [smoothMixKernel_of_abs_le ht1.le]
    have ha : 0 < |t| := abs_pos.mpr ht0
    have hb : 0 < 1 - |t| := sub_pos.mpr ht1
    positivity

private lemma one_lt_abs_of_notMem_Icc {t : ℝ} (ht : t ∉ Set.Icc (-1 : ℝ) 1) : 1 < |t| := by
  rw [Set.mem_Icc] at ht
  push Not at ht
  by_cases hlt : t < -1
  · rw [abs_of_neg (by linarith)]; linarith
  · exact lt_abs.mpr (Or.inl (ht (not_lt.mp hlt)))

private lemma support_smoothMixKernel_subset :
    Function.support smoothMixKernel ⊆ Set.Icc (-1 : ℝ) 1 :=
  fun _ ht ↦ by_contra fun hmem ↦
    ht (smoothMixKernel_eq_zero_of_one_le (one_lt_abs_of_notMem_Icc hmem).le)

/-- The topological support of `smoothMixKernel` is contained in `[-1, 1]`. -/
theorem tsupport_smoothMixKernel_subset :
    tsupport smoothMixKernel ⊆ Set.Icc (-1 : ℝ) 1 :=
  closure_minimal support_smoothMixKernel_subset isClosed_Icc

/-- `smoothMixKernel` has compact support. -/
theorem hasCompactSupport_smoothMixKernel : HasCompactSupport smoothMixKernel :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_smoothMixKernel_subset

/-- Continuity of `smoothMixKernel`. -/
@[fun_prop]
theorem continuous_smoothMixKernel : Continuous smoothMixKernel := by
  have hfn : smoothMixKernel = fun t ↦ 84 * (min |t| 1) ^ 5 * (1 - min |t| 1) ^ 2 :=
    funext smoothMixKernel_eq_min
  rw [hfn]
  fun_prop

/-- Explicit derivative formula for `smoothMixKernel`, matching `84 * t ^ 4 * (1 - t) * (5 - 7 * t)`
on `(0, 1)`, odd on `(-1, 0)`, and `0` elsewhere. -/
def smoothMixKernelDeriv (t : ℝ) : ℝ :=
  if |t| ≤ 1 then 84 * t ^ 3 * |t| * (1 - |t|) * (5 - 7 * |t|) else 0

/-- Definitional unfolding of `smoothMixKernelDeriv`. -/
theorem smoothMixKernelDeriv_def (t : ℝ) :
    smoothMixKernelDeriv t =
      if |t| ≤ 1 then 84 * t ^ 3 * |t| * (1 - |t|) * (5 - 7 * |t|) else 0 := rfl

private lemma smoothMixKernelDeriv_of_abs_le {t : ℝ} (ht : |t| ≤ 1) :
    smoothMixKernelDeriv t = 84 * t ^ 3 * |t| * (1 - |t|) * (5 - 7 * |t|) := by
  simp [smoothMixKernelDeriv_def, ht]

/-- On `[0, 1]`, `smoothMixKernelDeriv t = 84 * t ^ 4 * (1 - t) * (5 - 7 * t)`. -/
theorem smoothMixKernelDeriv_of_nonneg_of_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    smoothMixKernelDeriv t = 84 * t ^ 4 * (1 - t) * (5 - 7 * t) := by
  have habs : |t| = t := abs_of_nonneg ht0
  rw [smoothMixKernelDeriv_of_abs_le (by rw [habs]; exact ht1), habs]
  ring

/-- Oddness of `smoothMixKernelDeriv`. -/
theorem smoothMixKernelDeriv_neg (t : ℝ) :
    smoothMixKernelDeriv (-t) = -smoothMixKernelDeriv t := by
  by_cases ht : |t| ≤ 1
  · simp only [smoothMixKernelDeriv_def, abs_neg, ht, ↓reduceIte]; ring
  · simp [smoothMixKernelDeriv_def, abs_neg, ht]

/-- `smoothMixKernelDeriv` vanishes whenever `|t| ≥ 1`. -/
theorem smoothMixKernelDeriv_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) :
    smoothMixKernelDeriv t = 0 := by
  rcases eq_or_lt_of_le ht with h | h
  · simp [smoothMixKernelDeriv_def, h]
  · simp [smoothMixKernelDeriv_def, not_le.mpr h]

private lemma smoothMixKernelDeriv_eq_min (t : ℝ) :
    smoothMixKernelDeriv t =
      84 * t ^ 3 * min |t| 1 * (1 - min |t| 1) * (5 - 7 * min |t| 1) := by
  by_cases ht : |t| ≤ 1
  · simp [smoothMixKernelDeriv_def, ht]
  · have hlt : 1 ≤ |t| := (lt_of_not_ge ht).le
    simp [smoothMixKernelDeriv_def, ht, min_eq_right hlt]

/-- Continuity of `smoothMixKernelDeriv`. -/
@[fun_prop]
theorem continuous_smoothMixKernelDeriv : Continuous smoothMixKernelDeriv := by
  have hfn : smoothMixKernelDeriv =
      fun t ↦ 84 * t ^ 3 * min |t| 1 * (1 - min |t| 1) * (5 - 7 * min |t| 1) :=
    funext smoothMixKernelDeriv_eq_min
  rw [hfn]
  fun_prop

private lemma hasDerivAt_smoothMixKernel_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt smoothMixKernel (smoothMixKernelDeriv t) t := by
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · rcases eq_or_lt_of_le ht with rfl | ht0
    · rw [smoothMixKernelDeriv_of_nonneg_of_le_one le_rfl zero_le_one]
      norm_num
      rw [hasDerivAt_iff_tendsto_slope]
      have hbound : ∀ x : ℝ, ‖slope smoothMixKernel 0 x‖ ≤ 84 * |x| ^ 4 := by
        intro x
        rw [slope_def_field, show smoothMixKernel 0 = 0 by simp [smoothMixKernel_def], sub_zero,
          sub_zero, Real.norm_eq_abs, abs_div]
        by_cases hx0 : x = 0
        · subst hx0; simp
        · by_cases hx1 : |x| ≤ 1
          · rw [smoothMixKernel_of_abs_le hx1, abs_of_nonneg (by positivity)]
            have hpow : 84 * |x| ^ 5 * (1 - |x|) ^ 2 / |x| = 84 * |x| ^ 4 * (1 - |x|) ^ 2 := by
              have ha : |x| ≠ 0 := abs_ne_zero.mpr hx0
              field_simp
            rw [hpow]
            have hsq : (1 - |x|) ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
            nlinarith [pow_nonneg (abs_nonneg x) 4]
          · rw [smoothMixKernel_eq_zero_of_one_le (lt_of_not_ge hx1).le, abs_zero, zero_div]
            positivity
      have htend : Tendsto (fun x : ℝ ↦ 84 * |x| ^ 4) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Continuous fun x : ℝ ↦ 84 * |x| ^ 4 := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun x ↦ norm_nonneg _) hbound htend
    · have hev : smoothMixKernel =ᶠ[𝓝 t] fun x : ℝ ↦ 84 * x ^ 5 * (1 - x) ^ 2 := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with x hx
        have hxabs : |x| = x := abs_of_pos hx.1
        rw [smoothMixKernel_of_abs_le (by rw [hxabs]; exact hx.2.le), hxabs]
      have hpoly : HasDerivAt (fun x : ℝ ↦ 84 * x ^ 5 * (1 - x) ^ 2)
          (84 * (5 * t ^ 4) * (1 - t) ^ 2 + 84 * t ^ 5 * (2 * (1 - t) ^ 1 * (-1))) t := by
        have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
        have hsq : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - t) ^ 1 * (-1)) t :=
          (hasDerivAt_pow 2 (1 - t)).comp t hlin
        exact ((hasDerivAt_pow 5 t).const_mul 84).mul hsq
      have hderiv_eq :
          84 * (5 * t ^ 4) * (1 - t) ^ 2 + 84 * t ^ 5 * (2 * (1 - t) ^ 1 * (-1)) =
            smoothMixKernelDeriv t := by
        rw [smoothMixKernelDeriv_of_nonneg_of_le_one ht0.le ht1.le]
        ring
      exact (hpoly.congr_of_eventuallyEq hev).congr_deriv hderiv_eq
  · rw [smoothMixKernelDeriv_of_nonneg_of_le_one zero_le_one le_rfl]
    norm_num
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · have hev : slope smoothMixKernel 1 =ᶠ[𝓝[<] 1] fun x : ℝ ↦ -84 * x ^ 5 * (1 - x) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
        have hxabs : |x| = x := abs_of_pos hx.1
        rw [slope_def_field, show smoothMixKernel 1 = 0 by simp [smoothMixKernel_def], sub_zero,
          smoothMixKernel_of_abs_le (by rw [hxabs]; exact hx.2.le), hxabs]
        have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx.2.ne
        field_simp
        ring
      have hc : Continuous fun x : ℝ ↦ -84 * x ^ 5 * (1 - x) := by fun_prop
      have htend : Tendsto (fun x : ℝ ↦ -84 * x ^ 5 * (1 - x)) (𝓝[<] 1) (𝓝 0) := by
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      exact htend.congr' hev.symm
    · have hev : slope smoothMixKernel 1 =ᶠ[𝓝[>] 1] fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x (hx : (1 : ℝ) < x)
        have hxgt : 1 < |x| := lt_of_lt_of_le hx (le_abs_self x)
        rw [slope_def_field, show smoothMixKernel 1 = 0 by simp [smoothMixKernel_def],
          smoothMixKernel_eq_zero_of_one_le hxgt.le, sub_zero, zero_div]
      exact tendsto_const_nhds.congr' hev.symm
  · have hev : smoothMixKernel =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht1] with x hx
      exact smoothMixKernel_eq_zero_of_one_le (hx.le.trans (le_abs_self x))
    have hzero : smoothMixKernelDeriv t = 0 :=
      smoothMixKernelDeriv_eq_zero_of_one_le (ht1.le.trans (le_abs_self t))
    rw [hzero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

/-- `smoothMixKernel` is everywhere differentiable with derivative `smoothMixKernelDeriv`. -/
theorem hasDerivAt_smoothMixKernel (t : ℝ) :
    HasDerivAt smoothMixKernel (smoothMixKernelDeriv t) t := by
  by_cases ht : 0 ≤ t
  · exact hasDerivAt_smoothMixKernel_of_nonneg ht
  · have hneg : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
    have hcomp := (hasDerivAt_smoothMixKernel_of_nonneg hneg).comp t (hasDerivAt_neg t)
    have hfun : (fun x ↦ smoothMixKernel (-x)) = smoothMixKernel :=
      funext smoothMixKernel_even
    have hval : smoothMixKernelDeriv (-t) * -1 = smoothMixKernelDeriv t := by
      rw [smoothMixKernelDeriv_neg]
      ring
    exact hval ▸ hfun ▸ hcomp

/-- The derivative of `smoothMixKernel` equals `smoothMixKernelDeriv`. -/
theorem deriv_smoothMixKernel_eq (t : ℝ) :
    deriv smoothMixKernel t = smoothMixKernelDeriv t :=
  (hasDerivAt_smoothMixKernel t).deriv

/-- `smoothMixKernel` is continuously differentiable (`C¹`). -/
theorem contDiff_smoothMixKernel_one : ContDiff ℝ 1 smoothMixKernel := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothMixKernel t).differentiableAt, ?_⟩
  have hd : deriv smoothMixKernel = smoothMixKernelDeriv := funext deriv_smoothMixKernel_eq
  rw [hd]
  exact continuous_smoothMixKernelDeriv

/-- Wherever `smoothMixKernel t = 0`, its derivative `deriv smoothMixKernel t` also vanishes. -/
theorem deriv_smoothMixKernel_eq_zero_of_eq_zero {t : ℝ} (ht : smoothMixKernel t = 0) :
    deriv smoothMixKernel t = 0 := by
  rw [deriv_smoothMixKernel_eq]
  by_cases h1 : 1 ≤ |t|
  · exact smoothMixKernelDeriv_eq_zero_of_one_le h1
  · have hlt : |t| < 1 := lt_of_not_ge h1
    rw [smoothMixKernel_of_abs_le hlt.le] at ht
    have hsub : 1 - |t| ≠ 0 := (sub_pos.mpr hlt).ne'
    have habs0 : |t| = 0 := by
      rcases mul_eq_zero.mp ht with h | h
      · rcases mul_eq_zero.mp h with h84 | hpow
        · norm_num at h84
        · exact eq_zero_of_pow_eq_zero hpow
      · exact absurd (eq_zero_of_pow_eq_zero h) hsub
    have ht0 : t = 0 := abs_eq_zero.mp habs0
    subst ht0
    simp [smoothMixKernelDeriv_def]

/-! ### 2. Moments and Fisher information of `smoothMixKernel` -/

private lemma integral_Icc_even_eq_two_mul {f : ℝ → ℝ} (hcont : Continuous f)
    (heven : ∀ t, f (-t) = f t) :
    ∫ t in Set.Icc (-1 : ℝ) 1, f t = 2 * ∫ t in (0 : ℝ)..1, f t := by
  have hint1 : IntervalIntegrable f volume (-1) 0 := hcont.intervalIntegrable (-1) 0
  have hint2 : IntervalIntegrable f volume 0 1 := hcont.intervalIntegrable 0 1
  calc
    ∫ t in Set.Icc (-1 : ℝ) 1, f t = ∫ t in Set.Ioc (-1 : ℝ) 1, f t := integral_Icc_eq_integral_Ioc
    _ = ∫ t in (-1 : ℝ)..1, f t := (intervalIntegral.integral_of_le (by norm_num)).symm
    _ = (∫ t in (-1 : ℝ)..0, f t) + ∫ t in (0 : ℝ)..1, f t :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    _ = (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, f t := by
      have hneg : ∫ t in (-1 : ℝ)..0, f t = ∫ t in (0 : ℝ)..1, f t := by
        calc
          ∫ t in (-1 : ℝ)..0, f t = ∫ t in (-1 : ℝ)..0, f (-t) :=
            intervalIntegral.integral_congr fun t _ ↦ (heven t).symm
          _ = ∫ t in (-0 : ℝ)..-(-1), f t := intervalIntegral.integral_comp_neg f
          _ = ∫ t in (0 : ℝ)..1, f t := by norm_num
      rw [hneg]
    _ = 2 * ∫ t in (0 : ℝ)..1, f t := by ring

private lemma integral_even_Icc_one {f : ℝ → ℝ} (hcont : Continuous f)
    (heven : ∀ t, f (-t) = f t) (hsupp : ∀ t, t ∉ Set.Icc (-1 : ℝ) 1 → f t = 0) :
    ∫ t : ℝ, f t = 2 * ∫ t in (0 : ℝ)..1, f t := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  exact integral_Icc_even_eq_two_mul hcont heven

/-- `smoothMixKernel` is integrable on `ℝ`. -/
theorem integrable_smoothMixKernel : Integrable smoothMixKernel :=
  continuous_smoothMixKernel.integrable_of_hasCompactSupport hasCompactSupport_smoothMixKernel

/-- Normalization: `∫ t, smoothMixKernel t = 1`. -/
theorem integral_smoothMixKernel : ∫ t : ℝ, smoothMixKernel t = 1 := by
  have hsupp : ∀ t, t ∉ Set.Icc (-1 : ℝ) 1 → smoothMixKernel t = 0 :=
    fun t ht ↦ Function.notMem_support.mp fun h ↦ ht (support_smoothMixKernel_subset h)
  rw [integral_even_Icc_one continuous_smoothMixKernel smoothMixKernel_even hsupp]
  have hanti : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ 84 * (x ^ 6 / 6 - 2 * x ^ 7 / 7 + x ^ 8 / 8))
        (smoothMixKernel t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at ht
    have hpoly : HasDerivAt (fun x : ℝ ↦ 84 * (x ^ 6 / 6 - 2 * x ^ 7 / 7 + x ^ 8 / 8))
        (84 * ((6 * t ^ 5) / 6 - 2 * (7 * t ^ 6) / 7 + (8 * t ^ 7) / 8)) t := by
      have h1 := ((hasDerivAt_pow 6 t).div_const 6).sub
        (((hasDerivAt_pow 7 t).const_mul 2).div_const 7)
      exact (h1.add ((hasDerivAt_pow 8 t).div_const 8)).const_mul 84
    have hval : 84 * ((6 * t ^ 5) / 6 - 2 * (7 * t ^ 6) / 7 + (8 * t ^ 7) / 8) =
        smoothMixKernel t := by
      have habs : |t| = t := abs_of_nonneg ht.1
      rw [smoothMixKernel_of_abs_le (by rw [habs]; exact ht.2), habs]
      ring
    exact hpoly.congr_deriv hval
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
    (continuous_smoothMixKernel.intervalIntegrable 0 1)]
  norm_num

/-- Integrability of `t ↦ |t| * smoothMixKernel t`. -/
theorem integrable_abs_mul_smoothMixKernel :
    Integrable (fun t : ℝ ↦ |t| * smoothMixKernel t) := by
  have hcont : Continuous fun t : ℝ ↦ |t| * smoothMixKernel t := by fun_prop
  exact hcont.integrable_of_hasCompactSupport hasCompactSupport_smoothMixKernel.mul_left

/-- First absolute moment: `∫ t, |t| * smoothMixKernel t = 2 / 3`. -/
theorem integral_abs_mul_smoothMixKernel :
    ∫ t : ℝ, |t| * smoothMixKernel t = 2 / 3 := by
  have hcont : Continuous fun t : ℝ ↦ |t| * smoothMixKernel t := by fun_prop
  have heven : ∀ t : ℝ, |-t| * smoothMixKernel (-t) = |t| * smoothMixKernel t := by
    intro t; simp [abs_neg, smoothMixKernel_even]
  have hsupp : ∀ t : ℝ, t ∉ Set.Icc (-1 : ℝ) 1 → |t| * smoothMixKernel t = 0 := by
    intro t ht
    have h0 : smoothMixKernel t = 0 :=
      Function.notMem_support.mp fun h ↦ ht (support_smoothMixKernel_subset h)
    simp [h0]
  rw [integral_even_Icc_one hcont heven hsupp]
  have hanti : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ 84 * (x ^ 7 / 7 - 2 * x ^ 8 / 8 + x ^ 9 / 9))
        (|t| * smoothMixKernel t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at ht
    have hpoly : HasDerivAt (fun x : ℝ ↦ 84 * (x ^ 7 / 7 - 2 * x ^ 8 / 8 + x ^ 9 / 9))
        (84 * ((7 * t ^ 6) / 7 - 2 * (8 * t ^ 7) / 8 + (9 * t ^ 8) / 9)) t := by
      have h1 := ((hasDerivAt_pow 7 t).div_const 7).sub
        (((hasDerivAt_pow 8 t).const_mul 2).div_const 8)
      exact (h1.add ((hasDerivAt_pow 9 t).div_const 9)).const_mul 84
    have hval : 84 * ((7 * t ^ 6) / 7 - 2 * (8 * t ^ 7) / 8 + (9 * t ^ 8) / 9) =
        |t| * smoothMixKernel t := by
      have habs : |t| = t := abs_of_nonneg ht.1
      rw [smoothMixKernel_of_abs_le (by rw [habs]; exact ht.2), habs]
      ring
    exact hpoly.congr_deriv hval
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (hcont.intervalIntegrable 0 1)]
  norm_num

private def smoothMixFisherPoly (t : ℝ) : ℝ :=
  84 * |t| ^ 3 * (5 - 7 * |t|) ^ 2

private lemma continuous_smoothMixFisherPoly : Continuous smoothMixFisherPoly := by
  unfold smoothMixFisherPoly; fun_prop

private lemma deriv_sq_div_eq_fisherPoly {t : ℝ} (ht : 0 < smoothMixKernel t) :
    deriv smoothMixKernel t ^ 2 / smoothMixKernel t = smoothMixFisherPoly t := by
  obtain ⟨ht0, ht1⟩ := (smoothMixKernel_pos_iff t).mp ht
  rw [deriv_smoothMixKernel_eq, smoothMixKernelDeriv_of_abs_le ht1.le,
    smoothMixKernel_of_abs_le ht1.le, smoothMixFisherPoly]
  have ha : |t| ≠ 0 := abs_ne_zero.mpr ht0
  have hb : 1 - |t| ≠ 0 := (sub_pos.mpr ht1).ne'
  have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  calc
    (84 * t ^ 3 * |t| * (1 - |t|) * (5 - 7 * |t|)) ^ 2 / (84 * |t| ^ 5 * (1 - |t|) ^ 2)
      = 84 ^ 2 * (t ^ 2) ^ 3 * |t| ^ 2 * (1 - |t|) ^ 2 * (5 - 7 * |t|) ^ 2 /
          (84 * |t| ^ 5 * (1 - |t|) ^ 2) := by ring
    _ = 84 ^ 2 * (|t| ^ 2) ^ 3 * |t| ^ 2 * (1 - |t|) ^ 2 * (5 - 7 * |t|) ^ 2 /
          (84 * |t| ^ 5 * (1 - |t|) ^ 2) := by rw [hsq]
    _ = 84 * |t| ^ 3 * (5 - 7 * |t|) ^ 2 := by field_simp

private lemma posSet_ae_eq_Icc :
    {t : ℝ | 0 < smoothMixKernel t} =ᵐ[volume] Set.Icc (-1 : ℝ) 1 := by
  have hsub : {t : ℝ | 0 < smoothMixKernel t} ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun _ ht ↦ support_smoothMixKernel_subset (ne_of_gt ht)
  have hdiff : Set.Icc (-1 : ℝ) 1 \ {t : ℝ | 0 < smoothMixKernel t} ⊆ ({-1, 0, 1} : Set ℝ) := by
    rintro t ⟨htIcc, htnot⟩
    rw [Set.mem_Icc] at htIcc
    rw [Set.mem_ofPred_eq, smoothMixKernel_pos_iff] at htnot
    push Not at htnot
    by_cases ht0 : t = 0
    · simp [ht0]
    · have habs : |t| = 1 := le_antisymm (abs_le.mpr htIcc) (htnot ht0)
      rcases abs_eq zero_le_one |>.mp habs with rfl | rfl <;> simp
  have hfin : ({-1, 0, 1} : Set ℝ).Finite := by simp
  have hnull : volume (Set.Icc (-1 : ℝ) 1 \ {t : ℝ | 0 < smoothMixKernel t}) = 0 :=
    measure_mono_null hdiff (hfin.measure_zero volume)
  rw [MeasureTheory.ae_eq_set]
  refine ⟨?_, hnull⟩
  rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]

private lemma integral_Icc_fisherPoly :
    ∫ t in Set.Icc (-1 : ℝ) 1, smoothMixFisherPoly t = 70 := by
  have heven : ∀ t : ℝ, smoothMixFisherPoly (-t) = smoothMixFisherPoly t := by
    intro t; simp [smoothMixFisherPoly, abs_neg]
  rw [integral_Icc_even_eq_two_mul continuous_smoothMixFisherPoly heven]
  have hanti : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ 84 * (25 * x ^ 4 / 4 - 70 * x ^ 5 / 5 + 49 * x ^ 6 / 6))
        (smoothMixFisherPoly t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at ht
    have hpoly : HasDerivAt (fun x : ℝ ↦ 84 * (25 * x ^ 4 / 4 - 70 * x ^ 5 / 5 + 49 * x ^ 6 / 6))
        (84 * (25 * (4 * t ^ 3) / 4 - 70 * (5 * t ^ 4) / 5 + 49 * (6 * t ^ 5) / 6)) t := by
      have h1 := (((hasDerivAt_pow 4 t).const_mul 25).div_const 4).sub
        (((hasDerivAt_pow 5 t).const_mul 70).div_const 5)
      exact (h1.add (((hasDerivAt_pow 6 t).const_mul 49).div_const 6)).const_mul 84
    have hval : 84 * (25 * (4 * t ^ 3) / 4 - 70 * (5 * t ^ 4) / 5 + 49 * (6 * t ^ 5) / 6) =
        smoothMixFisherPoly t := by
      rw [smoothMixFisherPoly, abs_of_nonneg ht.1]
      ring
    exact hpoly.congr_deriv hval
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
    (continuous_smoothMixFisherPoly.intervalIntegrable 0 1)]
  norm_num

/-- Fisher information integral on `{t | 0 < smoothMixKernel t}`. -/
theorem integral_deriv_smoothMixKernel_sq_div :
    ∫ t in {t : ℝ | 0 < smoothMixKernel t},
      deriv smoothMixKernel t ^ 2 / smoothMixKernel t = 70 := by
  have hcongr : ∫ t in {t : ℝ | 0 < smoothMixKernel t},
      deriv smoothMixKernel t ^ 2 / smoothMixKernel t =
      ∫ t in {t : ℝ | 0 < smoothMixKernel t}, smoothMixFisherPoly t :=
    setIntegral_congr_fun (isOpen_lt continuous_const continuous_smoothMixKernel).measurableSet
      fun t ht ↦ deriv_sq_div_eq_fisherPoly ht
  rw [hcongr, Measure.restrict_congr_set posSet_ae_eq_Icc, integral_Icc_fisherPoly]

private lemma fisherIntegrand_ae_eq_indicator :
    (fun t : ℝ ↦
      if 0 < smoothMixKernel t then deriv smoothMixKernel t ^ 2 / smoothMixKernel t else 0)
      =ᵐ[volume] (Set.Icc (-1 : ℝ) 1).indicator smoothMixFisherPoly := by
  have hdiff := posSet_ae_eq_Icc
  rw [MeasureTheory.ae_eq_set] at hdiff
  have h1 : ∀ᵐ t ∂volume, t ∉ {t : ℝ | 0 < smoothMixKernel t} \ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact hdiff.1
  have h2 : ∀ᵐ t ∂volume, t ∉ Set.Icc (-1 : ℝ) 1 \ {t : ℝ | 0 < smoothMixKernel t} := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact hdiff.2
  filter_upwards [h1, h2] with t ht1 ht2
  by_cases hpos : 0 < smoothMixKernel t
  · have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := by
      by_contra hnot
      exact ht1 ⟨hpos, hnot⟩
    simp [hpos, hmem, deriv_sq_div_eq_fisherPoly hpos]
  · have hnot : t ∉ Set.Icc (-1 : ℝ) 1 := fun hmem ↦ ht2 ⟨hmem, hpos⟩
    simp [hpos, hnot]

/-- Integrability of the Fisher information integrand on `ℝ`. -/
theorem integrable_if_deriv_smoothMixKernel_sq_div :
    Integrable fun t : ℝ ↦
      if 0 < smoothMixKernel t then deriv smoothMixKernel t ^ 2 / smoothMixKernel t else 0 := by
  have hind : Integrable ((Set.Icc (-1 : ℝ) 1).indicator smoothMixFisherPoly) :=
    continuous_smoothMixFisherPoly.integrableOn_Icc.integrable_indicator measurableSet_Icc
  exact hind.congr fisherIntegrand_ae_eq_indicator.symm

/-- Global Fisher information integral on `ℝ` (vanishing outside `{t | 0 < smoothMixKernel t}`). -/
theorem integral_if_deriv_smoothMixKernel_sq_div :
    ∫ t : ℝ,
      (if 0 < smoothMixKernel t then deriv smoothMixKernel t ^ 2 / smoothMixKernel t else 0) =
      70 := by
  have hind :
      (fun t : ℝ ↦
        if 0 < smoothMixKernel t then deriv smoothMixKernel t ^ 2 / smoothMixKernel t else 0) =
      {t : ℝ | 0 < smoothMixKernel t}.indicator
        fun t ↦ deriv smoothMixKernel t ^ 2 / smoothMixKernel t := by
    ext t
    by_cases ht : 0 < smoothMixKernel t <;> simp [ht]
  have hopen : MeasurableSet {t : ℝ | 0 < smoothMixKernel t} :=
    (isOpen_lt continuous_const continuous_smoothMixKernel).measurableSet
  rw [hind, integral_indicator hopen, integral_deriv_smoothMixKernel_sq_div]

private lemma support_smoothMixKernelDeriv_subset :
    Function.support smoothMixKernelDeriv ⊆ Set.Icc (-1 : ℝ) 1 :=
  fun _ ht ↦ by_contra fun hmem ↦
    ht (smoothMixKernelDeriv_eq_zero_of_one_le (one_lt_abs_of_notMem_Icc hmem).le)

/-- Integrability of `|deriv smoothMixKernel|`. -/
theorem integrable_abs_deriv_smoothMixKernel :
    Integrable fun t : ℝ ↦ |deriv smoothMixKernel t| := by
  have hfn : (fun t : ℝ ↦ |deriv smoothMixKernel t|) = fun t ↦ |smoothMixKernelDeriv t| := by
    ext t; rw [deriv_smoothMixKernel_eq]
  rw [hfn]
  have hcont : Continuous fun t : ℝ ↦ |smoothMixKernelDeriv t| :=
    continuous_smoothMixKernelDeriv.abs
  have hsupp : Function.support (fun t : ℝ ↦ |smoothMixKernelDeriv t|) ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun t ht ↦ support_smoothMixKernelDeriv_subset fun h ↦ ht (by simp [h])
  exact hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)

private lemma integral_deriv_smoothMixKernel_eq_zero :
    ∫ t : ℝ, deriv smoothMixKernel t = 0 := by
  have hfn : (fun t : ℝ ↦ deriv smoothMixKernel t) = smoothMixKernelDeriv :=
    funext deriv_smoothMixKernel_eq
  have hsupp_compl : ∀ t ∉ Set.Icc (-1 : ℝ) 1, smoothMixKernelDeriv t = 0 :=
    fun t ht ↦ Function.notMem_support.mp fun h ↦ ht (support_smoothMixKernelDeriv_subset h)
  rw [hfn, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_compl,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hanti : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt smoothMixKernel (smoothMixKernelDeriv t) t :=
    fun t _ ↦ hasDerivAt_smoothMixKernel t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
    (continuous_smoothMixKernelDeriv.intervalIntegrable (-1) 1)]
  simp [smoothMixKernel_def]

/-! ### 3. Product density and measure on `Fin n → ℝ` -/

/-- The product smoothing density $\rho(w) = \prod_{i=1}^n \psi(w_i)$ on $\mathbb{R}^n$. -/
def smoothMixDensity (n : ℕ) (w : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, smoothMixKernel (w i)

/-- Definitional unfolding of `smoothMixDensity`. -/
theorem smoothMixDensity_def (n : ℕ) (w : Fin n → ℝ) :
    smoothMixDensity n w = ∏ i : Fin n, smoothMixKernel (w i) := rfl

/-- Nonnegativity of `smoothMixDensity`. -/
theorem smoothMixDensity_nonneg (n : ℕ) (w : Fin n → ℝ) : 0 ≤ smoothMixDensity n w :=
  Finset.prod_nonneg fun i _ ↦ smoothMixKernel_nonneg (w i)

/-- `smoothMixDensity n` vanishes outside the unit cube `[-1, 1]^n`. -/
theorem smoothMixDensity_eq_zero_of_not_mem {n : ℕ} {w : Fin n → ℝ}
    (hw : w ∉ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) :
    smoothMixDensity n w = 0 := by
  rw [Set.mem_pi] at hw
  push Not at hw
  obtain ⟨i, -, hi⟩ := hw
  have hi0 : smoothMixKernel (w i) = 0 :=
    Function.notMem_support.mp fun h ↦ hi (support_smoothMixKernel_subset h)
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi0

private lemma support_smoothMixDensity_subset (n : ℕ) :
    Function.support (smoothMixDensity n) ⊆ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1 :=
  fun _ hw ↦ by_contra fun hmem ↦ hw (smoothMixDensity_eq_zero_of_not_mem hmem)

/-- The topological support of `smoothMixDensity n` is contained in `[-1, 1]^n`. -/
theorem tsupport_smoothMixDensity_subset (n : ℕ) :
    tsupport (smoothMixDensity n) ⊆ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1 :=
  closure_minimal (support_smoothMixDensity_subset n) (isClosed_set_pi fun _ _ ↦ isClosed_Icc)

/-- `smoothMixDensity n` has compact support contained in `[-1, 1]^n`. -/
theorem hasCompactSupport_smoothMixDensity (n : ℕ) :
    HasCompactSupport (smoothMixDensity n) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) (support_smoothMixDensity_subset n)

/-- `smoothMixDensity n` is continuously differentiable (`C¹`) on `ℝⁿ`. -/
theorem contDiff_smoothMixDensity_one (n : ℕ) : ContDiff ℝ 1 (smoothMixDensity n) := by
  unfold smoothMixDensity
  refine contDiff_prod fun i _ ↦ ?_
  have hproj : ContDiff ℝ 1 (fun w : Fin n → ℝ ↦ w i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff
  exact contDiff_smoothMixKernel_one.comp hproj

/-- Continuity of `smoothMixDensity n`. -/
@[fun_prop]
theorem continuous_smoothMixDensity (n : ℕ) : Continuous (smoothMixDensity n) :=
  (contDiff_smoothMixDensity_one n).continuous

/-- Explicit partial derivative of `smoothMixDensity n` along the `j`-th coordinate vector. -/
theorem fderiv_smoothMixDensity_single (n : ℕ) (w : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ (smoothMixDensity n) w (Pi.single j 1) =
      deriv smoothMixKernel (w j) * ∏ i ∈ Finset.univ.erase j, smoothMixKernel (w i) := by
  have hcoord : ∀ i : Fin n, HasFDerivAt (fun x : Fin n → ℝ ↦ smoothMixKernel (x i))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv smoothMixKernel (w i))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)) w := by
    intro i
    have hd : HasDerivAt smoothMixKernel (deriv smoothMixKernel (w i)) (w i) := by
      rw [deriv_smoothMixKernel_eq]
      exact hasDerivAt_smoothMixKernel (w i)
    exact hd.hasFDerivAt.comp w
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
  have hprod : HasFDerivAt (smoothMixDensity n)
      (∑ i ∈ Finset.univ, (∏ k ∈ Finset.univ.erase i, smoothMixKernel (w k)) •
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv smoothMixKernel (w i))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i))) w :=
    HasFDerivAt.finsetProd fun i _ ↦ hcoord i
  rw [hprod.fderiv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.coe_comp, Finset.sum_apply,
    Pi.smul_apply, Function.comp_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The Fréchet derivative of `smoothMixDensity n` vanishes outside `[-1, 1]^n`. -/
theorem fderiv_smoothMixDensity_eq_zero_of_not_mem {n : ℕ} {w : Fin n → ℝ}
    (hw : w ∉ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) :
    fderiv ℝ (smoothMixDensity n) w = 0 := by
  have hopen : IsOpen (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1)ᶜ :=
    (isClosed_set_pi fun _ _ ↦ isClosed_Icc).isOpen_compl
  have hev : smoothMixDensity n =ᶠ[𝓝 w] fun _ : Fin n → ℝ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hw] with x hx
    exact smoothMixDensity_eq_zero_of_not_mem hx
  rw [hev.fderiv_eq]
  exact (hasFDerivAt_const (0 : ℝ) w).fderiv

/-- One-dimensional probability measure with density `smoothMixKernel` wrt Lebesgue measure. -/
def smoothMixCoordMeasure : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (smoothMixKernel t)

/-- Definitional unfolding of `smoothMixCoordMeasure`. -/
theorem smoothMixCoordMeasure_def :
    smoothMixCoordMeasure = volume.withDensity fun t ↦ ENNReal.ofReal (smoothMixKernel t) := rfl

/-- `smoothMixCoordMeasure` is a probability measure. -/
instance instIsProbabilityMeasureSmoothMixCoordMeasure :
    IsProbabilityMeasure smoothMixCoordMeasure := by
  refine ⟨?_⟩
  rw [smoothMixCoordMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_smoothMixKernel
      (ae_of_all _ smoothMixKernel_nonneg),
    integral_smoothMixKernel, ENNReal.ofReal_one]

/-- Integration against `smoothMixCoordMeasure` reduces to Lebesgue integration weighted by
`smoothMixKernel`. -/
theorem integral_smoothMixCoordMeasure (f : ℝ → ℝ) :
    ∫ t, f t ∂smoothMixCoordMeasure = ∫ t, f t * smoothMixKernel t := by
  rw [smoothMixCoordMeasure, TauCeti.Probability.integral_withDensity_ofReal
    continuous_smoothMixKernel.measurable.aemeasurable (ae_of_all _ smoothMixKernel_nonneg)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [smul_eq_mul, mul_comm]

/-- Product probability measure on `Fin n → ℝ` with i.i.d. coordinates of density `ψ`. -/
def smoothMixMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ smoothMixCoordMeasure

/-- `smoothMixMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureSmoothMixMeasure (n : ℕ) :
    IsProbabilityMeasure (smoothMixMeasure n) := by
  unfold smoothMixMeasure
  infer_instance

private lemma smoothMixMeasure_eq_withDensity (n : ℕ) :
    smoothMixMeasure n = volume.withDensity fun w ↦ ENNReal.ofReal (smoothMixDensity n w) := by
  induction n with
  | zero =>
    have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := Measure.volume_pi_eq_dirac 0
    have hsm : smoothMixMeasure 0 = Measure.dirac 0 := Measure.pi_of_empty _ 0
    have hd : (fun w : Fin 0 → ℝ ↦ ENNReal.ofReal (smoothMixDensity 0 w)) = 1 := by
      ext w
      simp [smoothMixDensity_def]
    rw [hsm, hd, withDensity_one, hv]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have mp1 : MeasurePreserving e (smoothMixMeasure (n + 1))
        (smoothMixCoordMeasure.prod (smoothMixMeasure n)) :=
      measurePreserving_piFinSuccAbove (fun _ ↦ smoothMixCoordMeasure) 0
    have mpv : MeasurePreserving e (volume : Measure (Fin (n + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0
    have hm_ker : Measurable fun t : ℝ ↦ ENNReal.ofReal (smoothMixKernel t) := by fun_prop
    have hm_den : Measurable fun v : Fin n → ℝ ↦ ENNReal.ofReal (smoothMixDensity n v) := by
      fun_prop
    have hm_den1 : Measurable fun w : Fin (n + 1) → ℝ ↦
        ENNReal.ofReal (smoothMixDensity (n + 1) w) := by fun_prop
    have hm_prod : Measurable fun p : ℝ × (Fin n → ℝ) ↦
        ENNReal.ofReal (smoothMixKernel p.1) * ENNReal.ofReal (smoothMixDensity n p.2) :=
      (hm_ker.comp measurable_fst).mul (hm_den.comp measurable_snd)
    refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
    have hcomp_meas : Measurable fun p : ℝ × (Fin n → ℝ) ↦ φ (e.symm p) :=
      hφ.comp e.symm.measurable
    calc
      ∫⁻ w, φ w ∂smoothMixMeasure (n + 1)
        = ∫⁻ p, φ (e.symm p) ∂(smoothMixCoordMeasure.prod (smoothMixMeasure n)) :=
          (mp1.symm.lintegral_comp_emb e.symm.measurableEmbedding φ).symm
      _ = ∫⁻ p, φ (e.symm p) ∂((volume.withDensity fun t ↦ ENNReal.ofReal (smoothMixKernel t)).prod
            (volume.withDensity fun v ↦ ENNReal.ofReal (smoothMixDensity n v))) := by
          rw [ih, smoothMixCoordMeasure]
      _ = ∫⁻ p, φ (e.symm p) ∂((volume.prod volume).withDensity fun p ↦
            ENNReal.ofReal (smoothMixKernel p.1) * ENNReal.ofReal (smoothMixDensity n p.2)) := by
          rw [prod_withDensity hm_ker hm_den]
      _ = ∫⁻ p, φ (e.symm p) *
            ENNReal.ofReal (smoothMixDensity (n + 1) (e.symm p)) ∂(volume.prod volume) := by
          rw [lintegral_withDensity_eq_lintegral_mul _ hm_prod hcomp_meas]
          refine lintegral_congr fun p ↦ ?_
          rw [Pi.mul_apply, mul_comm, ← ENNReal.ofReal_mul (smoothMixKernel_nonneg p.1)]
          congr 2
          simp [e, smoothMixDensity_def, Fin.prod_univ_succ]
      _ = ∫⁻ w, φ w * ENNReal.ofReal (smoothMixDensity (n + 1) w) ∂volume := by
          have hfn := mpv.symm.lintegral_comp_emb e.symm.measurableEmbedding
            (fun w ↦ φ w * ENNReal.ofReal (smoothMixDensity (n + 1) w))
          simpa using hfn
      _ = ∫⁻ w, φ w ∂(volume.withDensity fun w ↦ ENNReal.ofReal (smoothMixDensity (n + 1) w)) := by
          rw [lintegral_withDensity_eq_lintegral_mul _ hm_den1 hφ]
          refine lintegral_congr fun w ↦ ?_
          rw [Pi.mul_apply, mul_comm]

/-- Integrability wrt `smoothMixMeasure n` is equivalent to weighted Lebesgue integrability. -/
theorem integrable_smoothMixMeasure_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Fin n → ℝ) → E) :
    Integrable f (smoothMixMeasure n) ↔
      Integrable (fun w ↦ smoothMixDensity n w • f w) := by
  rw [smoothMixMeasure_eq_withDensity n]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (continuous_smoothMixDensity n).measurable.aemeasurable
    (ae_of_all _ (smoothMixDensity_nonneg n))

/-- Vector-valued integration against `smoothMixMeasure n` reduces to weighted Lebesgue
integration. -/
theorem integral_smoothMixMeasure_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Fin n → ℝ) → E) :
    ∫ w, f w ∂smoothMixMeasure n = ∫ w, smoothMixDensity n w • f w := by
  rw [smoothMixMeasure_eq_withDensity n]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (continuous_smoothMixDensity n).measurable.aemeasurable
    (ae_of_all _ (smoothMixDensity_nonneg n)) f

/-- Integration against `smoothMixMeasure n` reduces to Lebesgue integration weighted by
`smoothMixDensity n`. -/
theorem integral_smoothMixMeasure {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∫ w, f w ∂smoothMixMeasure n = ∫ w, f w * smoothMixDensity n w := by
  rw [integral_smoothMixMeasure_smul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [smul_eq_mul, mul_comm]

/-! ### 4. Score variables `ξ_j` and covariance -/

private def singleScore (t : ℝ) : ℝ :=
  if 0 < smoothMixKernel t then -(deriv smoothMixKernel t / smoothMixKernel t) else 0

private lemma measurable_singleScore : Measurable singleScore := by
  unfold singleScore
  have hderiv : Measurable (deriv smoothMixKernel) := by
    rw [show deriv smoothMixKernel = smoothMixKernelDeriv from funext deriv_smoothMixKernel_eq]
    exact continuous_smoothMixKernelDeriv.measurable
  exact (hderiv.div continuous_smoothMixKernel.measurable).neg.ite
    (isOpen_lt continuous_const continuous_smoothMixKernel).measurableSet measurable_const

private lemma singleScore_sq_mul_kernel (t : ℝ) :
    singleScore t ^ 2 * smoothMixKernel t =
      if 0 < smoothMixKernel t then deriv smoothMixKernel t ^ 2 / smoothMixKernel t else 0 := by
  rw [singleScore]
  by_cases ht : 0 < smoothMixKernel t
  · simp only [ht, ↓reduceIte]
    have hne : smoothMixKernel t ≠ 0 := ht.ne'
    field_simp
  · simp [ht]

/-- The $j$-th score variable $\xi_j(w) = -\psi'(w_j)/\psi(w_j)$ on $\{\psi(w_j) > 0\}$ and $0$
elsewhere. -/
def smoothMixScore {n : ℕ} (j : Fin n) (w : Fin n → ℝ) : ℝ :=
  if 0 < smoothMixKernel (w j) then -(deriv smoothMixKernel (w j) / smoothMixKernel (w j)) else 0

private lemma smoothMixScore_eq_singleScore {n : ℕ} (j : Fin n) (w : Fin n → ℝ) :
    smoothMixScore j w = singleScore (w j) := rfl

/-- Measurability of `smoothMixScore j`. -/
@[fun_prop]
theorem measurable_smoothMixScore {n : ℕ} (j : Fin n) : Measurable (smoothMixScore j) :=
  measurable_singleScore.comp (measurable_pi_apply j)

/-- Pointwise gradient-score identity `-∂_j ρ(w) = ξ_j(w) ρ(w)` for every `w : Fin n → ℝ`. -/
theorem neg_fderiv_smoothMixDensity_single {n : ℕ} (j : Fin n) (w : Fin n → ℝ) :
    -fderiv ℝ (smoothMixDensity n) w (Pi.single j 1) =
      smoothMixScore j w * smoothMixDensity n w := by
  rw [fderiv_smoothMixDensity_single]
  by_cases hpos : 0 < smoothMixKernel (w j)
  · simp only [smoothMixScore, hpos, ↓reduceIte]
    rw [smoothMixDensity_def,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ smoothMixKernel (w i)) (Finset.mem_univ j)]
    have hne : smoothMixKernel (w j) ≠ 0 := hpos.ne'
    field_simp
  · have hzero : smoothMixKernel (w j) = 0 :=
      le_antisymm (not_lt.mp hpos) (smoothMixKernel_nonneg (w j))
    have hdzero : deriv smoothMixKernel (w j) = 0 :=
      deriv_smoothMixKernel_eq_zero_of_eq_zero hzero
    simp [smoothMixScore, hpos, hdzero]

/-- Every score variable `smoothMixScore j` belongs to `L²(smoothMixMeasure n)`. -/
theorem memLp_smoothMixScore_two {n : ℕ} (j : Fin n) :
    MemLp (smoothMixScore j) 2 (smoothMixMeasure n) := by
  rw [memLp_two_iff_integrable_sq (measurable_smoothMixScore j).aestronglyMeasurable]
  have hfn : (fun w ↦ smoothMixScore j w ^ 2) = fun w ↦ singleScore (w j) ^ 2 := rfl
  rw [hfn]
  refine integrable_comp_eval (μ := fun _ : Fin n ↦ smoothMixCoordMeasure)
    (f := fun t ↦ singleScore t ^ 2) ?_
  rw [smoothMixCoordMeasure, TauCeti.Probability.integrable_withDensity_ofReal_iff
    continuous_smoothMixKernel.measurable.aemeasurable (ae_of_all _ smoothMixKernel_nonneg)]
  have hmul : (fun t : ℝ ↦ smoothMixKernel t • singleScore t ^ 2) = fun t ↦
      if 0 < smoothMixKernel t then deriv smoothMixKernel t ^ 2 / smoothMixKernel t else 0 := by
    ext t
    rw [smul_eq_mul, mul_comm, singleScore_sq_mul_kernel]
  rw [hmul]
  exact integrable_if_deriv_smoothMixKernel_sq_div

/-- Every score variable `smoothMixScore j` is integrable under `smoothMixMeasure n`. -/
theorem integrable_smoothMixScore {n : ℕ} (j : Fin n) :
    Integrable (smoothMixScore j) (smoothMixMeasure n) :=
  (memLp_smoothMixScore_two j).integrable one_le_two

/-- Zero mean of the score variables: `𝔼[ξ_j(W)] = 0`. -/
theorem integral_smoothMixScore_eq_zero {n : ℕ} (j : Fin n) :
    ∫ w, smoothMixScore j w ∂smoothMixMeasure n = 0 := by
  have hfn : smoothMixScore j = fun w ↦ singleScore (w j) := rfl
  rw [hfn, smoothMixMeasure, integral_comp_eval measurable_singleScore.aestronglyMeasurable,
    integral_smoothMixCoordMeasure]
  have hmul : (fun t : ℝ ↦ singleScore t * smoothMixKernel t) =
      fun t ↦ -deriv smoothMixKernel t := by
    ext t
    rw [singleScore]
    by_cases ht : 0 < smoothMixKernel t
    · simp only [ht, ↓reduceIte]
      have hne : smoothMixKernel t ≠ 0 := ht.ne'
      field_simp
    · have h0 : smoothMixKernel t = 0 :=
        le_antisymm (not_lt.mp ht) (smoothMixKernel_nonneg t)
      simp [ht, deriv_smoothMixKernel_eq_zero_of_eq_zero h0]
  rw [hmul, integral_neg, integral_deriv_smoothMixKernel_eq_zero, neg_zero]

/-- Covariance of the score variables: `𝔼[ξ_i(W) ξ_j(W)] = 70 δ_{ij}`. -/
theorem integral_smoothMixScore_mul {n : ℕ} (i j : Fin n) :
    ∫ w, smoothMixScore i w * smoothMixScore j w ∂smoothMixMeasure n =
      if i = j then 70 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hfn : (fun w ↦ smoothMixScore i w * smoothMixScore i w) =
        fun w ↦ singleScore (w i) ^ 2 := by
      ext w; rw [smoothMixScore_eq_singleScore, sq]
    have haesm : AEStronglyMeasurable (fun t ↦ singleScore t ^ 2) smoothMixCoordMeasure :=
      (measurable_singleScore.pow_const 2).aestronglyMeasurable
    rw [hfn, smoothMixMeasure,
      integral_comp_eval (μ := fun _ : Fin n ↦ smoothMixCoordMeasure)
        (f := fun t ↦ singleScore t ^ 2) haesm,
      integral_smoothMixCoordMeasure]
    simp_rw [singleScore_sq_mul_kernel]
    exact integral_if_deriv_smoothMixKernel_sq_div
  · simp only [hij, ↓reduceIte]
    have hiIndep : iIndepFun (fun k (w : Fin n → ℝ) ↦ w k) (smoothMixMeasure n) :=
      iIndepFun_pi (μ := fun _ ↦ smoothMixCoordMeasure) fun _ ↦ aemeasurable_id
    have hind : smoothMixScore i ⟂ᵢ[smoothMixMeasure n] smoothMixScore j :=
      (hiIndep.indepFun hij).comp measurable_singleScore measurable_singleScore
    rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_smoothMixScore i).aestronglyMeasurable
      (measurable_smoothMixScore j).aestronglyMeasurable]
    change (∫ w, smoothMixScore i w ∂smoothMixMeasure n) *
        (∫ w, smoothMixScore j w ∂smoothMixMeasure n) = 0
    rw [integral_smoothMixScore_eq_zero i, integral_smoothMixScore_eq_zero j, mul_zero]

/-! ### 5. Uniform ternary rounding `⌊U + W⌋` on `{-1, 0, 1}^n` -/

/-- Uniform probability measure on `[0, 1)`. -/
def unitCubeCoordMeasure : Measure ℝ :=
  volume.restrict (Set.Ico 0 1)

/-- Definitional unfolding of `unitCubeCoordMeasure`. -/
theorem unitCubeCoordMeasure_def :
    unitCubeCoordMeasure = volume.restrict (Set.Ico 0 1) := rfl

/-- `unitCubeCoordMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUnitCubeCoordMeasure :
    IsProbabilityMeasure unitCubeCoordMeasure := by
  refine ⟨?_⟩
  rw [unitCubeCoordMeasure, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one]

/-- Uniform probability measure on `[0, 1)^n`. -/
def unitCubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ unitCubeCoordMeasure

/-- `unitCubeMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureUnitCubeMeasure (n : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure n) := by
  unfold unitCubeMeasure
  infer_instance

private lemma unitCubeCoordMeasure_floor_one (w : ℝ) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    unitCubeCoordMeasure {u : ℝ | ⌊u + w⌋ = 1} = ENNReal.ofReal (max w 0) := by
  have hset : Set.Ico (0 : ℝ) 1 ∩ {u : ℝ | ⌊u + w⌋ = 1} =
      if 0 ≤ w then Set.Ico (1 - w) 1 else ∅ := by
    by_cases hw0 : 0 ≤ w
    · simp only [hw0, ↓reduceIte]
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_ofPred_eq, Int.floor_eq_iff,
        Int.cast_one]
      constructor
      · rintro ⟨⟨_, hu1⟩, huw, _⟩; exact ⟨by linarith, hu1⟩
      · rintro ⟨h1w, hu1⟩
        refine ⟨⟨by linarith [hw.2], hu1⟩, by linarith, by linarith [hw.2]⟩
    · simp only [hw0, ↓reduceIte]
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_ofPred_eq, Int.floor_eq_iff,
        Int.cast_one, Set.mem_empty_iff_false, iff_false, not_and]
      intro ⟨_, hu1⟩ huw _
      linarith [not_le.mp hw0]
  have hmeas_one : MeasurableSet {u : ℝ | ⌊u + w⌋ = 1} :=
    measurableSet_eq_fun (Int.measurable_floor.comp (measurable_id.add_const w)) measurable_const
  rw [unitCubeCoordMeasure, Measure.restrict_apply hmeas_one, Set.inter_comm, hset]
  by_cases hw0 : 0 ≤ w
  · simp only [hw0, ↓reduceIte, Real.volume_Ico, sub_sub_cancel, max_eq_left hw0]
  · simp only [hw0, ↓reduceIte, measure_empty, max_eq_right (le_of_not_ge hw0), ENNReal.ofReal_zero]

private lemma unitCubeCoordMeasure_floor_neg_one (w : ℝ) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    unitCubeCoordMeasure {u : ℝ | ⌊u + w⌋ = -1} = ENNReal.ofReal (max (-w) 0) := by
  have hset : Set.Ico (0 : ℝ) 1 ∩ {u : ℝ | ⌊u + w⌋ = -1} =
      if w ≤ 0 then Set.Ico 0 (-w) else ∅ := by
    by_cases hw0 : w ≤ 0
    · simp only [hw0, ↓reduceIte]
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_ofPred_eq, Int.floor_eq_iff,
        Int.cast_neg, Int.cast_one, neg_add_cancel]
      constructor
      · rintro ⟨⟨hu0, _⟩, _, huw⟩; exact ⟨hu0, by linarith⟩
      · rintro ⟨hu0, huw⟩
        refine ⟨⟨hu0, by linarith [hw.1]⟩, by linarith [hw.1], by linarith⟩
    · simp only [hw0, ↓reduceIte]
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_ofPred_eq, Int.floor_eq_iff,
        Int.cast_neg, Int.cast_one, neg_add_cancel, Set.mem_empty_iff_false, iff_false, not_and]
      intro ⟨hu0, _⟩ _ huw
      linarith [not_le.mp hw0]
  have hmeas_neg : MeasurableSet {u : ℝ | ⌊u + w⌋ = -1} :=
    measurableSet_eq_fun (Int.measurable_floor.comp (measurable_id.add_const w)) measurable_const
  rw [unitCubeCoordMeasure, Measure.restrict_apply hmeas_neg, Set.inter_comm, hset]
  by_cases hw0 : w ≤ 0
  · simp only [hw0, ↓reduceIte, Real.volume_Ico, sub_zero, max_eq_left (neg_nonneg.mpr hw0)]
  · simp only [hw0, ↓reduceIte, measure_empty,
      max_eq_right (neg_nonpos.mpr (le_of_not_ge hw0)), ENNReal.ofReal_zero]

private lemma integral_max_neg_eq_pos :
    ∫ w : ℝ, max (-w) 0 * smoothMixKernel w = ∫ w : ℝ, max w 0 * smoothMixKernel w := by
  have hsupp_neg : ∀ w ∉ Set.Icc (-1 : ℝ) 1, max (-w) 0 * smoothMixKernel w = 0 := fun w hw ↦ by
    have hk : smoothMixKernel w = 0 :=
      Function.notMem_support.mp fun h ↦ hw (support_smoothMixKernel_subset h)
    simp [hk]
  have hsupp_pos : ∀ w ∉ Set.Icc (-1 : ℝ) 1, max w 0 * smoothMixKernel w = 0 := fun w hw ↦ by
    have hk : smoothMixKernel w = 0 :=
      Function.notMem_support.mp fun h ↦ hw (support_smoothMixKernel_subset h)
    simp [hk]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_neg,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_pos,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_of_le (by norm_num)]
  calc
    ∫ w in (-1 : ℝ)..1, max (-w) 0 * smoothMixKernel w
      = ∫ w in (-1 : ℝ)..1, max (-w) 0 * smoothMixKernel (-w) :=
        intervalIntegral.integral_congr fun w _ ↦ by rw [smoothMixKernel_even]
    _ = ∫ w in (-1 : ℝ)..1, max w 0 * smoothMixKernel w := by
        rw [intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
          (fun w ↦ max w 0 * smoothMixKernel w)]
        norm_num

private lemma integral_max_pos_mul_kernel :
    ∫ w : ℝ, max w 0 * smoothMixKernel w = 1 / 3 := by
  have hc_pos : Continuous fun w : ℝ ↦ max w 0 * smoothMixKernel w := by fun_prop
  have hc_neg : Continuous fun w : ℝ ↦ max (-w) 0 * smoothMixKernel w := by fun_prop
  have hint_pos : Integrable fun w : ℝ ↦ max w 0 * smoothMixKernel w :=
    hc_pos.integrable_of_hasCompactSupport hasCompactSupport_smoothMixKernel.mul_left
  have hint_neg : Integrable fun w : ℝ ↦ max (-w) 0 * smoothMixKernel w :=
    hc_neg.integrable_of_hasCompactSupport hasCompactSupport_smoothMixKernel.mul_left
  have hsum : (fun w : ℝ ↦ max w 0 * smoothMixKernel w + max (-w) 0 * smoothMixKernel w) =
      fun w : ℝ ↦ |w| * smoothMixKernel w := by
    ext w
    have hmax : max w 0 + max (-w) 0 = |w| := by
      rcases le_total w 0 with hw | hw
      · rw [max_eq_right hw, max_eq_left (neg_nonneg.mpr hw), abs_of_nonpos hw, zero_add]
      · rw [max_eq_left hw, max_eq_right (neg_nonpos.mpr hw), abs_of_nonneg hw, add_zero]
    rw [← add_mul, hmax]
  have hdouble : 2 * ∫ w : ℝ, max w 0 * smoothMixKernel w = 2 / 3 := by
    calc
      2 * ∫ w : ℝ, max w 0 * smoothMixKernel w
        = (∫ w : ℝ, max w 0 * smoothMixKernel w) +
            ∫ w : ℝ, max (-w) 0 * smoothMixKernel w := by rw [integral_max_neg_eq_pos]; ring
      _ = ∫ w : ℝ, (max w 0 * smoothMixKernel w + max (-w) 0 * smoothMixKernel w) :=
          (integral_add hint_pos hint_neg).symm
      _ = ∫ w : ℝ, |w| * smoothMixKernel w := by rw [hsum]
      _ = 2 / 3 := integral_abs_mul_smoothMixKernel
  linarith

private lemma ae_mem_Icc_smoothMixCoordMeasure :
    ∀ᵐ w ∂smoothMixCoordMeasure, w ∈ Set.Icc (-1 : ℝ) 1 := by
  change smoothMixCoordMeasure (Set.Icc (-1 : ℝ) 1)ᶜ = 0
  rw [smoothMixCoordMeasure, withDensity_apply _ (MeasurableSet.compl measurableSet_Icc)]
  have hcongr : ∫⁻ w in (Set.Icc (-1 : ℝ) 1)ᶜ, ENNReal.ofReal (smoothMixKernel w) =
      ∫⁻ _ in (Set.Icc (-1 : ℝ) 1)ᶜ, (0 : ℝ≥0∞) := by
    refine setLIntegral_congr_fun measurableSet_Icc.compl fun w hw ↦ ?_
    have hk : smoothMixKernel w = 0 :=
      Function.notMem_support.mp fun h ↦ hw (support_smoothMixKernel_subset h)
    simp [hk]
  rw [hcongr, lintegral_zero]

private lemma lintegral_smoothMixCoordMeasure_ofReal_max (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hg_nn : ∀ w, 0 ≤ g w) (hg_int : ∫ w : ℝ, g w * smoothMixKernel w = 1 / 3) :
    ∫⁻ w, ENNReal.ofReal (g w) ∂smoothMixCoordMeasure = (3 : ℝ≥0∞)⁻¹ := by
  have hm_ker : Measurable fun t : ℝ ↦ ENNReal.ofReal (smoothMixKernel t) := by fun_prop
  have hm_g : Measurable fun w : ℝ ↦ ENNReal.ofReal (g w) :=
    ENNReal.measurable_ofReal.comp hg_cont.measurable
  rw [smoothMixCoordMeasure, lintegral_withDensity_eq_lintegral_mul _ hm_ker hm_g]
  have hcongr : ∫⁻ w : ℝ, ((fun t ↦ ENNReal.ofReal (smoothMixKernel t)) *
        fun w ↦ ENNReal.ofReal (g w)) w =
      ∫⁻ w : ℝ, ENNReal.ofReal (g w * smoothMixKernel w) := by
    refine lintegral_congr fun w ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (smoothMixKernel_nonneg w), mul_comm]
  have hint : Integrable fun w : ℝ ↦ g w * smoothMixKernel w :=
    (hg_cont.mul continuous_smoothMixKernel).integrable_of_hasCompactSupport
      hasCompactSupport_smoothMixKernel.mul_left
  have hnn : 0 ≤ᵐ[volume] fun w : ℝ ↦ g w * smoothMixKernel w :=
    ae_of_all _ fun w ↦ mul_nonneg (hg_nn w) (smoothMixKernel_nonneg w)
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn, hg_int, one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma prod_coord_floor_eq_of_mem (k : ℤ) (hk : k ∈ ({-1, 0, 1} : Finset ℤ)) :
    (unitCubeCoordMeasure.prod smoothMixCoordMeasure)
      {q : ℝ × ℝ | ⌊q.1 + q.2⌋ = k} = (3 : ℝ≥0∞)⁻¹ := by
  have hmeas_floor : ∀ m : ℤ, MeasurableSet {q : ℝ × ℝ | ⌊q.1 + q.2⌋ = m} := fun m ↦
    measurableSet_eq_fun (Int.measurable_floor.comp (measurable_fst.add measurable_snd))
      measurable_const
  have h_one : (unitCubeCoordMeasure.prod smoothMixCoordMeasure)
      {q : ℝ × ℝ | ⌊q.1 + q.2⌋ = 1} = (3 : ℝ≥0∞)⁻¹ := by
    rw [Measure.prod_apply_symm (hmeas_floor 1)]
    have hae : (fun w ↦ unitCubeCoordMeasure ((fun u ↦ (u, w)) ⁻¹' {q : ℝ × ℝ | ⌊q.1 + q.2⌋ = 1}))
        =ᵐ[smoothMixCoordMeasure] fun w ↦ ENNReal.ofReal (max w 0) := by
      filter_upwards [ae_mem_Icc_smoothMixCoordMeasure] with w hw
      exact unitCubeCoordMeasure_floor_one w hw
    rw [lintegral_congr_ae hae]
    exact lintegral_smoothMixCoordMeasure_ofReal_max (fun w ↦ max w 0)
      (continuous_id.max continuous_const) (fun w ↦ le_max_right w 0) integral_max_pos_mul_kernel
  have h_neg_one : (unitCubeCoordMeasure.prod smoothMixCoordMeasure)
      {q : ℝ × ℝ | ⌊q.1 + q.2⌋ = -1} = (3 : ℝ≥0∞)⁻¹ := by
    rw [Measure.prod_apply_symm (hmeas_floor (-1))]
    have hae : (fun w ↦ unitCubeCoordMeasure ((fun u ↦ (u, w)) ⁻¹' {q : ℝ × ℝ | ⌊q.1 + q.2⌋ = -1}))
        =ᵐ[smoothMixCoordMeasure] fun w ↦ ENNReal.ofReal (max (-w) 0) := by
      filter_upwards [ae_mem_Icc_smoothMixCoordMeasure] with w hw
      exact unitCubeCoordMeasure_floor_neg_one w hw
    rw [lintegral_congr_ae hae]
    exact lintegral_smoothMixCoordMeasure_ofReal_max (fun w ↦ max (-w) 0)
      (continuous_neg.max continuous_const) (fun w ↦ le_max_right (-w) 0)
      (integral_max_neg_eq_pos.trans integral_max_pos_mul_kernel)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact h_neg_one
  · let μp : Measure (ℝ × ℝ) := unitCubeCoordMeasure.prod smoothMixCoordMeasure
    have hbox : ∀ᵐ q ∂μp, q ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      have h1 : ∀ᵐ u ∂unitCubeCoordMeasure, u ∈ Set.Ico (0 : ℝ) 1 := by
        rw [unitCubeCoordMeasure]
        exact ae_restrict_mem measurableSet_Ico
      have hp1 : ∀ᵐ q : ℝ × ℝ ∂μp, q.1 ∈ Set.Ico (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae h1
      have hp2 : ∀ᵐ q : ℝ × ℝ ∂μp, q.2 ∈ Set.Icc (-1 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_snd.ae ae_mem_Icc_smoothMixCoordMeasure
      filter_upwards [hp1, hp2] with q hq1 hq2
      exact ⟨hq1, hq2⟩
    let Sneg := {q : ℝ × ℝ | ⌊q.1 + q.2⌋ = -1}
    let Szero := {q : ℝ × ℝ | ⌊q.1 + q.2⌋ = 0}
    let Sone := {q : ℝ × ℝ | ⌊q.1 + q.2⌋ = 1}
    have hunion : Sneg ∪ Szero ∪ Sone =ᵐ[μp] Set.univ := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by simp, ?_⟩
      refine measure_mono_null (fun q hq ↦ ?_) (ae_iff.mp hbox)
      intro hmem
      have hlo : (-1 : ℝ) ≤ q.1 + q.2 := by linarith [hmem.1.1, hmem.2.1]
      have hhi : q.1 + q.2 < 2 := by linarith [hmem.1.2, hmem.2.2]
      have hfl_lo : (-1 : ℤ) ≤ ⌊q.1 + q.2⌋ := Int.le_floor.mpr (by norm_num; exact hlo)
      have hfl_hi : ⌊q.1 + q.2⌋ < (2 : ℤ) := Int.floor_lt.mpr (by norm_num; exact hhi)
      have hcases : ⌊q.1 + q.2⌋ = -1 ∨ ⌊q.1 + q.2⌋ = 0 ∨ ⌊q.1 + q.2⌋ = 1 := by omega
      rcases hcases with h | h | h
      · exact hq.2 (Or.inl (Or.inl h))
      · exact hq.2 (Or.inl (Or.inr h))
      · exact hq.2 (Or.inr h)
    have hdisj12 : Disjoint Sneg Szero := Set.disjoint_left.mpr fun q h1 h2 ↦ by
      simp only [Sneg, Szero, Set.mem_ofPred_eq] at h1 h2; omega
    have hdisj12_3 : Disjoint (Sneg ∪ Szero) Sone := Set.disjoint_left.mpr fun q h12 h3 ↦ by
      simp only [Set.mem_union, Sneg, Szero, Sone, Set.mem_ofPred_eq] at h12 h3
      rcases h12 with h1 | h2 <;> omega
    have htot : μp (Sneg ∪ Szero ∪ Sone) = 1 := by
      rw [measure_congr hunion, measure_univ]
    rw [measure_union hdisj12_3 (hmeas_floor 1), measure_union hdisj12 (hmeas_floor 0)] at htot
    change μp Sneg + μp Szero + μp Sone = 1 at htot
    rw [h_neg_one, h_one] at htot
    have hsum3 : (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ = 1 := by
      have hmul3 : (3 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      calc
        (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ = 3 * (3 : ℝ≥0∞)⁻¹ := by ring
        _ = 1 := hmul3
    have hcancel : μp Szero + ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹) =
        (3 : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹) := by
      calc
        μp Szero + ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹)
          = (3 : ℝ≥0∞)⁻¹ + μp Szero + (3 : ℝ≥0∞)⁻¹ := by ring
        _ = 1 := htot
        _ = (3 : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹) := by rw [← hsum3]; ring
    have hne : ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr (by norm_num),
        ENNReal.inv_ne_top.mpr (by norm_num)⟩
    exact WithTop.add_right_cancel hne hcancel
  · exact h_one

/-- Product ternary rounding law: for any `ε : Fin n → {-1, 0, 1}`, the probability that
coordinatewise rounding `⌊U + W⌋` equals `ε` is `3⁻ⁿ`. -/
theorem prod_unitCubeMeasure_smoothMixMeasure_floor_eq {n : ℕ}
    (ε : Fin n → ({-1, 0, 1} : Finset ℤ)) :
    ((unitCubeMeasure n).prod (smoothMixMeasure n))
        {p | ∀ j : Fin n, Int.floor (p.1 j + p.2 j) = (ε j : ℤ)} =
      (3 : ℝ≥0∞)⁻¹ ^ n := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin n ↦ unitCubeCoordMeasure.prod smoothMixCoordMeasure)
      ((unitCubeMeasure n).prod (smoothMixMeasure n)) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ ↦ unitCubeCoordMeasure) (fun _ ↦ smoothMixCoordMeasure)
  let S : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {p | ∀ j : Fin n, Int.floor (p.1 j + p.2 j) = (ε j : ℤ)}
  have hS : S = ⋂ j : Fin n, {p : (Fin n → ℝ) × (Fin n → ℝ) | ⌊p.1 j + p.2 j⌋ = (ε j : ℤ)} := by
    ext p; simp [S]
  have hS_meas : MeasurableSet S := by
    rw [hS]
    exact MeasurableSet.iInter fun j ↦ measurableSet_eq_fun
      (Int.measurable_floor.comp (((measurable_pi_apply j).comp measurable_fst).add
        ((measurable_pi_apply j).comp measurable_snd)))
      measurable_const
  have hpre : e ⁻¹' S = Set.pi Set.univ fun j : Fin n ↦ {q : ℝ × ℝ | ⌊q.1 + q.2⌋ = (ε j : ℤ)} := by
    ext x
    simp [e, S, Set.mem_pi, MeasurableEquiv.arrowProdEquivProdArrow]
  rw [← hmp.map_eq, Measure.map_apply e.measurable hS_meas, hpre, Measure.pi_pi]
  simp only [Finset.prod_congr rfl fun j _ ↦
    prod_coord_floor_eq_of_mem (ε j : ℤ) (Finset.coe_mem (ε j))]
  simp [Finset.prod_const]

/-- Real-valued form of the product ternary rounding probability `3⁻ⁿ`. -/
theorem prod_unitCubeMeasure_smoothMixMeasure_floor_real_eq {n : ℕ}
    (ε : Fin n → ({-1, 0, 1} : Finset ℤ)) :
    ((unitCubeMeasure n).prod (smoothMixMeasure n)).real
        {p | ∀ j : Fin n, Int.floor (p.1 j + p.2 j) = (ε j : ℤ)} =
      (3 : ℝ)⁻¹ ^ n := by
  rw [measureReal_def, prod_unitCubeMeasure_smoothMixMeasure_floor_eq, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]

end Papers.arxiv_2610_21445
