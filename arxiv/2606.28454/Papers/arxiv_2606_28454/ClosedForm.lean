module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marouan Mizmizi, Sanzhar Yergaliev, "From
   Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO",
   arXiv:2606.28454 (v1), https://arxiv.org/abs/2606.28454. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2606_28454.Model

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Form Focusing and Steering Gains, Fresnel Identity, and Power Series

Formalization under standard Lean axioms of Theorem 1 (`thm:closedform`), the exact Fresnel
derivative identity (`eq:dnuphi`), the Olver tail estimate (`main.tex:767`), entire power-series
representations for `steeringPhi` and `focusingAmp`, and global monotonicity and upper bounds for
`Real.sineIntegral` and `focusingGain` in `arXiv:2606.28454v1` (Mizmizi and Yergaliev).

## Source correspondence

- `thm:closedform`, `eq:gfoc-cf`, `eq:inner`: `focusingAmp`, `focusingGain`,
  `integral_exp_bilinear_inner`, `fieldIntegral_focusing_eq`, `continuousGain_focusing_eq`.
- `thm:closedform`, `eq:gff-cf`, `eq:phi`, `eq:overlap`, `eq:tri`: `fresnelF`, `steeringPhi`,
  `nuPlusParam`, `nuMinusParam`, `steeringAmp`, `steeringGain`, `integral_triangle_exp_quad`,
  `fieldIntegral_steering_eq`, `continuousGain_steering_eq`, `continuousGain_steering_eq_of_eq`.
- `eq:dnuphi` and `main.tex:767`: `hasDerivAt_mul_steeringPhi`, `mul_steeringPhi_sub_eq_integral`,
  `norm_fresnelF_sub_limit_le`.
- `supplementary.tex:175-188`: `hasSum_steeringPhi`, `hasSum_steeringPhi_re`,
  `hasSum_steeringPhi_im`, `hasSum_sineIntegral`, `hasSum_focusingAmp`, `sineIntegral_pos_of_pos`,
  `sineIntegral_le_sineIntegral_pi`, `sineIntegral_le_const`, `sin_lt_sineIntegral`,
  `strictAntiOn_focusingAmp`, `strictAntiOn_focusingGain`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_2606_28454

/-! ### Part 1: Complex Fresnel Function `fresnelF` -/

/-- Complex Fresnel integral $F(z) = C(z) - i S(z) = \int_0^z e^{-i \pi t^2 / 2}\,dt$. -/
def fresnelF (z : ℝ) : ℂ := (Real.fresnelC z : ℂ) - Complex.I * (Real.fresnelS z : ℂ)

theorem fresnelF_def (z : ℝ) :
    fresnelF z = (Real.fresnelC z : ℂ) - Complex.I * (Real.fresnelS z : ℂ) := rfl
@[simp] theorem fresnelF_zero : fresnelF 0 = 0 := by simp [fresnelF_def]
@[simp] theorem fresnelF_neg (z : ℝ) : fresnelF (-z) = -fresnelF z := by
  simp only [fresnelF_def, Real.fresnelC_neg, Real.fresnelS_neg, Complex.ofReal_neg]; ring
@[fun_prop] theorem continuous_fresnelF : Continuous fresnelF := by unfold fresnelF; fun_prop

private theorem exp_neg_I_mul_ofReal (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Derivative of the complex Fresnel integral: $F'(z) = e^{-i \pi z^2 / 2}$. -/
theorem hasDerivAt_fresnelF (z : ℝ) :
    HasDerivAt fresnelF (Complex.exp (-Complex.I * ((Real.pi / 2 * z ^ 2 : ℝ) : ℂ))) z :=
  ((Real.hasDerivAt_fresnelC z).ofReal_comp.fun_sub
    (((Real.hasDerivAt_fresnelS z).ofReal_comp).const_mul Complex.I)).congr_deriv
    (exp_neg_I_mul_ofReal _).symm

/-- Integral representation $F(z) = \int_0^z e^{-i \pi t^2 / 2}\,dt$. -/
theorem fresnelF_eq_integral (z : ℝ) :
    fresnelF z = ∫ t in (0 : ℝ)..z, Complex.exp (-Complex.I * ((Real.pi / 2 * t ^ 2 : ℝ) : ℂ)) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_fresnelF t)
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-Complex.I * ((Real.pi / 2 * t ^ 2 : ℝ) : ℂ))).intervalIntegrable 0 z)
  rw [fresnelF_zero, sub_zero] at hftc; exact hftc.symm

theorem norm_fresnelF_le {z : ℝ} (hz : 0 ≤ z) : ‖fresnelF z‖ ≤ z := by
  rw [fresnelF_eq_integral]
  calc ‖∫ t in (0 : ℝ)..z, Complex.exp (-Complex.I * ((Real.pi / 2 * t ^ 2 : ℝ) : ℂ))‖
      ≤ ∫ t in (0 : ℝ)..z, ‖Complex.exp (-Complex.I * ((Real.pi / 2 * t ^ 2 : ℝ) : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hz
    _ = ∫ _t in (0 : ℝ)..z, (1 : ℝ) := intervalIntegral.integral_congr fun t _ ↦ by
        rw [show -Complex.I * ((Real.pi / 2 * t ^ 2 : ℝ) : ℂ) =
            Complex.I * ((-(Real.pi / 2 * t ^ 2) : ℝ) : ℂ) by push_cast; ring]
        exact Complex.norm_exp_I_mul_ofReal _
    _ = z := by simp

/-- Limit at $+\infty$: $\lim_{z \to +\infty} F(z) = (1 - i) / 2$. -/
theorem tendsto_fresnelF_atTop : Tendsto fresnelF atTop (𝓝 ((1 - Complex.I) / 2)) := by
  have hlim := ((Complex.continuous_ofReal.tendsto (1 / 2)).comp Real.tendsto_fresnelC_atTop).sub
    (((Complex.continuous_ofReal.tendsto (1 / 2)).comp Real.tendsto_fresnelS_atTop).const_mul
      Complex.I)
  rwa [show ((1 / 2 : ℝ) : ℂ) - Complex.I * ((1 / 2 : ℝ) : ℂ) = (1 - Complex.I) / 2 by
    push_cast; ring] at hlim

/-- Olver stationary-phase tail estimate (`main.tex:767`): for all $z > 0$,
$|F(z) - (1 - i)/2| \le 2 / (\pi z)$. -/
theorem norm_fresnelF_sub_limit_le {z : ℝ} (hz : 0 < z) :
    ‖fresnelF z - (1 - Complex.I) / 2‖ ≤ 2 / (Real.pi * z) := by
  have htail : ∀ R : ℝ, z ≤ R → ‖fresnelF R - fresnelF z‖ ≤ 2 / (Real.pi * z) := fun R hR ↦ by
    rw [show fresnelF R - fresnelF z =
        ∫ t in z..R, Complex.exp (Complex.I * ((-(Real.pi / 2 * t ^ 2) : ℝ) : ℂ)) by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_fresnelF t)
        ((by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-Complex.I * ((Real.pi / 2 * t ^ 2 : ℝ) : ℂ))).intervalIntegrable z R)]
      exact intervalIntegral.integral_congr fun t _ ↦ by congr 1; push_cast; ring]
    let g' : ℝ → ℝ := fun t ↦ -(Real.pi * t)
    have hvdc := MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv_sharp
      (g := fun t : ℝ ↦ -(Real.pi / 2 * t ^ 2)) (g' := g') hR
      (fun t _ ↦ (((hasDerivAt_pow 2 t).const_mul (Real.pi / 2)).congr_deriv (by ring)).neg)
      (by dsimp only [g']; fun_prop)
      (Or.inr fun _ _ _ _ hxy ↦ by dsimp only [g']; nlinarith [Real.pi_pos])
      (fun t ht ↦ neg_ne_zero.mpr (mul_pos Real.pi_pos (hz.trans_le ht.1)).ne')
    rwa [show max |g' z|⁻¹ |g' R|⁻¹ = (Real.pi * z)⁻¹ by
        dsimp only [g']
        rw [abs_neg, abs_neg, abs_of_pos (mul_pos Real.pi_pos hz),
          abs_of_pos (mul_pos Real.pi_pos (hz.trans_le hR)),
          max_eq_left (inv_anti₀ (mul_pos Real.pi_pos hz) (by gcongr))],
      ← div_eq_mul_inv] at hvdc
  rw [norm_sub_rev]
  exact le_of_tendsto (tendsto_fresnelF_atTop.sub_const (fresnelF z)).norm
    ((eventually_ge_atTop z).mono htail)

/-! ### Part 2: Steering Triangle Transform `steeringPhi` -/

/-- Normalized Fresnel transform of the symmetric triangle kernel (`eq:phi`):
$\varphi(\nu) = \sqrt{2/\nu}\,F(\sqrt{2\nu}) - (1 - e^{-i\pi\nu})/(i\pi\nu)$ for $\nu \ne 0$,
with $\varphi(0) = 1$. -/
def steeringPhi (ν : ℝ) : ℂ :=
  if ν = 0 then 1
  else ((Real.sqrt (2 / ν) : ℝ) : ℂ) * fresnelF (Real.sqrt (2 * ν)) -
    (1 - Complex.exp (-Complex.I * ((Real.pi * ν : ℝ) : ℂ))) /
      (Complex.I * ((Real.pi * ν : ℝ) : ℂ))

theorem steeringPhi_def (ν : ℝ) :
    steeringPhi ν = if ν = 0 then 1
      else ((Real.sqrt (2 / ν) : ℝ) : ℂ) * fresnelF (Real.sqrt (2 * ν)) -
        (1 - Complex.exp (-Complex.I * ((Real.pi * ν : ℝ) : ℂ))) /
          (Complex.I * ((Real.pi * ν : ℝ) : ℂ)) := rfl

@[simp] theorem steeringPhi_zero : steeringPhi 0 = 1 := by simp [steeringPhi_def]

theorem steeringPhi_of_ne_zero {ν : ℝ} (hν : ν ≠ 0) :
    steeringPhi ν = ((Real.sqrt (2 / ν) : ℝ) : ℂ) * fresnelF (Real.sqrt (2 * ν)) -
      (1 - Complex.exp (-Complex.I * ((Real.pi * ν : ℝ) : ℂ))) /
        (Complex.I * ((Real.pi * ν : ℝ) : ℂ)) := by simp [steeringPhi_def, hν]

/-- Integral representation of `steeringPhi` (`eq:phi`, `eq:tri`) valid for all $\nu \ge 0$:
$\varphi(\nu) = 2 \int_0^1 (1 - u) e^{-i \pi \nu u^2}\,du$. -/
theorem steeringPhi_eq_integral {ν : ℝ} (hν : 0 ≤ ν) :
    steeringPhi ν =
      2 * ∫ u in (0 : ℝ)..1,
        ((1 - u : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ)) := by
  rcases hν.eq_or_lt with rfl | hνpos
  · have hhalf : ∫ u in (0 : ℝ)..1, (1 - u : ℝ) = 1 / 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun u : ℝ ↦ u).intervalIntegrable 0 1),
        intervalIntegral.integral_const, integral_id]
      norm_num
    simp only [steeringPhi_zero, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
      mul_one, intervalIntegral.integral_ofReal, hhalf]
    push_cast; ring
  · rw [steeringPhi_of_ne_zero hνpos.ne']
    set c : ℝ := Real.sqrt (2 * ν)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos two_pos hνpos)
    have hsqrt_div : Real.sqrt (2 / ν) = 2 / c := by
      rw [eq_div_iff hc_pos.ne', ← Real.sqrt_mul (div_nonneg zero_le_two hν),
        show (2 / ν) * (2 * ν) = 2 ^ 2 by field_simp [hνpos.ne'], Real.sqrt_sq zero_le_two]
    let g : ℝ → ℂ := fun u ↦ ((Real.sqrt (2 / ν) : ℝ) : ℂ) * fresnelF (c * u) +
      Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ)) /
        (Complex.I * ((Real.pi * ν : ℝ) : ℂ))
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (2 * (((1 - u : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ)))) u := fun u ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ ((Real.sqrt (2 / ν) : ℝ) : ℂ) * fresnelF (c * x))
          (2 * Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ))) u := by
        refine ((((hasDerivAt_fresnelF (c * u)).scomp u
          (by simpa using (hasDerivAt_id u).const_mul c))).const_mul _).congr_deriv ?_
        have hcoeff : ((Real.sqrt (2 / ν) : ℝ) : ℂ) * (c : ℂ) = 2 := by
          rw [hsqrt_div]; exact_mod_cast div_mul_cancel₀ (2 : ℝ) hc_pos.ne'
        rw [Complex.real_smul, show Real.pi / 2 * (c * u) ^ 2 = Real.pi * ν * u ^ 2 by
          rw [mul_pow, Real.sq_sqrt (mul_pos two_pos hνpos).le]; ring]
        linear_combination Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ)) * hcoeff
      have h2 : HasDerivAt
          (fun x : ℝ ↦ Complex.exp (-Complex.I * ((Real.pi * ν * x ^ 2 : ℝ) : ℂ)) /
            (Complex.I * ((Real.pi * ν : ℝ) : ℂ)))
          (-2 * (u : ℂ) * Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ))) u := by
        refine (((((hasDerivAt_pow 2 u).const_mul (Real.pi * ν)).ofReal_comp).const_mul
          (-Complex.I)).cexp.div_const _).congr_deriv ?_
        have hpiν : ((Real.pi * ν : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mul_pos Real.pi_pos hνpos).ne'
        field_simp [Complex.I_ne_zero, hpiν]; push_cast; ring
      exact (h1.fun_add h2).congr_deriv (by push_cast; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg_deriv u)
      ((by fun_prop : Continuous fun u : ℝ ↦ 2 * (((1 - u : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ)))).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at hftc
    rw [hftc]; dsimp only [g]
    simp only [mul_one, mul_zero, fresnelF_zero, one_pow, zero_pow (by decide : 2 ≠ 0),
      Complex.ofReal_zero, Complex.exp_zero]; ring

theorem continuousOn_steeringPhi_Ici : ContinuousOn steeringPhi (Ici 0) :=
  (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      ((1 - p.2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi * p.1 * p.2 ^ 2 : ℝ) : ℂ)))
    0 1)).continuousOn.congr fun _ hν ↦ steeringPhi_eq_integral hν

theorem tendsto_steeringPhi_zero : Tendsto steeringPhi (𝓝[≥] 0) (𝓝 1) := by
  simpa [ContinuousWithinAt, steeringPhi_zero] using
    continuousOn_steeringPhi_Ici.continuousWithinAt self_mem_Ici

/-- Exact Fresnel derivative identity (`eq:dnuphi`, `main.tex:760-762`): for all $\nu > 0$,
$\frac{d}{d\nu}[\nu \varphi(\nu)] = F(\sqrt{2\nu}) / \sqrt{2\nu}$. -/
theorem hasDerivAt_mul_steeringPhi {ν : ℝ} (hν : 0 < ν) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) * steeringPhi x)
      (fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ)) ν := by
  let h : ℝ → ℂ := fun x ↦ ((Real.sqrt (2 * x) : ℝ) : ℂ) * fresnelF (Real.sqrt (2 * x)) -
    (1 - Complex.exp (-Complex.I * ((Real.pi * x : ℝ) : ℂ))) / (Complex.I * (Real.pi : ℂ))
  have heq : (fun x : ℝ ↦ (x : ℂ) * steeringPhi x) =ᶠ[𝓝 ν] h := by
    filter_upwards [eventually_gt_nhds hν] with x hx
    dsimp only [h]; rw [steeringPhi_of_ne_zero hx.ne', mul_sub]
    congr 1
    · rw [← mul_assoc]; congr 1
      have hxs : x * Real.sqrt (2 / x) = Real.sqrt (2 * x) := by
        nth_rw 1 [← Real.sqrt_sq hx.le]
        rw [← Real.sqrt_mul (sq_nonneg x), show x ^ 2 * (2 / x) = 2 * x by field_simp [hx.ne']]
      exact_mod_cast hxs
    · push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_pos.ne',
        Complex.ofReal_ne_zero.mpr hx.ne']
  have hz_pos : 0 < Real.sqrt (2 * ν) := Real.sqrt_pos.mpr (mul_pos two_pos hν)
  have hz_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt (2 * x)) (1 / Real.sqrt (2 * ν)) ν :=
    ((Real.hasDerivAt_sqrt (mul_pos two_pos hν).ne').comp ν
      (by simpa using (hasDerivAt_id ν).const_mul 2)).congr_deriv (by field_simp [hz_pos.ne'])
  have h1 : HasDerivAt (fun x : ℝ ↦ ((Real.sqrt (2 * x) : ℝ) : ℂ) * fresnelF (Real.sqrt (2 * x)))
      (fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ) +
        Complex.exp (-Complex.I * ((Real.pi * ν : ℝ) : ℂ))) ν := by
    refine (hz_deriv.ofReal_comp.fun_mul
      ((hasDerivAt_fresnelF (Real.sqrt (2 * ν))).scomp ν hz_deriv)).congr_deriv ?_
    simp only [Function.comp_apply, Complex.real_smul,
      show Real.pi / 2 * Real.sqrt (2 * ν) ^ 2 = Real.pi * ν by
        rw [Real.sq_sqrt (mul_pos two_pos hν).le]; ring]
    have hz_ne : ((Real.sqrt (2 * ν) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
    push_cast; field_simp [hz_ne]
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - Complex.exp (-Complex.I * ((Real.pi * x : ℝ) : ℂ))) /
        (Complex.I * (Real.pi : ℂ)))
      (Complex.exp (-Complex.I * ((Real.pi * ν : ℝ) : ℂ))) ν := by
    have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi ν := by
      simpa using (hasDerivAt_id ν).const_mul Real.pi
    refine (((hasDerivAt_const ν (1 : ℂ)).fun_sub
      (hlin.ofReal_comp.const_mul (-Complex.I)).cexp).div_const _).congr_deriv ?_
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']; ring
  exact ((h1.fun_sub h2).congr_deriv (by ring)).congr_of_eventuallyEq heq

private theorem intervalIntegrable_fresnelF_div_sqrt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun ν : ℝ ↦ fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hcont : ContinuousOn
      (fun ν : ℝ ↦ fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ)) (Ioc a b) :=
    fun ν hν ↦ ContinuousAt.continuousWithinAt <|
      (continuous_fresnelF.comp (Real.continuous_sqrt.comp
        (continuous_const.mul continuous_id))).continuousAt.div
        (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
          (continuous_const.mul continuous_id))).continuousAt
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (ha.trans_lt hν.1))).ne')
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
    (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ν hν
  have hzpos : 0 < Real.sqrt (2 * ν) := Real.sqrt_pos.mpr (mul_pos two_pos (ha.trans_lt hν.1))
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hzpos.le]
  exact (div_le_one hzpos).mpr (norm_fresnelF_le hzpos.le)

/-- Integral form of `eq:dnuphi` on `[a, b]` for all `0 ≤ a ≤ b`:
$b \varphi(b) - a \varphi(a) = \int_a^b F(\sqrt{2\nu}) / \sqrt{2\nu}\,d\nu$. -/
theorem mul_steeringPhi_sub_eq_integral {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b : ℂ) * steeringPhi b - (a : ℂ) * steeringPhi a =
      ∫ ν in a..b, fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun ν ↦ fresnelF (Real.sqrt (2 * ν)) / ((Real.sqrt (2 * ν) : ℝ) : ℂ)
  rcases ha.eq_or_lt with rfl | hapos
  · rcases hab.eq_or_lt with rfl | hbpos
    · simp
    · have hL : Tendsto (fun ε : ℝ ↦ (b : ℂ) * steeringPhi b - (ε : ℂ) * steeringPhi ε)
          (𝓝[>] 0) (𝓝 ((b : ℂ) * steeringPhi b - (0 : ℂ) * steeringPhi 0)) := by
        simpa [steeringPhi_zero] using tendsto_const_nhds.sub
          (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul
            (tendsto_steeringPhi_zero.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)))
      have hprim : ContinuousOn (fun ε : ℝ ↦ ∫ ν in (0 : ℝ)..ε, g ν) (Icc 0 b) := by
        have h := intervalIntegral.continuousOn_primitive_interval'
          (intervalIntegrable_fresnelF_div_sqrt le_rfl hbpos.le) left_mem_uIcc
        rwa [uIcc_of_le hbpos.le] at h
      have hsub : ContinuousOn (fun ε : ℝ ↦ (∫ ν in (0 : ℝ)..b, g ν) - ∫ ν in (0 : ℝ)..ε, g ν)
          (Icc 0 b) := continuousOn_const.sub hprim
      have h0 : Tendsto (fun ε : ℝ ↦ (∫ ν in (0 : ℝ)..b, g ν) - ∫ ν in (0 : ℝ)..ε, g ν)
          (𝓝[>] 0) (𝓝 (∫ ν in (0 : ℝ)..b, g ν)) := by
        simpa [intervalIntegral.integral_same] using
          (hsub.continuousWithinAt (left_mem_Icc.mpr hbpos.le)).mono_left
            (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hbpos) Ioo_subset_Icc_self))
      have hR : Tendsto (fun ε : ℝ ↦ ∫ ν in ε..b, g ν) (𝓝[>] 0) (𝓝 (∫ ν in (0 : ℝ)..b, g ν)) :=
        h0.congr' (by
          filter_upwards [Ioo_mem_nhdsGT hbpos] with ε hε
          exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_fresnelF_div_sqrt le_rfl hε.1.le)
            (intervalIntegrable_fresnelF_div_sqrt hε.1.le hε.2.le))).symm)
      exact tendsto_nhds_unique hL (hR.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hbpos] with ε hε
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun ν hν ↦ hasDerivAt_mul_steeringPhi (hε.1.trans_le ((uIcc_of_le hε.2.le ▸ hν).1)))
          (intervalIntegrable_fresnelF_div_sqrt hε.1.le hε.2.le)))
  · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ν hν ↦ hasDerivAt_mul_steeringPhi (hapos.trans_le ((uIcc_of_le hab ▸ hν).1)))
      (intervalIntegrable_fresnelF_div_sqrt ha hab)).symm

private theorem integral_two_one_sub_mul_pow (k : ℕ) :
    ∫ u in (0 : ℝ)..1, (2 : ℝ) * (1 - u) * u ^ (2 * k) =
      1 / (((k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) := by
  rw [show (fun u : ℝ ↦ (2 : ℝ) * (1 - u) * u ^ (2 * k)) =
      fun u : ℝ ↦ 2 * u ^ (2 * k) - 2 * u ^ (2 * k + 1) by ext u; ring,
    intervalIntegral.integral_sub
      (((continuous_pow (2 * k)).const_mul 2).intervalIntegrable 0 1)
      (((continuous_pow (2 * k + 1)).const_mul 2).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast; field_simp [show (2 * (k : ℝ) + 1) ≠ 0 by positivity,
    show ((k : ℝ) + 1) ≠ 0 by positivity]; ring

/-- Entire power series of `steeringPhi` valid for all $\nu \ge 0$:
$\varphi(\nu) = \sum_{k=0}^\infty \frac{(-i \pi \nu)^k}{k!\,(k+1)(2k+1)}$. -/
theorem hasSum_steeringPhi {ν : ℝ} (hν : 0 ≤ ν) :
    HasSum
      (fun k : ℕ ↦
        (-Complex.I * ((Real.pi * ν : ℝ) : ℂ)) ^ k /
          ((k.factorial : ℂ) * ((k + 1 : ℕ) : ℂ) * ((2 * k + 1 : ℕ) : ℂ)))
      (steeringPhi ν) := by
  rw [steeringPhi_eq_integral hν, ← intervalIntegral.integral_const_mul]
  let w : ℂ := -Complex.I * ((Real.pi * ν : ℝ) : ℂ)
  let F : ℕ → ℝ → ℂ := fun k u ↦
    2 * ((1 - u : ℝ) : ℂ) * ((w * ((u ^ 2 : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ 2 * (‖w‖ ^ k / (k.factorial : ℝ)))
    (fun k ↦ (by dsimp only [F]; fun_prop : Continuous (F k)).aestronglyMeasurable)
    (fun k ↦ by
      filter_upwards with u hu
      rw [uIoc_of_le zero_le_one] at hu; dsimp only [F]
      have h1u : ‖((1 - u : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1]
      have hu2 : ‖((u ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg u)]; nlinarith [hu.1, hu.2]
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_ofNat,
        Complex.norm_natCast]
      calc 2 * ‖((1 - u : ℝ) : ℂ)‖ * ((‖w‖ * ‖((u ^ 2 : ℝ) : ℂ)‖) ^ k / (k.factorial : ℝ))
          ≤ 2 * 1 * ((‖w‖ * 1) ^ k / (k.factorial : ℝ)) := by gcongr
        _ = 2 * (‖w‖ ^ k / (k.factorial : ℝ)) := by ring)
    (by filter_upwards with _ _; exact (Real.summable_pow_div_factorial ‖w‖).mul_left 2)
    (intervalIntegrable_const (μ := volume))
    (by
      filter_upwards with u _
      have hmul := (by rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _ :
        HasSum (fun k : ℕ ↦ (w * ((u ^ 2 : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))
          (Complex.exp (w * ((u ^ 2 : ℝ) : ℂ)))).mul_left (2 * ((1 - u : ℝ) : ℂ))
      rwa [show 2 * ((1 - u : ℝ) : ℂ) * Complex.exp (w * ((u ^ 2 : ℝ) : ℂ)) =
          2 * (((1 - u : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi * ν * u ^ 2 : ℝ) : ℂ))) by
        rw [mul_assoc]; congr 3; dsimp only [w]; push_cast; ring] at hmul)
  refine hdom.congr_fun fun k ↦ ?_
  simp_rw [show ∀ u : ℝ, F k u = (w ^ k / (k.factorial : ℂ)) *
      (((2 : ℝ) * (1 - u) * u ^ (2 * k) : ℝ) : ℂ) from fun u ↦ by
      dsimp only [F]; rw [mul_pow, ← Complex.ofReal_pow, ← pow_mul]; push_cast; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_two_one_sub_mul_pow]
  dsimp only [w]; push_cast; rw [mul_one_div, div_div, mul_assoc]

private theorem steeringPhi_term_even (r : ℝ) (m : ℕ) :
    (-Complex.I * (r : ℂ)) ^ (2 * m) /
        (((2 * m).factorial : ℂ) * ((2 * m + 1 : ℕ) : ℂ) * ((2 * (2 * m) + 1 : ℕ) : ℂ)) =
      (((-1 : ℝ) ^ m * r ^ (2 * m) /
        (((2 * m).factorial : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ((4 * m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
  rw [show (-Complex.I * (r : ℂ)) ^ (2 * m) = (((-1 : ℝ) ^ m * r ^ (2 * m) : ℝ) : ℂ) by
      rw [mul_pow, pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by simp]; push_cast; ring,
    show (((2 * m).factorial : ℂ) * ((2 * m + 1 : ℕ) : ℂ) * ((2 * (2 * m) + 1 : ℕ) : ℂ)) =
      ((((2 * m).factorial : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ((4 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_div]

private theorem steeringPhi_term_odd (r : ℝ) (m : ℕ) :
    (-Complex.I * (r : ℂ)) ^ (2 * m + 1) /
        (((2 * m + 1).factorial : ℂ) * ((2 * m + 1 + 1 : ℕ) : ℂ) *
          ((2 * (2 * m + 1) + 1 : ℕ) : ℂ)) =
      Complex.I * (((-1 : ℝ) ^ (m + 1) * r ^ (2 * m + 1) /
        (((2 * m + 1).factorial : ℝ) * ((2 * m + 2 : ℕ) : ℝ) *
          ((4 * m + 3 : ℕ) : ℝ)) : ℝ) : ℂ) := by
  rw [show (-Complex.I * (r : ℂ)) ^ (2 * m + 1) =
      Complex.I * (((-1 : ℝ) ^ (m + 1) * r ^ (2 * m + 1) : ℝ) : ℂ) by
      rw [mul_pow, pow_succ, pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by simp]; push_cast; ring,
    show (((2 * m + 1).factorial : ℂ) * ((2 * m + 1 + 1 : ℕ) : ℂ) *
      ((2 * (2 * m + 1) + 1 : ℕ) : ℂ)) =
      ((((2 * m + 1).factorial : ℝ) * ((2 * m + 2 : ℕ) : ℝ) *
        ((4 * m + 3 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
    mul_div_assoc Complex.I, ← Complex.ofReal_div]

/-- Real-part alternating power series of `steeringPhi` for $\nu \ge 0$. -/
theorem hasSum_steeringPhi_re {ν : ℝ} (hν : 0 ≤ ν) :
    HasSum
      (fun m : ℕ ↦
        (-1 : ℝ) ^ m * (Real.pi * ν) ^ (2 * m) /
          (((2 * m).factorial : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ((4 * m + 1 : ℕ) : ℝ)))
      (steeringPhi ν).re := by
  have hf := Complex.reCLM.hasSum (hasSum_steeringPhi hν)
  simp only [Complex.reCLM_apply] at hf
  have h_even_inj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun _ _ h ↦ by dsimp at h; omega
  have h_odd_zero : ∀ k ∉ Set.range (fun m : ℕ ↦ 2 * m),
      ((-Complex.I * ((Real.pi * ν : ℝ) : ℂ)) ^ k /
        ((k.factorial : ℂ) * ((k + 1 : ℕ) : ℂ) * ((2 * k + 1 : ℕ) : ℂ))).re = 0 := fun k hk ↦ by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact (hk ⟨m, rfl⟩).elim
    · rw [steeringPhi_term_odd, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
  rw [← h_even_inj.hasSum_iff h_odd_zero] at hf
  exact hf.congr_fun fun m ↦ by
    dsimp only [Function.comp_apply]; rw [steeringPhi_term_even, Complex.ofReal_re]

/-- Imaginary-part alternating power series of `steeringPhi` for $\nu \ge 0$. -/
theorem hasSum_steeringPhi_im {ν : ℝ} (hν : 0 ≤ ν) :
    HasSum
      (fun m : ℕ ↦
        (-1 : ℝ) ^ (m + 1) * (Real.pi * ν) ^ (2 * m + 1) /
          (((2 * m + 1).factorial : ℝ) * ((2 * m + 2 : ℕ) : ℝ) * ((4 * m + 3 : ℕ) : ℝ)))
      (steeringPhi ν).im := by
  have hf := Complex.imCLM.hasSum (hasSum_steeringPhi hν)
  simp only [Complex.imCLM_apply] at hf
  have h_odd_inj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by dsimp at h; omega
  have h_even_zero : ∀ k ∉ Set.range (fun m : ℕ ↦ 2 * m + 1),
      ((-Complex.I * ((Real.pi * ν : ℝ) : ℂ)) ^ k /
        ((k.factorial : ℂ) * ((k + 1 : ℕ) : ℂ) * ((2 * k + 1 : ℕ) : ℂ))).im = 0 := fun k hk ↦ by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [steeringPhi_term_even, Complex.ofReal_im]
    · exact (hk ⟨m, rfl⟩).elim
  rw [← h_odd_inj.hasSum_iff h_even_zero] at hf
  exact hf.congr_fun fun m ↦ by
    dsimp only [Function.comp_apply]; rw [steeringPhi_term_odd, Complex.I_mul_im, Complex.ofReal_re]

/-! ### Part 3: Closed-Form Focusing and Steering Amplitudes and Gains -/

/-- Closed-form continuous-aperture focusing field amplitude
$I_{\mathrm{foc}}(N_{\mathrm{F}}) = \frac{2}{\pi N_{\mathrm{F}}}
\mathrm{Si}\!\left(\frac{\pi N_{\mathrm{F}}}{2}\right)$ for $N_{\mathrm{F}} \ne 0$,
and $1$ at $N_{\mathrm{F}} = 0$. -/
def focusingAmp (NF : ℝ) : ℝ :=
  if NF = 0 then 1 else 2 / (Real.pi * NF) * Real.sineIntegral (Real.pi * NF / 2)

theorem focusingAmp_def (NF : ℝ) :
    focusingAmp NF =
      if NF = 0 then 1 else 2 / (Real.pi * NF) * Real.sineIntegral (Real.pi * NF / 2) := rfl
@[simp] theorem focusingAmp_zero : focusingAmp 0 = 1 := by simp [focusingAmp_def]
theorem focusingAmp_of_ne_zero {NF : ℝ} (hNF : NF ≠ 0) :
    focusingAmp NF = 2 / (Real.pi * NF) * Real.sineIntegral (Real.pi * NF / 2) := by
  simp [focusingAmp_def, hNF]

/-- Integral representation of `focusingAmp` over `[-1/2, 1/2]`. -/
theorem focusingAmp_eq_integral (NF : ℝ) :
    focusingAmp NF = ∫ u in (-1 / 2 : ℝ)..(1 / 2), Real.sinc (Real.pi * NF * u) := by
  by_cases hNF : NF = 0
  · subst hNF; simp [focusingAmp_zero]; norm_num
  · rw [focusingAmp_of_ne_zero hNF]
    have hc : Real.pi * NF ≠ 0 := mul_ne_zero Real.pi_pos.ne' hNF
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Real.sineIntegral (Real.pi * NF * x) / (Real.pi * NF))
      (fun u _ ↦ (((Real.hasDerivAt_sineIntegral (Real.pi * NF * u)).comp u
        (by simpa using (hasDerivAt_id u).const_mul (Real.pi * NF))).div_const
        (Real.pi * NF)).congr_deriv (by field_simp [hc]))
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.sinc (Real.pi * NF * u)).intervalIntegrable
        (-1 / 2) (1 / 2))
    rw [hftc, show Real.pi * NF * (1 / 2) = Real.pi * NF / 2 by ring,
      show Real.pi * NF * (-1 / 2) = -(Real.pi * NF / 2) by ring, Real.sineIntegral_neg]; ring

@[fun_prop]
theorem continuous_focusingAmp : Continuous focusingAmp := by
  rw [show focusingAmp = fun NF ↦ ∫ u in (-1 / 2 : ℝ)..(1 / 2), Real.sinc (Real.pi * NF * u) from
    funext focusingAmp_eq_integral]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.sinc (Real.pi * p.1 * p.2)) (-1 / 2) (1 / 2)

theorem tendsto_focusingAmp_zero : Tendsto focusingAmp (𝓝 0) (𝓝 1) := by
  simpa [focusingAmp_zero] using continuous_focusingAmp.tendsto 0

private theorem hasSum_sinc (x : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m + 1).factorial : ℝ))
      (Real.sinc x) := by
  by_cases hx : x = 0
  · subst hx; rw [Real.sinc_zero]
    convert hasSum_single (0 : ℕ) (f := fun m : ℕ ↦
      (-1 : ℝ) ^ m * (0 : ℝ) ^ (2 * m) / ((2 * m + 1).factorial : ℝ)) fun m hm ↦ by
      rw [zero_pow (by omega : 2 * m ≠ 0), mul_zero, zero_div]
    simp
  · rw [Real.sinc_of_ne_zero hx]
    exact ((Real.hasSum_sin x).div_const x).congr_fun fun m ↦ by rw [pow_succ]; field_simp [hx]

/-- Entire power series of the sine integral:
$\mathrm{Si}(x) = \sum_{m=0}^\infty \frac{(-1)^m x^{2m+1}}{(2m+1)!\,(2m+1)}$. -/
theorem hasSum_sineIntegral (x : ℝ) :
    HasSum
      (fun m : ℕ ↦
        (-1 : ℝ) ^ m * x ^ (2 * m + 1) / (((2 * m + 1).factorial : ℝ) * ((2 * m + 1 : ℕ) : ℝ)))
      (Real.sineIntegral x) := by
  rw [Real.sineIntegral_def]
  let F : ℕ → ℝ → ℝ := fun m t ↦ (-1 : ℝ) ^ m * t ^ (2 * m) / ((2 * m + 1).factorial : ℝ)
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun m _ ↦ |x| ^ (2 * m) / ((2 * m).factorial : ℝ))
    (fun m ↦ (by dsimp only [F]; fun_prop : Continuous (F m)).aestronglyMeasurable)
    (fun m ↦ by
      filter_upwards with t ht; dsimp only [F]
      have ht_le : |t| ≤ |x| := by
        rcases le_total 0 x with hx | hx
        · rw [uIoc_of_le hx] at ht; rw [abs_of_pos ht.1, abs_of_nonneg hx]; exact ht.2
        · rw [uIoc_of_ge hx] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos hx]; linarith [ht.1]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_pos (a := ((2 * m + 1).factorial : ℝ)) (by positivity)]
      calc |t| ^ (2 * m) / ((2 * m + 1).factorial : ℝ)
          ≤ |x| ^ (2 * m) / ((2 * m + 1).factorial : ℝ) := by gcongr
        _ ≤ |x| ^ (2 * m) / ((2 * m).factorial : ℝ) :=
            div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) _)
              (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ (2 * m))))
    (by
      filter_upwards with _ _
      exact (Real.summable_pow_div_factorial |x|).comp_injective (fun _ _ h ↦ by omega))
    (intervalIntegrable_const (μ := volume))
    (by filter_upwards with t _; exact hasSum_sinc t)
  refine hdom.congr_fun fun m ↦ ?_
  rw [show F m = fun t ↦ ((-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ)) * t ^ (2 * m) by
      ext t; dsimp only [F]; ring,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  field_simp [show ((2 * m + 1).factorial : ℝ) ≠ 0 by positivity,
    show (2 * (m : ℝ) + 1) ≠ 0 by positivity]

/-- Entire power series of `focusingAmp` for all $N_{\mathrm{F}} \in \mathbb{R}$. -/
theorem hasSum_focusingAmp (NF : ℝ) :
    HasSum
      (fun m : ℕ ↦
        (-1 : ℝ) ^ m * (Real.pi * NF / 2) ^ (2 * m) /
          (((2 * m + 1).factorial : ℝ) * ((2 * m + 1 : ℕ) : ℝ)))
      (focusingAmp NF) := by
  by_cases hNF : NF = 0
  · subst hNF; rw [focusingAmp_zero]
    convert hasSum_single (0 : ℕ) (f := fun m : ℕ ↦
      (-1 : ℝ) ^ m * (Real.pi * 0 / 2) ^ (2 * m) /
        (((2 * m + 1).factorial : ℝ) * ((2 * m + 1 : ℕ) : ℝ))) fun m hm ↦ by
      rw [mul_zero, zero_div, zero_pow (by omega : 2 * m ≠ 0), mul_zero, zero_div]
    simp
  · rw [focusingAmp_of_ne_zero hNF]
    refine ((hasSum_sineIntegral (Real.pi * NF / 2)).mul_left (2 / (Real.pi * NF))).congr_fun
      fun m ↦ by rw [pow_succ]; field_simp [Real.pi_pos.ne', hNF]

/-- Closed-form continuous-aperture focusing power gain (`eq:gfoc-cf`):
$G_{\mathrm{foc}}(N_{\mathrm{F}}) = I_{\mathrm{foc}}(N_{\mathrm{F}})^2$. -/
def focusingGain (NF : ℝ) : ℝ := focusingAmp NF ^ 2

theorem focusingGain_def (NF : ℝ) : focusingGain NF = focusingAmp NF ^ 2 := rfl
theorem focusingGain_nonneg (NF : ℝ) : 0 ≤ focusingGain NF := sq_nonneg _
@[simp] theorem focusingGain_zero : focusingGain 0 = 1 := by simp [focusingGain_def]

/-- Sum-aperture Fresnel parameter $\nu_+(N_{\mathrm{F}}, \rho) = N_{\mathrm{F}} (\sigma(\rho) + 1)
/ 2$. -/
def nuPlusParam (NF ρ : ℝ) : ℝ := NF * ((symRatio ρ + 1) / 2)
theorem nuPlusParam_def (NF ρ : ℝ) : nuPlusParam NF ρ = NF * ((symRatio ρ + 1) / 2) := rfl

/-- Difference-aperture Fresnel parameter $\nu_-(N_{\mathrm{F}}, \rho) = N_{\mathrm{F}}
(\sigma(\rho) - 1) / 2$. -/
def nuMinusParam (NF ρ : ℝ) : ℝ := NF * ((symRatio ρ - 1) / 2)
theorem nuMinusParam_def (NF ρ : ℝ) : nuMinusParam NF ρ = NF * ((symRatio ρ - 1) / 2) := rfl

theorem nuPlusParam_nonneg {NF ρ : ℝ} (hNF : 0 ≤ NF) (hρ : 0 < ρ) : 0 ≤ nuPlusParam NF ρ := by
  rw [nuPlusParam_def]; have := one_le_symRatio hρ; positivity
theorem nuMinusParam_nonneg {NF ρ : ℝ} (hNF : 0 ≤ NF) (hρ : 0 < ρ) : 0 ≤ nuMinusParam NF ρ := by
  rw [nuMinusParam_def]
  exact mul_nonneg hNF (div_nonneg (sub_nonneg.mpr (one_le_symRatio hρ)) zero_le_two)
@[simp] theorem nuPlusParam_one (NF : ℝ) : nuPlusParam NF 1 = NF := by
  rw [nuPlusParam_def, symRatio_def]; norm_num
@[simp] theorem nuMinusParam_one (NF : ℝ) : nuMinusParam NF 1 = 0 := by
  rw [nuMinusParam_def, symRatio_def]; norm_num
theorem nuPlusParam_sub_nuMinusParam (NF ρ : ℝ) :
    nuPlusParam NF ρ - nuMinusParam NF ρ = NF := by rw [nuPlusParam_def, nuMinusParam_def]; ring
theorem nuPlus_eq_nuPlusParam (L : LinearApertureLink) :
    nuPlus L = nuPlusParam (fresnelNumber L) (apertureRatio L) :=
  nuPlus_eq_fresnelNumber_mul_symRatio_add_one L
theorem nuMinus_eq_nuMinusParam (L : LinearApertureLink) :
    nuMinus L = nuMinusParam (fresnelNumber L) (apertureRatio L) :=
  nuMinus_eq_fresnelNumber_mul_symRatio_sub_one L

/-- Closed-form continuous-aperture steering field amplitude (`eq:gff-cf`). -/
def steeringAmp (NF ρ : ℝ) : ℂ :=
  if NF = 0 then 1
  else (((nuPlusParam NF ρ : ℝ) : ℂ) * steeringPhi (nuPlusParam NF ρ) -
    ((nuMinusParam NF ρ : ℝ) : ℂ) * steeringPhi (nuMinusParam NF ρ)) / (NF : ℂ)

theorem steeringAmp_def (NF ρ : ℝ) :
    steeringAmp NF ρ = if NF = 0 then 1
      else (((nuPlusParam NF ρ : ℝ) : ℂ) * steeringPhi (nuPlusParam NF ρ) -
        ((nuMinusParam NF ρ : ℝ) : ℂ) * steeringPhi (nuMinusParam NF ρ)) / (NF : ℂ) := rfl
@[simp] theorem steeringAmp_zero (ρ : ℝ) : steeringAmp 0 ρ = 1 := by simp [steeringAmp_def]
theorem steeringAmp_of_ne_zero {NF : ℝ} (hNF : NF ≠ 0) (ρ : ℝ) :
    steeringAmp NF ρ = (((nuPlusParam NF ρ : ℝ) : ℂ) * steeringPhi (nuPlusParam NF ρ) -
      ((nuMinusParam NF ρ : ℝ) : ℂ) * steeringPhi (nuMinusParam NF ρ)) / (NF : ℂ) := by
  simp [steeringAmp_def, hNF]
theorem steeringAmp_one (NF : ℝ) : steeringAmp NF 1 = steeringPhi NF := by
  by_cases hNF : NF = 0
  · subst hNF; simp
  · rw [steeringAmp_of_ne_zero hNF, nuPlusParam_one, nuMinusParam_one]
    simp [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hNF)]

/-- Closed-form continuous-aperture steering power gain (`eq:gff-cf`). -/
def steeringGain (NF ρ : ℝ) : ℝ := ‖steeringAmp NF ρ‖ ^ 2

theorem steeringGain_def (NF ρ : ℝ) : steeringGain NF ρ = ‖steeringAmp NF ρ‖ ^ 2 := rfl
theorem steeringGain_nonneg (NF ρ : ℝ) : 0 ≤ steeringGain NF ρ := sq_nonneg _
@[simp] theorem steeringGain_zero (ρ : ℝ) : steeringGain 0 ρ = 1 := by simp [steeringGain_def]
theorem steeringGain_one (NF : ℝ) : steeringGain NF 1 = ‖steeringPhi NF‖ ^ 2 := by
  rw [steeringGain_def, steeringAmp_one]
theorem steeringGain_eq_div_sq {NF : ℝ} (hNF : 0 < NF) (ρ : ℝ) :
    steeringGain NF ρ =
      ‖((nuPlusParam NF ρ : ℝ) : ℂ) * steeringPhi (nuPlusParam NF ρ) -
          ((nuMinusParam NF ρ : ℝ) : ℂ) * steeringPhi (nuMinusParam NF ρ)‖ ^ 2 / NF ^ 2 := by
  rw [steeringGain_def, steeringAmp_of_ne_zero hNF.ne', norm_div, div_pow, Complex.norm_real,
    Real.norm_of_nonneg hNF.le]

/-! ### Part 4: Theorem 1 — Exact Gains of Focusing and Steering -/

/-- Inner bilinear integral (`eq:inner`):
$\int_{-1/2}^{1/2} e^{i 2\pi N_{\mathrm{F}} u v}\,dv =
\mathrm{sinc}(\pi N_{\mathrm{F}} u)$. -/
theorem integral_exp_bilinear_inner (NF u : ℝ) :
    ∫ v in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (Complex.I * ((2 * Real.pi * NF * u * v : ℝ) : ℂ)) =
      (Real.sinc (Real.pi * NF * u) : ℂ) := by
  set a : ℝ := Real.pi * NF * u
  by_cases ha : a = 0
  · have harg : ∀ v : ℝ, 2 * Real.pi * NF * u * v = 0 := fun v ↦ by
      rw [show 2 * Real.pi * NF * u * v = 2 * a * v by ring, ha]; ring
    simp only [harg, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, ha, Real.sinc_zero, Complex.ofReal_one, Complex.real_smul]
    norm_num
  · have hden : Complex.I * ((2 * a : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero ha))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Complex.exp (Complex.I * ((2 * a * x : ℝ) : ℂ)) /
        (Complex.I * ((2 * a : ℝ) : ℂ)))
      (fun v _ ↦ (((by simpa using (hasDerivAt_id v).const_mul (2 * a) :
          HasDerivAt (fun x : ℝ ↦ 2 * a * x) (2 * a) v).ofReal_comp.const_mul
          Complex.I).cexp.div_const _).congr_deriv (mul_div_cancel_right₀ _ hden))
      ((by fun_prop : Continuous fun v : ℝ ↦
        Complex.exp (Complex.I * ((2 * a * v : ℝ) : ℂ))).intervalIntegrable (-1 / 2) (1 / 2))
    rw [intervalIntegral.integral_congr (g := fun v : ℝ ↦
        Complex.exp (Complex.I * ((2 * a * v : ℝ) : ℂ)))
        (fun v _ ↦ by congr 3; dsimp only [a]; ring),
      hftc, Real.sinc_of_ne_zero ha,
      show Complex.I * ((2 * a * (1 / 2 : ℝ) : ℝ) : ℂ) = (a : ℂ) * Complex.I by push_cast; ring,
      show Complex.I * ((2 * a * (-1 / 2 : ℝ) : ℝ) : ℂ) = ((-a : ℝ) : ℂ) * Complex.I by
        push_cast; ring, ← sub_div, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr ha]; ring

/-- Theorem 1 (`thm:closedform`, `eq:gfoc-cf`), field level. -/
theorem fieldIntegral_focusing_eq (NF : ℝ) :
    fieldIntegral NF 0 0 0 0 = (focusingAmp NF : ℂ) := by
  rw [fieldIntegral_def, focusingAmp_eq_integral, ← intervalIntegral.integral_ofReal]
  exact intervalIntegral.integral_congr fun u _ ↦ by
    simpa [residualPhaseWithOffset_zero, residualPhase_focusing] using
      integral_exp_bilinear_inner NF u

/-- Theorem 1 (`thm:closedform`, `eq:gfoc-cf`): focusing gain equals `focusingGain NF`. -/
theorem continuousGain_focusing_eq (NF : ℝ) :
    continuousGain NF 0 0 0 0 = focusingGain NF := by
  rw [continuousGain_def, fieldIntegral_focusing_eq, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, focusingGain_def]

/-- Triangle Fresnel transform (`eq:tri`): for $c > 0$ and $\lambda D > 0$,
$\int_{-c}^c (c - |s|) e^{-i \pi s^2 / (\lambda D)}\,ds = c^2 \varphi(c^2 / (\lambda D))$. -/
theorem integral_triangle_exp_quad {c lamD : ℝ} (hc : 0 < c) (hlamD : 0 < lamD) :
    ∫ s in (-c)..c,
        ((c - |s| : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi * s ^ 2 / lamD : ℝ) : ℂ)) =
      ((c ^ 2 : ℝ) : ℂ) * steeringPhi (c ^ 2 / lamD) := by
  let f : ℝ → ℂ := fun s ↦
    ((c - |s| : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi * s ^ 2 / lamD : ℝ) : ℂ))
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hleft : ∫ s in (-c)..0, f s = ∫ s in (0 : ℝ)..c, f s := by
    have hneg := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := c)
    rw [neg_zero] at hneg; rw [← hneg]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [f]; rw [abs_neg, neg_sq]
  have hsub : ∫ s in (0 : ℝ)..c, f s = (c : ℂ) ^ 2 * ∫ u in (0 : ℝ)..1,
      ((1 - u : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi * (c ^ 2 / lamD) * u ^ 2 : ℝ) : ℂ)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left f (a := (0 : ℝ)) (b := 1) hc.ne'
    rw [mul_zero, mul_one, Complex.real_smul] at hcomp
    rw [show ∫ s in (0 : ℝ)..c, f s = (c : ℂ) * ∫ u in (0 : ℝ)..1, f (c * u) by
        rw [hcomp, ← mul_assoc, show (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 by
          exact_mod_cast mul_inv_cancel₀ hc.ne', one_mul],
      sq, mul_assoc]; congr 1; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu; dsimp only [f]
    rw [abs_of_nonneg (mul_nonneg hc.le hu.1),
      show Real.pi * (c * u) ^ 2 / lamD = Real.pi * (c ^ 2 / lamD) * u ^ 2 by
        field_simp [hlamD.ne']]; push_cast; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-c) 0)
      (hf_cont.intervalIntegrable (μ := volume) 0 c),
    hleft, ← two_mul, hsub, steeringPhi_eq_integral (div_nonneg (sq_nonneg c) hlamD.le)]
  push_cast; ring

private theorem width_identity {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) :
    max (0 : ℝ) (min a (s + b) - max (-a) (s - b)) =
      max 0 (a + b - |s|) - max 0 (|a - b| - |s|) := by
  simp only [max_def, min_def, abs_eq_max_neg]; split_ifs <;> linarith

private theorem double_integral_sub_eq_triangle_diff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_bound : ∀ s : ℝ, ‖g s‖ ≤ 1) :
    ∫ x in (-a)..a, ∫ y in (-b)..b, g (x - y) =
      (∫ s in (-(a + b))..(a + b), ((a + b - |s| : ℝ) : ℂ) * g s) -
        ∫ s in (-|a - b|)..|a - b|, ((|a - b| - |s| : ℝ) : ℂ) * g s := by
  set S : Set ℝ := Icc (-(a + b)) (a + b); set A : Set ℝ := Icc (-a) a
  let K : ℝ → ℝ → ℂ := fun x s ↦ (Icc (x - b) (x + b)).indicator g s
  have hinner : ∀ x ∈ A, (∫ y in (-b)..b, g (x - y)) = ∫ s in S, K x s := fun x hx ↦ by
    have hcomp := intervalIntegral.integral_comp_sub_left g x (a := -b) (b := b)
    rw [sub_neg_eq_add] at hcomp
    rw [hcomp, intervalIntegral.integral_of_le (by linarith : x - b ≤ x + b),
      ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr (show Icc (x - b) (x + b) ⊆ S from
        fun s hs ↦ ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hs.2]⟩)]
  have hK_int : Integrable (Function.uncurry K) ((volume.restrict A).prod (volume.restrict S)) := by
    have : IsFiniteMeasure (volume.restrict A) := ⟨by simp [A]⟩
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [S]⟩
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (((hg_cont.measurable.comp measurable_snd).indicator
        ((isClosed_le (continuous_fst.sub continuous_const) continuous_snd).measurableSet.inter
          (isClosed_le continuous_snd (continuous_fst.add continuous_const)).measurableSet))
        : Measurable (Function.uncurry K)).aestronglyMeasurable ?_
    filter_upwards with p
    by_cases hp : p.2 ∈ Icc (p.1 - b) (p.1 + b)
    · simpa [Function.uncurry, K, hp] using hg_bound p.2
    · simp [Function.uncurry, K, hp]
  have hswap : (∫ x in (-a)..a, ∫ y in (-b)..b, g (x - y)) = ∫ s in S, ∫ x in A, K x s := by
    rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a), ← integral_Icc_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Icc hinner]
    exact MeasureTheory.integral_integral_swap hK_int
  have hslice : ∀ s ∈ S, (∫ x in A, K x s) =
      ((max (0 : ℝ) (a + b - |s|) : ℝ) : ℂ) * g s -
        ((max (0 : ℝ) (|a - b| - |s|) : ℝ) : ℂ) * g s := fun s _ ↦ by
    have hind : (fun x : ℝ ↦ K x s) = (Icc (s - b) (s + b)).indicator (fun _ ↦ g s) := by
      ext x
      have hiff : s ∈ Icc (x - b) (x + b) ↔ x ∈ Icc (s - b) (s + b) :=
        ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
          fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
      by_cases hx : x ∈ Icc (s - b) (s + b) <;> simp [K, hx, hiff]
    rw [hind, setIntegral_indicator measurableSet_Icc, show A ∩ Icc (s - b) (s + b) =
        Icc (max (-a) (s - b)) (min a (s + b)) from Icc_inter_Icc, setIntegral_const,
      Complex.real_smul, Measure.real, Real.volume_Icc,
      show (ENNReal.ofReal (min a (s + b) - max (-a) (s - b))).toReal =
        max (0 : ℝ) (min a (s + b) - max (-a) (s - b)) by
        rcases le_total 0 (min a (s + b) - max (-a) (s - b)) with h | h
        · rw [ENNReal.toReal_ofReal h, max_eq_right h]
        · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h],
      width_identity ha hb]; push_cast; ring
  have htri : ∀ c : ℝ, 0 ≤ c → c ≤ a + b →
      (∫ s in S, ((max (0 : ℝ) (c - |s|) : ℝ) : ℂ) * g s) =
        ∫ s in (-c)..c, ((c - |s| : ℝ) : ℂ) * g s := fun c hc hcab ↦ by
    have hsub : Icc (-c) c ⊆ S := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsupp : (∫ s in S, ((max (0 : ℝ) (c - |s|) : ℝ) : ℂ) * g s) =
        ∫ s in Icc (-c) c, ((max (0 : ℝ) (c - |s|) : ℝ) : ℂ) * g s := by
      rw [← Set.inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      by_cases hs : s ∈ Icc (-c) c
      · simp [Set.indicator_of_mem hs]
      · simp [Set.indicator_of_notMem hs,
          max_eq_left (by by_contra hlt; exact hs (abs_le.mp (by linarith)) : c - |s| ≤ 0)]
    rw [hsupp, intervalIntegral.integral_of_le (neg_le_self hc), ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      rw [max_eq_right (by linarith [abs_le.mpr ⟨by linarith [hs.1], hs.2⟩])]
  rw [hswap, setIntegral_congr_fun measurableSet_Icc hslice,
    integral_sub ((by fun_prop : Continuous fun s : ℝ ↦
      ((max (0 : ℝ) (a + b - |s|) : ℝ) : ℂ) * g s).continuousOn.integrableOn_compact isCompact_Icc)
      ((by fun_prop : Continuous fun s : ℝ ↦
        ((max (0 : ℝ) (|a - b| - |s|) : ℝ) : ℂ) * g s).continuousOn.integrableOn_compact
        isCompact_Icc),
    htri (a + b) (add_pos ha hb).le le_rfl,
    htri |a - b| (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)]

/-- Theorem 1 (`thm:closedform`, `eq:gff-cf`), field level: the steering field integral equals
`steeringAmp (fresnelNumber L) (apertureRatio L)`. -/
theorem fieldIntegral_steering_eq (L : LinearApertureLink) :
    fieldIntegral (fresnelNumber L) (-Real.pi * txFresnelNumber L)
        (-Real.pi * rxFresnelNumber L) 0 0 =
      steeringAmp (fresnelNumber L) (apertureRatio L) := by
  set Lt := L.txApertureLen; set Lr := L.rxApertureLen; set lamD := L.wavelength * L.distance
  have hLt : 0 < Lt := L.txApertureLen_pos; have hLr : 0 < Lr := L.rxApertureLen_pos
  have hlamD : 0 < lamD := mul_pos L.wavelength_pos L.distance_pos
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * ((Real.pi * s ^ 2 / lamD : ℝ) : ℂ))
  have hg_bound : ∀ s : ℝ, ‖g s‖ ≤ 1 := fun s ↦ by
    dsimp only [g]
    rw [show -Complex.I * ((Real.pi * s ^ 2 / lamD : ℝ) : ℂ) =
        Complex.I * ((-(Real.pi * s ^ 2 / lamD) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  have hphase : ∀ u v : ℝ,
      Complex.exp (Complex.I * ((residualPhaseWithOffset (fresnelNumber L)
          (-Real.pi * txFresnelNumber L) (-Real.pi * rxFresnelNumber L) 0 0 u v : ℝ) : ℂ)) =
        g (Lt * u - Lr * v) := fun u v ↦ by
    rw [residualPhaseWithOffset_zero, residualPhase_steering, txFresnelNumber_def,
      rxFresnelNumber_def, Real.sqrt_div (sq_nonneg Lt), Real.sqrt_sq hLt.le,
      Real.sqrt_div (sq_nonneg Lr), Real.sqrt_sq hLr.le]
    dsimp only [g]; congr 1
    rw [show -Real.pi * (Lt / Real.sqrt lamD * u - Lr / Real.sqrt lamD * v) ^ 2 =
        -(Real.pi * (Lt * u - Lr * v) ^ 2 / lamD) by
      field_simp [(Real.sqrt_pos.mpr hlamD).ne', hlamD.ne']; rw [Real.sq_sqrt hlamD.le]; ring]
    push_cast; ring
  have hres : ∀ (c : ℝ) (f : ℝ → ℂ), c ≠ 0 →
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), f (c * t)) = ((c⁻¹ : ℝ) : ℂ) * ∫ y in (-(c / 2))..(c / 2),
        f y := fun c f hc ↦ by
    have hcomp := intervalIntegral.integral_comp_mul_left f (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      hc
    rw [show c * (-1 / 2 : ℝ) = -(c / 2) by ring, show c * (1 / 2 : ℝ) = c / 2 by ring,
      Complex.real_smul] at hcomp; exact hcomp
  have hscale : fieldIntegral (fresnelNumber L) (-Real.pi * txFresnelNumber L)
        (-Real.pi * rxFresnelNumber L) 0 0 =
      ((1 / (Lt * Lr) : ℝ) : ℂ) *
        ∫ x in (-(Lt / 2))..(Lt / 2), ∫ y in (-(Lr / 2))..(Lr / 2), g (x - y) := by
    rw [fieldIntegral_def, intervalIntegral.integral_congr fun u _ ↦
        (intervalIntegral.integral_congr fun v _ ↦ hphase u v).trans
          (hres Lr (fun y ↦ g (Lt * u - y)) hLr.ne'),
      intervalIntegral.integral_const_mul,
      hres Lt (fun x ↦ ∫ y in (-(Lr / 2))..(Lr / 2), g (x - y)) hLt.ne', ← mul_assoc]
    congr 1; push_cast; ring
  rw [hscale, double_integral_sub_eq_triangle_diff (half_pos hLt) (half_pos hLr)
    (by dsimp only [g]; fun_prop) hg_bound]
  set cp : ℝ := Lt / 2 + Lr / 2; set cm : ℝ := |Lt / 2 - Lr / 2|
  have htri_m : (∫ s in (-cm)..cm, ((cm - |s| : ℝ) : ℂ) * g s) =
      ((cm ^ 2 : ℝ) : ℂ) * steeringPhi (cm ^ 2 / lamD) := by
    rcases (abs_nonneg (Lt / 2 - Lr / 2)).eq_or_lt with hcm0 | hcm_pos
    · rw [show cm = 0 from hcm0.symm]; simp
    · exact integral_triangle_exp_quad hcm_pos hlamD
  rw [integral_triangle_exp_quad (add_pos (half_pos hLt) (half_pos hLr)) hlamD, htri_m,
    steeringAmp_of_ne_zero (fresnelNumber_ne_zero L),
    ← nuPlus_eq_nuPlusParam, ← nuMinus_eq_nuMinusParam]
  have hcp_nu : cp ^ 2 / lamD = nuPlus L := by
    rw [nuPlus_def]; dsimp only [cp, Lt, Lr, lamD]
    field_simp [L.wavelength_ne_zero, L.distance_ne_zero]; ring
  have hcm_nu : cm ^ 2 / lamD = nuMinus L := by
    rw [nuMinus_def]; dsimp only [cm, Lt, Lr, lamD]; rw [sq_abs]
    field_simp [L.wavelength_ne_zero, L.distance_ne_zero]; ring
  rw [hcp_nu, hcm_nu, show cp ^ 2 = nuPlus L * lamD by rw [← hcp_nu, div_mul_cancel₀ _ hlamD.ne'],
    show cm ^ 2 = nuMinus L * lamD by rw [← hcm_nu, div_mul_cancel₀ _ hlamD.ne'],
    show Lt * Lr = fresnelNumber L * lamD by
      rw [fresnelNumber_def]; dsimp only [Lt, Lr, lamD]
      field_simp [L.wavelength_ne_zero, L.distance_ne_zero]]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (fresnelNumber_ne_zero L),
    Complex.ofReal_ne_zero.mpr hlamD.ne']

/-- Theorem 1 (`thm:closedform`, `eq:gff-cf`): steering gain equals `steeringGain`. -/
theorem continuousGain_steering_eq (L : LinearApertureLink) :
    continuousGain (fresnelNumber L) (-Real.pi * txFresnelNumber L)
        (-Real.pi * rxFresnelNumber L) 0 0 =
      steeringGain (fresnelNumber L) (apertureRatio L) := by
  rw [continuousGain_def, fieldIntegral_steering_eq, steeringGain_def]

/-- Equal-aperture specialization of Theorem 1 (`main.tex:716`): when $L_{\mathrm{r}} =
L_{\mathrm{t}}$, $G_{\mathrm{FF}} = |\varphi(N_{\mathrm{F}})|^2$. -/
theorem continuousGain_steering_eq_of_eq (L : LinearApertureLink)
    (heq : L.rxApertureLen = L.txApertureLen) :
    continuousGain (fresnelNumber L) (-Real.pi * txFresnelNumber L)
        (-Real.pi * rxFresnelNumber L) 0 0 =
      ‖steeringPhi (fresnelNumber L)‖ ^ 2 := by
  rw [continuousGain_steering_eq,
    show apertureRatio L = 1 by rw [apertureRatio_def, heq, div_self L.txApertureLen_ne_zero],
    steeringGain_one]

/-! ### Part 5: Monotonicity and Uniform Upper Bound of `Si` and `focusingGain` -/

private theorem sineIntegral_sub_eq_integral (a b : ℝ) :
    Real.sineIntegral b - Real.sineIntegral a = ∫ t in a..b, Real.sinc t := by
  rw [Real.sineIntegral_def, Real.sineIntegral_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable 0 a) (Real.continuous_sinc.intervalIntegrable a b),
    add_sub_cancel_left]

private def siLobeMag (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ∫ t in (k : ℝ) * Real.pi..((k + 1 : ℕ) : ℝ) * Real.pi, Real.sinc t

private theorem siLobeMag_eq_shift (k : ℕ) :
    siLobeMag k = ∫ u in (0 : ℝ)..Real.pi, (-1 : ℝ) ^ k * Real.sinc (u + (k : ℝ) * Real.pi) := by
  dsimp only [siLobeMag]
  have hcomp := intervalIntegral.integral_comp_add_right Real.sinc ((k : ℝ) * Real.pi)
    (a := (0 : ℝ)) (b := Real.pi)
  rw [zero_add, show Real.pi + (k : ℝ) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi by
    push_cast; ring] at hcomp
  rw [← hcomp, intervalIntegral.integral_const_mul]

private theorem siLobeMag_integrand_eq {k : ℕ} {u : ℝ} (hu : 0 < u) :
    (-1 : ℝ) ^ k * Real.sinc (u + (k : ℝ) * Real.pi) = Real.sin u / (u + (k : ℝ) * Real.pi) := by
  rw [Real.sinc_of_ne_zero (by positivity : u + (k : ℝ) * Real.pi ≠ 0),
    Real.sin_add_nat_mul_pi, ← mul_div_assoc, ← mul_assoc, ← mul_pow,
    show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]

private theorem siLobeMag_integrand_nonneg {k : ℕ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) Real.pi) :
    0 ≤ (-1 : ℝ) ^ k * Real.sinc (u + (k : ℝ) * Real.pi) := by
  rcases hu.1.eq_or_lt with rfl | hupos
  · rcases k with _ | k
    · simp
    · rw [zero_add, Real.sinc_of_ne_zero (by positivity), Real.sin_nat_mul_pi, zero_div, mul_zero]
  · rw [siLobeMag_integrand_eq hupos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2) (by positivity)

private theorem siLobeMag_strictAnti (k : ℕ) : siLobeMag (k + 1) < siLobeMag k := by
  rw [siLobeMag_eq_shift, siLobeMag_eq_shift]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.pi_pos
    (by fun_prop : Continuous fun u : ℝ ↦
      (-1 : ℝ) ^ (k + 1) * Real.sinc (u + ((k + 1 : ℕ) : ℝ) * Real.pi)).continuousOn
    (by fun_prop : Continuous fun u : ℝ ↦
      (-1 : ℝ) ^ k * Real.sinc (u + (k : ℝ) * Real.pi)).continuousOn
    (fun u hu ↦ by
      rw [siLobeMag_integrand_eq hu.1, siLobeMag_integrand_eq hu.1]
      exact div_le_div_of_nonneg_left (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le hu.2)
        (add_pos_of_pos_of_nonneg hu.1 (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le))
        (by push_cast; linarith [Real.pi_pos]))
    ⟨Real.pi / 2, ⟨(half_pos Real.pi_pos).le, by linarith [Real.pi_pos]⟩, by
      rw [siLobeMag_integrand_eq (half_pos Real.pi_pos),
        siLobeMag_integrand_eq (half_pos Real.pi_pos), Real.sin_pi_div_two]
      exact div_lt_div_of_pos_left zero_lt_one
        (add_pos_of_pos_of_nonneg (half_pos Real.pi_pos) (mul_nonneg (Nat.cast_nonneg _)
          Real.pi_pos.le))
        (by push_cast; linarith [Real.pi_pos])⟩

private theorem sineIntegral_nat_mul_pi_succ (k : ℕ) :
    Real.sineIntegral (((k + 1 : ℕ) : ℝ) * Real.pi) - Real.sineIntegral ((k : ℝ) * Real.pi) =
      (-1 : ℝ) ^ k * siLobeMag k := by
  dsimp only [siLobeMag]
  rw [← mul_assoc, ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul,
    sineIntegral_sub_eq_integral]

private theorem sineIntegral_even_strictMono (m : ℕ) :
    Real.sineIntegral ((2 * m : ℕ) * Real.pi) <
      Real.sineIntegral ((2 * (m + 1) : ℕ) * Real.pi) := by
  have h1 := sineIntegral_nat_mul_pi_succ (2 * m)
  have h2 := sineIntegral_nat_mul_pi_succ (2 * m + 1)
  rw [show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num, one_mul] at h1
  rw [show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num, neg_one_mul,
    show ((2 * m + 1 + 1 : ℕ) : ℝ) = ((2 * (m + 1) : ℕ) : ℝ) by push_cast; ring] at h2
  linarith [siLobeMag_strictAnti (2 * m)]

private theorem sineIntegral_odd_strictAnti (m : ℕ) :
    Real.sineIntegral ((2 * (m + 1) + 1 : ℕ) * Real.pi) <
      Real.sineIntegral ((2 * m + 1 : ℕ) * Real.pi) := by
  have h1 := sineIntegral_nat_mul_pi_succ (2 * m + 1)
  have h2 := sineIntegral_nat_mul_pi_succ (2 * m + 2)
  rw [show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num, neg_one_mul,
    show ((2 * m + 1 + 1 : ℕ) : ℝ) = ((2 * m + 2 : ℕ) : ℝ) by push_cast; ring] at h1
  rw [show (-1 : ℝ) ^ (2 * m + 2) = 1 by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num,
    one_mul, show ((2 * m + 2 + 1 : ℕ) : ℝ) = ((2 * (m + 1) + 1 : ℕ) : ℝ) by push_cast; ring] at h2
  linarith [siLobeMag_strictAnti (2 * m + 1)]

private theorem sineIntegral_between_lobe_endpoints {k : ℕ} {x : ℝ}
    (hx1 : (k : ℝ) * Real.pi ≤ x) (hx2 : x ≤ ((k + 1 : ℕ) : ℝ) * Real.pi) :
    (Even k → Real.sineIntegral ((k : ℝ) * Real.pi) ≤ Real.sineIntegral x ∧
      Real.sineIntegral x ≤ Real.sineIntegral (((k + 1 : ℕ) : ℝ) * Real.pi)) ∧
    (Odd k → Real.sineIntegral (((k + 1 : ℕ) : ℝ) * Real.pi) ≤ Real.sineIntegral x ∧
      Real.sineIntegral x ≤ Real.sineIntegral ((k : ℝ) * Real.pi)) := by
  have hsign : ∀ t ∈ Icc ((k : ℝ) * Real.pi) (((k + 1 : ℕ) : ℝ) * Real.pi),
      0 ≤ (-1 : ℝ) ^ k * Real.sinc t := fun t ht ↦ by
    simpa [sub_add_cancel] using siLobeMag_integrand_nonneg (k := k)
      ⟨sub_nonneg.mpr ht.1, by push_cast at ht; linarith [ht.2]⟩
  have h1 : 0 ≤ (-1 : ℝ) ^ k * (Real.sineIntegral x - Real.sineIntegral ((k : ℝ) * Real.pi)) := by
    rw [sineIntegral_sub_eq_integral, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_nonneg hx1 fun t ht ↦ hsign t ⟨ht.1, ht.2.trans hx2⟩
  have h2 : 0 ≤ (-1 : ℝ) ^ k *
      (Real.sineIntegral (((k + 1 : ℕ) : ℝ) * Real.pi) - Real.sineIntegral x) := by
    rw [sineIntegral_sub_eq_integral, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_nonneg hx2 fun t ht ↦ hsign t ⟨hx1.trans ht.1, ht.2⟩
  constructor
  · rintro ⟨m, rfl⟩
    rw [show (-1 : ℝ) ^ (m + m) = 1 by rw [show m + m = 2 * m by omega, pow_mul]; norm_num] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨m, rfl⟩
    rw [show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num] at h1 h2
    exact ⟨by linarith, by linarith⟩

private theorem exists_lobe_index {x : ℝ} (hx : 0 ≤ x) :
    ∃ k : ℕ, (k : ℝ) * Real.pi ≤ x ∧ x ≤ ((k + 1 : ℕ) : ℝ) * Real.pi :=
  ⟨⌊x / Real.pi⌋₊, (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (div_nonneg hx Real.pi_pos.le)),
    by simpa [Nat.cast_add, Nat.cast_one] using
      (div_le_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (x / Real.pi)).le⟩

/-- Global positivity of the sine integral on $(0, \infty)$: for all $x > 0$,
$\mathrm{Si}(x) > 0$. -/
theorem sineIntegral_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sineIntegral x := by
  obtain ⟨k, hk1, hk2⟩ := exists_lobe_index hx.le
  have hbet := sineIntegral_between_lobe_endpoints hk1 hk2
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases eq_or_ne m 0 with rfl | hm
    · exact Real.sineIntegral_pos_of_pos_of_le_pi hx (by simpa using hk2)
    · have hle := (hbet.1 ⟨m, rfl⟩).1
      rw [show (m + m : ℕ) = 2 * m by omega] at hle
      simpa using (strictMono_nat_of_lt_succ sineIntegral_even_strictMono
        (Nat.pos_of_ne_zero hm)).trans_le hle
  · have hle := (hbet.2 ⟨m, rfl⟩).1
    rw [show (2 * m + 1 + 1 : ℕ) = 2 * (m + 1) by omega] at hle
    simpa using (strictMono_nat_of_lt_succ sineIntegral_even_strictMono
      (Nat.succ_pos m)).trans_le hle

/-- Global maximum of the sine integral on $[0, \infty)$ is attained at $\pi$:
for all $x \ge 0$, $\mathrm{Si}(x) \le \mathrm{Si}(\pi)$. -/
theorem sineIntegral_le_sineIntegral_pi {x : ℝ} (hx : 0 ≤ x) :
    Real.sineIntegral x ≤ Real.sineIntegral Real.pi := by
  obtain ⟨k, hk1, hk2⟩ := exists_lobe_index hx
  have hbet := sineIntegral_between_lobe_endpoints hk1 hk2
  have hanti : Antitone (fun m : ℕ ↦ Real.sineIntegral ((2 * m + 1 : ℕ) * Real.pi)) :=
    (strictAnti_nat_of_succ_lt sineIntegral_odd_strictAnti).antitone
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hle := (hbet.1 ⟨m, rfl⟩).2
    rw [show (m + m + 1 : ℕ) = 2 * m + 1 by omega] at hle
    simpa using hle.trans (hanti (Nat.zero_le m))
  · simpa using (hbet.2 ⟨m, rfl⟩).2.trans (hanti (Nat.zero_le m))

private theorem hasSum_alt_nonneg {a : ℕ → ℝ} {S : ℝ}
    (ha_anti : Antitone a) (hsum : HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * a m) S) : 0 ≤ S := by
  have hstep : ∀ K : ℕ, 0 ≤ ∑ m ∈ Finset.range (2 * K), (-1 : ℝ) ^ m * a m := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        show (-1 : ℝ) ^ (2 * K) = 1 by rw [pow_mul]; norm_num,
        show (-1 : ℝ) ^ (2 * K + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
      linarith [ha_anti (Nat.le_succ (2 * K))]
  exact ge_of_tendsto (hsum.tendsto_sum_nat.comp
    (Filter.tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun K hK ↦ by omega⟩)) (Eventually.of_forall hstep)

private theorem hasSum_alt_tail_nonneg {a : ℕ → ℝ} {S : ℝ}
    (ha_anti : Antitone a) (hsum : HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * a m) S) (K : ℕ) :
    0 ≤ (-1 : ℝ) ^ K * (S - ∑ m ∈ Finset.range K, (-1 : ℝ) ^ m * a m) := by
  set P := ∑ m ∈ Finset.range K, (-1 : ℝ) ^ m * a m
  have htail := ((hasSum_nat_add_iff K).mpr (by
    simpa [sub_add_cancel] using hsum : HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * a m) ((S - P) + P)))
    |>.mul_left ((-1 : ℝ) ^ K)
  refine hasSum_alt_nonneg (a := fun k ↦ a (k + K))
    (fun _ _ h ↦ ha_anti (Nat.add_le_add_right h K)) (htail.congr_fun fun k ↦ ?_)
  rw [pow_add, ← mul_assoc, mul_left_comm ((-1 : ℝ) ^ K), ← mul_pow,
    show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, mul_one]

private theorem antitone_sineIntegral_terms {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 4) :
    Antitone (fun m : ℕ ↦
      x ^ (2 * m + 1) / (((2 * m + 1).factorial : ℝ) * ((2 * m + 1 : ℕ) : ℝ))) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have hfac : ((2 * (m + 1) + 1).factorial : ℝ) =
      ((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1).factorial : ℝ) := by
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Nat.factorial_succ,
      show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  rw [hfac, show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hquad : x ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ≤
      ((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 + 2 : ℕ) : ℝ) := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hx2 : x ^ 2 * (2 * (m : ℝ) + 1) ≤ 16 * (2 * (m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hpoly : (0 : ℝ) ≤ 8 * (m : ℝ) ^ 3 + 32 * (m : ℝ) ^ 2 + 10 * (m : ℝ) + 2 := by positivity
    push_cast
    linarith [show (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1 + 2) -
      16 * (2 * (m : ℝ) + 1) = 8 * (m : ℝ) ^ 3 + 32 * (m : ℝ) ^ 2 + 10 * (m : ℝ) + 2 by ring]
  have hmul := mul_le_mul_of_nonneg_left hquad
    (mul_nonneg (pow_nonneg hx0 (2 * m + 1)) (Nat.cast_nonneg ((2 * m + 1).factorial)))
  exact le_of_eq_of_le (by ring) (hmul.trans_eq (by ring))

/-- Uniform numerical upper bound (`supplementary.tex:187`): for all $x \ge 0$,
$\mathrm{Si}(x) \le 1.852$. -/
theorem sineIntegral_le_const {x : ℝ} (hx : 0 ≤ x) : Real.sineIntegral x ≤ 1852 / 1000 := by
  have hle := hasSum_alt_tail_nonneg
    (antitone_sineIntegral_terms Real.pi_pos.le Real.pi_lt_four.le)
    ((hasSum_sineIntegral Real.pi).congr_fun fun m ↦ by ring) 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hle
  have hlo : ∀ k, 3.141592 ^ k ≤ Real.pi ^ k := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le
  have hhi : ∀ k, Real.pi ^ k ≤ 3.141593 ^ k := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le
  have := hhi 1; have := hlo 3; have := hhi 5; have := hlo 7
  have := hhi 9; have := hlo 11; have := hhi 13
  norm_num [Nat.factorial] at *; linarith [sineIntegral_le_sineIntegral_pi hx]

/-- Strict sine-integral inequality: for all $x > 0$, $\sin x < \mathrm{Si}(x)$. -/
theorem sin_lt_sineIntegral {x : ℝ} (hx : 0 < x) : Real.sin x < Real.sineIntegral x := by
  rcases le_or_gt x (Real.pi / 2) with hx1 | hx1
  · have hq_mono : StrictMonoOn (fun t : ℝ ↦ Real.sin t - t * Real.cos t) (Icc 0 (Real.pi / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
        (by fun_prop : Continuous fun t : ℝ ↦ Real.sin t - t * Real.cos t).continuousOn
        fun t ht ↦ by
          rw [interior_Icc] at ht
          have hd : HasDerivAt (fun s : ℝ ↦ Real.sin s - s * Real.cos s) (t * Real.sin t) t :=
            ((Real.hasDerivAt_sin t).fun_sub
              ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cos t))).congr_deriv
              (by simp only [id_eq]; ring)
          rw [hd.deriv]
          exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
    have hh_mono : StrictMonoOn (fun t : ℝ ↦ Real.sineIntegral t - Real.sin t)
        (Icc 0 (Real.pi / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
        (Real.continuous_sineIntegral.sub Real.continuous_sin).continuousOn fun t ht ↦ by
          rw [interior_Icc] at ht
          have hqt : 0 < Real.sin t - t * Real.cos t := by
            simpa using hq_mono (left_mem_Icc.mpr (half_pos Real.pi_pos).le) ⟨ht.1.le, ht.2.le⟩ ht.1
          rw [((Real.hasDerivAt_sineIntegral t).fun_sub (Real.hasDerivAt_sin t)).deriv,
            Real.sinc_of_ne_zero ht.1.ne', sub_pos, lt_div_iff₀ ht.1]; linarith
    have hlt := hh_mono (left_mem_Icc.mpr (half_pos Real.pi_pos).le) ⟨hx.le, hx1⟩ hx
    simp only [Real.sineIntegral_zero, Real.sin_zero, sub_self] at hlt; linarith
  · suffices hgt1 : 1 < Real.sineIntegral x from (Real.sin_le_one x).trans_lt hgt1
    rcases le_or_gt x Real.pi with hx2 | hx2
    · have hge := hasSum_alt_tail_nonneg
        (antitone_sineIntegral_terms (half_pos Real.pi_pos).le (by linarith [Real.pi_lt_four]))
        ((hasSum_sineIntegral (Real.pi / 2)).congr_fun fun m ↦ by ring) 2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hge
      have hp3 : (Real.pi / 2) ^ 3 ≤ (3.15 / 2) ^ 3 :=
        pow_le_pow_left₀ (half_pos Real.pi_pos).le (by linarith [Real.pi_lt_d2]) 3
      norm_num [Nat.factorial] at hge hp3
      have hnn : 0 ≤ Real.sineIntegral x - Real.sineIntegral (Real.pi / 2) := by
        rw [sineIntegral_sub_eq_integral]
        exact intervalIntegral.integral_nonneg hx1.le fun t ht ↦ Real.sinc_nonneg_of_abs_le_pi (by
          rw [abs_of_pos (lt_of_lt_of_le (half_pos Real.pi_pos) ht.1)]; exact ht.2.trans hx2)
      linarith [Real.pi_gt_d2]
    · have htail_ge : ∀ y : ℝ, 2 * Real.pi ≤ y → 1 < Real.sineIntegral y := fun y hy ↦ by
        have hy_pos : 0 < y := (mul_pos two_pos Real.pi_pos).trans_le hy
        have hinv : 2 / y < 1 / 3 := by
          rw [div_lt_div_iff₀ hy_pos (by norm_num : (0 : ℝ) < 3)]; linarith [Real.pi_gt_three]
        linarith [(abs_le.mp (Real.abs_sineIntegral_sub_pi_div_two_le hy_pos)).1, Real.pi_gt_three]
      rcases le_or_gt x (2 * Real.pi) with hx3 | hx3
      · have hle := ((sineIntegral_between_lobe_endpoints (k := 1)
          (by simpa using hx2.le) (by simpa [two_mul] using hx3)).2 ⟨0, rfl⟩).1
        rw [show ((1 + 1 : ℕ) : ℝ) * Real.pi = 2 * Real.pi by push_cast; ring] at hle
        exact (htail_ge (2 * Real.pi) le_rfl).trans_le hle
      · exact htail_ge x hx3.le

theorem focusingAmp_pos_of_pos {NF : ℝ} (hNF : 0 < NF) : 0 < focusingAmp NF := by
  rw [focusingAmp_of_ne_zero hNF.ne']
  exact mul_pos (div_pos two_pos (mul_pos Real.pi_pos hNF))
    (sineIntegral_pos_of_pos (div_pos (mul_pos Real.pi_pos hNF) two_pos))

/-- Strict monotonicity of the focusing amplitude on $[0, \infty)$. -/
theorem strictAntiOn_focusingAmp : StrictAntiOn focusingAmp (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) continuous_focusingAmp.continuousOn ?_
  intro x hx; rw [interior_Ici] at hx
  have hz_pos : 0 < Real.pi * x / 2 := div_pos (mul_pos Real.pi_pos hx) two_pos
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) x :=
    (((hasDerivAt_id x).const_mul Real.pi).div_const 2).congr_deriv (by ring)
  have hd : HasDerivAt focusingAmp _ x :=
    (((Real.hasDerivAt_sineIntegral (Real.pi * x / 2)).comp x hlin).fun_div hlin
      hz_pos.ne').congr_of_eventuallyEq (by
        filter_upwards [eventually_gt_nhds hx] with t ht
        dsimp only [Function.comp_apply]; rw [focusingAmp_of_ne_zero ht.ne']; ring)
  rw [hd.deriv, Function.comp_apply, Real.sinc_of_ne_zero hz_pos.ne',
    show Real.sin (Real.pi * x / 2) / (Real.pi * x / 2) * (Real.pi / 2) * (Real.pi * x / 2) -
        Real.sineIntegral (Real.pi * x / 2) * (Real.pi / 2) =
        (Real.pi / 2) * (Real.sin (Real.pi * x / 2) - Real.sineIntegral (Real.pi * x / 2)) by
      field_simp [hz_pos.ne', hx.ne', Real.pi_pos.ne']]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (half_pos Real.pi_pos) (sub_neg.mpr (sin_lt_sineIntegral hz_pos)))
    (sq_pos_of_pos hz_pos)

/-- Strict monotonicity of the continuous-aperture focusing gain on $[0, \infty)$. -/
theorem strictAntiOn_focusingGain : StrictAntiOn focusingGain (Ici 0) := fun _ hx _ hy hxy ↦ by
  rw [focusingGain_def, focusingGain_def]
  nlinarith [focusingAmp_pos_of_pos (hx.trans_lt hxy), strictAntiOn_focusingAmp hx hy hxy]

end Papers.arxiv_2606_28454
