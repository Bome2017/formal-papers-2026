module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Goldberg, Antoine Vinciguerra, "A
   Formalization of the Laplace Transform and Its Inversion in Lean 4", arXiv:2608.07384,
   https://arxiv.org/abs/2608.07384. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_07384.AbstractKernel

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Operational Rules and Standard Laplace Transform Pairs

Formalizes the convergence of truncated Laplace transforms, linearity, frequency shift, positive
scaling, finite and infinite first and higher-order derivative formulas, and closed-form transform
pairs for constants, powers, exponentials, cosine, and sine from arXiv:2608.07384 (Sections 2.1,
2.2, 3.3, and 3.4; eqs. `eq:deriv-intro`, `eq:one`–`eq:nth-deriv`).

## Main results

- `Papers.arxiv_2608_07384.tendsto_finiteLaplaceTransform`: dominated-convergence limit of
  `finiteLaplaceTransform` to `laplaceTransform` as `T → +∞`.
- `Papers.arxiv_2608_07384.laplaceTransform_add`, `laplaceTransform_const_mul`,
  `laplaceTransform_smul`: linearity rules.
- `Papers.arxiv_2608_07384.laplaceTransform_exp_mul`: exponential-multiplication / frequency
  shift rule `ℒ(e^{at} f(t))(s) = ℒ(f)(s - a)`.
- `Papers.arxiv_2608_07384.laplaceTransform_comp_mul_left`: positive scaling rule
  `ℒ(f(at))(s) = a⁻¹ ℒ(f)(s / a)`.
- `Papers.arxiv_2608_07384.finiteLaplaceTransform_deriv`, `laplaceTransform_deriv`,
  `finiteLaplaceTransform_iteratedDeriv`, `laplaceTransform_iteratedDeriv`: finite and infinite
  first and `n`-th derivative formulas.
- `Papers.arxiv_2608_07384.laplaceTransform_one`, `laplaceTransform_pow_div_factorial`,
  `laplaceTransform_pow`, `laplaceTransform_exp`, `laplaceTransform_cos`, `laplaceTransform_sin`,
  `laplaceTransform_sin_exp`: standard transform pairs.
-/

public section

namespace Papers.arxiv_2608_07384

open MeasureTheory Set Filter Topology

section TruncationAndLinearity

/-- `finite_laplace_tendsto_laplace`: the truncated Laplace transform converges to the full
Laplace transform as `T → +∞` whenever `t ↦ f t * exp (-s * t)` is integrable on `(0, ∞)`. -/
theorem tendsto_finiteLaplaceTransform {f : ℝ → ℂ} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ f t * Complex.exp (-s * (t : ℂ))) (Ioi 0)) :
    Tendsto (fun T : ℝ ↦ finiteLaplaceTransform f s T) atTop (𝓝 (laplaceTransform f s)) := by
  let g : ℝ → ℂ := fun t ↦ f t * Complex.exp (-s * (t : ℂ))
  have hrew :
      ∀ T : ℝ, finiteLaplaceTransform f s T = ∫ t in Ioi (0 : ℝ), (Iic T).indicator g t := by
    intro T
    rw [finiteLaplaceTransform_eq_integral, setIntegral_indicator measurableSet_Iic,
      Ioi_inter_Iic]
  simp_rw [hrew, laplaceTransform_eq_integral]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖) ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun T ↦ hf.aestronglyMeasurable.indicator measurableSet_Iic
  · exact Eventually.of_forall fun T ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self g t
  · refine Eventually.of_forall fun t ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop t] with T hT
    exact (indicator_of_mem hT g).symm

/-- The Laplace transform of the zero function is zero. -/
theorem laplaceTransform_zero (s : ℂ) :
    laplaceTransform (fun _ ↦ (0 : ℂ)) s = 0 := by
  simp [laplaceTransform_eq_integral]

/-- Additivity of the Laplace transform. -/
theorem laplaceTransform_add {f g : ℝ → ℂ} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ f t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ g t * Complex.exp (-s * (t : ℂ))) (Ioi 0)) :
    laplaceTransform (fun t ↦ f t + g t) s = laplaceTransform f s + laplaceTransform g s := by
  simp only [laplaceTransform_eq_integral]
  have hfun :
      (fun t : ℝ ↦ (f t + g t) * Complex.exp (-s * (t : ℂ))) =
        fun t : ℝ ↦ f t * Complex.exp (-s * (t : ℂ)) + g t * Complex.exp (-s * (t : ℂ)) := by
    funext t
    ring
  rw [hfun, integral_add hf hg]

/-- Subtraction rule for the Laplace transform. -/
theorem laplaceTransform_sub {f g : ℝ → ℂ} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ f t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ g t * Complex.exp (-s * (t : ℂ))) (Ioi 0)) :
    laplaceTransform (fun t ↦ f t - g t) s = laplaceTransform f s - laplaceTransform g s := by
  simp only [laplaceTransform_eq_integral]
  have hfun :
      (fun t : ℝ ↦ (f t - g t) * Complex.exp (-s * (t : ℂ))) =
        fun t : ℝ ↦ f t * Complex.exp (-s * (t : ℂ)) - g t * Complex.exp (-s * (t : ℂ)) := by
    funext t
    ring
  rw [hfun, integral_sub hf hg]

/-- Left constant multiplication rule for the Laplace transform. -/
theorem laplaceTransform_const_mul (c : ℂ) (f : ℝ → ℂ) (s : ℂ) :
    laplaceTransform (fun t ↦ c * f t) s = c * laplaceTransform f s := by
  simp only [laplaceTransform_eq_integral]
  have hfun :
      (fun t : ℝ ↦ c * f t * Complex.exp (-s * (t : ℂ))) =
        fun t : ℝ ↦ c * (f t * Complex.exp (-s * (t : ℂ))) := by
    funext t
    ring
  rw [hfun, integral_const_mul]

/-- Scalar multiplication rule for the Laplace transform. -/
theorem laplaceTransform_smul (c : ℂ) (f : ℝ → ℂ) (s : ℂ) :
    laplaceTransform (fun t ↦ c • f t) s = c • laplaceTransform f s :=
  laplaceTransform_const_mul c f s

/-- Negation rule for the Laplace transform. -/
theorem laplaceTransform_neg (f : ℝ → ℂ) (s : ℂ) :
    laplaceTransform (fun t ↦ -f t) s = -laplaceTransform f s := by
  simpa using laplaceTransform_const_mul (-1 : ℂ) f s

/-- Congruence of the Laplace transform for functions agreeing on `(0, ∞)`. -/
theorem laplaceTransform_congr_Ioi {f g : ℝ → ℂ} {s : ℂ}
    (hfg : ∀ t ∈ Ioi (0 : ℝ), f t = g t) :
    laplaceTransform f s = laplaceTransform g s := by
  simp only [laplaceTransform_eq_integral]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [hfg t ht]

/-- Exponential-multiplication (frequency-shift) rule: `ℒ(e^{at} f(t))(s) = ℒ(f)(s - a)`. -/
theorem laplaceTransform_exp_mul (f : ℝ → ℂ) (a s : ℂ) :
    laplaceTransform (fun t : ℝ ↦ Complex.exp (a * (t : ℂ)) * f t) s =
      laplaceTransform f (s - a) := by
  simp only [laplaceTransform_eq_integral]
  congr 1
  funext t
  calc
    Complex.exp (a * (t : ℂ)) * f t * Complex.exp (-s * (t : ℂ))
        = f t * (Complex.exp (a * (t : ℂ)) * Complex.exp (-s * (t : ℂ))) := by ring
    _ = f t * Complex.exp (a * (t : ℂ) + -s * (t : ℂ)) := by rw [Complex.exp_add]
    _ = f t * Complex.exp (-(s - a) * (t : ℂ)) := by congr 2; ring

/-- Positive scaling rule: `ℒ(f(at))(s) = a⁻¹ * ℒ(f)(s / a)` for `a > 0`. -/
theorem laplaceTransform_comp_mul_left (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (s : ℂ) :
    laplaceTransform (fun t : ℝ ↦ f (a * t)) s =
      (a : ℂ)⁻¹ * laplaceTransform f (s / (a : ℂ)) := by
  simp only [laplaceTransform_eq_integral]
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hfun :
      (fun t : ℝ ↦ f (a * t) * Complex.exp (-s * (t : ℂ))) =
        fun t : ℝ ↦ f (a * t) * Complex.exp (-(s / (a : ℂ)) * ((a * t : ℝ) : ℂ)) := by
    funext t
    congr 2
    push_cast
    field_simp [ha0]
  rw [hfun]
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ f u * Complex.exp (-(s / (a : ℂ)) * (u : ℂ))) (0 : ℝ) ha
  simp only [mul_zero] at hchg
  rw [hchg, Complex.real_smul, Complex.ofReal_inv]

end TruncationAndLinearity

section ExponentialAndConstantPairs

/-- Complex exponential integrability on `(0, ∞)` for `a.re < s.re`. -/
theorem integrableOn_cexp_mul_cexp_Ioi {a s : ℂ} (h : a.re < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (a * (t : ℂ)) * Complex.exp (-s * (t : ℂ))) (Ioi 0) := by
  have hre : (a - s).re < 0 := by
    simp only [Complex.sub_re]
    linarith
  have hint := integrableOn_exp_mul_complex_Ioi hre 0
  refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [← Complex.exp_add]
  ring_nf

/-- Finite Laplace transform of the constant function `1` for `s ≠ 0` and `0 ≤ T`. -/
theorem finiteLaplaceTransform_one {s : ℂ} (hs : s ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    finiteLaplaceTransform (fun _ ↦ (1 : ℂ)) s T = (1 - Complex.exp (-s * (T : ℂ))) / s := by
  rw [finiteLaplaceTransform_eq_integral, ← intervalIntegral.integral_of_le hT]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ ↦ -Complex.exp (-s * (x : ℂ)) / s)
        (1 * Complex.exp (-s * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)))
        (Complex.exp (-s * (t : ℂ)) * (-s)) t := h1.cexp
    have h3 : HasDerivAt (fun x : ℝ ↦ -Complex.exp (-s * (x : ℂ)) / s)
        (-(Complex.exp (-s * (t : ℂ)) * (-s)) / s) t := (h2.neg).div_const s
    convert h3 using 1
    field_simp [hs]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 : ℂ) * Complex.exp (-s * (t : ℂ))) volume 0 T := by
    exact (Continuous.intervalIntegrable (by fun_prop) 0 T)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  ring

/-- Laplace transform of the exponential function `e^{at}` when `Re a < Re s`. -/
theorem laplaceTransform_exp {a s : ℂ} (h : a.re < s.re) :
    laplaceTransform (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) s = 1 / (s - a) := by
  rw [laplaceTransform_eq_integral]
  have hre : (a - s).re < 0 := by
    simp only [Complex.sub_re]
    linarith
  have hfun :
      (fun t : ℝ ↦ Complex.exp (a * (t : ℂ)) * Complex.exp (-s * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp ((a - s) * (t : ℂ)) := by
    funext t
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hfun, integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hne : s - a ≠ 0 := by
    intro hzero
    have : (a - s).re = 0 := by
      have : a - s = -(s - a) := by ring
      rw [this, hzero, neg_zero, Complex.zero_re]
    linarith
  have hne' : a - s ≠ 0 := by
    intro hzero
    exact hne (by linear_combination -hzero)
  field_simp [hne, hne']
  ring

/-- Laplace transform of the constant function `1` for `Re s > 0`. -/
theorem laplaceTransform_one {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform (fun _ ↦ (1 : ℂ)) s = 1 / s := by
  have h := laplaceTransform_exp (a := 0) (s := s) (by simpa using hs)
  simpa using h

/-- Laplace transform of a constant function `c` for `Re s > 0`. -/
theorem laplaceTransform_const (c : ℂ) {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform (fun _ ↦ c) s = c / s := by
  have h := laplaceTransform_const_mul c (fun _ ↦ (1 : ℂ)) s
  simpa [laplaceTransform_one hs, div_eq_mul_inv] using h

end ExponentialAndConstantPairs

section Derivatives

/-- Auxiliary helper: `HasDerivAt` for `t ↦ Complex.exp (-s * t)`. -/
private theorem hasDerivAt_cexp_neg_mul (s : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)))
      (-s * Complex.exp (-s * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
  simpa [mul_comm] using h1.cexp

/-- Finite-interval integration-by-parts formula for the first derivative (`eq:finite-deriv`):
`ℒ_T(f')(s) = s ℒ_T(f)(s) - f(0) + e^{-sT} f(T)`. -/
theorem finiteLaplaceTransform_deriv {f : ℝ → ℂ} {s : ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t ∈ uIcc (0 : ℝ) T, DifferentiableAt ℝ f t)
    (hf' : IntervalIntegrable (deriv f) volume 0 T) :
    finiteLaplaceTransform (deriv f) s T =
      s * finiteLaplaceTransform f s T - f 0 + Complex.exp (-s * (T : ℂ)) * f T := by
  simp only [finiteLaplaceTransform_eq_integral, ← intervalIntegral.integral_of_le hT]
  have hu : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt f (deriv f t) t :=
    fun t ht ↦ (hf t ht).hasDerivAt
  have hv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)))
        (-s * Complex.exp (-s * (t : ℂ))) t :=
    fun t _ ↦ hasDerivAt_cexp_neg_mul s t
  have hv' : IntervalIntegrable (fun t : ℝ ↦ -s * Complex.exp (-s * (t : ℂ))) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hf' hv'
  have hlhs :
      (∫ t in (0 : ℝ)..T, f t * (-s * Complex.exp (-s * (t : ℂ)))) =
        -s * ∫ t in (0 : ℝ)..T, f t * Complex.exp (-s * (t : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  rw [hlhs] at hibp
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hibp
  linear_combination hibp

/-- From integrability of `f(t) e^{-st}` and `f'(t) e^{-st}` on `(0, ∞)`, the exponentially
weighted boundary term `e^{-sT} f(T)` vanishes as `T → +∞`. -/
theorem tendsto_cexp_mul_zero_of_integrable {f : ℝ → ℂ} {s : ℂ}
    (hf : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (fun t : ℝ ↦ f t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hf'_int : IntegrableOn (fun t : ℝ ↦ deriv f t * Complex.exp (-s * (t : ℂ))) (Ioi 0)) :
    Tendsto (fun T : ℝ ↦ Complex.exp (-s * (T : ℂ)) * f T) atTop (𝓝 0) := by
  let g : ℝ → ℂ := fun t ↦ f t * Complex.exp (-s * (t : ℂ))
  let g' : ℝ → ℂ := fun t ↦
    deriv f t * Complex.exp (-s * (t : ℂ)) + f t * (-s * Complex.exp (-s * (t : ℂ)))
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    exact (hf t ht).hasDerivAt.mul (hasDerivAt_cexp_neg_mul s t)
  have hg'_int : IntegrableOn g' (Ioi 0) := by
    have h2 : IntegrableOn (fun t : ℝ ↦ f t * (-s * Complex.exp (-s * (t : ℂ)))) (Ioi 0) := by
      have hrew : (fun t : ℝ ↦ f t * (-s * Complex.exp (-s * (t : ℂ)))) =
          fun t : ℝ ↦ (-s) * (f t * Complex.exp (-s * (t : ℂ))) := by
        funext t
        ring
      rw [hrew]
      exact hf_int.const_mul (-s)
    exact hf'_int.add h2
  have hlim : Tendsto g atTop (𝓝 0) :=
    MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv hg'_int hf_int
  refine hlim.congr fun T ↦ ?_
  simp only [g, mul_comm]

/-- Helper: integrability of `g t * exp (-s * t)` on `(0, ∞)` implies interval integrability of
`g` on `[0, T]` for `T ≥ 0`. -/
private theorem intervalIntegrable_of_integrableOn_mul_cexp {g : ℝ → ℂ} {s : ℂ}
    (hg : IntegrableOn (fun t : ℝ ↦ g t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable g volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hsub : IntegrableOn (fun t : ℝ ↦ g t * Complex.exp (-s * (t : ℂ))) (Ioc 0 T) :=
    hg.mono_set Ioc_subset_Ioi_self
  have hcont : ContinuousOn (fun t : ℝ ↦ Complex.exp (s * (t : ℂ))) (Icc 0 T) := by
    fun_prop
  have hmul := hsub.mul_continuousOn_of_subset hcont measurableSet_Ioc isCompact_Icc
    Ioc_subset_Icc_self
  refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
  calc
    g t * Complex.exp (-s * (t : ℂ)) * Complex.exp (s * (t : ℂ))
        = g t * (Complex.exp (-s * (t : ℂ)) * Complex.exp (s * (t : ℂ))) := by ring
    _ = g t * Complex.exp (-s * (t : ℂ) + s * (t : ℂ)) := by rw [Complex.exp_add]
    _ = g t := by simp

/-- First-derivative rule (`eq:deriv-intro`): `ℒ(f')(s) = s ℒ(f)(s) - f(0)` under explicit
boundary-decay hypothesis `e^{-sT} f(T) → 0`. -/
theorem laplaceTransform_deriv_of_tendsto {f : ℝ → ℂ} {s : ℂ}
    (hf : ∀ t ∈ Ici (0 : ℝ), DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (fun t : ℝ ↦ f t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hf'_int : IntegrableOn (fun t : ℝ ↦ deriv f t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hlim : Tendsto (fun T : ℝ ↦ Complex.exp (-s * (T : ℂ)) * f T) atTop (𝓝 0)) :
    laplaceTransform (deriv f) s = s * laplaceTransform f s - f 0 := by
  have hlhs : Tendsto (fun T : ℝ ↦ finiteLaplaceTransform (deriv f) s T) atTop
      (𝓝 (laplaceTransform (deriv f) s)) :=
    tendsto_finiteLaplaceTransform hf'_int
  have hrhs_lim : Tendsto
      (fun T : ℝ ↦ s * finiteLaplaceTransform f s T - f 0 + Complex.exp (-s * (T : ℂ)) * f T)
      atTop (𝓝 (s * laplaceTransform f s - f 0 + 0)) := by
    exact (((tendsto_finiteLaplaceTransform hf_int).const_mul s).sub tendsto_const_nhds).add hlim
  have heq : ∀ᶠ T : ℝ in atTop,
      finiteLaplaceTransform (deriv f) s T =
        s * finiteLaplaceTransform f s T - f 0 + Complex.exp (-s * (T : ℂ)) * f T := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    refine finiteLaplaceTransform_deriv hT ?_
      (intervalIntegrable_of_integrableOn_mul_cexp hf'_int hT)
    intro t ht
    rw [uIcc_of_le hT] at ht
    exact hf t ht.1
  have hlhs' := hrhs_lim.congr' (heq.mono fun _ h ↦ h.symm)
  simpa using tendsto_nhds_unique hlhs hlhs'

/-- First-derivative rule (`eq:deriv-intro`): `ℒ(f')(s) = s ℒ(f)(s) - f(0)`, deriving boundary
vanishing automatically from integrability of `f(t) e^{-st}` and `f'(t) e^{-st}` on `(0, ∞)`. -/
theorem laplaceTransform_deriv {f : ℝ → ℂ} {s : ℂ}
    (hf : ∀ t ∈ Ici (0 : ℝ), DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (fun t : ℝ ↦ f t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hf'_int : IntegrableOn (fun t : ℝ ↦ deriv f t * Complex.exp (-s * (t : ℂ))) (Ioi 0)) :
    laplaceTransform (deriv f) s = s * laplaceTransform f s - f 0 :=
  laplaceTransform_deriv_of_tendsto hf hf_int hf'_int
    (tendsto_cexp_mul_zero_of_integrable (fun t ht ↦ hf t ht.le) hf_int hf'_int)

/-- Finite-interval iterated-derivative formula for `C^n` functions on `[0, T]` (`T ≥ 0`). -/
theorem finiteLaplaceTransform_iteratedDeriv (n : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ n f)
    (s : ℂ) {T : ℝ} (hT : 0 ≤ T) :
    finiteLaplaceTransform (iteratedDeriv n f) s T =
      s ^ n * finiteLaplaceTransform f s T
        - ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f 0
        + Complex.exp (-s * (T : ℂ)) *
            ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f T := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty,
      sub_zero, mul_zero, add_zero]
  | succ n ih =>
    have hfn : ContDiff ℝ n f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hstep :
        finiteLaplaceTransform (iteratedDeriv (n + 1) f) s T =
          s * finiteLaplaceTransform (iteratedDeriv n f) s T
            - iteratedDeriv n f 0
            + Complex.exp (-s * (T : ℂ)) * iteratedDeriv n f T := by
      rw [iteratedDeriv_succ]
      refine finiteLaplaceTransform_deriv hT ?_ ?_
      · intro t _
        exact (hf.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)) t
      · rw [← iteratedDeriv_succ]
        exact (hf.continuous_iteratedDeriv (n + 1) le_rfl).intervalIntegrable 0 T
    rw [hstep, ih hfn]
    have hsum_shift : ∀ g : ℕ → ℂ,
        s * (∑ k ∈ Finset.range n, s ^ (n - 1 - k) * g k) + g n =
          ∑ k ∈ Finset.range (n + 1), s ^ (n - k) * g k := by
      intro g
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.sub_self, pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hexp : n - 1 - k + 1 = n - k := by omega
      calc
        s * (s ^ (n - 1 - k) * g k) = s ^ (n - 1 - k + 1) * g k := by
          rw [pow_succ']
          ring
        _ = s ^ (n - k) * g k := by rw [hexp]
    have h0 := hsum_shift (fun k ↦ iteratedDeriv k f 0)
    have hTsum := hsum_shift (fun k ↦ iteratedDeriv k f T)
    simp only [Nat.add_sub_cancel]
    calc
      s * (s ^ n * finiteLaplaceTransform f s T
            - ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f 0
            + Complex.exp (-s * (T : ℂ)) *
                ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f T)
          - iteratedDeriv n f 0
          + Complex.exp (-s * (T : ℂ)) * iteratedDeriv n f T
        = s ^ (n + 1) * finiteLaplaceTransform f s T
            - (s * ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f 0
                + iteratedDeriv n f 0)
            + Complex.exp (-s * (T : ℂ)) *
                (s * ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f T
                  + iteratedDeriv n f T) := by
          rw [pow_succ']
          ring
      _ = s ^ (n + 1) * finiteLaplaceTransform f s T
            - ∑ k ∈ Finset.range (n + 1), s ^ (n - k) * iteratedDeriv k f 0
            + Complex.exp (-s * (T : ℂ)) *
                ∑ k ∈ Finset.range (n + 1), s ^ (n - k) * iteratedDeriv k f T := by
          rw [h0, hTsum]

/-- Iterated-derivative formula (`eq:nth-deriv`):
`ℒ(f^{(n)})(s) = s^n ℒ(f)(s) - ∑_{k=0}^{n-1} s^{n-1-k} f^{(k)}(0)` under explicit convergence of
the endpoint sum `e^{-sT} ∑_{k=0}^{n-1} s^{n-1-k} f^{(k)}(T) → 0`. -/
theorem laplaceTransform_iteratedDeriv (n : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ n f) {s : ℂ}
    (hf_int : IntegrableOn (fun t : ℝ ↦ f t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hfn_int : IntegrableOn
      (fun t : ℝ ↦ iteratedDeriv n f t * Complex.exp (-s * (t : ℂ))) (Ioi 0))
    (hlim : Tendsto
      (fun T : ℝ ↦ Complex.exp (-s * (T : ℂ)) *
        ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f T)
      atTop (𝓝 0)) :
    laplaceTransform (iteratedDeriv n f) s =
      s ^ n * laplaceTransform f s
        - ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f 0 := by
  have hlhs : Tendsto (fun T : ℝ ↦ finiteLaplaceTransform (iteratedDeriv n f) s T) atTop
      (𝓝 (laplaceTransform (iteratedDeriv n f) s)) :=
    tendsto_finiteLaplaceTransform hfn_int
  have hrhs_lim : Tendsto
      (fun T : ℝ ↦
        s ^ n * finiteLaplaceTransform f s T
          - ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f 0
          + Complex.exp (-s * (T : ℂ)) *
              ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f T)
      atTop
      (𝓝 (s ^ n * laplaceTransform f s
          - ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f 0 + 0)) := by
    exact (((tendsto_finiteLaplaceTransform hf_int).const_mul (s ^ n)).sub
      tendsto_const_nhds).add hlim
  have heq : ∀ᶠ T : ℝ in atTop,
      finiteLaplaceTransform (iteratedDeriv n f) s T =
        s ^ n * finiteLaplaceTransform f s T
          - ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f 0
          + Complex.exp (-s * (T : ℂ)) *
              ∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f T := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact finiteLaplaceTransform_iteratedDeriv n hf s hT
  have hlhs' := hrhs_lim.congr' (heq.mono fun _ h ↦ h.symm)
  simpa using tendsto_nhds_unique hlhs hlhs'

end Derivatives

section PowersAndTrigonometricPairs

/-- For `Re s > 0`, `t^k * exp (-s * t)` tends to `0` as `t → +∞`. -/
theorem tendsto_pow_mul_cexp_neg_atTop (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (-s * (t : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hreal : Tendsto (fun t : ℝ ↦ (s.re * t) ^ k * Real.exp (-(s.re * t))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (Filter.Tendsto.const_mul_atTop hs tendsto_id)
  have hscaled : Tendsto (fun t : ℝ ↦ (s.re ^ k)⁻¹ * ((s.re * t) ^ k * Real.exp (-(s.re * t))))
      atTop (𝓝 0) := by
    simpa using hreal.const_mul (s.re ^ k)⁻¹
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hre : (-s * (t : ℂ)).re = -(s.re * t) := by
    simp [Complex.mul_re]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp, hre]
  have hsr : s.re ^ k ≠ 0 := pow_ne_zero k hs.ne'
  rw [mul_pow]
  field_simp [hsr]

/-- For `Re s > 0`, `t ↦ t^k * exp (-s * t)` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_cexp_Ioi (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (-s * (t : ℂ))) (Ioi 0) := by
  let a : ℝ := s.re / 2
  have ha : 0 < a := half_pos hs
  have hlim : Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-a * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (a * t) ^ k * Real.exp (-(a * t))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (Filter.Tendsto.const_mul_atTop ha tendsto_id)
    have h2 := h1.const_mul (a ^ k)⁻¹
    simp only [mul_zero] at h2
    refine h2.congr fun t ↦ ?_
    have ha' : a ^ k ≠ 0 := pow_ne_zero k ha.ne'
    rw [mul_pow, neg_mul]
    field_simp [ha']
  have hcont : Continuous (fun t : ℝ ↦ t ^ k * Real.exp (-a * t)) := by fun_prop
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hlim) 1 one_pos
  have hcomp : IsCompact (Icc (0 : ℝ) (max R 0)) := isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  let C : ℝ := max C₀ 1
  have hdom : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-a * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul C
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := ht.le
  have hre : (-s * (t : ℂ)).re = -a * t + -a * t := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero, a]
    ring
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0, Complex.norm_exp, hre,
    Real.exp_add, ← mul_assoc]
  have hbound : t ^ k * Real.exp (-a * t) ≤ C := by
    by_cases hle : t ≤ max R 0
    · exact le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hC₀ t ⟨ht0, hle⟩))
        (le_max_left C₀ 1)
    · have hge : R ≤ t := le_trans (le_max_left R 0) (le_of_not_ge hle)
      have hlt := hR t hge
      rw [Real.dist_eq, sub_zero] at hlt
      exact le_trans (le_trans (le_abs_self _) hlt.le) (le_max_right C₀ 1)
  exact mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

/-- Laplace transform of monomials `t^k` for `Re s > 0`: `ℒ(t^k)(s) = k! / s^{k+1}`. -/
theorem laplaceTransform_pow (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform (fun t : ℝ ↦ (t : ℂ) ^ k) s = (k.factorial : ℂ) / s ^ (k + 1) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  induction k with
  | zero =>
    simpa using laplaceTransform_one hs
  | succ k ih =>
    have hderiv_eq :
        deriv (fun t : ℝ ↦ (t : ℂ) ^ (k + 1)) = fun t : ℝ ↦ ((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k := by
      funext t
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) t :=
        (hasDerivAt_pow (k + 1) (t : ℂ)).comp_ofReal
      exact h1.deriv
    have hdiff : ∀ t ∈ Ici (0 : ℝ), DifferentiableAt ℝ (fun x : ℝ ↦ (x : ℂ) ^ (k + 1)) t :=
      fun t _ ↦ ((hasDerivAt_pow (k + 1) (t : ℂ)).comp_ofReal).differentiableAt
    have hf_int := integrableOn_pow_mul_cexp_Ioi (k + 1) hs
    have hf'_int : IntegrableOn
        (fun t : ℝ ↦ deriv (fun x : ℝ ↦ (x : ℂ) ^ (k + 1)) t * Complex.exp (-s * (t : ℂ)))
        (Ioi 0) := by
      rw [hderiv_eq]
      have hrew : (fun t : ℝ ↦ ((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k * Complex.exp (-s * (t : ℂ))) =
          fun t : ℝ ↦ ((k + 1 : ℕ) : ℂ) * ((t : ℂ) ^ k * Complex.exp (-s * (t : ℂ))) := by
        funext t
        ring
      rw [hrew]
      exact (integrableOn_pow_mul_cexp_Ioi k hs).const_mul _
    have hrel := laplaceTransform_deriv hdiff hf_int hf'_int
    simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero k), sub_zero] at hrel
    rw [hderiv_eq, laplaceTransform_const_mul, ih] at hrel
    have hfact : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ k
    rw [hfact]
    have hmul : s * laplaceTransform (fun t : ℝ ↦ (t : ℂ) ^ (k + 1)) s =
        ((k + 1 : ℕ) : ℂ) * ((k.factorial : ℂ) / s ^ (k + 1)) := hrel.symm
    have hpow : s ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hs0
    apply mul_left_cancel₀ hs0
    rw [hmul, pow_succ']
    field_simp [hs0, hpow]
    ring

/-- Laplace transform of `t^k / k!` for `Re s > 0` (`eq:powers`): `ℒ(t^k / k!)(s) = 1 / s^{k+1}`. -/
theorem laplaceTransform_pow_div_factorial (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform (fun t : ℝ ↦ (t : ℂ) ^ k / (k.factorial : ℂ)) s = 1 / s ^ (k + 1) := by
  have hfact : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hrew : (fun t : ℝ ↦ (t : ℂ) ^ k / (k.factorial : ℂ)) =
      fun t : ℝ ↦ (k.factorial : ℂ)⁻¹ * (t : ℂ) ^ k := by
    funext t
    ring
  rw [hrew, laplaceTransform_const_mul, laplaceTransform_pow k hs]
  field_simp [hfact]

/-- Algebraic factorization `s² + ω² = (s - iω)(s + iω)` (`eq:factor`). -/
theorem sq_add_sq_eq_mul (s : ℂ) (ω : ℝ) :
    s ^ 2 + (ω : ℂ) ^ 2 = (s - Complex.I * (ω : ℂ)) * (s + Complex.I * (ω : ℂ)) := by
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Nonvanishing of `s - iω` on the open right half-plane `Re s > 0`. -/
theorem sub_I_mul_ne_zero {s : ℂ} (hs : 0 < s.re) (ω : ℝ) :
    s - Complex.I * (ω : ℂ) ≠ 0 := by
  intro h
  have hre : (s - Complex.I * (ω : ℂ)).re = s.re := by simp
  rw [h, Complex.zero_re] at hre
  linarith

/-- Nonvanishing of `s + iω` on the open right half-plane `Re s > 0`. -/
theorem add_I_mul_ne_zero {s : ℂ} (hs : 0 < s.re) (ω : ℝ) :
    s + Complex.I * (ω : ℂ) ≠ 0 := by
  intro h
  have hre : (s + Complex.I * (ω : ℂ)).re = s.re := by simp
  rw [h, Complex.zero_re] at hre
  linarith

/-- Nonvanishing of `s² + ω²` on the open right half-plane `Re s > 0`. -/
theorem sq_add_sq_ne_zero {s : ℂ} (hs : 0 < s.re) (ω : ℝ) :
    s ^ 2 + (ω : ℂ) ^ 2 ≠ 0 := by
  rw [sq_add_sq_eq_mul]
  exact mul_ne_zero (sub_I_mul_ne_zero hs ω) (add_I_mul_ne_zero hs ω)

/-- Laplace transform of `cos (ω t)` for `Re s > 0` (`eq:sin-cos`): `s / (s² + ω²)`. -/
theorem laplaceTransform_cos (ω : ℝ) {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform (fun t : ℝ ↦ Complex.cos ((ω : ℂ) * (t : ℂ))) s =
      s / (s ^ 2 + (ω : ℂ) ^ 2) := by
  have hcos : (fun t : ℝ ↦ Complex.cos ((ω : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ (2 : ℂ)⁻¹ *
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) +
          Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ))) := by
    funext t
    rw [Complex.cos]
    have h1 : (ω : ℂ) * (t : ℂ) * Complex.I = Complex.I * (ω : ℂ) * (t : ℂ) := by ring
    have h2 : -((ω : ℂ) * (t : ℂ)) * Complex.I = -(Complex.I * (ω : ℂ)) * (t : ℂ) := by ring
    rw [h1, h2]
    ring
  have hre1 : (Complex.I * (ω : ℂ)).re < s.re := by simpa using hs
  have hre2 : (-(Complex.I * (ω : ℂ))).re < s.re := by simpa using hs
  rw [hcos, laplaceTransform_const_mul,
    laplaceTransform_add (integrableOn_cexp_mul_cexp_Ioi hre1)
      (integrableOn_cexp_mul_cexp_Ioi hre2),
    laplaceTransform_exp hre1, laplaceTransform_exp hre2]
  have h1 : s - Complex.I * (ω : ℂ) ≠ 0 := sub_I_mul_ne_zero hs ω
  have h2 : s + Complex.I * (ω : ℂ) ≠ 0 := add_I_mul_ne_zero hs ω
  have h3 : s ^ 2 + (ω : ℂ) ^ 2 ≠ 0 := sq_add_sq_ne_zero hs ω
  have hsub : s - -(Complex.I * (ω : ℂ)) = s + Complex.I * (ω : ℂ) := by ring
  rw [hsub]
  field_simp [h1, h2, h3]
  rw [sq_add_sq_eq_mul]
  ring

/-- Laplace transform of the exponential form of `sin (ω t)` for `Re s > 0`:
`ℒ((e^{iωt} - e^{-iωt}) / (2i))(s) = ω / (s² + ω²)`. -/
theorem laplaceTransform_sin_exp (ω : ℝ) {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform
        (fun t : ℝ ↦
          (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) / (2 * Complex.I)) s =
      (ω : ℂ) / (s ^ 2 + (ω : ℂ) ^ 2) := by
  have hrew :
      (fun t : ℝ ↦
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
          Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) / (2 * Complex.I)) =
      fun t : ℝ ↦ (2 * Complex.I)⁻¹ *
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
          Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ))) := by
    funext t
    have hneg : -Complex.I * (ω : ℂ) * (t : ℂ) = -(Complex.I * (ω : ℂ)) * (t : ℂ) := by ring
    rw [hneg]
    ring
  have hre1 : (Complex.I * (ω : ℂ)).re < s.re := by simpa using hs
  have hre2 : (-(Complex.I * (ω : ℂ))).re < s.re := by simpa using hs
  rw [hrew, laplaceTransform_const_mul,
    laplaceTransform_sub (integrableOn_cexp_mul_cexp_Ioi hre1)
      (integrableOn_cexp_mul_cexp_Ioi hre2),
    laplaceTransform_exp hre1, laplaceTransform_exp hre2]
  have h1 : s - Complex.I * (ω : ℂ) ≠ 0 := sub_I_mul_ne_zero hs ω
  have h2 : s + Complex.I * (ω : ℂ) ≠ 0 := add_I_mul_ne_zero hs ω
  have h3 : s ^ 2 + (ω : ℂ) ^ 2 ≠ 0 := sq_add_sq_ne_zero hs ω
  have hsub : s - -(Complex.I * (ω : ℂ)) = s + Complex.I * (ω : ℂ) := by ring
  rw [hsub]
  field_simp [h1, h2, h3, Complex.I_ne_zero]
  rw [sq_add_sq_eq_mul]
  ring

/-- Laplace transform of `sin (ω t)` for `Re s > 0` (`eq:sin-cos`): `ω / (s² + ω²)`. -/
theorem laplaceTransform_sin (ω : ℝ) {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform (fun t : ℝ ↦ Complex.sin ((ω : ℂ) * (t : ℂ))) s =
      (ω : ℂ) / (s ^ 2 + (ω : ℂ) ^ 2) := by
  have hsin : (fun t : ℝ ↦ Complex.sin ((ω : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
          Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))) / (2 * Complex.I) := by
    funext t
    rw [Complex.sin]
    have h1 : -((ω : ℂ) * (t : ℂ)) * Complex.I = -Complex.I * (ω : ℂ) * (t : ℂ) := by ring
    have h2 : (ω : ℂ) * (t : ℂ) * Complex.I = Complex.I * (ω : ℂ) * (t : ℂ) := by ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [hsin]
  exact laplaceTransform_sin_exp ω hs

end PowersAndTrigonometricPairs

end Papers.arxiv_2608_07384
