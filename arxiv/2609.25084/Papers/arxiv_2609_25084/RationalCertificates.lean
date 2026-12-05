module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Uniform.Support

/-!
# Rational Certificates and Elementary Kernel Calculations

Analytic evaluations and rational bounds underlying the finite-state counterexamples to Ross's
second queueing conjecture in `arXiv:2609.25084v1`.

## Main declarations

* `Papers.«arxiv-2609.25084».oscillatoryKernel` — the damped oscillatory kernel
  `∫ u in 0..1, (1 - u) * exp (-d * c * u) * cos (c * u)` together with `oscillatoryKernel_def`,
  `oscillatoryKernel_apply`, complex representation `oscillatoryKernel_eq_re`, closed-form
  evaluation `oscillatoryKernel_nat_mul_pi`, zero-damping identities `oscillatoryKernel_zero_left`,
  `oscillatoryKernel_zero_right`, `oscillatoryKernel_zero_zero`, and damping bound
  `abs_oscillatoryKernel_sub_zero_le`.
* `Papers.«arxiv-2609.25084».endpointGap` — the cyclic endpoint difference `(I_d(3π) - I_d(2π)) / 2`
  with `endpointGap_def`, `endpointGap_apply`, `endpointGap_eq`, `endpointGap_gt_certificate`,
  `endpointGap_certificate_gt_one_div_320`, and `endpointGap_gt_one_div_320`.
* `Papers.«arxiv-2609.25084».cyclicDamping` — the cyclic generator damping `tan (π / m) + η` with
  `cyclicDamping_def`, `cyclicDamping_apply`, `three_div_64_lt_cyclicDamping_64`,
  `cyclicDamping_64_lt_certificate`, `certificate_64_lt_one_div_20`,
  `cyclicDamping_64_lt_one_div_20`, `cyclicDamping_64_add_lt_one_div_20`, and
  `cyclicDamping_inv_lt`.
* Uniform service law certificates on `[1 - h, 1 + h]` (`isProbabilityMeasure_cond_Icc`,
  `support_cond_Icc`, `ae_mem_cond_Icc`, `Icc_one_sub_add_subset_Ici`, `ae_nonneg_cond_Icc`,
  `integral_id_cond_Icc`, `variance_id_cond_Icc`, `integral_sq_cond_Icc`) and specializations to
  `[99 / 100, 101 / 100]`, plus the 64-state margin (`margin_64_gt_certificate`,
  `margin_64_certificate_gt`, `margin_64_gt`) and 128-state positive autocovariance margin
  (`positiveCov_nonoscillating_gap_gt`, `margin_128_gt_certificate`, `margin_128_certificate_gt`,
  `margin_128_gt`).
* Many-peaks rational certificates (`undamped_odd_sub_even_prev_gt`,
  `undamped_odd_sub_even_next_gt`, `damping_loss_prev_lt`, `damping_loss_next_lt`,
  `manyPeaks_prev_margin_gt_certificate`, `manyPeaks_next_margin_gt_certificate`,
  `manyPeaks_certificate_gt`, `manyPeaks_prev_margin_gt`, `manyPeaks_next_margin_gt`).
* `Papers.«arxiv-2609.25084».twoArrivalWorkload`, `Papers.«arxiv-2609.25084».twoArrivalParallel`
  — two-arrival unit-service interaction and its exact piecewise formula and integrals
  (`intervalIntegral_twoArrivalWorkload_sub_parallel`,
  `integral_Ioi_twoArrivalWorkload_sub_parallel`).

## Source correspondence

* `\eqref{eq:Id}` (`main.tex` L337): `oscillatoryKernel`.
* Appendix B (`\label{app:check}`, `main.tex` L776): `oscillatoryKernel_eq_re`, Table 1
  (`\label{tab:constants}`, `main.tex` L760).
* `\label{lem:endpointgap}`, `\eqref{eq:Gexact}`, `\eqref{eq:Gbound}` (`main.tex` L346–375):
  `endpointGap`, `endpointGap_eq`, `endpointGap_gt_certificate`, `endpointGap_gt_one_div_320`.
* `\eqref{eq:64damping}`, `\eqref{eq:uniformmoments}`, `\eqref{eq:64fullmargin}`,
  `\eqref{eq:positivemargin}` (`main.tex` L398–492): `cyclicDamping`, uniform service moments,
  `margin_64_gt`, `positiveCov_nonoscillating_gap_gt`, `margin_128_gt`.
* Section 5 `\eqref{eq:manygaps}` (`main.tex` L509–538): `cyclicDamping_manyPeaks_lt`,
  `undamped_odd_sub_even_*`, `damping_loss_*`, `manyPeaks_*`.
* Appendix A (`\label{app:pairs}`, `main.tex` L734–755): `twoArrivalWorkload`,
  `twoArrivalParallel`, piecewise regimes, and `integral_Ioi_twoArrivalWorkload_sub_parallel`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25084

open MeasureTheory ProbabilityTheory Real

/-! ### Section 1: Oscillatory damping kernel -/

section OscillatoryKernel

/-- Damped oscillatory kernel `I_d(c) = ∫ u in 0..1, (1 - u) * exp (-d * c * u) * cos (c * u)`. -/
noncomputable def oscillatoryKernel (d c : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-d * c * u) * Real.cos (c * u)

theorem oscillatoryKernel_def :
    oscillatoryKernel = fun d c ↦
      ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-d * c * u) * Real.cos (c * u) :=
  rfl

theorem oscillatoryKernel_apply (d c : ℝ) :
    oscillatoryKernel d c =
      ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-d * c * u) * Real.cos (c * u) :=
  rfl

private lemma complex_linear_exp_integral {z : ℂ} (hz : z ≠ 0) :
    (∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))) =
      (z - 1 + Complex.exp (-z)) / z ^ 2 := by
  let F : ℝ → ℂ := fun u ↦ ((u : ℂ) / z + 1 / z ^ 2 - 1 / z) * Complex.exp (-z * (u : ℂ))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (((1 - u : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) / z + 1 / z ^ 2 - 1 / z) (1 / z) u :=
      ((((hasDerivAt_id (u : ℂ)).div_const z).add_const (1 / z ^ 2)).sub_const
        (1 / z)).comp_ofReal
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)))
        ((-z) * Complex.exp (-z * (u : ℂ))) u := by
      have hexp : HasDerivAt (fun y : ℂ ↦ Complex.exp (-z * y))
          (Complex.exp (-z * (u : ℂ)) * (-z)) (u : ℂ) := by
        simpa only [mul_one, Function.comp_def] using
          (Complex.hasDerivAt_exp (-z * (u : ℂ))).comp (u : ℂ)
            ((hasDerivAt_id (u : ℂ)).const_mul (-z))
      simpa only [mul_comm] using hexp.comp_ofReal
    refine (h1.mul h2).congr_deriv ?_
    push_cast
    field_simp [hz]
    ring
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ ((1 - u : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
  field_simp [hz]
  ring

private lemma ofReal_sub_I_ne_zero (d : ℝ) : (d : ℂ) - Complex.I ≠ 0 := by
  intro h
  have him := congr_arg Complex.im h
  simp at him

/-- Complex representation of the oscillatory kernel for nonzero frequency `c ≠ 0`. -/
theorem oscillatoryKernel_eq_re {d c : ℝ} (hc : c ≠ 0) :
    oscillatoryKernel d c =
      (((c : ℂ) * ((d : ℂ) - Complex.I) - 1 +
          Complex.exp (-((c : ℂ) * ((d : ℂ) - Complex.I)))) /
        (((c : ℂ) * ((d : ℂ) - Complex.I)) ^ 2)).re := by
  let z : ℂ := (c : ℂ) * ((d : ℂ) - Complex.I)
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) (ofReal_sub_I_ne_zero d)
  have hint_c : IntervalIntegrable
      (fun u : ℝ ↦ ((1 - u : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hre : ∀ u : ℝ,
      (((1 - u : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))).re =
        (1 - u) * Real.exp (-d * c * u) * Real.cos (c * u) := by
    intro u
    have hexp : -z * (u : ℂ) =
        ((-d * c * u : ℝ) : ℂ) + ((c * u : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]
      push_cast
      ring
    rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [oscillatoryKernel_apply]
  simp_rw [← hre]
  have hcomm :
      (∫ u in (0 : ℝ)..1,
          Complex.reCLM (((1 - u : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ)))) =
        Complex.reCLM (∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))) :=
    Complex.reCLM.intervalIntegral_comp_comm hint_c
  simpa only [Complex.reCLM_apply] using hcomm.trans
    (congrArg Complex.re (complex_linear_exp_integral hz))

private lemma pi_gt_three_real : (3 : ℝ) < Real.pi := Real.pi_gt_three

private lemma pi_lt_twenty_two_div_seven : Real.pi < 22 / 7 :=
  lt_trans Real.pi_lt_d4 (by norm_num)

private lemma pi_sq_lt_ten : Real.pi ^ 2 < 10 := by
  nlinarith [Real.pi_gt_three, Real.pi_lt_d4]

/-- Closed-form evaluation of `oscillatoryKernel` at positive integer multiples `k * π`. -/
theorem oscillatoryKernel_nat_mul_pi (d : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    oscillatoryKernel d ((k : ℝ) * Real.pi) =
      d / ((k : ℝ) * Real.pi * (1 + d ^ 2)) +
        (1 - d ^ 2) * (1 - (-1 : ℝ) ^ k * Real.exp (-(k : ℝ) * Real.pi * d)) /
          ((k : ℝ) ^ 2 * Real.pi ^ 2 * (1 + d ^ 2) ^ 2) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero hk_ne Real.pi_ne_zero
  rw [oscillatoryKernel_eq_re hc]
  let c : ℝ := (k : ℝ) * Real.pi
  let z : ℂ := (c : ℂ) * ((d : ℂ) - Complex.I)
  let r : ℝ := (-1 : ℝ) ^ k * Real.exp (-(k : ℝ) * Real.pi * d)
  have hdi : (d : ℂ) - Complex.I ≠ 0 := ofReal_sub_I_ne_zero d
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) hdi
  have h1d2 : (1 + d ^ 2 : ℝ) ≠ 0 := by positivity
  have hexp : Complex.exp (-z) = (r : ℂ) := by
    have harg : -z = ((-(k : ℝ) * Real.pi * d : ℝ) : ℂ) +
        (((k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      dsimp only [z, c]
      push_cast
      ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I,
      Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    dsimp only [r]
    push_cast
    ring
  have hz_conj : z * ((d : ℂ) + Complex.I) = ((c * (1 + d ^ 2) : ℝ) : ℂ) := by
    dsimp only [z]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hsq : z ^ 2 * ((d : ℂ) + Complex.I) ^ 2 = ((c ^ 2 * (1 + d ^ 2) ^ 2 : ℝ) : ℂ) := by
    calc z ^ 2 * ((d : ℂ) + Complex.I) ^ 2
        = (z * ((d : ℂ) + Complex.I)) ^ 2 := by ring
      _ = ((c * (1 + d ^ 2) : ℝ) : ℂ) ^ 2 := by rw [hz_conj]
      _ = ((c ^ 2 * (1 + d ^ 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hsplit : (z - 1 + Complex.exp (-z)) / z ^ 2 =
      ((d : ℂ) + Complex.I) / ((c * (1 + d ^ 2) : ℝ) : ℂ) +
        ((r - 1 : ℝ) : ℂ) * ((d : ℂ) + Complex.I) ^ 2 /
          ((c ^ 2 * (1 + d ^ 2) ^ 2 : ℝ) : ℂ) := by
    have hden1 : ((c * (1 + d ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero hc h1d2)
    have hden2 : ((c ^ 2 * (1 + d ^ 2) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 h1d2))
    rw [hexp]
    field_simp [hz, hden1, hden2]
    rw [← hz_conj, ← hsq]
    push_cast
    ring
  rw [hsplit, Complex.add_re, Complex.div_ofReal_re, Complex.div_ofReal_re]
  have hdI2 : (((d : ℂ) + Complex.I) ^ 2).re = d ^ 2 - 1 := by
    simp only [sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, hdI2]
  dsimp only [c, r]
  ring

/-- Zero-damping evaluation of `oscillatoryKernel` at nonzero frequency `c ≠ 0`. -/
theorem oscillatoryKernel_zero_left {c : ℝ} (hc : c ≠ 0) :
    oscillatoryKernel 0 c = (1 - Real.cos c) / c ^ 2 := by
  rw [oscillatoryKernel_eq_re hc]
  have hz : (c : ℂ) * ((0 : ℝ) - Complex.I) = -((c : ℂ) * Complex.I) := by simp
  have hsq : ((c : ℂ) * ((0 : ℝ) - Complex.I)) ^ 2 = ((-(c ^ 2) : ℝ) : ℂ) := by
    rw [hz]
    calc (-((c : ℂ) * Complex.I)) ^ 2
        = (c : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = -(c : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = ((-(c ^ 2) : ℝ) : ℂ) := by push_cast; ring
  have hexp : Complex.exp (-((c : ℂ) * ((0 : ℝ) - Complex.I))) =
      (Real.cos c : ℂ) + (Real.sin c : ℂ) * Complex.I := by
    rw [hz, neg_neg, Complex.exp_ofReal_mul_I]
  rw [hsq, hexp, Complex.div_ofReal_re, hz]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
    Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma integral_const_sub_id (a b c : ℝ) :
    ∫ u in a..b, (c - u) = c * (b - a) - (b ^ 2 - a ^ 2) / 2 := by
  rw [intervalIntegral.integral_sub (f := fun _ ↦ c) (g := fun u ↦ u)
    (continuous_const.intervalIntegrable a b) (continuous_id.intervalIntegrable a b)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
  ring

/-- Evaluation of `oscillatoryKernel` at zero frequency `c = 0`. -/
@[simp]
theorem oscillatoryKernel_zero_right (d : ℝ) : oscillatoryKernel d 0 = 1 / 2 := by
  rw [oscillatoryKernel_apply]
  have h : ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-d * 0 * u) * Real.cos (0 * u) =
      ∫ u in (0 : ℝ)..1, (1 - u) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp
  rw [h, integral_const_sub_id]
  norm_num

/-- Evaluation of `oscillatoryKernel` at `(0, 0)`. -/
theorem oscillatoryKernel_zero_zero : oscillatoryKernel 0 0 = 1 / 2 :=
  oscillatoryKernel_zero_right 0

private lemma integral_one_sub_mul_id : ∫ u in (0 : ℝ)..1, (1 - u) * u = 1 / 6 := by
  have h : (fun u : ℝ ↦ (1 - u) * u) = (fun u : ℝ ↦ u - u ^ 2) := by
    ext u
    ring
  rw [h, intervalIntegral.integral_sub (f := fun u ↦ u) (g := fun u ↦ u ^ 2)
    (continuous_id.intervalIntegrable 0 1) ((continuous_id.pow 2).intervalIntegrable 0 1),
    integral_id, integral_pow]
  norm_num

/-- Damping perturbation bound `|I_d(c) - I_0(c)| ≤ d * c / 6` for `0 ≤ d` and `0 ≤ c`. -/
theorem abs_oscillatoryKernel_sub_zero_le {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) :
    |oscillatoryKernel d c - oscillatoryKernel 0 c| ≤ d * c / 6 := by
  have hi1 : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) * Real.exp (-d * c * u) * Real.cos (c * u)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hi2 : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) * Real.exp (-0 * c * u) * Real.cos (c * u)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [oscillatoryKernel_apply, oscillatoryKernel_apply, ← intervalIntegral.integral_sub hi1 hi2]
  have hrewrite :
      (fun u : ℝ ↦ (1 - u) * Real.exp (-d * c * u) * Real.cos (c * u) -
          (1 - u) * Real.exp (-0 * c * u) * Real.cos (c * u)) =
        (fun u : ℝ ↦ (1 - u) * (Real.exp (-d * c * u) - 1) * Real.cos (c * u)) := by
    ext u
    simp
    ring
  rw [hrewrite]
  have habs_int : IntervalIntegrable
      (fun u : ℝ ↦ |(1 - u) * (Real.exp (-d * c * u) - 1) * Real.cos (c * u)|) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hrhs_int : IntervalIntegrable (fun u : ℝ ↦ d * c * ((1 - u) * u)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hmono : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(1 - u) * (Real.exp (-d * c * u) - 1) * Real.cos (c * u)| ≤ d * c * ((1 - u) * u) := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have hx_nonneg : 0 ≤ d * c * u := by positivity
    have hexp_le : Real.exp (-d * c * u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_ge : 1 - d * c * u ≤ Real.exp (-d * c * u) := by
      linarith [Real.add_one_le_exp (-d * c * u)]
    have hexp_abs : |Real.exp (-d * c * u) - 1| ≤ d * c * u :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(1 - u) * (Real.exp (-d * c * u) - 1) * Real.cos (c * u)|
        = (1 - u) * |Real.exp (-d * c * u) - 1| * |Real.cos (c * u)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu1]
      _ ≤ (1 - u) * (d * c * u) * 1 := by
          gcongr
          exact Real.abs_cos_le_one (c * u)
      _ = d * c * ((1 - u) * u) := by ring
  calc |∫ u in (0 : ℝ)..1, (1 - u) * (Real.exp (-d * c * u) - 1) * Real.cos (c * u)|
      ≤ ∫ u in (0 : ℝ)..1, |(1 - u) * (Real.exp (-d * c * u) - 1) * Real.cos (c * u)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ u in (0 : ℝ)..1, d * c * ((1 - u) * u) :=
        intervalIntegral.integral_mono_on zero_le_one habs_int hrhs_int hmono
    _ = d * c * ∫ u in (0 : ℝ)..1, (1 - u) * u := intervalIntegral.integral_const_mul _ _
    _ = d * c / 6 := by rw [integral_one_sub_mul_id]; ring

end OscillatoryKernel

/-! ### Section 2: Endpoint gap and rational certificate -/

section EndpointGap

/-- Half difference `(I_d(3π) - I_d(2π)) / 2` governing the 64- and 128-state speed comparisons. -/
noncomputable def endpointGap (d : ℝ) : ℝ :=
  (1 / 2) * (oscillatoryKernel d (3 * Real.pi) - oscillatoryKernel d (2 * Real.pi))

theorem endpointGap_def :
    endpointGap = fun d ↦
      (1 / 2) * (oscillatoryKernel d (3 * Real.pi) - oscillatoryKernel d (2 * Real.pi)) :=
  rfl

theorem endpointGap_apply (d : ℝ) :
    endpointGap d =
      (1 / 2) * (oscillatoryKernel d (3 * Real.pi) - oscillatoryKernel d (2 * Real.pi)) :=
  rfl

/-- Exact closed-form expression for `endpointGap d`. -/
theorem endpointGap_eq (d : ℝ) :
    endpointGap d =
      -d / (12 * Real.pi * (1 + d ^ 2)) +
        (1 - d ^ 2) / (72 * Real.pi ^ 2 * (1 + d ^ 2) ^ 2) *
          (-5 + 4 * Real.exp (-3 * Real.pi * d) + 9 * Real.exp (-2 * Real.pi * d)) := by
  have h3 := oscillatoryKernel_nat_mul_pi d (k := 3) (by decide)
  have h2 := oscillatoryKernel_nat_mul_pi d (k := 2) (by decide)
  norm_num at h3 h2
  rw [endpointGap_apply, h3, h2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : 1 + d ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hd]
  ring

/-- Rational certificate `endpointGap d > 363599 / 115776720` for `0 ≤ d ≤ 1 / 20`. -/
theorem endpointGap_gt_certificate {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 20) :
    (363599 / 115776720 : ℝ) < endpointGap d := by
  rw [endpointGap_eq]
  have hpi_gt : (3 : ℝ) < Real.pi := pi_gt_three_real
  have hpi_lt : Real.pi < 22 / 7 := pi_lt_twenty_two_div_seven
  have hpi_sq_lt : Real.pi ^ 2 < 10 := pi_sq_lt_ten
  have hexp3 : 1 - 3 * Real.pi * d ≤ Real.exp (-3 * Real.pi * d) := by
    linarith [Real.add_one_le_exp (-3 * Real.pi * d)]
  have hexp2 : 1 - 2 * Real.pi * d ≤ Real.exp (-2 * Real.pi * d) := by
    linarith [Real.add_one_le_exp (-2 * Real.pi * d)]
  have hpid_lt : Real.pi * d < (22 / 7) * (1 / 20) := by
    calc Real.pi * d
        ≤ Real.pi * (1 / 20) := mul_le_mul_of_nonneg_left hd1 Real.pi_pos.le
      _ < (22 / 7) * (1 / 20) := mul_lt_mul_of_pos_right hpi_lt (by norm_num)
  have hbrack_gt : (23 / 7 : ℝ) <
      -5 + 4 * Real.exp (-3 * Real.pi * d) + 9 * Real.exp (-2 * Real.pi * d) := by
    linarith
  have hd_sq_le : d ^ 2 ≤ 1 / 400 := by nlinarith
  have hnum_ge : (399 / 400 : ℝ) ≤ 1 - d ^ 2 := by linarith
  have h1d2_le : 1 + d ^ 2 ≤ 401 / 400 := by linarith
  have h1d2_ge : (1 : ℝ) ≤ 1 + d ^ 2 := by nlinarith
  have hden1_gt : (36 : ℝ) < 12 * Real.pi * (1 + d ^ 2) := by nlinarith
  have hfirst_lt : d / (12 * Real.pi * (1 + d ^ 2)) < 1 / 720 := by
    calc d / (12 * Real.pi * (1 + d ^ 2))
        ≤ (1 / 20) / (12 * Real.pi * (1 + d ^ 2)) :=
          div_le_div_of_nonneg_right hd1 (by positivity)
      _ < (1 / 20) / 36 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hden1_gt
      _ = 1 / 720 := by norm_num
  have hden2_lt : 72 * Real.pi ^ 2 * (1 + d ^ 2) ^ 2 < 72 * 10 * (401 / 400) ^ 2 := by
    have hsq_le : (1 + d ^ 2) ^ 2 ≤ (401 / 400) ^ 2 := by nlinarith
    calc 72 * Real.pi ^ 2 * (1 + d ^ 2) ^ 2
        ≤ 72 * Real.pi ^ 2 * (401 / 400) ^ 2 := by gcongr
      _ < 72 * 10 * (401 / 400) ^ 2 := by nlinarith
  have hfrac_gt : (399 / 400 : ℝ) / (72 * 10 * (401 / 400) ^ 2) <
      (1 - d ^ 2) / (72 * Real.pi ^ 2 * (1 + d ^ 2) ^ 2) := by
    calc (399 / 400 : ℝ) / (72 * 10 * (401 / 400) ^ 2)
        < (399 / 400) / (72 * Real.pi ^ 2 * (1 + d ^ 2) ^ 2) :=
          div_lt_div_of_pos_left (by norm_num) (by positivity) hden2_lt
      _ ≤ (1 - d ^ 2) / (72 * Real.pi ^ 2 * (1 + d ^ 2) ^ 2) :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
  have hsecond_gt : (399 / 400 : ℝ) / (72 * 10 * (401 / 400) ^ 2) * (23 / 7) <
      (1 - d ^ 2) / (72 * Real.pi ^ 2 * (1 + d ^ 2) ^ 2) *
        (-5 + 4 * Real.exp (-3 * Real.pi * d) + 9 * Real.exp (-2 * Real.pi * d)) := by
    have hmul1 : (399 / 400 : ℝ) / (72 * 10 * (401 / 400) ^ 2) * (23 / 7) <
        (1 - d ^ 2) / (72 * Real.pi ^ 2 * (1 + d ^ 2) ^ 2) * (23 / 7) := by
      gcongr
    have hmul2 : (1 - d ^ 2) / (72 * Real.pi ^ 2 * (1 + d ^ 2) ^ 2) * (23 / 7) ≤
        (1 - d ^ 2) / (72 * Real.pi ^ 2 * (1 + d ^ 2) ^ 2) *
          (-5 + 4 * Real.exp (-3 * Real.pi * d) + 9 * Real.exp (-2 * Real.pi * d)) := by
      gcongr
    exact hmul1.trans_le hmul2
  have hsum_eq :
      -(1 / 720 : ℝ) + (399 / 400) / (72 * 10 * (401 / 400) ^ 2) * (23 / 7) =
        363599 / 115776720 := by
    norm_num
  have hneg_first : -(1 / 720 : ℝ) < -d / (12 * Real.pi * (1 + d ^ 2)) := by
    rw [neg_div]
    linarith
  linarith [hneg_first, hsecond_gt, hsum_eq]

/-- Rational comparison `363599 / 115776720 > 1 / 320`. -/
theorem endpointGap_certificate_gt_one_div_320 :
    (1 / 320 : ℝ) < 363599 / 115776720 := by
  norm_num

/-- Strict positivity margin `endpointGap d > 1 / 320` for `0 ≤ d ≤ 1 / 20`. -/
theorem endpointGap_gt_one_div_320 {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 20) :
    (1 / 320 : ℝ) < endpointGap d :=
  endpointGap_certificate_gt_one_div_320.trans (endpointGap_gt_certificate hd0 hd1)

end EndpointGap

/-! ### Section 3: 64-state and 128-state rational certificates -/

section FiniteStateCertificates

/-- Cyclic generator damping parameter `tan (π / m) + η`. -/
noncomputable def cyclicDamping (m : ℕ) (η : ℝ) : ℝ :=
  Real.tan (Real.pi / (m : ℝ)) + η

theorem cyclicDamping_def :
    cyclicDamping = fun (m : ℕ) (η : ℝ) ↦ Real.tan (Real.pi / (m : ℝ)) + η :=
  rfl

theorem cyclicDamping_apply (m : ℕ) (η : ℝ) :
    cyclicDamping m η = Real.tan (Real.pi / (m : ℝ)) + η :=
  rfl

private lemma tan_le_div_one_sub_sq {x x₀ : ℝ} (hx0 : 0 ≤ x) (hx1 : x < x₀) (hx₀ : x₀ < 1) :
    Real.tan x < x₀ / (1 - x₀ ^ 2 / 2) := by
  have hcos_pos : 0 < 1 - x₀ ^ 2 / 2 := by nlinarith
  have hcos_lt : 1 - x₀ ^ 2 / 2 < Real.cos x := by
    have hsq : x ^ 2 < x₀ ^ 2 := by nlinarith
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hsin_lt : Real.sin x < x₀ := (Real.sin_le hx0).trans_lt hx1
  rw [Real.tan_eq_sin_div_cos]
  by_cases hsin0 : 0 ≤ Real.sin x
  · calc Real.sin x / Real.cos x
        < x₀ / Real.cos x := div_lt_div_of_pos_right hsin_lt (hcos_pos.trans hcos_lt)
      _ < x₀ / (1 - x₀ ^ 2 / 2) := by
          have hx₀_pos : 0 < x₀ := hx0.trans_lt hx1
          exact div_lt_div_of_pos_left hx₀_pos hcos_pos hcos_lt
  · have hsin_neg : Real.sin x < 0 := lt_of_not_ge hsin0
    have hdiv_neg : Real.sin x / Real.cos x < 0 :=
      div_neg_of_neg_of_pos hsin_neg (hcos_pos.trans hcos_lt)
    have hrhs_pos : 0 < x₀ / (1 - x₀ ^ 2 / 2) :=
      div_pos (hx0.trans_lt hx1) hcos_pos
    exact hdiv_neg.trans hrhs_pos

/-- Lower bound `3 / 64 < cyclicDamping 64 (1 / 2048)`. -/
theorem three_div_64_lt_cyclicDamping_64 :
    (3 / 64 : ℝ) < cyclicDamping 64 (1 / 2048) := by
  rw [cyclicDamping_apply]
  have hx0 : 0 < Real.pi / 64 := div_pos Real.pi_pos (by norm_num)
  have hx1 : Real.pi / 64 < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos (by norm_num)
    (by norm_num)
  have htan := Real.lt_tan hx0 hx1
  have hpi : (3 / 64 : ℝ) < Real.pi / 64 := by linarith [pi_gt_three_real]
  norm_num at htan hpi ⊢
  linarith

/-- Upper certificate `cyclicDamping 64 (1 / 2048) < 10192775 / 205273088`. -/
theorem cyclicDamping_64_lt_certificate :
    cyclicDamping 64 (1 / 2048) < (10192775 / 205273088 : ℝ) := by
  rw [cyclicDamping_apply]
  have hx0 : 0 ≤ Real.pi / (64 : ℕ) := by positivity
  have hx1 : Real.pi / (64 : ℕ) < 11 / 224 := by
    norm_num
    linarith [pi_lt_twenty_two_div_seven]
  have htan := tan_le_div_one_sub_sq hx0 hx1 (by norm_num)
  norm_num at htan ⊢
  linarith

/-- Rational comparison `10192775 / 205273088 < 1 / 20`. -/
theorem certificate_64_lt_one_div_20 :
    (10192775 / 205273088 : ℝ) < 1 / 20 := by
  norm_num

/-- Damping upper bound `cyclicDamping 64 (1 / 2048) < 1 / 20` for 64 states. -/
theorem cyclicDamping_64_lt_one_div_20 :
    cyclicDamping 64 (1 / 2048) < 1 / 20 :=
  cyclicDamping_64_lt_certificate.trans certificate_64_lt_one_div_20

/-- Damping upper bound `cyclicDamping 64 (1 / 2048) + 1 / 100000 < 1 / 20` for 128 states. -/
theorem cyclicDamping_64_add_lt_one_div_20 :
    cyclicDamping 64 (1 / 2048) + 1 / 100000 < 1 / 20 := by
  linarith [cyclicDamping_64_lt_certificate]

private lemma cond_Icc_eq_uniformMeasure {a b : ℝ} :
    ProbabilityTheory.cond volume (Set.Icc a b) = TauCeti.Probability.uniformMeasure a b := by
  ext s _
  rw [ProbabilityTheory.cond_apply measurableSet_Icc, TauCeti.Probability.uniformMeasure_apply,
    Real.volume_Icc]
  congr 1
  rw [Set.inter_comm]
  exact measure_congr (by
    filter_upwards [Ioc_ae_eq_Icc (a := a) (b := b)] with x hx
    exact and_congr_right fun _ ↦ hx.symm)

/-- The conditional Lebesgue measure on `[1 - h, 1 + h]` (`0 < h`) is a probability measure. -/
theorem isProbabilityMeasure_cond_Icc {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (ProbabilityTheory.cond volume (Set.Icc (1 - h) (1 + h))) := by
  rw [cond_Icc_eq_uniformMeasure]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)

/-- Topological support of the uniform service law on `[1 - h, 1 + h]` (`0 < h`). -/
theorem support_cond_Icc {h : ℝ} (hh : 0 < h) :
    (ProbabilityTheory.cond volume (Set.Icc (1 - h) (1 + h))).support =
      Set.Icc (1 - h) (1 + h) := by
  rw [cond_Icc_eq_uniformMeasure]
  exact TauCeti.Probability.support_uniformMeasure (by linarith)

/-- Almost-everywhere containment in `[1 - h, 1 + h]` under the uniform service law. -/
theorem ae_mem_cond_Icc (h : ℝ) :
    ∀ᵐ x ∂ProbabilityTheory.cond volume (Set.Icc (1 - h) (1 + h)),
      x ∈ Set.Icc (1 - h) (1 + h) :=
  ae_cond_mem measurableSet_Icc

/-- When `h ≤ 1`, the interval `[1 - h, 1 + h]` lies in `[0, ∞)`. -/
theorem Icc_one_sub_add_subset_Ici {h : ℝ} (hh : h ≤ 1) :
    Set.Icc (1 - h) (1 + h) ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦
  le_trans (sub_nonneg.mpr hh) hx.1

/-- Nonnegativity almost everywhere of the uniform service law on `[1 - h, 1 + h]` for `h ≤ 1`. -/
theorem ae_nonneg_cond_Icc {h : ℝ} (hh : h ≤ 1) :
    ∀ᵐ x ∂ProbabilityTheory.cond volume (Set.Icc (1 - h) (1 + h)), 0 ≤ x :=
  (ae_mem_cond_Icc h).mono fun _ hx ↦ Icc_one_sub_add_subset_Ici hh hx

/-- Mean of the uniform service law on `[1 - h, 1 + h]` (`0 < h`) is `1`. -/
theorem integral_id_cond_Icc {h : ℝ} (hh : 0 < h) :
    ∫ x, x ∂ProbabilityTheory.cond volume (Set.Icc (1 - h) (1 + h)) = 1 := by
  rw [cond_Icc_eq_uniformMeasure, TauCeti.Probability.integral_id_uniformMeasure (by linarith)]
  ring

/-- Variance of the uniform service law on `[1 - h, 1 + h]` (`0 < h`) is `h ^ 2 / 3`. -/
theorem variance_id_cond_Icc {h : ℝ} (hh : 0 < h) :
    variance id (ProbabilityTheory.cond volume (Set.Icc (1 - h) (1 + h))) = h ^ 2 / 3 := by
  rw [cond_Icc_eq_uniformMeasure, TauCeti.Probability.variance_id_uniformMeasure (by linarith)]
  ring

/-- Second moment of the uniform service law on `[1 - h, 1 + h]` (`0 < h`) is `1 + h ^ 2 / 3`. -/
theorem integral_sq_cond_Icc {h : ℝ} (hh : 0 < h) :
    ∫ x, x ^ 2 ∂ProbabilityTheory.cond volume (Set.Icc (1 - h) (1 + h)) = 1 + h ^ 2 / 3 := by
  rw [cond_Icc_eq_uniformMeasure, TauCeti.Probability.integral_uniformMeasure (by linarith)]
  simp only [integral_pow, smul_eq_mul]
  field_simp [hh.ne']
  ring

/-- Probability measure instance for `Unif[99/100, 101/100]`. -/
theorem isProbabilityMeasure_cond_Icc_uniformService :
    IsProbabilityMeasure (ProbabilityTheory.cond volume (Set.Icc (99 / 100 : ℝ) (101 / 100))) := by
  simpa only [show (1 - 1 / 100 : ℝ) = 99 / 100 by norm_num,
    show (1 + 1 / 100 : ℝ) = 101 / 100 by norm_num] using
    isProbabilityMeasure_cond_Icc (h := 1 / 100) (by norm_num)

/-- Mean `1` for `Unif[99/100, 101/100]`. -/
theorem integral_id_cond_Icc_uniformService :
    ∫ x, x ∂ProbabilityTheory.cond volume (Set.Icc (99 / 100 : ℝ) (101 / 100)) = 1 := by
  simpa only [show (1 - 1 / 100 : ℝ) = 99 / 100 by norm_num,
    show (1 + 1 / 100 : ℝ) = 101 / 100 by norm_num] using
    integral_id_cond_Icc (h := 1 / 100) (by norm_num)

/-- Variance `1 / 30000` for `Unif[99/100, 101/100]`. -/
theorem variance_id_cond_Icc_uniformService :
    variance id (ProbabilityTheory.cond volume (Set.Icc (99 / 100 : ℝ) (101 / 100))) =
      1 / 30000 := by
  simpa only [show (1 - 1 / 100 : ℝ) = 99 / 100 by norm_num,
    show (1 + 1 / 100 : ℝ) = 101 / 100 by norm_num] using
    (variance_id_cond_Icc (h := 1 / 100) (by norm_num)).trans (by norm_num)

/-- Second moment `30001 / 30000` for `Unif[99/100, 101/100]`. -/
theorem integral_sq_cond_Icc_uniformService :
    ∫ x, x ^ 2 ∂ProbabilityTheory.cond volume (Set.Icc (99 / 100 : ℝ) (101 / 100)) =
      30001 / 30000 := by
  simpa only [show (1 - 1 / 100 : ℝ) = 99 / 100 by norm_num,
    show (1 + 1 / 100 : ℝ) = 101 / 100 by norm_num] using
    (integral_sq_cond_Icc (h := 1 / 100) (by norm_num)).trans (by norm_num)

private lemma remainder_64_lt {ε : ℝ} (hε : ε ≤ 1 / 10000) :
    27 * ε * (30001 / 30000) / (2 * (1 - 3 * ε)) < 30001 / 21000000 := by
  have hden_pos : 0 < 2 * (1 - 3 * ε) := by linarith
  have hfrac_le : 27 * ε / (2 * (1 - 3 * ε)) ≤ 27 / 19994 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  have hlt : 27 * ε / (2 * (1 - 3 * ε)) < 1 / 700 := hfrac_le.trans_lt (by norm_num)
  calc 27 * ε * (30001 / 30000) / (2 * (1 - 3 * ε))
      = (30001 / 30000) * (27 * ε / (2 * (1 - 3 * ε))) := by ring
    _ < (30001 / 30000) * (1 / 700) := by gcongr
    _ = 30001 / 21000000 := by norm_num

/-- Rational certificate `> 5879 / 3500000` for the 64-state normalized workload gap. -/
theorem margin_64_gt_certificate {ε : ℝ} (hε : ε ≤ 1 / 10000) :
    (5879 / 3500000 : ℝ) <
      endpointGap (cyclicDamping 64 (1 / 2048)) - 1 / 60000 -
        27 * ε * (30001 / 30000) / (2 * (1 - 3 * ε)) := by
  have hd0 : 0 ≤ cyclicDamping 64 (1 / 2048) :=
    le_trans (by norm_num) three_div_64_lt_cyclicDamping_64.le
  have hd1 : cyclicDamping 64 (1 / 2048) ≤ 1 / 20 := cyclicDamping_64_lt_one_div_20.le
  have hgap := endpointGap_gt_one_div_320 hd0 hd1
  have hrem := remainder_64_lt hε
  linarith

/-- Rational comparison `5879 / 3500000 > 1 / 600`. -/
theorem margin_64_certificate_gt : (1 / 600 : ℝ) < 5879 / 3500000 := by
  norm_num

/-- Strict margin `> 1 / 600` for the 64-state normalized workload gap (`ε ≤ 1 / 10000`). -/
theorem margin_64_gt {ε : ℝ} (hε : ε ≤ 1 / 10000) :
    (1 / 600 : ℝ) <
      endpointGap (cyclicDamping 64 (1 / 2048)) - 1 / 60000 -
        27 * ε * (30001 / 30000) / (2 * (1 - 3 * ε)) :=
  margin_64_certificate_gt.trans (margin_64_gt_certificate hε)

/-- Lower bound `-121 / 2100000` on the 128-state non-oscillating integral difference. -/
theorem positiveCov_nonoscillating_gap_gt :
    (-121 / 2100000 : ℝ) <
      (∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-(11 / 100000 : ℝ) * (3 * Real.pi) * u)) -
        ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-(11 / 100000 : ℝ) * (2 * Real.pi) * u) := by
  let a : ℝ := 11 / 100000
  have ha : 0 ≤ a := by norm_num [a]
  have hi3 : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) * Real.exp (-a * (3 * Real.pi) * u)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hi2 : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) * Real.exp (-a * (2 * Real.pi) * u)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hsub :
      (∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-a * (3 * Real.pi) * u)) -
          ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-a * (2 * Real.pi) * u) =
        ∫ u in (0 : ℝ)..1,
          (1 - u) * (Real.exp (-a * (3 * Real.pi) * u) - Real.exp (-a * (2 * Real.pi) * u)) := by
    rw [← intervalIntegral.integral_sub hi3 hi2]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  have hmono : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      -(a * Real.pi * ((1 - u) * u)) ≤
        (1 - u) * (Real.exp (-a * (3 * Real.pi) * u) - Real.exp (-a * (2 * Real.pi) * u)) := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have hsplit : Real.exp (-a * (3 * Real.pi) * u) =
        Real.exp (-a * (2 * Real.pi) * u) * Real.exp (-a * Real.pi * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have harg_nonpos : -a * (2 * Real.pi) * u ≤ 0 := by
      have : 0 ≤ a * (2 * Real.pi) * u := by positivity
      linarith
    have hexp2_le : Real.exp (-a * (2 * Real.pi) * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr harg_nonpos
    have hexp2_nonneg : 0 ≤ Real.exp (-a * (2 * Real.pi) * u) := (Real.exp_pos _).le
    have hexp1_ge : 1 - a * Real.pi * u ≤ Real.exp (-a * Real.pi * u) := by
      linarith [Real.add_one_le_exp (-a * Real.pi * u)]
    have hdiff_le : Real.exp (-a * (2 * Real.pi) * u) - Real.exp (-a * (3 * Real.pi) * u) ≤
        a * Real.pi * u := by
      calc Real.exp (-a * (2 * Real.pi) * u) - Real.exp (-a * (3 * Real.pi) * u)
          = Real.exp (-a * (2 * Real.pi) * u) * (1 - Real.exp (-a * Real.pi * u)) := by
            rw [hsplit]; ring
        _ ≤ Real.exp (-a * (2 * Real.pi) * u) * (a * Real.pi * u) :=
            mul_le_mul_of_nonneg_left (by linarith) hexp2_nonneg
        _ ≤ 1 * (a * Real.pi * u) :=
            mul_le_mul_of_nonneg_right hexp2_le (by positivity)
        _ = a * Real.pi * u := one_mul _
    nlinarith
  have hi_lhs : IntervalIntegrable (fun u : ℝ ↦ -(a * Real.pi * ((1 - u) * u))) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hi_rhs : IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) *
        (Real.exp (-a * (3 * Real.pi) * u) - Real.exp (-a * (2 * Real.pi) * u))) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hint_ge :
      -(a * Real.pi / 6) ≤
        ∫ u in (0 : ℝ)..1,
          (1 - u) * (Real.exp (-a * (3 * Real.pi) * u) - Real.exp (-a * (2 * Real.pi) * u)) := by
    calc -(a * Real.pi / 6)
        = ∫ u in (0 : ℝ)..1, -(a * Real.pi * ((1 - u) * u)) := by
          rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
            integral_one_sub_mul_id]
          ring
      _ ≤ ∫ u in (0 : ℝ)..1,
            (1 - u) * (Real.exp (-a * (3 * Real.pi) * u) - Real.exp (-a * (2 * Real.pi) * u)) :=
          intervalIntegral.integral_mono_on zero_le_one hi_lhs hi_rhs hmono
  have hlt : (-121 / 2100000 : ℝ) < -(a * Real.pi / 6) := by
    have hpi := pi_lt_twenty_two_div_seven
    dsimp only [a]
    linarith
  dsimp only [a] at hsub hint_ge hlt
  linarith [hsub, hint_ge, hlt]

private lemma remainder_128_lt {ε : ℝ} (hε : ε ≤ 1 / 100000) :
    125 * ε * (30001 / 30000) / (2 * (1 - 5 * ε)) < 1 / 1500 := by
  have hden_pos : 0 < 2 * (1 - 5 * ε) := by linarith
  have hle : 125 * ε * (30001 / 30000) / (2 * (1 - 5 * ε)) ≤ 30001 / 47997600 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  exact hle.trans_lt (by norm_num)

/-- Rational certificate `> 1663 / 700000` for the 128-state normalized workload gap. -/
theorem margin_128_gt_certificate {ε : ℝ} (hε : ε ≤ 1 / 100000) :
    (1663 / 700000 : ℝ) <
      endpointGap (cyclicDamping 64 (1 / 2048) + 1 / 100000) +
        ((∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-(11 / 100000 : ℝ) * (3 * Real.pi) * u)) -
          ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-(11 / 100000 : ℝ) * (2 * Real.pi) * u)) -
        1 / 40000 - 125 * ε * (30001 / 30000) / (2 * (1 - 5 * ε)) := by
  have hd0 : 0 ≤ cyclicDamping 64 (1 / 2048) + 1 / 100000 := by
    linarith [three_div_64_lt_cyclicDamping_64]
  have hd1 : cyclicDamping 64 (1 / 2048) + 1 / 100000 ≤ 1 / 20 :=
    cyclicDamping_64_add_lt_one_div_20.le
  have hgap := endpointGap_gt_one_div_320 hd0 hd1
  have hnonosc := positiveCov_nonoscillating_gap_gt
  have hrem := remainder_128_lt hε
  linarith

/-- Rational comparison `1663 / 700000 > 1 / 500`. -/
theorem margin_128_certificate_gt : (1 / 500 : ℝ) < 1663 / 700000 := by
  norm_num

/-- Strict margin `> 1 / 500` for the 128-state normalized workload gap (`ε ≤ 1 / 100000`). -/
theorem margin_128_gt {ε : ℝ} (hε : ε ≤ 1 / 100000) :
    (1 / 500 : ℝ) <
      endpointGap (cyclicDamping 64 (1 / 2048) + 1 / 100000) +
        ((∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-(11 / 100000 : ℝ) * (3 * Real.pi) * u)) -
          ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-(11 / 100000 : ℝ) * (2 * Real.pi) * u)) -
        1 / 40000 - 125 * ε * (30001 / 30000) / (2 * (1 - 5 * ε)) :=
  margin_128_certificate_gt.trans (margin_128_gt_certificate hε)

end FiniteStateCertificates

/-! ### Section 4: Many-peaks rational bounds -/

section ManyPeaks

/-- Damping upper bound `cyclicDamping m (1 / m) < 8 / m` for `m ≥ 5`. -/
theorem cyclicDamping_inv_lt {m : ℕ} (hm : 5 ≤ m) :
    cyclicDamping m (1 / (m : ℝ)) < 8 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx0 : 0 ≤ Real.pi / (m : ℝ) := by positivity
  have hx1 : Real.pi / (m : ℝ) < 7 / 10 := by
    have hpi : Real.pi < 7 / 2 := lt_trans pi_lt_twenty_two_div_seven (by norm_num)
    calc Real.pi / (m : ℝ)
        ≤ Real.pi / 5 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm_ge
      _ < (7 / 2) / 5 := by linarith
      _ = 7 / 10 := by norm_num
  have hcos_gt : (1 / 2 : ℝ) < Real.cos (Real.pi / (m : ℝ)) := by
    have hsq : (Real.pi / (m : ℝ)) ^ 2 < 1 := by nlinarith
    linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi / (m : ℝ))]
  have htan : Real.tan (Real.pi / (m : ℝ)) < 2 * (Real.pi / (m : ℝ)) := by
    rw [Real.tan_eq_sin_div_cos]
    have hsin : Real.sin (Real.pi / (m : ℝ)) ≤ Real.pi / (m : ℝ) := Real.sin_le hx0
    calc Real.sin (Real.pi / (m : ℝ)) / Real.cos (Real.pi / (m : ℝ))
        ≤ (Real.pi / (m : ℝ)) / Real.cos (Real.pi / (m : ℝ)) :=
          div_le_div_of_nonneg_right hsin (by linarith)
      _ < (Real.pi / (m : ℝ)) / (1 / 2) :=
          div_lt_div_of_pos_left (div_pos Real.pi_pos hm_pos) (by norm_num) hcos_gt
      _ = 2 * (Real.pi / (m : ℝ)) := by ring
  have h2pi1 : 2 * Real.pi + 1 < 8 := by linarith [pi_lt_twenty_two_div_seven]
  rw [cyclicDamping_apply]
  calc Real.tan (Real.pi / (m : ℝ)) + 1 / (m : ℝ)
      < 2 * (Real.pi / (m : ℝ)) + 1 / (m : ℝ) := by linarith
    _ = (2 * Real.pi + 1) / (m : ℝ) := by ring
    _ < 8 / (m : ℝ) := div_lt_div_of_pos_right h2pi1 hm_pos

/-- Specialized damping bound `cyclicDamping m (1 / m) < 8 / m` for `m = 1024 * (N + 1) ^ 3`. -/
theorem cyclicDamping_manyPeaks_lt (N : ℕ) :
    cyclicDamping (1024 * (N + 1) ^ 3) (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ)) <
      8 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ) := by
  refine cyclicDamping_inv_lt ?_
  have h1 : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow 3 (N + 1) (Nat.succ_pos N)
  omega

private lemma cyclicDamping_manyPeaks_nonneg (N : ℕ) :
    0 ≤ cyclicDamping (1024 * (N + 1) ^ 3) (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ)) := by
  rw [cyclicDamping_apply]
  have hm_ge : (5 : ℝ) ≤ ((1024 * (N + 1) ^ 3 : ℕ) : ℝ) := by
    have h1 : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow 3 (N + 1) (Nat.succ_pos N)
    exact_mod_cast (by omega : 5 ≤ 1024 * (N + 1) ^ 3)
  have hx0 : 0 ≤ Real.pi / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ) := by positivity
  have hx1 : Real.pi / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ) ≤ Real.pi / 2 := by
    refine div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have htan : 0 ≤ Real.tan (Real.pi / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ)) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two hx0 hx1
  positivity

private lemma undamped_odd_gt {N j : ℕ} (hjN : j ≤ N) :
    1 / (40 * ((N + 1 : ℕ) : ℝ) ^ 2) <
      1 / ((2 * (j : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
  have hj_lt : (2 * (j : ℝ) + 1) < 2 * ((N + 1 : ℕ) : ℝ) := by
    have : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hjN
    push_cast
    linarith
  have hsq_lt : (2 * (j : ℝ) + 1) ^ 2 < (2 * ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    have hpos : 0 < 2 * (j : ℝ) + 1 := by positivity
    nlinarith
  have hden_lt : (2 * (j : ℝ) + 1) ^ 2 * Real.pi ^ 2 < 40 * ((N + 1 : ℕ) : ℝ) ^ 2 := by
    calc (2 * (j : ℝ) + 1) ^ 2 * Real.pi ^ 2
        < (2 * ((N + 1 : ℕ) : ℝ)) ^ 2 * Real.pi ^ 2 := by gcongr
      _ = 4 * ((N + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 := by ring
      _ < 4 * ((N + 1 : ℕ) : ℝ) ^ 2 * 10 := by
          gcongr
          exact pi_sq_lt_ten
      _ = 40 * ((N + 1 : ℕ) : ℝ) ^ 2 := by ring
  exact one_div_lt_one_div_of_lt (by positivity) hden_lt

/-- Undamped odd-minus-previous-even coefficient gap exceeds `1 / (40 * L ^ 2)` for `1 ≤ j ≤ N`. -/
theorem undamped_odd_sub_even_prev_gt {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    1 / (40 * ((N + 1 : ℕ) : ℝ) ^ 2) <
      (1 / 2) * (oscillatoryKernel 0 ((2 * (j : ℝ) + 1) * Real.pi) -
        oscillatoryKernel 0 ((2 * (j : ℝ)) * Real.pi)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have hodd_ne : (2 * (j : ℝ) + 1) * Real.pi ≠ 0 := by positivity
  have heven_ne : (2 * (j : ℝ)) * Real.pi ≠ 0 := by positivity
  rw [oscillatoryKernel_zero_left hodd_ne, oscillatoryKernel_zero_left heven_ne]
  have hcos_odd : Real.cos ((2 * (j : ℝ) + 1) * Real.pi) = -1 := by
    have hcast : ((2 * j + 1 : ℕ) : ℝ) * Real.pi = (2 * (j : ℝ) + 1) * Real.pi := by
      push_cast
      ring
    rw [← hcast, Real.cos_nat_mul_pi]
    simp [pow_add]
  have hcos_even : Real.cos ((2 * (j : ℝ)) * Real.pi) = 1 := by
    have hcast : ((2 * j : ℕ) : ℝ) * Real.pi = (2 * (j : ℝ)) * Real.pi := by
      push_cast
      ring
    rw [← hcast, Real.cos_nat_mul_pi]
    simp [pow_mul]
  rw [hcos_odd, hcos_even]
  have heq :
      (1 / 2 : ℝ) * ((1 - -1) / ((2 * (j : ℝ) + 1) * Real.pi) ^ 2 -
          (1 - 1) / ((2 * (j : ℝ)) * Real.pi) ^ 2) =
        1 / ((2 * (j : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
    ring
  rw [heq]
  exact undamped_odd_gt hjN

/-- Undamped odd-minus-next-even coefficient gap exceeds `1 / (40 * L ^ 2)` for `j ≤ N`. -/
theorem undamped_odd_sub_even_next_gt {N j : ℕ} (hjN : j ≤ N) :
    1 / (40 * ((N + 1 : ℕ) : ℝ) ^ 2) <
      (1 / 2) * (oscillatoryKernel 0 ((2 * (j : ℝ) + 1) * Real.pi) -
        oscillatoryKernel 0 ((2 * (j : ℝ) + 2) * Real.pi)) := by
  have hodd_ne : (2 * (j : ℝ) + 1) * Real.pi ≠ 0 := by positivity
  have heven_ne : (2 * (j : ℝ) + 2) * Real.pi ≠ 0 := by positivity
  rw [oscillatoryKernel_zero_left hodd_ne, oscillatoryKernel_zero_left heven_ne]
  have hcos_odd : Real.cos ((2 * (j : ℝ) + 1) * Real.pi) = -1 := by
    have hcast : ((2 * j + 1 : ℕ) : ℝ) * Real.pi = (2 * (j : ℝ) + 1) * Real.pi := by
      push_cast
      ring
    rw [← hcast, Real.cos_nat_mul_pi]
    simp [pow_add]
  have hcos_even : Real.cos ((2 * (j : ℝ) + 2) * Real.pi) = 1 := by
    have hcast : ((2 * (j + 1) : ℕ) : ℝ) * Real.pi = (2 * (j : ℝ) + 2) * Real.pi := by
      push_cast
      ring
    rw [← hcast, Real.cos_nat_mul_pi]
    simp [pow_mul]
  rw [hcos_odd, hcos_even]
  have heq :
      (1 / 2 : ℝ) * ((1 - -1) / ((2 * (j : ℝ) + 1) * Real.pi) ^ 2 -
          (1 - 1) / ((2 * (j : ℝ) + 2) * Real.pi) ^ 2) =
        1 / ((2 * (j : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
    ring
  rw [heq]
  exact undamped_odd_gt hjN

private lemma half_diff_damping_loss_le {d c₁ c₂ : ℝ} (hd : 0 ≤ d) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    |(1 / 2) * (oscillatoryKernel d c₁ - oscillatoryKernel d c₂) -
        (1 / 2) * (oscillatoryKernel 0 c₁ - oscillatoryKernel 0 c₂)| ≤
      d * (c₁ + c₂) / 12 := by
  have h1 := abs_oscillatoryKernel_sub_zero_le hd hc₁
  have h2 := abs_oscillatoryKernel_sub_zero_le hd hc₂
  have hsplit :
      (1 / 2) * (oscillatoryKernel d c₁ - oscillatoryKernel d c₂) -
          (1 / 2) * (oscillatoryKernel 0 c₁ - oscillatoryKernel 0 c₂) =
        (1 / 2) * ((oscillatoryKernel d c₁ - oscillatoryKernel 0 c₁) -
          (oscillatoryKernel d c₂ - oscillatoryKernel 0 c₂)) := by
    ring
  rw [hsplit, abs_mul, abs_of_nonneg (by norm_num)]
  have htri := abs_sub (oscillatoryKernel d c₁ - oscillatoryKernel 0 c₁)
    (oscillatoryKernel d c₂ - oscillatoryKernel 0 c₂)
  linarith

private lemma damping_loss_bound_of_sum_le {N : ℕ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₁ + c₂ ≤ 4 * ((N + 1 : ℕ) : ℝ) * Real.pi) :
    |(1 / 2) * (oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
          (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ))) c₁ -
        oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
          (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ))) c₂) -
      (1 / 2) * (oscillatoryKernel 0 c₁ - oscillatoryKernel 0 c₂)| <
      1 / (96 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
  let m : ℕ := 1024 * (N + 1) ^ 3
  let d : ℝ := cyclicDamping m (1 / (m : ℝ))
  have hd0 : 0 ≤ d := cyclicDamping_manyPeaks_nonneg N
  have hd1 : d < 8 / (m : ℝ) := cyclicDamping_manyPeaks_lt N
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hloss := half_diff_damping_loss_le hd0 hc₁ hc₂
  have hstep1 : d * (c₁ + c₂) / 12 ≤ d * (4 * ((N + 1 : ℕ) : ℝ) * Real.pi) / 12 := by
    gcongr
  have hstep2 : d * (4 * ((N + 1 : ℕ) : ℝ) * Real.pi) / 12 <
      (8 / (m : ℝ)) * (4 * ((N + 1 : ℕ) : ℝ) * 4) / 12 := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hmul : d * (4 * ((N + 1 : ℕ) : ℝ) * Real.pi) <
        (8 / (m : ℝ)) * (4 * ((N + 1 : ℕ) : ℝ) * 4) := by
      calc d * (4 * ((N + 1 : ℕ) : ℝ) * Real.pi)
          < (8 / (m : ℝ)) * (4 * ((N + 1 : ℕ) : ℝ) * Real.pi) :=
            mul_lt_mul_of_pos_right hd1 (by positivity)
        _ < (8 / (m : ℝ)) * (4 * ((N + 1 : ℕ) : ℝ) * 4) := by
            gcongr
    linarith
  have heq : (8 / (m : ℝ)) * (4 * ((N + 1 : ℕ) : ℝ) * 4) / 12 =
      1 / (96 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
    dsimp only [m]
    push_cast
    have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
    ring
  linarith [hloss, hstep1, hstep2, heq]

/-- Damping loss for `((2j + 1)π, 2jπ)` is strictly below `1 / (96 * L ^ 2)` for `j ≤ N`. -/
theorem damping_loss_prev_lt {N j : ℕ} (hjN : j ≤ N) :
    |(1 / 2) * (oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
          (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ))) ((2 * (j : ℝ) + 1) * Real.pi) -
        oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
          (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ))) ((2 * (j : ℝ)) * Real.pi)) -
      (1 / 2) * (oscillatoryKernel 0 ((2 * (j : ℝ) + 1) * Real.pi) -
        oscillatoryKernel 0 ((2 * (j : ℝ)) * Real.pi))| <
      1 / (96 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
  refine damping_loss_bound_of_sum_le (by positivity) (by positivity) ?_
  have hj_le : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hjN
  push_cast
  nlinarith [Real.pi_pos]

/-- Damping loss for `((2j + 1)π, (2j + 2)π)` is strictly below `1 / (96 * L ^ 2)` for `j ≤ N`. -/
theorem damping_loss_next_lt {N j : ℕ} (hjN : j ≤ N) :
    |(1 / 2) * (oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
          (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ))) ((2 * (j : ℝ) + 1) * Real.pi) -
        oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
          (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ))) ((2 * (j : ℝ) + 2) * Real.pi)) -
      (1 / 2) * (oscillatoryKernel 0 ((2 * (j : ℝ) + 1) * Real.pi) -
        oscillatoryKernel 0 ((2 * (j : ℝ) + 2) * Real.pi))| <
      1 / (96 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
  refine damping_loss_bound_of_sum_le (by positivity) (by positivity) ?_
  have hj_le : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hjN
  push_cast
  nlinarith [Real.pi_pos]

private lemma remainder_manyPeaks_lt {N : ℕ} {ε : ℝ}
    (hε : ε ≤ 1 / (10000 * ((N + 1 : ℕ) : ℝ) ^ 2)) :
    27 * ε * (1 + 1 / (30000 * ((N + 1 : ℕ) : ℝ) ^ 2)) / (2 * (1 - 3 * ε)) <
      30001 / (21000000 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
  let L : ℝ := ((N + 1 : ℕ) : ℝ)
  have hL1 : (1 : ℝ) ≤ L := by
    dsimp only [L]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hL2_ge : (1 : ℝ) ≤ L ^ 2 := by nlinarith
  have hε_top : ε ≤ 1 / 10000 := by
    calc ε ≤ 1 / (10000 * L ^ 2) := hε
      _ ≤ 1 / (10000 * 1) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = 1 / 10000 := by norm_num
  have hden_ge : (19994 / 10000 : ℝ) ≤ 2 * (1 - 3 * ε) := by linarith
  have hden_pos : 0 < 2 * (1 - 3 * ε) := by linarith
  have hfrac_le : 27 * ε / (2 * (1 - 3 * ε)) ≤ (27 / 19994) / L ^ 2 := by
    have hnum_le : 27 * ε ≤ 27 / (10000 * L ^ 2) := by
      calc 27 * ε ≤ 27 * (1 / (10000 * L ^ 2)) := mul_le_mul_of_nonneg_left hε (by norm_num)
        _ = 27 / (10000 * L ^ 2) := by ring
    have h1 : 27 * ε / (2 * (1 - 3 * ε)) ≤ (27 / (10000 * L ^ 2)) / (2 * (1 - 3 * ε)) :=
      div_le_div_of_nonneg_right hnum_le hden_pos.le
    have h2 : (27 / (10000 * L ^ 2)) / (2 * (1 - 3 * ε)) ≤
        (27 / (10000 * L ^ 2)) / (19994 / 10000) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
    have heq : (27 / (10000 * L ^ 2)) / (19994 / 10000) = (27 / 19994) / L ^ 2 := by
      field_simp
    linarith [h1, h2, heq]
  have hfrac_lt : 27 * ε / (2 * (1 - 3 * ε)) < 1 / (700 * L ^ 2) := by
    calc 27 * ε / (2 * (1 - 3 * ε))
        ≤ (27 / 19994) / L ^ 2 := hfrac_le
      _ < (1 / 700) / L ^ 2 := div_lt_div_of_pos_right (by norm_num) (by positivity)
      _ = 1 / (700 * L ^ 2) := by ring
  have hb2_le : 1 + 1 / (30000 * L ^ 2) ≤ 30001 / 30000 := by
    have : 1 / (30000 * L ^ 2) ≤ 1 / 30000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hb2_pos : 0 < 1 + 1 / (30000 * L ^ 2) := by positivity
  calc 27 * ε * (1 + 1 / (30000 * L ^ 2)) / (2 * (1 - 3 * ε))
      = (1 + 1 / (30000 * L ^ 2)) * (27 * ε / (2 * (1 - 3 * ε))) := by ring
    _ < (1 + 1 / (30000 * L ^ 2)) * (1 / (700 * L ^ 2)) :=
        mul_lt_mul_of_pos_left hfrac_lt hb2_pos
    _ ≤ (30001 / 30000) * (1 / (700 * L ^ 2)) := by
        gcongr
    _ = 30001 / (21000000 * L ^ 2) := by ring

/-- Rational comparison `275899 / (21000000 * L ^ 2) > 1 / (100 * L ^ 2)` for `0 < L`. -/
theorem manyPeaks_certificate_gt {L : ℝ} (hL : 0 < L) :
    1 / (100 * L ^ 2) < 275899 / (21000000 * L ^ 2) := by
  have hL2 : 0 < L ^ 2 := pow_pos hL 2
  calc 1 / (100 * L ^ 2)
      = (1 / 100 : ℝ) / L ^ 2 := by ring
    _ < (275899 / 21000000 : ℝ) / L ^ 2 := div_lt_div_of_pos_right (by norm_num) hL2
    _ = 275899 / (21000000 * L ^ 2) := by ring

/-- Many-peaks normalized certificate comparing `(2j + 1)π` against `2jπ` (`1 ≤ j ≤ N`). -/
theorem manyPeaks_prev_margin_gt_certificate {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) {ε : ℝ}
    (hε : ε ≤ 1 / (10000 * ((N + 1 : ℕ) : ℝ) ^ 2)) :
    275899 / (21000000 * ((N + 1 : ℕ) : ℝ) ^ 2) <
      (1 / 2) * (oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
            (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ))) ((2 * (j : ℝ) + 1) * Real.pi) -
          oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
            (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ))) ((2 * (j : ℝ)) * Real.pi)) -
        1 / (60000 * ((N + 1 : ℕ) : ℝ) ^ 2) -
        27 * ε * (1 + 1 / (30000 * ((N + 1 : ℕ) : ℝ) ^ 2)) / (2 * (1 - 3 * ε)) := by
  have hundamped := undamped_odd_sub_even_prev_gt hj1 hjN
  have hloss := (abs_lt.mp (damping_loss_prev_lt hjN)).1
  have hrem := remainder_manyPeaks_lt hε
  have hid :
      275899 / (21000000 * ((N + 1 : ℕ) : ℝ) ^ 2) =
        1 / (40 * ((N + 1 : ℕ) : ℝ) ^ 2) - 1 / (96 * ((N + 1 : ℕ) : ℝ) ^ 2) -
          1 / (60000 * ((N + 1 : ℕ) : ℝ) ^ 2) - 30001 / (21000000 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
    ring
  linarith

/-- Many-peaks strict normalized margin comparing `(2j + 1)π` against `2jπ` (`1 ≤ j ≤ N`). -/
theorem manyPeaks_prev_margin_gt {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) {ε : ℝ}
    (hε : ε ≤ 1 / (10000 * ((N + 1 : ℕ) : ℝ) ^ 2)) :
    1 / (100 * ((N + 1 : ℕ) : ℝ) ^ 2) <
      (1 / 2) * (oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
            (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ))) ((2 * (j : ℝ) + 1) * Real.pi) -
          oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
            (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ))) ((2 * (j : ℝ)) * Real.pi)) -
        1 / (60000 * ((N + 1 : ℕ) : ℝ) ^ 2) -
        27 * ε * (1 + 1 / (30000 * ((N + 1 : ℕ) : ℝ) ^ 2)) / (2 * (1 - 3 * ε)) :=
  (manyPeaks_certificate_gt (by positivity)).trans
    (manyPeaks_prev_margin_gt_certificate hj1 hjN hε)

/-- Many-peaks normalized certificate comparing `(2j + 1)π` against `(2j + 2)π` (`j ≤ N`). -/
theorem manyPeaks_next_margin_gt_certificate {N j : ℕ} (hjN : j ≤ N) {ε : ℝ}
    (hε : ε ≤ 1 / (10000 * ((N + 1 : ℕ) : ℝ) ^ 2)) :
    275899 / (21000000 * ((N + 1 : ℕ) : ℝ) ^ 2) <
      (1 / 2) * (oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
            (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ))) ((2 * (j : ℝ) + 1) * Real.pi) -
          oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
            (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ))) ((2 * (j : ℝ) + 2) * Real.pi)) -
        1 / (60000 * ((N + 1 : ℕ) : ℝ) ^ 2) -
        27 * ε * (1 + 1 / (30000 * ((N + 1 : ℕ) : ℝ) ^ 2)) / (2 * (1 - 3 * ε)) := by
  have hundamped := undamped_odd_sub_even_next_gt hjN
  have hloss := (abs_lt.mp (damping_loss_next_lt hjN)).1
  have hrem := remainder_manyPeaks_lt hε
  have hid :
      275899 / (21000000 * ((N + 1 : ℕ) : ℝ) ^ 2) =
        1 / (40 * ((N + 1 : ℕ) : ℝ) ^ 2) - 1 / (96 * ((N + 1 : ℕ) : ℝ) ^ 2) -
          1 / (60000 * ((N + 1 : ℕ) : ℝ) ^ 2) - 30001 / (21000000 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
    ring
  linarith

/-- Many-peaks strict normalized margin comparing `(2j + 1)π` against `(2j + 2)π` (`j ≤ N`). -/
theorem manyPeaks_next_margin_gt {N j : ℕ} (hjN : j ≤ N) {ε : ℝ}
    (hε : ε ≤ 1 / (10000 * ((N + 1 : ℕ) : ℝ) ^ 2)) :
    1 / (100 * ((N + 1 : ℕ) : ℝ) ^ 2) <
      (1 / 2) * (oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
            (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ))) ((2 * (j : ℝ) + 1) * Real.pi) -
          oscillatoryKernel (cyclicDamping (1024 * (N + 1) ^ 3)
            (1 / ((1024 * (N + 1) ^ 3 : ℕ) : ℝ))) ((2 * (j : ℝ) + 2) * Real.pi)) -
        1 / (60000 * ((N + 1 : ℕ) : ℝ) ^ 2) -
        27 * ε * (1 + 1 / (30000 * ((N + 1 : ℕ) : ℝ) ^ 2)) / (2 * (1 - 3 * ε)) :=
  (manyPeaks_certificate_gt (by positivity)).trans
    (manyPeaks_next_margin_gt_certificate hjN hε)

end ManyPeaks

/-! ### Section 5: Appendix A two-arrival interaction -/

section TwoArrivalInteraction

/-- Joint workload at time zero for unit-service arrivals at ages `y` and `y + v`. -/
noncomputable def twoArrivalWorkload (y v : ℝ) : ℝ :=
  max 0 (max (1 - y) (2 - y - v))

theorem twoArrivalWorkload_def :
    twoArrivalWorkload = fun y v ↦ max 0 (max (1 - y) (2 - y - v)) :=
  rfl

theorem twoArrivalWorkload_apply (y v : ℝ) :
    twoArrivalWorkload y v = max 0 (max (1 - y) (2 - y - v)) :=
  rfl

/-- Sum of isolated parallel-service workloads at time zero for arrivals at ages `y`, `y + v`. -/
noncomputable def twoArrivalParallel (y v : ℝ) : ℝ :=
  max 0 (1 - y) + max 0 (1 - y - v)

theorem twoArrivalParallel_def :
    twoArrivalParallel = fun y v ↦ max 0 (1 - y) + max 0 (1 - y - v) :=
  rfl

theorem twoArrivalParallel_apply (y v : ℝ) :
    twoArrivalParallel y v = max 0 (1 - y) + max 0 (1 - y - v) :=
  rfl

/-- Regime 1 of the two-arrival interaction (`0 ≤ v`, `0 ≤ y ≤ 1 - v`): equals `y`. -/
theorem twoArrivalWorkload_sub_parallel_regime1 {y v : ℝ}
    (hv0 : 0 ≤ v) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 - v) :
    twoArrivalWorkload y v - twoArrivalParallel y v = y := by
  rw [twoArrivalWorkload_apply, twoArrivalParallel_apply]
  have h1 : 1 - y ≥ 0 := by linarith
  have h2 : 1 - y - v ≥ 0 := by linarith
  have h3 : 1 - y ≤ 2 - y - v := by linarith
  have h4 : 0 ≤ 2 - y - v := by linarith
  rw [max_eq_right h3, max_eq_right h4, max_eq_right h1, max_eq_right h2]
  ring

/-- Regime 2 of the two-arrival interaction (`v ≤ 1`, `1 - v ≤ y ≤ 1`): equals `1 - v`. -/
theorem twoArrivalWorkload_sub_parallel_regime2 {y v : ℝ}
    (hv1 : v ≤ 1) (hy0 : 1 - v ≤ y) (hy1 : y ≤ 1) :
    twoArrivalWorkload y v - twoArrivalParallel y v = 1 - v := by
  rw [twoArrivalWorkload_apply, twoArrivalParallel_apply]
  have h1 : 1 - y ≥ 0 := by linarith
  have h2 : 1 - y - v ≤ 0 := by linarith
  have h3 : 1 - y ≤ 2 - y - v := by linarith
  have h4 : 0 ≤ 2 - y - v := by linarith
  rw [max_eq_right h3, max_eq_right h4, max_eq_right h1, max_eq_left h2]
  ring

/-- Regime 3 of the two-arrival interaction (`0 ≤ v`, `1 ≤ y ≤ 2 - v`): equals `2 - v - y`. -/
theorem twoArrivalWorkload_sub_parallel_regime3 {y v : ℝ}
    (hv0 : 0 ≤ v) (hy0 : 1 ≤ y) (hy1 : y ≤ 2 - v) :
    twoArrivalWorkload y v - twoArrivalParallel y v = 2 - v - y := by
  rw [twoArrivalWorkload_apply, twoArrivalParallel_apply]
  have h1 : 1 - y ≤ 0 := by linarith
  have h2 : 1 - y - v ≤ 0 := by linarith
  have h3 : 1 - y ≤ 2 - y - v := by linarith
  have h4 : 0 ≤ 2 - y - v := by linarith
  rw [max_eq_right h3, max_eq_right h4, max_eq_left h1, max_eq_left h2]
  ring

/-- Regime 4 of the two-arrival interaction (`v ≤ 1`, `2 - v ≤ y`): vanishes identically. -/
theorem twoArrivalWorkload_sub_parallel_regime4 {y v : ℝ}
    (hv1 : v ≤ 1) (hy0 : 2 - v ≤ y) :
    twoArrivalWorkload y v - twoArrivalParallel y v = 0 := by
  rw [twoArrivalWorkload_apply, twoArrivalParallel_apply]
  have h1 : 1 - y ≤ 0 := by linarith
  have h2 : 1 - y - v ≤ 0 := by linarith
  have h3 : 2 - y - v ≤ 0 := by linarith
  have h4 : max (1 - y) (2 - y - v) ≤ 0 := max_le h1 h3
  rw [max_eq_left h4, max_eq_left h1, max_eq_left h2]
  ring

/-- Complete four-regime piecewise description of `V₂(y, v) - S₂(y, v)` for `0 ≤ v ≤ 1`, `0 ≤ y`. -/
theorem twoArrivalWorkload_sub_parallel_piecewise {y v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hy0 : 0 ≤ y) :
    twoArrivalWorkload y v - twoArrivalParallel y v =
      if y ≤ 1 - v then y
      else if y ≤ 1 then 1 - v
      else if y ≤ 2 - v then 2 - v - y
      else 0 := by
  split_ifs with h1 h2 h3
  · exact twoArrivalWorkload_sub_parallel_regime1 hv0 hy0 h1
  · exact twoArrivalWorkload_sub_parallel_regime2 hv1 (le_of_not_ge h1) h2
  · exact twoArrivalWorkload_sub_parallel_regime3 hv0 (le_of_not_ge h2) h3
  · exact twoArrivalWorkload_sub_parallel_regime4 hv1 (le_of_not_ge h3)

/-- Vanishing of `V₂(y, v) - S₂(y, v)` for separation `v ≥ 1` and `y ≥ 0`. -/
theorem twoArrivalWorkload_sub_parallel_of_one_le {y v : ℝ}
    (hv : 1 ≤ v) (hy : 0 ≤ y) :
    twoArrivalWorkload y v - twoArrivalParallel y v = 0 := by
  rw [twoArrivalWorkload_apply, twoArrivalParallel_apply]
  have h1 : 1 - y - v ≤ 0 := by linarith
  have h2 : 2 - y - v ≤ 1 - y := by linarith
  rw [max_eq_left h2, max_eq_left h1]
  ring

/-- Vanishing of `V₂(y, v) - S₂(y, v)` for `y ≥ max 0 (2 - v)` and `y ≥ 0`. -/
theorem twoArrivalWorkload_sub_parallel_of_max_le {y v : ℝ}
    (hy0 : 0 ≤ y) (hy : max 0 (2 - v) ≤ y) :
    twoArrivalWorkload y v - twoArrivalParallel y v = 0 := by
  rcases le_or_gt 1 v with hv | hv
  · exact twoArrivalWorkload_sub_parallel_of_one_le hv hy0
  · exact twoArrivalWorkload_sub_parallel_regime4 hv.le ((le_max_right 0 (2 - v)).trans hy)

private lemma intervalIntegral_twoArrival_of_neg {v : ℝ} (hv : v < 0) :
    ∫ y in (0 : ℝ)..(2 - v), (twoArrivalWorkload y v - twoArrivalParallel y v) = 1 - v := by
  let f : ℝ → ℝ := fun y ↦ twoArrivalWorkload y v - twoArrivalParallel y v
  have hf_cont : Continuous f := by
    dsimp only [f]
    simp_rw [twoArrivalWorkload_apply, twoArrivalParallel_apply]
    fun_prop
  have hi1 : IntervalIntegrable f volume 0 1 := hf_cont.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable f volume 1 (1 - v) := hf_cont.intervalIntegrable 1 (1 - v)
  have hi3 : IntervalIntegrable f volume (1 - v) (2 - v) :=
    hf_cont.intervalIntegrable (1 - v) (2 - v)
  have hsplit1 : ∫ y in (0 : ℝ)..(2 - v), f y =
      (∫ y in (0 : ℝ)..1, f y) + ∫ y in (1 : ℝ)..(2 - v), f y :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans hi3)).symm
  have hsplit2 : ∫ y in (1 : ℝ)..(2 - v), f y =
      (∫ y in (1 : ℝ)..(1 - v), f y) + ∫ y in (1 - v)..(2 - v), f y :=
    (intervalIntegral.integral_add_adjacent_intervals hi2 hi3).symm
  have hseg1 : ∫ y in (0 : ℝ)..1, f y = 1 / 2 := by
    have hcongr : ∀ y ∈ Set.uIcc (0 : ℝ) 1, f y = y := by
      intro y hy
      rw [Set.uIcc_of_le zero_le_one] at hy
      dsimp only [f]
      rw [twoArrivalWorkload_apply, twoArrivalParallel_apply]
      have ha : 0 ≤ 1 - y := by linarith [hy.2]
      have hb : 0 ≤ 1 - y - v := by linarith [hy.2]
      have hc : 1 - y ≤ 2 - y - v := by linarith
      have hd : 0 ≤ 2 - y - v := by linarith [hy.2]
      rw [max_eq_right hc, max_eq_right hd, max_eq_right ha, max_eq_right hb]
      ring
    rw [intervalIntegral.integral_congr hcongr, integral_id]
    norm_num
  have hseg2 : ∫ y in (1 : ℝ)..(1 - v), f y = -v := by
    have hcongr : ∀ y ∈ Set.uIcc (1 : ℝ) (1 - v), f y = 1 := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      dsimp only [f]
      rw [twoArrivalWorkload_apply, twoArrivalParallel_apply]
      have ha : 1 - y ≤ 0 := by linarith [hy.1]
      have hb : 0 ≤ 1 - y - v := by linarith [hy.2]
      have hc : 1 - y ≤ 2 - y - v := by linarith
      have hd : 0 ≤ 2 - y - v := by linarith [hy.2]
      rw [max_eq_right hc, max_eq_right hd, max_eq_left ha, max_eq_right hb]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
    ring
  have hseg3 : ∫ y in (1 - v)..(2 - v), f y = 1 / 2 := by
    have hcongr : ∀ y ∈ Set.uIcc (1 - v) (2 - v), f y = 2 - v - y := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      dsimp only [f]
      rw [twoArrivalWorkload_apply, twoArrivalParallel_apply]
      have ha : 1 - y ≤ 0 := by linarith [hy.1]
      have hb : 1 - y - v ≤ 0 := by linarith [hy.1]
      have hc : 1 - y ≤ 2 - y - v := by linarith
      have hd : 0 ≤ 2 - y - v := by linarith [hy.2]
      rw [max_eq_right hc, max_eq_right hd, max_eq_left ha, max_eq_left hb]
      ring
    rw [intervalIntegral.integral_congr hcongr, integral_const_sub_id]
    ring
  dsimp only [f] at hsplit1 hsplit2 hseg1 hseg2 hseg3
  linarith

/-- Interval integral of `V₂(y, v) - S₂(y, v)` over `[0, max 0 (2 - v)]` equals `max 0 (1 - v)`. -/
theorem intervalIntegral_twoArrivalWorkload_sub_parallel (v : ℝ) :
    ∫ y in (0 : ℝ)..(max 0 (2 - v)), (twoArrivalWorkload y v - twoArrivalParallel y v) =
      max 0 (1 - v) := by
  let f : ℝ → ℝ := fun y ↦ twoArrivalWorkload y v - twoArrivalParallel y v
  have hf_cont : Continuous f := by
    dsimp only [f]
    simp_rw [twoArrivalWorkload_apply, twoArrivalParallel_apply]
    fun_prop
  rcases lt_trichotomy v 0 with hv_neg | rfl | hv_pos
  · have hmax2 : max 0 (2 - v) = 2 - v := max_eq_right (by linarith)
    have hmax1 : max 0 (1 - v) = 1 - v := max_eq_right (by linarith)
    rw [hmax2, hmax1]
    exact intervalIntegral_twoArrival_of_neg hv_neg
  · norm_num
    have hi1 : IntervalIntegrable f volume 0 1 := hf_cont.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable f volume 1 2 := hf_cont.intervalIntegrable 1 2
    change ∫ y in (0 : ℝ)..2, f y = 1
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hs1 : ∫ y in (0 : ℝ)..1, f y = 1 / 2 := by
      have hc : ∀ y ∈ Set.uIcc (0 : ℝ) 1, f y = y := fun y hy ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hy
        exact twoArrivalWorkload_sub_parallel_regime1 le_rfl hy.1 (by linarith [hy.2])
      rw [intervalIntegral.integral_congr hc, integral_id]
      norm_num
    have hs2 : ∫ y in (1 : ℝ)..2, f y = 1 / 2 := by
      have hc : ∀ y ∈ Set.uIcc (1 : ℝ) 2, f y = 2 - y := fun y hy ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hy
        simpa using twoArrivalWorkload_sub_parallel_regime3 (v := 0) le_rfl hy.1
          (by linarith [hy.2])
      rw [intervalIntegral.integral_congr hc, integral_const_sub_id]
      norm_num
    rw [hs1, hs2]
    norm_num
  · rcases le_or_gt v 1 with hv1 | hv1
    · have hmax2 : max 0 (2 - v) = 2 - v := max_eq_right (by linarith)
      have hmax1 : max 0 (1 - v) = 1 - v := max_eq_right (by linarith)
      rw [hmax2, hmax1]
      have hi1 : IntervalIntegrable f volume 0 (1 - v) := hf_cont.intervalIntegrable 0 (1 - v)
      have hi2 : IntervalIntegrable f volume (1 - v) 1 := hf_cont.intervalIntegrable (1 - v) 1
      have hi3 : IntervalIntegrable f volume 1 (2 - v) := hf_cont.intervalIntegrable 1 (2 - v)
      change ∫ y in (0 : ℝ)..(2 - v), f y = 1 - v
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 (hi2.trans hi3),
        ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3]
      have hs1 : ∫ y in (0 : ℝ)..(1 - v), f y = (1 - v) ^ 2 / 2 := by
        have hc : ∀ y ∈ Set.uIcc (0 : ℝ) (1 - v), f y = y := fun y hy ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hy
          exact twoArrivalWorkload_sub_parallel_regime1 hv_pos.le hy.1 hy.2
        rw [intervalIntegral.integral_congr hc, integral_id]
        ring
      have hs2 : ∫ y in (1 - v)..1, f y = v * (1 - v) := by
        have hc : ∀ y ∈ Set.uIcc (1 - v) 1, f y = 1 - v := fun y hy ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hy
          exact twoArrivalWorkload_sub_parallel_regime2 hv1 hy.1 hy.2
        rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const]
        ring
      have hs3 : ∫ y in (1 : ℝ)..(2 - v), f y = (1 - v) ^ 2 / 2 := by
        have hc : ∀ y ∈ Set.uIcc (1 : ℝ) (2 - v), f y = 2 - v - y := fun y hy ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hy
          exact twoArrivalWorkload_sub_parallel_regime3 hv_pos.le hy.1 hy.2
        rw [intervalIntegral.integral_congr hc, integral_const_sub_id]
        ring
      rw [hs1, hs2, hs3]
      ring
    · have hmax1 : max 0 (1 - v) = 0 := max_eq_left (by linarith)
      rw [hmax1]
      have hc : ∀ y ∈ Set.uIcc (0 : ℝ) (max 0 (2 - v)), f y = 0 := fun y hy ↦ by
        rw [Set.uIcc_of_le (le_max_left 0 (2 - v))] at hy
        exact twoArrivalWorkload_sub_parallel_of_one_le hv1.le hy.1
      change ∫ y in (0 : ℝ)..(max 0 (2 - v)), f y = 0
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]

/-- Improper integral of `V₂(y, v) - S₂(y, v)` over `(0, ∞)` equals `max 0 (1 - v)`. -/
theorem integral_Ioi_twoArrivalWorkload_sub_parallel (v : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), (twoArrivalWorkload y v - twoArrivalParallel y v) =
      max 0 (1 - v) := by
  let b : ℝ := max 0 (2 - v)
  let f : ℝ → ℝ := fun y ↦ twoArrivalWorkload y v - twoArrivalParallel y v
  have hb0 : 0 ≤ b := le_max_left 0 (2 - v)
  have hcongr : Set.EqOn f ((Set.Ioc 0 b).indicator f) (Set.Ioi 0) := by
    intro y hy
    simp only [Set.mem_Ioi] at hy
    by_cases hyb : y ≤ b
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hy, hyb⟩)]
    · have hy_gt : b < y := lt_of_not_ge hyb
      rw [Set.indicator_of_notMem (fun hmem ↦ hyb (Set.mem_Ioc.mp hmem).2)]
      exact twoArrivalWorkload_sub_parallel_of_max_le hy.le hy_gt.le
  calc ∫ y in Set.Ioi (0 : ℝ), f y
      = ∫ y in Set.Ioi (0 : ℝ), (Set.Ioc 0 b).indicator f y :=
        setIntegral_congr_fun measurableSet_Ioi hcongr
    _ = ∫ y in Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 b, f y :=
        setIntegral_indicator measurableSet_Ioc
    _ = ∫ y in Set.Ioc (0 : ℝ) b, f y := by
        rw [Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
    _ = ∫ y in (0 : ℝ)..b, f y :=
        (intervalIntegral.integral_of_le hb0).symm
    _ = max 0 (1 - v) := intervalIntegral_twoArrivalWorkload_sub_parallel v

end TwoArrivalInteraction

end Papers.arxiv_2609_25084

end
