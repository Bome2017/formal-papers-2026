module

/- Source paper provenance (adapted work):
Krzysztof Piejko, Janusz Sokół, and Katarzyna Trąbka-Więcław,
"Hadamard product of convex functions and Jackson operator", arXiv:2605.18412 (2026-05-18),
https://arxiv.org/abs/2605.18412. Dedicated to the public domain under Creative Commons CC0 1.0
Universal (https://creativecommons.org/publicdomain/zero/1.0/; legalcode:
https://creativecommons.org/publicdomain/zero/1.0/legalcode), provided without warranties
(CC0 1.0 Section 4(b)). Modifications: AI-generated Lean 4 formalization adapted from the source
preprint; no endorsement by the original authors is implied. See Papers/arxiv-2605.18412/README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.UnivalentFunctions.Convexity
import PaperLib.Analysis.UnivalentFunctions.Starlike
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Half-Angle Cotangent Identities and Convex Chord-Angle Positivity

Formalizes the geometric and trigonometric core of Theorem 3.1 (`\label{t22}`) in Piejko, Sokół,
and Trąbka-Więcław (`arXiv:2605.18412`):
- half-angle cotangent identities for $e^{ia} / (1 - e^{ia}) - e^{ib} / (1 - e^{ib})$;
- radial scaling invariance and strict sub-disc boundary chord convexity for
  `Complex.IsConvexAnalytic`;
- circle chord orientation $\arg\frac{f(e^{ib}z) - f(z)}{f(e^{ia}z) - f(z)} \in (-\pi, 0)$ for
  $0 < b < a < \pi$, cotangent-weighted chord positivity for $0 < |b| < |a| < \pi$, and strict
  positivity of $\mathrm{Re}\{f'(z) z / (f(z) - f(\zeta z))\}$ for $\|\zeta\| = 1$,
  $\zeta \neq 1$.

## Main declarations

- Cotangent identities: `exp_mul_I_div_one_sub`, `exp_mul_I_div_one_sub_sub_eq`,
  `re_exp_mul_I_div_one_sub_sub_eq_zero`, `im_exp_mul_I_div_one_sub_sub_lt_zero`,
  `im_exp_mul_I_div_one_sub_sub_gt_zero`.
- Convex chord-angle & circle difference-quotient positivity: `scale_convexAnalytic`,
  `sub_smul_add_smul_mem_image_ball`, `im_chord_ratio_lt_zero`, `arg_chord_ratio_mem_Ioo`,
  `re_cot_chord_pos`, `re_slope_chord_pos`, `re_deriv_div_dslope_sub_circle_pos`,
  `re_deriv_mul_div_sub_circle_pos`, `re_deriv_mul_div_sub_exp_pos`.

## Source correspondence

In `KTW1325.tex`:
- `\label{4t22}` (lines 287–298): `exp_mul_I_div_one_sub`, `exp_mul_I_div_one_sub_sub_eq`,
  `re_exp_mul_I_div_one_sub_sub_eq_zero`, `im_exp_mul_I_div_one_sub_sub_lt_zero`,
  `im_exp_mul_I_div_one_sub_sub_gt_zero`.
- `\label{5t22}` (lines 300–312): `scale_convexAnalytic`,
  `sub_smul_add_smul_mem_image_ball`, `im_chord_ratio_lt_zero`, `arg_chord_ratio_mem_Ioo`.
- `\label{3t22}`, `\label{55t22}` (lines 281–286, 314–331): `re_cot_chord_pos`.
- `\label{6t22}` (lines 337–341): `re_slope_chord_pos`.
- `\label{7t22}` (lines 343–350): `re_deriv_div_dslope_sub_circle_pos`,
  `re_deriv_mul_div_sub_circle_pos`, `re_deriv_mul_div_sub_exp_pos`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2605_18412

section CotangentIdentities

private lemma exp_ofReal_mul_I_eq (θ : ℝ) :
    Complex.exp ((θ : ℂ) * I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma exp_ofReal_mul_I_sub_one (x : ℝ) :
    Complex.exp ((x : ℂ) * I) - 1 =
      2 * I * (Real.sin (x / 2) : ℂ) * Complex.exp (((x / 2 : ℝ) : ℂ) * I) := by
  let θ : ℝ := x / 2
  have hx : x = 2 * θ := by dsimp [θ]; ring
  have hcos : (Real.cos x : ℂ) = 1 - 2 * (Real.sin θ : ℂ) ^ 2 := by
    rw [hx, Real.cos_two_mul', Real.cos_sq' θ, ofReal_sub, ofReal_sub, ofReal_one, ofReal_pow]; ring
  have hsin : (Real.sin x : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    rw [hx, Real.sin_two_mul, ofReal_mul, ofReal_mul, ofReal_ofNat]
  rw [show ((x / 2 : ℝ) : ℂ) = (θ : ℂ) from rfl, exp_ofReal_mul_I_eq x, exp_ofReal_mul_I_eq θ,
    hcos, hsin]
  linear_combination -(2 : ℂ) * (Real.sin θ : ℂ) ^ 2 * I_sq

private lemma one_sub_exp_ofReal_mul_I_ne_zero {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    1 - Complex.exp ((x : ℂ) * I) ≠ 0 := fun h0 ↦ by
  have hsub : Complex.exp ((x : ℂ) * I) - 1 = 0 := by linear_combination -h0
  rw [exp_ofReal_mul_I_sub_one] at hsub
  rcases mul_eq_zero.mp hsub with h1 | h2
  · exact (mul_eq_zero.mp h1).elim (mul_ne_zero two_ne_zero I_ne_zero) (hx ∘ ofReal_eq_zero.mp)
  · exact Complex.exp_ne_zero _ h2

private lemma sin_ne_zero_of_abs_mem_Ioo {u : ℝ} (hu0 : 0 < |u|) (hupi : |u| < Real.pi) :
    Real.sin u ≠ 0 := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt] at hu0 hupi
    have hpos := Real.sin_pos_of_pos_of_lt_pi hu0 hupi; rw [Real.sin_neg] at hpos; linarith
  · simp at hu0
  · rw [abs_of_pos hgt] at hupi; exact (Real.sin_pos_of_pos_of_lt_pi hgt hupi).ne'

private lemma sin_half_ne_zero_of_abs_mem_Ioo {x : ℝ} (hx0 : 0 < |x|) (hxpi : |x| < Real.pi) :
    Real.sin (x / 2) ≠ 0 :=
  sin_ne_zero_of_abs_mem_Ioo (by rw [abs_div, abs_two]; linarith)
    (by rw [abs_div, abs_two]; linarith [Real.pi_pos])

private lemma cot_sub_cot {x y : ℝ} (hx : Real.sin x ≠ 0) (hy : Real.sin y ≠ 0) :
    Real.cot x - Real.cot y = Real.sin (y - x) / (Real.sin x * Real.sin y) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_sub_div _ _ hx hy, Real.sin_sub]
  congr 1; ring

/-- Half-angle cotangent formula for `e^{ia} / (1 - e^{ia})` whenever `Real.sin (a / 2) ≠ 0`. -/
theorem exp_mul_I_div_one_sub {a : ℝ} (ha : Real.sin (a / 2) ≠ 0) :
    Complex.exp ((a : ℂ) * I) / (1 - Complex.exp ((a : ℂ) * I)) =
      -(1 / 2 : ℂ) + (I / 2) * (Real.cot (a / 2) : ℂ) := by
  have hden := one_sub_exp_ofReal_mul_I_ne_zero ha
  let θ : ℝ := a / 2
  have hsin_c : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
  rw [div_eq_iff hden,
    show 1 - Complex.exp ((a : ℂ) * I) = -(Complex.exp ((a : ℂ) * I) - 1) by ring,
    exp_ofReal_mul_I_sub_one]
  change Complex.exp ((a : ℂ) * I) =
    (-(1 / 2 : ℂ) + (I / 2) * (Real.cot θ : ℂ)) *
      -(2 * I * (Real.sin θ : ℂ) * Complex.exp ((θ : ℂ) * I))
  have h2a : Complex.exp ((a : ℂ) * I) = Complex.exp ((θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; dsimp [θ]; push_cast; ring
  rw [Real.cot_eq_cos_div_sin, ofReal_div, h2a]; nth_rw 1 [exp_ofReal_mul_I_eq θ]
  field_simp [hsin_c]; linear_combination (Real.cos θ : ℂ) * I_sq

/-- Difference identity for `e^{ia} / (1 - e^{ia}) - e^{ib} / (1 - e^{ib})` in terms of
`Real.cot (a / 2) - Real.cot (b / 2)`. -/
theorem exp_mul_I_div_one_sub_sub_eq {a b : ℝ} (ha : Real.sin (a / 2) ≠ 0)
    (hb : Real.sin (b / 2) ≠ 0) :
    Complex.exp ((a : ℂ) * I) / (1 - Complex.exp ((a : ℂ) * I)) -
        Complex.exp ((b : ℂ) * I) / (1 - Complex.exp ((b : ℂ) * I)) =
      (I / 2) * ((Real.cot (a / 2) - Real.cot (b / 2) : ℝ) : ℂ) := by
  rw [exp_mul_I_div_one_sub ha, exp_mul_I_div_one_sub hb, ofReal_sub]; ring

/-- The difference `e^{ia} / (1 - e^{ia}) - e^{ib} / (1 - e^{ib})` is purely imaginary whenever
`Real.sin (a / 2) ≠ 0` and `Real.sin (b / 2) ≠ 0`. -/
theorem re_exp_mul_I_div_one_sub_sub_eq_zero {a b : ℝ} (ha : Real.sin (a / 2) ≠ 0)
    (hb : Real.sin (b / 2) ≠ 0) :
    (Complex.exp ((a : ℂ) * I) / (1 - Complex.exp ((a : ℂ) * I)) -
        Complex.exp ((b : ℂ) * I) / (1 - Complex.exp ((b : ℂ) * I))).re = 0 := by
  rw [exp_mul_I_div_one_sub_sub_eq ha hb]
  simp only [mul_re, div_ofNat_re, I_re, zero_div, ofReal_re, zero_mul, div_ofNat_im, I_im,
    ofReal_im, mul_zero, sub_self]

/-- For `0 < b < a < Real.pi`, the imaginary part of
`e^{ia} / (1 - e^{ia}) - e^{ib} / (1 - e^{ib})` is strictly negative. -/
theorem im_exp_mul_I_div_one_sub_sub_lt_zero {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (ha : a < Real.pi) :
    (Complex.exp ((a : ℂ) * I) / (1 - Complex.exp ((a : ℂ) * I)) -
        Complex.exp ((b : ℂ) * I) / (1 - Complex.exp ((b : ℂ) * I))).im < 0 := by
  have hsa := Real.sin_pos_of_pos_of_lt_pi (x := a / 2) (by linarith) (by linarith [Real.pi_pos])
  have hsb := Real.sin_pos_of_pos_of_lt_pi (x := b / 2) (by linarith) (by linarith [Real.pi_pos])
  have hsab := Real.sin_pos_of_pos_of_lt_pi (x := (a - b) / 2) (by linarith)
    (by linarith [Real.pi_pos])
  have hcot := cot_sub_cot hsa.ne' hsb.ne'
  rw [show b / 2 - a / 2 = -((a - b) / 2) by ring, Real.sin_neg, neg_div] at hcot
  have hneg : Real.cot (a / 2) - Real.cot (b / 2) < 0 :=
    hcot ▸ neg_neg_of_pos (div_pos hsab (mul_pos hsa hsb))
  rw [exp_mul_I_div_one_sub_sub_eq hsa.ne' hsb.ne']
  simp only [mul_im, div_ofNat_re, I_re, zero_div, ofReal_im, mul_zero, div_ofNat_im, I_im,
    ofReal_re, zero_add]; linarith

/-- For `-Real.pi < a < b < 0`, the imaginary part of
`e^{ia} / (1 - e^{ia}) - e^{ib} / (1 - e^{ib})` is strictly positive. -/
theorem im_exp_mul_I_div_one_sub_sub_gt_zero {a b : ℝ} (ha : -Real.pi < a) (hab : a < b)
    (hb : b < 0) :
    0 < (Complex.exp ((a : ℂ) * I) / (1 - Complex.exp ((a : ℂ) * I)) -
        Complex.exp ((b : ℂ) * I) / (1 - Complex.exp ((b : ℂ) * I))).im := by
  have hsa : Real.sin (a / 2) < 0 := by
    have hp := Real.sin_pos_of_pos_of_lt_pi (x := -(a / 2)) (by linarith) (by linarith)
    rwa [Real.sin_neg, Left.neg_pos_iff] at hp
  have hsb : Real.sin (b / 2) < 0 := by
    have hp := Real.sin_pos_of_pos_of_lt_pi (x := -(b / 2)) (by linarith) (by linarith)
    rwa [Real.sin_neg, Left.neg_pos_iff] at hp
  have hsba := Real.sin_pos_of_pos_of_lt_pi (x := (b - a) / 2) (by linarith) (by linarith)
  have hcot := cot_sub_cot hsa.ne hsb.ne
  rw [show b / 2 - a / 2 = (b - a) / 2 by ring] at hcot
  have hpos : 0 < Real.cot (a / 2) - Real.cot (b / 2) :=
    hcot ▸ div_pos hsba (mul_pos_of_neg_of_neg hsa hsb)
  rw [exp_mul_I_div_one_sub_sub_eq hsa.ne hsb.ne]
  simp only [mul_im, div_ofNat_re, I_re, zero_div, ofReal_im, mul_zero, div_ofNat_im, I_im,
    ofReal_re, zero_add]; linarith

end CotangentIdentities

section ConvexChordOrientation

/-- Radial rescaling `z ↦ f (r * z) / r` preserves `Complex.IsConvexAnalytic` for `0 < r ≤ 1`. -/
theorem scale_convexAnalytic {f : ℂ → ℂ} (hf : IsConvexAnalytic f) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) :
    IsConvexAnalytic (fun z ↦ f ((r : ℂ) * z) / (r : ℂ)) := by
  let F : ℂ → ℂ := fun z ↦ f ((r : ℂ) * z) / (r : ℂ)
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) r⁻¹ :=
    Metric.ball_subset_ball ((one_le_inv₀ hr0).mpr hr1)
  have hmaps : MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (Metric.ball 0 r⁻¹) (Metric.ball 0 1) :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
      exact (mul_lt_mul_of_pos_left hz hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
  have hd1 : ∀ z ∈ Metric.ball (0 : ℂ) r⁻¹, HasDerivAt F (deriv f ((r : ℂ) * z)) z := fun z hz ↦ by
    have hlin : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (r : ℂ)
    exact (((hf.isNormalizedAnalytic.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt.comp z hlin).div_const (r : ℂ)).congr_deriv
      (mul_div_cancel_right₀ _ hrc)
  have hderiv_eq : EqOn (deriv F) (fun z ↦ deriv f ((r : ℂ) * z)) (Metric.ball 0 r⁻¹) :=
    fun z hz ↦ (hd1 z hz).deriv
  have hd2 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (deriv F) z = (r : ℂ) * deriv (deriv f) ((r : ℂ) * z) := fun z hz ↦ by
    have hev : deriv F =ᶠ[𝓝 z] fun w ↦ deriv f ((r : ℂ) * w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (hsub hz)) hderiv_eq
    have hlin : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (r : ℂ)
    rw [hev.deriv_eq]
    exact ((((hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (hmaps (hsub hz)))).hasDerivAt.comp z hlin).congr_deriv
      (mul_comm _ _)).deriv
  rw [isConvexAnalytic_iff]
  refine ⟨isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hd1 z (hsub hz)).differentiableAt.differentiableWithinAt,
        by simp [hf.isNormalizedAnalytic.map_zero],
        by rw [hderiv_eq (hsub (mem_ball_self one_pos))]; dsimp only
           rw [mul_zero, hf.isNormalizedAnalytic.deriv_zero]⟩,
    fun z hz ↦ by rw [hderiv_eq (hsub hz)]; exact hf.deriv_ne_zero (hmaps (hsub hz)),
    fun z hz ↦ ?_⟩
  rw [hderiv_eq (hsub hz), hd2 z hz, show z * ((r : ℂ) * deriv (deriv f) ((r : ℂ) * z)) =
    ((r : ℂ) * z) * deriv (deriv f) ((r : ℂ) * z) by ring]
  exact hf.re_one_add_mul_deriv_div_pos (hmaps (hsub hz))

private lemma deriv_deriv_invFunOn_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : InjOn f (Metric.ball 0 1)) (hdne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (deriv (Function.invFunOn f (Metric.ball 0 1))) (f z) =
      -deriv (deriv f) z / deriv f z ^ 3 := by
  have hΩ := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf hinj
  have hdg := ((DifferentiableOn.invFunOn hf isOpen_ball hinj).deriv hΩ).differentiableAt
    (hΩ.mem_nhds (mem_image_of_mem f hz))
  have hd0 := hdne z hz
  have h1 := hdg.hasDerivAt.comp z (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hev : (fun w ↦ (deriv f w)⁻¹) =ᶠ[𝓝 z]
      fun w ↦ deriv (Function.invFunOn f (Metric.ball 0 1)) (f w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦
      (TauCeti.hasDerivAt_invFunOn hf isOpen_ball hinj hw).deriv.symm
  have heq := (h1.congr_of_eventuallyEq hev).unique
    (((hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.fun_inv hd0)
  rw [← mul_div_cancel_right₀
    (deriv (deriv (Function.invFunOn f (Metric.ball 0 1))) (f z)) hd0, heq, div_div, ← pow_succ]

private lemma not_isMaxOn_of_hasDerivAt_second_pos {ψ ψ' : ℝ → ℝ} {a b t₀ c : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hmax : IsMaxOn ψ (Icc a b) t₀)
    (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t) (hψ'0 : ψ' t₀ = 0)
    (hψ'' : HasDerivAt ψ' c t₀) (hc : 0 < c) : False := by
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    (hasDerivAt_iff_tendsto_slope.mp hψ'').eventually (Ioi_mem_nhds hc)
  let t₁ : ℝ := min ((t₀ + b) / 2) (t₀ + δ / 2)
  have ht₀_lt : t₀ < t₁ := lt_min (by linarith [ht₀.2]) (by linarith)
  have ht₁_lt : t₁ < b := (min_le_left _ _).trans_lt (by linarith [ht₀.2])
  have hsub : Icc t₀ t₁ ⊆ Icc a b := fun _ hs ↦ ⟨ht₀.1.le.trans hs.1, hs.2.trans ht₁_lt.le⟩
  obtain ⟨s, hs, _⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht₀_lt
    (fun s hs ↦ (hψ s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hψ s (hsub (Ioo_subset_Icc_self hs)))
  have hsl := hδ_spec (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    linarith [min_le_right ((t₀ + b) / 2) (t₀ + δ / 2), hs.2]) hs.1.ne'
  rw [slope_def_field, hψ'0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hs.1)] at hsl
  linarith [div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hmax ⟨ht₀.1.le.trans ht₀_lt.le, ht₁_lt.le⟩)) (sub_nonneg.mpr ht₀_lt.le)]

private lemma hasDerivAt_normSq_comp_real {u u' : ℝ → ℂ} {t : ℝ} (hu : HasDerivAt u (u' t) t) :
    HasDerivAt (fun s : ℝ ↦ normSq (u s)) (2 * (starRingEnd ℂ (u t) * u' t).re) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [normSq_apply, reCLM_apply, imCLM_apply])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
    sub_neg_eq_add]; ring

private lemma hasDerivAt_two_mul_re_conj_mul {u u' u'' : ℝ → ℂ} {t : ℝ}
    (hu : HasDerivAt u (u' t) t) (hu' : HasDerivAt u' (u'' t) t) :
    HasDerivAt (fun s : ℝ ↦ 2 * (starRingEnd ℂ (u s) * u' s).re)
      (2 * (normSq (u' t) + (starRingEnd ℂ (u t) * u'' t).re)) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hre' := reCLM.hasFDerivAt.comp_hasDerivAt t hu'
  have him' := imCLM.hasFDerivAt.comp_hasDerivAt t hu'
  refine ((((hre.fun_mul hre').fun_add (him.fun_mul him')).const_mul 2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by
      simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
        sub_neg_eq_add])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, normSq_apply, mul_re, conj_re, conj_im,
    neg_mul, sub_neg_eq_add]; ring

private lemma not_isMaxOn_normSq_invFunOn_of_mem_Ioo {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {w₁ w₂ : ℂ} (hne : w₁ ≠ w₂)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • w₁ + τ • w₂ ∈ f '' Metric.ball 0 1)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1)
    (hu0 : Function.invFunOn f (Metric.ball 0 1) ((1 - τ₀) • w₁ + τ₀ • w₂) ≠ 0)
    (hmax : IsMaxOn (fun τ ↦ normSq (Function.invFunOn f (Metric.ball 0 1)
      ((1 - τ) • w₁ + τ • w₂))) (Icc 0 1) τ₀) : False := by
  have hf_diff := hf.isNormalizedAnalytic.differentiableOn
  have hinj := hf.isSchlicht.injOn
  let g : ℂ → ℂ := Function.invFunOn f (Metric.ball 0 1)
  let d : ℂ := w₂ - w₁
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne.symm
  let γ : ℝ → ℂ := fun s ↦ w₁ + (s : ℂ) * d
  have hγ_eq : ∀ s : ℝ, γ s = (1 - s) • w₁ + s • w₂ := fun s ↦ by
    simp only [γ, d, Complex.real_smul]; push_cast; ring
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ f '' Metric.ball 0 1 := fun s hs ↦ hγ_eq s ▸ hseg s hs
  have hU := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf_diff hinj
  have hg : DifferentiableOn ℂ g (f '' Metric.ball 0 1) :=
    DifferentiableOn.invFunOn hf_diff isOpen_ball hinj
  let u : ℝ → ℂ := fun s ↦ g (γ s)
  let u' : ℝ → ℂ := fun s ↦ d * deriv g (γ s)
  let u'' : ℝ → ℂ := fun s ↦ d * (d * deriv (deriv g) (γ s))
  let ψ : ℝ → ℝ := fun s ↦ normSq (u s)
  have hmax' : IsMaxOn ψ (Icc 0 1) τ₀ := fun s hs ↦ by simpa [ψ, u, g, hγ_eq] using hmax hs
  have hτ₀_cc := Ioo_subset_Icc_self hτ₀
  have hγ_d : ∀ s : ℝ, HasDerivAt γ d s := fun s ↦ by
    simpa [γ] using ((hasDerivAt_id s).ofReal_comp.mul_const d).const_add w₁
  have hu_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' s) s := fun s hs ↦
    ((hg.differentiableAt (hU.mem_nhds (hγ_mem s hs))).hasDerivAt.scomp s
      (hγ_d s)).congr_deriv (by simp [u', smul_eq_mul])
  have hu'_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt u' (u'' s) s := fun s hs ↦
    ((((hg.deriv hU).differentiableAt (hU.mem_nhds (hγ_mem s hs))).hasDerivAt.scomp s
      (hγ_d s)).const_mul d).congr_deriv (by simp [u'', smul_eq_mul])
  have hψ_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (2 * (starRingEnd ℂ (u s) * u' s).re) s :=
    fun s hs ↦ hasDerivAt_normSq_comp_real (hu_d s hs)
  have hψ'0 := (hmax'.isLocalMax (Icc_mem_nhds hτ₀.1 hτ₀.2)).hasDerivAt_eq_zero (hψ_d τ₀ hτ₀_cc)
  let z : ℂ := u τ₀
  have huz : z ≠ 0 := by simpa [z, u, g, hγ_eq] using hu0
  have hγ_eq_fz : f z = γ τ₀ := Function.invFunOn_eq (hγ_mem τ₀ hτ₀_cc)
  obtain ⟨z', hz'B, hfz'⟩ := hγ_mem τ₀ hτ₀_cc
  have hzB : z ∈ Metric.ball (0 : ℂ) 1 :=
    (by simpa [z, u, g, hfz'] using hinj.leftInvOn_invFunOn hz'B : z = z') ▸ hz'B
  have hdfz := hf.deriv_ne_zero hzB
  have hdg : deriv g (γ τ₀) = (deriv f z)⁻¹ :=
    hγ_eq_fz ▸ (TauCeti.hasDerivAt_invFunOn hf_diff isOpen_ball hinj hzB).deriv
  have hu''_eq : u'' τ₀ = -(deriv (deriv f) z / deriv f z) * u' τ₀ ^ 2 := by
    have hddg : deriv (deriv g) (γ τ₀) = -deriv (deriv f) z / deriv f z ^ 3 :=
      hγ_eq_fz ▸ deriv_deriv_invFunOn_ball hf_diff hinj (fun _ hw ↦ hf.deriv_ne_zero hw) hzB
    simp only [u'', u', hdg, hddg]; field_simp [hdfz]
  let c : ℝ := (starRingEnd ℂ z * u' τ₀).im / normSq z
  have hu'_eq : u' τ₀ = (c : ℂ) * I * z := by
    have hprod : starRingEnd ℂ z * u' τ₀ = ((starRingEnd ℂ z * u' τ₀).im : ℂ) * I := by
      have := re_add_im (starRingEnd ℂ z * u' τ₀)
      rw [show (starRingEnd ℂ z * u' τ₀).re = 0 by linarith [hψ'0], ofReal_zero, zero_add] at this
      exact this.symm
    have hnsq_ne : (normSq z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (normSq_pos.mpr huz).ne'
    calc u' τ₀ = z * (starRingEnd ℂ z * u' τ₀) / (normSq z : ℂ) := by
            rw [← mul_assoc, mul_conj, mul_div_cancel_left₀ _ hnsq_ne]
      _ = (c : ℂ) * I * z := by rw [hprod]; simp only [c, ofReal_div]; field_simp [hnsq_ne]
  have hc_ne : c ≠ 0 := fun hc0 ↦
    (by simp only [u', hdg]; exact mul_ne_zero hd0 (inv_ne_zero hdfz) : u' τ₀ ≠ 0)
      (by rw [hu'_eq, hc0]; simp)
  have h2nd_eq : 2 * (normSq (u' τ₀) + (starRingEnd ℂ z * u'' τ₀).re) =
      2 * c ^ 2 * normSq z * (1 + z * deriv (deriv f) z / deriv f z).re := by
    have hnsq_u' : normSq (u' τ₀) = c ^ 2 * normSq z := by
      rw [hu'_eq, map_mul, map_mul, normSq_ofReal, normSq_I, mul_one]; ring
    have hterm : starRingEnd ℂ z * u'' τ₀ =
        ((c ^ 2 * normSq z : ℝ) : ℂ) * (z * deriv (deriv f) z / deriv f z) := by
      rw [hu''_eq, hu'_eq, show ((c : ℂ) * I * z) ^ 2 = -((c : ℂ) ^ 2) * z ^ 2 by
        linear_combination (c : ℂ) ^ 2 * z ^ 2 * I_sq, ofReal_mul, ofReal_pow]
      have hcz : starRingEnd ℂ z * z = (normSq z : ℂ) := by rw [mul_comm, mul_conj]
      linear_combination (c : ℂ) ^ 2 * (z * deriv (deriv f) z / deriv f z) * hcz
    rw [hnsq_u', hterm, re_ofReal_mul, add_re, one_re]; ring
  exact not_isMaxOn_of_hasDerivAt_second_pos hτ₀ hmax' hψ_d hψ'0
    (hasDerivAt_two_mul_re_conj_mul (hu_d τ₀ hτ₀_cc) (hu'_d τ₀ hτ₀_cc)) (by
      rw [h2nd_eq]; have := sq_pos_of_ne_zero hc_ne; have := normSq_pos.mpr huz
      have := hf.re_one_add_mul_deriv_div_pos hzB; positivity)

/-- **Strict sub-disc boundary convexity.** For `f ∈ Complex.IsConvexAnalytic` and `0 < r < 1`,
every open chord `(1 - s) • f z₁ + s • f z₂` (`s ∈ (0, 1)`) joining the images of distinct points
`z₁ ≠ z₂` on the circle `‖z₁‖ = ‖z₂‖ = r` lies strictly inside `f '' Metric.ball 0 r`. -/
theorem sub_smul_add_smul_mem_image_ball {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) (hz₁ : ‖z₁‖ = r)
    (hz₂ : ‖z₂‖ = r) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - s) • f z₁ + s • f z₂ ∈ f '' Metric.ball 0 r := by
  let R : ℝ := (1 + r) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hrc : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR0.ne'
  have hconv_R : Convex ℝ (f '' Metric.ball 0 R) := by
    convert (scale_convexAnalytic hf hR0 hR1.le).convex_image_ball.smul R using 1
    ext w; simp only [mem_image, Set.mem_smul_set]; constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨f z / (R : ℂ), ⟨z / (R : ℂ), ?_, by rw [mul_div_cancel₀ _ hrc]⟩,
        by rw [Complex.real_smul, mul_div_cancel₀ _ hrc]⟩
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hR0.le, div_lt_one hR0]
      exact mem_ball_zero_iff.mp hz
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨(R : ℂ) * u, ?_, by rw [Complex.real_smul, mul_div_cancel₀ _ hrc]⟩
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR0.le]
      exact mul_lt_of_lt_one_right hR0 (mem_ball_zero_iff.mp hu)
  have hz₁R : z₁ ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff, hz₁]; dsimp [R]; linarith
  have hz₂R : z₂ ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff, hz₂]; dsimp [R]; linarith
  have hz₁B := Metric.ball_subset_ball hR1.le hz₁R
  have hz₂B := Metric.ball_subset_ball hR1.le hz₂R
  have hinj := hf.isSchlicht.injOn
  have hf_ne : f z₁ ≠ f z₂ := fun h ↦ hne (hinj hz₁B hz₂B h)
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • f z₁ + τ • f z₂ ∈ f '' Metric.ball 0 1 :=
    fun τ hτ ↦ image_mono (Metric.ball_subset_ball hR1.le)
      (hconv_R (mem_image_of_mem f hz₁R) (mem_image_of_mem f hz₂R)
        (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ))
  let g : ℂ → ℂ := Function.invFunOn f (Metric.ball 0 1)
  let γ : ℝ → ℂ := fun τ ↦ (1 - τ) • f z₁ + τ • f z₂
  let ψ : ℝ → ℝ := fun τ ↦ normSq (g (γ τ))
  have hg_cont : ContinuousOn g (f '' Metric.ball 0 1) :=
    (DifferentiableOn.invFunOn hf.isNormalizedAnalytic.differentiableOn
      isOpen_ball hinj).continuousOn
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    Complex.continuous_normSq.comp_continuousOn (hg_cont.comp hγ_cont.continuousOn hseg)
  obtain ⟨τ₀, hτ₀_mem, hτ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hψ_cont
  have hbound : ∀ τ ∈ Icc (0 : ℝ) 1, ψ τ ≤ r ^ 2 := fun τ hτ ↦ by
    refine (hτ₀_max hτ).trans ?_
    by_cases h0 : τ₀ = 0
    · rw [h0]; simp [ψ, γ, g, hinj.leftInvOn_invFunOn hz₁B, normSq_eq_norm_sq, hz₁]
    by_cases h1 : τ₀ = 1
    · rw [h1]; simp [ψ, γ, g, hinj.leftInvOn_invFunOn hz₂B, normSq_eq_norm_sq, hz₂]
    have hτ₀_oo : τ₀ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hτ₀_mem.1 (Ne.symm h0), lt_of_le_of_ne hτ₀_mem.2 h1⟩
    by_cases hu0 : g (γ τ₀) = 0
    · rw [show ψ τ₀ = 0 by simp [ψ, hu0]]; positivity
    exact (not_isMaxOn_normSq_invFunOn_of_mem_Ioo hf hf_ne hseg hτ₀_oo hu0 hτ₀_max).elim
  have hψs_lt : ψ s < r ^ 2 := by
    refine lt_of_le_of_ne (hbound s (Ioo_subset_Icc_self hs)) fun heq ↦ ?_
    have hus_ne : g (γ s) ≠ 0 := fun h0 ↦ by
      simp only [ψ, h0, map_zero] at heq; linarith [sq_pos_of_pos hr0]
    exact not_isMaxOn_normSq_invFunOn_of_mem_Ioo hf hf_ne hseg hs hus_ne
      fun τ hτ ↦ (hbound τ hτ).trans_eq heq.symm
  refine ⟨g (γ s), ?_, Function.invFunOn_eq (hseg s (Ioo_subset_Icc_self hs))⟩
  rwa [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hr0.le, ← normSq_eq_norm_sq]

private lemma im_div_sub_ne_zero_of_sphere {f : ℂ → ℂ} (hf : IsConvexAnalytic f) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {w₀ w₁ w₂ : ℂ} (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂)
    (hw₀ : ‖w₀‖ = r) (hw₁ : ‖w₁‖ = r) (hw₂ : ‖w₂‖ = r) :
    ((f w₁ - f w₀) / (f w₂ - f w₀)).im ≠ 0 := fun him0 ↦ by
  have hinj := hf.isSchlicht.injOn
  have hw₀B : w₀ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw₀]; exact hr1
  have hw₁B : w₁ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw₁]; exact hr1
  have hw₂B : w₂ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw₂]; exact hr1
  have hf10 : f w₁ - f w₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ h01 (hinj hw₁B hw₀B h).symm
  have hf20 : f w₂ - f w₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ h02 (hinj hw₂B hw₀B h).symm
  let c : ℝ := ((f w₁ - f w₀) / (f w₂ - f w₀)).re
  have hrel : f w₁ - f w₀ = (c : ℂ) * (f w₂ - f w₀) :=
    (div_eq_iff hf20).mp (Complex.ext rfl (by simp [him0]))
  have hc0 : c ≠ 0 := fun h0 ↦ hf10 (by rw [hrel, h0]; simp)
  have hc1 : c ≠ 1 := fun h1 ↦ by
    rw [h1, ofReal_one, one_mul] at hrel; exact h12 (hinj hw₁B hw₂B (by linear_combination hrel))
  have not_mem : ∀ w, ‖w‖ = r → w ∈ Metric.ball (0 : ℂ) 1 → f w ∉ f '' Metric.ball 0 r :=
    fun w hwr hwB ⟨u, hu, hfu⟩ ↦ lt_irrefl r <| by
      have huw := hinj (Metric.ball_subset_ball hr1.le hu) hwB hfu
      have hlt := mem_ball_zero_iff.mp hu; rwa [huw, hwr] at hlt
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · let s : ℝ := -c / (1 - c)
    have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith) (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hcomb : (1 - s) • f w₁ + s • f w₂ = f w₀ := by
      have h1c : (1 : ℂ) - (c : ℂ) ≠ 0 := by
        rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr (sub_ne_zero.mpr hc1.symm)
      simp only [s, Complex.real_smul, ofReal_div, ofReal_neg, ofReal_sub, ofReal_one,
        eq_add_of_sub_eq' hrel]; field_simp [h1c]; ring
    exact not_mem w₀ hw₀ hw₀B (hcomb ▸ sub_smul_add_smul_mem_image_ball hf hr0 hr1 h12 hw₁ hw₂ hs)
  · rcases lt_or_gt_of_ne hc1 with hlt1 | hgt1
    · have hcomb : (1 - c) • f w₀ + c • f w₂ = f w₁ := by
        simp only [Complex.real_smul, ofReal_sub, ofReal_one]; linear_combination -hrel
      exact not_mem w₁ hw₁ hw₁B
        (hcomb ▸ sub_smul_add_smul_mem_image_ball hf hr0 hr1 h02 hw₀ hw₂ ⟨hpos, hlt1⟩)
    · have hs : c⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ hgt1⟩
      have hcomb : (1 - c⁻¹) • f w₀ + c⁻¹ • f w₁ = f w₂ := by
        have hcc : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc0
        simp only [Complex.real_smul, ofReal_sub, ofReal_one, ofReal_inv, eq_add_of_sub_eq' hrel]
        field_simp [hcc]; ring
      exact not_mem w₂ hw₂ hw₂B
        (hcomb ▸ sub_smul_add_smul_mem_image_ball hf hr0 hr1 h01 hw₀ hw₁ hs)

private lemma exists_chord_dslope_ratio {f : ℂ → ℂ} (hf : IsConvexAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) {a b : ℝ} (hb : 0 < |b|) (hba : |b| < |a|)
    (ha : |a| < Real.pi) :
    ∃ Φ : ℝ → ℂ, ContinuousOn Φ (Icc 0 1) ∧
      Φ 0 = (((Real.sin (b / 2) / Real.sin (a / 2) : ℝ) : ℂ) *
        Complex.exp ((((b - a) / 2 : ℝ) : ℂ) * I)) ∧
      Φ 1 = (f (Complex.exp ((b : ℂ) * I) * z) - f z) /
        (f (Complex.exp ((a : ℂ) * I) * z) - f z) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (Φ t).im ≠ 0 := by
  let Φ : ℝ → ℂ := fun t ↦
    (Complex.exp ((b : ℂ) * I) * dslope f 0 (Complex.exp ((b : ℂ) * I) * ((t : ℂ) * z)) -
        dslope f 0 ((t : ℂ) * z)) /
      (Complex.exp ((a : ℂ) * I) * dslope f 0 (Complex.exp ((a : ℂ) * I) * ((t : ℂ) * z)) -
        dslope f 0 ((t : ℂ) * z))
  have hsa := sin_half_ne_zero_of_abs_mem_Ioo (hb.trans hba) ha
  have hsb := sin_half_ne_zero_of_abs_mem_Ioo hb (hba.trans ha)
  have hsba : Real.sin ((b - a) / 2) ≠ 0 :=
    sin_ne_zero_of_abs_mem_Ioo (abs_pos.mpr (div_ne_zero
      (fun h ↦ hba.ne (by rw [sub_eq_zero.mp h])) two_ne_zero))
      (by rw [abs_div, abs_two]; linarith [abs_sub b a])
  have hea1 : Complex.exp ((a : ℂ) * I) ≠ 1 := fun h ↦
    one_sub_exp_ofReal_mul_I_ne_zero hsa (by rw [h, sub_self])
  have heb1 : Complex.exp ((b : ℂ) * I) ≠ 1 := fun h ↦
    one_sub_exp_ofReal_mul_I_ne_zero hsb (by rw [h, sub_self])
  have heab : Complex.exp ((b : ℂ) * I) ≠ Complex.exp ((a : ℂ) * I) := fun h ↦ by
    have hdiv : Complex.exp (((b - a : ℝ) : ℂ) * I) = 1 := by
      rw [ofReal_sub, sub_mul, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
    exact one_sub_exp_ofReal_mul_I_ne_zero hsba (by rw [hdiv, sub_self])
  have htz_mem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have hexp_mem : ∀ (x : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp ((x : ℂ) * I) * ((t : ℂ) * z) ∈ Metric.ball (0 : ℂ) 1 := fun x t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact mem_ball_zero_iff.mp (htz_mem t ht)
  have hdiff_mul : ∀ (x : ℝ) (u : ℂ),
      (Complex.exp ((x : ℂ) * I) * dslope f 0 (Complex.exp ((x : ℂ) * I) * u) - dslope f 0 u) * u =
        f (Complex.exp ((x : ℂ) * I) * u) - f u := fun x u ↦ by
    conv_rhs => rw [hf.isNormalizedAnalytic.eq_mul_dslope, hf.isNormalizedAnalytic.eq_mul_dslope]
    ring
  have hΦ_pos_eq : ∀ t ∈ Ioc (0 : ℝ) 1,
      Φ t = (f (Complex.exp ((b : ℂ) * I) * ((t : ℂ) * z)) - f ((t : ℂ) * z)) /
        (f (Complex.exp ((a : ℂ) * I) * ((t : ℂ) * z)) - f ((t : ℂ) * z)) := fun t ht ↦ by
    have htz_ne : (t : ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht.1.ne') hz0
    dsimp only [Φ]
    rw [← mul_div_mul_right _ _ htz_ne, hdiff_mul b ((t : ℂ) * z), hdiff_mul a ((t : ℂ) * z)]
  have hden_ne : ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp ((a : ℂ) * I) * dslope f 0 (Complex.exp ((a : ℂ) * I) * ((t : ℂ) * z)) -
        dslope f 0 ((t : ℂ) * z) ≠ 0 := fun t ht ↦ by
    by_cases ht0 : t = 0
    · subst ht0
      simp only [ofReal_zero, zero_mul, mul_zero, hf.isNormalizedAnalytic.dslope_zero, mul_one]
      exact sub_ne_zero.mpr hea1
    · have htz_ne := mul_ne_zero (ofReal_ne_zero.mpr (lt_of_le_of_ne ht.1 (Ne.symm ht0)).ne') hz0
      intro h0
      have hfeq : f (Complex.exp ((a : ℂ) * I) * ((t : ℂ) * z)) - f ((t : ℂ) * z) = 0 := by
        rw [← hdiff_mul a ((t : ℂ) * z), h0, zero_mul]
      have hinj := hf.isSchlicht.injOn (hexp_mem a t ht) (htz_mem t ht) (sub_eq_zero.mp hfeq)
      exact hea1 (mul_right_cancel₀ htz_ne (by linear_combination hinj))
  have hd_cont := hf.isNormalizedAnalytic.differentiableOn_dslope.continuousOn
  have hctz : Continuous (fun t : ℝ ↦ (t : ℂ) * z) := continuous_ofReal.mul continuous_const
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) := ContinuousOn.div
    ((continuousOn_const.mul (hd_cont.comp (continuous_const.mul hctz).continuousOn
      (hexp_mem b))).sub (hd_cont.comp hctz.continuousOn htz_mem))
    ((continuousOn_const.mul (hd_cont.comp (continuous_const.mul hctz).continuousOn
      (hexp_mem a))).sub (hd_cont.comp hctz.continuousOn htz_mem)) hden_ne
  have hΦ0 : Φ 0 = (((Real.sin (b / 2) / Real.sin (a / 2) : ℝ) : ℂ) *
      Complex.exp ((((b - a) / 2 : ℝ) : ℂ) * I)) := by
    dsimp only [Φ]
    simp only [ofReal_zero, zero_mul, mul_zero, hf.isNormalizedAnalytic.dslope_zero, mul_one]
    rw [exp_ofReal_mul_I_sub_one b, exp_ofReal_mul_I_sub_one a,
      show (((b - a) / 2 : ℝ) : ℂ) * I =
        ((b / 2 : ℝ) : ℂ) * I - ((a / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_sub, ofReal_div (Real.sin (b / 2)) (Real.sin (a / 2))]
    have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    have hsa_c : (Real.sin (a / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsa
    field_simp [h2I, hsa_c, Complex.exp_ne_zero _]
  have hΦ1 : Φ 1 = (f (Complex.exp ((b : ℂ) * I) * z) - f z) /
      (f (Complex.exp ((a : ℂ) * I) * z) - f z) := by simpa using hΦ_pos_eq 1 ⟨zero_lt_one, le_rfl⟩
  refine ⟨Φ, hΦ_cont, hΦ0, hΦ1, fun t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0; rw [hΦ0, im_ofReal_mul, exp_ofReal_mul_I_im]
    exact mul_ne_zero (div_ne_zero hsb hsa) hsba
  · have htoc : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
    rw [hΦ_pos_eq t htoc]; let w₀ : ℂ := (t : ℂ) * z
    have hw₀_ne : w₀ ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr htoc.1.ne') hz0
    exact im_div_sub_ne_zero_of_sphere hf (norm_pos_iff.mpr hw₀_ne)
      (mem_ball_zero_iff.mp (htz_mem t ht))
      (fun h ↦ heb1 (mul_right_cancel₀ hw₀_ne (by linear_combination h.symm)))
      (fun h ↦ hea1 (mul_right_cancel₀ hw₀_ne (by linear_combination h.symm)))
      (fun h ↦ heab (mul_right_cancel₀ hw₀_ne h)) rfl
      (by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul])
      (by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul])

/-- For every `f ∈ Complex.IsConvexAnalytic`, nonzero `z ∈ Metric.ball (0 : ℂ) 1`, and
`0 < b < a < Real.pi`, `(f (e^{ib} z) - f z) / (f (e^{ia} z) - f z)` has negative imaginary part. -/
theorem im_chord_ratio_lt_zero {f : ℂ → ℂ} (hf : IsConvexAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (ha : a < Real.pi) :
    ((f (Complex.exp ((b : ℂ) * I) * z) - f z) /
        (f (Complex.exp ((a : ℂ) * I) * z) - f z)).im < 0 := by
  have hb_abs : 0 < |b| := abs_pos.mpr hb.ne'
  have hba_abs : |b| < |a| := by rwa [abs_of_pos hb, abs_of_pos (hb.trans hba)]
  have ha_abs : |a| < Real.pi := by rwa [abs_of_pos (hb.trans hba)]
  obtain ⟨Φ, hΦ_cont, hΦ0, hΦ1, hΦ_ne⟩ := exists_chord_dslope_ratio hf hz hz0 hb_abs hba_abs ha_abs
  have him0 : (Φ 0).im < 0 := by
    rw [hΦ0, im_ofReal_mul, exp_ofReal_mul_I_im, show (b - a) / 2 = -((a - b) / 2) by ring,
      Real.sin_neg]
    have hsa := Real.sin_pos_of_pos_of_lt_pi (x := a / 2) (by linarith) (by linarith [Real.pi_pos])
    have hsb := Real.sin_pos_of_pos_of_lt_pi (x := b / 2) (by linarith) (by linarith [Real.pi_pos])
    have hsab := Real.sin_pos_of_pos_of_lt_pi (x := (a - b) / 2) (by linarith)
      (by linarith [Real.pi_pos])
    exact mul_neg_of_pos_of_neg (div_pos hsb hsa) (neg_neg_of_pos hsab)
  rw [← hΦ1]; by_contra hge; push Not at hge
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc zero_le_one
    (Complex.continuous_im.comp_continuousOn hΦ_cont) ⟨him0.le, hge⟩
  exact hΦ_ne t ht ht0

/-- For every `f ∈ Complex.IsConvexAnalytic`, nonzero `z ∈ Metric.ball (0 : ℂ) 1`, and
`0 < b < a < Real.pi`, the principal argument of
`(f (e^{ib} z) - f z) / (f (e^{ia} z) - f z)` belongs to `Set.Ioo (-Real.pi) 0`. -/
theorem arg_chord_ratio_mem_Ioo {f : ℂ → ℂ} (hf : IsConvexAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (ha : a < Real.pi) :
    ((f (Complex.exp ((b : ℂ) * I) * z) - f z) /
        (f (Complex.exp ((a : ℂ) * I) * z) - f z)).arg ∈ Set.Ioo (-Real.pi) 0 :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr (im_chord_ratio_lt_zero hf hz hz0 hb hba ha)⟩

/-- **Cotangent-weighted convex chord positivity.** For `f ∈ Complex.IsConvexAnalytic`, nonzero
`z ∈ Metric.ball (0 : ℂ) 1`, and `0 < |b| < |a| < Real.pi`,
`0 < ((e^{ia}/(1 - e^{ia}) - e^{ib}/(1 - e^{ib})) * ((f(e^{ib} z) - f z)/(f z - f(e^{ia} z)))).re`.
-/
theorem re_cot_chord_pos {f : ℂ → ℂ} (hf : IsConvexAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) {a b : ℝ} (hb : 0 < |b|) (hba : |b| < |a|)
    (ha : |a| < Real.pi) :
    0 < ((Complex.exp ((a : ℂ) * I) / (1 - Complex.exp ((a : ℂ) * I)) -
          Complex.exp ((b : ℂ) * I) / (1 - Complex.exp ((b : ℂ) * I))) *
        ((f (Complex.exp ((b : ℂ) * I) * z) - f z) /
          (f z - f (Complex.exp ((a : ℂ) * I) * z)))).re := by
  have hsa := sin_half_ne_zero_of_abs_mem_Ioo (hb.trans hba) ha
  have hsb := sin_half_ne_zero_of_abs_mem_Ioo hb (hba.trans ha)
  have hsba : Real.sin ((b - a) / 2) ≠ 0 :=
    sin_ne_zero_of_abs_mem_Ioo (abs_pos.mpr (div_ne_zero
      (fun h ↦ hba.ne (by rw [sub_eq_zero.mp h])) two_ne_zero))
      (by rw [abs_div, abs_two]; linarith [abs_sub b a])
  obtain ⟨Φ, hΦ_cont, hΦ0, hΦ1, hΦ_ne⟩ := exists_chord_dslope_ratio hf hz hz0 hb hba ha
  let t1 : ℂ := Complex.exp ((a : ℂ) * I) / (1 - Complex.exp ((a : ℂ) * I)) -
    Complex.exp ((b : ℂ) * I) / (1 - Complex.exp ((b : ℂ) * I))
  have ht1_re : t1.re = 0 := re_exp_mul_I_div_one_sub_sub_eq_zero hsa hsb
  have ht1_im : t1.im = Real.sin ((b - a) / 2) / (2 * Real.sin (a / 2) * Real.sin (b / 2)) := by
    dsimp only [t1]
    rw [exp_mul_I_div_one_sub_sub_eq hsa hsb, cot_sub_cot hsa hsb,
      show b / 2 - a / 2 = (b - a) / 2 by ring]
    simp only [mul_im, div_ofNat_re, I_re, zero_div, ofReal_im, mul_zero, div_ofNat_im, I_im,
      ofReal_re, zero_add]; ring
  have ht1_im_ne : t1.im ≠ 0 :=
    ht1_im ▸ div_ne_zero hsba (mul_ne_zero (mul_ne_zero two_ne_zero hsa) hsb)
  let Ψ : ℝ → ℝ := fun t ↦ t1.im * (Φ t).im
  have hΨ_cont : ContinuousOn Ψ (Icc 0 1) :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hΦ_cont)
  have hΨ0 : 0 < Ψ 0 := by
    dsimp only [Ψ]
    rw [hΦ0, im_ofReal_mul, exp_ofReal_mul_I_im, ht1_im, show
      (Real.sin ((b - a) / 2) / (2 * Real.sin (a / 2) * Real.sin (b / 2))) *
        ((Real.sin (b / 2) / Real.sin (a / 2)) * Real.sin ((b - a) / 2)) =
      Real.sin ((b - a) / 2) ^ 2 / (2 * Real.sin (a / 2) ^ 2) by field_simp [hsa, hsb]]
    exact div_pos (sq_pos_of_ne_zero hsba) (mul_pos two_pos (sq_pos_of_ne_zero hsa))
  have hΨ1 : 0 < Ψ 1 := by
    by_contra hle; push Not at hle
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hΨ_cont ⟨hle, hΨ0.le⟩
    exact mul_ne_zero ht1_im_ne (hΦ_ne t ht) ht0
  have hneg_Φ1 : (f (Complex.exp ((b : ℂ) * I) * z) - f z) /
      (f z - f (Complex.exp ((a : ℂ) * I) * z)) = -Φ 1 := by rw [hΦ1, ← div_neg, neg_sub]
  change 0 < (t1 * ((f (Complex.exp ((b : ℂ) * I) * z) - f z) /
    (f z - f (Complex.exp ((a : ℂ) * I) * z)))).re
  rw [hneg_Φ1, mul_neg, neg_re, mul_re, ht1_re, zero_mul, zero_sub, neg_neg]; exact hΨ1

/-- Equivalent difference-quotient formulation of `re_cot_chord_pos` for `0 < |b| < |a| < Real.pi`.
-/
theorem re_slope_chord_pos {f : ℂ → ℂ} (hf : IsConvexAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) {a b : ℝ} (hb : 0 < |b|) (hba : |b| < |a|)
    (ha : |a| < Real.pi) :
    0 < (((f (Complex.exp ((b : ℂ) * I) * z) - f z) / (Complex.exp ((b : ℂ) * I) * z - z)) *
        (z * (Complex.exp ((b : ℂ) * I) - Complex.exp ((a : ℂ) * I)) /
          ((1 - Complex.exp ((a : ℂ) * I)) *
            (f z - f (Complex.exp ((a : ℂ) * I) * z))))).re := by
  let ea : ℂ := Complex.exp ((a : ℂ) * I); let eb : ℂ := Complex.exp ((b : ℂ) * I)
  have h1ea : 1 - ea ≠ 0 :=
    one_sub_exp_ofReal_mul_I_ne_zero (sin_half_ne_zero_of_abs_mem_Ioo (hb.trans hba) ha)
  have h1eb : 1 - eb ≠ 0 :=
    one_sub_exp_ofReal_mul_I_ne_zero (sin_half_ne_zero_of_abs_mem_Ioo hb (hba.trans ha))
  have heb1 : eb - 1 ≠ 0 := fun h ↦ h1eb (by linear_combination -h)
  have hfz_ne : f z - f (ea * z) ≠ 0 := sub_ne_zero.mpr fun hfeq ↦ by
    have hea_mem : ea * z ∈ Metric.ball (0 : ℂ) 1 := by
      dsimp [ea]; rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, one_mul]
      exact mem_ball_zero_iff.mp hz
    have hinj := hf.isSchlicht.injOn hz hea_mem hfeq
    exact h1ea (by rw [mul_right_cancel₀ hz0 (by linear_combination -hinj : ea * z = 1 * z),
      sub_self])
  let fa : ℂ := f (ea * z); let fb : ℂ := f (eb * z); let fz : ℂ := f z
  have halg : ((fb - fz) / (eb * z - z)) * (z * (eb - ea) / ((1 - ea) * (fz - fa))) =
      (ea / (1 - ea) - eb / (1 - eb)) * ((fb - fz) / (fz - fa)) := by
    have hfz_ne' : fz - fa ≠ 0 := hfz_ne
    rw [show eb * z - z = (eb - 1) * z by ring]; field_simp [h1ea, h1eb, heb1, hz0, hfz_ne']; ring
  change 0 < (((fb - fz) / (eb * z - z)) * (z * (eb - ea) / ((1 - ea) * (fz - fa)))).re
  rw [halg]; exact re_cot_chord_pos hf hz hz0 hb hba ha

private lemma re_deriv_mul_div_sub_exp_nonneg {f : ℂ → ℂ} (hf : IsConvexAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) {a : ℝ} (ha0 : 0 < |a|) (ha : |a| < Real.pi) :
    0 ≤ (deriv f z * (z / (f z - f (Complex.exp ((a : ℂ) * I) * z)))).re := by
  let ea : ℂ := Complex.exp ((a : ℂ) * I)
  have h1ea : 1 - ea ≠ 0 :=
    one_sub_exp_ofReal_mul_I_ne_zero (sin_half_ne_zero_of_abs_mem_Ioo ha0 ha)
  let γ : ℝ → ℂ := fun b ↦ Complex.exp ((b : ℂ) * I) * z
  have hγ_cont : Continuous γ :=
    (Complex.continuous_exp.comp (continuous_ofReal.mul continuous_const)).mul continuous_const
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ
      ((hγ0 ▸ hγ_cont.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with b hb
    rw [mem_compl_singleton_iff]; intro heq
    have hsb := Real.sin_pos_of_pos_of_lt_pi (x := b / 2) (by linarith [hb.1])
      (by linarith [hb.2, Real.pi_pos])
    exact one_sub_exp_ofReal_mul_I_ne_zero hsb.ne'
      (by rw [mul_right_cancel₀ hz0
        (by simpa [γ] using heq : Complex.exp ((b : ℂ) * I) * z = 1 * z), sub_self])
  have hslope_tend : Tendsto (fun b : ℝ ↦ (f (γ b) - f z) / (γ b - z))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv f z)) :=
    ((hasDerivAt_iff_tendsto_slope.mp (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt).comp hγ_tend).congr fun b ↦ by
        simp [Function.comp_apply, slope_def_field]
  let φ : ℝ → ℂ := fun b ↦ z * (Complex.exp ((b : ℂ) * I) - ea) / ((1 - ea) * (f z - f (ea * z)))
  have hφ_cont : Continuous φ := (continuous_const.mul ((Complex.continuous_exp.comp
    (continuous_ofReal.mul continuous_const)).sub continuous_const)).div_const _
  have hφ0 : φ 0 = z / (f z - f (ea * z)) := by
    dsimp only [φ]; simp only [ofReal_zero, zero_mul, Complex.exp_zero]
    rw [mul_comm z (1 - ea), mul_div_mul_left _ _ h1ea]
  have hprod_tend : Tendsto
      (fun b : ℝ ↦ (((f (γ b) - f z) / (γ b - z)) * φ b).re) (𝓝[>] (0 : ℝ))
      (𝓝 (deriv f z * (z / (f z - f (ea * z)))).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (hslope_tend.mul ((hφ0 ▸ hφ_cont.tendsto 0).mono_left nhdsWithin_le_nhds))
  refine ge_of_tendsto hprod_tend ?_
  filter_upwards [Ioo_mem_nhdsGT ha0] with b hb
  exact (re_slope_chord_pos hf hz hz0 (abs_pos.mpr hb.1.ne') (by rw [abs_of_pos hb.1]; exact hb.2)
    ha).le

private lemma re_deriv_mul_div_sub_circle_nonneg {f : ℂ → ℂ} (hf : IsConvexAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    0 ≤ (deriv f z * (z / (f z - f (ζ * z)))).re := by
  have hζ_exp : Complex.exp ((ζ.arg : ℂ) * I) = ζ := by
    have h := Complex.norm_mul_exp_arg_mul_I ζ; rwa [hζ, ofReal_one, one_mul] at h
  have harg_ne : ζ.arg ≠ 0 := fun h0 ↦ hζ1 (by rw [← hζ_exp, h0]; simp)
  rcases (Complex.arg_le_pi ζ).lt_or_eq with hlt | heq
  · rw [← hζ_exp]
    exact re_deriv_mul_div_sub_exp_nonneg hf hz hz0 (abs_pos.mpr harg_ne)
      (abs_lt.mpr ⟨Complex.neg_pi_lt_arg ζ, hlt⟩)
  · have hpi_eq : Complex.exp ((Real.pi : ℂ) * I) = ζ := heq ▸ hζ_exp
    have hfz_ne : f z - f (ζ * z) ≠ 0 := sub_ne_zero.mpr fun hfeq ↦ hζ1 <| by
      have hζz_mem : ζ * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, hζ, one_mul]; exact mem_ball_zero_iff.mp hz
      have hinj := hf.isSchlicht.injOn hz hζz_mem hfeq
      exact mul_right_cancel₀ hz0 (by linear_combination -hinj : ζ * z = 1 * z)
    let ψ : ℝ → ℂ := fun a ↦ deriv f z * (z / (f z - f (Complex.exp ((a : ℂ) * I) * z)))
    have hψ_at : ContinuousAt ψ Real.pi := by
      refine continuousAt_const.mul (continuousAt_const.div (continuousAt_const.sub ?_)
        (by rwa [hpi_eq]))
      have hc1 : ContinuousAt (fun a : ℝ ↦ Complex.exp ((a : ℂ) * I) * z) Real.pi :=
        ((Complex.continuous_exp.comp
          (continuous_ofReal.mul continuous_const)).mul continuous_const).continuousAt
      have hmem : Complex.exp ((Real.pi : ℂ) * I) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, one_mul]
        exact mem_ball_zero_iff.mp hz
      exact ContinuousAt.comp (g := f) (f := fun a : ℝ ↦ Complex.exp ((a : ℂ) * I) * z)
        (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds hmem)).continuousAt hc1
    have htend : Tendsto (fun a : ℝ ↦ (ψ a).re) (𝓝[<] Real.pi) (𝓝 (ψ Real.pi).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hψ_at.tendsto.mono_left nhdsWithin_le_nhds)
    have hge : 0 ≤ (ψ Real.pi).re := by
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with a ha
      exact re_deriv_mul_div_sub_exp_nonneg hf hz hz0 (abs_pos.mpr ha.1.ne')
        (by rw [abs_of_pos ha.1]; exact ha.2)
    rwa [show ψ Real.pi = deriv f z * (z / (f z - f (ζ * z))) by dsimp [ψ]; rw [hpi_eq]] at hge

/-- **Strict positivity of the circle difference-quotient derivative ratio on `ball 0 1`.** For
`f ∈ Complex.IsConvexAnalytic`, `‖ζ‖ = 1` with `ζ ≠ 1`, and every `z ∈ Metric.ball (0 : ℂ) 1`,
`0 < (deriv f z / dslope (fun u ↦ f u - f (ζ * u)) 0 z).re`. -/
theorem re_deriv_div_dslope_sub_circle_pos {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    0 < (deriv f z / dslope (fun u ↦ f u - f (ζ * u)) 0 z).re := by
  let H : ℂ → ℂ := fun u ↦ f u - f (ζ * u)
  let G : ℂ → ℂ := fun w ↦ deriv f w / dslope H 0 w
  have hmaps : MapsTo (fun u : ℂ ↦ ζ * u) (Metric.ball 0 1) (Metric.ball 0 1) := fun u hu ↦ by
    rw [mem_ball_zero_iff] at hu ⊢; rwa [norm_mul, hζ, one_mul]
  have hH_diff := hf.isNormalizedAnalytic.differentiableOn.sub
    (hf.isNormalizedAnalytic.differentiableOn.comp
      ((differentiableOn_const ζ).mul differentiableOn_id) hmaps)
  have hH0 : H 0 = 0 := by simp [H]
  have hdslope0 : dslope H 0 0 = 1 - ζ := by
    have hd0 := (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hlin : HasDerivAt (fun u : ℂ ↦ ζ * u) ζ 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul ζ
    have hd_comp := (by simpa using hd0 : HasDerivAt f (deriv f 0) (ζ * 0)).comp (0 : ℂ) hlin
    rw [dslope_same]
    exact ((hd0.sub hd_comp).congr_deriv
      (by rw [hf.isNormalizedAnalytic.deriv_zero, one_mul])).deriv
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have hdslope_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, dslope H 0 w ≠ 0 := fun w hw ↦ by
    by_cases hw0 : w = 0
    · rw [hw0, hdslope0]; exact h1ζ
    · rw [dslope_of_ne _ hw0, slope_def_field, hH0, sub_zero, sub_zero]
      refine div_ne_zero (sub_ne_zero.mpr fun hfeq ↦ hζ1 ?_) hw0
      have hinj := hf.isSchlicht.injOn hw (hmaps hw) hfeq
      exact mul_right_cancel₀ hw0 (by linear_combination -hinj : ζ * w = 1 * w)
  have hG0_re : (G 0).re = 1 / 2 := by
    dsimp only [G]
    rw [hf.isNormalizedAnalytic.deriv_zero, hdslope0, one_div, inv_re, sub_re, one_re]
    have hns_ζ : normSq ζ = 1 := by rw [normSq_eq_norm_sq, hζ, one_pow]
    have hns : normSq (1 - ζ) = 2 * (1 - ζ.re) := by
      have h : normSq (1 - ζ) = 1 - 2 * ζ.re + normSq ζ := by
        simp only [normSq_apply, sub_re, one_re, sub_im, one_im, zero_sub]; ring
      linarith
    have hpos : 0 < 1 - ζ.re := by linarith [normSq_pos.mpr h1ζ]
    rw [hns]; field_simp [hpos.ne']
  have hG_car : IsCaratheodoryOnDisc G := isCaratheodoryOnDisc_iff.mpr
    ⟨(hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).div
      ((_root_.Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hH_diff) hdslope_ne,
      fun w hw ↦ by
        by_cases hw0 : w = 0
        · rw [hw0, hG0_re]; norm_num
        · dsimp only [G]
          rw [dslope_of_ne _ hw0, slope_def_field, hH0, sub_zero, sub_zero]
          simpa [H, div_div_eq_mul_div, mul_div_assoc] using
            re_deriv_mul_div_sub_circle_nonneg hf hw hw0 hζ hζ1⟩
  rcases hG_car.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
  · exact hpos z hz
  · have h0 := congrArg re (hb 0 (mem_ball_self one_pos))
    rw [hG0_re] at h0; simp at h0

/-- For every `f ∈ Complex.IsConvexAnalytic`, nonzero `z ∈ Metric.ball (0 : ℂ) 1`, and `ζ : ℂ` on
the unit circle `‖ζ‖ = 1` with `ζ ≠ 1`, `0 < (deriv f z * (z / (f z - f (ζ * z)))).re`. -/
theorem re_deriv_mul_div_sub_circle_pos {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hζ1 : ζ ≠ 1) :
    0 < (deriv f z * (z / (f z - f (ζ * z)))).re := by
  have hpos := re_deriv_div_dslope_sub_circle_pos hf hz hζ hζ1
  rw [dslope_of_ne _ hz0, slope_def_field] at hpos
  simpa [div_div_eq_mul_div, mul_div_assoc] using hpos

/-- Exponential-angle specialization of `re_deriv_mul_div_sub_circle_pos` for
`a ∈ Set.Ioc (-Real.pi) Real.pi` with `a ≠ 0`. -/
theorem re_deriv_mul_div_sub_exp_pos {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) {a : ℝ}
    (ha : a ∈ Set.Ioc (-Real.pi) Real.pi) (ha0 : a ≠ 0) :
    0 < (deriv f z * (z / (f z - f (Complex.exp ((a : ℂ) * I) * z)))).re := by
  have hsa : Real.sin (a / 2) ≠ 0 := by
    refine sin_ne_zero_of_abs_mem_Ioo (abs_pos.mpr (div_ne_zero ha0 two_ne_zero)) ?_
    rw [abs_div, abs_two, div_lt_iff₀ two_pos, abs_lt]
    exact ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2, Real.pi_pos]⟩
  exact re_deriv_mul_div_sub_circle_pos hf hz hz0 (norm_exp_ofReal_mul_I a)
    (fun h ↦ one_sub_exp_ofReal_mul_I_ne_zero hsa (by rw [h, sub_self]))

end ConvexChordOrientation

end Papers.arxiv_2605_18412
