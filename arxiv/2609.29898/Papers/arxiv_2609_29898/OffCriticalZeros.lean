module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aiken Kazin and Shirali Kadyrov,
"Infinitely Many Off-Critical-Line Zeros of the Tempered Xi Function: A Disproof of Yang's
Conjecture", arXiv:2609.29898 (v1), https://arxiv.org/abs/2609.29898v1. Original paper copyright
(c) 2026 Aiken Kazin and Shirali Kadyrov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_29898.SineKernel
public import TauCeti.Analysis.Complex.FiniteOrder

import Papers.arxiv_2609_29898.FiniteZeroHadamard
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Off-Critical-Line Zeros of the Tempered Xi Function and Disproof of Yang's Conjecture

This module formalizes under standard Lean axioms the entirety, central simplicity, and
order-at-most-one growth of the Fourier sine transform $S(z)$ and Yang's tempered xi function
$\widehat\xi(s)$, the finiteness of real zeros of $S$ (equivalently, critical-line zeros of
$\widehat\xi$), the existence of infinitely many complex and nonreal zeros of $S$ via Hadamard
factorization, the unconditional disproof of Yang's conjecture that every zero of $\widehat\xi$
lies on $\Re s = 1/2$, and the four-fold zero symmetry across the critical line and real axis, from
Aiken Kazin and Shirali Kadyrov, *"Infinitely Many Off-Critical-Line Zeros of the Tempered Xi
Function: A Disproof of Yang's Conjecture"* (`arXiv:2609.29898v1`).

## Main declarations

- `Complex.hasDerivAt_temperedSineTransform`, `Complex.differentiable_temperedSineTransform`,
  `Complex.analyticOnNhd_temperedSineTransform`, `Complex.deriv_temperedSineTransform_zero_re_pos`,
  `Complex.analyticOrderAt_temperedSineTransform_zero`: entirety of $S(z)$, integral formula for
  $S'(z)$, positivity $S'(0) = \int_0^\infty t K(t)\,dt > 0$, and simplicity of the central zero
  $z = 0$.
- `Complex.isBigO_log_sSup_norm_temperedSineTransform`,
  `Complex.orderLE_temperedSineTransform_one`, `Complex.isFiniteOrder_temperedSineTransform`:
  maximum-modulus growth $\log \sup_{|z| \le r} |S(z)| = O(r \log r)$ and growth order at most one.
- `Complex.differentiable_temperedXi`, `Complex.analyticOnNhd_temperedXi`,
  `Complex.orderLE_temperedXi_one`, `Complex.deriv_temperedXi_half`,
  `Complex.analyticOrderAt_temperedXi_half`: entirety, growth order at most one, and simple central
  zero of $\widehat\xi$ at $s = 1/2$.
- `Complex.exists_pos_temperedSineTransform_ofReal_re_pos`,
  `Complex.exists_pos_temperedSineTransform_ofReal_re_neg`,
  `Complex.finite_real_zeros_temperedSineTransform`,
  `Complex.real_zeros_temperedSineTransform_finite_iff_critical_line`,
  `Complex.finite_critical_line_zeros_temperedXi`: eventual sign of $S(y)$ on $\mathbb{R}$ and
  finiteness of real zeros of $S$ and critical-line zeros of $\widehat\xi$.
- `Complex.infinite_zeros_temperedSineTransform`,
  `Complex.infinite_nonreal_zeros_temperedSineTransform`: infinitely many complex and nonreal
  zeros of $S$.
- `Complex.YangConjecture`, `Complex.yangConjecture_def`,
  `Complex.infinite_off_critical_line_zeros_temperedXi`,
  `Complex.temperedXi_off_critical_line_zeros_main`, `Complex.not_yangConjecture`,
  `Complex.exists_off_critical_line_zero_temperedXi`: Yang's conjecture and its disproof via
  infinitely many off-critical-line zeros of $\widehat\xi$.
- `Complex.temperedXi_ofReal_eq_zero_iff`, `Complex.temperedXi_zero_symmetries`,
  `Complex.temperedXi_off_critical_line_zero_quartet`: uniqueness of $s = 1/2$ on the real axis and
  generation of four-element symmetric off-critical-line zero quartets
  $\{s, 1 - s, \overline{s}, 1 - \overline{s}\}$.

## Source correspondence

Anchored to `disproof.tex` (`arXiv:2609.29898v1`):
- Section 1 (`\label{sec:intro}`):
  - Conjecture 1 (`\label{conj:yang}`): `Complex.YangConjecture`, `Complex.yangConjecture_def`,
    `Complex.not_yangConjecture`, `Complex.exists_off_critical_line_zero_temperedXi`
  - Theorem 1 (`\label{thm:main}`): `Complex.infinite_off_critical_line_zeros_temperedXi`,
    `Complex.finite_critical_line_zeros_temperedXi`, `Complex.analyticOrderAt_temperedXi_half`,
    `Complex.temperedXi_off_critical_line_zeros_main`
- Section 2 (`\label{sec:kernel}`):
  - Lemma 2 (`\label{lem:entire}`, `\label{eq:growth}`):
    `Complex.integrableOn_mul_temperedSineKernel_mul_cos`,
    `Complex.hasDerivAt_temperedSineTransform`, `Complex.differentiable_temperedSineTransform`,
    `Complex.analyticOnNhd_temperedSineTransform`, `Complex.deriv_temperedSineTransform`,
    `Complex.deriv_temperedSineTransform_zero`, `Complex.deriv_temperedSineTransform_zero_re_pos`,
    `Complex.deriv_temperedSineTransform_zero_ne_zero`, `Complex.temperedSineTransform_ne_zero`,
    `Complex.analyticOrderAt_temperedSineTransform_zero`,
    `Complex.isBigO_log_sSup_norm_temperedSineTransform`,
    `Complex.orderLE_temperedSineTransform_one`, `Complex.isFiniteOrder_temperedSineTransform`,
    `Complex.differentiable_temperedXi`, `Complex.analyticOnNhd_temperedXi`,
    `Complex.orderLE_temperedXi_one`, `Complex.isFiniteOrder_temperedXi`,
    `Complex.deriv_temperedXi_half`, `Complex.deriv_temperedXi_half_re_pos`,
    `Complex.deriv_temperedXi_half_ne_zero`, `Complex.temperedXi_ne_zero`,
    `Complex.analyticOrderAt_temperedXi_half`
- Section 3 (`\label{sec:realzeros}`):
  - Corollary 1 (`\label{cor:real}`):
    `Complex.exists_pos_temperedSineTransform_ofReal_re_pos`,
    `Complex.exists_pos_temperedSineTransform_ofReal_re_neg`,
    `Complex.finite_real_zeros_temperedSineTransform`,
    `Complex.real_zeros_temperedSineTransform_finite_iff_critical_line`,
    `Complex.finite_critical_line_zeros_temperedXi`
- Section 4 (`\label{sec:complexzeros}`):
  - Lemma 4 (`\label{lem:hadamard}`): `Complex.infinite_zeros_temperedSineTransform`,
    `Complex.infinite_nonreal_zeros_temperedSineTransform`
- Section 5 (`\label{sec:numerics}`, zero symmetries):
  - Symmetric off-critical-line zero generation: `Complex.temperedXi_ofReal_re_pos`,
    `Complex.temperedXi_ofReal_eq_zero_iff`,
    `Complex.im_ne_zero_of_temperedXi_eq_zero_of_re_ne_half`, `Complex.temperedXi_zero_symmetries`,
    `Complex.temperedXi_off_critical_line_zero_quartet`

-/

public section

open Asymptotics Bornology Filter MeasureTheory Set Topology

namespace Papers.arxiv_2609_29898

namespace Complex

open _root_.Complex

/-! ### Trigonometric Exponential Bounds and Entirety of $S(z)$ -/

private lemma norm_exp_mul_ofReal_mul_I_le (w : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (w * (t : ℂ) * Complex.I)‖ ≤ Real.exp (‖w‖ * t) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans_eq ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg ht]

private lemma norm_cos_mul_ofReal_le (w : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.cos (w * (t : ℂ))‖ ≤ Real.exp (‖w‖ * t) := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have h1 := norm_exp_mul_ofReal_mul_I_le w ht
  have h2 : ‖Complex.exp (-(w * (t : ℂ)) * Complex.I)‖ ≤ Real.exp (‖w‖ * t) := by
    simpa only [neg_mul, norm_neg] using norm_exp_mul_ofReal_mul_I_le (-w) ht
  linarith [norm_add_le (Complex.exp (w * (t : ℂ) * Complex.I))
    (Complex.exp (-(w * (t : ℂ)) * Complex.I))]

private lemma norm_sin_mul_ofReal_le (w : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.sin (w * (t : ℂ))‖ ≤ Real.exp (‖w‖ * t) := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have h1 := norm_exp_mul_ofReal_mul_I_le w ht
  have h2 : ‖Complex.exp (-(w * (t : ℂ)) * Complex.I)‖ ≤ Real.exp (‖w‖ * t) := by
    simpa only [neg_mul, norm_neg] using norm_exp_mul_ofReal_mul_I_le (-w) ht
  linarith [norm_sub_le (Complex.exp (-(w * (t : ℂ)) * Complex.I))
    (Complex.exp (w * (t : ℂ) * Complex.I))]

/-- Integrability of $t \mapsto t K(t) \cos(z t)$ on $(0, \infty)$ for every $z \in \mathbb{C}$. -/
theorem integrableOn_mul_temperedSineKernel_mul_cos (z : ℂ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ ((t * Real.temperedSineKernel t : ℝ) : ℂ) * Complex.cos (z * (t : ℂ)))
      (Set.Ioi 0) := by
  have hcont : Continuous
      (fun t : ℝ ↦ ((t * Real.temperedSineKernel t : ℝ) : ℂ) * Complex.cos (z * (t : ℂ))) :=
    (Complex.continuous_ofReal.comp
      (continuous_id.mul Real.contDiff_temperedSineKernel.continuous)).mul
      (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal))
  refine (Real.integrableOn_pow_mul_temperedSineKernel_mul_exp 1 ‖z‖).mono'
    hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t ht
  have ht0 : 0 ≤ t := ht.le
  have hK : 0 ≤ Real.temperedSineKernel t := (Real.temperedSineKernel_pos ht0).le
  have htK : 0 ≤ t * Real.temperedSineKernel t := mul_nonneg ht0 hK
  rw [norm_mul, Complex.norm_of_nonneg htK, pow_one]
  exact mul_le_mul_of_nonneg_left (norm_cos_mul_ofReal_le z ht0) htK

/-- Differentiation under the integral sign for the Fourier sine transform
$S(z) = \int_0^\infty K(t) \sin(z t)\,dt$: at every $z \in \mathbb{C}$, $S$ has complex derivative
$\int_0^\infty t K(t) \cos(z t)\,dt$. -/
theorem hasDerivAt_temperedSineTransform (z : ℂ) :
    HasDerivAt temperedSineTransform
      (∫ t in Set.Ioi (0 : ℝ),
        ((t * Real.temperedSineKernel t : ℝ) : ℂ) * Complex.cos (z * (t : ℂ)))
      z := by
  let F : ℂ → ℝ → ℂ := fun w t ↦
    (Real.temperedSineKernel t : ℂ) * Complex.sin (w * (t : ℂ))
  let dF : ℂ → ℝ → ℂ := fun w t ↦
    ((t * Real.temperedSineKernel t : ℝ) : ℂ) * Complex.cos (w * (t : ℂ))
  let bound : ℝ → ℝ := fun t ↦
    t ^ 1 * Real.temperedSineKernel t * Real.exp ((‖z‖ + 1) * t)
  have hs : Metric.ball z 1 ∈ 𝓝 z := Metric.ball_mem_nhds z zero_lt_one
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun w ↦ (integrableOn_temperedSineKernel_mul_sin w).aestronglyMeasurable
  have hF_int : Integrable (F z) (volume.restrict (Ioi 0)) :=
    integrableOn_temperedSineKernel_mul_sin z
  have hdF_meas : AEStronglyMeasurable (dF z) (volume.restrict (Ioi 0)) :=
    (integrableOn_mul_temperedSineKernel_mul_cos z).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ w ∈ Metric.ball z 1,
      ‖dF w t‖ ≤ bound t := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht w hw
    have ht0 : 0 ≤ t := ht.le
    have hK : 0 ≤ Real.temperedSineKernel t := (Real.temperedSineKernel_pos ht0).le
    have htK : 0 ≤ t * Real.temperedSineKernel t := mul_nonneg ht0 hK
    have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
      have hdist : ‖w - z‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
      linarith [norm_sub_norm_le w z]
    have hexp : Real.exp (‖w‖ * t) ≤ Real.exp ((‖z‖ + 1) * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw_norm ht0)
    dsimp only [dF, bound]
    rw [norm_mul, Complex.norm_of_nonneg htK, pow_one]
    exact mul_le_mul_of_nonneg_left ((norm_cos_mul_ofReal_le w ht0).trans hexp) htK
  have bound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    Real.integrableOn_pow_mul_temperedSineKernel_mul_exp 1 (‖z‖ + 1)
  have h_diff : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ w ∈ Metric.ball z 1,
      HasDerivAt (F · t) (dF w t) w := by
    refine Eventually.of_forall fun t w _ ↦ ?_
    have hlin : HasDerivAt (fun u : ℂ ↦ u * (t : ℂ)) (1 * (t : ℂ)) w :=
      (hasDerivAt_id w).mul_const (t : ℂ)
    have hsin : HasDerivAt (fun u : ℂ ↦ Complex.sin (u * (t : ℂ)))
        (Complex.cos (w * (t : ℂ)) * (1 * (t : ℂ))) w :=
      hlin.csin
    refine (hsin.const_mul (Real.temperedSineKernel t : ℂ)).congr_deriv ?_
    dsimp only [dF]
    push_cast
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hdF_meas
    h_bound bound_int h_diff).2
  rwa [← funext temperedSineTransform_def] at hmain

/-- Complex differentiability (entirety) of `Complex.temperedSineTransform` on $\mathbb{C}$. -/
@[fun_prop]
theorem differentiable_temperedSineTransform : Differentiable ℂ temperedSineTransform :=
  fun z ↦ (hasDerivAt_temperedSineTransform z).differentiableAt

/-- Global complex analyticity of `Complex.temperedSineTransform` on $\mathbb{C}$. -/
theorem analyticOnNhd_temperedSineTransform :
    AnalyticOnNhd ℂ temperedSineTransform Set.univ :=
  fun z _ ↦ differentiable_temperedSineTransform.analyticAt z

/-- Integral representation $S'(z) = \int_0^\infty t K(t) \cos(z t)\,dt$ for all
$z \in \mathbb{C}$. -/
theorem deriv_temperedSineTransform (z : ℂ) :
    deriv temperedSineTransform z =
      ∫ t in Set.Ioi (0 : ℝ),
        ((t * Real.temperedSineKernel t : ℝ) : ℂ) * Complex.cos (z * (t : ℂ)) :=
  (hasDerivAt_temperedSineTransform z).deriv

/-- Central derivative formula $S'(0) = \int_0^\infty t K(t)\,dt$. -/
theorem deriv_temperedSineTransform_zero :
    deriv temperedSineTransform 0 =
      ((∫ t in Set.Ioi (0 : ℝ), t * Real.temperedSineKernel t : ℝ) : ℂ) := by
  rw [deriv_temperedSineTransform 0]
  exact (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp).trans integral_complex_ofReal

/-- Strict positivity $\Re S'(0) > 0$ of the central derivative of $S$. -/
theorem deriv_temperedSineTransform_zero_re_pos :
    0 < (deriv temperedSineTransform 0).re := by
  rw [deriv_temperedSineTransform_zero, Complex.ofReal_re]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ t * Real.temperedSineKernel t := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    exact mul_nonneg ht.le (Real.temperedSineKernel_pos ht.le).le
  have hint : IntegrableOn (fun t : ℝ ↦ t * Real.temperedSineKernel t) (Ioi 0) := by
    simpa only [pow_one, zero_mul, Real.exp_zero, mul_one] using
      Real.integrableOn_pow_mul_temperedSineKernel_mul_exp 1 0
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsupp : (Function.support fun t : ℝ ↦ t * Real.temperedSineKernel t) ∩ Ioi 0 = Ioi 0 :=
    Set.inter_eq_self_of_subset_right fun t ht ↦
      (mul_pos ht (Real.temperedSineKernel_pos ht.le)).ne'
  rw [hsupp]
  simp

/-- Nonvanishing $S'(0) \ne 0$ of the derivative at the origin. -/
theorem deriv_temperedSineTransform_zero_ne_zero :
    deriv temperedSineTransform 0 ≠ 0 :=
  fun h ↦ deriv_temperedSineTransform_zero_re_pos.ne' (by rw [h, zero_re])

/-- Global nonvanishing $S \ne 0$ as a function on $\mathbb{C}$. -/
theorem temperedSineTransform_ne_zero : temperedSineTransform ≠ 0 :=
  fun h ↦ deriv_temperedSineTransform_zero_ne_zero (by rw [h, deriv_zero, Pi.zero_apply])

/-- Simplicity of the central zero of $S$ at $z = 0$: $\mathrm{ord}_0(S) = 1$. -/
theorem analyticOrderAt_temperedSineTransform_zero :
    analyticOrderAt temperedSineTransform 0 = 1 :=
  (differentiable_temperedSineTransform.analyticAt 0).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    temperedSineTransform_zero deriv_temperedSineTransform_zero_ne_zero

/-! ### Maximum-Modulus Growth Bound and Order at Most One for $S(z)$ -/

/-- Elementary Young-type exponent bound: for every $B > 0$ and $t \in \mathbb{R}$,
$B t - \pi e^{2 t} \le \frac{B}{2} \log B$. -/
private lemma mul_sub_pi_exp_two_le_half_mul_log {B : ℝ} (hB : 0 < B) (t : ℝ) :
    B * t - Real.pi * Real.exp (2 * t) ≤ (B / 2) * Real.log B := by
  let u : ℝ := 2 * Real.pi * Real.exp (2 * t) / B
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hlog_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  have hlog_eq : Real.log u = Real.log (2 * Real.pi) + 2 * t - Real.log B := by
    dsimp only [u]
    rw [Real.log_div (by positivity) hB.ne', Real.log_mul h2pi_pos.ne' (Real.exp_pos _).ne',
      Real.log_exp]
  have hlog_2pi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.two_le_pi])
  have hlin : 2 * t - Real.log B ≤ 2 * Real.pi * Real.exp (2 * t) / B := by
    dsimp only [u] at hlog_le
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlin (half_pos hB).le
  have hdiv : (B / 2) * (2 * Real.pi * Real.exp (2 * t) / B) = Real.pi * Real.exp (2 * t) := by
    field_simp [hB.ne']
  linarith

/-- Uniform closed-disk bound on `temperedSineTransform`: there exists $M_1 \ge 1$ such that for
every $r \ge 0$ and $z \in \overline{B}(0, r)$,
$\|S(z)\| \le M_1 \exp\bigl(\frac{r + 11/2}{2} \log(r + 11/2)\bigr)$. -/
private lemma exists_norm_temperedSineTransform_le_on_closedBall :
    ∃ M₁ : ℝ, 1 ≤ M₁ ∧ ∀ r : ℝ, 0 ≤ r → ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      ‖temperedSineTransform z‖ ≤
        M₁ * Real.exp (((r + 11 / 2) / 2) * Real.log (r + 11 / 2)) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := Real.exists_abs_iteratedDeriv_temperedSineKernel_le 0
  let I₀ : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-t)
  let M₁ : ℝ := max (C₀ * I₀) 1
  refine ⟨M₁, le_max_right _ _, fun r hr z hz ↦ ?_⟩
  let B : ℝ := r + 11 / 2
  have hB : 0 < B := by dsimp only [B]; linarith
  have hz_norm : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  rw [temperedSineTransform_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_dom : IntegrableOn
      (fun t : ℝ ↦ C₀ * Real.exp ((B / 2) * Real.log B) * Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul (C₀ * Real.exp ((B / 2) * Real.log B))
  have hle : ∫ t in Ioi (0 : ℝ), ‖(Real.temperedSineKernel t : ℂ) * Complex.sin (z * (t : ℂ))‖ ≤
      ∫ t in Ioi (0 : ℝ), C₀ * Real.exp ((B / 2) * Real.log B) * Real.exp (-t) := by
    refine setIntegral_mono_on (integrableOn_temperedSineKernel_mul_sin z).norm hint_dom
      measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.le
    have hK_pos : 0 ≤ Real.temperedSineKernel t := (Real.temperedSineKernel_pos ht0).le
    have hK_le : Real.temperedSineKernel t ≤
        C₀ * Real.exp ((9 / 2) * t - Real.pi * Real.exp (2 * t)) := by
      have h := hb₀ t ht0
      rwa [iteratedDeriv_zero, Nat.cast_zero, mul_zero, add_zero, abs_of_nonneg hK_pos] at h
    have hsin_le : ‖Complex.sin (z * (t : ℂ))‖ ≤ Real.exp (r * t) :=
      (norm_sin_mul_ofReal_le z ht0).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz_norm ht0))
    rw [norm_mul, Complex.norm_of_nonneg hK_pos]
    calc
      Real.temperedSineKernel t * ‖Complex.sin (z * (t : ℂ))‖
        ≤ C₀ * Real.exp ((9 / 2) * t - Real.pi * Real.exp (2 * t)) * Real.exp (r * t) :=
          mul_le_mul hK_le hsin_le (norm_nonneg _) (by positivity)
      _ = C₀ * Real.exp ((B * t - Real.pi * Real.exp (2 * t)) - t) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          dsimp only [B]
          ring
      _ ≤ C₀ * Real.exp ((B / 2) * Real.log B - t) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (sub_le_sub_right (mul_sub_pi_exp_two_le_half_mul_log hB t) t))
            hC₀.le
      _ = C₀ * Real.exp ((B / 2) * Real.log B) * Real.exp (-t) := by
          rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
  refine hle.trans ?_
  rw [integral_const_mul]
  calc
    C₀ * Real.exp ((B / 2) * Real.log B) * I₀
      = (C₀ * I₀) * Real.exp ((B / 2) * Real.log B) := by ring
    _ ≤ M₁ * Real.exp ((B / 2) * Real.log B) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- Logarithmic maximum-modulus growth bound
$\log \sup_{|z| \le r} \|S(z)\| = O(r \log r)$ as $r \to +\infty$. -/
theorem isBigO_log_sSup_norm_temperedSineTransform :
    (fun r : ℝ ↦
        Real.log (sSup ((fun z : ℂ ↦ ‖temperedSineTransform z‖) '' Metric.closedBall 0 r)))
      =O[Filter.atTop]
      (fun r : ℝ ↦ r * Real.log r) := by
  obtain ⟨M₁, hM₁, hbound⟩ := exists_norm_temperedSineTransform_le_on_closedBall
  let d₀ : ℝ := ‖deriv temperedSineTransform 0‖
  have hd₀ : 0 < d₀ := norm_pos_iff.mpr deriv_temperedSineTransform_zero_ne_zero
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := Real.log M₁ / (6 * Real.log 2) + 2
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max 6 (1 / d₀))] with r hr
  have hr6 : 6 ≤ r := (le_max_left _ _).trans hr
  have hrd : 1 / d₀ ≤ r := (le_max_right _ _).trans hr
  have hr_pos : 0 < r := by linarith
  let S_r : Set ℝ := (fun z : ℂ ↦ ‖temperedSineTransform z‖) '' Metric.closedBall 0 r
  let B : ℝ := r + 11 / 2
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have hSr_ne : S_r.Nonempty :=
    (Metric.nonempty_closedBall.mpr hr_pos.le).image _
  have hSr_bdd : BddAbove S_r :=
    ⟨M₁ * Real.exp ((B / 2) * Real.log B), by
      rintro _ ⟨z, hz, rfl⟩
      exact hbound r hr_pos.le z hz⟩
  have hMr_upper : sSup S_r ≤ M₁ * Real.exp ((B / 2) * Real.log B) := by
    refine csSup_le hSr_ne ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hbound r hr_pos.le z hz
  have h1_le_Mr : 1 ≤ sSup S_r := by
    have hcauchy : d₀ ≤ sSup S_r / r :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos
        differentiable_temperedSineTransform.diffContOnCl fun z hz ↦
          le_csSup hSr_bdd ⟨z, Metric.sphere_subset_closedBall hz, rfl⟩
    have hdr : d₀ * r ≤ sSup S_r := (le_div_iff₀ hr_pos).mp hcauchy
    have h1_le_dr : 1 ≤ d₀ * r := by
      have h := mul_le_mul_of_nonneg_left hrd hd₀.le
      rwa [mul_one_div_cancel hd₀.ne'] at h
    exact h1_le_dr.trans hdr
  have hMr_pos : 0 < sSup S_r := zero_lt_one.trans_le h1_le_Mr
  have hlog_nonneg : 0 ≤ Real.log (sSup S_r) := Real.log_nonneg h1_le_Mr
  have hlog_Mr_le : Real.log (sSup S_r) ≤ Real.log M₁ + (B / 2) * Real.log B := by
    calc
      Real.log (sSup S_r)
        ≤ Real.log (M₁ * Real.exp ((B / 2) * Real.log B)) :=
          Real.log_le_log hMr_pos hMr_upper
      _ = Real.log M₁ + (B / 2) * Real.log B := by
          rw [Real.log_mul (zero_lt_one.trans_le hM₁).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hB_le_two_r : B ≤ 2 * r := by dsimp only [B]; linarith
  have hB_le_sq : B ≤ r ^ 2 := by nlinarith
  have hlogB_nonneg : 0 ≤ Real.log B := Real.log_nonneg (by dsimp only [B]; linarith)
  have hlogB_le : Real.log B ≤ 2 * Real.log r := by
    calc
      Real.log B ≤ Real.log (r ^ 2) := Real.log_le_log hB_pos hB_le_sq
      _ = 2 * Real.log r := by rw [Real.log_pow]; norm_num
  have hlogr_ge : Real.log 2 ≤ Real.log r := Real.log_le_log zero_lt_two (by linarith)
  have hlogr_pos : 0 < Real.log r := hlog2.trans_le hlogr_ge
  have h6_le_rlogr : 6 * Real.log 2 ≤ r * Real.log r :=
    mul_le_mul hr6 hlogr_ge hlog2.le hr_pos.le
  have hconst_le : Real.log M₁ ≤ (Real.log M₁ / (6 * Real.log 2)) * (r * Real.log r) := by
    have hlogM₁_nonneg : 0 ≤ Real.log M₁ := Real.log_nonneg hM₁
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h6_le_rlogr hlogM₁_nonneg
  have hBterm_le : (B / 2) * Real.log B ≤ 2 * (r * Real.log r) := by
    calc
      (B / 2) * Real.log B ≤ r * Real.log B :=
        mul_le_mul_of_nonneg_right (by linarith) hlogB_nonneg
      _ ≤ r * (2 * Real.log r) := mul_le_mul_of_nonneg_left hlogB_le hr_pos.le
      _ = 2 * (r * Real.log r) := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg hlog_nonneg, Real.norm_eq_abs,
    abs_of_pos (mul_pos hr_pos hlogr_pos)]
  dsimp only [S_r, C]
  linarith

/-- The entire Fourier sine transform $S(z)$ has growth order at most one. -/
theorem orderLE_temperedSineTransform_one : TauCeti.OrderLE temperedSineTransform 1 := by
  rw [TauCeti.orderLE_def]
  intro A' hA'
  obtain ⟨C, hC_pos, hO⟩ := isBigO_log_sSup_norm_temperedSineTransform.exists_pos
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hO
  obtain ⟨R₁, hR₁⟩ := hO
  have hδ : 0 < A' - 1 := sub_pos.mpr hA'
  have hlittle := (isLittleO_log_rpow_atTop hδ).def (inv_pos.mpr hC_pos)
  rw [Filter.eventually_atTop] at hlittle
  obtain ⟨R₂, hR₂⟩ := hlittle
  let R : ℝ := max (max R₁ R₂) 2
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_cobounded_le_norm R] with z hz
  have hR_ge2 : 2 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hR_ge1 : R₁ ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_left _ _)).trans hz
  have hR_ge2' : R₂ ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hz
  have hz_pos : 0 < ‖z‖ := by linarith
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
  by_cases hSz : ‖temperedSineTransform z‖ = 0
  · rw [hSz]
    exact (Real.exp_pos _).le
  · have hSz_pos : 0 < ‖temperedSineTransform z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hSz)
    let S_z : Set ℝ := (fun w : ℂ ↦ ‖temperedSineTransform w‖) '' Metric.closedBall 0 ‖z‖
    have hSz_bdd : BddAbove S_z :=
      ((isCompact_closedBall (0 : ℂ) ‖z‖).image
        differentiable_temperedSineTransform.continuous.norm).bddAbove
    have hle_sup : ‖temperedSineTransform z‖ ≤ sSup S_z :=
      le_csSup hSz_bdd ⟨z, by simp [Metric.mem_closedBall], rfl⟩
    have hsup_pos : 0 < sSup S_z := hSz_pos.trans_le hle_sup
    have hlog_sup : Real.log (sSup S_z) ≤ C * (‖z‖ * Real.log ‖z‖) := by
      have h := hR₁ ‖z‖ hR_ge1
      have hlogz_pos : 0 < Real.log ‖z‖ := Real.log_pos (by linarith)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hz_pos hlogz_pos)] at h
      exact (le_abs_self _).trans h
    have hClog_le : C * Real.log ‖z‖ ≤ ‖z‖ ^ (A' - 1) := by
      have h := hR₂ ‖z‖ hR_ge2'
      have hlogz_nonneg : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg hlogz_nonneg, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hz_pos _)] at h
      have hm := mul_le_mul_of_nonneg_left h hC_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at hm
    have hCrlog_le : C * (‖z‖ * Real.log ‖z‖) ≤ ‖z‖ ^ A' := by
      calc
        C * (‖z‖ * Real.log ‖z‖) = ‖z‖ * (C * Real.log ‖z‖) := by ring
        _ ≤ ‖z‖ * ‖z‖ ^ (A' - 1) := mul_le_mul_of_nonneg_left hClog_le hz_pos.le
        _ = ‖z‖ ^ (1 : ℝ) * ‖z‖ ^ (A' - 1) := by rw [Real.rpow_one]
        _ = ‖z‖ ^ A' := by rw [← Real.rpow_add hz_pos, add_sub_cancel]
    calc
      ‖temperedSineTransform z‖ ≤ sSup S_z := hle_sup
      _ = Real.exp (Real.log (sSup S_z)) := (Real.exp_log hsup_pos).symm
      _ ≤ Real.exp (‖z‖ ^ A') := Real.exp_le_exp.mpr (hlog_sup.trans hCrlog_le)

/-- The entire Fourier sine transform $S(z)$ has finite growth order. -/
theorem isFiniteOrder_temperedSineTransform : TauCeti.IsFiniteOrder temperedSineTransform :=
  orderLE_temperedSineTransform_one.isFiniteOrder

/-! ### Entirety, Order at Most One, and Simple Central Zero of $\widehat\xi(s)$ -/

/-- Complex differentiability (entirety) of Yang's tempered xi function $\widehat\xi(s)$ on
$\mathbb{C}$. -/
@[fun_prop]
theorem differentiable_temperedXi : Differentiable ℂ temperedXi := by
  rw [funext temperedXi_eq_I_mul_temperedSineTransform]
  fun_prop

/-- Global complex analyticity of Yang's tempered xi function $\widehat\xi(s)$ on $\mathbb{C}$. -/
theorem analyticOnNhd_temperedXi : AnalyticOnNhd ℂ temperedXi Set.univ :=
  fun s _ ↦ differentiable_temperedXi.analyticAt s

/-- Yang's tempered xi function $\widehat\xi(s)$ has growth order at most one. -/
theorem orderLE_temperedXi_one : TauCeti.OrderLE temperedXi 1 := by
  have heq : temperedXi = fun s : ℂ ↦
      Complex.I * temperedSineTransform ((-Complex.I) * s + Complex.I / 2) := by
    ext s
    rw [temperedXi_eq_I_mul_temperedSineTransform]
    congr 2
    ring
  rw [heq]
  exact (orderLE_temperedSineTransform_one.comp_mul_add (-Complex.I) (Complex.I / 2)).const_mul
    Complex.I

/-- Yang's tempered xi function $\widehat\xi(s)$ has finite growth order. -/
theorem isFiniteOrder_temperedXi : TauCeti.IsFiniteOrder temperedXi :=
  orderLE_temperedXi_one.isFiniteOrder

/-- Central derivative identity $\widehat\xi'(1/2) = S'(0)$. -/
theorem deriv_temperedXi_half :
    deriv temperedXi (1 / 2) = deriv temperedSineTransform 0 := by
  have hlin : HasDerivAt (fun s : ℂ ↦ -Complex.I * (s - 1 / 2)) (-Complex.I) (1 / 2) := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (1 / 2 : ℂ)).sub_const (1 / 2 : ℂ)).const_mul (-Complex.I)
  have hS0 : HasDerivAt temperedSineTransform (deriv temperedSineTransform 0)
      (-Complex.I * ((1 / 2 : ℂ) - 1 / 2)) := by
    simpa only [sub_self, mul_zero] using
      (hasDerivAt_temperedSineTransform 0).congr_deriv (deriv_temperedSineTransform 0).symm
  have hcomp : HasDerivAt (fun s : ℂ ↦ Complex.I * temperedSineTransform (-Complex.I * (s - 1 / 2)))
      (deriv temperedSineTransform 0) (1 / 2) := by
    refine ((hS0.comp (1 / 2) hlin).const_mul Complex.I).congr_deriv ?_
    linear_combination -(deriv temperedSineTransform 0) * Complex.I_sq
  rw [← funext temperedXi_eq_I_mul_temperedSineTransform] at hcomp
  exact hcomp.deriv

/-- Strict positivity $\Re \widehat\xi'(1/2) > 0$ of the central derivative of $\widehat\xi$. -/
theorem deriv_temperedXi_half_re_pos : 0 < (deriv temperedXi (1 / 2)).re := by
  rw [deriv_temperedXi_half]
  exact deriv_temperedSineTransform_zero_re_pos

/-- Nonvanishing $\widehat\xi'(1/2) \ne 0$ of the derivative of $\widehat\xi$ at $s = 1/2$. -/
theorem deriv_temperedXi_half_ne_zero : deriv temperedXi (1 / 2) ≠ 0 := by
  rw [deriv_temperedXi_half]
  exact deriv_temperedSineTransform_zero_ne_zero

/-- Global nonvanishing $\widehat\xi \ne 0$ as a function on $\mathbb{C}$. -/
theorem temperedXi_ne_zero : temperedXi ≠ 0 :=
  fun h ↦ deriv_temperedXi_half_ne_zero (by rw [h, deriv_zero, Pi.zero_apply])

/-- Simplicity of the central zero of $\widehat\xi$ at $s = 1/2$:
$\mathrm{ord}_{1/2}(\widehat\xi) = 1$. -/
theorem analyticOrderAt_temperedXi_half : analyticOrderAt temperedXi (1 / 2) = 1 :=
  (differentiable_temperedXi.analyticAt (1 / 2)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    temperedXi_half deriv_temperedXi_half_ne_zero

/-! ### Only Finitely Many Real Zeros of $S$ and Critical-Line Zeros of $\widehat\xi$ -/

/-- Eventual strict positivity along $+\infty$: there exists $Y > 0$ such that $\Re S(y) > 0$ for
every real $y > Y$. -/
theorem exists_pos_temperedSineTransform_ofReal_re_pos :
    ∃ Y > 0, ∀ y : ℝ, Y < y → 0 < (temperedSineTransform (y : ℂ)).re := by
  let B : ℝ := ∫ t in Ioi (0 : ℝ), ‖iteratedDeriv 2 Real.temperedSineKernel t‖
  have hB_nonneg : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
  have hK0 : 0 < Real.temperedSineKernel 0 := Real.temperedSineKernel_zero_pos
  refine ⟨B / Real.temperedSineKernel 0 + 1, by positivity, fun y hy ↦ ?_⟩
  have hy_gt : B / Real.temperedSineKernel 0 < y := by linarith
  have hy_pos : 0 < y := (div_nonneg hB_nonneg hK0.le).trans_lt hy_gt
  have hBK : B < y * Real.temperedSineKernel 0 := (div_lt_iff₀ hK0).mp hy_gt
  rw [temperedSineTransform_ofReal_re_eq_div_sub hy_pos.ne']
  have hint_le :
      ∫ t in Ioi (0 : ℝ), iteratedDeriv 2 Real.temperedSineKernel t * Real.sin (y * t) ≤ B := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on
        (Real.integrableOn_iteratedDeriv_temperedSineKernel_mul_sin 2 y).norm
        (Real.integrableOn_iteratedDeriv_temperedSineKernel 2).norm measurableSet_Ioi fun t _ ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hrem_le :
      (1 / y ^ 2) *
          (∫ t in Ioi (0 : ℝ), iteratedDeriv 2 Real.temperedSineKernel t * Real.sin (y * t)) ≤
        B / y ^ 2 := by
    rw [show B / y ^ 2 = (1 / y ^ 2) * B by ring]
    exact mul_le_mul_of_nonneg_left hint_le (by positivity)
  have hpos_diff : 0 < Real.temperedSineKernel 0 / y - B / y ^ 2 := by
    have heq : Real.temperedSineKernel 0 / y - B / y ^ 2 =
        (Real.temperedSineKernel 0 * y - B) / y ^ 2 := by
      field_simp [hy_pos.ne']
    rw [heq]
    exact div_pos (by linarith) (sq_pos_of_pos hy_pos)
  linarith

/-- Eventual strict negativity along $-\infty$: there exists $Y > 0$ such that $\Re S(y) < 0$ for
every real $y < -Y$. -/
theorem exists_pos_temperedSineTransform_ofReal_re_neg :
    ∃ Y > 0, ∀ y : ℝ, y < -Y → (temperedSineTransform (y : ℂ)).re < 0 := by
  obtain ⟨Y, hY, hpos⟩ := exists_pos_temperedSineTransform_ofReal_re_pos
  refine ⟨Y, hY, fun y hy ↦ ?_⟩
  have hny : Y < -y := by linarith
  have hp := hpos (-y) hny
  rw [ofReal_neg, temperedSineTransform_neg, neg_re] at hp
  linarith

/-- The Fourier sine transform $S$ has only finitely many real zeros. -/
theorem finite_real_zeros_temperedSineTransform :
    {y : ℝ | temperedSineTransform (y : ℂ) = 0}.Finite := by
  obtain ⟨Y, _, hpos⟩ := exists_pos_temperedSineTransform_ofReal_re_pos
  have hfin_ball :
      (Metric.closedBall (0 : ℂ) Y ∩
        Function.support (MeromorphicOn.divisor temperedSineTransform Set.univ)).Finite :=
    MeromorphicOn.divisor_finite_inter_support_of_isCompact
      (isCompact_closedBall (0 : ℂ) Y) (Set.subset_univ _) Subset.rfl
  rw [← Set.finite_image_iff Complex.ofReal_injective.injOn]
  refine hfin_ball.subset ?_
  rintro z ⟨y, hy0, rfl⟩
  simp only [mem_ofPred_eq] at hy0
  have hy_le : y ≤ Y := by
    by_contra hnot
    have hp := hpos y (lt_of_not_ge hnot)
    rw [hy0, zero_re] at hp
    exact lt_irrefl 0 hp
  have hny_le : -Y ≤ y := by
    by_contra hnot
    have hp := hpos (-y) (by linarith)
    rw [ofReal_neg, temperedSineTransform_neg, hy0, neg_zero, zero_re] at hp
    exact lt_irrefl 0 hp
  have hmem_ball : (y : ℂ) ∈ Metric.closedBall (0 : ℂ) Y := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨hny_le, hy_le⟩
  have han := differentiable_temperedSineTransform.analyticAt (y : ℂ)
  have htop : analyticOrderAt temperedSineTransform (y : ℂ) ≠ ⊤ :=
    mt (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (y : ℂ)
      differentiable_temperedSineTransform.analyticAt).mp temperedSineTransform_ne_zero
  have hord_ne : analyticOrderNatAt temperedSineTransform (y : ℂ) ≠ 0 := by
    rw [← Nat.cast_ne_zero (R := ℕ∞), Nat.cast_analyticOrderNatAt htop,
      han.analyticOrderAt_ne_zero]
    exact hy0
  refine ⟨hmem_ball, ?_⟩
  rw [Function.mem_support, MeromorphicOn.divisor_eq_analyticOrderNatAt
    analyticOnNhd_temperedSineTransform.meromorphicOn han (Set.mem_univ _)]
  exact Int.natCast_ne_zero.mpr hord_ne

private lemma criticalLineMap_injective :
    Function.Injective (fun y : ℝ ↦ (1 / 2 : ℂ) + Complex.I * (y : ℂ)) := by
  intro y₁ y₂ h
  have hmul : Complex.I * (y₁ : ℂ) = Complex.I * (y₂ : ℂ) := add_left_cancel h
  exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hmul)

private lemma image_real_zeros_temperedSineTransform :
    (fun y : ℝ ↦ (1 / 2 : ℂ) + Complex.I * (y : ℂ)) ''
        {y : ℝ | temperedSineTransform (y : ℂ) = 0} =
      {s : ℂ | temperedXi s = 0 ∧ s.re = 1 / 2} := by
  ext s
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy0, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [temperedXi_half_add_I_mul, hy0, mul_zero]
    · simp
  · rintro ⟨hs0, hs_re⟩
    refine ⟨s.im, ?_, ?_⟩
    · have hs_eq : (1 / 2 : ℂ) + Complex.I * (s.im : ℂ) = s := by
        conv_rhs => rw [← Complex.re_add_im s, hs_re]
        push_cast
        ring
      have hI : Complex.I * temperedSineTransform (s.im : ℂ) = 0 := by
        rw [← temperedXi_half_add_I_mul, hs_eq, hs0]
      exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
    · conv_rhs => rw [← Complex.re_add_im s, hs_re]
      push_cast
      ring

/-- Equivalence between finiteness of real zeros of $S$ and finiteness of critical-line zeros of
$\widehat\xi$. -/
theorem real_zeros_temperedSineTransform_finite_iff_critical_line :
    {y : ℝ | temperedSineTransform (y : ℂ) = 0}.Finite ↔
      {s : ℂ | temperedXi s = 0 ∧ s.re = 1 / 2}.Finite := by
  rw [← image_real_zeros_temperedSineTransform,
    Set.finite_image_iff criticalLineMap_injective.injOn]

/-- Yang's tempered xi function $\widehat\xi$ has only finitely many zeros on the critical line
$\Re s = 1/2$. -/
theorem finite_critical_line_zeros_temperedXi :
    {s : ℂ | temperedXi s = 0 ∧ s.re = 1 / 2}.Finite :=
  real_zeros_temperedSineTransform_finite_iff_critical_line.mp
    finite_real_zeros_temperedSineTransform

/-! ### Infinitely Many Complex and Nonreal Zeros of $S$ via Hadamard Factorization -/

/-- The entire Fourier sine transform $S$ has infinitely many distinct zeros in $\mathbb{C}$. -/
theorem infinite_zeros_temperedSineTransform :
    {z : ℂ | temperedSineTransform z = 0}.Infinite :=
  infinite_zeros_of_orderLE_one_of_tendsto_real_zero
    differentiable_temperedSineTransform
    temperedSineTransform_ne_zero
    orderLE_temperedSineTransform_one
    tendsto_temperedSineTransform_ofReal_atTop
    tendsto_temperedSineTransform_ofReal_atBot

/-- The entire Fourier sine transform $S$ has infinitely many distinct nonreal zeros in
$\mathbb{C}$. -/
theorem infinite_nonreal_zeros_temperedSineTransform :
    {z : ℂ | temperedSineTransform z = 0 ∧ z.im ≠ 0}.Infinite := by
  have hreal_fin : {z : ℂ | temperedSineTransform z = 0 ∧ z.im = 0}.Finite := by
    refine (finite_real_zeros_temperedSineTransform.image Complex.ofReal).subset ?_
    rintro z ⟨hz0, hzim⟩
    refine ⟨z.re, ?_, ?_⟩
    · have hzeq : (z.re : ℂ) = z := by
        conv_rhs => rw [← Complex.re_add_im z, hzim]
        simp
      simpa only [mem_ofPred_eq, hzeq] using hz0
    · conv_rhs => rw [← Complex.re_add_im z, hzim]
      simp
  refine (infinite_zeros_temperedSineTransform.sdiff hreal_fin).mono ?_
  rintro z ⟨hz0, hnot⟩
  exact ⟨hz0, fun hzim ↦ hnot ⟨hz0, hzim⟩⟩

/-! ### Disproof of Yang's Conjecture and Off-Critical-Line Zeros of $\widehat\xi$ -/

/-- Yang's conjecture (X.-J. Yang, *Fractals* 32 (2024), 2340116): every complex zero of the
tempered xi function $\widehat\xi(s)$ lies on the critical line $\Re s = 1/2$. -/
def YangConjecture : Prop :=
  ∀ s : ℂ, temperedXi s = 0 → s.re = 1 / 2

/-- Definitional unfolding of `Complex.YangConjecture`. -/
theorem yangConjecture_def :
    YangConjecture ↔ ∀ s : ℂ, temperedXi s = 0 → s.re = 1 / 2 :=
  Iff.rfl

/-- Yang's tempered xi function $\widehat\xi$ has infinitely many distinct zeros off the critical
line $\Re s = 1/2$. -/
theorem infinite_off_critical_line_zeros_temperedXi :
    {s : ℂ | temperedXi s = 0 ∧ s.re ≠ 1 / 2}.Infinite := by
  have hinj : Function.Injective (fun z : ℂ ↦ (1 / 2 : ℂ) + Complex.I * z) := fun z₁ z₂ h ↦
    mul_left_cancel₀ Complex.I_ne_zero (add_left_cancel h)
  refine (infinite_nonreal_zeros_temperedSineTransform.image hinj.injOn).mono ?_
  rintro s ⟨z, ⟨hz0, hzim⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [temperedXi_half_add_I_mul, hz0, mul_zero]
  · intro hre
    have him0 : z.im = 0 := by
      simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self', mul_re,
        I_re, zero_mul, I_im, one_mul, zero_sub] at hre
      linarith
    exact hzim him0

/-- Combined main theorem on the zero locus of Yang's tempered xi function $\widehat\xi$:
$\widehat\xi$ has infinitely many distinct zeros with $\Re s \ne 1/2$, only finitely many zeros on
the critical line $\Re s = 1/2$, and a simple zero at $s = 1/2$. -/
theorem temperedXi_off_critical_line_zeros_main :
    {s : ℂ | temperedXi s = 0 ∧ s.re ≠ 1 / 2}.Infinite ∧
      {s : ℂ | temperedXi s = 0 ∧ s.re = 1 / 2}.Finite ∧
      temperedXi (1 / 2) = 0 ∧
      deriv temperedXi (1 / 2) ≠ 0 ∧
      analyticOrderAt temperedXi (1 / 2) = 1 :=
  ⟨infinite_off_critical_line_zeros_temperedXi,
    finite_critical_line_zeros_temperedXi,
    temperedXi_half,
    deriv_temperedXi_half_ne_zero,
    analyticOrderAt_temperedXi_half⟩

/-- Existence of a complex zero of $\widehat\xi$ off the critical line $\Re s = 1/2$. -/
theorem exists_off_critical_line_zero_temperedXi :
    ∃ s : ℂ, temperedXi s = 0 ∧ s.re ≠ 1 / 2 :=
  infinite_off_critical_line_zeros_temperedXi.nonempty

/-- Unconditional disproof of Yang's conjecture: not every complex zero of $\widehat\xi$ lies on
the critical line $\Re s = 1/2$. -/
theorem not_yangConjecture : ¬ YangConjecture := by
  rw [yangConjecture_def]
  obtain ⟨s, hs0, hs_re⟩ := exists_off_critical_line_zero_temperedXi
  exact fun h ↦ hs_re (h s hs0)

/-! ### Real-Axis Uniqueness and Four-Fold Symmetric Off-Critical-Line Zero Quartets -/

/-- Strict positivity $\Re \widehat\xi(x) > 0$ on the real half-line $x > 1/2$. -/
theorem temperedXi_ofReal_re_pos {x : ℝ} (hx : 1 / 2 < x) :
    0 < (temperedXi (x : ℂ)).re := by
  let u : ℝ := x - 1 / 2
  have hu : 0 < u := sub_pos.mpr hx
  have hx_eq : (x : ℂ) = 1 / 2 + (u : ℂ) := by
    dsimp only [u]
    push_cast
    ring
  have hreal : temperedXi (1 / 2 + (u : ℂ)) =
      ((∫ t in Ioi (0 : ℝ), Real.temperedSineKernel t * Real.sinh (u * t) : ℝ) : ℂ) := by
    rw [temperedXi_half_add]
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans integral_complex_ofReal
    rw [Complex.ofReal_mul, Complex.ofReal_sinh, Complex.ofReal_mul]
  rw [hx_eq, hreal, Complex.ofReal_re]
  have hsinh_pos {v : ℝ} (hv : 0 < v) : 0 < Real.sinh v := by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-v) < Real.exp v := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ Real.temperedSineKernel t * Real.sinh (u * t) := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    exact mul_nonneg (Real.temperedSineKernel_pos ht.le).le (hsinh_pos (mul_pos hu ht)).le
  have hint : IntegrableOn
      (fun t : ℝ ↦ Real.temperedSineKernel t * Real.sinh (u * t)) (Ioi 0) := by
    have hc := integrableOn_temperedSineKernel_mul_sinh (u : ℂ)
    have hre : IntegrableOn
        (fun t : ℝ ↦ ((Real.temperedSineKernel t : ℂ) * Complex.sinh ((u : ℂ) * (t : ℂ))).re)
        (Ioi 0) :=
      Complex.reCLM.integrable_comp hc
    refine hre.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsupp :
      (Function.support fun t : ℝ ↦ Real.temperedSineKernel t * Real.sinh (u * t)) ∩ Ioi 0 =
        Ioi 0 :=
    Set.inter_eq_self_of_subset_right fun t ht ↦
      (mul_pos (Real.temperedSineKernel_pos ht.le) (hsinh_pos (mul_pos hu ht))).ne'
  rw [hsupp]
  simp

/-- Along the real axis, $x = 1/2$ is the unique real zero of $\widehat\xi$. -/
theorem temperedXi_ofReal_eq_zero_iff {x : ℝ} :
    temperedXi (x : ℂ) = 0 ↔ x = 1 / 2 := by
  refine ⟨fun hx0 ↦ ?_, fun hx ↦ by rw [hx]; simp⟩
  rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
  · have hgt' : 1 / 2 < 1 - x := by linarith
    have hp := temperedXi_ofReal_re_pos hgt'
    have h1x : ((1 - x : ℝ) : ℂ) = 1 - (x : ℂ) := by push_cast; ring
    rw [h1x, temperedXi_one_sub, hx0, neg_zero, zero_re] at hp
    exact False.elim (lt_irrefl 0 hp)
  · rfl
  · have hp := temperedXi_ofReal_re_pos hgt
    rw [hx0, zero_re] at hp
    exact False.elim (lt_irrefl 0 hp)

/-- Every off-critical-line zero $s$ of $\widehat\xi$ has nonzero imaginary part $\Im s \ne 0$. -/
theorem im_ne_zero_of_temperedXi_eq_zero_of_re_ne_half {s : ℂ}
    (hs : temperedXi s = 0) (hre : s.re ≠ 1 / 2) : s.im ≠ 0 := by
  intro him
  have hseq : (s.re : ℂ) = s := by
    conv_rhs => rw [← Complex.re_add_im s, him]
    simp
  have h0 : temperedXi (s.re : ℂ) = 0 := hseq.symm ▸ hs
  exact hre (temperedXi_ofReal_eq_zero_iff.mp h0)

/-- Four-fold zero symmetry of $\widehat\xi$: if $\widehat\xi(s) = 0$, then $1 - s$,
$\overline{s}$, and $1 - \overline{s}$ are also zeros of $\widehat\xi$. -/
theorem temperedXi_zero_symmetries {s : ℂ} (hs : temperedXi s = 0) :
    temperedXi (1 - s) = 0 ∧
      temperedXi (starRingEnd ℂ s) = 0 ∧
      temperedXi (1 - starRingEnd ℂ s) = 0 := by
  have h1 : temperedXi (1 - s) = 0 := by rw [temperedXi_one_sub, hs, neg_zero]
  have h2 : temperedXi (starRingEnd ℂ s) = 0 := by rw [← conj_temperedXi, hs, map_zero]
  have h3 : temperedXi (1 - starRingEnd ℂ s) = 0 := by rw [temperedXi_one_sub, h2, neg_zero]
  exact ⟨h1, h2, h3⟩

/-- Every off-critical-line zero $s$ of $\widehat\xi$ generates a four-element quartet
$\{s, 1 - s, \overline{s}, 1 - \overline{s}\}$ of pairwise distinct off-critical-line zeros of
$\widehat\xi$. -/
theorem temperedXi_off_critical_line_zero_quartet {s : ℂ}
    (hs : temperedXi s = 0) (hre : s.re ≠ 1 / 2) :
    ({s, 1 - s, starRingEnd ℂ s, 1 - starRingEnd ℂ s} : Set ℂ).ncard = 4 ∧
      ∀ w ∈ ({s, 1 - s, starRingEnd ℂ s, 1 - starRingEnd ℂ s} : Set ℂ),
        temperedXi w = 0 ∧ w.re ≠ 1 / 2 := by
  have him : s.im ≠ 0 := im_ne_zero_of_temperedXi_eq_zero_of_re_ne_half hs hre
  obtain ⟨h1, h2, h3⟩ := temperedXi_zero_symmetries hs
  have hne12 : s ≠ 1 - s := fun h ↦ hre (by
    have := congrArg Complex.re h; simp only [sub_re, one_re] at this; linarith)
  have hne13 : s ≠ starRingEnd ℂ s := fun h ↦ him (by
    have := congrArg Complex.im h; simp only [conj_im] at this; linarith)
  have hne14 : s ≠ 1 - starRingEnd ℂ s := fun h ↦ hre (by
    have := congrArg Complex.re h; simp only [sub_re, one_re, conj_re] at this; linarith)
  have hne23 : 1 - s ≠ starRingEnd ℂ s := fun h ↦ hre (by
    have := congrArg Complex.re h; simp only [sub_re, one_re, conj_re] at this; linarith)
  have hne24 : 1 - s ≠ 1 - starRingEnd ℂ s := fun h ↦ hne13 (sub_right_injective h)
  have hne34 : starRingEnd ℂ s ≠ 1 - starRingEnd ℂ s := fun h ↦ hre (by
    have := congrArg Complex.re h; simp only [sub_re, one_re, conj_re] at this; linarith)
  refine ⟨?_, ?_⟩
  · rw [Set.ncard_insert_of_notMem (by simp [hne12, hne13, hne14]),
      Set.ncard_insert_of_notMem (by simp [hne23, hne24]),
      Set.ncard_insert_of_notMem (by simp [hne34]), Set.ncard_singleton]
  · intro w hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨hs, hre⟩
    · refine ⟨h1, fun h ↦ hre ?_⟩
      simp only [sub_re, one_re] at h; linarith
    · refine ⟨h2, fun h ↦ hre ?_⟩
      simpa only [conj_re] using h
    · refine ⟨h3, fun h ↦ hre ?_⟩
      simp only [sub_re, one_re, conj_re] at h; linarith

end Complex

end Papers.arxiv_2609_29898
