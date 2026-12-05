module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29605.Optimality

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Green.Polygonal.Index
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Sharp Ambiguity and Rate Optimality (`arXiv:2609.29605v1`)

Formalization of Subsection 9.5 (`thm:ambiguity` = Theorem 1.2(vi) and consequences (a), (b),
and (c)) of Puyu Zeng, *"A summation rule for the four-coupling beta function of four-dimensional
nonplanar Euclidean scalar $\varphi^{4}$ theory under factorial coefficient bounds, and a domain on
which the summed beta function is well defined"* (`arXiv:2609.29605v1`), under standard Lean axioms:

- **Integrand and lateral Borel sums**: `borelPoleIntegrand`, `lateralBorelRay`,
  `lateralBorelPlus`, `lateralBorelMinus`, conjugation symmetry `lateralBorelMinus_eq_star`,
  exact jump `lateralBorelPlus_sub_lateralBorelMinus`, and imaginary part `lateralBorelPlus_im`.
- **Two-function Gevrey-1 witness**: `ambiguityLowerFun` ($g_0$) and `ambiguityUpperFun` ($g_1$),
  exact difference `ambiguityUpperFun_sub_ambiguityLowerFun`, and Gevrey-1 asymptotic remainder
  bounds `ambiguityLowerFun_gevrey_bound` and `ambiguityUpperFun_gevrey_bound`.
- **Sharp ambiguity and optimality**: `ambiguity_lower_bound` (consequence (a)),
  `no_rule_below_unit_exponent` (consequence (b)), `rate_optimality_of_summationRule`
  (consequence (c)), and the combined Theorem `thm:ambiguity` (`sharp_ambiguity`).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped Asymptotics Interval

namespace Papers.arxiv_2609_29605

/-! ### Integrand and Lateral Borel Sums -/

section LateralBorel

/-- Complex Borel--Laplace integrand
$\Phi(\tau) = \frac{x^2 \tau e^{-\tau}}{C (1 - x \tau)}$ along the single-axis pole ray. -/
noncomputable def borelPoleIntegrand (x C : ℝ) (τ : ℂ) : ℂ :=
  ((x : ℂ) ^ 2 * τ * Complex.exp (-τ)) / ((C : ℂ) * (1 - (x : ℂ) * τ))

/-- Definitional unfolding of `borelPoleIntegrand`. -/
theorem borelPoleIntegrand_def (x C : ℝ) (τ : ℂ) :
    borelPoleIntegrand x C τ =
      ((x : ℂ) ^ 2 * τ * Complex.exp (-τ)) / ((C : ℂ) * (1 - (x : ℂ) * τ)) := by
  unfold borelPoleIntegrand; rfl

/-- Evaluation of `borelPoleIntegrand` at $x = 0$. -/
@[simp, grind =]
theorem borelPoleIntegrand_zero_left (C : ℝ) (τ : ℂ) :
    borelPoleIntegrand 0 C τ = 0 := by simp [borelPoleIntegrand_def]

/-- Evaluation of `borelPoleIntegrand` at $\tau = 0$. -/
@[simp, grind =]
theorem borelPoleIntegrand_zero_pt (x C : ℝ) :
    borelPoleIntegrand x C 0 = 0 := by simp [borelPoleIntegrand_def]

/-- Connection between `borelPoleIntegrand` and `borelTransform (singleAxisPoleBeta C)` on the
single-axis polydisc ray. -/
theorem borelPoleIntegrand_eq_borelTransform {C : ℝ} (hC : 0 < C) (c₁ : ℝ) {τ : ℂ}
    (hτ : τ ≠ 0) (hz : τ • ofRealPi (c₁ • Pi.single (0 : Fin 4) (1 : ℝ)) ∈ polydisc C) :
    Complex.exp (-τ) *
        borelTransform (singleAxisPoleBeta C)
          (τ • ofRealPi (c₁ • Pi.single (0 : Fin 4) (1 : ℝ))) / τ =
      borelPoleIntegrand (C * c₁) C τ := by
  rw [borelTransform_singleAxisPoleBeta hC hz, borelPoleIntegrand_def]
  have hz0 : (τ • ofRealPi (c₁ • Pi.single (0 : Fin 4) (1 : ℝ))) 0 = τ * (c₁ : ℂ) := by simp
  rw [hz0]
  push_cast
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have hden_ne : 1 - (C : ℂ) * (τ * (c₁ : ℂ)) ≠ 0 := by
    intro h0
    have hnorm := (mem_polydisc_iff_forall hC).mp hz 0
    rw [hz0, lt_div_iff₀' hC] at hnorm
    have h1 : ‖(C : ℂ) * (τ * (c₁ : ℂ))‖ = 1 := by
      rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le] at h1
    linarith
  rw [show 1 - (C : ℂ) * (c₁ : ℂ) * τ = 1 - (C : ℂ) * (τ * (c₁ : ℂ)) by ring]
  field_simp [hC_ne, hτ, hden_ne]

/-- Lateral Borel--Laplace integral along the ray $\arg \tau = \varepsilon$:
$\int_0^\infty \Phi(s e^{i \varepsilon}) e^{i \varepsilon} \, ds$. -/
noncomputable def lateralBorelRay (C x ε : ℝ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ),
    borelPoleIntegrand x C ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I)) *
      Complex.exp ((ε : ℂ) * Complex.I)

/-- Definitional unfolding of `lateralBorelRay`. -/
theorem lateralBorelRay_def (C x ε : ℝ) :
    lateralBorelRay C x ε =
      ∫ s in Set.Ioi (0 : ℝ),
        borelPoleIntegrand x C ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I)) *
          Complex.exp ((ε : ℂ) * Complex.I) := by
  unfold lateralBorelRay; rfl

/-- Evaluation of `lateralBorelRay` at $x = 0$. -/
@[simp, grind =]
theorem lateralBorelRay_zero_x (C ε : ℝ) : lateralBorelRay C 0 ε = 0 := by
  simp [lateralBorelRay_def]

private lemma star_borelPoleIntegrand (x C : ℝ) (τ : ℂ) :
    star (borelPoleIntegrand x C τ) = borelPoleIntegrand x C (star τ) := by
  simp only [borelPoleIntegrand_def, map_div₀, map_mul, map_pow, map_sub, map_one,
    Complex.conj_ofReal, Complex.star_def, ← Complex.exp_conj, map_neg]

/-- Conjugation symmetry `lateralBorelRay C x (-ε) = star (lateralBorelRay C x ε)`. -/
theorem lateralBorelRay_neg (C x ε : ℝ) :
    lateralBorelRay C x (-ε) = star (lateralBorelRay C x ε) := by
  rw [lateralBorelRay_def, lateralBorelRay_def, Complex.star_def, ← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hstar_exp : (starRingEnd ℂ) (Complex.exp ((ε : ℂ) * Complex.I)) =
      Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf
  have hstar_arg : (starRingEnd ℂ) ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I)) =
      (s : ℂ) * Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, hstar_exp]
  rw [map_mul, ← Complex.star_def, star_borelPoleIntegrand, Complex.star_def, hstar_exp, hstar_arg]

/-- Upper lateral Borel sum $F_+(c_1)$ along the ray $\arg \tau = +\pi / 4$. -/
noncomputable def lateralBorelPlus (C c₁ : ℝ) : ℂ :=
  lateralBorelRay C (C * c₁) (Real.pi / 4)

/-- Definitional unfolding of `lateralBorelPlus`. -/
theorem lateralBorelPlus_def (C c₁ : ℝ) :
    lateralBorelPlus C c₁ = lateralBorelRay C (C * c₁) (Real.pi / 4) := by
  unfold lateralBorelPlus; rfl

/-- Evaluation of `lateralBorelPlus` at $c_1 = 0$. -/
@[simp, grind =]
theorem lateralBorelPlus_zero (C : ℝ) : lateralBorelPlus C 0 = 0 := by
  simp [lateralBorelPlus_def]

/-- Lower lateral Borel sum $F_-(c_1)$ along the ray $\arg \tau = -\pi / 4$. -/
noncomputable def lateralBorelMinus (C c₁ : ℝ) : ℂ :=
  lateralBorelRay C (C * c₁) (-(Real.pi / 4))

/-- Definitional unfolding of `lateralBorelMinus`. -/
theorem lateralBorelMinus_def (C c₁ : ℝ) :
    lateralBorelMinus C c₁ = lateralBorelRay C (C * c₁) (-(Real.pi / 4)) := by
  unfold lateralBorelMinus; rfl

/-- Evaluation of `lateralBorelMinus` at $c_1 = 0$. -/
@[simp, grind =]
theorem lateralBorelMinus_zero (C : ℝ) : lateralBorelMinus C 0 = 0 := by
  simp [lateralBorelMinus_def]

/-- Complex conjugation relation $F_-(c_1) = \overline{F_+(c_1)}$. -/
theorem lateralBorelMinus_eq_star (C c₁ : ℝ) :
    lateralBorelMinus C c₁ = star (lateralBorelPlus C c₁) := by
  rw [lateralBorelMinus_def, lateralBorelPlus_def, lateralBorelRay_neg]

/-- Principal-value real Borel sum $g_0(c_1) := \Re F_+(c_1)$. -/
noncomputable def ambiguityLowerFun (C c₁ : ℝ) : ℝ :=
  (lateralBorelPlus C c₁).re

/-- Definitional unfolding of `ambiguityLowerFun`. -/
theorem ambiguityLowerFun_def (C c₁ : ℝ) :
    ambiguityLowerFun C c₁ = (lateralBorelPlus C c₁).re := by
  unfold ambiguityLowerFun; rfl

/-- Evaluation of `ambiguityLowerFun` at $c_1 = 0$. -/
@[simp, grind =]
theorem ambiguityLowerFun_zero (C : ℝ) : ambiguityLowerFun C 0 = 0 := by
  simp [ambiguityLowerFun_def]

/-- Shifted real Borel sum $g_1(c_1) := g_0(c_1) + \frac{2\pi}{C} e^{-1/(C c_1)}$. -/
noncomputable def ambiguityUpperFun (C c₁ : ℝ) : ℝ :=
  ambiguityLowerFun C c₁ + (2 * Real.pi / C) * Real.exp (-1 / (C * c₁))

/-- Definitional unfolding of `ambiguityUpperFun`. -/
theorem ambiguityUpperFun_def (C c₁ : ℝ) :
    ambiguityUpperFun C c₁ =
      ambiguityLowerFun C c₁ + (2 * Real.pi / C) * Real.exp (-1 / (C * c₁)) := by
  unfold ambiguityUpperFun; rfl

/-- Exact ambiguity gap $g_1(c_1) - g_0(c_1) = \frac{2\pi}{C} e^{-1 / (C c_1)}$. -/
theorem ambiguityUpperFun_sub_ambiguityLowerFun (C c₁ : ℝ) :
    ambiguityUpperFun C c₁ - ambiguityLowerFun C c₁ =
      (2 * Real.pi / C) * Real.exp (-1 / (C * c₁)) := by
  rw [ambiguityUpperFun_def]; ring

end LateralBorel

/-! ### Ray Estimates, Triangle Contours, and Lateral Borel Jump -/

section ContourAndJump

private lemma exp_ofReal_mul_I_re (ε : ℝ) :
    (Complex.exp ((ε : ℂ) * Complex.I)).re = Real.cos ε := by
  rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
    Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma exp_ofReal_mul_I_im (ε : ℝ) :
    (Complex.exp ((ε : ℂ) * Complex.I)).im = Real.sin ε := by
  rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
    Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma norm_exp_neg_ray (s ε : ℝ) :
    ‖Complex.exp (-((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I)))‖ =
      Real.exp (-(Real.cos ε * s)) := by
  rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, exp_ofReal_mul_I_re, mul_comm s (Real.cos ε)]

private lemma one_sub_ray_norm_sq (x s ε : ℝ) :
    ‖1 - (x : ℂ) * ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I))‖ ^ 2 =
      (x * s - Real.cos ε) ^ 2 + Real.sin ε ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (1 - (x : ℂ) * ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I))).re =
      1 - x * s * Real.cos ε := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re]; ring
  have him : (1 - (x : ℂ) * ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I))).im =
      -(x * s * Real.sin ε) := by
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, exp_ofReal_mul_I_im, zero_sub]; ring
  rw [hre, him, ← sq, ← sq]
  linear_combination (x ^ 2 * s ^ 2 - 1) * Real.sin_sq_add_cos_sq ε

private lemma abs_sin_le_norm_one_sub_ray (x s ε : ℝ) :
    |Real.sin ε| ≤ ‖1 - (x : ℂ) * ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I))‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_abs, one_sub_ray_norm_sq]
  linarith [sq_nonneg (x * s - Real.cos ε)]

private lemma one_sub_ray_ne_zero (x s ε : ℝ) (hsin : Real.sin ε ≠ 0) :
    1 - (x : ℂ) * ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I)) ≠ 0 := fun h0 ↦ by
  have hle := abs_sin_le_norm_one_sub_ray x s ε
  rw [h0, norm_zero] at hle
  exact hsin (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

private lemma integrableOn_borelPoleIntegrand_ray {C : ℝ} (hC : C ≠ 0) (x : ℝ) {ε : ℝ}
    (hcos : 0 < Real.cos ε) (hsin : Real.sin ε ≠ 0) :
    IntegrableOn
      (fun s : ℝ ↦
        borelPoleIntegrand x C ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I)) *
          Complex.exp ((ε : ℂ) * Complex.I)) (Set.Ioi 0) := by
  have hu : ‖Complex.exp ((ε : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I ε
  let M : ℝ := x ^ 2 / (|C| * |Real.sin ε|)
  refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hcos).const_mul M).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    simp_rw [borelPoleIntegrand_def]
    refine (ContinuousOn.div ?_ ?_ fun s _ ↦ ?_).mul continuousOn_const <;> [fun_prop; fun_prop;
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hC) (one_sub_ray_ne_zero x s ε hsin)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : (0 : ℝ) ≤ s := (Set.mem_Ioi.mp hs).le
    rw [borelPoleIntegrand_def, norm_mul, hu, mul_one, norm_div, norm_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs0, hu, mul_one, norm_exp_neg_ray, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hden_pos : 0 < |C| * |Real.sin ε| := mul_pos (abs_pos.mpr hC) (abs_pos.mpr hsin)
    have hden_le : |C| * |Real.sin ε| ≤
        |C| * ‖1 - (x : ℂ) * ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I))‖ :=
      mul_le_mul_of_nonneg_left (abs_sin_le_norm_one_sub_ray x s ε) (abs_nonneg C)
    calc
      x ^ 2 * s * Real.exp (-(Real.cos ε * s)) /
          (|C| * ‖1 - (x : ℂ) * ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I))‖)
          ≤ x ^ 2 * s * Real.exp (-(Real.cos ε * s)) / (|C| * |Real.sin ε|) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ = M * (s ^ 1 * Real.exp (-(Real.cos ε * s))) := by dsimp [M]; ring

private lemma integrableOn_remainder_ray (x : ℝ) (N : ℕ) {ε : ℝ}
    (hcos : 0 < Real.cos ε) (hsin : Real.sin ε ≠ 0) :
    IntegrableOn
      (fun s : ℝ ↦
        ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I)) ^ N *
          Complex.exp (-((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I))) /
          (1 - (x : ℂ) * ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I))) *
          Complex.exp ((ε : ℂ) * Complex.I)) (Set.Ioi 0) := by
  have hu : ‖Complex.exp ((ε : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I ε
  refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi N hcos).const_mul |Real.sin ε|⁻¹).mono'
    ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (ContinuousOn.div ?_ ?_ fun s _ ↦ ?_).mul continuousOn_const <;> [fun_prop; fun_prop;
      exact one_sub_ray_ne_zero x s ε hsin]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : (0 : ℝ) ≤ s := (Set.mem_Ioi.mp hs).le
    rw [norm_mul, hu, mul_one, norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs0, hu, mul_one, norm_exp_neg_ray, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hsin)
      (abs_sin_le_norm_one_sub_ray x s ε)

private lemma integrableOn_pow_exp_ray (m : ℕ) {ε : ℝ} (hcos : 0 < Real.cos ε) :
    IntegrableOn
      (fun s : ℝ ↦
        ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I)) ^ m *
          Complex.exp (-((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I))) *
          Complex.exp ((ε : ℂ) * Complex.I)) (Set.Ioi 0) := by
  have hu : ‖Complex.exp ((ε : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I ε
  refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi m hcos).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_mul, hu, mul_one, norm_mul, norm_pow, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Set.mem_Ioi.mp hs).le, hu, mul_one, norm_exp_neg_ray]

private lemma isPiecewiseC1On_triangleCurve (c p q : ℂ) :
    TauCeti.IsPiecewiseC1On (TauCeti.Green.triangleCurve c p q) 0 3 := by
  have hedge (x y : ℂ) (r a b : ℝ) :
      TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ x + (t - r) • (y - x)) a b :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (by fun_prop)
  have h₁ : TauCeti.IsPiecewiseC1On (TauCeti.Green.triangleCurve c p q) 0 1 :=
    (hedge c p 0 0 1).congr fun t ht ↦ by
      rw [TauCeti.Green.triangleCurve_eq_first c p q
        (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht)]
      dsimp only; rw [sub_zero]
  have h₂ : TauCeti.IsPiecewiseC1On (TauCeti.Green.triangleCurve c p q) 1 2 :=
    (hedge p q 1 1 2).congr fun t ht ↦
      TauCeti.Green.triangleCurve_eq_second c p q
        (by simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using ht)
  have h₃ : TauCeti.IsPiecewiseC1On (TauCeti.Green.triangleCurve c p q) 2 3 :=
    (hedge q c 2 2 3).congr fun t ht ↦
      TauCeti.Green.triangleCurve_eq_third c p q
        (by simpa [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] using ht)
  exact (h₁.trans h₂).trans h₃

private lemma integral_triangleCurve_ray {f : ℂ → ℂ} (R : ℝ) (u v : ℂ)
    (hf : ContinuousOn f
      (segment ℝ 0 ((R : ℂ) * u) ∪ segment ℝ ((R : ℂ) * u) ((R : ℂ) * v) ∪
        segment ℝ ((R : ℂ) * v) 0)) :
    ∫ t in (0 : ℝ)..3,
        deriv (TauCeti.Green.triangleCurve 0 ((R : ℂ) * u) ((R : ℂ) * v)) t •
          f (TauCeti.Green.triangleCurve 0 ((R : ℂ) * u) ((R : ℂ) * v) t) =
      ((∫ s in (0 : ℝ)..R, f ((s : ℂ) * u) * u) +
        ((R : ℂ) * v - (R : ℂ) * u) *
          ∫ t in (0 : ℝ)..1, f ((R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u))) -
        (∫ s in (0 : ℝ)..R, f ((s : ℂ) * v) * v) := by
  let p : ℂ := (R : ℂ) * u
  let q : ℂ := (R : ℂ) * v
  let γ : ℝ → ℂ := TauCeti.Green.triangleCurve 0 p q
  have himg : γ '' Set.uIcc 0 3 = segment ℝ 0 p ∪ segment ℝ p q ∪ segment ℝ q 0 := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]; exact TauCeti.Green.image_triangleCurve 0 p q
  have hint : IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume 0 3 :=
    (isPiecewiseC1On_triangleCurve 0 p q).intervalIntegrable_deriv_smul_comp (by rwa [himg])
  have h01 : IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume 0 1 :=
    hint.mono_set (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]; exact Set.Icc_subset_Icc le_rfl (by norm_num))
  have h12 : IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume 1 2 := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2), Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    exact Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have h23 : IntervalIntegrable (fun t ↦ deriv γ t • f (γ t)) volume 2 3 := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3), Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl
  have hsplit : (∫ t in (0 : ℝ)..3, deriv γ t • f (γ t)) =
      (∫ t in (0 : ℝ)..1, deriv γ t • f (γ t)) + (∫ t in (1 : ℝ)..2, deriv γ t • f (γ t)) +
        (∫ t in (2 : ℝ)..3, deriv γ t • f (γ t)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) h23,
      ← intervalIntegral.integral_add_adjacent_intervals h01 h12]
  have hray (w : ℂ) :
      (R : ℝ) • ∫ s in (0 : ℝ)..1, (fun r : ℝ ↦ f ((r : ℂ) * w) * w) (s * R) =
        ∫ s in (0 : ℝ)..R, f ((s : ℂ) * w) * w := by
    simpa [zero_mul, one_mul] using
      intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
        (fun r : ℝ ↦ f ((r : ℂ) * w) * w) R
  have hp1 : (∫ t in (0 : ℝ)..1, deriv γ t • f (γ t)) =
      ∫ s in (0 : ℝ)..R, f ((s : ℂ) * u) * u := by
    have hcongr : (∫ t in (0 : ℝ)..1, deriv γ t • f (γ t)) =
        ∫ t in (0 : ℝ)..1, (R : ℝ) • (fun r : ℝ ↦ f ((r : ℂ) * u) * u) (t * R) := by
      refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le zero_le_one] at ht
      have hev : γ =ᶠ[𝓝 t] fun s : ℝ ↦ (s : ℂ) * p := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [show γ s = _ from TauCeti.Green.triangleCurve_eq_first 0 p q ⟨hs.1.le, hs.2.le⟩,
          zero_add, sub_zero, Complex.real_smul]
      have hhd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * p) p t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const p)
      rw [hev.deriv_eq, hhd.deriv,
        show γ t = _ from TauCeti.Green.triangleCurve_eq_first 0 p q ⟨ht.1.le, ht.2.le⟩,
        zero_add, sub_zero, smul_eq_mul, Complex.real_smul, Complex.real_smul]
      dsimp only [p]; simp only [Complex.ofReal_mul, mul_assoc]; ring
    rw [hcongr, intervalIntegral.integral_smul, hray u]
  have hp2 : (∫ t in (1 : ℝ)..2, deriv γ t • f (γ t)) =
      (q - p) * ∫ t in (0 : ℝ)..1, f (p + (t : ℂ) * (q - p)) := by
    have hcongr : (∫ t in (1 : ℝ)..2, deriv γ t • f (γ t)) =
        ∫ t in (1 : ℝ)..2, (q - p) * f (p + ((t - 1 : ℝ) : ℂ) * (q - p)) := by
      refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
      have hev : γ =ᶠ[𝓝 t] fun s : ℝ ↦ p + ((s - 1 : ℝ) : ℂ) * (q - p) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [show γ s = _ from TauCeti.Green.triangleCurve_eq_second 0 p q ⟨hs.1.le, hs.2.le⟩,
          Complex.real_smul]
      have hhd : HasDerivAt (fun s : ℝ ↦ p + ((s - 1 : ℝ) : ℂ) * (q - p)) (q - p) t := by
        simpa using
          (((hasDerivAt_id t).sub_const (1 : ℝ)).ofReal_comp.mul_const (q - p)).const_add p
      rw [hev.deriv_eq, hhd.deriv,
        show γ t = _ from TauCeti.Green.triangleCurve_eq_second 0 p q ⟨ht.1.le, ht.2.le⟩,
        smul_eq_mul, Complex.real_smul]
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun t ↦ f (p + (t : ℂ) * (q - p))) 1]
    norm_num
  have hp3 : (∫ t in (2 : ℝ)..3, deriv γ t • f (γ t)) =
      - ∫ s in (0 : ℝ)..R, f ((s : ℂ) * v) * v := by
    have hcongr : (∫ t in (2 : ℝ)..3, deriv γ t • f (γ t)) =
        ∫ t in (2 : ℝ)..3, -((R : ℝ) • (fun r : ℝ ↦ f ((r : ℂ) * v) * v) ((3 - t) * R)) := by
      refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
      have hev : γ =ᶠ[𝓝 t] fun s : ℝ ↦ q + ((s - 2 : ℝ) : ℂ) * (0 - q) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [show γ s = _ from TauCeti.Green.triangleCurve_eq_third 0 p q ⟨hs.1.le, hs.2.le⟩,
          Complex.real_smul]
      have hhd : HasDerivAt (fun s : ℝ ↦ q + ((s - 2 : ℝ) : ℂ) * (0 - q)) (-q) t := by
        simpa using
          (((hasDerivAt_id t).sub_const (2 : ℝ)).ofReal_comp.mul_const (0 - q)).const_add q
      rw [hev.deriv_eq, hhd.deriv,
        show γ t = _ from TauCeti.Green.triangleCurve_eq_third 0 p q ⟨ht.1.le, ht.2.le⟩,
        smul_eq_mul, Complex.real_smul, Complex.real_smul]
      dsimp only [q]
      rw [show (R : ℂ) * v + ((t - 2 : ℝ) : ℂ) * (0 - (R : ℂ) * v) =
          (((3 - t) * R : ℝ) : ℂ) * v by push_cast; ring]
      ring
    rw [hcongr, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left
        (fun s : ℝ ↦ (R : ℝ) • (fun r : ℝ ↦ f ((r : ℂ) * v) * v) (s * R)) 3]
    rw [show (3 - 3 : ℝ) = 0 by norm_num, show (3 - 2 : ℝ) = 1 by norm_num,
      intervalIntegral.integral_smul, hray v]
  dsimp only [γ, p, q] at hsplit hp1 hp2 hp3
  rw [hsplit, hp1, hp2, hp3, ← sub_eq_add_neg]

private lemma chord_re_ge {R c : ℝ} (hR : 0 ≤ R) {u v : ℂ} (hu : c ≤ u.re) (hv : c ≤ v.re)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    c * R ≤ ((R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u)).re := by
  have heq : ((R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u)).re =
      R * ((1 - t) * u.re + t * v.re) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; ring
  rw [heq]
  have hconv : c ≤ (1 - t) * u.re + t * v.re := by nlinarith [sub_nonneg.mpr ht.2, ht.1]
  linarith [mul_le_mul_of_nonneg_left hconv hR]

private lemma chord_norm_le {R : ℝ} (hR : 0 ≤ R) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u)‖ ≤ R := by
  rw [show (R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u) =
      ((1 - t : ℝ) : ℂ) * ((R : ℂ) * u) + (t : ℂ) * ((R : ℂ) * v) by push_cast; ring]
  calc ‖((1 - t : ℝ) : ℂ) * ((R : ℂ) * u) + (t : ℂ) * ((R : ℂ) * v)‖
      ≤ ‖((1 - t : ℝ) : ℂ) * ((R : ℂ) * u)‖ + ‖(t : ℂ) * ((R : ℂ) * v)‖ := norm_add_le _ _
    _ = R := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Real.norm_of_nonneg hR, Real.norm_of_nonneg ht.1, hu, hv]; ring

private lemma chord_norm_one_sub_ge {x c₀ R : ℝ} (hx : 0 < x) (hc₀ : 0 < c₀)
    (hR : 2 / (x * c₀) ≤ R) {u v : ℂ} (hu : c₀ ≤ u.re) (hv : c₀ ≤ v.re)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ ‖1 - (x : ℂ) * ((R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u))‖ := by
  have hR0 : 0 ≤ R := (by positivity : (0 : ℝ) ≤ 2 / (x * c₀)).trans hR
  set τ : ℂ := (R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u)
  have hnorm_ge : 2 ≤ ‖(x : ℂ) * τ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
    have h1 : c₀ * R ≤ ‖τ‖ := (chord_re_ge hR0 hu hv ht).trans (Complex.re_le_norm _)
    have h2 : 2 ≤ x * (c₀ * R) := by linarith [(div_le_iff₀' (mul_pos hx hc₀)).mp hR]
    nlinarith
  have htri : ‖(x : ℂ) * τ‖ - 1 ≤ ‖1 - (x : ℂ) * τ‖ := by
    simpa using (norm_sub_norm_le ((x : ℂ) * τ) 1).trans_eq (norm_sub_rev _ _)
  linarith

private lemma ray_integral_sub_of_triangle_bound {f : ℂ → ℂ} {u v L : ℂ}
    (hint_u : IntegrableOn (fun s : ℝ ↦ f ((s : ℂ) * u) * u) (Set.Ioi 0))
    (hint_v : IntegrableOn (fun s : ℝ ↦ f ((s : ℂ) * v) * v) (Set.Ioi 0))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (R₀ : ℝ) {c A : ℝ} (hc : 0 < c) (k : ℕ) (_hA : 0 ≤ A)
    (hbound : ∀ R : ℝ, R₀ ≤ R → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖f ((R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u))‖ ≤ A * R ^ k * Real.exp (-c * R))
    (h_tri : ∀ᶠ (R : ℝ) in atTop,
      ContinuousOn f (segment ℝ 0 ((R : ℂ) * u) ∪ segment ℝ ((R : ℂ) * u) ((R : ℂ) * v) ∪
        segment ℝ ((R : ℂ) * v) 0) ∧
      ∫ t in (0 : ℝ)..3,
        deriv (TauCeti.Green.triangleCurve 0 ((R : ℂ) * u) ((R : ℂ) * v)) t •
          f (TauCeti.Green.triangleCurve 0 ((R : ℂ) * u) ((R : ℂ) * v) t) = L) :
    (∫ s in Set.Ioi (0 : ℝ), f ((s : ℂ) * u) * u) -
      (∫ s in Set.Ioi (0 : ℝ), f ((s : ℂ) * v) * v) = L := by
  have hlim0 : Tendsto
      (fun R : ℝ ↦ (2 * A / c ^ (k + 1)) * ((c * R) ^ (k + 1) * Real.exp (-(c * R))))
      atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp
      (tendsto_id.const_mul_atTop hc)).const_mul (2 * A / c ^ (k + 1))
  have hlim_chord : Tendsto
      (fun R : ℝ ↦ ((R : ℂ) * v - (R : ℂ) * u) *
        ∫ t in (0 : ℝ)..1, f ((R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (max R₀ 0)] with R hR
    have hR0 : 0 ≤ R := le_trans (le_max_right _ _) hR
    have hint_norm : ‖∫ t in (0 : ℝ)..1,
        f ((R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u))‖ ≤
        A * R ^ k * Real.exp (-c * R) := by
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := A * R ^ k * Real.exp (-c * R))
        (f := fun t : ℝ ↦ f ((R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u)))
        fun t ht ↦ hbound R (le_trans (le_max_left _ _) hR) t
          (by simpa [Set.uIoc_of_le zero_le_one] using Set.Ioc_subset_Icc_self ht)
    have hdiff_norm : ‖(R : ℂ) * v - (R : ℂ) * u‖ ≤ 2 * R := by
      calc ‖(R : ℂ) * v - (R : ℂ) * u‖ ≤ ‖(R : ℂ) * v‖ + ‖(R : ℂ) * u‖ := norm_sub_le _ _
      _ = 2 * R := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0, hu, hv]; ring
    rw [norm_mul]
    calc ‖(R : ℂ) * v - (R : ℂ) * u‖ *
          ‖∫ t in (0 : ℝ)..1, f ((R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u))‖
        ≤ (2 * R) * (A * R ^ k * Real.exp (-c * R)) :=
          mul_le_mul hdiff_norm hint_norm (norm_nonneg _) (by positivity)
      _ = (2 * A / c ^ (k + 1)) * ((c * R) ^ (k + 1) * Real.exp (-(c * R))) := by
          rw [mul_pow, pow_succ]; field_simp [hc.ne']; ring
  have hlim_diff :=
    ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_u tendsto_id).add
      hlim_chord).sub
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_v tendsto_id)
  simpa only [add_zero] using tendsto_nhds_unique (hlim_diff.congr' (by
    filter_upwards [h_tri] with R ⟨hf_cont, htri⟩
    dsimp only [id_eq]; rw [← htri, integral_triangleCurve_ray R u v hf_cont])) tendsto_const_nhds

private lemma triangle_interior_mem_of_symm {a₀ x₀ : ℝ} {p q : ℂ} (hx0 : 0 < x₀) (hxa : x₀ < a₀)
    (hp_re : p.re = a₀) (hp_im : p.im = -a₀) (hq_re : q.re = a₀) (hq_im : q.im = a₀) :
    ((x₀ : ℝ) : ℂ) ∈ interior (convexHull ℝ ({0, p, q} : Set ℂ)) := by
  let U₀ : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < a₀ ∧ z.im < z.re ∧ -z.re < z.im}
  have hU₀_open : IsOpen U₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt Complex.continuous_im Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re.neg Complex.continuous_im)))
  have hU₀_sub : U₀ ⊆ convexHull ℝ ({0, p, q} : Set ℂ) := by
    rintro z ⟨hz0, hza, hz1, hz2⟩
    have ha₀_pos : 0 < a₀ := hz0.trans hza
    let w₀ : ℝ := 1 - z.re / a₀
    let w₁ : ℝ := (z.re - z.im) / (2 * a₀)
    let w₂ : ℝ := (z.re + z.im) / (2 * a₀)
    have h12_pos : 0 < w₁ + w₂ := by
      have hsum : w₁ + w₂ = z.re / a₀ := by dsimp [w₁, w₂]; ring
      rw [hsum]; exact div_pos hz0 ha₀_pos
    have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr hz1.le) (by positivity)
    have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) (by positivity)
    have hconv := convex_convexHull ℝ ({0, p, q} : Set ℂ)
    have hz_mem := hconv (subset_convexHull ℝ _ (by simp : (0 : ℂ) ∈ _))
      (hconv (subset_convexHull ℝ _ (by simp : p ∈ _))
        (subset_convexHull ℝ _ (by simp : q ∈ _))
        (div_nonneg hw₁ h12_pos.le) (div_nonneg hw₂ h12_pos.le) (by field_simp [h12_pos.ne']))
      (sub_nonneg.mpr ((div_le_one ha₀_pos).mpr hza.le)) h12_pos.le
      (by dsimp [w₀, w₁, w₂]; field_simp [ha₀_pos.ne']; ring)
    have hz_eq : w₀ • (0 : ℂ) + (w₁ + w₂) •
        ((w₁ / (w₁ + w₂)) • p + (w₂ / (w₁ + w₂)) • q) = z := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hp_re, hq_re, Complex.zero_re]
        have hsum : w₁ + w₂ = z.re / a₀ := by dsimp [w₁, w₂]; ring
        calc w₀ * 0 + (w₁ + w₂) * ((w₁ / (w₁ + w₂)) * a₀ + (w₂ / (w₁ + w₂)) * a₀)
            = (w₁ + w₂) * a₀ := by field_simp [h12_pos.ne']; ring
          _ = z.re := by rw [hsum]; field_simp [ha₀_pos.ne']
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, hp_im, hq_im, Complex.zero_im]
        have hdiff : w₂ - w₁ = z.im / a₀ := by dsimp [w₁, w₂]; ring
        calc w₀ * 0 + (w₁ + w₂) * ((w₁ / (w₁ + w₂)) * (-a₀) + (w₂ / (w₁ + w₂)) * a₀)
            = (w₂ - w₁) * a₀ := by field_simp [h12_pos.ne']; ring
          _ = z.im := by rw [hdiff]; field_simp [ha₀_pos.ne']
    rwa [hz_eq] at hz_mem
  exact interior_maximal hU₀_sub hU₀_open
    (by simp only [U₀, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨hx0, hxa, hx0, by linarith⟩)

private lemma lateralBorelPlus_sub_lateralBorelMinus_aux {C c₁ : ℝ} (hC : 0 < C) (hc₁ : 0 < c₁) :
    lateralBorelPlus C c₁ - lateralBorelMinus C c₁ =
      (2 * Real.pi * Complex.I / (C : ℂ)) * (Real.exp (-1 / (C * c₁)) : ℂ) := by
  set x : ℝ := C * c₁
  have hx : 0 < x := mul_pos hC hc₁
  let τ₀ : ℂ := ((1 / x : ℝ) : ℂ)
  let u : ℂ := Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I)
  let v : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
  let g : ℂ → ℂ := fun w ↦ (Complex.exp (-τ₀) - (x : ℂ) * w * Complex.exp (-w)) / (C : ℂ)
  let gSlope : ℂ → ℂ := dslope g τ₀
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hxτ₀ : (x : ℂ) * τ₀ = 1 := by dsimp [τ₀]; push_cast; field_simp [hx.ne']
  have hgτ₀ : g τ₀ = 0 := by dsimp [g]; rw [hxτ₀, one_mul, sub_self, zero_div]
  have hg_an : AnalyticOnNhd ℂ g Set.univ := fun _ _ ↦
    (analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).mul analyticAt_id.neg.cexp)).div
      analyticAt_const hC_ne
  have hgSlope_diff : DifferentiableOn ℂ gSlope Set.univ := (hg_an.dslope τ₀).differentiableOn
  have hsplit_eq : ∀ τ : ℂ, τ ≠ τ₀ →
      borelPoleIntegrand x C τ = gSlope τ - (Complex.exp (-τ₀) / (C : ℂ)) * (τ - τ₀)⁻¹ := by
    intro τ hτ
    have h1x_ne : 1 - (x : ℂ) * τ ≠ 0 := fun h0 ↦
      hτ (mul_left_cancel₀ hx_ne ((sub_eq_zero.mp h0).symm.trans hxτ₀.symm))
    have hτ_inv : τ - (x : ℂ)⁻¹ ≠ 0 :=
      sub_ne_zero.mpr (by simpa [τ₀, one_div, Complex.ofReal_inv] using hτ)
    have hsub : (τ - (x : ℂ)⁻¹) * (x : ℂ) = (x : ℂ) * τ - 1 := by
      rw [sub_mul, inv_mul_cancel₀ hx_ne]; ring
    have hdsl : gSlope τ = (g τ - g τ₀) / (τ - τ₀) := by
      simp [gSlope, dslope_of_ne g hτ, slope_def_field]
    rw [hdsl, hgτ₀, sub_zero, borelPoleIntegrand_def]
    dsimp [g, τ₀]
    simp only [one_div, Complex.ofReal_inv]
    have hcomb : (Complex.exp (-(x : ℂ)⁻¹) - (x : ℂ) * τ * Complex.exp (-τ)) / (C : ℂ) /
          (τ - (x : ℂ)⁻¹) - Complex.exp (-(x : ℂ)⁻¹) / (C : ℂ) * (τ - (x : ℂ)⁻¹)⁻¹ =
        -((x : ℂ) * τ * Complex.exp (-τ)) / ((C : ℂ) * (τ - (x : ℂ)⁻¹)) := by
      field_simp [hC_ne, hτ_inv]; ring
    rw [hcomb, div_eq_div_iff (mul_ne_zero hC_ne h1x_ne) (mul_ne_zero hC_ne hτ_inv)]
    calc ((x : ℂ) ^ 2 * τ * Complex.exp (-τ)) * ((C : ℂ) * (τ - (x : ℂ)⁻¹))
        = (C : ℂ) * (((τ - (x : ℂ)⁻¹) * (x : ℂ)) * ((x : ℂ) * τ * Complex.exp (-τ))) := by
            ring
      _ = (C : ℂ) * (((x : ℂ) * τ - 1) * ((x : ℂ) * τ * Complex.exp (-τ))) := by rw [hsub]
      _ = -((x : ℂ) * τ * Complex.exp (-τ)) * ((C : ℂ) * (1 - (x : ℂ) * τ)) := by ring
  let c₀ : ℝ := Real.sqrt 2 / 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hu_re : u.re = c₀ := by
    dsimp [u, c₀]; rw [exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_four]
  have hu_im : u.im = -c₀ := by
    dsimp [u, c₀]; rw [exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_four]
  have hv_re : v.re = c₀ := by dsimp [v, c₀]; rw [exp_ofReal_mul_I_re, Real.cos_pi_div_four]
  have hv_im : v.im = c₀ := by dsimp [v, c₀]; rw [exp_ofReal_mul_I_im, Real.sin_pi_div_four]
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hsin_ne : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hint_plus := integrableOn_borelPoleIntegrand_ray hC.ne' x hcos_pos hsin_ne
  have hint_minus : IntegrableOn
      (fun s : ℝ ↦ borelPoleIntegrand x C ((s : ℂ) * u) * u) (Set.Ioi 0) :=
    integrableOn_borelPoleIntegrand_ray hC.ne' x (ε := -(Real.pi / 4))
      (by rw [Real.cos_neg]; exact hcos_pos) (by rw [Real.sin_neg, neg_ne_zero]; exact hsin_ne)
  let R₀ : ℝ := 2 / (x * c₀)
  have hbound : ∀ R : ℝ, R₀ ≤ R → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖borelPoleIntegrand x C ((R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u))‖ ≤
        (x ^ 2 / C) * R ^ 1 * Real.exp (-c₀ * R) := fun R hR t ht ↦ by
    have hR0 : 0 ≤ R := (by positivity : (0 : ℝ) ≤ R₀).trans hR
    set τ : ℂ := (R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u)
    have hre_ge : c₀ * R ≤ τ.re := chord_re_ge hR0 hu_re.ge hv_re.ge ht
    have hnorm_τ : ‖τ‖ ≤ R :=
      chord_norm_le hR0 (Complex.norm_exp_ofReal_mul_I _) (Complex.norm_exp_ofReal_mul_I _) ht
    have hden := chord_norm_one_sub_ge hx hc₀_pos hR hu_re.ge hv_re.ge ht
    rw [borelPoleIntegrand_def, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hx.le, Complex.norm_exp, Complex.neg_re, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hC.le]
    calc x ^ 2 * ‖τ‖ * Real.exp (-τ.re) / (C * ‖1 - (x : ℂ) * τ‖)
        ≤ x ^ 2 * R * Real.exp (-(c₀ * R)) / (C * 1) :=
          div_le_div₀ (by positivity)
            (mul_le_mul (mul_le_mul_of_nonneg_left hnorm_τ (by positivity))
              (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity))
            (mul_pos hC zero_lt_one) (mul_le_mul_of_nonneg_left hden hC.le)
      _ = (x ^ 2 / C) * R ^ 1 * Real.exp (-c₀ * R) := by rw [← neg_mul]; ring
  have h_tri : ∀ᶠ (R : ℝ) in atTop,
      ContinuousOn (borelPoleIntegrand x C)
        (segment ℝ 0 ((R : ℂ) * u) ∪ segment ℝ ((R : ℂ) * u) ((R : ℂ) * v) ∪
          segment ℝ ((R : ℂ) * v) 0) ∧
      ∫ t in (0 : ℝ)..3,
        deriv (TauCeti.Green.triangleCurve 0 ((R : ℂ) * u) ((R : ℂ) * v)) t •
          borelPoleIntegrand x C
            (TauCeti.Green.triangleCurve 0 ((R : ℂ) * u) ((R : ℂ) * v) t) =
        -(2 * (Real.pi : ℂ) * Complex.I * (Complex.exp (-τ₀) / (C : ℂ))) := by
    filter_upwards [eventually_gt_atTop R₀] with R hR
    have hR_pos : 0 < R := (by positivity : (0 : ℝ) ≤ R₀).trans_lt hR
    let p : ℂ := (R : ℂ) * u
    let q : ℂ := (R : ℂ) * v
    let γ : ℝ → ℂ := TauCeti.Green.triangleCurve 0 p q
    have ha_gt : 1 / x < R * c₀ := by
      have hc₀_sq : 2 / (x * c₀) * c₀ = 2 / x := by field_simp [hx.ne', hc₀_pos.ne']
      have h2 : 2 / x < R * c₀ := by rw [← hc₀_sq]; exact mul_lt_mul_of_pos_right hR hc₀_pos
      linarith [show 1 / x < 2 / x by exact div_lt_div_of_pos_right (by norm_num) hx]
    have hp_re : p.re = R * c₀ := by
      dsimp [p]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hu_re]
    have hp_im : p.im = -(R * c₀) := by
      dsimp [p]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, hu_im]; ring
    have hq_re : q.re = R * c₀ := by
      dsimp [q]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hv_re]
    have hq_im : q.im = R * c₀ := by
      dsimp [q]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, hv_im]
    have hτ₀_avoid : ∀ w ∈ segment ℝ 0 p ∪ segment ℝ p q ∪ segment ℝ q 0, w ≠ τ₀ := by
      rintro w ((⟨a, b, _, _, hab, heq⟩ | ⟨a, b, _, _, hab, heq⟩) | ⟨a, b, _, _, hab, heq⟩) rfl
      · have him := congrArg Complex.im heq
        simp only [smul_zero, zero_add, Complex.smul_im, smul_eq_mul, hp_im,
          Complex.ofReal_im, τ₀] at him
        have hb0 : b = 0 := by nlinarith [mul_pos hR_pos hc₀_pos]
        have hre := congrArg Complex.re heq
        simp only [hb0, zero_smul, add_zero, Complex.ofReal_re, τ₀] at hre
        linarith [one_div_pos.mpr hx, show (0 : ℝ) = 1 / x by simpa using hre]
      · have hre := congrArg Complex.re heq
        simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, hp_re, hq_re,
          Complex.ofReal_re, τ₀] at hre
        have hsum : a * (R * c₀) + b * (R * c₀) = R * c₀ := by rw [← add_mul, hab, one_mul]
        linarith
      · have him := congrArg Complex.im heq
        simp only [smul_zero, add_zero, Complex.smul_im, smul_eq_mul, hq_im,
          Complex.ofReal_im, τ₀] at him
        have ha0 : a = 0 := by nlinarith [mul_pos hR_pos hc₀_pos]
        have hre := congrArg Complex.re heq
        simp only [ha0, zero_smul, Complex.ofReal_re, τ₀] at hre
        linarith [one_div_pos.mpr hx, show (0 : ℝ) = 1 / x by simpa using hre]
    have hτ₀_γ : ∀ t ∈ Set.uIcc (0 : ℝ) 3, γ t ≠ τ₀ := fun t ht ↦ hτ₀_avoid (γ t)
      (by rw [← TauCeti.Green.image_triangleCurve]
          exact ⟨t, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ ht, rfl⟩)
    have hf_cont : ContinuousOn (borelPoleIntegrand x C)
        (segment ℝ 0 p ∪ segment ℝ p q ∪ segment ℝ q 0) := by
      intro w hw
      refine ContinuousAt.continuousWithinAt ?_
      rw [show borelPoleIntegrand x C = fun τ ↦
          ((x : ℂ) ^ 2 * τ * Complex.exp (-τ)) / ((C : ℂ) * (1 - (x : ℂ) * τ)) from
        funext (borelPoleIntegrand_def x C)]
      refine ContinuousAt.div (by fun_prop) (by fun_prop)
        (mul_ne_zero hC_ne fun h0 ↦ hτ₀_avoid w hw ?_)
      exact mul_left_cancel₀ hx_ne ((sub_eq_zero.mp h0).symm.trans hxτ₀.symm)
    refine ⟨hf_cont, ?_⟩
    have hγ_pc1 := isPiecewiseC1On_triangleCurve 0 p q
    have hclosed : γ 0 = γ 3 := by simp [γ]
    have hcauchy_slope := TauCeti.Contour.cauchyTheorem_starConvex
      (convex_univ.starConvex (Set.mem_univ 0)) isOpen_univ hgSlope_diff hγ_pc1
      (fun _ _ ↦ Set.mem_univ _) hclosed
    have hdet : 0 < TauCeti.Green.triangleDet 0 p q := by
      rw [TauCeti.Green.triangleDet_def, sub_zero, sub_zero, hp_re, hp_im, hq_re, hq_im]
      nlinarith [mul_pos hR_pos hc₀_pos]
    have hwind := TauCeti.Green.windingNumber_triangleCurve_eq_one hdet
      (triangle_interior_mem_of_symm (one_div_pos.mpr hx) ha_gt hp_re hp_im hq_re hq_im)
    have hcif_raw := TauCeti.Contour.cauchyIntegralFormula_starConvex
      (f := fun _ : ℂ ↦ (1 : ℂ)) (z := τ₀) (convex_univ.starConvex (Set.mem_univ 0))
      isOpen_univ (differentiableOn_const (1 : ℂ)) hγ_pc1 (fun _ _ ↦ Set.mem_univ _)
      hclosed hτ₀_γ
    have hcif : ∫ t in (0 : ℝ)..3, deriv γ t • ((1 : ℂ) / (γ t - τ₀)) =
        2 * (Real.pi : ℂ) * Complex.I := by
      have hcif' := hcif_raw
      rw [hwind, mul_one] at hcif'
      simpa only [γ, smul_eq_mul, one_div, mul_one] using hcif'
    have hint_g := hγ_pc1.intervalIntegrable_deriv_smul_comp
      (hgSlope_diff.continuousOn.mono (Set.subset_univ _))
    have hint_pole : IntervalIntegrable
        (fun t ↦ deriv γ t • ((Complex.exp (-τ₀) / (C : ℂ)) * (γ t - τ₀)⁻¹)) volume 0 3 := by
      refine hγ_pc1.intervalIntegrable_deriv_smul_comp
        (f := fun w : ℂ ↦ (Complex.exp (-τ₀) / (C : ℂ)) * (w - τ₀)⁻¹) ?_
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀
        (continuous_id.sub continuous_const).continuousOn ?_)
      rintro w ⟨t, ht, rfl⟩; exact sub_ne_zero.mpr (hτ₀_γ t ht)
    have hcongr : (∫ t in (0 : ℝ)..3, deriv γ t • borelPoleIntegrand x C (γ t)) =
        (∫ t in (0 : ℝ)..3, deriv γ t • gSlope (γ t)) -
          ∫ t in (0 : ℝ)..3,
            deriv γ t • ((Complex.exp (-τ₀) / (C : ℂ)) * (γ t - τ₀)⁻¹) := by
      rw [← intervalIntegral.integral_sub hint_g hint_pole]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [hsplit_eq (γ t) (hτ₀_γ t ht), smul_sub]
    have hpole_eval : (∫ t in (0 : ℝ)..3,
          deriv γ t • ((Complex.exp (-τ₀) / (C : ℂ)) * (γ t - τ₀)⁻¹)) =
        2 * (Real.pi : ℂ) * Complex.I * (Complex.exp (-τ₀) / (C : ℂ)) := by
      have hrew : (fun t : ℝ ↦ deriv γ t • ((Complex.exp (-τ₀) / (C : ℂ)) * (γ t - τ₀)⁻¹)) =
          fun t : ℝ ↦ (Complex.exp (-τ₀) / (C : ℂ)) * (deriv γ t • (1 / (γ t - τ₀))) := by
        ext t; simp [smul_eq_mul]; ring
      rw [hrew, intervalIntegral.integral_const_mul, hcif]; ring
    dsimp only [γ, p, q] at hcongr hcauchy_slope hpole_eval
    rw [hcongr, hcauchy_slope, zero_sub, hpole_eval]
  have heq := ray_integral_sub_of_triangle_bound hint_minus hint_plus
    (Complex.norm_exp_ofReal_mul_I _) (Complex.norm_exp_ofReal_mul_I _) R₀ hc₀_pos 1 (by positivity)
    hbound h_tri
  have hexp_real : Complex.exp (-τ₀) = (Real.exp (-1 / x) : ℂ) := by
    dsimp [τ₀]; rw [← Complex.ofReal_neg, Complex.ofReal_exp]; congr 2; ring
  rw [hexp_real] at heq
  rw [lateralBorelPlus_def, lateralBorelMinus_def, lateralBorelRay_def, lateralBorelRay_def]
  change (∫ s in Set.Ioi (0 : ℝ), borelPoleIntegrand x C ((s : ℂ) * v) * v) -
      (∫ s in Set.Ioi (0 : ℝ), borelPoleIntegrand x C ((s : ℂ) * u) * u) =
    (2 * (Real.pi : ℂ) * Complex.I / (C : ℂ)) * (Real.exp (-1 / x) : ℂ)
  calc (∫ s in Set.Ioi (0 : ℝ), borelPoleIntegrand x C ((s : ℂ) * v) * v) -
        (∫ s in Set.Ioi (0 : ℝ), borelPoleIntegrand x C ((s : ℂ) * u) * u)
      = -((∫ s in Set.Ioi (0 : ℝ), borelPoleIntegrand x C ((s : ℂ) * u) * u) -
          (∫ s in Set.Ioi (0 : ℝ), borelPoleIntegrand x C ((s : ℂ) * v) * v)) := by ring
    _ = -(-(2 * (Real.pi : ℂ) * Complex.I * ((Real.exp (-1 / x) : ℂ) / (C : ℂ)))) := by rw [heq]
    _ = (2 * (Real.pi : ℂ) * Complex.I / (C : ℂ)) * (Real.exp (-1 / x) : ℂ) := by ring

/-- Exact lateral Borel jump formula:
$F_+(c_1) - F_-(c_1) = \frac{2\pi i}{C} e^{-1 / (C c_1)}$ for $C > 0$ and $c_1 > 0$. -/
theorem lateralBorelPlus_sub_lateralBorelMinus {C c₁ : ℝ} (hC : 0 < C) (hc₁ : 0 < c₁) :
    lateralBorelPlus C c₁ - lateralBorelMinus C c₁ =
      (2 * Real.pi * Complex.I / (C : ℂ)) * (Real.exp (-1 / (C * c₁)) : ℂ) :=
  lateralBorelPlus_sub_lateralBorelMinus_aux hC hc₁

/-- Imaginary part of $F_+(c_1)$:
$\Im F_+(c_1) = \frac{\pi}{C} e^{-1 / (C c_1)}$ for $C > 0$ and $c_1 > 0$. -/
theorem lateralBorelPlus_im {C c₁ : ℝ} (hC : 0 < C) (hc₁ : 0 < c₁) :
    (lateralBorelPlus C c₁).im = Real.pi / C * Real.exp (-1 / (C * c₁)) := by
  have h := lateralBorelPlus_sub_lateralBorelMinus hC hc₁
  rw [lateralBorelMinus_eq_star] at h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add] at him
  have hrhs : ((2 * (Real.pi : ℂ) * Complex.I / (C : ℂ)) *
      (Real.exp (-1 / (C * c₁)) : ℂ)).im = 2 * Real.pi / C * Real.exp (-1 / (C * c₁)) := by
    have hrew : (2 * (Real.pi : ℂ) * Complex.I / (C : ℂ)) * (Real.exp (-1 / (C * c₁)) : ℂ) =
        ((2 * Real.pi / C * Real.exp (-1 / (C * c₁)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hrhs] at him
  have h2 : 2 * Real.pi / C * Real.exp (-1 / (C * c₁)) =
      2 * (Real.pi / C * Real.exp (-1 / (C * c₁))) := by ring
  linarith

/-- Real part of $F_-(c_1)$: $\Re F_-(c_1) = g_0(c_1)$. -/
theorem lateralBorelMinus_re (C c₁ : ℝ) :
    (lateralBorelMinus C c₁).re = ambiguityLowerFun C c₁ := by
  rw [lateralBorelMinus_eq_star, Complex.star_def, Complex.conj_re, ambiguityLowerFun_def]

/-- Imaginary part of $F_-(c_1)$:
$\Im F_-(c_1) = -\frac{\pi}{C} e^{-1 / (C c_1)}$ for $C > 0$ and $c_1 > 0$. -/
theorem lateralBorelMinus_im {C c₁ : ℝ} (hC : 0 < C) (hc₁ : 0 < c₁) :
    (lateralBorelMinus C c₁).im = -(Real.pi / C * Real.exp (-1 / (C * c₁))) := by
  rw [lateralBorelMinus_eq_star, Complex.star_def, Complex.conj_im, lateralBorelPlus_im hC hc₁]

end ContourAndJump

/-! ### Ray Rotation and Gevrey-1 Asymptotic Bounds for `g₀` and `g₁` -/

section GevreyBounds

private def slitPlaneRight (x : ℝ) : Set ℂ :=
  {τ : ℂ | ¬ (1 / x ≤ τ.re ∧ τ.im = 0)}

private lemma isOpen_slitPlaneRight (x : ℝ) : IsOpen (slitPlaneRight x) := by
  have hcl : IsClosed ({τ : ℂ | 1 / x ≤ τ.re} ∩ {τ : ℂ | τ.im = 0}) :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  exact (show slitPlaneRight x = ({τ : ℂ | 1 / x ≤ τ.re} ∩ {τ : ℂ | τ.im = 0})ᶜ by ext; rfl) ▸
    hcl.isOpen_compl

private lemma starConvex_slitPlaneRight {x : ℝ} (hx : 0 < x) :
    StarConvex ℝ (0 : ℂ) (slitPlaneRight x) := by
  intro τ hτ a b ha hb hab
  rw [smul_zero, zero_add]
  rintro ⟨hre, him⟩
  apply hτ
  have h1x : 0 < 1 / x := one_div_pos.mpr hx
  have hb_pos : 0 < b := by
    by_contra hb0
    have hbeq : b = 0 := le_antisymm (not_lt.mp hb0) hb
    simp [hbeq] at hre; linarith
  have hτ_im : τ.im = 0 :=
    (mul_eq_zero.mp (by simpa [Complex.smul_im] using him)).resolve_left hb_pos.ne'
  have hbτ : 1 / x ≤ b * τ.re := by simpa [Complex.smul_re] using hre
  exact ⟨by nlinarith [show b ≤ 1 by linarith, show 0 < τ.re by nlinarith], hτ_im⟩

private lemma pow_exp_ray_eq_factorial (m : ℕ) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < Real.pi / 2) :
    (∫ s in Set.Ioi (0 : ℝ),
        ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I)) ^ m *
          Complex.exp (-((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I))) *
          Complex.exp ((ε : ℂ) * Complex.I)) =
      ((m.factorial : ℝ) : ℂ) := by
  let u : ℂ := (1 : ℂ)
  let v : ℂ := Complex.exp ((ε : ℂ) * Complex.I)
  let f : ℂ → ℂ := fun τ ↦ τ ^ m * Complex.exp (-τ)
  have hf_diff : DifferentiableOn ℂ f Set.univ := fun _ _ ↦
    ((differentiableAt_id.pow m).mul differentiableAt_id.neg.cexp).differentiableWithinAt
  have hcos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hε₁⟩
  have hbound : ∀ R : ℝ, 0 ≤ R → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖f ((R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u))‖ ≤
        1 * R ^ m * Real.exp (-Real.cos ε * R) := fun R hR t ht ↦ by
    set τ : ℂ := (R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u)
    have hre_ge : Real.cos ε * R ≤ τ.re := chord_re_ge hR (by simpa [u] using Real.cos_le_one ε)
      (by dsimp [v]; rw [exp_ofReal_mul_I_re]) ht
    have hnorm_le : ‖τ‖ ≤ R := chord_norm_le hR (by simp [u]) (Complex.norm_exp_ofReal_mul_I ε) ht
    dsimp [f]
    rw [norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re, one_mul]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm_le m)
      (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
  have h_tri : ∀ᶠ (R : ℝ) in atTop,
      ContinuousOn f (segment ℝ 0 ((R : ℂ) * u) ∪ segment ℝ ((R : ℂ) * u) ((R : ℂ) * v) ∪
        segment ℝ ((R : ℂ) * v) 0) ∧
      ∫ t in (0 : ℝ)..3,
        deriv (TauCeti.Green.triangleCurve 0 ((R : ℂ) * u) ((R : ℂ) * v)) t •
          f (TauCeti.Green.triangleCurve 0 ((R : ℂ) * u) ((R : ℂ) * v) t) = 0 := by
    filter_upwards [eventually_gt_atTop 0] with R _
    exact ⟨hf_diff.continuousOn.mono (Set.subset_univ _), TauCeti.Contour.cauchyTheorem_starConvex
      (convex_univ.starConvex (Set.mem_univ 0)) isOpen_univ hf_diff
      (isPiecewiseC1On_triangleCurve 0 ((R : ℂ) * u) ((R : ℂ) * v))
      (fun _ _ ↦ Set.mem_univ _) (by simp)⟩
  have heq := ray_integral_sub_of_triangle_bound
    (by simpa [u, f] using integrableOn_pow_exp_ray m (ε := 0) (by simp))
    (by simpa [v, f] using integrableOn_pow_exp_ray m hcos)
    (by simp [u]) (Complex.norm_exp_ofReal_mul_I ε) 0 hcos m zero_le_one hbound h_tri
  have hint_real : (∫ s in Set.Ioi (0 : ℝ), f ((s : ℂ) * u) * u) = ((m.factorial : ℝ) : ℂ) := by
    have heq_fn : (fun s : ℝ ↦ f ((s : ℂ) * u) * u) =
        fun s : ℝ ↦ Complex.ofRealCLM (s ^ m * Real.exp (-s)) := by ext s; simp [f, u]
    have hint_r : IntegrableOn (fun s : ℝ ↦ s ^ m * Real.exp (-s)) (Set.Ioi 0) := by
      simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi m zero_lt_one
    rw [heq_fn, Complex.ofRealCLM.integral_comp_comm hint_r, Complex.ofRealCLM_apply]
    have hval := TauCeti.integral_pow_mul_exp_neg_mul_Ioi m zero_lt_one
    simp only [one_mul, one_pow, div_one] at hval; rw [hval]
  calc
    (∫ s in Set.Ioi (0 : ℝ), ((s : ℂ) * v) ^ m * Complex.exp (-((s : ℂ) * v)) * v)
        = ∫ s in Set.Ioi (0 : ℝ), f ((s : ℂ) * u) * u := by linear_combination -heq
    _ = ((m.factorial : ℝ) : ℂ) := hint_real

private lemma remainder_ray_rotate {x : ℝ} (hx : 0 < x) (N : ℕ) {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    (∫ s in Set.Ioi (0 : ℝ),
        ((s : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) ^ N *
          Complex.exp (-((s : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) /
          (1 - (x : ℂ) * ((s : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) *
          Complex.exp ((α : ℂ) * Complex.I)) =
      (∫ s in Set.Ioi (0 : ℝ),
        ((s : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) ^ N *
          Complex.exp (-((s : ℂ) * Complex.exp ((β : ℂ) * Complex.I))) /
          (1 - (x : ℂ) * ((s : ℂ) * Complex.exp ((β : ℂ) * Complex.I))) *
          Complex.exp ((β : ℂ) * Complex.I)) := by
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  let v : ℂ := Complex.exp ((β : ℂ) * Complex.I)
  let f : ℂ → ℂ := fun τ ↦ τ ^ N * Complex.exp (-τ) / (1 - (x : ℂ) * τ)
  have hcos_α : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁⟩
  have hsin_α : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα₀ (by linarith)).ne'
  have hcos_β : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ₁⟩
  have hsin_β : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ₀ (by linarith)).ne'
  have hu_im : 0 < u.im := by
    dsimp [u]; rw [exp_ofReal_mul_I_im]; exact Real.sin_pos_of_pos_of_lt_pi hα₀ (by linarith)
  have hv_im : 0 < v.im := by
    dsimp [v]; rw [exp_ofReal_mul_I_im]; exact Real.sin_pos_of_pos_of_lt_pi hβ₀ (by linarith)
  have hf_diff : DifferentiableOn ℂ f (slitPlaneRight x) := fun τ hτ ↦
    (((differentiableAt_id.pow N).mul differentiableAt_id.neg.cexp).div
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
      fun h0 ↦ hτ (by
        have hxt : (x : ℂ) * τ = 1 := (sub_eq_zero.mp h0).symm
        have hτ_eq : τ = ((1 / x : ℝ) : ℂ) := by
          push_cast; exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne')
            (by rw [hxt]; field_simp [hx.ne'])
        simp [hτ_eq])).differentiableWithinAt
  have h0_mem : (0 : ℂ) ∈ slitPlaneRight x := fun ⟨hre, _⟩ ↦ by
    simp only [Complex.zero_re] at hre; linarith [one_div_pos.mpr hx]
  let c₀ : ℝ := min (Real.cos α) (Real.cos β)
  have hc₀_pos : 0 < c₀ := lt_min hcos_α hcos_β
  have hbound : ∀ R : ℝ, 2 / (x * c₀) ≤ R → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖f ((R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u))‖ ≤
        1 * R ^ N * Real.exp (-c₀ * R) := fun R hR t ht ↦ by
    have hR0 : 0 ≤ R := (by positivity : (0 : ℝ) ≤ 2 / (x * c₀)).trans hR
    have hu_re : c₀ ≤ u.re := by dsimp [u]; rw [exp_ofReal_mul_I_re]; exact min_le_left _ _
    have hv_re : c₀ ≤ v.re := by dsimp [v]; rw [exp_ofReal_mul_I_re]; exact min_le_right _ _
    set τ : ℂ := (R : ℂ) * u + (t : ℂ) * ((R : ℂ) * v - (R : ℂ) * u)
    have hre_ge : c₀ * R ≤ τ.re := chord_re_ge hR0 hu_re hv_re ht
    have hnorm_le : ‖τ‖ ≤ R :=
      chord_norm_le hR0 (Complex.norm_exp_ofReal_mul_I α) (Complex.norm_exp_ofReal_mul_I β) ht
    have hseg := chord_norm_one_sub_ge hx hc₀_pos hR hu_re hv_re ht
    dsimp [f]; rw [norm_div, norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re]
    calc
      ‖τ‖ ^ N * Real.exp (-τ.re) / ‖1 - (x : ℂ) * τ‖
          ≤ R ^ N * Real.exp (-(c₀ * R)) / 1 :=
            div_le_div₀ (by positivity)
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm_le N)
                (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity))
              zero_lt_one hseg
      _ = 1 * R ^ N * Real.exp (-c₀ * R) := by rw [← neg_mul]; ring
  have h_tri : ∀ᶠ (R : ℝ) in atTop,
      ContinuousOn f (segment ℝ 0 ((R : ℂ) * u) ∪ segment ℝ ((R : ℂ) * u) ((R : ℂ) * v) ∪
        segment ℝ ((R : ℂ) * v) 0) ∧
      ∫ t in (0 : ℝ)..3,
        deriv (TauCeti.Green.triangleCurve 0 ((R : ℂ) * u) ((R : ℂ) * v)) t •
          f (TauCeti.Green.triangleCurve 0 ((R : ℂ) * u) ((R : ℂ) * v) t) = 0 := by
    filter_upwards [eventually_gt_atTop 0] with R hR
    let p : ℂ := (R : ℂ) * u
    let q : ℂ := (R : ℂ) * v
    have hp_im : 0 < p.im := by
      dsimp [p]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos hR hu_im
    have hq_im : 0 < q.im := by
      dsimp [q]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos hR hv_im
    have hseg_mem : segment ℝ 0 p ∪ segment ℝ p q ∪ segment ℝ q 0 ⊆ slitPlaneRight x := by
      rintro w ((⟨a, b, ha, hb, hab, heq⟩ | ⟨a, b, ha, hb, hab, heq⟩) | ⟨a, b, ha, hb, hab, heq⟩)
      · rcases eq_or_lt_of_le hb with rfl | hb0
        · rw [← heq]; simpa using h0_mem
        · exact fun ⟨_, him⟩ ↦ (mul_pos hb0 hp_im).ne' (by
            have h := congrArg Complex.im heq
            simp only [smul_zero, zero_add, Complex.smul_im, smul_eq_mul] at h; linarith)
      · refine fun ⟨_, him⟩ ↦ ?_
        have h := congrArg Complex.im heq
        simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at h
        rcases eq_or_lt_of_le ha with rfl | ha0
        · have hb1 : b = 1 := by linarith
          subst hb1; rw [zero_mul, zero_add, one_mul] at h; linarith
        · nlinarith
      · rcases eq_or_lt_of_le ha with rfl | ha0
        · rw [← heq]; simpa using h0_mem
        · exact fun ⟨_, him⟩ ↦ (mul_pos ha0 hq_im).ne' (by
            have h := congrArg Complex.im heq
            simp only [smul_zero, add_zero, Complex.smul_im, smul_eq_mul] at h; linarith)
    have hγ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 3,
        TauCeti.Green.triangleCurve 0 p q t ∈ slitPlaneRight x := fun t ht ↦
      hseg_mem (by rw [← TauCeti.Green.image_triangleCurve]
                   exact ⟨t, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ ht, rfl⟩)
    exact ⟨hf_diff.continuousOn.mono hseg_mem,
      TauCeti.Contour.cauchyTheorem_starConvex (starConvex_slitPlaneRight hx)
        (isOpen_slitPlaneRight x) hf_diff (isPiecewiseC1On_triangleCurve 0 p q) hγ_mem (by simp)⟩
  exact sub_eq_zero.mp (ray_integral_sub_of_triangle_bound
    (integrableOn_remainder_ray x N hcos_α hsin_α)
    (integrableOn_remainder_ray x N hcos_β hsin_β)
    (Complex.norm_exp_ofReal_mul_I α) (Complex.norm_exp_ofReal_mul_I β)
    (2 / (x * c₀)) hc₀_pos N zero_le_one hbound h_tri)

private lemma exp_neg_le_one_sub_add_half_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let h : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt h (u - 1 + Real.exp (-u)) u := fun u _ ↦ by
    have hd := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
      ((hasDerivAt_pow 2 u).div_const 2)).sub (hasDerivAt_neg u).exp
    exact (show (0 - 1 + (2 : ℕ) * u ^ (2 - 1) / 2 - Real.exp (-u) * -1 : ℝ) =
      u - 1 + Real.exp (-u) by norm_num; ring) ▸ hd
  have hmono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun _ _ ↦ (by fun_prop : Continuous h).continuousWithinAt)
      (fun u hu ↦ (hderiv u (interior_subset hu)).hasDerivWithinAt)
      (fun u _ ↦ by linarith [Real.add_one_le_exp (-u)])
  have hle : h 0 ≤ h t := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have h0 : h 0 = 0 := by simp [h]
  dsimp [h] at hle h0; linarith

private lemma lateralBorelPlus_decomp {C c₁ : ℝ} (hC : 0 < C) {N : ℕ} (hN : 1 ≤ N) :
    let x : ℝ := C * c₁
    let c : Fin 4 → ℝ := c₁ • Pi.single (0 : Fin 4) (1 : ℝ)
    let v : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
    lateralBorelPlus C c₁ =
      ((∑ p ∈ Finset.Icc 2 N, homogPartReal (singleAxisPoleBeta C) p c : ℝ) : ℂ) +
        ((x ^ (N + 1) / C : ℝ) : ℂ) *
          ∫ s in Set.Ioi (0 : ℝ),
            ((s : ℂ) * v) ^ N * Complex.exp (-((s : ℂ) * v)) /
              (1 - (x : ℂ) * ((s : ℂ) * v)) * v := by
  intro x c v
  have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hsin : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have hsplit : ∀ s : ℝ,
      borelPoleIntegrand x C ((s : ℂ) * v) * v =
        (∑ q ∈ Finset.range (N - 1),
          ((x : ℂ) ^ (q + 2) / (C : ℂ)) *
            (((s : ℂ) * v) ^ (q + 1) * Complex.exp (-((s : ℂ) * v)) * v)) +
        ((x : ℂ) ^ (N + 1) / (C : ℂ)) *
          (((s : ℂ) * v) ^ N * Complex.exp (-((s : ℂ) * v)) /
            (1 - (x : ℂ) * ((s : ℂ) * v)) * v) := fun s ↦ by
    let τ : ℂ := (s : ℂ) * v
    have h1x : 1 - (x : ℂ) * τ ≠ 0 := one_sub_ray_ne_zero x s (Real.pi / 4) hsin
    have hgeom : (1 - (x : ℂ) * τ) * ∑ q ∈ Finset.range (N - 1), ((x : ℂ) * τ) ^ q +
        ((x : ℂ) * τ) ^ (N - 1) = 1 := by
      have h := geom_sum_mul ((x : ℂ) * τ) (N - 1); linear_combination -h
    have hinv : (1 - (x : ℂ) * τ)⁻¹ =
        (∑ q ∈ Finset.range (N - 1), ((x : ℂ) * τ) ^ q) +
          ((x : ℂ) * τ) ^ (N - 1) / (1 - (x : ℂ) * τ) := by
      apply mul_left_cancel₀ h1x
      rw [mul_inv_cancel₀ h1x, mul_add, mul_div_cancel₀ _ h1x]
      exact hgeom.symm
    rw [borelPoleIntegrand_def, div_eq_mul_inv, mul_inv, hinv]
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [mul_pow]; ring
    · have hpow_x : (x : ℂ) ^ 2 * (x : ℂ) ^ (N - 1) = (x : ℂ) ^ (N + 1) := by
        rw [← pow_add, show 2 + (N - 1) = N + 1 by omega]
      have hpow_τ : τ * τ ^ (N - 1) = τ ^ N := by
        conv_rhs => rw [show N = 1 + (N - 1) by omega, pow_add, pow_one]
      rw [mul_pow]
      calc ((x : ℂ) ^ 2 * τ * Complex.exp (-τ)) *
            ((C : ℂ)⁻¹ * ((x : ℂ) ^ (N - 1) * τ ^ (N - 1) / (1 - (x : ℂ) * τ))) * v
          = ((x : ℂ) ^ 2 * (x : ℂ) ^ (N - 1) / (C : ℂ)) *
              ((τ * τ ^ (N - 1)) * Complex.exp (-τ) / (1 - (x : ℂ) * τ) * v) := by ring
        _ = ((x : ℂ) ^ (N + 1) / (C : ℂ)) *
              (τ ^ N * Complex.exp (-τ) / (1 - (x : ℂ) * τ) * v) := by rw [hpow_x, hpow_τ]
  have hint_q : ∀ q ∈ Finset.range (N - 1), IntegrableOn
      (fun s : ℝ ↦ ((x : ℂ) ^ (q + 2) / (C : ℂ)) *
        (((s : ℂ) * v) ^ (q + 1) * Complex.exp (-((s : ℂ) * v)) * v)) (Set.Ioi 0) :=
    fun q _ ↦ (integrableOn_pow_exp_ray (q + 1) hcos).const_mul _
  have hint_rem : IntegrableOn
      (fun s : ℝ ↦ ((x : ℂ) ^ (N + 1) / (C : ℂ)) *
        (((s : ℂ) * v) ^ N * Complex.exp (-((s : ℂ) * v)) /
          (1 - (x : ℂ) * ((s : ℂ) * v)) * v)) (Set.Ioi 0) :=
    (integrableOn_remainder_ray x N hcos hsin).const_mul _
  rw [lateralBorelPlus_def, lateralBorelRay_def,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ hsplit s,
    MeasureTheory.integral_add (integrable_finsetSum _ hint_q) hint_rem,
    MeasureTheory.integral_finsetSum _ hint_q, MeasureTheory.integral_const_mul]
  have hsum_part : (∑ q ∈ Finset.range (N - 1),
        ∫ s in Set.Ioi (0 : ℝ), ((x : ℂ) ^ (q + 2) / (C : ℂ)) *
          (((s : ℂ) * v) ^ (q + 1) * Complex.exp (-((s : ℂ) * v)) * v)) =
      ((∑ p ∈ Finset.Icc 2 N, homogPartReal (singleAxisPoleBeta C) p c : ℝ) : ℂ) := by
    have hterm (q : ℕ) :
        (∫ s in Set.Ioi (0 : ℝ), ((x : ℂ) ^ (q + 2) / (C : ℂ)) *
            (((s : ℂ) * v) ^ (q + 1) * Complex.exp (-((s : ℂ) * v)) * v)) =
          ((homogPartReal (singleAxisPoleBeta C) (q + 2) c : ℝ) : ℂ) := by
      rw [MeasureTheory.integral_const_mul,
        pow_exp_ray_eq_factorial (q + 1) (by positivity) (by linarith [Real.pi_pos]),
        homogPartReal_singleAxisPoleBeta C (q + 2) c,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 ≤ q + 2) h,
        show c 0 = c₁ by simp [c], show q + 2 - 1 = q + 1 by omega]
      dsimp [x]; push_cast
      rw [mul_pow, pow_succ (C : ℂ) (q + 1)]
      field_simp [hC_ne]
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Complex.ofReal_sum]
    exact Finset.sum_bij (fun q _ ↦ q + 2)
      (fun q hq ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hq; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun p hp ↦ ⟨p - 2, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hp; omega),
        by have := Finset.mem_Icc.mp hp; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_part, show ((x ^ (N + 1) / C : ℝ) : ℂ) = (x : ℂ) ^ (N + 1) / (C : ℂ) by push_cast; rfl]

/-- Sharp Gevrey-1 remainder bound for $g_0 = \Re F_+$ along $(c_1, 0, 0, 0)$ ($c_1 > 0$):
$\left|g_0(c_1) - \sum_{p=2}^N b_p(\mathbf{c})\right| \le \frac{e}{C} (N+1)! \, (C c_1)^{N+1}$
for every integer $N \ge 1$. -/
theorem ambiguityLowerFun_gevrey_bound {C c₁ : ℝ} (hC : 0 < C) (hc₁ : 0 < c₁)
    {N : ℕ} (hN : 1 ≤ N) :
    |ambiguityLowerFun C c₁ -
        ∑ p ∈ Finset.Icc 2 N,
          homogPartReal (singleAxisPoleBeta C) p (c₁ • Pi.single (0 : Fin 4) (1 : ℝ))| ≤
      (Real.exp 1 / C) * ((N + 1).factorial : ℝ) * (C * c₁) ^ (N + 1) := by
  set x : ℝ := C * c₁
  have hx : 0 < x := mul_pos hC hc₁
  let c : Fin 4 → ℝ := c₁ • Pi.single (0 : Fin 4) (1 : ℝ)
  let S : ℝ := ∑ p ∈ Finset.Icc 2 N, homogPartReal (singleAxisPoleBeta C) p c
  have hdecomp := lateralBorelPlus_decomp (c₁ := c₁) hC hN
  dsimp at hdecomp
  let Rint : ℝ → ℂ := fun ε ↦ ∫ s in Set.Ioi (0 : ℝ),
    ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I)) ^ N *
      Complex.exp (-((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I))) /
      (1 - (x : ℂ) * ((s : ℂ) * Complex.exp ((ε : ℂ) * Complex.I))) *
      Complex.exp ((ε : ℂ) * Complex.I)
  have hre_diff : ambiguityLowerFun C c₁ - S =
      (((x ^ (N + 1) / C : ℝ) : ℂ) * Rint (Real.pi / 4)).re := by
    rw [ambiguityLowerFun_def, show S = ((S : ℝ) : ℂ).re from rfl, ← Complex.sub_re]
    congr 1; exact sub_eq_iff_eq_add'.mpr hdecomp
  let t₀ : ℝ := 1 / ((N : ℝ) + 1)
  let y₀ : ℝ := Real.exp (-t₀)
  have hy₀_pos : 0 < y₀ := Real.exp_pos _
  have hy₀_lt1 : y₀ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  let ε : ℝ := Real.arccos y₀
  have hε_pos : 0 < ε := Real.arccos_pos.mpr hy₀_lt1
  have hε_lt : ε < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hy₀_pos
  have hrot : Rint (Real.pi / 4) = Rint ε :=
    remainder_ray_rotate hx N (by positivity) (by linarith [Real.pi_pos]) hε_pos hε_lt
  have hcos_eq : Real.cos ε = y₀ := Real.cos_arccos (by linarith) hy₀_lt1.le
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε_pos (by linarith)
  have hcos_pos : 0 < Real.cos ε := hcos_eq ▸ hy₀_pos
  have hcos_pow : (Real.cos ε) ^ (N + 1) = (Real.exp 1)⁻¹ := by
    rw [hcos_eq]; dsimp [y₀, t₀]; rw [← Real.exp_nat_mul]
    have hexp : ((N + 1 : ℕ) : ℝ) * (-(1 / ((N : ℝ) + 1))) = -1 := by
      push_cast; field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
    rw [hexp, Real.exp_neg]
  have hsin_sq : 1 / ((N : ℝ) + 1) ≤ Real.sin ε ^ 2 := by
    have h1 : Real.sin ε ^ 2 = 1 - Real.exp (-(2 / ((N : ℝ) + 1))) := by
      have hsq : Real.cos ε ^ 2 = Real.exp (-(2 / ((N : ℝ) + 1))) := by
        rw [hcos_eq]; dsimp [y₀, t₀]; rw [← Real.exp_nat_mul]; congr 1; ring
      linarith [Real.sin_sq_add_cos_sq ε]
    have h2 := exp_neg_le_one_sub_add_half_sq (show 0 ≤ 2 / ((N : ℝ) + 1) by positivity)
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hdiff : 1 / ((N : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) - (2 / ((N : ℝ) + 1)) ^ 2 / 2 := by
      rw [← sub_nonneg, show 2 / ((N : ℝ) + 1) - (2 / ((N : ℝ) + 1)) ^ 2 / 2 -
          1 / ((N : ℝ) + 1) = (N - 1) / ((N : ℝ) + 1) ^ 2 by field_simp; ring]
      exact div_nonneg (sub_nonneg.mpr hN_real) (by positivity)
    linarith
  have hinv_sin : (Real.sin ε)⁻¹ ≤ Real.sqrt ((N : ℝ) + 1) := by
    rw [← Real.sqrt_sq hsin_pos.le, ← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (by simpa [one_div] using inv_anti₀ (by positivity) hsin_sq)
  have hsqrt_le : Real.sqrt ((N : ℝ) + 1) ≤ (N : ℝ) + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith
  have hint_norm : ‖Rint ε‖ ≤ Real.exp 1 * ((N + 1).factorial : ℝ) := by
    let u : ℂ := Complex.exp ((ε : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I ε
    have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
        ‖((s : ℂ) * u) ^ N * Complex.exp (-((s : ℂ) * u)) / (1 - (x : ℂ) * ((s : ℂ) * u)) * u‖ ≤
          (Real.sin ε)⁻¹ * (s ^ N * Real.exp (-(Real.cos ε * s))) := fun s hs ↦ by
      have hs0 : (0 : ℝ) ≤ s := (Set.mem_Ioi.mp hs).le
      rw [norm_mul, hu_norm, mul_one, norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs0, hu_norm, mul_one, norm_exp_neg_ray, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hs0 N) (Real.exp_pos _).le)
        hsin_pos (by simpa [abs_of_pos hsin_pos] using abs_sin_le_norm_one_sub_ray x s ε)
    calc ‖Rint ε‖ ≤ ∫ s in Set.Ioi (0 : ℝ),
          ‖((s : ℂ) * u) ^ N * Complex.exp (-((s : ℂ) * u)) /
            (1 - (x : ℂ) * ((s : ℂ) * u)) * u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Ioi (0 : ℝ), (Real.sin ε)⁻¹ * (s ^ N * Real.exp (-(Real.cos ε * s))) :=
          MeasureTheory.setIntegral_mono_on
            (integrableOn_remainder_ray x N hcos_pos hsin_pos.ne').norm
            ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi N hcos_pos).const_mul _)
            measurableSet_Ioi hpt
      _ = (Real.sin ε)⁻¹ * ((N.factorial : ℝ) / (Real.cos ε) ^ (N + 1)) := by
          rw [MeasureTheory.integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi N hcos_pos]
      _ = (Real.sin ε)⁻¹ * (Real.exp 1 * (N.factorial : ℝ)) := by
          rw [hcos_pow, div_inv_eq_mul]; ring
      _ ≤ ((N : ℝ) + 1) * (Real.exp 1 * (N.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (hinv_sin.trans hsqrt_le) (by positivity)
      _ = Real.exp 1 * ((N + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
  calc |ambiguityLowerFun C c₁ - S|
      = |(((x ^ (N + 1) / C : ℝ) : ℂ) * Rint (Real.pi / 4)).re| := by rw [hre_diff]
    _ ≤ ‖((x ^ (N + 1) / C : ℝ) : ℂ) * Rint (Real.pi / 4)‖ := Complex.abs_re_le_norm _
    _ = (x ^ (N + 1) / C) * ‖Rint ε‖ := by
        rw [hrot, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ (x ^ (N + 1) / C) * (Real.exp 1 * ((N + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = (Real.exp 1 / C) * ((N + 1).factorial : ℝ) * x ^ (N + 1) := by ring

/-- Common Gevrey-1 remainder bound for $g_0 = \Re F_+$ along $(c_1, 0, 0, 0)$ ($c_1 > 0$). -/
theorem ambiguityLowerFun_gevrey_bound_le {C c₁ : ℝ} (hC : 0 < C) (hc₁ : 0 < c₁)
    {N : ℕ} (hN : 1 ≤ N) :
    |ambiguityLowerFun C c₁ -
        ∑ p ∈ Finset.Icc 2 N,
          homogPartReal (singleAxisPoleBeta C) p (c₁ • Pi.single (0 : Fin 4) (1 : ℝ))| ≤
      ((Real.exp 1 + 2 * Real.pi) / C) * ((N + 1).factorial : ℝ) * (C * c₁) ^ (N + 1) := by
  refine (ambiguityLowerFun_gevrey_bound hC hc₁ hN).trans ?_
  have hle : Real.exp 1 ≤ Real.exp 1 + 2 * Real.pi := le_add_of_nonneg_right (by positivity)
  gcongr

/-- Common Gevrey-1 remainder bound for $g_1 = g_0 + \frac{2\pi}{C} e^{-1/(C c_1)}$ along
$(c_1, 0, 0, 0)$ ($c_1 > 0$):
$\left|g_1(c_1) - \sum_{p=2}^N b_p(\mathbf{c})\right| \le
\frac{e + 2\pi}{C} (N+1)! \, (C c_1)^{N+1}$ for every integer $N \ge 1$. -/
theorem ambiguityUpperFun_gevrey_bound {C c₁ : ℝ} (hC : 0 < C) (hc₁ : 0 < c₁)
    {N : ℕ} (hN : 1 ≤ N) :
    |ambiguityUpperFun C c₁ -
        ∑ p ∈ Finset.Icc 2 N,
          homogPartReal (singleAxisPoleBeta C) p (c₁ • Pi.single (0 : Fin 4) (1 : ℝ))| ≤
      ((Real.exp 1 + 2 * Real.pi) / C) * ((N + 1).factorial : ℝ) * (C * c₁) ^ (N + 1) := by
  have hexp : Real.exp (-1 / (C * c₁)) ≤ ((N + 1).factorial : ℝ) * (C * c₁) ^ (N + 1) :=
    exp_neg_inv_le_factorial_mul_pow (mul_pos hC hc₁) (by omega)
  have h1 := ambiguityLowerFun_gevrey_bound hC hc₁ hN
  rw [ambiguityUpperFun_def,
    show ambiguityLowerFun C c₁ + (2 * Real.pi / C) * Real.exp (-1 / (C * c₁)) -
        ∑ p ∈ Finset.Icc 2 N, homogPartReal (singleAxisPoleBeta C) p
          (c₁ • Pi.single (0 : Fin 4) (1 : ℝ)) =
      (ambiguityLowerFun C c₁ - ∑ p ∈ Finset.Icc 2 N,
        homogPartReal (singleAxisPoleBeta C) p (c₁ • Pi.single (0 : Fin 4) (1 : ℝ))) +
      (2 * Real.pi / C) * Real.exp (-1 / (C * c₁)) by ring]
  have habs_shift : |(2 * Real.pi / C) * Real.exp (-1 / (C * c₁))| ≤
      (2 * Real.pi / C) * ((N + 1).factorial : ℝ) * (C * c₁) ^ (N + 1) := by
    rw [abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 2 * Real.pi / C)]
  have htri := abs_add_le
    (ambiguityLowerFun C c₁ - ∑ p ∈ Finset.Icc 2 N,
      homogPartReal (singleAxisPoleBeta C) p (c₁ • Pi.single (0 : Fin 4) (1 : ℝ)))
    ((2 * Real.pi / C) * Real.exp (-1 / (C * c₁)))
  linarith [show (Real.exp 1 / C) * ((N + 1).factorial : ℝ) * (C * c₁) ^ (N + 1) +
      (2 * Real.pi / C) * ((N + 1).factorial : ℝ) * (C * c₁) ^ (N + 1) =
    ((Real.exp 1 + 2 * Real.pi) / C) * ((N + 1).factorial : ℝ) * (C * c₁) ^ (N + 1) by ring]

end GevreyBounds

/-! ### Sharp Ambiguity Theorem and Rate Optimality -/

section SharpAmbiguity

/-- Value-level lower bound: for any real number $y$,
$\max\{|y - g_0(c_1)|, |y - g_1(c_1)|\} \ge \frac{\pi}{C} e^{-1/(C \|\mathbf{c}\|_\infty)}$. -/
theorem ambiguity_lower_bound_val {C c₁ : ℝ} (hC : 0 < C) (hc₁ : 0 < c₁) (y : ℝ) :
    Real.pi / C * Real.exp (-1 / (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖)) ≤
      max |y - ambiguityLowerFun C c₁| |y - ambiguityUpperFun C c₁| := by
  rw [norm_smul_single_zero, abs_of_pos hc₁]
  have htri : |ambiguityUpperFun C c₁ - ambiguityLowerFun C c₁| ≤
      |y - ambiguityLowerFun C c₁| + |y - ambiguityUpperFun C c₁| := by
    rw [show ambiguityUpperFun C c₁ - ambiguityLowerFun C c₁ =
        (y - ambiguityLowerFun C c₁) - (y - ambiguityUpperFun C c₁) by ring]
    exact abs_sub _ _
  rw [ambiguityUpperFun_sub_ambiguityLowerFun, abs_of_nonneg (by positivity)] at htri
  have h2 : 2 * Real.pi / C * Real.exp (-1 / (C * c₁)) =
      2 * (Real.pi / C * Real.exp (-1 / (C * c₁))) := by ring
  linarith [le_max_left |y - ambiguityLowerFun C c₁| |y - ambiguityUpperFun C c₁|,
    le_max_right |y - ambiguityLowerFun C c₁| |y - ambiguityUpperFun C c₁|]

/-- Theorem `thm:ambiguity`(a): every summation rule $\mathcal{S}'$ whatsoever satisfies
$\max_{\lambda \in \{0, 1\}} |\mathcal{S}' B(\mathbf{c}) - g_\lambda(c_1)| \ge
\frac{\pi}{C} e^{-1/(C \|\mathbf{c}\|_\infty)}$. -/
theorem ambiguity_lower_bound {C c₁ : ℝ} (hC : 0 < C) (hc₁ : 0 < c₁)
    (S' : (MultiIndex 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    Real.pi / C * Real.exp (-1 / (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖)) ≤
      max |S' (singleAxisPoleBeta C) (c₁ • Pi.single 0 (1 : ℝ)) - ambiguityLowerFun C c₁|
          |S' (singleAxisPoleBeta C) (c₁ • Pi.single 0 (1 : ℝ)) - ambiguityUpperFun C c₁| :=
  ambiguity_lower_bound_val hC hc₁ (S' (singleAxisPoleBeta C) (c₁ • Pi.single 0 (1 : ℝ)))

/-- Theorem `thm:ambiguity`(b): no summation rule whatsoever can lie within
$o(e^{-1/(C c_1)})$ as $c_1 \to 0^+$ of every real function obeying the Gevrey-1 bounds of
`singleAxisPoleBeta C` along $(c_1, 0, 0, 0)$. -/
theorem no_rule_below_unit_exponent {C : ℝ} (hC : 0 < C) :
    ¬ ∃ S' : (MultiIndex 4 → ℝ) → (Fin 4 → ℝ) → ℝ,
      ∀ f : ℝ → ℝ,
        (∀ c₁ : ℝ, 0 < c₁ → ∀ N : ℕ, 1 ≤ N →
          |f c₁ - ∑ p ∈ Finset.Icc 2 N,
              homogPartReal (singleAxisPoleBeta C) p (c₁ • Pi.single 0 (1 : ℝ))| ≤
            ((Real.exp 1 + 2 * Real.pi) / C) * ((N + 1).factorial : ℝ) *
              (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖) ^ (N + 1)) →
        (fun c₁ : ℝ ↦ S' (singleAxisPoleBeta C) (c₁ • Pi.single 0 (1 : ℝ)) - f c₁) =o[𝓝[>] 0]
          (fun c₁ : ℝ ↦ Real.exp (-1 / (C * c₁))) := by
  rintro ⟨S', hS'⟩
  have hbound₀ : ∀ c₁ : ℝ, 0 < c₁ → ∀ N : ℕ, 1 ≤ N →
      |ambiguityLowerFun C c₁ - ∑ p ∈ Finset.Icc 2 N,
          homogPartReal (singleAxisPoleBeta C) p (c₁ • Pi.single 0 (1 : ℝ))| ≤
        ((Real.exp 1 + 2 * Real.pi) / C) * ((N + 1).factorial : ℝ) *
          (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖) ^ (N + 1) := fun c₁ hc₁ N hN ↦ by
    rw [norm_smul_single_zero, abs_of_pos hc₁]; exact ambiguityLowerFun_gevrey_bound_le hC hc₁ hN
  have hbound₁ : ∀ c₁ : ℝ, 0 < c₁ → ∀ N : ℕ, 1 ≤ N →
      |ambiguityUpperFun C c₁ - ∑ p ∈ Finset.Icc 2 N,
          homogPartReal (singleAxisPoleBeta C) p (c₁ • Pi.single 0 (1 : ℝ))| ≤
        ((Real.exp 1 + 2 * Real.pi) / C) * ((N + 1).factorial : ℝ) *
          (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖) ^ (N + 1) := fun c₁ hc₁ N hN ↦ by
    rw [norm_smul_single_zero, abs_of_pos hc₁]; exact ambiguityUpperFun_gevrey_bound hC hc₁ hN
  have hev₀ := (Asymptotics.isLittleO_iff.mp (hS' (ambiguityLowerFun C) hbound₀))
    (show 0 < Real.pi / (2 * C) by positivity)
  have hev₁ := (Asymptotics.isLittleO_iff.mp (hS' (ambiguityUpperFun C) hbound₁))
    (show 0 < Real.pi / (2 * C) by positivity)
  have hev : ∀ᶠ c₁ in 𝓝[>] (0 : ℝ),
      0 < c₁ ∧
      |S' (singleAxisPoleBeta C) (c₁ • Pi.single 0 (1 : ℝ)) - ambiguityLowerFun C c₁| ≤
        (Real.pi / (2 * C)) * Real.exp (-1 / (C * c₁)) ∧
      |S' (singleAxisPoleBeta C) (c₁ • Pi.single 0 (1 : ℝ)) - ambiguityUpperFun C c₁| ≤
        (Real.pi / (2 * C)) * Real.exp (-1 / (C * c₁)) := by
    filter_upwards [self_mem_nhdsWithin, hev₀, hev₁] with c₁ hc₁ h₀ h₁
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le] at h₀ h₁
    exact ⟨Set.mem_Ioi.mp hc₁, h₀, h₁⟩
  obtain ⟨c₁, hc₁, h₀, h₁⟩ := hev.exists
  have hlow := ambiguity_lower_bound hC hc₁ S'
  rw [norm_smul_single_zero, abs_of_pos hc₁] at hlow
  have hle : Real.pi / C * Real.exp (-1 / (C * c₁)) ≤
      Real.pi / (2 * C) * Real.exp (-1 / (C * c₁)) := hlow.trans (max_le h₀ h₁)
  have hcoeff := (mul_le_mul_iff_left₀ (Real.exp_pos (-1 / (C * c₁)))).mp hle
  exact not_le_of_gt (div_lt_div_of_pos_left Real.pi_pos hC (by linarith)) hcoeff

/-- Theorem `thm:ambiguity`(c): for every $\eta < 1$, there exists an admissible parameter pair
$p = (k, \vartheta)$ with $\eta < \vartheta_k < 1$ realizing both the optimal-truncation bound at
rate $\vartheta_k$ and exponential rate $\eta$, whereas no rule can reach rate $o(e^{-1/(C c_1)})$
across all Gevrey-1 admissible functions on `singleAxisPoleBeta C`. -/
theorem rate_optimality_of_summationRule {C : ℝ} (hC : 0 < C) :
    (∀ η : ℝ, η < 1 →
      ∃ p : AdmissibleParams, η < p.thetaK ∧ p.thetaK < 1 ∧
        (∀ (β : MultiIndex 4 → ℝ), IsAdmissibleCoeff C β →
          ∀ c : Fin 4 → ℝ, 0 < C * ‖c‖ → C * ‖c‖ ≤ min p.thetaK (1 - p.θ) →
            |summationRule C p.k p.θ β c -
                ∑ q ∈ Finset.Icc 2 (optimalOrder C p.k p.θ c), homogPartReal β q c| ≤
              ((gMajorant p.θ + 139 * lambdaMajorant p.θ *
                  (C * ‖c‖) ^ (-(5 : ℝ) / 2)) / C) *
                Real.exp (-p.thetaK / (C * ‖c‖)) ∧
            |summationRule C p.k p.θ β c -
                ∑ q ∈ Finset.Icc 2 (optimalOrder C p.k p.θ c), homogPartReal β q c| ≤
              ((gMajorant p.θ + 139 * lambdaMajorant p.θ *
                  (5 / (2 * Real.exp 1 * (p.thetaK - η))) ^ ((5 : ℝ) / 2)) / C) *
                Real.exp (-η / (C * ‖c‖)))) ∧
    (¬ ∃ S' : (MultiIndex 4 → ℝ) → (Fin 4 → ℝ) → ℝ,
      ∀ f : ℝ → ℝ,
        (∀ c₁ : ℝ, 0 < c₁ → ∀ N : ℕ, 1 ≤ N →
          |f c₁ - ∑ p ∈ Finset.Icc 2 N,
              homogPartReal (singleAxisPoleBeta C) p (c₁ • Pi.single 0 (1 : ℝ))| ≤
            ((Real.exp 1 + 2 * Real.pi) / C) * ((N + 1).factorial : ℝ) *
              (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖) ^ (N + 1)) →
        (fun c₁ : ℝ ↦ S' (singleAxisPoleBeta C) (c₁ • Pi.single 0 (1 : ℝ)) - f c₁) =o[𝓝[>] 0]
          (fun c₁ : ℝ ↦ Real.exp (-1 / (C * c₁)))) := by
  refine ⟨fun η hη ↦ ?_, no_rule_below_unit_exponent hC⟩
  obtain ⟨p, hp⟩ := exists_admissibleParams_thetaK_gt hη
  exact ⟨p, hp, p.thetaK_lt_one, fun β hβ c hx0 hx ↦
    ⟨optimal_truncation_bound_admissible hC p hβ hx0 hx,
     optimal_truncation_bound_exp_admissible hC p hβ hp hx0 hx⟩⟩

/-- **Theorem `thm:ambiguity` (Theorem 1.2(vi), Sharp ambiguity and optimality of the exponent):**
For $\beta =$ `singleAxisPoleBeta C` ($\in \mathcal{A}_C$) and $\mathbf{c} = (c_1, 0, 0, 0)$ with
$c_1 > 0$, there exist two real functions $g_0, g_1$ on $(0, \infty)$ differing by
$(2\pi / C) e^{-1/(C \|\mathbf{c}\|_\infty)}$ that both satisfy the Gevrey-1 bound
$\big|g_\lambda(c_1) - \sum_{p=2}^N b_p(\mathbf{c})\big| \le
\frac{e + 2\pi}{C} (N+1)! \, (C \|\mathbf{c}\|_\infty)^{N+1}$ for all $N \ge 1$.
Consequently: (a) every rule $\mathcal{S}'$ errs by at least
$\frac{\pi}{C} e^{-1/(C\|\mathbf{c}\|_\infty)}$ on one of $g_0, g_1$;
(b) no rule lies within $o(e^{-1/(C c_1)})$ of every such Gevrey-1 function;
and (c) $\mathcal{S}_{k,\vartheta}$ realizes every exponential rate $\eta < 1$. -/
theorem sharp_ambiguity {C : ℝ} (hC : 0 < C) :
    IsAdmissibleCoeff C (singleAxisPoleBeta C) ∧
    ∃ g₀ g₁ : ℝ → ℝ,
      (∀ c₁ : ℝ, 0 < c₁ →
        g₁ c₁ - g₀ c₁ =
          (2 * Real.pi / C) * Real.exp (-1 / (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖))) ∧
      (∀ c₁ : ℝ, 0 < c₁ → ∀ N : ℕ, 1 ≤ N →
        |g₀ c₁ - ∑ p ∈ Finset.Icc 2 N,
            homogPartReal (singleAxisPoleBeta C) p (c₁ • Pi.single 0 (1 : ℝ))| ≤
          ((Real.exp 1 + 2 * Real.pi) / C) * ((N + 1).factorial : ℝ) *
            (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖) ^ (N + 1)) ∧
      (∀ c₁ : ℝ, 0 < c₁ → ∀ N : ℕ, 1 ≤ N →
        |g₁ c₁ - ∑ p ∈ Finset.Icc 2 N,
            homogPartReal (singleAxisPoleBeta C) p (c₁ • Pi.single 0 (1 : ℝ))| ≤
          ((Real.exp 1 + 2 * Real.pi) / C) * ((N + 1).factorial : ℝ) *
            (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖) ^ (N + 1)) ∧
      (∀ S' : (MultiIndex 4 → ℝ) → (Fin 4 → ℝ) → ℝ, ∀ c₁ : ℝ, 0 < c₁ →
        Real.pi / C * Real.exp (-1 / (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖)) ≤
          max |S' (singleAxisPoleBeta C) (c₁ • Pi.single 0 (1 : ℝ)) - g₀ c₁|
              |S' (singleAxisPoleBeta C) (c₁ • Pi.single 0 (1 : ℝ)) - g₁ c₁|) ∧
      (¬ ∃ S' : (MultiIndex 4 → ℝ) → (Fin 4 → ℝ) → ℝ,
        ∀ f : ℝ → ℝ,
          (∀ c₁ : ℝ, 0 < c₁ → ∀ N : ℕ, 1 ≤ N →
            |f c₁ - ∑ p ∈ Finset.Icc 2 N,
                homogPartReal (singleAxisPoleBeta C) p (c₁ • Pi.single 0 (1 : ℝ))| ≤
              ((Real.exp 1 + 2 * Real.pi) / C) * ((N + 1).factorial : ℝ) *
                (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖) ^ (N + 1)) →
          (fun c₁ : ℝ ↦ S' (singleAxisPoleBeta C) (c₁ • Pi.single 0 (1 : ℝ)) - f c₁) =o[𝓝[>] 0]
            (fun c₁ : ℝ ↦ Real.exp (-1 / (C * c₁)))) ∧
      (∀ η : ℝ, η < 1 →
        ∃ p : AdmissibleParams, η < p.thetaK ∧ p.thetaK < 1 ∧
          ∀ (β : MultiIndex 4 → ℝ), IsAdmissibleCoeff C β →
            ∀ c : Fin 4 → ℝ, 0 < C * ‖c‖ → C * ‖c‖ ≤ min p.thetaK (1 - p.θ) →
              |summationRule C p.k p.θ β c -
                  ∑ q ∈ Finset.Icc 2 (optimalOrder C p.k p.θ c), homogPartReal β q c| ≤
                ((gMajorant p.θ + 139 * lambdaMajorant p.θ *
                    (5 / (2 * Real.exp 1 * (p.thetaK - η))) ^ ((5 : ℝ) / 2)) / C) *
                  Real.exp (-η / (C * ‖c‖))) := by
  refine ⟨isAdmissibleCoeff_singleAxisPoleBeta hC.le, ambiguityLowerFun C, ambiguityUpperFun C,
    ?_, ?_, ?_, ?_, no_rule_below_unit_exponent hC, fun η hη ↦ ?_⟩
  · intro c₁ hc₁
    rw [norm_smul_single_zero, abs_of_pos hc₁]
    exact ambiguityUpperFun_sub_ambiguityLowerFun C c₁
  · intro c₁ hc₁ N hN
    rw [norm_smul_single_zero, abs_of_pos hc₁]
    exact ambiguityLowerFun_gevrey_bound_le hC hc₁ hN
  · intro c₁ hc₁ N hN
    rw [norm_smul_single_zero, abs_of_pos hc₁]
    exact ambiguityUpperFun_gevrey_bound hC hc₁ hN
  · exact fun S' c₁ hc₁ ↦ ambiguity_lower_bound hC hc₁ S'
  · obtain ⟨hopt, _⟩ := rate_optimality_of_summationRule hC
    obtain ⟨p, hp_gt, hp_lt, hbd⟩ := hopt η hη
    exact ⟨p, hp_gt, hp_lt, fun β hβ c hx0 hx ↦ (hbd β hβ c hx0 hx).2⟩

end SharpAmbiguity

end Papers.arxiv_2609_29605
