module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdulamin Ismailov, "With what probability
   does an inscribed triangle contain a given point?", arXiv:2601.02929 (v1),
   https://arxiv.org/abs/2601.02929. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02929.Notation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
public import PaperLib.NumberTheory.MultipleZeta.Dilogarithm
import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import PaperLib.Analysis.SpecialFunctions.RogersDilogarithm.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Arc-Difference Integral and Contour-Integral Evaluation via the Dilogarithm

This module formalizes Section 2.2 of Abdulamin Ismailov, *"With what
probability does an inscribed triangle contain a given point?"* (`arXiv:2601.02929v1`), under
standard Lean axioms.

Given a point $X = r \in [0, 1)$ on the positive real axis inside the unit disk and a point
$C = e^{i\theta}$ on the unit circle, the line $XC$ partitions the unit circle into two arcs of
lengths $\pi + 2\alpha$ and $\pi - 2\alpha$, where
$\alpha = \arg(1 - r e^{-i\theta}) = -\arg(1 - r e^{i\theta}) \in (-\pi/2, \pi/2)$ is the signed
inscribed angle between $\overrightarrow{OC}$ and $\overrightarrow{XC}$. Averaging the half-plane
sign $\mathcal{R}(A, \overrightarrow{XC})$ over $A = e^{i\varphi}$ on the unit circle yields
$$
\frac{1}{2\pi} \int_0^{2\pi} \mathcal{R}(e^{i\varphi}, \overrightarrow{r e^{i\theta}}) \, d\varphi
  = \frac{2}{\pi} \arg(1 - r e^{i\theta}).
$$

Squaring and integrating over $\theta \in [0, 2\pi]$ reduces the probability formula to the
parameter-dependent integral
$$
I(r) = \int_0^{2\pi} \arg(1 - r e^{i\theta})^2 \, d\theta.
$$
Differentiating $I(r)$ under the integral sign for $r \in (0, 1)$, rewriting the resulting
trigonometric integral as the imaginary part of the unit-circle contour integral
$$
\oint_{|z|=1} \frac{z^2 - 1}{(1 - r z)(z - r) z} \log(1 - r z) \, dz,
$$
and applying Cauchy's integral formula (with removable singularity at $z = 0$ and simple pole at
$z = r$) yields $I'(r) = -2\pi \log(1 - r^2) / r$. Integrating from $0$ to $r$ and extending by
continuity to $r = 1$ gives
$$
I(r) = -\pi \int_0^{r^2} \frac{\log(1 - u)}{u} \, du = \pi \mathrm{Li}_2(r^2)
$$
for all $r \in [0, 1]$, together with the boundary value $I(1) = \pi^3 / 6$.

## Main declarations

* `Papers.arxiv_2601_02929.one_sub_mul_circleMap_re_pos`: positivity of
  $\mathrm{Re}(1 - r e^{i\theta})$ for $r \in [0, 1)$.
* `Papers.arxiv_2601_02929.arg_one_sub_mul_exp_neg_eq`: conjugation symmetry
  $\arg(1 - r e^{-i\theta}) = -\arg(1 - r e^{i\theta})$.
* `Papers.arxiv_2601_02929.angle_circleMap_sub_eq_abs_arg`: equality between the unoriented
  angle $\angle(e^{i\theta}, e^{i\theta} - r)$ and $|\arg(1 - r e^{i\theta})|$.
* `Papers.arxiv_2601_02929.inner_rightSign_integral_eq`: exact evaluation of the inner
  arc-difference integral over the unit circle.
* `Papers.arxiv_2601_02929.argSqIntegral`: the integral
  $I(r) = \int_0^{2\pi} \arg(1 - r e^{i\theta})^2 \, d\theta$.
* `Papers.arxiv_2601_02929.hasDerivAt_arg_one_sub_mul_exp`: radial derivative of
  $\arg(1 - r e^{i\theta})$.
* `Papers.arxiv_2601_02929.hasDerivAt_argSqIntegral`: differentiation of $I(r)$ under the
  integral sign.
* `Papers.arxiv_2601_02929.contour_integral_eq`: evaluation of the unit-circle contour integral
  by Cauchy's integral formula.
* `Papers.arxiv_2601_02929.hasDerivAt_argSqIntegral_eq`: closed form
  $I'(r) = -2\pi \log(1 - r^2) / r$.
* `Papers.arxiv_2601_02929.argSqIntegral_eq_pi_mul_polylog`:
  $I(r) = \pi \mathrm{Li}_2(r^2)$ for all $r \in [0, 1]$.
* `Papers.arxiv_2601_02929.argSqIntegral_eq_pi_mul_tauCeti_polylog_re`: equivalence with the
  real part of the complex dilogarithm `TauCeti.Polylog.polylog 2`.
* `Papers.arxiv_2601_02929.argSqIntegral_eq_neg_pi_mul_integral`: integral representation
  $I(r) = -\pi \int_0^{r^2} \log(1 - u) / u \, du$.
* `Papers.arxiv_2601_02929.argSqIntegral_one`: endpoint value $I(1) = \pi^3 / 6$.

## Source correspondence

* `uncia.tex:340-366` (Figure 7 `\label{chase}`) ↔ `one_sub_mul_circleMap_re_pos`,
  `arg_one_sub_mul_exp_neg_eq`, `angle_circleMap_sub_eq_abs_arg`, `inner_rightSign_integral_eq`
* `uncia.tex:371-376` ↔ `argSqIntegral`, `hasDerivAt_arg_one_sub_mul_exp`,
  `hasDerivAt_argSqIntegral`
* `uncia.tex:378-384` ↔ `contour_integral_eq`, `hasDerivAt_argSqIntegral_eq`
* `uncia.tex:386-389` ↔ `continuousOn_argSqIntegral`, `argSqIntegral_eq_pi_mul_polylog`,
  `argSqIntegral_eq_neg_pi_mul_integral`, `argSqIntegral_eq_pi_mul_tauCeti_polylog_re`,
  `argSqIntegral_one`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_02929

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Part 1: Arc-difference and inscribed-angle formulas -/

/-- For $r \in [0, 1)$ and any angle $\theta$, the real part of $1 - r e^{i\theta}$ is strictly
positive. -/
theorem one_sub_mul_exp_re_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    0 < (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re := by
  rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith

/-- For $r \in [0, 1]$ and any angle $\theta$, the real part of $1 - r e^{i\theta}$ is
non-negative. -/
theorem one_sub_mul_exp_re_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    0 ≤ (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re := by
  rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith

/-- For $r \in [0, 1)$ and any angle $\theta$, $1 - r \cdot \mathrm{circleMap}\, 0\, 1\, \theta$
lies in the open right half-plane. -/
theorem one_sub_mul_circleMap_re_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    0 < (1 - (r : ℂ) * circleMap 0 1 θ).re := by
  simpa [circleMap_zero] using one_sub_mul_exp_re_pos hr0 hr1 θ

private lemma one_sub_mul_exp_mem_slitPlane {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_mul_exp_re_pos hr0 hr1 θ))

private lemma one_sub_mul_exp_neg_re_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    0 < (1 - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))).re := by
  have h : -((θ : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h]
  exact one_sub_mul_exp_re_pos hr0 hr1 (-θ)

private lemma abs_arg_one_sub_mul_exp_lt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    |Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_mul_exp_re_pos hr0 hr1 θ))

private lemma abs_arg_one_sub_mul_exp_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    |Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| ≤ Real.pi / 2 :=
  Complex.abs_arg_le_pi_div_two_iff.mpr (one_sub_mul_exp_re_nonneg hr0 hr1 θ)

/-- Conjugation symmetry of the argument of $1 - r e^{i\theta}$ for $r \in [0, 1)$:
$\arg(1 - r e^{-i\theta}) = -\arg(1 - r e^{i\theta})$. -/
theorem arg_one_sub_mul_exp_neg_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    Complex.arg (1 - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) =
      -Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let z : ℂ := 1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hconj : starRingEnd ℂ z = 1 - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
    simp only [z, map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I, mul_neg]
  have hlt : |Complex.arg z| < Real.pi / 2 := abs_arg_one_sub_mul_exp_lt hr0 hr1 θ
  have hne : Complex.arg z ≠ Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith [(abs_lt.mp hlt).2]
  rw [← hconj, Complex.arg_conj]
  exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))

/-- The unoriented Euclidean angle between $\overrightarrow{OC} = e^{i\theta}$ and
$\overrightarrow{XC} = e^{i\theta} - r$ equals $|\arg(1 - r e^{i\theta})|$ for all
$r \in [0, 1)$ and $\theta \in \mathbb{R}$. -/
theorem angle_circleMap_sub_eq_abs_arg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    InnerProductGeometry.angle (circleMap 0 1 θ) (circleMap 0 1 θ - (r : ℂ)) =
      |Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| := by
  let C : ℂ := circleMap 0 1 θ
  let w : ℂ := 1 - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))
  have hC_eq : C = Complex.exp ((θ : ℂ) * Complex.I) := by simp [C, circleMap_zero]
  have hC_norm : ‖C‖ = 1 := by simp [C]
  have hCw : C - (r : ℂ) = C * w := by
    rw [hC_eq]
    simp only [w, mul_sub, mul_one]
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc
      Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ)
        = Complex.exp ((θ : ℂ) * Complex.I) -
            (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I))) :=
          by rw [hexp, mul_one]
      _ = Complex.exp ((θ : ℂ) * Complex.I) -
            Complex.exp ((θ : ℂ) * Complex.I) * ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) :=
          by ring
  have hw_re_pos : 0 < w.re := one_sub_mul_exp_neg_re_pos hr0 hr1 θ
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hw_re_pos
    exact lt_irrefl 0 hw_re_pos
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hCr_norm : ‖C - (r : ℂ)‖ = ‖w‖ := by
    rw [hCw, norm_mul, hC_norm, one_mul]
  have hinner : @inner ℝ ℂ _ C (C - (r : ℂ)) = w.re := by
    rw [Complex.inner, hCw]
    have hCC : C * starRingEnd ℂ C = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hC_norm]
      simp
    have hmul : (C * w) * starRingEnd ℂ C = w := by
      calc
        (C * w) * starRingEnd ℂ C = (C * starRingEnd ℂ C) * w := by ring
        _ = 1 * w := by rw [hCC]
        _ = w := one_mul w
    rw [hmul]
  have hcos_eq :
      Real.cos (InnerProductGeometry.angle C (C - (r : ℂ))) =
        Real.cos |Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| := by
    rw [InnerProductGeometry.cos_angle, hinner, hC_norm, hCr_norm, one_mul, Real.cos_abs,
      ← Real.cos_neg, ← arg_one_sub_mul_exp_neg_eq hr0 hr1 θ]
    exact (Complex.cos_arg hw_ne).symm
  have hmem1 : InnerProductGeometry.angle C (C - (r : ℂ)) ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have hlt : |Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| < Real.pi / 2 :=
    abs_arg_one_sub_mul_exp_lt hr0 hr1 θ
  have hmem2 : |Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| ∈
      Set.Icc 0 Real.pi :=
    ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
  exact Real.injOn_cos hmem1 hmem2 hcos_eq

private lemma cross_eq_im_conj_mul_sub (X C A : ℂ) :
    cross X C A = (starRingEnd ℂ (C - X) * (A - C)).im := by
  simp only [cross_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im]
  ring

private lemma sin_add_sin_eq (u α : ℝ) :
    Real.sin u + Real.sin α = 2 * Real.sin ((u + α) / 2) * Real.cos ((u - α) / 2) := by
  have hu : (u + α) / 2 + (u - α) / 2 = u := by ring
  have hα : (u + α) / 2 - (u - α) / 2 = α := by ring
  have h1 := Real.sin_add ((u + α) / 2) ((u - α) / 2)
  have h2 := Real.sin_sub ((u + α) / 2) ((u - α) / 2)
  rw [hu] at h1
  rw [hα] at h2
  linarith

private lemma cross_ray_circleMap_eq (r θ φ : ℝ) :
    cross (r : ℂ) (circleMap 0 1 θ) (circleMap 0 1 φ) =
      ‖1 - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))‖ *
        (Real.sin (φ - θ - Complex.arg (1 - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))) +
          Real.sin (Complex.arg (1 - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))))) := by
  let w : ℂ := 1 - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))
  let L : ℝ := ‖w‖
  let α : ℝ := Complex.arg w
  have hw : (L : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = w := Complex.norm_mul_exp_arg_mul_I w
  have hCr : circleMap 0 1 θ - (r : ℂ) = (L : ℂ) * Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I) := by
    have h1 : circleMap 0 1 θ - (r : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) * w := by
      simp only [circleMap_zero, Complex.ofReal_one, one_mul, w, mul_sub, mul_one]
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) *
          Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      calc
        Complex.exp ((θ : ℂ) * Complex.I) - (r : ℂ)
          = Complex.exp ((θ : ℂ) * Complex.I) -
              (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
                Complex.exp (-((θ : ℂ) * Complex.I))) := by rw [hexp, mul_one]
        _ = Complex.exp ((θ : ℂ) * Complex.I) -
              Complex.exp ((θ : ℂ) * Complex.I) *
                ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) := by ring
    rw [h1, ← hw]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  have hconj : starRingEnd ℂ (circleMap 0 1 θ - (r : ℂ)) =
      (L : ℂ) * Complex.exp (((-(θ + α) : ℝ) : ℂ) * Complex.I) := by
    rw [hCr, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    congr 2
    push_cast
    ring
  rw [cross_eq_im_conj_mul_sub, hconj]
  simp only [circleMap_zero, Complex.ofReal_one, one_mul]
  have hprod :
      (L : ℂ) * Complex.exp (((-(θ + α) : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) =
        (L : ℂ) * (Complex.exp (((φ - θ - α : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-α : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← mul_sub]
    congr 1
    congr 1
    · congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
    sub_neg_eq_add]

/-- Exact evaluation of the inner arc-difference integral over the unit circle:
for $r \in [0, 1)$ and any $\theta \in \mathbb{R}$,
$\frac{1}{2\pi} \int_0^{2\pi} \mathcal{R}(e^{i\varphi}, \overrightarrow{r e^{i\theta}}) \, d\varphi
= \frac{2}{\pi} \arg(1 - r e^{i\theta})$. -/
theorem inner_rightSign_integral_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        rightSign (circleMap 0 1 φ) (r : ℂ) (circleMap 0 1 θ) =
      (2 / Real.pi) * Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let f : ℝ → ℝ := fun φ ↦ rightSign (circleMap 0 1 φ) (r : ℂ) (circleMap 0 1 θ)
  let w : ℂ := 1 - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))
  let L : ℝ := ‖w‖
  let α : ℝ := Complex.arg w
  have hw_re_pos : 0 < w.re := one_sub_mul_exp_neg_re_pos hr0 hr1 θ
  have hL_pos : 0 < L := norm_pos_iff.mpr (fun h0 ↦ by
    rw [h0, Complex.zero_re] at hw_re_pos
    exact lt_irrefl 0 hw_re_pos)
  have hα_abs : |α| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)
  have hα_gt : -(Real.pi / 2) < α := (abs_lt.mp hα_abs).1
  have hα_lt : α < Real.pi / 2 := (abs_lt.mp hα_abs).2
  have hper : Function.Periodic f (2 * Real.pi) := by
    intro φ
    simp only [f, circleMap_zero, Complex.ofReal_one, one_mul]
    have hshift : (((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        ((φ : ℂ) * Complex.I) + (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hshift, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hshift_int : ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ = ∫ φ in θ..(θ + 2 * Real.pi), f φ := by
    simpa [zero_add] using hper.intervalIntegral_add_eq 0 θ
  let m : ℝ := θ + Real.pi + 2 * α
  have hθ_lt_m : θ < m := by linarith [Real.pi_pos]
  have hm_lt_end : m < θ + 2 * Real.pi := by linarith [Real.pi_pos]
  have hf_left : ∀ φ ∈ Set.Ioo θ m, f φ = -1 := by
    intro φ hφ
    have hcross : 0 < cross (r : ℂ) (circleMap 0 1 θ) (circleMap 0 1 φ) := by
      rw [cross_ray_circleMap_eq r θ φ]
      change 0 < L * (Real.sin (φ - θ - α) + Real.sin α)
      rw [sin_add_sin_eq]
      have h1 : 0 < Real.sin ((φ - θ - α + α) / 2) := by
        apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [hφ.1, hφ.2]
      have h2 : 0 < Real.cos ((φ - θ - α - α) / 2) := by
        apply Real.cos_pos_of_mem_Ioo
        constructor <;> linarith [hφ.1, hφ.2]
      exact mul_pos hL_pos (mul_pos (mul_pos two_pos h1) h2)
    exact rightSign_of_pos hcross
  have hf_right : ∀ φ ∈ Set.Ioo m (θ + 2 * Real.pi), f φ = 1 := by
    intro φ hφ
    have hcross : cross (r : ℂ) (circleMap 0 1 θ) (circleMap 0 1 φ) ≤ 0 := by
      rw [cross_ray_circleMap_eq r θ φ]
      change L * (Real.sin (φ - θ - α) + Real.sin α) ≤ 0
      rw [sin_add_sin_eq]
      have h1 : 0 < Real.sin ((φ - θ - α + α) / 2) := by
        apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [hφ.1, hφ.2]
      have h2 : Real.cos ((φ - θ - α - α) / 2) < 0 := by
        have hcos_neg : Real.cos ((φ - θ - α - α) / 2 - Real.pi) > 0 := by
          apply Real.cos_pos_of_mem_Ioo
          constructor <;> linarith [hφ.1, hφ.2]
        rw [Real.cos_sub_pi] at hcos_neg
        linarith
      have hprod : 2 * Real.sin ((φ - θ - α + α) / 2) *
          Real.cos ((φ - θ - α - α) / 2) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos two_pos h1) h2
      exact le_of_lt (mul_neg_of_pos_of_neg hL_pos hprod)
    exact rightSign_of_le_zero hcross
  have hae_left : ∀ᵐ φ ∂volume, φ ∈ Set.uIoc θ m → f φ = (-1 : ℝ) := by
    rw [Set.uIoc_of_le (le_of_lt hθ_lt_m)]
    have hne : ∀ᵐ φ ∂volume, φ ≠ m := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with φ hφm hmem
    exact hf_left φ ⟨hmem.1, lt_of_le_of_ne hmem.2 hφm⟩
  have hae_right : ∀ᵐ φ ∂volume, φ ∈ Set.uIoc m (θ + 2 * Real.pi) → f φ = (1 : ℝ) := by
    rw [Set.uIoc_of_le (le_of_lt hm_lt_end)]
    have hne : ∀ᵐ φ ∂volume, φ ≠ θ + 2 * Real.pi := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with φ hφe hmem
    exact hf_right φ ⟨hmem.1, lt_of_le_of_ne hmem.2 hφe⟩
  have hint_left : IntervalIntegrable f volume θ m :=
    (intervalIntegrable_const (c := (-1 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_left.mono fun _ h hmem ↦ (h hmem).symm))
  have hint_right : IntervalIntegrable f volume m (θ + 2 * Real.pi) :=
    (intervalIntegrable_const (c := (1 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_right.mono fun _ h hmem ↦ (h hmem).symm))
  have hval_left : ∫ φ in θ..m, f φ = -(Real.pi + 2 * α) := by
    rw [intervalIntegral.integral_congr_ae hae_left, intervalIntegral.integral_const, smul_eq_mul]
    simp only [m]
    ring
  have hval_right : ∫ φ in m..(θ + 2 * Real.pi), f φ = Real.pi - 2 * α := by
    rw [intervalIntegral.integral_congr_ae hae_right, intervalIntegral.integral_const, smul_eq_mul]
    simp only [m]
    ring
  have htotal : ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ = -4 * α := by
    rw [hshift_int, ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
      hval_left, hval_right]
    ring
  change (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ = _
  rw [htotal]
  have hα_eq : α = -Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    arg_one_sub_mul_exp_neg_eq hr0 hr1 θ
  rw [hα_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Squared form of the inner arc-difference integral over the unit circle. -/
theorem inner_rightSign_integral_sq_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    ((2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        rightSign (circleMap 0 1 φ) (r : ℂ) (circleMap 0 1 θ)) ^ 2 =
      (4 / Real.pi ^ 2) * (Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2 := by
  rw [inner_rightSign_integral_eq hr0 hr1 θ]
  ring

/-! ### Part 2: The integral `I(r)` and differentiation under the integral sign -/

/-- The angular integral $I(r) = \int_0^{2\pi} \arg(1 - r e^{i\theta})^2 \, d\theta$. -/
noncomputable def argSqIntegral (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2

theorem argSqIntegral_def (r : ℝ) :
    argSqIntegral r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2 :=
  rfl

@[simp]
theorem argSqIntegral_zero : argSqIntegral 0 = 0 := by
  simp [argSqIntegral]

/-- Integrating the squared inner arc-difference average over $\theta \in [0, 2\pi]$ yields
$\frac{2}{\pi^3} I(r)$. -/
theorem integral_inner_rightSign_integral_sq_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 * Real.pi)⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            rightSign (circleMap 0 1 φ) (r : ℂ) (circleMap 0 1 θ)) ^ 2 =
      (2 / Real.pi ^ 3) * argSqIntegral r := by
  have hcongr :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 * Real.pi)⁻¹ *
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            rightSign (circleMap 0 1 φ) (r : ℂ) (circleMap 0 1 θ)) ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (4 / Real.pi ^ 2) *
            (Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro θ _
    exact inner_rightSign_integral_sq_eq hr0 hr1 θ
  rw [hcongr, intervalIntegral.integral_const_mul, ← argSqIntegral_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma denom_eq_normSq (r θ : ℝ) :
    1 + r ^ 2 - 2 * r * Real.cos θ =
      Complex.normSq (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
    Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  have hcs := Real.sin_sq_add_cos_sq θ
  nlinarith

private lemma denom_ge_one_sub_sq {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    (1 - r) ^ 2 ≤ 1 + r ^ 2 - 2 * r * Real.cos θ := by
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith

/-- Radial derivative of $\arg(1 - r e^{i\theta})$ for $r \in [0, 1)$:
$\frac{\partial}{\partial r} \arg(1 - r e^{i\theta}) =
-\frac{\sin\theta}{1 + r^2 - 2r\cos\theta}$. -/
theorem hasDerivAt_arg_one_sub_mul_exp {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.arg (1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (-Real.sin θ / (1 + r ^ 2 - 2 * r * Real.cos θ)) r := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      (-Complex.exp ((θ : ℂ) * Complex.I)) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
    simpa [one_mul] using (h1.mul_const (Complex.exp ((θ : ℂ) * Complex.I))).const_sub (1 : ℂ)
  have hlog : HasDerivAt
      (fun s : ℝ ↦ Complex.log (1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (-Complex.exp ((θ : ℂ) * Complex.I) /
        (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) r :=
    hlin.clog_real (one_sub_mul_exp_mem_slitPlane hr0 hr1 θ)
  have him : HasDerivAt
      (fun s : ℝ ↦ (Complex.log (1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im)
      ((-Complex.exp ((θ : ℂ) * Complex.I) /
        (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im) r :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hlog
  have hfun : (fun s : ℝ ↦ (Complex.log (1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im) =
      fun s : ℝ ↦ Complex.arg (1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    ext s
    exact Complex.log_im _
  rw [hfun] at him
  convert him using 1
  rw [Complex.div_im, ← denom_eq_normSq r θ]
  simp only [Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- Differentiation of $I(r)$ under the integral sign for $r \in (0, 1)$:
$I'(r) = -2 \int_0^{2\pi} \frac{\sin\theta}{1 + r^2 - 2r\cos\theta}
\arg(1 - r e^{i\theta}) \, d\theta$. -/
theorem hasDerivAt_argSqIntegral {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt argSqIntegral
      (-2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ / (1 + r ^ 2 - 2 * r * Real.cos θ) *
          Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) r := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  let F : ℝ → ℝ → ℝ := fun s θ ↦
    (Complex.arg (1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2
  let F' : ℝ → ℝ → ℝ := fun s θ ↦
    2 * Complex.arg (1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      (-Real.sin θ / (1 + s ^ 2 - 2 * s * Real.cos θ))
  let r₁ : ℝ := (r + 1) / 2
  have hr_lt_r₁ : r < r₁ := by simp only [r₁]; linarith
  have hr₁_lt_one : r₁ < 1 := by simp only [r₁]; linarith
  have hnhds : Set.Ioo 0 r₁ ∈ 𝓝 r := Ioo_mem_nhds hr0 hr_lt_r₁
  have hcont_F : ∀ s ∈ Set.Ioo 0 r₁, Continuous (F s) := by
    intro s hs
    have harg : Continuous (fun θ : ℝ ↦
        Complex.arg (1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
      have hinner : ContinuousAt
          (fun t : ℝ ↦ (1 : ℂ) - (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) θ :=
        (continuous_const.sub (continuous_const.mul
          ((Complex.continuous_ofReal.mul continuous_const).cexp))).continuousAt
      exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg
        (one_sub_mul_exp_mem_slitPlane (le_of_lt hs.1) (lt_trans hs.2 hr₁_lt_one) θ)) hinner
    exact harg.pow 2
  have hF_meas : ∀ᶠ s in 𝓝 r, AEStronglyMeasurable (F s) μ := by
    filter_upwards [hnhds] with s hs
    exact (hcont_F s hs).aestronglyMeasurable
  have hF_int : Integrable (F r) μ := by
    have hcont : ContinuousOn (F r) (Set.Icc 0 (2 * Real.pi)) :=
      (hcont_F r ⟨hr0, hr_lt_r₁⟩).continuousOn
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF'_cont : Continuous (F' r) := by
    have harg : Continuous (fun θ : ℝ ↦
        Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
      have hinner : ContinuousAt
          (fun t : ℝ ↦ (1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) θ :=
        (continuous_const.sub (continuous_const.mul
          ((Complex.continuous_ofReal.mul continuous_const).cexp))).continuousAt
      exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg
        (one_sub_mul_exp_mem_slitPlane (le_of_lt hr0) hr1 θ)) hinner
    have hden_ne : ∀ θ : ℝ, 1 + r ^ 2 - 2 * r * Real.cos θ ≠ 0 := by
      intro θ
      have hge := denom_ge_one_sub_sq (le_of_lt hr0) θ
      have hpos : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
      linarith
    exact (continuous_const.mul harg).mul
      ((Real.continuous_sin.neg).div
        (continuous_const.sub (continuous_const.mul Real.continuous_cos)) hden_ne)
  have hF'_meas : AEStronglyMeasurable (F' r) μ := hF'_cont.aestronglyMeasurable
  let B : ℝ := Real.pi / (1 - r₁) ^ 2
  have hB_int : Integrable (fun _ : ℝ ↦ B) μ := integrable_const B
  have hbound : ∀ᵐ θ ∂μ, ∀ s ∈ Set.Ioo 0 r₁, ‖F' s θ‖ ≤ B := by
    refine Filter.Eventually.of_forall fun θ s hs ↦ ?_
    have hs0 : 0 ≤ s := le_of_lt hs.1
    have hs1 : s < 1 := lt_trans hs.2 hr₁_lt_one
    have harg_le : |Complex.arg (1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| ≤
        Real.pi / 2 := abs_arg_one_sub_mul_exp_le hs0 (le_of_lt hs1) θ
    have hsin_le : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hden_ge : (1 - r₁) ^ 2 ≤ 1 + s ^ 2 - 2 * s * Real.cos θ := by
      have h1 := denom_ge_one_sub_sq hs0 θ
      have h2 : (1 - r₁) ^ 2 ≤ (1 - s) ^ 2 := by nlinarith [hs.2]
      linarith
    have hden_pos : 0 < (1 - r₁) ^ 2 := sq_pos_of_pos (by linarith)
    have hden_pos' : 0 < 1 + s ^ 2 - 2 * s * Real.cos θ := lt_of_lt_of_le hden_pos hden_ge
    rw [Real.norm_eq_abs]
    simp only [F', abs_mul, abs_div, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2),
      abs_of_pos hden_pos']
    have hdiv : |Real.sin θ| / (1 + s ^ 2 - 2 * s * Real.cos θ) ≤ 1 / (1 - r₁) ^ 2 := by
      calc
        |Real.sin θ| / (1 + s ^ 2 - 2 * s * Real.cos θ)
          ≤ 1 / (1 + s ^ 2 - 2 * s * Real.cos θ) :=
            div_le_div_of_nonneg_right hsin_le (le_of_lt hden_pos')
        _ ≤ 1 / (1 - r₁) ^ 2 :=
            one_div_le_one_div_of_le hden_pos hden_ge
    have hmul1 : 2 * |Complex.arg (1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| ≤ Real.pi :=
      by linarith
    have hmul2 : 2 * |Complex.arg (1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| *
        (|Real.sin θ| / (1 + s ^ 2 - 2 * s * Real.cos θ)) ≤ Real.pi * (1 / (1 - r₁) ^ 2) :=
      mul_le_mul hmul1 hdiv (by positivity) (le_of_lt Real.pi_pos)
    simpa [B, div_eq_mul_inv] using hmul2
  have hdiff : ∀ᵐ θ ∂μ, ∀ s ∈ Set.Ioo 0 r₁, HasDerivAt (fun t ↦ F t θ) (F' s θ) s := by
    refine Filter.Eventually.of_forall fun θ s hs ↦ ?_
    have harg := hasDerivAt_arg_one_sub_mul_exp (le_of_lt hs.1) (lt_trans hs.2 hr₁_lt_one) θ
    have hpow : HasDerivAt (fun t ↦ F t θ)
        (((2 : ℕ) : ℝ) * Complex.arg (1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 - 1) *
          (-Real.sin θ / (1 + s ^ 2 - 2 * s * Real.cos θ))) s := harg.pow 2
    simpa [F', Nat.cast_ofNat, pow_one, mul_assoc] using hpow
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (μ := μ) (bound := fun _ ↦ B)
    hnhds hF_meas hF_int hF'_meas hbound hB_int hdiff).2
  have h0_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hfun_eq : (fun s ↦ ∫ θ, F s θ ∂μ) = argSqIntegral := by
    ext s
    simp only [argSqIntegral, intervalIntegral.integral_of_le h0_le, μ, F]
  rw [hfun_eq] at hres
  have hval_eq : (∫ θ, F' r θ ∂μ) =
      -2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ / (1 + r ^ 2 - 2 * r * Real.cos θ) *
          Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_of_le h0_le, ← integral_const_mul]
    congr 1
    ext θ
    simp only [F']
    ring
  rwa [hval_eq] at hres

/-! ### Part 3: Contour integral and Cauchy residue evaluation -/

private noncomputable def contourIntegrand (r : ℝ) (z : ℂ) : ℂ :=
  ((z ^ 2 - 1) / ((1 - (r : ℂ) * z) * (z - (r : ℂ)) * z)) * Complex.log (1 - (r : ℂ) * z)

private noncomputable def cauchyHolomorphicPart (r : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then (r : ℂ)
  else ((z ^ 2 - 1) / (1 - (r : ℂ) * z)) * (Complex.log (1 - (r : ℂ) * z) / z)

private lemma one_sub_mul_mem_slitPlane_closedBall {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    1 - (r : ℂ) * z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hre_le : ((r : ℂ) * z).re ≤ r := by
    calc
      ((r : ℂ) * z).re ≤ ‖(r : ℂ) * z‖ := Complex.re_le_norm _
      _ = ‖(r : ℂ)‖ * ‖z‖ := norm_mul _ _
      _ = r * ‖z‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hzn hr0
      _ = r := mul_one r
  rw [Complex.sub_re, Complex.one_re]
  linarith

private lemma one_sub_mul_ne_zero_closedBall {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    1 - (r : ℂ) * z ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane_closedBall hr0 hr1 hz)

private lemma continuousOn_cauchyHolomorphicPart {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (cauchyHolomorphicPart r) (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    apply ContinuousAt.continuousWithinAt
    rw [← continuousWithinAt_compl_self]
    have hderiv : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - (r : ℂ) * w)) (-(r : ℂ)) 0 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - (r : ℂ) * w) (-(r : ℂ)) 0 := by
        simpa [mul_one] using ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).const_sub (1 : ℂ)
      have hmem : (1 : ℂ) - (r : ℂ) * 0 ∈ Complex.slitPlane := by
        simp [Complex.mem_slitPlane_iff]
      simpa using h1.clog hmem
    have hslope : Tendsto (fun w : ℂ ↦ Complex.log (1 - (r : ℂ) * w) / w)
        (𝓝[≠] (0 : ℂ)) (𝓝 (-(r : ℂ))) := by
      have ht := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp [smul_eq_mul, div_eq_inv_mul]
    have hrat : Tendsto (fun w : ℂ ↦ (w ^ 2 - 1) / (1 - (r : ℂ) * w))
        (𝓝[≠] (0 : ℂ)) (𝓝 (-1 : ℂ)) := by
      have hc : ContinuousAt (fun w : ℂ ↦ (w ^ 2 - 1) / (1 - (r : ℂ) * w)) 0 := by
        have hden : (1 : ℂ) - (r : ℂ) * 0 ≠ 0 := by simp
        exact ((continuousAt_id.pow 2).sub continuousAt_const).div
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden
      have hval : ((0 : ℂ) ^ 2 - 1) / (1 - (r : ℂ) * 0) = -1 := by simp
      rw [← hval]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun w : ℂ ↦ ((w ^ 2 - 1) / (1 - (r : ℂ) * w)) *
        (Complex.log (1 - (r : ℂ) * w) / w)) (𝓝[≠] (0 : ℂ)) (𝓝 (r : ℂ)) := by
      simpa using hrat.mul hslope
    have hval0 : cauchyHolomorphicPart r 0 = (r : ℂ) := by
      simp [cauchyHolomorphicPart]
    rw [ContinuousWithinAt, hval0]
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w ≠ 0 := hw
    simp [cauchyHolomorphicPart, hw']
  · apply ContinuousAt.continuousWithinAt
    have hmem : 1 - (r : ℂ) * z ∈ Complex.slitPlane :=
      one_sub_mul_mem_slitPlane_closedBall hr0 hr1 hz
    have hden : 1 - (r : ℂ) * z ≠ 0 := Complex.slitPlane_ne_zero hmem
    have hlin : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - (r : ℂ) * w) (-(r : ℂ)) z := by
      simpa [mul_one] using ((hasDerivAt_id z).const_mul (r : ℂ)).const_sub (1 : ℂ)
    have hcont_log : ContinuousAt (fun w : ℂ ↦ Complex.log (1 - (r : ℂ) * w)) z :=
      (hlin.clog hmem).continuousAt
    have hcont : ContinuousAt
        (fun w : ℂ ↦ ((w ^ 2 - 1) / (1 - (r : ℂ) * w)) * (Complex.log (1 - (r : ℂ) * w) / w)) z :=
      (((continuousAt_id.pow 2).sub continuousAt_const).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden).mul
        (hcont_log.div continuousAt_id hz0)
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    simp [cauchyHolomorphicPart, hw]

private lemma differentiableAt_cauchyHolomorphicPart {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    DifferentiableAt ℂ (cauchyHolomorphicPart r) z := by
  have hz0 : z ≠ 0 := hz.2
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz.1
  have hmem : 1 - (r : ℂ) * z ∈ Complex.slitPlane :=
    one_sub_mul_mem_slitPlane_closedBall hr0 hr1 hz_cb
  have hden : 1 - (r : ℂ) * z ≠ 0 := Complex.slitPlane_ne_zero hmem
  have hlin : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - (r : ℂ) * w) (-(r : ℂ)) z := by
    simpa [mul_one] using ((hasDerivAt_id z).const_mul (r : ℂ)).const_sub (1 : ℂ)
  have hdiff_log : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.log (1 - (r : ℂ) * w)) z :=
    (hlin.clog hmem).differentiableAt
  have hdiff : DifferentiableAt ℂ
      (fun w : ℂ ↦ ((w ^ 2 - 1) / (1 - (r : ℂ) * w)) * (Complex.log (1 - (r : ℂ) * w) / w)) z :=
    (((differentiableAt_id.pow 2).sub (differentiableAt_const 1)).div
      hlin.differentiableAt hden).mul
      (hdiff_log.div differentiableAt_id hz0)
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
  simp [cauchyHolomorphicPart, hw]

/-- Evaluation of the unit-circle contour integral via Cauchy's integral formula:
for $r \in (0, 1)$,
$\oint_{|z|=1} \frac{z^2 - 1}{(1 - r z)(z - r) z} \log(1 - r z) \, dz
= -2\pi i \, \frac{\log(1 - r^2)}{r}$. -/
theorem contour_integral_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∮ z in C(0, 1),
      ((z ^ 2 - 1) / ((1 - (r : ℂ) * z) * (z - (r : ℂ)) * z)) *
        Complex.log (1 - (r : ℂ) * z)) =
      -(2 * (Real.pi : ℂ) * Complex.I) * (Complex.log (1 - (r : ℂ) ^ 2) / (r : ℂ)) := by
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0)]
    exact hr1
  have hcauchy := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (R := 1) (c := (0 : ℂ)) (w := (r : ℂ)) (f := cauchyHolomorphicPart r) (s := {(0 : ℂ)})
    (Set.countable_singleton 0) hr_ball
    (continuousOn_cauchyHolomorphicPart (le_of_lt hr0) hr1)
    (fun z hz ↦ differentiableAt_cauchyHolomorphicPart (le_of_lt hr0) hr1 hz)
  have hcongr :
      (∮ z in C(0, 1), contourIntegrand r z) =
        ∮ z in C(0, 1), (z - (r : ℂ))⁻¹ • cauchyHolomorphicPart r z := by
    simp only [circleIntegral]
    apply intervalIntegral.integral_congr
    intro θ _
    have hz_ne : circleMap 0 1 θ ≠ 0 := by
      simp [circleMap_zero, Complex.exp_ne_zero]
    simp only [contourIntegrand, cauchyHolomorphicPart, smul_eq_mul,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hz_ne h)), div_eq_mul_inv, mul_inv]
    ring
  change (∮ z in C(0, 1), contourIntegrand r z) = _
  rw [hcongr, hcauchy]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
  have h1r2_ne : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by
    have hpos : 0 < 1 - r ^ 2 := by nlinarith
    exact_mod_cast ne_of_gt hpos
  simp only [cauchyHolomorphicPart, smul_eq_mul,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hr_ne h))]
  have hfrac : ((r : ℂ) ^ 2 - 1) / (1 - (r : ℂ) * (r : ℂ)) = -1 := by
    rw [← sq]
    field_simp [h1r2_ne]
    ring
  rw [hfrac, ← sq]
  ring

private lemma contourIntegrand_circleMap_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    deriv (circleMap 0 1) θ • contourIntegrand r (circleMap 0 1 θ) =
      ((-2 * Real.sin θ / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
        Complex.log (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have h1rz_ne : 1 - (r : ℂ) * z ≠ 0 := by
    exact Complex.slitPlane_ne_zero (one_sub_mul_exp_mem_slitPlane (le_of_lt hr0) hr1 θ)
  have hzr_ne : z - (r : ℂ) ≠ 0 := by
    intro h0
    have hnorm : ‖z‖ = ‖(r : ℂ)‖ := by rw [sub_eq_zero.mp h0]
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hr0)] at hnorm
    linarith
  have hden_ne : ((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) ≠ 0 := by
    have hpos : 0 < 1 + r ^ 2 - 2 * r * Real.cos θ :=
      lt_of_lt_of_le (sq_pos_of_pos (by linarith)) (denom_ge_one_sub_sq (le_of_lt hr0) θ)
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  have hinv_eq : z⁻¹ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    have h1 : z⁻¹ = Complex.exp (-((θ : ℂ) * Complex.I)) := by rw [← Complex.exp_neg]
    rw [h1]
    congr 1
    push_cast
    ring
  have hnum : z * Complex.I * (z ^ 2 - 1) =
      ((-2 * Real.sin θ : ℝ) : ℂ) * z ^ 2 := by
    have hsub : z - z⁻¹ = ((2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [hinv_eq]
      apply Complex.ext
      · simp only [z, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        ring
      · simp only [z, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
        ring
    calc
      z * Complex.I * (z ^ 2 - 1) = z ^ 2 * Complex.I * (z - z⁻¹) := by
        field_simp [hz_ne]
      _ = z ^ 2 * Complex.I * (((2 * Real.sin θ : ℝ) : ℂ) * Complex.I) := by rw [hsub]
      _ = ((-2 * Real.sin θ : ℝ) : ℂ) * z ^ 2 := by
        simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (2 * (Real.sin θ : ℂ) * z ^ 2) * hI2
  have hden : (1 - (r : ℂ) * z) * (z - (r : ℂ)) * z =
      ((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) * z ^ 2 := by
    have hadd : z + z⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
      rw [hinv_eq]
      apply Complex.ext
      · simp only [z, Complex.add_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re,
          Real.cos_neg]
        ring
      · simp only [z, Complex.add_im, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
          Real.sin_neg]
        ring
    calc
      (1 - (r : ℂ) * z) * (z - (r : ℂ)) * z
        = ((1 + (r : ℂ) ^ 2) - (r : ℂ) * (z + z⁻¹)) * z ^ 2 := by
          field_simp [hz_ne]
          ring
      _ = ((1 + (r : ℂ) ^ 2) - (r : ℂ) * ((2 * Real.cos θ : ℝ) : ℂ)) * z ^ 2 := by rw [hadd]
      _ = ((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) * z ^ 2 := by
          simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one,
            Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
          ring
  rw [deriv_circleMap]
  simp only [contourIntegrand, circleMap_zero, Complex.ofReal_one, one_mul, smul_eq_mul,
    Complex.ofReal_div]
  change (z * Complex.I) * (((z ^ 2 - 1) / ((1 - (r : ℂ) * z) * (z - (r : ℂ)) * z)) *
      Complex.log (1 - (r : ℂ) * z)) =
    ((-2 * Real.sin θ : ℝ) : ℂ) / ((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) *
      Complex.log (1 - (r : ℂ) * z)
  rw [← mul_assoc]
  congr 1
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
  calc
    (z * Complex.I) * ((z ^ 2 - 1) / ((1 - (r : ℂ) * z) * (z - (r : ℂ)) * z))
      = (z * Complex.I * (z ^ 2 - 1)) / ((1 - (r : ℂ) * z) * (z - (r : ℂ)) * z) := by ring
    _ = (((-2 * Real.sin θ : ℝ) : ℂ) * z ^ 2) /
          (((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) * z ^ 2) := by rw [hnum, hden]
    _ = ((-2 * Real.sin θ : ℝ) : ℂ) / ((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) := by
          exact mul_div_mul_right _ _ hz2_ne

/-- Closed-form radial derivative of $I(r)$ on $(0, 1)$:
$I'(r) = -2\pi \, \frac{\log(1 - r^2)}{r}$. -/
theorem hasDerivAt_argSqIntegral_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt argSqIntegral (-2 * Real.pi * Real.log (1 - r ^ 2) / r) r := by
  have hderiv := hasDerivAt_argSqIntegral hr0 hr1
  convert hderiv using 1
  have hcont : Continuous (fun θ : ℝ ↦
      ((-2 * Real.sin θ / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
        Complex.log (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    have hden_ne : ∀ θ : ℝ, 1 + r ^ 2 - 2 * r * Real.cos θ ≠ 0 := by
      intro θ
      have hge := denom_ge_one_sub_sq (le_of_lt hr0) θ
      have hpos : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
      linarith
    have hreal : Continuous (fun θ : ℝ ↦ -2 * Real.sin θ / (1 + r ^ 2 - 2 * r * Real.cos θ)) :=
      (continuous_const.mul Real.continuous_sin).div
        (continuous_const.sub (continuous_const.mul Real.continuous_cos)) hden_ne
    have hlog : Continuous (fun θ : ℝ ↦
        Complex.log (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
      have hinner : ContinuousAt
          (fun t : ℝ ↦ (1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) θ :=
        (continuous_const.sub (continuous_const.mul
          ((Complex.continuous_ofReal.mul continuous_const).cexp))).continuousAt
      have hlog_at : ContinuousAt Complex.log
          (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        ((hasDerivAt_id _).clog (one_sub_mul_exp_mem_slitPlane (le_of_lt hr0) hr1 θ)).continuousAt
      exact ContinuousAt.comp (g := Complex.log) hlog_at hinner
    exact (Complex.continuous_ofReal.comp hreal).mul hlog
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ deriv (circleMap 0 1) θ • contourIntegrand r (circleMap 0 1 θ))
      volume 0 (2 * Real.pi) := by
    have hfun : (fun θ : ℝ ↦ deriv (circleMap 0 1) θ • contourIntegrand r (circleMap 0 1 θ)) =
        fun θ : ℝ ↦ ((-2 * Real.sin θ / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
          Complex.log (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      ext θ
      exact contourIntegrand_circleMap_eq hr0 hr1 θ
    rw [hfun]
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have him_contour :
      (∮ z in C(0, 1), contourIntegrand r z).im =
        -2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.sin θ / (1 + r ^ 2 - 2 * r * Real.cos θ) *
            Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint
    change (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 1) θ • contourIntegrand r (circleMap 0 1 θ)).im = _
    rw [← Complex.imCLM_apply, ← hcomm, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [Complex.imCLM_apply, contourIntegrand_circleMap_eq hr0 hr1 θ, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.log_im]
    ring
  rw [← him_contour]
  have hc := contour_integral_eq hr0 hr1
  change (∮ z in C(0, 1), contourIntegrand r z) = _ at hc
  rw [hc]
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hlog : Complex.log (1 - (r : ℂ) ^ 2) = (Real.log (1 - r ^ 2) : ℂ) := by
    have hcast : (1 : ℂ) - (r : ℂ) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_log (le_of_lt h1r2_pos)]
  rw [hlog, ← Complex.ofReal_div]
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, mul_one, sub_zero, add_zero]
  ring

/-! ### Part 4: Continuity on `[0, 1]` and restoration of `I(r) = π Li_2(r^2)` -/

/-- Continuity of $I(r) = \int_0^{2\pi} \arg(1 - r e^{i\theta})^2 \, d\theta$ on the closed
interval $[0, 1]$. -/
theorem continuousOn_argSqIntegral : ContinuousOn argSqIntegral (Set.Icc 0 1) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  let F : ℝ → ℝ → ℝ := fun r θ ↦
    (Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2
  have h0_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hfun_eq : argSqIntegral = fun r ↦ ∫ θ, F r θ ∂μ := by
    ext r
    simp only [argSqIntegral, intervalIntegral.integral_of_le h0_le, μ, F]
  rw [hfun_eq]
  apply MeasureTheory.continuousOn_of_dominated (bound := fun _ : ℝ ↦ (Real.pi / 2) ^ 2)
  · intro r _
    have hmeas : Measurable (F r) :=
      (Complex.measurable_arg.comp
        (measurable_const.sub (measurable_const.mul
          ((Complex.continuous_ofReal.measurable.mul measurable_const).cexp)))).pow_const 2
    exact hmeas.aestronglyMeasurable
  · intro r hr
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    have hle := abs_arg_one_sub_mul_exp_le hr.1 hr.2 θ
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  · exact integrable_const _
  · have hne : ∀ᵐ θ ∂μ, θ ∈ Set.Ioo 0 (2 * Real.pi) := by
      have h2pi : ∀ᵐ θ ∂volume, θ ≠ 2 * Real.pi := by
        rw [ae_iff]
        simp
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [h2pi] with θ hθne hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hθne⟩
    filter_upwards [hne] with θ hθ
    intro r hr
    have hcos_lt : Real.cos θ < 1 := by
      rcases lt_or_ge θ Real.pi with hlt | hge
      · have h1 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
          ⟨le_of_lt hθ.1, le_of_lt hlt⟩ hθ.1
        simpa [Real.cos_zero] using h1
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · norm_num [Real.cos_pi]
        · have hsub : 2 * Real.pi - θ ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hθ.2], by linarith⟩
          have h1 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
            ⟨le_of_lt hsub.1, le_of_lt hsub.2⟩ hsub.1
          rw [Real.cos_two_pi_sub, Real.cos_zero] at h1
          exact h1
    have hre_pos : 0 < (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re := by
      rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · norm_num
      · nlinarith [hr.2]
    have hmem : 1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
    have hinner : ContinuousAt
        (fun s : ℝ ↦ (1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) r :=
      (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have harg : ContinuousAt
        (fun s : ℝ ↦ Complex.arg (1 - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) r :=
      ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hmem) hinner
    exact (harg.pow 2).continuousWithinAt

/-- Closed-form evaluation of $I(r)$ for all $r \in [0, 1]$:
$I(r) = \pi \mathrm{Li}_2(r^2)$. -/
theorem argSqIntegral_eq_pi_mul_polylog {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    argSqIntegral r = Real.pi * MultipleZeta.polylog 2 (r ^ 2) := by
  let g : ℝ → ℝ := fun s ↦ argSqIntegral s - Real.pi * MultipleZeta.polylog 2 (s ^ 2)
  have hg0 : g 0 = 0 := by
    simp [g]
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · linarith
  have hcont : ContinuousOn g (Set.Icc 0 r) := by
    have h1 : ContinuousOn argSqIntegral (Set.Icc 0 r) :=
      continuousOn_argSqIntegral.mono (Set.Icc_subset_Icc_right hr1)
    have hmaps : Set.MapsTo (fun s : ℝ ↦ s ^ 2) (Set.Icc 0 r) (Set.Icc (-1) 1) := by
      intro s hs
      refine ⟨by nlinarith [sq_nonneg s], ?_⟩
      have hs1 : s ≤ 1 := le_trans hs.2 hr1
      nlinarith [hs.1]
    have h2 : ContinuousOn (fun s : ℝ ↦ Real.pi * MultipleZeta.polylog 2 (s ^ 2))
        (Set.Icc 0 r) :=
      continuousOn_const.mul
        ((MultipleZeta.continuousOn_polylog_of_two_le (le_refl 2)).comp
          (continuous_pow 2).continuousOn hmaps)
    exact h1.sub h2
  have hderiv : ∀ s ∈ Set.Ioo 0 r, HasDerivAt g 0 s := by
    intro s hs
    have hs1 : s < 1 := lt_of_lt_of_le hs.2 hr1
    have hI := hasDerivAt_argSqIntegral_eq hs.1 hs1
    have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hs.1)
    have hs2_abs : |s ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg s)]
      nlinarith [hs.1]
    have hLi : HasDerivAt (fun t : ℝ ↦ MultipleZeta.polylog 2 (t ^ 2))
        (-Real.log (1 - s ^ 2) / s ^ 2 * (2 * s)) s := by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
        simpa [Nat.cast_ofNat, pow_one] using hasDerivAt_pow 2 s
      exact HasDerivAt.comp (h₂ := MultipleZeta.polylog 2) s
        (MultipleZeta.hasDerivAt_polylog_two hs2_ne hs2_abs) hpow
    have hsub := hI.sub (hLi.const_mul Real.pi)
    convert hsub using 1
    have hs_ne : s ≠ 0 := ne_of_gt hs.1
    field_simp [hs_ne]
    ring
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hr_pos hcont hderiv
  have hgr : g r = g 0 := by
    have hne : r - 0 ≠ 0 := by linarith
    have hnum : g r - g 0 = 0 := by
      have := (div_eq_zero_iff.mp hc.symm).resolve_right hne
      exact this
    linarith
  have hgr0 : g r = 0 := hgr.trans hg0
  linarith [show g r = argSqIntegral r - Real.pi * MultipleZeta.polylog 2 (r ^ 2) from rfl]

/-- Integral representation of $I(r)$ for $r \in [0, 1]$:
$I(r) = -\pi \int_0^{r^2} \frac{\log(1 - u)}{u} \, du$. -/
theorem argSqIntegral_eq_neg_pi_mul_integral {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    argSqIntegral r = -Real.pi * ∫ u in (0 : ℝ)..(r ^ 2), Real.log (1 - u) / u := by
  rw [argSqIntegral_eq_pi_mul_polylog hr0 hr1,
    MultipleZeta.polylog_two_eq_integral (sq_nonneg r) (by nlinarith)]
  ring

/-- Identification of the real dilogarithm `MultipleZeta.polylog 2` with the complex dilogarithm
`TauCeti.Polylog.polylog 2` on the real interval $[-1, 1]$. -/
theorem tauCeti_polylog_two_ofReal {x : ℝ} (hx : |x| ≤ 1) :
    TauCeti.Polylog.polylog 2 (x : ℂ) = (MultipleZeta.polylog 2 x : ℂ) := by
  have hreal : HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) (MultipleZeta.polylog 2 x) :=
    MultipleZeta.hasSum_polylog_of_abs_le_one (le_refl 2) hx
  have hcast : HasSum (fun n : ℕ ↦ (x : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2))
      (MultipleZeta.polylog 2 x : ℂ) := by
    have h := Complex.ofRealCLM.hasSum hreal
    simpa [Complex.ofRealCLM_apply] using h
  have hnorm : ‖(x : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real] using hx
  have hcplx : HasSum (fun n : ℕ ↦ (x : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2))
      (TauCeti.Polylog.polylog 2 (x : ℂ)) :=
    TauCeti.Polylog.hasSum_polylog_two hnorm
  exact hcplx.unique hcast

/-- Closed-form evaluation of $I(r)$ in terms of the canonical complex dilogarithm
`TauCeti.Polylog.polylog 2`. -/
theorem argSqIntegral_eq_pi_mul_tauCeti_polylog_re {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    argSqIntegral r = Real.pi * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re := by
  have hx : |r ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]
    nlinarith
  rw [tauCeti_polylog_two_ofReal hx, Complex.ofReal_re]
  exact argSqIntegral_eq_pi_mul_polylog hr0 hr1

/-- Boundary value $I(1) = \pi^3 / 6$. -/
theorem argSqIntegral_one : argSqIntegral 1 = Real.pi ^ 3 / 6 := by
  rw [argSqIntegral_eq_pi_mul_polylog zero_le_one le_rfl, one_pow, MultipleZeta.polylog_two_one]
  ring

end Papers.arxiv_2601_02929
