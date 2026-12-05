/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "The logistic-normal integral
   and the moments of the logistic-normal distribution", arXiv:2607.07889 (v2),
   https://arxiv.org/abs/2607.07889. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_07889.ThetaSeries
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Derivatives, Shift Recursion, Parity, and Heat Equation for Logistic-Normal Integrals

This module formalizes the general derivative, recursion, parity, and Table 1 identities of
Section 4 (`\label{sec:4}`) of Pirjol (`arXiv:2607.07889v2`, `paperR1.tex`):
generalized logistic-normal integrals $\varphi_j(z, t)$ and $g_j(z, t)$ (Eqs. (20), (23)–(24)),
first and second $z$-derivatives and the heat equation $\partial_t \varphi_j(z, t) =
\frac{1}{2}\partial_z^2 \varphi_j(z, t)$ for all $j \in \mathbb{N}$ (`\label{dphi}`,
Eqs. (21)–(22), line 475), the $z$-derivative identity for $g_j(z, t)$ (proof of Proposition 4.2,
`paperR1.tex`, line 613, for $j = 0$),
complex Gaussian moments $f_j(z, t)$, the shift recursion `\label{varphijrec}` (Eq. (25)),
even/odd parity transformations `\label{parity}` (Eq. (26)), exact Table 1 grid anchor
evaluations (`\label{tab:1}`, $j = 0, 1, 2, 3$ and odd $j$), and integration by parts for
$\varphi_{2,0}(z, t)$.

## Main declarations

- `Papers.arxiv_2607_07889.genLogisticNormalIntegral`: Generalized logistic-normal integral
  $\varphi_j(z, t)$ (Eq. (20)).
- `Papers.arxiv_2607_07889.genCoshGaussianIntegral`: Generalized symmetrized integral
  $g_j(z, t)$ (Eq. (23)).
- `Papers.arxiv_2607_07889.genLogisticNormalIntegral_eq_genCoshGaussianIntegral`: Shift identity
  connecting $\varphi_j(z, t)$ and $g_j(z - \frac{1}{2}t, t)$ (Eq. (24)).
- `Papers.arxiv_2607_07889.deriv_genLogisticNormalIntegral_left`,
  `Papers.arxiv_2607_07889.deriv_second_genLogisticNormalIntegral_left`,
  `Papers.arxiv_2607_07889.hasDerivAt_genLogisticNormalIntegral_right`, and
  `Papers.arxiv_2607_07889.heat_equation_genLogisticNormalIntegral`: First and second
  $z$-derivatives, variance derivative, and heat equation for $\varphi_j(z, t)$ for all
  $j \in \mathbb{N}$ (`\label{dphi}`, Eqs. (21)–(22), line 475), together with $j = 0$
  specializations.
- `Papers.arxiv_2607_07889.genLogisticNormalIntegral_rec`: Shift recursion
  `\label{varphijrec}` (Eq. (25)).
- `Papers.arxiv_2607_07889.genCoshGaussianIntegral_neg`,
  `Papers.arxiv_2607_07889.genLogisticNormalIntegral_neg`,
  `Papers.arxiv_2607_07889.genLogisticNormalIntegral_neg_even`, and
  `Papers.arxiv_2607_07889.genLogisticNormalIntegral_neg_odd`: Even/odd parity relations
  for $g_j(z, t)$ and $\varphi_j(-z, t)$ (`\label{parity}`, Eq. (26)).
- `Papers.arxiv_2607_07889.gaussianMoment_three`,
  `Papers.arxiv_2607_07889.genLogisticNormalIntegral_odd_at_half_mul`, and
  `Papers.arxiv_2607_07889.genLogisticNormalIntegral_three_at_half_mul`: Table 1 (`\label{tab:1}`)
  exact evaluations for $j = 0, 1, 2, 3$ and general odd $j$.
- `Papers.arxiv_2607_07889.sqLogisticNormalIntegral_eq`: Integration by parts identity
  for $\varphi_{2,0}(z, t)$.

## Source correspondence

- `paperR1.tex`, Section 4 (`\label{sec:4}`, lines 448–532, 613).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_07889

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Generalized Logistic-Normal and Cosh-Gaussian Integrals (Eqs. (20), (23), (24)) -/

/-- The generalized logistic-normal integral of order $j \in \mathbb{N}$ (Eq. (20)):
$$\varphi_j(z, t) = \int_{-\infty}^\infty \frac{x^j}{1 + e^x} e^{-\frac{1}{2t}(x - z)^2}
\frac{dx}{\sqrt{2\pi t}}.$$ -/
def genLogisticNormalIntegral (j : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  ∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
    (y : ℂ) ^ j * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
    (1 / (1 + Complex.exp (y : ℂ)))

/-- The generalized symmetrized hyperbolic-secant Gaussian integral of order $j \in \mathbb{N}$
(Eq. (23)):
$$g_j(z, t) = \int_{-\infty}^\infty \frac{x^j}{\cosh(x/2)} e^{-\frac{1}{2t}(x - z)^2}
\frac{dx}{\sqrt{2\pi t}}.$$ -/
def genCoshGaussianIntegral (j : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  ∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
    (y : ℂ) ^ j * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
    (Complex.cosh ((y : ℂ) / 2))⁻¹

/-- Polynomial times complex Gaussian kernel is integrable on $\mathbb{R}$ for $t > 0$. -/
theorem integrable_pow_mul_cexp_neg_sq_div (j : ℕ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Integrable (fun y : ℝ ↦
      ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        (y : ℂ) ^ j * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2)) := by
  let a : ℝ := 1 / (4 * t)
  have ha : 0 < a := by positivity
  let C : ℝ := (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (z.im ^ 2 / (2 * t)) *
    ((1 + |z.re|) ^ j * (Nat.factorial j / (a / 2) ^ j * Real.exp a))
  refine (((integrable_exp_neg_mul_sq ha).comp_sub_right z.re).const_mul C).mono' (by fun_prop)
    (ae_of_all _ fun y ↦ ?_)
  have hy_bound : |y| ^ j ≤ (1 + |z.re|) ^ j * (1 + |y - z.re|) ^ j := by
    have h1 : |y| ≤ |y - z.re| + |z.re| := by
      simpa [sub_add_cancel] using abs_add_le (y - z.re) z.re
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg y)
      (by nlinarith [abs_nonneg (y - z.re), abs_nonneg z.re]) j
  have hpoly := TauCeti.one_add_pow_mul_exp_neg_mul_sq_le ha j (r := |y - z.re|)
  rw [sq_abs] at hpoly
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_sq_div ht z y]
  have hsplit : Real.exp (-(1 / (2 * t)) * (y - z.re) ^ 2) =
      Real.exp (-a * (y - z.re) ^ 2) * Real.exp (-a * (y - z.re) ^ 2) := by
    rw [← Real.exp_add]; congr 1; simp only [a]; ring
  rw [hsplit]
  calc (Real.sqrt (2 * Real.pi * t))⁻¹ * |y| ^ j *
        (Real.exp (z.im ^ 2 / (2 * t)) *
          (Real.exp (-a * (y - z.re) ^ 2) * Real.exp (-a * (y - z.re) ^ 2)))
      ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ * ((1 + |z.re|) ^ j * (1 + |y - z.re|) ^ j) *
          (Real.exp (z.im ^ 2 / (2 * t)) *
            (Real.exp (-a * (y - z.re) ^ 2) * Real.exp (-a * (y - z.re) ^ 2))) := by gcongr
    _ = (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (z.im ^ 2 / (2 * t)) *
          ((1 + |z.re|) ^ j * ((1 + |y - z.re|) ^ j * Real.exp (-a * (y - z.re) ^ 2))) *
          Real.exp (-a * (y - z.re) ^ 2) := by ring
    _ ≤ C * Real.exp (-a * (y - z.re) ^ 2) := by simp only [C]; gcongr

/-- Integrability of the integrand of `genLogisticNormalIntegral` for all $j \in \mathbb{N}$
and $t > 0$. -/
theorem integrable_genLogisticNormalIntegrand (j : ℕ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Integrable (fun y : ℝ ↦
      ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        (y : ℂ) ^ j * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
        (1 / (1 + Complex.exp (y : ℂ)))) :=
  (integrable_pow_mul_cexp_neg_sq_div j ht z).norm.mono' (by fun_prop)
    (ae_of_all _ fun y ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (inv_one_add_exp_norm_le_one y))

/-- Integrability of the integrand of `genCoshGaussianIntegral` for all $j \in \mathbb{N}$
and $t > 0$. -/
theorem integrable_genCoshGaussianIntegrand (j : ℕ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Integrable (fun y : ℝ ↦
      ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        (y : ℂ) ^ j * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
        (Complex.cosh ((y : ℂ) / 2))⁻¹) :=
  (integrable_pow_mul_cexp_neg_sq_div j ht z).norm.mono' (by fun_prop)
    (ae_of_all _ fun y ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (inv_cosh_half_norm_le_one y))

/-- For $j = 0$, $\varphi_0(z, t) = \varphi(z, t)$. -/
theorem genLogisticNormalIntegral_zero_eq (z : ℂ) (t : ℝ) :
    genLogisticNormalIntegral 0 z t = logisticNormalIntegral z t := by
  unfold genLogisticNormalIntegral logisticNormalIntegral; simp

/-- For $j = 0$, $g_0(z, t) = g(z, t)$. -/
theorem genCoshGaussianIntegral_zero_eq (z : ℂ) (t : ℝ) :
    genCoshGaussianIntegral 0 z t = coshGaussianIntegral z t := by
  unfold genCoshGaussianIntegral coshGaussianIntegral; simp

/-- Shift relation between $\varphi_j(z, t)$ and $g_j(z - \frac{1}{2}t, t)$ (`paperR1.tex` line 483,
Eq. (24)):
$$\varphi_j(z, t) = \frac{1}{2} e^{-\frac{1}{2}z + \frac{1}{8}t}
g_j\left(z - \frac{1}{2}t, t\right).$$ -/
theorem genLogisticNormalIntegral_eq_genCoshGaussianIntegral (j : ℕ) {t : ℝ} (ht : 0 < t)
    (z : ℂ) :
    genLogisticNormalIntegral j z t =
      (1 / 2 : ℂ) * Complex.exp (-(1 / 2 : ℂ) * z + (1 / 8 : ℂ) * t) *
        genCoshGaussianIntegral j (z - (1 / 2 : ℂ) * t) t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  unfold genLogisticNormalIntegral genCoshGaussianIntegral
  rw [← integral_const_mul]; congr 1 with y; symm
  have htrig : (1 / 2 : ℂ) * (Complex.cosh ((y : ℂ) / 2))⁻¹ =
      Complex.exp ((y : ℂ) / 2) * (1 / (1 + Complex.exp (y : ℂ))) := by
    have hcosh0 : Complex.cosh ((y : ℂ) / 2) ≠ 0 := by
      have : Complex.cosh ((y : ℂ) / 2) = (Real.cosh (y / 2) : ℂ) := by push_cast; rfl
      rw [this]; exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    have hne1 : Complex.exp ((y : ℂ) / 2) + Complex.exp (-((y : ℂ) / 2)) ≠ 0 := by
      rw [Complex.cosh, div_ne_zero_iff] at hcosh0; exact hcosh0.1
    have hne2 : (1 : ℂ) + Complex.exp (y : ℂ) ≠ 0 := by
      have : (1 : ℂ) + Complex.exp (y : ℂ) = ((1 + Real.exp y : ℝ) : ℂ) := by push_cast; rfl
      rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hexp : Complex.exp ((y : ℂ) / 2) * Complex.exp ((y : ℂ) / 2) = Complex.exp (y : ℂ) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp2 : Complex.exp (-((y : ℂ) / 2)) * Complex.exp ((y : ℂ) / 2) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [Complex.cosh, inv_div, ← hexp]
    have h1 : (1 / 2 : ℂ) * (2 / (Complex.exp ((y : ℂ) / 2) + Complex.exp (-((y : ℂ) / 2)))) =
        1 / (Complex.exp ((y : ℂ) / 2) + Complex.exp (-((y : ℂ) / 2))) := by ring
    have h2 : Complex.exp ((y : ℂ) / 2) *
        (1 / (1 + Complex.exp ((y : ℂ) / 2) * Complex.exp ((y : ℂ) / 2))) =
        Complex.exp ((y : ℂ) / 2) /
          (1 + Complex.exp ((y : ℂ) / 2) * Complex.exp ((y : ℂ) / 2)) := by ring
    rw [h1, h2, div_eq_div_iff hne1 (by rw [hexp]; exact hne2)]
    have hexp2' : Complex.exp ((y : ℂ) / 2) * Complex.exp (-((y : ℂ) / 2)) = 1 := by
      rw [mul_comm, hexp2]
    calc 1 * (1 + Complex.exp ((y : ℂ) / 2) * Complex.exp ((y : ℂ) / 2))
        = 1 + Complex.exp ((y : ℂ) / 2) * Complex.exp ((y : ℂ) / 2) := by ring
      _ = Complex.exp ((y : ℂ) / 2) * Complex.exp ((y : ℂ) / 2) +
            Complex.exp ((y : ℂ) / 2) * Complex.exp (-((y : ℂ) / 2)) := by rw [hexp2']; ring
      _ = Complex.exp ((y : ℂ) / 2) *
            (Complex.exp ((y : ℂ) / 2) + Complex.exp (-((y : ℂ) / 2))) := by ring
  have hexp_alg :
      Complex.exp (-(1 / 2 : ℂ) * z + (1 / 8 : ℂ) * t) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z - (1 / 2 : ℂ) * t)) ^ 2) *
        Complex.exp ((y : ℂ) / 2) =
      Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; field_simp [ht0]; ring
  calc (1 / 2 : ℂ) * Complex.exp (-(1 / 2 : ℂ) * z + (1 / 8 : ℂ) * t) *
        (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) * (y : ℂ) ^ j *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z - (1 / 2 : ℂ) * t)) ^ 2) *
          (Complex.cosh ((y : ℂ) / 2))⁻¹)
      = ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) * (y : ℂ) ^ j *
          (Complex.exp (-(1 / 2 : ℂ) * z + (1 / 8 : ℂ) * t) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z - (1 / 2 : ℂ) * t)) ^ 2)) *
          ((1 / 2 : ℂ) * (Complex.cosh ((y : ℂ) / 2))⁻¹) := by ring
    _ = ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) * (y : ℂ) ^ j *
          (Complex.exp (-(1 / 2 : ℂ) * z + (1 / 8 : ℂ) * t) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z - (1 / 2 : ℂ) * t)) ^ 2) *
            Complex.exp ((y : ℂ) / 2)) * (1 / (1 + Complex.exp (y : ℂ))) := by rw [htrig]; ring
    _ = _ := by rw [hexp_alg]

/-! ### Derivatives and Heat Equation (`\label{dphi}`, Eqs. (21)–(22), lines 475 and 613) -/

/-- Uniform locally integrable bound for the $z$-derivative of the shifted complex Gaussian
kernel multiplied by $y^j$ on `Metric.ball z₀ 1`. -/
private lemma exists_bound_deriv_pow_cexp_left (j : ℕ) {t : ℝ} (ht : 0 < t) (z₀ : ℂ) :
    ∃ bound : ℝ → ℝ, Integrable bound ∧ ∀ w ∈ Metric.ball z₀ 1, ∀ y : ℝ,
      ‖((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) * (y : ℂ) ^ j *
        ((((y : ℂ) - w) / (t : ℂ)) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - w) ^ 2))‖ ≤ bound y := by
  let a : ℝ := 1 / (8 * t)
  have ha : 0 < a := by positivity
  let R : ℝ := |z₀.re| + 1
  let I₀ : ℝ := |z₀.im| + 1
  let B : ℝ := 1 + (‖z₀‖ + 1)
  let C : ℝ := (Real.sqrt (2 * Real.pi * t))⁻¹ * t⁻¹ * Real.exp (I₀ ^ 2 / (2 * t)) *
    Real.exp (R ^ 2 / (2 * t)) *
    (B ^ (j + 1) * (Nat.factorial (j + 1) / (a / 2) ^ (j + 1) * Real.exp a))
  refine ⟨fun y : ℝ ↦ C * Real.exp (-a * |y| ^ 2), ?_, fun w hw y ↦ ?_⟩
  · exact ((integrable_exp_neg_mul_sq ha).const_mul C).congr
      (ae_of_all _ fun y ↦ by simp only [sq_abs])
  · have hdist : ‖w - z₀‖ < 1 := mem_ball_iff_norm.mp hw
    have hw_norm : ‖w‖ ≤ ‖z₀‖ + 1 := by
      have := norm_add_le (w - z₀) z₀; rw [sub_add_cancel] at this; linarith
    have hw_re : |w.re| ≤ R := by
      have h1 := Complex.abs_re_le_norm (w - z₀)
      rw [Complex.sub_re] at h1
      have h2 := abs_add_le (w.re - z₀.re) z₀.re; rw [sub_add_cancel] at h2
      simp only [R]; linarith
    have hw_im : |w.im| ≤ I₀ := by
      have h1 := Complex.abs_im_le_norm (w - z₀)
      rw [Complex.sub_im] at h1
      have h2 := abs_add_le (w.im - z₀.im) z₀.im; rw [sub_add_cancel] at h2
      simp only [I₀]; linarith
    have hyw_norm : ‖(y : ℂ) - w‖ ≤ B * (1 + |y|) := by
      have h1 := norm_sub_le (y : ℂ) w
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      simp only [B]; nlinarith [abs_nonneg y, norm_nonneg z₀]
    have hsq_lower : |y| ^ 2 / 2 - R ^ 2 ≤ (y - w.re) ^ 2 := by
      rcases le_total |w.re| |y| with hle | hlt
      · have h1 := abs_add_le (y - w.re) w.re; rw [sub_add_cancel] at h1
        have h2 : (|y| - |w.re|) ^ 2 ≤ (y - w.re) ^ 2 := by
          rw [← sq_abs (y - w.re)]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        nlinarith [sq_nonneg (|y| - 2 * |w.re|), hw_re, abs_nonneg w.re]
      · have hy2 : |y| ^ 2 ≤ R ^ 2 :=
          (pow_le_pow_left₀ (abs_nonneg y) hlt 2).trans
            (pow_le_pow_left₀ (abs_nonneg w.re) hw_re 2)
        linarith [sq_nonneg (y - w.re), sq_nonneg |y|]
    have hexp_bound : Real.exp (-(1 / (2 * t)) * (y - w.re) ^ 2) ≤
        Real.exp (R ^ 2 / (2 * t)) * (Real.exp (-a * |y| ^ 2) * Real.exp (-a * |y| ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      simp only [a]; field_simp [ht.ne']; nlinarith [ht]
    have him_bound : Real.exp (w.im ^ 2 / (2 * t)) ≤ Real.exp (I₀ ^ 2 / (2 * t)) := by
      apply Real.exp_le_exp.mpr
      have : w.im ^ 2 ≤ I₀ ^ 2 := by
        rw [← sq_abs w.im]; exact pow_le_pow_left₀ (abs_nonneg _) hw_im 2
      gcongr
    have hpoly := TauCeti.one_add_pow_mul_exp_neg_mul_sq_le ha (j + 1) (r := |y|)
    have hpow_y : |y| ^ j * ‖(y : ℂ) - w‖ ≤ B ^ (j + 1) * (1 + |y|) ^ (j + 1) := by
      have hB1 : 1 ≤ B := by simp only [B]; linarith [norm_nonneg z₀]
      calc |y| ^ j * ‖(y : ℂ) - w‖
          ≤ (B * (1 + |y|)) ^ j * (B * (1 + |y|)) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) (by nlinarith [abs_nonneg y]) j)
              hyw_norm (norm_nonneg _) (by positivity)
        _ = B ^ (j + 1) * (1 + |y|) ^ (j + 1) := by rw [← pow_succ, mul_pow]
    rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_cexp_neg_sq_div ht w y]
    calc (Real.sqrt (2 * Real.pi * t))⁻¹ * |y| ^ j *
          (‖(y : ℂ) - w‖ / t *
            (Real.exp (w.im ^ 2 / (2 * t)) * Real.exp (-(1 / (2 * t)) * (y - w.re) ^ 2)))
        = ((Real.sqrt (2 * Real.pi * t))⁻¹ * t⁻¹) * ((|y| ^ j * ‖(y : ℂ) - w‖) *
            (Real.exp (w.im ^ 2 / (2 * t)) * Real.exp (-(1 / (2 * t)) * (y - w.re) ^ 2))) := by
          ring
      _ ≤ ((Real.sqrt (2 * Real.pi * t))⁻¹ * t⁻¹) *
            ((B ^ (j + 1) * (1 + |y|) ^ (j + 1)) *
              (Real.exp (I₀ ^ 2 / (2 * t)) *
                (Real.exp (R ^ 2 / (2 * t)) *
                  (Real.exp (-a * |y| ^ 2) * Real.exp (-a * |y| ^ 2))))) := by gcongr
      _ = (Real.sqrt (2 * Real.pi * t))⁻¹ * t⁻¹ * Real.exp (I₀ ^ 2 / (2 * t)) *
            Real.exp (R ^ 2 / (2 * t)) *
            (B ^ (j + 1) * ((1 + |y|) ^ (j + 1) * Real.exp (-a * |y| ^ 2))) *
            Real.exp (-a * |y| ^ 2) := by ring
      _ ≤ C * Real.exp (-a * |y| ^ 2) := by simp only [C]; gcongr

/-- Pointwise $z$-derivative of the shifted complex Gaussian kernel. -/
private lemma hasDerivAt_cexp_neg_sq_div_left {t : ℝ} (ht : 0 < t) (y : ℝ) (w : ℂ) :
    HasDerivAt (fun u : ℂ ↦ Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - u) ^ 2))
      ((((y : ℂ) - w) / (t : ℂ)) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - w) ^ 2)) w := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h1 : HasDerivAt (fun u : ℂ ↦ (y : ℂ) - u) (-1) w := by
    simpa using (hasDerivAt_id w).const_sub (y : ℂ)
  have h2 : HasDerivAt (fun u : ℂ ↦ ((y : ℂ) - u) ^ 2)
      ((-1) * ((y : ℂ) - w) + ((y : ℂ) - w) * (-1)) w := by
    convert h1.mul h1 using 1; ext u; simp only [Pi.mul_apply]; ring
  convert (h2.const_mul (-(1 / (2 * (t : ℂ))))).cexp using 1
  field_simp [ht0]; ring

/-- Generic differentiation under the integral sign for polynomial-Gaussian moments against a
bounded measurable weight $\psi$. -/
private lemma hasDerivAt_integral_pow_cexp_mul (j : ℕ) {t : ℝ} (ht : 0 < t)
    {ψ : ℝ → ℂ} (hψ_meas : Measurable ψ) (hψ_bound : ∀ y : ℝ, ‖ψ y‖ ≤ 1) (z : ℂ) :
    HasDerivAt
      (fun w ↦ ∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        (y : ℂ) ^ j * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - w) ^ 2) * ψ y)
      (-(z / (t : ℂ)) * (∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        (y : ℂ) ^ j * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) * ψ y) +
      (1 / (t : ℂ)) * (∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        (y : ℂ) ^ (j + 1) * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) * ψ y)) z := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hint_m : ∀ k w, Integrable (fun y : ℝ ↦ ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
      (y : ℂ) ^ k * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - w) ^ 2) * ψ y) := fun k w ↦
    (integrable_pow_mul_cexp_neg_sq_div k ht w).norm.mono'
      (((by fun_prop : Measurable fun y : ℝ ↦ ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        (y : ℂ) ^ k * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - w) ^ 2)).mul
        hψ_meas).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hψ_bound y))
  obtain ⟨bound, hbound_int, hbound⟩ := exists_bound_deriv_pow_cexp_left j ht z
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F := fun (w : ℂ) (y : ℝ) ↦ ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
      (y : ℂ) ^ j * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - w) ^ 2) * ψ y)
    (F' := fun (w : ℂ) (y : ℝ) ↦ ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
      (y : ℂ) ^ j * ((((y : ℂ) - w) / (t : ℂ)) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - w) ^ 2)) * ψ y)
    (Metric.ball_mem_nhds z zero_lt_one)
    (Filter.Eventually.of_forall fun w ↦ (hint_m j w).aestronglyMeasurable) (hint_m j z)
    (((by fun_prop : Measurable fun y : ℝ ↦ ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
      (y : ℂ) ^ j * ((((y : ℂ) - z) / (t : ℂ)) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2))).mul
      hψ_meas).aestronglyMeasurable)
    (ae_of_all _ fun y w hw ↦ by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hψ_bound y)).trans (hbound w hw y))
    hbound_int
    (ae_of_all _ fun y w _ ↦
      ((hasDerivAt_cexp_neg_sq_div_left ht y w).const_mul _).mul_const _)
  have hint_eq :
      (∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        (y : ℂ) ^ j * ((((y : ℂ) - z) / (t : ℂ)) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2)) * ψ y) =
      -(z / (t : ℂ)) * (∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        (y : ℂ) ^ j * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) * ψ y) +
      (1 / (t : ℂ)) * (∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        (y : ℂ) ^ (j + 1) * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) * ψ y) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_m j z).const_mul _) ((hint_m (j + 1) z).const_mul _)]
    congr 1 with y; rw [pow_succ]; field_simp [ht0]; ring
  simpa only [hint_eq] using hdiff.2

/-- Complex $z$-derivative of $\varphi_j(z, t)$ (`\label{dphi}`, `paperR1.tex` line 470, Eq. (21))
for all $j \in \mathbb{N}$:
$$\partial_z \varphi_j(z, t) = -\frac{z}{t}\varphi_j(z, t) + \frac{1}{t}\varphi_{j+1}(z, t).$$ -/
theorem hasDerivAt_genLogisticNormalIntegral_left (j : ℕ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun w ↦ genLogisticNormalIntegral j w t)
      (-(z / (t : ℂ)) * genLogisticNormalIntegral j z t +
        (1 / (t : ℂ)) * genLogisticNormalIntegral (j + 1) z t) z :=
  hasDerivAt_integral_pow_cexp_mul j ht (by fun_prop) inv_one_add_exp_norm_le_one z

/-- `deriv` form of Eq. (21) (`\label{dphi}`, `paperR1.tex` line 470) for all $j \in \mathbb{N}$.
-/
theorem deriv_genLogisticNormalIntegral_left (j : ℕ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    deriv (fun w ↦ genLogisticNormalIntegral j w t) z =
      -(z / (t : ℂ)) * genLogisticNormalIntegral j z t +
        (1 / (t : ℂ)) * genLogisticNormalIntegral (j + 1) z t :=
  (hasDerivAt_genLogisticNormalIntegral_left j ht z).deriv

/-- Derivative of $\partial_z \varphi_j(z, t)$ with respect to $z$ for all $j \in \mathbb{N}$. -/
theorem hasDerivAt_deriv_genLogisticNormalIntegral_left (j : ℕ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun w ↦ deriv (fun u ↦ genLogisticNormalIntegral j u t) w)
      ((z ^ 2 / (t : ℂ) ^ 2 - 1 / (t : ℂ)) * genLogisticNormalIntegral j z t -
        (2 * z / (t : ℂ) ^ 2) * genLogisticNormalIntegral (j + 1) z t +
        (1 / (t : ℂ) ^ 2) * genLogisticNormalIntegral (j + 2) z t) z := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hfun : (fun w ↦ deriv (fun u ↦ genLogisticNormalIntegral j u t) w) =
      fun w ↦ (-(1 / (t : ℂ)) * w) * genLogisticNormalIntegral j w t +
        (1 / (t : ℂ)) * genLogisticNormalIntegral (j + 1) w t := by
    ext w; rw [deriv_genLogisticNormalIntegral_left j ht w]; ring
  rw [hfun]
  have hlin : HasDerivAt (fun w : ℂ ↦ -(1 / (t : ℂ)) * w) (-(1 / (t : ℂ))) z := by
    simpa using (hasDerivAt_id z).const_mul (-(1 / (t : ℂ)))
  convert (hlin.mul (hasDerivAt_genLogisticNormalIntegral_left j ht z)).add
    ((hasDerivAt_genLogisticNormalIntegral_left (j + 1) ht z).const_mul (1 / (t : ℂ))) using 1
  field_simp [ht0]; ring

/-- Second $z$-derivative of $\varphi_j(z, t)$ (`\label{dphi}`, `paperR1.tex` line 471, Eq. (22))
for all $j \in \mathbb{N}$:
$$\partial_z^2 \varphi_j(z, t) = \left(\frac{z^2}{t^2} - \frac{1}{t}\right)\varphi_j(z, t) -
\frac{2z}{t^2}\varphi_{j+1}(z, t) + \frac{1}{t^2}\varphi_{j+2}(z, t).$$ -/
theorem deriv_second_genLogisticNormalIntegral_left (j : ℕ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    deriv (fun w ↦ deriv (fun u ↦ genLogisticNormalIntegral j u t) w) z =
      (z ^ 2 / (t : ℂ) ^ 2 - 1 / (t : ℂ)) * genLogisticNormalIntegral j z t -
        (2 * z / (t : ℂ) ^ 2) * genLogisticNormalIntegral (j + 1) z t +
        (1 / (t : ℂ) ^ 2) * genLogisticNormalIntegral (j + 2) z t :=
  (hasDerivAt_deriv_genLogisticNormalIntegral_left j ht z).deriv

/-- First $z$-derivative of $\varphi(z, t)$ (`\label{dphi}`, `paperR1.tex` line 470, $j = 0$):
$$\partial_z \varphi(z, t) = -\frac{z}{t}\varphi(z, t) + \frac{1}{t}\varphi_1(z, t).$$ -/
theorem hasDerivAt_logisticNormalIntegral_left {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun w ↦ logisticNormalIntegral w t)
      (-(z / (t : ℂ)) * logisticNormalIntegral z t +
        (1 / (t : ℂ)) * genLogisticNormalIntegral 1 z t) z := by
  simpa only [genLogisticNormalIntegral_zero_eq, zero_add] using
    hasDerivAt_genLogisticNormalIntegral_left 0 ht z

/-- `deriv` form of `\label{dphi}` (`paperR1.tex` line 470) for $j = 0$. -/
theorem deriv_logisticNormalIntegral_left {t : ℝ} (ht : 0 < t) (z : ℂ) :
    deriv (fun w ↦ logisticNormalIntegral w t) z =
      -(z / (t : ℂ)) * logisticNormalIntegral z t +
        (1 / (t : ℂ)) * genLogisticNormalIntegral 1 z t :=
  (hasDerivAt_logisticNormalIntegral_left ht z).deriv

/-- Derivative of $\partial_z \varphi(z, t)$ with respect to $z$ ($j = 0$). -/
theorem hasDerivAt_deriv_logisticNormalIntegral_left {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun w ↦ deriv (fun u ↦ logisticNormalIntegral u t) w)
      ((z ^ 2 / (t : ℂ) ^ 2 - 1 / (t : ℂ)) * logisticNormalIntegral z t -
        (2 * z / (t : ℂ) ^ 2) * genLogisticNormalIntegral 1 z t +
        (1 / (t : ℂ) ^ 2) * genLogisticNormalIntegral 2 z t) z := by
  simpa only [genLogisticNormalIntegral_zero_eq, zero_add] using
    hasDerivAt_deriv_genLogisticNormalIntegral_left 0 ht z

/-- Second $z$-derivative of $\varphi(z, t)$ (`\label{dphi}`, `paperR1.tex` line 471, $j = 0$):
$$\partial_z^2 \varphi(z, t) = \left(\frac{z^2}{t^2} - \frac{1}{t}\right)\varphi(z, t) -
\frac{2z}{t^2}\varphi_1(z, t) + \frac{1}{t^2}\varphi_2(z, t).$$ -/
theorem deriv_second_logisticNormalIntegral_left {t : ℝ} (ht : 0 < t) (z : ℂ) :
    deriv (fun w ↦ deriv (fun u ↦ logisticNormalIntegral u t) w) z =
      (z ^ 2 / (t : ℂ) ^ 2 - 1 / (t : ℂ)) * logisticNormalIntegral z t -
        (2 * z / (t : ℂ) ^ 2) * genLogisticNormalIntegral 1 z t +
        (1 / (t : ℂ) ^ 2) * genLogisticNormalIntegral 2 z t :=
  (hasDerivAt_deriv_logisticNormalIntegral_left ht z).deriv

/-- Derivative of $\varphi_j(z, t)$ with respect to the variance parameter $t > 0$ for all
$j \in \mathbb{N}$ (`paperR1.tex` line 475). -/
theorem hasDerivAt_genLogisticNormalIntegral_right (j : ℕ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ genLogisticNormalIntegral j z s)
      ((1 / 2 : ℂ) * (z ^ 2 / (t : ℂ) ^ 2 - 1 / (t : ℂ)) * genLogisticNormalIntegral j z t -
        (z / (t : ℂ) ^ 2) * genLogisticNormalIntegral (j + 1) z t +
        (1 / (2 * (t : ℂ) ^ 2)) * genLogisticNormalIntegral (j + 2) z t) t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let a : ℝ := 1 / (6 * t)
  have ha : 0 < a := by positivity
  let B : ℝ := 1 + ‖z‖
  let C : ℝ := (Real.sqrt (2 * Real.pi * (t / 2)))⁻¹ *
    (1 / t + 2 * B ^ 2 / t ^ 2) * Real.exp (z.im ^ 2 / (2 * (t / 2))) *
    (1 + |z.re|) ^ j * (Nat.factorial (j + 2) / (a / 2) ^ (j + 2) * Real.exp a)
  let F : ℝ → ℝ → ℂ := fun s y ↦ ((Real.sqrt (2 * Real.pi * s))⁻¹ : ℂ) * (y : ℂ) ^ j *
    Complex.exp (-(1 / (2 * (s : ℂ))) * ((y : ℂ) - z) ^ 2) * (1 / (1 + Complex.exp (y : ℂ)))
  let F' : ℝ → ℝ → ℂ := fun s y ↦
    ((-(1 / (2 * (s : ℂ))) + ((y : ℂ) - z) ^ 2 / (2 * (s : ℂ) ^ 2)) *
      (((Real.sqrt (2 * Real.pi * s))⁻¹ : ℂ) * (y : ℂ) ^ j *
        Complex.exp (-(1 / (2 * (s : ℂ))) * ((y : ℂ) - z) ^ 2))) *
      (1 / (1 + Complex.exp (y : ℂ)))
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (F := F) (F' := F')
    (Ioo_mem_nhds (by linarith : t / 2 < t) (by linarith : t < 3 * t / 2))
    (Filter.Eventually.of_forall fun s ↦ by
      by_cases hs : 0 < s
      · exact (integrable_genLogisticNormalIntegrand j hs z).aestronglyMeasurable
      · dsimp only [F]; fun_prop)
    (integrable_genLogisticNormalIntegrand j ht z) (by dsimp only [F']; fun_prop)
    (ae_of_all _ fun y s hs ↦ by
      obtain ⟨hs_lo, hs_hi⟩ := hs
      have hs_pos : 0 < s := by linarith
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_pow, Complex.norm_real, Real.norm_eq_abs,
        norm_cexp_neg_sq_div hs_pos z y]
      have hyz : ‖(y : ℂ) - z‖ ≤ B * (1 + |y - z.re|) := by
        have hsub : (y : ℂ) - z = ((y - z.re : ℝ) : ℂ) - I * (z.im : ℂ) := by
          apply Complex.ext <;> simp
        have htri := norm_sub_le ((y - z.re : ℝ) : ℂ) (I * (z.im : ℂ))
        rw [← hsub, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs] at htri
        have := Complex.abs_im_le_norm z
        simp only [B]; nlinarith [abs_nonneg (y - z.re), norm_nonneg z]
      have h1 : ‖-(1 / (2 * (s : ℂ))) + ((y : ℂ) - z) ^ 2 / (2 * (s : ℂ) ^ 2)‖ ≤
          (1 / t + 2 * B ^ 2 / t ^ 2) * (1 + |y - z.re|) ^ 2 := by
        have htri := norm_add_le (-(1 / (2 * (s : ℂ)))) (((y : ℂ) - z) ^ 2 / (2 * (s : ℂ) ^ 2))
        have hn1 : ‖-(1 / (2 * (s : ℂ)))‖ ≤ 1 / t := by
          rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg hs_pos.le]
          exact div_le_div_of_nonneg_left zero_le_one ht (by linarith)
        have hn2 : ‖((y : ℂ) - z) ^ 2 / (2 * (s : ℂ) ^ 2)‖ ≤
            (2 * B ^ 2 / t ^ 2) * (1 + |y - z.re|) ^ 2 := by
          rw [norm_div, norm_pow, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hs_pos.le]
          have hinv_s : (2 * s ^ 2)⁻¹ ≤ 2 / t ^ 2 := by
            rw [inv_le_comm₀ (by positivity) (by positivity)]; field_simp [ht.ne']; nlinarith
          have hsq_yz : ‖(y : ℂ) - z‖ ^ 2 ≤ B ^ 2 * (1 + |y - z.re|) ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hyz 2
          calc ‖(y : ℂ) - z‖ ^ 2 / (2 * s ^ 2)
              = ‖(y : ℂ) - z‖ ^ 2 * (2 * s ^ 2)⁻¹ := div_eq_mul_inv _ _
            _ ≤ (B ^ 2 * (1 + |y - z.re|) ^ 2) * (2 / t ^ 2) :=
              mul_le_mul hsq_yz hinv_s (by positivity) (by positivity)
            _ = _ := by ring
        have hone_le : 1 ≤ (1 + |y - z.re|) ^ 2 := by nlinarith [abs_nonneg (y - z.re)]
        nlinarith [show 0 ≤ 1 / t by positivity]
      have hy_bound : |y| ^ j ≤ (1 + |z.re|) ^ j * (1 + |y - z.re|) ^ j := by
        have htri : |y| ≤ |y - z.re| + |z.re| := by
          simpa [sub_add_cancel] using abs_add_le (y - z.re) z.re
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg y)
          (by nlinarith [abs_nonneg (y - z.re), abs_nonneg z.re]) j
      have hsqrt_le : (Real.sqrt (2 * Real.pi * s))⁻¹ ≤ (Real.sqrt (2 * Real.pi * (t / 2)))⁻¹ :=
        inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
      have him_le : Real.exp (z.im ^ 2 / (2 * s)) ≤ Real.exp (z.im ^ 2 / (2 * (t / 2))) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
      have hre_le : Real.exp (-(1 / (2 * s)) * (y - z.re) ^ 2) ≤
          Real.exp (-a * (y - z.re) ^ 2) * Real.exp (-a * (y - z.re) ^ 2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have h13 : 1 / (3 * t) ≤ 1 / (2 * s) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        have h2a : -a * (y - z.re) ^ 2 + -a * (y - z.re) ^ 2 =
            -(1 / (3 * t)) * (y - z.re) ^ 2 := by
          simp only [a]; ring
        rw [h2a]; nlinarith [sq_nonneg (y - z.re)]
      have hpoly := TauCeti.one_add_pow_mul_exp_neg_mul_sq_le ha (j + 2) (r := |y - z.re|)
      rw [sq_abs] at hpoly
      have h1_le := inv_one_add_exp_norm_le_one y
      calc ‖-(1 / (2 * (s : ℂ))) + ((y : ℂ) - z) ^ 2 / (2 * (s : ℂ) ^ 2)‖ *
            ((Real.sqrt (2 * Real.pi * s))⁻¹ * |y| ^ j *
              (Real.exp (z.im ^ 2 / (2 * s)) * Real.exp (-(1 / (2 * s)) * (y - z.re) ^ 2))) *
            ‖(1 : ℂ) / (1 + Complex.exp (y : ℂ))‖
          ≤ ((1 / t + 2 * B ^ 2 / t ^ 2) * (1 + |y - z.re|) ^ 2) *
              ((Real.sqrt (2 * Real.pi * (t / 2)))⁻¹ *
                ((1 + |z.re|) ^ j * (1 + |y - z.re|) ^ j) *
                (Real.exp (z.im ^ 2 / (2 * (t / 2))) *
                  (Real.exp (-a * (y - z.re) ^ 2) * Real.exp (-a * (y - z.re) ^ 2)))) * 1 := by
            gcongr
        _ = (Real.sqrt (2 * Real.pi * (t / 2)))⁻¹ *
              (1 / t + 2 * B ^ 2 / t ^ 2) * Real.exp (z.im ^ 2 / (2 * (t / 2))) *
              (1 + |z.re|) ^ j *
              ((1 + |y - z.re|) ^ (j + 2) * Real.exp (-a * (y - z.re) ^ 2)) *
              Real.exp (-a * (y - z.re) ^ 2) := by ring
        _ ≤ C * Real.exp (-a * (y - z.re) ^ 2) := by simp only [C]; gcongr)
    (((integrable_exp_neg_mul_sq ha).comp_sub_right z.re).const_mul C)
    (ae_of_all _ fun y s hs ↦ by
      obtain ⟨hs_lo, _⟩ := hs
      have hs_pos : 0 < s := by linarith
      have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      dsimp only [F, F']
      have hsqrt_deriv : HasDerivAt (fun u : ℝ ↦ ((Real.sqrt (2 * Real.pi * u))⁻¹ : ℂ))
          (-(1 / (2 * (s : ℂ))) * ((Real.sqrt (2 * Real.pi * s))⁻¹ : ℂ)) s := by
        have hlin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u) (2 * Real.pi) s := by
          simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
        have hsq : HasDerivAt (fun u : ℝ ↦ Real.sqrt (2 * Real.pi * u))
            (1 / (2 * Real.sqrt (2 * Real.pi * s)) * (2 * Real.pi)) s :=
          (Real.hasDerivAt_sqrt (by positivity : 2 * Real.pi * s ≠ 0)).comp s hlin
        convert (hsq.inv (Real.sqrt_pos.mpr (by positivity)).ne').ofReal_comp using 1
        · ext u; simp
        · have hsq0 : (Real.sqrt (2 * Real.pi * s) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
          have hsq_eq : (Real.sqrt (2 * Real.pi * s) : ℂ) ^ 2 = 2 * Real.pi * (s : ℂ) := by
            rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
          push_cast; field_simp [hs0, hsq0, Real.pi_ne_zero]
          rw [hsq_eq]; ring
      have hexp_deriv : HasDerivAt
          (fun u : ℝ ↦ Complex.exp (-(1 / (2 * (u : ℂ))) * ((y : ℂ) - z) ^ 2))
          ((((y : ℂ) - z) ^ 2 / (2 * (s : ℂ) ^ 2)) *
            Complex.exp (-(1 / (2 * (s : ℂ))) * ((y : ℂ) - z) ^ 2)) s := by
        have hinv : HasDerivAt (fun u : ℝ ↦ (u : ℂ)⁻¹) (-1 / (s : ℂ) ^ 2) s :=
          (Complex.ofRealCLM.hasDerivAt).inv hs0
        convert (hinv.const_mul (-(1 / 2 : ℂ) * ((y : ℂ) - z) ^ 2)).cexp using 1
        · ext u; congr 1; ring
        · field_simp [hs0]
      convert (((hsqrt_deriv.mul_const ((y : ℂ) ^ j)).mul hexp_deriv).mul_const _) using 1; ring)
  have hint_eq :
      (∫ y : ℝ, F' t y) =
      (1 / 2 : ℂ) * (z ^ 2 / (t : ℂ) ^ 2 - 1 / (t : ℂ)) * genLogisticNormalIntegral j z t -
        (z / (t : ℂ) ^ 2) * genLogisticNormalIntegral (j + 1) z t +
        (1 / (2 * (t : ℂ) ^ 2)) * genLogisticNormalIntegral (j + 2) z t := by
    have h0 := (integrable_genLogisticNormalIntegrand j ht z).const_mul
      ((1 / 2 : ℂ) * (z ^ 2 / (t : ℂ) ^ 2 - 1 / (t : ℂ)))
    have h1 := (integrable_genLogisticNormalIntegrand (j + 1) ht z).const_mul (-(z / (t : ℂ) ^ 2))
    have h2 :=
      (integrable_genLogisticNormalIntegrand (j + 2) ht z).const_mul (1 / (2 * (t : ℂ) ^ 2))
    have hcongr : (∫ y : ℝ, F' t y) =
        ∫ y : ℝ, ((1 / 2 : ℂ) * (z ^ 2 / (t : ℂ) ^ 2 - 1 / (t : ℂ)) *
          (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) * (y : ℂ) ^ j *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
            (1 / (1 + Complex.exp (y : ℂ)))) +
        (-(z / (t : ℂ) ^ 2)) *
          (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            (y : ℂ) ^ (j + 1) * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
            (1 / (1 + Complex.exp (y : ℂ)))) +
        (1 / (2 * (t : ℂ) ^ 2)) *
          (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            (y : ℂ) ^ (j + 2) * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
            (1 / (1 + Complex.exp (y : ℂ))))) := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [F']
      have hpoly_eq : (-(1 / (2 * (t : ℂ))) + ((y : ℂ) - z) ^ 2 / (2 * (t : ℂ) ^ 2)) *
            (y : ℂ) ^ j =
          (1 / 2 : ℂ) * (z ^ 2 / (t : ℂ) ^ 2 - 1 / (t : ℂ)) * (y : ℂ) ^ j +
            (-(z / (t : ℂ) ^ 2)) * (y : ℂ) ^ (j + 1) +
            (1 / (2 * (t : ℂ) ^ 2)) * (y : ℂ) ^ (j + 2) := by
        rw [pow_succ _ (j + 1), pow_succ _ j]; field_simp [ht0]; ring
      calc (-(1 / (2 * (t : ℂ))) + ((y : ℂ) - z) ^ 2 / (2 * (t : ℂ) ^ 2)) *
            (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) * (y : ℂ) ^ j *
              Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2)) *
            (1 / (1 + Complex.exp (y : ℂ)))
          = ((-(1 / (2 * (t : ℂ))) + ((y : ℂ) - z) ^ 2 / (2 * (t : ℂ) ^ 2)) * (y : ℂ) ^ j) *
              (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
                Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
                (1 / (1 + Complex.exp (y : ℂ)))) := by ring
        _ = _ := by rw [hpoly_eq]; ring
    rw [hcongr]
    refine (integral_add (h0.add h1) h2).trans
      ((congrArg (· + _) (integral_add h0 h1)).trans ?_)
    simp only [integral_const_mul]
    unfold genLogisticNormalIntegral; ring
  simpa only [F, genLogisticNormalIntegral, hint_eq] using hdiff.2

/-- Variance-scaled $t$-derivative $t\,\partial_t \varphi_j(z, t)$ expressed via
$\varphi_j, \varphi_{j+1}, \varphi_{j+2}$ for all $j \in \mathbb{N}$. -/
theorem mul_deriv_genLogisticNormalIntegral_right (j : ℕ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * deriv (fun s : ℝ ↦ genLogisticNormalIntegral j z s) t =
      (1 / 2 : ℂ) * (z ^ 2 / (t : ℂ) - 1) * genLogisticNormalIntegral j z t -
        (z / (t : ℂ)) * genLogisticNormalIntegral (j + 1) z t +
        (1 / (2 * (t : ℂ))) * genLogisticNormalIntegral (j + 2) z t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [(hasDerivAt_genLogisticNormalIntegral_right j z ht).deriv]; field_simp [ht0]

/-- One-dimensional heat equation for $\varphi_j(z, t)$ (`paperR1.tex` line 475) for all
$j \in \mathbb{N}$:
$$\partial_t \varphi_j(z, t) = \frac{1}{2} \partial_z^2 \varphi_j(z, t).$$ -/
theorem heat_equation_genLogisticNormalIntegral (j : ℕ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ genLogisticNormalIntegral j z s) t =
      (1 / 2 : ℂ) * deriv (fun w ↦ deriv (fun u ↦ genLogisticNormalIntegral j u t) w) z := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [(hasDerivAt_genLogisticNormalIntegral_right j z ht).deriv,
    deriv_second_genLogisticNormalIntegral_left j ht z]
  field_simp [ht0]

/-- Derivative of $\varphi(z, t)$ with respect to the variance parameter $t > 0$ ($j = 0$). -/
theorem hasDerivAt_logisticNormalIntegral_right (z : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ logisticNormalIntegral z s)
      ((1 / 2 : ℂ) * (z ^ 2 / (t : ℂ) ^ 2 - 1 / (t : ℂ)) * logisticNormalIntegral z t -
        (z / (t : ℂ) ^ 2) * genLogisticNormalIntegral 1 z t +
        (1 / (2 * (t : ℂ) ^ 2)) * genLogisticNormalIntegral 2 z t) t := by
  simpa only [genLogisticNormalIntegral_zero_eq, zero_add] using
    hasDerivAt_genLogisticNormalIntegral_right 0 z ht

/-- Variance-scaled $t$-derivative $t\,\partial_t \varphi(z, t)$ expressed via
$\varphi, \varphi_1, \varphi_2$ ($j = 0$). -/
theorem mul_deriv_logisticNormalIntegral_right (z : ℂ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) * deriv (fun s : ℝ ↦ logisticNormalIntegral z s) t =
      (1 / 2 : ℂ) * (z ^ 2 / (t : ℂ) - 1) * logisticNormalIntegral z t -
        (z / (t : ℂ)) * genLogisticNormalIntegral 1 z t +
        (1 / (2 * (t : ℂ))) * genLogisticNormalIntegral 2 z t := by
  simpa only [genLogisticNormalIntegral_zero_eq, zero_add] using
    mul_deriv_genLogisticNormalIntegral_right 0 z ht

/-- Heat equation $\partial_t \varphi(z, t) = \frac{1}{2} \partial_z^2 \varphi(z, t)$
(`paperR1.tex` line 475, $j = 0$). -/
theorem heat_equation_logisticNormalIntegral (z : ℂ) {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ logisticNormalIntegral z s) t =
      (1 / 2 : ℂ) * deriv (fun w ↦ deriv (fun u ↦ logisticNormalIntegral u t) w) z := by
  simpa only [genLogisticNormalIntegral_zero_eq] using
    heat_equation_genLogisticNormalIntegral 0 z ht

/-- Complex $z$-derivative of $g_j(z, t)$:
$$\partial_z g_j(z, t) = -\frac{z}{t} g_j(z, t) + \frac{1}{t} g_{j+1}(z, t).$$ -/
theorem hasDerivAt_genCoshGaussianIntegral_left (j : ℕ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun w ↦ genCoshGaussianIntegral j w t)
      (-(z / (t : ℂ)) * genCoshGaussianIntegral j z t +
        (1 / (t : ℂ)) * genCoshGaussianIntegral (j + 1) z t) z :=
  hasDerivAt_integral_pow_cexp_mul j ht (by fun_prop) inv_cosh_half_norm_le_one z

/-- First $z$-derivative of $g(z, t)$ (`paperR1.tex` line 613):
$$\partial_z g(z, t) = \frac{1}{t} g_1(z, t) - \frac{z}{t} g(z, t).$$ -/
theorem hasDerivAt_coshGaussianIntegral_left {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun w ↦ coshGaussianIntegral w t)
      ((1 / (t : ℂ)) * genCoshGaussianIntegral 1 z t -
        (z / (t : ℂ)) * coshGaussianIntegral z t) z := by
  convert hasDerivAt_genCoshGaussianIntegral_left 0 ht z using 1
  · ext w; exact (genCoshGaussianIntegral_zero_eq w t).symm
  · simp only [genCoshGaussianIntegral_zero_eq, zero_add]; ring

/-- `deriv` form of the first $z$-derivative of $g(z, t)$. -/
theorem deriv_coshGaussianIntegral_left {t : ℝ} (ht : 0 < t) (z : ℂ) :
    deriv (fun w ↦ coshGaussianIntegral w t) z =
      (1 / (t : ℂ)) * genCoshGaussianIntegral 1 z t -
        (z / (t : ℂ)) * coshGaussianIntegral z t :=
  (hasDerivAt_coshGaussianIntegral_left ht z).deriv

/-- Expression for $g_1(z, t)$ in terms of $g(z, t)$ and $\partial_z g(z, t)$ (proof of
Proposition 4.2, `paperR1.tex`, line 613):
$$g_1(z, t) = t\,\partial_z g(z, t) + z\,g(z, t).$$ -/
theorem genCoshGaussianIntegral_one_eq {t : ℝ} (ht : 0 < t) (z : ℂ) :
    genCoshGaussianIntegral 1 z t =
      (t : ℂ) * deriv (fun w ↦ coshGaussianIntegral w t) z + z * coshGaussianIntegral z t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [deriv_coshGaussianIntegral_left ht z]; field_simp [ht0]; ring

/-! ### Gaussian Moments, Shift Recursion, Parity, Table 1, and $\varphi_{2,0}(z, t)$ -/

/-- The $j$-th complex Gaussian moment (`\label{varphijrec}`, `paperR1.tex` line 491):
$$f_j(z, t) = \int_{-\infty}^\infty x^j e^{-\frac{1}{2t}(x - z)^2}\frac{dx}{\sqrt{2\pi t}}.$$ -/
def gaussianMoment (j : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  ∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
    (y : ℂ) ^ j * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2)

/-- Zeroth Gaussian moment: $f_0(z, t) = 1$ (Table 1, `\label{tab:1}`). -/
theorem gaussianMoment_zero {t : ℝ} (ht : 0 < t) (z : ℂ) : gaussianMoment 0 z t = 1 := by
  unfold gaussianMoment
  simp only [pow_zero, mul_one]
  exact integral_cexp_neg_sq_div_eq_one ht z

/-- Complex $z$-derivative of $f_j(z, t)$:
$$\partial_z f_j(z, t) = -\frac{z}{t} f_j(z, t) + \frac{1}{t} f_{j+1}(z, t).$$ -/
theorem hasDerivAt_gaussianMoment_left (j : ℕ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun w ↦ gaussianMoment j w t)
      (-(z / (t : ℂ)) * gaussianMoment j z t +
        (1 / (t : ℂ)) * gaussianMoment (j + 1) z t) z := by
  simpa only [gaussianMoment, mul_one] using
    hasDerivAt_integral_pow_cexp_mul j ht (ψ := fun _ ↦ (1 : ℂ)) measurable_const
      (fun _ ↦ by norm_num) z

/-- First Gaussian moment: $f_1(z, t) = z$ (Table 1, `\label{tab:1}`). -/
theorem gaussianMoment_one {t : ℝ} (ht : 0 < t) (z : ℂ) : gaussianMoment 1 z t = z := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hd0 := hasDerivAt_gaussianMoment_left 0 ht z
  have hconst : (fun w ↦ gaussianMoment 0 w t) = fun _ ↦ (1 : ℂ) := by
    ext w; exact gaussianMoment_zero ht w
  rw [hconst] at hd0
  have hzero : -(z / (t : ℂ)) * gaussianMoment 0 z t +
      (1 / (t : ℂ)) * gaussianMoment 1 z t = 0 :=
    hd0.unique (hasDerivAt_const z (1 : ℂ))
  rw [gaussianMoment_zero ht z] at hzero
  field_simp [ht0] at hzero
  linear_combination hzero

/-- Second Gaussian moment: $f_2(z, t) = z^2 + t$ (Table 1, `\label{tab:1}`). -/
theorem gaussianMoment_two {t : ℝ} (ht : 0 < t) (z : ℂ) :
    gaussianMoment 2 z t = z ^ 2 + (t : ℂ) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hd1 := hasDerivAt_gaussianMoment_left 1 ht z
  have hid : (fun w ↦ gaussianMoment 1 w t) = id := by
    ext w; exact gaussianMoment_one ht w
  rw [hid] at hd1
  have hone : -(z / (t : ℂ)) * gaussianMoment 1 z t +
      (1 / (t : ℂ)) * gaussianMoment 2 z t = 1 :=
    hd1.unique (hasDerivAt_id z)
  rw [gaussianMoment_one ht z] at hone
  field_simp [ht0] at hone
  linear_combination hone

/-- Third Gaussian moment: $f_3(z, t) = z^3 + 3zt$ (Table 1, `\label{tab:1}`, `paperR1.tex` line
527). -/
theorem gaussianMoment_three {t : ℝ} (ht : 0 < t) (z : ℂ) :
    gaussianMoment 3 z t = z ^ 3 + 3 * z * (t : ℂ) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hd2 := hasDerivAt_gaussianMoment_left 2 ht z
  have hfun : (fun w ↦ gaussianMoment 2 w t) = fun w ↦ w ^ 2 + (t : ℂ) := by
    ext w; exact gaussianMoment_two ht w
  rw [hfun] at hd2
  have hd_rhs : HasDerivAt (fun w : ℂ ↦ w ^ 2 + (t : ℂ)) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const (t : ℂ)
  have htwo : -(z / (t : ℂ)) * gaussianMoment 2 z t +
      (1 / (t : ℂ)) * gaussianMoment 3 z t = 2 * z :=
    hd2.unique hd_rhs
  rw [gaussianMoment_two ht z] at htwo
  field_simp [ht0] at htwo
  linear_combination htwo

/-- Shift recursion for $\varphi_j(z, t)$ (`\label{varphijrec}`, `paperR1.tex` line 489, Eq. (25)):
$$\varphi_j(z + t, t) = e^{-z - \frac{1}{2}t}\left(f_j(z, t) - \varphi_j(z, t)\right).$$ -/
theorem genLogisticNormalIntegral_rec (j : ℕ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    genLogisticNormalIntegral j (z + t) t =
      Complex.exp (-z - (1 / 2 : ℂ) * t) *
        (gaussianMoment j z t - genLogisticNormalIntegral j z t) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h1 := integrable_pow_mul_cexp_neg_sq_div j ht z
  have h2 := integrable_genLogisticNormalIntegrand j ht z
  unfold genLogisticNormalIntegral gaussianMoment
  rw [← integral_sub h1 h2, ← integral_const_mul]
  congr 1 with y
  have hne : (1 : ℂ) + Complex.exp (y : ℂ) ≠ 0 := by
    have hcast : (1 : ℂ) + Complex.exp (y : ℂ) = ((1 + Real.exp y : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hexp :
      Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (t : ℂ))) ^ 2) =
        Complex.exp (-z - (1 / 2 : ℂ) * t) *
          (Complex.exp (y : ℂ) * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [ht0]
    ring
  rw [hexp]
  field_simp [hne]
  ring

/-! ### Even/Odd Parity Relations (`\label{parity}`, `paperR1.tex` lines 496–504, Eq. (26)) -/

/-- Parity of $g_j(z, t)$ in $z$: $g_j(-z, t) = (-1)^j g_j(z, t)$ (`paperR1.tex` line 496). -/
theorem genCoshGaussianIntegral_neg (j : ℕ) (z : ℂ) (t : ℝ) :
    genCoshGaussianIntegral j (-z) t = (-1 : ℂ) ^ j * genCoshGaussianIntegral j z t := by
  unfold genCoshGaussianIntegral
  rw [← integral_neg_eq_self, ← integral_const_mul]
  congr 1 with y
  have hcosh : Complex.cosh (((-y : ℝ) : ℂ) / 2) = Complex.cosh ((y : ℂ) / 2) := by
    have : ((-y : ℝ) : ℂ) / 2 = -((y : ℂ) / 2) := by push_cast; ring
    rw [this, Complex.cosh_neg]
  have hsq : (((-y : ℝ) : ℂ) - (-z)) ^ 2 = ((y : ℂ) - z) ^ 2 := by push_cast; ring
  have hpow : ((-y : ℝ) : ℂ) ^ j = (-1 : ℂ) ^ j * (y : ℂ) ^ j := by
    push_cast; rw [neg_pow]
  rw [hcosh, hsq, hpow]
  ring

/-- Evenness of $g_j(z, t)$ in $z$ for even $j$: $g_j(-z, t) = g_j(z, t)$. -/
theorem genCoshGaussianIntegral_neg_even {j : ℕ} (hj : Even j) (z : ℂ) (t : ℝ) :
    genCoshGaussianIntegral j (-z) t = genCoshGaussianIntegral j z t := by
  rw [genCoshGaussianIntegral_neg, hj.neg_one_pow, one_mul]

/-- Oddness of $g_j(z, t)$ in $z$ for odd $j$: $g_j(-z, t) = -g_j(z, t)$. -/
theorem genCoshGaussianIntegral_neg_odd {j : ℕ} (hj : Odd j) (z : ℂ) (t : ℝ) :
    genCoshGaussianIntegral j (-z) t = -genCoshGaussianIntegral j z t := by
  rw [genCoshGaussianIntegral_neg, hj.neg_one_pow, neg_one_mul]

/-- Vanishing of $g_j(0, t)$ for all odd $j$. -/
theorem genCoshGaussianIntegral_odd_at_zero {j : ℕ} (hj : Odd j) (t : ℝ) :
    genCoshGaussianIntegral j 0 t = 0 := by
  have h := genCoshGaussianIntegral_neg_odd hj 0 t
  rw [neg_zero] at h
  have htwo : (2 : ℂ) * genCoshGaussianIntegral j 0 t = 0 := by linear_combination h
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Unified parity shift transformation (`\label{parity}`, `paperR1.tex` lines 497–504, first
equality): $\varphi_j(-z, t) = (-1)^j e^{z + \frac{1}{2}t} \varphi_j(z + t, t)$. -/
theorem genLogisticNormalIntegral_neg_eq_exp_mul (j : ℕ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    genLogisticNormalIntegral j (-z) t =
      (-1 : ℂ) ^ j * Complex.exp (z + (1 / 2 : ℂ) * t) *
        genLogisticNormalIntegral j (z + t) t := by
  rw [genLogisticNormalIntegral_eq_genCoshGaussianIntegral j ht (-z),
    genLogisticNormalIntegral_eq_genCoshGaussianIntegral j ht (z + t)]
  have harg : -z - (1 / 2 : ℂ) * t = -(z + (t : ℂ) - (1 / 2 : ℂ) * t) := by ring
  rw [harg, genCoshGaussianIntegral_neg]
  have hexp : Complex.exp (-(1 / 2 : ℂ) * (-z) + (1 / 8 : ℂ) * t) =
      Complex.exp (z + (1 / 2 : ℂ) * t) *
        Complex.exp (-(1 / 2 : ℂ) * (z + (t : ℂ)) + (1 / 8 : ℂ) * t) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Unified parity reflection transformation (`\label{parity}`, `paperR1.tex` lines 497–504,
second equality): $\varphi_j(-z, t) = (-1)^j (f_j(z, t) - \varphi_j(z, t))$. -/
theorem genLogisticNormalIntegral_neg (j : ℕ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    genLogisticNormalIntegral j (-z) t =
      (-1 : ℂ) ^ j * (gaussianMoment j z t - genLogisticNormalIntegral j z t) := by
  rw [genLogisticNormalIntegral_neg_eq_exp_mul j ht z, genLogisticNormalIntegral_rec j ht z]
  have hexp : Complex.exp (z + (1 / 2 : ℂ) * t) * Complex.exp (-z - (1 / 2 : ℂ) * t) = 1 := by
    rw [← Complex.exp_add]
    have h0 : z + (1 / 2 : ℂ) * t + (-z - (1 / 2 : ℂ) * t) = 0 := by ring
    rw [h0, Complex.exp_zero]
  calc (-1 : ℂ) ^ j * Complex.exp (z + (1 / 2 : ℂ) * t) *
        (Complex.exp (-z - (1 / 2 : ℂ) * t) *
          (gaussianMoment j z t - genLogisticNormalIntegral j z t))
      = (-1 : ℂ) ^ j *
          (Complex.exp (z + (1 / 2 : ℂ) * t) * Complex.exp (-z - (1 / 2 : ℂ) * t)) *
          (gaussianMoment j z t - genLogisticNormalIntegral j z t) := by ring
    _ = (-1 : ℂ) ^ j * (gaussianMoment j z t - genLogisticNormalIntegral j z t) := by
        rw [hexp, mul_one]

/-- Even-index shift parity (`\label{parity}`, `paperR1.tex` line 500): for even $j$,
$\varphi_j(-z, t) = e^{z + \frac{1}{2}t} \varphi_j(z + t, t)$. -/
theorem genLogisticNormalIntegral_neg_even_eq_exp_mul {j : ℕ} (hj : Even j) {t : ℝ}
    (ht : 0 < t) (z : ℂ) :
    genLogisticNormalIntegral j (-z) t =
      Complex.exp (z + (1 / 2 : ℂ) * t) * genLogisticNormalIntegral j (z + t) t := by
  rw [genLogisticNormalIntegral_neg_eq_exp_mul j ht z, hj.neg_one_pow, one_mul]

/-- Even-index reflection parity (`\label{parity}`, `paperR1.tex` line 500): for even $j$,
$\varphi_j(-z, t) = f_j(z, t) - \varphi_j(z, t)$. -/
theorem genLogisticNormalIntegral_neg_even {j : ℕ} (hj : Even j) {t : ℝ} (ht : 0 < t)
    (z : ℂ) :
    genLogisticNormalIntegral j (-z) t =
      gaussianMoment j z t - genLogisticNormalIntegral j z t := by
  rw [genLogisticNormalIntegral_neg j ht z, hj.neg_one_pow, one_mul]

/-- Odd-index shift parity (`\label{parity}`, `paperR1.tex` line 501): for odd $j$,
$\varphi_j(-z, t) = -e^{z + \frac{1}{2}t} \varphi_j(z + t, t)$. -/
theorem genLogisticNormalIntegral_neg_odd_eq_exp_mul {j : ℕ} (hj : Odd j) {t : ℝ}
    (ht : 0 < t) (z : ℂ) :
    genLogisticNormalIntegral j (-z) t =
      -(Complex.exp (z + (1 / 2 : ℂ) * t) * genLogisticNormalIntegral j (z + t) t) := by
  rw [genLogisticNormalIntegral_neg_eq_exp_mul j ht z, hj.neg_one_pow]; ring

/-- Odd-index reflection parity (`\label{parity}`, `paperR1.tex` line 501): for odd $j$,
$\varphi_j(-z, t) = \varphi_j(z, t) - f_j(z, t)$. -/
theorem genLogisticNormalIntegral_neg_odd {j : ℕ} (hj : Odd j) {t : ℝ} (ht : 0 < t)
    (z : ℂ) :
    genLogisticNormalIntegral j (-z) t =
      genLogisticNormalIntegral j z t - gaussianMoment j z t := by
  rw [genLogisticNormalIntegral_neg j ht z, hj.neg_one_pow]; ring

/-! ### Table 1 Exact Anchor Evaluations (`\label{tab:1}`, `paperR1.tex` lines 514–532) -/

/-- General even-index origin evaluation: for even $j$,
$\varphi_j(0, t) = \frac{1}{2} f_j(0, t)$. -/
theorem genLogisticNormalIntegral_even_at_zero {j : ℕ} (hj : Even j) {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral j 0 t = (1 / 2 : ℂ) * gaussianMoment j 0 t := by
  have h := genLogisticNormalIntegral_neg_even hj ht 0
  rw [neg_zero] at h
  linear_combination (1 / 2 : ℂ) * h

/-- General odd-index midpoint evaluation: for all odd $j$,
$\varphi_j(\frac{1}{2}t, t) = 0$. -/
theorem genLogisticNormalIntegral_odd_at_half_mul {j : ℕ} (hj : Odd j) {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral j ((1 / 2 : ℂ) * t) t = 0 := by
  rw [genLogisticNormalIntegral_eq_genCoshGaussianIntegral j ht ((1 / 2 : ℂ) * t), sub_self,
    genCoshGaussianIntegral_odd_at_zero hj t, mul_zero]

/-- Table 1 anchor evaluation for $j = 0$: $\varphi_0(0, t) = \frac{1}{2}$. -/
theorem genLogisticNormalIntegral_zero_at_zero {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral 0 0 t = 1 / 2 := by
  rw [genLogisticNormalIntegral_zero_eq, logisticNormalIntegral_zero ht]

/-- Table 1 anchor evaluation for $j = 1$: $\varphi_1(\frac{1}{2}t, t) = 0$. -/
theorem genLogisticNormalIntegral_one_at_half_mul {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral 1 ((1 / 2 : ℂ) * t) t = 0 :=
  genLogisticNormalIntegral_odd_at_half_mul ⟨0, rfl⟩ ht

/-- Table 1 anchor evaluation for $j = 2$: $\varphi_2(0, t) = \frac{1}{2}t$. -/
theorem genLogisticNormalIntegral_two_at_zero {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral 2 0 t = (t : ℂ) / 2 := by
  rw [genLogisticNormalIntegral_even_at_zero ⟨1, rfl⟩ ht, gaussianMoment_two ht 0]
  ring

/-- Table 1 anchor evaluation for $j = 3$: $\varphi_3(\frac{1}{2}t, t) = 0$
(`paperR1.tex` line 527). -/
theorem genLogisticNormalIntegral_three_at_half_mul {t : ℝ} (ht : 0 < t) :
    genLogisticNormalIntegral 3 ((1 / 2 : ℂ) * t) t = 0 :=
  genLogisticNormalIntegral_odd_at_half_mul ⟨1, rfl⟩ ht

/-- The squared-logistic Gaussian integral $\varphi_{2,0}(z, t)$:
$$\varphi_{2,0}(z, t) = \int_{-\infty}^\infty \frac{1}{(1 + e^x)^2} e^{-\frac{1}{2t}(x - z)^2}
\frac{dx}{\sqrt{2\pi t}}.$$ -/
def sqLogisticNormalIntegral (z : ℂ) (t : ℝ) : ℂ :=
  ∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
    Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
    (1 / (1 + Complex.exp (y : ℂ)) ^ 2)

/-- Integration by parts identity for $\varphi_{2,0}(z, t)$:
$$\varphi_{2,0}(z, t) = e^{-z + \frac{1}{2}t}\left(\left(\frac{z}{t} - 1\right)\varphi(z - t, t)
- \frac{1}{t}\varphi_1(z - t, t)\right).$$ -/
theorem sqLogisticNormalIntegral_eq {t : ℝ} (ht : 0 < t) (z : ℂ) :
    sqLogisticNormalIntegral z t =
      Complex.exp (-z + (1 / 2 : ℂ) * t) *
        ((z / (t : ℂ) - 1) * logisticNormalIntegral (z - t) t -
          (1 / (t : ℂ)) * genLogisticNormalIntegral 1 (z - t) t) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let H : ℝ → ℂ := fun y ↦
    ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
      Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
      (1 / (1 + Complex.exp (y : ℂ)))
  let H' : ℝ → ℂ := fun y ↦
    ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
      Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
      (1 / (1 + Complex.exp (y : ℂ)) ^ 2) -
    ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
      Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
      (1 / (1 + Complex.exp (y : ℂ))) -
    (((y : ℂ) - z) / (t : ℂ)) *
      (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
        (1 / (1 + Complex.exp (y : ℂ))))
  have hH_deriv : ∀ y : ℝ, HasDerivAt H (H' y) y := by
    intro y
    have hne : (1 : ℂ) + Complex.exp (y : ℂ) ≠ 0 := by
      have hcast : (1 : ℂ) + Complex.exp (y : ℂ) = ((1 + Real.exp y : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast]; exact Complex.ofReal_ne_zero.mpr (by positivity)
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) - z) 1 y := by
      simpa using (Complex.ofRealCLM.hasDerivAt).sub_const z
    have h2 : HasDerivAt (fun u : ℝ ↦ ((u : ℂ) - z) ^ 2)
        (1 * ((y : ℂ) - z) + ((y : ℂ) - z) * 1) y := by
      convert h1.mul h1 using 1
      ext u; simp only [Pi.mul_apply]; ring
    have hexp := ((h2.const_mul (-(1 / (2 * (t : ℂ))))).cexp).const_mul
      (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ))
    have hlog : HasDerivAt (fun u : ℝ ↦ (1 : ℂ) / (1 + Complex.exp (u : ℂ)))
        (-Complex.exp (y : ℂ) / (1 + Complex.exp (y : ℂ)) ^ 2) y := by
      have hd : HasDerivAt (fun u : ℝ ↦ (1 : ℂ) + Complex.exp (u : ℂ))
          (Complex.exp (y : ℂ)) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt.cexp).const_add (1 : ℂ)
      convert hd.inv hne using 1
      ext u; simp [one_div]
    convert hexp.mul hlog using 1
    dsimp only [H']
    field_simp [ht0, hne]
    ring
  have hint_sq : Integrable (fun y : ℝ ↦
      ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
        (1 / (1 + Complex.exp (y : ℂ)) ^ 2)) := by
    refine (integrable_cexp_neg_sq_div ht z).norm.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, norm_div, norm_one, norm_pow]
    have hsq : 1 / ‖(1 : ℂ) + Complex.exp (y : ℂ)‖ ^ 2 ≤ 1 := by
      have hge1 : 1 ≤ ‖(1 : ℂ) + Complex.exp (y : ℂ)‖ := by
        have hcast : (1 : ℂ) + Complex.exp (y : ℂ) = ((1 + Real.exp y : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [Real.exp_pos y]
      rw [one_div]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hge1)
    exact mul_le_of_le_one_right (norm_nonneg _) hsq
  have hsub_pt : ∀ y : ℝ,
      (1 / (t : ℂ)) * (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        (y : ℂ) ^ 1 * Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
        (1 / (1 + Complex.exp (y : ℂ)))) -
      (z / (t : ℂ)) * (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
        (1 / (1 + Complex.exp (y : ℂ)))) =
      (((y : ℂ) - z) / (t : ℂ)) *
        (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
          (1 / (1 + Complex.exp (y : ℂ)))) := by
    intro y; simp only [pow_one]; ring
  have h0 := integrable_logisticNormalIntegrand ht z
  have h1 := integrable_genLogisticNormalIntegrand 1 ht z
  have hsub_int : Integrable (fun y : ℝ ↦
      (((y : ℂ) - z) / (t : ℂ)) *
        (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
          (1 / (1 + Complex.exp (y : ℂ))))) :=
    ((h1.const_mul (1 / (t : ℂ))).sub (h0.const_mul (z / (t : ℂ)))).congr
      (ae_of_all _ hsub_pt)
  have hint_H' : Integrable H' := (hint_sq.sub h0).sub hsub_int
  have hlim_zero : Tendsto H (cocompact ℝ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : ∀ y : ℝ, ‖H y‖ ≤
        ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (z.im ^ 2 / (2 * t)) *
          Real.exp (z.re ^ 2 / (2 * t))) *
        (|y| ^ (0 : ℝ) * Real.exp (-(1 / (4 * t)) * y ^ 2)) := by
      intro y
      dsimp only [H]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_cexp_neg_sq_div ht z y, Real.rpow_zero, one_mul]
      have hexp_le : Real.exp (-(1 / (2 * t)) * (y - z.re) ^ 2) ≤
          Real.exp (z.re ^ 2 / (2 * t)) * Real.exp (-(1 / (4 * t)) * y ^ 2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        field_simp [ht.ne']; nlinarith [sq_nonneg (y - 2 * z.re), ht]
      have h1_le := inv_one_add_exp_norm_le_one y
      calc (Real.sqrt (2 * Real.pi * t))⁻¹ *
            (Real.exp (z.im ^ 2 / (2 * t)) * Real.exp (-(1 / (2 * t)) * (y - z.re) ^ 2)) *
            ‖1 / (1 + Complex.exp (y : ℂ))‖
          ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ *
              (Real.exp (z.im ^ 2 / (2 * t)) *
                (Real.exp (z.re ^ 2 / (2 * t)) * Real.exp (-(1 / (4 * t)) * y ^ 2))) * 1 := by
            gcongr
        _ = _ := by ring
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hdom
      (by
        simpa using (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
          (by positivity : (0 : ℝ) < 1 / (4 * t)) 0).const_mul _)
  have hibp := MeasureTheory.integral_of_hasDerivAt_of_tendsto hH_deriv hint_H'
    (hlim_zero.mono_left atBot_le_cocompact) (hlim_zero.mono_left atTop_le_cocompact)
  rw [sub_self] at hibp
  have hibp_split :
      sqLogisticNormalIntegral z t - logisticNormalIntegral z t -
        ((1 / (t : ℂ)) * genLogisticNormalIntegral 1 z t -
          (z / (t : ℂ)) * logisticNormalIntegral z t) = 0 := by
    have h12 := integral_sub hint_sq h0
    have h123 := integral_sub (hint_sq.sub h0) hsub_int
    have hlin_int :
        (∫ y : ℝ, (((y : ℂ) - z) / (t : ℂ)) *
          (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
            (1 / (1 + Complex.exp (y : ℂ))))) =
        (1 / (t : ℂ)) * genLogisticNormalIntegral 1 z t -
          (z / (t : ℂ)) * logisticNormalIntegral z t := by
      dsimp only [genLogisticNormalIntegral, logisticNormalIntegral]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub (h1.const_mul (1 / (t : ℂ))) (h0.const_mul (z / (t : ℂ)))]
      exact integral_congr_ae (ae_of_all _ fun y ↦ (hsub_pt y).symm)
    have htot := h123.trans (congrArg (· - _) h12)
    change (∫ y : ℝ, H' y) = _ at htot
    rw [htot, hlin_int] at hibp
    exact hibp
  have hrec0 := logisticNormalIntegral_rec ht (z - t)
  have hrec1 := genLogisticNormalIntegral_rec 1 ht (z - t)
  rw [sub_add_cancel] at hrec0 hrec1
  rw [gaussianMoment_one ht (z - t)] at hrec1
  rw [hrec0, hrec1] at hibp_split
  have hexp_eq : Complex.exp (-(z - (t : ℂ)) - (1 / 2 : ℂ) * t) =
      Complex.exp (-z + (1 / 2 : ℂ) * t) := by congr 1; ring
  rw [hexp_eq] at hibp_split
  have hsolve : sqLogisticNormalIntegral z t =
      Complex.exp (-z + (1 / 2 : ℂ) * t) *
        ((1 - z / (t : ℂ)) * (1 - logisticNormalIntegral (z - t) t) +
          (1 / (t : ℂ)) * ((z - (t : ℂ)) - genLogisticNormalIntegral 1 (z - t) t)) := by
    linear_combination hibp_split
  rw [hsolve]; congr 1; field_simp [ht0]; ring

end Papers.arxiv_2607_07889
