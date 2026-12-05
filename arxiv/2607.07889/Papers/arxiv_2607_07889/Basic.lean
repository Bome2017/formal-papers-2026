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

public import TauCeti.Probability.Distributions.LogitNormal.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Basic Definitions, Symmetry, and Exact Grid Evaluations of the Logistic-Normal Integral

This module defines the logistic-normal integral $\varphi(z, t)$ and its symmetrized hyperbolic
secant counterpart $g(z, t)$ for complex argument $z \in \mathbb{C}$ and variance $t > 0$,
bridges their real restrictions to Mathlib's `ProbabilityTheory.gaussianPDFReal`,
`ProbabilityTheory.gaussianReal`, and TauCeti's `Real.sigmoid`, and establishes the shift
relation, reflection symmetry, quasi-periodicity recursions, half-period boundary evaluations,
and exact finite alternating Gaussian sum evaluations on integer and half-integer grids.

## Main declarations

- `Papers.arxiv_2607_07889.logisticNormalIntegral`: Complex-argument logistic-normal integral
  $\varphi(z, t)$ (`\label{varphidef}`).
- `Papers.arxiv_2607_07889.logisticNormalIntegralReal`: Real-argument logistic-normal integral
  expressed against `ProbabilityTheory.gaussianPDFReal` and `Real.sigmoid`.
- `Papers.arxiv_2607_07889.coshGaussianIntegral`: Complex-argument symmetrized integral
  $g(z, t)$ (`\label{gdef}`).
- `Papers.arxiv_2607_07889.coshGaussianIntegralReal`: Real-argument symmetrized integral.
- `Papers.arxiv_2607_07889.logisticNormalIntegral_eq_coshGaussianIntegral`: Shift identity
  relating $\varphi(z, t)$ and $g(z - t/2, t)$ (`\label{varphi2g}`).
- `Papers.arxiv_2607_07889.coshGaussianIntegral_rec`: Two-term quasi-periodicity recursion
  for $g(z, t)$ (`\label{Mordell2g}`).
- `Papers.arxiv_2607_07889.logisticNormalIntegral_rec`: Recursion relation for $\varphi(z, t)$
  (`\label{LNrec}`).
- `Papers.arxiv_2607_07889.coshGaussianIntegral_half_mul`: Exact evaluation
  $g(\pm t/2, t) = e^{-t/8}$ (`\label{gatt2}`).
- `Papers.arxiv_2607_07889.coshGaussianIntegral_grid`: Closed-form evaluation of
  $g((k + 1/2)t, t)$ for integers $k \ge 0$ (`\label{prop:2}`, `\label{GaussSum10}`).
- `Papers.arxiv_2607_07889.logisticNormalIntegral_neg` and `logisticNormalIntegralReal_neg`:
  Reflection symmetry $\varphi(-z, t) = 1 - \varphi(z, t)$ (Proposition 2.1).
- `Papers.arxiv_2607_07889.logisticNormalIntegral_one_mul` and
  `logisticNormalIntegralReal_one_mul`: Exact evaluation $\varphi(t, t) = \frac{1}{2}e^{-t/2}$
  (Proposition 2.1, $k = 1$).
- `Papers.arxiv_2607_07889.logisticNormalIntegral_grid` and `logisticNormalIntegralReal_grid`:
  Repaired Proposition 2.1 (`\label{prop:2}`) exact evaluation of $\varphi(kt, t)$ for $k \ge 2$.
- `Papers.arxiv_2607_07889.logisticNormalIntegral_neg_grid`: Reflection identity
  $\varphi(-kt, t) = 1 - \varphi(kt, t)$ on negative integer multiples of $t$ (Proposition 2.1).
- `Papers.arxiv_2607_07889.coshGaussianIntegral_neg_half_grid`: Evenness of $g$ on negative
  half-integer grid points $g(-(k + 1/2)t, t) = g((k + 1/2)t, t)$.

## Source correspondence

- `paperR1.tex`, Section 1 (`\label{varphidef}`), Section 2
  (`\label{sec:2}`, `\label{gdef}`, `\label{varphi2g}`, `\label{Mordell2g}`, `\label{LNrec}`,
  `\label{gatt2}`, `\label{prop:2}`), and Appendix B (`\label{sec:app.B}`, `\label{geomsum}`,
  `\label{GaussSum10}`).

## Source notes

- Proposition 2.1 (`\label{prop:2}`, `paperR1.tex`, line 203)
  prints $e^{-(k-1)^2 t}$ in the second term for $k \ge 2$, whereas the exact identity
  (consistent with `\label{LNrec}` and `\label{GaussSum10}`) has $e^{-\frac{1}{2}k^2 t}$,
  formalized in `logisticNormalIntegral_grid` and `logisticNormalIntegralReal_grid`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_07889

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped ENNReal NNReal BigOperators

/-! ### Core Integral Definitions -/

/-- The complex-argument logistic-normal integral
$\varphi(z, t) = \int_{-\infty}^\infty \frac{1}{\sqrt{2\pi t}} e^{-\frac{1}{2t}(y - z)^2}
\frac{1}{1 + e^y}\,dy$. -/
def logisticNormalIntegral (z : ℂ) (t : ℝ) : ℂ :=
  ∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
    Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
    (1 / (1 + Complex.exp (y : ℂ)))

/-- The real-argument logistic-normal integral
$\varphi(x, t) = \int_{-\infty}^\infty \mathrm{gaussianPDFReal}(x, t)(y)\,
\mathrm{sigmoid}(-y)\,dy$. -/
def logisticNormalIntegralReal (x t : ℝ) : ℝ :=
  ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal x (Real.toNNReal t) y * Real.sigmoid (-y)

/-- The symmetrized hyperbolic-secant Gaussian integral
$g(z, t) = \int_{-\infty}^\infty \frac{1}{\sqrt{2\pi t}} e^{-\frac{1}{2t}(y - z)^2}
\frac{1}{\cosh(y/2)}\,dy$. -/
def coshGaussianIntegral (z : ℂ) (t : ℝ) : ℂ :=
  ∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
    Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
    (Complex.cosh ((y : ℂ) / 2))⁻¹

/-- The real-argument symmetrized hyperbolic-secant Gaussian integral
$g(x, t) = \int_{-\infty}^\infty \mathrm{gaussianPDFReal}(x, t)(y)\,
\cosh(y/2)^{-1}\,dy$. -/
def coshGaussianIntegralReal (x t : ℝ) : ℝ :=
  ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal x (Real.toNNReal t) y * (Real.cosh (y / 2))⁻¹

/-! ### Elementary Bounds and Integrability -/

/-- For real $y$, $1 \le \cosh(y/2)$, so $|\cosh(y/2)^{-1}| \le 1$. -/
lemma inv_cosh_half_norm_le_one (y : ℝ) : ‖(Complex.cosh ((y : ℂ) / 2))⁻¹‖ ≤ 1 := by
  have hcast : Complex.cosh ((y : ℂ) / 2) = (Real.cosh (y / 2) : ℂ) := by
    push_cast
    rfl
  rw [hcast, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  refine inv_le_one_of_one_le₀ ?_
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp (y / 2), Real.add_one_le_exp (-(y / 2))]

/-- For real $y$, $1 \le 1 + e^y$, so $\|(1 + e^y)^{-1}\| \le 1$. -/
lemma inv_one_add_exp_norm_le_one (y : ℝ) : ‖(1 : ℂ) / (1 + Complex.exp (y : ℂ))‖ ≤ 1 := by
  have hcast : (1 : ℂ) + Complex.exp (y : ℂ) = ((1 + Real.exp y : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [one_div, hcast, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos y])

/-- Norm of the shifted complex Gaussian kernel on $\mathbb{R}$. -/
lemma norm_cexp_neg_sq_div {t : ℝ} (ht : 0 < t) (z : ℂ) (y : ℝ) :
    ‖Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2)‖ =
      Real.exp (z.im ^ 2 / (2 * t)) * Real.exp (-(1 / (2 * t)) * (y - z.re) ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hre : (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2).re =
      z.im ^ 2 / (2 * t) + -(1 / (2 * t)) * (y - z.re) ^ 2 := by
    have h1 : (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) =
        ((-(1 / (2 * t)) : ℝ) : ℂ) * ((y : ℂ) - z) ^ 2 := by
      push_cast
      ring
    rw [h1, Complex.re_ofReal_mul]
    have hsq : (((y : ℂ) - z) ^ 2).re = (y - z.re) ^ 2 - z.im ^ 2 := by
      simp [sq, Complex.sub_re, Complex.sub_im, Complex.mul_re]
    rw [hsq]
    ring
  exact hre

/-- Integrability of the complex Gaussian kernel for $t > 0$. -/
lemma integrable_cexp_neg_sq_div {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Integrable (fun y : ℝ ↦
      ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2)) := by
  have hint : Integrable (fun y : ℝ ↦
      (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (z.im ^ 2 / (2 * t)) *
        Real.exp (-(1 / (2 * t)) * (y - z.re) ^ 2)) := by
    have hg : Integrable (fun y : ℝ ↦ Real.exp (-(1 / (2 * t)) * y ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity)
    exact (hg.comp_sub_right z.re).const_mul _
  refine hint.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_cexp_neg_sq_div ht]
  exact le_of_eq (by ring)

/-- Integrability of the integrand of `coshGaussianIntegral` for $t > 0$. -/
lemma integrable_coshGaussianIntegrand {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Integrable (fun y : ℝ ↦
      ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
        (Complex.cosh ((y : ℂ) / 2))⁻¹) := by
  refine (integrable_cexp_neg_sq_div ht z).norm.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (inv_cosh_half_norm_le_one y)

/-- Integrability of the integrand of `logisticNormalIntegral` for $t > 0$. -/
lemma integrable_logisticNormalIntegrand {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Integrable (fun y : ℝ ↦
      ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
        (1 / (1 + Complex.exp (y : ℂ)))) := by
  refine (integrable_cexp_neg_sq_div ht z).norm.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (inv_one_add_exp_norm_le_one y)

/-! ### Explicit Real Bridges (`\label{varphidef}`, `\label{gdef}`) -/

/-- Explicit integral formula (`\label{varphidef}`) for the real logistic-normal integral. -/
theorem logisticNormalIntegralReal_eq_integral (x : ℝ) {t : ℝ} (ht : 0 < t) :
    logisticNormalIntegralReal x t =
      ∫ y : ℝ, (Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-(1 / (2 * t)) * (x - y) ^ 2) * (1 / (1 + Real.exp y)) := by
  unfold logisticNormalIntegralReal
  congr 1 with y
  have hnn : ((Real.toNNReal t : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
  rw [ProbabilityTheory.gaussianPDFReal_def, hnn, Real.sigmoid, neg_neg, one_div]
  dsimp only
  have hexp : -(y - x) ^ 2 / (2 * t) = -(1 / (2 * t)) * (x - y) ^ 2 := by ring
  simp only [hexp, one_div]

/-- Expectation form of `logisticNormalIntegralReal` against `ProbabilityTheory.gaussianReal`. -/
theorem logisticNormalIntegralReal_eq_integral_gaussianReal (x : ℝ) {t : ℝ} (ht : 0 < t) :
    logisticNormalIntegralReal x t =
      ∫ y : ℝ, Real.sigmoid (-y) ∂ProbabilityTheory.gaussianReal x (Real.toNNReal t) := by
  have hv : Real.toNNReal t ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
  unfold logisticNormalIntegralReal
  simp [smul_eq_mul]

/-- Restriction of `logisticNormalIntegral` to real arguments. -/
theorem logisticNormalIntegral_ofReal (x : ℝ) {t : ℝ} (ht : 0 < t) :
    logisticNormalIntegral (x : ℂ) t = (logisticNormalIntegralReal x t : ℂ) := by
  rw [logisticNormalIntegralReal_eq_integral x ht]
  unfold logisticNormalIntegral
  change (∫ y : ℝ, _) = RCLike.ofReal (∫ y : ℝ, _)
  rw [← integral_ofReal]
  congr 1 with y
  change ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
      Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (x : ℂ)) ^ 2) *
      (1 / (1 + Complex.exp (y : ℂ))) =
    (((Real.sqrt (2 * Real.pi * t))⁻¹ *
      Real.exp (-(1 / (2 * t)) * (x - y) ^ 2) * (1 / (1 + Real.exp y)) : ℝ) : ℂ)
  push_cast
  have hexp : -(1 / (2 * (t : ℂ))) * ((y : ℂ) - (x : ℂ)) ^ 2 =
      -(1 / (2 * (t : ℂ))) * ((x : ℂ) - (y : ℂ)) ^ 2 := by ring
  rw [hexp]

/-- Explicit integral formula (`\label{gdef}`) for `coshGaussianIntegralReal`. -/
theorem coshGaussianIntegralReal_eq_integral (x : ℝ) {t : ℝ} (ht : 0 < t) :
    coshGaussianIntegralReal x t =
      ∫ y : ℝ, (Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-(1 / (2 * t)) * (x - y) ^ 2) * (Real.cosh (y / 2))⁻¹ := by
  unfold coshGaussianIntegralReal
  congr 1 with y
  have hnn : ((Real.toNNReal t : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
  rw [ProbabilityTheory.gaussianPDFReal_def, hnn]
  dsimp only
  have hexp : -(y - x) ^ 2 / (2 * t) = -(1 / (2 * t)) * (x - y) ^ 2 := by ring
  rw [hexp]

/-- Restriction of `coshGaussianIntegral` to real arguments. -/
theorem coshGaussianIntegral_ofReal (x : ℝ) {t : ℝ} (ht : 0 < t) :
    coshGaussianIntegral (x : ℂ) t = (coshGaussianIntegralReal x t : ℂ) := by
  rw [coshGaussianIntegralReal_eq_integral x ht]
  unfold coshGaussianIntegral
  change (∫ y : ℝ, _) = RCLike.ofReal (∫ y : ℝ, _)
  rw [← integral_ofReal]
  congr 1 with y
  change ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
      Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (x : ℂ)) ^ 2) *
      (Complex.cosh ((y : ℂ) / 2))⁻¹ =
    (((Real.sqrt (2 * Real.pi * t))⁻¹ *
      Real.exp (-(1 / (2 * t)) * (x - y) ^ 2) * (Real.cosh (y / 2))⁻¹ : ℝ) : ℂ)
  push_cast
  have hexp : -(1 / (2 * (t : ℂ))) * ((y : ℂ) - (x : ℂ)) ^ 2 =
      -(1 / (2 * (t : ℂ))) * ((x : ℂ) - (y : ℂ)) ^ 2 := by ring
  rw [hexp]

/-! ### Evenness and Shift Relation -/

/-- Evenness of $g(z, t)$ in its first argument: $g(-z, t) = g(z, t)$. -/
theorem coshGaussianIntegral_neg (z : ℂ) (t : ℝ) :
    coshGaussianIntegral (-z) t = coshGaussianIntegral z t := by
  unfold coshGaussianIntegral
  rw [← integral_neg_eq_self]
  congr 1 with y
  have hcosh : Complex.cosh (((-y : ℝ) : ℂ) / 2) = Complex.cosh ((y : ℂ) / 2) := by
    have : ((-y : ℝ) : ℂ) / 2 = -((y : ℂ) / 2) := by push_cast; ring
    rw [this, Complex.cosh_neg]
  have hsq : (((-y : ℝ) : ℂ) - (-z)) ^ 2 = ((y : ℂ) - z) ^ 2 := by
    push_cast
    ring
  rw [hcosh, hsq]

/-- Evenness of $g(x, t)$ for real $x$. -/
theorem coshGaussianIntegralReal_neg (x : ℝ) {t : ℝ} (ht : 0 < t) :
    coshGaussianIntegralReal (-x) t = coshGaussianIntegralReal x t := by
  apply Complex.ofReal_injective
  rw [← coshGaussianIntegral_ofReal (-x) ht, ← coshGaussianIntegral_ofReal x ht,
    Complex.ofReal_neg, coshGaussianIntegral_neg]

/-- Shift identity connecting $\varphi(z, t)$ and $g(z - t/2, t)$:
$\varphi(z, t) = \frac{1}{2} e^{-\frac{1}{2}z + \frac{1}{8}t} g(z - \frac{1}{2}t, t)$. -/
theorem logisticNormalIntegral_eq_coshGaussianIntegral {t : ℝ} (ht : 0 < t) (z : ℂ) :
    logisticNormalIntegral z t =
      (1 / 2 : ℂ) * Complex.exp (-(1 / 2 : ℂ) * z + (1 / 8 : ℂ) * t) *
        coshGaussianIntegral (z - (1 / 2 : ℂ) * t) t := by
  unfold logisticNormalIntegral coshGaussianIntegral
  rw [← integral_const_mul]
  congr 1 with y
  symm
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have htrig : (1 / 2 : ℂ) * (Complex.cosh ((y : ℂ) / 2))⁻¹ =
      Complex.exp ((y : ℂ) / 2) * (1 / (1 + Complex.exp (y : ℂ))) := by
    have hne1 : Complex.exp ((y : ℂ) / 2) + Complex.exp (-((y : ℂ) / 2)) ≠ 0 := by
      have : Complex.cosh ((y : ℂ) / 2) ≠ 0 := by
        have hcast : Complex.cosh ((y : ℂ) / 2) = (Real.cosh (y / 2) : ℂ) := by
          push_cast; rfl
        rw [hcast]
        exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
      rw [Complex.cosh, div_ne_zero_iff] at this
      exact this.1
    have hne2 : (1 : ℂ) + Complex.exp (y : ℂ) ≠ 0 := by
      have hcast : (1 : ℂ) + Complex.exp (y : ℂ) = ((1 + Real.exp y : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hexp : Complex.exp ((y : ℂ) / 2) * Complex.exp ((y : ℂ) / 2) = Complex.exp (y : ℂ) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hexp2 : Complex.exp (-((y : ℂ) / 2)) * Complex.exp ((y : ℂ) / 2) = 1 := by
      rw [← Complex.exp_add]
      simp
    rw [Complex.cosh, inv_div]
    field_simp [hne1, hne2]
    calc
      1 + Complex.exp (y : ℂ)
        = Complex.exp (-((y : ℂ) / 2)) * Complex.exp ((y : ℂ) / 2) +
            Complex.exp ((y : ℂ) / 2) * Complex.exp ((y : ℂ) / 2) := by rw [hexp, hexp2]
      _ = Complex.exp ((y : ℂ) / 2) *
            (Complex.exp ((y : ℂ) / 2) + Complex.exp (-((y : ℂ) / 2))) := by ring
  have hexp_alg :
      Complex.exp (-(1 / 2 : ℂ) * z + (1 / 8 : ℂ) * t) *
        Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z - (1 / 2 : ℂ) * t)) ^ 2) *
        Complex.exp ((y : ℂ) / 2) =
      Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [ht0]
    ring
  calc
    (1 / 2 : ℂ) * Complex.exp (-(1 / 2 : ℂ) * z + (1 / 8 : ℂ) * t) *
        (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z - (1 / 2 : ℂ) * t)) ^ 2) *
          (Complex.cosh ((y : ℂ) / 2))⁻¹)
      = ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          (Complex.exp (-(1 / 2 : ℂ) * z + (1 / 8 : ℂ) * t) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z - (1 / 2 : ℂ) * t)) ^ 2)) *
          ((1 / 2 : ℂ) * (Complex.cosh ((y : ℂ) / 2))⁻¹) := by ring
    _ = ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          (Complex.exp (-(1 / 2 : ℂ) * z + (1 / 8 : ℂ) * t) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z - (1 / 2 : ℂ) * t)) ^ 2) *
            Complex.exp ((y : ℂ) / 2)) *
          (1 / (1 + Complex.exp (y : ℂ))) := by rw [htrig]; ring
    _ = ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
          (1 / (1 + Complex.exp (y : ℂ))) := by rw [hexp_alg]

/-- Real-argument version of `logisticNormalIntegral_eq_coshGaussianIntegral`. -/
theorem logisticNormalIntegralReal_eq_coshGaussianIntegralReal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    logisticNormalIntegralReal x t =
      (1 / 2) * Real.exp (-(1 / 2) * x + (1 / 8) * t) *
        coshGaussianIntegralReal (x - (1 / 2) * t) t := by
  apply Complex.ofReal_injective
  rw [← logisticNormalIntegral_ofReal x ht, logisticNormalIntegral_eq_coshGaussianIntegral ht]
  have harg : ((x : ℂ) - (1 / 2 : ℂ) * t) = ((x - (1 / 2) * t : ℝ) : ℂ) := by push_cast; ring
  rw [harg, coshGaussianIntegral_ofReal (x - (1 / 2) * t) ht]
  push_cast
  ring

/-! ### Quasi-Periodicity Recursions (`\label{Mordell2g}`, `\label{LNrec}`) -/

/-- Normalization of the shifted Gaussian integral:
$\int_{-\infty}^\infty \frac{1}{\sqrt{2\pi t}} e^{-\frac{1}{2t}(y - z)^2}\,dy = 1$. -/
lemma integral_cexp_neg_sq_div_eq_one {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (∫ y : ℝ, ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
      Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2)) = 1 := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [integral_const_mul]
  have hrewrite : ∀ y : ℝ,
      Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) =
        Complex.exp (-z ^ 2 / (2 * (t : ℂ))) *
          (Complex.exp (I * (-I * z / (t : ℂ)) * (y : ℂ)) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * (y : ℂ) ^ 2)) := by
    intro y
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hI2 : (I : ℂ) * I = -1 := Complex.I_mul_I
    calc
      -(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2
        = -z ^ 2 / (2 * (t : ℂ)) + (z * (y : ℂ) / (t : ℂ) +
            -(1 / (2 * (t : ℂ))) * (y : ℂ) ^ 2) := by field_simp [ht0]; ring
      _ = -z ^ 2 / (2 * (t : ℂ)) + (-(I * I) * z * (y : ℂ) / (t : ℂ) +
            -(1 / (2 * (t : ℂ))) * (y : ℂ) ^ 2) := by rw [hI2]; ring
      _ = -z ^ 2 / (2 * (t : ℂ)) + (I * (-I * z / (t : ℂ)) * (y : ℂ) +
            -(1 / (2 * (t : ℂ))) * (y : ℂ) ^ 2) := by ring
  simp_rw [hrewrite, integral_const_mul]
  have hb : 0 < (1 / (2 * (t : ℂ))).re := by
    have : (1 / (2 * (t : ℂ))) = ((1 / (2 * t) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
    positivity
  rw [fourierIntegral_gaussian hb]
  have hpi : (Real.pi : ℂ) / (1 / (2 * (t : ℂ))) = ((2 * Real.pi * t : ℝ) : ℂ) := by
    push_cast
    field_simp [ht0]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hpi, hhalf, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi * t),
    ← Real.sqrt_eq_rpow]
  have hcancel : -(-I * z / (t : ℂ)) ^ 2 / (4 * (1 / (2 * (t : ℂ)))) = z ^ 2 / (2 * (t : ℂ)) := by
    have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    field_simp [ht0]
    rw [hI2]
    ring
  rw [hcancel]
  have hsqrt0 : (Real.sqrt (2 * Real.pi * t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  calc
    ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
        (Complex.exp (-z ^ 2 / (2 * (t : ℂ))) *
          ((Real.sqrt (2 * Real.pi * t) : ℂ) * Complex.exp (z ^ 2 / (2 * (t : ℂ)))))
      = (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) * (Real.sqrt (2 * Real.pi * t) : ℂ)) *
          (Complex.exp (-z ^ 2 / (2 * (t : ℂ))) * Complex.exp (z ^ 2 / (2 * (t : ℂ)))) := by ring
    _ = 1 * Complex.exp (-z ^ 2 / (2 * (t : ℂ)) + z ^ 2 / (2 * (t : ℂ))) := by
        rw [inv_mul_cancel₀ hsqrt0, ← Complex.exp_add]
    _ = 1 := by
        rw [neg_div, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Two-term quasi-periodicity recursion for $g(z, t)$ (`\label{Mordell2g}`):
$e^{-\frac{1}{2}z} g(z - \frac{1}{2}t, t) + e^{\frac{1}{2}z} g(z + \frac{1}{2}t, t) =
2 e^{-\frac{1}{8}t}$. -/
theorem coshGaussianIntegral_rec {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Complex.exp (-(1 / 2 : ℂ) * z) * coshGaussianIntegral (z - (1 / 2 : ℂ) * t) t +
      Complex.exp ((1 / 2 : ℂ) * z) * coshGaussianIntegral (z + (1 / 2 : ℂ) * t) t =
    2 * Complex.exp (-(1 / 8 : ℂ) * t) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h1 := (integrable_coshGaussianIntegrand ht (z - (1 / 2 : ℂ) * t)).const_mul
    (Complex.exp (-(1 / 2 : ℂ) * z))
  have h2 := (integrable_coshGaussianIntegrand ht (z + (1 / 2 : ℂ) * t)).const_mul
    (Complex.exp ((1 / 2 : ℂ) * z))
  unfold coshGaussianIntegral
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
  have hpoint : ∀ y : ℝ,
      Complex.exp (-(1 / 2 : ℂ) * z) *
          (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z - (1 / 2 : ℂ) * t)) ^ 2) *
            (Complex.cosh ((y : ℂ) / 2))⁻¹) +
        Complex.exp ((1 / 2 : ℂ) * z) *
          (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (1 / 2 : ℂ) * t)) ^ 2) *
            (Complex.cosh ((y : ℂ) / 2))⁻¹) =
      (2 * Complex.exp (-(1 / 8 : ℂ) * t)) *
        (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2)) := by
    intro y
    have hcosh0 : Complex.cosh ((y : ℂ) / 2) ≠ 0 := by
      have hcast : Complex.cosh ((y : ℂ) / 2) = (Real.cosh (y / 2) : ℂ) := by push_cast; rfl
      rw [hcast]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    have he1 :
        Complex.exp (-(1 / 2 : ℂ) * z) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z - (1 / 2 : ℂ) * t)) ^ 2) =
        Complex.exp (-(1 / 8 : ℂ) * t) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
          Complex.exp (-((y : ℂ) / 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      field_simp [ht0]
      ring
    have he2 :
        Complex.exp ((1 / 2 : ℂ) * z) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (1 / 2 : ℂ) * t)) ^ 2) =
        Complex.exp (-(1 / 8 : ℂ) * t) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2) *
          Complex.exp ((y : ℂ) / 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      field_simp [ht0]
      ring
    have hsum_cosh :
        (Complex.exp (-((y : ℂ) / 2)) + Complex.exp ((y : ℂ) / 2)) *
          (Complex.cosh ((y : ℂ) / 2))⁻¹ = 2 := by
      have hne : Complex.exp ((y : ℂ) / 2) + Complex.exp (-((y : ℂ) / 2)) ≠ 0 := by
        rw [Complex.cosh, div_ne_zero_iff] at hcosh0
        exact hcosh0.1
      rw [Complex.cosh, inv_div, ← mul_div_assoc, div_eq_iff hne]
      ring
    calc
      Complex.exp (-(1 / 2 : ℂ) * z) *
          (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z - (1 / 2 : ℂ) * t)) ^ 2) *
            (Complex.cosh ((y : ℂ) / 2))⁻¹) +
        Complex.exp ((1 / 2 : ℂ) * z) *
          (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (1 / 2 : ℂ) * t)) ^ 2) *
            (Complex.cosh ((y : ℂ) / 2))⁻¹)
        = ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            (Complex.exp (-(1 / 2 : ℂ) * z) *
              Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z - (1 / 2 : ℂ) * t)) ^ 2) +
             Complex.exp ((1 / 2 : ℂ) * z) *
              Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (z + (1 / 2 : ℂ) * t)) ^ 2)) *
            (Complex.cosh ((y : ℂ) / 2))⁻¹ := by ring
      _ = ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
            (Complex.exp (-(1 / 8 : ℂ) * t) *
              Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2)) *
            ((Complex.exp (-((y : ℂ) / 2)) + Complex.exp ((y : ℂ) / 2)) *
              (Complex.cosh ((y : ℂ) / 2))⁻¹) := by rw [he1, he2]; ring
      _ = (2 * Complex.exp (-(1 / 8 : ℂ) * t)) *
            (((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
              Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - z) ^ 2)) := by
          rw [hsum_cosh]
          ring
  simp_rw [hpoint]
  rw [integral_const_mul, integral_cexp_neg_sq_div_eq_one ht z, mul_one]

/-- Real-argument version of `coshGaussianIntegral_rec` (`\label{Mordell2g}`). -/
theorem coshGaussianIntegralReal_rec {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Real.exp (-(1 / 2) * x) * coshGaussianIntegralReal (x - (1 / 2) * t) t +
      Real.exp ((1 / 2) * x) * coshGaussianIntegralReal (x + (1 / 2) * t) t =
    2 * Real.exp (-(1 / 8) * t) := by
  apply Complex.ofReal_injective
  have h := coshGaussianIntegral_rec ht (x : ℂ)
  have hsub : ((x : ℂ) - (1 / 2 : ℂ) * t) = ((x - (1 / 2) * t : ℝ) : ℂ) := by push_cast; ring
  have hadd : ((x : ℂ) + (1 / 2 : ℂ) * t) = ((x + (1 / 2) * t : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, hadd, coshGaussianIntegral_ofReal _ ht, coshGaussianIntegral_ofReal _ ht] at h
  push_cast at h ⊢
  exact h

/-- Recursion relation for the logistic-normal integral (`\label{LNrec}`):
$\varphi(z + t, t) = e^{-z - \frac{1}{2}t} (1 - \varphi(z, t))$. -/
theorem logisticNormalIntegral_rec {t : ℝ} (ht : 0 < t) (z : ℂ) :
    logisticNormalIntegral (z + t) t =
      Complex.exp (-z - (1 / 2 : ℂ) * t) * (1 - logisticNormalIntegral z t) := by
  have h1 := logisticNormalIntegral_eq_coshGaussianIntegral ht (z + t)
  have h2 := logisticNormalIntegral_eq_coshGaussianIntegral ht z
  have hrec := coshGaussianIntegral_rec ht z
  have harg1 : z + (t : ℂ) - (1 / 2 : ℂ) * t = z + (1 / 2 : ℂ) * t := by ring
  rw [harg1] at h1
  have hsolve_g :
      coshGaussianIntegral (z + (1 / 2 : ℂ) * t) t =
        Complex.exp (-(1 / 2 : ℂ) * z) *
          (2 * Complex.exp (-(1 / 8 : ℂ) * t) -
            Complex.exp (-(1 / 2 : ℂ) * z) * coshGaussianIntegral (z - (1 / 2 : ℂ) * t) t) := by
    have hmul : Complex.exp (-(1 / 2 : ℂ) * z) * Complex.exp ((1 / 2 : ℂ) * z) = 1 := by
      rw [← Complex.exp_add]; simp
    calc
      coshGaussianIntegral (z + (1 / 2 : ℂ) * t) t
        = Complex.exp (-(1 / 2 : ℂ) * z) *
            (Complex.exp ((1 / 2 : ℂ) * z) * coshGaussianIntegral (z + (1 / 2 : ℂ) * t) t) := by
            rw [← mul_assoc, hmul, one_mul]
      _ = Complex.exp (-(1 / 2 : ℂ) * z) *
            (2 * Complex.exp (-(1 / 8 : ℂ) * t) -
              Complex.exp (-(1 / 2 : ℂ) * z) * coshGaussianIntegral (z - (1 / 2 : ℂ) * t) t) := by
            rw [eq_sub_of_add_eq' hrec]
  have hexp_a :
      ((1 / 2 : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (z + t) + (1 / 8 : ℂ) * t) *
        Complex.exp (-(1 / 2 : ℂ) * z)) * (2 * Complex.exp (-(1 / 8 : ℂ) * t)) =
      Complex.exp (-z - (1 / 2 : ℂ) * t) := by
    calc
      _ = ((1 / 2 : ℂ) * 2) *
            ((Complex.exp (-(1 / 2 : ℂ) * (z + t) + (1 / 8 : ℂ) * t) *
              Complex.exp (-(1 / 2 : ℂ) * z)) *
              Complex.exp (-(1 / 8 : ℂ) * t)) := by ring
      _ = Complex.exp (-z - (1 / 2 : ℂ) * t) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          norm_num
          congr 1
          ring
  have hexp_b :
      ((1 / 2 : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (z + t) + (1 / 8 : ℂ) * t) *
        Complex.exp (-(1 / 2 : ℂ) * z)) *
        (Complex.exp (-(1 / 2 : ℂ) * z) * coshGaussianIntegral (z - (1 / 2 : ℂ) * t) t) =
      Complex.exp (-z - (1 / 2 : ℂ) * t) *
        ((1 / 2 : ℂ) * Complex.exp (-(1 / 2 : ℂ) * z + (1 / 8 : ℂ) * t) *
          coshGaussianIntegral (z - (1 / 2 : ℂ) * t) t) := by
    have he :
        (Complex.exp (-(1 / 2 : ℂ) * (z + t) + (1 / 8 : ℂ) * t) * Complex.exp (-(1 / 2 : ℂ) * z)) *
          Complex.exp (-(1 / 2 : ℂ) * z) =
        Complex.exp (-z - (1 / 2 : ℂ) * t) * Complex.exp (-(1 / 2 : ℂ) * z + (1 / 8 : ℂ) * t) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    calc
      _ = (1 / 2 : ℂ) *
            ((Complex.exp (-(1 / 2 : ℂ) * (z + t) + (1 / 8 : ℂ) * t) *
              Complex.exp (-(1 / 2 : ℂ) * z)) * Complex.exp (-(1 / 2 : ℂ) * z)) *
            coshGaussianIntegral (z - (1 / 2 : ℂ) * t) t := by ring
      _ = _ := by rw [he]; ring
  calc
    logisticNormalIntegral (z + t) t
      = (1 / 2 : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (z + t) + (1 / 8 : ℂ) * t) *
          coshGaussianIntegral (z + (1 / 2 : ℂ) * t) t := h1
    _ = ((1 / 2 : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (z + t) + (1 / 8 : ℂ) * t) *
          Complex.exp (-(1 / 2 : ℂ) * z)) *
          (2 * Complex.exp (-(1 / 8 : ℂ) * t) -
            Complex.exp (-(1 / 2 : ℂ) * z) * coshGaussianIntegral (z - (1 / 2 : ℂ) * t) t) := by
          rw [hsolve_g]; ring
    _ = Complex.exp (-z - (1 / 2 : ℂ) * t) *
          (1 - (1 / 2 : ℂ) * Complex.exp (-(1 / 2 : ℂ) * z + (1 / 8 : ℂ) * t) *
            coshGaussianIntegral (z - (1 / 2 : ℂ) * t) t) := by
          rw [mul_sub, hexp_a, hexp_b, mul_sub, mul_one]
    _ = Complex.exp (-z - (1 / 2 : ℂ) * t) * (1 - logisticNormalIntegral z t) := by rw [← h2]

/-- Real-argument version of `logisticNormalIntegral_rec` (`\label{LNrec}`). -/
theorem logisticNormalIntegralReal_rec {t : ℝ} (ht : 0 < t) (x : ℝ) :
    logisticNormalIntegralReal (x + t) t =
      Real.exp (-x - (1 / 2) * t) * (1 - logisticNormalIntegralReal x t) := by
  apply Complex.ofReal_injective
  have h := logisticNormalIntegral_rec ht (x : ℂ)
  have hadd : ((x : ℂ) + (t : ℂ)) = ((x + t : ℝ) : ℂ) := by push_cast; ring
  rw [hadd, logisticNormalIntegral_ofReal _ ht, logisticNormalIntegral_ofReal _ ht] at h
  push_cast at h ⊢
  exact h

/-! ### Exact Boundary and Half-Integer Grid Evaluations (`\label{gatt2}`, `\label{prop:2}`) -/

/-- Exact value at $z = \frac{1}{2}t$: $g(\frac{1}{2}t, t) = e^{-\frac{1}{8}t}$
(`\label{gatt2}`). -/
theorem coshGaussianIntegral_half_mul {t : ℝ} (ht : 0 < t) :
    coshGaussianIntegral ((1 / 2 : ℂ) * t) t = Complex.exp (-(1 / 8 : ℂ) * t) := by
  have h := coshGaussianIntegral_rec ht 0
  simp only [mul_zero, Complex.exp_zero, one_mul, zero_sub, zero_add,
    coshGaussianIntegral_neg] at h
  linear_combination (1 / 2 : ℂ) * h

/-- Exact value at $z = -\frac{1}{2}t$: $g(-\frac{1}{2}t, t) = e^{-\frac{1}{8}t}$
(`\label{gatt2}`). -/
theorem coshGaussianIntegral_neg_half_mul {t : ℝ} (ht : 0 < t) :
    coshGaussianIntegral (-(1 / 2 : ℂ) * t) t = Complex.exp (-(1 / 8 : ℂ) * t) := by
  have harg : -(1 / 2 : ℂ) * t = -((1 / 2 : ℂ) * t) := by ring
  rw [harg, coshGaussianIntegral_neg, coshGaussianIntegral_half_mul ht]

/-- Real-argument value at $x = \frac{1}{2}t$: $g(\frac{1}{2}t, t) = e^{-\frac{1}{8}t}$. -/
theorem coshGaussianIntegralReal_half_mul {t : ℝ} (ht : 0 < t) :
    coshGaussianIntegralReal ((1 / 2) * t) t = Real.exp (-(1 / 8) * t) := by
  apply Complex.ofReal_injective
  have h := coshGaussianIntegral_half_mul ht
  have harg : ((1 / 2 : ℂ) * t) = (((1 / 2) * t : ℝ) : ℂ) := by push_cast; ring
  rw [harg, coshGaussianIntegral_ofReal _ ht] at h
  push_cast at h ⊢
  exact h

/-- Exact value of the logistic-normal integral at the origin: $\varphi(0, t) = \frac{1}{2}$. -/
theorem logisticNormalIntegral_zero {t : ℝ} (ht : 0 < t) :
    logisticNormalIntegral 0 t = 1 / 2 := by
  have harg : (0 : ℂ) - (1 / 2 : ℂ) * t = -(1 / 2 : ℂ) * t := by ring
  rw [logisticNormalIntegral_eq_coshGaussianIntegral ht 0, harg,
    coshGaussianIntegral_neg_half_mul ht]
  simp only [mul_zero, zero_add]
  rw [mul_assoc, ← Complex.exp_add]
  have h0 : (1 / 8 : ℂ) * t + -(1 / 8 : ℂ) * t = 0 := by ring
  rw [h0, Complex.exp_zero, mul_one]

/-- Real-argument value at the origin: $\varphi(0, t) = \frac{1}{2}$. -/
theorem logisticNormalIntegralReal_zero {t : ℝ} (ht : 0 < t) :
    logisticNormalIntegralReal 0 t = 1 / 2 := by
  apply Complex.ofReal_injective
  rw [← logisticNormalIntegral_ofReal 0 ht, Complex.ofReal_zero, logisticNormalIntegral_zero ht]
  push_cast
  rfl

/-- Exact grid evaluation of $g((k + \frac{1}{2})t, t)$ for all $k \in \mathbb{N}$
(`\label{prop:2}`, `\label{GaussSum10}`):
$$g\left((k + \tfrac{1}{2})t, t\right) = 2 e^{-\frac{1}{2}(k + \frac{1}{4})t}
\left(\sum_{j=0}^{k-1} (-1)^j e^{(\frac{1}{2}j^2 - jk)t} +
\frac{1}{2} (-1)^k e^{(\frac{1}{2}k^2 - k^2)t}\right).$$ -/
theorem coshGaussianIntegral_grid {t : ℝ} (ht : 0 < t) (k : ℕ) :
    coshGaussianIntegral (((k : ℂ) + 1 / 2) * t) t =
      2 * Complex.exp (-(1 / 2 : ℂ) * ((k : ℂ) + 1 / 4) * t) *
        ((∑ j ∈ Finset.range k,
            (-1 : ℂ) ^ j * Complex.exp (((j : ℂ) ^ 2 / 2 - (j : ℂ) * k) * t)) +
          (1 / 2 : ℂ) * (-1 : ℂ) ^ k * Complex.exp (((k : ℂ) ^ 2 / 2 - (k : ℂ) * k) * t)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.range_zero, Finset.sum_empty, pow_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self,
      zero_mul, Complex.exp_zero, mul_one]
    rw [coshGaussianIntegral_half_mul ht]
    have hexp : -(1 / 8 : ℂ) * t = -(1 / 2 : ℂ) * (1 / 4) * t := by ring
    rw [hexp]
    ring
  | succ k ih =>
    have hrec := coshGaussianIntegral_rec ht (((k : ℂ) + 1) * t)
    have harg_prev : ((k : ℂ) + 1) * t - (1 / 2 : ℂ) * t = ((k : ℂ) + 1 / 2) * t := by ring
    have harg_next : ((k : ℂ) + 1) * t + (1 / 2 : ℂ) * t = (((k + 1 : ℕ) : ℂ) + 1 / 2) * t := by
      push_cast; ring
    rw [harg_prev, harg_next] at hrec
    have hsolve : coshGaussianIntegral ((((k + 1 : ℕ) : ℂ) + 1 / 2) * t) t =
        2 * Complex.exp (-(1 / 2 : ℂ) * (((k + 1 : ℕ) : ℂ) + 1 / 4) * t) -
          Complex.exp (-((k : ℂ) + 1) * t) * coshGaussianIntegral (((k : ℂ) + 1 / 2) * t) t := by
      have hmul : Complex.exp (-((k : ℂ) + 1) * t) *
          Complex.exp ((1 / 2 : ℂ) * (((k : ℂ) + 1) * t)) =
          Complex.exp (-(1 / 2 : ℂ) * (((k : ℂ) + 1) * t)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hmul2 : Complex.exp (-(1 / 2 : ℂ) * (((k : ℂ) + 1) * t)) *
          (2 * Complex.exp (-(1 / 8 : ℂ) * t)) =
          2 * Complex.exp (-(1 / 2 : ℂ) * (((k + 1 : ℕ) : ℂ) + 1 / 4) * t) := by
        calc
          _ = 2 * (Complex.exp (-(1 / 2 : ℂ) * (((k : ℂ) + 1) * t)) *
                Complex.exp (-(1 / 8 : ℂ) * t)) := by ring
          _ = 2 * Complex.exp (-(1 / 2 : ℂ) * (((k + 1 : ℕ) : ℂ) + 1 / 4) * t) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
      calc
        coshGaussianIntegral ((((k + 1 : ℕ) : ℂ) + 1 / 2) * t) t
          = Complex.exp (-(1 / 2 : ℂ) * (((k : ℂ) + 1) * t)) *
              (Complex.exp ((1 / 2 : ℂ) * (((k : ℂ) + 1) * t)) *
                coshGaussianIntegral ((((k + 1 : ℕ) : ℂ) + 1 / 2) * t) t) := by
              rw [← mul_assoc, ← Complex.exp_add]
              have : -(1 / 2 : ℂ) * (((k : ℂ) + 1) * t) +
                  (1 / 2 : ℂ) * (((k : ℂ) + 1) * t) = 0 := by ring
              rw [this, Complex.exp_zero, one_mul]
        _ = Complex.exp (-(1 / 2 : ℂ) * (((k : ℂ) + 1) * t)) *
              (2 * Complex.exp (-(1 / 8 : ℂ) * t) -
                Complex.exp (-(1 / 2 : ℂ) * (((k : ℂ) + 1) * t)) *
                  coshGaussianIntegral (((k : ℂ) + 1 / 2) * t) t) := by
              rw [eq_sub_of_add_eq' hrec]
        _ = 2 * Complex.exp (-(1 / 2 : ℂ) * (((k + 1 : ℕ) : ℂ) + 1 / 4) * t) -
              Complex.exp (-((k : ℂ) + 1) * t) *
                coshGaussianIntegral (((k : ℂ) + 1 / 2) * t) t := by
              rw [mul_sub, hmul2, ← mul_assoc, ← Complex.exp_add]
              congr 2; congr 1; ring
    rw [hsolve, ih]
    set P := 2 * Complex.exp (-(1 / 2 : ℂ) * (((k + 1 : ℕ) : ℂ) + 1 / 4) * t)
    have hfirst :
        P = P * ((-1 : ℂ) ^ 0 * Complex.exp (((0 : ℂ) ^ 2 / 2 - (0 : ℂ) * (k + 1 : ℕ)) * t)) := by
      simp only [pow_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, zero_mul, sub_self, Complex.exp_zero, mul_one]
    have hshift_pref :
        Complex.exp (-((k : ℂ) + 1) * t) *
          (2 * Complex.exp (-(1 / 2 : ℂ) * ((k : ℂ) + 1 / 4) * t)) =
        P * Complex.exp (-((k : ℂ) + 1 / 2) * t) := by
      simp only [P]
      push_cast
      calc
        Complex.exp (-((k : ℂ) + 1) * t) *
            (2 * Complex.exp (-(1 / 2 : ℂ) * ((k : ℂ) + 1 / 4) * t))
          = 2 * (Complex.exp (-((k : ℂ) + 1) * t) *
              Complex.exp (-(1 / 2 : ℂ) * ((k : ℂ) + 1 / 4) * t)) := by ring
        _ = 2 * (Complex.exp (-(1 / 2 : ℂ) * ((k : ℂ) + 1 + 1 / 4) * t) *
              Complex.exp (-((k : ℂ) + 1 / 2) * t)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2; ring
        _ = _ := by ring
    have hterm : ∀ j : ℕ,
        -(Complex.exp (-((k : ℂ) + 1) * t) *
          (2 * Complex.exp (-(1 / 2 : ℂ) * ((k : ℂ) + 1 / 4) * t)) *
          ((-1 : ℂ) ^ j * Complex.exp (((j : ℂ) ^ 2 / 2 - (j : ℂ) * k) * t))) =
        P * ((-1 : ℂ) ^ (j + 1) *
          Complex.exp ((((j + 1 : ℕ) : ℂ) ^ 2 / 2 - ((j + 1 : ℕ) : ℂ) * (k + 1 : ℕ)) * t)) := by
      intro j
      calc
        -(Complex.exp (-((k : ℂ) + 1) * t) *
            (2 * Complex.exp (-(1 / 2 : ℂ) * ((k : ℂ) + 1 / 4) * t)) *
            ((-1 : ℂ) ^ j * Complex.exp (((j : ℂ) ^ 2 / 2 - (j : ℂ) * k) * t)))
          = P * ((-(-1 : ℂ) ^ j) *
              (Complex.exp (-((k : ℂ) + 1 / 2) * t) *
                Complex.exp (((j : ℂ) ^ 2 / 2 - (j : ℂ) * k) * t))) := by
              rw [hshift_pref]; ring
        _ = P * ((-1 : ℂ) ^ (j + 1) *
              Complex.exp ((((j + 1 : ℕ) : ℂ) ^ 2 / 2 - ((j + 1 : ℕ) : ℂ) * (k + 1 : ℕ)) * t)) := by
              rw [pow_succ, ← Complex.exp_add]
              congr 2
              · ring
              · congr 1
                push_cast
                ring
    have hsplit_sum :
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ j * Complex.exp (((j : ℂ) ^ 2 / 2 - (j : ℂ) * (k + 1 : ℕ)) * t)) =
        (-1 : ℂ) ^ 0 * Complex.exp (((0 : ℂ) ^ 2 / 2 - (0 : ℂ) * (k + 1 : ℕ)) * t) +
          ∑ j ∈ Finset.range k,
            (-1 : ℂ) ^ (j + 1) *
              Complex.exp ((((j + 1 : ℕ) : ℂ) ^ 2 / 2 - ((j + 1 : ℕ) : ℂ) * (k + 1 : ℕ)) * t) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [Nat.cast_zero]
    have hlast_term :
        -(Complex.exp (-((k : ℂ) + 1) * t) *
          (2 * Complex.exp (-(1 / 2 : ℂ) * ((k : ℂ) + 1 / 4) * t)) *
          ((1 / 2 : ℂ) * (-1 : ℂ) ^ k * Complex.exp (((k : ℂ) ^ 2 / 2 - (k : ℂ) * k) * t))) =
        P * ((1 / 2 : ℂ) * (-1 : ℂ) ^ (k + 1) *
          Complex.exp ((((k + 1 : ℕ) : ℂ) ^ 2 / 2 - ((k + 1 : ℕ) : ℂ) * (k + 1 : ℕ)) * t)) := by
      have hk := hterm k
      calc
        -(Complex.exp (-((k : ℂ) + 1) * t) *
            (2 * Complex.exp (-(1 / 2 : ℂ) * ((k : ℂ) + 1 / 4) * t)) *
            ((1 / 2 : ℂ) * (-1 : ℂ) ^ k * Complex.exp (((k : ℂ) ^ 2 / 2 - (k : ℂ) * k) * t)))
          = (1 / 2 : ℂ) * -(Complex.exp (-((k : ℂ) + 1) * t) *
              (2 * Complex.exp (-(1 / 2 : ℂ) * ((k : ℂ) + 1 / 4) * t)) *
              ((-1 : ℂ) ^ k * Complex.exp (((k : ℂ) ^ 2 / 2 - (k : ℂ) * k) * t))) := by ring
        _ = (1 / 2 : ℂ) * (P * ((-1 : ℂ) ^ (k + 1) *
              Complex.exp ((((k + 1 : ℕ) : ℂ) ^ 2 / 2 -
                ((k + 1 : ℕ) : ℂ) * (k + 1 : ℕ)) * t))) := by rw [hk]
        _ = P * ((1 / 2 : ℂ) * (-1 : ℂ) ^ (k + 1) *
              Complex.exp ((((k + 1 : ℕ) : ℂ) ^ 2 / 2 - ((k + 1 : ℕ) : ℂ) * (k + 1 : ℕ)) * t)) := by
              ring
    rw [hsplit_sum, mul_add, mul_add]
    have hsum_eq :
        -(Complex.exp (-((k : ℂ) + 1) * t) *
          (2 * Complex.exp (-(1 / 2 : ℂ) * ((k : ℂ) + 1 / 4) * t) *
            ∑ j ∈ Finset.range k,
              (-1 : ℂ) ^ j * Complex.exp (((j : ℂ) ^ 2 / 2 - (j : ℂ) * k) * t))) =
        P * ∑ j ∈ Finset.range k,
          (-1 : ℂ) ^ (j + 1) *
            Complex.exp ((((j + 1 : ℕ) : ℂ) ^ 2 / 2 - ((j + 1 : ℕ) : ℂ) * (k + 1 : ℕ)) * t) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := hterm j
      linear_combination hj
    linear_combination hfirst + hlast_term + hsum_eq

/-- Real-argument grid evaluation (`\label{prop:2}`, `\label{GaussSum10}`). -/
theorem coshGaussianIntegralReal_grid {t : ℝ} (ht : 0 < t) (k : ℕ) :
    coshGaussianIntegralReal (((k : ℝ) + 1 / 2) * t) t =
      2 * Real.exp (-(1 / 2) * ((k : ℝ) + 1 / 4) * t) *
        ((∑ j ∈ Finset.range k,
            (-1 : ℝ) ^ j * Real.exp (((j : ℝ) ^ 2 / 2 - (j : ℝ) * k) * t)) +
          (1 / 2) * (-1 : ℝ) ^ k * Real.exp (((k : ℝ) ^ 2 / 2 - (k : ℝ) * k) * t)) := by
  apply Complex.ofReal_injective
  have h := coshGaussianIntegral_grid ht k
  have harg : (((k : ℂ) + 1 / 2) * t) = ((((k : ℝ) + 1 / 2) * t : ℝ) : ℂ) := by push_cast; ring
  rw [harg, coshGaussianIntegral_ofReal _ ht] at h
  push_cast at h ⊢
  exact h

/-- Reflection symmetry of the logistic-normal integral (`\label{prop:2}`):
$\varphi(-z, t) = 1 - \varphi(z, t)$. -/
theorem logisticNormalIntegral_neg {t : ℝ} (ht : 0 < t) (z : ℂ) :
    logisticNormalIntegral (-z) t = 1 - logisticNormalIntegral z t := by
  have h1 := logisticNormalIntegral_eq_coshGaussianIntegral ht (-z)
  have h2 := logisticNormalIntegral_eq_coshGaussianIntegral ht z
  have hrec := coshGaussianIntegral_rec ht z
  have heven : coshGaussianIntegral (-z - (1 / 2 : ℂ) * t) t =
      coshGaussianIntegral (z + (1 / 2 : ℂ) * t) t := by
    have harg : -z - (1 / 2 : ℂ) * t = -(z + (1 / 2 : ℂ) * t) := by ring
    rw [harg, coshGaussianIntegral_neg]
  have hmul_sum :
      (1 / 2 : ℂ) * Complex.exp ((1 / 8 : ℂ) * t) *
        (Complex.exp (-(1 / 2 : ℂ) * z) * coshGaussianIntegral (z - (1 / 2 : ℂ) * t) t +
          Complex.exp ((1 / 2 : ℂ) * z) * coshGaussianIntegral (z + (1 / 2 : ℂ) * t) t) = 1 := by
    rw [hrec]
    calc
      (1 / 2 : ℂ) * Complex.exp ((1 / 8 : ℂ) * t) * (2 * Complex.exp (-(1 / 8 : ℂ) * t))
        = ((1 / 2 : ℂ) * 2) *
            (Complex.exp ((1 / 8 : ℂ) * t) * Complex.exp (-(1 / 8 : ℂ) * t)) := by ring
      _ = 1 := by
            rw [← Complex.exp_add]
            have h0 : (1 / 8 : ℂ) * t + -(1 / 8 : ℂ) * t = 0 := by ring
            rw [h0, Complex.exp_zero]
            norm_num
  have hsum : logisticNormalIntegral (-z) t + logisticNormalIntegral z t = 1 := by
    rw [h1, h2, heven]
    have hexp1 : Complex.exp (-(1 / 2 : ℂ) * -z + (1 / 8 : ℂ) * t) =
        Complex.exp ((1 / 8 : ℂ) * t) * Complex.exp ((1 / 2 : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp2 : Complex.exp (-(1 / 2 : ℂ) * z + (1 / 8 : ℂ) * t) =
        Complex.exp ((1 / 8 : ℂ) * t) * Complex.exp (-(1 / 2 : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp1, hexp2]
    linear_combination hmul_sum
  exact eq_sub_of_add_eq hsum

/-- Real-argument reflection symmetry of the logistic-normal integral:
$\varphi(-x, t) = 1 - \varphi(x, t)$. -/
theorem logisticNormalIntegralReal_neg {t : ℝ} (ht : 0 < t) (x : ℝ) :
    logisticNormalIntegralReal (-x) t = 1 - logisticNormalIntegralReal x t := by
  apply Complex.ofReal_injective
  have h := logisticNormalIntegral_neg ht (x : ℂ)
  have harg : -(x : ℂ) = ((-x : ℝ) : ℂ) := by push_cast; rfl
  rw [harg, logisticNormalIntegral_ofReal (-x) ht, logisticNormalIntegral_ofReal x ht] at h
  push_cast at h ⊢
  exact h

/-- Exact evaluation at $z = t$ (Proposition 2.1, $k = 1$, `\label{prop:2}`):
$\varphi(t, t) = \frac{1}{2} e^{-\frac{1}{2}t}$. -/
theorem logisticNormalIntegral_one_mul {t : ℝ} (ht : 0 < t) :
    logisticNormalIntegral (t : ℂ) t = (1 / 2 : ℂ) * Complex.exp (-(1 / 2 : ℂ) * t) := by
  have hrec := logisticNormalIntegral_rec ht 0
  rw [zero_add, logisticNormalIntegral_zero ht] at hrec
  have harg : -(0 : ℂ) - (1 / 2 : ℂ) * t = -(1 / 2 : ℂ) * t := by ring
  rw [hrec, harg]
  ring

/-- Real-argument evaluation at $x = t$ (Proposition 2.1, $k = 1$, `\label{prop:2}`):
$\varphi(t, t) = \frac{1}{2} e^{-\frac{1}{2}t}$. -/
theorem logisticNormalIntegralReal_one_mul {t : ℝ} (ht : 0 < t) :
    logisticNormalIntegralReal t t = (1 / 2) * Real.exp (-(1 / 2) * t) := by
  apply Complex.ofReal_injective
  have h := logisticNormalIntegral_one_mul ht
  rw [logisticNormalIntegral_ofReal t ht] at h
  push_cast at h ⊢
  exact h

/-- Repaired exact grid evaluation of $\varphi(kt, t)$ for $k \ge 2$
(Proposition 2.1, `\label{prop:2}`):
$$\varphi(kt, t) = e^{-\frac{1}{2}k^2 t} \sum_{j=0}^{k-2} (-1)^j
e^{\frac{1}{2}(j - k + 1)^2 t} + \frac{1}{2}(-1)^{k-1} e^{-\frac{1}{2}k^2 t}.$$ -/
theorem logisticNormalIntegral_grid {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 2 ≤ k) :
    logisticNormalIntegral ((k : ℂ) * t) t =
      Complex.exp (-(1 / 2 : ℂ) * (k : ℂ) ^ 2 * t) *
        (∑ j ∈ Finset.range (k - 1),
          (-1 : ℂ) ^ j * Complex.exp ((1 / 2 : ℂ) * ((j : ℂ) - k + 1) ^ 2 * t)) +
        (1 / 2 : ℂ) * (-1 : ℂ) ^ (k - 1) * Complex.exp (-(1 / 2 : ℂ) * (k : ℂ) ^ 2 * t) := by
  have hk1 : 1 ≤ k := by omega
  have hkm : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
  have harg : (k : ℂ) * t - (1 / 2 : ℂ) * t = (((k - 1 : ℕ) : ℂ) + 1 / 2) * t := by
    rw [hkm]; ring
  rw [logisticNormalIntegral_eq_coshGaussianIntegral ht ((k : ℂ) * t), harg,
    coshGaussianIntegral_grid ht (k - 1)]
  set P := Complex.exp (-(1 / 2 : ℂ) * ((k : ℂ) * t) + (1 / 8 : ℂ) * t)
  set Q := Complex.exp (-(1 / 2 : ℂ) * (((k - 1 : ℕ) : ℂ) + 1 / 4) * t)
  have hE : P * Q = Complex.exp ((-(k : ℂ) + 1 / 2) * t) := by
    simp only [P, Q]
    rw [← Complex.exp_add, hkm]
    congr 1
    ring
  have hsplit : ∀ s l : ℂ, (1 / 2 : ℂ) * P * (2 * Q * (s + l)) = (P * Q) * s + (P * Q) * l :=
    fun s l ↦ by ring
  rw [hsplit, hE]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ∀ a b c : ℂ, a * (b * c) = b * (a * c) := fun _ _ _ ↦ by ring
    conv_lhs => rw [h1, ← Complex.exp_add]
    conv_rhs => rw [h1, ← Complex.exp_add]
    congr 2
    rw [hkm]
    ring
  · have h2 : ∀ a b c d : ℂ, a * (b * c * d) = b * c * (a * d) := fun _ _ _ _ ↦ by ring
    rw [h2, ← Complex.exp_add]
    congr 2
    rw [hkm]
    ring

/-- Real-argument repaired exact grid evaluation of $\varphi(kt, t)$ for $k \ge 2$
(Proposition 2.1, `\label{prop:2}`). -/
theorem logisticNormalIntegralReal_grid {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 2 ≤ k) :
    logisticNormalIntegralReal ((k : ℝ) * t) t =
      Real.exp (-(1 / 2) * (k : ℝ) ^ 2 * t) *
        (∑ j ∈ Finset.range (k - 1),
          (-1 : ℝ) ^ j * Real.exp ((1 / 2) * ((j : ℝ) - k + 1) ^ 2 * t)) +
        (1 / 2) * (-1 : ℝ) ^ (k - 1) * Real.exp (-(1 / 2) * (k : ℝ) ^ 2 * t) := by
  apply Complex.ofReal_injective
  have h := logisticNormalIntegral_grid ht hk
  have harg : ((k : ℂ) * t) = (((k : ℝ) * t : ℝ) : ℂ) := by push_cast; rfl
  rw [harg, logisticNormalIntegral_ofReal _ ht] at h
  push_cast at h ⊢
  exact h

/-- Reflection identity on negative integer grid points (Proposition 2.1):
$\varphi(-kt, t) = 1 - \varphi(kt, t)$. -/
theorem logisticNormalIntegral_neg_grid {t : ℝ} (ht : 0 < t) (k : ℕ) :
    logisticNormalIntegral (-((k : ℂ) * t)) t = 1 - logisticNormalIntegral ((k : ℂ) * t) t :=
  logisticNormalIntegral_neg ht ((k : ℂ) * t)

/-- Evenness of $g$ on negative half-integer grid points:
$g(-(k + \frac{1}{2})t, t) = g((k + \frac{1}{2})t, t)$. -/
theorem coshGaussianIntegral_neg_half_grid (t : ℝ) (k : ℕ) :
    coshGaussianIntegral (-(((k : ℂ) + 1 / 2) * t)) t =
      coshGaussianIntegral (((k : ℂ) + 1 / 2) * t) t :=
  coshGaussianIntegral_neg (((k : ℂ) + 1 / 2) * t) t

end Papers.arxiv_2607_07889
