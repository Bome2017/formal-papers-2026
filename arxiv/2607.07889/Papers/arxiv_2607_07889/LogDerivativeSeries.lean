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

public import «Papers».arxiv_2607_07889.Derivatives
import TauCeti.Analysis.Contour.Argument.Rectangle.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Bilateral Theta Series Derivatives and Zero Structure

This module formalizes the series definitions, termwise $z$-differentiation, and
fundamental-rectangle zero structure needed for Proposition 4.2 (`\label{prop:g1Poisson}`,
`\label{g1Poisson}`, `\label{R2def}`) and `\label{PoissonTheta2a}` of Pirjol
(`arXiv:2607.07889v2`, `paperR1.tex`): the bilateral $q_1$- and $q$-series $S_1(z, t)$,
$S_2(z, t)$ (Eqs. (30)–(31)), their termwise $z$-derivatives $S'_1(z, t)$, $S'_2(z, t)$, the
first-argument derivative $\vartheta'_2(w; \tau)$, the logarithmic derivative series $R_2(z, t)$
(`\label{R2def}`, Eq. (33)), and the quasi-periodicity and unique simple zero of
$z \mapsto \vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$ on the fundamental period rectangle.

## Main declarations

- `Papers.«arxiv-2607.07889».theta2SeriesS1` and
  `Papers.«arxiv-2607.07889».theta2SeriesS2`: Bilateral $q_1$- and $q$-series $S_1(z, t)$ and
  $S_2(z, t)$ following `\label{PoissonTheta2a}` (Eq. (29), Eqs. (30)–(31), lines 560–572).
- `Papers.«arxiv-2607.07889».theta2SeriesS1Deriv` and
  `Papers.«arxiv-2607.07889».theta2SeriesS2Deriv`: Termwise $z$-derivatives $S'_1(z, t)$ and
  $S'_2(z, t)$ (lines 575–579).
- `Papers.«arxiv-2607.07889».jacobiTheta2Deriv` and
  `Papers.«arxiv-2607.07889».theta2LogDerivR2`: Complex derivative $\vartheta'_2(w; \tau)$ and
  logarithmic derivative $R_2(z, t)$ (`\label{R2def}`, Eq. (33), lines 593–596).
- `Papers.«arxiv-2607.07889».hasDerivAt_theta2SeriesS1`,
  `Papers.«arxiv-2607.07889».hasDerivAt_theta2SeriesS2`, and
  `Papers.«arxiv-2607.07889».hasDerivAt_jacobiTheta2_left`: Termwise complex differentiability.
- `Papers.«arxiv-2607.07889».theta2HalfImag_unique_simple_zero`: Uniqueness and simplicity of the
  zero $z = i\pi$ of $\vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$ in the fundamental rectangle.

## Source correspondence

- `paperR1.tex`, Section 4 (`\label{PoissonTheta2a}`,
  `\label{prop:g1Poisson}`, `\label{g1Poisson}`, `\label{R2def}`, Proposition 4.2,
  Eqs. (29)–(33), lines 556–623).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_07889

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Bilateral Series $S_1, S_2$, Derivatives, and $R_2(z, t)$ (Eqs. (29)–(33)) -/

/-- First bilateral $q_1$-series $S_1(z, t)$ in `\label{PoissonTheta2a}` (Eq. (29)) and
Proposition 4.2 (`\label{prop:g1Poisson}`, `\label{g1Poisson}`; Eq. (30), lines 568–569,
with $q_1 = e^{-2\pi^2/t}$). -/
def theta2SeriesS1 (z : ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n *
    Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * z) *
    (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
      (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))))

/-- Second bilateral $q$-series $S_2(z, t)$ in `\label{PoissonTheta2a}` (Eq. (29)) and
Proposition 4.2 (`\label{prop:g1Poisson}`, `\label{g1Poisson}`; Eq. (31), lines 570–571,
with $q = e^{-t/2}$). -/
def theta2SeriesS2 (z : ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℤ, Complex.exp ((n : ℂ) * z) *
    (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
      (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ)))))

/-- Termwise $z$-derivative $S'_1(z, t)$ of `theta2SeriesS1` (`paperR1.tex`, lines 575–579). -/
def theta2SeriesS1Deriv (z : ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n *
    (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2)) *
    Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * z) *
    (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
      (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))))

/-- Termwise $z$-derivative $S'_2(z, t)$ of `theta2SeriesS2` (`paperR1.tex`, lines 575–579). -/
def theta2SeriesS2Deriv (z : ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℤ, (n : ℂ) * Complex.exp ((n : ℂ) * z) *
    (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
      (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ)))))

/-- First-argument complex derivative $\vartheta'_2(w; \tau)$ of `jacobiTheta2`. -/
def jacobiTheta2Deriv (w τ : ℂ) : ℂ :=
  Complex.exp (Real.pi * I * τ / 4 + I * w) *
    (I * jacobiTheta₂ (w / Real.pi + τ / 2) τ +
      (1 / Real.pi) * jacobiTheta₂' (w / Real.pi + τ / 2) τ)

/-- Logarithmic derivative $R_2(z, t)$ of $\vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$
(`\label{R2def}`, Eq. (33), lines 593–596, Whittaker–Watson p. 489 Problem 15):
$$R_2(z, t) = \frac{1}{2}\tanh\left(\frac{z}{2}\right) +
\sinh z \sum_{k=1}^\infty \frac{1}{\cosh(k t) + \cosh z}.$$ -/
def theta2LogDerivR2 (z : ℂ) (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) * Complex.tanh (z / 2) +
    Complex.sinh z * ∑' k : ℕ,
      (Complex.cosh (((k + 1 : ℕ) : ℂ) * t) + Complex.cosh z)⁻¹

private lemma summable_int_exp_neg_mul_sq_add_mul_abs {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable (fun n : ℤ ↦ Real.exp (-a * (n : ℝ) ^ 2 + b * |(n : ℝ)|)) := by
  have hnat : ∀ c : ℝ, Summable (fun k : ℕ ↦ Real.exp (-a * (k : ℝ) ^ 2 + c * (k : ℝ))) := by
    intro c
    let C : ℝ := Real.exp ((c + a) ^ 2 / (4 * a))
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).mul_left C)
    rw [← Real.exp_nat_mul]; dsimp only [C]; rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul : (2 * a * (k : ℝ) - (c + a)) ^ 2 / (4 * a) =
        a * (k : ℝ) ^ 2 - (c + a) * (k : ℝ) + (c + a) ^ 2 / (4 * a) := by
      field_simp [ha.ne']; ring
    have hnonneg : 0 ≤ (2 * a * (k : ℝ) - (c + a)) ^ 2 / (4 * a) := by positivity
    linarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨(hnat b).congr fun k ↦ ?_, (hnat b).congr fun k ↦ ?_⟩
  · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  · simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]

private lemma norm_one_sub_cexp_neg_ge {c : ℝ} (hc : 0 < c) (n : ℤ) :
    1 - Real.exp (-c) ≤ ‖(1 : ℂ) - Complex.exp (-(c : ℂ) * (2 * (n : ℂ) - 1))‖ := by
  have hnorm_exp : ‖Complex.exp (-(c : ℂ) * (2 * (n : ℂ) - 1))‖ =
      Real.exp (-c * (2 * (n : ℝ) - 1)) := by
    have hcast : -(c : ℂ) * (2 * (n : ℂ) - 1) = ((-c * (2 * (n : ℝ) - 1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_exp, Complex.ofReal_re]
  rcases le_or_gt (1 : ℤ) n with hn | hn
  · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : Real.exp (-c * (2 * (n : ℝ) - 1)) ≤ Real.exp (-c) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp (-(c : ℂ) * (2 * (n : ℂ) - 1)))
    rw [norm_one, hnorm_exp] at htri; linarith
  · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
    have hge : Real.exp c ≤ Real.exp (-c * (2 * (n : ℝ) - 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have htri := norm_sub_norm_le (Complex.exp (-(c : ℂ) * (2 * (n : ℂ) - 1))) (1 : ℂ)
    rw [norm_sub_rev, norm_one, hnorm_exp] at htri
    have hexp_sum : 2 ≤ Real.exp c + Real.exp (-c) := by
      linarith [Real.add_one_le_exp c, Real.add_one_le_exp (-c)]
    linarith

private lemma norm_theta2S2_coeff_le {c : ℝ} (hc : 0 < c) (n : ℤ) :
    ‖Complex.exp (-(c : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
      (1 + Complex.exp (-(c : ℂ) * (2 * (n : ℂ))))‖ ≤ Real.exp (-c * (n : ℝ) ^ 2) := by
  have hnum : ‖Complex.exp (-(c : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ)))‖ =
      Real.exp (-c * ((n : ℝ) ^ 2 + (n : ℝ))) := by
    have hcast : -(c : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ)) =
        ((-c * ((n : ℝ) ^ 2 + (n : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_exp, Complex.ofReal_re]
  have hden_ge : 1 + Real.exp (-c * (2 * (n : ℝ))) ≤
      ‖(1 : ℂ) + Complex.exp (-(c : ℂ) * (2 * (n : ℂ)))‖ := by
    have hre : ((1 : ℂ) + Complex.exp (-(c : ℂ) * (2 * (n : ℂ)))).re =
        1 + Real.exp (-c * (2 * (n : ℝ))) := by
      have hcast : -(c : ℂ) * (2 * (n : ℂ)) = ((-c * (2 * (n : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.add_re, Complex.one_re, Complex.exp_re, Complex.ofReal_re,
        Complex.ofReal_im, Real.cos_zero, mul_one]
    rw [← hre]; exact Complex.re_le_norm _
  rw [norm_div, hnum]
  rcases le_or_gt (0 : ℤ) n with hn | hn
  · have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 1 ≤ ‖(1 : ℂ) + Complex.exp (-(c : ℂ) * (2 * (n : ℂ)))‖ := by
      linarith [Real.exp_pos (-c * (2 * (n : ℝ)))]
    exact (div_le_self (Real.exp_pos _).le h1).trans (Real.exp_le_exp.mpr (by nlinarith))
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hge2 : Real.exp (-c * (2 * (n : ℝ))) ≤
        ‖(1 : ℂ) + Complex.exp (-(c : ℂ) * (2 * (n : ℂ)))‖ := by linarith
    calc Real.exp (-c * ((n : ℝ) ^ 2 + (n : ℝ))) /
          ‖(1 : ℂ) + Complex.exp (-(c : ℂ) * (2 * (n : ℂ)))‖
        ≤ Real.exp (-c * ((n : ℝ) ^ 2 + (n : ℝ))) / Real.exp (-c * (2 * (n : ℝ))) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hge2
      _ = Real.exp (-c * ((n : ℝ) ^ 2 - (n : ℝ))) := by rw [← Real.exp_sub]; congr 1; ring
      _ ≤ Real.exp (-c * (n : ℝ) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)

/-- Termwise $z$-differentiation of `theta2SeriesS1` for $t > 0$. -/
theorem hasDerivAt_theta2SeriesS1 {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun w ↦ theta2SeriesS1 w t) (theta2SeriesS1Deriv z t) z := by
  let c : ℝ := 2 * Real.pi ^ 2 / t
  have hc : 0 < c := by positivity
  let M : ℝ := (2 * Real.pi / t) * (1 - Real.exp (-c))⁻¹ * Real.exp (c / 4) *
    Real.exp (Real.pi / t * (|z.im| + 1))
  let b : ℝ := 2 * Real.pi / t * (|z.im| + 1) + 1
  let u : ℤ → ℝ := fun n ↦ M * Real.exp (-c * (n : ℝ) ^ 2 + b * |(n : ℝ)|)
  have hu : Summable u := (summable_int_exp_neg_mul_sq_add_mul_abs hc b).mul_left M
  have hterm_deriv : ∀ (n : ℤ) (w : ℂ),
      HasDerivAt
        (fun x : ℂ ↦ (-1 : ℂ) ^ n *
          Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * x) *
          (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
            (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1)))))
        ((-1 : ℂ) ^ n * (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2)) *
          Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * w) *
          (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
            (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))))) w := by
    intro n w
    have hlin : HasDerivAt
        (fun x : ℂ ↦ -2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * x)
        (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2)) w := by
      simpa using (hasDerivAt_id w).const_mul (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2))
    convert ((hlin.cexp.const_mul ((-1 : ℂ) ^ n)).mul_const _) using 1; ring
  have hpref : ∀ n : ℤ,
      ‖-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2)‖ =
        (2 * Real.pi / t) * |(n : ℝ) - 1 / 2| := by
    intro n
    have hcast : -2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) =
        (((-2 * Real.pi / t * ((n : ℝ) - 1 / 2) : ℝ) : ℂ)) * I := by push_cast; ring
    have hneg : -2 * Real.pi / t < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) ht
    have habs : |-2 * Real.pi / t| = 2 * Real.pi / t := by rw [abs_of_neg hneg]; ring
    rw [hcast, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, habs]
  have hbound : ∀ (n : ℤ) (w : ℂ), w ∈ Metric.ball z 1 →
      ‖(-1 : ℂ) ^ n * (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2)) *
        Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * w) *
        (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
          (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))))‖ ≤ u n := by
    intro n w hw
    have hw_im : |w.im| ≤ |z.im| + 1 := by
      have h1 := Complex.abs_im_le_norm (w - z)
      rw [Complex.sub_im] at h1
      have h2 := abs_add_le (w.im - z.im) z.im; rw [sub_add_cancel] at h2
      linarith [mem_ball_iff_norm.mp hw]
    rw [norm_mul, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      hpref, Complex.norm_exp, norm_div, Complex.norm_exp]
    have hden := norm_one_sub_cexp_neg_ge hc n
    have hden_pos : 0 < 1 - Real.exp (-c) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
    have hre_exp : (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * w).re =
        2 * Real.pi / t * ((n : ℝ) - 1 / 2) * w.im := by
      have hcast : (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * w) =
          I * (((-2 * Real.pi / t * ((n : ℝ) - 1 / 2) : ℝ) : ℂ) * w) := by push_cast; ring
      rw [hcast, Complex.I_mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]; ring
    have hre_num : (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)).re =
        -c * ((n : ℝ) ^ 2 - 1 / 4) := by
      have hcast : -(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4) =
          ((-c * ((n : ℝ) ^ 2 - 1 / 4) : ℝ) : ℂ) := by dsimp only [c]; push_cast; ring
      rw [hcast, Complex.ofReal_re]
    have hnh : |(n : ℝ) - 1 / 2| ≤ |(n : ℝ)| + 1 / 2 := by
      have := abs_sub (n : ℝ) (1 / 2); norm_num at this; linarith
    have hn_half : |(n : ℝ) - 1 / 2| ≤ Real.exp |(n : ℝ)| := by
      linarith [Real.add_one_le_exp |(n : ℝ)|]
    have hexp_im : Real.exp (2 * Real.pi / t * ((n : ℝ) - 1 / 2) * w.im) ≤
        Real.exp (Real.pi / t * (|z.im| + 1) + 2 * Real.pi / t * (|z.im| + 1) * |(n : ℝ)|) := by
      apply Real.exp_le_exp.mpr
      have hprod : |((n : ℝ) - 1 / 2) * w.im| ≤ (|(n : ℝ)| + 1 / 2) * (|z.im| + 1) := by
        rw [abs_mul]; exact mul_le_mul hnh hw_im (abs_nonneg _) (by positivity)
      have hle2 : ((n : ℝ) - 1 / 2) * w.im ≤ (|(n : ℝ)| + 1 / 2) * (|z.im| + 1) :=
        (le_abs_self _).trans hprod
      calc 2 * Real.pi / t * ((n : ℝ) - 1 / 2) * w.im
          = (2 * Real.pi / t) * (((n : ℝ) - 1 / 2) * w.im) := by ring
        _ ≤ (2 * Real.pi / t) * ((|(n : ℝ)| + 1 / 2) * (|z.im| + 1)) :=
            mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = _ := by ring
    have hden_eq : ‖(1 : ℂ) - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))‖ =
        ‖(1 : ℂ) - Complex.exp (-(c : ℂ) * (2 * (n : ℂ) - 1))‖ := by
      dsimp only [c]; push_cast; rfl
    rw [hre_exp, hre_num, hden_eq]
    calc 2 * Real.pi / t * |(n : ℝ) - 1 / 2| *
          Real.exp (2 * Real.pi / t * ((n : ℝ) - 1 / 2) * w.im) *
          (Real.exp (-c * ((n : ℝ) ^ 2 - 1 / 4)) /
            ‖(1 : ℂ) - Complex.exp (-(c : ℂ) * (2 * (n : ℂ) - 1))‖)
        ≤ (2 * Real.pi / t) * Real.exp |(n : ℝ)| *
            Real.exp (Real.pi / t * (|z.im| + 1) + 2 * Real.pi / t * (|z.im| + 1) * |(n : ℝ)|) *
            (Real.exp (-c * ((n : ℝ) ^ 2 - 1 / 4)) / (1 - Real.exp (-c))) := by
          have h1' : (2 * Real.pi / t) * |(n : ℝ) - 1 / 2| ≤
              (2 * Real.pi / t) * Real.exp |(n : ℝ)| :=
            mul_le_mul_of_nonneg_left hn_half (by positivity)
          have h2' : (2 * Real.pi / t) * |(n : ℝ) - 1 / 2| *
              Real.exp (2 * Real.pi / t * ((n : ℝ) - 1 / 2) * w.im) ≤
              (2 * Real.pi / t) * Real.exp |(n : ℝ)| *
                Real.exp (Real.pi / t * (|z.im| + 1) +
                  2 * Real.pi / t * (|z.im| + 1) * |(n : ℝ)|) :=
            mul_le_mul h1' hexp_im (Real.exp_pos _).le (by positivity)
          have h3' : Real.exp (-c * ((n : ℝ) ^ 2 - 1 / 4)) /
              ‖(1 : ℂ) - Complex.exp (-(c : ℂ) * (2 * (n : ℂ) - 1))‖ ≤
              Real.exp (-c * ((n : ℝ) ^ 2 - 1 / 4)) / (1 - Real.exp (-c)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden
          exact mul_le_mul h2' h3'
            (div_nonneg (Real.exp_pos _).le (norm_nonneg _)) (by positivity)
      _ = u n := by
          dsimp only [u, M, b]
          have hdiv : Real.exp (-c * ((n : ℝ) ^ 2 - 1 / 4)) / (1 - Real.exp (-c)) =
              Real.exp (-c * ((n : ℝ) ^ 2 - 1 / 4)) * (1 - Real.exp (-c))⁻¹ :=
            div_eq_mul_inv _ _
          have harg : |(n : ℝ)| +
              (Real.pi / t * (|z.im| + 1) + 2 * Real.pi / t * (|z.im| + 1) * |(n : ℝ)|) +
              -c * ((n : ℝ) ^ 2 - 1 / 4) =
              c / 4 + Real.pi / t * (|z.im| + 1) +
                (-c * (n : ℝ) ^ 2 + (2 * Real.pi / t * (|z.im| + 1) + 1) * |(n : ℝ)|) := by
            ring
          calc (2 * Real.pi / t) * Real.exp |(n : ℝ)| *
                Real.exp (Real.pi / t * (|z.im| + 1) +
                  2 * Real.pi / t * (|z.im| + 1) * |(n : ℝ)|) *
                (Real.exp (-c * ((n : ℝ) ^ 2 - 1 / 4)) / (1 - Real.exp (-c)))
              = (2 * Real.pi / t) * (1 - Real.exp (-c))⁻¹ *
                  (Real.exp |(n : ℝ)| *
                    Real.exp (Real.pi / t * (|z.im| + 1) +
                      2 * Real.pi / t * (|z.im| + 1) * |(n : ℝ)|) *
                    Real.exp (-c * ((n : ℝ) ^ 2 - 1 / 4))) := by
                rw [hdiv]; ring
            _ = (2 * Real.pi / t) * (1 - Real.exp (-c))⁻¹ *
                  Real.exp (|(n : ℝ)| +
                    (Real.pi / t * (|z.im| + 1) + 2 * Real.pi / t * (|z.im| + 1) * |(n : ℝ)|) +
                    -c * ((n : ℝ) ^ 2 - 1 / 4)) := by
                rw [← Real.exp_add, ← Real.exp_add]
            _ = _ := by
                rw [harg, Real.exp_add, Real.exp_add]; ring
  have hsum0 : Summable (fun n : ℤ ↦ (-1 : ℂ) ^ n *
      Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * z) *
      (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
        (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))))) := by
    refine Summable.of_norm_bounded (hu.mul_left (t / Real.pi)) fun n ↦ ?_
    have hb := hbound n z (Metric.mem_ball_self zero_lt_one)
    have hnh : (1 / 2 : ℝ) ≤ |(n : ℝ) - 1 / 2| := by
      have h2n : (1 : ℤ) ≤ |2 * n - 1| := by
        rcases le_or_gt 1 n with h | h
        · rw [abs_of_nonneg (by omega)]; omega
        · rw [abs_of_neg (by omega)]; omega
      have h2n' : (1 : ℝ) ≤ |(2 * (n : ℝ) - 1)| := by exact_mod_cast h2n
      have habs : |(2 * (n : ℝ) - 1)| = 2 * |(n : ℝ) - 1 / 2| := by
        have : 2 * (n : ℝ) - 1 = 2 * ((n : ℝ) - 1 / 2) := by ring
        rw [this, abs_mul, abs_of_pos two_pos]
      linarith
    have hge : Real.pi / t ≤ ‖-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2)‖ := by
      rw [hpref]
      have h2pi : 2 * Real.pi / t = 2 * (Real.pi / t) := by ring
      rw [h2pi]; nlinarith [show 0 < Real.pi / t by positivity]
    have hnorm_lhs :
        ‖(-1 : ℂ) ^ n * (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2)) *
          Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * z) *
          (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
            (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))))‖ =
        ‖-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2)‖ *
          ‖(-1 : ℂ) ^ n * Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * z) *
            (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
              (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))))‖ := by
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]; ring
    rw [hnorm_lhs] at hb
    calc ‖(-1 : ℂ) ^ n * Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * z) *
          (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
            (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))))‖
        = (t / Real.pi) * ((Real.pi / t) *
            ‖(-1 : ℂ) ^ n * Complex.exp (-2 * Real.pi * I / (t : ℂ) * ((n : ℂ) - 1 / 2) * z) *
              (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((n : ℂ) ^ 2 - 1 / 4)) /
                (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (n : ℂ) - 1))))‖) := by
          field_simp [ht.ne', Real.pi_ne_zero]
      _ ≤ (t / Real.pi) * u n := by
          gcongr
          exact (mul_le_mul_of_nonneg_right hge (norm_nonneg _)).trans hb
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball z 1).isPreconnected (fun n w _ ↦ hterm_deriv n w) hbound
    (Metric.mem_ball_self zero_lt_one) hsum0 (Metric.mem_ball_self zero_lt_one)

/-- Termwise $z$-differentiation of `theta2SeriesS2` for $t > 0$. -/
theorem hasDerivAt_theta2SeriesS2 {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun w ↦ theta2SeriesS2 w t) (theta2SeriesS2Deriv z t) z := by
  let c : ℝ := t / 2
  have hc : 0 < c := by positivity
  let b : ℝ := |z.re| + 2
  let u : ℤ → ℝ := fun n ↦ Real.exp (-c * (n : ℝ) ^ 2 + b * |(n : ℝ)|)
  have hu : Summable u := summable_int_exp_neg_mul_sq_add_mul_abs hc b
  have hterm_deriv : ∀ (n : ℤ) (w : ℂ),
      HasDerivAt
        (fun x : ℂ ↦ Complex.exp ((n : ℂ) * x) *
          (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
            (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ))))))
        ((n : ℂ) * Complex.exp ((n : ℂ) * w) *
          (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
            (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ)))))) w := by
    intro n w
    have hlin : HasDerivAt (fun x : ℂ ↦ (n : ℂ) * x) (n : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (n : ℂ)
    convert (hlin.cexp.mul_const _) using 1; ring
  have hcoeff_le : ∀ n : ℤ,
      ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
        (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ))))‖ ≤
        Real.exp (-c * (n : ℝ) ^ 2) := by
    intro n
    have h := norm_theta2S2_coeff_le hc n
    have heq1 : -(c : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ)) =
        -(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ)) := by dsimp only [c]; push_cast; ring
    have heq2 : -(c : ℂ) * (2 * (n : ℂ)) = -(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ)) := by
      dsimp only [c]; push_cast; ring
    rwa [heq1, heq2] at h
  have hbound : ∀ (n : ℤ) (w : ℂ), w ∈ Metric.ball z 1 →
      ‖(n : ℂ) * Complex.exp ((n : ℂ) * w) *
        (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
          (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ)))))‖ ≤ u n := by
    intro n w hw
    have hw_re : |w.re| ≤ |z.re| + 1 := by
      have h1 := Complex.abs_re_le_norm (w - z)
      rw [Complex.sub_re] at h1
      have h2 := abs_add_le (w.re - z.re) z.re; rw [sub_add_cancel] at h2
      linarith [mem_ball_iff_norm.mp hw]
    rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_exp]
    have hre_exp : ((n : ℂ) * w).re = (n : ℝ) * w.re := by simp
    rw [hre_exp]
    have hn_exp : |(n : ℝ)| ≤ Real.exp |(n : ℝ)| := by linarith [Real.add_one_le_exp |(n : ℝ)|]
    have hexp_re : Real.exp ((n : ℝ) * w.re) ≤ Real.exp ((|z.re| + 1) * |(n : ℝ)|) := by
      apply Real.exp_le_exp.mpr
      have hprod : |(n : ℝ) * w.re| ≤ |(n : ℝ)| * (|z.re| + 1) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw_re (abs_nonneg _)
      linarith [le_abs_self ((n : ℝ) * w.re)]
    calc |(n : ℝ)| * Real.exp ((n : ℝ) * w.re) *
          ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
            (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ))))‖
        ≤ Real.exp |(n : ℝ)| * Real.exp ((|z.re| + 1) * |(n : ℝ)|) *
            Real.exp (-c * (n : ℝ) ^ 2) := by gcongr; exact hcoeff_le n
      _ = u n := by dsimp only [u, b]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsum0 : Summable (fun n : ℤ ↦ Complex.exp ((n : ℂ) * z) *
      (Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
        (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ)))))) := by
    refine Summable.of_norm_bounded hu fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [u]; norm_num
    · have hb := hbound n z (Metric.mem_ball_self zero_lt_one)
      have hn1 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
        rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hn
      rw [norm_mul, norm_mul] at hb
      rw [norm_mul]
      calc ‖Complex.exp ((n : ℂ) * z)‖ *
            ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
              (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ))))‖
          = 1 * (‖Complex.exp ((n : ℂ) * z)‖ *
              ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
                (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ))))‖) := (one_mul _).symm
        _ ≤ ‖(n : ℂ)‖ * (‖Complex.exp ((n : ℂ) * z)‖ *
              ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
                (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ))))‖) :=
            mul_le_mul_of_nonneg_right hn1 (by positivity)
        _ ≤ u n := by
            linarith [hb, show ‖(n : ℂ)‖ * (‖Complex.exp ((n : ℂ) * z)‖ *
              ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
                (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ))))‖) =
              ‖(n : ℂ)‖ * ‖Complex.exp ((n : ℂ) * z)‖ *
                ‖Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ))) /
                  (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (n : ℂ))))‖ by ring]
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball z 1).isPreconnected (fun n w _ ↦ hterm_deriv n w) hbound
    (Metric.mem_ball_self zero_lt_one) hsum0 (Metric.mem_ball_self zero_lt_one)

/-- Complex derivative of $\vartheta_2(w; \tau)$ with respect to its first argument for
$\mathrm{Im}(\tau) > 0$. -/
theorem hasDerivAt_jacobiTheta2_left (w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun u ↦ jacobiTheta2 u τ) (jacobiTheta2Deriv w τ) w := by
  have hexp : HasDerivAt (fun u : ℂ ↦ Complex.exp (Real.pi * I * τ / 4 + I * u))
      (Complex.exp (Real.pi * I * τ / 4 + I * w) * I) w := by
    have hlin : HasDerivAt (fun u : ℂ ↦ Real.pi * I * τ / 4 + I * u) I w := by
      simpa using ((hasDerivAt_id w).const_mul I).const_add (Real.pi * I * τ / 4)
    exact hlin.cexp
  have hth : HasDerivAt (fun u : ℂ ↦ jacobiTheta₂ (u / Real.pi + τ / 2) τ)
      (jacobiTheta₂' (w / Real.pi + τ / 2) τ * (1 / Real.pi)) w := by
    have hlin : HasDerivAt (fun u : ℂ ↦ u / Real.pi + τ / 2) (1 / Real.pi) w := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((hasDerivAt_id w).div_const (Real.pi : ℂ)).add_const (τ / 2)
    exact (hasDerivAt_jacobiTheta₂_fst (w / Real.pi + τ / 2) hτ).comp w hlin
  convert hexp.mul hth using 1
  · unfold jacobiTheta2; rfl
  · unfold jacobiTheta2Deriv; ring

/-! ### Quasi-Periodicity and Zero Structure of $\vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$ -/

/-- The scaled Jacobi theta function $z \mapsto \vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$. -/
def theta2HalfImag (t : ℝ) (z : ℂ) : ℂ :=
  jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi))

/-- Unapplied definitional equation for `theta2HalfImag`. -/
theorem theta2HalfImag_def (t : ℝ) :
    theta2HalfImag t = fun z ↦ jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) := rfl

/-- Pointwise evaluation of `theta2HalfImag`. -/
@[simp]
theorem theta2HalfImag_apply (t : ℝ) (z : ℂ) :
    theta2HalfImag t z = jacobiTheta2 (I * z / 2) (I * (t : ℂ) / (2 * Real.pi)) := rfl

private lemma tau_im_pos {t : ℝ} (ht : 0 < t) :
    0 < (I * (t : ℂ) / (2 * Real.pi)).im := by
  have hcast : I * (t : ℂ) / (2 * Real.pi) = ((t / (2 * Real.pi) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hcast, Complex.mul_I_im, Complex.ofReal_re]
  positivity

/-- Complex derivative of $z \mapsto \vartheta_2(\frac{i}{2}z; \frac{it}{2\pi})$ for $t > 0$. -/
theorem hasDerivAt_theta2HalfImag {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (theta2HalfImag t)
      ((I / 2) * jacobiTheta2Deriv (I * z / 2) (I * (t : ℂ) / (2 * Real.pi))) z := by
  have hlin : HasDerivAt (fun u : ℂ ↦ I * u / 2) (I / 2) z := by
    simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_id z).const_mul I).div_const (2 : ℂ)
  have hcomp := (hasDerivAt_jacobiTheta2_left (I * z / 2) (tau_im_pos ht)).comp z hlin
  convert hcomp using 1
  · ext u; simp [theta2HalfImag_apply, div_eq_mul_inv, mul_comm]
  · ring

/-- Imaginary quasi-periodicity of `theta2HalfImag` under $z \mapsto z + 2\pi i$. -/
theorem theta2HalfImag_add_two_pi_I (t : ℝ) (z : ℂ) :
    theta2HalfImag t (z + 2 * Real.pi * I) = -theta2HalfImag t z := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold theta2HalfImag jacobiTheta2
  have harg : (I * (z + 2 * Real.pi * I) / 2) / Real.pi +
      (I * (t : ℂ) / (2 * Real.pi)) / 2 + 1 =
      (I * z / 2) / Real.pi + (I * (t : ℂ) / (2 * Real.pi)) / 2 := by
    have hi2 : I * (2 * Real.pi * I) = -2 * Real.pi := by
      linear_combination 2 * Real.pi * Complex.I_sq
    calc (I * (z + 2 * Real.pi * I) / 2) / Real.pi + (I * (t : ℂ) / (2 * Real.pi)) / 2 + 1
        = (I * z + I * (2 * Real.pi * I)) / (2 * Real.pi) +
            (I * (t : ℂ) / (2 * Real.pi)) / 2 + 1 := by ring
      _ = (I * z - 2 * Real.pi) / (2 * Real.pi) +
            (I * (t : ℂ) / (2 * Real.pi)) / 2 + 1 := by rw [hi2]; ring
      _ = _ := by field_simp [hpi0]; ring
  rw [← jacobiTheta₂_add_left ((I * (z + 2 * Real.pi * I) / 2) / Real.pi +
    (I * (t : ℂ) / (2 * Real.pi)) / 2), harg]
  have hexp : Complex.exp (Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) / 4 +
      I * (I * (z + 2 * Real.pi * I) / 2)) =
      -Complex.exp (Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) / 4 + I * (I * z / 2)) := by
    have hi2 : I * (I * (2 * Real.pi * I)) = -2 * Real.pi * I := by
      linear_combination 2 * Real.pi * I * Complex.I_sq
    have hsplit : Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) / 4 +
        I * (I * (z + 2 * Real.pi * I) / 2) =
        (Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) / 4 + I * (I * z / 2)) - Real.pi * I := by
      calc _ = Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) / 4 +
              I * (I * z) / 2 + I * (I * (2 * Real.pi * I)) / 2 := by ring
        _ = Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) / 4 +
              I * (I * z) / 2 + (-2 * Real.pi * I) / 2 := by rw [hi2]
        _ = _ := by ring
    rw [hsplit, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  rw [hexp]; ring

/-- Real-shift quasi-periodicity of `theta2HalfImag` under $z \mapsto z + t$. -/
theorem theta2HalfImag_add_right (t : ℝ) (z : ℂ) :
    theta2HalfImag t (z + t) = Complex.exp ((1 / 2 : ℂ) * t + z) * theta2HalfImag t z := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold theta2HalfImag jacobiTheta2
  have harg : (I * (z + t) / 2) / Real.pi + (I * (t : ℂ) / (2 * Real.pi)) / 2 =
      ((I * z / 2) / Real.pi + (I * (t : ℂ) / (2 * Real.pi)) / 2) +
        (I * (t : ℂ) / (2 * Real.pi)) := by field_simp [hpi0]; ring
  rw [harg, jacobiTheta₂_add_left', ← mul_assoc, ← Complex.exp_add,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hi2_t : Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) = -(1 / 2 : ℂ) * t := by
    have : Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) = (t : ℂ) / 2 * I ^ 2 := by
      field_simp [hpi0]
    rw [this, Complex.I_sq]; ring
  have hi2_z : I * (I * z) = -z := by linear_combination z * Complex.I_sq
  have hi2_zt : I * (I * (z + t)) = -(z + t) := by linear_combination (z + t) * Complex.I_sq
  calc (Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) / 4 + I * (I * (z + t) / 2)) +
        (-Real.pi * I * (I * (t : ℂ) / (2 * Real.pi) +
          2 * ((I * z / 2) / Real.pi + I * (t : ℂ) / (2 * Real.pi) / 2)))
      = -2 * (Real.pi * I * (I * (t : ℂ) / (2 * Real.pi))) -
          I * (I * z) + Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) / 4 +
          I * (I * (z + t)) / 2 := by
        field_simp [hpi0]; ring
    _ = -2 * (-(1 / 2 : ℂ) * t) - (-z) +
          (-(1 / 2 : ℂ) * t) / 4 + (-(z + t)) / 2 := by
        rw [hi2_t, hi2_z, hi2_zt]
    _ = ((1 / 2 : ℂ) * t + z) +
          (Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) / 4 + I * (I * z) / 2) := by
        rw [hi2_t, hi2_z]; ring
    _ = _ := by ring

/-- Evenness of `theta2HalfImag` in $z$. -/
theorem theta2HalfImag_neg (t : ℝ) (z : ℂ) :
    theta2HalfImag t (-z) = theta2HalfImag t z := by
  unfold theta2HalfImag
  have : I * -z / 2 = -(I * z / 2) := by ring
  rw [this, jacobiTheta2_neg_left]

/-- Imaginary periodicity of the logarithmic derivative of `theta2HalfImag`. -/
theorem logDeriv_theta2HalfImag_add_two_pi_I {t : ℝ} (ht : 0 < t) (z : ℂ) :
    logDeriv (theta2HalfImag t) (z + 2 * Real.pi * I) = logDeriv (theta2HalfImag t) z := by
  have h1 : HasDerivAt (fun w ↦ theta2HalfImag t (w + 2 * Real.pi * I))
      ((I / 2) * jacobiTheta2Deriv (I * (z + 2 * Real.pi * I) / 2)
        (I * (t : ℂ) / (2 * Real.pi))) z := by
    simpa [Function.comp_def] using
      (hasDerivAt_theta2HalfImag ht (z + 2 * Real.pi * I)).comp z
        ((hasDerivAt_id z).add_const (2 * Real.pi * I))
  have hfun : (fun w ↦ theta2HalfImag t (w + 2 * Real.pi * I)) =
      fun w ↦ -theta2HalfImag t w := funext (theta2HalfImag_add_two_pi_I t)
  rw [hfun] at h1
  have hder : deriv (theta2HalfImag t) (z + 2 * Real.pi * I) = -deriv (theta2HalfImag t) z := by
    rw [(hasDerivAt_theta2HalfImag ht (z + 2 * Real.pi * I)).deriv,
      (hasDerivAt_theta2HalfImag ht z).deriv]
    exact h1.unique (hasDerivAt_theta2HalfImag ht z).neg
  simp only [logDeriv_apply, hder, theta2HalfImag_add_two_pi_I]; ring

/-- Real-shift quasi-periodicity of the logarithmic derivative of `theta2HalfImag`. -/
theorem logDeriv_theta2HalfImag_add_right {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : theta2HalfImag t z ≠ 0) :
    logDeriv (theta2HalfImag t) (z + t) = 1 + logDeriv (theta2HalfImag t) z := by
  have h1 : HasDerivAt (fun w ↦ theta2HalfImag t (w + t))
      ((I / 2) * jacobiTheta2Deriv (I * (z + t) / 2) (I * (t : ℂ) / (2 * Real.pi))) z := by
    simpa [Function.comp_def] using
      (hasDerivAt_theta2HalfImag ht (z + t)).comp z ((hasDerivAt_id z).add_const (t : ℂ))
  have hfun : (fun w ↦ theta2HalfImag t (w + t)) =
      fun w ↦ Complex.exp ((1 / 2 : ℂ) * t + w) * theta2HalfImag t w :=
    funext (theta2HalfImag_add_right t)
  rw [hfun] at h1
  have hexp_d : HasDerivAt (fun w : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * t + w))
      (Complex.exp ((1 / 2 : ℂ) * t + z)) z := by
    simpa using ((hasDerivAt_id z).const_add ((1 / 2 : ℂ) * t)).cexp
  have hder : deriv (theta2HalfImag t) (z + t) =
      Complex.exp ((1 / 2 : ℂ) * t + z) * (theta2HalfImag t z + deriv (theta2HalfImag t) z) := by
    have hu := h1.unique (hexp_d.mul (hasDerivAt_theta2HalfImag ht z))
    rw [← (hasDerivAt_theta2HalfImag ht (z + t)).deriv,
      ← (hasDerivAt_theta2HalfImag ht z).deriv] at hu
    linear_combination hu
  simp only [logDeriv_apply, hder, theta2HalfImag_add_right t z]
  have hexp0 : Complex.exp ((1 / 2 : ℂ) * t + z) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hexp0, hz]

/-- Vanishing of the logarithmic derivative of `theta2HalfImag` at $z = 0$. -/
theorem logDeriv_theta2HalfImag_zero {t : ℝ} (ht : 0 < t) :
    logDeriv (theta2HalfImag t) 0 = 0 := by
  have h1 : HasDerivAt (fun w ↦ theta2HalfImag t (-w))
      (-((I / 2) * jacobiTheta2Deriv (I * (0 : ℂ) / 2) (I * (t : ℂ) / (2 * Real.pi)))) 0 := by
    simpa [Function.comp_def, neg_zero] using
      (hasDerivAt_theta2HalfImag ht (-0)).comp (0 : ℂ) (hasDerivAt_id (0 : ℂ)).neg
  have hfun : (fun w ↦ theta2HalfImag t (-w)) = theta2HalfImag t := funext (theta2HalfImag_neg t)
  rw [hfun] at h1
  have hu := h1.unique (hasDerivAt_theta2HalfImag ht 0)
  have hd0 : deriv (theta2HalfImag t) 0 = 0 := by
    rw [(hasDerivAt_theta2HalfImag ht 0).deriv]
    have htwo : (2 : ℂ) * ((I / 2) * jacobiTheta2Deriv (I * 0 / 2)
        (I * (t : ℂ) / (2 * Real.pi))) = 0 := by linear_combination -hu
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  simp [logDeriv_apply, hd0]

/-- Nonvanishing of `theta2HalfImag` along the vertical line $\mathrm{Re}(z) = t/2$. -/
theorem theta2HalfImag_half_add_imag_ne_zero {t : ℝ} (ht : 0 < t) (y : ℝ) :
    theta2HalfImag t ((t : ℂ) / 2 + I * y) ≠ 0 := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let τ : ℂ := I * (t : ℂ) / (2 * Real.pi)
  have hi2_y : I * (I * y) = -(y : ℂ) := by linear_combination (y : ℂ) * Complex.I_sq
  have hrel : theta2HalfImag t ((t : ℂ) / 2 + I * y) =
      Complex.exp ((1 / 8 : ℂ) * t + I * y / 2) *
        jacobiTheta₂ (-((y : ℂ) / (2 * Real.pi))) τ := by
    unfold theta2HalfImag jacobiTheta2
    dsimp only [τ]
    have harg : (I * ((t : ℂ) / 2 + I * y) / 2) / Real.pi +
        (I * (t : ℂ) / (2 * Real.pi)) / 2 =
        (-((y : ℂ) / (2 * Real.pi))) + (I * (t : ℂ) / (2 * Real.pi)) := by
      calc _ = (I * (t : ℂ) + I * (I * y) * 2) / (4 * Real.pi) +
              (I * (t : ℂ) / (2 * Real.pi)) / 2 := by field_simp [hpi0]; ring
        _ = (I * (t : ℂ) - (y : ℂ) * 2) / (4 * Real.pi) +
              (I * (t : ℂ) / (2 * Real.pi)) / 2 := by rw [hi2_y]; ring
        _ = _ := by field_simp [hpi0]; ring
    rw [harg, jacobiTheta₂_add_left', ← mul_assoc, ← Complex.exp_add]
    congr 2
    have hi2_t : Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) = -(1 / 2 : ℂ) * t := by
      have : Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) = (t : ℂ) / 2 * I ^ 2 := by
        field_simp [hpi0]
      rw [this, Complex.I_sq]; ring
    calc (Real.pi * I * (I * (t : ℂ) / (2 * Real.pi)) / 4 +
            I * (I * ((t : ℂ) / 2 + I * y) / 2)) +
          (-Real.pi * I * (I * (t : ℂ) / (2 * Real.pi) +
            2 * (-((y : ℂ) / (2 * Real.pi)))))
        = -(3 / 4 : ℂ) * (Real.pi * I * (I * (t : ℂ) / (2 * Real.pi))) +
            I * (I * (t : ℂ)) / 4 + I * (I * (I * y)) / 2 + I * (y : ℂ) := by
          field_simp [hpi0]; ring
      _ = -(3 / 4 : ℂ) * (-(1 / 2 : ℂ) * t) +
            (-(t : ℂ)) / 4 + I * (-(y : ℂ)) / 2 + I * (y : ℂ) := by
          have hi2_t' : I * (I * (t : ℂ)) = -(t : ℂ) := by linear_combination (t : ℂ) * Complex.I_sq
          rw [hi2_t, hi2_t', hi2_y]
      _ = (1 / 8 : ℂ) * t + I * y / 2 := by ring
  rw [hrel]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  rw [jacobiTheta₂_functional_equation]
  have htau_re : 0 < (-I * τ).re := by
    have hcast : -I * τ = ((t / (2 * Real.pi) : ℝ) : ℂ) := by
      dsimp only [τ]; push_cast; field_simp [hpi0]; ring_nf; simp [Complex.I_sq]
    rw [hcast, Complex.ofReal_re]; positivity
  have hcpow_ne : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    apply Complex.cpow_ne_zero_iff.mpr; left
    intro h0; rw [h0, Complex.zero_re] at htau_re; exact lt_irrefl 0 htau_re
  refine mul_ne_zero (mul_ne_zero (one_div_ne_zero hcpow_ne) (Complex.exp_ne_zero _)) ?_
  have htau' : -1 / τ = I * (2 * Real.pi / t) := by
    dsimp only [τ]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]
  have hz' : -((y : ℂ) / (2 * Real.pi)) / τ = I * (y : ℂ) / t := by
    dsimp only [τ]; field_simp [ht0, hpi0, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]
  rw [htau', hz', jacobiTheta₂]
  have hterm : ∀ n : ℤ,
      jacobiTheta₂_term n (I * (y : ℂ) / t) (I * (2 * Real.pi / t)) =
      ((Real.exp (-2 * Real.pi ^ 2 / t * (n : ℝ) ^ 2 -
        2 * Real.pi * y / t * (n : ℝ)) : ℝ) : ℂ) := by
    intro n
    unfold jacobiTheta₂_term
    rw [Complex.ofReal_exp]
    congr 1
    push_cast; field_simp [ht0]; ring_nf; simp [Complex.I_sq]; ring
  simp_rw [hterm]
  have hτ'_im : 0 < (I * (2 * Real.pi / t)).im := by
    have hcast : I * (2 * Real.pi / t) = ((2 * Real.pi / t : ℝ) : ℂ) * I := by push_cast; ring
    rw [hcast, Complex.mul_I_im, Complex.ofReal_re]; positivity
  have hsumm_c : Summable (fun n : ℤ ↦
      ((Real.exp (-2 * Real.pi ^ 2 / t * (n : ℝ) ^ 2 -
        2 * Real.pi * y / t * (n : ℝ)) : ℝ) : ℂ)) := by
    refine ((summable_jacobiTheta₂_term_iff (I * (y : ℂ) / t)
      (I * (2 * Real.pi / t))).mpr hτ'_im).congr fun n ↦ ?_
    exact hterm n
  have hsumm_r : Summable (fun n : ℤ ↦
      Real.exp (-2 * Real.pi ^ 2 / t * (n : ℝ) ^ 2 - 2 * Real.pi * y / t * (n : ℝ))) :=
    Complex.summable_ofReal.mp hsumm_c
  have htsum_pos : 0 < ∑' n : ℤ,
      Real.exp (-2 * Real.pi ^ 2 / t * (n : ℝ) ^ 2 - 2 * Real.pi * y / t * (n : ℝ)) :=
    hsumm_r.tsum_pos (fun k ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)
  intro hzero
  have hre := congrArg Complex.re hzero
  rw [← Complex.ofReal_tsum, Complex.ofReal_re, Complex.zero_re] at hre
  exact htsum_pos.ne' hre

/-- Nonvanishing of `theta2HalfImag` on the boundary of the fundamental rectangle
$[-t/2, t/2] \times [0, 2\pi]$. -/
theorem theta2HalfImag_ne_zero_on_frontier {t : ℝ} (ht : 0 < t) :
    ∀ z ∈ frontier (Rectangle (-(t : ℂ) / 2) ((t : ℂ) / 2 + 2 * Real.pi * I)),
      theta2HalfImag t z ≠ 0 := by
  let z₀ : ℂ := -(t : ℂ) / 2
  let w₀ : ℂ := (t : ℂ) / 2 + 2 * Real.pi * I
  intro z hz
  rw [← Complex.image_rectBoundary z₀ w₀] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  rcases le_or_gt s 1 with hs1 | hs1
  · rw [Complex.rectBoundary_of_mem_Icc_zero_one ⟨hs.1, hs1⟩]
    have hcast : (((z₀.re + s * (w₀.re - z₀.re) : ℝ) : ℂ) + (z₀.im : ℝ) * I) =
        ((z₀.re + s * (w₀.re - z₀.re) : ℝ) : ℂ) := by simp [z₀]
    rw [hcast]
    exact jacobiTheta2_imag_half_ne_zero ht _
  · rcases le_or_gt s 2 with hs2 | hs2
    · rw [Complex.rectBoundary_of_mem_Icc_one_two ⟨hs1.le, hs2⟩]
      have hcast : ((w₀.re : ℝ) : ℂ) + ((z₀.im + (s - 1) * (w₀.im - z₀.im) : ℝ) : ℂ) * I =
          (t : ℂ) / 2 + I * ((z₀.im + (s - 1) * (w₀.im - z₀.im) : ℝ) : ℂ) := by
        simp [w₀]; ring
      rw [hcast]
      exact theta2HalfImag_half_add_imag_ne_zero ht _
    · rcases le_or_gt s 3 with hs3 | hs3
      · rw [Complex.rectBoundary_of_mem_Icc_two_three ⟨hs2.le, hs3⟩]
        have hcast : ((w₀.re + (s - 2) * (z₀.re - w₀.re) : ℝ) : ℂ) + (w₀.im : ℝ) * I =
            ((w₀.re + (s - 2) * (z₀.re - w₀.re) : ℝ) : ℂ) + 2 * Real.pi * I := by
          simp [w₀]
        rw [hcast, theta2HalfImag_add_two_pi_I, neg_ne_zero]
        exact jacobiTheta2_imag_half_ne_zero ht _
      · rw [Complex.rectBoundary_of_mem_Icc_three_four ⟨hs3.le, hs.2⟩]
        have hcast : ((z₀.re : ℝ) : ℂ) + ((w₀.im + (s - 3) * (z₀.im - w₀.im) : ℝ) : ℂ) * I =
            -((t : ℂ) / 2 + I * ((-(w₀.im + (s - 3) * (z₀.im - w₀.im)) : ℝ) : ℂ)) := by
          simp [z₀]; ring
        rw [hcast, theta2HalfImag_neg]
        exact theta2HalfImag_half_add_imag_ne_zero ht _

/-- In the fundamental rectangle $[-t/2, t/2] \times [0, 2\pi]$, `theta2HalfImag t` has a unique
zero at $z = i\pi$, and this zero is simple. -/
theorem theta2HalfImag_unique_simple_zero {t : ℝ} (ht : 0 < t) :
    (∀ z ∈ Rectangle (-(t : ℂ) / 2) ((t : ℂ) / 2 + 2 * Real.pi * I),
      theta2HalfImag t z = 0 → z = I * Real.pi) ∧
    deriv (theta2HalfImag t) (I * Real.pi) ≠ 0 := by
  classical
  let z₀ : ℂ := -(t : ℂ) / 2
  let w₀ : ℂ := (t : ℂ) / 2 + 2 * Real.pi * I
  have hre : z₀.re ≤ w₀.re := by
    have hzre : z₀.re = -t / 2 := by simp [z₀]
    have hwre : w₀.re = t / 2 := by simp [w₀]
    linarith
  have him : z₀.im ≤ w₀.im := by
    have hzim : z₀.im = 0 := by simp [z₀]
    have hwim : w₀.im = 2 * Real.pi := by simp [w₀]
    rw [hzim, hwim]; positivity
  have hF_entire : Differentiable ℂ (theta2HalfImag t) := fun z ↦
    (hasDerivAt_theta2HalfImag ht z).differentiableAt
  have hF_ana : AnalyticOnNhd ℂ (theta2HalfImag t) univ := fun z _ ↦ hF_entire.analyticAt z
  have hF0_ne : theta2HalfImag t 0 ≠ 0 := jacobiTheta2_imag_half_ne_zero ht 0
  have hF_ipi : theta2HalfImag t (I * Real.pi) = 0 := by
    rw [theta2HalfImag_apply]
    have h0 := jacobiTheta2_eq_zero_of_grid ht 1 0
    convert h0 using 2
    push_cast; ring
  have hfr := theta2HalfImag_ne_zero_on_frontier ht
  have hlog_cont : ContinuousOn (logDeriv (theta2HalfImag t)) (frontier (Rectangle z₀ w₀)) :=
    ContinuousOn.div (hF_entire.contDiff.continuous_deriv le_rfl).continuousOn
      hF_entire.continuous.continuousOn (fun z hz ↦ hfr z hz)
  have hint_val :
      (∫ s in (0 : ℝ)..4, deriv (rectBoundary z₀ w₀) s •
        logDeriv (theta2HalfImag t) (rectBoundary z₀ w₀ s)) = 2 * Real.pi * I := by
    rw [Complex.integral_rectBoundary hlog_cont]
    have hbot_top :
        (∫ x : ℝ in z₀.re..w₀.re, logDeriv (theta2HalfImag t) (x + z₀.im * I)) =
        ∫ x : ℝ in z₀.re..w₀.re, logDeriv (theta2HalfImag t) (x + w₀.im * I) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have h1 : (x : ℂ) + (z₀.im : ℂ) * I = (x : ℂ) := by simp [z₀]
      have h2 : (x : ℂ) + (w₀.im : ℂ) * I = (x : ℂ) + 2 * Real.pi * I := by simp [w₀]
      rw [h1, h2, logDeriv_theta2HalfImag_add_two_pi_I ht]
    have hlr :
        (∫ y : ℝ in z₀.im..w₀.im, logDeriv (theta2HalfImag t) (w₀.re + y * I)) -
        (∫ y : ℝ in z₀.im..w₀.im, logDeriv (theta2HalfImag t) (z₀.re + y * I)) =
        2 * Real.pi := by
      have hleft_ne : ∀ y : ℝ, theta2HalfImag t ((z₀.re : ℂ) + (y : ℂ) * I) ≠ 0 := by
        intro y
        have hcast : (z₀.re : ℂ) + (y : ℂ) * I = -((t : ℂ) / 2 + I * ((-y : ℝ) : ℂ)) := by
          simp [z₀]; ring
        rw [hcast, theta2HalfImag_neg]; exact theta2HalfImag_half_add_imag_ne_zero ht (-y)
      have hpt : ∀ y : ℝ, logDeriv (theta2HalfImag t) (w₀.re + y * I) =
          1 + logDeriv (theta2HalfImag t) (z₀.re + y * I) := by
        intro y
        have hshift : (w₀.re : ℂ) + (y : ℂ) * I = ((z₀.re : ℂ) + (y : ℂ) * I) + t := by
          simp [z₀, w₀]; ring
        rw [hshift, logDeriv_theta2HalfImag_add_right ht (hleft_ne y)]
      have hint2 : IntervalIntegrable
          (fun y : ℝ ↦ logDeriv (theta2HalfImag t) (z₀.re + y * I)) volume z₀.im w₀.im :=
        (Continuous.div ((hF_entire.contDiff.continuous_deriv le_rfl).comp (by fun_prop))
          (hF_entire.continuous.comp (by fun_prop)) hleft_ne).intervalIntegrable _ _
      simp_rw [hpt]
      rw [intervalIntegral.integral_add intervalIntegrable_const hint2]
      simp [z₀, w₀]
    rw [hbot_top, sub_self, zero_add, ← smul_sub, hlr, smul_eq_mul]; ring
  have hcover : ∀ x ∈ Rectangle z₀ w₀, ∃ r > 0,
      ∀ y ∈ Metric.ball x r, y ≠ x → theta2HalfImag t y ≠ 0 := by
    intro x _
    rcases (hF_entire.analyticAt x).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      exact hF0_ne ((hF_ana.eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const isPreconnected_univ (mem_univ x) hzero) (mem_univ 0))
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
      obtain ⟨r, hr, hball⟩ := hne
      exact ⟨r, hr, fun y hy hyx ↦ hball hy hyx⟩
  choose r hr_pos hr_ne using hcover
  have hrect_comp : IsCompact (Rectangle z₀ w₀) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨T, hT_sub⟩ := hrect_comp.elim_finite_subcover
    (fun x : Rectangle z₀ w₀ ↦ Metric.ball x.1 (r x.1 x.2)) (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩)
  let S : Finset ℂ := insert (I * Real.pi) (T.attach.image fun x ↦ x.1.1)
  let U : Set ℂ := (⋃ x ∈ T, Metric.ball x.1 (r x.1 x.2)) ∩
    ⋂ (x ∈ T) (_ : x.1 ∉ Rectangle z₀ w₀), ({x.1} : Set ℂ)ᶜ
  have hU_open : IsOpen U :=
    (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).inter
      (isOpen_biInter_finset fun _ _ ↦ isOpen_iInter_of_finite fun _ ↦
        isClosed_singleton.isOpen_compl)
  have hRU : Rectangle z₀ w₀ ⊆ U := by
    refine subset_inter hT_sub (subset_iInter₂ fun x _ ↦ subset_iInter fun hnot y hy hyeq ↦ ?_)
    subst hyeq; exact hnot hy
  have hzeros : ∀ y ∈ U, theta2HalfImag t y = 0 → y ∈ S := by
    intro y hy hy0
    obtain ⟨x, hxT, hyball⟩ := mem_iUnion₂.mp hy.1
    by_cases hyx : y = x.1
    · subst hyx
      exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨x, hxT⟩, Finset.mem_attach _ _, rfl⟩)
    · exact absurd hy0 (hr_ne x.1 x.2 y hyball hyx)
  have harg_p := TauCeti.Contour.argumentPrinciple_rectBoundary_of_analyticOnNhd
    hre him hU_open hRU (hF_ana.mono (subset_univ U)) hzeros hfr
  rw [hint_val] at harg_p
  have hpi_mem : I * Real.pi ∈ S.filter (· ∈ Rectangle z₀ w₀) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_insert_self _ _, ?_⟩
    simp only [Rectangle, reProdIm, Set.uIcc_of_le hre, Set.uIcc_of_le him]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (simp [z₀, w₀]; linarith [Real.pi_pos])
  have hsum_nat : (∑ s ∈ S with s ∈ Rectangle z₀ w₀,
      analyticOrderNatAt (theta2HalfImag t) s) = 1 := by
    have hne : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hsum_c : (∑ s ∈ S with s ∈ Rectangle z₀ w₀,
        (analyticOrderNatAt (theta2HalfImag t) s : ℂ)) = 1 :=
      mul_left_cancel₀ hne (harg_p.symm.trans (mul_one _).symm)
    exact_mod_cast hsum_c
  have hord_pos : ∀ {g : ℂ → ℂ}, Differentiable ℂ g → (∃ w, g w ≠ 0) →
      ∀ a, g a = 0 → 1 ≤ analyticOrderNatAt g a := by
    intro g hg ⟨w, hgw⟩ a hga
    suffices hne0 : analyticOrderNatAt g a ≠ 0 by omega
    intro h0
    have hana : AnalyticAt ℂ g a := hg.analyticAt a
    have hnz := hana.analyticOrderAt_eq_zero.mp ?_
    · exact hnz hga
    · rw [analyticOrderNatAt] at h0
      cases h : analyticOrderAt g a with
      | top =>
        exfalso
        have hg_ana : AnalyticOnNhd ℂ g univ := fun u _ ↦ hg.analyticAt u
        exact hgw ((hg_ana.eqOn_of_preconnected_of_eventuallyEq
          analyticOnNhd_const isPreconnected_univ (mem_univ a) (analyticOrderAt_eq_top.mp h))
          (mem_univ w))
      | coe n => rw [h, ENat.toNat_natCast] at h0; subst h0; rfl
  have hord_ipi : analyticOrderNatAt (theta2HalfImag t) (I * Real.pi) = 1 := by
    have hge1 := hord_pos hF_entire ⟨0, hF0_ne⟩ (I * Real.pi) hF_ipi
    have hle1 : analyticOrderNatAt (theta2HalfImag t) (I * Real.pi) ≤ 1 := by
      rw [← hsum_nat]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hpi_mem
    omega
  refine ⟨fun z hz hz0 ↦ ?_, fun hder0 ↦ ?_⟩
  · by_contra hzne
    have hzS : z ∈ S.filter (· ∈ Rectangle z₀ w₀) :=
      Finset.mem_filter.mpr ⟨hzeros z (hRU hz) hz0, hz⟩
    have hord_z := hord_pos hF_entire ⟨0, hF0_ne⟩ z hz0
    have h2 : analyticOrderNatAt (theta2HalfImag t) (I * Real.pi) +
        analyticOrderNatAt (theta2HalfImag t) z ≤
        ∑ s ∈ S with s ∈ Rectangle z₀ w₀, analyticOrderNatAt (theta2HalfImag t) s :=
      Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hpi_mem hzS (Ne.symm hzne)
    omega
  · let G₀ : ℂ → ℂ := dslope (theta2HalfImag t) (I * Real.pi)
    have hG₀_entire : Differentiable ℂ G₀ :=
      differentiableOn_univ.mp (hF_ana.dslope (I * Real.pi)).differentiableOn
    have hG₀_0 : G₀ 0 ≠ 0 := by
      have hne0 : (0 : ℂ) ≠ I * Real.pi := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      dsimp only [G₀]; rw [dslope_of_ne _ hne0, slope_def_field, hF_ipi, sub_zero]
      exact div_ne_zero hF0_ne (sub_ne_zero.mpr hne0)
    have hG₀_at : G₀ (I * Real.pi) = 0 := by dsimp only [G₀]; rw [dslope_same, hder0]
    have hdsl_ord := hord_pos hG₀_entire ⟨0, hG₀_0⟩ (I * Real.pi) hG₀_at
    have hfac : theta2HalfImag t = (fun w ↦ w - I * Real.pi) * G₀ := by
      ext w
      have h := sub_smul_dslope (theta2HalfImag t) (I * Real.pi) w
      rw [hF_ipi, sub_zero, smul_eq_mul] at h
      exact h.symm
    have hlin_diff : Differentiable ℂ (fun w : ℂ ↦ w - I * Real.pi) := by fun_prop
    have hlin_ne0 : (fun w : ℂ ↦ w - I * Real.pi) 0 ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hlin_ord := hord_pos hlin_diff ⟨0, hlin_ne0⟩ (I * Real.pi) (sub_self _)
    have hlin_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ w - I * Real.pi) univ :=
      fun u _ ↦ hlin_diff.analyticAt u
    have hG₀_ana : AnalyticOnNhd ℂ G₀ univ := fun u _ ↦ hG₀_entire.analyticAt u
    have hmul_ord := analyticOrderNatAt_mul
      (hlin_diff.analyticAt (I * Real.pi)) (hG₀_entire.analyticAt (I * Real.pi))
      (fun htop ↦ hlin_ne0 ((hlin_ana.eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const isPreconnected_univ (mem_univ _)
        (analyticOrderAt_eq_top.mp htop)) (mem_univ 0)))
      (fun htop ↦ hG₀_0 ((hG₀_ana.eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const isPreconnected_univ (mem_univ _)
        (analyticOrderAt_eq_top.mp htop)) (mem_univ 0)))
    rw [← hfac] at hmul_ord
    omega

end Papers.arxiv_2607_07889
