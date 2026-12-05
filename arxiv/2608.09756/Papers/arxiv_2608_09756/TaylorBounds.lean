module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thi Hue, Bao Quoc Tang, Do Duc Thuan,
   "Two-sided estimates of Lyapunov exponents for Milstein schemes of non-autonomous stochastic
   differential equations", arXiv:2608.09756v1, https://arxiv.org/abs/2608.09756v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_09756/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Sided Modified Taylor Truncation Bounds for Fractional Powers and Logarithms

This module develops two-sided polynomial bounds under standard Lean axioms for the shifted
fractional power function $f_{\eta,r}(x) = (\eta + x)^r$ ($0 < r < 1$, $\eta > 0$) and the shifted
natural logarithm $g_\rho(x) = \log(\rho + x)$ ($\rho > 0$).

Because every term after the constant in the Taylor series of $(\eta + x)^r$ and $\log(\rho + x)$
around $x = 0$ is negative for $x < 0$, standard truncated Taylor polynomials fail to bound these
functions from below on $(-\eta, 0)$ and $(-\rho, 0)$. Following Hue, Tang, and Thuan
(`arXiv:2608.09756v1`), restricting the negative argument away from the left singularity via
$x > -\frac{m - 1}{m}\eta$ (respectively $x > -\frac{m - 1}{m}\rho$) for $m > 1$ allows scaling the
cubic remainder term by $(m / \eta)^{3 - r}$ (respectively $m^3$) to obtain global piecewise
polynomial lower bounds alongside third-order Taylor upper bounds.

## Main declarations

* `Papers.arxiv_2608_09756.ring_choose_zero`, `ring_choose_one`, `ring_choose_two`,
  `ring_choose_three`, `ring_choose_four`, `ring_choose_half_two`, `ring_choose_half_three`,
  `ring_choose_half_four`: explicit small-order formulas for `Ring.choose r j` and
  `Ring.choose (p / 2) j`, together with sign lemmas `ring_choose_two_neg`,
  `ring_choose_three_pos`, and `ring_choose_four_neg`.
* `Papers.arxiv_2608_09756.powerShifted`, `logShifted`, `powerTaylorUp`, `logTaylorUp`,
  `powerTaylorLow`, `logTaylorLow`, `powerTaylorWeakLow`, `logTaylorWeakLow`, `xiRemainder`,
  `psiRemainder`: shifted functions, modified Taylor truncations, and piecewise remainders.
* `Papers.arxiv_2608_09756.powerTaylor_bounds` and `logTaylor_bounds`: two-sided modified Taylor
  inequalities on $(-\frac{m-1}{m}\eta, \infty)$ and $(-\frac{m-1}{m}\rho, \infty)$.
* `Papers.arxiv_2608_09756.powerTaylorWeakLow_le_powerShifted` and
  `logTaylorWeakLow_le_logShifted`: weaker piecewise lower bounds dropping the nonnegative cubic
  term on $[0, \infty)$.
* `Papers.arxiv_2608_09756.log_sq_add_le`, `log_sq_add_ge_xiRemainder`, `rpow_sq_add_le`,
  `rpow_sq_add_ge_psiRemainder`, `abs_xiRemainder_sq_le`, `abs_psiRemainder_le`: squared-base
  ($\rho = \eta = a^2$, $r = p / 2$) specializations and absolute remainder bounds.
* `Papers.arxiv_2608_09756.exists_logShifted_lt_logTaylorLow_of_neg` and
  `not_powerTaylorLow_le_powerShifted_without_cutoff`: sharpness of the left-cutoff restriction.

## Source correspondence

* Inequality `(Inq:Up)` (Eq. `(7)`): `powerShifted_le_powerTaylorUp`, `logShifted_le_logTaylorUp`.
* Lemma `Lem:TayTech` (Lemma 2.3) and Appendix `Apd.Lem:TayTech` (Appendix A.1):
  `powerTaylorLow_le_powerShifted`, `powerTaylor_bounds`, `logTaylorLow_le_logShifted`,
  `logTaylor_bounds`.
* Remark `remark:Taylor` (Remark 2.1): `powerTaylorWeakLow_le_powerTaylorLow`,
  `powerTaylorWeakLow_le_powerShifted`, `logTaylorWeakLow_le_logTaylorLow`,
  `logTaylorWeakLow_le_logShifted`.
* Remainder definitions `(xirho)` (Eq. `(9)`) and Lemma `Lem.E(PsiNk)` (Lemma 3.4), together with
  fourth-order nonnegative logarithmic bounds `(uplog)` and `(uplog2)` used in Theorems `Thm2` and
  `Thm4`: `xiRemainder`, `psiRemainder`, `log_add_ge_quartic_of_nonneg`,
  `log_sq_add_ge_xiRemainder`, `rpow_sq_add_ge_psiRemainder`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09756

/-! ### Generalized binomial coefficients of small order -/

/-- The generalized binomial coefficient $\binom{r}{0}$ on $\mathbb{R}$ equals $1$. -/
theorem ring_choose_zero (r : ℝ) : Ring.choose r 0 = 1 :=
  Ring.choose_zero_right r

/-- The generalized binomial coefficient $\binom{r}{1}$ on $\mathbb{R}$ equals $r$. -/
theorem ring_choose_one (r : ℝ) : Ring.choose r 1 = r :=
  Ring.choose_one_right r

/-- Explicit quadratic formula $\binom{r}{2} = r(r - 1) / 2$ for $r \in \mathbb{R}$. -/
theorem ring_choose_two (r : ℝ) : Ring.choose r 2 = r * (r - 1) / 2 := by
  have h := Ring.choose_smul_choose r (by decide : 1 ≤ 2)
  rw [nsmul_eq_mul] at h
  norm_num [Ring.choose_one_right] at h
  linarith

/-- Explicit cubic formula $\binom{r}{3} = r(r - 1)(r - 2) / 6$ for $r \in \mathbb{R}$. -/
theorem ring_choose_three (r : ℝ) : Ring.choose r 3 = r * (r - 1) * (r - 2) / 6 := by
  have h := Ring.choose_smul_choose r (by decide : 2 ≤ 3)
  rw [nsmul_eq_mul] at h
  norm_num [ring_choose_two, Ring.choose_one_right] at h
  linarith

/-- Explicit quartic formula $\binom{r}{4} = r(r - 1)(r - 2)(r - 3) / 24$ for $r \in \mathbb{R}$. -/
theorem ring_choose_four (r : ℝ) :
    Ring.choose r 4 = r * (r - 1) * (r - 2) * (r - 3) / 24 := by
  have h := Ring.choose_smul_choose r (by decide : 3 ≤ 4)
  rw [nsmul_eq_mul] at h
  norm_num [ring_choose_three, Ring.choose_one_right] at h
  linarith

/-- Half-exponent specialization $\binom{p/2}{2} = -p(2 - p) / 8$. -/
theorem ring_choose_half_two (p : ℝ) :
    Ring.choose (p / 2) 2 = -p * (2 - p) / 8 := by
  rw [ring_choose_two]
  ring

/-- Half-exponent specialization $\binom{p/2}{3} = p(2 - p)(4 - p) / 48$. -/
theorem ring_choose_half_three (p : ℝ) :
    Ring.choose (p / 2) 3 = p * (2 - p) * (4 - p) / 48 := by
  rw [ring_choose_three]
  ring

/-- Half-exponent specialization $\binom{p/2}{4} = -p(2 - p)(4 - p)(6 - p) / 384$. -/
theorem ring_choose_half_four (p : ℝ) :
    Ring.choose (p / 2) 4 = -p * (2 - p) * (4 - p) * (6 - p) / 384 := by
  rw [ring_choose_four]
  ring

/-- For $0 < r < 1$, the second generalized binomial coefficient $\binom{r}{2}$ is negative. -/
theorem ring_choose_two_neg {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Ring.choose r 2 < 0 := by
  rw [ring_choose_two]
  have hprod : r * (r - 1) < 0 := mul_neg_of_pos_of_neg hr₀ (by linarith)
  linarith

/-- For $0 < r < 1$, the third generalized binomial coefficient $\binom{r}{3}$ is positive. -/
theorem ring_choose_three_pos {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 < Ring.choose r 3 := by
  rw [ring_choose_three, show r * (r - 1) * (r - 2) / 6 = r * (1 - r) * (2 - r) / 6 by ring]
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 < 2 - r := by linarith
  positivity

/-- For $0 < r < 1$, the fourth generalized binomial coefficient $\binom{r}{4}$ is negative. -/
theorem ring_choose_four_neg {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Ring.choose r 4 < 0 := by
  rw [ring_choose_four]
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 < 2 - r := by linarith
  have h3 : 0 < 3 - r := by linarith
  have hpos : 0 < r * (1 - r) * (2 - r) * (3 - r) / 24 := by positivity
  linarith [show r * (r - 1) * (r - 2) * (r - 3) / 24 =
    -(r * (1 - r) * (2 - r) * (3 - r) / 24) by ring]

/-- For $0 < p < 2$, $\binom{p/2}{2} < 0$. -/
theorem ring_choose_half_two_neg {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) :
    Ring.choose (p / 2) 2 < 0 :=
  ring_choose_two_neg (by linarith) (by linarith)

/-- For $0 < p < 2$, $0 < \binom{p/2}{3}$. -/
theorem ring_choose_half_three_pos {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) :
    0 < Ring.choose (p / 2) 3 :=
  ring_choose_three_pos (by linarith) (by linarith)

/-- For $0 < p < 2$, $\binom{p/2}{4} < 0$. -/
theorem ring_choose_half_four_neg {p : ℝ} (hp₀ : 0 < p) (hp₂ : p < 2) :
    Ring.choose (p / 2) 4 < 0 :=
  ring_choose_four_neg (by linarith) (by linarith)

/-! ### Shifted functions, modified Taylor truncations, and piecewise remainders -/

/-- Shifted fractional power function $f_{\eta,r}(x) = (\eta + x)^r$. -/
noncomputable def powerShifted (η r x : ℝ) : ℝ := (η + x) ^ r

theorem powerShifted_def (η r x : ℝ) : powerShifted η r x = (η + x) ^ r := rfl

@[simp, grind =]
theorem powerShifted_apply (η r x : ℝ) : powerShifted η r x = (η + x) ^ r := rfl

theorem powerShifted_zero (η r : ℝ) : powerShifted η r 0 = η ^ r := by simp

/-- Shifted natural logarithm $g_\rho(x) = \log(\rho + x)$. -/
noncomputable def logShifted (ρ x : ℝ) : ℝ := Real.log (ρ + x)

theorem logShifted_def (ρ x : ℝ) : logShifted ρ x = Real.log (ρ + x) := rfl

@[simp, grind =]
theorem logShifted_apply (ρ x : ℝ) : logShifted ρ x = Real.log (ρ + x) := rfl

theorem logShifted_zero (ρ : ℝ) : logShifted ρ 0 = Real.log ρ := by simp

/-- Third-order Taylor upper truncation $f_{\eta,r}^{\mathrm{up}}(x)$ of $(\eta + x)^r$ around
$x = 0$. -/
noncomputable def powerTaylorUp (η r x : ℝ) : ℝ :=
  η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
    (1 / η ^ (3 - r)) * Ring.choose r 3 * x ^ 3

theorem powerTaylorUp_def (η r x : ℝ) :
    powerTaylorUp η r x =
      η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
        (1 / η ^ (3 - r)) * Ring.choose r 3 * x ^ 3 := rfl

@[simp, grind =]
theorem powerTaylorUp_apply (η r x : ℝ) :
    powerTaylorUp η r x =
      η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
        (1 / η ^ (3 - r)) * Ring.choose r 3 * x ^ 3 := rfl

theorem powerTaylorUp_zero (η r : ℝ) : powerTaylorUp η r 0 = η ^ r := by simp

/-- Third-order Taylor upper truncation $g_\rho^{\mathrm{up}}(x)$ of $\log(\rho + x)$ around
$x = 0$. -/
noncomputable def logTaylorUp (ρ x : ℝ) : ℝ :=
  Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + x ^ 3 / (3 * ρ ^ 3)

theorem logTaylorUp_def (ρ x : ℝ) :
    logTaylorUp ρ x = Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + x ^ 3 / (3 * ρ ^ 3) := rfl

@[simp, grind =]
theorem logTaylorUp_apply (ρ x : ℝ) :
    logTaylorUp ρ x = Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + x ^ 3 / (3 * ρ ^ 3) := rfl

theorem logTaylorUp_zero (ρ : ℝ) : logTaylorUp ρ 0 = Real.log ρ := by simp

/-- Piecewise modified Taylor lower bound $f_{\eta,r}^{\mathrm{low}}(x)$ for $(\eta + x)^r$:
fourth-order Taylor polynomial for $x \ge 0$, and third-order polynomial with scaled cubic
coefficient $(m / \eta)^{3 - r} \binom{r}{3}$ for $x < 0$. -/
noncomputable def powerTaylorLow (m η r x : ℝ) : ℝ :=
  if 0 ≤ x then
    η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
      (1 / η ^ (3 - r)) * Ring.choose r 3 * x ^ 3 +
      (1 / η ^ (4 - r)) * Ring.choose r 4 * x ^ 4
  else
    η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
      (m / η) ^ (3 - r) * Ring.choose r 3 * x ^ 3

theorem powerTaylorLow_def (m η r x : ℝ) :
    powerTaylorLow m η r x =
      if 0 ≤ x then
        η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
          (1 / η ^ (3 - r)) * Ring.choose r 3 * x ^ 3 +
          (1 / η ^ (4 - r)) * Ring.choose r 4 * x ^ 4
      else
        η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
          (m / η) ^ (3 - r) * Ring.choose r 3 * x ^ 3 := rfl

@[simp, grind =]
theorem powerTaylorLow_apply (m η r x : ℝ) :
    powerTaylorLow m η r x =
      if 0 ≤ x then
        η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
          (1 / η ^ (3 - r)) * Ring.choose r 3 * x ^ 3 +
          (1 / η ^ (4 - r)) * Ring.choose r 4 * x ^ 4
      else
        η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
          (m / η) ^ (3 - r) * Ring.choose r 3 * x ^ 3 := rfl

theorem powerTaylorLow_of_nonneg (m η r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    powerTaylorLow m η r x =
      η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
        (1 / η ^ (3 - r)) * Ring.choose r 3 * x ^ 3 +
        (1 / η ^ (4 - r)) * Ring.choose r 4 * x ^ 4 := by simp [hx]

theorem powerTaylorLow_of_neg (m η r : ℝ) {x : ℝ} (hx : x < 0) :
    powerTaylorLow m η r x =
      η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
        (m / η) ^ (3 - r) * Ring.choose r 3 * x ^ 3 := by simp [not_le.mpr hx]

theorem powerTaylorLow_zero (m η r : ℝ) : powerTaylorLow m η r 0 = η ^ r := by simp

/-- Piecewise modified Taylor lower bound $g_\rho^{\mathrm{low}}(x)$ for $\log(\rho + x)$:
fourth-order Taylor polynomial for $x \ge 0$, and third-order polynomial with scaled cubic term
$m^3 x^3 / (3 \rho^3)$ for $x < 0$. -/
noncomputable def logTaylorLow (m ρ x : ℝ) : ℝ :=
  if 0 ≤ x then
    Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + x ^ 3 / (3 * ρ ^ 3) - x ^ 4 / (4 * ρ ^ 4)
  else
    Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + m ^ 3 * (x ^ 3 / (3 * ρ ^ 3))

theorem logTaylorLow_def (m ρ x : ℝ) :
    logTaylorLow m ρ x =
      if 0 ≤ x then
        Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + x ^ 3 / (3 * ρ ^ 3) - x ^ 4 / (4 * ρ ^ 4)
      else
        Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + m ^ 3 * (x ^ 3 / (3 * ρ ^ 3)) := rfl

@[simp, grind =]
theorem logTaylorLow_apply (m ρ x : ℝ) :
    logTaylorLow m ρ x =
      if 0 ≤ x then
        Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + x ^ 3 / (3 * ρ ^ 3) - x ^ 4 / (4 * ρ ^ 4)
      else
        Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + m ^ 3 * (x ^ 3 / (3 * ρ ^ 3)) := rfl

theorem logTaylorLow_of_nonneg (m ρ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    logTaylorLow m ρ x =
      Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + x ^ 3 / (3 * ρ ^ 3) - x ^ 4 / (4 * ρ ^ 4) := by
  simp [hx]

theorem logTaylorLow_of_neg (m ρ : ℝ) {x : ℝ} (hx : x < 0) :
    logTaylorLow m ρ x =
      Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + m ^ 3 * (x ^ 3 / (3 * ρ ^ 3)) := by
  simp [not_le.mpr hx]

theorem logTaylorLow_zero (m ρ : ℝ) : logTaylorLow m ρ 0 = Real.log ρ := by simp

/-- Weaker piecewise lower bound $\widetilde{f}_{\eta,r}^{\mathrm{low}}(x)$ obtained from
`powerTaylorLow` by omitting the nonnegative cubic term on $x \ge 0$. -/
noncomputable def powerTaylorWeakLow (m η r x : ℝ) : ℝ :=
  if 0 ≤ x then
    η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
      (1 / η ^ (4 - r)) * Ring.choose r 4 * x ^ 4
  else
    powerTaylorLow m η r x

theorem powerTaylorWeakLow_def (m η r x : ℝ) :
    powerTaylorWeakLow m η r x =
      if 0 ≤ x then
        η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
          (1 / η ^ (4 - r)) * Ring.choose r 4 * x ^ 4
      else
        powerTaylorLow m η r x := rfl

@[simp, grind =]
theorem powerTaylorWeakLow_apply (m η r x : ℝ) :
    powerTaylorWeakLow m η r x =
      if 0 ≤ x then
        η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
          (1 / η ^ (4 - r)) * Ring.choose r 4 * x ^ 4
      else
        powerTaylorLow m η r x := rfl

theorem powerTaylorWeakLow_of_nonneg (m η r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    powerTaylorWeakLow m η r x =
      η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
        (1 / η ^ (4 - r)) * Ring.choose r 4 * x ^ 4 := by simp [hx]

theorem powerTaylorWeakLow_of_neg (m η r : ℝ) {x : ℝ} (hx : x < 0) :
    powerTaylorWeakLow m η r x =
      η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
        (m / η) ^ (3 - r) * Ring.choose r 3 * x ^ 3 := by simp [not_le.mpr hx]

theorem powerTaylorWeakLow_zero (m η r : ℝ) : powerTaylorWeakLow m η r 0 = η ^ r := by simp

/-- Weaker piecewise lower bound $\widetilde{g}_\rho^{\mathrm{low}}(x)$ obtained from
`logTaylorLow` by omitting the nonnegative cubic term $x^3 / (3 \rho^3)$ on $x \ge 0$. -/
noncomputable def logTaylorWeakLow (m ρ x : ℝ) : ℝ :=
  if 0 ≤ x then
    Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) - x ^ 4 / (4 * ρ ^ 4)
  else
    logTaylorLow m ρ x

theorem logTaylorWeakLow_def (m ρ x : ℝ) :
    logTaylorWeakLow m ρ x =
      if 0 ≤ x then
        Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) - x ^ 4 / (4 * ρ ^ 4)
      else
        logTaylorLow m ρ x := rfl

@[simp, grind =]
theorem logTaylorWeakLow_apply (m ρ x : ℝ) :
    logTaylorWeakLow m ρ x =
      if 0 ≤ x then
        Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) - x ^ 4 / (4 * ρ ^ 4)
      else
        logTaylorLow m ρ x := rfl

theorem logTaylorWeakLow_of_nonneg (m ρ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    logTaylorWeakLow m ρ x =
      Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) - x ^ 4 / (4 * ρ ^ 4) := by simp [hx]

theorem logTaylorWeakLow_of_neg (m ρ : ℝ) {x : ℝ} (hx : x < 0) :
    logTaylorWeakLow m ρ x =
      Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + m ^ 3 * (x ^ 3 / (3 * ρ ^ 3)) := by
  simp [not_le.mpr hx]

theorem logTaylorWeakLow_zero (m ρ : ℝ) : logTaylorWeakLow m ρ 0 = Real.log ρ := by simp

/-- Piecewise logarithmic remainder $\xi_\rho(x)$ separating `logTaylorWeakLow m ρ x` from its
quadratic prefix $\log \rho + x / \rho - x^2 / (2 \rho^2)$. -/
noncomputable def xiRemainder (m ρ x : ℝ) : ℝ :=
  if 0 ≤ x then -x ^ 4 / (4 * ρ ^ 4) else m ^ 3 * (x ^ 3 / (3 * ρ ^ 3))

theorem xiRemainder_def (m ρ x : ℝ) :
    xiRemainder m ρ x =
      if 0 ≤ x then -x ^ 4 / (4 * ρ ^ 4) else m ^ 3 * (x ^ 3 / (3 * ρ ^ 3)) := rfl

@[simp, grind =]
theorem xiRemainder_apply (m ρ x : ℝ) :
    xiRemainder m ρ x =
      if 0 ≤ x then -x ^ 4 / (4 * ρ ^ 4) else m ^ 3 * (x ^ 3 / (3 * ρ ^ 3)) := rfl

theorem xiRemainder_of_nonneg (m ρ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    xiRemainder m ρ x = -x ^ 4 / (4 * ρ ^ 4) := by simp [hx]

theorem xiRemainder_of_neg (m ρ : ℝ) {x : ℝ} (hx : x < 0) :
    xiRemainder m ρ x = m ^ 3 * (x ^ 3 / (3 * ρ ^ 3)) := by simp [not_le.mpr hx]

theorem xiRemainder_zero (m ρ : ℝ) : xiRemainder m ρ 0 = 0 := by simp

/-- Piecewise fractional-power remainder $\Psi_\rho(x)$ for base $\eta = a^2$ and exponent
$r = p / 2$, separating `powerTaylorWeakLow m (a ^ 2) (p / 2) x` from its quadratic prefix. -/
noncomputable def psiRemainder (m p a x : ℝ) : ℝ :=
  if 0 ≤ x then
    Ring.choose (p / 2) 4 * (x ^ 4 / a ^ (8 - p))
  else
    Ring.choose (p / 2) 3 * (m ^ (3 - p / 2) * x ^ 3 / a ^ (6 - p))

theorem psiRemainder_def (m p a x : ℝ) :
    psiRemainder m p a x =
      if 0 ≤ x then
        Ring.choose (p / 2) 4 * (x ^ 4 / a ^ (8 - p))
      else
        Ring.choose (p / 2) 3 * (m ^ (3 - p / 2) * x ^ 3 / a ^ (6 - p)) := rfl

@[simp, grind =]
theorem psiRemainder_apply (m p a x : ℝ) :
    psiRemainder m p a x =
      if 0 ≤ x then
        Ring.choose (p / 2) 4 * (x ^ 4 / a ^ (8 - p))
      else
        Ring.choose (p / 2) 3 * (m ^ (3 - p / 2) * x ^ 3 / a ^ (6 - p)) := rfl

theorem psiRemainder_of_nonneg (m p a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    psiRemainder m p a x = Ring.choose (p / 2) 4 * (x ^ 4 / a ^ (8 - p)) := by simp [hx]

theorem psiRemainder_of_neg (m p a : ℝ) {x : ℝ} (hx : x < 0) :
    psiRemainder m p a x = Ring.choose (p / 2) 3 * (m ^ (3 - p / 2) * x ^ 3 / a ^ (6 - p)) := by
  simp [not_le.mpr hx]

theorem psiRemainder_zero (m p a : ℝ) : psiRemainder m p a 0 = 0 := by simp

/-! ### Private calculus and cutoff helpers -/

private lemma neg_lt_of_cutoff_lt {m η x : ℝ} (hη : 0 < η) (hm : 1 < m)
    (hx : -(m - 1) / m * η < x) : -η < x := by
  have hm0 : 0 < m := by linarith
  have hsub : η / m = η + (-(m - 1) / m * η) := by
    field_simp
    ring
  have hpos : 0 < η / m := div_pos hη hm0
  linarith

private lemma div_lt_add_of_cutoff_lt {m η x : ℝ} (hm : 0 < m)
    (hx : -(m - 1) / m * η < x) : η / m < η + x := by
  have hsub : η / m = η + (-(m - 1) / m * η) := by
    field_simp
    ring
  linarith

private lemma pos_of_hasDerivAt_pos_Ici {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' t) t)
    (hpos : ∀ t > 0, 0 < f' t) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (f' := f')
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · exact (hd t (interior_subset ht)).hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact hpos t ht
  simpa [hf0] using hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx

private lemma pos_of_hasDerivAt_neg_Ioc {c : ℝ} {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Ioc c 0, HasDerivAt f (f' t) t)
    (hneg : ∀ t ∈ Set.Ioo c 0, f' t < 0) {x : ℝ} (hx : x ∈ Set.Ioo c 0) : 0 < f x := by
  have hanti : StrictAntiOn f (Set.Ioc c 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc c 0) (f' := f')
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · exact (hd t (interior_subset ht)).hasDerivWithinAt
    · rw [interior_Ioc] at ht
      exact hneg t ht
  simpa [hf0] using hanti ⟨hx.1, hx.2.le⟩ ⟨hx.1.trans hx.2, le_rfl⟩ hx.2

private lemma neg_of_hasDerivAt_pos_Ioc {c : ℝ} {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Ioc c 0, HasDerivAt f (f' t) t)
    (hpos : ∀ t ∈ Set.Ioo c 0, 0 < f' t) {x : ℝ} (hx : x ∈ Set.Ioo c 0) : f x < 0 := by
  have hmono : StrictMonoOn f (Set.Ioc c 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc c 0) (f' := f')
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · exact (hd t (interior_subset ht)).hasDerivWithinAt
    · rw [interior_Ioc] at ht
      exact hpos t ht
  simpa [hf0] using hmono ⟨hx.1, hx.2.le⟩ ⟨hx.1.trans hx.2, le_rfl⟩ hx.2

private lemma hasDerivAt_shift_rpow {η t : ℝ} (h : 0 < η + t) (s : ℝ) :
    HasDerivAt (fun y ↦ (η + y) ^ s) (s * (η + t) ^ (s - 1)) t := by
  simpa [one_mul] using ((hasDerivAt_id t).const_add η).rpow_const (Or.inl h.ne')

private lemma hasDerivAt_shift_log {ρ t : ℝ} (h : 0 < ρ + t) :
    HasDerivAt (fun y ↦ Real.log (ρ + y)) (1 / (ρ + t)) t :=
  ((hasDerivAt_id t).const_add ρ).log h.ne'

private lemma rpow_sub_eq_one_div {η : ℝ} (hη : 0 ≤ η) (a b : ℝ) :
    η ^ (a - b) = 1 / η ^ (b - a) := by
  rw [show a - b = -(b - a) by ring, Real.rpow_neg hη, one_div]

private lemma sq_rpow_eq {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    (a ^ 2) ^ s = a ^ (2 * s) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

private lemma hasDerivAt_rpow_poly4 (a η s c₀ c₁ c₂ c₃ c₄ t : ℝ) (ht : 0 < η + t) :
    HasDerivAt
      (fun y ↦ a * (η + y) ^ s + (c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4))
      (a * s * (η + t) ^ (s - 1) + (c₁ + 2 * c₂ * t + 3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3)) t := by
  have hp := ((((hasDerivAt_const t c₀).add ((hasDerivAt_id t).const_mul c₁)).add
    ((hasDerivAt_pow 2 t).const_mul c₂)).add ((hasDerivAt_pow 3 t).const_mul c₃)).add
    ((hasDerivAt_pow 4 t).const_mul c₄)
  have h := ((hasDerivAt_shift_rpow ht s).const_mul a).add hp
  convert h using 1
  · ext y
    simp only [Pi.add_apply, id_eq]
  · ring

private lemma rpow_poly4_pos_of_iter4 (a η r c₀ c₁ c₂ c₃ c₄ : ℝ) (hη : 0 < η)
    (hz₀ : a * η ^ r + c₀ = 0)
    (hz₁ : a * r * η ^ (r - 1) + c₁ = 0)
    (hz₂ : a * r * (r - 1) * η ^ (r - 2) + 2 * c₂ = 0)
    (hz₃ : a * r * (r - 1) * (r - 2) * η ^ (r - 3) + 6 * c₃ = 0)
    {x : ℝ} (hx : -η < x) (hx₀ : x ≠ 0)
    (h₄_pos_Ici : 0 < x →
      ∀ t > 0, 0 < a * r * (r - 1) * (r - 2) * (r - 3) * (η + t) ^ (r - 4) + 24 * c₄)
    (h₄_pos_Ioo : x < 0 → ∀ t ∈ Set.Ioo (-η) 0,
      0 < a * r * (r - 1) * (r - 2) * (r - 3) * (η + t) ^ (r - 4) + 24 * c₄) :
    0 < a * (η + x) ^ r + (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4) := by
  let F₀ : ℝ → ℝ := fun y ↦
    a * (η + y) ^ r + (c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4)
  let F₁ : ℝ → ℝ := fun y ↦
    a * r * (η + y) ^ (r - 1) + (c₁ + 2 * c₂ * y + 3 * c₃ * y ^ 2 + 4 * c₄ * y ^ 3 + 0 * y ^ 4)
  let F₂ : ℝ → ℝ := fun y ↦
    a * r * (r - 1) * (η + y) ^ (r - 2) +
      (2 * c₂ + 6 * c₃ * y + 12 * c₄ * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4)
  let F₃ : ℝ → ℝ := fun y ↦
    a * r * (r - 1) * (r - 2) * (η + y) ^ (r - 3) +
      (6 * c₃ + 24 * c₄ * y + 0 * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4)
  let F₄ : ℝ → ℝ := fun y ↦
    a * r * (r - 1) * (r - 2) * (r - 3) * (η + y) ^ (r - 4) + 24 * c₄
  have hF₀_0 : F₀ 0 = 0 := by
    change a * (η + 0) ^ r + _ = 0
    rw [add_zero]
    linarith
  have hF₁_0 : F₁ 0 = 0 := by
    change a * r * (η + 0) ^ (r - 1) + _ = 0
    rw [add_zero]
    linarith
  have hF₂_0 : F₂ 0 = 0 := by
    change a * r * (r - 1) * (η + 0) ^ (r - 2) + _ = 0
    rw [add_zero]
    linarith
  have hF₃_0 : F₃ 0 = 0 := by
    change a * r * (r - 1) * (r - 2) * (η + 0) ^ (r - 3) + _ = 0
    rw [add_zero]
    linarith
  have hd₀ : ∀ t, 0 < η + t → HasDerivAt F₀ (F₁ t) t := fun t ht ↦ by
    convert hasDerivAt_rpow_poly4 a η r c₀ c₁ c₂ c₃ c₄ t ht using 1
    dsimp only [F₁]
    ring
  have hd₁ : ∀ t, 0 < η + t → HasDerivAt F₁ (F₂ t) t := fun t ht ↦ by
    convert hasDerivAt_rpow_poly4 (a * r) η (r - 1) c₁ (2 * c₂) (3 * c₃) (4 * c₄) 0 t ht using 1
    dsimp only [F₂]
    rw [show r - 1 - 1 = r - 2 by ring]
    ring
  have hd₂ : ∀ t, 0 < η + t → HasDerivAt F₂ (F₃ t) t := fun t ht ↦ by
    convert hasDerivAt_rpow_poly4 (a * r * (r - 1)) η (r - 2) (2 * c₂) (6 * c₃) (12 * c₄) 0 0 t ht
      using 1
    dsimp only [F₃]
    rw [show r - 2 - 1 = r - 3 by ring]
    ring
  have hd₃ : ∀ t, 0 < η + t → HasDerivAt F₃ (F₄ t) t := fun t ht ↦ by
    convert hasDerivAt_rpow_poly4 (a * r * (r - 1) * (r - 2)) η (r - 3) (6 * c₃) (24 * c₄) 0 0 0
      t ht using 1
    dsimp only [F₄]
    rw [show r - 3 - 1 = r - 4 by ring]
    ring
  change 0 < F₀ x
  rcases lt_or_gt_of_ne hx₀ with hx_neg | hx_pos
  · have hIoc : ∀ t ∈ Set.Ioc (-η) 0, 0 < η + t := fun t ht ↦ by linarith [ht.1]
    have h₃ : ∀ t ∈ Set.Ioo (-η) 0, F₃ t < 0 := fun t ht ↦
      neg_of_hasDerivAt_pos_Ioc hF₃_0 (fun s hs ↦ hd₃ s (hIoc s hs)) (h₄_pos_Ioo hx_neg) ht
    have h₂ : ∀ t ∈ Set.Ioo (-η) 0, 0 < F₂ t := fun t ht ↦
      pos_of_hasDerivAt_neg_Ioc hF₂_0 (fun s hs ↦ hd₂ s (hIoc s hs)) h₃ ht
    have h₁ : ∀ t ∈ Set.Ioo (-η) 0, F₁ t < 0 := fun t ht ↦
      neg_of_hasDerivAt_pos_Ioc hF₁_0 (fun s hs ↦ hd₁ s (hIoc s hs)) h₂ ht
    exact pos_of_hasDerivAt_neg_Ioc hF₀_0 (fun s hs ↦ hd₀ s (hIoc s hs)) h₁ ⟨hx, hx_neg⟩
  · have hIci : ∀ t ∈ Set.Ici (0 : ℝ), 0 < η + t := fun t (ht : 0 ≤ t) ↦ by linarith
    have h₃ : ∀ t > 0, 0 < F₃ t := fun t ht ↦
      pos_of_hasDerivAt_pos_Ici hF₃_0 (fun s hs ↦ hd₃ s (hIci s hs)) (h₄_pos_Ici hx_pos) ht
    have h₂ : ∀ t > 0, 0 < F₂ t := fun t ht ↦
      pos_of_hasDerivAt_pos_Ici hF₂_0 (fun s hs ↦ hd₂ s (hIci s hs)) h₃ ht
    have h₁ : ∀ t > 0, 0 < F₁ t := fun t ht ↦
      pos_of_hasDerivAt_pos_Ici hF₁_0 (fun s hs ↦ hd₁ s (hIci s hs)) h₂ ht
    exact pos_of_hasDerivAt_pos_Ici hF₀_0 (fun s hs ↦ hd₀ s (hIci s hs)) h₁ hx_pos

/-! ### Exact two-sided Taylor inequalities -/

/-- Strict third-order Taylor upper bound for $(\eta + x)^r$ when $0 < r < 1$, $\eta > 0$,
$x > -\eta$, and $x \neq 0$. -/
theorem powerShifted_lt_powerTaylorUp {η r x : ℝ} (hη : 0 < η) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hx : -η < x) (hx₀ : x ≠ 0) :
    powerShifted η r x < powerTaylorUp η r x := by
  have h4 : ∀ t, 0 < η + t →
      0 < (-1 : ℝ) * r * (r - 1) * (r - 2) * (r - 3) * (η + t) ^ (r - 4) + 24 * 0 := fun t ht ↦ by
    have h1 : 0 < 1 - r := by linarith
    have h2 : 0 < 2 - r := by linarith
    have h3 : 0 < 3 - r := by linarith
    have hrpow : 0 < (η + t) ^ (r - 4) := Real.rpow_pos_of_pos ht (r - 4)
    rw [show (-1 : ℝ) * r * (r - 1) * (r - 2) * (r - 3) * (η + t) ^ (r - 4) + 24 * 0 =
      r * (1 - r) * (2 - r) * (3 - r) * (η + t) ^ (r - 4) by ring]
    positivity
  have hmain := rpow_poly4_pos_of_iter4 (-1) η r (η ^ r) ((1 / η ^ (1 - r)) * r)
    ((1 / η ^ (2 - r)) * Ring.choose r 2) ((1 / η ^ (3 - r)) * Ring.choose r 3) 0 hη
    (by ring)
    (by rw [rpow_sub_eq_one_div hη.le r 1]; ring)
    (by rw [rpow_sub_eq_one_div hη.le r 2, ring_choose_two]; ring)
    (by rw [rpow_sub_eq_one_div hη.le r 3, ring_choose_three]; ring)
    hx hx₀ (fun _ t ht ↦ h4 t (by linarith)) (fun _ t ht ↦ h4 t (by linarith [ht.1]))
  rw [powerShifted_apply, powerTaylorUp_apply]
  linarith

/-- Third-order Taylor upper bound $f_{\eta,r}(x) \le f_{\eta,r}^{\mathrm{up}}(x)$ for $\eta > 0$,
$0 < r < 1$, and $x > -\eta$. -/
theorem powerShifted_le_powerTaylorUp {η r x : ℝ} (hη : 0 < η) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hx : -η < x) :
    powerShifted η r x ≤ powerTaylorUp η r x := by
  rcases eq_or_ne x 0 with rfl | hx₀
  · simp
  · exact (powerShifted_lt_powerTaylorUp hη hr₀ hr₁ hx hx₀).le

/-- Strict third-order Taylor upper bound for $\log(\rho + x)$ when $\rho > 0$, $x > -\rho$, and
$x \neq 0$. -/
theorem logShifted_lt_logTaylorUp {ρ x : ℝ} (hρ : 0 < ρ) (hx : -ρ < x) (hx₀ : x ≠ 0) :
    logShifted ρ x < logTaylorUp ρ x := by
  let ψ : ℝ → ℝ := fun t ↦ logTaylorUp ρ t - logShifted ρ t
  let ψ' : ℝ → ℝ := fun t ↦ t ^ 3 / (ρ ^ 3 * (ρ + t))
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hd : ∀ t, 0 < ρ + t → HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have hp := (((hasDerivAt_const t (Real.log ρ)).add
      ((hasDerivAt_id t).div_const ρ)).sub
      ((hasDerivAt_pow 2 t).div_const (2 * ρ ^ 2))).add
      ((hasDerivAt_pow 3 t).div_const (3 * ρ ^ 3))
    convert hp.sub (hasDerivAt_shift_log ht) using 1
    · ext y
      simp only [ψ, logTaylorUp_apply, logShifted_apply, Pi.sub_apply, Pi.add_apply, id_eq]
    · have hρ0 : ρ ≠ 0 := hρ.ne'
      have ht0 : ρ + t ≠ 0 := ht.ne'
      change t ^ 3 / (ρ ^ 3 * (ρ + t)) = _
      field_simp
      ring
  suffices 0 < ψ x by linarith
  rcases lt_or_gt_of_ne hx₀ with hx_neg | hx_pos
  · refine pos_of_hasDerivAt_neg_Ioc hψ0 (fun t ht ↦ hd t (by linarith [ht.1])) (fun t ht ↦ ?_)
      ⟨hx, hx_neg⟩
    have ht_pos : 0 < ρ + t := by linarith [ht.1]
    have ht3 : t ^ 3 < 0 := Odd.pow_neg (by decide) ht.2
    exact div_neg_of_neg_of_pos ht3 (by positivity)
  · refine pos_of_hasDerivAt_pos_Ici hψ0
      (fun t (ht : 0 ≤ t) ↦ hd t (by linarith)) (fun t ht ↦ ?_) hx_pos
    have ht_pos : 0 < ρ + t := by linarith
    exact div_pos (by positivity) (by positivity)

/-- Third-order Taylor upper bound $g_\rho(x) \le g_\rho^{\mathrm{up}}(x)$ for $\rho > 0$ and
$x > -\rho$. -/
theorem logShifted_le_logTaylorUp {ρ x : ℝ} (hρ : 0 < ρ) (hx : -ρ < x) :
    logShifted ρ x ≤ logTaylorUp ρ x := by
  rcases eq_or_ne x 0 with rfl | hx₀
  · simp
  · exact (logShifted_lt_logTaylorUp hρ hx hx₀).le

/-- Strict fourth-order Taylor lower bound for $(\eta + x)^r$ on the positive half-line $x > 0$
when $\eta > 0$ and $0 < r < 1$. -/
theorem power_add_gt_quartic_of_pos {η r x : ℝ} (hη : 0 < η) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hx : 0 < x) :
    η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
        (1 / η ^ (3 - r)) * Ring.choose r 3 * x ^ 3 +
        (1 / η ^ (4 - r)) * Ring.choose r 4 * x ^ 4 <
      (η + x) ^ r := by
  have hmain := rpow_poly4_pos_of_iter4 1 η r (-(η ^ r)) (-((1 / η ^ (1 - r)) * r))
    (-((1 / η ^ (2 - r)) * Ring.choose r 2)) (-((1 / η ^ (3 - r)) * Ring.choose r 3))
    (-((1 / η ^ (4 - r)) * Ring.choose r 4)) hη
    (by ring)
    (by rw [rpow_sub_eq_one_div hη.le r 1]; ring)
    (by rw [rpow_sub_eq_one_div hη.le r 2, ring_choose_two]; ring)
    (by rw [rpow_sub_eq_one_div hη.le r 3, ring_choose_three]; ring)
    (by linarith) hx.ne'
    (fun _ t ht ↦ by
      have ht_pos : 0 < η + t := by linarith
      have hpow_lt : η ^ (4 - r) < (η + t) ^ (4 - r) :=
        Real.rpow_lt_rpow hη.le (by linarith) (by linarith)
      have hdiv_lt : 1 / (η + t) ^ (4 - r) < 1 / η ^ (4 - r) :=
        one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hη (4 - r)) hpow_lt
      have hsub_pos : 0 < 1 / η ^ (4 - r) - (η + t) ^ (r - 4) := by
        rw [rpow_sub_eq_one_div ht_pos.le r 4]
        linarith
      have h1 : 0 < 1 - r := by linarith
      have h2 : 0 < 2 - r := by linarith
      have h3 : 0 < 3 - r := by linarith
      rw [ring_choose_four, show
        (1 : ℝ) * r * (r - 1) * (r - 2) * (r - 3) * (η + t) ^ (r - 4) +
            24 * -((1 / η ^ (4 - r)) * (r * (r - 1) * (r - 2) * (r - 3) / 24)) =
          r * (1 - r) * (2 - r) * (3 - r) * (1 / η ^ (4 - r) - (η + t) ^ (r - 4)) by ring]
      positivity)
    (fun hneg ↦ absurd hx (not_lt_of_gt hneg))
  linarith

/-- Fourth-order Taylor lower bound for $(\eta + x)^r$ on $x \ge 0$ when $\eta > 0$ and
$0 < r < 1$. -/
theorem power_add_ge_quartic_of_nonneg {η r x : ℝ} (hη : 0 < η) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hx : 0 ≤ x) :
    η ^ r + (1 / η ^ (1 - r)) * r * x + (1 / η ^ (2 - r)) * Ring.choose r 2 * x ^ 2 +
        (1 / η ^ (3 - r)) * Ring.choose r 3 * x ^ 3 +
        (1 / η ^ (4 - r)) * Ring.choose r 4 * x ^ 4 ≤
      (η + x) ^ r := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · exact (power_add_gt_quartic_of_pos hη hr₀ hr₁ hx_pos).le

/-- Strict piecewise modified Taylor lower bound $f_{\eta,r}^{\mathrm{low}}(x) < f_{\eta,r}(x)$ for
$\eta > 0$, $0 < r < 1$, $m > 1$, $x > -\frac{m - 1}{m}\eta$, and $x \neq 0$. -/
theorem powerTaylorLow_lt_powerShifted {m η r x : ℝ} (hη : 0 < η) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hm : 1 < m) (hx : -(m - 1) / m * η < x) (hx₀ : x ≠ 0) :
    powerTaylorLow m η r x < powerShifted η r x := by
  rcases lt_or_gt_of_ne hx₀ with hx_neg | hx_pos
  · rw [powerTaylorLow_of_neg m η r hx_neg, powerShifted_apply]
    let c := -(m - 1) / m * η
    let c₀ := -(η ^ r)
    let c₁ := -((1 / η ^ (1 - r)) * r)
    let c₂ := -((1 / η ^ (2 - r)) * Ring.choose r 2)
    let c₃ := -((m / η) ^ (3 - r) * Ring.choose r 3)
    let k₀ : ℝ → ℝ := fun y ↦ 1 * (η + y) ^ r + (c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + 0 * y ^ 4)
    let k₁ : ℝ → ℝ := fun y ↦
      r * (η + y) ^ (r - 1) + (c₁ + 2 * c₂ * y + 3 * c₃ * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4)
    let k₂ : ℝ → ℝ := fun y ↦
      r * (r - 1) * (η + y) ^ (r - 2) + (2 * c₂ + 6 * c₃ * y + 0 * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4)
    let k₃ : ℝ → ℝ := fun y ↦ r * (r - 1) * (r - 2) * (η + y) ^ (r - 3) + 6 * c₃
    have hk₀_0 : k₀ 0 = 0 := by simp [k₀, c₀]
    have hk₁_0 : k₁ 0 = 0 := by
      change r * (η + 0) ^ (r - 1) + _ = 0
      rw [add_zero, rpow_sub_eq_one_div hη.le r 1]
      dsimp only [c₁]
      ring
    have hk₂_0 : k₂ 0 = 0 := by
      change r * (r - 1) * (η + 0) ^ (r - 2) + _ = 0
      rw [add_zero, rpow_sub_eq_one_div hη.le r 2]
      dsimp only [c₂]
      rw [ring_choose_two]
      ring
    have hIoc_pos : ∀ t ∈ Set.Ioc c 0, 0 < η + t := fun t ht ↦ by
      have : -η < t := neg_lt_of_cutoff_lt hη hm ht.1
      linarith
    have hd₀ : ∀ t ∈ Set.Ioc c 0, HasDerivAt k₀ (k₁ t) t := fun t ht ↦ by
      convert hasDerivAt_rpow_poly4 1 η r c₀ c₁ c₂ c₃ 0 t (hIoc_pos t ht) using 1
      dsimp only [k₁]
      ring
    have hd₁ : ∀ t ∈ Set.Ioc c 0, HasDerivAt k₁ (k₂ t) t := fun t ht ↦ by
      convert hasDerivAt_rpow_poly4 r η (r - 1) c₁ (2 * c₂) (3 * c₃) 0 0 t (hIoc_pos t ht) using 1
      dsimp only [k₂]
      rw [show r - 1 - 1 = r - 2 by ring]
      ring
    have hd₂ : ∀ t ∈ Set.Ioc c 0, HasDerivAt k₂ (k₃ t) t := fun t ht ↦ by
      convert hasDerivAt_rpow_poly4 (r * (r - 1)) η (r - 2) (2 * c₂) (6 * c₃) 0 0 0 t
        (hIoc_pos t ht) using 1
      dsimp only [k₃]
      rw [show r - 2 - 1 = r - 3 by ring]
      ring
    have hk₃_neg : ∀ t ∈ Set.Ioo c 0, k₃ t < 0 := fun t ht ↦ by
      have hm0 : 0 < m := by linarith
      have hlt : η / m < η + t := div_lt_add_of_cutoff_lt hm0 ht.1
      have hdiv_pos : 0 < η / m := div_pos hη hm0
      have ht_pos : 0 < η + t := hdiv_pos.trans hlt
      have hrpow_lt : (η / m) ^ (3 - r) < (η + t) ^ (3 - r) :=
        Real.rpow_lt_rpow hdiv_pos.le hlt (by linarith)
      have hinv_lt : 1 / (η + t) ^ (3 - r) < 1 / (η / m) ^ (3 - r) :=
        one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hdiv_pos (3 - r)) hrpow_lt
      have hm_div : 1 / (η / m) ^ (3 - r) = (m / η) ^ (3 - r) := by
        rw [one_div, ← Real.inv_rpow hdiv_pos.le, inv_div]
      have hdiff_neg : (η + t) ^ (r - 3) - (m / η) ^ (3 - r) < 0 := by
        rw [rpow_sub_eq_one_div ht_pos.le r 3, ← hm_div]
        linarith
      have h1 : 0 < 1 - r := by linarith
      have h2 : 0 < 2 - r := by linarith
      have hcoeff : 0 < r * (1 - r) * (2 - r) := by positivity
      have hrew : k₃ t = r * (1 - r) * (2 - r) * ((η + t) ^ (r - 3) - (m / η) ^ (3 - r)) := by
        dsimp only [k₃, c₃]
        rw [ring_choose_three]
        ring
      rw [hrew]
      exact mul_neg_of_pos_of_neg hcoeff hdiff_neg
    have h₂_pos : ∀ t ∈ Set.Ioo c 0, 0 < k₂ t := fun t ht ↦
      pos_of_hasDerivAt_neg_Ioc hk₂_0 hd₂ hk₃_neg ht
    have h₁_neg : ∀ t ∈ Set.Ioo c 0, k₁ t < 0 := fun t ht ↦
      neg_of_hasDerivAt_pos_Ioc hk₁_0 hd₁ h₂_pos ht
    have h₀_pos : 0 < k₀ x := pos_of_hasDerivAt_neg_Ioc hk₀_0 hd₀ h₁_neg ⟨hx, hx_neg⟩
    dsimp only [k₀, c₀, c₁, c₂, c₃] at h₀_pos
    linarith
  · rw [powerTaylorLow_of_nonneg m η r hx_pos.le, powerShifted_apply]
    exact power_add_gt_quartic_of_pos hη hr₀ hr₁ hx_pos

/-- Piecewise modified Taylor lower bound $f_{\eta,r}^{\mathrm{low}}(x) \le f_{\eta,r}(x)$ for
$\eta > 0$, $0 < r < 1$, $m > 1$, and $x > -\frac{m - 1}{m}\eta$. -/
theorem powerTaylorLow_le_powerShifted {m η r x : ℝ} (hη : 0 < η) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hm : 1 < m) (hx : -(m - 1) / m * η < x) :
    powerTaylorLow m η r x ≤ powerShifted η r x := by
  rcases eq_or_ne x 0 with rfl | hx₀
  · simp
  · exact (powerTaylorLow_lt_powerShifted hη hr₀ hr₁ hm hx hx₀).le

/-- Two-sided modified Taylor bounds $f_{\eta,r}^{\mathrm{low}}(x) \le f_{\eta,r}(x) \le
f_{\eta,r}^{\mathrm{up}}(x)$ for $\eta > 0$, $0 < r < 1$, $m > 1$, and
$x > -\frac{m - 1}{m}\eta$. -/
theorem powerTaylor_bounds {m η r x : ℝ} (hη : 0 < η) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hm : 1 < m) (hx : -(m - 1) / m * η < x) :
    powerTaylorLow m η r x ≤ powerShifted η r x ∧
      powerShifted η r x ≤ powerTaylorUp η r x :=
  ⟨powerTaylorLow_le_powerShifted hη hr₀ hr₁ hm hx,
    powerShifted_le_powerTaylorUp hη hr₀ hr₁ (neg_lt_of_cutoff_lt hη hm hx)⟩

private lemma hasDerivAt_log_quartic_gap {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < ρ + t) :
    HasDerivAt
      (fun y ↦ Real.log (ρ + y) -
        (Real.log ρ + y / ρ - y ^ 2 / (2 * ρ ^ 2) + y ^ 3 / (3 * ρ ^ 3) - y ^ 4 / (4 * ρ ^ 4)))
      (t ^ 4 / (ρ ^ 4 * (ρ + t))) t := by
  have hp := ((((hasDerivAt_const t (Real.log ρ)).add
    ((hasDerivAt_id t).div_const ρ)).sub
    ((hasDerivAt_pow 2 t).div_const (2 * ρ ^ 2))).add
    ((hasDerivAt_pow 3 t).div_const (3 * ρ ^ 3))).sub
    ((hasDerivAt_pow 4 t).div_const (4 * ρ ^ 4))
  convert (hasDerivAt_shift_log ht).sub hp using 1
  · ext y
    simp only [Pi.sub_apply, Pi.add_apply, id_eq]
  · have hρ0 : ρ ≠ 0 := hρ.ne'
    have ht0 : ρ + t ≠ 0 := ht.ne'
    field_simp
    ring

/-- Strict fourth-order Taylor lower bound for $\log(\rho + x)$ on $x > 0$ when $\rho > 0$. -/
theorem log_add_gt_quartic_of_pos {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + x ^ 3 / (3 * ρ ^ 3) - x ^ 4 / (4 * ρ ^ 4) <
      Real.log (ρ + x) := by
  let u : ℝ → ℝ := fun t ↦ Real.log (ρ + t) -
    (Real.log ρ + t / ρ - t ^ 2 / (2 * ρ ^ 2) + t ^ 3 / (3 * ρ ^ 3) - t ^ 4 / (4 * ρ ^ 4))
  have hu0 : u 0 = 0 := by simp [u]
  have hu_pos : 0 < u x := by
    refine pos_of_hasDerivAt_pos_Ici hu0
      (fun t (ht : 0 ≤ t) ↦ hasDerivAt_log_quartic_gap hρ (by linarith)) (fun t ht ↦ ?_) hx
    have ht_pos : 0 < ρ + t := by linarith
    positivity
  linarith

/-- Fourth-order Taylor lower bound for $\log(\rho + x)$ at nonnegative increments $x \ge 0$ when
$\rho > 0$. -/
theorem log_add_ge_quartic_of_nonneg {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) :
    Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + x ^ 3 / (3 * ρ ^ 3) - x ^ 4 / (4 * ρ ^ 4) ≤
      Real.log (ρ + x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · exact (log_add_gt_quartic_of_pos hρ hx_pos).le

/-- Third-order Taylor upper bound for $\log(\rho + x)$ at nonnegative increments $x \ge 0$ when
$\rho > 0$. -/
theorem log_add_le_cubic_of_nonneg {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) :
    Real.log (ρ + x) ≤
      Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + x ^ 3 / (3 * ρ ^ 3) :=
  logShifted_le_logTaylorUp hρ (by linarith)

/-- Combined fourth-order lower and third-order upper polynomial bounds for $\log(\rho + x)$ when
$\rho > 0$ and $x \ge 0$. -/
theorem log_add_bounds_of_nonneg {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) :
    Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + x ^ 3 / (3 * ρ ^ 3) - x ^ 4 / (4 * ρ ^ 4) ≤
        Real.log (ρ + x) ∧
      Real.log (ρ + x) ≤
        Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + x ^ 3 / (3 * ρ ^ 3) :=
  ⟨log_add_ge_quartic_of_nonneg hρ hx, log_add_le_cubic_of_nonneg hρ hx⟩

/-- Strict piecewise modified Taylor lower bound $g_\rho^{\mathrm{low}}(x) < g_\rho(x)$ for
$\rho > 0$, $m > 1$, $x > -\frac{m - 1}{m}\rho$, and $x \neq 0$. -/
theorem logTaylorLow_lt_logShifted {m ρ x : ℝ} (hρ : 0 < ρ) (hm : 1 < m)
    (hx : -(m - 1) / m * ρ < x) (hx₀ : x ≠ 0) :
    logTaylorLow m ρ x < logShifted ρ x := by
  rcases lt_or_gt_of_ne hx₀ with hx_neg | hx_pos
  · rw [logTaylorLow_of_neg m ρ hx_neg, logShifted_apply]
    let c := -(m - 1) / m * ρ
    let v : ℝ → ℝ := fun t ↦
      Real.log (ρ + t) -
        (Real.log ρ + t / ρ - t ^ 2 / (2 * ρ ^ 2) + m ^ 3 * (t ^ 3 / (3 * ρ ^ 3)))
    let v' : ℝ → ℝ := fun t ↦ t ^ 2 * (ρ - m ^ 3 * (ρ + t)) / (ρ ^ 3 * (ρ + t))
    have hv0 : v 0 = 0 := by simp [v]
    have hd : ∀ t ∈ Set.Ioc c 0, HasDerivAt v (v' t) t := fun t ht ↦ by
      have ht_pos : 0 < ρ + t := by
        have : -ρ < t := neg_lt_of_cutoff_lt hρ hm ht.1
        linarith
      have hp := (((hasDerivAt_const t (Real.log ρ)).add
        ((hasDerivAt_id t).div_const ρ)).sub
        ((hasDerivAt_pow 2 t).div_const (2 * ρ ^ 2))).add
        (((hasDerivAt_pow 3 t).div_const (3 * ρ ^ 3)).const_mul (m ^ 3))
      convert (hasDerivAt_shift_log ht_pos).sub hp using 1
      · ext y
        simp only [v, Pi.sub_apply, Pi.add_apply, id_eq]
      · have hρ0 : ρ ≠ 0 := hρ.ne'
        have ht0 : ρ + t ≠ 0 := ht_pos.ne'
        change t ^ 2 * (ρ - m ^ 3 * (ρ + t)) / (ρ ^ 3 * (ρ + t)) = _
        field_simp
        ring
    have hv_pos : 0 < v x := by
      refine pos_of_hasDerivAt_neg_Ioc hv0 hd (fun t ht ↦ ?_) ⟨hx, hx_neg⟩
      have hm0 : 0 < m := by linarith
      have hlt : ρ / m < ρ + t := div_lt_add_of_cutoff_lt hm0 ht.1
      have ht_pos : 0 < ρ + t := (div_pos hρ hm0).trans hlt
      have hm_mul : ρ < (ρ + t) * m := (div_lt_iff₀ hm0).mp hlt
      have hm2 : 1 < m ^ 2 := by nlinarith
      have hm_cube : m < m ^ 3 := by nlinarith
      have hm3_mul : m * (ρ + t) < m ^ 3 * (ρ + t) :=
        mul_lt_mul_of_pos_right hm_cube ht_pos
      have hnum : t ^ 2 * (ρ - m ^ 3 * (ρ + t)) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_neg ht.2) (by linarith)
      exact div_neg_of_neg_of_pos hnum (by positivity)
    linarith
  · rw [logTaylorLow_of_nonneg m ρ hx_pos.le, logShifted_apply]
    exact log_add_gt_quartic_of_pos hρ hx_pos

/-- Piecewise modified Taylor lower bound $g_\rho^{\mathrm{low}}(x) \le g_\rho(x)$ for $\rho > 0$,
$m > 1$, and $x > -\frac{m - 1}{m}\rho$. -/
theorem logTaylorLow_le_logShifted {m ρ x : ℝ} (hρ : 0 < ρ) (hm : 1 < m)
    (hx : -(m - 1) / m * ρ < x) :
    logTaylorLow m ρ x ≤ logShifted ρ x := by
  rcases eq_or_ne x 0 with rfl | hx₀
  · simp
  · exact (logTaylorLow_lt_logShifted hρ hm hx hx₀).le

/-- Two-sided modified Taylor bounds $g_\rho^{\mathrm{low}}(x) \le g_\rho(x) \le
g_\rho^{\mathrm{up}}(x)$ for $\rho > 0$, $m > 1$, and $x > -\frac{m - 1}{m}\rho$. -/
theorem logTaylor_bounds {m ρ x : ℝ} (hρ : 0 < ρ) (hm : 1 < m)
    (hx : -(m - 1) / m * ρ < x) :
    logTaylorLow m ρ x ≤ logShifted ρ x ∧ logShifted ρ x ≤ logTaylorUp ρ x :=
  ⟨logTaylorLow_le_logShifted hρ hm hx,
    logShifted_le_logTaylorUp hρ (neg_lt_of_cutoff_lt hρ hm hx)⟩

/-- Dropping the nonnegative cubic term on $x \ge 0$ yields the pointwise inequality
$\widetilde{f}_{\eta,r}^{\mathrm{low}}(x) \le f_{\eta,r}^{\mathrm{low}}(x)$ for $\eta > 0$ and
$0 < r < 1$. -/
theorem powerTaylorWeakLow_le_powerTaylorLow {m η r x : ℝ} (hη : 0 < η) (hr₀ : 0 < r)
    (hr₁ : r < 1) :
    powerTaylorWeakLow m η r x ≤ powerTaylorLow m η r x := by
  by_cases hx : 0 ≤ x
  · rw [powerTaylorWeakLow_of_nonneg m η r hx, powerTaylorLow_of_nonneg m η r hx]
    have hc3 : 0 < Ring.choose r 3 := ring_choose_three_pos hr₀ hr₁
    have hterm : 0 ≤ (1 / η ^ (3 - r)) * Ring.choose r 3 * x ^ 3 := by positivity
    linarith
  · simp [hx]

/-- Weaker piecewise lower bound $\widetilde{f}_{\eta,r}^{\mathrm{low}}(x) \le f_{\eta,r}(x)$ for
$\eta > 0$, $0 < r < 1$, $m > 1$, and $x > -\frac{m - 1}{m}\eta$. -/
theorem powerTaylorWeakLow_le_powerShifted {m η r x : ℝ} (hη : 0 < η) (hr₀ : 0 < r) (hr₁ : r < 1)
    (hm : 1 < m) (hx : -(m - 1) / m * η < x) :
    powerTaylorWeakLow m η r x ≤ powerShifted η r x :=
  (powerTaylorWeakLow_le_powerTaylorLow hη hr₀ hr₁).trans
    (powerTaylorLow_le_powerShifted hη hr₀ hr₁ hm hx)

/-- Dropping the nonnegative cubic term on $x \ge 0$ yields the pointwise inequality
$\widetilde{g}_\rho^{\mathrm{low}}(x) \le g_\rho^{\mathrm{low}}(x)$ for $\rho > 0$. -/
theorem logTaylorWeakLow_le_logTaylorLow {m ρ x : ℝ} (hρ : 0 < ρ) :
    logTaylorWeakLow m ρ x ≤ logTaylorLow m ρ x := by
  by_cases hx : 0 ≤ x
  · rw [logTaylorWeakLow_of_nonneg m ρ hx, logTaylorLow_of_nonneg m ρ hx]
    have hterm : 0 ≤ x ^ 3 / (3 * ρ ^ 3) := by positivity
    linarith
  · simp [hx]

/-- Weaker piecewise lower bound $\widetilde{g}_\rho^{\mathrm{low}}(x) \le g_\rho(x)$ for
$\rho > 0$, $m > 1$, and $x > -\frac{m - 1}{m}\rho$. -/
theorem logTaylorWeakLow_le_logShifted {m ρ x : ℝ} (hρ : 0 < ρ) (hm : 1 < m)
    (hx : -(m - 1) / m * ρ < x) :
    logTaylorWeakLow m ρ x ≤ logShifted ρ x :=
  (logTaylorWeakLow_le_logTaylorLow hρ).trans (logTaylorLow_le_logShifted hρ hm hx)

/-! ### Squared-base specializations and remainder bounds -/

/-- Decomposition of `logTaylorWeakLow m ρ x` into its quadratic Taylor prefix plus the piecewise
remainder `xiRemainder m ρ x`. -/
theorem logTaylorWeakLow_eq_add_xiRemainder (m ρ x : ℝ) :
    logTaylorWeakLow m ρ x = Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + xiRemainder m ρ x := by
  by_cases hx : 0 ≤ x
  · simp only [logTaylorWeakLow_of_nonneg m ρ hx, xiRemainder_of_nonneg m ρ hx]
    ring
  · have hx_neg : x < 0 := not_le.mp hx
    simp only [logTaylorWeakLow_of_neg m ρ hx_neg, xiRemainder_of_neg m ρ hx_neg]

/-- Third-order logarithmic upper bound specialized to squared base $\rho = a^2$ ($a > 0$) for
$x > -a^2$. -/
theorem log_sq_add_le {a x : ℝ} (ha : 0 < a) (hx : -a ^ 2 < x) :
    Real.log (a ^ 2 + x) ≤
      2 * Real.log a + x / a ^ 2 - x ^ 2 / (2 * a ^ 4) + x ^ 3 / (3 * a ^ 6) := by
  have hup := logShifted_le_logTaylorUp (sq_pos_of_pos ha) hx
  rw [logShifted_apply, logTaylorUp_apply, Real.log_pow, Nat.cast_ofNat] at hup
  refine hup.trans_eq ?_
  ring

/-- Piecewise logarithmic lower bound specialized to squared base $\rho = a^2$ ($a > 0$, $m > 1$)
for $x > -\frac{m - 1}{m} a^2$. -/
theorem log_sq_add_ge_xiRemainder {m a x : ℝ} (ha : 0 < a) (hm : 1 < m)
    (hx : -(m - 1) / m * a ^ 2 < x) :
    2 * Real.log a + x / a ^ 2 - x ^ 2 / (2 * a ^ 4) + xiRemainder m (a ^ 2) x ≤
      Real.log (a ^ 2 + x) := by
  have hlow := logTaylorWeakLow_le_logShifted (sq_pos_of_pos ha) hm hx
  rw [logTaylorWeakLow_eq_add_xiRemainder, logShifted_apply, Real.log_pow, Nat.cast_ofNat] at hlow
  refine le_trans ?_ hlow
  ring_nf
  exact le_rfl

/-- Decomposition of `powerTaylorWeakLow m (a ^ 2) (p / 2) x` into its quadratic Taylor prefix
plus `psiRemainder m p a x` for $a > 0$ and $m > 0$. -/
theorem powerTaylorWeakLow_sq_eq_add_psiRemainder {m p a x : ℝ} (ha : 0 < a) (hm : 0 < m) :
    powerTaylorWeakLow m (a ^ 2) (p / 2) x =
      a ^ p + (p / 2) * (x / a ^ (2 - p)) + Ring.choose (p / 2) 2 * (x ^ 2 / a ^ (4 - p)) +
        psiRemainder m p a x := by
  have hp0 : (a ^ 2) ^ (p / 2) = a ^ p := by rw [sq_rpow_eq ha.le]; congr 1; ring
  have hp1 : (a ^ 2) ^ (1 - p / 2) = a ^ (2 - p) := by rw [sq_rpow_eq ha.le]; congr 1; ring
  have hp2 : (a ^ 2) ^ (2 - p / 2) = a ^ (4 - p) := by rw [sq_rpow_eq ha.le]; congr 1; ring
  by_cases hx : 0 ≤ x
  · rw [powerTaylorWeakLow_of_nonneg _ _ _ hx, psiRemainder_of_nonneg _ _ _ hx, hp0, hp1, hp2]
    have hp4 : (a ^ 2) ^ (4 - p / 2) = a ^ (8 - p) := by rw [sq_rpow_eq ha.le]; congr 1; ring
    rw [hp4]
    ring
  · have hx_neg : x < 0 := not_le.mp hx
    rw [powerTaylorWeakLow_of_neg _ _ _ hx_neg, psiRemainder_of_neg _ _ _ hx_neg, hp0, hp1, hp2]
    have hp3 : (m / a ^ 2) ^ (3 - p / 2) = m ^ (3 - p / 2) / a ^ (6 - p) := by
      rw [Real.div_rpow hm.le (sq_nonneg a), sq_rpow_eq ha.le]
      congr 2
      ring
    rw [hp3]
    ring

/-- Third-order fractional-power upper bound specialized to squared base $\eta = a^2$ and exponent
$r = p / 2$ for $a > 0$, $0 < p < 1$, and $x > -a^2$. -/
theorem rpow_sq_add_le {a p x : ℝ} (ha : 0 < a) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hx : -a ^ 2 < x) :
    (a ^ 2 + x) ^ (p / 2) ≤
      a ^ p + (p / 2) * (x / a ^ (2 - p)) + Ring.choose (p / 2) 2 * (x ^ 2 / a ^ (4 - p)) +
        Ring.choose (p / 2) 3 * (x ^ 3 / a ^ (6 - p)) := by
  have hup := powerShifted_le_powerTaylorUp (sq_pos_of_pos ha) (by linarith : 0 < p / 2)
    (by linarith : p / 2 < 1) hx
  rw [powerShifted_apply, powerTaylorUp_apply] at hup
  refine hup.trans_eq ?_
  simp only [sq_rpow_eq ha.le]
  rw [show 2 * (p / 2) = p by ring, show 2 * (1 - p / 2) = 2 - p by ring,
    show 2 * (2 - p / 2) = 4 - p by ring, show 2 * (3 - p / 2) = 6 - p by ring]
  ring

/-- Piecewise fractional-power lower bound specialized to squared base $\eta = a^2$ and exponent
$r = p / 2$ for $a > 0$, $0 < p < 1$, $m > 1$, and $x > -\frac{m - 1}{m} a^2$. -/
theorem rpow_sq_add_ge_psiRemainder {m a p x : ℝ} (ha : 0 < a) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hm : 1 < m) (hx : -(m - 1) / m * a ^ 2 < x) :
    a ^ p + (p / 2) * (x / a ^ (2 - p)) + Ring.choose (p / 2) 2 * (x ^ 2 / a ^ (4 - p)) +
        psiRemainder m p a x ≤
      (a ^ 2 + x) ^ (p / 2) := by
  have hm0 : 0 < m := by linarith
  have hlow := powerTaylorWeakLow_le_powerShifted (sq_pos_of_pos ha) (by linarith : 0 < p / 2)
    (by linarith : p / 2 < 1) hm hx
  rwa [powerTaylorWeakLow_sq_eq_add_psiRemainder ha hm0, powerShifted_apply] at hlow

/-- The logarithmic remainder $\xi_\rho(x)$ is everywhere nonpositive when $\rho > 0$ and
$m \ge 0$. -/
theorem xiRemainder_nonpos {m ρ : ℝ} (hρ : 0 < ρ) (hm : 0 ≤ m) (x : ℝ) :
    xiRemainder m ρ x ≤ 0 := by
  by_cases hx : 0 ≤ x
  · rw [xiRemainder_of_nonneg m ρ hx, neg_div, neg_nonpos]
    positivity
  · have hx_neg : x < 0 := not_le.mp hx
    rw [xiRemainder_of_neg m ρ hx_neg]
    have hx3 : x ^ 3 < 0 := Odd.pow_neg (by decide) hx_neg
    have hdiv : x ^ 3 / (3 * ρ ^ 3) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx3.le (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hdiv

/-- The fractional-power remainder $\Psi_\rho(x)$ is everywhere nonpositive when $a > 0$,
$0 < p < 1$, and $m \ge 0$. -/
theorem psiRemainder_nonpos {m p a : ℝ} (ha : 0 < a) (hp₀ : 0 < p) (hp₁ : p < 1) (hm : 0 ≤ m)
    (x : ℝ) :
    psiRemainder m p a x ≤ 0 := by
  by_cases hx : 0 ≤ x
  · rw [psiRemainder_of_nonneg m p a hx]
    have hc4 : Ring.choose (p / 2) 4 < 0 := ring_choose_half_four_neg hp₀ (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg hc4.le (by positivity)
  · have hx_neg : x < 0 := not_le.mp hx
    rw [psiRemainder_of_neg m p a hx_neg]
    have hc3 : 0 < Ring.choose (p / 2) 3 := ring_choose_half_three_pos hp₀ (by linarith)
    have hx3 : x ^ 3 < 0 := Odd.pow_neg (by decide) hx_neg
    have hnum : m ^ (3 - p / 2) * x ^ 3 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hm _) hx3.le
    have hdiv : m ^ (3 - p / 2) * x ^ 3 / a ^ (6 - p) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum (Real.rpow_nonneg ha.le _)
    exact mul_nonpos_of_nonneg_of_nonpos hc3.le hdiv

/-- Pointwise absolute-value domination of `xiRemainder m ρ x` by $|x|^3$ and $x^4$ for $\rho > 0$
and $m \ge 0$. -/
theorem abs_xiRemainder_le {m ρ : ℝ} (hρ : 0 < ρ) (hm : 0 ≤ m) (x : ℝ) :
    |xiRemainder m ρ x| ≤ m ^ 3 / (3 * ρ ^ 3) * |x| ^ 3 + 1 / (4 * ρ ^ 4) * x ^ 4 := by
  rw [abs_of_nonpos (xiRemainder_nonpos hρ hm x)]
  by_cases hx : 0 ≤ x
  · rw [xiRemainder_of_nonneg m ρ hx]
    have h1 : 0 ≤ m ^ 3 / (3 * ρ ^ 3) * |x| ^ 3 := by positivity
    linarith [show -(-x ^ 4 / (4 * ρ ^ 4)) = 1 / (4 * ρ ^ 4) * x ^ 4 by ring]
  · have hx_neg : x < 0 := not_le.mp hx
    rw [xiRemainder_of_neg m ρ hx_neg, abs_of_neg hx_neg]
    have h2 : 0 ≤ 1 / (4 * ρ ^ 4) * x ^ 4 := by positivity
    linarith [show -(m ^ 3 * (x ^ 3 / (3 * ρ ^ 3))) = m ^ 3 / (3 * ρ ^ 3) * (-x) ^ 3 by ring]

/-- Pointwise absolute-value domination of `xiRemainder m (a ^ 2) x` for $a > 0$ and $m \ge 0$. -/
theorem abs_xiRemainder_sq_le {m a : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (x : ℝ) :
    |xiRemainder m (a ^ 2) x| ≤
      m ^ 3 / (3 * a ^ 6) * |x| ^ 3 + 1 / (4 * a ^ 8) * x ^ 4 := by
  refine (abs_xiRemainder_le (sq_pos_of_pos ha) hm x).trans_eq ?_
  ring

/-- Pointwise absolute-value domination of `psiRemainder m p a x` under the $p$-moment parameter
regime $a > 0$, $0 < p < 1$, and $m > 1$. -/
theorem abs_psiRemainder_le {m p a : ℝ} (ha : 0 < a) (hp₀ : 0 < p) (hp₁ : p < 1) (hm : 1 < m)
    (x : ℝ) :
    |psiRemainder m p a x| ≤
      |Ring.choose (p / 2) 3| * m ^ (3 - p / 2) * (|x| ^ 3 / a ^ (6 - p)) +
        |Ring.choose (p / 2) 4| * (x ^ 4 / a ^ (8 - p)) := by
  have hm0 : 0 ≤ m := by linarith
  rw [abs_of_nonpos (psiRemainder_nonpos ha hp₀ hp₁ hm0 x),
    abs_of_pos (ring_choose_half_three_pos hp₀ (by linarith)),
    abs_of_neg (ring_choose_half_four_neg hp₀ (by linarith))]
  by_cases hx : 0 ≤ x
  · rw [psiRemainder_of_nonneg m p a hx]
    have hc3 : 0 < Ring.choose (p / 2) 3 := ring_choose_half_three_pos hp₀ (by linarith)
    have h1 : 0 ≤ Ring.choose (p / 2) 3 * m ^ (3 - p / 2) * (|x| ^ 3 / a ^ (6 - p)) := by
      positivity
    linarith
  · have hx_neg : x < 0 := not_le.mp hx
    rw [psiRemainder_of_neg m p a hx_neg, abs_of_neg hx_neg]
    have hc4 : Ring.choose (p / 2) 4 < 0 := ring_choose_half_four_neg hp₀ (by linarith)
    have h2 : 0 ≤ -Ring.choose (p / 2) 4 * (x ^ 4 / a ^ (8 - p)) :=
      mul_nonneg (by linarith) (by positivity)
    linarith [show -(Ring.choose (p / 2) 3 * (m ^ (3 - p / 2) * x ^ 3 / a ^ (6 - p))) =
      Ring.choose (p / 2) 3 * m ^ (3 - p / 2) * ((-x) ^ 3 / a ^ (6 - p)) by ring]

/-- Explicit polynomial-coefficient form of `abs_psiRemainder_le` for $a > 0$, $0 < p < 1$, and
$m > 1$. -/
theorem abs_psiRemainder_le_explicit {m p a : ℝ} (ha : 0 < a) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hm : 1 < m) (x : ℝ) :
    |psiRemainder m p a x| ≤
      p * (2 - p) * (4 - p) / 48 * m ^ (3 - p / 2) * (|x| ^ 3 / a ^ (6 - p)) +
        p * (2 - p) * (4 - p) * (6 - p) / 384 * (x ^ 4 / a ^ (8 - p)) := by
  refine (abs_psiRemainder_le ha hp₀ hp₁ hm x).trans_eq ?_
  rw [abs_of_pos (ring_choose_half_three_pos hp₀ (by linarith)),
    abs_of_neg (ring_choose_half_four_neg hp₀ (by linarith)),
    ring_choose_half_three, ring_choose_half_four]
  ring

/-! ### Sharpness and non-vacuity benchmarks -/

/-- On the entire negative interval $(-\rho, 0)$, the unmodified fourth-order Taylor polynomial of
$\log(\rho + x)$ strictly overestimates $\log(\rho + x)$, showing why the cubic coefficient must be
modified for $x < 0$. -/
theorem unmodified_log_quartic_gt_of_neg {ρ x : ℝ} (hρ : 0 < ρ) (hx_gt : -ρ < x) (hx_lt : x < 0) :
    Real.log (ρ + x) <
      Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + x ^ 3 / (3 * ρ ^ 3) - x ^ 4 / (4 * ρ ^ 4) := by
  let u : ℝ → ℝ := fun t ↦ Real.log (ρ + t) -
    (Real.log ρ + t / ρ - t ^ 2 / (2 * ρ ^ 2) + t ^ 3 / (3 * ρ ^ 3) - t ^ 4 / (4 * ρ ^ 4))
  have hu0 : u 0 = 0 := by simp [u]
  have hu_neg : u x < 0 := by
    refine neg_of_hasDerivAt_pos_Ioc hu0
      (fun t ht ↦ hasDerivAt_log_quartic_gap hρ (by linarith [ht.1])) (fun t ht ↦ ?_)
      ⟨hx_gt, hx_lt⟩
    have ht_pos : 0 < ρ + t := by linarith [ht.1]
    have ht4 : 0 < t ^ 4 := Even.pow_pos (by decide) ht.2.ne
    exact div_pos ht4 (by positivity)
  linarith

/-- Sharpness of the left cutoff $x > -\frac{m - 1}{m}\rho$ in `logTaylorLow_le_logShifted`: for
every $\rho > 0$ and every fixed $m > 1$, there exists $x \in (-\rho, 0)$ (sufficiently close to
$-\rho$) where $g_\rho(x) < g_\rho^{\mathrm{low}}(x)$. -/
theorem exists_logShifted_lt_logTaylorLow_of_neg {m ρ : ℝ} (hρ : 0 < ρ) (hm : 1 < m) :
    ∃ x, -ρ < x ∧ x < 0 ∧ logShifted ρ x < logTaylorLow m ρ x := by
  let B := 2 + m ^ 3
  have hB_pos : 0 < B := by
    change 0 < 2 + m ^ 3
    have : 0 < m := by linarith
    positivity
  let x := -ρ + ρ * Real.exp (-B)
  have hexp_pos : 0 < Real.exp (-B) := Real.exp_pos (-B)
  have hexp_lt : Real.exp (-B) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx_gt : -ρ < x := by change -ρ < -ρ + ρ * Real.exp (-B); linarith [mul_pos hρ hexp_pos]
  have hx_lt : x < 0 := by change -ρ + ρ * Real.exp (-B) < 0; nlinarith
  refine ⟨x, hx_gt, hx_lt, ?_⟩
  rw [logShifted_apply, logTaylorLow_of_neg m ρ hx_lt]
  have hlog : Real.log (ρ + x) = Real.log ρ - B := by
    have hadd : ρ + x = ρ * Real.exp (-B) := by dsimp only [x]; ring
    rw [hadd, Real.log_mul hρ.ne' hexp_pos.ne', Real.log_exp]
    ring
  let u := x / ρ
  have hu_neg : u < 0 := div_neg_of_neg_of_pos hx_lt hρ
  have hu_gt : -1 < u := by
    change -1 < x / ρ
    rw [lt_div_iff₀ hρ]
    linarith
  have hu2 : u ^ 2 < 1 := by nlinarith
  have hu3 : -1 < u ^ 3 := by nlinarith
  have hm3_pos : 0 < m ^ 3 := by
    have : 0 < m := by linarith
    positivity
  have hpoly : Real.log ρ - B <
      Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + m ^ 3 * (x ^ 3 / (3 * ρ ^ 3)) := by
    have hrew : Real.log ρ + x / ρ - x ^ 2 / (2 * ρ ^ 2) + m ^ 3 * (x ^ 3 / (3 * ρ ^ 3)) =
        Real.log ρ + u - u ^ 2 / 2 + m ^ 3 * u ^ 3 / 3 := by
      dsimp only [u]
      have hρ0 : ρ ≠ 0 := hρ.ne'
      field_simp
    rw [hrew]
    change Real.log ρ - (2 + m ^ 3) < _
    nlinarith
  linarith

/-- Sharpness of the left cutoff $x > -\frac{m - 1}{m}\eta$ in `powerTaylorLow_le_powerShifted`:
at $\eta = 1$, $r = 1 / 2 \in (0, 1)$, $m = 25 / 16 > 1$, and $x = -24 / 25 \in (-1, 0)$ (which
violates only $-\frac{m - 1}{m}\eta = -9 / 25 < x$), the inequality
$f_{\eta,r}^{\mathrm{low}}(x) \le f_{\eta,r}(x)$ fails strictly. -/
theorem not_powerTaylorLow_le_powerShifted_without_cutoff :
    ∃ (m η r x : ℝ), 0 < η ∧ 0 < r ∧ r < 1 ∧ 1 < m ∧ -η < x ∧
      powerShifted η r x < powerTaylorLow m η r x := by
  refine ⟨25 / 16, 1, 1 / 2, -24 / 25, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  rw [powerShifted_apply, powerTaylorLow_of_neg _ _ _ (by norm_num : (-24 / 25 : ℝ) < 0)]
  have hshift : (1 + (-24 / 25 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 5 := by
    rw [show (1 + (-24 / 25 : ℝ)) = (1 / 5 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 5)]
    norm_num
  have hm_pow : ((25 / 16 : ℝ) / 1) ^ (3 - (1 / 2 : ℝ)) = 3125 / 1024 := by
    rw [show ((25 / 16 : ℝ) / 1) = (5 / 4 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 5 / 4),
      show (2 : ℕ) * (3 - (1 / 2 : ℝ)) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hshift, hm_pow, ring_choose_two, ring_choose_three]
  simp only [Real.one_rpow]
  norm_num

end Papers.arxiv_2608_09756
