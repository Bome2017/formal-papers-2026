module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "A $(\log n)^{1/4}$ Bound for
   the Komlós Problem", arXiv:2609.08885, https://arxiv.org/abs/2609.08885. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Weighted Fourth-Derivative Estimate and Even Taylor Remainder

This module formalizes the uniform weighted fourth-derivative estimate and explicit admissible
constants for exponential sums of quadratic polynomials, together with the fourth-order Taylor
upper bound for smooth even functions, under standard Lean axioms.

Given nonnegative weights $\omega_a$ with $\sum_a \omega_a \le \sigma$ and real coefficients
satisfying $|p_a| \le P_0$ and $0 \le q_a \le Q_0$, we study the smooth increment
$$J(t) = \sum_a \omega_a \bigl(e^{p_a t - q_a t^2} - 1\bigr)$$
and prove that on $|t| \le h_b(\sigma, P_0, Q_0)$ the fourth derivative of $e^{J(t)}$ is bounded
in absolute value by $C_4(\sigma, P_0, Q_0) \sum_a \omega_a (p_a^2 + q_a)$, with explicit
nonnegative constants depending only on $(\sigma, P_0, Q_0)$.

## Main declarations

* `Papers.arxiv_2609_08885.fourthHb`, `Papers.arxiv_2609_08885.fourthC4` (and auxiliary
  constants `fourthD0`, `fourthA0`, `fourthL2`, `fourthM1`, `fourthM2`, `fourthB2`, `fourthB3`,
  `fourthB4`, `fourthC1`): explicit step-size radius $h_b$ and fourth-derivative constant $C_4$.
* `Papers.arxiv_2609_08885.quadExpSum`: the weighted quadratic-exponential increment $J(t)$.
* `Papers.arxiv_2609_08885.iteratedDeriv_one_exp_quad`,
  `Papers.arxiv_2609_08885.iteratedDeriv_two_exp_quad`,
  `Papers.arxiv_2609_08885.iteratedDeriv_three_exp_quad`,
  `Papers.arxiv_2609_08885.iteratedDeriv_four_exp_quad`: exact first four derivatives of
  $t \mapsto e^{p t - q t^2}$.
* `Papers.arxiv_2609_08885.iteratedDeriv_two_exp_quadExpSum_zero`,
  `Papers.arxiv_2609_08885.iteratedDeriv_four_exp_quadExpSum`: exact second derivative at $0$
  and fourth derivative of the outer exponential $t \mapsto e^{J(t)}$.
* `Papers.arxiv_2609_08885.abs_iteratedDeriv_four_exp_quadExpSum_le`,
  `Papers.arxiv_2609_08885.exists_weighted_fourth_deriv_bound`: the uniform weighted
  fourth-derivative bound $|(e^J)^{(4)}(t)| \le C_4 \sum_a \omega_a (p_a^2 + q_a)$ for
  $|t| \le h_b$.
* `Papers.arxiv_2609_08885.iteratedDeriv_odd_zero_of_even`,
  `Papers.arxiv_2609_08885.deriv_zero_of_even`,
  `Papers.arxiv_2609_08885.iteratedDeriv_three_zero_of_even`,
  `Papers.arxiv_2609_08885.even_four_taylor_upper_bound`,
  `Papers.arxiv_2609_08885.even_four_taylor_upper_bound_abs`: vanishing of odd derivatives at $0$
  and fourth-order Taylor upper bound for $C^4$ even functions normalized by $F(0) = 1$.

## Source correspondence

Anchored to `arXiv:2609.08885`:

* `appendices/derivatives.tex`:
  `fourthD0`, `fourthHb`, `fourthA0`, `fourthL2`, `fourthM1`, `fourthM2`, `fourthB2`, `fourthB3`,
  `fourthB4`, `fourthC1`, `fourthC4`, `fourthHb_pos`, `fourthHb_le_one`, `fourthC4_nonneg`,
  `fourthC4_pos`, `fourthC4_pos_of_right`.
* `appendices/derivatives.tex`: `hasDerivAt_exp_quad`,
  `iteratedDeriv_one_exp_quad`, `iteratedDeriv_two_exp_quad`, `iteratedDeriv_three_exp_quad`,
  `iteratedDeriv_four_exp_quad`.
* `appendices/derivatives.tex`: `iteratedDeriv_four_exp_quadExpSum`
  (together with `iteratedDeriv_two_exp_quadExpSum_zero` used for `\label{eq:second-direct}`).
* `sections/local-estimate.tex` and
  `appendices/derivatives.tex`: `abs_iteratedDeriv_four_exp_quadExpSum_le`,
  `exists_weighted_fourth_deriv_bound`.
* `sections/local-estimate.tex` (even Taylor expansion step in `\label{thm:local-estimate}`):
  `iteratedDeriv_odd_zero_of_even`, `deriv_zero_of_even`, `iteratedDeriv_three_zero_of_even`,
  `even_four_taylor_upper_bound`, `even_four_taylor_upper_bound_abs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08885

/-! ### Explicit constants for the uniform fourth-derivative estimate -/

/-- Combined linear-quadratic bound $D_0 = P_0 + Q_0$ for the inner exponent $p t - q t^2$. -/
def fourthD0 (P₀ Q₀ : ℝ) : ℝ := P₀ + Q₀

theorem fourthD0_def (P₀ Q₀ : ℝ) : fourthD0 P₀ Q₀ = P₀ + Q₀ := rfl

/-- Admissible interval radius $h_b = (1 + D_0 + 3 \sigma D_0)^{-1}$ on which both inner and outer
exponents stay bounded in magnitude by $1$. -/
noncomputable def fourthHb (σ P₀ Q₀ : ℝ) : ℝ :=
  (1 + fourthD0 P₀ Q₀ + 3 * σ * fourthD0 P₀ Q₀)⁻¹

theorem fourthHb_def (σ P₀ Q₀ : ℝ) :
    fourthHb σ P₀ Q₀ = (1 + fourthD0 P₀ Q₀ + 3 * σ * fourthD0 P₀ Q₀)⁻¹ := rfl

/-- Uniform bound $A_0 = P_0 + 2 Q_0$ on the inner derivative factor $a(t) = p - 2 q t$ when
$|t| \le 1$. -/
def fourthA0 (P₀ Q₀ : ℝ) : ℝ := P₀ + 2 * Q₀

theorem fourthA0_def (P₀ Q₀ : ℝ) : fourthA0 P₀ Q₀ = P₀ + 2 * Q₀ := rfl

/-- Quadratic factor $L_2 = 2 + 8 Q_0$ bounding $(p - 2 q t)^2 \le L_2 (p^2 + q)$ for $|t| \le 1$
and $0 \le q \le Q_0$. -/
def fourthL2 (Q₀ : ℝ) : ℝ := 2 + 8 * Q₀

theorem fourthL2_def (Q₀ : ℝ) : fourthL2 Q₀ = 2 + 8 * Q₀ := rfl

/-- Uniform magnitude bound $m_1 = 3 \sigma A_0$ for the first derivative $J'(t)$. -/
def fourthM1 (σ P₀ Q₀ : ℝ) : ℝ := 3 * σ * fourthA0 P₀ Q₀

theorem fourthM1_def (σ P₀ Q₀ : ℝ) : fourthM1 σ P₀ Q₀ = 3 * σ * fourthA0 P₀ Q₀ := rfl

/-- Uniform magnitude bound $m_2 = 3 \sigma (A_0^2 + 2 Q_0)$ for the second derivative $J''(t)$. -/
def fourthM2 (σ P₀ Q₀ : ℝ) : ℝ := 3 * σ * (fourthA0 P₀ Q₀ ^ 2 + 2 * Q₀)

theorem fourthM2_def (σ P₀ Q₀ : ℝ) :
    fourthM2 σ P₀ Q₀ = 3 * σ * (fourthA0 P₀ Q₀ ^ 2 + 2 * Q₀) := rfl

/-- Weighted-energy coefficient $b_2 = 3 (L_2 + 2)$ bounding $|J''(t)| \le b_2 W$. -/
def fourthB2 (Q₀ : ℝ) : ℝ := 3 * (fourthL2 Q₀ + 2)

theorem fourthB2_def (Q₀ : ℝ) : fourthB2 Q₀ = 3 * (fourthL2 Q₀ + 2) := rfl

/-- Weighted-energy coefficient $b_3 = 3 A_0 (L_2 + 6)$ bounding $|J'''(t)| \le b_3 W$. -/
def fourthB3 (P₀ Q₀ : ℝ) : ℝ := 3 * fourthA0 P₀ Q₀ * (fourthL2 Q₀ + 6)

theorem fourthB3_def (P₀ Q₀ : ℝ) :
    fourthB3 P₀ Q₀ = 3 * fourthA0 P₀ Q₀ * (fourthL2 Q₀ + 6) := rfl

/-- Weighted-energy coefficient $b_4 = 3 ((A_0^2 + 12 Q_0) L_2 + 12 Q_0)$ bounding
$|J^{(4)}(t)| \le b_4 W$. -/
def fourthB4 (P₀ Q₀ : ℝ) : ℝ :=
  3 * ((fourthA0 P₀ Q₀ ^ 2 + 12 * Q₀) * fourthL2 Q₀ + 12 * Q₀)

theorem fourthB4_def (P₀ Q₀ : ℝ) :
    fourthB4 P₀ Q₀ = 3 * ((fourthA0 P₀ Q₀ ^ 2 + 12 * Q₀) * fourthL2 Q₀ + 12 * Q₀) := rfl

/-- Weighted Cauchy-Schwarz coefficient $c_1 = 9 \sigma L_2$ bounding $J'(t)^2 \le c_1 W$. -/
def fourthC1 (σ Q₀ : ℝ) : ℝ := 9 * σ * fourthL2 Q₀

theorem fourthC1_def (σ Q₀ : ℝ) : fourthC1 σ Q₀ = 9 * σ * fourthL2 Q₀ := rfl

/-- Explicit fourth-derivative constant
$C_4 = 3 (b_4 + 4 m_1 b_3 + 3 m_2 b_2 + 6 m_1^2 b_2 + c_1 m_1^2)$. -/
def fourthC4 (σ P₀ Q₀ : ℝ) : ℝ :=
  3 * (fourthB4 P₀ Q₀ + 4 * fourthM1 σ P₀ Q₀ * fourthB3 P₀ Q₀ +
    3 * fourthM2 σ P₀ Q₀ * fourthB2 Q₀ + 6 * fourthM1 σ P₀ Q₀ ^ 2 * fourthB2 Q₀ +
    fourthC1 σ Q₀ * fourthM1 σ P₀ Q₀ ^ 2)

theorem fourthC4_def (σ P₀ Q₀ : ℝ) :
    fourthC4 σ P₀ Q₀ =
      3 * (fourthB4 P₀ Q₀ + 4 * fourthM1 σ P₀ Q₀ * fourthB3 P₀ Q₀ +
        3 * fourthM2 σ P₀ Q₀ * fourthB2 Q₀ + 6 * fourthM1 σ P₀ Q₀ ^ 2 * fourthB2 Q₀ +
        fourthC1 σ Q₀ * fourthM1 σ P₀ Q₀ ^ 2) := rfl

/-- For nonnegative $P_0, Q_0$, the combined bound $D_0$ is nonnegative. -/
theorem fourthD0_nonneg {P₀ Q₀ : ℝ} (hP₀ : 0 ≤ P₀) (hQ₀ : 0 ≤ Q₀) :
    0 ≤ fourthD0 P₀ Q₀ := by
  rw [fourthD0_def]
  linarith

/-- For nonnegative $\sigma, P_0, Q_0$, the admissible radius $h_b$ is strictly positive. -/
theorem fourthHb_pos {σ P₀ Q₀ : ℝ} (hσ : 0 ≤ σ) (hP₀ : 0 ≤ P₀) (hQ₀ : 0 ≤ Q₀) :
    0 < fourthHb σ P₀ Q₀ := by
  rw [fourthHb_def]
  have hD₀ : 0 ≤ fourthD0 P₀ Q₀ := fourthD0_nonneg hP₀ hQ₀
  have hden : 0 < 1 + fourthD0 P₀ Q₀ + 3 * σ * fourthD0 P₀ Q₀ := by positivity
  exact inv_pos.mpr hden

/-- For nonnegative $\sigma, P_0, Q_0$, the admissible radius $h_b$ is nonnegative. -/
theorem fourthHb_nonneg {σ P₀ Q₀ : ℝ} (hσ : 0 ≤ σ) (hP₀ : 0 ≤ P₀) (hQ₀ : 0 ≤ Q₀) :
    0 ≤ fourthHb σ P₀ Q₀ :=
  (fourthHb_pos hσ hP₀ hQ₀).le

/-- For nonnegative $\sigma, P_0, Q_0$, the admissible radius satisfies $h_b \le 1$. -/
theorem fourthHb_le_one {σ P₀ Q₀ : ℝ} (hσ : 0 ≤ σ) (hP₀ : 0 ≤ P₀) (hQ₀ : 0 ≤ Q₀) :
    fourthHb σ P₀ Q₀ ≤ 1 := by
  rw [fourthHb_def]
  have hD₀ : 0 ≤ fourthD0 P₀ Q₀ := fourthD0_nonneg hP₀ hQ₀
  have h_prod : 0 ≤ 3 * σ * fourthD0 P₀ Q₀ := by positivity
  exact inv_le_one_of_one_le₀ (by linarith)

/-- For nonnegative $P_0, Q_0$, the linear derivative bound $A_0$ is nonnegative. -/
theorem fourthA0_nonneg {P₀ Q₀ : ℝ} (hP₀ : 0 ≤ P₀) (hQ₀ : 0 ≤ Q₀) :
    0 ≤ fourthA0 P₀ Q₀ := by
  rw [fourthA0_def]
  linarith

/-- For nonnegative $Q_0$, the quadratic factor $L_2 = 2 + 8 Q_0$ is strictly positive. -/
theorem fourthL2_pos {Q₀ : ℝ} (hQ₀ : 0 ≤ Q₀) : 0 < fourthL2 Q₀ := by
  rw [fourthL2_def]
  linarith

/-- For nonnegative $Q_0$, the quadratic factor $L_2$ is nonnegative. -/
theorem fourthL2_nonneg {Q₀ : ℝ} (hQ₀ : 0 ≤ Q₀) : 0 ≤ fourthL2 Q₀ :=
  (fourthL2_pos hQ₀).le

/-- For nonnegative $\sigma, P_0, Q_0$, the constant $m_1$ is nonnegative. -/
theorem fourthM1_nonneg {σ P₀ Q₀ : ℝ} (hσ : 0 ≤ σ) (hP₀ : 0 ≤ P₀) (hQ₀ : 0 ≤ Q₀) :
    0 ≤ fourthM1 σ P₀ Q₀ := by
  rw [fourthM1_def]
  have hA₀ : 0 ≤ fourthA0 P₀ Q₀ := fourthA0_nonneg hP₀ hQ₀
  positivity

/-- For nonnegative $\sigma, Q_0$ and any $P_0$, the constant $m_2$ is nonnegative. -/
theorem fourthM2_nonneg {σ P₀ Q₀ : ℝ} (hσ : 0 ≤ σ) (hQ₀ : 0 ≤ Q₀) :
    0 ≤ fourthM2 σ P₀ Q₀ := by
  rw [fourthM2_def]
  positivity

/-- For nonnegative $Q_0$, the constant $b_2$ is strictly positive. -/
theorem fourthB2_pos {Q₀ : ℝ} (hQ₀ : 0 ≤ Q₀) : 0 < fourthB2 Q₀ := by
  rw [fourthB2_def]
  have hL₂ : 0 < fourthL2 Q₀ := fourthL2_pos hQ₀
  linarith

/-- For nonnegative $Q_0$, the constant $b_2$ is nonnegative. -/
theorem fourthB2_nonneg {Q₀ : ℝ} (hQ₀ : 0 ≤ Q₀) : 0 ≤ fourthB2 Q₀ :=
  (fourthB2_pos hQ₀).le

/-- For nonnegative $P_0, Q_0$, the constant $b_3$ is nonnegative. -/
theorem fourthB3_nonneg {P₀ Q₀ : ℝ} (hP₀ : 0 ≤ P₀) (hQ₀ : 0 ≤ Q₀) :
    0 ≤ fourthB3 P₀ Q₀ := by
  rw [fourthB3_def]
  have hA₀ : 0 ≤ fourthA0 P₀ Q₀ := fourthA0_nonneg hP₀ hQ₀
  have hL₂ : 0 ≤ fourthL2 Q₀ := fourthL2_nonneg hQ₀
  positivity

/-- For nonnegative $Q_0$ and any $P_0$, the constant $b_4$ is nonnegative. -/
theorem fourthB4_nonneg {P₀ Q₀ : ℝ} (hQ₀ : 0 ≤ Q₀) :
    0 ≤ fourthB4 P₀ Q₀ := by
  rw [fourthB4_def]
  have hL₂ : 0 ≤ fourthL2 Q₀ := fourthL2_nonneg hQ₀
  positivity

/-- For nonnegative $\sigma, Q_0$, the constant $c_1$ is nonnegative. -/
theorem fourthC1_nonneg {σ Q₀ : ℝ} (hσ : 0 ≤ σ) (hQ₀ : 0 ≤ Q₀) :
    0 ≤ fourthC1 σ Q₀ := by
  rw [fourthC1_def]
  have hL₂ : 0 ≤ fourthL2 Q₀ := fourthL2_nonneg hQ₀
  positivity

/-- For nonnegative $\sigma, P_0, Q_0$, the fourth-derivative constant $C_4$ is nonnegative. -/
theorem fourthC4_nonneg {σ P₀ Q₀ : ℝ} (hσ : 0 ≤ σ) (hP₀ : 0 ≤ P₀) (hQ₀ : 0 ≤ Q₀) :
    0 ≤ fourthC4 σ P₀ Q₀ := by
  rw [fourthC4_def]
  have hb₂ := fourthB2_nonneg hQ₀
  have hb₃ := fourthB3_nonneg hP₀ hQ₀
  have hb₄ := fourthB4_nonneg (P₀ := P₀) hQ₀
  have hm₁ := fourthM1_nonneg hσ hP₀ hQ₀
  have hm₂ := fourthM2_nonneg (P₀ := P₀) hσ hQ₀
  have hc₁ := fourthC1_nonneg hσ hQ₀
  positivity

/-- When $\sigma \ge 0$, $P_0 > 0$, and $Q_0 \ge 0$, the constant $C_4$ is strictly positive. -/
theorem fourthC4_pos {σ P₀ Q₀ : ℝ} (hσ : 0 ≤ σ) (hP₀ : 0 < P₀) (hQ₀ : 0 ≤ Q₀) :
    0 < fourthC4 σ P₀ Q₀ := by
  rw [fourthC4_def]
  have hA₀ : 0 < fourthA0 P₀ Q₀ := by rw [fourthA0_def]; linarith
  have hL₂ : 0 < fourthL2 Q₀ := fourthL2_pos hQ₀
  have hb₄_pos : 0 < fourthB4 P₀ Q₀ := by
    rw [fourthB4_def]
    have hsq : 0 < fourthA0 P₀ Q₀ ^ 2 := sq_pos_of_pos hA₀
    have hprod : 0 < (fourthA0 P₀ Q₀ ^ 2 + 12 * Q₀) * fourthL2 Q₀ :=
      mul_pos (by linarith) hL₂
    linarith
  have hb₂ := fourthB2_nonneg hQ₀
  have hb₃ := fourthB3_nonneg hP₀.le hQ₀
  have hm₁ := fourthM1_nonneg hσ hP₀.le hQ₀
  have hm₂ := fourthM2_nonneg (P₀ := P₀) hσ hQ₀
  have hc₁ := fourthC1_nonneg hσ hQ₀
  have hrest :
      0 ≤ 4 * fourthM1 σ P₀ Q₀ * fourthB3 P₀ Q₀ +
        3 * fourthM2 σ P₀ Q₀ * fourthB2 Q₀ + 6 * fourthM1 σ P₀ Q₀ ^ 2 * fourthB2 Q₀ +
        fourthC1 σ Q₀ * fourthM1 σ P₀ Q₀ ^ 2 := by positivity
  linarith

/-- When $\sigma \ge 0$, $P_0 \ge 0$, and $Q_0 > 0$, the constant $C_4$ is strictly positive. -/
theorem fourthC4_pos_of_right {σ P₀ Q₀ : ℝ} (hσ : 0 ≤ σ) (hP₀ : 0 ≤ P₀) (hQ₀ : 0 < Q₀) :
    0 < fourthC4 σ P₀ Q₀ := by
  rw [fourthC4_def]
  have hL₂ : 0 ≤ fourthL2 Q₀ := fourthL2_nonneg hQ₀.le
  have hb₄_pos : 0 < fourthB4 P₀ Q₀ := by
    rw [fourthB4_def]
    have hprod : 0 ≤ (fourthA0 P₀ Q₀ ^ 2 + 12 * Q₀) * fourthL2 Q₀ := by positivity
    linarith
  have hb₂ := fourthB2_nonneg hQ₀.le
  have hb₃ := fourthB3_nonneg hP₀ hQ₀.le
  have hm₁ := fourthM1_nonneg hσ hP₀ hQ₀.le
  have hm₂ := fourthM2_nonneg (P₀ := P₀) hσ hQ₀.le
  have hc₁ := fourthC1_nonneg hσ hQ₀.le
  have hrest :
      0 ≤ 4 * fourthM1 σ P₀ Q₀ * fourthB3 P₀ Q₀ +
        3 * fourthM2 σ P₀ Q₀ * fourthB2 Q₀ + 6 * fourthM1 σ P₀ Q₀ ^ 2 * fourthB2 Q₀ +
        fourthC1 σ Q₀ * fourthM1 σ P₀ Q₀ ^ 2 := by positivity
  linarith

/-! ### Iterated-derivative chain helpers and inner quadratic exponential -/

private lemma iteratedDeriv_one_of_hasDerivAt {f₀ f₁ : ℝ → ℝ}
    (h₀ : ∀ t, HasDerivAt f₀ (f₁ t) t) (t : ℝ) :
    iteratedDeriv 1 f₀ t = f₁ t := by
  rw [iteratedDeriv_one, (h₀ t).deriv]

private lemma iteratedDeriv_two_of_hasDerivAt {f₀ f₁ f₂ : ℝ → ℝ}
    (h₀ : ∀ t, HasDerivAt f₀ (f₁ t) t)
    (h₁ : ∀ t, HasDerivAt f₁ (f₂ t) t) (t : ℝ) :
    iteratedDeriv 2 f₀ t = f₂ t := by
  have hd₀ : deriv f₀ = f₁ := funext fun s ↦ (h₀ s).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', hd₀, iteratedDeriv_one, (h₁ t).deriv]

private lemma iteratedDeriv_three_of_hasDerivAt {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (h₀ : ∀ t, HasDerivAt f₀ (f₁ t) t)
    (h₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (h₂ : ∀ t, HasDerivAt f₂ (f₃ t) t) (t : ℝ) :
    iteratedDeriv 3 f₀ t = f₃ t := by
  have hd₀ : deriv f₀ = f₁ := funext fun s ↦ (h₀ s).deriv
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hd₀]
  exact iteratedDeriv_two_of_hasDerivAt h₁ h₂ t

private lemma iteratedDeriv_four_of_hasDerivAt {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (h₀ : ∀ t, HasDerivAt f₀ (f₁ t) t)
    (h₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (h₂ : ∀ t, HasDerivAt f₂ (f₃ t) t)
    (h₃ : ∀ t, HasDerivAt f₃ (f₄ t) t) (t : ℝ) :
    iteratedDeriv 4 f₀ t = f₄ t := by
  have hd₀ : deriv f₀ = f₁ := funext fun s ↦ (h₀ s).deriv
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ', hd₀]
  exact iteratedDeriv_three_of_hasDerivAt h₁ h₂ h₃ t

private lemma hasDerivAt_quad_poly (p q t : ℝ) :
    HasDerivAt (fun s ↦ p * s - q * s ^ 2) (p - 2 * q * t) t := by
  have h₁ : HasDerivAt (fun s ↦ p * s) p t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul p
  have h₂ : HasDerivAt (fun s ↦ q * s ^ 2) (2 * q * t) t := by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert hpow.const_mul q using 1
    ring
  exact h₁.sub h₂

private lemma hasDerivAt_aff_linear (p q t : ℝ) :
    HasDerivAt (fun s ↦ p - 2 * q * s) (-2 * q) t := by
  have h₁ : HasDerivAt (fun _ : ℝ ↦ p) 0 t := hasDerivAt_const t p
  have h₂ : HasDerivAt (fun s ↦ 2 * q * s) (2 * q) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * q)
  convert h₁.sub h₂ using 1
  ring

/-- First derivative of the inner exponential $s \mapsto e^{p s - q s^2}$ in `HasDerivAt` form. -/
theorem hasDerivAt_exp_quad (p q t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (p * s - q * s ^ 2))
      ((p - 2 * q * t) * Real.exp (p * t - q * t ^ 2)) t := by
  rw [mul_comm (p - 2 * q * t)]
  exact (hasDerivAt_quad_poly p q t).exp

private lemma hasDerivAt_inner_one (p q t : ℝ) :
    HasDerivAt (fun s ↦ (p - 2 * q * s) * Real.exp (p * s - q * s ^ 2))
      (((p - 2 * q * t) ^ 2 - 2 * q) * Real.exp (p * t - q * t ^ 2)) t := by
  have h := (hasDerivAt_aff_linear p q t).mul (hasDerivAt_exp_quad p q t)
  convert h using 1
  ring

private lemma hasDerivAt_inner_two (p q t : ℝ) :
    HasDerivAt (fun s ↦ ((p - 2 * q * s) ^ 2 - 2 * q) * Real.exp (p * s - q * s ^ 2))
      (((p - 2 * q * t) ^ 3 - 6 * q * (p - 2 * q * t)) * Real.exp (p * t - q * t ^ 2)) t := by
  have hpoly : HasDerivAt (fun s ↦ (p - 2 * q * s) ^ 2 - 2 * q)
      (2 * (p - 2 * q * t) * (-2 * q)) t := by
    have hsq : HasDerivAt (fun s ↦ (p - 2 * q * s) ^ 2)
        (2 * (p - 2 * q * t) ^ 1 * (-2 * q)) t :=
      (hasDerivAt_aff_linear p q t).pow 2
    convert hsq.sub_const (2 * q) using 1
    ring
  have h := hpoly.mul (hasDerivAt_exp_quad p q t)
  convert h using 1
  ring

private lemma hasDerivAt_inner_three (p q t : ℝ) :
    HasDerivAt
      (fun s ↦ ((p - 2 * q * s) ^ 3 - 6 * q * (p - 2 * q * s)) *
        Real.exp (p * s - q * s ^ 2))
      (((p - 2 * q * t) ^ 4 - 12 * q * (p - 2 * q * t) ^ 2 + 12 * q ^ 2) *
        Real.exp (p * t - q * t ^ 2)) t := by
  have hpoly : HasDerivAt (fun s ↦ (p - 2 * q * s) ^ 3 - 6 * q * (p - 2 * q * s))
      ((3 * (p - 2 * q * t) ^ 2 - 6 * q) * (-2 * q)) t := by
    have hcube : HasDerivAt (fun s ↦ (p - 2 * q * s) ^ 3)
        (3 * (p - 2 * q * t) ^ 2 * (-2 * q)) t :=
      (hasDerivAt_aff_linear p q t).pow 3
    have hlin : HasDerivAt (fun s ↦ 6 * q * (p - 2 * q * s)) (6 * q * (-2 * q)) t :=
      (hasDerivAt_aff_linear p q t).const_mul (6 * q)
    convert hcube.sub hlin using 1
    ring
  have h := hpoly.mul (hasDerivAt_exp_quad p q t)
  convert h using 1
  ring

/-- Exact first iterated derivative of $s \mapsto e^{p s - q s^2}$. -/
theorem iteratedDeriv_one_exp_quad (p q t : ℝ) :
    iteratedDeriv 1 (fun s ↦ Real.exp (p * s - q * s ^ 2)) t =
      (p - 2 * q * t) * Real.exp (p * t - q * t ^ 2) :=
  iteratedDeriv_one_of_hasDerivAt (hasDerivAt_exp_quad p q) t

/-- Exact second iterated derivative of $s \mapsto e^{p s - q s^2}$. -/
theorem iteratedDeriv_two_exp_quad (p q t : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.exp (p * s - q * s ^ 2)) t =
      ((p - 2 * q * t) ^ 2 - 2 * q) * Real.exp (p * t - q * t ^ 2) :=
  iteratedDeriv_two_of_hasDerivAt (hasDerivAt_exp_quad p q) (hasDerivAt_inner_one p q) t

/-- Exact third iterated derivative of $s \mapsto e^{p s - q s^2}$. -/
theorem iteratedDeriv_three_exp_quad (p q t : ℝ) :
    iteratedDeriv 3 (fun s ↦ Real.exp (p * s - q * s ^ 2)) t =
      ((p - 2 * q * t) ^ 3 - 6 * q * (p - 2 * q * t)) * Real.exp (p * t - q * t ^ 2) :=
  iteratedDeriv_three_of_hasDerivAt (hasDerivAt_exp_quad p q)
    (hasDerivAt_inner_one p q) (hasDerivAt_inner_two p q) t

/-- Exact fourth iterated derivative of $s \mapsto e^{p s - q s^2}$. -/
theorem iteratedDeriv_four_exp_quad (p q t : ℝ) :
    iteratedDeriv 4 (fun s ↦ Real.exp (p * s - q * s ^ 2)) t =
      ((p - 2 * q * t) ^ 4 - 12 * q * (p - 2 * q * t) ^ 2 + 12 * q ^ 2) *
        Real.exp (p * t - q * t ^ 2) :=
  iteratedDeriv_four_of_hasDerivAt (hasDerivAt_exp_quad p q)
    (hasDerivAt_inner_one p q) (hasDerivAt_inner_two p q) (hasDerivAt_inner_three p q) t

/-! ### Weighted quadratic exponential sum and outer exponential derivatives -/

/-- Weighted sum of centered quadratic exponentials
$J(t) = \sum_{a \in A} \omega_a (e^{p_a t - q_a t^2} - 1)$. -/
noncomputable def quadExpSum {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) : ℝ :=
  ∑ a : A, ω a * (Real.exp (p a * t - q a * t ^ 2) - 1)

theorem quadExpSum_def {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    quadExpSum ω p q t = ∑ a : A, ω a * (Real.exp (p a * t - q a * t ^ 2) - 1) := rfl

@[simp]
theorem quadExpSum_zero {A : Type*} [Fintype A] (ω p q : A → ℝ) :
    quadExpSum ω p q 0 = 0 := by
  simp [quadExpSum]

/-- Reversing the sign of $t$ in `quadExpSum` is equivalent to negating the linear coefficients
$p$. -/
theorem quadExpSum_neg {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    quadExpSum ω p q (-t) = quadExpSum ω (fun a ↦ -p a) q t := by
  simp only [quadExpSum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  congr 1
  congr 1
  ring

/-- The weighted quadratic exponential sum $t \mapsto J(t)$ is smooth of any order $n$. -/
theorem contDiff_quadExpSum {A : Type*} [Fintype A] (ω p q : A → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadExpSum ω p q) := by
  unfold quadExpSum
  refine ContDiff.sum fun a _ ↦ ?_
  refine contDiff_const.mul ?_
  refine (Real.contDiff_exp.comp ?_).sub contDiff_const
  exact (contDiff_const.mul contDiff_id).sub (contDiff_const.mul (contDiff_id.pow 2))

/-- The outer exponential $t \mapsto e^{J(t)}$ is $C^\infty$ smooth. -/
theorem contDiff_exp_quadExpSum {A : Type*} [Fintype A] (ω p q : A → ℝ) :
    ContDiff ℝ ⊤ (fun t ↦ Real.exp (quadExpSum ω p q t)) :=
  Real.contDiff_exp.comp (contDiff_quadExpSum ω p q)

private noncomputable def quadExpSumDeriv1 {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) : ℝ :=
  ∑ a : A, ω a * ((p a - 2 * q a * t) * Real.exp (p a * t - q a * t ^ 2))

private noncomputable def quadExpSumDeriv2 {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) : ℝ :=
  ∑ a : A, ω a * (((p a - 2 * q a * t) ^ 2 - 2 * q a) * Real.exp (p a * t - q a * t ^ 2))

private noncomputable def quadExpSumDeriv3 {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) : ℝ :=
  ∑ a : A, ω a *
    (((p a - 2 * q a * t) ^ 3 - 6 * q a * (p a - 2 * q a * t)) *
      Real.exp (p a * t - q a * t ^ 2))

private noncomputable def quadExpSumDeriv4 {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) : ℝ :=
  ∑ a : A, ω a *
    (((p a - 2 * q a * t) ^ 4 - 12 * q a * (p a - 2 * q a * t) ^ 2 + 12 * q a ^ 2) *
      Real.exp (p a * t - q a * t ^ 2))

private lemma hasDerivAt_quadExpSum_aux {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    HasDerivAt (quadExpSum ω p q) (quadExpSumDeriv1 ω p q t) t := by
  unfold quadExpSum quadExpSumDeriv1
  exact HasDerivAt.fun_sum fun a _ ↦
    ((hasDerivAt_exp_quad (p a) (q a) t).sub_const 1).const_mul (ω a)

private lemma hasDerivAt_quadExpSumDeriv1 {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    HasDerivAt (quadExpSumDeriv1 ω p q) (quadExpSumDeriv2 ω p q t) t := by
  unfold quadExpSumDeriv1 quadExpSumDeriv2
  exact HasDerivAt.fun_sum fun a _ ↦ (hasDerivAt_inner_one (p a) (q a) t).const_mul (ω a)

private lemma hasDerivAt_quadExpSumDeriv2 {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    HasDerivAt (quadExpSumDeriv2 ω p q) (quadExpSumDeriv3 ω p q t) t := by
  unfold quadExpSumDeriv2 quadExpSumDeriv3
  exact HasDerivAt.fun_sum fun a _ ↦ (hasDerivAt_inner_two (p a) (q a) t).const_mul (ω a)

private lemma hasDerivAt_quadExpSumDeriv3 {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    HasDerivAt (quadExpSumDeriv3 ω p q) (quadExpSumDeriv4 ω p q t) t := by
  unfold quadExpSumDeriv3 quadExpSumDeriv4
  exact HasDerivAt.fun_sum fun a _ ↦ (hasDerivAt_inner_three (p a) (q a) t).const_mul (ω a)

/-- First derivative of `quadExpSum` in `HasDerivAt` form. -/
theorem hasDerivAt_quadExpSum {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    HasDerivAt (quadExpSum ω p q)
      (∑ a : A, ω a * ((p a - 2 * q a * t) * Real.exp (p a * t - q a * t ^ 2))) t :=
  hasDerivAt_quadExpSum_aux ω p q t

/-- Exact first iterated derivative of `quadExpSum`. -/
theorem iteratedDeriv_one_quadExpSum {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    iteratedDeriv 1 (quadExpSum ω p q) t =
      ∑ a : A, ω a * ((p a - 2 * q a * t) * Real.exp (p a * t - q a * t ^ 2)) :=
  iteratedDeriv_one_of_hasDerivAt (hasDerivAt_quadExpSum_aux ω p q) t

/-- Exact second iterated derivative of `quadExpSum`. -/
theorem iteratedDeriv_two_quadExpSum {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    iteratedDeriv 2 (quadExpSum ω p q) t =
      ∑ a : A, ω a * (((p a - 2 * q a * t) ^ 2 - 2 * q a) *
        Real.exp (p a * t - q a * t ^ 2)) :=
  iteratedDeriv_two_of_hasDerivAt (hasDerivAt_quadExpSum_aux ω p q)
    (hasDerivAt_quadExpSumDeriv1 ω p q) t

/-- Exact third iterated derivative of `quadExpSum`. -/
theorem iteratedDeriv_three_quadExpSum {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    iteratedDeriv 3 (quadExpSum ω p q) t =
      ∑ a : A, ω a * (((p a - 2 * q a * t) ^ 3 - 6 * q a * (p a - 2 * q a * t)) *
        Real.exp (p a * t - q a * t ^ 2)) :=
  iteratedDeriv_three_of_hasDerivAt (hasDerivAt_quadExpSum_aux ω p q)
    (hasDerivAt_quadExpSumDeriv1 ω p q) (hasDerivAt_quadExpSumDeriv2 ω p q) t

/-- Exact fourth iterated derivative of `quadExpSum`. -/
theorem iteratedDeriv_four_quadExpSum {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    iteratedDeriv 4 (quadExpSum ω p q) t =
      ∑ a : A, ω a *
        (((p a - 2 * q a * t) ^ 4 - 12 * q a * (p a - 2 * q a * t) ^ 2 + 12 * q a ^ 2) *
          Real.exp (p a * t - q a * t ^ 2)) :=
  iteratedDeriv_four_of_hasDerivAt (hasDerivAt_quadExpSum_aux ω p q)
    (hasDerivAt_quadExpSumDeriv1 ω p q) (hasDerivAt_quadExpSumDeriv2 ω p q)
    (hasDerivAt_quadExpSumDeriv3 ω p q) t

private lemma hasDerivAt_outer_chain {J J₁ J₂ J₃ J₄ : ℝ → ℝ}
    (hJ₀ : ∀ t, HasDerivAt J (J₁ t) t)
    (hJ₁ : ∀ t, HasDerivAt J₁ (J₂ t) t)
    (hJ₂ : ∀ t, HasDerivAt J₂ (J₃ t) t)
    (hJ₃ : ∀ t, HasDerivAt J₃ (J₄ t) t) :
    (∀ t, HasDerivAt (fun s ↦ Real.exp (J s)) (Real.exp (J t) * J₁ t) t) ∧
    (∀ t, HasDerivAt (fun s ↦ Real.exp (J s) * J₁ s)
      (Real.exp (J t) * (J₂ t + J₁ t ^ 2)) t) ∧
    (∀ t, HasDerivAt (fun s ↦ Real.exp (J s) * (J₂ s + J₁ s ^ 2))
      (Real.exp (J t) * (J₃ t + 3 * J₁ t * J₂ t + J₁ t ^ 3)) t) ∧
    (∀ t, HasDerivAt (fun s ↦ Real.exp (J s) * (J₃ s + 3 * J₁ s * J₂ s + J₁ s ^ 3))
      (Real.exp (J t) *
        (J₄ t + 4 * J₁ t * J₃ t + 3 * J₂ t ^ 2 + 6 * J₁ t ^ 2 * J₂ t + J₁ t ^ 4)) t) := by
  have hE₀ : ∀ t, HasDerivAt (fun s ↦ Real.exp (J s)) (Real.exp (J t) * J₁ t) t :=
    fun t ↦ (hJ₀ t).exp
  have hE₁ : ∀ t, HasDerivAt (fun s ↦ Real.exp (J s) * J₁ s)
      (Real.exp (J t) * (J₂ t + J₁ t ^ 2)) t := by
    intro t
    convert (hE₀ t).mul (hJ₁ t) using 1
    ring
  have hE₂ : ∀ t, HasDerivAt (fun s ↦ Real.exp (J s) * (J₂ s + J₁ s ^ 2))
      (Real.exp (J t) * (J₃ t + 3 * J₁ t * J₂ t + J₁ t ^ 3)) t := by
    intro t
    have hsum : HasDerivAt (fun s ↦ J₂ s + J₁ s ^ 2) (J₃ t + 2 * J₁ t ^ 1 * J₂ t) t :=
      (hJ₂ t).add ((hJ₁ t).pow 2)
    convert (hE₀ t).mul hsum using 1
    ring
  have hE₃ : ∀ t, HasDerivAt (fun s ↦ Real.exp (J s) * (J₃ s + 3 * J₁ s * J₂ s + J₁ s ^ 3))
      (Real.exp (J t) *
        (J₄ t + 4 * J₁ t * J₃ t + 3 * J₂ t ^ 2 + 6 * J₁ t ^ 2 * J₂ t + J₁ t ^ 4)) t := by
    intro t
    have hprod : HasDerivAt (fun s ↦ 3 * J₁ s * J₂ s)
        (3 * J₂ t * J₂ t + 3 * J₁ t * J₃ t) t := by
      have h3J₁ : HasDerivAt (fun s ↦ 3 * J₁ s) (3 * J₂ t) t := (hJ₁ t).const_mul 3
      exact h3J₁.mul (hJ₂ t)
    have hcube : HasDerivAt (fun s ↦ J₁ s ^ 3) (3 * J₁ t ^ 2 * J₂ t) t := (hJ₁ t).pow 3
    have hsum : HasDerivAt (fun s ↦ J₃ s + 3 * J₁ s * J₂ s + J₁ s ^ 3)
        (J₄ t + (3 * J₂ t * J₂ t + 3 * J₁ t * J₃ t) + 3 * J₁ t ^ 2 * J₂ t) t :=
      ((hJ₃ t).add hprod).add hcube
    convert (hE₀ t).mul hsum using 1
    ring
  exact ⟨hE₀, hE₁, hE₂, hE₃⟩

/-- First derivative of $s \mapsto e^{J(s)}$ in `HasDerivAt` form. -/
theorem hasDerivAt_exp_quadExpSum {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (quadExpSum ω p q s))
      (Real.exp (quadExpSum ω p q t) * iteratedDeriv 1 (quadExpSum ω p q) t) t := by
  rw [iteratedDeriv_one_quadExpSum]
  exact (hasDerivAt_quadExpSum ω p q t).exp

/-- Exact first iterated derivative of the outer exponential $s \mapsto e^{J(s)}$. -/
theorem iteratedDeriv_one_exp_quadExpSum {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    iteratedDeriv 1 (fun s ↦ Real.exp (quadExpSum ω p q s)) t =
      Real.exp (quadExpSum ω p q t) * iteratedDeriv 1 (quadExpSum ω p q) t :=
  iteratedDeriv_one_of_hasDerivAt (hasDerivAt_exp_quadExpSum ω p q) t

/-- Exact second iterated derivative of the outer exponential $s \mapsto e^{J(s)}$. -/
theorem iteratedDeriv_two_exp_quadExpSum {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.exp (quadExpSum ω p q s)) t =
      Real.exp (quadExpSum ω p q t) *
        (iteratedDeriv 2 (quadExpSum ω p q) t + iteratedDeriv 1 (quadExpSum ω p q) t ^ 2) := by
  obtain ⟨hE₀, hE₁, _, _⟩ := hasDerivAt_outer_chain
    (hasDerivAt_quadExpSum_aux ω p q) (hasDerivAt_quadExpSumDeriv1 ω p q)
    (hasDerivAt_quadExpSumDeriv2 ω p q) (hasDerivAt_quadExpSumDeriv3 ω p q)
  rw [iteratedDeriv_two_of_hasDerivAt hE₀ hE₁ t,
    iteratedDeriv_one_quadExpSum, iteratedDeriv_two_quadExpSum]
  rfl

/-- Exact second derivative of the outer exponential $t \mapsto e^{J(t)}$ evaluated at $t = 0$. -/
theorem iteratedDeriv_two_exp_quadExpSum_zero {A : Type*} [Fintype A] (ω p q : A → ℝ) :
    iteratedDeriv 2 (fun t ↦ Real.exp (quadExpSum ω p q t)) 0 =
      (∑ a : A, ω a * p a) ^ 2 + ∑ a : A, ω a * (p a ^ 2 - 2 * q a) := by
  rw [iteratedDeriv_two_exp_quadExpSum, quadExpSum_zero, Real.exp_zero, one_mul,
    iteratedDeriv_one_quadExpSum, iteratedDeriv_two_quadExpSum]
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, Real.exp_zero, mul_one]
  ring

/-- Exact third iterated derivative of the outer exponential $s \mapsto e^{J(s)}$. -/
theorem iteratedDeriv_three_exp_quadExpSum {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    iteratedDeriv 3 (fun s ↦ Real.exp (quadExpSum ω p q s)) t =
      Real.exp (quadExpSum ω p q t) *
        (iteratedDeriv 3 (quadExpSum ω p q) t +
          3 * iteratedDeriv 1 (quadExpSum ω p q) t * iteratedDeriv 2 (quadExpSum ω p q) t +
          iteratedDeriv 1 (quadExpSum ω p q) t ^ 3) := by
  obtain ⟨hE₀, hE₁, hE₂, _⟩ := hasDerivAt_outer_chain
    (hasDerivAt_quadExpSum_aux ω p q) (hasDerivAt_quadExpSumDeriv1 ω p q)
    (hasDerivAt_quadExpSumDeriv2 ω p q) (hasDerivAt_quadExpSumDeriv3 ω p q)
  rw [iteratedDeriv_three_of_hasDerivAt hE₀ hE₁ hE₂ t,
    iteratedDeriv_one_quadExpSum, iteratedDeriv_two_quadExpSum, iteratedDeriv_three_quadExpSum]
  rfl

/-- Exact fourth iterated derivative of the outer exponential $s \mapsto e^{J(s)}$. -/
theorem iteratedDeriv_four_exp_quadExpSum {A : Type*} [Fintype A] (ω p q : A → ℝ) (t : ℝ) :
    iteratedDeriv 4 (fun s ↦ Real.exp (quadExpSum ω p q s)) t =
      Real.exp (quadExpSum ω p q t) *
        (iteratedDeriv 4 (quadExpSum ω p q) t +
          4 * iteratedDeriv 1 (quadExpSum ω p q) t * iteratedDeriv 3 (quadExpSum ω p q) t +
          3 * iteratedDeriv 2 (quadExpSum ω p q) t ^ 2 +
          6 * iteratedDeriv 1 (quadExpSum ω p q) t ^ 2 * iteratedDeriv 2 (quadExpSum ω p q) t +
          iteratedDeriv 1 (quadExpSum ω p q) t ^ 4) := by
  obtain ⟨hE₀, hE₁, hE₂, hE₃⟩ := hasDerivAt_outer_chain
    (hasDerivAt_quadExpSum_aux ω p q) (hasDerivAt_quadExpSumDeriv1 ω p q)
    (hasDerivAt_quadExpSumDeriv2 ω p q) (hasDerivAt_quadExpSumDeriv3 ω p q)
  rw [iteratedDeriv_four_of_hasDerivAt hE₀ hE₁ hE₂ hE₃ t,
    iteratedDeriv_one_quadExpSum, iteratedDeriv_two_quadExpSum,
    iteratedDeriv_three_quadExpSum, iteratedDeriv_four_quadExpSum]
  rfl

/-! ### Pointwise and weighted bounds for the uniform fourth-derivative estimate -/

private lemma exp_le_three_of_le_one {z : ℝ} (hz : z ≤ 1) : Real.exp z ≤ 3 :=
  (Real.exp_le_exp.mpr hz).trans Real.exp_one_lt_three.le

private lemma abs_exp_sub_one_le_three_mul_abs {z : ℝ} (hz : |z| ≤ 1) :
    |Real.exp z - 1| ≤ 3 * |z| := by
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hz_neg
      Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
    have hc_le : Real.exp c ≤ 3 := exp_le_three_of_le_one (hc.2.le.trans (by norm_num))
    have hdiff : 1 - Real.exp z = Real.exp c * (-z) := by
      rw [Real.exp_zero, zero_sub] at hslope
      exact ((eq_div_iff (neg_ne_zero.mpr hz_neg.ne)).mp hslope).symm
    have hnonneg : 0 ≤ 1 - Real.exp z := by
      rw [hdiff]
      exact mul_nonneg (Real.exp_pos c).le (neg_nonneg.mpr hz_neg.le)
    calc |Real.exp z - 1| = |-(1 - Real.exp z)| := by ring_nf
      _ = 1 - Real.exp z := by rw [abs_neg, abs_of_nonneg hnonneg]
      _ = Real.exp c * (-z) := hdiff
      _ ≤ 3 * (-z) := mul_le_mul_of_nonneg_right hc_le (neg_nonneg.mpr hz_neg.le)
      _ = 3 * |z| := by rw [abs_of_neg hz_neg]
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hz_pos
      Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
    have hz_le_one : z ≤ 1 := (le_abs_self z).trans hz
    have hc_le : Real.exp c ≤ 3 := exp_le_three_of_le_one (hc.2.le.trans hz_le_one)
    have hdiff : Real.exp z - 1 = Real.exp c * z := by
      rw [Real.exp_zero, sub_zero] at hslope
      exact ((eq_div_iff hz_pos.ne').mp hslope).symm
    have hnonneg : 0 ≤ Real.exp z - 1 := by
      rw [hdiff]
      exact mul_nonneg (Real.exp_pos c).le hz_pos.le
    calc |Real.exp z - 1| = Real.exp z - 1 := abs_of_nonneg hnonneg
      _ = Real.exp c * z := hdiff
      _ ≤ 3 * z := mul_le_mul_of_nonneg_right hc_le hz_pos.le
      _ = 3 * |z| := by rw [abs_of_pos hz_pos]

private lemma inner_basic_bounds {p q P₀ Q₀ t : ℝ}
    (hQ₀ : 0 ≤ Q₀)
    (hp : |p| ≤ P₀) (hq_nonneg : 0 ≤ q) (hq_le : q ≤ Q₀) (ht_one : |t| ≤ 1) :
    |p * t - q * t ^ 2| ≤ fourthD0 P₀ Q₀ * |t| ∧
    |p - 2 * q * t| ≤ fourthA0 P₀ Q₀ ∧
    (p - 2 * q * t) ^ 2 ≤ fourthL2 Q₀ * (p ^ 2 + q) := by
  have ht_sq_le_abs : t ^ 2 ≤ |t| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg t]
  have ht_sq_le_one : t ^ 2 ≤ 1 := ht_sq_le_abs.trans ht_one
  refine ⟨?_, ?_, ?_⟩
  · calc |p * t - q * t ^ 2|
        ≤ |p * t| + |q * t ^ 2| := abs_sub _ _
      _ = |p| * |t| + q * t ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq_nonneg, abs_of_nonneg (sq_nonneg t)]
      _ ≤ P₀ * |t| + Q₀ * |t| := by
          have h₁ : |p| * |t| ≤ P₀ * |t| := mul_le_mul_of_nonneg_right hp (abs_nonneg t)
          have h₂ : q * t ^ 2 ≤ Q₀ * |t| := by
            calc q * t ^ 2 ≤ q * |t| := mul_le_mul_of_nonneg_left ht_sq_le_abs hq_nonneg
              _ ≤ Q₀ * |t| := mul_le_mul_of_nonneg_right hq_le (abs_nonneg t)
          linarith
      _ = fourthD0 P₀ Q₀ * |t| := by rw [fourthD0_def]; ring
  · calc |p - 2 * q * t|
        ≤ |p| + |2 * q * t| := abs_sub _ _
      _ = |p| + 2 * q * |t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hq_nonneg]
      _ ≤ P₀ + 2 * Q₀ * 1 := by
          have h₂ : q * |t| ≤ Q₀ * 1 :=
            mul_le_mul hq_le ht_one (abs_nonneg t) hQ₀
          linarith
      _ = fourthA0 P₀ Q₀ := by rw [fourthA0_def]; ring
  · rw [fourthL2_def]
    have hq_diff : 0 ≤ Q₀ - q * t ^ 2 := by nlinarith
    have hident :
        (2 + 8 * Q₀) * (p ^ 2 + q) - (p - 2 * q * t) ^ 2 =
          (p + 2 * q * t) ^ 2 + 8 * Q₀ * p ^ 2 + 2 * q + 8 * q * (Q₀ - q * t ^ 2) := by ring
    have hnonneg :
        0 ≤ (p + 2 * q * t) ^ 2 + 8 * Q₀ * p ^ 2 + 2 * q + 8 * q * (Q₀ - q * t ^ 2) := by
      positivity
    linarith

private lemma weighted_sum_abs_le {A : Type*} [Fintype A] {ω f g : A → ℝ}
    (hω : ∀ a, 0 ≤ ω a) (hfg : ∀ a, |f a| ≤ g a) :
    |∑ a : A, ω a * f a| ≤ ∑ a : A, ω a * g a := by
  calc |∑ a : A, ω a * f a|
      ≤ ∑ a : A, |ω a * f a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : A, ω a * |f a| := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hω a)]
    _ ≤ ∑ a : A, ω a * g a :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hfg a) (hω a)

private lemma weighted_cauchy_schwarz {A : Type*} [Fintype A] {ω f : A → ℝ}
    (hω : ∀ a : A, 0 ≤ ω a) :
    (∑ a : A, ω a * f a) ^ 2 ≤ (∑ a : A, ω a) * ∑ a : A, ω a * f a ^ 2 := by
  have hdouble :
      0 ≤ ∑ a : A, ∑ b : A, ω a * ω b * (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
      have hωa := hω a
      have hωb := hω b
      positivity
  have hterm :
      (∑ a : A, ∑ b : A, ω a * ω b * (f a - f b) ^ 2) =
        (∑ a : A, ∑ b : A, ((ω a * f a ^ 2) * ω b -
          2 * ((ω a * f a) * (ω b * f b)) + ω a * (ω b * f b ^ 2))) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hexpand :
      (∑ a : A, ∑ b : A, ω a * ω b * (f a - f b) ^ 2) =
        2 * ((∑ a : A, ω a) * ∑ b : A, ω b * f b ^ 2) - 2 * (∑ a : A, ω a * f a) ^ 2 := by
    rw [hterm]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma sum_mul_const_swap {A : Type*} [Fintype A] (ω g : A → ℝ) (C : ℝ) :
    (∑ a : A, ω a * (C * g a)) = C * ∑ a : A, ω a * g a := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma quadExpSum_deriv_bounds {A : Type*} [Fintype A]
    {ω p q : A → ℝ} {σ P₀ Q₀ t : ℝ}
    (hσ_nonneg : 0 ≤ σ) (hP₀_nonneg : 0 ≤ P₀) (hQ₀_nonneg : 0 ≤ Q₀)
    (hω_nonneg : ∀ a : A, 0 ≤ ω a) (hω_sum : ∑ a : A, ω a ≤ σ)
    (hp : ∀ a : A, |p a| ≤ P₀)
    (hq_nonneg : ∀ a : A, 0 ≤ q a) (hq_le : ∀ a : A, q a ≤ Q₀)
    (ht_one : |t| ≤ 1)
    (hexp_z_le : ∀ a : A, Real.exp (p a * t - q a * t ^ 2) ≤ 3) :
    let W := ∑ a : A, ω a * (p a ^ 2 + q a)
    |iteratedDeriv 1 (quadExpSum ω p q) t| ≤ fourthM1 σ P₀ Q₀ ∧
    |iteratedDeriv 2 (quadExpSum ω p q) t| ≤ fourthM2 σ P₀ Q₀ ∧
    |iteratedDeriv 2 (quadExpSum ω p q) t| ≤ fourthB2 Q₀ * W ∧
    |iteratedDeriv 3 (quadExpSum ω p q) t| ≤ fourthB3 P₀ Q₀ * W ∧
    |iteratedDeriv 4 (quadExpSum ω p q) t| ≤ fourthB4 P₀ Q₀ * W ∧
    iteratedDeriv 1 (quadExpSum ω p q) t ^ 2 ≤ fourthC1 σ Q₀ * W := by
  set A₀ := fourthA0 P₀ Q₀
  set L₂ := fourthL2 Q₀
  set W := ∑ a : A, ω a * (p a ^ 2 + q a)
  have hA₀_nonneg : 0 ≤ A₀ := fourthA0_nonneg hP₀_nonneg hQ₀_nonneg
  have hL₂_nonneg : 0 ≤ L₂ := fourthL2_nonneg hQ₀_nonneg
  have ha_le : ∀ a : A, |p a - 2 * q a * t| ≤ A₀ := fun a ↦
    (inner_basic_bounds hQ₀_nonneg (hp a) (hq_nonneg a) (hq_le a) ht_one).2.1
  have ha_sq_le : ∀ a : A, (p a - 2 * q a * t) ^ 2 ≤ L₂ * (p a ^ 2 + q a) := fun a ↦
    (inner_basic_bounds hQ₀_nonneg (hp a) (hq_nonneg a) (hq_le a) ht_one).2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_one_quadExpSum, fourthM1_def]
    calc |∑ a : A, ω a * ((p a - 2 * q a * t) * Real.exp (p a * t - q a * t ^ 2))|
        ≤ ∑ a : A, ω a * (3 * A₀) := by
          refine weighted_sum_abs_le hω_nonneg fun a ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc |p a - 2 * q a * t| * Real.exp (p a * t - q a * t ^ 2)
              ≤ A₀ * 3 := mul_le_mul (ha_le a) (hexp_z_le a) (Real.exp_pos _).le hA₀_nonneg
            _ = 3 * A₀ := by ring
      _ = (∑ a : A, ω a) * (3 * A₀) := (Finset.sum_mul _ _ _).symm
      _ ≤ σ * (3 * A₀) := mul_le_mul_of_nonneg_right hω_sum (by positivity)
      _ = 3 * σ * A₀ := by ring
  · rw [iteratedDeriv_two_quadExpSum, fourthM2_def]
    calc |∑ a : A, ω a * (((p a - 2 * q a * t) ^ 2 - 2 * q a) *
            Real.exp (p a * t - q a * t ^ 2))|
        ≤ ∑ a : A, ω a * (3 * (A₀ ^ 2 + 2 * Q₀)) := by
          refine weighted_sum_abs_le hω_nonneg fun a ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hsq : (p a - 2 * q a * t) ^ 2 ≤ A₀ ^ 2 := by
            rw [← sq_abs (p a - 2 * q a * t)]
            exact pow_le_pow_left₀ (abs_nonneg _) (ha_le a) 2
          have hcoef : |(p a - 2 * q a * t) ^ 2 - 2 * q a| ≤ A₀ ^ 2 + 2 * Q₀ := by
            calc |(p a - 2 * q a * t) ^ 2 - 2 * q a|
                ≤ |(p a - 2 * q a * t) ^ 2| + |2 * q a| := abs_sub _ _
              _ = (p a - 2 * q a * t) ^ 2 + 2 * q a := by
                  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by linarith [hq_nonneg a])]
              _ ≤ A₀ ^ 2 + 2 * Q₀ := by linarith [hq_le a]
          calc |(p a - 2 * q a * t) ^ 2 - 2 * q a| * Real.exp (p a * t - q a * t ^ 2)
              ≤ (A₀ ^ 2 + 2 * Q₀) * 3 :=
                mul_le_mul hcoef (hexp_z_le a) (Real.exp_pos _).le (by positivity)
            _ = 3 * (A₀ ^ 2 + 2 * Q₀) := by ring
      _ = (∑ a : A, ω a) * (3 * (A₀ ^ 2 + 2 * Q₀)) := (Finset.sum_mul _ _ _).symm
      _ ≤ σ * (3 * (A₀ ^ 2 + 2 * Q₀)) := mul_le_mul_of_nonneg_right hω_sum (by positivity)
      _ = 3 * σ * (A₀ ^ 2 + 2 * Q₀) := by ring
  · rw [iteratedDeriv_two_quadExpSum]
    calc |∑ a : A, ω a * (((p a - 2 * q a * t) ^ 2 - 2 * q a) *
            Real.exp (p a * t - q a * t ^ 2))|
        ≤ ∑ a : A, ω a * (fourthB2 Q₀ * (p a ^ 2 + q a)) := by
          refine weighted_sum_abs_le hω_nonneg fun a ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _), fourthB2_def]
          have hcoef : |(p a - 2 * q a * t) ^ 2 - 2 * q a| ≤ (L₂ + 2) * (p a ^ 2 + q a) := by
            calc |(p a - 2 * q a * t) ^ 2 - 2 * q a|
                ≤ |(p a - 2 * q a * t) ^ 2| + |2 * q a| := abs_sub _ _
              _ = (p a - 2 * q a * t) ^ 2 + 2 * q a := by
                  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by linarith [hq_nonneg a])]
              _ ≤ L₂ * (p a ^ 2 + q a) + 2 * (p a ^ 2 + q a) := by
                  linarith [ha_sq_le a, sq_nonneg (p a)]
              _ = (L₂ + 2) * (p a ^ 2 + q a) := by ring
          have hnonneg_rhs : 0 ≤ (L₂ + 2) * (p a ^ 2 + q a) :=
            mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (hq_nonneg a))
          calc |(p a - 2 * q a * t) ^ 2 - 2 * q a| * Real.exp (p a * t - q a * t ^ 2)
              ≤ ((L₂ + 2) * (p a ^ 2 + q a)) * 3 :=
                mul_le_mul hcoef (hexp_z_le a) (Real.exp_pos _).le hnonneg_rhs
            _ = 3 * (L₂ + 2) * (p a ^ 2 + q a) := by ring
      _ = fourthB2 Q₀ * W := sum_mul_const_swap ω (fun a ↦ p a ^ 2 + q a) (fourthB2 Q₀)
  · rw [iteratedDeriv_three_quadExpSum]
    calc |∑ a : A, ω a * (((p a - 2 * q a * t) ^ 3 - 6 * q a * (p a - 2 * q a * t)) *
            Real.exp (p a * t - q a * t ^ 2))|
        ≤ ∑ a : A, ω a * (fourthB3 P₀ Q₀ * (p a ^ 2 + q a)) := by
          refine weighted_sum_abs_le hω_nonneg fun a ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _), fourthB3_def]
          set u := p a - 2 * q a * t
          have hfac : u ^ 3 - 6 * q a * u = u * (u ^ 2 - 6 * q a) := by ring
          have hu_sq_6q : |u ^ 2 - 6 * q a| ≤ (L₂ + 6) * (p a ^ 2 + q a) := by
            calc |u ^ 2 - 6 * q a|
                ≤ |u ^ 2| + |6 * q a| := abs_sub _ _
              _ = u ^ 2 + 6 * q a := by
                  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by linarith [hq_nonneg a])]
              _ ≤ L₂ * (p a ^ 2 + q a) + 6 * (p a ^ 2 + q a) := by
                  linarith [ha_sq_le a, sq_nonneg (p a)]
              _ = (L₂ + 6) * (p a ^ 2 + q a) := by ring
          have hcoef : |u ^ 3 - 6 * q a * u| ≤ A₀ * (L₂ + 6) * (p a ^ 2 + q a) := by
            rw [hfac, abs_mul]
            calc |u| * |u ^ 2 - 6 * q a|
                ≤ A₀ * ((L₂ + 6) * (p a ^ 2 + q a)) :=
                  mul_le_mul (ha_le a) hu_sq_6q (abs_nonneg _) hA₀_nonneg
              _ = A₀ * (L₂ + 6) * (p a ^ 2 + q a) := by ring
          have hnonneg_rhs : 0 ≤ A₀ * (L₂ + 6) * (p a ^ 2 + q a) := by
            have hpq : 0 ≤ p a ^ 2 + q a := add_nonneg (sq_nonneg _) (hq_nonneg a)
            positivity
          calc |u ^ 3 - 6 * q a * u| * Real.exp (p a * t - q a * t ^ 2)
              ≤ (A₀ * (L₂ + 6) * (p a ^ 2 + q a)) * 3 :=
                mul_le_mul hcoef (hexp_z_le a) (Real.exp_pos _).le hnonneg_rhs
            _ = 3 * A₀ * (L₂ + 6) * (p a ^ 2 + q a) := by ring
      _ = fourthB3 P₀ Q₀ * W := sum_mul_const_swap ω (fun a ↦ p a ^ 2 + q a) (fourthB3 P₀ Q₀)
  · rw [iteratedDeriv_four_quadExpSum]
    calc |∑ a : A, ω a *
            (((p a - 2 * q a * t) ^ 4 - 12 * q a * (p a - 2 * q a * t) ^ 2 + 12 * q a ^ 2) *
              Real.exp (p a * t - q a * t ^ 2))|
        ≤ ∑ a : A, ω a * (fourthB4 P₀ Q₀ * (p a ^ 2 + q a)) := by
          refine weighted_sum_abs_le hω_nonneg fun a ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _), fourthB4_def]
          set u := p a - 2 * q a * t
          have hu_sq_A0 : u ^ 2 ≤ A₀ ^ 2 := by
            rw [← sq_abs u]
            exact pow_le_pow_left₀ (abs_nonneg _) (ha_le a) 2
          have hterm1 : (u ^ 2 + 12 * q a) * u ^ 2 ≤ (A₀ ^ 2 + 12 * Q₀) * (L₂ * (p a ^ 2 + q a)) :=
            mul_le_mul (by linarith [hq_le a]) (ha_sq_le a) (sq_nonneg u) (by positivity)
          have hterm2 : 12 * q a ^ 2 ≤ 12 * Q₀ * (p a ^ 2 + q a) := by
            have hqq : q a ^ 2 ≤ Q₀ * q a := by
              rw [sq]
              exact mul_le_mul_of_nonneg_right (hq_le a) (hq_nonneg a)
            nlinarith [sq_nonneg (p a), hQ₀_nonneg]
          have hcoef :
              |u ^ 4 - 12 * q a * u ^ 2 + 12 * q a ^ 2| ≤
                ((A₀ ^ 2 + 12 * Q₀) * L₂ + 12 * Q₀) * (p a ^ 2 + q a) := by
            calc |u ^ 4 - 12 * q a * u ^ 2 + 12 * q a ^ 2|
                ≤ |u ^ 4 - 12 * q a * u ^ 2| + |12 * q a ^ 2| := abs_add_le _ _
              _ ≤ |u ^ 4| + |12 * q a * u ^ 2| + |12 * q a ^ 2| := by
                  linarith [abs_sub (u ^ 4) (12 * q a * u ^ 2)]
              _ = (u ^ 2 + 12 * q a) * u ^ 2 + 12 * q a ^ 2 := by
                  have h1 : 0 ≤ u ^ 4 := by positivity
                  have h2 : 0 ≤ 12 * q a * u ^ 2 := by
                    have hqa := hq_nonneg a
                    positivity
                  have h3 : 0 ≤ 12 * q a ^ 2 := by positivity
                  rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]
                  ring
              _ ≤ (A₀ ^ 2 + 12 * Q₀) * (L₂ * (p a ^ 2 + q a)) + 12 * Q₀ * (p a ^ 2 + q a) :=
                  add_le_add hterm1 hterm2
              _ = ((A₀ ^ 2 + 12 * Q₀) * L₂ + 12 * Q₀) * (p a ^ 2 + q a) := by ring
          have hnonneg_rhs : 0 ≤ ((A₀ ^ 2 + 12 * Q₀) * L₂ + 12 * Q₀) * (p a ^ 2 + q a) := by
            have hpq : 0 ≤ p a ^ 2 + q a := add_nonneg (sq_nonneg _) (hq_nonneg a)
            positivity
          calc |u ^ 4 - 12 * q a * u ^ 2 + 12 * q a ^ 2| * Real.exp (p a * t - q a * t ^ 2)
              ≤ (((A₀ ^ 2 + 12 * Q₀) * L₂ + 12 * Q₀) * (p a ^ 2 + q a)) * 3 :=
                mul_le_mul hcoef (hexp_z_le a) (Real.exp_pos _).le hnonneg_rhs
            _ = 3 * ((A₀ ^ 2 + 12 * Q₀) * L₂ + 12 * Q₀) * (p a ^ 2 + q a) := by ring
      _ = fourthB4 P₀ Q₀ * W := sum_mul_const_swap ω (fun a ↦ p a ^ 2 + q a) (fourthB4 P₀ Q₀)
  · rw [iteratedDeriv_one_quadExpSum, fourthC1_def]
    have hcs := weighted_cauchy_schwarz hω_nonneg
      (f := fun a ↦ (p a - 2 * q a * t) * Real.exp (p a * t - q a * t ^ 2))
    have hsum_sq :
        ∑ a : A, ω a * ((p a - 2 * q a * t) * Real.exp (p a * t - q a * t ^ 2)) ^ 2 ≤
          9 * L₂ * W := by
      calc ∑ a : A, ω a * ((p a - 2 * q a * t) * Real.exp (p a * t - q a * t ^ 2)) ^ 2
          ≤ ∑ a : A, ω a * (9 * L₂ * (p a ^ 2 + q a)) := by
            refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hω_nonneg a)
            rw [mul_pow]
            have hexp_sq : Real.exp (p a * t - q a * t ^ 2) ^ 2 ≤ 9 := by
              calc Real.exp (p a * t - q a * t ^ 2) ^ 2
                  ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (hexp_z_le a) 2
                _ = 9 := by norm_num
            calc (p a - 2 * q a * t) ^ 2 * Real.exp (p a * t - q a * t ^ 2) ^ 2
                ≤ (L₂ * (p a ^ 2 + q a)) * 9 :=
                  mul_le_mul (ha_sq_le a) hexp_sq (by positivity)
                    (mul_nonneg hL₂_nonneg (add_nonneg (sq_nonneg _) (hq_nonneg a)))
              _ = 9 * L₂ * (p a ^ 2 + q a) := by ring
        _ = 9 * L₂ * W := sum_mul_const_swap ω (fun a ↦ p a ^ 2 + q a) (9 * L₂)
    calc (∑ a : A, ω a * ((p a - 2 * q a * t) * Real.exp (p a * t - q a * t ^ 2))) ^ 2
        ≤ (∑ a : A, ω a) *
            ∑ a : A, ω a * ((p a - 2 * q a * t) * Real.exp (p a * t - q a * t ^ 2)) ^ 2 := hcs
      _ ≤ σ * (9 * L₂ * W) :=
          mul_le_mul hω_sum hsum_sq (Finset.sum_nonneg fun a _ ↦ by
            have hωa := hω_nonneg a
            positivity) hσ_nonneg
      _ = 9 * σ * L₂ * W := by ring

/-- Uniform weighted fourth-derivative bound: for nonnegative weights $\omega_a$ summing to at most
$\sigma$, coefficients $|p_a| \le P_0$ and $0 \le q_a \le Q_0$, and $|t| \le h_b(\sigma, P_0, Q_0)$,
the fourth derivative of $s \mapsto e^{J(s)}$ at $t$ is bounded in magnitude by
$C_4(\sigma, P_0, Q_0) \sum_a \omega_a (p_a^2 + q_a)$. -/
theorem abs_iteratedDeriv_four_exp_quadExpSum_le {A : Type*} [Fintype A]
    {ω p q : A → ℝ} {σ P₀ Q₀ : ℝ}
    (hσ_nonneg : 0 ≤ σ) (hP₀_nonneg : 0 ≤ P₀) (hQ₀_nonneg : 0 ≤ Q₀)
    (hω_nonneg : ∀ a : A, 0 ≤ ω a) (hω_sum : ∑ a : A, ω a ≤ σ)
    (hp : ∀ a : A, |p a| ≤ P₀)
    (hq_nonneg : ∀ a : A, 0 ≤ q a) (hq_le : ∀ a : A, q a ≤ Q₀)
    {t : ℝ} (ht : |t| ≤ fourthHb σ P₀ Q₀) :
    |iteratedDeriv 4 (fun s ↦ Real.exp (quadExpSum ω p q s)) t| ≤
      fourthC4 σ P₀ Q₀ * ∑ a : A, ω a * (p a ^ 2 + q a) := by
  set D₀ := fourthD0 P₀ Q₀
  set W := ∑ a : A, ω a * (p a ^ 2 + q a)
  have hD₀_nonneg : 0 ≤ D₀ := fourthD0_nonneg hP₀_nonneg hQ₀_nonneg
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hω_nonneg a) (add_nonneg (sq_nonneg (p a)) (hq_nonneg a))
  have ht_one : |t| ≤ 1 := ht.trans (fourthHb_le_one hσ_nonneg hP₀_nonneg hQ₀_nonneg)
  have hden_pos : 0 < 1 + D₀ + 3 * σ * D₀ := by positivity
  have hHb_mul : (1 + D₀ + 3 * σ * D₀) * fourthHb σ P₀ Q₀ = 1 :=
    mul_inv_cancel₀ hden_pos.ne'
  have hD₀_t_le_one : D₀ * |t| ≤ 1 := by
    have h₁ : D₀ * |t| ≤ D₀ * fourthHb σ P₀ Q₀ :=
      mul_le_mul_of_nonneg_left ht hD₀_nonneg
    have h₂ : D₀ * fourthHb σ P₀ Q₀ ≤ (1 + D₀ + 3 * σ * D₀) * fourthHb σ P₀ Q₀ :=
      mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hσ_nonneg hD₀_nonneg])
        (fourthHb_nonneg hσ_nonneg hP₀_nonneg hQ₀_nonneg)
    linarith
  have h3σD₀_t_le_one : 3 * σ * D₀ * |t| ≤ 1 := by
    have h₁ : 3 * σ * D₀ * |t| ≤ (3 * σ * D₀) * fourthHb σ P₀ Q₀ :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    have h₂ : (3 * σ * D₀) * fourthHb σ P₀ Q₀ ≤ (1 + D₀ + 3 * σ * D₀) * fourthHb σ P₀ Q₀ :=
      mul_le_mul_of_nonneg_right (by linarith)
        (fourthHb_nonneg hσ_nonneg hP₀_nonneg hQ₀_nonneg)
    linarith
  have hz_le : ∀ a : A, |p a * t - q a * t ^ 2| ≤ D₀ * |t| := fun a ↦
    (inner_basic_bounds hQ₀_nonneg (hp a) (hq_nonneg a) (hq_le a) ht_one).1
  have hexp_z_le : ∀ a : A, Real.exp (p a * t - q a * t ^ 2) ≤ 3 := fun a ↦
    exp_le_three_of_le_one (((le_abs_self _).trans (hz_le a)).trans hD₀_t_le_one)
  have hJ_abs_le_one : |quadExpSum ω p q t| ≤ 1 := by
    have hterm : ∀ a : A, |Real.exp (p a * t - q a * t ^ 2) - 1| ≤ 3 * D₀ * |t| := fun a ↦ by
      calc |Real.exp (p a * t - q a * t ^ 2) - 1|
          ≤ 3 * |p a * t - q a * t ^ 2| :=
            abs_exp_sub_one_le_three_mul_abs ((hz_le a).trans hD₀_t_le_one)
        _ ≤ 3 * (D₀ * |t|) := mul_le_mul_of_nonneg_left (hz_le a) (by norm_num)
        _ = 3 * D₀ * |t| := by ring
    calc |quadExpSum ω p q t|
        ≤ ∑ a : A, ω a * (3 * D₀ * |t|) := weighted_sum_abs_le hω_nonneg hterm
      _ = (∑ a : A, ω a) * (3 * D₀ * |t|) := (Finset.sum_mul _ _ _).symm
      _ ≤ σ * (3 * D₀ * |t|) := mul_le_mul_of_nonneg_right hω_sum (by positivity)
      _ = 3 * σ * D₀ * |t| := by ring
      _ ≤ 1 := h3σD₀_t_le_one
  have hexp_J_le : Real.exp (quadExpSum ω p q t) ≤ 3 :=
    exp_le_three_of_le_one ((le_abs_self _).trans hJ_abs_le_one)
  obtain ⟨hJ₁_m1, hJ₂_m2, hJ₂_b2, hJ₃_b3, hJ₄_b4, hJ₁_sq_c1⟩ :=
    quadExpSum_deriv_bounds hσ_nonneg hP₀_nonneg hQ₀_nonneg hω_nonneg hω_sum hp
      hq_nonneg hq_le ht_one hexp_z_le
  set J₁ := iteratedDeriv 1 (quadExpSum ω p q) t
  set J₂ := iteratedDeriv 2 (quadExpSum ω p q) t
  set J₃ := iteratedDeriv 3 (quadExpSum ω p q) t
  set J₄ := iteratedDeriv 4 (quadExpSum ω p q) t
  rw [iteratedDeriv_four_exp_quadExpSum, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hm₁_nonneg : 0 ≤ fourthM1 σ P₀ Q₀ := fourthM1_nonneg hσ_nonneg hP₀_nonneg hQ₀_nonneg
  have hm₂_nonneg : 0 ≤ fourthM2 σ P₀ Q₀ := fourthM2_nonneg hσ_nonneg hQ₀_nonneg
  have hJ₁_sq_m1 : J₁ ^ 2 ≤ fourthM1 σ P₀ Q₀ ^ 2 := by
    rw [← sq_abs J₁]
    exact pow_le_pow_left₀ (abs_nonneg _) hJ₁_m1 2
  have ht2 : |4 * J₁ * J₃| ≤ 4 * fourthM1 σ P₀ Q₀ * (fourthB3 P₀ Q₀ * W) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_mul (by linarith) hJ₃_b3 (abs_nonneg _) (by positivity)
  have ht3 : |3 * J₂ ^ 2| ≤ 3 * fourthM2 σ P₀ Q₀ * (fourthB2 Q₀ * W) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (sq_nonneg J₂),
      ← sq_abs J₂, sq]
    linarith [mul_le_mul hJ₂_m2 hJ₂_b2 (abs_nonneg _) hm₂_nonneg]
  have ht4 : |6 * J₁ ^ 2 * J₂| ≤ 6 * fourthM1 σ P₀ Q₀ ^ 2 * (fourthB2 Q₀ * W) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_nonneg (sq_nonneg J₁)]
    exact mul_le_mul (by linarith) hJ₂_b2 (abs_nonneg _) (by positivity)
  have ht5 : |J₁ ^ 4| ≤ fourthC1 σ Q₀ * W * fourthM1 σ P₀ Q₀ ^ 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ J₁ ^ 4), show J₁ ^ 4 = J₁ ^ 2 * J₁ ^ 2 by ring]
    exact mul_le_mul hJ₁_sq_c1 hJ₁_sq_m1 (sq_nonneg J₁)
      (mul_nonneg (fourthC1_nonneg hσ_nonneg hQ₀_nonneg) hW_nonneg)
  have hsum5 :
      |J₄ + 4 * J₁ * J₃ + 3 * J₂ ^ 2 + 6 * J₁ ^ 2 * J₂ + J₁ ^ 4| ≤
        (fourthB4 P₀ Q₀ + 4 * fourthM1 σ P₀ Q₀ * fourthB3 P₀ Q₀ +
          3 * fourthM2 σ P₀ Q₀ * fourthB2 Q₀ + 6 * fourthM1 σ P₀ Q₀ ^ 2 * fourthB2 Q₀ +
          fourthC1 σ Q₀ * fourthM1 σ P₀ Q₀ ^ 2) * W := by
    have h12 := abs_add_le J₄ (4 * J₁ * J₃)
    have h123 := abs_add_le (J₄ + 4 * J₁ * J₃) (3 * J₂ ^ 2)
    have h1234 := abs_add_le (J₄ + 4 * J₁ * J₃ + 3 * J₂ ^ 2) (6 * J₁ ^ 2 * J₂)
    have h12345 := abs_add_le (J₄ + 4 * J₁ * J₃ + 3 * J₂ ^ 2 + 6 * J₁ ^ 2 * J₂) (J₁ ^ 4)
    linarith
  calc Real.exp (quadExpSum ω p q t) *
          |J₄ + 4 * J₁ * J₃ + 3 * J₂ ^ 2 + 6 * J₁ ^ 2 * J₂ + J₁ ^ 4|
      ≤ 3 * ((fourthB4 P₀ Q₀ + 4 * fourthM1 σ P₀ Q₀ * fourthB3 P₀ Q₀ +
          3 * fourthM2 σ P₀ Q₀ * fourthB2 Q₀ + 6 * fourthM1 σ P₀ Q₀ ^ 2 * fourthB2 Q₀ +
          fourthC1 σ Q₀ * fourthM1 σ P₀ Q₀ ^ 2) * W) :=
        mul_le_mul hexp_J_le hsum5 (abs_nonneg _) (by norm_num)
    _ = fourthC4 σ P₀ Q₀ * W := by rw [fourthC4_def]; ring

/-- Existential form of the uniform weighted fourth-derivative bound: for any nonnegative
parameters $\sigma, P_0, Q_0$, there exist $h_b > 0$ and $C_4 \ge 0$ depending only on
$(\sigma, P_0, Q_0)$ that bound $|(e^J)^{(4)}(t)| \le C_4 \sum_a \omega_a (p_a^2 + q_a)$ for every
finite index type $A$, admissible family $(\omega, p, q)$, and $|t| \le h_b$. -/
theorem exists_weighted_fourth_deriv_bound.{u} {σ P₀ Q₀ : ℝ}
    (hσ_nonneg : 0 ≤ σ) (hP₀_nonneg : 0 ≤ P₀) (hQ₀_nonneg : 0 ≤ Q₀) :
    ∃ h_b > 0, ∃ C₄ ≥ 0,
      ∀ {A : Type u} [Fintype A] {ω p q : A → ℝ},
        (∀ a : A, 0 ≤ ω a) →
        ∑ a : A, ω a ≤ σ →
        (∀ a : A, |p a| ≤ P₀) →
        (∀ a : A, 0 ≤ q a) →
        (∀ a : A, q a ≤ Q₀) →
        ∀ {t : ℝ}, |t| ≤ h_b →
          |iteratedDeriv 4 (fun s ↦ Real.exp (quadExpSum ω p q s)) t| ≤
            C₄ * ∑ a : A, ω a * (p a ^ 2 + q a) :=
  ⟨fourthHb σ P₀ Q₀, fourthHb_pos hσ_nonneg hP₀_nonneg hQ₀_nonneg,
    fourthC4 σ P₀ Q₀, fourthC4_nonneg hσ_nonneg hP₀_nonneg hQ₀_nonneg,
    fun hω hsum hp hq0 hqQ _ ht ↦
      abs_iteratedDeriv_four_exp_quadExpSum_le hσ_nonneg hP₀_nonneg hQ₀_nonneg
        hω hsum hp hq0 hqQ ht⟩

/-! ### Vanishing odd derivatives and fourth-order Taylor upper bound for even functions -/

/-- Every odd-order iterated derivative of an even function $F : \mathbb{R} \to \mathbb{R}$
vanishes at $0$. -/
theorem iteratedDeriv_odd_zero_of_even {F : ℝ → ℝ} {n : ℕ} (hn : Odd n)
    (hF_even : ∀ t : ℝ, F (-t) = F t) :
    iteratedDeriv n F 0 = 0 := by
  have hcomp : iteratedDeriv n (fun x ↦ F (-x)) 0 = (-1 : ℝ) ^ n * iteratedDeriv n F (-0) := by
    simpa only [smul_eq_mul] using iteratedDeriv_comp_neg n F 0
  have hfun : (fun x ↦ F (-x)) = F := funext hF_even
  rw [hfun, neg_zero, hn.neg_one_pow] at hcomp
  linarith

/-- The first derivative of an even function $F : \mathbb{R} \to \mathbb{R}$ vanishes at $0$. -/
theorem deriv_zero_of_even {F : ℝ → ℝ} (hF_even : ∀ t : ℝ, F (-t) = F t) :
    deriv F 0 = 0 := by
  rw [← iteratedDeriv_one]
  exact iteratedDeriv_odd_zero_of_even odd_one hF_even

/-- The third iterated derivative of an even function $F : \mathbb{R} \to \mathbb{R}$ vanishes at
$0$. -/
theorem iteratedDeriv_three_zero_of_even {F : ℝ → ℝ} (hF_even : ∀ t : ℝ, F (-t) = F t) :
    iteratedDeriv 3 F 0 = 0 :=
  iteratedDeriv_odd_zero_of_even ⟨1, by ring⟩ hF_even

private lemma nonpos_on_Icc_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hg₀ : g 0 ≤ 0) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc 0 γ, g' t ≤ 0) :
    ∀ t ∈ Set.Icc 0 γ, g t ≤ 0 := by
  have hdiff : Differentiable ℝ g := fun t ↦ (hg t).differentiableAt
  have hanti : AntitoneOn g (Set.Icc 0 γ) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 γ) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun x hx ↦ by
        rw [(hg x).deriv]
        exact hg' x (interior_subset hx)
  intro t ht
  exact (hanti ⟨le_rfl, hγ⟩ ht ht.1).trans hg₀

/-- Fourth-order Taylor upper bound for a $C^4$ even function $F : \mathbb{R} \to \mathbb{R}$ with
$F(0) = 1$: if $|F^{(4)}(t)| \le M_4$ for all $|t| \le h_b$, then for every $0 \le \gamma \le h_b$,
$$F(\gamma) \le 1 + \frac{\gamma^2}{2} F''(0) + \frac{M_4 \gamma^4}{24}.$$ -/
theorem even_four_taylor_upper_bound {F : ℝ → ℝ} {h_b M₄ γ : ℝ}
    (hF_smooth : ContDiff ℝ 4 F) (hF_zero : F 0 = 1) (hF_even : ∀ t : ℝ, F (-t) = F t)
    (hF_four : ∀ t : ℝ, |t| ≤ h_b → |iteratedDeriv 4 F t| ≤ M₄)
    (hγ_nonneg : 0 ≤ γ) (hγ_le : γ ≤ h_b) :
    F γ ≤ 1 + (γ ^ 2 / 2) * iteratedDeriv 2 F 0 + M₄ * γ ^ 4 / 24 := by
  set c₂ := iteratedDeriv 2 F 0
  let G₀ : ℝ → ℝ := fun t ↦ F t - (1 + (t ^ 2 / 2) * c₂ + M₄ * t ^ 4 / 24)
  let G₁ : ℝ → ℝ := fun t ↦ iteratedDeriv 1 F t - (t * c₂ + M₄ * t ^ 3 / 6)
  let G₂ : ℝ → ℝ := fun t ↦ iteratedDeriv 2 F t - (c₂ + M₄ * t ^ 2 / 2)
  let G₃ : ℝ → ℝ := fun t ↦ iteratedDeriv 3 F t - M₄ * t
  let G₄ : ℝ → ℝ := fun t ↦ iteratedDeriv 4 F t - M₄
  have hd₀ : Differentiable ℝ (iteratedDeriv 0 F) :=
    hF_smooth.differentiable_iteratedDeriv 0 (by decide)
  have hd₁ : Differentiable ℝ (iteratedDeriv 1 F) :=
    hF_smooth.differentiable_iteratedDeriv 1 (by decide)
  have hd₂ : Differentiable ℝ (iteratedDeriv 2 F) :=
    hF_smooth.differentiable_iteratedDeriv 2 (by decide)
  have hd₃ : Differentiable ℝ (iteratedDeriv 3 F) :=
    hF_smooth.differentiable_iteratedDeriv 3 (by decide)
  have hG₀ : ∀ t, HasDerivAt G₀ (G₁ t) t := by
    intro t
    have hF' : HasDerivAt F (iteratedDeriv 1 F t) t := by
      have h := (hd₀ t).hasDerivAt
      rw [iteratedDeriv_zero] at h
      rwa [iteratedDeriv_one]
    have hp₁ : HasDerivAt (fun s : ℝ ↦ 1 + (s ^ 2 / 2) * c₂ + M₄ * s ^ 4 / 24)
        (t * c₂ + M₄ * t ^ 3 / 6) t := by
      have hs2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * c₂) (t * c₂) t := by
        convert ((hasDerivAt_pow 2 t).div_const 2).mul_const c₂ using 1
        ring
      have hs4 : HasDerivAt (fun s : ℝ ↦ M₄ * s ^ 4 / 24) (M₄ * t ^ 3 / 6) t := by
        convert ((hasDerivAt_pow 4 t).const_mul M₄).div_const 24 using 1
        ring
      convert ((hasDerivAt_const t (1 : ℝ)).add hs2).add hs4 using 1
      ring
    exact hF'.sub hp₁
  have hG₁ : ∀ t, HasDerivAt G₁ (G₂ t) t := by
    intro t
    have hF'' : HasDerivAt (iteratedDeriv 1 F) (iteratedDeriv 2 F t) t := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ (n := 1)]
      exact (hd₁ t).hasDerivAt
    have hp₂ : HasDerivAt (fun s : ℝ ↦ s * c₂ + M₄ * s ^ 3 / 6)
        (c₂ + M₄ * t ^ 2 / 2) t := by
      have hs1 : HasDerivAt (fun s : ℝ ↦ s * c₂) c₂ t := by
        simpa only [one_mul] using (hasDerivAt_id' t).mul_const c₂
      have hs3 : HasDerivAt (fun s : ℝ ↦ M₄ * s ^ 3 / 6) (M₄ * t ^ 2 / 2) t := by
        convert ((hasDerivAt_pow 3 t).const_mul M₄).div_const 6 using 1
        ring
      exact hs1.add hs3
    exact hF''.sub hp₂
  have hG₂ : ∀ t, HasDerivAt G₂ (G₃ t) t := by
    intro t
    have hF''' : HasDerivAt (iteratedDeriv 2 F) (iteratedDeriv 3 F t) t := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ (n := 2)]
      exact (hd₂ t).hasDerivAt
    have hp₃ : HasDerivAt (fun s : ℝ ↦ c₂ + M₄ * s ^ 2 / 2) (M₄ * t) t := by
      have hs2 : HasDerivAt (fun s : ℝ ↦ M₄ * s ^ 2 / 2) (M₄ * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul M₄).div_const 2 using 1
        ring
      convert (hasDerivAt_const t c₂).add hs2 using 1
      ring
    exact hF'''.sub hp₃
  have hG₃ : ∀ t, HasDerivAt G₃ (G₄ t) t := by
    intro t
    have hF'''' : HasDerivAt (iteratedDeriv 3 F) (iteratedDeriv 4 F t) t := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ (n := 3)]
      exact (hd₃ t).hasDerivAt
    have hp₄ : HasDerivAt (fun s : ℝ ↦ M₄ * s) M₄ t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul M₄
    exact hF''''.sub hp₄
  have hG₄_nonpos : ∀ t ∈ Set.Icc 0 γ, G₄ t ≤ 0 := by
    intro t ht
    have ht_abs : |t| ≤ h_b := by
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans hγ_le
    have hbound : iteratedDeriv 4 F t ≤ M₄ := (le_abs_self _).trans (hF_four t ht_abs)
    change iteratedDeriv 4 F t - M₄ ≤ 0
    linarith
  have hG₃_zero : G₃ 0 ≤ 0 := by
    change iteratedDeriv 3 F 0 - M₄ * 0 ≤ 0
    rw [iteratedDeriv_three_zero_of_even hF_even]
    norm_num
  have hG₃_nonpos : ∀ t ∈ Set.Icc 0 γ, G₃ t ≤ 0 :=
    nonpos_on_Icc_of_hasDerivAt_nonpos hγ_nonneg hG₃_zero hG₃ hG₄_nonpos
  have hG₂_zero : G₂ 0 ≤ 0 := by
    change c₂ - (c₂ + M₄ * 0 ^ 2 / 2) ≤ 0
    norm_num
  have hG₂_nonpos : ∀ t ∈ Set.Icc 0 γ, G₂ t ≤ 0 :=
    nonpos_on_Icc_of_hasDerivAt_nonpos hγ_nonneg hG₂_zero hG₂ hG₃_nonpos
  have hG₁_zero : G₁ 0 ≤ 0 := by
    change iteratedDeriv 1 F 0 - (0 * c₂ + M₄ * 0 ^ 3 / 6) ≤ 0
    rw [iteratedDeriv_one, deriv_zero_of_even hF_even]
    norm_num
  have hG₁_nonpos : ∀ t ∈ Set.Icc 0 γ, G₁ t ≤ 0 :=
    nonpos_on_Icc_of_hasDerivAt_nonpos hγ_nonneg hG₁_zero hG₁ hG₂_nonpos
  have hG₀_zero : G₀ 0 ≤ 0 := by
    change F 0 - (1 + (0 ^ 2 / 2) * c₂ + M₄ * 0 ^ 4 / 24) ≤ 0
    rw [hF_zero]
    norm_num
  have hG₀_γ : G₀ γ ≤ 0 :=
    nonpos_on_Icc_of_hasDerivAt_nonpos hγ_nonneg hG₀_zero hG₀ hG₁_nonpos γ ⟨hγ_nonneg, le_rfl⟩
  change F γ - (1 + (γ ^ 2 / 2) * c₂ + M₄ * γ ^ 4 / 24) ≤ 0 at hG₀_γ
  linarith

/-- Symmetric version of `even_four_taylor_upper_bound` valid on the two-sided interval
$|\gamma| \le h_b$. -/
theorem even_four_taylor_upper_bound_abs {F : ℝ → ℝ} {h_b M₄ γ : ℝ}
    (hF_smooth : ContDiff ℝ 4 F) (hF_zero : F 0 = 1) (hF_even : ∀ t : ℝ, F (-t) = F t)
    (hF_four : ∀ t : ℝ, |t| ≤ h_b → |iteratedDeriv 4 F t| ≤ M₄)
    (hγ : |γ| ≤ h_b) :
    F γ ≤ 1 + (γ ^ 2 / 2) * iteratedDeriv 2 F 0 + M₄ * γ ^ 4 / 24 := by
  rcases le_or_gt 0 γ with hnonneg | hneg
  · exact even_four_taylor_upper_bound hF_smooth hF_zero hF_even hF_four
      hnonneg ((le_abs_self γ).trans hγ)
  · have hbound := even_four_taylor_upper_bound hF_smooth hF_zero hF_even hF_four
      (neg_nonneg.mpr hneg.le) ((le_abs_self (-γ)).trans (by simpa only [abs_neg] using hγ))
    rw [hF_even γ] at hbound
    linarith [show (-γ) ^ 2 = γ ^ 2 by ring, show (-γ) ^ 4 = γ ^ 4 by ring]

end Papers.arxiv_2609_08885
