module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabadwip Sarkar, Pradip Das, "Sharp Hankel
   and Hermitian--Toeplitz Determinants Involving Logarithmic and Inverse Logarithmic
   Coefficients for the class \(\mathcal{S}_{car}^*\)", arXiv:2608.05915,
   https://arxiv.org/abs/2608.05915. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05915.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential

/-!
# Second Hankel Determinant of Inverse Logarithmic Coefficients for $\mathcal{S}_{car}^*$

This module formalizes Section 3, Theorem 3.2 of N. Sarkar and P. Das (`arXiv:2608.05915`,
`NS_PD.tex`, lines 375--494), establishing the exact Taylor,
Carathéodory, and Libera--Złotkiewicz formulas for the second Hankel determinant
$H_{2,1}(F_{f^{-1}}/2) = \Gamma_1 \Gamma_3 - \Gamma_2^2$ of inverse logarithmic coefficients in
$\mathcal{S}_{car}^*$, the sharp upper bound $|H_{2,1}(F_{f^{-1}}/2)| \le 71/324$, the extremal
function $f_2(z) = z \exp\bigl(\frac{4}{3} z + \frac{1}{3} z^2\bigr)$ attaining $71/324$, and the
disproof showing no $f \in \mathcal{S}_{car}^*$ has $(a_2, a_3) = (4/3, 4/3)$.

## Main declarations

- `invLogHankelDet_two_one_eq_taylor`: Taylor-coefficient identity
  $H_{2,1}(F_{f^{-1}}/2) = \frac{1}{48}(13 a_2^4 - 12 a_2^2 a_3 - 12 a_3^2 + 12 a_2 a_4)$.
- `invLogHankelDet_two_one_eq_caratheodory`: Carathéodory-coefficient identity
  $H_{2,1}(F_{f^{-1}}/2) = \frac{1}{5184}(167 c_1^4 - 216 c_1^2 c_2 + 192 c_1 c_3 - 144 c_2^2)$.
- `invLogHankelDet_two_one_eq_tau`: Libera--Złotkiewicz parameterization of
  $H_{2,1}(F_{f^{-1}}/2)$.
- `norm_invLogHankelDet_two_one_le`: Theorem 3.2 sharp upper bound
  $|H_{2,1}(F_{f^{-1}}/2)| \le 71/324$ on $\mathcal{S}_{car}^*$.
- `invLogHankelExtremalFun`, `isCardioidStarlike_invLogHankelExtremalFun`,
  `taylorCoeff_invLogHankelExtremalFun`, `invLogCoeff_invLogHankelExtremalFun`,
  `invLogHankelDet_two_one_invLogHankelExtremalFun`,
  `exists_isCardioidStarlike_norm_invLogHankelDet_two_one_eq`: sharpness at $71/324$ via
  $f_2(z) = z \exp\bigl(\frac{4}{3} z + \frac{1}{3} z^2\bigr)$.
- `not_exists_isCardioidStarlike_coeff_four_thirds_four_thirds`: disproof of the claimed witness
  coefficients $(a_2, a_3) = (4/3, 4/3)$ in `NS_PD.tex` (line 485).

## Source correspondence

In `NS_PD.tex` (`arXiv:2608.05915`):

- Section 3, Theorem 3.2 (lines 375--494), `\eqref{eq:Hinv1}`--`\eqref{eq:Hinv5}`, and sharpness
  witness (lines 485--493): `invLogHankelDet_two_one_eq_taylor`,
  `invLogHankelDet_two_one_eq_caratheodory`, `invLogHankelDet_two_one_eq_tau`,
  `norm_invLogHankelDet_two_one_le`, `invLogHankelExtremalFun`,
  `exists_isCardioidStarlike_norm_invLogHankelDet_two_one_eq`, and
  `not_exists_isCardioidStarlike_coeff_four_thirds_four_thirds`.

## Formalization Notes

Theorem 3.2 (`|H_{2,1}(F_{f^{-1}}/2)| ≤ 71/324` and its sharpness) holds as stated. In the proof
of `NS_PD.tex`: (1) line 387 prints $16 a_2^4$ instead of $13 a_2^4$ (while lines 388--389 give the
correct Carathéodory polynomial); (2) line 468 omits the constant factor $71$ in the denominator
of $g(t)$; and (3) lines 485--492 list $a_3 = 4/3$ instead of $a_3 = 11/9$ for the extremal
function — no $f \in \mathcal{S}_{car}^*$ satisfies $a_2 = 4/3$ and $a_3 = 4/3$. The extremal
function corresponding to $\tau_1 = 1$ is $f_2(z) = z \exp(\frac{4}{3} z + \frac{1}{3} z^2)$ with
$a_2 = 4/3, a_3 = 11/9, a_4 = 68/81$ and $H_{2,1}(F_{f_2^{-1}}/2) = 71/324$. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_05915

open Complex PaperLib.Complex Metric Set

/-! ### Algebraic identities for $H_{2,1}(F_{f^{-1}}/2)$ -/

section Identities

/-- Second Hankel determinant of inverse logarithmic coefficients in terms of Taylor coefficients
(corrected `\eqref{eq:Hinv1}`, `NS_PD.tex` line 387 with $13 a_2^4$):
$H_{2,1}(F_{f^{-1}}/2) = \frac{1}{48}(13 a_2^4 - 12 a_2^2 a_3 - 12 a_3^2 + 12 a_2 a_4)$. -/
theorem invLogHankelDet_two_one_eq_taylor {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invLogHankelDet f 2 1 =
      (1 / 48 : ℂ) *
        (13 * taylorCoeffZero f 2 ^ 4 - 12 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 -
          12 * taylorCoeffZero f 3 ^ 2 + 12 * taylorCoeffZero f 2 * taylorCoeffZero f 4) :=
  hf.invLogHankelDet_two_one_eq_taylorCoeffZero

/-- Carathéodory-coefficient formula for $H_{2,1}(F_{f^{-1}}/2)$ (`\eqref{eq:Hinv1}`, line 389):
$H_{2,1}(F_{f^{-1}}/2) = \frac{1}{5184}(167 c_1^4 - 216 c_1^2 c_2 + 192 c_1 c_3 - 144 c_2^2)$. -/
theorem invLogHankelDet_two_one_eq_caratheodory {f p : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized f z = cardioidKernel (cayleySchwarzMap p z)) :
    let c₁ : ℂ := deriv p 0
    let c₂ : ℂ := iteratedDeriv 2 p 0 / 2
    let c₃ : ℂ := iteratedDeriv 3 p 0 / 6
    invLogHankelDet f 2 1 =
      (1 / 5184 : ℂ) * (167 * c₁ ^ 4 - 216 * c₁ ^ 2 * c₂ + 192 * c₁ * c₃ - 144 * c₂ ^ 2) := by
  intro c₁ c₂ c₃
  obtain ⟨_, _, _, _, _, _, hG1, hG2, hG3⟩ :=
    cardioidStarlike_coeff_eq_of_logDerivNormalized_eq hf hne hp heq
  rw [invLogHankelDet_two_one, hG1, hG2, hG3]
  ring

/-- Libera--Złotkiewicz parameterization of the Carathéodory polynomial for
$H_{2,1}(F_{f^{-1}}/2)$ (`\eqref{eq:Hinv2}`, lines 397--398). -/
theorem invLogHankelDet_two_one_eq_tau (τ₁ : ℝ) (τ₂ τ₃ : ℂ) :
    let c₁ : ℂ := 2 * (τ₁ : ℂ)
    let c₂ : ℂ := 2 * (τ₁ : ℂ) ^ 2 + 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * τ₂
    let c₃ : ℂ :=
      2 * (τ₁ : ℂ) ^ 3 + 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ -
        2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ ^ 2 +
        2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃
    (1 / 5184 : ℂ) * (167 * c₁ ^ 4 - 216 * c₁ ^ 2 * c₂ + 192 * c₁ * c₃ - 144 * c₂ ^ 2) =
      (1 / 324 : ℂ) *
        (71 * (τ₁ : ℂ) ^ 4 - 84 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
          12 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2 +
          48 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃) := by
  dsimp only
  push_cast
  ring

end Identities

/-! ### Sharp upper bound $|H_{2,1}(F_{f^{-1}}/2)| \le 71/324$ -/

section UpperBound

private lemma invLogHankel_branch_phi_le {t : ℝ} :
    (36 + 60 * t - 167 * t ^ 2) / 324 ≤ 71 / 324 := by
  have hid : 71 - (36 + 60 * t - 167 * t ^ 2) =
      167 * (t - 30 / 167) ^ 2 + 4945 / 167 := by ring
  nlinarith [sq_nonneg (t - 30 / 167)]

private lemma invLogHankel_branch_psi_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (36 - 24 * t + 59 * t ^ 2) / 324 *
        Real.sqrt ((360 - 76 * t) / (71 * (3 + t))) ≤
      71 / 324 := by
  have hP_pos : 0 < 36 - 24 * t + 59 * t ^ 2 := by
    have : 36 - 24 * t + 59 * t ^ 2 = 59 * (t - 12 / 59) ^ 2 + 1980 / 59 := by ring
    nlinarith [sq_nonneg (t - 12 / 59)]
  have hQ_nonneg : 0 ≤ 360 - 76 * t := by linarith
  have hden_pos : 0 < 71 * (3 + t) := by linarith
  have hrad_nonneg : 0 ≤ (360 - 76 * t) / (71 * (3 + t)) :=
    div_nonneg hQ_nonneg hden_pos.le
  have hlhs_nonneg : 0 ≤ (36 - 24 * t + 59 * t ^ 2) / 324 *
      Real.sqrt ((360 - 76 * t) / (71 * (3 + t))) := by
    exact mul_nonneg (div_nonneg hP_pos.le (by norm_num)) (Real.sqrt_nonneg _)
  have hdiff :
      71 ^ 3 * (3 + t) - (36 - 24 * t + 59 * t ^ 2) ^ 2 * (360 - 76 * t) =
        (1 - t) *
          (607173 + t * (1685660 - 182308 * t) + t ^ 3 * (1203836 - 264556 * t)) := by
    ring
  have hpos1 : 0 < 1 - t := sub_pos.mpr ht1
  have hpos2 : 0 ≤ t * (1685660 - 182308 * t) := by nlinarith
  have hpos3 : 0 ≤ t ^ 3 * (1203836 - 264556 * t) := by
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have hfac : 0 ≤ 1203836 - 264556 * t := by linarith
    exact mul_nonneg ht3 hfac
  have hpoly_le : (36 - 24 * t + 59 * t ^ 2) ^ 2 * (360 - 76 * t) ≤ 71 ^ 3 * (3 + t) := by
    have : 0 ≤ (1 - t) *
        (607173 + t * (1685660 - 182308 * t) + t ^ 3 * (1203836 - 264556 * t)) := by
      nlinarith
    linarith
  have hsq_le :
      ((36 - 24 * t + 59 * t ^ 2) / 324 *
          Real.sqrt ((360 - 76 * t) / (71 * (3 + t)))) ^ 2 ≤
        (71 / 324 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_nonneg]
    have hdiv : ((36 - 24 * t + 59 * t ^ 2) / 324) ^ 2 * ((360 - 76 * t) / (71 * (3 + t))) =
        (36 - 24 * t + 59 * t ^ 2) ^ 2 * (360 - 76 * t) / (324 ^ 2 * (71 * (3 + t))) := by
      field_simp [hden_pos.ne']
    rw [hdiv]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 324 ^ 2 * (71 * (3 + t)))]
    have hrhs : (71 / 324 : ℝ) ^ 2 * (324 ^ 2 * (71 * (3 + t))) = 71 ^ 3 * (3 + t) := by ring
    linarith
  nlinarith [hlhs_nonneg]

private lemma invLogHankel_case_interior {τ₁ : ℝ} (h0 : 0 < τ₁) (h1 : τ₁ < 1)
    {τ₂ τ₃ : ℂ} (hτ₂ : τ₂ ∈ Metric.closedBall (0 : ℂ) 1)
    (hτ₃ : τ₃ ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(1 / 324 : ℂ) *
        (71 * (τ₁ : ℂ) ^ 4 - 84 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
          12 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2 +
          48 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃)‖ ≤
      71 / 324 := by
  have hτ₂_le : ‖τ₂‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hτ₂
  have hτ₃_le : ‖τ₃‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hτ₃
  have h1t : 0 < 1 - τ₁ ^ 2 := by nlinarith
  have h1m : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
  let A : ℝ := 71 * τ₁ ^ 3 / (48 * (1 - τ₁ ^ 2))
  let B : ℝ := -(7 / 4) * τ₁
  let C : ℝ := -(3 + τ₁ ^ 2) / (4 * τ₁)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_neg : B < 0 := by dsimp [B]; linarith
  have hC_neg : C < 0 := by
    dsimp [C]
    exact div_neg_of_neg_of_pos (by nlinarith) (by linarith)
  have hscale_pos : 0 < 48 * τ₁ * (1 - τ₁ ^ 2) := by positivity
  have hfactor :
      71 * (τ₁ : ℂ) ^ 4 - 84 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
          12 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2 =
        (((48 * τ₁ * (1 - τ₁ ^ 2) : ℝ) : ℂ)) *
          ((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) := by
    have h1tc : (1 : ℂ) - (τ₁ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1t.ne'
    have hτ1c : (τ₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
    dsimp [A, B, C]
    push_cast
    field_simp [h1tc, hτ1c]
    ring
  have hterm1 :
      ‖71 * (τ₁ : ℂ) ^ 4 - 84 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
          12 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2‖ =
        48 * τ₁ * (1 - τ₁ ^ 2) * ‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ := by
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale_pos]
  have hterm2 :
      ‖48 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃‖ ≤
        48 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) := by
    have hrew :
        48 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃ =
          (((48 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) : ℝ) : ℂ)) * τ₃ := by
      push_cast
      ring
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hscale_pos.le h1m)]
    calc
      48 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) * ‖τ₃‖
          ≤ 48 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hτ₃_le (mul_nonneg hscale_pos.le h1m)
      _ = 48 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) := mul_one _
  have htri :
      ‖(1 / 324 : ℂ) *
          (71 * (τ₁ : ℂ) ^ 4 - 84 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
            12 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2 +
            48 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃)‖ ≤
        4 / 27 * τ₁ * (1 - τ₁ ^ 2) *
          (‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ + 1 - ‖τ₂‖ ^ 2) := by
    have h324 : ‖(1 / 324 : ℂ)‖ = 1 / 324 := by
      rw [show (1 / 324 : ℂ) = ((1 / 324 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    rw [norm_mul, h324]
    have hadd := norm_add_le
      (71 * (τ₁ : ℂ) ^ 4 - 84 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
        12 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2)
      (48 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃)
    rw [hterm1] at hadd
    linarith
  have hAC_neg : A * C < 0 := mul_neg_of_pos_of_neg hA_pos hC_neg
  have habsC_gt : 1 < |C| := by
    rw [abs_of_neg hC_neg]
    dsimp [C]
    rw [neg_div, neg_neg, one_lt_div (by linarith : (0 : ℝ) < 4 * τ₁)]
    nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 3 - τ₁ by linarith)]
  have hC2_inv : C ^ (-2 : ℤ) = 1 / C ^ 2 := by
    rw [zpow_neg, one_div]
    norm_cast
  have hcond1 : ¬ (-4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)) := by
    intro ⟨_, hlt⟩
    linarith [abs_nonneg B, habsC_gt]
  have hmin_le : min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) ≤ B ^ 2 := by
    refine le_trans (min_le_right _ _) ?_
    rw [hC2_inv]
    have hC2 : 1 < C ^ 2 := by
      have : 1 < |C| ^ 2 := by nlinarith
      rwa [sq_abs] at this
    have hinv : 1 / C ^ 2 - 1 < 0 := by
      have : 1 / C ^ 2 < 1 := (div_lt_one (by positivity)).mpr hC2
      linarith
    have hneg : -4 * A * C * (1 / C ^ 2 - 1) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hinv
    linarith [sq_nonneg B]
  have hbranchR1 : ¬ (|C| * (|B| + 4 * |A|) ≤ |A * B|) := by
    rw [abs_of_neg hC_neg, abs_of_neg hB_neg, abs_of_pos hA_pos,
      abs_of_neg (mul_neg_of_pos_of_neg hA_pos hB_neg)]
    have hid : (-C) * (-B + 4 * A) - -(A * B) =
        3 * (84 + 228 * τ₁ ^ 2 - 99 * τ₁ ^ 4) / (192 * (1 - τ₁ ^ 2)) := by
      dsimp [A, B, C]
      field_simp [h0.ne', h1t.ne']
      ring
    have hnum_pos : 0 < 84 + 228 * τ₁ ^ 2 - 99 * τ₁ ^ 4 := by
      have ht2 : 0 < τ₁ ^ 2 := sq_pos_of_pos h0
      have ht1 : τ₁ ^ 2 < 1 := by nlinarith
      nlinarith
    have hpos : 0 < 3 * (84 + 228 * τ₁ ^ 2 - 99 * τ₁ ^ 4) / (192 * (1 - τ₁ ^ 2)) :=
      div_pos (by linarith) (by linarith)
    linarith
  have hmax_eq : choiKimSugawaY A B C = choiKimSugawaR A B C :=
    choiKimSugawaY_of_mul_neg_of_otherwise hAC_neg hcond1 hmin_le
  have hcoef : 0 ≤ 4 / 27 * τ₁ * (1 - τ₁ ^ 2) := by positivity
  have hstep :
      ‖(1 / 324 : ℂ) *
          (71 * (τ₁ : ℂ) ^ 4 - 84 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
            12 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2 +
            48 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃)‖ ≤
        4 / 27 * τ₁ * (1 - τ₁ ^ 2) * choiKimSugawaR A B C := by
    calc
      _ ≤ 4 / 27 * τ₁ * (1 - τ₁ ^ 2) *
            (‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ + 1 - ‖τ₂‖ ^ 2) := htri
      _ ≤ 4 / 27 * τ₁ * (1 - τ₁ ^ 2) * choiKimSugawaY A B C :=
        mul_le_mul_of_nonneg_left ((lem_max A B C).2.1 τ₂ hτ₂) hcoef
      _ = 4 / 27 * τ₁ * (1 - τ₁ ^ 2) * choiKimSugawaR A B C := by rw [hmax_eq]
  refine hstep.trans ?_
  by_cases hbranchR2 : |A * B| ≤ |C| * (|B| - 4 * |A|)
  · rw [choiKimSugawaR_of_le_second hAC_neg hbranchR2,
      abs_of_pos hA_pos, abs_of_neg hB_neg, abs_of_neg hC_neg]
    have heval : 4 / 27 * τ₁ * (1 - τ₁ ^ 2) * (-A + -B + -C) =
        (36 + 60 * τ₁ ^ 2 - 167 * τ₁ ^ 4) / 324 := by
      dsimp [A, B, C]
      field_simp [h0.ne', h1t.ne']
      ring
    rw [heval]
    have := invLogHankel_branch_phi_le (t := τ₁ ^ 2)
    linarith [show (τ₁ ^ 2) ^ 2 = τ₁ ^ 4 by ring]
  · have hR1_lt : |A * B| < |C| * (|B| + 4 * |A|) := not_le.mp hbranchR1
    have hR2_lt : |C| * (|B| - 4 * |A|) < |A * B| := not_le.mp hbranchR2
    rw [choiKimSugawaR_of_otherwise hR1_lt hR2_lt, abs_of_pos hA_pos, abs_of_neg hC_neg]
    have hfac1 : 4 / 27 * τ₁ * (1 - τ₁ ^ 2) * (A + -C) =
        (36 - 24 * τ₁ ^ 2 + 59 * τ₁ ^ 4) / 324 := by
      dsimp [A, C]
      field_simp [h0.ne', h1t.ne']
      ring
    have hfac2 : 1 - B ^ 2 / (4 * A * C) = (360 - 76 * τ₁ ^ 2) / (71 * (3 + τ₁ ^ 2)) := by
      dsimp [A, B, C]
      have h3t : 3 + τ₁ ^ 2 ≠ 0 := by positivity
      field_simp [h0.ne', h1t.ne', h3t]
      ring
    rw [← mul_assoc, hfac1, hfac2]
    have hpsi := invLogHankel_branch_psi_le (t := τ₁ ^ 2) (sq_pos_of_pos h0) (by nlinarith)
    simpa only [show (τ₁ ^ 2) ^ 2 = τ₁ ^ 4 by ring] using hpsi

/-- Theorem 3.2 (`NS_PD.tex`, lines 375--381): for every $f \in \mathcal{S}_{car}^*$,
$|H_{2,1}(F_{f^{-1}}/2)| \le \frac{71}{324}$. -/
theorem norm_invLogHankelDet_two_one_le {f : ℂ → ℂ} (hf : IsCardioidStarlike f) :
    ‖invLogHankelDet f 2 1‖ ≤ 71 / 324 := by
  obtain ⟨u, q, hu, hq, hre, him, _, _, _, _, _, _, hG1, hG2, hG3⟩ :=
    cardioidStarlike_exists_isNormalizedCaratheodory_coeffs_nonneg hf
  obtain ⟨τ₁, τ₂, τ₃, hτ₁, hτ₂, hτ₃, hc1, hc2, hc3⟩ := lem_coeff2 hq hre him
  have hrot : u ^ 4 * invLogHankelDet f 2 1 =
      (1 / 5184 : ℂ) *
        (167 * (deriv q 0) ^ 4 - 216 * (deriv q 0) ^ 2 * (iteratedDeriv 2 q 0 / 2) +
          192 * deriv q 0 * (iteratedDeriv 3 q 0 / 6) -
          144 * (iteratedDeriv 2 q 0 / 2) ^ 2) := by
    rw [invLogHankelDet_two_one]
    have hmul : u ^ 4 * (invLogCoeff f 1 * invLogCoeff f 3 - invLogCoeff f 2 ^ 2) =
        (u * invLogCoeff f 1) * (u ^ 3 * invLogCoeff f 3) - (u ^ 2 * invLogCoeff f 2) ^ 2 := by
      ring
    rw [hmul, hG1, hG2, hG3]
    ring
  have hnorm_eq :
      ‖invLogHankelDet f 2 1‖ =
        ‖(1 / 324 : ℂ) *
          (71 * (τ₁ : ℂ) ^ 4 - 84 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
            12 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2 +
            48 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃)‖ := by
    have h1 : ‖u ^ 4 * invLogHankelDet f 2 1‖ = ‖invLogHankelDet f 2 1‖ := by
      rw [norm_mul, norm_pow, hu, one_pow, one_mul]
    rw [← h1, hrot, hc1, hc2, hc3]
    exact congrArg norm (invLogHankelDet_two_one_eq_tau τ₁ τ₂ τ₃)
  rw [hnorm_eq]
  rcases eq_or_lt_of_le hτ₁.1 with h0 | h0
  · subst h0
    have hsimp :
        (1 / 324 : ℂ) *
            (71 * ((0 : ℝ) : ℂ) ^ 4 -
              84 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) ^ 2 * τ₂ -
              12 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * (3 + ((0 : ℝ) : ℂ) ^ 2) * τ₂ ^ 2 +
              48 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) *
                ((0 : ℝ) : ℂ) * τ₃) =
          -((1 / 9 : ℂ) * τ₂ ^ 2) := by
      push_cast
      ring
    rw [hsimp, norm_neg, norm_mul, norm_pow,
      show ‖(1 / 9 : ℂ)‖ = 1 / 9 by
        rw [show (1 / 9 : ℂ) = ((1 / 9 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num]
    have hτ₂_le : ‖τ₂‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hτ₂
    nlinarith [norm_nonneg τ₂]
  · rcases eq_or_lt_of_le hτ₁.2 with h1 | h1
    · subst h1
      have hsimp :
          (1 / 324 : ℂ) *
              (71 * ((1 : ℝ) : ℂ) ^ 4 -
                84 * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * τ₂ -
                12 * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) * (3 + ((1 : ℝ) ^ 2)) * τ₂ ^ 2 +
                48 * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) *
                  ((1 : ℝ) : ℂ) * τ₃) =
            ((71 / 324 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hsimp, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    · exact invLogHankel_case_interior h0 h1 hτ₂ hτ₃

end UpperBound

/-! ### Sharpness witness $f_2(z) = z \exp(\frac{4}{3} z + \frac{1}{3} z^2)$ and erratum disproof -/

section SharpnessAndErratum

/-- The extremal function $f_2(z) = z \exp\bigl(\frac{4}{3} z + \frac{1}{3} z^2\bigr)$
corresponding to $\tau_1 = 1$ (i.e. $L_{f_2}(z) = \phi(z)$), with Taylor expansion
$z + \frac{4}{3} z^2 + \frac{11}{9} z^3 + \frac{68}{81} z^4 + \cdots$. -/
@[expose]
noncomputable def invLogHankelExtremalFun (z : ℂ) : ℂ :=
  z * Complex.exp ((4 / 3 : ℂ) * z + z ^ 2 / 3)

/-- Function-level definitional identity for `invLogHankelExtremalFun`. -/
theorem invLogHankelExtremalFun_def :
    invLogHankelExtremalFun =
      fun z : ℂ ↦ z * Complex.exp ((4 / 3 : ℂ) * z + z ^ 2 / 3) := rfl

/-- Pointwise evaluation identity for `invLogHankelExtremalFun`. -/
@[simp, grind =]
theorem invLogHankelExtremalFun_apply (z : ℂ) :
    invLogHankelExtremalFun z = z * Complex.exp ((4 / 3 : ℂ) * z + z ^ 2 / 3) := rfl

private lemma isCardioidStarlike_and_logDeriv_invLogHankelExtremalFun :
    IsCardioidStarlike invLogHankelExtremalFun ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized invLogHankelExtremalFun z = cardioidKernel z := by
  let g : ℂ → ℂ := fun z ↦ (4 / 3 : ℂ) * z + z ^ 2 / 3
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    intro z _
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (4 / 3 : ℂ) * w) z :=
      (differentiableAt_const _).mul differentiableAt_id
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2 / 3) z :=
      (differentiableAt_id.pow 2).div_const 3
    exact (h1.add h2).differentiableWithinAt
  have hg0 : g 0 = 0 := by simp [g]
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z * deriv g z = cardioidKernel (id z) := by
    intro z _
    have hd1 : HasDerivAt (fun w : ℂ ↦ (4 / 3 : ℂ) * w) (4 / 3 : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (4 / 3 : ℂ)
    have hd2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 3) (2 / 3 * z) z := by
      have hp := (hasDerivAt_pow 2 z).div_const (3 : ℂ)
      refine hp.congr_deriv ?_
      push_cast
      ring
    rw [(hd1.fun_add hd2).deriv, id_eq, cardioidKernel_apply]
    ring
  simpa [invLogHankelExtremalFun_def, g] using
    isCardioidStarlike_mul_exp hg_diff hg0 isSchwarzMap_id hode

/-- The extremal function $f_2$ belongs to $\mathcal{S}_{car}^*$. -/
theorem isCardioidStarlike_invLogHankelExtremalFun :
    IsCardioidStarlike invLogHankelExtremalFun :=
  isCardioidStarlike_and_logDeriv_invLogHankelExtremalFun.1

private lemma cardioidKernel_derivs_zero :
    deriv cardioidKernel 0 = 4 / 3 ∧
      iteratedDeriv 2 cardioidKernel 0 / 2 = 2 / 3 ∧
      iteratedDeriv 3 cardioidKernel 0 / 6 = 0 := by
  have hdu : ∀ z : ℂ, deriv cardioidKernel z = 4 / 3 + 4 / 3 * z := by
    intro z
    have h1 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + (4 / 3 : ℂ) * w) (4 / 3 : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (4 / 3 : ℂ)).const_add (1 : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ (2 / 3 : ℂ) * w ^ 2) (4 / 3 * z) z := by
      have hp := (hasDerivAt_pow 2 z).const_mul (2 / 3 : ℂ)
      refine hp.congr_deriv ?_
      push_cast
      ring
    have hsum := h1.fun_add h2
    rw [show (fun w : ℂ ↦ (1 : ℂ) + (4 / 3 : ℂ) * w + (2 / 3 : ℂ) * w ^ 2) = cardioidKernel from
      cardioidKernel_def.symm] at hsum
    exact hsum.deriv
  have hd2u : ∀ z : ℂ, deriv (deriv cardioidKernel) z = 4 / 3 := by
    intro z
    rw [show deriv cardioidKernel = fun w : ℂ ↦ (4 / 3 : ℂ) + (4 / 3 : ℂ) * w from funext hdu]
    have h1 : HasDerivAt (fun w : ℂ ↦ (4 / 3 : ℂ) + (4 / 3 : ℂ) * w) (4 / 3 : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (4 / 3 : ℂ)).const_add (4 / 3 : ℂ)
    exact h1.deriv
  have hu1 : deriv cardioidKernel 0 = 4 / 3 := by rw [hdu 0]; ring
  have hu2 : iteratedDeriv 2 cardioidKernel 0 / 2 = 2 / 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2u 0]
    ring
  have hu3 : iteratedDeriv 3 cardioidKernel 0 / 6 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (deriv cardioidKernel) = fun _ : ℂ ↦ (4 / 3 : ℂ) from funext hd2u, deriv_const]
    ring
  exact ⟨hu1, hu2, hu3⟩

/-- Initial Taylor coefficients of $f_2(z) = z \exp(\frac{4}{3} z + \frac{1}{3} z^2)$:
$a_2 = \frac{4}{3}$, $a_3 = \frac{11}{9}$, and $a_4 = \frac{68}{81}$. -/
theorem taylorCoeff_invLogHankelExtremalFun :
    taylorCoeffZero invLogHankelExtremalFun 2 = 4 / 3 ∧
      taylorCoeffZero invLogHankelExtremalFun 3 = 11 / 9 ∧
      taylorCoeffZero invLogHankelExtremalFun 4 = 68 / 81 := by
  obtain ⟨hf, hlog⟩ := isCardioidStarlike_and_logDeriv_invLogHankelExtremalFun
  have hma := (isCardioidStarlike_iff _).mp hf
  obtain ⟨ha2, ha3, ha4⟩ :=
    coeff_two_three_four_of_logDerivNormalized_eq hma.isNormalizedAnalytic
      (fun _ hz ↦ hma.dslope_ne_zero hz) differentiableOn_cardioidKernel hlog
  obtain ⟨hu1, hu2, hu3⟩ := cardioidKernel_derivs_zero
  have h2 : taylorCoeffZero invLogHankelExtremalFun 2 =
      iteratedDeriv 2 invLogHankelExtremalFun 0 / 2 := by rw [taylorCoeffZero_def]; norm_num
  have h3 : taylorCoeffZero invLogHankelExtremalFun 3 =
      iteratedDeriv 3 invLogHankelExtremalFun 0 / 6 := by rw [taylorCoeffZero_def]; norm_num
  have h4 : taylorCoeffZero invLogHankelExtremalFun 4 =
      iteratedDeriv 4 invLogHankelExtremalFun 0 / 24 := by rw [taylorCoeffZero_def]; norm_num
  refine ⟨by rw [h2, ha2, hu1], by rw [h3, ha3, hu1, hu2]; ring,
    by rw [h4, ha4, hu1, hu2, hu3]; ring⟩

/-- Initial inverse logarithmic coefficients of $f_2$:
$\Gamma_1(f_2) = -\frac{2}{3}$, $\Gamma_2(f_2) = \frac{13}{18}$, and
$\Gamma_3(f_2) = -\frac{10}{9}$. -/
theorem invLogCoeff_invLogHankelExtremalFun :
    invLogCoeff invLogHankelExtremalFun 1 = -(2 / 3) ∧
      invLogCoeff invLogHankelExtremalFun 2 = 13 / 18 ∧
      invLogCoeff invLogHankelExtremalFun 3 = -(10 / 9) := by
  obtain ⟨hf, hlog⟩ := isCardioidStarlike_and_logDeriv_invLogHankelExtremalFun
  have hma := (isCardioidStarlike_iff _).mp hf
  obtain ⟨hG1, hG2, hG3⟩ :=
    invLogCoeff_one_two_three_of_logDerivNormalized_eq hma.isNormalizedAnalytic
      (fun _ hz ↦ hma.dslope_ne_zero hz) differentiableOn_cardioidKernel hlog
  obtain ⟨hu1, hu2, hu3⟩ := cardioidKernel_derivs_zero
  refine ⟨by rw [hG1, hu1]; ring, by rw [hG2, hu1, hu2]; ring,
    by rw [hG3, hu1, hu2, hu3]; ring⟩

/-- The extremal function $f_2$ attains $H_{2,1}(F_{f_2^{-1}}/2) = \frac{71}{324}$. -/
theorem invLogHankelDet_two_one_invLogHankelExtremalFun :
    invLogHankelDet invLogHankelExtremalFun 2 1 = 71 / 324 := by
  obtain ⟨h1, h2, h3⟩ := invLogCoeff_invLogHankelExtremalFun
  rw [invLogHankelDet_two_one, h1, h2, h3]
  ring

/-- Sharpness of Theorem 3.2: there exists $f \in \mathcal{S}_{car}^*$ attaining
$|H_{2,1}(F_{f^{-1}}/2)| = \frac{71}{324}$. -/
theorem exists_isCardioidStarlike_norm_invLogHankelDet_two_one_eq :
    ∃ f : ℂ → ℂ, IsCardioidStarlike f ∧ ‖invLogHankelDet f 2 1‖ = 71 / 324 := by
  refine ⟨invLogHankelExtremalFun, isCardioidStarlike_invLogHankelExtremalFun, ?_⟩
  rw [invLogHankelDet_two_one_invLogHankelExtremalFun,
    show (71 / 324 : ℂ) = ((71 / 324 : ℝ) : ℂ) by norm_num, Complex.norm_real]
  norm_num

/-- Disproof of the witness coefficients listed in `NS_PD.tex` (line 485): no function
$f \in \mathcal{S}_{car}^*$ satisfies $a_2 = \frac{4}{3}$ and $a_3 = \frac{4}{3}$, because
$a_2 = \frac{4}{3}$ forces $c_1 = 2$, hence $c_2 = 2$ and $a_3 = \frac{11}{9} \ne \frac{4}{3}$. -/
theorem not_exists_isCardioidStarlike_coeff_four_thirds_four_thirds :
    ¬ ∃ f : ℂ → ℂ, IsCardioidStarlike f ∧
      taylorCoeffZero f 2 = 4 / 3 ∧ taylorCoeffZero f 3 = 4 / 3 := by
  rintro ⟨f, hf, ha2, ha3⟩
  obtain ⟨p, hp, _, h2, h3, _, _, _, _, _, _, _⟩ :=
    cardioidStarlike_exists_isNormalizedCaratheodory_coeffs hf
  have hc1 : deriv p 0 = 2 := by
    rw [ha2] at h2
    linear_combination -(3 / 2 : ℂ) * h2
  obtain ⟨ξ, _, hξ⟩ := lem_coeff1 hp
  have hc2 : iteratedDeriv 2 p 0 / 2 = 2 := by
    rw [hc1] at hξ
    linear_combination hξ / 2
  rw [hc1, hc2] at h3
  rw [ha3] at h3
  norm_num at h3

end SharpnessAndErratum

end Papers.arxiv_2608_05915
