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
# Second Hankel Determinant of Logarithmic Coefficients for $\mathcal{S}_{car}^*$

This module formalizes Section 3, Theorem 3.1 of N. Sarkar and P. Das (`arXiv:2608.05915`,
`NS_PD.tex`, lines 281--373), establishing the exact Taylor,
Carathéodory, and Libera--Złotkiewicz formulas for the second Hankel determinant
$H_{2,1}(F_f/2) = \gamma_1 \gamma_3 - \gamma_2^2$ of logarithmic coefficients in the cardioid
starlike class $\mathcal{S}_{car}^*$, the sharp upper bound $|H_{2,1}(F_f/2)| \le 1/9$, the
extremal witness $f_1(z) = z \exp(z^4/6 + 2 z^2/3)$, and the disproof of sharpness at $16/27$.

## Main declarations

- `logHankelDet_two_one_eq_taylor`: Taylor-coefficient identity
  $H_{2,1}(F_f/2) = \frac{1}{4}(a_2 a_4 - a_3^2 + \frac{1}{12} a_2^4)$ for `IsNormalizedAnalytic f`.
- `logHankelDet_two_one_eq_caratheodory`: Carathéodory-coefficient identity
  $H_{2,1}(F_f/2) = \frac{1}{1728}(-3 c_1^4 - 8 c_1^2 c_2 + 64 c_1 c_3 - 48 c_2^2)$.
- `logHankelDet_two_one_eq_tau`: Libera--Złotkiewicz parameterization of $H_{2,1}(F_f/2)$.
- `norm_logHankelDet_two_one_le`: sharp upper bound $|H_{2,1}(F_f/2)| \le 1/9$ on
  $\mathcal{S}_{car}^*$.
- `norm_logHankelDet_two_one_le_sixteen_div_twentySeven`: weaker corollary
  $|H_{2,1}(F_f/2)| \le 16/27$.
- `logHankelExtremalFun`, `isCardioidStarlike_logHankelExtremalFun`,
  `logCoeff_logHankelExtremalFun`, `norm_logHankelDet_two_one_logHankelExtremalFun`,
  `exists_isCardioidStarlike_norm_logHankelDet_two_one_eq`: sharpness at $1/9$ via $f_1$.
- `not_exists_isCardioidStarlike_norm_logHankelDet_two_one_eq_sixteen_div_twentySeven`:
  disproof showing $16/27$ is never attained in $\mathcal{S}_{car}^*$.

## Source correspondence

In `NS_PD.tex` (`arXiv:2608.05915`):

- Section 3, Theorem 3.1 (lines 281--373), `\eqref{eq:Hlog1}`, `\eqref{eq:Hlog2}`, and extremal
  function $f_1$ (lines 364--372): `logHankelDet_two_one_eq_taylor`,
  `logHankelDet_two_one_eq_caratheodory`, `logHankelDet_two_one_eq_tau`,
  `norm_logHankelDet_two_one_le`, `logHankelExtremalFun`,
  `exists_isCardioidStarlike_norm_logHankelDet_two_one_eq`, and
  `not_exists_isCardioidStarlike_norm_logHankelDet_two_one_eq_sixteen_div_twentySeven`.

## Formalization Notes

In `NS_PD.tex` (`arXiv:2608.05915`), Theorem 3.1 states $|H_{2,1}(F_f/2)| \le 16/27$ and claims
sharpness via $f_1(z) = z \exp(z^4/6 + 2 z^2/3)$. In `\eqref{eq:Hlog1}` (lines 310--311), the
factor $1/4$ is omitted when substituting `\eqref{eq:coeff1}`, giving $1/432$ instead of $1/1728$,
and on lines 354--355 the expression $\tau_1(1 - \tau_1^2)(|A| + |B| + |C|)$ is mis-expanded. The
corrected evaluation gives the sharp bound $|H_{2,1}(F_f/2)| \le 1/9$, attained by the same
extremal function $f_1$, while no $f \in \mathcal{S}_{car}^*$ attains $16/27$. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_05915

open Complex PaperLib.Complex Metric Set

/-! ### Algebraic identities for $H_{2,1}(F_f/2)$ -/

section Identities

/-- Second Hankel determinant of logarithmic coefficients in terms of Taylor coefficients
(`NS_PD.tex`, `\eqref{eq:Hlog1}` line 310):
$H_{2,1}(F_f/2) = \frac{1}{4}\bigl(a_2 a_4 - a_3^2 + \frac{1}{12} a_2^4\bigr)$. -/
theorem logHankelDet_two_one_eq_taylor {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logHankelDet f 2 1 =
      (1 / 4 : ℂ) *
        (taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2 +
          (1 / 12 : ℂ) * taylorCoeffZero f 2 ^ 4) := by
  rw [hf.logHankelDet_two_one_eq_taylorCoeffZero]
  ring

/-- Corrected Carathéodory-coefficient formula for $H_{2,1}(F_f/2)$ (replacing the missing factor
$1/4$ in `\eqref{eq:Hlog1}` line 311):
$H_{2,1}(F_f/2) = \frac{1}{1728}(-3 c_1^4 - 8 c_1^2 c_2 + 64 c_1 c_3 - 48 c_2^2)$. -/
theorem logHankelDet_two_one_eq_caratheodory {f p : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized f z = cardioidKernel (cayleySchwarzMap p z)) :
    let c₁ : ℂ := deriv p 0
    let c₂ : ℂ := iteratedDeriv 2 p 0 / 2
    let c₃ : ℂ := iteratedDeriv 3 p 0 / 6
    logHankelDet f 2 1 =
      (1 / 1728 : ℂ) * (-3 * c₁ ^ 4 - 8 * c₁ ^ 2 * c₂ + 64 * c₁ * c₃ - 48 * c₂ ^ 2) := by
  intro c₁ c₂ c₃
  obtain ⟨_, _, _, hg1, hg2, hg3, _, _, _⟩ :=
    cardioidStarlike_coeff_eq_of_logDerivNormalized_eq hf hne hp heq
  rw [logHankelDet_two_one, hg1, hg2, hg3]
  ring

/-- Libera--Złotkiewicz parameterization of the Carathéodory polynomial for $H_{2,1}(F_f/2)$
(corrected `\eqref{eq:Hlog2}` with prefactor $1/1728$). -/
theorem logHankelDet_two_one_eq_tau (τ₁ : ℝ) (τ₂ τ₃ : ℂ) :
    let c₁ : ℂ := 2 * (τ₁ : ℂ)
    let c₂ : ℂ := 2 * (τ₁ : ℂ) ^ 2 + 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * τ₂
    let c₃ : ℂ :=
      2 * (τ₁ : ℂ) ^ 3 + 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ -
        2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ ^ 2 +
        2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃
    (1 / 1728 : ℂ) * (-3 * c₁ ^ 4 - 8 * c₁ ^ 2 * c₂ + 64 * c₁ * c₃ - 48 * c₂ ^ 2) =
      (1 / 1728 : ℂ) *
        (-48 * (τ₁ : ℂ) ^ 4 + 64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
          64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2 +
          256 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃) := by
  dsimp only
  push_cast
  ring

end Identities

/-! ### Sharp upper bound $|H_{2,1}(F_f/2)| \le 1/9$ -/

section UpperBound

private lemma logHankel_case_interior {τ₁ : ℝ} (h0 : 0 < τ₁) (h1 : τ₁ < 1)
    {τ₂ τ₃ : ℂ} (hτ₂ : τ₂ ∈ Metric.closedBall (0 : ℂ) 1)
    (hτ₃ : τ₃ ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(1 / 1728 : ℂ) *
        (-48 * (τ₁ : ℂ) ^ 4 + 64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
          64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2 +
          256 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃)‖ ≤
      1 / 9 := by
  have hτ₂_le : ‖τ₂‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hτ₂
  have hτ₃_le : ‖τ₃‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hτ₃
  have h1t : 0 < 1 - τ₁ ^ 2 := by nlinarith
  have h1m : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
  let A : ℝ := 3 * τ₁ ^ 3 / (16 * (1 - τ₁ ^ 2))
  let B : ℝ := -(1 / 4) * τ₁
  let C : ℝ := (3 + τ₁ ^ 2) / (4 * τ₁)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_neg : B < 0 := by dsimp [B]; linarith
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hfactor :
      -48 * (τ₁ : ℂ) ^ 4 + 64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
          64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2 =
        -(((256 * τ₁ * (1 - τ₁ ^ 2) : ℝ) : ℂ) *
          ((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2)) := by
    have h1tc : (1 : ℂ) - (τ₁ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1t.ne'
    have hτ1c : (τ₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
    dsimp [A, B, C]
    push_cast
    field_simp [h1tc, hτ1c]
    ring
  have hscale_pos : 0 < 256 * τ₁ * (1 - τ₁ ^ 2) := by positivity
  have hterm1 :
      ‖-48 * (τ₁ : ℂ) ^ 4 + 64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
          64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2‖ =
        256 * τ₁ * (1 - τ₁ ^ 2) * ‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ := by
    rw [hfactor, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hscale_pos]
  have hterm2 :
      ‖256 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃‖ ≤
        256 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) := by
    have hrew :
        256 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃ =
          (((256 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) : ℝ) : ℂ)) * τ₃ := by
      push_cast
      ring
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hscale_pos.le h1m)]
    calc
      256 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) * ‖τ₃‖
          ≤ 256 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hτ₃_le (mul_nonneg hscale_pos.le h1m)
      _ = 256 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) := mul_one _
  have htri :
      ‖(1 / 1728 : ℂ) *
          (-48 * (τ₁ : ℂ) ^ 4 + 64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
            64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2 +
            256 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃)‖ ≤
        4 / 27 * τ₁ * (1 - τ₁ ^ 2) *
          (‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ + 1 - ‖τ₂‖ ^ 2) := by
    have h1728 : ‖(1 / 1728 : ℂ)‖ = 1 / 1728 := by
      rw [show (1 / 1728 : ℂ) = ((1 / 1728 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    rw [norm_mul, h1728]
    have hadd := norm_add_le
      (-48 * (τ₁ : ℂ) ^ 4 + 64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
        64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2)
      (256 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃)
    rw [hterm1] at hadd
    linarith
  have hmax_le :
      ‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ + 1 - ‖τ₂‖ ^ 2 ≤ choiKimSugawaY A B C :=
    (lem_max A B C).2.1 τ₂ hτ₂
  have hAC : 0 ≤ A * C := (mul_pos hA_pos hC_pos).le
  have hBcond : 2 * (1 - |C|) ≤ |B| := by
    rw [abs_of_pos hC_pos, abs_of_neg hB_neg]
    dsimp [B, C]
    have hnum : 0 ≤ 3 * τ₁ ^ 2 - 8 * τ₁ + 6 := by nlinarith [sq_nonneg (3 * τ₁ - 4)]
    have hdiv : 0 ≤ (3 * τ₁ ^ 2 - 8 * τ₁ + 6) / (4 * τ₁) := div_nonneg hnum (by linarith)
    have hid : -(-(1 / 4) * τ₁) - 2 * (1 - (3 + τ₁ ^ 2) / (4 * τ₁)) =
        (3 * τ₁ ^ 2 - 8 * τ₁ + 6) / (4 * τ₁) := by
      field_simp [h0.ne']
      ring
    linarith
  have hval : choiKimSugawaY A B C = A + (-B) + C := by
    rw [choiKimSugawaY_of_mul_nonneg_of_ge hAC hBcond,
      abs_of_pos hA_pos, abs_of_neg hB_neg, abs_of_pos hC_pos]
  have heval : 4 / 27 * τ₁ * (1 - τ₁ ^ 2) * (A + (-B) + C) =
      (12 - 4 * τ₁ ^ 2 - 5 * τ₁ ^ 4) / 108 := by
    dsimp [A, B, C]
    field_simp [h0.ne', h1t.ne']
    ring
  have hpoly_le : (12 - 4 * τ₁ ^ 2 - 5 * τ₁ ^ 4) / 108 ≤ 1 / 9 := by
    have hsq : 0 ≤ 4 * τ₁ ^ 2 + 5 * τ₁ ^ 4 := by positivity
    linarith
  have hcoef : 0 ≤ 4 / 27 * τ₁ * (1 - τ₁ ^ 2) := by positivity
  calc
    ‖(1 / 1728 : ℂ) *
        (-48 * (τ₁ : ℂ) ^ 4 + 64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
          64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2 +
          256 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃)‖
        ≤ 4 / 27 * τ₁ * (1 - τ₁ ^ 2) *
            (‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ + 1 - ‖τ₂‖ ^ 2) := htri
    _ ≤ 4 / 27 * τ₁ * (1 - τ₁ ^ 2) * choiKimSugawaY A B C :=
      mul_le_mul_of_nonneg_left hmax_le hcoef
    _ = (12 - 4 * τ₁ ^ 2 - 5 * τ₁ ^ 4) / 108 := by rw [hval, heval]
    _ ≤ 1 / 9 := hpoly_le

/-- Sharp repaired Theorem 3.1 (`NS_PD.tex`, Section 3): for every $f \in \mathcal{S}_{car}^*$,
$|H_{2,1}(F_f/2)| \le \frac{1}{9}$. -/
theorem norm_logHankelDet_two_one_le {f : ℂ → ℂ} (hf : IsCardioidStarlike f) :
    ‖logHankelDet f 2 1‖ ≤ 1 / 9 := by
  obtain ⟨u, q, hu, hq, hre, him, _, _, _, hg1, hg2, hg3, _, _, _⟩ :=
    cardioidStarlike_exists_isNormalizedCaratheodory_coeffs_nonneg hf
  obtain ⟨τ₁, τ₂, τ₃, hτ₁, hτ₂, hτ₃, hc1, hc2, hc3⟩ := lem_coeff2 hq hre him
  have hrot : u ^ 4 * logHankelDet f 2 1 =
      (1 / 1728 : ℂ) *
        (-3 * (deriv q 0) ^ 4 - 8 * (deriv q 0) ^ 2 * (iteratedDeriv 2 q 0 / 2) +
          64 * deriv q 0 * (iteratedDeriv 3 q 0 / 6) -
          48 * (iteratedDeriv 2 q 0 / 2) ^ 2) := by
    rw [logHankelDet_two_one]
    have hmul : u ^ 4 * (logCoeff f 1 * logCoeff f 3 - logCoeff f 2 ^ 2) =
        (u * logCoeff f 1) * (u ^ 3 * logCoeff f 3) - (u ^ 2 * logCoeff f 2) ^ 2 := by ring
    rw [hmul, hg1, hg2, hg3]
    ring
  have hnorm_eq :
      ‖logHankelDet f 2 1‖ =
        ‖(1 / 1728 : ℂ) *
          (-48 * (τ₁ : ℂ) ^ 4 + 64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) ^ 2 * τ₂ -
            64 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (3 + (τ₁ : ℂ) ^ 2) * τ₂ ^ 2 +
            256 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₃)‖ := by
    have h1 : ‖u ^ 4 * logHankelDet f 2 1‖ = ‖logHankelDet f 2 1‖ := by
      rw [norm_mul, norm_pow, hu, one_pow, one_mul]
    rw [← h1, hrot, hc1, hc2, hc3]
    exact congrArg norm (logHankelDet_two_one_eq_tau τ₁ τ₂ τ₃)
  rw [hnorm_eq]
  rcases eq_or_lt_of_le hτ₁.1 with h0 | h0
  · subst h0
    have hsimp :
        (1 / 1728 : ℂ) *
            (-48 * ((0 : ℝ) : ℂ) ^ 4 +
              64 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) ^ 2 * τ₂ -
              64 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * (3 + ((0 : ℝ) : ℂ) ^ 2) * τ₂ ^ 2 +
              256 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) *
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
          (1 / 1728 : ℂ) *
              (-48 * ((1 : ℝ) : ℂ) ^ 4 +
                64 * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * τ₂ -
                64 * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) * (3 + ((1 : ℝ) : ℂ) ^ 2) * τ₂ ^ 2 +
                256 * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) *
                  ((1 : ℝ) : ℂ) * τ₃) =
            -((1 / 36 : ℂ)) := by
        push_cast
        ring
      rw [hsimp, norm_neg,
        show ‖(1 / 36 : ℂ)‖ = 1 / 36 by
          rw [show (1 / 36 : ℂ) = ((1 / 36 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num]
      norm_num
    · exact logHankel_case_interior h0 h1 hτ₂ hτ₃

/-- Corollary matching the stated inequality of Theorem 3.1 (`NS_PD.tex`, line 284):
$|H_{2,1}(F_f/2)| \le \frac{16}{27}$ for every $f \in \mathcal{S}_{car}^*$. -/
theorem norm_logHankelDet_two_one_le_sixteen_div_twentySeven {f : ℂ → ℂ}
    (hf : IsCardioidStarlike f) :
    ‖logHankelDet f 2 1‖ ≤ 16 / 27 :=
  (norm_logHankelDet_two_one_le hf).trans (by norm_num)

end UpperBound

/-! ### Sharpness witness $f_1$ and disproof of sharpness at $16/27$ -/

section SharpnessAndErratum

/-- The extremal function $f_1(z) = z \exp\bigl(\frac{z^4}{6} + \frac{2}{3} z^2\bigr)$ from
`NS_PD.tex` (line 366). -/
@[expose]
noncomputable def logHankelExtremalFun (z : ℂ) : ℂ :=
  z * Complex.exp (z ^ 4 / 6 + (2 / 3 : ℂ) * z ^ 2)

/-- Function-level definitional identity for `logHankelExtremalFun`. -/
theorem logHankelExtremalFun_def :
    logHankelExtremalFun = fun z : ℂ ↦ z * Complex.exp (z ^ 4 / 6 + (2 / 3 : ℂ) * z ^ 2) := rfl

/-- Pointwise evaluation identity for `logHankelExtremalFun`. -/
@[simp, grind =]
theorem logHankelExtremalFun_apply (z : ℂ) :
    logHankelExtremalFun z = z * Complex.exp (z ^ 4 / 6 + (2 / 3 : ℂ) * z ^ 2) := rfl

private lemma isCardioidStarlike_and_logDeriv_logHankelExtremalFun :
    IsCardioidStarlike logHankelExtremalFun ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized logHankelExtremalFun z = cardioidKernel (z ^ 2) := by
  let g : ℂ → ℂ := fun z ↦ z ^ 4 / 6 + (2 / 3 : ℂ) * z ^ 2
  let ω : ℂ → ℂ := fun z ↦ z ^ 2
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    intro z _
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 4 / 6) z :=
      (differentiableAt_id.pow 4).div_const 6
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (2 / 3 : ℂ) * w ^ 2) z :=
      (differentiableAt_const _).mul (differentiableAt_id.pow 2)
    exact (h1.add h2).differentiableWithinAt
  have hg0 : g 0 = 0 := by simp [g]
  have hω : IsSchwarzMap ω := by
    rw [isSchwarzMap_iff]
    refine ⟨fun z _ ↦ (differentiableAt_id.pow 2).differentiableWithinAt, fun z hz ↦ ?_,
      by simp [ω]⟩
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [ω]
    rw [norm_pow]
    nlinarith [norm_nonneg z]
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z * deriv g z = cardioidKernel (ω z) := by
    intro z _
    have hd1 : HasDerivAt (fun w : ℂ ↦ w ^ 4 / 6) (4 * z ^ 3 / 6) z := by
      have hp := (hasDerivAt_pow 4 z).div_const (6 : ℂ)
      refine hp.congr_deriv ?_
      push_cast
      ring
    have hd2 : HasDerivAt (fun w : ℂ ↦ (2 / 3 : ℂ) * w ^ 2) (4 / 3 * z) z := by
      have hp := (hasDerivAt_pow 2 z).const_mul (2 / 3 : ℂ)
      refine hp.congr_deriv ?_
      push_cast
      ring
    have hd : HasDerivAt g (4 * z ^ 3 / 6 + 4 / 3 * z) z := hd1.add hd2
    rw [hd.deriv, cardioidKernel_apply]
    dsimp [ω]
    ring
  simpa [logHankelExtremalFun_def, g, ω] using isCardioidStarlike_mul_exp hg_diff hg0 hω hode

/-- The extremal function $f_1$ belongs to $\mathcal{S}_{car}^*$. -/
theorem isCardioidStarlike_logHankelExtremalFun :
    IsCardioidStarlike logHankelExtremalFun :=
  isCardioidStarlike_and_logDeriv_logHankelExtremalFun.1

/-- The first three logarithmic coefficients of $f_1$ are
$\gamma_1(f_1) = 0$, $\gamma_2(f_1) = \frac{1}{3}$, and $\gamma_3(f_1) = 0$. -/
theorem logCoeff_logHankelExtremalFun :
    logCoeff logHankelExtremalFun 1 = 0 ∧
      logCoeff logHankelExtremalFun 2 = 1 / 3 ∧
      logCoeff logHankelExtremalFun 3 = 0 := by
  obtain ⟨hf, hlog⟩ := isCardioidStarlike_and_logDeriv_logHankelExtremalFun
  have hma := (isCardioidStarlike_iff _).mp hf
  let u : ℂ → ℂ := fun z ↦ cardioidKernel (z ^ 2)
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) := by
    refine differentiableOn_cardioidKernel.comp (differentiableOn_id.pow 2) fun z hz ↦ ?_
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [Metric.mem_ball, dist_zero_right, norm_pow]
    nlinarith [norm_nonneg z]
  obtain ⟨hg1, hg2, hg3⟩ :=
    logCoeff_one_two_three_of_logDerivNormalized_eq
      hma.isNormalizedAnalytic (fun _ hz ↦ hma.dslope_ne_zero hz) hu_diff hlog
  have hdu : ∀ z : ℂ, deriv u z = 8 / 3 * z + 8 / 3 * z ^ 3 := by
    intro z
    have h1 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + (4 / 3 : ℂ) * w ^ 2) (8 / 3 * z) z := by
      have hp := ((hasDerivAt_pow 2 z).const_mul (4 / 3 : ℂ)).const_add (1 : ℂ)
      refine hp.congr_deriv ?_
      push_cast
      ring
    have h2 : HasDerivAt (fun w : ℂ ↦ (2 / 3 : ℂ) * w ^ 4) (8 / 3 * z ^ 3) z := by
      have hp := (hasDerivAt_pow 4 z).const_mul (2 / 3 : ℂ)
      refine hp.congr_deriv ?_
      push_cast
      ring
    have hsum : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + (4 / 3 : ℂ) * w ^ 2 + (2 / 3 : ℂ) * w ^ 4)
        (8 / 3 * z + 8 / 3 * z ^ 3) z := h1.add h2
    have hueq : (fun w : ℂ ↦ (1 : ℂ) + (4 / 3 : ℂ) * w ^ 2 + (2 / 3 : ℂ) * w ^ 4) = u := by
      ext w
      dsimp [u]
      rw [cardioidKernel_apply]
      ring
    rw [hueq] at hsum
    exact hsum.deriv
  have hd2u : ∀ z : ℂ, deriv (deriv u) z = 8 / 3 + 8 * z ^ 2 := by
    intro z
    rw [show deriv u = fun w : ℂ ↦ 8 / 3 * w + 8 / 3 * w ^ 3 from funext hdu]
    have h1 : HasDerivAt (fun w : ℂ ↦ (8 / 3 : ℂ) * w) (8 / 3) z := by
      simpa using (hasDerivAt_id z).const_mul (8 / 3 : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ (8 / 3 : ℂ) * w ^ 3) (8 * z ^ 2) z := by
      have hp := (hasDerivAt_pow 3 z).const_mul (8 / 3 : ℂ)
      refine hp.congr_deriv ?_
      push_cast
      ring
    exact (h1.add h2).deriv
  have hu1 : deriv u 0 = 0 := by rw [hdu 0]; ring
  have hu2 : iteratedDeriv 2 u 0 = 8 / 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2u 0]
    ring
  have hu3 : iteratedDeriv 3 u 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (deriv u) = fun w : ℂ ↦ (8 / 3 : ℂ) + 8 * w ^ 2 from funext hd2u]
    have h1 : HasDerivAt (fun w : ℂ ↦ (8 / 3 : ℂ) + 8 * w ^ 2) (16 * (0 : ℂ)) 0 := by
      have hp := ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (8 : ℂ)).const_add (8 / 3 : ℂ)
      refine hp.congr_deriv ?_
      push_cast
      ring
    rw [h1.deriv]
    ring
  refine ⟨by rw [hg1, hu1]; ring, by rw [hg2, hu2]; ring, by rw [hg3, hu3]; ring⟩

/-- The extremal function $f_1$ attains $|H_{2,1}(F_{f_1}/2)| = \frac{1}{9}$. -/
theorem norm_logHankelDet_two_one_logHankelExtremalFun :
    ‖logHankelDet logHankelExtremalFun 2 1‖ = 1 / 9 := by
  obtain ⟨h1, h2, h3⟩ := logCoeff_logHankelExtremalFun
  rw [logHankelDet_two_one, h1, h2, h3]
  have hval : (0 : ℂ) * 0 - (1 / 3 : ℂ) ^ 2 = -((1 / 9 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hval, norm_neg, Complex.norm_real]
  norm_num

/-- Sharpness of the repaired bound $|H_{2,1}(F_f/2)| \le \frac{1}{9}$ in $\mathcal{S}_{car}^*$. -/
theorem exists_isCardioidStarlike_norm_logHankelDet_two_one_eq :
    ∃ f : ℂ → ℂ, IsCardioidStarlike f ∧ ‖logHankelDet f 2 1‖ = 1 / 9 :=
  ⟨logHankelExtremalFun, isCardioidStarlike_logHankelExtremalFun,
    norm_logHankelDet_two_one_logHankelExtremalFun⟩

/-- Disproof of the sharpness claim in Theorem 3.1 (`NS_PD.tex`, lines 284--286): no function
$f \in \mathcal{S}_{car}^*$ satisfies $|H_{2,1}(F_f/2)| = \frac{16}{27}$. -/
theorem not_exists_isCardioidStarlike_norm_logHankelDet_two_one_eq_sixteen_div_twentySeven :
    ¬ ∃ f : ℂ → ℂ, IsCardioidStarlike f ∧ ‖logHankelDet f 2 1‖ = 16 / 27 := by
  rintro ⟨f, hf, heq⟩
  have hle := norm_logHankelDet_two_one_le hf
  linarith

end SharpnessAndErratum

end Papers.arxiv_2608_05915
