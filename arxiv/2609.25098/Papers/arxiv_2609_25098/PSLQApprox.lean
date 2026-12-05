module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Zeilberger, "Approximating Pi (and
   other constants) by Radicals in the Footsteps of Rabbi Abraham Ibn Ezra and Guru RSJ Reddy",
   arXiv:2609.25098 (v1), https://arxiv.org/abs/2609.25098v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25098.Defs
public import Papers.arxiv_2609_25098.ConstantBounds
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# PSLQ Integer-Relation Approximations to Pi and Zeta(3)

Certified accuracy bounds for the nine PSLQ-generated radical approximations
`seq(BestRadF(Pi, sqrt(2), i), i = 2..10)` of `π` and the two PSLQ-generated linear relations
`BestRadF(Zeta(3), gamma, 10)` and `BestRadF(Zeta(3), gamma, 20)` relating `ζ(3)` and the
Euler–Mascheroni constant `γ`.

## Main declarations

* `Papers.arxiv_2609_25098.bestRadF_pi_sqrt2_2` through
  `Papers.arxiv_2609_25098.bestRadF_pi_sqrt2_10`: certified error bounds for the nine PSLQ
  approximations of `π` at precision digits `d = 2, ..., 10`.
* `Papers.arxiv_2609_25098.bestRadF_pi_sqrt2_seq`: combined error certificate for the sequence
  `d = 2, ..., 10`.
* `Papers.arxiv_2609_25098.bestRadF_zeta3_gamma_10`: 10-decimal-place agreement between
  `ζ(3)` and `84856 / 13637 - 118610 * γ / 13637`.
* `Papers.arxiv_2609_25098.bestRadF_zeta3_gamma_20`: 20-decimal-place agreement between
  `ζ(3)` and `5503504394 / 8892617755 + 1796877140 * γ / 1778523551`.

## Source correspondence

* `reddy.tex`, lines 150–160 (`seq(BestRadF(Pi,sqrt(2),i),i=2..10)`).
* `reddy.tex`, lines 166–177 (`BestRadF(Zeta(3),gamma,10)` and
  `BestRadF(Zeta(3),gamma,20)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25098

private theorem abs_pi_sub_approx_lt (approx : ℝ → ℝ) (eps : ℝ)
    (h : ∀ p s : ℝ,
      (3.14159265358979323846 : ℝ) < p → p < (3.14159265358979323847 : ℝ) →
      (1414213562373095048801 : ℝ) / 10 ^ 21 < s →
      s < (1414213562373095048802 : ℝ) / 10 ^ 21 →
      |p - approx s| < eps) :
    |Real.pi - approx (Real.sqrt 2)| < eps :=
  h Real.pi (Real.sqrt 2) Real.pi_gt_d20 Real.pi_lt_d20 sqrt_two_gt_d21 sqrt_two_lt_d21

/-- PSLQ approximation to `π` at `Digits = 2`: `1 + 3 * √2 / 2` (error `≈ 0.02027`). -/
theorem bestRadF_pi_sqrt2_2 :
    |Real.pi - (1 + 3 * Real.sqrt 2 / 2)| < (21 : ℝ) / 10 ^ 3 :=
  abs_pi_sub_approx_lt (fun s ↦ 1 + 3 * s / 2) _ fun _ _ _ _ _ _ ↦ by
    rw [abs_lt]; constructor <;> linarith

/-- PSLQ approximation to `π` at `Digits = 3`: `-5 / 2 + 4 * √2` (error `≈ 0.01526`). -/
theorem bestRadF_pi_sqrt2_3 :
    |Real.pi - (-5 / 2 + 4 * Real.sqrt 2)| < (16 : ℝ) / 10 ^ 3 :=
  abs_pi_sub_approx_lt (fun s ↦ -5 / 2 + 4 * s) _ fun _ _ _ _ _ _ ↦ by
    rw [abs_lt]; constructor <;> linarith

/-- PSLQ approximation to `π` at `Digits = 4`: `-74 / 3 + 59 * √2 / 3` (error `≈ 0.004607`). -/
theorem bestRadF_pi_sqrt2_4 :
    |Real.pi - (-74 / 3 + 59 * Real.sqrt 2 / 3)| < (5 : ℝ) / 10 ^ 3 :=
  abs_pi_sub_approx_lt (fun s ↦ -74 / 3 + 59 * s / 3) _ fun _ _ _ _ _ _ ↦ by
    rw [abs_lt]; constructor <;> linarith

/-- PSLQ approximation to `π` at `Digits = 5`: `49 / 24 + 7 * √2 / 9` (error `≈ 1.789e-5`). -/
theorem bestRadF_pi_sqrt2_5 :
    |Real.pi - (49 / 24 + 7 * Real.sqrt 2 / 9)| < (18 : ℝ) / 10 ^ 6 :=
  abs_pi_sub_approx_lt (fun s ↦ 49 / 24 + 7 * s / 9) _ fun _ _ _ _ _ _ ↦ by
    rw [abs_lt]; constructor <;> linarith

/-- PSLQ approximation to `π` at `Digits = 6`: `123 / 176 + 19 * √2 / 11` (error `≈ 3.500e-6`). -/
theorem bestRadF_pi_sqrt2_6 :
    |Real.pi - (123 / 176 + 19 * Real.sqrt 2 / 11)| < (4 : ℝ) / 10 ^ 6 :=
  abs_pi_sub_approx_lt (fun s ↦ 123 / 176 + 19 * s / 11) _ fun _ _ _ _ _ _ ↦ by
    rw [abs_lt]; constructor <;> linarith

/-- PSLQ approximation to `π` at `Digits = 7`: `-227 / 88 + 89 * √2 / 22` (error `≈ 1.424e-6`). -/
theorem bestRadF_pi_sqrt2_7 :
    |Real.pi - (-227 / 88 + 89 * Real.sqrt 2 / 22)| < (15 : ℝ) / 10 ^ 7 :=
  abs_pi_sub_approx_lt (fun s ↦ -227 / 88 + 89 * s / 22) _ fun _ _ _ _ _ _ ↦ by
    rw [abs_lt]; constructor <;> linarith

/-- PSLQ approximation to `π` at `Digits = 8`: `9509 / 3856 + 921 * √2 / 1928`
(error `≈ 2.844e-8`). -/
theorem bestRadF_pi_sqrt2_8 :
    |Real.pi - (9509 / 3856 + 921 * Real.sqrt 2 / 1928)| < (3 : ℝ) / 10 ^ 8 :=
  abs_pi_sub_approx_lt (fun s ↦ 9509 / 3856 + 921 * s / 1928) _ fun _ _ _ _ _ _ ↦ by
    rw [abs_lt]; constructor <;> linarith

/-- PSLQ approximation to `π` at `Digits = 9`: `8649 / 2576 - 295 * √2 / 1932`
(error `≈ 3.952e-9`). -/
theorem bestRadF_pi_sqrt2_9 :
    |Real.pi - (8649 / 2576 - 295 * Real.sqrt 2 / 1932)| < (4 : ℝ) / 10 ^ 9 :=
  abs_pi_sub_approx_lt (fun s ↦ 8649 / 2576 - 295 * s / 1932) _ fun _ _ _ _ _ _ ↦ by
    rw [abs_lt]; constructor <;> linarith

/-- PSLQ approximation to `π` at `Digits = 10`: `95154 / 35671 + 11957 * √2 / 35671`
(error `≈ 5.353e-10`). -/
theorem bestRadF_pi_sqrt2_10 :
    |Real.pi - (95154 / 35671 + 11957 * Real.sqrt 2 / 35671)| < (6 : ℝ) / 10 ^ 10 :=
  abs_pi_sub_approx_lt (fun s ↦ 95154 / 35671 + 11957 * s / 35671) _ fun _ _ _ _ _ _ ↦ by
    rw [abs_lt]; constructor <;> linarith

/-- Combined error certificate for the nine PSLQ approximations
`seq(BestRadF(Pi,sqrt(2),i),i=2..10)`. -/
theorem bestRadF_pi_sqrt2_seq :
    |Real.pi - (1 + 3 * Real.sqrt 2 / 2)| < (21 : ℝ) / 10 ^ 3 ∧
      |Real.pi - (-5 / 2 + 4 * Real.sqrt 2)| < (16 : ℝ) / 10 ^ 3 ∧
      |Real.pi - (-74 / 3 + 59 * Real.sqrt 2 / 3)| < (5 : ℝ) / 10 ^ 3 ∧
      |Real.pi - (49 / 24 + 7 * Real.sqrt 2 / 9)| < (18 : ℝ) / 10 ^ 6 ∧
      |Real.pi - (123 / 176 + 19 * Real.sqrt 2 / 11)| < (4 : ℝ) / 10 ^ 6 ∧
      |Real.pi - (-227 / 88 + 89 * Real.sqrt 2 / 22)| < (15 : ℝ) / 10 ^ 7 ∧
      |Real.pi - (9509 / 3856 + 921 * Real.sqrt 2 / 1928)| < (3 : ℝ) / 10 ^ 8 ∧
      |Real.pi - (8649 / 2576 - 295 * Real.sqrt 2 / 1932)| < (4 : ℝ) / 10 ^ 9 ∧
      |Real.pi - (95154 / 35671 + 11957 * Real.sqrt 2 / 35671)| < (6 : ℝ) / 10 ^ 10 :=
  ⟨bestRadF_pi_sqrt2_2, bestRadF_pi_sqrt2_3, bestRadF_pi_sqrt2_4, bestRadF_pi_sqrt2_5,
    bestRadF_pi_sqrt2_6, bestRadF_pi_sqrt2_7, bestRadF_pi_sqrt2_8, bestRadF_pi_sqrt2_9,
    bestRadF_pi_sqrt2_10⟩

/-- `BestRadF(Zeta(3), gamma, 10)` (`reddy.tex`, lines 166–172): the PSLQ relation
`84856 / 13637 - 118610 * γ / 13637` agrees with `ζ(3)` up to the tenth decimal place
(error `≈ 1.729 * 10^{-10} < 2 * 10^{-10}`). -/
theorem bestRadF_zeta3_gamma_10 :
    |(riemannZeta 3).re - (84856 / 13637 - 118610 * Real.eulerMascheroniConstant / 13637)| <
      (2 : ℝ) / 10 ^ 10 := by
  have hz_lo := zeta3_re_gt_d21
  have hz_hi := zeta3_re_lt_d21
  have hg_lo := eulerMascheroniConstant_gt_d21
  have hg_hi := eulerMascheroniConstant_lt_d21
  rw [abs_lt]
  constructor <;> linarith

/-- `BestRadF(Zeta(3), gamma, 20)` (`reddy.tex`, lines 174–177): the PSLQ relation
`5503504394 / 8892617755 + 1796877140 * γ / 1778523551` agrees with `ζ(3)` up to twenty
decimal places (error `< 10^{-20}`). -/
theorem bestRadF_zeta3_gamma_20 :
    |(riemannZeta 3).re -
        (5503504394 / 8892617755 + 1796877140 * Real.eulerMascheroniConstant / 1778523551)| <
      (1 : ℝ) / 10 ^ 20 := by
  have hz_lo := zeta3_re_gt_d21
  have hz_hi := zeta3_re_lt_d21
  have hg_lo := eulerMascheroniConstant_gt_d21
  have hg_hi := eulerMascheroniConstant_lt_d21
  rw [abs_lt]
  constructor <;> linarith

end Papers.arxiv_2609_25098
