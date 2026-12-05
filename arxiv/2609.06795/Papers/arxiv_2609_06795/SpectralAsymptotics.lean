module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "Generalized Zeckendorf
   expansions of the 2nd order", arXiv:2609.06795, https://arxiv.org/abs/2609.06795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06795.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Characteristic Roots, Binet Formulas, and Spectral Asymptotics

This module establishes the spectral identities, Binet formulas via `LinearRecurrence.orderTwo`,
small-parameter examples, and order-error bounds for second-order generalized Zeckendorf
expansions (`arXiv:2609.06795`).

## Main declarations

* `Papers.arxiv_2609_06795.charRootAlpha_sq`,
  `Papers.arxiv_2609_06795.charRootBeta_sq`,
  `Papers.arxiv_2609_06795.charRootAlpha_add_charRootBeta`,
  `Papers.arxiv_2609_06795.charRootAlpha_mul_charRootBeta`: quadratic and Vieta identities for
  the characteristic polynomial `x^2 - gx - h`.
* `Papers.arxiv_2609_06795.one_lt_charRootAlpha`,
  `Papers.arxiv_2609_06795.omegaConst_lt_one`,
  `Papers.arxiv_2609_06795.betaAbs_lt_charRootAlpha`,
  `Papers.arxiv_2609_06795.gammaConst_lt_one`,
  `Papers.arxiv_2609_06795.vConst_eq_alpha_div_add_one`,
  `Papers.arxiv_2609_06795.omegaConst_pow_rec`: positivity, strict bounds, and recurrence
  identities for the spectral constants `α, β, ω, β₀, γ, v`.
* `Papers.arxiv_2609_06795.recSeq_binet`, `Papers.arxiv_2609_06795.HSeq_binet`:
  Binet formulas for second-order recurrence sequences via `LinearRecurrence.orderTwo` and
  `LinearRecurrence.eq_div_of_isSolution_orderTwo`.
* `Papers.arxiv_2609_06795.charRootAlpha_sub_one`, `Papers.arxiv_2609_06795.HSeq_sub_one`,
  `Papers.arxiv_2609_06795.HSeq_golden_binet`: base-`h` and `g`-golden ratio examples.
* `Papers.arxiv_2609_06795.G_eq_ratio_H_add_err`,
  `Papers.arxiv_2609_06795.H_eq_ratio_G_add_err`,
  `Papers.arxiv_2609_06795.G_ge_const_mul_pow`,
  `Papers.arxiv_2609_06795.ord_le_logb_add_const`,
  `Papers.arxiv_2609_06795.sum_betaAbs_le_mul_errTerm`: asymptotic ratio approximations,
  exponential lower bounds, and the order/error-sum lemma.

## Source correspondence

* `Zec-Expansions-2nd-Order-6-arXiv.tex` (`arXiv:2609.06795`):
  * `def:char-poly` (`HSeq_binet`, `charRootAlpha_sq`, `charRootBeta_lt_charRootAlpha`)
  * `exm:base-h` (`charRootAlpha_sub_one`, `charRootBeta_sub_one`, `HSeq_sub_one`)
  * `exm:g-golden` (`charRootAlpha_one`, `charRootBeta_one`, `HSeq_golden_binet`,
    `HSeq_two_one_prefix`, `evalSeq_HSeq_two_one_ex1`, `evalSeq_HSeq_two_one_ex2`,
    `evalSeq_HSeq_two_one_ex3`)
  * `def:R`, `eq:E(X)` (`omegaConst_pos`, `betaAbs_pos`, `gammaConst_lt_one`, `rConst_eq_omega`,
    `errTerm_pos_of_two_le`, `one_isBigO_errTerm`)
  * `eq:G-binet`, `eq:Gk-Hk` (`recSeq_binet`, `a0Const_pos`, `a1Const_pos`,
    `a0Const_div_a1Const_eq_rConst`, `G_eq_ratio_H_add_err`, `H_eq_ratio_G_add_err`)
  * `lem:m` (`G_ge_const_mul_pow`, `ord_le_logb_add_const`, `sum_betaAbs_le_mul_errTerm`)
  * Section 6.2 & 6.3 (`vConst_eq_alpha_div_add_one`, `omegaConst_pow_rec`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06795

/-! ### Characteristic polynomial and spectral constants -/

private theorem discriminant_nonneg (g h : ℕ) : 0 ≤ (g : ℝ) ^ 2 + 4 * (h : ℝ) := by
  positivity

private theorem sq_lt_discriminant {g h : ℕ} (hh : 0 < h) :
    (g : ℝ) ^ 2 < (g : ℝ) ^ 2 + 4 * (h : ℝ) := by
  have hh' : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  linarith

private theorem nat_lt_sqrt_discriminant {g h : ℕ} (hh : 0 < h) :
    (g : ℝ) < Real.sqrt ((g : ℝ) ^ 2 + 4 * (h : ℝ)) := by
  calc
    (g : ℝ) = Real.sqrt ((g : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg g)).symm
    _ < Real.sqrt ((g : ℝ) ^ 2 + 4 * (h : ℝ)) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) (sq_lt_discriminant hh)

/-- The larger root `charRootAlpha g h` satisfies `α ^ 2 = g * α + h`. -/
theorem charRootAlpha_sq (g h : ℕ) :
    charRootAlpha g h ^ 2 = (g : ℝ) * charRootAlpha g h + (h : ℝ) := by
  rw [charRootAlpha_def]
  have hsq : Real.sqrt ((g : ℝ) ^ 2 + 4 * (h : ℝ)) ^ 2 = (g : ℝ) ^ 2 + 4 * (h : ℝ) :=
    Real.sq_sqrt (discriminant_nonneg g h)
  linear_combination hsq / 4

/-- The conjugate root `charRootBeta g h` satisfies `β ^ 2 = g * β + h`. -/
theorem charRootBeta_sq (g h : ℕ) :
    charRootBeta g h ^ 2 = (g : ℝ) * charRootBeta g h + (h : ℝ) := by
  rw [charRootBeta_def]
  have hsq : Real.sqrt ((g : ℝ) ^ 2 + 4 * (h : ℝ)) ^ 2 = (g : ℝ) ^ 2 + 4 * (h : ℝ) :=
    Real.sq_sqrt (discriminant_nonneg g h)
  linear_combination hsq / 4

/-- Vieta sum identity `α + β = g`. -/
theorem charRootAlpha_add_charRootBeta (g h : ℕ) :
    charRootAlpha g h + charRootBeta g h = (g : ℝ) := by
  rw [charRootAlpha_def, charRootBeta_def]
  ring

/-- Vieta product identity `α * β = -h`. -/
theorem charRootAlpha_mul_charRootBeta (g h : ℕ) :
    charRootAlpha g h * charRootBeta g h = -(h : ℝ) := by
  rw [charRootAlpha_def, charRootBeta_def]
  have hsq : Real.sqrt ((g : ℝ) ^ 2 + 4 * (h : ℝ)) ^ 2 = (g : ℝ) ^ 2 + 4 * (h : ℝ) :=
    Real.sq_sqrt (discriminant_nonneg g h)
  linear_combination -hsq / 4

/-- Strict lower bound `(g : ℝ) < charRootAlpha g h` whenever `0 < h`. -/
theorem nat_lt_charRootAlpha {g h : ℕ} (hh : 0 < h) : (g : ℝ) < charRootAlpha g h := by
  rw [charRootAlpha_def]
  linarith [nat_lt_sqrt_discriminant (g := g) hh]

/-- Positivity `0 < charRootAlpha g h` whenever `0 < h`. -/
theorem charRootAlpha_pos {g h : ℕ} (hh : 0 < h) : 0 < charRootAlpha g h :=
  lt_of_le_of_lt (Nat.cast_nonneg g) (nat_lt_charRootAlpha hh)

/-- Non-vanishing `charRootAlpha g h ≠ 0` whenever `0 < h`. -/
theorem charRootAlpha_ne_zero {g h : ℕ} (hh : 0 < h) : charRootAlpha g h ≠ 0 :=
  (charRootAlpha_pos hh).ne'

/-- Strict bound `1 < charRootAlpha g h` for positive parameters `0 < g` and `0 < h`. -/
theorem one_lt_charRootAlpha {g h : ℕ} (hg : 0 < g) (hh : 0 < h) : 1 < charRootAlpha g h := by
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  exact lt_of_le_of_lt hg1 (nat_lt_charRootAlpha hh)

/-- Negativity `charRootBeta g h < 0` whenever `0 < h`. -/
theorem charRootBeta_lt_zero {g h : ℕ} (hh : 0 < h) : charRootBeta g h < 0 := by
  rw [charRootBeta_def]
  linarith [nat_lt_sqrt_discriminant (g := g) hh]

/-- Non-vanishing `charRootBeta g h ≠ 0` whenever `0 < h`. -/
theorem charRootBeta_ne_zero {g h : ℕ} (hh : 0 < h) : charRootBeta g h ≠ 0 :=
  (charRootBeta_lt_zero hh).ne

/-- Strict separation `charRootBeta g h < charRootAlpha g h` whenever `0 < h`. -/
theorem charRootBeta_lt_charRootAlpha {g h : ℕ} (hh : 0 < h) :
    charRootBeta g h < charRootAlpha g h :=
  (charRootBeta_lt_zero hh).trans (charRootAlpha_pos hh)

/-- Positivity of the root gap `charRootAlpha g h - charRootBeta g h` whenever `0 < h`. -/
theorem charRootAlpha_sub_charRootBeta_pos {g h : ℕ} (hh : 0 < h) :
    0 < charRootAlpha g h - charRootBeta g h :=
  sub_pos.mpr (charRootBeta_lt_charRootAlpha hh)

/-- Positivity `0 < omegaConst g h` whenever `0 < h`. -/
theorem omegaConst_pos {g h : ℕ} (hh : 0 < h) : 0 < omegaConst g h := by
  rw [omegaConst_def]
  exact one_div_pos.mpr (charRootAlpha_pos hh)

/-- Upper bound `omegaConst g h < 1` for `0 < g` and `0 < h`. -/
theorem omegaConst_lt_one {g h : ℕ} (hg : 0 < g) (hh : 0 < h) : omegaConst g h < 1 := by
  rw [omegaConst_def]
  exact div_lt_one (charRootAlpha_pos hh) |>.mpr (one_lt_charRootAlpha hg hh)

/-- Identification `betaAbs g h = -charRootBeta g h` whenever `0 < h`. -/
theorem betaAbs_eq_neg_charRootBeta {g h : ℕ} (hh : 0 < h) :
    betaAbs g h = -charRootBeta g h := by
  rw [betaAbs_def]
  exact abs_of_neg (charRootBeta_lt_zero hh)

/-- Positivity `0 < betaAbs g h` whenever `0 < h`. -/
theorem betaAbs_pos {g h : ℕ} (hh : 0 < h) : 0 < betaAbs g h := by
  rw [betaAbs_def]
  exact abs_pos.mpr (charRootBeta_ne_zero hh)

/-- Strict dominance `betaAbs g h < charRootAlpha g h` for `0 < g` and `0 < h`. -/
theorem betaAbs_lt_charRootAlpha {g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    betaAbs g h < charRootAlpha g h := by
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  rw [betaAbs_eq_neg_charRootBeta hh]
  linarith [charRootAlpha_add_charRootBeta g h]

/-- Error exponent bound `gammaConst g h < 1` for `0 < g` and `0 < h`. -/
theorem gammaConst_lt_one {g h : ℕ} (hg : 0 < g) (hh : 0 < h) : gammaConst g h < 1 := by
  rw [gammaConst_def]
  have hα : 1 < charRootAlpha g h := one_lt_charRootAlpha hg hh
  have hlog_pos : 0 < Real.log (charRootAlpha g h) := Real.log_pos hα
  rw [Real.logb, div_lt_one hlog_pos]
  exact Real.log_lt_log (betaAbs_pos hh) (betaAbs_lt_charRootAlpha hg hh)

/-- Positivity `0 < vConst g h` whenever `0 < h`. -/
theorem vConst_pos {g h : ℕ} (hh : 0 < h) : 0 < vConst g h := by
  rw [vConst_def]
  have hω : 0 < omegaConst g h := omegaConst_pos hh
  positivity

/-- Strict upper bound `vConst g h < 1` whenever `0 < h`. -/
theorem vConst_lt_one {g h : ℕ} (hh : 0 < h) : vConst g h < 1 := by
  rw [vConst_def]
  have hω : 0 < omegaConst g h := omegaConst_pos hh
  exact div_lt_one (by linarith) |>.mpr (by linarith)

/-- Ratio formula `vConst g h = charRootAlpha g h / (charRootAlpha g h + 1)`. -/
theorem vConst_eq_alpha_div_add_one {g h : ℕ} (hh : 0 < h) :
    vConst g h = charRootAlpha g h / (charRootAlpha g h + 1) := by
  rw [vConst_def, omegaConst_def]
  have hα : charRootAlpha g h ≠ 0 := charRootAlpha_ne_zero hh
  have hα1 : charRootAlpha g h + 1 ≠ 0 := by linarith [charRootAlpha_pos (g := g) hh]
  field_simp

/-- Recurrence-fraction formula `v = (g * α + h) / ((g + 1) * α + h)`. -/
theorem vConst_eq_rec_div {g h : ℕ} (hh : 0 < h) :
    vConst g h =
      ((g : ℝ) * charRootAlpha g h + (h : ℝ)) /
        (((g : ℝ) + 1) * charRootAlpha g h + (h : ℝ)) := by
  rw [vConst_eq_alpha_div_add_one hh]
  have hα : charRootAlpha g h ≠ 0 := charRootAlpha_ne_zero hh
  have hsq : charRootAlpha g h ^ 2 = (g : ℝ) * charRootAlpha g h + (h : ℝ) :=
    charRootAlpha_sq g h
  have hden : ((g : ℝ) + 1) * charRootAlpha g h + (h : ℝ) =
      charRootAlpha g h * (charRootAlpha g h + 1) := by
    linear_combination -hsq
  rw [← hsq, hden, sq, mul_div_mul_left _ _ hα]

/-- Integer-power recurrence `ω ^ n = g * ω ^ (n + 1) + h * ω ^ (n + 2)`. -/
theorem omegaConst_pow_rec {g h : ℕ} (hh : 0 < h) (n : ℤ) :
    omegaConst g h ^ n =
      (g : ℝ) * omegaConst g h ^ (n + 1) + (h : ℝ) * omegaConst g h ^ (n + 2) := by
  have hω : omegaConst g h ≠ 0 := (omegaConst_pos hh).ne'
  have hα : charRootAlpha g h ≠ 0 := charRootAlpha_ne_zero hh
  have hquad : 1 = (g : ℝ) * omegaConst g h + (h : ℝ) * omegaConst g h ^ 2 := by
    rw [omegaConst_def]
    have hsq := charRootAlpha_sq g h
    field_simp
    linarith
  calc
    omegaConst g h ^ n
        = omegaConst g h ^ n *
            ((g : ℝ) * omegaConst g h + (h : ℝ) * omegaConst g h ^ 2) := by
          rw [← hquad, mul_one]
    _ = (g : ℝ) * (omegaConst g h ^ n * omegaConst g h ^ (1 : ℤ)) +
          (h : ℝ) * (omegaConst g h ^ n * omegaConst g h ^ (2 : ℤ)) := by
          simp only [zpow_one, zpow_two]
          ring
    _ = (g : ℝ) * omegaConst g h ^ (n + 1) + (h : ℝ) * omegaConst g h ^ (n + 2) := by
          rw [← zpow_add₀ hω, ← zpow_add₀ hω]

/-- Natural-power recurrence `ω ^ n = g * ω ^ (n + 1) + h * ω ^ (n + 2)`. -/
theorem omegaConst_nat_pow_rec {g h : ℕ} (hh : 0 < h) (n : ℕ) :
    omegaConst g h ^ n =
      (g : ℝ) * omegaConst g h ^ (n + 1) + (h : ℝ) * omegaConst g h ^ (n + 2) := by
  simpa [← zpow_natCast] using omegaConst_pow_rec hh (n : ℤ)

/-! ### Binet formulas via `LinearRecurrence.orderTwo` and small examples -/

/-- Any `IsRecurrenceSeq g h G` sequence casts to a real solution of
`LinearRecurrence.orderTwo (α + β) (α * β)`. -/
theorem isSolution_orderTwo_cast {g h : ℕ} {G : ℕ → ℕ} (hG : IsRecurrenceSeq g h G) :
    (LinearRecurrence.orderTwo (charRootAlpha g h + charRootBeta g h)
      (charRootAlpha g h * charRootBeta g h)).IsSolution (fun k ↦ (G k : ℝ)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  rw [isRecurrenceSeq_iff] at hG
  intro k
  have hk : (G (k + 2) : ℝ) = (g : ℝ) * (G (k + 1) : ℝ) + (h : ℝ) * (G k : ℝ) := by
    exact_mod_cast hG k
  rw [charRootAlpha_add_charRootBeta, charRootAlpha_mul_charRootBeta]
  linarith

/-- Divided Binet formula obtained directly from `LinearRecurrence.eq_div_of_isSolution_orderTwo`.
-/
theorem recSeq_binet_div {g h : ℕ} {G : ℕ → ℕ} (hh : 0 < h) (hG : IsRecurrenceSeq g h G)
    (k : ℕ) :
    (G k : ℝ) =
      (((G 1 : ℝ) - charRootBeta g h * (G 0 : ℝ)) * charRootAlpha g h ^ k -
        ((G 1 : ℝ) - charRootAlpha g h * (G 0 : ℝ)) * charRootBeta g h ^ k) /
        (charRootAlpha g h - charRootBeta g h) :=
  LinearRecurrence.eq_div_of_isSolution_orderTwo (charRootBeta_lt_charRootAlpha hh).ne'
    (isSolution_orderTwo_cast hG) k

/-- Binet formula `(G k : ℝ) = a1Const g h G * α ^ (k + 1) + b1Const g h G * β ^ (k + 1)`. -/
theorem recSeq_binet {g h : ℕ} {G : ℕ → ℕ} (hh : 0 < h) (hG : IsRecurrenceSeq g h G)
    (k : ℕ) :
    (G k : ℝ) =
      a1Const g h G * charRootAlpha g h ^ (k + 1) +
        b1Const g h G * charRootBeta g h ^ (k + 1) := by
  rw [recSeq_binet_div hh hG k, a1Const_def, b1Const_def]
  have hα : charRootAlpha g h ≠ 0 := charRootAlpha_ne_zero hh
  have hβ : charRootBeta g h ≠ 0 := charRootBeta_ne_zero hh
  have hgap : charRootAlpha g h - charRootBeta g h ≠ 0 :=
    (charRootAlpha_sub_charRootBeta_pos hh).ne'
  have hmul : (h : ℝ) = -(charRootAlpha g h * charRootBeta g h) := by
    linarith [charRootAlpha_mul_charRootBeta g h]
  rw [hmul, pow_succ', pow_succ']
  field_simp
  ring

/-- Coincidence `a1Const g h (HSeq g h) = a0Const g h`. -/
theorem a1Const_HSeq (g h : ℕ) : a1Const g h (HSeq g h) = a0Const g h := by
  rw [a1Const_def, a0Const_def, HSeq_zero, HSeq_one]
  push_cast
  ring

/-- Coincidence `b1Const g h (HSeq g h) = b0Const g h`. -/
theorem b1Const_HSeq (g h : ℕ) : b1Const g h (HSeq g h) = b0Const g h := by
  rw [b1Const_def, b0Const_def, HSeq_zero, HSeq_one]
  push_cast
  ring

/-- Binet formula for the canonical increasing fundamental sequence `HSeq g h`. -/
theorem HSeq_binet {g h : ℕ} (hh : 0 < h) (k : ℕ) :
    (HSeq g h k : ℝ) =
      a0Const g h * charRootAlpha g h ^ (k + 1) +
        b0Const g h * charRootBeta g h ^ (k + 1) := by
  have hrec : IsRecurrenceSeq g h (HSeq g h) := by
    rw [HSeq_def]
    exact isRecurrenceSeq_recSeq g h 1 (g + 1)
  rw [← a1Const_HSeq g h, ← b1Const_HSeq g h]
  exact recSeq_binet hh hrec k

/-- Positivity of the leading Binet coefficient `a0Const g h` whenever `0 < h`. -/
theorem a0Const_pos {g h : ℕ} (hh : 0 < h) : 0 < a0Const g h := by
  rw [a0Const_def]
  have hα : 0 < charRootAlpha g h := charRootAlpha_pos hh
  have hgap : 0 < charRootAlpha g h - charRootBeta g h := charRootAlpha_sub_charRootBeta_pos hh
  positivity

/-- Positivity of the leading Binet coefficient `a1Const g h G` for positive initial terms. -/
theorem a1Const_pos {g h : ℕ} {G : ℕ → ℕ} (hh : 0 < h) (hG0 : 0 < G 0) (hG1 : 0 < G 1) :
    0 < a1Const g h G := by
  rw [a1Const_def]
  have hα : 0 < charRootAlpha g h := charRootAlpha_pos hh
  have hgap : 0 < charRootAlpha g h - charRootBeta g h := charRootAlpha_sub_charRootBeta_pos hh
  have hh' : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have h0' : (0 : ℝ) < (G 0 : ℝ) := Nat.cast_pos.mpr hG0
  have h1' : (0 : ℝ) < (G 1 : ℝ) := Nat.cast_pos.mpr hG1
  positivity

/-- Ratio identity `a0Const g h / a1Const g h G = rConst g h G`. -/
theorem a0Const_div_a1Const_eq_rConst {g h : ℕ} {G : ℕ → ℕ} (hh : 0 < h) :
    a0Const g h / a1Const g h G = rConst g h G := by
  rw [a0Const_def, a1Const_def, rConst_def]
  have hden : charRootAlpha g h ^ 2 * (charRootAlpha g h - charRootBeta g h) ≠ 0 := by
    have hα : charRootAlpha g h ≠ 0 := charRootAlpha_ne_zero hh
    have hgap : charRootAlpha g h - charRootBeta g h ≠ 0 :=
      (charRootAlpha_sub_charRootBeta_pos hh).ne'
    exact mul_ne_zero (pow_ne_zero 2 hα) hgap
  exact div_div_div_cancel_right₀ hden _ _

/-- Positivity of `rConst g h G` for positive initial terms. -/
theorem rConst_pos {g h : ℕ} {G : ℕ → ℕ} (hh : 0 < h) (hG0 : 0 < G 0) (hG1 : 0 < G 1) :
    0 < rConst g h G := by
  rw [← a0Const_div_a1Const_eq_rConst hh]
  exact div_pos (a0Const_pos hh) (a1Const_pos hh hG0 hG1)

/-- Expression of `rConst g h G` in terms of `omegaConst g h = 1 / α`. -/
theorem rConst_eq_omega {g h : ℕ} {G : ℕ → ℕ} (hh : 0 < h) :
    rConst g h G =
      ((g + 1 : ℝ) + (h : ℝ) * omegaConst g h) /
        ((G 1 : ℝ) + (h : ℝ) * (G 0 : ℝ) * omegaConst g h) := by
  rw [rConst_def, omegaConst_def]
  have hα : charRootAlpha g h ≠ 0 := charRootAlpha_ne_zero hh
  have h1 : (g + 1 : ℝ) * charRootAlpha g h + (h : ℝ) =
      ((g + 1 : ℝ) + (h : ℝ) * (1 / charRootAlpha g h)) * charRootAlpha g h := by
    field_simp
  have h2 : (G 1 : ℝ) * charRootAlpha g h + (h : ℝ) * (G 0 : ℝ) =
      ((G 1 : ℝ) + (h : ℝ) * (G 0 : ℝ) * (1 / charRootAlpha g h)) * charRootAlpha g h := by
    field_simp
  rw [h1, h2, mul_div_mul_right _ _ hα]

/-- Base-`h` specialization (`(g, h) = (h - 1, h)` with `2 ≤ h`): `α = h`. -/
theorem charRootAlpha_sub_one {h : ℕ} (hh : 2 ≤ h) : charRootAlpha (h - 1) h = (h : ℝ) := by
  rw [charRootAlpha_def]
  have h1 : h - 1 + 1 = h := by omega
  have h2 : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by exact_mod_cast h1
  have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by linarith
  have hdisc : ((h : ℝ) - 1) ^ 2 + 4 * (h : ℝ) = ((h : ℝ) + 1) ^ 2 := by ring
  rw [hcast, hdisc, Real.sqrt_sq (by positivity)]
  ring

/-- Base-`h` specialization (`(g, h) = (h - 1, h)` with `2 ≤ h`): `β = -1`. -/
theorem charRootBeta_sub_one {h : ℕ} (hh : 2 ≤ h) : charRootBeta (h - 1) h = -1 := by
  have hsum := charRootAlpha_add_charRootBeta (h - 1) h
  have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    have : h - 1 + 1 = h := by omega
    have : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by exact_mod_cast this
    linarith
  rw [charRootAlpha_sub_one hh, hcast] at hsum
  linarith

/-- Base-`h` specialization: `HSeq (h - 1) h k = h ^ k`. -/
theorem HSeq_sub_one {h : ℕ} (hh : 2 ≤ h) (k : ℕ) : HSeq (h - 1) h k = h ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [HSeq_one, pow_one]
    omega
  | more n ih0 ih1 =>
    rw [HSeq_add_two, ih0, ih1]
    have hmul : (h - 1) * h ^ (n + 1) + h * h ^ n = ((h - 1) + 1) * h ^ (n + 1) := by
      rw [pow_succ']
      ring
    rw [hmul, Nat.sub_add_cancel (by omega)]
    ring

/-- Explicit positive root for `h = 1`: `α = (g + √(g^2 + 4)) / 2`. -/
theorem charRootAlpha_one (g : ℕ) :
    charRootAlpha g 1 = ((g : ℝ) + Real.sqrt ((g : ℝ) ^ 2 + 4)) / 2 := by
  rw [charRootAlpha_def]
  norm_num

/-- Explicit conjugate root for `h = 1`: `β = (g - √(g^2 + 4)) / 2`. -/
theorem charRootBeta_one (g : ℕ) :
    charRootBeta g 1 = ((g : ℝ) - Real.sqrt ((g : ℝ) ^ 2 + 4)) / 2 := by
  rw [charRootBeta_def]
  norm_num

/-- Explicit Binet formula for the `g`-golden ratio fundamental sequence `HSeq g 1`. -/
theorem HSeq_golden_binet (g k : ℕ) :
    (HSeq g 1 k : ℝ) =
      ((charRootBeta g 1 - 1) * charRootAlpha g 1 ^ (k + 1) -
        (charRootAlpha g 1 - 1) * charRootBeta g 1 ^ (k + 1)) /
        (charRootBeta g 1 - charRootAlpha g 1) := by
  have hrec : IsRecurrenceSeq g 1 (HSeq g 1) := by
    rw [HSeq_def]
    exact isRecurrenceSeq_recSeq g 1 1 (g + 1)
  rw [recSeq_binet_div one_pos hrec k, HSeq_zero, HSeq_one]
  have hgap : charRootAlpha g 1 - charRootBeta g 1 ≠ 0 :=
    (charRootAlpha_sub_charRootBeta_pos one_pos).ne'
  have hgap' : charRootBeta g 1 - charRootAlpha g 1 ≠ 0 := fun h ↦ hgap (by linarith)
  have hmul : charRootAlpha g 1 * charRootBeta g 1 = -1 := by
    simpa using charRootAlpha_mul_charRootBeta g 1
  have hsum : charRootAlpha g 1 + charRootBeta g 1 = (g : ℝ) :=
    charRootAlpha_add_charRootBeta g 1
  have h1 : (g : ℝ) + 1 - charRootBeta g 1 = -(charRootBeta g 1 - 1) * charRootAlpha g 1 := by
    linear_combination -hsum + hmul
  have h2 : (g : ℝ) + 1 - charRootAlpha g 1 = -(charRootAlpha g 1 - 1) * charRootBeta g 1 := by
    linear_combination -hsum + hmul
  push_cast
  simp only [mul_one]
  rw [h1, h2, pow_succ', pow_succ', div_eq_div_iff hgap hgap']
  ring

private theorem HSeq_two_one_two : HSeq 2 1 2 = 7 := by
  rw [HSeq_add_two, HSeq_one, HSeq_zero]

private theorem HSeq_two_one_three : HSeq 2 1 3 = 17 := by
  rw [HSeq_add_two, HSeq_two_one_two, HSeq_one]

private theorem HSeq_two_one_four : HSeq 2 1 4 = 41 := by
  rw [HSeq_add_two, HSeq_two_one_three, HSeq_two_one_two]

private theorem HSeq_two_one_five : HSeq 2 1 5 = 99 := by
  rw [HSeq_add_two, HSeq_two_one_four, HSeq_two_one_three]

/-- First six values `[1, 3, 7, 17, 41, 99]` of `HSeq 2 1`. -/
theorem HSeq_two_one_prefix :
    List.ofFn (fun k : Fin 6 ↦ HSeq 2 1 k) = [1, 3, 7, 17, 41, 99] := by
  simp [List.ofFn_succ, HSeq_zero, HSeq_one, HSeq_two_one_two, HSeq_two_one_three,
    HSeq_two_one_four, HSeq_two_one_five]

/-- Concrete expansion `evalSeq (HSeq 2 1) (ofList [0, 1, 1]) = 10`. -/
theorem evalSeq_HSeq_two_one_ex1 : evalSeq (HSeq 2 1) (ofList [0, 1, 1]) = 10 := by
  rw [evalSeq_eq_sum_range (ord_ofList_le _)]
  simp [Finset.sum_range_succ, HSeq_zero, HSeq_one, HSeq_two_one_two]

/-- Concrete expansion `evalSeq (HSeq 2 1) (ofList [2, 0, 1, 0, 1]) = 50`. -/
theorem evalSeq_HSeq_two_one_ex2 : evalSeq (HSeq 2 1) (ofList [2, 0, 1, 0, 1]) = 50 := by
  rw [evalSeq_eq_sum_range (ord_ofList_le _)]
  simp [Finset.sum_range_succ, HSeq_zero, HSeq_one, HSeq_two_one_two, HSeq_two_one_three,
    HSeq_two_one_four]

/-- Concrete expansion `evalSeq (HSeq 2 1) (ofList [1, 0, 0, 0, 0, 1]) = 100`. -/
theorem evalSeq_HSeq_two_one_ex3 : evalSeq (HSeq 2 1) (ofList [1, 0, 0, 0, 0, 1]) = 100 := by
  rw [evalSeq_eq_sum_range (ord_ofList_le _)]
  simp [Finset.sum_range_succ, HSeq_zero, HSeq_one, HSeq_two_one_two, HSeq_two_one_three,
    HSeq_two_one_four, HSeq_two_one_five]

/-! ### Asymptotic approximations and order/error bounds (`lem:m`) -/

/-- Approximation `G_k = (a₁ / a₀) H_k + O(β₀^{k+1})`. -/
theorem G_eq_ratio_H_add_err {g h : ℕ} {G : ℕ → ℕ} (hh : 0 < h) (hG : IsRecurrenceSeq g h G) :
    ∃ C > 0, ∀ k : ℕ,
      |(G k : ℝ) - (a1Const g h G / a0Const g h) * (HSeq g h k : ℝ)| ≤
        C * betaAbs g h ^ (k + 1) := by
  have ha0 : a0Const g h ≠ 0 := (a0Const_pos hh).ne'
  refine ⟨|b1Const g h G - (a1Const g h G / a0Const g h) * b0Const g h| + 1, by positivity,
    fun k ↦ ?_⟩
  rw [recSeq_binet hh hG k, HSeq_binet hh k]
  have hdiff :
      (a1Const g h G * charRootAlpha g h ^ (k + 1) +
          b1Const g h G * charRootBeta g h ^ (k + 1)) -
        (a1Const g h G / a0Const g h) *
          (a0Const g h * charRootAlpha g h ^ (k + 1) +
            b0Const g h * charRootBeta g h ^ (k + 1)) =
        (b1Const g h G - (a1Const g h G / a0Const g h) * b0Const g h) *
          charRootBeta g h ^ (k + 1) := by
    field_simp
    ring
  rw [hdiff, abs_mul, abs_pow, ← betaAbs_def]
  have hpow : 0 ≤ betaAbs g h ^ (k + 1) := pow_nonneg (betaAbs_pos hh).le _
  nlinarith

/-- Approximation `H_k = (a₀ / a₁) G_k + O(β₀^{k+1})` for positive initial terms. -/
theorem H_eq_ratio_G_add_err {g h : ℕ} {G : ℕ → ℕ} (hh : 0 < h) (hG : IsRecurrenceSeq g h G)
    (hG0 : 0 < G 0) (hG1 : 0 < G 1) :
    ∃ C > 0, ∀ k : ℕ,
      |(HSeq g h k : ℝ) - (a0Const g h / a1Const g h G) * (G k : ℝ)| ≤
        C * betaAbs g h ^ (k + 1) := by
  have ha1 : a1Const g h G ≠ 0 := (a1Const_pos hh hG0 hG1).ne'
  refine ⟨|b0Const g h - (a0Const g h / a1Const g h G) * b1Const g h G| + 1, by positivity,
    fun k ↦ ?_⟩
  rw [HSeq_binet hh k, recSeq_binet hh hG k]
  have hdiff :
      (a0Const g h * charRootAlpha g h ^ (k + 1) +
          b0Const g h * charRootBeta g h ^ (k + 1)) -
        (a0Const g h / a1Const g h G) *
          (a1Const g h G * charRootAlpha g h ^ (k + 1) +
            b1Const g h G * charRootBeta g h ^ (k + 1)) =
        (b0Const g h - (a0Const g h / a1Const g h G) * b1Const g h G) *
          charRootBeta g h ^ (k + 1) := by
    field_simp
    ring
  rw [hdiff, abs_mul, abs_pow, ← betaAbs_def]
  have hpow : 0 ≤ betaAbs g h ^ (k + 1) := pow_nonneg (betaAbs_pos hh).le _
  nlinarith

private theorem recSeq_pos {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hG : IsRecurrenceSeq g h G)
    (hG0 : 0 < G 0) (hG1 : 0 < G 1) (k : ℕ) : 0 < G k := by
  rw [isRecurrenceSeq_iff] at hG
  induction k using Nat.twoStepInduction with
  | zero => exact hG0
  | one => exact hG1
  | more n _ ih1 =>
    rw [hG n]
    exact Nat.add_pos_left (Nat.mul_pos hg ih1) _

/-- Exponential lower bound `c * α ^ k ≤ G k` with `c > 0` for all `k`. -/
theorem G_ge_const_mul_pow {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1) :
    ∃ c > 0, ∀ k : ℕ, c * charRootAlpha g h ^ k ≤ (G k : ℝ) := by
  have hα_pos : 0 < charRootAlpha g h := charRootAlpha_pos hh
  have hα_gt1 : 1 < charRootAlpha g h := one_lt_charRootAlpha hg hh
  have ha1 : 0 < a1Const g h G := a1Const_pos hh hG0 hG1
  have hq_lt1 : betaAbs g h / charRootAlpha g h < 1 :=
    (div_lt_one hα_pos).mpr (betaAbs_lt_charRootAlpha hg hh)
  have hq_nonneg : 0 ≤ betaAbs g h / charRootAlpha g h :=
    div_nonneg (betaAbs_pos hh).le hα_pos.le
  have htarget : 0 < a1Const g h G / (2 * (|b1Const g h G| + 1)) := by positivity
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one htarget hq_lt1
  refine ⟨min (a1Const g h G * charRootAlpha g h / 2) (1 / charRootAlpha g h ^ K),
    lt_min (by positivity) (by positivity), fun k ↦ ?_⟩
  by_cases hk : k ≤ K
  · have hpow_le : charRootAlpha g h ^ k ≤ charRootAlpha g h ^ K :=
      pow_le_pow_right₀ hα_gt1.le hk
    have h1 : (1 : ℝ) ≤ (G k : ℝ) := by exact_mod_cast recSeq_pos hg hG hG0 hG1 k
    have hmin : min (a1Const g h G * charRootAlpha g h / 2) (1 / charRootAlpha g h ^ K) ≤
        1 / charRootAlpha g h ^ K := min_le_right _ _
    calc
      min (a1Const g h G * charRootAlpha g h / 2) (1 / charRootAlpha g h ^ K) *
          charRootAlpha g h ^ k
          ≤ (1 / charRootAlpha g h ^ K) * charRootAlpha g h ^ k :=
            mul_le_mul_of_nonneg_right hmin (pow_nonneg hα_pos.le k)
      _ ≤ (1 / charRootAlpha g h ^ K) * charRootAlpha g h ^ K :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = 1 := by field_simp
      _ ≤ (G k : ℝ) := h1
  · have hkK : K ≤ k + 1 := by omega
    have hq_pow : (betaAbs g h / charRootAlpha g h) ^ (k + 1) ≤
        (betaAbs g h / charRootAlpha g h) ^ K :=
      pow_le_pow_of_le_one hq_nonneg hq_lt1.le hkK
    have hrem_abs : |b1Const g h G * (charRootBeta g h / charRootAlpha g h) ^ (k + 1)| ≤
        a1Const g h G / 2 := by
      rw [abs_mul, abs_pow, abs_div, ← betaAbs_def, abs_of_pos hα_pos]
      have hb_le : |b1Const g h G| ≤ |b1Const g h G| + 1 := by linarith
      calc
        |b1Const g h G| * (betaAbs g h / charRootAlpha g h) ^ (k + 1)
            ≤ (|b1Const g h G| + 1) * (betaAbs g h / charRootAlpha g h) ^ K :=
              mul_le_mul hb_le hq_pow (pow_nonneg hq_nonneg _) (by positivity)
        _ ≤ (|b1Const g h G| + 1) * (a1Const g h G / (2 * (|b1Const g h G| + 1))) :=
              mul_le_mul_of_nonneg_left hK.le (by positivity)
        _ = a1Const g h G / 2 := by field_simp
    have hbin : a1Const g h G / 2 ≤
        a1Const g h G + b1Const g h G * (charRootBeta g h / charRootAlpha g h) ^ (k + 1) := by
      linarith [(abs_le.mp hrem_abs).1]
    have hG_eq : (G k : ℝ) =
        charRootAlpha g h ^ (k + 1) *
          (a1Const g h G + b1Const g h G * (charRootBeta g h / charRootAlpha g h) ^ (k + 1)) := by
      rw [recSeq_binet hh hG k]
      have hα_pow : charRootAlpha g h ^ (k + 1) ≠ 0 := pow_ne_zero _ hα_pos.ne'
      rw [div_pow]
      field_simp
    have hmin : min (a1Const g h G * charRootAlpha g h / 2) (1 / charRootAlpha g h ^ K) ≤
        a1Const g h G * charRootAlpha g h / 2 := min_le_left _ _
    calc
      min (a1Const g h G * charRootAlpha g h / 2) (1 / charRootAlpha g h ^ K) *
          charRootAlpha g h ^ k
          ≤ (a1Const g h G * charRootAlpha g h / 2) * charRootAlpha g h ^ k :=
            mul_le_mul_of_nonneg_right hmin (pow_nonneg hα_pos.le k)
      _ = charRootAlpha g h ^ (k + 1) * (a1Const g h G / 2) := by
            rw [pow_succ]
            ring
      _ ≤ charRootAlpha g h ^ (k + 1) *
            (a1Const g h G +
              b1Const g h G * (charRootBeta g h / charRootAlpha g h) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hbin (pow_nonneg hα_pos.le _)
      _ = (G k : ℝ) := hG_eq.symm

/-- Exponential lower bound `c * α ^ k ≤ HSeq g h k` with `c > 0` for all `k`. -/
theorem HSeq_ge_const_mul_pow {g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    ∃ c > 0, ∀ k : ℕ, c * charRootAlpha g h ^ k ≤ (HSeq g h k : ℝ) := by
  have hrec : IsRecurrenceSeq g h (HSeq g h) := by
    rw [HSeq_def]
    exact isRecurrenceSeq_recSeq g h 1 (g + 1)
  exact G_ge_const_mul_pow hg hh hrec (by simp) (by simp)

private theorem betaAbs_le_charRootAlpha (g h : ℕ) : betaAbs g h ≤ charRootAlpha g h := by
  rw [betaAbs_def, charRootAlpha_def, charRootBeta_def]
  have hg_le : (g : ℝ) ≤ Real.sqrt ((g : ℝ) ^ 2 + 4 * (h : ℝ)) := by
    calc
      (g : ℝ) = Real.sqrt ((g : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg g)).symm
      _ ≤ Real.sqrt ((g : ℝ) ^ 2 + 4 * (h : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ (h : ℝ) from Nat.cast_nonneg h])
  have hneg : ((g : ℝ) - Real.sqrt ((g : ℝ) ^ 2 + 4 * (h : ℝ))) / 2 ≤ 0 := by linarith
  rw [abs_of_nonpos hneg]
  linarith [show (0 : ℝ) ≤ (g : ℝ) from Nat.cast_nonneg g]

/-- Strict positivity of the error function `errTerm g h X` for `2 ≤ X`. -/
theorem errTerm_pos_of_two_le (g h : ℕ) {X : ℕ} (hX : 2 ≤ X) : 0 < errTerm g h X := by
  rw [errTerm_def]
  split_ifs with hlt heq
  · exact one_pos
  · have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    exact Real.log_pos hX1
  · have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    exact Real.rpow_pos_of_pos hX0 _

/-- Constant functions are `O(errTerm g h)` at `Filter.atTop`. -/
theorem one_isBigO_errTerm (g h : ℕ) :
    (fun _ : ℕ ↦ (1 : ℝ)) =O[Filter.atTop] errTerm g h := by
  rw [Asymptotics.isBigO_const_left_iff_pos_le_norm one_ne_zero]
  by_cases hlt : betaAbs g h < 1
  · refine ⟨1, one_pos, Filter.Eventually.of_forall fun X ↦ ?_⟩
    rw [errTerm_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    norm_num
  · by_cases heq : betaAbs g h = 1
    · refine ⟨Real.log 2, Real.log_pos (by norm_num),
        Filter.eventually_atTop.mpr ⟨2, fun X hX ↦ ?_⟩⟩
      rw [errTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
      have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      have hlog : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hX2
      have hpos : 0 ≤ Real.log (X : ℝ) := (Real.log_pos (by norm_num)).le.trans hlog
      simpa [Real.norm_eq_abs, abs_of_nonneg hpos] using hlog
    · have hgt : 1 < betaAbs g h := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hα_gt1 : 1 < charRootAlpha g h := lt_of_lt_of_le hgt (betaAbs_le_charRootAlpha g h)
      have hγ_nonneg : 0 ≤ gammaConst g h := by
        rw [gammaConst_def, Real.logb]
        exact div_nonneg (Real.log_pos hgt).le (Real.log_pos hα_gt1).le
      refine ⟨1, one_pos, Filter.eventually_atTop.mpr ⟨2, fun X hX ↦ ?_⟩⟩
      rw [errTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      have hrpow : 1 ≤ (X : ℝ) ^ gammaConst g h := Real.one_le_rpow hX1 hγ_nonneg
      have hrpos : 0 ≤ (X : ℝ) ^ gammaConst g h := zero_le_one.trans hrpow
      simpa [Real.norm_eq_abs, abs_of_nonneg hrpos] using hrpow

/-- Order bound: every `ε ∈ SSet g h G X` with `1 ≤ X` has `ord ε ≤ log_α X + C`. -/
theorem ord_le_logb_add_const {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1) :
    ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X → ∀ ε ∈ SSet g h G X,
      (ord ε : ℝ) ≤ Real.logb (charRootAlpha g h) X + C := by
  obtain ⟨c, hc_pos, hc⟩ := G_ge_const_mul_pow hg hh hG hG0 hG1
  have hα_gt1 : 1 < charRootAlpha g h := one_lt_charRootAlpha hg hh
  have hlog_pos : 0 < Real.log (charRootAlpha g h) := Real.log_pos hα_gt1
  refine ⟨max 0 (1 - Real.logb (charRootAlpha g h) c), fun X hX ε hε ↦ ?_⟩
  rw [mem_sSet_iff] at hε
  rcases eq_or_ne ε 0 with rfl | hne
  · simp only [ord_zero, Nat.cast_zero]
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hlogb_nonneg : 0 ≤ Real.logb (charRootAlpha g h) X := by
      rw [Real.logb]
      exact div_nonneg (Real.log_nonneg hX1) hlog_pos.le
    linarith [le_max_left (0 : ℝ) (1 - Real.logb (charRootAlpha g h) c)]
  · have hord_pos : 0 < ord ε := ord_pos_iff.mpr hne
    have hcoeff : 1 ≤ ε (ord ε - 1) := Nat.pos_of_ne_zero (ne_zero_ord_sub_one hne)
    have hsum_single : ε (ord ε - 1) * G (ord ε - 1) ≤ evalSeq G ε := by
      rw [evalSeq_eq_sum_range (le_refl (ord ε))]
      exact Finset.single_le_sum (f := fun k ↦ ε k * G k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have hG_le_X : (G (ord ε - 1) : ℝ) ≤ (X : ℝ) := by
      have h1 : G (ord ε - 1) ≤ evalSeq G ε :=
        le_trans (by simpa using Nat.mul_le_mul_right (G (ord ε - 1)) hcoeff) hsum_single
      exact_mod_cast h1.trans hε.2
    have hpow_le : charRootAlpha g h ^ (ord ε - 1) ≤ (X : ℝ) / c := by
      exact (le_div_iff₀ hc_pos).mpr (by linarith [hc (ord ε - 1)])
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hXc_pos : 0 < (X : ℝ) / c := div_pos hX_pos hc_pos
    have hpow_pos : 0 < charRootAlpha g h ^ (ord ε - 1) := pow_pos (charRootAlpha_pos hh) _
    have hlogb_le :
        Real.logb (charRootAlpha g h) (charRootAlpha g h ^ (ord ε - 1)) ≤
          Real.logb (charRootAlpha g h) ((X : ℝ) / c) :=
      (Real.logb_le_logb hα_gt1 hpow_pos hXc_pos).mpr hpow_le
    rw [Real.logb_pow, Real.logb_self_eq_one hα_gt1, mul_one,
      Real.logb_div hX_pos.ne' hc_pos.ne'] at hlogb_le
    have hcast : ((ord ε - 1 : ℕ) : ℝ) = (ord ε : ℝ) - 1 := by
      have : ord ε - 1 + 1 = ord ε := by omega
      have : ((ord ε - 1 : ℕ) : ℝ) + 1 = (ord ε : ℝ) := by exact_mod_cast this
      linarith
    rw [hcast] at hlogb_le
    linarith [le_max_right (0 : ℝ) (1 - Real.logb (charRootAlpha g h) c)]

private theorem sum_Icc_one_pow_eq (x : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, x ^ k = x * ∑ j ∈ Finset.range m, x ^ j := by
  have hIcc : Finset.Icc 1 m = (Finset.range m).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, hm⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hk⟩ ↦ by omega⟩
  rw [hIcc, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [pow_succ']

/-- Error-sum bound: for `2 ≤ X` and `ε ∈ SSet g h G X`,
`∑_{k=1}^{ord ε} β₀^k ≤ C₀ * errTerm g h X`. -/
theorem sum_betaAbs_le_mul_errTerm {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1) :
    ∃ C₀ : ℝ, ∀ X : ℕ, 2 ≤ X → ∀ ε ∈ SSet g h G X,
      (∑ k ∈ Finset.Icc 1 (ord ε), betaAbs g h ^ k) ≤ C₀ * errTerm g h X := by
  by_cases hlt : betaAbs g h < 1
  · have hβ_pos : 0 < betaAbs g h := betaAbs_pos hh
    have h1sub : 0 < 1 - betaAbs g h := sub_pos.mpr hlt
    refine ⟨betaAbs g h / (1 - betaAbs g h), fun X hX ε _ ↦ ?_⟩
    rw [errTerm_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), mul_one, sum_Icc_one_pow_eq,
      geom_sum_eq hlt.ne (ord ε)]
    have hgeom : (betaAbs g h ^ ord ε - 1) / (betaAbs g h - 1) ≤ 1 / (1 - betaAbs g h) := by
      have hnum : 1 - betaAbs g h ^ ord ε ≤ 1 := by
        linarith [pow_nonneg hβ_pos.le (ord ε)]
      have heq_div : (betaAbs g h ^ ord ε - 1) / (betaAbs g h - 1) =
          (1 - betaAbs g h ^ ord ε) / (1 - betaAbs g h) := by
        rw [div_eq_div_iff (by linarith) h1sub.ne']
        ring
      rw [heq_div]
      exact div_le_div_of_nonneg_right hnum h1sub.le
    calc
      betaAbs g h * ((betaAbs g h ^ ord ε - 1) / (betaAbs g h - 1))
          ≤ betaAbs g h * (1 / (1 - betaAbs g h)) :=
            mul_le_mul_of_nonneg_left hgeom hβ_pos.le
      _ = betaAbs g h / (1 - betaAbs g h) := by ring
  · obtain ⟨C, hC⟩ := ord_le_logb_add_const hg hh hG hG0 hG1
    by_cases heq : betaAbs g h = 1
    · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      refine ⟨1 / Real.log (charRootAlpha g h) + max C 0 / Real.log 2, fun X hX ε hε ↦ ?_⟩
      rw [errTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
      have hm : (ord ε : ℝ) ≤ Real.logb (charRootAlpha g h) X + C :=
        hC X (by omega) ε hε
      have hsum_eq : ∑ k ∈ Finset.Icc 1 (ord ε), betaAbs g h ^ k = (ord ε : ℝ) := by
        simp [heq]
      have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      have hlogX : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hX2
      have hC_le : C ≤ (max C 0 / Real.log 2) * Real.log (X : ℝ) := by
        calc
          C ≤ max C 0 := le_max_left _ _
          _ = (max C 0 / Real.log 2) * Real.log 2 := by field_simp
          _ ≤ (max C 0 / Real.log 2) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_left hlogX (div_nonneg (le_max_right _ _) hlog2_pos.le)
      rw [hsum_eq]
      calc
        (ord ε : ℝ) ≤ Real.log (X : ℝ) / Real.log (charRootAlpha g h) + C := by
          simpa [Real.logb] using hm
        _ = (1 / Real.log (charRootAlpha g h)) * Real.log (X : ℝ) + C := by ring
        _ ≤ (1 / Real.log (charRootAlpha g h)) * Real.log (X : ℝ) +
              (max C 0 / Real.log 2) * Real.log (X : ℝ) := by linarith
        _ = (1 / Real.log (charRootAlpha g h) + max C 0 / Real.log 2) * Real.log (X : ℝ) := by
            ring
    · have hβ_gt1 : 1 < betaAbs g h := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hβ_pos : 0 < betaAbs g h := zero_lt_one.trans hβ_gt1
      have hsub_pos : 0 < betaAbs g h - 1 := sub_pos.mpr hβ_gt1
      refine ⟨(betaAbs g h / (betaAbs g h - 1)) * betaAbs g h ^ C, fun X hX ε hε ↦ ?_⟩
      rw [errTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h heq), sum_Icc_one_pow_eq,
        geom_sum_eq hβ_gt1.ne' (ord ε)]
      have hgeom : (betaAbs g h ^ ord ε - 1) / (betaAbs g h - 1) ≤
          betaAbs g h ^ ord ε / (betaAbs g h - 1) :=
        div_le_div_of_nonneg_right (by linarith) hsub_pos.le
      have hm : (ord ε : ℝ) ≤ Real.logb (charRootAlpha g h) X + C :=
        hC X (by omega) ε hε
      have hrpow_le : betaAbs g h ^ (ord ε : ℝ) ≤
          betaAbs g h ^ (Real.logb (charRootAlpha g h) X + C) :=
        Real.rpow_le_rpow_of_exponent_le hβ_gt1.le hm
      have hrpow_nat : betaAbs g h ^ (ord ε : ℝ) = betaAbs g h ^ ord ε :=
        Real.rpow_natCast (betaAbs g h) (ord ε)
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hrpow_swap : betaAbs g h ^ Real.logb (charRootAlpha g h) X =
          (X : ℝ) ^ gammaConst g h := by
        rw [Real.rpow_def_of_pos hβ_pos, Real.rpow_def_of_pos hX_pos, gammaConst_def,
          Real.logb, Real.logb]
        congr 1
        ring
      have hrpow_add : betaAbs g h ^ (Real.logb (charRootAlpha g h) X + C) =
          betaAbs g h ^ C * (X : ℝ) ^ gammaConst g h := by
        rw [Real.rpow_add hβ_pos, hrpow_swap, mul_comm]
      rw [hrpow_nat, hrpow_add] at hrpow_le
      calc
        betaAbs g h * ((betaAbs g h ^ ord ε - 1) / (betaAbs g h - 1))
            ≤ betaAbs g h * (betaAbs g h ^ ord ε / (betaAbs g h - 1)) :=
              mul_le_mul_of_nonneg_left hgeom hβ_pos.le
        _ = (betaAbs g h / (betaAbs g h - 1)) * betaAbs g h ^ ord ε := by ring
        _ ≤ (betaAbs g h / (betaAbs g h - 1)) * (betaAbs g h ^ C * (X : ℝ) ^ gammaConst g h) :=
              mul_le_mul_of_nonneg_left hrpow_le (div_nonneg hβ_pos.le hsub_pos.le)
        _ = ((betaAbs g h / (betaAbs g h - 1)) * betaAbs g h ^ C) *
              (X : ℝ) ^ gammaConst g h := by ring

end Papers.arxiv_2609_06795
