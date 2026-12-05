module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Power series for roots of a
   trinomial and Kummer-like identities for higher order hypergeometric series",
   arXiv:2606.23750v2, https://arxiv.org/abs/2606.23750. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import Papers.arxiv_2606_23750.AltDiscriminantSeries

import Papers.arxiv_2606_23750.AltDiscriminantRefutationSOS
import Mathlib.Algebra.BigOperators.Fin

/-!
# Refutation of the Appendix C `_{n-1}F_{n-2}` Postulate (`n = 5` and `n = 7`)

This module formalizes the Note 9 refutations for Appendix C (`CC26_4.tex:1408-1448`) of
S. R. Mane, *Power series for roots of a trinomial and Kummer-like identities for higher order
hypergeometric series* (`arXiv:2606.23750v2`), under standard Lean axioms:

1. **Numeric fit disproofs**: `erratum_six_n5_fit_disproof` (`CC26_4.tex:1430-1438`, discrepancy
   at `γ₃`) and `erratum_alt_n7_fit_disproof` (`CC26_4.tex:1440-1448`, discrepancy already at
   `γ₁`, with quantitative `> 10⁻⁵` separation across the `10⁻¹⁰` rounding neighborhood of
   `(a₇, c₇)`).
2. **Universal `n = 5` refutation (`erratum_six_n5_no_real_params`, `erratum_six_n5_series_ne`,
   `erratum_six_n5_not_hypergeometric`)**: for every positive root `s` of `altScalePoly 5 s = 0`
   and all real parameters `(a, c : ℝ)`, matching `γ₁, γ₂, γ₃` leads via polynomial elimination
   modulo `16 s^3 - 40 s^2 + 75 s - 125 = 0` to a degree-10 polynomial `r(a, s) = 0` that is
   strictly positive across all `a : ℝ` (via an explicit two-square decomposition plus interval
   bounds on `[2.063286489, 2.063286490]`). Consequently `seriesG0 ℝ 5 s` is not equal to any
   real-parameter `₄F₃(a, 2a, 3a, 4a; c, 2c, 3c; ξ)` either formally or on any open neighborhood
   of `0` over `ℝ` or `ℂ`.
-/

public section

namespace Papers.arxiv_2606_23750

open scoped BigOperators Nat PowerSeries

/-! ### Postulate parameter families and closed-form coefficients -/

section PostulateParameters

/-- Upper parameter family `(a, 2a, ..., (n - 1)a)` for the Appendix C `_{n-1}F_{n-2}`
postulate (`CC26_4.tex:1410`). -/
def altPostulateUpper {K : Type*} [Ring K] (n : ℕ) (a : K) : Fin (n - 1) → K :=
  fun i ↦ ((i.1 + 1 : ℕ) : K) * a

/-- Lower parameter family `(c, 2c, ..., (n - 2)c)` for the Appendix C `_{n-1}F_{n-2}`
postulate (`CC26_4.tex:1410`). -/
def altPostulateLower {K : Type*} [Ring K] (n : ℕ) (c : K) : Fin (n - 2) → K :=
  fun j ↦ ((j.1 + 1 : ℕ) : K) * c

/-- Definitional formula for `altPostulateUpper`. -/
theorem altPostulateUpper_def {K : Type*} [Ring K] (n : ℕ) (a : K) (i : Fin (n - 1)) :
    altPostulateUpper n a i = ((i.1 + 1 : ℕ) : K) * a := by
  rfl

/-- Definitional formula for `altPostulateLower`. -/
theorem altPostulateLower_def {K : Type*} [Ring K] (n : ℕ) (c : K) (j : Fin (n - 2)) :
    altPostulateLower n c j = ((j.1 + 1 : ℕ) : K) * c := by
  rfl

private lemma prod_fin6 {M : Type*} [CommMonoid M] (f : Fin 6 → M) :
    ∏ i : Fin 6, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_one]
  simp only [mul_assoc]
  rfl

private lemma prod_fin5 {M : Type*} [CommMonoid M] (f : Fin 5 → M) :
    ∏ j : Fin 5, f j = f 0 * f 1 * f 2 * f 3 * f 4 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_one]
  simp only [mul_assoc]
  rfl

private lemma eval_ascPochhammer_two {K : Type*} [CommRing K] (x : K) :
    (ascPochhammer K 2).eval x = x * (x + 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ascPochhammer_succ_eval, ascPochhammer_one,
    Polynomial.eval_X, Nat.cast_one]

private lemma eval_ascPochhammer_three {K : Type*} [CommRing K] (x : K) :
    (ascPochhammer K 3).eval x = x * (x + 1) * (x + 2) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, ascPochhammer_succ_eval, eval_ascPochhammer_two]
  push_cast
  rfl

/-- Closed forms of `generalizedCoeff` at `k = 1, 2, 3` for the `n = 5` postulate
`₄F₃(a, 2a, 3a, 4a; c, 2c, 3c; 1)`. -/
theorem generalizedCoeff_altPostulate_five {K : Type*} [Field K] [CharZero K] (a c : K) :
    Hypergeometric.generalizedCoeff (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 1 =
        4 * a ^ 4 / c ^ 3 ∧
      Hypergeometric.generalizedCoeff (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 2 =
        2 * a ^ 4 * ((a + 1) * (2 * a + 1) * (3 * a + 1) * (4 * a + 1)) /
          (c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1))) ∧
      Hypergeometric.generalizedCoeff (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 3 =
        2 * a ^ 4 * ((a + 1) * (2 * a + 1) * (3 * a + 1) * (4 * a + 1)) *
            ((a + 2) * (2 * a + 2) * (3 * a + 2) * (4 * a + 2)) /
          (3 * c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1)) *
            ((c + 2) * (2 * c + 2) * (3 * c + 2))) := by
  have hc1 : Hypergeometric.generalizedCoeff
      (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 1 = 4 * a ^ 4 / c ^ 3 := by
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
    simp only [altPostulateUpper_def, altPostulateLower_def, ascPochhammer_one,
      Polynomial.eval_X, one_pow, mul_one, Nat.factorial_one, Nat.cast_one]
    have hnum :
        (((0 : Fin 4).1 + 1 : ℕ) : K) * a * ((((1 : Fin 4).1 + 1 : ℕ) : K) * a) *
          ((((2 : Fin 4).1 + 1 : ℕ) : K) * a) * ((((3 : Fin 4).1 + 1 : ℕ) : K) * a) =
          6 * (4 * a ^ 4) := by
      norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    have hden :
        (((0 : Fin 3).1 + 1 : ℕ) : K) * c * ((((1 : Fin 3).1 + 1 : ℕ) : K) * c) *
          ((((2 : Fin 3).1 + 1 : ℕ) : K) * c) = 6 * c ^ 3 := by
      norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    rw [hnum, hden, one_mul]
    exact mul_div_mul_left _ _ (by norm_num : (6 : K) ≠ 0)
  have hc2 : Hypergeometric.generalizedCoeff
      (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 2 =
        2 * a ^ 4 * ((a + 1) * (2 * a + 1) * (3 * a + 1) * (4 * a + 1)) /
          (c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1))) := by
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
    simp only [altPostulateUpper_def, altPostulateLower_def, eval_ascPochhammer_two,
      one_pow, mul_one]
    have hnum :
        (((0 : Fin 4).1 + 1 : ℕ) : K) * a * ((((0 : Fin 4).1 + 1 : ℕ) : K) * a + 1) *
          (((((1 : Fin 4).1 + 1 : ℕ) : K) * a) * ((((1 : Fin 4).1 + 1 : ℕ) : K) * a + 1)) *
          (((((2 : Fin 4).1 + 1 : ℕ) : K) * a) * ((((2 : Fin 4).1 + 1 : ℕ) : K) * a + 1)) *
          (((((3 : Fin 4).1 + 1 : ℕ) : K) * a) * ((((3 : Fin 4).1 + 1 : ℕ) : K) * a + 1)) =
          12 * (2 * a ^ 4 * ((a + 1) * (2 * a + 1) * (3 * a + 1) * (4 * a + 1))) := by
      norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    have hden :
        ((2 : ℕ).factorial : K) *
          ((((0 : Fin 3).1 + 1 : ℕ) : K) * c * ((((0 : Fin 3).1 + 1 : ℕ) : K) * c + 1) *
            (((((1 : Fin 3).1 + 1 : ℕ) : K) * c) * ((((1 : Fin 3).1 + 1 : ℕ) : K) * c + 1)) *
            (((((2 : Fin 3).1 + 1 : ℕ) : K) * c) * ((((2 : Fin 3).1 + 1 : ℕ) : K) * c + 1))) =
          12 * (c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1))) := by
      rw [show (2 : ℕ).factorial = 2 by decide]
      norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    rw [hnum, hden]
    exact mul_div_mul_left _ _ (by norm_num : (12 : K) ≠ 0)
  have hc3 : Hypergeometric.generalizedCoeff
      (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 3 =
        2 * a ^ 4 * ((a + 1) * (2 * a + 1) * (3 * a + 1) * (4 * a + 1)) *
            ((a + 2) * (2 * a + 2) * (3 * a + 2) * (4 * a + 2)) /
          (3 * c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1)) *
            ((c + 2) * (2 * c + 2) * (3 * c + 2))) := by
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
    simp only [altPostulateUpper_def, altPostulateLower_def, eval_ascPochhammer_three,
      one_pow, mul_one]
    have hnum :
        (((0 : Fin 4).1 + 1 : ℕ) : K) * a * ((((0 : Fin 4).1 + 1 : ℕ) : K) * a + 1) *
          ((((0 : Fin 4).1 + 1 : ℕ) : K) * a + 2) *
          (((((1 : Fin 4).1 + 1 : ℕ) : K) * a) * ((((1 : Fin 4).1 + 1 : ℕ) : K) * a + 1) *
            ((((1 : Fin 4).1 + 1 : ℕ) : K) * a + 2)) *
          (((((2 : Fin 4).1 + 1 : ℕ) : K) * a) * ((((2 : Fin 4).1 + 1 : ℕ) : K) * a + 1) *
            ((((2 : Fin 4).1 + 1 : ℕ) : K) * a + 2)) *
          (((((3 : Fin 4).1 + 1 : ℕ) : K) * a) * ((((3 : Fin 4).1 + 1 : ℕ) : K) * a + 1) *
            ((((3 : Fin 4).1 + 1 : ℕ) : K) * a + 2)) =
          12 * (2 * a ^ 4 * ((a + 1) * (2 * a + 1) * (3 * a + 1) * (4 * a + 1)) *
            ((a + 2) * (2 * a + 2) * (3 * a + 2) * (4 * a + 2))) := by
      norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    have hden :
        ((3 : ℕ).factorial : K) *
          ((((0 : Fin 3).1 + 1 : ℕ) : K) * c * ((((0 : Fin 3).1 + 1 : ℕ) : K) * c + 1) *
            ((((0 : Fin 3).1 + 1 : ℕ) : K) * c + 2) *
            (((((1 : Fin 3).1 + 1 : ℕ) : K) * c) * ((((1 : Fin 3).1 + 1 : ℕ) : K) * c + 1) *
              ((((1 : Fin 3).1 + 1 : ℕ) : K) * c + 2)) *
            (((((2 : Fin 3).1 + 1 : ℕ) : K) * c) * ((((2 : Fin 3).1 + 1 : ℕ) : K) * c + 1) *
              ((((2 : Fin 3).1 + 1 : ℕ) : K) * c + 2))) =
          12 * (3 * c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1)) *
            ((c + 2) * (2 * c + 2) * (3 * c + 2))) := by
      rw [show (3 : ℕ).factorial = 6 by decide]
      norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    rw [hnum, hden]
    exact mul_div_mul_left _ _ (by norm_num : (12 : K) ≠ 0)
  exact ⟨hc1, hc2, hc3⟩

/-- Closed form of `generalizedCoeff` at `k = 1` for the `n = 7` postulate
`₆F₅(a, 2a, 3a, 4a, 5a, 6a; c, 2c, 3c, 4c, 5c; 1)`. -/
theorem generalizedCoeff_altPostulate_seven_one {K : Type*} [Field K] [CharZero K] (a c : K) :
    Hypergeometric.generalizedCoeff (altPostulateUpper 7 a) (altPostulateLower 7 c) 1 1 =
      6 * a ^ 6 / c ^ 5 := by
  rw [Hypergeometric.generalizedCoeff_def, prod_fin6, prod_fin5]
  simp only [altPostulateUpper_def, altPostulateLower_def, ascPochhammer_one, Polynomial.eval_X,
    one_pow, mul_one, Nat.factorial_one, Nat.cast_one]
  have hnum :
      (((0 : Fin 6).1 + 1 : ℕ) : K) * a * ((((1 : Fin 6).1 + 1 : ℕ) : K) * a) *
        ((((2 : Fin 6).1 + 1 : ℕ) : K) * a) * ((((3 : Fin 6).1 + 1 : ℕ) : K) * a) *
        ((((4 : Fin 6).1 + 1 : ℕ) : K) * a) * ((((5 : Fin 6).1 + 1 : ℕ) : K) * a) =
        120 * (6 * a ^ 6) := by
    norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  have hden :
      (((0 : Fin 5).1 + 1 : ℕ) : K) * c * ((((1 : Fin 5).1 + 1 : ℕ) : K) * c) *
        ((((2 : Fin 5).1 + 1 : ℕ) : K) * c) * ((((3 : Fin 5).1 + 1 : ℕ) : K) * c) *
        ((((4 : Fin 5).1 + 1 : ℕ) : K) * c) =
        120 * c ^ 5 := by
    norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  rw [hnum, hden, one_mul]
  exact mul_div_mul_left _ _ (by norm_num : (120 : K) ≠ 0)

end PostulateParameters

/-! ### Numeric fit disproofs for `n = 5` (`CC26_4.tex:1430-1438`) and `n = 7` (`1440-1448`) -/

section NumericFitDisproofs

/-- Note 9 numeric fit disproof (`n = 5`, `CC26_4.tex:1430-1438`): at the reported fit
`(a₅, c₅) = (0.06488215078404166, 0.06743687485964298)`, the `ξ^3` coefficient differs from
`γ₃(s₅)` (`0.107417... < 0.10742 < 0.10746 < γ₃(s₅)`). -/
theorem erratum_six_n5_fit_disproof {s : ℝ} (hs_pos : 0 < s) (hs : altScalePoly 5 s = 0) :
    let a₅ : ℝ := 6488215078404166 / 10 ^ 17
    let c₅ : ℝ := 6743687485964298 / 10 ^ 17
    gammaCoeff 5 s 3 ≠
        Hypergeometric.generalizedCoeff (altPostulateUpper 5 a₅) (altPostulateLower 5 c₅) 1 3 ∧
      seriesG0 ℝ 5 s ≠
        PowerSeries.mk
          (fun k ↦ Hypergeometric.generalizedCoeff
            (altPostulateUpper 5 a₅) (altPostulateLower 5 c₅) 1 k) := by
  intro a₅ c₅
  obtain ⟨_, hs_lo, hs_hi⟩ := s5_cubic_and_bounds hs_pos hs
  obtain ⟨hd, _, _, _⟩ := gammaCoeff_five_pos hs_pos
  have hg3 := (gammaCoeff_five_values hd).2.2
  have hf3 := (generalizedCoeff_altPostulate_five a₅ c₅).2.2
  have hnum_lo :
      5 * (2063286489 / 10 ^ 9 + 1 : ℝ) ^ 3 *
          (24 * (2063286489 / 10 ^ 9 : ℝ) ^ 2 + 72 * (2063286489 / 10 ^ 9) + 55) <
        5 * (s + 1) ^ 3 * (24 * s ^ 2 + 72 * s + 55) := by
    have h1 : (2063286489 / 10 ^ 9 + 1 : ℝ) ^ 3 < (s + 1) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    have h2 :
        24 * (2063286489 / 10 ^ 9 : ℝ) ^ 2 + 72 * (2063286489 / 10 ^ 9) + 55 <
          24 * s ^ 2 + 72 * s + 55 := by
      have hsq : (2063286489 / 10 ^ 9 : ℝ) ^ 2 < s ^ 2 :=
        pow_lt_pow_left₀ hs_lo (by positivity) (by decide)
      linarith
    have hp1 : 0 < (2063286489 / 10 ^ 9 + 1 : ℝ) ^ 3 := by positivity
    have hp2 :
        0 < 24 * (2063286489 / 10 ^ 9 : ℝ) ^ 2 + 72 * (2063286489 / 10 ^ 9) + 55 := by
      positivity
    nlinarith
  have hden_hi : (4 * s + 5) ^ 5 < (4 * (2063286490 / 10 ^ 9) + 5 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  have hg3_lo : (10746 / 100000 : ℝ) < gammaCoeff 5 s 3 := by
    rw [hg3, lt_div_iff₀ (by positivity)]
    have hconst :
        (10746 / 100000 : ℝ) * (4 * (2063286490 / 10 ^ 9) + 5 : ℝ) ^ 5 <
          5 * (2063286489 / 10 ^ 9 + 1 : ℝ) ^ 3 *
            (24 * (2063286489 / 10 ^ 9 : ℝ) ^ 2 + 72 * (2063286489 / 10 ^ 9) + 55) := by
      norm_num
    nlinarith
  have hf3_hi :
      Hypergeometric.generalizedCoeff (altPostulateUpper 5 a₅) (altPostulateLower 5 c₅) 1 3 <
        (10742 / 100000 : ℝ) := by
    rw [hf3]
    dsimp only [a₅, c₅]
    norm_num
  have hne :
      gammaCoeff 5 s 3 ≠
        Hypergeometric.generalizedCoeff (altPostulateUpper 5 a₅) (altPostulateLower 5 c₅) 1 3 := by
    intro heq
    rw [heq] at hg3_lo
    exact absurd (hg3_lo.trans hf3_hi) (by norm_num)
  refine ⟨hne, fun hser ↦ hne ?_⟩
  have hcoeff := congr_arg (PowerSeries.coeff 3) hser
  simpa using hcoeff

/-- Numeric fit disproof (`n = 7`, `CC26_4.tex:1440-1448`): no `(a, c : ℝ)` within `10⁻¹⁰` of
the reported 16–17 digit fit `(a₇, c₇) = (0.02844486139350898, 0.0289201297905275)` matches
`γ₁(s₇)` within `10⁻⁵` or equals `seriesG0 ℝ 7 s` (`6 a^6 / c^5 < 0.157099 < 0.157111 < γ₁(s₇)`),
ruling out both exact equality and decimal rounding error. -/
theorem erratum_alt_n7_fit_disproof {s : ℝ} (hs_pos : 0 < s) (hs : altScalePoly 7 s = 0) :
    ¬ ∃ a c : ℝ, |a - 2844486139350898 / 10 ^ 17| ≤ 1 / 10 ^ 10 ∧
      |c - 289201297905275 / 10 ^ 16| ≤ 1 / 10 ^ 10 ∧
      (|gammaCoeff 7 s 1 -
          Hypergeometric.generalizedCoeff (altPostulateUpper 7 a) (altPostulateLower 7 c) 1 1| ≤
        1 / 10 ^ 5 ∨
        seriesG0 ℝ 7 s = PowerSeries.mk (fun k ↦
          Hypergeometric.generalizedCoeff (altPostulateUpper 7 a) (altPostulateLower 7 c) 1 k))
            := by
  rintro ⟨a, c, ha, hc, hbad⟩
  obtain ⟨hs_lo, hs_hi⟩ := s7_bounds hs_pos hs
  have hg1_lo : (157111 / 1000000 : ℝ) < gammaCoeff 7 s 1 := by
    rw [gammaCoeff_one, altDenom_def, show ((7 - 1 : ℕ) : ℝ) = 6 by norm_num,
      lt_div_iff₀ (by linarith)]
    linarith
  rcases abs_sub_le_iff.mp ha with ⟨ha_hi, ha_lo⟩
  rcases abs_sub_le_iff.mp hc with ⟨_, hc_lo⟩
  have ha_nn : 0 ≤ a := by linarith
  have ha_le : a ≤ 28444862 / 10 ^ 9 := by linarith
  have hc_lo' : (28920129 / 10 ^ 9 : ℝ) ≤ c := by linarith
  have hc_pos : (0 : ℝ) < c := by linarith
  have hpow_a : a ^ 6 ≤ (28444862 / 10 ^ 9 : ℝ) ^ 6 := pow_le_pow_left₀ ha_nn ha_le 6
  have hpow_c : (28920129 / 10 ^ 9 : ℝ) ^ 5 ≤ c ^ 5 :=
    pow_le_pow_left₀ (by norm_num) hc_lo' 5
  have hf1_hi :
      Hypergeometric.generalizedCoeff (altPostulateUpper 7 a) (altPostulateLower 7 c) 1 1 <
        (157099 / 1000000 : ℝ) := by
    rw [generalizedCoeff_altPostulate_seven_one, div_lt_iff₀ (pow_pos hc_pos 5)]
    have hnum_bnd :
        6 * (28444862 / 10 ^ 9 : ℝ) ^ 6 <
          (157099 / 1000000 : ℝ) * (28920129 / 10 ^ 9 : ℝ) ^ 5 := by
      norm_num
    nlinarith
  have hdiff_gt :
      1 / 10 ^ 5 <
        gammaCoeff 7 s 1 -
          Hypergeometric.generalizedCoeff (altPostulateUpper 7 a)
            (altPostulateLower 7 c) 1 1 := by
    linarith
  have hgap :
      1 / 10 ^ 5 <
        |gammaCoeff 7 s 1 -
          Hypergeometric.generalizedCoeff (altPostulateUpper 7 a) (altPostulateLower 7 c) 1 1| :=
    lt_of_lt_of_le hdiff_gt (le_abs_self _)
  rcases hbad with hle | hser
  · linarith
  · have hcoeff :
        gammaCoeff 7 s 1 =
          Hypergeometric.generalizedCoeff (altPostulateUpper 7 a) (altPostulateLower 7 c) 1 1 := by
      simpa using congr_arg (PowerSeries.coeff 1) hser
    rw [hcoeff, sub_self, abs_zero] at hgap
    norm_num at hgap

end NumericFitDisproofs

/-! ### Universal `n = 5` algebraic elimination and two-square positivity refutation -/

section UniversalFiveRefutation

private def minp5 (s : ℝ) : ℝ := 16 * s ^ 3 - 40 * s ^ 2 + 75 * s - 125
private def rC1 (s : ℝ) : ℝ := 1277 * s ^ 2 - 934 * s + 3165
private def rC0_0 (s : ℝ) : ℝ := -9330 * s ^ 2 + 7060 * s - 22975
private def rC0_1 (s : ℝ) : ℝ := 374400 * s ^ 2 - 274000 * s + 928750
private def rC0_2 (s : ℝ) : ℝ := 117600 * s ^ 2 - 91000 * s + 293125
private def rC0_3 (s : ℝ) : ℝ := -684000 * s ^ 2 + 490000 * s - 1693750
private def rC0_4 (s : ℝ) : ℝ := 1427040 * s ^ 2 - 924600 * s + 3432000
private def rC2_0 (s : ℝ) : ℝ := 870 * s ^ 2 - 620 * s + 2075
private def rC2_1 (s : ℝ) : ℝ := -33600 * s ^ 2 + 26000 * s - 83750
private def rC2_2 (s : ℝ) : ℝ := 478800 * s ^ 2 - 343000 * s + 1185625
private def rC2_3 (s : ℝ) : ℝ := 1110000 * s ^ 2 - 800000 * s + 2750000
private def rC2_4 (s : ℝ) : ℝ := -2304720 * s ^ 2 + 1504500 * s - 5554500

private lemma elimination_system {a c s : ℝ} (hs_pos : 0 < s) (hminp : minp5 s = 0)
    (he1 : gammaCoeff 5 s 1 =
      Hypergeometric.generalizedCoeff (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 1)
    (he2 : gammaCoeff 5 s 2 =
      Hypergeometric.generalizedCoeff (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 2)
    (he3 : gammaCoeff 5 s 3 =
      Hypergeometric.generalizedCoeff (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 3) :
    let d : ℝ := 4 * s + 5
    let rC0 := rC0_0 s + rC0_1 s * a + rC0_2 s * a ^ 2 + rC0_3 s * a ^ 3 + rC0_4 s * a ^ 4
    let rC2 := rC2_0 s + rC2_1 s * a + rC2_2 s * a ^ 2 + rC2_3 s * a ^ 3 + rC2_4 s * a ^ 4
    180 * rC1 s * c = rC0 ∧ 165 * rC1 s * c ^ 2 = rC2 ∧
      ((s + 1) * c ^ 3 - 4 * d * a ^ 4 = 0) ∧
      (110 * (s + 1) * (2 * s + 3) * c ^ 2 + 60 * (s + 1) * (2 * s + 3) * c +
        (10 * (s + 1) * (2 * s + 3) + 240 * (2 * s + 3) * d * a ^ 4 -
          d ^ 2 * ((a + 1) * (2 * a + 1) * (3 * a + 1) * (4 * a + 1))) = 0) := by
  intro d rC0 rC2
  obtain ⟨hd_alt, hg1_pos, hg2_pos, hg3_pos⟩ := gammaCoeff_five_pos hs_pos
  obtain ⟨hg1, hg2, hg3⟩ := gammaCoeff_five_values hd_alt
  obtain ⟨hf1, hf2, hf3⟩ := generalizedCoeff_altPostulate_five a c
  have hd_pos : (0 : ℝ) < d := by dsimp [d]; linarith
  have hs1_pos : (0 : ℝ) < s + 1 := by linarith
  have hc3_nz : c ^ 3 ≠ 0 := by
    intro hc0
    rw [he1, hf1, hc0, div_zero] at hg1_pos
    linarith
  have hd2_nz : (c + 1) * (2 * c + 1) * (3 * c + 1) ≠ 0 := by
    intro h0
    rw [he2, hf2, h0, mul_zero, div_zero] at hg2_pos
    linarith
  have hd3_nz : (c + 2) * (2 * c + 2) * (3 * c + 2) ≠ 0 := by
    intro h0
    rw [he3, hf3, h0, mul_zero, div_zero] at hg3_pos
    linarith
  have heq0 : (s + 1) * c ^ 3 - 4 * d * a ^ 4 = 0 := by
    have h := he1
    rw [hg1, hf1] at h
    rw [div_eq_div_iff hd_pos.ne' hc3_nz] at h
    dsimp [d]
    linear_combination h
  have heq1 :
      110 * (s + 1) * (2 * s + 3) * c ^ 2 + 60 * (s + 1) * (2 * s + 3) * c +
        (10 * (s + 1) * (2 * s + 3) + 240 * (2 * s + 3) * d * a ^ 4 -
          d ^ 2 * ((a + 1) * (2 * a + 1) * (3 * a + 1) * (4 * a + 1))) = 0 := by
    have h := he2
    rw [hg2, hf2] at h
    have h2 : 2 * a ^ 4 * ((a + 1) * (2 * a + 1) * (3 * a + 1) * (4 * a + 1)) * d ^ 3 =
        5 * (s + 1) ^ 2 * (2 * s + 3) * c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1)) := by
      rw [div_eq_div_iff (pow_ne_zero 3 hd_pos.ne') (mul_ne_zero hc3_nz hd2_nz)] at h
      dsimp [d]
      linear_combination -h
    have ha4_nz : a ^ 4 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, sub_zero] at heq0
      exact (mul_ne_zero hs1_pos.ne' hc3_nz) heq0
    set N2 : ℝ := (a + 1) * (2 * a + 1) * (3 * a + 1) * (4 * a + 1)
    set eq1 : ℝ :=
      110 * (s + 1) * (2 * s + 3) * c ^ 2 + 60 * (s + 1) * (2 * s + 3) * c +
        (10 * (s + 1) * (2 * s + 3) + 240 * (2 * s + 3) * d * a ^ 4 - d ^ 2 * N2)
    have hid :
        2 * a ^ 4 * d * (s + 1) * eq1 =
          -(s + 1) * (2 * a ^ 4 * N2 * d ^ 3 -
              5 * (s + 1) ^ 2 * (2 * s + 3) * c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1))) -
            5 * (s + 1) * (2 * s + 3) *
              ((s + 1) * ((c + 1) * (2 * c + 1) * (3 * c + 1)) + 24 * d * a ^ 4) *
              ((s + 1) * c ^ 3 - 4 * d * a ^ 4) := by
      dsimp [eq1]
      ring
    have hzero : 2 * a ^ 4 * d * (s + 1) * eq1 = 0 := by
      rw [hid, heq0, mul_zero, sub_zero]
      linear_combination -(s + 1) * h2
    have hfac_nz : 2 * a ^ 4 * d * (s + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha4_nz) hd_pos.ne') hs1_pos.ne'
    exact (mul_eq_zero.mp hzero).resolve_left hfac_nz
  have heq2 :
      66 * (s + 1) * (24 * s ^ 2 + 72 * s + 55) * c ^ 2 +
        72 * (s + 1) * (24 * s ^ 2 + 72 * s + 55) * c +
        (24 * (s + 1) * (24 * s ^ 2 + 72 * s + 55) +
          72 * (24 * s ^ 2 + 72 * s + 55) * d * a ^ 4 -
          d ^ 2 * (2 * s + 3) * ((a + 2) * (2 * a + 2) * (3 * a + 2) * (4 * a + 2))) = 0 := by
    have h := he3
    rw [hg3, hf3] at h
    set N2 : ℝ := (a + 1) * (2 * a + 1) * (3 * a + 1) * (4 * a + 1)
    set N3 : ℝ := (a + 2) * (2 * a + 2) * (3 * a + 2) * (4 * a + 2)
    have hN2_nz : N2 ≠ 0 := by
      intro h0
      rw [hf2, h0, mul_zero, zero_div] at he2
      linarith
    have ha4_nz : a ^ 4 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, sub_zero] at heq0
      exact (mul_ne_zero hs1_pos.ne' hc3_nz) heq0
    have h2s3_nz : 2 * s + 3 ≠ 0 := by linarith
    have hstep :
        c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1)) =
          2 * a ^ 4 * N2 * d ^ 3 / (5 * (s + 1) ^ 2 * (2 * s + 3)) := by
      have he2' := he2
      rw [hg2, hf2] at he2'
      rw [div_eq_div_iff (pow_ne_zero 3 hd_pos.ne') (mul_ne_zero hc3_nz hd2_nz)] at he2'
      dsimp [d] at he2' ⊢
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs1_pos.ne')) h2s3_nz)]
      linear_combination he2'
    have hden_nz :
        3 * c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1)) *
          ((c + 2) * (2 * c + 2) * (3 * c + 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc3_nz) hd2_nz) hd3_nz
    have hid_frac :
        2 * a ^ 4 * N2 * N3 / (3 * c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1)) *
          ((c + 2) * (2 * c + 2) * (3 * c + 2))) *
          (c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1))) *
          (3 * ((c + 2) * (2 * c + 2) * (3 * c + 2))) =
          2 * a ^ 4 * N2 * N3 := by
      rw [mul_assoc, show (c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1))) *
          (3 * ((c + 2) * (2 * c + 2) * (3 * c + 2))) =
          3 * c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1)) *
            ((c + 2) * (2 * c + 2) * (3 * c + 2)) by ring,
        div_mul_cancel₀ _ hden_nz]
    have h_mul := congrArg
      (fun t ↦ t * (c ^ 3 * ((c + 1) * (2 * c + 1) * (3 * c + 1))) *
        (3 * ((c + 2) * (2 * c + 2) * (3 * c + 2)))) h
    have heq_main :
        5 * (s + 1) ^ 3 * (24 * s ^ 2 + 72 * s + 55) / d ^ 5 *
            (2 * a ^ 4 * N2 * d ^ 3 / (5 * (s + 1) ^ 2 * (2 * s + 3))) *
            (3 * ((c + 2) * (2 * c + 2) * (3 * c + 2))) =
          2 * a ^ 4 * N2 * N3 := by
      rw [← hstep]
      dsimp [d] at h_mul ⊢
      exact h_mul.trans hid_frac
    have hlhs :
        5 * (s + 1) ^ 3 * (24 * s ^ 2 + 72 * s + 55) / d ^ 5 *
            (2 * a ^ 4 * N2 * d ^ 3 / (5 * (s + 1) ^ 2 * (2 * s + 3))) *
            (3 * ((c + 2) * (2 * c + 2) * (3 * c + 2))) =
          2 * a ^ 4 * N2 * (3 * (s + 1) * (24 * s ^ 2 + 72 * s + 55) *
            ((c + 2) * (2 * c + 2) * (3 * c + 2))) / (d ^ 2 * (2 * s + 3)) := by
      field_simp [hd_pos.ne', hs1_pos.ne', h2s3_nz]
    rw [hlhs, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hd_pos.ne') h2s3_nz)] at heq_main
    have hclean :
        2 * a ^ 4 * N2 * (3 * (s + 1) * (24 * s ^ 2 + 72 * s + 55) *
            ((c + 2) * (2 * c + 2) * (3 * c + 2))) =
          2 * a ^ 4 * N2 * (d ^ 2 * (2 * s + 3) * N3) := by
      linear_combination heq_main
    have hnz : 2 * a ^ 4 * N2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) ha4_nz) hN2_nz
    have hcancel := mul_left_cancel₀ hnz hclean
    have hratio :
        (s + 1) * (24 * s ^ 2 + 72 * s + 55) * (6 * (c + 1) * (c + 2) * (3 * c + 2)) =
          d ^ 2 * (2 * s + 3) * N3 := by
      linear_combination hcancel
    set eq2 : ℝ :=
      66 * (s + 1) * (24 * s ^ 2 + 72 * s + 55) * c ^ 2 +
        72 * (s + 1) * (24 * s ^ 2 + 72 * s + 55) * c +
        (24 * (s + 1) * (24 * s ^ 2 + 72 * s + 55) +
          72 * (24 * s ^ 2 + 72 * s + 55) * d * a ^ 4 - d ^ 2 * (2 * s + 3) * N3)
    have hid2 :
        (s + 1) * eq2 =
          ((s + 1) * d ^ 2 * (2 * s + 3) * N3 -
            (s + 1) ^ 2 * (24 * s ^ 2 + 72 * s + 55) * (6 * (c + 1) * (c + 2) * (3 * c + 2))) *
              (-1) -
            18 * (s + 1) * (24 * s ^ 2 + 72 * s + 55) * ((s + 1) * c ^ 3 - 4 * d * a ^ 4) := by
      dsimp [eq2]; ring
    have hzero : (s + 1) * eq2 = 0 := by
      rw [hid2, heq0, mul_zero, sub_zero]
      linear_combination (s + 1) * hratio
    exact (mul_eq_zero.mp hzero).resolve_left hs1_pos.ne'
  set k2 : ℝ := 110 * (s + 1) * (2 * s + 3)
  set k1 : ℝ := 60 * (s + 1) * (2 * s + 3)
  set k0 : ℝ :=
    10 * (s + 1) * (2 * s + 3) + 240 * (2 * s + 3) * d * a ^ 4 -
      d ^ 2 * ((a + 1) * (2 * a + 1) * (3 * a + 1) * (4 * a + 1))
  set m2 : ℝ := 66 * (s + 1) * (24 * s ^ 2 + 72 * s + 55)
  set m1 : ℝ := 72 * (s + 1) * (24 * s ^ 2 + 72 * s + 55)
  set m0 : ℝ :=
    24 * (s + 1) * (24 * s ^ 2 + 72 * s + 55) +
      72 * (24 * s ^ 2 + 72 * s + 55) * d * a ^ 4 -
      d ^ 2 * (2 * s + 3) * ((a + 2) * (2 * a + 2) * (3 * a + 2) * (4 * a + 2))
  have helim1 : 3 * (24 * s ^ 2 + 72 * s + 55) * (k2 * c ^ 2 + k1 * c + k0) -
      5 * (2 * s + 3) * (m2 * c ^ 2 + m1 * c + m0) = 0 := by
    rw [heq1, heq2]; ring
  have hc_eq_aux :
      -180 * ((3 * s + 24) * minp5 s + rC1 s) * c +
        ((-22 * s - 176) * minp5 s + rC0_0 s +
          ((880 * s + 7040) * minp5 s + rC0_1 s) * a +
          ((280 * s + 2240) * minp5 s + rC0_2 s) * a ^ 2 +
          ((-1600 * s - 12800) * minp5 s + rC0_3 s) * a ^ 3 +
          ((3072 * s + 25656) * minp5 s + rC0_4 s) * a ^ 4) = 0 := by
    rw [← helim1]
    dsimp only [k2, k1, k0, m2, m1, m0, d, minp5, rC1, rC0_0, rC0_1, rC0_2, rC0_3, rC0_4]
    ring
  have hc_eq : 180 * rC1 s * c = rC0 := by
    rw [hminp] at hc_eq_aux
    linear_combination -hc_eq_aux
  have helim2 : 6 * (24 * s ^ 2 + 72 * s + 55) * (k2 * c ^ 2 + k1 * c + k0) -
      5 * (2 * s + 3) * (m2 * c ^ 2 + m1 * c + m0) = 0 := by
    rw [heq1, heq2]; ring
  have hc2_eq_aux :
      2 * (165 * ((3 * s + 24) * minp5 s + rC1 s) * c ^ 2 -
        (((2 * s + 16) * minp5 s + rC2_0 s) +
          ((-80 * s - 640) * minp5 s + rC2_1 s) * a +
          ((1120 * s + 8960) * minp5 s + rC2_2 s) * a ^ 2 +
          ((2600 * s + 20800) * minp5 s + rC2_3 s) * a ^ 3 +
          ((-4992 * s - 41556) * minp5 s + rC2_4 s) * a ^ 4)) = 0 := by
    rw [← helim2]
    dsimp only [k2, k1, k0, m2, m1, m0, d, minp5, rC1, rC2_0, rC2_1, rC2_2, rC2_3, rC2_4]
    ring
  have hc2_eq : 165 * rC1 s * c ^ 2 = rC2 := by
    rw [hminp] at hc2_eq_aux
    linear_combination hc2_eq_aux / 2
  exact ⟨hc_eq, hc2_eq, heq0, heq1⟩

/-- Universal `n = 5` Note 9 refutation (`CC26_4.tex:1408-1438`): for every positive root `s`
of `altScalePoly 5 s = 0` and all real parameters `a, c : ℝ`, no `(a, c)` matches even the first
three coefficients `γ₁, γ₂, γ₃` of `seriesG0 ℝ 5 s`. -/
theorem erratum_six_n5_no_real_params {s : ℝ} (hs_pos : 0 < s) (hs : altScalePoly 5 s = 0)
    (a c : ℝ) :
    ¬ (gammaCoeff 5 s 1 =
          Hypergeometric.generalizedCoeff (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 1 ∧
        gammaCoeff 5 s 2 =
          Hypergeometric.generalizedCoeff (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 2 ∧
        gammaCoeff 5 s 3 =
          Hypergeometric.generalizedCoeff (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 3) := by
  rintro ⟨he1, he2, he3⟩
  obtain ⟨hminp, hs_lo, hs_hi⟩ := s5_cubic_and_bounds hs_pos hs
  have hminp' : minp5 s = 0 := hminp
  obtain ⟨hc_eq, hc2_eq, heq0, heq1⟩ := elimination_system hs_pos hminp' he1 he2 he3
  exact n5_sos_contradiction hminp' hs_lo hs_hi hc_eq hc2_eq heq0 heq1
end UniversalFiveRefutation

/-! ### Formal power series and analytic non-hypergeometricity at `n = 5` -/

section AnalyticFiveRefutation

/-- Formal power-series refutation of Note 9 (`CC26_4.tex:1408-1438`): `seriesG0 ℝ 5 s` does
not equal the formal `₄F₃(a, 2a, 3a, 4a; c, 2c, 3c; X)` power series for any `a, c : ℝ`. -/
theorem erratum_six_n5_series_ne {s : ℝ} (hs_pos : 0 < s) (hs : altScalePoly 5 s = 0)
    (a c : ℝ) :
    seriesG0 ℝ 5 s ≠
      PowerSeries.mk
        (fun k ↦ Hypergeometric.generalizedCoeff
          (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 k) := by
  intro hser
  apply erratum_six_n5_no_real_params hs_pos hs a c
  refine ⟨?_, ?_, ?_⟩
  · simpa using congr_arg (PowerSeries.coeff 1) hser
  · simpa using congr_arg (PowerSeries.coeff 2) hser
  · simpa using congr_arg (PowerSeries.coeff 3) hser

/-- Open-disc analyticity on `|ξ| < 1 / 2` for the `n = 5` hypergeometric postulate series for
all real parameters `(a, c : ℝ)` (covering both non-resonant and resonant `c`). -/
theorem altPostulate_five_onOpenDisc_half (a c : ℝ) :
    (PowerSeries.mk
      (fun k ↦ Hypergeometric.generalizedCoeff
        (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 k)).OnOpenDisc (1 / 2) := by
  set H : ℝ⟦X⟧ :=
    PowerSeries.mk
      (fun k ↦ Hypergeometric.generalizedCoeff (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 k)
  set Hhalf : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) H
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖PowerSeries.coeff k Hhalf‖) := by
    have hcoeff : ∀ k : ℕ, ‖PowerSeries.coeff k Hhalf‖ =
        ‖Hypergeometric.generalizedCoeff
            (altPostulateUpper 5 (a : ℂ)) (altPostulateLower 5 (c : ℂ)) 1 k *
          (1 / 2 : ℂ) ^ k‖ := by
      intro k
      have hmap :
          ((Hypergeometric.generalizedCoeff
              (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 k : ℝ) : ℂ) =
            Hypergeometric.generalizedCoeff
              (altPostulateUpper 5 (a : ℂ)) (altPostulateLower 5 (c : ℂ)) 1 k := by
        have hm := Hypergeometric.map_generalizedCoeff Complex.ofRealHom
          (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 k
        have hu : Complex.ofRealHom ∘ altPostulateUpper 5 a = altPostulateUpper 5 (a : ℂ) := by
          funext i; simp [altPostulateUpper]
        have hl : Complex.ofRealHom ∘ altPostulateLower 5 c = altPostulateLower 5 (c : ℂ) := by
          funext j; simp [altPostulateLower]
        simpa [hu, hl] using hm
      have hreal : PowerSeries.coeff k Hhalf =
          Hypergeometric.generalizedCoeff (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 k *
            (1 / 2 : ℝ) ^ k := by
        dsimp [Hhalf, H]
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
        ring
      rw [hreal, ← Complex.norm_real]
      push_cast
      rw [hmap]
    by_cases hb : Hypergeometric.NonResonantLower (altPostulateLower 5 (c : ℂ))
    · have hsum : Summable (fun k : ℕ ↦
          Hypergeometric.generalizedCoeff
              (altPostulateUpper 5 (a : ℂ)) (altPostulateLower 5 (c : ℂ)) 1 k *
            (1 / 2 : ℂ) ^ k) :=
        Hypergeometric.summable_generalized_of_norm_lt_one (altPostulateUpper 5 (a : ℂ)) hb
          (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
      have htend := hsum.tendsto_atTop_zero.norm
      rw [norm_zero, Metric.tendsto_atTop] at htend
      obtain ⟨N, hN⟩ := htend 1 zero_lt_one
      refine ⟨1 + ∑ k ∈ Finset.range N, ‖PowerSeries.coeff k Hhalf‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      by_cases hk : k < N
      · have hle :
            ‖PowerSeries.coeff k Hhalf‖ ≤ ∑ m ∈ Finset.range N, ‖PowerSeries.coeff m Hhalf‖ :=
          Finset.single_le_sum (fun m _ ↦ norm_nonneg (PowerSeries.coeff m Hhalf))
            (Finset.mem_range.mpr hk)
        linarith
      · have hlt := hN k (not_lt.mp hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← hcoeff] at hlt
        have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N, ‖PowerSeries.coeff m Hhalf‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith
    · rw [Hypergeometric.nonResonantLower_iff] at hb
      push Not at hb
      obtain ⟨j, m, hm⟩ := hb
      have hzero : ∀ k : ℕ, m < k → PowerSeries.coeff k Hhalf = 0 := by
        intro k hk
        have hpo : (ascPochhammer ℂ k).eval (altPostulateLower 5 (c : ℂ) j) = 0 := by
          have hmul : (ascPochhammer ℂ k).eval (altPostulateLower 5 (c : ℂ) j) =
              ∏ i ∈ Finset.range k, (altPostulateLower 5 (c : ℂ) j + (i : ℂ)) := by
            clear hm hk
            induction k with
            | zero => simp
            | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]
          rw [hmul]
          exact Finset.prod_eq_zero (Finset.mem_range.mpr hk) hm
        have hmap_po :
            (((ascPochhammer ℝ k).eval (altPostulateLower 5 c j) : ℝ) : ℂ) =
              (ascPochhammer ℂ k).eval (altPostulateLower 5 (c : ℂ) j) := by
          have h1 : Complex.ofRealHom ((ascPochhammer ℝ k).eval (altPostulateLower 5 c j)) =
              (ascPochhammer ℂ k).eval (Complex.ofRealHom (altPostulateLower 5 c j)) := by
            rw [← Polynomial.eval_map_apply, ascPochhammer_map]
          have hj :
              Complex.ofRealHom (altPostulateLower 5 c j) = altPostulateLower 5 (c : ℂ) j := by
            simp [altPostulateLower]
          simpa [hj] using h1
        have hpoR : (ascPochhammer ℝ k).eval (altPostulateLower 5 c j) = 0 :=
          Complex.ofReal_eq_zero.mp (hmap_po.trans hpo)
        have hprod0 : ∏ i : Fin 3, (ascPochhammer ℝ k).eval (altPostulateLower 5 c i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) hpoR
        dsimp [Hhalf, H]
        rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Hypergeometric.generalizedCoeff_def,
          hprod0, mul_zero, div_zero, mul_zero]
      refine ⟨∑ k ∈ Finset.range (m + 1), ‖PowerSeries.coeff k Hhalf‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      by_cases hk : k ≤ m
      · exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (PowerSeries.coeff i Hhalf))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      · dsimp only
        rw [hzero k (not_le.mp hk), norm_zero]
        exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hdisc1 : Hhalf.OnOpenDisc 1 := PowerSeries.onOpenDisc_of_bddAbove_norm_coeff hbdd
  have hresc : (PowerSeries.rescale (2 : ℝ) Hhalf).OnOpenDisc (1 / 2) := by
    refine PowerSeries.OnOpenDisc.rescale ?_
    simpa [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using hdisc1
  have hid : PowerSeries.rescale (2 : ℝ) Hhalf = H := by
    ext k
    dsimp [Hhalf]
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ← mul_assoc]
    have hpow : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    rw [hpow, one_mul]
  rwa [hid] at hresc

/-- Analytic and formal refutation of Note 9 (`CC26_4.tex:1408-1438`): for every positive
root `s` of `altScalePoly 5 s = 0` and all real `(a, c : ℝ)`, the `n = 5` series `seriesG0 ℝ 5 s`
is neither formally equal to the `₄F₃(a, 2a, 3a, 4a; c, 2c, 3c; ξ)` series nor equal to its
real or complex `Hypergeometric.generalized` evaluation on any open neighborhood of `0`. -/
theorem erratum_six_n5_not_hypergeometric {s : ℝ} (hs_pos : 0 < s) (hs : altScalePoly 5 s = 0)
    (a c : ℝ) :
    seriesG0 ℝ 5 s ≠
        PowerSeries.mk
          (fun k ↦ Hypergeometric.generalizedCoeff
            (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 k) ∧
      ¬ (∃ r : ℝ, 0 < r ∧ ∀ ξ : ℝ, |ξ| < r →
        (seriesG0 ℝ 5 s).evalAt ξ =
          Hypergeometric.generalized (altPostulateUpper 5 a) (altPostulateLower 5 c) ξ) ∧
      ¬ (∃ r : ℝ, 0 < r ∧ ∀ ξ : ℂ, ‖ξ‖ < r →
        (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ 5 s)).evalAt ξ =
          Hypergeometric.generalized
            (altPostulateUpper 5 (a : ℂ)) (altPostulateLower 5 (c : ℂ)) ξ) := by
  have hne := erratum_six_n5_series_ne hs_pos hs a c
  set H : ℝ⟦X⟧ :=
    PowerSeries.mk
      (fun k ↦ Hypergeometric.generalizedCoeff (altPostulateUpper 5 a) (altPostulateLower 5 c) 1 k)
  have hH_disc : H.OnOpenDisc (1 / 2) := altPostulate_five_onOpenDisc_half a c
  obtain ⟨hd, _, _, _⟩ := gammaCoeff_five_pos hs_pos
  obtain ⟨R, hR, hG_disc, hGC_disc, _, _⟩ := seriesG0_onOpenDisc_and_residual (by decide : 1 ≤ 5) hd
  have heval_H : ∀ x : ℝ, |x| < 1 / 2 →
      H.evalAt x =
        Hypergeometric.generalized (altPostulateUpper 5 a) (altPostulateLower 5 c) x := by
    intro x hx
    have hx' : ‖x‖ < 1 / 2 := by simpa [Real.norm_eq_abs] using hx
    have hs1 := PowerSeries.OnOpenDisc.hasSum_evalAt hH_disc hx'
    have hterm : ∀ k : ℕ,
        PowerSeries.coeff k H • x ^ k =
          Hypergeometric.generalizedCoeff
            (altPostulateUpper 5 a) (altPostulateLower 5 c) x k := by
      intro k
      rw [smul_eq_mul]
      dsimp [H]
      rw [PowerSeries.coeff_mk, ← Hypergeometric.generalizedCoeff_eq_mul_pow]
    simp_rw [hterm] at hs1
    rw [Hypergeometric.generalized_def]
    exact hs1.tsum_eq.symm
  have hno_real :
      ¬ (∃ r : ℝ, 0 < r ∧ ∀ ξ : ℝ, |ξ| < r →
        (seriesG0 ℝ 5 s).evalAt ξ =
          Hypergeometric.generalized (altPostulateUpper 5 a) (altPostulateLower 5 c) ξ) := by
    rintro ⟨r, hr, hfun⟩
    set ρ : ℝ := min r (min R (1 / 2))
    have hρ_pos : 0 < ρ := lt_min hr (lt_min hR (by norm_num))
    have hρ_le_r : ρ ≤ r := min_le_left _ _
    have hρ_le_R : ρ ≤ R := (min_le_right _ _).trans (min_le_left _ _)
    have hρ_le_half : ρ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hdiff_disc : (seriesG0 ℝ 5 s - H).OnOpenDisc ρ :=
      (hG_disc.mono hρ_le_R).sub (hH_disc.mono hρ_le_half)
    have hzero : ∀ x : ℝ, |x| < ρ → (seriesG0 ℝ 5 s - H).evalAt x = 0 := by
      intro x hx
      have hadd :=
        (hG_disc.mono hρ_le_R).evalAt_add ((hH_disc.mono hρ_le_half).smul (-1 : ℝ))
          (by simpa [Real.norm_eq_abs] using hx : ‖x‖ < ρ)
      have hsmul :=
        (hH_disc.mono hρ_le_half).evalAt_smul (-1 : ℝ)
          (by simpa [Real.norm_eq_abs] using hx : ‖x‖ < ρ)
      have hsub_eq : seriesG0 ℝ 5 s - H = seriesG0 ℝ 5 s + (-1 : ℝ) • H := by
        rw [sub_eq_add_neg, neg_one_smul]
      have hx_r : |x| < r := hx.trans_le hρ_le_r
      have hx_half : |x| < 1 / 2 := hx.trans_le hρ_le_half
      rw [hsub_eq, hadd, hsmul, smul_eq_mul, hfun x hx_r, heval_H x hx_half]
      ring
    have hdiff_zero := powerSeries_eq_zero_of_evalAt_eq_zero hρ_pos hdiff_disc hzero
    exact hne (sub_eq_zero.mp hdiff_zero)
  have hno_complex :
      ¬ (∃ r : ℝ, 0 < r ∧ ∀ ξ : ℂ, ‖ξ‖ < r →
        (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ 5 s)).evalAt ξ =
          Hypergeometric.generalized
            (altPostulateUpper 5 (a : ℂ)) (altPostulateLower 5 (c : ℂ)) ξ) := by
    rintro ⟨r, hr, hfun⟩
    apply hno_real
    refine ⟨min r (min R (1 / 2)), lt_min hr (lt_min hR (by norm_num)), fun x hx ↦ ?_⟩
    have hx_r : ‖(x : ℂ)‖ < r := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hx.trans_le (min_le_left _ _)
    have hx_R : |x| < R := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hx_half : |x| < 1 / 2 := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hLHS :
        (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ 5 s)).evalAt (x : ℂ) =
          (((seriesG0 ℝ 5 s).evalAt x : ℝ) : ℂ) := by
      have h1 := PowerSeries.OnOpenDisc.hasSum_evalAt hG_disc
        (by simpa [Real.norm_eq_abs] using hx_R : ‖x‖ < R)
      have h1C :
          HasSum (fun k : ℕ ↦ ((PowerSeries.coeff k (seriesG0 ℝ 5 s) * x ^ k : ℝ) : ℂ))
            (((seriesG0 ℝ 5 s).evalAt x : ℝ) : ℂ) := by
        simpa [Function.comp_def, smul_eq_mul] using
          h1.map Complex.ofRealHom Complex.continuous_ofReal
      have h2 := PowerSeries.OnOpenDisc.hasSum_evalAt hGC_disc
        (by simpa [Complex.norm_real, Real.norm_eq_abs] using hx_R : ‖(x : ℂ)‖ < R)
      have hterm :
          (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.map Complex.ofRealHom (seriesG0 ℝ 5 s)) •
              (x : ℂ) ^ k) =
            fun k : ℕ ↦ ((PowerSeries.coeff k (seriesG0 ℝ 5 s) * x ^ k : ℝ) : ℂ) := by
        ext k
        rw [smul_eq_mul, PowerSeries.coeff_map]
        simp
      rw [hterm] at h2
      exact h2.unique h1C
    have hRHS :
        Hypergeometric.generalized (altPostulateUpper 5 (a : ℂ)) (altPostulateLower 5 (c : ℂ))
            (x : ℂ) =
          ((Hypergeometric.generalized (altPostulateUpper 5 a) (altPostulateLower 5 c) x : ℝ) :
            ℂ) := by
      have hx' : ‖x‖ < 1 / 2 := by simpa [Real.norm_eq_abs] using hx_half
      have hs1 := PowerSeries.OnOpenDisc.hasSum_evalAt hH_disc hx'
      have htermR : ∀ k : ℕ,
          PowerSeries.coeff k H • x ^ k =
            Hypergeometric.generalizedCoeff
              (altPostulateUpper 5 a) (altPostulateLower 5 c) x k := by
        intro k
        rw [smul_eq_mul]
        dsimp [H]
        rw [PowerSeries.coeff_mk, ← Hypergeometric.generalizedCoeff_eq_mul_pow]
      simp_rw [htermR] at hs1
      have hs1C :
          HasSum
            (fun k : ℕ ↦
              ((Hypergeometric.generalizedCoeff
                  (altPostulateUpper 5 a) (altPostulateLower 5 c) x k : ℝ) : ℂ))
            ((Hypergeometric.generalized (altPostulateUpper 5 a) (altPostulateLower 5 c) x : ℝ) :
              ℂ) := by
        rw [← heval_H x hx_half]
        simpa [Function.comp_def] using hs1.map Complex.ofRealHom Complex.continuous_ofReal
      have hmap_term :
          (fun k : ℕ ↦
              ((Hypergeometric.generalizedCoeff
                  (altPostulateUpper 5 a) (altPostulateLower 5 c) x k : ℝ) : ℂ)) =
            fun k : ℕ ↦
              Hypergeometric.generalizedCoeff
                (altPostulateUpper 5 (a : ℂ)) (altPostulateLower 5 (c : ℂ)) (x : ℂ) k := by
        ext k
        have hm := Hypergeometric.map_generalizedCoeff Complex.ofRealHom
          (altPostulateUpper 5 a) (altPostulateLower 5 c) x k
        have hu : Complex.ofRealHom ∘ altPostulateUpper 5 a = altPostulateUpper 5 (a : ℂ) := by
          funext i; simp [altPostulateUpper]
        have hl : Complex.ofRealHom ∘ altPostulateLower 5 c = altPostulateLower 5 (c : ℂ) := by
          funext j; simp [altPostulateLower]
        simpa [hu, hl] using hm
      rw [hmap_term] at hs1C
      rw [Hypergeometric.generalized_def, hs1C.tsum_eq]
    have hC := hfun (x : ℂ) hx_r
    rw [hLHS, hRHS] at hC
    exact Complex.ofReal_injective hC
  exact ⟨hne, hno_real, hno_complex⟩

end AnalyticFiveRefutation

end Papers.arxiv_2606_23750
