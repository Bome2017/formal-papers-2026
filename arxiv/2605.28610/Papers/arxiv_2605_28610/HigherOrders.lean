module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Valtancoli, "On the analytic
   continuation of the Riemann zeta function", arXiv:2605.28610,
   https://arxiv.org/abs/2605.28610. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28610.SeriesIdentity

/-!
# Higher-Order Analytic Continuation Series (`p = 5` through `p = 12`) for `\zeta(s)`

This module formalizes Sections 6, 7, 8, and 9 of Paolo Valtancoli,
*On the analytic continuation of the Riemann zeta function* (`arXiv:2605.28610`),
instantiating the general odd-to-even master series identity from `SeriesIdentity.lean` at the
higher orders `(p = 5, 6)`, `(p = 7, 8)`, `(p = 9, 10)`, and `(p = 11, 12)`.

## Main declarations

* **Section 6 (`p = 5` and `p = 6`)**:
  - `riemannZeta_step_integral_five`, `faulhaberSum_four`, `bernoulliSubPoly_five`
  - `zetaRationalPoly_five`, `zetaSeriesCoeff_five`
  - `riemannZeta_case_five_six_series` (valid on `\mathrm{Re}\, s > -5`, `s \neq 1`)
  - `riemannZeta_two_case_five_series` (explicit `\zeta(2)` series identity)
  - `riemannZeta_neg_four_from_case_six`, `riemannZeta_trivial_zeros_case_six`
* **Section 7 (`p = 7` and `p = 8`)**:
  - `riemannZeta_step_integral_seven`, `faulhaberSum_six`, `bernoulliSubPoly_seven`
  - `zetaRationalPoly_seven`, `zetaSeriesCoeff_seven`
  - `riemannZeta_case_seven_eight_series` (valid on `\mathrm{Re}\, s > -7`, `s \neq 1`)
  - `riemannZeta_neg_six_from_case_eight`, `riemannZeta_trivial_zeros_case_eight`
* **Section 8 (`p = 9` and `p = 10`)**:
  - `riemannZeta_step_integral_nine`, `faulhaberSum_eight`, `bernoulliSubPoly_nine`
  - `zetaRationalPoly_nine`, `zetaSeriesCoeff_nine`
  - `riemannZeta_case_nine_ten_series` (valid on `\mathrm{Re}\, s > -9`, `s \neq 1`)
  - `riemannZeta_neg_eight_from_case_ten`, `riemannZeta_trivial_zeros_case_ten`
* **Section 9 (`p = 11` and `p = 12`)**:
  - `riemannZeta_step_integral_eleven`, `faulhaberSum_ten`, `bernoulliSubPoly_eleven`
  - `zetaRationalPoly_eleven`, `zetaSeriesCoeff_eleven`
  - `riemannZeta_case_eleven_twelve_series` (valid on `\mathrm{Re}\, s > -11`, `s \neq 1`)
  - `riemannZeta_neg_ten_from_case_twelve`, `riemannZeta_trivial_zeros_case_twelve`
  - `riemannZeta_neg_odd_values_case_twelve` (negative odd values `\zeta(-1)` through `\zeta(-9)`)

All trivial zeros and negative odd integer values are derived directly from the corresponding
master series identities via `riemannZeta_neg_nat_of_master_series`, without delegating to
Mathlib's closed-form negative-integer zeta formulas.

## Source correspondence

Corresponds to Sections 6, 7, 8, and 9 (`Riemann.tex`, equations `(6.1)`–`(6.5)`, `(7.1)`–`(7.4)`,
`(8.1)`–`(8.4)`, and `(9.1)`–`(9.4)` of `arXiv:2605.28610`).

## Formalization Notes

Equations `(6.1)`, `(7.1)`, `(8.1)`, and `(9.1)` in `Riemann.tex` state `\mathrm{Re}\, s > -(p-1)`
for the unsubtracted step-function integral sums; here they are formalized on their exact
convergence domain `\mathrm{Re}\, s > 1`, while the subtracted series identities `(6.4)`, `(7.4)`,
`(8.4)`, and `(9.4)` hold on `\mathrm{Re}\, s > -p` (`s \neq 1`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_28610

open scoped Nat BigOperators
open MeasureTheory Set

/-! ### Private algebraic helpers -/

private lemma bernoulli_three_eq : bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), bernoulli'_four]

private lemma bernoulli_five_eq : bernoulli 5 = 0 :=
  bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by omega)

private lemma bernoulli_seven_eq : bernoulli 7 = 0 :=
  bernoulli_eq_zero_of_odd ⟨3, rfl⟩ (by omega)

private lemma bernoulli_nine_eq : bernoulli 9 = 0 :=
  bernoulli_eq_zero_of_odd ⟨4, rfl⟩ (by omega)

private lemma choose_succ_right_rat (n r : ℕ) :
    (n.choose (r + 1) : ℚ) =
      (n.choose r : ℚ) * ((n : ℚ) - (r : ℚ)) / ((r + 1 : ℕ) : ℚ) := by
  have hr1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  by_cases hle : r ≤ n
  · have hnat := Nat.choose_succ_right_eq n r
    have hcast : ((n.choose (r + 1) * (r + 1) : ℕ) : ℚ) = ((n.choose r * (n - r) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle] at hcast
    exact eq_div_of_mul_eq hr1 hcast
  · have hlt1 : n < r + 1 := by omega
    have hlt2 : n < r := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    simp

private lemma choose_cast_eq_desc (n r : ℕ) :
    (n.choose r : ℚ) = (∏ j ∈ Finset.range r, ((n : ℚ) - (j : ℚ))) / (r ! : ℚ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [choose_succ_right_rat, ih, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
    have hrf : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hr1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    field_simp [hrf, hr1]

private lemma gammaPochhammerRatio_two (k : ℕ) : gammaPochhammerRatio 2 k = 1 := by
  rw [gammaPochhammerRatio_def]
  have harg : (2 : ℂ) + (k : ℂ) = (k : ℂ) + 2 := add_comm _ _
  have hgam2 : Complex.Gamma (2 : ℂ) = 1 := by
    have h2 : (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 := by norm_num
    rw [h2, Complex.Gamma_nat_eq_factorial]
    norm_num
  have hgamk : Complex.Gamma ((k : ℂ) + 2) = ((k + 1)! : ℂ) := by
    have hk : (k : ℂ) + 2 = ((k + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [hk, Complex.Gamma_nat_eq_factorial]
  have hne : ((k + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  rw [harg, hgam2, mul_one, hgamk, div_self hne]

private lemma riemannZeta_neg_nat_of_odd_ext {p n : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    (hn : n < p) :
    riemannZeta (-(n : ℂ)) = 1 / (-(n : ℂ) - 1) + zetaRationalPoly p (-(n : ℂ)) := by
  have h := riemannZeta_neg_nat_of_master_series (p := p + 1) (n := n) (by omega)
  rwa [zetaRationalPoly_succ_of_odd hp hodd] at h

private lemma zetaRationalPoly_three (s : ℂ) :
    zetaRationalPoly 3 s = 1 / 2 + s / 12 := by
  rw [zetaRationalPoly_succ (p := 2) (by omega), zetaRationalPoly_succ (p := 1) (by omega),
    zetaRationalPoly_one]
  simp only [Nat.reduceSub, bernoulli_one, bernoulli_two, Nat.factorial_one, Nat.factorial_two,
    ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X, Nat.cast_one,
    Nat.cast_ofNat]
  push_cast
  ring

private lemma ascPochhammer_eval_three (s : ℂ) :
    (ascPochhammer ℂ 3).eval s = s * (s + 1) * (s + 2) := by
  simp only [ascPochhammer_succ_right, ascPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_one]
  ring

private lemma ascPochhammer_eval_five (s : ℂ) :
    (ascPochhammer ℂ 5).eval s = s * (s + 1) * (s + 2) * (s + 3) * (s + 4) := by
  simp only [ascPochhammer_succ_right, ascPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_one]
  ring

private lemma ascPochhammer_eval_seven (s : ℂ) :
    (ascPochhammer ℂ 7).eval s =
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) := by
  simp only [ascPochhammer_succ_right, ascPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_one]
  ring

private lemma ascPochhammer_eval_nine (s : ℂ) :
    (ascPochhammer ℂ 9).eval s =
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) := by
  simp only [ascPochhammer_succ_right, ascPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_one]
  ring

private lemma ascPochhammer_eval_eleven (s : ℂ) :
    (ascPochhammer ℂ 11).eval s =
      s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) *
        (s + 9) * (s + 10) := by
  simp only [ascPochhammer_succ_right, ascPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_one]
  ring

/-! ### Section 6: Case `p = 5` and `p = 6` -/

/-- Order-`5` step-function integral representation of `\zeta(s)` on `\mathrm{Re}\, s > 1`. -/
theorem riemannZeta_step_integral_five {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) / 24 *
        ∑' n : ℕ, ∫ x in Ioi (1 : ℝ),
          (((x - ((n + 1 : ℕ) : ℝ)) ^ 4 *
            heaviside (x - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) / (x : ℂ) ^ (s + 5) := by
  have h := riemannZeta_eq_tsum_integral_step (p := 5) (by omega) hs
  have hf : (((5 - 1)! : ℕ) : ℂ) = 24 := by norm_num [Nat.factorial]
  have hc : ((5 : ℕ) : ℂ) = 5 := by norm_num
  rw [ascPochhammer_eval_five, hf, hc] at h
  exact h

/-- Explicit polynomial formula for the fifth Bernoulli subtraction polynomial `f_5(x)`. -/
theorem bernoulliSubPoly_five (x : ℝ) :
    bernoulliSubPoly 5 x = (1 / 30 : ℝ) * (6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3 - x) := by
  rw [bernoulliSubPoly_eq_sum]
  have hIcc : Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, not_false_eq_true, or_self, Nat.reduceSub,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq, bernoulli_four_eq]
  norm_num [Nat.choose]
  ring

/-- Faulhaber power-sum formula `P_4(n) = \sum_{i=1}^n i^4`. -/
theorem faulhaberSum_four (n : ℕ) :
    faulhaberSum 4 n =
      (1 / 5 : ℝ) * (n : ℝ) ^ 5 + (1 / 2 : ℝ) * (n : ℝ) ^ 4 +
        (1 / 3 : ℝ) * (n : ℝ) ^ 3 - (1 / 30 : ℝ) * (n : ℝ) := by
  have h := bernoulliSubPoly_nat_add_one (p := 5) (by omega) n
  rw [bernoulliSubPoly_five] at h
  simp only [Nat.reduceSub, Nat.cast_add, Nat.cast_one] at h
  rw [← h]
  ring

/-- Explicit rational continuation polynomial `Q_5(s)` for order `p = 5` (and `p = 6`). -/
theorem zetaRationalPoly_five (s : ℂ) :
    zetaRationalPoly 5 s = 1 / 2 + 29 / 360 * s - s ^ 2 / 240 - s ^ 3 / 720 := by
  rw [zetaRationalPoly_succ (p := 4) (by omega),
    zetaRationalPoly_succ_of_odd (p := 3) (by omega) ⟨1, rfl⟩,
    zetaRationalPoly_three, bernoulli_four_eq, ascPochhammer_eval_three]
  norm_num [Nat.factorial]
  ring

/-- Factored closed form of the order-`5` series coefficient `A_{5, k}`. -/
theorem zetaSeriesCoeff_five (k : ℕ) :
    zetaSeriesCoeff 5 k =
      ((k : ℚ) - 2) * ((k : ℚ) - 4) * ((k : ℚ) - 5) * ((k : ℚ) + 9) / 720 := by
  rw [zetaSeriesCoeff_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, bernoulli_three_eq, bernoulli_four_eq, mul_zero, add_zero]
  simp only [choose_cast_eq_desc, Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  push_cast
  ring

/-- Analytic continuation series identity for `\zeta(s)` of order `p = 5`, extended automatically
via `p = 6` to `\mathrm{Re}\, s > -5` (`s \neq 1`). -/
theorem riemannZeta_case_five_six_series {s : ℂ} (hs : -5 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) + 1 / 2 + 29 / 360 * s - s ^ 2 / 240 - s ^ 3 / 720 +
        (1 / 720 : ℂ) * ∑' m : ℕ,
          (((m + 6 : ℕ) : ℂ) - 2) * (((m + 6 : ℕ) : ℂ) - 4) *
            (((m + 6 : ℕ) : ℂ) - 5) * (((m + 6 : ℕ) : ℂ) + 9) *
            gammaPochhammerRatio s (m + 6) *
            (riemannZeta (s + ((m + 6 : ℕ) : ℂ)) - 1) := by
  have h := riemannZeta_master_series_identity_odd_ext (p := 5) (by omega) ⟨2, rfl⟩
    (by simpa using hs) hs1
  rw [zetaRationalPoly_five] at h
  rw [h, ← tsum_mul_left]
  have hlin :
      1 / (s - 1) + (1 / 2 + 29 / 360 * s - s ^ 2 / 240 - s ^ 3 / 720) =
        1 / (s - 1) + 1 / 2 + 29 / 360 * s - s ^ 2 / 240 - s ^ 3 / 720 := by ring
  rw [hlin]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hidx : 5 + 1 + m = m + 6 := by omega
  rw [hidx, zetaSeriesCoeff_five]
  push_cast
  ring

/-- Series evaluation of `\zeta(2)` obtained by specializing the order-`5` identity at `s = 2`. -/
theorem riemannZeta_two_case_five_series :
    riemannZeta 2 =
      49 / 30 + (1 / 720 : ℂ) * ∑' m : ℕ,
        (((m + 6 : ℕ) : ℂ) - 2) * (((m + 6 : ℕ) : ℂ) - 4) *
          (((m + 6 : ℕ) : ℂ) - 5) * (((m + 6 : ℕ) : ℂ) + 9) *
          (riemannZeta (((m + 6 : ℕ) : ℂ) + 2) - 1) := by
  have h := riemannZeta_case_five_six_series (s := 2) (by norm_num) (by norm_num)
  rw [h]
  have hrat :
      (1 : ℂ) / (2 - 1) + 1 / 2 + 29 / 360 * 2 - 2 ^ 2 / 240 - 2 ^ 3 / 720 = 49 / 30 := by
    norm_num
  rw [hrat]
  congr 2
  refine tsum_congr fun m ↦ ?_
  rw [gammaPochhammerRatio_two, mul_one, add_comm (2 : ℂ)]

/-- Direct verification of the trivial zero `\zeta(-4) = 0` from the order-`5`/`6` master series. -/
theorem riemannZeta_neg_four_from_case_six : riemannZeta (-4) = 0 := by
  have h := riemannZeta_neg_nat_of_odd_ext (p := 5) (n := 4) (by omega) ⟨2, rfl⟩ (by omega)
  rw [zetaRationalPoly_five] at h
  norm_num at h
  exact h

/-- Direct verification of the trivial zeros `\zeta(-2) = \zeta(-4) = 0` from the order-`5`/`6`
master series. -/
theorem riemannZeta_trivial_zeros_case_six : riemannZeta (-2) = 0 ∧ riemannZeta (-4) = 0 := by
  refine ⟨?_, riemannZeta_neg_four_from_case_six⟩
  have h := riemannZeta_neg_nat_of_odd_ext (p := 5) (n := 2) (by omega) ⟨2, rfl⟩ (by omega)
  rw [zetaRationalPoly_five] at h
  norm_num at h
  exact h

/-! ### Section 7: Case `p = 7` and `p = 8` -/

/-- Order-`7` step-function integral representation of `\zeta(s)` on `\mathrm{Re}\, s > 1`. -/
theorem riemannZeta_step_integral_seven {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      (s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6)) / (6 ! : ℂ) *
        ∑' n : ℕ, ∫ x in Ioi (1 : ℝ),
          (((x - ((n + 1 : ℕ) : ℝ)) ^ 6 *
            heaviside (x - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) / (x : ℂ) ^ (s + 7) := by
  have h := riemannZeta_eq_tsum_integral_step (p := 7) (by omega) hs
  rw [ascPochhammer_eval_seven] at h
  exact h

/-- Explicit polynomial formula for the seventh Bernoulli subtraction polynomial `f_7(x)`. -/
theorem bernoulliSubPoly_seven (x : ℝ) :
    bernoulliSubPoly 7 x =
      (1 / 7 : ℝ) * x ^ 7 - (1 / 2 : ℝ) * x ^ 6 + (1 / 2 : ℝ) * x ^ 5 -
        (1 / 6 : ℝ) * x ^ 3 + x / 42 := by
  rw [bernoulliSubPoly_eq_sum]
  have hIcc : Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, not_false_eq_true, or_self, Nat.reduceSub,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq, bernoulli_four_eq,
    bernoulli_five_eq, bernoulli_six]
  norm_num [Nat.choose]
  ring

/-- Faulhaber power-sum formula `P_6(n) = \sum_{i=1}^n i^6`. -/
theorem faulhaberSum_six (n : ℕ) :
    faulhaberSum 6 n =
      (1 / 7 : ℝ) * (n : ℝ) ^ 7 + (1 / 2 : ℝ) * (n : ℝ) ^ 6 +
        (1 / 2 : ℝ) * (n : ℝ) ^ 5 - (1 / 6 : ℝ) * (n : ℝ) ^ 3 + (1 / 42 : ℝ) * (n : ℝ) := by
  have h := bernoulliSubPoly_nat_add_one (p := 7) (by omega) n
  rw [bernoulliSubPoly_seven] at h
  simp only [Nat.reduceSub, Nat.cast_add, Nat.cast_one] at h
  rw [← h]
  ring

/-- Explicit rational continuation polynomial `Q_7(s)` for order `p = 7` (and `p = 8`). -/
theorem zetaRationalPoly_seven (s : ℂ) :
    zetaRationalPoly 7 s =
      (15120 + 2460 * s - 76 * s ^ 2 - 7 * s ^ 3 + 10 * s ^ 4 + s ^ 5) / 30240 := by
  rw [zetaRationalPoly_succ (p := 6) (by omega),
    zetaRationalPoly_succ_of_odd (p := 5) (by omega) ⟨2, rfl⟩,
    zetaRationalPoly_five, bernoulli_six, ascPochhammer_eval_five]
  norm_num [Nat.factorial]
  ring

/-- Factored closed form of the order-`7` series coefficient `A_{7, k}`. -/
theorem zetaSeriesCoeff_seven (k : ℕ) :
    zetaSeriesCoeff 7 k =
      -(((k : ℚ) - 2) * ((k : ℚ) - 4) * ((k : ℚ) - 6) * ((k : ℚ) - 7) *
        ((k : ℚ) ^ 2 + 10 * (k : ℚ) + 45)) / ((6 ! : ℚ) * 42) := by
  rw [zetaSeriesCoeff_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, bernoulli_three_eq, bernoulli_four_eq, bernoulli_five_eq,
    bernoulli_six, mul_zero, add_zero]
  simp only [choose_cast_eq_desc, Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  push_cast
  ring

/-- Analytic continuation series identity for `\zeta(s)` of order `p = 7`, extended automatically
via `p = 8` to `\mathrm{Re}\, s > -7` (`s \neq 1`). -/
theorem riemannZeta_case_seven_eight_series {s : ℂ} (hs : -7 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) +
        (15120 + 2460 * s - 76 * s ^ 2 - 7 * s ^ 3 + 10 * s ^ 4 + s ^ 5) / 30240 -
        (1 / ((6 ! : ℂ) * 42)) * ∑' m : ℕ,
          (((m + 8 : ℕ) : ℂ) - 2) * (((m + 8 : ℕ) : ℂ) - 4) *
            (((m + 8 : ℕ) : ℂ) - 6) * (((m + 8 : ℕ) : ℂ) - 7) *
            ((((m + 8 : ℕ) : ℂ)) ^ 2 + 10 * ((m + 8 : ℕ) : ℂ) + 45) *
            gammaPochhammerRatio s (m + 8) *
            (riemannZeta (s + ((m + 8 : ℕ) : ℂ)) - 1) := by
  have h := riemannZeta_master_series_identity_odd_ext (p := 7) (by omega) ⟨3, rfl⟩
    (by simpa using hs) hs1
  rw [zetaRationalPoly_seven] at h
  refine h.trans ?_
  rw [sub_eq_add_neg (a := 1 / (s - 1) + _), ← neg_mul, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hidx : 7 + 1 + m = m + 8 := by omega
  rw [hidx, zetaSeriesCoeff_seven]
  push_cast
  ring

/-- Direct verification of the trivial zero `\zeta(-6) = 0` from the order-`7`/`8` master series. -/
theorem riemannZeta_neg_six_from_case_eight : riemannZeta (-6) = 0 := by
  have h := riemannZeta_neg_nat_of_odd_ext (p := 7) (n := 6) (by omega) ⟨3, rfl⟩ (by omega)
  rw [zetaRationalPoly_seven] at h
  norm_num at h
  exact h

/-- Direct verification of the trivial zeros `\zeta(-2) = \zeta(-4) = \zeta(-6) = 0` from the
order-`7`/`8` master series. -/
theorem riemannZeta_trivial_zeros_case_eight :
    riemannZeta (-2) = 0 ∧ riemannZeta (-4) = 0 ∧ riemannZeta (-6) = 0 := by
  refine ⟨?_, ?_, riemannZeta_neg_six_from_case_eight⟩
  · have h := riemannZeta_neg_nat_of_odd_ext (p := 7) (n := 2) (by omega) ⟨3, rfl⟩ (by omega)
    rw [zetaRationalPoly_seven] at h
    norm_num at h
    exact h
  · have h := riemannZeta_neg_nat_of_odd_ext (p := 7) (n := 4) (by omega) ⟨3, rfl⟩ (by omega)
    rw [zetaRationalPoly_seven] at h
    norm_num at h
    exact h

/-! ### Section 8: Case `p = 9` and `p = 10` -/

/-- Order-`9` step-function integral representation of `\zeta(s)` on `\mathrm{Re}\, s > 1`. -/
theorem riemannZeta_step_integral_nine {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      (s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8)) /
          (8 ! : ℂ) *
        ∑' n : ℕ, ∫ x in Ioi (1 : ℝ),
          (((x - ((n + 1 : ℕ) : ℝ)) ^ 8 *
            heaviside (x - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) / (x : ℂ) ^ (s + 9) := by
  have h := riemannZeta_eq_tsum_integral_step (p := 9) (by omega) hs
  rw [ascPochhammer_eval_nine] at h
  exact h

/-- Explicit polynomial formula for the ninth Bernoulli subtraction polynomial `f_9(x)`. -/
theorem bernoulliSubPoly_nine (x : ℝ) :
    bernoulliSubPoly 9 x =
      (1 / 90 : ℝ) * x *
        (10 * x ^ 8 - 45 * x ^ 7 + 60 * x ^ 6 - 42 * x ^ 4 + 20 * x ^ 2 - 3) := by
  rw [bernoulliSubPoly_eq_sum]
  have hIcc : Finset.Icc (1 : ℕ) 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, not_false_eq_true, or_self, Nat.reduceSub,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq, bernoulli_four_eq,
    bernoulli_five_eq, bernoulli_six, bernoulli_seven_eq, bernoulli_eight]
  norm_num [Nat.choose]
  ring

/-- Faulhaber power-sum formula `P_8(n) = \sum_{i=1}^n i^8`. -/
theorem faulhaberSum_eight (n : ℕ) :
    faulhaberSum 8 n =
      (1 / 9 : ℝ) * (n : ℝ) ^ 9 + (1 / 2 : ℝ) * (n : ℝ) ^ 8 +
        (2 / 3 : ℝ) * (n : ℝ) ^ 7 - (7 / 15 : ℝ) * (n : ℝ) ^ 5 +
        (2 / 9 : ℝ) * (n : ℝ) ^ 3 - (1 / 30 : ℝ) * (n : ℝ) := by
  have h := bernoulliSubPoly_nat_add_one (p := 9) (by omega) n
  rw [bernoulliSubPoly_nine] at h
  simp only [Nat.reduceSub, Nat.cast_add, Nat.cast_one] at h
  rw [← h]
  ring

/-- Explicit rational continuation polynomial `Q_9(s)` for order `p = 9` (and `p = 10`). -/
theorem zetaRationalPoly_nine (s : ℂ) :
    zetaRationalPoly 9 s =
      (604800 + 97680 * s - 4804 * s ^ 2 - 1904 * s ^ 3 - 335 * s ^ 4 -
        135 * s ^ 5 - 21 * s ^ 6 - s ^ 7) / 1209600 := by
  rw [zetaRationalPoly_succ (p := 8) (by omega),
    zetaRationalPoly_succ_of_odd (p := 7) (by omega) ⟨3, rfl⟩,
    zetaRationalPoly_seven, bernoulli_eight, ascPochhammer_eval_seven]
  norm_num [Nat.factorial]
  ring

/-- Factored closed form of the order-`9` series coefficient `A_{9, k}`. -/
theorem zetaSeriesCoeff_nine (k : ℕ) :
    zetaSeriesCoeff 9 k =
      ((k : ℚ) - 2) * ((k : ℚ) - 4) * ((k : ℚ) - 6) * ((k : ℚ) - 8) *
        ((k : ℚ) - 9) * ((k : ℚ) + 5) * ((k : ℚ) ^ 2 + 4 * (k : ℚ) + 35) /
        ((8 ! : ℚ) * 30) := by
  rw [zetaSeriesCoeff_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, bernoulli_three_eq, bernoulli_four_eq, bernoulli_five_eq,
    bernoulli_six, bernoulli_seven_eq, bernoulli_eight, mul_zero, add_zero]
  simp only [choose_cast_eq_desc, Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  push_cast
  ring

/-- Analytic continuation series identity for `\zeta(s)` of order `p = 9`, extended automatically
via `p = 10` to `\mathrm{Re}\, s > -9` (`s \neq 1`). -/
theorem riemannZeta_case_nine_ten_series {s : ℂ} (hs : -9 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) +
        (604800 + 97680 * s - 4804 * s ^ 2 - 1904 * s ^ 3 - 335 * s ^ 4 -
          135 * s ^ 5 - 21 * s ^ 6 - s ^ 7) / 1209600 +
        (1 / ((8 ! : ℂ) * 30)) * ∑' m : ℕ,
          (((m + 10 : ℕ) : ℂ) - 2) * (((m + 10 : ℕ) : ℂ) - 4) *
            (((m + 10 : ℕ) : ℂ) - 6) * (((m + 10 : ℕ) : ℂ) - 8) *
            (((m + 10 : ℕ) : ℂ) - 9) * (((m + 10 : ℕ) : ℂ) + 5) *
            ((((m + 10 : ℕ) : ℂ)) ^ 2 + 4 * ((m + 10 : ℕ) : ℂ) + 35) *
            gammaPochhammerRatio s (m + 10) *
            (riemannZeta (s + ((m + 10 : ℕ) : ℂ)) - 1) := by
  have h := riemannZeta_master_series_identity_odd_ext (p := 9) (by omega) ⟨4, rfl⟩
    (by simpa using hs) hs1
  rw [zetaRationalPoly_nine] at h
  rw [h, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hidx : 9 + 1 + m = m + 10 := by omega
  rw [hidx, zetaSeriesCoeff_nine]
  push_cast
  ring

/-- Direct verification of the trivial zero `\zeta(-8) = 0` from the order-`9`/`10` master
series. -/
theorem riemannZeta_neg_eight_from_case_ten : riemannZeta (-8) = 0 := by
  have h := riemannZeta_neg_nat_of_odd_ext (p := 9) (n := 8) (by omega) ⟨4, rfl⟩ (by omega)
  rw [zetaRationalPoly_nine] at h
  norm_num at h
  exact h

/-- Direct verification of the trivial zeros `\zeta(-2) = \zeta(-4) = \zeta(-6) = \zeta(-8) = 0`
from the order-`9`/`10` master series. -/
theorem riemannZeta_trivial_zeros_case_ten :
    riemannZeta (-2) = 0 ∧ riemannZeta (-4) = 0 ∧ riemannZeta (-6) = 0 ∧
      riemannZeta (-8) = 0 := by
  refine ⟨?_, ?_, ?_, riemannZeta_neg_eight_from_case_ten⟩
  · have h := riemannZeta_neg_nat_of_odd_ext (p := 9) (n := 2) (by omega) ⟨4, rfl⟩ (by omega)
    rw [zetaRationalPoly_nine] at h
    norm_num at h
    exact h
  · have h := riemannZeta_neg_nat_of_odd_ext (p := 9) (n := 4) (by omega) ⟨4, rfl⟩ (by omega)
    rw [zetaRationalPoly_nine] at h
    norm_num at h
    exact h
  · have h := riemannZeta_neg_nat_of_odd_ext (p := 9) (n := 6) (by omega) ⟨4, rfl⟩ (by omega)
    rw [zetaRationalPoly_nine] at h
    norm_num at h
    exact h

/-! ### Section 9: Case `p = 11` and `p = 12` -/

/-- Order-`11` step-function integral representation of `\zeta(s)` on `\mathrm{Re}\, s > 1`. -/
theorem riemannZeta_step_integral_eleven {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      (s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) * (s + 7) * (s + 8) *
          (s + 9) * (s + 10)) / (10 ! : ℂ) *
        ∑' n : ℕ, ∫ x in Ioi (1 : ℝ),
          (((x - ((n + 1 : ℕ) : ℝ)) ^ 10 *
            heaviside (x - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) / (x : ℂ) ^ (s + 11) := by
  have h := riemannZeta_eq_tsum_integral_step (p := 11) (by omega) hs
  rw [ascPochhammer_eval_eleven] at h
  exact h

/-- Explicit polynomial formula for the eleventh Bernoulli subtraction polynomial `f_{11}(x)`. -/
theorem bernoulliSubPoly_eleven (x : ℝ) :
    bernoulliSubPoly 11 x =
      (1 / 66 : ℝ) * x *
        (6 * x ^ 10 - 33 * x ^ 9 + 55 * x ^ 8 - 66 * x ^ 6 + 66 * x ^ 4 - 33 * x ^ 2 + 5) := by
  rw [bernoulliSubPoly_eq_sum]
  have hIcc : Finset.Icc (1 : ℕ) 11 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, not_false_eq_true, or_self, Nat.reduceSub,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq, bernoulli_four_eq,
    bernoulli_five_eq, bernoulli_six, bernoulli_seven_eq, bernoulli_eight, bernoulli_nine_eq,
    bernoulli_ten]
  norm_num [Nat.choose]
  ring

/-- Faulhaber power-sum formula `P_{10}(n) = \sum_{i=1}^n i^{10}`. -/
theorem faulhaberSum_ten (n : ℕ) :
    faulhaberSum 10 n =
      (1 / 11 : ℝ) * (n : ℝ) ^ 11 + (1 / 2 : ℝ) * (n : ℝ) ^ 10 +
        (5 / 6 : ℝ) * (n : ℝ) ^ 9 - (n : ℝ) ^ 7 + (n : ℝ) ^ 5 -
        (1 / 2 : ℝ) * (n : ℝ) ^ 3 + (5 / 66 : ℝ) * (n : ℝ) := by
  have h := bernoulliSubPoly_nat_add_one (p := 11) (by omega) n
  rw [bernoulliSubPoly_eleven] at h
  simp only [Nat.reduceSub, Nat.cast_add, Nat.cast_one] at h
  rw [← h]
  ring

/-- Explicit rational continuation polynomial `Q_{11}(s)` for order `p = 11` (and `p = 12`). -/
theorem zetaRationalPoly_eleven (s : ℂ) :
    zetaRationalPoly 11 s =
      (119750400 + 19542240 * s - 403272 * s ^ 2 + 213628 * s ^ 3 + 270090 * s ^ 4 +
        85515 * s ^ 5 + 18522 * s ^ 6 + 2532 * s ^ 7 + 180 * s ^ 8 + 5 * s ^ 9) / 239500800 := by
  rw [zetaRationalPoly_succ (p := 10) (by omega),
    zetaRationalPoly_succ_of_odd (p := 9) (by omega) ⟨4, rfl⟩,
    zetaRationalPoly_nine, bernoulli_ten, ascPochhammer_eval_nine]
  norm_num [Nat.factorial]
  ring

/-- Factored closed form of the order-`11` series coefficient `A_{11, k}`. -/
theorem zetaSeriesCoeff_eleven (k : ℕ) :
    zetaSeriesCoeff 11 k =
      -(((k : ℚ) - 2) * ((k : ℚ) - 4) * ((k : ℚ) - 6) * ((k : ℚ) - 8) *
        ((k : ℚ) - 10) * ((k : ℚ) - 11) *
        (5 * (k : ℚ) ^ 4 + 30 * (k : ℚ) ^ 3 + 232 * (k : ℚ) ^ 2 +
          1122 * (k : ℚ) + 2835)) / ((10 ! : ℚ) * 66) := by
  rw [zetaSeriesCoeff_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, bernoulli_three_eq, bernoulli_four_eq, bernoulli_five_eq,
    bernoulli_six, bernoulli_seven_eq, bernoulli_eight, bernoulli_nine_eq, bernoulli_ten,
    mul_zero, add_zero]
  simp only [choose_cast_eq_desc, Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  push_cast
  ring

/-- Analytic continuation series identity for `\zeta(s)` of order `p = 11`, extended automatically
via `p = 12` to `\mathrm{Re}\, s > -11` (`s \neq 1`). -/
theorem riemannZeta_case_eleven_twelve_series {s : ℂ} (hs : -11 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) +
        (119750400 + 19542240 * s - 403272 * s ^ 2 + 213628 * s ^ 3 + 270090 * s ^ 4 +
          85515 * s ^ 5 + 18522 * s ^ 6 + 2532 * s ^ 7 + 180 * s ^ 8 + 5 * s ^ 9) / 239500800 -
        (1 / ((10 ! : ℂ) * 66)) * ∑' m : ℕ,
          (((m + 12 : ℕ) : ℂ) - 2) * (((m + 12 : ℕ) : ℂ) - 4) *
            (((m + 12 : ℕ) : ℂ) - 6) * (((m + 12 : ℕ) : ℂ) - 8) *
            (((m + 12 : ℕ) : ℂ) - 10) * (((m + 12 : ℕ) : ℂ) - 11) *
            (5 * (((m + 12 : ℕ) : ℂ)) ^ 4 + 30 * (((m + 12 : ℕ) : ℂ)) ^ 3 +
              232 * (((m + 12 : ℕ) : ℂ)) ^ 2 + 1122 * ((m + 12 : ℕ) : ℂ) + 2835) *
            gammaPochhammerRatio s (m + 12) *
            (riemannZeta (s + ((m + 12 : ℕ) : ℂ)) - 1) := by
  have h := riemannZeta_master_series_identity_odd_ext (p := 11) (by omega) ⟨5, rfl⟩
    (by simpa using hs) hs1
  rw [zetaRationalPoly_eleven] at h
  refine h.trans ?_
  rw [sub_eq_add_neg (a := 1 / (s - 1) + _), ← neg_mul, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hidx : 11 + 1 + m = m + 12 := by omega
  rw [hidx, zetaSeriesCoeff_eleven]
  push_cast
  ring

/-- Direct verification of the trivial zero `\zeta(-10) = 0` from the order-`11`/`12` master
series. -/
theorem riemannZeta_neg_ten_from_case_twelve : riemannZeta (-10) = 0 := by
  have h := riemannZeta_neg_nat_of_odd_ext (p := 11) (n := 10) (by omega) ⟨5, rfl⟩ (by omega)
  rw [zetaRationalPoly_eleven] at h
  norm_num at h
  exact h

/-- Direct verification of the trivial zeros `\zeta(-2) = \dots = \zeta(-10) = 0` from the
order-`11`/`12` master series. -/
theorem riemannZeta_trivial_zeros_case_twelve :
    riemannZeta (-2) = 0 ∧ riemannZeta (-4) = 0 ∧ riemannZeta (-6) = 0 ∧
      riemannZeta (-8) = 0 ∧ riemannZeta (-10) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, riemannZeta_neg_ten_from_case_twelve⟩
  · have h := riemannZeta_neg_nat_of_odd_ext (p := 11) (n := 2) (by omega) ⟨5, rfl⟩ (by omega)
    rw [zetaRationalPoly_eleven] at h
    norm_num at h
    exact h
  · have h := riemannZeta_neg_nat_of_odd_ext (p := 11) (n := 4) (by omega) ⟨5, rfl⟩ (by omega)
    rw [zetaRationalPoly_eleven] at h
    norm_num at h
    exact h
  · have h := riemannZeta_neg_nat_of_odd_ext (p := 11) (n := 6) (by omega) ⟨5, rfl⟩ (by omega)
    rw [zetaRationalPoly_eleven] at h
    norm_num at h
    exact h
  · have h := riemannZeta_neg_nat_of_odd_ext (p := 11) (n := 8) (by omega) ⟨5, rfl⟩ (by omega)
    rw [zetaRationalPoly_eleven] at h
    norm_num at h
    exact h

/-- Direct verification of the negative odd integer values `\zeta(-1) = -1/12`,
`\zeta(-3) = 1/120`, `\zeta(-5) = -1/252`, `\zeta(-7) = 1/240`, and `\zeta(-9) = -1/132` from the
order-`11`/`12` master series. -/
theorem riemannZeta_neg_odd_values_case_twelve :
    riemannZeta (-1) = -(1 / 12 : ℂ) ∧
      riemannZeta (-3) = (1 / 120 : ℂ) ∧
      riemannZeta (-5) = -(1 / 252 : ℂ) ∧
      riemannZeta (-7) = (1 / 240 : ℂ) ∧
      riemannZeta (-9) = -(1 / 132 : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := riemannZeta_neg_nat_of_odd_ext (p := 11) (n := 1) (by omega) ⟨5, rfl⟩ (by omega)
    rw [zetaRationalPoly_eleven] at h
    norm_num at h
    exact h
  · have h := riemannZeta_neg_nat_of_odd_ext (p := 11) (n := 3) (by omega) ⟨5, rfl⟩ (by omega)
    rw [zetaRationalPoly_eleven] at h
    norm_num at h
    exact h
  · have h := riemannZeta_neg_nat_of_odd_ext (p := 11) (n := 5) (by omega) ⟨5, rfl⟩ (by omega)
    rw [zetaRationalPoly_eleven] at h
    norm_num at h
    exact h
  · have h := riemannZeta_neg_nat_of_odd_ext (p := 11) (n := 7) (by omega) ⟨5, rfl⟩ (by omega)
    rw [zetaRationalPoly_eleven] at h
    norm_num at h
    exact h
  · have h := riemannZeta_neg_nat_of_odd_ext (p := 11) (n := 9) (by omega) ⟨5, rfl⟩ (by omega)
    rw [zetaRationalPoly_eleven] at h
    norm_num at h
    exact h

end Papers.arxiv_2605_28610
