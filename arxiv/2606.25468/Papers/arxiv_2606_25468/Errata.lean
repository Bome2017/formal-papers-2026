module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geno Nikolov, "An inequality for Jacobi
   polynomials: a complement to Finite Increment Theorem", arXiv:2606.25468,
   https://arxiv.org/abs/2606.25468. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25468.ChebyshevFIT

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII

/-!
# Counterexamples and Repaired Theorems for Source Discrepancies

Formalizes compiling counterexamples and sharp repaired statements for the confirmed compiled-TeX
discrepancies in Geno Nikolov, *An inequality for Jacobi polynomials: a complement to Finite
Increment Theorem* (`arXiv:2606.25468`,
`Complement-to-FIT-Jacobi.tex`):

1. **Line 240 (sign omission in `\mathcal{L}'(x)`)**:
   Line 240 displays `\mathcal{L}'(x) = (1 - x) y'''(x)` omitting the leading minus sign.
   At `n = 5` and `x = 1 / 4 ∈ (0, cos (2π / 5))`, `(1 - 1 / 4) * T_5'''(1 / 4) < 0` while
   `deriv (chebyshevFitResidual 5) (1 / 4) > 0` (`erratum_line240_counterexample`). The repaired
   identity `deriv (chebyshevFitResidual n) x = -(1 - x) * T_n'''(x)` holds for all `n` and `x`
   (`erratum_line240_repaired`), leaving interior critical points unaffected
   (`erratum_line240_critical_iff`).
2. **Line 282 (omitted `n^2` numerator factor and unmatched parenthesis)**:
   Line 282 writes `n^2 [1 - (n^2 - 1 - (n^2 - 4)t) / (n^2 - 1 - (n^2 + 2)t^2)] =`
   `t [n^2 - 4 - (n^2 + 2)t)] / (n^2 - 1 - (n^2 + 2)t^2)`, dropping `n^2` in the numerator on
   the right-hand side (besides an extra closing parenthesis). This fails at `n = 5, t = 1 / 4`
   (`erratum_line282_counterexample`) and also at an actual root of `T_7'''` in `(0, cos (2π / 7))`
   (`erratum_line282_exists_crit_counterexample`). Restoring the `n^2` factor gives the exact
   identity (`erratum_line282_repaired`) and strict positivity (`erratum_line282_repaired_pos`).
3. **Line 312 (extraneous `\ge 0` on `(1 - x) W_n'(x)`)**:
   Line 312 appends `\ge 0` to `(1 - x) W_n'(x)`, which fails at `n = 3, x = 0` in `[0, 1]`
   (`erratum_line312_counterexample`), whereas `\eqref{e2.9}` holds for all `n : ℕ` and `x ∈ [0, 1]`
   (`erratum_line312_repaired`) with equality for `2 ≤ n` iff `x = 1`
   (`erratum_line312_repaired_eq_iff`).
4. **Line 432 (equality locus in `\eqref{e2.10}`)**:
   The proof of Corollary 1.1 states on line 432 that equality in `\eqref{e2.10}` occurs only for
   `θ = π / 2` (corresponding to `x = 0`), whereas at `θ = π / 2` the expression equals `4` for
   `n = 2` and is `≥ 4 > 0` for every `n ≥ 2` (`erratum_line432_counterexample`). Via the algebraic
   bridge `W_fitResidual_eq_U_comb`, the continuous polynomial formulation is nonnegative on
   `[0, π / 2]` and vanishes iff `θ = 0` (`erratum_line432_repaired`), matching Corollary 1.1, and
   the literal trigonometric quotient is strictly positive on `(0, π / 2]`
   (`erratum_line432_repaired_trig`).

## Main declarations

* Line 240: `erratum_line240_counterexample`, `erratum_line240_repaired`,
  `erratum_line240_critical_iff`.
* Line 282: `erratum_line282_counterexample`, `erratum_line282_exists_crit_counterexample`,
  `erratum_line282_repaired`, `erratum_line282_repaired_pos`.
* Line 312: `erratum_line312_counterexample`, `erratum_line312_repaired`,
  `erratum_line312_repaired_eq_iff`.
* Line 432: `W_fitResidual_eq_U_comb`, `erratum_line432_counterexample`, `erratum_line432_repaired`,
  `erratum_line432_repaired_trig`.

## Source correspondence

* `Complement-to-FIT-Jacobi.tex`:
  - Line 240 (Section 2.1, `\mathcal{L}'(x)`): `erratum_line240_counterexample`,
    `erratum_line240_repaired`, `erratum_line240_critical_iff`.
  - Line 282 (Section 2.1, critical-point lower bound): `erratum_line282_counterexample`,
    `erratum_line282_exists_crit_counterexample`, `erratum_line282_repaired`,
    `erratum_line282_repaired_pos`.
  - Line 312 (Section 2.2, `\eqref{e2.9}` chain): `erratum_line312_counterexample`,
    `erratum_line312_repaired`, `erratum_line312_repaired_eq_iff`.
  - Line 432 (Section 2.3, proof of `\label{c1.1}` / `\eqref{e2.10}`):
    `W_fitResidual_eq_U_comb`, `erratum_line432_counterexample`, `erratum_line432_repaired`,
    `erratum_line432_repaired_trig`.

## Formalization Notes

* Compiled-TeX errata formalization for `arXiv:2606.25468` (lines 240, 282, 312, and 432).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_25468

open Polynomial Polynomial.Chebyshev

/-! ### Section 1: Low-Degree Chebyshev Expansions and Trigonometric Helpers -/

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h := Real.cos_two_mul (Real.pi / 5)
  rw [show 2 * (Real.pi / 5) = 2 * Real.pi / 5 by ring, Real.cos_pi_div_five] at h
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linarith [h, hsq, show (2 : ℝ) * ((1 + Real.sqrt 5) / 4) ^ 2 - 1 =
    (Real.sqrt 5 ^ 2 + 2 * Real.sqrt 5 + 1) / 8 - 1 by ring]

private lemma one_fourth_mem_Ioo_zero_cos_two_pi_div_five :
    (1 / 4 : ℝ) ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / 5)) := by
  refine ⟨by norm_num, ?_⟩
  rw [cos_two_pi_div_five]
  have h2 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private lemma T_five_eq :
    T ℝ 5 = 16 * X ^ 5 - 20 * X ^ 3 + 5 * X := by
  have h3 : T ℝ 3 = 4 * X ^ 3 - 3 * X := by
    have h := T_add_two ℝ 1
    rw [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl, T_two, T_one] at h
    linear_combination h
  have h4 : T ℝ 4 = 8 * X ^ 4 - 8 * X ^ 2 + 1 := by
    have h := T_add_two ℝ 2
    rw [show (2 : ℤ) + 2 = 4 by rfl, show (2 : ℤ) + 1 = 3 by rfl, h3, T_two] at h
    linear_combination h
  have h5 := T_add_two ℝ 3
  rw [show (3 : ℤ) + 2 = 5 by rfl, show (3 : ℤ) + 1 = 4 by rfl, h4, h3] at h5
  linear_combination h5

private lemma T_five_deriv_three_eval (x : ℝ) :
    (T ℝ 5).derivative.derivative.derivative.eval x = 960 * x ^ 2 - 120 := by
  rw [T_five_eq]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_ofNat, zero_mul, zero_add,
    derivative_X_pow, derivative_X, mul_one, derivative_C, derivative_zero, Nat.cast_ofNat,
    eval_add, eval_sub, eval_mul, eval_C, eval_ofNat, eval_pow, eval_X, eval_zero]
  ring

private lemma T_seven_deriv_three_eval (x : ℝ) :
    (T ℝ 7).derivative.derivative.derivative.eval x = 13440 * x ^ 4 - 6720 * x ^ 2 + 336 := by
  have h4 : T ℝ 4 = 8 * X ^ 4 - 8 * X ^ 2 + 1 := by
    have h3 : T ℝ 3 = 4 * X ^ 3 - 3 * X := by
      have h := T_add_two ℝ 1
      rw [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl, T_two, T_one] at h
      linear_combination h
    have h := T_add_two ℝ 2
    rw [show (2 : ℤ) + 2 = 4 by rfl, show (2 : ℤ) + 1 = 3 by rfl, h3, T_two] at h
    linear_combination h
  have h6 : T ℝ 6 = 32 * X ^ 6 - 48 * X ^ 4 + 18 * X ^ 2 - 1 := by
    have h := T_add_two ℝ 4
    rw [show (4 : ℤ) + 2 = 6 by rfl, show (4 : ℤ) + 1 = 5 by rfl, T_five_eq, h4] at h
    linear_combination h
  have h7 : T ℝ 7 = 64 * X ^ 7 - 112 * X ^ 5 + 56 * X ^ 3 - 7 * X := by
    have h := T_add_two ℝ 5
    rw [show (5 : ℤ) + 2 = 7 by rfl, show (5 : ℤ) + 1 = 6 by rfl, h6, T_five_eq] at h
    linear_combination h
  rw [h7]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_ofNat, zero_mul, zero_add,
    derivative_X_pow, derivative_X, mul_one, derivative_C, derivative_zero, Nat.cast_ofNat,
    eval_sub, eval_add, eval_mul, eval_C, eval_ofNat, eval_pow, eval_X, eval_zero]
  ring

/-! ### Section 2: Line 240 — Sign Omission in `\mathcal{L}'(x)` -/

/-- Counterexample showing that `deriv (chebyshevFitResidual 5) (1 / 4) > 0` while
`(1 - 1 / 4) * T_5'''(1 / 4) < 0` at `x = 1 / 4 ∈ (0, cos (2π / 5))`, disproving the unsigned
positive formula `(1 - x) * T_n'''(x)`. -/
theorem erratum_line240_counterexample :
    (1 / 4 : ℝ) ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / 5)) ∧
      (1 - (1 / 4 : ℝ)) * (T ℝ 5).derivative.derivative.derivative.eval (1 / 4) < 0 ∧
      0 < deriv (chebyshevFitResidual 5) (1 / 4) ∧
      deriv (chebyshevFitResidual 5) (1 / 4) ≠
        (1 - (1 / 4 : ℝ)) * (T ℝ 5).derivative.derivative.derivative.eval (1 / 4) := by
  have ht3 : (T ℝ 5).derivative.derivative.derivative.eval (1 / 4) = -60 := by
    rw [T_five_deriv_three_eval]; norm_num
  have hderiv : deriv (chebyshevFitResidual 5) (1 / 4) =
      -(1 - (1 / 4 : ℝ)) * (T ℝ 5).derivative.derivative.derivative.eval (1 / 4) :=
    (hasDerivAt_chebyshevFitResidual 5 (1 / 4)).deriv
  refine ⟨one_fourth_mem_Ioo_zero_cos_two_pi_div_five, ?_, ?_, ?_⟩
  · rw [ht3]; norm_num
  · rw [hderiv, ht3]; norm_num
  · rw [hderiv, ht3]; norm_num

/-- Repaired derivative identity for `chebyshevFitResidual n`: for all `n : ℕ` and `x : ℝ`,
`deriv (chebyshevFitResidual n) x = -(1 - x) * T_n'''(x)`. -/
theorem erratum_line240_repaired (n : ℕ) (x : ℝ) :
    deriv (chebyshevFitResidual n) x =
      -(1 - x) * (T ℝ n).derivative.derivative.derivative.eval x :=
  (hasDerivAt_chebyshevFitResidual n x).deriv

/-- For `x ≠ 1`, the critical points of `chebyshevFitResidual n` coincide with the roots of
`T_n'''`, leaving critical-point localization unaffected by the missing minus sign. -/
theorem erratum_line240_critical_iff (n : ℕ) {x : ℝ} (hx : x ≠ 1) :
    deriv (chebyshevFitResidual n) x = 0 ↔
      (T ℝ n).derivative.derivative.derivative.eval x = 0 := by
  rw [erratum_line240_repaired, mul_eq_zero, neg_eq_zero, sub_eq_zero]
  exact or_iff_right hx.symm

/-! ### Section 3: Line 282 — Omitted `n^2` Factor in the Rightmost Fraction -/

/-- Counterexample showing that at `n = 5` and `t = 1 / 4 ∈ (0, cos (2π / 5))`, the critical-point
expression `n^2 * (1 - ...)` differs from the fraction omitting the `n^2` numerator factor. -/
theorem erratum_line282_counterexample :
    (1 / 4 : ℝ) ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / 5)) ∧
      (5 : ℝ) ^ 2 * (1 - ((5 : ℝ) ^ 2 - 1 - ((5 : ℝ) ^ 2 - 4) * (1 / 4)) /
          ((5 : ℝ) ^ 2 - 1 - ((5 : ℝ) ^ 2 + 2) * (1 / 4) ^ 2)) ≠
        ((1 / 4 : ℝ) * ((5 : ℝ) ^ 2 - 4 - ((5 : ℝ) ^ 2 + 2) * (1 / 4))) /
          ((5 : ℝ) ^ 2 - 1 - ((5 : ℝ) ^ 2 + 2) * (1 / 4) ^ 2) := by
  refine ⟨one_fourth_mem_Ioo_zero_cos_two_pi_div_five, ?_⟩
  norm_num

/-- Repaired algebraic identity for the critical-point lower bound: for `5 ≤ n` and
`t ∈ (0, cos (2π / n))`, including the `n^2` numerator factor yields an exact equality. -/
theorem erratum_line282_repaired {n : ℕ} (hn : 5 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / (n : ℝ)))) :
    (n : ℝ) ^ 2 * (1 - ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 - 4) * t) /
        ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2)) =
      (n : ℝ) ^ 2 * t * ((n : ℝ) ^ 2 - 4 - ((n : ℝ) ^ 2 + 2) * t) /
        ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2) := by
  have hD : (n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2 ≠ 0 :=
    (chebyshevFitResidual_crit_denom_pos hn ht).ne'
  rw [one_sub_div hD, mul_div_assoc']
  congr 1
  ring

/-- Strict positivity of the repaired critical-point lower-bound fraction for `5 ≤ n` and
`t ∈ (0, cos (2π / n))`. -/
theorem erratum_line282_repaired_pos {n : ℕ} (hn : 5 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / (n : ℝ)))) :
    0 < (n : ℝ) ^ 2 * t * ((n : ℝ) ^ 2 - 4 - ((n : ℝ) ^ 2 + 2) * t) /
      ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD := chebyshevFitResidual_crit_denom_pos hn ht
  have ht_lt : t < 1 - 8 / (n : ℝ) ^ 2 :=
    ht.2.trans (cos_two_pi_div_lt_one_sub_eight_div_sq (by omega))
  have hdiv : (1 - 8 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 + 2) =
      (n : ℝ) ^ 2 - 6 - 16 / (n : ℝ) ^ 2 := by
    field_simp [hn_pos.ne']; ring
  have hnum : 0 < (n : ℝ) ^ 2 - 4 - ((n : ℝ) ^ 2 + 2) * t := by
    have hmul : t * ((n : ℝ) ^ 2 + 2) < (1 - 8 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 + 2) :=
      mul_lt_mul_of_pos_right ht_lt (by positivity)
    rw [hdiv] at hmul
    nlinarith [show (0 : ℝ) < 16 / (n : ℝ) ^ 2 by positivity]
  have hpos_t : 0 < t := ht.1
  positivity

/-- Sharp non-vacuity counterexample at an actual zero of `T_7'''`: there exists
`t ∈ (0, cos (2π / 7))` with `T_7'''(t) = 0` where `7^2 * (1 - ...)` differs from the fraction
omitting the `7^2` numerator factor. -/
theorem erratum_line282_exists_crit_counterexample :
    ∃ t ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / 7)),
      (T ℝ 7).derivative.derivative.derivative.eval t = 0 ∧
      (7 : ℝ) ^ 2 * (1 - ((7 : ℝ) ^ 2 - 1 - ((7 : ℝ) ^ 2 - 4) * t) /
          ((7 : ℝ) ^ 2 - 1 - ((7 : ℝ) ^ 2 + 2) * t ^ 2)) ≠
        t * ((7 : ℝ) ^ 2 - 4 - ((7 : ℝ) ^ 2 + 2) * t) /
          ((7 : ℝ) ^ 2 - 1 - ((7 : ℝ) ^ 2 + 2) * t ^ 2) := by
  let p := (T ℝ 7).derivative.derivative.derivative
  have hp0 : 0 < p.eval 0 := by
    dsimp only [p]; rw [T_seven_deriv_three_eval]; norm_num
  have hp_half : p.eval (1 / 2) < 0 := by
    dsimp only [p]; rw [T_seven_deriv_three_eval]; norm_num
  have hcos : (1 / 2 : ℝ) < Real.cos (2 * Real.pi / 7) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hivt := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (p.continuous.continuousOn) ⟨hp_half, hp0⟩
  obtain ⟨t, ht_half, ht_root⟩ := hivt
  have ht : t ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / 7)) := ⟨ht_half.1, ht_half.2.trans hcos⟩
  refine ⟨t, ht, ht_root, ?_⟩
  have hrep := erratum_line282_repaired (n := 7) (by omega) ht
  have hpos := erratum_line282_repaired_pos (n := 7) (by omega) ht
  simp only [Nat.cast_ofNat] at hrep hpos
  rw [hrep]
  have hq : 0 < t * ((7 : ℝ) ^ 2 - 4 - ((7 : ℝ) ^ 2 + 2) * t) /
      ((7 : ℝ) ^ 2 - 1 - ((7 : ℝ) ^ 2 + 2) * t ^ 2) := by
    have heq : (7 : ℝ) ^ 2 * t * ((7 : ℝ) ^ 2 - 4 - ((7 : ℝ) ^ 2 + 2) * t) /
        ((7 : ℝ) ^ 2 - 1 - ((7 : ℝ) ^ 2 + 2) * t ^ 2) =
        (7 : ℝ) ^ 2 * (t * ((7 : ℝ) ^ 2 - 4 - ((7 : ℝ) ^ 2 + 2) * t) /
          ((7 : ℝ) ^ 2 - 1 - ((7 : ℝ) ^ 2 + 2) * t ^ 2)) := by ring
    rw [heq] at hpos
    exact pos_of_mul_pos_right hpos (by norm_num)
  have hne : (7 : ℝ) ^ 2 * (t * ((7 : ℝ) ^ 2 - 4 - ((7 : ℝ) ^ 2 + 2) * t) /
      ((7 : ℝ) ^ 2 - 1 - ((7 : ℝ) ^ 2 + 2) * t ^ 2)) ≠
      t * ((7 : ℝ) ^ 2 - 4 - ((7 : ℝ) ^ 2 + 2) * t) /
        ((7 : ℝ) ^ 2 - 1 - ((7 : ℝ) ^ 2 + 2) * t ^ 2) := by
    intro heq
    linarith
  rwa [← mul_div_assoc, ← mul_assoc] at hne

/-! ### Section 4: Line 312 — Extraneous Nonnegativity on `(1 - x) W_n'(x)` -/

/-- Counterexample showing that `(1 - x) W_n'(x) ≥ 0` fails for `3 ≤ n` on `[0, 1]`:
at `n = 3` and `x = 0 ∈ [0, 1]`, `(1 - 0) * W_3'(0) = -4 < 0`. -/
theorem erratum_line312_counterexample :
    ∃ n ≥ 3, ∃ x ∈ Set.Icc (0 : ℝ) 1, (1 - x) * (W ℝ n).derivative.eval x < 0 := by
  refine ⟨3, le_rfl, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  linarith [W_three_deriv_zero_neg.1]

/-- Repaired Finite Increment Theorem inequality for `W_n`: dropping the extraneous `≥ 0`
lower bound on `(1 - x) W_n'(x)`, `(1 - x) * W_n'(x) ≤ W_n(1) - W_n(x)` holds for all `n : ℕ`
and `x ∈ [0, 1]`. -/
theorem erratum_line312_repaired (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (W ℝ n).derivative.eval x ≤ (W ℝ n).eval 1 - (W ℝ n).eval x :=
  W_eval_one_sub_eval_ge n hx

/-- Sharp equality characterization for `(1 - x) * W_n'(x) = W_n(1) - W_n(x)` when `2 ≤ n` and
`x ∈ [0, 1]`: equality holds if and only if `x = 1`. -/
theorem erratum_line312_repaired_eq_iff {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (W ℝ n).derivative.eval x = (W ℝ n).eval 1 - (W ℝ n).eval x ↔ x = 1 :=
  W_eval_one_sub_eval_eq_iff hn hx

/-! ### Section 5: Line 432 — Equality Locus in the Proof of Corollary 1.1 -/

private lemma one_sub_X_sq_mul_derivative_U (m : ℤ) :
    (1 - X ^ 2) * (U ℝ m).derivative =
      -(m : ℝ[X]) * X * U ℝ m + ((m : ℝ[X]) + 1) * U ℝ (m - 1) := by
  have h1 := add_one_mul_T_eq_poly_in_U (R := ℝ) m
  have h2 := T_eq_U_sub_X_mul_U (R := ℝ) (m + 1)
  have h3 := U_add_one (R := ℝ) m
  rw [add_sub_cancel_right] at h2
  linear_combination h1 - ((m : ℝ[X]) + 1) * h2 - ((m : ℝ[X]) + 1) * h3

private lemma one_sub_X_mul_derivative_W (n : ℕ) :
    (1 - X) * (W ℝ n).derivative =
      ((n : ℝ[X]) + 1) * U ℝ ((n : ℤ) - 1) - (n : ℝ[X]) * U ℝ (n : ℤ) := by
  have h1 := one_sub_X_sq_mul_derivative_U (n : ℤ)
  have h2 := one_sub_X_sq_mul_derivative_U ((n : ℤ) - 1)
  rw [show (n : ℤ) - 1 - 1 = (n : ℤ) - 2 by ring] at h2
  have h3 := U_eq (R := ℝ) (n : ℤ)
  have hW : (W ℝ n).derivative =
      (U ℝ (n : ℤ)).derivative + (U ℝ ((n : ℤ) - 1)).derivative := by
    rw [W_def, derivative_add]
  have hsq : (1 + X : ℝ[X]) * ((1 - X) * (W ℝ n).derivative) =
      (1 + X) * (((n : ℝ[X]) + 1) * U ℝ ((n : ℤ) - 1) - (n : ℝ[X]) * U ℝ (n : ℤ)) := by
    rw [hW]
    push_cast at h1 h2 ⊢
    linear_combination h1 + h2 + (n : ℝ[X]) * h3
  have hne : (1 + X : ℝ[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (eval 0) h0
    norm_num at hev
  exact mul_left_cancel₀ hne hsq

/-- Exact algebraic equivalence between the Finite Increment Theorem residual for `W_n` and the
Chebyshev-II linear combination `2n + 1 - (n + 2) U_{n - 1}(x) + (n - 1) U_n(x)`. -/
theorem W_fitResidual_eq_U_comb (n : ℕ) (x : ℝ) :
    (W ℝ n).eval 1 - (W ℝ n).eval x - (1 - x) * (W ℝ n).derivative.eval x =
      2 * (n : ℝ) + 1 - ((n : ℝ) + 2) * (U ℝ ((n : ℤ) - 1)).eval x +
        ((n : ℝ) - 1) * (U ℝ (n : ℤ)).eval x := by
  have hev := congrArg (Polynomial.eval x) (one_sub_X_mul_derivative_W n)
  simp only [eval_sub, eval_mul, eval_add, eval_one, eval_X, eval_natCast] at hev
  rw [W_eval_one, hev, W_def, eval_add]
  ring

private lemma trig_comb_at_pi_div_two (n : ℕ) (hn : 1 ≤ n) :
    2 * (n : ℝ) + 1 -
        ((n : ℝ) + 2) * (Real.sin ((n : ℝ) * (Real.pi / 2)) / Real.sin (Real.pi / 2)) +
        ((n : ℝ) - 1) * (Real.sin (((n : ℝ) + 1) * (Real.pi / 2)) / Real.sin (Real.pi / 2)) =
      2 * (n : ℝ) + 1 - ((n : ℝ) + 2) * (U ℝ ((n - 1 : ℕ) : ℤ)).eval 0 +
        ((n : ℝ) - 1) * (U ℝ (n : ℤ)).eval 0 := by
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by simp
  have h1 := U_real_cos_eq_div hsin (n - 1)
  have h2 := U_real_cos_eq_div hsin n
  have hn1 : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [Real.cos_pi_div_two, hn1] at h1
  rw [Real.cos_pi_div_two] at h2
  rw [h1, h2]

/-- Counterexample showing that at `θ = π / 2 ∈ [0, π / 2]` the trigonometric combination
`2n + 1 - (n + 2) * sin(nθ)/sin θ + (n - 1) * sin((n + 1)θ)/sin θ` equals `4 ≠ 0` when `n = 2`
and is at least `4` (hence strictly positive) for every `n ≥ 2`. -/
theorem erratum_line432_counterexample :
    Real.pi / 2 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) ∧
      2 * (2 : ℝ) + 1 -
          ((2 : ℝ) + 2) * (Real.sin (2 * (Real.pi / 2)) / Real.sin (Real.pi / 2)) +
          ((2 : ℝ) - 1) * (Real.sin ((2 + 1) * (Real.pi / 2)) / Real.sin (Real.pi / 2)) =
        4 ∧
      ∀ n : ℕ, 2 ≤ n →
        4 ≤ 2 * (n : ℝ) + 1 -
          ((n : ℝ) + 2) * (Real.sin ((n : ℝ) * (Real.pi / 2)) / Real.sin (Real.pi / 2)) +
          ((n : ℝ) - 1) * (Real.sin (((n : ℝ) + 1) * (Real.pi / 2)) / Real.sin (Real.pi / 2)) := by
  refine ⟨⟨by positivity, le_rfl⟩, ?_, fun n hn ↦ ?_⟩
  · have hs1 : Real.sin (2 * (Real.pi / 2)) = 0 := by
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
    have hs2 : Real.sin ((2 + 1) * (Real.pi / 2)) = -1 := by
      rw [show (2 + 1 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hs1, hs2, Real.sin_pi_div_two]
    norm_num
  · rw [trig_comb_at_pi_div_two n (by omega)]
    have hdiv := (Nat.div_add_mod n 4).symm
    set q := n / 4
    have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    interval_cases hr : n % 4
    · have hq1 : 1 ≤ q := by omega
      have hqR : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
      rw [U_eval_zero_of_odd ℝ ⟨2 * (q : ℤ) - 1, by omega⟩,
        U_eval_zero_of_even ℝ ⟨2 * (q : ℤ), by omega⟩,
        Int.negOnePow_even _ ⟨(q : ℤ), by omega⟩]
      norm_num; linarith
    · have hq1 : 1 ≤ q := by omega
      have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
      rw [U_eval_zero_of_even ℝ ⟨2 * (q : ℤ), by omega⟩,
        U_eval_zero_of_odd ℝ ⟨2 * (q : ℤ), by omega⟩,
        Int.negOnePow_even _ ⟨(q : ℤ), by omega⟩]
      norm_num; linarith
    · rw [U_eval_zero_of_odd ℝ ⟨2 * (q : ℤ), by omega⟩,
        U_eval_zero_of_even ℝ ⟨2 * (q : ℤ) + 1, by omega⟩,
        Int.negOnePow_odd _ ⟨(q : ℤ), by omega⟩]
      norm_num; linarith
    · have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
      rw [U_eval_zero_of_even ℝ ⟨2 * (q : ℤ) + 1, by omega⟩,
        U_eval_zero_of_odd ℝ ⟨2 * (q : ℤ) + 1, by omega⟩,
        Int.negOnePow_odd _ ⟨(q : ℤ), by omega⟩]
      norm_num; linarith

/-- Continuous polynomial formulation of the trigonometric inequality at `x = cos θ`: for all
`2 ≤ n` and `θ ∈ [0, π / 2]`, `2n + 1 - (n + 2) U_{n - 1}(cos θ) + (n - 1) U_n(cos θ)` is
nonnegative and vanishes if and only if `θ = 0`. -/
theorem erratum_line432_repaired {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ 2 * (n : ℝ) + 1 - ((n : ℝ) + 2) * (U ℝ ((n - 1 : ℕ) : ℤ)).eval (Real.cos θ) +
        ((n : ℝ) - 1) * (U ℝ (n : ℤ)).eval (Real.cos θ) ∧
      (2 * (n : ℝ) + 1 - ((n : ℝ) + 2) * (U ℝ ((n - 1 : ℕ) : ℤ)).eval (Real.cos θ) +
        ((n : ℝ) - 1) * (U ℝ (n : ℤ)).eval (Real.cos θ) = 0 ↔ θ = 0) := by
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hcos_mem : Real.cos θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩, Real.cos_le_one θ⟩
  have hcomb := W_fitResidual_eq_U_comb n (Real.cos θ)
  rw [← hcast] at hcomb
  refine ⟨?_, ?_⟩
  · have hge := W_eval_one_sub_eval_ge n hcos_mem
    linarith
  · rw [← hcomb]
    have heq := W_eval_one_sub_eval_eq_iff hn hcos_mem
    have hcos_one : Real.cos θ = 1 ↔ θ = 0 := by
      refine ⟨fun hc ↦ ?_, fun h0 ↦ by subst h0; exact Real.cos_zero⟩
      by_contra hne
      have hpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hne)
      have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩ hpos
      rw [Real.cos_zero, hc] at hlt
      exact lt_irrefl 1 hlt
    rw [← hcos_one, ← heq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict positivity of the literal trigonometric quotient
`2n + 1 - (n + 2) * sin(nθ)/sin θ + (n - 1) * sin((n + 1)θ)/sin θ` on `(0, π / 2]` for every
`2 ≤ n`. -/
theorem erratum_line432_repaired_trig {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    0 < 2 * (n : ℝ) + 1 -
      ((n : ℝ) + 2) * (Real.sin ((n : ℝ) * θ) / Real.sin θ) +
      ((n : ℝ) - 1) * (Real.sin (((n : ℝ) + 1) * θ) / Real.sin θ) := by
  have hθ_lt_pi : θ < Real.pi := lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos])
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ_lt_pi).ne'
  have h1 := U_real_cos_eq_div hsin (n - 1)
  have h2 := U_real_cos_eq_div hsin n
  have hn1 : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  rw [hn1] at h1
  rw [← h1, ← h2]
  have hrep := erratum_line432_repaired hn ⟨hθ.1.le, hθ.2⟩
  exact lt_of_le_of_ne hrep.1 (fun h0 ↦ hθ.1.ne' (hrep.2.mp h0.symm))

end Papers.arxiv_2606_25468
