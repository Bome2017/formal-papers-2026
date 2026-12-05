module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "Exact formula for the
   2-marginal second moment function of the multidimensional symmetric Markov random flight",
   arXiv:2604.26432 (v1), https://arxiv.org/abs/2604.26432. Original paper copyright (c) 2026
   Alexander D. Kolesnik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.RandomFlight.Polynomials

/-!
# Low-Degree Polynomial Evaluations and Coefficients for Random Flight Expansions

Explicit closed-form evaluations of the Pochhammer ratios, the low-index free-flight polynomials
`flightThetaPoly` / `flightTheta` (`n = 3, 5, 7`), and Kolesnik's radial polynomials
`flightGammaPoly` / `flightGamma` (`n = 2, ..., 8`), together with the general closed-form
formulas for the first two radial power coefficients `(flightGammaPoly m c lam n).coeff 1` and
`(flightGammaPoly m c lam n).coeff 2` for all positive dimensions `m ≥ 1`, from Alexander D.
Kolesnik, *Exact formula for the 2-marginal second moment function of the multidimensional
symmetric Markov random flight* (`arXiv:2604.26432v1`).

## Main declarations

- **Half-integer Pochhammer ratios**:
  - `Papers.arxiv_2604_26432.ascPochhammer_half_div_one`,
    `Papers.arxiv_2604_26432.ascPochhammer_half_div_two`,
    `Papers.arxiv_2604_26432.ascPochhammer_half_div_three`: explicit rational formulas in
    dimension `m ≥ 1` for `(1/2)_k / (m/2)_k` at `k = 1, 2, 3`.
- **Explicit low-index free-flight polynomials and radial evaluations**:
  - `Papers.arxiv_2604_26432.flightThetaPoly_three`,
    `Papers.arxiv_2604_26432.flightTheta_three`,
    `Papers.arxiv_2604_26432.flightThetaPoly_five`,
    `Papers.arxiv_2604_26432.flightTheta_five`,
    `Papers.arxiv_2604_26432.flightThetaPoly_seven`,
    `Papers.arxiv_2604_26432.flightTheta_seven`.
- **Explicit low-index Kolesnik polynomials `γ_2, ..., γ_8`**:
  - `Papers.arxiv_2604_26432.flightGammaPoly_two`,
    `Papers.arxiv_2604_26432.flightGamma_two`,
    `Papers.arxiv_2604_26432.flightGammaPoly_three`,
    `Papers.arxiv_2604_26432.flightGamma_three`,
    `Papers.arxiv_2604_26432.flightGammaPoly_four`,
    `Papers.arxiv_2604_26432.flightGamma_four`,
    `Papers.arxiv_2604_26432.flightGammaPoly_five`,
    `Papers.arxiv_2604_26432.flightGamma_five`,
    `Papers.arxiv_2604_26432.flightGammaPoly_six`,
    `Papers.arxiv_2604_26432.flightGamma_six`,
    `Papers.arxiv_2604_26432.flightGammaPoly_seven`,
    `Papers.arxiv_2604_26432.flightGamma_seven`,
    `Papers.arxiv_2604_26432.flightGammaPoly_eight`,
    `Papers.arxiv_2604_26432.flightGamma_eight`.
- **General coefficient formulas for `X^1` and `X^2` (`‖α‖^2` and `‖α‖^4`)**:
  - `Papers.arxiv_2604_26432.coeff_flightGammaPoly_one_of_lt`,
    `Papers.arxiv_2604_26432.coeff_flightGammaPoly_one`: vanishing for `n < 3` and closed-form
    coefficient `-(((n - 2) / m) * c^2 * lam^(n - 3))` for `n ≥ 3` and `m ≥ 1`.
  - `Papers.arxiv_2604_26432.coeff_flightGammaPoly_two_of_lt`,
    `Papers.arxiv_2604_26432.coeff_flightGammaPoly_two`: vanishing for `n < 5` and closed-form
    coefficient `c^4 * lam^(n - 5) * (n - 4) / (m^2 * (m + 2)) * (((n + 1) / 2) * m + (n - 5))`
    for `n ≥ 5` and `m ≥ 1`.

## Source correspondence

Coverage in `MarginalMomentFunction.tex`:
- Section 2 (`\label{eq8}`, lines 242–245):
  `Papers.arxiv_2604_26432.flightThetaPoly_three`,
  `Papers.arxiv_2604_26432.flightTheta_three`,
  `Papers.arxiv_2604_26432.flightThetaPoly_five`,
  `Papers.arxiv_2604_26432.flightTheta_five`,
  `Papers.arxiv_2604_26432.flightThetaPoly_seven`,
  `Papers.arxiv_2604_26432.flightTheta_seven`.
- Section 2 (`\label{eq9}`, lines 248–264):
  `Papers.arxiv_2604_26432.flightGammaPoly_two`–`Papers.arxiv_2604_26432.flightGammaPoly_eight`
  and `Papers.arxiv_2604_26432.flightGamma_two`–`Papers.arxiv_2604_26432.flightGamma_eight`
  (with `n = 0, 1` already provided by `ProbabilityTheory.flightGammaPoly_zero`,
  `ProbabilityTheory.flightGamma_zero`, `ProbabilityTheory.flightGammaPoly_one`, and
  `ProbabilityTheory.flightGamma_one`).
- Section 3 (`\label{Poch1}`, line 356):
  `Papers.arxiv_2604_26432.ascPochhammer_half_div_one`.
- Section 3, Proposition 1 (`\label{CoeffA2}`, lines 310–399):
  `Papers.arxiv_2604_26432.coeff_flightGammaPoly_one_of_lt`,
  `Papers.arxiv_2604_26432.coeff_flightGammaPoly_one`.
- Section 4 (`\label{Poch2}`, line 478):
  `Papers.arxiv_2604_26432.ascPochhammer_half_div_two`.
- Section 4, Proposition 2 (`\label{CoeffA4}`, lines 412–547):
  `Papers.arxiv_2604_26432.coeff_flightGammaPoly_two_of_lt`,
  `Papers.arxiv_2604_26432.coeff_flightGammaPoly_two`.

## Formalization Notes

- **Dimension generality**: Propositions 1 and 2 in the source paper state `m ≥ 3`, whereas the
  formulas hold for every positive dimension `m ≥ 1`, and the formalization states them at this
  natural generality (`hm : 1 ≤ m`).
- **Minor proof typography**: In the source proof of Proposition 1 (`line 326`), the text writes
  `prove (\ref{eq9})` where `(\ref{CoeffA2})` is intended, and `line 362` concludes `even n ≥ 4`
  from the `n ≥ 6` header. In the proof of Proposition 2 (`line 472`), `K_{\|\alpha\|^4}(\theta_3)`
  is a typographical slip for `K_{\|\alpha\|^4}(\theta_5)`. None of these affect the theorem
  statements.
-/

@[expose] public section

noncomputable section

open ProbabilityTheory PaperLib.ProbabilityTheory

namespace Papers.arxiv_2604_26432

/-! ### Half-integer Pochhammer ratios -/

private lemma ascPochhammer_half_div_succ {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (ascPochhammer ℝ (k + 1)).eval (1 / 2) /
        (ascPochhammer ℝ (k + 1)).eval ((m : ℝ) / 2) =
      ((ascPochhammer ℝ k).eval (1 / 2) /
        (ascPochhammer ℝ k).eval ((m : ℝ) / 2)) *
        ((2 * (k : ℝ) + 1) / ((m : ℝ) + 2 * (k : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hden : (m : ℝ) + 2 * (k : ℝ) ≠ 0 := by positivity
  simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast]
  field_simp [hden]
  ring

/-- For `m ≥ 1`, the first half-integer rising-factorial ratio `(1/2)_1 / (m/2)_1` equals
`1 / m`. -/
theorem ascPochhammer_half_div_one {m : ℕ} (hm : 1 ≤ m) :
    (ascPochhammer ℝ 1).eval (1 / 2) / (ascPochhammer ℝ 1).eval ((m : ℝ) / 2) =
      1 / (m : ℝ) := by
  simpa using ascPochhammer_half_div_succ hm 0

/-- For `m ≥ 1`, the second half-integer rising-factorial ratio `(1/2)_2 / (m/2)_2` equals
`3 / (m * (m + 2))`. -/
theorem ascPochhammer_half_div_two {m : ℕ} (hm : 1 ≤ m) :
    (ascPochhammer ℝ 2).eval (1 / 2) / (ascPochhammer ℝ 2).eval ((m : ℝ) / 2) =
      3 / ((m : ℝ) * ((m : ℝ) + 2)) := by
  have h := ascPochhammer_half_div_succ hm 1
  rw [ascPochhammer_half_div_one hm] at h
  calc
    (ascPochhammer ℝ 2).eval (1 / 2) / (ascPochhammer ℝ 2).eval ((m : ℝ) / 2) =
        (ascPochhammer ℝ (1 + 1)).eval (1 / 2) /
          (ascPochhammer ℝ (1 + 1)).eval ((m : ℝ) / 2) := rfl
    _ = 3 / ((m : ℝ) * ((m : ℝ) + 2)) := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [h]
      push_cast
      field_simp [hm0]
      ring

/-- For `m ≥ 1`, the third half-integer rising-factorial ratio `(1/2)_3 / (m/2)_3` equals
`15 / (m * (m + 2) * (m + 4))`. -/
theorem ascPochhammer_half_div_three {m : ℕ} (hm : 1 ≤ m) :
    (ascPochhammer ℝ 3).eval (1 / 2) / (ascPochhammer ℝ 3).eval ((m : ℝ) / 2) =
      15 / ((m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4)) := by
  have h := ascPochhammer_half_div_succ hm 2
  rw [ascPochhammer_half_div_two hm] at h
  calc
    (ascPochhammer ℝ 3).eval (1 / 2) / (ascPochhammer ℝ 3).eval ((m : ℝ) / 2) =
        (ascPochhammer ℝ (2 + 1)).eval (1 / 2) /
          (ascPochhammer ℝ (2 + 1)).eval ((m : ℝ) / 2) := rfl
    _ = 15 / ((m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4)) := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [h]
      push_cast
      field_simp [hm0]
      ring

/-! ### Explicit low-index free-flight polynomials and radial evaluations -/

/-- Explicit polynomial formula for `flightThetaPoly m c 3` when `m ≥ 1`. -/
theorem flightThetaPoly_three {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    flightThetaPoly m c 3 = Polynomial.C (-(1 / (m : ℝ) * c ^ 2)) * Polynomial.X := by
  rw [show flightThetaPoly m c 3 = flightThetaPoly m c (2 * 1 + 1) from rfl,
    flightThetaPoly_two_mul_add_one, ascPochhammer_half_div_one hm]
  simp only [pow_one]
  congr 2
  ring

/-- Explicit radial evaluation of `flightTheta m c 3 r` when `m ≥ 1`. -/
theorem flightTheta_three {m : ℕ} (hm : 1 ≤ m) (c r : ℝ) :
    flightTheta m c 3 r = -(1 / (m : ℝ) * (c * r) ^ 2) := by
  rw [show flightTheta m c 3 r = flightTheta m c (2 * 1 + 1) r from rfl,
    flightTheta_two_mul_add_one, ascPochhammer_half_div_one hm]
  ring

/-- Explicit polynomial formula for `flightThetaPoly m c 5` when `m ≥ 1`. -/
theorem flightThetaPoly_five {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    flightThetaPoly m c 5 =
      Polynomial.C (3 / ((m : ℝ) * ((m : ℝ) + 2)) * c ^ 4) * Polynomial.X ^ 2 := by
  rw [show flightThetaPoly m c 5 = flightThetaPoly m c (2 * 2 + 1) from rfl,
    flightThetaPoly_two_mul_add_one, ascPochhammer_half_div_two hm]
  congr 2
  ring

/-- Explicit radial evaluation of `flightTheta m c 5 r` when `m ≥ 1`. -/
theorem flightTheta_five {m : ℕ} (hm : 1 ≤ m) (c r : ℝ) :
    flightTheta m c 5 r = 3 / ((m : ℝ) * ((m : ℝ) + 2)) * (c * r) ^ 4 := by
  rw [show flightTheta m c 5 r = flightTheta m c (2 * 2 + 1) r from rfl,
    flightTheta_two_mul_add_one, ascPochhammer_half_div_two hm]
  ring

/-- Explicit polynomial formula for `flightThetaPoly m c 7` when `m ≥ 1`. -/
theorem flightThetaPoly_seven {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    flightThetaPoly m c 7 =
      Polynomial.C (-(15 / ((m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4)) * c ^ 6)) *
        Polynomial.X ^ 3 := by
  rw [show flightThetaPoly m c 7 = flightThetaPoly m c (2 * 3 + 1) from rfl,
    flightThetaPoly_two_mul_add_one, ascPochhammer_half_div_three hm]
  congr 2
  ring

/-- Explicit radial evaluation of `flightTheta m c 7 r` when `m ≥ 1`. -/
theorem flightTheta_seven {m : ℕ} (hm : 1 ≤ m) (c r : ℝ) :
    flightTheta m c 7 r =
      -(15 / ((m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4)) * (c * r) ^ 6) := by
  rw [show flightTheta m c 7 r = flightTheta m c (2 * 3 + 1) r from rfl,
    flightTheta_two_mul_add_one, ascPochhammer_half_div_three hm]
  ring

/-! ### Explicit low-index Kolesnik radial polynomials `γ_2, ..., γ_8` -/

/-- Explicit radial evaluation `flightGamma m c lam 2 r = lam`. -/
theorem flightGamma_two (m : ℕ) (c lam r : ℝ) : flightGamma m c lam 2 r = lam := by
  rw [show flightGamma m c lam 2 r = flightGamma m c lam (2 * 1) r from rfl,
    flightGamma_two_mul m c lam (by omega), Finset.sum_range_one]
  simp

/-- Explicit polynomial formula `flightGammaPoly m c lam 2 = Polynomial.C lam`. -/
theorem flightGammaPoly_two (m : ℕ) (c lam : ℝ) :
    flightGammaPoly m c lam 2 = Polynomial.C lam := by
  refine (eq_flightGammaPoly_of_eval_sq_eq fun r _ ↦ ?_).symm
  simp [flightGamma_two]

/-- Explicit radial formula for `flightGamma m c lam 3 r` when `m ≥ 1`. -/
theorem flightGamma_three {m : ℕ} (hm : 1 ≤ m) (c lam r : ℝ) :
    flightGamma m c lam 3 r = lam ^ 2 - 1 / (m : ℝ) * (c * r) ^ 2 := by
  rw [show flightGamma m c lam 3 r = flightGamma m c lam (2 * 1 + 1) r from rfl,
    flightGamma_two_mul_add_one m c lam (by omega), flightTheta_three hm, Finset.sum_range_one]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.sub_zero, flightGamma_two,
    flightTheta_one]
  ring

/-- Explicit polynomial formula for `flightGammaPoly m c lam 3` when `m ≥ 1`. -/
theorem flightGammaPoly_three {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) :
    flightGammaPoly m c lam 3 =
      Polynomial.C (lam ^ 2) - Polynomial.C (1 / (m : ℝ) * c ^ 2) * Polynomial.X := by
  refine (eq_flightGammaPoly_of_eval_sq_eq fun r _ ↦ ?_).symm
  rw [flightGamma_three hm]
  simp [mul_pow]
  ring

/-- Explicit radial formula for `flightGamma m c lam 4 r` when `m ≥ 1`. -/
theorem flightGamma_four {m : ℕ} (hm : 1 ≤ m) (c lam r : ℝ) :
    flightGamma m c lam 4 r = lam ^ 3 - lam * (2 / (m : ℝ)) * (c * r) ^ 2 := by
  rw [show flightGamma m c lam 4 r = flightGamma m c lam (2 * 2) r from rfl,
    flightGamma_two_mul m c lam (by omega), Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, flightGamma_three hm, flightTheta_one, flightGamma_one, flightTheta_three hm]
  ring

/-- Explicit polynomial formula for `flightGammaPoly m c lam 4` when `m ≥ 1`. -/
theorem flightGammaPoly_four {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) :
    flightGammaPoly m c lam 4 =
      Polynomial.C (lam ^ 3) - Polynomial.C (lam * (2 / (m : ℝ)) * c ^ 2) * Polynomial.X := by
  refine (eq_flightGammaPoly_of_eval_sq_eq fun r _ ↦ ?_).symm
  rw [flightGamma_four hm]
  simp [mul_pow]
  ring

/-- Explicit radial formula for `flightGamma m c lam 5 r` when `m ≥ 1`. -/
theorem flightGamma_five {m : ℕ} (hm : 1 ≤ m) (c lam r : ℝ) :
    flightGamma m c lam 5 r =
      lam ^ 4 - lam ^ 2 * (3 / (m : ℝ)) * (c * r) ^ 2 +
        3 / ((m : ℝ) * ((m : ℝ) + 2)) * (c * r) ^ 4 := by
  rw [show flightGamma m c lam 5 r = flightGamma m c lam (2 * 2 + 1) r from rfl,
    flightGamma_two_mul_add_one m c lam (by omega), flightTheta_five hm, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, flightGamma_four hm, flightTheta_one, flightGamma_two, flightTheta_three hm]
  ring

/-- Explicit polynomial formula for `flightGammaPoly m c lam 5` when `m ≥ 1`. -/
theorem flightGammaPoly_five {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) :
    flightGammaPoly m c lam 5 =
      Polynomial.C (lam ^ 4) - Polynomial.C (lam ^ 2 * (3 / (m : ℝ)) * c ^ 2) * Polynomial.X +
        Polynomial.C (3 / ((m : ℝ) * ((m : ℝ) + 2)) * c ^ 4) * Polynomial.X ^ 2 := by
  refine (eq_flightGammaPoly_of_eval_sq_eq fun r _ ↦ ?_).symm
  rw [flightGamma_five hm]
  simp [mul_pow]
  ring

/-- Explicit radial formula for `flightGamma m c lam 6 r` when `m ≥ 1`. -/
theorem flightGamma_six {m : ℕ} (hm : 1 ≤ m) (c lam r : ℝ) :
    flightGamma m c lam 6 r =
      lam ^ 5 - lam ^ 3 * (4 / (m : ℝ)) * (c * r) ^ 2 +
        lam * ((7 * (m : ℝ) + 2) / ((m : ℝ) ^ 2 * ((m : ℝ) + 2))) * (c * r) ^ 4 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show flightGamma m c lam 6 r = flightGamma m c lam (2 * 3) r from rfl,
    flightGamma_two_mul m c lam (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, flightGamma_five hm, flightTheta_one, flightGamma_three hm, flightTheta_three hm,
    flightGamma_one, flightTheta_five hm]
  field_simp [hm0]
  ring

/-- Explicit polynomial formula for `flightGammaPoly m c lam 6` when `m ≥ 1`. -/
theorem flightGammaPoly_six {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) :
    flightGammaPoly m c lam 6 =
      Polynomial.C (lam ^ 5) - Polynomial.C (lam ^ 3 * (4 / (m : ℝ)) * c ^ 2) * Polynomial.X +
        Polynomial.C (lam * ((7 * (m : ℝ) + 2) / ((m : ℝ) ^ 2 * ((m : ℝ) + 2))) * c ^ 4) *
          Polynomial.X ^ 2 := by
  refine (eq_flightGammaPoly_of_eval_sq_eq fun r _ ↦ ?_).symm
  rw [flightGamma_six hm]
  simp [mul_pow]
  ring

/-- Explicit radial formula for `flightGamma m c lam 7 r` when `m ≥ 1`. -/
theorem flightGamma_seven {m : ℕ} (hm : 1 ≤ m) (c lam r : ℝ) :
    flightGamma m c lam 7 r =
      lam ^ 6 - lam ^ 4 * (5 / (m : ℝ)) * (c * r) ^ 2 +
        lam ^ 2 * ((12 * (m : ℝ) + 6) / ((m : ℝ) ^ 2 * ((m : ℝ) + 2))) * (c * r) ^ 4 -
        15 / ((m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4)) * (c * r) ^ 6 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show flightGamma m c lam 7 r = flightGamma m c lam (2 * 3 + 1) r from rfl,
    flightGamma_two_mul_add_one m c lam (by omega), flightTheta_seven hm, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, flightGamma_six hm, flightTheta_one, flightGamma_four hm, flightTheta_three hm,
    flightGamma_two, flightTheta_five hm]
  field_simp [hm0]
  ring

/-- Explicit polynomial formula for `flightGammaPoly m c lam 7` when `m ≥ 1`. -/
theorem flightGammaPoly_seven {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) :
    flightGammaPoly m c lam 7 =
      Polynomial.C (lam ^ 6) - Polynomial.C (lam ^ 4 * (5 / (m : ℝ)) * c ^ 2) * Polynomial.X +
        Polynomial.C (lam ^ 2 * ((12 * (m : ℝ) + 6) / ((m : ℝ) ^ 2 * ((m : ℝ) + 2))) * c ^ 4) *
          Polynomial.X ^ 2 -
        Polynomial.C (15 / ((m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4)) * c ^ 6) *
          Polynomial.X ^ 3 := by
  refine (eq_flightGammaPoly_of_eval_sq_eq fun r _ ↦ ?_).symm
  rw [flightGamma_seven hm]
  simp [mul_pow]
  ring

/-- Explicit radial formula for `flightGamma m c lam 8 r` when `m ≥ 1`. -/
theorem flightGamma_eight {m : ℕ} (hm : 1 ≤ m) (c lam r : ℝ) :
    flightGamma m c lam 8 r =
      lam ^ 7 - lam ^ 5 * (6 / (m : ℝ)) * (c * r) ^ 2 +
        lam ^ 3 * ((18 * (m : ℝ) + 12) / ((m : ℝ) ^ 2 * ((m : ℝ) + 2))) * (c * r) ^ 4 -
        lam * ((36 * (m : ℝ) + 24) / ((m : ℝ) ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 4))) *
          (c * r) ^ 6 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show flightGamma m c lam 8 r = flightGamma m c lam (2 * 4) r from rfl,
    flightGamma_two_mul m c lam (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, flightGamma_seven hm, flightTheta_one, flightGamma_five hm,
    flightTheta_three hm, flightGamma_three hm, flightTheta_five hm, flightGamma_one,
    flightTheta_seven hm]
  field_simp [hm0]
  ring

/-- Explicit polynomial formula for `flightGammaPoly m c lam 8` when `m ≥ 1`. -/
theorem flightGammaPoly_eight {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) :
    flightGammaPoly m c lam 8 =
      Polynomial.C (lam ^ 7) - Polynomial.C (lam ^ 5 * (6 / (m : ℝ)) * c ^ 2) * Polynomial.X +
        Polynomial.C (lam ^ 3 * ((18 * (m : ℝ) + 12) / ((m : ℝ) ^ 2 * ((m : ℝ) + 2))) * c ^ 4) *
          Polynomial.X ^ 2 -
        Polynomial.C (lam * ((36 * (m : ℝ) + 24) / ((m : ℝ) ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 4))) *
          c ^ 6) * Polynomial.X ^ 3 := by
  refine (eq_flightGammaPoly_of_eval_sq_eq fun r _ ↦ ?_).symm
  rw [flightGamma_eight hm]
  simp [mul_pow]
  ring

/-! ### General coefficient formulas for `X^1` and `X^2` -/

private lemma coeff_mul_flightThetaPoly (d : ℕ) (c : ℝ) (p : Polynomial ℝ) (k j : ℕ) :
    (p * flightThetaPoly d c (2 * k + 1)).coeff j =
      if k ≤ j then
        (-1 : ℝ) ^ k *
          ((ascPochhammer ℝ k).eval (1 / 2) / (ascPochhammer ℝ k).eval ((d : ℝ) / 2)) *
          c ^ (2 * k) * p.coeff (j - k)
      else 0 := by
  rw [flightThetaPoly_two_mul_add_one, ← mul_assoc, mul_comm p (Polynomial.C _), mul_assoc,
    Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
  split_ifs <;> ring

private lemma coeff_sum_range_mul_flightThetaPoly (d : ℕ) (c : ℝ) (f : ℕ → Polynomial ℝ)
    {r j : ℕ} (hjr : j < r) :
    (∑ k ∈ Finset.range r, f k * flightThetaPoly d c (2 * k + 1)).coeff j =
      ∑ k ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ k *
          ((ascPochhammer ℝ k).eval (1 / 2) / (ascPochhammer ℝ k).eval ((d : ℝ) / 2)) *
          c ^ (2 * k) * (f k).coeff (j - k) := by
  rw [Polynomial.finsetSum_coeff]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (fun k hk ↦ ?_)
    (fun k hk ↦ ?_)
  · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
    rw [coeff_mul_flightThetaPoly, ite_eq_right (by omega)]
  · rw [Finset.mem_range] at hk
    rw [coeff_mul_flightThetaPoly, ite_eq_left (by omega)]

private lemma coeff_flightGammaPoly_recurrence (m : ℕ) (c lam : ℝ) {n j : ℕ}
    (hn : 2 * (j + 1) ≤ n) :
    (flightGammaPoly m c lam n).coeff j =
      lam * ∑ k ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ k *
          ((ascPochhammer ℝ k).eval (1 / 2) / (ascPochhammer ℝ k).eval ((m : ℝ) / 2)) *
          c ^ (2 * k) * (flightGammaPoly m c lam (n - (2 * k + 1))).coeff (j - k) := by
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · have hr : 1 ≤ r := by omega
    have hjr : j < r := by omega
    rw [flightGammaPoly_two_mul m c lam hr, Polynomial.coeff_C_mul,
      coeff_sum_range_mul_flightThetaPoly m c _ hjr]
    simp only [Nat.sub_sub]
  · have hr : 1 ≤ r := by omega
    have hjr : j < r := by omega
    rw [flightGammaPoly_two_mul_add_one m c lam hr, Polynomial.coeff_add,
      coeff_flightThetaPoly, ite_eq_right (by omega), zero_add, Polynomial.coeff_C_mul,
      coeff_sum_range_mul_flightThetaPoly m c _ hjr]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : 2 * r - 2 * k = 2 * r + 1 - (2 * k + 1) := by omega
    rw [hsub]

private lemma coeff_flightGammaPoly_one_step {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) {n : ℕ}
    (hn : 4 ≤ n) :
    (flightGammaPoly m c lam n).coeff 1 =
      lam * ((flightGammaPoly m c lam (n - 1)).coeff 1 -
        1 / (m : ℝ) * c ^ 2 * lam ^ (n - 4)) := by
  rw [coeff_flightGammaPoly_recurrence m c lam (by omega : 2 * (1 + 1) ≤ n),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, ascPochhammer_zero, Polynomial.eval_one, div_one, mul_one, one_mul,
    Nat.mul_zero, Nat.zero_add, Nat.sub_zero, pow_one, Nat.reduceAdd, Nat.sub_self,
    ascPochhammer_half_div_one hm, coeff_flightGammaPoly_zero m c lam (by omega : 1 ≤ n - 3)]
  have hsub : n - 3 - 1 = n - 4 := by omega
  rw [hsub]
  ring

private lemma coeff_flightGammaPoly_two_step {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) {n : ℕ}
    (hn : 6 ≤ n) :
    (flightGammaPoly m c lam n).coeff 2 =
      lam * ((flightGammaPoly m c lam (n - 1)).coeff 2 -
        1 / (m : ℝ) * c ^ 2 * (flightGammaPoly m c lam (n - 3)).coeff 1 +
        3 / ((m : ℝ) * ((m : ℝ) + 2)) * c ^ 4 * lam ^ (n - 6)) := by
  rw [coeff_flightGammaPoly_recurrence m c lam (by omega : 2 * (2 + 1) ≤ n),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, ascPochhammer_zero, Polynomial.eval_one, div_one, mul_one, one_mul,
    Nat.mul_zero, Nat.zero_add, Nat.sub_zero, pow_one, Nat.reduceAdd,
    Nat.reduceSub, Nat.sub_self, ascPochhammer_half_div_one hm, ascPochhammer_half_div_two hm,
    coeff_flightGammaPoly_zero m c lam (by omega : 1 ≤ n - 5)]
  have hsub : n - 5 - 1 = n - 6 := by omega
  rw [hsub]
  ring

/-- For `n < 3`, the coefficient of `X` (`‖α‖^2`) in `flightGammaPoly m c lam n` is `0`. -/
theorem coeff_flightGammaPoly_one_of_lt (m : ℕ) (c lam : ℝ) {n : ℕ} (hn : n < 3) :
    (flightGammaPoly m c lam n).coeff 1 = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp [flightGammaPoly_zero]
  · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    exact lt_of_le_of_lt (natDegree_flightGammaPoly_le m c lam hn1) (by omega)

/-- **Kolesnik Proposition 1.** For every positive dimension `m ≥ 1` and `n ≥ 3`, the coefficient
of `X` (`‖α‖^2`) in `flightGammaPoly m c lam n` equals `-(((n - 2) / m) * c^2 * lam^(n - 3))`. -/
theorem coeff_flightGammaPoly_one {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    (flightGammaPoly m c lam n).coeff 1 =
      -((((n : ℝ) - 2) / (m : ℝ)) * c ^ 2 * lam ^ (n - 3)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    rw [Nat.zero_add, flightGammaPoly_three hm]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C, Nat.reduceEqDiff, ite_false,
      Polynomial.coeff_C_mul_X, ite_true]
    ring
  | succ k ih =>
    have h4 : 4 ≤ k + 1 + 3 := by omega
    have hsub1 : k + 1 + 3 - 1 = k + 3 := by omega
    have hsub2 : k + 1 + 3 - 4 = k := by omega
    rw [coeff_flightGammaPoly_one_step hm c lam h4, hsub1, hsub2, ih (by omega)]
    push_cast
    ring

/-- For `n < 5`, the coefficient of `X^2` (`‖α‖^4`) in `flightGammaPoly m c lam n` is `0`. -/
theorem coeff_flightGammaPoly_two_of_lt (m : ℕ) (c lam : ℝ) {n : ℕ} (hn : n < 5) :
    (flightGammaPoly m c lam n).coeff 2 = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp [flightGammaPoly_zero]
  · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    exact lt_of_le_of_lt (natDegree_flightGammaPoly_le m c lam hn1) (by omega)

/-- **Kolesnik Proposition 2.** For every positive dimension `m ≥ 1` and `n ≥ 5`, the coefficient
of `X^2` (`‖α‖^4`) in `flightGammaPoly m c lam n` equals
`c^4 * lam^(n - 5) * (n - 4) / (m^2 * (m + 2)) * (((n + 1) / 2) * m + (n - 5))`. -/
theorem coeff_flightGammaPoly_two {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) {n : ℕ} (hn : 5 ≤ n) :
    (flightGammaPoly m c lam n).coeff 2 =
      c ^ 4 * lam ^ (n - 5) * ((n : ℝ) - 4) / ((m : ℝ) ^ 2 * ((m : ℝ) + 2)) *
        (((n : ℝ) + 1) / 2 * (m : ℝ) + ((n : ℝ) - 5)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    rw [Nat.zero_add, flightGammaPoly_five hm]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow, Nat.sub_self, pow_zero]
    norm_num
    field_simp [hm0]
  | succ k ih =>
    have h6 : 6 ≤ k + 1 + 5 := by omega
    have h3 : 3 ≤ k + 1 + 5 - 3 := by omega
    have hsub1 : k + 1 + 5 - 1 = k + 5 := by omega
    have hsub2 : k + 1 + 5 - 3 = k + 3 := by omega
    have hsub3 : k + 1 + 5 - 6 = k := by omega
    rw [coeff_flightGammaPoly_two_step hm c lam h6, hsub1, ih (by omega),
      coeff_flightGammaPoly_one hm c lam h3, hsub2, hsub3]
    push_cast
    field_simp [hm0]
    ring

end Papers.arxiv_2604_26432
