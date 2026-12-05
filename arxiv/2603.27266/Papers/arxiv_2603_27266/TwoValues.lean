module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, "A note on the multiple
   zeta functions and their variants at identical arguments", arXiv:2603.27266,
   https://arxiv.org/abs/2603.27266, DOI: https://doi.org/10.1007/s44007-026-00253-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Papers.arxiv_2603_27266.BellIdentities

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Papers.arxiv_2603_27266.BellProperties
import Papers.arxiv_2603_27266.JiuShiSeries

/-!
# Explicit Evaluations at $s = 2$

This module derives the explicit closed-form evaluations at $s = 2$ for $\zeta_r(2)$,
$\zeta_r^\star(2)$, $t_r(2)$, and $t_r^\star(2)$ (both diagonal continuations and convergent
series) in Section 1 (`\label{at-2}`, repaired `\label{at-22}`) and Remark `\label{rmk-value-2}`
of Pawan Singh Mehta, *A note on the multiple zeta functions and their variants at identical
arguments* (`arXiv:2603.27266`), combining the Jiu–Shi complete Bell–Bernoulli formulas with the
functional relations of Theorem `\label{cor-int-rel}`.

## Main declarations

- `Papers.arxiv_2603_27266.mzfDiag_two_eval`,
  `Papers.arxiv_2603_27266.mzfSeries_const_two_eval`: $\zeta_r(2) = \frac{\pi^{2r}}{(2r+1)!}$.
- `Papers.arxiv_2603_27266.mzsfDiag_two_eval`,
  `Papers.arxiv_2603_27266.mzsfSeries_const_two_eval`:
  $\zeta_r^\star(2) = \frac{(-1)^{r+1}(2^{2r} - 2) B_{2r} \pi^{2r}}{(2r)!}$.
- `Papers.arxiv_2603_27266.mtfDiag_two_eval`,
  `Papers.arxiv_2603_27266.mtfSeries_const_two_eval`:
  $t_r(2) = \frac{\pi^{2r}}{2^{2r}(2r)!}$.
- `Papers.arxiv_2603_27266.mtsfDiag_two_eval`,
  `Papers.arxiv_2603_27266.mtsfSeries_const_two_eval`:
  $t_r^\star(2) = \frac{\pi^{2r}}{2^{2r}(2r)!} (-1)^r E_{2r}$.

## Source correspondence

Corresponds to `Overleaf_MZF_identical_agrgument.tex`:
- Section 1, `\label{at-2}` (lines 113–116) and `\label{at-22}` (lines 118–120):
  `mzfSeries_const_two_eval`, `mtfSeries_const_two_eval`, `mtsfSeries_const_two_eval`.
- Section 4, Remark `\label{rmk-value-2}` (lines 531–545): `mzfDiag_two_eval`,
  `mzsfDiag_two_eval`, `mtfDiag_two_eval`, `mtsfDiag_two_eval`.

## Formalization Notes

In `\label{at-22}` (lines 118–120), the source writes $(-1)^n E_{2n}$ instead of $(-1)^r E_{2r}$ and
calls $E_n$ the "$n$-th Eulerian number" instead of the classical Euler number (`eulerNumber`). The
corrected formula using `(-1 : ℂ) ^ r * (eulerNumber (2 * r) : ℂ)` is proved here in
`mtsfDiag_two_eval` and `mtsfSeries_const_two_eval`.
-/

@[expose] public section

open Filter Finset

namespace Papers.arxiv_2603_27266

section TwoEvaluations

private lemma map_expCompleteBellPoly_rat (r : ℕ) (f : ℕ → ℚ) :
    ((expCompleteBellPoly r f : ℚ) : ℂ) = expCompleteBellPoly r (fun m ↦ (f m : ℂ)) := by
  have h := map_expCompleteBellPoly (algebraMap ℚ ℂ) r f
  simp only [eq_ratCast] at h; exact h

private lemma riemannZeta_two_mul_nat_two {m : ℕ} (hm : 1 ≤ m) :
    riemannZeta ((m : ℂ) * 2) =
      -((-1 : ℂ) * (2 * (Real.pi : ℂ)) ^ 2) ^ m *
        ((bernoulli (2 * m) : ℂ) / (2 * ((2 * m).factorial : ℂ))) := by
  have hm0 : m ≠ 0 := by omega
  rw [show (m : ℂ) * 2 = 2 * (m : ℂ) by ring, riemannZeta_two_mul_nat hm0]
  rw [show (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) by rw [pow_succ, mul_neg_one],
    show (Real.pi : ℂ) ^ (2 * m) = ((Real.pi : ℂ) ^ 2) ^ m by rw [← pow_mul],
    mul_pow (-1 : ℂ), mul_pow (2 : ℂ), mul_pow ((2 : ℂ) ^ 2),
    show ((2 : ℂ) ^ 2) ^ m = (2 : ℂ) ^ (2 * m) by rw [← pow_mul],
    show (2 : ℂ) ^ (2 * m) = (2 : ℂ) * (2 : ℂ) ^ (2 * m - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))]

/-- Special value of `mzfDiag` at $s = 2$ (`\label{at-2}` and `\label{rmk-value-2}`):
$\zeta_r(2) = \frac{\pi^{2r}}{(2r+1)!}$. -/
theorem mzfDiag_two_eval (r : ℕ) :
    mzfDiag r 2 = (Real.pi : ℂ) ^ (2 * r) / ((2 * r + 1).factorial : ℂ) := by
  have hbell := congrArg (algebraMap ℚ ℂ) (expCompleteBellPoly_bernoulli_div_rat r)
  simp only [eq_ratCast] at hbell
  rw [map_expCompleteBellPoly_rat] at hbell
  push_cast at hbell
  rw [mzfDiag_def, expCompleteBellPoly_congr (y := fun m ↦
      ((-1 : ℂ) * (2 * (Real.pi : ℂ)) ^ 2) ^ m * (((m - 1).factorial : ℂ) *
        ((bernoulli (2 * m) : ℂ) / (2 * ((2 * m).factorial : ℂ)))))
      fun m hm _ ↦ by rw [riemannZeta_two_mul_nat_two hm]; ring,
    expCompleteBellPoly_pow_mul, mul_pow, ← pow_mul, hbell,
    show (-1 : ℂ) ^ r / (r.factorial : ℂ) * ((-1 : ℂ) ^ r * (2 * (Real.pi : ℂ)) ^ (2 * r) *
        ((r.factorial : ℂ) / (2 ^ (2 * r) * ((2 * r + 1).factorial : ℂ)))) =
      ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * ((r.factorial : ℂ) / (r.factorial : ℂ)) *
        ((2 : ℂ) ^ (2 * r) / (2 : ℂ) ^ (2 * r)) *
        ((Real.pi : ℂ) ^ (2 * r) / ((2 * r + 1).factorial : ℂ)) by rw [mul_pow]; ring,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)),
    div_self (pow_ne_zero _ two_ne_zero), mul_one, one_mul]

/-- Series form of `mzfDiag_two_eval`. -/
theorem mzfSeries_const_two_eval (r : ℕ) :
    mzfSeries (fun _ : Fin r ↦ 2) = (Real.pi : ℂ) ^ (2 * r) / ((2 * r + 1).factorial : ℂ) :=
  (mzfSeries_const_eq_mzfDiag r (by norm_num : 1 < (2 : ℂ).re)).trans (mzfDiag_two_eval r)

/-- Special value of `mzsfDiag` at $s = 2$:
$\zeta_r^\star(2) = \frac{(-1)^{r+1}(2^{2r} - 2) B_{2r} \pi^{2r}}{(2r)!}$. -/
theorem mzsfDiag_two_eval (r : ℕ) :
    mzsfDiag r 2 =
      (-1 : ℂ) ^ (r + 1) * ((2 : ℂ) ^ (2 * r) - 2) * (bernoulli (2 * r) : ℂ) *
        (Real.pi : ℂ) ^ (2 * r) / ((2 * r).factorial : ℂ) := by
  have hbell := congrArg (algebraMap ℚ ℂ) (expCompleteBellPoly_neg_bernoulli_div_rat r)
  simp only [eq_ratCast] at hbell
  rw [map_expCompleteBellPoly_rat] at hbell
  push_cast at hbell
  have hzpow : (2 : ℂ) ^ (2 * r) * (2 : ℂ) ^ (1 - (2 * r : ℤ)) = 2 := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_intCast, ← Complex.cpow_add _ _ two_ne_zero]
    push_cast; norm_num
  rw [mzsfDiag_def, expCompleteBellPoly_congr (y := fun m ↦
      ((-1 : ℂ) * (2 * (Real.pi : ℂ)) ^ 2) ^ m * (-(((m - 1).factorial : ℂ) *
        ((bernoulli (2 * m) : ℂ) / (2 * ((2 * m).factorial : ℂ))))))
      fun m hm _ ↦ by rw [riemannZeta_two_mul_nat_two hm]; ring,
    expCompleteBellPoly_pow_mul, mul_pow, ← pow_mul, hbell, mul_pow, pow_succ,
    show (1 : ℂ) / (r.factorial : ℂ) * ((-1 : ℂ) ^ r * ((2 : ℂ) ^ (2 * r) *
        (Real.pi : ℂ) ^ (2 * r)) * ((r.factorial : ℂ) * ((2 : ℂ) ^ (1 - (2 * r : ℤ)) - 1) *
        (bernoulli (2 * r) : ℂ) / ((2 * r).factorial : ℂ))) =
      (-1 : ℂ) ^ r * ((2 : ℂ) ^ (2 * r) * ((2 : ℂ) ^ (1 - (2 * r : ℤ)) - 1)) *
        (bernoulli (2 * r) : ℂ) * (Real.pi : ℂ) ^ (2 * r) *
        ((r.factorial : ℂ) / (r.factorial : ℂ)) / ((2 * r).factorial : ℂ) by ring,
    mul_sub, mul_one, hzpow, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))]
  ring

/-- Series form of `mzsfDiag_two_eval`. -/
theorem mzsfSeries_const_two_eval (r : ℕ) :
    mzsfSeries (fun _ : Fin r ↦ 2) =
      (-1 : ℂ) ^ (r + 1) * ((2 : ℂ) ^ (2 * r) - 2) * (bernoulli (2 * r) : ℂ) *
        (Real.pi : ℂ) ^ (2 * r) / ((2 * r).factorial : ℂ) :=
  (mzsfSeries_const_eq_mzsfDiag r (by norm_num : 1 < (2 : ℂ).re)).trans (mzsfDiag_two_eval r)

private lemma mzsfDiag_two_eq_bernoulliInv (m : ℕ) :
    mzsfDiag m 2 =
      (-1 : ℂ) ^ m * (2 : ℂ) ^ (2 * m) *
        ((((2 : ℚ) ^ (1 - (2 * m : ℤ)) - 1) * bernoulli (2 * m) / ((2 * m).factorial : ℚ) : ℚ) :
          ℂ) *
        (Real.pi : ℂ) ^ (2 * m) := by
  rw [mzsfDiag_two_eval m]; push_cast
  have hzpow : (2 : ℂ) ^ (2 * m) * (2 : ℂ) ^ (1 - (2 * m : ℤ)) = 2 := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_intCast, ← Complex.cpow_add _ _ two_ne_zero]
    push_cast; norm_num
  rw [pow_succ]
  calc (-1 : ℂ) ^ m * -1 * ((2 : ℂ) ^ (2 * m) - 2) * (bernoulli (2 * m) : ℂ) *
        (Real.pi : ℂ) ^ (2 * m) / ((2 * m).factorial : ℂ)
      = (-1 : ℂ) ^ m * ((2 : ℂ) ^ (2 * m) * ((2 : ℂ) ^ (1 - (2 * m : ℤ)) - 1)) *
          (bernoulli (2 * m) : ℂ) / ((2 * m).factorial : ℂ) * (Real.pi : ℂ) ^ (2 * m) := by
        rw [mul_sub ((2 : ℂ) ^ (2 * m)), mul_one, hzpow]; ring
    _ = _ := by ring

private lemma two_cpow_neg_mul_two (m : ℕ) :
    (2 : ℂ) ^ (-((m : ℂ) * 2)) = (((2 : ℚ) ^ (-(2 * m : ℤ)) : ℚ) : ℂ) := by
  rw [show -((m : ℂ) * 2) = ((-(2 * m : ℤ) : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast]
  push_cast; rfl

/-- Special value of `mtfDiag` at $s = 2$:
$t_r(2) = \frac{\pi^{2r}}{2^{2r}(2r)!}$. -/
theorem mtfDiag_two_eval (r : ℕ) :
    mtfDiag r 2 = (Real.pi : ℂ) ^ (2 * r) / ((2 : ℂ) ^ (2 * r) * ((2 * r).factorial : ℂ)) := by
  have hsum_C := congrArg (algebraMap ℚ ℂ)
    (sum_inv_two_mul_add_one_factorial_mul_bernoulliInv r)
  simp only [eq_ratCast] at hsum_C; push_cast at hsum_C
  rw [mtfDiag_eq_sum]
  have hterm : (∑ j ∈ Finset.range (r + 1),
      (-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (-((r - j : ℂ) * 2)) * mzfDiag j 2 * mzsfDiag (r - j) 2) =
      (Real.pi : ℂ) ^ (2 * r) *
        ∑ j ∈ Finset.range (r + 1),
          (1 / ((2 * j + 1).factorial : ℂ)) *
            (((2 : ℂ) ^ (1 - (2 * (r - j) : ℤ)) - 1) * (bernoulli (2 * (r - j)) : ℂ) /
              ((2 * (r - j)).factorial : ℂ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Nat.cast_sub hj_le, two_cpow_neg_mul_two (r - j), mzfDiag_two_eval j,
      mzsfDiag_two_eq_bernoulliInv (r - j)]
    have hpi : (Real.pi : ℂ) ^ (2 * j) * (Real.pi : ℂ) ^ (2 * (r - j)) =
        (Real.pi : ℂ) ^ (2 * r) := by
      rw [← pow_add, show 2 * j + 2 * (r - j) = 2 * (j + (r - j)) by ring, Nat.add_sub_of_le hj_le]
    have hrat_C : (-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (-(2 * ((r - j : ℕ) : ℤ))) *
        ((-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (2 * (r - j))) = 1 := by
      have h2 : (2 : ℂ) ^ (-(2 * ((r - j : ℕ) : ℤ))) * (2 : ℂ) ^ (2 * (r - j)) = 1 := by
        rw [← zpow_natCast (2 : ℂ) (2 * (r - j)), ← zpow_add₀ two_ne_zero]
        simp only [Nat.cast_mul, Nat.cast_ofNat, neg_add_cancel, zpow_zero]
      have hneg : (-1 : ℂ) ^ (r - j) * (-1 : ℂ) ^ (r - j) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination hneg + (-1 : ℂ) ^ (r - j) * (-1 : ℂ) ^ (r - j) * h2
    push_cast
    calc (-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (-(2 * ((r - j : ℕ) : ℤ))) *
          ((Real.pi : ℂ) ^ (2 * j) / ((2 * j + 1).factorial : ℂ)) *
          ((-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (2 * (r - j)) *
            (((2 : ℂ) ^ (1 - (2 * ((r - j : ℕ) : ℤ))) - 1) * (bernoulli (2 * (r - j)) : ℂ) /
              ((2 * (r - j)).factorial : ℂ)) * (Real.pi : ℂ) ^ (2 * (r - j)))
        = ((-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (-(2 * ((r - j : ℕ) : ℤ))) *
            ((-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (2 * (r - j)))) *
            ((Real.pi : ℂ) ^ (2 * j) * (Real.pi : ℂ) ^ (2 * (r - j))) *
            ((1 / ((2 * j + 1).factorial : ℂ)) *
              (((2 : ℂ) ^ (1 - (2 * ((r - j : ℕ) : ℤ))) - 1) * (bernoulli (2 * (r - j)) : ℂ) /
                ((2 * (r - j)).factorial : ℂ))) := by ring
      _ = _ := by rw [hrat_C, hpi, one_mul, Nat.cast_sub hj_le]
  rw [hterm, hsum_C]; ring

/-- Series form of `mtfDiag_two_eval`. -/
theorem mtfSeries_const_two_eval (r : ℕ) :
    mtfSeries (fun _ : Fin r ↦ 2) =
      (Real.pi : ℂ) ^ (2 * r) / ((2 : ℂ) ^ (2 * r) * ((2 * r).factorial : ℂ)) :=
  (mtfSeries_const_eq_mtfDiag r (by norm_num : 1 < (2 : ℂ).re)).trans (mtfDiag_two_eval r)

/-- Special value of `mtsfDiag` at $s = 2$ (repaired `\label{at-22}`):
$t_r^\star(2) = \frac{\pi^{2r}}{2^{2r}(2r)!} (-1)^r E_{2r}$. -/
theorem mtsfDiag_two_eval (r : ℕ) :
    mtsfDiag r 2 =
      (Real.pi : ℂ) ^ (2 * r) / ((2 : ℂ) ^ (2 * r) * ((2 * r).factorial : ℂ)) *
        (-1 : ℂ) ^ r * (eulerNumber (2 * r) : ℂ) := by
  have hsum_C := congrArg (algebraMap ℚ ℂ) (sum_half_inv_factorial_mul_bernoulliInv r)
  simp only [eq_ratCast] at hsum_C; push_cast at hsum_C
  rw [mtsfDiag_eq_sum]
  have hterm : (∑ j ∈ Finset.range (r + 1),
      (-1 : ℂ) ^ (r - j) * (2 : ℂ) ^ (-((r - j : ℂ) * 2)) * mzfDiag (r - j) 2 * mzsfDiag j 2) =
      (-1 : ℂ) ^ r * (Real.pi : ℂ) ^ (2 * r) *
        ∑ j ∈ Finset.range (r + 1),
          ((1 / 2 : ℂ) ^ (2 * (r - j)) * (1 / ((2 * (r - j) + 1).factorial : ℂ))) *
            ((2 : ℂ) ^ (2 * j) * (((2 : ℂ) ^ (1 - (2 * j : ℤ)) - 1) * (bernoulli (2 * j) : ℂ) /
              ((2 * j).factorial : ℂ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2 : (2 : ℂ) ^ (-((r - j : ℂ) * 2)) = (1 / 2 : ℂ) ^ (2 * (r - j)) := by
      rw [← Nat.cast_sub hj_le, two_cpow_neg_mul_two (r - j), Rat.cast_zpow, Rat.cast_ofNat,
        show (2 : ℤ) * ((r - j : ℕ) : ℤ) = ((2 * (r - j) : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_natCast, one_div_pow, one_div]
    rw [h2, mzfDiag_two_eval (r - j), mzsfDiag_two_eq_bernoulliInv j]
    have hpi : (Real.pi : ℂ) ^ (2 * (r - j)) * (Real.pi : ℂ) ^ (2 * j) =
        (Real.pi : ℂ) ^ (2 * r) := by
      rw [← pow_add, show 2 * (r - j) + 2 * j = 2 * ((r - j) + j) by ring, Nat.sub_add_cancel hj_le]
    have hneg : (-1 : ℂ) ^ (r - j) * (-1 : ℂ) ^ j = (-1 : ℂ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    push_cast
    calc (-1 : ℂ) ^ (r - j) * (1 / 2 : ℂ) ^ (2 * (r - j)) *
          ((Real.pi : ℂ) ^ (2 * (r - j)) / ((2 * (r - j) + 1).factorial : ℂ)) *
          ((-1 : ℂ) ^ j * (2 : ℂ) ^ (2 * j) *
            (((2 : ℂ) ^ (1 - (2 * (j : ℤ))) - 1) * (bernoulli (2 * j) : ℂ) /
              ((2 * j).factorial : ℂ)) * (Real.pi : ℂ) ^ (2 * j))
        = ((-1 : ℂ) ^ (r - j) * (-1 : ℂ) ^ j) *
            ((Real.pi : ℂ) ^ (2 * (r - j)) * (Real.pi : ℂ) ^ (2 * j)) *
            ((1 / 2 : ℂ) ^ (2 * (r - j)) * (1 / ((2 * (r - j) + 1).factorial : ℂ))) *
            ((2 : ℂ) ^ (2 * j) *
              (((2 : ℂ) ^ (1 - (2 * (j : ℤ))) - 1) * (bernoulli (2 * j) : ℂ) /
                ((2 * j).factorial : ℂ))) := by ring
      _ = _ := by rw [hneg, hpi]; ring
  rw [hterm, hsum_C]; ring

/-- Series form of `mtsfDiag_two_eval` (repaired `\label{at-22}`). -/
theorem mtsfSeries_const_two_eval (r : ℕ) :
    mtsfSeries (fun _ : Fin r ↦ 2) =
      (Real.pi : ℂ) ^ (2 * r) / ((2 : ℂ) ^ (2 * r) * ((2 * r).factorial : ℂ)) *
        (-1 : ℂ) ^ r * (eulerNumber (2 * r) : ℂ) :=
  (mtsfSeries_const_eq_mtsfDiag r (by norm_num : 1 < (2 : ℂ).re)).trans (mtsfDiag_two_eval r)

end TwoEvaluations

end Papers.arxiv_2603_27266
