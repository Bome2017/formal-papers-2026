module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28186.Defs
public import Papers.arxiv_2610_28186.LatticeFactorization

import Papers.arxiv_2610_28186.CoreCoordinates
import Papers.arxiv_2610_28186.SeriesTools
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Obstruction to Complete Euler-Factor Removal and Non-Unimodal Nine-Factor Slice

Formalization of Section 6.1 (Proposition `prop:global-obstruction`, Equation
`eq:global-obstruction`) and Remark `rem:nine-unimodality` of `arXiv:2610.28186`.

## Main declarations

- `coeff_thetaK_two_six_zero`, `coeff_thetaK_four_five_zero`, `coeff_thetaK_zero_three_zero`,
  `coeff_thetaK_two_two_zero`, `coeff_thetaK_two_zero_zero`: the five low-degree $u^0$-coefficients
  of $\Theta^{(k)}(u, q)$ entering Proposition `prop:global-obstruction`.
- `coeff_bareQuotientSeries_seven_zero_zero`: Equation `eq:global-obstruction`,
  $[q^7 u^0 z^0](\Omega(u, z, q) / [5]_z) = -4$.
- `le_nine_of_isNonnegUZQ_eulerDUZQ_pow_mul_quotientSeries`: Proposition `prop:global-obstruction`,
  if $D(q)^M \Psi(u, z, q) / [5]_z$ has nonnegative coefficients then $M \le 9$.
- `sliceP7`, `sliceP7_eq_fiveCyclotomic_mul`, `coeff_nineFactorSeries_seven_zero`, `sliceP7_eq`,
  `isNonnegLaurent_nineFactorSeries_seven_zero`, `invert_shifted_sliceP7`,
  `coeff_shifted_sliceP7_neg_one`, `coeff_shifted_sliceP7_zero`, `coeff_shifted_sliceP7_one`,
  `not_unimodal_shifted_sliceP7`: Remark `rem:nine-unimodality`, exact formula for
  $P_7(z) = [q^7 u^0](\Omega / D)$, nonnegativity of its quotient by $[5]_z$, symmetry of
  $z^{-2} P_7(z)$, and its central dip $107, 101, 107$.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 6.1
  (Proposition `prop:global-obstruction`, Equations `eq:global-obstruction` and `eq:bare-pairing`)
  and Remark `rem:nine-unimodality`.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial

/-! ### Low-degree coefficients of $S(u, q)$, $\Theta^{(k)}(u, q)$, and $D(q)^{-1}$ -/

private lemma coeff_thetaS_zero : thetaS.coeff 0 = 1 := by
  refine LaurentPolynomial.ext fun j ↦ ?_
  rw [coeff_coeff_thetaS, LaurentPolynomial.coeff_one]
  by_cases hj : j = 0
  · subst hj; simp
  · have hne : j * (2 * j - 1) ≠ (0 : ℤ) := fun h ↦ by
      rcases mul_eq_zero.mp h with h1 | h2 <;> omega
    simp [hj, hne]

private lemma coeff_thetaS_one : thetaS.coeff 1 = LaurentPolynomial.T 1 := by
  refine LaurentPolynomial.ext fun j ↦ ?_
  rw [coeff_coeff_thetaS, LaurentPolynomial.T_apply]
  by_cases hj : j = 1
  · subst hj; simp
  · have hne : j * (2 * j - 1) ≠ (1 : ℤ) := by
      rcases le_or_gt j 0 with h1 | h1
      · rcases le_or_gt j (-1) with h2 | h2 <;> nlinarith
      · have hj2 : 2 ≤ j := by omega
        nlinarith
    simp [show (1 : ℤ) ≠ j from fun h ↦ hj h.symm, hne]

private lemma coeff_thetaS_two : thetaS.coeff 2 = 0 := by
  refine LaurentPolynomial.ext fun j ↦ ?_
  rw [coeff_coeff_thetaS]
  have hne : j * (2 * j - 1) ≠ (2 : ℤ) := by
    rcases le_or_gt j 0 with h1 | h1
    · rcases le_or_gt j (-1) with h2 | h2 <;> nlinarith
    · rcases le_or_gt j 1 with h2 | h2 <;> nlinarith
  simp [hne]

private lemma coeff_thetaS_three : thetaS.coeff 3 = LaurentPolynomial.T (-1) := by
  refine LaurentPolynomial.ext fun j ↦ ?_
  rw [coeff_coeff_thetaS, LaurentPolynomial.T_apply]
  by_cases hj : j = -1
  · subst hj; simp
  · have hne : j * (2 * j - 1) ≠ (3 : ℤ) := by
      rcases le_or_gt j (-2) with h1 | h1
      · nlinarith
      · rcases le_or_gt j 1 with h2 | h2
        · have : j = 0 ∨ j = 1 := by omega
          rcases this with rfl | rfl <;> norm_num
        · nlinarith
    simp [show (-1 : ℤ) ≠ j from fun h ↦ hj h.symm, hne]

private lemma coeff_thetaS_four : thetaS.coeff 4 = 0 := by
  refine LaurentPolynomial.ext fun j ↦ ?_
  rw [coeff_coeff_thetaS]
  have hne : j * (2 * j - 1) ≠ (4 : ℤ) := by
    rcases le_or_gt j (-2) with h1 | h1
    · nlinarith
    · rcases le_or_gt j 1 with h2 | h2
      · have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl | rfl <;> norm_num
      · nlinarith
  simp [hne]

private lemma coeff_thetaS_five : thetaS.coeff 5 = 0 := by
  refine LaurentPolynomial.ext fun j ↦ ?_
  rw [coeff_coeff_thetaS]
  have hne : j * (2 * j - 1) ≠ (5 : ℤ) := by
    rcases le_or_gt j (-2) with h1 | h1
    · nlinarith
    · rcases le_or_gt j 1 with h2 | h2
      · have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl | rfl <;> norm_num
      · nlinarith
  simp [hne]

private lemma coeff_thetaS_six : thetaS.coeff 6 = LaurentPolynomial.T 2 := by
  refine LaurentPolynomial.ext fun j ↦ ?_
  rw [coeff_coeff_thetaS, LaurentPolynomial.T_apply]
  by_cases hj : j = 2
  · subst hj; simp
  · have hne : j * (2 * j - 1) ≠ (6 : ℤ) := by
      rcases le_or_gt j (-2) with h1 | h1
      · nlinarith
      · rcases le_or_gt j 2 with h2 | h2
        · have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
          rcases this with rfl | rfl | rfl <;> norm_num
        · nlinarith
    simp [show (2 : ℤ) ≠ j from fun h ↦ hj h.symm, hne]

private lemma coeff_thetaSInv_zero : thetaSInv.coeff 0 = 1 := by
  rw [thetaSInv_def, coeff_invertU, coeff_thetaS_zero, map_one]

private lemma coeff_thetaSInv_one : thetaSInv.coeff 1 = LaurentPolynomial.T (-1) := by
  rw [thetaSInv_def, coeff_invertU, coeff_thetaS_one, LaurentPolynomial.invert_T]

private lemma coeff_thetaSInv_two : thetaSInv.coeff 2 = 0 := by
  rw [thetaSInv_def, coeff_invertU, coeff_thetaS_two, map_zero]

private lemma coeff_thetaSInv_three : thetaSInv.coeff 3 = LaurentPolynomial.T 1 := by
  rw [thetaSInv_def, coeff_invertU, coeff_thetaS_three, LaurentPolynomial.invert_T, neg_neg]

private lemma coeff_thetaSInv_four : thetaSInv.coeff 4 = 0 := by
  rw [thetaSInv_def, coeff_invertU, coeff_thetaS_four, map_zero]

private lemma coeff_thetaSInv_five : thetaSInv.coeff 5 = 0 := by
  rw [thetaSInv_def, coeff_invertU, coeff_thetaS_five, map_zero]

private lemma coeff_thetaSInv_six : thetaSInv.coeff 6 = LaurentPolynomial.T (-2) := by
  rw [thetaSInv_def, coeff_invertU, coeff_thetaS_six, LaurentPolynomial.invert_T]

private def stepS (f : ℕ → ℤ → ℤ) (n : ℕ) (j : ℤ) : ℤ :=
  f n j +
    (if 1 ≤ n then f (n - 1) (j - 1) else 0) +
    (if 3 ≤ n then f (n - 3) (j + 1) else 0) +
    (if 6 ≤ n then f (n - 6) (j - 2) else 0)

private def stepSInv (f : ℕ → ℤ → ℤ) (n : ℕ) (j : ℤ) : ℤ :=
  f n j +
    (if 1 ≤ n then f (n - 1) (j + 1) else 0) +
    (if 3 ≤ n then f (n - 3) (j - 1) else 0) +
    (if 6 ≤ n then f (n - 6) (j + 2) else 0)

private def unitUQ (n : ℕ) (j : ℤ) : ℤ :=
  if n = 0 ∧ j = 0 then 1 else 0

private lemma coeff_mul_T_int (p : LaurentPolynomial ℤ) (m j : ℤ) :
    (p * LaurentPolynomial.T m).coeff j = p.coeff (j - m) := by
  rw [mul_comm, LaurentPolynomial.coeff_T_mul]

private lemma coeff_coeff_mul_thetaS_le_six (F : SeriesUQ) {n : ℕ} (hn : n ≤ 6) (j : ℤ) :
    ((F * thetaS).coeff n).coeff j = stepS (fun m u ↦ (F.coeff m).coeff u) n j := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    laurent_coeff_sum_eq]
  interval_cases n <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, Nat.reduceSub, coeff_thetaS_zero, coeff_thetaS_one,
      coeff_thetaS_two, coeff_thetaS_three, coeff_thetaS_four, coeff_thetaS_five,
      coeff_thetaS_six, mul_one, mul_zero, coeff_mul_T_int, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, stepS, Nat.reduceLeDiff, Nat.one_le_ofNat, ↓reduceIte,
      sub_neg_eq_add] <;>
    ring

private lemma coeff_coeff_mul_thetaSInv_le_six (F : SeriesUQ) {n : ℕ} (hn : n ≤ 6) (j : ℤ) :
    ((F * thetaSInv).coeff n).coeff j = stepSInv (fun m u ↦ (F.coeff m).coeff u) n j := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    laurent_coeff_sum_eq]
  interval_cases n <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, Nat.reduceSub, coeff_thetaSInv_zero, coeff_thetaSInv_one,
      coeff_thetaSInv_two, coeff_thetaSInv_three, coeff_thetaSInv_four, coeff_thetaSInv_five,
      coeff_thetaSInv_six, mul_one, mul_zero, coeff_mul_T_int, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, stepSInv, Nat.reduceLeDiff, Nat.one_le_ofNat, ↓reduceIte,
      sub_neg_eq_add] <;>
    ring

private lemma stepS_congr {f g : ℕ → ℤ → ℤ} {N : ℕ}
    (h : ∀ m ≤ N, ∀ u, f m u = g m u) {n : ℕ} (hn : n ≤ N) (j : ℤ) :
    stepS f n j = stepS g n j := by
  have h1 : (if 1 ≤ n then f (n - 1) (j - 1) else 0) =
      if 1 ≤ n then g (n - 1) (j - 1) else 0 := by
    split_ifs <;> [exact h _ (by omega) _; rfl]
  have h3 : (if 3 ≤ n then f (n - 3) (j + 1) else 0) =
      if 3 ≤ n then g (n - 3) (j + 1) else 0 := by
    split_ifs <;> [exact h _ (by omega) _; rfl]
  have h6 : (if 6 ≤ n then f (n - 6) (j - 2) else 0) =
      if 6 ≤ n then g (n - 6) (j - 2) else 0 := by
    split_ifs <;> [exact h _ (by omega) _; rfl]
  simp only [stepS, h n hn j, h1, h3, h6]

private lemma stepSInv_congr {f g : ℕ → ℤ → ℤ} {N : ℕ}
    (h : ∀ m ≤ N, ∀ u, f m u = g m u) {n : ℕ} (hn : n ≤ N) (j : ℤ) :
    stepSInv f n j = stepSInv g n j := by
  have h1 : (if 1 ≤ n then f (n - 1) (j + 1) else 0) =
      if 1 ≤ n then g (n - 1) (j + 1) else 0 := by
    split_ifs <;> [exact h _ (by omega) _; rfl]
  have h3 : (if 3 ≤ n then f (n - 3) (j - 1) else 0) =
      if 3 ≤ n then g (n - 3) (j - 1) else 0 := by
    split_ifs <;> [exact h _ (by omega) _; rfl]
  have h6 : (if 6 ≤ n then f (n - 6) (j + 2) else 0) =
      if 6 ≤ n then g (n - 6) (j + 2) else 0 := by
    split_ifs <;> [exact h _ (by omega) _; rfl]
  simp only [stepSInv, h n hn j, h1, h3, h6]

private lemma coeff_coeff_thetaS_pow_le_six (a : ℕ) {n : ℕ} (hn : n ≤ 6) (j : ℤ) :
    ((thetaS ^ a).coeff n).coeff j = stepS^[a] unitUQ n j := by
  induction a generalizing n j with
  | zero =>
    rw [pow_zero, Function.iterate_zero_apply, PowerSeries.coeff_one]
    by_cases hn0 : n = 0 <;> by_cases hj0 : j = 0 <;>
      simp [hn0, hj0, unitUQ, LaurentPolynomial.coeff_one]
  | succ a ih =>
    rw [pow_succ, Function.iterate_succ_apply', coeff_coeff_mul_thetaS_le_six _ hn]
    exact stepS_congr (fun m hm u ↦ ih hm u) hn j

private lemma coeff_coeff_thetaS_pow_mul_thetaSInv_pow_le_six (a b : ℕ) {n : ℕ}
    (hn : n ≤ 6) (j : ℤ) :
    ((thetaS ^ a * thetaSInv ^ b).coeff n).coeff j =
      stepSInv^[b] (stepS^[a] unitUQ) n j := by
  induction b generalizing n j with
  | zero =>
    rw [pow_zero, mul_one, Function.iterate_zero_apply]
    exact coeff_coeff_thetaS_pow_le_six a hn j
  | succ b ih =>
    rw [pow_succ, ← mul_assoc, Function.iterate_succ_apply',
      coeff_coeff_mul_thetaSInv_le_six _ hn]
    exact stepSInv_congr (fun m hm u ↦ ih hm u) hn j

private lemma coeff_coeff_thetaK_le_six (k : ℕ) {n : ℕ} (hn : n ≤ 6) (j : ℤ) :
    ((thetaK k).coeff n).coeff j =
      stepSInv^[k] (stepS^[5 - k] unitUQ) n (j - ((k : ℤ) / 2 - 1)) := by
  rw [thetaK_def, thetaU_def, mul_assoc, PowerSeries.coeff_C_mul, LaurentPolynomial.coeff_T_mul]
  exact coeff_coeff_thetaS_pow_mul_thetaSInv_pow_le_six (5 - k) k hn _

/-- Scalar coefficient $[q^6 u^0] \Theta^{(2)} = 12$ (Proposition `prop:global-obstruction`). -/
theorem coeff_thetaK_two_six_zero : ((thetaK 2).coeff 6).coeff 0 = 12 := by
  rw [coeff_coeff_thetaK_le_six 2 (by omega)]; decide

/-- Scalar coefficient $[q^5 u^0] \Theta^{(4)} = 12$ (Proposition `prop:global-obstruction`). -/
theorem coeff_thetaK_four_five_zero : ((thetaK 4).coeff 5).coeff 0 = 12 := by
  rw [coeff_coeff_thetaK_le_six 4 (by omega)]; decide

/-- Scalar coefficient $[q^3 u^0] \Theta^{(0)} = 0$ (Proposition `prop:global-obstruction`). -/
theorem coeff_thetaK_zero_three_zero : ((thetaK 0).coeff 3).coeff 0 = 0 := by
  rw [coeff_coeff_thetaK_le_six 0 (by omega)]; decide

/-- Scalar coefficient $[q^2 u^0] \Theta^{(2)} = 6$ (Proposition `prop:global-obstruction`). -/
theorem coeff_thetaK_two_two_zero : ((thetaK 2).coeff 2).coeff 0 = 6 := by
  rw [coeff_coeff_thetaK_le_six 2 (by omega)]; decide

/-- Scalar coefficient $[q^0 u^0] \Theta^{(2)} = 1$ (Proposition `prop:global-obstruction`). -/
theorem coeff_thetaK_two_zero_zero : ((thetaK 2).coeff 0).coeff 0 = 1 := by
  rw [coeff_coeff_thetaK_le_six 2 (by omega)]; decide

private lemma coeff_eulerE_low :
    eulerE.coeff 0 = 1 ∧ eulerE.coeff 1 = -1 ∧ eulerE.coeff 2 = -1 ∧ eulerE.coeff 3 = 0 := by
  have hpen : ∀ (k : ℤ) (n : ℕ) (v : ℤ), 2 * (n : ℤ) = k * (3 * k - 1) →
      (k.negOnePow : ℤ) = v → eulerE.coeff n = v := fun k n v h hv ↦ by
    have hp : pentagonal k = n := by have := two_mul_natCast_pentagonal k; omega
    rw [← hp, eulerE_def, PowerSeries.coeff_pentagonalSeries_pentagonal (R := ℤ) k, hv, Int.cast_id]
  have h3 : eulerE.coeff 3 = 0 := by
    rw [eulerE_def]
    refine PowerSeries.coeff_pentagonalSeries_eq_zero (R := ℤ) fun ⟨k, hk⟩ ↦ ?_
    have h2 : (6 : ℤ) = k * (3 * k - 1) := by
      have := two_mul_natCast_pentagonal k; rw [hk] at this; exact this
    have hlo : -2 ≤ k := by nlinarith
    have hhi : k ≤ 2 := by nlinarith
    interval_cases k <;> norm_num at h2
  exact ⟨hpen 0 0 1 (by decide) (by decide), hpen 1 1 (-1) (by decide) (by decide),
    hpen (-1) 2 (-1) (by decide) (by decide), h3⟩

private lemma coeff_eulerEInv_low :
    eulerEInv.coeff 0 = 1 ∧ eulerEInv.coeff 1 = 1 ∧
      eulerEInv.coeff 2 = 2 ∧ eulerEInv.coeff 3 = 3 := by
  have hmul : ∀ n : ℕ, (eulerE * eulerEInv).coeff n = if n = 0 then 1 else 0 := fun n ↦ by
    rw [eulerE_mul_eulerEInv, PowerSeries.coeff_one]
  have h0 : eulerEInv.coeff 0 = 1 := by
    have h := hmul 0
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      coeff_eulerE_low.1, one_mul] at h
    simpa using h
  have h1 : eulerEInv.coeff 1 = 1 := by
    have h := hmul 1
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_eulerE_low, h0] at h
    linarith
  have h2 : eulerEInv.coeff 2 = 2 := by
    have h := hmul 2
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_eulerE_low, h0, h1] at h
    linarith
  have h3 : eulerEInv.coeff 3 = 3 := by
    have h := hmul 3
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, coeff_eulerE_low, h0, h1, h2] at h
    linarith
  exact ⟨h0, h1, h2, h3⟩

private lemma coeff_eulerDInv_low :
    eulerDInv.coeff 0 = 1 ∧ eulerDInv.coeff 1 = 0 ∧ eulerDInv.coeff 2 = 1 ∧
      eulerDInv.coeff 3 = 0 ∧ eulerDInv.coeff 4 = 2 ∧ eulerDInv.coeff 5 = 0 ∧
      eulerDInv.coeff 6 = 3 ∧ eulerDInv.coeff 7 = 0 := by
  have he : ∀ m : ℕ, eulerDInv.coeff (2 * m) = eulerEInv.coeff m := fun m ↦ by
    rw [eulerDInv_def, PowerSeries.coeff_expand_mul]
  have hodd : ∀ m : ℕ, eulerDInv.coeff (2 * m + 1) = 0 := fun m ↦ by
    rw [eulerDInv_def]
    exact PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega)
  exact ⟨by simpa using (he 0).trans coeff_eulerEInv_low.1, hodd 0,
    (he 1).trans coeff_eulerEInv_low.2.1, hodd 1,
    (he 2).trans coeff_eulerEInv_low.2.2.1, hodd 2,
    (he 3).trans coeff_eulerEInv_low.2.2.2, hodd 3⟩

private def stepDInv (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f n +
    (if 2 ≤ n then f (n - 2) else 0) +
    (if 4 ≤ n then 2 * f (n - 4) else 0) +
    (if 6 ≤ n then 3 * f (n - 6) else 0)

private lemma coeff_coeff_mul_eulerDInvUQ_le_seven (F : SeriesUQ) {n : ℕ}
    (hn : n ≤ 7) (j : ℤ) :
    ((F * eulerDInvUQ).coeff n).coeff j = stepDInv (fun m ↦ (F.coeff m).coeff j) n := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := coeff_eulerDInv_low
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    laurent_coeff_sum_eq]
  interval_cases n <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, Nat.reduceSub, eulerDInvUQ_def, coeff_liftZToUQ,
      h0, h1, h2, h3, h4, h5, h6, h7, mul_comm _ (LaurentPolynomial.C _),
      LaurentPolynomial.coeff_C_mul, stepDInv, Nat.reduceLeDiff, ↓reduceIte] <;>
    ring

private def thetaKDU0 (k d : ℕ) : ℤ :=
  match k, d with
  | 0, 1 => 5
  | 0, 3 => 5
  | 0, 5 => 40
  | 2, 0 => 1
  | 2, 2 => 7
  | 2, 4 => 19
  | 2, 6 => 38
  | 4, 1 => 4
  | 4, 3 => 11
  | 4, 5 => 27
  | _, _ => 0

private lemma coeff_coeff_thetaK_mul_eulerDInvUQ_zero {k d : ℕ}
    (hk : k = 0 ∨ k = 2 ∨ k = 4) (hd : d ≤ 6) :
    ((thetaK k * eulerDInvUQ).coeff d).coeff 0 = thetaKDU0 k d := by
  rw [coeff_coeff_mul_eulerDInvUQ_le_seven _ (by omega)]
  have htk : ∀ m ≤ 6, ((thetaK k).coeff m).coeff 0 =
      stepSInv^[k] (stepS^[5 - k] unitUQ) m (0 - ((k : ℤ) / 2 - 1)) := fun m hm ↦
    coeff_coeff_thetaK_le_six k hm 0
  rcases hk with rfl | rfl | rfl <;>
    interval_cases d <;>
    simp only [stepDInv, thetaKDU0, Nat.reduceLeDiff, Nat.reduceSub, ↓reduceIte] <;>
    (repeat rw [htk _ (by decide)]) <;>
    decide

/-! ### Coefficient extraction for paired lattice-sum terms -/

private lemma coeffQU_X_pow_mul_liftUQ_mul_liftLaurentZ (d n : ℕ) (j : ℤ)
    (F : SeriesUQ) (p : LaurentPolynomial ℤ) :
    coeffQU n j (PowerSeries.X ^ d * (liftUQToUZQ F * liftLaurentZToUZQ p)) =
      LaurentPolynomial.C (if d ≤ n then (F.coeff (n - d)).coeff j else 0) * p := by
  have hrearr :
      PowerSeries.X ^ d * (liftUQToUZQ F * liftLaurentZToUZQ p) =
        liftLaurentZToUZQ p * liftUQToUZQ (PowerSeries.X ^ d * F) := by
    rw [map_mul, map_pow, liftUQToUZQ_X]; ring
  rw [hrearr, coeffQU_liftLaurentZToUZQ_mul, coeffQU_def, coeff_liftUQToUZQ, coeff_laurentUToUZ,
    PowerSeries.coeff_X_pow_mul', mul_comm]
  split_ifs <;> simp

private lemma coeff_T_mul_geomZ5 (L : ℤ) (s : ℕ) (k : ℤ) :
    (LaurentPolynomial.T L * geomZ5 s).coeff k =
      ∑ v ∈ Finset.range s, if L + 5 * (v : ℤ) = k then 1 else 0 := by
  rw [geomZ5_def, Finset.mul_sum, laurent_coeff_sum_eq]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← LaurentPolynomial.T_add, LaurentPolynomial.T_apply]

private lemma coeff_T_mul_geomZ5_eq_zero_of_forall_ne {L : ℤ} {s : ℕ} {k : ℤ}
    (h : ∀ v < s, L + 5 * (v : ℤ) ≠ k) :
    (LaurentPolynomial.T L * geomZ5 s).coeff k = 0 := by
  rw [coeff_T_mul_geomZ5]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  simp [h v (Finset.mem_range.mp hv)]

/-! ### Proposition `prop:global-obstruction`: obstruction to ten-factor positivity -/

private def obsB1 : LatticeA := ⟨![0, 0, 0, 0, 1], by decide⟩
private def obsB2 : LatticeA := ⟨![1, -1, -1, 1, 1], by decide⟩
private def obsB3 : LatticeA := ⟨![0, -2, 0, 1, 2], by decide⟩
private def obsB4 : LatticeA := ⟨![1, 0, -2, 0, 2], by decide⟩

private lemma latticeA_ext5 {a b : LatticeA}
    (h0 : a.1 0 = b.1 0) (h1 : a.1 1 = b.1 1) (h2 : a.1 2 = b.1 2)
    (h3 : a.1 3 = b.1 3) (h4 : a.1 4 = b.1 4) : a = b := by
  apply Subtype.ext
  ext i
  fin_cases i <;> assumption

private lemma coord_le_two_of_quadQ_le_seven {a : LatticeA} (hQ : quadQ a.1 ≤ 7) (i : Fin 5) :
    -2 ≤ a.1 i ∧ a.1 i ≤ 2 := by
  have hsq := coordinate_bound_sq a i
  have hle : (5 * a.1 i - 1) ^ 2 ≤ 140 := by linarith
  constructor <;> nlinarith

private lemma obstruction_vectors_complete {b : LatticeA} (hQ : quadQ b.1 ≤ 7)
    (hb4 : 0 < b.1 4) {v : ℕ} (hv_lt : v < (b.1 4).toNat)
    (hv_eq : linL (rotRho b.1) + 5 * (v : ℤ) = 0) :
    b = obsB1 ∨ b = obsB2 ∨ b = obsB3 ∨ b = obsB4 := by
  have hb4_le : b.1 4 ≤ 2 := (coord_le_two_of_quadQ_le_seven hQ 4).2
  have hsum := b.2
  rw [Fin.sum_univ_five] at hsum
  rw [linL_eq_sum, rotRho_one, rotRho_two, rotRho_three, rotRho_four] at hv_eq
  set y : ℤ := b.1 2
  set w : ℤ := b.1 3
  set s : ℤ := b.1 4
  have hb0 : b.1 0 = 2 - 2 * s + 5 * (v : ℤ) + y + 2 * w := by linarith
  have hb1 : b.1 1 = s - 1 - 5 * (v : ℤ) - 2 * y - 3 * w := by linarith
  have h40Q : 40 * quadQ b.1 ≤ 280 := by linarith
  have hQsum :
      quadQ b.1 =
        (b.1 0 ^ 2 - b.1 0 * b.1 1) + (b.1 1 ^ 2 - b.1 1 * y) + (y ^ 2 - y * w) +
          (w ^ 2 - w * s) + (s ^ 2 - s * b.1 0) :=
    quadQ_eq_sum b.1
  have hs_cases : s = 1 ∨ s = 2 := by omega
  rcases hs_cases with hs1 | hs2
  · have hv0 : v = 0 := by omega
    subst hv0
    have hsq : 40 * quadQ b.1 = (20 * y + 25 * w - 1) ^ 2 + 175 * w ^ 2 - 70 * w + 39 := by
      rw [hQsum, hb0, hb1, hs1]; simp only [Nat.cast_zero]; ring
    have hw_bound : 175 * w ^ 2 - 70 * w + 39 ≤ 280 := by
      nlinarith only [h40Q, hsq, sq_nonneg (20 * y + 25 * w - 1)]
    have hw_cases : w = 0 ∨ w = 1 := by
      have hw_lo : -1 < w := by nlinarith only [hw_bound]
      have hw_hi : w < 2 := by nlinarith only [hw_bound]
      omega
    rcases hw_cases with hw0 | hw1
    · have hy0 : y = 0 := by
        have hle : (20 * y - 1) ^ 2 ≤ 241 := by rw [hw0] at hsq; nlinarith only [h40Q, hsq]
        have hlo : -1 < y := by nlinarith only [hle]
        have hhi : y < 1 := by nlinarith only [hle]
        omega
      left
      exact latticeA_ext5 (by rw [hb0, hs1, hy0, hw0]; rfl)
        (by rw [hb1, hs1, hy0, hw0]; rfl) hy0 hw0 hs1
    · have hy1 : y = -1 := by
        have hle : (20 * y + 24) ^ 2 ≤ 136 := by rw [hw1] at hsq; nlinarith only [h40Q, hsq]
        have hlo : -2 < y := by nlinarith only [hle]
        have hhi : y < 0 := by nlinarith only [hle]
        omega
      right; left
      exact latticeA_ext5 (by rw [hb0, hs1, hy1, hw1]; rfl)
        (by rw [hb1, hs1, hy1, hw1]; rfl) hy1 hw1 hs1
  · have hv_cases : v = 0 ∨ v = 1 := by omega
    rcases hv_cases with rfl | rfl
    · have hsq : 40 * quadQ b.1 = (20 * y + 25 * w - 16) ^ 2 + 175 * w ^ 2 - 320 * w + 344 := by
        rw [hQsum, hb0, hb1, hs2]; simp only [Nat.cast_zero]; ring
      have hw_bound : 175 * w ^ 2 - 320 * w + 344 ≤ 280 := by
        nlinarith only [h40Q, hsq, sq_nonneg (20 * y + 25 * w - 16)]
      have hw1 : w = 1 := by
        have hw_lo : 0 < w := by nlinarith only [hw_bound]
        have hw_hi : w < 2 := by nlinarith only [hw_bound]
        omega
      have hy0 : y = 0 := by
        have hle : (20 * y + 9) ^ 2 ≤ 81 := by rw [hw1] at hsq; nlinarith only [h40Q, hsq]
        have hlo : -1 < y := by nlinarith only [hle]
        have hhi : y < 1 := by nlinarith only [hle]
        omega
      right; right; left
      exact latticeA_ext5 (by rw [hb0, hs2, hy0, hw1]; rfl)
        (by rw [hb1, hs2, hy0, hw1]; rfl) hy0 hw1 hs2
    · have hsq : 40 * quadQ b.1 = (20 * y + 25 * w + 34) ^ 2 + 175 * w ^ 2 + 180 * w + 244 := by
        rw [hQsum, hb0, hb1, hs2]; simp only [Nat.cast_one]; ring
      have hw_bound : 175 * w ^ 2 + 180 * w + 244 ≤ 280 := by
        nlinarith only [h40Q, hsq, sq_nonneg (20 * y + 25 * w + 34)]
      have hw_cases : w = -1 ∨ w = 0 := by
        have hw_lo : -2 < w := by nlinarith only [hw_bound]
        have hw_hi : w < 1 := by nlinarith only [hw_bound]
        omega
      rcases hw_cases with hw1 | hw0
      · have hle : (20 * y + 9) ^ 2 ≤ 41 := by rw [hw1] at hsq; nlinarith only [h40Q, hsq]
        have hy_split : y ≤ -1 ∨ 0 ≤ y := by omega
        rcases hy_split with h1 | h1 <;> nlinarith only [hle, h1]
      · have hy2 : y = -2 := by
          have hle : (20 * y + 34) ^ 2 ≤ 36 := by rw [hw0] at hsq; nlinarith only [h40Q, hsq]
          have hlo : -3 < y := by nlinarith only [hle]
          have hhi : y < -1 := by nlinarith only [hle]
          omega
        right; right; right
        exact latticeA_ext5 (by rw [hb0, hs2, hy2, hw0]; rfl)
          (by rw [hb1, hs2, hy2, hw0]; rfl) hy2 hw0 hs2

private lemma obs_quadQ :
    quadQ obsB1.1 = 1 ∧ quadQ obsB2.1 = 4 ∧ quadQ obsB3.1 = 7 ∧ quadQ obsB4.1 = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [quadQ_eq_sum]; decide)

private lemma obs_negSignCount :
    negSignCount obsB1.1 = 2 ∧ negSignCount (invT obsB1.1) = 4 ∧
      negSignCount obsB2.1 = 0 ∧ negSignCount (invT obsB2.1) = 2 ∧
      negSignCount obsB3.1 = 2 ∧ negSignCount (invT obsB3.1) = 2 ∧
      negSignCount obsB4.1 = 2 ∧ negSignCount (invT obsB4.1) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [negSignCount_def, Finset.card_filter, Fin.sum_univ_five];
      simp only [obsB1, obsB2, obsB3, obsB4, edgeSign_def, invT_def]; decide)

private lemma obs_linL_rotRho :
    linL (rotRho obsB1.1) = 0 ∧ linL (rotRho obsB2.1) = 0 ∧
      linL (rotRho obsB3.1) = 0 ∧ linL (rotRho obsB4.1) = -5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [linL_eq_sum, rotRho_one, rotRho_two, rotRho_three, rotRho_four]; decide)

private lemma obs_pairedDiff_term (b : LatticeA) (hb4 : 0 < b.1 4) :
    ((pairedDiff b).coeff (7 - (quadQ b.1).toNat)).coeff 0 =
      ((thetaK (negSignCount b.1)).coeff (7 - (quadQ b.1).toNat)).coeff 0 -
        (if (b.1 4).toNat ≤ 7 - (quadQ b.1).toNat then
          ((thetaK (negSignCount (invT b.1))).coeff (7 - (quadQ b.1).toNat - (b.1 4).toNat)).coeff 0
        else 0) := by
  rw [pairedDiff_of_pos hb4, map_sub, PowerSeries.coeff_X_pow_mul', AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, thetaOfA_def, thetaOfA_def]
  split_ifs <;> simp

/-- **Equation `eq:global-obstruction`** (Proposition `prop:global-obstruction`):
$[q^7 u^0 z^0](\Omega(u, z, q) / [5]_z) = -4$. -/
theorem coeff_bareQuotientSeries_seven_zero_zero :
    (((bareQuotientSeries.coeff 7).coeff 0).coeff 0) = -4 := by
  rw [bareQuotientSeries_eq_paired, coeff_latticeSeries, laurent_coeff_sum_eq,
    laurent_coeff_sum_eq]
  obtain ⟨hq1, hq2, hq3, hq4⟩ := obs_quadQ
  let S : Finset LatticeA := {obsB1, obsB2, obsB3, obsB4}
  have hsub : S ⊆ latticeABox 7 := by
    intro b hb
    rw [mem_latticeABox_iff]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> omega
  rw [← Finset.sum_subset hsub]
  · have h12 : obsB1 ≠ obsB2 := fun h ↦ by
      have := congrArg (fun a : LatticeA ↦ a.1 0) h; simp [obsB1, obsB2] at this
    have h13 : obsB1 ≠ obsB3 := fun h ↦ by
      have := congrArg (fun a : LatticeA ↦ a.1 4) h; simp [obsB1, obsB3] at this
    have h14 : obsB1 ≠ obsB4 := fun h ↦ by
      have := congrArg (fun a : LatticeA ↦ a.1 4) h; simp [obsB1, obsB4] at this
    have h23 : obsB2 ≠ obsB3 := fun h ↦ by
      have := congrArg (fun a : LatticeA ↦ a.1 4) h; simp [obsB2, obsB3] at this
    have h24 : obsB2 ≠ obsB4 := fun h ↦ by
      have := congrArg (fun a : LatticeA ↦ a.1 4) h; simp [obsB2, obsB4] at this
    have h34 : obsB3 ≠ obsB4 := fun h ↦ by
      have := congrArg (fun a : LatticeA ↦ a.1 0) h; simp [obsB3, obsB4] at this
    have heval : ∀ b : LatticeA, quadQ b.1 ≤ 7 → 0 < b.1 4 →
        (((PowerSeries.X ^ (quadQ b.1).toNat *
            (if 0 < b.1 4 then
              liftUQToUZQ (pairedDiff b) *
                liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat)
            else 0)).coeff 7).coeff 0).coeff 0 =
          ((pairedDiff b).coeff (7 - (quadQ b.1).toNat)).coeff 0 *
            (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat).coeff 0 := by
      intro b hQ hb4
      simp only [hb4, ↓reduceIte]
      rw [← coeffQU_def, coeffQU_X_pow_mul_liftUQ_mul_liftLaurentZ,
        LaurentPolynomial.coeff_C_mul]
      have hle : (quadQ b.1).toNat ≤ 7 := by have := one_le_quadQ b; omega
      simp [hle]
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h14, h23,
      h24, h34, or_self, not_false_eq_true, Finset.sum_singleton]
    obtain ⟨hk1, hk1', hk2, hk2', hk3, hk3', hk4, hk4'⟩ := obs_negSignCount
    obtain ⟨hl1, hl2, hl3, hl4⟩ := obs_linL_rotRho
    rw [heval obsB1 (by omega) (by decide), heval obsB2 (by omega) (by decide),
      heval obsB3 (by omega) (by decide), heval obsB4 (by omega) (by decide)]
    rw [obs_pairedDiff_term obsB1 (by decide), obs_pairedDiff_term obsB2 (by decide),
      obs_pairedDiff_term obsB3 (by decide), obs_pairedDiff_term obsB4 (by decide)]
    have hz1 :
        (LaurentPolynomial.T (linL (rotRho obsB1.1)) * geomZ5 (obsB1.1 4).toNat).coeff 0 = 1 := by
      rw [hl1, coeff_T_mul_geomZ5]; decide
    have hz2 :
        (LaurentPolynomial.T (linL (rotRho obsB2.1)) * geomZ5 (obsB2.1 4).toNat).coeff 0 = 1 := by
      rw [hl2, coeff_T_mul_geomZ5]; decide
    have hz3 :
        (LaurentPolynomial.T (linL (rotRho obsB3.1)) * geomZ5 (obsB3.1 4).toNat).coeff 0 = 1 := by
      rw [hl3, coeff_T_mul_geomZ5]; decide
    have hz4 :
        (LaurentPolynomial.T (linL (rotRho obsB4.1)) * geomZ5 (obsB4.1 4).toNat).coeff 0 = 1 := by
      rw [hl4, coeff_T_mul_geomZ5]; decide
    have hb4_1 : (obsB1.1 4).toNat = 1 := by decide
    have hb4_2 : (obsB2.1 4).toNat = 1 := by decide
    have hb4_3 : (obsB3.1 4).toNat = 2 := by decide
    have hb4_4 : (obsB4.1 4).toNat = 2 := by decide
    rw [hz1, hz2, hz3, hz4, hq1, hq2, hq3, hq4, hk1, hk1', hk2, hk2', hk3, hk3', hk4, hk4',
      hb4_1, hb4_2, hb4_3, hb4_4]
    simp only [show (1 : ℤ).toNat = 1 by rfl, show (4 : ℤ).toNat = 4 by rfl,
      show (7 : ℤ).toNat = 7 by rfl, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte, mul_one,
      sub_zero]
    rw [coeff_thetaK_two_six_zero, coeff_thetaK_four_five_zero, coeff_thetaK_zero_three_zero,
      coeff_thetaK_two_two_zero, coeff_thetaK_two_zero_zero]
    norm_num
  · intro b hb hnotS
    rw [mem_latticeABox_iff] at hb
    by_cases hb4 : 0 < b.1 4
    · simp only [hb4, ↓reduceIte]
      rw [← coeffQU_def, coeffQU_X_pow_mul_liftUQ_mul_liftLaurentZ,
        LaurentPolynomial.coeff_C_mul]
      have hzero :
          (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat).coeff 0 = 0 := by
        refine coeff_T_mul_geomZ5_eq_zero_of_forall_ne fun v hv heq ↦ ?_
        have hmem := obstruction_vectors_complete hb hb4 hv heq
        apply hnotS
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        exact hmem
      rw [hzero, mul_zero]
    · simp [hb4]

/-- **Proposition `prop:global-obstruction`**: if $M \in \mathbb{N}$ and
$D(q)^M \Psi(u, z, q) / [5]_z$ has nonnegative coefficients, then $M \le 9$. -/
theorem le_nine_of_isNonnegUZQ_eulerDUZQ_pow_mul_quotientSeries {M : ℕ}
    (hM : IsNonnegUZQ (eulerDUZQ ^ M * quotientSeries)) : M ≤ 9 := by
  by_contra hgt
  have h10 : 10 ≤ M := by omega
  have hMpow : eulerDUZQ ^ M = eulerDUZQ ^ 10 * eulerDUZQ ^ (M - 10) := by
    rw [← pow_add, show 10 + (M - 10) = M by omega]
  have hbare :
      bareQuotientSeries = (eulerDUZQ ^ M * quotientSeries) * eulerDInvUZQ ^ (M - 10) := by
    rw [quotientSeries_def, hMpow]
    calc bareQuotientSeries
        = bareQuotientSeries * (eulerDUZQ * eulerDInvUZQ) ^ 10 *
            (eulerDUZQ * eulerDInvUZQ) ^ (M - 10) := by
            rw [eulerDUZQ_mul_eulerDInvUZQ, one_pow, one_pow, mul_one, mul_one]
      _ = eulerDUZQ ^ 10 * eulerDUZQ ^ (M - 10) *
            (bareQuotientSeries * eulerDInvUZQ ^ 10) * eulerDInvUZQ ^ (M - 10) := by
            rw [mul_pow, mul_pow]; ring
  have hnn : IsNonnegUZQ bareQuotientSeries := by
    rw [hbare]
    exact isNonnegUZQ_mul hM (isNonnegUZQ_pow isNonnegUZQ_eulerDInvUZQ (M - 10))
  have hge := isNonnegUZQ_iff.mp hnn 7 0 0
  rw [coeffQUZ_def, coeff_bareQuotientSeries_seven_zero_zero] at hge
  omega

/-! ### Remark `rem:nine-unimodality`: non-unimodal nine-factor slice $P_7(z)$ -/

/-- The nine-factor slice numerator $P_7(z) = [q^7 u^0](\Omega(u, z, q) / D(q))$
(Remark `rem:nine-unimodality`). -/
noncomputable def sliceP7 : LaurentPolynomial ℤ :=
  ((tenCoreSeries * eulerDInvUZQ).coeff 7).coeff 0

/-- Definitional formula for `sliceP7`. -/
lemma sliceP7_def : sliceP7 = ((tenCoreSeries * eulerDInvUZQ).coeff 7).coeff 0 := by rfl

/-- Factorization of $P_7(z)$ by $[5]_z$: $P_7(z) = [5]_z \, [q^7 u^0] \mathcal{G}_9(u, z, q)$. -/
theorem sliceP7_eq_fiveCyclotomic_mul :
    sliceP7 = fiveCyclotomic * ((nineFactorSeries.coeff 7).coeff 0) := by
  rw [sliceP7_def, ← coeffQU_def, ← fiveCyclotomic_mul_bareQuotientSeries, mul_assoc,
    ← nineFactorSeries_def, coeffQU_liftLaurentZToUZQ_mul, coeffQU_def]

private def quadQ5 (a0 a1 a2 a3 a4 : ℤ) : ℤ :=
  (a0 ^ 2 - a0 * a1) + (a1 ^ 2 - a1 * a2) + (a2 ^ 2 - a2 * a3) +
    (a3 ^ 2 - a3 * a4) + (a4 ^ 2 - a4 * a0)

private def negSignCount5 (a0 a1 a2 a3 a4 : ℤ) : ℕ :=
  (if (a0 + a1) % 2 = 0 then 0 else 1) +
    (if (a1 + a2) % 2 = 0 then 0 else 1) +
    (if (a2 + a3) % 2 = 0 then 0 else 1) +
    (if (a3 + a4) % 2 = 0 then 0 else 1) +
    (if (a4 + a0) % 2 = 0 then 0 else 1)

private def linLRho5 (a0 a1 a2 a3 : ℤ) : ℤ :=
  a0 + 2 * a1 + 3 * a2 + 4 * a3

private def vec4 (t : ℤ × ℤ × ℤ × ℤ) : Fin 5 → ℤ :=
  ![1 - t.1 - t.2.1 - t.2.2.1 - t.2.2.2, t.1, t.2.1, t.2.2.1, t.2.2.2]

private lemma sum_vec4 (t : ℤ × ℤ × ℤ × ℤ) : ∑ i : Fin 5, vec4 t i = 1 := by
  simp [vec4, Fin.sum_univ_five]; ring

private lemma quadQ_vec4 (t : ℤ × ℤ × ℤ × ℤ) :
    quadQ (vec4 t) =
      quadQ5 (1 - t.1 - t.2.1 - t.2.2.1 - t.2.2.2) t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  rw [quadQ_eq_sum]; simp [vec4, quadQ5]

private lemma linL_rotRho_vec4 (t : ℤ × ℤ × ℤ × ℤ) :
    linL (rotRho (vec4 t)) =
      linLRho5 (1 - t.1 - t.2.1 - t.2.2.1 - t.2.2.2) t.1 t.2.1 t.2.2.1 := by
  rw [linL_eq_sum]; simp [vec4, linLRho5]

private lemma negSignCount_vec5 (a0 a1 a2 a3 a4 : ℤ) :
    negSignCount ![a0, a1, a2, a3, a4] = negSignCount5 a0 a1 a2 a3 a4 := by
  have hbit : ∀ (a : Fin 5 → ℤ) (i : Fin 5),
      (if edgeSign a i = -1 then (1 : ℕ) else 0) = if (a i + a (i + 1)) % 2 = 0 then 0 else 1 := by
    intro a i
    rw [edgeSign_def]
    split_ifs <;> omega
  rw [negSignCount_def, Finset.card_filter, Fin.sum_univ_five]
  simp_rw [hbit]
  rfl

private lemma negSignCount_vec4 (t : ℤ × ℤ × ℤ × ℤ) :
    negSignCount (vec4 t) =
      negSignCount5 (1 - t.1 - t.2.1 - t.2.2.1 - t.2.2.2) t.1 t.2.1 t.2.2.1 t.2.2.2 :=
  negSignCount_vec5 _ _ _ _ _

private lemma negSignCount_invT_vec4 (t : ℤ × ℤ × ℤ × ℤ) :
    negSignCount (invT (vec4 t)) =
      negSignCount5 (1 - t.1 - t.2.1 - t.2.2.1 - t.2.2.2) (t.1 + t.2.2.2) (t.2.1 + t.2.2.2)
        t.2.2.1 (-t.2.2.2) := by
  have h : invT (vec4 t) =
      ![1 - t.1 - t.2.1 - t.2.2.1 - t.2.2.2, t.1 + t.2.2.2, t.2.1 + t.2.2.2,
        t.2.2.1, -t.2.2.2] := by
    ext i
    fin_cases i <;>
      simp [invT_zero, invT_one, invT_two, invT_three, invT_four, vec4]
  rw [h]
  exact negSignCount_vec5 _ _ _ _ _

private def cNine7 (t : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  let b0 := 1 - t.1 - t.2.1 - t.2.2.1 - t.2.2.2
  let q := (quadQ5 b0 t.1 t.2.1 t.2.2.1 t.2.2.2).toNat
  let s := t.2.2.2.toNat
  let kb := negSignCount5 b0 t.1 t.2.1 t.2.2.1 t.2.2.2
  let kTb := negSignCount5 b0 (t.1 + t.2.2.2) (t.2.1 + t.2.2.2) t.2.2.1 (-t.2.2.2)
  thetaKDU0 kb (7 - q) - (if q + s ≤ 7 then thetaKDU0 kTb (7 - q - s) else 0)

private def zCoeff7 (t : ℤ × ℤ × ℤ × ℤ) (k : ℤ) : ℤ :=
  let L := linLRho5 (1 - t.1 - t.2.1 - t.2.2.1 - t.2.2.2) t.1 t.2.1 t.2.2.1
  (if L = k then 1 else 0) + (if t.2.2.2 = 2 ∧ L + 5 = k then 1 else 0)

private def targetNine7 (k : ℤ) : ℤ :=
  match k with
  | 0 => 11
  | 1 | -1 => 27
  | 2 | -2 => 18
  | 3 | -3 => 24
  | 4 | -4 => 6
  | 5 | -5 => 5
  | 6 | -6 => 4
  | _ => 0

private def posList7 : List (ℤ × ℤ × ℤ × ℤ) :=
  ([-2, -1, 0, 1, 2] : List ℤ).flatMap fun b1 ↦
    ([-2, -1, 0, 1, 2] : List ℤ).flatMap fun b2 ↦
      ([-2, -1, 0, 1, 2] : List ℤ).flatMap fun b3 ↦
        ([1, 2] : List ℤ).filterMap fun b4 ↦
          if quadQ5 (1 - b1 - b2 - b3 - b4) b1 b2 b3 b4 ≤ 7 then
            some (b1, b2, b3, b4)
          else none

private lemma posList7_nodup : posList7.Nodup := by decide

private lemma mem_posList7_iff (t : ℤ × ℤ × ℤ × ℤ) :
    t ∈ posList7 ↔
      (-2 ≤ t.1 ∧ t.1 ≤ 2) ∧ (-2 ≤ t.2.1 ∧ t.2.1 ≤ 2) ∧
        (-2 ≤ t.2.2.1 ∧ t.2.2.1 ≤ 2) ∧ (t.2.2.2 = 1 ∨ t.2.2.2 = 2) ∧
        quadQ (vec4 t) ≤ 7 := by
  rw [quadQ_vec4]
  simp only [posList7, List.mem_flatMap, List.mem_filterMap, List.mem_cons, List.not_mem_nil,
    or_false, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨b1, h1, b2, h2, b3, h3, b4, h4, hQ, rfl⟩
    dsimp only
    refine ⟨?_, ?_, ?_, h4, hQ⟩ <;> omega
  · rintro ⟨h1, h2, h3, h4, hQ⟩
    refine ⟨t.1, by omega, t.2.1, by omega, t.2.2.1, by omega, t.2.2.2, h4, hQ, rfl⟩

private def checkNine7 (L : List (ℤ × ℤ × ℤ × ℤ)) : Bool :=
  (L.all fun t ↦
    let lr := linLRho5 (1 - t.1 - t.2.1 - t.2.2.1 - t.2.2.2) t.1 t.2.1 t.2.2.1
    decide (-6 ≤ lr ∧ lr + 5 * (t.2.2.2 - 1) ≤ 6)) &&
  ([-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6] : List ℤ).all fun k ↦
    decide ((L.map fun t ↦ cNine7 t * zCoeff7 t k).sum = targetNine7 k)

private lemma checkNine7_posList7 : checkNine7 posList7 = true := by decide

private lemma posList7_zRange {t : ℤ × ℤ × ℤ × ℤ} (ht : t ∈ posList7) :
    -6 ≤ linLRho5 (1 - t.1 - t.2.1 - t.2.2.1 - t.2.2.2) t.1 t.2.1 t.2.2.1 ∧
      linLRho5 (1 - t.1 - t.2.1 - t.2.2.1 - t.2.2.2) t.1 t.2.1 t.2.2.1 +
        5 * (t.2.2.2 - 1) ≤ 6 := by
  have hall := (Bool.and_eq_true _ _).mp checkNine7_posList7 |>.1
  exact of_decide_eq_true (List.all_eq_true.mp hall t ht)

private lemma posList7_sum_eq {k : ℤ} (hk : -6 ≤ k ∧ k ≤ 6) :
    (posList7.map fun t ↦ cNine7 t * zCoeff7 t k).sum = targetNine7 k := by
  have hall := (Bool.and_eq_true _ _).mp checkNine7_posList7 |>.2
  have hmem : k ∈ ([-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  exact of_decide_eq_true (List.all_eq_true.mp hall k hmem)

private lemma coeff_nineFactorSeries_seven_zero_eq (k : ℤ) :
    (((nineFactorSeries.coeff 7).coeff 0).coeff k) = targetNine7 k := by
  rw [nineFactorSeries_eq_paired, coeff_latticeSeries, laurent_coeff_sum_eq,
    laurent_coeff_sum_eq]
  have hfilt :
      ∑ b ∈ latticeABox 7,
          (((PowerSeries.X ^ (quadQ b.1).toNat *
            if 0 < b.1 4 then
              liftUQToUZQ (pairedOneFactor b) *
                liftLaurentZToUZQ (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat)
            else 0).coeff 7).coeff 0).coeff k =
        ∑ b ∈ (latticeABox 7).filter (fun b ↦ 0 < b.1 4),
          (((pairedOneFactor b).coeff (7 - (quadQ b.1).toNat)).coeff 0) *
            (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat).coeff k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [mem_latticeABox_iff] at hb
    split_ifs with hb4
    · rw [← coeffQU_def, coeffQU_X_pow_mul_liftUQ_mul_liftLaurentZ, LaurentPolynomial.coeff_C_mul]
      have hle : (quadQ b.1).toNat ≤ 7 := by have := one_le_quadQ b; omega
      simp [hle]
    · simp
  rw [hfilt]
  have hbij :
      ∑ b ∈ (latticeABox 7).filter (fun b ↦ 0 < b.1 4),
          (((pairedOneFactor b).coeff (7 - (quadQ b.1).toNat)).coeff 0) *
            (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat).coeff k =
        ∑ t ∈ posList7.toFinset, cNine7 t * zCoeff7 t k := by
    refine Finset.sum_bij (fun b _ ↦ (b.1 1, b.1 2, b.1 3, b.1 4))
      (fun b hb ↦ ?_) (fun b1 _ b2 _ h ↦ ?_) (fun t ht ↦ ?_) (fun b hb ↦ ?_)
    · rw [Finset.mem_filter, mem_latticeABox_iff] at hb
      rw [List.mem_toFinset, mem_posList7_iff]
      have h1 := coord_le_two_of_quadQ_le_seven hb.1 1
      have h2 := coord_le_two_of_quadQ_le_seven hb.1 2
      have h3 := coord_le_two_of_quadQ_le_seven hb.1 3
      have h4 := coord_le_two_of_quadQ_le_seven hb.1 4
      have hvec : vec4 (b.1 1, b.1 2, b.1 3, b.1 4) = b.1 := by
        have hsum := b.2; rw [Fin.sum_univ_five] at hsum
        ext i; fin_cases i <;> simp [vec4]; linarith
      rw [hvec]
      dsimp only
      exact ⟨h1, h2, h3, by omega, hb.1⟩
    · simp only [Prod.mk.injEq] at h
      have hs1 := b1.2; have hs2 := b2.2
      rw [Fin.sum_univ_five] at hs1 hs2
      exact latticeA_ext5 (by linarith) h.1 h.2.1 h.2.2.1 h.2.2.2
    · rw [List.mem_toFinset, mem_posList7_iff] at ht
      refine ⟨⟨vec4 t, sum_vec4 t⟩, ?_, by simp [vec4]⟩
      rw [Finset.mem_filter, mem_latticeABox_iff]
      refine ⟨ht.2.2.2.2, ?_⟩
      simp only [vec4, Matrix.cons_val]; omega
    · rw [Finset.mem_filter, mem_latticeABox_iff] at hb
      set t : ℤ × ℤ × ℤ × ℤ := (b.1 1, b.1 2, b.1 3, b.1 4)
      have ht4 : t.2.2.2 = b.1 4 := rfl
      have hvec : b.1 = vec4 t := by
        have hsum := b.2; rw [Fin.sum_univ_five] at hsum
        ext i; fin_cases i <;> simp [t, vec4]; linarith
      have h4 : t.2.2.2 = 1 ∨ t.2.2.2 = 2 := by
        have := coord_le_two_of_quadQ_le_seven hb.1 4; omega
      have hQ1 : 1 ≤ quadQ b.1 := one_le_quadQ b
      have hc : (((pairedOneFactor b).coeff (7 - (quadQ b.1).toNat)).coeff 0) = cNine7 t := by
        rw [pairedOneFactor_of_pos hb.2, sub_mul, map_sub, AddMonoidAlgebra.coeff_sub,
          Finsupp.sub_apply, mul_assoc, PowerSeries.coeff_X_pow_mul', thetaOfA_def, thetaOfA_def]
        have hkb : negSignCount b.1 = 0 ∨ negSignCount b.1 = 2 ∨ negSignCount b.1 = 4 := by
          simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using negSignCount_mem b.1
        have hkTb :
            negSignCount (invT b.1) = 0 ∨ negSignCount (invT b.1) = 2 ∨
              negSignCount (invT b.1) = 4 := by
          simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using negSignCount_mem (invT b.1)
        rw [coeff_coeff_thetaK_mul_eulerDInvUQ_zero hkb (by omega)]
        dsimp only [cNine7]
        rw [← quadQ_vec4, ← negSignCount_vec4, ← negSignCount_invT_vec4, ← hvec, ht4]
        have hiff : (b.1 4).toNat ≤ 7 - (quadQ b.1).toNat ↔
            (quadQ b.1).toNat + (b.1 4).toNat ≤ 7 := by omega
        by_cases hle : (quadQ b.1).toNat + (b.1 4).toNat ≤ 7
        · simp only [hiff.mpr hle, hle, ↓reduceIte]
          rw [coeff_coeff_thetaK_mul_eulerDInvUQ_zero hkTb (by omega)]
        · have hnot : ¬ (b.1 4).toNat ≤ 7 - (quadQ b.1).toNat := fun h ↦ hle (hiff.mp h)
          simp only [hnot, hle, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have hz :
          (LaurentPolynomial.T (linL (rotRho b.1)) * geomZ5 (b.1 4).toNat).coeff k =
            zCoeff7 t k := by
        rw [coeff_T_mul_geomZ5, hvec, linL_rotRho_vec4]
        simp only [zCoeff7, vec4, Matrix.cons_val]
        rcases h4 with h41 | h42
        · rw [h41]
          simp only [show (1 : ℤ).toNat = 1 by rfl, Finset.sum_range_one, Nat.cast_zero,
            mul_zero, add_zero, show (1 : ℤ) ≠ 2 by decide, false_and, ↓reduceIte]
        · rw [h42]
          simp only [show (2 : ℤ).toNat = 2 by rfl, Finset.sum_range_succ, Finset.range_zero,
            Finset.sum_empty, zero_add, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero,
            true_and]
      rw [hc, hz]
  rw [hbij, List.sum_toFinset _ posList7_nodup]
  by_cases hk : -6 ≤ k ∧ k ≤ 6
  · exact posList7_sum_eq hk
  · have htarget : targetNine7 k = 0 := by
      have hne : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1 ∧ k ≠ 2 ∧ k ≠ -2 ∧ k ≠ 3 ∧ k ≠ -3 ∧
          k ≠ 4 ∧ k ≠ -4 ∧ k ≠ 5 ∧ k ≠ -5 ∧ k ≠ 6 ∧ k ≠ -6 := by omega
      rcases hne with ⟨h0, h1, hm1, h2, hm2, h3, hm3, h4, hm4, h5, hm5, h6, hm6⟩
      unfold targetNine7
      split <;> first | contradiction | rfl
    rw [htarget]
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have hzr := posList7_zRange ht
    have h4 := (mem_posList7_iff t).mp ht |>.2.2.2.1
    have hz0 : zCoeff7 t k = 0 := by
      simp only [zCoeff7]
      rcases h4 with h41 | h42 <;> (split_ifs <;> omega)
    rw [hz0, mul_zero]

/-- **Remark `rem:nine-unimodality`** (exact quotient polynomial):
$[q^7 u^0] \mathcal{G}_9(u, z, q) = 11 + 27 Z_1 + 18 Z_2 + 24 Z_3 + 6 Z_4 + 5 Z_5 + 4 Z_6$. -/
theorem coeff_nineFactorSeries_seven_zero :
    ((nineFactorSeries.coeff 7).coeff 0) =
      11 + 27 * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) +
        18 * (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) +
        24 * (LaurentPolynomial.T 3 + LaurentPolynomial.T (-3)) +
        6 * (LaurentPolynomial.T 4 + LaurentPolynomial.T (-4)) +
        5 * (LaurentPolynomial.T 5 + LaurentPolynomial.T (-5)) +
        4 * (LaurentPolynomial.T 6 + LaurentPolynomial.T (-6)) := by
  refine LaurentPolynomial.ext fun k ↦ ?_
  rw [coeff_nineFactorSeries_seven_zero_eq]
  have h11 : (11 : LaurentPolynomial ℤ) = LaurentPolynomial.C 11 := by simp
  have h27 : (27 : LaurentPolynomial ℤ) = LaurentPolynomial.C 27 := by simp
  have h18 : (18 : LaurentPolynomial ℤ) = LaurentPolynomial.C 18 := by simp
  have h24 : (24 : LaurentPolynomial ℤ) = LaurentPolynomial.C 24 := by simp
  have h6 : (6 : LaurentPolynomial ℤ) = LaurentPolynomial.C 6 := by simp
  have h5 : (5 : LaurentPolynomial ℤ) = LaurentPolynomial.C 5 := by simp
  have h4 : (4 : LaurentPolynomial ℤ) = LaurentPolynomial.C 4 := by simp
  rw [h11, h27, h18, h24, h6, h5, h4]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.coeff_C_mul,
    LaurentPolynomial.C_apply, LaurentPolynomial.T_apply]
  by_cases hk : -6 ≤ k ∧ k ≤ 6
  · rcases hk with ⟨hk1, hk2⟩
    interval_cases k <;> decide
  · have hne : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1 ∧ k ≠ 2 ∧ k ≠ -2 ∧ k ≠ 3 ∧ k ≠ -3 ∧
        k ≠ 4 ∧ k ≠ -4 ∧ k ≠ 5 ∧ k ≠ -5 ∧ k ≠ 6 ∧ k ≠ -6 := by omega
    rcases hne with ⟨h0, h1, hm1, h2, hm2, h3, hm3, h4', hm4, h5', hm5, h6', hm6⟩
    have htarget : targetNine7 k = 0 := by
      unfold targetNine7
      split <;> first | contradiction | rfl
    rw [htarget]
    simp [h0, h1.symm, hm1.symm, h2.symm, hm2.symm, h3.symm, hm3.symm,
      h4'.symm, hm4.symm, h5'.symm, hm5.symm, h6'.symm, hm6.symm]

/-- **Remark `rem:nine-unimodality`**: exact formula
$P_7(z) = [5]_z (11 + 27 Z_1 + 18 Z_2 + 24 Z_3 + 6 Z_4 + 5 Z_5 + 4 Z_6)$. -/
theorem sliceP7_eq :
    sliceP7 =
      fiveCyclotomic *
        (11 + 27 * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) +
          18 * (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) +
          24 * (LaurentPolynomial.T 3 + LaurentPolynomial.T (-3)) +
          6 * (LaurentPolynomial.T 4 + LaurentPolynomial.T (-4)) +
          5 * (LaurentPolynomial.T 5 + LaurentPolynomial.T (-5)) +
          4 * (LaurentPolynomial.T 6 + LaurentPolynomial.T (-6))) := by
  rw [sliceP7_eq_fiveCyclotomic_mul, coeff_nineFactorSeries_seven_zero]

/-- Nonnegativity of the quotient $[q^7 u^0] \mathcal{G}_9(u, z, q) = P_7(z) / [5]_z$
(Remark `rem:nine-unimodality`). -/
theorem isNonnegLaurent_nineFactorSeries_seven_zero :
    IsNonnegLaurent ((nineFactorSeries.coeff 7).coeff 0) := by
  rw [isNonnegLaurent_iff]
  intro k
  rw [coeff_nineFactorSeries_seven_zero_eq]
  unfold targetNine7
  split <;> norm_num

private lemma T_neg_two_mul_fiveCyclotomic :
    LaurentPolynomial.T (-2) * fiveCyclotomic =
      LaurentPolynomial.T (-2) + LaurentPolynomial.T (-1) + 1 +
        LaurentPolynomial.T 1 + LaurentPolynomial.T 2 := by
  rw [fiveCyclotomic_def]
  simp only [mul_add, mul_one, ← LaurentPolynomial.T_add]
  norm_num

private lemma coeff_shifted_sliceP7_formula (k : ℤ) :
    (LaurentPolynomial.T (-2) * sliceP7).coeff k =
      targetNine7 (k + 2) + targetNine7 (k + 1) + targetNine7 k +
        targetNine7 (k - 1) + targetNine7 (k - 2) := by
  rw [sliceP7_eq_fiveCyclotomic_mul, ← mul_assoc, T_neg_two_mul_fiveCyclotomic]
  simp only [add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    LaurentPolynomial.coeff_T_mul, coeff_nineFactorSeries_seven_zero_eq, sub_neg_eq_add]

/-- Symmetry of $z^{-2} P_7(z)$ under $z \mapsto z^{-1}$ (Remark `rem:nine-unimodality`). -/
theorem invert_shifted_sliceP7 :
    LaurentPolynomial.invert (LaurentPolynomial.T (-2) * sliceP7) =
      LaurentPolynomial.T (-2) * sliceP7 := by
  refine LaurentPolynomial.ext fun k ↦ ?_
  rw [LaurentPolynomial.invert_apply, coeff_shifted_sliceP7_formula, coeff_shifted_sliceP7_formula]
  have hsym : ∀ m : ℤ, targetNine7 (-m) = targetNine7 m := fun m ↦ by
    by_cases hm : -6 ≤ m ∧ m ≤ 6
    · rcases hm with ⟨hm1, hm2⟩
      interval_cases m <;> decide
    · have h1 : targetNine7 (-m) = 0 := by
        unfold targetNine7; split <;> omega
      have h2 : targetNine7 m = 0 := by
        unfold targetNine7; split <;> omega
      rw [h1, h2]
  rw [show -k + 2 = -(k - 2) by ring, show -k + 1 = -(k - 1) by ring,
    show -k - 1 = -(k + 1) by ring, show -k - 2 = -(k + 2) by ring,
    hsym, hsym, hsym, hsym, hsym]
  ring

/-- Coefficient of $z^{-1}$ in $z^{-2} P_7(z)$ is $107$ (Remark `rem:nine-unimodality`). -/
theorem coeff_shifted_sliceP7_neg_one :
    ((LaurentPolynomial.T (-2) * sliceP7).coeff (-1)) = 107 := by
  rw [coeff_shifted_sliceP7_formula]; decide

/-- Constant term of $z^{-2} P_7(z)$ is $101$ (Remark `rem:nine-unimodality`). -/
theorem coeff_shifted_sliceP7_zero :
    ((LaurentPolynomial.T (-2) * sliceP7).coeff 0) = 101 := by
  rw [coeff_shifted_sliceP7_formula]; decide

/-- Coefficient of $z$ in $z^{-2} P_7(z)$ is $107$ (Remark `rem:nine-unimodality`). -/
theorem coeff_shifted_sliceP7_one :
    ((LaurentPolynomial.T (-2) * sliceP7).coeff 1) = 107 := by
  rw [coeff_shifted_sliceP7_formula]; decide

/-- Non-unimodality of $z^{-2} P_7(z)$: its central coefficient $101$ is strictly smaller than
both adjacent coefficients $107$ (Remark `rem:nine-unimodality`). -/
theorem not_unimodal_shifted_sliceP7 :
    ((LaurentPolynomial.T (-2) * sliceP7).coeff 0) <
        ((LaurentPolynomial.T (-2) * sliceP7).coeff (-1)) ∧
      ((LaurentPolynomial.T (-2) * sliceP7).coeff 0) <
        ((LaurentPolynomial.T (-2) * sliceP7).coeff 1) := by
  rw [coeff_shifted_sliceP7_neg_one, coeff_shifted_sliceP7_zero, coeff_shifted_sliceP7_one]
  norm_num

end Papers.arxiv_2610_28186
