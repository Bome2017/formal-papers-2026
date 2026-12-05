module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wadim Zudilin, "A supercongruence fantasy on
   Fibonacci and Lucas (after Guillera)", arXiv:2602.06679 (v1),
   https://arxiv.org/abs/2602.06679v1. Original paper copyright (c) 2026 Wadim Zudilin, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2602_06679.SupercongruenceConjectures
import Mathlib.Tactic.NormNum.LegendreSymbol
import Papers.arxiv_2602_06679.SequencesAndRecurrences

/-!
# Verified Supercongruence Instances and Sharpness Witnesses

This module establishes the concrete numerical supercongruence instances, modulus-sharpness
counterexamples ($p^{4s}$ versus $p^{5s}$ at $p = 7, 11$ for $S_3$ and $S_4$), and the sole
exceptional pair $(p, s) = (3, 1)$ for $S_6$ (holding modulo $3^2$ and failing modulo $3^3$,
followed by recovery at $(3, 2)$ and $(5, 1)$) from Wadim Zudilin, *A supercongruence fantasy on
Fibonacci and Lucas (after Guillera)*, `arXiv:2602.06679v1`.

## Main declarations

* Half-truncation $p^{4s}$ instances and $p^{5s}$ sharpness counterexamples at $p = 7, 11$:
  `zudilinS4HalfPrimePowAt_seven_one`, `not_zudilinS4_half_modEq_pow_five_seven`,
  `zudilinS3HalfPrimePowAt_eleven_one`, `not_zudilinS3_half_modEq_pow_five_eleven`,
  `zudilinS4HalfPrimePowAt_eleven_one`, `not_zudilinS4_half_modEq_pow_five_eleven`.
* Sole exception $S_6(3^1)$ and recovery at $(3, 2)$ and $(5, 1)$:
  `zudilinS6_three_one_modEq_sq_and_not_cube`, `not_zudilinS6PrimePowAt_three_one`,
  `zudilinS6PrimePowAt_three_two`, `zudilinS6PrimePowAt_five_one`.
* Verified prime and prime-power instances across $S_1, \dots, S_5$:
  `guilleraFibLucasS1PrimeAt_three`, `guilleraFibLucasS1PrimeAt_five`,
  `guilleraFibLucasS2PrimeAt_three`, `guilleraFibLucasS2PrimeAt_five`,
  `zudilinS1PrimePowAt_three_two`, `zudilinS2PrimePowAt_three_two`,
  `zudilinS1HalfPrimePowAt_three_two`, `zudilinS2HalfPrimePowAt_three_two`,
  `zudilinS3PrimePowAt_three_one`, `zudilinS4PrimePowAt_three_one`,
  `zudilinS3HalfPrimePowAt_three_one`, `zudilinS4HalfPrimePowAt_three_one`,
  `zudilinS5PrimePowAt_three_one`, `zudilinS5PrimePowAt_three_two`,
  `zudilinS5PrimePowAt_five_one`.

## Source correspondence

* `2026-02-05_fibolucas.tex` (`arXiv:2602.06679v1`):
  * Lines 79--111 (`\label{eq5}`--`\label{eq7}`): verified prime and prime-power instances for
    $S_1$ and $S_2$ at $p \in \{3, 5\}$ and $(p, s) = (3, 2)$.
  * Lines 127--143 (`\label{eq9}`--`\label{eq10}`): verified instances for $S_3$ and $S_4$ at
    $(p, s) = (3, 1)$, together with $p^{4s}$ half-truncation verification and $p^{5s}$
    sharpness counterexamples at $(p, s) = (7, 1)$ and $(11, 1)$.
  * Lines 193--200: verified instances for $S_5$ at $(3, 1), (3, 2), (5, 1)$,
    refutation of $S_6(3^1)$ modulo $3^3$ alongside validity modulo $3^2$, and verification of
    $S_6(3^2)$ and $S_6(5^1)$.
-/

public section

namespace Papers.arxiv_2602_06679

open PaperLib

/-- Primality instance `Fact (Nat.Prime 5)` for concrete Legendre-symbol and supercongruence
evaluations at $p = 5$. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Primality instance `Fact (Nat.Prime 11)` for concrete Legendre-symbol and supercongruence
evaluations at $p = 11$. -/
local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

private lemma qModEq_iff_dvd_of_pow_two_mul_sub {M k : ℕ} {x y : ℚ} {d : ℤ}
    (hCop : (2 : ℕ).Coprime M) (hEq : (2 : ℚ) ^ k * (x - y) = (d : ℚ)) :
    Rat.QModEq M x y ↔ (M : ℤ) ∣ d := by
  have hb0 : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
  have hbQ : ((2 ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hDiv : x - y = (d : ℚ) / ((2 ^ k : ℕ) : ℚ) := by
    rw [eq_div_iff hbQ, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
    exact hEq
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div hb0 (hCop.pow_left k) hDiv
  refine ⟨fun hMod ↦ ?_, fun hDvd ↦ ?_⟩
  · have hMul := hMod.mul_left (Rat.isModIntegral_natCast M (2 ^ k))
    have hDiff : ((2 ^ k : ℕ) : ℚ) * x - ((2 ^ k : ℕ) : ℚ) * y = (d : ℚ) - (0 : ℚ) := by
      rw [← mul_sub, sub_zero, Nat.cast_pow, Nat.cast_ofNat]
      exact hEq
    have hD0 : Rat.QModEq M (d : ℚ) ((0 : ℤ) : ℚ) := by
      rw [Rat.qModEq_iff] at hMul ⊢
      simpa only [Int.cast_zero, hDiff] using hMul
    exact Int.modEq_zero_iff_dvd.mp (Rat.qModEq_intCast_iff.mp hD0)
  · rw [Rat.qModEq_iff]
    exact ⟨Rat.isModIntegral_iff.mp hPair.1, hPair.2 hDvd⟩

section SmallEvaluations

private lemma c2_1 : (2 * 1).choose 1 = 2 := by decide
private lemma c2_2 : (2 * 2).choose 2 = 6 := by decide
private lemma c2_3 : (2 * 3).choose 3 = 20 := by decide
private lemma c2_4 : (2 * 4).choose 4 = 70 := by decide
private lemma c2_5 : (2 * 5).choose 5 = 252 := by
  have h := Nat.succ_mul_centralBinom_succ 4
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, c2_4] at h
  exact mul_left_cancel₀ (by decide) (h.trans (by decide))
private lemma c2_6 : (2 * 6).choose 6 = 924 := by
  have h := Nat.succ_mul_centralBinom_succ 5
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, c2_5] at h
  exact mul_left_cancel₀ (by decide) (h.trans (by decide))
private lemma c2_7 : (2 * 7).choose 7 = 3432 := by
  have h := Nat.succ_mul_centralBinom_succ 6
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, c2_6] at h
  exact mul_left_cancel₀ (by decide) (h.trans (by decide))
private lemma c2_8 : (2 * 8).choose 8 = 12870 := by
  have h := Nat.succ_mul_centralBinom_succ 7
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose, c2_7] at h
  exact mul_left_cancel₀ (by decide) (h.trans (by decide))

private lemma c3_1 : (3 * 1).choose 1 = 3 := by decide
private lemma c3_2 : (3 * 2).choose 2 = 15 := by decide
private lemma c3_3 : (3 * 3).choose 3 = 84 := by decide
private lemma c3_4 : (3 * 4).choose 4 = 495 := by decide
private lemma c3_5 : (3 * 5).choose 5 = 3003 := by
  have h1 := Nat.add_one_mul_choose_eq 14 4
  have h2 := Nat.choose_mul_succ_eq 13 4
  have h3 := Nat.choose_mul_succ_eq 12 4
  have hc12 : (12 : ℕ).choose 4 = 495 := c3_4
  rw [hc12] at h3
  have hc13 : (13 : ℕ).choose 4 = 715 :=
    mul_right_cancel₀ (by decide) (h3.symm.trans (by decide))
  rw [hc13] at h2
  have hc14 : (14 : ℕ).choose 4 = 1001 :=
    mul_right_cancel₀ (by decide) (h2.symm.trans (by decide))
  rw [hc14] at h1
  exact mul_right_cancel₀ (by decide) (h1.symm.trans (by decide))

private lemma fib8_step (k : ℕ) :
    (Nat.fib (8 * (k + 2)) : ℤ) =
      47 * (Nat.fib (8 * (k + 1)) : ℤ) - (Nat.fib (8 * k) : ℤ) := by
  simpa using (LinearRecurrence.isSolution_orderTwo_iff 47 1).mp
    isSolution_orderTwo_fib_eight_mul k

private lemma fib8_2 : Nat.fib 16 = 987 := by
  have h := fib8_step 0
  rw [mul_zero, Nat.fib_zero, show 8 * (0 + 1) = 8 by rfl, fib_eight] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma fib8_3 : Nat.fib 24 = 46368 := by
  have h := fib8_step 1; rw [mul_one, fib_eight, show 8 * 2 = 16 by rfl, fib8_2] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma fib8_4 : Nat.fib 32 = 2178309 := by
  have h := fib8_step 2
  rw [show 8 * 2 = 16 by rfl, show 8 * 3 = 24 by rfl, fib8_2, fib8_3] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma fib8_5 : Nat.fib 40 = 102334155 := by
  have h := fib8_step 3
  rw [show 8 * 3 = 24 by rfl, show 8 * 4 = 32 by rfl, fib8_3, fib8_4] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma fib8_6 : Nat.fib 48 = 4807526976 := by
  have h := fib8_step 4
  rw [show 8 * 4 = 32 by rfl, show 8 * 5 = 40 by rfl, fib8_4, fib8_5] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma fib8_7 : Nat.fib 56 = 225851433717 := by
  have h := fib8_step 5
  rw [show 8 * 5 = 40 by rfl, show 8 * 6 = 48 by rfl, fib8_5, fib8_6] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma fib8_8 : Nat.fib 64 = 10610209857723 := by
  have h := fib8_step 6
  rw [show 8 * 6 = 48 by rfl, show 8 * 7 = 56 by rfl, fib8_6, fib8_7] at h
  exact Int.ofNat.inj (h.trans (by norm_num))

private lemma luc8_step (k : ℕ) :
    (Nat.lucas (8 * (k + 2)) : ℤ) =
      47 * (Nat.lucas (8 * (k + 1)) : ℤ) - (Nat.lucas (8 * k) : ℤ) := by
  simpa using (LinearRecurrence.isSolution_orderTwo_iff 47 1).mp
    isSolution_orderTwo_lucas_eight_mul k

private lemma luc8_2 : Nat.lucas 16 = 2207 := by
  have h := luc8_step 0
  rw [mul_zero, Nat.lucas_zero, show 8 * (0 + 1) = 8 by rfl, lucas_eight] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma luc8_3 : Nat.lucas 24 = 103682 := by
  have h := luc8_step 1; rw [mul_one, lucas_eight, show 8 * 2 = 16 by rfl, luc8_2] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma luc8_4 : Nat.lucas 32 = 4870847 := by
  have h := luc8_step 2
  rw [show 8 * 2 = 16 by rfl, show 8 * 3 = 24 by rfl, luc8_2, luc8_3] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma luc8_5 : Nat.lucas 40 = 228826127 := by
  have h := luc8_step 3
  rw [show 8 * 3 = 24 by rfl, show 8 * 4 = 32 by rfl, luc8_3, luc8_4] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma luc8_6 : Nat.lucas 48 = 10749957122 := by
  have h := luc8_step 4
  rw [show 8 * 4 = 32 by rfl, show 8 * 5 = 40 by rfl, luc8_4, luc8_5] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma luc8_7 : Nat.lucas 56 = 505019158607 := by
  have h := luc8_step 5
  rw [show 8 * 5 = 40 by rfl, show 8 * 6 = 48 by rfl, luc8_5, luc8_6] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma luc8_8 : Nat.lucas 64 = 23725150497407 := by
  have h := luc8_step 6
  rw [show 8 * 6 = 48 by rfl, show 8 * 7 = 56 by rfl, luc8_6, luc8_7] at h
  exact Int.ofNat.inj (h.trans (by norm_num))

private lemma fib15_step (k : ℕ) :
    (Nat.fib (15 * (k + 2)) : ℤ) =
      1364 * (Nat.fib (15 * (k + 1)) : ℤ) + (Nat.fib (15 * k) : ℤ) := by
  have h := (LinearRecurrence.isSolution_orderTwo_iff 1364 (-1)).mp
    isSolution_orderTwo_fib_fifteen_mul k
  linarith

private lemma fib15_2 : Nat.fib 30 = 832040 := by
  have h := fib15_step 0
  rw [mul_zero, Nat.fib_zero, show 15 * (0 + 1) = 15 by rfl, fib_fifteen] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma fib15_3 : Nat.fib 45 = 1134903170 := by
  have h := fib15_step 1; rw [mul_one, fib_fifteen, show 15 * 2 = 30 by rfl, fib15_2] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma fib15_4 : Nat.fib 60 = 1548008755920 := by
  have h := fib15_step 2
  rw [show 15 * 2 = 30 by rfl, show 15 * 3 = 45 by rfl, fib15_2, fib15_3] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma fib15_5 : Nat.fib 75 = 2111485077978050 := by
  have h := fib15_step 3
  rw [show 15 * 3 = 45 by rfl, show 15 * 4 = 60 by rfl, fib15_3, fib15_4] at h
  exact Int.ofNat.inj (h.trans (by norm_num))

private lemma luc15_step (k : ℕ) :
    (Nat.lucas (15 * (k + 2)) : ℤ) =
      1364 * (Nat.lucas (15 * (k + 1)) : ℤ) + (Nat.lucas (15 * k) : ℤ) := by
  have h := (LinearRecurrence.isSolution_orderTwo_iff 1364 (-1)).mp
    isSolution_orderTwo_lucas_fifteen_mul k
  linarith

private lemma luc15_2 : Nat.lucas 30 = 1860498 := by
  have h := luc15_step 0
  rw [mul_zero, Nat.lucas_zero, show 15 * (0 + 1) = 15 by rfl, lucas_fifteen] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma luc15_3 : Nat.lucas 45 = 2537720636 := by
  have h := luc15_step 1
  rw [mul_one, lucas_fifteen, show 15 * 2 = 30 by rfl, luc15_2] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma luc15_4 : Nat.lucas 60 = 3461452808002 := by
  have h := luc15_step 2
  rw [show 15 * 2 = 30 by rfl, show 15 * 3 = 45 by rfl, luc15_2, luc15_3] at h
  exact Int.ofNat.inj (h.trans (by norm_num))
private lemma luc15_5 : Nat.lucas 75 = 4721424167835364 := by
  have h := luc15_step 3
  rw [show 15 * 3 = 45 by rfl, show 15 * 4 = 60 by rfl, luc15_3, luc15_4] at h
  exact Int.ofNat.inj (h.trans (by norm_num))

private lemma ap_4 : Nat.aperyNumber 4 = 33001 := by
  have h := Nat.aperyNumber_three_term_recurrence 2
  rw [Nat.aperyNumber_two, Nat.aperyNumber_three] at h; norm_num at h; omega
private lemma ap_5 : Nat.aperyNumber 5 = 819005 := by
  have h := Nat.aperyNumber_three_term_recurrence 3
  rw [Nat.aperyNumber_three, ap_4] at h; norm_num at h; omega
private lemma ap_6 : Nat.aperyNumber 6 = 21460825 := by
  have h := Nat.aperyNumber_three_term_recurrence 4
  rw [ap_4, ap_5] at h; norm_num at h; omega
private lemma ap_7 : Nat.aperyNumber 7 = 584307365 := by
  have h := Nat.aperyNumber_three_term_recurrence 5
  rw [ap_5, ap_6] at h; norm_num at h; omega
private lemma ap_8 : Nat.aperyNumber 8 = 16367912425 := by
  have h := Nat.aperyNumber_three_term_recurrence 6
  rw [ap_6, ap_7] at h; norm_num at h; omega

private lemma u_2 : zudilinU 2 = 98 := by rw [zudilinU_add_two 0]; simp
private lemma u_3 : zudilinU 3 = 9603 := by rw [zudilinU_add_two 1, u_2]; simp
private lemma u_4 : zudilinU 4 = 940996 := by rw [zudilinU_add_two 2, u_3, u_2]; norm_num
private lemma u_5 : zudilinU 5 = 92208005 := by rw [zudilinU_add_two 3, u_4, u_3]; norm_num
private lemma u_6 : zudilinU 6 = 9035443494 := by rw [zudilinU_add_two 4, u_5, u_4]; norm_num
private lemma u_7 : zudilinU 7 = 885381254407 := by rw [zudilinU_add_two 5, u_6, u_5]; norm_num
private lemma u_8 : zudilinU 8 = 86758327488392 := by rw [zudilinU_add_two 6, u_7, u_6]; norm_num

private lemma v_2 : zudilinV 2 = 4801 := by rw [zudilinV_add_two 0]; simp
private lemma v_3 : zudilinV 3 = 470449 := by rw [zudilinV_add_two 1, v_2]; norm_num
private lemma v_4 : zudilinV 4 = 46099201 := by rw [zudilinV_add_two 2, v_3, v_2]; norm_num
private lemma v_5 : zudilinV 5 = 4517251249 := by rw [zudilinV_add_two 3, v_4, v_3]; norm_num
private lemma v_6 : zudilinV 6 = 442644523201 := by rw [zudilinV_add_two 4, v_5, v_4]; norm_num
private lemma v_7 : zudilinV 7 = 43374646022449 := by rw [zudilinV_add_two 5, v_6, v_5]; norm_num
private lemma v_8 : zudilinV 8 = 4250272665676801 := by rw [zudilinV_add_two 6, v_7, v_6]; norm_num

private lemma zudilinS1_vals :
    zudilinS1 2 = 105 / 8 ∧
      zudilinS1 3 = 15628125 / 1048576 ∧
      zudilinS1 5 = 9189653878125 / 549755813888 ∧
      (2 : ℚ) ^ 96 * zudilinS1 9 = 1415907387026533975040837370000 := by
  have h2 : zudilinS1 2 = 105 / 8 := by
    rw [zudilinS1_succ 1, zudilinS1_one, zudilinS1Term_def, c2_1]
    norm_num [fib_eight, lucas_eight]
  have h3 : zudilinS1 3 = 15628125 / 1048576 := by
    rw [zudilinS1_succ 2, h2, zudilinS1Term_def, c2_2]
    norm_num [fib8_2, luc8_2]
  have h4 : zudilinS1 4 = 8592574375 / 536870912 := by
    rw [zudilinS1_succ 3, h3, zudilinS1Term_def, c2_3]
    norm_num [fib8_3, luc8_3]
  have h5 : zudilinS1 5 = 9189653878125 / 549755813888 := by
    rw [zudilinS1_succ 4, h4, zudilinS1Term_def, c2_4]
    norm_num [fib8_4, luc8_4]
  have h9 : (2 : ℚ) ^ 96 * zudilinS1 9 = 1415907387026533975040837370000 := by
    rw [show (9 : ℕ) = 5 + 1 + 1 + 1 + 1 by rfl, zudilinS1_succ, zudilinS1_succ, zudilinS1_succ,
      zudilinS1_succ, h5, zudilinS1Term_def, zudilinS1Term_def, zudilinS1Term_def,
      zudilinS1Term_def, c2_5, c2_6, c2_7, c2_8]
    norm_num [fib8_5, fib8_6, fib8_7, fib8_8, luc8_5, luc8_6, luc8_7, luc8_8]
  exact ⟨h2, h3, h5, h9⟩

private lemma zudilinS2_vals :
    zudilinS2 2 = 1149 / 128 ∧
      zudilinS2 3 = 13584135 / 1048576 ∧
      zudilinS2 5 = 149586516578205 / 8796093022208 ∧
      (2 : ℚ) ^ 96 * zudilinS2 9 = 1552042294117587274542974731440 := by
  have h2 : zudilinS2 2 = 1149 / 128 := by
    rw [zudilinS2_succ 1, zudilinS2_one, zudilinS2Term_def, c2_1]
    norm_num [fib_eight, lucas_eight]
  have h3 : zudilinS2 3 = 13584135 / 1048576 := by
    rw [zudilinS2_succ 2, h2, zudilinS2Term_def, c2_2]
    norm_num [fib8_2, luc8_2]
  have h4 : zudilinS2 4 = 8276535995 / 536870912 := by
    rw [zudilinS2_succ 3, h3, zudilinS2Term_def, c2_3]
    norm_num [fib8_3, luc8_3]
  have h5 : zudilinS2 5 = 149586516578205 / 8796093022208 := by
    rw [zudilinS2_succ 4, h4, zudilinS2Term_def, c2_4]
    norm_num [fib8_4, luc8_4]
  have h9 : (2 : ℚ) ^ 96 * zudilinS2 9 = 1552042294117587274542974731440 := by
    rw [show (9 : ℕ) = 5 + 1 + 1 + 1 + 1 by rfl, zudilinS2_succ, zudilinS2_succ, zudilinS2_succ,
      zudilinS2_succ, h5, zudilinS2Term_def, zudilinS2Term_def, zudilinS2Term_def,
      zudilinS2Term_def, c2_5, c2_6, c2_7, c2_8]
    norm_num [fib8_5, fib8_6, fib8_7, fib8_8, luc8_5, luc8_6, luc8_7, luc8_8]
  exact ⟨h2, h3, h5, h9⟩

private lemma zudilinS3_vals :
    zudilinS3 3 = 6911868796875 / 64 ∧
      zudilinS3 6 = -3500688241157193636860168934075 / 1048576 := by
  have h2 : zudilinS3 2 = -4188375 := by
    rw [zudilinS3_succ 1, zudilinS3_one, zudilinS3Term_def, c2_1, c3_1]
    norm_num [fib_fifteen, lucas_fifteen]
  have h3 : zudilinS3 3 = 6911868796875 / 64 := by
    rw [zudilinS3_succ 2, h2, zudilinS3Term_def, c2_2, c3_2]
    norm_num [fib15_2, luc15_2]
  have h6 : zudilinS3 6 = -3500688241157193636860168934075 / 1048576 := by
    rw [show (6 : ℕ) = 3 + 1 + 1 + 1 by rfl, zudilinS3_succ, zudilinS3_succ, zudilinS3_succ, h3,
      zudilinS3Term_def, zudilinS3Term_def, zudilinS3Term_def, c2_3, c3_3, c2_4, c3_4, c2_5, c3_5]
    norm_num [fib15_3, fib15_4, fib15_5, luc15_3, luc15_4, luc15_5]
  exact ⟨h3, h6⟩

private lemma zudilinS4_vals :
    zudilinS4 3 = 7727704240725 / 32 ∧
      zudilinS4 4 = -230037908599196775 / 32 ∧
      zudilinS4 6 = -3913888437630831013921153626039 / 524288 := by
  have h2 : zudilinS4 2 = -9365490 := by
    rw [zudilinS4_succ 1, zudilinS4_one, zudilinS4Term_def, c2_1, c3_1]
    norm_num [fib_fifteen, lucas_fifteen]
  have h3 : zudilinS4 3 = 7727704240725 / 32 := by
    rw [zudilinS4_succ 2, h2, zudilinS4Term_def, c2_2, c3_2]
    norm_num [fib15_2, luc15_2]
  have h4 : zudilinS4 4 = -230037908599196775 / 32 := by
    rw [zudilinS4_succ 3, h3, zudilinS4Term_def, c2_3, c3_3]
    norm_num [fib15_3, luc15_3]
  have h6 : zudilinS4 6 = -3913888437630831013921153626039 / 524288 := by
    rw [show (6 : ℕ) = 4 + 1 + 1 by rfl, zudilinS4_succ, zudilinS4_succ, h4,
      zudilinS4Term_def, zudilinS4Term_def, c2_4, c3_4, c2_5, c3_5]
    norm_num [fib15_4, fib15_5, luc15_4, luc15_5]
  exact ⟨h3, h4, h6⟩

private lemma zudilinS5_vals :
    zudilinS5 3 = 31810563 ∧ zudilinS5 5 = 236471929520185 ∧
      zudilinS5 9 = 19812670128421276225257381645 := by
  have h3 : zudilinS5 3 = 31810563 := by
    rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, zudilinS5_succ, zudilinS5_succ, zudilinS5_one,
      zudilinS5Term_def, zudilinS5Term_def]
    norm_num [Nat.aperyNumber_one, Nat.aperyNumber_two, zudilinU_one, zudilinV_one, u_2, v_2]
  have h5 : zudilinS5 5 = 236471929520185 := by
    rw [show (5 : ℕ) = 3 + 1 + 1 by rfl, zudilinS5_succ, zudilinS5_succ, h3,
      zudilinS5Term_def, zudilinS5Term_def]
    norm_num [Nat.aperyNumber_three, ap_4, u_3, v_3, u_4, v_4]
  have h9 : zudilinS5 9 = 19812670128421276225257381645 := by
    rw [show (9 : ℕ) = 5 + 1 + 1 + 1 + 1 by rfl, zudilinS5_succ, zudilinS5_succ, zudilinS5_succ,
      zudilinS5_succ, h5, zudilinS5Term_def, zudilinS5Term_def, zudilinS5Term_def,
      zudilinS5Term_def]
    norm_num [ap_5, ap_6, ap_7, ap_8, u_5, v_5, u_6, v_6, u_7, v_7, u_8, v_8]
  exact ⟨h3, h5, h9⟩

private lemma zudilinS6_vals :
    zudilinS6 3 = 77919648 ∧ zudilinS6 5 = 579235565815840 ∧
      zudilinS6 9 = 48530932256714588079703552800 := by
  have h3 : zudilinS6 3 = 77919648 := by
    rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, zudilinS6_succ, zudilinS6_succ, zudilinS6_one,
      zudilinS6Term_def, zudilinS6Term_def]
    norm_num [Nat.aperyNumber_one, Nat.aperyNumber_two, zudilinU_one, zudilinV_one, u_2, v_2]
  have h5 : zudilinS6 5 = 579235565815840 := by
    rw [show (5 : ℕ) = 3 + 1 + 1 by rfl, zudilinS6_succ, zudilinS6_succ, h3,
      zudilinS6Term_def, zudilinS6Term_def]
    norm_num [Nat.aperyNumber_three, ap_4, u_3, v_3, u_4, v_4]
  have h9 : zudilinS6 9 = 48530932256714588079703552800 := by
    rw [show (9 : ℕ) = 5 + 1 + 1 + 1 + 1 by rfl, zudilinS6_succ, zudilinS6_succ, zudilinS6_succ,
      zudilinS6_succ, h5, zudilinS6Term_def, zudilinS6Term_def, zudilinS6Term_def,
      zudilinS6Term_def]
    norm_num [ap_5, ap_6, ap_7, ap_8, u_5, v_5, u_6, v_6, u_7, v_7, u_8, v_8]
  exact ⟨h3, h5, h9⟩

end SmallEvaluations

/-- At $(p, s) = (7, 1)$, the modulo-$7^4$ half-truncation supercongruence for $S_4$ holds. -/
theorem zudilinS4HalfPrimePowAt_seven_one : ZudilinS4HalfPrimePowAt 7 1 := by
  rw [zudilinS4HalfPrimePowAt_iff, show (7 ^ 1 + 1) / 2 = 4 by decide,
    show (7 ^ (1 - 1) + 1) / 2 = 1 by decide, zudilinS4_vals.2.1, zudilinS4_one]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 5) (d := -230037908600250471)
    (by decide) (by norm_num)).mpr (by norm_num)

/-- **Sharpness of the weaker $p^{4s}$ modulus on half-truncations ($p = 7$, $S_4$).** At
$(p, s) = (7, 1)$, $S_4(4) \not\equiv 7^2 S_4(1) \pmod{7^5}$. -/
theorem not_zudilinS4_half_modEq_pow_five_seven :
    ¬ Rat.QModEq (7 ^ 5) (zudilinS4 ((7 + 1) / 2)) ((7 : ℚ) ^ 2 * zudilinS4 1) := by
  rw [show (7 + 1) / 2 = 4 by decide, zudilinS4_vals.2.1, zudilinS4_one,
    qModEq_iff_dvd_of_pow_two_mul_sub (k := 5) (d := -230037908600250471) (by decide) (by norm_num)]
  norm_num

/-- At $(p, s) = (11, 1)$, the modulo-$11^4$ half-truncation supercongruence for $S_3$ holds. -/
theorem zudilinS3HalfPrimePowAt_eleven_one : ZudilinS3HalfPrimePowAt 11 1 := by
  rw [zudilinS3HalfPrimePowAt_iff, show (11 ^ 1 + 1) / 2 = 6 by decide,
    show (11 ^ (1 - 1) + 1) / 2 = 1 by decide, zudilinS3_vals.2, zudilinS3_one]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 20)
    (d := -3500688241157193636898232242875) (by decide) (by norm_num)).mpr (by norm_num)

/-- **Sharpness of the weaker $p^{4s}$ modulus on half-truncations ($p = 11$, $S_3$).** At
$(p, s) = (11, 1)$, $S_3(6) \not\equiv \left(\frac{5}{11}\right) 11^2 S_3(1) \pmod{11^5}$. -/
theorem not_zudilinS3_half_modEq_pow_five_eleven :
    ¬ Rat.QModEq (11 ^ 5) (zudilinS3 ((11 + 1) / 2))
        (((legendreSym 11 5 : ℤ) : ℚ) * (11 : ℚ) ^ 2 * zudilinS3 1) := by
  rw [show (11 + 1) / 2 = 6 by decide, zudilinS3_vals.2, zudilinS3_one,
    qModEq_iff_dvd_of_pow_two_mul_sub (k := 20)
      (d := -3500688241157193636898232242875) (by decide) (by norm_num)]
  norm_num

/-- At $(p, s) = (11, 1)$, the modulo-$11^4$ half-truncation supercongruence for $S_4$ holds. -/
theorem zudilinS4HalfPrimePowAt_eleven_one : ZudilinS4HalfPrimePowAt 11 1 := by
  rw [zudilinS4HalfPrimePowAt_iff, show (11 ^ 1 + 1) / 2 = 6 by decide,
    show (11 ^ (1 - 1) + 1) / 2 = 1 by decide, zudilinS4_vals.2.2, zudilinS4_one]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 19)
    (d := -3913888437630831013963784531895) (by decide) (by norm_num)).mpr (by norm_num)

/-- **Sharpness of the weaker $p^{4s}$ modulus on half-truncations ($p = 11$, $S_4$).** At
$(p, s) = (11, 1)$, $S_4(6) \not\equiv 11^2 S_4(1) \pmod{11^5}$. -/
theorem not_zudilinS4_half_modEq_pow_five_eleven :
    ¬ Rat.QModEq (11 ^ 5) (zudilinS4 ((11 + 1) / 2)) ((11 : ℚ) ^ 2 * zudilinS4 1) := by
  rw [show (11 + 1) / 2 = 6 by decide, zudilinS4_vals.2.2, zudilinS4_one,
    qModEq_iff_dvd_of_pow_two_mul_sub (k := 19)
      (d := -3913888437630831013963784531895) (by decide) (by norm_num)]
  norm_num

/-- **Sole exception $S_6(3^1)$ fails modulo $3^3$ while holding modulo $3^2$.** -/
theorem zudilinS6_three_one_modEq_sq_and_not_cube :
    Rat.QModEq (3 ^ 2) (zudilinS6 3) (((legendreSym 3 (-2) : ℤ) : ℚ) * 3 * zudilinS6 1) ∧
      ¬ ZudilinS6PrimePowAt 3 1 := by
  rw [zudilinS6PrimePowAt_iff, mul_one, pow_one, Nat.sub_self, pow_zero, zudilinS6_vals.1,
    zudilinS6_one]
  refine ⟨?_, ?_⟩
  · exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 0) (d := 77919552) (by decide)
      (by norm_num)).mpr (by norm_num)
  · rw [qModEq_iff_dvd_of_pow_two_mul_sub (k := 0) (d := 77919552) (by decide) (by norm_num)]
    norm_num

/-- Standalone refutation `¬ ZudilinS6PrimePowAt 3 1` for the sole exceptional pair $(3, 1)$. -/
theorem not_zudilinS6PrimePowAt_three_one : ¬ ZudilinS6PrimePowAt 3 1 :=
  zudilinS6_three_one_modEq_sq_and_not_cube.2

/-- Recovery of the $S_6$ prime-power supercongruence at $(p, s) = (3, 2)$ modulo $3^6 = 729$. -/
theorem zudilinS6PrimePowAt_three_two : ZudilinS6PrimePowAt 3 2 := by
  rw [zudilinS6PrimePowAt_iff, show 3 ^ 2 = 9 by rfl, show 3 ^ (2 - 1) = 3 by rfl,
    zudilinS6_vals.2.2, zudilinS6_vals.1]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 0)
    (d := 48530932256714588079469793856) (by decide) (by norm_num)).mpr (by norm_num)

/-- Verified $S_6$ supercongruence at $(p, s) = (5, 1)$ modulo $5^3 = 125$. -/
theorem zudilinS6PrimePowAt_five_one : ZudilinS6PrimePowAt 5 1 := by
  rw [zudilinS6PrimePowAt_iff, pow_one, Nat.sub_self, pow_zero, zudilinS6_vals.2.1, zudilinS6_one]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 0) (d := 579235565816000) (by decide)
    (by norm_num)).mpr (by norm_num)

/-- Verified Guillera prime supercongruence for $S_1(3)$ modulo $3^3 = 27$. -/
theorem guilleraFibLucasS1PrimeAt_three : GuilleraFibLucasS1PrimeAt 3 := by
  rw [guilleraFibLucasS1PrimeAt_iff, zudilinS1_vals.2.1]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 20) (d := -15829155) (by decide)
    (by norm_num)).mpr (by norm_num)

/-- Verified Guillera prime supercongruence for $S_1(5)$ modulo $5^3 = 125$. -/
theorem guilleraFibLucasS1PrimeAt_five : GuilleraFibLucasS1PrimeAt 5 := by
  rw [guilleraFibLucasS1PrimeAt_iff, zudilinS1_vals.2.2.1]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 39) (d := 9189653878125) (by decide)
    (by norm_num)).mpr (by norm_num)

/-- Verified Guillera prime supercongruence for $S_2(3)$ modulo $3^3 = 27$. -/
theorem guilleraFibLucasS2PrimeAt_three : GuilleraFibLucasS2PrimeAt 3 := by
  rw [guilleraFibLucasS2PrimeAt_iff, zudilinS2_vals.2.1]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 20) (d := 19875591) (by decide)
    (by norm_num)).mpr (by norm_num)

/-- Verified Guillera prime supercongruence for $S_2(5)$ modulo $5^3 = 125$. -/
theorem guilleraFibLucasS2PrimeAt_five : GuilleraFibLucasS2PrimeAt 5 := by
  rw [guilleraFibLucasS2PrimeAt_iff, zudilinS2_vals.2.2.1]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 43) (d := 61625586356125) (by decide)
    (by norm_num)).mpr (by norm_num)

/-- Verified prime-power supercongruence for $S_1(3^2)$ modulo $3^6 = 729$. -/
theorem zudilinS1PrimePowAt_three_two : ZudilinS1PrimePowAt 3 2 := by
  rw [zudilinS1PrimePowAt_iff, show 3 ^ 2 = 9 by rfl, show 3 ^ (2 - 1) = 3 by rfl]
  refine (qModEq_iff_dvd_of_pow_two_mul_sub (k := 96)
    (d := -2126575830098130382013217030000) (by decide) ?_).mpr (by norm_num)
  rw [mul_sub, zudilinS1_vals.2.2.2, zudilinS1_vals.2.1]; norm_num

/-- Verified prime-power supercongruence for $S_2(3^2)$ modulo $3^6 = 729$. -/
theorem zudilinS2PrimePowAt_three_two : ZudilinS2PrimePowAt 3 2 := by
  rw [zudilinS2PrimePowAt_iff, show 3 ^ 2 = 9 by rfl, show 3 ^ (2 - 1) = 3 by rfl]
  refine (qModEq_iff_dvd_of_pow_two_mul_sub (k := 96)
    (d := 4631206957610856777820589753520) (by decide) ?_).mpr (by norm_num)
  rw [mul_sub, zudilinS2_vals.2.2.2, zudilinS2_vals.2.1]; norm_num

/-- Verified half-truncation prime-power supercongruence for $S_1((3^2+1)/2)$ modulo $3^6 = 729$. -/
theorem zudilinS1HalfPrimePowAt_three_two : ZudilinS1HalfPrimePowAt 3 2 := by
  rw [zudilinS1HalfPrimePowAt_iff, show (3 ^ 2 + 1) / 2 = 5 by decide,
    show (3 ^ (2 - 1) + 1) / 2 = 2 by decide, zudilinS1_vals.2.2.1, zudilinS1_vals.1]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 39) (d := -12456981293715) (by decide)
    (by norm_num)).mpr (by norm_num)

/-- Verified half-truncation prime-power supercongruence for $S_2((3^2+1)/2)$ modulo $3^6 = 729$. -/
theorem zudilinS2HalfPrimePowAt_three_two : ZudilinS2HalfPrimePowAt 3 2 := by
  rw [zudilinS2HalfPrimePowAt_iff, show (3 ^ 2 + 1) / 2 = 5 by decide,
    show (3 ^ (2 - 1) + 1) / 2 = 2 by decide, zudilinS2_vals.2.2.1, zudilinS2_vals.1]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 43) (d := 386462552887197) (by decide)
    (by norm_num)).mpr (by norm_num)

/-- Verified supercongruence for $S_3(3)$ modulo $3^5 = 243$. -/
theorem zudilinS3PrimePowAt_three_one : ZudilinS3PrimePowAt 3 1 := by
  rw [zudilinS3PrimePowAt_iff, pow_one, Nat.sub_self, pow_zero, zudilinS3_vals.1, zudilinS3_one]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 6) (d := 6911868969675) (by decide)
    (by norm_num)).mpr (by norm_num)

/-- Verified supercongruence for $S_4(3)$ modulo $3^5 = 243$. -/
theorem zudilinS4PrimePowAt_three_one : ZudilinS4PrimePowAt 3 1 := by
  rw [zudilinS4PrimePowAt_iff, pow_one, Nat.sub_self, pow_zero, zudilinS4_vals.1, zudilinS4_one]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 5) (d := 7727704047189) (by decide)
    (by norm_num)).mpr (by norm_num)

/-- Verified half-truncation supercongruence for $S_3((3+1)/2)$ modulo $3^4 = 81$. -/
theorem zudilinS3HalfPrimePowAt_three_one : ZudilinS3HalfPrimePowAt 3 1 :=
  zudilinS3PrimePowAt_three_one.toHalf_one (by decide)

/-- Verified half-truncation supercongruence for $S_4((3+1)/2)$ modulo $3^4 = 81$. -/
theorem zudilinS4HalfPrimePowAt_three_one : ZudilinS4HalfPrimePowAt 3 1 :=
  zudilinS4PrimePowAt_three_one.toHalf_one (by decide)

/-- Verified Apéry--Pell supercongruence for $S_5(3)$ modulo $3^3 = 27$. -/
theorem zudilinS5PrimePowAt_three_one : ZudilinS5PrimePowAt 3 1 := by
  rw [zudilinS5PrimePowAt_iff, pow_one, Nat.sub_self, pow_zero, zudilinS5_vals.1, zudilinS5_one]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 0) (d := 31810563) (by decide)
    (by norm_num)).mpr (by norm_num)

/-- Verified Apéry--Pell supercongruence for $S_5(3^2)$ modulo $3^6 = 729$. -/
theorem zudilinS5PrimePowAt_three_two : ZudilinS5PrimePowAt 3 2 := by
  rw [zudilinS5PrimePowAt_iff, show 3 ^ 2 = 9 by rfl, show 3 ^ (2 - 1) = 3 by rfl,
    zudilinS5_vals.2.2, zudilinS5_vals.1]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 0)
    (d := 19812670128421276225257381645) (by decide) (by norm_num)).mpr (by norm_num)

/-- Verified Apéry--Pell supercongruence for $S_5(5)$ modulo $5^3 = 125$. -/
theorem zudilinS5PrimePowAt_five_one : ZudilinS5PrimePowAt 5 1 := by
  rw [zudilinS5PrimePowAt_iff, pow_one, Nat.sub_self, pow_zero, zudilinS5_vals.2.1, zudilinS5_one]
  exact (qModEq_iff_dvd_of_pow_two_mul_sub (k := 0) (d := 236471929520250) (by decide)
    (by norm_num)).mpr (by norm_num)

end Papers.arxiv_2602_06679
