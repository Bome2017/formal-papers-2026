module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Chen, Haolun Tang, Jingyi Zhan,
   "Formalization of Amicable Numbers Theory", arXiv:2601.07444,
   https://arxiv.org/abs/2601.07444. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07444.Defs
public import Papers.arxiv_2601_07444.ThabitEuler
import Papers.arxiv_2601_07444.PrimalityCert

/-!
# Verified Historical Examples of Amicable, Betrothed, and Sociable Numbers

This module verifies every concrete numerical example from *Formalization of Amicable Numbers
Theory* (`arXiv:2601.07444`, `main.tex`), strictly under standard Lean axioms without
`native_decide` (using multiplicativity of `σ`, Thābit's/Euler's rules, and kernel-checked Lucas
primality certificates):

* Five historical amicable pairs (`knownAmicablePairs`): Pythagorean `(220, 284)`, Paganini
  `(1184, 1210)`, Euler `(2620, 2924)` and `(5020, 5564)`, and Fermat `(17296, 18416)`, plus
  Descartes' pair `(9363584, 9437056)` (`main.tex:92, 323, 881, 906--911`).
* Non-Thābit verification for Paganini's pair `(1184, 1210)` (`main.tex:158`) and non-primality of
  `rThabit 2 = 287` (`main.tex:156`).
* Abundant/deficient classification of `(220, 284)` (`main.tex:352`).
* Thābit witnesses at `n = 2`, `n = 4`, `n = 7` (`main.tex:156, 929--930`) and Euler witnesses at
  `(m, n) = (3, 4)` (non-vacuity for `EulerRuleStatement`) and `(m, n) = (1, 8)` producing
  `(2172649216, 2181168896)` (`main.tex:504`).
* Betrothed pairs `(48, 75)` and `(140, 195)` (`main.tex:203, 436`).
* Poulet's sociable 5-cycle `[12496, 14288, 15472, 14536, 14264]` (`main.tex:213, 454`).

## Main definitions

* `Papers.arxiv_2601_07444.knownAmicablePairs`: the five historically verified amicable pairs.
* `Papers.arxiv_2601_07444.pouletCycle`: Poulet's 1918 sociable cycle of length `5`.

## Main results

* `Papers.arxiv_2601_07444.isAmicablePair_220_284`, `isAmicablePair_1184_1210`,
  `isAmicablePair_2620_2924`, `isAmicablePair_5020_5564`, `isAmicablePair_17296_18416`,
  `isAmicablePair_9363584_9437056`, `isAmicablePair_euler_1_8`.
* `Papers.arxiv_2601_07444.isBetrothedPair_48_75`, `isBetrothedPair_140_195`.
* `Papers.arxiv_2601_07444.isSociableCycle_poulet`.
-/

public section

namespace Papers.arxiv_2601_07444

open Finset

/-! ### Private Multiplicative Divisor-Sum and Primality Helpers -/

private lemma sigma_two_pow_mul_prime {n k p : ℕ} (h : n = 2 ^ k * p) (hp : p.Prime)
    (hcop : (2 ^ k).Coprime p) :
    ∑ d ∈ n.divisors, d = (2 ^ (k + 1) - 1) * (p + 1) := by
  rw [h, sum_divisors_mul_of_coprime hcop, sum_divisors_two_pow, sum_divisors_prime hp]

private lemma sigma_two_pow_mul_two_primes {n k p q : ℕ} (h : n = 2 ^ k * (p * q))
    (hp : p.Prime) (hq : q.Prime) (hcop1 : (2 ^ k).Coprime (p * q)) (hcop2 : p.Coprime q) :
    ∑ d ∈ n.divisors, d = (2 ^ (k + 1) - 1) * ((p + 1) * (q + 1)) := by
  rw [h, sum_divisors_mul_of_coprime hcop1, sum_divisors_mul_of_coprime hcop2,
    sum_divisors_two_pow, sum_divisors_prime hp, sum_divisors_prime hq]

private lemma prime_191 : Nat.Prime 191 :=
  prime_of_lucas_cert 191 19 [(2, 1), (5, 1), (19, 1)]
    (by decide) (by decide) (by rfl) (by decide) (by rfl) (by decide)

private lemma prime_193 : Nat.Prime 193 :=
  prime_of_lucas_cert 193 5 [(2, 6), (3, 1)]
    (by decide) (by decide) (by rfl) (by decide) (by rfl) (by decide)

private lemma prime_251 : Nat.Prime 251 :=
  prime_of_lucas_cert 251 6 [(2, 1), (5, 3)]
    (by decide) (by decide) (by rfl) (by decide) (by rfl) (by decide)

private lemma prime_257 : Nat.Prime 257 :=
  prime_of_lucas_cert 257 3 [(2, 8)]
    (by decide) (by decide) (by rfl) (by decide) (by rfl) (by decide)

private lemma prime_383 : Nat.Prime 383 :=
  prime_of_lucas_cert 383 5 [(2, 1), (191, 1)]
    (by decide) (by decide) (by rfl)
    (by
      intro qe hqe
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
      rcases hqe with rfl | rfl
      · decide
      · exact prime_191)
    (by rfl) (by decide)

private lemma prime_967 : Nat.Prime 967 :=
  prime_of_lucas_cert 967 5 [(2, 1), (3, 1), (7, 1), (23, 1)]
    (by decide) (by decide) (by rfl) (by decide) (by rfl) (by decide)

private lemma prime_1031 : Nat.Prime 1031 :=
  prime_of_lucas_cert 1031 14 [(2, 1), (5, 1), (103, 1)]
    (by decide) (by decide) (by rfl) (by decide) (by rfl) (by decide)

private lemma prime_1151 : Nat.Prime 1151 :=
  prime_of_lucas_cert 1151 17 [(2, 1), (5, 2), (23, 1)]
    (by decide) (by decide) (by rfl) (by decide) (by rfl) (by decide)

private lemma prime_1783 : Nat.Prime 1783 :=
  prime_of_lucas_cert 1783 10 [(2, 1), (3, 4), (11, 1)]
    (by decide) (by decide) (by rfl) (by decide) (by rfl) (by decide)

private lemma prime_2063 : Nat.Prime 2063 :=
  prime_of_lucas_cert 2063 5 [(2, 1), (1031, 1)]
    (by decide) (by decide) (by rfl)
    (by
      intro qe hqe
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
      rcases hqe with rfl | rfl
      · decide
      · exact prime_1031)
    (by rfl) (by decide)

private lemma prime_33023 : Nat.Prime 33023 :=
  prime_of_lucas_cert 33023 5 [(2, 1), (11, 1), (19, 1), (79, 1)]
    (by decide) (by decide) (by rfl) (by decide) (by rfl) (by decide)

private lemma prime_73727 : Nat.Prime 73727 :=
  prime_of_lucas_cert 73727 5 [(2, 1), (191, 1), (193, 1)]
    (by decide) (by decide) (by rfl)
    (by
      intro qe hqe
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
      rcases hqe with rfl | rfl | rfl
      · decide
      · exact prime_191
      · exact prime_193)
    (by rfl) (by decide)

private lemma prime_8520191 : Nat.Prime 8520191 :=
  prime_of_lucas_cert 8520191 11 [(2, 1), (5, 1), (7, 1), (59, 1), (2063, 1)]
    (by decide) (by decide) (by rfl)
    (by
      intro qe hqe
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqe
      rcases hqe with rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · exact prime_2063)
    (by rfl) (by decide)

/-! ### Verified Historical Amicable Pairs -/

/-- Proper divisor sum `s(220) = 284` (`main.tex:303`). -/
theorem properDivisorSum_220 : properDivisorSum 220 = 284 := by
  rw [properDivisorSum_eq_sum_divisors_sub,
    sigma_two_pow_mul_two_primes (n := 220) (k := 2) (p := 5) (q := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

/-- Proper divisor sum `s(284) = 220` (`main.tex:305`). -/
theorem properDivisorSum_284 : properDivisorSum 284 = 220 := by
  rw [properDivisorSum_eq_sum_divisors_sub,
    sigma_two_pow_mul_prime (n := 284) (k := 2) (p := 71) (by decide) (by decide) (by decide)]
  decide

/-- The Pythagorean amicable pair `(220, 284)` (`main.tex:311, 907`). -/
theorem isAmicablePair_220_284 : IsAmicablePair 220 284 :=
  isAmicablePair_of_properDivisorSum (by decide) (by decide) (by decide)
    properDivisorSum_220 properDivisorSum_284

/-- `220` is abundant (`main.tex:352`). -/
theorem abundant_220 : Nat.Abundant 220 :=
  ((isAmicablePair_220_284.lt_iff).mp (by decide)).1

/-- `284` is deficient (`main.tex:352`). -/
theorem deficient_284 : Nat.Deficient 284 :=
  ((isAmicablePair_220_284.lt_iff).mp (by decide)).2

/-- Paganini's amicable pair `(1184, 1210)` (`main.tex:323, 908`). -/
theorem isAmicablePair_1184_1210 : IsAmicablePair 1184 1210 := by
  rw [isAmicablePair_iff_sum_divisors (by decide) (by decide) (by decide)]
  constructor
  · rw [sigma_two_pow_mul_prime (n := 1184) (k := 5) (p := 37)
      (by decide) (by decide) (by decide)]
    decide
  · have h1210 : (1210 : ℕ) = 2 ^ 1 * (5 * 11 ^ 2) := by decide
    have hcop1 : (2 ^ 1).Coprime (5 * 11 ^ 2) := by decide
    have hcop2 : (5 : ℕ).Coprime (11 ^ 2) := by decide
    rw [h1210, sum_divisors_mul_of_coprime hcop1, sum_divisors_mul_of_coprime hcop2,
      sum_divisors_two_pow, sum_divisors_prime (by decide : Nat.Prime 5),
      sum_divisors_prime_pow (by decide : Nat.Prime 11) 2]
    decide

/-- Paganini's pair `(1184, 1210)` cannot be generated by Thābit's formula for any `k`
(`main.tex:158`). -/
theorem not_thabit_1184_1210 (k : ℕ) :
    (mThabit k, nThabit k) ≠ (1184, 1210) ∧ (mThabit k, nThabit k) ≠ (1210, 1184) := by
  constructor
  · intro heq
    have hn : nThabit k = 1210 := congr_arg Prod.snd heq
    rcases k with _ | k
    · exact absurd hn (by decide)
    · have h4 : 4 ∣ nThabit (k + 1) := four_dvd_nThabit (by omega)
      rw [hn] at h4
      exact absurd h4 (by decide)
  · intro heq
    have hm : mThabit k = 1210 := congr_arg Prod.fst heq
    rcases k with _ | k
    · exact absurd hm (by decide)
    · have h4 : 4 ∣ mThabit (k + 1) := four_dvd_mThabit (by omega)
      rw [hm] at h4
      exact absurd h4 (by decide)

/-- Euler's amicable pair `(2620, 2924)` (`main.tex:323, 909`). -/
theorem isAmicablePair_2620_2924 : IsAmicablePair 2620 2924 := by
  rw [isAmicablePair_iff_sum_divisors (by decide) (by decide) (by decide)]
  constructor
  · rw [sigma_two_pow_mul_two_primes (n := 2620) (k := 2) (p := 5) (q := 131)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [sigma_two_pow_mul_two_primes (n := 2924) (k := 2) (p := 17) (q := 43)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide

/-- Euler's amicable pair `(5020, 5564)` (`main.tex:323, 910`). -/
theorem isAmicablePair_5020_5564 : IsAmicablePair 5020 5564 := by
  rw [isAmicablePair_iff_sum_divisors (by decide) (by decide) (by decide)]
  constructor
  · rw [sigma_two_pow_mul_two_primes (n := 5020) (k := 2) (p := 5) (q := 251)
      (by decide) (by decide) prime_251 (by decide) (by decide)]
    decide
  · rw [sigma_two_pow_mul_two_primes (n := 5564) (k := 2) (p := 13) (q := 107)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide

/-- Thābit's rule at `n = 2` (`k = 1`) produces `(220, 284)` (`main.tex:156, 929`). -/
theorem thabit_rule_holds_n2 : IsAmicablePair (mThabit 1) (nThabit 1) :=
  thabit_rule_general 1 (by decide) (by decide) (by decide) (by decide)

/-- At `n = 3` (`k = 2`), `rThabit 2 = 287 = 7 * 41` is composite (`main.tex:156`). -/
theorem not_prime_rThabit_n3 : ¬ (rThabit 2).Prime := by
  change ¬ Nat.Prime 287
  intro hp
  have hd : 7 ∣ 287 := ⟨41, by decide⟩
  rcases hp.eq_one_or_self_of_dvd 7 hd with h | h <;> omega

/-- Thābit's rule at `n = 4` (`k = 3`) produces Fermat's pair `(17296, 18416)`
(`main.tex:156, 930`). -/
theorem thabit_rule_holds_n4 : IsAmicablePair (mThabit 3) (nThabit 3) :=
  thabit_rule_general 3 (by decide) (by decide) (by decide) prime_1151

/-- Fermat's amicable pair `(17296, 18416)` (`main.tex:323, 911`). -/
theorem isAmicablePair_17296_18416 : IsAmicablePair 17296 18416 :=
  thabit_rule_holds_n4

/-- Thābit's rule at `n = 7` (`k = 6`) produces Descartes' pair `(9363584, 9437056)`
(`main.tex:92`). -/
theorem thabit_rule_holds_n7 : IsAmicablePair (mThabit 6) (nThabit 6) :=
  thabit_rule_general 6 (by decide) prime_191 prime_383 prime_73727

/-- Descartes' amicable pair `(9363584, 9437056)` (`main.tex:92`). -/
theorem isAmicablePair_9363584_9437056 : IsAmicablePair 9363584 9437056 :=
  thabit_rule_holds_n7

/-- The list of five historically verified amicable pairs (`main.tex:323, 881`). -/
def knownAmicablePairs : List (ℕ × ℕ) :=
  [(220, 284), (1184, 1210), (2620, 2924), (5020, 5564), (17296, 18416)]

/-- Every pair in `knownAmicablePairs` is an amicable pair. -/
theorem isAmicablePair_of_mem_knownAmicablePairs {p : ℕ × ℕ} (hp : p ∈ knownAmicablePairs) :
    IsAmicablePair p.1 p.2 := by
  simp only [knownAmicablePairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact isAmicablePair_220_284
  · exact isAmicablePair_1184_1210
  · exact isAmicablePair_2620_2924
  · exact isAmicablePair_5020_5564
  · exact isAmicablePair_17296_18416

/-- All five historically verified amicable pairs have both members even (`main.tex:526`). -/
theorem even_of_mem_knownAmicablePairs {p : ℕ × ℕ} (hp : p ∈ knownAmicablePairs) :
    Even p.1 ∧ Even p.2 := by
  simp only [knownAmicablePairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-! ### Euler's Rule Concrete Witnesses -/

/-- Non-vacuity witness for literal `EulerRuleStatement 4 3` (`1 < 3 < 4`), yielding Fermat's pair
`(17296, 18416)`. -/
theorem euler_rule_holds_m3_n4 : IsAmicablePair (mEuler 4 3) (nEuler 4 3) :=
  (euler_rule_statement 4 3).apply (by decide) (by decide) (by decide) (by decide) prime_1151

/-- Euler's rule at `(m, n) = (1, 8)` produces the amicable pair `(2172649216, 2181168896)`
(`main.tex:504`). -/
theorem isAmicablePair_euler_1_8 : IsAmicablePair 2172649216 2181168896 :=
  euler_rule 8 1 (by decide) (by decide) prime_257 prime_33023 prime_8520191

/-! ### Verified Betrothed Pairs and Poulet's Sociable 5-Cycle -/

/-- The smallest betrothed pair `(48, 75)` (`main.tex:203, 436`). -/
theorem isBetrothedPair_48_75 : IsBetrothedPair 48 75 := by
  rw [isBetrothedPair_iff_sum_divisors (by decide) (by decide) (by decide)]
  constructor
  · rw [sigma_two_pow_mul_prime (n := 48) (k := 4) (p := 3) (by decide) (by decide) (by decide)]
    decide
  · have h75 : (75 : ℕ) = 3 * 5 ^ 2 := by decide
    have hcop : (3 : ℕ).Coprime (5 ^ 2) := by decide
    rw [h75, sum_divisors_mul_of_coprime hcop, sum_divisors_prime (by decide : Nat.Prime 3),
      sum_divisors_prime_pow (by decide : Nat.Prime 5) 2]
    decide

/-- The second smallest betrothed pair `(140, 195)` (`main.tex:436`). -/
theorem isBetrothedPair_140_195 : IsBetrothedPair 140 195 := by
  rw [isBetrothedPair_iff_sum_divisors (by decide) (by decide) (by decide)]
  constructor
  · rw [sigma_two_pow_mul_two_primes (n := 140) (k := 2) (p := 5) (q := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  · have h195 : (195 : ℕ) = 3 * (5 * 13) := by decide
    have hcop1 : (3 : ℕ).Coprime (5 * 13) := by decide
    have hcop2 : (5 : ℕ).Coprime 13 := by decide
    rw [h195, sum_divisors_mul_of_coprime hcop1, sum_divisors_mul_of_coprime hcop2,
      sum_divisors_prime (by decide : Nat.Prime 3),
      sum_divisors_prime (by decide : Nat.Prime 5),
      sum_divisors_prime (by decide : Nat.Prime 13)]

/-- Poulet's 1918 sociable cycle of length `5` (`main.tex:213, 454`). -/
def pouletCycle : List ℕ :=
  [12496, 14288, 15472, 14536, 14264]

private lemma properDivisorSum_12496 : properDivisorSum 12496 = 14288 := by
  rw [properDivisorSum_eq_sum_divisors_sub,
    sigma_two_pow_mul_two_primes (n := 12496) (k := 4) (p := 11) (q := 71)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

private lemma properDivisorSum_14288 : properDivisorSum 14288 = 15472 := by
  rw [properDivisorSum_eq_sum_divisors_sub,
    sigma_two_pow_mul_two_primes (n := 14288) (k := 4) (p := 19) (q := 47)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

private lemma properDivisorSum_15472 : properDivisorSum 15472 = 14536 := by
  rw [properDivisorSum_eq_sum_divisors_sub,
    sigma_two_pow_mul_prime (n := 15472) (k := 4) (p := 967) (by decide) prime_967 (by decide)]
  decide

private lemma properDivisorSum_14536 : properDivisorSum 14536 = 14264 := by
  rw [properDivisorSum_eq_sum_divisors_sub,
    sigma_two_pow_mul_two_primes (n := 14536) (k := 3) (p := 23) (q := 79)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

private lemma properDivisorSum_14264 : properDivisorSum 14264 = 12496 := by
  rw [properDivisorSum_eq_sum_divisors_sub,
    sigma_two_pow_mul_prime (n := 14264) (k := 3) (p := 1783) (by decide) prime_1783 (by decide)]
  decide

/-- Verification that Poulet's 5-element list is a sociable cycle (`main.tex:213, 454`). -/
theorem isSociableCycle_poulet : IsSociableCycle pouletCycle := by
  apply isSociableCycle_of_spec (by decide) (by decide) (by decide)
  intro i hi
  simp only [pouletCycle, List.length_cons, List.length_nil] at hi ⊢
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  · exact properDivisorSum_12496
  · exact properDivisorSum_14288
  · exact properDivisorSum_15472
  · exact properDivisorSum_14536
  · exact properDivisorSum_14264

end Papers.arxiv_2601_07444
