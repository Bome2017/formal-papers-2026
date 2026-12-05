module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sittinon Jirattikansakul, Teeradej
   Kittipassorn, Kraiwich Kongsiri, Nitipon Moonwichit, Kirati Sriamorn, "Congruences via
   Partitions with Exactly Two Part Sizes", arXiv:2604.25394, https://arxiv.org/abs/2604.25394.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2604_25394.MultisetCounting
public import Papers.arxiv_2604_25394.Partitions

import PaperLib.NumberTheory.Zsqrtd.TwoSquareCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arithmetic-Progression Divisor Congruences and Parity Corollaries

This module formalizes the arithmetic-progression congruences, divisor-sum divisibility proofs,
parity corollaries, and concluding observations from `partsat_2.tex`
(`arXiv:2604.25394`) under standard Lean axioms:

- Unconditional proof of the main congruence
  $\sum_{1 \le k < \sqrt{N}} \sigma_0(N - k^2) \equiv 0 \pmod 4$ (`thm_sat`) for all five Keith
  progressions $N = A n + B$ with $(A, B) \in \{(16, 14), (36, 30), (72, 42), (196, 70),
  (252, 114)\}$, via `Nat.four_dvd_sum_sigma_zero_sub_sq_of_mod_four_eq_two`.
- Unconditional proof of Keith's partition congruence $\nu_2(A n + B) \equiv 0 \pmod 4$
  (`keith_nu_two_mod_four`) via `doublecount`, `thm_sat`, and $8 \mid \sigma_1(A n + B)$.
- Parity corollaries on odd indices (`corolldiv2`) and indices coprime to $3$ (`corolldiv3`).
- Unconditional proofs of the $8n + 6$ and $16n + 6$ congruences from Section 5
  (`sum_sigma_zero_sub_sq_eight_mul_add_six`, `sum_sigma_zero_sub_sq_sixteen_mul_add_six`), plus the
  open necessity statement `ConjectureTwo`.

## Main declarations

- `keithPairs`, `keithPairs_def`, `mem_keithPairs`.
- `not_isSumTwoSquares_of_mem_keithPairs`, `mod_four_eq_two_of_mem_keithPairs`,
  `eight_dvd_sigma_one_of_mem_keithPairs`.
- `thm_sat`, `keith_nu_two_mod_four`, `corolldiv2`, `corolldiv3`.
- `sum_sigma_zero_sub_sq_eight_mul_add_six`, `sum_sigma_zero_sub_sq_sixteen_mul_add_six`,
  `ConjectureTwo`, `conjectureTwo_def`.
- Concrete witnesses: `thm_sat_fourteen`, `thm_sat_thirty`, `keith_nu_two_mod_four_fourteen`,
  `keith_nu_two_mod_four_thirty`, `corolldiv2_fourteen`, `corolldiv2_seventy`, `corolldiv3_thirty`,
  `sum_sigma_zero_sub_sq_six`.

## Source correspondence

- `partsat_2.tex`, Section 1 (Introduction): `keith_nu_two_mod_four` (Keith's congruence),
  `thm_sat` (Theorem 1), `corolldiv2` (Corollary 2), `corolldiv3` (Corollary 3).
- `partsat_2.tex`, Section 3 (Proof of Theorem 1): `not_isSumTwoSquares_of_mem_keithPairs`,
  `mod_four_eq_two_of_mem_keithPairs`, `eight_dvd_sigma_one_of_mem_keithPairs`.
- `partsat_2.tex`, Section 4 (Proofs of Corollaries): `corolldiv2`, `corolldiv3`.
- `partsat_2.tex`, Section 5 (Concluding Remarks): `sum_sigma_zero_sub_sq_eight_mul_add_six`,
  `sum_sigma_zero_sub_sq_sixteen_mul_add_six` (unconditional proof of Conjecture 7), and
  `ConjectureTwo` (Conjecture 8).
-/

@[expose] public section

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace Papers.arxiv_2604_25394

/-! ### Keith arithmetic progressions and modular obstructions -/

/-- The five arithmetic-progression coefficient pairs `(A, B)` considered by Keith. -/
def keithPairs : Finset (ℕ × ℕ) :=
  {(16, 14), (36, 30), (72, 42), (196, 70), (252, 114)}

/-- Definitional unfolding of `keithPairs`. -/
theorem keithPairs_def :
    keithPairs = {(16, 14), (36, 30), (72, 42), (196, 70), (252, 114)} :=
  rfl

/-- Membership characterization for `keithPairs`. -/
@[simp, grind =]
theorem mem_keithPairs {p : ℕ × ℕ} :
    p ∈ keithPairs ↔
      p = (16, 14) ∨ p = (36, 30) ∨ p = (72, 42) ∨ p = (196, 70) ∨ p = (252, 114) := by
  simp [keithPairs_def]

private lemma sq_mod_three (x : ℕ) : x ^ 2 % 3 = 0 ∨ x ^ 2 % 3 = 1 := by
  have h : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := by simp [sq, Nat.mul_mod]
  rw [h]
  have hx : x % 3 < 3 := Nat.mod_lt x (by decide)
  interval_cases (x % 3) <;> decide

private lemma sq_mod_four (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have h : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by simp [sq, Nat.mul_mod]
  rw [h]
  have hx : x % 4 < 4 := Nat.mod_lt x (by decide)
  interval_cases (x % 4) <;> decide

private lemma sq_mod_seven (x : ℕ) :
    x ^ 2 % 7 = 0 ∨ x ^ 2 % 7 = 1 ∨ x ^ 2 % 7 = 2 ∨ x ^ 2 % 7 = 4 := by
  have h : x ^ 2 % 7 = (x % 7) ^ 2 % 7 := by simp [sq, Nat.mul_mod]
  rw [h]
  have hx : x % 7 < 7 := Nat.mod_lt x (by decide)
  interval_cases (x % 7) <;> decide

private lemma sq_mod_eight (x : ℕ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by simp [sq, Nat.mul_mod]
  rw [h]
  have hx : x % 8 < 8 := Nat.mod_lt x (by decide)
  interval_cases (x % 8) <;> decide

private lemma not_isSumTwoSquares_of_mod_eight_eq_six {N : ℕ} (hN : N % 8 = 6) :
    ¬ IsSumTwoSquares N := by
  rw [isSumTwoSquares_iff]
  rintro ⟨a, b, hab⟩
  rcases sq_mod_eight a with ha | ha | ha <;> rcases sq_mod_eight b with hb | hb | hb <;> omega

private lemma not_isSumTwoSquares_of_dvd_three_not_dvd_nine {N : ℕ} (h3 : 3 ∣ N)
    (h9 : ¬ 9 ∣ N) : ¬ IsSumTwoSquares N := by
  rw [isSumTwoSquares_iff]
  rintro ⟨a, b, hab⟩
  have hmod : (a ^ 2 + b ^ 2) % 3 = 0 := by
    rw [hab]
    exact Nat.mod_eq_zero_of_dvd h3
  have ha3 : 3 ∣ a := by
    rcases sq_mod_three a with ha | ha <;> rcases sq_mod_three b with hb | hb
    · exact Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero ha)
    · omega
    · omega
    · omega
  have hb3 : 3 ∣ b := by
    rcases sq_mod_three a with ha | ha <;> rcases sq_mod_three b with hb | hb
    · exact Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hb)
    · omega
    · omega
    · omega
  obtain ⟨a', rfl⟩ := ha3
  obtain ⟨b', rfl⟩ := hb3
  exact h9 ⟨a' ^ 2 + b' ^ 2, by rw [← hab]; ring⟩

private lemma not_isSumTwoSquares_of_dvd_seven_not_dvd_fortyNine {N : ℕ} (h7 : 7 ∣ N)
    (h49 : ¬ 49 ∣ N) : ¬ IsSumTwoSquares N := by
  rw [isSumTwoSquares_iff]
  rintro ⟨a, b, hab⟩
  have hmod : (a ^ 2 + b ^ 2) % 7 = 0 := by
    rw [hab]
    exact Nat.mod_eq_zero_of_dvd h7
  have ha7 : 7 ∣ a := by
    rcases sq_mod_seven a with ha | ha | ha | ha <;>
      rcases sq_mod_seven b with hb | hb | hb | hb <;>
      first | exact (by decide : Nat.Prime 7).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero ha) | omega
  have hb7 : 7 ∣ b := by
    rcases sq_mod_seven a with ha | ha | ha | ha <;>
      rcases sq_mod_seven b with hb | hb | hb | hb <;>
      first | exact (by decide : Nat.Prime 7).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hb) | omega
  obtain ⟨a', rfl⟩ := ha7
  obtain ⟨b', rfl⟩ := hb7
  exact h49 ⟨a' ^ 2 + b' ^ 2, by rw [← hab]; ring⟩

/-- No term `A * n + B` with `(A, B) ∈ keithPairs` is a sum of two squares. -/
theorem not_isSumTwoSquares_of_mem_keithPairs {A B : ℕ} (hAB : (A, B) ∈ keithPairs) (n : ℕ) :
    ¬ IsSumTwoSquares (A * n + B) := by
  rcases mem_keithPairs.mp hAB with h | h | h | h | h <;> cases h
  · exact not_isSumTwoSquares_of_mod_eight_eq_six (by omega)
  · exact not_isSumTwoSquares_of_dvd_three_not_dvd_nine ⟨12 * n + 10, by ring⟩ (by omega)
  · exact not_isSumTwoSquares_of_dvd_three_not_dvd_nine ⟨24 * n + 14, by ring⟩ (by omega)
  · exact not_isSumTwoSquares_of_dvd_seven_not_dvd_fortyNine ⟨28 * n + 10, by ring⟩ (by omega)
  · exact not_isSumTwoSquares_of_dvd_three_not_dvd_nine ⟨84 * n + 38, by ring⟩ (by omega)

/-- Every term `A * n + B` with `(A, B) ∈ keithPairs` satisfies `(A * n + B) % 4 = 2`. -/
theorem mod_four_eq_two_of_mem_keithPairs {A B : ℕ} (hAB : (A, B) ∈ keithPairs) (n : ℕ) :
    (A * n + B) % 4 = 2 := by
  rcases mem_keithPairs.mp hAB with h | h | h | h | h <;> cases h <;> omega

/-! ### Divisibility of `σ 1 (A * n + B)` by `8` -/

private lemma dvd_sum_range_pow_two_mul {p k d : ℕ} (hd : d ∣ 1 + p) :
    d ∣ ∑ i ∈ Finset.range (2 * k), p ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : p ^ (2 * k) + p ^ (2 * k + 1) = p ^ (2 * k) * (1 + p) := by ring
    rw [add_assoc, hpair]
    exact dvd_add ih (dvd_mul_of_dvd_right hd _)

private lemma dvd_sigma_one_prime_pow_of_odd {p a d : ℕ} (hp : p.Prime) (ha : Odd a)
    (hd : d ∣ 1 + p) : d ∣ σ 1 (p ^ a) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rcases ha with ⟨k, rfl⟩
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
  exact dvd_sum_range_pow_two_mul hd

private lemma sigma_one_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization (σ 1) hn,
    Finsupp.prod]
  exact Finset.prod_congr n.support_factorization fun _ _ ↦ rfl

private lemma odd_pow_mod_eight {p a : ℕ} (hp : Odd p) :
    p ^ a % 8 = if Even a then 1 else p % 8 := by
  have hp2 : p ^ 2 % 8 = 1 := by
    have h : p ^ 2 % 8 = (p % 8) ^ 2 % 8 := by simp [sq, Nat.mul_mod]
    rw [h]
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp hp
    have hlt : p % 8 < 8 := Nat.mod_lt p (by decide)
    interval_cases hmod : p % 8
    all_goals omega
  by_cases ha : Even a
  · rw [ite_eq_left ha]
    obtain ⟨k, rfl⟩ := ha
    rw [← two_mul, pow_mul, Nat.pow_mod, hp2]
    simp
  · rw [ite_eq_right ha]
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp ha
    rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod, hp2]
    simp

private lemma odd_and_mod_of_pow_mod_eight {p a r : ℕ} (hp : Odd p)
    (hr : r = 3 ∨ r = 5 ∨ r = 7) (hpow : (p ^ a) % 8 = r) : Odd a ∧ p % 8 = r := by
  rw [odd_pow_mod_eight hp] at hpow
  by_cases ha : Even a
  · rw [ite_eq_left ha] at hpow
    omega
  · rw [ite_eq_right ha] at hpow
    exact ⟨Nat.not_even_iff_odd.mp ha, hpow⟩

private lemma prod_mod_eight_mem_of_mem {S : Finset ℕ} {f : ℕ → ℕ} {a : ℕ}
    (ha : a = 3 ∨ a = 5) (hf : ∀ p ∈ S, f p % 8 = 1 ∨ f p % 8 = a) :
    (∏ p ∈ S, f p) % 8 = 1 ∨ (∏ p ∈ S, f p) % 8 = a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Nat.mul_mod]
    have h1 := hf x (Finset.mem_insert_self x S)
    have h2 := ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)
    rcases ha with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [h1, h2]

private lemma eight_dvd_sigma_one_of_mod_eight_eq_seven {m : ℕ} (hm : m % 8 = 7) :
    8 ∣ σ 1 m := by
  have hm0 : m ≠ 0 := by omega
  have hm_odd : Odd m := by rw [Nat.odd_iff]; omega
  let f : ℕ → ℕ := fun p ↦ p ^ m.factorization p
  have hprod : ∏ p ∈ m.primeFactors, f p = m := (Nat.prod_primeFactors_pow_factorization hm0).symm
  have hodd_f : ∀ p ∈ m.primeFactors, Odd p ∧ Odd (f p) := fun p hp ↦ by
    have hp_odd : Odd p := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨hp_odd, hp_odd.pow⟩
  by_cases h7 : ∃ p ∈ m.primeFactors, f p % 8 = 7
  · obtain ⟨p, hp, hp7⟩ := h7
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨ha_odd, hp_mod⟩ :=
      odd_and_mod_of_pow_mod_eight (hodd_f p hp).1 (Or.inr (Or.inr rfl)) hp7
    have h8 : 8 ∣ σ 1 (p ^ m.factorization p) :=
      dvd_sigma_one_prime_pow_of_odd hp_pr ha_odd (by omega)
    rw [sigma_one_eq_prod_primeFactors hm0]
    exact h8.trans (Finset.dvd_prod_of_mem _ hp)
  · push Not at h7
    have h135 : ∀ p ∈ m.primeFactors, f p % 8 = 1 ∨ f p % 8 = 3 ∨ f p % 8 = 5 := fun p hp ↦ by
      have h1 : f p % 2 = 1 := Nat.odd_iff.mp (hodd_f p hp).2
      have h7p := h7 p hp
      omega
    have h3 : ∃ p ∈ m.primeFactors, f p % 8 = 3 := by
      by_contra! hno3
      have h15 : ∀ p ∈ m.primeFactors, f p % 8 = 1 ∨ f p % 8 = 5 := fun p hp ↦ by
        have := h135 p hp
        have := hno3 p hp
        omega
      have hpm := prod_mod_eight_mem_of_mem (Or.inr rfl) h15
      rw [hprod] at hpm
      omega
    have h5 : ∃ q ∈ m.primeFactors, f q % 8 = 5 := by
      by_contra! hno5
      have h13 : ∀ p ∈ m.primeFactors, f p % 8 = 1 ∨ f p % 8 = 3 := fun p hp ↦ by
        have := h135 p hp
        have := hno5 p hp
        omega
      have hpm := prod_mod_eight_mem_of_mem (Or.inl rfl) h13
      rw [hprod] at hpm
      omega
    obtain ⟨p, hp, hp3⟩ := h3
    obtain ⟨q, hq, hq5⟩ := h5
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    obtain ⟨ha_odd, hp_mod⟩ :=
      odd_and_mod_of_pow_mod_eight (hodd_f p hp).1 (Or.inl rfl) hp3
    obtain ⟨hb_odd, hq_mod⟩ :=
      odd_and_mod_of_pow_mod_eight (hodd_f q hq).1 (Or.inr (Or.inl rfl)) hq5
    have hpq : p ≠ q := by omega
    have h4 : 4 ∣ σ 1 (p ^ m.factorization p) :=
      dvd_sigma_one_prime_pow_of_odd hp_pr ha_odd (by omega)
    have h2 : 2 ∣ σ 1 (q ^ m.factorization q) :=
      dvd_sigma_one_prime_pow_of_odd hq_pr hb_odd (by omega)
    have hdvd_prod :
        σ 1 (p ^ m.factorization p) * σ 1 (q ^ m.factorization q) ∣ σ 1 m := by
      rw [sigma_one_eq_prod_primeFactors hm0, ← Finset.mul_prod_erase m.primeFactors _ hp]
      exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩))
    exact ((show 8 = 4 * 2 by rfl) ▸ mul_dvd_mul h4 h2).trans hdvd_prod

private lemma coprime_six_of_not_dvd {k : ℕ} (h2 : ¬ 2 ∣ k) (h3 : ¬ 3 ∣ k) :
    Nat.Coprime 6 k := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.coprime_mul_iff_left]
  exact ⟨Nat.prime_two.coprime_iff_not_dvd.mpr h2,
    Nat.prime_three.coprime_iff_not_dvd.mpr h3⟩

private lemma eight_dvd_sigma_one_six_mul {k : ℕ} (hk0 : k ≠ 0) (hk_cop : Nat.Coprime 6 k)
    (hk_nsq : ¬ IsSquare k) : 8 ∣ σ 1 (6 * k) := by
  have hmul : σ 1 (6 * k) = σ 1 6 * σ 1 k :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hk_cop
  have h6 : σ 1 6 = 12 := by decide
  rw [show (6 : ℕ) = 2 * 3 by rfl] at hk_cop
  have hk_odd : Odd k := by
    rw [Nat.odd_iff]
    have h2 : ¬ 2 ∣ k := Nat.prime_two.coprime_iff_not_dvd.mp
      ((Nat.coprime_mul_iff_left.mp hk_cop).1)
    omega
  have h2_sigma0 : σ 0 k % 2 = 0 := by
    rw [← Nat.even_iff, ← Nat.not_odd_iff_even]
    exact mt (Nat.odd_sigma_zero_iff hk0).mp hk_nsq
  have hparity : σ 1 k % 2 = σ 0 k % 2 := by
    rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_zero_apply,
      Finset.card_eq_sum_ones, Finset.sum_nat_mod, Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_odd : Odd d := hk_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
    rw [Nat.odd_iff.mp hd_odd]
  rw [hmul, h6]
  exact ⟨3 * (σ 1 k / 2), by omega⟩

/-- For every `(A, B) ∈ keithPairs` and every `n : ℕ`, `8 ∣ σ 1 (A * n + B)`. -/
theorem eight_dvd_sigma_one_of_mem_keithPairs {A B : ℕ} (hAB : (A, B) ∈ keithPairs) (n : ℕ) :
    8 ∣ σ 1 (A * n + B) := by
  rcases mem_keithPairs.mp hAB with h | h | h | h | h <;> cases h
  · have hcop : Nat.Coprime 2 (8 * n + 7) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hmul : σ 1 (2 * (8 * n + 7)) = σ 1 2 * σ 1 (8 * n + 7) :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    rw [show 16 * n + 14 = 2 * (8 * n + 7) by ring, hmul]
    exact dvd_mul_of_dvd_right (eight_dvd_sigma_one_of_mod_eight_eq_seven (by omega)) _
  · have hcop : Nat.Coprime 6 (6 * n + 5) := coprime_six_of_not_dvd (by omega) (by omega)
    have hnsq : ¬ IsSquare (6 * n + 5) := by
      rintro ⟨c, hc⟩
      rw [← sq] at hc
      have := sq_mod_three c
      omega
    rw [show 36 * n + 30 = 6 * (6 * n + 5) by ring]
    exact eight_dvd_sigma_one_six_mul (by omega) hcop hnsq
  · have hcop : Nat.Coprime 6 (12 * n + 7) := coprime_six_of_not_dvd (by omega) (by omega)
    have hnsq : ¬ IsSquare (12 * n + 7) := by
      rintro ⟨c, hc⟩
      rw [← sq] at hc
      have := sq_mod_four c
      omega
    rw [show 72 * n + 42 = 6 * (12 * n + 7) by ring]
    exact eight_dvd_sigma_one_six_mul (by omega) hcop hnsq
  · have hcop : Nat.Coprime 7 (28 * n + 10) :=
      (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (by omega)
    have hmul : σ 1 (7 * (28 * n + 10)) = σ 1 7 * σ 1 (28 * n + 10) :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    have h7 : σ 1 7 = 8 := by decide
    rw [show 196 * n + 70 = 7 * (28 * n + 10) by ring, hmul, h7]
    exact dvd_mul_right 8 _
  · have hcop : Nat.Coprime 6 (42 * n + 19) := coprime_six_of_not_dvd (by omega) (by omega)
    have hnsq : ¬ IsSquare (42 * n + 19) := by
      rintro ⟨c, hc⟩
      rw [← sq] at hc
      have := sq_mod_seven c
      omega
    rw [show 252 * n + 114 = 6 * (42 * n + 19) by ring]
    exact eight_dvd_sigma_one_six_mul (by omega) hcop hnsq

/-! ### Main congruences -/

/-- For every `(A, B) ∈ keithPairs` and `N = A * n + B`,
$\sum_{1 \le k < \sqrt{N}} \sigma_0(N - k^2) \equiv 0 \pmod 4$. -/
theorem thm_sat {A B N n : ℕ} (hAB : (A, B) ∈ keithPairs) (hN : N = A * n + B) :
    (∑ k ∈ (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N), σ 0 (N - k ^ 2)) ≡ 0 [MOD 4] := by
  subst hN
  refine Nat.modEq_zero_iff_dvd.mpr ?_
  refine Nat.four_dvd_sum_sigma_zero_sub_sq_of_mod_four_eq_two
    (mod_four_eq_two_of_mem_keithPairs hAB n) ?_
  rw [← isSumTwoSquares_iff]
  exact not_isSumTwoSquares_of_mem_keithPairs hAB n

/-- Keith's congruence: for every `(A, B) ∈ keithPairs` and `N = A * n + B`,
$\nu_2(N) \equiv 0 \pmod 4$. -/
theorem keith_nu_two_mod_four {A B N n : ℕ} (hAB : (A, B) ∈ keithPairs)
    (hN : N = A * n + B) : nu 2 N ≡ 0 [MOD 4] := by
  subst hN
  have hmod4 := mod_four_eq_two_of_mem_keithPairs hAB n
  have hnsq := not_isSumTwoSquares_of_mem_keithPairs hAB n
  have hm : Odd ((A * n + B) / 2) := by rw [Nat.odd_iff]; omega
  have hdc := doublecount hnsq (by omega : A * n + B = 2 * ((A * n + B) / 2)) hm
  have hsat := thm_sat (A := A) (B := B) (N := A * n + B) (n := n) hAB rfl
  have h8 := eight_dvd_sigma_one_of_mem_keithPairs hAB n
  rw [Nat.modEq_zero_iff_dvd] at hdc hsat ⊢
  obtain ⟨t, ht⟩ := h8
  have hhalf : 4 ∣ σ 1 (A * n + B) / 2 := ⟨t, by omega⟩
  omega

/-! ### Parity corollaries -/

private lemma four_dvd_sigma_zero_two_mul_of_odd_not_isSquare {u : ℕ} (hu_odd : Odd u)
    (hu_nsq : ¬ IsSquare u) : 4 ∣ σ 0 (2 * u) := by
  have hu0 : u ≠ 0 := hu_odd.pos.ne'
  have h2 : ¬ 2 ∣ u := by
    have := Nat.odd_iff.mp hu_odd
    omega
  have hcop : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr h2
  have hmul : σ 0 (2 * u) = σ 0 2 * σ 0 u :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have h02 : σ 0 2 = 2 := by decide
  have hev : σ 0 u % 2 = 0 := by
    rw [← Nat.even_iff, ← Nat.not_odd_iff_even]
    exact mt (Nat.odd_sigma_zero_iff hu0).mp hu_nsq
  rw [hmul, h02]
  omega

private lemma four_dvd_sigma_zero_sub_two_mul_sq_of_mod_sixteen {n l : ℕ}
    (hlt : (2 * l) ^ 2 < 16 * n + 14) : 4 ∣ σ 0 (16 * n + 14 - (2 * l) ^ 2) := by
  have hsq : (2 * l) ^ 2 = 4 * l ^ 2 := by ring
  let u := 8 * n + 7 - 2 * l ^ 2
  have hu_eq : 16 * n + 14 - (2 * l) ^ 2 = 2 * u := by omega
  have hu_mod8 : u % 8 = 7 ∨ u % 8 = 5 := by
    rcases sq_mod_eight l with hl | hl | hl <;> omega
  have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
  have hu_nsq : ¬ IsSquare u := by
    rintro ⟨c, hc⟩
    rw [← sq] at hc
    rcases sq_mod_eight c with hc8 | hc8 | hc8 <;> omega
  rw [hu_eq]
  exact four_dvd_sigma_zero_two_mul_of_odd_not_isSquare hu_odd hu_nsq

private lemma four_dvd_sigma_zero_sub_two_mul_sq_of_mod_196 {m r : ℕ}
    (hlt : (2 * r) ^ 2 < 196 * m + 70) : 4 ∣ σ 0 (196 * m + 70 - (2 * r) ^ 2) := by
  have hsq : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  let u := 98 * m + 35 - 2 * r ^ 2
  have hu_eq : 196 * m + 70 - (2 * r) ^ 2 = 2 * u := by omega
  have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
  have hu_nsq : ¬ IsSquare u := by
    rintro ⟨c, hc⟩
    rw [← sq] at hc
    have hsum : 2 * r ^ 2 + c ^ 2 = 98 * m + 35 := by omega
    have hmod7 : (2 * r ^ 2 + c ^ 2) % 7 = 0 := by omega
    have hr7 : 7 ∣ r := by
      rcases sq_mod_seven r with hr | hr | hr | hr <;>
        rcases sq_mod_seven c with hc7 | hc7 | hc7 | hc7 <;>
        first | exact (by decide : Nat.Prime 7).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hr) | omega
    have hc7 : 7 ∣ c := by
      rcases sq_mod_seven r with hr | hr | hr | hr <;>
        rcases sq_mod_seven c with hc7 | hc7 | hc7 | hc7 <;>
        first | exact (by decide : Nat.Prime 7).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hc7) | omega
    obtain ⟨r', rfl⟩ := hr7
    obtain ⟨c', rfl⟩ := hc7
    have h49 : 49 * (2 * r' ^ 2 + c' ^ 2) = 98 * m + 35 := by
      rw [← hsum]; ring
    omega
  rw [hu_eq]
  exact four_dvd_sigma_zero_two_mul_of_odd_not_isSquare hu_odd hu_nsq

private lemma even_card_odd_mod_four_eq_two {N : ℕ} (hnsq : ¬ IsSumTwoSquares N)
    (hsum : (∑ k ∈ (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N), σ 0 (N - k ^ 2)) ≡ 0 [MOD 4])
    (heven : ∀ k, k ^ 2 < N → Even k → 4 ∣ σ 0 (N - k ^ 2)) :
    Even ((Finset.Ico 1 N).filter
      fun k ↦ k ^ 2 < N ∧ Odd k ∧ σ 0 (N - k ^ 2) ≡ 2 [MOD 4]).card := by
  let K := (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N)
  let Ke := K.filter Even
  let Ko := K.filter Odd
  have hK_not : K.filter (fun k ↦ ¬ Even k) = Ko := by
    ext k
    simp only [Ko, Finset.mem_filter, Nat.not_even_iff_odd]
  have hsplit1 : ∑ k ∈ K, σ 0 (N - k ^ 2) =
      (∑ k ∈ Ke, σ 0 (N - k ^ 2)) + ∑ k ∈ Ko, σ 0 (N - k ^ 2) := by
    rw [← hK_not]
    exact (Finset.sum_filter_add_sum_filter_not K Even (fun k ↦ σ 0 (N - k ^ 2))).symm
  have hKe_dvd : 4 ∣ ∑ k ∈ Ke, σ 0 (N - k ^ 2) :=
    Finset.dvd_sum fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hk
      exact heven k hk.1.2 hk.2
  have hKo_dvd : 4 ∣ ∑ k ∈ Ko, σ 0 (N - k ^ 2) := by
    rw [Nat.modEq_zero_iff_dvd] at hsum
    rw [hsplit1] at hsum
    exact (Nat.dvd_add_right hKe_dvd).mp hsum
  have hK_even : ∀ k ∈ K, Even (σ 0 (N - k ^ 2)) := fun k hk ↦ by
    have hk_lt : k ^ 2 < N := (Finset.mem_filter.mp hk).2
    have hne : N - k ^ 2 ≠ 0 := by omega
    rw [← Nat.not_odd_iff_even, Nat.odd_sigma_zero_iff hne]
    rintro ⟨c, hc⟩
    rw [← sq] at hc
    exact hnsq ((isSumTwoSquares_iff N).mpr ⟨k, c, by omega⟩)
  let Ko₂ := Ko.filter (fun k ↦ σ 0 (N - k ^ 2) ≡ 2 [MOD 4])
  let Ko₀ := Ko.filter (fun k ↦ ¬ σ 0 (N - k ^ 2) ≡ 2 [MOD 4])
  have hsplit2 : ∑ k ∈ Ko, σ 0 (N - k ^ 2) =
      (∑ k ∈ Ko₂, σ 0 (N - k ^ 2)) + ∑ k ∈ Ko₀, σ 0 (N - k ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not Ko (fun k ↦ σ 0 (N - k ^ 2) ≡ 2 [MOD 4])
      (fun k ↦ σ 0 (N - k ^ 2))).symm
  have hKo₀_dvd : 4 ∣ ∑ k ∈ Ko₀, σ 0 (N - k ^ 2) :=
    Finset.dvd_sum fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hk
      have hev := Nat.even_iff.mp (hK_even k hk.1.1)
      have hne2 : σ 0 (N - k ^ 2) % 4 ≠ 2 := by simpa [Nat.ModEq] using hk.2
      exact Nat.dvd_of_mod_eq_zero (by omega)
  have hKo₂_dvd : 4 ∣ ∑ k ∈ Ko₂, σ 0 (N - k ^ 2) := by
    rw [hsplit2] at hKo_dvd
    exact (Nat.dvd_add_left hKo₀_dvd).mp hKo_dvd
  have hmod : (∑ k ∈ Ko₂, σ 0 (N - k ^ 2)) % 4 = (2 * Ko₂.card) % 4 := by
    rw [Finset.sum_nat_mod]
    have hcongr : ∑ k ∈ Ko₂, σ 0 (N - k ^ 2) % 4 = ∑ _ ∈ Ko₂, 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hm := (Finset.mem_filter.mp hk).2
        simpa [Nat.ModEq] using hm
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdiv0 : (2 * Ko₂.card) % 4 = 0 := by
    rw [← hmod]
    exact Nat.mod_eq_zero_of_dvd hKo₂_dvd
  have hfilt_eq : Ko₂ = (Finset.Ico 1 N).filter
      (fun k ↦ k ^ 2 < N ∧ Odd k ∧ σ 0 (N - k ^ 2) ≡ 2 [MOD 4]) := by
    ext k
    simp only [Ko₂, Ko, K, Finset.mem_filter]
    tauto
  rw [← hfilt_eq, Nat.even_iff]
  omega

/-- If `N > 0` satisfies `N ≡ 14 [MOD 16]` or `N ≡ 70 [MOD 196]`, then the number of odd
positive integers `k` with `k ^ 2 < N` and `σ 0 (N - k ^ 2) ≡ 2 [MOD 4]` is even. -/
theorem corolldiv2 {N : ℕ} (hN_pos : 0 < N)
    (hN_mod : N ≡ 14 [MOD 16] ∨ N ≡ 70 [MOD 196]) :
    Even ((Finset.Ico 1 N).filter
      fun k ↦ k ^ 2 < N ∧ Odd k ∧ σ 0 (N - k ^ 2) ≡ 2 [MOD 4]).card := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
  rcases hN_mod with h14 | h70
  · have hN16 : M.succ = 16 * (M.succ / 16) + 14 := by rw [Nat.ModEq] at h14; omega
    refine even_card_odd_mod_four_eq_two ?_ (thm_sat (by simp) hN16) ?_
    · rw [hN16]
      exact not_isSumTwoSquares_of_mem_keithPairs (by simp) _
    · rintro k hk ⟨l, rfl⟩
      rw [← two_mul, hN16] at hk ⊢
      exact four_dvd_sigma_zero_sub_two_mul_sq_of_mod_sixteen hk
  · have hN196 : M.succ = 196 * (M.succ / 196) + 70 := by rw [Nat.ModEq] at h70; omega
    refine even_card_odd_mod_four_eq_two ?_ (thm_sat (by simp) hN196) ?_
    · rw [hN196]
      exact not_isSumTwoSquares_of_mem_keithPairs (by simp) _
    · rintro k hk ⟨r, rfl⟩
      rw [← two_mul, hN196] at hk ⊢
      exact four_dvd_sigma_zero_sub_two_mul_sq_of_mod_196 hk

private lemma four_dvd_sigma_zero_sub_sq_three_mul {m a : ℕ} (hcop : Nat.Coprime 6 m)
    (hlt : (3 * a) ^ 2 < 6 * m) : 4 ∣ σ 0 (6 * m - (3 * a) ^ 2) := by
  have hsq : (3 * a) ^ 2 = 9 * a ^ 2 := by ring
  let b' := 2 * m - 3 * a ^ 2
  have hb'_eq : 6 * m - (3 * a) ^ 2 = 3 * b' := by omega
  have hb'_pos : 0 < b' := by omega
  rw [show (6 : ℕ) = 2 * 3 by rfl] at hcop
  have hm3 : ¬ 3 ∣ m :=
    Nat.prime_three.coprime_iff_not_dvd.mp ((Nat.coprime_mul_iff_left.mp hcop).2)
  have hndvd_b' : ¬ 3 ∣ b' := by omega
  have hcop3 : Nat.Coprime 3 b' := Nat.prime_three.coprime_iff_not_dvd.mpr hndvd_b'
  have hmul : σ 0 (3 * b') = σ 0 3 * σ 0 b' :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop3
  have h3 : σ 0 3 = 2 := by decide
  have hm2 : Odd m := by
    rw [Nat.odd_iff]
    have h2 : ¬ 2 ∣ m :=
      Nat.prime_two.coprime_iff_not_dvd.mp ((Nat.coprime_mul_iff_left.mp hcop).1)
    omega
  have hb'_nsq : ¬ IsSquare b' := by
    rintro ⟨c, hc⟩
    rw [← sq] at hc
    have hsum : 3 * a ^ 2 + c ^ 2 = 2 * m := by omega
    have hm_mod : (2 * m) % 4 = 2 := by
      have := Nat.odd_iff.mp hm2
      omega
    rcases sq_mod_four a with ha | ha <;> rcases sq_mod_four c with hc4 | hc4 <;> omega
  have hev : σ 0 b' % 2 = 0 := by
    rw [← Nat.even_iff, ← Nat.not_odd_iff_even]
    exact mt (Nat.odd_sigma_zero_iff hb'_pos.ne').mp hb'_nsq
  rw [hb'_eq, hmul, h3]
  omega

/-- If `N > 0` satisfies `N ≡ B [MOD A]` for `(A, B) ∈ {(36, 30), (72, 42), (252, 114)}`, then
$\sum_{1 \le k < \sqrt{N},\, 3 \nmid k} \sigma_0(N - k^2) \equiv 0 \pmod 4$. -/
theorem corolldiv3 {A B N : ℕ} (hN_pos : 0 < N)
    (hAB : (A, B) ∈ ({(36, 30), (72, 42), (252, 114)} : Finset (ℕ × ℕ)))
    (hmod : N ≡ B [MOD A]) :
    (∑ k ∈ (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N ∧ ¬ (3 ∣ k)),
      σ 0 (N - k ^ 2)) ≡ 0 [MOD 4] := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
  have hAB_keith : (A, B) ∈ keithPairs := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hAB
    rcases hAB with h | h | h <;> simp [h]
  have hB_lt_A : B < A := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hAB
    rcases hAB with h | h | h <;> cases h <;> decide
  have hN_eq : M.succ = A * (M.succ / A) + B := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hB_lt_A] at hmod
    have hdiv := Nat.div_add_mod M.succ A
    rw [hmod] at hdiv
    exact hdiv.symm
  have hsat := thm_sat hAB_keith hN_eq
  have hex_m : ∃ m : ℕ, M.succ = 6 * m ∧ Nat.Coprime 6 m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hAB
    rcases hAB with h | h | h <;> cases h
    · exact ⟨6 * (M.succ / 36) + 5, by omega, coprime_six_of_not_dvd (by omega) (by omega)⟩
    · exact ⟨12 * (M.succ / 72) + 7, by omega, coprime_six_of_not_dvd (by omega) (by omega)⟩
    · exact ⟨42 * (M.succ / 252) + 19, by omega, coprime_six_of_not_dvd (by omega) (by omega)⟩
  obtain ⟨m, hm_eq, hcop⟩ := hex_m
  rw [hm_eq] at hsat ⊢
  let K := (Finset.Ico 1 (6 * m)).filter (fun k ↦ k ^ 2 < 6 * m)
  have hsplit : ∑ k ∈ K, σ 0 (6 * m - k ^ 2) =
      (∑ k ∈ K.filter (fun k ↦ 3 ∣ k), σ 0 (6 * m - k ^ 2)) +
      ∑ k ∈ K.filter (fun k ↦ ¬ 3 ∣ k), σ 0 (6 * m - k ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not K (fun k ↦ 3 ∣ k) (fun k ↦ σ 0 (6 * m - k ^ 2))).symm
  have hdvd3 : 4 ∣ ∑ k ∈ K.filter (fun k ↦ 3 ∣ k), σ 0 (6 * m - k ^ 2) :=
    Finset.dvd_sum fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hk
      obtain ⟨a, rfl⟩ := hk.2
      exact four_dvd_sigma_zero_sub_sq_three_mul hcop hk.1.2
  rw [Nat.modEq_zero_iff_dvd] at hsat ⊢
  rw [hsplit] at hsat
  have hdvd_not3 : 4 ∣ ∑ k ∈ K.filter (fun k ↦ ¬ 3 ∣ k), σ 0 (6 * m - k ^ 2) :=
    (Nat.dvd_add_right hdvd3).mp hsat
  have hfilt_eq : K.filter (fun k ↦ ¬ 3 ∣ k) =
      (Finset.Ico 1 (6 * m)).filter (fun k ↦ k ^ 2 < 6 * m ∧ ¬ 3 ∣ k) := by
    ext k
    simp only [K, Finset.mem_filter]
    tauto
  rwa [← hfilt_eq]

/-! ### Concluding arithmetic-progression results and open necessity statement -/

/-- For every `n : ℕ`,
$\sum_{1 \le k < \sqrt{8n + 6}} \sigma_0(8n + 6 - k^2) \equiv 0 \pmod 4$. -/
theorem sum_sigma_zero_sub_sq_eight_mul_add_six (n : ℕ) :
    (∑ k ∈ (Finset.Ico 1 (8 * n + 6)).filter (fun k ↦ k ^ 2 < 8 * n + 6),
      σ 0 (8 * n + 6 - k ^ 2)) ≡ 0 [MOD 4] := by
  refine Nat.modEq_zero_iff_dvd.mpr ?_
  refine Nat.four_dvd_sum_sigma_zero_sub_sq_of_mod_four_eq_two (by omega) ?_
  rw [← isSumTwoSquares_iff]
  exact not_isSumTwoSquares_of_mod_eight_eq_six (by omega)

/-- For every `n : ℕ`,
$\sum_{1 \le k < \sqrt{16n + 6}} \sigma_0(16n + 6 - k^2) \equiv 0 \pmod 4$. -/
theorem sum_sigma_zero_sub_sq_sixteen_mul_add_six (n : ℕ) :
    (∑ k ∈ (Finset.Ico 1 (16 * n + 6)).filter (fun k ↦ k ^ 2 < 16 * n + 6),
      σ 0 (16 * n + 6 - k ^ 2)) ≡ 0 [MOD 4] := by
  simpa only [show 16 * n + 6 = 8 * (2 * n) + 6 by ring] using
    sum_sigma_zero_sub_sq_eight_mul_add_six (2 * n)

/-- Open necessity statement from Jirattikansakul et al. (`arXiv:2604.25394`): if `B < A` and
$\sum_{1 \le k < \sqrt{A n + B}} \sigma_0(A n + B - k^2) \equiv 0 \pmod 4$ for every `n : ℕ`, then
`A % 4 = 0` and `B % 4 = 2`. -/
def ConjectureTwo : Prop :=
  ∀ A B : ℕ, B < A →
    (∀ n : ℕ,
      (∑ k ∈ (Finset.Ico 1 (A * n + B)).filter (fun k ↦ k ^ 2 < A * n + B),
        σ 0 (A * n + B - k ^ 2)) ≡ 0 [MOD 4]) →
    A % 4 = 0 ∧ B % 4 = 2

/-- Definitional unfolding of `ConjectureTwo`. -/
theorem conjectureTwo_def :
    ConjectureTwo ↔
      ∀ A B : ℕ, B < A →
        (∀ n : ℕ,
          (∑ k ∈ (Finset.Ico 1 (A * n + B)).filter (fun k ↦ k ^ 2 < A * n + B),
            σ 0 (A * n + B - k ^ 2)) ≡ 0 [MOD 4]) →
        A % 4 = 0 ∧ B % 4 = 2 :=
  Iff.rfl

/-! ### Concrete non-vacuity sanity checks -/

/-- Non-vacuity witness for `thm_sat` at `N = 14` (`A = 16, B = 14, n = 0`). -/
theorem thm_sat_fourteen :
    (∑ k ∈ (Finset.Ico 1 14).filter (fun k ↦ k ^ 2 < 14), σ 0 (14 - k ^ 2)) ≡ 0 [MOD 4] :=
  thm_sat (A := 16) (B := 14) (n := 0) (by simp) (by norm_num)

/-- Non-vacuity witness for `thm_sat` at `N = 30` (`A = 36, B = 30, n = 0`). -/
theorem thm_sat_thirty :
    (∑ k ∈ (Finset.Ico 1 30).filter (fun k ↦ k ^ 2 < 30), σ 0 (30 - k ^ 2)) ≡ 0 [MOD 4] :=
  thm_sat (A := 36) (B := 30) (n := 0) (by simp) (by norm_num)

/-- Non-vacuity witness for `keith_nu_two_mod_four` at `N = 14`. -/
theorem keith_nu_two_mod_four_fourteen : nu 2 14 ≡ 0 [MOD 4] :=
  keith_nu_two_mod_four (A := 16) (B := 14) (n := 0) (by simp) (by norm_num)

/-- Non-vacuity witness for `keith_nu_two_mod_four` at `N = 30`. -/
theorem keith_nu_two_mod_four_thirty : nu 2 30 ≡ 0 [MOD 4] :=
  keith_nu_two_mod_four (A := 36) (B := 30) (n := 0) (by simp) (by norm_num)

/-- Non-vacuity witness for `corolldiv2` at `N = 14`. -/
theorem corolldiv2_fourteen :
    Even ((Finset.Ico 1 14).filter
      fun k ↦ k ^ 2 < 14 ∧ Odd k ∧ σ 0 (14 - k ^ 2) ≡ 2 [MOD 4]).card :=
  corolldiv2 (by decide) (Or.inl (by decide))

/-- Non-vacuity witness for `corolldiv2` at `N = 70`. -/
theorem corolldiv2_seventy :
    Even ((Finset.Ico 1 70).filter
      fun k ↦ k ^ 2 < 70 ∧ Odd k ∧ σ 0 (70 - k ^ 2) ≡ 2 [MOD 4]).card :=
  corolldiv2 (by decide) (Or.inr (by decide))

/-- Non-vacuity witness for `corolldiv3` at `N = 30`. -/
theorem corolldiv3_thirty :
    (∑ k ∈ (Finset.Ico 1 30).filter (fun k ↦ k ^ 2 < 30 ∧ ¬ (3 ∣ k)),
      σ 0 (30 - k ^ 2)) ≡ 0 [MOD 4] :=
  corolldiv3 (A := 36) (B := 30) (by decide) (by decide) (by decide)

/-- Non-vacuity witness for `sum_sigma_zero_sub_sq_sixteen_mul_add_six` at `n = 0` (`N = 6`). -/
theorem sum_sigma_zero_sub_sq_six :
    (∑ k ∈ (Finset.Ico 1 6).filter (fun k ↦ k ^ 2 < 6), σ 0 (6 - k ^ 2)) ≡ 0 [MOD 4] :=
  sum_sigma_zero_sub_sq_sixteen_mul_add_six 0

end Papers.arxiv_2604_25394
