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
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Thābit's Rule and Euler's Generalized Rule

This module formalizes Thābit ibn Qurra's rule (`\label{thm:thabit}`, `main.tex:141--154`,
Section 3.6 `main.tex:354--422`) and Euler's generalized rule (`\label{thm:euler}`,
`main.tex:160--176`, Section 3.7.3 `main.tex:456--505`) from *Formalization of Amicable Numbers
Theory* (`arXiv:2601.07444`).

## Main definitions

* `Papers.arxiv_2601_07444.thabit`, `pThabit`, `qThabit`, `rThabit`, `mThabit`, `nThabit`:
  index-shifted components of Thābit's rule (`n = k + 1`).
* `Papers.arxiv_2601_07444.ThabitRuleStatement`: unshifted statement of Thābit's rule for `n`.
* `Papers.arxiv_2601_07444.eulerA`, `pEuler`, `qEuler`, `rEuler`, `mEuler`, `nEuler`:
  components of Euler's generalized rule.
* `Papers.arxiv_2601_07444.EulerRuleStatement`: literal statement of Euler's rule for `1 < m < n`.

## Main results

* `Papers.arxiv_2601_07444.not_thabitRuleStatement_one`: refutes the unshifted `n = 1` boundary
  case of `\label{thm:thabit}` (`p = 2, q = 5, r = 17` prime, `(20, 34)` not amicable).
* `Papers.arxiv_2601_07444.thabit_rule_general`: proves Thābit's rule for all `k ≥ 1`.
* `Papers.arxiv_2601_07444.thabit_rule`: sharp unshifted Thābit rule for all `n ≥ 2`.
* `Papers.arxiv_2601_07444.euler_rule`: proves Euler's generalized rule for all `1 ≤ m < n`.
* `Papers.arxiv_2601_07444.euler_rule_statement`: exact `\label{thm:euler}` for `1 < m < n`.
* `Papers.arxiv_2601_07444.euler_reduces_to_thabit`: specialization at `n = m + 1`.
-/

public section

namespace Papers.arxiv_2601_07444

open Finset

/-! ### Private Arithmetic Helpers -/

private lemma two_pow_coprime_of_odd {a k : ℕ} (ha : Odd a) : (2 ^ k).Coprime a :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr ha.not_two_dvd_nat).pow_left k

private lemma odd_two_mul_sub_one {a : ℕ} (ha : 1 ≤ a) : Odd (2 * a - 1) :=
  ⟨a - 1, by omega⟩

private lemma coprime_of_prime_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    p.Coprime q :=
  (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)

private lemma mul_ne_of_prime {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    p * q ≠ r := by
  intro heq
  rcases hr.eq_one_or_self_of_dvd p ⟨q, heq.symm⟩ with hp1 | hpr
  · exact hp.ne_one hp1
  · rw [hpr] at heq
    have hq1 : q = 1 := by
      have := Nat.eq_of_mul_eq_mul_left hr.pos (heq.trans (mul_one r).symm)
      exact this
    exact hq.ne_one hq1

/-! ### Thābit's Rule Definitions -/

/-- The `n`-th Thābit number `3 * 2 ^ n - 1` (`main.tex:874`). -/
@[expose]
def thabit (n : ℕ) : ℕ :=
  3 * 2 ^ n - 1

/-- Reparametrized prime candidate `p = 3 * 2 ^ k - 1` for Thābit's rule (`main.tex:361`). -/
@[expose]
def pThabit (k : ℕ) : ℕ :=
  3 * 2 ^ k - 1

/-- Reparametrized prime candidate `q = 3 * 2 ^ (k + 1) - 1` for Thābit's rule (`main.tex:362`). -/
@[expose]
def qThabit (k : ℕ) : ℕ :=
  3 * 2 ^ (k + 1) - 1

/-- Reparametrized prime candidate `r = 9 * 2 ^ (2 * k + 1) - 1` (`main.tex:363`). -/
@[expose]
def rThabit (k : ℕ) : ℕ :=
  9 * 2 ^ (2 * k + 1) - 1

/-- First member `m = 2 ^ (k + 1) * p * q` of a Thābit pair (`main.tex:364`). -/
@[expose]
def mThabit (k : ℕ) : ℕ :=
  2 ^ (k + 1) * pThabit k * qThabit k

/-- Second member `n = 2 ^ (k + 1) * r` of a Thābit pair (`main.tex:365`). -/
@[expose]
def nThabit (k : ℕ) : ℕ :=
  2 ^ (k + 1) * rThabit k

/-- Unshifted statement of Thābit's rule for parameter `n` (`\label{thm:thabit}`,
`main.tex:141--154, 877`). -/
def ThabitRuleStatement (n : ℕ) : Prop :=
  let p := 3 * 2 ^ (n - 1) - 1
  let q := 3 * 2 ^ n - 1
  let r := 9 * 2 ^ (2 * n - 1) - 1
  p.Prime → q.Prime → r.Prime → IsAmicablePair (2 ^ n * p * q) (2 ^ n * r)

/-! ### Counterexample to Unshifted `\label{thm:thabit}` at `n = 1` -/

/-- Explicit counterexample to `\label{thm:thabit}` (`main.tex:141--154`) at `n = 1`:
`p = 2`, `q = 5`, `r = 17` are all prime, yet `(20, 34)` is not an amicable pair since
`s(20) = 22 ≠ 34`. -/
theorem thabit_counterexample_n1 :
    (3 * 2 ^ (1 - 1) - 1).Prime ∧
    (3 * 2 ^ 1 - 1).Prime ∧
    (9 * 2 ^ (2 * 1 - 1) - 1).Prime ∧
    ¬ IsAmicablePair (2 ^ 1 * (3 * 2 ^ (1 - 1) - 1) * (3 * 2 ^ 1 - 1))
      (2 ^ 1 * (9 * 2 ^ (2 * 1 - 1) - 1)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro h
  have h20 : properDivisorSum 20 = 34 := h.properDivisorSum_left
  have hcalc : properDivisorSum 20 = 22 := by
    rw [properDivisorSum_eq_sum_divisors_sub]
    have hcop : (2 ^ 2).Coprime 5 := by decide
    have h20eq : (20 : ℕ) = 2 ^ 2 * 5 := by norm_num
    rw [h20eq, sum_divisors_mul_of_coprime hcop, sum_divisors_two_pow,
      sum_divisors_prime (by decide : Nat.Prime 5)]
    norm_num
  omega

/-- Refutation of `ThabitRuleStatement 1` (`\label{thm:thabit}`, `main.tex:141--154`). -/
theorem not_thabitRuleStatement_one : ¬ ThabitRuleStatement 1 := by
  intro h
  obtain ⟨hp, hq, hr, hnot⟩ := thabit_counterexample_n1
  exact hnot (h hp hq hr)

/-! ### Proof of Thābit's Rule (`k ≥ 1`, equivalently `n ≥ 2`) -/

/-- Core algebraic identity `(p + 1)(q + 1) = r + 1` for Thābit's rule (`main.tex:373`). -/
theorem thabit_key_identity_with_sub (k : ℕ) :
    (pThabit k + 1) * (qThabit k + 1) = rThabit k + 1 := by
  simp only [pThabit, qThabit, rThabit]
  have hp : 1 ≤ 3 * 2 ^ k := by
    have := Nat.one_le_two_pow (n := k)
    omega
  have hq : 1 ≤ 3 * 2 ^ (k + 1) := by
    have := Nat.one_le_two_pow (n := k + 1)
    omega
  have hr : 1 ≤ 9 * 2 ^ (2 * k + 1) := by
    have := Nat.one_le_two_pow (n := 2 * k + 1)
    omega
  rw [Nat.sub_add_cancel hp, Nat.sub_add_cancel hq, Nat.sub_add_cancel hr]
  ring

/-- Distinctness and coprimality of prime Thābit factors `p` and `q` (`main.tex:928`). -/
theorem coprime_pThabit_qThabit {k : ℕ}
    (hp : (pThabit k).Prime) (hq : (qThabit k).Prime) :
    (pThabit k).Coprime (qThabit k) := by
  apply coprime_of_prime_lt hp hq
  simp only [pThabit, qThabit, pow_succ]
  have := Nat.one_le_two_pow (n := k)
  omega

/-- Divisor sum of `mThabit k` via multiplicativity (`main.tex:924`). -/
theorem sigma_mThabit {k : ℕ} (hk : 1 ≤ k)
    (hp : (pThabit k).Prime) (hq : (qThabit k).Prime) :
    ∑ d ∈ (mThabit k).divisors, d =
      (2 ^ (k + 2) - 1) * (pThabit k + 1) * (qThabit k + 1) := by
  have hp_odd : Odd (pThabit k) := by
    simp only [pThabit]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow, show 3 * (2 * 2 ^ (k - 1)) = 2 * (3 * 2 ^ (k - 1)) by ring]
    exact odd_two_mul_sub_one (by have := Nat.one_le_two_pow (n := k - 1); omega)
  have hq_odd : Odd (qThabit k) := by
    simp only [qThabit, pow_succ']
    rw [show 3 * (2 * 2 ^ k) = 2 * (3 * 2 ^ k) by ring]
    exact odd_two_mul_sub_one (by have := Nat.one_le_two_pow (n := k); omega)
  have h2p : (2 ^ (k + 1)).Coprime (pThabit k) := two_pow_coprime_of_odd hp_odd
  have h2q : (2 ^ (k + 1)).Coprime (qThabit k) := two_pow_coprime_of_odd hq_odd
  have hpq : (pThabit k).Coprime (qThabit k) := coprime_pThabit_qThabit hp hq
  have h2p_q : (2 ^ (k + 1) * pThabit k).Coprime (qThabit k) := h2q.mul_left hpq
  unfold mThabit
  rw [sum_divisors_mul_of_coprime h2p_q, sum_divisors_mul_of_coprime h2p,
    sum_divisors_two_pow, sum_divisors_prime hp, sum_divisors_prime hq]

/-- Divisor sum of `nThabit k` via multiplicativity (`main.tex:925`). -/
theorem sigma_nThabit {k : ℕ} (hr : (rThabit k).Prime) :
    ∑ d ∈ (nThabit k).divisors, d = (2 ^ (k + 2) - 1) * (rThabit k + 1) := by
  have hr_odd : Odd (rThabit k) := by
    simp only [rThabit, pow_succ']
    rw [show 9 * (2 * 2 ^ (2 * k)) = 2 * (9 * 2 ^ (2 * k)) by ring]
    exact odd_two_mul_sub_one (by have := Nat.one_le_two_pow (n := 2 * k); omega)
  have h2r : (2 ^ (k + 1)).Coprime (rThabit k) := two_pow_coprime_of_odd hr_odd
  unfold nThabit
  rw [sum_divisors_mul_of_coprime h2r, sum_divisors_two_pow, sum_divisors_prime hr]

/-- Equality of divisor sums `σ(mThabit k) = σ(nThabit k)` (`main.tex:926`). -/
theorem sigma_mThabit_eq_sigma_nThabit {k : ℕ} (hk : 1 ≤ k)
    (hp : (pThabit k).Prime) (hq : (qThabit k).Prime) (hr : (rThabit k).Prime) :
    ∑ d ∈ (mThabit k).divisors, d = ∑ d ∈ (nThabit k).divisors, d := by
  rw [sigma_mThabit hk hp hq, sigma_nThabit hr, mul_assoc, thabit_key_identity_with_sub]

/-- Algebraic verification `σ(mThabit k) = mThabit k + nThabit k` (`main.tex:399, 927`). -/
theorem sigma_mThabit_eq_add {k : ℕ} (hk : 1 ≤ k)
    (hp : (pThabit k).Prime) (hq : (qThabit k).Prime) :
    ∑ d ∈ (mThabit k).divisors, d = mThabit k + nThabit k := by
  rw [sigma_mThabit hk hp hq]
  unfold mThabit nThabit pThabit qThabit rThabit
  have h1 : 1 ≤ 3 * 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
  have h2 : 1 ≤ 3 * 2 ^ (k + 1) := by have := Nat.one_le_two_pow (n := k + 1); omega
  have h3 : 1 ≤ 9 * 2 ^ (2 * k + 1) := by have := Nat.one_le_two_pow (n := 2 * k + 1); omega
  have h4 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
  zify [h1, h2, h3, h4]
  ring

/-- General Thābit ibn Qurra rule for all `k ≥ 1` (`main.tex:410, 922`). -/
theorem thabit_rule_general (k : ℕ) (hk : 1 ≤ k)
    (hp : (pThabit k).Prime) (hq : (qThabit k).Prime) (hr : (rThabit k).Prime) :
    IsAmicablePair (mThabit k) (nThabit k) := by
  have hm0 : mThabit k ≠ 0 := by
    unfold mThabit
    exact mul_ne_zero (mul_ne_zero (by positivity) hp.ne_zero) hq.ne_zero
  have hn0 : nThabit k ≠ 0 := by
    unfold nThabit
    exact mul_ne_zero (by positivity) hr.ne_zero
  have hne : mThabit k ≠ nThabit k := by
    unfold mThabit nThabit
    intro heq
    have h1 : 2 ^ (k + 1) * (pThabit k * qThabit k) = 2 ^ (k + 1) * rThabit k := by
      rw [← mul_assoc]
      exact heq
    exact mul_ne_of_prime hp hq hr (Nat.eq_of_mul_eq_mul_left (by positivity) h1)
  rw [isAmicablePair_iff_sum_divisors hm0 hn0 hne]
  exact ⟨sigma_mThabit_eq_add hk hp hq,
    (sigma_mThabit_eq_sigma_nThabit hk hp hq hr).symm.trans (sigma_mThabit_eq_add hk hp hq)⟩

/-- Sharp unshifted Thābit's rule for all `n ≥ 2` (repaired `\label{thm:thabit}`,
`main.tex:141--154`). -/
theorem thabit_rule (n : ℕ) (hn : 2 ≤ n) : ThabitRuleStatement n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  intro hp hq hr
  have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hsub : k + 1 - 1 = k := by omega
  simp only [hsub, h2k] at hp hq hr ⊢
  exact thabit_rule_general k hk hp hq hr

/-- For every `k ≥ 1`, `4 ∣ mThabit k`. -/
theorem four_dvd_mThabit {k : ℕ} (hk : 1 ≤ k) : 4 ∣ mThabit k := by
  unfold mThabit
  have hpow : 4 ∣ 2 ^ (k + 1) := by
    rw [show k + 1 = 2 + (k - 1) by omega, pow_add]
    exact dvd_mul_right 4 _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow _) _

/-- For every `k ≥ 1`, `4 ∣ nThabit k`. -/
theorem four_dvd_nThabit {k : ℕ} (hk : 1 ≤ k) : 4 ∣ nThabit k := by
  unfold nThabit
  have hpow : 4 ∣ 2 ^ (k + 1) := by
    rw [show k + 1 = 2 + (k - 1) by omega, pow_add]
    exact dvd_mul_right 4 _
  exact dvd_mul_of_dvd_left hpow _

/-! ### Euler's Generalized Rule Definitions and Proof -/

/-- Auxiliary factor `a = 2 ^ (n - m) + 1` in Euler's generalized rule (`main.tex:164, 471`). -/
@[expose]
def eulerA (n m : ℕ) : ℕ :=
  2 ^ (n - m) + 1

/-- Prime candidate `p = 2 ^ m * a - 1` in Euler's rule (`main.tex:165, 473`). -/
@[expose]
def pEuler (n m : ℕ) : ℕ :=
  2 ^ m * eulerA n m - 1

/-- Prime candidate `q = 2 ^ n * a - 1` in Euler's rule (`main.tex:166, 474`). -/
@[expose]
def qEuler (n m : ℕ) : ℕ :=
  2 ^ n * eulerA n m - 1

/-- Prime candidate `r = 2 ^ (n + m) * a ^ 2 - 1` in Euler's rule (`main.tex:167, 475`). -/
@[expose]
def rEuler (n m : ℕ) : ℕ :=
  2 ^ (n + m) * (eulerA n m) ^ 2 - 1

/-- First member `M = 2 ^ n * p * q` of an Euler pair (`main.tex:171, 477`). -/
@[expose]
def mEuler (n m : ℕ) : ℕ :=
  2 ^ n * pEuler n m * qEuler n m

/-- Second member `N = 2 ^ n * r` of an Euler pair (`main.tex:171, 478`). -/
@[expose]
def nEuler (n m : ℕ) : ℕ :=
  2 ^ n * rEuler n m

/-- Exact statement of Euler's generalized rule with `1 < m < n` (`\label{thm:euler}`,
`main.tex:160--174, 480--483`). -/
def EulerRuleStatement (n m : ℕ) : Prop :=
  1 < m → m < n →
  (pEuler n m).Prime → (qEuler n m).Prime → (rEuler n m).Prime →
  IsAmicablePair (mEuler n m) (nEuler n m)

/-- Apply an `EulerRuleStatement n m` proof to concrete parameters. -/
theorem EulerRuleStatement.apply {n m : ℕ} (h : EulerRuleStatement n m)
    (hm : 1 < m) (hmn : m < n)
    (hp : (pEuler n m).Prime) (hq : (qEuler n m).Prime) (hr : (rEuler n m).Prime) :
    IsAmicablePair (mEuler n m) (nEuler n m) :=
  h hm hmn hp hq hr

private lemma eulerA_pos (n m : ℕ) : 1 ≤ eulerA n m :=
  Nat.le_add_left 1 _

private lemma two_pow_mul_eulerA_ge_one (n m k : ℕ) : 1 ≤ 2 ^ k * eulerA n m :=
  Nat.mul_pos (Nat.one_le_two_pow) (eulerA_pos n m)

private lemma rEuler_base_ge_one (n m : ℕ) : 1 ≤ 2 ^ (n + m) * (eulerA n m) ^ 2 :=
  Nat.mul_pos Nat.one_le_two_pow (pow_pos (eulerA_pos n m) 2)

/-- Key algebraic identity `(p + 1)(q + 1) = r + 1` for Euler's rule (`main.tex:489`). -/
theorem euler_key_identity (n m : ℕ) :
    (pEuler n m + 1) * (qEuler n m + 1) = rEuler n m + 1 := by
  unfold pEuler qEuler rEuler
  rw [Nat.sub_add_cancel (two_pow_mul_eulerA_ge_one n m m),
    Nat.sub_add_cancel (two_pow_mul_eulerA_ge_one n m n),
    Nat.sub_add_cancel (rEuler_base_ge_one n m)]
  rw [pow_add]
  ring

/-- Distinctness and coprimality of prime Euler factors `p` and `q`. -/
theorem coprime_pEuler_qEuler {n m : ℕ} (hmn : m < n)
    (hp : (pEuler n m).Prime) (hq : (qEuler n m).Prime) :
    (pEuler n m).Coprime (qEuler n m) := by
  apply coprime_of_prime_lt hp hq
  unfold pEuler qEuler
  have ha : 0 < eulerA n m := eulerA_pos n m
  have hpow : 2 ^ m < 2 ^ n := Nat.pow_lt_pow_right (by decide) hmn
  have hmul : 2 ^ m * eulerA n m < 2 ^ n * eulerA n m := Nat.mul_lt_mul_of_pos_right hpow ha
  have h1 := two_pow_mul_eulerA_ge_one n m m
  omega

/-- Divisor sum of `mEuler n m` via multiplicativity (`main.tex:496`). -/
theorem sigma_mEuler {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hp : (pEuler n m).Prime) (hq : (qEuler n m).Prime) :
    ∑ d ∈ (mEuler n m).divisors, d =
      (2 ^ (n + 1) - 1) * (pEuler n m + 1) * (qEuler n m + 1) := by
  have hp_odd : Odd (pEuler n m) := by
    unfold pEuler
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hpow, mul_assoc]
    exact odd_two_mul_sub_one (two_pow_mul_eulerA_ge_one n m (m - 1))
  have hq_odd : Odd (qEuler n m) := by
    unfold qEuler
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [hpow, mul_assoc]
    exact odd_two_mul_sub_one (two_pow_mul_eulerA_ge_one n m (n - 1))
  have h2p : (2 ^ n).Coprime (pEuler n m) := two_pow_coprime_of_odd hp_odd
  have h2q : (2 ^ n).Coprime (qEuler n m) := two_pow_coprime_of_odd hq_odd
  have hpq : (pEuler n m).Coprime (qEuler n m) := coprime_pEuler_qEuler hmn hp hq
  have h2p_q : (2 ^ n * pEuler n m).Coprime (qEuler n m) := h2q.mul_left hpq
  unfold mEuler
  rw [sum_divisors_mul_of_coprime h2p_q, sum_divisors_mul_of_coprime h2p,
    sum_divisors_two_pow, sum_divisors_prime hp, sum_divisors_prime hq]

/-- Divisor sum of `nEuler n m` via multiplicativity (`main.tex:497`). -/
theorem sigma_nEuler {n m : ℕ} (hmn : m < n) (hr : (rEuler n m).Prime) :
    ∑ d ∈ (nEuler n m).divisors, d = (2 ^ (n + 1) - 1) * (rEuler n m + 1) := by
  have hr_odd : Odd (rEuler n m) := by
    unfold rEuler
    have hpos : 1 ≤ n + m := by omega
    have hpow : 2 ^ (n + m) = 2 * 2 ^ (n + m - 1) := by
      conv_lhs => rw [show n + m = (n + m - 1) + 1 by omega, pow_succ']
    rw [hpow, mul_assoc]
    exact odd_two_mul_sub_one (Nat.mul_pos Nat.one_le_two_pow (pow_pos (eulerA_pos n m) 2))
  have h2r : (2 ^ n).Coprime (rEuler n m) := two_pow_coprime_of_odd hr_odd
  unfold nEuler
  rw [sum_divisors_mul_of_coprime h2r, sum_divisors_two_pow, sum_divisors_prime hr]

/-- Equality of divisor sums `σ(mEuler n m) = σ(nEuler n m)` (`main.tex:502`). -/
theorem sigma_mEuler_eq_sigma_nEuler {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hp : (pEuler n m).Prime) (hq : (qEuler n m).Prime) (hr : (rEuler n m).Prime) :
    ∑ d ∈ (mEuler n m).divisors, d = ∑ d ∈ (nEuler n m).divisors, d := by
  rw [sigma_mEuler hm hmn hp hq, sigma_nEuler hmn hr, mul_assoc, euler_key_identity]

/-- Algebraic verification `σ(mEuler n m) = mEuler n m + nEuler n m` (`main.tex:504`). -/
theorem sigma_mEuler_eq_add {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hp : (pEuler n m).Prime) (hq : (qEuler n m).Prime) :
    ∑ d ∈ (mEuler n m).divisors, d = mEuler n m + nEuler n m := by
  rw [sigma_mEuler hm hmn hp hq]
  unfold mEuler nEuler pEuler qEuler rEuler
  have h1 := two_pow_mul_eulerA_ge_one n m m
  have h2 := two_pow_mul_eulerA_ge_one n m n
  have h3 := rEuler_base_ge_one n m
  have h4 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  have hpow_n : (2 : ℤ) ^ n = 2 ^ m * 2 ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hmn)]
  have hpow_nm : (2 : ℤ) ^ (n + m) = 2 ^ n * 2 ^ m := pow_add 2 n m
  have hpow_n1 : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
  have ha_eq : (eulerA n m : ℤ) = 2 ^ (n - m) + 1 := by
    unfold eulerA; push_cast; rfl
  zify [h1, h2, h3, h4]
  rw [ha_eq, hpow_n1, hpow_nm, hpow_n]
  ring

/-- Generalized Euler's rule for all `1 ≤ m < n` (generalizes `\label{thm:euler}`, covering
`(m, n) = (1, 8)` as well as all `1 < m < n`). -/
theorem euler_rule (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    (hp : (pEuler n m).Prime) (hq : (qEuler n m).Prime) (hr : (rEuler n m).Prime) :
    IsAmicablePair (mEuler n m) (nEuler n m) := by
  have hm0 : mEuler n m ≠ 0 := by
    unfold mEuler
    exact mul_ne_zero (mul_ne_zero (by positivity) hp.ne_zero) hq.ne_zero
  have hn0 : nEuler n m ≠ 0 := by
    unfold nEuler
    exact mul_ne_zero (by positivity) hr.ne_zero
  have hne : mEuler n m ≠ nEuler n m := by
    unfold mEuler nEuler
    intro heq
    have h1 : 2 ^ n * (pEuler n m * qEuler n m) = 2 ^ n * rEuler n m := by
      rw [← mul_assoc]
      exact heq
    exact mul_ne_of_prime hp hq hr (Nat.eq_of_mul_eq_mul_left (by positivity) h1)
  rw [isAmicablePair_iff_sum_divisors hm0 hn0 hne]
  exact ⟨sigma_mEuler_eq_add hm hmn hp hq,
    (sigma_mEuler_eq_sigma_nEuler hm hmn hp hq hr).symm.trans (sigma_mEuler_eq_add hm hmn hp hq)⟩

/-- Exact statement of Euler's generalized rule for `1 < m < n` (`\label{thm:euler}`,
`main.tex:160--174, 480--483`). -/
theorem euler_rule_statement (n m : ℕ) : EulerRuleStatement n m :=
  fun hm hmn hp hq hr ↦ euler_rule n m (le_of_lt hm) hmn hp hq hr

/-- When `n - m = 1` (i.e. `n = k + 1`, `m = k`), Euler's rule reduces to Thābit's rule
(`main.tex:176, 466`). -/
theorem euler_reduces_to_thabit (k : ℕ) :
    pEuler (k + 1) k = pThabit k ∧
    qEuler (k + 1) k = qThabit k ∧
    rEuler (k + 1) k = rThabit k ∧
    mEuler (k + 1) k = mThabit k ∧
    nEuler (k + 1) k = nThabit k := by
  have ha : eulerA (k + 1) k = 3 := by unfold eulerA; simp
  have hp : pEuler (k + 1) k = pThabit k := by unfold pEuler pThabit; rw [ha, mul_comm]
  have hq : qEuler (k + 1) k = qThabit k := by unfold qEuler qThabit; rw [ha, mul_comm]
  have hr : rEuler (k + 1) k = rThabit k := by
    unfold rEuler rThabit
    rw [ha]
    have hadd : k + 1 + k = 2 * k + 1 := by omega
    rw [hadd]
    ring_nf
  have hm : mEuler (k + 1) k = mThabit k := by unfold mEuler mThabit; rw [hp, hq]
  have hn : nEuler (k + 1) k = nThabit k := by unfold nEuler nThabit; rw [hr]
  exact ⟨hp, hq, hr, hm, hn⟩

end Papers.arxiv_2601_07444
