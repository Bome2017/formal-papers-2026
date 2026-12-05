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
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring

/-!
# Parity Constraint Theorems, Search Bounds, and Open Problems

This module formalizes Sections 2.3, 3.7.4, 3.7.5, and 3.8 of *Formalization of Amicable Numbers
Theory* (`arXiv:2601.07444`, `main.tex:215--224, 506--541, 605--624`).

In Section 3.7.4 (`main.tex:506--526`), the source paper stated two parity constraint results
for odd--even amicable pairs without proof. Here we formalize and prove both unconditionally
under standard Lean axioms via the parity characterization of the divisor sum function `σ`.

## Main definitions

* `Papers.arxiv_2601_07444.coprimeAmicableSearchBound`, `NoCoprimeAmicableBelowBound`:
  computational search bound statement `10 ^ 65` (`main.tex:533--537`).
* `Papers.arxiv_2601_07444.OddOddAmicableConj`, `InfinitelyManyAmicableConj`,
  `NoCoprimeAmicableConj`: formal statements of the three problems from `main.tex:610--620`
  (note that `OddOddAmicableConj` is misidentified as open in the source paper and is in fact
  false, refuted by `(12285, 14595)`).

## Main results

* `Papers.arxiv_2601_07444.odd_sum_divisors_iff_exists_two_pow_mul_sq`: `σ(n)` is odd iff
  `n = 2 ^ k * a ^ 2` for some `k` and odd `a`.
* `Papers.arxiv_2601_07444.odd_member_isSquare`: in an odd--even amicable pair, the odd member
  is a perfect square (`main.tex:517--519`).
* `Papers.arxiv_2601_07444.even_member_form`: in an odd--even amicable pair, the even member
  has the form `2 ^ k * a ^ 2` with `1 ≤ k` and `Odd a` (`main.tex:521--523`).
* `Papers.arxiv_2601_07444.noCoprimeAmicableBelowBound_of_conj`: implication from
  `NoCoprimeAmicableConj` to `NoCoprimeAmicableBelowBound`.
-/

public section

namespace Papers.arxiv_2601_07444

open Finset

/-! ### Definitions of Search Bounds and Open Problems -/

/-- Empirical computational search bound `10 ^ 65` for coprime amicable pairs
(`main.tex:533`). -/
def coprimeAmicableSearchBound : ℕ :=
  10 ^ 65

/-- Statement of the empirical search bound for coprime amicable pairs (`main.tex:535--537`). -/
def NoCoprimeAmicableBelowBound : Prop :=
  ∀ m n : ℕ, m * n < coprimeAmicableSearchBound → IsAmicablePair m n → 1 < Nat.gcd m n

/-- Formal statement matching `main.tex:611--612`: no amicable pair has both members odd.
Note: although the source paper misidentifies this as an open conjecture, it is false, refuted
by the odd--odd amicable pair `(12285, 14595)` (the genuine open question is whether
opposite-parity odd--even amicable pairs exist). -/
def OddOddAmicableConj : Prop :=
  ∀ m n : ℕ, IsAmicablePair m n → ¬ (Odd m ∧ Odd n)

/-- Open conjecture: there exist infinitely many amicable pairs (`main.tex:615--616`). -/
def InfinitelyManyAmicableConj : Prop :=
  ∀ N : ℕ, ∃ m n : ℕ, N < m ∧ IsAmicablePair m n

/-- Open conjecture: no coprime amicable pairs exist (`main.tex:619--620`). -/
def NoCoprimeAmicableConj : Prop :=
  ∀ m n : ℕ, IsAmicablePair m n → 1 < Nat.gcd m n

/-- `NoCoprimeAmicableConj` directly implies `NoCoprimeAmicableBelowBound`. -/
theorem noCoprimeAmicableBelowBound_of_conj (h : NoCoprimeAmicableConj) :
    NoCoprimeAmicableBelowBound :=
  fun m n _ hpair ↦ h m n hpair

/-! ### Proofs of the Parity Constraint Theorems -/

private lemma odd_sum_geom_of_odd_prime_iff {p : ℕ} (hp : Odd p) (e : ℕ) :
    Odd (∑ i ∈ Finset.range (e + 1), p ^ i) ↔ Even e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hneven : ¬ Even (p ^ (e + 1)) := Nat.not_even_iff_odd.mpr hp.pow
    rw [Finset.sum_range_succ, Nat.odd_add, Nat.even_add_one, ih]
    simp [hneven, Nat.not_even_iff_odd]

private lemma odd_finset_prod_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.odd_mul, ih]
    simp

/-- For a nonzero natural number `n`, `σ(n)` is odd if and only if every odd prime divides `n` to
an even exponent, i.e., `n = 2 ^ k * a ^ 2` with `Odd a`. -/
theorem odd_sum_divisors_iff_exists_two_pow_mul_sq {n : ℕ} (hn : n ≠ 0) :
    Odd (∑ d ∈ n.divisors, d) ↔ ∃ k a : ℕ, Odd a ∧ n = 2 ^ k * a ^ 2 := by
  constructor
  · intro hodd
    rw [Nat.sum_divisors hn, odd_finset_prod_iff] at hodd
    have heven_odd_prime : ∀ p : ℕ, p.Prime → p ≠ 2 → Even (n.factorization p) := by
      intro p hp hp2
      by_cases hmem : p ∈ n.primeFactors
      · have hfac := hodd p hmem
        have hp_odd : Odd p := hp.odd_of_ne_two hp2
        exact (odd_sum_geom_of_odd_prime_iff hp_odd _).mp hfac
      · have hzero : n.factorization p = 0 := by
          rw [Nat.factorization_eq_zero_iff]
          exact Or.inr (Or.inl (fun hd ↦ hmem (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)))
        rw [hzero]
        exact ⟨0, rfl⟩
    set k := n.factorization 2
    set m := n / 2 ^ k
    have hdvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
    have hnm : n = 2 ^ k * m := (Nat.mul_div_cancel' hdvd).symm
    have hm0 : m ≠ 0 := right_ne_zero_of_mul (hnm ▸ hn)
    have hm_odd : Odd m := by
      rw [Nat.odd_iff]
      by_contra hne1
      have h2m : 2 ∣ m := by omega
      have hdvd' : 2 ^ (k + 1) ∣ n := by
        obtain ⟨c, hc⟩ := h2m
        refine ⟨c, ?_⟩
        rw [hnm, hc, pow_succ]
        ring
      have hle : k + 1 ≤ n.factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp hdvd'
      omega
    have hm_sq : IsSquare m := by
      rw [Nat.isSquare_iff_even_factorization]
      intro p hp
      by_cases hp2 : p = 2
      · subst hp2
        have hndvd : ¬ 2 ∣ m := hm_odd.not_two_dvd_nat
        have hzero : m.factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hndvd
        rw [hzero]
        exact ⟨0, rfl⟩
      · have hfac_eq : n.factorization p = m.factorization p := by
          rw [hnm, Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply]
          have h2k_zero : (2 ^ k).factorization p = 0 := by
            rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hp2]
          omega
        rw [← hfac_eq]
        exact heven_odd_prime p hp hp2
    obtain ⟨a, ha_eq⟩ := (isSquare_iff_exists_sq m).mp hm_sq
    have ha_odd : Odd a := by
      by_contra ha_not
      rw [Nat.not_odd_iff_even] at ha_not
      exact (Nat.not_even_iff_odd.mpr hm_odd) (ha_eq ▸ ha_not.pow_of_ne_zero (by decide))
    exact ⟨k, a, ha_odd, by rw [hnm, ha_eq]⟩
  · rintro ⟨k, a, ha_odd, rfl⟩
    have ha2_odd : Odd (a ^ 2) := ha_odd.pow
    have hcop : (2 ^ k).Coprime (a ^ 2) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr ha2_odd.not_two_dvd_nat).pow_left k
    rw [sum_divisors_mul_of_coprime hcop, sum_divisors_two_pow, Nat.odd_mul]
    refine ⟨?_, ?_⟩
    · refine ⟨2 ^ k - 1, ?_⟩
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    · have ha0 : a ≠ 0 := by
        intro h0
        subst h0
        simp at ha_odd
      have ha20 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
      rw [Nat.sum_divisors ha20, odd_finset_prod_iff]
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp2 : p ≠ 2 := by
        intro h2
        subst h2
        exact ha2_odd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp_mem)
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      rw [odd_sum_geom_of_odd_prime_iff hp_odd, Nat.factorization_pow, Finsupp.smul_apply,
        smul_eq_mul]
      exact even_two_mul _

/-- Parity constraint theorem (`OddMemberSquareTheorem`, `main.tex:508--519`): in any amicable
pair `(m, n)` with `m` odd and `n` even, `m` is a perfect square. -/
theorem odd_member_isSquare {m n : ℕ} (hpair : IsAmicablePair m n)
    (hm_odd : Odd m) (hn_even : Even n) : IsSquare m := by
  have hsig := (isAmicablePair_iff_sum_divisors hpair.ne_zero_left hpair.ne_zero_right hpair.ne).mp
    hpair
  have hodd_sum : Odd (m + n) := hm_odd.add_even hn_even
  have hodd_sig : Odd (∑ d ∈ m.divisors, d) := by rw [hsig.1]; exact hodd_sum
  obtain ⟨k, a, _, hmeq⟩ := (odd_sum_divisors_iff_exists_two_pow_mul_sq hpair.ne_zero_left).mp
    hodd_sig
  have hk0 : k = 0 := by
    by_contra hk
    have h2m : 2 ∣ m := by
      rw [hmeq]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 hk) _
    exact hm_odd.not_two_dvd_nat h2m
  subst hk0
  simp only [pow_zero, one_mul] at hmeq
  exact (isSquare_iff_exists_sq m).mpr ⟨a, hmeq⟩

/-- Parity constraint theorem (`EvenMemberFormTheorem`, `main.tex:508--523`): in any amicable
pair `(m, n)` with `m` odd and `n` even, `n = 2 ^ k * a ^ 2` for some `k ≥ 1` and odd `a`. -/
theorem even_member_form {m n : ℕ} (hpair : IsAmicablePair m n)
    (hm_odd : Odd m) (hn_even : Even n) :
    ∃ k a : ℕ, 1 ≤ k ∧ Odd a ∧ n = 2 ^ k * a ^ 2 := by
  have hsig := (isAmicablePair_iff_sum_divisors hpair.ne_zero_left hpair.ne_zero_right hpair.ne).mp
    hpair
  have hodd_sum : Odd (m + n) := hm_odd.add_even hn_even
  have hodd_sig : Odd (∑ d ∈ n.divisors, d) := by rw [hsig.2]; exact hodd_sum
  obtain ⟨k, a, ha_odd, hneq⟩ :=
    (odd_sum_divisors_iff_exists_two_pow_mul_sq hpair.ne_zero_right).mp hodd_sig
  have hk1 : 1 ≤ k := by
    by_contra hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [pow_zero, one_mul] at hneq
    have hn_odd : Odd n := by rw [hneq]; exact ha_odd.pow
    exact (Nat.not_even_iff_odd.mpr hn_odd) hn_even
  exact ⟨k, a, hk1, ha_odd, hneq⟩

end Papers.arxiv_2601_07444
