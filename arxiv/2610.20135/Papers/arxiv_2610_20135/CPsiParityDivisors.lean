module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20135.Defs

import Papers.arxiv_2610_20135.QuadraticPrelims
import Papers.arxiv_2610_20135.SquareClassSets

/-!
# Divisor Parity and Square-Class Equivalences for `24n - 1`

Divisor counting modulo $3$ and square-class equivalences relating `N.divisors.card % 4 = 2`
to `S2SetEps 1` for $N = 24n - 1 \equiv 7 \pmod 8$, supporting `thm_d` in
`Papers/arxiv-2610.20135/CPsiParity.lean`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `card_divisors_filter_mod_three_eq_one`: divisor count split modulo $3$ when `N % 3 = 2`.
* `card_divisors_modEq_two_iff_mem_S2SetEps_one`: `N.divisors.card % 4 = 2 ↔ N ∈ S2SetEps 1`
  when `N % 8 = 7`.
* `mem_S2SetEps_one_iff_exists_int_twenty_four_sub_one`: `24 * n - 1 ∈ S2SetEps 1` iff
  `24 * n - 1 = p ^ (4 * k + 1) * m ^ 2`.

## Source correspondence

Supporting arithmetic lemmas for Section 2 (`\label{thm:d}`) and Section 3
(`\label{assistlem1}`) of `UnimodalcongruenceBL.tex`
(`arXiv:2610.20135`).
-/

public section

namespace Papers.arxiv_2610_20135

open scoped NumberTheorySymbols

private lemma odd_prod_finset_cpsi {s : Finset ℕ} {f : ℕ → ℕ} :
    Odd (∏ p ∈ s, f p) ↔ ∀ p ∈ s, Odd (f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.prod_insert ha, Nat.odd_mul, ih, Finset.forall_mem_insert]

private lemma odd_card_divisors_sq {m : ℕ} (hm : 1 ≤ m) : Odd (m ^ 2).divisors.card := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  rw [Nat.card_divisors hm2, odd_prod_finset_cpsi]
  intro p _
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact ⟨m.factorization p, rfl⟩

private lemma mod_eight_of_odd_prime_pow_mul_sq {p k m : ℕ}
    (hp_odd : p % 2 = 1) (hm_odd : m % 2 = 1) :
    (p ^ (4 * k + 1) * m ^ 2) % 8 = p % 8 := by
  have hp8 : p % 8 < 8 := Nat.mod_lt p (by decide)
  have hm8 : m % 8 < 8 := Nat.mod_lt m (by decide)
  have hm2_8 : (m ^ 2) % 8 = 1 := by
    rw [sq, Nat.mul_mod]
    interval_cases h : m % 8 <;> simp <;> omega
  have hp4_8 : (p ^ 4) % 8 = 1 := by
    rw [show p ^ 4 = (p * p) * (p * p) by ring, Nat.mul_mod, Nat.mul_mod p p]
    interval_cases h : p % 8 <;> simp <;> omega
  have hp4k_8 : (p ^ (4 * k)) % 8 = 1 := by
    rw [pow_mul, Nat.pow_mod, hp4_8, one_pow]
    decide
  rw [Nat.mul_mod, pow_add, pow_one, Nat.mul_mod (p ^ (4 * k)) p, hp4k_8, hm2_8,
    one_mul, mul_one, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 8)]
  have : (p % 8) % 8 = p % 8 := Nat.mod_eq_of_lt hp8
  omega

/-- When `N % 3 = 2`, divisors congruent to `1 (mod 3)` account for half of `N.divisors.card`. -/
lemma card_divisors_filter_mod_three_eq_one {N : ℕ} (hN3 : N % 3 = 2) :
    2 * (N.divisors.filter (fun d ↦ d % 3 = 1)).card = N.divisors.card := by
  have hN0 : N ≠ 0 := by omega
  set D1 := N.divisors.filter (fun d ↦ d % 3 = 1)
  set D2 := N.divisors.filter (fun d ↦ d % 3 = 2)
  have hunion : N.divisors = D1 ∪ D2 := by
    ext d
    simp only [D1, D2, Finset.mem_union, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨fun ⟨hd, _⟩ ↦ ?_, by rintro (h | h) <;> exact h.1⟩
    have hd3_ne : d % 3 ≠ 0 := fun h0 ↦ by
      have : 3 ∣ N := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hd
      omega
    rcases (by omega : d % 3 = 1 ∨ d % 3 = 2) with h1 | h2
    · exact Or.inl ⟨⟨hd, hN0⟩, h1⟩
    · exact Or.inr ⟨⟨hd, hN0⟩, h2⟩
  have hdisj : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [D1, D2, Finset.mem_filter] at h1 h2
    omega
  have hcard_eq : D2.card = D1.card := by
    refine Finset.card_nbij' (fun d ↦ N / d) (fun d ↦ N / d) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd_mem, hd3⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
      have hd_dvd : d ∣ N := (Nat.mem_divisors.mp hd_mem).1
      have hmul : d * (N / d) = N := Nat.mul_div_cancel' hd_dvd
      have hmod3 : ((d % 3) * ((N / d) % 3)) % 3 = 2 := by
        rw [← Nat.mul_mod, hmul, hN3]
      have hq3 : (N / d) % 3 < 3 := Nat.mod_lt _ (by decide)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hN0⟩, ?_⟩)
      interval_cases h : (N / d) % 3 <;> simp [hd3] at hmod3 ⊢
    · intro d hd
      obtain ⟨hd_mem, hd3⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
      have hd_dvd : d ∣ N := (Nat.mem_divisors.mp hd_mem).1
      have hmul : d * (N / d) = N := Nat.mul_div_cancel' hd_dvd
      have hmod3 : ((d % 3) * ((N / d) % 3)) % 3 = 2 := by
        rw [← Nat.mul_mod, hmul, hN3]
      have hq3 : (N / d) % 3 < 3 := Nat.mod_lt _ (by decide)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, hN0⟩, ?_⟩)
      interval_cases h : (N / d) % 3 <;> simp [hd3] at hmod3 ⊢
    · intro d hd
      have hd_dvd : d ∣ N :=
        (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hd)).1).1
      exact Nat.div_div_self hd_dvd hN0
    · intro d hd
      have hd_dvd : d ∣ N :=
        (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hd)).1).1
      exact Nat.div_div_self hd_dvd hN0
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
  ring

/-- For `N ≡ 7 (mod 8)`, `N.divisors.card % 4 = 2` iff `N ∈ S2SetEps 1`. -/
lemma card_divisors_modEq_two_iff_mem_S2SetEps_one {N : ℕ} (hN8 : N % 8 = 7) :
    N.divisors.card % 4 = 2 ↔ N ∈ S2SetEps 1 := by
  have hN0 : N ≠ 0 := by omega
  have hN_odd : Odd N := Nat.odd_iff.mpr (by omega)
  constructor
  · intro hcard
    rw [Nat.card_divisors hN0] at hcard
    have hnot_odd : ¬ Odd (∏ q ∈ N.primeFactors, (N.factorization q + 1)) := by
      rw [Nat.odd_iff]; omega
    rw [odd_prod_finset_cpsi] at hnot_odd
    push Not at hnot_odd
    obtain ⟨p, hp_mem, hp_not_odd⟩ := hnot_odd
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_even_succ : Even (N.factorization p + 1) := hp_not_odd
    have hp_odd_fac : Odd (N.factorization p) := by
      obtain ⟨t, ht⟩ := hp_even_succ; exact ⟨t - 1, by omega⟩
    have hq_odd_succ : ∀ q ∈ N.primeFactors, q ≠ p → Odd (N.factorization q + 1) := by
      intro q hq_mem hqp
      by_contra hq_not_odd
      have hq_even : Even (N.factorization q + 1) := Nat.not_odd_iff_even.mp hq_not_odd
      obtain ⟨a, ha⟩ := hp_even_succ
      obtain ⟨b, hb⟩ := hq_even
      have hdvd_pair : 4 ∣ (N.factorization p + 1) * (N.factorization q + 1) :=
        ⟨a * b, by linarith [show (N.factorization p + 1) * (N.factorization q + 1) =
          4 * (a * b) by rw [ha, hb]; ring]⟩
      have hsub : ({p, q} : Finset ℕ) ⊆ N.primeFactors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hdvd_prod : (N.factorization p + 1) * (N.factorization q + 1) ∣
          ∏ r ∈ N.primeFactors, (N.factorization r + 1) := by
        have h := Finset.prod_dvd_prod_of_subset _ _ (fun r ↦ N.factorization r + 1) hsub
        rwa [Finset.prod_pair hqp.symm] at h
      have h4 : 4 ∣ ∏ r ∈ N.primeFactors, (N.factorization r + 1) :=
        dvd_trans hdvd_pair hdvd_prod
      omega
    have hp_mod4 : N.factorization p % 4 = 1 := by
      by_contra hne1
      obtain ⟨t, ht⟩ := hp_odd_fac
      have h4p : 4 ∣ N.factorization p + 1 := ⟨(t + 1) / 2, by omega⟩
      have h4 : 4 ∣ ∏ r ∈ N.primeFactors, (N.factorization r + 1) :=
        dvd_trans h4p (Finset.dvd_prod_of_mem _ hp_mem)
      omega
    set k : ℕ := N.factorization p / 4
    have hfp_eq : N.factorization p = 4 * k + 1 := by omega
    set m : ℕ := ∏ q ∈ N.primeFactors.erase p, q ^ (N.factorization q / 2)
    have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).ne_zero
    have hm2_0 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
    have hpow0 : p ^ (4 * k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hp_ndvd : ¬ p ∣ m := by
      have hprod_ndvd : ∀ s : Finset ℕ,
          (∀ q ∈ s, q.Prime ∧ q ≠ p) → ¬ p ∣ ∏ q ∈ s, q ^ (N.factorization q / 2) := by
        intro s hs; induction s using Finset.induction_on with
        | empty => simp [hp.not_dvd_one]
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha]
          obtain ⟨ha_pr, hap⟩ := hs a (Finset.mem_insert_self a t)
          rintro hdvd; rcases hp.dvd_mul.mp hdvd with h1 | h2
          · exact hap ((Nat.prime_dvd_prime_iff_eq hp ha_pr).mp (hp.dvd_of_dvd_pow h1)).symm
          · exact ih (fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)) h2
      exact hprod_ndvd _ fun q hq ↦ ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq),
        (Finset.mem_erase.mp hq).1⟩
    have hNeq : N = p ^ (4 * k + 1) * m ^ 2 := by
      refine Nat.factorization_inj hN0 (mul_ne_zero hpow0 hm2_0) ?_
      ext q
      rw [Nat.factorization_mul hpow0 hm2_0, Finsupp.coe_add, Pi.add_apply, hp.factorization_pow,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Nat.factorization_prod fun r hr ↦
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).ne_zero,
        Finset.sum_apply']
      by_cases hqp : q = p
      · rw [hqp, Finsupp.single_eq_same, hfp_eq, eq_comm, add_eq_left, mul_eq_zero]
        right; refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
        rw [hr_pr.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hrp)]
      · rw [Finsupp.single_eq_of_ne hqp, zero_add]
        by_cases hq_mem : q ∈ N.primeFactors
        · have hq_er : q ∈ N.primeFactors.erase p := Finset.mem_erase.mpr ⟨hqp, hq_mem⟩
          have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
          have hq_odd := hq_odd_succ q hq_mem hqp
          rw [Finset.sum_eq_single q]
          · rw [hq_pr.factorization_pow, Finsupp.single_eq_same]
            rw [Nat.odd_iff] at hq_odd; omega
          · intro r hr hrq
            have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
            rw [hr_pr.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hrq)]
          · intro hnot; exact absurd hq_er hnot
        · have hfq0 : N.factorization q = 0 := Finsupp.notMem_support_iff.mp hq_mem
          rw [hfq0, eq_comm, mul_eq_zero]
          right; refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
          rw [hr_pr.factorization_pow, Finsupp.single_eq_of_ne fun (h : q = r) ↦
            hq_mem (h ▸ Finset.mem_of_mem_erase hr)]
    have hp_odd : p % 2 = 1 := by
      have hdvd : p ∣ N := hNeq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      exact Nat.odd_iff.mp (hN_odd.of_dvd_nat hdvd)
    have hm_odd : m % 2 = 1 := by
      have hdvd : m ∣ N := hNeq ▸ dvd_mul_of_dvd_right (dvd_pow_self m (by decide)) _
      exact Nat.odd_iff.mp (hN_odd.of_dvd_nat hdvd)
    have hp8 : p % 8 = 7 := by
      have h := mod_eight_of_odd_prime_pow_mul_sq (k := k) hp_odd hm_odd
      rw [← hNeq] at h; omega
    have hJ : J(-2 | p) = -1 := (jacobiSym_neg_two_prime_eq_neg_one_iff hp).mpr (Or.inr hp8)
    exact ⟨p, k, m, hp, hJ, hp_ndvd, Nat.pos_of_ne_zero hm0, by simpa only [one_mul] using hNeq⟩
  · rintro ⟨p, k, m, hp, _, hp_ndvd, hm_pos, hNeq⟩
    rw [one_mul] at hNeq
    have hcop : (p ^ (4 * k + 1)).Coprime (m ^ 2) :=
      (hp.coprime_iff_not_dvd.mpr hp_ndvd).pow (4 * k + 1) 2
    rw [hNeq, hcop.card_divisors_mul, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_range]
    obtain ⟨t, ht⟩ := odd_card_divisors_sq hm_pos
    rw [ht, show (4 * k + 1 + 1) * (2 * t + 1) = 4 * (k * (2 * t + 1) + t) + 2 by ring]
    omega

/-- Equivalence between `24 * n - 1 ∈ S2SetEps 1` and the integer representation
`24 * (n : ℤ) - 1 = p ^ (4 * k + 1) * m ^ 2`. -/
lemma mem_S2SetEps_one_iff_exists_int_twenty_four_sub_one {n : ℕ} (hn : 1 ≤ n) :
    24 * n - 1 ∈ S2SetEps 1 ↔
      ∃ (p k : ℕ) (m : ℤ), p.Prime ∧ ¬ ((p : ℤ) ∣ m) ∧
        24 * (n : ℤ) - 1 = (p : ℤ) ^ (4 * k + 1) * m ^ 2 := by
  constructor
  · rintro ⟨p, k, m, hp, _, hp_ndvd, _, hNeq⟩
    refine ⟨p, k, (m : ℤ), hp, ?_, ?_⟩
    · exact_mod_cast hp_ndvd
    · have hcast : ((24 * n - 1 : ℕ) : ℤ) = ((1 * p ^ (4 * k + 1) * m ^ 2 : ℕ) : ℤ) :=
        congrArg Nat.cast hNeq
      push_cast [Nat.cast_sub (show 1 ≤ 24 * n by omega)] at hcast
      linarith
  · rintro ⟨p, k, m, hp, hp_ndvd, hZeq⟩
    set m₀ : ℕ := m.natAbs
    have hm2_eq : m ^ 2 = ((m₀ : ℤ) ^ 2) := by simp [m₀]
    have hNeq : 24 * n - 1 = p ^ (4 * k + 1) * m₀ ^ 2 := by
      have hcast : ((24 * n - 1 : ℕ) : ℤ) = ((p ^ (4 * k + 1) * m₀ ^ 2 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (show 1 ≤ 24 * n by omega)]
        rw [← hm2_eq]
        exact hZeq
      exact_mod_cast hcast
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have : m₀ = 0 := by omega
      rw [this] at hNeq
      omega
    have hp_ndvd₀ : ¬ p ∣ m₀ := by
      intro hdvd
      apply hp_ndvd
      exact Int.natCast_dvd.mpr hdvd
    have hN_odd : Odd (24 * n - 1) := ⟨12 * n - 1, by omega⟩
    have hp_odd : p % 2 = 1 := by
      have hdvd : p ∣ 24 * n - 1 := hNeq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      exact Nat.odd_iff.mp (hN_odd.of_dvd_nat hdvd)
    have hm_odd : m₀ % 2 = 1 := by
      have hdvd : m₀ ∣ 24 * n - 1 := hNeq ▸ dvd_mul_of_dvd_right (dvd_pow_self m₀ (by decide)) _
      exact Nat.odd_iff.mp (hN_odd.of_dvd_nat hdvd)
    have hp8 : p % 8 = 7 := by
      have h := mod_eight_of_odd_prime_pow_mul_sq (k := k) hp_odd hm_odd
      rw [← hNeq] at h; omega
    have hJ : J(-2 | p) = -1 := (jacobiSym_neg_two_prime_eq_neg_one_iff hp).mpr (Or.inr hp8)
    exact ⟨p, k, m₀, hp, hJ, hp_ndvd₀, hm₀_pos, by simpa only [one_mul] using hNeq⟩

end Papers.arxiv_2610_20135
