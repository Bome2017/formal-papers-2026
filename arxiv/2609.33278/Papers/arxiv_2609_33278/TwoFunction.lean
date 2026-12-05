module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhichen Liu, "Prime-Detecting Identities from Dirichlet Inversion and Jordan Totients"
(arXiv title: "Prime-Detecting Identities from Dirichlet Inversion"), arXiv:2609.33278
(2026-09-29 source), https://arxiv.org/abs/2609.33278. Original paper copyright (c) 2026
Zhichen Liu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2609_33278.Defs

import Papers.arxiv_2609_33278.GeneratingAndCases

/-!
# The Two-Function Prime Criterion (`arXiv:2609.33278`)

Formalizes Section 5 of Zhichen Liu, *Prime-Detecting Identities from
Dirichlet Inversion and Jordan Totients*
(`prime_detecting_identities.tex`), establishing the difference-of-
products estimate for odd-prime-count squarefree integers, the $ab^2$ reduction, parity exclusion
for odd squarefree factors at $k = 1$, and the full two-function prime characterization
$H_k(n) = \sigma_k^{(-1)}(n) + J_k(n) + 2 = 0 \iff n \text{ prime}$ for all $k, n \ge 1$ along
with its classical $k = 1$ Euler-totient specialization.

## Main declarations

- `ArithmeticFunction.two_mul_prod_erase_le_prod_add_one_sub_prod_sub_one`: explicit lower bound
  `2 * ∏ p ∈ s.erase p₀, (q p : ℤ) ≤ ∏ p ∈ s, ((q p : ℤ) + 1) - ∏ p ∈ s, ((q p : ℤ) - 1)`.
- `ArithmeticFunction.prod_add_one_sub_prod_sub_one_gt_two`: strict lower bound
  `2 < ∏ p ∈ s, ((q p : ℤ) + 1) - ∏ p ∈ s, ((q p : ℤ) - 1)` when `3 ≤ s.card` and
  `∀ p ∈ s, 2 ≤ q p`.
- `ArithmeticFunction.twoFunction_ab2_eq`: evaluation of `primeCriterionH k (a * b ^ 2)` for
  coprime squarefree `a, b` with `1 < b`.
- `ArithmeticFunction.twoFunction_odd_a_ne_neg_one`: impossibility of
  `μ a * (σ 1 a : ℤ) + (a.totient : ℤ) = -1` for odd squarefree `a`.
- `ArithmeticFunction.twoFunction_eq_zero_iff_prime`: full characterization
  `primeCriterionH k n = 0 ↔ n.Prime` for `1 ≤ k` and `1 ≤ n`.
- `ArithmeticFunction.twoFunction_classical_eq_zero_iff_prime`: classical `k = 1` specialization
  `sigmaInverse 1 n + (n.totient : ℤ) + 2 = 0 ↔ n.Prime` for `1 ≤ n`.

## Source correspondence

- Section 1 and Section 5 (`prime_detecting_identities.tex`, lines 90–103 and 443–483):
  - :
    `ArithmeticFunction.two_mul_prod_erase_le_prod_add_one_sub_prod_sub_one`,
    `ArithmeticFunction.prod_add_one_sub_prod_sub_one_gt_two`.
  - : `ArithmeticFunction.twoFunction_ab2_eq`.
  - : `ArithmeticFunction.twoFunction_odd_a_ne_neg_one`.
  - , :
    `ArithmeticFunction.twoFunction_eq_zero_iff_prime`.
  - :
    `ArithmeticFunction.twoFunction_classical_eq_zero_iff_prime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace ArithmeticFunction

open scoped Moebius sigma omega

/-- Explicit difference-of-products lower bound: for any `p₀ ∈ s` and `q : ℕ → ℕ` with
`∀ p ∈ s, 1 ≤ q p`,
`2 * ∏ p ∈ s.erase p₀, (q p : ℤ) ≤ ∏ p ∈ s, ((q p : ℤ) + 1) - ∏ p ∈ s, ((q p : ℤ) - 1)`. -/
theorem two_mul_prod_erase_le_prod_add_one_sub_prod_sub_one
    {s : Finset ℕ} {p₀ : ℕ} (hp₀ : p₀ ∈ s) {q : ℕ → ℕ} (hq : ∀ p ∈ s, 1 ≤ q p) :
    2 * ∏ p ∈ s.erase p₀, (q p : ℤ) ≤
      ∏ p ∈ s, ((q p : ℤ) + 1) - ∏ p ∈ s, ((q p : ℤ) - 1) := by
  have hmid_le_add :
      ∏ p ∈ s.erase p₀, (q p : ℤ) ≤ ∏ p ∈ s.erase p₀, ((q p : ℤ) + 1) := by
    refine Finset.prod_le_prod₀ (fun p _ ↦ Int.natCast_nonneg (q p)) fun p _ ↦ ?_
    omega
  have hsub_le_mid :
      ∏ p ∈ s.erase p₀, ((q p : ℤ) - 1) ≤ ∏ p ∈ s.erase p₀, (q p : ℤ) := by
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) fun p _ ↦ ?_
    · have hp1 : 1 ≤ q p := hq p (Finset.mem_of_mem_erase hp)
      omega
    · omega
  have hp₀1 : 1 ≤ q p₀ := hq p₀ hp₀
  have hadd :
      ((q p₀ : ℤ) + 1) * ∏ p ∈ s.erase p₀, (q p : ℤ) ≤
        ∏ p ∈ s, ((q p : ℤ) + 1) := by
    rw [← Finset.mul_prod_erase s (fun p ↦ (q p : ℤ) + 1) hp₀]
    exact mul_le_mul_of_nonneg_left hmid_le_add (by omega)
  have hsub :
      ∏ p ∈ s, ((q p : ℤ) - 1) ≤
        ((q p₀ : ℤ) - 1) * ∏ p ∈ s.erase p₀, (q p : ℤ) := by
    rw [← Finset.mul_prod_erase s (fun p ↦ (q p : ℤ) - 1) hp₀]
    exact mul_le_mul_of_nonneg_left hsub_le_mid (by omega)
  linarith

/-- Strict lower bound for the difference of products: for any `s : Finset ℕ` with `3 ≤ s.card`
and `q : ℕ → ℕ` satisfying `∀ p ∈ s, 2 ≤ q p`,
`2 < ∏ p ∈ s, ((q p : ℤ) + 1) - ∏ p ∈ s, ((q p : ℤ) - 1)`. -/
theorem prod_add_one_sub_prod_sub_one_gt_two
    {s : Finset ℕ} {q : ℕ → ℕ} (hs : 3 ≤ s.card) (hq : ∀ p ∈ s, 2 ≤ q p) :
    2 < ∏ p ∈ s, ((q p : ℤ) + 1) - ∏ p ∈ s, ((q p : ℤ) - 1) := by
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hq1 : ∀ p ∈ s, 1 ≤ q p := fun p hp ↦ le_trans (by decide) (hq p hp)
  have hbound := two_mul_prod_erase_le_prod_add_one_sub_prod_sub_one hp₀ hq1
  have hcard_erase : 2 ≤ (s.erase p₀).card := by
    rw [Finset.card_erase_of_mem hp₀]
    omega
  have hprod_ge_const :
      (2 : ℤ) ^ (s.erase p₀).card ≤ ∏ p ∈ s.erase p₀, (q p : ℤ) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun p hp ↦ ?_
    have hp2 : 2 ≤ q p := hq p (Finset.mem_of_mem_erase hp)
    exact_mod_cast hp2
  have hpow_ge : (4 : ℤ) ≤ (2 : ℤ) ^ (s.erase p₀).card := by
    have hpow : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ (s.erase p₀).card :=
      pow_le_pow_right₀ (by norm_num) hcard_erase
    norm_num at hpow
    exact hpow
  linarith

/-- Evaluation of the two-function criterion `primeCriterionH k` on `a * b ^ 2` for coprime
squarefree integers `a, b` with `1 < b`:
`primeCriterionH k (a * b ^ 2) =`
`(b : ℤ) ^ k * (μ a * (σ k a : ℤ) + jordanTotient k a * jordanTotient k b) + 2`. -/
theorem twoFunction_ab2_eq {k a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hab : a.Coprime b) (hb1 : 1 < b) :
    primeCriterionH k (a * b ^ 2) =
      (b : ℤ) ^ k * (μ a * (σ k a : ℤ) + jordanTotient k a * jordanTotient k b) + 2 := by
  obtain ⟨hσ, _, hJ⟩ := factorizationCase_ab2_values (k := k) ha hb hab hb1
  rw [primeCriterionH_apply, hσ, hJ, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  ring

/-- For every odd squarefree natural number `a`, `μ a * (σ 1 a : ℤ) + (a.totient : ℤ) ≠ -1`. -/
theorem twoFunction_odd_a_ne_neg_one {a : ℕ} (ha : Squarefree a) (ha_odd : Odd a) :
    μ a * (σ 1 a : ℤ) + (a.totient : ℤ) ≠ -1 := by
  have ha0 : a ≠ 0 := ha.ne_zero
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr ha0) with rfl | ha1
  · simp
  · let p := a.minFac
    have hp_prime : p.Prime := Nat.minFac_prime ha1.ne'
    have hp_dvd : p ∣ a := Nat.minFac_dvd a
    have hp : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, ha0⟩
    have hp_ne_two : p ≠ 2 := by
      intro hp2
      rw [hp2] at hp_dvd
      exact (Nat.not_even_iff_odd.mpr ha_odd) (even_iff_two_dvd.mpr hp_dvd)
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne_two
    have h2_add : 2 ∣ p ^ 1 + 1 := by
      rw [pow_one]
      exact even_iff_two_dvd.mp (hp_odd.add_odd odd_one)
    have h2_sub : 2 ∣ p ^ 1 - 1 := by
      rw [pow_one]
      exact even_iff_two_dvd.mp (hp_odd.tsub_odd odd_one)
    have h2_sigma : 2 ∣ σ 1 a := by
      rw [sigma_apply_of_squarefree ha]
      exact h2_add.trans (Finset.dvd_prod_of_mem _ hp)
    have h2_tot : 2 ∣ a.totient := by
      rw [← totient_apply, ← jordan_one_eq_totient, jordanTotient_apply_of_squarefree ha]
      exact h2_sub.trans (Finset.dvd_prod_of_mem _ hp)
    obtain ⟨u, hu⟩ := h2_sigma
    obtain ⟨v, hv⟩ := h2_tot
    intro heq
    rw [hu, hv, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at heq
    have h2_eq : 2 * (μ a * (u : ℤ) + (v : ℤ)) = -1 := by linarith
    omega

/-- Two-function prime criterion: for all `k ≥ 1` and `n ≥ 1`, `primeCriterionH k n = 0` if
and only if `n` is prime. -/
theorem twoFunction_eq_zero_iff_prime {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    primeCriterionH k n = 0 ↔ n.Prime := by
  refine ⟨fun hzero ↦ ?_, fun hp ↦ primeCriterionH_apply_prime hp⟩
  rcases eq_or_lt_of_le hn with rfl | hn1
  · rw [primeCriterionH_one] at hzero
    norm_num at hzero
  · by_contra hnp
    obtain ⟨htri, _⟩ := factorizationCases_trichotomy hn1
    rcases htri with hsf | ⟨p, hp, hp3⟩ | hcf
    · obtain ⟨hσ, _, hJ⟩ := factorizationCase_squarefree (k := k) hsf
      have hcard_ge_two : 2 ≤ n.primeFactors.card := by
        by_contra hlt
        have hpos : 0 < n.primeFactors.card := by
          refine Finset.card_pos.mpr ⟨n.minFac, ?_⟩
          exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn1.ne', Nat.minFac_dvd n, by omega⟩
        have hcard1 : n.primeFactors.card = 1 := by omega
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard1
        have hq_mem : q ∈ n.primeFactors := by
          rw [hq_eq]
          exact Finset.mem_singleton_self q
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hn_eq_q : n = q := by
          rw [← Nat.prod_primeFactors_of_squarefree hsf, hq_eq, Finset.prod_singleton]
        exact hnp (hn_eq_q ▸ hq_prime)
      rcases Nat.even_or_odd (ω n) with heven | hodd
      · have hσ_nonneg : 0 ≤ sigmaInverse k n := by
          rw [hσ, heven.neg_one_pow, one_mul]
          exact Finset.prod_nonneg fun p _ ↦ by positivity
        have hJ_nonneg : (0 : ℤ) ≤ jordanTotient k n := Int.natCast_nonneg _
        rw [primeCriterionH_apply] at hzero
        linarith
      · have hω_ge_two : 2 ≤ ω n := by
          rwa [cardDistinctFactors_eq_card_primeFactors]
        have hcard_ge_three : 3 ≤ n.primeFactors.card := by
          rw [← cardDistinctFactors_eq_card_primeFactors]
          obtain ⟨m, hm⟩ := hodd
          omega
        have hq_ge_two : ∀ q ∈ n.primeFactors, 2 ≤ q ^ k := by
          intro q hq
          have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
          exact le_trans hq_prime.two_le (Nat.le_self_pow (by omega) q)
        have hbound := prod_add_one_sub_prod_sub_one_gt_two hcard_ge_three hq_ge_two
        simp only [Nat.cast_pow] at hbound
        have hJ_cast :
            (jordanTotient k n : ℤ) = ∏ q ∈ n.primeFactors, ((q : ℤ) ^ k - 1) := by
          rw [hJ, Nat.cast_prod]
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hq_pos : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
          have hqk : 1 ≤ q ^ k := Nat.one_le_pow k q hq_pos
          rw [Nat.cast_sub hqk, Nat.cast_pow, Nat.cast_one]
        rw [primeCriterionH_apply, hσ, hodd.neg_one_pow, hJ_cast] at hzero
        linarith
    · obtain ⟨hσ, _, hJ⟩ := factorizationCase_cube hk (by omega : n ≠ 0) hp hp3
      rw [primeCriterionH_apply, hσ, zero_add] at hzero
      have hJ_pos : (0 : ℤ) < jordanTotient k n := Int.natCast_pos.mpr hJ
      linarith
    · obtain ⟨⟨a, b⟩, ⟨ha, hb, hab, hb1, hn_eq⟩, _⟩ := factorizationCase_ab2_existsUnique hcf
      dsimp only at ha hb hab hb1 hn_eq
      rw [hn_eq, twoFunction_ab2_eq ha hb hab hb1] at hzero
      have hbk_dvd : b ^ k ∣ 2 := by
        rw [← Int.ofNat_dvd, Nat.cast_pow, Nat.cast_ofNat]
        refine ⟨-(μ a * (σ k a : ℤ) + jordanTotient k a * jordanTotient k b), ?_⟩
        rw [mul_neg]
        linarith
      rcases eq_or_lt_of_le hk with rfl | hk2
      · rw [pow_one] at hbk_dvd
        have hb_eq : b = 2 := by
          have hb_le : b ≤ 2 := Nat.le_of_dvd (by decide) hbk_dvd
          omega
        subst hb_eq
        have ha_odd : Odd a := by
          rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
          exact Nat.prime_two.coprime_iff_not_dvd.mp hab.symm
        have htot2 : (2 : ℕ).totient = 1 := by decide
        rw [pow_one, jordan_one_eq_totient, totient_apply, totient_apply, htot2,
          Nat.cast_one, mul_one, Nat.cast_ofNat] at hzero
        have heq : μ a * (σ 1 a : ℤ) + (a.totient : ℤ) = -1 := by linarith
        exact twoFunction_odd_a_ne_neg_one ha ha_odd heq
      · have hbk_ge : 4 ≤ b ^ k := by
          have h1 : 2 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hb1 2
          have h2 : b ^ 2 ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk2
          omega
        have hbk_le : b ^ k ≤ 2 := Nat.le_of_dvd (by decide) hbk_dvd
        omega

/-- Classical `k = 1` specialization of the two-function prime criterion: for all `n ≥ 1`,
`sigmaInverse 1 n + (n.totient : ℤ) + 2 = 0` if and only if `n` is prime. -/
theorem twoFunction_classical_eq_zero_iff_prime {n : ℕ} (hn : 1 ≤ n) :
    sigmaInverse 1 n + (n.totient : ℤ) + 2 = 0 ↔ n.Prime := by
  rw [← primeCriterionH_one_left n]
  exact twoFunction_eq_zero_iff_prime le_rfl hn

end ArithmeticFunction
