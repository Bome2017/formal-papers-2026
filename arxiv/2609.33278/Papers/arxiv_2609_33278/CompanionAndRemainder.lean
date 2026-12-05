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
# Companion Criterion and Intermediate-Divisor Remainder Relation (`arXiv:2609.33278`)

Formalizes Sections 7 and 8 of Zhichen Liu, *Prime-Detecting Identities from Dirichlet Inversion
and Jordan Totients* (`prime_detecting_identities.tex`),
establishing the elementary companion prime criterion $\sigma_k^{(-1)}(n) + n^k = -1$ via
factorization-case exclusions and proving the intermediate-divisor remainder bridge
$F_k(n) + R_k(n) = \sigma_k^{(-1)}(n) + n^k + 1$ together with its evaluation at $(k, n) = (1, 18)$.

## Main declarations

- **Companion prime criterion (Section 7)**:
  - `ArithmeticFunction.companion_prime_eq`: $\sigma_k^{(-1)}(p) + p^k = -1$ for every prime $p$.
  - `ArithmeticFunction.companion_cube_pos`: $\sigma_k^{(-1)}(n) + n^k > 0$ when $n \neq 0$ is
    divisible by a prime cube $p^3$.
  - `ArithmeticFunction.companion_prime_sq_mul_eq`,
    `ArithmeticFunction.companion_prime_sq_mul_ne_neg_one`: factorization
    $\sigma_k^{(-1)}(p^2 m) + (p^2 m)^k = p^k (\sigma_k^{(-1)}(m) + p^k m^k)$ and exclusion of $-1$
    for $k \ge 1$, prime $p$, and $\gcd(p, m) = 1$.
  - `ArithmeticFunction.companion_squarefree_even_pos`,
    `ArithmeticFunction.companion_squarefree_odd_lt_neg_one`: positivity for squarefree $n$ with
    even $\omega(n)$ and strict bound $< -1$ for composite squarefree $n$ with odd $\omega(n)$.
  - `ArithmeticFunction.companion_eq_neg_one_iff_prime`: for $k \ge 1$ and $n > 1$,
    $\sigma_k^{(-1)}(n) + n^k = -1 \iff n\text{ is prime}$.
- **Intermediate-divisor relation (Section 8)**:
  - `ArithmeticFunction.pow_eq_two_add_moebius_add_jordanTotient_add_remainder`:
    $n^k = 2 + \mu(n) + J_k(n) + R_k(n)$ for $k \ge 1$ and $n > 1$.
  - `ArithmeticFunction.threeFunction_add_remainder_eq`:
    $F_k(n) + R_k(n) = \sigma_k^{(-1)}(n) + n^k + 1$ for $k \ge 1$ and $n > 1$.
  - `ArithmeticFunction.threeFunction_add_remainder_eq_zero_iff_prime`:
    $F_k(n) + R_k(n) = 0 \iff n\text{ is prime}$ for $k \ge 1$ and $n > 1$.
  - `ArithmeticFunction.threeFunction_add_remainder_one_eighteen`,
    `ArithmeticFunction.threeFunction_add_remainder_one_eighteen_ne_zero`:
    $F_1(18) + R_1(18) = 10 \neq 0$.

## Source correspondence

- Section 7 (`prime_detecting_identities.tex`, lines 782–914):
  - : `ArithmeticFunction.companion_prime_eq`.
  - : `ArithmeticFunction.companion_cube_pos`.
  - :
    `ArithmeticFunction.companion_prime_sq_mul_eq`,
    `ArithmeticFunction.companion_prime_sq_mul_ne_neg_one`.
  - : `ArithmeticFunction.companion_squarefree_even_pos`.
  - : `ArithmeticFunction.companion_squarefree_odd_lt_neg_one`.
  - , :
    `ArithmeticFunction.companion_eq_neg_one_iff_prime`.
- Section 8 (, `prime_detecting_identities.tex`, lines 918–974):
  - :
    `ArithmeticFunction.pow_eq_two_add_moebius_add_jordanTotient_add_remainder`.
  - , :
    `ArithmeticFunction.threeFunction_add_remainder_eq`.
  - , :
    `ArithmeticFunction.threeFunction_add_remainder_eq_zero_iff_prime`.
  - Exceptional composite evaluation at $(k, n) = (1, 18)$ (`prime_detecting_identities.tex`,
    lines 967–972): `ArithmeticFunction.threeFunction_add_remainder_one_eighteen`,
    `ArithmeticFunction.threeFunction_add_remainder_one_eighteen_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace ArithmeticFunction

open scoped Moebius omega

/-! ### Section 7: Companion prime criterion -/

section CompanionCriterion

/-- Case I: for any prime `p` and `k : ℕ`, `sigmaInverse k p + (p : ℤ) ^ k = -1`. -/
theorem companion_prime_eq {k p : ℕ} (hp : p.Prime) :
    sigmaInverse k p + (p : ℤ) ^ k = -1 := by
  rw [sigmaInverse_apply_prime hp]
  ring

/-- Case II: if a prime cube `p ^ 3` divides a nonzero natural number `n`, then
`0 < sigmaInverse k n + (n : ℤ) ^ k` for every `k : ℕ`. -/
theorem companion_cube_pos {k n p : ℕ} (hp : p.Prime) (hp3 : p ^ 3 ∣ n) (hn : n ≠ 0) :
    0 < sigmaInverse k n + (n : ℤ) ^ k := by
  rw [sigmaInverse_eq_zero_of_prime_cube_dvd hp hp3, zero_add]
  exact pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) k

/-- Case III factorization: for a prime `p` coprime to `m` and any `k : ℕ`,
`sigmaInverse k (p ^ 2 * m) + ((p ^ 2 * m : ℕ) : ℤ) ^ k` factors as
`(p : ℤ) ^ k * (sigmaInverse k m + (p : ℤ) ^ k * (m : ℤ) ^ k)`. -/
theorem companion_prime_sq_mul_eq {k p m : ℕ} (hp : p.Prime) (hpm : p.Coprime m) :
    sigmaInverse k (p ^ 2 * m) + ((p ^ 2 * m : ℕ) : ℤ) ^ k =
      (p : ℤ) ^ k * (sigmaInverse k m + (p : ℤ) ^ k * (m : ℤ) ^ k) := by
  rw [(isMultiplicative_sigmaInverse k).map_mul_of_coprime (hpm.pow_left 2),
    sigmaInverse_apply_prime_sq hp]
  push_cast
  ring

/-- Case III exclusion: for `1 ≤ k`, prime `p`, and `p.Coprime m`,
`sigmaInverse k (p ^ 2 * m) + ((p ^ 2 * m : ℕ) : ℤ) ^ k ≠ -1`. -/
theorem companion_prime_sq_mul_ne_neg_one {k p m : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hpm : p.Coprime m) :
    sigmaInverse k (p ^ 2 * m) + ((p ^ 2 * m : ℕ) : ℤ) ^ k ≠ -1 := by
  rw [companion_prime_sq_mul_eq hp hpm]
  intro h
  have hdvd : (p : ℤ) ^ k ∣ 1 := ⟨-(sigmaInverse k m + (p : ℤ) ^ k * (m : ℤ) ^ k), by linarith⟩
  have hle : (p : ℤ) ^ k ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  have hge : (2 : ℤ) ≤ (p : ℤ) ^ k := by
    exact_mod_cast le_trans hp.two_le (Nat.le_self_pow (Nat.ne_of_gt hk) p)
  omega

private lemma companion_squarefree_eq {k n : ℕ} (hn : Squarefree n) :
    sigmaInverse k n + (n : ℤ) ^ k =
      (-1 : ℤ) ^ ω n * ∏ p ∈ n.primeFactors, ((p : ℤ) ^ k + 1) +
        ∏ p ∈ n.primeFactors, (p : ℤ) ^ k := by
  obtain ⟨hσ, -, -⟩ := factorizationCase_squarefree (k := k) hn
  rw [hσ]
  congr 1
  calc
    (n : ℤ) ^ k = ((∏ p ∈ n.primeFactors, p : ℕ) : ℤ) ^ k := by
        rw [Nat.prod_primeFactors_of_squarefree hn]
    _ = (∏ p ∈ n.primeFactors, (p : ℤ)) ^ k := by rw [Nat.cast_prod]
    _ = ∏ p ∈ n.primeFactors, (p : ℤ) ^ k := by rw [Finset.prod_pow]

private lemma finset_prod_add_one_ge_prod_add_card (s : Finset ℕ) (f : ℕ → ℤ)
    (hf : ∀ p ∈ s, (1 : ℤ) ≤ f p) :
    (1 : ℤ) ≤ ∏ p ∈ s, f p ∧ ∏ p ∈ s, f p + (s.card : ℤ) ≤ ∏ p ∈ s, (f p + 1) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : (1 : ℤ) ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ p ∈ s, (1 : ℤ) ≤ f p := fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)
    obtain ⟨hP, hih⟩ := ih hfs
    have hs : (0 : ℤ) ≤ s.card := Nat.cast_nonneg s.card
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    exact ⟨by nlinarith, by nlinarith⟩

/-- Subcase IV(a): for any squarefree natural number `n` with an even number of distinct prime
factors `ω n`, `0 < sigmaInverse k n + (n : ℤ) ^ k`. -/
theorem companion_squarefree_even_pos {k n : ℕ} (hn : Squarefree n) (heven : Even (ω n)) :
    0 < sigmaInverse k n + (n : ℤ) ^ k := by
  rw [companion_squarefree_eq hn, heven.neg_one_pow, one_mul]
  have h1 : 0 < ∏ p ∈ n.primeFactors, ((p : ℤ) ^ k + 1) := by
    refine Finset.prod_pos fun p _ ↦ ?_
    have hp_nonneg : (0 : ℤ) ≤ (p : ℤ) ^ k := pow_nonneg (Nat.cast_nonneg p) k
    omega
  have h2 : 0 < ∏ p ∈ n.primeFactors, (p : ℤ) ^ k := by
    refine Finset.prod_pos fun p hp ↦ ?_
    exact pow_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos) k
  omega

/-- Subcase IV(b): for any composite squarefree natural number `n` with an odd number of distinct
prime factors `ω n`, `sigmaInverse k n + (n : ℤ) ^ k < -1`. -/
theorem companion_squarefree_odd_lt_neg_one {k n : ℕ} (hn : Squarefree n) (hodd : Odd (ω n))
    (hnp : ¬ n.Prime) :
    sigmaInverse k n + (n : ℤ) ^ k < -1 := by
  rw [companion_squarefree_eq hn, hodd.neg_one_pow, neg_one_mul]
  have hcard_ne0 : ω n ≠ 0 := by
    intro h0
    rw [h0] at hodd
    exact Nat.not_odd_zero hodd
  have hcard_ne1 : ω n ≠ 1 := by
    intro h1
    rw [cardDistinctFactors_eq_card_primeFactors, Finset.card_eq_one] at h1
    obtain ⟨p, hp⟩ := h1
    have hp_mem : p ∈ n.primeFactors := hp ▸ Finset.mem_singleton_self p
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hnp_eq : n = p := by
      rw [← Nat.prod_primeFactors_of_squarefree hn, hp, Finset.prod_singleton]
    exact hnp (hnp_eq ▸ hp_prime)
  have hcard_ge3 : 3 ≤ n.primeFactors.card := by
    have hnot_even : ¬ Even (ω n) := Nat.not_even_iff_odd.mpr hodd
    have hnot_dvd : ¬ 2 ∣ ω n := fun hd ↦ hnot_even (even_iff_two_dvd.mpr hd)
    rw [cardDistinctFactors_eq_card_primeFactors] at hcard_ne0 hcard_ne1 hnot_dvd
    omega
  have hge := (finset_prod_add_one_ge_prod_add_card n.primeFactors (fun p ↦ (p : ℤ) ^ k)
    fun p hp ↦ one_le_pow₀ (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_le)).2
  have hcard_int : (3 : ℤ) ≤ n.primeFactors.card := by exact_mod_cast hcard_ge3
  linarith

/-- Elementary companion prime criterion: for every `1 ≤ k` and `1 < n`,
`sigmaInverse k n + (n : ℤ) ^ k = -1 ↔ n.Prime`. -/
theorem companion_eq_neg_one_iff_prime {k n : ℕ} (hk : 1 ≤ k) (hn : 1 < n) :
    sigmaInverse k n + (n : ℤ) ^ k = -1 ↔ n.Prime := by
  refine ⟨fun heq ↦ ?_, fun hp ↦ companion_prime_eq hp⟩
  by_contra hnp
  rcases (factorizationCases_trichotomy hn).1 with hsf | ⟨p, hp, hp3⟩ | ⟨hcf, hnsf⟩
  · rcases Nat.even_or_odd (ω n) with heven | hodd
    · have hpos := companion_squarefree_even_pos (k := k) hsf heven
      omega
    · have hlt := companion_squarefree_odd_lt_neg_one (k := k) hsf hodd hnp
      omega
  · have hpos := companion_cube_pos (k := k) hp hp3 (by omega)
    omega
  · have hn0 : n ≠ 0 := hcf.ne_zero
    have hle2 : ∀ q : ℕ, n.factorization q ≤ 2 :=
      (Nat.cubefree_iff_factorization_le_two hn0).mp hcf
    have hnot_le1 : ¬ ∀ q : ℕ, n.factorization q ≤ 1 := by
      rw [← Nat.squarefree_iff_factorization_le_one hn0]
      exact hnsf
    push Not at hnot_le1
    obtain ⟨p, hp_gt⟩ := hnot_le1
    have hfac : n.factorization p = 2 := by
      have hp2 := hle2 p
      omega
    have hp_ne0 : n.factorization p ≠ 0 := by omega
    have hp_mem : p ∈ n.primeFactors :=
      Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hp_ne0
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hcop : p.Coprime (ordCompl[p] n) := Nat.coprime_ordCompl hp_prime hn0
    have hn_eq : p ^ 2 * ordCompl[p] n = n := by
      rw [← hfac]
      exact Nat.ordProj_mul_ordCompl_eq_self n p
    exact companion_prime_sq_mul_ne_neg_one hk hp_prime hcop (hn_eq.symm ▸ heq)

end CompanionCriterion

/-! ### Section 8: Intermediate-divisor remainder relation -/

section RemainderRelation

/-- Divisor-sum decomposition of `n ^ k` into endpoint contributions and the intermediate-divisor
remainder `remainderTermR k n`: for every `1 ≤ k` and `1 < n`,
`(n : ℤ) ^ k = 2 + μ n + jordanTotient k n + remainderTermR k n`. -/
theorem pow_eq_two_add_moebius_add_jordanTotient_add_remainder {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 < n) :
    (n : ℤ) ^ k = 2 + μ n + jordanTotient k n + remainderTermR k n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn)
  have hμ : ∑ d ∈ n.divisors, μ d = 0 := by
    rw [sum_divisors_moebius_eq_one, one_apply_ne (Nat.ne_of_gt hn)]
  have hJ : ∑ d ∈ n.divisors, (jordanTotient k d : ℤ) = (n : ℤ) ^ k := by
    have hnat : ∑ d ∈ n.divisors, jordanTotient k d = n ^ k := by
      rw [sum_divisors_jordan_eq_pow, pow_apply, ite_eq_right fun hc ↦ Nat.ne_of_gt hk hc.1]
    exact_mod_cast hnat
  have hsum : (n : ℤ) ^ k = ∑ d ∈ n.divisors, (μ d + (jordanTotient k d : ℤ)) := by
    rw [Finset.sum_add_distrib, hμ, hJ, zero_add]
  have hsplit := Finset.sum_filter_add_sum_filter_not n.divisors (fun d ↦ d = 1 ∨ d = n)
    (fun d ↦ μ d + (jordanTotient k d : ℤ))
  have hfilter_end : n.divisors.filter (fun d ↦ d = 1 ∨ d = n) = {1, n} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd⟩
      exact hd
    · rintro (rfl | rfl)
      · exact ⟨⟨one_dvd n, hn0⟩, Or.inl rfl⟩
      · exact ⟨⟨dvd_rfl, hn0⟩, Or.inr rfl⟩
  have hfilter_mid :
      n.divisors.filter (fun d ↦ ¬ (d = 1 ∨ d = n)) =
        n.divisors.filter (fun d ↦ 1 < d ∧ d < n) := by
    refine Finset.filter_congr fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd)
    omega
  rw [hfilter_end, Finset.sum_pair hn.ne, hfilter_mid, ← remainderTermR_apply,
    moebius_apply_one, jordanTotient_one, Nat.cast_one] at hsplit
  rw [hsum, ← hsplit]
  ring

/-- Bridge identity connecting the three-function criterion `primeCriterionF k n` and remainder
`remainderTermR k n` with the companion expression: for every `1 ≤ k` and `1 < n`,
`primeCriterionF k n + remainderTermR k n = sigmaInverse k n + (n : ℤ) ^ k + 1`. -/
theorem threeFunction_add_remainder_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 < n) :
    primeCriterionF k n + remainderTermR k n = sigmaInverse k n + (n : ℤ) ^ k + 1 := by
  rw [primeCriterionF_apply, pow_eq_two_add_moebius_add_jordanTotient_add_remainder hk hn]
  ring

/-- Corrected prime criterion: for every `1 ≤ k` and `1 < n`,
`primeCriterionF k n + remainderTermR k n = 0 ↔ n.Prime`. -/
theorem threeFunction_add_remainder_eq_zero_iff_prime {k n : ℕ} (hk : 1 ≤ k) (hn : 1 < n) :
    primeCriterionF k n + remainderTermR k n = 0 ↔ n.Prime := by
  rw [threeFunction_add_remainder_eq hk hn, ← companion_eq_neg_one_iff_prime hk hn]
  omega

/-- At the exceptional composite `(k, n) = (1, 18)`,
`primeCriterionF 1 18 + remainderTermR 1 18 = 10`. -/
theorem threeFunction_add_remainder_one_eighteen :
    primeCriterionF 1 18 + remainderTermR 1 18 = 10 := by
  rw [primeCriterionF_one_eighteen, remainderTermR_one_eighteen, zero_add]

/-- At the exceptional composite `(k, n) = (1, 18)`,
`primeCriterionF 1 18 + remainderTermR 1 18 ≠ 0`. -/
theorem threeFunction_add_remainder_one_eighteen_ne_zero :
    primeCriterionF 1 18 + remainderTermR 1 18 ≠ 0 := by
  rw [threeFunction_add_remainder_one_eighteen]
  norm_num

end RemainderRelation

end ArithmeticFunction
