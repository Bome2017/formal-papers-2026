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
# The Three-Function Zero Set (`arXiv:2609.33278`)

This module formalizes Section 6 of Zhichen Liu,
*Prime-Detecting Identities from Dirichlet Inversion and Jordan Totients*
(`prime_detecting_identities.tex`), classifying all positive
integer zeros `(k, n)` (`1 ≤ k`, `1 ≤ n`) of the three-function prime criterion
$F_k(n) = \sigma_k^{(-1)}(n) + \mu(n) + J_k(n) + 3$.

For `k = 1`, the zero set consists of the primes together with the single exceptional composite
`n = 18`. For `k ≥ 2`, the zero set consists precisely of the primes.

## Main declarations

- **Part I (`k = 1`)**:
  - `ArithmeticFunction.threeFunction_one_squarefree_eq`: closed form for `primeCriterionF 1 n` on
    squarefree `n`.
  - `ArithmeticFunction.threeFunction_one_squarefree_eq_zero_iff_prime`: squarefree zeros of
    `primeCriterionF 1` are precisely the primes.
  - `ArithmeticFunction.threeFunction_one_cube_pos`: strict positivity of `primeCriterionF 1 n`
    when a prime cube divides `n`.
  - `ArithmeticFunction.threeFunction_one_ab2_eq`: `ab^2` factorization formula for
    `primeCriterionF 1 (a * b ^ 2)`.
  - `ArithmeticFunction.threeFunction_one_ab2_eq_zero_iff`: for coprime squarefree `a, b` with
    `1 < b`, `primeCriterionF 1 (a * b ^ 2) = 0 ↔ a * b ^ 2 = 18`.
  - `ArithmeticFunction.threeFunction_eq_zero_iff_of_eq_one`: classification for `k = 1` and
    `1 ≤ n`.
- **Part II (`2 ≤ k`)**:
  - `ArithmeticFunction.threeFunction_squarefree_eq`,
    `ArithmeticFunction.threeFunction_squarefree_indexed_eq`: squarefree closed forms for
    `primeCriterionF k n`.
  - `ArithmeticFunction.higher_product_difference_gt_two`: product difference estimate
    `2 < ∏ (q i + 1) - ∏ (q i - 1)` when `3 ≤ s.card` and `4 ≤ q i`.
  - `ArithmeticFunction.threeFunction_cube_eq`, `ArithmeticFunction.threeFunction_cube_pos`:
    formula and positivity of `primeCriterionF k n` when a prime cube divides `n`.
  - `ArithmeticFunction.threeFunction_ab2_eq`,
    `ArithmeticFunction.threeFunction_ab2_bracket_eq`,
    `ArithmeticFunction.threeFunction_ab2_ne_zero`: `ab^2` factorization formula, prime-product
    bracket identity, and non-vanishing for `2 ≤ k`.
  - `ArithmeticFunction.threeFunction_eq_zero_iff_of_two_le`: classification for `2 ≤ k` and
    `1 ≤ n`.
- **Main theorem**:
  - `ArithmeticFunction.threeFunction_eq_zero_iff`: full classification of zeros of
    `primeCriterionF k n` for `1 ≤ k` and `1 ≤ n`.

## Source correspondence

* Section 6 (, `prime_detecting_identities.tex`, lines 485–781):
  * , :
    `ArithmeticFunction.threeFunction_one_squarefree_eq`.
  * :
    `ArithmeticFunction.threeFunction_one_squarefree_eq_zero_iff_prime`.
  * : `ArithmeticFunction.threeFunction_one_cube_pos`.
  * , :
    `ArithmeticFunction.threeFunction_one_ab2_eq`.
  * , , ,
    : `ArithmeticFunction.threeFunction_one_ab2_eq_zero_iff`.
  * , ,
    : `ArithmeticFunction.threeFunction_squarefree_eq`,
    `ArithmeticFunction.threeFunction_squarefree_indexed_eq`.
  * , :
    `ArithmeticFunction.higher_product_difference_gt_two`.
  * , :
    `ArithmeticFunction.threeFunction_cube_eq`, `ArithmeticFunction.threeFunction_cube_pos`.
  * , :
    `ArithmeticFunction.threeFunction_ab2_eq`.
  * , ,
    : `ArithmeticFunction.threeFunction_ab2_bracket_eq`,
    `ArithmeticFunction.threeFunction_ab2_ne_zero`.
  * , :
    `ArithmeticFunction.threeFunction_ab2_ne_zero`.
  * :
    `ArithmeticFunction.threeFunction_eq_zero_iff_of_two_le`.
  * : `ArithmeticFunction.threeFunction_eq_zero_iff_of_eq_one`,
    `ArithmeticFunction.threeFunction_eq_zero_iff_of_two_le`,
    `ArithmeticFunction.threeFunction_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace ArithmeticFunction

open scoped zeta Moebius sigma omega

/-! ### Part I: Classification for `k = 1` -/

section CaseOne

/-- For squarefree `n : ℕ`, `primeCriterionF 1 n = μ n * (σ 1 n + 1) + n.totient + 3`. -/
theorem threeFunction_one_squarefree_eq {n : ℕ} (hn : Squarefree n) :
    primeCriterionF 1 n = μ n * ((σ 1 n : ℤ) + 1) + (n.totient : ℤ) + 3 := by
  rw [primeCriterionF_one_left, sigmaInverse_apply_of_squarefree hn]
  ring

/-- A squarefree natural number `n` satisfies `primeCriterionF 1 n = 0` if and only if `n` is
prime. -/
theorem threeFunction_one_squarefree_eq_zero_iff_prime {n : ℕ} (hn : Squarefree n) :
    primeCriterionF 1 n = 0 ↔ n.Prime := by
  refine ⟨fun hF ↦ ?_, fun hp ↦ primeCriterionF_apply_prime hp⟩
  have hn0 : n ≠ 0 := hn.ne_zero
  rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hn0) with rfl | hn1
  · rw [primeCriterionF_one] at hF
    omega
  · rw [threeFunction_one_squarefree_eq hn] at hF
    obtain ⟨_, hμ, _⟩ := factorizationCase_squarefree (k := 1) hn
    rcases Nat.even_or_odd (ω n) with hev | hod
    · rw [hμ, hev.neg_one_pow, one_mul] at hF
      omega
    · rw [hμ, hod.neg_one_pow, neg_one_mul] at hF
      by_contra hnp
      obtain ⟨d, hd1, hdn, hdvd⟩ := exists_proper_nontrivial_dvd_of_composite hn1 hnp
      have hsig : 1 + d + n ≤ σ 1 n := one_add_dvd_add_self_le_sigma_one hd1 hdn hdvd
      have htot : n.totient ≤ n - 1 := totient_le_sub_one_of_one_lt hn1
      have htot_z : (n.totient : ℤ) ≤ (n : ℤ) - 1 := by
        zify [Nat.one_le_of_lt hn1] at htot
        exact htot
      have hsig_z : 1 + (d : ℤ) + (n : ℤ) ≤ (σ 1 n : ℤ) := by
        zify at hsig
        exact hsig
      omega

/-- If a prime cube `p ^ 3` divides `n`, then `0 < primeCriterionF 1 n`. -/
theorem threeFunction_one_cube_pos {n p : ℕ} (hp : p.Prime) (hp3 : p ^ 3 ∣ n) :
    0 < primeCriterionF 1 n := by
  have hnsf : ¬ Squarefree n := by
    intro hsf
    exact hp.not_isUnit (hsf p (dvd_trans ⟨p, by ring⟩ hp3))
  rw [primeCriterionF_one_left, sigmaInverse_eq_zero_of_prime_cube_dvd hp hp3,
    moebius_eq_zero_of_not_squarefree hnsf]
  omega

/-- On `a * b ^ 2` with coprime squarefree `a, b` and `1 < b`,
`primeCriterionF 1 (a * b ^ 2) = b * (μ a * σ 1 a + a.totient * b.totient) + 3`. -/
theorem threeFunction_one_ab2_eq {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hab : a.Coprime b) (hb1 : 1 < b) :
    primeCriterionF 1 (a * b ^ 2) =
      (b : ℤ) * (μ a * (σ 1 a : ℤ) + (a.totient : ℤ) * (b.totient : ℤ)) + 3 := by
  obtain ⟨hσ, hμ, hJ⟩ := factorizationCase_ab2_values (k := 1) ha hb hab hb1
  simp only [jordanTotient_one_left, totient_apply, _root_.pow_one] at hJ
  rw [primeCriterionF_one_left, hσ, hμ, hJ]
  push_cast
  ring

private lemma two_dvd_sigma_one_of_squarefree_odd {a : ℕ} (ha : Squarefree a) (ha1 : 1 < a)
    (ha_odd : ¬ 2 ∣ a) : 2 ∣ σ 1 a := by
  have hne : a.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hmem
    have hprod := Nat.prod_primeFactors_of_squarefree ha
    rw [hmem, Finset.prod_empty] at hprod
    omega
  obtain ⟨p, hp_mem⟩ := hne
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp_mem
  have hp2 : p ≠ 2 := fun h ↦ ha_odd (h ▸ hpa)
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · exact hodd
  have h2p1 : 2 ∣ p ^ 1 + 1 := by
    rw [_root_.pow_one]
    omega
  have hp1_dvd : p ^ 1 + 1 ∣ ∏ q ∈ a.primeFactors, (q ^ 1 + 1) :=
    Finset.dvd_prod_of_mem (fun q ↦ q ^ 1 + 1) hp_mem
  rw [sigma_apply_of_squarefree ha]
  exact h2p1.trans hp1_dvd

private lemma sigma_totient_two_mul_of_squarefree {c : ℕ} (hc : Squarefree (2 * c)) :
    σ 1 (2 * c) = 3 * σ 1 c ∧ (2 * c).totient = c.totient := by
  have hc_odd : ¬ 2 ∣ c := by
    rintro ⟨d, rfl⟩
    exact Nat.prime_two.not_isUnit (hc 2 ⟨d, by ring⟩)
  have hcop : Nat.Coprime 2 c := Nat.prime_two.coprime_iff_not_dvd.mpr hc_odd
  have hsig2 : σ 1 2 = 3 := by decide
  have htot2 : (2 : ℕ).totient = 1 := by decide
  refine ⟨?_, ?_⟩
  · rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig2]
  · rw [Nat.totient_mul hcop, htot2, one_mul]

/-- For coprime squarefree `a, b` with `1 < b`, `primeCriterionF 1 (a * b ^ 2) = 0` holds if and
only if `a * b ^ 2 = 18`. -/
theorem threeFunction_one_ab2_eq_zero_iff {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hab : a.Coprime b) (hb1 : 1 < b) :
    primeCriterionF 1 (a * b ^ 2) = 0 ↔ a * b ^ 2 = 18 := by
  refine ⟨fun hF ↦ ?_, fun h18 ↦ h18 ▸ primeCriterionF_one_eighteen⟩
  rw [threeFunction_one_ab2_eq ha hb hab hb1] at hF
  have hmul : (b : ℤ) * (μ a * (σ 1 a : ℤ) + (a.totient : ℤ) * (b.totient : ℤ)) = -3 := by
    omega
  have hbdvd_z : (b : ℤ) ∣ (3 : ℤ) :=
    dvd_neg.mp ⟨μ a * (σ 1 a : ℤ) + (a.totient : ℤ) * (b.totient : ℤ), by linarith⟩
  have hbdvd : b ∣ 3 := Int.ofNat_dvd.mp hbdvd_z
  have hb3 : b = 3 := by
    have hble : b ≤ 3 := Nat.le_of_dvd (by decide) hbdvd
    rcases (by omega : b = 2 ∨ b = 3) with rfl | rfl
    · exact absurd hbdvd (by decide)
    · rfl
  subst hb3
  have htot3 : (3 : ℕ).totient = 2 := by decide
  rw [htot3] at hmul
  have ha_eq : μ a * (σ 1 a : ℤ) + 2 * (a.totient : ℤ) = -1 := by
    push_cast at hmul
    linarith
  obtain ⟨_, hμa, _⟩ := factorizationCase_squarefree (k := 1) ha
  have hμ_neg : μ a = -1 := by
    rcases Nat.even_or_odd (ω a) with hev | hod
    · rw [hμa, hev.neg_one_pow, one_mul] at ha_eq
      omega
    · rw [hμa, hod.neg_one_pow]
  rw [hμ_neg, neg_one_mul] at ha_eq
  have ha1 : 1 < a := by
    have ha0 : a ≠ 0 := ha.ne_zero
    have ha_ne1 : a ≠ 1 := by
      rintro rfl
      rw [moebius_apply_one] at hμ_neg
      omega
    omega
  by_cases h2 : 2 ∣ a
  · obtain ⟨c, rfl⟩ := h2
    have hc_sf : Squarefree c := ha.squarefree_of_dvd (dvd_mul_left c 2)
    obtain ⟨hsig_c, htot_c⟩ := sigma_totient_two_mul_of_squarefree ha
    rw [hsig_c, htot_c] at ha_eq
    have hc_eq : 3 * (σ 1 c : ℤ) - 2 * (c.totient : ℤ) = 1 := by
      push_cast at ha_eq
      omega
    rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hc_sf.ne_zero) with rfl | hc1
    · norm_num
    · have hsig := one_add_self_le_sigma_one hc1
      have htot := totient_le_sub_one_of_one_lt hc1
      have htot_z : (c.totient : ℤ) ≤ (c : ℤ) - 1 := by
        zify [Nat.one_le_of_lt hc1] at htot
        exact htot
      have hsig_z : (c : ℤ) + 1 ≤ (σ 1 c : ℤ) := by
        zify at hsig
        exact hsig
      omega
  · obtain ⟨m, hm⟩ := two_dvd_sigma_one_of_squarefree_odd ha ha1 h2
    rw [hm] at ha_eq
    push_cast at ha_eq
    omega

/-- Classification at `k = 1`: for every `1 ≤ n`, `primeCriterionF 1 n = 0` if and only if
`n.Prime ∨ n = 18`. -/
theorem threeFunction_eq_zero_iff_of_eq_one {n : ℕ} (hn : 1 ≤ n) :
    primeCriterionF 1 n = 0 ↔ n.Prime ∨ n = 18 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn1
  · rw [primeCriterionF_one]
    refine ⟨fun h ↦ by omega, fun h ↦ ?_⟩
    rcases h with hp | h18
    · exact absurd hp Nat.not_prime_one
    · omega
  · refine ⟨fun hF ↦ ?_, fun h ↦ ?_⟩
    · rcases (factorizationCases_trichotomy hn1).1 with hsf | ⟨p, hp, hp3⟩ | hcf
      · exact Or.inl ((threeFunction_one_squarefree_eq_zero_iff_prime hsf).mp hF)
      · exact absurd hF (ne_of_gt (threeFunction_one_cube_pos hp hp3))
      · obtain ⟨⟨a, b⟩, ⟨ha, hb, hab, hb1, rfl⟩, -⟩ := factorizationCase_ab2_existsUnique hcf
        exact Or.inr ((threeFunction_one_ab2_eq_zero_iff ha hb hab hb1).mp hF)
    · rcases h with hp | rfl
      · exact primeCriterionF_apply_prime hp
      · exact primeCriterionF_one_eighteen

end CaseOne

/-! ### Part II: Classification for `2 ≤ k` -/

section CaseHigher

private lemma coe_jordanTotient_of_squarefree {k n : ℕ} (hn : Squarefree n) :
    (jordanTotient k n : ℤ) = ∏ p ∈ n.primeFactors, ((p : ℤ) ^ k - 1) := by
  rw [jordanTotient_apply_of_squarefree hn, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Nat.prime_of_mem_primeFactors hp).pos
  rw [Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]

/-- For squarefree `n : ℕ` and any `k : ℕ`,
`primeCriterionF k n = (-1) ^ ω n * (∏ p ∈ n.primeFactors, (p ^ k + 1) + 1) +
  ∏ p ∈ n.primeFactors, (p ^ k - 1) + 3`. -/
theorem threeFunction_squarefree_eq {k n : ℕ} (hn : Squarefree n) :
    primeCriterionF k n =
      (-1 : ℤ) ^ ω n * (∏ p ∈ n.primeFactors, ((p : ℤ) ^ k + 1) + 1) +
        ∏ p ∈ n.primeFactors, ((p : ℤ) ^ k - 1) + 3 := by
  obtain ⟨hσ, hμ, _⟩ := factorizationCase_squarefree (k := k) hn
  rw [primeCriterionF_apply, hσ, hμ, coe_jordanTotient_of_squarefree hn]
  ring

/-- Indexed form of `threeFunction_squarefree_eq` for `n = ∏ j : Fin r, p j` with injective prime
family `p : Fin r → ℕ`. -/
theorem threeFunction_squarefree_indexed_eq {k r n : ℕ} (p : Fin r → ℕ)
    (hinj : Function.Injective p) (hprime : ∀ j : Fin r, (p j).Prime)
    (hn : n = ∏ j : Fin r, p j) :
    primeCriterionF k n =
      (-1 : ℤ) ^ r * (∏ j : Fin r, ((p j : ℤ) ^ k + 1) + 1) +
        ∏ j : Fin r, ((p j : ℤ) ^ k - 1) + 3 := by
  obtain ⟨hσ, hμ, hJ⟩ := factorizationCase_squarefree_indexed (k := k) p hinj hprime hn
  have hJ_cast : (jordanTotient k n : ℤ) = ∏ j : Fin r, ((p j : ℤ) ^ k - 1) := by
    rw [hJ, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hp1 : 1 ≤ p j ^ k := Nat.one_le_pow k (p j) (hprime j).pos
    rw [Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]
  rw [primeCriterionF_apply, hσ, hμ, hJ_cast]
  ring

/-- Product-difference lower bound: if `3 ≤ s.card` and `4 ≤ q i` for all `i ∈ s`, then
`2 < ∏ i ∈ s, (q i + 1) - ∏ i ∈ s, (q i - 1)` in `ℤ`. -/
theorem higher_product_difference_gt_two {ι : Type*} {s : Finset ι} {q : ι → ℕ}
    (hs : 3 ≤ s.card) (hq : ∀ i ∈ s, 4 ≤ q i) :
    (2 : ℤ) < ∏ i ∈ s, ((q i : ℤ) + 1) - ∏ i ∈ s, ((q i : ℤ) - 1) := by
  classical
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hne
  let s' := s.erase i₀
  have hi₀_not : i₀ ∉ s' := Finset.notMem_erase i₀ s
  have hsub : s' ⊆ s := Finset.erase_subset i₀ s
  have hs_eq : insert i₀ s' = s := Finset.insert_erase hi₀
  have hcard' : 2 ≤ s'.card := by
    rw [Finset.card_erase_of_mem hi₀]
    omega
  have hle1 : ∏ i ∈ s', q i ≤ ∏ i ∈ s', (q i + 1) :=
    Finset.prod_le_prod fun i _ ↦ Nat.le_succ (q i)
  have hle2 : ∏ i ∈ s', (q i - 1) ≤ ∏ i ∈ s', q i :=
    Finset.prod_le_prod fun i _ ↦ Nat.sub_le (q i) 1
  have hle4 : 4 ^ s'.card ≤ ∏ i ∈ s', q i := by
    calc 4 ^ s'.card
        = ∏ _ ∈ s', 4 := by rw [Finset.prod_const]
      _ ≤ ∏ i ∈ s', q i := Finset.prod_le_prod fun i hi ↦ hq i (hsub hi)
  have hpow4 : 16 ≤ 4 ^ s'.card :=
    le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_right (by decide) hcard')
  have hprod'_gt : (1 : ℤ) < ∏ i ∈ s', (q i : ℤ) := by
    have hnat : 1 < ∏ i ∈ s', q i := by omega
    exact_mod_cast hnat
  have hsub_eq : ∏ i ∈ s, ((q i : ℤ) - 1) =
      ((q i₀ : ℤ) - 1) * ∏ i ∈ s', ((q i : ℤ) - 1) := by
    rw [← hs_eq, Finset.prod_insert hi₀_not]
  have hadd_eq : ∏ i ∈ s, ((q i : ℤ) + 1) =
      ((q i₀ : ℤ) + 1) * ∏ i ∈ s', ((q i : ℤ) + 1) := by
    rw [← hs_eq, Finset.prod_insert hi₀_not]
  have hmid_eq : ∏ i ∈ s, (q i : ℤ) = (q i₀ : ℤ) * ∏ i ∈ s', (q i : ℤ) := by
    rw [← hs_eq, Finset.prod_insert hi₀_not]
  have hle1_z : ∏ i ∈ s', (q i : ℤ) ≤ ∏ i ∈ s', ((q i : ℤ) + 1) := by
    exact_mod_cast hle1
  have hle2_z : ∏ i ∈ s', ((q i : ℤ) - 1) ≤ ∏ i ∈ s', (q i : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).mpr hle2
    rw [Nat.cast_prod, Nat.cast_prod] at h
    refine le_trans (le_of_eq ?_) h
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_le : 1 ≤ q i := le_trans (by decide) (hq i (hsub hi))
    rw [Nat.cast_sub hi_le, Nat.cast_one]
  have hi₀_nonneg1 : (0 : ℤ) ≤ (q i₀ : ℤ) + 1 := by omega
  have hi₀_nonneg2 : (0 : ℤ) ≤ (q i₀ : ℤ) - 1 := by
    have := hq i₀ hi₀
    omega
  have hdiff1 : ∏ i ∈ s', (q i : ℤ) ≤ ∏ i ∈ s, ((q i : ℤ) + 1) - ∏ i ∈ s, (q i : ℤ) := by
    have hmul := mul_le_mul_of_nonneg_left hle1_z hi₀_nonneg1
    rw [add_mul, one_mul, ← hmid_eq, ← hadd_eq] at hmul
    linarith
  have hdiff2 : ∏ i ∈ s', (q i : ℤ) ≤ ∏ i ∈ s, (q i : ℤ) - ∏ i ∈ s, ((q i : ℤ) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hle2_z hi₀_nonneg2
    rw [← hsub_eq, sub_mul, one_mul, ← hmid_eq] at hmul
    linarith
  linarith

/-- If a prime cube `p ^ 3` divides `n`, then `primeCriterionF k n = jordanTotient k n + 3`. -/
theorem threeFunction_cube_eq {k n p : ℕ} (hp : p.Prime) (hp3 : p ^ 3 ∣ n) :
    primeCriterionF k n = (jordanTotient k n : ℤ) + 3 := by
  have hnsf : ¬ Squarefree n := by
    intro hsf
    exact hp.not_isUnit (hsf p (dvd_trans ⟨p, by ring⟩ hp3))
  rw [primeCriterionF_apply, sigmaInverse_eq_zero_of_prime_cube_dvd hp hp3,
    moebius_eq_zero_of_not_squarefree hnsf]
  ring

/-- If a prime cube `p ^ 3` divides `n`, then `0 < primeCriterionF k n` for every `k : ℕ`. -/
theorem threeFunction_cube_pos {k n p : ℕ} (hp : p.Prime) (hp3 : p ^ 3 ∣ n) :
    0 < primeCriterionF k n := by
  rw [threeFunction_cube_eq hp hp3]
  omega

/-- On `a * b ^ 2` with coprime squarefree `a, b` and `1 < b`,
`primeCriterionF k (a * b ^ 2) = b ^ k * (μ a * σ k a + jordanTotient k a * jordanTotient k b) +
  3`. -/
theorem threeFunction_ab2_eq {k a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hab : a.Coprime b) (hb1 : 1 < b) :
    primeCriterionF k (a * b ^ 2) =
      (b : ℤ) ^ k *
        (μ a * (σ k a : ℤ) + (jordanTotient k a : ℤ) * (jordanTotient k b : ℤ)) + 3 := by
  obtain ⟨hσ, hμ, hJ⟩ := factorizationCase_ab2_values (k := k) ha hb hab hb1
  rw [primeCriterionF_apply, hσ, hμ, hJ]
  push_cast
  ring

/-- Expansion of the bracketed factor `T = μ a * σ k a + jordanTotient k a * jordanTotient k b`
for squarefree `a, b`. -/
theorem threeFunction_ab2_bracket_eq {k a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    μ a * (σ k a : ℤ) + (jordanTotient k a : ℤ) * (jordanTotient k b : ℤ) =
      (-1 : ℤ) ^ ω a * ∏ p ∈ a.primeFactors, ((p : ℤ) ^ k + 1) +
        (∏ p ∈ a.primeFactors, ((p : ℤ) ^ k - 1)) *
          ∏ q ∈ b.primeFactors, ((q : ℤ) ^ k - 1) := by
  obtain ⟨_, hμa, _⟩ := factorizationCase_squarefree (k := k) ha
  have hσa_cast : (σ k a : ℤ) = ∏ p ∈ a.primeFactors, ((p : ℤ) ^ k + 1) := by
    rw [sigma_apply_of_squarefree ha, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    push_cast
    rfl
  rw [hμa, hσa_cast, coe_jordanTotient_of_squarefree ha, coe_jordanTotient_of_squarefree hb]

/-- For `2 ≤ k`, coprime squarefree `a, b`, and `1 < b`, `primeCriterionF k (a * b ^ 2) ≠ 0`. -/
theorem threeFunction_ab2_ne_zero {k a b : ℕ} (hk : 2 ≤ k) (ha : Squarefree a)
    (hb : Squarefree b) (hab : a.Coprime b) (hb1 : 1 < b) :
    primeCriterionF k (a * b ^ 2) ≠ 0 := by
  rw [threeFunction_ab2_eq ha hb hab hb1]
  have hT := threeFunction_ab2_bracket_eq (k := k) ha hb
  set A : ℤ := ∏ p ∈ a.primeFactors, ((p : ℤ) ^ k + 1)
  set B : ℤ :=
    (∏ p ∈ a.primeFactors, ((p : ℤ) ^ k - 1)) * ∏ q ∈ b.primeFactors, ((q : ℤ) ^ k - 1)
  set T : ℤ := μ a * (σ k a : ℤ) + (jordanTotient k a : ℤ) * (jordanTotient k b : ℤ)
  have hA_pos : 0 < A := Finset.prod_pos fun p _ ↦ by positivity
  have hB_nonneg : 0 ≤ B := by
    refine mul_nonneg (Finset.prod_nonneg fun p hp ↦ ?_) (Finset.prod_nonneg fun q hq ↦ ?_)
    · have hp1 : (1 : ℤ) ≤ (p : ℤ) ^ k :=
        one_le_pow₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      omega
    · have hq1 : (1 : ℤ) ≤ (q : ℤ) ^ k :=
        one_le_pow₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le)
      omega
  have hbk : (4 : ℤ) ≤ (b : ℤ) ^ k := by
    have h1 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have h2 : 2 ^ k ≤ b ^ k := Nat.pow_le_pow_left hb1 k
    exact_mod_cast (show 4 ≤ b ^ k from le_trans (by decide : 4 ≤ 2 ^ 2) (le_trans h1 h2))
  have hmul_ne : (b : ℤ) ^ k * T ≠ -3 := by
    rcases Nat.even_or_odd (ω a) with hev | hod
    · rw [hev.neg_one_pow, one_mul] at hT
      have hT_pos : 0 < T := by linarith
      have hprod_pos : 0 < (b : ℤ) ^ k * T := mul_pos (by linarith) hT_pos
      omega
    · rw [hod.neg_one_pow, neg_one_mul] at hT
      by_cases hT_nonneg : 0 ≤ T
      · have hprod_nonneg : 0 ≤ (b : ℤ) ^ k * T := mul_nonneg (by linarith) hT_nonneg
        omega
      · have hT_le : T ≤ -1 := by omega
        have hmul_le : (b : ℤ) ^ k * T ≤ -4 := by
          calc (b : ℤ) ^ k * T
              ≤ (b : ℤ) ^ k * (-1) := mul_le_mul_of_nonneg_left hT_le (by linarith)
            _ ≤ -4 := by linarith
        omega
  intro hzero
  exact hmul_ne (by omega)

/-- Classification for `2 ≤ k`: for every `1 ≤ n`, `primeCriterionF k n = 0` if and only if `n`
is prime. -/
theorem threeFunction_eq_zero_iff_of_two_le {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    primeCriterionF k n = 0 ↔ n.Prime := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn1
  · rw [primeCriterionF_one]
    exact ⟨fun h ↦ by omega, fun hp ↦ absurd hp Nat.not_prime_one⟩
  · refine ⟨fun hF ↦ ?_, fun hp ↦ primeCriterionF_apply_prime hp⟩
    by_contra hnp
    rcases (factorizationCases_trichotomy hn1).1 with hsf | ⟨p, hp, hp3⟩ | hcf
    · rw [threeFunction_squarefree_eq hsf] at hF
      have hcard_ge2 : 2 ≤ n.primeFactors.card := by
        by_contra hlt
        have hle1 : n.primeFactors.card ≤ 1 := by omega
        rcases (by omega : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1) with hc0 | hc1
        · have hpf : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
          have hprod := Nat.prod_primeFactors_of_squarefree hsf
          rw [hpf, Finset.prod_empty] at hprod
          omega
        · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
          have hprod := Nat.prod_primeFactors_of_squarefree hsf
          rw [hp_eq, Finset.prod_singleton] at hprod
          have hp_mem : p ∈ n.primeFactors := by
            rw [hp_eq]
            exact Finset.mem_singleton_self p
          exact hnp (hprod ▸ Nat.prime_of_mem_primeFactors hp_mem)
      rcases Nat.even_or_odd (ω n) with hev | hod
      · rw [hev.neg_one_pow, one_mul] at hF
        have h1_nonneg : (0 : ℤ) ≤ ∏ p ∈ n.primeFactors, ((p : ℤ) ^ k + 1) :=
          Finset.prod_nonneg fun p _ ↦ by positivity
        have h2_nonneg : (0 : ℤ) ≤ ∏ p ∈ n.primeFactors, ((p : ℤ) ^ k - 1) := by
          refine Finset.prod_nonneg fun p hp ↦ ?_
          have hp1 : (1 : ℤ) ≤ (p : ℤ) ^ k :=
            one_le_pow₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
          omega
        omega
      · have hω_card : ω n = n.primeFactors.card := cardDistinctFactors_eq_card_primeFactors
        have hcard_ge3 : 3 ≤ n.primeFactors.card := by
          rw [← hω_card]
          rcases hod with ⟨m, hm⟩
          omega
        have hq : ∀ p ∈ n.primeFactors, 4 ≤ p ^ k := fun p hp ↦ by
          have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
          exact le_trans (by decide : 4 ≤ 2 ^ 2)
            (le_trans (Nat.pow_le_pow_right (by decide) hk) (Nat.pow_le_pow_left hp2 k))
        have hgt := higher_product_difference_gt_two hcard_ge3 hq
        simp only [Nat.cast_pow] at hgt
        rw [hod.neg_one_pow, neg_one_mul] at hF
        omega
    · exact absurd hF (ne_of_gt (threeFunction_cube_pos hp hp3))
    · obtain ⟨⟨a, b⟩, ⟨ha, hb, hab, hb1, rfl⟩, -⟩ := factorizationCase_ab2_existsUnique hcf
      exact threeFunction_ab2_ne_zero hk ha hb hab hb1 hF

end CaseHigher

/-! ### Main theorem -/

section MainTheorem

/-- Classification of the zeros of `primeCriterionF k n` for all `1 ≤ k` and `1 ≤ n`:
`primeCriterionF k n = 0` if and only if `n.Prime ∨ n = 18` when `k = 1`, and `n.Prime` when
`k ≥ 2`. -/
theorem threeFunction_eq_zero_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    primeCriterionF k n = 0 ↔ if k = 1 then n.Prime ∨ n = 18 else n.Prime := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · rw [ite_eq_left rfl]
    exact threeFunction_eq_zero_iff_of_eq_one hn
  · rw [ite_eq_right hk2.ne']
    exact threeFunction_eq_zero_iff_of_two_le hk2 hn

end MainTheorem

end ArithmeticFunction
