module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bidushi Sharma and Dhiren Kumar Basnet,
   "On Consecutive Non-primitive Elements over Finite Fields", arXiv:2608.27318v1,
   https://arxiv.org/abs/2608.27318v1. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2608_27318.Defs

import Papers.arxiv_2608_27318.CharacterSums
import Papers.arxiv_2608_27318.OrderTwo
import Papers.arxiv_2608_27318.SmallFields

/-!
# Main Theorems on Consecutive Non-primitive Elements over Even-Order Finite Fields

Assembly of the main theorems, case-split lemmas, errata witnesses, and intended-domain
non-vacuity instantiations for Bidushi Sharma and Dhiren Kumar Basnet,
*On Consecutive Non-primitive Elements over Finite Fields*
(`main.tex`).

## Main declarations

- `FiniteField.totientRatio_lt_two_thirds_of_even_gt_two`,
  `FiniteField.exists_isNTLPair_three_iff_ne_sixteen_of_even_gt_two`,
  `FiniteField.totientRatio_lt_two_thirds_and_exists_isNTLPair_three_iff`:
  totient bound $\theta_{2^k} < 2/3$ and $\mathrm{NT}3$-pair characterization ($q \neq 16$)
  for even $k > 2$, together with errata witnesses
  `FiniteField.lemma_two_two_fermat_composite_counterexample`,
  `FiniteField.lemma_two_two_three_not_dvd_two_pow_add_one`, and
  `FiniteField.lemma_two_two_exists_prime_dvd_ne_three`.
- `FiniteField.totientRatio_lt_six_sevenths_of_odd_mul_three`,
  `FiniteField.exists_isNTLPair_seven_of_odd_mul_three`,
  `FiniteField.totientRatio_lt_six_sevenths_and_exists_isNTLPair_seven`:
  totient bound $\theta_{2^k} < 6/7$ and $\mathrm{NT}7$-pair existence for odd multiples
  $k > 3$ of $3$, together with errata witnesses
  `FiniteField.lemma_two_three_nine_m_gt_one_counterexample` and
  `FiniteField.exists_odd_mul_three_ge_one`.
- `FiniteField.exists_isNTLPair_of_odd_not_three_dvd_of_totientRatio_lt`:
  existence of $\mathrm{NT}\ell$ pairs when $k > 1$ is odd, $3 \nmid k$, and $\theta_q < 8/9$.
- `FiniteField.excluded_small_two_pows_summary`:
  summary of excluded small powers $q \in \{2, 4, 8\}$.
- `FiniteField.exists_isNTLPair_of_totientRatio_lt`,
  `FiniteField.exists_isNTLPair_iff_ne_four_eight_sixteen`:
  $\mathrm{NT}\ell$-pair existence and characterization under $\theta_q < 8/9$.
- `FiniteField.exists_isNPPair_of_totientRatio_lt`,
  `FiniteField.exists_isNPPair_iff_ne_four_and_eight`,
  `FiniteField.two_le_card_npPairFinset_of_totientRatio_lt`:
  main NP-pair existence, characterization, and lower bound $\ge 2$ under $\theta_q < 8/9$.
- `FiniteField.galoisField_two_six_witness`,
  `FiniteField.galoisField_two_nine_witness`,
  `FiniteField.galoisField_two_pow_8855_witness`,
  `FiniteField.galoisField_two_four_witness`:
  intended-domain non-vacuity witnesses on `GaloisField 2 k` for $k \in \{6, 9, 8855, 4\}$.

## Source correspondence

- Lemma 2.2 (`\label{L2.2}`, lines 187–267):
  `FiniteField.totientRatio_lt_two_thirds_of_even_gt_two`,
  `FiniteField.exists_isNTLPair_three_iff_ne_sixteen_of_even_gt_two`,
  `FiniteField.totientRatio_lt_two_thirds_and_exists_isNTLPair_three_iff`,
  `FiniteField.lemma_two_two_fermat_composite_counterexample`,
  `FiniteField.lemma_two_two_three_not_dvd_two_pow_add_one`,
  `FiniteField.lemma_two_two_exists_prime_dvd_ne_three`.
- Lemma 2.3 (`\label{L2.3}`, lines 268–362):
  `FiniteField.totientRatio_lt_six_sevenths_of_odd_mul_three`,
  `FiniteField.exists_isNTLPair_seven_of_odd_mul_three`,
  `FiniteField.totientRatio_lt_six_sevenths_and_exists_isNTLPair_seven`,
  `FiniteField.lemma_two_three_nine_m_gt_one_counterexample`,
  `FiniteField.exists_odd_mul_three_ge_one`.
- Theorem 2.4 (`\label{L2.4}`, lines 393–417):
  `FiniteField.exists_isNTLPair_of_odd_not_three_dvd_of_totientRatio_lt`.
- Section 2 Remark (lines 419–421):
  `FiniteField.excluded_small_two_pows_summary`.
- Theorem 1.2 (`\label{T1.2}`, lines 99–101):
  `FiniteField.exists_isNTLPair_of_totientRatio_lt`,
  `FiniteField.exists_isNTLPair_iff_ne_four_eight_sixteen`.
- Theorem 1.1 (`\label{1.1}`, lines 83–89):
  `FiniteField.exists_isNPPair_of_totientRatio_lt`,
  `FiniteField.exists_isNPPair_iff_ne_four_and_eight`,
  `FiniteField.two_le_card_npPairFinset_of_totientRatio_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2608_27318.FiniteField

/-! ### 1. Even exponents `2 < k` ($\ell = 3$) -/

section EvenExpGtTwo

/-- If `2 < k` and `k` is even, then `totientRatio (2 ^ k) < 2 / 3`. -/
theorem totientRatio_lt_two_thirds_of_even_gt_two {k : ℕ} (hk2 : 2 < k) (hkeven : Even k) :
    totientRatio (2 ^ k) < 2 / 3 := by
  have hk1 : 1 ≤ k := by omega
  have hleast := (isLeast_prime_dvd_two_pow_sub_one_three_iff hk1).mpr hkeven
  have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  have h8 : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
  have hsub_ne : 2 ^ k - 1 ≠ 0 := by omega
  have hmem : ({3} : Finset ℕ) ⊆ (2 ^ k - 1).primeFactors := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact Nat.mem_primeFactors.mpr ⟨hleast.1.1, hleast.1.2, hsub_ne⟩
  have hle := totientRatio_le_prod_of_subset h2k hmem
  rw [Finset.prod_singleton] at hle
  have hpp : IsPrimePow (2 ^ k) :=
    (isPrimePow_nat_iff (2 ^ k)).mpr ⟨2, k, Nat.prime_two, hk1, rfl⟩
  have hne : totientRatio (2 ^ k) ≠ 2 / 3 := by
    rw [ne_eq, totientRatio_eq_two_thirds_iff hpp]
    omega
  have hle' : totientRatio (2 ^ k) ≤ 2 / 3 := by
    have heq : (1 - (3 : ℚ)⁻¹) = 2 / 3 := by norm_num
    linarith
  exact lt_of_le_of_ne hle' hne

/-- For a finite field `F` of cardinality `2 ^ k` with `2 < k` and `k` even, `F` contains an
`NT3` pair if and only if `Fintype.card F ≠ 16`. -/
theorem exists_isNTLPair_three_iff_ne_sixteen_of_even_gt_two {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hcard : Fintype.card F = 2 ^ k) (hk2 : 2 < k) (hkeven : Even k) :
    (∃ a b : F, IsNTLPair F 3 a b) ↔ Fintype.card F ≠ 16 := by
  constructor
  · intro hex h16
    exact no_isNTLPair_three_of_card_sixteen h16 hex
  · intro hne16
    obtain ⟨m, rfl⟩ := hkeven
    have hm2 : 2 ≤ m := by omega
    have hm_ne2 : m ≠ 2 := by
      intro hm2'
      subst hm2'
      norm_num at hcard
      exact hne16 hcard
    have hm_cases : m = 3 ∨ m = 4 ∨ 5 ≤ m := by omega
    rcases hm_cases with rfl | rfl | hm5
    · exact exists_isNTLPair_three_of_card_sixtyFour (by rw [hcard]; norm_num)
    · exact exists_isNTLPair_three_of_card_twoHundredFiftySix (by rw [hcard]; norm_num)
    · have h10 : 10 ≤ m + m := by omega
      have hgt : 729 < Fintype.card F := by
        have h1024 : 1024 ≤ 2 ^ (m + m) := by
          calc 1024 = 2 ^ 10 := by norm_num
            _ ≤ 2 ^ (m + m) := Nat.pow_le_pow_right (by decide) h10
        omega
      have hev : Even (Fintype.card F) :=
        even_card_iff_exists_two_pow.mpr ⟨m + m, by omega, hcard⟩
      have hdvd : 3 ∣ Fintype.card F - 1 := by
        rw [hcard]
        exact (three_dvd_two_pow_sub_one_iff (m + m)).mpr ⟨m, rfl⟩
      exact exists_isNTLPair_three_of_card_gt hev hdvd hgt

/-- For a finite field `F` of cardinality `2 ^ k` with `2 < k` and `k` even,
`totientRatio (Fintype.card F) < 2 / 3` and `F` contains an `NT3` pair if and only if
`Fintype.card F ≠ 16`. -/
theorem totientRatio_lt_two_thirds_and_exists_isNTLPair_three_iff {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hcard : Fintype.card F = 2 ^ k) (hk2 : 2 < k) (hkeven : Even k) :
    totientRatio (Fintype.card F) < 2 / 3 ∧
      ((∃ a b : F, IsNTLPair F 3 a b) ↔ Fintype.card F ≠ 16) :=
  ⟨hcard ▸ totientRatio_lt_two_thirds_of_even_gt_two hk2 hkeven,
    exists_isNTLPair_three_iff_ne_sixteen_of_even_gt_two hcard hk2 hkeven⟩

/-- Composite counterexample at `m = 6`: `2 ^ 6 + 1 = 65 = 5 * 13` is greater than `3` with `6`
even and `1 < 6`, yet `2 ^ 6 + 1` is not prime. -/
theorem lemma_two_two_fermat_composite_counterexample :
    Even 6 ∧ 1 < 6 ∧ 3 < 2 ^ 6 + 1 ∧ ¬ Nat.Prime (2 ^ 6 + 1) := by
  refine ⟨⟨3, by decide⟩, by decide, by decide, ?_⟩
  decide

/-- For every even natural number `m`, `3` does not divide `2 ^ m + 1`. -/
theorem lemma_two_two_three_not_dvd_two_pow_add_one {m : ℕ} (hm : Even m) :
    ¬ 3 ∣ 2 ^ m + 1 := by
  have h3 : 3 ∣ 2 ^ m - 1 := (three_dvd_two_pow_sub_one_iff m).mpr hm
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  intro hdvd
  have h2 : 3 ∣ (2 ^ m + 1) - (2 ^ m - 1) := Nat.dvd_sub hdvd h3
  have heq : (2 ^ m + 1) - (2 ^ m - 1) = 2 := by omega
  rw [heq] at h2
  omega

/-- Whenever `m` is even and `1 < m`, `2 ^ (2 * m) - 1` has a prime divisor distinct from `3`. -/
theorem lemma_two_two_exists_prime_dvd_ne_three {m : ℕ} (hm : Even m) (hm1 : 1 < m) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ p ∣ 2 ^ (2 * m) - 1 := by
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm1
  have hne1 : 2 ^ m + 1 ≠ 1 := by omega
  let p := (2 ^ m + 1).minFac
  have hp : p.Prime := Nat.minFac_prime hne1
  have hpdvd : p ∣ 2 ^ m + 1 := Nat.minFac_dvd (2 ^ m + 1)
  have hp3 : p ≠ 3 := fun h3 ↦
    lemma_two_two_three_not_dvd_two_pow_add_one hm (h3 ▸ hpdvd)
  have hfac : 2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
    zify [Nat.one_le_pow (2 * m) 2 (by decide), Nat.one_le_pow m 2 (by decide)]
    ring
  refine ⟨p, hp, hp3, ?_⟩
  rw [hfac]
  exact dvd_mul_of_dvd_right hpdvd _

end EvenExpGtTwo

/-! ### 2. Odd multiples `3 < k` of `3` ($\ell = 7$) -/

section OddMulThree

/-- If `3 < k`, `k` is odd, and `3 ∣ k`, then `totientRatio (2 ^ k) < 6 / 7`. -/
theorem totientRatio_lt_six_sevenths_of_odd_mul_three {k : ℕ} (hk3 : 3 < k) (hkodd : Odd k)
    (hk_dvd : 3 ∣ k) : totientRatio (2 ^ k) < 6 / 7 := by
  have hk1 : 1 ≤ k := by omega
  have hleast := (isLeast_prime_dvd_two_pow_sub_one_seven_iff hkodd).mpr hk_dvd
  have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  have h16 : 16 ≤ 2 ^ k := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk3
  have hsub_ne : 2 ^ k - 1 ≠ 0 := by omega
  have hmem : ({7} : Finset ℕ) ⊆ (2 ^ k - 1).primeFactors := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    exact Nat.mem_primeFactors.mpr ⟨hleast.1.1, hleast.1.2, hsub_ne⟩
  have hle := totientRatio_le_prod_of_subset h2k hmem
  rw [Finset.prod_singleton] at hle
  have hpp : IsPrimePow (2 ^ k) :=
    (isPrimePow_nat_iff (2 ^ k)).mpr ⟨2, k, Nat.prime_two, hk1, rfl⟩
  have hne : totientRatio (2 ^ k) ≠ 6 / 7 := by
    rw [ne_eq, totientRatio_eq_six_sevenths_iff hpp]
    omega
  have hle' : totientRatio (2 ^ k) ≤ 6 / 7 := by
    have heq : (1 - (7 : ℚ)⁻¹) = 6 / 7 := by norm_num
    linarith
  exact lt_of_le_of_ne hle' hne

/-- For a finite field `F` of cardinality `2 ^ k` where `3 < k` is an odd multiple of `3`, `F`
contains an `NT7` pair. -/
theorem exists_isNTLPair_seven_of_odd_mul_three {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hcard : Fintype.card F = 2 ^ k) (hk3 : 3 < k) (hkodd : Odd k) (hk_dvd : 3 ∣ k) :
    ∃ a b : F, IsNTLPair F 7 a b := by
  obtain ⟨t, rfl⟩ := hk_dvd
  have ht_odd : Odd t := by
    by_contra hnot
    have hte : Even t := Nat.not_odd_iff_even.mp hnot
    exact (Nat.not_even_iff_odd.mpr hkodd) (hte.mul_left 3)
  obtain ⟨m, hm⟩ := ht_odd
  have hm1 : 1 ≤ m := by omega
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hcard512 : Fintype.card F = 512 := by
      rw [hcard, hm]
      norm_num
    exact exists_isNTLPair_seven_of_card_fiveHundredTwelve hcard512
  · have h15 : 15 ≤ 3 * t := by omega
    have hgt : 21609 < Fintype.card F := by
      have h32768 : 32768 ≤ 2 ^ (3 * t) := by
        calc 32768 = 2 ^ 15 := by norm_num
          _ ≤ 2 ^ (3 * t) := Nat.pow_le_pow_right (by decide) h15
      omega
    have hev : Even (Fintype.card F) :=
      even_card_iff_exists_two_pow.mpr ⟨3 * t, by omega, hcard⟩
    have hdvd : 7 ∣ Fintype.card F - 1 := by
      rw [hcard]
      exact (seven_dvd_two_pow_sub_one_iff (3 * t)).mpr ⟨t, rfl⟩
    exact exists_isNTLPair_seven_of_card_gt hev hdvd hgt

/-- For a finite field `F` of cardinality `2 ^ k` where `3 < k` is an odd multiple of `3`,
`totientRatio (Fintype.card F) < 6 / 7` and `F` contains an `NT7` pair. -/
theorem totientRatio_lt_six_sevenths_and_exists_isNTLPair_seven {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hcard : Fintype.card F = 2 ^ k) (hk3 : 3 < k) (hkodd : Odd k) (hk_dvd : 3 ∣ k) :
    totientRatio (Fintype.card F) < 6 / 7 ∧ ∃ a b : F, IsNTLPair F 7 a b :=
  ⟨hcard ▸ totientRatio_lt_six_sevenths_of_odd_mul_three hk3 hkodd hk_dvd,
    exists_isNTLPair_seven_of_odd_mul_three hcard hk3 hkodd hk_dvd⟩

/-- Counterexample showing that `k = 9` satisfies `3 < 9`, `Odd 9`, and `3 ∣ 9`, yet cannot be
written as `3 * (2 * m + 1)` with `1 < m`. -/
theorem lemma_two_three_nine_m_gt_one_counterexample :
    3 < 9 ∧ Odd 9 ∧ 3 ∣ 9 ∧ ¬ ∃ m : ℕ, 1 < m ∧ 9 = 3 * (2 * m + 1) :=
  ⟨by decide, ⟨4, by decide⟩, by decide, fun ⟨_, _, hm9⟩ ↦ by omega⟩

/-- Sharp parameterization of odd multiples `3 < k` of `3`: `k = 3 * (2 * m + 1)` for some
`1 ≤ m`. -/
theorem exists_odd_mul_three_ge_one {k : ℕ} (hk3 : 3 < k) (hkodd : Odd k) (hk_dvd : 3 ∣ k) :
    ∃ m : ℕ, 1 ≤ m ∧ k = 3 * (2 * m + 1) := by
  obtain ⟨t, rfl⟩ := hk_dvd
  have ht_odd : Odd t := by
    by_contra hnot
    have hte : Even t := Nat.not_odd_iff_even.mp hnot
    exact (Nat.not_even_iff_odd.mpr hkodd) (hte.mul_left 3)
  obtain ⟨m, rfl⟩ := ht_odd
  exact ⟨m, by omega, rfl⟩

end OddMulThree

/-! ### 3. Odd exponents `1 < k` with `¬ 3 ∣ k` and small excluded powers -/

section OddNotThreeDvdAndExcluded

/-- If `F` has cardinality `2 ^ k` with `1 < k` odd and `¬ 3 ∣ k`, `ℓ` is the least prime divisor
of `Fintype.card F - 1`, and `totientRatio (Fintype.card F) < 8 / 9`, then `F` contains an
`NTℓ` pair. -/
theorem exists_isNTLPair_of_odd_not_three_dvd_of_totientRatio_lt {F : Type*} [Field F] [Fintype F]
    {k ℓ : ℕ} (hcard : Fintype.card F = 2 ^ k) (hk1 : 1 < k) (hkodd : Odd k) (hk3 : ¬ 3 ∣ k)
    (hleast : IsLeast {p : ℕ | p.Prime ∧ p ∣ Fintype.card F - 1} ℓ)
    (htheta : totientRatio (Fintype.card F) < 8 / 9) : ∃ a b : F, IsNTLPair F ℓ a b := by
  have hleast' : IsLeast {p : ℕ | p.Prime ∧ p ∣ 2 ^ k - 1} ℓ := by rwa [← hcard]
  have htheta' : totientRatio (2 ^ k) < 8 / 9 := by rwa [← hcard]
  have h9 := nine_mul_pow_four_lt_two_pow_of_totientRatio_lt hk1 hkodd hk3 hleast' htheta'
  have hbound : 9 * ℓ ^ 4 < Fintype.card F := hcard ▸ h9
  have hev : Even (Fintype.card F) := even_card_iff_exists_two_pow.mpr ⟨k, by omega, hcard⟩
  exact exists_isNTLPair_of_gt_nine_mul_pow_four hev hleast.1.1 hleast.1.2 hbound

/-- Summary of the excluded small prime-of-two finite fields of orders `2`, `4`, and `8`: their
exact totient ratios (`1`, `2 / 3`, `6 / 7`) and the absence of `NTℓ` pairs (`∀ ℓ` at `q = 2`,
`ℓ = 3` at `q = 4`, `ℓ = 7` at `q = 8`). -/
theorem excluded_small_two_pows_summary {F : Type*} [Field F] [Fintype F] :
    (Fintype.card F = 2 →
      totientRatio (Fintype.card F) = 1 ∧ ∀ ℓ : ℕ, ¬ ∃ a b : F, IsNTLPair F ℓ a b) ∧
    (Fintype.card F = 4 →
      totientRatio (Fintype.card F) = 2 / 3 ∧ ¬ ∃ a b : F, IsNTLPair F 3 a b) ∧
    (Fintype.card F = 8 →
      totientRatio (Fintype.card F) = 6 / 7 ∧ ¬ ∃ a b : F, IsNTLPair F 7 a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h2
    classical
    refine ⟨by rw [h2, totientRatio_two], ?_⟩
    rintro ℓ ⟨a, b, hab⟩
    obtain ⟨_, ha, _⟩ := (isNTLPair_iff ℓ a b).mp hab
    obtain ⟨ha0, ha1, _⟩ := (isNontrivialPow_iff ℓ a).mp ha
    have hsub : ({0, 1} : Finset F) ⊆ Finset.univ := Finset.subset_univ _
    have hcard_pair : ({0, 1} : Finset F).card = (Finset.univ : Finset F).card := by
      rw [Finset.card_pair zero_ne_one, Finset.card_univ, h2]
    have huniv : ({0, 1} : Finset F) = Finset.univ :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have ha_mem : a ∈ ({0, 1} : Finset F) := huniv ▸ Finset.mem_univ a
    rw [Finset.mem_insert, Finset.mem_singleton] at ha_mem
    rcases ha_mem with rfl | rfl
    · exact ha0 rfl
    · exact ha1 rfl
  · intro h4
    exact ⟨by rw [h4, totientRatio_four], no_isNTLPair_three_of_card_four h4⟩
  · intro h8
    exact ⟨by rw [h8, totientRatio_eight], no_isNTLPair_seven_of_card_eight h8⟩

end OddNotThreeDvdAndExcluded

/-! ### 4. Main theorems on `NTℓ` and NP pairs -/

section MainResults

/-- If `F` has even cardinality, `ℓ` is the least prime divisor of `Fintype.card F - 1`,
`totientRatio (Fintype.card F) < 8 / 9`, and `Fintype.card F ∉ {4, 8, 16}`, then `F` contains an
`NTℓ` pair. -/
theorem exists_isNTLPair_of_totientRatio_lt {F : Type*} [Field F] [Fintype F]
    (hq : Even (Fintype.card F)) {ℓ : ℕ}
    (hleast : IsLeast {p : ℕ | p.Prime ∧ p ∣ Fintype.card F - 1} ℓ)
    (htheta : totientRatio (Fintype.card F) < 8 / 9) (hq4 : Fintype.card F ≠ 4)
    (hq8 : Fintype.card F ≠ 8) (hq16 : Fintype.card F ≠ 16) :
    ∃ a b : F, IsNTLPair F ℓ a b := by
  obtain ⟨k, hk1, hcard⟩ := even_card_iff_exists_two_pow.mp hq
  have hk_gt1 : 1 < k := by
    by_contra hle
    have hk_eq1 : k = 1 := by omega
    rw [hk_eq1, pow_one] at hcard
    rw [hcard, totientRatio_two] at htheta
    norm_num at htheta
  have hleast_pow : IsLeast {p : ℕ | p.Prime ∧ p ∣ 2 ^ k - 1} ℓ := by rwa [← hcard]
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · have hk2 : 2 < k := by
      by_contra hle
      have hk_eq2 : k = 2 := by
        obtain ⟨m, rfl⟩ := hk_even
        omega
      rw [hk_eq2] at hcard
      norm_num at hcard
      exact hq4 hcard
    have hleast3 := (isLeast_prime_dvd_two_pow_sub_one_three_iff hk1).mpr hk_even
    rw [hleast_pow.unique hleast3]
    exact (exists_isNTLPair_three_iff_ne_sixteen_of_even_gt_two hcard hk2 hk_even).mpr hq16
  · by_cases hk3 : 3 ∣ k
    · have hk3_gt : 3 < k := by
        by_contra hle
        have hk_eq3 : k = 3 := by
          obtain ⟨m, rfl⟩ := hk3
          omega
        rw [hk_eq3] at hcard
        norm_num at hcard
        exact hq8 hcard
      have hleast7 := (isLeast_prime_dvd_two_pow_sub_one_seven_iff hk_odd).mpr hk3
      rw [hleast_pow.unique hleast7]
      exact exists_isNTLPair_seven_of_odd_mul_three hcard hk3_gt hk_odd hk3
    · exact exists_isNTLPair_of_odd_not_three_dvd_of_totientRatio_lt hcard hk_gt1 hk_odd hk3
        hleast htheta

/-- Under `Even (Fintype.card F)` and `totientRatio (Fintype.card F) < 8 / 9` with `ℓ` the least
prime divisor of `Fintype.card F - 1`, `F` contains an `NTℓ` pair if and only if
`Fintype.card F ∉ {4, 8, 16}`. -/
theorem exists_isNTLPair_iff_ne_four_eight_sixteen {F : Type*} [Field F] [Fintype F]
    (hq : Even (Fintype.card F)) {ℓ : ℕ}
    (hleast : IsLeast {p : ℕ | p.Prime ∧ p ∣ Fintype.card F - 1} ℓ)
    (htheta : totientRatio (Fintype.card F) < 8 / 9) :
    (∃ a b : F, IsNTLPair F ℓ a b) ↔
      Fintype.card F ≠ 4 ∧ Fintype.card F ≠ 8 ∧ Fintype.card F ≠ 16 := by
  constructor
  · intro hex
    refine ⟨?_, ?_, ?_⟩
    · intro h4
      have hleast' : IsLeast {p : ℕ | p.Prime ∧ p ∣ 2 ^ 2 - 1} ℓ := by
        rwa [show 2 ^ 2 = 4 by norm_num, ← h4]
      have hleast3 := (isLeast_prime_dvd_two_pow_sub_one_three_iff (k := 2) (by decide)).mpr
        ⟨1, rfl⟩
      rw [hleast'.unique hleast3] at hex
      exact no_isNTLPair_three_of_card_four h4 hex
    · intro h8
      have hleast' : IsLeast {p : ℕ | p.Prime ∧ p ∣ 2 ^ 3 - 1} ℓ := by
        rwa [show 2 ^ 3 = 8 by norm_num, ← h8]
      have hleast7 := (isLeast_prime_dvd_two_pow_sub_one_seven_iff (k := 3) ⟨1, rfl⟩).mpr dvd_rfl
      rw [hleast'.unique hleast7] at hex
      exact no_isNTLPair_seven_of_card_eight h8 hex
    · intro h16
      have hleast' : IsLeast {p : ℕ | p.Prime ∧ p ∣ 2 ^ 4 - 1} ℓ := by
        rwa [show 2 ^ 4 = 16 by norm_num, ← h16]
      have hleast3 := (isLeast_prime_dvd_two_pow_sub_one_three_iff (k := 4) (by decide)).mpr
        ⟨2, rfl⟩
      rw [hleast'.unique hleast3] at hex
      exact no_isNTLPair_three_of_card_sixteen h16 hex
  · rintro ⟨hq4, hq8, hq16⟩
    exact exists_isNTLPair_of_totientRatio_lt hq hleast htheta hq4 hq8 hq16

/-- If `F` has even cardinality, `totientRatio (Fintype.card F) < 8 / 9`, and
`Fintype.card F ∉ {4, 8}`, then `F` contains an NP pair. -/
theorem exists_isNPPair_of_totientRatio_lt {F : Type*} [Field F] [Fintype F]
    (hq : Even (Fintype.card F)) (htheta : totientRatio (Fintype.card F) < 8 / 9)
    (hq4 : Fintype.card F ≠ 4) (hq8 : Fintype.card F ≠ 8) : ∃ a b : F, IsNPPair a b := by
  by_cases hq16 : Fintype.card F = 16
  · exact exists_isNPPair_of_card_sixteen hq16
  · have hne2 : Fintype.card F ≠ 2 := by
      intro h2
      rw [h2, totientRatio_two] at htheta
      norm_num at htheta
    have hgt1 : 1 < Fintype.card F := Fintype.one_lt_card
    have hsub_ne1 : Fintype.card F - 1 ≠ 1 := by omega
    let ℓ := (Fintype.card F - 1).minFac
    have hleast : IsLeast {p : ℕ | p.Prime ∧ p ∣ Fintype.card F - 1} ℓ := by
      refine ⟨⟨Nat.minFac_prime hsub_ne1, Nat.minFac_dvd _⟩, fun p ⟨hp, hdvd⟩ ↦ ?_⟩
      exact Nat.minFac_le_of_dvd hp.two_le hdvd
    obtain ⟨a, b, hab⟩ := exists_isNTLPair_of_totientRatio_lt hq hleast htheta hq4 hq8 hq16
    exact ⟨a, b, isNTLPair_imp_isNPPair hleast.1.1 hleast.1.2 hab⟩

/-- Under `Even (Fintype.card F)` and `totientRatio (Fintype.card F) < 8 / 9`, `F` contains an
NP pair if and only if `Fintype.card F ≠ 4 ∧ Fintype.card F ≠ 8`. -/
theorem exists_isNPPair_iff_ne_four_and_eight {F : Type*} [Field F] [Fintype F]
    (hq : Even (Fintype.card F)) (htheta : totientRatio (Fintype.card F) < 8 / 9) :
    (∃ a b : F, IsNPPair a b) ↔ Fintype.card F ≠ 4 ∧ Fintype.card F ≠ 8 :=
  ⟨fun hex ↦ ⟨fun h4 ↦ no_isNPPair_of_card_four h4 hex,
      fun h8 ↦ no_isNPPair_of_card_eight h8 hex⟩,
    fun ⟨hq4, hq8⟩ ↦ exists_isNPPair_of_totientRatio_lt hq htheta hq4 hq8⟩

/-- Under `Even (Fintype.card F)`, `totientRatio (Fintype.card F) < 8 / 9`, and
`Fintype.card F ∉ {4, 8}`, `F` contains at least two distinct NP pairs. -/
theorem two_le_card_npPairFinset_of_totientRatio_lt {F : Type*} [Field F] [Fintype F]
    (hq : Even (Fintype.card F)) (htheta : totientRatio (Fintype.card F) < 8 / 9)
    (hq4 : Fintype.card F ≠ 4) (hq8 : Fintype.card F ≠ 8) :
    2 ≤ (npPairFinset F).card :=
  two_le_card_npPairFinset_of_nonempty hq
    (npPairFinset_nonempty_iff.mpr (exists_isNPPair_of_totientRatio_lt hq htheta hq4 hq8))

end MainResults

/-! ### 5. Intended-domain non-vacuity witnesses -/

section NonvacuityWitnesses

/-- Non-vacuity witness on `GaloisField 2 6` (`q = 64`), instantiating the even-exponent (`ℓ = 3`)
and main existence theorems. -/
theorem galoisField_two_six_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F := GaloisField 2 6
    let _ : Fintype F := Fintype.ofFinite F
    Fintype.card F = 64 ∧ Even (Fintype.card F) ∧
      IsLeast {p : ℕ | p.Prime ∧ p ∣ Fintype.card F - 1} 3 ∧
      totientRatio (Fintype.card F) < 2 / 3 ∧
      totientRatio (Fintype.card F) < 8 / 9 ∧
      (∃ a b : F, IsNTLPair F 3 a b) ∧
      (∃ a b : F, IsNPPair a b) ∧
      2 ≤ (npPairFinset F).card := by
  intro _ F _
  have hcard : Fintype.card F = 64 := by
    have h := GaloisField.card 2 6 (by decide)
    rw [Nat.card_eq_fintype_card] at h
    norm_num at h
    exact h
  have hcard_pow : Fintype.card F = 2 ^ 6 := by rw [hcard]; norm_num
  have hev : Even (Fintype.card F) := even_card_iff_exists_two_pow.mpr ⟨6, by decide, hcard_pow⟩
  have hleast : IsLeast {p : ℕ | p.Prime ∧ p ∣ Fintype.card F - 1} 3 := by
    rw [hcard_pow]
    exact (isLeast_prime_dvd_two_pow_sub_one_three_iff (k := 6) (by decide)).mpr ⟨3, rfl⟩
  have htheta23 : totientRatio (Fintype.card F) < 2 / 3 := by
    rw [hcard_pow]
    exact totientRatio_lt_two_thirds_of_even_gt_two (by decide) ⟨3, rfl⟩
  have htheta89 : totientRatio (Fintype.card F) < 8 / 9 := by linarith
  have hntl := exists_isNTLPair_of_totientRatio_lt hev hleast htheta89 (by omega) (by omega)
    (by omega)
  have hnp := exists_isNPPair_of_totientRatio_lt hev htheta89 (by omega) (by omega)
  have hcard_np := two_le_card_npPairFinset_of_totientRatio_lt hev htheta89 (by omega) (by omega)
  exact ⟨hcard, hev, hleast, htheta23, htheta89, hntl, hnp, hcard_np⟩

/-- Non-vacuity witness on `GaloisField 2 9` (`q = 512`), instantiating the odd-multiple-of-`3`
(`ℓ = 7`) and main existence theorems. -/
theorem galoisField_two_nine_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F := GaloisField 2 9
    let _ : Fintype F := Fintype.ofFinite F
    Fintype.card F = 512 ∧ Even (Fintype.card F) ∧
      IsLeast {p : ℕ | p.Prime ∧ p ∣ Fintype.card F - 1} 7 ∧
      totientRatio (Fintype.card F) < 6 / 7 ∧
      totientRatio (Fintype.card F) < 8 / 9 ∧
      (∃ a b : F, IsNTLPair F 7 a b) ∧
      (∃ a b : F, IsNPPair a b) ∧
      2 ≤ (npPairFinset F).card := by
  intro _ F _
  have hcard : Fintype.card F = 512 := by
    have h := GaloisField.card 2 9 (by decide)
    rw [Nat.card_eq_fintype_card] at h
    norm_num at h
    exact h
  have hcard_pow : Fintype.card F = 2 ^ 9 := by rw [hcard]; norm_num
  have hev : Even (Fintype.card F) := even_card_iff_exists_two_pow.mpr ⟨9, by decide, hcard_pow⟩
  have hleast : IsLeast {p : ℕ | p.Prime ∧ p ∣ Fintype.card F - 1} 7 := by
    rw [hcard_pow]
    exact (isLeast_prime_dvd_two_pow_sub_one_seven_iff (k := 9) ⟨4, by decide⟩).mpr (by decide)
  have htheta67 : totientRatio (Fintype.card F) < 6 / 7 := by
    rw [hcard_pow]
    exact totientRatio_lt_six_sevenths_of_odd_mul_three (by decide) ⟨4, by decide⟩ (by decide)
  have htheta89 : totientRatio (Fintype.card F) < 8 / 9 := by linarith
  have hntl := exists_isNTLPair_of_totientRatio_lt hev hleast htheta89 (by omega) (by omega)
    (by omega)
  have hnp := exists_isNPPair_of_totientRatio_lt hev htheta89 (by omega) (by omega)
  have hcard_np := two_le_card_npPairFinset_of_totientRatio_lt hev htheta89 (by omega) (by omega)
  exact ⟨hcard, hev, hleast, htheta67, htheta89, hntl, hnp, hcard_np⟩

/-- Non-vacuity witness on `GaloisField 2 8855` (`q = 2 ^ 8855`), instantiating the
odd-not-divisible-by-`3` case (`ℓ = 23`, `k = 5 * 7 * 11 * 23`) and main existence theorems
without expanding `2 ^ 8855`. -/
theorem galoisField_two_pow_8855_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F := GaloisField 2 8855
    let _ : Fintype F := Fintype.ofFinite F
    Fintype.card F = 2 ^ 8855 ∧ Even (Fintype.card F) ∧
      IsLeast {p : ℕ | p.Prime ∧ p ∣ Fintype.card F - 1} 23 ∧
      totientRatio (Fintype.card F) < 8 / 9 ∧
      (∃ a b : F, IsNTLPair F 23 a b) ∧
      (∃ a b : F, IsNPPair a b) ∧
      2 ≤ (npPairFinset F).card := by
  intro _ F _
  have hcard : Fintype.card F = 2 ^ 8855 := by
    have h := GaloisField.card 2 8855 (by decide)
    rwa [Nat.card_eq_fintype_card] at h
  obtain ⟨⟨hk1, hkodd, hk3⟩, _, hleast_pow, htheta_pow⟩ := two_pow_8855_nonvacuity_props
  have hev : Even (Fintype.card F) := even_card_iff_exists_two_pow.mpr ⟨8855, by decide, hcard⟩
  have hleast : IsLeast {p : ℕ | p.Prime ∧ p ∣ Fintype.card F - 1} 23 := by rwa [hcard]
  have htheta : totientRatio (Fintype.card F) < 8 / 9 := by rwa [hcard]
  have h16_lt : 16 < Fintype.card F := by
    have hpow : ∀ n : ℕ, 4 < n → 16 < 2 ^ n := fun n hn ↦ by
      have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [h16]
      exact Nat.pow_lt_pow_right (by decide) hn
    exact hcard ▸ hpow 8855 (by decide)
  have hntl := exists_isNTLPair_of_odd_not_three_dvd_of_totientRatio_lt hcard hk1 hkodd hk3
    hleast htheta
  have hnp := exists_isNPPair_of_totientRatio_lt hev htheta (by omega) (by omega)
  have hcard_np := two_le_card_npPairFinset_of_totientRatio_lt hev htheta (by omega) (by omega)
  exact ⟨hcard, hev, hleast, htheta, hntl, hnp, hcard_np⟩

/-- Non-vacuity witness on `GaloisField 2 4` (`q = 16`), exhibiting the threshold case where
`totientRatio 16 = 8 / 15 < 8 / 9` and `NT3` pairs do not exist, yet `NP` pairs exist with
exact count `2`. -/
theorem galoisField_two_four_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F := GaloisField 2 4
    let _ : Fintype F := Fintype.ofFinite F
    Fintype.card F = 16 ∧ Even (Fintype.card F) ∧
      IsLeast {p : ℕ | p.Prime ∧ p ∣ Fintype.card F - 1} 3 ∧
      totientRatio (Fintype.card F) = 8 / 15 ∧
      totientRatio (Fintype.card F) < 8 / 9 ∧
      (¬ ∃ a b : F, IsNTLPair F 3 a b) ∧
      (∃ a b : F, IsNPPair a b) ∧
      (npPairFinset F).card = 2 := by
  intro _ F _
  have hcard : Fintype.card F = 16 := by
    have h := GaloisField.card 2 4 (by decide)
    rw [Nat.card_eq_fintype_card] at h
    norm_num at h
    exact h
  have hcard_pow : Fintype.card F = 2 ^ 4 := by rw [hcard]; norm_num
  have hev : Even (Fintype.card F) := even_card_iff_exists_two_pow.mpr ⟨4, by decide, hcard_pow⟩
  have hleast : IsLeast {p : ℕ | p.Prime ∧ p ∣ Fintype.card F - 1} 3 := by
    rw [hcard_pow]
    exact (isLeast_prime_dvd_two_pow_sub_one_three_iff (k := 4) (by decide)).mpr ⟨2, rfl⟩
  have htheta_eq : totientRatio (Fintype.card F) = 8 / 15 := by
    rw [hcard, totientRatio_sixteen]
  have htheta89 : totientRatio (Fintype.card F) < 8 / 9 := by
    rw [htheta_eq]
    norm_num
  have hno_ntl := no_isNTLPair_three_of_card_sixteen hcard
  have hnp := exists_isNPPair_of_totientRatio_lt hev htheta89 (by omega) (by omega)
  have hcard_np := card_npPairFinset_of_card_sixteen hcard
  exact ⟨hcard, hev, hleast, htheta_eq, htheta89, hno_ntl, hnp, hcard_np⟩

end NonvacuityWitnesses

end Papers.arxiv_2608_27318.FiniteField
