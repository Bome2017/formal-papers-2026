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

/-!
# Multiplicative Orders of Two Modulo Odd Primes and Totient Bounds

Arithmetic criteria for prime divisibility of $2^k - 1$, least prime divisor
characterizations, multiplicative orders $\mathrm{ord}_p(2)$ for primes $p \le 100$ with
$p \ne 3, 7$, prime-factor cardinality and totient ratio bounds for odd $k > 1$ with
$3 \nmid k$, and a non-vacuity witness at $k = 8855$ for Bidushi Sharma and Dhiren Kumar
Basnet, *On Consecutive Non-primitive Elements over Finite Fields*
(`main.tex`).

## Main declarations

- `FiniteField.prime_dvd_two_pow_sub_one_iff_orderOf_dvd`,
  `FiniteField.not_two_dvd_two_pow_sub_one`, `FiniteField.three_dvd_two_pow_sub_one_iff`,
  `FiniteField.not_five_dvd_two_pow_sub_one_of_odd`, `FiniteField.seven_dvd_two_pow_sub_one_iff`:
  characterizations of prime divisibility of $2^k - 1$.
- `FiniteField.isLeast_prime_dvd_two_pow_sub_one_three_iff`,
  `FiniteField.isLeast_prime_dvd_two_pow_sub_one_seven_iff`:
  least prime divisor characterizations at $3$ and $7$.
- `FiniteField.orderOf_two_zmod_table`,
  `FiniteField.mem_possible_prime_divisors_le_100_of_odd_not_three_dvd`,
  `FiniteField.twenty_three_le_of_least_prime_dvd_two_pow_sub_one`:
  the table of $\mathrm{ord}_p(2)$ for all $22$ odd primes $p \le 100$ with $p \ne 3, 7$,
  and the resulting $\ge 23$ lower bound on the least prime divisor when $k > 1$ is odd
  and $3 \nmid k$.
- `FiniteField.prod_totient_ge_of_card_primeFactors_le_four`,
  `FiniteField.five_le_card_primeFactors_of_totientRatio_lt`,
  `FiniteField.nine_mul_pow_four_lt_two_pow_of_totientRatio_lt`:
  Euler product lower bound for at most four prime factors and the bound $9 \ell^4 < 2^k$
  when $\theta_{2^k} < 8 / 9$.
- `FiniteField.two_pow_8855_nonvacuity_props`: non-vacuity arithmetic properties for
  $k = 8855 = 5 \cdot 7 \cdot 11 \cdot 23$.

## Source correspondence

- Section 2 Remark (lines 179–185): `FiniteField.not_two_dvd_two_pow_sub_one`,
  `FiniteField.three_dvd_two_pow_sub_one_iff`,
  `FiniteField.not_five_dvd_two_pow_sub_one_of_odd`, `FiniteField.seven_dvd_two_pow_sub_one_iff`,
  `FiniteField.isLeast_prime_dvd_two_pow_sub_one_three_iff`,
  `FiniteField.isLeast_prime_dvd_two_pow_sub_one_seven_iff`.
- Section 2 Remark and Table 3 (`\label{tab:ord2}`, lines 363–392):
  `FiniteField.prime_dvd_two_pow_sub_one_iff_orderOf_dvd`,
  `FiniteField.orderOf_two_zmod_table`,
  `FiniteField.mem_possible_prime_divisors_le_100_of_odd_not_three_dvd`,
  `FiniteField.twenty_three_le_of_least_prime_dvd_two_pow_sub_one`.
- Theorem 2.4 (`\label{L2.4}`, lines 393–417):
  `FiniteField.prod_totient_ge_of_card_primeFactors_le_four`,
  `FiniteField.five_le_card_primeFactors_of_totientRatio_lt`,
  `FiniteField.nine_mul_pow_four_lt_two_pow_of_totientRatio_lt`, and
  `FiniteField.two_pow_8855_nonvacuity_props`.
-/

@[expose] public section

namespace Papers.arxiv_2608_27318.FiniteField

/-! ### 1. Divisibility of $2^k - 1$ by odd primes -/

section PrimeDivisibility

/-- An odd prime `p` divides `2 ^ k - 1` if and only if the multiplicative order of `2` modulo
`p` divides `k`. -/
theorem prime_dvd_two_pow_sub_one_iff_orderOf_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    p ∣ 2 ^ k - 1 ↔ orderOf (2 : ZMod p) ∣ k := by
  have hnot : ¬ p ∣ 2 := fun hdvd ↦
    hp2 (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one)
  have hcop : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr hnot).symm
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod p) = 2 := ZMod.coe_unitOfCoprime 2 hcop
  calc
    p ∣ 2 ^ k - 1 ↔ ((2 ^ k - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).symm
    _ ↔ (2 : ZMod p) ^ k = 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow k 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, sub_eq_zero]
    _ ↔ u ^ k = 1 := by
      rw [← hu, ← Units.val_pow_eq_pow_val, Units.val_eq_one]
    _ ↔ orderOf u ∣ k := orderOf_dvd_iff_pow_eq_one.symm
    _ ↔ orderOf (2 : ZMod p) ∣ k := by rw [← hu, orderOf_units]

/-- For every `k ≥ 1`, `2` does not divide `2 ^ k - 1`. -/
theorem not_two_dvd_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) : ¬ 2 ∣ 2 ^ k - 1 := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add, pow_one, mul_comm]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  omega

private lemma orderOf_two_zmod_eq {p d : ℕ} (hd : 0 < d) (hpow : (2 : ZMod p) ^ d = 1)
    (hne : ∀ m ∈ Finset.Ico 1 d, (2 : ZMod p) ^ m ≠ 1) :
    orderOf (2 : ZMod p) = d :=
  (orderOf_eq_iff hd).mpr ⟨hpow, fun _ hmd hm0 ↦ hne _ (Finset.mem_Ico.mpr ⟨hm0, hmd⟩)⟩

/-- `3` divides `2 ^ k - 1` if and only if `k` is even. -/
theorem three_dvd_two_pow_sub_one_iff (k : ℕ) : 3 ∣ 2 ^ k - 1 ↔ Even k := by
  have hord : orderOf (2 : ZMod 3) = 2 :=
    orderOf_two_zmod_eq (by decide) (by decide) (by decide)
  rw [prime_dvd_two_pow_sub_one_iff_orderOf_dvd Nat.prime_three (by decide) k, hord,
    even_iff_two_dvd]

/-- If `k` is odd, then `5` does not divide `2 ^ k - 1`. -/
theorem not_five_dvd_two_pow_sub_one_of_odd {k : ℕ} (hk : Odd k) : ¬ 5 ∣ 2 ^ k - 1 := by
  have hord : orderOf (2 : ZMod 5) = 4 :=
    orderOf_two_zmod_eq (by decide) (by decide) (by decide)
  rw [prime_dvd_two_pow_sub_one_iff_orderOf_dvd (by decide) (by decide) k, hord]
  intro h4
  have hev : Even k := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
  exact Nat.not_even_iff_odd.mpr hk hev

/-- `7` divides `2 ^ k - 1` if and only if `3` divides `k`. -/
theorem seven_dvd_two_pow_sub_one_iff (k : ℕ) : 7 ∣ 2 ^ k - 1 ↔ 3 ∣ k := by
  have hord : orderOf (2 : ZMod 7) = 3 :=
    orderOf_two_zmod_eq (by decide) (by decide) (by decide)
  rw [prime_dvd_two_pow_sub_one_iff_orderOf_dvd (by decide) (by decide) k, hord]

end PrimeDivisibility

/-! ### 2. Least prime divisor characterizations -/

section LeastPrimeDivisor

/-- For `k ≥ 1`, `3` is the least prime divisor of `2 ^ k - 1` if and only if `k` is even. -/
theorem isLeast_prime_dvd_two_pow_sub_one_three_iff {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {p : ℕ | p.Prime ∧ p ∣ 2 ^ k - 1} 3 ↔ Even k := by
  constructor
  · intro h
    exact (three_dvd_two_pow_sub_one_iff k).mp h.1.2
  · intro hev
    refine ⟨⟨Nat.prime_three, (three_dvd_two_pow_sub_one_iff k).mpr hev⟩, ?_⟩
    rintro p ⟨hp, hdvd⟩
    by_contra hlt
    have hp2 : p = 2 := by
      have := hp.two_le
      omega
    subst hp2
    exact not_two_dvd_two_pow_sub_one hk hdvd

/-- For odd `k`, `7` is the least prime divisor of `2 ^ k - 1` if and only if `3` divides `k`. -/
theorem isLeast_prime_dvd_two_pow_sub_one_seven_iff {k : ℕ} (hk : Odd k) :
    IsLeast {p : ℕ | p.Prime ∧ p ∣ 2 ^ k - 1} 7 ↔ 3 ∣ k := by
  constructor
  · intro h
    exact (seven_dvd_two_pow_sub_one_iff k).mp h.1.2
  · intro h3k
    refine ⟨⟨by decide, (seven_dvd_two_pow_sub_one_iff k).mpr h3k⟩, ?_⟩
    rintro p ⟨hp, hdvd⟩
    by_contra hlt
    have hlt' : p < 7 := by omega
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by
      have hmem : p ∈ (Finset.Ico 2 7).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp.two_le, hlt'⟩, hp⟩
      have hset : (Finset.Ico 2 7).filter Nat.Prime = {2, 3, 5} := by decide
      rw [hset] at hmem
      simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
    rcases hp_cases with rfl | rfl | rfl
    · exact not_two_dvd_two_pow_sub_one hk.pos hdvd
    · exact Nat.not_even_iff_odd.mpr hk ((three_dvd_two_pow_sub_one_iff k).mp hdvd)
    · exact not_five_dvd_two_pow_sub_one_of_odd hk hdvd

end LeastPrimeDivisor

/-! ### 3. Multiplicative orders of `2` modulo primes `p ≤ 100` (`p ≠ 3, 7`) -/

section OrderTwoTable

/-- Multiplicative orders `orderOf (2 : ZMod p)` for all `22` odd primes `p ≤ 100` with
`p ≠ 3, 7`. -/
theorem orderOf_two_zmod_table :
    orderOf (2 : ZMod 5) = 4 ∧ orderOf (2 : ZMod 11) = 10 ∧
      orderOf (2 : ZMod 13) = 12 ∧ orderOf (2 : ZMod 17) = 8 ∧
      orderOf (2 : ZMod 19) = 18 ∧ orderOf (2 : ZMod 23) = 11 ∧
      orderOf (2 : ZMod 29) = 28 ∧ orderOf (2 : ZMod 31) = 5 ∧
      orderOf (2 : ZMod 37) = 36 ∧ orderOf (2 : ZMod 41) = 20 ∧
      orderOf (2 : ZMod 43) = 14 ∧ orderOf (2 : ZMod 47) = 23 ∧
      orderOf (2 : ZMod 53) = 52 ∧ orderOf (2 : ZMod 59) = 58 ∧
      orderOf (2 : ZMod 61) = 60 ∧ orderOf (2 : ZMod 67) = 66 ∧
      orderOf (2 : ZMod 71) = 35 ∧ orderOf (2 : ZMod 73) = 9 ∧
      orderOf (2 : ZMod 79) = 39 ∧ orderOf (2 : ZMod 83) = 82 ∧
      orderOf (2 : ZMod 89) = 11 ∧ orderOf (2 : ZMod 97) = 48 := by
  refine ⟨orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide),
    orderOf_two_zmod_eq (by decide) (by decide) (by decide)⟩

private lemma not_dvd_two_pow_sub_one_of_two_dvd_orderOf {p d k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hord : orderOf (2 : ZMod p) = d) (hd2 : 2 ∣ d)
    (hk_odd : Odd k) : ¬ p ∣ 2 ^ k - 1 := by
  rw [prime_dvd_two_pow_sub_one_iff_orderOf_dvd hp hp2 k, hord]
  intro hdk
  exact Nat.not_even_iff_odd.mpr hk_odd (even_iff_two_dvd.mpr (hd2.trans hdk))

private lemma not_dvd_two_pow_sub_one_of_three_dvd_orderOf {p d k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hord : orderOf (2 : ZMod p) = d) (hd3 : 3 ∣ d)
    (hk3 : ¬ 3 ∣ k) : ¬ p ∣ 2 ^ k - 1 := by
  rw [prime_dvd_two_pow_sub_one_iff_orderOf_dvd hp hp2 k, hord]
  intro hdk
  exact hk3 (hd3.trans hdk)

/-- For `1 ≤ k` with `k` odd and `¬ 3 ∣ k`, any prime divisor `p ≤ 100` of `2 ^ k - 1` lies in
`{23, 31, 47, 71, 89}`. -/
theorem mem_possible_prime_divisors_le_100_of_odd_not_three_dvd {k p : ℕ}
    (hk1 : 1 ≤ k) (hk_odd : Odd k) (hk3 : ¬ 3 ∣ k)
    (hp100 : p ≤ 100) (hp : p.Prime) (hdvd : p ∣ 2 ^ k - 1) :
    p ∈ ({23, 31, 47, 71, 89} : Finset ℕ) := by
  have hmem : p ∈ (Finset.Icc 2 100).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp100⟩, hp⟩
  have hset : (Finset.Icc 2 100).filter Nat.Prime =
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
        89, 97} := by decide
  rw [hset] at hmem
  rcases orderOf_two_zmod_table with
    ⟨h5, h11, h13, h17, h19, _, h29, _, h37, h41, h43, _, h53, h59, h61, h67, _, h73, h79, h83,
      _, h97⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hdvd (not_two_dvd_two_pow_sub_one hk1)
  · exact absurd ((three_dvd_two_pow_sub_one_iff k).mp hdvd) (Nat.not_even_iff_odd.mpr hk_odd)
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h5
      (by decide) hk_odd)
  · exact absurd ((seven_dvd_two_pow_sub_one_iff k).mp hdvd) hk3
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h11
      (by decide) hk_odd)
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h13
      (by decide) hk_odd)
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h17
      (by decide) hk_odd)
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h19
      (by decide) hk_odd)
  · decide
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h29
      (by decide) hk_odd)
  · decide
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h37
      (by decide) hk_odd)
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h41
      (by decide) hk_odd)
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h43
      (by decide) hk_odd)
  · decide
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h53
      (by decide) hk_odd)
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h59
      (by decide) hk_odd)
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h61
      (by decide) hk_odd)
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h67
      (by decide) hk_odd)
  · decide
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_three_dvd_orderOf (by decide) (by decide) h73
      (by decide) hk3)
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_three_dvd_orderOf (by decide) (by decide) h79
      (by decide) hk3)
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h83
      (by decide) hk_odd)
  · decide
  · exact absurd hdvd (not_dvd_two_pow_sub_one_of_two_dvd_orderOf (by decide) (by decide) h97
      (by decide) hk_odd)

/-- For `1 < k` with `k` odd and `¬ 3 ∣ k`, the least prime divisor `ℓ` of `2 ^ k - 1`
satisfies `23 ≤ ℓ`. -/
theorem twenty_three_le_of_least_prime_dvd_two_pow_sub_one {k ℓ : ℕ}
    (hk1 : 1 < k) (hk_odd : Odd k) (hk3 : ¬ 3 ∣ k)
    (hleast : IsLeast {p : ℕ | p.Prime ∧ p ∣ 2 ^ k - 1} ℓ) : 23 ≤ ℓ := by
  by_contra hlt
  have hle : ℓ ≤ 100 := by omega
  have hmem := mem_possible_prime_divisors_le_100_of_odd_not_three_dvd
    hk1.le hk_odd hk3 hle hleast.1.1 hleast.1.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  omega

end OrderTwoTable

/-! ### 4. Prime-factor and totient bounds -/

section TotientBounds

private lemma one_sub_inv_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (0 : ℚ) ≤ 1 - (a : ℚ)⁻¹ ∧ 1 - (a : ℚ)⁻¹ ≤ 1 - (b : ℚ)⁻¹ ∧ 1 - (b : ℚ)⁻¹ ≤ 1 := by
  have ha1 : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  have ha0 : (0 : ℚ) < a := by linarith
  have hb0 : (0 : ℚ) < b := by linarith
  have hinv_le : (b : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ := (inv_le_inv₀ hb0 ha0).mpr hab'
  have hinv_a : (a : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
  have hinv_b : (0 : ℚ) ≤ (b : ℚ)⁻¹ := inv_nonneg.mpr hb0.le
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma ge_23_of_cand {p : ℕ}
    (hp : p ∈ ({23, 31, 47, 71, 89} : Finset ℕ) ∨ 100 < p) : 23 ≤ p := by
  rcases hp with h | h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  · omega

private lemma ge_31_of_cand {a b : ℕ} (ha : 23 ≤ a) (hab : a < b)
    (hb : b ∈ ({23, 31, 47, 71, 89} : Finset ℕ) ∨ 100 < b) : 31 ≤ b := by
  rcases hb with h | h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  · omega

private lemma ge_47_of_cand {b c : ℕ} (hb : 31 ≤ b) (hbc : b < c)
    (hc : c ∈ ({23, 31, 47, 71, 89} : Finset ℕ) ∨ 100 < c) : 47 ≤ c := by
  rcases hc with h | h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  · omega

private lemma ge_71_of_cand {c d : ℕ} (hc : 47 ≤ c) (hcd : c < d)
    (hd : d ∈ ({23, 31, 47, 71, 89} : Finset ℕ) ∨ 100 < d) : 71 ≤ d := by
  rcases hd with h | h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  · omega

/-- Any set `S` of at most four primes from `{23, 31, 47, 71, 89} ∪ {p | 100 < p}` satisfies
`8 / 9 < 92400 / 103447 ≤ ∏ p ∈ S, (1 - p⁻¹)`. -/
theorem prod_totient_ge_of_card_primeFactors_le_four {S : Finset ℕ}
    (hcard : S.card ≤ 4)
    (hmem : ∀ p ∈ S, p.Prime ∧ (p ∈ ({23, 31, 47, 71, 89} : Finset ℕ) ∨ 100 < p)) :
    (8 : ℚ) / 9 < (92400 : ℚ) / 103447 ∧
      (92400 : ℚ) / 103447 ≤ ∏ p ∈ S, (1 - (p : ℚ)⁻¹) := by
  refine ⟨by norm_num, ?_⟩
  let l : List ℕ := S.sort (· ≤ ·)
  have hl_prod :
      ∏ p ∈ S, (1 - (p : ℚ)⁻¹) = (l.map fun p : ℕ ↦ 1 - (p : ℚ)⁻¹).prod := by
    rw [Finset.prod_eq_multiset_prod, ← S.sort_eq (· ≤ ·), Multiset.map_coe, Multiset.prod_coe]
  have hl_len : l.length ≤ 4 := by simpa [l, Finset.length_sort] using hcard
  have hl_pw : l.Pairwise (· < ·) := (S.sortedLT_sort).pairwise
  have hl_mem : ∀ p ∈ l, p.Prime ∧ (p ∈ ({23, 31, 47, 71, 89} : Finset ℕ) ∨ 100 < p) := by
    intro p hp
    exact hmem p ((Finset.mem_sort (· ≤ ·)).mp hp)
  rw [hl_prod]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l'⟩⟩⟩⟩⟩
  · norm_num
  · have ha23 := ge_23_of_cand (hl_mem a (by simp)).2
    have ha := one_sub_inv_le_of_le (by decide) ha23
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hnum : (92400 : ℚ) / 103447 ≤ 1 - (23 : ℚ)⁻¹ := by norm_num
    linarith
  · have ha23 := ge_23_of_cand (hl_mem a (by simp)).2
    have hab : a < b := List.rel_of_pairwise_cons hl_pw (by simp)
    have hb31 := ge_31_of_cand ha23 hab (hl_mem b (by simp)).2
    have ha := one_sub_inv_le_of_le (by decide) ha23
    have hb := one_sub_inv_le_of_le (by decide) hb31
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hnum : (92400 : ℚ) / 103447 ≤ (1 - (23 : ℚ)⁻¹) * (1 - (31 : ℚ)⁻¹) := by norm_num
    exact hnum.trans (mul_le_mul ha.2.1 hb.2.1 (by norm_num) (ha.1.trans ha.2.1))
  · have ha23 := ge_23_of_cand (hl_mem a (by simp)).2
    have hab : a < b := List.rel_of_pairwise_cons hl_pw (by simp)
    have hb31 := ge_31_of_cand ha23 hab (hl_mem b (by simp)).2
    have hbc : b < c := List.rel_of_pairwise_cons (List.pairwise_cons.mp hl_pw).2 (by simp)
    have hc47 := ge_47_of_cand hb31 hbc (hl_mem c (by simp)).2
    have ha := one_sub_inv_le_of_le (by decide) ha23
    have hb := one_sub_inv_le_of_le (by decide) hb31
    have hc := one_sub_inv_le_of_le (by decide) hc47
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hnum : (92400 : ℚ) / 103447 ≤
        (1 - (23 : ℚ)⁻¹) * ((1 - (31 : ℚ)⁻¹) * (1 - (47 : ℚ)⁻¹)) := by norm_num
    have hbc_prod : (1 - (31 : ℚ)⁻¹) * (1 - (47 : ℚ)⁻¹) ≤
        (1 - (b : ℚ)⁻¹) * (1 - (c : ℚ)⁻¹) :=
      mul_le_mul hb.2.1 hc.2.1 (by norm_num) (hb.1.trans hb.2.1)
    exact hnum.trans (mul_le_mul ha.2.1 hbc_prod (by norm_num) (ha.1.trans ha.2.1))
  · have ha23 := ge_23_of_cand (hl_mem a (by simp)).2
    have hab : a < b := List.rel_of_pairwise_cons hl_pw (by simp)
    have hb31 := ge_31_of_cand ha23 hab (hl_mem b (by simp)).2
    have hbc : b < c := List.rel_of_pairwise_cons (List.pairwise_cons.mp hl_pw).2 (by simp)
    have hc47 := ge_47_of_cand hb31 hbc (hl_mem c (by simp)).2
    have hcd : c < d := List.rel_of_pairwise_cons
      (List.pairwise_cons.mp (List.pairwise_cons.mp hl_pw).2).2 (by simp)
    have hd71 := ge_71_of_cand hc47 hcd (hl_mem d (by simp)).2
    have ha := one_sub_inv_le_of_le (by decide) ha23
    have hb := one_sub_inv_le_of_le (by decide) hb31
    have hc := one_sub_inv_le_of_le (by decide) hc47
    have hd := one_sub_inv_le_of_le (by decide) hd71
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hnum : (92400 : ℚ) / 103447 =
        (1 - (23 : ℚ)⁻¹) * ((1 - (31 : ℚ)⁻¹) * ((1 - (47 : ℚ)⁻¹) * (1 - (71 : ℚ)⁻¹))) := by
      norm_num
    have hcd_prod : (1 - (47 : ℚ)⁻¹) * (1 - (71 : ℚ)⁻¹) ≤
        (1 - (c : ℚ)⁻¹) * (1 - (d : ℚ)⁻¹) :=
      mul_le_mul hc.2.1 hd.2.1 (by norm_num) (hc.1.trans hc.2.1)
    have hbcd_prod : (1 - (31 : ℚ)⁻¹) * ((1 - (47 : ℚ)⁻¹) * (1 - (71 : ℚ)⁻¹)) ≤
        (1 - (b : ℚ)⁻¹) * ((1 - (c : ℚ)⁻¹) * (1 - (d : ℚ)⁻¹)) :=
      mul_le_mul hb.2.1 hcd_prod (by norm_num) (hb.1.trans hb.2.1)
    rw [hnum]
    exact mul_le_mul ha.2.1 hbcd_prod (by norm_num) (ha.1.trans ha.2.1)
  · simp only [List.length_cons] at hl_len
    omega

/-- For `1 < k` with `k` odd and `¬ 3 ∣ k`, if `totientRatio (2 ^ k) < 8 / 9`, then `2 ^ k - 1`
has at least five distinct prime factors. -/
theorem five_le_card_primeFactors_of_totientRatio_lt {k : ℕ}
    (hk1 : 1 < k) (hk_odd : Odd k) (hk3 : ¬ 3 ∣ k)
    (htheta : totientRatio (2 ^ k) < 8 / 9) :
    5 ≤ (2 ^ k - 1).primeFactors.card := by
  by_contra hlt
  have hcard : (2 ^ k - 1).primeFactors.card ≤ 4 := by omega
  have hmem : ∀ p ∈ (2 ^ k - 1).primeFactors,
      p.Prime ∧ (p ∈ ({23, 31, 47, 71, 89} : Finset ℕ) ∨ 100 < p) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    refine ⟨hp_prime, ?_⟩
    by_cases h100 : p ≤ 100
    · exact Or.inl (mem_possible_prime_divisors_le_100_of_odd_not_three_dvd
        hk1.le hk_odd hk3 h100 hp_prime hp_dvd)
    · exact Or.inr (by omega)
  have hbound := prod_totient_ge_of_card_primeFactors_le_four hcard hmem
  have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  rw [← totientRatio_eq_prod_primeFactors h2k] at hbound
  linarith

/-- For `1 < k` with `k` odd and `¬ 3 ∣ k`, if `ℓ` is the least prime divisor of `2 ^ k - 1` and
`totientRatio (2 ^ k) < 8 / 9`, then `9 * ℓ ^ 4 < 2 ^ k`. -/
theorem nine_mul_pow_four_lt_two_pow_of_totientRatio_lt {k ℓ : ℕ}
    (hk1 : 1 < k) (hk_odd : Odd k) (hk3 : ¬ 3 ∣ k)
    (hleast : IsLeast {p : ℕ | p.Prime ∧ p ∣ 2 ^ k - 1} ℓ)
    (htheta : totientRatio (2 ^ k) < 8 / 9) :
    9 * ℓ ^ 4 < 2 ^ k := by
  have h23 : 23 ≤ ℓ := twenty_three_le_of_least_prime_dvd_two_pow_sub_one hk1 hk_odd hk3 hleast
  have h5 : 5 ≤ (2 ^ k - 1).primeFactors.card :=
    five_le_card_primeFactors_of_totientRatio_lt hk1 hk_odd hk3 htheta
  have hsub_pos : 0 < 2 ^ k - 1 := by
    have h4 : 4 ≤ 2 ^ k := calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    omega
  have hprod_le_sub : ∏ p ∈ (2 ^ k - 1).primeFactors, p ≤ 2 ^ k - 1 :=
    Nat.le_of_dvd hsub_pos (Nat.prod_primeFactors_dvd (2 ^ k - 1))
  have hℓ_le_prod : ℓ ^ (2 ^ k - 1).primeFactors.card ≤ ∏ p ∈ (2 ^ k - 1).primeFactors, p := by
    calc ℓ ^ (2 ^ k - 1).primeFactors.card
        = ∏ _p ∈ (2 ^ k - 1).primeFactors, ℓ := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ (2 ^ k - 1).primeFactors, p := by
        refine Finset.prod_le_prod fun p hp ↦ ?_
        exact hleast.2 ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  have hpow5 : ℓ ^ 5 ≤ ℓ ^ (2 ^ k - 1).primeFactors.card :=
    Nat.pow_le_pow_right (by omega) h5
  have h9ℓ : 9 * ℓ ^ 4 < ℓ ^ 5 := by
    calc 9 * ℓ ^ 4 < ℓ * ℓ ^ 4 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = ℓ ^ 5 := by ring
  omega

end TotientBounds

/-! ### 5. Non-vacuity witness at `k = 8855` -/

section Nonvacuity

/-- Non-vacuity arithmetic properties for `k = 8855 = 5 * 7 * 11 * 23`: `1 < 8855`, `Odd 8855`,
`¬ 3 ∣ 8855`, `{23, 31, 47, 71, 89} ⊆ (2 ^ 8855 - 1).primeFactors`, `23` is the least prime
divisor of `2 ^ 8855 - 1`, and `totientRatio (2 ^ 8855) < 8 / 9`. -/
theorem two_pow_8855_nonvacuity_props :
    (1 < 8855 ∧ Odd 8855 ∧ ¬ 3 ∣ 8855) ∧
      ({23, 31, 47, 71, 89} : Finset ℕ) ⊆ (2 ^ 8855 - 1).primeFactors ∧
      IsLeast {p : ℕ | p.Prime ∧ p ∣ 2 ^ 8855 - 1} 23 ∧
      totientRatio (2 ^ 8855) < 8 / 9 := by
  have h1 : 1 < 8855 := by decide
  have hodd : Odd 8855 := ⟨4427, by decide⟩
  have h3 : ¬ 3 ∣ 8855 := by decide
  have h2_le : 2 ≤ 2 ^ 8855 := by
    have hpow : ∀ n : ℕ, n ≠ 0 → 2 ≤ 2 ^ n := fun n hn ↦ Nat.le_self_pow hn 2
    exact hpow 8855 (by decide)
  have hsub_ne : 2 ^ 8855 - 1 ≠ 0 := by
    have hgt : 1 < 2 ^ 8855 := lt_of_lt_of_le (by decide : 1 < 2) h2_le
    exact Nat.sub_ne_zero_of_lt hgt
  rcases orderOf_two_zmod_table with
    ⟨_, _, _, _, _, h23, _, h31, _, _, _, h47, _, _, _, _, h71, _, _, _, h89, _⟩
  have hdvd23 : 23 ∣ 2 ^ 8855 - 1 := by
    rw [prime_dvd_two_pow_sub_one_iff_orderOf_dvd (by decide) (by decide) 8855, h23]
    decide
  have hdvd31 : 31 ∣ 2 ^ 8855 - 1 := by
    rw [prime_dvd_two_pow_sub_one_iff_orderOf_dvd (by decide) (by decide) 8855, h31]
    decide
  have hdvd47 : 47 ∣ 2 ^ 8855 - 1 := by
    rw [prime_dvd_two_pow_sub_one_iff_orderOf_dvd (by decide) (by decide) 8855, h47]
    decide
  have hdvd71 : 71 ∣ 2 ^ 8855 - 1 := by
    rw [prime_dvd_two_pow_sub_one_iff_orderOf_dvd (by decide) (by decide) 8855, h71]
    decide
  have hdvd89 : 89 ∣ 2 ^ 8855 - 1 := by
    rw [prime_dvd_two_pow_sub_one_iff_orderOf_dvd (by decide) (by decide) 8855, h89]
    decide
  have hsub : ({23, 31, 47, 71, 89} : Finset ℕ) ⊆ (2 ^ 8855 - 1).primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Nat.mem_primeFactors]
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hdvd23, hsub_ne⟩
    · exact ⟨by decide, hdvd31, hsub_ne⟩
    · exact ⟨by decide, hdvd47, hsub_ne⟩
    · exact ⟨by decide, hdvd71, hsub_ne⟩
    · exact ⟨by decide, hdvd89, hsub_ne⟩
  have hleast : IsLeast {p : ℕ | p.Prime ∧ p ∣ 2 ^ 8855 - 1} 23 := by
    refine ⟨⟨by decide, hdvd23⟩, ?_⟩
    rintro p ⟨hp, hdvd⟩
    by_contra hlt
    have hmem := mem_possible_prime_divisors_le_100_of_odd_not_three_dvd
      h1.le hodd h3 (by omega) hp hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have hle_prod := totientRatio_le_prod_of_subset h2_le hsub
  have hprod_lt : (∏ p ∈ ({23, 31, 47, 71, 89} : Finset ℕ), (1 - (p : ℚ)⁻¹)) < 8 / 9 := by
    norm_num
  exact ⟨⟨h1, hodd, h3⟩, hsub, hleast, hle_prod.trans_lt hprod_lt⟩

end Nonvacuity

end Papers.arxiv_2608_27318.FiniteField
