module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Somphong Jitman and Panthakan Boonsuriyatham,
"Good Integers: (T,k)-Subclasses and Applications to Galois Duality in Coding Theory",
arXiv:2605.27933 (v1), https://arxiv.org/abs/2605.27933. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2605_27933.GoodIntegers

import Mathlib.NumberTheory.Multiplicity

/-!
# Even `(T, k)`-Good Integers, Special Moduli, and Parameter Relations

Develops the characterization of even `(T, k)`-good integers via the `2`-adic valuation of
`a ^ N + b ^ N`, specializes the global `2`-adic criterion for odd `(T, k)`-good integers to odd
`k` and powers of `2`, and establishes symmetry and inclusion relations among the odd subsets
`G^O_{(T, k)}(a, b)` as `T` varies. All theorems are proved under standard Lean axioms.

## Main declarations

* `no_even_mem_tkGoodIntegers_of_not_odd_or`: absence of even `(T, k)`-good integers when `a` or
  `b` is even.
* `emultiplicity_two_pow_add_pow`, `padicValNat_two_pow_add_pow`: `2`-adic valuation of
  `a ^ N + b ^ N` for odd integers `a` and `b`.
* `two_mem_tkGoodIntegers`, `two_pow_mem_tkGoodIntegers_iff`,
  `two_pow_mem_tkGoodIntegers_iff_padicValNat`: `(T, k)`-goodness of `2` and higher powers of `2`.
* `two_mul_mem_tkGoodIntegers_iff`, `two_pow_mul_mem_tkGoodIntegers_iff`,
  `two_pow_mul_mem_tkGoodIntegers_iff_padicValNat`: `(T, k)`-goodness of general even integers
  `2 * d₀` and `2 ^ ε * d₀`.
* `odd_mem_tkGoodIntegers_iff_of_odd_k`, `odd_mem_tkGoodIntegers_iff_of_odd_k_coprime`:
  refinements of the global odd characterization when `k` is odd.
* `odd_mem_tkGoodIntegers_two_pow_iff`, `odd_mem_tkGoodIntegers_zero_two_pow_iff`,
  `odd_mem_tkGoodIntegers_pos_two_pow_iff`: refinements when `k = 2 ^ r`.
* `odd_mem_tkGoodIntegers_iff_forall_oddMultMod`, `tkGoodIntegers_zero_eq_self`,
  `oddTkGoodIntegers_sub_self`, `oddTkGoodIntegers_subset_zero_of_odd`,
  `oddMultMod_eq_range_of_prime`, `oddTkGoodIntegers_eq_of_prime`,
  `oddTkGoodIntegers_subset_zero_of_prime`,
  `four_mem_tkGoodIntegers_one_two_and_not_zero_two`: propagation across `C_k(T)`, reflection
  symmetry, odd-`k` inclusion into `T = 0`, constancy for odd prime `ℓ`, and parity obstruction
  witness for even moduli.

## Source correspondence

Formalizes Sections 2.4, 2.5, and the second half of Section 2.6 of Somphong Jitman and
Panthakan Boonsuriyatham, *Good Integers: `(T,k)`-Subclasses and Applications to Galois Duality
in Coding Theory*, `arXiv:2605.27933v1`:
* `\label{eq:v2}`, `\label{prop:even-case}`:
  `no_even_mem_tkGoodIntegers_of_not_odd_or`, `emultiplicity_two_pow_add_pow`,
  `padicValNat_two_pow_add_pow`, `two_mem_tkGoodIntegers`, `two_pow_mem_tkGoodIntegers_iff`,
  `two_pow_mem_tkGoodIntegers_iff_padicValNat`, `two_mul_mem_tkGoodIntegers_iff`,
  `two_pow_mul_mem_tkGoodIntegers_iff`, `two_pow_mul_mem_tkGoodIntegers_iff_padicValNat`.
* `\label{thm:k-odd}`,
  `\label{cor:k-2power}`: `odd_mem_tkGoodIntegers_iff_of_odd_k`,
  `odd_mem_tkGoodIntegers_iff_of_odd_k_coprime`, `odd_mem_tkGoodIntegers_two_pow_iff`,
  `odd_mem_tkGoodIntegers_zero_two_pow_iff`, `odd_mem_tkGoodIntegers_pos_two_pow_iff`.
* `\label{prop:CkT-good}`,
  `\label{thm:prime-k-relations}`: `odd_mem_tkGoodIntegers_iff_forall_oddMultMod`,
  `tkGoodIntegers_zero_eq_self`, `oddTkGoodIntegers_sub_self`,
  `oddTkGoodIntegers_subset_zero_of_odd`, `oddMultMod_eq_range_of_prime`,
  `oddTkGoodIntegers_eq_of_prime`, `oddTkGoodIntegers_subset_zero_of_prime`,
  `four_mem_tkGoodIntegers_one_two_and_not_zero_two`.

## Formalization Notes

None. For odd coprime `a` and `b` with `a + b = 0` (that is, `{a, b} = {1, -1}`), `a ^ N + b ^ N`
vanishes for odd `N`, so its `2`-adic valuation is `∞` in `ℕ∞`. Using `emultiplicity (2 : ℤ)`
captures both `a + b ≠ 0` and `a + b = 0` uniformly without junk values, and companion
`padicValNat 2 (a + b).natAbs` characterizations are provided under `a + b ≠ 0`.
-/

public section

namespace Papers.arxiv_2605_27933

/-! ### Even `(T, k)`-good integers -/

/-- For nonzero coprime integers `a` and `b` with `T < k`, if at least one of `a` and `b` is even,
then `tkGoodIntegers a b T k` contains no even integers. -/
theorem no_even_mem_tkGoodIntegers_of_not_odd_or {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b) {T k d : ℕ} (hT : T < k) (heven_ab : Even a ∨ Even b)
    (hd_even : Even d) :
    d ∉ tkGoodIntegers a b T k := by
  intro hd_mem
  have hcop := isCoprime_of_mem_tkGoodIntegers ha hb hab hT hd_mem
  have hd2 : (2 : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr (even_iff_two_dvd.mp hd_even)
  have hab2 : (2 : ℤ) ∣ a * b := by
    rcases heven_ab with ha_ev | hb_ev
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp ha_ev) b
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp hb_ev) a
  exact Int.prime_two.not_isUnit (hcop.isUnit_of_dvd' hd2 hab2)

private lemma emultiplicity_two_int_eq_padicValNat {z : ℤ} (hz : z ≠ 0) :
    emultiplicity (2 : ℤ) z = (padicValNat 2 z.natAbs : ℕ∞) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have heq : emultiplicity (2 : ℤ) z = emultiplicity 2 z.natAbs := by
    rw [emultiplicity_eq_emultiplicity_iff]
    intro n
    rw [show (2 : ℤ) ^ n = ((2 ^ n : ℕ) : ℤ) by push_cast; rfl, Int.ofNat_dvd_left]
  have hfin : FiniteMultiplicity 2 z.natAbs :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Int.natAbs_pos.mpr hz⟩
  rw [heq, hfin.emultiplicity_eq_multiplicity, Nat.padicValNat_def]

/-- Extended `2`-adic valuation of `a ^ N + b ^ N` for odd integers `a` and `b`: equal to
`emultiplicity (2 : ℤ) (a + b)` when `N` is odd and `1` when `N` is even. -/
theorem emultiplicity_two_pow_add_pow {a b : ℤ} (ha : Odd a) (hb : Odd b) (N : ℕ) :
    emultiplicity (2 : ℤ) (a ^ N + b ^ N) =
      if Odd N then emultiplicity (2 : ℤ) (a + b) else 1 := by
  split_ifs with hodd
  · have hab2 : (2 : ℤ) ∣ a - (-b) := by
      rw [sub_neg_eq_add]; exact even_iff_two_dvd.mp (ha.add_odd hb)
    have ha2 : ¬ (2 : ℤ) ∣ a := fun h ↦ Int.not_even_iff_odd.mpr ha (even_iff_two_dvd.mpr h)
    have hN2 : ¬ (2 : ℤ) ∣ (N : ℤ) := by
      change ¬ ((2 : ℕ) : ℤ) ∣ (N : ℤ)
      rw [Int.natCast_dvd_natCast]; exact hodd.not_two_dvd_nat
    have hpow : a ^ N + b ^ N = a ^ N - (-b) ^ N := by rw [Odd.neg_pow hodd, sub_neg_eq_add]
    rw [hpow, emultiplicity_pow_sub_pow_of_prime Int.prime_two hab2 ha2 hN2, sub_neg_eq_add]
  · have heven : Even N := Nat.not_odd_iff_even.mp hodd
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp heven
    obtain ⟨t, ht⟩ := ha.pow (n := m)
    obtain ⟨u, hu⟩ := hb.pow (n := m)
    have hsum : a ^ N + b ^ N = 2 * (2 * (t ^ 2 + t + u ^ 2 + u) + 1) := by
      rw [hm, mul_comm 2 m, pow_mul, pow_mul, ht, hu]; ring
    rw [← Nat.cast_one]
    refine emultiplicity_eq_coe.mpr ⟨⟨2 * (t ^ 2 + t + u ^ 2 + u) + 1, by rw [pow_one, hsum]⟩, ?_⟩
    rintro ⟨c, hc⟩
    rw [hsum, show (2 : ℤ) ^ (1 + 1) = 4 by norm_num] at hc
    omega

/-- `2`-adic valuation of `(a ^ N + b ^ N).natAbs` for odd integers `a` and `b` with `a + b ≠ 0`:
equal to `padicValNat 2 (a + b).natAbs` when `N` is odd and `1` when `N` is even. -/
theorem padicValNat_two_pow_add_pow {a b : ℤ} (ha : Odd a) (hb : Odd b) (hab_sum : a + b ≠ 0)
    (N : ℕ) :
    padicValNat 2 (a ^ N + b ^ N).natAbs =
      if Odd N then padicValNat 2 (a + b).natAbs else 1 := by
  have heq := emultiplicity_two_pow_add_pow ha hb N
  have hne_top : emultiplicity (2 : ℤ) (a ^ N + b ^ N) ≠ ⊤ := by
    rw [heq]
    split_ifs
    · rw [emultiplicity_two_int_eq_padicValNat hab_sum]; exact ENat.natCast_ne_top _
    · exact ENat.one_ne_top
  have hsum_ne : a ^ N + b ^ N ≠ 0 := fun h0 ↦
    hne_top (by rw [h0, emultiplicity_zero_right])
  rw [emultiplicity_two_int_eq_padicValNat hsum_ne] at heq
  split_ifs at heq ⊢
  · rw [emultiplicity_two_int_eq_padicValNat hab_sum] at heq
    exact Nat.cast_injective heq
  · exact Nat.cast_injective (heq.trans Nat.cast_one.symm)

/-- For odd integers `a` and `b`, `2` belongs to `tkGoodIntegers a b T k` for all `T` and `k`. -/
theorem two_mem_tkGoodIntegers {a b : ℤ} (ha : Odd a) (hb : Odd b) (T k : ℕ) :
    2 ∈ tkGoodIntegers a b T k := by
  rw [mem_tkGoodIntegers_iff]
  exact ⟨zero_lt_two, 1, Nat.one_pos, even_iff_two_dvd.mp (ha.pow.add_odd hb.pow)⟩

/-- For odd integers `a` and `b` and `2 ≤ ε`, `2 ^ ε ∈ tkGoodIntegers a b T k` if and only if
`(ε : ℕ∞) ≤ emultiplicity (2 : ℤ) (a + b)` and `k * s + T` is odd for some `0 < s`. -/
theorem two_pow_mem_tkGoodIntegers_iff {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {T k ε : ℕ} (hε : 2 ≤ ε) :
    2 ^ ε ∈ tkGoodIntegers a b T k ↔
      (ε : ℕ∞) ≤ emultiplicity (2 : ℤ) (a + b) ∧ ∃ s : ℕ, 0 < s ∧ Odd (k * s + T) := by
  rw [mem_tkGoodIntegers_iff]
  constructor
  · rintro ⟨-, s, hs_pos, hdvd⟩
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_dvd_iff_le_emultiplicity,
      emultiplicity_two_pow_add_pow ha hb] at hdvd
    split_ifs at hdvd with hodd
    · exact ⟨hdvd, s, hs_pos, hodd⟩
    · exfalso
      have h1 : (ε : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := by simpa using hdvd
      exact absurd (Nat.cast_le.mp h1) (by omega)
  · rintro ⟨hle, s, hs_pos, hodd⟩
    refine ⟨by positivity, s, hs_pos, ?_⟩
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_dvd_iff_le_emultiplicity,
      emultiplicity_two_pow_add_pow ha hb, ite_eq_left_iff.mpr fun h ↦ (h hodd).elim]
    exact hle

/-- Specialization of `two_pow_mem_tkGoodIntegers_iff` when `a + b ≠ 0`, expressed via
`padicValNat 2 (a + b).natAbs`. -/
theorem two_pow_mem_tkGoodIntegers_iff_padicValNat {a b : ℤ} (ha : Odd a) (hb : Odd b)
    (hab_sum : a + b ≠ 0) {T k ε : ℕ} (hε : 2 ≤ ε) :
    2 ^ ε ∈ tkGoodIntegers a b T k ↔
      ε ≤ padicValNat 2 (a + b).natAbs ∧ ∃ s : ℕ, 0 < s ∧ Odd (k * s + T) := by
  rw [two_pow_mem_tkGoodIntegers_iff ha hb hε, emultiplicity_two_int_eq_padicValNat hab_sum,
    Nat.cast_le]

/-- For odd integers `a` and `b` and an odd natural number `d₀`, `2 * d₀` is `(T, k)`-good if and
only if `d₀` is `(T, k)`-good. -/
theorem two_mul_mem_tkGoodIntegers_iff {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {d₀ T k : ℕ} (hd₀ : Odd d₀) :
    2 * d₀ ∈ tkGoodIntegers a b T k ↔ d₀ ∈ tkGoodIntegers a b T k := by
  rw [mem_tkGoodIntegers_iff, mem_tkGoodIntegers_iff]
  have hd₀_pos : 0 < d₀ := Odd.pos hd₀
  have hcop : IsCoprime (2 : ℤ) (d₀ : ℤ) := by
    obtain ⟨m, rfl⟩ := hd₀
    exact ⟨-(m : ℤ), 1, by push_cast; ring⟩
  constructor
  · rintro ⟨-, s, hs_pos, hdvd⟩
    rw [Nat.cast_mul, Nat.cast_ofNat] at hdvd
    exact ⟨hd₀_pos, s, hs_pos, (dvd_mul_left (d₀ : ℤ) 2).trans hdvd⟩
  · rintro ⟨-, s, hs_pos, hdvd⟩
    refine ⟨by positivity, s, hs_pos, ?_⟩
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact hcop.mul_dvd (even_iff_two_dvd.mp (ha.pow.add_odd hb.pow)) hdvd

/-- For odd integers `a` and `b`, an odd natural number `d₀`, and `2 ≤ ε`, `2 ^ ε * d₀` belongs to
`tkGoodIntegers a b T k` if and only if `(ε : ℕ∞) ≤ emultiplicity (2 : ℤ) (a + b)` and there exists
`0 < s` such that `(d₀ : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T)` and `k * s + T` is odd. -/
theorem two_pow_mul_mem_tkGoodIntegers_iff {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {d₀ T k ε : ℕ} (hd₀ : Odd d₀) (hε : 2 ≤ ε) :
    2 ^ ε * d₀ ∈ tkGoodIntegers a b T k ↔
      (ε : ℕ∞) ≤ emultiplicity (2 : ℤ) (a + b) ∧
        ∃ s : ℕ, 0 < s ∧ (d₀ : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T) ∧ Odd (k * s + T) := by
  rw [mem_tkGoodIntegers_iff]
  have hd₀_pos : 0 < d₀ := Odd.pos hd₀
  have hcop : IsCoprime ((2 : ℤ) ^ ε) (d₀ : ℤ) := by
    have hcop₂ : IsCoprime (2 : ℤ) (d₀ : ℤ) := by
      obtain ⟨m, rfl⟩ := hd₀
      exact ⟨-(m : ℤ), 1, by push_cast; ring⟩
    exact Nat.rec isCoprime_one_left (fun k hk ↦ pow_succ (2 : ℤ) k ▸ hk.mul_left hcop₂) ε
  constructor
  · rintro ⟨-, s, hs_pos, hdvd⟩
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hdvd
    have hdvd₂ : (2 : ℤ) ^ ε ∣ a ^ (k * s + T) + b ^ (k * s + T) :=
      (dvd_mul_right ((2 : ℤ) ^ ε) (d₀ : ℤ)).trans hdvd
    have hdvd₀ : (d₀ : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T) :=
      (dvd_mul_left (d₀ : ℤ) ((2 : ℤ) ^ ε)).trans hdvd
    rw [pow_dvd_iff_le_emultiplicity, emultiplicity_two_pow_add_pow ha hb] at hdvd₂
    split_ifs at hdvd₂ with hodd
    · exact ⟨hdvd₂, s, hs_pos, hdvd₀, hodd⟩
    · exfalso
      have h1 : (ε : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := by simpa using hdvd₂
      exact absurd (Nat.cast_le.mp h1) (by omega)
  · rintro ⟨hle, s, hs_pos, hdvd₀, hodd⟩
    refine ⟨by positivity, s, hs_pos, ?_⟩
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine hcop.mul_dvd ?_ hdvd₀
    rw [pow_dvd_iff_le_emultiplicity, emultiplicity_two_pow_add_pow ha hb,
      ite_eq_left_iff.mpr fun h ↦ (h hodd).elim]
    exact hle

/-- Specialization of `two_pow_mul_mem_tkGoodIntegers_iff` when `a + b ≠ 0`, expressed via
`padicValNat 2 (a + b).natAbs`. -/
theorem two_pow_mul_mem_tkGoodIntegers_iff_padicValNat {a b : ℤ} (ha : Odd a) (hb : Odd b)
    (hab_sum : a + b ≠ 0) {d₀ T k ε : ℕ} (hd₀ : Odd d₀) (hε : 2 ≤ ε) :
    2 ^ ε * d₀ ∈ tkGoodIntegers a b T k ↔
      ε ≤ padicValNat 2 (a + b).natAbs ∧
        ∃ s : ℕ, 0 < s ∧ (d₀ : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T) ∧ Odd (k * s + T) := by
  rw [two_pow_mul_mem_tkGoodIntegers_iff ha hb hd₀ hε,
    emultiplicity_two_int_eq_padicValNat hab_sum, Nat.cast_le]

/-! ### Special cases: `k` odd and `k = 2 ^ r` -/

/-- When `k` is odd, `1 < d` is odd and coprime to `a * b`, and `T < k`, `d` belongs to
`tkGoodIntegers a b T k` if and only if all prime factors `p` of `d` share a common positive value
`α = padicValNat 2 (modRatioOrder a b p)` and `gcd(k, primePowerOrderLcm a b d / 2 ^ α) ∣ T`. -/
theorem odd_mem_tkGoodIntegers_iff_of_odd_k {a b : ℤ} {d T k : ℕ} (hk_odd : Odd k) (hd : 1 < d)
    (hd_odd : Odd d) (hcop : IsCoprime (d : ℤ) (a * b)) (hT : T < k) :
    d ∈ tkGoodIntegers a b T k ↔
      ∃ α : ℕ, 0 < α ∧
        (∀ p : ℕ, p.Prime → p ∣ d → padicValNat 2 (modRatioOrder a b p) = α) ∧
        Nat.gcd k (primePowerOrderLcm a b d / 2 ^ α) ∣ T := by
  rw [odd_mem_tkGoodIntegers_iff hd hd_odd hcop hT]
  have hvk : padicValNat 2 k = 0 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hk_odd.not_two_dvd_nat
  simp [hvk, Nat.modEq_one]

/-- When `k` is odd, `gcd(T, k) = 1`, `T < k`, and `1 < d` is odd and coprime to `a * b`,
`d ∈ tkGoodIntegers a b T k` if and only if there exists `0 < α` such that
`padicValNat 2 (modRatioOrder a b p) = α` for all primes `p ∣ d` and
`gcd(k, primePowerOrderLcm a b d / 2 ^ α) = 1`. -/
theorem odd_mem_tkGoodIntegers_iff_of_odd_k_coprime {a b : ℤ} {d T k : ℕ} (hk_odd : Odd k)
    (hd : 1 < d) (hd_odd : Odd d) (hcop : IsCoprime (d : ℤ) (a * b)) (hT : T < k)
    (hTk : Nat.Coprime T k) :
    d ∈ tkGoodIntegers a b T k ↔
      ∃ α : ℕ, 0 < α ∧
        (∀ p : ℕ, p.Prime → p ∣ d → padicValNat 2 (modRatioOrder a b p) = α) ∧
        Nat.gcd k (primePowerOrderLcm a b d / 2 ^ α) = 1 := by
  rw [odd_mem_tkGoodIntegers_iff_of_odd_k hk_odd hd hd_odd hcop hT]
  refine exists_congr fun α ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  set g := Nat.gcd k (primePowerOrderLcm a b d / 2 ^ α)
  refine ⟨fun hgT ↦ ?_, fun hg1 ↦ hg1 ▸ one_dvd T⟩
  have hgk : g ∣ k := Nat.gcd_dvd_left _ _
  exact Nat.dvd_one.mp (hTk.gcd_eq_one ▸ Nat.dvd_gcd hgT hgk)

/-- When `k = 2 ^ r`, `T < 2 ^ r`, and `1 < d` is odd and coprime to `a * b`, `d` belongs to
`tkGoodIntegers a b T (2 ^ r)` if and only if there exists `0 < α` with
`padicValNat 2 (modRatioOrder a b p) = α` for all primes `p ∣ d` and
`T ≡ 2 ^ (α - 1) (mod 2 ^ min(r, α))`. -/
theorem odd_mem_tkGoodIntegers_two_pow_iff {a b : ℤ} {d T r : ℕ} (hd : 1 < d) (hd_odd : Odd d)
    (hcop : IsCoprime (d : ℤ) (a * b)) (hT : T < 2 ^ r) :
    d ∈ tkGoodIntegers a b T (2 ^ r) ↔
      ∃ α : ℕ, 0 < α ∧
        (∀ p : ℕ, p.Prime → p ∣ d → padicValNat 2 (modRatioOrder a b p) = α) ∧
        T ≡ 2 ^ (α - 1) [MOD 2 ^ min r α] := by
  rw [odd_mem_tkGoodIntegers_iff hd hd_odd hcop hT]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hvk : padicValNat 2 (2 ^ r) = r := by
    rw [Nat.padicValNat_def]; exact Nat.multiplicity_prime_pow r
  have hdiv : 2 ^ r / 2 ^ r = 1 := Nat.div_self (by positivity)
  simp [hvk, hdiv, min_comm]

/-- For an odd integer `1 < d` coprime to `a * b`, `d ∈ tkGoodIntegers a b 0 (2 ^ r)` if and only
if there exists `r + 1 ≤ α` such that `padicValNat 2 (modRatioOrder a b p) = α` for all primes
`p ∣ d`. -/
theorem odd_mem_tkGoodIntegers_zero_two_pow_iff {a b : ℤ} {d r : ℕ} (hd : 1 < d) (hd_odd : Odd d)
    (hcop : IsCoprime (d : ℤ) (a * b)) :
    d ∈ tkGoodIntegers a b 0 (2 ^ r) ↔
      ∃ α : ℕ, r + 1 ≤ α ∧
        ∀ p : ℕ, p.Prime → p ∣ d → padicValNat 2 (modRatioOrder a b p) = α := by
  rw [odd_mem_tkGoodIntegers_two_pow_iff hd hd_odd hcop (by positivity)]
  refine exists_congr fun α ↦ ?_
  constructor
  · rintro ⟨hα_pos, hα_all, hmod⟩
    have hdvd : 2 ^ min r α ∣ 2 ^ (α - 1) := Nat.modEq_zero_iff_dvd.mp hmod.symm
    have hle : min r α ≤ α - 1 := (Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).mp hdvd
    exact ⟨by omega, hα_all⟩
  · rintro ⟨hrα, hα_all⟩
    refine ⟨by omega, hα_all, ?_⟩
    exact (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 (show min r α ≤ α - 1 by omega))).symm

/-- For an odd integer `1 < d` coprime to `a * b` and `0 < T < 2 ^ r`, `d` belongs to
`tkGoodIntegers a b T (2 ^ r)` if and only if
`padicValNat 2 (modRatioOrder a b p) = padicValNat 2 T + 1` for every prime `p ∣ d`. -/
theorem odd_mem_tkGoodIntegers_pos_two_pow_iff {a b : ℤ} {d T r : ℕ} (hd : 1 < d) (hd_odd : Odd d)
    (hcop : IsCoprime (d : ℤ) (a * b)) (hT_pos : 0 < T) (hT : T < 2 ^ r) :
    d ∈ tkGoodIntegers a b T (2 ^ r) ↔
      ∀ p : ℕ, p.Prime → p ∣ d → padicValNat 2 (modRatioOrder a b p) = padicValNat 2 T + 1 := by
  rw [odd_mem_tkGoodIntegers_two_pow_iff hd hd_odd hcop hT]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set t := padicValNat 2 T
  have hdvd_T : 2 ^ t ∣ T := by
    dsimp only [t]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 T
  have hT_fac : 2 ^ t * (T / 2 ^ t) = T := Nat.mul_div_cancel' hdvd_T
  set u := T / 2 ^ t
  have hu_odd : Odd u := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    rintro ⟨c, hc⟩
    have hpow : 2 ^ (multiplicity 2 T + 1) ∣ T := by
      rw [← Nat.padicValNat_def]; change 2 ^ (t + 1) ∣ T
      refine ⟨c, ?_⟩
      calc T = 2 ^ t * u := hT_fac.symm
        _ = 2 ^ (t + 1) * c := by rw [hc]; ring
    exact pow_succ_multiplicity_not_dvd hT_pos.ne' hpow
  have ht_lt_r : t < r := by
    have hpow_lt : 2 ^ t < 2 ^ r :=
      lt_of_le_of_lt (hT_fac ▸ Nat.le_mul_of_pos_right (2 ^ t) (Odd.pos hu_odd)) hT
    exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hpow_lt
  constructor
  · rintro ⟨α, hα_pos, hα_all, hmod⟩
    suffices hα_eq : α = t + 1 by rwa [← hα_eq]
    rcases lt_trichotomy (α - 1) t with hlt | heq | hgt
    · have hmin : min r α = α := min_eq_right (by omega)
      rw [hmin, ← hT_fac] at hmod
      have hdiv1 : 2 ^ α ∣ 2 ^ t * u :=
        (Nat.pow_dvd_pow 2 (show α ≤ t by omega)).trans (dvd_mul_right _ _)
      have hdiv2 : 2 ^ α ∣ 2 ^ (α - 1) :=
        Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv1))
      have hle := (Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).mp hdiv2
      omega
    · omega
    · have hmin : t + 1 ≤ min r α := le_min (by omega) (by omega)
      have hmod' : 2 ^ t * u ≡ 2 ^ (α - 1) [MOD 2 ^ (t + 1)] :=
        hT_fac.symm ▸ hmod.of_dvd (Nat.pow_dvd_pow 2 hmin)
      have hdiv_rhs : 2 ^ (t + 1) ∣ 2 ^ (α - 1) := Nat.pow_dvd_pow 2 (by omega)
      have hdiv_lhs : 2 ^ (t + 1) ∣ 2 ^ t * u :=
        Nat.modEq_zero_iff_dvd.mp (hmod'.trans (Nat.modEq_zero_iff_dvd.mpr hdiv_rhs))
      rw [pow_succ] at hdiv_lhs
      exact absurd ((Nat.mul_dvd_mul_iff_left (by positivity)).mp hdiv_lhs)
        hu_odd.not_two_dvd_nat
  · intro hα_all
    refine ⟨t + 1, by omega, hα_all, ?_⟩
    have hmin : min r (t + 1) = t + 1 := min_eq_right (by omega)
    obtain ⟨q, hq⟩ := hu_odd
    rw [hmin, Nat.add_sub_cancel, ← hT_fac, hq,
      show 2 ^ t * (2 * q + 1) = 2 ^ t + 2 ^ (t + 1) * q by ring,
      Nat.ModEq, Nat.add_mul_mod_self_left]

/-! ### Relations among sets of `(T, k)`-good integers -/

/-- Propagation across `oddMultMod k T`: for `T < k` and an odd integer `1 < d` coprime to `a * b`,
`d ∈ tkGoodIntegers a b T k` if and only if `d ∈ tkGoodIntegers a b i k` for all
`i ∈ oddMultMod k T`. -/
theorem odd_mem_tkGoodIntegers_iff_forall_oddMultMod {a b : ℤ} {d T k : ℕ} (hd : 1 < d)
    (hd_odd : Odd d) (hcop : IsCoprime (d : ℤ) (a * b)) (hT : T < k) :
    d ∈ tkGoodIntegers a b T k ↔
      ∀ i ∈ oddMultMod k T, d ∈ tkGoodIntegers a b i k := by
  refine ⟨fun hd_mem i hi ↦ ?_, fun h ↦ h T (self_mem_oddMultMod hT)⟩
  have hk_pos : 0 < k := by omega
  have hi_lt : i < k := lt_of_mem_oddMultMod hi
  obtain ⟨r, rfl⟩ := (mem_oddMultMod_iff hk_pos).mp hi
  obtain ⟨α, hα_pos, hα_all, hT_two, hT_odd⟩ :=
    (odd_mem_tkGoodIntegers_iff hd hd_odd hcop hT).mp hd_mem
  refine (odd_mem_tkGoodIntegers_iff hd hd_odd hcop hi_lt).mpr ⟨α, hα_pos, hα_all, ?_, ?_⟩
  · set m₂ := 2 ^ min α (padicValNat 2 k)
    have hm₂_dvd_k : m₂ ∣ k := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine (Nat.pow_dvd_pow 2 (min_le_right α (padicValNat 2 k))).trans ?_
      rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 k
    have hi_mod : ((2 * r + 1) * T) % k ≡ (2 * r + 1) * T [MOD m₂] :=
      (Nat.mod_modEq ((2 * r + 1) * T) k).of_dvd hm₂_dvd_k
    have hmul_mod : (2 * r + 1) * T ≡ (2 * r + 1) * 2 ^ (α - 1) [MOD m₂] :=
      hT_two.mul_left (2 * r + 1)
    have hpow_eq : (2 * r + 1) * 2 ^ (α - 1) = 2 ^ (α - 1) + 2 ^ α * r := by
      rcases α with _ | m; · omega
      simp only [Nat.add_sub_cancel, pow_succ']; ring
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (min_le_left α (padicValNat 2 k))
    have hrhs_mod : (2 * r + 1) * 2 ^ (α - 1) ≡ 2 ^ (α - 1) [MOD m₂] := by
      change (2 * r + 1) * 2 ^ (α - 1) ≡ 2 ^ (α - 1) [MOD 2 ^ min α (padicValNat 2 k)]
      rw [hpow_eq, hc, mul_assoc, Nat.ModEq, Nat.add_mul_mod_self_left]
    exact (hi_mod.trans hmul_mod).trans hrhs_mod
  · set g := Nat.gcd (k / 2 ^ padicValNat 2 k) (primePowerOrderLcm a b d / 2 ^ α)
    have hvk_dvd : 2 ^ padicValNat 2 k ∣ k := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 k
    have hg_dvd_k : g ∣ k :=
      (Nat.gcd_dvd_left _ _).trans ⟨2 ^ padicValNat 2 k, (Nat.div_mul_cancel hvk_dvd).symm⟩
    have hi_mod : ((2 * r + 1) * T) % k ≡ (2 * r + 1) * T [MOD g] :=
      (Nat.mod_modEq ((2 * r + 1) * T) k).of_dvd hg_dvd_k
    exact Nat.modEq_zero_iff_dvd.mp
      (hi_mod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hT_odd _)))

private lemma oddTkGoodIntegers_subset_of_mem_oddMultMod {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b) {T k i : ℕ} (hT : T < k) (hi : i ∈ oddMultMod k T) :
    oddTkGoodIntegers a b T k ⊆ oddTkGoodIntegers a b i k := by
  intro d hd
  rw [mem_oddTkGoodIntegers_iff] at hd ⊢
  obtain ⟨hd_mem, hd_odd⟩ := hd
  refine ⟨?_, hd_odd⟩
  rcases eq_or_lt_of_le (show 1 ≤ d from Odd.pos hd_odd) with hd1 | hd_gt1
  · rw [← hd1]; exact one_mem_tkGoodIntegers a b i k
  · have hcop := isCoprime_of_mem_tkGoodIntegers ha hb hab hT hd_mem
    exact (odd_mem_tkGoodIntegers_iff_forall_oddMultMod hd_gt1 hd_odd hcop hT).mp hd_mem i hi

/-- Shift identity at `T = 0`: `tkGoodIntegers a b 0 k = tkGoodIntegers a b k k`. -/
theorem tkGoodIntegers_zero_eq_self (a b : ℤ) (k : ℕ) :
    tkGoodIntegers a b 0 k = tkGoodIntegers a b k k := by
  ext d
  simp only [mem_tkGoodIntegers_iff, add_zero, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨s, hs_pos, hdvd⟩
    refine ⟨3 * s - 1, by omega, ?_⟩
    have hexp : k * (3 * s - 1) + k = 3 * (k * s) := by
      have h1 : 3 * s - 1 + 1 = 3 * s := by omega
      calc k * (3 * s - 1) + k = k * (3 * s - 1 + 1) := by ring
        _ = k * (3 * s) := by rw [h1]
        _ = 3 * (k * s) := by ring
    have hcube : a ^ (3 * (k * s)) + b ^ (3 * (k * s)) =
        (a ^ (k * s) + b ^ (k * s)) *
          ((a ^ (k * s)) ^ 2 - a ^ (k * s) * b ^ (k * s) + (b ^ (k * s)) ^ 2) := by
      rw [mul_comm 3 (k * s), pow_mul, pow_mul]; ring
    rw [hexp, hcube]
    exact dvd_mul_of_dvd_left hdvd _
  · rintro ⟨s, _, hdvd⟩
    exact ⟨s + 1, by omega, by simpa [Nat.mul_add, mul_one] using hdvd⟩

/-- Reflection symmetry of odd `(T, k)`-good integers: for nonzero coprime `a` and `b` and `T < k`,
`oddTkGoodIntegers a b T k = oddTkGoodIntegers a b (k - T) k`. -/
theorem oddTkGoodIntegers_sub_self {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    {T k : ℕ} (hT : T < k) :
    oddTkGoodIntegers a b T k = oddTkGoodIntegers a b (k - T) k := by
  rcases eq_or_ne T 0 with rfl | hT0
  · ext d; simp [tkGoodIntegers_zero_eq_self]
  · have hkT : k - T < k := by omega
    refine Set.Subset.antisymm ?_ ?_
    · refine oddTkGoodIntegers_subset_of_mem_oddMultMod ha hb hab hT ?_
      rw [oddMultMod_sub_self hT]
      exact self_mem_oddMultMod hkT
    · refine oddTkGoodIntegers_subset_of_mem_oddMultMod ha hb hab hkT ?_
      rw [← oddMultMod_sub_self hT]
      exact self_mem_oddMultMod hT

/-- For nonzero coprime integers `a` and `b`, `T < k`, and odd `k`, every odd `(T, k)`-good integer
is also `(0, k)`-good. -/
theorem oddTkGoodIntegers_subset_zero_of_odd {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b) {T k : ℕ} (hT : T < k) (hk_odd : Odd k) :
    oddTkGoodIntegers a b T k ⊆ oddTkGoodIntegers a b 0 k := by
  have hdiv_odd : Odd (k / Nat.gcd T k) :=
    hk_odd.of_dvd_nat ⟨Nat.gcd T k, (Nat.div_mul_cancel (Nat.gcd_dvd_right T k)).symm⟩
  refine oddTkGoodIntegers_subset_of_mem_oddMultMod ha hb hab hT ?_
  rw [oddMultMod_of_odd_div_gcd hT hdiv_odd, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (Odd.pos hdiv_odd), by simp⟩

/-- For an odd prime `ℓ` and `0 < T < ℓ`, `oddMultMod ℓ T` is the full residue set
`Finset.range ℓ`. -/
theorem oddMultMod_eq_range_of_prime {ℓ T : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hT_pos : 0 < T) (hT_lt : T < ℓ) :
    oddMultMod ℓ T = Finset.range ℓ := by
  have hgcd : Nat.gcd T ℓ = 1 :=
    (hℓ.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hT_pos hT_lt)).symm.gcd_eq_one
  have hcard : (oddMultMod ℓ T).card = ℓ := by
    have hodd : Odd (ℓ / Nat.gcd T ℓ) := by simpa [hgcd] using hℓ_odd
    simpa [hgcd] using card_oddMultMod_of_odd_div_gcd hT_lt hodd
  exact Finset.eq_of_subset_of_card_le
    (fun x hx ↦ Finset.mem_range.mpr (lt_of_mem_oddMultMod hx))
    (by simp [hcard])

/-- For nonzero coprime integers `a` and `b`, an odd prime `ℓ`, and `0 < T₁ < ℓ`, `0 < T₂ < ℓ`,
the sets of odd `(T₁, ℓ)`-good and odd `(T₂, ℓ)`-good integers coincide. -/
theorem oddTkGoodIntegers_eq_of_prime {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    {ℓ T₁ T₂ : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hT₁_pos : 0 < T₁) (hT₁_lt : T₁ < ℓ) (hT₂_pos : 0 < T₂) (hT₂_lt : T₂ < ℓ) :
    oddTkGoodIntegers a b T₁ ℓ = oddTkGoodIntegers a b T₂ ℓ := by
  refine Set.Subset.antisymm ?_ ?_
  · refine oddTkGoodIntegers_subset_of_mem_oddMultMod ha hb hab hT₁_lt ?_
    rw [oddMultMod_eq_range_of_prime hℓ hℓ_odd hT₁_pos hT₁_lt]
    exact Finset.mem_range.mpr hT₂_lt
  · refine oddTkGoodIntegers_subset_of_mem_oddMultMod ha hb hab hT₂_lt ?_
    rw [oddMultMod_eq_range_of_prime hℓ hℓ_odd hT₂_pos hT₂_lt]
    exact Finset.mem_range.mpr hT₁_lt

/-- For nonzero coprime integers `a` and `b`, an odd prime `ℓ`, and `0 < T < ℓ`, every odd
`(T, ℓ)`-good integer belongs to `oddTkGoodIntegers a b 0 ℓ`. -/
theorem oddTkGoodIntegers_subset_zero_of_prime {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b) {ℓ T : ℕ} (hℓ_odd : Odd ℓ) (hT_lt : T < ℓ) :
    oddTkGoodIntegers a b T ℓ ⊆ oddTkGoodIntegers a b 0 ℓ :=
  oddTkGoodIntegers_subset_zero_of_odd ha hb hab hT_lt hℓ_odd

/-- Concrete witness illustrating the exponent-parity restriction for even moduli: the odd part
`1` belongs to both `oddTkGoodIntegers 3 1 1 2` and `oddTkGoodIntegers 3 1 0 2`, while `4` belongs
to `tkGoodIntegers 3 1 1 2` (`4 ∣ 3 ^ 3 + 1`) but not to `tkGoodIntegers 3 1 0 2` (since `2 * s` is
even for every `s`). -/
theorem four_mem_tkGoodIntegers_one_two_and_not_zero_two :
    1 ∈ oddTkGoodIntegers 3 1 1 2 ∧
      1 ∈ oddTkGoodIntegers 3 1 0 2 ∧
      4 ∈ tkGoodIntegers 3 1 1 2 ∧
      4 ∉ tkGoodIntegers 3 1 0 2 := by
  refine ⟨mem_oddTkGoodIntegers_iff.mpr ⟨one_mem_tkGoodIntegers 3 1 1 2, odd_one⟩,
    mem_oddTkGoodIntegers_iff.mpr ⟨one_mem_tkGoodIntegers 3 1 0 2, odd_one⟩,
    mem_tkGoodIntegers_iff.mpr ⟨by decide, 1, Nat.one_pos, by norm_num⟩, ?_⟩
  change 2 ^ 2 ∉ tkGoodIntegers 3 1 0 2
  rw [two_pow_mem_tkGoodIntegers_iff (by decide) (by decide) (le_refl 2)]
  rintro ⟨-, s, -, hodd⟩
  exact Nat.not_odd_iff_even.mpr (even_two_mul s) (by simpa using hodd)

end Papers.arxiv_2605_27933
