module

public import Mathlib.NumberTheory.SumTwoSquares

/-!
# Canonical Definitions for Pan and Zhang's Theorem on $a^2 + b^2 + 2^{c^2}$

This module sets up the core number-theoretic objects, predicates, counting functions, and
elementary API lemmas used in the formalization of Xiangyu Wang's *A Short Proof of a Theorem of
Pan and Zhang* (`main.tex`, `arXiv:2609.37508`):

1. **Sums of two squares**: the predicate `Papers.arxiv_2609_37508.IsSumTwoSquares`, its
   `DecidablePred` instance, closure under multiplication and squaring, Fermat's prime criterion,
   the prime-factorization characterizations
   `Papers.arxiv_2609_37508.isSumTwoSquares_iff_primeFactors` and
   `Papers.arxiv_2609_37508.isSumTwoSquares_iff_factorization`, negative witnesses (`3`, `6`, `7`),
   the set `Papers.arxiv_2609_37508.sumTwoSquaresSet`, and the counting function
   `Papers.arxiv_2609_37508.sumTwoSquaresCount`.
2. **Multiplicative order of `2` modulo odd integers**: `Papers.arxiv_2609_37508.ordTwo`,
   positivity for odd moduli, the divisibility equivalence `d ∣ 2 ^ m - 1 ↔ ordTwo d ∣ m`,
   small-modulus evaluations (`1`, `3`, `5`, `7`), the divisibility product
   `Papers.arxiv_2609_37508.ordTwoBound` (`N_T`), the filtered divisor finset
   `Papers.arxiv_2609_37508.ordTwoSmallFinset`, and its reciprocal sum
   `Papers.arxiv_2609_37508.ordTwoSmallSum` (`A(T)`).
3. **Pan–Zhang representation counts and exponent differences**: the finite representation set
   `Papers.arxiv_2609_37508.panZhangRepFinset`, representation count
   `Papers.arxiv_2609_37508.panZhangRepCount` (`r(n)`), image set
   `Papers.arxiv_2609_37508.panZhangImageSet`, positive-count function
   `Papers.arxiv_2609_37508.panZhangCount` (`B(x)`), and the exponent-difference multiplicity
   `Papers.arxiv_2609_37508.expDiffCount` (`ν(m)`).

## Main declarations

* `Papers.arxiv_2609_37508.IsSumTwoSquares`, `Papers.arxiv_2609_37508.isSumTwoSquares_def`,
  `Papers.arxiv_2609_37508.isSumTwoSquares_iff_eq_sq_add_sq`,
  `Papers.arxiv_2609_37508.instDecidablePredIsSumTwoSquares`,
  `Papers.arxiv_2609_37508.isSumTwoSquares_zero`, `Papers.arxiv_2609_37508.isSumTwoSquares_one`,
  `Papers.arxiv_2609_37508.isSumTwoSquares_two`, `Papers.arxiv_2609_37508.IsSumTwoSquares.mul`,
  `Papers.arxiv_2609_37508.IsSumTwoSquares.sq`, `Papers.arxiv_2609_37508.IsSumTwoSquares.of_prime`,
  `Papers.arxiv_2609_37508.isSumTwoSquares_iff_primeFactors`,
  `Papers.arxiv_2609_37508.isSumTwoSquares_iff_factorization`,
  `Papers.arxiv_2609_37508.not_isSumTwoSquares_three`,
  `Papers.arxiv_2609_37508.not_isSumTwoSquares_six`,
  `Papers.arxiv_2609_37508.not_isSumTwoSquares_seven`.
* `Papers.arxiv_2609_37508.sumTwoSquaresSet`, `Papers.arxiv_2609_37508.mem_sumTwoSquaresSet_iff`,
  `Papers.arxiv_2609_37508.sumTwoSquaresCount`, `Papers.arxiv_2609_37508.sumTwoSquaresCount_def`,
  `Papers.arxiv_2609_37508.sumTwoSquaresCount_of_lt_one`,
  `Papers.arxiv_2609_37508.sumTwoSquaresCount_mono`,
  `Papers.arxiv_2609_37508.sumTwoSquaresCount_three`.
* `Papers.arxiv_2609_37508.ordTwo`, `Papers.arxiv_2609_37508.ordTwo_def`,
  `Papers.arxiv_2609_37508.ordTwo_one`, `Papers.arxiv_2609_37508.ordTwo_pos_of_odd`,
  `Papers.arxiv_2609_37508.dvd_two_pow_sub_one_iff_ordTwo_dvd`,
  `Papers.arxiv_2609_37508.ordTwo_dvd_two_pow_sub_one`, `Papers.arxiv_2609_37508.ordTwo_three`,
  `Papers.arxiv_2609_37508.ordTwo_five`, `Papers.arxiv_2609_37508.ordTwo_seven`.
* `Papers.arxiv_2609_37508.ordTwoBound`, `Papers.arxiv_2609_37508.ordTwoBound_def`,
  `Papers.arxiv_2609_37508.ordTwoBound_pos`, `Papers.arxiv_2609_37508.ordTwoSmallFinset`,
  `Papers.arxiv_2609_37508.mem_ordTwoSmallFinset_iff`, `Papers.arxiv_2609_37508.ordTwoSmallSum`,
  `Papers.arxiv_2609_37508.ordTwoSmallSum_def`, `Papers.arxiv_2609_37508.ordTwoSmallSum_nonneg`,
  `Papers.arxiv_2609_37508.ordTwoSmallSum_eq_zero_of_lt_one`,
  `Papers.arxiv_2609_37508.ordTwoSmallSum_one`, `Papers.arxiv_2609_37508.ordTwoSmallSum_mono`.
* `Papers.arxiv_2609_37508.panZhangRepFinset`, `Papers.arxiv_2609_37508.panZhangRepFinset_def`,
  `Papers.arxiv_2609_37508.mem_panZhangRepFinset_iff`, `Papers.arxiv_2609_37508.panZhangRepCount`,
  `Papers.arxiv_2609_37508.panZhangRepCount_def`, `Papers.arxiv_2609_37508.panZhangRepCount_zero`,
  `Papers.arxiv_2609_37508.panZhangRepCount_one`, `Papers.arxiv_2609_37508.panZhangImageSet`,
  `Papers.arxiv_2609_37508.mem_panZhangImageSet_iff`,
  `Papers.arxiv_2609_37508.panZhangRepCount_pos_iff`, `Papers.arxiv_2609_37508.panZhangCount`,
  `Papers.arxiv_2609_37508.panZhangCount_def`,
  `Papers.arxiv_2609_37508.panZhangCount_eq_card_panZhangImageSet`,
  `Papers.arxiv_2609_37508.panZhangCount_eq_ncard_inter`,
  `Papers.arxiv_2609_37508.panZhangCount_eq_ncard_le`,
  `Papers.arxiv_2609_37508.panZhangCount_eq_zero_of_lt_one`,
  `Papers.arxiv_2609_37508.panZhangCount_mono`,
  `Papers.arxiv_2609_37508.zero_notMem_panZhangImageSet`.
* `Papers.arxiv_2609_37508.expDiffCount`, `Papers.arxiv_2609_37508.expDiffCount_def`,
  `Papers.arxiv_2609_37508.expDiffCount_zero`.

## Source correspondence

Corresponds to `main.tex`:

* Section 1: `Papers.arxiv_2609_37508.IsSumTwoSquares`,
  `Papers.arxiv_2609_37508.sumTwoSquaresSet`, `Papers.arxiv_2609_37508.sumTwoSquaresCount`,
  `Papers.arxiv_2609_37508.panZhangRepCount`, `Papers.arxiv_2609_37508.panZhangImageSet`,
  `Papers.arxiv_2609_37508.ordTwo`.
* Section 2 (Lemma 2.2): `Papers.arxiv_2609_37508.ordTwo`, `Papers.arxiv_2609_37508.ordTwoBound`,
  `Papers.arxiv_2609_37508.ordTwoSmallFinset`, `Papers.arxiv_2609_37508.ordTwoSmallSum`.
* Section 3: `Papers.arxiv_2609_37508.panZhangRepFinset`,
  `Papers.arxiv_2609_37508.panZhangRepCount`, `Papers.arxiv_2609_37508.panZhangCount`,
  `Papers.arxiv_2609_37508.expDiffCount`.
-/

@[expose] public section

namespace Papers.arxiv_2609_37508

/-! ### Sums of two squares -/

/-- A natural number `n` is a sum of two squares if `n = a ^ 2 + b ^ 2` for some `a, b : ℕ`. -/
def IsSumTwoSquares (n : ℕ) : Prop :=
  ∃ a b : ℕ, n = a ^ 2 + b ^ 2

/-- Defining equality for `Papers.arxiv_2609_37508.IsSumTwoSquares`. -/
theorem isSumTwoSquares_def (n : ℕ) :
    IsSumTwoSquares n = ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := rfl

/-- Characterization of `Papers.arxiv_2609_37508.IsSumTwoSquares` as
`∃ a b : ℕ, n = a ^ 2 + b ^ 2`. -/
@[simp, grind =]
theorem isSumTwoSquares_iff_eq_sq_add_sq {n : ℕ} :
    IsSumTwoSquares n ↔ ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := Iff.rfl

/-- Decidability of `Papers.arxiv_2609_37508.IsSumTwoSquares` via Mathlib's decidable two-square
predicate. -/
instance instDecidablePredIsSumTwoSquares : DecidablePred IsSumTwoSquares :=
  fun _ ↦ decidable_of_iff' _ isSumTwoSquares_iff_eq_sq_add_sq

/-- `0` is a sum of two squares (`0 = 0 ^ 2 + 0 ^ 2`). -/
theorem isSumTwoSquares_zero : IsSumTwoSquares 0 :=
  ⟨0, 0, rfl⟩

/-- `1` is a sum of two squares (`1 = 1 ^ 2 + 0 ^ 2`). -/
theorem isSumTwoSquares_one : IsSumTwoSquares 1 :=
  ⟨1, 0, rfl⟩

/-- `2` is a sum of two squares (`2 = 1 ^ 2 + 1 ^ 2`). -/
theorem isSumTwoSquares_two : IsSumTwoSquares 2 :=
  ⟨1, 1, rfl⟩

/-- The product of two sums of two squares is a sum of two squares. -/
theorem IsSumTwoSquares.mul {m n : ℕ} (hm : IsSumTwoSquares m) (hn : IsSumTwoSquares n) :
    IsSumTwoSquares (m * n) := by
  rcases hm with ⟨a, b, rfl⟩
  rcases hn with ⟨c, d, rfl⟩
  exact Nat.sq_add_sq_mul rfl rfl

/-- Every square of a natural number is a sum of two squares. -/
theorem IsSumTwoSquares.sq (n : ℕ) : IsSumTwoSquares (n ^ 2) :=
  ⟨n, 0, by ring⟩

/-- Every prime `p` with `p % 4 ≠ 3` is a sum of two squares. -/
theorem IsSumTwoSquares.of_prime {p : ℕ} (hp : p.Prime) (hp4 : p % 4 ≠ 3) :
    IsSumTwoSquares p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq hp4
  exact ⟨a, b, hab.symm⟩

/-- A natural number `n` is a sum of two squares iff every prime factor `q ≡ 3 [MOD 4]` has
even `q`-adic valuation `padicValNat q n`. -/
theorem isSumTwoSquares_iff_primeFactors {n : ℕ} :
    IsSumTwoSquares n ↔ ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) :=
  isSumTwoSquares_iff_eq_sq_add_sq.trans Nat.eq_sq_add_sq_iff

/-- A natural number `n` is a sum of two squares iff every prime factor `q ≡ 3 [MOD 4]` has
even exponent `n.factorization q`. -/
theorem isSumTwoSquares_iff_factorization {n : ℕ} :
    IsSumTwoSquares n ↔ ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (n.factorization q) := by
  rw [isSumTwoSquares_iff_primeFactors]
  refine forall₂_congr fun q hq ↦ ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  rw [Nat.padicValNat_def, Nat.factorization_def n hqp]

/-- `3` is not a sum of two squares. -/
theorem not_isSumTwoSquares_three : ¬ IsSumTwoSquares 3 := by
  rintro ⟨a, b, hab⟩
  have ha : a < 2 := by nlinarith
  have hb : b < 2 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

/-- `6` is not a sum of two squares. -/
theorem not_isSumTwoSquares_six : ¬ IsSumTwoSquares 6 := by
  rintro ⟨a, b, hab⟩
  have ha : a < 3 := by nlinarith
  have hb : b < 3 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

/-- `7` is not a sum of two squares. -/
theorem not_isSumTwoSquares_seven : ¬ IsSumTwoSquares 7 := by
  rintro ⟨a, b, hab⟩
  have ha : a < 3 := by nlinarith
  have hb : b < 3 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

/-- The set `𝒮 = {a ^ 2 + b ^ 2 : a, b ∈ ℕ}` of natural numbers representable as sums of two
squares. -/
def sumTwoSquaresSet : Set ℕ :=
  {n : ℕ | IsSumTwoSquares n}

/-- Membership in `Papers.arxiv_2609_37508.sumTwoSquaresSet` is equivalent to
`Papers.arxiv_2609_37508.IsSumTwoSquares`. -/
@[simp, grind =]
theorem mem_sumTwoSquaresSet_iff {n : ℕ} : n ∈ sumTwoSquaresSet ↔ IsSumTwoSquares n :=
  Iff.rfl

/-- The counting function `#{1 ≤ n ≤ x : n ∈ 𝒮}` for positive integers representable as sums of
two squares up to `x`. -/
noncomputable def sumTwoSquaresCount (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter IsSumTwoSquares).card

/-- Defining formula for `Papers.arxiv_2609_37508.sumTwoSquaresCount`. -/
theorem sumTwoSquaresCount_def (x : ℝ) :
    sumTwoSquaresCount x = ((Finset.Icc 1 ⌊x⌋₊).filter IsSumTwoSquares).card := rfl

/-- When `x < 1`, there are no positive sums of two squares up to `x`. -/
theorem sumTwoSquaresCount_of_lt_one {x : ℝ} (hx : x < 1) : sumTwoSquaresCount x = 0 := by
  simp [sumTwoSquaresCount_def, Nat.floor_eq_zero.mpr hx]

/-- `Papers.arxiv_2609_37508.sumTwoSquaresCount` is monotone on `ℝ`. -/
theorem sumTwoSquaresCount_mono : Monotone sumTwoSquaresCount := by
  intro x y hxy
  rw [sumTwoSquaresCount_def, sumTwoSquaresCount_def]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))

/-- Exact evaluation: there are `2` positive sums of two squares at most `3`
(namely `1` and `2`). -/
theorem sumTwoSquaresCount_three : sumTwoSquaresCount 3 = 2 := by
  rw [sumTwoSquaresCount_def]
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  rw [hfl]
  have hf : (Finset.Icc 1 3).filter IsSumTwoSquares = {1, 2} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hn1, hn3⟩, hns⟩
      have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hns not_isSumTwoSquares_three
    · rintro (rfl | rfl)
      · exact ⟨⟨by omega, by omega⟩, isSumTwoSquares_one⟩
      · exact ⟨⟨by omega, by omega⟩, isSumTwoSquares_two⟩
  rw [hf]
  decide

/-! ### Multiplicative order of 2 modulo odd integers -/

/-- The multiplicative order `s(d) = \mathrm{ord}_d(2)` of `2` modulo `d`. -/
noncomputable def ordTwo (d : ℕ) : ℕ :=
  orderOf (2 : ZMod d)

/-- Defining formula for `Papers.arxiv_2609_37508.ordTwo`. -/
theorem ordTwo_def (d : ℕ) : ordTwo d = orderOf (2 : ZMod d) := rfl

/-- Modulo `1`, the multiplicative order of `2` is `1`. -/
@[simp, grind =]
theorem ordTwo_one : ordTwo 1 = 1 := by
  rw [ordTwo_def]
  exact Subsingleton.orderOf_eq _

private lemma isUnit_two_zmod_of_odd {d : ℕ} (hd : Odd d) : IsUnit (2 : ZMod d) := by
  simpa only [Nat.cast_ofNat] using
    (ZMod.isUnit_iff_coprime 2 d).mpr (Nat.coprime_two_left.mpr hd)

/-- For every odd natural number `d`, `2` has positive multiplicative order modulo `d`. -/
theorem ordTwo_pos_of_odd {d : ℕ} (hd : Odd d) : 0 < ordTwo d := by
  have : NeZero d := ⟨hd.pos.ne'⟩
  obtain ⟨u, hu⟩ := isUnit_two_zmod_of_odd hd
  rw [ordTwo_def, ← hu, orderOf_units]
  exact orderOf_pos u

/-- For odd `d`, `d ∣ 2 ^ m - 1` holds if and only if `Papers.arxiv_2609_37508.ordTwo d ∣ m`. -/
theorem dvd_two_pow_sub_one_iff_ordTwo_dvd {d : ℕ} (hd : Odd d) {m : ℕ} :
    d ∣ 2 ^ m - 1 ↔ ordTwo d ∣ m := by
  obtain ⟨u, hu⟩ := isUnit_two_zmod_of_odd hd
  have hcast : ((2 ^ m - 1 : ℕ) : ZMod d) = (2 : ZMod d) ^ m - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [ordTwo_def, ← hu, orderOf_units, orderOf_dvd_iff_pow_eq_one, ← Units.val_inj,
    Units.val_pow_eq_pow_val, Units.val_one, hu, ← sub_eq_zero, ← hcast, ZMod.natCast_eq_zero_iff]

/-- Every odd `d` divides `2 ^ (Papers.arxiv_2609_37508.ordTwo d) - 1`. -/
theorem ordTwo_dvd_two_pow_sub_one {d : ℕ} (hd : Odd d) : d ∣ 2 ^ ordTwo d - 1 :=
  (dvd_two_pow_sub_one_iff_ordTwo_dvd hd).mpr dvd_rfl

/-- Concrete evaluation: `Papers.arxiv_2609_37508.ordTwo 3 = 2`. -/
theorem ordTwo_three : ordTwo 3 = 2 := by
  rw [ordTwo_def, orderOf_eq_iff (by decide)]
  decide

/-- Concrete evaluation: `Papers.arxiv_2609_37508.ordTwo 5 = 4`. -/
theorem ordTwo_five : ordTwo 5 = 4 := by
  rw [ordTwo_def, orderOf_eq_iff (by decide)]
  decide

/-- Concrete evaluation: `Papers.arxiv_2609_37508.ordTwo 7 = 3`. -/
theorem ordTwo_seven : ordTwo 7 = 3 := by
  rw [ordTwo_def, orderOf_eq_iff (by decide)]
  decide

/-! ### Divisibility product and reciprocal sum of small-order odd moduli -/

/-- The product `N_T = ∏_{1 ≤ j ≤ T} (2 ^ j - 1)` divisible by every odd `d` with
`Papers.arxiv_2609_37508.ordTwo d ≤ T`. -/
noncomputable def ordTwoBound (T : ℝ) : ℕ :=
  ∏ j ∈ Finset.Icc 1 ⌊T⌋₊, (2 ^ j - 1)

/-- Defining formula for `Papers.arxiv_2609_37508.ordTwoBound`. -/
theorem ordTwoBound_def (T : ℝ) :
    ordTwoBound T = ∏ j ∈ Finset.Icc 1 ⌊T⌋₊, (2 ^ j - 1) := rfl

/-- The product `Papers.arxiv_2609_37508.ordTwoBound T` is strictly positive for every `T : ℝ`. -/
theorem ordTwoBound_pos (T : ℝ) : 0 < ordTwoBound T := by
  rw [ordTwoBound_def]
  refine Finset.prod_pos fun j hj ↦ Nat.sub_pos_of_lt ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  exact Nat.one_lt_two_pow (by omega)

/-- The finite set of odd positive integers `d` satisfying
`Papers.arxiv_2609_37508.ordTwo d ≤ T`. -/
noncomputable def ordTwoSmallFinset (T : ℝ) : Finset ℕ := by
  classical exact (ordTwoBound T).divisors.filter fun d ↦ Odd d ∧ (ordTwo d : ℝ) ≤ T

/-- Membership in `Papers.arxiv_2609_37508.ordTwoSmallFinset T` characterizes all odd `d` with
`Papers.arxiv_2609_37508.ordTwo d ≤ T`. -/
@[simp, grind =]
theorem mem_ordTwoSmallFinset_iff {T : ℝ} {d : ℕ} :
    d ∈ ordTwoSmallFinset T ↔ Odd d ∧ (ordTwo d : ℝ) ≤ T := by
  classical
  rw [ordTwoSmallFinset, Finset.mem_filter, Nat.mem_divisors]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hd, hle⟩ ↦ ⟨⟨?_, (ordTwoBound_pos T).ne'⟩, hd, hle⟩⟩
  have hpos : 1 ≤ ordTwo d := ordTwo_pos_of_odd hd
  have hfl : ordTwo d ≤ ⌊T⌋₊ := Nat.le_floor hle
  have hmem : ordTwo d ∈ Finset.Icc 1 ⌊T⌋₊ := Finset.mem_Icc.mpr ⟨hpos, hfl⟩
  exact dvd_trans (ordTwo_dvd_two_pow_sub_one hd)
    (Finset.dvd_prod_of_mem (fun j ↦ 2 ^ j - 1) hmem)

/-- The reciprocal sum `A(T) = ∑_{d odd, ordTwo d ≤ T} 1 / d`. -/
noncomputable def ordTwoSmallSum (T : ℝ) : ℝ :=
  ∑ d ∈ ordTwoSmallFinset T, (d : ℝ)⁻¹

/-- Defining formula for `Papers.arxiv_2609_37508.ordTwoSmallSum`. -/
theorem ordTwoSmallSum_def (T : ℝ) :
    ordTwoSmallSum T = ∑ d ∈ ordTwoSmallFinset T, (d : ℝ)⁻¹ := rfl

/-- `Papers.arxiv_2609_37508.ordTwoSmallSum T` is nonnegative for every `T : ℝ`. -/
theorem ordTwoSmallSum_nonneg (T : ℝ) : 0 ≤ ordTwoSmallSum T := by
  rw [ordTwoSmallSum_def]
  exact Finset.sum_nonneg fun d _ ↦ by positivity

/-- When `T < 1`, there are no odd integers with `Papers.arxiv_2609_37508.ordTwo d ≤ T`, so
`ordTwoSmallSum T = 0`. -/
theorem ordTwoSmallSum_eq_zero_of_lt_one {T : ℝ} (hT : T < 1) : ordTwoSmallSum T = 0 := by
  have hempty : ordTwoSmallFinset T = ∅ := by
    ext d
    simp only [mem_ordTwoSmallFinset_iff, Finset.notMem_empty, iff_false, not_and, not_le]
    intro hd
    have h1 : (1 : ℝ) ≤ (ordTwo d : ℝ) := by exact_mod_cast ordTwo_pos_of_odd hd
    exact hT.trans_le h1
  rw [ordTwoSmallSum_def, hempty, Finset.sum_empty]

/-- Exact evaluation: `Papers.arxiv_2609_37508.ordTwoSmallSum 1 = 1`
(coming solely from `d = 1`). -/
theorem ordTwoSmallSum_one : ordTwoSmallSum 1 = 1 := by
  have hsingleton : ordTwoSmallFinset 1 = {1} := by
    ext d
    simp only [mem_ordTwoSmallFinset_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, hle⟩
      have hord1 : ordTwo d ≤ 1 := by exact_mod_cast hle
      have hordpos : 0 < ordTwo d := ordTwo_pos_of_odd hd
      have hord : ordTwo d = 1 := by omega
      have hdvd : d ∣ 2 ^ 1 - 1 := hord ▸ ordTwo_dvd_two_pow_sub_one hd
      exact Nat.dvd_one.mp hdvd
    · rintro rfl
      simp only [odd_one, ordTwo_one, Nat.cast_one, le_refl, and_self]
  rw [ordTwoSmallSum_def, hsingleton, Finset.sum_singleton]
  norm_num

/-- `Papers.arxiv_2609_37508.ordTwoSmallSum` is monotone on `ℝ`. -/
theorem ordTwoSmallSum_mono : Monotone ordTwoSmallSum := by
  intro T₁ T₂ hT
  rw [ordTwoSmallSum_def, ordTwoSmallSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ ↦ by positivity
  intro d hd
  rw [mem_ordTwoSmallFinset_iff] at hd ⊢
  exact ⟨hd.1, hd.2.trans hT⟩

/-! ### Pan–Zhang representations and counting functions -/

/-- The finite set of representation pairs `(m, c)` with `m ∈ 𝒮` and `m + 2 ^ (c ^ 2) = n`. -/
def panZhangRepFinset (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun p ↦ IsSumTwoSquares p.1 ∧ p.1 + 2 ^ (p.2 ^ 2) = n)

/-- Defining formula for `Papers.arxiv_2609_37508.panZhangRepFinset`. -/
theorem panZhangRepFinset_def (n : ℕ) :
    panZhangRepFinset n =
      ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
        (fun p ↦ IsSumTwoSquares p.1 ∧ p.1 + 2 ^ (p.2 ^ 2) = n) := rfl

/-- Membership in `Papers.arxiv_2609_37508.panZhangRepFinset n` characterizes pairs `(m, c)` with
`IsSumTwoSquares m` and `m + 2 ^ (c ^ 2) = n`. -/
@[simp, grind =]
theorem mem_panZhangRepFinset_iff {n m c : ℕ} :
    (m, c) ∈ panZhangRepFinset n ↔ IsSumTwoSquares m ∧ m + 2 ^ (c ^ 2) = n := by
  rw [panZhangRepFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_range]
  dsimp only
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hm, hsum⟩ ↦ ⟨⟨?_, ?_⟩, hm, hsum⟩⟩
  · have hpos : 0 < 2 ^ (c ^ 2) := Nat.two_pow_pos _
    linarith
  · have hc_sq : c ≤ c ^ 2 := by
      cases c with
      | zero => simp
      | succ k => nlinarith
    have hc_pow : c ^ 2 < 2 ^ (c ^ 2) := Nat.lt_two_pow_self
    linarith

/-- The representation count `r(n) = #{(m, c) : n = m + 2 ^ (c ^ 2), m ∈ 𝒮, c ≥ 0}`. -/
def panZhangRepCount (n : ℕ) : ℕ :=
  (panZhangRepFinset n).card

/-- Defining formula for `Papers.arxiv_2609_37508.panZhangRepCount`. -/
theorem panZhangRepCount_def (n : ℕ) :
    panZhangRepCount n = (panZhangRepFinset n).card := rfl

/-- `0` has no representation of the form `a ^ 2 + b ^ 2 + 2 ^ (c ^ 2)`. -/
theorem panZhangRepCount_zero : panZhangRepCount 0 = 0 := by
  rw [panZhangRepCount_def, panZhangRepFinset_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro p _
  rintro ⟨_, hsum⟩
  have hpos : 0 < 2 ^ (p.2 ^ 2) := Nat.two_pow_pos _
  omega

/-- `1` has a unique representation `1 = 0 + 2 ^ (0 ^ 2)`. -/
theorem panZhangRepCount_one : panZhangRepCount 1 = 1 := by
  have hsingleton : panZhangRepFinset 1 = {(0, 0)} := by
    ext ⟨m, c⟩
    simp only [mem_panZhangRepFinset_iff, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hsum⟩
      have hpos : 1 ≤ 2 ^ (c ^ 2) := Nat.one_le_two_pow
      have hm0 : m = 0 := by omega
      have hpow1 : 2 ^ (c ^ 2) = 1 := by omega
      have hc0 : c = 0 := by
        by_contra hne
        have hcsq : 1 ≤ c ^ 2 := Nat.one_le_pow 2 c (Nat.pos_of_ne_zero hne)
        have h2 : 2 ≤ 2 ^ (c ^ 2) := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hcsq
        omega
      exact ⟨hm0, hc0⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨isSumTwoSquares_zero, by norm_num⟩
  rw [panZhangRepCount_def, hsingleton, Finset.card_singleton]

/-- The image set `{a ^ 2 + b ^ 2 + 2 ^ (c ^ 2) : a, b, c ∈ ℕ}`. -/
def panZhangImageSet : Set ℕ :=
  {n : ℕ | ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + 2 ^ (c ^ 2)}

/-- Membership characterization for `Papers.arxiv_2609_37508.panZhangImageSet`. -/
@[simp, grind =]
theorem mem_panZhangImageSet_iff {n : ℕ} :
    n ∈ panZhangImageSet ↔ ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + 2 ^ (c ^ 2) :=
  Iff.rfl

/-- `0` does not belong to `Papers.arxiv_2609_37508.panZhangImageSet`. -/
theorem zero_notMem_panZhangImageSet : 0 ∉ panZhangImageSet := by
  rintro ⟨a, b, c, h⟩
  have hpos : 0 < 2 ^ (c ^ 2) := Nat.two_pow_pos _
  omega

/-- A natural number belongs to `Papers.arxiv_2609_37508.panZhangImageSet` if and only if its
representation count `Papers.arxiv_2609_37508.panZhangRepCount n` is positive. -/
theorem panZhangRepCount_pos_iff {n : ℕ} :
    0 < panZhangRepCount n ↔ n ∈ panZhangImageSet := by
  rw [panZhangRepCount_def, Finset.card_pos, mem_panZhangImageSet_iff]
  constructor
  · rintro ⟨⟨m, c⟩, hmem⟩
    obtain ⟨⟨a, b, rfl⟩, hsum⟩ := (mem_panZhangRepFinset_iff).mp hmem
    exact ⟨a, b, c, hsum.symm⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨(a ^ 2 + b ^ 2, c), mem_panZhangRepFinset_iff.mpr ⟨⟨a, b, rfl⟩, rfl⟩⟩

/-- The counting function `B(x) = #{1 ≤ n ≤ x : r(n) > 0}`. -/
noncomputable def panZhangCount (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 0 < panZhangRepCount n)).card

/-- Defining formula for `Papers.arxiv_2609_37508.panZhangCount`. -/
theorem panZhangCount_def (x : ℝ) :
    panZhangCount x = ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 0 < panZhangRepCount n)).card := rfl

/-- `Papers.arxiv_2609_37508.panZhangCount x` equals the `Set.ncard` of positive integers at most
`x` in `Papers.arxiv_2609_37508.panZhangImageSet`. -/
theorem panZhangCount_eq_card_panZhangImageSet (x : ℝ) :
    panZhangCount x = Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ x ∧ n ∈ panZhangImageSet} := by
  have hset :
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 0 < panZhangRepCount n) : Finset ℕ) : Set ℕ) =
        {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ x ∧ n ∈ panZhangImageSet} := by
    ext n
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq,
      panZhangRepCount_pos_iff]
    constructor
    · rintro ⟨⟨hn1, hnfl⟩, hmem⟩
      refine ⟨hn1, ?_, hmem⟩
      have hx0 : 0 ≤ x := by
        by_contra hxneg
        have hfl0 : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hxneg)
        omega
      exact (Nat.le_floor_iff hx0).mp hnfl
    · rintro ⟨hn1, hnx, hmem⟩
      have hx0 : 0 ≤ x := (Nat.cast_nonneg n).trans hnx
      exact ⟨⟨hn1, (Nat.le_floor_iff hx0).mpr hnx⟩, hmem⟩
  rw [panZhangCount_def, ← Set.ncard_coe_finset, hset]

/-- `Papers.arxiv_2609_37508.panZhangCount x` equals
`Set.ncard (panZhangImageSet ∩ Set.Icc 1 ⌊x⌋₊)`. -/
theorem panZhangCount_eq_ncard_inter (x : ℝ) :
    panZhangCount x = Set.ncard (panZhangImageSet ∩ Set.Icc 1 ⌊x⌋₊) := by
  have hset :
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 0 < panZhangRepCount n) : Finset ℕ) : Set ℕ) =
        panZhangImageSet ∩ Set.Icc 1 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff,
      Set.mem_Icc, panZhangRepCount_pos_iff, and_comm]
  rw [panZhangCount_def, ← Set.ncard_coe_finset, hset]

/-- `Papers.arxiv_2609_37508.panZhangCount x` equals
`Set.ncard {n : ℕ | (n : ℝ) ≤ x ∧ n ∈ panZhangImageSet}`. -/
theorem panZhangCount_eq_ncard_le (x : ℝ) :
    panZhangCount x = Set.ncard {n : ℕ | (n : ℝ) ≤ x ∧ n ∈ panZhangImageSet} := by
  rw [panZhangCount_eq_card_panZhangImageSet]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, hnx, hmem⟩ ↦ ⟨hnx, hmem⟩, fun ⟨hnx, hmem⟩ ↦ ?_⟩
  have hne : n ≠ 0 := fun h0 ↦ zero_notMem_panZhangImageSet (h0 ▸ hmem)
  exact ⟨Nat.pos_of_ne_zero hne, hnx, hmem⟩

/-- When `x < 1`, `Papers.arxiv_2609_37508.panZhangCount x = 0`. -/
theorem panZhangCount_eq_zero_of_lt_one {x : ℝ} (hx : x < 1) : panZhangCount x = 0 := by
  simp [panZhangCount_def, Nat.floor_eq_zero.mpr hx]

/-- `Papers.arxiv_2609_37508.panZhangCount` is monotone on `ℝ`. -/
theorem panZhangCount_mono : Monotone panZhangCount := by
  intro x y hxy
  rw [panZhangCount_def, panZhangCount_def]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))

/-! ### Exponent-difference multiplicity -/

/-- The multiplicity `ν(m) = #{(c₁, c₂) : 0 ≤ c₁ < c₂ ≤ C, c₂ ^ 2 - c₁ ^ 2 = m}` of an exponent
difference up to cutoff `C`. -/
def expDiffCount (C m : ℕ) : ℕ :=
  (((Finset.range (C + 1)) ×ˢ (Finset.range (C + 1))).filter
    (fun p ↦ p.1 < p.2 ∧ p.2 ^ 2 - p.1 ^ 2 = m)).card

/-- Defining formula for `Papers.arxiv_2609_37508.expDiffCount`. -/
theorem expDiffCount_def (C m : ℕ) :
    expDiffCount C m =
      (((Finset.range (C + 1)) ×ˢ (Finset.range (C + 1))).filter
        (fun p ↦ p.1 < p.2 ∧ p.2 ^ 2 - p.1 ^ 2 = m)).card := rfl

/-- No strictly increasing pair `c₁ < c₂` has square difference `0`, so
`Papers.arxiv_2609_37508.expDiffCount C 0 = 0`. -/
theorem expDiffCount_zero (C : ℕ) : expDiffCount C 0 = 0 := by
  rw [expDiffCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  rintro ⟨hlt, hdiff⟩
  have hsq : p.1 ^ 2 < p.2 ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
  omega

end Papers.arxiv_2609_37508
