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

public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Core Definitions and Basic Properties of Amicable Numbers

This module formalizes the foundational definitions and basic structural properties from
Sections 2, 3.1--3.2, 3.4--3.5, and 3.7.1--3.7.2 of *Formalization of Amicable Numbers Theory*
(`arXiv:2601.07444`, `main.tex`), including proper divisor sums,
amicable pairs, amicable numbers, betrothed pairs, sociable cycles,
connections to `Nat.Abundant`, `Nat.Deficient`, and `Nat.Perfect`, and divisor-sum formulas.

## Main definitions

* `Papers.arxiv_2601_07444.properDivisorSum`: the sum `s(n)` of proper divisors of `n`.
* `Papers.arxiv_2601_07444.IsAmicablePair`: distinct positive integers `(m, n)` with
  `s(m) = n` and `s(n) = m`.
* `Papers.arxiv_2601_07444.IsAmicable`: positive integers belonging to some amicable pair.
* `Papers.arxiv_2601_07444.IsBetrothedPair`: distinct positive integers `(m, n)` with
  `s(m) = n + 1` and `s(n) = m + 1`.
* `Papers.arxiv_2601_07444.IsSociableCycle`: aliquot cycles of length at least `2`.
* `Papers.arxiv_2601_07444.IsSociable`: integers belonging to some sociable cycle.

## Main results

* `Papers.arxiv_2601_07444.properDivisorSum_eq_sum_divisors_sub`: `s(n) = σ(n) - n`.
* `Papers.arxiv_2601_07444.sum_divisors_prime`, `sum_divisors_prime_pow`,
  `sum_divisors_two_pow`, `sum_divisors_mul_of_coprime`: divisor-sum formulas used by the
  generation rules (`main.tex:387, 597, 635, 917--919`).
* `Papers.arxiv_2601_07444.isAmicablePair_iff_sum_divisors`: characterization via `σ`.
* `Papers.arxiv_2601_07444.IsAmicablePair.lt_iff`: smaller member is abundant, larger deficient.
* `Papers.arxiv_2601_07444.not_isAmicablePair_mul_right`: no pair `(a * u, a)` is amicable.
* `Papers.arxiv_2601_07444.isSociableCycle_pair_iff`: length-2 sociable cycles are amicable pairs.
-/

public section

namespace Papers.arxiv_2601_07444

open Finset

/-! ### Core Definitions -/

/-- The proper divisor sum `s(n) = ∑ d ∈ n.properDivisors, d`. -/
def properDivisorSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/-- Two distinct positive integers `m` and `n` form an *amicable pair* if `s(m) = n` and
`s(n) = m`. -/
def IsAmicablePair (m n : ℕ) : Prop :=
  m ≠ 0 ∧ n ≠ 0 ∧ m ≠ n ∧ properDivisorSum m = n ∧ properDivisorSum n = m

/-- A natural number `n` is *amicable* if it belongs to some amicable pair (`main.tex:127`). -/
def IsAmicable (n : ℕ) : Prop :=
  ∃ m : ℕ, IsAmicablePair n m

/-- Two distinct positive integers `m` and `n` form a *betrothed* (quasi-amicable) pair if
`s(m) = n + 1` and `s(n) = m + 1` (`main.tex:196`). -/
def IsBetrothedPair (m n : ℕ) : Prop :=
  m ≠ 0 ∧ n ≠ 0 ∧ m ≠ n ∧ properDivisorSum m = n + 1 ∧ properDivisorSum n = m + 1

/-- A list `L` of at least two distinct positive integers forms a *sociable cycle* if each entry's
proper divisor sum equals the next entry cyclically (`main.tex:205, 443`). -/
def IsSociableCycle (L : List ℕ) : Prop :=
  2 ≤ L.length ∧
  (∀ x ∈ L, x ≠ 0) ∧
  L.Nodup ∧
  ∀ (i : ℕ) (hi : i < L.length),
    properDivisorSum (L[i]'hi) = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))

/-- A natural number is *sociable* if it appears in some sociable cycle (`main.tex:210`). -/
def IsSociable (n : ℕ) : Prop :=
  ∃ L : List ℕ, IsSociableCycle L ∧ n ∈ L

/-! ### Proper Divisor Sum Identities -/

/-- Boundary value `s(0) = 0` (`main.tex:263`). -/
@[simp]
theorem properDivisorSum_zero : properDivisorSum 0 = 0 := by
  simp [properDivisorSum]

/-- Boundary value `s(1) = 0` (`main.tex:265`). -/
@[simp]
theorem properDivisorSum_one : properDivisorSum 1 = 0 := by
  simp [properDivisorSum]

/-- For a prime `p`, the only proper divisor is `1`, so `s(p) = 1` (`main.tex:280`). -/
theorem properDivisorSum_prime {p : ℕ} (hp : p.Prime) : properDivisorSum p = 1 := by
  simp [properDivisorSum, hp.properDivisors]

/-- Relation `σ(n) = s(n) + n` for all `n : ℕ`. -/
theorem sum_divisors_eq_properDivisorSum_add (n : ℕ) :
    ∑ d ∈ n.divisors, d = properDivisorSum n + n :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self

/-- Relation `s(n) = σ(n) - n` for all `n : ℕ` (`main.tex:330`). -/
theorem properDivisorSum_eq_sum_divisors_sub (n : ℕ) :
    properDivisorSum n = (∑ d ∈ n.divisors, d) - n := by
  rw [properDivisorSum, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

/-- Multiplicativity of the divisor sum function `σ` (`main.tex:917`). -/
theorem sum_divisors_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    ∑ d ∈ (m * n).divisors, d = (∑ d ∈ m.divisors, d) * ∑ d ∈ n.divisors, d :=
  h.sum_divisors_mul

/-- Divisor sum of a prime: `σ(p) = p + 1`. -/
theorem sum_divisors_prime {p : ℕ} (hp : p.Prime) : ∑ d ∈ p.divisors, d = p + 1 := by
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, add_comm]

/-- Divisor sum of a prime power: `σ(p ^ k) = ∑ i ∈ range (k + 1), p ^ i`. -/
theorem sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ d ∈ (p ^ k).divisors, d = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp]

/-- Closed-form identity `(p - 1) * σ(p ^ k) = p ^ (k + 1) - 1` for prime `p`. -/
theorem sub_one_mul_sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * ∑ d ∈ (p ^ k).divisors, d = p ^ (k + 1) - 1 := by
  rw [sum_divisors_prime_pow hp k]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hmul : (p - 1) * p ^ (k + 1) = p ^ (k + 1 + 1) - p ^ (k + 1) := by
      rw [Nat.sub_mul, one_mul, ← pow_succ']
    rw [hmul]
    have hle : p ^ (k + 1) ≤ p ^ (k + 1 + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega

/-- Divisor sum of a power of two: `σ(2 ^ n) = 2 ^ (n + 1) - 1` (`main.tex:918`). -/
theorem sum_divisors_two_pow (n : ℕ) : ∑ d ∈ (2 ^ n).divisors, d = 2 ^ (n + 1) - 1 := by
  have h := sub_one_mul_sum_divisors_prime_pow Nat.prime_two n
  simpa using h

/-- Proper divisor sum of a power of two: `s(2 ^ n) = 2 ^ n - 1` (`main.tex:919`). -/
theorem properDivisorSum_two_pow (n : ℕ) : properDivisorSum (2 ^ n) = 2 ^ n - 1 := by
  rw [properDivisorSum_eq_sum_divisors_sub, sum_divisors_two_pow]
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [pow_succ]
  omega

/-! ### Basic Structural Properties of Amicable Pairs -/

/-- Construct an amicable pair directly from its five defining conditions. -/
theorem isAmicablePair_of_properDivisorSum {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hne : m ≠ n)
    (hsm : properDivisorSum m = n) (hsn : properDivisorSum n = m) :
    IsAmicablePair m n :=
  ⟨hm, hn, hne, hsm, hsn⟩

/-- Symmetry of amicable pairs (`main.tex:271`). -/
theorem IsAmicablePair.symm {m n : ℕ} (h : IsAmicablePair m n) : IsAmicablePair n m := by
  obtain ⟨hm, hn, hne, hsm, hsn⟩ := h
  exact ⟨hn, hm, hne.symm, hsn, hsm⟩

/-- Left member of an amicable pair is nonzero. -/
theorem IsAmicablePair.ne_zero_left {m n : ℕ} (h : IsAmicablePair m n) : m ≠ 0 := h.1

/-- Right member of an amicable pair is nonzero. -/
theorem IsAmicablePair.ne_zero_right {m n : ℕ} (h : IsAmicablePair m n) : n ≠ 0 := h.2.1

/-- Members of an amicable pair are distinct. -/
theorem IsAmicablePair.ne {m n : ℕ} (h : IsAmicablePair m n) : m ≠ n := h.2.2.1

/-- Left proper divisor sum equality for an amicable pair. -/
theorem IsAmicablePair.properDivisorSum_left {m n : ℕ} (h : IsAmicablePair m n) :
    properDivisorSum m = n := h.2.2.2.1

/-- Right proper divisor sum equality for an amicable pair. -/
theorem IsAmicablePair.properDivisorSum_right {m n : ℕ} (h : IsAmicablePair m n) :
    properDivisorSum n = m := h.2.2.2.2

/-- The left member of an amicable pair exceeds `1` (`main.tex:902`). -/
theorem IsAmicablePair.one_lt_left {m n : ℕ} (h : IsAmicablePair m n) : 1 < m := by
  obtain ⟨hm, hn, _, hsm, _⟩ := h
  by_contra hle
  have hm1 : m = 1 := by omega
  subst hm1
  simp at hsm
  exact hn hsm.symm

/-- The right member of an amicable pair exceeds `1` (`main.tex:902`). -/
theorem IsAmicablePair.one_lt_right {m n : ℕ} (h : IsAmicablePair m n) : 1 < n :=
  h.symm.one_lt_left

/-- `0` is not an amicable number. -/
theorem not_isAmicable_zero : ¬ IsAmicable 0 := by
  rintro ⟨m, h⟩
  exact h.ne_zero_left rfl

/-- `1` is not an amicable number (`main.tex:904`). -/
theorem not_isAmicable_one : ¬ IsAmicable 1 := by
  rintro ⟨m, h⟩
  have h1 := h.one_lt_left
  omega

/-- No prime number is amicable (`main.tex:288`). -/
theorem not_isAmicable_prime {p : ℕ} (hp : p.Prime) : ¬ IsAmicable p := by
  rintro ⟨m, hm⟩
  have hsm := hm.properDivisorSum_left
  have hsn := hm.properDivisorSum_right
  rw [properDivisorSum_prime hp] at hsm
  subst hsm
  rw [properDivisorSum_one] at hsn
  exact hp.ne_zero hsn.symm

/-- No perfect number is amicable (`main.tex:125`). -/
theorem not_isAmicable_of_perfect {n : ℕ} (hn : Nat.Perfect n) : ¬ IsAmicable n := by
  rintro ⟨m, h⟩
  have hpos : 0 < n := Nat.pos_of_ne_zero h.ne_zero_left
  have hperf : properDivisorSum n = n := (Nat.perfect_iff_sum_properDivisors hpos).mp hn
  exact h.ne (hperf.symm.trans h.properDivisorSum_left)

/-- Characterization of amicable pairs in terms of the full divisor sum `σ`
(`main.tex:122, 338`). -/
theorem isAmicablePair_iff_sum_divisors {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hne : m ≠ n) :
    IsAmicablePair m n ↔
      (∑ d ∈ m.divisors, d) = m + n ∧ (∑ d ∈ n.divisors, d) = m + n := by
  unfold IsAmicablePair
  have hsm := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m)
  have hsn := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  simp only [properDivisorSum]
  constructor
  · rintro ⟨_, _, _, h1, h2⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨hm, hn, hne, ?_, ?_⟩ <;> omega

/-- Full characterization of amicable pairs via `σ` without pre-conditions. -/
theorem isAmicablePair_iff_sigma (m n : ℕ) :
    IsAmicablePair m n ↔
      m ≠ 0 ∧ n ≠ 0 ∧ m ≠ n ∧
      (∑ d ∈ m.divisors, d) = m + n ∧ (∑ d ∈ n.divisors, d) = m + n := by
  constructor
  · intro h
    have ⟨h1, h2⟩ := (isAmicablePair_iff_sum_divisors h.ne_zero_left h.ne_zero_right h.ne).mp h
    exact ⟨h.ne_zero_left, h.ne_zero_right, h.ne, h1, h2⟩
  · rintro ⟨hm, hn, hne, h1, h2⟩
    exact (isAmicablePair_iff_sum_divisors hm hn hne).mpr ⟨h1, h2⟩

/-- In any amicable pair `(m, n)`, `m < n` iff `m` is abundant and `n` is deficient
(`main.tex:133, 345`). -/
theorem IsAmicablePair.lt_iff {m n : ℕ} (h : IsAmicablePair m n) :
    m < n ↔ Nat.Abundant m ∧ Nat.Deficient n := by
  have hsm : ∑ i ∈ m.properDivisors, i = n := h.properDivisorSum_left
  have hsn : ∑ i ∈ n.properDivisors, i = m := h.properDivisorSum_right
  simp only [Nat.Abundant, Nat.Deficient, hsm, hsn, and_self]

/-- Neither member of an amicable pair can divide the other: if `m ∣ n`, then `(m, n)` is not
amicable. -/
theorem not_isAmicablePair_of_dvd {m n : ℕ} (hdvd : m ∣ n) : ¬ IsAmicablePair m n := by
  intro h
  have hm : 1 < m := h.one_lt_left
  have hne : m ≠ n := h.ne
  have hn0 : n ≠ 0 := h.ne_zero_right
  have h1mem : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr h.one_lt_right
  have hmmem : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨hdvd, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) hne⟩
  have hsub : ({1, m} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1mem
    · exact hmmem
  have hsum_le : ∑ d ∈ ({1, m} : Finset ℕ), d ≤ properDivisorSum n :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ m), h.properDivisorSum_right] at hsum_le
  omega

/-- No pair of the form `(a * u, a)` is ever an amicable pair.

This structural impossibility shows that the literal hypothesis `IsAmicablePair (a * u) a` in
`main.tex:178--188` and `main.tex:567` is uninhabited for all `a, u : ℕ`. -/
theorem not_isAmicablePair_mul_right (a u : ℕ) : ¬ IsAmicablePair (a * u) a := by
  intro h
  exact not_isAmicablePair_of_dvd (dvd_mul_right a u) h.symm

/-! ### Betrothed Pairs and Sociable Cycles -/

/-- Symmetry of betrothed pairs. -/
theorem IsBetrothedPair.symm {m n : ℕ} (h : IsBetrothedPair m n) : IsBetrothedPair n m := by
  obtain ⟨hm, hn, hne, hsm, hsn⟩ := h
  exact ⟨hn, hm, hne.symm, hsn, hsm⟩

/-- Left member of a betrothed pair exceeds `1`. -/
theorem IsBetrothedPair.one_lt_left {m n : ℕ} (h : IsBetrothedPair m n) : 1 < m := by
  obtain ⟨hm, _, _, hsm, _⟩ := h
  by_contra hle
  have hm1 : m = 1 := by omega
  subst hm1
  simp at hsm

/-- Right member of a betrothed pair exceeds `1`. -/
theorem IsBetrothedPair.one_lt_right {m n : ℕ} (h : IsBetrothedPair m n) : 1 < n :=
  h.symm.one_lt_left

/-- No prime can be part of a betrothed pair. -/
theorem not_isBetrothedPair_prime {p n : ℕ} (hp : p.Prime) : ¬ IsBetrothedPair p n := by
  intro h
  obtain ⟨_, hn, _, hsp, _⟩ := h
  rw [properDivisorSum_prime hp] at hsp
  omega

/-- Characterization of betrothed pairs via the divisor sum function `σ`. -/
theorem isBetrothedPair_iff_sum_divisors {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hne : m ≠ n) :
    IsBetrothedPair m n ↔
      (∑ d ∈ m.divisors, d) = m + n + 1 ∧ (∑ d ∈ n.divisors, d) = m + n + 1 := by
  unfold IsBetrothedPair
  have hsm := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m)
  have hsn := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  simp only [properDivisorSum]
  constructor
  · rintro ⟨_, _, _, h1, h2⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨hm, hn, hne, ?_, ?_⟩ <;> omega

/-- Construct a sociable cycle from its length, positivity, nodup, and cyclic step conditions. -/
theorem isSociableCycle_of_spec {L : List ℕ}
    (hlen : 2 ≤ L.length) (hne0 : ∀ x ∈ L, x ≠ 0) (hnodup : L.Nodup)
    (hcyc : ∀ (i : ℕ) (hi : i < L.length),
      properDivisorSum (L[i]'hi) = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) :
    IsSociableCycle L :=
  ⟨hlen, hne0, hnodup, hcyc⟩

/-- Amicable pairs are precisely sociable cycles of length `2` (`main.tex:213, 454`). -/
theorem isSociableCycle_pair_iff (m n : ℕ) : IsSociableCycle [m, n] ↔ IsAmicablePair m n := by
  unfold IsSociableCycle IsAmicablePair
  constructor
  · rintro ⟨_, hne0, hnodup, hcyc⟩
    have hm0 : m ≠ 0 := hne0 m (by simp)
    have hn0 : n ≠ 0 := hne0 n (by simp)
    have hmn : m ≠ n := by simpa using hnodup
    have h0 := hcyc 0 (by simp)
    have h1 := hcyc 1 (by simp)
    simp only [List.length_cons, List.length_nil] at h0 h1
    exact ⟨hm0, hn0, hmn, h0, h1⟩
  · rintro ⟨hm0, hn0, hmn, hsm, hsn⟩
    refine ⟨by simp, ?_, by simpa using hmn, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi ⊢
      have hi_cases : i = 0 ∨ i = 1 := by omega
      rcases hi_cases with rfl | rfl
      · simpa using hsm
      · simpa using hsn

/-- Every amicable pair forms a sociable cycle of length `2`. -/
theorem IsAmicablePair.isSociableCycle {m n : ℕ} (h : IsAmicablePair m n) :
    IsSociableCycle [m, n] :=
  (isSociableCycle_pair_iff m n).mpr h

/-- Every amicable number is a sociable number. -/
theorem IsAmicable.isSociable {n : ℕ} (h : IsAmicable n) : IsSociable n := by
  obtain ⟨m, hm⟩ := h
  exact ⟨[n, m], hm.isSociableCycle, by simp⟩

end Papers.arxiv_2601_07444
