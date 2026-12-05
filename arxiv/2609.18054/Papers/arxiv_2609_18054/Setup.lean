module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Myles Nichols, "Surjectivity of the
   Enots Wolley Sequence", arXiv:2609.18054, https://arxiv.org/abs/2609.18054. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Find
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Setup and Basic Prime Dynamics for the Enots--Wolley Sequence

Formalizes the local greedy definition of the Enots--Wolley sequence `ewSeq` (OEIS A336957), its
equivalence to the lexicographically earliest infinite continuation rule, historical behavior of
omitted locally admissible numbers, and the elementary prime debut and unseen-prime ceiling
dynamics.

## Main declarations
- Prime support & eligibility: `primeSupport`, `primeSupport_def`, `mem_primeSupport`,
  `mem_primeSupport_of_ne_zero`, `omega`, `omega_def`, `omega_eq_card_primeSupport`,
  `eligibleSet`, `eligibleSet_def`, `mem_eligibleSet_iff`, `two_le_of_mem_eligibleSet`.
- Local Enots--Wolley rules: `IsOverlap`, `IsLagTwoDisjoint`, `IsNovel`, `IsLocallyAdmissible`,
  `mem_eligibleSet_of_isLocallyAdmissible`, `isLocallyAdmissible_congr`,
  `isLocallyAdmissible_mul_prime`.
- Sequences and continuation: `IsEWPrefix`, `IsEWSeq`, `LexEarlier`,
  `exists_infinite_continuation_iff`.
- Construction & properties of `ewSeq`: `ewSeq`, `ewSeq_zero`, `ewSeq_one`, `ewSeq_two`,
  `ewSeq_ge_three_eq_find`, `ewSeq_isEWSeq`, `ewSeq_injective`, `ewSeq_isLocallyAdmissible`,
  `ewSeq_mem_eligibleSet`, `ewSeq_le_of_isLocallyAdmissible`, `ewSeq_isLexEarliest`,
  `ewSeq_three`, `ewSeq_four`, `ewSeq_five`, `ewSeq_six`,
  `exists_index_lt_of_lt_ewSeq_of_isLocallyAdmissible`,
  `eventually_not_isLocallyAdmissible_of_not_mem_range`.
- Prime debuts and unseen-prime frontier: `IsUnseenBefore`, `DebutsAt`, `two_le_of_debutsAt`,
  `exists_prime_eq_mul_of_debutsAt`, `debutsAt_unique`, `lt_of_debutsAt_of_isUnseenBefore`,
  `lt_of_debutsAt_lt`, `prefixMax`, `leastUnseenPrime`, `prefixMax_lt_leastUnseenPrime_sq`,
  `tendsto_leastUnseenPrime`, `exists_debutsAt_of_prime`, `exists_dvd_ewSeq_of_prime`.

## Source correspondence
- `01-setup.tex`:
  - Prime support, `\omega(m)`, `\mathcal{A}`, overlap, lag-two disjointness, novelty:
    `primeSupport`, `omega`, `eligibleSet`, `IsOverlap`, `IsLagTwoDisjoint`, `IsNovel`,
    `IsLocallyAdmissible`.
  - `lem:continuation`: `exists_infinite_continuation_iff`.
  - `lem:smaller-historical`: `exists_index_lt_of_lt_ewSeq_of_isLocallyAdmissible`,
    `eventually_not_isLocallyAdmissible_of_not_mem_range`.
- `02-basic-dynamics.tex` (Subsection 2.2):
  - `IsUnseenBefore`, `DebutsAt`.
  - `lem:debut-pair`: `exists_prime_eq_mul_of_debutsAt`, `debutsAt_unique`, `lt_of_debutsAt_lt`.
  - `prefixMax`, `leastUnseenPrime`.
  - `lem:unseen-ceiling`: `prefixMax_lt_leastUnseenPrime_sq`, `tendsto_leastUnseenPrime`,
    `exists_dvd_ewSeq_of_prime`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2609_18054

section PrimeSupport

/-- The finite set of distinct prime divisors of `m` (with `primeSupport 0 = ∅` and
`primeSupport 1 = ∅`). -/
abbrev primeSupport (m : ℕ) : Finset ℕ := m.primeFactors

/-- Definitional unfolding of `primeSupport`. -/
theorem primeSupport_def (m : ℕ) : primeSupport m = m.primeFactors := rfl

/-- Membership characterization for `primeSupport`. -/
theorem mem_primeSupport {p m : ℕ} : p ∈ primeSupport m ↔ p.Prime ∧ p ∣ m ∧ m ≠ 0 :=
  Nat.mem_primeFactors

/-- Membership characterization for `primeSupport` when `m ≠ 0`. -/
theorem mem_primeSupport_of_ne_zero {p m : ℕ} (hm : m ≠ 0) :
    p ∈ primeSupport m ↔ p.Prime ∧ p ∣ m :=
  Nat.mem_primeFactors_of_ne_zero hm

/-- The number of distinct prime divisors of `m`. -/
abbrev omega (m : ℕ) : ℕ := ArithmeticFunction.cardDistinctFactors m

/-- Definitional unfolding of `omega`. -/
theorem omega_def (m : ℕ) : omega m = ArithmeticFunction.cardDistinctFactors m := rfl

/-- `omega m` equals the cardinality of `primeSupport m`. -/
theorem omega_eq_card_primeSupport (m : ℕ) : omega m = (primeSupport m).card :=
  ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors

/-- The eligible target set `{m ≥ 1 : ω(m) ≥ 2}` of positive integers with at least two distinct
prime divisors. -/
def eligibleSet : Set ℕ := {m : ℕ | 1 ≤ m ∧ 2 ≤ omega m}

/-- Definitional unfolding of `eligibleSet`. -/
theorem eligibleSet_def : eligibleSet = {m : ℕ | 1 ≤ m ∧ 2 ≤ omega m} := rfl

/-- Membership characterization for `eligibleSet`. -/
@[simp]
theorem mem_eligibleSet_iff {m : ℕ} : m ∈ eligibleSet ↔ 1 ≤ m ∧ 2 ≤ omega m := Iff.rfl

/-- Every element of `eligibleSet` is at least `2`. -/
theorem two_le_of_mem_eligibleSet {m : ℕ} (hm : m ∈ eligibleSet) : 2 ≤ m := by
  rcases hm with ⟨hm1, hm2⟩
  have hpos : 0 < omega m := by omega
  exact ArithmeticFunction.cardDistinctFactors_pos.mp hpos

end PrimeSupport

section LocalConditions

/-- Overlap condition: `m` shares at least one prime divisor with `prev`. -/
def IsOverlap (prev m : ℕ) : Prop :=
  (primeSupport m ∩ primeSupport prev).Nonempty

/-- Definitional unfolding of `IsOverlap`. -/
theorem isOverlap_def (prev m : ℕ) :
    IsOverlap prev m ↔ (primeSupport m ∩ primeSupport prev).Nonempty :=
  Iff.rfl

/-- Existential characterization of `IsOverlap`. -/
theorem isOverlap_iff {prev m : ℕ} :
    IsOverlap prev m ↔ ∃ p ∈ primeSupport m, p ∈ primeSupport prev := by
  simp [IsOverlap, Finset.Nonempty]

/-- Symmetry of `IsOverlap`. -/
theorem isOverlap_comm {a b : ℕ} : IsOverlap a b ↔ IsOverlap b a := by
  simp [IsOverlap, Finset.inter_comm]

/-- Decidability of `IsOverlap`. -/
instance instDecidableIsOverlap (prev m : ℕ) : Decidable (IsOverlap prev m) :=
  inferInstanceAs (Decidable (primeSupport m ∩ primeSupport prev).Nonempty)

/-- Lag-two disjointness: `m` shares no prime divisor with `twoPrev`. -/
def IsLagTwoDisjoint (twoPrev m : ℕ) : Prop :=
  Disjoint (primeSupport m) (primeSupport twoPrev)

/-- Definitional unfolding of `IsLagTwoDisjoint`. -/
theorem isLagTwoDisjoint_def (twoPrev m : ℕ) :
    IsLagTwoDisjoint twoPrev m ↔ Disjoint (primeSupport m) (primeSupport twoPrev) :=
  Iff.rfl

/-- Elementwise characterization of `IsLagTwoDisjoint`. -/
theorem isLagTwoDisjoint_iff {twoPrev m : ℕ} :
    IsLagTwoDisjoint twoPrev m ↔ ∀ p ∈ primeSupport m, p ∉ primeSupport twoPrev :=
  Finset.disjoint_left

/-- Decidability of `IsLagTwoDisjoint`. -/
instance instDecidableIsLagTwoDisjoint (twoPrev m : ℕ) : Decidable (IsLagTwoDisjoint twoPrev m) :=
  inferInstanceAs (Decidable (Disjoint (primeSupport m) (primeSupport twoPrev)))

/-- Novelty condition: `m` has a prime divisor absent from `prev`. -/
def IsNovel (prev m : ℕ) : Prop :=
  (primeSupport m \ primeSupport prev).Nonempty

/-- Definitional unfolding of `IsNovel`. -/
theorem isNovel_def (prev m : ℕ) :
    IsNovel prev m ↔ (primeSupport m \ primeSupport prev).Nonempty :=
  Iff.rfl

/-- Existential characterization of `IsNovel`. -/
theorem isNovel_iff {prev m : ℕ} :
    IsNovel prev m ↔ ∃ p ∈ primeSupport m, p ∉ primeSupport prev := by
  simp [IsNovel, Finset.Nonempty]

/-- Novelty holds iff `primeSupport m` is not a subset of `primeSupport prev`. -/
theorem isNovel_iff_not_subset {prev m : ℕ} :
    IsNovel prev m ↔ ¬ primeSupport m ⊆ primeSupport prev :=
  Finset.sdiff_nonempty

/-- Decidability of `IsNovel`. -/
instance instDecidableIsNovel (prev m : ℕ) : Decidable (IsNovel prev m) :=
  inferInstanceAs (Decidable (primeSupport m \ primeSupport prev).Nonempty)

/-- Local Enots--Wolley admissibility of `m` after `(prev, twoPrev)`: overlap with `prev`,
lag-two disjointness from `twoPrev`, and novelty relative to `prev`. -/
def IsLocallyAdmissible (prev twoPrev m : ℕ) : Prop :=
  IsOverlap prev m ∧ IsLagTwoDisjoint twoPrev m ∧ IsNovel prev m

/-- Definitional unfolding of `IsLocallyAdmissible`. -/
theorem isLocallyAdmissible_def (prev twoPrev m : ℕ) :
    IsLocallyAdmissible prev twoPrev m ↔
      IsOverlap prev m ∧ IsLagTwoDisjoint twoPrev m ∧ IsNovel prev m :=
  Iff.rfl

/-- Decidability of `IsLocallyAdmissible`. -/
instance instDecidableIsLocallyAdmissible (prev twoPrev m : ℕ) :
    Decidable (IsLocallyAdmissible prev twoPrev m) :=
  inferInstanceAs (Decidable (IsOverlap prev m ∧ IsLagTwoDisjoint twoPrev m ∧ IsNovel prev m))

/-- Every locally admissible integer belongs to `eligibleSet`. -/
theorem mem_eligibleSet_of_isLocallyAdmissible {prev twoPrev m : ℕ}
    (h : IsLocallyAdmissible prev twoPrev m) : m ∈ eligibleSet := by
  rcases h with ⟨⟨p, hp⟩, _, ⟨q, hq⟩⟩
  rw [Finset.mem_inter] at hp
  rw [Finset.mem_sdiff] at hq
  have hpq : p ≠ q := fun heq => hq.2 (heq ▸ hp.2)
  have hm0 : m ≠ 0 := (mem_primeSupport.mp hp.1).2.2
  have hcard : 1 < (primeSupport m).card :=
    Finset.one_lt_card.mpr ⟨p, hp.1, q, hq.1, hpq⟩
  refine ⟨Nat.pos_of_ne_zero hm0, ?_⟩
  rw [omega_eq_card_primeSupport]
  omega

/-- Every locally admissible integer is at least `1`. -/
theorem one_le_of_isLocallyAdmissible {prev twoPrev m : ℕ}
    (h : IsLocallyAdmissible prev twoPrev m) : 1 ≤ m :=
  (mem_eligibleSet_of_isLocallyAdmissible h).1

/-- Local admissibility depends only on `primeSupport m`. -/
theorem isLocallyAdmissible_congr {prev twoPrev m₁ m₂ : ℕ}
    (h : primeSupport m₁ = primeSupport m₂) :
    IsLocallyAdmissible prev twoPrev m₁ ↔ IsLocallyAdmissible prev twoPrev m₂ := by
  simp [IsLocallyAdmissible, IsOverlap, IsLagTwoDisjoint, IsNovel, h]

/-- If `r` is a prime divisor of `prev` absent from `twoPrev` and `q` is a prime dividing neither
`prev` nor `twoPrev`, then `r * q` is locally admissible after `(prev, twoPrev)`. -/
theorem isLocallyAdmissible_mul_prime {prev twoPrev r q : ℕ}
    (hr : r ∈ primeSupport prev) (hr_not : r ∉ primeSupport twoPrev)
    (hq : q.Prime) (hq_prev : q ∉ primeSupport prev) (hq_two : q ∉ primeSupport twoPrev) :
    IsLocallyAdmissible prev twoPrev (r * q) := by
  have hrp : r.Prime := (mem_primeSupport.mp hr).1
  have hrq0 : r * q ≠ 0 := Nat.mul_ne_zero hrp.ne_zero hq.ne_zero
  have hr_mem : r ∈ primeSupport (r * q) :=
    mem_primeSupport.mpr ⟨hrp, dvd_mul_right r q, hrq0⟩
  have hq_mem : q ∈ primeSupport (r * q) :=
    mem_primeSupport.mpr ⟨hq, dvd_mul_left q r, hrq0⟩
  refine ⟨⟨r, Finset.mem_inter.mpr ⟨hr_mem, hr⟩⟩, ?_, ⟨q, Finset.mem_sdiff.mpr ⟨hq_mem, hq_prev⟩⟩⟩
  rw [isLagTwoDisjoint_iff]
  intro p hp
  rcases mem_primeSupport.mp hp with ⟨hp_prime, hp_dvd, _⟩
  rcases hp_prime.dvd_mul.mp hp_dvd with hpr | hpq
  · rwa [(Nat.dvd_prime hrp).mp hpr |>.resolve_left hp_prime.ne_one]
  · rwa [(Nat.dvd_prime hq).mp hpq |>.resolve_left hp_prime.ne_one]

end LocalConditions

section SequencesAndContinuation

/-- A finite 1-indexed prefix `a 1, ..., a n` (with `2 ≤ n`) is valid for the Enots--Wolley rules
if it starts with `1, 2`, has positive distinct terms on `[1, n]`, and satisfies overlap and
lag-two disjointness at every index `i` with `3 ≤ i ≤ n`. -/
def IsEWPrefix (n : ℕ) (a : ℕ → ℕ) : Prop :=
  2 ≤ n ∧ a 1 = 1 ∧ a 2 = 2 ∧
  (∀ i ∈ Finset.Icc 1 n, 1 ≤ a i) ∧
  Set.InjOn a (Set.Icc 1 n) ∧
  (∀ i ∈ Finset.Icc 3 n, IsOverlap (a (i - 1)) (a i) ∧ IsLagTwoDisjoint (a (i - 2)) (a i))

/-- Definitional unfolding of `IsEWPrefix`. -/
theorem isEWPrefix_def (n : ℕ) (a : ℕ → ℕ) :
    IsEWPrefix n a ↔
      2 ≤ n ∧ a 1 = 1 ∧ a 2 = 2 ∧
      (∀ i ∈ Finset.Icc 1 n, 1 ≤ a i) ∧
      Set.InjOn a (Set.Icc 1 n) ∧
      (∀ i ∈ Finset.Icc 3 n, IsOverlap (a (i - 1)) (a i) ∧ IsLagTwoDisjoint (a (i - 2)) (a i)) :=
  Iff.rfl

/-- An infinite 1-indexed sequence `a : ℕ → ℕ` satisfies the Enots--Wolley sequence rules if
`a 1 = 1`, `a 2 = 2`, all terms for `i ≥ 1` are positive and pairwise distinct, and every
index `i ≥ 3` satisfies overlap and lag-two disjointness. -/
def IsEWSeq (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ (∀ i, 1 ≤ i → 1 ≤ a i) ∧ Set.InjOn a (Set.Ici 1) ∧
  (∀ i, 3 ≤ i → IsOverlap (a (i - 1)) (a i) ∧ IsLagTwoDisjoint (a (i - 2)) (a i))

/-- Definitional unfolding of `IsEWSeq`. -/
theorem isEWSeq_def (a : ℕ → ℕ) :
    IsEWSeq a ↔
      a 1 = 1 ∧ a 2 = 2 ∧ (∀ i, 1 ≤ i → 1 ≤ a i) ∧ Set.InjOn a (Set.Ici 1) ∧
      (∀ i, 3 ≤ i → IsOverlap (a (i - 1)) (a i) ∧ IsLagTwoDisjoint (a (i - 2)) (a i)) :=
  Iff.rfl

/-- `LexEarlier a b` means that `a` is strictly lexicographically earlier than `b` on indices
`k ≥ 1`. -/
def LexEarlier (a b : ℕ → ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ (∀ i, 1 ≤ i → i < k → a i = b i) ∧ a k < b k

/-- Definitional unfolding of `LexEarlier`. -/
theorem lexEarlier_def (a b : ℕ → ℕ) :
    LexEarlier a b ↔ ∃ k, 1 ≤ k ∧ (∀ i, 1 ≤ i → i < k → a i = b i) ∧ a k < b k :=
  Iff.rfl

/-- In any infinite sequence satisfying `IsEWSeq`, every index `n ≥ 3` automatically
satisfies novelty relative to `a (n - 1)`. -/
theorem isNovel_of_isEWSeq {a : ℕ → ℕ} (ha : IsEWSeq a) {n : ℕ} (hn : 3 ≤ n) :
    IsNovel (a (n - 1)) (a n) := by
  have hnext := ha.2.2.2.2 (n + 1) (by omega)
  rcases hnext.1 with ⟨p, hp⟩
  rw [Finset.mem_inter] at hp
  have hdisj : p ∉ primeSupport (a (n - 1)) := by
    have hlag := hnext.2
    rw [show n + 1 - 2 = n - 1 by omega, isLagTwoDisjoint_iff] at hlag
    exact hlag p hp.1
  exact ⟨p, Finset.mem_sdiff.mpr ⟨hp.2, hdisj⟩⟩

private noncomputable def freshPrimeChain (M : ℕ) : ℕ → ℕ
  | 0 => Nat.find (Nat.exists_infinite_primes (M + 1))
  | k + 1 => Nat.find (Nat.exists_infinite_primes (freshPrimeChain M k + 1))

private theorem freshPrimeChain_prime (M k : ℕ) : (freshPrimeChain M k).Prime := by
  cases k with
  | zero => exact (Nat.find_spec (Nat.exists_infinite_primes (M + 1))).2
  | succ k => exact (Nat.find_spec (Nat.exists_infinite_primes (freshPrimeChain M k + 1))).2

private theorem freshPrimeChain_gt (M k : ℕ) : M < freshPrimeChain M k := by
  induction k with
  | zero =>
    dsimp only [freshPrimeChain]
    have h := (Nat.find_spec (Nat.exists_infinite_primes (M + 1))).1
    omega
  | succ k ih =>
    dsimp only [freshPrimeChain]
    have h := (Nat.find_spec (Nat.exists_infinite_primes (freshPrimeChain M k + 1))).1
    omega

private theorem freshPrimeChain_strictMono (M : ℕ) : StrictMono (freshPrimeChain M) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  change freshPrimeChain M k < freshPrimeChain M (k + 1)
  dsimp only [freshPrimeChain]
  have h := (Nat.find_spec (Nat.exists_infinite_primes (freshPrimeChain M k + 1))).1
  omega

private theorem freshPrimeChain_not_dvd_of_le {M k x : ℕ} (hx1 : 1 ≤ x) (hxM : x ≤ M) :
    ¬ freshPrimeChain M k ∣ x := by
  intro hdvd
  have hle : freshPrimeChain M k ≤ x := Nat.le_of_dvd hx1 hdvd
  have hgt : M < freshPrimeChain M k := freshPrimeChain_gt M k
  omega

private theorem freshPrimeChain_mem_primeSupport_mul {M k c : ℕ} (hc : c ≠ 0) :
    freshPrimeChain M k ∈ primeSupport (c * freshPrimeChain M k) :=
  mem_primeSupport.mpr
    ⟨freshPrimeChain_prime M k, dvd_mul_left _ _,
      Nat.mul_ne_zero hc (freshPrimeChain_prime M k).ne_zero⟩

/-- Infinite continuation criterion: an extended prefix `a 1, ..., a n` (with `n ≥ 3`) satisfying
distinctness, positivity, overlap, and lag-two disjointness admits an infinite continuation
satisfying `IsEWSeq` if and only if `a n` satisfies novelty relative to `a (n - 1)`. -/
theorem exists_infinite_continuation_iff {n : ℕ} {a : ℕ → ℕ} (hn : 3 ≤ n)
    (hpref : IsEWPrefix (n - 1) a)
    (hunused : ∀ i ∈ Finset.Icc 1 (n - 1), a i ≠ a n)
    (hpos : 1 ≤ a n)
    (hov : IsOverlap (a (n - 1)) (a n))
    (hlag : IsLagTwoDisjoint (a (n - 2)) (a n)) :
    (∃ b : ℕ → ℕ, Set.EqOn b a (Set.Icc 1 n) ∧ IsEWSeq b) ↔
      IsNovel (a (n - 1)) (a n) := by
  constructor
  · rintro ⟨b, heq, hb⟩
    have hnov_b : IsNovel (b (n - 1)) (b n) := isNovel_of_isEWSeq hb hn
    have heq1 : b (n - 1) = a (n - 1) := heq ⟨by omega, by omega⟩
    have heqn : b n = a n := heq ⟨by omega, le_rfl⟩
    rwa [← heq1, ← heqn]
  · intro hnov
    rcases hnov with ⟨r, hr_sdiff⟩
    rw [Finset.mem_sdiff] at hr_sdiff
    rcases hr_sdiff with ⟨hr_mem, hr_not⟩
    have hr_prime : r.Prime := (mem_primeSupport.mp hr_mem).1
    have hr_dvd : r ∣ a n := (mem_primeSupport.mp hr_mem).2.1
    let M : ℕ := max r ((Finset.Icc 1 n).sup a)
    let Q : ℕ → ℕ := freshPrimeChain M
    let b : ℕ → ℕ := fun i =>
      if i ≤ n then a i
      else if i = n + 1 then r * Q 0
      else Q (i - (n + 2)) * Q (i - (n + 1))
    have hQ_gt : ∀ k, M < Q k := fun k => freshPrimeChain_gt M k
    have hr_lt_Q : ∀ k, r < Q k := fun k => lt_of_le_of_lt (le_max_left _ _) (hQ_gt k)
    have hQ_not_mem : ∀ k, ∀ i ∈ Finset.Icc 1 n, Q k ∉ primeSupport (a i) := by
      intro k i hi hmem
      have ha_pos : 1 ≤ a i := by
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
        rcases eq_or_lt_of_le hin with rfl | hlt
        · exact hpos
        · exact hpref.2.2.2.1 i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
      have ha_le : a i ≤ M :=
        le_trans (Finset.le_sup (f := a) hi) (le_max_right _ _)
      exact freshPrimeChain_not_dvd_of_le ha_pos ha_le (mem_primeSupport.mp hmem).2.1
    have hQ_mono : StrictMono Q := freshPrimeChain_strictMono M
    have hQ_prime : ∀ k, (Q k).Prime := freshPrimeChain_prime M
    have hb_eq : Set.EqOn b a (Set.Icc 1 n) := fun i hi => by simp [b, hi.2]
    refine ⟨b, hb_eq, ?_, ?_, ?_, ?_, ?_⟩
    · simp [b, show 1 ≤ n by omega, hpref.2.1]
    · simp [b, show 2 ≤ n by omega, hpref.2.2.1]
    · intro i hi
      by_cases hin : i ≤ n
      · simp only [b, hin, ↓reduceIte]
        rcases eq_or_lt_of_le hin with rfl | hlt
        · exact hpos
        · exact hpref.2.2.2.1 i (Finset.mem_Icc.mpr ⟨hi, by omega⟩)
      · by_cases hi1 : i = n + 1
        · simp only [b, hi1, show ¬ n + 1 ≤ n by omega, ↓reduceIte]
          exact Nat.mul_pos hr_prime.pos (hQ_prime 0).pos
        · simp only [b, hin, hi1, ↓reduceIte]
          exact Nat.mul_pos (hQ_prime _).pos (hQ_prime _).pos
    · intro i hi j hj hij
      change 1 ≤ i at hi
      change 1 ≤ j at hj
      have hnot_tail_eq : ∀ u v, u ≤ n → 1 ≤ u → n + 1 ≤ v → b u ≠ b v := by
        intro u v hun hu1 hv heqv
        have hu_mem : u ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hu1, hun⟩
        have hvn : ¬ v ≤ n := by omega
        have hbu : b u = a u := by simp [b, hun]
        by_cases hv1 : v = n + 1
        · have hbv : b v = r * Q 0 := by simp [b, hv1]
          have hqdvd : Q 0 ∣ a u := by rw [← hbu, heqv, hbv]; exact dvd_mul_left _ _
          have hau0 : a u ≠ 0 := by
            rcases eq_or_lt_of_le hun with rfl | hlt
            · omega
            · have := hpref.2.2.2.1 u (Finset.mem_Icc.mpr ⟨hu1, by omega⟩)
              omega
          exact hQ_not_mem 0 u hu_mem (mem_primeSupport.mpr ⟨hQ_prime 0, hqdvd, hau0⟩)
        · have hbv : b v = Q (v - (n + 2)) * Q (v - (n + 1)) := by simp [b, hvn, hv1]
          have hqdvd : Q (v - (n + 2)) ∣ a u := by
            rw [← hbu, heqv, hbv]; exact dvd_mul_right _ _
          have hau0 : a u ≠ 0 := by
            rcases eq_or_lt_of_le hun with rfl | hlt
            · omega
            · have := hpref.2.2.2.1 u (Finset.mem_Icc.mpr ⟨hu1, by omega⟩)
              omega
          exact hQ_not_mem _ u hu_mem (mem_primeSupport.mpr ⟨hQ_prime _, hqdvd, hau0⟩)
      have hnot_n1_tail : ∀ v, n + 2 ≤ v → b (n + 1) ≠ b v := by
        intro v hv heqv
        have hv1 : ¬ v ≤ n := by omega
        have hv2 : v ≠ n + 1 := by omega
        have hbn1 : b (n + 1) = r * Q 0 := by simp [b]
        have hbv : b v = Q (v - (n + 2)) * Q (v - (n + 1)) := by simp [b, hv1, hv2]
        have hqdvd : Q (v - (n + 1)) ∣ r * Q 0 := by
          rw [← hbn1, heqv, hbv]; exact dvd_mul_left _ _
        have hlt1 : r < Q (v - (n + 1)) := hr_lt_Q _
        have hlt2 : Q 0 < Q (v - (n + 1)) := hQ_mono (by omega)
        rcases (hQ_prime (v - (n + 1))).dvd_mul.mp hqdvd with h | h
        · exact absurd (Nat.le_of_dvd hr_prime.pos h) (not_le_of_gt hlt1)
        · exact absurd (Nat.le_of_dvd (hQ_prime 0).pos h) (not_le_of_gt hlt2)
      by_cases hin : i ≤ n <;> by_cases hjn : j ≤ n
      · rw [show b i = a i by simp [b, hin], show b j = a j by simp [b, hjn]] at hij
        rcases lt_trichotomy i j with hlt | rfl | hlt
        · rcases eq_or_lt_of_le hjn with rfl | hjn_lt
          · exact absurd hij (hunused i (Finset.mem_Icc.mpr ⟨hi, by omega⟩))
          · exact hpref.2.2.2.2.1 ⟨hi, by omega⟩ ⟨hj, by omega⟩ hij
        · rfl
        · rcases eq_or_lt_of_le hin with rfl | hin_lt
          · exact absurd hij.symm (hunused j (Finset.mem_Icc.mpr ⟨hj, by omega⟩))
          · exact hpref.2.2.2.2.1 ⟨hi, by omega⟩ ⟨hj, by omega⟩ hij
      · exact absurd hij (hnot_tail_eq i j hin hi (by omega))
      · exact absurd hij.symm (hnot_tail_eq j i hjn hj (by omega))
      · by_cases hi1 : i = n + 1 <;> by_cases hj1 : j = n + 1
        · rw [hi1, hj1]
        · exact absurd (hi1 ▸ hij) (hnot_n1_tail j (by omega))
        · exact absurd (hj1 ▸ hij.symm) (hnot_n1_tail i (by omega))
        · have htail_lt : ∀ u v, n + 2 ≤ u → u < v → b u ≠ b v := by
            intro u v hu huv heqv
            have hu_n : ¬ u ≤ n := by omega
            have hv_n : ¬ v ≤ n := by omega
            have hu1 : u ≠ n + 1 := by omega
            have hv1 : v ≠ n + 1 := by omega
            have hbu : b u = Q (u - (n + 2)) * Q (u - (n + 1)) := by simp [b, hu_n, hu1]
            have hbv : b v = Q (v - (n + 2)) * Q (v - (n + 1)) := by simp [b, hv_n, hv1]
            have hqdvd : Q (v - (n + 1)) ∣ Q (u - (n + 2)) * Q (u - (n + 1)) := by
              rw [← hbu, heqv, hbv]; exact dvd_mul_left _ _
            have hlt1 : Q (u - (n + 2)) < Q (v - (n + 1)) := hQ_mono (by omega)
            have hlt2 : Q (u - (n + 1)) < Q (v - (n + 1)) := hQ_mono (by omega)
            rcases (hQ_prime (v - (n + 1))).dvd_mul.mp hqdvd with h | h
            · exact absurd (Nat.le_of_dvd (hQ_prime _).pos h) (not_le_of_gt hlt1)
            · exact absurd (Nat.le_of_dvd (hQ_prime _).pos h) (not_le_of_gt hlt2)
          rcases lt_trichotomy i j with hlt | rfl | hlt
          · exact absurd hij (htail_lt i j (by omega) hlt)
          · rfl
          · exact absurd hij.symm (htail_lt j i (by omega) hlt)
    · intro i hi3
      by_cases hin : i ≤ n
      · have hbi : b i = a i := by simp [b, hin]
        have hbi1 : b (i - 1) = a (i - 1) := by simp [b, show i - 1 ≤ n by omega]
        have hbi2 : b (i - 2) = a (i - 2) := by simp [b, show i - 2 ≤ n by omega]
        rw [hbi, hbi1, hbi2]
        rcases eq_or_lt_of_le hin with rfl | hlt
        · exact ⟨hov, hlag⟩
        · exact hpref.2.2.2.2.2 i (Finset.mem_Icc.mpr ⟨hi3, by omega⟩)
      · by_cases hi1 : i = n + 1
        · subst hi1
          have hbn : b n = a n := by simp [b]
          have hbn_prev : b (n - 1) = a (n - 1) := by simp [b, show n - 1 ≤ n by omega]
          have hbn1 : b (n + 1) = r * Q 0 := by simp [b]
          rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega, hbn, hbn_prev, hbn1]
          have hr_mul : r ∈ primeSupport (r * Q 0) :=
            mem_primeSupport.mpr
              ⟨hr_prime, dvd_mul_right _ _, Nat.mul_ne_zero hr_prime.ne_zero (hQ_prime 0).ne_zero⟩
          refine ⟨⟨r, Finset.mem_inter.mpr ⟨hr_mul, hr_mem⟩⟩, ?_⟩
          rw [isLagTwoDisjoint_iff]
          intro p hp
          rcases mem_primeSupport.mp hp with ⟨hp_prime, hp_dvd, _⟩
          rcases hp_prime.dvd_mul.mp hp_dvd with hpr | hpq
          · rwa [(Nat.dvd_prime hr_prime).mp hpr |>.resolve_left hp_prime.ne_one]
          · rw [(Nat.dvd_prime (hQ_prime 0)).mp hpq |>.resolve_left hp_prime.ne_one]
            exact hQ_not_mem 0 (n - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · by_cases hi2 : i = n + 2
          · subst hi2
            have hb_cur : b (n + 2) = Q 0 * Q 1 := by simp [b]
            have hb_prev : b (n + 1) = r * Q 0 := by simp [b]
            have hb_two : b n = a n := by simp [b]
            rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
              hb_cur, hb_prev, hb_two]
            have hq0_cur : Q 0 ∈ primeSupport (Q 0 * Q 1) := by
              rw [mul_comm]; exact freshPrimeChain_mem_primeSupport_mul (hQ_prime 1).ne_zero
            have hq0_prev : Q 0 ∈ primeSupport (r * Q 0) :=
              freshPrimeChain_mem_primeSupport_mul hr_prime.ne_zero
            refine ⟨⟨Q 0, Finset.mem_inter.mpr ⟨hq0_cur, hq0_prev⟩⟩, ?_⟩
            rw [isLagTwoDisjoint_iff]
            intro p hp
            rcases mem_primeSupport.mp hp with ⟨hp_prime, hp_dvd, _⟩
            rcases hp_prime.dvd_mul.mp hp_dvd with hp0 | hp1
            · rw [(Nat.dvd_prime (hQ_prime 0)).mp hp0 |>.resolve_left hp_prime.ne_one]
              exact hQ_not_mem 0 n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
            · rw [(Nat.dvd_prime (hQ_prime 1)).mp hp1 |>.resolve_left hp_prime.ne_one]
              exact hQ_not_mem 1 n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          · have hi3' : n + 3 ≤ i := by omega
            have hb_cur : b i = Q (i - (n + 2)) * Q (i - (n + 1)) := by
              simp [b, show ¬ i ≤ n by omega, hi1]
            have hb_prev : b (i - 1) = Q (i - (n + 3)) * Q (i - (n + 2)) := by
              have : ¬ i - 1 ≤ n := by omega
              have : i - 1 ≠ n + 1 := by omega
              simp only [b, this, ↓reduceIte, show ¬ i - 1 ≤ n by omega]
              rw [show i - 1 - (n + 2) = i - (n + 3) by omega,
                show i - 1 - (n + 1) = i - (n + 2) by omega]
            have hq_cur : Q (i - (n + 2)) ∈ primeSupport (b i) := by
              rw [hb_cur, mul_comm]
              exact freshPrimeChain_mem_primeSupport_mul (hQ_prime _).ne_zero
            have hq_prev : Q (i - (n + 2)) ∈ primeSupport (b (i - 1)) := by
              rw [hb_prev]
              exact freshPrimeChain_mem_primeSupport_mul (hQ_prime _).ne_zero
            refine ⟨⟨Q (i - (n + 2)), Finset.mem_inter.mpr ⟨hq_cur, hq_prev⟩⟩, ?_⟩
            rw [isLagTwoDisjoint_iff]
            intro p hp hmem_two
            rw [hb_cur] at hp
            rcases mem_primeSupport.mp hp with ⟨hp_prime, hp_dvd, _⟩
            have hp_ge : Q (i - (n + 2)) ≤ p := by
              rcases hp_prime.dvd_mul.mp hp_dvd with hp1 | hp2
              · rw [(Nat.dvd_prime (hQ_prime _)).mp hp1 |>.resolve_left hp_prime.ne_one]
              · rw [(Nat.dvd_prime (hQ_prime _)).mp hp2 |>.resolve_left hp_prime.ne_one]
                exact (hQ_mono (by omega)).le
            rcases eq_or_lt_of_le hi3' with rfl | hi4
            · have hb_two : b (n + 3 - 2) = r * Q 0 := by simp [b]
              rw [hb_two] at hmem_two
              rcases mem_primeSupport.mp hmem_two with ⟨_, hp_dvd2, _⟩
              rcases hp_prime.dvd_mul.mp hp_dvd2 with hpr | hp0
              · have hlt : r < Q (n + 3 - (n + 2)) := hr_lt_Q _
                have hle : p ≤ r := Nat.le_of_dvd hr_prime.pos hpr
                omega
              · have hlt : Q 0 < Q (n + 3 - (n + 2)) := hQ_mono (by omega)
                have hle : p ≤ Q 0 := Nat.le_of_dvd (hQ_prime 0).pos hp0
                omega
            · have hb_two : b (i - 2) = Q (i - (n + 4)) * Q (i - (n + 3)) := by
                have h1 : ¬ i - 2 ≤ n := by omega
                have h2 : i - 2 ≠ n + 1 := by omega
                simp only [b, h1, h2, ↓reduceIte]
                rw [show i - 2 - (n + 2) = i - (n + 4) by omega,
                  show i - 2 - (n + 1) = i - (n + 3) by omega]
              rw [hb_two] at hmem_two
              rcases mem_primeSupport.mp hmem_two with ⟨_, hp_dvd2, _⟩
              rcases hp_prime.dvd_mul.mp hp_dvd2 with hpa | hpb
              · have hlt : Q (i - (n + 4)) < Q (i - (n + 2)) := hQ_mono (by omega)
                have hle : p ≤ Q (i - (n + 4)) := Nat.le_of_dvd (hQ_prime _).pos hpa
                omega
              · have hlt : Q (i - (n + 3)) < Q (i - (n + 2)) := hQ_mono (by omega)
                have hle : p ≤ Q (i - (n + 3)) := Nat.le_of_dvd (hQ_prime _).pos hpb
                omega

end SequencesAndContinuation

section EnotsWolleySequence

/-- One-step recursion operator defining `ewSeq`: `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 2`, and for `n ≥ 3`
the least unused natural number satisfying `IsLocallyAdmissible` relative to the previous two
terms (with fallback `0`, proved unreachable below). -/
noncomputable def ewStep (n : ℕ) (f : ∀ y, y < n → ℕ) : ℕ :=
  if h0 : n = 0 then 0
  else if h1 : n = 1 then 1
  else if h2 : n = 2 then 2
  else
    let prev := f (n - 1) (by omega)
    let twoPrev := f (n - 2) (by omega)
    let cond : ℕ → Prop := fun m =>
      (∀ i (hi : i ∈ Finset.Ico 1 n), f i (Finset.mem_Ico.mp hi).2 ≠ m) ∧
        IsLocallyAdmissible prev twoPrev m
    @dite ℕ (∃ m, cond m) (Classical.propDecidable _)
      (fun h => @Nat.find cond (Classical.decPred cond) h)
      (fun _ => 0)

/-- The Enots--Wolley sequence (OEIS A336957), 1-indexed for `n ≥ 1` with `ewSeq 0 = 0`,
`ewSeq 1 = 1`, `ewSeq 2 = 2`, and `ewSeq n` for `n ≥ 3` equal to the least unused positive
integer satisfying overlap, lag-two disjointness, and novelty. -/
noncomputable def ewSeq : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf ewStep

/-- Dummy value of `ewSeq` at index `0`. -/
@[simp]
theorem ewSeq_zero : ewSeq 0 = 0 := by
  rw [ewSeq, WellFounded.fix_eq]
  simp [ewStep]

/-- First seed `ewSeq 1 = 1`. -/
@[simp]
theorem ewSeq_one : ewSeq 1 = 1 := by
  rw [ewSeq, WellFounded.fix_eq]
  simp [ewStep]

/-- Second seed `ewSeq 2 = 2`. -/
@[simp]
theorem ewSeq_two : ewSeq 2 = 2 := by
  rw [ewSeq, WellFounded.fix_eq]
  simp [ewStep]

private theorem ewSeq_step_ge_three {n : ℕ} (hn : 3 ≤ n)
    (hex : ∃ m, (∀ i ∈ Finset.Ico 1 n, ewSeq i ≠ m) ∧
      IsLocallyAdmissible (ewSeq (n - 1)) (ewSeq (n - 2)) m) :
    ((∀ i ∈ Finset.Ico 1 n, ewSeq i ≠ ewSeq n) ∧
      IsLocallyAdmissible (ewSeq (n - 1)) (ewSeq (n - 2)) (ewSeq n)) ∧
    (∀ m < ewSeq n, ¬ ((∀ i ∈ Finset.Ico 1 n, ewSeq i ≠ m) ∧
      IsLocallyAdmissible (ewSeq (n - 1)) (ewSeq (n - 2)) m)) := by
  have heq : ewSeq n = ewStep n (fun y _ => ewSeq y) := by
    rw [ewSeq, WellFounded.fix_eq]
    rfl
  dsimp only [ewStep] at heq
  rw [dite_eq_right (by omega : n ≠ 0), dite_eq_right (by omega : n ≠ 1),
    dite_eq_right (by omega : n ≠ 2)] at heq
  rw [dite_eq_left hex] at heq
  rw [heq]
  exact ⟨@Nat.find_spec _ (Classical.decPred _) hex,
    fun m hm => @Nat.find_min _ (Classical.decPred _) hex m hm⟩

private theorem ewSeq_inductive_props (n : ℕ) :
    (1 ≤ n → 1 ≤ ewSeq n) ∧
    (2 ≤ n → IsNovel (ewSeq (n - 1)) (ewSeq n)) ∧
    (3 ≤ n → (∀ i ∈ Finset.Ico 1 n, ewSeq i ≠ ewSeq n) ∧
      IsLocallyAdmissible (ewSeq (n - 1)) (ewSeq (n - 2)) (ewSeq n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
    · simp [ewSeq_one]
    · rw [ewSeq_two, Nat.add_one_sub_one, ewSeq_one]
      refine ⟨fun _ => by omega, fun _ => ?_, fun h => by omega⟩
      refine ⟨2, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · exact mem_primeSupport.mpr ⟨Nat.prime_two, dvd_refl 2, by norm_num⟩
      · simp [primeSupport]
    · set m := k + 3
      have hm3 : 3 ≤ m := by omega
      have h_prev_nov : IsNovel (ewSeq (m - 2)) (ewSeq (m - 1)) := by
        have := (ih (m - 1) (by omega)).2.1 (by omega)
        rwa [show m - 1 - 1 = m - 2 by omega] at this
      rcases h_prev_nov with ⟨r, hr_sdiff⟩
      rw [Finset.mem_sdiff] at hr_sdiff
      rcases hr_sdiff with ⟨hr_mem, hr_not⟩
      let M : ℕ := (Finset.Ico 1 m).sup ewSeq
      obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (M + 1)
      have hq_not_prev : q ∉ primeSupport (ewSeq (m - 1)) := by
        intro hmem
        have hle : q ≤ ewSeq (m - 1) := Nat.le_of_dvd (by
          have := (ih (m - 1) (by omega)).1 (by omega)
          omega) (mem_primeSupport.mp hmem).2.1
        have hm_le : ewSeq (m - 1) ≤ M :=
          Finset.le_sup (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        omega
      have hq_not_two : q ∉ primeSupport (ewSeq (m - 2)) := by
        intro hmem
        have hle : q ≤ ewSeq (m - 2) := Nat.le_of_dvd (by
          have := (ih (m - 2) (by omega)).1 (by omega)
          omega) (mem_primeSupport.mp hmem).2.1
        have hm_le : ewSeq (m - 2) ≤ M :=
          Finset.le_sup (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        omega
      have hrp : r.Prime := (mem_primeSupport.mp hr_mem).1
      have hcand_adm : IsLocallyAdmissible (ewSeq (m - 1)) (ewSeq (m - 2)) (r * q) :=
        isLocallyAdmissible_mul_prime hr_mem hr_not hq_prime hq_not_prev hq_not_two
      have hcand_unused : ∀ i ∈ Finset.Ico 1 m, ewSeq i ≠ r * q := by
        intro i hi heq
        have hi_lt : i < m := (Finset.mem_Ico.mp hi).2
        have hi_pos : 1 ≤ ewSeq i := (ih i hi_lt).1 (Finset.mem_Ico.mp hi).1
        have hi_le : ewSeq i ≤ M := Finset.le_sup hi
        have hq_le : q ≤ r * q := Nat.le_mul_of_pos_left q hrp.pos
        omega
      have hex : ∃ u, (∀ i ∈ Finset.Ico 1 m, ewSeq i ≠ u) ∧
          IsLocallyAdmissible (ewSeq (m - 1)) (ewSeq (m - 2)) u :=
        ⟨r * q, hcand_unused, hcand_adm⟩
      have hspec := (ewSeq_step_ge_three hm3 hex).1
      refine ⟨fun _ => one_le_of_isLocallyAdmissible hspec.2, fun _ => hspec.2.2.2,
        fun _ => hspec⟩

/-- Every term `ewSeq n` for `n ≥ 1` is at least `1`. -/
theorem one_le_ewSeq {n : ℕ} (hn : 1 ≤ n) : 1 ≤ ewSeq n :=
  (ewSeq_inductive_props n).1 hn

/-- Every term `ewSeq n` for `n ≥ 1` is nonzero. -/
theorem ewSeq_ne_zero {n : ℕ} (hn : 1 ≤ n) : ewSeq n ≠ 0 := by
  have := one_le_ewSeq hn
  omega

/-- Every noninitial term `ewSeq n` (`n ≥ 2`) introduces a prime absent from `ewSeq (n - 1)`. -/
theorem isNovel_ewSeq {n : ℕ} (hn : 2 ≤ n) : IsNovel (ewSeq (n - 1)) (ewSeq n) :=
  (ewSeq_inductive_props n).2.1 hn

/-- At every index `n ≥ 3`, an unused locally admissible candidate exists. -/
theorem exists_admissible_candidate {n : ℕ} (hn : 3 ≤ n) :
    ∃ m, (∀ i ∈ Finset.Ico 1 n, ewSeq i ≠ m) ∧
      IsLocallyAdmissible (ewSeq (n - 1)) (ewSeq (n - 2)) m := by
  have h := (ewSeq_inductive_props n).2.2 hn
  exact ⟨ewSeq n, h.1, h.2⟩

/-- For `n ≥ 3`, `ewSeq n` is the least unused locally admissible natural number. -/
theorem ewSeq_ge_three_eq_find {n : ℕ} (hn : 3 ≤ n) :
    ewSeq n = Nat.find (exists_admissible_candidate hn) := by
  have h := ewSeq_step_ge_three hn (exists_admissible_candidate hn)
  symm
  exact (Nat.find_eq_iff (exists_admissible_candidate hn)).mpr h

/-- For `n ≥ 3`, `ewSeq n` is locally admissible after `(ewSeq (n - 1), ewSeq (n - 2))`. -/
theorem ewSeq_isLocallyAdmissible {n : ℕ} (hn : 3 ≤ n) :
    IsLocallyAdmissible (ewSeq (n - 1)) (ewSeq (n - 2)) (ewSeq n) :=
  ((ewSeq_inductive_props n).2.2 hn).2

/-- For `n ≥ 3`, `ewSeq n` belongs to `eligibleSet`. -/
theorem ewSeq_mem_eligibleSet {n : ℕ} (hn : 3 ≤ n) : ewSeq n ∈ eligibleSet :=
  mem_eligibleSet_of_isLocallyAdmissible (ewSeq_isLocallyAdmissible hn)

/-- `ewSeq` is injective on indices `n ≥ 1`. -/
theorem ewSeq_injective : Set.InjOn ewSeq (Set.Ici 1) := by
  intro i hi j hj hij
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · have hj3 : 3 ≤ j := by
      by_contra hj2
      have : i = 1 ∧ j = 2 := by omega
      rw [this.1, this.2, ewSeq_one, ewSeq_two] at hij
      omega
    exact absurd hij (((ewSeq_inductive_props j).2.2 hj3).1 i (Finset.mem_Ico.mpr ⟨hi, hlt⟩))
  · rfl
  · have hi3 : 3 ≤ i := by
      by_contra hi2
      have : j = 1 ∧ i = 2 := by omega
      rw [this.1, this.2, ewSeq_one, ewSeq_two] at hij
      omega
    exact absurd hij.symm (((ewSeq_inductive_props i).2.2 hi3).1 j (Finset.mem_Ico.mpr ⟨hj, hlt⟩))

/-- `ewSeq` satisfies `IsEWSeq`. -/
theorem ewSeq_isEWSeq : IsEWSeq ewSeq := by
  refine ⟨ewSeq_one, ewSeq_two, fun i hi => one_le_ewSeq hi, ewSeq_injective, fun i hi => ?_⟩
  have hadm := ewSeq_isLocallyAdmissible hi
  exact ⟨hadm.1, hadm.2.1⟩

/-- Greedy bound: for `n ≥ 3`, `ewSeq n` is at most any unused locally admissible candidate `m`. -/
theorem ewSeq_le_of_isLocallyAdmissible {n m : ℕ} (hn : 3 ≤ n)
    (hunused : ∀ i, 1 ≤ i → i < n → ewSeq i ≠ m)
    (hadm : IsLocallyAdmissible (ewSeq (n - 1)) (ewSeq (n - 2)) m) : ewSeq n ≤ m := by
  rw [ewSeq_ge_three_eq_find hn]
  exact Nat.find_min' (exists_admissible_candidate hn)
    ⟨fun i hi => hunused i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2, hadm⟩

/-- `ewSeq` is the lexicographically earliest infinite sequence satisfying `IsEWSeq`. -/
theorem ewSeq_isLexEarliest :
    ∀ b, IsEWSeq b → Set.EqOn ewSeq b (Set.Ici 1) ∨ LexEarlier ewSeq b := by
  intro b hb
  by_cases heq : Set.EqOn ewSeq b (Set.Ici 1)
  · exact Or.inl heq
  · right
    classical
    have hex : ∃ k, 1 ≤ k ∧ ewSeq k ≠ b k := by
      change ¬ ∀ ⦃k⦄, 1 ≤ k → ewSeq k = b k at heq
      push Not at heq
      exact heq
    let k := Nat.find hex
    have hk_spec : 1 ≤ k ∧ ewSeq k ≠ b k := Nat.find_spec hex
    have hk_min : ∀ i, 1 ≤ i → i < k → ewSeq i = b i := by
      intro i hi hilt
      by_contra hne
      exact Nat.find_min hex hilt ⟨hi, hne⟩
    have hk3 : 3 ≤ k := by
      by_contra hk2
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with h1 | h2
      · rw [h1, ewSeq_one, hb.1] at hk_spec
        exact hk_spec.2 rfl
      · rw [h2, ewSeq_two, hb.2.1] at hk_spec
        exact hk_spec.2 rfl
    have hunused : ∀ i, 1 ≤ i → i < k → ewSeq i ≠ b k := by
      intro i hi hilt heqi
      rw [hk_min i hi hilt] at heqi
      have hijk := hb.2.2.2.1 hi hk_spec.1 heqi
      omega
    have hadm_b : IsLocallyAdmissible (b (k - 1)) (b (k - 2)) (b k) :=
      ⟨(hb.2.2.2.2 k hk3).1, (hb.2.2.2.2 k hk3).2, isNovel_of_isEWSeq hb hk3⟩
    have hadm : IsLocallyAdmissible (ewSeq (k - 1)) (ewSeq (k - 2)) (b k) := by
      rwa [hk_min (k - 1) (by omega) (by omega), hk_min (k - 2) (by omega) (by omega)]
    have hle : ewSeq k ≤ b k := ewSeq_le_of_isLocallyAdmissible hk3 hunused hadm
    exact ⟨k, hk_spec.1, hk_min, lt_of_le_of_ne hle hk_spec.2⟩

private theorem mul_le_of_two_distinct_prime_dvd {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) (hm : m ≠ 0) : p * q ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
    (((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpm hqm)

private theorem eq_of_prime_dvd_mul_of_ne {p a b : ℕ} (hp : p.Prime) (ha : a.Prime)
    (hb : b.Prime) (hdvd : p ∣ a * b) (hne : p ≠ a) : p = b := by
  rcases hp.dvd_mul.mp hdvd with hpa | hpb
  · exact absurd ((Nat.dvd_prime ha).mp hpa |>.resolve_left hp.ne_one) hne
  · exact (Nat.dvd_prime hb).mp hpb |>.resolve_left hp.ne_one

/-- `ewSeq 3 = 6`. -/
theorem ewSeq_three : ewSeq 3 = 6 := by
  rw [ewSeq_ge_three_eq_find (by norm_num), Nat.find_eq_iff]
  refine ⟨⟨fun i hi => ?_, ?_⟩, fun m hm hcond => ?_⟩
  · rcases Finset.mem_Ico.mp hi with ⟨hi1, hi2⟩
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> simp
  · rw [ewSeq_two, ewSeq_one]
    refine ⟨⟨2, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩, ?_, ⟨3, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩⟩
    · exact mem_primeSupport.mpr ⟨Nat.prime_two, by norm_num, by norm_num⟩
    · exact mem_primeSupport.mpr ⟨Nat.prime_two, dvd_refl 2, by norm_num⟩
    · simp [IsLagTwoDisjoint, primeSupport]
    · exact mem_primeSupport.mpr ⟨Nat.prime_three, by norm_num, by norm_num⟩
    · simp [primeSupport]
  · have hadm := hcond.2
    rw [ewSeq_two, ewSeq_one] at hadm
    rcases hadm.1 with ⟨p, hp⟩
    rw [Finset.mem_inter] at hp
    rcases mem_primeSupport.mp hp.1 with ⟨hp_prime, hpm, hm0⟩
    have hp2 : p = 2 := by
      have hd := (mem_primeSupport.mp hp.2).2.1
      exact (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp_prime.ne_one
    rcases hadm.2.2 with ⟨q, hq⟩
    rw [Finset.mem_sdiff] at hq
    rcases mem_primeSupport.mp hq.1 with ⟨hq_prime, hqm, _⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hq.2 (mem_primeSupport.mpr ⟨Nat.prime_two, dvd_refl 2, by norm_num⟩)
    have hq3 : 3 ≤ q := by have := hq_prime.two_le; omega
    have hle : 2 * q ≤ m := mul_le_of_two_distinct_prime_dvd Nat.prime_two hq_prime hq2.symm
      (hp2 ▸ hpm) hqm hm0
    omega

/-- `ewSeq 4 = 15`. -/
theorem ewSeq_four : ewSeq 4 = 15 := by
  rw [ewSeq_ge_three_eq_find (by norm_num), Nat.find_eq_iff]
  refine ⟨⟨fun i hi => ?_, ?_⟩, fun m hm hcond => ?_⟩
  · rcases Finset.mem_Ico.mp hi with ⟨hi1, hi2⟩
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;> simp [ewSeq_three]
  · rw [show 4 - 1 = 3 by norm_num, show 4 - 2 = 2 by norm_num, ewSeq_three, ewSeq_two]
    refine ⟨⟨3, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩, ?_, ⟨5, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩⟩
    · exact mem_primeSupport.mpr ⟨Nat.prime_three, by norm_num, by norm_num⟩
    · exact mem_primeSupport.mpr ⟨Nat.prime_three, by norm_num, by norm_num⟩
    · rw [isLagTwoDisjoint_iff]
      intro p hp h2
      have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp
        (mem_primeSupport.mp h2).2.1 |>.resolve_left (mem_primeSupport.mp h2).1.ne_one
      have hpd : p ∣ 15 := (mem_primeSupport.mp hp).2.1
      rw [hp2] at hpd
      omega
    · exact mem_primeSupport.mpr ⟨by decide, by norm_num, by norm_num⟩
    · intro h6
      have := (mem_primeSupport.mp h6).2.1
      omega
  · have hadm := hcond.2
    rw [show 4 - 1 = 3 by norm_num, show 4 - 2 = 2 by norm_num, ewSeq_three, ewSeq_two] at hadm
    rcases hadm.1 with ⟨p, hp⟩
    rw [Finset.mem_inter] at hp
    rcases mem_primeSupport.mp hp.1 with ⟨hp_prime, hpm, hm0⟩
    have hp_not2 : p ≠ 2 := by
      rintro rfl
      exact isLagTwoDisjoint_iff.mp hadm.2.1 2 hp.1
        (mem_primeSupport.mpr ⟨Nat.prime_two, dvd_refl 2, by norm_num⟩)
    have hp3 : p = 3 := eq_of_prime_dvd_mul_of_ne hp_prime Nat.prime_two Nat.prime_three
      (mem_primeSupport.mp hp.2).2.1 hp_not2
    rcases hadm.2.2 with ⟨q, hq⟩
    rw [Finset.mem_sdiff] at hq
    rcases mem_primeSupport.mp hq.1 with ⟨hq_prime, hqm, _⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hq.2 (mem_primeSupport.mpr ⟨Nat.prime_two, by norm_num, by norm_num⟩)
    have hq3 : q ≠ 3 := by
      rintro rfl
      exact hq.2 (mem_primeSupport.mpr ⟨Nat.prime_three, by norm_num, by norm_num⟩)
    have hq5 : 5 ≤ q := by
      have := hq_prime.two_le
      have hq4 : q ≠ 4 := fun h => by rw [h] at hq_prime; exact absurd hq_prime (by decide)
      omega
    have hle : 3 * q ≤ m := mul_le_of_two_distinct_prime_dvd Nat.prime_three hq_prime hq3.symm
      (hp3 ▸ hpm) hqm hm0
    omega

/-- `ewSeq 5 = 35`. -/
theorem ewSeq_five : ewSeq 5 = 35 := by
  rw [ewSeq_ge_three_eq_find (by norm_num), Nat.find_eq_iff]
  refine ⟨⟨fun i hi => ?_, ?_⟩, fun m hm hcond => ?_⟩
  · rcases Finset.mem_Ico.mp hi with ⟨hi1, hi2⟩
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;>
      simp [ewSeq_three, ewSeq_four]
  · rw [show 5 - 1 = 4 by norm_num, show 5 - 2 = 3 by norm_num, ewSeq_four, ewSeq_three]
    refine ⟨⟨5, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩, ?_, ⟨7, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩⟩
    · exact mem_primeSupport.mpr ⟨by decide, by norm_num, by norm_num⟩
    · exact mem_primeSupport.mpr ⟨by decide, by norm_num, by norm_num⟩
    · rw [isLagTwoDisjoint_iff]
      intro p hp h6
      rcases mem_primeSupport.mp h6 with ⟨hp_prime, hpd6, _⟩
      have hpm : p ∣ 35 := (mem_primeSupport.mp hp).2.1
      rw [show (6 : ℕ) = 2 * 3 by norm_num] at hpd6
      rcases hp_prime.dvd_mul.mp hpd6 with hp2 | hp3
      · have hp_eq : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp_prime.ne_one
        rw [hp_eq] at hpm
        omega
      · have hp_eq : p = 3 :=
          (Nat.dvd_prime Nat.prime_three).mp hp3 |>.resolve_left hp_prime.ne_one
        rw [hp_eq] at hpm
        omega
    · exact mem_primeSupport.mpr ⟨by decide, by norm_num, by norm_num⟩
    · intro h15
      have := (mem_primeSupport.mp h15).2.1
      omega
  · have hadm := hcond.2
    rw [show 5 - 1 = 4 by norm_num, show 5 - 2 = 3 by norm_num, ewSeq_four, ewSeq_three] at hadm
    rcases hadm.1 with ⟨p, hp⟩
    rw [Finset.mem_inter] at hp
    rcases mem_primeSupport.mp hp.1 with ⟨hp_prime, hpm, hm0⟩
    have hp_not3 : p ≠ 3 := by
      rintro rfl
      exact isLagTwoDisjoint_iff.mp hadm.2.1 3 hp.1
        (mem_primeSupport.mpr ⟨Nat.prime_three, by norm_num, by norm_num⟩)
    have hp5 : p = 5 := eq_of_prime_dvd_mul_of_ne hp_prime Nat.prime_three (by decide)
      (mem_primeSupport.mp hp.2).2.1 hp_not3
    rcases hadm.2.2 with ⟨q, hq⟩
    rw [Finset.mem_sdiff] at hq
    rcases mem_primeSupport.mp hq.1 with ⟨hq_prime, hqm, _⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact isLagTwoDisjoint_iff.mp hadm.2.1 2 hq.1
        (mem_primeSupport.mpr ⟨Nat.prime_two, by norm_num, by norm_num⟩)
    have hq3 : q ≠ 3 := by
      rintro rfl
      exact hq.2 (mem_primeSupport.mpr ⟨Nat.prime_three, by norm_num, by norm_num⟩)
    have hq5 : q ≠ 5 := by
      rintro rfl
      exact hq.2 (mem_primeSupport.mpr ⟨by decide, by norm_num, by norm_num⟩)
    have hq7 : 7 ≤ q := by
      have := hq_prime.two_le
      have hq4 : q ≠ 4 := fun h => by rw [h] at hq_prime; exact absurd hq_prime (by decide)
      have hq6 : q ≠ 6 := fun h => by rw [h] at hq_prime; exact absurd hq_prime (by decide)
      omega
    have hle : 5 * q ≤ m := mul_le_of_two_distinct_prime_dvd (by decide) hq_prime hq5.symm
      (hp5 ▸ hpm) hqm hm0
    omega

/-- `ewSeq 6 = 14`. -/
theorem ewSeq_six : ewSeq 6 = 14 := by
  rw [ewSeq_ge_three_eq_find (by norm_num), Nat.find_eq_iff]
  refine ⟨⟨fun i hi => ?_, ?_⟩, fun m hm hcond => ?_⟩
  · rcases Finset.mem_Ico.mp hi with ⟨hi1, hi2⟩
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl <;> simp [ewSeq_three, ewSeq_four, ewSeq_five]
  · rw [show 6 - 1 = 5 by norm_num, show 6 - 2 = 4 by norm_num, ewSeq_five, ewSeq_four]
    refine ⟨⟨7, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩, ?_, ⟨2, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩⟩
    · exact mem_primeSupport.mpr ⟨by decide, by norm_num, by norm_num⟩
    · exact mem_primeSupport.mpr ⟨by decide, by norm_num, by norm_num⟩
    · rw [isLagTwoDisjoint_iff]
      intro p hp h15
      rcases mem_primeSupport.mp h15 with ⟨hp_prime, hpd15, _⟩
      have hpm : p ∣ 14 := (mem_primeSupport.mp hp).2.1
      rw [show (15 : ℕ) = 3 * 5 by norm_num] at hpd15
      rcases hp_prime.dvd_mul.mp hpd15 with hp3 | hp5
      · have hp_eq : p = 3 :=
          (Nat.dvd_prime Nat.prime_three).mp hp3 |>.resolve_left hp_prime.ne_one
        rw [hp_eq] at hpm
        omega
      · have hp_eq : p = 5 := (Nat.dvd_prime (by decide)).mp hp5 |>.resolve_left hp_prime.ne_one
        rw [hp_eq] at hpm
        omega
    · exact mem_primeSupport.mpr ⟨Nat.prime_two, by norm_num, by norm_num⟩
    · intro h35
      have := (mem_primeSupport.mp h35).2.1
      omega
  · have hadm := hcond.2
    rw [show 6 - 1 = 5 by norm_num, show 6 - 2 = 4 by norm_num, ewSeq_five, ewSeq_four] at hadm
    rcases hadm.1 with ⟨p, hp⟩
    rw [Finset.mem_inter] at hp
    rcases mem_primeSupport.mp hp.1 with ⟨hp_prime, hpm, hm0⟩
    have hp_not5 : p ≠ 5 := by
      rintro rfl
      exact isLagTwoDisjoint_iff.mp hadm.2.1 5 hp.1
        (mem_primeSupport.mpr ⟨by decide, by norm_num, by norm_num⟩)
    have hp7 : p = 7 := eq_of_prime_dvd_mul_of_ne hp_prime (by decide) (by decide)
      (mem_primeSupport.mp hp.2).2.1 hp_not5
    rcases hadm.2.2 with ⟨q, hq⟩
    rw [Finset.mem_sdiff] at hq
    rcases mem_primeSupport.mp hq.1 with ⟨hq_prime, hqm, _⟩
    have hq7 : q ≠ 7 := by
      rintro rfl
      exact hq.2 (mem_primeSupport.mpr ⟨by decide, by norm_num, by norm_num⟩)
    have hq2 : 2 ≤ q := hq_prime.two_le
    have hle : 7 * q ≤ m := mul_le_of_two_distinct_prime_dvd (by decide) hq_prime hq7.symm
      (hp7 ▸ hpm) hqm hm0
    omega

/-- At index `n ≥ 3`, every locally admissible integer strictly smaller than `ewSeq n` has
already occurred at an earlier index `1 ≤ j < n`. -/
theorem exists_index_lt_of_lt_ewSeq_of_isLocallyAdmissible {n m : ℕ} (hn : 3 ≤ n)
    (hadm : IsLocallyAdmissible (ewSeq (n - 1)) (ewSeq (n - 2)) m) (hlt : m < ewSeq n) :
    ∃ j, 1 ≤ j ∧ j < n ∧ ewSeq j = m := by
  by_contra hnone
  push Not at hnone
  have hle : ewSeq n ≤ m := ewSeq_le_of_isLocallyAdmissible hn hnone hadm
  omega

/-- If an integer `m` never occurs in `ewSeq`, then there is an index `N₀` after which `m` is
never locally admissible. -/
theorem eventually_not_isLocallyAdmissible_of_not_mem_range {m : ℕ}
    (hnot : ∀ n, 1 ≤ n → ewSeq n ≠ m) :
    ∃ N₀, ∀ n, N₀ < n → ¬ IsLocallyAdmissible (ewSeq (n - 1)) (ewSeq (n - 2)) m := by
  have himg : (ewSeq '' { n : ℕ | 1 ≤ n ∧ ewSeq n < m }).Finite := by
    refine (Set.finite_lt_nat m).subset ?_
    rintro _ ⟨n, ⟨_, hlt⟩, rfl⟩
    exact hlt
  have hfin : { n : ℕ | 1 ≤ n ∧ ewSeq n < m }.Finite :=
    himg.of_finite_image (fun a ha b hb hab => ewSeq_injective ha.1 hb.1 hab)
  obtain ⟨N₁, hN₁⟩ := hfin.bddAbove
  refine ⟨max 2 N₁, fun n hn hadm => ?_⟩
  have hn3 : 3 ≤ n := by omega
  have hunused : ∀ i, 1 ≤ i → i < n → ewSeq i ≠ m := fun i hi _ => hnot i hi
  have hle : ewSeq n ≤ m := ewSeq_le_of_isLocallyAdmissible hn3 hunused hadm
  have hne : ewSeq n ≠ m := hnot n (by omega)
  have hmem : n ∈ { k : ℕ | 1 ≤ k ∧ ewSeq k < m } := ⟨by omega, lt_of_le_of_ne hle hne⟩
  have hleN₁ : n ≤ N₁ := hN₁ hmem
  omega

end EnotsWolleySequence

section PrimeDebuts

/-- A prime `q` is unseen before index `n` if it divides no `ewSeq i` with `1 ≤ i < n`. -/
def IsUnseenBefore (q n : ℕ) : Prop :=
  q.Prime ∧ ∀ i, 1 ≤ i → i < n → ¬ q ∣ ewSeq i

/-- Definitional unfolding of `IsUnseenBefore`. -/
theorem isUnseenBefore_def (q n : ℕ) :
    IsUnseenBefore q n ↔ q.Prime ∧ ∀ i, 1 ≤ i → i < n → ¬ q ∣ ewSeq i :=
  Iff.rfl

/-- A prime `q` debuts at index `n` if `1 ≤ n`, `q` is unseen before `n`, and `q` divides
`ewSeq n` (since `ewSeq 1 = 1`, every prime debut occurs at `n ≥ 2`). -/
def DebutsAt (q n : ℕ) : Prop :=
  1 ≤ n ∧ IsUnseenBefore q n ∧ q ∣ ewSeq n

/-- Definitional unfolding of `DebutsAt`. -/
theorem debutsAt_def (q n : ℕ) :
    DebutsAt q n ↔ 1 ≤ n ∧ IsUnseenBefore q n ∧ q ∣ ewSeq n :=
  Iff.rfl

/-- The prime `2` debuts at index `2`. -/
theorem debutsAt_two_two : DebutsAt 2 2 := by
  refine ⟨by norm_num, ⟨Nat.prime_two, fun i hi1 hi2 => ?_⟩, ?_⟩
  · have : i = 1 := by omega
    rw [this, ewSeq_one]
    norm_num
  · rw [ewSeq_two]

/-- Every prime debut occurs at an index `n ≥ 2`. -/
theorem two_le_of_debutsAt {q n : ℕ} (hq : DebutsAt q n) : 2 ≤ n := by
  have hn : 1 ≤ n := hq.1
  by_contra hn2
  have hn1 : n = 1 := by omega
  rw [debutsAt_def, hn1, ewSeq_one] at hq
  exact hq.2.1.1.not_dvd_one hq.2.2

/-- If a prime `q` debuts at index `n ≥ 3`, then `ewSeq n = b * q` for a unique prime `b`
dividing `ewSeq (n - 1)`. -/
theorem exists_prime_eq_mul_of_debutsAt {q n : ℕ} (hq : DebutsAt q n) (hn : 3 ≤ n) :
    ∃! b : ℕ, b.Prime ∧ b ∣ ewSeq (n - 1) ∧ ewSeq n = b * q := by
  have hadm := ewSeq_isLocallyAdmissible hn
  rcases hadm.1 with ⟨b, hb⟩
  rw [Finset.mem_inter] at hb
  rcases mem_primeSupport.mp hb.1 with ⟨hb_prime, hbdn, hn0⟩
  rcases mem_primeSupport.mp hb.2 with ⟨_, hbdp, _⟩
  have hb_not_two : b ∉ primeSupport (ewSeq (n - 2)) :=
    isLagTwoDisjoint_iff.mp hadm.2.1 b hb.1
  have hq_prime : q.Prime := hq.2.1.1
  have hq_not_prev : q ∉ primeSupport (ewSeq (n - 1)) := by
    intro hmem
    exact hq.2.1.2 (n - 1) (by omega) (by omega) (mem_primeSupport.mp hmem).2.1
  have hq_not_two : q ∉ primeSupport (ewSeq (n - 2)) := by
    intro hmem
    exact hq.2.1.2 (n - 2) (by omega) (by omega) (mem_primeSupport.mp hmem).2.1
  have hbq_adm : IsLocallyAdmissible (ewSeq (n - 1)) (ewSeq (n - 2)) (b * q) :=
    isLocallyAdmissible_mul_prime hb.2 hb_not_two hq_prime hq_not_prev hq_not_two
  have hbq_unused : ∀ i, 1 ≤ i → i < n → ewSeq i ≠ b * q := by
    intro i hi1 hin heq
    exact hq.2.1.2 i hi1 hin (by rw [heq]; exact dvd_mul_left q b)
  have hle : ewSeq n ≤ b * q := ewSeq_le_of_isLocallyAdmissible hn hbq_unused hbq_adm
  have hbq_ne : b ≠ q := fun heq => hq_not_prev (heq ▸ hb.2)
  have hge : b * q ≤ ewSeq n :=
    mul_le_of_two_distinct_prime_dvd hb_prime hq_prime hbq_ne hbdn hq.2.2 hn0
  have heq : ewSeq n = b * q := le_antisymm hle hge
  refine ⟨b, ⟨hb_prime, hbdp, heq⟩, ?_⟩
  rintro b' ⟨_, _, hb'eq⟩
  exact Nat.mul_right_cancel hq_prime.pos (hb'eq.symm.trans heq)

/-- At most one prime debuts at a given index `n ≥ 3`. -/
theorem debutsAt_unique {q₁ q₂ n : ℕ} (hq₁ : DebutsAt q₁ n) (hq₂ : DebutsAt q₂ n)
    (hn : 3 ≤ n) : q₁ = q₂ := by
  obtain ⟨b, ⟨hb_prime, hbd, heq⟩, _⟩ := exists_prime_eq_mul_of_debutsAt hq₁ hn
  have hq2_dvd : q₂ ∣ b * q₁ := heq ▸ hq₂.2.2
  have hq2_not_b : q₂ ≠ b := fun h => hq₂.2.1.2 (n - 1) (by omega) (by omega) (h ▸ hbd)
  exact (eq_of_prime_dvd_mul_of_ne hq₂.2.1.1 hb_prime hq₁.2.1.1 hq2_dvd hq2_not_b).symm

/-- If `q₁` debuts at `n₁` and `q₂` is still unseen through index `n₁`, then `q₁ < q₂`. -/
theorem lt_of_debutsAt_of_isUnseenBefore {q₁ q₂ n₁ : ℕ} (hq₁ : DebutsAt q₁ n₁)
    (hq₂ : IsUnseenBefore q₂ (n₁ + 1)) : q₁ < q₂ := by
  have hn₁ : 2 ≤ n₁ := two_le_of_debutsAt hq₁
  have hne : q₁ ≠ q₂ := fun h => hq₂.2 n₁ (by omega) (by omega) (h ▸ hq₁.2.2)
  rcases eq_or_lt_of_le hn₁ with rfl | hn3
  · have hq1_eq2 : q₁ = 2 := by
      have hd : q₁ ∣ 2 := ewSeq_two ▸ hq₁.2.2
      exact (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq₁.2.1.1.ne_one
    have h2le : 2 ≤ q₂ := hq₂.1.two_le
    omega
  · obtain ⟨b, ⟨hb_prime, hbd_prev, heq⟩, _⟩ := exists_prime_eq_mul_of_debutsAt hq₁ hn3
    have hb_mem_n : b ∈ primeSupport (ewSeq n₁) :=
      mem_primeSupport.mpr
        ⟨hb_prime, by rw [heq]; exact dvd_mul_right b q₁, ewSeq_ne_zero (by omega)⟩
    have hb_mem_prev : b ∈ primeSupport (ewSeq (n₁ - 1)) :=
      mem_primeSupport.mpr ⟨hb_prime, hbd_prev, ewSeq_ne_zero (by omega)⟩
    have hb_not_two : b ∉ primeSupport (ewSeq (n₁ - 2)) :=
      isLagTwoDisjoint_iff.mp (ewSeq_isLocallyAdmissible hn3).2.1 b hb_mem_n
    have hq2_not_prev : q₂ ∉ primeSupport (ewSeq (n₁ - 1)) := fun hmem =>
      hq₂.2 (n₁ - 1) (by omega) (by omega) (mem_primeSupport.mp hmem).2.1
    have hq2_not_two : q₂ ∉ primeSupport (ewSeq (n₁ - 2)) := fun hmem =>
      hq₂.2 (n₁ - 2) (by omega) (by omega) (mem_primeSupport.mp hmem).2.1
    have hbq_adm : IsLocallyAdmissible (ewSeq (n₁ - 1)) (ewSeq (n₁ - 2)) (b * q₂) :=
      isLocallyAdmissible_mul_prime hb_mem_prev hb_not_two hq₂.1 hq2_not_prev hq2_not_two
    have hbq_unused : ∀ i, 1 ≤ i → i < n₁ → ewSeq i ≠ b * q₂ := by
      intro i hi1 hin hi_eq
      exact hq₂.2 i hi1 (by omega) (by rw [hi_eq]; exact dvd_mul_left q₂ b)
    have hle : b * q₁ ≤ b * q₂ := by
      rw [← heq]
      exact ewSeq_le_of_isLocallyAdmissible hn3 hbq_unused hbq_adm
    have hle_q : q₁ ≤ q₂ := Nat.le_of_mul_le_mul_left hle hb_prime.pos
    exact lt_of_le_of_ne hle_q hne

/-- Prime debuts occur in strictly increasing prime order. -/
theorem lt_of_debutsAt_lt {q₁ q₂ n₁ n₂ : ℕ} (hq₁ : DebutsAt q₁ n₁) (hq₂ : DebutsAt q₂ n₂)
    (hlt : n₁ < n₂) : q₁ < q₂ := by
  refine lt_of_debutsAt_of_isUnseenBefore hq₁ ⟨hq₂.2.1.1, fun i hi1 hi => ?_⟩
  exact hq₂.2.1.2 i hi1 (by omega)

/-- If a prime `r` divides `ewSeq k` for some `k ≥ 1`, then `r` debuts at some index `d` with
`2 ≤ d ≤ k`. -/
theorem exists_debutsAt_le_of_dvd {r k : ℕ} (hr : r.Prime) (hk : 1 ≤ k) (hdvd : r ∣ ewSeq k) :
    ∃ d, 2 ≤ d ∧ d ≤ k ∧ DebutsAt r d := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ r ∣ ewSeq m := ⟨k, hk, hdvd⟩
  let d := Nat.find hex
  have hd_spec : 1 ≤ d ∧ r ∣ ewSeq d := Nat.find_spec hex
  have hd_le : d ≤ k := Nat.find_min' hex ⟨hk, hdvd⟩
  have hd2 : 2 ≤ d := by
    by_contra hd1
    have : d = 1 := by omega
    rw [this, ewSeq_one] at hd_spec
    exact hr.not_dvd_one hd_spec.2
  have hunseen : IsUnseenBefore r d := by
    refine ⟨hr, fun i hi1 hid hdi => ?_⟩
    exact Nat.find_min hex hid ⟨hi1, hdi⟩
  exact ⟨d, hd2, hd_le, hd_spec.1, hunseen, hd_spec.2⟩

/-- The prefix maximum `M_N = max_{1 ≤ i ≤ N} ewSeq i`. -/
noncomputable def prefixMax (N : ℕ) : ℕ :=
  (Finset.Icc 1 N).sup ewSeq

/-- Definitional unfolding of `prefixMax`. -/
theorem prefixMax_def (N : ℕ) : prefixMax N = (Finset.Icc 1 N).sup ewSeq := rfl

/-- Every term `ewSeq i` with `1 ≤ i ≤ N` is at most `prefixMax N`. -/
theorem ewSeq_le_prefixMax {i N : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ N) :
    ewSeq i ≤ prefixMax N :=
  Finset.le_sup (Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩)

/-- `prefixMax` is monotone in `N`. -/
theorem prefixMax_mono : Monotone prefixMax := by
  intro a b hab
  exact Finset.sup_mono (Finset.Icc_subset_Icc_right hab)

/-- For `N ≥ 1`, `prefixMax N` is attained at some index `i ∈ [1, N]`. -/
theorem exists_eq_prefixMax {N : ℕ} (hN : 1 ≤ N) :
    ∃ i ∈ Finset.Icc 1 N, ewSeq i = prefixMax N := by
  have hne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 N) hne ewSeq
  exact ⟨i, hi, heq.symm⟩

/-- Pigeonhole lower bound `N ≤ prefixMax N`. -/
theorem le_prefixMax (N : ℕ) : N ≤ prefixMax N := by
  have himg : Finset.image ewSeq (Finset.Icc 1 N) ⊆ Finset.Icc 1 (prefixMax N) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hiN⟩
    exact Finset.mem_Icc.mpr ⟨one_le_ewSeq hi1, ewSeq_le_prefixMax hi1 hiN⟩
  have hinj : Set.InjOn ewSeq (Finset.Icc 1 N : Set ℕ) :=
    ewSeq_injective.mono fun i hi => (Finset.mem_coe.mp hi |> Finset.mem_Icc.mp).1
  calc
    N = (Finset.Icc 1 N).card := by simp
    _ = (Finset.image ewSeq (Finset.Icc 1 N)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (prefixMax N)).card := Finset.card_le_card himg
    _ = prefixMax N := by simp

/-- For every `N`, there exists a prime dividing none of `ewSeq 1, ..., ewSeq N`. -/
theorem exists_unseen_prime (N : ℕ) :
    ∃ q, q.Prime ∧ ∀ i ∈ Finset.Icc 1 N, ¬ q ∣ ewSeq i := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (prefixMax N + 1)
  refine ⟨q, hq_prime, fun i hi hdvd => ?_⟩
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hiN⟩
  have hle : q ≤ ewSeq i := Nat.le_of_dvd (one_le_ewSeq hi1) hdvd
  have hmax : ewSeq i ≤ prefixMax N := ewSeq_le_prefixMax hi1 hiN
  omega

/-- The least prime `Q_N` not dividing any of `ewSeq 1, ..., ewSeq N`. -/
noncomputable def leastUnseenPrime (N : ℕ) : ℕ :=
  Nat.find (exists_unseen_prime N)

/-- `leastUnseenPrime N` is prime. -/
theorem leastUnseenPrime_prime (N : ℕ) : (leastUnseenPrime N).Prime :=
  (Nat.find_spec (exists_unseen_prime N)).1

/-- `leastUnseenPrime N` divides no term `ewSeq i` with `1 ≤ i ≤ N`. -/
theorem not_dvd_ewSeq_of_le_leastUnseenPrime {N i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ N) :
    ¬ leastUnseenPrime N ∣ ewSeq i :=
  (Nat.find_spec (exists_unseen_prime N)).2 i (Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩)

/-- Every prime smaller than `leastUnseenPrime N` divides some `ewSeq i` with `1 ≤ i ≤ N`. -/
theorem dvd_ewSeq_of_prime_lt_leastUnseenPrime {N p : ℕ} (hp : p.Prime)
    (hlt : p < leastUnseenPrime N) : ∃ i, 1 ≤ i ∧ i ≤ N ∧ p ∣ ewSeq i := by
  have hmin := Nat.find_min (exists_unseen_prime N) hlt
  push Not at hmin
  rcases hmin hp with ⟨i, hi, hdvd⟩
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hiN⟩
  exact ⟨i, hi1, hiN, hdvd⟩

/-- For `N ≥ 2`, `3 ≤ leastUnseenPrime N`. -/
theorem three_le_leastUnseenPrime {N : ℕ} (hN : 2 ≤ N) : 3 ≤ leastUnseenPrime N := by
  have hp := leastUnseenPrime_prime N
  have h2le : 2 ≤ leastUnseenPrime N := hp.two_le
  have hne2 : leastUnseenPrime N ≠ 2 := by
    intro h
    have hd := not_dvd_ewSeq_of_le_leastUnseenPrime (N := N) (i := 2) (by omega) hN
    rw [h, ewSeq_two] at hd
    exact hd (dvd_refl 2)
  omega

/-- `leastUnseenPrime N` is unseen before index `N + 1`. -/
theorem isUnseenBefore_leastUnseenPrime (N : ℕ) :
    IsUnseenBefore (leastUnseenPrime N) (N + 1) :=
  ⟨leastUnseenPrime_prime N, fun _ hi1 hiN =>
    not_dvd_ewSeq_of_le_leastUnseenPrime hi1 (Nat.lt_succ_iff.mp hiN)⟩

/-- For every `N ≥ 2`, the prefix maximum `prefixMax N` is strictly less than
`(leastUnseenPrime N) ^ 2`. -/
theorem prefixMax_lt_leastUnseenPrime_sq {N : ℕ} (hN : 2 ≤ N) :
    prefixMax N < (leastUnseenPrime N) ^ 2 := by
  obtain ⟨i, hi, heq⟩ := exists_eq_prefixMax (by omega : 1 ≤ N)
  rw [← heq]
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hiN⟩
  have hQ3 : 3 ≤ leastUnseenPrime N := three_le_leastUnseenPrime hN
  have hQ_unseen : IsUnseenBefore (leastUnseenPrime N) (N + 1) :=
    isUnseenBefore_leastUnseenPrime N
  rcases lt_or_ge i 3 with hi2 | hi3
  · have hi12 : i = 1 ∨ i = 2 := by omega
    rcases hi12 with rfl | rfl
    · rw [ewSeq_one]
      nlinarith
    · rw [ewSeq_two]
      nlinarith
  · have hnov : IsNovel (ewSeq (i - 2)) (ewSeq (i - 1)) := by
      have h := isNovel_ewSeq (n := i - 1) (by omega)
      rwa [show i - 1 - 1 = i - 2 by omega] at h
    rcases hnov with ⟨r, hr_sdiff⟩
    rw [Finset.mem_sdiff] at hr_sdiff
    rcases hr_sdiff with ⟨hr_mem, hr_not⟩
    have hr_prime : r.Prime := (mem_primeSupport.mp hr_mem).1
    have hr_dvd : r ∣ ewSeq (i - 1) := (mem_primeSupport.mp hr_mem).2.1
    obtain ⟨d, _, hd_le, hd_deb⟩ := exists_debutsAt_le_of_dvd hr_prime (by omega) hr_dvd
    have hr_lt_Q : r < leastUnseenPrime N := by
      refine lt_of_debutsAt_of_isUnseenBefore hd_deb ⟨hQ_unseen.1, fun j hj1 hj => ?_⟩
      exact hQ_unseen.2 j hj1 (by omega)
    have hQ_not_prev : leastUnseenPrime N ∉ primeSupport (ewSeq (i - 1)) := fun hmem =>
      hQ_unseen.2 (i - 1) (by omega) (by omega) (mem_primeSupport.mp hmem).2.1
    have hQ_not_two : leastUnseenPrime N ∉ primeSupport (ewSeq (i - 2)) := fun hmem =>
      hQ_unseen.2 (i - 2) (by omega) (by omega) (mem_primeSupport.mp hmem).2.1
    have hrQ_adm : IsLocallyAdmissible (ewSeq (i - 1)) (ewSeq (i - 2)) (r * leastUnseenPrime N) :=
      isLocallyAdmissible_mul_prime hr_mem hr_not hQ_unseen.1 hQ_not_prev hQ_not_two
    have hrQ_unused : ∀ j, 1 ≤ j → j < i → ewSeq j ≠ r * leastUnseenPrime N := by
      intro j hj1 hji hjeq
      exact hQ_unseen.2 j hj1 (by omega) (by rw [hjeq]; exact dvd_mul_left _ _)
    have hle : ewSeq i ≤ r * leastUnseenPrime N :=
      ewSeq_le_of_isLocallyAdmissible hi3 hrQ_unused hrQ_adm
    have hlt_sq : r * leastUnseenPrime N < (leastUnseenPrime N) ^ 2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right hr_lt_Q hQ_unseen.1.pos
    exact lt_of_le_of_lt hle hlt_sq

/-- `leastUnseenPrime N` tends to infinity as `N → ∞`. -/
theorem tendsto_leastUnseenPrime :
    Filter.Tendsto leastUnseenPrime Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨max 2 (B ^ 2), fun N hN => ?_⟩
  have h2N : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hBN : B ^ 2 ≤ N := le_trans (le_max_right _ _) hN
  have hlt : prefixMax N < (leastUnseenPrime N) ^ 2 := prefixMax_lt_leastUnseenPrime_sq h2N
  have hle : B ^ 2 < (leastUnseenPrime N) ^ 2 := lt_of_le_of_lt (hBN.trans (le_prefixMax N)) hlt
  nlinarith

/-- Every prime debuts at some index `n ≥ 2` in `ewSeq`. -/
theorem exists_debutsAt_of_prime {p : ℕ} (hp : p.Prime) : ∃ n, 2 ≤ n ∧ DebutsAt p n := by
  have ht := Filter.tendsto_atTop_atTop.mp tendsto_leastUnseenPrime (p + 1)
  obtain ⟨N, hN⟩ := ht
  have hlt : p < leastUnseenPrime N := by
    have := hN N le_rfl
    omega
  obtain ⟨i, hi1, _, hdvd⟩ := dvd_ewSeq_of_prime_lt_leastUnseenPrime hp hlt
  obtain ⟨n, hn2, _, hdeb⟩ := exists_debutsAt_le_of_dvd hp hi1 hdvd
  exact ⟨n, hn2, hdeb⟩

/-- Every prime divides some term `ewSeq n` with `n ≥ 1`. -/
theorem exists_dvd_ewSeq_of_prime {p : ℕ} (hp : p.Prime) : ∃ n, 1 ≤ n ∧ p ∣ ewSeq n := by
  obtain ⟨n, _, hdeb⟩ := exists_debutsAt_of_prime hp
  exact ⟨n, hdeb.1, hdeb.2.2⟩

end PrimeDebuts

end Papers.arxiv_2609_18054
