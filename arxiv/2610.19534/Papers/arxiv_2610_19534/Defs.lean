module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "On a problem on
   partitions into distinct primes", arXiv:2610.19534, https://arxiv.org/abs/2610.19534, DOI:
   https://doi.org/10.1007/s40993-026-00795-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith

/-!
# Definitions and Basic Properties of Partitions into Distinct Primes

This module formalizes the foundational definitions and basic structural results on partitions of
positive integers into distinct primes under standard Lean axioms.

## Main Definitions

* `Papers.arxiv_2610_19534.setSum` and `Papers.arxiv_2610_19534.setProd`: finite-set sum
  $s(A) = \sum_{a \in A} a$ and product $v(A) = \prod_{a \in A} a$.
* `Papers.arxiv_2610_19534.IsPrimeFinset`: predicate that every member of a finite set of
  natural numbers is prime.
* `Papers.arxiv_2610_19534.distinctPrimePartitions` and
  `Papers.arxiv_2610_19534.AdmitsDistinctPrimePartition`: finite collection of partitions of $n$
  into distinct primes and nonemptiness predicate.
* `Papers.arxiv_2610_19534.maxProdPrimeSet`, `Papers.arxiv_2610_19534.maxCardPrimeSet`,
  `Papers.arxiv_2610_19534.maxProdPartCount`, and `Papers.arxiv_2610_19534.maxPartCount`:
  the maximum-product prime partition $P_n$, a maximum-cardinality prime partition $S_n$, and the
  sequences $K(n) = |P_n|$ and $L(n) = |S_n|$.
* `Papers.arxiv_2610_19534.maxBoundedSumPrimeProd`: the Deléglise–Nicolas function $h(n)$.
* `Papers.arxiv_2610_19534.IsProductMinimal` and `Papers.arxiv_2610_19534.minProdPrimeSet`:
  product-minimal finite sets of primes and the unique product-minimal prime partition of $n$.
* `Papers.arxiv_2610_19534.primeSumLE` and `Papers.arxiv_2610_19534.primeProdLE`: the
  cumulative prime sum $\sigma_x = s(\mathcal{B}_x)$ and product $T_x = v(\mathcal{B}_x)$ on
  $\mathcal{B}_x = \mathrm{Nat.primesLE}\ x$.

## Source Correspondence

* `PartitionPrimesV117.tex` (`arXiv:2610.19534`), Section 1
  (lines 94–111, 133–157): definitions of $P_n$, $S_n$, $K(n)$, $L(n)$, and $h(n)$.
* Section 2 (lines 159–180): $K(n) \le L(n)$, $s(A) \le v(A)$,
  product-minimal prime sets, and uniqueness via the Fundamental Theorem of Arithmetic.
* Section 2 (lines 584–588, 730–742): $\mathcal{B}_x$, $\sigma_x$, $T_x$, and strict monotonicity
  of $\sigma_x$ along primes.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_19534

/-! ### Finite-set sum and product -/

/-- The sum of the elements of a finite set in an additive commutative monoid. -/
def setSum {R : Type*} [AddCommMonoid R] (A : Finset R) : R := ∑ a ∈ A, a

/-- The product of the elements of a finite set in a multiplicative commutative monoid. -/
def setProd {R : Type*} [CommMonoid R] (A : Finset R) : R := ∏ a ∈ A, a

/-- Explicit expansion of `setSum` as a `Finset` sum. -/
theorem setSum_def {R : Type*} [AddCommMonoid R] (A : Finset R) : setSum A = ∑ a ∈ A, a := by rfl

/-- Explicit expansion of `setProd` as a `Finset` product. -/
theorem setProd_def {R : Type*} [CommMonoid R] (A : Finset R) : setProd A = ∏ a ∈ A, a := by rfl

/-- The sum over the empty finite set is zero. -/
@[simp] theorem setSum_empty {R : Type*} [AddCommMonoid R] : setSum (∅ : Finset R) = 0 :=
  Finset.sum_empty

/-- The product over the empty finite set is one. -/
@[simp] theorem setProd_empty {R : Type*} [CommMonoid R] : setProd (∅ : Finset R) = 1 :=
  Finset.prod_empty

/-- The sum over a singleton finite set is its unique element. -/
@[simp] theorem setSum_singleton {R : Type*} [AddCommMonoid R] (a : R) :
    setSum ({a} : Finset R) = a := Finset.sum_singleton id a

/-- The product over a singleton finite set is its unique element. -/
@[simp] theorem setProd_singleton {R : Type*} [CommMonoid R] (a : R) :
    setProd ({a} : Finset R) = a := Finset.prod_singleton id a

/-- Inserting a fresh element adds it to `setSum`. -/
@[simp] theorem setSum_insert {R : Type*} [DecidableEq R] [AddCommMonoid R] {a : R} {A : Finset R}
    (ha : a ∉ A) : setSum (insert a A) = a + setSum A := Finset.sum_insert ha

/-- Inserting a fresh element multiplies `setProd` by it. -/
@[simp] theorem setProd_insert {R : Type*} [DecidableEq R] [CommMonoid R] {a : R} {A : Finset R}
    (ha : a ∉ A) : setProd (insert a A) = a * setProd A := Finset.prod_insert ha

/-- Additivity of `setSum` across a disjoint union of finite sets. -/
theorem setSum_union_disjoint {R : Type*} [DecidableEq R] [AddCommMonoid R] {A B : Finset R}
    (h : Disjoint A B) : setSum (A ∪ B) = setSum A + setSum B := Finset.sum_union h

/-- Multiplicativity of `setProd` across a disjoint union of finite sets. -/
theorem setProd_union_disjoint {R : Type*} [DecidableEq R] [CommMonoid R] {A B : Finset R}
    (h : Disjoint A B) : setProd (A ∪ B) = setProd A * setProd B := Finset.prod_union h

/-- Decomposing `setSum` along a subset and its complement. -/
theorem setSum_sdiff_add {R : Type*} [DecidableEq R] [AddCommMonoid R] {A B : Finset R}
    (h : A ⊆ B) : setSum (B \ A) + setSum A = setSum B := Finset.sum_sdiff h

/-- Subtracting a subset subtracts its `setSum` on finite sets of natural numbers. -/
theorem setSum_sdiff {A B : Finset ℕ} (h : A ⊆ B) : setSum (B \ A) = setSum B - setSum A := by
  have hadd := setSum_sdiff_add h
  omega

/-- Subtracting a subset subtracts its `setSum` in an additive commutative group. -/
theorem setSum_sdiff_sub {R : Type*} [DecidableEq R] [AddCommGroup R] {A B : Finset R}
    (h : A ⊆ B) : setSum (B \ A) = setSum B - setSum A :=
  eq_sub_of_add_eq (setSum_sdiff_add h)

/-- Decomposing `setProd` along a subset and its complement. -/
theorem setProd_sdiff_mul {R : Type*} [DecidableEq R] [CommMonoid R] {A B : Finset R}
    (h : A ⊆ B) : setProd (B \ A) * setProd A = setProd B := Finset.prod_sdiff h

/-- Erasing a member and adding it back recovers `setSum`. -/
theorem setSum_erase_add {R : Type*} [DecidableEq R] [AddCommMonoid R] {A : Finset R} {a : R}
    (ha : a ∈ A) : setSum (A.erase a) + a = setSum A := Finset.sum_erase_add A id ha

/-- Erasing a member and multiplying it back recovers `setProd`. -/
theorem setProd_erase_mul {R : Type*} [DecidableEq R] [CommMonoid R] {A : Finset R} {a : R}
    (ha : a ∈ A) : setProd (A.erase a) * a = setProd A := Finset.prod_erase_mul A id ha

/-- Casting `setSum` of a finite set of natural numbers into an additive monoid with one. -/
theorem cast_setSum {R : Type*} [AddCommMonoidWithOne R] (A : Finset ℕ) :
    (↑(setSum A) : R) = ∑ a ∈ A, (a : R) := by simp [setSum_def]

/-- Casting `setProd` of a finite set of natural numbers into a commutative semiring. -/
theorem cast_setProd {R : Type*} [CommSemiring R] (A : Finset ℕ) :
    (↑(setProd A) : R) = ∏ a ∈ A, (a : R) := by simp [setProd_def]

/-- Casting `setSum` of a finite set of integers into an additive group with one. -/
theorem intCast_setSum {R : Type*} [AddCommGroupWithOne R] (A : Finset ℤ) :
    (↑(setSum A) : R) = ∑ a ∈ A, (a : R) := by simp [setSum_def]

/-- Casting `setProd` of a finite set of integers into a commutative ring. -/
theorem intCast_setProd {R : Type*} [CommRing R] (A : Finset ℤ) :
    (↑(setProd A) : R) = ∏ a ∈ A, (a : R) := by simp [setProd_def]

/-- Every member of a finite set of natural numbers is bounded above by `setSum`. -/
theorem le_setSum_of_mem {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) : a ≤ setSum A :=
  Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) ha

/-- Upper bound on `setSum` from a uniform upper bound on elements. -/
theorem setSum_le_card_mul_of_le {A : Finset ℕ} {m : ℕ} (h : ∀ a ∈ A, a ≤ m) :
    setSum A ≤ A.card * m := by
  simpa [setSum_def] using Finset.sum_le_card_nsmul A id m h

/-- Lower bound on `setProd` from a uniform lower bound on elements. -/
theorem pow_le_setProd_of_le {A : Finset ℕ} {m : ℕ} (h : ∀ a ∈ A, m ≤ a) :
    m ^ A.card ≤ setProd A := by
  simpa [setProd_def] using Finset.pow_card_le_prod A id m h

/-- The product of a finite set of positive natural numbers is positive. -/
theorem setProd_pos {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a) : 0 < setProd A := Finset.prod_pos hA

/-- The product of a finite set of positive integers is positive. -/
theorem setProd_pos_int {A : Finset ℤ} (hA : ∀ a ∈ A, 0 < a) : 0 < setProd A := Finset.prod_pos hA

private theorem two_le_setProd_of_one_lt {A : Finset ℕ} (hA : ∀ a ∈ A, 1 < a)
    (hne : A.Nonempty) : 2 ≤ setProd A := by
  have h2 : ∀ a ∈ A, 2 ≤ a := fun a ha ↦ hA a ha
  have hpow2 : 2 ^ 1 ≤ 2 ^ A.card := Nat.pow_le_pow_right (by norm_num) (Finset.card_pos.mpr hne)
  exact le_trans hpow2 (pow_le_setProd_of_le h2)

/-- Every finite set of natural numbers all exceeding `1` has sum at most its product. -/
theorem setSum_le_setProd {A : Finset ℕ} (hA : ∀ a ∈ A, 1 < a) : setSum A ≤ setProd A := by
  induction A using Finset.induction with
  | empty => simp
  | insert b B hb ih =>
    rw [setSum_insert hb, setProd_insert hb]
    have hb2 : 2 ≤ b := hA b (Finset.mem_insert_self b B)
    have hB : ∀ a ∈ B, 1 < a := fun a ha ↦ hA a (Finset.mem_insert_of_mem ha)
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · simp
    · have hsum_le : setSum B ≤ setProd B := ih hB
      have hprod2 : 2 ≤ setProd B := two_le_setProd_of_one_lt hB hBne
      nlinarith

private theorem two_le_setProd_int_of_one_lt {A : Finset ℤ} (hA : ∀ a ∈ A, 1 < a)
    (hne : A.Nonempty) : 2 ≤ setProd A := by
  induction A using Finset.induction with
  | empty => exact absurd rfl hne.ne_empty
  | insert b B hb ih =>
    rw [setProd_insert hb]
    have hb2 : 2 ≤ b := hA b (Finset.mem_insert_self b B)
    have hB : ∀ a ∈ B, 1 < a := fun a ha ↦ hA a (Finset.mem_insert_of_mem ha)
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · simpa using hb2
    · have hprod2 : 2 ≤ setProd B := ih hB hBne
      nlinarith

/-- Every finite set of integers all exceeding `1` has sum at most its product. -/
theorem setSum_le_setProd_int {A : Finset ℤ} (hA : ∀ a ∈ A, 1 < a) : setSum A ≤ setProd A := by
  induction A using Finset.induction with
  | empty => simp
  | insert b B hb ih =>
    rw [setSum_insert hb, setProd_insert hb]
    have hb2 : 2 ≤ b := hA b (Finset.mem_insert_self b B)
    have hB : ∀ a ∈ B, 1 < a := fun a ha ↦ hA a (Finset.mem_insert_of_mem ha)
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · simp
    · have hsum_le : setSum B ≤ setProd B := ih hB
      have hprod2 : 2 ≤ setProd B := two_le_setProd_int_of_one_lt hB hBne
      nlinarith

/-! ### Finite sets of primes and Fundamental Theorem of Arithmetic injectivity -/

/-- Predicate that every element of a finite set of natural numbers is prime. -/
def IsPrimeFinset (A : Finset ℕ) : Prop := ∀ p ∈ A, p.Prime

/-- Definitional expansion of `IsPrimeFinset`. -/
theorem isPrimeFinset_def (A : Finset ℕ) : IsPrimeFinset A = ∀ p ∈ A, p.Prime := by rfl

/-- Equivalence characterization of `IsPrimeFinset`. -/
@[grind =]
theorem isPrimeFinset_iff {A : Finset ℕ} : IsPrimeFinset A ↔ ∀ p ∈ A, p.Prime := Iff.rfl

/-- The empty finite set vacuously consists of primes. -/
@[simp] theorem isPrimeFinset_empty : IsPrimeFinset ∅ :=
  fun p hp ↦ absurd hp (Finset.notMem_empty p)

/-- A singleton finite set consists of primes if and only if its element is prime. -/
@[simp] theorem isPrimeFinset_singleton {p : ℕ} : IsPrimeFinset {p} ↔ p.Prime := by
  simp [isPrimeFinset_iff]

/-- Inserting an element preserves `IsPrimeFinset` iff the element is prime and the base set
satisfies `IsPrimeFinset`. -/
@[simp] theorem isPrimeFinset_insert {p : ℕ} {A : Finset ℕ} :
    IsPrimeFinset (insert p A) ↔ p.Prime ∧ IsPrimeFinset A := by simp [isPrimeFinset_iff]

/-- Every subset of a finite set of primes is a finite set of primes. -/
theorem IsPrimeFinset.subset {A B : Finset ℕ} (hB : IsPrimeFinset B) (hAB : A ⊆ B) :
    IsPrimeFinset A := fun p hp ↦ hB p (hAB hp)

/-- Removing elements from a finite set of primes preserves `IsPrimeFinset`. -/
theorem IsPrimeFinset.sdiff {A B : Finset ℕ} (hA : IsPrimeFinset A) : IsPrimeFinset (A \ B) :=
  hA.subset Finset.sdiff_subset

/-- Erasing an element from a finite set of primes preserves `IsPrimeFinset`. -/
theorem IsPrimeFinset.erase {A : Finset ℕ} (hA : IsPrimeFinset A) (p : ℕ) :
    IsPrimeFinset (A.erase p) := hA.subset (Finset.erase_subset p A)

/-- The finite set `Nat.primesLE x` of primes at most `x` satisfies `IsPrimeFinset`. -/
@[simp] theorem isPrimeFinset_primesLE (x : ℕ) : IsPrimeFinset (Nat.primesLE x) :=
  fun _ hp ↦ (Nat.mem_primesLE.mp hp).2

/-- Every member of a finite set of primes exceeds `1`. -/
theorem IsPrimeFinset.one_lt {A : Finset ℕ} (hA : IsPrimeFinset A) {p : ℕ} (hp : p ∈ A) :
    1 < p := (hA p hp).one_lt

/-- Every member of a finite set of primes is at least `2`. -/
theorem IsPrimeFinset.two_le {A : Finset ℕ} (hA : IsPrimeFinset A) {p : ℕ} (hp : p ∈ A) :
    2 ≤ p := (hA p hp).two_le

/-- The product of any finite set of primes is positive. -/
theorem IsPrimeFinset.setProd_pos {A : Finset ℕ} (hA : IsPrimeFinset A) : 0 < setProd A :=
  Papers.arxiv_2610_19534.setProd_pos (fun p hp ↦ (hA p hp).pos)

/-- A nonempty finite set of primes has product at least `2`. -/
theorem IsPrimeFinset.two_le_setProd {A : Finset ℕ} (hA : IsPrimeFinset A) (hne : A.Nonempty) :
    2 ≤ setProd A := two_le_setProd_of_one_lt (fun _ hp ↦ hA.one_lt hp) hne

/-- A nonempty finite set of primes has sum at least `2`. -/
theorem IsPrimeFinset.two_le_setSum {A : Finset ℕ} (hA : IsPrimeFinset A) (hne : A.Nonempty) :
    2 ≤ setSum A := by
  obtain ⟨p, hp⟩ := hne
  exact le_trans (hA.two_le hp) (le_setSum_of_mem hp)

/-- A nonempty finite set of primes has positive sum. -/
theorem IsPrimeFinset.setSum_pos {A : Finset ℕ} (hA : IsPrimeFinset A) (hne : A.Nonempty) :
    0 < setSum A := lt_of_lt_of_le (by norm_num) (hA.two_le_setSum hne)

/-- Every finite set of primes has sum at most its product. -/
theorem IsPrimeFinset.setSum_le_setProd {A : Finset ℕ} (hA : IsPrimeFinset A) :
    setSum A ≤ setProd A := Papers.arxiv_2610_19534.setSum_le_setProd (fun _ hp ↦ hA.one_lt hp)

/-- By the Fundamental Theorem of Arithmetic, two finite sets of primes with equal products are
equal. -/
theorem eq_of_setProd_eq {A B : Finset ℕ} (hA : IsPrimeFinset A) (hB : IsPrimeFinset B)
    (h : setProd A = setProd B) : A = B := by
  rw [← Nat.primeFactors_prod hA, ← Nat.primeFactors_prod hB, ← setProd_def, ← setProd_def, h]

/-! ### Partitions into distinct primes, maximum product, and maximum cardinality -/

/-- The finite collection of partitions of a positive integer `n` into distinct primes, with empty
value at `0`. -/
def distinctPrimePartitions (n : ℕ) : Finset (Finset ℕ) :=
  if n = 0 then ∅ else (Nat.primesLE n).powerset.filter (fun A ↦ setSum A = n)

/-- Definitional expansion of `distinctPrimePartitions`. -/
theorem distinctPrimePartitions_def (n : ℕ) :
    distinctPrimePartitions n =
      if n = 0 then ∅ else (Nat.primesLE n).powerset.filter (fun A ↦ setSum A = n) := by rfl

/-- Zero admits no positive-integer distinct-prime partitions. -/
@[simp] theorem distinctPrimePartitions_zero : distinctPrimePartitions 0 = ∅ := by rfl

/-- Membership characterization for `distinctPrimePartitions`. -/
@[simp, grind =]
theorem mem_distinctPrimePartitions_iff {n : ℕ} {A : Finset ℕ} :
    A ∈ distinctPrimePartitions n ↔ 0 < n ∧ IsPrimeFinset A ∧ setSum A = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [distinctPrimePartitions_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn),
      Finset.mem_filter, Finset.mem_powerset, Nat.pos_iff_ne_zero.mpr hn, true_and]
    refine ⟨fun ⟨hsub, hsum⟩ ↦ ⟨(isPrimeFinset_primesLE n).subset hsub, hsum⟩, ?_⟩
    rintro ⟨hA, hsum⟩
    exact ⟨fun p hp ↦ Nat.mem_primesLE.mpr ⟨hsum ▸ le_setSum_of_mem hp, hA p hp⟩, hsum⟩

/-- Every partition in `distinctPrimePartitions n` is nonempty. -/
theorem nonempty_of_mem_distinctPrimePartitions {n : ℕ} {A : Finset ℕ}
    (h : A ∈ distinctPrimePartitions n) : A.Nonempty := by
  rw [mem_distinctPrimePartitions_iff] at h
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [setSum_empty] at h
    omega
  · exact hne

/-- Predicate that `n` is a positive integer admitting at least one partition into distinct
primes. -/
def AdmitsDistinctPrimePartition (n : ℕ) : Prop := (distinctPrimePartitions n).Nonempty

/-- Definitional expansion of `AdmitsDistinctPrimePartition`. -/
theorem admitsDistinctPrimePartition_def (n : ℕ) :
    AdmitsDistinctPrimePartition n = (distinctPrimePartitions n).Nonempty := by rfl

/-- Characterization of integers admitting a partition into distinct primes. -/
@[simp, grind =]
theorem admitsDistinctPrimePartition_iff {n : ℕ} :
    AdmitsDistinctPrimePartition n ↔ 0 < n ∧ ∃ A : Finset ℕ, IsPrimeFinset A ∧ setSum A = n := by
  simp only [admitsDistinctPrimePartition_def, Finset.Nonempty, mem_distinctPrimePartitions_iff]
  exact ⟨fun ⟨A, hn, hA, hsum⟩ ↦ ⟨hn, A, hA, hsum⟩, fun ⟨hn, A, hA, hsum⟩ ↦ ⟨A, hn, hA, hsum⟩⟩

/-- Every integer admitting a distinct-prime partition is positive. -/
theorem AdmitsDistinctPrimePartition.pos {n : ℕ} (h : AdmitsDistinctPrimePartition n) : 0 < n :=
  (admitsDistinctPrimePartition_iff.mp h).1

/-- The sum of any nonempty finite set of primes admits a partition into distinct primes. -/
theorem admitsDistinctPrimePartition_of_isPrimeFinset {A : Finset ℕ} (hA : IsPrimeFinset A)
    (hne : A.Nonempty) : AdmitsDistinctPrimePartition (setSum A) :=
  admitsDistinctPrimePartition_iff.mpr ⟨hA.setSum_pos hne, A, hA, rfl⟩

/-- Existence and uniqueness of the maximum-product partition of `n` into distinct primes. -/
theorem existsUnique_max_prod_prime_partition {n : ℕ} (hn : AdmitsDistinctPrimePartition n) :
    ∃! P : Finset ℕ,
      P ∈ distinctPrimePartitions n ∧
        ∀ B ∈ distinctPrimePartitions n, setProd B ≤ setProd P := by
  obtain ⟨P, hPmem, hPmax⟩ := Finset.exists_max_image (distinctPrimePartitions n) setProd hn
  refine ⟨P, ⟨hPmem, hPmax⟩, fun Q ⟨hQmem, hQmax⟩ ↦ ?_⟩
  exact eq_of_setProd_eq (mem_distinctPrimePartitions_iff.mp hQmem).2.1
    (mem_distinctPrimePartitions_iff.mp hPmem).2.1
    (le_antisymm (hPmax Q hQmem) (hQmax P hPmem))

/-- The unique finite set of primes summing to `n` of maximum product, or `∅` if none exists. -/
def maxProdPrimeSet (n : ℕ) : Finset ℕ :=
  ((distinctPrimePartitions n).filter
    (fun A ↦ ∀ B ∈ distinctPrimePartitions n, setProd B ≤ setProd A)).sup id

/-- Definitional expansion of `maxProdPrimeSet`. -/
theorem maxProdPrimeSet_def (n : ℕ) :
    maxProdPrimeSet n =
      ((distinctPrimePartitions n).filter
        (fun A ↦ ∀ B ∈ distinctPrimePartitions n, setProd B ≤ setProd A)).sup id := by rfl

/-- At `0`, `maxProdPrimeSet` is empty. -/
@[simp] theorem maxProdPrimeSet_zero : maxProdPrimeSet 0 = ∅ := by simp [maxProdPrimeSet_def]

/-- When `n` admits no distinct-prime partition, `maxProdPrimeSet n` is empty. -/
theorem maxProdPrimeSet_eq_empty_of_not_admits {n : ℕ}
    (hn : ¬ AdmitsDistinctPrimePartition n) : maxProdPrimeSet n = ∅ := by
  rw [admitsDistinctPrimePartition_def, Finset.not_nonempty_iff_eq_empty] at hn
  simp [maxProdPrimeSet_def, hn]

/-- Characterization of `maxProdPrimeSet n` when `n` admits a distinct-prime partition. -/
theorem maxProdPrimeSet_eq_iff {n : ℕ} (hn : AdmitsDistinctPrimePartition n) {P : Finset ℕ} :
    maxProdPrimeSet n = P ↔
      P ∈ distinctPrimePartitions n ∧
        ∀ B ∈ distinctPrimePartitions n, setProd B ≤ setProd P := by
  obtain ⟨P₀, hP₀, huniq⟩ := existsUnique_max_prod_prime_partition hn
  have hfilt :
      (distinctPrimePartitions n).filter
          (fun A ↦ ∀ B ∈ distinctPrimePartitions n, setProd B ≤ setProd A) = {P₀} := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨huniq Q, fun h ↦ h ▸ hP₀⟩
  have hsup : maxProdPrimeSet n = P₀ := by
    rw [maxProdPrimeSet_def, hfilt, Finset.sup_singleton, id_eq]
  rw [hsup]
  exact ⟨fun h ↦ h ▸ hP₀, fun h ↦ (huniq P h).symm⟩

/-- When `n` admits a distinct-prime partition, `maxProdPrimeSet n` belongs to
`distinctPrimePartitions n`. -/
theorem maxProdPrimeSet_mem {n : ℕ} (hn : AdmitsDistinctPrimePartition n) :
    maxProdPrimeSet n ∈ distinctPrimePartitions n := ((maxProdPrimeSet_eq_iff hn).mp rfl).1

/-- For every `n`, `maxProdPrimeSet n` consists of primes. -/
@[simp] theorem isPrimeFinset_maxProdPrimeSet (n : ℕ) : IsPrimeFinset (maxProdPrimeSet n) := by
  by_cases hn : AdmitsDistinctPrimePartition n
  · exact (mem_distinctPrimePartitions_iff.mp (maxProdPrimeSet_mem hn)).2.1
  · rw [maxProdPrimeSet_eq_empty_of_not_admits hn]
    exact isPrimeFinset_empty

/-- When `n` admits a distinct-prime partition, `maxProdPrimeSet n` sums to `n`. -/
theorem setSum_maxProdPrimeSet {n : ℕ} (hn : AdmitsDistinctPrimePartition n) :
    setSum (maxProdPrimeSet n) = n :=
  (mem_distinctPrimePartitions_iff.mp (maxProdPrimeSet_mem hn)).2.2

/-- Every distinct-prime partition of `n` has product at most `setProd (maxProdPrimeSet n)`. -/
theorem setProd_le_setProd_maxProdPrimeSet {n : ℕ} {B : Finset ℕ}
    (hB : B ∈ distinctPrimePartitions n) : setProd B ≤ setProd (maxProdPrimeSet n) :=
  ((maxProdPrimeSet_eq_iff ⟨B, hB⟩).mp rfl).2 B hB

/-- Direct characterization of `maxProdPrimeSet n` from positivity, primality, sum, and product
maximality. -/
theorem maxProdPrimeSet_eq_of_forall_setProd_le {n : ℕ} {P : Finset ℕ} (hn : 0 < n)
    (hP : IsPrimeFinset P) (hsum : setSum P = n)
    (hmax : ∀ B : Finset ℕ, IsPrimeFinset B → setSum B = n → setProd B ≤ setProd P) :
    maxProdPrimeSet n = P := by
  have hPmem : P ∈ distinctPrimePartitions n :=
    mem_distinctPrimePartitions_iff.mpr ⟨hn, hP, hsum⟩
  refine (maxProdPrimeSet_eq_iff ⟨P, hPmem⟩).mpr ⟨hPmem, fun B hB ↦ ?_⟩
  obtain ⟨_, hBp, hBsum⟩ := mem_distinctPrimePartitions_iff.mp hB
  exact hmax B hBp hBsum

/-- Existence of a maximum-cardinality partition of `n` into distinct primes. -/
theorem exists_max_card_prime_partition {n : ℕ} (hn : AdmitsDistinctPrimePartition n) :
    ∃ S ∈ distinctPrimePartitions n, ∀ B ∈ distinctPrimePartitions n, B.card ≤ S.card :=
  Finset.exists_max_image (distinctPrimePartitions n) Finset.card hn

/-- Any two maximum-cardinality partitions of `n` into distinct primes have the same
cardinality. -/
theorem card_eq_of_isMaxCard_prime_partition {n : ℕ} {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ∈ distinctPrimePartitions n)
    (hmax₁ : ∀ B ∈ distinctPrimePartitions n, B.card ≤ S₁.card)
    (hS₂ : S₂ ∈ distinctPrimePartitions n)
    (hmax₂ : ∀ B ∈ distinctPrimePartitions n, B.card ≤ S₂.card) : S₁.card = S₂.card :=
  le_antisymm (hmax₂ S₁ hS₁) (hmax₁ S₂ hS₂)

/-- A chosen maximum-cardinality partition of `n` into distinct primes, or `∅` if none exists. -/
noncomputable def maxCardPrimeSet (n : ℕ) : Finset ℕ := by
  classical
  exact if hn : AdmitsDistinctPrimePartition n then
    (exists_max_card_prime_partition hn).choose else ∅

/-- When `n` admits no distinct-prime partition, `maxCardPrimeSet n` is empty. -/
theorem maxCardPrimeSet_eq_empty_of_not_admits {n : ℕ}
    (hn : ¬ AdmitsDistinctPrimePartition n) : maxCardPrimeSet n = ∅ := by
  classical
  change (if h : AdmitsDistinctPrimePartition n then
    (exists_max_card_prime_partition h).choose else ∅) = ∅
  split_ifs
  rfl

/-- At `0`, `maxCardPrimeSet` is empty. -/
@[simp] theorem maxCardPrimeSet_zero : maxCardPrimeSet 0 = ∅ :=
  maxCardPrimeSet_eq_empty_of_not_admits (by simp)

/-- When `n` admits a distinct-prime partition, `maxCardPrimeSet n` belongs to
`distinctPrimePartitions n`. -/
theorem maxCardPrimeSet_mem {n : ℕ} (hn : AdmitsDistinctPrimePartition n) :
    maxCardPrimeSet n ∈ distinctPrimePartitions n := by
  classical
  change (if h : AdmitsDistinctPrimePartition n then
    (exists_max_card_prime_partition h).choose else ∅) ∈ distinctPrimePartitions n
  split_ifs
  exact (exists_max_card_prime_partition hn).choose_spec.1

/-- For every `n`, `maxCardPrimeSet n` consists of primes. -/
@[simp] theorem isPrimeFinset_maxCardPrimeSet (n : ℕ) : IsPrimeFinset (maxCardPrimeSet n) := by
  by_cases hn : AdmitsDistinctPrimePartition n
  · exact (mem_distinctPrimePartitions_iff.mp (maxCardPrimeSet_mem hn)).2.1
  · rw [maxCardPrimeSet_eq_empty_of_not_admits hn]
    exact isPrimeFinset_empty

/-- When `n` admits a distinct-prime partition, `maxCardPrimeSet n` sums to `n`. -/
theorem setSum_maxCardPrimeSet {n : ℕ} (hn : AdmitsDistinctPrimePartition n) :
    setSum (maxCardPrimeSet n) = n :=
  (mem_distinctPrimePartitions_iff.mp (maxCardPrimeSet_mem hn)).2.2

/-- Every distinct-prime partition of `n` has cardinality at most `(maxCardPrimeSet n).card`. -/
theorem card_le_card_maxCardPrimeSet {n : ℕ} {B : Finset ℕ}
    (hB : B ∈ distinctPrimePartitions n) : B.card ≤ (maxCardPrimeSet n).card := by
  classical
  have hn : AdmitsDistinctPrimePartition n := ⟨B, hB⟩
  change B.card ≤ (if h : AdmitsDistinctPrimePartition n then
    (exists_max_card_prime_partition h).choose else ∅).card
  split_ifs
  exact (exists_max_card_prime_partition hn).choose_spec.2 B hB

/-- The number of parts `K(n)` in the unique maximum-product partition of `n` into distinct
primes, or `0` if none exists. -/
def maxProdPartCount (n : ℕ) : ℕ := (maxProdPrimeSet n).card

/-- Definitional expansion of `maxProdPartCount`. -/
theorem maxProdPartCount_def (n : ℕ) : maxProdPartCount n = (maxProdPrimeSet n).card := by rfl

/-- At `0`, `maxProdPartCount` vanishes. -/
@[simp] theorem maxProdPartCount_zero : maxProdPartCount 0 = 0 := by simp [maxProdPartCount_def]

/-- When `n` admits no distinct-prime partition, `maxProdPartCount n` vanishes. -/
theorem maxProdPartCount_eq_zero_of_not_admits {n : ℕ}
    (hn : ¬ AdmitsDistinctPrimePartition n) : maxProdPartCount n = 0 := by
  rw [maxProdPartCount_def, maxProdPrimeSet_eq_empty_of_not_admits hn, Finset.card_empty]

/-- The maximum number of parts `L(n)` in a partition of `n` into distinct primes, or `0` if none
exists. -/
def maxPartCount (n : ℕ) : ℕ := (distinctPrimePartitions n).sup Finset.card

/-- Definitional expansion of `maxPartCount`. -/
theorem maxPartCount_def (n : ℕ) :
    maxPartCount n = (distinctPrimePartitions n).sup Finset.card := by rfl

/-- At `0`, `maxPartCount` vanishes. -/
@[simp] theorem maxPartCount_zero : maxPartCount 0 = 0 := by simp [maxPartCount_def]

/-- When `n` admits no distinct-prime partition, `maxPartCount n` vanishes. -/
theorem maxPartCount_eq_zero_of_not_admits {n : ℕ}
    (hn : ¬ AdmitsDistinctPrimePartition n) : maxPartCount n = 0 := by
  rw [admitsDistinctPrimePartition_def, Finset.not_nonempty_iff_eq_empty] at hn
  simp [maxPartCount_def, hn]

/-- For every `n`, `maxPartCount n` equals the cardinality of `maxCardPrimeSet n`. -/
theorem maxPartCount_eq_card_maxCardPrimeSet (n : ℕ) :
    maxPartCount n = (maxCardPrimeSet n).card := by
  by_cases hn : AdmitsDistinctPrimePartition n
  · rw [maxPartCount_def]
    exact le_antisymm (Finset.sup_le (fun _ hB ↦ card_le_card_maxCardPrimeSet hB))
      (Finset.le_sup (f := Finset.card) (maxCardPrimeSet_mem hn))
  · rw [maxPartCount_eq_zero_of_not_admits hn, maxCardPrimeSet_eq_empty_of_not_admits hn,
      Finset.card_empty]

/-- Every finite set of primes summing to a positive integer `n` has cardinality at most
`maxPartCount n`. -/
theorem card_le_maxPartCount {n : ℕ} {B : Finset ℕ} (hn : 0 < n) (hB : IsPrimeFinset B)
    (hsum : setSum B = n) : B.card ≤ maxPartCount n := by
  rw [maxPartCount_def]
  exact Finset.le_sup (f := Finset.card) (mem_distinctPrimePartitions_iff.mpr ⟨hn, hB, hsum⟩)

/-- For every nonnegative integer `n`, `K(n) ≤ L(n)`. -/
theorem maxProdPartCount_le_maxPartCount (n : ℕ) : maxProdPartCount n ≤ maxPartCount n := by
  by_cases hn : AdmitsDistinctPrimePartition n
  · rw [maxProdPartCount_def, maxPartCount_def]
    exact Finset.le_sup (f := Finset.card) (maxProdPrimeSet_mem hn)
  · rw [maxProdPartCount_eq_zero_of_not_admits hn, maxPartCount_eq_zero_of_not_admits hn]

/-- The Deléglise–Nicolas maximum product of a finite set of primes with sum at most `n`. -/
def maxBoundedSumPrimeProd (n : ℕ) : ℕ :=
  ((Nat.primesLE n).powerset.filter (fun A ↦ setSum A ≤ n)).sup setProd

/-- Definitional expansion of `maxBoundedSumPrimeProd`. -/
theorem maxBoundedSumPrimeProd_def (n : ℕ) :
    maxBoundedSumPrimeProd n =
      ((Nat.primesLE n).powerset.filter (fun A ↦ setSum A ≤ n)).sup setProd := by rfl

/-- Every finite set of primes with sum at most `n` has product at most
`maxBoundedSumPrimeProd n`. -/
theorem setProd_le_maxBoundedSumPrimeProd {n : ℕ} {A : Finset ℕ} (hA : IsPrimeFinset A)
    (hsum : setSum A ≤ n) : setProd A ≤ maxBoundedSumPrimeProd n := by
  rw [maxBoundedSumPrimeProd_def]
  refine Finset.le_sup (f := setProd) ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun p hp ↦ Nat.mem_primesLE.mpr ⟨le_trans (le_setSum_of_mem hp) hsum, hA p hp⟩, hsum⟩

/-- Any finite set of primes summing to `n > 0` that maximizes `setProd` among prime sets summing
to `n` has cardinality `maxProdPartCount n`. -/
theorem card_eq_maxProdPartCount_of_attains_exact_sum {n : ℕ} {A : Finset ℕ} (hn : 0 < n)
    (hA : IsPrimeFinset A) (hsum : setSum A = n)
    (hmax : ∀ B : Finset ℕ, IsPrimeFinset B → setSum B = n → setProd B ≤ setProd A) :
    A.card = maxProdPartCount n := by
  rw [maxProdPartCount_def, maxProdPrimeSet_eq_of_forall_setProd_le hn hA hsum hmax]

/-! ### Product-minimal finite sets of primes -/

/-- A finite set of primes `A` is product-minimal for its sum if no finite set of primes with the
same sum has strictly smaller product. -/
def IsProductMinimal (A : Finset ℕ) : Prop :=
  IsPrimeFinset A ∧ ∀ B : Finset ℕ, IsPrimeFinset B → setSum B = setSum A → setProd A ≤ setProd B

/-- Definitional expansion of `IsProductMinimal`. -/
theorem isProductMinimal_def (A : Finset ℕ) :
    IsProductMinimal A =
      (IsPrimeFinset A ∧
        ∀ B : Finset ℕ, IsPrimeFinset B → setSum B = setSum A → setProd A ≤ setProd B) := by rfl

/-- Equivalence characterization of `IsProductMinimal`. -/
@[simp, grind =]
theorem isProductMinimal_iff {A : Finset ℕ} :
    IsProductMinimal A ↔
      IsPrimeFinset A ∧
        ∀ B : Finset ℕ, IsPrimeFinset B → setSum B = setSum A → setProd A ≤ setProd B := Iff.rfl

/-- Every product-minimal finite set consists of primes. -/
theorem IsProductMinimal.isPrimeFinset {A : Finset ℕ} (hA : IsProductMinimal A) :
    IsPrimeFinset A := hA.1

/-- Product-minimality bound against another finite set of primes of the same sum. -/
theorem IsProductMinimal.setProd_le {A B : Finset ℕ} (hA : IsProductMinimal A)
    (hB : IsPrimeFinset B) (hsum : setSum B = setSum A) : setProd A ≤ setProd B :=
  hA.2 B hB hsum

/-- Any finite set of primes with the same sum as a product-minimal set `A` and product at most
`setProd A` equals `A`. -/
theorem IsProductMinimal.eq_of_setProd_le {A B : Finset ℕ} (hA : IsProductMinimal A)
    (hB : IsPrimeFinset B) (hsum : setSum B = setSum A) (hle : setProd B ≤ setProd A) : B = A :=
  eq_of_setProd_eq hB hA.isPrimeFinset (le_antisymm hle (hA.setProd_le hB hsum))

/-- Existence and uniqueness of a product-minimal finite set of primes summing to `n`. -/
theorem existsUnique_min_prod_prime_partition {n : ℕ} (hn : AdmitsDistinctPrimePartition n) :
    ∃! A : Finset ℕ, A ∈ distinctPrimePartitions n ∧ IsProductMinimal A := by
  obtain ⟨A, hAmem, hAmin⟩ := Finset.exists_min_image (distinctPrimePartitions n) setProd hn
  obtain ⟨hnpos, hAp, hAsum⟩ := mem_distinctPrimePartitions_iff.mp hAmem
  have hAminP : IsProductMinimal A := ⟨hAp, fun B hBp hBsum ↦
    hAmin B (mem_distinctPrimePartitions_iff.mpr ⟨hnpos, hBp, hBsum.trans hAsum⟩)⟩
  refine ⟨A, ⟨hAmem, hAminP⟩, fun B ⟨hBmem, hBminP⟩ ↦ ?_⟩
  obtain ⟨_, hBp, hBsum⟩ := mem_distinctPrimePartitions_iff.mp hBmem
  have hsumBA : setSum B = setSum A := hBsum.trans hAsum.symm
  exact hAminP.eq_of_setProd_le hBp hsumBA (hBminP.setProd_le hAp hsumBA.symm)

/-- The unique product-minimal finite set of primes summing to `n`, or `∅` if none exists. -/
def minProdPrimeSet (n : ℕ) : Finset ℕ :=
  ((distinctPrimePartitions n).filter
    (fun A ↦ ∀ B ∈ distinctPrimePartitions n, setProd A ≤ setProd B)).sup id

/-- Definitional expansion of `minProdPrimeSet`. -/
theorem minProdPrimeSet_def (n : ℕ) :
    minProdPrimeSet n =
      ((distinctPrimePartitions n).filter
        (fun A ↦ ∀ B ∈ distinctPrimePartitions n, setProd A ≤ setProd B)).sup id := by rfl

/-- At `0`, `minProdPrimeSet` is empty. -/
@[simp] theorem minProdPrimeSet_zero : minProdPrimeSet 0 = ∅ := by simp [minProdPrimeSet_def]

/-- When `n` admits no distinct-prime partition, `minProdPrimeSet n` is empty. -/
theorem minProdPrimeSet_eq_empty_of_not_admits {n : ℕ}
    (hn : ¬ AdmitsDistinctPrimePartition n) : minProdPrimeSet n = ∅ := by
  rw [admitsDistinctPrimePartition_def, Finset.not_nonempty_iff_eq_empty] at hn
  simp [minProdPrimeSet_def, hn]

/-- Characterization of `minProdPrimeSet n` when `n` admits a distinct-prime partition. -/
theorem minProdPrimeSet_eq_iff {n : ℕ} (hn : AdmitsDistinctPrimePartition n) {A : Finset ℕ} :
    minProdPrimeSet n = A ↔ A ∈ distinctPrimePartitions n ∧ IsProductMinimal A := by
  obtain ⟨A₀, ⟨hA₀mem, hA₀min⟩, huniq⟩ := existsUnique_min_prod_prime_partition hn
  obtain ⟨hnpos, _, hA₀sum⟩ := mem_distinctPrimePartitions_iff.mp hA₀mem
  have hfilt :
      (distinctPrimePartitions n).filter
          (fun B ↦ ∀ C ∈ distinctPrimePartitions n, setProd B ≤ setProd C) = {A₀} := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hBmem, hBmin⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨_, hBp, hBsum⟩ := mem_distinctPrimePartitions_iff.mp hBmem
      exact huniq B ⟨hBmem, hBp, fun C hCp hCsum ↦
        hBmin C (mem_distinctPrimePartitions_iff.mpr ⟨hnpos, hCp, hCsum.trans hBsum⟩)⟩
    · subst h
      exact ⟨hA₀mem, fun C hCmem ↦ hA₀min.setProd_le
        (mem_distinctPrimePartitions_iff.mp hCmem).2.1
        ((mem_distinctPrimePartitions_iff.mp hCmem).2.2.trans hA₀sum.symm)⟩
  have hsup : minProdPrimeSet n = A₀ := by
    rw [minProdPrimeSet_def, hfilt, Finset.sup_singleton, id_eq]
  rw [hsup]
  exact ⟨fun h ↦ h ▸ ⟨hA₀mem, hA₀min⟩, fun h ↦ (huniq A h).symm⟩

/-- When `n` admits a distinct-prime partition, `minProdPrimeSet n` belongs to
`distinctPrimePartitions n`. -/
theorem minProdPrimeSet_mem {n : ℕ} (hn : AdmitsDistinctPrimePartition n) :
    minProdPrimeSet n ∈ distinctPrimePartitions n := ((minProdPrimeSet_eq_iff hn).mp rfl).1

/-- For every `n`, `minProdPrimeSet n` consists of primes. -/
@[simp] theorem isPrimeFinset_minProdPrimeSet (n : ℕ) : IsPrimeFinset (minProdPrimeSet n) := by
  by_cases hn : AdmitsDistinctPrimePartition n
  · exact (mem_distinctPrimePartitions_iff.mp (minProdPrimeSet_mem hn)).2.1
  · rw [minProdPrimeSet_eq_empty_of_not_admits hn]
    exact isPrimeFinset_empty

/-- When `n` admits a distinct-prime partition, `minProdPrimeSet n` is product-minimal. -/
theorem isProductMinimal_minProdPrimeSet {n : ℕ} (hn : AdmitsDistinctPrimePartition n) :
    IsProductMinimal (minProdPrimeSet n) := ((minProdPrimeSet_eq_iff hn).mp rfl).2

/-- When `n` admits a distinct-prime partition, `minProdPrimeSet n` sums to `n`. -/
theorem setSum_minProdPrimeSet {n : ℕ} (hn : AdmitsDistinctPrimePartition n) :
    setSum (minProdPrimeSet n) = n :=
  (mem_distinctPrimePartitions_iff.mp (minProdPrimeSet_mem hn)).2.2

/-- Every distinct-prime partition of `n` has product at least `setProd (minProdPrimeSet n)`. -/
theorem setProd_minProdPrimeSet_le {n : ℕ} {B : Finset ℕ}
    (hB : B ∈ distinctPrimePartitions n) : setProd (minProdPrimeSet n) ≤ setProd B := by
  have hn : AdmitsDistinctPrimePartition n := ⟨B, hB⟩
  obtain ⟨_, hBp, hBsum⟩ := mem_distinctPrimePartitions_iff.mp hB
  exact (isProductMinimal_minProdPrimeSet hn).setProd_le hBp
    (hBsum.trans (setSum_minProdPrimeSet hn).symm)

/-- Every nonempty product-minimal finite set of primes is recovered from its sum via
`minProdPrimeSet`. -/
theorem minProdPrimeSet_setSum_eq_self {A : Finset ℕ} (hA : IsProductMinimal A)
    (hne : A.Nonempty) : minProdPrimeSet (setSum A) = A := by
  have hn : AdmitsDistinctPrimePartition (setSum A) :=
    admitsDistinctPrimePartition_of_isPrimeFinset hA.isPrimeFinset hne
  exact (minProdPrimeSet_eq_iff hn).mpr
    ⟨mem_distinctPrimePartitions_iff.mpr ⟨hn.pos, hA.isPrimeFinset, rfl⟩, hA⟩

/-! ### Cumulative primes up to `x`, sum `σ_x`, and primorial `T_x` -/

/-- Sum of all primes at most `x`. -/
def primeSumLE (x : ℕ) : ℕ := setSum (Nat.primesLE x)

/-- Product of all primes at most `x`. -/
def primeProdLE (x : ℕ) : ℕ := setProd (Nat.primesLE x)

/-- Definitional expansion of `primeSumLE`. -/
theorem primeSumLE_def (x : ℕ) : primeSumLE x = setSum (Nat.primesLE x) := by rfl

/-- Definitional expansion of `primeProdLE`. -/
theorem primeProdLE_def (x : ℕ) : primeProdLE x = setProd (Nat.primesLE x) := by rfl

/-- Every finite set of primes with sum at most `x` is contained in `Nat.primesLE x`. -/
theorem subset_primesLE_of_setSum_le {A : Finset ℕ} {x : ℕ} (hA : IsPrimeFinset A)
    (hle : setSum A ≤ x) : A ⊆ Nat.primesLE x :=
  fun p hp ↦ Nat.mem_primesLE.mpr ⟨le_trans (le_setSum_of_mem hp) hle, hA p hp⟩

/-- Every finite set of primes with sum strictly below `x` is contained in `Nat.primesLE x`. -/
theorem subset_primesLE_of_setSum_lt {A : Finset ℕ} {x : ℕ} (hA : IsPrimeFinset A)
    (hlt : setSum A < x) : A ⊆ Nat.primesLE x := subset_primesLE_of_setSum_le hA hlt.le

/-- The primorial `primeProdLE x` is positive for every `x`. -/
theorem primeProdLE_pos (x : ℕ) : 0 < primeProdLE x := (isPrimeFinset_primesLE x).setProd_pos

/-- Monotonicity of `primeSumLE`. -/
theorem primeSumLE_mono : Monotone primeSumLE := by
  intro x₁ x₂ hle
  have hadd := setSum_sdiff_add (Nat.primesLE_mono hle)
  rw [primeSumLE_def, primeSumLE_def]
  omega

/-- Difference of cumulative prime sums expressed over primes in `(x₁, x₂]`. -/
theorem primeSumLE_sub_primeSumLE {x₁ x₂ : ℕ} (hle : x₁ ≤ x₂) :
    primeSumLE x₂ - primeSumLE x₁ = setSum (Nat.primesLE x₂ \ Nat.primesLE x₁) := by
  rw [primeSumLE_def, primeSumLE_def, setSum_sdiff (Nat.primesLE_mono hle)]

/-- For `x₁ < x₂` with `x₂` prime, the cumulative prime sum increases by at least `x₂`. -/
theorem le_primeSumLE_sub_primeSumLE_of_prime {x₁ x₂ : ℕ} (hlt : x₁ < x₂) (hx₂ : x₂.Prime) :
    x₂ ≤ primeSumLE x₂ - primeSumLE x₁ := by
  rw [primeSumLE_sub_primeSumLE hlt.le]
  apply le_setSum_of_mem
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  exact ⟨⟨le_rfl, hx₂⟩, fun h ↦ absurd h.1 (not_le_of_gt hlt)⟩

/-- Strict increase of `primeSumLE` when stepping to a strictly larger prime. -/
theorem primeSumLE_lt_primeSumLE_of_prime {x₁ x₂ : ℕ} (hlt : x₁ < x₂) (hx₂ : x₂.Prime) :
    primeSumLE x₁ < primeSumLE x₂ := by
  have hdiff := le_primeSumLE_sub_primeSumLE_of_prime hlt hx₂
  have hpos := hx₂.pos
  omega

end Papers.arxiv_2610_19534
