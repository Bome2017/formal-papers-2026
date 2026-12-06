module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo M. Scarrica, "A Partition-Based
   Generating Function for Row-Convex Polyominoes", arXiv:2605.03203 (v1),
   https://arxiv.org/abs/2605.03203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Papers.arxiv_2605_03203.RowStacking

/-!
# Integer Partitions, Multinomial Fibers, Partition Enumeration, and Algorithm Correctness

This module formalizes integer partition counts and nonincreasing part-tuple representations,
analyzes the convolution recurrence and establishes the genuine restricted-partition recurrence,
develops the multinomial permutation factor and exact composition fiber counts over integer
partitions, analyzes the factored partition sum (exhibiting the counterexample at area $4$ while
proving agreement on $\le 2$-part and equal-part partitions and the exact repaired
partition–permutation formula), and formalizes the recursive partition-enumeration algorithm and
its exact equivalence with `rowConvexCount` from Vincenzo M. Scarrica, *A Partition-Based
Generating Function for Row-Convex Polyominoes* (`arXiv:2605.03203v1`,
`main.tex`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_03203.partitionCount`, `Papers.arxiv_2605_03203.NonincreasingPartSeq`,
  `Papers.arxiv_2605_03203.partitionEquivNonincreasingSeq`: integer partition count $P(N)$ and
  canonical bijection with nonincreasing positive integer tuples summing to $N$.
- `Papers.arxiv_2605_03203.partitionCount_two_ne_conv_sum`,
  `Papers.arxiv_2605_03203.not_forall_partitionCount_conv_recurrence`,
  `Papers.arxiv_2605_03203.eq_catalan_sub_one_of_conv_recurrence`,
  `Papers.arxiv_2605_03203.restrictedPartitions`,
  `Papers.arxiv_2605_03203.restrictedPartitionCount`,
  `Papers.arxiv_2605_03203.restrictedPartitionCount_recurrence`: disproof and Catalan
  identification of the quadratic convolution recurrence, plus the maximum-part recurrence.
- `Papers.arxiv_2605_03203.AllPartsEqual`, `Papers.arxiv_2605_03203.permFactor`,
  `Papers.arxiv_2605_03203.permFactor_eq_multinomial`,
  `Papers.arxiv_2605_03203.card_list_of_multiset_eq`,
  `Papers.arxiv_2605_03203.card_composition_fiber_eq_permFactor`: permutation factor
  $\Phi(\boldsymbol{\lambda})$, multinomial identity, and exact composition fiber counts.
- `Papers.arxiv_2605_03203.factoredPartitionSum`,
  `Papers.arxiv_2605_03203.factoredPartitionSum_four`,
  `Papers.arxiv_2605_03203.factoredPartitionSum_four_ne_rowConvexCount`,
  `Papers.arxiv_2605_03203.compShiftProd_eq_of_card_le_two_or_allPartsEqual`,
  `Papers.arxiv_2605_03203.rowConvexCount_eq_sum_partition_permutations`: analysis of the
  factored partition sum ($17 \ne 19$ at $N = 4$, agreement for $N \in \{1, 2, 3\}$) and the
  repaired partition–permutation enumeration formula.
- `Papers.arxiv_2605_03203.algPartitionsAux`, `Papers.arxiv_2605_03203.algPartitions`,
  `Papers.arxiv_2605_03203.algDistinctPermutations`, `Papers.arxiv_2605_03203.algRowConvex`,
  `Papers.arxiv_2605_03203.algRowConvex_eq_rowConvexCount`: executable partition-enumeration
  algorithm and proof that `algRowConvex N = rowConvexCount N` for all $N \ge 1$.

## Source correspondence

- `main.tex`:
  - Section 3, Definition 3.1 & Remark 3.1 (lines 277–290): `partitionCount`, `partitionCount_one`,
    `NonincreasingPartSeq`, `partitionEquivNonincreasingSeq`.
  - Section 3, Proposition 3.1 (lines 292–297): `partitionCount_two_ne_conv_sum`,
    `not_forall_partitionCount_conv_recurrence`, `eq_catalan_sub_one_of_conv_recurrence`,
    `restrictedPartitions`, `restrictedPartitionCount`, `restrictedPartitionCount_recurrence`.
  - Section 4, Definition 4.1 (lines 448–466): `AllPartsEqual`, `permFactor`,
    `permFactor_eq_multinomial`, `prod_count_factorial_dvd_card_factorial`,
    `card_list_of_multiset_eq`, `card_composition_fiber_eq_permFactor`.
  - Section 4, Theorem 4.1 (lines 468–494) and Section 6.1 (lines 548–558):
    `factoredPartitionSum`, `factoredPartitionSum_four`,
    `factoredPartitionSum_four_ne_rowConvexCount`,
    `compShiftProd_eq_of_card_le_two_or_allPartsEqual`, `factoredPartitionSum_one`,
    `factoredPartitionSum_two`, `factoredPartitionSum_three`,
    `rowConvexCount_eq_sum_partition_permutations`.
  - Section 6.4, Algorithm 1 (lines 715–753): `algPartitionsAux`,
    `algPartitions`, `algDistinctPermutations`, `algRowConvex`, `algRowConvex_eq_rowConvexCount`.

## Formalization Notes

- **Section 3, Proposition 3.1 (lines 292–297)**: The stated quadratic convolution recurrence
  $P(N) = \sum_{K=1}^{N-1} P(K) P(N - K)$ for $N \ge 2$ fails at $N = 2$, where
  $P(2) = 2 \ne 1 = P(1) P(1)$ (`partitionCount_two_ne_conv_sum`,
  `not_forall_partitionCount_conv_recurrence`); with $f(1) = 1$, this recurrence instead defines
  shifted Catalan numbers $f(N) = C_{N-1}$ (`eq_catalan_sub_one_of_conv_recurrence`). The genuine
  partition recurrence conditions on the maximum part (`restrictedPartitionCount_recurrence`),
  matching the recursive generator in Algorithm 1.
- **Section 4, Theorem 4.1 (lines 468–476)**: Because the consecutive row
  shift product $\prod_{i=1}^{\ell - 1} (\pi_i + \pi_{i+1} - 1)$ depends on the ordering of parts
  when $\ell \ge 3$ and parts are not all equal (for instance, for $(2, 1, 1)$ at $N = 4$, the
  permutations $(2, 1, 1)$ and $(1, 1, 2)$ have shift product $2$ whereas $(1, 2, 1)$ has shift
  product $4$), factoring $\Phi(\boldsymbol{\lambda})$ outside a single sorted representative
  yields $17 \ne 19 = S_{\mathrm{row}}(4)$ (`factoredPartitionSum_four_ne_rowConvexCount`).
  Summing the shift product over all distinct permutations of each partition yields the exact
  count `rowConvexCount N` (`rowConvexCount_eq_sum_partition_permutations`), which is what
  Section 6.1 and Algorithm 1 actually compute (`algRowConvex_eq_rowConvexCount`).
-/

public section

namespace Papers.arxiv_2605_03203

/-! ### Integer Partitions and Nonincreasing Tuple Representation -/

/-- Total number $P(N)$ of integer partitions of $N$. -/
@[nolint defsWithUnderscore]
def partitionCount (N : ℕ) : ℕ :=
  Fintype.card (Nat.Partition N)

lemma partitionCount_def (N : ℕ) : partitionCount N = Fintype.card (Nat.Partition N) := by rfl

/-- The empty multiset is the unique partition of $0$, so $P(0) = 1$. -/
@[simp, grind =] theorem partitionCount_zero : partitionCount 0 = 1 := by
  rw [partitionCount_def, Fintype.card_unique]

/-- The singleton $\{1\}$ is the unique partition of $1$, so $P(1) = 1$. -/
@[simp, grind =] theorem partitionCount_one : partitionCount 1 = 1 := by
  rw [partitionCount_def, Fintype.card_unique]

/-- Subtype of nonincreasing lists of positive integers summing to $N$. -/
@[nolint defsWithUnderscore]
abbrev NonincreasingPartSeq (N : ℕ) : Type :=
  {l : List ℕ // l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = N}

/-- Canonical equivalence between integer partitions `Nat.Partition N` and nonincreasing lists of
positive integers summing to $N$ (`NonincreasingPartSeq N`). -/
@[nolint defsWithUnderscore]
def partitionEquivNonincreasingSeq (N : ℕ) : Nat.Partition N ≃ NonincreasingPartSeq N where
  toFun μ :=
    ⟨μ.parts.sort (· ≥ ·), Multiset.pairwise_sort μ.parts (· ≥ ·),
     fun _ hx ↦ μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx),
     by rw [← Multiset.sum_coe, Multiset.sort_eq]; exact μ.parts_sum⟩
  invFun l := Nat.Partition.ofSums N ↑l.1 (by rw [Multiset.sum_coe]; exact l.2.2.2)
  left_inv μ := by
    ext1; rw [Nat.Partition.ofSums_parts, Multiset.sort_eq, Multiset.filter_eq_self]
    exact fun _ hx ↦ (μ.parts_pos hx).ne'
  right_inv l := by
    apply Subtype.ext; dsimp only
    have hfilt : Multiset.filter (· ≠ 0) (↑l.1 : Multiset ℕ) = ↑l.1 := by
      rw [Multiset.filter_eq_self]; intro x hx; have := l.2.2.1 x (Multiset.mem_coe.mp hx); omega
    rw [Nat.Partition.ofSums_parts, hfilt, Multiset.coe_sort]
    exact (List.mergeSort_perm l.1 (· ≥ ·)).eq_of_pairwise'
      (List.pairwise_mergeSort' (· ≥ ·) l.1) l.2.1

@[simp, grind =] lemma partitionEquivNonincreasingSeq_apply (N : ℕ) (μ : Nat.Partition N) :
    (partitionEquivNonincreasingSeq N μ).1 = μ.parts.sort (· ≥ ·) := by rfl

/-- Scoped `Fintype` instance on `NonincreasingPartSeq N` transferred along
`partitionEquivNonincreasingSeq N`. -/
@[nolint defsWithUnderscore]
scoped instance instFintypeNonincreasingPartSeq (N : ℕ) : Fintype (NonincreasingPartSeq N) :=
  Fintype.ofEquiv (Nat.Partition N) (partitionEquivNonincreasingSeq N)

private lemma symm_partitionEquiv_parts {N : ℕ} (x : NonincreasingPartSeq N) :
    ((partitionEquivNonincreasingSeq N).symm x).parts = Multiset.ofList x.1 := by
  have hp := congrArg (fun y : NonincreasingPartSeq N ↦ Multiset.ofList y.1)
    ((partitionEquivNonincreasingSeq N).right_inv x)
  dsimp [partitionEquivNonincreasingSeq] at hp
  rwa [Multiset.sort_eq] at hp

/-! ### Restricted Partitions, Maximum-Part Recurrence, and Convolution Analysis -/

/-- `Finset` of integer partitions of $n$ whose parts are all at most $m$. -/
@[nolint defsWithUnderscore]
def restrictedPartitions (n m : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun μ ↦ ∀ x ∈ μ.parts, x ≤ m

lemma restrictedPartitions_def (n m : ℕ) :
    restrictedPartitions n m = Finset.univ.filter fun μ ↦ ∀ x ∈ μ.parts, x ≤ m := by rfl

@[simp, grind =] lemma mem_restrictedPartitions {n m : ℕ} {μ : Nat.Partition n} :
    μ ∈ restrictedPartitions n m ↔ ∀ x ∈ μ.parts, x ≤ m := by
  rw [restrictedPartitions_def, Finset.mem_filter, and_iff_right (Finset.mem_univ μ)]

/-- Number of integer partitions of $n$ whose parts are all at most $m$. -/
@[nolint defsWithUnderscore]
def restrictedPartitionCount (n m : ℕ) : ℕ :=
  (restrictedPartitions n m).card

lemma restrictedPartitionCount_def (n m : ℕ) :
    restrictedPartitionCount n m = (restrictedPartitions n m).card := by rfl

/-- Every part of a partition of $N$ is at most $N$, so $P(N)$ equals
`restrictedPartitionCount N N`. -/
theorem partitionCount_eq_restrictedPartitionCount (N : ℕ) :
    partitionCount N = restrictedPartitionCount N N := by
  rw [partitionCount_def, restrictedPartitionCount_def, ← Finset.card_univ]
  congr 1; ext μ
  simp only [Finset.mem_univ, mem_restrictedPartitions, true_iff]
  exact fun _ hx ↦ μ.le_of_mem_parts hx

/-- The empty partition is the unique partition of $0$ with parts at most $m$. -/
@[simp, grind =] theorem restrictedPartitionCount_zero_left (m : ℕ) :
    restrictedPartitionCount 0 m = 1 := by
  rw [restrictedPartitionCount_def]
  have heq : restrictedPartitions 0 m = Finset.univ := by
    ext μ; simp only [mem_restrictedPartitions, Finset.mem_univ, iff_true]
    intro x hx; rw [Nat.Partition.partition_zero_parts μ] at hx; simp at hx
  rw [heq, Finset.card_univ, Fintype.card_unique]

/-- For $n \ge 1$, no partition of $n$ has all parts $\le 0$. -/
@[simp, grind =] theorem restrictedPartitionCount_zero_right {n : ℕ} (hn : 1 ≤ n) :
    restrictedPartitionCount n 0 = 0 := by
  rw [restrictedPartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro μ hμ; rw [mem_restrictedPartitions] at hμ
  have hne : μ.parts ≠ 0 := fun h0 ↦ by
    have hs := μ.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have := μ.parts_pos hx; have := hμ x hx; omega

private lemma card_max_part_fiber {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (Finset.univ.filter fun μ : Nat.Partition n ↦ i ∈ μ.parts ∧ ∀ x ∈ μ.parts, x ≤ i).card =
      restrictedPartitionCount (n - i) i := by
  rw [restrictedPartitionCount_def]
  refine Finset.card_bij
    (fun μ hμ ↦ Nat.Partition.partitionWithPartEquiv hi1 hin ⟨μ, (Finset.mem_filter.mp hμ).2.1⟩)
    (fun μ hμ ↦ ?_) (fun _ _ _ _ heq ↦ congrArg Subtype.val
      ((Nat.Partition.partitionWithPartEquiv hi1 hin).injective heq))
    (fun ν hν ↦ ?_)
  · rw [mem_restrictedPartitions]; intro x hx
    rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hx
    exact (Finset.mem_filter.mp hμ).2.2 x (Multiset.mem_of_mem_erase hx)
  · rw [mem_restrictedPartitions] at hν
    let μ := (Nat.Partition.partitionWithPartEquiv hi1 hin).symm ν
    refine ⟨μ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, μ.2, fun x hx ↦ ?_⟩, by simp [μ]⟩
    rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts] at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact hν x hx'

/-- Conditioning on the maximum part yields the recurrence
$\mathrm{restrictedPartitionCount}(n, m) = \sum_{i=1}^{\min(n, m)}
\mathrm{restrictedPartitionCount}(n - i, i)$ for all $n \ge 1$. -/
theorem restrictedPartitionCount_recurrence {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    restrictedPartitionCount n m =
      ∑ i ∈ Finset.Icc 1 (min n m), restrictedPartitionCount (n - i) i := by
  rw [restrictedPartitionCount_def]
  have hpart :
      restrictedPartitions n m =
        (Finset.Icc 1 (min n m)).biUnion fun i ↦
          Finset.univ.filter fun μ : Nat.Partition n ↦ i ∈ μ.parts ∧ ∀ x ∈ μ.parts, x ≤ i := by
    ext μ
    simp only [mem_restrictedPartitions, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun hμ ↦ ?_,
      fun ⟨i, ⟨_, him⟩, _, hle⟩ x hx ↦ (hle x hx).trans (him.trans (min_le_right n m))⟩
    have hne_m : μ.parts ≠ 0 := fun h0 ↦ by
      have hs := μ.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
    obtain ⟨x₀, hx₀⟩ := Multiset.exists_mem_of_ne_zero hne_m
    have hne : μ.parts.toFinset.Nonempty := ⟨x₀, Multiset.mem_toFinset.mpr hx₀⟩
    let i := μ.parts.toFinset.max' hne
    have hi_mem : i ∈ μ.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
    exact ⟨i, ⟨μ.parts_pos hi_mem, le_min (μ.le_of_mem_parts hi_mem) (hμ i hi_mem)⟩,
      hi_mem, fun x hx ↦ Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
    exact card_max_part_fiber hi1 (him.trans (min_le_left n m))
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun μ hμi hμj ↦ hij ?_
    rw [Finset.mem_filter] at hμi hμj
    exact le_antisymm (hμj.2.2 i hμi.2.1) (hμi.2.2 j hμj.2.1)

/-- At $N = 2$, $P(2) = 2$ whereas $\sum_{K=1}^{1} P(K) P(2 - K) = P(1)^2 = 1$, refuting the
quadratic convolution identity for $P(N)$. -/
theorem partitionCount_two_ne_conv_sum :
    partitionCount 2 ≠
      ∑ K ∈ Finset.Icc 1 (2 - 1), partitionCount K * partitionCount (2 - K) := by
  have h2 : partitionCount 2 = 2 := by
    rw [partitionCount_eq_restrictedPartitionCount, restrictedPartitionCount_recurrence (by omega)]
    rw [show min 2 2 = 2 from rfl, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self,
      Finset.sum_singleton, ← partitionCount_eq_restrictedPartitionCount, partitionCount_one,
      restrictedPartitionCount_zero_left]
  rw [h2]; simp [partitionCount_one]

/-- The integer partition function `partitionCount` does not satisfy the quadratic convolution
recurrence $P(N) = \sum_{K=1}^{N-1} P(K) P(N - K)$ for all $N \ge 2$. -/
theorem not_forall_partitionCount_conv_recurrence :
    ¬ ∀ N ≥ 2,
        partitionCount N =
          ∑ K ∈ Finset.Icc 1 (N - 1), partitionCount K * partitionCount (N - K) :=
  fun h ↦ partitionCount_two_ne_conv_sum (h 2 le_rfl)

/-- Any function $f : \mathbb{N} \to \mathbb{N}$ satisfying $f(1) = 1$ and the quadratic
convolution recurrence $f(N) = \sum_{K=1}^{N-1} f(K) f(N - K)$ for all $N \ge 2$ coincides with
the shifted Catalan sequence $f(N) = C_{N-1}$ for all $N \ge 1$. -/
theorem eq_catalan_sub_one_of_conv_recurrence {f : ℕ → ℕ} (h1 : f 1 = 1)
    (hrec : ∀ N ≥ 2, f N = ∑ K ∈ Finset.Icc 1 (N - 1), f K * f (N - K)) :
    ∀ {N : ℕ}, 1 ≤ N → f N = catalan (N - 1) := by
  suffices h : ∀ n : ℕ, f (n + 1) = catalan n by
    intro N hN; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [add_comm 1 n, Nat.add_sub_cancel, h n]
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [Nat.zero_add, h1, catalan_zero]
    · rw [hrec (m + 2) (by omega), catalan_succ m]; symm
      refine Finset.sum_bij (fun (j : Fin (m + 1)) _ ↦ j.1 + 1)
        (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := j.2; omega⟩)
        (fun _ _ _ _ heq ↦ Fin.ext (by omega))
        (fun K hK ↦ ⟨⟨K - 1, by obtain ⟨_, hhi⟩ := Finset.mem_Icc.mp hK; omega⟩,
          Finset.mem_univ _, by obtain ⟨hlo, _⟩ := Finset.mem_Icc.mp hK; dsimp; omega⟩)
        (fun j _ ↦ ?_)
      have hm_sub : m + 2 - (j.1 + 1) = (m - j.1) + 1 := by have := j.2; omega
      rw [hm_sub, ih j.1 j.2, ih (m - j.1) (by omega)]

/-! ### Permutation Factor and Exact Composition Fiber Cardinality -/

/-- Predicate asserting that all parts of an integer partition `μ : Nat.Partition N` are equal. -/
@[nolint defsWithUnderscore]
def AllPartsEqual {N : ℕ} (μ : Nat.Partition N) : Prop :=
  ∀ a ∈ μ.parts, ∀ b ∈ μ.parts, a = b

lemma allPartsEqual_def {N : ℕ} (μ : Nat.Partition N) :
    AllPartsEqual μ = (∀ a ∈ μ.parts, ∀ b ∈ μ.parts, a = b) := by rfl

@[simp, grind =] lemma allPartsEqual_iff {N : ℕ} {μ : Nat.Partition N} :
    AllPartsEqual μ ↔ ∀ a ∈ μ.parts, ∀ b ∈ μ.parts, a = b := by rfl

/-- Computable `Decidable` instance on `AllPartsEqual μ`. -/
@[nolint defsWithUnderscore]
instance instDecidableAllPartsEqual {N : ℕ} (μ : Nat.Partition N) : Decidable (AllPartsEqual μ) :=
  decidable_of_iff (∀ a ∈ μ.parts.toFinset, ∀ b ∈ μ.parts.toFinset, a = b)
    (by simp only [allPartsEqual_iff, Multiset.mem_toFinset])

/-- Permutation factor $\Phi(\mu)$ of an integer partition `μ : Nat.Partition N`, equal to $1$ when
all parts of `μ` are equal and $\ell(\mu)! / \prod_{v} m_v!$ otherwise. -/
@[nolint defsWithUnderscore]
def permFactor {N : ℕ} (μ : Nat.Partition N) : ℕ :=
  if AllPartsEqual μ then 1
  else μ.parts.card.factorial / (∏ v ∈ μ.parts.toFinset, (μ.parts.count v).factorial)

lemma permFactor_def {N : ℕ} (μ : Nat.Partition N) :
    permFactor μ =
      if AllPartsEqual μ then 1
      else μ.parts.card.factorial /
        (∏ v ∈ μ.parts.toFinset, (μ.parts.count v).factorial) := by rfl

/-- For every multiset $m$ of natural numbers, the product of multiplicity factorials
$\prod_{v \in m.\mathrm{toFinset}} (m.\mathrm{count}\, v)!$ divides $(m.\mathrm{card})!$. -/
theorem prod_count_factorial_dvd_card_factorial (m : Multiset ℕ) :
    (∏ v ∈ m.toFinset, (m.count v).factorial) ∣ m.card.factorial := by
  rw [← Multiset.toFinset_sum_count_eq m]
  exact Nat.prod_factorial_dvd_factorial_sum m.toFinset m.count

/-- The piecewise definition of `permFactor` coincides identically with the multinomial quotient
$\ell(\mu)! / \prod_{v} m_v!$ for every partition `μ : Nat.Partition N`. -/
theorem permFactor_eq_multinomial {N : ℕ} (μ : Nat.Partition N) :
    permFactor μ =
      μ.parts.card.factorial / (∏ v ∈ μ.parts.toFinset, (μ.parts.count v).factorial) := by
  rw [permFactor_def]; split_ifs with heq
  · by_cases h0 : μ.parts = 0
    · simp [h0]
    · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
      have hsub : μ.parts.toFinset = {a} := by
        ext x; simp only [Multiset.mem_toFinset, Finset.mem_singleton]
        exact ⟨fun hx ↦ heq x hx a ha, fun h ↦ h ▸ ha⟩
      have hcard : μ.parts.count a = μ.parts.card := by
        have hs := Multiset.toFinset_sum_count_eq μ.parts; rwa [hsub, Finset.sum_singleton] at hs
      rw [hsub, Finset.prod_singleton, hcard, Nat.div_self (Nat.factorial_pos μ.parts.card)]
  · rfl

/-- Scoped finite subtype instance on lists whose underlying multiset equals `m`, enumerated via
`(m.sort (· ≤ ·)).permutations.toFinset`. -/
@[nolint defsWithUnderscore]
scoped instance instFintypeListOfMultisetEq (m : Multiset ℕ) :
    Fintype {l : List ℕ // Multiset.ofList l = m} :=
  Fintype.subtype ((m.sort (· ≤ ·)).permutations.toFinset) fun l ↦ by
    rw [List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe, Multiset.sort_eq]

private def consHeadFiberEquiv {m : Multiset ℕ} {a : ℕ} (ha : a ∈ m) :
    {l : List ℕ // (Multiset.ofList l = m) ∧ l.head? = some a} ≃
      {t : List ℕ // Multiset.ofList t = m.erase a} where
  toFun l :=
    ⟨l.1.tail, by
      rcases l with ⟨_ | ⟨x, t⟩, hm, hh⟩
      · simp at hh
      · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        change Multiset.ofList t = m.erase x
        have hm' : x ::ₘ Multiset.ofList t = m := hm; rw [← hm', Multiset.erase_cons_head]⟩
  invFun t :=
    ⟨a :: t.1, ⟨by change a ::ₘ Multiset.ofList t.1 = m; rw [t.2, Multiset.cons_erase ha], rfl⟩⟩
  left_inv l := by
    rcases l with ⟨_ | ⟨x, t⟩, hm, hh⟩
    · simp at hh
    · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; rfl
  right_inv _ := rfl

private lemma prod_count_factorial_erase_mul {m : Multiset ℕ} {a : ℕ} (ha : a ∈ m) :
    (∏ v ∈ (m.erase a).toFinset, ((m.erase a).count v).factorial) * m.count a =
      ∏ v ∈ m.toFinset, (m.count v).factorial := by
  have hcnt : m.count a = (m.erase a).count a + 1 := by
    conv_lhs => rw [← Multiset.cons_erase ha, Multiset.count_cons_self]
  have hprod_ext :
      ∏ v ∈ (m.erase a).toFinset, ((m.erase a).count v).factorial =
        ∏ v ∈ m.toFinset, ((m.erase a).count v).factorial :=
    Finset.prod_subset (Multiset.toFinset_subset.mpr (Multiset.erase_subset a m)) fun v _ hvn ↦ by
      rw [Multiset.mem_toFinset] at hvn
      rw [Multiset.count_eq_zero_of_notMem hvn, Nat.factorial_zero]
  have ha_fin : a ∈ m.toFinset := Multiset.mem_toFinset.mpr ha
  rw [hprod_ext, ← Finset.mul_prod_erase m.toFinset _ ha_fin,
    ← Finset.mul_prod_erase m.toFinset (fun v ↦ (m.count v).factorial) ha_fin]
  have hrest :
      ∏ v ∈ m.toFinset.erase a, ((m.erase a).count v).factorial =
        ∏ v ∈ m.toFinset.erase a, (m.count v).factorial :=
    Finset.prod_congr rfl fun v hv ↦ by rw [Multiset.count_erase_of_ne (Finset.ne_of_mem_erase hv)]
  rw [hrest, hcnt, Nat.factorial_succ]; ring

private lemma card_list_of_multiset_eq_of_card :
    ∀ (k : ℕ) (m : Multiset ℕ), m.card = k →
      Fintype.card {l : List ℕ // Multiset.ofList l = m} *
        (∏ v ∈ m.toFinset, (m.count v).factorial) = m.card.factorial
  | 0, m, hk => by
    have hm0 : m = 0 := Multiset.card_eq_zero.mp hk
    subst hm0
    have : Unique {l : List ℕ // Multiset.ofList l = 0} :=
      ⟨⟨⟨[], rfl⟩⟩, fun ⟨_, hl⟩ ↦ Subtype.ext (by simpa using hl)⟩
    rw [Fintype.card_unique, Multiset.toFinset_zero, Finset.prod_empty, Multiset.card_zero,
      Nat.factorial_zero, mul_one]
  | k + 1, m, hk => by
    have hpart :
        (Finset.univ : Finset {l : List ℕ // Multiset.ofList l = m}) =
          m.toFinset.biUnion fun a ↦ Finset.univ.filter fun l ↦ l.1.head? = some a := by
      ext ⟨l, hl⟩
      simp only [Finset.mem_univ, Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_filter,
        true_and, true_iff]
      rcases l with _ | ⟨a, t⟩
      · exfalso; have hc := congrArg Multiset.card hl; simp [hk] at hc
      · exact ⟨a, by rw [← hl, Multiset.mem_coe]; exact List.mem_cons_self, rfl⟩
    have hdisj :
        (m.toFinset : Set ℕ).PairwiseDisjoint fun a ↦
          Finset.univ.filter fun l : {l : List ℕ // Multiset.ofList l = m} ↦ l.1.head? = some a :=
      fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun l hla hlb ↦
        hab (Option.some.inj ((Finset.mem_filter.mp hla).2.symm.trans (Finset.mem_filter.mp hlb).2))
    have hcard_sum :
        Fintype.card {l : List ℕ // Multiset.ofList l = m} =
          ∑ a ∈ m.toFinset, Fintype.card {t : List ℕ // Multiset.ofList t = m.erase a} := by
      rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Multiset.mem_toFinset] at ha
      let e1 : {l : {l : List ℕ // Multiset.ofList l = m} // l.1.head? = some a} ≃
          {l : List ℕ // (Multiset.ofList l = m) ∧ l.head? = some a} :=
        ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter_univ _).trans
        (e1.trans (consHeadFiberEquiv ha)))
    rw [hcard_sum, Finset.sum_mul]
    have hterm :
        ∀ a ∈ m.toFinset,
          Fintype.card {t : List ℕ // Multiset.ofList t = m.erase a} *
              (∏ v ∈ m.toFinset, (m.count v).factorial) =
            m.count a * k.factorial := by
      intro a ha; rw [Multiset.mem_toFinset] at ha
      have hcard_er : (m.erase a).card = k := by rw [Multiset.card_erase_of_mem ha, hk]; rfl
      rw [← prod_count_factorial_erase_mul ha, ← mul_assoc,
        card_list_of_multiset_eq_of_card k (m.erase a) hcard_er, hcard_er, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Multiset.toFinset_sum_count_eq, hk,
      Nat.factorial_succ]

/-- Multinomial list-counting identity: for every multiset $m$ of natural numbers, the number of
lists whose underlying multiset is $m$ times $\prod_{v} (m.\mathrm{count}\, v)!$ equals
$(m.\mathrm{card})!$. -/
theorem card_list_of_multiset_eq (m : Multiset ℕ) :
    Fintype.card {l : List ℕ // Multiset.ofList l = m} *
      (∏ v ∈ m.toFinset, (m.count v).factorial) = m.card.factorial :=
  card_list_of_multiset_eq_of_card m.card m rfl

/-- Bijection between the composition fiber over `μ : Nat.Partition N` and lists whose underlying
multiset equals `μ.parts`. -/
@[nolint defsWithUnderscore]
def compositionFiberEquivList {N : ℕ} (μ : Nat.Partition N) :
    {c : Composition N // Nat.Partition.ofComposition N c = μ} ≃
      {l : List ℕ // Multiset.ofList l = μ.parts} where
  toFun c := ⟨c.1.blocks, by simpa using congrArg Nat.Partition.parts c.2⟩
  invFun l :=
    ⟨{ blocks := l.1
       blocks_pos := fun hx ↦ μ.parts_pos (l.2 ▸ Multiset.mem_coe.mpr hx)
       blocks_sum := by
         rw [← Multiset.sum_coe]
         exact (congrArg Multiset.sum l.2).trans μ.parts_sum },
     by ext1; exact l.2⟩
  left_inv _ := by ext1; ext1; rfl
  right_inv _ := by ext1; rfl

/-- For every integer partition `μ : Nat.Partition N`, the number of ordered compositions of $N$
with underlying partition `μ` equals `permFactor μ`. -/
theorem card_composition_fiber_eq_permFactor {N : ℕ} (μ : Nat.Partition N) :
    Fintype.card {c : Composition N // Nat.Partition.ofComposition N c = μ} = permFactor μ := by
  rw [Fintype.card_congr (compositionFiberEquivList μ), permFactor_eq_multinomial]
  exact (Nat.div_eq_of_eq_mul_left (Nat.prod_factorial_pos μ.parts.toFinset μ.parts.count)
    (card_list_of_multiset_eq μ.parts).symm).symm

/-! ### Factored Partition Sum, Counterexample, and Repaired Enumeration Formula -/

/-- Factored partition sum $\sum_{\mu \in \mathcal{P}(N)} \Phi(\mu) \prod_{i=1}^{\ell(\mu)-1}
(\lambda_i + \lambda_{i+1} - 1)$ evaluated on the nonincreasing part sequence of each partition. -/
@[nolint defsWithUnderscore]
def factoredPartitionSum (N : ℕ) : ℕ :=
  ∑ μ : Nat.Partition N, permFactor μ * listShiftProd (μ.parts.sort (· ≥ ·))

lemma factoredPartitionSum_def (N : ℕ) :
    factoredPartitionSum N =
      ∑ μ : Nat.Partition N, permFactor μ * listShiftProd (μ.parts.sort (· ≥ ·)) := by rfl

private lemma listShiftProd_eq_of_perm_card_le_two :
    ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → l₁.length ≤ 2 → listShiftProd l₁ = listShiftProd l₂
  | [], _, hp, _ => by rw [hp.nil_eq]
  | [a], l₂, hp, _ => by
    have h2 : l₂ = [a] := by simpa using hp.symm
    rw [h2]
  | [a, b], _, hp, _ => by rcases List.perm_pair.mp hp.symm with rfl | rfl <;> simp [add_comm]
  | _ :: _ :: _ :: _, _, _, hlen => by simp at hlen

private lemma listShiftProd_eq_of_perm_all_eq :
    ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → (∀ a ∈ l₁, ∀ b ∈ l₁, a = b) →
      listShiftProd l₁ = listShiftProd l₂
  | [], _, hp, _ => by rw [hp.nil_eq]
  | a :: t, l₂, hp, hall => by
    have ht : t = List.replicate t.length a :=
      List.eq_replicate_iff.mpr
        ⟨rfl, fun x hx ↦ hall x (List.mem_cons_of_mem a hx) a List.mem_cons_self⟩
    have hl₁ : a :: t = List.replicate (t.length + 1) a := by rw [List.replicate_succ, ← ht]
    have hl₂ : l₂ = List.replicate l₂.length a :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ hall x (hp.mem_iff.mpr hx) a List.mem_cons_self⟩
    rw [hl₁, hl₂, ← hp.length_eq, List.length_cons]

/-- Whenever $\ell(\mu) \le 2$ or all parts of $\mu$ are equal, every ordered composition $c$ in the
fiber of $\mu$ has the same consecutive shift product as the nonincreasing representative
`μ.parts.sort (· ≥ ·)`. -/
theorem compShiftProd_eq_of_card_le_two_or_allPartsEqual {N : ℕ} {μ : Nat.Partition N}
    (h : μ.parts.card ≤ 2 ∨ AllPartsEqual μ) {c : Composition N}
    (hc : Nat.Partition.ofComposition N c = μ) :
    compShiftProd c = listShiftProd (μ.parts.sort (· ≥ ·)) := by
  rw [compShiftProd_def]
  have hperm : c.blocks.Perm (μ.parts.sort (· ≥ ·)) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; exact congrArg Nat.Partition.parts hc
  rcases h with hle | hall
  · refine listShiftProd_eq_of_perm_card_le_two hperm ?_
    have hlen : (Multiset.ofList c.blocks).card = μ.parts.card :=
      congrArg (fun p : Nat.Partition N ↦ p.parts.card) hc
    simpa using hlen.trans_le hle
  · refine listShiftProd_eq_of_perm_all_eq hperm fun a ha b hb ↦ ?_
    have hparts := congrArg Nat.Partition.parts hc
    exact (allPartsEqual_iff.mp hall) a (hparts ▸ Multiset.mem_coe.mpr ha)
      b (hparts ▸ Multiset.mem_coe.mpr hb)

/-- Repaired partition–permutation enumeration formula: for all $N \ge 1$, `rowConvexCount N` equals
the sum over integer partitions $\mu \in \mathcal{P}(N)$ of the sum of `compShiftProd c` over all
distinct permutations (ordered compositions) $c$ of $\mu$. -/
theorem rowConvexCount_eq_sum_partition_permutations {N : ℕ} (hN : 1 ≤ N) :
    rowConvexCount N =
      ∑ μ : Nat.Partition N,
        ∑ c : {c : Composition N // Nat.Partition.ofComposition N c = μ}, compShiftProd c.1 := by
  rw [rowConvexCount_eq_compWeightSum hN, compWeightSum_def]
  let e : (Σ μ : Nat.Partition N, {c : Composition N // Nat.Partition.ofComposition N c = μ}) ≃
      Composition N :=
    ⟨fun p ↦ p.2.1, fun c ↦ ⟨Nat.Partition.ofComposition N c, ⟨c, rfl⟩⟩,
      fun ⟨_, _, rfl⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]; rfl

private lemma card_le_sum_of_pos : ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum
  | [], _ => by simp
  | a :: t, hpos => by
    simp only [List.length_cons, List.sum_cons]
    have := hpos a List.mem_cons_self
    have := card_le_sum_of_pos fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    omega

private lemma partition_card_le_two_or_allPartsEqual_of_le_three {N : ℕ} (hN : N ≤ 3)
    (μ : Nat.Partition N) : μ.parts.card ≤ 2 ∨ AllPartsEqual μ := by
  by_cases hcard : μ.parts.card ≤ 2
  · exact Or.inl hcard
  · right; rw [allPartsEqual_iff]
    have hall1 : ∀ x ∈ μ.parts, x = 1 := fun x hx ↦ by
      by_contra hne1
      have hx2 : 2 ≤ x := by have := μ.parts_pos hx; omega
      have hsum_er : μ.parts.card - 1 ≤ (μ.parts.erase x).sum := by
        let l := (μ.parts.erase x).toList
        have hlen : l.length = μ.parts.card - 1 := by
          rw [Multiset.length_toList, Multiset.card_erase_of_mem hx]; rfl
        rw [← hlen, ← Multiset.sum_toList (μ.parts.erase x)]
        exact card_le_sum_of_pos fun y hy ↦
          μ.parts_pos (Multiset.mem_of_mem_erase (Multiset.mem_toList.mp hy))
      have hsum : x + (μ.parts.erase x).sum = N := by
        rw [← Multiset.sum_cons, Multiset.cons_erase hx, μ.parts_sum]
      omega
    exact fun a ha b hb ↦ (hall1 a ha).trans (hall1 b hb).symm

private lemma factoredPartitionSum_eq_rowConvexCount_of_le_three {N : ℕ} (h1 : 1 ≤ N)
    (h3 : N ≤ 3) : factoredPartitionSum N = rowConvexCount N := by
  rw [factoredPartitionSum_def, rowConvexCount_eq_sum_partition_permutations h1]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hconst :
      ∀ c : {c : Composition N // Nat.Partition.ofComposition N c = μ},
        compShiftProd c.1 = listShiftProd (μ.parts.sort (· ≥ ·)) :=
    fun c ↦ compShiftProd_eq_of_card_le_two_or_allPartsEqual
      (partition_card_le_two_or_allPartsEqual_of_le_three h3 μ) c.2
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, card_composition_fiber_eq_permFactor μ,
    smul_eq_mul]

/-- Agreement of `factoredPartitionSum` and `rowConvexCount` at $N = 1$. -/
theorem factoredPartitionSum_one : factoredPartitionSum 1 = rowConvexCount 1 :=
  factoredPartitionSum_eq_rowConvexCount_of_le_three le_rfl (by omega)

/-- Agreement of `factoredPartitionSum` and `rowConvexCount` at $N = 2$. -/
theorem factoredPartitionSum_two : factoredPartitionSum 2 = rowConvexCount 2 :=
  factoredPartitionSum_eq_rowConvexCount_of_le_three (by omega) (by omega)

/-- Agreement of `factoredPartitionSum` and `rowConvexCount` at $N = 3$. -/
theorem factoredPartitionSum_three : factoredPartitionSum 3 = rowConvexCount 3 :=
  factoredPartitionSum_eq_rowConvexCount_of_le_three (by omega) le_rfl

/-! ### Recursive Partition-Enumeration Algorithm and Equivalence with `rowConvexCount` -/

private def algPartitionsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | fuel + 1, n + 1, maxPart =>
    ((List.range (min (n + 1) maxPart)).reverse.map (· + 1)).flatMap fun i ↦
      (algPartitionsFuel fuel (n + 1 - i) i).map (i :: ·)

/-- Auxiliary top-down generator of nonincreasing positive integer sequences summing to $n$ with
all parts at most `maxPart`. -/
@[nolint defsWithUnderscore]
def algPartitionsAux (n maxPart : ℕ) : List (List ℕ) :=
  algPartitionsFuel n n maxPart

/-- Executable top-down partition generator returning all nonincreasing positive integer tuples
summing to $N$. -/
@[nolint defsWithUnderscore]
def algPartitions (N : ℕ) : List (List ℕ) :=
  algPartitionsAux N N

/-- Executable distinct-permutation generator on lists of natural numbers. -/
@[nolint defsWithUnderscore]
def algDistinctPermutations (seq : List ℕ) : List (List ℕ) :=
  seq.permutations.dedup

/-- Executable row-convex polyomino enumeration algorithm summing `listShiftProd` over `[p]` when
all parts of `p` are equal and over `algDistinctPermutations p` otherwise, for each
`p ∈ algPartitions N`. -/
@[nolint defsWithUnderscore]
def algRowConvex (N : ℕ) : ℕ :=
  ((algPartitions N).map fun p ↦
    let sequences := if ∀ x ∈ p, ∀ y ∈ p, x = y then [p] else algDistinctPermutations p
    (sequences.map listShiftProd).sum).sum

private lemma algPartitionsFuel_eq :
    ∀ {fuel₁ fuel₂ n maxPart : ℕ}, n ≤ fuel₁ → n ≤ fuel₂ →
      algPartitionsFuel fuel₁ n maxPart = algPartitionsFuel fuel₂ n maxPart
  | 0, 0, 0, _, _, _ | 0, _ + 1, 0, _, _, _ | _ + 1, 0, 0, _, _, _ | _ + 1, _ + 1, 0, _, _, _ => rfl
  | 0, _, _ + 1, _, h₁, _ => by omega
  | _ + 1, 0, _ + 1, _, _, h₂ => by omega
  | f₁ + 1, f₂ + 1, n + 1, maxPart, h₁, h₂ => by
    simp only [algPartitionsFuel]
    refine List.flatMap_congr fun i hi ↦ ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
    rw [@algPartitionsFuel_eq f₁ f₂ (n + 1 - (k + 1)) (k + 1) (by omega) (by omega)]

private lemma algPartitionsAux_succ (n maxPart : ℕ) :
    algPartitionsAux (n + 1) maxPart =
      ((List.range (min (n + 1) maxPart)).reverse.map (· + 1)).flatMap fun i ↦
        (algPartitionsAux (n + 1 - i) i).map (i :: ·) := by
  simp only [algPartitionsAux, algPartitionsFuel]
  refine List.flatMap_congr fun i hi ↦ ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
  rw [@algPartitionsFuel_eq n (n + 1 - (k + 1)) (n + 1 - (k + 1)) (k + 1) (by omega) le_rfl]

private lemma mem_algPartitionsAux_iff :
    ∀ (n maxPart : ℕ) (l : List ℕ),
      l ∈ algPartitionsAux n maxPart ↔
        l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ maxPart) ∧ l.sum = n
  | 0, _, l => by
    simp only [algPartitionsAux, algPartitionsFuel, List.mem_singleton]
    refine ⟨by rintro rfl; simp, fun ⟨_, hpos, hsum⟩ ↦ ?_⟩
    rcases l with _ | ⟨a, t⟩
    · rfl
    · exfalso; have := (hpos a List.mem_cons_self).1; simp at hsum; omega
  | n + 1, maxPart, l => by
    rw [algPartitionsAux_succ]
    simp only [List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_range]
    constructor
    · rintro ⟨i, ⟨k, hk, rfl⟩, t, ht, rfl⟩
      have : n + 1 - (k + 1) < n + 1 := by omega
      rw [mem_algPartitionsAux_iff (n + 1 - (k + 1)) (k + 1) t] at ht
      obtain ⟨hpw, hbounds, hsum⟩ := ht
      refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ (hbounds x hx).2, hpw⟩, fun x hx ↦ ?_, by
        simp only [List.sum_cons]; omega⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨by omega, by omega⟩
      · exact ⟨(hbounds x hx').1, (hbounds x hx').2.trans (by omega)⟩
    · rintro ⟨hpw, hbounds, hsum⟩
      rcases l with _ | ⟨i, t⟩
      · simp at hsum
      · obtain ⟨hi1, himax⟩ := hbounds i List.mem_cons_self
        simp only [List.sum_cons] at hsum; rw [List.pairwise_cons] at hpw
        have : n + 1 - i < n + 1 := by omega
        refine ⟨i, ⟨i - 1, by omega, by omega⟩, t, ?_, rfl⟩
        rw [mem_algPartitionsAux_iff (n + 1 - i) i t]
        exact ⟨hpw.2, fun x hx ↦ ⟨(hbounds x (List.mem_cons_of_mem i hx)).1, hpw.1 x hx⟩, by omega⟩
termination_by n _ _ => n

private lemma nodup_algPartitionsAux : ∀ (n maxPart : ℕ), (algPartitionsAux n maxPart).Nodup
  | 0, _ => by simp [algPartitionsAux, algPartitionsFuel]
  | n + 1, maxPart => by
    rw [algPartitionsAux_succ, List.nodup_flatMap]
    have hnodup_idx : ((List.range (min (n + 1) maxPart)).reverse.map (· + 1)).Nodup := by
      rw [List.nodup_map_iff (fun _ _ h ↦ by omega), List.nodup_reverse]; exact List.nodup_range
    refine ⟨fun i hi ↦ ?_, hnodup_idx.pairwise_of_forall_ne fun i _ j _ hij ↦ ?_⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
      have : n + 1 - (k + 1) < n + 1 := by omega
      exact (nodup_algPartitionsAux (n + 1 - (k + 1)) (k + 1)).map fun _ _ h ↦ (List.cons.inj h).2
    · rw [Function.onFun, List.disjoint_left]; intro l hli hlj
      rw [List.mem_map] at hli hlj
      obtain ⟨_, _, rfl⟩ := hli; obtain ⟨_, _, heq⟩ := hlj
      exact hij (List.cons.inj heq).1.symm
termination_by n _ => n

/-- `algPartitions N` is duplicate-free and contains a list `l` if and only if `l` belongs to
`NonincreasingPartSeq N`. -/
theorem nodup_algPartitions_and_mem_iff (N : ℕ) :
    (algPartitions N).Nodup ∧
      ∀ l : List ℕ,
        l ∈ algPartitions N ↔ l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = N := by
  refine ⟨nodup_algPartitionsAux N N, fun l ↦ ?_⟩
  rw [algPartitions, mem_algPartitionsAux_iff]
  exact ⟨fun ⟨hp, hb, hs⟩ ↦ ⟨hp, fun x hx ↦ (hb x hx).1, hs⟩,
    fun ⟨hp, hb, hs⟩ ↦ ⟨hp, fun x hx ↦ ⟨hb x hx, hs ▸ List.le_sum_of_mem hx⟩, hs⟩⟩

private lemma sum_nonincreasingPartSeq_eq_list_sum (N : ℕ) (f : List ℕ → ℕ) :
    ∑ x : NonincreasingPartSeq N, f x.1 = ((algPartitions N).map f).sum := by
  have ⟨hnodup, hmem⟩ := nodup_algPartitions_and_mem_iff N
  have hbij : ∑ x : NonincreasingPartSeq N, f x.1 = ∑ l ∈ (algPartitions N).toFinset, f l :=
    Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ List.mem_toFinset.mpr ((hmem x.1).mpr x.2))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun l hl ↦ ⟨⟨l, (hmem l).mp (List.mem_toFinset.mp hl)⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, List.sum_toFinset _ hnodup]

private lemma partitionCount_eq_length_algPartitions (N : ℕ) :
    partitionCount N = (algPartitions N).length := by
  rw [partitionCount_def, Fintype.card_congr (partitionEquivNonincreasingSeq N),
    ← Finset.card_univ, Finset.card_eq_sum_ones]
  have h := sum_nonincreasingPartSeq_eq_list_sum N (fun _ ↦ 1)
  simpa using h

/-- Exact integer partition count $P(2) = 2$ (partitions $(2)$ and $(1, 1)$). -/
theorem partitionCount_two : partitionCount 2 = 2 := by
  rw [partitionCount_eq_length_algPartitions]; cbv

/-- Exact integer partition count $P(3) = 3$ (partitions $(3)$, $(2, 1)$, and $(1, 1, 1)$). -/
theorem partitionCount_three : partitionCount 3 = 3 := by
  rw [partitionCount_eq_length_algPartitions]; cbv

/-- Exact integer partition count $P(4) = 5$ (partitions $(4)$, $(3, 1)$, $(2, 2)$, $(2, 1, 1)$,
and $(1, 1, 1, 1)$). -/
theorem partitionCount_four : partitionCount 4 = 5 := by
  rw [partitionCount_eq_length_algPartitions]; cbv

/-- Exact evaluation of the factored partition sum at $N = 4$:
$\mathrm{factoredPartitionSum}(4) = 17$. -/
theorem factoredPartitionSum_four : factoredPartitionSum 4 = 17 := by
  rw [factoredPartitionSum_def, ← Equiv.sum_comp (partitionEquivNonincreasingSeq 4).symm]
  let f : List ℕ → ℕ := fun l ↦
    l.length.factorial / ((l.dedup.map fun v ↦ (l.count v).factorial).prod) * listShiftProd l
  have hterm : ∀ x : NonincreasingPartSeq 4,
      permFactor ((partitionEquivNonincreasingSeq 4).symm x) *
        listShiftProd (((partitionEquivNonincreasingSeq 4).symm x).parts.sort (· ≥ ·)) = f x.1 := by
    intro x
    let μ := (partitionEquivNonincreasingSeq 4).symm x
    have hparts : μ.parts = Multiset.ofList x.1 := symm_partitionEquiv_parts x
    have hsort : μ.parts.sort (· ≥ ·) = x.1 :=
      congrArg Subtype.val ((partitionEquivNonincreasingSeq 4).right_inv x)
    have hfin : μ.parts.toFinset = x.1.dedup.toFinset := by ext v; simp [hparts]
    have hcnt : ∀ v, μ.parts.count v = x.1.count v := fun v ↦ by rw [hparts, Multiset.coe_count]
    have hcard : μ.parts.card = x.1.length := by rw [hparts, Multiset.coe_card]
    rw [hsort, permFactor_eq_multinomial, hcard, hfin,
      Finset.prod_congr rfl fun v _ ↦ congrArg Nat.factorial (hcnt v),
      List.prod_toFinset _ (List.nodup_dedup _)]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, sum_nonincreasingPartSeq_eq_list_sum 4 f]
  have halg4 : algPartitions 4 = [[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]] := by cbv
  rw [halg4]; simp [f, List.dedup_cons_of_mem, List.dedup_cons_of_notMem, Nat.factorial]

/-- Counterexample at $N = 4$: `factoredPartitionSum 4 = 17 ≠ 19 = rowConvexCount 4`. -/
theorem factoredPartitionSum_four_ne_rowConvexCount :
    factoredPartitionSum 4 ≠ rowConvexCount 4 := by
  rw [factoredPartitionSum_four, rowConvexCount_four]; omega

private lemma algDistinctPermutations_eq_single_of_all_eq {p : List ℕ}
    (hall : ∀ x ∈ p, ∀ y ∈ p, x = y) : algDistinctPermutations p = [p] := by
  have hnodup : (algDistinctPermutations p).Nodup := List.nodup_dedup _
  have hmem : ∀ q, q ∈ algDistinctPermutations p ↔ q = p := fun q ↦ by
    rw [algDistinctPermutations, List.mem_dedup, List.mem_permutations]
    refine ⟨fun hqp ↦ ?_, fun h ↦ h ▸ List.Perm.refl p⟩
    rcases p with _ | ⟨a, t⟩
    · exact hqp.symm.nil_eq.symm
    · have hp : a :: t = List.replicate (a :: t).length a :=
        List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ hall x hx a List.mem_cons_self⟩
      have hq : q = List.replicate q.length a :=
        List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ hall x (hqp.subset hx) a List.mem_cons_self⟩
      rw [hq, hp, hqp.length_eq]
  rcases hlist : algDistinctPermutations p with _ | ⟨q, qs⟩
  · exact False.elim (List.not_mem_nil (hlist ▸ (hmem p).mpr rfl))
  · have hqp : q = p := (hmem q).mp (hlist ▸ List.mem_cons_self); subst hqp
    rcases qs with _ | ⟨r, rs⟩
    · rfl
    · exfalso
      have hrp : r = q := (hmem r).mp (hlist ▸ List.mem_cons_of_mem q List.mem_cons_self); subst hrp
      rw [hlist, List.nodup_cons] at hnodup; exact hnodup.1 List.mem_cons_self

/-- For all $N \ge 1$, the executable partition–permutation algorithm `algRowConvex N` computes
the exact number of row-convex polyominoes `rowConvexCount N`. -/
theorem algRowConvex_eq_rowConvexCount {N : ℕ} (hN : 1 ≤ N) :
    algRowConvex N = rowConvexCount N := by
  rw [algRowConvex, rowConvexCount_eq_sum_partition_permutations hN,
    ← Equiv.sum_comp (partitionEquivNonincreasingSeq N).symm]
  let g : List ℕ → ℕ := fun p ↦
    ((if ∀ x ∈ p, ∀ y ∈ p, x = y then [p] else algDistinctPermutations p).map listShiftProd).sum
  rw [← sum_nonincreasingPartSeq_eq_list_sum N g]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only [g]
  have hseq : (if ∀ a ∈ x.1, ∀ b ∈ x.1, a = b then [x.1] else algDistinctPermutations x.1) =
      algDistinctPermutations x.1 := by
    split_ifs with hall
    · exact (algDistinctPermutations_eq_single_of_all_eq hall).symm
    · rfl
  have hnodup : (algDistinctPermutations x.1).Nodup := List.nodup_dedup _
  rw [hseq, ← List.sum_toFinset listShiftProd hnodup]
  let μ := (partitionEquivNonincreasingSeq N).symm x
  have hparts : μ.parts = Multiset.ofList x.1 := symm_partitionEquiv_parts x
  symm
  refine Finset.sum_bij (fun c _ ↦ c.1.blocks) (fun c _ ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext (Composition.ext h)) (fun l hl ↦ ?_)
    (fun c _ ↦ compShiftProd_def c.1)
  · rw [List.mem_toFinset, algDistinctPermutations, List.mem_dedup, List.mem_permutations,
      ← Multiset.coe_eq_coe, ← hparts]
    exact congrArg Nat.Partition.parts c.2
  · rw [List.mem_toFinset, algDistinctPermutations, List.mem_dedup, List.mem_permutations] at hl
    let c : Composition N :=
      { blocks := l, blocks_pos := fun hx ↦ x.2.2.1 _ (hl.subset hx)
        blocks_sum := hl.sum_eq.trans x.2.2.2 }
    refine ⟨⟨c, ?_⟩, Finset.mem_univ _, rfl⟩
    ext1; rw [Nat.Partition.ofComposition_parts, hparts]; exact Multiset.coe_eq_coe.mpr hl

end Papers.arxiv_2605_03203
