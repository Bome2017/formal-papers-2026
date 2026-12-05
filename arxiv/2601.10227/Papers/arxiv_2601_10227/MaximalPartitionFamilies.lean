module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campioni, "Unrefinable Partitions
   into Distinct Parts and Numerical Semigroups", arXiv:2601.10227v1,
   https://arxiv.org/abs/2601.10227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10227.UnrefinablePartitions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Maximal Unrefinable Partitions and Explicit Exceptional Families

This module defines unrefinable partitions with maximal number of missing parts (`\bar{U}` and
`\bar{U}(L)`), maximal unrefinable partitions (`\widetilde{U}_N` and `\widetilde{U}`), and the
explicit partition families (`prefixPlusOne`, `tildePi`, `doubleTailPartition`, `oddTailPartition`,
`widehatUSet`, and `repairedWidehatUSet`) for Section 3 of Lorenzo Campioni, *Unrefinable Partitions
into Distinct Parts and Numerical Semigroups* (`arXiv:2601.10227v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10227.IsMaxMissingUnrefinable`,
  `Papers.arxiv_2601_10227.maxMissingUnrefinableSet`,
  `Papers.arxiv_2601_10227.unrefinableOfLargestPart`,
  `Papers.arxiv_2601_10227.maxMissingUnrefinableOfLargestPart`: partitions achieving `⌊λ_t / 2⌋`
  missing parts and largest-part strata.
- `Papers.arxiv_2601_10227.IsMaximalUnrefinable`,
  `Papers.arxiv_2601_10227.maximalUnrefinablePartitions`,
  `Papers.arxiv_2601_10227.maximalUnrefinablePartitions_nonempty`,
  `Papers.arxiv_2601_10227.maximalUnrefinableSet`: maximal unrefinable partitions of weight `N`.
- `Papers.arxiv_2601_10227.prefixPlusOne`, `Papers.arxiv_2601_10227.tildePi`,
  `Papers.arxiv_2601_10227.doubleTailPartition`, `Papers.arxiv_2601_10227.oddTailPartition`,
  `Papers.arxiv_2601_10227.widehatUSet`, `Papers.arxiv_2601_10227.repairedWidehatUSet`,
  `Papers.arxiv_2601_10227.widehatUSet_subset_repairedWidehatUSet`: explicit partition families.

## Source correspondence

Specification file: `main.tex` (`arXiv:2601.10227v1`).

- `main.tex:637-642` (Definition 12): `IsMaxMissingUnrefinable`, `maxMissingUnrefinableSet`,
  `unrefinableOfLargestPart`, `maxMissingUnrefinableOfLargestPart`.
- `main.tex:749-755` (Definition 13, ): `IsMaximalUnrefinable`,
  `maximalUnrefinablePartitions`, `maximalUnrefinablePartitions_nonempty`,
  `maximalUnrefinableSet`.
- `main.tex:757-769` (Proposition 4 definitions): `tildePi`, `doubleTailPartition`,
  `oddTailPartition`, `widehatUSet`, `repairedWidehatUSet`.

## Formalization Notes

See `Papers/arxiv_2601_10227/MaximalUnrefinable.lean` for the omitted families in `\widehat{U}`.
-/

public section

namespace Papers.arxiv_2601_10227

section MaximalDefinitions

/-- An unrefinable partition `p` has the maximal number of missing parts (`p ∈ \bar{U}`) if
`(missingParts p).card = p.largestPart / 2`. -/
def IsMaxMissingUnrefinable {N : ℕ} (p : N.Partition) : Prop :=
  IsUnrefinable p ∧ (missingParts p).card = p.largestPart / 2

theorem isMaxMissingUnrefinable_def {N : ℕ} (p : N.Partition) :
    IsMaxMissingUnrefinable p =
      (IsUnrefinable p ∧ (missingParts p).card = p.largestPart / 2) := by
  rfl

@[simp]
theorem isMaxMissingUnrefinable_iff {N : ℕ} {p : N.Partition} :
    IsMaxMissingUnrefinable p ↔
      IsUnrefinable p ∧ (missingParts p).card = p.largestPart / 2 := by
  rfl

/-- Set `\bar{U}` of all unrefinable partitions (across all weights `N`) attaining the maximum
number `⌊λ_t / 2⌋` of missing parts. -/
def maxMissingUnrefinableSet : Set (Σ N : ℕ, N.Partition) :=
  {x | IsMaxMissingUnrefinable x.2}

theorem maxMissingUnrefinableSet_def :
    maxMissingUnrefinableSet = {x | IsMaxMissingUnrefinable x.2} := by
  rfl

@[simp]
theorem mem_maxMissingUnrefinableSet_iff {x : Σ N : ℕ, N.Partition} :
    x ∈ maxMissingUnrefinableSet ↔ IsMaxMissingUnrefinable x.2 := by
  rfl

/-- Set `U(L)` of all unrefinable partitions (across all weights `N`) whose largest part is `L`. -/
def unrefinableOfLargestPart (L : ℕ) : Set (Σ N : ℕ, N.Partition) :=
  {x | IsUnrefinable x.2 ∧ x.2.largestPart = L}

theorem unrefinableOfLargestPart_def (L : ℕ) :
    unrefinableOfLargestPart L = {x | IsUnrefinable x.2 ∧ x.2.largestPart = L} := by
  rfl

@[simp]
theorem mem_unrefinableOfLargestPart_iff {L : ℕ} {x : Σ N : ℕ, N.Partition} :
    x ∈ unrefinableOfLargestPart L ↔ IsUnrefinable x.2 ∧ x.2.largestPart = L := by
  rfl

/-- Set `\bar{U}(L)` of all unrefinable partitions with largest part `L` and `⌊L / 2⌋` missing
parts. -/
def maxMissingUnrefinableOfLargestPart (L : ℕ) : Set (Σ N : ℕ, N.Partition) :=
  {x | IsMaxMissingUnrefinable x.2 ∧ x.2.largestPart = L}

theorem maxMissingUnrefinableOfLargestPart_def (L : ℕ) :
    maxMissingUnrefinableOfLargestPart L =
      {x | IsMaxMissingUnrefinable x.2 ∧ x.2.largestPart = L} := by
  rfl

@[simp]
theorem mem_maxMissingUnrefinableOfLargestPart_iff {L : ℕ} {x : Σ N : ℕ, N.Partition} :
    x ∈ maxMissingUnrefinableOfLargestPart L ↔
      IsMaxMissingUnrefinable x.2 ∧ x.2.largestPart = L := by
  rfl

/-- Finiteness of `U(L)`: every partition into distinct parts with largest part `L` has weight at
most `T_L`. -/
theorem finite_unrefinableOfLargestPart (L : ℕ) : (unrefinableOfLargestPart L).Finite := by
  classical
  let boundSet : Finset (Σ N : ℕ, N.Partition) :=
    (Finset.Iic (triangularNumber L)).sigma unrefinablePartitions
  refine boundSet.finite_toSet.subset ?_
  intro ⟨N, p⟩ hx
  obtain ⟨hp, hL⟩ := mem_unrefinableOfLargestPart_iff.mp hx
  have hsum := sum_missingParts_add_weight (isUnrefinable_iff.mp hp).1
  rw [hL, ← triangularNumber_def] at hsum
  rw [Finset.mem_coe, Finset.mem_sigma]
  exact ⟨Finset.mem_Iic.mpr (by omega), mem_unrefinablePartitions_iff.mpr hp⟩

/-- Finiteness of `\bar{U}(L)`. -/
theorem finite_maxMissingUnrefinableOfLargestPart (L : ℕ) :
    (maxMissingUnrefinableOfLargestPart L).Finite :=
  (finite_unrefinableOfLargestPart L).subset fun _ hx ↦
    ⟨(isMaxMissingUnrefinable_iff.mp hx.1).1, hx.2⟩

/-- An unrefinable partition `p` of `N` is maximal if it maximizes `largestPart` among all
unrefinable partitions of `N`. -/
def IsMaximalUnrefinable {N : ℕ} (p : N.Partition) : Prop :=
  IsUnrefinable p ∧ ∀ q : N.Partition, IsUnrefinable q → q.largestPart ≤ p.largestPart

theorem isMaximalUnrefinable_def {N : ℕ} (p : N.Partition) :
    IsMaximalUnrefinable p =
      (IsUnrefinable p ∧ ∀ q : N.Partition, IsUnrefinable q → q.largestPart ≤ p.largestPart) := by
  rfl

@[simp]
theorem isMaximalUnrefinable_iff {N : ℕ} {p : N.Partition} :
    IsMaximalUnrefinable p ↔
      IsUnrefinable p ∧ ∀ q : N.Partition, IsUnrefinable q → q.largestPart ≤ p.largestPart := by
  rfl

/-- Finite set `\widetilde{U}_N` of maximal unrefinable partitions of `N`. -/
noncomputable def maximalUnrefinablePartitions (N : ℕ) : Finset N.Partition :=
  have := Classical.decPred (IsMaximalUnrefinable (N := N))
  (unrefinablePartitions N).filter IsMaximalUnrefinable

@[simp]
theorem mem_maximalUnrefinablePartitions_iff {N : ℕ} {p : N.Partition} :
    p ∈ maximalUnrefinablePartitions N ↔ IsMaximalUnrefinable p := by
  classical
  simp only [maximalUnrefinablePartitions, Finset.mem_filter, mem_unrefinablePartitions_iff,
    isMaximalUnrefinable_iff]
  tauto

/-- For every `N > 2`, `\widetilde{U}_N` is nonempty. -/
theorem maximalUnrefinablePartitions_nonempty {N : ℕ} (hN : 2 < N) :
    (maximalUnrefinablePartitions N).Nonempty := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (unrefinablePartitions N)
    Nat.Partition.largestPart (unrefinablePartitions_nonempty hN)
  refine ⟨p, mem_maximalUnrefinablePartitions_iff.mpr ⟨mem_unrefinablePartitions_iff.mp hp, ?_⟩⟩
  intro q hq
  exact hmax q (mem_unrefinablePartitions_iff.mpr hq)

/-- Set `\widetilde{U}` of all maximal unrefinable partitions across all weights `N`. -/
def maximalUnrefinableSet : Set (Σ N : ℕ, N.Partition) :=
  {x | IsMaximalUnrefinable x.2}

theorem maximalUnrefinableSet_def :
    maximalUnrefinableSet = {x | IsMaximalUnrefinable x.2} := by
  rfl

@[simp]
theorem mem_maximalUnrefinableSet_iff {x : Σ N : ℕ, N.Partition} :
    x ∈ maximalUnrefinableSet ↔ IsMaximalUnrefinable x.2 := by
  rfl

end MaximalDefinitions

section ExplicitPartitionFamilies

private lemma sigma_mk_distinct_eq_iff {N₁ N₂ : ℕ} {p₁ : N₁.Partition} {p₂ : N₂.Partition}
    (hp₁ : p₁ ∈ Nat.Partition.distincts N₁) (hp₂ : p₂ ∈ Nat.Partition.distincts N₂) :
    (⟨N₁, p₁⟩ : Σ N : ℕ, N.Partition) = ⟨N₂, p₂⟩ ↔ p₁.parts.toFinset = p₂.parts.toFinset := by
  constructor
  · exact congrArg (fun z : Σ N : ℕ, N.Partition ↦ z.2.parts.toFinset)
  · intro h
    have hp₁' : p₁.parts.Nodup := by
      simpa [Nat.Partition.distincts, Multiset.nodup_iff_count_le_one] using hp₁
    have hp₂' : p₂.parts.Nodup := by
      simpa [Nat.Partition.distincts, Multiset.nodup_iff_count_le_one] using hp₂
    have hparts : p₁.parts = p₂.parts := by
      have hval := congrArg Finset.val h
      rwa [Multiset.toFinset_val, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hp₁', Multiset.dedup_eq_self.mpr hp₂'] at hval
    have hN : N₁ = N₂ := by rw [← p₁.parts_sum, ← p₂.parts_sum, hparts]
    subst hN
    congr 1
    exact Nat.Partition.ext hparts

/-- The partition `(1, 2, ..., a, b)` of `T_a + b` for `a < b`. -/
def prefixPlusOne (a b : ℕ) (hab : a < b) : (triangularNumber a + b).Partition :=
  distinctPartitionOfFinsetWithSum (Finset.Icc 1 a ∪ {b})
    (fun x hx ↦ by
      rcases Finset.mem_union.mp hx with hx' | hx'
      · exact (Finset.mem_Icc.mp hx').1
      · rw [Finset.mem_singleton.mp hx']; omega)
    (by
      rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp; omega)),
        Finset.sum_singleton, triangularNumber_def])

@[simp]
theorem toFinset_parts_prefixPlusOne {a b : ℕ} (hab : a < b) :
    (prefixPlusOne a b hab).parts.toFinset = Finset.Icc 1 a ∪ {b} := by
  rw [prefixPlusOne, toFinset_parts_distinctPartitionOfFinsetWithSum]

@[simp]
theorem mem_parts_prefixPlusOne {a b : ℕ} (hab : a < b) {x : ℕ} :
    x ∈ (prefixPlusOne a b hab).parts ↔ (1 ≤ x ∧ x ≤ a) ∨ x = b := by
  rw [prefixPlusOne, mem_parts_distinctPartitionOfFinsetWithSum, Finset.mem_union,
    Finset.mem_Icc, Finset.mem_singleton]

@[simp]
theorem prefixPlusOne_mem_distincts {a b : ℕ} (hab : a < b) :
    prefixPlusOne a b hab ∈ Nat.Partition.distincts (triangularNumber a + b) := by
  rw [prefixPlusOne]
  exact distinctPartitionOfFinsetWithSum_mem_distincts _ _ _

@[simp]
theorem largestPart_prefixPlusOne {a b : ℕ} (hab : a < b) :
    (prefixPlusOne a b hab).largestPart = b := by
  rw [Nat.Partition.largestPart_eq_iff (by omega)]
  refine ⟨(mem_parts_prefixPlusOne hab).mpr (Or.inr rfl), fun x hx ↦ ?_⟩
  rcases (mem_parts_prefixPlusOne hab).mp hx with ⟨_, hxa⟩ | rfl <;> omega

@[simp]
theorem missingParts_prefixPlusOne {a b : ℕ} (hab : a < b) :
    missingParts (prefixPlusOne a b hab) = Finset.Icc (a + 1) (b - 1) := by
  ext x
  simp only [mem_missingParts_iff, largestPart_prefixPlusOne, mem_parts_prefixPlusOne,
    Finset.mem_Icc]
  omega

theorem card_missingParts_prefixPlusOne {a b : ℕ} (hab : a < b) :
    (missingParts (prefixPlusOne a b hab)).card = b - 1 - a := by
  rw [missingParts_prefixPlusOne, Nat.card_Icc]
  omega

/-- For `a < b ≤ 2 * a + 2`, `prefixPlusOne a b hab` is unrefinable. -/
theorem prefixPlusOne_isUnrefinable {a b : ℕ} (hab : a < b) (hb : b ≤ 2 * a + 2) :
    IsUnrefinable (prefixPlusOne a b hab) := by
  rw [isUnrefinable_iff_forall_pair_missingParts]
  refine ⟨prefixPlusOne_mem_distincts hab, ?_⟩
  intro u hu v hv huv
  rw [missingParts_prefixPlusOne, Finset.mem_Icc] at hu hv
  rw [mem_parts_prefixPlusOne]
  omega

private lemma triangularNumber_eq_add_three_top {n : ℕ} (hn : 3 ≤ n) :
    triangularNumber n = triangularNumber (n - 3) + (3 * n - 3) := by
  have h1 : triangularNumber (n - 2) = triangularNumber (n - 3) + (n - 2) := by
    conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, triangularNumber_succ]
    omega
  have h2 : triangularNumber (n - 1) = triangularNumber (n - 2) + (n - 1) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, triangularNumber_succ]
    omega
  have h3 : triangularNumber n = triangularNumber (n - 1) + n := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, triangularNumber_succ]
    omega
  omega

/-- The exceptional triangular partition `\widetilde{π}_n = (1, ..., n - 3, n + 1, 2n - 4)` of
weight `T_n` for `n ≥ 6`. -/
def tildePi (n : ℕ) (hn : 6 ≤ n) : (triangularNumber n).Partition :=
  distinctPartitionOfFinsetWithSum (Finset.Icc 1 (n - 3) ∪ {n + 1, 2 * n - 4})
    (fun x hx ↦ by
      rcases Finset.mem_union.mp hx with hx' | hx'
      · exact (Finset.mem_Icc.mp hx').1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        omega)
    (by
      have hdisj : Disjoint (Finset.Icc 1 (n - 3)) ({n + 1, 2 * n - 4} : Finset ℕ) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        rw [Finset.mem_Icc] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        omega
      rw [Finset.sum_union hdisj, Finset.sum_pair (by omega), ← triangularNumber_def,
        triangularNumber_eq_add_three_top (n := n) (by omega)]
      omega)

@[simp]
theorem toFinset_parts_tildePi {n : ℕ} (hn : 6 ≤ n) :
    (tildePi n hn).parts.toFinset = Finset.Icc 1 (n - 3) ∪ {n + 1, 2 * n - 4} := by
  rw [tildePi, toFinset_parts_distinctPartitionOfFinsetWithSum]

@[simp]
theorem mem_parts_tildePi {n : ℕ} (hn : 6 ≤ n) {x : ℕ} :
    x ∈ (tildePi n hn).parts ↔ (1 ≤ x ∧ x ≤ n - 3) ∨ x = n + 1 ∨ x = 2 * n - 4 := by
  rw [tildePi, mem_parts_distinctPartitionOfFinsetWithSum, Finset.mem_union, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton]

@[simp]
theorem tildePi_mem_distincts {n : ℕ} (hn : 6 ≤ n) :
    tildePi n hn ∈ Nat.Partition.distincts (triangularNumber n) := by
  rw [tildePi]
  exact distinctPartitionOfFinsetWithSum_mem_distincts _ _ _

@[simp]
theorem largestPart_tildePi {n : ℕ} (hn : 6 ≤ n) :
    (tildePi n hn).largestPart = 2 * n - 4 := by
  rw [Nat.Partition.largestPart_eq_iff (by omega)]
  refine ⟨(mem_parts_tildePi hn).mpr (Or.inr (Or.inr rfl)), fun x hx ↦ ?_⟩
  rcases (mem_parts_tildePi hn).mp hx with ⟨_, _⟩ | rfl | rfl <;> omega

@[simp]
theorem missingParts_tildePi {n : ℕ} (hn : 6 ≤ n) :
    missingParts (tildePi n hn) = Finset.Icc (n - 2) (2 * n - 5) \ {n + 1} := by
  ext x
  simp only [mem_missingParts_iff, largestPart_tildePi, mem_parts_tildePi, Finset.mem_sdiff,
    Finset.mem_Icc, Finset.mem_singleton]
  omega

theorem card_missingParts_tildePi {n : ℕ} (hn : 6 ≤ n) :
    (missingParts (tildePi n hn)).card = n - 3 := by
  rw [missingParts_tildePi, Finset.card_sdiff_of_subset
    (Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)),
    Nat.card_Icc, Finset.card_singleton]
  omega

/-- For every `n ≥ 6`, `\widetilde{π}_n` is unrefinable. -/
theorem tildePi_isUnrefinable {n : ℕ} (hn : 6 ≤ n) :
    IsUnrefinable (tildePi n hn) := by
  rw [isUnrefinable_iff_forall_pair_missingParts]
  refine ⟨tildePi_mem_distincts hn, ?_⟩
  intro u hu v hv huv
  rw [missingParts_tildePi, Finset.mem_sdiff, Finset.mem_Icc] at hu hv
  rw [mem_parts_tildePi]
  omega

private lemma nearTriangularNumber_add_two_three (m : ℕ) :
    nearTriangularNumber (m + 2) 3 = triangularNumber m + 2 * m := by
  rw [nearTriangularNumber_def, triangularNumber_succ, triangularNumber_succ]
  omega

/-- The partition `(1, 2, ..., m, 2m)` of weight `T_{m + 2, 3} = T_m + 2m` for `m ≥ 2`. -/
def doubleTailPartition (m : ℕ) (hm : 2 ≤ m) :
    (nearTriangularNumber (m + 2) 3).Partition :=
  distinctPartitionOfFinsetWithSum (Finset.Icc 1 m ∪ {2 * m})
    (fun x hx ↦ by
      rcases Finset.mem_union.mp hx with hx' | hx'
      · exact (Finset.mem_Icc.mp hx').1
      · rw [Finset.mem_singleton.mp hx']; omega)
    (by
      rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp; omega)),
        Finset.sum_singleton, ← triangularNumber_def, nearTriangularNumber_add_two_three])

@[simp]
theorem toFinset_parts_doubleTailPartition {m : ℕ} (hm : 2 ≤ m) :
    (doubleTailPartition m hm).parts.toFinset = Finset.Icc 1 m ∪ {2 * m} := by
  rw [doubleTailPartition, toFinset_parts_distinctPartitionOfFinsetWithSum]

@[simp]
theorem mem_parts_doubleTailPartition {m : ℕ} (hm : 2 ≤ m) {x : ℕ} :
    x ∈ (doubleTailPartition m hm).parts ↔ (1 ≤ x ∧ x ≤ m) ∨ x = 2 * m := by
  rw [doubleTailPartition, mem_parts_distinctPartitionOfFinsetWithSum, Finset.mem_union,
    Finset.mem_Icc, Finset.mem_singleton]

@[simp]
theorem doubleTailPartition_mem_distincts {m : ℕ} (hm : 2 ≤ m) :
    doubleTailPartition m hm ∈ Nat.Partition.distincts (nearTriangularNumber (m + 2) 3) := by
  rw [doubleTailPartition]
  exact distinctPartitionOfFinsetWithSum_mem_distincts _ _ _

@[simp]
theorem largestPart_doubleTailPartition {m : ℕ} (hm : 2 ≤ m) :
    (doubleTailPartition m hm).largestPart = 2 * m := by
  rw [Nat.Partition.largestPart_eq_iff (by omega)]
  refine ⟨(mem_parts_doubleTailPartition hm).mpr (Or.inr rfl), fun x hx ↦ ?_⟩
  rcases (mem_parts_doubleTailPartition hm).mp hx with ⟨_, _⟩ | rfl <;> omega

@[simp]
theorem missingParts_doubleTailPartition {m : ℕ} (hm : 2 ≤ m) :
    missingParts (doubleTailPartition m hm) = Finset.Icc (m + 1) (2 * m - 1) := by
  ext x
  simp only [mem_missingParts_iff, largestPart_doubleTailPartition, mem_parts_doubleTailPartition,
    Finset.mem_Icc]
  omega

theorem card_missingParts_doubleTailPartition {m : ℕ} (hm : 2 ≤ m) :
    (missingParts (doubleTailPartition m hm)).card = m - 1 := by
  rw [missingParts_doubleTailPartition, Nat.card_Icc]
  omega

/-- For every `m ≥ 2`, `doubleTailPartition m hm` is unrefinable. -/
theorem doubleTailPartition_isUnrefinable {m : ℕ} (hm : 2 ≤ m) :
    IsUnrefinable (doubleTailPartition m hm) := by
  rw [isUnrefinable_iff_forall_pair_missingParts]
  refine ⟨doubleTailPartition_mem_distincts hm, ?_⟩
  intro u hu v hv huv
  rw [missingParts_doubleTailPartition, Finset.mem_Icc] at hu hv
  rw [mem_parts_doubleTailPartition]
  omega

private lemma nearTriangularNumber_two_mul_four {k : ℕ} (hk : 2 ≤ k) :
    nearTriangularNumber (2 * k) 4 = triangularNumber (2 * k - 2) + (4 * k - 5) := by
  have h1 : triangularNumber (2 * k - 1) = triangularNumber (2 * k - 2) + (2 * k - 1) := by
    conv_lhs => rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, triangularNumber_succ]
    omega
  have h2 : triangularNumber (2 * k) = triangularNumber (2 * k - 1) + 2 * k := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, triangularNumber_succ]
    omega
  rw [nearTriangularNumber_def]
  omega

/-- The partition `(1, 2, ..., 2k - 2, 4k - 5)` of weight `T_{2k, 4}` for `k ≥ 3`. -/
def oddTailPartition (k : ℕ) (hk : 3 ≤ k) :
    (nearTriangularNumber (2 * k) 4).Partition :=
  distinctPartitionOfFinsetWithSum (Finset.Icc 1 (2 * k - 2) ∪ {4 * k - 5})
    (fun x hx ↦ by
      rcases Finset.mem_union.mp hx with hx' | hx'
      · exact (Finset.mem_Icc.mp hx').1
      · rw [Finset.mem_singleton.mp hx']; omega)
    (by
      rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp; omega)),
        Finset.sum_singleton, ← triangularNumber_def,
        nearTriangularNumber_two_mul_four (by omega)])

@[simp]
theorem toFinset_parts_oddTailPartition {k : ℕ} (hk : 3 ≤ k) :
    (oddTailPartition k hk).parts.toFinset = Finset.Icc 1 (2 * k - 2) ∪ {4 * k - 5} := by
  rw [oddTailPartition, toFinset_parts_distinctPartitionOfFinsetWithSum]

@[simp]
theorem mem_parts_oddTailPartition {k : ℕ} (hk : 3 ≤ k) {x : ℕ} :
    x ∈ (oddTailPartition k hk).parts ↔ (1 ≤ x ∧ x ≤ 2 * k - 2) ∨ x = 4 * k - 5 := by
  rw [oddTailPartition, mem_parts_distinctPartitionOfFinsetWithSum, Finset.mem_union,
    Finset.mem_Icc, Finset.mem_singleton]

@[simp]
theorem oddTailPartition_mem_distincts {k : ℕ} (hk : 3 ≤ k) :
    oddTailPartition k hk ∈ Nat.Partition.distincts (nearTriangularNumber (2 * k) 4) := by
  rw [oddTailPartition]
  exact distinctPartitionOfFinsetWithSum_mem_distincts _ _ _

@[simp]
theorem largestPart_oddTailPartition {k : ℕ} (hk : 3 ≤ k) :
    (oddTailPartition k hk).largestPart = 4 * k - 5 := by
  rw [Nat.Partition.largestPart_eq_iff (by omega)]
  refine ⟨(mem_parts_oddTailPartition hk).mpr (Or.inr rfl), fun x hx ↦ ?_⟩
  rcases (mem_parts_oddTailPartition hk).mp hx with ⟨_, _⟩ | rfl <;> omega

@[simp]
theorem missingParts_oddTailPartition {k : ℕ} (hk : 3 ≤ k) :
    missingParts (oddTailPartition k hk) = Finset.Icc (2 * k - 1) (4 * k - 6) := by
  ext x
  simp only [mem_missingParts_iff, largestPart_oddTailPartition, mem_parts_oddTailPartition,
    Finset.mem_Icc]
  omega

theorem card_missingParts_oddTailPartition {k : ℕ} (hk : 3 ≤ k) :
    (missingParts (oddTailPartition k hk)).card = 2 * k - 4 := by
  rw [missingParts_oddTailPartition, Nat.card_Icc]
  omega

/-- For every `k ≥ 3`, `oddTailPartition k hk` is unrefinable. -/
theorem oddTailPartition_isUnrefinable {k : ℕ} (hk : 3 ≤ k) :
    IsUnrefinable (oddTailPartition k hk) := by
  rw [isUnrefinable_iff_forall_pair_missingParts]
  refine ⟨oddTailPartition_mem_distincts hk, ?_⟩
  intro u hu v hv huv
  rw [missingParts_oddTailPartition, Finset.mem_Icc] at hu hv
  rw [mem_parts_oddTailPartition]
  omega

/-- The exceptional set `\widehat{U}` defined by
`{(1, ..., 2k - 3, 4k - 6) | k ≥ 4} ∪ {(1, ..., 2k - 2, 4k - 5) | k ≥ 4}`
`∪ {\widetilde{π}_n | n ≥ 6}`. -/
def widehatUSet : Set (Σ N : ℕ, N.Partition) :=
  {x | (∃ (k : ℕ) (_ : 4 ≤ k), x = ⟨_, doubleTailPartition (2 * k - 3) (by omega)⟩) ∨
       (∃ (k : ℕ) (_ : 4 ≤ k), x = ⟨_, oddTailPartition k (by omega)⟩) ∨
       (∃ (n : ℕ) (hn : 6 ≤ n), x = ⟨_, tildePi n hn⟩)}

theorem widehatUSet_def :
    widehatUSet =
      {x | (∃ (k : ℕ) (_ : 4 ≤ k), x = ⟨_, doubleTailPartition (2 * k - 3) (by omega)⟩) ∨
           (∃ (k : ℕ) (_ : 4 ≤ k), x = ⟨_, oddTailPartition k (by omega)⟩) ∨
           (∃ (n : ℕ) (hn : 6 ≤ n), x = ⟨_, tildePi n hn⟩)} := by
  rfl

/-- The complete exceptional family `\widehat{U}_{rep}` consisting of all maximal unrefinable
partitions that do not achieve `⌊λ_t / 2⌋` missing parts. -/
def repairedWidehatUSet : Set (Σ N : ℕ, N.Partition) :=
  {x | (∃ n : ℕ, 2 ≤ n ∧ n ≤ 5 ∧ x = ⟨_, completePartition n⟩) ∨
       (∃ (n : ℕ) (hn : 6 ≤ n), x = ⟨_, tildePi n hn⟩) ∨
       (∃ (m : ℕ) (hm : 2 ≤ m), x = ⟨_, doubleTailPartition m hm⟩) ∨
       (∃ (k : ℕ) (hk : 3 ≤ k), x = ⟨_, oddTailPartition k hk⟩)}

theorem repairedWidehatUSet_def :
    repairedWidehatUSet =
      {x | (∃ n : ℕ, 2 ≤ n ∧ n ≤ 5 ∧ x = ⟨_, completePartition n⟩) ∨
           (∃ (n : ℕ) (hn : 6 ≤ n), x = ⟨_, tildePi n hn⟩) ∨
           (∃ (m : ℕ) (hm : 2 ≤ m), x = ⟨_, doubleTailPartition m hm⟩) ∨
           (∃ (k : ℕ) (hk : 3 ≤ k), x = ⟨_, oddTailPartition k hk⟩)} := by
  rfl

/-- Every element of `\widehat{U}` belongs to `\widehat{U}_{rep}`. -/
theorem widehatUSet_subset_repairedWidehatUSet : widehatUSet ⊆ repairedWidehatUSet := by
  intro x hx
  rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨n, hn, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨2 * k - 3, by omega, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, by omega, rfl⟩))
  · exact Or.inr (Or.inl ⟨n, hn, rfl⟩)

end ExplicitPartitionFamilies


end Papers.arxiv_2601_10227
