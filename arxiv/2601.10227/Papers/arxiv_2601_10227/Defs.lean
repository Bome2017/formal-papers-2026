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

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Young.FrobeniusSymbol
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Core Definitions for Unrefinable Partitions into Distinct Parts

This module defines missing parts, minimal excludants, refinability, and unrefinability on
`Nat.Partition` for Section 2.1 of Lorenzo Campioni, *Unrefinable Partitions into Distinct Parts
and Numerical Semigroups* (`arXiv:2601.10227v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10227.distinctPartitionOfFinset`,
  `Papers.arxiv_2601_10227.distinctPartitionOfFinsetWithSum`: constructors for partitions into
  distinct parts on `Nat.Partition` from finite sets of positive integers.
- `Papers.arxiv_2601_10227.missingParts`, `Papers.arxiv_2601_10227.distinctMex`: missing parts
  `M_λ = {1, ..., λ_t} \ λ` and minimal excludant `mex(λ)` with `mex(λ) = 0` when `M_λ = ∅`,
  together with `distinctMex_eq_mex_of_nonempty`.
- `Papers.arxiv_2601_10227.IsRefinablePart`, `Papers.arxiv_2601_10227.IsRefinable`,
  `Papers.arxiv_2601_10227.IsUnrefinable`,
  `Papers.arxiv_2601_10227.unrefinablePartitions`: refinable and unrefinable partitions into
  distinct parts.
- `Papers.arxiv_2601_10227.isUnrefinable_of_card_missingParts_le_one`: partitions into distinct
  parts with at most one missing part are unrefinable.

## Source correspondence

Specification file: `main.tex` (`arXiv:2601.10227v1`).

- `main.tex:82-88` (Definition 1): `missingParts`, `distinctMex`,
  `distinctMex_eq_mex_of_nonempty`.
- `main.tex:90-92` (Definition 2): `IsRefinablePart`, `IsRefinable`, `IsUnrefinable`,
  `unrefinablePartitions`, `two_le_card_parts_of_isUnrefinable`.
- `main.tex:97-103`: `isUnrefinable_of_card_missingParts_le_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_10227

section DistinctPartitionConstructors

/-- Construct a partition of `∑ x ∈ S, x` into distinct parts from a finite set `S` of positive
natural numbers. -/
def distinctPartitionOfFinset (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) :
    (∑ x ∈ S, x).Partition where
  parts := S.val
  parts_pos hx := hpos _ hx
  parts_sum := by
    change S.val.sum = (S.val.map (fun x ↦ x)).sum
    rw [Multiset.map_id']

/-- Construct a partition of `N` into distinct parts from a finite set `S` of positive natural
numbers summing to `N`. -/
def distinctPartitionOfFinsetWithSum {N : ℕ} (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x)
    (hsum : ∑ x ∈ S, x = N) : N.Partition where
  parts := S.val
  parts_pos hx := hpos _ hx
  parts_sum := by
    have hid : (S.val.map (fun x ↦ x)).sum = S.val.sum := by rw [Multiset.map_id']
    exact hid.symm.trans hsum

@[simp]
theorem parts_distinctPartitionOfFinset (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) :
    (distinctPartitionOfFinset S hpos).parts = S.val := by
  rfl

@[simp]
theorem parts_distinctPartitionOfFinsetWithSum {N : ℕ} (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x)
    (hsum : ∑ x ∈ S, x = N) :
    (distinctPartitionOfFinsetWithSum S hpos hsum).parts = S.val := by
  rfl

theorem toFinset_parts_distinctPartitionOfFinset (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) :
    (distinctPartitionOfFinset S hpos).parts.toFinset = S := by
  rw [parts_distinctPartitionOfFinset]
  exact S.val_toFinset

theorem toFinset_parts_distinctPartitionOfFinsetWithSum {N : ℕ} (S : Finset ℕ)
    (hpos : ∀ x ∈ S, 0 < x) (hsum : ∑ x ∈ S, x = N) :
    (distinctPartitionOfFinsetWithSum S hpos hsum).parts.toFinset = S := by
  rw [parts_distinctPartitionOfFinsetWithSum]
  exact S.val_toFinset

theorem mem_parts_distinctPartitionOfFinset {S : Finset ℕ} {hpos : ∀ x ∈ S, 0 < x} {x : ℕ} :
    x ∈ (distinctPartitionOfFinset S hpos).parts ↔ x ∈ S := by
  rw [parts_distinctPartitionOfFinset]
  exact Finset.mem_def.symm

theorem mem_parts_distinctPartitionOfFinsetWithSum {N : ℕ} {S : Finset ℕ}
    {hpos : ∀ x ∈ S, 0 < x} {hsum : ∑ x ∈ S, x = N} {x : ℕ} :
    x ∈ (distinctPartitionOfFinsetWithSum S hpos hsum).parts ↔ x ∈ S := by
  rw [parts_distinctPartitionOfFinsetWithSum]
  exact Finset.mem_def.symm

theorem card_parts_distinctPartitionOfFinset (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) :
    (distinctPartitionOfFinset S hpos).parts.card = S.card := by
  rfl

theorem card_parts_distinctPartitionOfFinsetWithSum {N : ℕ} (S : Finset ℕ)
    (hpos : ∀ x ∈ S, 0 < x) (hsum : ∑ x ∈ S, x = N) :
    (distinctPartitionOfFinsetWithSum S hpos hsum).parts.card = S.card := by
  rfl

private lemma mem_distincts_iff_nodup {N : ℕ} {p : N.Partition} :
    p ∈ Nat.Partition.distincts N ↔ p.parts.Nodup := by
  simp [Nat.Partition.distincts, Multiset.nodup_iff_count_le_one]

/-- Every partition constructed from a `Finset ℕ` lies in `Nat.Partition.distincts`. -/
@[simp]
theorem distinctPartitionOfFinset_mem_distincts (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) :
    distinctPartitionOfFinset S hpos ∈ Nat.Partition.distincts (∑ x ∈ S, x) := by
  rw [mem_distincts_iff_nodup, parts_distinctPartitionOfFinset]
  exact S.nodup

/-- Every partition constructed via `distinctPartitionOfFinsetWithSum` lies in
`Nat.Partition.distincts N`. -/
@[simp]
theorem distinctPartitionOfFinsetWithSum_mem_distincts {N : ℕ} (S : Finset ℕ)
    (hpos : ∀ x ∈ S, 0 < x) (hsum : ∑ x ∈ S, x = N) :
    distinctPartitionOfFinsetWithSum S hpos hsum ∈ Nat.Partition.distincts N := by
  rw [mem_distincts_iff_nodup, parts_distinctPartitionOfFinsetWithSum]
  exact S.nodup

/-- Largest part of `distinctPartitionOfFinset S hpos`. -/
@[simp]
theorem largestPart_distinctPartitionOfFinset (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) :
    (distinctPartitionOfFinset S hpos).largestPart = S.max.getD 0 := by
  rw [Nat.Partition.largestPart_def, toFinset_parts_distinctPartitionOfFinset]

/-- Largest part of `distinctPartitionOfFinsetWithSum S hpos hsum`. -/
@[simp]
theorem largestPart_distinctPartitionOfFinsetWithSum {N : ℕ} (S : Finset ℕ)
    (hpos : ∀ x ∈ S, 0 < x) (hsum : ∑ x ∈ S, x = N) :
    (distinctPartitionOfFinsetWithSum S hpos hsum).largestPart = S.max.getD 0 := by
  rw [Nat.Partition.largestPart_def, toFinset_parts_distinctPartitionOfFinsetWithSum]

/-- For a partition `p` of `N` into distinct parts, the sum of `p.parts.toFinset` equals `N`. -/
theorem sum_toFinset_parts_of_mem_distincts {N : ℕ} {p : N.Partition}
    (hp : p ∈ Nat.Partition.distincts N) :
    ∑ x ∈ p.parts.toFinset, x = N := by
  have hnodup : p.parts.Nodup := mem_distincts_iff_nodup.mp hp
  change (p.parts.toFinset.val.map (fun x ↦ x)).sum = N
  rw [Multiset.map_id', Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup, p.parts_sum]

/-- Two partitions of `N` into distinct parts are equal if and only if they have the same
underlying `Finset` of parts. -/
theorem eq_of_toFinset_parts_eq {N : ℕ} {p q : N.Partition}
    (hp : p ∈ Nat.Partition.distincts N) (hq : q ∈ Nat.Partition.distincts N)
    (h : p.parts.toFinset = q.parts.toFinset) : p = q := by
  ext1
  have hp' := Multiset.dedup_eq_self.mpr (mem_distincts_iff_nodup.mp hp)
  have hq' := Multiset.dedup_eq_self.mpr (mem_distincts_iff_nodup.mp hq)
  have hval : p.parts.toFinset.val = q.parts.toFinset.val := congrArg Finset.val h
  rwa [Multiset.toFinset_val, Multiset.toFinset_val, hp', hq'] at hval

end DistinctPartitionConstructors

section MissingPartsAndMex

/-- The set `M_λ = {1, ..., λ_t} \ λ` of missing parts of a partition `p`. -/
noncomputable def missingParts {N : ℕ} (p : N.Partition) : Finset ℕ :=
  Finset.Icc 1 p.largestPart \ p.parts.toFinset

theorem missingParts_def {N : ℕ} (p : N.Partition) :
    missingParts p = Finset.Icc 1 p.largestPart \ p.parts.toFinset := by
  rfl

@[simp]
theorem mem_missingParts_iff {N : ℕ} {p : N.Partition} {x : ℕ} :
    x ∈ missingParts p ↔ (1 ≤ x ∧ x ≤ p.largestPart) ∧ x ∉ p.parts := by
  simp [missingParts_def]

/-- Every missing part is positive. -/
theorem pos_of_mem_missingParts {N : ℕ} {p : N.Partition} {x : ℕ} (hx : x ∈ missingParts p) :
    0 < x := by
  have h := (mem_missingParts_iff.mp hx).1.1
  omega

/-- Every missing part is strictly smaller than `p.largestPart`. -/
theorem lt_largestPart_of_mem_missingParts {N : ℕ} {p : N.Partition} {x : ℕ}
    (hx : x ∈ missingParts p) : x < p.largestPart := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨⟨h1, h2⟩, _⟩ := mem_missingParts_iff.mp hx
    rw [Nat.Partition.largestPart_zero] at h2
    omega
  · obtain ⟨⟨_, hle⟩, hnot⟩ := mem_missingParts_iff.mp hx
    have hmem : p.largestPart ∈ p.parts := Nat.Partition.largestPart_mem_parts hN p
    exact lt_of_le_of_ne hle (fun heq ↦ hnot (heq ▸ hmem))

/-- Disjointness of `missingParts p` and `p.parts.toFinset`. -/
theorem disjoint_missingParts_toFinset_parts {N : ℕ} (p : N.Partition) :
    Disjoint (missingParts p) p.parts.toFinset := by
  rw [missingParts_def]
  exact Finset.sdiff_disjoint

/-- Partition of `{1, ..., p.largestPart}` into `missingParts p` and `p.parts.toFinset`. -/
theorem missingParts_union_toFinset_parts {N : ℕ} (p : N.Partition) :
    missingParts p ∪ p.parts.toFinset = Finset.Icc 1 p.largestPart := by
  rw [missingParts_def, Finset.sdiff_union_of_subset]
  intro x hx
  rw [Multiset.mem_toFinset] at hx
  exact Finset.mem_Icc.mpr ⟨p.parts_pos hx, Nat.Partition.le_largestPart_of_mem hx⟩

/-- For a partition `p` into distinct parts,
`(missingParts p).card + p.parts.card = p.largestPart`. -/
theorem card_missingParts_add_card_parts {N : ℕ} {p : N.Partition}
    (hp : p ∈ Nat.Partition.distincts N) :
    (missingParts p).card + p.parts.card = p.largestPart := by
  have hunion := congrArg Finset.card (missingParts_union_toFinset_parts p)
  rw [Finset.card_union_of_disjoint (disjoint_missingParts_toFinset_parts p),
    Nat.card_Icc] at hunion
  have hcard : p.parts.toFinset.card = p.parts.card := by
    rw [← Nat.Partition.numDistinctParts_def,
      Nat.Partition.numDistinctParts_eq_card_parts_of_mem_distincts hp]
  omega

/-- For a partition `p` of `N` into distinct parts, the sum of its missing parts plus `N` equals
`∑ i ∈ Icc 1 p.largestPart, i`. -/
theorem sum_missingParts_add_weight {N : ℕ} {p : N.Partition}
    (hp : p ∈ Nat.Partition.distincts N) :
    (∑ x ∈ missingParts p, x) + N = ∑ x ∈ Finset.Icc 1 p.largestPart, x := by
  have hsum := sum_toFinset_parts_of_mem_distincts hp
  calc
    (∑ x ∈ missingParts p, x) + N
        = (∑ x ∈ missingParts p, x) + ∑ x ∈ p.parts.toFinset, x := by rw [hsum]
    _ = ∑ x ∈ missingParts p ∪ p.parts.toFinset, x :=
        (Finset.sum_union (disjoint_missingParts_toFinset_parts p)).symm
    _ = ∑ x ∈ Finset.Icc 1 p.largestPart, x := by rw [missingParts_union_toFinset_parts]

/-- Minimal excludant `mex(λ)` of a partition into distinct parts: the smallest missing part in
`missingParts p`, or `0` when `missingParts p = ∅`. -/
noncomputable def distinctMex {N : ℕ} (p : N.Partition) : ℕ :=
  if h : (missingParts p).Nonempty then (missingParts p).min' h else 0

theorem distinctMex_def {N : ℕ} (p : N.Partition) :
    distinctMex p = if h : (missingParts p).Nonempty then (missingParts p).min' h else 0 := by
  rfl

@[simp]
theorem distinctMex_eq_zero_iff {N : ℕ} {p : N.Partition} :
    distinctMex p = 0 ↔ missingParts p = ∅ := by
  rw [distinctMex_def]
  split_ifs with h
  · refine ⟨fun h0 ↦ ?_, fun hemp ↦ absurd (hemp ▸ h) Finset.not_nonempty_empty⟩
    have hpos := pos_of_mem_missingParts ((missingParts p).min'_mem h)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem distinctMex_pos_iff {N : ℕ} {p : N.Partition} :
    0 < distinctMex p ↔ (missingParts p).Nonempty := by
  rw [Nat.pos_iff_ne_zero, ne_eq, distinctMex_eq_zero_iff, Finset.nonempty_iff_ne_empty]

theorem distinctMex_mem_missingParts {N : ℕ} {p : N.Partition}
    (h : (missingParts p).Nonempty) : distinctMex p ∈ missingParts p := by
  rw [distinctMex_def]
  split_ifs
  exact (missingParts p).min'_mem h

theorem distinctMex_le_of_mem_missingParts {N : ℕ} {p : N.Partition} {x : ℕ}
    (hx : x ∈ missingParts p) : distinctMex p ≤ x := by
  have h : (missingParts p).Nonempty := ⟨x, hx⟩
  rw [distinctMex_def]
  split_ifs
  exact (missingParts p).min'_le x hx

/-- Every positive integer strictly smaller than `distinctMex p` belongs to `p.parts`. -/
theorem mem_parts_of_pos_of_lt_distinctMex {N : ℕ} {p : N.Partition} {x : ℕ}
    (hxpos : 0 < x) (hxlt : x < distinctMex p) : x ∈ p.parts := by
  have hne : (missingParts p).Nonempty := distinctMex_pos_iff.mp (by omega)
  have hmex_le : distinctMex p ≤ p.largestPart :=
    (mem_missingParts_iff.mp (distinctMex_mem_missingParts hne)).1.2
  by_contra hxnot
  have hxmem : x ∈ missingParts p := mem_missingParts_iff.mpr ⟨⟨by omega, by omega⟩, hxnot⟩
  exact absurd (distinctMex_le_of_mem_missingParts hxmem) (by omega)

/-- Characterization of `distinctMex p = m` for `0 < m`. -/
theorem distinctMex_eq_iff_of_pos {N m : ℕ} {p : N.Partition} (hm : 0 < m) :
    distinctMex p = m ↔ m ∈ missingParts p ∧ ∀ x ∈ missingParts p, m ≤ x := by
  constructor
  · intro heq
    have hne : (missingParts p).Nonempty := distinctMex_pos_iff.mp (heq ▸ hm)
    exact ⟨heq ▸ distinctMex_mem_missingParts hne,
      fun x hx ↦ heq ▸ distinctMex_le_of_mem_missingParts hx⟩
  · rintro ⟨hmem, hmin⟩
    exact le_antisymm (distinctMex_le_of_mem_missingParts hmem)
      (hmin _ (distinctMex_mem_missingParts ⟨m, hmem⟩))

/-- Whenever `missingParts p` is nonempty, `distinctMex p` agrees with the canonical minimal
excludant `Nat.Partition.mex p`. -/
theorem distinctMex_eq_mex_of_nonempty {N : ℕ} {p : N.Partition}
    (h : (missingParts p).Nonempty) : distinctMex p = p.mex := by
  symm
  rw [Nat.Partition.mex_eq_iff]
  have hmem := distinctMex_mem_missingParts h
  obtain ⟨⟨h1, _⟩, hnot⟩ := mem_missingParts_iff.mp hmem
  refine ⟨by omega, Multiset.count_eq_zero.mpr hnot, fun t htpos htlt ↦ ?_⟩
  exact Multiset.count_pos.mpr (mem_parts_of_pos_of_lt_distinctMex htpos htlt)

end MissingPartsAndMex

section Refinability

/-- A part `a` of `p` is refinable if `a ∈ p.parts` and `a` is the sum of at least two distinct
missing parts of `p`. -/
def IsRefinablePart {N : ℕ} (p : N.Partition) (a : ℕ) : Prop :=
  a ∈ p.parts ∧ ∃ T ⊆ missingParts p, 2 ≤ T.card ∧ ∑ x ∈ T, x = a

@[simp]
theorem isRefinablePart_iff {N : ℕ} {p : N.Partition} {a : ℕ} :
    IsRefinablePart p a ↔ a ∈ p.parts ∧ ∃ T ⊆ missingParts p, 2 ≤ T.card ∧ ∑ x ∈ T, x = a := by
  rfl

/-- A partition `p` is refinable if at least one of its parts is a sum of two or more distinct
missing parts of `p`. -/
def IsRefinable {N : ℕ} (p : N.Partition) : Prop :=
  ∃ a, IsRefinablePart p a

theorem isRefinable_def {N : ℕ} (p : N.Partition) :
    IsRefinable p = ∃ a, IsRefinablePart p a := by
  rfl

@[simp]
theorem isRefinable_iff {N : ℕ} {p : N.Partition} :
    IsRefinable p ↔ ∃ a ∈ p.parts, ∃ T ⊆ missingParts p, 2 ≤ T.card ∧ ∑ x ∈ T, x = a := by
  simp [isRefinable_def]

/-- A partition `p` of `N` is an unrefinable partition into distinct parts if `p` has distinct
parts and is not refinable. -/
def IsUnrefinable {N : ℕ} (p : N.Partition) : Prop :=
  p ∈ Nat.Partition.distincts N ∧ ¬ IsRefinable p

theorem isUnrefinable_def {N : ℕ} (p : N.Partition) :
    IsUnrefinable p = (p ∈ Nat.Partition.distincts N ∧ ¬ IsRefinable p) := by
  rfl

@[simp]
theorem isUnrefinable_iff {N : ℕ} {p : N.Partition} :
    IsUnrefinable p ↔ p ∈ Nat.Partition.distincts N ∧ ¬ IsRefinable p := by
  rfl

/-- Finite set `U_N` of all unrefinable partitions of `N` into distinct parts. -/
noncomputable def unrefinablePartitions (N : ℕ) : Finset N.Partition :=
  have := Classical.decPred (IsRefinable (N := N))
  (Nat.Partition.distincts N).filter (fun p ↦ ¬ IsRefinable p)

@[simp]
theorem mem_unrefinablePartitions_iff {N : ℕ} {p : N.Partition} :
    p ∈ unrefinablePartitions N ↔ IsUnrefinable p := by
  classical
  simp [unrefinablePartitions]

/-- Every partition into distinct parts with at most one missing part is unrefinable. -/
theorem isUnrefinable_of_card_missingParts_le_one {N : ℕ} {p : N.Partition}
    (hp : p ∈ Nat.Partition.distincts N) (hm : (missingParts p).card ≤ 1) :
    IsUnrefinable p := by
  rw [isUnrefinable_iff]
  refine ⟨hp, ?_⟩
  rw [isRefinable_iff]
  rintro ⟨a, _, T, hTsub, hTcard, _⟩
  have hle := Finset.card_le_card hTsub
  omega

/-- Every unrefinable partition of `N > 2` has at least two parts. -/
theorem two_le_card_parts_of_isUnrefinable {N : ℕ} (hN : 2 < N) {p : N.Partition}
    (hp : IsUnrefinable p) : 2 ≤ p.parts.card := by
  by_contra hlt
  have hne : p.parts ≠ 0 := by
    intro h0
    have hsum := p.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega
  obtain ⟨x, hx⟩ : ∃ x, p.parts = {x} :=
    Multiset.card_eq_one.mp (by have := Multiset.card_pos.mpr hne; omega)
  have hxN : x = N := by
    have hsum := p.parts_sum
    rw [hx, Multiset.sum_singleton] at hsum
    exact hsum
  subst hxN
  have hlp : p.largestPart = x := by
    rw [Nat.Partition.largestPart_eq_iff (by omega)]
    simp [hx]
  have h1 : 1 ∈ missingParts p := by
    rw [mem_missingParts_iff, hlp, hx]
    simp; omega
  have hx1 : x - 1 ∈ missingParts p := by
    rw [mem_missingParts_iff, hlp, hx]
    simp; omega
  have hne1 : (1 : ℕ) ≠ x - 1 := by omega
  apply (isUnrefinable_iff.mp hp).2
  rw [isRefinable_iff]
  refine ⟨x, by simp [hx], {1, x - 1}, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact h1
    · rw [Finset.mem_singleton.mp hy']
      exact hx1
  · rw [Finset.card_pair hne1]
  · rw [Finset.sum_pair hne1]
    omega

/-- No partition of `N ≤ 2` into distinct parts has two or more parts. -/
theorem not_exists_distinct_two_le_card_parts_of_le_two {N : ℕ} (hN : N ≤ 2) :
    ¬ ∃ p ∈ Nat.Partition.distincts N, 2 ≤ p.parts.card := by
  rintro ⟨p, hp, hcard⟩
  have hcard' : 1 < p.parts.toFinset.card := by
    have heq : p.parts.toFinset.card = p.parts.card := by
      rw [← Nat.Partition.numDistinctParts_def,
        Nat.Partition.numDistinctParts_eq_card_parts_of_mem_distincts hp]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard'
  have hapos : 1 ≤ a := p.parts_pos (Multiset.mem_toFinset.mp ha)
  have hbpos : 1 ≤ b := p.parts_pos (Multiset.mem_toFinset.mp hb)
  have hpair : ∑ x ∈ ({a, b} : Finset ℕ), x = a + b := Finset.sum_pair hab
  have hsum_ge : a + b ≤ ∑ x ∈ p.parts.toFinset, x := by
    rw [← hpair]
    exact Finset.sum_le_sum_of_subset (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha
      · exact (Finset.mem_singleton.mp hx') ▸ hb)
  rw [sum_toFinset_parts_of_mem_distincts hp] at hsum_ge
  omega

end Refinability

end Papers.arxiv_2601_10227
