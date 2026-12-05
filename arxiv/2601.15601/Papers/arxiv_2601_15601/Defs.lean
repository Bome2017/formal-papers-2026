module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amita Malik, Rishabh Sarma, "Overpartitions
   with repeated smallest non-overlined part", arXiv:2601.15601 (v2),
   https://arxiv.org/abs/2601.15601. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

import Mathlib.Tactic.Ring

/-!
# Definitions for Overpartitions with Repeated Smallest Non-Overlined Part

This module defines all combinatorial overpartition classes, signed counting functions,
Andrews--Bachraoui partition classes, recursive rational coefficient functions, and their
closed-form rational expressions for Malik and Sarma's paper
*"Overpartitions with repeated smallest non-overlined part"* (`arXiv:2601.15601v2`).

All overpartition classes are built directly on the canonical carrier `Nat.Partition n × Finset ℕ`
and `Nat.Partition.overpartitions` from `PaperLib.Combinatorics.Overpartition.Basic`.

## Main declarations

- Overpartition non-overlined multiset & smallest-part classes (`Section 1`):
  `nonOverlinedParts`, `IsSptOverpartition`, `sptOverpartitions`, `sptOverpartitionCount`,
  `sptEvenSet`, `sptOddSet`, `sptEvenCount`, `sptOddCount`, `sptDiffCount`,
  `IsSptOddOverpartition`, `sptOddOverpartitions`, `sptOddOverpartitionCount`,
  `sptOddEvenSet`, `sptOddOddSet`, `sptOddEvenCount`, `sptOddOddCount`, `sptOddDiffCount`.
- Andrews--Bachraoui distinct-remaining-parts partition class (`Section 1`, Theorems 1.1--1.3):
  `IsSptDistinct`, `sptDistincts`, `sptDistinctCount`, `abPoly`, `abPolyOddClosed`,
  `abPolyEvenClosed`.
- Section 4 overpartition subclasses:
  `evenOverpartitions`, `evenOverpartitionCount`, `noNonOverlinedOneOverpartitions`,
  `noNonOverlinedOneOverpartitionCount`, `noNonOverlinedOneTwoOverpartitions`,
  `noNonOverlinedOneTwoOverpartitionCount`, `oddNoNonOverlinedOneOverpartitions`,
  `oddNoNonOverlinedOneCount`, `oddNoNonOverlinedOneEvenSet`, `oddNoNonOverlinedOneOddSet`,
  `oddNoNonOverlinedOneDiffCount`.
- Recursive and closed-form rational coefficient functions (`Section 2`):
  `pBar`, `pBarClosed`, `vBar`, `vBarClosed`, `wBar`, `wBarClosed`, `tBar`, `tBarClosed`.
-/

public section

namespace Papers.arxiv_2601_15601

/-! ### Non-Overlined Parts and Smallest Non-Overlined Part Overpartition Classes -/

/-- The multiset of non-overlined parts of an overpartition `(p, S)` of `n`, obtained by removing
one copy of each overlined part size `a ∈ S` from `p.parts`. -/
def nonOverlinedParts {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Multiset ℕ :=
  x.1.parts - x.2.val

theorem nonOverlinedParts_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    nonOverlinedParts x = x.1.parts - x.2.val := by
  unfold nonOverlinedParts; rfl

/-- Predicate characterizing `\overline{\mathrm{Spt}}k(n)`: `(p, S)` is an overpartition of `n`
whose smallest non-overlined part `s` appears `k` times and every overlined part is strictly
greater than `s`. Note that since every overlined part is strictly larger than `s`, `s ∉ S` and
`s` is in fact the unique smallest part of `p`, appearing with multiplicity `k`. -/
def IsSptOverpartition (k : ℕ) {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Prop :=
  Nat.Partition.IsOverpartition x.1 x.2 ∧
    ∃ s : ℕ, s ∈ nonOverlinedParts x ∧
      (∀ a ∈ nonOverlinedParts x, s ≤ a) ∧
      (nonOverlinedParts x).count s = k ∧
      ∀ b ∈ x.2, s < b

theorem isSptOverpartition_def (k : ℕ) {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    IsSptOverpartition k x ↔
      Nat.Partition.IsOverpartition x.1 x.2 ∧
        ∃ s : ℕ, s ∈ nonOverlinedParts x ∧
          (∀ a ∈ nonOverlinedParts x, s ≤ a) ∧
          (nonOverlinedParts x).count s = k ∧
          ∀ b ∈ x.2, s < b := Iff.rfl

/-- Equivalent explicit characterization of `IsSptOverpartition k (p, S)` directly on `p.parts`
and `S`: `S ⊆ p.parts.toFinset`, and there exists `s` (which is the smallest part of `p`) with
`s ∈ p.parts`, `∀ a ∈ p.parts, s ≤ a`, `p.parts.count s = k`, and `∀ b ∈ S, s < b`. -/
theorem isSptOverpartition_iff_exists_min {k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    IsSptOverpartition k x ↔
      Nat.Partition.IsOverpartition x.1 x.2 ∧
        ∃ s : ℕ, s ∈ x.1.parts ∧ (∀ a ∈ x.1.parts, s ≤ a) ∧
          x.1.parts.count s = k ∧ ∀ b ∈ x.2, s < b := by
  constructor
  · rintro ⟨hov, s, hs_mem, hs_min, hs_cnt, hs_ov⟩
    have hs_not_ov : s ∉ x.2 := fun h ↦ lt_irrefl s (hs_ov s h)
    have hcount_s : (nonOverlinedParts x).count s = x.1.parts.count s := by
      rw [nonOverlinedParts_def, Multiset.count_sub,
        Multiset.count_eq_zero_of_notMem (show s ∉ x.2.val from hs_not_ov), Nat.sub_zero]
    refine ⟨hov, s, Multiset.mem_of_le (Multiset.sub_le_self _ _) hs_mem, ?_,
      hcount_s ▸ hs_cnt, hs_ov⟩
    intro a ha
    by_cases ha_ov : a ∈ x.2
    · exact (hs_ov a ha_ov).le
    · refine hs_min a ?_
      rw [nonOverlinedParts_def, ← Multiset.count_pos, Multiset.count_sub,
        Multiset.count_eq_zero_of_notMem (show a ∉ x.2.val from ha_ov), Nat.sub_zero]
      exact Multiset.count_pos.mpr ha
  · rintro ⟨hov, s, hs_mem, hs_min, hs_cnt, hs_ov⟩
    have hs_not_ov : s ∉ x.2 := fun h ↦ lt_irrefl s (hs_ov s h)
    have hcount_s : (nonOverlinedParts x).count s = x.1.parts.count s := by
      rw [nonOverlinedParts_def, Multiset.count_sub,
        Multiset.count_eq_zero_of_notMem (show s ∉ x.2.val from hs_not_ov), Nat.sub_zero]
    refine ⟨hov, s, ?_, ?_, hcount_s.trans hs_cnt, hs_ov⟩
    · rw [← Multiset.count_pos, hcount_s]
      exact Multiset.count_pos.mpr hs_mem
    · intro a ha
      exact hs_min a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)

/-- Decidability of `IsSptOverpartition k x`. -/
noncomputable instance instDecidableIsSptOverpartition (k : ℕ) {n : ℕ}
    (x : Nat.Partition n × Finset ℕ) : Decidable (IsSptOverpartition k x) :=
  Classical.propDecidable _

/-- The finite set `\overline{\mathrm{Spt}}k(n)` of overpartitions of `n` whose smallest
non-overlined part `s(\pi)` appears `k` times and every overlined part is strictly greater than
`s(\pi)`. -/
noncomputable def sptOverpartitions (k n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter (IsSptOverpartition k)

theorem sptOverpartitions_def (k n : ℕ) :
    sptOverpartitions k n = (Nat.Partition.overpartitions n).filter (IsSptOverpartition k) := by
  unfold sptOverpartitions; rfl

@[simp, grind =]
theorem mem_sptOverpartitions {k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ sptOverpartitions k n ↔ IsSptOverpartition k x := by
  rw [sptOverpartitions_def, Finset.mem_filter, Nat.Partition.mem_overpartitions]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The counting function `\overline{\mathrm{spt}}k(n) = |\overline{\mathrm{Spt}}k(n)|`. -/
noncomputable def sptOverpartitionCount (k n : ℕ) : ℕ :=
  (sptOverpartitions k n).card

theorem sptOverpartitionCount_def (k n : ℕ) :
    sptOverpartitionCount k n = (sptOverpartitions k n).card := by
  unfold sptOverpartitionCount; rfl

/-- When `n = 0`, `\overline{\mathrm{Spt}}k(0)` is empty because the empty overpartition has no
non-overlined part. -/
@[simp]
theorem sptOverpartitions_zero (k : ℕ) : sptOverpartitions k 0 = ∅ := by
  ext ⟨p, S⟩
  simp only [mem_sptOverpartitions, Finset.notMem_empty, iff_false]
  rintro ⟨_, s, hs, _, _, _⟩
  have hmem : s ∈ p.parts := Multiset.mem_of_le (Multiset.sub_le_self _ _) hs
  have hpos := p.parts_pos hmem
  have hle : s ≤ p.parts.sum := Multiset.le_sum_of_mem hmem
  rw [p.parts_sum] at hle
  omega

@[simp]
theorem sptOverpartitionCount_zero (k : ℕ) : sptOverpartitionCount k 0 = 0 := by
  rw [sptOverpartitionCount_def, sptOverpartitions_zero, Finset.card_empty]

/-- For an overpartition `x` in `\overline{\mathrm{Spt}}k(n)`, the number of parts of `x.1`
strictly greater than its smallest non-overlined part `s(x)` equals `x.1.parts.card - k`. -/
theorem count_gt_smallest_eq_card_sub {k n : ℕ} {x : Nat.Partition n × Finset ℕ}
    {s : ℕ} (hs_min : ∀ a ∈ x.1.parts, s ≤ a) (hs_cnt : x.1.parts.count s = k) :
    (x.1.parts.filter (s < ·)).card = x.1.parts.card - k := by
  have hpart : (x.1.parts.filter (s < ·)).card + (x.1.parts.filter (fun a ↦ ¬ s < a)).card =
      x.1.parts.card := by
    rw [← Multiset.card_add, Multiset.filter_add_not]
  have hfilt : x.1.parts.filter (fun a ↦ ¬ s < a) = x.1.parts.filter (fun a ↦ s = a) := by
    refine Multiset.filter_congr fun a ha ↦ ?_
    have hle := hs_min a ha
    omega
  rw [hfilt, ← Multiset.count_eq_card_filter_eq, hs_cnt] at hpart
  omega

/-- Predicate that `x` has an even number of parts strictly greater than its smallest
non-overlined part. -/
def HasEvenGreaterParts {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Prop :=
  ∃ s : ℕ, s ∈ nonOverlinedParts x ∧ (∀ a ∈ nonOverlinedParts x, s ≤ a) ∧
    Even (x.1.parts.filter (s < ·)).card

theorem hasEvenGreaterParts_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    HasEvenGreaterParts x ↔
      ∃ s : ℕ, s ∈ nonOverlinedParts x ∧ (∀ a ∈ nonOverlinedParts x, s ≤ a) ∧
        Even (x.1.parts.filter (s < ·)).card := Iff.rfl

noncomputable instance instDecidableHasEvenGreaterParts {n : ℕ}
    (x : Nat.Partition n × Finset ℕ) : Decidable (HasEvenGreaterParts x) :=
  Classical.propDecidable _

/-- Predicate that `x` has an odd number of parts strictly greater than its smallest
non-overlined part. -/
def HasOddGreaterParts {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Prop :=
  ∃ s : ℕ, s ∈ nonOverlinedParts x ∧ (∀ a ∈ nonOverlinedParts x, s ≤ a) ∧
    Odd (x.1.parts.filter (s < ·)).card

theorem hasOddGreaterParts_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    HasOddGreaterParts x ↔
      ∃ s : ℕ, s ∈ nonOverlinedParts x ∧ (∀ a ∈ nonOverlinedParts x, s ≤ a) ∧
        Odd (x.1.parts.filter (s < ·)).card := Iff.rfl

noncomputable instance instDecidableHasOddGreaterParts {n : ℕ}
    (x : Nat.Partition n × Finset ℕ) : Decidable (HasOddGreaterParts x) :=
  Classical.propDecidable _

/-- The subset of `\overline{\mathrm{Spt}}k(n)` where the number of parts strictly greater than
`s(\pi)` is even (counted by `a_e(k, n)`). -/
noncomputable def sptEvenSet (k n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (sptOverpartitions k n).filter HasEvenGreaterParts

theorem sptEvenSet_def (k n : ℕ) :
    sptEvenSet k n = (sptOverpartitions k n).filter HasEvenGreaterParts := by
  unfold sptEvenSet; rfl

@[simp, grind =]
theorem mem_sptEvenSet {k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ sptEvenSet k n ↔ IsSptOverpartition k x ∧ HasEvenGreaterParts x := by
  rw [sptEvenSet_def, Finset.mem_filter, mem_sptOverpartitions]

/-- The subset of `\overline{\mathrm{Spt}}k(n)` where the number of parts strictly greater than
`s(\pi)` is odd (counted by `a_o(k, n)`). -/
noncomputable def sptOddSet (k n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (sptOverpartitions k n).filter HasOddGreaterParts

theorem sptOddSet_def (k n : ℕ) :
    sptOddSet k n = (sptOverpartitions k n).filter HasOddGreaterParts := by
  unfold sptOddSet; rfl

@[simp, grind =]
theorem mem_sptOddSet {k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ sptOddSet k n ↔ IsSptOverpartition k x ∧ HasOddGreaterParts x := by
  rw [sptOddSet_def, Finset.mem_filter, mem_sptOverpartitions]

/-- The count `a_e(k, n)` of overpartitions in `\overline{\mathrm{Spt}}k(n)` with an even number
of parts greater than `s(\pi)`. -/
noncomputable def sptEvenCount (k n : ℕ) : ℕ := (sptEvenSet k n).card

theorem sptEvenCount_def (k n : ℕ) : sptEvenCount k n = (sptEvenSet k n).card := by
  unfold sptEvenCount; rfl

/-- The count `a_o(k, n)` of overpartitions in `\overline{\mathrm{Spt}}k(n)` with an odd number
of parts greater than `s(\pi)`. -/
noncomputable def sptOddCount (k n : ℕ) : ℕ := (sptOddSet k n).card

theorem sptOddCount_def (k n : ℕ) : sptOddCount k n = (sptOddSet k n).card := by
  unfold sptOddCount; rfl

/-- The signed difference `\overline{\mathrm{spt}}k'(n) = a_e(k, n) - a_o(k, n)`. -/
noncomputable def sptDiffCount (k n : ℕ) : ℤ :=
  (sptEvenCount k n : ℤ) - (sptOddCount k n : ℤ)

theorem sptDiffCount_def (k n : ℕ) :
    sptDiffCount k n = (sptEvenCount k n : ℤ) - (sptOddCount k n : ℤ) := by
  unfold sptDiffCount; rfl

@[simp]
theorem sptEvenCount_zero (k : ℕ) : sptEvenCount k 0 = 0 := by
  rw [sptEvenCount_def, sptEvenSet_def, sptOverpartitions_zero, Finset.filter_empty,
    Finset.card_empty]

@[simp]
theorem sptOddCount_zero (k : ℕ) : sptOddCount k 0 = 0 := by
  rw [sptOddCount_def, sptOddSet_def, sptOverpartitions_zero, Finset.filter_empty,
    Finset.card_empty]

@[simp]
theorem sptDiffCount_zero (k : ℕ) : sptDiffCount k 0 = 0 := by
  simp [sptDiffCount_def]

/-! ### Parity-Incongruent Smallest Non-Overlined Part Overpartition Classes -/

/-- Predicate characterizing `\overline{\mathrm{Spt}}k_o(n)`: `(p, S)` lies in
`\overline{\mathrm{Spt}}k(n)` and all parts other than `s(\pi)` are incongruent modulo `2` with
`s(\pi)`. -/
def IsSptOddOverpartition (k : ℕ) {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Prop :=
  Nat.Partition.IsOverpartition x.1 x.2 ∧
    ∃ s : ℕ, s ∈ nonOverlinedParts x ∧
      (∀ a ∈ nonOverlinedParts x, s ≤ a) ∧
      (nonOverlinedParts x).count s = k ∧
      (∀ b ∈ x.2, s < b) ∧
      ∀ a ∈ x.1.parts, a ≠ s → a % 2 ≠ s % 2

theorem isSptOddOverpartition_def (k : ℕ) {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    IsSptOddOverpartition k x ↔
      Nat.Partition.IsOverpartition x.1 x.2 ∧
        ∃ s : ℕ, s ∈ nonOverlinedParts x ∧
          (∀ a ∈ nonOverlinedParts x, s ≤ a) ∧
          (nonOverlinedParts x).count s = k ∧
          (∀ b ∈ x.2, s < b) ∧
          ∀ a ∈ x.1.parts, a ≠ s → a % 2 ≠ s % 2 := Iff.rfl

/-- Equivalent explicit characterization of `IsSptOddOverpartition k (p, S)` directly on `p.parts`
and `S`. -/
theorem isSptOddOverpartition_iff_exists_min {k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    IsSptOddOverpartition k x ↔
      Nat.Partition.IsOverpartition x.1 x.2 ∧
        ∃ s : ℕ, s ∈ x.1.parts ∧ (∀ a ∈ x.1.parts, s ≤ a) ∧
          x.1.parts.count s = k ∧ (∀ b ∈ x.2, s < b) ∧
          ∀ a ∈ x.1.parts, a ≠ s → a % 2 ≠ s % 2 := by
  constructor
  · rintro ⟨hov, s, hs_mem, hs_min, hs_cnt, hs_ov, hs_par⟩
    have hbase : IsSptOverpartition k x := ⟨hov, s, hs_mem, hs_min, hs_cnt, hs_ov⟩
    obtain ⟨_, s', hs'_mem, hs'_min, hs'_cnt, hs'_ov⟩ := isSptOverpartition_iff_exists_min.mp hbase
    have hs_eq : s = s' := le_antisymm
      (by
        by_cases h : s' ∈ x.2
        · exact (hs_ov s' h).le
        · refine hs_min s' ?_
          rw [nonOverlinedParts_def, ← Multiset.count_pos, Multiset.count_sub,
            Multiset.count_eq_zero_of_notMem (show s' ∉ x.2.val from h), Nat.sub_zero]
          exact Multiset.count_pos.mpr hs'_mem)
      (hs'_min s (Multiset.mem_of_le (Multiset.sub_le_self _ _) hs_mem))
    subst hs_eq
    exact ⟨hov, s, hs'_mem, hs'_min, hs'_cnt, hs'_ov, hs_par⟩
  · rintro ⟨hov, s, hs_mem, hs_min, hs_cnt, hs_ov, hs_par⟩
    have hbase : IsSptOverpartition k x :=
      isSptOverpartition_iff_exists_min.mpr ⟨hov, s, hs_mem, hs_min, hs_cnt, hs_ov⟩
    obtain ⟨_, s', hs'_mem, hs'_min, hs'_cnt, hs'_ov⟩ := hbase
    have hs_eq : s = s' := le_antisymm
      (hs_min s' (Multiset.mem_of_le (Multiset.sub_le_self _ _) hs'_mem))
      (by
        have hs_not_ov : s ∉ x.2 := fun h ↦ lt_irrefl s (hs_ov s h)
        refine hs'_min s ?_
        rw [nonOverlinedParts_def, ← Multiset.count_pos, Multiset.count_sub,
          Multiset.count_eq_zero_of_notMem (show s ∉ x.2.val from hs_not_ov), Nat.sub_zero]
        exact Multiset.count_pos.mpr hs_mem)
    subst hs_eq
    exact ⟨hov, s, hs'_mem, hs'_min, hs'_cnt, hs'_ov, hs_par⟩

/-- Decidability of `IsSptOddOverpartition k x`. -/
noncomputable instance instDecidableIsSptOddOverpartition (k : ℕ) {n : ℕ}
    (x : Nat.Partition n × Finset ℕ) : Decidable (IsSptOddOverpartition k x) :=
  Classical.propDecidable _

/-- The finite set `\overline{\mathrm{Spt}}k_o(n)` of overpartitions of `n` whose smallest
non-overlined part `s(\pi)` appears `k` times, every overlined part is greater than `s(\pi)`,
and every part other than `s(\pi)` is incongruent modulo `2` with `s(\pi)`. -/
noncomputable def sptOddOverpartitions (k n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter (IsSptOddOverpartition k)

theorem sptOddOverpartitions_def (k n : ℕ) :
    sptOddOverpartitions k n =
      (Nat.Partition.overpartitions n).filter (IsSptOddOverpartition k) := by
  unfold sptOddOverpartitions; rfl

@[simp, grind =]
theorem mem_sptOddOverpartitions {k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ sptOddOverpartitions k n ↔ IsSptOddOverpartition k x := by
  rw [sptOddOverpartitions_def, Finset.mem_filter, Nat.Partition.mem_overpartitions]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The counting function `\overline{\mathrm{spt}}k_o(n) = |\overline{\mathrm{Spt}}k_o(n)|`. -/
noncomputable def sptOddOverpartitionCount (k n : ℕ) : ℕ :=
  (sptOddOverpartitions k n).card

theorem sptOddOverpartitionCount_def (k n : ℕ) :
    sptOddOverpartitionCount k n = (sptOddOverpartitions k n).card := by
  unfold sptOddOverpartitionCount; rfl

@[simp]
theorem sptOddOverpartitions_zero (k : ℕ) : sptOddOverpartitions k 0 = ∅ := by
  ext ⟨p, S⟩
  simp only [mem_sptOddOverpartitions, Finset.notMem_empty, iff_false]
  rintro ⟨_, s, hs, _, _, _, _⟩
  have hmem : s ∈ p.parts := Multiset.mem_of_le (Multiset.sub_le_self _ _) hs
  have hpos := p.parts_pos hmem
  have hle : s ≤ p.parts.sum := Multiset.le_sum_of_mem hmem
  rw [p.parts_sum] at hle
  omega

@[simp]
theorem sptOddOverpartitionCount_zero (k : ℕ) : sptOddOverpartitionCount k 0 = 0 := by
  rw [sptOddOverpartitionCount_def, sptOddOverpartitions_zero, Finset.card_empty]

/-- The set `B_e(k, n)` of overpartitions in `\overline{\mathrm{Spt}}k_o(n)` where the number of
parts strictly greater than `s(\pi)` is even. -/
noncomputable def sptOddEvenSet (k n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (sptOddOverpartitions k n).filter HasEvenGreaterParts

theorem sptOddEvenSet_def (k n : ℕ) :
    sptOddEvenSet k n = (sptOddOverpartitions k n).filter HasEvenGreaterParts := by
  unfold sptOddEvenSet; rfl

@[simp, grind =]
theorem mem_sptOddEvenSet {k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ sptOddEvenSet k n ↔ IsSptOddOverpartition k x ∧ HasEvenGreaterParts x := by
  rw [sptOddEvenSet_def, Finset.mem_filter, mem_sptOddOverpartitions]

/-- The set `B_o(k, n)` of overpartitions in `\overline{\mathrm{Spt}}k_o(n)` where the number of
parts strictly greater than `s(\pi)` is odd. -/
noncomputable def sptOddOddSet (k n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (sptOddOverpartitions k n).filter HasOddGreaterParts

theorem sptOddOddSet_def (k n : ℕ) :
    sptOddOddSet k n = (sptOddOverpartitions k n).filter HasOddGreaterParts := by
  unfold sptOddOddSet; rfl

@[simp, grind =]
theorem mem_sptOddOddSet {k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ sptOddOddSet k n ↔ IsSptOddOverpartition k x ∧ HasOddGreaterParts x := by
  rw [sptOddOddSet_def, Finset.mem_filter, mem_sptOddOverpartitions]

/-- The cardinality `b_e(k, n) = |B_e(k, n)|`. -/
noncomputable def sptOddEvenCount (k n : ℕ) : ℕ := (sptOddEvenSet k n).card

theorem sptOddEvenCount_def (k n : ℕ) : sptOddEvenCount k n = (sptOddEvenSet k n).card := by
  unfold sptOddEvenCount; rfl

/-- The cardinality `b_o(k, n) = |B_o(k, n)|`. -/
noncomputable def sptOddOddCount (k n : ℕ) : ℕ := (sptOddOddSet k n).card

theorem sptOddOddCount_def (k n : ℕ) : sptOddOddCount k n = (sptOddOddSet k n).card := by
  unfold sptOddOddCount; rfl

/-- The signed difference `\overline{\mathrm{spt}}k_o'(n) = b_e(k, n) - b_o(k, n)`
(Equation `(1.1)` / ). -/
noncomputable def sptOddDiffCount (k n : ℕ) : ℤ :=
  (sptOddEvenCount k n : ℤ) - (sptOddOddCount k n : ℤ)

theorem sptOddDiffCount_def (k n : ℕ) :
    sptOddDiffCount k n = (sptOddEvenCount k n : ℤ) - (sptOddOddCount k n : ℤ) := by
  unfold sptOddDiffCount; rfl

@[simp]
theorem sptOddEvenCount_zero (k : ℕ) : sptOddEvenCount k 0 = 0 := by
  rw [sptOddEvenCount_def, sptOddEvenSet_def, sptOddOverpartitions_zero, Finset.filter_empty,
    Finset.card_empty]

@[simp]
theorem sptOddOddCount_zero (k : ℕ) : sptOddOddCount k 0 = 0 := by
  rw [sptOddOddCount_def, sptOddOddSet_def, sptOddOverpartitions_zero, Finset.filter_empty,
    Finset.card_empty]

@[simp]
theorem sptOddDiffCount_zero (k : ℕ) : sptOddDiffCount k 0 = 0 := by
  simp [sptOddDiffCount_def]

/-! ### Andrews--Bachraoui Partition Class (Section 1, Theorems 1.1--1.3) -/

/-- Predicate characterizing integer partitions of `n` whose smallest part is repeated exactly `k`
times and all remaining parts are distinct (Andrews--Bachraoui, 2025). -/
def IsSptDistinct (k : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∃ s : ℕ, s ∈ p.parts ∧ (∀ a ∈ p.parts, s ≤ a) ∧
    p.parts.count s = k ∧ ∀ a ∈ p.parts, s < a → p.parts.count a = 1

theorem isSptDistinct_def (k : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsSptDistinct k p ↔
      ∃ s : ℕ, s ∈ p.parts ∧ (∀ a ∈ p.parts, s ≤ a) ∧
        p.parts.count s = k ∧ ∀ a ∈ p.parts, s < a → p.parts.count a = 1 := Iff.rfl

/-- Decidability of `IsSptDistinct k p`. -/
noncomputable instance instDecidableIsSptDistinct (k : ℕ) {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsSptDistinct k p) :=
  Classical.propDecidable _

/-- The finite set of partitions of `n` whose smallest part appears `k` times and all remaining
parts are distinct. -/
noncomputable def sptDistincts (k n : ℕ) : Finset (Nat.Partition n) :=
  (Finset.univ : Finset (Nat.Partition n)).filter (IsSptDistinct k)

theorem sptDistincts_def (k n : ℕ) :
    sptDistincts k n = (Finset.univ : Finset (Nat.Partition n)).filter (IsSptDistinct k) := by
  unfold sptDistincts; rfl

@[simp, grind =]
theorem mem_sptDistincts {k n : ℕ} {p : Nat.Partition n} :
    p ∈ sptDistincts k n ↔ IsSptDistinct k p := by
  simp [sptDistincts_def]

/-- The Andrews--Bachraoui counting function `\mathrm{spt}k_d(n)`. -/
noncomputable def sptDistinctCount (k n : ℕ) : ℕ :=
  (sptDistincts k n).card

theorem sptDistinctCount_def (k n : ℕ) : sptDistinctCount k n = (sptDistincts k n).card := by
  unfold sptDistinctCount; rfl

@[simp]
theorem sptDistincts_zero (k : ℕ) : sptDistincts k 0 = ∅ := by
  ext p
  simp only [mem_sptDistincts, Finset.notMem_empty, iff_false]
  rintro ⟨s, hs, _, _, _⟩
  have hpos := p.parts_pos hs
  have hle : s ≤ p.parts.sum := Multiset.le_sum_of_mem hs
  rw [p.parts_sum] at hle
  omega

@[simp]
theorem sptDistinctCount_zero (k : ℕ) : sptDistinctCount k 0 = 0 := by
  rw [sptDistinctCount_def, sptDistincts_zero, Finset.card_empty]

/-! ### Section 4 Overpartition Subclasses -/

/-- Overpartitions of `n` into even parts (counted by `\overline{p}_e(n)`). -/
def evenOverpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter fun x ↦ ∀ a ∈ x.1.parts, Even a

theorem evenOverpartitions_def (n : ℕ) :
    evenOverpartitions n =
      (Nat.Partition.overpartitions n).filter fun x ↦ ∀ a ∈ x.1.parts, Even a := by
  unfold evenOverpartitions; rfl

@[simp, grind =]
theorem mem_evenOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ evenOverpartitions n ↔
      Nat.Partition.IsOverpartition x.1 x.2 ∧ ∀ a ∈ x.1.parts, Even a := by
  simp [evenOverpartitions_def]

/-- The count `\overline{p}_e(n)` of overpartitions of `n` into even parts. -/
def evenOverpartitionCount (n : ℕ) : ℕ := (evenOverpartitions n).card

theorem evenOverpartitionCount_def (n : ℕ) :
    evenOverpartitionCount n = (evenOverpartitions n).card := by
  unfold evenOverpartitionCount; rfl

/-- Overpartitions of `n` with no non-overlined `1`'s (Corollary 4.1). -/
def noNonOverlinedOneOverpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter fun x ↦ 1 ∉ nonOverlinedParts x

theorem noNonOverlinedOneOverpartitions_def (n : ℕ) :
    noNonOverlinedOneOverpartitions n =
      (Nat.Partition.overpartitions n).filter fun x ↦ 1 ∉ nonOverlinedParts x := by
  unfold noNonOverlinedOneOverpartitions; rfl

@[simp, grind =]
theorem mem_noNonOverlinedOneOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ noNonOverlinedOneOverpartitions n ↔
      Nat.Partition.IsOverpartition x.1 x.2 ∧ 1 ∉ nonOverlinedParts x := by
  simp [noNonOverlinedOneOverpartitions_def]

/-- The number of overpartitions of `n` with no non-overlined `1`'s (`\overline{p}_u(n)`). -/
def noNonOverlinedOneOverpartitionCount (n : ℕ) : ℕ :=
  (noNonOverlinedOneOverpartitions n).card

theorem noNonOverlinedOneOverpartitionCount_def (n : ℕ) :
    noNonOverlinedOneOverpartitionCount n = (noNonOverlinedOneOverpartitions n).card := by
  unfold noNonOverlinedOneOverpartitionCount; rfl

/-- Overpartitions of `n` with no non-overlined `1`'s and `2`'s (Corollary 4.2). -/
def noNonOverlinedOneTwoOverpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter fun x ↦
    1 ∉ nonOverlinedParts x ∧ 2 ∉ nonOverlinedParts x

theorem noNonOverlinedOneTwoOverpartitions_def (n : ℕ) :
    noNonOverlinedOneTwoOverpartitions n =
      (Nat.Partition.overpartitions n).filter fun x ↦
        1 ∉ nonOverlinedParts x ∧ 2 ∉ nonOverlinedParts x := by
  unfold noNonOverlinedOneTwoOverpartitions; rfl

@[simp, grind =]
theorem mem_noNonOverlinedOneTwoOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ noNonOverlinedOneTwoOverpartitions n ↔
      Nat.Partition.IsOverpartition x.1 x.2 ∧
        1 ∉ nonOverlinedParts x ∧ 2 ∉ nonOverlinedParts x := by
  simp [noNonOverlinedOneTwoOverpartitions_def]

/-- The number `\overline{p}_{uu}(n)` of overpartitions of `n` with no non-overlined `1`'s and
`2`'s (Corollary 4.2). -/
def noNonOverlinedOneTwoOverpartitionCount (n : ℕ) : ℕ :=
  (noNonOverlinedOneTwoOverpartitions n).card

theorem noNonOverlinedOneTwoOverpartitionCount_def (n : ℕ) :
    noNonOverlinedOneTwoOverpartitionCount n = (noNonOverlinedOneTwoOverpartitions n).card := by
  unfold noNonOverlinedOneTwoOverpartitionCount; rfl

/-- Overpartitions of `n` into odd parts with no non-overlined `1`'s (counted by
`\overline{p}_{ou}(n)` in Corollaries 4.3 and 4.4). -/
def oddNoNonOverlinedOneOverpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.oddOverpartitions n).filter fun x ↦ 1 ∉ nonOverlinedParts x

theorem oddNoNonOverlinedOneOverpartitions_def (n : ℕ) :
    oddNoNonOverlinedOneOverpartitions n =
      (Nat.Partition.oddOverpartitions n).filter fun x ↦ 1 ∉ nonOverlinedParts x := by
  unfold oddNoNonOverlinedOneOverpartitions; rfl

@[simp, grind =]
theorem mem_oddNoNonOverlinedOneOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ oddNoNonOverlinedOneOverpartitions n ↔
      Nat.Partition.IsOddOverpartition x.1 x.2 ∧ 1 ∉ nonOverlinedParts x := by
  simp [oddNoNonOverlinedOneOverpartitions_def]

/-- The count `\overline{p}_{ou}(n)` of overpartitions of `n` into odd parts with no
non-overlined `1`'s. -/
def oddNoNonOverlinedOneCount (n : ℕ) : ℕ :=
  (oddNoNonOverlinedOneOverpartitions n).card

theorem oddNoNonOverlinedOneCount_def (n : ℕ) :
    oddNoNonOverlinedOneCount n = (oddNoNonOverlinedOneOverpartitions n).card := by
  unfold oddNoNonOverlinedOneCount; rfl

/-- Subclass of `oddNoNonOverlinedOneOverpartitions n` with an even total number of parts. -/
def oddNoNonOverlinedOneEvenSet (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (oddNoNonOverlinedOneOverpartitions n).filter fun x ↦ Even x.1.parts.card

theorem oddNoNonOverlinedOneEvenSet_def (n : ℕ) :
    oddNoNonOverlinedOneEvenSet n =
      (oddNoNonOverlinedOneOverpartitions n).filter fun x ↦ Even x.1.parts.card := by
  unfold oddNoNonOverlinedOneEvenSet; rfl

@[simp, grind =]
theorem mem_oddNoNonOverlinedOneEvenSet {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ oddNoNonOverlinedOneEvenSet n ↔
      (Nat.Partition.IsOddOverpartition x.1 x.2 ∧ 1 ∉ nonOverlinedParts x) ∧
        Even x.1.parts.card := by
  simp [oddNoNonOverlinedOneEvenSet_def]

/-- Subclass of `oddNoNonOverlinedOneOverpartitions n` with an odd total number of parts. -/
def oddNoNonOverlinedOneOddSet (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (oddNoNonOverlinedOneOverpartitions n).filter fun x ↦ Odd x.1.parts.card

theorem oddNoNonOverlinedOneOddSet_def (n : ℕ) :
    oddNoNonOverlinedOneOddSet n =
      (oddNoNonOverlinedOneOverpartitions n).filter fun x ↦ Odd x.1.parts.card := by
  unfold oddNoNonOverlinedOneOddSet; rfl

@[simp, grind =]
theorem mem_oddNoNonOverlinedOneOddSet {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ oddNoNonOverlinedOneOddSet n ↔
      (Nat.Partition.IsOddOverpartition x.1 x.2 ∧ 1 ∉ nonOverlinedParts x) ∧
        Odd x.1.parts.card := by
  simp [oddNoNonOverlinedOneOddSet_def]

/-- The signed difference `\overline{p}_{ou}'(n)` of overpartitions counted by
`\overline{p}_{ou}(n)` with an even number of parts minus those with an odd number of parts
(Corollary 4.4). -/
def oddNoNonOverlinedOneDiffCount (n : ℕ) : ℤ :=
  ((oddNoNonOverlinedOneEvenSet n).card : ℤ) - ((oddNoNonOverlinedOneOddSet n).card : ℤ)

theorem oddNoNonOverlinedOneDiffCount_def (n : ℕ) :
    oddNoNonOverlinedOneDiffCount n =
      ((oddNoNonOverlinedOneEvenSet n).card : ℤ) -
        ((oddNoNonOverlinedOneOddSet n).card : ℤ) := by
  unfold oddNoNonOverlinedOneDiffCount; rfl

/-! ### Recursive and Closed-Form Rational Coefficient Functions -/

section AlgebraicCoeffs

variable {R : Type*} [CommRing R]

/-- The Andrews--Bachraoui polynomial `P_k(q)` defined recursively for `k ≥ 1` by
`P_1(q) = 1` and `P_k(q) = (q^{k-1} - 1) P_{k-1}(q) + q^{k-1}` for `k > 1` (Theorem 1.1).
Totalized to `0` at `k = 0`. -/
def abPoly : ℕ → R → R
  | 0, _ => 0
  | 1, _ => 1
  | k + 2, q => (q ^ (k + 1) - 1) * abPoly (k + 1) q + q ^ (k + 1)

@[simp]
theorem abPoly_zero (q : R) : abPoly 0 q = 0 := by unfold abPoly; rfl

@[simp]
theorem abPoly_one (q : R) : abPoly 1 q = 1 := by unfold abPoly; rfl

theorem abPoly_succ_succ (k : ℕ) (q : R) :
    abPoly (k + 2) q = (q ^ (k + 1) - 1) * abPoly (k + 1) q + q ^ (k + 1) := by
  rw [abPoly]

/-- Closed formula for `P_{2k-1}(q)` from Theorem 1.2 (Andrews--Bachraoui, Theorem 2). -/
def abPolyOddClosed (k : ℕ) (q : R) : R :=
  1 + 2 * ∑ j ∈ Finset.Icc 1 (k - 1),
    (-1 : R) ^ j * q ^ (j ^ 2) * TauCeti.qPochhammer (q ^ (2 * k - 2 * j)) (q ^ 2) j

theorem abPolyOddClosed_def (k : ℕ) (q : R) :
    abPolyOddClosed k q =
      1 + 2 * ∑ j ∈ Finset.Icc 1 (k - 1),
        (-1 : R) ^ j * q ^ (j ^ 2) * TauCeti.qPochhammer (q ^ (2 * k - 2 * j)) (q ^ 2) j := by
  unfold abPolyOddClosed; rfl

/-- Closed formula for `P_{2k}(q)` from Theorem 1.2 (Andrews--Bachraoui, Theorem 2). -/
def abPolyEvenClosed (k : ℕ) (q : R) : R :=
  -1 - 2 * ∑ j ∈ Finset.Icc 1 k,
    (-1 : R) ^ j * q ^ (j ^ 2) * TauCeti.qPochhammer (q ^ (2 * k - 2 * j + 2)) (q ^ 2) (j - 1)

theorem abPolyEvenClosed_def (k : ℕ) (q : R) :
    abPolyEvenClosed k q =
      -1 - 2 * ∑ j ∈ Finset.Icc 1 k,
        (-1 : R) ^ j * q ^ (j ^ 2) *
          TauCeti.qPochhammer (q ^ (2 * k - 2 * j + 2)) (q ^ 2) (j - 1) := by
  unfold abPolyEvenClosed; rfl

end AlgebraicCoeffs

section RationalCoeffs

variable {K : Type*} [Field K]

/-- The rational function `\overline{P}_k(q)` defined recursively in Theorem 2.1 by
`\overline{P}_1(q) = 1` and
`\overline{P}_k(q) = ((q^{k-1} - 1) \overline{P}_{k-1}(q) + q^{k-1}(1 + q)) / (1 + q^k)`
for `k > 1`. Totalized to `0` at `k = 0`. -/
def pBar : ℕ → K → K
  | 0, _ => 0
  | 1, _ => 1
  | k + 2, q => ((q ^ (k + 1) - 1) * pBar (k + 1) q + q ^ (k + 1) * (1 + q)) / (1 + q ^ (k + 2))

@[simp]
theorem pBar_zero (q : K) : pBar 0 q = 0 := by unfold pBar; rfl

@[simp]
theorem pBar_one (q : K) : pBar 1 q = 1 := by unfold pBar; rfl

theorem pBar_succ_succ (k : ℕ) (q : K) :
    pBar (k + 2) q =
      ((q ^ (k + 1) - 1) * pBar (k + 1) q + q ^ (k + 1) * (1 + q)) / (1 + q ^ (k + 2)) := by
  rw [pBar]

/-- Closed formula for `\overline{P}_k(q)` stated in Theorem 2.2 (`thm:sptkpoly`).
The sum over `j = 0, ..., k - 2` is written via `Finset.range (k - 1)`, which is empty when
`k = 1`. -/
def pBarClosed (k : ℕ) (q : K) : K :=
  q ^ (k - 1) * (1 + q) / (1 + q ^ k) -
    TauCeti.qPochhammer q q (k - 1) / TauCeti.qPochhammer (-(q ^ 2)) q (k - 1) *
      ∑ j ∈ Finset.range (k - 1),
        (-1 : K) ^ j * q ^ (k - j - 2) *
          (TauCeti.qPochhammer (-q) q (k - j - 2) / TauCeti.qPochhammer q q (k - j - 2))

theorem pBarClosed_def (k : ℕ) (q : K) :
    pBarClosed k q =
      q ^ (k - 1) * (1 + q) / (1 + q ^ k) -
        TauCeti.qPochhammer q q (k - 1) / TauCeti.qPochhammer (-(q ^ 2)) q (k - 1) *
          ∑ j ∈ Finset.range (k - 1),
            (-1 : K) ^ j * q ^ (k - j - 2) *
              (TauCeti.qPochhammer (-q) q (k - j - 2) / TauCeti.qPochhammer q q (k - j - 2)) := by
  unfold pBarClosed; rfl

/-- The rational function `\overline{V}_k(q)` defined recursively in Theorem 2.4 by
`\overline{V}_1(q) = 2q` and
`\overline{V}_k(q) = ((q^{2k-1} - q) \overline{V}_{k-1}(q) + 2 q^k (1 + q^2)) / (1 + q^{2k})`
for `k > 1`. Totalized to `0` at `k = 0`. -/
def vBar : ℕ → K → K
  | 0, _ => 0
  | 1, q => 2 * q
  | k + 2, q =>
    ((q ^ (2 * k + 3) - q) * vBar (k + 1) q + 2 * q ^ (k + 2) * (1 + q ^ 2)) /
      (1 + q ^ (2 * (k + 2)))

@[simp]
theorem vBar_zero (q : K) : vBar 0 q = 0 := by unfold vBar; rfl

@[simp]
theorem vBar_one (q : K) : vBar 1 q = 2 * q := by unfold vBar; rfl

theorem vBar_succ_succ (k : ℕ) (q : K) :
    vBar (k + 2) q =
      ((q ^ (2 * k + 3) - q) * vBar (k + 1) q + 2 * q ^ (k + 2) * (1 + q ^ 2)) /
        (1 + q ^ (2 * (k + 2))) := by
  rw [vBar]

/-- Closed formula for `\overline{V}_k(q)` stated in Theorem 2.5 (`thm:sptkopoly`). -/
def vBarClosed (k : ℕ) (q : K) : K :=
  (1 + q ^ 2) *
    (2 * q ^ k / (1 + q ^ (2 * k)) +
      2 * q ^ k * (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
        TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) k) *
        ∑ j ∈ Finset.range (k - 1),
          (-1 : K) ^ (j + 1) *
            (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (k - j - 2) /
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - j - 2)))

theorem vBarClosed_def (k : ℕ) (q : K) :
    vBarClosed k q =
      (1 + q ^ 2) *
        (2 * q ^ k / (1 + q ^ (2 * k)) +
          2 * q ^ k * (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
            TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) k) *
            ∑ j ∈ Finset.range (k - 1),
              (-1 : K) ^ (j + 1) *
                (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (k - j - 2) /
                  TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - j - 2))) := by
  unfold vBarClosed; rfl

/-- The rational function `\overline{W}_k(q)` defined recursively in Theorem 2.4 by
`\overline{W}_1(q) = q / (1 + q^2)` and
`\overline{W}_k(q) = ((q^{2k-1} - q) \overline{W}_{k-1}(q) + q^{2k-1}) / (1 + q^{2k})`
for `k > 1`. Totalized to `0` at `k = 0`. -/
def wBar : ℕ → K → K
  | 0, _ => 0
  | 1, q => q / (1 + q ^ 2)
  | k + 2, q =>
    ((q ^ (2 * k + 3) - q) * wBar (k + 1) q + q ^ (2 * k + 3)) / (1 + q ^ (2 * (k + 2)))

@[simp]
theorem wBar_zero (q : K) : wBar 0 q = 0 := by unfold wBar; rfl

@[simp]
theorem wBar_one (q : K) : wBar 1 q = q / (1 + q ^ 2) := by unfold wBar; rfl

theorem wBar_succ_succ (k : ℕ) (q : K) :
    wBar (k + 2) q =
      ((q ^ (2 * k + 3) - q) * wBar (k + 1) q + q ^ (2 * k + 3)) /
        (1 + q ^ (2 * (k + 2))) := by
  rw [wBar]

/-- Closed formula for `\overline{W}_k(q)` stated in Theorem 2.5 (`thm:sptkopoly`). -/
def wBarClosed (k : ℕ) (q : K) : K :=
  q ^ (2 * k - 1) / (1 + q ^ (2 * k)) +
    q ^ (2 * k - 2) * (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) k) *
      ∑ j ∈ Finset.range (k - 1),
        ((-1 : K) ^ (j + 1) / q ^ j) *
          (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (k - j - 2) /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - j - 2))

theorem wBarClosed_def (k : ℕ) (q : K) :
    wBarClosed k q =
      q ^ (2 * k - 1) / (1 + q ^ (2 * k)) +
        q ^ (2 * k - 2) * (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
          TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) k) *
          ∑ j ∈ Finset.range (k - 1),
            ((-1 : K) ^ (j + 1) / q ^ j) *
              (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (k - j - 2) /
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - j - 2)) := by
  unfold wBarClosed; rfl

/-- The rational function `\overline{T}_k(q)` defined recursively in Theorem 2.6 by
`\overline{T}_1(q) = -q(1 + q)/(1 + q^2)` and
`\overline{T}_k(q) = ((q - q^{2k-1}) \overline{T}_{k-1}(q) - q^{2k-1}(1 + q)) / (1 + q^{2k})`
for `k > 1`. Totalized to `0` at `k = 0`. -/
def tBar : ℕ → K → K
  | 0, _ => 0
  | 1, q => -(q * (1 + q)) / (1 + q ^ 2)
  | k + 2, q =>
    ((q - q ^ (2 * k + 3)) * tBar (k + 1) q - q ^ (2 * k + 3) * (1 + q)) /
      (1 + q ^ (2 * (k + 2)))

@[simp]
theorem tBar_zero (q : K) : tBar 0 q = 0 := by unfold tBar; rfl

@[simp]
theorem tBar_one (q : K) : tBar 1 q = -(q * (1 + q)) / (1 + q ^ 2) := by unfold tBar; rfl

theorem tBar_succ_succ (k : ℕ) (q : K) :
    tBar (k + 2) q =
      ((q - q ^ (2 * k + 3)) * tBar (k + 1) q - q ^ (2 * k + 3) * (1 + q)) /
        (1 + q ^ (2 * (k + 2))) := by
  rw [tBar]

/-- Closed formula for `\overline{T}_k(q)` stated in Theorem 2.7 (`thm:sptko'poly`). -/
def tBarClosed (k : ℕ) (q : K) : K :=
  -(q ^ (2 * k - 1) * (1 + q) / (1 + q ^ (2 * k))) -
    (1 + q) * (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) k) *
      ∑ j ∈ Finset.range (k - 1),
        q ^ (2 * k - j - 2) *
          (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (k - j - 2) /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - j - 2))

theorem tBarClosed_def (k : ℕ) (q : K) :
    tBarClosed k q =
      -(q ^ (2 * k - 1) * (1 + q) / (1 + q ^ (2 * k))) -
        (1 + q) * (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - 1) /
          TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) k) *
          ∑ j ∈ Finset.range (k - 1),
            q ^ (2 * k - j - 2) *
              (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) (k - j - 2) /
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) (k - j - 2)) := by
  unfold tBarClosed; rfl

end RationalCoeffs

end Papers.arxiv_2601_15601
