module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Isabela Drămnesc, Tudor Jebelean, Sorin Stratulat, "Certification of Bilateral Patience Sort in
Theorema and Rocq", arXiv:2609.34889 (EPTCS 452, 2026, pp. 138-157, DOI: 10.4204/EPTCS.452.10),
https://arxiv.org/abs/2609.34889. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Multiset.AddSub

import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Count

/-!
# Merging Sorted Lists and Background List/Multiset Lemmas

This module defines the binary merge algorithm `List.patMerge` and the Rocq-style list
specification predicates (`List.PatPermutation`, `List.PatIsSorted`, `List.IsSortingAlgorithm`),
establishes their equivalence with Mathlib's canonical `List.Perm`, `Multiset.ofList`, and
`List.SortedLE`, and proves the background list/multiset lemmas and merge correctness theorems
from Section 3 and Appendix A of Drămnesc, Jebelean, and Stratulat (*Certification of Bilateral
Patience Sort in Theorema and Rocq*, `arXiv:2609.34889`).

## Main declarations

- `List.patMerge`: linear merge of two lists over a `[LinearOrder α]`.
- `List.PatPermutation`: count-and-membership permutation predicate from Section 3.3.1, shown
  equivalent to `List.Perm` and multiset equality (`List.patPermutation_iff_perm`,
  `List.patPermutation_iff_multiset_eq`).
- `List.PatIsSorted`: inductive sortedness predicate from Section 3.3.1, shown equivalent to
  `List.SortedLE` (`List.patIsSorted_iff_sortedLE`).
- `List.IsSortingAlgorithm`: correctness specification for a sorting algorithm.
- `List.patMerge_multiset`, `List.patMerge_sortedLE`: Theorema certification lemmas
  `Merge-Preserves` and `Merge-Sorted`.
- `List.patIsSorted_of_cons`, `List.patIsSorted_cons_of_forall_le`,
  `List.patIsSorted_append_singleton`, `List.patIsSorted_append_elim`, `List.count_append_eq`,
  `List.patMerge_nil_left`, `List.mem_patMerge`, `List.mem_patMerge_iff`, `List.count_patMerge`,
  `List.patPermutation_patMerge`, `List.forall_le_of_patIsSorted_cons`, `List.patMerge_patIsSorted`,
  `List.patIsSorted_cons_del`, `List.patIsSorted_app_del`: Appendix A auxiliary lemmas.

## Source correspondence

- `main.tex`:
  - Section 3.2.2 (`Merge-Preserves`, `Merge-Sorted`, lines 566–568):
    `List.patMerge_multiset`, `List.patMerge_sortedLE`.
  - Section 3.3.1 (`permutation`, `IsSorted`, `is_a_sorting_algorithm`, lines 703–729):
    `List.PatPermutation`, `List.PatIsSorted`, `List.IsSortingAlgorithm`.
  - Appendix A (, lines 968–1033):
    `List.patIsSorted_of_cons`, `List.patIsSorted_cons_of_forall_le`,
    `List.patIsSorted_append_singleton`, `List.patIsSorted_append_elim`,
    `List.count_append_eq`, `List.patMerge`, `List.patMerge_nil_left`,
    `List.mem_patMerge_iff`, `List.count_patMerge`, `List.patPermutation_patMerge`,
    `List.forall_le_of_patIsSorted_cons`, `List.patMerge_patIsSorted`,
    `List.patIsSorted_cons_del`, `List.patIsSorted_app_del`.

## Formalization Notes

None.
-/

@[expose] public section

namespace List

section Specification

/-- The count-and-membership permutation relation between two lists: every element `e` occurs the
same number of times in `l₁` and `l₂`, and belongs to `l₁` iff it belongs to `l₂`. -/
def PatPermutation {α : Type*} [BEq α] (l₁ l₂ : List α) : Prop :=
  ∀ e : α, l₁.count e = l₂.count e ∧ (e ∈ l₁ ↔ e ∈ l₂)

/-- Characterization of `PatPermutation`. -/
@[simp, grind =]
theorem patPermutation_iff {α : Type*} [BEq α] {l₁ l₂ : List α} :
    PatPermutation l₁ l₂ ↔ ∀ e : α, l₁.count e = l₂.count e ∧ (e ∈ l₁ ↔ e ∈ l₂) :=
  Iff.rfl

/-- `PatPermutation` is equivalent to Mathlib's `List.Perm`. -/
theorem patPermutation_iff_perm {α : Type*} [BEq α] [LawfulBEq α] {l₁ l₂ : List α} :
    PatPermutation l₁ l₂ ↔ l₁ ~ l₂ := by
  constructor
  · intro h
    exact perm_iff_count.mpr fun e ↦ (h e).1
  · intro h e
    exact ⟨h.count_eq e, h.mem_iff⟩

/-- `PatPermutation` is equivalent to equality of the underlying multisets. -/
theorem patPermutation_iff_multiset_eq {α : Type*} [BEq α] [LawfulBEq α] {l₁ l₂ : List α} :
    PatPermutation l₁ l₂ ↔ (l₁ : Multiset α) = (l₂ : Multiset α) := by
  rw [patPermutation_iff_perm, Multiset.coe_eq_coe]

/-- Symmetry of `PatPermutation`. -/
theorem PatPermutation.symm {α : Type*} [BEq α] {l₁ l₂ : List α}
    (h : PatPermutation l₁ l₂) : PatPermutation l₂ l₁ :=
  fun e ↦ ⟨(h e).1.symm, (h e).2.symm⟩

/-- Transitivity of `PatPermutation`. -/
theorem PatPermutation.trans {α : Type*} [BEq α] {l₁ l₂ l₃ : List α}
    (h₁₂ : PatPermutation l₁ l₂) (h₂₃ : PatPermutation l₂ l₃) : PatPermutation l₁ l₃ :=
  fun e ↦ ⟨(h₁₂ e).1.trans (h₂₃ e).1, (h₁₂ e).2.trans (h₂₃ e).2⟩

/-- Inductive definition of a weakly increasing list over a type with `[LE α]`. -/
inductive PatIsSorted {α : Type*} [LE α] : List α → Prop
  | nil : PatIsSorted []
  | singleton (x : α) : PatIsSorted [x]
  | cons_cons {x y : α} {l : List α} (h : PatIsSorted (y :: l)) (hxy : x ≤ y) :
      PatIsSorted (x :: y :: l)

/-- `PatIsSorted` is equivalent to Mathlib's `List.SortedLE` on any `Preorder`. -/
theorem patIsSorted_iff_sortedLE {α : Type*} [Preorder α] {l : List α} :
    PatIsSorted l ↔ l.SortedLE := by
  rw [sortedLE_iff_isChain]
  constructor
  · intro h
    induction h with
    | nil => exact IsChain.nil
    | singleton x => exact IsChain.singleton x
    | cons_cons _ hxy ih => exact isChain_cons_cons.mpr ⟨hxy, ih⟩
  · intro h
    induction l with
    | nil => exact .nil
    | cons x tl ih =>
      cases tl with
      | nil => exact .singleton x
      | cons y l' =>
        obtain ⟨hxy, htail⟩ := isChain_cons_cons.mp h
        exact .cons_cons (ih htail) hxy

/-- Predicate stating that `f : List α → List α` is a sorting algorithm: for every `l : List α`,
`f l` satisfies `PatPermutation (f l) l` and `PatIsSorted (f l)`. -/
def IsSortingAlgorithm {α : Type*} [BEq α] [LE α] (f : List α → List α) : Prop :=
  ∀ l : List α, PatPermutation (f l) l ∧ PatIsSorted (f l)

/-- Unfolding characterization of `IsSortingAlgorithm`. -/
@[simp, grind =]
theorem isSortingAlgorithm_iff {α : Type*} [BEq α] [LE α] {f : List α → List α} :
    IsSortingAlgorithm f ↔ ∀ l : List α, PatPermutation (f l) l ∧ PatIsSorted (f l) :=
  Iff.rfl

end Specification

section AppendixSortedLemmas

variable {α : Type*} [Preorder α]

/-- Removing the head of a sorted list leaves a sorted list (`sorted_sorted`). -/
theorem patIsSorted_of_cons {a : α} {l : List α} (h : PatIsSorted (a :: l)) :
    PatIsSorted l := by
  cases h with
  | singleton => exact .nil
  | cons_cons h' _ => exact h'

/-- Every element in the tail of a sorted list is at least the head (`sorted_le`). -/
theorem forall_le_of_patIsSorted_cons {x : α} {l : List α} (h : PatIsSorted (x :: l)) :
    ∀ y ∈ l, x ≤ y := by
  have hs : (x :: l).SortedLE := patIsSorted_iff_sortedLE.mp h
  exact (pairwise_cons.mp hs.pairwise).1

/-- Prepending an element `≤` every element of a sorted list yields a sorted list
(`sorted_sorted_rev`). -/
theorem patIsSorted_cons_of_forall_le {a : α} {l : List α} (hl : PatIsSorted l)
    (hle : ∀ y ∈ l, a ≤ y) : PatIsSorted (a :: l) := by
  cases l with
  | nil => exact .singleton a
  | cons y l' => exact .cons_cons hl (hle y mem_cons_self)

/-- Appending an element `≥` every element of a sorted list yields a sorted list
(`sorted_app`). -/
theorem patIsSorted_append_singleton {y : α} {l : List α} (hle : ∀ x ∈ l, x ≤ y)
    (hl : PatIsSorted l) : PatIsSorted (l ++ [y]) := by
  rw [patIsSorted_iff_sortedLE, sortedLE_iff_pairwise, pairwise_append]
  refine ⟨(patIsSorted_iff_sortedLE.mp hl).pairwise, pairwise_singleton _ y, ?_⟩
  intro a ha b hb
  rw [mem_singleton.mp hb]
  exact hle a ha

/-- Both factors of a sorted concatenation are sorted (`sorted_conc`). -/
theorem patIsSorted_append_elim {l₁ l₂ : List α} (h : PatIsSorted (l₁ ++ l₂)) :
    PatIsSorted l₁ ∧ PatIsSorted l₂ := by
  rw [patIsSorted_iff_sortedLE, sortedLE_iff_pairwise, pairwise_append] at h
  exact ⟨patIsSorted_iff_sortedLE.mpr h.1.sortedLE, patIsSorted_iff_sortedLE.mpr h.2.1.sortedLE⟩

/-- Deleting the second element of a sorted list preserves sortedness (`sorted_cons_del`). -/
theorem patIsSorted_cons_del {a b : α} {l : List α} (h : PatIsSorted (a :: b :: l)) :
    PatIsSorted (a :: l) := by
  have hle := forall_le_of_patIsSorted_cons h
  exact patIsSorted_cons_of_forall_le (patIsSorted_of_cons (patIsSorted_of_cons h))
    (fun y hy ↦ hle y (mem_cons_of_mem b hy))

/-- Deleting an intermediate segment after the head of a sorted list preserves sortedness
(`sorted_app_del`). -/
theorem patIsSorted_app_del {a : α} {l₁ l₂ : List α} (h : PatIsSorted (a :: (l₁ ++ l₂))) :
    PatIsSorted (a :: l₂) := by
  have hle := forall_le_of_patIsSorted_cons h
  have hl₂ := (patIsSorted_append_elim (patIsSorted_of_cons h)).2
  exact patIsSorted_cons_of_forall_le hl₂ (fun y hy ↦ hle y (mem_append_right l₁ hy))

/-- Occurrence count in a list concatenation equals the sum of counts (`count_app`). -/
theorem count_append_eq {β : Type*} [BEq β] (x : β) (l₁ l₂ : List β) :
    (l₁ ++ l₂).count x = l₁.count x + l₂.count x :=
  count_append

end AppendixSortedLemmas

section PatMerge

variable {α : Type*} [LinearOrder α]

/-- Linear binary merge of two lists over a totally ordered domain (`Merge`). -/
def patMerge : List α → List α → List α
  | [], l₂ => l₂
  | l₁, [] => l₁
  | a :: tl₁, b :: tl₂ =>
    if a ≤ b then a :: patMerge tl₁ (b :: tl₂) else b :: patMerge (a :: tl₁) tl₂
termination_by l₁ l₂ => l₁.length + l₂.length

/-- Merging the empty list on the left is the identity (`Merge_nil`). -/
@[simp, grind =]
theorem patMerge_nil_left (l : List α) : patMerge [] l = l := by
  cases l <;> rw [patMerge]

/-- Merging the empty list on the right is the identity. -/
@[simp, grind =]
theorem patMerge_nil_right (l : List α) : patMerge l [] = l := by
  cases l <;> simp [patMerge]

/-- Unfolding equation for `patMerge` on two nonempty lists. -/
@[simp]
theorem patMerge_cons_cons (a b : α) (tl₁ tl₂ : List α) :
    patMerge (a :: tl₁) (b :: tl₂) =
      if a ≤ b then a :: patMerge tl₁ (b :: tl₂) else b :: patMerge (a :: tl₁) tl₂ := by
  rw [patMerge]

/-- `patMerge l₁ l₂` is a permutation of `l₁ ++ l₂`. -/
theorem perm_patMerge (l₁ l₂ : List α) : patMerge l₁ l₂ ~ l₁ ++ l₂ := by
  fun_induction patMerge l₁ l₂ with
  | case1 l₂ => simp
  | case2 l₁ => simp
  | case3 a tl₁ b tl₂ hab ih =>
    simpa [hab] using ih.cons a
  | case4 a tl₁ b tl₂ hab ih =>
    have h₁ : b :: patMerge (a :: tl₁) tl₂ ~ b :: ((a :: tl₁) ++ tl₂) := ih.cons b
    have h₂ : b :: ((a :: tl₁) ++ tl₂) ~ (a :: tl₁) ++ (b :: tl₂) :=
      (perm_middle (l₁ := a :: tl₁) (l₂ := tl₂) (a := b)).symm
    exact h₁.trans h₂

/-- Multiset preservation of `patMerge` (`Merge-Preserves`). -/
theorem patMerge_multiset (l₁ l₂ : List α) :
    (patMerge l₁ l₂ : Multiset α) = (l₁ : Multiset α) + (l₂ : Multiset α) := by
  rw [Multiset.coe_add]
  exact Multiset.coe_eq_coe.mpr (perm_patMerge l₁ l₂)

/-- Membership characterization for `patMerge` in canonical simplification normal form. -/
@[simp, grind =]
theorem mem_patMerge (x : α) (l₁ l₂ : List α) :
    x ∈ patMerge l₁ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by
  rw [(perm_patMerge l₁ l₂).mem_iff, mem_append]

/-- Membership characterization for `patMerge` (`Merge_In`). -/
theorem mem_patMerge_iff (x : α) (l₁ l₂ : List α) :
    x ∈ l₁ ∨ x ∈ l₂ ↔ x ∈ patMerge l₁ l₂ :=
  (mem_patMerge x l₁ l₂).symm

/-- Occurrence count in `patMerge` (`count_Merge`). -/
theorem count_patMerge [BEq α] (l₁ l₂ : List α) (x : α) :
    (patMerge l₁ l₂).count x = l₁.count x + l₂.count x := by
  rw [(perm_patMerge l₁ l₂).count_eq x, count_append]

/-- `patMerge l₁ l₂` is a `PatPermutation` of `l₁ ++ l₂` (`permutation_Merge`). -/
theorem patPermutation_patMerge [BEq α] [LawfulBEq α] (l₁ l₂ : List α) :
    PatPermutation (patMerge l₁ l₂) (l₁ ++ l₂) :=
  patPermutation_iff_perm.mpr (perm_patMerge l₁ l₂)

/-- Merging two sorted lists produces a sorted list (`Merge-Sorted`). -/
theorem patMerge_sortedLE {l₁ l₂ : List α} (h₁ : l₁.SortedLE) (h₂ : l₂.SortedLE) :
    (patMerge l₁ l₂).SortedLE := by
  fun_induction patMerge l₁ l₂ with
  | case1 l₂ => exact h₂
  | case2 l₁ => exact h₁
  | case3 a tl₁ b tl₂ hab ih =>
    obtain ⟨ha₁, htl₁⟩ := sortedLE_cons.mp h₁
    obtain ⟨hb₂, _⟩ := sortedLE_cons.mp h₂
    rw [sortedLE_cons]
    refine ⟨?_, ih htl₁ h₂⟩
    intro x hx
    rcases (mem_patMerge x tl₁ (b :: tl₂)).mp hx with hmem | hmem
    · exact ha₁ x hmem
    · rcases mem_cons.mp hmem with rfl | htl₂
      · exact hab
      · exact hab.trans (hb₂ x htl₂)
  | case4 a tl₁ b tl₂ hab ih =>
    have hba : b ≤ a := le_of_not_ge hab
    obtain ⟨ha₁, _⟩ := sortedLE_cons.mp h₁
    obtain ⟨hb₂, htl₂⟩ := sortedLE_cons.mp h₂
    rw [sortedLE_cons]
    refine ⟨?_, ih h₁ htl₂⟩
    intro x hx
    rcases (mem_patMerge x (a :: tl₁) tl₂).mp hx with hmem | hmem
    · rcases mem_cons.mp hmem with rfl | htl₁
      · exact hba
      · exact hba.trans (ha₁ x htl₁)
    · exact hb₂ x hmem

/-- Inductive sortedness preservation of `patMerge` (`Merge_sorted`). -/
theorem patMerge_patIsSorted {l₁ l₂ : List α} (h₁ : PatIsSorted l₁) (h₂ : PatIsSorted l₂) :
    PatIsSorted (patMerge l₁ l₂) :=
  patIsSorted_iff_sortedLE.mpr
    (patMerge_sortedLE (patIsSorted_iff_sortedLE.mp h₁) (patIsSorted_iff_sortedLE.mp h₂))

end PatMerge

end List
