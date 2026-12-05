module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Isabela Drămnesc, Tudor Jebelean, Sorin Stratulat, "Certification of Bilateral Patience Sort in
Theorema and Rocq", arXiv:2609.34889 (EPTCS 452, 2026, pp. 138-157, DOI: 10.4204/EPTCS.452.10),
https://arxiv.org/abs/2609.34889. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_34889.MergeAndBackground

import Mathlib.Data.List.Perm.Basic

/-!
# Straightforward Bilateral Patience Sort (`PatSort1`)

This module formalizes the straightforward bilateral patience sort algorithm `PatSort1` and its
two auxiliary scanning functions `SelSorted` and `SelRest` from Section 2.2 (Definitions 1 and 2)
and Section 3.2.2 of Drămnesc, Jebelean, and Stratulat (*Certification of Bilateral Patience Sort
in Theorema and Rocq*, `arXiv:2609.34889`).

## Main declarations

- `List.selSorted`, `List.selRest`: bilateral extraction of a sorted sublist and the remaining
  elements from an input list over a `[LinearOrder α]`.
- `List.selSorted_ne_nil`, `List.selSorted_sortedLE`, `List.selSorted_add_selRest_multiset`,
  `List.selRest_length_lt`, `List.selRest_multiset_lt`: invariants of `selSorted` and `selRest`,
  including strict length/multiset decrease justifying termination of `patSort1`.
- `List.patSort1`: the straightforward bilateral patience sort algorithm (`PatSort1`).
- `List.patSort1_multiset`: multiset preservation (`PatSort1-Preserves`).
- `List.patSort1_sortedLE`: sortedness of output (`PatSort1-Sorted`).
- `List.patSort1_isSortingAlgorithm`: combined `IsSortingAlgorithm` certificate for `patSort1`.

## Source correspondence

- `main.tex`:
  - Section 2.2, Definition 1 (, lines 242–251): `List.patSort1`.
  - Section 2.2, Definition 2 (, lines 276–288):
    `List.selSorted`, `List.selRest`, `List.selSorted_selRest_cons_of_le_head`,
    `List.selSorted_selRest_cons_of_last_le`, `List.selSorted_selRest_cons_of_between`,
    `List.selSorted_cons_eq_append_of_eq_head_and_last`.
  - Section 3.2.2 (`PatSort1-Preserves`, `PatSort1-Sorted`, lines 559–563):
    `List.patSort1_multiset`, `List.patSort1_sortedLE`, `List.patSort1_isSortingAlgorithm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace List

section SelSortedRest

variable {α : Type*} [LinearOrder α]

/-- Bilateral extraction of a weakly increasing sublist (`SelSorted`) over `[LinearOrder α]`.
Maps `[]` to `[]` and `[a]` to `[a]`; on `a :: b :: u` with `s := selSorted (b :: u)`, prepends
`a` when `a ≤ s.head`, else appends `a` when `s.getLast ≤ a`, and otherwise keeps `s`. -/
def selSorted : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: u =>
    let s := selSorted (b :: u)
    match h : s with
    | [] => [a]
    | h₀ :: _ =>
      if a ≤ h₀ then
        a :: s
      else if s.getLast (by simp [h]) ≤ a then
        s ++ [a]
      else
        s

/-- List of elements omitted by `selSorted` (`SelRest`). -/
def selRest : List α → List α
  | [] => []
  | [_] => []
  | a :: b :: u =>
    let s := selSorted (b :: u)
    match h : s with
    | [] => []
    | h₀ :: _ =>
      if a ≤ h₀ then
        selRest (b :: u)
      else if s.getLast (by simp [h]) ≤ a then
        selRest (b :: u)
      else
        a :: selRest (b :: u)

/-- Base case: `selSorted [] = []`. -/
@[simp, grind =]
theorem selSorted_nil : selSorted ([] : List α) = [] := rfl

/-- Singleton case: `selSorted [a] = [a]`. -/
@[simp, grind =]
theorem selSorted_singleton (a : α) : selSorted [a] = [a] := rfl

/-- Base case: `selRest [] = []`. -/
@[simp, grind =]
theorem selRest_nil : selRest ([] : List α) = [] := rfl

/-- Singleton case: `selRest [a] = []`. -/
@[simp, grind =]
theorem selRest_singleton (a : α) : selRest [a] = [] := rfl

/-- `selSorted` of any nonempty list is nonempty. -/
theorem selSorted_ne_nil : ∀ {l : List α}, l ≠ [] → selSorted l ≠ []
  | [], h => absurd rfl h
  | [_], _ => cons_ne_nil _ _
  | a :: b :: u, _ => by
    have ih : selSorted (b :: u) ≠ [] := selSorted_ne_nil (cons_ne_nil b u)
    unfold selSorted
    dsimp only
    split
    · exact cons_ne_nil _ _
    · split_ifs
      · exact cons_ne_nil _ _
      · exact append_ne_nil_of_right_ne_nil _ (cons_ne_nil a [])
      · exact ih

/-- On a nonempty tail `u`, when `a ≤ (selSorted u).head`, `selSorted (a :: u) = a :: selSorted u`
and `selRest (a :: u) = selRest u`. -/
theorem selSorted_selRest_cons_of_le_head {a : α} {u : List α} (hu : u ≠ [])
    (hle : a ≤ (selSorted u).head (selSorted_ne_nil hu)) :
    selSorted (a :: u) = a :: selSorted u ∧ selRest (a :: u) = selRest u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons b v =>
    have hs : selSorted (b :: v) ≠ [] := selSorted_ne_nil (cons_ne_nil b v)
    obtain ⟨h₀, t, h⟩ := exists_cons_of_ne_nil hs
    simp only [h, head_cons] at hle
    constructor
    · conv_lhs => unfold selSorted; dsimp only
      split
      · rename_i hempty
        exact absurd hempty hs
      · rename_i h₀' t' heq
        rw [h] at heq
        cases heq
        simp [hle]
    · conv_lhs => unfold selRest; dsimp only
      split
      · rename_i hempty
        exact absurd hempty hs
      · rename_i h₀' t' heq
        rw [h] at heq
        cases heq
        simp [hle]

private theorem selSorted_selRest_cons_of_last_le_of_head_lt {a : α} {u : List α} (hu : u ≠ [])
    (hgt : (selSorted u).head (selSorted_ne_nil hu) < a)
    (hle : (selSorted u).getLast (selSorted_ne_nil hu) ≤ a) :
    selSorted (a :: u) = selSorted u ++ [a] ∧ selRest (a :: u) = selRest u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons b v =>
    have hs : selSorted (b :: v) ≠ [] := selSorted_ne_nil (cons_ne_nil b v)
    obtain ⟨h₀, t, h⟩ := exists_cons_of_ne_nil hs
    simp only [h, head_cons] at hgt
    have hnot : ¬ a ≤ h₀ := not_le.mpr hgt
    constructor
    · conv_lhs => unfold selSorted; dsimp only
      split
      · rename_i hempty
        exact absurd hempty hs
      · rename_i h₀' t' heq
        have hlast : (selSorted (b :: v)).getLast (by simp [heq]) ≤ a := hle
        rw [h] at heq
        cases heq
        simp [hnot, hlast]
    · conv_lhs => unfold selRest; dsimp only
      split
      · rename_i hempty
        exact absurd hempty hs
      · rename_i h₀' t' heq
        have hlast : (selSorted (b :: v)).getLast (by simp [heq]) ≤ a := hle
        rw [h] at heq
        cases heq
        simp [hnot, hlast]

/-- On a nonempty tail `u`, when `(selSorted u).head < a` and `a < (selSorted u).getLast`,
`selSorted (a :: u) = selSorted u` and `selRest (a :: u) = a :: selRest u`. -/
theorem selSorted_selRest_cons_of_between {a : α} {u : List α} (hu : u ≠ [])
    (hgt : (selSorted u).head (selSorted_ne_nil hu) < a)
    (hlt : a < (selSorted u).getLast (selSorted_ne_nil hu)) :
    selSorted (a :: u) = selSorted u ∧ selRest (a :: u) = a :: selRest u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons b v =>
    have hs : selSorted (b :: v) ≠ [] := selSorted_ne_nil (cons_ne_nil b v)
    obtain ⟨h₀, t, h⟩ := exists_cons_of_ne_nil hs
    simp only [h, head_cons] at hgt
    have hnot₁ : ¬ a ≤ h₀ := not_le.mpr hgt
    have hnot₂ : ¬ (selSorted (b :: v)).getLast hs ≤ a := not_le.mpr hlt
    constructor
    · conv_lhs => unfold selSorted; dsimp only
      split
      · rename_i hempty
        exact absurd hempty hs
      · rename_i h₀' t' heq
        rw [h] at heq
        cases heq
        simp [hnot₁, hnot₂]
    · conv_lhs => unfold selRest; dsimp only
      split
      · rename_i hempty
        exact absurd hempty hs
      · rename_i h₀' t' heq
        rw [h] at heq
        cases heq
        simp [hnot₁, hnot₂]

private theorem head_le_of_sortedLE {s : List α} (hs : s ≠ []) (hsort : s.SortedLE) :
    ∀ x ∈ s, s.head hs ≤ x := by
  cases s with
  | nil => exact absurd rfl hs
  | cons y t =>
    intro x hx
    rcases mem_cons.mp hx with rfl | hxt
    · exact le_rfl
    · exact (sortedLE_cons.mp hsort).1 x hxt

/-- When `u ≠ []`, `(selSorted u).SortedLE`, `a ≤ (selSorted u).head`, and
`(selSorted u).getLast ≤ a`, every element of `selSorted u` equals `a`, so prepending and
appending `a` produce the same list. -/
theorem selSorted_cons_eq_append_of_eq_head_and_last {a : α} {u : List α} (hu : u ≠ [])
    (hsort : (selSorted u).SortedLE)
    (hh : a ≤ (selSorted u).head (selSorted_ne_nil hu))
    (hl : (selSorted u).getLast (selSorted_ne_nil hu) ≤ a) :
    a :: selSorted u = selSorted u ++ [a] := by
  have hs := selSorted_ne_nil hu
  have hhead_le : ∀ x ∈ selSorted u, (selSorted u).head hs ≤ x :=
    head_le_of_sortedLE hs hsort
  have hle_last : ∀ x ∈ selSorted u, x ≤ (selSorted u).getLast hs := by
    have hdrop : (selSorted u).dropLast ++ [(selSorted u).getLast hs] = selSorted u :=
      dropLast_concat_getLast hs
    intro x hx
    rw [← hdrop] at hx hsort
    rcases mem_append.mp hx with hxi | hxz
    · exact (sortedLE_concat.mp (by simpa [concat_eq_append] using hsort)).1 x hxi
    · rw [mem_singleton.mp hxz]
  have hall : ∀ x ∈ selSorted u, x = a := fun x hx ↦
    le_antisymm ((hle_last x hx).trans hl) (hh.trans (hhead_le x hx))
  have hrep : selSorted u = replicate (selSorted u).length a :=
    eq_replicate_iff.mpr ⟨rfl, hall⟩
  rw [hrep, ← replicate_succ, ← replicate_succ']

/-- `selSorted l` is always weakly increasing (`List.SortedLE`). -/
theorem selSorted_sortedLE : ∀ l : List α, (selSorted l).SortedLE
  | [] => sortedLE_nil
  | [a] => by simp [sortedLE_iff_pairwise]
  | a :: b :: u => by
    have ih : (selSorted (b :: u)).SortedLE := selSorted_sortedLE (b :: u)
    have hne : selSorted (b :: u) ≠ [] := selSorted_ne_nil (cons_ne_nil b u)
    rcases le_or_gt a ((selSorted (b :: u)).head hne) with hle | hgt
    · rw [(selSorted_selRest_cons_of_le_head (cons_ne_nil b u) hle).1, sortedLE_cons]
      refine ⟨?_, ih⟩
      intro x hx
      obtain ⟨h₀, t, h⟩ := exists_cons_of_ne_nil hne
      rw [h] at hx ih
      simp only [h, head_cons] at hle
      rcases mem_cons.mp hx with rfl | hxt
      · exact hle
      · exact hle.trans ((sortedLE_cons.mp ih).1 x hxt)
    · rcases le_or_gt ((selSorted (b :: u)).getLast hne) a with hlast | hlt
      · rw [(selSorted_selRest_cons_of_last_le_of_head_lt (cons_ne_nil b u) hgt hlast).1]
        have hconcat : (selSorted (b :: u) ++ [a]).SortedLE ↔
            (∀ x ∈ selSorted (b :: u), x ≤ a) ∧ (selSorted (b :: u)).SortedLE := by
          simpa [concat_eq_append] using (sortedLE_concat (l := selSorted (b :: u)) (a := a))
        rw [hconcat]
        refine ⟨?_, ih⟩
        have hdrop : (selSorted (b :: u)).dropLast ++ [(selSorted (b :: u)).getLast hne] =
            selSorted (b :: u) := dropLast_concat_getLast hne
        intro x hx
        rw [← hdrop] at hx ih
        rcases mem_append.mp hx with hxi | hxz
        · exact ((sortedLE_concat.mp (by simpa [concat_eq_append] using ih)).1 x hxi).trans hlast
        · rw [mem_singleton.mp hxz]; exact hlast
      · rw [(selSorted_selRest_cons_of_between (cons_ne_nil b u) hgt hlt).1]
        exact ih

/-- On a nonempty tail `u`, when `(selSorted u).getLast ≤ a`, `selSorted (a :: u)` appends `a`
and `selRest (a :: u) = selRest u`. -/
theorem selSorted_selRest_cons_of_last_le {a : α} {u : List α} (hu : u ≠ [])
    (hle : (selSorted u).getLast (selSorted_ne_nil hu) ≤ a) :
    selSorted (a :: u) = selSorted u ++ [a] ∧ selRest (a :: u) = selRest u := by
  rcases le_or_gt a ((selSorted u).head (selSorted_ne_nil hu)) with hhead | hgt
  · obtain ⟨hs, hr⟩ := selSorted_selRest_cons_of_le_head hu hhead
    exact ⟨hs.trans (selSorted_cons_eq_append_of_eq_head_and_last hu
      (selSorted_sortedLE u) hhead hle), hr⟩
  · exact selSorted_selRest_cons_of_last_le_of_head_lt hu hgt hle

/-- `selSorted l ++ selRest l` is a permutation of `l`. -/
theorem perm_selSorted_append_selRest : ∀ l : List α, selSorted l ++ selRest l ~ l
  | [] => Perm.refl []
  | [a] => Perm.refl [a]
  | a :: b :: u => by
    have ih : selSorted (b :: u) ++ selRest (b :: u) ~ b :: u :=
      perm_selSorted_append_selRest (b :: u)
    have hne : selSorted (b :: u) ≠ [] := selSorted_ne_nil (cons_ne_nil b u)
    rcases le_or_gt a ((selSorted (b :: u)).head hne) with hle | hgt
    · obtain ⟨hs, hr⟩ := selSorted_selRest_cons_of_le_head (cons_ne_nil b u) hle
      rw [hs, hr]
      simpa using ih.cons a
    · rcases le_or_gt ((selSorted (b :: u)).getLast hne) a with hlast | hlt
      · obtain ⟨hs, hr⟩ := selSorted_selRest_cons_of_last_le (cons_ne_nil b u) hlast
        rw [hs, hr]
        have h₁ : (selSorted (b :: u) ++ [a]) ++ selRest (b :: u) ~
            a :: (selSorted (b :: u) ++ selRest (b :: u)) := by
          rw [append_assoc]
          exact perm_middle
        exact h₁.trans (ih.cons a)
      · obtain ⟨hs, hr⟩ := selSorted_selRest_cons_of_between (cons_ne_nil b u) hgt hlt
        rw [hs, hr]
        exact perm_middle.trans (ih.cons a)

/-- Multiset conservation of the `(selSorted, selRest)` decomposition. -/
theorem selSorted_add_selRest_multiset (l : List α) :
    (selSorted l : Multiset α) + (selRest l : Multiset α) = (l : Multiset α) := by
  rw [Multiset.coe_add, Multiset.coe_eq_coe]
  exact perm_selSorted_append_selRest l

/-- For every nonempty list `l`, `(selRest l).length < l.length` (termination measure for
`patSort1`). -/
theorem selRest_length_lt {l : List α} (hl : l ≠ []) : (selRest l).length < l.length := by
  have hlen : (selSorted l).length + (selRest l).length = l.length := by
    simpa [length_append] using (perm_selSorted_append_selRest l).length_eq
  have hpos : 0 < (selSorted l).length := length_pos_of_ne_nil (selSorted_ne_nil hl)
  omega

/-- For every nonempty list `l`, `(selRest l : Multiset α) < (l : Multiset α)`. -/
theorem selRest_multiset_lt {l : List α} (hl : l ≠ []) :
    (selRest l : Multiset α) < (l : Multiset α) := by
  rw [← selSorted_add_selRest_multiset l]
  obtain ⟨b, t, hb⟩ := exists_cons_of_ne_nil (selSorted_ne_nil hl)
  rw [Multiset.lt_iff_cons_le]
  refine ⟨b, ?_⟩
  rw [hb, ← Multiset.cons_coe, Multiset.cons_add]
  exact Multiset.cons_le_cons b (Multiset.le_add_left _ _)

end SelSortedRest

section PatSort1

variable {α : Type*} [LinearOrder α]

/-- Straightforward bilateral patience sort (`PatSort1`) over `[LinearOrder α]`. -/
def patSort1 : List α → List α
  | [] => []
  | a :: u =>
    have : (selRest (a :: u)).length < (a :: u).length :=
      selRest_length_lt (cons_ne_nil a u)
    patMerge (patSort1 (selRest (a :: u))) (selSorted (a :: u))
termination_by l => l.length

/-- Base case: `patSort1 [] = []`. -/
@[simp, grind =]
theorem patSort1_nil : patSort1 ([] : List α) = [] := by
  rw [patSort1]

/-- Recursive unfolding equation for `patSort1` on a nonempty list `a :: u`. -/
theorem patSort1_cons (a : α) (u : List α) :
    patSort1 (a :: u) = patMerge (patSort1 (selRest (a :: u))) (selSorted (a :: u)) := by
  rw [patSort1]

/-- `patSort1 l` is a permutation of `l`. -/
theorem perm_patSort1 (l : List α) : patSort1 l ~ l := by
  fun_induction patSort1 l with
  | case1 => exact Perm.refl []
  | case2 a u hlt ih =>
    have h₁ : patMerge (patSort1 (selRest (a :: u))) (selSorted (a :: u)) ~
        patSort1 (selRest (a :: u)) ++ selSorted (a :: u) :=
      perm_patMerge _ _
    have h₂ : patSort1 (selRest (a :: u)) ++ selSorted (a :: u) ~
        selRest (a :: u) ++ selSorted (a :: u) :=
      ih.append_right _
    have h₃ : selRest (a :: u) ++ selSorted (a :: u) ~ selSorted (a :: u) ++ selRest (a :: u) :=
      perm_append_comm
    exact (h₁.trans (h₂.trans h₃)).trans (perm_selSorted_append_selRest (a :: u))

/-- Multiset preservation of `patSort1` (`PatSort1-Preserves`). -/
theorem patSort1_multiset (l : List α) : (patSort1 l : Multiset α) = (l : Multiset α) :=
  Multiset.coe_eq_coe.mpr (perm_patSort1 l)

/-- `patSort1 l` is weakly increasing (`PatSort1-Sorted`). -/
theorem patSort1_sortedLE (l : List α) : (patSort1 l).SortedLE := by
  fun_induction patSort1 l with
  | case1 => exact sortedLE_nil
  | case2 a u hlt ih =>
    exact patMerge_sortedLE ih (selSorted_sortedLE (a :: u))

/-- Combined correctness certificate: `patSort1` is a sorting algorithm. -/
theorem patSort1_isSortingAlgorithm [BEq α] [LawfulBEq α] :
    IsSortingAlgorithm (patSort1 (α := α)) := fun l ↦
  ⟨patPermutation_iff_perm.mpr (perm_patSort1 l),
    patIsSorted_iff_sortedLE.mpr (patSort1_sortedLE l)⟩

end PatSort1

end List
