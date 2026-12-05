module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Isabela Drămnesc, Tudor Jebelean, Sorin Stratulat, "Certification of Bilateral Patience Sort in
Theorema and Rocq", arXiv:2609.34889 (EPTCS 452, 2026, pp. 138-157, DOI: 10.4204/EPTCS.452.10),
https://arxiv.org/abs/2609.34889. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_34889.PatSort1
public import Papers.arxiv_2609_34889.PatSplitAndSort2

import Mathlib.Data.List.Perm.Basic

/-!
# Tail-Recursive Bilateral Patience Sort (`PatJoin` and `PatSort3`) and Equivalence

This module formalizes the tail-recursive sorting algorithm `PatSort3` and its helpers `PatJoin`
and `PatMix` from Section 2.4 (Definitions 5 and 6) and Section 3.3.2, proves all Theorema and
Rocq certification statements (`PatJoin-correct`, `permutation_PatJoin`, `sorted_PatJoin`,
`PatSort3_permutation`, `PatSort3_is_sorted`, `PatSort3_is_correct`), proves extensional equality
of all three algorithms (`patSort1 = patSort2 = patSort3`) on every `[LinearOrder α]`, and gives
concrete non-degenerate witnesses on `List ℕ`.

## Main declarations

- `List.patJoin`, `List.patMix`, `List.patSort3`: tail-recursive bilateral patience sort
  (Definitions 5–6 and Section 3.3.2).
- `List.patJoin_correct`: Theorema correctness lemma (`PatJoin-correct`, Lemma 5).
- `List.patPermutation_patJoin`, `List.patIsSorted_patJoin`: Rocq lemmas (`permutation_PatJoin`,
  `sorted_PatJoin`).
- `List.patSort3_correct`, `List.patSort3_patPermutation`, `List.patSort3_patIsSorted`,
  `List.patSort3_isSortingAlgorithm`: Theorema and Rocq correctness certificates
  (`PatSort3_is_correct`).
- `List.patSort1_eq_patSort2`, `List.patSort2_eq_patSort3`, `List.patSort1_eq_patSort3`:
  extensional equivalence of all three bilateral patience sort algorithms.
- Concrete execution witnesses on `List ℕ` confirming non-vacuity and exact output behaviour.

## Source correspondence

- `main.tex`:
  - Section 2.4, Definition 5 (, lines 428–436) and Section 3.3.2
    (line 867): `List.patSort3`.
  - Section 2.4, Definition 6 (, lines 438–450) and Section 3.3.2
    (lines 827–852): `List.patJoin`, `List.patMix`.
  - Section 3.2.2 (`PatJoin-correct`, lines 636–644): `List.patJoin_correct`.
  - Section 3.3.2 (`permutation_PatJoin`, `sorted_PatJoin`, `PatSort3_permutation`,
    `PatSort3_is_sorted`, lines 857–877): `List.patPermutation_patJoin`,
    `List.patIsSorted_patJoin`, `List.patSort3_patPermutation`, `List.patSort3_patIsSorted`.
  - Appendix A (`PatSort3_is_correct`, line 1047): `List.patSort3_isSortingAlgorithm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace List

section PatSort3

variable {α : Type*} [LinearOrder α]

/-- Tail-recursive bilateral patience join (`PatJoin`) over `[LinearOrder α]`.
Maintains an accumulating list `x` and an unconsumed input list, repeatedly extracting a run
via `patSplit`, merging it into `x`, and continuing on the strictly shorter remainder. -/
def patJoin (x : List α) : List α → List α
  | [] => x
  | [a] => patMerge x [a]
  | a :: b :: y =>
    if a ≤ b then
      let p := patSplit a b y [] []
      have : p.2.length < (a :: b :: y).length := patSplit_snd_length_lt a b y
      patJoin (patMerge x p.1) p.2
    else
      let p := patSplit b a y [] []
      have : p.2.length < (a :: b :: y).length := by
        simpa [length_cons] using patSplit_snd_length_lt b a y
      patJoin (patMerge x p.1) p.2
termination_by l => l.length

/-- Combination helper (`PatMix`) for `patJoin`: merges `p.1` into `x` and recurses on `p.2`. -/
def patMix (x : List α) (p : List α × List α) : List α :=
  patJoin (patMerge x p.1) p.2

/-- Unfolding equation for `patMix` on a pair `(u, v)`. -/
@[simp, grind =]
theorem patMix_mk (x u v : List α) : patMix x (u, v) = patJoin (patMerge x u) v := rfl

/-- Base equation for `patJoin`: `patJoin x [] = x`. -/
@[simp, grind =]
theorem patJoin_nil (x : List α) : patJoin x [] = x := by
  rw [patJoin]

/-- Singleton equation for `patJoin`: `patJoin x [a] = patMerge x [a]`. -/
@[simp, grind =]
theorem patJoin_singleton (x : List α) (a : α) : patJoin x [a] = patMerge x [a] := by
  rw [patJoin]

/-- Recursive equation for `patJoin` on `a :: b :: y` when `a ≤ b`. -/
theorem patJoin_cons_cons_of_le (x : List α) {a b : α} (y : List α) (h : a ≤ b) :
    patJoin x (a :: b :: y) = patMix x (patSplit a b y [] []) := by
  rw [patJoin]
  simp [patMix, h]

/-- Recursive equation for `patJoin` on `a :: b :: y` when `b < a`. -/
theorem patJoin_cons_cons_of_gt (x : List α) {a b : α} (y : List α) (h : b < a) :
    patJoin x (a :: b :: y) = patMix x (patSplit b a y [] []) := by
  have hnot : ¬ a ≤ b := not_le.mpr h
  rw [patJoin]
  simp [patMix, hnot]

/-- Tail-recursive bilateral patience sort (`PatSort3`) over `[LinearOrder α]`. -/
def patSort3 (l : List α) : List α :=
  patJoin [] l

/-- Unfolding equation for `patSort3`. -/
theorem patSort3_def (l : List α) : patSort3 l = patJoin [] l := rfl

/-- Base case: `patSort3 [] = []`. -/
@[simp, grind =]
theorem patSort3_nil : patSort3 ([] : List α) = [] := by
  simp [patSort3]

/-- Singleton case: `patSort3 [a] = [a]`. -/
@[simp, grind =]
theorem patSort3_singleton (a : α) : patSort3 [a] = [a] := by
  simp [patSort3]

/-- Permutation preservation of `patJoin`: `patJoin u v ~ u ++ v` without any sortedness assumption
on `u`. -/
theorem perm_patJoin (u v : List α) : patJoin u v ~ u ++ v := by
  fun_induction patJoin u v with
  | case1 x => simp
  | case2 x a => exact perm_patMerge x [a]
  | case3 x a b y hab p hlt ih =>
    have h₁ : patMerge x p.1 ++ p.2 ~ (x ++ p.1) ++ p.2 :=
      (perm_patMerge x p.1).append_right p.2
    have h₂ : (x ++ p.1) ++ p.2 ~ x ++ (p.1 ++ p.2) := by
      simp [append_assoc]
    have h₃ : p.1 ++ p.2 ~ a :: b :: y := by
      simpa using (patSplit_perm a b y [] []).symm
    exact ih.trans (h₁.trans (h₂.trans (h₃.append_left x)))
  | case4 x a b y hnot p hlt ih =>
    have h₁ : patMerge x p.1 ++ p.2 ~ (x ++ p.1) ++ p.2 :=
      (perm_patMerge x p.1).append_right p.2
    have h₂ : (x ++ p.1) ++ p.2 ~ x ++ (p.1 ++ p.2) := by
      simp [append_assoc]
    have h₃ : p.1 ++ p.2 ~ b :: a :: y := by
      simpa using (patSplit_perm b a y [] []).symm
    have h₄ : b :: a :: y ~ a :: b :: y := Perm.swap a b y
    exact ih.trans (h₁.trans (h₂.trans ((h₃.trans h₄).append_left x)))

/-- `PatPermutation` preservation of `patJoin` (`permutation_PatJoin`). -/
theorem patPermutation_patJoin [BEq α] [LawfulBEq α] (u v : List α) :
    PatPermutation (patJoin u v) (u ++ v) :=
  patPermutation_iff_perm.mpr (perm_patJoin u v)

/-- Multiset preservation of `patJoin`. -/
theorem patJoin_multiset (x z : List α) :
    (patJoin x z : Multiset α) = (x : Multiset α) + (z : Multiset α) := by
  rw [Multiset.coe_add, Multiset.coe_eq_coe]
  exact perm_patJoin x z

/-- Sortedness preservation of `patJoin`: if `u` is weakly increasing then `patJoin u v` is weakly
increasing. -/
theorem patJoin_sortedLE {u : List α} (v : List α) (hu : u.SortedLE) :
    (patJoin u v).SortedLE := by
  fun_induction patJoin u v with
  | case1 x => exact hu
  | case2 x a => exact patMerge_sortedLE hu (by simp [sortedLE_iff_pairwise])
  | case3 x a b y hab p hlt ih =>
    obtain ⟨u', v', heq, hsu', _, _⟩ := patSplit_correct a b y hab
    have hp₁ : p.1 = u' := congrArg Prod.fst heq
    rw [hp₁] at ih ⊢
    exact ih (patMerge_sortedLE hu hsu')
  | case4 x a b y hnot p hlt ih =>
    have hba : b ≤ a := le_of_not_ge hnot
    obtain ⟨u', v', heq, hsu', _, _⟩ := patSplit_correct b a y hba
    have hp₁ : p.1 = u' := congrArg Prod.fst heq
    rw [hp₁] at ih ⊢
    exact ih (patMerge_sortedLE hu hsu')

/-- Inductive sortedness preservation of `patJoin` (`sorted_PatJoin`). -/
theorem patIsSorted_patJoin {u : List α} (v : List α) (hu : PatIsSorted u) :
    PatIsSorted (patJoin u v) :=
  patIsSorted_iff_sortedLE.mpr (patJoin_sortedLE v (patIsSorted_iff_sortedLE.mp hu))

/-- Combined sortedness and multiset correctness of `patJoin` (`PatJoin-correct`). -/
theorem patJoin_correct {x : List α} (z : List α) (hx : x.SortedLE) :
    (patJoin x z).SortedLE ∧ (patJoin x z : Multiset α) = (x : Multiset α) + (z : Multiset α) :=
  ⟨patJoin_sortedLE z hx, patJoin_multiset x z⟩

/-- `patSort3 l` is a permutation of `l`. -/
theorem perm_patSort3 (l : List α) : patSort3 l ~ l := by
  simpa [patSort3] using perm_patJoin [] l

/-- Multiset preservation of `patSort3`. -/
theorem patSort3_multiset (l : List α) : (patSort3 l : Multiset α) = (l : Multiset α) :=
  Multiset.coe_eq_coe.mpr (perm_patSort3 l)

/-- `patSort3 l` is weakly increasing. -/
theorem patSort3_sortedLE (l : List α) : (patSort3 l).SortedLE :=
  patJoin_sortedLE l sortedLE_nil

/-- Combined sortedness and multiset preservation for `patSort3`: output is weakly increasing and
preserves the input multiset. -/
theorem patSort3_correct (l : List α) :
    (patSort3 l).SortedLE ∧ (patSort3 l : Multiset α) = (l : Multiset α) :=
  ⟨patSort3_sortedLE l, patSort3_multiset l⟩

/-- `PatPermutation` preservation of `patSort3` (`PatSort3_permutation`). -/
theorem patSort3_patPermutation [BEq α] [LawfulBEq α] (l : List α) :
    PatPermutation (patSort3 l) l :=
  patPermutation_iff_perm.mpr (perm_patSort3 l)

/-- Inductive sortedness of `patSort3` (`PatSort3_is_sorted`). -/
theorem patSort3_patIsSorted (l : List α) : PatIsSorted (patSort3 l) :=
  patIsSorted_iff_sortedLE.mpr (patSort3_sortedLE l)

/-- Main correctness certificate: `patSort3` is a sorting algorithm (`PatSort3_is_correct`). -/
theorem patSort3_isSortingAlgorithm [BEq α] [LawfulBEq α] :
    IsSortingAlgorithm (patSort3 (α := α)) := fun l ↦
  ⟨patSort3_patPermutation l, patSort3_patIsSorted l⟩

end PatSort3

section EquivalenceAndWitnesses

variable {α : Type*} [LinearOrder α]

/-- All three bilateral patience sort algorithms agree extensionally: `patSort1 l = patSort2 l`. -/
theorem patSort1_eq_patSort2 (l : List α) : patSort1 l = patSort2 l :=
  ((perm_patSort1 l).trans (perm_patSort2 l).symm).eq_of_sortedLE
    (patSort1_sortedLE l) (patSort2_sortedLE l)

/-- Extensional equality `patSort2 l = patSort3 l`. -/
theorem patSort2_eq_patSort3 (l : List α) : patSort2 l = patSort3 l :=
  ((perm_patSort2 l).trans (perm_patSort3 l).symm).eq_of_sortedLE
    (patSort2_sortedLE l) (patSort3_sortedLE l)

/-- Extensional equality `patSort1 l = patSort3 l`. -/
theorem patSort1_eq_patSort3 (l : List α) : patSort1 l = patSort3 l :=
  (patSort1_eq_patSort2 l).trans (patSort2_eq_patSort3 l)

/-- Concrete non-degenerate evaluation witness for `patSort1`, `patSort2`, and `patSort3` on a
list with duplicates and unsorted inversions. -/
theorem patSort_nat_witness :
    patSort1 [3, 4, 3, 2, 1, 2, 4, 1, 5] = [1, 1, 2, 2, 3, 3, 4, 4, 5] ∧
    patSort2 [3, 4, 3, 2, 1, 2, 4, 1, 5] = [1, 1, 2, 2, 3, 3, 4, 4, 5] ∧
    patSort3 [3, 4, 3, 2, 1, 2, 4, 1, 5] = [1, 1, 2, 2, 3, 3, 4, 4, 5] := by
  have h1 : patSort1 [3, 4, 3, 2, 1, 2, 4, 1, 5] = [1, 1, 2, 2, 3, 3, 4, 4, 5] := by
    have hperm : patSort1 [3, 4, 3, 2, 1, 2, 4, 1, 5] ~ [1, 1, 2, 2, 3, 3, 4, 4, 5] :=
      (perm_patSort1 _).trans (by decide)
    exact hperm.eq_of_sortedLE (patSort1_sortedLE _) (by decide)
  exact ⟨h1, (patSort1_eq_patSort2 _).symm.trans h1, (patSort1_eq_patSort3 _).symm.trans h1⟩

/-- Concrete non-degenerate evaluation witness for `patSplit` directly by computation. -/
theorem patSplit_nat_witness :
    patSplit (3 : ℕ) 4 [3, 2, 1, 2, 4, 1, 5] [] [] = ([1, 1, 2, 3, 3, 4, 4, 5], [2]) := by
  decide

/-- Concrete non-degenerate evaluation witness for `selSorted` and `selRest` by computation. -/
theorem selSorted_selRest_nat_witness :
    selSorted ([3, 4, 3, 2, 1, 2, 4, 1, 5] : List ℕ) = [1, 1, 5] ∧
    selRest ([3, 4, 3, 2, 1, 2, 4, 1, 5] : List ℕ) = [3, 4, 3, 2, 2, 4] := by
  decide

end EquivalenceAndWitnesses

end List
