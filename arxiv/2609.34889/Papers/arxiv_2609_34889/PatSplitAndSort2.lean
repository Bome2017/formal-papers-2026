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
# Tail-Recursive Split (`PatSplit`) and `PatSort2`

This module formalizes the tail-recursive bilateral split function `PatSplit` (Definition 3 and
Section 3.3.2), the intermediate sorting algorithm `PatSort2` with `PatComb` (Definition 4),
their invariants and correctness lemmas from Section 3.2.2 (`PatSplit-Invariant`,
`PatSplit-correct`, `PatSort2-correct`), and the Rocq split lemmas from Appendix A
(`PatSplit_sorted`, `PatSplit_A_notempty`, `PatSplit_permutation`) of Drămnesc, Jebelean, and
Stratulat (*Certification of Bilateral Patience Sort in Theorema and Rocq*, `arXiv:2609.34889`).

## Main declarations

- `List.patSplit`: tail-recursive bilateral split accumulating a sorted list with endpoints
  `a ≤ b` and a remainder list (`PatSplit`, Definition 3).
- `List.patSplit_fst_ne_nil`, `List.patSplit_fst_sortedLE`, `List.patSplit_perm`,
  `List.patSplit_snd_length_le`: structural invariants of `patSplit`.
- `List.patSplit_invariant`: existential Theorema invariant (`PatSplit-Invariant`, Lemma 4).
- `List.patSplit_correct`: existential Theorema correctness (`PatSplit-correct`, Lemma 3).
- `List.patSplit_patIsSorted`, `List.patSplit_fst_ne_nil`, `List.patSplit_patPermutation`:
  Appendix A Rocq lemmas (`PatSplit_sorted`, `PatSplit_A_notempty`, `PatSplit_permutation`).
- `List.patComb`, `List.patSort2`: bilateral patience sort with tail-recursive split (`PatComb`,
  `PatSort2`, Definition 4).
- `List.patSort2_correct`: combined sortedness and multiset preservation (`PatSort2-correct`).
- `List.patSort2_isSortingAlgorithm`: combined `IsSortingAlgorithm` certificate for `patSort2`.

## Source correspondence

- `main.tex`:
  - Section 2.3, Definition 3 (, lines 372–385) and
    Section 3.3.2 (lines 767–783): `List.patSplit`.
  - Section 2.3, Definition 4 (, lines 406–418):
    `List.patComb`, `List.patSort2`.
  - Section 3.2.2 (`PatSort2-correct`, line 585): `List.patSort2_correct`.
  - Section 3.2.2 (`PatSplit-correct`, , lines 594–609):
    `List.patSplit_correct`.
  - Section 3.2.2 (`PatSplit-Invariant`, , lines 613–629):
    `List.patSplit_invariant`.
  - Appendix A (`PatSplit_sorted`, `PatSplit_A_notempty`, `PatSplit_permutation`,
    lines 1036–1044): `List.patSplit_patIsSorted`, `List.patSplit_fst_ne_nil`,
    `List.patSplit_patPermutation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace List

section PatSplit

variable {α : Type*} [LinearOrder α]

/-- Tail-recursive bilateral split (`PatSplit`) over `[LinearOrder α]`.
Maintains endpoints `a, b`, unconsumed input `l`, interior accumulator `y`, and remainder
accumulator `z`. When `l = []`, it returns `((a :: y) ++ [b], z)`. -/
def patSplit (a b : α) : List α → List α → List α → List α × List α
  | [], y, z => ((a :: y) ++ [b], z)
  | c :: x, y, z =>
    if c ≤ a then
      patSplit c b x (a :: y) z
    else if b ≤ c then
      patSplit a c x (y ++ [b]) z
    else
      patSplit a b x y (c :: z)

/-- Base equation for `patSplit` when the input list is empty. -/
@[simp, grind =]
theorem patSplit_nil (a b : α) (y z : List α) :
    patSplit a b [] y z = ((a :: y) ++ [b], z) := rfl

/-- Recursive equation for `patSplit` on `c :: x` when `c ≤ a`. -/
theorem patSplit_cons_of_le_left {a b c : α} (x y z : List α) (h : c ≤ a) :
    patSplit a b (c :: x) y z = patSplit c b x (a :: y) z := by
  simp [patSplit, h]

/-- Recursive equation for `patSplit` on `c :: x` when `a < c` and `b ≤ c`. -/
theorem patSplit_cons_of_right_le {a b c : α} (x y z : List α) (hgt : a < c) (hle : b ≤ c) :
    patSplit a b (c :: x) y z = patSplit a c x (y ++ [b]) z := by
  have hnot : ¬ c ≤ a := not_le.mpr hgt
  simp [patSplit, hnot, hle]

/-- Recursive equation for `patSplit` on `c :: x` when `a < c` and `c < b`. -/
theorem patSplit_cons_of_between {a b c : α} (x y z : List α) (hgt : a < c) (hlt : c < b) :
    patSplit a b (c :: x) y z = patSplit a b x y (c :: z) := by
  have hnot₁ : ¬ c ≤ a := not_le.mpr hgt
  have hnot₂ : ¬ b ≤ c := not_le.mpr hlt
  simp [patSplit, hnot₁, hnot₂]

/-- The first component returned by `patSplit` is always nonempty (`PatSplit_A_notempty`). -/
theorem patSplit_fst_ne_nil (a b : α) (l y z : List α) :
    (patSplit a b l y z).1 ≠ [] := by
  induction l generalizing a b y z with
  | nil => simp
  | cons c x ih =>
    unfold patSplit
    split_ifs <;> exact ih _ _ _ _

/-- Permutation invariant of `patSplit`: `((a :: b :: l) ++ y) ++ z` is a permutation of
`(patSplit a b l y z).1 ++ (patSplit a b l y z).2`. -/
theorem patSplit_perm (a b : α) (l y z : List α) :
    ((a :: b :: l) ++ y) ++ z ~ (patSplit a b l y z).1 ++ (patSplit a b l y z).2 := by
  induction l generalizing a b y z with
  | nil =>
    simp only [patSplit_nil, cons_append, nil_append, append_assoc]
    have h₁ : b :: y ++ z ~ y ++ b :: z := perm_middle.symm
    simpa [append_assoc] using h₁.cons a
  | cons c x ih =>
    unfold patSplit
    split_ifs
    · have hstep : ((a :: b :: c :: x) ++ y) ++ z ~ ((c :: b :: x) ++ (a :: y)) ++ z := by
        simp only [cons_append, append_assoc]
        have h₁ : a :: b :: c :: (x ++ y ++ z) ~ c :: b :: a :: (x ++ y ++ z) := by
          calc a :: b :: c :: (x ++ y ++ z)
              ~ b :: a :: c :: (x ++ y ++ z) := Perm.swap b a _
            _ ~ b :: c :: a :: (x ++ y ++ z) := (Perm.swap c a _).cons b
            _ ~ c :: b :: a :: (x ++ y ++ z) := Perm.swap c b _
        have h₂ : a :: (x ++ y ++ z) ~ x ++ a :: (y ++ z) := by
          simpa [append_assoc] using (perm_middle (l₁ := x) (l₂ := y ++ z) (a := a)).symm
        simpa [append_assoc] using h₁.trans ((h₂.cons b).cons c)
      exact hstep.trans (ih c b (a :: y) z)
    · have hstep : ((a :: b :: c :: x) ++ y) ++ z ~ ((a :: c :: x) ++ (y ++ [b])) ++ z := by
        simp only [cons_append, append_assoc]
        have h₁ : b :: c :: (x ++ (y ++ z)) ~ c :: b :: (x ++ (y ++ z)) := Perm.swap c b _
        have h₂ : b :: (x ++ (y ++ z)) ~ (x ++ y) ++ b :: z := by
          simpa [append_assoc] using (perm_middle (l₁ := x ++ y) (l₂ := z) (a := b)).symm
        exact ((h₁.trans (h₂.cons c)).cons a).trans (by simp [append_assoc])
      exact hstep.trans (ih a c (y ++ [b]) z)
    · have hstep : ((a :: b :: c :: x) ++ y) ++ z ~ ((a :: b :: x) ++ y) ++ (c :: z) := by
        simp only [cons_append, append_assoc]
        have h₁ : c :: (x ++ (y ++ z)) ~ (x ++ y) ++ c :: z := by
          simpa [append_assoc] using (perm_middle (l₁ := x ++ y) (l₂ := z) (a := c)).symm
        exact ((h₁.cons b).cons a).trans (by simp [append_assoc])
      exact hstep.trans (ih a b y (c :: z))

/-- `PatPermutation` invariant of `patSplit` (`PatSplit_permutation`). -/
theorem patSplit_patPermutation [BEq α] [LawfulBEq α] (a b : α) (l y z : List α) :
    PatPermutation (((a :: b :: l) ++ y) ++ z)
      ((patSplit a b l y z).1 ++ (patSplit a b l y z).2) :=
  patPermutation_iff_perm.mpr (patSplit_perm a b l y z)

/-- Sortedness invariant of `patSplit`: if `(a :: y) ++ [b]` is weakly increasing, then the first
component returned by `patSplit a b l y z` is weakly increasing. -/
theorem patSplit_fst_sortedLE (a b : α) (l y z : List α) (hsort : ((a :: y) ++ [b]).SortedLE) :
    (patSplit a b l y z).1.SortedLE := by
  induction l generalizing a b y z with
  | nil => exact hsort
  | cons c x ih =>
    unfold patSplit
    split_ifs with hca hbc
    · apply ih c b (a :: y) z
      rw [cons_append, sortedLE_cons]
      refine ⟨?_, hsort⟩
      intro u hu
      rcases mem_cons.mp hu with rfl | hu'
      · exact hca
      · exact hca.trans ((sortedLE_cons.mp hsort).1 u hu')
    · apply ih a c (y ++ [b]) z
      have hconcat : ((a :: (y ++ [b])) ++ [c]).SortedLE ↔
          (∀ u ∈ (a :: y) ++ [b], u ≤ c) ∧ ((a :: y) ++ [b]).SortedLE := by
        simpa [cons_append, append_assoc, concat_eq_append] using
          (sortedLE_concat (l := (a :: y) ++ [b]) (a := c))
      rw [hconcat]
      refine ⟨?_, hsort⟩
      have hle_b : ∀ u ∈ a :: y, u ≤ b :=
        (sortedLE_concat.mp (by simpa [concat_eq_append] using hsort)).1
      intro u hu
      rcases mem_append.mp hu with huy | hub
      · exact (hle_b u huy).trans hbc
      · rw [mem_singleton.mp hub]; exact hbc
    · exact ih a b y (c :: z) hsort

/-- Under `((a :: y) ++ [b]).SortedLE`, the right-extension update for `b ≤ c` holds even
without `a < c` (when `c ≤ a`, one has `c = a = b` and every element of `y` equals `a`). -/
theorem patSplit_cons_of_right_le_of_sortedLE {a b c : α} (x y z : List α)
    (hsort : ((a :: y) ++ [b]).SortedLE) (hle : b ≤ c) :
    patSplit a b (c :: x) y z = patSplit a c x (y ++ [b]) z := by
  rcases lt_or_ge a c with hgt | hca
  · exact patSplit_cons_of_right_le x y z hgt hle
  · have hsort_cons : (a :: (y ++ [b])).SortedLE := by simpa [cons_append] using hsort
    have hsort_cat : ((a :: y).concat b).SortedLE := by simpa [concat_eq_append] using hsort
    have hab : a ≤ b := (sortedLE_concat.mp hsort_cat).1 a mem_cons_self
    have hca_eq : c = a := le_antisymm hca (hab.trans hle)
    have hbc_eq : b = c := le_antisymm hle (hca.trans hab)
    have hba_eq : b = a := hbc_eq.trans hca_eq
    have hy_all : ∀ u ∈ y, u = a := by
      have ha_le : ∀ u ∈ y, a ≤ u := fun u hu ↦
        (sortedLE_cons.mp hsort_cons).1 u (mem_append_left [b] hu)
      have hle_b : ∀ u ∈ y, u ≤ b := fun u hu ↦
        (sortedLE_concat.mp hsort_cat).1 u (mem_cons_of_mem a hu)
      exact fun u hu ↦ le_antisymm ((hle_b u hu).trans hba_eq.le) (ha_le u hu)
    have hy_rep : y = replicate y.length a := eq_replicate_iff.mpr ⟨rfl, hy_all⟩
    have hcons_eq : a :: y = y ++ [b] := by
      rw [hy_rep, hba_eq, ← replicate_succ, ← replicate_succ']
    rw [patSplit_cons_of_le_left x y z hca, hcons_eq, hca_eq, hba_eq]

/-- Inductive sortedness invariant of `patSplit` (`PatSplit_sorted`):
`PatIsSorted ((a :: l₁) ++ [b])` implies `PatIsSorted (patSplit a b l l₁ l₂).1` (note `a ≤ b`
follows automatically from the sortedness hypothesis). -/
theorem patSplit_patIsSorted (a b : α) (l l₁ l₂ : List α)
    (hsort : PatIsSorted ((a :: l₁) ++ [b])) :
    PatIsSorted (patSplit a b l l₁ l₂).1 :=
  patIsSorted_iff_sortedLE.mpr
    (patSplit_fst_sortedLE a b l l₁ l₂ (patIsSorted_iff_sortedLE.mp hsort))

/-- Length bound on the remainder returned by `patSplit`:
`(patSplit a b l y z).2.length ≤ l.length + z.length`. -/
theorem patSplit_snd_length_le (a b : α) (l y z : List α) :
    (patSplit a b l y z).2.length ≤ l.length + z.length := by
  have hfst : 2 + y.length ≤ (patSplit a b l y z).1.length := by
    induction l generalizing a b y z with
    | nil => simp; omega
    | cons c x ih =>
      unfold patSplit
      split_ifs
      · have h := ih c b (a :: y) z
        simp only [length_cons] at h
        omega
      · have h := ih a c (y ++ [b]) z
        simp only [length_append, length_cons, length_nil] at h
        omega
      · exact ih a b y (c :: z)
  have hperm := (patSplit_perm a b l y z).length_eq
  simp only [length_append, length_cons] at hperm
  omega

/-- Strict length decrease on the remainder when starting from `z = []`:
`(patSplit a b l [] []).2.length < (a :: b :: l).length`. -/
theorem patSplit_snd_length_lt (a b : α) (l : List α) :
    (patSplit a b l [] []).2.length < (a :: b :: l).length := by
  have hle := patSplit_snd_length_le a b l [] []
  simp only [length_nil, Nat.add_zero] at hle
  simp only [length_cons]
  omega

/-- Existential sortedness and multiset invariant of `patSplit` (`PatSplit-Invariant`). -/
theorem patSplit_invariant (x : List α) (a b : α) (y z : List α)
    (hsort : ((a :: y) ++ [b]).SortedLE) :
    ∃ u v : List α,
      patSplit a b x y z = (u, v) ∧ u.SortedLE ∧ u ≠ [] ∧
        ((a :: b :: x : List α) : Multiset α) + (y : Multiset α) + (z : Multiset α) =
          (u : Multiset α) + (v : Multiset α) := by
  refine ⟨(patSplit a b x y z).1, (patSplit a b x y z).2, Prod.mk.eta.symm,
    patSplit_fst_sortedLE a b x y z hsort, patSplit_fst_ne_nil a b x y z, ?_⟩
  rw [Multiset.coe_add, Multiset.coe_add, Multiset.coe_add, Multiset.coe_eq_coe]
  exact patSplit_perm a b x y z

/-- Existential correctness of `patSplit` initialized with empty accumulators
(`PatSplit-correct`). -/
theorem patSplit_correct (a b : α) (x : List α) (hab : a ≤ b) :
    ∃ u v : List α,
      patSplit a b x [] [] = (u, v) ∧ u.SortedLE ∧ u ≠ [] ∧
        ((a :: b :: x : List α) : Multiset α) = (u : Multiset α) + (v : Multiset α) := by
  have hsort : ((a :: ([] : List α)) ++ [b]).SortedLE := by
    simp [sortedLE_iff_pairwise, hab]
  obtain ⟨u, v, heq, hsu, hne, hms⟩ := patSplit_invariant x a b [] [] hsort
  refine ⟨u, v, heq, hsu, hne, ?_⟩
  simpa using hms

/-- Strict multiset inclusion of the remainder `v` produced by `patSplit a b x [] []` in
`a :: b :: x`. -/
theorem patSplit_snd_multiset_lt (a b : α) (x : List α) :
    ((patSplit a b x [] []).2 : Multiset α) < ((a :: b :: x : List α) : Multiset α) := by
  have hperm : ((a :: b :: x : List α) : Multiset α) =
      ((patSplit a b x [] []).1 : Multiset α) + ((patSplit a b x [] []).2 : Multiset α) := by
    rw [Multiset.coe_add, Multiset.coe_eq_coe]
    simpa using patSplit_perm a b x [] []
  rw [hperm]
  obtain ⟨c, t, hc⟩ := exists_cons_of_ne_nil (patSplit_fst_ne_nil a b x [] [])
  rw [Multiset.lt_iff_cons_le]
  refine ⟨c, ?_⟩
  rw [hc, ← Multiset.cons_coe, Multiset.cons_add]
  exact Multiset.cons_le_cons c (Multiset.le_add_left _ _)

end PatSplit

section PatSort2

variable {α : Type*} [LinearOrder α]

/-- Bilateral patience sort using the tail-recursive split `patSplit` (`PatSort2`). -/
def patSort2 : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: x =>
    if a ≤ b then
      let p := patSplit a b x [] []
      have : p.2.length < (a :: b :: x).length := patSplit_snd_length_lt a b x
      patMerge p.1 (patSort2 p.2)
    else
      let p := patSplit b a x [] []
      have : p.2.length < (a :: b :: x).length := by
        simpa [length_cons] using patSplit_snd_length_lt b a x
      patMerge p.1 (patSort2 p.2)
termination_by l => l.length

/-- Combination helper (`PatComb`) for `patSort2`: merges `p.1` with `patSort2 p.2`. -/
def patComb (p : List α × List α) : List α :=
  patMerge p.1 (patSort2 p.2)

/-- Unfolding equation for `patComb` on a pair `(u, v)`. -/
@[simp, grind =]
theorem patComb_mk (u v : List α) : patComb (u, v) = patMerge u (patSort2 v) := rfl

/-- Base case: `patSort2 [] = []`. -/
@[simp, grind =]
theorem patSort2_nil : patSort2 ([] : List α) = [] := by
  rw [patSort2]

/-- Singleton case: `patSort2 [a] = [a]`. -/
@[simp, grind =]
theorem patSort2_singleton (a : α) : patSort2 [a] = [a] := by
  rw [patSort2]

/-- Recursive equation for `patSort2` on `a :: b :: x` when `a ≤ b`. -/
theorem patSort2_cons_cons_of_le {a b : α} (x : List α) (h : a ≤ b) :
    patSort2 (a :: b :: x) = patComb (patSplit a b x [] []) := by
  rw [patSort2]
  simp [patComb, h]

/-- Recursive equation for `patSort2` on `a :: b :: x` when `¬ a ≤ b`. -/
theorem patSort2_cons_cons_of_not_le {a b : α} (x : List α) (h : ¬ a ≤ b) :
    patSort2 (a :: b :: x) = patComb (patSplit b a x [] []) := by
  rw [patSort2]
  simp [patComb, h]

/-- Combined correctness theorem for `patSort2`: output is weakly increasing and preserves the
input multiset (`PatSort2-correct`). -/
theorem patSort2_correct (l : List α) :
    (patSort2 l).SortedLE ∧ (patSort2 l : Multiset α) = (l : Multiset α) := by
  fun_induction patSort2 l with
  | case1 => exact ⟨sortedLE_nil, rfl⟩
  | case2 a => exact ⟨by simp [sortedLE_iff_pairwise], rfl⟩
  | case3 a b x hab p hlt ih =>
    obtain ⟨u, v, heq, hsu, _, hms⟩ := patSplit_correct a b x hab
    have hp₁ : p.1 = u := congrArg Prod.fst heq
    have hp₂ : p.2 = v := congrArg Prod.snd heq
    rw [hp₂] at ih
    rw [hp₁, hp₂]
    refine ⟨patMerge_sortedLE hsu ih.1, ?_⟩
    rw [patMerge_multiset, ih.2, hms]
  | case4 a b x hnot p hlt ih =>
    have hba : b ≤ a := le_of_not_ge hnot
    obtain ⟨u, v, heq, hsu, _, hms⟩ := patSplit_correct b a x hba
    have hp₁ : p.1 = u := congrArg Prod.fst heq
    have hp₂ : p.2 = v := congrArg Prod.snd heq
    rw [hp₂] at ih
    rw [hp₁, hp₂]
    refine ⟨patMerge_sortedLE hsu ih.1, ?_⟩
    rw [patMerge_multiset, ih.2, ← hms]
    exact Multiset.coe_eq_coe.mpr (Perm.swap a b x)

/-- `patSort2 l` is weakly increasing. -/
theorem patSort2_sortedLE (l : List α) : (patSort2 l).SortedLE :=
  (patSort2_correct l).1

/-- Multiset preservation of `patSort2`. -/
theorem patSort2_multiset (l : List α) : (patSort2 l : Multiset α) = (l : Multiset α) :=
  (patSort2_correct l).2

/-- `patSort2 l` is a permutation of `l`. -/
theorem perm_patSort2 (l : List α) : patSort2 l ~ l :=
  Multiset.coe_eq_coe.mp (patSort2_multiset l)

/-- Combined `IsSortingAlgorithm` certificate for `patSort2`. -/
theorem patSort2_isSortingAlgorithm [BEq α] [LawfulBEq α] :
    IsSortingAlgorithm (patSort2 (α := α)) := fun l ↦
  ⟨patPermutation_iff_perm.mpr (perm_patSort2 l),
    patIsSorted_iff_sortedLE.mpr (patSort2_sortedLE l)⟩

end PatSort2

end List
