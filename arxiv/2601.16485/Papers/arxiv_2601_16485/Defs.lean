module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import CslibFrontier.Foundations.Data.List.Palindrome
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Find

/-!
# Core Definitions for Palindromes and Suffix Trees on Tries

This module defines the foundational objects from Section 2 of Shibata et al.,
*Online Computation of Palindromes and Suffix Trees on Tries* (`arXiv:2601.16485`):

- Maximal palindromes ending at a position `i` of a string `T` (`IsMaxPalEnd`, `maxPalEndLengths`),
  progression differences (`progDiffs`), arithmetic progression groups (`APGroup`, `groupByDiff`,
  `maxPalGroups`), arbitrary AP partitions (`IsAPPartition`), preceding characters (`precChar`),
  and longest palindromic suffixes (`lps`).
- Forward tries (`Trie`) represented canonically as finite prefix-closed sets of root-to-node path
  strings, together with leaf insertion (`Trie.insertLeaf`), leaf deletion (`Trie.deleteLeaf`),
  maximal palindrome occurrences (`Trie.IsMaxPalOcc`, `Trie.maximalPalindromes`), and distinct
  palindromic substrings (`Trie.distinctPalindromes`).

We reuse Mathlib's `List.Palindrome`, `CslibFrontier.Foundations.Data.List.Palindrome`, and
`Cslib.Algorithms.Lean.KMP.IsPeriod` directly.
-/

public section

namespace Papers.arxiv_2601_16485

section Strings

variable {α : Type*}

/-- `IsMaxPalEnd T i l` asserts that the substring of length `l` ending at 1-indexed position `i`
in `T` (i.e. `T.extract (i - l) i`) is a non-empty maximal palindrome of `T`. -/
@[expose] def IsMaxPalEnd (T : List α) (i l : ℕ) : Prop :=
  1 ≤ l ∧ l ≤ i ∧ i ≤ T.length ∧ (T.extract (i - l) i).Palindrome ∧
    (l = i ∨ i = T.length ∨ T[i - l - 1]? ≠ T[i]?)

/-- Computable decidability of `IsMaxPalEnd`. -/
instance instDecidableIsMaxPalEnd [DecidableEq α] (T : List α) (i l : ℕ) :
    Decidable (IsMaxPalEnd T i l) := by
  unfold IsMaxPalEnd
  infer_instance

/-- Length `0` is never a maximal palindrome end. -/
@[simp] theorem not_isMaxPalEnd_zero (T : List α) (i : ℕ) : ¬ IsMaxPalEnd T i 0 :=
  fun h ↦ by have := h.1; omega

/-- At the end of a string (`i = T.length`), `IsMaxPalEnd T T.length l` holds iff the suffix of
length `l` is a non-empty palindromic suffix of `T`. -/
theorem isMaxPalEnd_length_iff {T : List α} {l : ℕ} :
    IsMaxPalEnd T T.length l ↔
      1 ≤ l ∧ l ≤ T.length ∧ (T.drop (T.length - l)).Palindrome := by
  simp only [IsMaxPalEnd, le_refl, true_and, true_or, or_true, and_true, List.extract_eq_take_drop]
  constructor
  · rintro ⟨hl1, hle, hpal⟩
    refine ⟨hl1, hle, ?_⟩
    have htake : (T.drop (T.length - l)).take (T.length - (T.length - l)) =
        T.drop (T.length - l) := by
      rw [List.take_of_length_le]
      simp only [List.length_drop]
      omega
    rwa [htake] at hpal
  · rintro ⟨hl1, hle, hpal⟩
    refine ⟨hl1, hle, ?_⟩
    have htake : (T.drop (T.length - l)).take (T.length - (T.length - l)) =
        T.drop (T.length - l) := by
      rw [List.take_of_length_le]
      simp only [List.length_drop]
      omega
    rwa [htake]

/-- The sorted (strictly increasing) list of lengths of all maximal palindromes of `T` ending at
1-indexed position `i`, corresponding to `S_i = s_1, ..., s_g` in Section 2.1. -/
@[expose] def maxPalEndLengths [DecidableEq α] (T : List α) (i : ℕ) : List ℕ :=
  (List.range (i + 1)).filter (fun l ↦ decide (IsMaxPalEnd T i l))

/-- Membership in `maxPalEndLengths T i` is equivalent to `IsMaxPalEnd T i l`. -/
theorem mem_maxPalEndLengths_iff [DecidableEq α] {T : List α} {i l : ℕ} :
    l ∈ maxPalEndLengths T i ↔ IsMaxPalEnd T i l := by
  simp only [maxPalEndLengths, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by have := h.2.1; omega, h⟩⟩

/-- No maximal palindrome ends at position `0`. -/
@[simp] theorem maxPalEndLengths_zero [DecidableEq α] (T : List α) : maxPalEndLengths T 0 = [] := by
  simp [maxPalEndLengths, IsMaxPalEnd]

/-- `maxPalEndLengths T i` is strictly increasing. -/
theorem pairwise_lt_maxPalEndLengths [DecidableEq α] (T : List α) (i : ℕ) :
    (maxPalEndLengths T i).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- `maxPalEndLengths T i` has no duplicates. -/
theorem nodup_maxPalEndLengths [DecidableEq α] (T : List α) (i : ℕ) :
    (maxPalEndLengths T i).Nodup :=
  (pairwise_lt_maxPalEndLengths T i).imp (fun h ↦ ne_of_lt h)

/-- Helper computing consecutive differences of a list relative to an initial predecessor `prev`. -/
@[expose] def progDiffsAux (prev : ℕ) : List ℕ → List ℕ
  | [] => []
  | s :: rest => (s - prev) :: progDiffsAux s rest

/-- `progDiffsAux` on the empty list. -/
@[simp] theorem progDiffsAux_nil (prev : ℕ) : progDiffsAux prev [] = [] := rfl

/-- `progDiffsAux` on a cons list. -/
@[simp] theorem progDiffsAux_cons (prev s : ℕ) (rest : List ℕ) :
    progDiffsAux prev (s :: rest) = (s - prev) :: progDiffsAux s rest := rfl

/-- The progression difference sequence `d_1, ..., d_g` of a length sequence `s_1, ..., s_g`,
where `d_1 = s_1` and `d_j = s_j - s_{j-1}` for `2 ≤ j ≤ g` (`main.tex:405-407`). -/
@[expose] def progDiffs (S : List ℕ) : List ℕ :=
  progDiffsAux 0 S

/-- `progDiffs` on the empty list. -/
@[simp] theorem progDiffs_nil : progDiffs [] = [] := rfl

/-- `progDiffs` on a cons list. -/
@[simp] theorem progDiffs_cons (s : ℕ) (rest : List ℕ) :
    progDiffs (s :: rest) = s :: progDiffsAux s rest := rfl

/-- Relational bridge expressing `progDiffs` via `progDiffsAux 0`. -/
theorem progDiffs_eq_aux (S : List ℕ) : progDiffs S = progDiffsAux 0 S := rfl

/-- `progDiffsAux` preserves list length. -/
@[simp] theorem length_progDiffsAux (prev : ℕ) (S : List ℕ) :
    (progDiffsAux prev S).length = S.length := by
  induction S generalizing prev with
  | nil => rfl
  | cons s rest ih => simp [progDiffsAux, ih]

/-- `progDiffs` preserves list length. -/
@[simp] theorem length_progDiffs (S : List ℕ) : (progDiffs S).length = S.length :=
  length_progDiffsAux 0 S

/-- `progDiffsAux` at index `j`. -/
theorem getElem_progDiffsAux (prev : ℕ) (S : List ℕ) (j : ℕ) (hj : j < S.length) :
    (progDiffsAux prev S)[j]'(by simpa using hj) =
      if h0 : j = 0 then S[0] - prev else S[j] - S[j - 1]'(by omega) := by
  induction S generalizing prev j with
  | nil => simp at hj
  | cons s rest ih =>
    cases j with
    | zero => simp [progDiffsAux]
    | succ k =>
      simp only [progDiffsAux, List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel]
      rw [ih s k (by simpa using hj)]
      cases k with
      | zero => simp
      | succ m => simp

/-- Formula for the `j`-th progression difference (`d_0 = s_0` and `d_{j+1} = s_{j+1} - s_j` in
0-based indexing). -/
theorem getElem_progDiffs (S : List ℕ) (j : ℕ) (hj : j < S.length) :
    (progDiffs S)[j]'(by simpa using hj) =
      if h0 : j = 0 then S[0] else S[j] - S[j - 1]'(by omega) := by
  simpa [progDiffs] using getElem_progDiffsAux 0 S j hj

/-- An arithmetic progression tuple `⟨start, diff, count⟩` representing the finite sequence
`start, start + diff, ..., start + (count - 1) * diff` (`main.tex:419`). -/
@[ext] structure APGroup where
  /-- First (smallest) element of the arithmetic progression. -/
  start : ℕ
  /-- Common difference `d`. -/
  diff : ℕ
  /-- Number of terms `t`. -/
  count : ℕ
  deriving DecidableEq, Repr

/-- The list of elements represented by an `APGroup`. -/
@[expose] def APGroup.toList (g : APGroup) : List ℕ :=
  (List.range g.count).map (fun k ↦ g.start + k * g.diff)

/-- Range-map formula for `APGroup.toList`. -/
theorem APGroup.toList_eq_map (g : APGroup) :
    g.toList = (List.range g.count).map (fun k ↦ g.start + k * g.diff) := rfl

/-- An `APGroup` with count `0` represents the empty list. -/
@[simp] theorem APGroup.toList_count_zero (s d : ℕ) : (⟨s, d, 0⟩ : APGroup).toList = [] := rfl

/-- An `APGroup` with count `1` represents the singleton `[s]`. -/
@[simp] theorem APGroup.toList_count_one (s d : ℕ) : (⟨s, d, 1⟩ : APGroup).toList = [s] := by
  simp [APGroup.toList]

/-- Step equation for `APGroup.toList` when incrementing `count`. -/
theorem APGroup.toList_count_succ (s d n : ℕ) :
    (⟨s, d, n + 1⟩ : APGroup).toList = s :: (⟨s + d, d, n⟩ : APGroup).toList := by
  simp only [APGroup.toList, List.range_succ_eq_map, List.map_cons, Nat.zero_mul, Nat.add_zero,
    List.map_map, Function.comp_def, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro k _
  rw [Nat.succ_mul]
  omega

/-- Length of `g.toList` equals `g.count`. -/
@[simp] theorem APGroup.length_toList (g : APGroup) : g.toList.length = g.count := by
  simp [APGroup.toList]

/-- Membership characterization for `APGroup.toList`. -/
theorem APGroup.mem_toList_iff {g : APGroup} {x : ℕ} :
    x ∈ g.toList ↔ ∃ k < g.count, g.start + k * g.diff = x := by
  simp [APGroup.toList]

/-- The largest element of a non-empty `APGroup`. -/
@[expose] def APGroup.last (g : APGroup) : ℕ :=
  g.start + (g.count - 1) * g.diff

/-- Arithmetic formula for `APGroup.last`. -/
theorem APGroup.last_eq_add (g : APGroup) : g.last = g.start + (g.count - 1) * g.diff := rfl

/-- Formula for `APGroup.last` on a constructor term. -/
@[simp] theorem APGroup.last_mk (s d n : ℕ) : (⟨s, d, n⟩ : APGroup).last = s + (n - 1) * d := rfl

/-- `g.start ≤ g.last` for every `APGroup`. -/
theorem APGroup.start_le_last (g : APGroup) : g.start ≤ g.last :=
  Nat.le_add_right _ _

/-- Helper grouping paired `(value, diff)` entries into maximal consecutive runs of equal `diff`. -/
@[expose] def groupRunsAux : List (ℕ × ℕ) → List APGroup
  | [] => []
  | (s, d) :: rest =>
    match groupRunsAux rest with
    | g :: gs =>
      if g.diff = d ∧ s + d = g.start then
        ⟨s, d, g.count + 1⟩ :: gs
      else
        ⟨s, d, 1⟩ :: g :: gs
    | [] => [⟨s, d, 1⟩]

/-- `groupRunsAux` on the empty list. -/
@[simp] theorem groupRunsAux_nil : groupRunsAux [] = [] := rfl

/-- `groupRunsAux` on a singleton pair. -/
@[simp] theorem groupRunsAux_singleton (s d : ℕ) : groupRunsAux [(s, d)] = [⟨s, d, 1⟩] := rfl

/-- Constructor recursion equation for `groupRunsAux` on a cons list. -/
theorem groupRunsAux_cons (s d : ℕ) (rest : List (ℕ × ℕ)) :
    groupRunsAux ((s, d) :: rest) =
      match groupRunsAux rest with
      | g :: gs =>
        if g.diff = d ∧ s + d = g.start then ⟨s, d, g.count + 1⟩ :: gs
        else ⟨s, d, 1⟩ :: g :: gs
      | [] => [⟨s, d, 1⟩] := rfl

/-- Partition a sorted length list `S` into maximal consecutive-difference arithmetic progression
groups (matching `main.tex:418-425`). -/
@[expose] def groupByDiff (S : List ℕ) : List APGroup :=
  groupRunsAux (S.zip (progDiffs S))

/-- `groupByDiff` on the empty list. -/
@[simp] theorem groupByDiff_nil : groupByDiff [] = [] := rfl

/-- Relational bridge expressing `groupByDiff` via `groupRunsAux` and `progDiffs`. -/
theorem groupByDiff_eq_runs (S : List ℕ) : groupByDiff S = groupRunsAux (S.zip (progDiffs S)) :=
  rfl

/-- The arithmetic progression groups of maximal palindromes ending at position `i` of `T`. -/
@[expose] def maxPalGroups [DecidableEq α] (T : List α) (i : ℕ) : List APGroup :=
  groupByDiff (maxPalEndLengths T i)

/-- `maxPalGroups` at position `0` is empty. -/
@[simp] theorem maxPalGroups_zero [DecidableEq α] (T : List α) : maxPalGroups T 0 = [] := by
  simp [maxPalGroups]

/-- Relational bridge expressing `maxPalGroups` via `groupByDiff` and `maxPalEndLengths`. -/
theorem maxPalGroups_eq_groupByDiff [DecidableEq α] (T : List α) (i : ℕ) :
    maxPalGroups T i = groupByDiff (maxPalEndLengths T i) := rfl

/-- Every group produced by `groupRunsAux` has positive count. -/
theorem groupRunsAux_count_pos {xs : List (ℕ × ℕ)} {g : APGroup} (hg : g ∈ groupRunsAux xs) :
    0 < g.count := by
  induction xs generalizing g with
  | nil => simp [groupRunsAux] at hg
  | cons hd rest ih =>
    rcases hd with ⟨s, d⟩
    simp only [groupRunsAux] at hg
    cases h : groupRunsAux rest with
    | nil =>
      rw [h] at hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact Nat.zero_lt_one
    | cons g0 gs =>
      rw [h] at hg
      dsimp only at hg
      split_ifs at hg with hcond
      · simp only [List.mem_cons] at hg
        rcases hg with rfl | hmem
        · exact Nat.succ_pos _
        · exact ih (by rw [h]; exact List.mem_cons_of_mem _ hmem)
      · simp only [List.mem_cons] at hg
        rcases hg with rfl | hmem
        · exact Nat.zero_lt_one
        · exact ih (by rw [h]; exact List.mem_cons.mpr hmem)

/-- Flattening `groupRunsAux xs` recovers the first coordinates of `xs`. -/
theorem groupRunsAux_flatten (xs : List (ℕ × ℕ)) :
    ((groupRunsAux xs).map APGroup.toList).flatten = xs.map Prod.fst := by
  induction xs with
  | nil => simp [groupRunsAux]
  | cons hd rest ih =>
    rcases hd with ⟨s, d⟩
    simp only [groupRunsAux, List.map_cons]
    cases h : groupRunsAux rest with
    | nil =>
      rw [h] at ih
      simp only [List.map_nil, List.flatten_nil] at ih
      simp [APGroup.toList, ← ih]
    | cons g0 gs =>
      rw [h] at ih
      simp only [List.map_cons, List.flatten_cons] at ih
      dsimp only
      split_ifs with hcond
      · rcases hcond with ⟨hd0, hst⟩
        simp only [List.map_cons, List.flatten_cons, ← ih]
        have hstep : (⟨s, d, g0.count + 1⟩ : APGroup).toList = s :: g0.toList := by
          simp only [APGroup.toList, List.range_succ_eq_map, List.map_cons, Nat.zero_mul,
            Nat.add_zero, List.map_map, Function.comp_def, List.cons.injEq, true_and]
          apply List.map_congr_left
          intro k _
          rw [← hd0, ← hst, Nat.succ_mul]
          omega
        rw [hstep, List.cons_append]
      · simp [APGroup.toList, ← ih]

/-- Flattening `groupByDiff S` recovers `S` identically. -/
theorem groupByDiff_flatten (S : List ℕ) :
    ((groupByDiff S).map APGroup.toList).flatten = S := by
  rw [groupByDiff, groupRunsAux_flatten]
  have hlen : S.length = (progDiffs S).length := (length_progDiffs S).symm
  exact List.map_fst_zip (Nat.le_of_eq hlen)

/-- Flattening `maxPalGroups T i` recovers `maxPalEndLengths T i` identically. -/
theorem maxPalGroups_flatten [DecidableEq α] (T : List α) (i : ℕ) :
    ((maxPalGroups T i).map APGroup.toList).flatten = maxPalEndLengths T i :=
  groupByDiff_flatten _

/-- `IsAPPartition S gs` means `gs` is any collection of non-empty positive-difference arithmetic
progressions whose union equals the elements of `S`. -/
@[expose] def IsAPPartition (S : List ℕ) (gs : List APGroup) : Prop :=
  (∀ g ∈ gs, 0 < g.count ∧ 0 < g.diff) ∧ ∀ x, x ∈ S ↔ ∃ g ∈ gs, x ∈ g.toList

/-- The character immediately preceding the suffix of length `l` ending at 1-indexed position `i`
in `T`, or `none` if the suffix reaches the start of `T` (`i ≤ l`). -/
@[expose] def precChar (T : List α) (i l : ℕ) : Option α :=
  if l < i then T[i - l - 1]? else none

/-- Value of `precChar T i l` when `l < i`. -/
theorem precChar_of_lt {T : List α} {i l : ℕ} (h : l < i) :
    precChar T i l = T[i - l - 1]? :=
  ite_eq_left h

/-- `precChar T i l = none` when `i ≤ l`. -/
theorem precChar_of_le {T : List α} {i l : ℕ} (h : i ≤ l) :
    precChar T i l = none :=
  ite_eq_right (Nat.not_lt.mpr h)

/-- `precChar T i i = none`. -/
@[simp] theorem precChar_self (T : List α) (i : ℕ) : precChar T i i = none :=
  precChar_of_le (le_refl i)

/-- Conditional formula for `precChar`. -/
theorem precChar_eq_ite (T : List α) (i l : ℕ) :
    precChar T i l = if l < i then T[i - l - 1]? else none := rfl

/-- Length of the longest palindromic suffix of `w`. -/
@[expose] def lpsLen [DecidableEq α] (w : List α) : ℕ :=
  Nat.findGreatest (fun l ↦ (w.drop (w.length - l)).Palindrome) w.length

/-- The longest palindromic suffix `LPS(w)` of `w` (`main.tex:778`). -/
@[expose] def lps [DecidableEq α] (w : List α) : List α :=
  w.drop (w.length - lpsLen w)

/-- `lpsLen w ≤ w.length`. -/
theorem lpsLen_le_length [DecidableEq α] (w : List α) : lpsLen w ≤ w.length :=
  Nat.findGreatest_le w.length

/-- The length of `lps w` equals `lpsLen w`. -/
@[simp] theorem length_lps [DecidableEq α] (w : List α) : (lps w).length = lpsLen w := by
  have hle := lpsLen_le_length w
  simp only [lps, List.length_drop]
  omega

/-- `lps w` is a suffix of `w`. -/
theorem lps_isSuffix [DecidableEq α] (w : List α) : lps w <:+ w :=
  List.drop_suffix _ _

/-- `lps w` is a palindrome. -/
theorem palindrome_lps [DecidableEq α] (w : List α) : (lps w).Palindrome := by
  have h0 : (w.drop (w.length - 0)).Palindrome := by
    simp only [Nat.sub_zero, List.drop_length]
    exact List.Palindrome.nil
  exact Nat.findGreatest_spec (P := fun l ↦ (w.drop (w.length - l)).Palindrome)
    (Nat.zero_le w.length) h0

/-- Every palindromic suffix of `w` has length at most `(lps w).length`. -/
theorem length_le_lps_of_isSuffix [DecidableEq α] {w p : List α}
    (hsuf : p <:+ w) (hpal : p.Palindrome) : p.length ≤ (lps w).length := by
  rw [length_lps]
  have hle : p.length ≤ w.length := hsuf.length_le
  have heq : w.drop (w.length - p.length) = p := (List.suffix_iff_eq_drop.mp hsuf).symm
  exact Nat.le_findGreatest hle (by rwa [heq])

/-- `lps` of the empty string is empty. -/
@[simp] theorem lps_nil [DecidableEq α] : lps ([] : List α) = [] := by
  simp [lps]

/-- Every non-empty string has a non-empty longest palindromic suffix. -/
theorem lps_length_pos [DecidableEq α] {w : List α} (hw : w ≠ []) : 0 < (lps w).length := by
  have h1 : 1 ≤ w.length := List.length_pos_of_ne_nil hw
  have hdrop : (w.drop (w.length - 1)).length = 1 := by simp [List.length_drop]; omega
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hdrop
  have hpal : (w.drop (w.length - 1)).Palindrome := by
    rw [hc]; exact List.Palindrome.singleton c
  have hle := length_le_lps_of_isSuffix (List.drop_suffix (w.length - 1) w) hpal
  omega

/-- A palindrome is its own longest palindromic suffix. -/
theorem lps_of_palindrome [DecidableEq α] {w : List α} (hpal : w.Palindrome) : lps w = w := by
  have hge := length_le_lps_of_isSuffix (List.suffix_refl w) hpal
  have hle : (lps w).length ≤ w.length := by rw [length_lps]; exact lpsLen_le_length w
  have heq : lpsLen w = w.length := by rw [← length_lps]; omega
  simp [lps, heq]

/-- Characterization of `lps w`: it is the unique palindromic suffix of `w` of maximum length. -/
theorem eq_lps_of_isSuffix [DecidableEq α] {w p : List α}
    (hsuf : p <:+ w) (hpal : p.Palindrome)
    (hmax : ∀ q, q <:+ w → q.Palindrome → q.length ≤ p.length) : p = lps w := by
  have h1 := length_le_lps_of_isSuffix hsuf hpal
  have h2 := hmax (lps w) (lps_isSuffix w) (palindrome_lps w)
  have hlen : p.length = (lps w).length := Nat.le_antisymm h1 h2
  rw [List.suffix_iff_eq_drop.mp hsuf, lps, hlen, length_lps]

end Strings

section Tries

variable {α : Type*}

/-- A finite forward trie over alphabet `α`, represented canonically as a finite prefix-closed
set of root-to-node path strings (`main.tex:469-484`). Each node `u` is uniquely identified with
its path string `str(r, u)`; outgoing edges of any node automatically carry pairwise distinct
character labels. -/
@[ext] structure Trie (α : Type*) where
  /-- The finite set of root-to-node path strings of the trie. -/
  nodes : Finset (List α)
  /-- The root node `[]` always belongs to the trie. -/
  root_mem : [] ∈ nodes
  /-- Every prefix of a node path is also a node in the trie. -/
  prefix_closed : ∀ {u v : List α}, u <+: v → v ∈ nodes → u ∈ nodes

/-- The single-node trie consisting only of the root (`N = 0` edges). -/
@[expose, simps] def Trie.rootOnly : Trie α where
  nodes := {[]}
  root_mem := Finset.mem_singleton_self []
  prefix_closed := by
    intro u v huv hv
    rw [Finset.mem_singleton] at hv ⊢
    subst hv
    exact List.prefix_nil.mp huv

instance instInhabitedTrie : Inhabited (Trie α) := ⟨Trie.rootOnly⟩

/-- Number of edges `N` in `T`: every non-root node has a unique parent edge, so `N = |V| - 1`. -/
@[expose] def Trie.numEdges (T : Trie α) : ℕ :=
  T.nodes.card - 1

/-- Formula `T.numEdges = T.nodes.card - 1`. -/
theorem Trie.numEdges_eq_card_sub_one (T : Trie α) : T.numEdges = T.nodes.card - 1 := rfl

/-- The root-only trie has `0` edges. -/
@[simp] theorem Trie.numEdges_rootOnly : (Trie.rootOnly (α := α)).numEdges = 0 := rfl

/-- Every trie has at least one node (the root), so `numEdges + 1 = nodes.card`. -/
theorem Trie.numEdges_add_one (T : Trie α) : T.numEdges + 1 = T.nodes.card := by
  have hpos : 0 < T.nodes.card := Finset.card_pos.mpr ⟨[], T.root_mem⟩
  simp only [Trie.numEdges]
  omega

/-- Height `h` of `T`, defined as the maximum depth `|v|` of a node `v ∈ T.nodes`. -/
@[expose] def Trie.height (T : Trie α) : ℕ :=
  T.nodes.sup List.length

/-- The root-only trie has height `0`. -/
@[simp] theorem Trie.height_rootOnly : (Trie.rootOnly (α := α)).height = 0 := by
  simp [Trie.height]

/-- Supremum formula for `Trie.height`. -/
theorem Trie.height_eq_sup (T : Trie α) : T.height = T.nodes.sup List.length := rfl

/-- Every node path in `T` has length at most `T.height`. -/
theorem Trie.length_le_height {T : Trie α} {v : List α} (hv : v ∈ T.nodes) :
    v.length ≤ T.height :=
  Finset.le_sup (f := List.length) hv

/-- A node `v` is a leaf of `T` if `v ∈ T.nodes`, `v ≠ []`, and `v` has no child in `T`. -/
@[expose] def Trie.IsLeaf (T : Trie α) (v : List α) : Prop :=
  v ∈ T.nodes ∧ v ≠ [] ∧ ∀ c : α, v ++ [c] ∉ T.nodes

/-- Characterization of `Trie.IsLeaf`. -/
theorem Trie.isLeaf_iff {T : Trie α} {v : List α} :
    T.IsLeaf v ↔ v ∈ T.nodes ∧ v ≠ [] ∧ ∀ c : α, v ++ [c] ∉ T.nodes := Iff.rfl

/-- A node `v` is a non-root internal node of `T` if `v ∈ T.nodes`, `v ≠ []`, and `v` has at least
one child in `T`. -/
@[expose] def Trie.IsInternal (T : Trie α) (v : List α) : Prop :=
  v ∈ T.nodes ∧ v ≠ [] ∧ ∃ c : α, v ++ [c] ∈ T.nodes

/-- Decidability characterization of having a child in `T`. -/
theorem Trie.exists_child_iff {T : Trie α} {v : List α} :
    (∃ c : α, v ++ [c] ∈ T.nodes) ↔
      ∃ w ∈ T.nodes, v <+: w ∧ w.length = v.length + 1 := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨v ++ [c], hc, List.prefix_append v [c], by simp⟩
  · rintro ⟨w, hw, ⟨t, rfl⟩, hlen⟩
    have ht1 : t.length = 1 := by simp only [List.length_append] at hlen; omega
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp ht1
    exact ⟨c, hw⟩

/-- Computable decidability of `Trie.IsLeaf`. -/
instance Trie.instDecidableIsLeaf [DecidableEq α] (T : Trie α) (v : List α) :
    Decidable (T.IsLeaf v) := by
  refine decidable_of_iff
    (v ∈ T.nodes ∧ v ≠ [] ∧ ¬ ∃ w ∈ T.nodes, v <+: w ∧ w.length = v.length + 1) ?_
  simp only [Trie.IsLeaf, ← Trie.exists_child_iff, not_exists]

/-- Computable decidability of `Trie.IsInternal`. -/
instance Trie.instDecidableIsInternal [DecidableEq α] (T : Trie α) (v : List α) :
    Decidable (T.IsInternal v) := by
  refine decidable_of_iff
    (v ∈ T.nodes ∧ v ≠ [] ∧ ∃ w ∈ T.nodes, v <+: w ∧ w.length = v.length + 1) ?_
  simp only [Trie.IsInternal, ← Trie.exists_child_iff]

/-- The finset of leaves of `T`. -/
@[expose] def Trie.leaves [DecidableEq α] (T : Trie α) : Finset (List α) :=
  T.nodes.filter (fun v ↦ T.IsLeaf v)

/-- Membership in `T.leaves`. -/
theorem Trie.mem_leaves_iff [DecidableEq α] {T : Trie α} {v : List α} :
    v ∈ T.leaves ↔ T.IsLeaf v := by
  rw [Trie.leaves, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The number of leaves `L` of `T`. -/
@[expose] def Trie.numLeaves [DecidableEq α] (T : Trie α) : ℕ :=
  T.leaves.card

/-- Formula `T.numLeaves = T.leaves.card`. -/
theorem Trie.numLeaves_eq_card_leaves [DecidableEq α] (T : Trie α) :
    T.numLeaves = T.leaves.card := rfl

/-- The finset of non-root internal nodes of `T`. -/
@[expose] def Trie.internals [DecidableEq α] (T : Trie α) : Finset (List α) :=
  T.nodes.filter (fun v ↦ T.IsInternal v)

/-- Membership in `T.internals`. -/
theorem Trie.mem_internals_iff [DecidableEq α] {T : Trie α} {v : List α} :
    v ∈ T.internals ↔ T.IsInternal v := by
  rw [Trie.internals, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- The finset of non-root nodes (in bijection with edges) of `T`. -/
@[expose] def Trie.nonRootNodes [DecidableEq α] (T : Trie α) : Finset (List α) :=
  T.nodes.erase []

/-- Erase formula for `Trie.nonRootNodes`. -/
theorem Trie.nonRootNodes_eq_erase [DecidableEq α] (T : Trie α) :
    T.nonRootNodes = T.nodes.erase [] := rfl

/-- Membership characterization for `Trie.nonRootNodes`. -/
theorem Trie.mem_nonRootNodes_iff [DecidableEq α] {T : Trie α} {v : List α} :
    v ∈ T.nonRootNodes ↔ v ≠ [] ∧ v ∈ T.nodes := by
  rw [Trie.nonRootNodes, Finset.mem_erase]

/-- `nonRootNodes` has cardinality `T.numEdges`. -/
theorem Trie.card_nonRootNodes [DecidableEq α] (T : Trie α) :
    T.nonRootNodes.card = T.numEdges := by
  rw [Trie.nonRootNodes, Finset.card_erase_of_mem T.root_mem, Trie.numEdges]

/-- `leaves` and `internals` partition `nonRootNodes`. -/
theorem Trie.card_leaves_add_internals [DecidableEq α] (T : Trie α) :
    T.numLeaves + T.internals.card = T.numEdges := by
  rw [← Trie.card_nonRootNodes, Trie.numLeaves]
  have hdisj : Disjoint T.leaves T.internals := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Trie.mem_leaves_iff] at hv1
    rw [Trie.mem_internals_iff] at hv2
    obtain ⟨c, hc⟩ := hv2.2.2
    exact hv1.2.2 c hc
  have hunion : T.leaves ∪ T.internals = T.nonRootNodes := by
    ext v
    rw [Finset.mem_union, Trie.mem_leaves_iff, Trie.mem_internals_iff, Trie.nonRootNodes,
      Finset.mem_erase]
    constructor
    · rintro (⟨hv, hne, _⟩ | ⟨hv, hne, _⟩) <;> exact ⟨hne, hv⟩
    · rintro ⟨hne, hv⟩
      by_cases hex : ∃ c : α, v ++ [c] ∈ T.nodes
      · exact Or.inr ⟨hv, hne, hex⟩
      · push Not at hex
        exact Or.inl ⟨hv, hne, hex⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- `T.numLeaves ≤ T.numEdges`. -/
theorem Trie.numLeaves_le_numEdges [DecidableEq α] (T : Trie α) :
    T.numLeaves ≤ T.numEdges := by
  have := T.card_leaves_add_internals
  omega

/-- Inserting a leaf `u ++ [c]` as a child of an existing node `u ∈ T.nodes`. -/
@[expose, simps] def Trie.insertLeaf [DecidableEq α] (T : Trie α) (u : List α) (c : α)
    (hu : u ∈ T.nodes) : Trie α where
  nodes := insert (u ++ [c]) T.nodes
  root_mem := Finset.mem_insert_of_mem T.root_mem
  prefix_closed := by
    intro x y hxy hy
    rw [Finset.mem_insert] at hy ⊢
    rcases hy with rfl | hyT
    · by_cases hlen : x.length = (u ++ [c]).length
      · left
        have htake := List.prefix_iff_eq_take.mp hxy
        rw [hlen, List.take_length] at htake
        exact htake
      · right
        have hlt : x.length ≤ u.length := by
          have := hxy.length_le
          simp only [List.length_append, List.length_singleton] at this hlen
          omega
        have hxu : x <+: u := by
          have h1 : x = u.take x.length := by
            have h2 := List.prefix_iff_eq_take.mp hxy
            rwa [List.take_append_of_le_length hlt] at h2
          rw [h1]
          exact List.take_prefix _ u
        exact T.prefix_closed hxu hu
    · exact Or.inr (T.prefix_closed hxy hyT)

/-- Deleting a leaf `v` from `T`. -/
@[expose, simps] def Trie.deleteLeaf [DecidableEq α] (T : Trie α) (v : List α) (hv : T.IsLeaf v) :
    Trie α where
  nodes := T.nodes.erase v
  root_mem := Finset.mem_erase.mpr ⟨hv.2.1.symm, T.root_mem⟩
  prefix_closed := by
    intro x y hxy hy
    rw [Finset.mem_erase] at hy ⊢
    refine ⟨?_, T.prefix_closed hxy hy.2⟩
    intro hxv
    rcases hxv with rfl
    have hlt : x.length < y.length := Nat.lt_of_le_of_ne hxy.length_le (fun heq ↦ by
      have htake := List.prefix_iff_eq_take.mp hxy
      rw [heq, List.take_length] at htake
      exact hy.1 htake.symm)
    have hpref : y.take (x.length + 1) ∈ T.nodes := T.prefix_closed (List.take_prefix _ y) hy.2
    have hxpref : x = y.take x.length := List.prefix_iff_eq_take.mp hxy
    have hstep : y.take (x.length + 1) = x ++ [y[x.length]'hlt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, ← hxpref]
    rw [hstep] at hpref
    exact hv.2.2 (y[x.length]'hlt) hpref

/-- Height after inserting a leaf `u ++ [c]`. -/
theorem Trie.height_insertLeaf [DecidableEq α] (T : Trie α) {u : List α} {c : α}
    (hu : u ∈ T.nodes) :
    (T.insertLeaf u c hu).height = max (u.length + 1) T.height := by
  simp [Trie.height, Trie.insertLeaf]

/-- Number of edges increases by 1 when inserting a fresh leaf. -/
theorem Trie.numEdges_insertLeaf [DecidableEq α] (T : Trie α) {u : List α} {c : α}
    (hu : u ∈ T.nodes) (hfresh : u ++ [c] ∉ T.nodes) :
    (T.insertLeaf u c hu).numEdges = T.numEdges + 1 := by
  have h1 := (T.insertLeaf u c hu).numEdges_add_one
  have h2 := T.numEdges_add_one
  have hc : (T.insertLeaf u c hu).nodes.card = T.nodes.card + 1 :=
    Finset.card_insert_of_notMem hfresh
  omega

/-- Number of edges decreases by 1 when deleting a leaf. -/
theorem Trie.numEdges_deleteLeaf [DecidableEq α] (T : Trie α) {v : List α} (hv : T.IsLeaf v) :
    (T.deleteLeaf v hv).numEdges + 1 = T.numEdges := by
  have h1 := (T.deleteLeaf v hv).numEdges_add_one
  have h2 := T.numEdges_add_one
  have hc : (T.deleteLeaf v hv).nodes.card = T.nodes.card - 1 := by
    simpa [Trie.deleteLeaf] using Finset.card_erase_of_mem hv.1
  omega

/-- Path string `str(u, v)` from ancestor `u` to descendant `v`. -/
@[expose] def Trie.pathStr (u v : List α) : List α :=
  v.drop u.length

/-- A palindromic path occurrence `(u, v)` in `T` is a maximal palindrome in `T` if `u <+: v`,
`str(u, v)` is a palindrome, and it cannot be extended simultaneously to `parent(u)` and any child
of `v` (`main.tex:490-494`). -/
@[expose] def Trie.IsMaxPalOcc (T : Trie α) (u v : List α) : Prop :=
  u ∈ T.nodes ∧ v ∈ T.nodes ∧ u <+: v ∧ (v.drop u.length).Palindrome ∧
    ((u ≠ v ∧ u = []) ∨
     (u ≠ v ∧ T.IsLeaf v) ∨
     (u ≠ [] ∧ (∃ c : α, v ++ [c] ∈ T.nodes) ∧
       ∀ c : α, v ++ [c] ∈ T.nodes → ¬ ((v ++ [c]).drop (u.length - 1)).Palindrome))

/-- Computable decidability of `Trie.IsMaxPalOcc`. -/
instance Trie.instDecidableIsMaxPalOcc [DecidableEq α] (T : Trie α) (u v : List α) :
    Decidable (T.IsMaxPalOcc u v) := by
  have hiff : (∀ c : α, v ++ [c] ∈ T.nodes → ¬ ((v ++ [c]).drop (u.length - 1)).Palindrome) ↔
      ∀ w ∈ T.nodes, v <+: w → w.length = v.length + 1 →
        ¬ (w.drop (u.length - 1)).Palindrome := by
    constructor
    · intro h w hw hvw hlen
      obtain ⟨t, ht⟩ := hvw
      subst ht
      have ht1 : t.length = 1 := by simp only [List.length_append] at hlen; omega
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp ht1
      exact h c hw
    · intro h c hc
      exact h (v ++ [c]) hc (List.prefix_append v [c]) (by simp)
  refine decidable_of_iff
    (u ∈ T.nodes ∧ v ∈ T.nodes ∧ u <+: v ∧ (v.drop u.length).Palindrome ∧
      ((u ≠ v ∧ u = []) ∨
       (u ≠ v ∧ T.IsLeaf v) ∨
       (u ≠ [] ∧ (∃ w ∈ T.nodes, v <+: w ∧ w.length = v.length + 1) ∧
         ∀ w ∈ T.nodes, v <+: w → w.length = v.length + 1 →
           ¬ (w.drop (u.length - 1)).Palindrome))) ?_
  simp only [Trie.IsMaxPalOcc, ← Trie.exists_child_iff, ← hiff]

/-- The finite set of all maximal palindrome occurrences `(u, v)` in `T`. -/
@[expose] def Trie.maximalPalindromes [DecidableEq α] (T : Trie α) :
    Finset (List α × List α) :=
  (T.nodes ×ˢ T.nodes).filter (fun p ↦ T.IsMaxPalOcc p.1 p.2)

/-- Membership in `T.maximalPalindromes`. -/
theorem Trie.mem_maximalPalindromes_iff [DecidableEq α] {T : Trie α} {u v : List α} :
    (u, v) ∈ T.maximalPalindromes ↔ T.IsMaxPalOcc u v := by
  rw [Trie.maximalPalindromes, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.1⟩, h⟩⟩

/-- The finite set of all distinct palindromic substrings occurring in `T` (including `[]`,
matching `main.tex:516-517` and Lemma 4). -/
@[expose] def Trie.distinctPalindromes [DecidableEq α] (T : Trie α) : Finset (List α) :=
  ((T.nodes ×ˢ T.nodes).filter
    (fun p ↦ p.1 <+: p.2 ∧ (p.2.drop p.1.length).Palindrome)).image
    (fun p ↦ p.2.drop p.1.length)

/-- Membership characterization for `Trie.distinctPalindromes`. -/
theorem Trie.mem_distinctPalindromes_iff [DecidableEq α] {T : Trie α} {p : List α} :
    p ∈ T.distinctPalindromes ↔
      p.Palindrome ∧ ∃ u ∈ T.nodes, ∃ v ∈ T.nodes, u <+: v ∧ v.drop u.length = p := by
  simp only [Trie.distinctPalindromes, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨hu, hv⟩, huv, hpal⟩, rfl⟩
    exact ⟨hpal, u, hu, v, hv, huv, rfl⟩
  · rintro ⟨hpal, u, hu, v, hv, huv, rfl⟩
    exact ⟨u, v, ⟨⟨hu, hv⟩, huv, hpal⟩, rfl⟩

/-- Equivalent suffix characterization of `Trie.distinctPalindromes`: `p` is a distinct palindrome
in `T` iff `p` is a palindrome and `p` is a suffix of some node `v ∈ T.nodes`. -/
theorem Trie.mem_distinctPalindromes_iff_suffix [DecidableEq α] {T : Trie α} {p : List α} :
    p ∈ T.distinctPalindromes ↔ p.Palindrome ∧ ∃ v ∈ T.nodes, p <:+ v := by
  rw [Trie.mem_distinctPalindromes_iff]
  constructor
  · rintro ⟨hpal, u, _, v, hv, _, rfl⟩
    exact ⟨hpal, v, hv, List.drop_suffix _ _⟩
  · rintro ⟨hpal, v, hv, hsuf⟩
    obtain ⟨u, rfl⟩ := hsuf
    exact ⟨hpal, u, T.prefix_closed (List.prefix_append u p) hv, u ++ p, hv,
      List.prefix_append u p, by simp⟩

/-- The empty string `[]` is always a distinct palindrome in any trie. -/
theorem Trie.nil_mem_distinctPalindromes [DecidableEq α] (T : Trie α) :
    [] ∈ T.distinctPalindromes :=
  Trie.mem_distinctPalindromes_iff_suffix.mpr ⟨List.Palindrome.nil, [], T.root_mem, List.nil_suffix⟩

end Tries

end Papers.arxiv_2601_16485
