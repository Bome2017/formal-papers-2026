module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Haruki Umezaki, Takuya
   Mieno, Yuto Nakashima, Shunsuke Inenaga, "Online computation of maximal closed substrings",
   arXiv:2607.00612, https://arxiv.org/abs/2607.00612. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Data.List.Infix

/-!
# Strings, Rightmost Occurrences, and Maximal Closed Substrings

This module formalizes Section 2 (Preliminaries) and Lemma 1 (`lem:closed_maximality`,
Appendix A.1) of Shibata, Umezaki, Mieno, Nakashima, and Inenaga, *Online computation of maximal
closed substrings* (`arXiv:2607.00612`).

We reuse `Cslib.Algorithms.Lean.KMP.IsProperBorderLen` and `maxBorderLen` for word borders.

## Main definitions

* `Papers.arxiv_2607_00612.slice`: the substring `T[i..j]` (empty when `i > j`).
* `Papers.arxiv_2607_00612.prefixOf`: the prefix `T_i = T[0..i]` of length `i + 1`.
* `Papers.arxiv_2607_00612.HasLeadingSentinel`: `T` is non-empty and its first character does not
  reappear later in `T`.
* `Papers.arxiv_2607_00612.lastPos`: ending position `lastPos_T(w)` of the rightmost occurrence
  of `w` in `T` (with `lastPos_T(ε) = |T| - 1` when `T ≠ []`).
* `Papers.arxiv_2607_00612.border`: the longest proper border of `w`.
* `Papers.arxiv_2607_00612.occStartPositions`: starting positions of occurrences of `b` in `w`.
* `Papers.arxiv_2607_00612.IsClosed`, `IsLeftMaximalClosed`, `IsRightMaximalClosed`, `IsMCS`,
  `IsMCSuf`: closed substrings, maximal closed substrings (MCSs), and maximal closed suffixes
  (MCSufs).

## Main results

* `Papers.arxiv_2607_00612.isClosed_iff_consecutive_border`: characterization of closed strings of
  length at least 2 via consecutive occurrences of their border.
* `Papers.arxiv_2607_00612.isLeftMaximalClosed_iff`,
  `Papers.arxiv_2607_00612.isRightMaximalClosed_iff`, and
  `Papers.arxiv_2607_00612.closed_maximality`: Lemma 1 (`lem:closed_maximality`) characterizing
  left- and right-maximality of closed substrings.

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean.KMP

section BasicStrings

variable {α : Type*}

/-- Substring `T[i..j]` (0-indexed, inclusive), equal to `[]` whenever `i > j`. -/
@[expose] def slice (T : List α) (i j : ℕ) : List α :=
  (T.drop i).take (j + 1 - i)

/-- Prefix `T_i = T[0..i]` of length `min (i + 1) |T|`. -/
@[expose] def prefixOf (T : List α) (i : ℕ) : List α :=
  T.take (i + 1)

/-- `T` starts with a unique leading sentinel character `$`: `T` is non-empty and `T[0]` does not
occur at any positive index. -/
def HasLeadingSentinel (T : List α) : Prop :=
  ∃ h : 0 < T.length, ∀ i (hi : i < T.length), 0 < i → T[i] ≠ T[0]

theorem hasLeadingSentinel_iff {T : List α} :
    HasLeadingSentinel T ↔ ∃ c rest, T = c :: rest ∧ c ∉ rest := by
  constructor
  · rintro ⟨hpos, huniq⟩
    cases T with
    | nil => simp at hpos
    | cons c rest =>
      refine ⟨c, rest, rfl, fun hmem => ?_⟩
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      have hi' : i + 1 < (c :: rest).length := by simpa using Nat.succ_lt_succ hi
      exact huniq (i + 1) hi' (Nat.succ_pos i) (by simpa using hget)
  · rintro ⟨c, rest, rfl, hnotmem⟩
    refine ⟨by simp, fun i hi hi0 => ?_⟩
    cases i with
    | zero => omega
    | succ j =>
      intro heq
      have hj : j < rest.length := by simpa using Nat.lt_of_succ_lt_succ hi
      have : rest[j] = c := by simpa using heq
      exact hnotmem (this ▸ List.getElem_mem hj)

theorem HasLeadingSentinel.length_pos {T : List α} (h : HasLeadingSentinel T) :
    0 < T.length :=
  h.1

theorem HasLeadingSentinel.ne_nil {T : List α} (h : HasLeadingSentinel T) :
    T ≠ [] :=
  List.ne_nil_of_length_pos h.1

theorem HasLeadingSentinel.take {T : List α} (h : HasLeadingSentinel T) {k : ℕ} (hk : 0 < k) :
    HasLeadingSentinel (T.take k) := by
  obtain ⟨c, rest, rfl, hnotmem⟩ := hasLeadingSentinel_iff.mp h
  cases k with
  | zero => omega
  | succ m =>
    exact hasLeadingSentinel_iff.mpr
      ⟨c, rest.take m, rfl, fun hm => hnotmem (List.mem_of_mem_take hm)⟩

theorem HasLeadingSentinel.prefixOf {T : List α} (h : HasLeadingSentinel T) (i : ℕ) :
    HasLeadingSentinel (prefixOf T i) :=
  h.take (Nat.succ_pos i)

theorem slice_eq_take_drop (T : List α) (i j : ℕ) :
    slice T i j = (T.drop i).take (j + 1 - i) := rfl

theorem slice_of_gt {T : List α} {i j : ℕ} (h : j < i) : slice T i j = [] := by
  simp [slice, Nat.sub_eq_zero_of_le (by omega : j + 1 ≤ i)]

theorem slice_take_of_le {T : List α} {n i j : ℕ} (hj : j < n) :
    slice (T.take n) i j = slice T i j := by
  by_cases hij : i ≤ j
  · simp only [slice, List.drop_take, List.take_take]; congr 1; omega
  · rw [slice_of_gt (by omega), slice_of_gt (by omega)]

theorem slice_to_end_eq_drop {T : List α} {i : ℕ} (hi : i < T.length) :
    slice T i (T.length - 1) = T.drop i := by
  simp only [slice]
  exact List.take_of_length_le (by rw [List.length_drop]; omega)

theorem length_slice {T : List α} {i j : ℕ} (hij : i ≤ j) (hj : j < T.length) :
    (slice T i j).length = j + 1 - i := by
  simp only [slice, List.length_take, List.length_drop]
  omega

theorem slice_ne_nil {T : List α} {i j : ℕ} (hij : i ≤ j) (hj : j < T.length) :
    slice T i j ≠ [] := by
  intro h
  have hlen := length_slice hij hj
  rw [h, List.length_nil] at hlen
  omega

theorem getElem_slice {T : List α} {i j k : ℕ} (hk : k < (slice T i j).length) :
    (slice T i j)[k] = T[i + k]'(by
      simp only [slice, List.length_take, List.length_drop] at hk; omega) := by
  simp [slice]

theorem slice_zero_eq_prefixOf (T : List α) (i : ℕ) : slice T 0 i = prefixOf T i := by
  simp [slice, prefixOf]

theorem length_prefixOf {T : List α} {i : ℕ} (hi : i < T.length) :
    (prefixOf T i).length = i + 1 := by
  simp only [prefixOf, List.length_take]
  omega

theorem getElem_prefixOf {T : List α} {i k : ℕ} (hk : k < (prefixOf T i).length) :
    (prefixOf T i)[k] = T[k]'(by simp only [prefixOf, List.length_take] at hk; omega) := by
  simp [prefixOf]

theorem slice_prefixOf {T : List α} {i l r : ℕ} (hr : r ≤ i) :
    slice (prefixOf T i) l r = slice T l r := by
  by_cases hlr : l ≤ r
  · simp only [slice, prefixOf, List.drop_take, List.take_take]
    congr 1
    omega
  · rw [slice_of_gt (by omega), slice_of_gt (by omega)]

theorem slice_singleton {T : List α} {i : ℕ} (hi : i < T.length) :
    slice T i i = [T[i]] := by
  refine List.ext_getElem ?_ ?_
  · simp [length_slice le_rfl hi]
  · intro k hk1 hk2
    have hk0 : k = 0 := by simpa using hk2
    subst hk0
    simp [getElem_slice]

theorem slice_extend_right {T : List α} {l r : ℕ} (hlr : l ≤ r) (hr : r + 1 < T.length) :
    slice T l (r + 1) = slice T l r ++ [T[r + 1]] := by
  refine List.ext_getElem ?_ ?_
  · rw [length_slice (by omega) hr, List.length_append, length_slice hlr (by omega),
      List.length_singleton]
    omega
  · intro k hk1 hk2
    rw [getElem_slice hk1]
    have hlen : (slice T l r).length = r + 1 - l := length_slice hlr (by omega)
    by_cases hlt : k < (slice T l r).length
    · rw [List.getElem_append_left hlt, getElem_slice hlt]
    · have hk_eq : k = r + 1 - l := by
        rw [List.length_append, hlen, List.length_singleton] at hk2; omega
      rw [List.getElem_append_right (by omega)]
      simp only [hlen, hk_eq, Nat.sub_self, List.getElem_singleton]
      congr 1
      omega

theorem slice_extend_left {T : List α} {l r : ℕ} (hl0 : 0 < l) (hlr : l ≤ r) (hr : r < T.length) :
    slice T (l - 1) r = T[l - 1]'(by omega) :: slice T l r := by
  refine List.ext_getElem ?_ ?_
  · rw [length_slice (by omega) hr, List.length_cons, length_slice hlr hr]
    omega
  · intro k hk1 hk2
    rw [getElem_slice hk1]
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
    | succ m =>
      rw [List.getElem_cons_succ, getElem_slice]
      congr 1
      omega

theorem slice_isSuffix_prefixOf {T : List α} {l r : ℕ} (hr : r < T.length) :
    slice T l r <:+ prefixOf T r := by
  by_cases hlr : l ≤ r
  · refine ⟨T.take l, ?_⟩
    refine List.ext_getElem ?_ ?_
    · rw [List.length_append, List.length_take, length_slice hlr hr, length_prefixOf hr]
      omega
    · intro k hk1 hk2
      rw [getElem_prefixOf hk2]
      have htl : (T.take l).length = l := by rw [List.length_take]; omega
      by_cases hlt : k < l
      · rw [List.getElem_append_left (by omega), List.getElem_take]
      · rw [List.getElem_append_right (by omega), getElem_slice]
        congr 1
        omega
  · rw [slice_of_gt (by omega)]
    exact List.nil_suffix

theorem take_slice {T : List α} {l r k : ℕ} (hk : k ≤ r + 1 - l) :
    (slice T l r).take k = (T.drop l).take k := by
  simp only [slice, List.take_take, Nat.min_eq_left hk]

theorem drop_slice {T : List α} {l r k : ℕ} :
    (slice T l r).drop k = (T.drop (l + k)).take (r + 1 - (l + k)) := by
  simp only [slice, List.drop_take, List.drop_drop]
  congr 1
  omega

theorem slice_eq_of_isSuffix_prefixOf {T w : List α} {j : ℕ} (hj : j < T.length)
    (hsuf : w <:+ prefixOf T j) :
    w.length ≤ j + 1 ∧ slice T (j + 1 - w.length) j = w := by
  have hlen : w.length ≤ j + 1 := by
    have := hsuf.length_le
    rwa [length_prefixOf hj] at this
  refine ⟨hlen, ?_⟩
  by_cases hw : w = []
  · subst hw
    simp [slice_of_gt (Nat.lt_succ_self j)]
  · rw [List.suffix_iff_eq_drop, length_prefixOf hj] at hsuf
    conv_rhs => rw [hsuf]
    simp only [slice, prefixOf, List.drop_take]

theorem isSuffix_prefixOf_iff {T w : List α} {j : ℕ} (hj : j < T.length) :
    w <:+ prefixOf T j ↔ w.length ≤ j + 1 ∧ slice T (j + 1 - w.length) j = w := by
  constructor
  · exact slice_eq_of_isSuffix_prefixOf hj
  · rintro ⟨_, heq⟩
    rw [← heq]
    exact slice_isSuffix_prefixOf hj

theorem slice_reverse_eq_prefix_reverse {T : List α} {k i : ℕ} (hi : i < T.length) :
    (slice T k i).reverse <+: (prefixOf T i).reverse := by
  rw [← List.reverse_suffix, List.reverse_reverse, List.reverse_reverse]
  exact slice_isSuffix_prefixOf hi

end BasicStrings

section LastPos

variable {α : Type*} [DecidableEq α]

/-- Ending positions `j < T.length` of occurrences of `w` in `T` (meaning `w <:+ T[0..j]`).
For `w = []` and `T ≠ []`, this is `{0, ..., |T| - 1}`, matching `lastPos_T(ε) = |T| - 1`. -/
@[expose] def occEndPositions (T w : List α) : Finset ℕ :=
  (Finset.range T.length).filter (fun j => w <:+ prefixOf T j)

/-- Ending position `lastPos_T(w)` of the rightmost occurrence of `w` in `T`, or `none` (`⊥`) if
`w` does not occur in `T`. For `w = []` and `T ≠ []`, equals `some (T.length - 1)`. -/
def lastPos (T w : List α) : Option ℕ :=
  match (occEndPositions T w).max with
  | ⊥ => none
  | (m : ℕ) => some m

theorem mem_occEndPositions_iff {T w : List α} {j : ℕ} :
    j ∈ occEndPositions T w ↔ j < T.length ∧ w <:+ prefixOf T j := by
  simp [occEndPositions]

theorem lastPos_eq_none_iff {T w : List α} :
    lastPos T w = none ↔ occEndPositions T w = ∅ := by
  unfold lastPos
  cases h : (occEndPositions T w).max with
  | bot =>
    simp [Finset.max_eq_bot.mp h]
  | coe m =>
    have hm : m ∈ occEndPositions T w := Finset.mem_of_max h
    simp [Finset.ne_empty_of_mem hm]

theorem lastPos_eq_some_iff {T w : List α} {j : ℕ} :
    lastPos T w = some j ↔
      j < T.length ∧ w <:+ prefixOf T j ∧
        ∀ j', j' < T.length → w <:+ prefixOf T j' → j' ≤ j := by
  unfold lastPos
  constructor
  · intro h
    cases hm : (occEndPositions T w).max with
    | bot => simp [hm] at h
    | coe m =>
      rw [hm] at h
      have hmj : m = j := Option.some.inj h
      subst hmj
      have hmem := mem_occEndPositions_iff.mp (Finset.mem_of_max hm)
      refine ⟨hmem.1, hmem.2, fun j' hj' hsuf => ?_⟩
      exact Finset.le_max_of_eq (mem_occEndPositions_iff.mpr ⟨hj', hsuf⟩) hm
  · rintro ⟨hj, hsuf, hmax⟩
    have hmem : j ∈ occEndPositions T w := mem_occEndPositions_iff.mpr ⟨hj, hsuf⟩
    have hmax_eq : (occEndPositions T w).max = (j : WithBot ℕ) :=
      le_antisymm (Finset.max_le fun j' hj' => by
        obtain ⟨hj'lt, hj'suf⟩ := mem_occEndPositions_iff.mp hj'
        exact WithBot.coe_le_coe.mpr (hmax j' hj'lt hj'suf))
        (Finset.le_max hmem)
    rw [hmax_eq]

theorem lastPos_eq_some_iff_slice {T w : List α} {j : ℕ} :
    lastPos T w = some j ↔
      j < T.length ∧ w.length ≤ j + 1 ∧ slice T (j + 1 - w.length) j = w ∧
        ∀ j', j' < T.length → w.length ≤ j' + 1 →
          slice T (j' + 1 - w.length) j' = w → j' ≤ j := by
  rw [lastPos_eq_some_iff]
  constructor
  · rintro ⟨hj, hsuf, hmax⟩
    obtain ⟨hlen, heq⟩ := (isSuffix_prefixOf_iff hj).mp hsuf
    exact ⟨hj, hlen, heq, fun j' hj' hlen' heq' =>
      hmax j' hj' ((isSuffix_prefixOf_iff hj').mpr ⟨hlen', heq'⟩)⟩
  · rintro ⟨hj, hlen, heq, hmax⟩
    refine ⟨hj, (isSuffix_prefixOf_iff hj).mpr ⟨hlen, heq⟩, fun j' hj' hsuf' => ?_⟩
    obtain ⟨hlen', heq'⟩ := (isSuffix_prefixOf_iff hj').mp hsuf'
    exact hmax j' hj' hlen' heq'

theorem lastPos_nil {T : List α} (hT : 0 < T.length) :
    lastPos T [] = some (T.length - 1) := by
  rw [lastPos_eq_some_iff]
  refine ⟨by omega, List.nil_suffix, fun j' hj' _ => by omega⟩

theorem lastPos_isSome_iff {T w : List α} :
    (lastPos T w).isSome ↔ ∃ j < T.length, w <:+ prefixOf T j := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hjlt, hsuf, _⟩ := lastPos_eq_some_iff.mp hj
    exact ⟨j, hjlt, hsuf⟩
  · rintro ⟨j, hj, hsuf⟩
    have hne : (occEndPositions T w).Nonempty := ⟨j, mem_occEndPositions_iff.mpr ⟨hj, hsuf⟩⟩
    obtain ⟨m, hm⟩ := Finset.max_of_nonempty hne
    have hsome : lastPos T w = some m := by simp [lastPos, hm]
    simp [hsome]

theorem lastPos_isSome_iff_isInfix {T w : List α} (hT : 0 < T.length) :
    (lastPos T w).isSome ↔ w <:+: T := by
  rw [lastPos_isSome_iff]
  constructor
  · rintro ⟨j, _, hsuf⟩
    exact hsuf.isInfix.trans (List.take_prefix (j + 1) T).isInfix
  · intro hinf
    rcases eq_or_ne w [] with rfl | hw
    · exact ⟨0, hT, List.nil_suffix⟩
    · obtain ⟨s, t, hst⟩ := hinf
      have hlen : (s ++ w).length ≤ T.length := by
        have h1 := congrArg List.length hst
        simp only [List.length_append] at h1
        rw [List.length_append]
        omega
      have hpos : 0 < (s ++ w).length := by
        rw [List.length_append]
        exact Nat.add_pos_right _ (List.length_pos_of_ne_nil hw)
      refine ⟨(s ++ w).length - 1, by omega, ⟨s, ?_⟩⟩
      simp only [prefixOf]
      have htake : T.take ((s ++ w).length - 1 + 1) = s ++ w := by
        rw [Nat.sub_add_cancel hpos, ← hst, List.take_left]
      exact htake.symm

theorem lastPos_mono_suffix {T u v : List α} {ju jv : ℕ} (huv : u <:+ v)
    (hu : lastPos T u = some ju) (hv : lastPos T v = some jv) : jv ≤ ju := by
  obtain ⟨_, _, hmaxu⟩ := lastPos_eq_some_iff.mp hu
  obtain ⟨hjv, hsufv, _⟩ := lastPos_eq_some_iff.mp hv
  exact hmaxu jv hjv (huv.trans hsufv)

theorem lastPos_isSome_of_suffix {T u v : List α} (huv : u <:+ v)
    (hv : (lastPos T v).isSome) : (lastPos T u).isSome := by
  obtain ⟨j, hj, hsuf⟩ := lastPos_isSome_iff.mp hv
  exact lastPos_isSome_iff.mpr ⟨j, hj, huv.trans hsuf⟩

theorem lastPos_prefix_singleton_eq_iff {T : List α} {i : ℕ} (hi : 0 < i) (hiT : i < T.length) :
    lastPos (prefixOf T (i - 1)) [T[i]] = some (i - 1) ↔ T[i - 1] = T[i] := by
  have hlen : (prefixOf T (i - 1)).length = i := by
    rw [length_prefixOf (by omega)]; omega
  rw [lastPos_eq_some_iff]
  constructor
  · rintro ⟨_, hsuf, _⟩
    have htake : prefixOf (prefixOf T (i - 1)) (i - 1) = prefixOf T (i - 1) := by
      simp only [prefixOf, List.take_take, Nat.min_self]
    rw [htake] at hsuf
    obtain ⟨_, heq⟩ := slice_eq_of_isSuffix_prefixOf (by omega : i - 1 < T.length) hsuf
    have h1 : i - 1 + 1 - 1 = i - 1 := by omega
    simp only [List.length_singleton, h1, slice_singleton (by omega : i - 1 < T.length),
      List.singleton_inj] at heq
    exact heq
  · intro heq
    refine ⟨by omega, ?_, fun j' hj' _ => by omega⟩
    have htake : prefixOf (prefixOf T (i - 1)) (i - 1) = prefixOf T (i - 1) := by
      simp only [prefixOf, List.take_take, Nat.min_self]
    rw [htake, isSuffix_prefixOf_iff (by omega : i - 1 < T.length)]
    refine ⟨by simp, ?_⟩
    have h1 : i - 1 + 1 - 1 = i - 1 := by omega
    simp only [List.length_singleton, h1, slice_singleton (by omega : i - 1 < T.length), heq]

end LastPos

section ClosedStrings

variable {α : Type*} [DecidableEq α]

/-- The border (longest proper border) of `w`. -/
@[expose] def border (w : List α) : List α :=
  w.take (maxBorderLen w)

theorem length_border {w : List α} (hw : 0 < w.length) :
    (border w).length = maxBorderLen w :=
  List.length_take_of_le (maxBorderLen_lt_length hw).le

theorem border_isPrefix (w : List α) : border w <+: w :=
  List.take_prefix _ w

theorem border_isSuffix {w : List α} (hw : 0 < w.length) : border w <:+ w :=
  (isProperBorderLen_maxBorderLen hw).2

theorem border_eq_nil_of_maxBorderLen_zero {w : List α} (h : maxBorderLen w = 0) :
    border w = [] := by
  simp [border, h]

/-- Starting positions `i` where `b` occurs in `w` (`i + |b| ≤ |w|` and `w[i..i+|b|-1] = b`). -/
@[expose] def occStartPositions (w b : List α) : Finset ℕ :=
  (Finset.range (w.length + 1 - b.length)).filter (fun i => (w.drop i).take b.length = b)

theorem mem_occStartPositions_iff {w b : List α} {i : ℕ} :
    i ∈ occStartPositions w b ↔ i + b.length ≤ w.length ∧ (w.drop i).take b.length = b := by
  simp only [occStartPositions, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, heq⟩
    have hle : b.length ≤ w.length := by
      by_contra hgt
      have hsub : w.length + 1 - b.length = 0 := by omega
      omega
    exact ⟨by omega, heq⟩
  · rintro ⟨hle, heq⟩
    exact ⟨by omega, heq⟩

theorem zero_mem_occStartPositions_of_isPrefix {w b : List α} (h : b <+: w) :
    0 ∈ occStartPositions w b := by
  rw [mem_occStartPositions_iff, Nat.zero_add, List.drop_zero]
  exact ⟨h.length_le, (List.prefix_iff_eq_take.mp h).symm⟩

theorem sub_mem_occStartPositions_of_isSuffix {w b : List α} (h : b <:+ w) :
    w.length - b.length ∈ occStartPositions w b := by
  rw [mem_occStartPositions_iff]
  have hle : b.length ≤ w.length := h.length_le
  refine ⟨by omega, ?_⟩
  have hdrop : w.drop (w.length - b.length) = b := (List.suffix_iff_eq_drop.mp h).symm
  rw [hdrop, List.take_length]

theorem occStartPositions_nil (w : List α) :
    occStartPositions w [] = Finset.range (w.length + 1) := by
  ext i
  simp [occStartPositions]

/-- A non-empty string `w` is *closed* if `|w| = 1` or its longest border occurs exactly twice in
`w` (`main.tex:143-144`). -/
def IsClosed (w : List α) : Prop :=
  w ≠ [] ∧ (w.length = 1 ∨ (occStartPositions w (border w)).card = 2)

theorem isClosed_singleton (a : α) : IsClosed [a] :=
  ⟨List.cons_ne_nil _ _, Or.inl rfl⟩

theorem not_isClosed_nil : ¬ IsClosed ([] : List α) :=
  fun h => h.1 rfl

theorem isClosed_two_iff (a b : α) : IsClosed [a, b] ↔ a = b := by
  constructor
  · rintro ⟨_, h1 | hcard⟩
    · simp at h1
    · by_contra hne
      have hm : maxBorderLen [a, b] = 0 := by
        have hlt : maxBorderLen [a, b] < 2 := by
          simpa using maxBorderLen_lt_length (w := [a, b]) (by simp)
        have hsuf := (isProperBorderLen_maxBorderLen (w := [a, b]) (by simp)).2
        cases h : maxBorderLen [a, b] with
        | zero => rfl
        | succ k =>
          have hk : k = 0 := by omega
          subst hk
          rw [h] at hsuf
          simp only [List.take_succ_cons, List.take_zero] at hsuf
          obtain ⟨p, hp⟩ := hsuf
          cases p with
          | nil => simp at hp
          | cons x ps =>
            cases ps with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp
              exact absurd hp.2.1 hne
            | cons _ _ =>
              have := congrArg List.length hp
              simp at this
      have hcard' : (occStartPositions [a, b] (border [a, b])).card = 3 := by
        simp [border, hm, occStartPositions_nil]
      omega
  · rintro rfl
    refine ⟨List.cons_ne_nil _ _, Or.inr ?_⟩
    have hm : maxBorderLen [a, a] = 1 := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ (maxBorderLen_lt_length (w := [a, a]) (by simp))
      · exact le_maxBorderLen_of_isProperBorderLen ⟨by simp, by simp⟩
    have hocc : occStartPositions [a, a] [a] = {0, 1} := by
      ext i
      simp only [mem_occStartPositions_iff, List.length_cons,
        List.length_nil, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hle, _⟩; omega
      · rintro (rfl | rfl) <;> simp
    simp [border, hm, hocc]

/-- If `|w| ≥ 2` and `w` has no non-empty border, then `w` is not closed (`main.tex:144`). -/
theorem not_isClosed_of_maxBorderLen_zero {w : List α} (hw : 2 ≤ w.length)
    (hm : maxBorderLen w = 0) : ¬ IsClosed w := by
  rintro ⟨_, h1 | hcard⟩
  · omega
  · have : (occStartPositions w (border w)).card = w.length + 1 := by
      simp [border, hm, occStartPositions_nil]
    omega

/-- If `w` is closed and `maxBorderLen w = 0`, then `|w| = 1`. -/
theorem length_eq_one_of_isClosed_maxBorderLen_zero {w : List α} (hc : IsClosed w)
    (hm : maxBorderLen w = 0) : w.length = 1 := by
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hc.1
  by_contra hne
  exact not_isClosed_of_maxBorderLen_zero (by omega) hm hc

/-- Characterization of closed strings of length `≥ 2` via consecutive occurrences of their border
(`main.tex:145-147`). -/
theorem isClosed_iff_consecutive_border {w : List α} (hw : 2 ≤ w.length) :
    IsClosed w ↔
      ∃ b : List α, b ≠ [] ∧ b.length < w.length ∧ b <+: w ∧ b <:+ w ∧
        ∀ i, 0 < i → i + b.length < w.length → (w.drop i).take b.length ≠ b := by
  have hwpos : 0 < w.length := by omega
  constructor
  · intro hc
    have hm_pos : 0 < maxBorderLen w := by
      by_contra h0
      exact not_isClosed_of_maxBorderLen_zero hw (by omega) hc
    have hcard : (occStartPositions w (border w)).card = 2 := by
      rcases hc.2 with h1 | h2
      · omega
      · exact h2
    have hblen : (border w).length = maxBorderLen w := length_border hwpos
    have hblt : (border w).length < w.length := hblen ▸ maxBorderLen_lt_length hwpos
    have h0 : 0 ∈ occStartPositions w (border w) :=
      zero_mem_occStartPositions_of_isPrefix (border_isPrefix w)
    have hend : w.length - (border w).length ∈ occStartPositions w (border w) :=
      sub_mem_occStartPositions_of_isSuffix (border_isSuffix hwpos)
    have hne : (0 : ℕ) ≠ w.length - (border w).length := by omega
    have hpair : ({0, w.length - (border w).length} : Finset ℕ) ⊆
        occStartPositions w (border w) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0
      · exact hend
    have hpair_card : ({0, w.length - (border w).length} : Finset ℕ).card = 2 :=
      Finset.card_pair hne
    have heq_set : occStartPositions w (border w) = {0, w.length - (border w).length} :=
      (Finset.eq_of_subset_of_card_le hpair (by omega)).symm
    refine ⟨border w, List.ne_nil_of_length_pos (by omega), hblt, border_isPrefix w,
      border_isSuffix hwpos, fun i hi0 hilt hocc => ?_⟩
    have hmem : i ∈ occStartPositions w (border w) :=
      mem_occStartPositions_iff.mpr ⟨by omega, hocc⟩
    rw [heq_set] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  · rintro ⟨b, hbne, hblt, hpref, hsuf, hno⟩
    have hmb : maxBorderLen w = b.length := by
      apply le_antisymm
      · by_contra hgt
        have hlt : b.length < maxBorderLen w := by omega
        have hmb_lt : maxBorderLen w < w.length := maxBorderLen_lt_length hwpos
        have hb_suf_border : b <:+ border w :=
          List.suffix_of_suffix_length_le hsuf (border_isSuffix hwpos)
            (by rw [length_border hwpos]; omega)
        have hpos_occ : (w.drop (maxBorderLen w - b.length)).take b.length = b := by
          have htake : (w.take (maxBorderLen w)).drop (maxBorderLen w - b.length) = b := by
            have h1 := List.suffix_iff_eq_drop.mp hb_suf_border
            rw [length_border hwpos] at h1
            exact h1.symm
          conv_rhs => rw [← htake, List.drop_take]
          congr 1
          omega
        exact hno (maxBorderLen w - b.length) (by omega) (by omega) hpos_occ
      · exact le_maxBorderLen_of_isProperBorderLen
          (isProperBorderLen_iff_exists_border.mpr ⟨b, rfl, hblt, hpref, hsuf⟩)
    have hborder_eq : border w = b := by
      rw [border, hmb, ← List.prefix_iff_eq_take.mp hpref]
    refine ⟨List.ne_nil_of_length_pos hwpos, Or.inr ?_⟩
    rw [hborder_eq]
    have hset : occStartPositions w b = {0, w.length - b.length} := by
      ext i
      simp only [mem_occStartPositions_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hle, heq⟩
        by_cases h0 : i = 0
        · exact Or.inl h0
        · by_cases hend : i = w.length - b.length
          · exact Or.inr hend
          · exact absurd heq (hno i (by omega) (by omega))
      · rintro (rfl | rfl)
        · exact mem_occStartPositions_iff.mp (zero_mem_occStartPositions_of_isPrefix hpref)
        · exact mem_occStartPositions_iff.mp (sub_mem_occStartPositions_of_isSuffix hsuf)
    rw [hset]
    exact Finset.card_pair (by omega)

/-- For a closed string `w` of length `≥ 2`, any nonempty proper border with no internal
occurrence must equal `border w`. -/
theorem eq_border_of_consecutive_occ {w b : List α} (hblt : b.length < w.length)
    (hpref : b <+: w) (hsuf : b <:+ w)
    (hno : ∀ i, 0 < i → i + b.length < w.length → (w.drop i).take b.length ≠ b) :
    border w = b := by
  have hwpos : 0 < w.length := by omega
  have hmb : maxBorderLen w = b.length := by
    apply le_antisymm
    · by_contra hgt
      have hlt : b.length < maxBorderLen w := by omega
      have hmb_lt : maxBorderLen w < w.length := maxBorderLen_lt_length hwpos
      have hb_suf_border : b <:+ border w :=
        List.suffix_of_suffix_length_le hsuf (border_isSuffix hwpos)
          (by rw [length_border hwpos]; omega)
      have hpos_occ : (w.drop (maxBorderLen w - b.length)).take b.length = b := by
        have htake : (w.take (maxBorderLen w)).drop (maxBorderLen w - b.length) = b := by
          have h1 := List.suffix_iff_eq_drop.mp hb_suf_border
          rw [length_border hwpos] at h1
          exact h1.symm
        conv_rhs => rw [← htake, List.drop_take]
        congr 1
        omega
      exact hno (maxBorderLen w - b.length) (by omega) (by omega) hpos_occ
    · exact le_maxBorderLen_of_isProperBorderLen
        (isProperBorderLen_iff_exists_border.mpr ⟨b, rfl, hblt, hpref, hsuf⟩)
  rw [border, hmb, ← List.prefix_iff_eq_take.mp hpref]

/-- Appending one character to the right cannot increase `maxBorderLen` by more than `1`. -/
theorem maxBorderLen_append_singleton_le (w : List α) (c : α) :
    maxBorderLen (w ++ [c]) ≤ maxBorderLen w + 1 := by
  by_cases h0 : maxBorderLen (w ++ [c]) = 0
  · omega
  · have hpos : 0 < (w ++ [c]).length := by simp
    have hpb := isProperBorderLen_maxBorderLen hpos
    set k := maxBorderLen (w ++ [c])
    have hklt : k < w.length + 1 := by simpa using hpb.1
    have hpre : (w ++ [c]).take (k - 1) = w.take (k - 1) := by
      rw [List.take_append_of_le_length (by omega)]
    have hsuf_k : (w ++ [c]).take k <:+ w ++ [c] := hpb.2
    have htake_split :
        (w ++ [c]).take k = w.take (k - 1) ++ [(w ++ [c])[k - 1]'(by simp; omega)] := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, List.take_add_one]
      rw [hpre, List.getElem?_eq_getElem (by simp; omega), Option.toList_some]
    rw [htake_split] at hsuf_k
    have hsuf_prev : w.take (k - 1) <:+ w := by
      obtain ⟨p, hp⟩ := hsuf_k
      rw [← List.append_assoc] at hp
      have hlen : (p ++ w.take (k - 1)).length = w.length := by
        have h1 := congrArg List.length hp
        simp only [List.length_append, List.length_singleton] at h1
        rw [List.length_append]
        omega
      exact ⟨p, (List.append_inj hp hlen).1⟩
    have hle : k - 1 ≤ maxBorderLen w :=
      le_maxBorderLen_of_isProperBorderLen ⟨by omega, hsuf_prev⟩
    omega

/-- Prepending one character to the left cannot increase `maxBorderLen` by more than `1`. -/
theorem maxBorderLen_cons_le (a : α) (w : List α) :
    maxBorderLen (a :: w) ≤ maxBorderLen w + 1 := by
  by_cases h0 : maxBorderLen (a :: w) = 0
  · omega
  · have hpb := isProperBorderLen_maxBorderLen (w := a :: w) (by simp)
    set k := maxBorderLen (a :: w)
    have hklt : k < w.length + 1 := by simpa using hpb.1
    have htake_cons : (a :: w).take k = a :: w.take (k - 1) := by
      cases hk : k with
      | zero => omega
      | succ m => simp
    have hsuf : a :: w.take (k - 1) <:+ a :: w := by
      simpa [htake_cons] using hpb.2
    have hsuf_prev : w.take (k - 1) <:+ w := by
      obtain ⟨p, hp⟩ := hsuf
      cases p with
      | nil =>
        have hlen := congrArg List.length hp
        simp only [List.nil_append, List.length_cons, List.length_take] at hlen
        have hmin : min (k - 1) w.length = k - 1 := Nat.min_eq_left (by omega)
        rw [hmin] at hlen
        omega
      | cons x ps =>
        simp only [List.cons_append, List.cons.injEq] at hp
        exact ⟨ps ++ [a], by simpa [List.append_assoc] using hp.2⟩
    have hle : k - 1 ≤ maxBorderLen w :=
      le_maxBorderLen_of_isProperBorderLen ⟨by omega, hsuf_prev⟩
    omega

/-- Left-maximality of a closed substring occurrence `T[l..r]` (`main.tex:148`). -/
def IsLeftMaximalClosed (T : List α) (l r : ℕ) : Prop :=
  l ≤ r ∧ r < T.length ∧ IsClosed (slice T l r) ∧
    (l = 0 ∨ ¬ IsClosed (slice T (l - 1) r))

/-- Right-maximality of a closed substring occurrence `T[l..r]` (`main.tex:148`). -/
def IsRightMaximalClosed (T : List α) (l r : ℕ) : Prop :=
  l ≤ r ∧ r < T.length ∧ IsClosed (slice T l r) ∧
    (r + 1 = T.length ∨ ¬ IsClosed (slice T l (r + 1)))

/-- Maximal closed substring (MCS) occurrence `T[l..r]` (`main.tex:149`). -/
def IsMCS (T : List α) (l r : ℕ) : Prop :=
  IsLeftMaximalClosed T l r ∧ IsRightMaximalClosed T l r

/-- Maximal closed suffix (MCSuf) occurrence `T[l..|T|-1]` (`main.tex:150`). -/
def IsMCSuf (T : List α) (l : ℕ) : Prop :=
  0 < T.length ∧ IsMCS T l (T.length - 1)

theorem isMCSuf_iff_isLeftMaximalClosed {T : List α} {l : ℕ} (hT : 0 < T.length) :
    IsMCSuf T l ↔ IsLeftMaximalClosed T l (T.length - 1) := by
  constructor
  · exact fun h => h.2.1
  · intro h
    exact ⟨hT, h, h.1, h.2.1, h.2.2.1, Or.inl (by omega)⟩

omit [DecidableEq α] in
private theorem isSuffix_append_singleton {u v : List α} (h : u <:+ v) (c : α) :
    u ++ [c] <:+ v ++ [c] := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, by rw [← List.append_assoc, hp]⟩

/-- **Lemma 1, Part 2 (`lem:closed_maximality`, `main.tex:158`)**:
Let `s = T[l..r]` be a closed substring with border length `m = maxBorderLen s`.
Then `s` is right-maximal iff `r = |T| - 1` or `T[l + m] ≠ T[r + 1]`. -/
theorem isRightMaximalClosed_iff {T : List α} {l r : ℕ} (hlr : l ≤ r) (hr : r < T.length)
    (hclosed : IsClosed (slice T l r)) :
    IsRightMaximalClosed T l r ↔
      r + 1 = T.length ∨
        ∃ hr' : r + 1 < T.length,
          T[l + maxBorderLen (slice T l r)]'(by
            have h1 := length_slice hlr hr
            have h2 := maxBorderLen_lt_length (w := slice T l r) (by omega)
            omega) ≠ T[r + 1]'hr' := by
  have hslen : (slice T l r).length = r + 1 - l := length_slice hlr hr
  have hspos : 0 < (slice T l r).length := by omega
  have hmlt : maxBorderLen (slice T l r) < (slice T l r).length := maxBorderLen_lt_length hspos
  have hmlt' : maxBorderLen (slice T l r) < r + 1 - l := hslen ▸ hmlt
  have hlm_lt : l + maxBorderLen (slice T l r) < T.length := by omega
  unfold IsRightMaximalClosed
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, _, hend | hnot⟩
    · exact Or.inl hend
    · by_cases hend' : r + 1 = T.length
      · exact Or.inl hend'
      right
      have hr' : r + 1 < T.length := by omega
      refine ⟨hr', fun heq => hnot ?_⟩
      rw [slice_extend_right hlr hr']
      by_cases hm0 : maxBorderLen (slice T l r) = 0
      · have hs1 : (slice T l r).length = 1 :=
          length_eq_one_of_isClosed_maxBorderLen_zero hclosed hm0
        have hlr_eq : l = r := by omega
        subst hlr_eq
        rw [slice_singleton hr]
        exact (isClosed_two_iff _ _).mpr (by simpa [hm0] using heq)
      · have hs2 : 2 ≤ (slice T l r).length := by omega
        obtain ⟨b, hbne, hblt, hpref, hsuf, hno⟩ :=
          (isClosed_iff_consecutive_border hs2).mp hclosed
        have hbe : b = border (slice T l r) :=
          (eq_border_of_consecutive_occ hblt hpref hsuf hno).symm
        have hblen : b.length = maxBorderLen (slice T l r) := by
          rw [hbe, length_border hspos]
        have hsm : (slice T l r)[maxBorderLen (slice T l r)]'hmlt =
            T[l + maxBorderLen (slice T l r)]'hlm_lt := getElem_slice hmlt
        have hpref' : b ++ [T[r + 1]'hr'] <+: slice T l r ++ [T[r + 1]'hr'] := by
          have hsm_eq : (slice T l r)[maxBorderLen (slice T l r)]'hmlt = T[r + 1]'hr' :=
            hsm.trans heq
          have htake : (slice T l r).take (maxBorderLen (slice T l r) + 1) =
              b ++ [T[r + 1]'hr'] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hmlt, Option.toList_some, hsm_eq, hbe]
            rfl
          rw [← htake]
          exact (List.take_prefix _ _).trans (List.prefix_append _ _)
        have hsuf' : b ++ [T[r + 1]'hr'] <:+ slice T l r ++ [T[r + 1]'hr'] :=
          isSuffix_append_singleton hsuf (T[r + 1]'hr')
        have hlen2 : 2 ≤ (slice T l r ++ [T[r + 1]'hr']).length := by
          rw [List.length_append, List.length_singleton]; omega
        have hblt' : (b ++ [T[r + 1]'hr']).length < (slice T l r ++ [T[r + 1]'hr']).length := by
          rw [List.length_append, List.length_append, List.length_singleton]; omega
        refine (isClosed_iff_consecutive_border hlen2).mpr
          ⟨b ++ [T[r + 1]'hr'], by simp, hblt', hpref', hsuf', ?_⟩
        intro i hi0 hilt hocc
        have hilt_s : i + b.length < (slice T l r).length := by
          rw [List.length_append, List.length_append, List.length_singleton] at hilt; omega
        have htake_b : ((slice T l r).drop i).take b.length = b := by
          have hdrop_eq : ((slice T l r ++ [T[r + 1]'hr']).drop i).take (b.length + 1) =
              b ++ [T[r + 1]'hr'] := by
            simpa [List.length_append] using hocc
          have hsub : ((slice T l r ++ [T[r + 1]'hr']).drop i).take b.length = b := by
            have h1 := congrArg (List.take b.length) hdrop_eq
            rw [List.take_take, Nat.min_eq_left (Nat.le_succ _), List.take_left] at h1
            exact h1
          rwa [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by rw [List.length_drop]; omega)] at hsub
        exact hno i hi0 hilt_s htake_b
  · intro h
    refine ⟨hlr, hr, hclosed, ?_⟩
    rcases h with hend | ⟨hr', hne⟩
    · exact Or.inl hend
    · right
      intro hcl'
      rw [slice_extend_right hlr hr'] at hcl'
      by_cases hm0 : maxBorderLen (slice T l r) = 0
      · have hs1 : (slice T l r).length = 1 :=
          length_eq_one_of_isClosed_maxBorderLen_zero hclosed hm0
        have hlr_eq : l = r := by omega
        subst hlr_eq
        rw [slice_singleton hr] at hcl'
        exact hne (by simpa [hm0] using (isClosed_two_iff _ _).mp hcl')
      · set s := slice T l r
        set m := maxBorderLen s
        set s' := s ++ [T[r + 1]'hr']
        have hs'len : s'.length = s.length + 1 := by simp [s']
        have hs'2 : 2 ≤ s'.length := by omega
        set d := border s'
        have hd_le : maxBorderLen s' ≤ m + 1 := maxBorderLen_append_singleton_le s (T[r + 1]'hr')
        have hd_pos : 0 < maxBorderLen s' := by
          by_contra h0
          exact not_isClosed_of_maxBorderLen_zero hs'2 (by omega) hcl'
        have hdlen : d.length = maxBorderLen s' := length_border (by omega)
        have hd_eq : maxBorderLen s' = m + 1 := by
          by_contra hneq
          have hd_le_m : d.length ≤ m := by omega
          have hocc_mid : (s.drop (s.length - m)).take d.length = d := by
            have hb_suf : s.take m = s.drop (s.length - m) :=
              (isProperBorderLen_iff_take_eq_drop.mp (isProperBorderLen_maxBorderLen hspos)).2
            have hd_pref : d = s'.take (maxBorderLen s') := rfl
            have hd_pref_s : d = s.take d.length := by
              rw [hdlen, hd_pref]
              exact List.take_append_of_le_length (by omega)
            rw [← hb_suf, List.take_take, Nat.min_eq_left hd_le_m, ← hd_pref_s]
          have hocc_mid' : (s'.drop (s.length - m)).take d.length = d := by
            change ((s ++ [T[r + 1]'hr']).drop (s.length - m)).take d.length = d
            rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by rw [List.length_drop]; omega)]
            exact hocc_mid
          obtain ⟨b', _, hb'lt, hb'pref, hb'suf, hb'no⟩ :=
            (isClosed_iff_consecutive_border hs'2).mp hcl'
          have hb'_eq : b' = d :=
            (eq_border_of_consecutive_occ hb'lt hb'pref hb'suf hb'no).symm
          subst hb'_eq
          exact hb'no (s.length - m) (by omega) (by omega) hocc_mid'
        have hd_pref := border_isPrefix s'
        have hd_suf := border_isSuffix (w := s') (by omega)
        have hd_get_pref : d[m]'(by omega) = s'[m]'(by omega) := by
          have h1 : d = s'.take (m + 1) := by
            have h0 : d = s'.take d.length := List.prefix_iff_eq_take.mp hd_pref
            rwa [hdlen, hd_eq] at h0
          calc
            d[m]'(by omega) = (s'.take (m + 1))[m]'(by rw [List.length_take]; omega) := by
              simp only [h1]
            _ = s'[m]'(by omega) := List.getElem_take
        have hd_get_suf : d[m]'(by omega) = s'[s.length]'(by omega) := by
          have h1 : d = s'.drop (s'.length - (m + 1)) := by
            have h0 : d = s'.drop (s'.length - d.length) := List.suffix_iff_eq_drop.mp hd_suf
            rwa [hdlen, hd_eq] at h0
          calc
            d[m]'(by omega) = (s'.drop (s'.length - (m + 1)))[m]'(by
                rw [List.length_drop]; omega) := by
              simp only [h1]
            _ = s'[s'.length - (m + 1) + m]'(by omega) := List.getElem_drop
            _ = s'[s.length]'(by omega) := by congr 1; omega
        have hlhs : s'[m]'(by omega) = T[l + m]'hlm_lt := by
          have hm_lt_app : m < (s ++ [T[r + 1]'hr']).length := by
            rw [List.length_append, List.length_singleton]; omega
          change (s ++ [T[r + 1]'hr'])[m]'hm_lt_app = T[l + m]'hlm_lt
          rw [List.getElem_append_left hmlt, getElem_slice hmlt]
        have hrhs : s'[s.length]'(by omega) = T[r + 1]'hr' := by
          simp [s']
        exact hne (hlhs.symm.trans (hd_get_pref.symm.trans (hd_get_suf.trans hrhs)))

/-- **Lemma 1, Part 1 (`lem:closed_maximality`, `main.tex:157`)**:
Let `s = T[l..r]` be a closed substring with border length `m = maxBorderLen s`.
Then `s` is left-maximal iff `l = 0` or `T[l - 1] ≠ T[r - m]`. -/
theorem isLeftMaximalClosed_iff {T : List α} {l r : ℕ} (hlr : l ≤ r) (hr : r < T.length)
    (hclosed : IsClosed (slice T l r)) :
    IsLeftMaximalClosed T l r ↔
      l = 0 ∨
        ∃ hl0 : 0 < l,
          T[l - 1]'(by omega) ≠ T[r - maxBorderLen (slice T l r)]'(by omega) := by
  have hslen : (slice T l r).length = r + 1 - l := length_slice hlr hr
  have hspos : 0 < (slice T l r).length := by omega
  have hmlt : maxBorderLen (slice T l r) < (slice T l r).length := maxBorderLen_lt_length hspos
  have hmlt' : maxBorderLen (slice T l r) < r + 1 - l := hslen ▸ hmlt
  unfold IsLeftMaximalClosed
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, _, h0 | hnot⟩
    · exact Or.inl h0
    · by_cases h0' : l = 0
      · exact Or.inl h0'
      right
      have hl0 : 0 < l := by omega
      refine ⟨hl0, fun heq => hnot ?_⟩
      rw [slice_extend_left hl0 hlr hr]
      by_cases hm0 : maxBorderLen (slice T l r) = 0
      · have hs1 : (slice T l r).length = 1 :=
          length_eq_one_of_isClosed_maxBorderLen_zero hclosed hm0
        have hlr_eq : l = r := by omega
        subst hlr_eq
        rw [slice_singleton hr]
        exact (isClosed_two_iff _ _).mpr (by simpa [hm0] using heq)
      · set s := slice T l r
        set m := maxBorderLen s
        have hs_eq : s.length = r + 1 - l := hslen
        have hm_lt_s : m < s.length := hmlt
        have hs2 : 2 ≤ s.length := by omega
        obtain ⟨b, _, hblt, hpref, hsuf, hno⟩ :=
          (isClosed_iff_consecutive_border hs2).mp hclosed
        have hbe : b = border s := (eq_border_of_consecutive_occ hblt hpref hsuf hno).symm
        have hblen : b.length = m := by rw [hbe, length_border hspos]
        have hpref' : T[l - 1]'(by omega) :: b <+: T[l - 1]'(by omega) :: s :=
          List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
        have hsuf' : T[l - 1]'(by omega) :: b <:+ T[l - 1]'(by omega) :: s := by
          have hdrop_eq : s.drop (s.length - m) = b := by
            have h1 := (List.suffix_iff_eq_drop.mp hsuf).symm
            rwa [hblen] at h1
          have hchar : s[s.length - m - 1]'(by omega) = T[l - 1]'(by omega) := by
            have hlt_sl : s.length - m - 1 < (slice T l r).length := by
              change s.length - m - 1 < s.length; omega
            have hg := getElem_slice hlt_sl
            rw [hg, heq]
            congr 1
            change l + (s.length - m - 1) = r - m
            omega
          have hdrop_prev : s.drop (s.length - m - 1) = T[l - 1]'(by omega) :: b := by
            rw [List.drop_eq_getElem_cons (by omega), hchar]
            have hidx : s.length - m - 1 + 1 = s.length - m := by omega
            rw [hidx, hdrop_eq]
          have hssuf : T[l - 1]'(by omega) :: b <:+ s :=
            ⟨s.take (s.length - m - 1), by rw [← hdrop_prev, List.take_append_drop]⟩
          exact hssuf.trans (List.suffix_cons _ s)
        have hlen2 : 2 ≤ (T[l - 1]'(by omega) :: s).length := by rw [List.length_cons]; omega
        have hblt' : (T[l - 1]'(by omega) :: b).length < (T[l - 1]'(by omega) :: s).length := by
          rw [List.length_cons, List.length_cons]; omega
        refine (isClosed_iff_consecutive_border hlen2).mpr
          ⟨T[l - 1]'(by omega) :: b, List.cons_ne_nil _ _, hblt', hpref', hsuf', ?_⟩
        intro i hi0 hilt hocc
        cases i with
        | zero => omega
        | succ j =>
          have hocc_s : (s.drop j).take (b.length + 1) = T[l - 1]'(by omega) :: b := by
            simpa [List.length_cons] using hocc
          have htake_b : (s.drop (j + 1)).take b.length = b := by
            have hj_lt_s : j < s.length := by
              rw [List.length_cons, List.length_cons] at hilt; omega
            rw [List.drop_eq_getElem_cons hj_lt_s, List.take_succ_cons] at hocc_s
            exact (List.cons.inj hocc_s).2
          have hj_lt : j + 1 + b.length < s.length := by
            rw [List.length_cons, List.length_cons] at hilt; omega
          exact hno (j + 1) (Nat.succ_pos j) hj_lt htake_b
  · intro h
    refine ⟨hlr, hr, hclosed, ?_⟩
    rcases h with h0 | ⟨hl0, hne⟩
    · exact Or.inl h0
    · right
      intro hcl'
      rw [slice_extend_left hl0 hlr hr] at hcl'
      by_cases hm0 : maxBorderLen (slice T l r) = 0
      · have hs1 : (slice T l r).length = 1 :=
          length_eq_one_of_isClosed_maxBorderLen_zero hclosed hm0
        have hlr_eq : l = r := by omega
        subst hlr_eq
        rw [slice_singleton hr] at hcl'
        exact hne (by simpa [hm0] using (isClosed_two_iff _ _).mp hcl')
      · set s := slice T l r
        set m := maxBorderLen s
        have hs_eq : s.length = r + 1 - l := hslen
        have hm_lt_s : m < s.length := hmlt
        set s' := T[l - 1]'(by omega) :: s
        have hs'len : s'.length = s.length + 1 := by simp [s']
        have hs'2 : 2 ≤ s'.length := by omega
        set d := border s'
        have hd_le : maxBorderLen s' ≤ m + 1 := maxBorderLen_cons_le _ s
        have hd_pos : 0 < maxBorderLen s' := by
          by_contra h0
          exact not_isClosed_of_maxBorderLen_zero hs'2 (by omega) hcl'
        have hdlen : d.length = maxBorderLen s' := length_border (by omega)
        have hd_eq : maxBorderLen s' = m + 1 := by
          by_contra hneq
          have hd_le_m : d.length ≤ m := by omega
          have hd_suf_s : d = s.drop (s.length - d.length) := by
            have hd_suf := border_isSuffix (w := s') (by omega)
            have hdrop : d = s'.drop (s'.length - d.length) := List.suffix_iff_eq_drop.mp hd_suf
            have hpos_sub : s'.length - d.length = (s.length - d.length) + 1 := by omega
            rw [hpos_sub] at hdrop
            simpa [s'] using hdrop
          have hocc_mid : (s'.drop (1 + m - d.length)).take d.length = d := by
            have hpos1 : 1 + m - d.length = (m - d.length) + 1 := by omega
            rw [hpos1]
            change ((T[l - 1]'(by omega) :: s).drop ((m - d.length) + 1)).take d.length = d
            rw [List.drop_succ_cons]
            have hb_eq : s.take m = s.drop (s.length - m) :=
              (isProperBorderLen_iff_take_eq_drop.mp (isProperBorderLen_maxBorderLen hspos)).2
            have h1 : (s.drop (m - d.length)).take d.length = (s.take m).drop (m - d.length) := by
              rw [List.drop_take]
              congr 1
              omega
            rw [h1, hb_eq, List.drop_drop]
            have h2 : s.length - m + (m - d.length) = s.length - d.length := by omega
            rw [h2, ← hd_suf_s]
          obtain ⟨b', _, hb'lt, hb'pref, hb'suf, hb'no⟩ :=
            (isClosed_iff_consecutive_border hs'2).mp hcl'
          have hb'_eq : b' = d :=
            (eq_border_of_consecutive_occ hb'lt hb'pref hb'suf hb'no).symm
          subst hb'_eq
          exact hb'no (1 + m - d.length) (by omega) (by omega) hocc_mid
        have hd_pref := border_isPrefix s'
        have hd_suf := border_isSuffix (w := s') (by omega)
        have hd_get_pref : d[0]'(by omega) = T[l - 1]'(by omega) := by
          have h1 : d = s'.take (m + 1) := by
            have h0 : d = s'.take d.length := List.prefix_iff_eq_take.mp hd_pref
            rwa [hdlen, hd_eq] at h0
          calc
            d[0]'(by omega) = (s'.take (m + 1))[0]'(by rw [List.length_take]; omega) := by
              simp only [h1]
            _ = s'[0]'(by omega) := List.getElem_take
            _ = T[l - 1]'(by omega) := rfl
        have hd_get_suf : d[0]'(by omega) = s'[s.length - m]'(by omega) := by
          have h1 : d = s'.drop (s'.length - (m + 1)) := by
            have h0 : d = s'.drop (s'.length - d.length) := List.suffix_iff_eq_drop.mp hd_suf
            rwa [hdlen, hd_eq] at h0
          calc
            d[0]'(by omega) = (s'.drop (s'.length - (m + 1)))[0]'(by
                rw [List.length_drop]; omega) := by
              simp only [h1]
            _ = s'[s'.length - (m + 1) + 0]'(by omega) := List.getElem_drop
            _ = s'[s.length - m]'(by omega) := by congr 1; omega
        have hrhs : s'[s.length - m]'(by omega) = T[r - m]'(by omega) := by
          have hpos_sub : s.length - m = (s.length - m - 1) + 1 := by omega
          calc
            s'[s.length - m]'(by omega) =
                (T[l - 1]'(by omega) :: s)[(s.length - m - 1) + 1]'(by simp; omega) := by
              congr 1
            _ = s[s.length - m - 1]'(by omega) := List.getElem_cons_succ _ _ _ _
            _ = T[r - m]'(by omega) := by
              have hlt_sl : s.length - m - 1 < (slice T l r).length := by
                change s.length - m - 1 < s.length; omega
              rw [getElem_slice hlt_sl]
              congr 1
              omega
        exact hne (hd_get_pref.symm.trans (hd_get_suf.trans hrhs))

/-- **Lemma 1 (`lem:closed_maximality`, `main.tex:153-160`)**: combined characterization of left-
and right-maximality for any closed substring `s = T[l..r]` with border length `m =
  maxBorderLen s`. -/
theorem closed_maximality {T : List α} {l r : ℕ} (hlr : l ≤ r) (hr : r < T.length)
    (hclosed : IsClosed (slice T l r)) :
    (IsLeftMaximalClosed T l r ↔
      l = 0 ∨ ∃ hl0 : 0 < l,
        T[l - 1]'(by omega) ≠ T[r - maxBorderLen (slice T l r)]'(by omega)) ∧
    (IsRightMaximalClosed T l r ↔
      r + 1 = T.length ∨ ∃ hr' : r + 1 < T.length,
        T[l + maxBorderLen (slice T l r)]'(by
          have h1 := length_slice hlr hr
          have h2 := maxBorderLen_lt_length (w := slice T l r) (by omega)
          omega) ≠ T[r + 1]'hr') :=
  ⟨isLeftMaximalClosed_iff hlr hr hclosed, isRightMaximalClosed_iff hlr hr hclosed⟩

theorem IsClosed.ne_nil {w : List α} (h : IsClosed w) : w ≠ [] := h.1

theorem IsLeftMaximalClosed.le {T : List α} {l r : ℕ} (h : IsLeftMaximalClosed T l r) :
    l ≤ r := h.1

theorem IsLeftMaximalClosed.lt {T : List α} {l r : ℕ} (h : IsLeftMaximalClosed T l r) :
    r < T.length := h.2.1

theorem IsLeftMaximalClosed.isClosed {T : List α} {l r : ℕ} (h : IsLeftMaximalClosed T l r) :
    IsClosed (slice T l r) := h.2.2.1

theorem IsRightMaximalClosed.le {T : List α} {l r : ℕ} (h : IsRightMaximalClosed T l r) :
    l ≤ r := h.1

theorem IsRightMaximalClosed.lt {T : List α} {l r : ℕ} (h : IsRightMaximalClosed T l r) :
    r < T.length := h.2.1

theorem IsRightMaximalClosed.isClosed {T : List α} {l r : ℕ} (h : IsRightMaximalClosed T l r) :
    IsClosed (slice T l r) := h.2.2.1

theorem isMCS_iff {T : List α} {l r : ℕ} :
    IsMCS T l r ↔ IsLeftMaximalClosed T l r ∧ IsRightMaximalClosed T l r := Iff.rfl

theorem isMCSuf_iff {T : List α} {l : ℕ} :
    IsMCSuf T l ↔ 0 < T.length ∧ IsMCS T l (T.length - 1) := Iff.rfl

theorem IsMCS.left {T : List α} {l r : ℕ} (h : IsMCS T l r) : IsLeftMaximalClosed T l r := h.1

theorem IsMCS.right {T : List α} {l r : ℕ} (h : IsMCS T l r) : IsRightMaximalClosed T l r := h.2

theorem IsMCS.le {T : List α} {l r : ℕ} (h : IsMCS T l r) : l ≤ r := h.1.1

theorem IsMCS.lt {T : List α} {l r : ℕ} (h : IsMCS T l r) : r < T.length := h.1.2.1

theorem IsMCS.isClosed {T : List α} {l r : ℕ} (h : IsMCS T l r) :
    IsClosed (slice T l r) := h.1.2.2.1

theorem IsMCSuf.length_pos {T : List α} {l : ℕ} (h : IsMCSuf T l) : 0 < T.length := h.1

theorem IsMCSuf.isMCS {T : List α} {l : ℕ} (h : IsMCSuf T l) : IsMCS T l (T.length - 1) := h.2

theorem IsMCSuf.le {T : List α} {l : ℕ} (h : IsMCSuf T l) : l ≤ T.length - 1 := h.2.le

theorem IsMCSuf.isClosed {T : List α} {l : ℕ} (h : IsMCSuf T l) :
    IsClosed (slice T l (T.length - 1)) := h.2.isClosed

omit [DecidableEq α] in
theorem slice_append_singleton_of_lt {T : List α} {c : α} {l r : ℕ} (hr : r < T.length) :
    slice (T ++ [c]) l r = slice T l r := by
  by_cases hlr : l ≤ r
  · rw [slice, slice, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · rw [slice_of_gt (by omega), slice_of_gt (by omega)]

theorem isLeftMaximalClosed_append_singleton_iff {T : List α} {c : α} {l r : ℕ}
    (hr : r < T.length) :
    IsLeftMaximalClosed (T ++ [c]) l r ↔ IsLeftMaximalClosed T l r := by
  unfold IsLeftMaximalClosed
  have hlt : r < T.length + 1 := by omega
  rw [slice_append_singleton_of_lt hr, slice_append_singleton_of_lt hr]
  simp [hr, hlt]

theorem isRightMaximalClosed_append_singleton_iff_lt {T : List α} {c : α} {l r : ℕ}
    (hr : r + 1 < T.length) :
    IsRightMaximalClosed (T ++ [c]) l r ↔ IsRightMaximalClosed T l r := by
  unfold IsRightMaximalClosed
  have hlt1 : r < T.length := by omega
  have hlt2 : r < T.length + 1 := by omega
  have hne1 : r + 1 ≠ T.length := by omega
  have hne2 : r ≠ T.length := by omega
  rw [slice_append_singleton_of_lt hlt1, slice_append_singleton_of_lt hr]
  simp [hlt1, hlt2, hne1, hne2]

theorem isMCS_append_singleton_iff {T : List α} {c : α} {l r : ℕ} :
    IsMCS (T ++ [c]) l r ↔
      (r + 1 < T.length ∧ IsMCS T l r) ∨
      (r + 1 = T.length ∧ IsMCSuf T l ∧
        ∃ hlt : l + maxBorderLen (slice T l r) < T.length,
          T[l + maxBorderLen (slice T l r)]'hlt ≠ c) ∨
      (r = T.length ∧ IsMCSuf (T ++ [c]) l) := by
  constructor
  · intro hm
    have hr_lt : r < T.length + 1 := by simpa using hm.lt
    rcases lt_trichotomy r T.length with hlt | rfl | hgt
    · by_cases hlt1 : r + 1 < T.length
      · exact Or.inl ⟨hlt1, (isLeftMaximalClosed_append_singleton_iff hlt).mp hm.left,
          (isRightMaximalClosed_append_singleton_iff_lt hlt1).mp hm.right⟩
      · have hr_eq : r + 1 = T.length := by omega
        have hTpos : 0 < T.length := by omega
        have hr_sub : r = T.length - 1 := by omega
        have hlm_T : IsLeftMaximalClosed T l r :=
          (isLeftMaximalClosed_append_singleton_iff hlt).mp hm.left
        have hmcsuf_T : IsMCSuf T l :=
          (isMCSuf_iff_isLeftMaximalClosed hTpos).mpr (hr_sub ▸ hlm_T)
        have hcl_app : IsClosed (slice (T ++ [c]) l r) := hm.isClosed
        have hrm := (isRightMaximalClosed_iff hm.le hm.lt hcl_app).mp hm.right
        rcases hrm with hend | ⟨hr', hne⟩
        · simp at hend; omega
        · have hlr := hm.le
          have hlen_s : (slice T l r).length = r + 1 - l := length_slice hlr hlt
          have hmb_lt : maxBorderLen (slice T l r) < (slice T l r).length :=
            maxBorderLen_lt_length (by omega)
          have hlt_lm : l + maxBorderLen (slice T l r) < T.length := by omega
          refine Or.inr (Or.inl ⟨hr_eq, hmcsuf_T, hlt_lm, ?_⟩)
          have h1 : (T ++ [c])[l + maxBorderLen (slice (T ++ [c]) l r)]'(by
              rw [slice_append_singleton_of_lt hlt, List.length_append, List.length_singleton]
              omega) =
              T[l + maxBorderLen (slice T l r)]'hlt_lm := by
            simp only [slice_append_singleton_of_lt hlt, List.getElem_append_left hlt_lm]
          have h2 : (T ++ [c])[r + 1]'hr' = c := by simp [hr_eq]
          exact fun heq => hne (h1.trans (heq.trans h2.symm))
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      exact ⟨by simp, by simpa using hm⟩
    · omega
  · rintro (⟨hlt1, hm⟩ | ⟨hr_eq, hmcsuf, hlt_lm, hne⟩ | ⟨rfl, hmcsuf⟩)
    · exact ⟨(isLeftMaximalClosed_append_singleton_iff (by omega)).mpr hm.left,
        (isRightMaximalClosed_append_singleton_iff_lt hlt1).mpr hm.right⟩
    · have hlt : r < T.length := by omega
      have hr_sub : r = T.length - 1 := by omega
      have hlm_T : IsLeftMaximalClosed T l r :=
        hr_sub ▸ (isMCSuf_iff_isLeftMaximalClosed (by omega)).mp hmcsuf
      have hlm_app : IsLeftMaximalClosed (T ++ [c]) l r :=
        (isLeftMaximalClosed_append_singleton_iff hlt).mpr hlm_T
      refine ⟨hlm_app, ?_⟩
      rw [isRightMaximalClosed_iff hlm_app.le hlm_app.lt hlm_app.isClosed]
      right
      refine ⟨by simp; omega, ?_⟩
      have h1 : (T ++ [c])[l + maxBorderLen (slice (T ++ [c]) l r)]'(by
          rw [slice_append_singleton_of_lt hlt, List.length_append, List.length_singleton]
          omega) =
          T[l + maxBorderLen (slice T l r)]'hlt_lm := by
        simp only [slice_append_singleton_of_lt hlt, List.getElem_append_left hlt_lm]
      have h2 : (T ++ [c])[r + 1]'(by simp; omega) = c := by simp [hr_eq]
      exact fun heq => hne (h1.symm.trans (heq.trans h2))
    · simpa using hmcsuf.isMCS

section SentinelEmbedding

variable {β : Type*} [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
theorem isProperBorderLen_map_iff {f : α → β} (hf : Function.Injective f) (w : List α) (k : ℕ) :
    IsProperBorderLen (w.map f) k ↔ IsProperBorderLen w k := by
  unfold IsProperBorderLen
  rw [List.length_map, ← List.map_take]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨w.take p.length, ?_⟩
    apply List.map_injective_iff.mpr hf
    rw [List.map_append, ← hp]
    congr 1
    have h1 := congrArg (List.take p.length) hp
    rw [List.take_left, ← List.map_take] at h1
    exact h1.symm
  · rintro ⟨p, hp⟩
    exact ⟨p.map f, by rw [← List.map_append, hp]⟩

theorem maxBorderLen_map {f : α → β} (hf : Function.Injective f) (w : List α) :
    maxBorderLen (w.map f) = maxBorderLen w := by
  by_cases hw : w = []
  · subst hw; rfl
  · have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
    have hwpos' : 0 < (w.map f).length := by simpa using hwpos
    apply le_antisymm
    · exact le_maxBorderLen_of_isProperBorderLen
        ((isProperBorderLen_map_iff hf w _).mp (isProperBorderLen_maxBorderLen hwpos'))
    · exact le_maxBorderLen_of_isProperBorderLen
        ((isProperBorderLen_map_iff hf w _).mpr (isProperBorderLen_maxBorderLen hwpos))

theorem border_map {f : α → β} (hf : Function.Injective f) (w : List α) :
    border (w.map f) = (border w).map f := by
  simp [border, maxBorderLen_map hf, List.map_take]

theorem occStartPositions_map {f : α → β} (hf : Function.Injective f) (w b : List α) :
    occStartPositions (w.map f) (b.map f) = occStartPositions w b := by
  ext i
  simp only [mem_occStartPositions_iff, List.length_map, ← List.map_drop, ← List.map_take,
    (List.map_injective_iff.mpr hf).eq_iff]

theorem isClosed_map_iff {f : α → β} (hf : Function.Injective f) (w : List α) :
    IsClosed (w.map f) ↔ IsClosed w := by
  unfold IsClosed
  simp only [ne_eq, List.map_eq_nil_iff, List.length_map, border_map hf, occStartPositions_map hf]

omit [DecidableEq α] [DecidableEq β] in
theorem hasLeadingSentinel_cons_fresh {f : α → β} {s : β} (hfresh : ∀ a, f a ≠ s) (T : List α) :
    HasLeadingSentinel (s :: T.map f) := by
  rw [hasLeadingSentinel_iff]
  refine ⟨s, T.map f, rfl, ?_⟩
  simp only [List.mem_map, not_exists, not_and]
  exact fun a _ => hfresh a

omit [DecidableEq α] [DecidableEq β] in
theorem slice_cons_fresh_succ {f : α → β} (s : β) (T : List α) (l r : ℕ) :
    slice (s :: T.map f) (l + 1) (r + 1) = (slice T l r).map f := by
  simp only [slice, List.drop_succ_cons, ← List.map_drop, ← List.map_take]
  congr 2; omega

omit [DecidableEq α] in
theorem not_isClosed_cons_fresh_of_ne_nil {f : α → β} {s : β} (hfresh : ∀ a, f a ≠ s)
    {w : List α} (hw : w ≠ []) : ¬ IsClosed (s :: w.map f) := by
  have h2 : 2 ≤ (s :: w.map f).length := by
    have := List.length_pos_of_ne_nil hw; simp; omega
  apply not_isClosed_of_maxBorderLen_zero h2
  by_contra hpos
  have hpb := isProperBorderLen_maxBorderLen (w := s :: w.map f) (by omega)
  have hsuf : (s :: w.map f).take (maxBorderLen (s :: w.map f)) <:+ s :: w.map f := hpb.2
  have hmem_take : s ∈ (s :: w.map f).take (maxBorderLen (s :: w.map f)) := by
    cases hm : maxBorderLen (s :: w.map f) with
    | zero => omega
    | succ k => simp
  have hsuf_tail : (s :: w.map f).take (maxBorderLen (s :: w.map f)) <:+ w.map f := by
    obtain ⟨p, hp⟩ := hsuf
    cases p with
    | nil =>
      have hlen := congrArg List.length hp
      have hlt := hpb.1
      rw [List.nil_append, List.length_take, Nat.min_eq_left hlt.le] at hlen
      omega
    | cons x ps =>
      simp only [List.cons_append, List.cons.injEq] at hp
      exact ⟨ps, hp.2⟩
  have hmem_map : s ∈ w.map f := hsuf_tail.subset hmem_take
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem_map
  exact hfresh a ha

omit [DecidableEq α] in
theorem isMCS_cons_fresh_zero_iff {f : α → β} {s : β} (hfresh : ∀ a, f a ≠ s) (T : List α)
    (r : ℕ) : IsMCS (s :: T.map f) 0 r ↔ r = 0 := by
  constructor
  · intro hm
    by_contra hr0
    have hr_lt : r < (s :: T.map f).length := hm.lt
    have hsl : slice (s :: T.map f) 0 r = s :: (T.take r).map f := by
      simp [slice, List.map_take]
    have hne : T.take r ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_take, List.length_nil] at hlen
      simp at hr_lt; omega
    exact not_isClosed_cons_fresh_of_ne_nil hfresh hne (hsl ▸ hm.isClosed)
  · rintro rfl
    have hsl0 : slice (s :: T.map f) 0 0 = [s] := by simp [slice]
    have hcl0 : IsClosed (slice (s :: T.map f) 0 0) := hsl0 ▸ isClosed_singleton s
    refine ⟨⟨le_rfl, by simp, hcl0, Or.inl rfl⟩, ⟨le_rfl, by simp, hcl0, ?_⟩⟩
    cases T with
    | nil => exact Or.inl rfl
    | cons a as =>
      right
      have hsl1 : slice (s :: (a :: as).map f) 0 1 = [s, f a] := by simp [slice]
      rw [hsl1, isClosed_two_iff]
      exact (hfresh a).symm

theorem isMCS_cons_fresh_succ_iff {f : α → β} (hf : Function.Injective f) {s : β}
    (hfresh : ∀ a, f a ≠ s) (T : List α) (l r : ℕ) :
    IsMCS (s :: T.map f) (l + 1) (r + 1) ↔ IsMCS T l r := by
  have hlm : IsLeftMaximalClosed (s :: T.map f) (l + 1) (r + 1) ↔
      IsLeftMaximalClosed T l r := by
    unfold IsLeftMaximalClosed
    rw [slice_cons_fresh_succ, isClosed_map_iff hf]
    simp only [Nat.add_le_add_iff_right, List.length_cons, List.length_map,
      Nat.add_lt_add_iff_right, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
    refine and_congr_right fun hlr => and_congr_right fun hr => and_congr_right fun _ => ?_
    cases l with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, true_or, iff_true]
      have hsl : slice (s :: T.map f) 0 (r + 1) = s :: (T.take (r + 1)).map f := by
        simp [slice, List.map_take]
      have hne : T.take (r + 1) ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        rw [List.length_take, List.length_nil] at hlen; omega
      exact hsl ▸ not_isClosed_cons_fresh_of_ne_nil hfresh hne
    | succ l' =>
      simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, false_or]
      rw [slice_cons_fresh_succ, isClosed_map_iff hf]
  have hrm : IsRightMaximalClosed (s :: T.map f) (l + 1) (r + 1) ↔
      IsRightMaximalClosed T l r := by
    unfold IsRightMaximalClosed
    rw [slice_cons_fresh_succ, isClosed_map_iff hf, slice_cons_fresh_succ, isClosed_map_iff hf]
    simp only [Nat.add_le_add_iff_right, List.length_cons, List.length_map,
      Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
  exact and_congr hlm hrm

theorem isMCSuf_cons_fresh_succ_iff {f : α → β} (hf : Function.Injective f) {s : β}
    (hfresh : ∀ a, f a ≠ s) {T : List α} (hT : 0 < T.length) (l : ℕ) :
    IsMCSuf (s :: T.map f) (l + 1) ↔ IsMCSuf T l := by
  have hlen : (s :: T.map f).length - 1 = (T.length - 1) + 1 := by simp; omega
  rw [isMCSuf_iff, isMCSuf_iff, hlen, isMCS_cons_fresh_succ_iff hf hfresh]
  simp [hT]

omit [DecidableEq α] in
theorem not_isMCSuf_cons_fresh_zero {f : α → β} {s : β} (hfresh : ∀ a, f a ≠ s)
    {T : List α} (hT : 0 < T.length) : ¬ IsMCSuf (s :: T.map f) 0 := by
  intro hm
  have h0 := (isMCS_cons_fresh_zero_iff hfresh T _).mp hm.isMCS
  simp only [List.length_cons, List.length_map, Nat.add_sub_cancel] at h0
  omega

theorem lastPos_cons_fresh_map {f : α → β} (hf : Function.Injective f) {s : β}
    (hfresh : ∀ a, f a ≠ s) (T : List α) {w : List α} (hw : w ≠ []) :
    lastPos (s :: T.map f) (w.map f) = (lastPos T w).map (· + 1) := by
  cases hlp : lastPos T w with
  | none =>
    simp only [Option.map_none]
    rw [lastPos_eq_none_iff] at hlp ⊢
    ext j
    simp only [mem_occEndPositions_iff, Finset.notMem_empty, iff_false, not_and]
    intro hj hsuf
    cases j with
    | zero =>
      have hlen := hsuf.length_le
      simp only [prefixOf, List.length_map, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil] at hlen
      have hw1 : w.length = 1 := by have := List.length_pos_of_ne_nil hw; omega
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hw1
      simp only [prefixOf, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil] at hsuf
      obtain ⟨p, hp⟩ := hsuf
      cases p with
      | nil => simp only [List.nil_append, List.cons.injEq] at hp; exact hfresh a hp.1
      | cons _ _ => have := congrArg List.length hp; simp at this
    | succ j' =>
      have hj' : j' < T.length := by simp at hj; omega
      have hpre : prefixOf (s :: T.map f) (j' + 1) = s :: (prefixOf T j').map f := by
        simp [prefixOf, List.map_take]
      rw [hpre] at hsuf
      have hsuf_map : w.map f <:+ (prefixOf T j').map f := by
        obtain ⟨p, hp⟩ := hsuf
        cases p with
        | nil =>
          cases w with
          | nil => exact absurd rfl hw
          | cons a as =>
            simp only [List.nil_append, List.map_cons, List.cons.injEq] at hp
            exact absurd hp.1 (hfresh a)
        | cons x ps =>
          simp only [List.cons_append, List.cons.injEq] at hp
          exact ⟨ps, hp.2⟩
      have hsuf_T : w <:+ prefixOf T j' := by
        obtain ⟨p, hp⟩ := hsuf_map
        refine ⟨(prefixOf T j').take p.length, ?_⟩
        apply List.map_injective_iff.mpr hf
        rw [List.map_append, ← hp]
        congr 1
        have h1 := congrArg (List.take p.length) hp
        rw [List.take_left, ← List.map_take] at h1
        exact h1.symm
      have hmem : j' ∈ occEndPositions T w := mem_occEndPositions_iff.mpr ⟨hj', hsuf_T⟩
      rw [hlp] at hmem; simp at hmem
  | some m =>
    simp only [Option.map_some]
    obtain ⟨hm, hsuf_m, hmax_m⟩ := lastPos_eq_some_iff.mp hlp
    rw [lastPos_eq_some_iff]
    have hpre_m : prefixOf (s :: T.map f) (m + 1) = s :: (prefixOf T m).map f := by
      simp [prefixOf, List.map_take]
    refine ⟨by simp; omega, ?_, ?_⟩
    · rw [hpre_m]
      obtain ⟨p, hp⟩ := hsuf_m
      exact ⟨s :: p.map f, by simp [← List.map_append, hp]⟩
    · intro j' hj' hsuf'
      cases j' with
      | zero => omega
      | succ k =>
        have hk : k < T.length := by simp at hj'; omega
        have hpre_k : prefixOf (s :: T.map f) (k + 1) = s :: (prefixOf T k).map f := by
          simp [prefixOf, List.map_take]
        rw [hpre_k] at hsuf'
        have hsuf_map : w.map f <:+ (prefixOf T k).map f := by
          obtain ⟨p, hp⟩ := hsuf'
          cases p with
          | nil =>
            cases w with
            | nil => exact absurd rfl hw
            | cons a as =>
              simp only [List.nil_append, List.map_cons, List.cons.injEq] at hp
              exact absurd hp.1 (hfresh a)
          | cons x ps =>
            simp only [List.cons_append, List.cons.injEq] at hp
            exact ⟨ps, hp.2⟩
        have hsuf_T : w <:+ prefixOf T k := by
          obtain ⟨p, hp⟩ := hsuf_map
          refine ⟨(prefixOf T k).take p.length, ?_⟩
          apply List.map_injective_iff.mpr hf
          rw [List.map_append, ← hp]
          congr 1
          have h1 := congrArg (List.take p.length) hp
          rw [List.take_left, ← List.map_take] at h1
          exact h1.symm
        have := hmax_m k hk hsuf_T
        omega

end SentinelEmbedding

end ClosedStrings

end Papers.arxiv_2607_00612
