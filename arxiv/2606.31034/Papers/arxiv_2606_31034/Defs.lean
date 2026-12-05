module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Olivares, Gonzalo Navarro,
   "Practical Linear-Time Computation of Smallest Suffixient Sets", arXiv:2606.31034,
   https://arxiv.org/abs/2606.31034. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.GetD

/-!
# Core Definitions for Linear-Time Computation of Smallest Suffixient Sets

This module defines the fundamental stringology and suffixient-set objects from
Francisco Olivares and Gonzalo Navarro, *Practical Linear-Time Computation of Smallest Suffixient
Sets* (`arXiv:2606.31034`), Sections 2 and 3, building directly on the upstream suffix-array,
LCP-array, and Burrows–Wheeler transform carriers in `CslibFrontier`:

- `Cslib.Algorithms.Lean.SuffixArray.suffixArray` and `lcpArray`
- `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast`

## Indexing conventions

- Positions inside `List α` and ranks in `saR`, `lcpR`, `bwtR` are `0`-indexed (`0, …, n - 1`),
  matching `CslibFrontier`.
- Elements of a suffixient set `S : Finset ℕ` are `1`-based text positions `x ∈ [1, n]`, so that
  the text prefix `T[1, x]` is literally `T.take x` and `0` plays the exact role of the
  uninitialized `text_pos = 0` sentinel in Algorithms 1 and 2 of `main.tex`.

## Main definitions

- `Papers.arxiv_2606_31034.SentinelTerminated`: sentinel-terminated text (`main.tex`, §2).
- `Papers.arxiv_2606_31034.revText`, `saR`, `lcpR`, `bwtR`, `textPos`, `bwtPos`: reversed text
  and its suffix-array structures (`main.tex`, §2).
- `Papers.arxiv_2606_31034.IsRightMaximal`, `IsSuffixientSet`, `IsSmallestSuffixientSet`:
  right-maximal substrings and smallest suffixient sets (`main.tex`, §2.1).
- `Papers.arxiv_2606_31034.psv`, `nsv`, `boxLeft`, `boxRight`, `box`: previous/next smaller
  values and LCP boxes (`main.tex`, §2).
- `Papers.arxiv_2606_31034.IsRunBreak`, `IsCRunBreak`, `cRunBreaks`, `boxCRunBreaks`,
  `IsRightmostBoxMax`, `rightmostBoxMaxSet`: run breaks and Eq. (1) (`main.tex`, §2–3).
- `Papers.arxiv_2606_31034.isCCandidateAt`, `isLastCCandidateAt`, `IsCCandidate`,
  `IsLastCCandidate`, `lastCandidateSet`: `c`-candidates and last `c`-candidates (`main.tex`, §3).
-/

public section

namespace Papers.arxiv_2606_31034

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler

/-! ## Sentinel-terminated strings and reversed suffix-array structures -/

/-- A string `T` is *sentinel-terminated* (`main.tex`, Section 2) if it is nonempty and its last
symbol `$` is strictly smaller than every earlier symbol (hence unique and minimum in `T`). -/
structure SentinelTerminated {α : Type*} [LinearOrder α] (T : List α) : Prop where
  /-- The string `T` is nonempty (at least the sentinel `$`). -/
  nonempty : T ≠ []
  /-- Every character before the final position is strictly larger than the sentinel. -/
  sentinel_lt : ∀ (i : ℕ) (hi : i < T.length - 1),
    T[T.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr nonempty) Nat.zero_lt_one) <
      T[i]'(Nat.lt_of_lt_pred hi)

/-- The reversed sentinel-terminated text `(T[1, n-1])^{\mathrm{rev}} \$` (`main.tex`, Section 2):
reverses the prefix before the sentinel while keeping the final sentinel in place. -/
@[expose] def revText {α : Type*} (T : List α) : List α :=
  match T.getLast? with
  | none => []
  | some s => T.dropLast.reverse ++ [s]

@[simp] theorem revText_nil {α : Type*} : revText ([] : List α) = [] := rfl

@[simp] theorem length_revText {α : Type*} (T : List α) : (revText T).length = T.length := by
  rcases T.eq_nil_or_concat with rfl | ⟨u, s, rfl⟩
  · rfl
  · simp [revText]

theorem revText_append_singleton {α : Type*} (u : List α) (s : α) :
    revText (u ++ [s]) = u.reverse ++ [s] := by
  simp [revText, List.dropLast_append_of_ne_nil]

theorem getElem_revText_of_lt {α : Type*} (T : List α) {i : ℕ} (hi : i < T.length - 1) :
    (revText T)[i]'(by rw [length_revText]; omega) = T[T.length - 2 - i]'(by omega) := by
  induction T using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton u s _ =>
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hi ⊢
    simp only [revText_append_singleton]
    rw [List.getElem_append_left (by simp; omega), List.getElem_reverse,
      List.getElem_append_left (by omega)]
    congr 1

theorem getElem_revText_last {α : Type*} {T : List α} (hT : T ≠ []) :
    (revText T)[T.length - 1]'(by
      rw [length_revText]
      exact Nat.sub_lt (List.length_pos_iff.mpr hT) Nat.zero_lt_one) =
      T[T.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hT) Nat.zero_lt_one) := by
  rcases T.eq_nil_or_concat with rfl | ⟨u, s, rfl⟩
  · exact (hT rfl).elim
  · simp [revText_append_singleton]

/-- Reversing the body of a sentinel-terminated text preserves `SentinelTerminated`. -/
theorem SentinelTerminated.revText {α : Type*} [LinearOrder α] {T : List α}
    (hT : SentinelTerminated T) : SentinelTerminated (Papers.arxiv_2606_31034.revText T) where
  nonempty := by
    intro hnil
    have hlen : (Papers.arxiv_2606_31034.revText T).length = 0 := by rw [hnil]; rfl
    rw [length_revText] at hlen
    exact hT.nonempty (List.eq_nil_of_length_eq_zero hlen)
  sentinel_lt i hi := by
    rw [length_revText] at hi
    simp only [length_revText]
    rw [getElem_revText_last hT.nonempty, getElem_revText_of_lt T hi]
    exact hT.sentinel_lt (T.length - 2 - i) (by omega)

/-- The suffix array `\mathrm{SA}_r = \mathrm{SA}(\overline{T})` of the reversed text, reusing
`Cslib.Algorithms.Lean.SuffixArray.suffixArray`. -/
abbrev saR {α : Type*} [LinearOrder α] (T : List α) : List ℕ :=
  suffixArray (revText T)

/-- The longest common prefix array `\mathrm{LCP}_r = \mathrm{LCP}(\overline{T})`, reusing
`Cslib.Algorithms.Lean.SuffixArray.lcpArray`. -/
abbrev lcpR {α : Type*} [LinearOrder α] (T : List α) : List ℕ :=
  lcpArray (revText T) (saR T)

/-- The Burrows–Wheeler transform `\mathrm{BWT}_r = \mathrm{BWT}(\overline{T})`, reusing
`Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast`. -/
abbrev bwtR {α : Type*} [LinearOrder α] (T : List α) : List α :=
  bwtLast (revText T)

@[simp] theorem length_saR {α : Type*} [LinearOrder α] (T : List α) :
    (saR T).length = T.length := by
  rw [saR, (isSuffixArray_suffixArray (revText T)).length_eq, length_revText]

theorem length_lcpR {α : Type*} [LinearOrder α] (T : List α) :
    (lcpR T).length = T.length := by
  rw [lcpR, length_lcpArray, length_saR]

theorem length_bwtR {α : Type*} [LinearOrder α] (T : List α) :
    (bwtR T).length = T.length := by
  rw [bwtR, length_bwtLast, length_revText]

/-- The `1`-based text position `text(i) = n - SA_r[i] + 1` (in `1`-based coordinates,
equivalently `|T| - saR[i]` for `0`-based `saR`) corresponding to rank `i` (`0`-indexed) of
`\mathrm{BWT}_r` (`main.tex`, Section 2). -/
@[expose] def textPos {α : Type*} [LinearOrder α] (T : List α) (i : ℕ) : ℕ :=
  T.length - (saR T)[i]!

theorem textPos_eq_sub {α : Type*} [LinearOrder α] (T : List α) (i : ℕ) :
    textPos T i = T.length - (saR T)[i]! := rfl

/-- The `0`-based rank `bwt(j) = SA_r^{-1}[n + 1 - j]` in `\mathrm{SA}_r` of the `1`-based text
position `j ∈ [1, |T|]` (`main.tex`, Section 2). -/
@[expose] def bwtPos {α : Type*} [LinearOrder α] (T : List α) (j : ℕ) : ℕ :=
  (saR T).idxOf (T.length - j)

theorem textPos_bounds {α : Type*} [LinearOrder α] (T : List α) {i : ℕ} (hi : i < T.length) :
    1 ≤ textPos T i ∧ textPos T i ≤ T.length := by
  have hsa := isSuffixArray_suffixArray (revText T)
  have hi' : i < (saR T).length := by rwa [length_saR]
  have hlt : (saR T)[i]'hi' < T.length := by
    simpa only [length_revText] using hsa.getElem_lt hi'
  have hget : (saR T)[i]! = (saR T)[i]'hi' := getElem!_pos (saR T) i hi'
  rw [textPos, hget]
  omega

theorem bwtPos_lt {α : Type*} [LinearOrder α] (T : List α) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ T.length) : bwtPos T j < T.length := by
  have hsa := isSuffixArray_suffixArray (revText T)
  have hmem : T.length - j ∈ saR T :=
    hsa.mem_iff.mpr (by rw [length_revText]; omega)
  simpa only [bwtPos, length_saR] using List.idxOf_lt_length_of_mem hmem

theorem textPos_bwtPos {α : Type*} [LinearOrder α] (T : List α) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ T.length) : textPos T (bwtPos T j) = j := by
  have hlt : bwtPos T j < (saR T).length := by rw [length_saR]; exact bwtPos_lt T hj1 hj2
  have hget : (saR T)[bwtPos T j]! = (saR T)[bwtPos T j]'hlt :=
    getElem!_pos (saR T) (bwtPos T j) hlt
  have hidx : (saR T)[bwtPos T j]'hlt = T.length - j := List.getElem_idxOf hlt
  rw [textPos, hget, hidx]
  omega

theorem bwtPos_textPos {α : Type*} [LinearOrder α] (T : List α) {i : ℕ} (hi : i < T.length) :
    bwtPos T (textPos T i) = i := by
  have hsa := isSuffixArray_suffixArray (revText T)
  have hi' : i < (saR T).length := by rwa [length_saR]
  have hlt : (saR T)[i]'hi' < T.length := by
    simpa only [length_revText] using hsa.getElem_lt hi'
  have hget : (saR T)[i]! = (saR T)[i]'hi' := getElem!_pos (saR T) i hi'
  have hsub : T.length - (T.length - (saR T)[i]'hi') = (saR T)[i]'hi' := by omega
  rw [bwtPos, textPos, hget, hsub]
  exact hsa.nodup.idxOf_getElem i hi'

theorem textPos_injOn {α : Type*} [LinearOrder α] (T : List α) {i j : ℕ}
    (hi : i < T.length) (hj : j < T.length) (heq : textPos T i = textPos T j) : i = j := by
  have := congrArg (bwtPos T) heq
  rwa [bwtPos_textPos T hi, bwtPos_textPos T hj] at this

/-! ## Right-maximal substrings and suffixient sets (`main.tex`, Section 2.1) -/

/-- A substring `u` of `T` is *right-maximal* (`main.tex`, Section 2) if `u` is a suffix of `T`
or there exist distinct symbols `a ≠ b` such that both `u ++ [a]` and `u ++ [b]` occur in `T`. -/
@[expose] def IsRightMaximal {α : Type*} (T u : List α) : Prop :=
  u <:+: T ∧ (u <:+ T ∨ ∃ a b : α, a ≠ b ∧ (u ++ [a]) <:+: T ∧ (u ++ [b]) <:+: T)

/-- The empty string is always right-maximal (`main.tex`, Section 2). -/
theorem isRightMaximal_nil {α : Type*} (T : List α) : IsRightMaximal T [] :=
  ⟨List.nil_infix, Or.inl List.nil_suffix⟩

/-- A set `S ⊆ [1, |T|]` of `1`-based positions is *suffixient* for `T` (`main.tex`,
Definition 1) if for every one-character right-extension `u ++ [c]`
occurring in `T` of every right-maximal substring `u`, there exists `x ∈ S` such that `u ++ [c]`
is a suffix of `T.take x`. -/
@[expose] def IsSuffixientSet {α : Type*} (T : List α) (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, 1 ≤ x ∧ x ≤ T.length) ∧
    ∀ (u : List α) (c : α), IsRightMaximal T u → (u ++ [c]) <:+: T →
      ∃ x ∈ S, (u ++ [c]) <:+ T.take x

/-- A set `S` is a *smallest suffixient set* for `T` if `S` is suffixient for `T` and achieves
minimum cardinality among all suffixient sets for `T`. -/
@[expose] def IsSmallestSuffixientSet {α : Type*} (T : List α) (S : Finset ℕ) : Prop :=
  IsSuffixientSet T S ∧ ∀ S' : Finset ℕ, IsSuffixientSet T S' → S.card ≤ S'.card

/-- The full interval `[1, |T|]` is always a suffixient set for `T`. -/
theorem isSuffixientSet_Icc {α : Type*} (T : List α) :
    IsSuffixientSet T (Finset.Icc 1 T.length) := by
  refine ⟨fun x hx => Finset.mem_Icc.mp hx, fun u c _ huc => ?_⟩
  obtain ⟨p, s, hT⟩ := huc
  refine ⟨(p ++ u ++ [c]).length, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · simp only [List.length_append, List.length_singleton]; omega
  · have hlen := congrArg List.length hT
    simp only [List.length_append, List.length_singleton] at hlen ⊢
    omega
  · have htake : T.take (p ++ u ++ [c]).length = p ++ (u ++ [c]) := by
      rw [← hT]
      have hassoc : p ++ (u ++ [c]) ++ s = (p ++ u ++ [c]) ++ s := by
        simp only [List.append_assoc]
      rw [hassoc, List.take_left, List.append_assoc]
    rw [htake]
    exact List.suffix_append p (u ++ [c])

/-! ## Previous smaller value (PSV), next smaller value (NSV), and boxes (`main.tex`, Section 2) -/

/-- `psv L i` is the largest `0`-based index `k < i` with `L[k]! < L[i]!`, or `none` if no such
index exists (`main.tex`, Section 2). -/
@[expose] def psv (L : List ℕ) (i : ℕ) : Option ℕ :=
  ((List.range i).filter (fun k => decide (L[k]! < L[i]!))).getLast?

/-- `boxLeft L i` is the `0`-based left endpoint `l_i` of `box(i)` (equivalently the `1`-based
`\mathrm{PSV}` value, which is `0` when no smaller element precedes `i` and `k + 1` when `k` is
the largest `0`-based index `< i` with `L[k]! < L[i]!`). -/
@[expose] def boxLeft (L : List ℕ) (i : ℕ) : ℕ :=
  (psv L i).elim 0 (· + 1)

/-- `nsv L i` is the smallest `0`-based index `k > i` (with `k < L.length`) satisfying
`L[k]! < L[i]!`, or `L.length` if no such index exists (`main.tex`, Section 2). -/
@[expose] def nsv (L : List ℕ) (i : ℕ) : ℕ :=
  ((List.range' (i + 1) (L.length - (i + 1))).filter
    (fun k => decide (L[k]! < L[i]!))).head?.getD L.length

/-- `boxRight L i` is the `0`-based right endpoint `r_i = \mathrm{NSV}[i] - 1` of `box(i)`. -/
@[expose] def boxRight (L : List ℕ) (i : ℕ) : ℕ :=
  nsv L i - 1

theorem boxRight_eq_nsv_sub_one (L : List ℕ) (i : ℕ) :
    boxRight L i = nsv L i - 1 := rfl

/-- `box L i` is the maximal interval `[l_i, r_i]` containing `i` on which `L[i] ≤ L[j]`
(`main.tex`, Section 2). -/
@[expose] def box (L : List ℕ) (i : ℕ) : Finset ℕ :=
  Finset.Icc (boxLeft L i) (boxRight L i)

theorem box_eq_Icc (L : List ℕ) (i : ℕ) :
    box L i = Finset.Icc (boxLeft L i) (boxRight L i) := rfl

/-! ### Specification lemmas for `psv`, `boxLeft`, `nsv`, `boxRight`, and `box` -/

theorem psv_eq_none_iff (L : List ℕ) (i : ℕ) :
    psv L i = none ↔ ∀ k < i, L[i]! ≤ L[k]! := by
  simp only [psv, List.getLast?_eq_none_iff, List.filter_eq_nil_iff, List.mem_range,
    decide_eq_true_eq, not_lt]

theorem psv_eq_some_iff (L : List ℕ) (i k : ℕ) :
    psv L i = some k ↔ k < i ∧ L[k]! < L[i]! ∧ ∀ j, k < j → j < i → L[i]! ≤ L[j]! := by
  have hsorted : ((List.range i).filter (fun m => decide (L[m]! < L[i]!))).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  constructor
  · intro h
    have hmem : k ∈ (List.range i).filter (fun m => decide (L[m]! < L[i]!)) :=
      List.mem_of_getLast? h
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
    refine ⟨hmem.1, hmem.2, fun j hkj hji => ?_⟩
    by_contra hlt
    push Not at hlt
    have hjmem : j ∈ (List.range i).filter (fun m => decide (L[m]! < L[i]!)) := by
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hji, hlt⟩
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp h
    rw [hl] at hsorted hjmem
    rcases List.mem_append.mp hjmem with hj' | hj'
    · have := List.pairwise_append.mp hsorted
      have hjk := this.2.2 j hj' k (List.mem_singleton_self k)
      omega
    · rw [List.mem_singleton] at hj'
      omega
  · rintro ⟨hki, hLki, hmax⟩
    have hne : (List.range i).filter (fun m => decide (L[m]! < L[i]!)) ≠ [] := by
      intro hnil
      have hk : k ∈ (List.range i).filter (fun m => decide (L[m]! < L[i]!)) := by
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hki, hLki⟩
      rw [hnil] at hk
      simp at hk
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp hne)
    have hm_mem : m ∈ (List.range i).filter (fun r => decide (L[r]! < L[i]!)) :=
      List.mem_of_getLast? hm
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm_mem
    have hmk : m = k := by
      rcases lt_trichotomy m k with hlt | rfl | hgt
      · obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hm
        rw [hl] at hsorted
        have hk_mem : k ∈ l ++ [m] := by
          rw [← hl]
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨hki, hLki⟩
        rcases List.mem_append.mp hk_mem with hk' | hk'
        · have := (List.pairwise_append.mp hsorted).2.2 k hk' m (List.mem_singleton_self m)
          omega
        · rw [List.mem_singleton] at hk'
          omega
      · rfl
      · exfalso
        have := hmax m hgt hm_mem.1
        omega
    rwa [← hmk]

theorem boxLeft_le (L : List ℕ) (i : ℕ) : boxLeft L i ≤ i := by
  unfold boxLeft
  cases h : psv L i with
  | none => exact Nat.zero_le i
  | some k =>
    have hk := (psv_eq_some_iff L i k).mp h
    simp only [Option.elim_some]
    omega

theorem boxLeft_eq_zero_iff (L : List ℕ) (i : ℕ) :
    boxLeft L i = 0 ↔ ∀ k < i, L[i]! ≤ L[k]! := by
  unfold boxLeft
  cases h : psv L i with
  | none =>
    simp only [Option.elim_none, true_iff]
    exact (psv_eq_none_iff L i).mp h
  | some k =>
    simp only [Option.elim_some, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff]
    have hk := (psv_eq_some_iff L i k).mp h
    intro hall
    have := hall k hk.1
    omega

theorem getElem!_boxLeft_sub_one_lt (L : List ℕ) {i : ℕ} (hpos : 0 < boxLeft L i) :
    L[boxLeft L i - 1]! < L[i]! := by
  unfold boxLeft at hpos ⊢
  cases h : psv L i with
  | none =>
    rw [h] at hpos
    exact absurd hpos (Nat.lt_irrefl 0)
  | some k =>
    simp only [Option.elim_some, Nat.add_sub_cancel]
    exact ((psv_eq_some_iff L i k).mp h).2.1

theorem getElem!_le_of_boxLeft_le (L : List ℕ) {i j : ℕ}
    (hl : boxLeft L i ≤ j) (hj : j ≤ i) : L[i]! ≤ L[j]! := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact le_rfl
  · unfold boxLeft at hl
    cases h : psv L i with
    | none => exact (psv_eq_none_iff L i).mp h j hlt
    | some k =>
      rw [h] at hl
      simp only [Option.elim_some] at hl
      exact ((psv_eq_some_iff L i k).mp h).2.2 j (by omega) hlt

theorem lt_boxLeft_iff (L : List ℕ) {i j : ℕ} :
    j < boxLeft L i ↔ ∃ k, j ≤ k ∧ k < i ∧ L[k]! < L[i]! := by
  unfold boxLeft
  cases h : psv L i with
  | none =>
    simp only [Option.elim_none, Nat.not_lt_zero, false_iff, not_exists, not_and, not_lt]
    intro k _ hki
    exact (psv_eq_none_iff L i).mp h k hki
  | some m =>
    have hm := (psv_eq_some_iff L i m).mp h
    simp only [Option.elim_some]
    constructor
    · intro hj
      exact ⟨m, by omega, hm.1, hm.2.1⟩
    · rintro ⟨k, hjk, hki, hLk⟩
      by_contra hge
      push Not at hge
      have hmk : m < k := by omega
      have := hm.2.2 k hmk hki
      omega

theorem boxLeft_eq_iff (L : List ℕ) (i l : ℕ) :
    boxLeft L i = l ↔
      l ≤ i ∧ (∀ j, l ≤ j → j ≤ i → L[i]! ≤ L[j]!) ∧ (0 < l → L[l - 1]! < L[i]!) := by
  constructor
  · rintro rfl
    exact ⟨boxLeft_le L i, fun j hl hj => getElem!_le_of_boxLeft_le L hl hj,
      fun hpos => getElem!_boxLeft_sub_one_lt L hpos⟩
  · rintro ⟨hli, hge, hlt⟩
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have hpos : 0 < boxLeft L i := by omega
      have h1 := getElem!_boxLeft_sub_one_lt L hpos
      have h2 := hge (boxLeft L i - 1) (by omega) (by have := boxLeft_le L i; omega)
      omega
    · by_contra hgt
      push Not at hgt
      have hpos : 0 < l := by omega
      have h1 := hlt hpos
      have h2 := getElem!_le_of_boxLeft_le L (i := i) (j := l - 1) (by omega) (by omega)
      omega

theorem nsv_eq_length_iff (L : List ℕ) (i : ℕ) :
    nsv L i = L.length ↔ ∀ k, i < k → k < L.length → L[i]! ≤ L[k]! := by
  unfold nsv
  have hmem_iff : ∀ k,
      k ∈ (List.range' (i + 1) (L.length - (i + 1))).filter (fun m => decide (L[m]! < L[i]!)) ↔
        i < k ∧ k < L.length ∧ L[k]! < L[i]! := by
    intro k
    simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
    omega
  cases h : ((List.range' (i + 1) (L.length - (i + 1))).filter
      (fun m => decide (L[m]! < L[i]!))).head? with
  | none =>
    simp only [Option.getD_none, true_iff]
    intro k hik hkn
    by_contra hlt
    push Not at hlt
    have hk := (hmem_iff k).mpr ⟨hik, hkn, hlt⟩
    rw [List.head?_eq_none_iff.mp h] at hk
    simp at hk
  | some k =>
    have hk := (hmem_iff k).mp (List.mem_of_head? h)
    simp only [Option.getD_some]
    constructor
    · intro heq
      omega
    · intro hall
      have := hall k hk.1 hk.2.1
      omega

private theorem nsv_dichotomy (L : List ℕ) (i : ℕ) :
    nsv L i = L.length ∨ (i < nsv L i ∧ nsv L i < L.length ∧ L[nsv L i]! < L[i]!) := by
  unfold nsv
  cases h : ((List.range' (i + 1) (L.length - (i + 1))).filter
      (fun m => decide (L[m]! < L[i]!))).head? with
  | none => exact Or.inl rfl
  | some k =>
    have hk := List.mem_of_head? h
    simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hk
    simp only [Option.getD_some]
    exact Or.inr ⟨by omega, by omega, hk.2⟩

theorem nsv_le_length (L : List ℕ) (i : ℕ) : nsv L i ≤ L.length := by
  rcases nsv_dichotomy L i with heq | ⟨_, hlt, _⟩
  · exact le_of_eq heq
  · exact le_of_lt hlt

theorem lt_nsv (L : List ℕ) {i : ℕ} (hi : i < L.length) : i < nsv L i := by
  rcases nsv_dichotomy L i with heq | ⟨hlt, _, _⟩
  · omega
  · exact hlt

theorem getElem!_nsv_lt (L : List ℕ) {i : ℕ} (hlt : nsv L i < L.length) :
    L[nsv L i]! < L[i]! := by
  rcases nsv_dichotomy L i with heq | ⟨_, _, hL⟩
  · omega
  · exact hL

theorem nsv_lt_length_iff (L : List ℕ) (i : ℕ) :
    nsv L i < L.length ↔ ∃ k, i < k ∧ k < L.length ∧ L[k]! < L[i]! := by
  rw [Nat.lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩
    have hnot := (nsv_eq_length_iff L i).not.mp hne
    push Not at hnot
    exact hnot
  · rintro ⟨k, hik, hkn, hLk⟩
    refine ⟨nsv_le_length L i, fun heq => ?_⟩
    have := (nsv_eq_length_iff L i).mp heq k hik hkn
    omega

theorem getElem!_le_of_lt_nsv (L : List ℕ) {i j : ℕ}
    (hi : i ≤ j) (hj : j < nsv L i) : L[i]! ≤ L[j]! := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact le_rfl
  · have hjn : j < L.length := lt_of_lt_of_le hj (nsv_le_length L i)
    unfold nsv at hj
    cases h : ((List.range' (i + 1) (L.length - (i + 1))).filter
        (fun m => decide (L[m]! < L[i]!))).head? with
    | none =>
      have hlen : nsv L i = L.length := by
        unfold nsv
        rw [h]
        rfl
      exact (nsv_eq_length_iff L i).mp hlen j hlt hjn
    | some k =>
      rw [h] at hj
      simp only [Option.getD_some] at hj
      by_contra hLj
      push Not at hLj
      have hsorted : ((List.range' (i + 1) (L.length - (i + 1))).filter
          (fun m => decide (L[m]! < L[i]!))).Pairwise (· < ·) :=
        (List.pairwise_lt_range' (s := i + 1) (n := L.length - (i + 1)) (step := 1)
          (by omega)).filter _
      have hjmem : j ∈ (List.range' (i + 1) (L.length - (i + 1))).filter
          (fun m => decide (L[m]! < L[i]!)) := by
        simp only [List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
        exact ⟨⟨by omega, by omega⟩, hLj⟩
      obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp h
      rw [htl] at hsorted hjmem
      rcases List.mem_cons.mp hjmem with rfl | hjtl
      · omega
      · have := (List.pairwise_cons.mp hsorted).1 j hjtl
        omega

theorem nsv_le_iff (L : List ℕ) {i j : ℕ} (hi : i < L.length) (hj : j ≤ L.length) :
    nsv L i ≤ j ↔ j = L.length ∨ ∃ k, i < k ∧ k ≤ j ∧ k < L.length ∧ L[k]! < L[i]! := by
  constructor
  · intro hle
    rcases eq_or_lt_of_le (nsv_le_length L i) with heq | hlt
    · left; omega
    · right
      exact ⟨nsv L i, lt_nsv L hi, hle, hlt, getElem!_nsv_lt L hlt⟩
  · rintro (rfl | ⟨k, hik, hkj, hkn, hLk⟩)
    · exact nsv_le_length L i
    · by_contra hgt
      push Not at hgt
      have := getElem!_le_of_lt_nsv L (le_of_lt hik) (by omega)
      omega

theorem nsv_eq_iff (L : List ℕ) {i : ℕ} (hi : i < L.length) (r : ℕ) :
    nsv L i = r ↔
      i < r ∧ r ≤ L.length ∧ (∀ j, i ≤ j → j < r → L[i]! ≤ L[j]!) ∧
        (r < L.length → L[r]! < L[i]!) := by
  constructor
  · rintro rfl
    exact ⟨lt_nsv L hi, nsv_le_length L i, fun j hij hjr => getElem!_le_of_lt_nsv L hij hjr,
      fun hlt => getElem!_nsv_lt L hlt⟩
  · rintro ⟨hir, hrn, hge, hlt⟩
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      have h1 := hlt (by have := nsv_le_length L i; omega)
      have h2 := getElem!_le_of_lt_nsv L (i := i) (j := r) (by omega) (by omega)
      omega
    · by_contra hgt
      push Not at hgt
      have h1 := getElem!_nsv_lt L (i := i) (by omega)
      have h2 := hge (nsv L i) (by have := lt_nsv L hi; omega) (by omega)
      omega

theorem mem_box_iff (L : List ℕ) {i : ℕ} (hi : i < L.length) (j : ℕ) :
    j ∈ box L i ↔ boxLeft L i ≤ j ∧ j < nsv L i := by
  have hnsv := lt_nsv L hi
  simp only [box, boxRight, Finset.mem_Icc]
  omega

theorem self_mem_box (L : List ℕ) {i : ℕ} (hi : i < L.length) : i ∈ box L i :=
  (mem_box_iff L hi i).mpr ⟨boxLeft_le L i, lt_nsv L hi⟩

theorem getElem!_le_of_mem_box (L : List ℕ) {i j : ℕ} (hi : i < L.length) (hj : j ∈ box L i) :
    L[i]! ≤ L[j]! := by
  obtain ⟨hl, hr⟩ := (mem_box_iff L hi j).mp hj
  rcases le_or_gt j i with hji | hij
  · exact getElem!_le_of_boxLeft_le L hl hji
  · exact getElem!_le_of_lt_nsv L (le_of_lt hij) hr

theorem boxRight_lt_length (L : List ℕ) {i : ℕ} (hi : i < L.length) :
    boxRight L i < L.length := by
  have h1 := lt_nsv L hi
  have h2 := nsv_le_length L i
  unfold boxRight
  omega

theorem le_boxRight (L : List ℕ) {i : ℕ} (hi : i < L.length) : i ≤ boxRight L i := by
  have h1 := lt_nsv L hi
  unfold boxRight
  omega

theorem boxRight_lt_iff_nsv_le (L : List ℕ) {i j : ℕ} (hi : i < L.length) :
    boxRight L i < j ↔ nsv L i ≤ j := by
  have h1 := lt_nsv L hi
  unfold boxRight
  omega

theorem le_boxRight_iff_lt_nsv (L : List ℕ) {i j : ℕ} (hi : i < L.length) :
    j ≤ boxRight L i ↔ j < nsv L i := by
  have h1 := lt_nsv L hi
  unfold boxRight
  omega

/-! ## Run breaks, Eq. (1), and last `c`-candidates (`main.tex`, Sections 2–3) -/

/-- Position `i` (`0`-based) is a *run break* in `B` if `1 ≤ i < B.length` and `B[i - 1] ≠ B[i]`
(`main.tex`, Section 2). -/
@[expose] def IsRunBreak {α : Type*} (B : List α) (i : ℕ) : Prop :=
  ∃ (h1 : 1 ≤ i) (h2 : i < B.length), B[i - 1]'(by omega) ≠ B[i]'h2

/-- Position `i` (`0`-based) is a *`c`-run break* in `B` (`main.tex`, Section 2) if `i` is a run
break and one of `B[i - 1]` or `B[i]` equals `c`. -/
@[expose] def IsCRunBreak {α : Type*} (B : List α) (c : α) (i : ℕ) : Prop :=
  ∃ (h1 : 1 ≤ i) (h2 : i < B.length),
    B[i - 1]'(by omega) ≠ B[i]'h2 ∧ (B[i - 1]'(by omega) = c ∨ B[i]'h2 = c)

instance instDecidableIsRunBreak {α : Type*} [DecidableEq α] (B : List α) (i : ℕ) :
    Decidable (IsRunBreak B i) :=
  if h1 : 1 ≤ i then
    if h2 : i < B.length then
      if hne : B[i - 1]'(by omega) ≠ B[i]'h2 then
        isTrue ⟨h1, h2, hne⟩
      else
        isFalse fun ⟨_, _, h⟩ => hne h
    else
      isFalse fun ⟨_, h, _⟩ => h2 h
  else
    isFalse fun ⟨h, _, _⟩ => h1 h

instance instDecidableIsCRunBreak {α : Type*} [DecidableEq α] (B : List α) (c : α) (i : ℕ) :
    Decidable (IsCRunBreak B c i) :=
  if h1 : 1 ≤ i then
    if h2 : i < B.length then
      if h : B[i - 1]'(by omega) ≠ B[i]'h2 ∧ (B[i - 1]'(by omega) = c ∨ B[i]'h2 = c) then
        isTrue ⟨h1, h2, h.1, h.2⟩
      else
        isFalse fun ⟨_, _, hne, hc⟩ => h ⟨hne, hc⟩
    else
      isFalse fun ⟨_, h, _⟩ => h2 h
  else
    isFalse fun ⟨h, _, _⟩ => h1 h

/-- The strictly increasing list of all `c`-run breaks in `B`. -/
@[expose] def cRunBreaks {α : Type*} [DecidableEq α] (B : List α) (c : α) : List ℕ :=
  (List.range B.length).filter (fun i => decide (IsCRunBreak B c i))

/-- Number of run breaks in `B`. -/
@[expose] def numRunBreaks {α : Type*} [DecidableEq α] (B : List α) : ℕ :=
  ((List.range B.length).filter (fun i => decide (IsRunBreak B i))).length

/-- Number of equal-letter runs `\overline{r}` in `B`. -/
@[expose] def numRuns {α : Type*} [DecidableEq α] (B : List α) : ℕ :=
  if B.isEmpty then 0 else numRunBreaks B + 1

theorem numRuns_nil {α : Type*} [DecidableEq α] : numRuns ([] : List α) = 0 := rfl

theorem numRuns_of_ne_nil {α : Type*} [DecidableEq α] {B : List α} (hB : B ≠ []) :
    numRuns B = numRunBreaks B + 1 := by
  unfold numRuns
  have h : B.isEmpty = false := List.isEmpty_eq_false_iff.mpr hB
  simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem numRuns_le_length {α : Type*} [DecidableEq α] (B : List α) : numRuns B ≤ B.length := by
  cases B with
  | nil => simp [numRuns]
  | cons a tl =>
    unfold numRuns numRunBreaks
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    have hnot0 : ¬IsRunBreak (a :: tl) 0 := fun ⟨h1, _, _⟩ => Nat.not_succ_le_zero 0 h1
    have hsub : ((List.range (tl.length + 1)).filter
        (fun i => decide (IsRunBreak (a :: tl) i))).length ≤ tl.length := by
      rw [List.range_succ_eq_map, List.filter_cons_of_neg (by simpa using hnot0)]
      exact le_trans (List.length_filter_le _ _) (by simp)
    omega

theorem mem_cRunBreaks_iff {α : Type*} [DecidableEq α] (B : List α) (c : α) (i : ℕ) :
    i ∈ cRunBreaks B c ↔ IsCRunBreak B c i := by
  simp only [cRunBreaks, List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
  rintro ⟨_, h2, _⟩
  exact h2

theorem pairwise_lt_cRunBreaks {α : Type*} [DecidableEq α] (B : List α) (c : α) :
    (cRunBreaks B c).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem nodup_cRunBreaks {α : Type*} [DecidableEq α] (B : List α) (c : α) :
    (cRunBreaks B c).Nodup :=
  (pairwise_lt_cRunBreaks B c).imp (fun h => ne_of_lt h)

theorem cRunBreaks_lt_length {α : Type*} [DecidableEq α] (B : List α) (c : α) {i : ℕ}
    (hi : i ∈ cRunBreaks B c) : i < B.length :=
  ((mem_cRunBreaks_iff B c i).mp hi).2.1

theorem cRunBreaks_pos {α : Type*} [DecidableEq α] (B : List α) (c : α) {i : ℕ}
    (hi : i ∈ cRunBreaks B c) : 1 ≤ i :=
  ((mem_cRunBreaks_iff B c i).mp hi).1

/-- For a `c`-run break `i` in `B`, `cRunBreakWitness B c i` is the unique position
`i' ∈ {i - 1, i}` with `B[i'] = c`. -/
@[expose] def cRunBreakWitness {α : Type*} [DecidableEq α] (B : List α) (c : α) (i : ℕ) : ℕ :=
  if B[i]? = some c then i else i - 1

theorem cRunBreakWitness_spec {α : Type*} [DecidableEq α] {B : List α} {c : α} {i : ℕ}
    (hi : IsCRunBreak B c i) :
    let i' := cRunBreakWitness B c i
    (i' = i - 1 ∨ i' = i) ∧ ∃ h : i' < B.length, B[i']'h = c := by
  obtain ⟨h1, h2, _, hc⟩ := hi
  dsimp only
  unfold cRunBreakWitness
  rw [List.getElem?_eq_getElem h2]
  split_ifs with hbi
  · exact ⟨Or.inr rfl, h2, Option.some.inj hbi⟩
  · have hne : B[i]'h2 ≠ c := fun h => hbi (congrArg some h)
    have hprev : B[i - 1]'(by omega) = c := hc.resolve_right hne
    exact ⟨Or.inl rfl, by omega, hprev⟩

theorem cRunBreakWitness_eq_of_eq {α : Type*} [DecidableEq α] {B : List α} {c : α} {i i' : ℕ}
    (hi : IsCRunBreak B c i) (hmem : i' = i - 1 ∨ i' = i) (hi' : i' < B.length)
    (heq : B[i']'hi' = c) : i' = cRunBreakWitness B c i := by
  obtain ⟨h1, h2, hne, _⟩ := hi
  unfold cRunBreakWitness
  rw [List.getElem?_eq_getElem h2]
  rcases hmem with rfl | rfl
  · have hbi : B[i]'h2 ≠ c := fun h => hne (heq.trans h.symm)
    have hbi' : ¬(some (B[i]'h2) = some c) := fun h => hbi (Option.some.inj h)
    simp [hbi']
  · simp [heq]

/-- The set `B_{i, c}` of `c`-run breaks from `bs` lying inside `box L i` (`main.tex`,
Section 3). -/
@[expose] def boxCRunBreaks (L : List ℕ) (bs : List ℕ) (i : ℕ) : Finset ℕ :=
  (bs.filter (fun j => decide (j ∈ box L i))).toFinset

theorem mem_boxCRunBreaks_iff (L : List ℕ) (bs : List ℕ) (i j : ℕ) :
    j ∈ boxCRunBreaks L bs i ↔ j ∈ bs ∧ j ∈ box L i := by
  simp [boxCRunBreaks]

/-- Equation (1) (`\label{eq:rightmost-maximum}`, `main.tex`, Section 3): `i ∈ bs` is the
rightmost maximizer of `L` on `B_{i, c} = boxCRunBreaks L bs i`. -/
@[expose] def IsRightmostBoxMax (L : List ℕ) (bs : List ℕ) (i : ℕ) : Prop :=
  i ∈ bs ∧
    (∀ j ∈ boxCRunBreaks L bs i, L[j]! ≤ L[i]!) ∧
    (∀ j ∈ boxCRunBreaks L bs i, L[j]! = L[i]! → j ≤ i)

instance instDecidableIsRightmostBoxMax (L : List ℕ) (bs : List ℕ) (i : ℕ) :
    Decidable (IsRightmostBoxMax L bs i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Definition 2 (`\label{def:last-candidate}`, part 1, `main.tex`, Section 3): given the sorted
list `bs` of `c`-run breaks, `isCCandidateAt L bs h` tests whether `bs[h]` is a *`c`-candidate*.
-/
@[expose] def isCCandidateAt (L : List ℕ) (bs : List ℕ) : ℕ → Bool
  | 0 => decide (0 < bs.length)
  | h + 1 =>
    if h1 : h + 1 < bs.length then
      decide (bs[h]'(by omega) < boxLeft L (bs[h + 1]'h1)) ||
        (decide (bs[h + 1]'h1 ≤ boxRight L (bs[h]'(by omega))) && isCCandidateAt L bs h)
    else false

/-- Definition 2 (`\label{def:last-candidate}`, part 2, `main.tex`, Section 3): `bs[h]` is a
*last `c`-candidate* iff it is a `c`-candidate and either `h` is the last index or
`boxRight L bs[h] < bs[h + 1]`. -/
@[expose] def isLastCCandidateAt (L : List ℕ) (bs : List ℕ) (h : ℕ) : Bool :=
  if hh : h < bs.length then
    isCCandidateAt L bs h &&
      if hnext : h + 1 < bs.length then
        decide (boxRight L (bs[h]'hh) < bs[h + 1]'hnext)
      else true
  else false

/-- Proposition form of `isCCandidateAt`: `bs[h]` is a *`c`-candidate* (`main.tex`,
Definition 2). -/
@[expose] def IsCCandidate (L : List ℕ) (bs : List ℕ) (h : ℕ) : Prop :=
  isCCandidateAt L bs h = true

/-- Proposition form of `isLastCCandidateAt`: `bs[h]` is a *last `c`-candidate* (`main.tex`,
Definition 2). -/
@[expose] def IsLastCCandidate (L : List ℕ) (bs : List ℕ) (h : ℕ) : Prop :=
  isLastCCandidateAt L bs h = true

theorem isCCandidateAt_zero (L bs : List ℕ) :
    isCCandidateAt L bs 0 = decide (0 < bs.length) := rfl

theorem isCCandidateAt_succ (L bs : List ℕ) {h : ℕ} (hh : h + 1 < bs.length) :
    isCCandidateAt L bs (h + 1) =
      (decide (bs[h]'(by omega) < boxLeft L (bs[h + 1]'hh)) ||
        (decide (bs[h + 1]'hh ≤ boxRight L (bs[h]'(by omega))) && isCCandidateAt L bs h)) := by
  simp only [isCCandidateAt, hh, ↓reduceDIte]

theorem isCCandidate_iff (L bs : List ℕ) (h : ℕ) :
    IsCCandidate L bs h ↔ isCCandidateAt L bs h = true := Iff.rfl

theorem isLastCCandidate_iff_at (L bs : List ℕ) (h : ℕ) :
    IsLastCCandidate L bs h ↔ isLastCCandidateAt L bs h = true := Iff.rfl

theorem isLastCCandidateAt_eq_true_iff (L bs : List ℕ) (h : ℕ) :
    isLastCCandidateAt L bs h = true ↔
      ∃ hh : h < bs.length,
        isCCandidateAt L bs h = true ∧
          ∀ hnext : h + 1 < bs.length, boxRight L (bs[h]'hh) < bs[h + 1]'hnext := by
  unfold isLastCCandidateAt
  by_cases hh : h < bs.length
  · simp only [hh, ↓reduceDIte, Bool.and_eq_true, exists_true_left]
    by_cases hnext : h + 1 < bs.length
    · simp only [hnext, ↓reduceDIte, decide_eq_true_eq, forall_true_left]
    · simp only [hnext, ↓reduceDIte, and_true, forall_false, and_true]
  · simp only [hh, ↓reduceDIte, Bool.false_eq_true, false_iff]
    rintro ⟨h', _⟩
    exact h'

theorem isLastCCandidate_iff (L bs : List ℕ) (h : ℕ) :
    IsLastCCandidate L bs h ↔
      ∃ hh : h < bs.length,
        isCCandidateAt L bs h = true ∧
          ∀ hnext : h + 1 < bs.length, boxRight L (bs[h]'hh) < bs[h + 1]'hnext :=
  isLastCCandidateAt_eq_true_iff L bs h

/-- The set of `1`-based text positions selected by Cenzato et al.'s Eq. (1) criterion
(`main.tex`, Section 3). -/
@[expose] def rightmostBoxMaxSet {α : Type*} [LinearOrder α] (T : List α) : Finset ℕ :=
  (bwtR T).toFinset.biUnion fun c =>
    ((cRunBreaks (bwtR T) c).filter (fun i =>
      decide (IsRightmostBoxMax (lcpR T) (cRunBreaks (bwtR T) c) i))).toFinset.image
      (fun i => textPos T (cRunBreakWitness (bwtR T) c i))

theorem mem_rightmostBoxMaxSet_iff {α : Type*} [LinearOrder α] (T : List α) (x : ℕ) :
    x ∈ rightmostBoxMaxSet T ↔
      ∃ c ∈ bwtR T, ∃ i ∈ cRunBreaks (bwtR T) c,
        IsRightmostBoxMax (lcpR T) (cRunBreaks (bwtR T) c) i ∧
          textPos T (cRunBreakWitness (bwtR T) c i) = x := by
  simp only [rightmostBoxMaxSet, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, i, ⟨hi, hrm⟩, rfl⟩
    exact ⟨c, hc, i, hi, hrm, rfl⟩
  · rintro ⟨c, hc, i, hi, hrm, rfl⟩
    exact ⟨c, hc, i, ⟨hi, hrm⟩, rfl⟩

/-- The set of `1`-based text positions selected by the *last `c`-candidate* criterion
(`main.tex`, Section 3). -/
@[expose] def lastCandidateSet {α : Type*} [LinearOrder α] (T : List α) : Finset ℕ :=
  (bwtR T).toFinset.biUnion fun c =>
    let bs := cRunBreaks (bwtR T) c
    ((List.range bs.length).filter (fun h => isLastCCandidateAt (lcpR T) bs h)).toFinset.image
      (fun h => textPos T (cRunBreakWitness (bwtR T) c (bs[h]!)))

theorem mem_lastCandidateSet_iff {α : Type*} [LinearOrder α] (T : List α) (x : ℕ) :
    x ∈ lastCandidateSet T ↔
      ∃ c ∈ bwtR T, ∃ h < (cRunBreaks (bwtR T) c).length,
        IsLastCCandidate (lcpR T) (cRunBreaks (bwtR T) c) h ∧
          textPos T (cRunBreakWitness (bwtR T) c (cRunBreaks (bwtR T) c)[h]!) = x := by
  simp only [lastCandidateSet, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
    List.mem_filter, List.mem_range, IsLastCCandidate]
  constructor
  · rintro ⟨c, hc, h, ⟨hh, hlc⟩, rfl⟩
    exact ⟨c, hc, h, hh, hlc, rfl⟩
  · rintro ⟨c, hc, h, hh, hlc, rfl⟩
    exact ⟨c, hc, h, ⟨hh, hlc⟩, rfl⟩

end Papers.arxiv_2606_31034
