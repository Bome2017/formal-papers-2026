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

public import Papers.arxiv_2607_00612.Strings
public import Mathlib.Data.Finset.Card

import Mathlib.Data.List.Infix

/-!
# Abstract Specification of the Reversed-Prefix Suffix Tree `STree(T)`

This module formalizes the mathematical specification of `STree(T)` (Section 3.1 of
`arXiv:2607.00612`), the compact trie of the reversed prefixes `{T_0^R, ..., T_{n-1}^R}` of a
string `T` starting with a unique leading sentinel character `$`, together with its exact
bijection with the `endPos`-equivalence classes of substrings of `T` (the states of the DAWG /
suffix automaton of `T`).

## Main definitions

* `Papers.arxiv_2607_00612.endPos`: 1-based prefix lengths `k ≤ |T|` where `w <:+ T.take k`.
* `Papers.arxiv_2607_00612.IsExplicitNode`: explicit nodes `x` of `STree(T)` (root `[]`, leaves
  `T_i^R`, and right-branching substrings of `T^R`).
* `Papers.arxiv_2607_00612.leafStr`: the leaf string `str(ℓ_i) = T_i^R`.
* `Papers.arxiv_2607_00612.streeParent`: parent of a non-root explicit node in `STree(T)`.
* `Papers.arxiv_2607_00612.IsSTreeEdge`: directed parent-to-child edge `(u, v)` of `STree(T)`.
* `Papers.arxiv_2607_00612.longestRep`: unique longest string in the `endPos_T`-class of `w`
  (equivalently, the lower endpoint of the locus of `w^R` in `STree(T)`).
* `Papers.arxiv_2607_00612.insertionPointStr`: reversal of the longest suffix of `T_i` that
  occurs in `T_{i-1}` (the insertion point `u_i` of leaf `ℓ_i`).

## Main results

* `Papers.arxiv_2607_00612.isExplicitNode_iff_endPos_maximal`: for `HasLeadingSentinel T`,
  explicit nodes of `STree(T)` are precisely reversals of `endPos_T`-maximal substrings.
* `Papers.arxiv_2607_00612.lastPos_eq_max_descendant_leaf`: for every node `v` of `STree(T)`,
  `lastPos_T(v) = max { i | ℓ_i is a descendant of v }` (`main.tex:250-256`).
* `Papers.arxiv_2607_00612.stree_edge_step_classification`: exact structural relation between
  `STree(T_{i-1})` and `STree(T_i)` (Steps 1–3 of Weiner's update, `main.tex:183-190`).

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
* Peter Weiner, *Linear pattern matching algorithms*, FOCS 1973, pp. 1–11.
-/

public section

namespace Papers.arxiv_2607_00612

section EndPos

variable {α : Type*} [DecidableEq α]

/-- 1-based prefix ending positions `k ≤ |T|` where `w` is a suffix of `T.take k`.
Using `k ∈ {0, ..., |T|}` includes `0 ∈ endPos T []` so `endPos [$] [] = {0, 1} ≠ {1}`,
giving an exact bijection with `STree(T)` nodes even for `|T| = 1`. -/
@[expose] def endPos (T w : List α) : Finset ℕ :=
  (Finset.range (T.length + 1)).filter (fun k => w <:+ T.take k)

theorem mem_endPos_iff {T w : List α} {k : ℕ} :
    k ∈ endPos T w ↔ k ≤ T.length ∧ w <:+ T.take k := by
  simp only [endPos, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem endPos_nil (T : List α) : endPos T [] = Finset.range (T.length + 1) := by
  ext k
  simp [endPos]

theorem zero_mem_endPos_iff {T w : List α} : 0 ∈ endPos T w ↔ w = [] := by
  simp [mem_endPos_iff]

theorem endPos_nonempty_iff_isInfix {T w : List α} :
    (endPos T w).Nonempty ↔ w <:+: T := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨_, hsuf⟩ := mem_endPos_iff.mp hk
    exact hsuf.isInfix.trans (List.take_prefix k T).isInfix
  · intro hinf
    rcases eq_or_ne w [] with rfl | hw
    · exact ⟨0, by simp [endPos_nil]⟩
    · obtain ⟨s, t, hst⟩ := hinf
      have hlen : (s ++ w).length ≤ T.length := by
        have h1 := congrArg List.length hst
        simp only [List.length_append] at h1
        rw [List.length_append]
        omega
      refine ⟨(s ++ w).length, mem_endPos_iff.mpr ⟨hlen, ⟨s, ?_⟩⟩⟩
      rw [← hst, List.take_left]

theorem endPos_subset_of_suffix {T u v : List α} (h : u <:+ v) :
    endPos T v ⊆ endPos T u := by
  intro k hk
  obtain ⟨hkT, hsuf⟩ := mem_endPos_iff.mp hk
  exact mem_endPos_iff.mpr ⟨hkT, h.trans hsuf⟩

theorem endPos_append_singleton (T : List α) (c : α) (w : List α) :
    endPos (T ++ [c]) w =
      endPos T w ∪ if w <:+ T ++ [c] then {T.length + 1} else ∅ := by
  ext k
  simp only [mem_endPos_iff, Finset.mem_union, List.length_append, List.length_singleton]
  by_cases hk : k = T.length + 1
  · subst hk
    have htake : (T ++ [c]).take (T.length + 1) = T ++ [c] :=
      List.take_of_length_le (by simp)
    rw [htake]
    by_cases hsuf : w <:+ T ++ [c]
    · simp [hsuf]
    · simp [hsuf]
  · have hlt_iff : k ≤ T.length + 1 ↔ k ≤ T.length := by omega
    by_cases hsuf : w <:+ T ++ [c]
    · simp only [hsuf, ↓reduceIte, Finset.mem_singleton, hk, or_false, hlt_iff]
      refine and_congr_right fun hle => ?_
      rw [List.take_append_of_le_length hle]
    · simp only [hsuf, ↓reduceIte, Finset.notMem_empty, or_false, hlt_iff]
      refine and_congr_right fun hle => ?_
      rw [List.take_append_of_le_length hle]

/-- Two substrings whose `endPos` sets intersect must have one a suffix of the other. -/
theorem suffix_or_suffix_of_endPos_inter {T u v : List α} {k : ℕ}
    (hu : k ∈ endPos T u) (hv : k ∈ endPos T v) : u <:+ v ∨ v <:+ u := by
  obtain ⟨_, hsu⟩ := mem_endPos_iff.mp hu
  obtain ⟨_, hsv⟩ := mem_endPos_iff.mp hv
  rcases le_total u.length v.length with hle | hle
  · exact Or.inl (List.suffix_of_suffix_length_le hsu hsv hle)
  · exact Or.inr (List.suffix_of_suffix_length_le hsv hsu hle)

/-- Two substrings with the same nonempty `endPos` set and the same length are equal. -/
theorem eq_of_endPos_eq_of_length_eq {T u v : List α} (hne : (endPos T u).Nonempty)
    (heq : endPos T u = endPos T v) (hlen : u.length = v.length) : u = v := by
  obtain ⟨k, hk⟩ := hne
  have hkv : k ∈ endPos T v := heq ▸ hk
  obtain ⟨_, hsu⟩ := mem_endPos_iff.mp hk
  obtain ⟨_, hsv⟩ := mem_endPos_iff.mp hkv
  have hdu := List.suffix_iff_eq_drop.mp hsu
  have hdv := List.suffix_iff_eq_drop.mp hsv
  rw [hdu, hdv, hlen]

/-- If `endPos T u = endPos T v` is nonempty and `u.length ≤ v.length`, then `u <:+ v`. -/
theorem suffix_of_endPos_eq {T u v : List α} (hne : (endPos T u).Nonempty)
    (heq : endPos T u = endPos T v) (hle : u.length ≤ v.length) : u <:+ v := by
  obtain ⟨k, hk⟩ := hne
  have hkv : k ∈ endPos T v := heq ▸ hk
  obtain ⟨_, hsu⟩ := mem_endPos_iff.mp hk
  obtain ⟨_, hsv⟩ := mem_endPos_iff.mp hkv
  exact List.suffix_of_suffix_length_le hsu hsv hle

/-- Every nonempty `endPos T` class has a unique longest string (namely the reversal of the
corresponding explicit node of `STree(T)`). -/
structure IsEndPosMaximal (T w : List α) : Prop where
  /-- `w` occurs in `T` (or `w = []`). -/
  nonempty : (endPos T w).Nonempty
  /-- Prepending any character strictly shrinks `endPos T`. -/
  maximal : ∀ c : α, endPos T (c :: w) ≠ endPos T w

theorem isEndPosMaximal_nil (T : List α) : IsEndPosMaximal T [] := by
  refine ⟨⟨0, by simp [endPos_nil]⟩, fun c heq => ?_⟩
  have h0 : 0 ∈ endPos T [] := by simp [endPos_nil]
  rw [← heq, zero_mem_endPos_iff] at h0
  exact List.cons_ne_nil c [] h0

theorem isEndPosMaximal_iff_longest {T w : List α} :
    IsEndPosMaximal T w ↔
      (endPos T w).Nonempty ∧ ∀ u, endPos T u = endPos T w → u.length ≤ w.length := by
  constructor
  · rintro ⟨hne, hmax⟩
    refine ⟨hne, fun u hu => ?_⟩
    by_contra hgt
    have hlt : w.length < u.length := by omega
    have hsuf : w <:+ u := suffix_of_endPos_eq hne hu.symm hlt.le
    obtain ⟨p, hp⟩ := hsuf
    have hpne : p ≠ [] := by
      intro hnil
      subst hnil
      simp only [List.nil_append] at hp
      subst hp
      omega
    have hdrop : p.dropLast ++ [p.getLast hpne] = p := List.dropLast_append_getLast hpne
    set c := p.getLast hpne
    have hcw_suf : c :: w <:+ u := by
      refine ⟨p.dropLast, ?_⟩
      rw [← hp, ← List.singleton_append, ← List.append_assoc, hdrop]
    have hsub1 : endPos T u ⊆ endPos T (c :: w) := endPos_subset_of_suffix hcw_suf
    have hsub2 : endPos T (c :: w) ⊆ endPos T w := endPos_subset_of_suffix (List.suffix_cons c w)
    have heq : endPos T (c :: w) = endPos T w :=
      Finset.Subset.antisymm hsub2 (hu ▸ hsub1)
    exact hmax c heq
  · rintro ⟨hne, hlong⟩
    refine ⟨hne, fun c heq => ?_⟩
    have h1 := hlong (c :: w) heq
    simp only [List.length_cons] at h1
    omega

theorem eq_of_isEndPosMaximal_of_endPos_eq {T u v : List α} (hu : IsEndPosMaximal T u)
    (hv : IsEndPosMaximal T v) (heq : endPos T u = endPos T v) : u = v := by
  have h1 := (isEndPosMaximal_iff_longest.mp hu).2 v heq.symm
  have h2 := (isEndPosMaximal_iff_longest.mp hv).2 u heq
  exact eq_of_endPos_eq_of_length_eq hu.1 heq (le_antisymm h2 h1)

/-- Link between 1-based `endPos` and 0-based `occEndPositions`. -/
theorem mem_occEndPositions_iff_succ_mem_endPos {T w : List α} {j : ℕ} :
    j ∈ occEndPositions T w ↔ j + 1 ∈ endPos T w := by
  simp only [mem_occEndPositions_iff, mem_endPos_iff, prefixOf, Nat.succ_le_iff]

/-- For any string `w` with `endPos T w = endPos T v`, their `lastPos T` values agree. -/
theorem lastPos_eq_of_endPos_eq {T u v : List α} (h : endPos T u = endPos T v) :
    lastPos T u = lastPos T v := by
  cases hu : lastPos T u with
  | none =>
    symm
    rw [lastPos_eq_none_iff]
    have h0 := lastPos_eq_none_iff.mp hu
    ext j
    simp only [Finset.notMem_empty, iff_false]
    rw [mem_occEndPositions_iff_succ_mem_endPos, ← h, ← mem_occEndPositions_iff_succ_mem_endPos, h0]
    simp
  | some j =>
    symm
    obtain ⟨hj, hsuf, hmax⟩ := lastPos_eq_some_iff.mp hu
    rw [lastPos_eq_some_iff]
    have hmem_v : j + 1 ∈ endPos T v := h ▸ mem_occEndPositions_iff_succ_mem_endPos.mp
      (mem_occEndPositions_iff.mpr ⟨hj, hsuf⟩)
    obtain ⟨_, hsuf_v⟩ := mem_endPos_iff.mp hmem_v
    refine ⟨hj, hsuf_v, fun j' hj' hsuf' => ?_⟩
    have hmem_u : j' + 1 ∈ endPos T u := h.symm ▸ mem_endPos_iff.mpr ⟨by omega, hsuf'⟩
    exact hmax j' hj' (mem_endPos_iff.mp hmem_u).2

/-- Every prefix `T.take k` (`1 ≤ k ≤ |T|`) of a string with leading sentinel has `endPos = {k}`
and is `endPos`-maximal. -/
theorem endPos_take_of_sentinel {T : List α} (hS : HasLeadingSentinel T) {k : ℕ}
    (hk1 : 1 ≤ k) (hkT : k ≤ T.length) :
    endPos T (T.take k) = {k} := by
  obtain ⟨c, rest, hT, hnotmem⟩ := hasLeadingSentinel_iff.mp hS
  have hpos : 0 < T.length := by rw [hT]; simp
  have huniq : ∀ i (hi : i < T.length), 0 < i → T[i] ≠ T[0] := by
    intro i hi hi0 heq
    subst hT
    cases i with
    | zero => omega
    | succ j =>
      have hj : j < rest.length := by simpa using Nat.lt_of_succ_lt_succ hi
      have hrest : rest[j] = c := by simpa using heq
      exact hnotmem (hrest ▸ List.getElem_mem hj)
  ext m
  simp only [mem_endPos_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hmT, hsuf⟩
    have hlen : k ≤ m := by
      have := hsuf.length_le
      simp only [List.length_take] at this
      omega
    have htake_eq : T.take k = (T.take m).drop (m - k) := by
      have := List.suffix_iff_eq_drop.mp hsuf
      simp only [List.length_take, Nat.min_eq_left hkT, Nat.min_eq_left hmT] at this
      exact this
    by_contra hne
    have hmk : 0 < m - k := by omega
    have h0_lt : 0 < (T.take k).length := by rw [List.length_take]; omega
    have hchar1 : (T.take k)[0]'h0_lt = T[0]'hpos := List.getElem_take
    have hchar2 : (T.take k)[0]'h0_lt = T[m - k]'(by omega) := by
      have hlt_d : 0 < ((T.take m).drop (m - k)).length := by
        rw [List.length_drop, List.length_take]; omega
      calc
        (T.take k)[0]'h0_lt = ((T.take m).drop (m - k))[0]'hlt_d := by simp only [htake_eq]
        _ = (T.take m)[m - k + 0]'(by rw [List.length_take]; omega) := List.getElem_drop
        _ = T[m - k]'(by omega) := by simp [List.getElem_take]
    exact huniq (m - k) (by omega) hmk (hchar2.symm.trans hchar1)
  · rintro rfl
    exact ⟨hkT, List.suffix_refl _⟩

theorem isEndPosMaximal_prefixOf {T : List α} (hS : HasLeadingSentinel T) {i : ℕ}
    (hi : i < T.length) : IsEndPosMaximal T (prefixOf T i) := by
  have he : endPos T (prefixOf T i) = {i + 1} :=
    endPos_take_of_sentinel hS (Nat.succ_pos i) (by omega)
  refine ⟨⟨i + 1, by simp [he]⟩, fun c hceq => ?_⟩
  have hmem : i + 1 ∈ endPos T (c :: prefixOf T i) := by rw [hceq, he]; simp
  obtain ⟨_, hsuf⟩ := mem_endPos_iff.mp hmem
  have hlen := hsuf.length_le
  simp only [List.length_cons, length_prefixOf hi, List.length_take] at hlen
  omega

/-- Every substring `w` with nonempty `endPos T w` has a unique `endPos`-maximal extension
(longest string with the same `endPos T`). -/
theorem exists_isEndPosMaximal_same_endPos {T w : List α} (hw : (endPos T w).Nonempty) :
    ∃ v, IsEndPosMaximal T v ∧ endPos T v = endPos T w ∧ w <:+ v := by
  have haux : ∀ d (u : List α), (endPos T u).Nonempty → T.length - u.length ≤ d →
      ∃ v, IsEndPosMaximal T v ∧ endPos T v = endPos T u ∧ u <:+ v := by
    intro d
    induction d with
    | zero =>
      intro u hu hle
      refine ⟨u, ⟨hu, fun c heq => ?_⟩, rfl, List.suffix_refl u⟩
      obtain ⟨k, hk⟩ := hu
      have hkc : k ∈ endPos T (c :: u) := heq.symm ▸ hk
      obtain ⟨hkT, hsuf⟩ := mem_endPos_iff.mp hkc
      have := hsuf.length_le
      simp only [List.length_cons, List.length_take] at this
      omega
    | succ d ih =>
      intro u hu hle
      by_cases hmax : ∀ c : α, endPos T (c :: u) ≠ endPos T u
      · exact ⟨u, ⟨hu, hmax⟩, rfl, List.suffix_refl u⟩
      · push Not at hmax
        obtain ⟨c, hceq⟩ := hmax
        have hcu_ne : (endPos T (c :: u)).Nonempty := hceq.symm ▸ hu
        have hulen : u.length < T.length := by
          obtain ⟨k, hk⟩ := hcu_ne
          obtain ⟨hkT, hsuf⟩ := mem_endPos_iff.mp hk
          have := hsuf.length_le
          simp only [List.length_cons, List.length_take] at this
          omega
        obtain ⟨v, hvmax, hveq, hvsuf⟩ := ih (c :: u) hcu_ne (by simp; omega)
        exact ⟨v, hvmax, hveq.trans hceq, (List.suffix_cons c u).trans hvsuf⟩
  exact haux T.length w hw (Nat.sub_le _ _)

end EndPos

section SuffixTreeSpec

section NoDecidable

variable {α : Type*}

/-- String `str(ℓ_i) = T_i^R` represented by leaf `ℓ_i` of `STree(T)` (`main.tex:179`). -/
@[expose] def leafStr (T : List α) (i : ℕ) : List α :=
  (prefixOf T i).reverse

theorem leafStr_eq_reverse_prefixOf (T : List α) (i : ℕ) :
    leafStr T i = (prefixOf T i).reverse := rfl

theorem length_leafStr {T : List α} {i : ℕ} (hi : i < T.length) :
    (leafStr T i).length = i + 1 := by
  rw [leafStr, List.length_reverse, length_prefixOf hi]

theorem reverse_leafStr (T : List α) (i : ℕ) :
    (leafStr T i).reverse = prefixOf T i := by
  simp [leafStr]

theorem leafStr_prefixOf {T : List α} {i j : ℕ} (hij : j ≤ i) :
    leafStr (prefixOf T i) j = leafStr T j := by
  simp only [leafStr, prefixOf, List.take_take, Nat.min_eq_left (by omega : j + 1 ≤ i + 1)]

theorem leafStr_append_singleton_of_lt {T : List α} {c : α} {i : ℕ} (hi : i < T.length) :
    leafStr (T ++ [c]) i = leafStr T i := by
  simp only [leafStr, prefixOf, List.take_append_of_le_length (by omega : i + 1 ≤ T.length)]

theorem leafStr_prefix_iff_reverse_suffix {T w : List α} {i : ℕ} :
    w <+: leafStr T i ↔ w.reverse <:+ prefixOf T i := by
  rw [leafStr, ← List.reverse_suffix, List.reverse_reverse]

/-- Explicit node predicate of `STree(T)` (compact trie of `{T_0^R, ..., T_{n-1}^R}`):
a string `x` is an explicit node iff `x = []` (root), `x = T_i^R` (leaf `ℓ_i`), or `x` is a
right-branching substring of `T^R` (`main.tex:164-179`). -/
def IsExplicitNode (T x : List α) : Prop :=
  x = [] ∨
  (∃ i < T.length, x = leafStr T i) ∨
  (∃ a b : α, a ≠ b ∧ (x ++ [a]).reverse <:+: T ∧ (x ++ [b]).reverse <:+: T)

theorem isExplicitNode_nil (T : List α) : IsExplicitNode T [] :=
  Or.inl rfl

theorem isExplicitNode_leaf {T : List α} {i : ℕ} (hi : i < T.length) :
    IsExplicitNode T (leafStr T i) :=
  Or.inr (Or.inl ⟨i, hi, rfl⟩)

/-- Leaf `ℓ_i` is a descendant of node `v` in `STree(T)` iff `v` is a prefix of `str(ℓ_i) = T_i^R`.
-/
@[expose] def IsDescendantLeaf (T v : List α) (i : ℕ) : Prop :=
  i < T.length ∧ v <+: leafStr T i

/-- No leaf `ℓ_i` is a proper prefix of another reversed prefix `T_j^R` (leaves have no children
in `STree(T)`). -/
theorem leafStr_prefix_leafStr_iff {T : List α} (hS : HasLeadingSentinel T) {i j : ℕ}
    (hi : i < T.length) (hj : j < T.length) :
    leafStr T i <+: leafStr T j ↔ i = j := by
  classical
  constructor
  · intro hpref
    rw [leafStr, leafStr, ← List.reverse_suffix, List.reverse_reverse,
      List.reverse_reverse] at hpref
    have hmem : j + 1 ∈ endPos T (T.take (i + 1)) := mem_endPos_iff.mpr ⟨by omega, hpref⟩
    rw [endPos_take_of_sentinel hS (Nat.succ_pos i) (by omega), Finset.mem_singleton] at hmem
    omega
  · rintro rfl
    exact List.prefix_refl _

/-- Directed parent-to-child edge `(u, v)` of `STree(T)`: `u` and `v` are explicit nodes of
`STree(T)`, `u` is a proper prefix of `v`, and no explicit node lies strictly between `u` and `v`.
-/
structure IsSTreeEdge (T u v : List α) : Prop where
  /-- Upper endpoint `u` is an explicit node of `STree(T)`. -/
  src_explicit : IsExplicitNode T u
  /-- Lower endpoint `v` is an explicit node of `STree(T)`. -/
  dst_explicit : IsExplicitNode T v
  /-- `u` is a prefix of `v`. -/
  isPrefix : u <+: v
  /-- `u` is a strict prefix of `v`. -/
  len_lt : u.length < v.length
  /-- No explicit node lies strictly between `u` and `v`. -/
  minimal : ∀ w, IsExplicitNode T w → u <+: w → w <+: v → w = u ∨ w = v

/-- Existence and uniqueness of the parent of any non-empty explicit node `v` in `STree(T)`. -/
theorem existsUnique_streeParent {T v : List α} (hv : IsExplicitNode T v) (hvne : v ≠ []) :
    ∃! u, IsSTreeEdge T u v := by
  classical
  let S : Finset ℕ := (Finset.range v.length).filter (fun k => IsExplicitNode T (v.take k))
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, List.take_zero]
    exact ⟨List.length_pos_of_ne_nil hvne, isExplicitNode_nil T⟩
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty ⟨0, h0⟩
  have hm_mem : m ∈ S := Finset.mem_of_max hm
  simp only [S, Finset.mem_filter, Finset.mem_range] at hm_mem
  refine ⟨v.take m, ⟨hm_mem.2, hv, List.take_prefix m v,
    by rw [List.length_take, Nat.min_eq_left hm_mem.1.le]; exact hm_mem.1, ?_⟩, ?_⟩
  · intro w hw huw hwv
    have hw_eq : w = v.take w.length := List.prefix_iff_eq_take.mp hwv
    have hge : m ≤ w.length := by
      have := huw.length_le
      rw [List.length_take, Nat.min_eq_left hm_mem.1.le] at this
      exact this
    have hle : w.length ≤ v.length := hwv.length_le
    rcases eq_or_lt_of_le hle with heq | hlt
    · right
      rw [hw_eq, heq, List.take_length]
    · left
      have hw_mem : w.length ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨hlt, hw_eq ▸ hw⟩
      have hwm : w.length ≤ m := Finset.le_max_of_eq hw_mem hm
      have hlen_eq : w.length = m := le_antisymm hwm hge
      rw [hw_eq, hlen_eq]
  · intro u' ⟨hu', _, hu'v, hu'lt, hno⟩
    have hu'_eq : u' = v.take u'.length := List.prefix_iff_eq_take.mp hu'v
    have hu'_mem : u'.length ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨hu'lt, hu'_eq ▸ hu'⟩
    have hle : u'.length ≤ m := Finset.le_max_of_eq hu'_mem hm
    have hpref : u' <+: v.take m := by
      rw [hu'_eq]
      have : v.take u'.length = (v.take m).take u'.length := by
        rw [List.take_take, Nat.min_eq_left hle]
      rw [this]
      exact List.take_prefix _ _
    rcases hno (v.take m) hm_mem.2 hpref (List.take_prefix m v) with heq | heq
    · exact heq.symm
    · have h1 := congrArg List.length heq
      rw [List.length_take, Nat.min_eq_left hm_mem.1.le] at h1
      omega

end NoDecidable

variable {α : Type*} [DecidableEq α]

/-- Fundamental correspondence between explicit nodes of `STree(T)` and `endPos`-maximal substrings
of `T` (the states of `DAWG(T)`). -/
theorem isExplicitNode_iff_isEndPosMaximal {T x : List α} (hS : HasLeadingSentinel T) :
    IsExplicitNode T x ↔ IsEndPosMaximal T x.reverse := by
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩ | ⟨a, b, hab, ha, hb⟩)
    · exact isEndPosMaximal_nil T
    · rw [leafStr, List.reverse_reverse]
      exact isEndPosMaximal_prefixOf hS hi
    · have ha_ne : (endPos T (a :: x.reverse)).Nonempty :=
        endPos_nonempty_iff_isInfix.mpr (by simpa using ha)
      have hb_ne : (endPos T (b :: x.reverse)).Nonempty :=
        endPos_nonempty_iff_isInfix.mpr (by simpa using hb)
      have hx_ne : (endPos T x.reverse).Nonempty :=
        ha_ne.mono (endPos_subset_of_suffix (List.suffix_cons a x.reverse))
      refine ⟨hx_ne, fun c hceq => ?_⟩
      by_cases hca : c = a
      · subst hca
        obtain ⟨k, hkb⟩ := hb_ne
        have hkx : k ∈ endPos T x.reverse :=
          endPos_subset_of_suffix (List.suffix_cons b x.reverse) hkb
        have hka : k ∈ endPos T (c :: x.reverse) := hceq.symm ▸ hkx
        have hEq := eq_of_endPos_eq_of_length_eq (u := c :: x.reverse) (v := b :: x.reverse)
          ⟨k, hka⟩ ?_ (by simp)
        · exact hab (List.cons.inj hEq).1
        · obtain ⟨_, hsa⟩ := mem_endPos_iff.mp hka
          obtain ⟨_, hsb⟩ := mem_endPos_iff.mp hkb
          have hda := List.suffix_iff_eq_drop.mp hsa
          have hdb := List.suffix_iff_eq_drop.mp hsb
          have hcb : c :: x.reverse = b :: x.reverse := by
            rw [hda, hdb]; simp
          rw [hcb]
      · obtain ⟨k, hka⟩ := ha_ne
        have hkx : k ∈ endPos T x.reverse :=
          endPos_subset_of_suffix (List.suffix_cons a x.reverse) hka
        have hkc : k ∈ endPos T (c :: x.reverse) := hceq.symm ▸ hkx
        obtain ⟨_, hsa⟩ := mem_endPos_iff.mp hka
        obtain ⟨_, hsc⟩ := mem_endPos_iff.mp hkc
        have hda := List.suffix_iff_eq_drop.mp hsa
        have hdc := List.suffix_iff_eq_drop.mp hsc
        have hca' : c :: x.reverse = a :: x.reverse := by
          rw [hdc, hda]; simp
        exact hca (List.cons.inj hca').1
  · rintro ⟨hne, hmax⟩
    rcases eq_or_ne x [] with rfl | hxne
    · exact Or.inl rfl
    · by_cases hleaf : ∃ i < T.length, x.reverse = prefixOf T i
      · obtain ⟨i, hi, heq⟩ := hleaf
        exact Or.inr (Or.inl ⟨i, hi, by rw [leafStr, ← heq, List.reverse_reverse]⟩)
      · push Not at hleaf
        obtain ⟨k₁, hk₁⟩ := hne
        obtain ⟨hk₁T, hsuf₁⟩ := mem_endPos_iff.mp hk₁
        have hlen₁ : x.reverse.length < k₁ := by
          have hle := hsuf₁.length_le
          rw [List.length_take, Nat.min_eq_left hk₁T] at hle
          by_contra hge
          have heq_len : x.reverse.length = k₁ := by omega
          have hk₁_pos : 0 < k₁ := by
            have : 0 < x.reverse.length := by simp [List.length_pos_of_ne_nil hxne]
            omega
          have hdrop := List.suffix_iff_eq_drop.mp hsuf₁
          rw [List.length_take, Nat.min_eq_left hk₁T, heq_len, Nat.sub_self,
            List.drop_zero] at hdrop
          exact hleaf (k₁ - 1) (by omega) (by
            simpa [prefixOf, Nat.sub_add_cancel hk₁_pos] using hdrop)
        set a := T[k₁ - x.reverse.length - 1]'(by omega)
        have hka : k₁ ∈ endPos T (a :: x.reverse) := by
          refine mem_endPos_iff.mpr ⟨hk₁T, ?_⟩
          have hdrop := List.suffix_iff_eq_drop.mp hsuf₁
          rw [List.length_take, Nat.min_eq_left hk₁T] at hdrop
          have hdrop' : (T.take k₁).drop (k₁ - x.reverse.length - 1) = a :: x.reverse := by
            rw [List.drop_eq_getElem_cons (by rw [List.length_take]; omega), List.getElem_take]
            have hidx : k₁ - x.reverse.length - 1 + 1 = k₁ - x.reverse.length := by omega
            rw [hidx, ← hdrop]
          exact ⟨(T.take k₁).take (k₁ - x.reverse.length - 1), by
            rw [← hdrop', List.take_append_drop]⟩
        have hne_sub : endPos T (a :: x.reverse) ≠ endPos T x.reverse := hmax a
        have hsub : endPos T (a :: x.reverse) ⊆ endPos T x.reverse :=
          endPos_subset_of_suffix (List.suffix_cons a x.reverse)
        obtain ⟨k₂, hk₂x, hk₂na⟩ : ∃ k₂ ∈ endPos T x.reverse, k₂ ∉ endPos T (a :: x.reverse) := by
          by_contra hall
          push Not at hall
          exact hne_sub (Finset.Subset.antisymm hsub hall)
        obtain ⟨hk₂T, hsuf₂⟩ := mem_endPos_iff.mp hk₂x
        have hlen₂ : x.reverse.length < k₂ := by
          have hle := hsuf₂.length_le
          rw [List.length_take, Nat.min_eq_left hk₂T] at hle
          by_contra hge
          have heq_len : x.reverse.length = k₂ := by omega
          have hk₂_pos : 0 < k₂ := by
            have : 0 < x.reverse.length := by simp [List.length_pos_of_ne_nil hxne]
            omega
          have hdrop := List.suffix_iff_eq_drop.mp hsuf₂
          rw [List.length_take, Nat.min_eq_left hk₂T, heq_len, Nat.sub_self,
            List.drop_zero] at hdrop
          exact hleaf (k₂ - 1) (by omega) (by
            simpa [prefixOf, Nat.sub_add_cancel hk₂_pos] using hdrop)
        set b := T[k₂ - x.reverse.length - 1]'(by omega)
        have hkb : k₂ ∈ endPos T (b :: x.reverse) := by
          refine mem_endPos_iff.mpr ⟨hk₂T, ?_⟩
          have hdrop := List.suffix_iff_eq_drop.mp hsuf₂
          rw [List.length_take, Nat.min_eq_left hk₂T] at hdrop
          have hdrop' : (T.take k₂).drop (k₂ - x.reverse.length - 1) = b :: x.reverse := by
            rw [List.drop_eq_getElem_cons (by rw [List.length_take]; omega), List.getElem_take]
            have hidx : k₂ - x.reverse.length - 1 + 1 = k₂ - x.reverse.length := by omega
            rw [hidx, ← hdrop]
          exact ⟨(T.take k₂).take (k₂ - x.reverse.length - 1), by
            rw [← hdrop', List.take_append_drop]⟩
        have hab : a ≠ b := fun h => hk₂na (h ▸ hkb)
        refine Or.inr (Or.inr ⟨a, b, hab, ?_, ?_⟩)
        · simpa using endPos_nonempty_iff_isInfix.mp ⟨k₁, hka⟩
        · simpa using endPos_nonempty_iff_isInfix.mp ⟨k₂, hkb⟩

/-- `lastPos_T(v)` for a node string `v` of `STree(T)` is shorthand for `lastPos_T(v^R)`
(`main.tex:180`). -/
@[expose] def nodeLastPos (T v : List α) : Option ℕ :=
  lastPos T v.reverse

theorem nodeLastPos_eq_lastPos_reverse (T v : List α) :
    nodeLastPos T v = lastPos T v.reverse := rfl

theorem nodeLastPos_reverse (T w : List α) :
    nodeLastPos T w.reverse = lastPos T w := by
  simp [nodeLastPos]

theorem nodeLastPos_nil {T : List α} (hT : 0 < T.length) :
    nodeLastPos T [] = some (T.length - 1) := by
  rw [nodeLastPos, List.reverse_nil, lastPos_nil hT]

theorem isDescendantLeaf_iff_mem_occEndPositions {T v : List α} {i : ℕ} :
    IsDescendantLeaf T v i ↔ i ∈ occEndPositions T v.reverse := by
  simp only [IsDescendantLeaf, leafStr, mem_occEndPositions_iff]
  refine and_congr_right fun _ => ?_
  rw [← List.reverse_suffix, List.reverse_reverse]

/-- Key observation in the proof of Lemma 2 (`main.tex:250-256`):
for every node `v` of `STree(T)`, `lastPos_T(v) = max { i | ℓ_i is a descendant of v }`. -/
theorem nodeLastPos_eq_some_iff_max_descendant {T v : List α} {j : ℕ} :
    nodeLastPos T v = some j ↔
      IsDescendantLeaf T v j ∧ ∀ i, IsDescendantLeaf T v i → i ≤ j := by
  unfold nodeLastPos
  rw [lastPos_eq_some_iff]
  simp only [IsDescendantLeaf, leafStr]
  constructor
  · rintro ⟨hj, hsuf, hmax⟩
    refine ⟨⟨hj, by rw [← List.reverse_suffix, List.reverse_reverse]; exact hsuf⟩, ?_⟩
    rintro i ⟨hi, hpref⟩
    rw [← List.reverse_suffix, List.reverse_reverse] at hpref
    exact hmax i hi hpref
  · rintro ⟨⟨hj, hpref⟩, hmax⟩
    rw [← List.reverse_suffix, List.reverse_reverse] at hpref
    refine ⟨hj, hpref, fun i hi hsuf => hmax i ⟨hi, ?_⟩⟩
    rwa [← List.reverse_suffix, List.reverse_reverse]

/-- For every leaf `ℓ_i` of `STree(T)` (with leading sentinel), `lastPos_T(ℓ_i) = i`
(`main.tex:181`). -/
theorem nodeLastPos_leaf {T : List α} (hS : HasLeadingSentinel T) {i : ℕ} (hi : i < T.length) :
    nodeLastPos T (leafStr T i) = some i := by
  unfold nodeLastPos leafStr
  rw [List.reverse_reverse, lastPos_eq_some_iff]
  have he : endPos T (prefixOf T i) = {i + 1} :=
    endPos_take_of_sentinel hS (Nat.succ_pos i) (by omega)
  refine ⟨hi, List.suffix_refl _, fun j' hj' hsuf => ?_⟩
  have hmem : j' + 1 ∈ endPos T (prefixOf T i) :=
    mem_endPos_iff.mpr ⟨by omega, hsuf⟩
  rw [he, Finset.mem_singleton] at hmem
  omega

/-- Every explicit node of `STree(T)` has `nodeLastPos T v` defined (`isSome`). -/
theorem nodeLastPos_isSome_of_explicit {T v : List α} (hS : HasLeadingSentinel T)
    (hv : IsExplicitNode T v) : (nodeLastPos T v).isSome := by
  have hmax := (isExplicitNode_iff_isEndPosMaximal hS).mp hv
  obtain ⟨k, hk⟩ := hmax.1
  rcases eq_or_ne v [] with rfl | hvne
  · rw [nodeLastPos, List.reverse_nil, lastPos_nil hS.length_pos]; rfl
  · have hkpos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      rw [zero_mem_endPos_iff] at hk
      exact hvne (List.reverse_eq_nil_iff.mp hk)
    obtain ⟨hkT, hsuf⟩ := mem_endPos_iff.mp hk
    refine lastPos_isSome_iff.mpr ⟨k - 1, by omega, ?_⟩
    simpa [prefixOf, Nat.sub_add_cancel hkpos] using hsuf

/-- Any substring `w` of `T^R` (with `w.reverse <:+: T`) has a unique explicit lower endpoint `v`
in `STree(T)` (the shortest explicit node having `w` as a prefix), which has the exact same
`endPos_T` and `lastPos_T` as `w`. -/
theorem existsUnique_lowerEndpoint {T w : List α} (hS : HasLeadingSentinel T)
    (hw : (endPos T w.reverse).Nonempty) :
    ∃! v, IsExplicitNode T v ∧ w <+: v ∧
      ∀ u, IsExplicitNode T u → w <+: u → v <+: u := by
  obtain ⟨vrev, hvmax, hveq, hwsuf⟩ := exists_isEndPosMaximal_same_endPos hw
  set v := vrev.reverse
  have hv_exp : IsExplicitNode T v :=
    (isExplicitNode_iff_isEndPosMaximal hS).mpr (by simpa [v] using hvmax)
  have hwv : w <+: v := by
    rw [← List.reverse_suffix, List.reverse_reverse]
    exact hwsuf
  have hmin : ∀ u, IsExplicitNode T u → w <+: u → v <+: u := by
    intro u hu hwu
    have humax := (isExplicitNode_iff_isEndPosMaximal hS).mp hu
    have hw_suf_u : w.reverse <:+ u.reverse := List.reverse_suffix.mpr hwu
    have hsub : endPos T u.reverse ⊆ endPos T v.reverse := by
      simpa [v, hveq] using endPos_subset_of_suffix hw_suf_u
    obtain ⟨k, hk⟩ := humax.1
    have hkv : k ∈ endPos T v.reverse := hsub hk
    rcases suffix_or_suffix_of_endPos_inter hkv hk with hv_suf_u | hu_suf_v
    · rwa [← List.reverse_prefix, List.reverse_reverse, List.reverse_reverse] at hv_suf_u
    · have hsub2 : endPos T v.reverse ⊆ endPos T u.reverse := endPos_subset_of_suffix hu_suf_v
      have heq_ep : endPos T v.reverse = endPos T u.reverse := Finset.Subset.antisymm hsub2 hsub
      have hveq_u : v.reverse = u.reverse :=
        eq_of_isEndPosMaximal_of_endPos_eq (by simpa [v] using hvmax) humax heq_ep
      have hvu : v = u := List.reverse_injective hveq_u
      rw [hvu]
  refine ⟨v, ⟨hv_exp, hwv, hmin⟩, fun v' ⟨hv'_exp, hwv', hv'min⟩ => ?_⟩
  have h1 : v <+: v' := hmin v' hv'_exp hwv'
  have h2 : v' <+: v := hv'min v hv_exp hwv
  exact h2.eq_of_length (le_antisymm h2.length_le h1.length_le)

/-- If a substring `w` of `T^R` lies on edge `(u, v)` (`u <+: w <+: v`, `u.length < w.length`),
then `v` has the exact same `endPos_T` and `lastPos_T` as `w`. -/
theorem endPos_eq_of_on_edge {T u v w : List α} (hS : HasLeadingSentinel T)
    (he : IsSTreeEdge T u v) (huw : u <+: w) (hwv : w <+: v) (hlt : u.length < w.length) :
    endPos T w.reverse = endPos T v.reverse := by
  have hvmax := (isExplicitNode_iff_isEndPosMaximal hS).mp he.dst_explicit
  have hw_suf_v : w.reverse <:+ v.reverse := List.reverse_suffix.mpr hwv
  have hw_ne : (endPos T w.reverse).Nonempty :=
    hvmax.nonempty.mono (endPos_subset_of_suffix hw_suf_v)
  obtain ⟨z, ⟨hz_exp, hwz, hzmin⟩, _⟩ := existsUnique_lowerEndpoint hS hw_ne
  have hzv : z <+: v := hzmin v he.dst_explicit hwv
  have huz : u <+: z := huw.trans hwz
  rcases he.minimal z hz_exp huz hzv with hzu | hzv_eq
  · subst hzu
    have := hwz.length_le; omega
  · subst hzv_eq
    obtain ⟨vrev, hv'max, hv'eq, hv'suf⟩ := exists_isEndPosMaximal_same_endPos hw_ne
    have hv'_exp : IsExplicitNode T vrev.reverse :=
      (isExplicitNode_iff_isEndPosMaximal hS).mpr (by simpa using hv'max)
    have hw_v' : w <+: vrev.reverse := by
      rw [← List.reverse_suffix, List.reverse_reverse]; exact hv'suf
    have hv_v' : z <+: vrev.reverse := hzmin vrev.reverse hv'_exp hw_v'
    have hsub1 : endPos T z.reverse ⊆ endPos T w.reverse := endPos_subset_of_suffix hw_suf_v
    have hsub2 : endPos T vrev ⊆ endPos T z.reverse := by
      have : z.reverse <:+ vrev := by
        have := List.reverse_suffix.mpr hv_v'
        simpa using this
      exact endPos_subset_of_suffix this
    rw [hv'eq] at hsub2
    exact Finset.Subset.antisymm hsub2 hsub1

theorem nodeLastPos_eq_of_on_edge {T u v w : List α} (hS : HasLeadingSentinel T)
    (he : IsSTreeEdge T u v) (huw : u <+: w) (hwv : w <+: v) (hlt : u.length < w.length) :
    nodeLastPos T w = nodeLastPos T v :=
  lastPos_eq_of_endPos_eq (endPos_eq_of_on_edge hS he huw hwv hlt)

/-- The insertion point string `str(u_i)` when appending `T[i]` to `T_{i-1}` (`1 ≤ i < |T|`):
the reversal of the longest suffix of `T_i` that occurs in `T_{i-1}` (`main.tex:185-188`). -/
def insertionPointLen (T : List α) (i : ℕ) : ℕ :=
  ((Finset.range (i + 1)).filter (fun L =>
    (slice (prefixOf T i) (i + 1 - L) i) <:+: prefixOf T (i - 1))).max.getD 0

/-- String `str(u_i)` at the insertion point of leaf `ℓ_i`. -/
def insertionPointStr (T : List α) (i : ℕ) : List α :=
  (slice (prefixOf T i) (i + 1 - insertionPointLen T i) i).reverse

theorem insertionPointLen_spec {T : List α} {i : ℕ} (hi : 0 < i) (hiT : i < T.length) :
    insertionPointLen T i ≤ i ∧
    (slice (prefixOf T i) (i + 1 - insertionPointLen T i) i) <:+: prefixOf T (i - 1) ∧
    ∀ L, insertionPointLen T i < L → L ≤ i + 1 →
      ¬ ((slice (prefixOf T i) (i + 1 - L) i) <:+: prefixOf T (i - 1)) := by
  let S := (Finset.range (i + 1)).filter (fun L =>
    (slice (prefixOf T i) (i + 1 - L) i) <:+: prefixOf T (i - 1))
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.sub_zero,
      slice_of_gt (Nat.lt_succ_self i)]
    exact ⟨Nat.succ_pos i, List.nil_infix⟩
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty ⟨0, h0⟩
  have hdef : insertionPointLen T i = m := by
    unfold insertionPointLen
    change S.max.getD 0 = m
    rw [hm]
    rfl
  have hm_mem : m ∈ S := Finset.mem_of_max hm
  simp only [S, Finset.mem_filter, Finset.mem_range] at hm_mem
  rw [hdef]
  refine ⟨by omega, hm_mem.2, fun L hLt hLle hinf => ?_⟩
  rcases eq_or_lt_of_le hLle with rfl | hLlt
  · have hlen_s : (slice (prefixOf T i) (i + 1 - (i + 1)) i).length = i + 1 := by
      rw [Nat.sub_self, length_slice (Nat.zero_le i) (by rw [length_prefixOf hiT]; omega)]
      omega
    have hlen_p : (prefixOf T (i - 1)).length = i := by
      rw [length_prefixOf (by omega)]; omega
    have := hinf.length_le
    omega
  · have hLmem : L ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨hLlt, hinf⟩
    have := Finset.le_max_of_eq hLmem hm
    omega

theorem length_insertionPointStr {T : List α} {i : ℕ} (hi : 0 < i) (hiT : i < T.length) :
    (insertionPointStr T i).length = insertionPointLen T i := by
  have hspec := insertionPointLen_spec hi hiT
  unfold insertionPointStr
  rw [List.length_reverse]
  by_cases h0 : insertionPointLen T i = 0
  · rw [h0, Nat.sub_zero, slice_of_gt (Nat.lt_succ_self i), List.length_nil]
  · rw [length_slice (by omega) (by rw [length_prefixOf hiT]; omega)]
    omega

theorem insertionPointStr_prefix_leafStr {T : List α} {i : ℕ} (hiT : i < T.length) :
    insertionPointStr T i <+: leafStr T i := by
  unfold insertionPointStr leafStr
  rw [← List.reverse_suffix, List.reverse_reverse, List.reverse_reverse]
  have h1 := slice_isSuffix_prefixOf (T := prefixOf T i)
    (l := i + 1 - insertionPointLen T i) (r := i) (by rw [length_prefixOf hiT]; omega)
  simpa [prefixOf, List.take_take] using h1

theorem insertionPointStr_occurs_prev {T : List α} {i : ℕ} (hi : 0 < i) (hiT : i < T.length) :
    (endPos (prefixOf T (i - 1)) (insertionPointStr T i).reverse).Nonempty := by
  rw [endPos_nonempty_iff_isInfix, insertionPointStr, List.reverse_reverse]
  exact (insertionPointLen_spec hi hiT).2.1

/-- `insertionPointStr T i` is always an explicit node of `STree(T_i)`. -/
theorem isExplicitNode_insertionPointStr {T : List α} (hS : HasLeadingSentinel T) {i : ℕ}
    (hi : 0 < i) (hiT : i < T.length) :
    IsExplicitNode (prefixOf T i) (insertionPointStr T i) := by
  have hSi := hS.prefixOf i
  rw [isExplicitNode_iff_isEndPosMaximal hSi]
  have hspec := insertionPointLen_spec hi hiT
  have hpref : insertionPointStr T i <+: leafStr T i := insertionPointStr_prefix_leafStr hiT
  have hsuf_i : (insertionPointStr T i).reverse <:+ prefixOf T i := by
    rw [← List.reverse_prefix, List.reverse_reverse]
    exact hpref
  have hi_mem : i + 1 ∈ endPos (prefixOf T i) (insertionPointStr T i).reverse := by
    refine mem_endPos_iff.mpr ⟨by rw [length_prefixOf hiT], ?_⟩
    simpa [prefixOf, List.take_take] using hsuf_i
  refine ⟨⟨i + 1, hi_mem⟩, fun c hceq => ?_⟩
  have hprev := insertionPointStr_occurs_prev hi hiT
  obtain ⟨k, hk⟩ := hprev
  obtain ⟨hk_le, hk_suf⟩ := mem_endPos_iff.mp hk
  have hlen_prev : (prefixOf T (i - 1)).length = i := by
    rw [length_prefixOf (by omega)]; omega
  have hki : k ∈ endPos (prefixOf T i) (insertionPointStr T i).reverse := by
    refine mem_endPos_iff.mpr ⟨by rw [length_prefixOf hiT]; omega, ?_⟩
    have htake : (prefixOf T i).take k = (prefixOf T (i - 1)).take k := by
      simp only [prefixOf, List.take_take]
      congr 1
      omega
    rwa [htake]
  have hk_c : k ∈ endPos (prefixOf T i) (c :: (insertionPointStr T i).reverse) := hceq.symm ▸ hki
  have hi_c : i + 1 ∈ endPos (prefixOf T i) (c :: (insertionPointStr T i).reverse) :=
    hceq.symm ▸ hi_mem
  obtain ⟨_, hsuf_ic⟩ := mem_endPos_iff.mp hi_c
  have htake_i : (prefixOf T i).take (i + 1) = prefixOf T i :=
    List.take_of_length_le (by rw [length_prefixOf hiT])
  rw [htake_i] at hsuf_ic
  have hlen_u := length_insertionPointStr hi hiT
  have hlen_c : (c :: (insertionPointStr T i).reverse).length = insertionPointLen T i + 1 := by
    simp [hlen_u]
  have hslice_eq : slice (prefixOf T i) (i + 1 - (insertionPointLen T i + 1)) i =
      c :: (insertionPointStr T i).reverse := by
    have h1 := (isSuffix_prefixOf_iff (T := prefixOf T i) (j := i)
      (by rw [length_prefixOf hiT]; omega)).mp (by simpa [prefixOf, List.take_take] using hsuf_ic)
    simpa [hlen_c] using h1.2
  have hinf_prev : (c :: (insertionPointStr T i).reverse) <:+: prefixOf T (i - 1) := by
    obtain ⟨_, hsc⟩ := mem_endPos_iff.mp hk_c
    have htake : (prefixOf T i).take k = (prefixOf T (i - 1)).take k := by
      simp only [prefixOf, List.take_take]
      congr 1
      omega
    rw [htake] at hsc
    exact hsc.isInfix.trans (List.take_prefix k _).isInfix
  exact hspec.2.2 (insertionPointLen T i + 1) (Nat.lt_succ_self _) (by omega)
    (hslice_eq.symm ▸ hinf_prev)

/-- Exact classification of explicit nodes of `STree(T_i)` in terms of `STree(T_{i-1})`:
the explicit nodes of `STree(T_i)` are those of `STree(T_{i-1})`, plus the new leaf `ℓ_i`, plus
`insertionPointStr T i` (which may already have been explicit in `STree(T_{i-1})`). -/
theorem isExplicitNode_step_iff {T : List α} (hS : HasLeadingSentinel T) {i : ℕ}
    (hi : 0 < i) (hiT : i < T.length) (x : List α) :
    IsExplicitNode (prefixOf T i) x ↔
      IsExplicitNode (prefixOf T (i - 1)) x ∨
        x = insertionPointStr T i ∨
        x = leafStr T i := by
  have hSi := hS.prefixOf i
  have hSprev := hS.prefixOf (i - 1)
  have hT_split : prefixOf T i = prefixOf T (i - 1) ++ [T[i]] := by
    have h1 : prefixOf T i = slice T 0 i := (slice_zero_eq_prefixOf T i).symm
    have h2 : prefixOf T (i - 1) = slice T 0 (i - 1) := (slice_zero_eq_prefixOf T (i - 1)).symm
    rw [h1, h2]
    have hi1 : i = (i - 1) + 1 := by omega
    conv_lhs => rw [hi1]
    have h := slice_extend_right (T := T) (l := 0) (r := i - 1) (Nat.zero_le _) (by omega)
    simpa [← hi1] using h
  have hlen_prev : (prefixOf T (i - 1)).length = i := by
    rw [length_prefixOf (by omega)]; omega
  have hspec := insertionPointLen_spec hi hiT
  have hulen := length_insertionPointStr hi hiT
  have husuf : (insertionPointStr T i).reverse <:+ prefixOf T i := by
    rw [← List.reverse_prefix, List.reverse_reverse]
    exact insertionPointStr_prefix_leafStr hiT
  rw [isExplicitNode_iff_isEndPosMaximal hSi, isExplicitNode_iff_isEndPosMaximal hSprev]
  constructor
  · intro ⟨hne_i, hmax_i⟩
    by_cases hprev_ne : (endPos (prefixOf T (i - 1)) x.reverse).Nonempty
    · by_cases hlen_u : x = insertionPointStr T i
      · exact Or.inr (Or.inl hlen_u)
      · left
        refine ⟨hprev_ne, fun c hceq => ?_⟩
        apply hmax_i c
        rw [hT_split, endPos_append_singleton, endPos_append_singleton, ← hT_split, hceq]
        have hsuf_iff : c :: x.reverse <:+ prefixOf T i ↔ x.reverse <:+ prefixOf T i := by
          constructor
          · exact fun h => (List.suffix_cons c x.reverse).trans h
          · intro hxsuf
            have hx_le : x.length ≤ insertionPointLen T i := by
              by_contra hgt
              have hlt : insertionPointLen T i < x.length := by omega
              have hx_le_i1 : x.length ≤ i + 1 := by
                have := hxsuf.length_le
                rw [List.length_reverse, length_prefixOf hiT] at this
                exact this
              have hslice_x : slice (prefixOf T i) (i + 1 - x.length) i = x.reverse := by
                have h1 := (isSuffix_prefixOf_iff (T := prefixOf T i) (j := i)
                  (by rw [length_prefixOf hiT]; omega)).mp
                  (by simpa [prefixOf, List.take_take] using hxsuf)
                simpa [List.length_reverse] using h1.2
              exact hspec.2.2 x.length hlt hx_le_i1
                (hslice_x.symm ▸ endPos_nonempty_iff_isInfix.mp hprev_ne)
            have hx_lt : x.length < insertionPointLen T i := by
              rcases lt_or_eq_of_le hx_le with hlt | heq
              · exact hlt
              · exfalso
                apply hlen_u
                have h1 : x.reverse <:+ (insertionPointStr T i).reverse :=
                  List.suffix_of_suffix_length_le hxsuf husuf (by simp [heq, hulen])
                exact List.reverse_injective (h1.eq_of_length (by simp [heq, hulen]))
            have hxsuf_u : x.reverse <:+ (insertionPointStr T i).reverse :=
              List.suffix_of_suffix_length_le hxsuf husuf (by simp [hx_lt.le, hulen])
            obtain ⟨p, hp⟩ := hxsuf_u
            have hpne : p ≠ [] := by
              intro hnil; subst hnil
              have := congrArg List.length hp
              simp [hulen] at this
              omega
            set d := p.getLast hpne
            have hdx_suf : d :: x.reverse <:+ (insertionPointStr T i).reverse := by
              refine ⟨p.dropLast, ?_⟩
              rw [← hp, ← List.singleton_append, ← List.append_assoc,
                List.dropLast_append_getLast hpne]
            have hd_prev : (endPos (prefixOf T (i - 1)) (d :: x.reverse)).Nonempty :=
              (insertionPointStr_occurs_prev hi hiT).mono (endPos_subset_of_suffix hdx_suf)
            obtain ⟨k, hkd⟩ := hd_prev
            have hkx : k ∈ endPos (prefixOf T (i - 1)) x.reverse :=
              endPos_subset_of_suffix (List.suffix_cons d x.reverse) hkd
            have hkc : k ∈ endPos (prefixOf T (i - 1)) (c :: x.reverse) := hceq.symm ▸ hkx
            obtain ⟨_, hsd⟩ := mem_endPos_iff.mp hkd
            obtain ⟨_, hsc⟩ := mem_endPos_iff.mp hkc
            have hcd : c = d := by
              have h1 := List.suffix_iff_eq_drop.mp hsc
              have h2 := List.suffix_iff_eq_drop.mp hsd
              have h3 : c :: x.reverse = d :: x.reverse := by rw [h1, h2]; simp
              exact (List.cons.inj h3).1
            rw [hcd]
            exact hdx_suf.trans husuf
        by_cases hxs : x.reverse <:+ prefixOf T i
        · simp [hxs, hsuf_iff.mpr hxs]
        · simp [hxs, mt hsuf_iff.mp hxs]
    · right; right
      have hne_eq : endPos (prefixOf T i) x.reverse = {i + 1} := by
        rw [hT_split, endPos_append_singleton, ← hT_split] at hne_i ⊢
        have hempty : endPos (prefixOf T (i - 1)) x.reverse = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hprev_ne
        rw [hempty, Finset.empty_union] at hne_i ⊢
        split_ifs at hne_i ⊢ with hsuf
        · simp [hlen_prev]
        · simp at hne_i
      have hleaf_max := isEndPosMaximal_prefixOf hSi (i := i) (by rw [length_prefixOf hiT]; omega)
      have hleaf_ep : endPos (prefixOf T i) (prefixOf T i) = {i + 1} := by
        have := endPos_take_of_sentinel hSi (k := i + 1) (Nat.succ_pos i)
          (by rw [length_prefixOf hiT])
        simpa [prefixOf, List.take_take] using this
      have hrev_eq : x.reverse = prefixOf T i :=
        eq_of_isEndPosMaximal_of_endPos_eq ⟨hne_i, hmax_i⟩
          (by simpa [prefixOf, List.take_take] using hleaf_max)
          (hne_eq.trans hleaf_ep.symm)
      rw [leafStr, ← hrev_eq, List.reverse_reverse]
  · rintro (⟨hne_prev, hmax_prev⟩ | rfl | rfl)
    · refine ⟨?_, fun c hceq => ?_⟩
      · rw [hT_split, endPos_append_singleton, ← hT_split]
        exact hne_prev.mono Finset.subset_union_left
      · apply hmax_prev c
        ext k
        by_cases hk : k ≤ i
        · have h1 := Finset.ext_iff.mp hceq k
          rw [hT_split, endPos_append_singleton, endPos_append_singleton, ← hT_split,
            hlen_prev] at h1
          have hne_k : k ≠ i + 1 := by omega
          have hnot1 : k ∉ (if c :: x.reverse <:+ prefixOf T i then ({i +
            1} : Finset ℕ) else ∅) := by
            split_ifs <;> simp [hne_k]
          have hnot2 : k ∉ (if x.reverse <:+ prefixOf T i then ({i + 1} : Finset ℕ) else ∅) := by
            split_ifs <;> simp [hne_k]
          simpa [hnot1, hnot2] using h1
        · constructor <;> intro hm <;>
            exact absurd (mem_endPos_iff.mp hm).1 (by omega)
    · exact (isExplicitNode_iff_isEndPosMaximal hSi).mp (isExplicitNode_insertionPointStr hS hi hiT)
    · have := isExplicitNode_leaf (T := prefixOf T i) (i := i)
        (by rw [length_prefixOf hiT]; omega)
      have hleaf_eq : leafStr (prefixOf T i) i = leafStr T i := by
        simp [leafStr, prefixOf, List.take_take]
      rw [← hleaf_eq]
      exact (isExplicitNode_iff_isEndPosMaximal hSi).mp this

/-- In `STree(T_i)`, `(insertionPointStr T i, leafStr T i)` is always a tree edge. -/
theorem isSTreeEdge_insertionPoint_leaf {T : List α} (hS : HasLeadingSentinel T) {i : ℕ}
    (hi : 0 < i) (hiT : i < T.length) :
    IsSTreeEdge (prefixOf T i) (insertionPointStr T i) (leafStr T i) := by
  have hSi := hS.prefixOf i
  have hspec := insertionPointLen_spec hi hiT
  have hulen := length_insertionPointStr hi hiT
  have hleaf_len : (leafStr T i).length = i + 1 := by
    rw [leafStr, List.length_reverse, length_prefixOf hiT]
  have hleaf_exp : IsExplicitNode (prefixOf T i) (leafStr T i) := by
    have h1 := isExplicitNode_leaf (T := prefixOf T i) (i := i)
      (by rw [length_prefixOf hiT]; omega)
    simpa [leafStr, prefixOf, List.take_take] using h1
  refine ⟨isExplicitNode_insertionPointStr hS hi hiT, hleaf_exp,
    insertionPointStr_prefix_leafStr hiT, by omega, fun w hw huw hwl => ?_⟩
  rcases (isExplicitNode_step_iff hS hi hiT w).mp hw with hw_prev | rfl | rfl
  · left
    have hw_ne : (endPos (prefixOf T (i - 1)) w.reverse).Nonempty :=
      ((isExplicitNode_iff_isEndPosMaximal (hS.prefixOf (i - 1))).mp hw_prev).1
    have hw_suf : w.reverse <:+ prefixOf T i := by
      rw [← List.reverse_prefix, List.reverse_reverse]; exact hwl
    have hw_le_i1 : w.length ≤ i + 1 := by
      have := hwl.length_le; omega
    have hw_le_u : w.length ≤ insertionPointLen T i := by
      by_contra hgt
      have hslice_w : slice (prefixOf T i) (i + 1 - w.length) i = w.reverse := by
        have h1 := (isSuffix_prefixOf_iff (T := prefixOf T i) (j := i)
          (by rw [length_prefixOf hiT]; omega)).mp
          (by simpa [prefixOf, List.take_take] using hw_suf)
        simpa [List.length_reverse] using h1.2
      exact hspec.2.2 w.length (by omega) hw_le_i1
        (hslice_w.symm ▸ endPos_nonempty_iff_isInfix.mp hw_ne)
    have hlen_eq : w.length = (insertionPointStr T i).length :=
      le_antisymm (by omega) huw.length_le
    exact (List.prefix_iff_eq_take.mp huw).symm ▸ by
      rw [← hlen_eq, List.take_length]
  · exact Or.inl rfl
  · exact Or.inr rfl

end SuffixTreeSpec

end Papers.arxiv_2607_00612
