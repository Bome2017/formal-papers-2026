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

public import Mathlib.Order.WithBot
public import Papers.arxiv_2607_00612.LCSTOnline

import Mathlib.Data.List.Infix

/-!
# Online Computation of Maximal Closed Substrings (Section 4)

This module formalizes Section 4 of Shibata, Umezaki, Mieno, Nakashima, and Inenaga,
*Online computation of maximal closed substrings* (`arXiv:2607.00612`):

* **Lemma 4 (`lem:mcsuf_lastpos_characterization`, `main.tex:360-413`)**: exact characterization
  of the borders of maximal closed suffixes (MCSufs) of `T_i` as the set `ℬ_i`.
* **Corollary 3 (`cor:Di_MCSuf_borders_new`, `main.tex:431-435`)**: exact one-to-one
  correspondence between edges `(u, v) ∈ D_i` and MCSufs of `T_i`.
* **Lemma 5 (`lem:online_mcsuf_time`, `main.tex:439-450`)**: executable online algorithm
  computing all MCSufs after every character append in `O(n log n)` total time and `O(n)`
  working space for arbitrary strings `T : List α`.
* **Theorem 3 (`thm:online_mcsset_time`, `main.tex:459-482`)**: executable online algorithm
  maintaining the ordered array `MCS` of all maximal closed substrings `(p, q, m)` in
  `O(n log n)` total time and `O(n + |MCS|)` working space for arbitrary strings `T : List α`.

## Main definitions

* `Papers.arxiv_2607_00612.MCSRecord`: record `(startPos, endPos, borderLen)` for an MCS/MCSuf.
* `Papers.arxiv_2607_00612.OnlineMCSufState`, `OnlineMCSufState.step`,
  `OnlineMCSufState.runOnline`: online MCSuf engine.
* `Papers.arxiv_2607_00612.OnlineMCSState`, `OnlineMCSState.step`,
  `OnlineMCSState.buildOnline`: online MCS array maintenance.

## Main results

* `Papers.arxiv_2607_00612.mcsuf_lastpos_characterization`: Lemma 4.
* `Papers.arxiv_2607_00612.cor_Di_MCSuf_borders_new`: Corollary 3.
* `Papers.arxiv_2607_00612.online_mcsuf_time`: Lemma 5.
* `Papers.arxiv_2607_00612.online_mcsset_time`: Theorem 3.

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.KMP

section Lemma4AndCorollary3

variable {α : Type*} [DecidableEq α]

/-- Helper for Lemma 4: for a nonempty suffix `b = T_i[k..i]` occurring in `T_{i-1}` with
rightmost previous ending position `j`, the substring `s = T_i[j + 1 - |b| .. i]` is closed
with border `b`, and `lastPos_{T_{i-1}}(T_i[k-1..i]) = some j` iff `s` is NOT left-maximal. -/
private theorem nonempty_border_closed_and_leftMax {T : List α} {i k j : ℕ}
    (hi : 0 < i) (hiT : i < T.length) (hk1 : 1 ≤ k) (hki : k ≤ i)
    (hlp : lastPos (prefixOf T (i - 1)) (slice (prefixOf T i) k i) = some j) :
    let b := slice (prefixOf T i) k i
    let bPlus := slice (prefixOf T i) (k - 1) i
    b.length ≤ j + 1 ∧
    j < i ∧
    IsClosed (slice (prefixOf T i) (j + 1 - b.length) i) ∧
    border (slice (prefixOf T i) (j + 1 - b.length) i) = b ∧
    (IsMCSuf (prefixOf T i) (j + 1 - b.length) ↔
      lastPos (prefixOf T (i - 1)) bPlus ≠ some j) := by
  have hlen_i : (prefixOf T i).length = i + 1 := length_prefixOf hiT
  have hlen_prev : (prefixOf T (i - 1)).length = i := by
    rw [length_prefixOf (by omega)]; omega
  set b := slice (prefixOf T i) k i
  set bPlus := slice (prefixOf T i) (k - 1) i
  have hblen : b.length = i + 1 - k := length_slice hki (by omega)
  have hbne : b ≠ [] := slice_ne_nil hki (by omega)
  obtain ⟨hj_lt, hb_le_j, hslice_j, hmax_j⟩ := lastPos_eq_some_iff_slice.mp hlp
  have hj_lt_i : j < i := by omega
  set l := j + 1 - b.length
  have hl_le_j : l ≤ j := by omega
  have hl_lt_i : l < i := by omega
  set s := slice (prefixOf T i) l i
  have hslen : s.length = i + 1 - l := length_slice (by omega) (by omega)
  have hs2 : 2 ≤ s.length := by omega
  have hblt_s : b.length < s.length := by omega
  have htake_s : s.take b.length = b := by
    have h1 : s.take b.length = slice (prefixOf T i) l j := by
      rw [take_slice (by omega : b.length ≤ i + 1 - l)]
      simp only [slice_eq_take_drop]
      congr 1; omega
    rw [h1, slice_prefixOf (by omega : j ≤ i)]
    have h2 : slice (prefixOf T (i - 1)) l j = slice T l j :=
      slice_prefixOf (by omega : j ≤ i - 1)
    rw [← h2]
    exact hslice_j
  have hpref : b <+: s := List.prefix_iff_eq_take.mpr htake_s.symm
  have hsuf : b <:+ s := by
    have h1 : b <:+ prefixOf T i := by
      simpa [b, prefixOf, List.take_take] using
        slice_isSuffix_prefixOf (T := prefixOf T i) (l := k) (r := i) (by omega)
    have h2 : s <:+ prefixOf T i := by
      simpa [s, prefixOf, List.take_take] using
        slice_isSuffix_prefixOf (T := prefixOf T i) (l := l) (r := i) (by omega)
    exact List.suffix_of_suffix_length_le h1 h2 hblt_s.le
  have hno : ∀ t, 0 < t → t + b.length < s.length → (s.drop t).take b.length ≠ b := by
    intro t ht0 htb heq
    set j' := l + t + b.length - 1
    have hj'_lt : j' < (prefixOf T (i - 1)).length := by omega
    have hj'_gt : j < j' := by omega
    have hslice_j' : slice (prefixOf T (i - 1)) (j' + 1 - b.length) j' = b := by
      have hidx : j' + 1 - b.length = l + t := by omega
      rw [hidx, slice_prefixOf (by omega : j' ≤ i - 1)]
      have hdrop : (s.drop t).take b.length = slice T (l + t) j' := by
        rw [drop_slice, List.take_take, Nat.min_eq_left (by omega)]
        simp only [slice_eq_take_drop, prefixOf, List.drop_take, List.take_take]
        congr 1; omega
      rw [← hdrop]
      exact heq
    have := hmax_j j' hj'_lt (by omega) hslice_j'
    omega
  have hclosed : IsClosed s :=
    (isClosed_iff_consecutive_border hs2).mpr ⟨b, hbne, hblt_s, hpref, hsuf, hno⟩
  have hborder : border s = b := eq_border_of_consecutive_occ hblt_s hpref hsuf hno
  have hmb : maxBorderLen s = b.length := by
    rw [← length_border (by omega), hborder]
  have hbp_len : bPlus.length = b.length + 1 := by
    rw [length_slice (by omega) (by omega)]; omega
  have hbp_ext : bPlus = T[k - 1]'(by omega) :: b := by
    have h1 := slice_extend_left (T := prefixOf T i) (l := k) (r := i) (by omega) hki (by omega)
    rw [getElem_prefixOf (by omega)] at h1
    exact h1
  have hlp_bplus_iff : lastPos (prefixOf T (i - 1)) bPlus = some j ↔
      ∃ hl0 : 0 < l, T[l - 1]'(by omega) = T[k - 1]'(by omega) := by
    constructor
    · intro hlp'
      obtain ⟨_, hbp_le, hbp_sl, _⟩ := lastPos_eq_some_iff_slice.mp hlp'
      have hl0 : 0 < l := by omega
      refine ⟨hl0, ?_⟩
      have hidx : j + 1 - bPlus.length = l - 1 := by omega
      rw [hidx] at hbp_sl
      have hget0 := congrArg (fun w => w[0]?) hbp_sl
      have hlen_sl : 0 < (slice (prefixOf T (i - 1)) (l - 1) j).length := by
        rw [length_slice (by omega) (by omega)]; omega
      rw [List.getElem?_eq_getElem hlen_sl, getElem_slice hlen_sl,
        getElem_prefixOf (by omega), hbp_ext, List.getElem?_cons_zero] at hget0
      simpa using Option.some.inj hget0
    · rintro ⟨hl0, hchar⟩
      rw [lastPos_eq_some_iff]
      have hbp_suf_j : bPlus <:+ prefixOf (prefixOf T (i - 1)) j := by
        rw [isSuffix_prefixOf_iff hj_lt]
        refine ⟨by omega, ?_⟩
        have hidx : j + 1 - bPlus.length = l - 1 := by omega
        rw [hidx, slice_extend_left (by omega) hl_le_j hj_lt,
          getElem_prefixOf (by omega), hslice_j, hbp_ext, hchar]
      refine ⟨hj_lt, hbp_suf_j, fun j' hj' hsuf' => ?_⟩
      have hb_suf_bp : b <:+ bPlus := by rw [hbp_ext]; exact List.suffix_cons _ _
      exact (lastPos_eq_some_iff.mp hlp).2.2 j' hj' (hb_suf_bp.trans hsuf')
  have hmcsuf_iff : IsMCSuf (prefixOf T i) l ↔ lastPos (prefixOf T (i - 1)) bPlus ≠ some j := by
    rw [isMCSuf_iff_isLeftMaximalClosed (by omega)]
    have hi_sub : (prefixOf T i).length - 1 = i := by omega
    rw [hi_sub, isLeftMaximalClosed_iff (by omega) (by omega) hclosed, ne_eq, hlp_bplus_iff]
    have hmb' : maxBorderLen (slice (prefixOf T i) l i) = b.length := hmb
    simp only [hmb']
    have hik : i - b.length = k - 1 := by omega
    constructor
    · rintro (hl0 | ⟨hlpos, hne⟩)
      · rintro ⟨hpos, _⟩; omega
      · rintro ⟨_, hchar⟩
        rw [getElem_prefixOf (by omega), getElem_prefixOf (by omega)] at hne
        exact hne (by simpa [hik] using hchar)
    · intro hnot
      by_cases hl0 : l = 0
      · exact Or.inl hl0
      · right
        refine ⟨by omega, fun heq => hnot ⟨by omega, ?_⟩⟩
        rw [getElem_prefixOf (by omega), getElem_prefixOf (by omega)] at heq
        simpa [hik] using heq
  exact ⟨hb_le_j, hj_lt_i, hclosed, hborder, hmcsuf_iff⟩

/-- **Lemma 4 (`lem:mcsuf_lastpos_characterization`, `main.tex:360-413`)**:
For `HasLeadingSentinel T` and `0 < i < T.length`, the set `ℬ_i` (`MemBi T i`) is precisely the
set of borders of maximal closed suffixes of `T_i`. More precisely:
1. For every `b ∈ ℬ_i`, `lastPos_{T_{i-1}}(b) = some j` exists with `|b| ≤ j + 1`, and
   `s_b = T_i[j + 1 - |b| .. i]` is an MCSuf of `T_i` with `border s_b = b`.
2. Conversely, for every MCSuf `T_i[l..i]` of `T_i`, its border `b` belongs to `ℬ_i` and
   `l = j + 1 - |b|` where `lastPos_{T_{i-1}}(b) = some j`. -/
theorem mcsuf_lastpos_characterization {T : List α} (hS : HasLeadingSentinel T)
    {i : ℕ} (hi : 0 < i) (hiT : i < T.length) :
    (∀ b : List α, MemBi T i b →
      ∃ j, lastPos (prefixOf T (i - 1)) b = some j ∧
        b.length ≤ j + 1 ∧
        IsMCSuf (prefixOf T i) (j + 1 - b.length) ∧
        border (slice (prefixOf T i) (j + 1 - b.length) i) = b) ∧
    (∀ l : ℕ, IsMCSuf (prefixOf T i) l →
      let b := border (slice (prefixOf T i) l i)
      MemBi T i b ∧
      ∃ j, lastPos (prefixOf T (i - 1)) b = some j ∧
        b.length ≤ j + 1 ∧ l = j + 1 - b.length) := by
  have hlen_i : (prefixOf T i).length = i + 1 := length_prefixOf hiT
  have hlen_prev : (prefixOf T (i - 1)).length = i := by
    rw [length_prefixOf (by omega)]; omega
  constructor
  · intro b hbi
    obtain ⟨k, hk1, hkle, rfl, hsome, hne⟩ := (lcst_Di_lastpos_change hS hi hiT b).mp hbi
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
    by_cases hki : k ≤ i
    · have hmain := nonempty_border_closed_and_leftMax hi hiT hk1 hki hj
      exact ⟨j, hj, hmain.1, hmain.2.2.2.2.mpr (by rw [← hj]; exact hne.symm), hmain.2.2.2.1⟩
    · have hkeq : k = i + 1 := by omega
      subst hkeq
      have hnil : slice (prefixOf T i) (i + 1) i = [] := slice_of_gt (Nat.lt_succ_self i)
      have hj_eq : j = i - 1 := by
        rw [hnil, lastPos_nil (by omega), hlen_prev] at hj
        exact (Option.some.inj hj).symm
      subst hj_eq
      have hsing : slice (prefixOf T i) i i = [T[i]] := by
        rw [slice_singleton (by omega), getElem_prefixOf (by omega)]
      have hcl : IsClosed (slice (prefixOf T i) i i) := hsing ▸ isClosed_singleton _
      have hmb0 : maxBorderLen (slice (prefixOf T i) i i) = 0 := by
        rw [hsing]
        have hlt := maxBorderLen_lt_length (w := [T[i]]) (by simp)
        rw [List.length_singleton] at hlt; omega
      have hne_char : T[i - 1]'(by omega) ≠ T[i] := by
        intro heq
        have hbp : slice (prefixOf T i) (i + 1 - 1) i = [T[i]] := by simpa using hsing
        rw [hnil, lastPos_nil (by omega), hlen_prev, hbp] at hne
        exact hne ((lastPos_prefix_singleton_eq_iff hi hiT).mpr heq).symm
      refine ⟨i - 1, hj, by simp [hnil], ?_, ?_⟩
      · have hidx : i - 1 + 1 - (slice (prefixOf T i) (i + 1) i).length = i := by
          simp [hnil]; omega
        rw [hidx, isMCSuf_iff_isLeftMaximalClosed (by omega)]
        have hi_sub : (prefixOf T i).length - 1 = i := by omega
        rw [hi_sub, isLeftMaximalClosed_iff le_rfl (by omega) hcl]
        simp only [hmb0]
        right
        refine ⟨hi, ?_⟩
        rw [getElem_prefixOf (by omega), getElem_prefixOf (by omega)]
        simpa using hne_char
      · have hidx : i - 1 + 1 - (slice (prefixOf T i) (i + 1) i).length = i := by
          simp [hnil]; omega
        rw [hidx, hnil, border_eq_nil_of_maxBorderLen_zero hmb0]
  · intro l hmcsuf
    have hi_sub : (prefixOf T i).length - 1 = i := by omega
    have hlm : IsLeftMaximalClosed (prefixOf T i) l i := by
      have h1 := (isMCSuf_iff_isLeftMaximalClosed (by omega)).mp hmcsuf
      rwa [hi_sub] at h1
    have hli : l ≤ i := hlm.le
    have hcl : IsClosed (slice (prefixOf T i) l i) := hlm.isClosed
    set s := slice (prefixOf T i) l i
    set b := border s
    have hslen : s.length = i + 1 - l := length_slice hli (by omega)
    have hblen : b.length = maxBorderLen s := length_border (by omega)
    by_cases hb0 : maxBorderLen s = 0
    · have hs1 : s.length = 1 := length_eq_one_of_isClosed_maxBorderLen_zero hcl hb0
      have hleq : l = i := by omega
      subst l
      have hbnil : b = [] := border_eq_nil_of_maxBorderLen_zero hb0
      have hne_char : T[i - 1]'(by omega) ≠ T[i] := by
        have h1 := (isLeftMaximalClosed_iff le_rfl (by omega) hcl).mp hlm
        rcases h1 with h0 | ⟨_, hne⟩
        · omega
        · have hb0' : maxBorderLen (slice (prefixOf T i) i i) = 0 := hb0
          simp only [hb0'] at hne
          rw [getElem_prefixOf (by omega), getElem_prefixOf (by omega)] at hne
          simpa using hne
      have hbp : slice (prefixOf T i) i i = [T[i]] := by
        rw [slice_singleton (by omega), getElem_prefixOf (by omega)]
      have hlp_nil : lastPos (prefixOf T (i - 1)) [] = some (i - 1) := by
        rw [lastPos_nil (by omega), hlen_prev]
      have hlp_ne : lastPos (prefixOf T (i - 1)) [] ≠ lastPos (prefixOf T (i - 1)) [T[i]] := by
        rw [hlp_nil]
        intro heq
        exact hne_char ((lastPos_prefix_singleton_eq_iff hi hiT).mp heq.symm)
      refine ⟨?_, i - 1, by rw [hbnil, hlp_nil], by simp [hbnil], by simp [hbnil]; omega⟩
      rw [hbnil, lcst_Di_lastpos_change hS hi hiT]
      refine ⟨i + 1, by omega, le_rfl, (slice_of_gt (Nat.lt_succ_self i)).symm,
        by rw [hlp_nil]; simp, ?_⟩
      simpa [hbp] using hlp_ne
    · have hs2 : 2 ≤ s.length := by
        have := maxBorderLen_lt_length (w := s) (by omega); omega
      obtain ⟨b', hb'ne, hb'lt, hb'pref, hb'suf, hb'no⟩ :=
        (isClosed_iff_consecutive_border hs2).mp hcl
      have hb'_eq : b' = b := (eq_border_of_consecutive_occ hb'lt hb'pref hb'suf hb'no).symm
      subst hb'_eq
      set j := l + b.length - 1
      have hj_lt : j < i := by omega
      have hlb : l = j + 1 - b.length := by omega
      have hslice_j : slice (prefixOf T (i - 1)) l j = b := by
        have h1 : slice (prefixOf T (i - 1)) l j = s.take b.length := by
          rw [slice_prefixOf (by omega : j ≤ i - 1), take_slice (by omega : b.length ≤ i + 1 - l)]
          rw [← slice_prefixOf (by omega : j ≤ i)]
          simp only [slice_eq_take_drop]
          congr 1; omega
        rw [h1]
        exact (List.prefix_iff_eq_take.mp hb'pref).symm
      have hlp : lastPos (prefixOf T (i - 1)) b = some j := by
        rw [lastPos_eq_some_iff_slice]
        refine ⟨by omega, by omega, by rw [← hlb]; exact hslice_j, fun j' hj' hbl' hgj' => ?_⟩
        by_contra hgt
        set t := j' + 1 - b.length - l
        have ht0 : 0 < t := by omega
        have htb : t + b.length < s.length := by omega
        have hdrop : (s.drop t).take b.length = b := by
          have h1 : (s.drop t).take b.length =
              slice (prefixOf T (i - 1)) (j' + 1 - b.length) j' := by
            rw [drop_slice, List.take_take, Nat.min_eq_left (by omega)]
            rw [slice_prefixOf (by omega : j' ≤ i - 1)]
            simp only [slice_eq_take_drop, prefixOf, List.drop_take, List.take_take]
            have hl1 : l + t = j' + 1 - b.length := by omega
            rw [hl1]
            congr 1; omega
          rw [h1]
          exact hgj'
        exact hb'no t ht0 htb hdrop
      set k := i + 1 - b.length
      have hk1 : 1 ≤ k := by omega
      have hki : k ≤ i := by omega
      have hb_slice : b = slice (prefixOf T i) k i := by
        have hs_suf : s <:+ prefixOf T i := by
          simpa [s, prefixOf, List.take_take] using
            slice_isSuffix_prefixOf (T := prefixOf T i) (l := l) (r := i) (by omega)
        have hb_suf : b <:+ prefixOf T i := hb'suf.trans hs_suf
        have h1 := (slice_eq_of_isSuffix_prefixOf hiT hb_suf).2.symm
        rwa [← slice_prefixOf (i := i) le_rfl] at h1
      have hlp_k : lastPos (prefixOf T (i - 1)) (slice (prefixOf T i) k i) = some j :=
        hb_slice ▸ hlp
      have hmain := nonempty_border_closed_and_leftMax hi hiT hk1 hki hlp_k
      have hne_lp : lastPos (prefixOf T (i - 1)) b ≠
          lastPos (prefixOf T (i - 1)) (slice (prefixOf T i) (k - 1) i) := by
        rw [hlp]
        have h1 : IsMCSuf (prefixOf T i) (j + 1 - (slice (prefixOf T i) k i).length) := by
          rw [← hb_slice, ← hlb]; exact hmcsuf
        exact (hmain.2.2.2.2.mp h1).symm
      refine ⟨?_, j, hlp, by omega, hlb⟩
      rw [lcst_Di_lastpos_change hS hi hiT]
      exact ⟨k, hk1, by omega, hb_slice, by rw [hlp]; simp, hne_lp⟩

/-- **Corollary 3 (`cor:Di_MCSuf_borders_new`, `main.tex:431-435`)**:
For every edge `(u, v) ∈ D_i`, letting `j = lastPos_{T_{i-1}}(str(u)^R)`, the suffix
`T_i[j + 1 - |str(u)| .. i]` is an MCSuf of `T_i` with border `str(u)^R`.
Conversely, every MCSuf of `T_i` arises from a unique edge `(u, v) ∈ D_i`. -/
theorem cor_Di_MCSuf_borders_new {T : List α} (hS : HasLeadingSentinel T)
    {i : ℕ} (hi : 0 < i) (hiT : i < T.length) :
    (∀ u v, IsInDi T i u v →
      ∃ j, lastPos (prefixOf T (i - 1)) u.reverse = some j ∧
        u.length ≤ j + 1 ∧
        IsMCSuf (prefixOf T i) (j + 1 - u.length) ∧
        border (slice (prefixOf T i) (j + 1 - u.length) i) = u.reverse) ∧
    (∀ l : ℕ, IsMCSuf (prefixOf T i) l →
      ∃! e : List α × List α,
        IsInDi T i e.1 e.2 ∧
        ∃ j, lastPos (prefixOf T (i - 1)) e.1.reverse = some j ∧
          e.1.length ≤ j + 1 ∧ l = j + 1 - e.1.length) := by
  have hL4 := mcsuf_lastpos_characterization hS hi hiT
  constructor
  · intro u v hDi
    have hbi : MemBi T i u.reverse := ⟨u, v, hDi, rfl⟩
    obtain ⟨j, hlp, hle, hmcsuf, hbd⟩ := hL4.1 u.reverse hbi
    rw [List.length_reverse] at hle hmcsuf hbd
    exact ⟨j, hlp, hle, hmcsuf, hbd⟩
  · intro l hmcsuf
    obtain ⟨hbi, j, hlp, hle, hleq⟩ := hL4.2 l hmcsuf
    obtain ⟨u, v, hDi, hrev⟩ := hbi
    have hulen : (border (slice (prefixOf T i) l i)).length = u.length := by
      rw [hrev, List.length_reverse]
    rw [hulen] at hle hleq
    refine ⟨(u, v), ⟨hDi, j, by rwa [← hrev], hle, hleq⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hDi', j', hlp', _, hleq'⟩
    dsimp only at hDi' hlp' hleq'
    have hbd1 : border (slice (prefixOf T i) l i) = u.reverse := hrev
    have hbd2 : border (slice (prefixOf T i) l i) = u'.reverse := by
      have hbi' : MemBi T i u'.reverse := ⟨u', v', hDi', rfl⟩
      obtain ⟨j'', hlp'', _, _, hbd''⟩ := hL4.1 u'.reverse hbi'
      have hjeq : j'' = j' := Option.some.inj (hlp''.symm.trans hlp')
      subst hjeq
      rw [hleq']
      simpa [List.length_reverse] using hbd''
    have hu_eq : u' = u := List.reverse_injective (hbd2.symm.trans hbd1)
    subst hu_eq
    have hv_eq : v' = v := by
      have he1 := hDi.2.1
      have he2 := hDi'.2.1
      have hp1 := hDi.2.2.1
      have hp2 := hDi'.2.2.1
      rcases List.prefix_or_prefix_of_prefix hp2 hp1 with h21 | h12
      · rcases he1.minimal v' he2.dst_explicit he2.isPrefix h21 with hEq | hEq
        · exfalso; have := he2.len_lt; rw [hEq] at this; omega
        · exact hEq
      · rcases he2.minimal v he1.dst_explicit he1.isPrefix h12 with hEq | hEq
        · exfalso; have := he1.len_lt; rw [hEq] at this; omega
        · exact hEq.symm
    subst hv_eq
    rfl

end Lemma4AndCorollary3

section OnlineMCSAlgorithms

variable {α : Type*} [LinearOrder α]

/-- Every tuple node emitted by `LCSTState.step` is a valid node ID `< st'.nodes.size`. -/
private theorem lcst_step_tuples_node_lt {state : LCSTState α} {T : List α} (h : LCSTInv state T)
    (c : α) :
    ∀ t ∈ (LCSTState.step state c).ret.2,
      t.node < (LCSTState.step state c).ret.1.st.nodes.size := by
  by_cases hT : T = []
  · subst hT
    have hnil := (lcst_step_spec_base h c).2.1
    intro t ht; rw [hnil] at ht; simp at ht
  · have hTpos : 0 < T.length := List.length_pos_of_ne_nil hT
    have hn : state.st.text.size = T.length := by rw [← h.st_inv.text_eq]; rfl
    have hLCT : LCTInv (streeLCSTCfg state.st T) state.lct := by
      rw [← lcstCfg_of_ne_nil hT]; exact h.lct_inv
    obtain ⟨hST', hMet⟩ := OnlineSTree.stepAux_spec h.st_inv c
    generalize haux_eq : OnlineSTree.stepAux state.st c = auxRes at hST' hMet
    generalize hst'_eq : auxRes.ret.1 = st' at hST' hMet
    have hev := hMet.ev_leaf
    have hst_eq : (LCSTState.step state c).ret.1.st = st' := by
      rw [LCSTState.step_ret_st, OnlineSTree.step_ret, haux_eq, hst'_eq]
    rw [hst_eq]
    cases hev_eq : auxRes.ret.2.1 with
    | attach u lf =>
      rw [hev_eq] at hev; dsimp only at hev
      obtain ⟨_, hu_lt, hsz', _, _, _, _⟩ := hev
      have hexp := LCTState.expose_spec hLCT (v := u) (by rw [streeLCSTCfg_N]; exact hu_lt)
      generalize hexp_eq : LCTState.expose state.lct u = expRes at hexp
      rcases hexp_ret : expRes.ret with ⟨lct1, j_u, above, det⟩
      simp only [hexp_ret] at hexp
      have habove := hexp.2.2.2.2.2.2.2.1
      have hstep_ret : (OnlineSTree.step state.st c).ret = (st', .attach u lf) := by
        rw [OnlineSTree.step_ret, haux_eq, hst'_eq, hev_eq]
      have hlcst_step := LCSTState.step_of_attach (by omega : state.st.text.size ≠ 0) hstep_ret
      have htup_eq : (LCSTState.step state c).ret.2 =
          ⟨u, (OnlineSTree.getNode st'.nodes u).len, j_u⟩ ::
            above.map (fun pj => ⟨pj.1, (OnlineSTree.getNode st'.nodes pj.1).len, pj.2⟩) := by
        have h1 := congrArg Prod.snd hlcst_step.1
        simpa only [hexp_eq, hexp_ret] using h1
      rw [htup_eq]
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht_map
      · dsimp only; omega
      · obtain ⟨⟨p, j⟩, hpj, rfl⟩ := List.mem_map.mp ht_map
        obtain ⟨ch, hch_lt, hch_par, _, _, _⟩ := (habove p j).mp hpj
        have hp_lt := hLCT.wf.parent_lt ch hch_lt p hch_par
        rw [streeLCSTCfg_N] at hp_lt; dsimp only; omega
    | split x y u lf =>
      rw [hev_eq] at hev; dsimp only at hev
      obtain ⟨_, hu_eq, hsz', hx_lt, _, _, _, _, _, _, _, _, _⟩ := hev
      have hexp := LCTState.expose_spec hLCT (v := x) (by rw [streeLCSTCfg_N]; exact hx_lt)
      generalize hexp_eq : LCTState.expose state.lct x = expRes at hexp
      rcases hexp_ret : expRes.ret with ⟨lct1, j_x, above, det⟩
      simp only [hexp_ret] at hexp
      have habove := hexp.2.2.2.2.2.2.2.1
      have hstep_ret : (OnlineSTree.step state.st c).ret = (st', .split x y u lf) := by
        rw [OnlineSTree.step_ret, haux_eq, hst'_eq, hev_eq]
      cases hdl : state.lct.dashedLabel.getD y none with
      | some j_y =>
        have hlcst_step :=
          LCSTState.step_of_split_some (by omega : state.st.text.size ≠ 0) hstep_ret hdl
        have htup_eq : (LCSTState.step state c).ret.2 =
            ⟨u, (OnlineSTree.getNode st'.nodes u).len, j_y⟩ ::
            ⟨x, (OnlineSTree.getNode st'.nodes x).len, j_x⟩ ::
              above.map (fun pj => ⟨pj.1, (OnlineSTree.getNode st'.nodes pj.1).len, pj.2⟩) := by
          have h1 := congrArg Prod.snd hlcst_step.1
          simpa only [hexp_eq, hexp_ret] using h1
        rw [htup_eq]
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht1
        · dsimp only; omega
        · rcases List.mem_cons.mp ht1 with rfl | ht_map
          · dsimp only; omega
          · obtain ⟨⟨p, j⟩, hpj, rfl⟩ := List.mem_map.mp ht_map
            obtain ⟨ch, hch_lt, hch_par, _, _, _⟩ := (habove p j).mp hpj
            have hp_lt := hLCT.wf.parent_lt ch hch_lt p hch_par
            rw [streeLCSTCfg_N] at hp_lt; dsimp only; omega
      | none =>
        have hlcst_step :=
          LCSTState.step_of_split_none (by omega : state.st.text.size ≠ 0) hstep_ret hdl
        have htup_eq : (LCSTState.step state c).ret.2 =
            ⟨u, (OnlineSTree.getNode st'.nodes u).len, j_x⟩ ::
              above.map (fun pj => ⟨pj.1, (OnlineSTree.getNode st'.nodes pj.1).len, pj.2⟩) := by
          have h1 := congrArg Prod.snd hlcst_step.1
          simpa only [hexp_eq, hexp_ret] using h1
        rw [htup_eq]
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht_map
        · dsimp only; omega
        · obtain ⟨⟨p, j⟩, hpj, rfl⟩ := List.mem_map.mp ht_map
          obtain ⟨ch, hch_lt, hch_par, _, _, _⟩ := (habove p j).mp hpj
          have hp_lt := hLCT.wf.parent_lt ch hch_lt p hch_par
          rw [streeLCSTCfg_N] at hp_lt; dsimp only; omega

/-- Record `(startPos, endPos, borderLen)` representing an MCS or MCSuf `T[p..q]` with border
length `m` (`main.tex:457`). -/
@[ext] structure MCSRecord where
  /-- Starting position `p`. -/
  startPos : ℕ
  /-- Ending position `q`. -/
  endPos : ℕ
  /-- Border length `m = maxBorderLen (slice T p q)`. -/
  borderLen : ℕ
  deriving DecidableEq, Repr

/-- Convert `D_i` tuples `(u, |str(u)|, j_u)` into MCSuf records `(j_u - |str(u)|, i, |str(u)|)`
for a non-sentinel text index `i` (where the internal LCST text has leading sentinel `⊥`, so
`startPos = (j_u + 1 - depth) - 1 = j_u - depth`), charging 1 unit per tuple. -/
@[expose] def mapDiToMCSufs (i : ℕ) : List (DiTuple ℕ) → TimeM ℕ (List MCSRecord)
  | [] => pure []
  | t :: ts => do
    TimeM.tick 1
    let rest ← mapDiToMCSufs i ts
    pure (⟨t.prevLastPos - t.depth, i, t.depth⟩ :: rest)

private theorem mapDiToMCSufs_ret (i : ℕ) (ts : List (DiTuple ℕ)) :
    (mapDiToMCSufs i ts).ret =
      ts.map (fun t => ⟨t.prevLastPos - t.depth, i, t.depth⟩) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [mapDiToMCSufs, TimeM.ret_bind, ih]

private theorem mapDiToMCSufs_time (i : ℕ) (ts : List (DiTuple ℕ)) :
    (mapDiToMCSufs i ts).time = ts.length := by
  induction ts with
  | nil => simp [mapDiToMCSufs, TimeM.time_pure]
  | cons t ts ih =>
    simp only [mapDiToMCSufs, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih,
      List.length_cons]
    omega

/-- Prepend fresh leading sentinel `⊥ : WithBot α` to an arbitrary string `T : List α`. -/
@[expose] def withSentinel (T : List α) : List (WithBot α) :=
  ⊥ :: T.map WithBot.some

omit [LinearOrder α] in
theorem withSentinel_eq_cons_map (T : List α) :
    withSentinel T = ⊥ :: T.map WithBot.some := rfl

omit [LinearOrder α] in
@[simp] theorem withSentinel_nil :
    withSentinel ([] : List α) = [⊥] := rfl

omit [LinearOrder α] in
@[simp] theorem withSentinel_length (T : List α) :
    (withSentinel T).length = T.length + 1 := by
  simp [withSentinel]

omit [LinearOrder α] in
theorem withSentinel_append (T S : List α) :
    withSentinel (T ++ S) = withSentinel T ++ S.map WithBot.some := by
  simp [withSentinel]

omit [LinearOrder α] in
theorem mem_withSentinel_iff (T : List α) (x : WithBot α) :
    x ∈ withSentinel T ↔ x = ⊥ ∨ ∃ a ∈ T, WithBot.some a = x := by
  simp [withSentinel]

omit [LinearOrder α] in
theorem slice_withSentinel_succ (T : List α) (l r : ℕ) :
    slice (withSentinel T) (l + 1) (r + 1) = (slice T l r).map WithBot.some :=
  slice_cons_fresh_succ ⊥ T l r

omit [LinearOrder α] in
theorem lastPos_withSentinel_map [DecidableEq α] {T w : List α} (hw : w ≠ []) :
    lastPos (withSentinel T) (w.map WithBot.some) = (lastPos T w).map (· + 1) :=
  lastPos_cons_fresh_map WithBot.coe_injective (fun _ => WithBot.coe_ne_bot) T hw

omit [LinearOrder α] in
private theorem hasLeadingSentinel_withSentinel (T : List α) :
    HasLeadingSentinel (withSentinel T) :=
  hasLeadingSentinel_cons_fresh (fun _ => WithBot.coe_ne_bot) T

omit [LinearOrder α] in
private theorem withSentinel_append_singleton (T : List α) (c : α) :
    withSentinel (T ++ [c]) = withSentinel T ++ [WithBot.some c] := by
  simp [withSentinel]

/-- Executable online MCSuf engine for arbitrary strings `T : List α` (`lem:online_mcsuf_time`,
`main.tex:439-450`), maintaining `LCST(⊥ :: T)`. -/
structure OnlineMCSufState (α : Type*) where
  /-- Underlying `LCST` state on `withSentinel T = ⊥ :: T.map some`. -/
  lcst : LCSTState (WithBot α)

namespace OnlineMCSufState

/-- Initial empty-text state holding `LCST([⊥])` (one sentinel character). -/
@[expose] def init : OnlineMCSufState α :=
  { lcst := (LCSTState.step (LCSTState.empty : LCSTState (WithBot α)) ⊥).ret.1 }

/-- Working space of `OnlineMCSufState`. -/
@[expose] def spaceSize (s : OnlineMCSufState α) : ℕ :=
  s.lcst.spaceSize

/-- Append character `c` to `T` and return the updated engine together with all MCSuf records
of `T ++ [c]` in `TimeM ℕ`. -/
@[expose] def step (s : OnlineMCSufState α) (c : α) :
    TimeM ℕ (OnlineMCSufState α × List MCSRecord) := do
  let i := s.lcst.st.text.size - 1
  let (lcst', di) ← LCSTState.step s.lcst (WithBot.some c)
  let recRes := mapDiToMCSufs i di
  TimeM.tick recRes.time
  pure ({ lcst := lcst' }, recRes.ret)

/-- Stream characters of `S` online from state `s`, returning the final state and the list of
MCSuf lists reported after each append. -/
@[expose] def runFrom (s : OnlineMCSufState α) :
    List α → TimeM ℕ (OnlineMCSufState α × List (List MCSRecord))
  | [] => pure (s, [])
  | c :: cs => do
    let (s', recs) ← step s c
    let (sFin, rest) ← runFrom s' cs
    pure (sFin, recs :: rest)

/-- Run the online MCSuf algorithm over all characters of `T` from empty text. -/
@[expose] def runOnline (T : List α) :
    TimeM ℕ (OnlineMCSufState α × List (List MCSRecord)) :=
  runFrom init T

/-- Invariant asserting `s.lcst` represents `LCST(⊥ :: T)`. -/
def Inv (s : OnlineMCSufState α) (T : List α) : Prop :=
  LCSTInv s.lcst (withSentinel T)

theorem inv_init : Inv (init : OnlineMCSufState α) [] := by
  have h0 := (lcstInv_empty (α := WithBot α)).1
  have h1 := lcst_step_spec_base h0 (⊥ : WithBot α)
  simpa [Inv, init, withSentinel] using h1.1

theorem Inv.spaceSize_le {s : OnlineMCSufState α} {T : List α} (h : Inv s T) :
    s.spaceSize ≤ 14 * T.length + 17 := by
  have h1 := LCSTInv.spaceSize_le h
  simp only [withSentinel, List.length_cons, List.length_map] at h1
  unfold spaceSize; omega

/-- Potential bound at the initial state `OnlineMCSufState.init`. -/
private theorem init_potential_le {B : ℕ} (hB : 1 ≤ B) :
    let L := 4 * Nat.log 2 (B + 2) + 5
    ((OnlineSTree.weinerPotential (init : OnlineMCSufState α).lcst.st * L : ℕ) : ℝ) +
      lcstPotential (init : OnlineMCSufState α).lcst (withSentinel ([] : List α)) +
      2 * (heavyDashedCount (lcstCfg (init : OnlineMCSufState α).lcst.st
        (withSentinel ([] : List α))) : ℝ) ≤
      (40 * Nat.log 2 (B + 2) + 72 : ℝ) := by
  obtain ⟨hInv0, hpot0, hhl0⟩ := lcstInv_empty (α := WithBot α)
  have hbase := lcst_step_spec_base hInv0 (⊥ : WithBot α)
  have hst_eq : (init : OnlineMCSufState α).lcst.st =
      (OnlineSTree.step (LCSTState.empty : LCSTState (WithBot α)).st ⊥).ret.1 :=
    LCSTState.step_ret_st _ _
  have hmaxB : OnlineSTree.maxOutDeg (LCSTState.empty : LCSTState (WithBot α)).st.nodes ≤ B := by
    have h1 := hInv0.st_inv.maxOutDeg_le_card_toFinset
    simp at h1; omega
  have hw := OnlineSTree.weiner_online_step_amortized hInv0.st_inv (⊥ : WithBot α) hmaxB
  have hw_le : (OnlineSTree.weinerPotential (init : OnlineMCSufState α).lcst.st *
      (4 * Nat.log 2 (B + 2) + 5) : ℕ) ≤ 40 * Nat.log 2 (B + 2) + 70 := by
    rw [hst_eq]
    have hwp0 : OnlineSTree.weinerPotential (LCSTState.empty : LCSTState (WithBot α)).st = 0 :=
      OnlineSTree.weinerPotential_empty
    have h2 := hw.2
    rw [hwp0, Nat.zero_mul, Nat.zero_add] at h2
    omega
  have hw_r : ((OnlineSTree.weinerPotential (init : OnlineMCSufState α).lcst.st *
      (4 * Nat.log 2 (B + 2) + 5) : ℕ) : ℝ) ≤ (40 * Nat.log 2 (B + 2) + 70 : ℝ) := by
    exact_mod_cast hw_le
  have hhl_init : heavyDashedCount (lcstCfg (init : OnlineMCSufState α).lcst.st
      (withSentinel ([] : List α))) = 0 := by
    have h1 : (heavyDashedCount (lcstCfg (init : OnlineMCSufState α).lcst.st [⊥]) : ℝ) ≤
        (heavyDashedCount (lcstCfg (LCSTState.empty : LCSTState (WithBot α)).st []) : ℝ) :=
      hbase.2.2.2.1
    rw [hhl0, Nat.cast_zero] at h1
    have h2 : heavyDashedCount (lcstCfg (init : OnlineMCSufState α).lcst.st [⊥]) ≤ 0 := by
      exact_mod_cast h1
    simpa [withSentinel] using Nat.eq_zero_of_le_zero h2
  have hpot_init : lcstPotential (init : OnlineMCSufState α).lcst (withSentinel ([] : List α)) ≤ 2
      := by
    have h1 := hbase.2.2.2.2
    rw [hpot0, sub_zero] at h1
    simpa [init, withSentinel] using h1
  rw [hhl_init]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  linarith

/-- Exact single-step specification of `OnlineMCSufState.step`. -/
theorem step_spec {s : OnlineMCSufState α} {T : List α} (h : Inv s T) (c : α)
    {B : ℕ} (hB : T.length + 2 ≤ B) :
    let res := step s c
    let s' := res.ret.1
    let recs := res.ret.2
    let L := 4 * Nat.log 2 (B + 2) + 5
    Inv s' (T ++ [c]) ∧
    s'.spaceSize ≤ 14 * (T.length + 1) + 17 ∧
    recs.Nodup ∧
    (∀ r ∈ recs,
      r.endPos = T.length ∧
      IsMCSuf (T ++ [c]) r.startPos ∧
      r.borderLen = maxBorderLen (slice (T ++ [c]) r.startPos T.length)) ∧
    (∀ l, IsMCSuf (T ++ [c]) l →
      ⟨l, T.length, maxBorderLen (slice (T ++ [c]) l T.length)⟩ ∈ recs) ∧
    (recs.length : ℝ) +
      ((heavyDashedCount (lcstCfg s'.lcst.st (withSentinel (T ++ [c]))) : ℝ) -
        (heavyDashedCount (lcstCfg s.lcst.st (withSentinel T)) : ℝ)) ≤
      (2 * Nat.log 2 (B + 2) + 8 : ℝ) ∧
    (res.time : ℝ) +
      ((OnlineSTree.weinerPotential s'.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s'.lcst (withSentinel (T ++ [c])) +
      (heavyDashedCount (lcstCfg s'.lcst.st (withSentinel (T ++ [c]))) : ℝ) ≤
      ((OnlineSTree.weinerPotential s.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s.lcst (withSentinel T) +
      (heavyDashedCount (lcstCfg s.lcst.st (withSentinel T)) : ℝ) +
      (80 * Nat.log 2 (B + 2) + 182 : ℝ) := by
  have hS' : HasLeadingSentinel (withSentinel T ++ [WithBot.some c]) := by
    rw [← withSentinel_append_singleton]; exact hasLeadingSentinel_withSentinel (T ++ [c])
  have hlen_ws : (withSentinel T).length = T.length + 1 := by simp [withSentinel]
  have htxt : s.lcst.st.text.size = T.length + 1 := by
    rw [← hlen_ws, ← h.st_inv.text_eq]; rfl
  have hstep := LCSTState.step_spec h (WithBot.some c) hS' (B := B) (by omega)
  have hlt_nodes := lcst_step_tuples_node_lt h (WithBot.some c)
  obtain ⟨hInv', _, hDi_pair, hDi_cnt, htime_lcst⟩ := hstep
  obtain ⟨hrep, hnd_di⟩ := hDi_pair (by omega)
  set lcstRes := LCSTState.step s.lcst (WithBot.some c)
  set lcst' := lcstRes.ret.1
  set di := lcstRes.ret.2
  have hret_eq : (step s c).ret =
      ({ lcst := lcst' }, di.map (fun t => ⟨t.prevLastPos - t.depth, T.length, t.depth⟩)) := by
    unfold step
    simp only [htxt, Nat.add_sub_cancel, TimeM.ret_bind, TimeM.ret_pure, mapDiToMCSufs_ret]
    rfl
  have htime_eq : (step s c).time = lcstRes.time + di.length := by
    unfold step
    simp only [htxt, Nat.add_sub_cancel, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      mapDiToMCSufs_time, lcstRes, di]
    omega
  have hInv_s' : Inv { lcst := lcst' } (T ++ [c]) := by
    unfold Inv; rw [withSentinel_append_singleton]; exact hInv'
  have hlen_Tc : (withSentinel (T ++ [c])).length = T.length + 2 := by simp [withSentinel]
  have hpre_eq : prefixOf (withSentinel (T ++ [c])) (T.length + 1) = withSentinel (T ++ [c]) := by
    simp only [prefixOf]; exact List.take_of_length_le (by omega)
  have hCor3 := cor_Di_MCSuf_borders_new (hasLeadingSentinel_withSentinel (T ++ [c]))
    (i := T.length + 1) (by omega) (by omega)
  have hrep' : RepresentsDi (withSentinel (T ++ [c])) (T.length + 1)
      (OnlineSTree.nodeStr lcst'.st) di := by
    simpa [withSentinel_append_singleton, hlen_ws] using hrep
  have hsound : ∀ t ∈ di,
      IsMCSuf (T ++ [c]) (t.prevLastPos - t.depth) ∧
      t.depth = maxBorderLen (slice (T ++ [c]) (t.prevLastPos - t.depth) T.length) ∧
      border (slice (withSentinel (T ++ [c])) (t.prevLastPos - t.depth + 1) (T.length + 1)) =
        (OnlineSTree.nodeStr lcst'.st t.node).reverse := by
    intro t ht
    obtain ⟨v, hDi_tv, hdepth_eq, hlp_eq⟩ := hrep'.1 t ht
    obtain ⟨j, hlp_j, hle_j, hmcsuf_ws, hbd_ws⟩ := hCor3.1 _ v hDi_tv
    have hjeq : t.prevLastPos = j := Option.some.inj (hlp_eq.symm.trans hlp_j)
    rw [hpre_eq] at hmcsuf_ws hbd_ws
    have hne0 : j + 1 - (OnlineSTree.nodeStr lcst'.st t.node).length ≠ 0 := fun h0 =>
      not_isMCSuf_cons_fresh_zero (fun _ => WithBot.coe_ne_bot) (T := T ++ [c]) (by simp)
        (h0 ▸ hmcsuf_ws)
    have hidx : j + 1 - (OnlineSTree.nodeStr lcst'.st t.node).length =
        (t.prevLastPos - t.depth) + 1 := by omega
    rw [hidx] at hmcsuf_ws hbd_ws
    have hmcsuf_T : IsMCSuf (T ++ [c]) (t.prevLastPos - t.depth) :=
      (isMCSuf_cons_fresh_succ_iff WithBot.coe_injective (fun _ => WithBot.coe_ne_bot)
        (by simp) _).mp hmcsuf_ws
    have hmb_eq : t.depth =
        maxBorderLen (slice (T ++ [c]) (t.prevLastPos - t.depth) T.length) := by
      have h1 := congrArg List.length hbd_ws
      have hslice_eq :
          slice (withSentinel (T ++ [c])) (t.prevLastPos - t.depth + 1) (T.length + 1) =
            (slice (T ++ [c]) (t.prevLastPos - t.depth) T.length).map WithBot.some :=
        slice_cons_fresh_succ ⊥ (T ++ [c]) (t.prevLastPos - t.depth) T.length
      have hle_T : t.prevLastPos - t.depth ≤ T.length := by
        have := hmcsuf_T.le; simp at this; omega
      have hpos_s : 0 < (slice (T ++ [c]) (t.prevLastPos - t.depth) T.length).length := by
        rw [length_slice hle_T (by simp)]; omega
      rw [hslice_eq, border_map WithBot.coe_injective, List.length_map,
        length_border hpos_s, List.length_reverse] at h1
      omega
    exact ⟨hmcsuf_T, hmb_eq, hbd_ws⟩
  have hnodup : (di.map (fun t =>
      (⟨t.prevLastPos - t.depth, T.length, t.depth⟩ : MCSRecord))).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.Nodup.of_map DiTuple.node hnd_di)]
    intro t₁ ht₁ t₂ ht₂ heq
    have hstart : t₁.prevLastPos - t₁.depth = t₂.prevLastPos - t₂.depth :=
      congrArg MCSRecord.startPos heq
    have hbd1 := (hsound t₁ ht₁).2.2
    have hbd2 := (hsound t₂ ht₂).2.2
    rw [hstart] at hbd1
    have hstr_eq : OnlineSTree.nodeStr lcst'.st t₁.node = OnlineSTree.nodeStr lcst'.st t₂.node :=
      List.reverse_injective (hbd1.symm.trans hbd2)
    have hnode_eq : t₁.node = t₂.node :=
      hInv'.st_inv.nodeStr_inj (hlt_nodes t₁ ht₁) (hlt_nodes t₂ ht₂) hstr_eq
    have hd_eq : t₁.depth = t₂.depth := congrArg MCSRecord.borderLen heq
    obtain ⟨_, _, _, hlp1⟩ := hrep'.1 t₁ ht₁
    obtain ⟨_, _, _, hlp2⟩ := hrep'.1 t₂ ht₂
    rw [hnode_eq] at hlp1
    have hpl_eq : t₁.prevLastPos = t₂.prevLastPos := Option.some.inj (hlp1.symm.trans hlp2)
    exact DiTuple.ext hnode_eq hd_eq hpl_eq
  have hcomp : ∀ l, IsMCSuf (T ++ [c]) l →
      (⟨l, T.length, maxBorderLen (slice (T ++ [c]) l T.length)⟩ : MCSRecord) ∈
        di.map (fun t => ⟨t.prevLastPos - t.depth, T.length, t.depth⟩) := by
    intro l hmcsuf
    have hmcsuf_ws : IsMCSuf (prefixOf (withSentinel (T ++ [c])) (T.length + 1)) (l + 1) := by
      rw [hpre_eq]
      exact (isMCSuf_cons_fresh_succ_iff WithBot.coe_injective (fun _ => WithBot.coe_ne_bot)
        (by simp) l).mpr hmcsuf
    obtain ⟨⟨u, v⟩, ⟨hDi_uv, j, hlp_j, hle_j, hl_eq⟩, _⟩ := hCor3.2 (l + 1) hmcsuf_ws
    dsimp only at hDi_uv hlp_j hle_j hl_eq
    obtain ⟨t, ht_mem, ht_str⟩ := hrep'.2 u v hDi_uv
    obtain ⟨_, _, ht_depth, ht_lp⟩ := hrep'.1 t ht_mem
    have hjeq : t.prevLastPos = j := by
      rw [ht_str] at ht_lp
      exact Option.some.inj (ht_lp.symm.trans hlp_j)
    have ht_start : t.prevLastPos - t.depth = l := by
      rw [hjeq, ht_depth, ht_str]; omega
    have ht_mb : t.depth = maxBorderLen (slice (T ++ [c]) l T.length) := by
      rw [← ht_start]; exact (hsound t ht_mem).2.1
    exact List.mem_map.mpr ⟨t, ht_mem, by ext <;> simp [← ht_mb, ht_start]⟩
  dsimp only
  rw [hret_eq, htime_eq]
  refine ⟨hInv_s', by simpa using hInv_s'.spaceSize_le, hnodup, ?_, hcomp, ?_, ?_⟩
  · intro r hr
    obtain ⟨t, ht_mem, rfl⟩ := List.mem_map.mp hr
    exact ⟨rfl, (hsound t ht_mem).1, (hsound t ht_mem).2.1⟩
  · rw [List.length_map, withSentinel_append_singleton]
    exact hDi_cnt
  · rw [withSentinel_append_singleton, Nat.cast_add]
    linarith [htime_lcst, hDi_cnt]

/-- Telescoping specification of `OnlineMCSufState.runFrom` over suffix `S` appended to `T`. -/
theorem runFrom_spec {s : OnlineMCSufState α} {T S : List α} (h : Inv s T)
    {B : ℕ} (hB : (T ++ S).length + 1 ≤ B) :
    let res := runFrom s S
    let s' := res.ret.1
    let reports := res.ret.2
    let L := 4 * Nat.log 2 (B + 2) + 5
    Inv s' (T ++ S) ∧
    s'.spaceSize ≤ 14 * (T ++ S).length + 17 ∧
    reports.length = S.length ∧
    (∀ (k : ℕ) (hk : k < reports.length),
      let pref := T ++ S.take (k + 1)
      let recs := reports[k]
      recs.Nodup ∧
      (∀ r ∈ recs,
        r.endPos = T.length + k ∧
        IsMCSuf pref r.startPos ∧
        r.borderLen = maxBorderLen (slice pref r.startPos (T.length + k))) ∧
      (∀ l, IsMCSuf pref l →
        ⟨l, T.length + k, maxBorderLen (slice pref l (T.length + k))⟩ ∈ recs)) ∧
    (res.time : ℝ) +
      ((OnlineSTree.weinerPotential s'.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s'.lcst (withSentinel (T ++ S)) +
      (heavyDashedCount (lcstCfg s'.lcst.st (withSentinel (T ++ S))) : ℝ) ≤
      ((OnlineSTree.weinerPotential s.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s.lcst (withSentinel T) +
      (heavyDashedCount (lcstCfg s.lcst.st (withSentinel T)) : ℝ) +
      (S.length : ℝ) * (80 * Nat.log 2 (B + 2) + 182 : ℝ) := by
  induction S generalizing s T with
  | nil =>
    simp [runFrom, h, h.spaceSize_le]
  | cons c cs ih =>
    have hB_step : T.length + 2 ≤ B := by simp at hB; omega
    have hstep := step_spec h c hB_step
    have hB_rest : ((T ++ [c]) ++ cs).length + 1 ≤ B := by simpa [List.append_assoc] using hB
    have hrec := ih hstep.1 hB_rest
    simp only [runFrom, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure]
    refine ⟨by simpa [List.append_assoc] using hrec.1,
      by simpa [List.append_assoc] using hrec.2.1,
      by simp [hrec.2.2.1], ?_, ?_⟩
    · intro k hk
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, List.take_succ_cons, List.take_zero, Nat.add_zero]
        exact ⟨hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1⟩
      | succ m =>
        have hm : m < (runFrom (step s c).ret.1 cs).ret.2.length := by
          simp at hk; omega
        have hkm := hrec.2.2.2.1 m hm
        have hpref_eq : (T ++ [c]) ++ cs.take (m + 1) = T ++ (c :: cs).take (m + 1 + 1) := by
          simp [List.append_assoc]
        have hidx_eq : (T ++ [c]).length + m = T.length + (m + 1) := by simp; omega
        rw [hpref_eq, hidx_eq] at hkm
        simpa using hkm
    · have hrec_t := hrec.2.2.2.2
      have hstep_t := hstep.2.2.2.2.2.2
      simp only [List.append_assoc, List.singleton_append, List.length_cons, Nat.cast_add,
        Nat.cast_one, add_zero] at hrec_t ⊢
      linarith

end OnlineMCSufState

/-- **Lemma 5 (`lem:online_mcsuf_time`, `main.tex:439-450`)**:
For any string `T : List α` of length `n` given online by character appends,
`OnlineMCSufState.runOnline T` reports, after every append `0 ≤ k < n`, the exact duplicate-free
list of all MCSuf records `(p, k, m)` of `T[0..k]` in total `O(n log n)` time
(`time ≤ n * (120 * Nat.log 2 (n + 3) + 254)`) and `O(n)` working space
(`spaceSize ≤ 14 * n + 17`). -/
theorem online_mcsuf_time (T : List α) :
    let res := OnlineMCSufState.runOnline T
    let sFin := res.ret.1
    let reports := res.ret.2
    OnlineMCSufState.Inv sFin T ∧
    sFin.spaceSize ≤ 14 * T.length + 17 ∧
    res.time ≤ T.length * (120 * Nat.log 2 (T.length + 3) + 254) ∧
    reports.length = T.length ∧
    (∀ (k : ℕ) (hk : k < reports.length),
      let recs := reports[k]
      recs.Nodup ∧
      (∀ r ∈ recs,
        r.endPos = k ∧
        IsMCSuf (prefixOf T k) r.startPos ∧
        r.borderLen = maxBorderLen (slice (prefixOf T k) r.startPos k)) ∧
      (∀ l, IsMCSuf (prefixOf T k) l →
        ⟨l, k, maxBorderLen (slice (prefixOf T k) l k)⟩ ∈ recs)) := by
  by_cases hT : T = []
  · subst hT
    refine ⟨OnlineMCSufState.inv_init, ?_, ?_, rfl, fun k hk => by simp [OnlineMCSufState.runOnline,
      OnlineMCSufState.runFrom] at hk⟩
    · simpa [OnlineMCSufState.runOnline, OnlineMCSufState.runFrom] using
        OnlineMCSufState.inv_init (α := α).spaceSize_le
    · simp [OnlineMCSufState.runOnline, OnlineMCSufState.runFrom]
  · have hTpos : 0 < T.length := List.length_pos_of_ne_nil hT
    have hrun := OnlineMCSufState.runFrom_spec (OnlineMCSufState.inv_init (α := α)) (S := T)
      (B := T.length + 1) (by simp)
    simp only [List.nil_append, List.length_nil, zero_add] at hrun
    have hinit_pot := OnlineMCSufState.init_potential_le (α := α) (B := T.length + 1) (by omega)
    have htime_nat : (OnlineMCSufState.runOnline T).time ≤
        T.length * (120 * Nat.log 2 (T.length + 3) + 254) := by
      have hr := hrun.2.2.2.2
      have hnn1 : (0 : ℝ) ≤
          ((OnlineSTree.weinerPotential (OnlineMCSufState.runOnline T).ret.1.lcst.st *
            (4 * Nat.log 2 (T.length + 1 + 2) + 5) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hnn2 : 0 ≤ lcstPotential (OnlineMCSufState.runOnline T).ret.1.lcst (withSentinel T) :=
        lcstPotential_nonneg _ _
      have hnn3 : (0 : ℝ) ≤
          (heavyDashedCount (lcstCfg (OnlineMCSufState.runOnline T).ret.1.lcst.st
            (withSentinel T)) : ℝ) := Nat.cast_nonneg _
      have hnn0 : (0 : ℝ) ≤
          (heavyDashedCount (lcstCfg (OnlineMCSufState.init : OnlineMCSufState α).lcst.st
            (withSentinel ([] : List α))) : ℝ) := Nat.cast_nonneg _
      have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 (T.length + 3) : ℝ) := Nat.cast_nonneg _
      have hT1 : (1 : ℝ) ≤ (T.length : ℝ) := by exact_mod_cast hTpos
      have hmul_le : (40 * (Nat.log 2 (T.length + 3) : ℝ) + 72) ≤
          (T.length : ℝ) * (40 * (Nat.log 2 (T.length + 3) : ℝ) + 72) := by nlinarith
      have hle_r : ((OnlineMCSufState.runOnline T).time : ℝ) ≤
          ((T.length * (120 * Nat.log 2 (T.length + 3) + 254) : ℕ) : ℝ) := by
        unfold OnlineMCSufState.runOnline at hnn1 hnn2 hnn3 ⊢
        have hadd : T.length + 1 + 2 = T.length + 3 := by omega
        rw [hadd] at hr hnn1 hinit_pot
        push_cast
        linarith
      exact_mod_cast hle_r
    refine ⟨hrun.1, hrun.2.1, htime_nat, hrun.2.2.1, fun k hk => ?_⟩
    exact hrun.2.2.2.1 k hk

/-- Filter active MCSuf records ending at `T.length - 1` upon appending `c`: keep record
`(p, i - 1, m)` into `settled` iff `T[p + m] ≠ c` (`main.tex:468-472`), charging 1 tick per
checked record. -/
@[expose] def filterActiveMCS (text : Array α) (c : α) (acc : Array MCSRecord) :
    List MCSRecord → TimeM ℕ (Array MCSRecord)
  | [] => pure acc
  | r :: rs => do
    TimeM.tick 1
    let acc' :=
      if text[r.startPos + r.borderLen]? != some c then acc.push r else acc
    filterActiveMCS text c acc' rs

private theorem filterActiveMCS_ret (text : Array α) (c : α) (acc : Array MCSRecord)
    (rs : List MCSRecord) :
    (filterActiveMCS text c acc rs).ret.toList =
      acc.toList ++ rs.filter (fun r => text[r.startPos + r.borderLen]? != some c) := by
  induction rs generalizing acc with
  | nil => simp [filterActiveMCS]
  | cons r rs ih =>
    simp only [filterActiveMCS, TimeM.ret_bind, ih]
    by_cases h : (text[r.startPos + r.borderLen]? != some c) = true
    · simp [h, List.append_assoc]
    · simp [h]

private theorem filterActiveMCS_time (text : Array α) (c : α) (acc : Array MCSRecord)
    (rs : List MCSRecord) :
    (filterActiveMCS text c acc rs).time = rs.length := by
  induction rs generalizing acc with
  | nil => simp [filterActiveMCS, TimeM.time_pure]
  | cons r rs ih =>
    simp only [filterActiveMCS, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

/-- Executable online MCS data structure (`thm:online_mcsset_time`, `main.tex:455-482`),
maintaining the array `MCS = settled ++ active` of all maximal closed substrings `(p, q, m)`
in non-decreasing order of `q`. -/
structure OnlineMCSState (α : Type*) where
  /-- Underlying online MCSuf engine. -/
  mcsuf : OnlineMCSufState α
  /-- Appended characters of `T` so far (`text.toList = T`). -/
  text : Array α
  /-- Settled MCS records with `endPos + 1 < text.size` in non-decreasing `endPos` order. -/
  settled : Array MCSRecord
  /-- Active MCSuf records with `endPos + 1 = text.size`. -/
  active : List MCSRecord

namespace OnlineMCSState

/-- Initial empty-text state with empty `MCS` array. -/
@[expose] def init : OnlineMCSState α :=
  { mcsuf := OnlineMCSufState.init
    text := #[]
    settled := #[]
    active := [] }

/-- The ordered list of all currently maintained MCS records `(p, q, m)` (`main.tex:456-458`). -/
@[expose] def records (s : OnlineMCSState α) : List MCSRecord :=
  s.settled.toList ++ s.active

/-- Total working space of `OnlineMCSState`: LCST engine + text buffer + `MCS` array. -/
@[expose] def spaceSize (s : OnlineMCSState α) : ℕ :=
  s.mcsuf.spaceSize + s.text.size + s.settled.size + s.active.length

/-- Single online append step maintaining the `MCS` array (`main.tex:463-475`). -/
@[expose] def step (s : OnlineMCSState α) (c : α) : TimeM ℕ (OnlineMCSState α) := do
  let filtRes := filterActiveMCS s.text c s.settled s.active
  TimeM.tick filtRes.time
  let (mcsuf', active') ← OnlineMCSufState.step s.mcsuf c
  pure { mcsuf := mcsuf', text := s.text.push c, settled := filtRes.ret, active := active' }

/-- Stream characters of `S` online from state `s`. -/
@[expose] def buildFrom (s : OnlineMCSState α) : List α → TimeM ℕ (OnlineMCSState α)
  | [] => pure s
  | c :: cs => do
    let s' ← step s c
    buildFrom s' cs

/-- Build the online `MCS` array from empty text over input string `T`. -/
@[expose] def buildOnline (T : List α) : TimeM ℕ (OnlineMCSState α) :=
  buildFrom init T

/-- Structural and semantic invariant of `OnlineMCSState` for text `T`. -/
structure Inv (s : OnlineMCSState α) (T : List α) : Prop where
  mcsuf_inv : OnlineMCSufState.Inv s.mcsuf T
  text_eq : s.text.toList = T
  settled_nodup : s.settled.toList.Nodup
  active_nodup : s.active.Nodup
  settled_sound : ∀ r ∈ s.settled.toList,
    r.endPos + 1 < T.length ∧
    IsMCS T r.startPos r.endPos ∧
    r.borderLen = maxBorderLen (slice T r.startPos r.endPos)
  active_sound : ∀ r ∈ s.active,
    r.endPos + 1 = T.length ∧
    IsMCSuf T r.startPos ∧
    r.borderLen = maxBorderLen (slice T r.startPos r.endPos)
  complete : ∀ l r, IsMCS T l r →
    ⟨l, r, maxBorderLen (slice T l r)⟩ ∈ s.records
  sorted : (s.records.map MCSRecord.endPos).Pairwise (· ≤ ·)

theorem Inv.spaceSize_le {s : OnlineMCSState α} {T : List α} (h : Inv s T) :
    s.spaceSize ≤ 15 * T.length + 17 + s.records.length := by
  have h1 := h.mcsuf_inv.spaceSize_le
  have htxt : s.text.size = T.length := by rw [← h.text_eq]; rfl
  have hrec : s.records.length = s.settled.size + s.active.length := by
    simp [records]
  unfold spaceSize; omega

theorem Inv.records_nodup {s : OnlineMCSState α} {T : List α} (h : Inv s T) :
    s.records.Nodup := by
  unfold records
  rw [List.nodup_append]
  refine ⟨h.settled_nodup, h.active_nodup, fun r₁ hr1 r₂ hr2 heq => ?_⟩
  subst heq
  have h1 := (h.settled_sound r₁ hr1).1
  have h2 := (h.active_sound r₁ hr2).1
  omega

theorem Inv.mem_records_iff {s : OnlineMCSState α} {T : List α} (h : Inv s T) (r : MCSRecord) :
    r ∈ s.records ↔
      IsMCS T r.startPos r.endPos ∧ r.borderLen = maxBorderLen (slice T r.startPos r.endPos) := by
  constructor
  · intro hr
    rcases List.mem_append.mp hr with hs | ha
    · exact ⟨(h.settled_sound r hs).2.1, (h.settled_sound r hs).2.2⟩
    · obtain ⟨hend, hmcsuf, hmb⟩ := h.active_sound r ha
      have heq : r.endPos = T.length - 1 := by omega
      exact ⟨heq ▸ hmcsuf.isMCS, hmb⟩
  · rintro ⟨hmcs, hmb⟩
    have hmem := h.complete r.startPos r.endPos hmcs
    have hr_eq : (⟨r.startPos, r.endPos, maxBorderLen (slice T r.startPos r.endPos)⟩ : MCSRecord) =
        r := by
      ext <;> simp [hmb]
    rwa [hr_eq] at hmem

theorem inv_init : Inv (init : OnlineMCSState α) [] where
  mcsuf_inv := OnlineMCSufState.inv_init
  text_eq := rfl
  settled_nodup := by simp [init]
  active_nodup := by simp [init]
  settled_sound := fun r hr => by simp [init] at hr
  active_sound := fun r hr => by simp [init] at hr
  complete := fun l r hmcs => by have := hmcs.lt; simp at this
  sorted := by simp [init, records]

/-- Exact single-step preservation and amortized `O(log B)` time bound of `OnlineMCSState.step`. -/
theorem step_spec {s : OnlineMCSState α} {T : List α} (h : Inv s T) (c : α)
    {B : ℕ} (hB : T.length + 2 ≤ B) :
    let res := step s c
    let s' := res.ret
    let L := 4 * Nat.log 2 (B + 2) + 5
    Inv s' (T ++ [c]) ∧
    s'.spaceSize ≤ 15 * (T.length + 1) + 17 + s'.records.length ∧
    (res.time : ℝ) +
      ((OnlineSTree.weinerPotential s'.mcsuf.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s'.mcsuf.lcst (withSentinel (T ++ [c])) +
      2 * (heavyDashedCount (lcstCfg s'.mcsuf.lcst.st (withSentinel (T ++ [c]))) : ℝ) +
      (s'.active.length : ℝ) ≤
      ((OnlineSTree.weinerPotential s.mcsuf.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s.mcsuf.lcst (withSentinel T) +
      2 * (heavyDashedCount (lcstCfg s.mcsuf.lcst.st (withSentinel T)) : ℝ) +
      (s.active.length : ℝ) +
      (82 * Nat.log 2 (B + 2) + 190 : ℝ) := by
  have hmcsuf := OnlineMCSufState.step_spec h.mcsuf_inv c hB
  obtain ⟨hInv_m', _, hact'_nd, hact'_snd, hact'_cmp, hact'_cnt, hm_time⟩ := hmcsuf
  set settled' := (filterActiveMCS s.text c s.settled s.active).ret
  set mcsufRes := OnlineMCSufState.step s.mcsuf c
  set mcsuf' := mcsufRes.ret.1
  set active' := mcsufRes.ret.2
  have hret_eq : (step s c).ret =
      { mcsuf := mcsuf', text := s.text.push c, settled := settled', active := active' } := by
    simp [step, TimeM.ret_bind, settled', mcsufRes, mcsuf', active']
  have htime_eq : (step s c).time = s.active.length + mcsufRes.time := by
    simp only [step, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, filterActiveMCS_time,
      mcsufRes]
    omega
  have hset_list : settled'.toList =
      s.settled.toList ++
        s.active.filter (fun r => s.text[r.startPos + r.borderLen]? != some c) :=
    filterActiveMCS_ret s.text c s.settled s.active
  have htxt_get : ∀ i, s.text[i]? = T[i]? := fun i => by rw [← Array.getElem?_toList, h.text_eq]
  have hkept_iff : ∀ r ∈ s.active,
      (s.text[r.startPos + r.borderLen]? != some c) = true ↔
        ∃ hlt : r.startPos + maxBorderLen (slice T r.startPos r.endPos) < T.length,
          T[r.startPos + maxBorderLen (slice T r.startPos r.endPos)]'hlt ≠ c := by
    intro r hr
    obtain ⟨hend, hmcsuf_r, hmb_r⟩ := h.active_sound r hr
    have hlr : r.startPos ≤ r.endPos := by
      have := hmcsuf_r.le; omega
    have hr_lt : r.endPos < T.length := by omega
    have hslen : (slice T r.startPos r.endPos).length = r.endPos + 1 - r.startPos :=
      length_slice hlr hr_lt
    have hmb_lt : maxBorderLen (slice T r.startPos r.endPos) <
        (slice T r.startPos r.endPos).length := maxBorderLen_lt_length (by omega)
    have hlt : r.startPos + maxBorderLen (slice T r.startPos r.endPos) < T.length := by omega
    rw [htxt_get, hmb_r, List.getElem?_eq_getElem hlt]
    simp [bne_iff_ne, hlt]
  let sNew : OnlineMCSState α :=
    { mcsuf := mcsuf', text := s.text.push c, settled := settled', active := active' }
  have hInv' : Inv sNew (T ++ [c]) := by
    refine
      { mcsuf_inv := hInv_m'
        text_eq := by simp [sNew, h.text_eq]
        settled_nodup := ?_
        active_nodup := hact'_nd
        settled_sound := ?_
        active_sound := ?_
        complete := ?_
        sorted := ?_ }
    · change settled'.toList.Nodup
      rw [hset_list, List.nodup_append]
      refine ⟨h.settled_nodup, h.active_nodup.filter _, fun r₁ hr1 r₂ hr2 heq => ?_⟩
      subst heq
      have h1 := (h.settled_sound r₁ hr1).1
      have h2 := (h.active_sound r₁ (List.mem_filter.mp hr2).1).1
      omega
    · intro r hr
      rw [hset_list] at hr
      rcases List.mem_append.mp hr with hs | hf
      · obtain ⟨hend, hmcs, hmb⟩ := h.settled_sound r hs
        refine ⟨by simp; omega, (isMCS_append_singleton_iff).mpr (Or.inl ⟨hend, hmcs⟩), ?_⟩
        rw [slice_append_singleton_of_lt (by omega)]; exact hmb
      · obtain ⟨ha, hpred⟩ := List.mem_filter.mp hf
        obtain ⟨hend, hmcsuf_r, hmb⟩ := h.active_sound r ha
        obtain ⟨hlt, hne⟩ := (hkept_iff r ha).mp hpred
        refine ⟨by simp; omega,
          (isMCS_append_singleton_iff).mpr (Or.inr (Or.inl ⟨hend, hmcsuf_r, hlt, hne⟩)), ?_⟩
        rw [slice_append_singleton_of_lt (by omega)]; exact hmb
    · intro r hr
      obtain ⟨hend, hmcsuf_r, hmb⟩ := hact'_snd r hr
      exact ⟨by simp [hend], hmcsuf_r, by simpa [hend] using hmb⟩
    · intro l r hmcs
      rcases isMCS_append_singleton_iff.mp hmcs with
        ⟨hlt1, hmcs_T⟩ | ⟨hr_eq, hmcsuf_T, hlt, hne⟩ | ⟨rfl, hmcsuf_Tc⟩
      · have hmem := h.complete l r hmcs_T
        rw [slice_append_singleton_of_lt (by omega)]
        rcases List.mem_append.mp hmem with hs | ha
        · exact List.mem_append_left _ (by rw [hset_list]; exact List.mem_append_left _ hs)
        · exfalso; have := (h.active_sound _ ha).1; dsimp only at this; omega
      · have hmem_T := h.complete l r (by
          have heq : r = T.length - 1 := by omega
          exact heq ▸ hmcsuf_T.isMCS)
        rw [slice_append_singleton_of_lt (by omega)]
        rcases List.mem_append.mp hmem_T with hs | ha
        · exfalso; have := (h.settled_sound _ hs).1; dsimp only at this; omega
        · have hpred : (s.text[l + maxBorderLen (slice T l r)]? != some c) = true :=
            (hkept_iff _ ha).mpr ⟨hlt, hne⟩
          exact List.mem_append_left _
            (by rw [hset_list]; exact List.mem_append_right _ (List.mem_filter.mpr ⟨ha, hpred⟩))
      · exact List.mem_append_right _ (hact'_cmp l hmcsuf_Tc)
    · unfold records
      rw [hset_list, List.append_assoc, List.map_append, List.pairwise_append]
      have hsettled_pw : (s.settled.toList.map MCSRecord.endPos).Pairwise (· ≤ ·) :=
        (List.pairwise_append.mp (by simpa [records, List.map_append] using h.sorted)).1
      have hfilt_pw : ((s.active.filter fun r =>
          s.text[r.startPos + r.borderLen]? != some c).map MCSRecord.endPos).Pairwise (· ≤ ·) := by
        have hact_pw : (s.active.map MCSRecord.endPos).Pairwise (· ≤ ·) :=
          (List.pairwise_append.mp (by simpa [records, List.map_append] using h.sorted)).2.1
        rw [List.pairwise_map] at hact_pw ⊢
        exact hact_pw.filter _
      have hact'_pw : (active'.map MCSRecord.endPos).Pairwise (· ≤ ·) := by
        rw [List.pairwise_iff_forall_sublist]
        intro a b hsub
        have ha_mem : a ∈ active'.map MCSRecord.endPos := hsub.subset (by simp)
        have hb_mem : b ∈ active'.map MCSRecord.endPos := hsub.subset (by simp)
        obtain ⟨ra, hra, rfl⟩ := List.mem_map.mp ha_mem
        obtain ⟨rb, hrb, rfl⟩ := List.mem_map.mp hb_mem
        rw [(hact'_snd ra hra).1, (hact'_snd rb hrb).1]
      refine ⟨hsettled_pw, ?_, ?_⟩
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hfilt_pw, hact'_pw, fun a ha b hb => ?_⟩
        obtain ⟨ra, hra, rfl⟩ := List.mem_map.mp ha
        obtain ⟨rb, hrb, rfl⟩ := List.mem_map.mp hb
        have h1 := (h.active_sound ra (List.mem_filter.mp hra).1).1
        have h2 := (hact'_snd rb hrb).1
        omega
      · intro a ha b hb
        obtain ⟨ra, hra, rfl⟩ := List.mem_map.mp ha
        have h1 := (h.settled_sound ra hra).1
        rw [List.map_append] at hb
        rcases List.mem_append.mp hb with hf | ha'
        · obtain ⟨rb, hrb, rfl⟩ := List.mem_map.mp hf
          have h2 := (h.active_sound rb (List.mem_filter.mp hrb).1).1
          omega
        · obtain ⟨rb, hrb, rfl⟩ := List.mem_map.mp ha'
          have h2 := (hact'_snd rb hrb).1
          omega
  dsimp only
  rw [hret_eq, htime_eq]
  refine ⟨hInv', by simpa using hInv'.spaceSize_le, ?_⟩
  dsimp only
  rw [Nat.cast_add]
  linarith [hm_time, hact'_cnt]

/-- Telescoping specification of `OnlineMCSState.buildFrom` over suffix `S` appended to `T`. -/
theorem buildFrom_spec {s : OnlineMCSState α} {T S : List α} (h : Inv s T)
    {B : ℕ} (hB : (T ++ S).length + 1 ≤ B) :
    let res := buildFrom s S
    let s' := res.ret
    let L := 4 * Nat.log 2 (B + 2) + 5
    Inv s' (T ++ S) ∧
    s'.spaceSize ≤ 15 * (T ++ S).length + 17 + s'.records.length ∧
    (res.time : ℝ) +
      ((OnlineSTree.weinerPotential s'.mcsuf.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s'.mcsuf.lcst (withSentinel (T ++ S)) +
      2 * (heavyDashedCount (lcstCfg s'.mcsuf.lcst.st (withSentinel (T ++ S))) : ℝ) +
      (s'.active.length : ℝ) ≤
      ((OnlineSTree.weinerPotential s.mcsuf.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s.mcsuf.lcst (withSentinel T) +
      2 * (heavyDashedCount (lcstCfg s.mcsuf.lcst.st (withSentinel T)) : ℝ) +
      (s.active.length : ℝ) +
      (S.length : ℝ) * (82 * Nat.log 2 (B + 2) + 190 : ℝ) := by
  induction S generalizing s T with
  | nil =>
    simp [buildFrom, h, h.spaceSize_le]
  | cons c cs ih =>
    have hB_step : T.length + 2 ≤ B := by simp at hB; omega
    have hstep := step_spec h c hB_step
    have hB_rest : ((T ++ [c]) ++ cs).length + 1 ≤ B := by simpa [List.append_assoc] using hB
    have hrec := ih hstep.1 hB_rest
    simp only [buildFrom, TimeM.ret_bind, TimeM.time_bind]
    refine ⟨by simpa [List.append_assoc] using hrec.1,
      by simpa [List.append_assoc] using hrec.2.1, ?_⟩
    have hrec_t := hrec.2.2
    have hstep_t := hstep.2.2
    simp only [List.append_assoc, List.singleton_append, List.length_cons, Nat.cast_add,
      Nat.cast_one] at hrec_t ⊢
    linarith

end OnlineMCSState

/-- **Theorem 3 (`thm:online_mcsset_time`, `main.tex:459-482`)**:
For any string `T : List α` of length `n` given online by character appends,
`OnlineMCSState.buildOnline T` maintains the ordered array `MCS` of all maximal closed
substrings `(p, q, m)` online in total `O(n log n)` time
(`time ≤ n * (122 * Nat.log 2 (n + 3) + 262)`) and `O(n + |MCS|)` working space
(`spaceSize ≤ 15 * n + 17 + |MCS|`), with every intermediate prefix state `T.take k` also
satisfying the full `OnlineMCSState.Inv` specification (exact membership, duplicate-free,
sorted in non-decreasing `endPos` order). -/
theorem online_mcsset_time (T : List α) :
    let res := OnlineMCSState.buildOnline T
    let sFin := res.ret
    OnlineMCSState.Inv sFin T ∧
    sFin.records.Nodup ∧
    (sFin.records.map MCSRecord.endPos).Pairwise (· ≤ ·) ∧
    (∀ r : MCSRecord, r ∈ sFin.records ↔
      IsMCS T r.startPos r.endPos ∧ r.borderLen = maxBorderLen (slice T r.startPos r.endPos)) ∧
    sFin.spaceSize ≤ 15 * T.length + 17 + sFin.records.length ∧
    res.time ≤ T.length * (122 * Nat.log 2 (T.length + 3) + 262) ∧
    (∀ k ≤ T.length,
      let sk := (OnlineMCSState.buildOnline (T.take k)).ret
      OnlineMCSState.Inv sk (T.take k) ∧
      sk.spaceSize ≤ 15 * k + 17 + sk.records.length) := by
  have hprefix : ∀ k ≤ T.length,
      let sk := (OnlineMCSState.buildOnline (T.take k)).ret
      OnlineMCSState.Inv sk (T.take k) ∧
      sk.spaceSize ≤ 15 * k + 17 + sk.records.length := by
    intro k hk
    have hb := OnlineMCSState.buildFrom_spec (OnlineMCSState.inv_init (α := α))
      (S := T.take k) (B := T.length + 1) (by simp)
    simp only [List.nil_append, List.length_take, Nat.min_eq_left hk] at hb
    exact ⟨hb.1, hb.2.1⟩
  by_cases hT : T = []
  · subst hT
    have h0 := OnlineMCSState.inv_init (α := α)
    refine ⟨h0, h0.records_nodup, h0.sorted, h0.mem_records_iff,
      by simpa [OnlineMCSState.buildOnline, OnlineMCSState.buildFrom] using h0.spaceSize_le,
      by simp [OnlineMCSState.buildOnline, OnlineMCSState.buildFrom], hprefix⟩
  · have hTpos : 0 < T.length := List.length_pos_of_ne_nil hT
    have hbuild := OnlineMCSState.buildFrom_spec (OnlineMCSState.inv_init (α := α))
      (S := T) (B := T.length + 1) (by simp)
    simp only [List.nil_append] at hbuild
    have hinit_pot := OnlineMCSufState.init_potential_le (α := α) (B := T.length + 1) (by omega)
    have htime_nat : (OnlineMCSState.buildOnline T).time ≤
        T.length * (122 * Nat.log 2 (T.length + 3) + 262) := by
      have hr := hbuild.2.2
      have hnn1 : (0 : ℝ) ≤
          ((OnlineSTree.weinerPotential (OnlineMCSState.buildOnline T).ret.mcsuf.lcst.st *
            (4 * Nat.log 2 (T.length + 1 + 2) + 5) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hnn2 : 0 ≤ lcstPotential (OnlineMCSState.buildOnline T).ret.mcsuf.lcst
          (withSentinel T) := lcstPotential_nonneg _ _
      have hnn3 : (0 : ℝ) ≤
          (heavyDashedCount (lcstCfg (OnlineMCSState.buildOnline T).ret.mcsuf.lcst.st
            (withSentinel T)) : ℝ) := Nat.cast_nonneg _
      have hnn4 : (0 : ℝ) ≤ ((OnlineMCSState.buildOnline T).ret.active.length : ℝ) :=
        Nat.cast_nonneg _
      have hact0 : ((OnlineMCSState.init : OnlineMCSState α).active.length : ℝ) = 0 := by
        simp [OnlineMCSState.init]
      have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 (T.length + 3) : ℝ) := Nat.cast_nonneg _
      have hT1 : (1 : ℝ) ≤ (T.length : ℝ) := by exact_mod_cast hTpos
      have hmul_le : (40 * (Nat.log 2 (T.length + 3) : ℝ) + 72) ≤
          (T.length : ℝ) * (40 * (Nat.log 2 (T.length + 3) : ℝ) + 72) := by nlinarith
      have hle_r : ((OnlineMCSState.buildOnline T).time : ℝ) ≤
          ((T.length * (122 * Nat.log 2 (T.length + 3) + 262) : ℕ) : ℝ) := by
        unfold OnlineMCSState.buildOnline at hnn1 hnn2 hnn3 hnn4 ⊢
        have hadd : T.length + 1 + 2 = T.length + 3 := by omega
        rw [hadd] at hr hnn1 hinit_pot
        rw [hact0] at hr
        have hinit_m : (OnlineMCSState.init : OnlineMCSState α).mcsuf = OnlineMCSufState.init := rfl
        rw [hinit_m] at hr
        push_cast
        linarith
      exact_mod_cast hle_r
    exact ⟨hbuild.1, hbuild.1.records_nodup, hbuild.1.sorted, hbuild.1.mem_records_iff,
      hbuild.2.1, htime_nat, hprefix⟩

end OnlineMCSAlgorithms

end Papers.arxiv_2607_00612
