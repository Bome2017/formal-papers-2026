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

public import Papers.arxiv_2607_00612.OnlineSuffixTreeStep

import Mathlib.Data.List.Infix

/-!
# Shared Invariant Helpers, Step Metrics, and Attach Cases of `OnlineSTree.stepAux`

This module provides shared word/`endPos`/`dawgWalk` helpers, `StepParentSummary`, `StepMetrics`,
an abstract opaque-state builder `inv_of_attach_spec`, and full invariant preservation + metrics
for both attachment branches of `OnlineSTree.stepAux`: Case 1 (`pOpt = none`, root attach) and
Subcase 2a (`pOpt = some pid`, `q.len = pid.len + 1`, explicit-node attach).

## Main definitions

* `Papers.arxiv_2607_00612.OnlineSTree.StepParentSummary`: parent-chain summary of one step.
* `Papers.arxiv_2607_00612.OnlineSTree.StepMetrics`: exact node-count, transition-count,
  loop-2 witness, and time-bound metrics of one `OnlineSTree.stepAux` call.

## Main results

* `Papers.arxiv_2607_00612.OnlineSTree.stepAux_case1`: invariant preservation and metrics for
  Case 1 (`pOpt = none`) of `OnlineSTree.stepAux`.
* `Papers.arxiv_2607_00612.OnlineSTree.stepAux_case2a`: invariant preservation and metrics for
  Subcase 2a (`pOpt = some pid`, `q.len = pid.len + 1`) of `OnlineSTree.stepAux`.

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
* Peter Weiner, *Linear pattern matching algorithms*, FOCS 1973, pp. 1–11.
-/

public section

namespace Papers.arxiv_2607_00612

namespace OnlineSTree

open Cslib.Algorithms.Lean

section Helpers

variable {α : Type*} [LinearOrder α]

/-- Walking `u ++ [c]` when `u` lands at `some r` equals looking up `c` at `r`. -/
theorem dawgWalk_append_singleton_of_some {nodes : Array (STNode α)} {v r : ℕ} {u : List α} {c : α}
    (hu : dawgWalk nodes v u = some r) :
    dawgWalk nodes v (u ++ [c]) = AVLMap.lookup c (getNode nodes r).trans := by
  rw [dawgWalk_append, hu]
  exact dawgWalk_singleton nodes r c

/-- Walking `u ++ [c]` when `u` fails returns `none`. -/
theorem dawgWalk_append_singleton_of_none {nodes : Array (STNode α)} {v : ℕ} {u : List α} {c : α}
    (hu : dawgWalk nodes v u = none) :
    dawgWalk nodes v (u ++ [c]) = none := by
  rw [dawgWalk_append, hu]

omit [LinearOrder α] in
/-- Appending the same list on the right preserves `List.IsSuffix`. -/
theorem isSuffix_append_right {u v w : List α} (h : u <:+ v) : u ++ w <:+ v ++ w := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, by rw [List.append_assoc]⟩

/-- Every suffix `u` of `longestWord st v` walks in `st` to some ancestor `r` of `v`. -/
theorem Inv.isAncestor_of_suffix_longestWord {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {v : ℕ} (hv : v < st.nodes.size) {u : List α} (hu : u <:+ longestWord st v) :
    ∃ r, IsAncestor st.nodes r v ∧ dawgWalk st.nodes 0 u = some r := by
  have haux : ∀ d (z : ℕ), z < st.nodes.size → (getNode st.nodes z).len ≤ d →
      u <:+ longestWord st z → ∃ r, IsAncestor st.nodes r z ∧ dawgWalk st.nodes 0 u = some r := by
    intro d
    induction d with
    | zero =>
      intro z hz hle huz
      have hzlen : (getNode st.nodes z).len = 0 := by omega
      have hz0 : z = 0 := by
        by_contra hne
        cases hp : (getNode st.nodes z).parent with
        | none => exact hne ((h.parent_wf z hz).1.mpr hp)
        | some p => have := ((h.parent_wf z hz).2 p hp).2; omega
      subst hz0
      have hulen : u.length = 0 := by
        have := huz.length_le
        rw [h.length_longestWord hz, h.root_len] at this; omega
      have hunil : u = [] := List.eq_nil_of_length_eq_zero hulen
      subst hunil
      exact ⟨0, IsAncestor.refl 0, rfl⟩
    | succ d ih =>
      intro z hz hle huz
      cases hp : (getNode st.nodes z).parent with
      | none =>
        have hz0 : z = 0 := (h.parent_wf z hz).1.mpr hp
        subst hz0
        have hulen : u.length = 0 := by
          have := huz.length_le
          rw [h.length_longestWord hz, h.root_len] at this; omega
        have hunil : u = [] := List.eq_nil_of_length_eq_zero hulen
        subst hunil
        exact ⟨0, IsAncestor.refl 0, rfl⟩
      | some p =>
        obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf z hz).2 p hp
        by_cases hgt : (getNode st.nodes p).len < u.length
        · refine ⟨z, IsAncestor.refl z, ?_⟩
          rw [h.state_class z hz, hp]
          exact ⟨huz, hgt⟩
        · have hu_suf_p : u <:+ longestWord st p :=
            List.suffix_of_suffix_length_le huz (h.parent_isSuffix z hz p hp)
              (by rw [h.length_longestWord hp_lt]; omega)
          obtain ⟨r, hrp, hrw⟩ := ih p hp_lt (by omega) hu_suf_p
          exact ⟨r, IsAncestor.step hp hrp, hrw⟩
  exact haux (getNode st.nodes v).len v hv le_rfl hu

/-- `longestWord st' v = longestWord st v` whenever `text' = text.push c` and `len`/`firstEndPos`
of `v` are preserved. -/
theorem longestWord_eq_of_push {st st' : OnlineSTree α} {T : List α} (h : Inv st T) (c : α)
    (htext : st'.text = st.text.push c) {v : ℕ} (hv : v < st.nodes.size)
    (hlen : (getNode st'.nodes v).len = (getNode st.nodes v).len)
    (hep : (getNode st'.nodes v).firstEndPos = (getNode st.nodes v).firstEndPos) :
    longestWord st' v = longestWord st v := by
  have hb := (h.bounds v hv).2
  simp only [longestWord_eq_drop_take, htext, Array.toList_push, hlen, hep, h.text_eq]
  rw [List.take_append_of_le_length hb]

/-- `longestWord` of the newly pushed leaf `cur` equals `T ++ [c]`. -/
theorem longestWord_cur {st st' : OnlineSTree α} {T : List α} (h : Inv st T) (c : α)
    (htext : st'.text = st.text.push c) {cur : ℕ}
    (hlen : (getNode st'.nodes cur).len = T.length + 1)
    (hep : (getNode st'.nodes cur).firstEndPos = T.length + 1) :
    longestWord st' cur = T ++ [c] := by
  simp only [longestWord_eq_drop_take, htext, Array.toList_push, h.text_eq, hlen, hep,
    Nat.sub_self, List.drop_zero]
  exact List.take_of_length_le (by simp)

/-- `longestWord` of a cloned node equals `longestWord st pid ++ [c]`. -/
theorem longestWord_clone {st st' : OnlineSTree α} {T : List α} (h : Inv st T) (c : α)
    (htext : st'.text = st.text.push c) {pid q clone : ℕ}
    (hpid : pid < st.nodes.size) (hq : q < st.nodes.size)
    (hsuf : longestWord st pid ++ [c] <:+ longestWord st q)
    (hlen : (getNode st'.nodes clone).len = (getNode st.nodes pid).len + 1)
    (hep : (getNode st'.nodes clone).firstEndPos = (getNode st.nodes q).firstEndPos) :
    longestWord st' clone = longestWord st pid ++ [c] := by
  have hb := h.bounds q hq
  have htake : ((T ++ [c]).take (getNode st.nodes q).firstEndPos) =
      T.take (getNode st.nodes q).firstEndPos := List.take_append_of_le_length hb.2
  have hdrop : (T.take (getNode st.nodes q).firstEndPos).drop
      ((getNode st.nodes q).firstEndPos - ((getNode st.nodes pid).len + 1)) =
      longestWord st pid ++ [c] := by
    have hq_suf : longestWord st q <:+ T.take (getNode st.nodes q).firstEndPos := by
      simp only [longestWord_eq_drop_take, h.text_eq]; exact List.drop_suffix _ _
    have h2 := List.suffix_iff_eq_drop.mp (hsuf.trans hq_suf)
    have hlen_t : (T.take (getNode st.nodes q).firstEndPos).length =
        (getNode st.nodes q).firstEndPos := List.length_take_of_le hb.2
    have hlen_w : (longestWord st pid ++ [c]).length = (getNode st.nodes pid).len + 1 := by
      simp [h.length_longestWord hpid]
    rw [hlen_t, hlen_w] at h2
    exact h2.symm
  change ((st'.text.toList.take (getNode st'.nodes clone).firstEndPos).drop
    ((getNode st'.nodes clone).firstEndPos - (getNode st'.nodes clone).len)) =
    longestWord st pid ++ [c]
  rw [htext, Array.toList_push, h.text_eq, hlen, hep, htake]
  exact hdrop

omit [LinearOrder α] in
/-- Character just before a suffix of length `l` inside `T.take ep`. -/
theorem cons_suffix_of_getElem? {T w : List α} {ep l : ℕ} {a : α}
    (hl : l < ep) (hep : ep ≤ T.length)
    (hw : w = (T.take ep).drop (ep - l))
    (ha : T[ep - l - 1]? = some a) :
    a :: w = (T.take ep).drop (ep - (l + 1)) := by
  have hidxT : ep - l - 1 < T.length := by omega
  have ha_eq : T[ep - l - 1]'hidxT = a := by
    rw [List.getElem?_eq_getElem hidxT] at ha
    exact Option.some.inj ha
  have hsub : ep - (l + 1) = ep - l - 1 := by omega
  have hsub_lt : ep - (l + 1) < (T.take ep).length := by rw [List.length_take_of_le hep]; omega
  rw [List.drop_eq_getElem_cons hsub_lt, hw]
  congr 1
  · rw [List.getElem_take]
    simpa [hsub] using ha_eq.symm
  · congr 1; omega

/-- If `v` is a suffix-tree child of `u` with key `a` in `st`, then `a :: longestWord st u` is
a suffix of `longestWord st v`. -/
theorem Inv.child_cons_isSuffix {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {u v : ℕ} {a : α} (hu : u < st.nodes.size) (hv : v < st.nodes.size)
    (hp : (getNode st.nodes v).parent = some u)
    (ha : T[(getNode st.nodes v).firstEndPos - (getNode st.nodes u).len - 1]? = some a) :
    a :: longestWord st u <:+ longestWord st v := by
  have hbv := h.bounds v hv
  have hlen_lt := ((h.parent_wf v hv).2 u hp).2
  have hu_suf_v := h.parent_isSuffix v hv u hp
  have hv_suf_take : longestWord st v <:+ T.take (getNode st.nodes v).firstEndPos := by
    simp only [longestWord_eq_drop_take, h.text_eq]; exact List.drop_suffix _ _
  have hu_eq : longestWord st u =
      (T.take (getNode st.nodes v).firstEndPos).drop
        ((getNode st.nodes v).firstEndPos - (getNode st.nodes u).len) := by
    have h1 := List.suffix_iff_eq_drop.mp (hu_suf_v.trans hv_suf_take)
    rw [List.length_take_of_le hbv.2, h.length_longestWord hu] at h1
    exact h1
  have hcons := cons_suffix_of_getElem? (by omega) hbv.2 hu_eq ha
  have hau_suf_take : a :: longestWord st u <:+ T.take (getNode st.nodes v).firstEndPos := by
    rw [hcons]; exact List.drop_suffix _ _
  exact List.suffix_of_suffix_length_le hau_suf_take hv_suf_take
    (by simp [h.length_longestWord hu, h.length_longestWord hv]; omega)

/-- Specification of `addChild`. -/
theorem addChild_spec (nodes : Array (STNode α)) (pid : ℕ) (a : α) (cid : ℕ) :
    let res := addChild nodes pid a cid
    res.ret = setNode nodes pid
      { getNode nodes pid with children := AVLMap.insert a cid (getNode nodes pid).children } ∧
    res.time = AVLMap.insertCost a (getNode nodes pid).children + 1 :=
  addChild_ret_time nodes pid a cid

/-- Shared `children_spec` proof for any old node `u < st.nodes.size` whose `children` map and
children's `parent` links are unchanged in `nodes'`. -/
theorem children_spec_of_unchanged {st : OnlineSTree α} {T : List α} (h : Inv st T) (c : α)
    {nodes' : Array (STNode α)} {u : ℕ} (hu : u < st.nodes.size) (hsize : st.nodes.size ≤
      nodes'.size)
    (hch : (getNode nodes' u).children = (getNode st.nodes u).children)
    (hu_len : (getNode nodes' u).len = (getNode st.nodes u).len)
    (hno_new : ∀ v, st.nodes.size ≤ v → v < nodes'.size → (getNode nodes' v).parent ≠ some u)
    (hold_par : ∀ v < st.nodes.size,
      (getNode nodes' v).parent = some u ↔ (getNode st.nodes v).parent = some u)
    (hold_ep : ∀ v < st.nodes.size,
      (getNode nodes' v).firstEndPos = (getNode st.nodes v).firstEndPos) (a : α) (v : ℕ) :
    AVLMap.lookup a (getNode nodes' u).children = some v ↔
      v < nodes'.size ∧ (getNode nodes' v).parent = some u ∧
      (T ++ [c])[(getNode nodes' v).firstEndPos - (getNode nodes' u).len - 1]? = some a := by
  rw [hch, h.children_spec u hu a v]
  constructor
  · rintro ⟨hv_lt, hpv, hchar⟩
    refine ⟨by omega, (hold_par v hv_lt).mpr hpv, ?_⟩
    rw [hold_ep v hv_lt, hu_len]
    have hbv := h.bounds v hv_lt; have hlt := ((h.parent_wf v hv_lt).2 u hpv).2
    rw [List.getElem?_append_left (by omega)]; exact hchar
  · rintro ⟨hv, hpar, hchar⟩
    have hv_lt : v < st.nodes.size := by
      by_contra hge; exact hno_new v (by omega) hv hpar
    have hpv := (hold_par v hv_lt).mp hpar
    rw [hold_ep v hv_lt, hu_len] at hchar
    have hbv := h.bounds v hv_lt; have hlt := ((h.parent_wf v hv_lt).2 u hpv).2
    rw [List.getElem?_append_left (by omega)] at hchar
    exact ⟨hv_lt, hpv, hchar⟩

/-- Every state in `st` has `len ≤ T.length`. -/
theorem Inv.len_le_length {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {v : ℕ} (hv : v < st.nodes.size) : (getNode st.nodes v).len ≤ T.length :=
  (h.bounds v hv).1.trans (h.bounds v hv).2

omit [LinearOrder α] in
/-- If `w <:+ T ++ [c]` and `w ≠ []`, then `w = u ++ [c]` with `u <:+ T`. -/
theorem suffix_append_singleton_cases {T w : List α} {c : α} (hw : w <:+ T ++ [c])
    (hne : w ≠ []) : ∃ u, w = u ++ [c] ∧ u <:+ T := by
  have hde : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
  obtain ⟨p, hp⟩ := hw
  rw [← hde, ← List.append_assoc] at hp
  have h1 := List.append_inj_left' hp (by simp)
  have h2 := List.append_inj_right' hp (by simp)
  have hac : w.getLast hne = c := by simpa using h2
  rw [hac] at hde
  exact ⟨w.dropLast, hde.symm, ⟨p, h1⟩⟩

/-- In Subcase 2b, the ancestors of `pid` with `c`-transition to `q` form a contiguous prefix of
the ancestor chain of `pid`. -/
theorem loop2_contiguity {st : OnlineSTree α} {T : List α} (h : Inv st T) (c : α)
    {pid q : ℕ} (hpid : pid < st.nodes.size) (hq : q < st.nodes.size)
    (hlook_pid : AVLMap.lookup c (getNode st.nodes pid).trans = some q)
    {v s : ℕ} (hv : IsAncestor st.nodes v pid) (hs : IsAncestor st.nodes s pid)
    (hvs : IsAncestor st.nodes v s)
    (hlook_v : AVLMap.lookup c (getNode st.nodes v).trans = some q) :
    AVLMap.lookup c (getNode st.nodes s).trans = some q := by
  obtain ⟨hv_lt, _⟩ := hv.len_le h hpid
  obtain ⟨hs_lt, _⟩ := hs.len_le h hpid
  have hvs_len := (hvs.len_le h hs_lt).2
  have hv_walk : dawgWalk st.nodes 0 (longestWord st v ++ [c]) = some q := by
    rw [dawgWalk_append_singleton_of_some (h.longest_mem v hv_lt).1, hlook_v]
  have hpid_walk : dawgWalk st.nodes 0 (longestWord st pid ++ [c]) = some q := by
    rw [dawgWalk_append_singleton_of_some (h.longest_mem pid hpid).1, hlook_pid]
  have hv_class := (h.state_class q hq (longestWord st v ++ [c])).mp hv_walk
  have hpid_class := (h.state_class q hq (longestWord st pid ++ [c])).mp hpid_walk
  have hs_suf_q : longestWord st s ++ [c] <:+ longestWord st q :=
    (isSuffix_append_right (hs.longestWord_isSuffix h hpid)).trans hpid_class.1
  have hs_walk_q : dawgWalk st.nodes 0 (longestWord st s ++ [c]) = some q := by
    rw [h.state_class q hq]
    refine ⟨hs_suf_q, ?_⟩
    cases hqp : (getNode st.nodes q).parent with
    | none => rw [hqp] at hv_class; simp at hv_class
    | some x =>
      rw [hqp] at hv_class
      simp only [List.length_append, List.length_singleton, h.length_longestWord hv_lt,
        h.length_longestWord hs_lt] at hv_class ⊢
      omega
  rwa [dawgWalk_append_singleton_of_some (h.longest_mem s hs_lt).1] at hs_walk_q

/-- A word not occurring in `T` that is a suffix of `T ++ [c]` has `endPos = {T.length + 1}`. -/
theorem endPos_append_eq_singleton {T w : List α} {c : α}
    (hnot : ¬ (endPos T w).Nonempty) (hsuf : w <:+ T ++ [c]) :
    endPos (T ++ [c]) w = {T.length + 1} := by
  rw [endPos_append_singleton, Finset.not_nonempty_iff_eq_empty.mp hnot, Finset.empty_union]
  simp [hsuf]

/-- A word occurring in `T` never has `endPos (T ++ [c]) w = {T.length + 1}`. -/
theorem endPos_append_ne_singleton_of_mem {T w : List α} {c : α}
    (hne : (endPos T w).Nonempty) :
    endPos (T ++ [c]) w ≠ {T.length + 1} := by
  intro heq
  obtain ⟨k, hk⟩ := hne
  have hk_le : k ≤ T.length := (mem_endPos_iff.mp hk).1
  have hk_in : k ∈ endPos (T ++ [c]) w := by
    rw [endPos_append_singleton]; exact Finset.mem_union_left _ hk
  rw [heq, Finset.mem_singleton] at hk_in
  omega

/-- Equality of `endPos (T ++ [c])` splits into equality of `endPos T` plus suffix agreement. -/
theorem endPos_append_eq_iff {T w₁ w₂ : List α} {c : α} :
    endPos (T ++ [c]) w₁ = endPos (T ++ [c]) w₂ ↔
      endPos T w₁ = endPos T w₂ ∧ (w₁ <:+ T ++ [c] ↔ w₂ <:+ T ++ [c]) := by
  constructor
  · intro heq
    constructor
    · ext k
      by_cases hk : k ≤ T.length
      · have h1 := Finset.ext_iff.mp heq k
        rw [endPos_append_singleton, endPos_append_singleton] at h1
        have hne : k ≠ T.length + 1 := by omega
        have hn1 : k ∉ (if w₁ <:+ T ++ [c] then ({T.length + 1} : Finset ℕ) else ∅) := by
          split_ifs <;> simp [hne]
        have hn2 : k ∉ (if w₂ <:+ T ++ [c] then ({T.length + 1} : Finset ℕ) else ∅) := by
          split_ifs <;> simp [hne]
        simpa [hn1, hn2] using h1
      · constructor <;> intro hm <;> exact absurd (mem_endPos_iff.mp hm).1 hk
    · have h1 := Finset.ext_iff.mp heq (T.length + 1)
      rw [endPos_append_singleton, endPos_append_singleton] at h1
      have hn1 : T.length + 1 ∉ endPos T w₁ := fun hm => by
        have := (mem_endPos_iff.mp hm).1; omega
      have hn2 : T.length + 1 ∉ endPos T w₂ := fun hm => by
        have := (mem_endPos_iff.mp hm).1; omega
      simp only [Finset.mem_union, hn1, hn2, false_or] at h1
      by_cases s1 : w₁ <:+ T ++ [c] <;> by_cases s2 : w₂ <:+ T ++ [c] <;> simp [s1, s2] at h1 ⊢
  · rintro ⟨heq, hsuf⟩
    rw [endPos_append_singleton, endPos_append_singleton, heq]
    by_cases s1 : w₁ <:+ T ++ [c]
    · simp [s1, hsuf.mp s1]
    · simp [s1, mt hsuf.mpr s1]

end Helpers

section StepMetricsDef

variable {α : Type*} [LinearOrder α]

/-- Exact parent-chain update summary of `stepAux`, used in `WeinerComplexity.lean` to prove the
`parentDepth` potential inequality `k2 + D(st') ≤ D(st) + 3`. -/
inductive StepParentSummary (st st' : OnlineSTree α) (c : α) (k2 : ℕ) : Prop where
  | rootAttach
      (hk2 : k2 = 0)
      (hpar_last : (getNode st'.nodes st'.last).parent = some 0)
      (hpar_old : ∀ v < st.nodes.size, (getNode st'.nodes v).parent = (getNode st.nodes v).parent)
  | explicitAttach (pid q : ℕ)
      (hk2 : k2 = 0)
      (hpid : pid < st.nodes.size)
      (hq : q < st.nodes.size)
      (hpid_anc : IsAncestor st.nodes pid st.last)
      (hlook : AVLMap.lookup c (getNode st.nodes pid).trans = some q)
      (hlongest_q : longestWord st q = longestWord st pid ++ [c])
      (hpar_last : (getNode st'.nodes st'.last).parent = some q)
      (hpar_old : ∀ v < st.nodes.size, (getNode st'.nodes v).parent = (getNode st.nodes v).parent)
  | splitClone (pid q x clone : ℕ) (S2 : Finset ℕ)
      (hpid : pid < st.nodes.size)
      (hq : q < st.nodes.size)
      (hx : x < st.nodes.size)
      (hclone : clone = st.nodes.size + 1)
      (hpid_anc : IsAncestor st.nodes pid st.last)
      (hlook : AVLMap.lookup c (getNode st.nodes pid).trans = some q)
      (hpar_q : (getNode st.nodes q).parent = some x)
      (hx_suf : longestWord st x <:+ longestWord st pid ++ [c])
      (hpar_clone : (getNode st'.nodes clone).parent = some x)
      (hpar_last : (getNode st'.nodes st'.last).parent = some clone)
      (hpar_old : ∀ v < st.nodes.size, v ≠ q →
        (getNode st'.nodes v).parent = (getNode st.nodes v).parent)
      (hS2_card : S2.card = k2)
      (hS2_mem : ∀ s ∈ S2, IsAncestor st.nodes s pid ∧
        AVLMap.lookup c (getNode st.nodes s).trans = some q)

/-- Exact structural and complexity metrics of one `OnlineSTree.stepAux` call. -/
structure StepMetrics (st st' : OnlineSTree α) (c : α) (ev : StepEvent)
    (k1 k2 copiedCnt stepTime : ℕ) : Prop where
  nodes_le : st'.nodes.size ≤ st.nodes.size + 2
  totalTrans_eq : totalTrans st'.nodes = totalTrans st.nodes + k1 + copiedCnt
  time_le : stepTime ≤
    (k1 + k2 + 4) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) + 4 * copiedCnt + 20
  parent_summary : StepParentSummary st st' c k2
  ev_leaf : match ev with
    | .attach u leaf =>
        leaf = st.nodes.size ∧ u < st.nodes.size ∧ st'.nodes.size = st.nodes.size + 1 ∧
        (getNode st'.nodes leaf).parent = some u ∧
        st'.leafNodes.getD st.text.size 0 = leaf ∧ st'.insPoints.getD st.text.size 0 = u ∧
        ∀ v < st.nodes.size, (getNode st'.nodes v).parent = (getNode st.nodes v).parent ∧
          nodeStr st' v = nodeStr st v
    | .split x y u leaf =>
        leaf = st.nodes.size ∧ u = st.nodes.size + 1 ∧ st'.nodes.size = st.nodes.size + 2 ∧
        x < st.nodes.size ∧ y < st.nodes.size ∧
        (getNode st.nodes y).parent = some x ∧
        (getNode st'.nodes y).parent = some u ∧
        (getNode st'.nodes u).parent = some x ∧
        (getNode st'.nodes leaf).parent = some u ∧
        st'.leafNodes.getD st.text.size 0 = leaf ∧ st'.insPoints.getD st.text.size 0 = u ∧
        (∀ v < st.nodes.size, v ≠ y →
          (getNode st'.nodes v).parent = (getNode st.nodes v).parent) ∧
        (∀ v < st.nodes.size, nodeStr st' v = nodeStr st v)

end StepMetricsDef

section AttachBuilder

variable {α : Type*} [LinearOrder α]

/-- Opaque-state builder proving `Inv st' (T ++ [c])` for any attachment step (both Case 1
with `ins = 0` and Subcase 2a with `ins = q`). Keeping `st'` opaque prevents `whnf` from unfolding
`loop1`/`addChild`. -/
theorem inv_of_attach_spec {st st' : OnlineSTree α} {T : List α} (h : Inv st T) (c : α)
    {ins : ℕ} (hins_lt : ins < st.nodes.size)
    (htext : st'.text = st.text.push c)
    (hsize : st'.nodes.size = st.nodes.size + 1)
    (hlast : st'.last = st.nodes.size)
    (hleaf : st'.leafNodes = st.leafNodes.push st.nodes.size)
    (hins_sz : st'.insPoints.size = st.insPoints.size + 1)
    (hcur : getNode st'.nodes st.nodes.size = ⟨T.length + 1, some ins, T.length + 1, .nil, .nil⟩)
    (hold_lpf : ∀ v < st.nodes.size,
      (getNode st'.nodes v).len = (getNode st.nodes v).len ∧
      (getNode st'.nodes v).parent = (getNode st.nodes v).parent ∧
      (getNode st'.nodes v).firstEndPos = (getNode st.nodes v).firstEndPos)
    (hins_suf : longestWord st ins <:+ T ++ [c])
    (hval : ∀ v < st'.nodes.size,
      (getNode st'.nodes v).trans.Valid ∧ (getNode st'.nodes v).children.Valid)
    (htrans_lt : ∀ v < st'.nodes.size, ∀ a u,
      AVLMap.lookup a (getNode st'.nodes v).trans = some u → u < st'.nodes.size)
    (htrans_keys : ∀ v < st'.nodes.size, ∀ a,
      a ∈ (getNode st'.nodes v).trans.keys → a ∈ T ++ [c])
    (hchild_keys : ∀ v < st'.nodes.size, ∀ a,
      a ∈ (getNode st'.nodes v).children.keys → a ∈ T ++ [c])
    (hchild_spec : ∀ u < st'.nodes.size, ∀ a v,
      AVLMap.lookup a (getNode st'.nodes u).children = some v ↔
        v < st'.nodes.size ∧ (getNode st'.nodes v).parent = some u ∧
        (T ++ [c])[(getNode st'.nodes v).firstEndPos - (getNode st'.nodes u).len - 1]? = some a)
    (hdich : ∀ w, w <:+ T ++ [c] → w.length ≤ (getNode st.nodes ins).len → (endPos T w).Nonempty)
    (heq_suf : ∀ w₁ w₂, (endPos T w₁).Nonempty → (endPos T w₂).Nonempty →
      endPos T w₁ = endPos T w₂ → (w₁ <:+ T ++ [c] ↔ w₂ <:+ T ++ [c]))
    (hdawg : ∀ w,
      ((endPos T w).Nonempty → dawgWalk st'.nodes 0 w = dawgWalk st.nodes 0 w) ∧
      (w <:+ T ++ [c] → (getNode st.nodes ins).len < w.length →
        dawgWalk st'.nodes 0 w = some st.nodes.size) ∧
      (¬ (endPos T w).Nonempty → ¬ (w <:+ T ++ [c]) → dawgWalk st'.nodes 0 w = none)) :
    Inv st' (T ++ [c]) := by
  have hins_len_le : (getNode st.nodes ins).len ≤ T.length := h.len_le_length hins_lt
  have htext' : st'.text.toList = T ++ [c] := by rw [htext, Array.toList_push, h.text_eq]
  have hlw_old : ∀ v < st.nodes.size, longestWord st' v = longestWord st v := fun v hv =>
    longestWord_eq_of_push h c htext hv (hold_lpf v hv).1 (hold_lpf v hv).2.2
  have hlw_cur : longestWord st' st.nodes.size = T ++ [c] :=
    longestWord_cur h c htext (by rw [hcur]) (by rw [hcur])
  refine
    { text_eq := htext'
      root_pos := by omega
      root_len := by rw [(hold_lpf 0 h.root_pos).1, h.root_len]
      root_parent := by rw [(hold_lpf 0 h.root_pos).2.1, h.root_parent]
      root_firstEndPos := by rw [(hold_lpf 0 h.root_pos).2.2, h.root_firstEndPos]
      last_lt := by omega
      leafNodes_size := by rw [hleaf, Array.size_push, h.leafNodes_size]; simp
      insPoints_size := by rw [hins_sz, h.insPoints_size]; simp
      valid_maps := hval
      bounds := ?_
      parent_wf := ?_
      trans_lt := htrans_lt
      trans_keys_mem := htrans_keys
      children_keys_mem := hchild_keys
      lang := ?_
      endPos_iff := ?_
      longest_mem := ?_
      state_class := ?_
      parent_isSuffix := ?_
      last_walk := ?_
      leaf_spec := ?_
      children_spec := hchild_spec }
  · -- bounds
    intro v hv
    by_cases hvc : v = st.nodes.size
    · subst hvc; rw [hcur]; simp
    · have hv_lt : v < st.nodes.size := by omega
      obtain ⟨hl, _, he⟩ := hold_lpf v hv_lt
      obtain ⟨b1, b2⟩ := h.bounds v hv_lt
      rw [hl, he]; simp; omega
  · -- parent_wf
    intro v hv
    by_cases hvc : v = st.nodes.size
    · subst hvc; rw [hcur]
      refine ⟨⟨fun h0 => by have := h.root_pos; omega, fun h1 => by simp at h1⟩, fun p hp => ?_⟩
      cases Option.some.inj hp
      simp only [(hold_lpf ins hins_lt).1]
      exact ⟨by omega, by omega⟩
    · have hv_lt : v < st.nodes.size := by omega
      obtain ⟨hl, hp, _⟩ := hold_lpf v hv_lt
      rw [hl, hp]
      refine ⟨(h.parent_wf v hv_lt).1, fun p hpp => ?_⟩
      obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf v hv_lt).2 p hpp
      rw [(hold_lpf p hp_lt).1]; exact ⟨by omega, hp_len⟩
  · -- lang
    intro w
    constructor
    · intro hsome
      by_cases hwT : (endPos T w).Nonempty
      · rw [endPos_append_singleton]; exact hwT.mono Finset.subset_union_left
      · by_cases hws : w <:+ T ++ [c]
        · rw [endPos_append_singleton]; simp [hws]
        · rw [(hdawg w).2.2 hwT hws] at hsome; simp at hsome
    · intro hne
      rw [endPos_append_singleton] at hne
      by_cases hwT : (endPos T w).Nonempty
      · rw [(hdawg w).1 hwT]; exact (h.lang w).mpr hwT
      · have hws : w <:+ T ++ [c] := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hwT, Finset.empty_union] at hne
          by_contra hns; simp [hns] at hne
        have hgt : (getNode st.nodes ins).len < w.length := by
          by_contra hle; exact hwT (hdich w hws (by omega))
        rw [(hdawg w).2.1 hws hgt]; simp
  · -- endPos_iff
    intro w₁ w₂ h₁ h₂
    by_cases h1T : (endPos T w₁).Nonempty <;> by_cases h2T : (endPos T w₂).Nonempty
    · rw [(hdawg w₁).1 h1T, (hdawg w₂).1 h2T, h.endPos_iff w₁ w₂ h1T h2T, endPos_append_eq_iff]
      exact ⟨fun heq => ⟨heq, heq_suf w₁ w₂ h1T h2T heq⟩, fun h1 => h1.1⟩
    · have h2s : w₂ <:+ T ++ [c] := by
        rw [endPos_append_singleton, Finset.not_nonempty_iff_eq_empty.mp h2T,
          Finset.empty_union] at h₂
        by_contra hns; simp [hns] at h₂
      have h2gt : (getNode st.nodes ins).len < w₂.length := by
        by_contra hle; exact h2T (hdich w₂ h2s (by omega))
      rw [(hdawg w₁).1 h1T, (hdawg w₂).2.1 h2s h2gt, endPos_append_eq_singleton h2T h2s]
      constructor
      · intro heq
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((h.lang w₁).mpr h1T)
        have hv_lt := h.dawgWalk_lt h.root_pos hv
        rw [hv] at heq; have := Option.some.inj heq; omega
      · intro heq; exact absurd heq (endPos_append_ne_singleton_of_mem h1T)
    · have h1s : w₁ <:+ T ++ [c] := by
        rw [endPos_append_singleton, Finset.not_nonempty_iff_eq_empty.mp h1T,
          Finset.empty_union] at h₁
        by_contra hns; simp [hns] at h₁
      have h1gt : (getNode st.nodes ins).len < w₁.length := by
        by_contra hle; exact h1T (hdich w₁ h1s (by omega))
      rw [(hdawg w₁).2.1 h1s h1gt, (hdawg w₂).1 h2T, endPos_append_eq_singleton h1T h1s]
      constructor
      · intro heq
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((h.lang w₂).mpr h2T)
        have hv_lt := h.dawgWalk_lt h.root_pos hv
        rw [hv] at heq; have := Option.some.inj heq; omega
      · intro heq; exact absurd heq.symm (endPos_append_ne_singleton_of_mem h2T)
    · have h1s : w₁ <:+ T ++ [c] := by
        rw [endPos_append_singleton, Finset.not_nonempty_iff_eq_empty.mp h1T,
          Finset.empty_union] at h₁
        by_contra hns; simp [hns] at h₁
      have h2s : w₂ <:+ T ++ [c] := by
        rw [endPos_append_singleton, Finset.not_nonempty_iff_eq_empty.mp h2T,
          Finset.empty_union] at h₂
        by_contra hns; simp [hns] at h₂
      have h1gt : (getNode st.nodes ins).len < w₁.length := by
        by_contra hle; exact h1T (hdich w₁ h1s (by omega))
      have h2gt : (getNode st.nodes ins).len < w₂.length := by
        by_contra hle; exact h2T (hdich w₂ h2s (by omega))
      rw [(hdawg w₁).2.1 h1s h1gt, (hdawg w₂).2.1 h2s h2gt,
        endPos_append_eq_singleton h1T h1s, endPos_append_eq_singleton h2T h2s]
      simp
  · -- longest_mem
    intro v hv
    by_cases hvc : v = st.nodes.size
    · subst hvc; rw [hlw_cur]
      have htake_all : (T ++ [c]).take (T.length + 1) = T ++ [c] :=
        List.take_of_length_le (by simp)
      refine ⟨(hdawg (T ++ [c])).2.1 (List.suffix_refl _) (by simp; omega),
        ⟨⟨T.length + 1, mem_endPos_iff.mpr ⟨by simp, by rw [htake_all]⟩⟩, fun a heq => ?_⟩⟩
      have hm : T.length + 1 ∈ endPos (T ++ [c]) (a :: (T ++ [c])) := by
        rw [heq]; exact mem_endPos_iff.mpr ⟨by simp, by rw [htake_all]⟩
      have := (mem_endPos_iff.mp hm).2.length_le; simp at this
    · have hv_lt : v < st.nodes.size := by omega
      rw [hlw_old v hv_lt]
      have hlm := h.longest_mem v hv_lt
      refine ⟨((hdawg _).1 hlm.2.nonempty).trans hlm.1,
        ⟨by rw [endPos_append_singleton]; exact hlm.2.nonempty.mono Finset.subset_union_left,
         fun a heq => hlm.2.maximal a (endPos_append_eq_iff.mp heq).1⟩⟩
  · -- state_class
    intro v hv w
    by_cases hvc : v = st.nodes.size
    · subst hvc; simp only [hlw_cur, hcur, (hold_lpf ins hins_lt).1]
      constructor
      · intro hw
        by_cases hwT : (endPos T w).Nonempty
        · rw [(hdawg w).1 hwT] at hw
          have := h.dawgWalk_lt h.root_pos hw; omega
        · by_cases hws : w <:+ T ++ [c]
          · have hgt : (getNode st.nodes ins).len < w.length := by
              by_contra hle; exact hwT (hdich w hws (by omega))
            exact ⟨hws, hgt⟩
          · rw [(hdawg w).2.2 hwT hws] at hw; simp at hw
      · rintro ⟨hws, hgt⟩; exact (hdawg w).2.1 hws hgt
    · have hv_lt : v < st.nodes.size := by omega
      rw [hlw_old v hv_lt]
      refine Iff.trans (?_ : dawgWalk st'.nodes 0 w = some v ↔ dawgWalk st.nodes 0 w = some v) (by
        rw [h.state_class v hv_lt w, (hold_lpf v hv_lt).2.1]
        cases hpp : (getNode st.nodes v).parent with
        | none => rfl
        | some p => simp only [(hold_lpf p ((h.parent_wf v hv_lt).2 p hpp).1).1])
      constructor
      · intro hw
        by_cases hwT : (endPos T w).Nonempty
        · rwa [(hdawg w).1 hwT] at hw
        · by_cases hws : w <:+ T ++ [c]
          · have hgt : (getNode st.nodes ins).len < w.length := by
              by_contra hle; exact hwT (hdich w hws (by omega))
            rw [(hdawg w).2.1 hws hgt] at hw; have := Option.some.inj hw; omega
          · rw [(hdawg w).2.2 hwT hws] at hw; simp at hw
      · intro hw
        have hwT : (endPos T w).Nonempty := (h.lang w).mp (by simp [hw])
        rwa [(hdawg w).1 hwT]
  · -- parent_isSuffix
    intro v hv p hp
    by_cases hvc : v = st.nodes.size
    · subst hvc; rw [hcur] at hp; cases Option.some.inj hp
      rw [hlw_old ins hins_lt, hlw_cur]; exact hins_suf
    · have hv_lt : v < st.nodes.size := by omega
      rw [(hold_lpf v hv_lt).2.1] at hp
      have hp_lt := ((h.parent_wf v hv_lt).2 p hp).1
      rw [hlw_old p hp_lt, hlw_old v hv_lt]
      exact h.parent_isSuffix v hv_lt p hp
  · -- last_walk
    rw [hlast]; exact (hdawg (T ++ [c])).2.1 (List.suffix_refl _) (by simp; omega)
  · -- leaf_spec
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [hleaf]
    by_cases hilt : i < T.length
    · have hi_arr : i < st.leafNodes.size := by rw [h.leafNodes_size]; exact hilt
      have hget : (st.leafNodes.push st.nodes.size).getD i 0 = st.leafNodes.getD i 0 := by
        simp [Array.getD, hi_arr, Nat.lt_succ_of_lt hi_arr, Array.getElem_push_lt hi_arr]
      change (st.leafNodes.push st.nodes.size).getD i 0 < st'.nodes.size ∧
        dawgWalk st'.nodes 0 (prefixOf (T ++ [c]) i) =
          some ((st.leafNodes.push st.nodes.size).getD i 0) ∧
        (getNode st'.nodes ((st.leafNodes.push st.nodes.size).getD i 0)).len = i + 1
      rw [hget]
      obtain ⟨hlv_lt, hlv_walk, hlv_len⟩ := h.leaf_spec i hilt
      have hpre_eq : prefixOf (T ++ [c]) i = prefixOf T i := by
        simp only [prefixOf]; exact List.take_append_of_le_length (by omega)
      rw [hpre_eq]
      have hne : (endPos T (prefixOf T i)).Nonempty := (h.lang _).mp (by simp [hlv_walk])
      exact ⟨by omega, ((hdawg _).1 hne).trans hlv_walk, (hold_lpf _ hlv_lt).1.trans hlv_len⟩
    · have hi_eq : i = T.length := by omega
      subst hi_eq
      have hget : (st.leafNodes.push st.nodes.size).getD T.length 0 = st.nodes.size := by
        rw [← h.leafNodes_size]; simp [Array.getD]
      change (st.leafNodes.push st.nodes.size).getD T.length 0 < st'.nodes.size ∧
        dawgWalk st'.nodes 0 (prefixOf (T ++ [c]) T.length) =
          some ((st.leafNodes.push st.nodes.size).getD T.length 0) ∧
        (getNode st'.nodes ((st.leafNodes.push st.nodes.size).getD T.length 0)).len = T.length + 1
      rw [hget]
      have hpre_eq : prefixOf (T ++ [c]) T.length = T ++ [c] := by
        simp only [prefixOf]; exact List.take_of_length_le (by simp)
      rw [hpre_eq]
      exact ⟨by omega, (hdawg (T ++ [c])).2.1 (List.suffix_refl _) (by simp; omega),
        by rw [hcur]⟩

end AttachBuilder

section Case1And2a

variable {α : Type*} [LinearOrder α]

/-- Case 1 (`pOpt = none`): root-attachment preservation and metrics for `OnlineSTree.stepAux`. -/
theorem stepAux_case1 {st : OnlineSTree α} {T : List α} (h : Inv st T) (c : α)
    (hpOpt : (loop1 c st.nodes.size (st.text.size + 2)
      (st.nodes.push ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩)
      (some st.last) 0).ret.2.1 = none) :
    let res := stepAux st c
    let st' := res.ret.1
    let ev := res.ret.2.1
    let k1 := res.ret.2.2.1
    let k2 := res.ret.2.2.2.1
    let copiedCnt := res.ret.2.2.2.2
    Inv st' (T ++ [c]) ∧ StepMetrics st st' c ev k1 k2 copiedCnt res.time := by
  have hn : st.text.size = T.length := by rw [← h.text_eq]; rfl
  let curInit : STNode α := ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩
  let nodes0 := st.nodes.push curInit
  have hloop1 := loop1_step_spec h c
  dsimp only at hloop1
  generalize hl1_eq :
      loop1 c st.nodes.size (st.text.size + 2) nodes0 (some st.last) 0 = l1 at hloop1 hpOpt ⊢
  rcases hl1_ret : l1.ret with ⟨nodes1, pOpt, k1⟩
  simp only [hl1_ret] at hloop1 hpOpt
  subst hpOpt
  rcases hloop1 with ⟨hn1_size, hn1_cur, hn1_fields, _, hn1_none, hn1_pos, hn1_neg,
    hn1_keys, _, hn1_tot, hn1_time⟩
  have hcur_lt1 : st.nodes.size < nodes1.size := by omega
  generalize hnodes2_eq : setNode nodes1 st.nodes.size { curInit with parent := some 0 } = nodes2
  have hac := addChild_spec nodes2 0 c st.nodes.size
  generalize hac_eq : addChild nodes2 0 c st.nodes.size = acRes at hac
  generalize hnodes3_eq : acRes.ret = nodes3 at hac
  generalize hst'_eq :
      OnlineSTree.mk nodes3 (st.text.push c) st.nodes.size
        (st.leafNodes.push st.nodes.size) (st.insPoints.push 0) = st'
  have hstep := stepAux_of_loop1_none (hl1_eq.symm ▸ hl1_ret)
  have hstep_ret : (stepAux st c).ret = (st', .attach 0 st.nodes.size, k1, 0, 0) := by
    simpa [curInit, hnodes2_eq, hac_eq, hnodes3_eq, hst'_eq] using hstep.1
  have hstep_time : (stepAux st c).time = 1 + l1.time + acRes.time := by
    simpa [curInit, nodes0, hl1_eq, hnodes2_eq, hac_eq] using hstep.2
  -- Basic array facts for `nodes2`, `nodes3`, `st'`.
  have hnodes3_def : nodes3 = setNode nodes2 0
      { getNode nodes2 0 with
        children := AVLMap.insert c st.nodes.size (getNode nodes2 0).children } :=
    hnodes3_eq.symm.trans hac.1
  have hnodes2_size : nodes2.size = st.nodes.size + 1 := by
    rw [← hnodes2_eq, size_setNode, hn1_size]
  have h0_lt2 : 0 < nodes2.size := by omega
  have hn3_size : nodes3.size = st.nodes.size + 1 := by
    rw [hnodes3_def, size_setNode, hnodes2_size]
  have hst'_nodes : st'.nodes = nodes3 := by rw [← hst'_eq]
  have hst'_text : st'.text = st.text.push c := by rw [← hst'_eq]
  have hst'_last : st'.last = st.nodes.size := by rw [← hst'_eq]
  have hst'_leaf : st'.leafNodes = st.leafNodes.push st.nodes.size := by rw [← hst'_eq]
  have hst'_ins : st'.insPoints = st.insPoints.push 0 := by rw [← hst'_eq]
  have h0_old_nd : getNode nodes2 0 = getNode nodes1 0 := by
    rw [← hnodes2_eq]; exact getNode_setNode_ne (by have := h.root_pos; omega) _
  have hn3_cur : getNode nodes3 st.nodes.size =
    ⟨T.length + 1, some 0, T.length + 1, .nil, .nil⟩ := by
    rw [hnodes3_def, getNode_setNode_ne (by have := h.root_pos; omega), ← hnodes2_eq,
      getNode_setNode_self hcur_lt1]
    simp [curInit, hn]
  have hn3_old_trans : ∀ v < st.nodes.size, (getNode nodes3 v).trans =
    (getNode nodes1 v).trans := by
    intro v hv
    rw [hnodes3_def]
    by_cases hv0 : v = 0
    · subst hv0; rw [getNode_setNode_self h0_lt2, h0_old_nd]
    · rw [getNode_setNode_ne hv0, ← hnodes2_eq, getNode_setNode_ne (by omega : v ≠ st.nodes.size)]
  have hn3_old_lpf : ∀ v < st.nodes.size,
      (getNode nodes3 v).len = (getNode st.nodes v).len ∧
      (getNode nodes3 v).parent = (getNode st.nodes v).parent ∧
      (getNode nodes3 v).firstEndPos = (getNode st.nodes v).firstEndPos := by
    intro v hv
    have hf := hn1_fields v hv
    rw [hnodes3_def]
    by_cases hv0 : v = 0
    · subst hv0; rw [getNode_setNode_self h0_lt2, h0_old_nd]; exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
    · rw [getNode_setNode_ne hv0, ← hnodes2_eq, getNode_setNode_ne (by omega : v ≠ st.nodes.size)]
      exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
  have h0_anc : IsAncestor st.nodes 0 st.last :=
    (h.isAncestor_iff_longestWord_isSuffix h.root_pos h.last_lt).mpr (by
      have hlen0 : (longestWord st 0).length = 0 := by
        rw [h.length_longestWord h.root_pos, h.root_len]
      rw [List.eq_nil_of_length_eq_zero hlen0]; exact List.nil_suffix)
  have h0_none : AVLMap.lookup c (getNode st.nodes 0).trans = none :=
    hn1_none 0 h0_anc (fun _ hp => by simp at hp)
  have hc_not_in_T : c ∉ T := by
    intro hmem
    obtain ⟨s, t, hst⟩ := List.mem_iff_append.mp hmem
    have hinf : [c] <:+: T := ⟨s, t, by simpa using hst.symm⟩
    have hsome := (h.lang [c]).mpr (endPos_nonempty_iff_isInfix.mpr hinf)
    rw [dawgWalk_singleton, h0_none] at hsome; simp at hsome
  have h_inT_no_c : ∀ w, (endPos T w).Nonempty → c ∉ w := fun w hw hcw =>
    hc_not_in_T ((endPos_nonempty_iff_isInfix.mp hw).subset hcw)
  -- Master `dawgWalk` characterization for Case 1:
  have hdawg : ∀ w,
      ((endPos T w).Nonempty → dawgWalk nodes3 0 w = dawgWalk st.nodes 0 w) ∧
      (w <:+ T ++ [c] → (getNode st.nodes 0).len < w.length →
        dawgWalk nodes3 0 w = some st.nodes.size) ∧
      (¬ (endPos T w).Nonempty → ¬ (w <:+ T ++ [c]) → dawgWalk nodes3 0 w = none) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨fun _ => rfl, fun _ hgt => by simp at hgt, fun hne _ =>
        absurd ⟨0, by simp [endPos_nil]⟩ hne⟩
    | append_singleton u a ih =>
      have hnot_nil : u ++ [a] ≠ [] := by simp
      refine ⟨?_, ?_, ?_⟩
      · intro hne
        have ha_ne_c : a ≠ c := fun hEq => h_inT_no_c (u ++ [a]) hne (by simp [hEq])
        have hu_ne : (endPos T u).Nonempty := endPos_nonempty_iff_isInfix.mpr
          ((List.prefix_append u [a]).isInfix.trans (endPos_nonempty_iff_isInfix.mp hne))
        obtain ⟨v, hv_walk⟩ := Option.isSome_iff_exists.mp ((h.lang u).mpr hu_ne)
        have hv_lt := h.dawgWalk_lt h.root_pos hv_walk
        rw [dawgWalk_append_singleton_of_some ((ih.1 hu_ne).trans hv_walk),
          dawgWalk_append_singleton_of_some hv_walk,
          hn3_old_trans v hv_lt, hn1_neg v hv_lt a (fun h1 => ha_ne_c h1.1)]
      · intro hsuf _
        obtain ⟨u', heq, hu'_suf⟩ := suffix_append_singleton_cases hsuf hnot_nil
        have hu_eq : u = u' ∧ a = c :=
          ⟨List.append_inj_left' heq (by simp), by simpa using List.append_inj_right' heq (by simp)⟩
        rcases hu_eq with ⟨rfl, rfl⟩
        have hu_ne : (endPos T u).Nonempty :=
          ⟨T.length, mem_endPos_iff.mpr ⟨le_rfl, by rwa [List.take_length]⟩⟩
        obtain ⟨v, hv_anc, hv_walk⟩ := (h.isSuffix_iff_dawgWalk_ancestor u).mp hu'_suf
        have hv_lt := (hv_anc.len_le h h.last_lt).1
        rw [dawgWalk_append_singleton_of_some ((ih.1 hu_ne).trans hv_walk), hn3_old_trans v hv_lt]
        exact hn1_pos v hv_lt hv_anc (fun _ hp => by simp at hp)
      · intro hnot_T hnot_suf
        by_cases hu_T : (endPos T u).Nonempty
        · obtain ⟨v, hv_walk⟩ := Option.isSome_iff_exists.mp ((h.lang u).mpr hu_T)
          have hv_lt := h.dawgWalk_lt h.root_pos hv_walk
          rw [dawgWalk_append_singleton_of_some ((ih.1 hu_T).trans hv_walk), hn3_old_trans v hv_lt]
          have hneg : ¬ (a = c ∧ IsAncestor st.nodes v st.last ∧
              ∀ pid, (none : Option ℕ) = some pid →
                (getNode st.nodes pid).len < (getNode st.nodes v).len) := by
            rintro ⟨rfl, hva, _⟩
            exact hnot_suf
              (isSuffix_append_right ((h.isSuffix_iff_dawgWalk_ancestor u).mpr ⟨v, hva, hv_walk⟩))
          rw [hn1_neg v hv_lt a hneg]
          cases hl : AVLMap.lookup a (getNode st.nodes v).trans with
          | none => rfl
          | some z =>
            exfalso; apply hnot_T; apply (h.lang (u ++ [a])).mp
            rw [dawgWalk_append_singleton_of_some hv_walk, hl]; simp
        · by_cases hu_suf : u <:+ T ++ [c]
          · have hu_gt : (getNode st.nodes 0).len < u.length := by
              rw [h.root_len]
              exact List.length_pos_of_ne_nil fun hnil => hu_T (hnil ▸ ⟨0, by simp [endPos_nil]⟩)
            rw [dawgWalk_append_singleton_of_some (ih.2.1 hu_suf hu_gt), hn3_cur]; rfl
          · exact dawgWalk_append_singleton_of_none (ih.2.2 hu_T hu_suf)
  -- Apply `inv_of_attach_spec`!
  have hInv : Inv st' (T ++ [c]) := by
    apply inv_of_attach_spec h c h.root_pos hst'_text (by rw [hst'_nodes, hn3_size]) hst'_last
      hst'_leaf (by rw [hst'_ins, Array.size_push]) (by rw [hst'_nodes, hn3_cur])
      (by simpa [hst'_nodes] using hn3_old_lpf)
      (by
        have hlen0 : (longestWord st 0).length = 0 := by
          rw [h.length_longestWord h.root_pos, h.root_len]
        rw [List.eq_nil_of_length_eq_zero hlen0]; exact List.nil_suffix)
    · -- valid_maps
      intro v hv; rw [hst'_nodes] at hv ⊢; rw [hn3_size] at hv
      by_cases hvc : v = st.nodes.size
      · subst hvc; rw [hn3_cur]; exact ⟨AVLMap.valid_nil, AVLMap.valid_nil⟩
      · have hv_lt : v < st.nodes.size := by omega
        rw [hn3_old_trans v hv_lt]
        refine ⟨(hn1_fields v hv_lt).2.2.2.2, ?_⟩
        rw [hnodes3_def]
        by_cases hv0 : v = 0
        · subst hv0; rw [getNode_setNode_self h0_lt2, h0_old_nd, (hn1_fields 0 h.root_pos).2.2.2.1]
          exact AVLMap.valid_insert (h.valid_maps 0 h.root_pos).2 c st.nodes.size
        · rw [getNode_setNode_ne hv0, ← hnodes2_eq, getNode_setNode_ne hvc,
            (hn1_fields v hv_lt).2.2.2.1]
          exact (h.valid_maps v hv_lt).2
    · -- trans_lt
      intro v hv a u hl; rw [hst'_nodes] at hv hl ⊢; rw [hn3_size] at hv ⊢
      by_cases hvc : v = st.nodes.size
      · subst hvc; rw [hn3_cur] at hl; simp at hl
      · have hv_lt : v < st.nodes.size := by omega
        rw [hn3_old_trans v hv_lt] at hl
        by_cases hcond : a = c ∧ IsAncestor st.nodes v st.last
        · rcases hcond with ⟨rfl, hva⟩
          rw [hn1_pos v hv_lt hva (fun _ hp => by simp at hp)] at hl
          cases Option.some.inj hl; omega
        · rw [hn1_neg v hv_lt a (fun h1 => hcond ⟨h1.1, h1.2.1⟩)] at hl
          have := h.trans_lt v hv_lt a u hl; omega
    · -- trans_keys_mem
      intro v hv a ha; rw [hst'_nodes] at hv ha; rw [hn3_size] at hv
      by_cases hvc : v = st.nodes.size
      · subst hvc; rw [hn3_cur] at ha; simp at ha
      · have hv_lt : v < st.nodes.size := by omega
        rw [hn3_old_trans v hv_lt] at ha
        rcases hn1_keys v hv_lt a ha with rfl | hmem
        · simp
        · exact List.mem_append_left [c] hmem
    · -- children_keys_mem
      intro v hv a ha; rw [hst'_nodes] at hv ha; rw [hn3_size] at hv
      by_cases hvc : v = st.nodes.size
      · subst hvc; rw [hn3_cur] at ha; simp at ha
      · have hv_lt : v < st.nodes.size := by omega
        rw [hnodes3_def] at ha
        by_cases hv0 : v = 0
        · subst hv0
          rw [getNode_setNode_self h0_lt2, h0_old_nd, (hn1_fields 0 h.root_pos).2.2.2.1] at ha
          have hval0 := (h.valid_maps 0 h.root_pos).2
          have hsome := (AVLMap.lookup_isSome_iff_mem_keys
            (AVLMap.valid_insert hval0 c st.nodes.size) a).mpr ha
          rw [AVLMap.lookup_insert hval0 c st.nodes.size a] at hsome
          by_cases hac' : a = c
          · subst hac'; simp
          · simp only [hac', ↓reduceIte] at hsome
            exact List.mem_append_left [c] (h.children_keys_mem 0 h.root_pos a
              ((AVLMap.lookup_isSome_iff_mem_keys hval0 a).mp hsome))
        · rw [getNode_setNode_ne hv0, ← hnodes2_eq, getNode_setNode_ne hvc,
            (hn1_fields v hv_lt).2.2.2.1] at ha
          exact List.mem_append_left [c] (h.children_keys_mem v hv_lt a ha)
    · -- children_spec
      intro u hu a v; rw [hst'_nodes] at hu ⊢; rw [hn3_size] at hu ⊢
      by_cases huc : u = st.nodes.size
      · subst huc; rw [hn3_cur]
        simp only [AVLMap.lookup_nil, reduceCtorEq, false_iff, not_and]
        intro hv hpar
        by_cases hvc : v = st.nodes.size
        · subst hvc; rw [hn3_cur] at hpar
          have := Option.some.inj hpar; have := h.root_pos; omega
        · have hv_lt : v < st.nodes.size := by omega
          rw [(hn3_old_lpf v hv_lt).2.1] at hpar
          have := ((h.parent_wf v hv_lt).2 st.nodes.size hpar).1; omega
      · have hu_lt : u < st.nodes.size := by omega
        by_cases hu0 : u = 0
        · subst hu0
          have h0_ch : (getNode nodes3 0).children =
              AVLMap.insert c st.nodes.size (getNode st.nodes 0).children := by
            rw [hnodes3_def, getNode_setNode_self h0_lt2, h0_old_nd,
              (hn1_fields 0 h.root_pos).2.2.2.1]
          rw [h0_ch, AVLMap.lookup_insert (h.valid_maps 0 h.root_pos).2 c st.nodes.size a]
          have h0_len : (getNode nodes3 0).len = 0 := by
            rw [(hn3_old_lpf 0 h.root_pos).1, h.root_len]
          by_cases hac' : a = c
          · subst hac'
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              refine ⟨by omega, by rw [hn3_cur], ?_⟩
              rw [hn3_cur, h0_len]; simp
            · rintro ⟨hv, hpar, hchar⟩
              by_cases hvc : v = st.nodes.size
              · exact hvc.symm
              · exfalso
                have hv_lt : v < st.nodes.size := by omega
                obtain ⟨_, hpv, hev⟩ := hn3_old_lpf v hv_lt
                rw [hev, h0_len] at hchar; rw [hpv] at hpar
                have hbv := h.bounds v hv_lt
                have hv_pos : 0 < (getNode st.nodes v).len := by
                  have := ((h.parent_wf v hv_lt).2 0 hpar).2; rw [h.root_len] at this; exact this
                rw [List.getElem?_append_left (by omega)] at hchar
                exact hc_not_in_T (List.mem_of_getElem? hchar)
          · simp only [hac', ↓reduceIte, h.children_spec 0 h.root_pos a v]
            constructor
            · rintro ⟨hv_lt, hpv, hchar⟩
              refine ⟨by omega, by rw [(hn3_old_lpf v hv_lt).2.1]; exact hpv, ?_⟩
              rw [(hn3_old_lpf v hv_lt).2.2, h0_len]
              have hbv := h.bounds v hv_lt
              have hv_pos : 0 < (getNode st.nodes v).len := by
                have := ((h.parent_wf v hv_lt).2 0 hpv).2; rw [h.root_len] at this; exact this
              rw [List.getElem?_append_left (by omega)]; simpa [h.root_len] using hchar
            · rintro ⟨hv, hpar, hchar⟩
              have hvc : v ≠ st.nodes.size := by
                intro hEq; subst hEq; rw [hn3_cur, h0_len] at hchar
                simp only [Nat.sub_zero, Nat.add_sub_cancel,
                  List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
                  Option.some.injEq] at hchar
                exact hac' hchar.symm
              have hv_lt : v < st.nodes.size := by omega
              obtain ⟨_, hpv, hev⟩ := hn3_old_lpf v hv_lt
              rw [hpv] at hpar; rw [hev, h0_len] at hchar
              have hbv := h.bounds v hv_lt
              have hv_pos : 0 < (getNode st.nodes v).len := by
                have := ((h.parent_wf v hv_lt).2 0 hpar).2; rw [h.root_len] at this; exact this
              rw [List.getElem?_append_left (by omega)] at hchar
              exact ⟨hv_lt, hpar, by simpa [h.root_len] using hchar⟩
        · have hu_ch : (getNode nodes3 u).children = (getNode st.nodes u).children := by
            rw [hnodes3_def, getNode_setNode_ne hu0, ← hnodes2_eq, getNode_setNode_ne huc,
              (hn1_fields u hu_lt).2.2.2.1]
          simpa [hn3_size] using children_spec_of_unchanged h c hu_lt (by omega) hu_ch
            (hn3_old_lpf u hu_lt).1
            (fun w hw1 hw2 hpar => by
              have hwe : w = st.nodes.size := by omega
              subst hwe; rw [hn3_cur] at hpar; exact hu0 (Option.some.inj hpar).symm)
            (fun w hw => by rw [(hn3_old_lpf w hw).2.1])
            (fun w hw => (hn3_old_lpf w hw).2.2) a v
    · -- hdich
      intro w _ hle
      rw [h.root_len] at hle
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; exact ⟨0, by simp [endPos_nil]⟩
    · -- heq_suf
      intro w₁ w₂ h1T h2T heq
      have h1_iff : w₁ <:+ T ++ [c] ↔ w₁ = [] :=
        ⟨fun hs => by
          by_contra hne
          obtain ⟨u, rfl, _⟩ := suffix_append_singleton_cases hs hne
          exact h_inT_no_c (u ++ [c]) h1T (by simp),
         fun hnil => hnil ▸ List.nil_suffix⟩
      have h2_iff : w₂ <:+ T ++ [c] ↔ w₂ = [] :=
        ⟨fun hs => by
          by_contra hne
          obtain ⟨u, rfl, _⟩ := suffix_append_singleton_cases hs hne
          exact h_inT_no_c (u ++ [c]) h2T (by simp),
         fun hnil => hnil ▸ List.nil_suffix⟩
      rw [h1_iff, h2_iff]
      constructor <;> intro hnil
      · subst hnil; have h0 : 0 ∈ endPos T [] := by simp [endPos_nil]
        rw [heq, zero_mem_endPos_iff] at h0; exact h0
      · subst hnil; have h0 : 0 ∈ endPos T [] := by simp [endPos_nil]
        rw [← heq, zero_mem_endPos_iff] at h0; exact h0
    · simpa [hst'_nodes] using hdawg
  -- Build `StepMetrics` for Case 1.
  have hMet : StepMetrics st st' c (.attach 0 st.nodes.size) k1 0 0 (1 + l1.time + acRes.time) := by
    have htot3 : totalTrans nodes3 = totalTrans st.nodes + k1 := by
      have ht2 : totalTrans nodes2 = totalTrans nodes1 := by
        have h1 : totalTrans nodes2 + (getNode nodes1 st.nodes.size).trans.size =
            totalTrans nodes1 + ({ curInit with parent := some 0 }).trans.size := by
          rw [← hnodes2_eq]; exact totalTrans_setNode hcur_lt1 _
        rw [hn1_cur] at h1; simp [curInit] at h1; omega
      have ht3 : totalTrans nodes3 = totalTrans nodes2 := by
        have h1 : totalTrans nodes3 + (getNode nodes2 0).trans.size =
            totalTrans nodes2 + ({ getNode nodes2 0 with
              children := AVLMap.insert c st.nodes.size
                (getNode nodes2 0).children }).trans.size := by
          rw [hnodes3_def]; exact totalTrans_setNode h0_lt2 _
        simp only at h1; omega
      omega
    have htime3 : 1 + l1.time + acRes.time ≤
        (k1 + 0 + 4) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) + 4 * 0 + 20 := by
      have hac_cost : acRes.time ≤ 2 * Nat.log 2 (maxOutDeg st.nodes + 2) + 2 := by
        rw [hac.2, h0_old_nd, (hn1_fields 0 h.root_pos).2.2.2.1]
        have h1 := AVLMap.insertCost_le (h.valid_maps 0 h.root_pos).2 c
        have h2 := (trans_size_le_maxOutDeg h.root_pos).2
        have h3 : Nat.log 2 ((getNode st.nodes 0).children.size + 1) ≤
            Nat.log 2 (maxOutDeg st.nodes + 2) := Nat.log_mono_right (by omega)
        omega
      have hlog_mono : Nat.log 2 (maxOutDeg st.nodes + 1) ≤
          Nat.log 2 (maxOutDeg st.nodes + 2) := Nat.log_mono_right (by omega)
      have h1 : l1.time ≤ (k1 + 1) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) :=
        hn1_time.trans (Nat.mul_le_mul_left _ (by omega))
      have h2 : (k1 + 0 + 4) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) =
          (k1 + 1) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) +
          3 * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) := by
        rw [← Nat.add_mul]
      omega
    refine
      { nodes_le := by rw [hst'_nodes, hn3_size]; omega
        totalTrans_eq := by rw [hst'_nodes, htot3]; omega
        time_le := htime3
        parent_summary := StepParentSummary.rootAttach rfl (by rw [hst'_nodes, hst'_last, hn3_cur])
          (fun v hv => by rw [hst'_nodes]; exact (hn3_old_lpf v hv).2.1)
        ev_leaf := ⟨rfl, h.root_pos, by rw [hst'_nodes, hn3_size], by rw [hst'_nodes, hn3_cur],
          by rw [hst'_leaf, hn, ← h.leafNodes_size]; simp [Array.getD],
          by rw [hst'_ins, hn, ← h.insPoints_size]; simp [Array.getD],
          fun v hv => ⟨by rw [hst'_nodes]; exact (hn3_old_lpf v hv).2.1, by
            simp only [nodeStr_eq_reverse_longestWord]
            rw [longestWord_eq_of_push h c hst'_text hv
              (by rw [hst'_nodes]; exact (hn3_old_lpf v hv).1)
              (by rw [hst'_nodes]; exact (hn3_old_lpf v hv).2.2)]⟩⟩ }
  simpa [hstep_ret, hstep_time] using And.intro hInv hMet

/-- Subcase 2a (`pOpt = some pid`, `q.len = pid.len + 1`): explicit-node attachment preservation
and metrics for `OnlineSTree.stepAux`. -/
theorem stepAux_case2a {st : OnlineSTree α} {T : List α} (h : Inv st T) (c : α) {pid q : ℕ}
    (hpOpt : (loop1 c st.nodes.size (st.text.size + 2)
      (st.nodes.push ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩)
      (some st.last) 0).ret.2.1 = some pid)
    (hlook_st : AVLMap.lookup c (getNode st.nodes pid).trans = some q)
    (hqeq : (getNode st.nodes q).len = (getNode st.nodes pid).len + 1) :
    let res := stepAux st c
    let st' := res.ret.1
    let ev := res.ret.2.1
    let k1 := res.ret.2.2.1
    let k2 := res.ret.2.2.2.1
    let copiedCnt := res.ret.2.2.2.2
    Inv st' (T ++ [c]) ∧ StepMetrics st st' c ev k1 k2 copiedCnt res.time := by
  have hn : st.text.size = T.length := by rw [← h.text_eq]; rfl
  let curInit : STNode α := ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩
  let nodes0 := st.nodes.push curInit
  have hloop1 := loop1_step_spec h c
  dsimp only at hloop1
  generalize hl1_eq :
      loop1 c st.nodes.size (st.text.size + 2) nodes0 (some st.last) 0 = l1 at hloop1 hpOpt ⊢
  rcases hl1_ret : l1.ret with ⟨nodes1, pOpt, k1⟩
  simp only [hl1_ret] at hloop1 hpOpt
  subst hpOpt
  rcases hloop1 with ⟨hn1_size, hn1_cur, hn1_fields, hn1_stop, hn1_none, hn1_pos, hn1_neg,
    hn1_keys, hn1_szinc, hn1_tot, hn1_time⟩
  obtain ⟨hpid_lt, hpid_anc, _⟩ := hn1_stop pid rfl
  have hlook_n1 : AVLMap.lookup c (getNode nodes1 pid).trans = some q := by
    rw [hn1_neg pid hpid_lt c (fun h1 => by have := h1.2.2 pid rfl; omega), hlook_st]
  have hq_lt : q < st.nodes.size := h.trans_lt pid hpid_lt c q hlook_st
  have hpid_walk_q : dawgWalk st.nodes 0 (longestWord st pid ++ [c]) = some q := by
    rw [dawgWalk_append_singleton_of_some (h.longest_mem pid hpid_lt).1, hlook_st]
  have hpid_suf_q : longestWord st pid ++ [c] <:+ longestWord st q :=
    ((h.state_class q hq_lt _).mp hpid_walk_q).1
  have hlw_q : longestWord st q = longestWord st pid ++ [c] :=
    (hpid_suf_q.eq_of_length (by
      simp [h.length_longestWord hpid_lt, h.length_longestWord hq_lt, hqeq])).symm
  have hq_len_le_T : (getNode st.nodes q).len ≤ T.length := h.len_le_length hq_lt
  have hpid_suf_T : longestWord st pid <:+ T := by
    rw [← h.longestWord_last]; exact hpid_anc.longestWord_isSuffix h h.last_lt
  have hpidc_suf_Tc : longestWord st pid ++ [c] <:+ T ++ [c] := isSuffix_append_right hpid_suf_T
  have hpnd_len : (getNode nodes1 pid).len = (getNode st.nodes pid).len :=
    (hn1_fields pid hpid_lt).1
  have hqnd_len : (getNode nodes1 q).len = (getNode st.nodes q).len := (hn1_fields q hq_lt).1
  have hcur_lt1 : st.nodes.size < nodes1.size := by omega
  generalize hnodes2_eq : setNode nodes1 st.nodes.size { curInit with parent := some q } = nodes2
  generalize haCur_eq : (st.text.push c).getD (st.text.size - (getNode nodes1 q).len) c = aCur
  have hac := addChild_spec nodes2 q aCur st.nodes.size
  generalize hac_eq : addChild nodes2 q aCur st.nodes.size = acRes at hac
  generalize hnodes3_eq : acRes.ret = nodes3 at hac
  generalize hst'_eq :
      OnlineSTree.mk nodes3 (st.text.push c) st.nodes.size
        (st.leafNodes.push st.nodes.size) (st.insPoints.push q) = st'
  have hqeq_n1 : (getNode nodes1 q).len = (getNode nodes1 pid).len + 1 := by omega
  have hstep := stepAux_of_loop1_some_attach (hl1_eq.symm ▸ hl1_ret) hlook_n1 hqeq_n1
  have hstep_ret : (stepAux st c).ret = (st', .attach q st.nodes.size, k1, 0, 0) := by
    simpa [curInit, hnodes2_eq, haCur_eq, hac_eq, hnodes3_eq, hst'_eq] using hstep.1
  have hstep_time : (stepAux st c).time =
      1 + l1.time + AVLMap.lookupCost c (getNode nodes1 pid).trans + acRes.time := by
    simpa [curInit, nodes0, hl1_eq, hnodes2_eq, haCur_eq, hac_eq] using hstep.2
  -- Suffix dichotomy & `aCur` character identity:
  have hsuf_dich : ∀ w, w <:+ T ++ [c] →
      (w.length ≤ (getNode st.nodes q).len →
        w <:+ longestWord st q ∧ (endPos T w).Nonempty) ∧
      ((getNode st.nodes q).len < w.length → ¬ (endPos T w).Nonempty) := by
    intro w hws
    constructor
    · intro hle
      have hs : w <:+ longestWord st q := by
        rw [hlw_q]
        exact List.suffix_of_suffix_length_le hws hpidc_suf_Tc
          (by simp [h.length_longestWord hpid_lt]; omega)
      exact ⟨hs, (h.longest_mem q hq_lt).2.nonempty.mono (endPos_subset_of_suffix hs)⟩
    · intro hgt hne
      have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      obtain ⟨u, rfl, hu_suf⟩ := suffix_append_singleton_cases hws hwne
      obtain ⟨v, hv_anc, hv_walk⟩ := (h.isSuffix_iff_dawgWalk_ancestor u).mp hu_suf
      have hv_lt := (hv_anc.len_le h h.last_lt).1
      have hv_len : (getNode st.nodes pid).len < (getNode st.nodes v).len := by
        have hu_le : u.length ≤ (getNode st.nodes v).len := by
          have := ((h.state_class v hv_lt u).mp hv_walk).1.length_le
          rwa [h.length_longestWord hv_lt] at this
        simp only [List.length_append, List.length_singleton] at hgt; omega
      have hv_none := hn1_none v hv_anc (fun p' hp' => by cases Option.some.inj hp'; exact hv_len)
      have hsome := (h.lang (u ++ [c])).mpr hne
      rw [dawgWalk_append_singleton_of_some hv_walk, hv_none] at hsome; simp at hsome
  have haCur_get : (T ++ [c])[T.length - (getNode st.nodes q).len]? = some aCur := by
    have htext' : (st.text.push c).toList = T ++ [c] := by rw [Array.toList_push, h.text_eq]
    have hidx : st.text.size - (getNode nodes1 q).len < (st.text.push c).size := by
      rw [Array.size_push]; omega
    have h1 : aCur = (st.text.push c)[st.text.size - (getNode nodes1 q).len]'hidx := by
      rw [← haCur_eq]; simp only [Array.getD, hidx, ↓reduceDIte]; rfl
    have hidxT : T.length - (getNode st.nodes q).len < (T ++ [c]).length := by simp; omega
    rw [List.getElem?_eq_getElem hidxT, h1]
    congr 1
    have h2 : (st.text.push c).toList[st.text.size - (getNode nodes1 q).len]'(by
        simpa [htext'] using hidx) =
        (st.text.push c)[st.text.size - (getNode nodes1 q).len]'hidx := rfl
    rw [← h2]; simp only [htext', hn, hqnd_len]
  have hcur_cons_not_T : ¬ (endPos T (aCur :: longestWord st q)).Nonempty := by
    have hq_eq_drop : longestWord st q =
        ((T ++ [c]).take (T.length + 1)).drop ((T.length + 1) - (getNode st.nodes q).len) := by
      have h1 := List.suffix_iff_eq_drop.mp (hlw_q.symm ▸ hpidc_suf_Tc)
      have htake : (T ++ [c]).take (T.length + 1) = T ++ [c] := List.take_of_length_le (by simp)
      rw [htake]; simpa [h.length_longestWord hq_lt] using h1
    have hsub : T.length + 1 - (getNode st.nodes q).len - 1 =
        T.length - (getNode st.nodes q).len := by omega
    have hcons := cons_suffix_of_getElem? (by omega) (by simp) hq_eq_drop (hsub ▸ haCur_get)
    have hsuf : aCur :: longestWord st q <:+ T ++ [c] := by
      have htake : (T ++ [c]).take (T.length + 1) = T ++ [c] := List.take_of_length_le (by simp)
      rw [hcons, htake]; exact List.drop_suffix _ _
    exact (hsuf_dich _ hsuf).2 (by simp [h.length_longestWord hq_lt])
  -- Array facts for `nodes2`, `nodes3`, `st'`.
  have hnodes3_def : nodes3 = setNode nodes2 q
      { getNode nodes2 q with
        children := AVLMap.insert aCur st.nodes.size (getNode nodes2 q).children } :=
    hnodes3_eq.symm.trans hac.1
  have hnodes2_size : nodes2.size = st.nodes.size + 1 := by
    rw [← hnodes2_eq, size_setNode, hn1_size]
  have hq_lt2 : q < nodes2.size := by omega
  have hn3_size : nodes3.size = st.nodes.size + 1 := by
    rw [hnodes3_def, size_setNode, hnodes2_size]
  have hst'_nodes : st'.nodes = nodes3 := by rw [← hst'_eq]
  have hst'_text : st'.text = st.text.push c := by rw [← hst'_eq]
  have hst'_last : st'.last = st.nodes.size := by rw [← hst'_eq]
  have hst'_leaf : st'.leafNodes = st.leafNodes.push st.nodes.size := by rw [← hst'_eq]
  have hst'_ins : st'.insPoints = st.insPoints.push q := by rw [← hst'_eq]
  have hq_old_nd : getNode nodes2 q = getNode nodes1 q := by
    rw [← hnodes2_eq]; exact getNode_setNode_ne (by omega : q ≠ st.nodes.size) _
  have hn3_cur : getNode nodes3 st.nodes.size =
    ⟨T.length + 1, some q, T.length + 1, .nil, .nil⟩ := by
    rw [hnodes3_def, getNode_setNode_ne (by omega : st.nodes.size ≠ q), ← hnodes2_eq,
      getNode_setNode_self hcur_lt1]
    simp [curInit, hn]
  have hn3_old_trans : ∀ v < st.nodes.size, (getNode nodes3 v).trans =
    (getNode nodes1 v).trans := by
    intro v hv
    rw [hnodes3_def]
    by_cases hvq : v = q
    · subst hvq; rw [getNode_setNode_self hq_lt2, hq_old_nd]
    · rw [getNode_setNode_ne hvq, ← hnodes2_eq, getNode_setNode_ne (by omega : v ≠ st.nodes.size)]
  have hn3_old_lpf : ∀ v < st.nodes.size,
      (getNode nodes3 v).len = (getNode st.nodes v).len ∧
      (getNode nodes3 v).parent = (getNode st.nodes v).parent ∧
      (getNode nodes3 v).firstEndPos = (getNode st.nodes v).firstEndPos := by
    intro v hv
    have hf := hn1_fields v hv
    rw [hnodes3_def]
    by_cases hvq : v = q
    · subst hvq; rw [getNode_setNode_self hq_lt2, hq_old_nd]; exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
    · rw [getNode_setNode_ne hvq, ← hnodes2_eq, getNode_setNode_ne (by omega : v ≠ st.nodes.size)]
      exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
  -- Master `dawgWalk` characterization for Subcase 2a:
  have hdawg : ∀ w,
      ((endPos T w).Nonempty → dawgWalk nodes3 0 w = dawgWalk st.nodes 0 w) ∧
      (w <:+ T ++ [c] → (getNode st.nodes q).len < w.length →
        dawgWalk nodes3 0 w = some st.nodes.size) ∧
      (¬ (endPos T w).Nonempty → ¬ (w <:+ T ++ [c]) → dawgWalk nodes3 0 w = none) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨fun _ => rfl, fun _ hgt => by simp at hgt, fun hne _ =>
        absurd ⟨0, by simp [endPos_nil]⟩ hne⟩
    | append_singleton u a ih =>
      have hnot_nil : u ++ [a] ≠ [] := by simp
      refine ⟨?_, ?_, ?_⟩
      · intro hne
        have hu_ne : (endPos T u).Nonempty := endPos_nonempty_iff_isInfix.mpr
          ((List.prefix_append u [a]).isInfix.trans (endPos_nonempty_iff_isInfix.mp hne))
        obtain ⟨v, hv_walk⟩ := Option.isSome_iff_exists.mp ((h.lang u).mpr hu_ne)
        have hv_lt := h.dawgWalk_lt h.root_pos hv_walk
        rw [dawgWalk_append_singleton_of_some ((ih.1 hu_ne).trans hv_walk),
          dawgWalk_append_singleton_of_some hv_walk, hn3_old_trans v hv_lt]
        apply hn1_neg v hv_lt a
        rintro ⟨rfl, hva, hall⟩
        have hv_none := hn1_none v hva hall
        have hsome := (h.lang (u ++ [a])).mpr hne
        rw [dawgWalk_append_singleton_of_some hv_walk, hv_none] at hsome; simp at hsome
      · intro hsuf hgt
        obtain ⟨u', heq, hu'_suf⟩ := suffix_append_singleton_cases hsuf hnot_nil
        have hu_eq : u = u' ∧ a = c :=
          ⟨List.append_inj_left' heq (by simp), by simpa using List.append_inj_right' heq (by simp)⟩
        rcases hu_eq with ⟨rfl, rfl⟩
        have hu_ne : (endPos T u).Nonempty :=
          ⟨T.length, mem_endPos_iff.mpr ⟨le_rfl, by rwa [List.take_length]⟩⟩
        obtain ⟨v, hv_anc, hv_walk⟩ := (h.isSuffix_iff_dawgWalk_ancestor u).mp hu'_suf
        have hv_lt := (hv_anc.len_le h h.last_lt).1
        have hv_len : (getNode st.nodes pid).len < (getNode st.nodes v).len := by
          have hu_le : u.length ≤ (getNode st.nodes v).len := by
            have := ((h.state_class v hv_lt u).mp hv_walk).1.length_le
            rwa [h.length_longestWord hv_lt] at this
          simp only [List.length_append, List.length_singleton] at hgt; omega
        rw [dawgWalk_append_singleton_of_some ((ih.1 hu_ne).trans hv_walk), hn3_old_trans v hv_lt]
        exact hn1_pos v hv_lt hv_anc (fun p' hp' => by cases Option.some.inj hp'; exact hv_len)
      · intro hnot_T hnot_suf
        by_cases hu_T : (endPos T u).Nonempty
        · obtain ⟨v, hv_walk⟩ := Option.isSome_iff_exists.mp ((h.lang u).mpr hu_T)
          have hv_lt := h.dawgWalk_lt h.root_pos hv_walk
          rw [dawgWalk_append_singleton_of_some ((ih.1 hu_T).trans hv_walk), hn3_old_trans v hv_lt]
          have hneg : ¬ (a = c ∧ IsAncestor st.nodes v st.last ∧
              ∀ p', some pid = some p' →
                (getNode st.nodes p').len < (getNode st.nodes v).len) := by
            rintro ⟨rfl, hva, _⟩
            exact hnot_suf
              (isSuffix_append_right ((h.isSuffix_iff_dawgWalk_ancestor u).mpr ⟨v, hva, hv_walk⟩))
          rw [hn1_neg v hv_lt a hneg]
          cases hl : AVLMap.lookup a (getNode st.nodes v).trans with
          | none => rfl
          | some z =>
            exfalso; apply hnot_T; apply (h.lang (u ++ [a])).mp
            rw [dawgWalk_append_singleton_of_some hv_walk, hl]; simp
        · by_cases hu_suf : u <:+ T ++ [c]
          · have hu_gt : (getNode st.nodes q).len < u.length := by
              by_contra hle; exact hu_T ((hsuf_dich u hu_suf).1 (by omega)).2
            rw [dawgWalk_append_singleton_of_some (ih.2.1 hu_suf hu_gt), hn3_cur]; rfl
          · exact dawgWalk_append_singleton_of_none (ih.2.2 hu_T hu_suf)
  -- Apply `inv_of_attach_spec`!
  have hInv : Inv st' (T ++ [c]) := by
    apply inv_of_attach_spec h c hq_lt hst'_text (by rw [hst'_nodes, hn3_size]) hst'_last
      hst'_leaf (by rw [hst'_ins, Array.size_push]) (by rw [hst'_nodes, hn3_cur])
      (by simpa [hst'_nodes] using hn3_old_lpf) (hlw_q.symm ▸ hpidc_suf_Tc)
    · -- valid_maps
      intro v hv; rw [hst'_nodes] at hv ⊢; rw [hn3_size] at hv
      by_cases hvc : v = st.nodes.size
      · subst hvc; rw [hn3_cur]; exact ⟨AVLMap.valid_nil, AVLMap.valid_nil⟩
      · have hv_lt : v < st.nodes.size := by omega
        rw [hn3_old_trans v hv_lt]
        refine ⟨(hn1_fields v hv_lt).2.2.2.2, ?_⟩
        rw [hnodes3_def]
        by_cases hvq : v = q
        · subst v; rw [getNode_setNode_self hq_lt2, hq_old_nd, (hn1_fields q hq_lt).2.2.2.1]
          exact AVLMap.valid_insert (h.valid_maps q hq_lt).2 aCur st.nodes.size
        · rw [getNode_setNode_ne hvq, ← hnodes2_eq, getNode_setNode_ne hvc,
            (hn1_fields v hv_lt).2.2.2.1]
          exact (h.valid_maps v hv_lt).2
    · -- trans_lt
      intro v hv a u hl; rw [hst'_nodes] at hv hl ⊢; rw [hn3_size] at hv ⊢
      by_cases hvc : v = st.nodes.size
      · subst hvc; rw [hn3_cur] at hl; simp at hl
      · have hv_lt : v < st.nodes.size := by omega
        rw [hn3_old_trans v hv_lt] at hl
        by_cases hcond : a = c ∧ IsAncestor st.nodes v st.last ∧
            ∀ p', some pid = some p' → (getNode st.nodes p').len < (getNode st.nodes v).len
        · rcases hcond with ⟨rfl, hva, hall⟩
          rw [hn1_pos v hv_lt hva hall] at hl; cases Option.some.inj hl; omega
        · rw [hn1_neg v hv_lt a hcond] at hl
          have := h.trans_lt v hv_lt a u hl; omega
    · -- trans_keys_mem
      intro v hv a ha; rw [hst'_nodes] at hv ha; rw [hn3_size] at hv
      by_cases hvc : v = st.nodes.size
      · subst hvc; rw [hn3_cur] at ha; simp at ha
      · have hv_lt : v < st.nodes.size := by omega
        rw [hn3_old_trans v hv_lt] at ha
        rcases hn1_keys v hv_lt a ha with rfl | hmem
        · simp
        · exact List.mem_append_left [c] hmem
    · -- children_keys_mem
      intro v hv a ha; rw [hst'_nodes] at hv ha; rw [hn3_size] at hv
      by_cases hvc : v = st.nodes.size
      · subst hvc; rw [hn3_cur] at ha; simp at ha
      · have hv_lt : v < st.nodes.size := by omega
        rw [hnodes3_def] at ha
        by_cases hvq : v = q
        · subst v
          rw [getNode_setNode_self hq_lt2, hq_old_nd, (hn1_fields q hq_lt).2.2.2.1] at ha
          have hvalq := (h.valid_maps q hq_lt).2
          have hsome := (AVLMap.lookup_isSome_iff_mem_keys
            (AVLMap.valid_insert hvalq aCur st.nodes.size) a).mpr ha
          rw [AVLMap.lookup_insert hvalq aCur st.nodes.size a] at hsome
          by_cases haa : a = aCur
          · subst haa; exact List.mem_of_getElem? haCur_get
          · simp only [haa, ↓reduceIte] at hsome
            exact List.mem_append_left [c] (h.children_keys_mem q hq_lt a
              ((AVLMap.lookup_isSome_iff_mem_keys hvalq a).mp hsome))
        · rw [getNode_setNode_ne hvq, ← hnodes2_eq, getNode_setNode_ne hvc,
            (hn1_fields v hv_lt).2.2.2.1] at ha
          exact List.mem_append_left [c] (h.children_keys_mem v hv_lt a ha)
    · -- children_spec
      intro u hu a v; rw [hst'_nodes] at hu ⊢; rw [hn3_size] at hu ⊢
      by_cases huc : u = st.nodes.size
      · subst huc; rw [hn3_cur]
        simp only [AVLMap.lookup_nil, reduceCtorEq, false_iff, not_and]
        intro hv hpar
        by_cases hvc : v = st.nodes.size
        · subst hvc; rw [hn3_cur] at hpar; have := Option.some.inj hpar; omega
        · have hv_lt : v < st.nodes.size := by omega
          rw [(hn3_old_lpf v hv_lt).2.1] at hpar
          have := ((h.parent_wf v hv_lt).2 st.nodes.size hpar).1; omega
      · have hu_lt : u < st.nodes.size := by omega
        by_cases huq : u = q
        · subst u
          have hq_ch : (getNode nodes3 q).children =
              AVLMap.insert aCur st.nodes.size (getNode st.nodes q).children := by
            rw [hnodes3_def, getNode_setNode_self hq_lt2, hq_old_nd, (hn1_fields q hq_lt).2.2.2.1]
          rw [hq_ch, AVLMap.lookup_insert (h.valid_maps q hq_lt).2 aCur st.nodes.size a]
          have hq_len3 : (getNode nodes3 q).len = (getNode st.nodes q).len :=
            (hn3_old_lpf q hq_lt).1
          by_cases haa : a = aCur
          · subst haa
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              refine ⟨by omega, by rw [hn3_cur], ?_⟩
              rw [hn3_cur, hq_len3]
              have hsub : T.length + 1 - (getNode st.nodes q).len - 1 =
                  T.length - (getNode st.nodes q).len := by omega
              simpa only [hsub] using haCur_get
            · rintro ⟨hv, hpar, hchar⟩
              by_cases hvc : v = st.nodes.size
              · exact hvc.symm
              · exfalso
                have hv_lt : v < st.nodes.size := by omega
                obtain ⟨_, hpv, hev⟩ := hn3_old_lpf v hv_lt
                rw [hpv] at hpar; rw [hev, hq_len3] at hchar
                have hbv := h.bounds v hv_lt; have hlt := ((h.parent_wf v hv_lt).2 q hpar).2
                rw [List.getElem?_append_left (by omega)] at hchar
                have hsuf_v := h.child_cons_isSuffix hq_lt hv_lt hpar hchar
                exact hcur_cons_not_T
                  ((h.longest_mem v hv_lt).2.nonempty.mono (endPos_subset_of_suffix hsuf_v))
          · simp only [haa, ↓reduceIte, h.children_spec q hq_lt a v]
            constructor
            · rintro ⟨hv_lt, hpv, hchar⟩
              refine ⟨by omega, by rw [(hn3_old_lpf v hv_lt).2.1]; exact hpv, ?_⟩
              rw [(hn3_old_lpf v hv_lt).2.2, hq_len3]
              have hbv := h.bounds v hv_lt; have hlt := ((h.parent_wf v hv_lt).2 q hpv).2
              rw [List.getElem?_append_left (by omega)]; exact hchar
            · rintro ⟨hv, hpar, hchar⟩
              have hvc : v ≠ st.nodes.size := by
                intro hEq; subst hEq; rw [hn3_cur, hq_len3] at hchar
                have hsub : T.length + 1 - (getNode st.nodes q).len - 1 =
                    T.length - (getNode st.nodes q).len := by omega
                have h1 : (T ++ [c])[T.length - (getNode st.nodes q).len]? = some a := by
                  simpa only [hsub] using hchar
                rw [haCur_get] at h1; exact haa (Option.some.inj h1).symm
              have hv_lt : v < st.nodes.size := by omega
              obtain ⟨_, hpv, hev⟩ := hn3_old_lpf v hv_lt
              rw [hpv] at hpar; rw [hev, hq_len3] at hchar
              have hbv := h.bounds v hv_lt; have hlt := ((h.parent_wf v hv_lt).2 q hpar).2
              rw [List.getElem?_append_left (by omega)] at hchar
              exact ⟨hv_lt, hpar, hchar⟩
        · have hu_ch : (getNode nodes3 u).children = (getNode st.nodes u).children := by
            rw [hnodes3_def, getNode_setNode_ne huq, ← hnodes2_eq, getNode_setNode_ne huc,
              (hn1_fields u hu_lt).2.2.2.1]
          simpa [hn3_size] using children_spec_of_unchanged h c hu_lt (by omega) hu_ch
            (hn3_old_lpf u hu_lt).1
            (fun w hw1 hw2 hpar => by
              have hwe : w = st.nodes.size := by omega
              subst hwe; rw [hn3_cur] at hpar; exact huq (Option.some.inj hpar).symm)
            (fun w hw => by rw [(hn3_old_lpf w hw).2.1])
            (fun w hw => (hn3_old_lpf w hw).2.2) a v
    · exact fun w hws hle => ((hsuf_dich w hws).1 hle).2
    · intro w₁ w₂ h1T h2T heq
      have hT_iff : ∀ w, (endPos T w).Nonempty →
          (w <:+ T ++ [c] ↔ endPos T (longestWord st q) ⊆ endPos T w) := by
        intro w hw
        constructor
        · intro hws
          have hle : w.length ≤ (getNode st.nodes q).len := by
            by_contra hgt; exact (hsuf_dich w hws).2 (by omega) hw
          exact endPos_subset_of_suffix ((hsuf_dich w hws).1 hle).1
        · intro hsub
          obtain ⟨k, hk⟩ := (h.longest_mem q hq_lt).2.nonempty
          rcases suffix_or_suffix_of_endPos_inter hk (hsub hk) with hq_w | hw_q
          · have heq_q := Finset.Subset.antisymm (endPos_subset_of_suffix hq_w) hsub
            have hlen := (isEndPosMaximal_iff_longest.mp (h.longest_mem q hq_lt).2).2 w heq_q
            have hweq := hq_w.eq_of_length (le_antisymm hq_w.length_le hlen)
            exact hweq ▸ (hlw_q.symm ▸ hpidc_suf_Tc)
          · exact hw_q.trans (hlw_q.symm ▸ hpidc_suf_Tc)
      rw [hT_iff w₁ h1T, hT_iff w₂ h2T, heq]
    · simpa [hst'_nodes] using hdawg
  -- Build `StepMetrics` for Subcase 2a.
  have hMet : StepMetrics st st' c (.attach q st.nodes.size) k1 0 0
      (1 + l1.time + AVLMap.lookupCost c (getNode nodes1 pid).trans + acRes.time) := by
    have htot3 : totalTrans nodes3 = totalTrans st.nodes + k1 := by
      have ht2 : totalTrans nodes2 = totalTrans nodes1 := by
        have h1 : totalTrans nodes2 + (getNode nodes1 st.nodes.size).trans.size =
            totalTrans nodes1 + ({ curInit with parent := some q }).trans.size := by
          rw [← hnodes2_eq]; exact totalTrans_setNode hcur_lt1 _
        rw [hn1_cur] at h1; simp [curInit] at h1; omega
      have ht3 : totalTrans nodes3 = totalTrans nodes2 := by
        have h1 : totalTrans nodes3 + (getNode nodes2 q).trans.size =
            totalTrans nodes2 + ({ getNode nodes2 q with
              children := AVLMap.insert aCur st.nodes.size
                (getNode nodes2 q).children }).trans.size := by
          rw [hnodes3_def]; exact totalTrans_setNode hq_lt2 _
        simp only at h1; omega
      omega
    have htime3 : 1 + l1.time + AVLMap.lookupCost c (getNode nodes1 pid).trans + acRes.time ≤
        (k1 + 0 + 4) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) + 4 * 0 + 20 := by
      have hpnd_cost : AVLMap.lookupCost c (getNode nodes1 pid).trans ≤
          2 * Nat.log 2 (maxOutDeg st.nodes + 2) + 1 := by
        have h1 := AVLMap.lookupCost_le (hn1_fields pid hpid_lt).2.2.2.2 c
        have h2 := hn1_szinc pid hpid_lt
        have h3 := (trans_size_le_maxOutDeg hpid_lt).1
        have h4 : Nat.log 2 ((getNode nodes1 pid).trans.size + 1) ≤
            Nat.log 2 (maxOutDeg st.nodes + 2) := Nat.log_mono_right (by omega)
        omega
      have hac_cost : acRes.time ≤ 2 * Nat.log 2 (maxOutDeg st.nodes + 2) + 2 := by
        rw [hac.2, hq_old_nd, (hn1_fields q hq_lt).2.2.2.1]
        have h1 := AVLMap.insertCost_le (h.valid_maps q hq_lt).2 aCur
        have h2 := (trans_size_le_maxOutDeg hq_lt).2
        have h3 : Nat.log 2 ((getNode st.nodes q).children.size + 1) ≤
            Nat.log 2 (maxOutDeg st.nodes + 2) := Nat.log_mono_right (by omega)
        omega
      have hlog_mono : Nat.log 2 (maxOutDeg st.nodes + 1) ≤
          Nat.log 2 (maxOutDeg st.nodes + 2) := Nat.log_mono_right (by omega)
      have h1 : l1.time ≤ (k1 + 1) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) :=
        hn1_time.trans (Nat.mul_le_mul_left _ (by omega))
      have h2 : (k1 + 0 + 4) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) =
          (k1 + 1) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) +
          3 * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 5) := by
        rw [← Nat.add_mul]
      omega
    refine
      { nodes_le := by rw [hst'_nodes, hn3_size]; omega
        totalTrans_eq := by rw [hst'_nodes, htot3]; omega
        time_le := htime3
        parent_summary := StepParentSummary.explicitAttach pid q rfl hpid_lt hq_lt hpid_anc
          hlook_st hlw_q (by rw [hst'_nodes, hst'_last, hn3_cur])
          (fun v hv => by rw [hst'_nodes]; exact (hn3_old_lpf v hv).2.1)
        ev_leaf := ⟨rfl, hq_lt, by rw [hst'_nodes, hn3_size], by rw [hst'_nodes, hn3_cur],
          by rw [hst'_leaf, hn, ← h.leafNodes_size]; simp [Array.getD],
          by rw [hst'_ins, hn, ← h.insPoints_size]; simp [Array.getD],
          fun v hv => ⟨by rw [hst'_nodes]; exact (hn3_old_lpf v hv).2.1, by
            simp only [nodeStr_eq_reverse_longestWord]
            rw [longestWord_eq_of_push h c hst'_text hv
              (by rw [hst'_nodes]; exact (hn3_old_lpf v hv).1)
              (by rw [hst'_nodes]; exact (hn3_old_lpf v hv).2.2)]⟩⟩ }
  simpa [hstep_ret, hstep_time] using And.intro hInv hMet

end Case1And2a

end OnlineSTree

end Papers.arxiv_2607_00612
