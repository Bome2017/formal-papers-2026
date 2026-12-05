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

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2607_00612.SuffixTreeSpec

import Mathlib.Data.List.Infix

/-!
# Combinatorial Specification of the Link-Cut Suffix Tree (`LCST`)

This module formalizes the recursive edge-type specification of the link-cut suffix tree `LCST(T)`
and proves Lemma 2 (`lem:lcst_solid_path_lastpos`), Corollary 1 (`cor:lcst_edge_lastpos`),
Lemma 3 (`lem:lcst_Di_lastpos_change`), and Corollary 2 (`cor:lcst_Di_second_rightmost`) of
Shibata et al., *Online computation of maximal closed substrings* (`arXiv:2607.00612`,
Section 3.2).

## Main definitions

* `Papers.arxiv_2607_00612.lcstPreExposeIsSolid`, `lcstIsSolid`: recursive solid/dashed edge
  classification of `LCST(T_i)` following Steps 1–3 (`main.tex:213-226`).
* `Papers.arxiv_2607_00612.OnSolidPathToLeaf`: vertex `v` lies on the solid path ending at
  leaf `ℓ_j` in `LCST(T_i)`.
* `Papers.arxiv_2607_00612.IsInDi`: edge `(u, v)` is in `D_i`, the set of edges converted from
  dashed to solid during Step 3 (`main.tex:226`).
* `Papers.arxiv_2607_00612.MemBi`: string `b` belongs to `ℬ_i = { str(u)^R | (u, v) ∈ D_i }`
  (`main.tex:280`).
* `Papers.arxiv_2607_00612.DiTuple`, `secondRightmostFromDi`: executable `TimeM`-instrumented
  `O(|D_i|)` algorithm computing `lastPos_{T_{i-1}}(T_i[j..i])` from the `D_i` tuple list.

## Main results

* `Papers.arxiv_2607_00612.lcst_edge_lastpos`: Corollary 1 (`cor:lcst_edge_lastpos`) — an edge
  `(u, v)` of `LCST(T_i)` is solid iff `lastPos_{T_i}(u) = lastPos_{T_i}(v)`.
* `Papers.arxiv_2607_00612.lcst_solid_path_lastpos`: Lemma 2 (`lem:lcst_solid_path_lastpos`) —
  the solid path ending at leaf `ℓ_j` consists exactly of vertices `v` with `lastPos_{T_i}(v) = j`.
* `Papers.arxiv_2607_00612.lcst_Di_lastpos_change`: Lemma 3 (`lem:lcst_Di_lastpos_change`) —
  characterization of `ℬ_i` via changes of `lastPos_{T_{i-1}}` along suffixes of `T_i`.
* `Papers.arxiv_2607_00612.secondRightmostFromDi_correct` and
  `secondRightmostFromDi_time_le`: Corollary 2 (`cor:lcst_Di_second_rightmost`).

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean

section TreeStepStructure

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- Every non-root explicit node of `STree(T_0)` (`T_0 = [$]`) is `ℓ_0 = [$]`. -/
theorem isExplicitNode_zero_iff {T : List α} (hS : HasLeadingSentinel T) (x : List α) :
    IsExplicitNode (prefixOf T 0) x ↔ x = [] ∨ x = leafStr T 0 := by
  classical
  have hpos := hS.length_pos
  have hS0 := hS.prefixOf 0
  have hlen0 : (prefixOf T 0).length = 1 := length_prefixOf hpos
  constructor
  · intro hx
    have hmax := (isExplicitNode_iff_isEndPosMaximal hS0).mp hx
    obtain ⟨k, hk⟩ := hmax.1
    obtain ⟨hk_le, hsuf⟩ := mem_endPos_iff.mp hk
    have hxlen : x.length ≤ 1 := by
      have := hsuf.length_le
      rw [List.length_reverse, List.length_take] at this
      omega
    rcases eq_or_ne x [] with rfl | hne
    · exact Or.inl rfl
    · right
      have hx1 : x.length = 1 := by
        have := List.length_pos_of_ne_nil hne; omega
      have hk1 : k = 1 := by
        have := hsuf.length_le
        rw [List.length_reverse, List.length_take] at this
        omega
      subst hk1
      have htake1 : (prefixOf T 0).take 1 = prefixOf T 0 := List.take_of_length_le (by omega)
      rw [htake1] at hsuf
      have heq : x.reverse = prefixOf T 0 := hsuf.eq_of_length (by simp [hx1, hlen0])
      rw [leafStr_eq_reverse_prefixOf, ← heq, List.reverse_reverse]
  · rintro (rfl | rfl)
    · exact isExplicitNode_nil _
    · have h1 := isExplicitNode_leaf (T := prefixOf T 0) (i := 0) (by omega)
      simpa [leafStr_prefixOf le_rfl] using h1

/-- Exact step relation for edges of `STree(T_{i+1})` compared to `STree(T_i)`.
If `u_{i+1}` was already explicit in `STree(T_i)`, the only new edge is `(u_{i+1}, ℓ_{i+1})`.
If `u_{i+1}` was implicit on edge `(x, y)` of `STree(T_i)`, then `(x, y)` is split into
`(x, u_{i+1})` and `(u_{i+1}, y)`, and `(u_{i+1}, ℓ_{i+1})` is added. -/
theorem stree_edge_step_cases {T : List α} (hS : HasLeadingSentinel T) {i : ℕ}
    (hiT : i + 1 < T.length) {u v : List α} (he : IsSTreeEdge (prefixOf T (i + 1)) u v) :
    (u = insertionPointStr T (i + 1) ∧ v = leafStr T (i + 1)) ∨
    (¬ IsExplicitNode (prefixOf T i) (insertionPointStr T (i + 1)) ∧
      u = insertionPointStr T (i + 1) ∧
      ∃ x, IsSTreeEdge (prefixOf T i) x v ∧ x <+: u ∧ x.length < u.length) ∨
    (¬ IsExplicitNode (prefixOf T i) (insertionPointStr T (i + 1)) ∧
      v = insertionPointStr T (i + 1) ∧
      ∃ y, IsSTreeEdge (prefixOf T i) u y ∧ v <+: y ∧ v.length < y.length) ∨
    IsSTreeEdge (prefixOf T i) u v := by
  have hSprev := hS.prefixOf i
  have hSnext := hS.prefixOf (i + 1)
  have hstep := isExplicitNode_step_iff hS (Nat.succ_pos i) hiT
  set uNew := insertionPointStr T (i + 1)
  set leafNew := leafStr T (i + 1)
  have hleaf_ne_prev : ¬ IsExplicitNode (prefixOf T i) leafNew := by
    intro hexp
    have hmax := (isExplicitNode_iff_isEndPosMaximal hSprev).mp hexp
    obtain ⟨k, hk⟩ := hmax.1
    obtain ⟨hk_le, hsuf⟩ := mem_endPos_iff.mp hk
    have h1 := hsuf.length_le
    rw [List.length_reverse, List.length_take] at h1
    have hllen : leafNew.length = i + 2 := by
      simp only [leafNew, length_leafStr hiT]
    have hplen : (prefixOf T i).length = i + 1 := length_prefixOf (by omega)
    omega
  have hu_ne_leaf : u ≠ leafNew := by
    intro heq
    subst heq
    have hve := he.dst_explicit
    have hmax := (isExplicitNode_iff_isEndPosMaximal hSnext).mp hve
    have hpref : leafNew <+: v := he.isPrefix
    have hlt : leafNew.length < v.length := he.len_lt
    obtain ⟨k, hk⟩ := hmax.1
    obtain ⟨hk_le, hsuf⟩ := mem_endPos_iff.mp hk
    have hvlen : v.length ≤ i + 2 := by
      have h1 := hsuf.length_le
      rw [List.length_reverse, List.length_take, length_prefixOf hiT] at h1
      omega
    have hllen : leafNew.length = i + 2 := by
      simp only [leafNew, length_leafStr hiT]
    omega
  by_cases hv_leaf : v = leafNew
  · subst hv_leaf
    left
    have hEdgeLeaf : IsSTreeEdge (prefixOf T (i + 1)) uNew leafNew :=
      isSTreeEdge_insertionPoint_leaf hS (Nat.succ_pos i) hiT
    obtain ⟨p, _, hpuniq⟩ := existsUnique_streeParent he.dst_explicit (by
      intro hnil
      have h1 := congrArg List.length hnil
      simp only [leafNew, length_leafStr hiT,
        List.length_nil] at h1
      omega)
    have h1 : u = p := hpuniq u he
    have h2 : uNew = p := hpuniq uNew hEdgeLeaf
    exact ⟨h1.trans h2.symm, rfl⟩
  · by_cases hv_uNew : v = uNew
    · subst hv_uNew
      by_cases huNew_prev : IsExplicitNode (prefixOf T i) uNew
      · right; right; right
        have hu_prev : IsExplicitNode (prefixOf T i) u := by
          rcases (hstep u).mp he.src_explicit with hp | heq | heq
          · exact hp
          · have := he.len_lt; rw [heq] at this; omega
          · exact absurd heq hu_ne_leaf
        refine ⟨hu_prev, huNew_prev, he.isPrefix, he.len_lt, fun w hw huw hwv => ?_⟩
        exact he.minimal w ((hstep w).mpr (Or.inl hw)) huw hwv
      · right; right; left
        refine ⟨huNew_prev, rfl, ?_⟩
        have huNew_occ : (endPos (prefixOf T i) uNew.reverse).Nonempty :=
          insertionPointStr_occurs_prev (Nat.succ_pos i) hiT
        obtain ⟨y, ⟨hy_exp, huy, hymin⟩, _⟩ := existsUnique_lowerEndpoint hSprev huNew_occ
        have huy_lt : uNew.length < y.length := by
          rcases lt_or_eq_of_le huy.length_le with hlt | heq
          · exact hlt
          · exfalso
            have hy_eq : uNew = y := huy.eq_of_length heq
            exact huNew_prev (hy_eq ▸ hy_exp)
        have hu_prev : IsExplicitNode (prefixOf T i) u := by
          rcases (hstep u).mp he.src_explicit with hp | heq | heq
          · exact hp
          · have := he.len_lt; rw [heq] at this; omega
          · exact absurd heq hu_ne_leaf
        refine ⟨y, ⟨hu_prev, hy_exp, he.isPrefix.trans huy,
          lt_trans he.len_lt huy_lt, fun w hw huw hwy => ?_⟩, huy, huy_lt⟩
        have hcmp : w <+: uNew ∨ uNew <+: w := by
          have hw_eq := List.prefix_iff_eq_take.mp hwy
          have hu_eq := List.prefix_iff_eq_take.mp huy
          rcases le_total w.length uNew.length with hle | hle
          · left
            rw [hw_eq, hu_eq]
            have : y.take w.length = (y.take uNew.length).take w.length := by
              rw [List.take_take, Nat.min_eq_left hle]
            rw [this]
            exact List.take_prefix _ _
          · right
            rw [hw_eq, hu_eq]
            have : y.take uNew.length = (y.take w.length).take uNew.length := by
              rw [List.take_take, Nat.min_eq_left hle]
            rw [this]
            exact List.take_prefix _ _
        rcases hcmp with hwu | huw'
        · rcases he.minimal w ((hstep w).mpr (Or.inl hw)) huw hwu with rfl | rfl
          · exact Or.inl rfl
          · exact absurd hw huNew_prev
        · right
          have hyv : y <+: w := hymin w hw huw'
          exact hwy.eq_of_length (le_antisymm hwy.length_le hyv.length_le)
    · have hv_prev : IsExplicitNode (prefixOf T i) v := by
        rcases (hstep v).mp he.dst_explicit with hp | heq | heq
        · exact hp
        · exact absurd heq hv_uNew
        · exact absurd heq hv_leaf
      by_cases hu_prev : IsExplicitNode (prefixOf T i) u
      · right; right; right
        refine ⟨hu_prev, hv_prev, he.isPrefix, he.len_lt, fun w hw huw hwv => ?_⟩
        exact he.minimal w ((hstep w).mpr (Or.inl hw)) huw hwv
      · have hu_eq : u = uNew := by
          rcases (hstep u).mp he.src_explicit with hp | heq | heq
          · exact absurd hp hu_prev
          · exact heq
          · exact absurd heq hu_ne_leaf
        subst hu_eq
        right; left
        refine ⟨hu_prev, rfl, ?_⟩
        have hvne : v ≠ [] := by
          intro hnil; subst hnil
          have := he.len_lt; simp at this
        obtain ⟨x, hxedge, _⟩ := existsUnique_streeParent hv_prev hvne
        have hcmp : x <+: uNew ∨ uNew <+: x := by
          have hx_eq := List.prefix_iff_eq_take.mp hxedge.isPrefix
          have hu_eq := List.prefix_iff_eq_take.mp he.isPrefix
          rcases le_total x.length uNew.length with hle | hle
          · left
            rw [hx_eq, hu_eq]
            have : v.take x.length = (v.take uNew.length).take x.length := by
              rw [List.take_take, Nat.min_eq_left hle]
            rw [this]
            exact List.take_prefix _ _
          · right
            rw [hx_eq, hu_eq]
            have : v.take uNew.length = (v.take x.length).take uNew.length := by
              rw [List.take_take, Nat.min_eq_left hle]
            rw [this]
            exact List.take_prefix _ _
        rcases hcmp with hxu | hux
        · have hxlt : x.length < uNew.length := by
            rcases lt_or_eq_of_le hxu.length_le with hlt | heq
            · exact hlt
            · exfalso
              have hx_eq_u : x = uNew := hxu.eq_of_length heq
              exact hu_prev (hx_eq_u ▸ hxedge.src_explicit)
          exact ⟨x, hxedge, hxu, hxlt⟩
        · exfalso
          rcases he.minimal x ((hstep x).mpr (Or.inl hxedge.src_explicit)) hux hxedge.isPrefix with
            h1 | h2
          · exact hu_prev (h1 ▸ hxedge.src_explicit)
          · have := hxedge.len_lt; rw [h2] at this; omega

/-- `nodeLastPos` update rule (`main.tex:262-265`):
when appending `T[i+1]`, `lastPos_{T_{i+1}}(v) = i + 1` if `v` lies on the root-to-`ℓ_{i+1}` path
(`v <+: leafStr T (i + 1)`), and otherwise `lastPos_{T_{i+1}}(v) = lastPos_{T_i}(v)`. -/
theorem nodeLastPos_step_of_prefix {T v : List α} {i : ℕ} (hiT : i + 1 < T.length)
    (hpref : v <+: leafStr T (i + 1)) :
    nodeLastPos (prefixOf T (i + 1)) v = some (i + 1) := by
  rw [nodeLastPos_eq_lastPos_reverse]
  rw [lastPos_eq_some_iff]
  have hlen : (prefixOf T (i + 1)).length = i + 2 := length_prefixOf hiT
  have hsuf : v.reverse <:+ prefixOf (prefixOf T (i + 1)) (i + 1) := by
    have h1 : v.reverse <:+ prefixOf T (i + 1) := by
      have := List.reverse_suffix.mpr hpref
      simpa [leafStr_eq_reverse_prefixOf] using this
    simpa [prefixOf, List.take_take] using h1
  refine ⟨by omega, hsuf, fun j' hj' _ => by omega⟩

theorem nodeLastPos_step_of_not_prefix {T v : List α} {i : ℕ} (hiT : i + 1 < T.length)
    (hnot : ¬ (v <+: leafStr T (i + 1))) :
    nodeLastPos (prefixOf T (i + 1)) v = nodeLastPos (prefixOf T i) v := by
  have hlen1 : (prefixOf T (i + 1)).length = i + 2 := length_prefixOf hiT
  have hlen0 : (prefixOf T i).length = i + 1 := length_prefixOf (by omega)
  have hnot_suf : ¬ (v.reverse <:+ prefixOf T (i + 1)) := by
    intro hsuf
    apply hnot
    rw [leafStr_prefix_iff_reverse_suffix]
    exact hsuf
  have hocc_eq : occEndPositions (prefixOf T (i + 1)) v.reverse =
      occEndPositions (prefixOf T i) v.reverse := by
    ext j
    simp only [mem_occEndPositions_iff, hlen1, hlen0]
    by_cases hj : j = i + 1
    · subst hj
      have htake : prefixOf (prefixOf T (i + 1)) (i + 1) = prefixOf T (i + 1) := by
        simp [prefixOf, List.take_take]
      simp [htake, hnot_suf]
    · have hlt : j < i + 2 ↔ j < i + 1 := by omega
      rw [hlt]
      refine and_congr_right fun hj' => ?_
      have htake1 : prefixOf (prefixOf T (i + 1)) j = prefixOf T j := by
        simp only [prefixOf, List.take_take]
        congr 1; omega
      have htake0 : prefixOf (prefixOf T i) j = prefixOf T j := by
        simp only [prefixOf, List.take_take]
        congr 1; omega
      rw [htake1, htake0]
  cases h : nodeLastPos (prefixOf T i) v with
  | none =>
    simp only [nodeLastPos_eq_lastPos_reverse] at h ⊢
    rw [lastPos_eq_none_iff] at h ⊢
    rwa [hocc_eq]
  | some j =>
    simp only [nodeLastPos_eq_lastPos_reverse] at h ⊢
    obtain ⟨hj, hsuf, hmax⟩ := lastPos_eq_some_iff.mp h
    rw [lastPos_eq_some_iff]
    have hmem : j ∈ occEndPositions (prefixOf T (i + 1)) v.reverse := by
      rw [hocc_eq]
      exact mem_occEndPositions_iff.mpr ⟨hj, hsuf⟩
    obtain ⟨hj1, hsuf1⟩ := mem_occEndPositions_iff.mp hmem
    refine ⟨hj1, hsuf1, fun j' hj' hsuf' => ?_⟩
    have hmem' : j' ∈ occEndPositions (prefixOf T i) v.reverse := by
      rw [← hocc_eq]
      exact mem_occEndPositions_iff.mpr ⟨hj', hsuf'⟩
    obtain ⟨hj'0, hsuf'0⟩ := mem_occEndPositions_iff.mp hmem'
    exact hmax j' hj'0 hsuf'0

end TreeStepStructure

section RecursiveLCST

variable {α : Type*} [DecidableEq α]

/-- Recursive edge-type predicate of `LCST(T_i)` (`main.tex:213-226`):
`lcstIsSolid T i u v` holds when `(u, v)` is a solid edge in `LCST(T_i)`.
Simultaneously `lcstPreExposeIsSolid T i u v` records edge types after Steps 1–2 and before
Step 3 (expose `ℓ_i`). -/
@[expose] noncomputable def lcstIsSolid (T : List α) : ℕ → List α → List α → Prop
  | 0, _, _ => True
  | i + 1, u, v =>
    if v <+: leafStr T (i + 1) then True
    else if u <+: leafStr T (i + 1) then False
    else lcstIsSolid T i u v

/-- Edge type immediately before Step 3 (expose `ℓ_{i+1}`) in the update from `LCST(T_i)` to
`LCST(T_{i+1})` (`main.tex:217-223`):
- Step 1: if `u_{i+1}` splits edge `(x, y)` of `LCST(T_i)`, `(x, u_{i+1})` inherits `(x, y)`'s type
  and `(u_{i+1}, y)` is solid.
- Step 2: `(u_{i+1}, ℓ_{i+1})` is dashed. -/
@[expose] noncomputable def lcstPreExposeIsSolid (T : List α) (i : ℕ) (u v : List α) : Prop := by
  classical
  exact if v = leafStr T (i + 1) then False
  else if ¬ IsExplicitNode (prefixOf T i) (insertionPointStr T (i + 1)) ∧
      u = insertionPointStr T (i + 1) then True
  else if ¬ IsExplicitNode (prefixOf T i) (insertionPointStr T (i + 1)) ∧
      v = insertionPointStr T (i + 1) then
    ∃ y, IsSTreeEdge (prefixOf T i) u y ∧ v <+: y ∧ lcstIsSolid T i u y
  else lcstIsSolid T i u v

theorem lcstIsSolid_zero (T u v : List α) : lcstIsSolid T 0 u v := trivial

theorem lcstIsSolid_succ_iff (T : List α) (i : ℕ) (u v : List α) :
    lcstIsSolid T (i + 1) u v ↔
      if v <+: leafStr T (i + 1) then True
      else if u <+: leafStr T (i + 1) then False
      else lcstIsSolid T i u v := Iff.rfl

theorem lcstPreExposeIsSolid_leaf (T : List α) (i : ℕ) (u : List α) :
    ¬ lcstPreExposeIsSolid T i u (leafStr T (i + 1)) := by
  classical
  simp [lcstPreExposeIsSolid]

theorem lcstPreExposeIsSolid_split_src {T : List α} {i : ℕ} {v : List α}
    (hnot : ¬ IsExplicitNode (prefixOf T i) (insertionPointStr T (i + 1)))
    (hv : v ≠ leafStr T (i + 1)) :
    lcstPreExposeIsSolid T i (insertionPointStr T (i + 1)) v := by
  classical
  simp [lcstPreExposeIsSolid, hv, hnot]

theorem lcstPreExposeIsSolid_split_dst_iff {T : List α} {i : ℕ} {u : List α}
    (hnot : ¬ IsExplicitNode (prefixOf T i) (insertionPointStr T (i + 1)))
    (hne_leaf : insertionPointStr T (i + 1) ≠ leafStr T (i + 1))
    (hu : u ≠ insertionPointStr T (i + 1)) :
    lcstPreExposeIsSolid T i u (insertionPointStr T (i + 1)) ↔
      ∃ y, IsSTreeEdge (prefixOf T i) u y ∧
        insertionPointStr T (i + 1) <+: y ∧ lcstIsSolid T i u y := by
  classical
  simp [lcstPreExposeIsSolid, hne_leaf, hnot, hu]

theorem lcstPreExposeIsSolid_other_iff {T : List α} {i : ℕ} {u v : List α}
    (hv_leaf : v ≠ leafStr T (i + 1))
    (hnu : IsExplicitNode (prefixOf T i) (insertionPointStr T (i + 1)) ∨
      u ≠ insertionPointStr T (i + 1))
    (hnv : IsExplicitNode (prefixOf T i) (insertionPointStr T (i + 1)) ∨
      v ≠ insertionPointStr T (i + 1)) :
    lcstPreExposeIsSolid T i u v ↔ lcstIsSolid T i u v := by
  classical
  have h1 : ¬ (¬ IsExplicitNode (prefixOf T i) (insertionPointStr T (i + 1)) ∧
      u = insertionPointStr T (i + 1)) := by tauto
  have h2 : ¬ (¬ IsExplicitNode (prefixOf T i) (insertionPointStr T (i + 1)) ∧
      v = insertionPointStr T (i + 1)) := by tauto
  simp [lcstPreExposeIsSolid, hv_leaf, h1, h2]

/-- `lcstIsSolid` at step `i + 1` is obtained from `lcstPreExposeIsSolid` by Step 3 (expose
`ℓ_{i+1}`): making `r ⇝ ℓ_{i+1}` solid and every edge branching off `r ⇝ ℓ_{i+1}` dashed. -/
theorem lcstIsSolid_succ_eq_expose {T : List α} {i : ℕ}
    (hiT : i + 1 < T.length) {u v : List α} :
    lcstIsSolid T (i + 1) u v ↔
      if v <+: leafStr T (i + 1) then True
      else if u <+: leafStr T (i + 1) then False
      else lcstPreExposeIsSolid T i u v := by
  unfold lcstIsSolid
  by_cases hv : v <+: leafStr T (i + 1)
  · simp [hv]
  · by_cases hu : u <+: leafStr T (i + 1)
    · simp [hv, hu]
    · simp only [hv, hu, ↓reduceIte]
      unfold lcstPreExposeIsSolid
      have hv_ne_leaf : v ≠ leafStr T (i + 1) := fun h => hv (h ▸ List.prefix_refl _)
      have hu_ne_uNew : u ≠ insertionPointStr T (i + 1) :=
        fun h => hu (h ▸ insertionPointStr_prefix_leafStr hiT)
      have hv_ne_uNew : v ≠ insertionPointStr T (i + 1) :=
        fun h => hv (h ▸ insertionPointStr_prefix_leafStr hiT)
      simp [hv_ne_leaf, hu_ne_uNew, hv_ne_uNew]

/-- **Corollary 1 (`cor:lcst_edge_lastpos`, `main.tex:274-277`)** (proved jointly with Lemma 2):
for every edge `(u, v)` of `LCST(T_i)`, `(u, v)` is solid iff `lastPos_{T_i}(u) = lastPos_{T_i}(v)`.
-/
theorem lcst_edge_lastpos {T : List α} (hS : HasLeadingSentinel T) :
    ∀ {i : ℕ} (_ : i < T.length) {u v : List α},
      IsSTreeEdge (prefixOf T i) u v →
      (lcstIsSolid T i u v ↔
        nodeLastPos (prefixOf T i) u = nodeLastPos (prefixOf T i) v) := by
  intro i
  induction i with
  | zero =>
    intro hiT u v he
    have hu_cases := (isExplicitNode_zero_iff hS u).mp he.src_explicit
    have hv_cases := (isExplicitNode_zero_iff hS v).mp he.dst_explicit
    have hlen_leaf : (leafStr T 0).length = 1 := by
      rw [length_leafStr hiT]
    have hu_nil : u = [] := by
      rcases hu_cases with rfl | rfl
      · rfl
      · rcases hv_cases with rfl | rfl
        · have := he.len_lt; simp at this
        · have := he.len_lt; omega
    have hv_leaf : v = leafStr T 0 := by
      rcases hv_cases with rfl | rfl
      · have := he.len_lt; simp at this
      · rfl
    subst hu_nil; subst hv_leaf
    have h0_u : nodeLastPos (prefixOf T 0) [] = some 0 := by
      rw [nodeLastPos_eq_lastPos_reverse]
      rw [List.reverse_nil, lastPos_nil (by rw [length_prefixOf hiT]; omega)]
      simp [length_prefixOf hiT]
    have h0_v : nodeLastPos (prefixOf T 0) (leafStr T 0) = some 0 := by
      have h1 := nodeLastPos_leaf (hS.prefixOf 0) (i := 0) (by rw [length_prefixOf hiT]; omega)
      simpa [leafStr_prefixOf le_rfl] using h1
    simp [lcstIsSolid, h0_u, h0_v]
  | succ i ih =>
    intro hiT u v he
    unfold lcstIsSolid
    by_cases hv : v <+: leafStr T (i + 1)
    · have hu : u <+: leafStr T (i + 1) := he.isPrefix.trans hv
      simp only [hv, ↓reduceIte, true_iff]
      rw [nodeLastPos_step_of_prefix hiT hu, nodeLastPos_step_of_prefix hiT hv]
    · by_cases hu : u <+: leafStr T (i + 1)
      · simp only [hv, hu, ↓reduceIte, false_iff]
        rw [nodeLastPos_step_of_prefix hiT hu, nodeLastPos_step_of_not_prefix hiT hv]
        intro heq
        obtain ⟨hjlt, _, _⟩ := lastPos_eq_some_iff.mp heq.symm
        have hlen0 : (prefixOf T i).length = i + 1 := length_prefixOf (by omega)
        omega
      · simp only [hv, hu, ↓reduceIte]
        have he_prev : IsSTreeEdge (prefixOf T i) u v := by
          rcases stree_edge_step_cases hS hiT he with
            ⟨_, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | hp
          · exact absurd (List.prefix_refl _) hv
          · exact absurd (insertionPointStr_prefix_leafStr hiT) hu
          · exact absurd (insertionPointStr_prefix_leafStr hiT) hv
          · exact hp
        rw [nodeLastPos_step_of_not_prefix hiT hu, nodeLastPos_step_of_not_prefix hiT hv]
        exact ih (by omega) he_prev

/-- Solid-path reachability in `LCST(T_i)`: `OnSolidPath T i u v` means there is a directed path of
zero or more solid edges from `u` down to `v` in `LCST(T_i)`. -/
inductive OnSolidPath (T : List α) (i : ℕ) : List α → List α → Prop where
  | refl (v : List α) (hv : IsExplicitNode (prefixOf T i) v) : OnSolidPath T i v v
  | step {u w v : List α} (he : IsSTreeEdge (prefixOf T i) u w)
      (hsol : lcstIsSolid T i u w) (hrest : OnSolidPath T i w v) :
      OnSolidPath T i u v

theorem OnSolidPath.lastPos_eq {T : List α} (hS : HasLeadingSentinel T) {i : ℕ}
    (hiT : i < T.length) {u v : List α} (hpath : OnSolidPath T i u v) :
    nodeLastPos (prefixOf T i) u = nodeLastPos (prefixOf T i) v := by
  induction hpath with
  | refl _ _ => rfl
  | step he hsol _ ih =>
    exact ((lcst_edge_lastpos hS hiT he).mp hsol).trans ih

/-- Every explicit node `v` of `LCST(T_i)` lies on a solid path ending at leaf `ℓ_j` where
`j = lastPos_{T_i}(v)`. -/
theorem exists_solid_path_to_lastPos_leaf {T : List α} (hS : HasLeadingSentinel T) {i : ℕ}
    (hiT : i < T.length) {v : List α} (hv : IsExplicitNode (prefixOf T i) v)
    {j : ℕ} (hj : nodeLastPos (prefixOf T i) v = some j) :
    OnSolidPath T i v (leafStr T j) := by
  have hSi := hS.prefixOf i
  have haux : ∀ d (u : List α), IsExplicitNode (prefixOf T i) u →
      nodeLastPos (prefixOf T i) u = some j →
      (leafStr T j).length - u.length ≤ d →
      OnSolidPath T i u (leafStr T j) := by
    intro d
    induction d with
    | zero =>
      intro u hu huj hle
      obtain ⟨⟨hjlt, hpref⟩, _⟩ := nodeLastPos_eq_some_iff_max_descendant.mp huj
      have hleaf_eq : leafStr (prefixOf T i) j = leafStr T j := by
        have hjle : j ≤ i := by rw [length_prefixOf hiT] at hjlt; omega
        exact leafStr_prefixOf (by omega)
      rw [hleaf_eq] at hpref
      have heq : u = leafStr T j := hpref.eq_of_length (le_antisymm hpref.length_le (by omega))
      rw [heq]
      exact OnSolidPath.refl _ (heq ▸ hu)
    | succ d ih =>
      intro u hu huj hle
      obtain ⟨⟨hjlt, hpref⟩, _⟩ := nodeLastPos_eq_some_iff_max_descendant.mp huj
      have hjle : j ≤ i := by rw [length_prefixOf hiT] at hjlt; omega
      have hleaf_eq : leafStr (prefixOf T i) j = leafStr T j := by
        exact leafStr_prefixOf (by omega)
      rw [hleaf_eq] at hpref
      by_cases heq : u = leafStr T j
      · rw [heq]
        exact OnSolidPath.refl _ (heq ▸ hu)
      · have hult : u.length < (leafStr T j).length := by
          rcases lt_or_eq_of_le hpref.length_le with hlt | heql
          · exact hlt
          · exact absurd (hpref.eq_of_length heql) heq
        -- Find the next explicit node `w` strictly below `u` on the path `u ⇝ ℓ_j`.
        let wPref := (leafStr T j).take (u.length + 1)
        have hw_ne : (endPos (prefixOf T i) wPref.reverse).Nonempty := by
          refine ⟨j + 1, mem_endPos_iff.mpr ⟨by rw [length_prefixOf hiT]; omega, ?_⟩⟩
          have h1 : wPref <+: leafStr (prefixOf T i) j := by
            rw [hleaf_eq]; exact List.take_prefix _ _
          have h2 : wPref.reverse <:+ prefixOf (prefixOf T i) j := by
            have := List.reverse_suffix.mpr h1
            simpa [leafStr_eq_reverse_prefixOf] using this
          simpa [prefixOf] using h2
        obtain ⟨w, ⟨hw_exp, hwp_w, hwmin⟩, _⟩ := existsUnique_lowerEndpoint hSi hw_ne
        have hleaf_exp : IsExplicitNode (prefixOf T i) (leafStr T j) := by
          rw [← hleaf_eq]
          exact isExplicitNode_leaf hjlt
        have hw_leaf : w <+: leafStr T j := hwmin (leafStr T j) hleaf_exp (List.take_prefix _ _)
        have huw : u <+: w := by
          have hu_eq : u = (leafStr T j).take u.length := List.prefix_iff_eq_take.mp hpref
          have hu_wp : u <+: wPref := by
            rw [hu_eq]
            have : (leafStr T j).take u.length = wPref.take u.length := by
              simp [wPref, List.take_take]
            rw [this]
            exact List.take_prefix _ _
          exact hu_wp.trans hwp_w
        have huw_lt : u.length < w.length := by
          have h1 : wPref.length = u.length + 1 := by
            rw [List.length_take]; omega
          have h2 := hwp_w.length_le
          omega
        have hedge : IsSTreeEdge (prefixOf T i) u w := by
          refine ⟨hu, hw_exp, huw, huw_lt, fun z hz huz hzw => ?_⟩
          rcases eq_or_lt_of_le huz.length_le with heql | hltz
          · left
            exact (huz.eq_of_length heql).symm
          · right
            have hwp_z : wPref <+: z := by
              have hz_eq := List.prefix_iff_eq_take.mp (hzw.trans hw_leaf)
              rw [hz_eq]
              have : wPref = ((leafStr T j).take z.length).take (u.length + 1) := by
                simp only [wPref, List.take_take, Nat.min_eq_left (by omega : u.length + 1 ≤
                  z.length)]
              rw [this]
              exact List.take_prefix _ _
            have hwz : w <+: z := hwmin z hz hwp_z
            exact hzw.eq_of_length (le_antisymm hzw.length_le hwz.length_le)
        have hw_lp : nodeLastPos (prefixOf T i) w = some j := by
          rw [nodeLastPos_eq_some_iff_max_descendant]
          refine ⟨⟨hjlt, hleaf_eq.symm ▸ hw_leaf⟩, fun k hk => ?_⟩
          have hu_desc : IsDescendantLeaf (prefixOf T i) u k := ⟨hk.1, huw.trans hk.2⟩
          exact (nodeLastPos_eq_some_iff_max_descendant.mp huj).2 k hu_desc
        have hsol : lcstIsSolid T i u w :=
          (lcst_edge_lastpos hS hiT hedge).mpr (huj.trans hw_lp.symm)
        exact OnSolidPath.step hedge hsol (ih w hw_exp hw_lp (by omega))
  exact haux (leafStr T j).length v hv hj (Nat.sub_le _ _)

/-- **Lemma 2 (`lem:lcst_solid_path_lastpos`, `main.tex:245-270`)**:
In `LCST(T_i)`, for any explicit node `v` and any `j ≤ i`, the solid path containing `v` ends at
leaf `ℓ_j` if and only if `lastPos_{T_i}(v) = some j`. -/
theorem lcst_solid_path_lastpos {T : List α} (hS : HasLeadingSentinel T) {i : ℕ}
    (hiT : i < T.length) {v : List α} (hv : IsExplicitNode (prefixOf T i) v)
    {j : ℕ} (hj : j ≤ i) :
    OnSolidPath T i v (leafStr T j) ↔ nodeLastPos (prefixOf T i) v = some j := by
  have hSi := hS.prefixOf i
  have hleaf_eq : leafStr (prefixOf T i) j = leafStr T j := by
    exact leafStr_prefixOf (by omega)
  constructor
  · intro hpath
    have h1 := hpath.lastPos_eq hS hiT
    have h2 : nodeLastPos (prefixOf T i) (leafStr T j) = some j := by
      rw [← hleaf_eq]
      exact nodeLastPos_leaf hSi (by rw [length_prefixOf hiT]; omega)
    exact h1.trans h2
  · exact exists_solid_path_to_lastPos_leaf hS hiT hv

/-- Edge `(u, v)` belongs to `D_i` (`1 ≤ i < |T|`) if `(u, v)` is an edge of `STree(T_i)` on the
root-to-`ℓ_i` path that was dashed immediately before Step 3 (and thus converted to solid in
Step 3) (`main.tex:226`). -/
@[expose] def IsInDi (T : List α) (i : ℕ) (u v : List α) : Prop :=
  0 < i ∧ IsSTreeEdge (prefixOf T i) u v ∧ v <+: leafStr T i ∧
    ¬ lcstPreExposeIsSolid T (i - 1) u v

theorem isInDi_iff {T : List α} {i : ℕ} {u v : List α} :
    IsInDi T i u v ↔
      0 < i ∧ IsSTreeEdge (prefixOf T i) u v ∧ v <+: leafStr T i ∧
        ¬ lcstPreExposeIsSolid T (i - 1) u v := Iff.rfl

/-- `ℬ_i = { str(u)^R | (u, v) ∈ D_i }` (`main.tex:280`). -/
@[expose] def MemBi (T : List α) (i : ℕ) (b : List α) : Prop :=
  ∃ u v, IsInDi T i u v ∧ b = u.reverse

/-- Helper: every edge `(u, v) ∈ D_i` satisfies `lastPos_{T_{i-1}}(u) ≠ lastPos_{T_{i-1}}(v)`
(and conversely, on the root-to-`ℓ_i` path, an edge is in `D_i` iff `v = ℓ_i` or
`lastPos_{T_{i-1}}(u) ≠ lastPos_{T_{i-1}}(v)`). -/
theorem isInDi_iff_lastPos_ne {T : List α} (hS : HasLeadingSentinel T) {i : ℕ}
    (hi : 0 < i) (hiT : i < T.length) {u v : List α}
    (he : IsSTreeEdge (prefixOf T i) u v) (hv : v <+: leafStr T i) :
    IsInDi T i u v ↔
      nodeLastPos (prefixOf T (i - 1)) u ≠ nodeLastPos (prefixOf T (i - 1)) v := by
  have hi1 : i = (i - 1) + 1 := by omega
  have hSprev := hS.prefixOf (i - 1)
  have hlen_prev : (prefixOf T (i - 1)).length = i := by
    rw [length_prefixOf (by omega)]; omega
  unfold IsInDi
  simp only [hi, he, hv, true_and]
  have hpre : lcstPreExposeIsSolid T (i - 1) u v ↔
      nodeLastPos (prefixOf T (i - 1)) u = nodeLastPos (prefixOf T (i - 1)) v := by
    have he' : IsSTreeEdge (prefixOf T ((i - 1) + 1)) u v := hi1 ▸ he
    have hiT' : (i - 1) + 1 < T.length := by omega
    unfold lcstPreExposeIsSolid
    rcases stree_edge_step_cases hS hiT' he' with
      ⟨rfl, rfl⟩ | ⟨hnot_exp, rfl, x, hxedge, hxu, hxlt⟩ |
      ⟨hnot_exp, rfl, y, hyedge, huy, huylt⟩ | he_prev
    · -- Case `(u_i, ℓ_i)`: dashed before expose; `lastPos(u_i)` is `some`, `lastPos(ℓ_i) = none`.
      simp only [↓reduceIte, false_iff]
      have hu_some : (nodeLastPos (prefixOf T (i - 1)) (insertionPointStr T ((i - 1) +
        1))).isSome := by
        have hocc := insertionPointStr_occurs_prev (T := T) (i := (i - 1) + 1)
          (Nat.succ_pos _) hiT'
        rw [Nat.add_sub_cancel] at hocc
        obtain ⟨k, hk⟩ := hocc
        rcases eq_or_ne (insertionPointStr T ((i - 1) + 1)) [] with heq | hne
        · rw [heq, nodeLastPos_nil (by omega)]; rfl
        · have hkpos : 0 < k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            subst hk0
            rw [zero_mem_endPos_iff] at hk
            exact hne (List.reverse_eq_nil_iff.mp hk)
          obtain ⟨hkT, hsuf⟩ := mem_endPos_iff.mp hk
          exact lastPos_isSome_iff.mpr ⟨k - 1, by omega, by
            simpa [prefixOf, Nat.sub_add_cancel hkpos] using hsuf⟩
      have hleaf_none : nodeLastPos (prefixOf T (i - 1)) (leafStr T ((i - 1) + 1)) = none := by
        rw [nodeLastPos_eq_lastPos_reverse]
        rw [lastPos_eq_none_iff]
        ext j
        simp only [mem_occEndPositions_iff, Finset.notMem_empty, iff_false, not_and]
        intro hj hsuf
        have h1 := hsuf.length_le
        rw [reverse_leafStr, length_prefixOf hiT',
          length_prefixOf (by omega)] at h1
        omega
      intro heq
      rw [heq, hleaf_none] at hu_some
      simp at hu_some
    · -- Case `(u_i, y)` where `u_i` splits `(x, y)`: impossible because `v <+: ℓ_i` would force
      -- `y` on `r ⇝ ℓ_i`, contradicting `|u_i| < |y|` and `(u_i, ℓ_i)` being an edge!
      exfalso
      have hv_leaf' : v <+: leafStr T ((i - 1) + 1) := hi1 ▸ hv
      have hEdgeLeaf := isSTreeEdge_insertionPoint_leaf hS (Nat.succ_pos (i - 1)) hiT'
      rcases hEdgeLeaf.minimal v he'.dst_explicit he'.isPrefix hv_leaf' with h1 | h2
      · have hlt := he'.len_lt
        rw [h1] at hlt
        exact lt_irrefl _ hlt
      · have hy_ne := ((isExplicitNode_iff_isEndPosMaximal hSprev).mp hxedge.dst_explicit).1
        obtain ⟨k, hk⟩ := hy_ne
        obtain ⟨hkT, hsuf⟩ := mem_endPos_iff.mp hk
        have h1 := hsuf.length_le
        rw [h2, reverse_leafStr, length_prefixOf hiT', List.length_take] at h1
        omega
    · -- Case `(x, u_i)` where `u_i` splits `(x, y)`: inherits `(x, y)`'s type and
      -- `lastPos_{T_{i-1}}(u_i) = lastPos_{T_{i-1}}(y)`.
      have hu_ne_leaf : insertionPointStr T ((i - 1) + 1) ≠ leafStr T ((i - 1) + 1) := by
        have h1 := length_insertionPointStr (T := T) (i := (i - 1) + 1) (Nat.succ_pos _) hiT'
        have h2 := (insertionPointLen_spec (T := T) (i := (i - 1) + 1) (Nat.succ_pos _) hiT').1
        intro heq
        have h3 := congrArg List.length heq
        rw [length_leafStr hiT', h1] at h3
        omega
      have hu_ne_uNew : u ≠ insertionPointStr T ((i - 1) + 1) := by
        intro heq; have := he'.len_lt; rw [heq] at this; omega
      simp only [hu_ne_leaf, hu_ne_uNew, hnot_exp, and_false, and_true, ↓reduceIte]
      have hlp_y : nodeLastPos (prefixOf T (i - 1)) (insertionPointStr T ((i - 1) + 1)) =
          nodeLastPos (prefixOf T (i - 1)) y :=
        nodeLastPos_eq_of_on_edge hSprev hyedge he'.isPrefix huy he'.len_lt
      rw [hlp_y, ← lcst_edge_lastpos hS (by omega : i - 1 < T.length) hyedge]
      constructor
      · rintro ⟨y', hy'edge, huy', hsol'⟩
        have hlp_y' : nodeLastPos (prefixOf T (i - 1)) (insertionPointStr T ((i - 1) + 1)) =
            nodeLastPos (prefixOf T (i - 1)) y' :=
          nodeLastPos_eq_of_on_edge hSprev hy'edge he'.isPrefix huy' he'.len_lt
        rw [lcst_edge_lastpos hS (by omega : i - 1 < T.length) hyedge]
        rw [lcst_edge_lastpos hS (by omega : i - 1 < T.length) hy'edge] at hsol'
        exact hsol'.trans (hlp_y'.symm.trans hlp_y)
      · intro hsol
        exact ⟨y, hyedge, huy, hsol⟩
    · -- Case `(u, v)` already an edge of `STree(T_{i-1})`:
      have hv_ne_leaf : v ≠ leafStr T ((i - 1) + 1) := by
        intro heq
        have hmax := (isExplicitNode_iff_isEndPosMaximal hSprev).mp he_prev.dst_explicit
        obtain ⟨k, hk⟩ := hmax.1
        obtain ⟨hkT, hsuf⟩ := mem_endPos_iff.mp hk
        have h1 := hsuf.length_le
        rw [heq, reverse_leafStr, length_prefixOf hiT', List.length_take] at h1
        omega
      have hnot_u : ¬ (¬ IsExplicitNode (prefixOf T (i - 1)) (insertionPointStr T ((i - 1) + 1)) ∧
          u = insertionPointStr T ((i - 1) + 1)) := by
        rintro ⟨hnot, rfl⟩; exact hnot he_prev.src_explicit
      have hnot_v : ¬ (¬ IsExplicitNode (prefixOf T (i - 1)) (insertionPointStr T ((i - 1) + 1)) ∧
          v = insertionPointStr T ((i - 1) + 1)) := by
        rintro ⟨hnot, rfl⟩; exact hnot he_prev.dst_explicit
      simp only [hv_ne_leaf, hnot_u, hnot_v, ↓reduceIte]
      exact lcst_edge_lastpos hS (by omega : i - 1 < T.length) he_prev
  exact not_congr hpre

/-- **Lemma 3 (`lem:lcst_Di_lastpos_change`, `main.tex:282-331`)**:
For `1 ≤ i < |T|`, `ℬ_i` is exactly the set of possibly empty suffixes `T_i[k..i]` with
`1 ≤ k ≤ i + 1` that occur in `T_{i-1}` and satisfy
`lastPos_{T_{i-1}}(T_i[k..i]) ≠ lastPos_{T_{i-1}}(T_i[k-1..i])`. -/
theorem lcst_Di_lastpos_change {T : List α} (hS : HasLeadingSentinel T) {i : ℕ}
    (hi : 0 < i) (hiT : i < T.length) (b : List α) :
    MemBi T i b ↔
      ∃ k, 1 ≤ k ∧ k ≤ i + 1 ∧ b = slice (prefixOf T i) k i ∧
        (lastPos (prefixOf T (i - 1)) b).isSome ∧
        lastPos (prefixOf T (i - 1)) b ≠
          lastPos (prefixOf T (i - 1)) (slice (prefixOf T i) (k - 1) i) := by
  have hSi := hS.prefixOf i
  have hSprev := hS.prefixOf (i - 1)
  have hlen_i : (prefixOf T i).length = i + 1 := length_prefixOf hiT
  have hlen_prev : (prefixOf T (i - 1)).length = i := by
    rw [length_prefixOf (by omega)]; omega
  have hleaf_len : (leafStr T i).length = i + 1 := by
    rw [length_leafStr hiT]
  have hspec := insertionPointLen_spec hi hiT
  have hulen := length_insertionPointStr hi hiT
  constructor
  · -- `ℬ_i ⊆ 𝒞_i` (`main.tex:295-310`)
    rintro ⟨u, v, ⟨_, he, hv, hdash⟩, rfl⟩
    have hu_leaf : u <+: leafStr T i := he.isPrefix.trans hv
    have hu_lt_leaf : u.length < i + 1 := by
      have h1 := he.len_lt
      have h2 := hv.length_le
      omega
    set k := i + 1 - u.length
    have hk1 : 1 ≤ k := by omega
    have hkle : k ≤ i + 1 := by omega
    have hu_rev_suf : u.reverse <:+ prefixOf T i := by
      have := List.reverse_suffix.mpr hu_leaf
      simpa [leafStr_eq_reverse_prefixOf] using this
    have hu_slice : u.reverse = slice (prefixOf T i) k i := by
      have h1 := (isSuffix_prefixOf_iff (T := prefixOf T i) (j := i) (by omega)).mp
        (by simpa [prefixOf, List.take_take] using hu_rev_suf)
      simpa [k, List.length_reverse] using h1.2.symm
    have hne_lp : nodeLastPos (prefixOf T (i - 1)) u ≠ nodeLastPos (prefixOf T (i - 1)) v :=
      (isInDi_iff_lastPos_ne hS hi hiT he hv).mp ⟨hi, he, hv, hdash⟩
    have hv_ne_none_or_leaf : v = leafStr T i ∨ v ≠ leafStr T i := em _
    -- Let `b⁺ = T_i[k-1..i]`, so `(b⁺)^R = (leafStr T i).take (u.length + 1)`.
    set bPlus := slice (prefixOf T i) (k - 1) i
    have hbPlus_rev : bPlus.reverse = (leafStr T i).take (u.length + 1) := by
      have h1 : bPlus <:+ prefixOf T i := by
        simpa [bPlus, prefixOf, List.take_take] using
          slice_isSuffix_prefixOf (T := prefixOf T i) (l := k - 1) (r := i) (by omega)
      have h2 : bPlus.reverse <+: leafStr T i := by
        rw [leafStr_eq_reverse_prefixOf]
        exact List.reverse_prefix.mpr h1
      have hlen_bp : bPlus.length = u.length + 1 := by
        rw [length_slice (by omega) (by omega)]; omega
      have h3 := List.prefix_iff_eq_take.mp h2
      rwa [List.length_reverse, hlen_bp] at h3
    have hu_occurs : (lastPos (prefixOf T (i - 1)) u.reverse).isSome := by
      have hle_u : u.length ≤ insertionPointLen T i := by
        by_cases hvl : v = leafStr T i
        · subst hvl
          have hEdgeLeaf := isSTreeEdge_insertionPoint_leaf hS hi hiT
          obtain ⟨p, _, hpuniq⟩ := existsUnique_streeParent he.dst_explicit (by
            intro hnil
            have h1 := congrArg List.length hnil
            rw [hleaf_len, List.length_nil] at h1
            omega)
          have hu_eq : u = insertionPointStr T i :=
            (hpuniq u he).trans (hpuniq _ hEdgeLeaf).symm
          rw [hu_eq, hulen]
        · have hv_prev : IsExplicitNode (prefixOf T (i - 1)) v ∨ v = insertionPointStr T i := by
            rcases (isExplicitNode_step_iff hS hi hiT v).mp he.dst_explicit with hp | hp | hp
            · exact Or.inl hp
            · exact Or.inr hp
            · exact absurd hp hvl
          have hv_occ : (endPos (prefixOf T (i - 1)) v.reverse).Nonempty := by
            rcases hv_prev with hp | rfl
            · exact ((isExplicitNode_iff_isEndPosMaximal hSprev).mp hp).1
            · exact insertionPointStr_occurs_prev hi hiT
          have hv_suf : v.reverse <:+ prefixOf T i := by
            exact leafStr_prefix_iff_reverse_suffix.mp hv
          have hv_le_i1 : v.length ≤ i + 1 := by have := hv.length_le; omega
          have hv_le_u : v.length ≤ insertionPointLen T i := by
            by_contra hgt
            have hslice_v : slice (prefixOf T i) (i + 1 - v.length) i = v.reverse := by
              have h1 := (isSuffix_prefixOf_iff (T := prefixOf T i) (j := i) (by omega)).mp
                (by simpa [prefixOf, List.take_take] using hv_suf)
              simpa [List.length_reverse] using h1.2
            exact hspec.2.2 v.length (by omega) hv_le_i1
              (hslice_v.symm ▸ endPos_nonempty_iff_isInfix.mp hv_occ)
          have := he.len_lt; omega
      have hinf : u.reverse <:+: prefixOf T (i - 1) := by
        have h1 : u.reverse <:+ (insertionPointStr T i).reverse := by
          have husuf : (insertionPointStr T i).reverse <:+ prefixOf T i := by
            have := List.reverse_suffix.mpr (insertionPointStr_prefix_leafStr hiT)
            simpa [leafStr_eq_reverse_prefixOf] using this
          exact List.suffix_of_suffix_length_le hu_rev_suf husuf (by simp [hulen, hle_u])
        exact h1.isInfix.trans
          (endPos_nonempty_iff_isInfix.mp (insertionPointStr_occurs_prev hi hiT))
      exact (lastPos_isSome_iff_isInfix (by omega)).mpr hinf
    refine ⟨k, hk1, hkle, hu_slice, hu_occurs, ?_⟩
    by_cases hvl : v = leafStr T i
    · subst hvl
      have hEdgeLeaf := isSTreeEdge_insertionPoint_leaf hS hi hiT
      obtain ⟨p, _, hpuniq⟩ := existsUnique_streeParent he.dst_explicit (by
        intro hnil
        have h1 := congrArg List.length hnil
        rw [hleaf_len, List.length_nil] at h1
        omega)
      have hu_eq : u = insertionPointStr T i := (hpuniq u he).trans (hpuniq _ hEdgeLeaf).symm
      have hbp_not : ¬ (bPlus <:+: prefixOf T (i - 1)) := by
        have hk_eq : k - 1 = i + 1 - (insertionPointLen T i + 1) := by
          have : u.length = insertionPointLen T i := hu_eq ▸ hulen
          omega
        change ¬ (slice (prefixOf T i) (k - 1) i <:+: prefixOf T (i - 1))
        rw [hk_eq]
        exact hspec.2.2 (insertionPointLen T i + 1) (Nat.lt_succ_self _) (by omega)
      have hbp_none : lastPos (prefixOf T (i - 1)) bPlus = none := by
        cases h : lastPos (prefixOf T (i - 1)) bPlus with
        | none => rfl
        | some j =>
          exact absurd ((lastPos_isSome_iff_isInfix (by omega)).mp (by simp [h])) hbp_not
      rw [hbp_none]
      intro hnone
      rw [hnone] at hu_occurs
      simp at hu_occurs
    · -- `v ≠ ℓ_i`: `(b⁺)^R` lies on edge `(u, v)`, so `lastPos(b⁺) = lastPos(v)`.
      have hbp_on : u <+: bPlus.reverse ∧ bPlus.reverse <+: v ∧
        u.length < bPlus.reverse.length := by
        have hlen_bp : bPlus.reverse.length = u.length + 1 := by
          rw [hbPlus_rev, List.length_take]; omega
        have hu_eq : u = (leafStr T i).take u.length := List.prefix_iff_eq_take.mp hu_leaf
        have hv_eq : v = (leafStr T i).take v.length := List.prefix_iff_eq_take.mp hv
        refine ⟨?_, ?_, by omega⟩
        · rw [hu_eq, hbPlus_rev]
          have : (leafStr T i).take u.length =
              ((leafStr T i).take (u.length + 1)).take u.length := by
            rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
          rw [this]
          exact List.take_prefix _ _
        · rw [hbPlus_rev, hv_eq]
          have hv_ge : u.length + 1 ≤ v.length := he.len_lt
          have : (leafStr T i).take (u.length + 1) =
              ((leafStr T i).take v.length).take (u.length + 1) := by
            rw [List.take_take, Nat.min_eq_left hv_ge]
          rw [this]
          exact List.take_prefix _ _
      have hbp_lp : lastPos (prefixOf T (i - 1)) bPlus = nodeLastPos (prefixOf T (i - 1)) v := by
        have hi1 : i = (i - 1) + 1 := by omega
        have he' : IsSTreeEdge (prefixOf T ((i - 1) + 1)) u v := hi1 ▸ he
        rcases stree_edge_step_cases hS (by omega) he' with
          ⟨_, hleaf⟩ | ⟨_, rfl, x, hxedge, hxu, hxlt⟩ |
          ⟨hnot_exp, rfl, y, hyedge, huy, huylt⟩ | he_prev
        · exact absurd hleaf (by simpa [← hi1] using hvl)
        · -- Impossible: `v <+: ℓ_i` and `v ≠ ℓ_i` imply `|v| ≤ |u_i|`, contradicting `|u_i| < |v|`.
          exfalso
          have hEdgeLeaf := isSTreeEdge_insertionPoint_leaf hS (Nat.succ_pos (i - 1)) (by omega)
          rcases hEdgeLeaf.minimal v he'.dst_explicit he'.isPrefix (hi1 ▸ hv) with h1 | h2
          · have hlt := he'.len_lt
            rw [h1] at hlt
            exact lt_irrefl _ hlt
          · exact hvl (by simpa [← hi1] using h2)
        · have h1 := nodeLastPos_eq_of_on_edge hSprev hyedge hbp_on.1
            (hbp_on.2.1.trans huy) hbp_on.2.2
          have h2 := nodeLastPos_eq_of_on_edge hSprev hyedge he'.isPrefix huy he'.len_lt
          simpa [nodeLastPos_eq_lastPos_reverse] using h1.trans h2.symm
        · have h1 := nodeLastPos_eq_of_on_edge hSprev he_prev hbp_on.1 hbp_on.2.1 hbp_on.2.2
          simpa [nodeLastPos_eq_lastPos_reverse] using h1
      rw [hbp_lp]
      exact hne_lp
  · -- `𝒞_i ⊆ ℬ_i` (`main.tex:312-329`)
    rintro ⟨k, hk1, hkle, rfl, hsome, hne⟩
    set b := slice (prefixOf T i) k i
    set bPlus := slice (prefixOf T i) (k - 1) i
    have hb_len : b.length = i + 1 - k := by
      by_cases hk_end : k = i + 1
      · subst hk_end; simp [b, slice_of_gt (Nat.lt_succ_self i)]
      · rw [length_slice (by omega) (by omega)]
    have hbp_len : bPlus.length = b.length + 1 := by
      rw [length_slice (by omega) (by omega)]; omega
    have hb_rev_leaf : b.reverse <+: leafStr T i := by
      rw [leafStr_eq_reverse_prefixOf]
      exact List.reverse_prefix.mpr (by
        simpa [b, prefixOf, List.take_take] using
          slice_isSuffix_prefixOf (T := prefixOf T i) (l := k) (r := i) (by omega))
    have hbp_rev_leaf : bPlus.reverse <+: leafStr T i := by
      rw [leafStr_eq_reverse_prefixOf]
      exact List.reverse_prefix.mpr (by
        simpa [bPlus, prefixOf, List.take_take] using
          slice_isSuffix_prefixOf (T := prefixOf T i) (l := k - 1) (r := i) (by omega))
    by_cases hbp_occ : (lastPos (prefixOf T (i - 1)) bPlus).isSome
    · -- `b⁺` occurs in `T_{i-1}` (`main.tex:317-328`)
      have hb_ep : (endPos (prefixOf T (i - 1)) b).Nonempty :=
        endPos_nonempty_iff_isInfix.mpr ((lastPos_isSome_iff_isInfix (by omega)).mp hsome)
      have hbp_ep : (endPos (prefixOf T (i - 1)) bPlus).Nonempty :=
        endPos_nonempty_iff_isInfix.mpr ((lastPos_isSome_iff_isInfix (by omega)).mp hbp_occ)
      -- Show `b^R` is an explicit node of `STree(T_{i-1})`.
      obtain ⟨w, ⟨hw_exp, hbw, hwmin⟩, _⟩ :=
        existsUnique_lowerEndpoint hSprev (w := b.reverse) (by simpa using hb_ep)
      have hb_exp_prev : IsExplicitNode (prefixOf T (i - 1)) b.reverse := by
        by_contra hnot
        have hlt_bw : b.reverse.length < w.length := by
          rcases lt_or_eq_of_le hbw.length_le with hlt | heq
          · exact hlt
          · exact absurd ((hbw.eq_of_length heq) ▸ hw_exp) hnot
        have hwne : w ≠ [] := by
          intro hnil; subst hnil; simp at hlt_bw
        obtain ⟨p, hpedge, _⟩ := existsUnique_streeParent hw_exp hwne
        have hpb : p <+: b.reverse := by
          have hp_eq := List.prefix_iff_eq_take.mp hpedge.isPrefix
          have hb_eq := List.prefix_iff_eq_take.mp hbw
          by_cases hle : p.length ≤ b.reverse.length
          · rw [hp_eq, hb_eq]
            have : w.take p.length = (w.take b.reverse.length).take p.length := by
              rw [List.take_take, Nat.min_eq_left hle]
            rw [this]
            exact List.take_prefix _ _
          · exfalso
            have hbp_w : b.reverse <+: p := by
              rw [hp_eq, hb_eq]
              have : w.take b.reverse.length = (w.take p.length).take b.reverse.length := by
                rw [List.take_take, Nat.min_eq_left (by omega)]
              rw [this]
              exact List.take_prefix _ _
            have hwp := hwmin p hpedge.src_explicit hbp_w
            have := hpedge.len_lt
            have := hwp.length_le
            omega
        have hp_lt_b : p.length < b.reverse.length := by
          rcases lt_or_eq_of_le hpb.length_le with hlt | heq
          · exact hlt
          · exact absurd ((hpb.eq_of_length heq) ▸ hpedge.src_explicit) hnot
        -- `endPos_{T_{i-1}}(b) = endPos_{T_{i-1}}(w^R)`, and since `|b| < |w|` and `b⁺` occurs in
        -- `T_{i-1}`, `b⁺` must share `b`'s unique preceding character in `w^R`, giving `b⁺^R <+:
        -- w`.
        have heb_w : endPos (prefixOf T (i - 1)) b = endPos (prefixOf T (i - 1)) w.reverse := by
          simpa using endPos_eq_of_on_edge hSprev hpedge hpb hbw hp_lt_b
        have hbp_suf_b : b <:+ bPlus := by
          have h1 : b.reverse <+: bPlus.reverse := by
            have hb_eq := List.prefix_iff_eq_take.mp hb_rev_leaf
            have hbp_eq := List.prefix_iff_eq_take.mp hbp_rev_leaf
            rw [hb_eq, hbp_eq]
            have : (leafStr T i).take b.reverse.length =
                ((leafStr T i).take bPlus.reverse.length).take b.reverse.length := by
              rw [List.take_take, Nat.min_eq_left (by simp [hbp_len])]
            rw [this]
            exact List.take_prefix _ _
          have := List.reverse_suffix.mpr h1
          simpa using this
        have hbp_sub_w : endPos (prefixOf T (i - 1)) bPlus ⊆
            endPos (prefixOf T (i - 1)) w.reverse :=
          heb_w ▸ endPos_subset_of_suffix hbp_suf_b
        obtain ⟨m, hm⟩ := hbp_ep
        have hmw : m ∈ endPos (prefixOf T (i - 1)) w.reverse := hbp_sub_w hm
        rcases suffix_or_suffix_of_endPos_inter hm hmw with hbp_w | hw_bp
        · have hbp_pref_w : bPlus.reverse <+: w := by
            rw [← List.reverse_suffix, List.reverse_reverse]; exact hbp_w
          have h1 := nodeLastPos_eq_of_on_edge hSprev hpedge hpb hbw hp_lt_b
          have h2 := nodeLastPos_eq_of_on_edge hSprev hpedge
            (hpb.trans (List.reverse_prefix.mpr hbp_suf_b))
            hbp_pref_w (by
              simp only [List.length_reverse] at hp_lt_b ⊢
              omega)
          exact hne (by simpa [nodeLastPos_eq_lastPos_reverse] using h1.trans h2.symm)
        · have h1 := hw_bp.length_le
          simp only [List.length_reverse] at h1 hlt_bw
          have hlen_eq : w.length = bPlus.length := by omega
          have hw_eq : w.reverse = bPlus := hw_bp.eq_of_length (by simp [hlen_eq])
          have h1 := nodeLastPos_eq_of_on_edge hSprev hpedge hpb hbw hp_lt_b
          exact hne (by simpa [nodeLastPos_eq_lastPos_reverse, hw_eq] using h1)
      -- Now `u = b^R` is explicit in `STree(T_{i-1})` (hence in `STree(T_i)`).
      -- Let `v` be the lower endpoint of `(b⁺)^R` in `STree(T_i)`.
      have hbp_ep_i : (endPos (prefixOf T i) bPlus).Nonempty := by
        refine ⟨i + 1, mem_endPos_iff.mpr ⟨by omega, ?_⟩⟩
        have htake : (prefixOf T i).take (i + 1) = prefixOf T i := List.take_of_length_le (by omega)
        rw [htake]
        simpa [bPlus, prefixOf, List.take_take] using
          slice_isSuffix_prefixOf (T := prefixOf T i) (l := k - 1) (r := i) (by omega)
      obtain ⟨v, ⟨hv_exp, hbp_v, hvmin⟩, _⟩ :=
        existsUnique_lowerEndpoint hSi (w := bPlus.reverse) (by simpa using hbp_ep_i)
      have hv_leaf : v <+: leafStr T i := by
        have hleaf_exp : IsExplicitNode (prefixOf T i) (leafStr T i) := by
          have h1 := isExplicitNode_leaf (T := prefixOf T i) (i := i) (by omega)
          simpa [leafStr_prefixOf le_rfl] using h1
        exact hvmin (leafStr T i) hleaf_exp hbp_rev_leaf
      have hb_bp : b.reverse <+: bPlus.reverse := by
        have hb_eq := List.prefix_iff_eq_take.mp hb_rev_leaf
        have hbp_eq := List.prefix_iff_eq_take.mp hbp_rev_leaf
        rw [hb_eq, hbp_eq]
        have : (leafStr T i).take b.reverse.length =
            ((leafStr T i).take bPlus.reverse.length).take b.reverse.length := by
          rw [List.take_take, Nat.min_eq_left (by simp [hbp_len])]
        rw [this]
        exact List.take_prefix _ _
      have hb_exp_i : IsExplicitNode (prefixOf T i) b.reverse :=
        (isExplicitNode_step_iff hS hi hiT b.reverse).mpr (Or.inl hb_exp_prev)
      have hedge : IsSTreeEdge (prefixOf T i) b.reverse v := by
        refine ⟨hb_exp_i, hv_exp, hb_bp.trans hbp_v,
          by have := hbp_v.length_le; simp [hbp_len] at this ⊢; omega,
          fun z hz hbz hzv => ?_⟩
        rcases eq_or_lt_of_le hbz.length_le with heql | hltz
        · exact Or.inl (hbz.eq_of_length heql).symm
        · right
          have hbp_z : bPlus.reverse <+: z := by
            have hz_eq := List.prefix_iff_eq_take.mp (hzv.trans hv_leaf)
            have hbp_eq := List.prefix_iff_eq_take.mp hbp_rev_leaf
            rw [hz_eq, hbp_eq]
            have : (leafStr T i).take bPlus.reverse.length =
                ((leafStr T i).take z.length).take bPlus.reverse.length := by
              rw [List.take_take, Nat.min_eq_left (by simp [hbp_len] at hltz ⊢; omega)]
            rw [this]
            exact List.take_prefix _ _
          have hvz := hvmin z hz hbp_z
          exact hzv.eq_of_length (le_antisymm hzv.length_le hvz.length_le)
      -- Show `lastPos_{T_{i-1}}(v) = lastPos_{T_{i-1}}(b⁺)` (so `≠ lastPos_{T_{i-1}}(b)`).
      have hlp_v : nodeLastPos (prefixOf T (i - 1)) v = lastPos (prefixOf T (i - 1)) bPlus := by
        have hv_ne_leaf : v ≠ leafStr T i := by
          intro hvl
          -- If `v = ℓ_i`, then `|b⁺| > |u_i|`, contradicting `b⁺` occurring in `T_{i-1}`.
          have hu_le : bPlus.length ≤ insertionPointLen T i := by
            by_contra hgt
            exact hspec.2.2 bPlus.length (by omega) (by omega)
              (by
                have hk_eq : i + 1 - bPlus.length = k - 1 := by omega
                rw [hk_eq]
                exact (lastPos_isSome_iff_isInfix (by omega)).mp hbp_occ)
          have hbp_u : bPlus.reverse <+: insertionPointStr T i := by
            have h1 := List.prefix_iff_eq_take.mp hbp_rev_leaf
            have h2 := List.prefix_iff_eq_take.mp (insertionPointStr_prefix_leafStr hiT)
            rw [h1, h2]
            have : (leafStr T i).take bPlus.reverse.length =
                ((leafStr T i).take (insertionPointStr T i).length).take bPlus.reverse.length := by
              rw [List.take_take, Nat.min_eq_left (by simp [hulen, hu_le])]
            rw [this]
            exact List.take_prefix _ _
          have hvu := hvmin (insertionPointStr T i)
            (isExplicitNode_insertionPointStr hS hi hiT) hbp_u
          have h1 := hvu.length_le
          rw [hvl, hleaf_len, hulen] at h1
          omega
        have hi1 : i = (i - 1) + 1 := by omega
        have hedge' : IsSTreeEdge (prefixOf T ((i - 1) + 1)) b.reverse v := hi1 ▸ hedge
        rcases stree_edge_step_cases hS (by omega) hedge' with
          ⟨_, hleaf⟩ | ⟨hnot_exp, heq, _⟩ | ⟨hnot_exp, rfl, y, hyedge, huy, _⟩ | he_prev
        · exact absurd hleaf (by simpa [← hi1] using hv_ne_leaf)
        · exact absurd (heq ▸ hb_exp_prev) hnot_exp
        · have h1 := nodeLastPos_eq_of_on_edge hSprev hyedge hb_bp
            (hbp_v.trans huy) (by simp [hbp_len])
          have h2 := nodeLastPos_eq_of_on_edge hSprev hyedge hedge'.isPrefix huy hedge'.len_lt
          simpa [nodeLastPos_eq_lastPos_reverse] using h2.trans h1.symm
        · have h1 := nodeLastPos_eq_of_on_edge hSprev he_prev hb_bp hbp_v (by simp [hbp_len])
          simpa [nodeLastPos_eq_lastPos_reverse] using h1.symm
      refine ⟨b.reverse, v, ?_, (List.reverse_reverse b).symm⟩
      rw [isInDi_iff_lastPos_ne hS hi hiT hedge hv_leaf, hlp_v]
      simpa [nodeLastPos_eq_lastPos_reverse] using hne
    · -- `b⁺` does not occur in `T_{i-1}`: then `b = str(u_i)^R` and `(u_i, ℓ_i) ∈ D_i`.
      have hlen_eq : b.length = insertionPointLen T i := by
        apply le_antisymm
        · by_contra hgt
          have hslice_b : slice (prefixOf T i) (i + 1 - b.length) i = b := by
            have hk_eq : i + 1 - b.length = k := by omega
            rw [hk_eq]
          exact hspec.2.2 b.length (by omega) (by omega)
            (hslice_b.symm ▸ (lastPos_isSome_iff_isInfix (by omega)).mp hsome)
        · by_contra hlt
          have hbp_le : bPlus.length ≤ insertionPointLen T i := by omega
          have hbp_suf : bPlus <:+ (insertionPointStr T i).reverse := by
            have h1 : bPlus <:+ prefixOf T i := by
              simpa [bPlus, prefixOf, List.take_take] using
                slice_isSuffix_prefixOf (T := prefixOf T i) (l := k - 1) (r := i) (by omega)
            have h2 : (insertionPointStr T i).reverse <:+ prefixOf T i := by
              have := List.reverse_suffix.mpr (insertionPointStr_prefix_leafStr hiT)
              simpa [leafStr_eq_reverse_prefixOf] using this
            exact List.suffix_of_suffix_length_le h1 h2 (by simp [hulen, hbp_le])
          have hbp_inf : bPlus <:+: prefixOf T (i - 1) :=
            hbp_suf.isInfix.trans
              (endPos_nonempty_iff_isInfix.mp (insertionPointStr_occurs_prev hi hiT))
          exact hbp_occ ((lastPos_isSome_iff_isInfix (by omega)).mpr hbp_inf)
      have hb_eq_u : b.reverse = insertionPointStr T i := by
        have h1 := List.prefix_iff_eq_take.mp hb_rev_leaf
        have h2 := List.prefix_iff_eq_take.mp (insertionPointStr_prefix_leafStr hiT)
        rw [h1, h2, List.length_reverse, hlen_eq, hulen]
      have hEdgeLeaf : IsSTreeEdge (prefixOf T i) b.reverse (leafStr T i) :=
        hb_eq_u ▸ isSTreeEdge_insertionPoint_leaf hS hi hiT
      refine ⟨b.reverse, leafStr T i, ?_, (List.reverse_reverse b).symm⟩
      rw [isInDi_iff_lastPos_ne hS hi hiT hEdgeLeaf (List.prefix_refl _)]
      have hleaf_none : nodeLastPos (prefixOf T (i - 1)) (leafStr T i) = none := by
        rw [nodeLastPos_eq_lastPos_reverse]
        rw [lastPos_eq_none_iff]
        ext j
        simp only [mem_occEndPositions_iff, Finset.notMem_empty, iff_false, not_and]
        intro hj hsuf
        have h1 := hsuf.length_le
        rw [reverse_leafStr, hlen_i, length_prefixOf (by omega)] at h1
        omega
      rw [hleaf_none]
      intro hnone
      simp only [nodeLastPos_reverse] at hnone
      rw [hnone] at hsome
      simp at hsome

end RecursiveLCST

section Corollary2

variable {α : Type*} [DecidableEq α]

/-- Tuple `(u, |str(u)|, j_u)` reported for an edge `(u, v) ∈ D_i` (`main.tex:336-340`). -/
@[ext] structure DiTuple (Node : Type*) where
  /-- Upper endpoint `u` of the edge `(u, v) ∈ D_i`. -/
  node : Node
  /-- String depth `|str(u)|` of `u`. -/
  depth : ℕ
  /-- Rightmost previous ending position `j_u = lastPos_{T_{i-1}}(u)`. -/
  prevLastPos : ℕ

/-- Update step for finding the minimum-depth `DiTuple` with `depth ≥ targetLen`. -/
@[expose] def updateBestDi {Node : Type*} (targetLen : ℕ) (t : DiTuple Node)
    (best : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  if targetLen ≤ t.depth then
    match best with
    | none => some (t.depth, t.prevLastPos)
    | some (bd, bp) =>
      if t.depth < bd then some (t.depth, t.prevLastPos) else some (bd, bp)
  else best

/-- Auxiliary linear scan finding the tuple with minimum `depth ≥ targetLen`, instrumented in
`Cslib.Algorithms.Lean.TimeM ℕ` (charging 1 unit per list element inspected). -/
@[expose] def scanMinDepthAux {Node : Type*} (targetLen : ℕ) :
    List (DiTuple Node) → Option (ℕ × ℕ) → TimeM ℕ (Option ℕ)
  | [], best => pure (best.map Prod.snd)
  | t :: ts, best => do
    TimeM.tick 1
    scanMinDepthAux targetLen ts (updateBestDi targetLen t best)

/-- Executable `O(|D_i|)` algorithm of Corollary 2 (`cor:lcst_Di_second_rightmost`,
`main.tex:333-342`): given the tuple list `{(u, |str(u)|, j_u) | (u, v) ∈ D_i}` and an index `j`,
computes `lastPos_{T_{i-1}}(T_i[j..i])`. -/
@[expose] def secondRightmostFromDi {Node : Type*} (tuples : List (DiTuple Node))
    (i j : ℕ) : TimeM ℕ (Option ℕ) :=
  scanMinDepthAux (i + 1 - j) tuples none

private theorem scanMinDepthAux_time {Node : Type*} (targetLen : ℕ)
    (ts : List (DiTuple Node)) (best : Option (ℕ × ℕ)) :
    (scanMinDepthAux targetLen ts best).time = ts.length := by
  induction ts generalizing best with
  | nil => simp [scanMinDepthAux, TimeM.time_pure]
  | cons t ts ih =>
    simp only [scanMinDepthAux, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

/-- **Corollary 2 time bound (`cor:lcst_Di_second_rightmost`, `main.tex:341`)**:
`secondRightmostFromDi` runs in exact time `tuples.length` (`O(|D_i|)`). -/
theorem secondRightmostFromDi_time_le {Node : Type*} (tuples : List (DiTuple Node)) (i j : ℕ) :
    (secondRightmostFromDi tuples i j).time = tuples.length :=
  scanMinDepthAux_time (i + 1 - j) tuples none

private theorem scanMinDepthAux_spec {Node : Type*} (targetLen : ℕ)
    (ts : List (DiTuple Node)) (best : Option (ℕ × ℕ)) :
    (∀ d p, best = some (d, p) → targetLen ≤ d) →
    match (scanMinDepthAux targetLen ts best).ret with
    | none => best = none ∧ ∀ t ∈ ts, t.depth < targetLen
    | some ans =>
      ∃ d, targetLen ≤ d ∧
        (best = some (d, ans) ∨ ∃ t ∈ ts, t.depth = d ∧ t.prevLastPos = ans) ∧
        (∀ bd bp, best = some (bd, bp) → d ≤ bd) ∧
        (∀ t ∈ ts, targetLen ≤ t.depth → d ≤ t.depth) := by
  induction ts generalizing best with
  | nil =>
    intro hbest
    simp only [scanMinDepthAux, TimeM.ret_pure]
    cases best with
    | none => simp
    | some bp =>
      rcases bp with ⟨bd, bpos⟩
      simp only [Option.map_some]
      exact ⟨bd, hbest bd bpos rfl, Or.inl rfl,
        fun _ _ h => (Prod.mk.inj (Option.some.inj h)).1.le, fun _ h => (List.not_mem_nil h).elim⟩
  | cons t ts ih =>
    intro hbest
    simp only [scanMinDepthAux, TimeM.ret_bind]
    have hbest' : ∀ d p, updateBestDi targetLen t best = some (d, p) → targetLen ≤ d := by
      intro d p h
      unfold updateBestDi at h
      split_ifs at h with htd
      · cases best with
        | none =>
          have h1 := Prod.mk.inj (Option.some.inj h)
          omega
        | some bp =>
          rcases bp with ⟨bd, bpos⟩
          dsimp only at h
          split_ifs at h
          · have h1 := Prod.mk.inj (Option.some.inj h); omega
          · have h1 := Prod.mk.inj (Option.some.inj h); exact h1.1 ▸ hbest bd bpos rfl
      · exact hbest d p h
    have hrec := ih (updateBestDi targetLen t best) hbest'
    cases hret : (scanMinDepthAux targetLen ts (updateBestDi targetLen t best)).ret with
    | none =>
      rw [hret] at hrec
      obtain ⟨hb'none, hts_lt⟩ := hrec
      have htd : t.depth < targetLen := by
        by_contra hge
        have hle : targetLen ≤ t.depth := by omega
        simp only [updateBestDi, hle, ↓reduceIte] at hb'none
        cases best with
        | none => simp at hb'none
        | some bp =>
          rcases bp with ⟨bd, bpos⟩
          dsimp only at hb'none
          split_ifs at hb'none
      have hbnone : best = none := by
        simpa [updateBestDi, not_le.mpr htd] using hb'none
      refine ⟨hbnone, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact htd
      · exact hts_lt x hmem
    | some ans =>
      rw [hret] at hrec
      obtain ⟨d, hd_ge, hd_src, hd_best', hd_ts⟩ := hrec
      refine ⟨d, hd_ge, ?_, ?_, ?_⟩
      · rcases hd_src with hb'eq | ⟨x, hxmem, hxd, hxp⟩
        · unfold updateBestDi at hb'eq
          split_ifs at hb'eq with htd
          · cases best with
            | none =>
              have h1 := Prod.mk.inj (Option.some.inj hb'eq)
              exact Or.inr ⟨t, List.mem_cons_self, h1.1, h1.2⟩
            | some bp =>
              rcases bp with ⟨bd, bpos⟩
              dsimp only at hb'eq
              split_ifs at hb'eq
              · have h1 := Prod.mk.inj (Option.some.inj hb'eq)
                exact Or.inr ⟨t, List.mem_cons_self, h1.1, h1.2⟩
              · exact Or.inl hb'eq
          · exact Or.inl hb'eq
        · exact Or.inr ⟨x, List.mem_cons_of_mem t hxmem, hxd, hxp⟩
      · intro bd bp hb
        by_cases htd : targetLen ≤ t.depth
        · simp only [updateBestDi, htd, ↓reduceIte, hb] at hd_best'
          by_cases hlt : t.depth < bd
          · simp only [hlt, ↓reduceIte] at hd_best'
            have := hd_best' t.depth t.prevLastPos rfl
            omega
          · simp only [hlt, ↓reduceIte] at hd_best'
            exact hd_best' bd bp rfl
        · simp only [updateBestDi, htd, ↓reduceIte] at hd_best'
          exact hd_best' bd bp hb
      · intro x hx hxd
        rcases List.mem_cons.mp hx with rfl | hmem
        · simp only [updateBestDi, hxd, ↓reduceIte] at hd_best'
          cases best with
          | none => exact hd_best' x.depth x.prevLastPos rfl
          | some bp =>
            rcases bp with ⟨bd, bpos⟩
            dsimp only at hd_best'
            by_cases hlt : x.depth < bd
            · simp only [hlt, ↓reduceIte] at hd_best'
              exact hd_best' x.depth x.prevLastPos rfl
            · simp only [hlt, ↓reduceIte] at hd_best'
              have := hd_best' bd bpos rfl
              omega
        · exact hd_ts x hmem hxd

/-- Predicate asserting that `tuples` is a valid list of `(u, |str(u)|, lastPos_{T_{i-1}}(u))`
tuples representing the exact set `D_i` (`main.tex:336-340`). -/
@[expose] def RepresentsDi {Node : Type*} (T : List α) (i : ℕ) (nodeStr : Node → List α)
    (tuples : List (DiTuple Node)) : Prop :=
  (∀ t ∈ tuples, ∃ v, IsInDi T i (nodeStr t.node) v ∧
    t.depth = (nodeStr t.node).length ∧
    nodeLastPos (prefixOf T (i - 1)) (nodeStr t.node) = some t.prevLastPos) ∧
  (∀ u v, IsInDi T i u v → ∃ t ∈ tuples, nodeStr t.node = u)

/-- **Corollary 2 correctness (`cor:lcst_Di_second_rightmost`, `main.tex:335-342`)**:
Given a tuple list representing `D_i` (`1 ≤ i < |T|`), for any integer `j`,
`(secondRightmostFromDi tuples i j).ret` equals `lastPos_{T_{i-1}}(T_i[j..i])`. -/
theorem secondRightmostFromDi_correct {Node : Type*} {T : List α} (hS : HasLeadingSentinel T)
    {i : ℕ} (hi : 0 < i) (hiT : i < T.length) {nodeStr : Node → List α}
    {tuples : List (DiTuple Node)} (hrep : RepresentsDi T i nodeStr tuples) (j : ℕ) :
    (secondRightmostFromDi tuples i j).ret =
      lastPos (prefixOf T (i - 1)) (slice (prefixOf T i) j i) := by
  have hlen_i : (prefixOf T i).length = i + 1 := length_prefixOf hiT
  have hlen_prev : (prefixOf T (i - 1)).length = i := by
    rw [length_prefixOf (by omega)]; omega
  have hspec := insertionPointLen_spec hi hiT
  have hulen := length_insertionPointStr hi hiT
  have htarget_len : (slice (prefixOf T i) j i).length = i + 1 - j := by
    by_cases hji : j ≤ i
    · exact length_slice hji (by omega)
    · rw [slice_of_gt (by omega), List.length_nil]; omega
  -- Helper: `(u_i, ℓ_i) ∈ D_i`, so `insertionPointLen T i` appears as some tuple's depth.
  have hu_in_Di : IsInDi T i (insertionPointStr T i) (leafStr T i) := by
    have hEdge := isSTreeEdge_insertionPoint_leaf hS hi hiT
    rw [isInDi_iff_lastPos_ne hS hi hiT hEdge (List.prefix_refl _)]
    have hu_some : (nodeLastPos (prefixOf T (i - 1)) (insertionPointStr T i)).isSome := by
      rw [nodeLastPos_eq_lastPos_reverse]
      exact (lastPos_isSome_iff_isInfix (by omega)).mpr
        (endPos_nonempty_iff_isInfix.mp (insertionPointStr_occurs_prev hi hiT))
    have hl_none : nodeLastPos (prefixOf T (i - 1)) (leafStr T i) = none := by
      rw [nodeLastPos_eq_lastPos_reverse]
      rw [lastPos_eq_none_iff]
      ext m
      simp only [mem_occEndPositions_iff, Finset.notMem_empty, iff_false, not_and]
      intro hm hsuf
      have h1 := hsuf.length_le
      rw [reverse_leafStr, hlen_i, length_prefixOf (by omega)] at h1
      omega
    rw [hl_none]
    intro hnone; rw [hnone] at hu_some; simp at hu_some
  have hscan := scanMinDepthAux_spec (i + 1 - j) tuples none (fun _ _ h => by simp at h)
  unfold secondRightmostFromDi
  cases hret : (scanMinDepthAux (i + 1 - j) tuples none).ret with
  | none =>
    rw [hret] at hscan
    obtain ⟨_, hall_lt⟩ := hscan
    obtain ⟨tu, htu_mem, htu_str⟩ := hrep.2 _ _ hu_in_Di
    obtain ⟨_, _, htu_depth, _⟩ := hrep.1 tu htu_mem
    have htu_len : tu.depth = insertionPointLen T i := by rw [htu_depth, htu_str, hulen]
    have hlt_target : insertionPointLen T i < i + 1 - j := htu_len ▸ hall_lt tu htu_mem
    have hnot_inf : ¬ (slice (prefixOf T i) j i <:+: prefixOf T (i - 1)) := by
      have hj_eq : i + 1 - (i + 1 - j) = j := by omega
      have h1 := hspec.2.2 (i + 1 - j) hlt_target (by omega)
      rwa [hj_eq] at h1
    symm
    cases hlp : lastPos (prefixOf T (i - 1)) (slice (prefixOf T i) j i) with
    | none => rfl
    | some m =>
      exact absurd ((lastPos_isSome_iff_isInfix (by omega)).mp (by simp [hlp])) hnot_inf
  | some ans =>
    rw [hret] at hscan
    obtain ⟨d, hd_ge, hd_src, _, hd_min⟩ := hscan
    rcases hd_src with hnone | ⟨t, ht_mem, htd, htp⟩
    · simp at hnone
    · obtain ⟨v, ht_Di, ht_depth, ht_lp⟩ := hrep.1 t ht_mem
      have hd_str_len : (nodeStr t.node).length = d := by omega
      have ht_bi : MemBi T i (nodeStr t.node).reverse := ⟨nodeStr t.node, v, ht_Di, rfl⟩
      obtain ⟨k_t, hk_t1, hk_tle, hbt_slice, hbt_some, _⟩ :=
        (lcst_Di_lastpos_change hS hi hiT _).mp ht_bi
      have hkt_eq : k_t = i + 1 - d := by
        have hlen_bt : (nodeStr t.node).reverse.length = i + 1 - k_t := by
          rw [hbt_slice]
          by_cases hke : k_t = i + 1
          · subst hke; simp [slice_of_gt (Nat.lt_succ_self i)]
          · exact length_slice (by omega) (by omega)
        rw [List.length_reverse, hd_str_len] at hlen_bt
        omega
      -- Every suffix length `L` with `i + 1 - j ≤ L < d` does NOT belong to `ℬ_i`,
      -- so `lastPos_{T_{i-1}}` is constant from length `i + 1 - j` up to `d`!
      have hd_le_i : d ≤ i := by omega
      have hconst : ∀ m, i + 1 - j + m ≤ d →
          lastPos (prefixOf T (i - 1)) (slice (prefixOf T i) (i + 1 - (i + 1 - j + m)) i) =
          lastPos (prefixOf T (i - 1)) (slice (prefixOf T i) (i + 1 - d) i) := by
        intro m
        have hback : ∀ r, r ≤ d - (i + 1 - j) →
            lastPos (prefixOf T (i - 1)) (slice (prefixOf T i) (i + 1 - (d - r)) i) =
            lastPos (prefixOf T (i - 1)) (slice (prefixOf T i) (i + 1 - d) i) := by
          intro r
          induction r with
          | zero => intro _; simp
          | succ r ih =>
            intro hrle
            set L := d - (r + 1)
            set kL := i + 1 - L
            have hkL_eq : kL - 1 = i + 1 - (d - r) := by omega
            have hL_lt_d : L < d := by omega
            have hL_ge : i + 1 - j ≤ L := by omega
            have hL_not_Bi : ¬ MemBi T i (slice (prefixOf T i) kL i) := by
              intro hmem
              obtain ⟨u', v', hDi', hrev⟩ := hmem
              obtain ⟨t', ht'_mem, ht'_str⟩ := hrep.2 u' v' hDi'
              obtain ⟨_, _, ht'_depth, _⟩ := hrep.1 t' ht'_mem
              have hu'_len : t'.depth = L := by
                have h1 := congrArg List.length hrev
                rw [List.length_reverse, ← ht'_str, ← ht'_depth] at h1
                have h2 : (slice (prefixOf T i) kL i).length = L := by
                  by_cases hL0 : L = 0
                  · have hkL_eq' : kL = i + 1 := by omega
                    rw [hL0, hkL_eq', slice_of_gt (Nat.lt_succ_self i), List.length_nil]
                  · rw [length_slice (by omega) (by omega)]; omega
                omega
              have := hd_min t' ht'_mem (by omega)
              omega
            have hL_some : (lastPos (prefixOf T (i - 1)) (slice (prefixOf T i) kL i)).isSome := by
              have hsuf_bt : slice (prefixOf T i) kL i <:+ slice (prefixOf T i) k_t i := by
                have h1 : slice (prefixOf T i) kL i <:+ prefixOf T i := by
                  simpa [prefixOf, List.take_take] using
                    slice_isSuffix_prefixOf (T := prefixOf T i) (l := kL) (r := i) (by omega)
                have h2 : slice (prefixOf T i) k_t i <:+ prefixOf T i := by
                  simpa [prefixOf, List.take_take] using
                    slice_isSuffix_prefixOf (T := prefixOf T i) (l := k_t) (r := i) (by omega)
                have hlen1 : (slice (prefixOf T i) kL i).length = L := by
                  by_cases hL0 : L = 0
                  · have hkL_eq' : kL = i + 1 := by omega
                    rw [hL0, hkL_eq', slice_of_gt (Nat.lt_succ_self i), List.length_nil]
                  · rw [length_slice (by omega) (by omega)]; omega
                have hlen2 : (slice (prefixOf T i) k_t i).length = d := by
                  rw [← hbt_slice, List.length_reverse, hd_str_len]
                exact List.suffix_of_suffix_length_le h1 h2 (by omega)
              exact lastPos_isSome_of_suffix hsuf_bt (hbt_slice ▸ hbt_some)
            have hstep_eq : lastPos (prefixOf T (i - 1)) (slice (prefixOf T i) kL i) =
                lastPos (prefixOf T (i - 1)) (slice (prefixOf T i) (kL - 1) i) := by
              by_contra hneq
              exact hL_not_Bi ((lcst_Di_lastpos_change hS hi hiT _).mpr
                ⟨kL, by omega, by omega, rfl, hL_some, hneq⟩)
            rw [hstep_eq, hkL_eq]
            exact ih (by omega)
        intro hmle
        have h1 := hback (d - (i + 1 - j + m)) (by omega)
        have hidx : d - (d - (i + 1 - j + m)) = i + 1 - j + m := by omega
        rwa [hidx] at h1
      have h0 := hconst 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hslice_j : slice (prefixOf T i) (i + 1 - (i + 1 - j)) i = slice (prefixOf T i) j i := by
        by_cases hji : j ≤ i
        · congr 1; omega
        · have hj0 : i + 1 - j = 0 := by omega
          rw [hj0, Nat.sub_zero, slice_of_gt (Nat.lt_succ_self i), slice_of_gt (by omega)]
      rw [← hslice_j, h0, ← hkt_eq, ← hbt_slice]
      simpa [nodeLastPos_eq_lastPos_reverse, htp] using ht_lp.symm

end Corollary2

end Papers.arxiv_2607_00612
