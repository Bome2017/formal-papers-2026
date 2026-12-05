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

public import Papers.arxiv_2607_00612.OnlineSuffixTree

import Mathlib.Data.List.Infix

/-!
# Ancestor Relations and Loop Specifications for `OnlineSTree.step`

This module defines the parent-chain ancestor relation `OnlineSTree.IsAncestor`, the maximum
out-degree `OnlineSTree.maxOutDeg`, transition-count update identities, and the exact functional
and complexity specifications of `OnlineSTree.loop1` and `OnlineSTree.loop2`. These feed into
`OnlineSuffixTreeInv.lean` (full invariant preservation of `OnlineSTree.step`) and
`WeinerComplexity.lean` (Theorem 1, `thm:weiner`).

## Main definitions

* `Papers.arxiv_2607_00612.OnlineSTree.IsAncestor`: parent-chain ancestor relation in
  `OnlineSTree`.
* `Papers.arxiv_2607_00612.OnlineSTree.maxOutDeg`: maximum out-degree over `trans` and
  `children` maps of all nodes.

## Main results

* `Papers.arxiv_2607_00612.OnlineSTree.Inv.isAncestor_iff_longestWord_isSuffix`: parent-chain
  ancestry coincides with suffix inclusion of longest words.
* `Papers.arxiv_2607_00612.OnlineSTree.loop1_spec`: exact functional specification, transition
  count increment, and `O(log maxOutDeg)` per-iteration cost of `loop1`.
* `Papers.arxiv_2607_00612.OnlineSTree.loop2_spec`: exact functional specification, witness
  `Finset`, transition-count preservation, and `O(log maxOutDeg)` per-iteration cost of `loop2`.

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
* Peter Weiner, *Linear pattern matching algorithms*, FOCS 1973, pp. 1–11.
* Anselm Blumer, Janet Blumer, David Haussler, Andrzej Ehrenfeucht, M. T. Chen, Joel Seiferas,
  *The smallest automaton recognizing the subwords of a text*, TCS 40, pp. 31–55, 1985.
-/

public section

namespace Papers.arxiv_2607_00612

namespace OnlineSTree

open Cslib.Algorithms.Lean

section Ancestors

variable {α : Type*} [LinearOrder α]

/-- `IsAncestor nodes u v` holds when `u` is reachable from `v` via zero or more `parent` hops. -/
inductive IsAncestor (nodes : Array (STNode α)) : ℕ → ℕ → Prop where
  | refl (v : ℕ) : IsAncestor nodes v v
  | step {u p v : ℕ} (hp : (getNode nodes v).parent = some p)
      (hrest : IsAncestor nodes u p) : IsAncestor nodes u v

omit [LinearOrder α] in
theorem IsAncestor.trans {nodes : Array (STNode α)} {a b c : ℕ}
    (h1 : IsAncestor nodes a b) (h2 : IsAncestor nodes b c) : IsAncestor nodes a c := by
  induction h2 with
  | refl => exact h1
  | step hp _ ih => exact IsAncestor.step hp ih

theorem IsAncestor.len_le {st : OnlineSTree α} {T : List α} (h : Inv st T) {u v : ℕ}
    (hv : v < st.nodes.size) (hanc : IsAncestor st.nodes u v) :
    u < st.nodes.size ∧ (getNode st.nodes u).len ≤ (getNode st.nodes v).len := by
  induction hanc with
  | refl => exact ⟨hv, le_rfl⟩
  | step hp _ ih =>
    obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf _ hv).2 _ hp
    obtain ⟨hu_lt, hu_le⟩ := ih hp_lt
    exact ⟨hu_lt, hu_le.trans hp_len.le⟩

theorem IsAncestor.longestWord_isSuffix {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {u v : ℕ} (hv : v < st.nodes.size) (hanc : IsAncestor st.nodes u v) :
    longestWord st u <:+ longestWord st v := by
  induction hanc with
  | refl => exact List.suffix_refl _
  | step hp _ ih =>
    obtain ⟨hp_lt, _⟩ := (h.parent_wf _ hv).2 _ hp
    exact (ih hp_lt).trans (h.parent_isSuffix _ hv _ hp)

theorem Inv.isAncestor_iff_longestWord_isSuffix {st : OnlineSTree α} {T : List α} (h : Inv st T)
    {u v : ℕ} (hu : u < st.nodes.size) (hv : v < st.nodes.size) :
    IsAncestor st.nodes u v ↔ longestWord st u <:+ longestWord st v := by
  constructor
  · exact IsAncestor.longestWord_isSuffix h hv
  · intro hsuf
    have haux : ∀ d (z : ℕ), z < st.nodes.size → (getNode st.nodes z).len ≤ d →
        longestWord st u <:+ longestWord st z → IsAncestor st.nodes u z := by
      intro d
      induction d with
      | zero =>
        intro z hz hle hsufz
        have hzlen : (getNode st.nodes z).len = 0 := by omega
        have hz0 : z = 0 := by
          by_contra hne
          cases hp : (getNode st.nodes z).parent with
          | none => exact hne ((h.parent_wf z hz).1.mpr hp)
          | some p =>
            have := ((h.parent_wf z hz).2 p hp).2
            omega
        subst hz0
        have hulen : (longestWord st u).length = 0 := by
          have := hsufz.length_le
          rw [h.length_longestWord hz, h.root_len] at this
          omega
        have hu_nil : longestWord st u = [] := List.eq_nil_of_length_eq_zero hulen
        have hu_walk := (h.longest_mem u hu).1
        rw [hu_nil] at hu_walk
        have hu0 : u = 0 := Option.some.inj hu_walk.symm
        subst hu0
        exact IsAncestor.refl 0
      | succ d ih =>
        intro z hz hle hsufz
        by_cases huz : u = z
        · subst huz; exact IsAncestor.refl _
        · have hz_ne0 : z ≠ 0 := by
            intro hz0; subst hz0
            have hulen : (longestWord st u).length = 0 := by
              have := hsufz.length_le
              rw [h.length_longestWord hz, h.root_len] at this
              omega
            have hu_nil : longestWord st u = [] := List.eq_nil_of_length_eq_zero hulen
            have hu_walk := (h.longest_mem u hu).1
            rw [hu_nil] at hu_walk
            exact huz (Option.some.inj hu_walk.symm)
          obtain ⟨p, hp⟩ : ∃ p, (getNode st.nodes z).parent = some p := by
            cases hpar : (getNode st.nodes z).parent with
            | none => exact absurd ((h.parent_wf z hz).1.mpr hpar) hz_ne0
            | some p => exact ⟨p, rfl⟩
          obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf z hz).2 p hp
          have hulen_le_p : (getNode st.nodes u).len ≤ (getNode st.nodes p).len := by
            by_contra hgt
            have hu_in_z : dawgWalk st.nodes 0 (longestWord st u) = some z := by
              rw [h.state_class z hz, hp, h.length_longestWord hu]
              exact ⟨hsufz, by omega⟩
            exact huz (Option.some.inj ((h.longest_mem u hu).1.symm.trans hu_in_z))
          have hu_suf_p : longestWord st u <:+ longestWord st p :=
            List.suffix_of_suffix_length_le hsufz (h.parent_isSuffix z hz p hp)
              (by rw [h.length_longestWord hu, h.length_longestWord hp_lt]; exact hulen_le_p)
          exact IsAncestor.step hp (ih p hp_lt (by omega) hu_suf_p)
    exact haux (getNode st.nodes v).len v hv le_rfl hsuf

/-- `longestWord st st.last = T`. -/
theorem Inv.longestWord_last {st : OnlineSTree α} {T : List α} (h : Inv st T) :
    longestWord st st.last = T := by
  have h1 := (h.state_class st.last h.last_lt T).mp h.last_walk
  have hlen1 : (longestWord st st.last).length ≤ T.length := by
    rw [h.length_longestWord h.last_lt]
    have := h.bounds st.last h.last_lt
    omega
  exact (h1.1.eq_of_length (le_antisymm h1.1.length_le hlen1)).symm

/-- A word `w` is a suffix of `T` iff it walks to some ancestor of `st.last`. -/
theorem Inv.isSuffix_iff_dawgWalk_ancestor {st : OnlineSTree α} {T : List α} (h : Inv st T)
    (w : List α) :
    w <:+ T ↔ ∃ u, IsAncestor st.nodes u st.last ∧ dawgWalk st.nodes 0 w = some u := by
  constructor
  · intro hsuf
    have hw_ne : (endPos T w).Nonempty := by
      refine ⟨T.length, mem_endPos_iff.mpr ⟨le_rfl, ?_⟩⟩
      rwa [List.take_length]
    obtain ⟨u, hu_walk⟩ := Option.isSome_iff_exists.mp ((h.lang w).mpr hw_ne)
    have hu_lt : u < st.nodes.size := by
      have haux : ∀ s v, v < st.nodes.size → dawgWalk st.nodes v s = some u →
        u < st.nodes.size := by
        intro s; induction s with
        | nil => intro v hv hw; simp only [dawgWalk_nil, Option.some.injEq] at hw; exact hw ▸ hv
        | cons a as ih =>
          intro v hv hw; simp only [dawgWalk_cons] at hw
          cases hl : AVLMap.lookup a (getNode st.nodes v).trans with
          | none => simp [hl] at hw
          | some v' => simp only [hl] at hw; exact ih v' (h.trans_lt v hv a v' hl) hw
      exact haux w 0 h.root_pos hu_walk
    have hmax := h.longest_mem u hu_lt
    have hep : endPos T w = endPos T (longestWord st u) :=
      (h.endPos_iff w (longestWord st u) hw_ne hmax.2.nonempty).mp (hu_walk.trans hmax.1.symm)
    have hT_mem : T.length ∈ endPos T (longestWord st u) := by
      rw [← hep]; exact mem_endPos_iff.mpr ⟨le_rfl, by rwa [List.take_length]⟩
    have hu_suf_T : longestWord st u <:+ T := by
      have := (mem_endPos_iff.mp hT_mem).2
      rwa [List.take_length] at this
    refine ⟨u, (h.isAncestor_iff_longestWord_isSuffix hu_lt h.last_lt).mpr ?_, hu_walk⟩
    rwa [h.longestWord_last]
  · rintro ⟨u, hanc, hwalk⟩
    obtain ⟨hu_lt, _⟩ := hanc.len_le h h.last_lt
    have hw_suf_u := ((h.state_class u hu_lt w).mp hwalk).1
    exact hw_suf_u.trans (h.longestWord_last ▸ hanc.longestWord_isSuffix h h.last_lt)

/-- Walking `w` in `st` always lands at `< st.nodes.size`. -/
theorem Inv.dawgWalk_lt {st : OnlineSTree α} {T : List α} (h : Inv st T) {v u : ℕ} {w : List α}
    (hv : v < st.nodes.size) (hw : dawgWalk st.nodes v w = some u) : u < st.nodes.size := by
  induction w generalizing v with
  | nil => simp only [dawgWalk_nil, Option.some.injEq] at hw; exact hw ▸ hv
  | cons a as ih =>
    simp only [dawgWalk_cons] at hw
    cases hl : AVLMap.lookup a (getNode st.nodes v).trans with
    | none => simp [hl] at hw
    | some v' => simp only [hl] at hw; exact ih (h.trans_lt v hv a v' hl) hw

/-- If `u, v` are both ancestors of `z` and `len u ≤ len v`, then `u` is an ancestor of `v`. -/
theorem IsAncestor.of_len_le {st : OnlineSTree α} {T : List α} (h : Inv st T) {u v z : ℕ}
    (hz : z < st.nodes.size) (hu : IsAncestor st.nodes u z) (hv : IsAncestor st.nodes v z)
    (hle : (getNode st.nodes u).len ≤ (getNode st.nodes v).len) :
    IsAncestor st.nodes u v := by
  obtain ⟨hu_lt, _⟩ := hu.len_le h hz
  obtain ⟨hv_lt, _⟩ := hv.len_le h hz
  rw [h.isAncestor_iff_longestWord_isSuffix hu_lt hv_lt]
  exact List.suffix_of_suffix_length_le (hu.longestWord_isSuffix h hz)
    (hv.longestWord_isSuffix h hz)
    (by rw [h.length_longestWord hu_lt, h.length_longestWord hv_lt]; exact hle)

theorem IsAncestor.eq_of_len_eq {st : OnlineSTree α} {T : List α} (h : Inv st T) {u v z : ℕ}
    (hz : z < st.nodes.size) (hu : IsAncestor st.nodes u z) (hv : IsAncestor st.nodes v z)
    (heq : (getNode st.nodes u).len = (getNode st.nodes v).len) : u = v := by
  obtain ⟨hu_lt, _⟩ := hu.len_le h hz
  obtain ⟨hv_lt, _⟩ := hv.len_le h hz
  have h1 : IsAncestor st.nodes u v := IsAncestor.of_len_le h hz hu hv heq.le
  have h2 : IsAncestor st.nodes v u := IsAncestor.of_len_le h hz hv hu heq.symm.le
  have hs1 := h1.longestWord_isSuffix h hv_lt
  have hlw : longestWord st u = longestWord st v :=
    hs1.eq_of_length (by rw [h.length_longestWord hu_lt, h.length_longestWord hv_lt, heq])
  exact h.nodeStr_inj hu_lt hv_lt (by simp [nodeStr_eq_reverse_longestWord, hlw])

/-- Maximum out-degree (`trans.size` or `children.size`) of any node in `nodes`. -/
@[expose] def maxOutDeg (nodes : Array (STNode α)) : ℕ :=
  nodes.foldl (fun acc nd => max acc (max nd.trans.size nd.children.size)) 0

omit [LinearOrder α] in
theorem maxOutDeg_eq (nodes : Array (STNode α)) :
    maxOutDeg nodes =
      nodes.foldl (fun acc nd => max acc (max nd.trans.size nd.children.size)) 0 := rfl

omit [LinearOrder α] in
theorem size_le_maxOutDeg_aux (l : List (STNode α)) (init : ℕ) :
    init ≤ l.foldl (fun acc nd => max acc (max nd.trans.size nd.children.size)) init ∧
    ∀ nd ∈ l, nd.trans.size ≤
        l.foldl (fun acc nd => max acc (max nd.trans.size nd.children.size)) init ∧
      nd.children.size ≤
        l.foldl (fun acc nd => max acc (max nd.trans.size nd.children.size)) init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨hinit, hxs⟩ := ih (max init (max x.trans.size x.children.size))
    refine ⟨le_trans (le_max_left _ _) hinit, fun nd hnd => ?_⟩
    rcases List.mem_cons.mp hnd with rfl | hmem
    · exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hinit,
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hinit⟩
    · exact hxs nd hmem

omit [LinearOrder α] in
theorem trans_size_le_maxOutDeg {nodes : Array (STNode α)} {v : ℕ} (hv : v < nodes.size) :
    (getNode nodes v).trans.size ≤ maxOutDeg nodes ∧
    (getNode nodes v).children.size ≤ maxOutDeg nodes := by
  unfold maxOutDeg
  rw [← Array.foldl_toList, getNode_eq hv]
  exact (size_le_maxOutDeg_aux nodes.toList 0).2 nodes[v] (Array.getElem_mem_toList hv)

omit [LinearOrder α] in
/-- Helper: `totalTrans` after updating a single node's `trans` map. -/
theorem totalTrans_setNode {nodes : Array (STNode α)} {v : ℕ} (hv : v < nodes.size)
    (nd : STNode α) :
    totalTrans (setNode nodes v nd) + (getNode nodes v).trans.size =
      totalTrans nodes + nd.trans.size := by
  rw [totalTrans_eq_list_sum, totalTrans_eq_list_sum, setNode_eq_set hv]
  simp only [Array.toList_set, getNode_eq hv]
  have hv' : v < nodes.toList.length := by simpa using hv
  have haux : ∀ (l : List (STNode α)) (idx : ℕ) (hidx : idx < l.length) (x : STNode α),
      ((l.set idx x).map fun n => n.trans.size).sum + l[idx].trans.size =
        (l.map fun n => n.trans.size).sum + x.trans.size := by
    intro l
    induction l with
    | nil => intro idx hidx; simp at hidx
    | cons a as ih =>
      intro idx hidx x
      cases idx with
      | zero => simp; omega
      | succ j =>
        have hj : j < as.length := by simpa using Nat.lt_of_succ_lt_succ hidx
        simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        have := ih j hj x
        omega
  exact haux nodes.toList v hv' nd

omit [LinearOrder α] in
theorem totalTrans_push (nodes : Array (STNode α)) (nd : STNode α) :
    totalTrans (nodes.push nd) = totalTrans nodes + nd.trans.size := by
  rw [totalTrans_eq_list_sum, totalTrans_eq_list_sum]
  simp [Array.toList_push]

omit [LinearOrder α] in
theorem totalChildren_setNode {nodes : Array (STNode α)} {v : ℕ} (hv : v < nodes.size)
    (nd : STNode α) :
    totalChildren (setNode nodes v nd) + (getNode nodes v).children.size =
      totalChildren nodes + nd.children.size := by
  rw [totalChildren_eq_list_sum, totalChildren_eq_list_sum, setNode_eq_set hv]
  simp only [Array.toList_set, getNode_eq hv]
  have hv' : v < nodes.toList.length := by simpa using hv
  have haux : ∀ (l : List (STNode α)) (idx : ℕ) (hidx : idx < l.length) (x : STNode α),
      ((l.set idx x).map fun n => n.children.size).sum + l[idx].children.size =
        (l.map fun n => n.children.size).sum + x.children.size := by
    intro l
    induction l with
    | nil => intro idx hidx; simp at hidx
    | cons a as ih =>
      intro idx hidx x
      cases idx with
      | zero => simp; omega
      | succ j =>
        have hj : j < as.length := by simpa using Nat.lt_of_succ_lt_succ hidx
        simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        have := ih j hj x
        omega
  exact haux nodes.toList v hv' nd

omit [LinearOrder α] in
theorem totalChildren_push (nodes : Array (STNode α)) (nd : STNode α) :
    totalChildren (nodes.push nd) = totalChildren nodes + nd.children.size := by
  rw [totalChildren_eq_list_sum, totalChildren_eq_list_sum]
  simp [Array.toList_push]

end Ancestors

section LoopSpecs

variable {α : Type*} [LinearOrder α]

/-- Exact specification of `loop1`: walks up the parent chain from `pOpt`, adding `c ↦ cur`
transitions to every node without a `c`-transition until hitting a node with an existing
`c`-transition or running off root `0`. -/
theorem loop1_spec {st : OnlineSTree α} {T : List α} (h : Inv st T) (c : α)
    {cur : ℕ} (hcur : cur = st.nodes.size)
    (fuel : ℕ) (nodes : Array (STNode α)) (pOpt : Option ℕ) (steps : ℕ)
    (hsize : nodes.size = st.nodes.size + 1)
    (hcur_nd : getNode nodes cur = ⟨T.length + 1, none, T.length + 1, .nil, .nil⟩)
    (hfields : ∀ v < st.nodes.size,
      (getNode nodes v).len = (getNode st.nodes v).len ∧
      (getNode nodes v).parent = (getNode st.nodes v).parent ∧
      (getNode nodes v).firstEndPos = (getNode st.nodes v).firstEndPos ∧
      (getNode nodes v).children = (getNode st.nodes v).children ∧
      (getNode nodes v).trans.Valid)
    (hp_valid : ∀ p, pOpt = some p → p < st.nodes.size ∧ (getNode st.nodes p).len < fuel)
    (htrans_anc : ∀ v < st.nodes.size,
      (∀ p, pOpt = some p → IsAncestor st.nodes v p →
        (getNode nodes v).trans = (getNode st.nodes v).trans))
    (htrans_pos : ∀ v < st.nodes.size,
      IsAncestor st.nodes v st.last →
      (∀ p, pOpt = some p → (getNode st.nodes p).len < (getNode st.nodes v).len) →
      AVLMap.lookup c (getNode nodes v).trans = some cur)
    (htrans_neg : ∀ v < st.nodes.size, ∀ a,
      ¬ (a = c ∧ IsAncestor st.nodes v st.last ∧
        ∀ p, pOpt = some p → (getNode st.nodes p).len < (getNode st.nodes v).len) →
      AVLMap.lookup a (getNode nodes v).trans = AVLMap.lookup a (getNode st.nodes v).trans)
    (hp_anc : ∀ p, pOpt = some p → IsAncestor st.nodes p st.last)
    (hnone_above : ∀ v, IsAncestor st.nodes v st.last →
      (∀ p, pOpt = some p → (getNode st.nodes p).len < (getNode st.nodes v).len) →
      AVLMap.lookup c (getNode st.nodes v).trans = none)
    (hsize_inc : ∀ v < st.nodes.size,
      (getNode nodes v).trans.size ≤ (getNode st.nodes v).trans.size + 1) :
    let res := loop1 c cur fuel nodes pOpt steps
    let nodes1 := res.ret.1
    let stopOpt := res.ret.2.1
    let steps' := res.ret.2.2
    nodes1.size = st.nodes.size + 1 ∧
    getNode nodes1 cur = ⟨T.length + 1, none, T.length + 1, .nil, .nil⟩ ∧
    (∀ v < st.nodes.size,
      (getNode nodes1 v).len = (getNode st.nodes v).len ∧
      (getNode nodes1 v).parent = (getNode st.nodes v).parent ∧
      (getNode nodes1 v).firstEndPos = (getNode st.nodes v).firstEndPos ∧
      (getNode nodes1 v).children = (getNode st.nodes v).children ∧
      (getNode nodes1 v).trans.Valid) ∧
    (∀ pid, stopOpt = some pid →
      pid < st.nodes.size ∧ IsAncestor st.nodes pid st.last ∧
      (AVLMap.lookup c (getNode st.nodes pid).trans).isSome) ∧
    (∀ v, IsAncestor st.nodes v st.last →
      (∀ pid, stopOpt = some pid → (getNode st.nodes pid).len < (getNode st.nodes v).len) →
      AVLMap.lookup c (getNode st.nodes v).trans = none) ∧
    (∀ v < st.nodes.size,
      IsAncestor st.nodes v st.last →
      (∀ pid, stopOpt = some pid → (getNode st.nodes pid).len < (getNode st.nodes v).len) →
      AVLMap.lookup c (getNode nodes1 v).trans = some cur) ∧
    (∀ v < st.nodes.size, ∀ a,
      ¬ (a = c ∧ IsAncestor st.nodes v st.last ∧
        ∀ pid, stopOpt = some pid → (getNode st.nodes pid).len < (getNode st.nodes v).len) →
      AVLMap.lookup a (getNode nodes1 v).trans = AVLMap.lookup a (getNode st.nodes v).trans) ∧
    (∀ v < st.nodes.size, ∀ a, a ∈ (getNode nodes1 v).trans.keys → a = c ∨ a ∈ T) ∧
    (∀ v < st.nodes.size, (getNode nodes1 v).trans.size ≤ (getNode st.nodes v).trans.size + 1) ∧
    steps ≤ steps' ∧
    totalTrans nodes1 = totalTrans nodes + (steps' - steps) ∧
    res.time ≤ (steps' - steps + 1) * (4 * Nat.log 2 (maxOutDeg st.nodes + 1) + 3) := by
  induction fuel generalizing nodes pOpt steps with
  | zero =>
    cases pOpt with
    | none =>
      refine ⟨hsize, hcur_nd, hfields, fun _ h => by simp [loop1_zero] at h,
        by simpa [loop1_zero] using hnone_above, by simpa [loop1_zero] using htrans_pos,
        by simpa [loop1_zero] using htrans_neg, ?_, by simpa [loop1_zero] using hsize_inc,
        le_rfl, by simp [loop1_zero], by simp [loop1_zero]⟩
      intro v hv a ha
      have hval := (hfields v hv).2.2.2.2
      have hsome := (AVLMap.lookup_isSome_iff_mem_keys hval a).mpr ha
      by_cases hac : a = c
      · exact Or.inl hac
      · rw [htrans_neg v hv a (fun h1 => hac h1.1)] at hsome
        exact Or.inr (h.trans_keys_mem v hv a
          ((AVLMap.lookup_isSome_iff_mem_keys (h.valid_maps v hv).1 a).mp hsome))
    | some pid =>
      exfalso
      have := (hp_valid pid rfl).2
      omega
  | succ fuel ih =>
    cases pOpt with
    | none =>
      refine ⟨hsize, hcur_nd, hfields, fun _ h => by simp [loop1_succ_none] at h,
        by simpa [loop1_succ_none] using hnone_above, by simpa [loop1_succ_none] using htrans_pos,
        by simpa [loop1_succ_none] using htrans_neg, ?_, by simpa [loop1_succ_none] using hsize_inc,
        le_rfl, by simp [loop1_succ_none], by simp [loop1_succ_none]⟩
      intro v hv a ha
      have hval := (hfields v hv).2.2.2.2
      have hsome := (AVLMap.lookup_isSome_iff_mem_keys hval a).mpr ha
      by_cases hac : a = c
      · exact Or.inl hac
      · rw [htrans_neg v hv a (fun h1 => hac h1.1)] at hsome
        exact Or.inr (h.trans_keys_mem v hv a
          ((AVLMap.lookup_isSome_iff_mem_keys (h.valid_maps v hv).1 a).mp hsome))
    | some pid =>
      obtain ⟨hpid_lt, hpid_fuel⟩ := hp_valid pid rfl
      have hpid_anc := hp_anc pid rfl
      have hpid_tr : (getNode nodes pid).trans = (getNode st.nodes pid).trans :=
        htrans_anc pid hpid_lt pid rfl (IsAncestor.refl pid)
      have hpid_f := hfields pid hpid_lt
      have hcost_l : AVLMap.lookupCost c (getNode nodes pid).trans ≤
          2 * Nat.log 2 (maxOutDeg st.nodes + 1) + 1 := by
        rw [hpid_tr]
        have h1 := AVLMap.lookupCost_le (h.valid_maps pid hpid_lt).1 c
        have h2 := (trans_size_le_maxOutDeg hpid_lt).1
        have h3 : Nat.log 2 ((getNode st.nodes pid).trans.size + 1) ≤
            Nat.log 2 (maxOutDeg st.nodes + 1) := Nat.log_mono_right (by omega)
        omega
      cases hlook : AVLMap.lookup c (getNode nodes pid).trans with
      | some q =>
        have hlook_st : AVLMap.lookup c (getNode st.nodes pid).trans = some q := by
          rwa [← hpid_tr]
        have hret_eq : (loop1 c cur (fuel + 1) nodes (some pid) steps).ret =
            (nodes, some pid, steps) := by
          simp [loop1_succ_some_of_some hlook]
        have htime_eq : (loop1 c cur (fuel + 1) nodes (some pid) steps).time =
            AVLMap.lookupCost c (getNode nodes pid).trans := by
          simp [loop1_succ_some_of_some hlook]
        refine ⟨by simpa [hret_eq] using hsize, by simpa [hret_eq] using hcur_nd,
          by simpa [hret_eq] using hfields, ?_, ?_, ?_, ?_, ?_, by simpa [hret_eq] using hsize_inc,
          ?_, ?_, ?_⟩
        · intro p' hp'
          simp only [hret_eq, Option.some.injEq] at hp'
          subst hp'
          exact ⟨hpid_lt, hpid_anc, by simp [hlook_st]⟩
        · simpa [hret_eq] using hnone_above
        · simpa [hret_eq] using htrans_pos
        · simpa [hret_eq] using htrans_neg
        · intro v hv a ha
          simp only [hret_eq] at ha
          have hval := (hfields v hv).2.2.2.2
          have hsome := (AVLMap.lookup_isSome_iff_mem_keys hval a).mpr ha
          by_cases hac : a = c
          · exact Or.inl hac
          · rw [htrans_neg v hv a (fun h1 => hac h1.1)] at hsome
            exact Or.inr (h.trans_keys_mem v hv a
              ((AVLMap.lookup_isSome_iff_mem_keys (h.valid_maps v hv).1 a).mp hsome))
        · simp [hret_eq]
        · simp [hret_eq]
        · simp only [hret_eq, htime_eq, Nat.sub_self, Nat.zero_add, one_mul]
          omega
      | none =>
        have hlook_st : AVLMap.lookup c (getNode st.nodes pid).trans = none := by
          rwa [← hpid_tr]
        set nd := getNode nodes pid
        set nd' := { nd with trans := AVLMap.insert c cur nd.trans }
        set nodes' := setNode nodes pid nd'
        have hpid_lt' : pid < nodes.size := by omega
        have hcost_i : AVLMap.insertCost c nd.trans ≤
            2 * Nat.log 2 (maxOutDeg st.nodes + 1) + 1 := by
          have h1 := AVLMap.insertCost_le (h.valid_maps pid hpid_lt).1 c
          have h2 := (trans_size_le_maxOutDeg hpid_lt).1
          have h3 : Nat.log 2 ((getNode st.nodes pid).trans.size + 1) ≤
              Nat.log 2 (maxOutDeg st.nodes + 1) := Nat.log_mono_right (by omega)
          have htr : nd.trans = (getNode st.nodes pid).trans := hpid_tr
          rw [htr]
          omega
        have htot_step : totalTrans nodes' = totalTrans nodes + 1 := by
          have h1 : totalTrans nodes' + nd.trans.size = totalTrans nodes + nd'.trans.size :=
            totalTrans_setNode hpid_lt' nd'
          have hsz : nd'.trans.size = nd.trans.size + 1 :=
            AVLMap.size_insert_eq_of_lookup_none hpid_f.2.2.2.2 cur hlook
          omega
        have hpar_eq : nd.parent = (getNode st.nodes pid).parent := hpid_f.2.1
        have hlen_above_iff : ∀ v, v ≠ pid → IsAncestor st.nodes v st.last →
            ((∀ p, nd.parent = some p → (getNode st.nodes p).len < (getNode st.nodes v).len) ↔
              (getNode st.nodes pid).len < (getNode st.nodes v).len) := by
          intro v hvp hva
          rw [hpar_eq]
          cases hpp : (getNode st.nodes pid).parent with
          | none =>
            have hpid0 : pid = 0 := (h.parent_wf pid hpid_lt).1.mpr hpp
            subst hpid0
            have hv_pos : 0 < (getNode st.nodes v).len := by
              obtain ⟨hv_lt, _⟩ := hva.len_le h h.last_lt
              cases hvp' : (getNode st.nodes v).parent with
              | none => exact absurd ((h.parent_wf v hv_lt).1.mpr hvp') hvp
              | some pv => have := ((h.parent_wf v hv_lt).2 pv hvp').2; omega
            simp [h.root_len, hv_pos]
          | some p =>
            obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf pid hpid_lt).2 p hpp
            constructor
            · intro hall
              have hlt := hall p rfl
              by_contra hle
              have hle' : (getNode st.nodes v).len ≤ (getNode st.nodes pid).len := by omega
              rcases lt_or_eq_of_le hle' with hlt_v | heq_v
              · have hvp_anc := IsAncestor.of_len_le h h.last_lt hva hpid_anc hlt_v.le
                cases hvp_anc with
                | refl => exact hvp rfl
                | step hpp' hrest =>
                  rw [hpp] at hpp'
                  have hp_eq := Option.some.inj hpp'
                  subst hp_eq
                  have := (hrest.len_le h hp_lt).2
                  omega
              · exact hvp (IsAncestor.eq_of_len_eq h h.last_lt hva hpid_anc heq_v)
            · intro hlt p' hp'
              have := Option.some.inj hp'
              subst this
              omega
        have hrec := ih nodes' nd.parent (steps + 1)
          (by rw [size_setNode]; exact hsize)
          (by
            rw [getNode_setNode_ne (by omega : cur ≠ pid)]
            exact hcur_nd)
          (fun v hv => by
            by_cases hvp : v = pid
            · subst hvp
              rw [getNode_setNode_self hpid_lt']
              exact ⟨hpid_f.1, hpid_f.2.1, hpid_f.2.2.1, hpid_f.2.2.2.1,
                AVLMap.valid_insert hpid_f.2.2.2.2 c cur⟩
            · rw [getNode_setNode_ne hvp]
              exact hfields v hv)
          (fun p hp => by
            rw [hpar_eq] at hp
            obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf pid hpid_lt).2 p hp
            exact ⟨hp_lt, by omega⟩)
          (fun v hv p hp hvp => by
            rw [hpar_eq] at hp
            have hv_ne : v ≠ pid := by
              intro heq; subst heq
              obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf v hv).2 p hp
              have := (hvp.len_le h hp_lt).2
              omega
            rw [getNode_setNode_ne hv_ne]
            exact htrans_anc v hv pid rfl (IsAncestor.step hp hvp))
          (fun v hv hva hcond => by
            by_cases hvp : v = pid
            · subst hvp
              rw [getNode_setNode_self hpid_lt', AVLMap.lookup_insert hpid_f.2.2.2.2 c cur c]
              simp
            · rw [getNode_setNode_ne hvp]
              apply htrans_pos v hv hva
              intro p hp
              have hp_eq := Option.some.inj hp
              subst hp_eq
              exact (hlen_above_iff v hvp hva).mp hcond)
          (fun v hv a hneg => by
            by_cases hvp : v = pid
            · subst hvp
              rw [getNode_setNode_self hpid_lt', AVLMap.lookup_insert hpid_f.2.2.2.2 c cur a]
              have hac : a ≠ c := by
                intro heq; subst heq
                apply hneg
                refine ⟨rfl, hpid_anc, fun p hp => ?_⟩
                rw [hpar_eq] at hp
                exact ((h.parent_wf v hv).2 p hp).2
              simp only [hac, ↓reduceIte]
              exact htrans_neg v hv a (fun h1 => hac h1.1)
            · rw [getNode_setNode_ne hvp]
              apply htrans_neg v hv a
              rintro ⟨rfl, hva, hall⟩
              apply hneg
              exact ⟨rfl, hva, (hlen_above_iff v hvp hva).mpr (hall pid rfl)⟩)
          (fun p hp => by
            rw [hpar_eq] at hp
            exact (IsAncestor.step hp (IsAncestor.refl p)).trans hpid_anc)
          (fun v hva hcond => by
            by_cases hvp : v = pid
            · subst hvp; exact hlook_st
            · apply hnone_above v hva
              intro p hp
              have := Option.some.inj hp
              subst this
              exact (hlen_above_iff v hvp hva).mp hcond)
          (fun v hv => by
            by_cases hvp : v = pid
            · subst hvp
              rw [getNode_setNode_self hpid_lt']
              have hsz : nd'.trans.size = nd.trans.size + 1 :=
                AVLMap.size_insert_eq_of_lookup_none hpid_f.2.2.2.2 cur hlook
              have htr : nd.trans = (getNode st.nodes v).trans := hpid_tr
              rw [hsz, htr]
            · rw [getNode_setNode_ne hvp]
              exact hsize_inc v hv)
        have hstep_ret : (loop1 c cur (fuel + 1) nodes (some pid) steps).ret =
            (loop1 c cur fuel nodes' nd.parent (steps + 1)).ret := by
          simp [loop1_succ_some_of_none hlook, nd, nd', nodes']
        have hstep_time : (loop1 c cur (fuel + 1) nodes (some pid) steps).time =
            AVLMap.lookupCost c nd.trans + (AVLMap.insertCost c nd.trans + 1) +
            (loop1 c cur fuel nodes' nd.parent (steps + 1)).time := by
          simp only [loop1_succ_some_of_none hlook, nd, nd', nodes', TimeM.time_bind,
            TimeM.time_tick]
          omega
        rcases hrec with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩
        refine ⟨by simpa [hstep_ret] using r1, by simpa [hstep_ret] using r2,
          by simpa [hstep_ret] using r3, by simpa [hstep_ret] using r4,
          by simpa [hstep_ret] using r5, by simpa [hstep_ret] using r6,
          by simpa [hstep_ret] using r7, by simpa [hstep_ret] using r8,
          by simpa [hstep_ret] using r9,
          by rw [hstep_ret]; omega, ?_, ?_⟩
        · rw [hstep_ret, r11, htot_step]; omega
        · rw [hstep_ret, hstep_time]
          have hmul : ((loop1 c cur fuel nodes' nd.parent (steps + 1)).ret.2.2 - steps + 1) *
              (4 * Nat.log 2 (maxOutDeg st.nodes + 1) + 3) =
              ((loop1 c cur fuel nodes' nd.parent (steps + 1)).ret.2.2 - (steps + 1) + 1) *
              (4 * Nat.log 2 (maxOutDeg st.nodes + 1) + 3) +
              (4 * Nat.log 2 (maxOutDeg st.nodes + 1) + 3) := by
            have hsub : (loop1 c cur fuel nodes' nd.parent (steps + 1)).ret.2.2 - steps + 1 =
                ((loop1 c cur fuel nodes' nd.parent (steps + 1)).ret.2.2 - (steps + 1) + 1) +
                  1 := by
              omega
            rw [hsub, Nat.add_mul, one_mul]
          rw [hmul]
          omega

/-- Exact specification of `loop2`: redirects `c ↦ q` to `c ↦ clone` along ancestors of `pid`
as long as `lookup c (trans r) = some q`. Preserves `totalTrans` and counts exact steps. -/
theorem loop2_spec {st : OnlineSTree α} {T : List α} (h : Inv st T) (c : α) (q clone : ℕ)
    (fuel : ℕ) (nodes : Array (STNode α)) (rOpt : Option ℕ) (steps : ℕ)
    (hsize : nodes.size = st.nodes.size + 2)
    (hq_lt : q < st.nodes.size)
    (hfields : ∀ v < nodes.size, (getNode nodes v).trans.Valid)
    (hanc_parent : ∀ v < st.nodes.size, v ≠ q →
      (getNode nodes v).parent = (getNode st.nodes v).parent)
    (hanc_len : ∀ v < st.nodes.size,
      (getNode nodes v).len = (getNode st.nodes v).len)
    (hr_valid : ∀ r, rOpt = some r → r < st.nodes.size ∧ (getNode st.nodes r).len < fuel ∧
      (getNode st.nodes r).len < (getNode st.nodes q).len)
    (hr_maxdeg : ∀ v < st.nodes.size, (getNode nodes v).trans.size ≤ maxOutDeg st.nodes + 1) :
    let res := loop2 c q clone fuel nodes rOpt steps
    let nodes6 := res.ret.1
    let steps' := res.ret.2
    nodes6.size = st.nodes.size + 2 ∧
    (∀ v < nodes6.size, (getNode nodes6 v).trans.Valid) ∧
    (∀ v < nodes6.size,
      (getNode nodes6 v).len = (getNode nodes v).len ∧
      (getNode nodes6 v).parent = (getNode nodes v).parent ∧
      (getNode nodes6 v).firstEndPos = (getNode nodes v).firstEndPos ∧
      (getNode nodes6 v).children = (getNode nodes v).children) ∧
    (∀ v ≥ st.nodes.size, (getNode nodes6 v).trans = (getNode nodes v).trans) ∧
    (∀ v < st.nodes.size,
      (∃ r, rOpt = some r ∧ IsAncestor st.nodes v r ∧
        ∀ s, IsAncestor st.nodes s r → IsAncestor st.nodes v s →
          AVLMap.lookup c (getNode nodes s).trans = some q) →
      AVLMap.lookup c (getNode nodes6 v).trans = some clone) ∧
    (∀ v < st.nodes.size, ∀ a,
      ¬ (a = c ∧ ∃ r, rOpt = some r ∧ IsAncestor st.nodes v r ∧
        ∀ s, IsAncestor st.nodes s r → IsAncestor st.nodes v s →
          AVLMap.lookup c (getNode nodes s).trans = some q) →
      AVLMap.lookup a (getNode nodes6 v).trans = AVLMap.lookup a (getNode nodes v).trans) ∧
    (∃ S : Finset ℕ, S.card = steps' - steps ∧
      ∀ s, s ∈ S ↔ ∃ r, rOpt = some r ∧ IsAncestor st.nodes s r ∧
        ∀ u, IsAncestor st.nodes u r → IsAncestor st.nodes s u →
          AVLMap.lookup c (getNode nodes u).trans = some q) ∧
    steps ≤ steps' ∧
    totalTrans nodes6 = totalTrans nodes ∧
    res.time ≤ (steps' - steps + 1) * (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 3) := by
  induction fuel generalizing nodes rOpt steps with
  | zero =>
    cases rOpt with
    | none =>
      refine ⟨hsize, hfields, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl,
        fun _ _ h1 => by simp at h1, fun _ _ _ _ => rfl, ⟨∅, by simp [loop2_zero], by simp⟩,
        le_rfl, rfl, by simp [loop2_zero]⟩
    | some rid =>
      exfalso; have := (hr_valid rid rfl).2.1; omega
  | succ fuel ih =>
    cases rOpt with
    | none =>
      refine ⟨by simp [loop2_succ_none, hsize], by simpa [loop2_succ_none] using hfields,
        by simp [loop2_succ_none], by simp [loop2_succ_none], fun _ _ h1 => by simp at h1,
        fun _ _ _ _ => by simp [loop2_succ_none], ⟨∅, by simp [loop2_succ_none], by simp⟩,
        by simp [loop2_succ_none], by simp [loop2_succ_none], by simp [loop2_succ_none]⟩
    | some rid =>
      obtain ⟨hrid_lt, hrid_fuel, hrid_ltq⟩ := hr_valid rid rfl
      have hrid_neq : rid ≠ q := by intro heq; subst heq; omega
      have hrid_par : (getNode nodes rid).parent = (getNode st.nodes rid).parent :=
        hanc_parent rid hrid_lt hrid_neq
      have hrid_lt_nodes : rid < nodes.size := by omega
      have hrid_val : (getNode nodes rid).trans.Valid := hfields rid hrid_lt_nodes
      have hcost_l : AVLMap.lookupCost c (getNode nodes rid).trans ≤
          2 * Nat.log 2 (maxOutDeg st.nodes + 2) + 1 := by
        have h1 := AVLMap.lookupCost_le hrid_val c
        have h2 := hr_maxdeg rid hrid_lt
        have h3 : Nat.log 2 ((getNode nodes rid).trans.size + 1) ≤
            Nat.log 2 (maxOutDeg st.nodes + 2) := Nat.log_mono_right (by omega)
        omega
      cases hlook : AVLMap.lookup c (getNode nodes rid).trans with
      | none =>
        have hret : (loop2 c q clone (fuel + 1) nodes (some rid) steps).ret = (nodes, steps) := by
          simp [loop2_succ_some_of_none hlook]
        have htime : (loop2 c q clone (fuel + 1) nodes (some rid) steps).time =
            AVLMap.lookupCost c (getNode nodes rid).trans := by
          simp [loop2_succ_some_of_none hlook]
        have hno : ∀ v, ¬ (IsAncestor st.nodes v rid ∧
            ∀ s, IsAncestor st.nodes s rid → IsAncestor st.nodes v s →
              AVLMap.lookup c (getNode nodes s).trans = some q) := by
          rintro v ⟨hvr, hall⟩
          have := hall rid (IsAncestor.refl rid) hvr
          rw [hlook] at this
          simp at this
        refine ⟨by simpa [hret] using hsize, by simpa [hret] using hfields,
          by simp [hret], by simp [hret],
          fun v _ h1 => by
            rcases h1 with ⟨r, hr, hrest⟩
            cases Option.some.inj hr
            exact absurd hrest (hno v),
          fun v _ a _ => by simp [hret],
          ⟨∅, by simp [hret], fun s => by simp [hno s]⟩,
          by simp [hret], by simp [hret],
          by simp only [hret, htime, Nat.sub_self, Nat.zero_add, one_mul]; omega⟩
      | some tgt =>
        by_cases htgt : tgt = q
        · subst htgt
          set nd := getNode nodes rid
          set nd' := { nd with trans := AVLMap.insert c clone nd.trans }
          set nodes' := setNode nodes rid nd'
          have hcost_i : AVLMap.insertCost c nd.trans ≤
              2 * Nat.log 2 (maxOutDeg st.nodes + 2) + 1 := by
            have h1 := AVLMap.insertCost_le hrid_val c
            have h2 := hr_maxdeg rid hrid_lt
            have hnd : nd = getNode nodes rid := rfl
            have h3 : Nat.log 2 (nd.trans.size + 1) ≤
                Nat.log 2 (maxOutDeg st.nodes + 2) := Nat.log_mono_right (by rw [hnd]; omega)
            omega
          have hsz_same : nd'.trans.size = nd.trans.size :=
            AVLMap.size_insert_eq_of_lookup_some hrid_val clone hlook
          have htot_same : totalTrans nodes' = totalTrans nodes := by
            have h1 : totalTrans nodes' + nd.trans.size = totalTrans nodes + nd'.trans.size :=
              totalTrans_setNode hrid_lt_nodes nd'
            omega
          have hrec := ih nodes' nd.parent (steps + 1)
            (by rw [size_setNode]; exact hsize)
            (fun v hv => by
              rw [size_setNode] at hv
              by_cases hvr : v = rid
              · subst hvr; rw [getNode_setNode_self hrid_lt_nodes]
                exact AVLMap.valid_insert hrid_val c clone
              · rw [getNode_setNode_ne hvr]; exact hfields v hv)
            (fun v hv hvq => by
              by_cases hvr : v = rid
              · subst hvr; rw [getNode_setNode_self hrid_lt_nodes]; exact hrid_par
              · rw [getNode_setNode_ne hvr]; exact hanc_parent v hv hvq)
            (fun v hv => by
              by_cases hvr : v = rid
              · subst hvr; rw [getNode_setNode_self hrid_lt_nodes]; exact hanc_len v hv
              · rw [getNode_setNode_ne hvr]; exact hanc_len v hv)
            (fun p hp => by
              rw [hrid_par] at hp
              obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf rid hrid_lt).2 p hp
              exact ⟨hp_lt, by omega, by omega⟩)
            (fun v hv => by
              by_cases hvr : v = rid
              · subst hvr; rw [getNode_setNode_self hrid_lt_nodes, hsz_same]; exact hr_maxdeg v hv
              · rw [getNode_setNode_ne hvr]; exact hr_maxdeg v hv)
          have hstep_ret : (loop2 c tgt clone (fuel + 1) nodes (some rid) steps).ret =
              (loop2 c tgt clone fuel nodes' nd.parent (steps + 1)).ret := by
            simp [loop2_succ_some_of_some_eq hlook, nd, nd', nodes']
          have hstep_time : (loop2 c tgt clone (fuel + 1) nodes (some rid) steps).time =
              AVLMap.lookupCost c nd.trans + (AVLMap.insertCost c nd.trans + 1) +
              (loop2 c tgt clone fuel nodes' nd.parent (steps + 1)).time := by
            simp only [loop2_succ_some_of_some_eq hlook, nd, nd', nodes', TimeM.time_bind,
              TimeM.time_tick]
            omega
          rcases hrec with ⟨r1, r2, r3, r4, r5pos, r5neg, ⟨S', hS'card, hS'mem⟩, r7, r8, r9⟩
          have hrid_not_S' : rid ∉ S' := by
            intro hmem
            obtain ⟨p, hp, hanc_rp, _⟩ := (hS'mem rid).mp hmem
            rw [hrid_par] at hp
            obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf rid hrid_lt).2 p hp
            have := (hanc_rp.len_le h hp_lt).2
            omega
          have hcond_iff : ∀ v, v ≠ rid →
              ((∃ p, nd.parent = some p ∧ IsAncestor st.nodes v p ∧
                  ∀ s, IsAncestor st.nodes s p → IsAncestor st.nodes v s →
                    AVLMap.lookup c (getNode nodes' s).trans = some tgt) ↔
                (IsAncestor st.nodes v rid ∧
                  ∀ s, IsAncestor st.nodes s rid → IsAncestor st.nodes v s →
                    AVLMap.lookup c (getNode nodes s).trans = some tgt)) := by
            intro v hvr
            constructor
            · rintro ⟨p, hp, hvp, hall⟩
              rw [hrid_par] at hp
              obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf rid hrid_lt).2 p hp
              refine ⟨IsAncestor.step hp hvp, fun s hsr hvs => ?_⟩
              by_cases hsr_eq : s = rid
              · subst hsr_eq; exact hlook
              · have hsp : IsAncestor st.nodes s p := by
                  cases hsr with
                  | refl => exact absurd rfl hsr_eq
                  | step hpp hrest =>
                    rw [hp] at hpp; exact (Option.some.inj hpp) ▸ hrest
                have h1 := hall s hsp hvs
                rwa [getNode_setNode_ne hsr_eq] at h1
            · rintro ⟨hvrid, hall⟩
              cases hvrid with
              | refl => exact absurd rfl hvr
              | step hp hvp =>
                refine ⟨_, hrid_par.trans hp, hvp, fun s hsp hvs => ?_⟩
                obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf rid hrid_lt).2 _ hp
                have hne : s ≠ rid := by
                  intro heq; subst heq
                  have := (hsp.len_le h hp_lt).2; omega
                rw [getNode_setNode_ne hne]
                exact hall s (IsAncestor.step hp hsp) hvs
          have hnot_rid_p : ¬ (∃ p, nd.parent = some p ∧ IsAncestor st.nodes rid p ∧
              ∀ s, IsAncestor st.nodes s p → IsAncestor st.nodes rid s →
                AVLMap.lookup c (getNode nodes' s).trans = some tgt) := by
            rintro ⟨p, hp, hvp, _⟩
            rw [hrid_par] at hp
            obtain ⟨hp_lt, hp_len⟩ := (h.parent_wf rid hrid_lt).2 p hp
            have := (hvp.len_le h hp_lt).2; omega
          refine ⟨by simpa [hstep_ret] using r1, by simpa [hstep_ret] using r2, ?_, ?_, ?_, ?_, ?_,
            by rw [hstep_ret]; omega, by rw [hstep_ret, r8, htot_same], ?_⟩
          · intro v hv
            rw [hstep_ret] at hv ⊢
            have h3 := r3 v hv
            by_cases hvr : v = rid
            · subst hvr; simpa [nodes', getNode_setNode_self hrid_lt_nodes, nd'] using h3
            · simpa [nodes', getNode_setNode_ne hvr] using h3
          · intro v hv
            rw [hstep_ret]
            have h4 := r4 v hv
            rw [h4, getNode_setNode_ne (by omega : v ≠ rid)]
          · intro v hv hpos
            rw [hstep_ret]
            rcases hpos with ⟨r, hr, hrest⟩
            cases Option.some.inj hr
            by_cases hvr : v = rid
            · subst hvr
              rw [r5neg v hv c (fun h1 => hnot_rid_p h1.2)]
              simp [nodes', getNode_setNode_self hrid_lt_nodes, nd',
                AVLMap.lookup_insert hrid_val c clone c]
            · exact r5pos v hv ((hcond_iff v hvr).mpr hrest)
          · intro v hv a hneg
            rw [hstep_ret]
            by_cases hvr : v = rid
            · subst hvr
              rw [r5neg v hv a (fun h1 => hnot_rid_p h1.2)]
              rw [getNode_setNode_self hrid_lt_nodes]
              have hac : a ≠ c := by
                intro heq; subst heq
                apply hneg
                refine ⟨rfl, v, rfl, IsAncestor.refl v, fun s hsv hvs => ?_⟩
                have h1 := (hsv.len_le h hv).2
                have h2 := (hvs.len_le h (hsv.len_le h hv).1).2
                have heq := IsAncestor.eq_of_len_eq h hv hsv (IsAncestor.refl v)
                  (le_antisymm h1 h2)
                subst heq; exact hlook
              simp only [nd', AVLMap.lookup_insert hrid_val c clone a, hac, ↓reduceIte]
              rfl
            · rw [r5neg v hv a]
              · rw [getNode_setNode_ne hvr]
              · rintro ⟨rfl, hcond⟩
                exact hneg ⟨rfl, rid, rfl, (hcond_iff v hvr).mp hcond⟩
          · refine ⟨Insert.insert rid S', ?_, ?_⟩
            · rw [hstep_ret, Finset.card_insert_of_notMem hrid_not_S', hS'card]; omega
            · intro s
              rw [Finset.mem_insert, hS'mem s]
              simp only [Option.some.injEq, exists_eq_left']
              by_cases hsr : s = rid
              · subst hsr
                simp only [true_or, true_iff]
                refine ⟨IsAncestor.refl s, fun u hus hsu => ?_⟩
                have h1 := (hus.len_le h hrid_lt).2
                have h2 := (hsu.len_le h (hus.len_le h hrid_lt).1).2
                have heq := IsAncestor.eq_of_len_eq h hrid_lt hus (IsAncestor.refl s)
                  (le_antisymm h1 h2)
                subst heq; exact hlook
              · simp only [hsr, false_or]
                exact hcond_iff s hsr
          · rw [hstep_ret, hstep_time]
            have hmul : ((loop2 c tgt clone fuel nodes' nd.parent (steps + 1)).ret.2 - steps + 1) *
                (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 3) =
                ((loop2 c tgt clone fuel nodes' nd.parent (steps + 1)).ret.2 - (steps + 1) + 1) *
                (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 3) +
                (4 * Nat.log 2 (maxOutDeg st.nodes + 2) + 3) := by
              have hsub : (loop2 c tgt clone fuel nodes' nd.parent (steps + 1)).ret.2 - steps + 1 =
                  ((loop2 c tgt clone fuel nodes' nd.parent (steps + 1)).ret.2 - (steps + 1) + 1) +
                    1 := by
                omega
              rw [hsub, Nat.add_mul, one_mul]
            rw [hmul]
            omega
        · have hret : (loop2 c q clone (fuel + 1) nodes (some rid) steps).ret = (nodes, steps) := by
            simp [loop2_succ_some_of_some_ne hlook htgt]
          have htime : (loop2 c q clone (fuel + 1) nodes (some rid) steps).time =
              AVLMap.lookupCost c (getNode nodes rid).trans := by
            simp [loop2_succ_some_of_some_ne hlook htgt]
          have hno : ∀ v, ¬ (IsAncestor st.nodes v rid ∧
              ∀ s, IsAncestor st.nodes s rid → IsAncestor st.nodes v s →
                AVLMap.lookup c (getNode nodes s).trans = some q) := by
            rintro v ⟨hvr, hall⟩
            have := hall rid (IsAncestor.refl rid) hvr
            rw [hlook] at this
            exact htgt (Option.some.inj this)
          refine ⟨by simpa [hret] using hsize, by simpa [hret] using hfields,
            by simp [hret], by simp [hret],
            fun v _ h1 => by
              rcases h1 with ⟨r, hr, hrest⟩
              cases Option.some.inj hr
              exact absurd hrest (hno v),
            fun v _ a _ => by simp [hret],
            ⟨∅, by simp [hret], fun s => by simp [hno s]⟩,
            by simp [hret], by simp [hret],
            by simp only [hret, htime, Nat.sub_self, Nat.zero_add, one_mul]; omega⟩

/-- Common `loop1_spec` instantiation at the start of `OnlineSTree.stepAux`. -/
theorem loop1_step_spec {st : OnlineSTree α} {T : List α} (h : Inv st T) (c : α) :
    let curInit : STNode α := ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩
    let nodes0 := st.nodes.push curInit
    let res := loop1 c st.nodes.size (st.text.size + 2) nodes0 (some st.last) 0
    let nodes1 := res.ret.1
    let stopOpt := res.ret.2.1
    let k1 := res.ret.2.2
    nodes1.size = st.nodes.size + 1 ∧
    getNode nodes1 st.nodes.size = ⟨T.length + 1, none, T.length + 1, .nil, .nil⟩ ∧
    (∀ v < st.nodes.size,
      (getNode nodes1 v).len = (getNode st.nodes v).len ∧
      (getNode nodes1 v).parent = (getNode st.nodes v).parent ∧
      (getNode nodes1 v).firstEndPos = (getNode st.nodes v).firstEndPos ∧
      (getNode nodes1 v).children = (getNode st.nodes v).children ∧
      (getNode nodes1 v).trans.Valid) ∧
    (∀ pid, stopOpt = some pid →
      pid < st.nodes.size ∧ IsAncestor st.nodes pid st.last ∧
      (AVLMap.lookup c (getNode st.nodes pid).trans).isSome) ∧
    (∀ v, IsAncestor st.nodes v st.last →
      (∀ pid, stopOpt = some pid → (getNode st.nodes pid).len < (getNode st.nodes v).len) →
      AVLMap.lookup c (getNode st.nodes v).trans = none) ∧
    (∀ v < st.nodes.size,
      IsAncestor st.nodes v st.last →
      (∀ pid, stopOpt = some pid → (getNode st.nodes pid).len < (getNode st.nodes v).len) →
      AVLMap.lookup c (getNode nodes1 v).trans = some st.nodes.size) ∧
    (∀ v < st.nodes.size, ∀ a,
      ¬ (a = c ∧ IsAncestor st.nodes v st.last ∧
        ∀ pid, stopOpt = some pid → (getNode st.nodes pid).len < (getNode st.nodes v).len) →
      AVLMap.lookup a (getNode nodes1 v).trans = AVLMap.lookup a (getNode st.nodes v).trans) ∧
    (∀ v < st.nodes.size, ∀ a, a ∈ (getNode nodes1 v).trans.keys → a = c ∨ a ∈ T) ∧
    (∀ v < st.nodes.size, (getNode nodes1 v).trans.size ≤ (getNode st.nodes v).trans.size + 1) ∧
    totalTrans nodes1 = totalTrans st.nodes + k1 ∧
    res.time ≤ (k1 + 1) * (4 * Nat.log 2 (maxOutDeg st.nodes + 1) + 3) := by
  have hn : st.text.size = T.length := by rw [← h.text_eq]; rfl
  let curInit : STNode α := ⟨st.text.size + 1, none, st.text.size + 1, .nil, .nil⟩
  let nodes0 := st.nodes.push curInit
  have htot0 : totalTrans nodes0 = totalTrans st.nodes := by
    simp [nodes0, totalTrans_push, curInit]
  have h1 := loop1_spec h c (cur := st.nodes.size) rfl (st.text.size + 2) nodes0 (some st.last) 0
    (Array.size_push _)
    (by simpa [nodes0, curInit, hn] using getNode_push_self st.nodes curInit)
    (fun v hv => by rw [getNode_push_lt hv]; exact ⟨rfl, rfl, rfl, rfl, (h.valid_maps v hv).1⟩)
    (fun p hp => by
      cases Option.some.inj hp
      have hb := h.bounds st.last h.last_lt
      exact ⟨h.last_lt, by omega⟩)
    (fun v hv _ _ _ => by rw [getNode_push_lt hv])
    (fun v hv hva hall => by
      have := hall st.last rfl; have := (hva.len_le h h.last_lt).2; omega)
    (fun v hv a _ => by rw [getNode_push_lt hv])
    (fun p hp => by cases Option.some.inj hp; exact IsAncestor.refl _)
    (fun v hva hall => by
      have := hall st.last rfl; have := (hva.len_le h h.last_lt).2; omega)
    (fun v hv => by rw [getNode_push_lt hv]; omega)
  rcases h1 with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, _, r11, r12⟩
  simp only [Nat.sub_zero, htot0] at r11 r12
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12⟩

end LoopSpecs

end OnlineSTree

end Papers.arxiv_2607_00612
