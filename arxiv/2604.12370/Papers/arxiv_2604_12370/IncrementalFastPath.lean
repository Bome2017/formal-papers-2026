module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Breadth First Search and Spanning Trees in Directed Graphs", arXiv:2604.12370,
   https://arxiv.org/abs/2604.12370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12370.IncrementalEmit

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Fast-Path Pigeonhole Preservation and Parent Helpers for Algorithm 1

Provides shared ordering and optimality helpers for parent sweeps in Algorithm 1 (`incBFS`) and
proves `incProcessParent_fastPath_preserves`: when `thisLevel[node] = none` and either `E = []` or
`bfsInt E[0] = some st.p`, advancing `p` by `E.length` without modifying `bfs` preserves
`SweepInv` via a pigeonhole argument combined with `ValidBFSState.succ_contiguous`.

## Main results

* `Papers.arxiv_2604_12370.unscanned_child_prior_inPrefix`: order-preservation lemma for
  unscanned parents.
* `Papers.arxiv_2604_12370.child_dist_and_opt`: distance and optimal-parent characterization for
  unfinalized `S₀`-children of the current parent.
* `Papers.arxiv_2604_12370.incProcessParent_fastPath_preserves`: soundness of Algorithm 1's
  `O(1)` fast-path skip (lines 478–479 of `main.tex`).
-/

public section

namespace Papers.arxiv_2604_12370

universe u

section ParentHelpers

variable {V : Type u}

/-- Strict index monotonicity along a chain ordered by `f : V → Option ℕ`. -/
theorem isChain_getElem_lt {f : V → Option ℕ} {l : List V}
    (hch : l.IsChain (fun a b ↦ ∃ ia ib, f a = some ia ∧ f b = some ib ∧ ia < ib))
    {a b : ℕ} (ha : a < l.length) (hb : b < l.length) (hab : a < b) :
    ∃ ia ib, f l[a] = some ia ∧ f l[b] = some ib ∧ ia < ib := by
  have hrel := List.isChain_iff_getElem.mp hch
  have hstep : ∀ d (hd : a + d + 1 < l.length),
      ∃ ia ib, f l[a] = some ia ∧ f l[a + d + 1] = some ib ∧ ia < ib := by
    intro d
    induction d with
    | zero => intro hd; simpa using hrel a hd
    | succ d ih =>
      intro hd
      rcases ih (by omega) with ⟨ia, im, hia, him, hlt1⟩
      rcases hrel (a + d + 1) hd with ⟨im', ib, him', hib, hlt2⟩
      have := Option.some.inj (him.symm.trans him')
      exact ⟨ia, ib, hia, hib, by omega⟩
  have hbd : a + (b - a - 1) + 1 = b := by omega
  rcases hstep (b - a - 1) (by omega) with ⟨ia, ib, hia, hib, hlt⟩
  exact ⟨ia, ib, hia, by simpa [hbd] using hib, hlt⟩

/-- Two lists strictly ordered by an `f : V → Option ℕ` with identical membership are equal. -/
theorem list_eq_of_strict_chain_iff {f : V → Option ℕ}
    {l₁ l₂ : List V}
    (hch₁ : l₁.IsChain (fun a b ↦ ∃ ia ib, f a = some ia ∧ f b = some ib ∧ ia < ib))
    (hch₂ : l₂.IsChain (fun a b ↦ ∃ ia ib, f a = some ia ∧ f b = some ib ∧ ia < ib))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys => exact absurd ((hmem y).mpr (by simp)) (by simp)
  | cons x xs ih =>
    cases l₂ with
    | nil => exact absurd ((hmem x).mp (by simp)) (by simp)
    | cons y ys =>
      have hxy : x = y := by
        have hx2 : x ∈ y :: ys := (hmem x).mp (by simp)
        have hy1 : y ∈ x :: xs := (hmem y).mpr (by simp)
        rcases List.mem_cons.mp hx2 with rfl | hxs2
        · rfl
        · rcases List.mem_cons.mp hy1 with rfl | hys1
          · rfl
          · exfalso
            rcases List.mem_iff_getElem.mp hxs2 with ⟨j, hj, heqx⟩
            rcases List.mem_iff_getElem.mp hys1 with ⟨i, hi, heqy⟩
            rcases isChain_getElem_lt hch₂ (show 0 < (y :: ys).length by simp)
              (show j + 1 < (y :: ys).length by simp; omega) (by omega) with
              ⟨iy, ix, hiy, hix, hlt1⟩
            rcases isChain_getElem_lt hch₁ (show 0 < (x :: xs).length by simp)
              (show i + 1 < (x :: xs).length by simp; omega) (by omega) with
              ⟨ix', iy', hix', hiy', hlt2⟩
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hiy hix hix' hiy'
            rw [heqx] at hix; rw [heqy] at hiy'
            have := Option.some.inj (hix.symm.trans hix')
            have := Option.some.inj (hiy.symm.trans hiy')
            omega
      subst y
      congr 1
      have hxs_ch : xs.IsChain (fun a b ↦ ∃ ia ib, f a = some ia ∧ f b = some ib ∧ ia < ib) :=
        List.IsChain.tail hch₁
      have hys_ch : ys.IsChain (fun a b ↦ ∃ ia ib, f a = some ia ∧ f b = some ib ∧ ia < ib) :=
        List.IsChain.tail hch₂
      have hx_not_xs : x ∉ xs := by
        intro hx
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, heq⟩
        rcases isChain_getElem_lt hch₁ (show 0 < (x :: xs).length by simp)
          (show i + 1 < (x :: xs).length by simp; omega) (by omega) with ⟨i1, i2, h1, h2, hlt⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, heq] at h1 h2
        have := Option.some.inj (h1.symm.trans h2); omega
      have hx_not_ys : x ∉ ys := by
        intro hx
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, heq⟩
        rcases isChain_getElem_lt hch₂ (show 0 < (x :: ys).length by simp)
          (show i + 1 < (x :: ys).length by simp; omega) (by omega) with ⟨i1, i2, h1, h2, hlt⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, heq] at h1 h2
        have := Option.some.inj (h1.symm.trans h2); omega
      exact ih hxs_ch hys_ch fun z ↦ by
        have hz := hmem z
        simp only [List.mem_cons] at hz
        constructor
        · intro hzs
          rcases hz.mp (Or.inr hzs) with rfl | h
          · exact (hx_not_xs hzs).elim
          · exact h
        · intro hzs
          rcases hz.mpr (Or.inr hzs) with rfl | h
          · exact (hx_not_ys hzs).elim
          · exact h

/-- A list whose `k`-th element has `f l[k] = some (base + k)` is a strictly increasing
`IsChain`. -/
theorem isChain_of_consecutive {f : V → Option ℕ} {l : List V} {base : ℕ}
    (hcon : ∀ (k : ℕ) (hk : k < l.length), f l[k] = some (base + k)) :
    l.IsChain (fun a b ↦ ∃ ia ib, f a = some ia ∧ f b = some ib ∧ ia < ib) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  exact ⟨base + i, base + (i + 1), hcon i (by omega), hcon (i + 1) hi, by omega⟩

/-- Shared order lemma for unscanned parents: if `node` at `curIdx` is unscanned
(`exclude = false`), `S₀.pred q = some node`, and all `S₀`-children of `node` earlier than `q`
are already in `InPrefix st.bfs st.p`, then every vertex `w` with `S₀.bfsInt w < S₀.bfsInt q` is
in `InPrefix st.bfs st.p`. -/
theorem unscanned_child_prior_inPrefix [Fintype V] {G : Digraph V} {r x y : V}
    {adjSucc : V → List V} {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ}
    {st : IncLoopState V} {node q : V}
    (hS₀ : ValidBFSState G r S₀)
    (hI : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st)
    (hcur_ge : start₀ ≤ curIdx) (hcur_le : curIdx ≤ end₀)
    (hnode : st.bfs.bfsRevInt[curIdx]? = some node)
    (hnode_not_scan : node ∉ st.work.scannedVertices)
    (hnode_ex : st.exclude node = false)
    (hq_pred0 : S₀.pred q = some node)
    (hchild_done : ∀ w iw₀ iq₀, S₀.pred w = some node →
      S₀.bfsInt w = some iw₀ → S₀.bfsInt q = some iq₀ → iw₀ < iq₀ → InPrefix st.bfs st.p w) :
    ∀ w iw₀ iq₀, S₀.bfsInt w = some iw₀ → S₀.bfsInt q = some iq₀ → iw₀ < iq₀ →
      InPrefix st.bfs st.p w := by
  let G' := addEdge G x y
  have hnode_lvl : st.bfs.level node = some (lvl - 1) :=
    (hI.node_level_prev hcur_ge hcur_le hnode).1
  have hnode_lvl0 : S₀.level node = some (lvl - 1) :=
    (hI.unscanned_order node curIdx (by have := hI.p_ge; omega) hnode
      hnode_not_scan hnode_ex).1.trans hnode_lvl
  have hq_lvl0 : S₀.level q = some lvl := by
    rcases (hS₀.invI1.pred_spec hq_pred0).2 with ⟨d, hd, hdl⟩
    rw [hnode_lvl0] at hd
    have hdeq : lvl - 1 = d := Option.some.inj hd
    have := hI.lvl_ge
    simpa [← hdeq, show lvl - 1 + 1 = lvl by omega] using hdl
  rcases Option.isSome_iff_exists.mp
    ((hS₀.bfsInt_isSome_iff node).mpr (by simp [hnode_lvl0])) with ⟨inode0, hinode0⟩
  intro w iw₀ iq₀ hiw0 hiq0 hlt0
  rcases Option.isSome_iff_exists.mp
    ((hS₀.bfsInt_isSome_iff w).mp (by simp [hiw0])) with ⟨dw, hdw0⟩
  have hdw_le : dw ≤ lvl := by
    by_contra hgt
    have hlt_rev := hS₀.bfsInt_lt_of_level_lt hq_lvl0 hdw0 hiq0 hiw0 (by omega)
    omega
  by_cases hdw_lt : dw < lvl
  · have hdwG : dist G r w = dw := (hS₀.level_eq_some_iff_dist w dw).mp hdw0
    have hdwG'_le : dist G' r w ≤ dw := hdwG ▸ dist_addEdge_le G r x y w
    cases hdw' : dist G' r w with
    | top => rw [hdw'] at hdwG'_le; simp at hdwG'_le
    | coe d' =>
      rw [hdw'] at hdwG'_le
      have hd'_le : d' ≤ dw := Nat.cast_le.mp hdwG'_le
      exact ((hI.prefix_dist_lt w).mpr ⟨d', by omega, hdw'⟩).mono hI.p_ge
  · have hdw_eq : dw = lvl := by omega
    subst dw
    have hw_ne_r : w ≠ r := by
      intro heq; subst heq; rw [hS₀.invI1.level_root] at hdw0
      have := Option.some.inj hdw0; have := hI.lvl_ge; omega
    rcases Option.isSome_iff_exists.mp
      (hS₀.invI1.pred_isSome_of_ne_root (by simp [hdw0]) hw_ne_r) with ⟨pw, hpw0⟩
    rcases (hS₀.invI1.pred_spec hpw0).2 with ⟨dpw, hdpw, _⟩
    rcases Option.isSome_iff_exists.mp
      ((hS₀.bfsInt_isSome_iff pw).mpr (by simp [hdpw])) with ⟨ipw0, hipw0⟩
    have hpw_le : ipw0 ≤ inode0 := hS₀.invI3.parent_bfsInt_mono hlt0
      ((hS₀.bfsInt_iff_revInt w iw₀).mp hiw0) ((hS₀.bfsInt_iff_revInt q iq₀).mp hiq0)
      hpw0 hq_pred0 hipw0 hinode0
    by_cases hpw_eq : ipw0 = inode0
    · subst hpw_eq
      have hpw_node : pw = node := Option.some.inj
        (((hS₀.bfsInt_iff_revInt pw ipw0).mp hipw0).symm.trans
          ((hS₀.bfsInt_iff_revInt node ipw0).mp hinode0))
      exact hchild_done w iw₀ iq₀ (hpw_node ▸ hpw0) hiw0 hiq0 hlt0
    · rcases (hI.unscanned_order node curIdx (by have := hI.p_ge; omega) hnode
        hnode_not_scan hnode_ex).2 pw ipw0 inode0 hipw0 hinode0 (by omega) with
        ⟨ipw, hipw_lt, hpw_get⟩
      have hdwG : dist G r w = lvl := (hS₀.level_eq_some_iff_dist w lvl).mp hdw0
      have hdwG'_le : dist G' r w ≤ lvl := hdwG ▸ dist_addEdge_le G r x y w
      cases hdw' : dist G' r w with
      | top => rw [hdw'] at hdwG'_le; simp at hdwG'_le
      | coe d' =>
        rw [hdw'] at hdwG'_le
        have hd'_le : d' ≤ lvl := Nat.cast_le.mp hdwG'_le
        by_cases hd'_lt : d' < lvl
        · exact ((hI.prefix_dist_lt w).mpr ⟨d', hd'_lt, hdw'⟩).mono hI.p_ge
        · have hd'_eq : d' = lvl := by omega
          subst d'
          have hex : ∃ j < end₀ + 1, ∃ u, st.bfs.bfsRevInt[j]? = some u ∧ G'.Adj u w :=
            ⟨ipw, by omega, pw, hpw_get, addEdge_adj.mpr (Or.inl (hS₀.invI1.pred_spec hpw0).1)⟩
          classical
          let jmin := Nat.find hex
          rcases Nat.find_spec hex with ⟨hj_lt, u, hu_get, hu_adj⟩
          have hj_le : jmin ≤ ipw :=
            Nat.find_min' hex ⟨by omega, pw, hpw_get,
              addEdge_adj.mpr (Or.inl (hS₀.invI1.pred_spec hpw0).1)⟩
          have hu_opt : IsOptParent G' st.bfs (end₀ + 1) u w := by
            refine ⟨hu_adj, ⟨jmin, hj_lt, hu_get⟩, fun u' ⟨j', hj', hu'_get⟩ hu'_adj ↦ ?_⟩
            exact ⟨jmin, j', hI.bfsInt_prefix jmin u (by have := hI.p_ge; omega) hu_get,
              hI.bfsInt_prefix j' u' (by have := hI.p_ge; omega) hu'_get,
              Nat.find_min' hex ⟨hj', u', hu'_get, hu'_adj⟩⟩
          exact hI.done_parents_complete u jmin w (by omega) hu_get hdw' hu_opt

/-- Any unfinalized vertex `q` with `S₀.pred q = some node` (where `node` is at `curIdx ∈
[start₀ .. end₀]`) has `dist G' r q = lvl` and `IsOptParent G' st.bfs (end₀ + 1) node q`. -/
theorem child_dist_and_opt [Fintype V] {G : Digraph V} {r x y : V}
    {adjSucc : V → List V} {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ}
    {st : IncLoopState V} {node q : V}
    (hS₀ : ValidBFSState G r S₀)
    (hI : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st)
    (hcur_ge : start₀ ≤ curIdx) (hcur_le : curIdx ≤ end₀)
    (hnode : st.bfs.bfsRevInt[curIdx]? = some node)
    (hq_not_pre : ¬ InPrefix st.bfs st.p q)
    (hq_pred0 : S₀.pred q = some node) :
    dist (addEdge G x y) r q = lvl ∧
    IsOptParent (addEdge G x y) st.bfs (end₀ + 1) node q := by
  let G' := addEdge G x y
  have hnode_dist : dist G' r node = ((lvl - 1 : ℕ) : ℕ∞) :=
    (hI.node_level_prev hcur_ge hcur_le hnode).2
  have hadj : G'.Adj node q := addEdge_adj.mpr (Or.inl (hS₀.invI1.pred_spec hq_pred0).1)
  have hle : dist G' r q ≤ lvl := by
    have := hI.lvl_ge
    calc dist G' r q ≤ dist G' r node + 1 := dist_le_dist_add_one hadj
      _ = (((lvl - 1) + 1 : ℕ) : ℕ∞) := by simp [G', hnode_dist]
      _ = lvl := by rw [show lvl - 1 + 1 = lvl by omega]
  have hdist : dist G' r q = lvl := by
    cases hd : dist G' r q with
    | top => rw [hd] at hle; simp at hle
    | coe d =>
      rw [hd] at hle
      have hdle : d ≤ lvl := Nat.cast_le.mp hle
      by_cases hlt : d < lvl
      · exact (hq_not_pre (((hI.prefix_dist_lt q).mpr ⟨d, hlt, hd⟩).mono hI.p_ge)).elim
      · have : d = lvl := by omega
        subst d; rfl
  refine ⟨hdist, hadj, ⟨curIdx, by omega, hnode⟩, ?_⟩
  intro u' hu'_pre hu'_adj
  rcases hu'_pre with ⟨i', hi', hu'_get⟩
  refine ⟨curIdx, i', hI.bfsInt_prefix curIdx node (by have := hI.p_ge; omega) hnode,
    hI.bfsInt_prefix i' u' (by have := hI.p_ge; omega) hu'_get, ?_⟩
  by_contra hlt
  have hex : ∃ j < end₀ + 1, ∃ u, st.bfs.bfsRevInt[j]? = some u ∧ G'.Adj u q :=
    ⟨i', hi', u', hu'_get, hu'_adj⟩
  classical
  let jmin := Nat.find hex
  rcases Nat.find_spec hex with ⟨hj_lt, u, hu_get, hu_adj⟩
  have hj_le : jmin ≤ i' := Nat.find_min' hex ⟨hi', u', hu'_get, hu'_adj⟩
  have hu_opt : IsOptParent G' st.bfs (end₀ + 1) u q := by
    refine ⟨hu_adj, ⟨jmin, hj_lt, hu_get⟩, fun a ⟨ja, hja, ha_get⟩ ha_adj ↦ ?_⟩
    exact ⟨jmin, ja, hI.bfsInt_prefix jmin u (by have := hI.p_ge; omega) hu_get,
      hI.bfsInt_prefix ja a (by have := hI.p_ge; omega) ha_get,
      Nat.find_min' hex ⟨hja, a, ha_get, ha_adj⟩⟩
  exact hq_not_pre (hI.done_parents_complete u jmin q (by omega) hu_get hdist hu_opt)

/-- No vertex already in `[0 .. st.p - 1]` has `pred = some node` before `curIdx` is processed. -/
theorem no_old_child_of_cur [Fintype V] {G : Digraph V} {r x y : V}
    {adjSucc : V → List V} {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ}
    {st : IncLoopState V} {node : V}
    (hSw : SweepInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st)
    (hcur_le : curIdx ≤ end₀)
    (hnode : st.bfs.bfsRevInt[curIdx]? = some node) :
    ∀ w, InPrefix st.bfs st.p w → st.bfs.pred w ≠ some node := by
  have hI := hSw.base
  have hcur_ge : start₀ ≤ curIdx := hI.range_valid.1
  have hnode_bi : st.bfs.bfsInt node = some curIdx :=
    hI.bfsInt_prefix curIdx node (by have := hI.p_ge; omega) hnode
  intro w ⟨iw, hiw, hw_get⟩ hpw
  by_cases hiw_end : iw < end₀ + 1
  · rcases hI.pred_prefix_spec w node ⟨iw, hiw, hw_get⟩ hpw with ⟨_, _, d, hdn, hdw⟩
    rw [(hI.node_level_prev hcur_ge hcur_le hnode).1] at hdn
    have hdeq : lvl - 1 = d := Option.some.inj hdn
    have hdw' : st.bfs.level w = some lvl := by
      have := hI.lvl_ge; simpa [← hdeq, show lvl - 1 + 1 = lvl by omega] using hdw
    have hdist_w : dist (addEdge G x y) r w = lvl :=
      (hI.level_prefix w lvl ⟨iw, hiw, hw_get⟩).mp hdw'
    rcases (hI.prefix_dist_lt w).mp ⟨iw, hiw_end, hw_get⟩ with ⟨d', hd'_lt, hd'_eq⟩
    rw [hdist_w] at hd'_eq
    have : lvl = d' := Nat.cast_injective hd'_eq; omega
  · rcases hSw.prefix_cur_lt iw w (by omega) hiw hw_get with
      ⟨u, pu_idx, hpu, hbiu, _, hpu_lt⟩
    have hu_eq : node = u := Option.some.inj (hpw.symm.trans hpu)
    subst u
    rw [hnode_bi] at hbiu
    have := Option.some.inj hbiu; omega

end ParentHelpers

section FastPath

variable {V : Type u} [Fintype V]

/-- Fast-path preservation (`incProcessParent` lines 332–338): when `thisLevel[node] = none` and
either `E = []` or `bfsInt E[0] = some st.p`, advancing `p` by `E.length` without touching `bfs`
preserves `SweepInv` via pigeonhole and `ValidBFSState.succ_contiguous`. -/
theorem incProcessParent_fastPath_preserves {G : Digraph V} {r x y : V}
    {A : AdjLists (addEdge G x y)}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {st : IncLoopState V} {node : V}
    (hS₀ : ValidBFSState G r S₀)
    (hSw : SweepInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx st)
    (hcur_le : curIdx ≤ end₀)
    (hnode : st.bfs.bfsRevInt[curIdx]? = some node)
    (htl_none : st.thisLevel.lookup node = none)
    (hE_cond : match st.bfs.succ node with
      | [] => True
      | c₀ :: _ => st.bfs.bfsInt c₀ = some st.p) :
    let E := st.bfs.succ node
    let st' : IncLoopState V :=
      { st with
        p := st.p + E.length
        work :=
          { st.work with
            parentsVisited := st.work.parentsVisited + 1
            fastPathSkips := st.work.fastPathSkips + 1 } }
    SweepInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ (curIdx + 1) st' := by
  let G' := addEdge G x y
  have hI := hSw.base
  have hcur_ge : start₀ ≤ curIdx := hI.range_valid.1
  have hnode_bi : st.bfs.bfsInt node = some curIdx :=
    hI.bfsInt_prefix curIdx node (by have := hI.p_ge; omega) hnode
  have hnode_not_lt : ¬ ∃ iu < curIdx, iu < end₀ + 1 ∧ st.bfs.bfsRevInt[iu]? = some node := by
    rintro ⟨iu, hlt, _, hget⟩
    have := hI.prefix_nodup iu curIdx (by have := hI.p_ge; omega)
      (by have := hI.p_ge; omega) (hget.trans hnode.symm)
    omega
  rcases hSw.succ_untouched node hnode_not_lt with ⟨hE_nd, hE_mem, hE_ch⟩
  set E := st.bfs.succ node
  set st' : IncLoopState V :=
    { st with
      p := st.p + E.length
      work :=
        { st.work with
          parentsVisited := st.work.parentsVisited + 1
          fastPathSkips := st.work.fastPathSkips + 1 } }
  have hp_le_p' : st.p ≤ st'.p := by change st.p ≤ st.p + E.length; omega
  have hno_old_child := no_old_child_of_cur hSw hcur_le hnode
  -- Prove the exact contiguous placement of `E` at `[st.p .. st.p + E.length - 1]`.
  have hE_exact : (∀ (k : ℕ) (hk : k < E.length),
      S₀.bfsInt E[k] = some (st.p + k) ∧ st.bfs.bfsInt E[k] = some (st.p + k) ∧
      st.bfs.bfsRevInt[st.p + k]? = some E[k] ∧ S₀.level E[k] = some lvl ∧
      st.bfs.level E[k] = some lvl ∧ st.bfs.pred E[k] = some node) ∧
      (E ≠ [] → ∀ w iw₀, S₀.bfsInt w = some iw₀ → iw₀ < st.p → InPrefix st.bfs st.p w) ∧
      (st.p + E.length ≤ st.bfs.bfsRevInt.length) ∧
      (st.bfs.bfsRevInt.length = max S₀.bfsRevInt.length (st.p + E.length)) := by
    by_cases hE_nil : E = []
    · refine ⟨fun k hk ↦ by rw [hE_nil] at hk; simp at hk, fun hne ↦ (hne hE_nil).elim,
        by rw [hE_nil]; simpa using hI.p_le_revLen, by rw [hE_nil]; simpa using hI.revLen_eq⟩
    · rcases List.exists_cons_of_ne_nil hE_nil with ⟨c₀, rest, hE_eq⟩
      have hE_pos : 0 < E.length := by rw [hE_eq]; simp
      have hE_zero : E[0]'hE_pos = c₀ := by simp [hE_eq]
      have hc₀_mem : c₀ ∈ E := by rw [hE_eq]; simp
      rcases (hE_mem c₀).mp hc₀_mem with ⟨hc₀_not_pre, hc₀_pred0⟩
      have hc₀_bi_st : st.bfs.bfsInt c₀ = some st.p := by
        simpa [hE_eq] using hE_cond
      have hc₀_bi0 : S₀.bfsInt c₀ = some st.p :=
        (hI.unfin_bfsInt c₀ hc₀_not_pre).symm.trans hc₀_bi_st
      have hc₀_do := child_dist_and_opt hS₀ hI hcur_ge hcur_le hnode hc₀_not_pre hc₀_pred0
      have hnode_not_scan : node ∉ st.work.scannedVertices := by
        intro hns
        have htl := (hI.monitor_rem_complete node curIdx c₀ le_rfl hcur_le hnode hns hc₀_pred0
          hc₀_not_pre hc₀_do.1 hc₀_do.2).2
        rw [htl_none] at htl; simp at htl
      have hnode_ex : st.exclude node = false :=
        hSw.prefix_excl_false node curIdx (by have := hI.p_ge; omega) hnode hnode_not_scan
      have hnode_lvl0 : S₀.level node = some (lvl - 1) :=
        (hI.unscanned_order node curIdx (by have := hI.p_ge; omega) hnode
          hnode_not_scan hnode_ex).1.trans (hI.node_level_prev hcur_ge hcur_le hnode).1
      -- Every vertex `w` with `S₀.bfsInt w < st.p` is already in `InPrefix st.bfs st.p`.
      have hprior : ∀ w iw₀, S₀.bfsInt w = some iw₀ → iw₀ < st.p → InPrefix st.bfs st.p w := by
        intro w iw₀ hiw0 hlt
        refine unscanned_child_prior_inPrefix hS₀ hI hcur_ge hcur_le hnode hnode_not_scan
          hnode_ex hc₀_pred0 ?_ w iw₀ st.p hiw0 hc₀_bi0 hlt
        intro z iz₀ ic₀ hz_pred0 hiz0 hic0 hz_lt
        have hic_eq : ic₀ = st.p := Option.some.inj (hic0.symm.trans hc₀_bi0)
        by_contra hz_not_pre
        have hz_E : z ∈ E := (hE_mem z).mpr ⟨hz_not_pre, hz_pred0⟩
        rcases List.mem_iff_getElem.mp hz_E with ⟨k, hk, rfl⟩
        by_cases hk0 : k = 0
        · subst hk0
          rw [hE_zero, hc₀_bi0] at hiz0
          have := Option.some.inj hiz0; omega
        · rcases isChain_getElem_lt hE_ch hE_pos hk (by omega) with ⟨i0, ik, hi0, hik, hlt'⟩
          rw [hE_zero, hc₀_bi0] at hi0
          rw [hiz0] at hik
          have := Option.some.inj hi0; have := Option.some.inj hik; omega
      -- Pigeonhole: `{v | InPrefix st.bfs st.p v} = {w | ∃ j < st.p, S₀.bfsInt w = some j}`.
      have hp_lt_S0 : st.p < S₀.bfsRevInt.length := hS₀.bfsInt_lt_length hc₀_bi0
      have hge_not_pre : ∀ w iw₀, S₀.bfsInt w = some iw₀ → st.p ≤ iw₀ →
          ¬ InPrefix st.bfs st.p w := by
        classical
        let A : Finset V := Finset.univ.filter fun v ↦ InPrefix st.bfs st.p v
        let B : Finset V := Finset.univ.filter fun w ↦ ∃ j < st.p, S₀.bfsInt w = some j
        have hBA : B ⊆ A := by
          intro w hw
          simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          rcases hw with ⟨j, hj, hbj⟩
          exact hprior w j hbj hj
        have hA_card : A.card = st.p := by
          let fA : Fin st.p → V := fun j ↦
            st.bfs.bfsRevInt[j.1]'(by have := hI.p_le_revLen; omega)
          have hfA_inj : Function.Injective fA := fun a b hab ↦ Fin.ext <|
            hI.prefix_nodup a.1 b.1 a.2 b.2 (by
              rw [List.getElem?_eq_getElem (by have := hI.p_le_revLen; omega),
                List.getElem?_eq_getElem (by have := hI.p_le_revLen; omega)]
              exact congrArg some hab)
          have hA_eq : A = Finset.univ.image fA := by
            ext v
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨i, hi, hget⟩
              refine ⟨⟨i, hi⟩, ?_⟩
              rw [List.getElem?_eq_getElem (by have := hI.p_le_revLen; omega)] at hget
              exact Option.some.inj hget
            · rintro ⟨⟨i, hi⟩, rfl⟩
              exact ⟨i, hi, List.getElem?_eq_getElem (by have := hI.p_le_revLen; omega)⟩
          rw [hA_eq, Finset.card_image_of_injective _ hfA_inj, Finset.card_univ, Fintype.card_fin]
        have hB_card : B.card = st.p := by
          let fB : Fin st.p → V := fun j ↦ S₀.bfsRevInt[j.1]'(by omega)
          have hfB_inj : Function.Injective fB := fun a b hab ↦ Fin.ext <|
            (List.Nodup.getElem_inj_iff hS₀.bfsRevInt_nodup).mp hab
          have hB_eq : B = Finset.univ.image fB := by
            ext w
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨j, hj, hbj⟩
              refine ⟨⟨j, hj⟩, ?_⟩
              have hget := (hS₀.bfsInt_iff_revInt w j).mp hbj
              rw [List.getElem?_eq_getElem (by omega)] at hget
              exact Option.some.inj hget
            · rintro ⟨⟨j, hj⟩, rfl⟩
              exact ⟨j, hj, (hS₀.bfsInt_iff_revInt _ j).mpr (List.getElem?_eq_getElem (by omega))⟩
          rw [hB_eq, Finset.card_image_of_injective _ hfB_inj, Finset.card_univ, Fintype.card_fin]
        have hAB : B = A := Finset.eq_of_subset_of_card_le hBA (by omega)
        intro w iw₀ hiw0 hge hpre
        have hwA : w ∈ A := by simp [A, hpre]
        rw [← hAB] at hwA
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hwA
        rcases hwA with ⟨j, hj, hbj⟩
        have := Option.some.inj (hiw0.symm.trans hbj); omega
      -- Match `E` with `(S₀.succ node).drop t₀` via `ValidBFSState.succ_contiguous`.
      have hc₀_S0 : c₀ ∈ S₀.succ node := (hS₀.mem_succ_iff node c₀).mpr hc₀_pred0
      have hS0_ne : S₀.succ node ≠ [] := List.ne_nil_of_mem hc₀_S0
      set s₀ := (S₀.succ node).head hS0_ne
      have hs₀_pred : S₀.pred s₀ = some node :=
        (hS₀.mem_succ_iff node s₀).mp (List.head_mem hS0_ne)
      rcases (hS₀.invI1.pred_spec hs₀_pred).2 with ⟨_, _, hs₀_lvl⟩
      rcases Option.isSome_iff_exists.mp
        ((hS₀.bfsInt_isSome_iff s₀).mpr (by simp [hs₀_lvl])) with ⟨i₀, hi₀⟩
      have hcontig := hS₀.succ_contiguous node hS0_ne rfl hi₀
      rcases List.mem_iff_getElem.mp hc₀_S0 with ⟨t₀, ht₀, ht₀_eq⟩
      have hi₀_t₀ : i₀ + t₀ = st.p := by
        have h1 := (hcontig t₀ ht₀).1
        rw [ht₀_eq, hc₀_bi0] at h1
        exact (Option.some.inj h1).symm
      have hE_eq_drop : E = (S₀.succ node).drop t₀ := by
        refine list_eq_of_strict_chain_iff hE_ch ?_ ?_
        · rw [List.isChain_iff_getElem]
          intro i hi
          simp only [List.length_drop] at hi
          simp only [List.getElem_drop]
          exact ⟨i₀ + (t₀ + i), i₀ + (t₀ + (i + 1)),
            (hcontig (t₀ + i) (by omega)).1, (hcontig (t₀ + (i + 1)) (by omega)).1, by omega⟩
        · intro w
          rw [hE_mem]
          constructor
          · rintro ⟨hw_not_pre, hw_pred⟩
            have hw_S0 : w ∈ S₀.succ node := (hS₀.mem_succ_iff node w).mpr hw_pred
            rcases List.mem_iff_getElem.mp hw_S0 with ⟨t, ht, rfl⟩
            have hbt := (hcontig t ht).1
            have ht_ge : t₀ ≤ t := by
              by_contra hlt
              exact hw_not_pre (hprior _ (i₀ + t) hbt (by omega))
            rw [List.mem_iff_getElem]
            refine ⟨t - t₀, by simp; omega, ?_⟩
            simp [show t₀ + (t - t₀) = t by omega]
          · intro hw_drop
            rcases List.mem_iff_getElem.mp hw_drop with ⟨k, hk, rfl⟩
            simp only [List.length_drop] at hk
            simp only [List.getElem_drop]
            have htk : t₀ + k < (S₀.succ node).length := by omega
            have hbk := (hcontig (t₀ + k) htk).1
            have hnot_pre := hge_not_pre _ (i₀ + (t₀ + k)) hbk (by omega)
            have hpred := (hS₀.mem_succ_iff node _).mp (List.getElem_mem htk)
            exact ⟨hnot_pre, hpred⟩
      have hE_len : E.length = (S₀.succ node).length - t₀ := by rw [hE_eq_drop, List.length_drop]
      have hE_k : ∀ (k : ℕ) (hk : k < E.length),
          S₀.bfsInt E[k] = some (st.p + k) ∧ st.bfs.bfsInt E[k] = some (st.p + k) ∧
          st.bfs.bfsRevInt[st.p + k]? = some E[k] ∧ S₀.level E[k] = some lvl ∧
          st.bfs.level E[k] = some lvl ∧ st.bfs.pred E[k] = some node := by
        intro k hk
        have htk : t₀ + k < (S₀.succ node).length := by omega
        have hEk_eq : E[k] = (S₀.succ node)[t₀ + k] := by
          have : E[k]? = ((S₀.succ node).drop t₀)[k]? := by rw [hE_eq_drop]
          rw [List.getElem?_eq_getElem hk, List.getElem?_drop, List.getElem?_eq_getElem htk] at this
          exact Option.some.inj this
        have hbi0 : S₀.bfsInt E[k] = some (st.p + k) := by
          rw [hEk_eq, show st.p + k = i₀ + (t₀ + k) by omega]
          exact (hcontig (t₀ + k) htk).1
        have hrev0 : S₀.bfsRevInt[st.p + k]? = some E[k] := by
          rw [hEk_eq, show st.p + k = i₀ + (t₀ + k) by omega]
          exact (hcontig (t₀ + k) htk).2
        rcases (hE_mem E[k]).mp (List.getElem_mem hk) with ⟨hnot_pre, hpred0⟩
        have hlvl0 : S₀.level E[k] = some lvl := by
          rcases (hS₀.invI1.pred_spec hpred0).2 with ⟨d, hd, hdl⟩
          rw [hnode_lvl0] at hd
          have hdeq : lvl - 1 = d := Option.some.inj hd
          have := hI.lvl_ge
          simpa [← hdeq, show lvl - 1 + 1 = lvl by omega] using hdl
        exact ⟨hbi0, (hI.unfin_bfsInt _ hnot_pre).trans hbi0,
          (hI.revInt_suffix (st.p + k) (by omega)).trans hrev0, hlvl0,
          (hI.unfin_level _ hnot_pre).trans hlvl0,
          (hI.unfin_pred _ hnot_pre).trans hpred0⟩
      have hlen_le_S0 : st.p + E.length ≤ S₀.bfsRevInt.length := by
        have hlast := hS₀.bfsInt_lt_length (hE_k (E.length - 1) (by omega)).1
        omega
      refine ⟨hE_k, fun _ ↦ hprior, by rw [hI.revLen_eq]; omega, by rw [hI.revLen_eq]; omega⟩
  rcases hE_exact with ⟨hE_k, hprior_ne, hp'_le, hrevLen'⟩
  have hinPre' : ∀ v, InPrefix st.bfs (st.p + E.length) v ↔ InPrefix st.bfs st.p v ∨ v ∈ E := by
    intro v
    constructor
    · rintro ⟨i, hi, hget⟩
      by_cases hip : i < st.p
      · exact Or.inl ⟨i, hip, hget⟩
      · have hk : i - st.p < E.length := by omega
        have heq := (hE_k (i - st.p) hk).2.2.1
        rw [show st.p + (i - st.p) = i by omega] at heq
        have hv : v = E[i - st.p] := Option.some.inj (hget.symm.trans heq)
        exact Or.inr (hv ▸ List.getElem_mem hk)
    · rintro (⟨i, hi, hget⟩ | hvE)
      · exact ⟨i, by omega, hget⟩
      · rcases List.mem_iff_getElem.mp hvE with ⟨k, hk, rfl⟩
        exact ⟨st.p + k, by omega, (hE_k k hk).2.2.1⟩
  have hE_dist_opt : ∀ v ∈ E, dist G' r v = lvl ∧ IsOptParent G' st.bfs (end₀ + 1) node v := by
    intro v hv
    rcases (hE_mem v).mp hv with ⟨hnot, hpred0⟩
    exact child_dist_and_opt hS₀ hI hcur_ge hcur_le hnode hnot hpred0
  have hE_excl_f : ∀ v ∈ E, st.exclude v = false := by
    intro v hv
    rcases (hE_mem v).mp hv with ⟨hnot, hpred0⟩
    have hdo := hE_dist_opt v hv
    cases hex : st.exclude v with
    | false => rfl
    | true =>
      exfalso
      rcases hI.exclude_sound v hex hnot with htl | hnl | hmon
      · rcases htl with ⟨u, qs, hqs, hvmem⟩
        rcases (hI.thisLevel_bucket_spec u qs hqs).2 v hvmem with ⟨_, hopt_u, hp_ne, _, _, _⟩
        exact hp_ne ((hI.isOptParent_unique hopt_u hdo.2) ▸ hpred0)
      · rcases hnl with ⟨q', zs, hzs, hvmem⟩
        have hd' := ((hI.nextLevel_bucket_spec q' zs hzs).2 v hvmem).1
        rw [hdo.1] at hd'
        have : lvl = lvl + 1 := Nat.cast_injective hd'; omega
      · rcases (hI.monitor_unfin_spec v hnot hmon).2 with
          ⟨_, u, _, _, _, _, hp_u, htl_u, _⟩ | ⟨hd', _⟩
        · have hu : u = node := Option.some.inj (hp_u.symm.trans hpred0)
          subst u; rw [htl_none] at htl_u; simp at htl_u
        · rw [hdo.1] at hd'
          have : lvl = lvl + 1 := Nat.cast_injective hd'; omega
  have hsucc_after_cur : SuccUntouched S₀ (st.p + E.length) (curIdx + 1) end₀ st.bfs := by
    intro u hnot
    have hnot' : ¬ ∃ iu ≤ curIdx, iu < end₀ + 1 ∧ st.bfs.bfsRevInt[iu]? = some u := by
      rintro ⟨iu, h1, h2, h3⟩; exact hnot ⟨iu, by omega, h2, h3⟩
    have hun : u ≠ node := fun h ↦ hnot' ⟨curIdx, le_rfl, by omega, h ▸ hnode⟩
    rcases hI.succ_after u hnot' with ⟨hnd, hmem, hch⟩
    refine ⟨hnd, fun w ↦ ?_, hch⟩
    rw [hmem, hinPre']
    constructor
    · rintro ⟨hnpre, hpw⟩
      refine ⟨?_, hpw⟩
      rintro (hpre | hwE)
      · exact hnpre hpre
      · have hp_node := ((hE_mem w).mp hwE).2
        exact hun (Option.some.inj (hpw.symm.trans hp_node))
    · rintro ⟨hn, hpw⟩; exact ⟨fun h ↦ hn (Or.inl h), hpw⟩
  have hI' : IncBaseInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ (curIdx + 1) st' := by
    refine
      { lvl_ge := hI.lvl_ge
        range_valid := ⟨by omega, by omega⟩
        p_ge := by change end₀ + 1 ≤ st.p + E.length; have := hI.p_ge; omega
        p_le_revLen := hp'_le
        revLen_eq := hrevLen'
        numDisc_eq := hI.numDisc_eq
        prefix_nodup := fun i j hi hj heq ↦ by
          change i < st.p + E.length at hi; change j < st.p + E.length at hj
          by_cases hip : i < st.p <;> by_cases hjp : j < st.p
          · exact hI.prefix_nodup i j hip hjp heq
          · exfalso
            have hk : j - st.p < E.length := by omega
            have hgetj := (hE_k (j - st.p) hk).2.2.1
            rw [show st.p + (j - st.p) = j by omega] at hgetj
            rw [hgetj] at heq
            exact ((hE_mem E[j - st.p]).mp (List.getElem_mem hk)).1 ⟨i, hip, heq⟩
          · exfalso
            have hk : i - st.p < E.length := by omega
            have hgeti := (hE_k (i - st.p) hk).2.2.1
            rw [show st.p + (i - st.p) = i by omega] at hgeti
            rw [hgeti] at heq
            exact ((hE_mem E[i - st.p]).mp (List.getElem_mem hk)).1 ⟨j, hjp, heq.symm⟩
          · have hki : i - st.p < E.length := by omega
            have hkj : j - st.p < E.length := by omega
            have hgi := (hE_k (i - st.p) hki).2.2.1
            have hgj := (hE_k (j - st.p) hkj).2.2.1
            rw [show st.p + (i - st.p) = i by omega] at hgi
            rw [show st.p + (j - st.p) = j by omega] at hgj
            have hEq : E[i - st.p] = E[j - st.p] :=
              Option.some.inj (hgi.symm.trans (heq.trans hgj))
            have hidx := (List.Nodup.getElem_inj_iff hE_nd).mp hEq
            omega
        revInt_zero := hI.revInt_zero
        bfsInt_prefix := fun i v hi hget ↦ by
          change i < st.p + E.length at hi
          by_cases hip : i < st.p
          · exact hI.bfsInt_prefix i v hip hget
          · have hk : i - st.p < E.length := by omega
            have hgi := (hE_k (i - st.p) hk).2.2.1
            rw [show st.p + (i - st.p) = i by omega] at hgi
            have hv : v = E[i - st.p] := Option.some.inj (hget.symm.trans hgi)
            subst v
            simpa [show st.p + (i - st.p) = i by omega] using (hE_k (i - st.p) hk).2.1
        prefix_dist_lt := hI.prefix_dist_lt
        prefix_cur_lvl := fun i v hi_lo hi_hi hget ↦ by
          change i < st.p + E.length at hi_hi
          by_cases hip : i < st.p
          · rcases hI.prefix_cur_lvl i v hi_lo hip hget with ⟨h1, h2, u, pu, h3, h4, h5, h6⟩
            exact ⟨h1, h2, u, pu, h3, h4, h5, by omega⟩
          · have hk : i - st.p < E.length := by omega
            have hgi := (hE_k (i - st.p) hk).2.2.1
            rw [show st.p + (i - st.p) = i by omega] at hgi
            have hv : v = E[i - st.p] := Option.some.inj (hget.symm.trans hgi)
            subst v
            exact ⟨(hE_dist_opt _ (List.getElem_mem hk)).1, (hE_k (i - st.p) hk).2.2.2.2.1,
              node, curIdx, (hE_k (i - st.p) hk).2.2.2.2.2, hnode_bi, hcur_ge, by omega⟩
        level_prefix := fun v d hv ↦ by
          change InPrefix st.bfs (st.p + E.length) v at hv
          rw [hinPre'] at hv
          rcases hv with hvpre | hvE
          · exact hI.level_prefix v d hvpre
          · rcases List.mem_iff_getElem.mp hvE with ⟨k, hk, rfl⟩
            rw [(hE_k k hk).2.2.2.2.1, (hE_dist_opt _ hvE).1]
            constructor
            · intro h; exact congrArg Nat.cast (Option.some.inj h)
            · intro h; exact congrArg some (Nat.cast_injective h)
        level_root := hI.level_root
        pred_root := hI.pred_root
        pred_prefix_spec := fun v u hv hpu ↦ by
          change InPrefix st.bfs (st.p + E.length) v at hv
          rw [hinPre'] at hv
          rcases hv with hvpre | hvE
          · exact hI.pred_prefix_spec v u hvpre hpu
          · rcases List.mem_iff_getElem.mp hvE with ⟨k, hk, rfl⟩
            rw [(hE_k k hk).2.2.2.2.2] at hpu
            have hu : node = u := Option.some.inj hpu
            subst u
            have := hI.lvl_ge
            exact ⟨(hE_dist_opt _ hvE).2.1, ⟨curIdx, by omega, hnode⟩, lvl - 1,
              (hI.node_level_prev hcur_ge hcur_le hnode).1,
              by rw [(hE_k k hk).2.2.2.2.1, show lvl - 1 + 1 = lvl by omega]⟩
        pred_prefix_isSome := fun v hv hvne ↦ by
          change InPrefix st.bfs (st.p + E.length) v at hv
          rw [hinPre'] at hv
          rcases hv with hvpre | hvE
          · exact hI.pred_prefix_isSome v hvpre hvne
          · rcases List.mem_iff_getElem.mp hvE with ⟨k, hk, rfl⟩
            change (st.bfs.pred E[k]).isSome = true
            rw [(hE_k k hk).2.2.2.2.2]; rfl
        bfsLevel_len_ge := hI.bfsLevel_len_ge
        bfsLevel_zero := hI.bfsLevel_zero
        bfsLevel_strictMono := hI.bfsLevel_strictMono
        bfsLevel_prev := hI.bfsLevel_prev
        start₀_eq := hI.start₀_eq
        level_block_prev := hI.level_block_prev
        opt_parent_prefix := fun v u hv hpu ↦ by
          change InPrefix st.bfs (st.p + E.length) v at hv
          rw [hinPre'] at hv
          rcases hv with hvpre | hvE
          · exact hI.opt_parent_prefix v u hvpre hpu
          · rcases List.mem_iff_getElem.mp hvE with ⟨k, hk, rfl⟩
            rw [(hE_k k hk).2.2.2.2.2] at hpu
            exact (Option.some.inj hpu) ▸ (hE_dist_opt _ hvE).2
        parent_mono_prefix := fun i j u v pu pv iu iv hij hj hu hv hpu hpv hiu hiv ↦ by
          change j < st.p + E.length at hj
          by_cases hjp : j < st.p
          · exact hI.parent_mono_prefix i j u v pu pv iu iv hij hjp hu hv hpu hpv hiu hiv
          · have hkj : j - st.p < E.length := by omega
            have hgj := (hE_k (j - st.p) hkj).2.2.1
            rw [show st.p + (j - st.p) = j by omega] at hgj
            have hv_eq : v = E[j - st.p] := Option.some.inj (hv.symm.trans hgj)
            subst v
            rw [(hE_k (j - st.p) hkj).2.2.2.2.2] at hpv
            have hpv_eq : pv = node := (Option.some.inj hpv).symm
            subst pv
            rw [hnode_bi] at hiv
            have hiv_eq : iv = curIdx := (Option.some.inj hiv).symm
            subst iv
            by_cases hip : i < st.p
            · by_cases hi_end : i < end₀ + 1
              · have hu_pre : InPrefix st.bfs st.p u := ⟨i, hip, hu⟩
                rcases hI.pred_prefix_spec u pu hu_pre hpu with ⟨_, hpu_pre, du, hlu, hlv⟩
                rcases (hI.prefix_dist_lt u).mp ⟨i, hi_end, hu⟩ with ⟨d_u, hd_u_lt, hd_u_eq⟩
                have hlvu : st.bfs.level u = some d_u := (hI.level_prefix u d_u hu_pre).mpr hd_u_eq
                rw [hlv] at hlvu
                have hdu_lt : du < lvl - 1 := by have := Option.some.inj hlvu; omega
                rcases hpu_pre with ⟨jpu, hjpu_lt, hjpu_get⟩
                have hjpu_eq : jpu = iu := Option.some.inj
                  ((hI.bfsInt_prefix jpu pu (by have := hI.p_ge; omega) hjpu_get).symm.trans hiu)
                subst hjpu_eq
                have hdu_len : du < st.bfs.bfsLevel.length := by
                  have := hI.bfsLevel_len_ge; omega
                have hjpu_len : jpu < st.bfs.bfsRevInt.length := by
                  have := hI.p_ge; have := hI.p_le_revLen; omega
                have hblk := (hI.level_block_prev du hdu_len (by omega) jpu hjpu_len hjpu_lt).mp (by
                  rw [List.getElem?_eq_getElem hjpu_len] at hjpu_get
                  rwa [Option.some.inj hjpu_get])
                have hsm_lt : jpu < start₀ := by
                  rw [hI.start₀_eq]
                  cases hlm : lvl - 1 with
                  | zero => omega
                  | succ m =>
                    have hlm1 : m < st.bfs.bfsLevel.length := by
                      have := hI.lvl_ge; have := hI.bfsLevel_len_ge; omega
                    rw [BFSState.levelStart_succ, List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem hlm1]
                    simp only [Option.getD_some]
                    by_cases hdm : du = m
                    · subst hdm; omega
                    · have := hI.bfsLevel_strictMono du m hdu_len hlm1 (by omega) (by omega)
                      omega
                omega
              · rcases hSw.prefix_cur_lt i u (by omega) hip hu with
                  ⟨pu', ipu', hpu', hipu', _, hlt_c⟩
                have := Option.some.inj (hpu.symm.trans hpu'); subst pu'
                have := Option.some.inj (hiu.symm.trans hipu'); omega
            · have hki : i - st.p < E.length := by omega
              have hgi := (hE_k (i - st.p) hki).2.2.1
              rw [show st.p + (i - st.p) = i by omega] at hgi
              have hu_eq : u = E[i - st.p] := Option.some.inj (hu.symm.trans hgi)
              subst u
              rw [(hE_k (i - st.p) hki).2.2.2.2.2] at hpu
              have hpu_eq : pu = node := (Option.some.inj hpu).symm
              subst pu
              rw [hnode_bi] at hiu
              have := Option.some.inj hiu; omega
        done_parents_complete := fun u iu v hiu hu hd hopt ↦ by
          by_cases hlt : iu < curIdx
          · exact (hI.done_parents_complete u iu v hlt hu hd hopt).mono hp_le_p'
          · have hie : iu = curIdx := by omega
            subst iu
            have hun : u = node := Option.some.inj (hu.symm.trans hnode)
            subst u
            by_cases hp0 : S₀.pred v = some node
            · by_cases hvpre : InPrefix st.bfs st.p v
              · exact hvpre.mono hp_le_p'
              · exact (hinPre' v).mpr (Or.inr ((hE_mem v).mpr ⟨hvpre, hp0⟩))
            · rcases hI.thisLevel_complete node curIdx v le_rfl hcur_le hnode hd hopt hp0 with
                ⟨qs, hqs, _⟩
              rw [htl_none] at hqs; cases hqs
        succ_done := fun u iu hiu hu ↦ by
          by_cases hlt : iu < curIdx
          · rcases hI.succ_done u iu hlt hu with ⟨hnd, hmem, hch⟩
            refine ⟨hnd, fun w ↦ ?_, hch⟩
            rw [hmem, hinPre']
            have hun : u ≠ node := by
              intro heq; subst heq
              have := hI.prefix_nodup iu curIdx (by have := hI.p_ge; omega)
                (by have := hI.p_ge; omega) (hu.trans hnode.symm)
              omega
            constructor
            · rintro ⟨hwpre, hpw⟩; exact ⟨Or.inl hwpre, hpw⟩
            · rintro ⟨hwpre | hwE, hpw⟩
              · exact ⟨hwpre, hpw⟩
              · rcases List.mem_iff_getElem.mp hwE with ⟨k, hk, rfl⟩
                rw [(hE_k k hk).2.2.2.2.2] at hpw
                exact (hun (Option.some.inj hpw).symm).elim
          · have hie : iu = curIdx := by omega
            subst iu
            have hun : u = node := Option.some.inj (hu.symm.trans hnode)
            subst u
            refine ⟨hE_nd, fun w ↦ ?_, ?_⟩
            · rw [hinPre']
              constructor
              · intro hwE
                rcases List.mem_iff_getElem.mp hwE with ⟨k, hk, rfl⟩
                exact ⟨Or.inr hwE, (hE_k k hk).2.2.2.2.2⟩
              · rintro ⟨hwpre | hwE, hpw⟩
                · exact (hno_old_child w hwpre hpw).elim
                · exact hwE
            · exact isChain_of_consecutive fun k hk ↦ (hE_k k hk).2.1
        succ_after := fun u hnot ↦
          hsucc_after_cur u (by rintro ⟨iu, h1, h2, h3⟩; exact hnot ⟨iu, by omega, h2, h3⟩)
        unfin_level := fun v hv ↦ hI.unfin_level v (fun h ↦ hv (h.mono hp_le_p'))
        unfin_pred := fun v hv ↦ hI.unfin_pred v (fun h ↦ hv (h.mono hp_le_p'))
        unfin_bfsInt := fun v hv ↦ hI.unfin_bfsInt v (fun h ↦ hv (h.mono hp_le_p'))
        revInt_suffix := fun i hi ↦ hI.revInt_suffix i (by change st.p + E.length ≤ i at hi; omega)
        thisLevel_dom_lvl := hI.thisLevel_dom_lvl
        thisLevel_bucket_spec := hI.thisLevel_bucket_spec
        thisLevel_complete := fun u iu v h1 h2 h3 h4 h5 h6 ↦
          hI.thisLevel_complete u iu v (by omega) h2 h3 h4 h5 h6
        nextLevel_nonempty_iff := hI.nextLevel_nonempty_iff
        nextLevel_has_dist_succ := hI.nextLevel_has_dist_succ
        nextLevel_dom_cur := fun q' hq' ↦ by
          rcases hI.nextLevel_dom_cur q' hq' with ⟨iq', h1, h2, h3, h4⟩
          exact ⟨iq', h1, show iq' < st.p + E.length by omega, h3, h4⟩
        nextLevel_bucket_spec := fun q' zs hzs ↦ by
          rcases hI.nextLevel_bucket_spec q' zs hzs with ⟨hnd, hmem⟩
          rcases hI.nextLevel_dom_cur q' (by rw [hzs]; rfl) with ⟨iq'0, _, hiq'0_lt, hq'0_get, _⟩
          refine ⟨hnd, fun z hz ↦ ?_⟩
          rcases hmem z hz with ⟨h1, h2, h3, h4, h5, h6, h7⟩
          refine ⟨h1, h2, fun hpre ↦ ?_, h4, h5, h6, ?_⟩
          · rcases (hinPre' z).mp hpre with hpre0 | hzE
            · exact h3 hpre0
            · have := (hE_dist_opt z hzE).1
              rw [h1] at this; have : lvl + 1 = lvl := Nat.cast_injective this; omega
          · intro q'' iq'' iq' hiq''_lo hiq''_lt hq''_get hiq' hq''_adj
            change iq'' < st.p + E.length at hiq''_lt
            by_cases hiq''_p : iq'' < st.p
            · exact h7 q'' iq'' iq' hiq''_lo hiq''_p hq''_get hiq' hq''_adj
            · have hiq'_eq : iq' = iq'0 := Option.some.inj
                (hiq'.symm.trans (hI.bfsInt_prefix iq'0 q' hiq'0_lt hq'0_get))
              omega
        nextLevel_covered := fun q' iq' z hiq'_lo hiq'_lt hq'_get hq'_scan hq'_adj hzd hno ↦ by
          change iq' < st.p + E.length at hiq'_lt
          have hq'_pre0 : InPrefix st.bfs st.p q' := hI.scanned_in_prefix q' hq'_scan
          have hiq'_lt_p : iq' < st.p := by
            by_contra hge
            have hk : iq' - st.p < E.length := by omega
            have hgi := (hE_k (iq' - st.p) hk).2.2.1
            rw [show st.p + (iq' - st.p) = iq' by omega] at hgi
            have hq'E : q' = E[iq' - st.p] := Option.some.inj (hq'_get.symm.trans hgi)
            exact ((hE_mem E[iq' - st.p]).mp (List.getElem_mem hk)).1 (hq'E ▸ hq'_pre0)
          exact hI.nextLevel_covered q' iq' z hiq'_lo hiq'_lt_p hq'_get hq'_scan hq'_adj hzd hno
        monitor_unfin_spec := fun z hz hmon ↦ by
          change ¬ InPrefix st.bfs (st.p + E.length) z at hz
          rcases hI.monitor_unfin_spec z (fun h ↦ hz (h.mono (by omega))) hmon with ⟨hex, hdisj⟩
          refine ⟨hex, ?_⟩
          rcases hdisj with ⟨hd, u, iu, h1, h2, h3, h4, h5, h6⟩ |
              ⟨hd, q', iq', h1, h2, h3, h4, h5, h6⟩
          · have hiu_ne : iu ≠ curIdx := by
              intro hie; subst iu
              have hun : u = node := Option.some.inj (h3.symm.trans hnode)
              subst u; rw [htl_none] at h5; simp at h5
            exact Or.inl ⟨hd, u, iu, by omega, h2, h3, h4, h5, h6⟩
          · exact Or.inr ⟨hd, q', iq', h1, show iq' < st.p + E.length by omega, h3, h4, h5, h6⟩
        monitor_rem_complete := fun u iu v h1 h2 h3 h4 h5 h6 h7 h8 ↦
          hI.monitor_rem_complete u iu v (by omega) h2 h3 h4 h5
            (fun h ↦ h6 (h.mono hp_le_p')) h7 h8
        exclude_sound := fun z hex hnot ↦
          hI.exclude_sound z hex (fun h ↦ hnot (h.mono hp_le_p'))
        unscanned_order := fun u iu hiu hget hnot hex ↦ by
          change iu < st.p + E.length at hiu
          by_cases hip : iu < st.p
          · exact hI.unscanned_order u iu hip hget hnot hex
          · have hne : E ≠ [] := by
              intro he; rw [he, List.length_nil, Nat.add_zero] at hiu; exact hip hiu
            have hk : iu - st.p < E.length := by omega
            have hgi := (hE_k (iu - st.p) hk).2.2.1
            rw [show st.p + (iu - st.p) = iu by omega] at hgi
            have hu_eq : u = E[iu - st.p] := Option.some.inj (hget.symm.trans hgi)
            subst u
            refine ⟨(hE_k (iu - st.p) hk).2.2.2.1.trans (hE_k (iu - st.p) hk).2.2.2.2.1.symm,
              fun w iw₀ iu₀ h1 h2 h3 ↦ ?_⟩
            have hiu0_eq : iu₀ = iu := by
              have hbi := (hE_k (iu - st.p) hk).1
              rw [show st.p + (iu - st.p) = iu by omega] at hbi
              exact Option.some.inj (h2.symm.trans hbi)
            by_cases hiw_p : iw₀ < st.p
            · rcases hprior_ne hne w iw₀ h1 hiw_p with ⟨iw, hiw, hw_get⟩
              exact ⟨iw, by omega, hw_get⟩
            · exact ⟨iw₀, by omega,
                (hI.revInt_suffix iw₀ (by omega)).trans ((hS₀.bfsInt_iff_revInt w iw₀).mp h1)⟩
        scanned_nodup := hI.scanned_nodup
        scanned_in_prefix := fun q' hq' ↦ (hI.scanned_in_prefix q' hq').mono hp_le_p'
        scanned_in_subtree := hI.scanned_in_subtree
        edgesScanned_eq := hI.edgesScanned_eq
        fastPathSkips_le := by
          change st.work.fastPathSkips + 1 ≤ st.work.parentsVisited + 1
          have := hI.fastPathSkips_le; omega
        verticesEmitted_le := by
          change st.work.verticesEmitted ≤ st.p + E.length
          have := hI.verticesEmitted_le; omega }
  refine
    { base := hI'
      succ_untouched := hsucc_after_cur
      prefix_cur_lt := fun i v hi_lo hi_hi hget ↦ by
        change i < st.p + E.length at hi_hi
        by_cases hip : i < st.p
        · rcases hSw.prefix_cur_lt i v hi_lo hip hget with ⟨u, pu, h1, h2, h3, h4⟩
          exact ⟨u, pu, h1, h2, h3, by omega⟩
        · have hk : i - st.p < E.length := by omega
          have hgi := (hE_k (i - st.p) hk).2.2.1
          rw [show st.p + (i - st.p) = i by omega] at hgi
          have hv : v = E[i - st.p] := Option.some.inj (hget.symm.trans hgi)
          subst v
          exact ⟨node, curIdx, (hE_k (i - st.p) hk).2.2.2.2.2, hnode_bi, hcur_ge, by omega⟩
      nextLevel_keys_scanned := hSw.nextLevel_keys_scanned
      prefix_excl_false := fun u iu hiu hget hnot ↦ by
        change iu < st.p + E.length at hiu
        by_cases hip : iu < st.p
        · exact hSw.prefix_excl_false u iu hip hget hnot
        · have hk : iu - st.p < E.length := by omega
          have hgi := (hE_k (iu - st.p) hk).2.2.1
          rw [show st.p + (iu - st.p) = iu by omega] at hgi
          have hu_eq : u = E[iu - st.p] := Option.some.inj (hget.symm.trans hgi)
          subst u
          exact hE_excl_f _ (List.getElem_mem hk) }

end FastPath

end Papers.arxiv_2604_12370
