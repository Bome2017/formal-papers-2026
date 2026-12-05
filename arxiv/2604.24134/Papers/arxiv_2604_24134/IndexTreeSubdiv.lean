module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, John Iacono, Eva
   Rotenberg, Daniel Rutschmann, "Near-Optimal Working-Set Heaps and Dijkstra on Pointer
   Machines", arXiv:2604.24134, https://arxiv.org/abs/2604.24134. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24134.IndexTreeSubdivNode
import Mathlib.Tactic.Linarith

/-!
# Subdivided Index Tree Construction on Pointer Machines (Lemma 6)

Formalizes Lemma 6 (`lemm:tree`, `main.tex:399-406`, subdivision proof `main.tex:512-513`) of
arXiv:2604.24134 on `Cslib.PointerMachine`, together with bottom-up subtree-minimum computation
(`PMTreeRep.MinLeafInv`, `main.tex:414-416`).

Starting from the weak index tree of Lemma 7 (`buildWeakTreeCode`), `subdivideAndMinCode` runs two
linear-time bottom-up passes (`nonSpine` via `fAux`, then `spine` via `fSpinePrev`), calling
`subdivideNodeCode` on each internal node. Every original edge is subdivided into length `2`, so
leaf depths double to `≤ 4 * upArrowInv (i + 1) ≤ 4 * α(i + 1) + 16`, while ancestor degrees drop
from `≤ 27 * (i + 1)` to `≤ 8 * Nat.sqrt (i + 1) + 8`, and every node's `fMinLeaf` pointer tracks
the minimum-key leaf in its subtree.

## Main results

* `Papers.arxiv_2604_24134.wp_buildSubdividedTreeCode`: `WP` specification and `≤ 269 * m + 530`
  instruction bound exporting `PMTreeRep`, `PMTreeRep.MinLeafInv`, depth `≤ 4 * upArrowInv (i + 1)`,
  and ancestor degree `≤ 8 * Nat.sqrt (i + 1) + 8`.
* `Papers.arxiv_2604_24134.lemma_tree`: Lemma 6 (`lemm:tree`, `main.tex:399-406`) as a flat
  halting `Cslib.PointerMachine.Executes` program with `Nat.inverseAckermann` and `Nat.sqrt`
  bounds.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine IndexTreePM

section SubdivFull

variable {α : Type} [LinearOrder α]

/-- Total number of child edges across `order = wtm.nonSpine ++ wtm.spine` is at most
`leaves.length + order.length` (since each node has a unique parent in `T`). -/
private theorem sum_children_le {h : List (Record (cmpModel α) pmLayout)} {leaves : List ℕ}
    {T : PMTreeRep h leaves} (wtm : WeakTreeMeta h leaves T) :
    ((wtm.nonSpine ++ wtm.spine).flatMap T.childrenOf).length ≤
      leaves.length + (wtm.nonSpine ++ wtm.spine).length := by
  set order := wtm.nonSpine ++ wtm.spine
  have hflat_nd : (order.flatMap T.childrenOf).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u hu => T.children_nodup u ((wtm.nodes_eq u).mpr (Or.inr hu)), ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij c hc1 hc2
    have hp1 :=
      (T.child_parent _ ((wtm.nodes_eq _).mpr (Or.inr (List.getElem_mem hi))) c hc1).2.1
    have hp2 :=
      (T.child_parent _ ((wtm.nodes_eq _).mpr (Or.inr (List.getElem_mem hj))) c hc2).2.1
    rw [hp1, Option.some.injEq] at hp2
    have := (List.Nodup.getElem_inj_iff wtm.internal_nodup).mp hp2
    omega
  have hsub : ∀ c ∈ order.flatMap T.childrenOf, c ∈ leaves ++ order := by
    intro c hc
    rw [List.mem_flatMap] at hc
    obtain ⟨u, hu, hcu⟩ := hc
    have hc_mem := (T.child_parent u ((wtm.nodes_eq u).mpr (Or.inr hu)) c hcu).1
    exact List.mem_append.mpr ((wtm.nodes_eq c).mp hc_mem)
  have hcard : (order.flatMap T.childrenOf).toFinset.card ≤ (leaves ++ order).toFinset.card :=
    Finset.card_le_card (fun c hc => List.mem_toFinset.mpr (hsub c (List.mem_toFinset.mp hc)))
  rw [List.toFinset_card_of_nodup hflat_nd] at hcard
  have hle2 : (leaves ++ order).toFinset.card ≤ (leaves ++ order).length := List.toFinset_card_le _
  rw [List.length_append] at hle2
  omega

/-- Subtree leaf set of a leaf `a ∈ leaves` is `{a}`. -/
theorem subtreeLeaves_of_leaf {h : List (Record (cmpModel α) pmLayout)} {leaves : List ℕ}
    {T : PMTreeRep h leaves} {a : ℕ} (ha : a ∈ leaves) :
    T.SubtreeLeaves a = {a} := by
  ext b; constructor
  · intro hb
    rcases (T.mem_subtreeLeaves_iff (T.leaves_mem a ha) hb.1).mp hb with rfl | ⟨c, hc, _⟩
    · rfl
    · rw [T.leaves_no_children a ha] at hc; cases hc
  · intro hb
    rw [Set.mem_singleton_iff.mp hb]
    exact ⟨ha, .refl a⟩

/-- Subtree leaf set of an internal node `u ∉ leaves` is the union of its children's leaf sets. -/
theorem subtreeLeaves_of_internal {h : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} {T : PMTreeRep h leaves} {u : ℕ} (hu : u ∈ T.nodes) (hnl : u ∉ leaves) :
    T.SubtreeLeaves u = ⋃ c ∈ T.childrenOf u, T.SubtreeLeaves c := by
  ext a
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro ha
    have ha_l : a ∈ leaves := ha.1
    rcases (T.mem_subtreeLeaves_iff hu ha_l).mp ha with rfl | ⟨c, hc, hac⟩
    · exact absurd ha_l hnl
    · exact ⟨c, hc, hac⟩
  · rintro ⟨c, hc, hac⟩
    exact (T.mem_subtreeLeaves_iff hu hac.1).mpr (Or.inr ⟨c, hc, hac⟩)

/-- Invariant after subdividing the first `done` internal nodes of
`order = wtm.nonSpine ++ wtm.spine`. -/
private structure SubdivPassInv {h0 hWeak : List (Record (cmpModel α) pmLayout)} {leaves : List ℕ}
    (T : PMTreeRep hWeak leaves) (wtm : WeakTreeMeta hWeak leaves T)
    (done : ℕ) (midsOf chunkOf : ℕ → List ℕ) (allMids : List ℕ)
    (x : State (cmpModel α) pmLayout) : Prop where
  done_le : done ≤ (wtm.nonSpine ++ wtm.spine).length
  h_len_ge : hWeak.length ≤ x.heap.length
  null_reg : x.ptr rNull = none
  root_reg : x.ptr rRoot = some T.root
  root_par : heapPtr x.heap T.root fPar = none
  allMids_nodup : allMids.Nodup
  allMids_fresh : ∀ v ∈ allMids, hWeak.length ≤ v ∧ v < x.heap.length
  midsOf_undone : ∀ u, u ∉ (wtm.nonSpine ++ wtm.spine).take done → midsOf u = []
  midsOf_sub : ∀ u ∈ (wtm.nonSpine ++ wtm.spine).take done, ∀ v ∈ midsOf u, v ∈ allMids
  midsOf_disj : ∀ u₁ ∈ (wtm.nonSpine ++ wtm.spine).take done,
    ∀ u₂ ∈ (wtm.nonSpine ++ wtm.spine).take done, u₁ ≠ u₂ →
      ∀ v ∈ midsOf u₁, v ∉ midsOf u₂
  allMids_cover : ∀ v ∈ allMids, ∃ u ∈ (wtm.nonSpine ++ wtm.spine).take done, v ∈ midsOf u
  done_props : ∀ u ∈ (wtm.nonSpine ++ wtm.spine).take done,
    (midsOf u).Nodup ∧
    (midsOf u).length ≤
      (if T.childrenOf u = [] then 0 else Nat.sqrt (2 * (T.childrenOf u).length) + 1) ∧
    LinkedList x.heap fNextSib (heapPtr x.heap u fChild) (midsOf u) ∧
    (∀ v ∈ midsOf u,
      heapPtr x.heap v fPar = some u ∧
      LinkedList x.heap fNextSib (heapPtr x.heap v fChild) (chunkOf v) ∧
      (chunkOf v).Nodup ∧
      (chunkOf v).length ≤ (midsOf u).length ∧
      (∀ c ∈ chunkOf v, c ∈ T.childrenOf u ∧ heapPtr x.heap c fPar = some v) ∧
      MinWitness x.heap (⋃ c ∈ chunkOf v, T.SubtreeLeaves c) (heapPtr x.heap v fMinLeaf)) ∧
    (∀ c ∈ T.childrenOf u, ∃! v, v ∈ midsOf u ∧ c ∈ chunkOf v) ∧
    MinWitness x.heap (T.SubtreeLeaves u) (heapPtr x.heap u fMinLeaf)
  undone_children : ∀ u ∈ (wtm.nonSpine ++ wtm.spine).drop done,
    LinkedList x.heap fNextSib (heapPtr x.heap u fChild) (T.childrenOf u)
  leaves_min : ∀ a ∈ leaves, heapPtr x.heap a fMinLeaf = some a
  leaves_child : ∀ a ∈ leaves, heapPtr x.heap a fChild = none
  pres_aux : ∀ b < hWeak.length, heapPtr x.heap b fAux = heapPtr hWeak b fAux
  pres_sp : ∀ b < hWeak.length, heapPtr x.heap b fSpinePrev = heapPtr hWeak b fSpinePrev
  pres_leafNext : ∀ b < hWeak.length, heapPtr x.heap b fLeafNext = heapPtr hWeak b fLeafNext
  data_eq : ∀ b < hWeak.length, heapData x.heap b dVal = heapData hWeak b dVal
  ext_h0 : HeapExtendsOutside {a | a ∈ leaves} h0 x.heap

/-- One step of subdividing `u = (wtm.nonSpine ++ wtm.spine)[done]` advances `SubdivPassInv`
from `done` to `done + 1`. -/
private theorem wp_subdividePassStep {h0 hWeak : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} {T : PMTreeRep hWeak leaves} {wtm : WeakTreeMeta hWeak leaves T}
    (h0_le : h0.length ≤ hWeak.length)
    (hint_ge : ∀ u ∈ wtm.nonSpine ++ wtm.spine, h0.length ≤ u)
    {done : ℕ} (hd : done < (wtm.nonSpine ++ wtm.spine).length)
    {midsOf chunkOf : ℕ → List ℕ} {allMids : List ℕ} {x0 : State (cmpModel α) pmLayout}
    (inv : SubdivPassInv (h0 := h0) T wtm done midsOf chunkOf allMids x0)
    (hnode : x0.ptr rNode = some (wtm.nonSpine ++ wtm.spine)[done]) :
    WP (subdivideNodeCode (α := α)) x0 fun y t =>
      t ≤ 50 * (T.childrenOf (wtm.nonSpine ++ wtm.spine)[done]).length + 6 ∧
      (∀ r, r ≠ rNewChunk → r ≠ rTmp → r ≠ rPrevChunk → r ≠ rScan → r ≠ rChild →
        r ≠ rChildRem → r ≠ rMinCand → r ≠ rTarget → y.ptr r = x0.ptr r) ∧
      ∃ midsOf' chunkOf' allMids',
        SubdivPassInv (h0 := h0) T wtm (done + 1) midsOf' chunkOf' allMids' y := by
  set order := wtm.nonSpine ++ wtm.spine
  set u := order[done]
  set cs := T.childrenOf u
  have hu_mem : u ∈ order := List.getElem_mem hd
  have hu_nodes : u ∈ T.nodes := (wtm.nodes_eq u).mpr (Or.inr hu_mem)
  have hu_not_leaf : u ∉ leaves := wtm.internal_disjoint_leaves u hu_mem
  have hu_lt_w : u < hWeak.length := T.nodes_lt u hu_nodes
  have hu_lt_x : u < x0.heap.length := lt_of_lt_of_le hu_lt_w inv.h_len_ge
  have hu_in_drop : u ∈ order.drop done := by
    have hget : (order.drop done)[0]'(by simp; omega) = u := by simp [u]
    rw [← hget]; exact List.getElem_mem _
  have hcs_nd : cs.Nodup := T.children_nodup u hu_nodes
  have hcs_lt_w : ∀ c ∈ cs, c < hWeak.length := fun c hc =>
    T.nodes_lt c (T.child_parent u hu_nodes c hc).1
  have hcs_lt_x : ∀ c ∈ cs, c < x0.heap.length := fun c hc =>
    lt_of_lt_of_le (hcs_lt_w c hc) inv.h_len_ge
  have hu_not_cs : u ∉ cs := fun hm => by
    have hdep := (T.child_parent u hu_nodes u hm).2.2; omega
  have hcs_ready : ∀ c ∈ cs, c ∈ leaves ∨ c ∈ order.take done := fun c hc => by
    rcases wtm.topo_order done hd c hc with hl | ⟨j, hj, hjeq⟩
    · exact Or.inl hl
    · right
      have hj_lt : j < (order.take done).length := by rw [List.length_take]; omega
      have hget : (order.take done)[j]'hj_lt = c := by rw [List.getElem_take]; exact hjeq
      rw [← hget]; exact List.getElem_mem hj_lt
  have hcs_min : ∀ c ∈ cs, MinWitness x0.heap (T.SubtreeLeaves c) (heapPtr x0.heap c fMinLeaf) := by
    intro c hc
    rcases hcs_ready c hc with hl | hprev
    · rw [inv.leaves_min c hl, subtreeLeaves_of_leaf hl]
      exact minWitness_singleton _ c
    · exact (inv.done_props c hprev).2.2.2.2.2
  have hS_lt : ∀ c ∈ cs, ∀ a ∈ T.SubtreeLeaves c, a < x0.heap.length := fun c _ a ha =>
    lt_of_lt_of_le (T.nodes_lt a (T.leaves_mem a ha.1)) inv.h_len_ge
  refine (wp_subdivideNodeCode inv.null_reg hnode hu_lt_x hcs_nd hcs_lt_x hu_not_cs
    (inv.undone_children u hu_in_drop) hcs_min hS_lt).mono ?_
  rintro y t ⟨ht, hlen_yx, hyreg, newMids, newChunk, hnm_nd, hnm_fresh, hnm_deg, hu_ch,
    hnm_par, hnm_ch, hnm_cnd, hnm_cdeg, hnm_cpar, hnm_min, hnm_part, hu_min,
    hy_oth_heap, hy_oth_fields, hy_oth_ch, hy_oth_ml, hy_u_oth, hy_dat⟩
  have htake_succ : order.take (done + 1) = order.take done ++ [u] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hd, Option.toList_some]
  have hu_not_take : u ∉ order.take done := fun hm => by
    have hnd : order.Nodup := wtm.internal_nodup
    rw [← List.take_append_drop done order] at hnd
    exact (List.nodup_append.mp hnd).2.2 u hm u hu_in_drop rfl
  have hnm_disj_all : ∀ v ∈ newMids, v ∉ allMids := fun v hv hm => by
    have h1 := (hnm_fresh v hv).1; have h2 := (inv.allMids_fresh v hm).2; omega
  have hcs_not_drop : ∀ c ∈ cs, c ∉ order.drop (done + 1) := fun c hc hdrop => by
    rcases hcs_ready c hc with hl | hprev
    · exact wtm.internal_disjoint_leaves c (List.mem_of_mem_drop hdrop) hl
    · have hnd : order.Nodup := wtm.internal_nodup
      rw [← List.take_append_drop done order] at hnd
      have hdm : c ∈ order.drop done := by
        obtain ⟨r, hr, hrc⟩ := List.mem_iff_getElem.mp hdrop
        have hr1 : done + 1 + r < order.length := by simp only [List.length_drop] at hr; omega
        have heq : order[done + 1 + r] = c := by simpa [List.getElem_drop] using hrc
        have hget : (order.drop done)[1 + r]'(by simp only [List.length_drop]; omega) = c := by
          rw [List.getElem_drop]; simpa [Nat.add_assoc] using heq
        rw [← hget]; exact List.getElem_mem _
      exact (List.nodup_append.mp hnd).2.2 c hprev c hdm rfl
  let midsOf' := Function.update midsOf u newMids
  let chunkOf' := fun v => if v ∈ newMids then newChunk v else chunkOf v
  let allMids' := newMids ++ allMids
  have hall_nd' : allMids'.Nodup :=
    List.nodup_append.mpr ⟨hnm_nd, inv.allMids_nodup, fun a ha b hb heq =>
      hnm_disj_all a ha (heq ▸ hb)⟩
  have hcs_disj_prev_ch : ∀ w ∈ order.take done, ∀ v ∈ midsOf w, ∀ c ∈ chunkOf v, c ∉ cs := by
    intro w hw v hv c hc hccs
    have hcw : c ∈ T.childrenOf w := (((inv.done_props w hw).2.2.2.1 v hv).2.2.2.2.1 c hc).1
    have hw_nd : w ∈ T.nodes := (wtm.nodes_eq w).mpr (Or.inr (List.mem_of_mem_take hw))
    have hp1 := (T.child_parent w hw_nd c hcw).2.1
    have hp2 := (T.child_parent u hu_nodes c hccs).2.1
    rw [hp1, Option.some.injEq] at hp2
    exact hu_not_take (hp2 ▸ hw)
  have hu_not_prev_ch : ∀ w ∈ order.take done, ∀ v ∈ midsOf w, u ∉ chunkOf v :=
      fun w hw v hv huc => by
    have hcu := (((inv.done_props w hw).2.2.2.1 v hv).2.2.2.2.1 u huc).1
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hw
    have hj_lt : j < done := by simp only [List.length_take] at hj; omega
    have hwu : order[j]'(by omega) = w := by simpa [List.getElem_take] using hjeq
    rcases wtm.topo_order j (by omega) u (hwu.symm ▸ hcu) with hl | ⟨j', hj', hj'eq⟩
    · exact hu_not_leaf hl
    · have := (List.Nodup.getElem_inj_iff wtm.internal_nodup).mp hj'eq
      omega
  have hsub_u_eq : (⋃ c ∈ cs, T.SubtreeLeaves c) = T.SubtreeLeaves u :=
    (subtreeLeaves_of_internal hu_nodes hu_not_leaf).symm
  refine ⟨ht, hyreg, midsOf', chunkOf', allMids', {
    done_le := by omega
    h_len_ge := le_trans inv.h_len_ge hlen_yx
    null_reg := (hyreg rNull (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans inv.null_reg
    root_reg := (hyreg rRoot (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans inv.root_reg
    root_par := by
      by_cases hru : T.root = u
      · rw [hru, hy_u_oth fPar (by decide) (by decide), ← hru]; exact inv.root_par
      · have hr_ncs : T.root ∉ cs := fun hm => by
          have hp := (T.child_parent u hu_nodes T.root hm).2.1
          rw [T.root_parent] at hp; cases hp
        have hreq := hy_oth_heap T.root (lt_of_lt_of_le (T.nodes_lt _ T.root_mem) inv.h_len_ge)
          hru hr_ncs
        rw [heapPtr_congr hreq]; exact inv.root_par
    allMids_nodup := hall_nd'
    allMids_fresh := fun v hv => by
      rcases List.mem_append.mp hv with h1 | h2
      · obtain ⟨ha, hb⟩ := hnm_fresh v h1; exact ⟨le_trans inv.h_len_ge ha, hb⟩
      · obtain ⟨ha, hb⟩ := inv.allMids_fresh v h2; exact ⟨ha, lt_of_lt_of_le hb hlen_yx⟩
    midsOf_undone := fun w hw => by
      have hwu : w ≠ u := fun heq => hw (by rw [htake_succ, heq]; simp)
      have hw0 : w ∉ order.take done := fun hm => hw (by rw [htake_succ]; simp [hm])
      simp [midsOf', Function.update_of_ne hwu, inv.midsOf_undone w hw0]
    midsOf_sub := fun w hw v hv => by
      rw [htake_succ, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw0 | rfl
      · have hwu : w ≠ u := fun heq => hu_not_take (heq ▸ hw0)
        simp only [midsOf', Function.update_of_ne hwu] at hv
        exact List.mem_append_right _ (inv.midsOf_sub w hw0 v hv)
      · simp only [midsOf', Function.update_self] at hv
        exact List.mem_append_left _ hv
    midsOf_disj := fun w1 hw1 w2 hw2 hne v hv1 hv2 => by
      rw [htake_succ, List.mem_append, List.mem_singleton] at hw1 hw2
      rcases hw1 with h1 | rfl <;> rcases hw2 with h2 | rfl
      · have h1u : w1 ≠ u := fun heq => hu_not_take (heq ▸ h1)
        have h2u : w2 ≠ u := fun heq => hu_not_take (heq ▸ h2)
        simp only [midsOf', Function.update_of_ne h1u] at hv1
        simp only [midsOf', Function.update_of_ne h2u] at hv2
        exact inv.midsOf_disj w1 h1 w2 h2 hne v hv1 hv2
      · have h1u : w1 ≠ u := fun heq => hu_not_take (heq ▸ h1)
        simp only [midsOf', Function.update_of_ne h1u] at hv1
        simp only [midsOf', Function.update_self] at hv2
        exact hnm_disj_all v hv2 (inv.midsOf_sub w1 h1 v hv1)
      · have h2u : w2 ≠ u := fun heq => hu_not_take (heq ▸ h2)
        simp only [midsOf', Function.update_self] at hv1
        simp only [midsOf', Function.update_of_ne h2u] at hv2
        exact hnm_disj_all v hv1 (inv.midsOf_sub w2 h2 v hv2)
      · exact hne rfl
    allMids_cover := fun v hv => by
      rcases List.mem_append.mp hv with h1 | h2
      · exact ⟨u, by rw [htake_succ]; simp, by simp [midsOf', h1]⟩
      · obtain ⟨w, hw, hvw⟩ := inv.allMids_cover v h2
        have hwu : w ≠ u := fun heq => hu_not_take (heq ▸ hw)
        have hw' : w ∈ order.take done := hw
        exact ⟨w, by rw [htake_succ]; simp [hw'], by simp [midsOf', Function.update_of_ne hwu, hvw]⟩
    done_props := fun w hw => by
      rw [htake_succ, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw0 | rfl
      · have hwu : w ≠ u := fun heq => hu_not_take (heq ▸ hw0)
        have hdp := inv.done_props w hw0
        have hw_lt_x : w < x0.heap.length := lt_of_lt_of_le
          (T.nodes_lt w ((wtm.nodes_eq w).mpr (Or.inr (List.mem_of_mem_take hw0)))) inv.h_len_ge
        have hw_mid_eq (v : ℕ) (hv : v ∈ midsOf w) : y.heap[v]? = x0.heap[v]? := by
          have hv_all := inv.midsOf_sub w hw0 v hv
          have hv_fr := inv.allMids_fresh v hv_all
          exact hy_oth_heap v hv_fr.2 (by omega) (fun hm => by have := hcs_lt_w v hm; omega)
        simp only [midsOf', Function.update_of_ne hwu]
        refine ⟨hdp.1, hdp.2.1, ?_, fun v hv => ?_, ?_, ?_⟩
        · rw [hy_oth_ch w hw_lt_x hwu]
          exact hdp.2.2.1.transport (fun v hv => hw_mid_eq v hv) hlen_yx
        · have hv_all := inv.midsOf_sub w hw0 v hv
          have hv_nm : v ∉ newMids := fun hm => hnm_disj_all v hm hv_all
          have hvp := hdp.2.2.2.1 v hv
          have hveq := hw_mid_eq v hv
          simp only [chunkOf', hv_nm, ↓reduceIte]
          refine ⟨by rw [heapPtr_congr hveq]; exact hvp.1, ?_, hvp.2.2.1, hvp.2.2.2.1, ?_, ?_⟩
          · rw [heapPtr_congr hveq]
            exact hvp.2.1.transport (fun c hc =>
              hy_oth_heap c (lt_of_lt_of_le (T.nodes_lt c (T.child_parent w
                ((wtm.nodes_eq w).mpr (Or.inr (List.mem_of_mem_take hw0))) c
                (hvp.2.2.2.2.1 c hc).1).1) inv.h_len_ge)
                (fun heq => hu_not_prev_ch w hw0 v hv (heq ▸ hc))
                (hcs_disj_prev_ch w hw0 v hv c hc)) hlen_yx
          · intro c hc
            have hcp := hvp.2.2.2.2.1 c hc
            have hceq : y.heap[c]? = x0.heap[c]? :=
              hy_oth_heap c (lt_of_lt_of_le (T.nodes_lt c (T.child_parent w
                ((wtm.nodes_eq w).mpr (Or.inr (List.mem_of_mem_take hw0))) c hcp.1).1) inv.h_len_ge)
                (fun heq => hu_not_prev_ch w hw0 v hv (heq ▸ hc))
                (hcs_disj_prev_ch w hw0 v hv c hc)
            exact ⟨hcp.1, by rw [heapPtr_congr hceq]; exact hcp.2⟩
          · rw [heapPtr_congr hveq]
            exact minWitness_transport hvp.2.2.2.2.2 (fun a _ => hy_dat a dVal)
        · intro c hc
          obtain ⟨v, ⟨hvm, hcv⟩, huniq⟩ := hdp.2.2.2.2.1 c hc
          have hv_nm : v ∉ newMids := fun hm => hnm_disj_all v hm (inv.midsOf_sub w hw0 v hvm)
          refine ⟨v, ⟨hvm, by simp [chunkOf', hv_nm, hcv]⟩, fun v' ⟨hv'm, hcv'⟩ => ?_⟩
          have hv'_nm : v' ∉ newMids := fun hm => hnm_disj_all v' hm (inv.midsOf_sub w hw0 v' hv'm)
          simp only [chunkOf', hv'_nm, ↓reduceIte] at hcv'
          exact huniq v' ⟨hv'm, hcv'⟩
        · rw [hy_oth_ml w hw_lt_x hwu]
          exact minWitness_transport hdp.2.2.2.2.2 (fun a _ => hy_dat a dVal)
      · simp only [midsOf', Function.update_self]
        refine ⟨hnm_nd, hnm_deg, hu_ch, fun v hv => ?_, ?_, hsub_u_eq ▸ hu_min⟩
        · simp only [chunkOf', hv, ↓reduceIte]
          exact ⟨hnm_par v hv, hnm_ch v hv, hnm_cnd v hv, hnm_cdeg v hv, hnm_cpar v hv,
            hnm_min v hv⟩
        · intro c hc
          obtain ⟨v, ⟨hvm, hcv⟩, huniq⟩ := hnm_part c hc
          refine ⟨v, ⟨hvm, by simp [chunkOf', hvm, hcv]⟩, fun v' ⟨hv'm, hcv'⟩ => ?_⟩
          simp only [chunkOf', hv'm, ↓reduceIte] at hcv'
          exact huniq v' ⟨hv'm, hcv'⟩
    undone_children := fun w hw => by
      have hw' : w ∈ order.drop (done + 1) := hw
      have hwu : w ≠ u := fun heq => by
        have hnd : order.Nodup := wtm.internal_nodup
        rw [← List.take_append_drop (done + 1) order] at hnd
        exact (List.nodup_append.mp hnd).2.2 u (by rw [htake_succ]; simp) w hw' heq.symm
      have hw_lt_x : w < x0.heap.length := lt_of_lt_of_le
        (T.nodes_lt w ((wtm.nodes_eq w).mpr (Or.inr (List.mem_of_mem_drop hw')))) inv.h_len_ge
      have hw_drop0 : w ∈ order.drop done := by
        obtain ⟨r, hr, hrw⟩ := List.mem_iff_getElem.mp hw'
        have hr1 : done + 1 + r < order.length := by simp only [List.length_drop] at hr; omega
        have heq : order[done + 1 + r] = w := by simpa [List.getElem_drop] using hrw
        have hget : (order.drop done)[1 + r]'(by simp only [List.length_drop]; omega) = w := by
          rw [List.getElem_drop]; simpa [Nat.add_assoc] using heq
        rw [← hget]; exact List.getElem_mem _
      rw [hy_oth_ch w hw_lt_x hwu]
      exact (inv.undone_children w hw_drop0).transport_field hlen_yx (fun c hc => by
        by_cases hcu : c = u
        · rw [hcu]; exact hy_u_oth fNextSib (by decide) (by decide)
        · have hw_nd : w ∈ T.nodes := (wtm.nodes_eq w).mpr (Or.inr (List.mem_of_mem_drop hw'))
          have hcw := T.child_parent w hw_nd c hc
          have hc_lt_x := lt_of_lt_of_le (T.nodes_lt c hcw.1) inv.h_len_ge
          have hceq := hy_oth_heap c hc_lt_x hcu (fun hccs => by
            have hp2 := (T.child_parent u hu_nodes c hccs).2.1
            rw [hcw.2.1, Option.some.injEq] at hp2; exact hwu hp2)
          exact heapPtr_congr hceq)
    leaves_min := fun a ha => by
      have ha_lt_x := lt_of_lt_of_le (T.nodes_lt a (T.leaves_mem a ha)) inv.h_len_ge
      have hau : a ≠ u := fun heq => hu_not_leaf (heq ▸ ha)
      exact (hy_oth_ml a ha_lt_x hau).trans (inv.leaves_min a ha)
    leaves_child := fun a ha => by
      have ha_lt_x := lt_of_lt_of_le (T.nodes_lt a (T.leaves_mem a ha)) inv.h_len_ge
      have hau : a ≠ u := fun heq => hu_not_leaf (heq ▸ ha)
      exact (hy_oth_ch a ha_lt_x hau).trans (inv.leaves_child a ha)
    pres_aux := fun b hb =>
      (hy_oth_fields b (lt_of_lt_of_le hb inv.h_len_ge) fAux (by decide) (by decide) (by decide)
        (by decide)).trans (inv.pres_aux b hb)
    pres_sp := fun b hb =>
      (hy_oth_fields b (lt_of_lt_of_le hb inv.h_len_ge) fSpinePrev (by decide) (by decide)
        (by decide) (by decide)).trans (inv.pres_sp b hb)
    pres_leafNext := fun b hb =>
      (hy_oth_fields b (lt_of_lt_of_le hb inv.h_len_ge) fLeafNext (by decide) (by decide)
        (by decide) (by decide)).trans (inv.pres_leafNext b hb)
    data_eq := fun b hb => (hy_dat b dVal).trans (inv.data_eq b hb)
    ext_h0 := by
      refine ⟨le_trans inv.ext_h0.1 hlen_yx, fun b hb hnb => ?_⟩
      have hbu : b ≠ u := by have := hint_ge u hu_mem; omega
      have hb_ncs : b ∉ cs := fun hccs => by
        have hcm := (T.child_parent u hu_nodes b hccs).1
        rcases (wtm.nodes_eq b).mp hcm with hl | ho
        · exact hnb hl
        · have := hint_ge b ho; omega
      exact (hy_oth_heap b (lt_of_lt_of_le hb (le_trans h0_le inv.h_len_ge)) hbu hb_ncs).trans
        (inv.ext_h0.2 b hb hnb) }⟩

/-- Generic `WP` specification for either of the two `while rRem ≠ rNull` bottom-up traversal loops
in `subdivideAndMinCode` (following `fNext = fAux` over `nonSpine` or `fNext = fSpinePrev` over
`spine`). -/
private theorem wp_subdivideListLoop {h0 hWeak : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} {T : PMTreeRep hWeak leaves} {wtm : WeakTreeMeta hWeak leaves T}
    (h0_le : h0.length ≤ hWeak.length)
    (hint_ge : ∀ u ∈ wtm.nonSpine ++ wtm.spine, h0.length ≤ u)
    (fNext : Fin pmLayout.ptrFields)
    (hpres : ∀ done midsOf chunkOf allMids (x : State (cmpModel α) pmLayout),
      SubdivPassInv (h0 := h0) T wtm done midsOf chunkOf allMids x →
      ∀ b < hWeak.length, heapPtr x.heap b fNext = heapPtr hWeak b fNext) :
    ∀ (seg : List ℕ) (done : ℕ) (midsOf chunkOf : ℕ → List ℕ) (allMids : List ℕ)
      (x0 : State (cmpModel α) pmLayout)
      (_hlen : done + seg.length ≤ (wtm.nonSpine ++ wtm.spine).length),
      (∀ i (hi : i < seg.length),
        (wtm.nonSpine ++ wtm.spine)[done + i]'(by omega) = seg[i]'hi) →
      LinkedList hWeak fNext seg.head? seg →
      x0.ptr rRem = seg.head? →
      SubdivPassInv (h0 := h0) T wtm done midsOf chunkOf allMids x0 →
      WP (.loopUntil (.ptrEq rRem rNull)
          (pm[ rNode ← rRem; rRem ← rNode[fNext]; ⟪subdivideNodeCode (α := α)⟫ ])) x0 fun y t =>
        t ≤ 50 * (seg.flatMap T.childrenOf).length + 10 * seg.length + 2 ∧
        (∀ r, r ≠ rRem → r ≠ rNode → r ≠ rNewChunk → r ≠ rTmp → r ≠ rPrevChunk → r ≠ rScan →
          r ≠ rChild → r ≠ rChildRem → r ≠ rMinCand → r ≠ rTarget → y.ptr r = x0.ptr r) ∧
        ∃ midsOf' chunkOf' allMids',
          SubdivPassInv (h0 := h0) T wtm (done + seg.length) midsOf' chunkOf' allMids' y := by
  intro seg
  induction seg with
  | nil =>
    intro done midsOf chunkOf allMids x0 _ _ _ hrem inv
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hrem, inv.null_reg]) ?_
    exact ⟨by omega, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, midsOf, chunkOf, allMids,
      by simpa using inv⟩
  | cons u us ih =>
    intro done midsOf chunkOf allMids x0 hlen hidx hchain hrem inv
    have hd : done < (wtm.nonSpine ++ wtm.spine).length := by
      simp only [List.length_cons] at hlen; omega
    have hu_eq : (wtm.nonSpine ++ wtm.spine)[done]'hd = u := by
      exact hidx 0 (by simp)
    obtain ⟨_, hu_lt_w, hus_chain⟩ := hchain.uncons
    have hu_next : heapPtr x0.heap u fNext = us.head? :=
      (hpres done midsOf chunkOf allMids x0 inv u hu_lt_w).trans hus_chain.head?_eq
    refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hrem, inv.null_reg]) ?_
    refine WP_seq_movePtr_val (v := some u) hrem ?_
    refine WP_seq_loadPtr_val (v := us.head?) ptr_setPtr_self
      (by simp [State.heap_setPtr, lt_of_lt_of_le hu_lt_w inv.h_len_ge])
      (by simp [State.heap_setPtr, hu_next]) ?_
    have hinv_s : SubdivPassInv (h0 := h0) T wtm done midsOf chunkOf allMids
        ((x0.setPtr rNode (some u)).setPtr rRem us.head?) := {
      done_le := inv.done_le
      h_len_ge := by simp [State.heap_setPtr, inv.h_len_ge]
      null_reg := by
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact inv.null_reg
      root_reg := by
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact inv.root_reg
      root_par := by simp [State.heap_setPtr, inv.root_par]
      allMids_nodup := inv.allMids_nodup
      allMids_fresh := by simp only [State.heap_setPtr]; exact inv.allMids_fresh
      midsOf_undone := inv.midsOf_undone
      midsOf_sub := inv.midsOf_sub
      midsOf_disj := inv.midsOf_disj
      allMids_cover := inv.allMids_cover
      done_props := by simp only [State.heap_setPtr]; exact inv.done_props
      undone_children := by simp only [State.heap_setPtr]; exact inv.undone_children
      leaves_min := by simp only [State.heap_setPtr]; exact inv.leaves_min
      leaves_child := by simp only [State.heap_setPtr]; exact inv.leaves_child
      pres_aux := by simp only [State.heap_setPtr]; exact inv.pres_aux
      pres_sp := by simp only [State.heap_setPtr]; exact inv.pres_sp
      pres_leafNext := by simp only [State.heap_setPtr]; exact inv.pres_leafNext
      data_eq := by simp only [State.heap_setPtr]; exact inv.data_eq
      ext_h0 := by simp only [State.heap_setPtr]; exact inv.ext_h0 }
    have hnode_s : ((x0.setPtr rNode (some u)).setPtr rRem us.head?).ptr rNode =
        some (wtm.nonSpine ++ wtm.spine)[done] := by
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_self, hu_eq]
    refine (wp_subdividePassStep h0_le hint_ge hd hinv_s hnode_s).mono ?_
    rintro x1 t1 ⟨ht1, hreg1, mids1, chunk1, allM1, inv1⟩
    have hx1_rem : x1.ptr rRem = us.head? :=
      (hreg1 rRem (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans ptr_setPtr_self
    have hus_ch' : LinkedList hWeak fNext us.head? us := by
      rwa [← hus_chain.head?_eq]
    refine (ih (done + 1) mids1 chunk1 allM1 x1 (by simp only [List.length_cons] at hlen; omega)
      (fun i hi => by
        have h := hidx (i + 1) (by simp only [List.length_cons]; omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
      hus_ch' hx1_rem inv1).mono ?_
    rintro y t2 ⟨ht2, hreg2, midsFin, chunkFin, allMFin, invFin⟩
    have hlen_fm : ((u :: us).flatMap T.childrenOf).length =
        (T.childrenOf u).length + (us.flatMap T.childrenOf).length := by
      simp [List.flatMap_cons]
    rw [hu_eq] at ht1
    refine ⟨by simp only [List.length_cons]; omega,
      fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        rw [hreg2 r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, hreg1 r h3 h4 h5 h6 h7 h8 h9 h10,
          ptr_setPtr_ne h1, ptr_setPtr_ne h2],
      midsFin, chunkFin, allMFin, ?_⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using invFin

/-- Assemble the subdivided `PMTreeRep`, `MinLeafInv`, depth bound `≤ 4 * upArrowInv (i + 1)`, and
degree bound `≤ 8 * Nat.sqrt (i + 1) + 8` from the completed `SubdivPassInv`. -/
private theorem subdividedTree_of_passInv {h0 hWeak : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} {T : PMTreeRep hWeak leaves} {wtm : WeakTreeMeta hWeak leaves T}
    {midsOf chunkOf : ℕ → List ℕ} {allMids : List ℕ} {y : State (cmpModel α) pmLayout}
    (hroot_not_leaf : T.root ∉ leaves)
    (inv : SubdivPassInv (h0 := h0) T wtm (wtm.nonSpine ++ wtm.spine).length
      midsOf chunkOf allMids y) :
    ∃ T' : PMTreeRep y.heap leaves,
      T'.root = T.root ∧
      T'.nodes = T.nodes ∪ allMids.toFinset ∧
      T'.MinLeafInv ∧
      (∀ u ∈ T'.nodes, MinWitness y.heap (T'.SubtreeLeaves u) (heapPtr y.heap u fMinLeaf)) ∧
      (∀ i (hi : i < leaves.length), T'.depth leaves[i] ≤ 4 * upArrowInv (i + 1)) ∧
      (∀ i (hi : i < leaves.length), ∀ u, T'.Anc u leaves[i] →
        (T'.childrenOf u).length ≤ 8 * Nat.sqrt (i + 1) + 8) := by
  set order := wtm.nonSpine ++ wtm.spine
  have htake : order.take order.length = order := List.take_length
  have hall_disj_T : ∀ v ∈ allMids, v ∉ T.nodes := fun v hv hm => by
    have := (inv.allMids_fresh v hv).1; have := T.nodes_lt v hm; omega
  have hcover : ∀ v ∈ allMids, ∃ u ∈ order, v ∈ midsOf u := fun v hv => by
    obtain ⟨u, hu, hvu⟩ := inv.allMids_cover v hv
    exact ⟨u, List.mem_of_mem_take hu, hvu⟩
  have hdisj : ∀ u₁ ∈ order, ∀ u₂ ∈ order, u₁ ≠ u₂ → ∀ v ∈ midsOf u₁, v ∉ midsOf u₂ :=
    fun u₁ h1 u₂ h2 hne v hv => by
      simpa [htake] using inv.midsOf_disj u₁ (htake.symm ▸ h1) u₂ (htake.symm ▸ h2) hne v hv
  have hsub : ∀ u ∈ order, ∀ v ∈ midsOf u, v ∈ allMids := fun u hu v hv =>
    inv.midsOf_sub u (htake.symm ▸ hu) v hv
  have hdp : ∀ u ∈ order,
      (midsOf u).Nodup ∧
      (midsOf u).length ≤
        (if T.childrenOf u = [] then 0 else Nat.sqrt (2 * (T.childrenOf u).length) + 1) ∧
      LinkedList y.heap fNextSib (heapPtr y.heap u fChild) (midsOf u) ∧
      (∀ v ∈ midsOf u,
        heapPtr y.heap v fPar = some u ∧
        LinkedList y.heap fNextSib (heapPtr y.heap v fChild) (chunkOf v) ∧
        (chunkOf v).Nodup ∧
        (chunkOf v).length ≤ (midsOf u).length ∧
        (∀ c ∈ chunkOf v, c ∈ T.childrenOf u ∧ heapPtr y.heap c fPar = some v) ∧
        MinWitness y.heap (⋃ c ∈ chunkOf v, T.SubtreeLeaves c) (heapPtr y.heap v fMinLeaf)) ∧
      (∀ c ∈ T.childrenOf u, ∃! v, v ∈ midsOf u ∧ c ∈ chunkOf v) ∧
      MinWitness y.heap (T.SubtreeLeaves u) (heapPtr y.heap u fMinLeaf) := fun u hu =>
    inv.done_props u (htake.symm ▸ hu)
  have hmid_owner (v : ℕ) (hv : v ∈ allMids) (u : ℕ) (hu : u ∈ order) (hvu : v ∈ midsOf u) :
      Classical.choose (hcover v hv) = u := by
    obtain ⟨hu0, hvu0⟩ := Classical.choose_spec (hcover v hv)
    by_contra hne
    exact hdisj _ hu0 u hu hne v hvu0 hvu
  let nodes' : Finset ℕ := T.nodes ∪ allMids.toFinset
  let childrenOf' : ℕ → List ℕ := fun x =>
    if x ∈ allMids then chunkOf x else if x ∈ order then midsOf x else []
  let depth' : ℕ → ℕ := fun x =>
    if h : x ∈ allMids then 2 * T.depth (Classical.choose (hcover x h)) + 1 else 2 * T.depth x
  have hroot_not_mid : T.root ∉ allMids := fun hm => hall_disj_T _ hm T.root_mem
  let hT' : PMTreeRep y.heap leaves := {
    root := T.root
    nodes := nodes'
    parentOf := fun x => heapPtr y.heap x fPar
    childrenOf := childrenOf'
    depth := depth'
    nodes_lt := fun x hx => by
      rcases Finset.mem_union.mp hx with hT | hM
      · exact lt_of_lt_of_le (T.nodes_lt x hT) inv.h_len_ge
      · exact (inv.allMids_fresh x (List.mem_toFinset.mp hM)).2
    root_mem := Finset.mem_union_left _ T.root_mem
    root_parent := inv.root_par
    root_depth := by simp [depth', hroot_not_mid, T.root_depth]
    leaves_nodup := T.leaves_nodup
    leaves_mem := fun a ha => Finset.mem_union_left _ (T.leaves_mem a ha)
    leaves_no_children := fun a ha => by
      have h1 : a ∉ allMids := fun hm => hall_disj_T a hm (T.leaves_mem a ha)
      have h2 : a ∉ order := fun hm => wtm.internal_disjoint_leaves a hm ha
      simp [childrenOf', h1, h2]
    heap_par := fun _ _ => rfl
    parent_child := fun x hx hxr => by
      rcases Finset.mem_union.mp hx with hT | hM
      · obtain ⟨u, huT, hpar_u, hxu, hdep_x⟩ := T.parent_child x hT hxr
        have hu_nl : u ∉ leaves := fun hl => by
          rw [T.leaves_no_children u hl] at hxu; cases hxu
        have hu_ord : u ∈ order := ((wtm.nodes_eq u).mp huT).resolve_left hu_nl
        obtain ⟨v, ⟨hv_mids, hxv⟩, _⟩ := (hdp u hu_ord).2.2.2.2.1 x hxu
        have hv_all : v ∈ allMids := hsub u hu_ord v hv_mids
        have hvp := (hdp u hu_ord).2.2.2.1 v hv_mids
        have hx_nm : x ∉ allMids := fun hm => hall_disj_T x hm hT
        refine ⟨v, Finset.mem_union_right _ (List.mem_toFinset.mpr hv_all),
          (hvp.2.2.2.2.1 x hxv).2, by simp [childrenOf', hv_all, hxv], ?_⟩
        simp only [depth', hx_nm, ↓reduceDIte, hv_all, hmid_owner v hv_all u hu_ord hv_mids]
        omega
      · have hv_all : x ∈ allMids := List.mem_toFinset.mp hM
        obtain ⟨u, hu_ord, hxu⟩ := hcover x hv_all
        have huT : u ∈ T.nodes := (wtm.nodes_eq u).mpr (Or.inr hu_ord)
        have hu_nm : u ∉ allMids := fun hm => hall_disj_T u hm huT
        refine ⟨u, Finset.mem_union_left _ huT, ((hdp u hu_ord).2.2.2.1 x hxu).1,
          by simp [childrenOf', hu_nm, hu_ord, hxu], ?_⟩
        simp only [depth', hv_all, ↓reduceDIte, hu_nm, hmid_owner x hv_all u hu_ord hxu]
    child_parent := fun p hp c hc => by
      rcases Finset.mem_union.mp hp with hT | hM
      · have hp_nm : p ∉ allMids := fun hm => hall_disj_T p hm hT
        rcases (wtm.nodes_eq p).mp hT with hpl | hp_ord
        · have hp_no : p ∉ order := fun hm => wtm.internal_disjoint_leaves p hm hpl
          simp [childrenOf', hp_nm, hp_no] at hc
        · have hp_o : p ∈ order := hp_ord
          simp only [childrenOf', hp_nm, ↓reduceIte, hp_o] at hc
          have hc_all : c ∈ allMids := hsub p hp_o c hc
          refine ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hc_all),
            ((hdp p hp_o).2.2.2.1 c hc).1, ?_⟩
          simp only [depth', hc_all, ↓reduceDIte, hp_nm, hmid_owner c hc_all p hp_o hc]
      · have hp_all : p ∈ allMids := List.mem_toFinset.mp hM
        simp only [childrenOf', hp_all, ↓reduceIte] at hc
        obtain ⟨u, hu_ord, hpu⟩ := hcover p hp_all
        have huT : u ∈ T.nodes := (wtm.nodes_eq u).mpr (Or.inr hu_ord)
        have hcp := ((hdp u hu_ord).2.2.2.1 p hpu).2.2.2.2.1 c hc
        have hc_T := T.child_parent u huT c hcp.1
        have hc_nm : c ∉ allMids := fun hm => hall_disj_T c hm hc_T.1
        refine ⟨Finset.mem_union_left _ hc_T.1, hcp.2, ?_⟩
        simp only [depth', hc_nm, ↓reduceDIte, hp_all, hmid_owner p hp_all u hu_ord hpu]
        omega
    children_nodup := fun p hp => by
      rcases Finset.mem_union.mp hp with hT | hM
      · have hp_nm : p ∉ allMids := fun hm => hall_disj_T p hm hT
        rcases (wtm.nodes_eq p).mp hT with hpl | hp_ord
        · have hp_no : p ∉ order := fun hm => wtm.internal_disjoint_leaves p hm hpl
          simp [childrenOf', hp_nm, hp_no]
        · have hp_o : p ∈ order := hp_ord
          simp only [childrenOf', hp_nm, ↓reduceIte, hp_o]; exact (hdp p hp_o).1
      · have hp_all : p ∈ allMids := List.mem_toFinset.mp hM
        obtain ⟨u, hu_ord, hpu⟩ := hcover p hp_all
        simp only [childrenOf', hp_all, ↓reduceIte]
        exact ((hdp u hu_ord).2.2.2.1 p hpu).2.2.1
    heap_children := fun p hp => by
      rcases Finset.mem_union.mp hp with hT | hM
      · have hp_nm : p ∉ allMids := fun hm => hall_disj_T p hm hT
        rcases (wtm.nodes_eq p).mp hT with hpl | hp_ord
        · have hp_no : p ∉ order := fun hm => wtm.internal_disjoint_leaves p hm hpl
          simp only [childrenOf', hp_nm, ↓reduceIte, hp_no, inv.leaves_child p hpl]
          exact LinkedList.nil_none _ _
        · have hp_o : p ∈ order := hp_ord
          simp only [childrenOf', hp_nm, ↓reduceIte, hp_o]; exact (hdp p hp_o).2.2.1
      · have hp_all : p ∈ allMids := List.mem_toFinset.mp hM
        obtain ⟨u, hu_ord, hpu⟩ := hcover p hp_all
        simp only [childrenOf', hp_all, ↓reduceIte]
        exact ((hdp u hu_ord).2.2.2.1 p hpu).2.1
    heap_leafChain := T.heap_leafChain.transport_field inv.h_len_ge (fun a ha =>
      inv.pres_leafNext a (T.nodes_lt a (T.leaves_mem a ha))) }
  -- Correspondence between `T'.Anc` and `T.Anc`
  have hanc_to_T : ∀ {x z : ℕ}, hT'.Anc x z →
      (x ∈ T.nodes → z ∈ T.nodes → T.Anc x z) ∧
      (x ∈ T.nodes → ∀ u ∈ order, z ∈ midsOf u → T.Anc x u) ∧
      (∀ u ∈ order, x ∈ midsOf u → z ∈ T.nodes → ∃ c ∈ chunkOf x, T.Anc c z) ∧
      (∀ u ∈ order, x ∈ midsOf u → ∀ u' ∈ order, z ∈ midsOf u' →
        z = x ∨ ∃ c ∈ chunkOf x, T.Anc c u') := by
    intro x z hanc
    induction hanc with
    | refl =>
      refine ⟨fun _ _ => .refl x,
        fun hx u hu hxu => absurd (hsub u hu x hxu) (fun hm => hall_disj_T x hm hx),
        fun u hu hxu hz => absurd (hsub u hu x hxu) (fun hm => hall_disj_T x hm hz),
        fun _ _ _ _ _ _ => Or.inl rfl⟩
    | @step p w hpar hxp ih =>
      by_cases hwT : w ∈ T.nodes
      · have hwr : w ≠ T.root := fun heq => by
          rw [heq] at hpar; change heapPtr y.heap T.root fPar = some p at hpar
          rw [inv.root_par] at hpar; cases hpar
        obtain ⟨u, huT, hpar_w, hwu, _⟩ := T.parent_child w hwT hwr
        have hu_nl : u ∉ leaves := fun hl => by rw [T.leaves_no_children u hl] at hwu; cases hwu
        have hu_ord : u ∈ order := ((wtm.nodes_eq u).mp huT).resolve_left hu_nl
        obtain ⟨v, ⟨hvu, hwv⟩, _⟩ := (hdp u hu_ord).2.2.2.2.1 w hwu
        have hpar_v : heapPtr y.heap w fPar = some v :=
          ((hdp u hu_ord).2.2.2.1 v hvu).2.2.2.2.1 w hwv |>.2
        change heapPtr y.heap w fPar = some p at hpar
        rw [hpar_v, Option.some.injEq] at hpar; subst hpar
        refine ⟨fun hx _ => .step hpar_w (ih.2.1 hx u hu_ord hvu),
          fun _ u' hu' hwu' => absurd (hsub u' hu' w hwu') (fun hm => hall_disj_T w hm hwT),
          fun u0 hu0 hxu0 _ => by
            rcases ih.2.2.2 u0 hu0 hxu0 u hu_ord hvu with rfl | ⟨c, hc, hcu⟩
            · exact ⟨w, hwv, .refl w⟩
            · exact ⟨c, hc, .step hpar_w hcu⟩,
          fun _ _ _ u' hu' hwu' => absurd (hsub u' hu' w hwu') (fun hm => hall_disj_T w hm hwT)⟩
      · refine ⟨fun _ h => absurd h hwT, fun hx u hu hwu => ?_,
          fun _ _ _ h => absurd h hwT, fun u0 hu0 hxu0 u hu hwu => ?_⟩
        · have hpar_u : heapPtr y.heap w fPar = some u := ((hdp u hu).2.2.2.1 w hwu).1
          change heapPtr y.heap w fPar = some p at hpar
          rw [hpar_u, Option.some.injEq] at hpar; subst hpar
          exact ih.1 hx ((wtm.nodes_eq u).mpr (Or.inr hu))
        · have hpar_u : heapPtr y.heap w fPar = some u := ((hdp u hu).2.2.2.1 w hwu).1
          change heapPtr y.heap w fPar = some p at hpar
          rw [hpar_u, Option.some.injEq] at hpar; subst hpar
          exact Or.inr (ih.2.2.1 u0 hu0 hxu0 ((wtm.nodes_eq u).mpr (Or.inr hu)))
  have hT_to_anc : ∀ {x z : ℕ}, z ∈ T.nodes → T.Anc x z → hT'.Anc x z := by
    intro x z hz hanc
    induction hanc with
    | refl => exact .refl x
    | @step p w hpar _ ih =>
      have hwr : w ≠ T.root := fun heq => by rw [heq, T.root_parent] at hpar; cases hpar
      obtain ⟨p', hp'T, hp'eq, hwp', _⟩ := T.parent_child w hz hwr
      rw [hpar, Option.some.injEq] at hp'eq; subst hp'eq
      have hp_nl : p ∉ leaves := fun hl => by rw [T.leaves_no_children p hl] at hwp'; cases hwp'
      have hp_ord : p ∈ order := ((wtm.nodes_eq p).mp hp'T).resolve_left hp_nl
      obtain ⟨v, ⟨hvp, hwv⟩, _⟩ := (hdp p hp_ord).2.2.2.2.1 w hwp'
      have h1 : hT'.parentOf w = some v := ((hdp p hp_ord).2.2.2.1 v hvp).2.2.2.2.1 w hwv |>.2
      have h2 : hT'.parentOf v = some p := ((hdp p hp_ord).2.2.2.1 v hvp).1
      exact .step h1 (.step h2 (ih hp'T))
  have hsub_T_eq (u : ℕ) (hu : u ∈ T.nodes) : hT'.SubtreeLeaves u = T.SubtreeLeaves u := by
    ext a; constructor
    · rintro ⟨ha, hanc⟩; exact ⟨ha, (hanc_to_T hanc).1 hu (T.leaves_mem a ha)⟩
    · rintro ⟨ha, hanc⟩; exact ⟨ha, hT_to_anc (T.leaves_mem a ha) hanc⟩
  have hsub_mid_eq (u : ℕ) (hu : u ∈ order) (v : ℕ) (hv : v ∈ midsOf u) :
      hT'.SubtreeLeaves v = ⋃ c ∈ chunkOf v, T.SubtreeLeaves c := by
    ext a; simp only [Set.mem_iUnion, exists_prop]; constructor
    · rintro ⟨ha, hanc⟩
      obtain ⟨c, hc, hca⟩ := (hanc_to_T hanc).2.2.1 u hu hv (T.leaves_mem a ha)
      exact ⟨c, hc, ha, hca⟩
    · rintro ⟨c, hc, ha, hca⟩
      have hcp := ((hdp u hu).2.2.2.1 v hv).2.2.2.2.1 c hc
      have hcT := (T.child_parent u ((wtm.nodes_eq u).mpr (Or.inr hu)) c hcp.1).1
      have hpar_c : hT'.parentOf c = some v := hcp.2
      exact ⟨ha, PMTreeRep.Anc.trans hT' (.step hpar_c (.refl v))
        (hT_to_anc (T.leaves_mem a ha) hca)⟩
  have hmin_all : ∀ x ∈ hT'.nodes,
      MinWitness y.heap (hT'.SubtreeLeaves x) (heapPtr y.heap x fMinLeaf) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hT | hM
    · rw [hsub_T_eq x hT]
      rcases (wtm.nodes_eq x).mp hT with hxl | hx_ord
      · rw [subtreeLeaves_of_leaf hxl, inv.leaves_min x hxl]
        exact minWitness_singleton y.heap x
      · exact (hdp x hx_ord).2.2.2.2.2
    · have hx_all : x ∈ allMids := List.mem_toFinset.mp hM
      obtain ⟨u, hu_ord, hxu⟩ := hcover x hx_all
      rw [hsub_mid_eq u hu_ord x hxu]
      exact ((hdp u hu_ord).2.2.2.1 x hxu).2.2.2.2.2
  refine ⟨hT', rfl, rfl, ?_, hmin_all, ?_, ?_⟩
  · -- `hT'.MinLeafInv`
    constructor
    · intro hnil
      have hr_ord : T.root ∈ order :=
        ((wtm.nodes_eq T.root).mp T.root_mem).resolve_left hroot_not_leaf
      have hmt : T.SubtreeLeaves T.root = ∅ := by
        ext a; simp [T.mem_subtreeLeaves_iff_and, hnil]
      exact (hdp T.root hr_ord).2.2.2.2.2.1 hmt
    · intro x hx hne
      exact (hmin_all x hx).2 hne
  · -- Depth bound `≤ 4 * upArrowInv (i + 1)`
    intro i hi
    have hlt := T.leaves_mem _ (List.getElem_mem hi)
    have hnm : leaves[i] ∉ allMids := fun hm => hall_disj_T _ hm hlt
    change depth' leaves[i] ≤ 4 * upArrowInv (i + 1)
    simp only [depth', hnm, ↓reduceDIte]
    have := wtm.depth_bound i hi; omega
  · -- Ancestor degree bound `≤ 8 * Nat.sqrt (i + 1) + 8`
    intro i hi x hanc
    have haT : leaves[i] ∈ T.nodes := T.leaves_mem _ (List.getElem_mem hi)
    have hx_mem : x ∈ hT'.nodes := hT'.anc_mem (Finset.mem_union_left _ haT) hanc
    change (childrenOf' x).length ≤ 8 * Nat.sqrt (i + 1) + 8
    rcases Finset.mem_union.mp hx_mem with hT | hM
    · have hx_nm : x ∉ allMids := fun hm => hall_disj_T x hm hT
      rcases (wtm.nodes_eq x).mp hT with hxl | hx_ord
      · have hx_no : x ∉ order := fun hm => wtm.internal_disjoint_leaves x hm hxl
        simp [childrenOf', hx_nm, hx_no]
      · have hx_o : x ∈ order := hx_ord
        simp only [childrenOf', hx_nm, ↓reduceIte, hx_o]
        have hancT : T.Anc x leaves[i] := (hanc_to_T hanc).1 hT haT
        have hdegT : (T.childrenOf x).length ≤ 27 * (i + 1) := wtm.degree_bound i hi x hancT
        have hm := (hdp x hx_o).2.1
        split_ifs at hm with hcs0
        · omega
        · exact le_trans hm (subdivided_deg_bound hdegT)
    · have hx_all : x ∈ allMids := List.mem_toFinset.mp hM
      obtain ⟨u, hu_ord, hxu⟩ := hcover x hx_all
      simp only [childrenOf', hx_all, ↓reduceIte]
      obtain ⟨c, hc, hca⟩ := (hanc_to_T hanc).2.2.1 u hu_ord hxu haT
      have hcu := (((hdp u hu_ord).2.2.2.1 x hxu).2.2.2.2.1 c hc).1
      have hpar_c := (T.child_parent u ((wtm.nodes_eq u).mpr (Or.inr hu_ord)) c hcu).2.1
      have hancT : T.Anc u leaves[i] := PMTreeRep.Anc.trans T (.step hpar_c (.refl u)) hca
      have hdegT : (T.childrenOf u).length ≤ 27 * (i + 1) := wtm.degree_bound i hi u hancT
      have hcd := ((hdp u hu_ord).2.2.2.1 x hxu).2.2.2.1
      have hm := (hdp u hu_ord).2.1
      split_ifs at hm with hcs0
      · omega
      · exact le_trans (le_trans hcd hm) (subdivided_deg_bound hdegT)

/-- Full `WP` specification and `O(m)` worst-case instruction bound for Lemma 6
(`buildSubdividedTreeCode`): given `m` leaves linked along `fLeafNext` from `rLeafHead`,
constructs a subdivided index tree `T` with `PMTreeRep.MinLeafInv` in `≤ 269 * m + 530`
instructions. -/
theorem wp_buildSubdividedTreeCode {x0 : State (cmpModel α) pmLayout} {leaves : List ℕ}
    (hhead : x0.ptr rLeafHead = leaves.head?)
    (hchain : LinkedList x0.heap fLeafNext leaves.head? leaves)
    (hnodup : leaves.Nodup) :
    WP (buildSubdividedTreeCode (α := α)) x0 fun y t =>
      t ≤ 269 * leaves.length + 530 ∧
      y.ptr rRoot = some x0.heap.length ∧
      y.ptr rNull = none ∧
      ∃ T : PMTreeRep y.heap leaves,
        T.root = x0.heap.length ∧
        (∀ u ∈ T.nodes, u ∈ leaves ∨ x0.heap.length ≤ u) ∧
        T.MinLeafInv ∧
        (∀ u ∈ T.nodes, MinWitness y.heap (T.SubtreeLeaves u) (heapPtr y.heap u fMinLeaf)) ∧
        (∀ i (hi : i < leaves.length), T.depth leaves[i] ≤ 4 * upArrowInv (i + 1)) ∧
        (∀ i (hi : i < leaves.length), ∀ u, T.Anc u leaves[i] →
          (T.childrenOf u).length ≤ 8 * Nat.sqrt (i + 1) + 8) ∧
        (∀ a < x0.heap.length, heapData y.heap a dVal = heapData x0.heap a dVal) ∧
        HeapExtendsOutside {a | a ∈ leaves} x0.heap y.heap := by
  refine wp_buildSubdividedTreeCode_intro ?_
  refine WP_seq_bind (wp_buildWeakTreeCode hhead hchain hnodup) ?_
  rintro x1 t1 ⟨ht1, hx1_root, hx1_null, T, wtm, hTroot, hx1_ns, hx1_sp, hint_ge, hx1_dat, hx1_ext⟩
  have hroot_nl : T.root ∉ leaves := fun hm => by
    have := hchain.mem_lt hm; omega
  refine wp_subdivideAndMinCode_intro ?_
  refine WP_seq_movePtr_val (v := wtm.nonSpine.head?) hx1_ns ?_
  have hinv0 : SubdivPassInv (h0 := x0.heap) T wtm 0 (fun _ => []) (fun _ => []) []
      (x1.setPtr rRem wtm.nonSpine.head?) := {
    done_le := Nat.zero_le _
    h_len_ge := by simp [State.heap_setPtr]
    null_reg := by rw [ptr_setPtr_ne (by decide)]; exact hx1_null
    root_reg := by rw [ptr_setPtr_ne (by decide), hTroot]; exact hx1_root
    root_par := by
      simp only [State.heap_setPtr]
      exact (T.heap_par T.root T.root_mem).trans T.root_parent
    allMids_nodup := List.nodup_nil
    allMids_fresh := fun _ h => nomatch h
    midsOf_undone := fun _ _ => rfl
    midsOf_sub := fun _ h => by simp at h
    midsOf_disj := fun _ h => by simp at h
    allMids_cover := fun _ h => nomatch h
    done_props := fun _ h => by simp at h
    undone_children := fun u hu => by
      simp only [State.heap_setPtr]
      exact T.heap_children u ((wtm.nodes_eq u).mpr (Or.inr (by simpa using hu)))
    leaves_min := by simp only [State.heap_setPtr]; exact wtm.leaves_minLeaf
    leaves_child := fun a ha => by
      simp only [State.heap_setPtr]
      have hch := T.heap_children a (T.leaves_mem a ha)
      rw [T.leaves_no_children a ha] at hch
      exact hch.head?_eq
    pres_aux := fun _ _ => by simp [State.heap_setPtr]
    pres_sp := fun _ _ => by simp [State.heap_setPtr]
    pres_leafNext := fun _ _ => by simp [State.heap_setPtr]
    data_eq := fun _ _ => by simp [State.heap_setPtr]
    ext_h0 := by simp only [State.heap_setPtr]; exact hx1_ext }
  refine WP_seq_bind (wp_subdivideListLoop hx1_ext.1 hint_ge fAux
    (fun _ _ _ _ _ inv => inv.pres_aux) wtm.nonSpine 0 (fun _ => []) (fun _ => []) []
    (x1.setPtr rRem wtm.nonSpine.head?) (by simp)
    (fun i hi => by simp [List.getElem_append_left hi]) wtm.nonSpine_chain
    ptr_setPtr_self hinv0) ?_
  rintro x2 t2 ⟨ht2, hx2_reg, mids2, chunk2, allM2, inv2⟩
  have hx2_sp : x2.ptr rSpineTail = wtm.spine.head? :=
    (hx2_reg rSpineTail (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans
      ((ptr_setPtr_ne (by decide : rSpineTail ≠ rRem)).trans hx1_sp)
  refine WP_seq_movePtr_val (v := wtm.spine.head?) hx2_sp ?_
  have hinv2' : SubdivPassInv (h0 := x0.heap) T wtm wtm.nonSpine.length mids2 chunk2 allM2
      (x2.setPtr rRem wtm.spine.head?) := {
    done_le := by simp
    h_len_ge := by simp [State.heap_setPtr, inv2.h_len_ge]
    null_reg := by rw [ptr_setPtr_ne (by decide)]; exact inv2.null_reg
    root_reg := by rw [ptr_setPtr_ne (by decide)]; exact inv2.root_reg
    root_par := by simp [State.heap_setPtr, inv2.root_par]
    allMids_nodup := inv2.allMids_nodup
    allMids_fresh := by simp only [State.heap_setPtr]; exact inv2.allMids_fresh
    midsOf_undone := by simpa only [Nat.zero_add] using inv2.midsOf_undone
    midsOf_sub := by simpa using inv2.midsOf_sub
    midsOf_disj := by simpa using inv2.midsOf_disj
    allMids_cover := by simpa using inv2.allMids_cover
    done_props := by simpa [State.heap_setPtr] using inv2.done_props
    undone_children := by simpa [State.heap_setPtr] using inv2.undone_children
    leaves_min := by simp only [State.heap_setPtr]; exact inv2.leaves_min
    leaves_child := by simp only [State.heap_setPtr]; exact inv2.leaves_child
    pres_aux := by simp only [State.heap_setPtr]; exact inv2.pres_aux
    pres_sp := by simp only [State.heap_setPtr]; exact inv2.pres_sp
    pres_leafNext := by simp only [State.heap_setPtr]; exact inv2.pres_leafNext
    data_eq := by simp only [State.heap_setPtr]; exact inv2.data_eq
    ext_h0 := by simp only [State.heap_setPtr]; exact inv2.ext_h0 }
  refine (wp_subdivideListLoop hx1_ext.1 hint_ge fSpinePrev
    (fun _ _ _ _ _ inv => inv.pres_sp) wtm.spine wtm.nonSpine.length mids2 chunk2 allM2
    (x2.setPtr rRem wtm.spine.head?) (by simp)
    (fun i hi => by simp [List.getElem_append_right (Nat.le_add_right _ _)]) wtm.spine_chain
    ptr_setPtr_self hinv2').mono ?_
  rintro y t3 ⟨ht3, _, midsFin, chunkFin, allMFin, invFin⟩
  have invDone : SubdivPassInv (h0 := x0.heap) T wtm (wtm.nonSpine ++ wtm.spine).length
      midsFin chunkFin allMFin y := by
    simpa [List.length_append] using invFin
  obtain ⟨T', hT'root, hT'nodes, hMin, hMinAll, hDep, hDeg⟩ :=
    subdividedTree_of_passInv hroot_nl invDone
  have hT'fresh : ∀ u ∈ T'.nodes, u ∈ leaves ∨ x0.heap.length ≤ u := by
    intro u hu
    rw [hT'nodes] at hu
    rcases Finset.mem_union.mp hu with hTu | hMu
    · rcases (wtm.nodes_eq u).mp hTu with hlu | hord
      · exact Or.inl hlu
      · exact Or.inr (hint_ge u hord)
    · have := (invDone.allMids_fresh u (List.mem_toFinset.mp hMu)).1
      exact Or.inr (le_trans hx1_ext.1 this)
  have hsum := sum_children_le wtm
  have hcard := wtm.internal_card_le
  have hfm_app : ((wtm.nonSpine ++ wtm.spine).flatMap T.childrenOf).length =
      (wtm.nonSpine.flatMap T.childrenOf).length + (wtm.spine.flatMap T.childrenOf).length := by
    simp [List.flatMap_append]
  have hlen_app : (wtm.nonSpine ++ wtm.spine).length = wtm.nonSpine.length + wtm.spine.length :=
    List.length_append
  refine ⟨by omega, hTroot ▸ invDone.root_reg, invDone.null_reg,
    T', hT'root.trans hTroot, hT'fresh, hMin, hMinAll, hDep, hDeg,
    fun a ha => (invDone.data_eq a (lt_of_lt_of_le ha hx1_ext.1)).trans (hx1_dat a ha),
    invDone.ext_h0⟩

/-- **Lemma 6 (`lemm:tree`, `main.tex:399-406`)**: on a comparison-only pointer machine, given a
singly-linked list of `m` leaf records along `fLeafNext` starting at `rLeafHead`, the flat
assembled program `(buildSubdividedTreeCode (α := α)).program` halts in `≤ 269 * m + 531 = O(m)`
instructions and constructs a rooted tree `T` with those `m` leaves (rooted at `rRoot`) such that:

1. For every `1`-indexed leaf `i + 1` (`0 ≤ i < m`), its depth is
   `≤ 4 * Nat.inverseAckermann (i + 1) + 16 = O(α(i + 1))`.
2. Every node `u` on the root-to-leaf path of leaf `i + 1` has
   `≤ 8 * Nat.sqrt (i + 1) + 8 = O(√(i + 1))` children.
3. Every node stores `fMinLeaf` pointing to a minimum-key leaf in its subtree (`T.MinLeafInv`).
4. All pre-existing non-leaf records and all leaf data keys are preserved. -/
theorem lemma_tree {x0 : State (cmpModel α) pmLayout} {leaves : List ℕ}
    (hpc : x0.pc = 0)
    (hhead : x0.ptr rLeafHead = leaves.head?)
    (hchain : LinkedList x0.heap fLeafNext leaves.head? leaves)
    (hnodup : leaves.Nodup) :
    ∃ (y : State (cmpModel α) pmLayout) (time : ℕ) (T : PMTreeRep y.heap leaves),
      time ≤ 269 * leaves.length + 531 ∧
      Executes (buildSubdividedTreeCode (α := α)).program x0
        { y with pc := (buildSubdividedTreeCode (α := α)).size } time ∧
      y.ptr rRoot = some T.root ∧
      T.MinLeafInv ∧
      (∀ i (hi : i < leaves.length),
        T.depth leaves[i] ≤ 4 * Nat.inverseAckermann (i + 1) + 16) ∧
      (∀ i (hi : i < leaves.length), ∀ u, T.Anc u leaves[i] →
        (T.childrenOf u).length ≤ 8 * Nat.sqrt (i + 1) + 8) ∧
      (∀ a < x0.heap.length, heapData y.heap a dVal = heapData x0.heap a dVal) ∧
      HeapExtendsOutside {a | a ∈ leaves} x0.heap y.heap := by
  have hwp := wp_buildSubdividedTreeCode hhead hchain hnodup
  obtain ⟨y, hexec, hr, _, T, hroot, _, hmin, _, hdep, hdeg, hdat, hext⟩ :=
    Cslib.Program.WP.exists_execWithin hwp
  obtain ⟨time, htime, hrun⟩ := ExecWithin.executes hexec hpc
  refine ⟨y, time, T, htime, hrun, hroot ▸ hr, hmin, ?_, hdeg, hdat, hext⟩
  intro i hi
  have hd := hdep i hi
  have hinv := upArrowInv_le_inverseAckermann_add (i + 1)
  omega

end SubdivFull

end Papers.arxiv_2604_24134
