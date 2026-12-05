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

public import Papers.arxiv_2604_24134.IndexTreeLevel1
public import CslibFrontier.Computability.PointerMachine.Assemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak Index Tree Construction — Phase 2 Step (Lemma 7)

Defines the Phase 2 pointer-machine programs for Lemma 7 (`lemm:tree_weak`, `main.tex:439-445`)
of arXiv:2604.24134 (`attachLevelChildCode`, `higherLevelNodeCode`, `buildHigherLevelsCode`,
`buildWeakTreeCode`) and proves the inner child-attachment loop (`wp_attachChildrenLoop`) and
single higher-level node construction (`wp_higherLevelNodeCode`). The outer level loop, depth
and degree bounds, and headline `lemma_tree_weak` live in `IndexTreeWeakFinal.lean`.

## Main definitions

* `Papers.arxiv_2604_24134.buildHigherLevelsCode`: Phase 2 pointer-machine program.
* `Papers.arxiv_2604_24134.buildWeakTreeCode`: full `O(m)` pointer-machine program for Lemma 7.
* `Papers.arxiv_2604_24134.ForestData`, `Phase2Inv`, `InnerLevelInv`: Phase 2 forest invariants.

## Main results

* `Papers.arxiv_2604_24134.wp_higherLevelNodeCode`: `WP` specification for one level-`(k+1)`
  node creation step.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine IndexTreePM

/-! ### Phase 2 and full weak-tree pointer-machine programs -/

section Program

variable {α : Type} [LinearOrder α]

/-- Innermost step of Phase 2: pop one level-`(k-1)` node `rRem`, attach it to `rNode`, and
advance `rLeafCur`. -/
@[expose] def attachLevelChildCode : Code (cmpModel α) pmLayout := pm[
  rChild ← rRem;
  rRem ← rChild[fLvlNext];
  rChild[fPar] ← rNode;
  rTmp ← rNode[fChild];
  rChild[fNextSib] ← rTmp;
  rNode[fChild] ← rChild;
  rLeafCur ← rLeafCur[fLeafNext];
  rScan ← rRem;
  if rLeafCur = rTarget then [ rScan ← null ] ]

/-- Create one level-`k` (`k ≥ 2`) internal node `(j, k)` and attach its children on level
`k - 1` until `rLeafCur` reaches `rTarget = rem[fFirstLeaf]` or `rRem` empties. -/
@[expose] def higherLevelNodeCode : Code (cmpModel α) pmLayout := pm[
  rNode ← new;
  rTarget ← rRem[fFirstLeaf];
  rNode[fFirstLeaf] ← rTarget;
  if rCurLvlHead = rNull then [
    rCurLvlHead ← rNode;
    rLvlTail ← rNode ]
  else [
    rLvlTail[fLvlNext] ← rNode;
    rLvlTail ← rNode;
    ⟪appendNonSpineCode (α := α)⟫ ];
  rScan ← rRem;
  if rLeafCur = rTarget then [ rScan ← null ];
  while rScan ≠ rNull do [ ⟪attachLevelChildCode (α := α)⟫ ] ]

/-- Phase 2: build levels `k = 2, 3, …, K` and connect the red spine `(2, k) → (2, k - 1)`. -/
@[expose] def buildHigherLevelsCode : Code (cmpModel α) pmLayout := pm[
  rPrevHead ← rRoot;
  rRem ← rPrevHead[fLvlNext];
  while rRem ≠ rNull do [
    rLeafCur ← rLeaf3;
    rCurLvlHead ← null;
    rLvlTail ← null;
    while rRem ≠ rNull do [ ⟪higherLevelNodeCode (α := α)⟫ ];
    rCurLvlHead[fPar] ← rPrevHead;
    rTmp ← rPrevHead[fChild];
    rCurLvlHead[fNextSib] ← rTmp;
    rPrevHead[fChild] ← rCurLvlHead;
    rCurLvlHead[fSpinePrev] ← rSpineTail;
    rSpineTail ← rCurLvlHead;
    rPrevHead ← rCurLvlHead;
    rRem ← rPrevHead[fLvlNext] ] ]

/-- Full pointer-machine program for Lemma 7 (`lemm:tree_weak`): builds the weak index tree
from `rLeafHead` in `O(m)` instructions. -/
@[expose] def buildWeakTreeCode : Code (cmpModel α) pmLayout :=
  .seq buildLevel1Code buildHigherLevelsCode

end Program

/-! ### Phase 2 arithmetic and structural invariants -/

section Phase2Proof

variable {α : Type} [LinearOrder α]

private theorem add_24_le_three_pow {n : ℕ} (hn : 3 ≤ n) : n + 24 ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [Nat.pow_succ]; omega

/-- Every level-`k` (`k ≥ 2`) step spans at least `24` level-`(k-1)` nodes:
`upArrow 3 k (j + 1) + 24 ≤ upArrow 3 k (j + 2)`. -/
theorem upArrow_step_ge_24 {k j : ℕ} (hk : 2 ≤ k) :
    upArrow 3 k (j + 1) + 24 ≤ upArrow 3 k (j + 2) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hnest : upArrow 3 k (j + 2) = upArrow 3 (k - 1) (upArrow 3 k (j + 1)) := by
    have := upArrow_three_nesting (k := k - 1) (j := j + 1) hk1 (by omega)
    rwa [show k - 1 + 1 = k by omega] at this
  rw [hnest]
  have hx3 : 3 ≤ upArrow 3 k (j + 1) := by
    have := add_two_le_upArrow_three (k := k) (b := j + 1) (by omega) (by omega)
    omega
  have hpow_le : 3 ^ (upArrow 3 k (j + 1)) ≤ upArrow 3 (k - 1) (upArrow 3 k (j + 1)) := by
    simpa [upArrow_one] using upArrow_three_mono_left (k₁ := 1) (k₂ := k - 1)
      (b := upArrow 3 k (j + 1)) le_rfl hk1 (by omega)
  have h24 := add_24_le_three_pow hx3
  omega

/-- Abstract forest metadata carried across Phase 2 levels. -/
structure ForestData where
  /-- Parent pointer of each allocated tree node (`none` for roots). -/
  parentOf : ℕ → Option ℕ
  /-- Child list of each allocated tree node. -/
  childrenOf : ℕ → List ℕ
  /-- Construction level `k` of each allocated tree node. -/
  lvlOf : ℕ → ℕ
  /-- Minimum 1-based leaf index in the subtree rooted at each node. -/
  minIdx : ℕ → ℕ

/-- Partial forest state after completing levels `1 .. k` (`k ≥ 1`). -/
structure Phase2Inv (h0 : List (Record (cmpModel α) pmLayout)) (leaves : List ℕ)
    (k : ℕ) (curLvl nonSpine spine : List ℕ) (F : ForestData)
    (x : State (cmpModel α) pmLayout) : Prop where
  k_pos : 1 ≤ k
  null_reg : x.ptr rNull = none
  root_reg : x.ptr rRoot = some h0.length
  leaf3_reg : x.ptr rLeaf3 = leaves[2]?
  prevHead_reg : x.ptr rPrevHead = spine.head?
  spineTail_reg : x.ptr rSpineTail = spine.head?
  rem_reg : x.ptr rRem = curLvl.tail.head?
  curLvl_ne : curLvl ≠ []
  spine_len : spine.length = k
  curLvl_head : curLvl.head? = spine.head?
  spine_last : spine.getLast? = some h0.length
  internal_nodup : (nonSpine ++ spine).Nodup
  internal_bounds : ∀ u ∈ nonSpine ++ spine, h0.length ≤ u ∧ u < x.heap.length
  curLvl_tail_sub : ∀ u ∈ curLvl.tail, u ∈ nonSpine
  curLvl_nodup : curLvl.Nodup
  curLvl_chain : LinkedList x.heap fLvlNext curLvl.head? curLvl
  nonSpine_tail : TailList x.heap fAux (x.ptr rNonSpineHead) (x.ptr rNonSpineTail) nonSpine
  spine_chain : LinkedList x.heap fSpinePrev spine.head? spine
  leafChain : LinkedList x.heap fLeafNext leaves.head? leaves
  leaves_lt : ∀ a ∈ leaves, a < h0.length
  leaves_nodup : leaves.Nodup
  leaves_minLeaf : ∀ a ∈ leaves, heapPtr x.heap a fMinLeaf = some a
  leaves_child_none : ∀ a ∈ leaves, heapPtr x.heap a fChild = none
  root_parent : F.parentOf h0.length = none
  curTail_parent : ∀ u ∈ curLvl.tail, F.parentOf u = none
  leaves_no_children : ∀ a ∈ leaves, F.childrenOf a = []
  leaves_lvl : ∀ a ∈ leaves, F.lvlOf a = 0
  leaves_minIdx : ∀ i (hi : i < leaves.length), F.minIdx leaves[i] = i + 1
  leaves_parent : ∀ a ∈ leaves, ∃ p ∈ nonSpine ++ spine,
    F.parentOf a = some p ∧ a ∈ F.childrenOf p ∧ F.lvlOf p = 1
  heap_par : ∀ u, (u ∈ leaves ∨ u ∈ nonSpine ++ spine) → heapPtr x.heap u fPar = F.parentOf u
  heap_children : ∀ p ∈ nonSpine ++ spine,
    LinkedList x.heap fNextSib (heapPtr x.heap p fChild) (F.childrenOf p)
  children_nodup : ∀ p ∈ nonSpine ++ spine, (F.childrenOf p).Nodup
  child_parent : ∀ p ∈ nonSpine ++ spine, ∀ c ∈ F.childrenOf p,
    (c ∈ leaves ∨ c ∈ nonSpine ++ spine) ∧ F.parentOf c = some p ∧ F.minIdx p ≤ F.minIdx c
  nonSpine_parent : ∀ u ∈ nonSpine, u ∉ curLvl.tail →
    ∃ p ∈ nonSpine ++ spine,
      F.parentOf u = some p ∧ u ∈ F.childrenOf p ∧ F.lvlOf p = F.lvlOf u + 1
  nonSpine_lvl_le : ∀ u ∈ nonSpine, 1 ≤ F.lvlOf u ∧ F.lvlOf u ≤ k
  nonSpine_deg : ∀ u ∈ nonSpine, (F.childrenOf u).length ≤ 2 * F.minIdx u
  spine_lvl : ∀ t (ht : t < spine.length), F.lvlOf spine[t] = k - t
  spine_parent : ∀ t (ht : t + 1 < spine.length),
    F.parentOf spine[t] = some spine[t + 1] ∧ spine[t] ∈ F.childrenOf spine[t + 1]
  spine_root_deg : (F.childrenOf h0.length).length ≤ if k = 1 then 26 else 27
  spine_root_minIdx : F.minIdx h0.length = 1
  spine_high_props : ∀ t (ht : t < spine.length), spine[t] ≠ h0.length →
    F.minIdx spine[t] = upArrow 3 (k - t) 2 ∧
      (F.childrenOf spine[t]).length ≤
        if t = 0 then upArrow 3 (k - t) 2 - 3 else upArrow 3 (k - t) 2 - 2
  curTail_props : ∀ idx (hidx : idx < curLvl.length), 1 ≤ idx →
    F.lvlOf curLvl[idx] = k ∧
      F.minIdx curLvl[idx] = upArrow 3 k (idx + 2) ∧
      heapPtr x.heap curLvl[idx] fFirstLeaf = leaves[upArrow 3 k (idx + 2) - 1]? ∧
      upArrow 3 k (idx + 2) ≤ leaves.length
  topo_order : ∀ i (hi : i < (nonSpine ++ spine).length),
    ∀ c ∈ F.childrenOf (nonSpine ++ spine)[i],
      c ∈ leaves ∨ ∃ j, ∃ hj : j < i, (nonSpine ++ spine)[j]'(lt_trans hj hi) = c
  card_budget : (nonSpine ++ spine).length + 3 * (curLvl.length - 1) ≤ leaves.length + 1
  data_eq : ∀ a < h0.length, heapData x.heap a dVal = heapData h0 a dVal
  ext : HeapExtendsOutside {a | a ∈ leaves} h0 x.heap

/-- Inner loop of `higherLevelNodeCode`: attaches level-`(k-1)` nodes `rem` to `node` while
advancing `rLeafCur` from `c0` toward `targetIdx` (1-indexed `targetIdx + 1`), stopping when
`rem` empties or `c` reaches `targetIdx`. -/
private theorem wp_attachChildrenLoop {leaves : List ℕ} {node targetIdx : ℕ}
    (htarget : targetIdx < leaves.length) (hnd_leaves : leaves.Nodup) :
    ∀ (rem : List ℕ) (c0 : ℕ) (acc : List ℕ) (x0 : State (cmpModel α) pmLayout),
      c0 < targetIdx →
      x0.ptr rNull = none →
      x0.ptr rNode = some node →
      x0.ptr rTarget = some leaves[targetIdx] →
      x0.ptr rLeafCur = leaves[c0]? →
      x0.ptr rRem = rem.head? →
      x0.ptr rScan = rem.head? →
      node < x0.heap.length →
      (∀ a ∈ leaves, a < x0.heap.length) →
      (∀ v ∈ rem, v ∉ leaves ∧ v ≠ node) →
      rem.Nodup →
      (∀ v ∈ rem, v ∉ acc) →
      LinkedList x0.heap fLeafNext leaves.head? leaves →
      LinkedList x0.heap fLvlNext rem.head? rem →
      LinkedList x0.heap fNextSib (heapPtr x0.heap node fChild) acc →
      WP (.loopUntil (.ptrEq rScan rNull) (attachLevelChildCode (α := α))) x0 fun y t =>
        let taken := rem.take (targetIdx - c0)
        let rest := rem.drop (targetIdx - c0)
        t ≤ 14 * taken.length + 2 ∧
        y.heap.length = x0.heap.length ∧
        y.ptr rRem = rest.head? ∧
        y.ptr rLeafCur = leaves[c0 + taken.length]? ∧
        (∀ r, r ≠ rChild → r ≠ rRem → r ≠ rTmp → r ≠ rLeafCur → r ≠ rScan →
          y.ptr r = x0.ptr r) ∧
        LinkedList y.heap fNextSib (heapPtr y.heap node fChild) (taken.reverse ++ acc) ∧
        (∀ v ∈ taken, heapPtr y.heap v fPar = some node) ∧
        (∀ b < x0.heap.length, b ≠ node → b ∉ taken → y.heap[b]? = x0.heap[b]?) ∧
        (∀ b f, f ≠ fPar → f ≠ fChild → f ≠ fNextSib →
          heapPtr y.heap b f = heapPtr x0.heap b f) ∧
        (∀ b, b ≠ node → heapPtr y.heap b fChild = heapPtr x0.heap b fChild) ∧
        (∀ f, f ≠ fChild → heapPtr y.heap node f = heapPtr x0.heap node f) ∧
        (∀ b < x0.heap.length, heapData y.heap b dVal = heapData x0.heap b dVal) := by
  intro rem
  induction rem with
  | nil =>
    intro c0 acc x0 _ hnull _ _ hlc hrem hsc _ _ _ _ _ _ _ hch
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hsc, hnull]) ?_
    refine ⟨by simp, rfl, by simpa using hrem, by simpa using hlc, fun _ _ _ _ _ _ => rfl,
      by simpa using hch, by simp, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩
  | cons v vs ih =>
    intro c0 acc x0 hc_lt hnull hnode htarg hlc hrem hsc hnode_lt hleaves_lt hdisj hnd_rem
      hnot_acc hleafChain hremChain hch
    obtain ⟨_, hv_lt, hvs_chain⟩ := hremChain.uncons
    have hv_next : heapPtr x0.heap v fLvlNext = vs.head? := hvs_chain.head?_eq
    have hc_lt_l : c0 < leaves.length := lt_trans hc_lt htarget
    have hlc_some : x0.ptr rLeafCur = some leaves[c0] := by
      rw [hlc, List.getElem?_eq_getElem hc_lt_l]
    have hleaf_lt : leaves[c0] < x0.heap.length := hleaves_lt _ (List.getElem_mem hc_lt_l)
    have hleaf_next : heapPtr x0.heap leaves[c0] fLeafNext = leaves[c0 + 1]? :=
      hleafChain.getElem?_next c0 hc_lt_l
    have hv_ne_node : v ≠ node := (hdisj v (List.mem_cons_self ..)).2
    have hv_not_vs : v ∉ vs := (List.nodup_cons.mp hnd_rem).1
    have hvs_nd : vs.Nodup := (List.nodup_cons.mp hnd_rem).2
    have hv_not_acc : v ∉ acc := hnot_acc v (List.mem_cons_self ..)
    refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hsc, hnull]) ?_
    unfold attachLevelChildCode
    refine WP_seq_movePtr_val (v := some v) hrem ?_
    refine WP_seq_loadPtr_val (v := vs.head?) ptr_setPtr_self
      (by simp [State.heap_setPtr, hv_lt]) (by simp [State.heap_setPtr, hv_next]) ?_
    refine WP_seq_storePtr_val (v := some node)
      ((ptr_setPtr_ne (by decide : rChild ≠ rRem)).trans ptr_setPtr_self)
      ((ptr_setPtr_ne (by decide : rNode ≠ rRem)).trans
        ((ptr_setPtr_ne (by decide : rNode ≠ rChild)).trans hnode)) ?_
    refine WP_seq_loadPtr_val (v := heapPtr x0.heap node fChild)
      (by dsimp only
          exact (ptr_setPtr_ne (by decide : rNode ≠ rRem)).trans
            ((ptr_setPtr_ne (by decide : rNode ≠ rChild)).trans hnode))
      (by simp [State.heap_setPtr, hnode_lt])
      (by simp only [State.heap_setPtr]
          exact heapPtr_setHeapPtr_ne_addr _ hv_ne_node.symm _ _ _) ?_
    refine WP_seq_storePtr_val (v := heapPtr x0.heap node fChild)
      (by rw [ptr_setPtr_ne (by decide : rChild ≠ rTmp)]; dsimp only
          exact (ptr_setPtr_ne (by decide : rChild ≠ rRem)).trans ptr_setPtr_self)
      ptr_setPtr_self ?_
    refine WP_seq_storePtr_val (v := some v)
      (by dsimp only; rw [ptr_setPtr_ne (by decide : rNode ≠ rTmp)]; dsimp only
          exact (ptr_setPtr_ne (by decide : rNode ≠ rRem)).trans
            ((ptr_setPtr_ne (by decide : rNode ≠ rChild)).trans hnode))
      (by dsimp only; rw [ptr_setPtr_ne (by decide : rChild ≠ rTmp)]; dsimp only
          exact (ptr_setPtr_ne (by decide : rChild ≠ rRem)).trans ptr_setPtr_self) ?_
    set h1 := setHeapPtr x0.heap v fPar (some node)
    set h2 := setHeapPtr h1 v fNextSib (heapPtr x0.heap node fChild)
    set h3 := setHeapPtr h2 node fChild (some v)
    have hlen3 : h3.length = x0.heap.length := by simp [h3, h2, h1]
    have h3_ptr_other (b : ℕ) (f : Fin pmLayout.ptrFields) (h1f : f ≠ fPar) (h2f : f ≠ fChild)
        (h3f : f ≠ fNextSib) : heapPtr h3 b f = heapPtr x0.heap b f := by
      simp only [h3, h2, h1]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ h2f, heapPtr_setHeapPtr_ne_field _ _ _ h3f,
        heapPtr_setHeapPtr_ne_field _ _ _ h1f]
    have h3_node_child : heapPtr h3 node fChild = some v :=
      heapPtr_setHeapPtr_self h2 (by simp [h2, h1, hnode_lt]) _ _
    have h3_v_nextSib : heapPtr h3 v fNextSib = heapPtr x0.heap node fChild := by
      rw [heapPtr_setHeapPtr_ne_field h2 node v (by decide)]
      exact heapPtr_setHeapPtr_self h1 (by simp [h1, hv_lt]) _ _
    have h3_v_par : heapPtr h3 v fPar = some node := by
      rw [heapPtr_setHeapPtr_ne_field h2 node v (by decide),
        heapPtr_setHeapPtr_ne_field h1 v v (by decide)]
      exact heapPtr_setHeapPtr_self x0.heap hv_lt _ _
    have h3_child_ne (b : ℕ) (hbn : b ≠ node) : heapPtr h3 b fChild = heapPtr x0.heap b fChild := by
      simp only [h3, h2, h1]
      rw [heapPtr_setHeapPtr_ne_addr _ hbn, heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
        heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    have h3_node_other (f : Fin pmLayout.ptrFields) (hf : f ≠ fChild) :
        heapPtr h3 node f = heapPtr x0.heap node f := by
      simp only [h3, h2, h1]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ hf, heapPtr_setHeapPtr_ne_addr _ hv_ne_node.symm,
        heapPtr_setHeapPtr_ne_addr _ hv_ne_node.symm]
    have h3_get_ne (b : ℕ) (hbn : b ≠ node) (hbv : b ≠ v) : h3[b]? = x0.heap[b]? := by
      rw [getElem?_setHeapPtr_ne _ hbn.symm, getElem?_setHeapPtr_ne _ hbv.symm,
        getElem?_setHeapPtr_ne _ hbv.symm]
    refine WP_seq_loadPtr_val (v := leaves[c0 + 1]?)
      (by dsimp only; rw [ptr_setPtr_ne (by decide : rLeafCur ≠ rTmp)]; dsimp only
          exact (ptr_setPtr_ne (by decide : rLeafCur ≠ rRem)).trans
            ((ptr_setPtr_ne (by decide : rLeafCur ≠ rChild)).trans hlc_some))
      (by simp only [State.heap_setPtr, length_setHeapPtr]; exact hleaf_lt)
      (by simp only [State.heap_setPtr]
          exact (h3_ptr_other _ fLeafNext (by decide) (by decide) (by decide)).trans hleaf_next) ?_
    refine WP_seq_movePtr_val (v := vs.head?)
      (by rw [ptr_setPtr_ne (by decide : rRem ≠ rLeafCur)]; dsimp only
          rw [ptr_setPtr_ne (by decide : rRem ≠ rTmp)]; dsimp only
          exact ptr_setPtr_self) ?_
    by_cases hhit : c0 + 1 = targetIdx
    · have htake_eq : (v :: vs).take (targetIdx - c0) = [v] := by
        rw [show targetIdx - c0 = 1 by omega]; rfl
      have hdrop_eq : (v :: vs).drop (targetIdx - c0) = vs := by
        rw [show targetIdx - c0 = 1 by omega]; rfl
      have hlc_hit : leaves[c0 + 1]? = some leaves[targetIdx] := by
        rw [hhit, List.getElem?_eq_getElem htarget]
      refine Cslib.Program.WP.branch_pos (by
        simp only [Test.holds_ptrEq, ptr_setPtr_ne (by decide : rLeafCur ≠ rScan), ptr_setPtr_self,
          ptr_setPtr_ne (by decide : rTarget ≠ rScan), ptr_setPtr_ne (by decide : rTarget ≠
            rLeafCur),
          ptr_setPtr_ne (by decide : rTarget ≠ rTmp), ptr_setPtr_ne (by decide : rTarget ≠ rRem),
          ptr_setPtr_ne (by decide : rTarget ≠ rChild), htarg, hlc_hit]) ?_
      refine WP_null ?_
      refine Cslib.Program.WP.loopUntil_exit (by
        simp only [Test.holds_ptrEq, ptr_setPtr_self, ptr_setPtr_ne (by decide : rNull ≠ rScan),
          ptr_setPtr_ne (by decide : rNull ≠ rLeafCur), ptr_setPtr_ne (by decide : rNull ≠ rTmp),
          ptr_setPtr_ne (by decide : rNull ≠ rRem), ptr_setPtr_ne (by decide : rNull ≠ rChild),
          hnull]) ?_
      simp only [State.heap_setPtr, htake_eq, hdrop_eq, List.length_singleton,
        List.reverse_singleton, List.singleton_append]
      refine ⟨by omega, hlen3,
        by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
           dsimp only; rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self,
        by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_self],
        fun r h1r h2r h3r h4r h5r => by
          rw [ptr_setPtr_ne h5r, ptr_setPtr_ne h5r, ptr_setPtr_ne h4r]; dsimp only
          rw [ptr_setPtr_ne h3r]; dsimp only; rw [ptr_setPtr_ne h2r, ptr_setPtr_ne h1r],
        by rw [h3_node_child]; refine LinkedList.cons (hlen3 ▸ hv_lt) ?_
           rw [h3_v_nextSib]
           exact hch.transport_field (by rw [hlen3]) (fun b hb => by
             have hbv : b ≠ v := fun heq => hv_not_acc (heq ▸ hb)
             rw [heapPtr_setHeapPtr_ne_field h2 node b (by decide),
               heapPtr_setHeapPtr_ne_addr h1 hbv,
               heapPtr_setHeapPtr_ne_field x0.heap v b (by decide)]),
        fun b hb => by rw [List.mem_singleton.mp hb]; exact h3_v_par,
        fun b _ hbn hbv => h3_get_ne b hbn (fun heq => hbv (by simp [heq])),
        h3_ptr_other, h3_child_ne, h3_node_other,
        fun b _ => by simp only [heapData_setHeapPtr]⟩
    · have hne_lt : c0 + 1 < targetIdx := by omega
      have hne_leaves : leaves[c0 + 1]? ≠ some leaves[targetIdx] := by
        rw [List.getElem?_eq_getElem (lt_trans hne_lt htarget), ne_eq, Option.some.injEq]
        intro heq
        have := (List.Nodup.getElem_inj_iff hnd_leaves).mp heq
        omega
      refine Cslib.Program.WP.branch_neg (by
        simp only [Test.holds_ptrEq, ptr_setPtr_ne (by decide : rLeafCur ≠ rScan), ptr_setPtr_self,
          ptr_setPtr_ne (by decide : rTarget ≠ rScan), ptr_setPtr_ne (by decide : rTarget ≠
            rLeafCur),
          ptr_setPtr_ne (by decide : rTarget ≠ rTmp), ptr_setPtr_ne (by decide : rTarget ≠ rRem),
          ptr_setPtr_ne (by decide : rTarget ≠ rChild), htarg]
        exact hne_leaves) ?_
      refine Cslib.Program.WP.skip ?_
      have hch3 : LinkedList h3 fNextSib (heapPtr h3 node fChild) (v :: acc) := by
        rw [h3_node_child]
        refine LinkedList.cons (hlen3 ▸ hv_lt) ?_
        rw [h3_v_nextSib]
        exact hch.transport_field (by rw [hlen3]) (fun b hb => by
          have hbv : b ≠ v := fun heq => hv_not_acc (heq ▸ hb)
          rw [heapPtr_setHeapPtr_ne_field h2 node b (by decide),
            heapPtr_setHeapPtr_ne_addr h1 hbv, heapPtr_setHeapPtr_ne_field x0.heap v b (by decide)])
      refine (ih (c0 + 1) (v :: acc) _ hne_lt
        (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
            rw [ptr_setPtr_ne (by decide)]; dsimp only
            rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hnull)
        (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
            rw [ptr_setPtr_ne (by decide)]; dsimp only
            rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact hnode)
        (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
            rw [ptr_setPtr_ne (by decide)]; dsimp only
            rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; exact htarg)
        (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_self])
        (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
            rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self)
        ptr_setPtr_self
        (by simp only [State.heap_setPtr, length_setHeapPtr]; exact hnode_lt)
        (fun a ha => by simp only [State.heap_setPtr, length_setHeapPtr]; exact hleaves_lt a ha)
        (fun w hw => hdisj w (List.mem_cons_of_mem v hw))
        hvs_nd
        (fun w hw hmem => by
          rcases List.mem_cons.mp hmem with rfl | hw'
          · exact hv_not_vs hw
          · exact hnot_acc w (List.mem_cons_of_mem v hw) hw')
        (by simp only [State.heap_setPtr]
            exact hleafChain.transport_field (by rw [hlen3]) (fun b _ =>
              h3_ptr_other b fLeafNext (by decide) (by decide) (by decide)))
        (by simp only [State.heap_setPtr]
            rw [← hv_next]
            exact hvs_chain.transport_field (by rw [hlen3]) (fun b _ =>
              h3_ptr_other b fLvlNext (by decide) (by decide) (by decide)))
        (by simp only [State.heap_setPtr]; exact hch3)).mono ?_
      rintro y t2 ⟨ht2, hylen, hyrem, hylc, hyreg, hych, hypar, hyheap, hyoth, hychne, hynode,
        hydat⟩
      simp only [State.heap_setPtr] at hylen hyheap hyoth hychne hynode hydat
      have htake_cons : (v :: vs).take (targetIdx - c0) = v :: vs.take (targetIdx - (c0 + 1)) := by
        rw [show targetIdx - c0 = (targetIdx - (c0 + 1)) + 1 by omega]; rfl
      have hdrop_cons : (v :: vs).drop (targetIdx - c0) = vs.drop (targetIdx - (c0 + 1)) := by
        rw [show targetIdx - c0 = (targetIdx - (c0 + 1)) + 1 by omega]; rfl
      simp only [htake_cons, hdrop_cons, List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      refine ⟨by omega, hylen.trans hlen3, hyrem,
        by rw [hylc, show c0 + 1 + (vs.take (targetIdx - (c0 + 1))).length =
              c0 + ((vs.take (targetIdx - (c0 + 1))).length + 1) by omega],
        fun r h1r h2r h3r h4r h5r => by
          rw [hyreg r h1r h2r h3r h4r h5r, ptr_setPtr_ne h5r, ptr_setPtr_ne h4r]; dsimp only
          rw [ptr_setPtr_ne h3r]; dsimp only; rw [ptr_setPtr_ne h2r, ptr_setPtr_ne h1r],
        hych,
        fun w hw => by
          rcases List.mem_cons.mp hw with h | hw'
          · rw [h]
            have hv_not_take : v ∉ vs.take (targetIdx - (c0 + 1)) := fun hm =>
              hv_not_vs (List.mem_of_mem_take hm)
            have hstep : y.heap[v]? = h3[v]? :=
              hyheap v (hlen3 ▸ hv_lt) hv_ne_node hv_not_take
            rw [heapPtr_congr hstep]; exact h3_v_par
          · exact hypar w hw',
        fun b hb hbn hbt => by
          have hbv : b ≠ v := fun heq => hbt (by simp [heq])
          have hbnt : b ∉ vs.take (targetIdx - (c0 + 1)) :=
            fun hm => hbt (List.mem_cons_of_mem v hm)
          exact (hyheap b (hlen3 ▸ hb) hbn hbnt).trans (h3_get_ne b hbn hbv),
        fun b f h1f h2f h3f => (hyoth b f h1f h2f h3f).trans (h3_ptr_other b f h1f h2f h3f),
        fun b hbn => (hychne b hbn).trans (h3_child_ne b hbn),
        fun f hf => (hynode f hf).trans (h3_node_other f hf),
        fun b hb => by rw [hydat b (hlen3 ▸ hb)]; simp only [heapData_setHeapPtr]⟩

/-- Invariant while scanning level `k` (`k ≥ 1`) to build level `k + 1` nodes `newLvl`
(`j = newLvl.length`). `pos` is the index in `prevLvl` of the remaining suffix `rem`. -/
structure InnerLevelInv (h0 : List (Record (cmpModel α) pmLayout)) (leaves : List ℕ)
    (k : ℕ) (prevLvl oldNS spine newLvl : List ℕ) (F : ForestData)
    (x : State (cmpModel α) pmLayout) : Prop where
  k_pos : 1 ≤ k
  prev_len_ge : 2 ≤ prevLvl.length
  pos_eq : upArrow 3 (k + 1) (newLvl.length + 1) - 2 ≤ prevLvl.length ∨
    prevLvl.length ≤ upArrow 3 (k + 1) (newLvl.length + 1) - 2
  null_reg : x.ptr rNull = none
  root_reg : x.ptr rRoot = some h0.length
  leaf3_reg : x.ptr rLeaf3 = leaves[2]?
  prevHead_reg : x.ptr rPrevHead = spine.head?
  spineTail_reg : x.ptr rSpineTail = spine.head?
  rem_reg : x.ptr rRem = (prevLvl.drop (upArrow 3 (k + 1) (newLvl.length + 1) - 2)).head?
  leafCur_reg : (prevLvl.drop (upArrow 3 (k + 1) (newLvl.length + 1) - 2)) ≠ [] →
    x.ptr rLeafCur = leaves[upArrow 3 (k + 1) (newLvl.length + 1) - 1]?
  newLvl_tail : TailList x.heap fLvlNext (x.ptr rCurLvlHead) (x.ptr rLvlTail) newLvl
  nonSpine_tail : TailList x.heap fAux (x.ptr rNonSpineHead) (x.ptr rNonSpineTail)
    (oldNS ++ newLvl.tail)
  spine_chain : LinkedList x.heap fSpinePrev spine.head? spine
  leafChain : LinkedList x.heap fLeafNext leaves.head? leaves
  rem_chain : LinkedList x.heap fLvlNext (x.ptr rRem)
    (prevLvl.drop (upArrow 3 (k + 1) (newLvl.length + 1) - 2))
  prev_head : prevLvl.head? = spine.head?
  spine_len : spine.length = k
  spine_last : spine.getLast? = some h0.length
  all_nodup : (oldNS ++ newLvl.tail ++ (newLvl.head?.toList ++ spine)).Nodup
  all_bounds : ∀ u ∈ oldNS ++ newLvl ++ spine, h0.length ≤ u ∧ u < x.heap.length
  prev_tail_sub : ∀ u ∈ prevLvl.tail, u ∈ oldNS
  prev_nodup : prevLvl.Nodup
  leaves_lt : ∀ a ∈ leaves, a < h0.length
  leaves_nodup : leaves.Nodup
  leaves_minLeaf : ∀ a ∈ leaves, heapPtr x.heap a fMinLeaf = some a
  leaves_child_none : ∀ a ∈ leaves, heapPtr x.heap a fChild = none
  root_parent : F.parentOf h0.length = none
  rem_parent_none : ∀ u ∈ prevLvl.drop (upArrow 3 (k + 1) (newLvl.length + 1) - 2),
    F.parentOf u = none
  newLvl_parent_none : ∀ u ∈ newLvl, F.parentOf u = none
  leaves_no_children : ∀ a ∈ leaves, F.childrenOf a = []
  leaves_lvl : ∀ a ∈ leaves, F.lvlOf a = 0
  leaves_minIdx : ∀ i (hi : i < leaves.length), F.minIdx leaves[i] = i + 1
  leaves_parent : ∀ a ∈ leaves, ∃ p ∈ oldNS ++ spine,
    F.parentOf a = some p ∧ a ∈ F.childrenOf p ∧ F.lvlOf p = 1
  heap_par : ∀ u, (u ∈ leaves ∨ u ∈ oldNS ++ newLvl ++ spine) → heapPtr x.heap u fPar = F.parentOf u
  heap_children : ∀ p ∈ oldNS ++ newLvl ++ spine,
    LinkedList x.heap fNextSib (heapPtr x.heap p fChild) (F.childrenOf p)
  children_nodup : ∀ p ∈ oldNS ++ newLvl ++ spine, (F.childrenOf p).Nodup
  child_parent : ∀ p ∈ oldNS ++ newLvl ++ spine, ∀ c ∈ F.childrenOf p,
    (c ∈ leaves ∨ c ∈ oldNS ++ newLvl ++ spine) ∧ F.parentOf c = some p ∧ F.minIdx p ≤ F.minIdx c
  oldNS_parent : ∀ u ∈ oldNS, u ∉ prevLvl.drop (upArrow 3 (k + 1) (newLvl.length + 1) - 2) →
    ∃ p ∈ oldNS ++ newLvl ++ spine,
      F.parentOf u = some p ∧ u ∈ F.childrenOf p ∧ F.lvlOf p = F.lvlOf u + 1
  oldNS_lvl_le : ∀ u ∈ oldNS, 1 ≤ F.lvlOf u ∧ F.lvlOf u ≤ k
  oldNS_deg : ∀ u ∈ oldNS, (F.childrenOf u).length ≤ 2 * F.minIdx u
  spine_lvl : ∀ t (ht : t < spine.length), F.lvlOf spine[t] = k - t
  spine_parent : ∀ t (ht : t + 1 < spine.length),
    F.parentOf spine[t] = some spine[t + 1] ∧ spine[t] ∈ F.childrenOf spine[t + 1]
  spine_root_deg : (F.childrenOf h0.length).length ≤ if k = 1 then 26 else 27
  spine_root_minIdx : F.minIdx h0.length = 1
  spine_high_props : ∀ t (ht : t < spine.length), spine[t] ≠ h0.length →
    F.minIdx spine[t] = upArrow 3 (k - t) 2 ∧
      (F.childrenOf spine[t]).length ≤
        if t = 0 then upArrow 3 (k - t) 2 - 3 else upArrow 3 (k - t) 2 - 2
  prev_props : ∀ idx (hidx : idx < prevLvl.length), 1 ≤ idx →
    F.lvlOf prevLvl[idx] = k ∧
      F.minIdx prevLvl[idx] = upArrow 3 k (idx + 2) ∧
      heapPtr x.heap prevLvl[idx] fFirstLeaf = leaves[upArrow 3 k (idx + 2) - 1]? ∧
      upArrow 3 k (idx + 2) ≤ leaves.length
  newLvl_props : ∀ idx (hidx : idx < newLvl.length),
    F.lvlOf newLvl[idx] = k + 1 ∧
      F.minIdx newLvl[idx] = upArrow 3 (k + 1) (idx + 2) ∧
      heapPtr x.heap newLvl[idx] fFirstLeaf = leaves[upArrow 3 (k + 1) (idx + 2) - 1]? ∧
      upArrow 3 (k + 1) (idx + 2) ≤ leaves.length ∧
      (F.childrenOf newLvl[idx]).length ≤
        (if idx = 0 then upArrow 3 (k + 1) 2 - 3
         else upArrow 3 (k + 1) (idx + 2) - upArrow 3 (k + 1) (idx + 1)) ∧
      (∀ c ∈ F.childrenOf newLvl[idx], c ∈ oldNS)
  newHead_spinePrev : ∀ u, newLvl.head? = some u → heapPtr x.heap u fSpinePrev = none
  topo_old : ∀ i (hi : i < (oldNS ++ spine).length),
    ∀ c ∈ F.childrenOf (oldNS ++ spine)[i],
      c ∈ leaves ∨ ∃ j, ∃ hj : j < i, (oldNS ++ spine)[j]'(lt_trans hj hi) = c
  data_eq : ∀ a < h0.length, heapData x.heap a dVal = heapData h0 a dVal
  ext : HeapExtendsOutside {a | a ∈ leaves} h0 x.heap

lemma getElem_mem_tail {l : List ℕ} {i : ℕ} (hi : i < l.length) (h1 : 1 ≤ i) :
    l[i] ∈ l.tail := by
  cases l with
  | nil => simp at hi
  | cons _ tl =>
    cases i with
    | zero => omega
    | succ k =>
      exact List.getElem_mem (show k < tl.length by simp only [List.length_cons] at hi; omega)

/-- One iteration of `higherLevelNodeCode`: creates level-`(k+1)` node `(j + 2, k + 1)` and
attaches `taken` nodes from `rem`. -/
theorem wp_higherLevelNodeCode {h0 : List (Record (cmpModel α) pmLayout)}
    {leaves prevLvl oldNS spine newLvl : List ℕ} {k : ℕ} {F : ForestData}
    {x0 : State (cmpModel α) pmLayout}
    (inv : InnerLevelInv h0 leaves k prevLvl oldNS spine newLvl F x0)
    (hrem_ne : prevLvl.drop (upArrow 3 (k + 1) (newLvl.length + 1) - 2) ≠ []) :
    WP (higherLevelNodeCode (α := α)) x0 fun y t =>
      let pos := upArrow 3 (k + 1) (newLvl.length + 1) - 2
      let span := upArrow 3 (k + 1) (newLvl.length + 2) - upArrow 3 (k + 1) (newLvl.length + 1)
      let taken := (prevLvl.drop pos).take span
      t ≤ 14 * taken.length + 20 ∧
        ∃ F', InnerLevelInv h0 leaves k prevLvl oldNS spine (newLvl ++ [x0.heap.length]) F' y := by
  set j := newLvl.length
  set a_j := upArrow 3 (k + 1) (j + 1)
  set a_next := upArrow 3 (k + 1) (j + 2)
  set pos := a_j - 2
  set rem := prevLvl.drop pos
  have hk1 := inv.k_pos
  have ha_j_ge3 : 3 ≤ a_j := by
    have := add_two_le_upArrow_three (k := k + 1) (b := j + 1) (by omega) (by omega)
    omega
  have hpos_ge1 : 1 ≤ pos := by omega
  have hpos_lt : pos < prevLvl.length := by
    by_contra hge; push Not at hge
    exact hrem_ne (List.drop_eq_nil_iff.mpr hge)
  have hrem_head : rem.head? = some prevLvl[pos] := by
    simp [rem, List.head?_drop, List.getElem?_eq_getElem hpos_lt]
  have hprev_p := inv.prev_props pos hpos_lt hpos_ge1
  have hnest : upArrow 3 k (pos + 2) = a_next := by
    rw [show pos + 2 = a_j by omega]
    exact (upArrow_three_nesting hk1 (by omega)).symm
  have htarget_le : a_next ≤ leaves.length := hnest ▸ hprev_p.2.2.2
  have htarget_lt : a_next - 1 < leaves.length := by
    have := upArrow_step_ge_24 (k := k + 1) (j := j) (by omega)
    omega
  have ha_step : a_j + 24 ≤ a_next := upArrow_step_ge_24 (k := k + 1) (j := j) (by omega)
  have hfl_p : heapPtr x0.heap prevLvl[pos] fFirstLeaf = some leaves[a_next - 1] := by
    rw [hprev_p.2.2.1, hnest, List.getElem?_eq_getElem htarget_lt]
  set u := x0.heap.length
  have hu_ge : h0.length ≤ u := inv.ext.1
  have hu_not_all : u ∉ oldNS ++ newLvl ++ spine := fun hm =>
    Nat.lt_irrefl u (inv.all_bounds u hm).2
  have hrem_mem_oldNS : ∀ v ∈ rem, v ∈ oldNS := fun v hv => by
    obtain ⟨r, hr, hrv⟩ := List.mem_iff_getElem.mp hv
    have hrp : pos + r < prevLvl.length := by simp only [rem, List.length_drop] at hr; omega
    have hv_eq : prevLvl[pos + r] = v := by simpa [rem, List.getElem_drop] using hrv
    have hv_tail : prevLvl[pos + r] ∈ prevLvl.tail := getElem_mem_tail hrp (by omega)
    exact inv.prev_tail_sub v (hv_eq ▸ hv_tail)
  have hp_lt_u : prevLvl[pos] < u := (inv.all_bounds _ (by
    have hm := hrem_mem_oldNS prevLvl[pos] (List.mem_of_head? hrem_head)
    simp [hm])).2
  have hrem_eq : x0.ptr rRem = some prevLvl[pos] := inv.rem_reg.trans hrem_head
  have hlc_eq : x0.ptr rLeafCur = leaves[a_j - 1]? := inv.leafCur_reg hrem_ne
  -- Step 1: allocate `u`, load `rTarget`, store `u[fFirstLeaf] ← rTarget`
  unfold higherLevelNodeCode
  refine WP_seq_create ?_
  refine WP_seq_loadPtr_val (v := some leaves[a_next - 1])
    (by dsimp only; exact (ptr_setPtr_ne (by decide : rRem ≠ rNode)).trans hrem_eq)
    (by simp only [List.length_append, List.length_singleton]; omega)
    (by exact (heapPtr_append_blank_lt x0.heap hp_lt_u fFirstLeaf).trans hfl_p) ?_
  refine WP_seq_storePtr_val (v := some leaves[a_next - 1])
    (by rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self)
    ptr_setPtr_self ?_
  set ha0 := x0.heap ++ [Record.blank]
  set ha1 := setHeapPtr ha0 u fFirstLeaf (some leaves[a_next - 1])
  have hlen_a1 : ha1.length = u + 1 := by simp [ha1, ha0, u]
  have ha1_ptr_ne (b : ℕ) (hbu : b ≠ u) (f : Fin pmLayout.ptrFields) :
      heapPtr ha1 b f = heapPtr x0.heap b f := by
    rw [heapPtr_setHeapPtr_ne_addr ha0 hbu]
    by_cases hlt : b < u
    · exact heapPtr_append_blank_lt x0.heap hlt f
    · have hb1 : ha0.length ≤ b := by simp [ha0]; omega
      have hb2 : x0.heap.length ≤ b := by omega
      rw [heapPtr_of_getElem?_none (List.getElem?_eq_none hb1),
        heapPtr_of_getElem?_none (List.getElem?_eq_none hb2)]
  have ha1_u_ne (f : Fin pmLayout.ptrFields) (hf : f ≠ fFirstLeaf) :
      heapPtr ha1 u f = none := by
    rw [heapPtr_setHeapPtr_ne_field ha0 u u hf]; exact heapPtr_append_blank_self x0.heap f
  have ha1_u_fl : heapPtr ha1 u fFirstLeaf = some leaves[a_next - 1] :=
    heapPtr_setHeapPtr_self ha0 (by simp [ha0, u]) _ _
  have ha1_get_lt (b : ℕ) (hb : b < u) : ha1[b]? = x0.heap[b]? := by
    rw [getElem?_setHeapPtr_ne _ (Nat.ne_of_lt hb).symm, List.getElem?_append_left hb]
  -- Step 2: link `u` into `newLvl` (and `nonSpine` if `newLvl ≠ []`)
  refine WP_seq_bind (Q₁ := fun x1 t1 =>
      t1 ≤ 9 ∧ x1.heap.length = u + 1 ∧
      x1.ptr rNull = none ∧ x1.ptr rNode = some u ∧
      x1.ptr rTarget = some leaves[a_next - 1] ∧
      x1.ptr rRem = some prevLvl[pos] ∧
      x1.ptr rLeafCur = leaves[a_j - 1]? ∧
      (∀ r, r ≠ rCurLvlHead → r ≠ rLvlTail → r ≠ rNonSpineHead → r ≠ rNonSpineTail →
        r ≠ rNode → r ≠ rTarget → x1.ptr r = x0.ptr r) ∧
      TailList x1.heap fLvlNext (x1.ptr rCurLvlHead) (x1.ptr rLvlTail) (newLvl ++ [u]) ∧
      TailList x1.heap fAux (x1.ptr rNonSpineHead) (x1.ptr rNonSpineTail)
        (oldNS ++ (newLvl ++ [u]).tail) ∧
      (∀ b f, f ≠ fLvlNext → f ≠ fAux → b ≠ u → heapPtr x1.heap b f = heapPtr x0.heap b f) ∧
      (∀ b, b < u → b ∉ newLvl → b ∉ oldNS → x1.heap[b]? = x0.heap[b]?) ∧
      (∀ b ∈ rem, heapPtr x1.heap b fLvlNext = heapPtr x0.heap b fLvlNext) ∧
      heapPtr x1.heap u fChild = none ∧ heapPtr x1.heap u fPar = none ∧
      heapPtr x1.heap u fSpinePrev = none ∧
      heapPtr x1.heap u fFirstLeaf = some leaves[a_next - 1] ∧
      (∀ b < u, heapData x1.heap b dVal = heapData x0.heap b dVal)) ?_ ?_
  · cases hnl : newLvl with
    | nil =>
      have hhd_none : x0.ptr rCurLvlHead = none := by
        have := inv.newLvl_tail.1.head?_eq; rwa [hnl] at this
      refine Cslib.Program.WP.branch_pos (by
        simp only [Test.holds_ptrEq, ptr_setPtr_ne (by decide : rCurLvlHead ≠ rTarget),
          ptr_setPtr_ne (by decide : rNull ≠ rTarget)]
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), hhd_none, inv.null_reg]) ?_
      refine WP_seq_movePtr_val (v := some u)
        (by rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self) ?_
      refine WP_movePtr_val (v := some u)
        (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
            exact ptr_setPtr_self) ?_
      simp only [State.heap_setPtr, List.nil_append, List.tail_cons, List.append_nil]
      refine ⟨by omega, hlen_a1,
        by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
           dsimp only; exact (ptr_setPtr_ne (by decide)).trans inv.null_reg,
        by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
           dsimp only; exact ptr_setPtr_self,
        by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_self],
        by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
           dsimp only; exact (ptr_setPtr_ne (by decide)).trans hrem_eq,
        by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
           dsimp only; exact (ptr_setPtr_ne (by decide)).trans hlc_eq,
        fun r h1 h2 _ _ h5 h6 => by
          rw [ptr_setPtr_ne h2, ptr_setPtr_ne h1, ptr_setPtr_ne h6]; dsimp only
          exact ptr_setPtr_ne h5,
        by rw [ptr_setPtr_ne (by decide), ptr_setPtr_self, ptr_setPtr_self]
           exact tailList_singleton (by rw [hlen_a1]; omega) (ha1_u_ne fLvlNext (by decide)),
        by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
             ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
           dsimp only; rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
           have ht := inv.nonSpine_tail
           rw [hnl, List.tail_nil, List.append_nil] at ht
           exact ⟨ht.1.transport_field (by rw [hlen_a1]; omega) (fun b hb =>
             ha1_ptr_ne b (fun heq => hu_not_all (by simp [← heq, hb])) fAux), ht.2⟩,
        fun b f _ _ hbu => ha1_ptr_ne b hbu f,
        fun b hb _ _ => ha1_get_lt b hb,
        fun b hb => ha1_ptr_ne b (fun heq => hu_not_all (by simp [← heq, hrem_mem_oldNS b hb])) _,
        ha1_u_ne fChild (by decide), ha1_u_ne fPar (by decide), ha1_u_ne fSpinePrev (by decide),
        ha1_u_fl, fun b hb => by
          simp only [heapData_setHeapPtr]; exact heapData_append_blank_lt x0.heap hb dVal⟩
    | cons nh nt =>
      have hhd_some : x0.ptr rCurLvlHead = some nh := by
        have := inv.newLvl_tail.1.head?_eq; rwa [hnl] at this
      obtain ⟨lt, hlt_eq⟩ : ∃ lt, x0.ptr rLvlTail = some lt := by
        cases hgl : (nh :: nt).getLast? with
        | none => simp at hgl
        | some lt => exact ⟨lt, (hnl ▸ inv.newLvl_tail.2).trans hgl⟩
      have hlt_mem : lt ∈ newLvl := by
        rw [hnl]; exact List.mem_of_getLast? ((hnl ▸ inv.newLvl_tail.2).symm.trans hlt_eq)
      have hlt_lt : lt < u := (inv.all_bounds lt (by simp [hlt_mem])).2
      have hlt_ne_u : lt ≠ u := Nat.ne_of_lt hlt_lt
      have hnew_nd : newLvl.Nodup := by
        have hnd := inv.all_nodup
        rw [hnl] at hnd ⊢
        simp only [List.tail_cons, List.head?_cons, Option.toList_some, List.cons_append] at hnd
        rw [List.nodup_append, List.nodup_append] at hnd
        refine List.nodup_cons.mpr ⟨fun hmem => hnd.2.2 nh (by simp [hmem]) nh (by simp) rfl,
          hnd.1.2.1⟩
      have hns_nd : (oldNS ++ newLvl.tail).Nodup :=
        (List.nodup_append.mp inv.all_nodup).1
      have hu_not_ns : u ∉ oldNS ++ newLvl.tail := fun hm => by
        rcases List.mem_append.mp hm with h | h
        · exact hu_not_all (by simp [h])
        · exact hu_not_all (by simp [List.mem_of_mem_tail h])
      have hlt_not_rem : ∀ b ∈ rem, b ≠ lt := fun b hb heq => by
        have hb_old : b ∈ oldNS := hrem_mem_oldNS b hb
        have hnd := inv.all_nodup
        subst heq
        rw [hnl] at hlt_mem hnd
        rcases List.mem_cons.mp hlt_mem with rfl | hnt
        · exact (List.nodup_append.mp hnd).2.2 b (by simp [hb_old]) b (by simp) rfl
        · exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 b hb_old b hnt rfl
      refine Cslib.Program.WP.branch_neg (by
        simp only [Test.holds_ptrEq, ptr_setPtr_ne (by decide : rCurLvlHead ≠ rTarget),
          ptr_setPtr_ne (by decide : rNull ≠ rTarget)]
        rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), hhd_some, inv.null_reg]; simp) ?_
      refine WP_seq_storePtr_val (v := some u)
        (by rw [ptr_setPtr_ne (by decide)]; dsimp only
            exact (ptr_setPtr_ne (by decide)).trans hlt_eq)
        (by rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self) ?_
      refine WP_seq_movePtr_val (v := some u)
        (by rw [ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self) ?_
      set ha2 := setHeapPtr ha1 lt fLvlNext (some u)
      have hlen_a2 : ha2.length = u + 1 := by simp [ha2, hlen_a1]
      have ha2_lt_a1 : lt < ha1.length := by omega
      have hns_a2 : TailList ha2 fAux (x0.ptr rNonSpineHead) (x0.ptr rNonSpineTail)
          (oldNS ++ newLvl.tail) :=
        ⟨inv.nonSpine_tail.1.transport_field (by omega) (fun b hb => by
          rw [heapPtr_setHeapPtr_ne_field ha1 lt b (by decide)]
          exact ha1_ptr_ne b (fun heq => hu_not_ns (heq ▸ hb)) fAux), inv.nonSpine_tail.2⟩
      refine (wp_appendNonSpineCode
        (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
            exact (ptr_setPtr_ne (by decide)).trans inv.null_reg)
        (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]; dsimp only
            exact ptr_setPtr_self)
        (by simp only [State.heap_setPtr]; rw [hlen_a2]; omega)
        (by simp only [State.heap_setPtr]
            rw [heapPtr_setHeapPtr_ne_field ha1 lt u (by decide)]; exact ha1_u_ne fAux (by decide))
        hu_not_ns hns_nd
        (by simp only [State.heap_setPtr]
            rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
              ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
            dsimp only; rw [ptr_setPtr_ne (by decide),
              ptr_setPtr_ne (by decide)]; exact hns_a2)).mono ?_
      rintro x1 t1 ⟨ht1, hlen1, hnst1, hreg1, hptr1, hheap1, hdat1⟩
      simp only [State.heap_setPtr] at hlen1 hptr1 hheap1 hdat1
      refine ⟨by omega, hlen1.trans hlen_a2,
        by rw [hreg1 _ (by decide) (by decide), ptr_setPtr_ne (by decide),
             ptr_setPtr_ne (by decide)]; dsimp only
           exact (ptr_setPtr_ne (by decide)).trans inv.null_reg,
        by rw [hreg1 _ (by decide) (by decide), ptr_setPtr_ne (by decide),
             ptr_setPtr_ne (by decide)]; dsimp only; exact ptr_setPtr_self,
        by rw [hreg1 _ (by decide) (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_self],
        by rw [hreg1 _ (by decide) (by decide), ptr_setPtr_ne (by decide),
             ptr_setPtr_ne (by decide)]; dsimp only
           exact (ptr_setPtr_ne (by decide)).trans hrem_eq,
        by rw [hreg1 _ (by decide) (by decide), ptr_setPtr_ne (by decide),
             ptr_setPtr_ne (by decide)]; dsimp only
           exact (ptr_setPtr_ne (by decide)).trans hlc_eq,
        fun r _ h2 h3 h4 h5 h6 => by
          rw [hreg1 r h3 h4, ptr_setPtr_ne h2, ptr_setPtr_ne h6]; dsimp only
          exact ptr_setPtr_ne h5,
        by rw [hreg1 rCurLvlHead (by decide) (by decide), ptr_setPtr_ne (by decide),
             ptr_setPtr_ne (by decide), hreg1 rLvlTail (by decide) (by decide), ptr_setPtr_self]
           dsimp only; rw [ptr_setPtr_ne (by decide)]
           have ht0 : TailList x0.heap fLvlNext (x0.ptr rCurLvlHead) (some lt) (nh :: nt) := by
             rw [← hnl, ← hlt_eq]; exact inv.newLvl_tail
           exact tailList_append ht0 (by rw [hlen1, hlen_a2]; omega)
             (by rw [hlen1, hlen_a2]; omega)
             (fun hm => hu_not_all (List.mem_append.mpr (Or.inl (List.mem_append.mpr
               (Or.inr (hnl.symm ▸ hm)))))) (hnl ▸ hnew_nd)
             (fun b hb hne => by
               rw [hptr1 b fLvlNext (Or.inr (by decide)), heapPtr_setHeapPtr_ne_addr ha1 hne]
               exact ha1_ptr_ne b (fun heq => hu_not_all (List.mem_append.mpr
                 (Or.inl (List.mem_append.mpr (Or.inr (heq ▸ (hnl.symm ▸ hb))))))) _)
             (by rw [hptr1 lt fLvlNext (Or.inr (by decide))]
                 exact heapPtr_setHeapPtr_self ha1 ha2_lt_a1 _ _)
             (by rw [hptr1 u fLvlNext (Or.inr (by decide)),
                   heapPtr_setHeapPtr_ne_addr ha1 hlt_ne_u.symm]
                 exact ha1_u_ne fLvlNext (by decide)),
        by simpa [hnl, List.append_assoc] using hnst1,
        fun b f hf1 hf2 hbu => by
          rw [hptr1 b f (Or.inr hf2), heapPtr_setHeapPtr_ne_field ha1 lt b hf1]
          exact ha1_ptr_ne b hbu f,
        fun b hb hbn hbo => by
          have hb_not_ns : b ∉ oldNS ++ newLvl.tail := fun hm => by
            rcases List.mem_append.mp hm with h | h
            · exact hbo h
            · exact hbn (hnl ▸ List.mem_of_mem_tail h)
          have hblt : b ≠ lt := fun heq => hbn (heq ▸ (hnl ▸ hlt_mem))
          have h1s : ha2[b]? = ha1[b]? := getElem?_setHeapPtr_ne _ hblt.symm _ _
          exact (hheap1 b hb_not_ns).trans (h1s.trans (ha1_get_lt b hb)),
        fun b hb => by
          rw [hptr1 b fLvlNext (Or.inr (by decide)),
            heapPtr_setHeapPtr_ne_addr ha1 (hlt_not_rem b hb)]
          exact ha1_ptr_ne b (fun heq => hu_not_all (by simp [← heq, hrem_mem_oldNS b hb])) _,
        by rw [hptr1 u fChild (Or.inr (by decide)),
             heapPtr_setHeapPtr_ne_field ha1 lt u (by decide)]; exact ha1_u_ne fChild (by decide),
        by rw [hptr1 u fPar (Or.inr (by decide)),
             heapPtr_setHeapPtr_ne_field ha1 lt u (by decide)]; exact ha1_u_ne fPar (by decide),
        by rw [hptr1 u fSpinePrev (Or.inr (by decide)),
             heapPtr_setHeapPtr_ne_field ha1 lt u (by decide)]
           exact ha1_u_ne fSpinePrev (by decide),
        by rw [hptr1 u fFirstLeaf (Or.inr (by decide)),
             heapPtr_setHeapPtr_ne_field ha1 lt u (by decide)]; exact ha1_u_fl,
        fun b hb => by
          rw [hdat1 b dVal]; simp only [heapData_setHeapPtr]
          exact heapData_append_blank_lt x0.heap hb dVal⟩
  rintro x1 t1 ⟨ht1, hlen1, hnull1, hnode1, htarg1, hrem1, hlc1, hreg1, hnew_t1, hns_t1,
    hptr1, hheap1, hrem_lvl1, hu_ch1, hu_par1, hu_sp1, hu_fl1, hdat1⟩
  -- Step 3: `rScan ← rRem; if rLeafCur = rTarget then [ rScan ← null ]; while rScan ≠ null ...`
  refine WP_seq_movePtr_val (v := some prevLvl[pos]) hrem1 ?_
  have hne_entry : leaves[a_j - 1]? ≠ some leaves[a_next - 1] := by
    rw [List.getElem?_eq_getElem (by omega), ne_eq, Option.some.injEq]
    intro heq
    have := (List.Nodup.getElem_inj_iff inv.leaves_nodup).mp heq
    omega
  refine WP_seq_bind (Q₁ := fun x2 t2 => t2 = 2 ∧ x2 = x1.setPtr rScan (some prevLvl[pos])) ?_ ?_
  · refine Cslib.Program.WP.branch_neg (by
      simp only [Test.holds_ptrEq, ptr_setPtr_ne (by decide : rLeafCur ≠ rScan),
        ptr_setPtr_ne (by decide : rTarget ≠ rScan), hlc1, htarg1]
      exact hne_entry) ?_
    exact Cslib.Program.WP.skip ⟨rfl, rfl⟩
  rintro x2 t2 ⟨ht2, rfl⟩
  have hrem_chain1 : LinkedList x1.heap fLvlNext rem.head? rem := by
    have hrc := inv.rem_chain
    rw [inv.rem_reg] at hrc
    exact hrc.transport_field (by omega) (fun b hb => hrem_lvl1 b hb)
  have hrem_nd : rem.Nodup := inv.prev_nodup.sublist (List.drop_sublist _ _)
  have hloop := wp_attachChildrenLoop htarget_lt inv.leaves_nodup rem (a_j - 1) []
    (x1.setPtr rScan (some prevLvl[pos])) (by omega)
    ((ptr_setPtr_ne (by decide)).trans hnull1)
    ((ptr_setPtr_ne (by decide)).trans hnode1)
    ((ptr_setPtr_ne (by decide)).trans htarg1)
    ((ptr_setPtr_ne (by decide)).trans hlc1)
    ((ptr_setPtr_ne (by decide)).trans (hrem1.trans hrem_head.symm))
    (ptr_setPtr_self.trans hrem_head.symm)
    (by simp [State.heap_setPtr, hlen1])
    (fun a ha => by simp [State.heap_setPtr, hlen1]; have := inv.leaves_lt a ha; omega)
    (fun v hv => ⟨fun hl => by
        have h1 := inv.leaves_lt v hl
        have h2 := (inv.all_bounds v (by simp [hrem_mem_oldNS v hv])).1
        omega,
      fun heq => hu_not_all (by simp [← heq, hrem_mem_oldNS v hv])⟩)
    hrem_nd (by simp)
    (by simp only [State.heap_setPtr]
        exact inv.leafChain.transport_field (by omega) (fun b hb =>
          hptr1 b fLeafNext (by decide) (by decide) (by have := inv.leaves_lt b hb; omega)))
    (by simp only [State.heap_setPtr]; exact hrem_chain1)
    (by simp [State.heap_setPtr, hu_ch1])
  refine hloop.mono ?_
  rintro y t3 ⟨ht3, hylen, hyrem, hylc, hyreg, hych, hypar, hyheap, hyoth, hychne, hynode, hydat⟩
  simp only [State.heap_setPtr, List.append_nil] at hylen hych hyheap hyoth hychne hynode hydat
  set span := a_next - a_j
  have hspan_eq : a_next - 1 - (a_j - 1) = span := by omega
  simp only [hspan_eq] at ht3 hyrem hylc hych hypar hyheap
  set taken := rem.take span
  set rest := rem.drop span
  have hrest_eq : rest = prevLvl.drop (a_next - 2) := by
    simp only [rest, rem, List.drop_drop, pos, span, show a_j - 2 + (a_next - a_j) =
      a_next - 2 by omega]
  have htaken_sub_old : ∀ v ∈ taken, v ∈ oldNS := fun v hv =>
    hrem_mem_oldNS v (List.mem_of_mem_take hv)
  have htaken_nd : taken.Nodup := hrem_nd.sublist (List.take_sublist _ _)
  have htaken_len : taken.length ≤ span := List.length_take_le _ _
  have hu_not_taken : u ∉ taken := fun hm => hu_not_all (by simp [htaken_sub_old u hm])
  let hF' : ForestData := {
    parentOf := fun b => if b = u then none else if b ∈ taken then some u else F.parentOf b
    childrenOf := Function.update F.childrenOf u taken.reverse
    lvlOf := Function.update F.lvlOf u (k + 1)
    minIdx := Function.update F.minIdx u a_next }
  have hreg_keep (r : Fin pmLayout.ptrRegs) (h1 : r ≠ rChild) (h2 : r ≠ rRem) (h3 : r ≠ rTmp)
      (h4 : r ≠ rLeafCur) (h5 : r ≠ rScan) (h6 : r ≠ rCurLvlHead) (h7 : r ≠ rLvlTail)
      (h8 : r ≠ rNonSpineHead) (h9 : r ≠ rNonSpineTail) (h10 : r ≠ rNode) (h11 : r ≠ rTarget) :
      y.ptr r = x0.ptr r :=
    (hyreg r h1 h2 h3 h4 h5).trans ((ptr_setPtr_ne h5).trans (hreg1 r h6 h7 h8 h9 h10 h11))
  have hall_nodup' : (oldNS ++ (newLvl ++ [u]).tail ++
      ((newLvl ++ [u]).head?.toList ++ spine)).Nodup := by
    have hnd := inv.all_nodup
    cases hnl : newLvl with
    | nil =>
      rw [hnl] at hnd hu_not_all
      simp only [List.tail_nil, List.append_nil, List.head?_nil, Option.toList_none,
        List.nil_append, List.tail_cons, List.head?_cons, Option.toList_some,
        List.cons_append] at hnd hu_not_all ⊢
      rw [List.nodup_append] at hnd ⊢
      refine ⟨hnd.1, List.nodup_cons.mpr ⟨fun hm => hu_not_all (List.mem_append.mpr (Or.inr hm)),
        hnd.2.1⟩, fun a ha b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · intro heq; subst heq; exact hu_not_all (List.mem_append.mpr (Or.inl ha))
      · exact hnd.2.2 a ha b hb'
    | cons nh nt =>
      rw [hnl] at hnd hu_not_all
      simp only [List.cons_append, List.tail_cons, List.head?_cons,
        Option.toList_some] at hnd hu_not_all ⊢
      rw [List.nodup_append] at hnd ⊢
      refine ⟨?_, hnd.2.1, fun a ha b hb => ?_⟩
      · rw [← List.append_assoc]
        refine List.nodup_append.mpr ⟨hnd.1, List.nodup_singleton u, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]; intro heq; subst heq
        rcases List.mem_append.mp ha with h1 | h2
        · exact hu_not_all (by simp [h1])
        · exact hu_not_all (by simp [h2])
      · rw [← List.append_assoc] at ha
        rcases List.mem_append.mp ha with h1 | h2
        · exact hnd.2.2 a h1 b hb
        · rw [List.mem_singleton.mp h2]; intro heq; subst heq
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hu_not_all (by simp)
          · simp only [List.nil_append] at hb'; exact hu_not_all (by simp [hb'])
  refine ⟨by dsimp only [taken, rem, span, pos, a_j, a_next] at ht3 ⊢; omega, hF', {
    k_pos := hk1, prev_len_ge := inv.prev_len_ge
    pos_eq := le_total _ _
    null_reg := (hreg_keep _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.null_reg
    root_reg := (hreg_keep _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.root_reg
    leaf3_reg := (hreg_keep _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans inv.leaf3_reg
    prevHead_reg := (hreg_keep _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans inv.prevHead_reg
    spineTail_reg := (hreg_keep _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans inv.spineTail_reg
    rem_reg := by
      simp only [List.length_append, List.length_singleton]
      exact hyrem.trans (congrArg List.head? hrest_eq)
    leafCur_reg := fun hne => by
      simp only [List.length_append, List.length_singleton] at hne ⊢
      have hlen_t : taken.length = span := by
        rw [List.length_take, min_eq_left]
        by_contra hlt; push Not at hlt
        have hnil : rest = [] := List.drop_eq_nil_iff.mpr (le_of_lt hlt)
        exact hne (hrest_eq ▸ hnil)
      rw [hylc, hlen_t, show a_j - 1 + span = a_next - 1 by omega]
    newLvl_tail := by
      rw [hyreg rCurLvlHead (by decide) (by decide) (by decide) (by decide) (by decide),
        hyreg rLvlTail (by decide) (by decide) (by decide) (by decide) (by decide),
        ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
      exact ⟨hnew_t1.1.transport_field (by omega) (fun b _ =>
        hyoth b fLvlNext (by decide) (by decide) (by decide)), hnew_t1.2⟩
    nonSpine_tail := by
      rw [hyreg rNonSpineHead (by decide) (by decide) (by decide) (by decide) (by decide),
        hyreg rNonSpineTail (by decide) (by decide) (by decide) (by decide) (by decide),
        ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
      exact ⟨hns_t1.1.transport_field (by omega) (fun b _ =>
        hyoth b fAux (by decide) (by decide) (by decide)), hns_t1.2⟩
    spine_chain := inv.spine_chain.transport_field (by omega) (fun b hb =>
      (hyoth b fSpinePrev (by decide) (by decide) (by decide)).trans
        (hptr1 b fSpinePrev (by decide) (by decide) (fun heq => hu_not_all (by simp [← heq, hb]))))
    leafChain := inv.leafChain.transport_field (by omega) (fun b hb =>
      (hyoth b fLeafNext (by decide) (by decide) (by decide)).trans
        (hptr1 b fLeafNext (by decide) (by decide) (by have := inv.leaves_lt b hb; omega)))
    rem_chain := by
      simp only [List.length_append, List.length_singleton]
      rw [hyrem, ← hrest_eq]
      have hrc1 := hrem_chain1
      have hdrop_chain : ∀ (l : List ℕ) (n : ℕ), LinkedList x1.heap fLvlNext l.head? l →
          LinkedList x1.heap fLvlNext (l.drop n).head? (l.drop n) := by
        intro l n; induction n generalizing l with
        | zero => intro h; simpa using h
        | succ m ih =>
          cases l with
          | nil => intro _; simp
          | cons hd tl =>
            intro h; obtain ⟨_, _, htl⟩ := h.uncons
            simpa [htl.head?_eq] using ih tl (by rwa [← htl.head?_eq])
      exact (hdrop_chain rem span hrc1).transport_field (by omega) (fun b _ =>
        hyoth b fLvlNext (by decide) (by decide) (by decide))
    prev_head := inv.prev_head, spine_len := inv.spine_len, spine_last := inv.spine_last
    all_nodup := hall_nodup'
    all_bounds := fun b hb => by
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with ((h | h | rfl) | h)
      · have := inv.all_bounds b (by simp [h]); omega
      · have := inv.all_bounds b (by simp [h]); omega
      · omega
      · have := inv.all_bounds b (by simp [h]); omega
    prev_tail_sub := inv.prev_tail_sub, prev_nodup := inv.prev_nodup
    leaves_lt := inv.leaves_lt, leaves_nodup := inv.leaves_nodup
    leaves_minLeaf := fun a ha =>
      (hyoth a fMinLeaf (by decide) (by decide) (by decide)).trans
        ((hptr1 a fMinLeaf (by decide) (by decide) (by have := inv.leaves_lt a ha; omega)).trans
          (inv.leaves_minLeaf a ha))
    leaves_child_none := fun a ha =>
      (hychne a (by have := inv.leaves_lt a ha; omega)).trans
        ((hptr1 a fChild (by decide) (by decide) (by have := inv.leaves_lt a ha; omega)).trans
          (inv.leaves_child_none a ha))
    root_parent := by
      have hr_not_t : h0.length ∉ taken := fun hm => by
        have hrm := List.mem_of_mem_take hm
        have hr_sp : h0.length ∈ spine := List.mem_of_getLast? inv.spine_last
        have hr_old : h0.length ∈ oldNS := hrem_mem_oldNS h0.length hrm
        exact (List.nodup_append.mp inv.all_nodup).2.2 h0.length (by simp [hr_old]) h0.length
          (by simp [hr_sp]) rfl
      have hru : h0.length ≠ u := Nat.ne_of_lt (inv.all_bounds h0.length
        (by simp [List.mem_of_getLast? inv.spine_last])).2
      simp [hF', hru, hr_not_t, inv.root_parent]
    rem_parent_none := fun b hb => by
      simp only [List.length_append, List.length_singleton] at hb
      rw [← hrest_eq] at hb
      have hb_not_t : b ∉ taken := fun ht => by
        have hnd := hrem_nd
        rw [← List.take_append_drop span rem] at hnd
        exact (List.nodup_append.mp hnd).2.2 b ht b hb rfl
      have hbu : b ≠ u := fun heq => hu_not_all (by
        simp [← heq, hrem_mem_oldNS b (List.mem_of_mem_drop hb)])
      simp [hF', hbu, hb_not_t, inv.rem_parent_none b (List.mem_of_mem_drop hb)]
    newLvl_parent_none := fun b hb => by
      rcases List.mem_append.mp hb with hbn | hbu
      · have hb_ne_u : b ≠ u := fun heq => hu_not_all (by simp [← heq, hbn])
        have hb_not_t : b ∉ taken := fun ht => by
          have hbo : b ∈ oldNS := htaken_sub_old b ht
          cases hnl : newLvl with
          | nil => rw [hnl] at hbn; cases hbn
          | cons nh nt =>
            have hnd := inv.all_nodup; rw [hnl] at hnd hbn
            rcases List.mem_cons.mp hbn with rfl | hnt
            · exact (List.nodup_append.mp hnd).2.2 b (by simp [hbo]) b (by simp) rfl
            · exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 b hbo b hnt rfl
        simp [hF', hb_ne_u, hb_not_t, inv.newLvl_parent_none b hbn]
      · rw [List.mem_singleton.mp hbu]; simp [hF']
    leaves_no_children := fun a ha => by
      have hau : a ≠ u := by have := inv.leaves_lt a ha; omega
      simp [hF', Function.update_of_ne hau, inv.leaves_no_children a ha]
    leaves_lvl := fun a ha => by
      have hau : a ≠ u := by have := inv.leaves_lt a ha; omega
      simp [hF', Function.update_of_ne hau, inv.leaves_lvl a ha]
    leaves_minIdx := fun i hi => by
      have hau : leaves[i] ≠ u := by have := inv.leaves_lt _ (List.getElem_mem hi); omega
      simp [hF', Function.update_of_ne hau, inv.leaves_minIdx i hi]
    leaves_parent := fun a ha => by
      obtain ⟨p, hp_mem, hpar, hch, hlvl⟩ := inv.leaves_parent a ha
      have hau : a ≠ u := by have := inv.leaves_lt a ha; omega
      have ha_not_t : a ∉ taken := fun ht => by
        have h1 := inv.leaves_lt a ha
        have h2 := (inv.all_bounds a (by simp [htaken_sub_old a ht])).1; omega
      have hpu : p ≠ u := fun heq => hu_not_all (by
        rcases List.mem_append.mp hp_mem with h | h <;> simp [← heq, h])
      exact ⟨p, hp_mem, by simp [hF', hau, ha_not_t, hpar],
        by simp [hF', Function.update_of_ne hpu, hch],
        by simp [hF', Function.update_of_ne hpu, hlvl]⟩
    heap_par := fun b hb => by
      by_cases hbu : b = u
      · subst hbu; rw [hynode fPar (by decide), hu_par1]; simp [hF']
      · by_cases hbt : b ∈ taken
        · simp [hF', hbu, hbt, hypar b hbt]
        · have hb_lt : b < u := by
            rcases hb with hl | hmem
            · exact lt_of_lt_of_le (inv.leaves_lt b hl) hu_ge
            · simp only [List.mem_append, List.mem_singleton] at hmem
              rcases hmem with ((h | h | rfl) | h)
              · exact (inv.all_bounds b (by simp [h])).2
              · exact (inv.all_bounds b (by simp [h])).2
              · exact absurd rfl hbu
              · exact (inv.all_bounds b (by simp [h])).2
          have h1s : heapPtr y.heap b fPar = heapPtr x1.heap b fPar :=
            heapPtr_congr (hyheap b (by omega) hbu hbt)
          have h2s : heapPtr x1.heap b fPar = heapPtr x0.heap b fPar :=
            hptr1 b fPar (by decide) (by decide) hbu
          have hb_old : b ∈ leaves ∨ b ∈ oldNS ++ newLvl ++ spine := by
            rcases hb with hl | hmem
            · exact Or.inl hl
            · simp only [List.mem_append, List.mem_singleton] at hmem
              rcases hmem with ((h | h | rfl) | h)
              · exact Or.inr (by simp [h])
              · exact Or.inr (by simp [h])
              · exact absurd rfl hbu
              · exact Or.inr (by simp [h])
          simp [hF', hbu, hbt, h1s, h2s, inv.heap_par b hb_old]
    heap_children := fun p hp => by
      by_cases hpu : p = u
      · subst hpu; simp [hF', hych]
      · have hp_old : p ∈ oldNS ++ newLvl ++ spine := by
          simp only [List.mem_append, List.mem_singleton] at hp
          rcases hp with ((h | h | rfl) | h)
          · simp [h]
          · simp [h]
          · exact absurd rfl hpu
          · simp [h]
        have hch_eq : heapPtr y.heap p fChild = heapPtr x0.heap p fChild :=
          (hychne p hpu).trans (hptr1 p fChild (by decide) (by decide) hpu)
        simp only [hF', Function.update_of_ne hpu]
        rw [hch_eq]
        exact (inv.heap_children p hp_old).transport_field (by omega) (fun c hc => by
          have hcp := inv.child_parent p hp_old c hc
          have hcu : c ≠ u := by
            rcases hcp.1 with hl | hm
            · have := inv.leaves_lt c hl; omega
            · exact Nat.ne_of_lt (inv.all_bounds c hm).2
          have hc_not_t : c ∉ taken := fun ht => by
            have hnone := inv.rem_parent_none c (List.mem_of_mem_take ht)
            rw [hcp.2.1] at hnone; cases hnone
          have hc_lt : c < u := by
            rcases hcp.1 with hl | hm
            · exact lt_of_lt_of_le (inv.leaves_lt c hl) hu_ge
            · exact (inv.all_bounds c hm).2
          have h1s : heapPtr y.heap c fNextSib = heapPtr x1.heap c fNextSib :=
            heapPtr_congr (hyheap c (by omega) hcu hc_not_t)
          exact h1s.trans (hptr1 c fNextSib (by decide) (by decide) hcu))
    children_nodup := fun p hp => by
      by_cases hpu : p = u
      · subst hpu; simp [hF', List.nodup_reverse.mpr htaken_nd]
      · have hp_old : p ∈ oldNS ++ newLvl ++ spine := by
          simp only [List.mem_append, List.mem_singleton] at hp
          rcases hp with ((h | h | rfl) | h)
          · simp [h]
          · simp [h]
          · exact absurd rfl hpu
          · simp [h]
        simp [hF', Function.update_of_ne hpu, inv.children_nodup p hp_old]
    child_parent := fun p hp c hc => by
      by_cases hpu : p = u
      · subst hpu
        simp only [hF', Function.update_self, List.mem_reverse] at hc
        have hc_old : c ∈ oldNS := htaken_sub_old c hc
        have hcu : c ≠ u := fun heq => hu_not_all (by simp [← heq, hc_old])
        have hmin : a_next ≤ F.minIdx c := by
          have hc_rem : c ∈ rem := List.mem_of_mem_take hc
          obtain ⟨r, hr, hrc⟩ := List.mem_iff_getElem.mp hc_rem
          have hpr : pos + r < prevLvl.length := by simp only [rem, List.length_drop] at hr; omega
          have heq : prevLvl[pos + r] = c := by simpa [rem, List.getElem_drop] using hrc
          have hpp := inv.prev_props (pos + r) hpr (by omega)
          rw [← heq, hpp.2.1, ← hnest]
          exact upArrow_three_mono_right hk1 (by omega) (by omega)
        refine ⟨Or.inr (by simp [hc_old]), by simp [hF', hcu, hc],
          by simp [hF', Function.update_of_ne hcu, hmin]⟩
      · have hp_old : p ∈ oldNS ++ newLvl ++ spine := by
          simp only [List.mem_append, List.mem_singleton] at hp
          rcases hp with ((h | h | rfl) | h)
          · simp [h]
          · simp [h]
          · exact absurd rfl hpu
          · simp [h]
        simp only [hF', Function.update_of_ne hpu] at hc
        have hcp := inv.child_parent p hp_old c hc
        have hcu : c ≠ u := by
          rcases hcp.1 with hl | hm
          · have := inv.leaves_lt c hl; omega
          · exact Nat.ne_of_lt (inv.all_bounds c hm).2
        have hc_not_t : c ∉ taken := fun ht => by
          have hnone := inv.rem_parent_none c (List.mem_of_mem_take ht)
          rw [hcp.2.1] at hnone; cases hnone
        refine ⟨?_, by simp [hF', hcu, hc_not_t, hcp.2.1],
          by simp [hF', Function.update_of_ne hpu, Function.update_of_ne hcu, hcp.2.2]⟩
        rcases hcp.1 with hl | hm
        · exact Or.inl hl
        · simp only [List.mem_append] at hm
          rcases hm with ((h | h) | h) <;> exact Or.inr (by simp [h])
    oldNS_parent := fun v hv hv_not_rest => by
      simp only [List.length_append, List.length_singleton] at hv_not_rest
      rw [← hrest_eq] at hv_not_rest
      by_cases hvt : v ∈ taken
      · have hv_rem : v ∈ rem := List.mem_of_mem_take hvt
        obtain ⟨r, hr, hrv⟩ := List.mem_iff_getElem.mp hv_rem
        have hpr : pos + r < prevLvl.length := by simp only [rem, List.length_drop] at hr; omega
        have heq : prevLvl[pos + r] = v := by simpa [rem, List.getElem_drop] using hrv
        have hlvl_v : F.lvlOf v = k := heq ▸ (inv.prev_props (pos + r) hpr (by omega)).1
        have hvu : v ≠ u := fun heq' => hu_not_all (by simp [← heq', hv])
        exact ⟨u, by simp, by simp [hF', hvu, hvt], by simp [hF', List.mem_reverse, hvt],
          by simp [hF', Function.update_of_ne hvu, hlvl_v]⟩
      · have hv_not_rem : v ∉ rem := fun hrm => by
          rw [← List.take_append_drop span rem] at hrm
          rcases List.mem_append.mp hrm with h1 | h2
          · exact hvt h1
          · exact hv_not_rest h2
        obtain ⟨p, hp_mem, hpar, hch, hlvl⟩ := inv.oldNS_parent v hv hv_not_rem
        have hpu : p ≠ u := fun heq => hu_not_all (heq ▸ hp_mem)
        have hvu : v ≠ u := fun heq => hu_not_all (by simp [← heq, hv])
        exact ⟨p, by
            simp only [List.mem_append] at hp_mem ⊢
            rcases hp_mem with ((h | h) | h) <;> simp [h],
          by simp [hF', hvu, hvt, hpar], by simp [hF', Function.update_of_ne hpu, hch],
          by simp [hF', Function.update_of_ne hpu, Function.update_of_ne hvu, hlvl]⟩
    oldNS_lvl_le := fun v hv => by
      have hvu : v ≠ u := fun heq => hu_not_all (by simp [← heq, hv])
      simp [hF', Function.update_of_ne hvu, inv.oldNS_lvl_le v hv]
    oldNS_deg := fun v hv => by
      have hvu : v ≠ u := fun heq => hu_not_all (by simp [← heq, hv])
      simp [hF', Function.update_of_ne hvu, inv.oldNS_deg v hv]
    spine_lvl := fun t ht => by
      have hsu : spine[t] ≠ u := fun heq => hu_not_all (by simp [← heq, List.getElem_mem ht])
      simp [hF', Function.update_of_ne hsu, inv.spine_lvl t ht]
    spine_parent := fun t ht => by
      have hs1_u : spine[t] ≠ u := fun heq => hu_not_all (by
        simp [← heq, List.getElem_mem (by omega : t < spine.length)])
      have hs1 : spine[t] ∉ taken := fun hm =>
        (List.nodup_append.mp inv.all_nodup).2.2 spine[t] (by simp [htaken_sub_old _ hm])
          spine[t] (by simp [List.getElem_mem (by omega : t < spine.length)]) rfl
      have hs2 : spine[t + 1] ≠ u := fun heq => hu_not_all (by simp [← heq, List.getElem_mem ht])
      have hsp := inv.spine_parent t ht
      exact ⟨by simp [hF', hs1_u, hs1, hsp.1], by simp [hF', Function.update_of_ne hs2, hsp.2]⟩
    spine_root_deg := by
      have hru : h0.length ≠ u := Nat.ne_of_lt (inv.all_bounds h0.length
        (by simp [List.mem_of_getLast? inv.spine_last])).2
      simp [hF', Function.update_of_ne hru, inv.spine_root_deg]
    spine_root_minIdx := by
      have hru : h0.length ≠ u := Nat.ne_of_lt (inv.all_bounds h0.length
        (by simp [List.mem_of_getLast? inv.spine_last])).2
      simp [hF', Function.update_of_ne hru, inv.spine_root_minIdx]
    spine_high_props := fun t ht hne => by
      have hsu : spine[t] ≠ u := fun heq => hu_not_all (by simp [← heq, List.getElem_mem ht])
      simp [hF', Function.update_of_ne hsu, inv.spine_high_props t ht hne]
    prev_props := fun idx hidx h1 => by
      have hpu : prevLvl[idx] ≠ u :=
        fun heq => hu_not_all (by simp [← heq, inv.prev_tail_sub _ (getElem_mem_tail hidx h1)])
      have hpp := inv.prev_props idx hidx h1
      refine ⟨by simp [hF', Function.update_of_ne hpu, hpp.1],
        by simp [hF', Function.update_of_ne hpu, hpp.2.1], ?_, hpp.2.2.2⟩
      rw [hyoth _ fFirstLeaf (by decide) (by decide) (by decide),
        hptr1 _ fFirstLeaf (by decide) (by decide) hpu, hpp.2.2.1]
    newLvl_props := fun idx hidx => by
      rw [List.length_append, List.length_singleton] at hidx
      by_cases hlt : idx < j
      · rw [List.getElem_append_left hlt]
        have hbu : newLvl[idx] ≠ u := fun heq => hu_not_all (by simp [← heq, List.getElem_mem hlt])
        have hnp := inv.newLvl_props idx hlt
        refine ⟨by simp [hF', Function.update_of_ne hbu, hnp.1],
          by simp [hF', Function.update_of_ne hbu, hnp.2.1], ?_, hnp.2.2.2.1,
          by simp [hF', Function.update_of_ne hbu, hnp.2.2.2.2.1],
          fun c hc => hnp.2.2.2.2.2 c (by simpa [hF', Function.update_of_ne hbu] using hc)⟩
        rw [hyoth _ fFirstLeaf (by decide) (by decide) (by decide),
          hptr1 _ fFirstLeaf (by decide) (by decide) hbu, hnp.2.2.1]
      · have heq : idx = j := by omega
        subst heq
        have hget : (newLvl ++ [u])[newLvl.length]'(by simp) = u := by simp
        simp only [j]
        rw [hget]
        refine ⟨by simp [hF'], by simp [hF', a_next, j],
          by rw [hynode fFirstLeaf (by decide), hu_fl1, List.getElem?_eq_getElem htarget_lt],
          htarget_le, ?_,
            fun c hc => htaken_sub_old c (List.mem_reverse.mp (by simpa [hF'] using hc))⟩
        simp only [hF', Function.update_self, List.length_reverse]
        split_ifs with hj0
        · have ha1 : a_j = 3 := by simp only [a_j, j, hj0]; exact upArrow_right_one 3 (by omega)
          have ha2 : a_next = upArrow 3 (k + 1) 2 := by simp [a_next, j, hj0]
          dsimp only [span] at htaken_len
          omega
        · exact htaken_len
    newHead_spinePrev := fun w hw => by
      cases hnl : newLvl with
      | nil =>
        rw [hnl, List.nil_append, List.head?_singleton, Option.some.injEq] at hw
        subst hw
        rw [hynode fSpinePrev (by decide), hu_sp1]
      | cons nh nt =>
        rw [hnl, List.cons_append, List.head?_cons, Option.some.injEq] at hw
        subst hw
        have hnhu : nh ≠ u := fun heq => hu_not_all (by simp [← heq, hnl])
        rw [hyoth nh fSpinePrev (by decide) (by decide) (by decide),
          hptr1 nh fSpinePrev (by decide) (by decide) hnhu,
          inv.newHead_spinePrev nh (by simp [hnl])]
    topo_old := fun i hi c hc => by
      have hpu : (oldNS ++ spine)[i] ≠ u := fun heq => hu_not_all (by
        have hm := List.getElem_mem hi; simp only [List.mem_append] at hm
        rcases hm with h | h <;> simp [← heq, h])
      simp only [hF', Function.update_of_ne hpu] at hc
      exact inv.topo_old i hi c hc
    data_eq := fun a ha => by
      rw [hydat a (by omega), hdat1 a (lt_of_lt_of_le ha hu_ge)]; exact inv.data_eq a ha
    ext := by
      refine ⟨by omega, fun b hb hnb => ?_⟩
      have hbu : b ≠ u := by omega
      have hb_not_old : b ∉ oldNS := fun hm => by
        have := (inv.all_bounds b (by simp [hm])).1; omega
      have hb_not_new : b ∉ newLvl := fun hm => by
        have := (inv.all_bounds b (by simp [hm])).1; omega
      have hb_not_t : b ∉ taken := fun hm => hb_not_old (htaken_sub_old b hm)
      exact (hyheap b (by omega) hbu hb_not_t).trans
        ((hheap1 b (lt_of_lt_of_le hb hu_ge) hb_not_new hb_not_old).trans (inv.ext.2 b hb hnb)) }⟩

/-- Unpack `WP` for `buildHigherLevelsCode` into its prologue and outer `while` loop. -/
theorem wp_buildHigherLevelsCode_intro {x : State (cmpModel α) pmLayout}
    {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (h : WP (.seq (.op (.movePtr rPrevHead rRoot))
      (.seq (.op (.loadPtr rRem fLvlNext rPrevHead))
        (.loopUntil (.ptrEq rRem rNull)
          (.seq (.op (.movePtr rLeafCur rLeaf3))
          (.seq (.op (.null rCurLvlHead))
          (.seq (.op (.null rLvlTail))
          (.seq (.loopUntil (.ptrEq rRem rNull) (higherLevelNodeCode (α := α)))
          (.seq (.op (.storePtr fPar rCurLvlHead rPrevHead))
          (.seq (.op (.loadPtr rTmp fChild rPrevHead))
          (.seq (.op (.storePtr fNextSib rCurLvlHead rTmp))
          (.seq (.op (.storePtr fChild rPrevHead rCurLvlHead))
          (.seq (.op (.storePtr fSpinePrev rCurLvlHead rSpineTail))
          (.seq (.op (.movePtr rSpineTail rCurLvlHead))
          (.seq (.op (.movePtr rPrevHead rCurLvlHead))
                (.op (.loadPtr rRem fLvlNext rPrevHead)))))))))))))))) x Q) :
    WP (buildHigherLevelsCode (α := α)) x Q := h

/-- Unpack `WP` for `buildWeakTreeCode` into sequential execution of Phase 1 and Phase 2. -/
theorem wp_buildWeakTreeCode_intro {x : State (cmpModel α) pmLayout}
    {Q : State (cmpModel α) pmLayout → ℕ → Prop}
    (h : WP (.seq (buildLevel1Code (α := α)) (buildHigherLevelsCode (α := α))) x Q) :
    WP (buildWeakTreeCode (α := α)) x Q := h

/-- `buildWeakTreeCode` never writes registers outside its own working set. -/
theorem notMem_ptrDests_buildWeakTreeCode {r : Fin pmLayout.ptrRegs}
    (hr : r ≠ rNull ∧ r ≠ rRoot ∧ r ≠ rCurLeaf ∧ r ≠ rLeaf3 ∧ r ≠ rPrevHead ∧
      r ≠ rLvlTail ∧ r ≠ rRem ∧ r ≠ rCurLvlHead ∧ r ≠ rTarget ∧ r ≠ rLeafCur ∧ r ≠ rNode ∧
      r ≠ rChild ∧ r ≠ rTmp ∧ r ≠ rPrevChunk ∧ r ≠ rNewChunk ∧ r ≠ rScan ∧
      r ≠ rNonSpineHead ∧ r ≠ rNonSpineTail ∧ r ≠ rSpineTail) :
    r ∉ (buildWeakTreeCode (α := α)).ptrDests := by
  obtain ⟨hn0, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15,
    hn16, hn17, hn18, hn19⟩ := hr
  have h1 := notMem_ptrDests_buildLevel1Code (α := α)
    ⟨hn0, hn2, hn3, hn4, hn6, hn11, hn13, hn14, hn15, hn16, hn17, hn18, hn19⟩
  have hns := notMem_ptrDests_appendNonSpineCode (α := α) hn17 hn18
  simp [buildWeakTreeCode, buildHigherLevelsCode, higherLevelNodeCode, attachLevelChildCode,
    Code.ptrDests_op, Code.ptrDests_seq, Code.ptrDests_loopUntil, Op.ptrDest,
    hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn16, hn19, h1, hns]

/-- `buildWeakTreeCode` only writes pointer fields `< 9` (never `9, 10, 11`). -/
theorem notMem_ptrFieldsWritten_buildWeakTreeCode {f : Fin pmLayout.ptrFields} (hf : 9 ≤ f.1) :
    f ∉ codePtrFieldsWritten (buildWeakTreeCode (α := α)) := by
  have hne : f ≠ fPar ∧ f ≠ fChild ∧ f ≠ fNextSib ∧ f ≠ fFirstLeaf ∧ f ≠ fLvlNext ∧
      f ≠ fSpinePrev ∧ f ≠ fAux := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hf)
  obtain ⟨h0, h1, h2, h5, h6, h7, h8⟩ := hne
  have hb1 := notMem_ptrFieldsWritten_buildLevel1Code (α := α) hf
  have hns := notMem_ptrFieldsWritten_appendNonSpineCode (α := α) h8
  simp [buildWeakTreeCode, buildHigherLevelsCode, higherLevelNodeCode, attachLevelChildCode,
    h0, h1, h2, h5, h6, h7, hb1, hns]

end Phase2Proof

end Papers.arxiv_2604_24134
