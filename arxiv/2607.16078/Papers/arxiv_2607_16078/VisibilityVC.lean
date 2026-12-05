module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.VisibilityPolyTime
import Papers.arxiv_2607_16078.TreeLPTime
import Mathlib.Tactic.Linarith

/-!
# Exactness of Component Tree Minimum Vertex Cover and Cramer LP Solver

This module proves exactness of the list-based component subroutines from `VisibilityPolyTime.lean`
on any upward-closed connected subtree `S` of a BFS-rooted tree `buildRootedTree inst.graph ht`:

* **`compMinVCNat_eq_vcOpt`**: `compMinVCNat` matches `TreeLPTime.treeMinVC` and therefore equals
  `vcOpt (inducedSubgraph G S) (wQ ...)` without ever triggering the `sumWeightsNat` cap on any
  finite DP entry.
* **`solveSoldLP_eq_optRev`**: combining `compMinVCNat_eq_vcOpt` with `cramerSolveLP_eq_optRev_sold`
  (`CramerLP.lean`) and `optRev_le_sum_fixed_of_isIndepSet`, `solveSoldLP` computes the exact
  optimal revenue `optRev` for any exact sold subset `Ssold ⊆ S ∩ P` whenever
  `2 ^ (k * (k + 1)) ≤ budget` and `|Ssold| ≤ k`.

## Main definitions

* `Papers.arxiv_2607_16078.IsUpwardClosedComp`: predicate characterizing an upward-closed
  non-empty BFS-filtered connected component of a tree.

## Main results

* `Papers.arxiv_2607_16078.sumWeightsNat_eq_sum`.
* `Papers.arxiv_2607_16078.compMinVCNat_eq_vcOpt`.
* `Papers.arxiv_2607_16078.solveSoldLP_eq_optRev`.
-/

public section

namespace Papers.arxiv_2607_16078

open SimpleGraph Cslib.Complexity RootedTree
open scoped ENNReal NNReal BigOperators

section ComponentTreeExactness

/-- A BFS-filtered vertex list `compVerts = (bfsOrder inst.graph).filter pred` is an upward-closed
connected component of the BFS tree when it is non-empty and for every non-head vertex `v`, its
unique BFS-parent in `bfsOrder inst.graph` also lies in `compVerts`. -/
structure IsUpwardClosedComp (inst : StackelbergVCTreeInstance) (compVerts : List ℕ) : Prop where
  is_filter : ∃ pred : ℕ → Bool, compVerts = (bfsOrder inst.graph).filter pred
  ne_nil : compVerts ≠ []
  parent_mem : ∀ v ∈ compVerts, v ≠ compVerts.headD 0 →
    ∀ p ∈ bfsOrder inst.graph,
      (bfsOrder inst.graph).idxOf p < (bfsOrder inst.graph).idxOf v →
      inst.graph.toSimpleGraph.Adj p v → p ∈ compVerts

/-- The vertex `Finset` corresponding to a vertex list `compVerts ⊆ G.vertices`. -/
def compVertsFinset (inst : StackelbergVCTreeInstance) (compVerts : List ℕ) :
    Finset {x // x ∈ inst.graph.vertices} :=
  Finset.univ.filter fun v => v.1 ∈ compVerts

theorem mem_compVertsFinset {inst : StackelbergVCTreeInstance} {compVerts : List ℕ}
    {v : {x // x ∈ inst.graph.vertices}} :
    v ∈ compVertsFinset inst compVerts ↔ v.1 ∈ compVerts := by
  simp [compVertsFinset]

theorem sumWeightsNat_eq_sum (inst : StackelbergVCTreeInstance) :
    sumWeightsNat inst = ∑ v : {x // x ∈ inst.graph.vertices}, weightLookup inst.weights v.1 := by
  rw [sumWeightsNat_eq_list_sum, ← List.sum_toFinset _ inst.graph.nodup_distinctVertices]
  refine Finset.sum_bij (fun (a : ℕ) (ha : a ∈ inst.graph.distinctVertices.toFinset) =>
      ⟨a, Graph.mem_distinctVertices.mp (List.mem_toFinset.mp ha)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun v _ => ⟨v.1, List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr v.2), Subtype.ext rfl⟩)
    (fun _ _ => rfl)

private lemma isUpwardClosedComp_nodup {inst : StackelbergVCTreeInstance} {compVerts : List ℕ}
    (hc : IsUpwardClosedComp inst compVerts) : compVerts.Nodup := by
  obtain ⟨pred, hEq⟩ := hc.is_filter
  rw [hEq]
  exact (bfsOrder_nodup inst.graph).filter _

private lemma isUpwardClosedComp_subset_ord {inst : StackelbergVCTreeInstance} {compVerts : List ℕ}
    (hc : IsUpwardClosedComp inst compVerts) : ∀ v ∈ compVerts, v ∈ bfsOrder inst.graph := by
  intro v hv
  obtain ⟨pred, hEq⟩ := hc.is_filter
  rw [hEq, List.mem_filter] at hv
  exact hv.1

private lemma isUpwardClosedComp_head_mem {inst : StackelbergVCTreeInstance} {compVerts : List ℕ}
    (hc : IsUpwardClosedComp inst compVerts) : compVerts.headD 0 ∈ compVerts := by
  cases h : compVerts with
  | nil => exact absurd h hc.ne_nil
  | cons a rest => simp

private lemma idxOf_lt_of_mem_filter_order {l : List ℕ} (hnd : l.Nodup) (p : ℕ → Bool)
    {a b : ℕ} (ha : a ∈ l.filter p) (hb : b ∈ l.filter p) :
    (l.filter p).idxOf a < (l.filter p).idxOf b ↔ l.idxOf a < l.idxOf b := by
  induction l with
  | nil => simp at ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    by_cases hpx : p x = true
    · simp only [List.filter_cons, hpx, ↓reduceIte] at ha hb ⊢
      by_cases hax : a = x
      · subst hax
        by_cases hbx : b = a
        · subst hbx; simp
        · simp [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hbx)]
      · by_cases hbx : b = x
        · subst hbx
          simp [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hax)]
        · have ha' : a ∈ rest.filter p := by
            rcases List.mem_cons.mp ha with rfl | h
            · exact absurd rfl hax
            · exact h
          have hb' : b ∈ rest.filter p := by
            rcases List.mem_cons.mp hb with rfl | h
            · exact absurd rfl hbx
            · exact h
          simp only [List.idxOf_cons_ne _ (Ne.symm hax), List.idxOf_cons_ne _ (Ne.symm hbx),
            Nat.succ_lt_succ_iff]
          exact ih hnd.2 ha' hb'
    · have hpxF : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [List.filter_cons, hpxF, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
      have hax : a ≠ x := fun h => hnd.1 (h ▸ (List.mem_filter.mp ha).1)
      have hbx : b ≠ x := fun h => hnd.1 (h ▸ (List.mem_filter.mp hb).1)
      simp only [List.idxOf_cons_ne _ (Ne.symm hax), List.idxOf_cons_ne _ (Ne.symm hbx),
        Nat.succ_lt_succ_iff]
      exact ih hnd.2 ha hb

private lemma isUpwardClosedComp_head_idx_le {inst : StackelbergVCTreeInstance}
    {compVerts : List ℕ} (hc : IsUpwardClosedComp inst compVerts) {v : ℕ} (hv : v ∈ compVerts) :
    (bfsOrder inst.graph).idxOf (compVerts.headD 0) ≤ (bfsOrder inst.graph).idxOf v := by
  by_cases hEq : v = compVerts.headD 0
  · rw [hEq]
  · have hhead : compVerts.headD 0 ∈ compVerts := isUpwardClosedComp_head_mem hc
    have hidx0 : compVerts.idxOf (compVerts.headD 0) = 0 := by
      cases h : compVerts with
      | nil => exact absurd h hc.ne_nil
      | cons a rest => simp
    have hidxPos : 0 < compVerts.idxOf v := by
      cases h : compVerts with
      | nil => exact absurd h hc.ne_nil
      | cons a rest =>
        rw [h] at hEq
        simp only [List.headD_cons] at hEq
        rw [List.idxOf_cons_ne _ (Ne.symm hEq)]
        omega
    have hlt : compVerts.idxOf (compVerts.headD 0) < compVerts.idxOf v := by omega
    set h0 := compVerts.headD 0
    obtain ⟨pred, hfilt⟩ := hc.is_filter
    rw [hfilt] at hlt hhead hv
    exact le_of_lt ((idxOf_lt_of_mem_filter_order (bfsOrder_nodup inst.graph) pred hhead hv).mp
      hlt)

private def buildCompTreeAux (inst : StackelbergVCTreeInstance) (compVerts : List ℕ)
    (ht : isTreeBool inst.graph = true) (hc : IsUpwardClosedComp inst compVerts) :
    ℕ → {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts} →
      RootedTree {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts}
  | 0, u => .node u []
  | fuel + 1, u =>
      .node u
        (((childrenOf inst.graph (bfsOrder inst.graph) u.1.1).filter
          fun c => compVerts.contains c).pmap
          (fun c hcMem =>
            let hcVert : c ∈ inst.graph.vertices :=
              (mem_bfsOrder_of_isTreeBool ht c).mp
                (isUpwardClosedComp_subset_ord hc c hcMem)
            buildCompTreeAux inst compVerts ht hc fuel
              ⟨⟨c, hcVert⟩, mem_compVertsFinset.mpr hcMem⟩)
          (fun _ hmem => List.contains_iff_mem.mp (List.mem_filter.mp hmem).2))

private lemma buildCompTreeAux_root (inst : StackelbergVCTreeInstance) (compVerts : List ℕ)
    (ht : isTreeBool inst.graph = true) (hc : IsUpwardClosedComp inst compVerts)
    (fuel : ℕ) (u : {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts}) :
    (buildCompTreeAux inst compVerts ht hc fuel u).root = u := by
  cases fuel <;> simp [buildCompTreeAux, RootedTree.root_node]

private lemma idxOf_le_of_mem_buildCompTreeAux {inst : StackelbergVCTreeInstance}
    {compVerts : List ℕ} (ht : isTreeBool inst.graph = true)
    (hc : IsUpwardClosedComp inst compVerts) :
    ∀ (fuel : ℕ) (u w : {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts}),
      w ∈ (buildCompTreeAux inst compVerts ht hc fuel u).verts →
      (bfsOrder inst.graph).idxOf u.1.1 ≤ (bfsOrder inst.graph).idxOf w.1.1 ∧
        (w ≠ u → (bfsOrder inst.graph).idxOf u.1.1 < (bfsOrder inst.graph).idxOf w.1.1)
  | 0, u, w, hw => by
      simp only [buildCompTreeAux, RootedTree.verts_node, List.flatMap_nil, List.mem_singleton]
        at hw
      subst hw
      exact ⟨le_rfl, fun h => absurd rfl h⟩
  | fuel + 1, u, w, hw => by
      rw [buildCompTreeAux, RootedTree.verts_node, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨le_rfl, fun h => absurd rfl h⟩
      · rw [List.mem_flatMap] at hw
        obtain ⟨t, htMem, hwt⟩ := hw
        rw [List.mem_pmap] at htMem
        obtain ⟨c, hcFilt, rfl⟩ := htMem
        have hcChild := (List.mem_filter.mp hcFilt).1
        have ⟨_, hlt, _⟩ := (mem_childrenOf_iff (bfsOrder_nodup inst.graph)).mp hcChild
        have ⟨hle, _⟩ := idxOf_le_of_mem_buildCompTreeAux ht hc fuel _ w hwt
        exact ⟨le_of_lt (lt_of_lt_of_le hlt hle), fun _ => lt_of_lt_of_le hlt hle⟩

private lemma mem_buildRootedTreeAux_of_mem_buildCompTreeAux {inst : StackelbergVCTreeInstance}
    {compVerts : List ℕ} (ht : isTreeBool inst.graph = true)
    (hc : IsUpwardClosedComp inst compVerts) :
    ∀ (fuel : ℕ)
      (u w : {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts}),
      w ∈ (buildCompTreeAux inst compVerts ht hc fuel u).verts →
      w.1 ∈ (buildRootedTreeAux inst.graph (bfsOrder inst.graph)
        (fun v hv => (mem_bfsOrder_of_isTreeBool ht v).mp hv) fuel u.1).verts
  | 0, u, w, hw => by
      simp only [buildCompTreeAux, RootedTree.verts_node, List.flatMap_nil, List.mem_singleton]
        at hw
      subst hw
      have hrt := RootedTree.root_mem_verts
        (buildRootedTreeAux inst.graph (bfsOrder inst.graph)
          (fun v hv => (mem_bfsOrder_of_isTreeBool ht v).mp hv) 0 w.1)
      rwa [buildRootedTreeAux_root] at hrt
  | fuel + 1, u, w, hw => by
      rw [buildCompTreeAux, RootedTree.verts_node, List.mem_cons] at hw
      rw [buildRootedTreeAux_succ, RootedTree.verts_node, List.mem_cons]
      rcases hw with rfl | hw
      · exact Or.inl rfl
      · right
        rw [List.mem_flatMap] at hw ⊢
        obtain ⟨t, htMem, hwt⟩ := hw
        rw [List.mem_pmap] at htMem
        obtain ⟨c, hcFilt, rfl⟩ := htMem
        have hcChild := (List.mem_filter.mp hcFilt).1
        exact ⟨_, List.mem_pmap.mpr ⟨c, hcChild, rfl⟩,
          mem_buildRootedTreeAux_of_mem_buildCompTreeAux ht hc fuel _ w hwt⟩

private lemma exists_parent_in_buildRootedTreeAux {G : Graph} {ord : List ℕ}
    (hnd : ord.Nodup) (hsub : ∀ v ∈ ord, v ∈ G.vertices) :
    ∀ (fuel : ℕ) (u w : {v // v ∈ G.vertices}),
      u.1 ∈ ord → ord.length - ord.idxOf u.1 ≤ fuel →
      w ∈ (buildRootedTreeAux G ord hsub fuel u).verts → w ≠ u →
      ∃ p ∈ ord, ord.idxOf p < ord.idxOf w.1 ∧ G.toSimpleGraph.Adj p w.1
  | 0, u, _, hu, hfuel, _, _ => by
      have := List.idxOf_lt_length_of_mem hu; omega
  | fuel + 1, u, w, hu, hfuel, hw, hne => by
      rw [buildRootedTreeAux_succ, RootedTree.verts_node, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact absurd rfl hne
      · rw [List.mem_flatMap] at hw
        obtain ⟨t, htMem, hwt⟩ := hw
        rw [List.mem_pmap] at htMem
        obtain ⟨c, hcChild, rfl⟩ := htMem
        have ⟨hcOrd, hlt, hadj⟩ := (mem_childrenOf_iff hnd).mp hcChild
        by_cases hwc : w = ⟨c, hsub c (childrenOf_subset_ord G ord u.1 c hcChild)⟩
        · subst hwc
          exact ⟨u.1, hu, hlt, hadj⟩
        · exact exists_parent_in_buildRootedTreeAux hnd hsub fuel _ w hcOrd
            (by dsimp only; omega) hwt hwc

private lemma nodup_buildCompTreeAux_verts {inst : StackelbergVCTreeInstance}
    {compVerts : List ℕ} (ht : isTreeBool inst.graph = true)
    (hc : IsUpwardClosedComp inst compVerts) :
    ∀ (fuel : ℕ)
      (u : {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts}),
      (buildCompTreeAux inst compVerts ht hc fuel u).verts.Nodup
  | 0, u => by simp [buildCompTreeAux, RootedTree.verts_node]
  | fuel + 1, u => by
      let hsub : ∀ v ∈ bfsOrder inst.graph, v ∈ inst.graph.vertices :=
        fun v hv => (mem_bfsOrder_of_isTreeBool ht v).mp hv
      have hndR := nodup_buildRootedTreeAux_verts ht hsub (fuel + 1) u.1
        (isUpwardClosedComp_subset_ord hc u.1.1 (mem_compVertsFinset.mp u.2))
      rw [buildRootedTreeAux_succ, RootedTree.verts_node, List.nodup_cons, List.nodup_flatMap]
        at hndR
      rw [buildCompTreeAux, RootedTree.verts_node, List.nodup_cons]
      constructor
      · intro huMem
        rw [List.mem_flatMap] at huMem
        obtain ⟨t, htMem, hut⟩ := huMem
        rw [List.mem_pmap] at htMem
        obtain ⟨c, hcFilt, rfl⟩ := htMem
        have hcChild := (List.mem_filter.mp hcFilt).1
        have huInR := mem_buildRootedTreeAux_of_mem_buildCompTreeAux ht hc fuel _ u hut
        exact hndR.1 (List.mem_flatMap.mpr ⟨_, List.mem_pmap.mpr ⟨c, hcChild, rfl⟩, huInR⟩)
      · rw [List.nodup_flatMap]
        refine ⟨fun t htMem => ?_, ?_⟩
        · rw [List.mem_pmap] at htMem
          obtain ⟨c, hcFilt, rfl⟩ := htMem
          exact nodup_buildCompTreeAux_verts ht hc fuel _
        · rw [List.pairwise_pmap]
          have hpwR := hndR.2.2
          rw [List.pairwise_pmap] at hpwR
          have hpwF := hpwR.filter (fun c => compVerts.contains c)
          refine List.Pairwise.imp_of_mem (fun {c₁ c₂} hc₁ hc₂ hrel => ?_) hpwF
          intro _ _ w hw₁ hw₂
          have h1 := mem_buildRootedTreeAux_of_mem_buildCompTreeAux ht hc fuel _ w hw₁
          have h2 := mem_buildRootedTreeAux_of_mem_buildCompTreeAux ht hc fuel _ w hw₂
          exact hrel (hsub c₁ (childrenOf_subset_ord _ _ _ c₁ (List.mem_filter.mp hc₁).1))
            (hsub c₂ (childrenOf_subset_ord _ _ _ c₂ (List.mem_filter.mp hc₂).1)) h1 h2

private lemma mem_buildCompTreeAux_verts_all {inst : StackelbergVCTreeInstance}
    {compVerts : List ℕ} (ht : isTreeBool inst.graph = true)
    (hc : IsUpwardClosedComp inst compVerts) :
    let r0 : {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts} :=
      ⟨⟨compVerts.headD 0, (mem_bfsOrder_of_isTreeBool ht _).mp
        (isUpwardClosedComp_subset_ord hc _ (isUpwardClosedComp_head_mem hc))⟩,
        mem_compVertsFinset.mpr (isUpwardClosedComp_head_mem hc)⟩
    ∀ (k : ℕ) (w : {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts}),
      (bfsOrder inst.graph).idxOf w.1.1 ≤ k →
      ∀ fuel, k - (bfsOrder inst.graph).idxOf r0.1.1 ≤ fuel →
        w ∈ (buildCompTreeAux inst compVerts ht hc fuel r0).verts := by
  intro r0 k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w hwk fuel hfuel
    by_cases hwr : w = r0
    · subst hwr
      exact RootedTree.root_mem_verts _ |> fun h => by
        rwa [buildCompTreeAux_root] at h
    · have hwNe : w.1.1 ≠ compVerts.headD 0 := fun h => hwr (Subtype.ext (Subtype.ext h))
      have hwOrd : w.1.1 ∈ bfsOrder inst.graph :=
        isUpwardClosedComp_subset_ord hc w.1.1 (mem_compVertsFinset.mp w.2)
      have hheadLe : (bfsOrder inst.graph).idxOf r0.1.1 ≤ (bfsOrder inst.graph).idxOf w.1.1 :=
        isUpwardClosedComp_head_idx_le hc (mem_compVertsFinset.mp w.2)
      have hheadLt : (bfsOrder inst.graph).idxOf r0.1.1 < (bfsOrder inst.graph).idxOf w.1.1 := by
        have hneIdx : (bfsOrder inst.graph).idxOf r0.1.1 ≠ (bfsOrder inst.graph).idxOf w.1.1 := by
          intro hEq
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem
            (isUpwardClosedComp_subset_ord hc r0.1.1 (mem_compVertsFinset.mp r0.2)))
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hwOrd)
          have hgetEq : (bfsOrder inst.graph)[(bfsOrder inst.graph).idxOf r0.1.1]'(
              List.idxOf_lt_length_of_mem
                (isUpwardClosedComp_subset_ord hc r0.1.1 (mem_compVertsFinset.mp r0.2))) =
              (bfsOrder inst.graph)[(bfsOrder inst.graph).idxOf w.1.1]'(
                List.idxOf_lt_length_of_mem hwOrd) := by
            simp only [hEq]
          rw [h1, h2] at hgetEq
          exact hwNe hgetEq.symm
        omega
      have hpos : 0 < (bfsOrder inst.graph).idxOf w.1.1 := by omega
      have hRT := buildRootedTree_isRootingOf inst.graph ht
      have hwTree : w.1 ∈ (buildRootedTree inst.graph ht).verts := hRT.mem_all w.1
      rw [buildRootedTree_eq inst.graph ht] at hwTree
      have hwNeTreeRoot : w.1 ≠
          ⟨(bfsOrder inst.graph).head (bfsOrder_ne_nil_of_isTreeBool ht),
            (mem_bfsOrder_of_isTreeBool ht _).mp (List.head_mem _)⟩ := by
        intro hEq
        have hval : w.1.1 = (bfsOrder inst.graph).head (bfsOrder_ne_nil_of_isTreeBool ht) :=
          congrArg Subtype.val hEq
        have hidx0 : (bfsOrder inst.graph).idxOf w.1.1 = 0 := by
          have hposLen : 0 < (bfsOrder inst.graph).length :=
            List.length_pos_of_ne_nil (bfsOrder_ne_nil_of_isTreeBool ht)
          have h0 : (bfsOrder inst.graph)[0]'hposLen =
              (bfsOrder inst.graph).head (bfsOrder_ne_nil_of_isTreeBool ht) :=
            (List.head_eq_getElem _).symm
          rw [hval, ← h0]
          exact List.Nodup.idxOf_getElem (bfsOrder_nodup inst.graph) 0 hposLen
        omega
      have hrOrd : (bfsOrder inst.graph).head (bfsOrder_ne_nil_of_isTreeBool ht) ∈
          bfsOrder inst.graph := List.head_mem _
      obtain ⟨p, hpOrd, hpLt, hpAdj⟩ :=
        exists_parent_in_buildRootedTreeAux (bfsOrder_nodup inst.graph) _ _ _ w.1 hrOrd (by omega)
          hwTree hwNeTreeRoot
      have hpComp : p ∈ compVerts :=
        hc.parent_mem w.1.1 (mem_compVertsFinset.mp w.2) hwNe p hpOrd hpLt hpAdj
      let pNode : {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts} :=
        ⟨⟨p, (mem_bfsOrder_of_isTreeBool ht p).mp hpOrd⟩, mem_compVertsFinset.mpr hpComp⟩
      have hchild : w.1.1 ∈ (childrenOf inst.graph (bfsOrder inst.graph) p).filter
          fun c => compVerts.contains c := by
        rw [List.mem_filter]
        exact ⟨(mem_childrenOf_iff (bfsOrder_nodup inst.graph)).mpr ⟨hwOrd, hpLt, hpAdj⟩,
          List.contains_iff_mem.mpr (mem_compVertsFinset.mp w.2)⟩
      -- Show `pNode` is in `buildCompTreeAux` with fuel `fuel` and enough remaining fuel for `w`.
      have hstep : ∀ (f : ℕ)
          (u : {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts}),
          (bfsOrder inst.graph).idxOf w.1.1 - (bfsOrder inst.graph).idxOf u.1.1 ≤ f →
          pNode ∈ (buildCompTreeAux inst compVerts ht hc f u).verts →
          w ∈ (buildCompTreeAux inst compVerts ht hc f u).verts := by
        intro f
        induction f with
        | zero =>
          intro u hfu hpIn
          have ⟨hle, _⟩ := idxOf_le_of_mem_buildCompTreeAux ht hc 0 u pNode hpIn
          dsimp only [pNode] at hle
          omega
        | succ f ihf =>
          intro u hfu hpIn
          rw [buildCompTreeAux, RootedTree.verts_node, List.mem_cons] at hpIn ⊢
          rcases hpIn with rfl | hpSub
          · right
            rw [List.mem_flatMap]
            refine ⟨buildCompTreeAux inst compVerts ht hc f w,
              List.mem_pmap.mpr ⟨w.1.1, hchild, rfl⟩, ?_⟩
            have hrt := RootedTree.root_mem_verts (buildCompTreeAux inst compVerts ht hc f w)
            rwa [buildCompTreeAux_root] at hrt
          · right
            rw [List.mem_flatMap] at hpSub ⊢
            obtain ⟨t, htMem, hpt⟩ := hpSub
            rw [List.mem_pmap] at htMem
            obtain ⟨c, hcFilt, rfl⟩ := htMem
            have ⟨_, hucLt, _⟩ := (mem_childrenOf_iff (bfsOrder_nodup inst.graph)).mp
              (List.mem_filter.mp hcFilt).1
            have hrem : (bfsOrder inst.graph).idxOf w.1.1 - (bfsOrder inst.graph).idxOf c ≤ f := by
              omega
            exact ⟨_, List.mem_pmap.mpr ⟨c, hcFilt, rfl⟩, ihf _ hrem hpt⟩
      have hpIn := ih ((bfsOrder inst.graph).idxOf p) (by omega) pNode le_rfl fuel (by omega)
      exact hstep fuel r0 (by omega) hpIn

private lemma adjRel_symm_aux {V : Type*} :
    ∀ {t : RootedTree V} {a b : V}, t.AdjRel a b → t.AdjRel b a := by
  intro t
  induction t using RootedTree.recOn' with
  | h r cs ih =>
    intro a b hab
    rw [RootedTree.adjRel_node_iff] at hab ⊢
    rcases hab with ⟨d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨d, hd, hs⟩
    · exact Or.inl ⟨d, hd, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨d, hd, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨d, hd, ih d hd hs⟩

private lemma adjRel_buildCompTreeAux_iff {inst : StackelbergVCTreeInstance}
    {compVerts : List ℕ} (ht : isTreeBool inst.graph = true)
    (hc : IsUpwardClosedComp inst compVerts) :
    let r0 : {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts} :=
      ⟨⟨compVerts.headD 0, (mem_bfsOrder_of_isTreeBool ht _).mp
        (isUpwardClosedComp_subset_ord hc _ (isUpwardClosedComp_head_mem hc))⟩,
        mem_compVertsFinset.mpr (isUpwardClosedComp_head_mem hc)⟩
    let t := buildCompTreeAux inst compVerts ht hc (bfsOrder inst.graph).length r0
    ∀ a b, t.AdjRel a b ↔
      (inducedSubgraph inst.graph.induced (compVertsFinset inst compVerts)).Adj a b := by
  intro r0 t a b
  have hDir : ∀ (fuel : ℕ)
      (u : {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts})
      (x y : {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts}),
      (buildCompTreeAux inst compVerts ht hc fuel u).AdjRel x y →
      inst.graph.toSimpleGraph.Adj x.1.1 y.1.1 := by
    intro fuel
    induction fuel with
    | zero =>
      intro u x y h
      simp [buildCompTreeAux, RootedTree.adjRel_node_iff] at h
    | succ fuel ih =>
      intro u x y h
      rw [buildCompTreeAux, RootedTree.adjRel_node_iff] at h
      rcases h with ⟨d, hd, hxy⟩ | ⟨d, hd, hsub⟩
      · rw [List.mem_pmap] at hd
        obtain ⟨c, hcFilt, rfl⟩ := hd
        have ⟨_, _, hadj⟩ := (mem_childrenOf_iff (bfsOrder_nodup inst.graph)).mp
          (List.mem_filter.mp hcFilt).1
        rw [buildCompTreeAux_root] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
      · rw [List.mem_pmap] at hd
        obtain ⟨c, hcFilt, rfl⟩ := hd
        exact ih _ x y hsub
  have hRev : ∀ (fuel : ℕ)
      (u : {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts})
      (p c : {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts}),
      (bfsOrder inst.graph).idxOf c.1.1 - (bfsOrder inst.graph).idxOf u.1.1 ≤ fuel →
      p ∈ (buildCompTreeAux inst compVerts ht hc fuel u).verts →
      (bfsOrder inst.graph).idxOf p.1.1 < (bfsOrder inst.graph).idxOf c.1.1 →
      inst.graph.toSimpleGraph.Adj p.1.1 c.1.1 →
      (buildCompTreeAux inst compVerts ht hc fuel u).AdjRel p c := by
    intro fuel
    induction fuel with
    | zero =>
      intro u p c hf hpIn hlt _
      have ⟨hle, _⟩ := idxOf_le_of_mem_buildCompTreeAux ht hc 0 u p hpIn
      omega
    | succ fuel ih =>
      intro u p c hf hpIn hlt hadj
      rw [buildCompTreeAux, RootedTree.verts_node, List.mem_cons] at hpIn
      rw [buildCompTreeAux, RootedTree.adjRel_node_iff]
      rcases hpIn with rfl | hpSub
      · left
        have hcFilt : c.1.1 ∈ (childrenOf inst.graph (bfsOrder inst.graph) p.1.1).filter
            fun x => compVerts.contains x := by
          rw [List.mem_filter]
          exact ⟨(mem_childrenOf_iff (bfsOrder_nodup inst.graph)).mpr
            ⟨isUpwardClosedComp_subset_ord hc c.1.1 (mem_compVertsFinset.mp c.2), hlt, hadj⟩,
            List.contains_iff_mem.mpr (mem_compVertsFinset.mp c.2)⟩
        refine ⟨buildCompTreeAux inst compVerts ht hc fuel c,
          List.mem_pmap.mpr ⟨c.1.1, hcFilt, rfl⟩, Or.inl ⟨rfl, (buildCompTreeAux_root ..).symm⟩⟩
      · right
        rw [List.mem_flatMap] at hpSub
        obtain ⟨d, hdMem, hpd⟩ := hpSub
        rw [List.mem_pmap] at hdMem
        obtain ⟨x, hxFilt, rfl⟩ := hdMem
        have ⟨_, huxLt, _⟩ := (mem_childrenOf_iff (bfsOrder_nodup inst.graph)).mp
          (List.mem_filter.mp hxFilt).1
        have hrem : (bfsOrder inst.graph).idxOf c.1.1 - (bfsOrder inst.graph).idxOf x ≤ fuel := by
          omega
        exact ⟨_, List.mem_pmap.mpr ⟨x, hxFilt, rfl⟩, ih _ p c hrem hpd hlt hadj⟩
  constructor
  · intro h
    exact Graph.induced_adj.mpr (hDir _ r0 a b h)
  · intro h
    have hadj : inst.graph.toSimpleGraph.Adj a.1.1 b.1.1 := Graph.induced_adj.mp h
    have haOrd := isUpwardClosedComp_subset_ord hc a.1.1 (mem_compVertsFinset.mp a.2)
    have hbOrd := isUpwardClosedComp_subset_ord hc b.1.1 (mem_compVertsFinset.mp b.2)
    have haLt : (bfsOrder inst.graph).idxOf a.1.1 < (bfsOrder inst.graph).length :=
      List.idxOf_lt_length_of_mem haOrd
    have hbLt : (bfsOrder inst.graph).idxOf b.1.1 < (bfsOrder inst.graph).length :=
      List.idxOf_lt_length_of_mem hbOrd
    have haIn : a ∈ t.verts :=
      mem_buildCompTreeAux_verts_all ht hc _ a le_rfl _ (by omega)
    have hbIn : b ∈ t.verts :=
      mem_buildCompTreeAux_verts_all ht hc _ b le_rfl _ (by omega)
    have hne : (bfsOrder inst.graph).idxOf a.1.1 ≠ (bfsOrder inst.graph).idxOf b.1.1 := by
      intro hEq
      have h1 := List.getElem_idxOf haLt
      have h2 := List.getElem_idxOf hbLt
      have hgetEq : (bfsOrder inst.graph)[(bfsOrder inst.graph).idxOf a.1.1]'haLt =
          (bfsOrder inst.graph)[(bfsOrder inst.graph).idxOf b.1.1]'hbLt := by simp only [hEq]
      rw [h1, h2] at hgetEq
      exact hadj.ne hgetEq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hRev _ r0 a b (by omega) haIn hlt hadj
    · exact adjRel_symm_aux (hRev _ r0 b a (by omega) hbIn hgt hadj.symm)

private lemma buildCompTree_isRootingOf {inst : StackelbergVCTreeInstance}
    {compVerts : List ℕ} (ht : isTreeBool inst.graph = true)
    (hc : IsUpwardClosedComp inst compVerts) :
    let r0 : {v : {x // x ∈ inst.graph.vertices} // v ∈ compVertsFinset inst compVerts} :=
      ⟨⟨compVerts.headD 0, (mem_bfsOrder_of_isTreeBool ht _).mp
        (isUpwardClosedComp_subset_ord hc _ (isUpwardClosedComp_head_mem hc))⟩,
        mem_compVertsFinset.mpr (isUpwardClosedComp_head_mem hc)⟩
    (buildCompTreeAux inst compVerts ht hc (bfsOrder inst.graph).length r0).IsRootingOf
      (inducedSubgraph inst.graph.induced (compVertsFinset inst compVerts)) := by
  intro r0
  refine ⟨nodup_buildCompTreeAux_verts ht hc _ r0, fun w => ?_, adjRel_buildCompTreeAux_iff ht hc⟩
  have hwOrd := isUpwardClosedComp_subset_ord hc w.1.1 (mem_compVertsFinset.mp w.2)
  have hwLt := List.idxOf_lt_length_of_mem hwOrd
  exact mem_buildCompTreeAux_verts_all ht hc _ w le_rfl _ (by omega)

/-! ### Matching `compMinVCNat` to `TreeLPTime.treeMinVC` -/

private def optNatToENN : Option ℕ → ℝ≥0∞
  | some n => (n : ℝ≥0∞)
  | none => ⊤

private lemma optNatToENN_optMinNat (a b : Option ℕ) :
    optNatToENN (optMinNat a b) = min (optNatToENN a) (optNatToENN b) := by
  cases a with
  | none => simp [optMinNat_none_left, optNatToENN]
  | some x =>
    cases b with
    | none => simp [optMinNat_none_right, optNatToENN]
    | some y =>
      simp only [optMinNat_some, optNatToENN]
      rcases le_total x y with h | h
      · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
      · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]

private lemma optNatToENN_optAddCapNat {cap : ℕ} {a b : Option ℕ}
    (hle : ∀ x y, a = some x → b = some y → x + y ≤ cap) :
    optNatToENN (optAddCapNat cap a b) = optNatToENN a + optNatToENN b := by
  cases a with
  | none => simp [optAddCapNat_none_left, optNatToENN]
  | some x =>
    cases b with
    | none => simp [optAddCapNat_none_right, optNatToENN]
    | some y =>
      have hxy : x + y ≤ cap := hle x y rfl rfl
      simp [optAddCapNat_some, Nat.min_eq_right hxy, optNatToENN]

private def vcRec {V : Type*} (c : V → ℝ≥0∞) : RootedTree V → ℝ≥0∞ × ℝ≥0∞
  | .node r cs =>
      (c r + (cs.map fun d => min (vcRec c d).1 (vcRec c d).2).sum,
       (cs.map fun d => (vcRec c d).1).sum)

private lemma vcRec_node {V : Type*} (c : V → ℝ≥0∞) (r : V) (cs : List (RootedTree V)) :
    vcRec c (.node r cs) =
      (c r + (cs.map fun d => min (vcRec c d).1 (vcRec c d).2).sum,
       (cs.map fun d => (vcRec c d).1).sum) := by
  rw [vcRec]

private lemma vcRec_correct {V : Type*} {T : SimpleGraph V} {t : RootedTree V}
    (ht : t.IsRootingOf T) (c : V → ℝ≥0∞) :
    min (vcRec c t).1 (vcRec c t).2 = vcOpt T c := by
  classical
  have hFinV : Finite V :=
    Finite.of_surjective (fun i : Fin t.verts.length => t.verts.get i) fun v =>
      List.mem_iff_get.mp (ht.mem_all v)
  have hDisjPair : ∀ {l : List (RootedTree V)},
      (l.flatMap RootedTree.verts).Nodup →
      ∀ (s : RootedTree V) (rest : List (RootedTree V)), l = s :: rest →
        Disjoint s.verts.toFinset (rest.flatMap RootedTree.verts).toFinset := by
    intro l hnd s rest hEq
    subst hEq
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hnd.2.2 x (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl
  -- (1) Lower bound: for every vertex cover `X` of `t`, `vcRec c t ≤ vcWeight c (X ∩ t.verts)`.
  have hLB : ∀ (s : RootedTree V), s.verts.Nodup →
      ∀ (X : Finset V), (∀ a b, s.AdjRel a b → a ∈ X ∨ b ∈ X) →
        (if s.root ∈ X then (vcRec c s).1 else (vcRec c s).2) ≤
          ∑ v ∈ X ∩ s.verts.toFinset, c v := by
    refine RootedTree.recOn' (fun r cs ih => ?_)
    intro hnd X hcov
    rw [RootedTree.verts_node, List.nodup_cons] at hnd
    have hsumChildren : ∀ (l : List (RootedTree V)),
        (l.flatMap RootedTree.verts).Nodup →
        (∀ d ∈ l, d ∈ cs) →
        (l.map fun d => if d.root ∈ X then (vcRec c d).1 else (vcRec c d).2).sum ≤
          ∑ v ∈ X ∩ (l.flatMap RootedTree.verts).toFinset, c v := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons d rest ihL =>
        intro hndL hl
        have hdisj := hDisjPair hndL d rest rfl
        rw [List.flatMap_cons, List.nodup_append] at hndL
        have hdIn : d ∈ cs := hl d List.mem_cons_self
        have hdCov : ∀ a b, d.AdjRel a b → a ∈ X ∨ b ∈ X := fun a b hab =>
          hcov a b ((RootedTree.adjRel_node_iff r cs a b).mpr (Or.inr ⟨d, hdIn, hab⟩))
        have h1 := ih d hdIn hndL.1 X hdCov
        have h2 := ihL hndL.2.1 (fun e he => hl e (List.mem_cons_of_mem _ he))
        rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.toFinset_append,
          Finset.inter_union_distrib_left,
          Finset.sum_union (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]
        exact add_le_add h1 h2
    have hflatSum := hsumChildren cs hnd.2 (fun _ h => h)
    have hsplitVerts : (X ∩ (r :: cs.flatMap RootedTree.verts).toFinset) =
        (if r ∈ X then insert r (X ∩ (cs.flatMap RootedTree.verts).toFinset)
         else X ∩ (cs.flatMap RootedTree.verts).toFinset) := by
      ext v
      by_cases hrX : r ∈ X <;> simp [hrX, List.toFinset_cons]
    have hrNotFlat : r ∉ X ∩ (cs.flatMap RootedTree.verts).toFinset := fun h =>
      hnd.1 (List.mem_toFinset.mp (Finset.mem_inter.mp h).2)
    rw [RootedTree.root_node, RootedTree.verts_node, vcRec_node, hsplitVerts]
    by_cases hrX : r ∈ X
    · simp only [hrX, ↓reduceIte, Finset.sum_insert hrNotFlat]
      refine add_le_add le_rfl (le_trans ?_ hflatSum)
      have hle : ∀ (l : List (RootedTree V)),
          (l.map fun d => min (vcRec c d).1 (vcRec c d).2).sum ≤
            (l.map fun d => if d.root ∈ X then (vcRec c d).1 else (vcRec c d).2).sum := by
        intro l; induction l with
        | nil => simp
        | cons d rest ihM =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          refine add_le_add ?_ ihM
          split_ifs
          · exact min_le_left _ _
          · exact min_le_right _ _
      exact hle cs
    · simp only [hrX, ↓reduceIte]
      refine le_trans ?_ hflatSum
      have hrootIn : ∀ d ∈ cs, d.root ∈ X := fun d hd => by
        rcases hcov r d.root ((RootedTree.adjRel_node_iff r cs r d.root).mpr
          (Or.inl ⟨d, hd, Or.inl ⟨rfl, rfl⟩⟩)) with h | h
        · exact absurd h hrX
        · exact h
      have heq : (cs.map fun d => (vcRec c d).1) =
          cs.map fun d => if d.root ∈ X then (vcRec c d).1 else (vcRec c d).2 :=
        List.map_congr_left fun d hd => by simp [hrootIn d hd]
      rw [heq]
  -- (2) Upper bound: construct vertex covers achieving `(vcRec c s).1` and `(vcRec c s).2`.
  have hUB : ∀ (s : RootedTree V), s.verts.Nodup →
      (∃ X₁ : Finset V, X₁ ⊆ s.verts.toFinset ∧ (∀ a b, s.AdjRel a b → a ∈ X₁ ∨ b ∈ X₁) ∧
        s.root ∈ X₁ ∧ ∑ v ∈ X₁, c v = (vcRec c s).1) ∧
      (∃ X₂ : Finset V, X₂ ⊆ s.verts.toFinset ∧ (∀ a b, s.AdjRel a b → a ∈ X₂ ∨ b ∈ X₂) ∧
        s.root ∉ X₂ ∧ ∑ v ∈ X₂, c v = (vcRec c s).2) := by
    refine RootedTree.recOn' (fun r cs ih => ?_)
    intro hnd
    rw [RootedTree.verts_node, List.nodup_cons] at hnd
    have hchildren : ∀ (l : List (RootedTree V)),
        (l.flatMap RootedTree.verts).Nodup → (∀ d ∈ l, d ∈ cs) →
        (∃ Y : Finset V, Y ⊆ (l.flatMap RootedTree.verts).toFinset ∧
          (∀ d ∈ l, ∀ a b, d.AdjRel a b → a ∈ Y ∨ b ∈ Y) ∧
          ∑ v ∈ Y, c v = (l.map fun d => min (vcRec c d).1 (vcRec c d).2).sum) ∧
        (∃ Z : Finset V, Z ⊆ (l.flatMap RootedTree.verts).toFinset ∧
          (∀ d ∈ l, d.root ∈ Z ∧ ∀ a b, d.AdjRel a b → a ∈ Z ∨ b ∈ Z) ∧
          ∑ v ∈ Z, c v = (l.map fun d => (vcRec c d).1).sum) := by
      intro l
      induction l with
      | nil =>
        intro _ _
        exact ⟨⟨∅, Finset.empty_subset _, fun _ h => by simp at h, by simp⟩,
               ⟨∅, Finset.empty_subset _, fun _ h => by simp at h, by simp⟩⟩
      | cons d rest ihL =>
        intro hndL hl
        have hdisj := hDisjPair hndL d rest rfl
        rw [List.flatMap_cons, List.nodup_append] at hndL
        obtain ⟨⟨Xd1, hXd1Sub, hXd1Cov, hXd1Rt, hXd1W⟩, ⟨Xd2, hXd2Sub, hXd2Cov, _, hXd2W⟩⟩ :=
          ih d (hl d List.mem_cons_self) hndL.1
        obtain ⟨⟨Yr, hYrSub, hYrCov, hYrW⟩, ⟨Zr, hZrSub, hZrCov, hZrW⟩⟩ :=
          ihL hndL.2.1 (fun e he => hl e (List.mem_cons_of_mem _ he))
        constructor
        · by_cases hle : (vcRec c d).1 ≤ (vcRec c d).2
          · refine ⟨Xd1 ∪ Yr, ?_, fun e he a b hab => ?_, ?_⟩
            · rw [List.flatMap_cons, List.toFinset_append]
              exact Finset.union_subset_union hXd1Sub hYrSub
            · rcases List.mem_cons.mp he with rfl | heR
              · exact (hXd1Cov a b hab).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
              · exact (hYrCov e heR a b hab).imp (Finset.mem_union_right _)
                  (Finset.mem_union_right _)
            · rw [Finset.sum_union (hdisj.mono hXd1Sub hYrSub), hXd1W, hYrW, List.map_cons,
                List.sum_cons, min_eq_left hle]
          · refine ⟨Xd2 ∪ Yr, ?_, fun e he a b hab => ?_, ?_⟩
            · rw [List.flatMap_cons, List.toFinset_append]
              exact Finset.union_subset_union hXd2Sub hYrSub
            · rcases List.mem_cons.mp he with rfl | heR
              · exact (hXd2Cov a b hab).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
              · exact (hYrCov e heR a b hab).imp (Finset.mem_union_right _)
                  (Finset.mem_union_right _)
            · rw [Finset.sum_union (hdisj.mono hXd2Sub hYrSub), hXd2W, hYrW, List.map_cons,
                List.sum_cons, min_eq_right (le_of_not_ge hle)]
        · refine ⟨Xd1 ∪ Zr, ?_, fun e he => ?_, ?_⟩
          · rw [List.flatMap_cons, List.toFinset_append]
            exact Finset.union_subset_union hXd1Sub hZrSub
          · rcases List.mem_cons.mp he with rfl | heR
            · exact ⟨Finset.mem_union_left _ hXd1Rt, fun a b hab =>
                (hXd1Cov a b hab).imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
            · exact ⟨Finset.mem_union_right _ (hZrCov e heR).1, fun a b hab =>
                ((hZrCov e heR).2 a b hab).imp (Finset.mem_union_right _)
                  (Finset.mem_union_right _)⟩
          · rw [Finset.sum_union (hdisj.mono hXd1Sub hZrSub), hXd1W, hZrW, List.map_cons,
              List.sum_cons]
    obtain ⟨⟨Y, hYSub, hYCov, hYW⟩, ⟨Z, hZSub, hZCov, hZW⟩⟩ :=
      hchildren cs hnd.2 (fun _ h => h)
    have hrNotY : r ∉ Y := fun h => hnd.1 (List.mem_toFinset.mp (hYSub h))
    have hrNotZ : r ∉ Z := fun h => hnd.1 (List.mem_toFinset.mp (hZSub h))
    rw [RootedTree.root_node, RootedTree.verts_node, vcRec_node]
    refine ⟨⟨insert r Y, ?_, fun a b hab => ?_, Finset.mem_insert_self r Y, ?_⟩,
            ⟨Z, ?_, fun a b hab => ?_, hrNotZ, hZW⟩⟩
    · rw [List.toFinset_cons]; exact Finset.insert_subset_insert r hYSub
    · rw [RootedTree.adjRel_node_iff] at hab
      rcases hab with ⟨d, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨d, hd, hs⟩
      · exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inr (Finset.mem_insert_self _ _)
      · exact (hYCov d hd a b hs).imp (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)
    · rw [Finset.sum_insert hrNotY, hYW]
    · rw [List.toFinset_cons]; exact hZSub.trans (Finset.subset_insert _ _)
    · rw [RootedTree.adjRel_node_iff] at hab
      rcases hab with ⟨d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨d, hd, hs⟩
      · exact Or.inr (hZCov d hd).1
      · exact Or.inl (hZCov d hd).1
      · exact (hZCov d hd).2 a b hs
  -- Combine lower and upper bounds.
  obtain ⟨⟨X₁, _, hX₁Cov, _, hX₁W⟩, ⟨X₂, _, hX₂Cov, _, hX₂W⟩⟩ := hUB t ht.nodup
  apply le_antisymm
  · obtain ⟨X, hX⟩ := exists_isMinVertexCover T c
    rw [← hX.vcWeight_eq_vcOpt, vcWeight_eq_sum]
    have hXcov : ∀ a b, t.AdjRel a b → a ∈ X ∨ b ∈ X := fun a b hab =>
      hX.isCover ((ht.adj_iff a b).mp hab)
    have hXinter : X ∩ t.verts.toFinset = X := by
      ext v; simp [ht.mem_all v]
    have h1 := hLB t ht.nodup X hXcov
    rw [hXinter] at h1
    by_cases hrt : t.root ∈ X
    · simp only [hrt, ↓reduceIte] at h1; exact (min_le_left _ _).trans h1
    · simp only [hrt, ↓reduceIte] at h1; exact (min_le_right _ _).trans h1
  · refine le_min ?_ ?_
    · rw [← hX₁W, ← vcWeight_eq_sum]
      exact vcOpt_le_of_isVertexCover fun {a b} hab => hX₁Cov a b ((ht.adj_iff a b).mpr hab)
    · rw [← hX₂W, ← vcWeight_eq_sum]
      exact vcOpt_le_of_isVertexCover fun {a b} hab => hX₂Cov a b ((ht.adj_iff a b).mpr hab)

private lemma vcRec_nat_bound {V : Type*} (w : V → ℕ) (c : V → ℝ≥0∞)
    (hc : ∀ v, c v = ⊤ ∨ ∃ n ≤ w v, c v = (n : ℝ≥0∞)) :
    ∀ t : RootedTree V,
      ((vcRec c t).1 = ⊤ ∨ ∃ n ≤ (t.verts.map w).sum, (vcRec c t).1 = (n : ℝ≥0∞)) ∧
      ((vcRec c t).2 = ⊤ ∨ ∃ n ≤ (t.verts.map w).sum, (vcRec c t).2 = (n : ℝ≥0∞)) := by
  refine RootedTree.recOn' (fun r cs ih => ?_)
  have hfold : ∀ (l : List (RootedTree V)), (∀ d ∈ l, d ∈ cs) →
      ((l.map fun d => min (vcRec c d).1 (vcRec c d).2).sum = ⊤ ∨
        ∃ n ≤ (l.flatMap RootedTree.verts |>.map w).sum,
          (l.map fun d => min (vcRec c d).1 (vcRec c d).2).sum = (n : ℝ≥0∞)) ∧
      ((l.map fun d => (vcRec c d).1).sum = ⊤ ∨
        ∃ n ≤ (l.flatMap RootedTree.verts |>.map w).sum,
          (l.map fun d => (vcRec c d).1).sum = (n : ℝ≥0∞)) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨Or.inr ⟨0, le_rfl, by simp⟩, Or.inr ⟨0, le_rfl, by simp⟩⟩
    | cons d rest ihR =>
      intro hl
      obtain ⟨hd1, hd2⟩ := ih d (hl d List.mem_cons_self)
      obtain ⟨hr1, hr2⟩ := ihR fun e he => hl e (List.mem_cons_of_mem _ he)
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
      constructor
      · rcases hr1 with hrt | ⟨nr, hnr, hreq⟩
        · exact Or.inl (by simp [hrt])
        · rcases hd1 with hd1t | ⟨n1, hn1, h1eq⟩
          · rcases hd2 with hd2t | ⟨n2, hn2, h2eq⟩
            · exact Or.inl (by simp [hd1t, hd2t])
            · exact Or.inr ⟨n2 + nr, by omega, by simp [hd1t, h2eq, hreq]⟩
          · rcases hd2 with hd2t | ⟨n2, hn2, h2eq⟩
            · exact Or.inr ⟨n1 + nr, by omega, by simp [h1eq, hd2t, hreq]⟩
            · exact Or.inr ⟨min n1 n2 + nr, by omega, by
                rw [h1eq, h2eq, hreq]
                rcases le_total n1 n2 with h | h <;> simp [h, Nat.cast_le.mpr h]⟩
      · rcases hd1 with hd1t | ⟨n1, hn1, h1eq⟩
        · exact Or.inl (by simp [hd1t])
        · rcases hr2 with hrt | ⟨nr, hnr, hreq⟩
          · exact Or.inl (by simp [hrt])
          · exact Or.inr ⟨n1 + nr, by omega, by simp [h1eq, hreq]⟩
  obtain ⟨hf1, hf2⟩ := hfold cs fun _ h => h
  rw [vcRec_node, RootedTree.verts_node, List.map_cons, List.sum_cons]
  constructor
  · rcases hc r with hrt | ⟨nr, hnr, hreq⟩
    · exact Or.inl (by simp [hrt])
    · rcases hf1 with hft | ⟨nf, hnf, hfeq⟩
      · exact Or.inl (by simp [hft])
      · exact Or.inr ⟨nr + nf, by omega, by simp [hreq, hfeq]⟩
  · rcases hf2 with hft | ⟨nf, hnf, hfeq⟩
    · exact Or.inl hft
    · exact Or.inr ⟨nf, by omega, hfeq⟩

private lemma foldl_compVCStep_preserves (inst : StackelbergVCTreeInstance)
    (ord compVerts soldQ : List ℕ) (cap : ℕ) :
    ∀ (l : List ℕ) (vcMap : List (ℕ × (Option ℕ × Option ℕ))) (u : ℕ),
      u ∉ l →
      lookupVC (l.foldl (compVCStep inst ord compVerts soldQ cap) vcMap) u = lookupVC vcMap u
  | [], _, _, _ => rfl
  | v :: rest, vcMap, u, hu => by
      have hvu : v ≠ u := fun h => hu (h ▸ List.mem_cons_self)
      have huRest : u ∉ rest := fun h => hu (List.mem_cons_of_mem _ h)
      rw [List.foldl_cons, foldl_compVCStep_preserves inst ord compVerts soldQ cap rest _ u huRest,
        compVCStep_eq_cons]
      exact lookupVC_cons_ne hvu _ vcMap

/-- **Exactness of `compMinVCNat`**: on any upward-closed BFS-filtered connected component
`compVerts` of an independent-`P` tree `inst`, `compMinVCNat` computes the exact weighted minimum
vertex cover `vcOpt (inducedSubgraph inst.graph.induced S) (wQ P_S Q_S w_S)`. -/
theorem compMinVCNat_eq_vcOpt (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    (hInd : inst.graph.induced.IsIndepSet (inst.toPriceable : Set _))
    (compVerts soldQ : List ℕ) (hc : IsUpwardClosedComp inst compVerts) :
    let S := compVertsFinset inst compVerts
    let Q := Finset.univ.filter fun v : {x // x ∈ inst.graph.vertices} =>
      v ∈ inst.toPriceable ∧ v.1 ∈ soldQ
    vcOpt (inducedSubgraph inst.graph.induced S)
      (wQ (restrictFinset S inst.toPriceable) (restrictFinset S Q) (fun v => inst.toWeight v.1)) =
    ((compMinVCNat inst (bfsOrder inst.graph) compVerts soldQ (sumWeightsNat inst) : ℕ) :
      ℝ≥0∞) := by
  intro S Q
  set ord := bfsOrder inst.graph
  set cap := sumWeightsNat inst
  let r0 : {v : {x // x ∈ inst.graph.vertices} // v ∈ S} :=
    ⟨⟨compVerts.headD 0, (mem_bfsOrder_of_isTreeBool ht _).mp
      (isUpwardClosedComp_subset_ord hc _ (isUpwardClosedComp_head_mem hc))⟩,
      mem_compVertsFinset.mpr (isUpwardClosedComp_head_mem hc)⟩
  let tComp := buildCompTreeAux inst compVerts ht hc ord.length r0
  have hRT : tComp.IsRootingOf (inducedSubgraph inst.graph.induced S) :=
    buildCompTree_isRootingOf ht hc
  let cFn : {v : {x // x ∈ inst.graph.vertices} // v ∈ S} → ℝ≥0∞ :=
    wQ (restrictFinset S inst.toPriceable) (restrictFinset S Q) (fun v => inst.toWeight v.1)
  have hcVal : ∀ v : {x : {y // y ∈ inst.graph.vertices} // x ∈ S},
      cFn v = if inst.priceable.contains v.1.1 then
        (if soldQ.contains v.1.1 then 0 else ⊤)
      else ((weightLookup inst.weights v.1.1 : ℕ) : ℝ≥0∞) := by
    intro v
    dsimp only [cFn]
    by_cases hvP : v.1.1 ∈ inst.priceable
    · have hvP' : v ∈ restrictFinset S inst.toPriceable :=
        mem_restrictFinset.mpr ((StackelbergVCTreeInstance.mem_toPriceable inst v.1).mpr hvP)
      by_cases hvQ : v.1.1 ∈ soldQ
      · have hvQ' : v ∈ restrictFinset S Q := by
          rw [mem_restrictFinset]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (StackelbergVCTreeInstance.mem_toPriceable inst v.1).mpr hvP, hvQ⟩
        simp [hvP, hvQ, wQ_of_mem hvQ']
      · have hvQ' : v ∉ restrictFinset S Q := by
          rw [mem_restrictFinset]
          intro h; exact hvQ (Finset.mem_filter.mp h).2.2
        simp [hvP, hvQ, wQ_of_mem_sdiff hvP' hvQ']
    · have hvP' : v ∉ restrictFinset S inst.toPriceable := by
        rw [mem_restrictFinset]
        exact fun h => hvP ((StackelbergVCTreeInstance.mem_toPriceable inst v.1).mp h)
      have hvQ' : v ∉ restrictFinset S Q := by
        rw [mem_restrictFinset]
        intro h
        exact hvP ((StackelbergVCTreeInstance.mem_toPriceable inst v.1).mp
          (Finset.mem_filter.mp h).2.1)
      simp only [List.contains_iff_mem, hvP, ↓reduceIte, wQ_of_notMem hvP' hvQ']
      rw [StackelbergVCTreeInstance.toWeight_apply]
      rfl
  have hsubSumLe : ∀ (s : RootedTree {v : {x // x ∈ inst.graph.vertices} // v ∈ S}),
      s.verts.Nodup → (s.verts.map fun v => weightLookup inst.weights v.1.1).sum ≤ cap := by
    intro s hnd
    dsimp only [cap]
    rw [sumWeightsNat_eq_sum]
    have hnd' : (s.verts.map Subtype.val).Nodup := hnd.map fun _ _ h => Subtype.ext h
    have hmap : (s.verts.map fun v => weightLookup inst.weights v.1.1).sum =
        ((s.verts.map Subtype.val).map fun v => weightLookup inst.weights v.1).sum := by
      rw [List.map_map]; rfl
    rw [hmap, ← List.sum_toFinset _ hnd']
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hcBound : ∀ v : {x : {y // y ∈ inst.graph.vertices} // x ∈ S},
      cFn v = ⊤ ∨ ∃ n ≤ weightLookup inst.weights v.1.1, cFn v = (n : ℝ≥0∞) := by
    intro v
    rw [hcVal v]
    by_cases hvP : v.1.1 ∈ inst.priceable
    · by_cases hvQ : v.1.1 ∈ soldQ
      · exact Or.inr ⟨0, Nat.zero_le _, by simp [hvP, hvQ]⟩
      · exact Or.inl (by simp [hvP, hvQ])
    · exact Or.inr ⟨weightLookup inst.weights v.1.1, le_rfl, by simp [hvP]⟩
  set finalMap := compVerts.reverse.foldl (compVCStep inst ord compVerts soldQ cap) []
  have hLookupEq : ∀ (fuel : ℕ) (u : {v : {x // x ∈ inst.graph.vertices} // v ∈ S}),
      ord.length - ord.idxOf u.1.1 ≤ fuel →
      let s := buildCompTreeAux inst compVerts ht hc fuel u
      optNatToENN (lookupVC finalMap u.1.1).1 = (vcRec cFn s).1 ∧
      optNatToENN (lookupVC finalMap u.1.1).2 = (vcRec cFn s).2 := by
    intro fuel
    induction fuel with
    | zero =>
      intro u hfu
      have huOrd : u.1.1 ∈ ord :=
        isUpwardClosedComp_subset_ord hc u.1.1 (mem_compVertsFinset.mp u.2)
      have huLt := List.idxOf_lt_length_of_mem huOrd
      omega
    | succ fuel ih =>
      intro u hfu
      have huComp : u.1.1 ∈ compVerts := mem_compVertsFinset.mp u.2
      have huRev : u.1.1 ∈ compVerts.reverse := List.mem_reverse.mpr huComp
      obtain ⟨pref, suff, hsplit⟩ := List.append_of_mem huRev
      have hndRev : compVerts.reverse.Nodup := List.nodup_reverse.mpr (isUpwardClosedComp_nodup hc)
      rw [hsplit, List.nodup_append, List.nodup_cons] at hndRev
      have huNotSuff : u.1.1 ∉ suff := hndRev.2.1.1
      set preMap := pref.foldl (compVCStep inst ord compVerts soldQ cap) []
      have hfinU : lookupVC finalMap u.1.1 =
          lookupVC (compVCStep inst ord compVerts soldQ cap preMap u.1.1) u.1.1 := by
        dsimp only [finalMap]
        rw [hsplit, List.foldl_append, List.foldl_cons]
        exact foldl_compVCStep_preserves inst ord compVerts soldQ cap suff _ u.1.1 huNotSuff
      have hchildPre : ∀ c ∈ (childrenOf inst.graph ord u.1.1).filter
          (fun x => compVerts.contains x),
          lookupVC preMap c = lookupVC finalMap c := by
        intro c hcFilt
        have hcComp : c ∈ compVerts := List.contains_iff_mem.mp (List.mem_filter.mp hcFilt).2
        have ⟨_, hucLt, _⟩ := (mem_childrenOf_iff (bfsOrder_nodup inst.graph)).mp
          (List.mem_filter.mp hcFilt).1
        have hidxComp : compVerts.idxOf u.1.1 < compVerts.idxOf c := by
          obtain ⟨pred, hfilt⟩ := hc.is_filter
          rw [hfilt] at huComp hcComp ⊢
          exact (idxOf_lt_of_mem_filter_order (bfsOrder_nodup inst.graph) pred huComp hcComp).mpr
            hucLt
        have hcNotRest : c ∉ u.1.1 :: suff := by
          intro hcIn
          have hposU : compVerts.reverse.idxOf u.1.1 = pref.length := by
            rw [hsplit, List.idxOf_append_of_notMem
              (fun h => hndRev.2.2 u.1.1 h u.1.1 List.mem_cons_self rfl), List.idxOf_cons_self,
              Nat.add_zero]
          have hposC : pref.length ≤ compVerts.reverse.idxOf c := by
            rw [hsplit, List.idxOf_append_of_notMem (fun h => hndRev.2.2 c h c hcIn rfl)]
            omega
          have hrevIdx (x : ℕ) (hx : x ∈ compVerts) :
              compVerts.reverse.idxOf x + compVerts.idxOf x + 1 = compVerts.length := by
            have hxLt := List.idxOf_lt_length_of_mem hx
            have hlenR : compVerts.length - 1 - compVerts.idxOf x < compVerts.reverse.length := by
              rw [List.length_reverse]; omega
            have hget : compVerts.reverse[compVerts.length - 1 - compVerts.idxOf x]'hlenR = x := by
              rw [List.getElem_reverse]
              have heq : compVerts.length - 1 - (compVerts.length - 1 - compVerts.idxOf x) =
                  compVerts.idxOf x := by omega
              simp only [heq]
              exact List.getElem_idxOf hxLt
            have hidx := List.Nodup.idxOf_getElem
              (List.nodup_reverse.mpr (isUpwardClosedComp_nodup hc))
              (compVerts.length - 1 - compVerts.idxOf x) hlenR
            rw [hget] at hidx
            omega
          have h1 := hrevIdx u.1.1 huComp
          have h2 := hrevIdx c hcComp
          omega
        dsimp only [finalMap]
        rw [hsplit, List.foldl_append]
        exact (foldl_compVCStep_preserves inst ord compVerts soldQ cap (u.1.1 :: suff) preMap c
          hcNotRest).symm
      set cs := (childrenOf inst.graph ord u.1.1).filter fun c => compVerts.contains c
      let mkChild : ∀ c : ℕ, c ∈ compVerts →
          RootedTree {v : {x // x ∈ inst.graph.vertices} // v ∈ S} :=
        fun c hcMem =>
          buildCompTreeAux inst compVerts ht hc fuel
            ⟨⟨c, (mem_bfsOrder_of_isTreeBool ht c).mp (isUpwardClosedComp_subset_ord hc c hcMem)⟩,
              mem_compVertsFinset.mpr hcMem⟩
      have hndTree : (buildCompTreeAux inst compVerts ht hc (fuel + 1) u).verts.Nodup :=
        nodup_buildCompTreeAux_verts ht hc (fuel + 1) u
      have hsubSumU : ((buildCompTreeAux inst compVerts ht hc (fuel + 1) u).verts.map
          fun v => weightLookup inst.weights v.1.1).sum ≤ cap :=
        hsubSumLe _ hndTree
      have hfoldMatch : ∀ (l : List ℕ) (hl : ∀ c ∈ l, c ∈ cs),
          let lt := l.pmap mkChild
            (fun c hc => List.contains_iff_mem.mp (List.mem_filter.mp (hl c hc)).2)
          ∀ (initM initI : Option ℕ) (mBound iBound : ℕ),
            (optNatToENN initM = ⊤ ∨ ∃ n ≤ mBound, optNatToENN initM = (n : ℝ≥0∞)) →
            (optNatToENN initI = ⊤ ∨ ∃ n ≤ iBound, optNatToENN initI = (n : ℝ≥0∞)) →
            mBound + (lt.flatMap RootedTree.verts |>.map
              fun v => weightLookup inst.weights v.1.1).sum ≤ cap →
            iBound + (lt.flatMap RootedTree.verts |>.map
              fun v => weightLookup inst.weights v.1.1).sum ≤ cap →
            (optNatToENN (l.foldl (fun acc c => optAddCapNat cap acc
              (optMinNat (lookupVC preMap c).1 (lookupVC preMap c).2)) initM) =
              optNatToENN initM + (lt.map fun d => min (vcRec cFn d).1 (vcRec cFn d).2).sum) ∧
            (optNatToENN (l.foldl (fun acc c => optAddCapNat cap acc
              (lookupVC preMap c).1) initI) =
              optNatToENN initI + (lt.map fun d => (vcRec cFn d).1).sum) ∧
            ((lt.map fun d => min (vcRec cFn d).1 (vcRec cFn d).2).sum = ⊤ ∨
              ∃ n ≤ (lt.flatMap RootedTree.verts |>.map
                fun v => weightLookup inst.weights v.1.1).sum,
                (lt.map fun d => min (vcRec cFn d).1 (vcRec cFn d).2).sum = (n : ℝ≥0∞)) := by
        intro l
        induction l with
        | nil =>
          intro _
          dsimp only
          intro initM initI _ _ _ _ _ _
          exact ⟨by simp, by simp, Or.inr ⟨0, le_rfl, by simp⟩⟩
        | cons c rest ihL =>
          intro hl
          dsimp only
          intro initM initI mBound iBound hmB hiB hmCap hiCap
          have hcInCs : c ∈ cs := hl c List.mem_cons_self
          have hcComp : c ∈ compVerts := List.contains_iff_mem.mp (List.mem_filter.mp hcInCs).2
          have ⟨hcOrd, hucLt, _⟩ := (mem_childrenOf_iff (bfsOrder_nodup inst.graph)).mp
            (List.mem_filter.mp hcInCs).1
          let cNode : {v : {x // x ∈ inst.graph.vertices} // v ∈ S} :=
            ⟨⟨c, (mem_bfsOrder_of_isTreeBool ht c).mp hcOrd⟩, mem_compVertsFinset.mpr hcComp⟩
          have hremC : ord.length - ord.idxOf cNode.1.1 ≤ fuel := by
            dsimp only [cNode, ord] at hfu ⊢; omega
          obtain ⟨hc1, hc2⟩ := ih cNode hremC
          rw [← hchildPre c hcInCs] at hc1 hc2
          change optNatToENN (lookupVC preMap c).1 = (vcRec cFn (mkChild c hcComp)).1 at hc1
          change optNatToENN (lookupVC preMap c).2 = (vcRec cFn (mkChild c hcComp)).2 at hc2
          obtain ⟨hb1, hb2⟩ := vcRec_nat_bound
            (fun v : {x : {y // y ∈ inst.graph.vertices} // x ∈ S} =>
              weightLookup inst.weights v.1.1) cFn hcBound (mkChild c hcComp)
          have hminBound : min (vcRec cFn (mkChild c hcComp)).1 (vcRec cFn (mkChild c hcComp)).2 =
              ⊤ ∨
              ∃ n ≤ ((mkChild c hcComp).verts.map fun v => weightLookup inst.weights v.1.1).sum,
                min (vcRec cFn (mkChild c hcComp)).1 (vcRec cFn (mkChild c hcComp)).2 =
                  (n : ℝ≥0∞) := by
            rcases hb1 with h1t | ⟨n1, hn1, h1e⟩
            · rcases hb2 with h2t | ⟨n2, hn2, h2e⟩
              · exact Or.inl (by simp [h1t, h2t])
              · exact Or.inr ⟨n2, hn2, by simp [h1t, h2e]⟩
            · rcases hb2 with h2t | ⟨n2, hn2, h2e⟩
              · exact Or.inr ⟨n1, hn1, by simp [h1e, h2t]⟩
              · exact Or.inr ⟨min n1 n2, by omega, by
                  rw [h1e, h2e]
                  rcases le_total n1 n2 with h | h <;> simp [h, Nat.cast_le.mpr h]⟩
          simp only [List.pmap, List.flatMap_cons, List.map_append, List.sum_append] at hmCap hiCap
          have hstepM : optNatToENN (optAddCapNat cap initM
              (optMinNat (lookupVC preMap c).1 (lookupVC preMap c).2)) =
              optNatToENN initM +
                min (vcRec cFn (mkChild c hcComp)).1 (vcRec cFn (mkChild c hcComp)).2 := by
            rw [optNatToENN_optAddCapNat, optNatToENN_optMinNat, hc1, hc2]
            intro x y hx hy
            have hxLe : x ≤ mBound := by
              rcases hmB with htop | ⟨n, hn, heq⟩
              · rw [hx, optNatToENN] at htop; exact absurd htop (ENNReal.natCast_ne_top _)
              · rw [hx, optNatToENN] at heq; have := Nat.cast_inj.mp heq; omega
            have hyLe : y ≤ ((mkChild c hcComp).verts.map
                fun v => weightLookup inst.weights v.1.1).sum := by
              have hyE : min (vcRec cFn (mkChild c hcComp)).1 (vcRec cFn (mkChild c hcComp)).2 =
                  (y : ℝ≥0∞) := by
                rw [← hc1, ← hc2, ← optNatToENN_optMinNat, hy, optNatToENN]
              rcases hminBound with htop | ⟨n, hn, heq⟩
              · rw [hyE] at htop; exact absurd htop (ENNReal.natCast_ne_top _)
              · rw [hyE] at heq; have := Nat.cast_inj.mp heq; omega
            omega
          have hstepI : optNatToENN (optAddCapNat cap initI (lookupVC preMap c).1) =
              optNatToENN initI + (vcRec cFn (mkChild c hcComp)).1 := by
            rw [optNatToENN_optAddCapNat, hc1]
            intro x y hx hy
            have hxLe : x ≤ iBound := by
              rcases hiB with htop | ⟨n, hn, heq⟩
              · rw [hx, optNatToENN] at htop; exact absurd htop (ENNReal.natCast_ne_top _)
              · rw [hx, optNatToENN] at heq; have := Nat.cast_inj.mp heq; omega
            have hyLe : y ≤ ((mkChild c hcComp).verts.map
                fun v => weightLookup inst.weights v.1.1).sum := by
              have hyE : (vcRec cFn (mkChild c hcComp)).1 = (y : ℝ≥0∞) := by
                rw [← hc1, hy, optNatToENN]
              rcases hb1 with htop | ⟨n, hn, heq⟩
              · rw [hyE] at htop; exact absurd htop (ENNReal.natCast_ne_top _)
              · rw [hyE] at heq; have := Nat.cast_inj.mp heq; omega
            omega
          have hnextM : optNatToENN (optAddCapNat cap initM
              (optMinNat (lookupVC preMap c).1 (lookupVC preMap c).2)) = ⊤ ∨
              ∃ n ≤ mBound + ((mkChild c hcComp).verts.map
                  fun v => weightLookup inst.weights v.1.1).sum,
                optNatToENN (optAddCapNat cap initM
                  (optMinNat (lookupVC preMap c).1 (lookupVC preMap c).2)) = (n : ℝ≥0∞) := by
            rw [hstepM]
            rcases hmB with htop | ⟨n1, hn1, h1e⟩
            · exact Or.inl (by simp [htop])
            · rcases hminBound with htop | ⟨n2, hn2, h2e⟩
              · exact Or.inl (by simp [htop])
              · exact Or.inr ⟨n1 + n2, by omega, by rw [h1e, h2e, Nat.cast_add]⟩
          have hnextI : optNatToENN (optAddCapNat cap initI (lookupVC preMap c).1) = ⊤ ∨
              ∃ n ≤ iBound + ((mkChild c hcComp).verts.map
                  fun v => weightLookup inst.weights v.1.1).sum,
                optNatToENN (optAddCapNat cap initI (lookupVC preMap c).1) = (n : ℝ≥0∞) := by
            rw [hstepI]
            rcases hiB with htop | ⟨n1, hn1, h1e⟩
            · exact Or.inl (by simp [htop])
            · rcases hb1 with htop | ⟨n2, hn2, h2e⟩
              · exact Or.inl (by simp [htop])
              · exact Or.inr ⟨n1 + n2, by omega, by rw [h1e, h2e, Nat.cast_add]⟩
          obtain ⟨hrecM, hrecI, hrecB⟩ := ihL (fun e he => hl e (List.mem_cons_of_mem _ he))
            _ _ (mBound + ((mkChild c hcComp).verts.map
              fun v => weightLookup inst.weights v.1.1).sum)
            (iBound + ((mkChild c hcComp).verts.map
              fun v => weightLookup inst.weights v.1.1).sum) hnextM hnextI
            (by omega) (by omega)
          simp only [List.foldl_cons, List.pmap, List.map_cons, List.sum_cons,
            List.flatMap_cons, List.map_append, List.sum_append]
          refine ⟨by rw [hrecM, hstepM, add_assoc], by rw [hrecI, hstepI, add_assoc], ?_⟩
          rcases hminBound with h1t | ⟨n1, hn1, h1e⟩
          · exact Or.inl (by simp [h1t])
          · rcases hrecB with h2t | ⟨n2, hn2, h2e⟩
            · exact Or.inl (by simp [h2t])
            · exact Or.inr ⟨n1 + n2, by omega, by rw [h1e, h2e, Nat.cast_add]⟩
      have hcsSumLe : ((cs.pmap mkChild
          (fun _ hmem => List.contains_iff_mem.mp (List.mem_filter.mp hmem).2)).flatMap
          RootedTree.verts |>.map fun v => weightLookup inst.weights v.1.1).sum +
          weightLookup inst.weights u.1.1 ≤ cap := by
        have hEqT : (buildCompTreeAux inst compVerts ht hc (fuel + 1) u).verts =
            u :: (cs.pmap mkChild
              (fun _ hmem => List.contains_iff_mem.mp (List.mem_filter.mp hmem).2)).flatMap
              RootedTree.verts := by
          rw [buildCompTreeAux, RootedTree.verts_node]
        rw [hEqT, List.map_cons, List.sum_cons, add_comm] at hsubSumU
        exact hsubSumU
      obtain ⟨hsumM, hsumI, hsumB⟩ := hfoldMatch cs (fun _ h => h) (some 0) (some 0) 0 0
        (Or.inr ⟨0, le_rfl, rfl⟩) (Or.inr ⟨0, le_rfl, rfl⟩) (by omega) (by omega)
      change optNatToENN _ = optNatToENN (some 0) + _ at hsumM hsumI
      rw [optNatToENN, Nat.cast_zero, zero_add] at hsumM hsumI
      rw [hfinU, compVCStep_eq_cons]
      dsimp only
      rw [lookupVC_cons_eq, buildCompTreeAux, vcRec_node]
      rw [hcVal u]
      by_cases huP : u.1.1 ∈ inst.priceable
      · by_cases huQ : u.1.1 ∈ soldQ
        · simp only [List.contains_iff_mem, huP, huQ, ↓reduceIte, zero_add]
          exact ⟨hsumM, hsumI⟩
        · simp only [List.contains_iff_mem, huP, huQ, ↓reduceIte, top_add]
          exact ⟨rfl, hsumI⟩
      · have hwuLe : weightLookup inst.weights u.1.1 ≤ cap := by omega
        have hnotlt : ¬cap < weightLookup inst.weights u.1.1 := by omega
        simp only [List.contains_iff_mem, huP, ↓reduceIte, hnotlt]
        refine ⟨?_, hsumI⟩
        rw [optNatToENN_optAddCapNat]
        · exact congrArg (optNatToENN (some (weightLookup inst.weights u.1.1)) + ·) hsumM
        · intro x y hx hy
          have hxf : x = weightLookup inst.weights u.1.1 := by cases hx; rfl
          have hyLe : y ≤ ((cs.pmap mkChild
              (fun _ hmem => List.contains_iff_mem.mp (List.mem_filter.mp hmem).2)).flatMap
              RootedTree.verts |>.map fun v => weightLookup inst.weights v.1.1).sum := by
            rcases hsumB with hft | ⟨nf, hnf, hfe⟩
            · rw [← hsumM, hy, optNatToENN] at hft
              exact absurd hft (ENNReal.natCast_ne_top _)
            · rw [← hsumM, hy, optNatToENN] at hfe
              have := Nat.cast_inj.mp hfe
              omega
          omega
  -- Conclude at `r0 = compVerts.headD 0` via `vcRec_correct`.
  obtain ⟨hR1, hR2⟩ := hLookupEq ord.length r0 (by omega)
  have hVC := vcRec_correct hRT cFn
  have hMinEq : optNatToENN (optMinNat (lookupVC finalMap r0.1.1).1 (lookupVC finalMap r0.1.1).2) =
      vcOpt (inducedSubgraph inst.graph.induced S) cFn := by
    rw [optNatToENN_optMinNat, hR1, hR2, hVC]
  have hIndS : (inducedSubgraph inst.graph.induced S).IsIndepSet
      ((restrictFinset S inst.toPriceable : Finset _) : Set _) := by
    intro a ha b hb hne hadj
    exact hInd (mem_restrictFinset.mp ha) (mem_restrictFinset.mp hb)
      (fun h => hne (Subtype.ext h)) hadj
  have hQP : restrictFinset S Q ⊆ restrictFinset S inst.toPriceable := by
    intro v hv
    rw [mem_restrictFinset] at hv ⊢
    exact (Finset.mem_filter.mp hv).2.1
  have hfin : vcOpt (inducedSubgraph inst.graph.induced S) cFn < ⊤ :=
    vcOpt_wQ_lt_top_of_isIndepSet hIndS hQP _
  rw [compMinVCNat_eq_lookup]
  dsimp only
  cases hopt : optMinNat (lookupVC finalMap (compVerts.headD 0)).1
      (lookupVC finalMap (compVerts.headD 0)).2 with
  | none =>
    change optNatToENN (optMinNat (lookupVC finalMap (compVerts.headD 0)).1
      (lookupVC finalMap (compVerts.headD 0)).2) = _ at hMinEq
    rw [hopt, optNatToENN] at hMinEq
    exact absurd (hMinEq.symm ▸ hfin) (lt_irrefl ⊤)
  | some n =>
    change optNatToENN (optMinNat (lookupVC finalMap (compVerts.headD 0)).1
      (lookupVC finalMap (compVerts.headD 0)).2) = _ at hMinEq
    rw [hopt, optNatToENN] at hMinEq
    exact hMinEq.symm

/-- Arithmetic budget inequality: `(j + 2 ^ j) ^ j ≤ 2 ^ (k * (k + 1))` and
`2 ^ j ≤ 2 ^ (k * (k + 1))` for every `j ≤ k`. -/
theorem visibilityBudget_bounds {j k : ℕ} (hjk : j ≤ k) :
    2 ^ j ≤ 2 ^ (k * (k + 1)) ∧ (j + 2 ^ j) ^ j ≤ 2 ^ (k * (k + 1)) := by
  have h1 : j ≤ k * (k + 1) := by
    have hk : k ≤ k * (k + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos k)
    omega
  constructor
  · exact Nat.pow_le_pow_right (by omega) h1
  · have h2 : j + 2 ^ j ≤ 2 ^ (k + 1) := by
      have hjk1 : j < 2 ^ j := Nat.lt_two_pow_self
      have hpow : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hjk
      rw [pow_succ]
      omega
    calc
      (j + 2 ^ j) ^ j ≤ (2 ^ (k + 1)) ^ j := Nat.pow_le_pow_left h2 j
      _ = 2 ^ ((k + 1) * j) := (pow_mul 2 (k + 1) j).symm
      _ ≤ 2 ^ (k * (k + 1)) := by
        apply Nat.pow_le_pow_right (by omega)
        rw [mul_comm k (k + 1)]
        exact Nat.mul_le_mul_left (k + 1) hjk

/-- **Exactness of `solveSoldLP`**: on any upward-closed connected component `compVerts` of an
independent-`P` tree `inst`, `solveSoldLP` computes the exact optimal revenue for any exact sold
subset `soldList ⊆ S ∩ P` whenever `soldList.length ≤ k` and `2 ^ (k * (k + 1)) ≤ budget`. -/
theorem solveSoldLP_eq_optRev (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    (hInd : inst.graph.induced.IsIndepSet (inst.toPriceable : Set _))
    (compVerts soldList : List ℕ) (hc : IsUpwardClosedComp inst compVerts)
    (hSnd : soldList.Nodup)
    (hSsub : ∀ v ∈ soldList, v ∈ compVerts ∧ v ∈ inst.priceable)
    {k budget : ℕ} (hSlen : soldList.length ≤ k) (hB : 2 ^ (k * (k + 1)) ≤ budget) :
    let S := compVertsFinset inst compVerts
    let Ssold : Finset {v : {x // x ∈ inst.graph.vertices} // v ∈ S} :=
      Finset.univ.filter fun v => v.1.1 ∈ soldList
    optRev (inducedSubgraph inst.graph.induced S) (restrictFinset S inst.toPriceable)
      (fun v => inst.toWeight v.1)
      (exactSoldCommitment (restrictFinset S inst.toPriceable) Ssold) =
    WithBot.some ((solveSoldLP inst (bfsOrder inst.graph) compVerts soldList
      (sumWeightsNat inst) budget : ℕ) : ℝ≥0∞) := by
  intro S Ssold
  set ord := bfsOrder inst.graph
  set cap := sumWeightsNat inst
  have hTree : inst.graph.induced.IsTree := (isTreeBool_eq_true_iff inst.graph).mp ht
  have hBipS : (inducedSubgraph inst.graph.induced S).IsBipartite := by
    obtain ⟨col⟩ := hTree.isBipartite
    exact ⟨⟨fun v => col v.1, fun h => col.valid h⟩⟩
  have hIndS : (inducedSubgraph inst.graph.induced S).IsIndepSet
      ((restrictFinset S inst.toPriceable : Finset _) : Set _) := by
    intro a ha b hb hne hadj
    exact hInd (mem_restrictFinset.mp ha) (mem_restrictFinset.mp hb)
      (fun h => hne (Subtype.ext h)) hadj
  have hSP : Ssold ⊆ restrictFinset S inst.toPriceable := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [mem_restrictFinset]
    exact (StackelbergVCTreeInstance.mem_toPriceable inst v.1).mpr (hSsub v.1.1 hv.2).2
  let SlistSub : List {v : {x // x ∈ inst.graph.vertices} // v ∈ S} :=
    soldList.pmap
      (fun a ha =>
        ⟨⟨a, (mem_bfsOrder_of_isTreeBool ht a).mp
          (isUpwardClosedComp_subset_ord hc a (hSsub a ha).1)⟩,
          mem_compVertsFinset.mpr (hSsub a ha).1⟩)
      (fun _ h => h)
  have hSubLen : SlistSub.length = soldList.length := List.length_pmap
  have hSubNd : SlistSub.Nodup := by
    dsimp only [SlistSub]
    exact hSnd.pmap fun _ _ _ _ h => congrArg (fun z => z.1.1) h
  have hSubToF : SlistSub.toFinset = Ssold := by
    ext v
    simp only [SlistSub, Ssold, List.mem_toFinset, List.mem_pmap, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hv; exact ⟨v.1.1, hv, Subtype.ext (Subtype.ext rfl)⟩
  obtain ⟨h2pow, hcapLP⟩ := visibilityBudget_bounds hSlen
  have h2leB : 2 ^ soldList.length ≤ budget := h2pow.trans hB
  have hminMasks : min budget (2 ^ soldList.length) = 2 ^ soldList.length :=
    min_eq_right h2leB
  set vcBase := compMinVCNat inst ord compVerts soldList cap
  set rhs := compRhsList inst ord compVerts soldList cap budget
  have hrhsLen : rhs.length = 2 ^ SlistSub.length := by
    simp [rhs, compRhsList_eq_map, hminMasks, hSubLen]
  have hBaseEq : vcOpt (inducedSubgraph inst.graph.induced S)
      (wQ (restrictFinset S inst.toPriceable) Ssold
        (fun v => ((weightLookup inst.weights v.1.1 : ℕ) : ℝ≥0))) = (vcBase : ℝ≥0∞) := by
    have h1 := compMinVCNat_eq_vcOpt inst ht hInd compVerts soldList hc
    dsimp only at h1
    have hQeq : restrictFinset S (Finset.univ.filter fun v : {x // x ∈ inst.graph.vertices} =>
        v ∈ inst.toPriceable ∧ v.1 ∈ soldList) = Ssold := by
      ext v
      simp only [mem_restrictFinset, Finset.mem_filter, Finset.mem_univ, true_and, Ssold]
      exact ⟨fun h => h.2, fun h => ⟨(StackelbergVCTreeInstance.mem_toPriceable inst v.1).mpr
        (hSsub v.1.1 h).2, h⟩⟩
    have hwEq : (fun v : {x : {y // y ∈ inst.graph.vertices} // x ∈ S} => inst.toWeight v.1) =
        (fun v => ((weightLookup inst.weights v.1.1 : ℕ) : ℝ≥0)) :=
      funext fun v => StackelbergVCTreeInstance.toWeight_apply inst v.1
    rw [hQeq, hwEq] at h1
    exact h1
  have hrhsEq : ∀ mask : Fin rhs.length,
      vcOpt (inducedSubgraph inst.graph.induced S)
        (wQ (restrictFinset S inst.toPriceable) (maskComplementFinset SlistSub mask.val)
          (fun v => ((weightLookup inst.weights v.1.1 : ℕ) : ℝ≥0))) =
      ((vcBase + rhs.getD mask.val 0 : ℕ) : ℝ≥0∞) := by
    intro mask
    have h1 := compMinVCNat_eq_vcOpt inst ht hInd compVerts
      (maskComplementList soldList mask.val) hc
    dsimp only at h1
    have hQeq : restrictFinset S (Finset.univ.filter fun v : {x // x ∈ inst.graph.vertices} =>
        v ∈ inst.toPriceable ∧ v.1 ∈ maskComplementList soldList mask.val) =
        maskComplementFinset SlistSub mask.val := by
      ext v
      rw [mem_restrictFinset, Finset.mem_filter, mem_maskComplementFinset,
        maskComplementList_eq_map]
      simp only [Finset.mem_univ, true_and, List.mem_map, List.mem_filter, Prod.exists]
      constructor
      · rintro ⟨_, a, idx, ⟨hzip, hbit⟩, haEq⟩
        rw [List.mem_iff_getElem] at hzip
        obtain ⟨i, hi, hpair⟩ := hzip
        simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hi hpair
        refine ⟨i, by simpa [SlistSub] using hi, Subtype.ext (Subtype.ext ?_), hpair.2 ▸ hbit⟩
        simp [SlistSub, hpair.1, haEq]
      · rintro ⟨i, hi, hEqV, hbit⟩
        have hi' : i < soldList.length := by simpa [SlistSub] using hi
        have hvVal : soldList[i] = v.1.1 := by
          have := congrArg (fun z => z.1.1) hEqV
          simpa [SlistSub] using this
        refine ⟨(StackelbergVCTreeInstance.mem_toPriceable inst v.1).mpr
          (hSsub _ (hvVal ▸ List.getElem_mem hi')).2, soldList[i], i, ⟨?_, hbit⟩, hvVal⟩
        rw [List.mem_iff_getElem]
        exact ⟨i, by simpa using hi', by simp [List.getElem_zipIdx]⟩
    have hwEq : (fun v : {x : {y // y ∈ inst.graph.vertices} // x ∈ S} => inst.toWeight v.1) =
        (fun v => ((weightLookup inst.weights v.1.1 : ℕ) : ℝ≥0)) :=
      funext fun v => StackelbergVCTreeInstance.toWeight_apply inst v.1
    rw [hQeq, hwEq] at h1
    have hmono : vcBase ≤ compMinVCNat inst ord compVerts
        (maskComplementList soldList mask.val) cap := by
      have hsubMask : maskComplementFinset SlistSub mask.val ⊆ Ssold := by
        intro v hv
        rw [mem_maskComplementFinset] at hv
        obtain ⟨i, hi, rfl, _⟩ := hv
        rw [← hSubToF, List.mem_toFinset]
        exact List.getElem_mem hi
      have hle := vcOpt_wQ_le_of_subset (P := restrictFinset S inst.toPriceable)
        (inducedSubgraph inst.graph.induced S) hsubMask
        (fun v => ((weightLookup inst.weights v.1.1 : ℕ) : ℝ≥0))
      rw [hBaseEq, h1] at hle
      exact_mod_cast hle
    have hrhsGet : rhs.getD mask.val 0 =
        compMinVCNat inst ord compVerts (maskComplementList soldList mask.val) cap - vcBase := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem mask.isLt, Option.getD_some]
      simp [rhs, compRhsList_eq_map, vcBase]
    rw [h1, hrhsGet, Nat.add_sub_of_le hmono]
  have hcapCramer : (SlistSub.length + rhs.length) ^ SlistSub.length ≤ budget := by
    rw [hrhsLen, hSubLen]
    exact hcapLP.trans hB
  have hLP := cramerSolveLP_eq_optRev_sold hBipS hSP hIndS
    (fun v => weightLookup inst.weights v.1.1) SlistSub hSubNd hSubToF vcBase hBaseEq rhs hrhsLen
    hrhsEq budget hcapCramer
  have hwEq : (fun v : {x : {y // y ∈ inst.graph.vertices} // x ∈ S} => inst.toWeight v.1) =
      (fun v => ((weightLookup inst.weights v.1.1 : ℕ) : ℝ≥0)) :=
    funext fun v => StackelbergVCTreeInstance.toWeight_apply inst v.1
  rw [hwEq, hLP]
  have hleCap : cramerSolveLP soldList.length rhs budget ≤ cap := by
    have hupper := optRev_le_sum_fixed_of_isIndepSet
      (w := fun v : {x : {y // y ∈ inst.graph.vertices} // x ∈ S} =>
        ((weightLookup inst.weights v.1.1 : ℕ) : ℝ≥0))
      (C := exactSoldCommitment (restrictFinset S inst.toPriceable) Ssold) hIndS
    rw [hLP, WithBot.coe_le_coe] at hupper
    have hsumLe : (∑ v ∈ (Finset.univ : Finset {x : {y // y ∈ inst.graph.vertices} // x ∈ S}) \
        restrictFinset S inst.toPriceable,
        ((weightLookup inst.weights v.1.1 : ℕ) : ℝ≥0)) ≤ (cap : ℝ≥0) := by
      dsimp only [cap]
      rw [sumWeightsNat_eq_sum, Nat.cast_sum]
      calc
        ∑ v ∈ Finset.univ \ restrictFinset S inst.toPriceable,
            ((weightLookup inst.weights v.1.1 : ℕ) : ℝ≥0)
          ≤ ∑ v : {x : {y // y ∈ inst.graph.vertices} // x ∈ S},
              ((weightLookup inst.weights v.1.1 : ℕ) : ℝ≥0) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
        _ = ∑ v ∈ S, ((weightLookup inst.weights v.1 : ℕ) : ℝ≥0) := by
            rw [← Finset.sum_attach S]; rfl
        _ ≤ ∑ v : {x // x ∈ inst.graph.vertices}, ((weightLookup inst.weights v.1 : ℕ) : ℝ≥0) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
    have hleENN : ((cramerSolveLP SlistSub.length rhs budget : ℕ) : ℝ≥0∞) ≤ (cap : ℝ≥0∞) :=
      hupper.trans (ENNReal.coe_le_coe.mpr hsumLe)
    rw [hSubLen] at hleENN
    exact_mod_cast hleENN
  rw [solveSoldLP_eq_min, hSubLen]
  simp [rhs, Nat.min_eq_right hleCap]

end ComponentTreeExactness

end Papers.arxiv_2607_16078
