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

public import Papers.arxiv_2607_16078.VisibilitySplit
import Papers.arxiv_2607_16078.LCABase
import Papers.arxiv_2607_16078.TreeLPTime

/-!
# Concrete Branch and Fixed-Root Visibility Geometry

This module instantiates the abstract visibility split of `VisibilitySplit.lean` on the concrete
list-based components computed by `VisibilityPolyTime.lean`:

* **`optRev_subtree_eq_sum_children`**: splitting a priceable subtree `T_u` (`u ∈ P`) across all
  children `childrenOf G ord u`.
* **Priceable-parent branches `(u, c)`**: `branchCompVerts` and `branchBorderList` match
  `canSeeFilter G P u (insert u (subtreeVerts G r c))` and its priceable frontier, satisfy
  `IsUpwardClosedComp` and `VisCompSplitData`, and obey `1 + border.length ≤ treeVisibility inst`.
* **Fixed-price root `r ∉ P`**: `rootCompVerts` and `visiblePriceableList inst r` match
  `canSeeFilter G P r Finset.univ` and `visiblePriceable G P r`, satisfy `IsUpwardClosedComp` and
  `VisCompSplitData`, and obey `border.length ≤ treeVisibility inst`.

## Main definitions

* `Papers.arxiv_2607_16078.canSeeFilter`.
* `Papers.arxiv_2607_16078.rootCompVerts`.

## Main results

* `Papers.arxiv_2607_16078.optRev_subtree_eq_sum_children`.
* `Papers.arxiv_2607_16078.mem_branchBorderList_iff`,
  `Papers.arxiv_2607_16078.compVertsFinset_branchCompVerts`,
  `Papers.arxiv_2607_16078.branch_visComp_isUpwardClosed`,
  `Papers.arxiv_2607_16078.branchBorderList_len_le`,
  `Papers.arxiv_2607_16078.branch_visCompSplitData`.
* `Papers.arxiv_2607_16078.compVertsFinset_rootCompVerts`,
  `Papers.arxiv_2607_16078.root_visComp_isUpwardClosed`,
  `Papers.arxiv_2607_16078.root_visCompSplitData`.
-/

public section

namespace Papers.arxiv_2607_16078

open SimpleGraph Cslib.Complexity RootedTree
open scoped ENNReal NNReal BigOperators

section ConcreteTreeSplits

/-- Subset of `S` consisting of vertices visible from `u` with respect to priceable set `P`. -/
noncomputable def canSeeFilter {V : Type*} (G : SimpleGraph V) (P : Finset V) (u : V)
    (S : Finset V) : Finset V :=
  let _ := Classical.decPred (CanSee G P u)
  S.filter (CanSee G P u)

@[simp]
theorem mem_canSeeFilter {V : Type*} {G : SimpleGraph V} {P : Finset V} {u v : V}
    {S : Finset V} :
    v ∈ canSeeFilter G P u S ↔ v ∈ S ∧ CanSee G P u v := by
  classical
  simp [canSeeFilter]

/-- **Splitting a priceable subtree `T_u` across all children of `u`** (Section 3.1, line 805):
when `u ∈ P` has children `cs = childrenOf G ord u`, `optRev` on `subtreeVerts G r u` with
commitment `{u}` or `{ū}` equals the sum over `c ∈ cs` of `optRev` on
`insert u (subtreeVerts G r c)`. -/
theorem optRev_subtree_eq_sum_children (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    {u : {x // x ∈ inst.graph.vertices}} (huP : u ∈ inst.toPriceable) (buy : Bool) :
    let G := inst.graph.induced
    let r := bfsRoot inst.graph ht
    let ord := bfsOrder inst.graph
    let cs := childrenOf inst.graph ord u.1
    let Csub : Commitment {v // v ∈ subtreeVerts G r u} :=
      if buy then Commitment.singletonYes ⟨u, mem_subtreeVerts.mpr (isAncestor_refl G r u)⟩
      else Commitment.singletonNo ⟨u, mem_subtreeVerts.mpr (isAncestor_refl G r u)⟩
    optRev (inducedSubgraph G (subtreeVerts G r u))
      (restrictFinset (subtreeVerts G r u) inst.toPriceable) (fun v => inst.toWeight v.1) Csub =
    ∑ i : Fin cs.length,
      let c : {x // x ∈ inst.graph.vertices} :=
        ⟨cs[i], (mem_bfsOrder_of_isTreeBool ht cs[i]).mp
          (childrenOf_subset_ord inst.graph ord u.1 cs[i] (List.getElem_mem i.isLt))⟩
      optRev (inducedSubgraph G (insert u (subtreeVerts G r c)))
        (restrictFinset (insert u (subtreeVerts G r c)) inst.toPriceable)
        (fun v => inst.toWeight v.1)
        (if buy then Commitment.singletonYes ⟨u, Finset.mem_insert_self u _⟩
         else Commitment.singletonNo ⟨u, Finset.mem_insert_self u _⟩) := by
  intro G r ord cs Csub
  have hT : G.IsTree := (isTreeBool_eq_true_iff inst.graph).mp ht
  have hBipSub : (inducedSubgraph G (subtreeVerts G r u)).IsBipartite := by
    obtain ⟨col⟩ := hT.isBipartite
    exact ⟨⟨fun x => col x.1, fun h => col.valid h⟩⟩
  by_cases hcsEmpty : cs.length = 0
  · have hEqSing : subtreeVerts G r u = {u} := by
      ext v
      simp only [mem_subtreeVerts, Finset.mem_singleton]
      constructor
      · intro huv
        by_contra hne
        obtain ⟨c, huc, hucAnc, _⟩ := exists_child_ancestor hT huv hne
        have hcMem : c.1 ∈ cs := (mem_childrenOf_iff_isChild ht).mpr ⟨huc, hucAnc⟩
        have : 0 < cs.length := List.length_pos_of_mem hcMem
        omega
      · rintro rfl; exact isAncestor_refl G r v
    have hsum0 : (∑ i : Fin cs.length,
        let c : {x // x ∈ inst.graph.vertices} :=
          ⟨cs[i], (mem_bfsOrder_of_isTreeBool ht cs[i]).mp
            (childrenOf_subset_ord inst.graph ord u.1 cs[i] (List.getElem_mem i.isLt))⟩
        optRev (inducedSubgraph G (insert u (subtreeVerts G r c)))
          (restrictFinset (insert u (subtreeVerts G r c)) inst.toPriceable)
          (fun v => inst.toWeight v.1)
          (if buy then Commitment.singletonYes ⟨u, Finset.mem_insert_self u _⟩
           else Commitment.singletonNo ⟨u, Finset.mem_insert_self u _⟩)) = WithBot.some 0 := by
      have : IsEmpty (Fin cs.length) := ⟨fun i => absurd i.isLt (by omega)⟩
      exact Fintype.sum_empty _
    rw [hsum0]
    let e : {v // v ∈ subtreeVerts G r u} ≃ {v // v ∈ ({u} : Finset _)} :=
      { toFun := fun x => ⟨x.1, hEqSing ▸ x.2⟩
        invFun := fun y => ⟨y.1, hEqSing.symm ▸ y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hIso : optRev (inducedSubgraph G (subtreeVerts G r u))
        (restrictFinset (subtreeVerts G r u) inst.toPriceable) (fun v => inst.toWeight v.1) Csub =
        optRev (inducedSubgraph G {u}) (restrictFinset {u} inst.toPriceable)
          (fun v => inst.toWeight v.1)
          (if buy then Commitment.singletonYes ⟨u, Finset.mem_singleton_self u⟩
           else Commitment.singletonNo ⟨u, Finset.mem_singleton_self u⟩) := by
      apply iso_optRev_eq e
      · intro _ _; rfl
      · intro _; simp [e, mem_restrictFinset]
      · intro _; rfl
      · intro x; cases buy <;> simp [Csub, e, Subtype.ext_iff]
      · intro x; cases buy <;> simp [Csub, e, Subtype.ext_iff]
    rw [hIso, optRev_singleton_priceable huP inst.toWeight buy]
  · have hpos : 0 < cs.length := Nat.pos_of_ne_zero hcsEmpty
    have hcsNd : cs.Nodup := by
      have hsub : ∀ v ∈ ord, v ∈ inst.graph.vertices :=
        fun v hv => (mem_bfsOrder_of_isTreeBool ht v).mp hv
      have hndR := nodup_buildRootedTreeAux_verts ht hsub (ord.length + 1) u
        ((mem_bfsOrder_of_isTreeBool ht u.1).mpr u.2)
      rw [buildRootedTreeAux_succ, RootedTree.verts_node, List.nodup_cons, List.nodup_flatMap,
        List.pairwise_pmap] at hndR
      rw [List.nodup_iff_pairwise_ne]
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hdisj hEq => ?_) hndR.2.2
      subst hEq
      have haV := hsub a (childrenOf_subset_ord _ _ _ a ha)
      have hrt := RootedTree.root_mem_verts
        (buildRootedTreeAux inst.graph ord hsub ord.length ⟨a, haV⟩)
      exact hdisj haV haV hrt hrt
    let cOf : Fin cs.length → {x // x ∈ inst.graph.vertices} := fun i =>
      ⟨cs[i], (mem_bfsOrder_of_isTreeBool ht cs[i]).mp
        (childrenOf_subset_ord inst.graph ord u.1 cs[i] (List.getElem_mem i.isLt))⟩
    have hcChild (i : Fin cs.length) : G.Adj u (cOf i) ∧ IsAncestor G r u (cOf i) :=
      (mem_childrenOf_iff_isChild ht).mp (List.getElem_mem i.isLt)
    have hBranchSub (i : Fin cs.length) :
        insert u (subtreeVerts G r (cOf i)) ⊆ subtreeVerts G r u := by
      intro v hv
      rw [mem_subtreeVerts]
      rcases Finset.mem_insert.mp hv with rfl | hvSub
      · exact isAncestor_refl G r v
      · exact isAncestor_trans hT (hcChild i).2 (mem_subtreeVerts.mp hvSub)
    have hFindChild : ∀ z : {v // v ∈ subtreeVerts G r u}, z.1 ≠ u →
        ∃ i : Fin cs.length, IsAncestor G r (cOf i) z.1 := fun z hzu => by
      obtain ⟨c, huc, hucAnc, hczAnc⟩ := exists_child_ancestor hT (mem_subtreeVerts.mp z.2) hzu
      have hcMem : c.1 ∈ cs := (mem_childrenOf_iff_isChild ht).mpr ⟨huc, hucAnc⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hcMem
      exact ⟨⟨idx, hidx⟩, (Subtype.ext hget : cOf ⟨idx, hidx⟩ = c).symm ▸ hczAnc⟩
    have hDisjChild : ∀ {i j : Fin cs.length}, i ≠ j →
        ¬IsAncestor G r (cOf i) (cOf j) := fun {i j} hij h12 => by
      have hneC : cOf i ≠ cOf j := fun hEq =>
        hij (Fin.ext ((List.Nodup.getElem_inj_iff hcsNd).mp (congrArg Subtype.val hEq)))
      have ⟨_, hEq⟩ := treePath_child_eq hT (hcChild j).1 (hcChild j).2
      have hciIn := (isAncestor_iff_mem_treePath hT).mp h12
      rw [hEq, Walk.mem_support_append_iff] at hciIn
      rcases hciIn with hru | htail
      · exact (hcChild i).1.ne (isAncestor_antisymm hT (hcChild i).2
          ((isAncestor_iff_mem_treePath hT).mpr hru))
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
          at htail
        rcases htail with hEq' | hEq'
        · exact (hcChild i).1.ne hEq'.symm
        · exact hneC hEq'
    let parts : Fin cs.length → Finset {v // v ∈ subtreeVerts G r u} :=
      fun i => restrictFinset (subtreeVerts G r u) (insert u (subtreeVerts G r (cOf i)))
    have hSplit : IsSplitAt (inducedSubgraph G (subtreeVerts G r u))
        ⟨u, mem_subtreeVerts.mpr (isAncestor_refl G r u)⟩ parts := by
      refine ⟨⟨⟨0, hpos⟩⟩, fun i => by simp [parts, mem_restrictFinset],
        fun x => ?_, fun i j hij x hx1 hx2 => ?_, fun x y hxy => ?_⟩
      · by_cases hxu : x.1 = u
        · exact ⟨⟨0, hpos⟩, by simp [parts, mem_restrictFinset, hxu]⟩
        · obtain ⟨ix, hix⟩ := hFindChild x hxu
          exact ⟨ix, by simp [parts, mem_restrictFinset, mem_subtreeVerts, hix]⟩
      · apply Subtype.ext
        rcases Finset.mem_insert.mp (mem_restrictFinset.mp hx1) with hxu | hxi
        · exact hxu
        · rcases Finset.mem_insert.mp (mem_restrictFinset.mp hx2) with hxu | hxj
          · exact hxu
          · rcases isAncestor_total_of_ancestors hT (mem_subtreeVerts.mp hxi)
              (mem_subtreeVerts.mp hxj) with h12 | h21
            · exact absurd h12 (hDisjChild hij)
            · exact absurd h21 (hDisjChild hij.symm)
      · by_cases hxu : x.1 = u
        · have hyAnc : IsAncestor G r u y.1 := mem_subtreeVerts.mp y.2
          have hadjUY : G.Adj u y.1 := by
            have h1 : G.Adj x.1 y.1 := hxy
            rwa [hxu] at h1
          have hyMem : y.1.1 ∈ cs := (mem_childrenOf_iff_isChild ht).mpr ⟨hadjUY, hyAnc⟩
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hyMem
          have hcEq : cOf ⟨idx, hidx⟩ = y.1 := Subtype.ext hget
          exact ⟨⟨idx, hidx⟩, by simp [parts, mem_restrictFinset, hxu],
            by simp [parts, mem_restrictFinset, mem_subtreeVerts, hcEq, isAncestor_refl G r y.1]⟩
        · by_cases hyu : y.1 = u
          · have hxAnc : IsAncestor G r u x.1 := mem_subtreeVerts.mp x.2
            have hadjUX : G.Adj u x.1 := by
              have h1 : G.Adj y.1 x.1 := hxy.symm
              rwa [hyu] at h1
            have hxMem : x.1.1 ∈ cs := (mem_childrenOf_iff_isChild ht).mpr ⟨hadjUX, hxAnc⟩
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hxMem
            have hcEq : cOf ⟨idx, hidx⟩ = x.1 := Subtype.ext hget
            exact ⟨⟨idx, hidx⟩,
              by simp [parts, mem_restrictFinset, mem_subtreeVerts, hcEq, isAncestor_refl G r x.1],
              by simp [parts, mem_restrictFinset, hyu]⟩
          · obtain ⟨ix, hix⟩ := hFindChild x hxu
            refine ⟨ix, by simp [parts, mem_restrictFinset, mem_subtreeVerts, hix], ?_⟩
            simp only [parts, mem_restrictFinset, Finset.mem_insert, mem_subtreeVerts]
            right
            by_contra hyNot
            have hxEqC : x.1 = cOf ix := subtreeVerts_cut_edge hT hix hyNot hxy
            rcases isAncestor_or_of_adj hT r hxy with hxyAnc | hyxAnc
            · exact hyNot (isAncestor_trans hT hix hxyAnc)
            · have ⟨_, hEq⟩ := treePath_child_eq hT (hcChild ix).1 (hcChild ix).2
              have hycAnc : IsAncestor G r y.1 (cOf ix) := by rw [← hxEqC]; exact hyxAnc
              have hyIn := (isAncestor_iff_mem_treePath hT).mp hycAnc
              rw [hEq, Walk.mem_support_append_iff] at hyIn
              rcases hyIn with hyRu | htail
              · exact hyu (isAncestor_antisymm hT ((isAncestor_iff_mem_treePath hT).mpr hyRu)
                  (mem_subtreeVerts.mp y.2))
              · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at htail
                rcases htail with hEqU | hEqC
                · exact hyu hEqU
                · exact hyNot (hEqC ▸ isAncestor_refl G r _)
    have hCsubHas : Csub.HasAt ⟨u, mem_subtreeVerts.mpr (isAncestor_refl G r u)⟩ := by
      cases buy <;> simp [Csub, Commitment.hasAt_iff]
    rw [optRev_split_at_priceable hBipSub hSplit
      (restrictFinset (subtreeVerts G r u) inst.toPriceable)
      (fun v => inst.toWeight v.1) Csub (mem_restrictFinset.mpr huP) hCsubHas]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact optRev_induced_sub_eq (G := G) (hBranchSub i) inst.toPriceable inst.toWeight Csub
      (if buy then Commitment.singletonYes ⟨u, Finset.mem_insert_self u _⟩
       else Commitment.singletonNo ⟨u, Finset.mem_insert_self u _⟩)
      (fun x => by cases buy <;> simp [Csub, Subtype.ext_iff])
      (fun x => by cases buy <;> simp [Csub, Subtype.ext_iff])

private lemma mem_fixedReach_iff_canSee (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    {u : {x // x ∈ inst.graph.vertices}} (huNotP : u ∉ inst.toPriceable)
    (v : {x // x ∈ inst.graph.vertices}) :
    v.1 ∈ fixedReach inst u.1 ↔
      v ∉ inst.toPriceable ∧ CanSee inst.graph.induced inst.toPriceable u v := by
  have hT : inst.graph.induced.IsTree := (isTreeBool_eq_true_iff inst.graph).mp ht
  have huNotP' : u.1 ∉ inst.priceable := fun h =>
    huNotP ((StackelbergVCTreeInstance.mem_toPriceable inst u).mpr h)
  rw [mem_fixedReach_iff inst u.2 huNotP' v.1, canSee_iff_treePath hT]
  constructor
  · rintro ⟨_, p, hp⟩
    have hvNotP : v ∉ inst.toPriceable := fun hvP =>
      hp v (Walk.end_mem_support p) ((StackelbergVCTreeInstance.mem_toPriceable inst v).mp hvP)
    refine ⟨hvNotP, fun x hx _ _ hxP => ?_⟩
    have hpathEq : (treePath hT u v).1 = p.toPath.1 :=
      treePath_eq_of_isPath hT p.toPath.1 p.toPath.2
    rw [hpathEq] at hx
    exact hp x (Walk.support_toPath_subset_support p hx)
      ((StackelbergVCTreeInstance.mem_toPriceable inst x).mp hxP)
  · rintro ⟨hvNotP, hsee⟩
    refine ⟨v.2, (treePath hT u v).1, fun x hx hxP => ?_⟩
    have hxP' : x ∈ inst.toPriceable := (StackelbergVCTreeInstance.mem_toPriceable inst x).mpr hxP
    by_cases hxu : x = u
    · exact huNotP (hxu ▸ hxP')
    · by_cases hxv : x = v
      · exact hvNotP (hxv ▸ hxP')
      · exact hsee x hx hxu hxv hxP'

private lemma mem_visiblePriceableList_iff_canSee (inst : StackelbergVCTreeInstance)
    {u : {x // x ∈ inst.graph.vertices}} (huNotP : u ∉ inst.toPriceable)
    (q : {x // x ∈ inst.graph.vertices}) :
    q.1 ∈ visiblePriceableList inst u.1 ↔
      q ∈ inst.toPriceable ∧ CanSee inst.graph.induced inst.toPriceable u q := by
  have huNotP' : u.1 ∉ inst.priceable := fun h =>
    huNotP ((StackelbergVCTreeInstance.mem_toPriceable inst u).mpr h)
  rw [mem_visiblePriceableList_iff inst u.2 huNotP' q.1]
  constructor
  · rintro ⟨_, hvis⟩; exact mem_visiblePriceable.mp hvis
  · intro h; exact ⟨q.2, mem_visiblePriceable.mpr h⟩

/-- Helper: in a branch `(u, c)` (`u ∈ P`, child `c` of `u`), any vertex `v ≠ u` visible from `c`
lies strictly inside `subtreeVerts G r c` and sees `u`. -/
private lemma branch_canSee_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {P : Finset V} {r u c v : V} (huP : u ∈ P) (hcNotP : c ∉ P)
    (hadj : T.Adj u c) (hanc : IsAncestor T r u c) (hvu : v ≠ u) :
    CanSee T P c v ↔ IsAncestor T r c v ∧ CanSee T P u v := by
  have hpathOfAnc : IsAncestor T r c v →
      (treePath hT u v).1 = Walk.cons hadj (treePath hT c v).1 := fun hcv => by
    have huNot : u ∉ (treePath hT c v).1.support :=
      (isAncestor_child_iff_not_mem_treePath hT hadj hanc).mp hcv
    exact treePath_eq_of_isPath hT _ (Walk.IsPath.cons (treePath hT c v).2 huNot)
  constructor
  · intro hsee
    have huNot : u ∉ (treePath hT c v).1.support := by
      intro huIn
      exact (canSee_iff_treePath hT).mp hsee u huIn hadj.ne hvu.symm huP
    have hcv : IsAncestor T r c v := (isAncestor_child_iff_not_mem_treePath hT hadj hanc).mpr huNot
    refine ⟨hcv, (canSee_iff_treePath hT).mpr fun x hx hxu hxv hxP => ?_⟩
    rw [hpathOfAnc hcv, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hxu rfl
    · exact (canSee_iff_treePath hT).mp hsee x hx' (fun h => hcNotP (h ▸ hxP)) hxv hxP
  · rintro ⟨hcv, hseeU⟩
    rw [canSee_iff_treePath hT] at hseeU ⊢
    intro x hx _ hxv hxP
    have hxu : x ≠ u := fun h =>
      (isAncestor_child_iff_not_mem_treePath hT hadj hanc).mp hcv (h ▸ hx)
    have hxU : x ∈ (treePath hT u v).1.support := by
      rw [hpathOfAnc hcv, Walk.support_cons]; exact List.mem_cons_of_mem u hx
    exact hseeU x hxU hxu hxv hxP

/-- Exact correspondence between `branchBorderList` and the priceable frontier of `(u, c)`. -/
theorem mem_branchBorderList_iff (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    (hInd : inst.graph.induced.IsIndepSet (inst.toPriceable : Set _))
    {u c : {x // x ∈ inst.graph.vertices}} (huP : u ∈ inst.toPriceable)
    (hcChild : c.1 ∈ childrenOf inst.graph (bfsOrder inst.graph) u.1) :
    let G := inst.graph.induced
    let P := inst.toPriceable
    let r := bfsRoot inst.graph ht
    let comp := canSeeFilter G P u (insert u (subtreeVerts G r c))
    ∀ q : {x // x ∈ inst.graph.vertices},
      q.1 ∈ branchBorderList inst u.1 c.1 ↔ q ∈ (comp ∩ P).erase u := by
  intro G P r comp
  have hT : G.IsTree := (isTreeBool_eq_true_iff inst.graph).mp ht
  have ⟨hadj, hanc⟩ := (mem_childrenOf_iff_isChild ht).mp hcChild
  have hcNotP : c ∉ P := fun hcP => hInd huP hcP hadj.ne hadj
  intro q
  rw [branchBorderList_eq_filter]
  simp only [List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne,
    comp, Finset.mem_erase, Finset.mem_inter, mem_canSeeFilter, Finset.mem_insert, mem_subtreeVerts]
  rw [mem_visiblePriceableList_iff_canSee inst hcNotP q]
  constructor
  · rintro ⟨⟨hqP, hseeC⟩, hqu⟩
    have hqu' : q ≠ u := fun h => hqu (congrArg Subtype.val h)
    have ⟨hcq, hseeU⟩ := (branch_canSee_iff hT huP hcNotP hadj hanc hqu').mp hseeC
    exact ⟨hqu', ⟨Or.inr hcq, hseeU⟩, hqP⟩
  · rintro ⟨hqu', ⟨hEq | hcq, hseeU⟩, hqP⟩
    · exact absurd hEq hqu'
    · have hseeC := (branch_canSee_iff hT huP hcNotP hadj hanc hqu').mpr ⟨hcq, hseeU⟩
      exact ⟨⟨hqP, hseeC⟩, fun h => hqu' (Subtype.ext h)⟩

/-- Exact correspondence between `branchCompVerts` and `canSeeFilter G P u (insert u T_c)`. -/
theorem compVertsFinset_branchCompVerts (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    (hInd : inst.graph.induced.IsIndepSet (inst.toPriceable : Set _))
    {u c : {x // x ∈ inst.graph.vertices}} (huP : u ∈ inst.toPriceable)
    (hcChild : c.1 ∈ childrenOf inst.graph (bfsOrder inst.graph) u.1) :
    let G := inst.graph.induced
    let P := inst.toPriceable
    let r := bfsRoot inst.graph ht
    compVertsFinset inst (branchCompVerts inst (bfsOrder inst.graph) u.1 c.1) =
      canSeeFilter G P u (insert u (subtreeVerts G r c)) := by
  intro G P r
  have hT : G.IsTree := (isTreeBool_eq_true_iff inst.graph).mp ht
  have ⟨hadj, hanc⟩ := (mem_childrenOf_iff_isChild ht).mp hcChild
  have hcNotP : c ∉ P := fun hcP => hInd huP hcP hadj.ne hadj
  ext v
  rw [mem_compVertsFinset, branchCompVerts_eq_filter]
  simp only [List.mem_filter, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
    mem_canSeeFilter, Finset.mem_insert, mem_subtreeVerts]
  have hvOrd : v.1 ∈ bfsOrder inst.graph := (mem_bfsOrder_of_isTreeBool ht v.1).mpr v.2
  simp only [hvOrd, true_and]
  rw [mem_fixedReach_iff_canSee inst ht hcNotP v,
    mem_branchBorderList_iff inst ht hInd huP hcChild v]
  simp only [Finset.mem_erase, Finset.mem_inter, mem_canSeeFilter, Finset.mem_insert,
    mem_subtreeVerts]
  by_cases hvu : v = u
  · subst hvu; simp [canSee_refl]
  · have hvuVal : v.1 ≠ u.1 := fun h => hvu (Subtype.ext h)
    simp only [hvuVal, false_or, hvu, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro (⟨_, hseeC⟩ | ⟨⟨hcv, hseeU⟩, _⟩)
      · exact (branch_canSee_iff hT huP hcNotP hadj hanc hvu).mp hseeC
      · exact ⟨hcv, hseeU⟩
    · rintro ⟨hcv, hseeU⟩
      by_cases hvP : v ∈ P
      · exact Or.inr ⟨⟨hcv, hseeU⟩, hvP⟩
      · exact Or.inl ⟨hvP, (branch_canSee_iff hT huP hcNotP hadj hanc hvu).mpr ⟨hcv, hseeU⟩⟩

/-- `branchCompVerts` is an upward-closed BFS-filtered component. -/
theorem branch_visComp_isUpwardClosed (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    (hInd : inst.graph.induced.IsIndepSet (inst.toPriceable : Set _))
    {u c : {x // x ∈ inst.graph.vertices}} (huP : u ∈ inst.toPriceable)
    (hcChild : c.1 ∈ childrenOf inst.graph (bfsOrder inst.graph) u.1) :
    IsUpwardClosedComp inst (branchCompVerts inst (bfsOrder inst.graph) u.1 c.1) := by
  let G := inst.graph.induced
  let P := inst.toPriceable
  let r := bfsRoot inst.graph ht
  have hT : G.IsTree := (isTreeBool_eq_true_iff inst.graph).mp ht
  have ⟨hadj, hanc⟩ := (mem_childrenOf_iff_isChild ht).mp hcChild
  have hCompEq := compVertsFinset_branchCompVerts inst ht hInd huP hcChild
  have huIn : u.1 ∈ branchCompVerts inst (bfsOrder inst.graph) u.1 c.1 := by
    rw [← mem_compVertsFinset, hCompEq]
    simp [canSee_refl]
  have hne : branchCompVerts inst (bfsOrder inst.graph) u.1 c.1 ≠ [] :=
    List.ne_nil_of_mem huIn
  have hHeadEq : (branchCompVerts inst (bfsOrder inst.graph) u.1 c.1).headD 0 = u.1 := by
    cases h : branchCompVerts inst (bfsOrder inst.graph) u.1 c.1 with
    | nil => exact absurd h hne
    | cons a rest =>
      simp only [List.headD_cons]
      have haMem : a ∈ branchCompVerts inst (bfsOrder inst.graph) u.1 c.1 := h ▸ List.mem_cons_self
      have haVert : a ∈ inst.graph.vertices :=
        (mem_bfsOrder_of_isTreeBool ht a).mp (by
          rw [branchCompVerts_eq_filter] at haMem
          exact (List.mem_filter.mp haMem).1)
      have haVis : (⟨a, haVert⟩ : {x // x ∈ inst.graph.vertices}) ∈
          canSeeFilter G P u (insert u (subtreeVerts G r c)) := by
        rw [← hCompEq, mem_compVertsFinset]; exact haMem
      by_contra hneA
      have haAnc : IsAncestor G r u ⟨a, haVert⟩ := by
        rcases Finset.mem_insert.mp (mem_canSeeFilter.mp haVis).1 with hEq | hsub
        · exact absurd (congrArg Subtype.val hEq) hneA
        · exact isAncestor_trans hT hanc (mem_subtreeVerts.mp hsub)
      have hidxLt : (bfsOrder inst.graph).idxOf u.1 < (bfsOrder inst.graph).idxOf a :=
        idxOf_lt_of_isAncestor ht haAnc (fun hEq => hneA (congrArg Subtype.val hEq).symm)
      have hfiltIdx : ∀ {l : List ℕ} (p : ℕ → Bool), l.Nodup →
          ∀ {x y : ℕ} {tl : List ℕ}, l.filter p = x :: tl → y ∈ l.filter p →
          l.idxOf x ≤ l.idxOf y := by
        intro l p hnd x y tl hcons hy
        induction l generalizing tl with
        | nil => simp at hcons
        | cons z zs ih =>
          rw [List.nodup_cons] at hnd
          by_cases hpz : p z = true
          · simp only [List.filter_cons, hpz, ↓reduceIte, List.cons.injEq] at hcons
            rcases hcons with ⟨rfl, _⟩
            simp [List.idxOf_cons_self]
          · have hpzF : p z = false := Bool.eq_false_iff.mpr hpz
            simp only [List.filter_cons, hpzF, Bool.false_eq_true, ↓reduceIte] at hcons hy
            have hxz : x ≠ z := fun h =>
              hnd.1 (h ▸ (List.mem_filter.mp (hcons ▸ List.mem_cons_self)).1)
            have hyz : y ≠ z := fun h => hnd.1 (h ▸ (List.mem_filter.mp hy).1)
            simp only [List.idxOf_cons_ne _ (Ne.symm hxz), List.idxOf_cons_ne _ (Ne.symm hyz)]
            exact Nat.succ_le_succ (ih hnd.2 hcons hy)
      rw [branchCompVerts_eq_filter] at h huIn
      have hle := hfiltIdx _ (bfsOrder_nodup inst.graph) h huIn
      omega
  refine ⟨⟨_, branchCompVerts_eq_filter ..⟩, hne, fun v hv hneHead p hpOrd hlt hadjP => ?_⟩
  rw [hHeadEq] at hneHead
  have hvVert : v ∈ inst.graph.vertices :=
    (mem_bfsOrder_of_isTreeBool ht v).mp (by
      rw [branchCompVerts_eq_filter] at hv
      exact (List.mem_filter.mp hv).1)
  have hpVert : p ∈ inst.graph.vertices := (mem_bfsOrder_of_isTreeBool ht p).mp hpOrd
  let vN : {x // x ∈ inst.graph.vertices} := ⟨v, hvVert⟩
  let pN : {x // x ∈ inst.graph.vertices} := ⟨p, hpVert⟩
  have hvVis : vN ∈ canSeeFilter G P u (insert u (subtreeVerts G r c)) := by
    rw [← hCompEq, mem_compVertsFinset]; exact hv
  have ⟨hvBranch, hseeUv⟩ := mem_canSeeFilter.mp hvVis
  have hcv : IsAncestor G r c vN := by
    rcases Finset.mem_insert.mp hvBranch with hEq | hsub
    · exact absurd (congrArg Subtype.val hEq) hneHead
    · exact mem_subtreeVerts.mp hsub
  have hadjPN : G.Adj pN vN := Graph.induced_adj.mpr hadjP
  have hpvAnc : IsAncestor G r pN vN := (adj_idxOf_lt_iff_isAncestor ht hadjPN).mp hlt
  rw [← mem_compVertsFinset (v := pN), hCompEq]
  by_cases hpu : pN = u
  · subst hpu; simp [canSee_refl]
  · have hcp : IsAncestor G r c pN := by
      rcases isAncestor_total_of_ancestors hT hcv hpvAnc with hcp | hpc
      · exact hcp
      · have ⟨_, hrcEq⟩ := treePath_child_eq hT hadj hanc
        have hpIn := (isAncestor_iff_mem_treePath hT).mp hpc
        rw [hrcEq, Walk.mem_support_append_iff] at hpIn
        rcases hpIn with hpRu | htail
        · have huvAnc := isAncestor_trans hT hanc hcv
          have ⟨_, hrvEq⟩ := treePath_child_eq hT hadjPN hpvAnc
          have huIn := (isAncestor_iff_mem_treePath hT).mp huvAnc
          rw [hrvEq, Walk.mem_support_append_iff] at huIn
          have hup : IsAncestor G r u pN := by
            rcases huIn with huRp | htail
            · exact (isAncestor_iff_mem_treePath hT).mpr huRp
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at htail
              rcases htail with hEq | hEq
              · exact absurd hEq.symm hpu
              · exact absurd (congrArg Subtype.val hEq).symm hneHead
          exact absurd (isAncestor_antisymm hT hup ((isAncestor_iff_mem_treePath hT).mpr hpRu))
            (Ne.symm hpu)
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
            at htail
          rcases htail with hEq | hEq
          · exact absurd hEq hpu
          · exact hEq ▸ isAncestor_refl _ _ _
    rw [mem_canSeeFilter]
    refine ⟨Finset.mem_insert_of_mem (mem_subtreeVerts.mpr hcp), ?_⟩
    rw [canSee_iff_treePath hT] at hseeUv ⊢
    intro x hx hxu hxp hxP
    have hup := isAncestor_trans hT hanc hcp
    have hxv : x ≠ vN := fun h => by
      have hxAncP : IsAncestor G r vN pN := by
        rw [isAncestor_iff_mem_treePath hT,
          ← treePath_append_of_mem hT ((isAncestor_iff_mem_treePath hT).mp hup),
          Walk.mem_support_append_iff]
        exact Or.inr (h ▸ hx)
      exact hadjPN.ne (isAncestor_antisymm hT hpvAnc hxAncP)
    have hpOnUv : pN ∈ (treePath hT u vN).1.support := by
      have huv := isAncestor_trans hT hup hpvAnc
      have h1 := (isAncestor_iff_mem_treePath hT).mp huv
      have h2 := (isAncestor_iff_mem_treePath hT).mp hpvAnc
      rw [← treePath_append_of_mem hT h1, Walk.mem_support_append_iff] at h2
      rcases h2 with hpRu | hpUv
      · exact absurd (isAncestor_antisymm hT hup ((isAncestor_iff_mem_treePath hT).mpr hpRu))
          (Ne.symm hpu)
      · exact hpUv
    have hxUv : x ∈ (treePath hT u vN).1.support := by
      rw [← treePath_append_of_mem hT hpOnUv, Walk.mem_support_append_iff]
      exact Or.inl hx
    exact hseeUv x hxUv hxu hxv hxP

/-- Size bound: `1 + (branchBorderList inst u c).length ≤ treeVisibility inst`. -/
theorem branchBorderList_len_le (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    (hInd : inst.graph.induced.IsIndepSet (inst.toPriceable : Set _))
    {u c : {x // x ∈ inst.graph.vertices}} (huP : u ∈ inst.toPriceable)
    (hcChild : c.1 ∈ childrenOf inst.graph (bfsOrder inst.graph) u.1) :
    1 + (branchBorderList inst u.1 c.1).length ≤ treeVisibility inst := by
  have ⟨hadj, _⟩ := (mem_childrenOf_iff_isChild ht).mp hcChild
  have hcNotP : c ∉ inst.toPriceable := fun hcP => hInd huP hcP hadj.ne hadj
  have hnd := nodup_visiblePriceableList inst c.1
  have huMem : u.1 ∈ visiblePriceableList inst c.1 :=
    (mem_visiblePriceableList_iff_canSee inst hcNotP u).mpr ⟨huP, canSee_of_adj _ hadj.symm⟩
  have hlenDrop : ∀ {l : List ℕ} {a : ℕ}, l.Nodup → a ∈ l →
      1 + (l.filter fun x => !(x == a)).length = l.length := by
    intro l a
    induction l with
    | nil => intro _ h; simp at h
    | cons x rest ih =>
      intro hndL hmem
      rw [List.nodup_cons] at hndL
      rcases List.mem_cons.mp hmem with hEq | hrest
      · subst hEq
        have hnot : ∀ y ∈ rest, (!(y == a)) = true := fun y hy => by
          rw [Bool.not_eq_true', beq_eq_false_iff_ne]
          exact fun h => hndL.1 (h ▸ hy)
        rw [List.filter_cons_of_neg (by simp), List.filter_eq_self.mpr hnot]
        simp; omega
      · have hne : x ≠ a := fun h => hndL.1 (h ▸ hrest)
        simp only [List.filter_cons, beq_eq_false_iff_ne.mpr hne, Bool.not_false, ↓reduceIte,
          List.length_cons]
        have := ih hndL.2 hrest
        omega
  have hEq := hlenDrop hnd huMem
  have hcNotP' : c.1 ∉ inst.priceable := fun h =>
    hcNotP ((StackelbergVCTreeInstance.mem_toPriceable inst c).mpr h)
  have hVisLen : (visiblePriceableList inst c.1).length =
      (visiblePriceable inst.graph.induced inst.toPriceable c).card :=
    length_visiblePriceableList_eq inst c.2 hcNotP'
  have hVisLe : (visiblePriceable inst.graph.induced inst.toPriceable c).card ≤
      treeVisibility inst := by
    rw [treeVisibility_eq]
    exact card_visiblePriceable_le_visibilityNum inst.graph.induced inst.toPriceable hcNotP
  rw [branchBorderList_eq_filter]
  omega

/-- Helper: a vertex `v ∈ insert u (subtreeVerts G r c)` sees `u` iff no priceable strict
descendant of `u` in `subtreeVerts G r c` is a strict ancestor of `v`. -/
private lemma mem_branchComp_iff_no_priceable_anc {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {P : Finset V} {r u c v : V}
    (hadj : T.Adj u c) (hanc : IsAncestor T r u c) (hv : v ∈ insert u (subtreeVerts T r c)) :
    v ∈ canSeeFilter T P u (insert u (subtreeVerts T r c)) ↔
      ∀ p ∈ P, p ≠ u → p ≠ v → IsAncestor T r c p → ¬IsAncestor T r p v := by
  simp only [mem_canSeeFilter, hv, true_and, canSee_iff_treePath hT]
  constructor
  · intro hsee p hpP hpu hpv hcp hpvAnc
    have hup := isAncestor_trans hT hanc hcp
    have huv := isAncestor_trans hT hup hpvAnc
    have hpUv : p ∈ (treePath hT u v).1.support := by
      have h1 := (isAncestor_iff_mem_treePath hT).mp huv
      have h3 := (isAncestor_iff_mem_treePath hT).mp hpvAnc
      rw [← treePath_append_of_mem hT h1, Walk.mem_support_append_iff] at h3
      rcases h3 with hpRu | hpUv
      · exact absurd (isAncestor_antisymm hT hup ((isAncestor_iff_mem_treePath hT).mpr hpRu)).symm
          hpu
      · exact hpUv
    exact hsee p hpUv hpu hpv hpP
  · intro hno x hx hxu hxv hxP
    have hvu : v ≠ u := fun hEq => by
      subst hEq
      rw [treePath_self hT, Walk.support_nil, List.mem_singleton] at hx
      exact hxu hx
    have hcv : IsAncestor T r c v := by
      rcases Finset.mem_insert.mp hv with rfl | hsub
      · exact absurd rfl hvu
      · exact mem_subtreeVerts.mp hsub
    have hpathUv : (treePath hT u v).1 = Walk.cons hadj (treePath hT c v).1 :=
      treePath_eq_of_isPath hT _
        (Walk.IsPath.cons (treePath hT c v).2
          ((isAncestor_child_iff_not_mem_treePath hT hadj hanc).mp hcv))
    rw [hpathUv, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hxu rfl
    · have hcx : IsAncestor T r c x := by
        have h1 := (isAncestor_iff_mem_treePath hT).mp hcv
        have hpath : ((treePath hT r c).1.append (treePath hT c x).1).IsPath := by
          refine isPath_append_of_inter (treePath hT r c).2 (treePath hT c x).2 fun y hy1 hy2 => ?_
          have hy2' : y ∈ (treePath hT c v).1.support := by
            rw [← treePath_append_of_mem hT hx', Walk.mem_support_append_iff]; exact Or.inl hy2
          exact treePath_inter_singleton_of_mem hT h1 hy1 hy2'
        rw [isAncestor_iff_mem_treePath hT, treePath_eq_of_isPath hT _ hpath,
          Walk.mem_support_append_iff]
        exact Or.inl (Walk.end_mem_support _)
      have hxvAnc : IsAncestor T r x v := by
        rw [isAncestor_iff_mem_treePath hT,
          ← treePath_append_of_mem hT ((isAncestor_iff_mem_treePath hT).mp hcv),
          Walk.mem_support_append_iff]
        exact Or.inr hx'
      exact hno x hxP hxu hxv hcx hxvAnc

/-- `VisCompSplitData` for a branch `(u, c)` (`u ∈ P`, child `c` of `u`). -/
theorem branch_visCompSplitData (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    {u c : {x // x ∈ inst.graph.vertices}}
    (hcChild : c.1 ∈ childrenOf inst.graph (bfsOrder inst.graph) u.1) :
    let G := inst.graph.induced
    let P := inst.toPriceable
    let r := bfsRoot inst.graph ht
    let comp := canSeeFilter G P u (insert u (subtreeVerts G r c))
    VisCompSplitData G P r (insert u (subtreeVerts G r c)) comp ((comp ∩ P).erase u) := by
  intro G P r comp
  have hT : G.IsTree := (isTreeBool_eq_true_iff inst.graph).mp ht
  have ⟨hadj, hanc⟩ := (mem_childrenOf_iff_isChild ht).mp hcChild
  have hBorderAnc : ∀ q ∈ (comp ∩ P).erase u,
      q ∈ P ∧ q ≠ u ∧ IsAncestor G r c q ∧ CanSee G P u q := fun q hq => by
    simp only [comp, Finset.mem_erase, Finset.mem_inter, mem_canSeeFilter, Finset.mem_insert,
      mem_subtreeVerts] at hq
    rcases hq with ⟨hqu, ⟨hEq | hcq, hsee⟩, hqP⟩
    · exact absurd hEq hqu
    · exact ⟨hqP, hqu, hcq, hsee⟩
  refine ⟨fun _ hx => (mem_canSeeFilter.mp hx).1,
    fun q hq => (Finset.mem_inter.mp (Finset.mem_erase.mp hq).2).1,
    fun q hq => (hBorderAnc q hq).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq v hv
    exact Finset.mem_insert_of_mem
      (mem_subtreeVerts.mpr (isAncestor_trans hT (hBorderAnc q hq).2.2.1 (mem_subtreeVerts.mp hv)))
  · intro q₁ hq₁ q₂ hq₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases isAncestor_total_of_ancestors hT (mem_subtreeVerts.mp hv₁) (mem_subtreeVerts.mp hv₂) with
      h12 | h21
    · exact ((mem_branchComp_iff_no_priceable_anc hT hadj hanc
        (Finset.mem_insert_of_mem (mem_subtreeVerts.mpr (hBorderAnc q₂ hq₂).2.2.1))).mp
        (Finset.mem_inter.mp (Finset.mem_erase.mp hq₂).2).1)
        q₁ (hBorderAnc q₁ hq₁).1 (hBorderAnc q₁ hq₁).2.1 hne (hBorderAnc q₁ hq₁).2.2.1 h12
    · exact ((mem_branchComp_iff_no_priceable_anc hT hadj hanc
        (Finset.mem_insert_of_mem (mem_subtreeVerts.mpr (hBorderAnc q₁ hq₁).2.2.1))).mp
        (Finset.mem_inter.mp (Finset.mem_erase.mp hq₁).2).1)
        q₂ (hBorderAnc q₂ hq₂).1 (hBorderAnc q₂ hq₂).2.1 hne.symm (hBorderAnc q₂ hq₂).2.2.1 h21
  · intro q hq
    ext v
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hvVis, hvSub⟩
      by_contra hne
      exact ((mem_branchComp_iff_no_priceable_anc hT hadj hanc (mem_canSeeFilter.mp hvVis).1).mp
        hvVis) q (hBorderAnc q hq).1 (hBorderAnc q hq).2.1 (Ne.symm hne) (hBorderAnc q hq).2.2.1
        (mem_subtreeVerts.mp hvSub)
    · rintro rfl
      exact ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hq).2).1,
        mem_subtreeVerts.mpr (isAncestor_refl G r v)⟩
  · ext v
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro hvB
      by_cases hvVis : v ∈ comp
      · exact Or.inl hvVis
      · right
        classical
        have hEx := (mem_branchComp_iff_no_priceable_anc hT hadj hanc hvB).not.mp hvVis
        push Not at hEx
        let cands : Finset {x // x ∈ inst.graph.vertices} :=
          P.filter fun p => p ≠ u ∧ IsAncestor G r c p ∧ IsAncestor G r p v
        have hCandsNE : cands.Nonempty := by
          obtain ⟨p, hpP, hpu, _, hcp, hpv⟩ := hEx
          exact ⟨p, Finset.mem_filter.mpr ⟨hpP, hpu, hcp, hpv⟩⟩
        obtain ⟨q, hqC, hqMin⟩ :=
          Finset.exists_min_image cands (fun p => (bfsOrder inst.graph).idxOf p.1) hCandsNE
        have ⟨hqP, hqu, hcq, hqv⟩ := Finset.mem_filter.mp hqC
        have hqVis : q ∈ comp := by
          rw [mem_branchComp_iff_no_priceable_anc hT hadj hanc
            (Finset.mem_insert_of_mem (mem_subtreeVerts.mpr hcq))]
          intro p hpP hpu hpq hcp hpqAnc
          have hpC : p ∈ cands :=
            Finset.mem_filter.mpr ⟨hpP, hpu, hcp, isAncestor_trans hT hpqAnc hqv⟩
          have hlt := idxOf_lt_of_isAncestor ht hpqAnc hpq
          have hle := hqMin p hpC
          omega
        exact ⟨q, Finset.mem_erase.mpr ⟨hqu, Finset.mem_inter.mpr ⟨hqVis, hqP⟩⟩,
          mem_subtreeVerts.mpr hqv⟩
    · rintro (hvVis | ⟨q, hqB, hvSub⟩)
      · exact (mem_canSeeFilter.mp hvVis).1
      · exact Finset.mem_insert_of_mem
          (mem_subtreeVerts.mpr (isAncestor_trans hT (hBorderAnc q hqB).2.2.1
            (mem_subtreeVerts.mp hvSub)))
  · intro q _ a ha b _ hb hab
    exact subtreeVerts_cut_edge hT (mem_subtreeVerts.mp ha)
      (fun h => hb (mem_subtreeVerts.mpr h)) hab

/-- Fixed-price root visibility component vertex list. -/
def rootCompVerts (inst : StackelbergVCTreeInstance) : List ℕ :=
  let ord := bfsOrder inst.graph
  let r := ord.headD 0
  let reach := fixedReach inst r
  let border := visiblePriceableList inst r
  ord.filter fun v => reach.contains v || border.contains v

theorem rootCompVerts_eq_filter (inst : StackelbergVCTreeInstance) :
    rootCompVerts inst =
      let ord := bfsOrder inst.graph
      let r := ord.headD 0
      ord.filter fun v =>
        (fixedReach inst r).contains v || (visiblePriceableList inst r).contains v := by rfl

/-- Exact correspondence between `rootCompVerts` and `canSeeFilter G P r Finset.univ`. -/
theorem compVertsFinset_rootCompVerts (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    (hrNotP : bfsRoot inst.graph ht ∉ inst.toPriceable) :
    compVertsFinset inst (rootCompVerts inst) =
      canSeeFilter inst.graph.induced inst.toPriceable (bfsRoot inst.graph ht) Finset.univ := by
  let r := bfsRoot inst.graph ht
  have hrHead : (bfsOrder inst.graph).headD 0 = r.1 := (bfsRoot_val_eq_headD inst.graph ht).symm
  ext v
  rw [mem_compVertsFinset]
  simp only [rootCompVerts, hrHead, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem,
    mem_canSeeFilter, Finset.mem_univ, true_and]
  have hvOrd : v.1 ∈ bfsOrder inst.graph := (mem_bfsOrder_of_isTreeBool ht v.1).mpr v.2
  simp only [hvOrd, true_and]
  rw [mem_fixedReach_iff_canSee inst ht hrNotP v,
    mem_visiblePriceableList_iff_canSee inst hrNotP v]
  by_cases hvP : v ∈ inst.toPriceable <;> simp [hvP]

/-- `rootCompVerts` is an upward-closed BFS-filtered component when `r ∉ P`. -/
theorem root_visComp_isUpwardClosed (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    (hrNotP : bfsRoot inst.graph ht ∉ inst.toPriceable) :
    IsUpwardClosedComp inst (rootCompVerts inst) := by
  let G := inst.graph.induced
  let P := inst.toPriceable
  let r := bfsRoot inst.graph ht
  have hT : G.IsTree := (isTreeBool_eq_true_iff inst.graph).mp ht
  have hCompEq := compVertsFinset_rootCompVerts inst ht hrNotP
  have hrIn : r.1 ∈ rootCompVerts inst := by
    rw [← mem_compVertsFinset, hCompEq, mem_canSeeFilter]
    exact ⟨Finset.mem_univ _, canSee_refl _ _ _⟩
  have hne : rootCompVerts inst ≠ [] := List.ne_nil_of_mem hrIn
  refine ⟨⟨_, rfl⟩, hne, fun v hv _ p hpOrd hlt hadjP => ?_⟩
  have hvVert : v ∈ inst.graph.vertices :=
    (mem_bfsOrder_of_isTreeBool ht v).mp (by
      dsimp only [rootCompVerts] at hv
      exact (List.mem_filter.mp hv).1)
  have hpVert : p ∈ inst.graph.vertices := (mem_bfsOrder_of_isTreeBool ht p).mp hpOrd
  let vN : {x // x ∈ inst.graph.vertices} := ⟨v, hvVert⟩
  let pN : {x // x ∈ inst.graph.vertices} := ⟨p, hpVert⟩
  have hvSee : CanSee G P r vN := by
    have : vN ∈ compVertsFinset inst (rootCompVerts inst) := mem_compVertsFinset.mpr hv
    rw [hCompEq, mem_canSeeFilter] at this
    exact this.2
  have hadjPN : G.Adj pN vN := Graph.induced_adj.mpr hadjP
  have hpvAnc : IsAncestor G r pN vN := (adj_idxOf_lt_iff_isAncestor ht hadjPN).mp hlt
  rw [← mem_compVertsFinset (v := pN), hCompEq, mem_canSeeFilter]
  refine ⟨Finset.mem_univ _, (canSee_iff_treePath hT).mpr fun x hx hxr hxp hxP => ?_⟩
  have hxv : x ≠ vN := fun h => by
    have hxAncP : IsAncestor G r vN pN := (isAncestor_iff_mem_treePath hT).mpr (h ▸ hx)
    exact hadjPN.ne (isAncestor_antisymm hT hpvAnc hxAncP)
  have hxRv : x ∈ (treePath hT r vN).1.support := by
    rw [← treePath_append_of_mem hT ((isAncestor_iff_mem_treePath hT).mp hpvAnc),
      Walk.mem_support_append_iff]
    exact Or.inl hx
  exact (canSee_iff_treePath hT).mp hvSee x hxRv hxr hxv hxP

/-- `VisCompSplitData` for a fixed-price root `r ∉ P`. -/
theorem root_visCompSplitData (inst : StackelbergVCTreeInstance)
    (ht : isTreeBool inst.graph = true)
    (hrNotP : bfsRoot inst.graph ht ∉ inst.toPriceable) :
    VisCompSplitData inst.graph.induced inst.toPriceable (bfsRoot inst.graph ht)
      Finset.univ
      (canSeeFilter inst.graph.induced inst.toPriceable (bfsRoot inst.graph ht) Finset.univ)
      (visiblePriceable inst.graph.induced inst.toPriceable (bfsRoot inst.graph ht)) := by
  let G := inst.graph.induced
  let P := inst.toPriceable
  let r := bfsRoot inst.graph ht
  have hT : G.IsTree := (isTreeBool_eq_true_iff inst.graph).mp ht
  refine ⟨Finset.subset_univ _, fun q hq =>
      mem_canSeeFilter.mpr ⟨Finset.mem_univ q, (mem_visiblePriceable.mp hq).2⟩,
    fun q hq => (mem_visiblePriceable.mp hq).1, fun _ _ => Finset.subset_univ _, ?_, ?_, ?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have ⟨hq₁P, hsee₁⟩ := mem_visiblePriceable.mp hq₁
    have ⟨hq₂P, hsee₂⟩ := mem_visiblePriceable.mp hq₂
    rcases isAncestor_total_of_ancestors hT (mem_subtreeVerts.mp hv₁) (mem_subtreeVerts.mp hv₂) with
      h12 | h21
    · exact (canSee_iff_treePath hT).mp hsee₂ q₁ ((isAncestor_iff_mem_treePath hT).mp h12)
        (fun h => hrNotP (h ▸ hq₁P)) hne hq₁P
    · exact (canSee_iff_treePath hT).mp hsee₁ q₂ ((isAncestor_iff_mem_treePath hT).mp h21)
        (fun h => hrNotP (h ▸ hq₂P)) hne.symm hq₂P
  · intro q hq
    have ⟨hqP, hseeQ⟩ := mem_visiblePriceable.mp hq
    ext v
    simp only [Finset.mem_inter, mem_canSeeFilter, Finset.mem_univ, true_and, mem_subtreeVerts,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hvSee, hqv⟩
      by_contra hne
      exact (canSee_iff_treePath hT).mp hvSee q ((isAncestor_iff_mem_treePath hT).mp hqv)
        (fun h => hrNotP (h ▸ hqP)) (Ne.symm hne) hqP
    · rintro rfl; exact ⟨hseeQ, isAncestor_refl G r v⟩
  · ext v
    simp only [Finset.mem_univ, Finset.mem_union, mem_canSeeFilter, true_and, Finset.mem_biUnion,
      mem_subtreeVerts, true_iff]
    by_cases hvSee : CanSee G P r v
    · exact Or.inl hvSee
    · right
      classical
      rw [canSee_iff_treePath hT] at hvSee
      push Not at hvSee
      let cands : Finset {x // x ∈ inst.graph.vertices} :=
        P.filter fun p => IsAncestor G r p v
      have hCandsNE : cands.Nonempty := by
        obtain ⟨p, hpIn, _, _, hpP⟩ := hvSee
        exact ⟨p, Finset.mem_filter.mpr ⟨hpP, (isAncestor_iff_mem_treePath hT).mpr hpIn⟩⟩
      obtain ⟨q, hqC, hqMin⟩ :=
        Finset.exists_min_image cands (fun p => (bfsOrder inst.graph).idxOf p.1) hCandsNE
      have ⟨hqP, hqv⟩ := Finset.mem_filter.mp hqC
      have hqSee : CanSee G P r q := by
        rw [canSee_iff_treePath hT]
        intro p hpIn _ hpq hpP
        have hpqAnc : IsAncestor G r p q := (isAncestor_iff_mem_treePath hT).mpr hpIn
        have hpC : p ∈ cands := Finset.mem_filter.mpr ⟨hpP, isAncestor_trans hT hpqAnc hqv⟩
        have hlt := idxOf_lt_of_isAncestor ht hpqAnc hpq
        have hle := hqMin p hpC
        omega
      exact ⟨q, mem_visiblePriceable.mpr ⟨hqP, hqSee⟩, hqv⟩
  · intro q _ a ha b _ hb hab
    exact subtreeVerts_cut_edge hT (mem_subtreeVerts.mp ha)
      (fun h => hb (mem_subtreeVerts.mpr h)) hab

end ConcreteTreeSplits

end Papers.arxiv_2607_16078
