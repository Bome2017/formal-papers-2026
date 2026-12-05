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

public import Papers.arxiv_2607_16078.TreeStructure
public import Papers.arxiv_2607_16078.VisibilityVC
import Papers.arxiv_2607_16078.LCABase
import Papers.arxiv_2607_16078.TreeLPTime

/-!
# BFS Ancestry Correspondence and Iterated Visibility Splitting

This module provides two foundational ingredients for the visibility-parameterized dynamic
program of Section 3.1 (lines 838–850) of Dominik Scheder and Johannes Tantow, *Solving
Stackelberg Vertex Cover on trees using split and join* (`arXiv:2607.16078`):

* **BFS order vs. tree ancestry**: in a BFS-rooted tree `buildRootedTree G ht` with root
  `bfsRoot G ht`, every edge `(a, b)` satisfies `ord.idxOf a < ord.idxOf b ↔ IsAncestor G r a b`,
  `childrenOf G ord u` lists the exact children of `u`, and strict descendants have strictly
  larger BFS index.
* **Unified iterated priceable split (`optRev_visComp_split`)**: any subtree `H` partitioned into
  a top visibility component `comp` and pairwise disjoint priceable-rooted subtrees
  `{subtreeVerts T r q}_{q ∈ border}` satisfies the Section 3.1 visibility recurrence.

## Main definitions

* `Papers.arxiv_2607_16078.bfsRoot`.
* `Papers.arxiv_2607_16078.VisCompSplitData`.

## Main results

* `Papers.arxiv_2607_16078.adj_idxOf_lt_iff_isAncestor`,
  `Papers.arxiv_2607_16078.idxOf_lt_of_isAncestor`,
  `Papers.arxiv_2607_16078.mem_childrenOf_iff_isChild`.
* `Papers.arxiv_2607_16078.optRev_singleton_priceable`,
  `Papers.arxiv_2607_16078.optRev_visComp_split`.
-/

public section

namespace Papers.arxiv_2607_16078

open SimpleGraph Cslib.Complexity RootedTree
open scoped ENNReal NNReal BigOperators

section BFSOrderAncestors

/-- Appending two simple paths whose supports intersect only at their join vertex yields a path. -/
theorem isPath_append_of_inter {V : Type*} {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x, x ∈ p.support → x ∈ q.support → x = b) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun x hx1 y hy2 hxy => ?_⟩
  subst hxy
  have hmemQ : x ∈ q.support := List.mem_of_mem_tail hy2
  have hxb : x = b := hinter x hx1 hmemQ
  subst hxb
  have hqSup : q.support = x :: q.support.tail := by
    cases q <;> simp [Walk.support_cons, Walk.support_nil]
  have hndQ := hq.support_nodup
  rw [hqSup, List.nodup_cons] at hndQ
  exact hndQ.1 hy2

private lemma list_head_eq_headD {l : List ℕ} (h : l ≠ []) : l.head h = l.headD 0 := by
  cases l with
  | nil => exact absurd rfl h
  | cons a rest => simp

private lemma list_idxOf_head_eq_zero {l : List ℕ} (h : l ≠ []) : l.idxOf (l.head h) = 0 := by
  cases l with
  | nil => exact absurd rfl h
  | cons a rest => simp

/-- The BFS root vertex `(bfsOrder G).head` as a subtype of `G.vertices`. -/
def bfsRoot (G : Graph) (ht : isTreeBool G = true) : {x // x ∈ G.vertices} :=
  ⟨(bfsOrder G).head (bfsOrder_ne_nil_of_isTreeBool ht),
    (mem_bfsOrder_of_isTreeBool ht _).mp (List.head_mem _)⟩

theorem bfsRoot_val_eq_headD (G : Graph) (ht : isTreeBool G = true) :
    (bfsRoot G ht).1 = (bfsOrder G).headD 0 :=
  list_head_eq_headD (bfsOrder_ne_nil_of_isTreeBool ht)

theorem idxOf_bfsRoot_eq_zero (G : Graph) (ht : isTreeBool G = true) :
    (bfsOrder G).idxOf (bfsRoot G ht).1 = 0 :=
  list_idxOf_head_eq_zero (bfsOrder_ne_nil_of_isTreeBool ht)

private lemma buildRootedTreeAux_isAncestor_of_adj {G : Graph} {ord : List ℕ}
    (hnd : ord.Nodup) (hsub : ∀ v ∈ ord, v ∈ G.vertices) (hT : G.induced.IsTree) :
    ∀ (fuel : ℕ) (u : {v // v ∈ G.vertices}),
      u.1 ∈ ord → ord.length - ord.idxOf u.1 ≤ fuel →
      (buildRootedTreeAux G ord hsub fuel u).verts.Nodup →
      (∀ x y, (buildRootedTreeAux G ord hsub fuel u).AdjRel x y → G.induced.Adj x y) →
      ∀ {a b}, (buildRootedTreeAux G ord hsub fuel u).AdjRel a b →
        ord.idxOf a.1 < ord.idxOf b.1 →
        a ∈ (treePath hT u b).1.support := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hu hfuel _ _ _ _ _ _
    have := List.idxOf_lt_length_of_mem hu; omega
  | succ fuel ih =>
    intro u hu hfuel hndU hadjU a b hab hlt
    rw [buildRootedTreeAux_succ, RootedTree.verts_node, List.nodup_cons, List.nodup_flatMap]
      at hndU
    rw [buildRootedTreeAux_succ, RootedTree.adjRel_node_iff] at hab
    rcases hab with ⟨d, hd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨d, hd, hsubRel⟩
    · exact Walk.start_mem_support _
    · rw [List.mem_pmap] at hd
      obtain ⟨c, hc, rfl⟩ := hd
      have ⟨_, huc, _⟩ := (mem_childrenOf_iff hnd).mp hc
      rw [buildRootedTreeAux_root] at hlt
      dsimp only at hlt
      omega
    · have hdNd := hndU.2.1 d hd
      have hdAdj : ∀ x y, d.AdjRel x y → G.induced.Adj x y := fun x y hxy =>
        hadjU x y (by
          rw [buildRootedTreeAux_succ, RootedTree.adjRel_node_iff]
          exact Or.inr ⟨d, hd, hxy⟩)
      have hud : G.induced.Adj u d.root := hadjU u d.root (by
        rw [buildRootedTreeAux_succ, RootedTree.adjRel_node_iff]
        exact Or.inl ⟨d, hd, Or.inl ⟨rfl, rfl⟩⟩)
      have hbVert : b ∈ d.verts := (RootedTree.mem_verts_of_adjRel hsubRel).2
      obtain ⟨p, hpPath, hpSub⟩ := RootedTree.exists_path_in_verts d hdAdj b hbVert
      have hpEq : (treePath hT d.root b).1 = p := treePath_eq_of_isPath hT p hpPath
      have huNot : u ∉ (treePath hT d.root b).1.support := by
        rw [hpEq]
        intro huIn
        exact hndU.1 (List.mem_flatMap.mpr ⟨d, hd, hpSub u huIn⟩)
      have hconsPath : (Walk.cons hud (treePath hT d.root b).1).IsPath :=
        Walk.IsPath.cons (treePath hT d.root b).2 huNot
      rw [treePath_eq_of_isPath hT _ hconsPath, Walk.support_cons]
      rw [List.mem_pmap] at hd
      obtain ⟨c, hc, rfl⟩ := hd
      have ⟨hcOrd, huc, _⟩ := (mem_childrenOf_iff hnd).mp hc
      rw [buildRootedTreeAux_root]
      exact List.mem_cons_of_mem u (ih _ hcOrd (by dsimp only; omega) hdNd hdAdj hsubRel hlt)

/-- On a BFS-rooted tree, an edge `(a, b)` goes away from the BFS root iff `idxOf a < idxOf b`. -/
theorem adj_idxOf_lt_iff_isAncestor {G : Graph} (ht : isTreeBool G = true)
    {a b : {x // x ∈ G.vertices}} (hab : G.induced.Adj a b) :
    (bfsOrder G).idxOf a.1 < (bfsOrder G).idxOf b.1 ↔
      IsAncestor G.induced (bfsRoot G ht) a b := by
  have hT : G.induced.IsTree := (isTreeBool_eq_true_iff G).mp ht
  have hRT := buildRootedTree_isRootingOf G ht
  have hFwd : ∀ {x y : {v // v ∈ G.vertices}}, G.induced.Adj x y →
      (bfsOrder G).idxOf x.1 < (bfsOrder G).idxOf y.1 →
      IsAncestor G.induced (bfsRoot G ht) x y := by
    intro x y hxy hlt
    rw [isAncestor_iff_mem_treePath hT]
    have hrel : (buildRootedTree G ht).AdjRel x y := (hRT.adj_iff x y).mpr hxy
    have hnd := hRT.nodup
    have hadj : ∀ p q, (buildRootedTree G ht).AdjRel p q → G.induced.Adj p q :=
      fun p q hpq => (hRT.adj_iff p q).mp hpq
    rw [buildRootedTree_eq G ht] at hrel hnd hadj
    exact buildRootedTreeAux_isAncestor_of_adj (bfsOrder_nodup G) _ hT _ (bfsRoot G ht)
      (List.head_mem _) (by omega) hnd hadj hrel hlt
  constructor
  · exact hFwd hab
  · intro hAnc
    by_contra hnot
    have haOrd : a.1 ∈ bfsOrder G := (mem_bfsOrder_of_isTreeBool ht a.1).mpr a.2
    have hbOrd : b.1 ∈ bfsOrder G := (mem_bfsOrder_of_isTreeBool ht b.1).mpr b.2
    have hneIdx : (bfsOrder G).idxOf a.1 ≠ (bfsOrder G).idxOf b.1 := by
      intro hEq
      have haLt := List.idxOf_lt_length_of_mem haOrd
      have hbLt := List.idxOf_lt_length_of_mem hbOrd
      have h1 := List.getElem_idxOf haLt
      have h2 := List.getElem_idxOf hbLt
      have hget : (bfsOrder G)[(bfsOrder G).idxOf a.1]'haLt =
          (bfsOrder G)[(bfsOrder G).idxOf b.1]'hbLt := by simp only [hEq]
      rw [h1, h2] at hget
      exact hab.ne (Subtype.ext hget)
    have hltRev : (bfsOrder G).idxOf b.1 < (bfsOrder G).idxOf a.1 := by omega
    have hAncRev := hFwd hab.symm hltRev
    exact hab.ne (isAncestor_antisymm hT hAnc hAncRev)

/-- Along any tree edge `(a, b)`, one endpoint is an ancestor of the other. -/
theorem isAncestor_or_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {a b : V} (hab : T.Adj a b) :
    IsAncestor T r a b ∨ IsAncestor T r b a := by
  by_cases hb : b ∈ (treePath hT r a).1.support
  · exact Or.inr ((isAncestor_iff_mem_treePath hT).mpr hb)
  · left
    have hp : ((treePath hT r a).1.append (Walk.cons hab .nil)).IsPath := by
      refine isPath_append_of_inter (treePath hT r a).2
        (Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne])) fun y hy1 hy2 => ?_
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        at hy2
      rcases hy2 with rfl | rfl
      · rfl
      · exact absurd hy1 hb
    rw [isAncestor_iff_mem_treePath hT, treePath_eq_of_isPath hT _ hp,
      Walk.mem_support_append_iff]
    exact Or.inl (Walk.end_mem_support _)

/-- For a parent-child edge `u → c` in `(T, r)`, `treePath hT r c` extends `treePath hT r u` by
that single edge. -/
theorem treePath_child_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r u c : V}
    (hadj : T.Adj u c) (hanc : IsAncestor T r u c) :
    c ∉ (treePath hT r u).1.support ∧
      (treePath hT r c).1 = (treePath hT r u).1.append (Walk.cons hadj .nil) := by
  have hcNot : c ∉ (treePath hT r u).1.support := by
    intro hcIn
    exact hadj.ne (isAncestor_antisymm hT hanc ((isAncestor_iff_mem_treePath hT).mpr hcIn))
  refine ⟨hcNot, ?_⟩
  have hp : ((treePath hT r u).1.append (Walk.cons hadj .nil)).IsPath := by
    refine isPath_append_of_inter (treePath hT r u).2
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])) fun y hy1 hy2 => ?_
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      at hy2
    rcases hy2 with rfl | rfl
    · rfl
    · exact absurd hy1 hcNot
  exact treePath_eq_of_isPath hT _ hp

/-- Any strict descendant `v ≠ u` of `u` descends through a unique child `c` of `u`. -/
theorem exists_child_ancestor {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u v : V} (huv : IsAncestor T r u v) (hne : v ≠ u) :
    ∃ c, T.Adj u c ∧ IsAncestor T r u c ∧ IsAncestor T r c v := by
  cases hp : (treePath hT u v).1 with
  | nil => exact absurd rfl hne
  | @cons _ c _ huc rest =>
    have hpathApp : (treePath hT r v).1 =
        (treePath hT r u).1.append (Walk.cons huc rest) := by
      have happ := treePath_append_of_mem hT ((isAncestor_iff_mem_treePath hT).mp huv)
      rw [hp] at happ
      exact happ.symm
    have hrcPath : ((treePath hT r u).1.append (Walk.cons huc .nil)).IsPath := by
      refine isPath_append_of_inter (treePath hT r u).2
        (Walk.IsPath.cons Walk.IsPath.nil (by simp [huc.ne])) fun z hz1 hz2 => ?_
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        at hz2
      rcases hz2 with rfl | hzEq
      · rfl
      · have hcIn : c ∈ (treePath hT u v).1.support := by rw [hp]; simp
        exact absurd (treePath_inter_singleton_of_mem hT
          ((isAncestor_iff_mem_treePath hT).mp huv) hz1 (hzEq ▸ hcIn)).symm (hzEq ▸ huc.ne)
    have hucAnc : IsAncestor T r u c := by
      rw [isAncestor_iff_mem_treePath hT, treePath_eq_of_isPath hT _ hrcPath,
        Walk.mem_support_append_iff]
      exact Or.inl (Walk.end_mem_support _)
    have hcvAnc : IsAncestor T r c v := by
      rw [isAncestor_iff_mem_treePath hT, hpathApp, Walk.mem_support_append_iff]
      exact Or.inr (by simp)
    exact ⟨c, huc, hucAnc, hcvAnc⟩

/-- Strict descendants in a BFS-rooted tree have strictly larger BFS index. -/
theorem idxOf_lt_of_isAncestor {G : Graph} (ht : isTreeBool G = true)
    {a b : {x // x ∈ G.vertices}}
    (hanc : IsAncestor G.induced (bfsRoot G ht) a b) (hne : a ≠ b) :
    (bfsOrder G).idxOf a.1 < (bfsOrder G).idxOf b.1 := by
  have hT : G.induced.IsTree := (isTreeBool_eq_true_iff G).mp ht
  have key : ∀ (n : ℕ) (x y : {v // v ∈ G.vertices}),
      (treePath hT x y).1.length = n →
      IsAncestor G.induced (bfsRoot G ht) x y → x ≠ y →
      (bfsOrder G).idxOf x.1 < (bfsOrder G).idxOf y.1 := by
    intro n
    induction n with
    | zero =>
      intro x y hlen _ hxy
      exact absurd (Walk.eq_of_length_eq_zero hlen) hxy
    | succ n ih =>
      intro x y hlen hxyAnc hxyNe
      obtain ⟨c, hxc, hxcAnc, hcyAnc⟩ := exists_child_ancestor hT hxyAnc hxyNe.symm
      have hlt1 : (bfsOrder G).idxOf x.1 < (bfsOrder G).idxOf c.1 :=
        (adj_idxOf_lt_iff_isAncestor ht hxc).mpr hxcAnc
      by_cases hcy : c = y
      · subst hcy; exact hlt1
      · have hxcNot : x ∉ (treePath hT c y).1.support := by
          intro hxIn
          have hrx := (isAncestor_iff_mem_treePath hT).mp hxcAnc
          exact hxc.ne (treePath_inter_singleton_of_mem hT
            ((isAncestor_iff_mem_treePath hT).mp hcyAnc) hrx hxIn)
        have hpathEq : (treePath hT x y).1 = Walk.cons hxc (treePath hT c y).1 :=
          treePath_eq_of_isPath hT _ (Walk.IsPath.cons (treePath hT c y).2 hxcNot)
        have hlenC : (treePath hT c y).1.length = n := by
          rw [hpathEq, Walk.length_cons] at hlen; omega
        have hlt2 := ih c y hlenC hcyAnc hcy
        omega
  exact key _ a b rfl hanc hne

/-- `childrenOf G (bfsOrder G) u` contains precisely the children of `u` in `(G, bfsRoot G ht)`. -/
theorem mem_childrenOf_iff_isChild {G : Graph} (ht : isTreeBool G = true)
    {u c : {x // x ∈ G.vertices}} :
    c.1 ∈ childrenOf G (bfsOrder G) u.1 ↔
      G.induced.Adj u c ∧ IsAncestor G.induced (bfsRoot G ht) u c := by
  rw [mem_childrenOf_iff (bfsOrder_nodup G)]
  constructor
  · rintro ⟨_, hlt, hadj⟩
    have hadj' : G.induced.Adj u c := Graph.induced_adj.mpr hadj
    exact ⟨hadj', (adj_idxOf_lt_iff_isAncestor ht hadj').mp hlt⟩
  · rintro ⟨hadj', hanc⟩
    exact ⟨(mem_bfsOrder_of_isTreeBool ht c.1).mpr c.2,
      (adj_idxOf_lt_iff_isAncestor ht hadj').mpr hanc, Graph.induced_adj.mp hadj'⟩

/-- For a child `c` of `u`, `v` lies in `T_c` iff `u` does not lie on the unique path `c → v`. -/
theorem isAncestor_child_iff_not_mem_treePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r u c v : V} (hadj : T.Adj u c) (hanc : IsAncestor T r u c) :
    IsAncestor T r c v ↔ u ∉ (treePath hT c v).1.support := by
  have ⟨hcNotRu, hrcEq⟩ := treePath_child_eq hT hadj hanc
  constructor
  · intro hcv huIn
    have hru : u ∈ (treePath hT r c).1.support := (isAncestor_iff_mem_treePath hT).mp hanc
    exact hadj.ne (treePath_inter_singleton_of_mem hT
      ((isAncestor_iff_mem_treePath hT).mp hcv) hru huIn)
  · intro huNot
    have hpath : ((treePath hT r c).1.append (treePath hT c v).1).IsPath := by
      refine isPath_append_of_inter (treePath hT r c).2 (treePath hT c v).2 fun y hy1 hy2 => ?_
      by_contra hne
      rw [hrcEq, Walk.mem_support_append_iff] at hy1
      have hyRu : y ∈ (treePath hT r u).1.support := by
        rcases hy1 with h | h
        · exact h
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at h
          rcases h with rfl | rfl
          · exact Walk.end_mem_support _
          · exact absurd rfl hne
      have hcNotUy : c ∉ (treePath hT u y).1.support := by
        intro hcIn
        have hsub := treePath_append_of_mem hT hyRu
        have hcIn' : c ∈ (treePath hT r u).1.support := by
          rw [← hsub, Walk.mem_support_append_iff]
          exact Or.inr ((mem_support_treePath_symm hT).mp hcIn)
        exact hcNotRu hcIn'
      have hcyPath : (Walk.cons hadj.symm (treePath hT u y).1).IsPath :=
        Walk.IsPath.cons (treePath hT u y).2 hcNotUy
      have huCy : u ∈ (treePath hT c y).1.support := by
        rw [treePath_eq_of_isPath hT _ hcyPath, Walk.support_cons]
        exact List.mem_cons_of_mem c (Walk.start_mem_support _)
      have huCv : u ∈ (treePath hT c v).1.support := by
        rw [← treePath_append_of_mem hT hy2, Walk.mem_support_append_iff]
        exact Or.inl huCy
      exact huNot huCv
    rw [isAncestor_iff_mem_treePath hT, treePath_eq_of_isPath hT _ hpath,
      Walk.mem_support_append_iff]
    exact Or.inl (Walk.end_mem_support _)

/-- Any tree edge leaving `subtreeVerts T r q` must leave from `q` itself. -/
theorem subtreeVerts_cut_edge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r q a b : V}
    (ha : IsAncestor T r q a) (hb : ¬IsAncestor T r q b) (hab : T.Adj a b) : a = q := by
  rcases isAncestor_or_of_adj hT r hab with habAnc | hbaAnc
  · exact absurd (isAncestor_trans hT ha habAnc) hb
  · have ⟨_, hEq⟩ := treePath_child_eq hT hab.symm hbaAnc
    have hqIn : q ∈ (treePath hT r a).1.support := (isAncestor_iff_mem_treePath hT).mp ha
    rw [hEq, Walk.mem_support_append_iff] at hqIn
    rcases hqIn with hqRb | hqTail
    · exact absurd ((isAncestor_iff_mem_treePath hT).mpr hqRb) hb
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        at hqTail
      rcases hqTail with hEqB | hEqA
      · exact absurd (hEqB ▸ isAncestor_refl T r q) hb
      · exact hEqA.symm

end BFSOrderAncestors

section IteratedVisibilitySplit

/-- Reindexing `optRev` from a nested induced subgraph `(G[H])[S]` back to `G[S]`. -/
theorem optRev_induced_sub_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H S : Finset V} (hSH : S ⊆ H) (P : Finset V) (w : V → ℝ≥0)
    (C : Commitment {v // v ∈ H}) (CS : Commitment {v // v ∈ S})
    (hCY : ∀ x : {v // v ∈ S}, (⟨x.1, hSH x.2⟩ : {v // v ∈ H}) ∈ C.yes ↔ x ∈ CS.yes)
    (hCN : ∀ x : {v // v ∈ S}, (⟨x.1, hSH x.2⟩ : {v // v ∈ H}) ∈ C.no ↔ x ∈ CS.no) :
    optRev (inducedSubgraph (inducedSubgraph G H) (restrictFinset H S))
      (restrictFinset (restrictFinset H S) (restrictFinset H P))
      (fun x => w x.1.1) (C.restrictSub (restrictFinset H S)) =
    optRev (inducedSubgraph G S) (restrictFinset S P) (fun x => w x.1) CS := by
  let e : {x : {v // v ∈ H} // x ∈ restrictFinset H S} ≃ {v // v ∈ S} :=
    { toFun := fun x => ⟨x.1.1, mem_restrictFinset.mp x.2⟩
      invFun := fun y => ⟨⟨y.1, hSH y.2⟩, mem_restrictFinset.mpr y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply iso_optRev_eq e
  · intro _ _; rfl
  · intro _; simp [e, mem_restrictFinset]
  · intro _; rfl
  · intro x
    rw [Commitment.mem_restrictSub_yes]
    exact hCY ⟨x.1.1, mem_restrictFinset.mp x.2⟩
  · intro x
    rw [Commitment.mem_restrictSub_no]
    exact hCN ⟨x.1.1, mem_restrictFinset.mp x.2⟩

/-- Reindexing `optRev` from `G[Finset.univ]` back to `G`. -/
theorem optRev_induced_univ_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (P : Finset V) (w : V → ℝ≥0) (C : Commitment V) :
    optRev (inducedSubgraph G Finset.univ) (restrictFinset Finset.univ P) (fun x => w x.1)
      (C.restrictSub Finset.univ) =
    optRev G P w C := by
  let e : {v : V // v ∈ (Finset.univ : Finset V)} ≃ V :=
    { toFun := fun x => x.1
      invFun := fun v => ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact iso_optRev_eq (GA := inducedSubgraph G Finset.univ) (GB := G) e
    (fun _ _ => Iff.rfl) (fun _ => by simp [e, mem_restrictFinset]) (fun _ => rfl)
    (fun _ => by simp [e, Commitment.mem_restrictSub_yes])
    (fun _ => by simp [e, Commitment.mem_restrictSub_no])

/-- On a 1-vertex priceable graph `{u}`, both single commitments `{u}` and `{ū}` have optimal
revenue `0`. -/
theorem optRev_singleton_priceable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : Finset V} {u : V} (huP : u ∈ P) (w : V → ℝ≥0) (buy : Bool) :
    optRev (inducedSubgraph G ({u} : Finset V)) (restrictFinset {u} P) (fun v => w v.1)
      (if buy then Commitment.singletonYes ⟨u, Finset.mem_singleton_self u⟩
       else Commitment.singletonNo ⟨u, Finset.mem_singleton_self u⟩) =
    WithBot.some 0 := by
  let S : Finset V := {u}
  let uS : {v // v ∈ S} := ⟨u, Finset.mem_singleton_self u⟩
  have hPuniv : restrictFinset S P = Finset.univ := by
    ext x
    simp only [mem_restrictFinset, Finset.mem_univ, iff_true]
    have hx : x.1 = u := Finset.mem_singleton.mp x.2
    rw [hx]; exact huP
  have hIndS : (inducedSubgraph G S).IsIndepSet ((restrictFinset S P : Finset _) : Set _) := by
    intro a _ b _ hne _
    exact hne (Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm))
  apply le_antisymm
  · have hup := optRev_le_sum_fixed_of_isIndepSet (G := inducedSubgraph G S)
      (P := restrictFinset S P) (w := fun v => w v.1)
      (C := if buy then Commitment.singletonYes uS else Commitment.singletonNo uS) hIndS
    rw [hPuniv, Finset.compl_univ, Finset.sum_empty, ENNReal.coe_zero] at hup
    simpa [S, uS, hPuniv] using hup
  · cases buy
    · let p : Pricing {v // v ∈ S} := fun _ => ⊤
      have hmin : IsMinVertexCover (inducedSubgraph G S)
          (combinedWeight (restrictFinset S P) (fun v => w v.1) p) ∅ := by
        refine ⟨fun {a b} hab => absurd (Subtype.ext
          ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)) hab.ne,
          fun Y _ => by rw [vcWeight_eq_sum]; simp⟩
      have hfeas : IsFeasiblePricing (inducedSubgraph G S) (restrictFinset S P) (fun v => w v.1)
          (Commitment.singletonNo uS) p := by
        refine isFeasiblePricing_of_witness hmin (by rw [vcWeight_eq_sum]; simp)
          (fun _ _ hlt => absurd hlt (lt_irrefl ⊤)) ?_
        rw [Commitment.satisfies_iff]; simp
      have hle := le_optRev_of_isFeasible hfeas
      exact (WithBot.coe_le_coe.mpr zero_le).trans hle
    · let p : Pricing {v // v ∈ S} := fun _ => 0
      have hwt : vcWeight (combinedWeight (restrictFinset S P) (fun v => w v.1) p) {uS} = 0 := by
        rw [vcWeight_eq_sum, Finset.sum_singleton,
          combinedWeight_of_mem (by rw [hPuniv]; exact Finset.mem_univ _)]
      have hmin : IsMinVertexCover (inducedSubgraph G S)
          (combinedWeight (restrictFinset S P) (fun v => w v.1) p) {uS} :=
        ⟨fun {a b} hab => absurd (Subtype.ext
          ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)) hab.ne,
          fun Y _ => by rw [hwt]; exact zero_le⟩
      have hfeas : IsFeasiblePricing (inducedSubgraph G S) (restrictFinset S P) (fun v => w v.1)
          (Commitment.singletonYes uS) p := by
        refine isFeasiblePricing_of_witness hmin (by rw [hwt]; exact ENNReal.zero_lt_top)
          (fun v _ _ => by
            have : v = uS := Subtype.ext (Finset.mem_singleton.mp v.2)
            exact this ▸ Finset.mem_singleton_self uS) ?_
        rw [Commitment.satisfies_iff]; simp
      have hle := le_optRev_of_isFeasible hfeas
      exact (WithBot.coe_le_coe.mpr zero_le).trans hle

private def extendComm {V : Type*} [DecidableEq V] (C : Commitment V) (S A : Finset V)
    (hY : Disjoint C.yes S) (hN : Disjoint C.no S) : Commitment V where
  yes := C.yes ∪ (A ∩ S)
  no := C.no ∪ (S \ A)
  disjoint := by
    rw [Finset.disjoint_left]
    intro x hxY hxN
    rcases Finset.mem_union.mp hxY with h1 | h1
    · rcases Finset.mem_union.mp hxN with h2 | h2
      · exact Finset.disjoint_left.mp C.disjoint h1 h2
      · exact Finset.disjoint_left.mp hY h1 (Finset.mem_sdiff.mp h2).1
    · rcases Finset.mem_union.mp hxN with h2 | h2
      · exact Finset.disjoint_left.mp hN h2 (Finset.mem_inter.mp h1).2
      · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1

private lemma optRev_eq_iSup_extendComm {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (P : Finset V) (w : V → ℝ≥0) (C : Commitment V) (S : Finset V)
    (hY : Disjoint C.yes S) (hN : Disjoint C.no S) :
    optRev G P w C =
      ⨆ (A : Finset V) (_ : A ⊆ S), optRev G P w (extendComm C S A hY hN) := by
  apply le_antisymm
  · rw [optRev_le_iff]
    intro p hp
    obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hp.exists_witness
    refine le_iSup₂_of_le (X ∩ S) Finset.inter_subset_right ?_
    refine le_optRev_of_isFeasible (isFeasiblePricing_of_witness hMin hFin hSell ?_)
    rw [Commitment.satisfies_iff] at hSat ⊢
    refine ⟨Finset.union_subset hSat.1 ?_, Finset.disjoint_union_left.mpr ⟨hSat.2, ?_⟩⟩
    · intro x hx; exact (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1
    · rw [Finset.disjoint_left]
      intro x hx hxX
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨hxX, (Finset.mem_sdiff.mp hx).1⟩)
  · refine iSup₂_le fun A _ => ?_
    rw [optRev_le_iff]
    intro p hp
    obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hp.exists_witness
    refine le_optRev_of_isFeasible (isFeasiblePricing_of_witness hMin hFin hSell ?_)
    rw [Commitment.satisfies_iff] at hSat ⊢
    exact ⟨Finset.subset_union_left.trans hSat.1, hSat.2.mono_left Finset.subset_union_left⟩

/-- Decomposition data for a subtree `H` partitioned into a top visibility component `comp` and
pairwise disjoint priceable-rooted subtrees `{subtreeVerts T r q}_{q ∈ border}`. -/
structure VisCompSplitData {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (P : Finset V) (r : V) (H comp border : Finset V) : Prop where
  comp_sub : comp ⊆ H
  border_sub_comp : border ⊆ comp
  border_sub_P : border ⊆ P
  sub_sub_H : ∀ q ∈ border, subtreeVerts T r q ⊆ H
  sub_disj : ∀ q₁ ∈ border, ∀ q₂ ∈ border, q₁ ≠ q₂ →
    Disjoint (subtreeVerts T r q₁) (subtreeVerts T r q₂)
  comp_inter_sub : ∀ q ∈ border, comp ∩ subtreeVerts T r q = {q}
  cover : H = comp ∪ border.biUnion (subtreeVerts T r)
  cut_edge : ∀ q ∈ border, ∀ a ∈ subtreeVerts T r q, ∀ b ∈ H, b ∉ subtreeVerts T r q →
    T.Adj a b → a = q

/-- **Unified Section 3.1 Iterated Visibility-Component Split**:
For any `VisCompSplitData T P r H comp border` and base commitment `C₀` fixing all vertices of
`(comp ∩ P) \ border` (such as `{u}`/`{ū}` for a branch `T_u^c`, or `∅` for a fixed-price root),
`optRev` on `H` equals the supremum over all `A ⊆ border` of `optRev` on `comp` with exact sold
set `pinned ∪ A` plus the sum of `optRev` over the subtrees `T_q` (`q ∈ border`). -/
theorem optRev_visComp_split {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {P : Finset V} {r : V}
    {H comp border : Finset V} (d : VisCompSplitData T P r H comp border)
    (w : V → ℝ≥0) (C₀ : Commitment {v // v ∈ H})
    (hC₀_yes : ∀ x ∈ C₀.yes, x.1 ∈ comp ∧ x.1 ∉ border)
    (hC₀_no : ∀ x ∈ C₀.no, x.1 ∈ comp ∧ x.1 ∈ P ∧ x.1 ∉ border)
    (hC₀_exact : ∀ v ∈ comp, v ∈ P → v ∉ border →
      ∃ hv : v ∈ H, (⟨v, hv⟩ : {x // x ∈ H}) ∈ C₀.yes ∨ (⟨v, hv⟩ : {x // x ∈ H}) ∈ C₀.no) :
    let pinnedComp : Finset {v // v ∈ comp} :=
      Finset.univ.filter fun x => (⟨x.1, d.comp_sub x.2⟩ : {v // v ∈ H}) ∈ C₀.yes
    optRev (inducedSubgraph T H) (restrictFinset H P) (fun x => w x.1) C₀ =
      ⨆ (A : Finset V) (_ : A ⊆ border),
        (optRev (inducedSubgraph T comp) (restrictFinset comp P) (fun x => w x.1)
            (exactSoldCommitment (restrictFinset comp P) (pinnedComp ∪ restrictFinset comp A)) +
         ∑ q ∈ border,
           optRev (inducedSubgraph T (subtreeVerts T r q))
             (restrictFinset (subtreeVerts T r q) P) (fun x => w x.1)
             (if q ∈ A then
               Commitment.singletonYes ⟨q, mem_subtreeVerts.mpr (isAncestor_refl T r q)⟩
              else
               Commitment.singletonNo ⟨q, mem_subtreeVerts.mpr (isAncestor_refl T r q)⟩)) := by
  intro pinnedComp
  have hBipSub : ∀ S : Finset V, (inducedSubgraph T S).IsBipartite := fun S => by
    obtain ⟨col⟩ := hT.isBipartite
    exact ⟨⟨fun x => col x.1, fun h => col.valid h⟩⟩
  let borderH : Finset {v // v ∈ H} := restrictFinset H border
  have hDisjY : Disjoint C₀.yes borderH := by
    rw [Finset.disjoint_left]
    intro x hxY hxB
    exact (hC₀_yes x hxY).2 (mem_restrictFinset.mp hxB)
  have hDisjN : Disjoint C₀.no borderH := by
    rw [Finset.disjoint_left]
    intro x hxN hxB
    exact (hC₀_no x hxN).2.2 (mem_restrictFinset.mp hxB)
  rw [optRev_eq_iSup_extendComm (inducedSubgraph T H) (restrictFinset H P) (fun x => w x.1)
    C₀ borderH hDisjY hDisjN]
  have hSplitA : ∀ (A : Finset V) (hA : A ⊆ border),
      optRev (inducedSubgraph T H) (restrictFinset H P) (fun x => w x.1)
        (extendComm C₀ borderH (restrictFinset H A) hDisjY hDisjN) =
      optRev (inducedSubgraph T comp) (restrictFinset comp P) (fun x => w x.1)
        (exactSoldCommitment (restrictFinset comp P) (pinnedComp ∪ restrictFinset comp A)) +
      ∑ q ∈ border,
        optRev (inducedSubgraph T (subtreeVerts T r q))
          (restrictFinset (subtreeVerts T r q) P) (fun x => w x.1)
          (if q ∈ A then
            Commitment.singletonYes ⟨q, mem_subtreeVerts.mpr (isAncestor_refl T r q)⟩
           else
            Commitment.singletonNo ⟨q, mem_subtreeVerts.mpr (isAncestor_refl T r q)⟩) := by
    intro A hA
    let CA := extendComm C₀ borderH (restrictFinset H A) hDisjY hDisjN
    have hIndB : ∀ (B : Finset V) (hB : B ⊆ border),
        let HB : Finset V := comp ∪ B.biUnion (subtreeVerts T r)
        have hHBsub : HB ⊆ H := by
          rw [d.cover]
          exact Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _ hB)
        let CB : Commitment {v // v ∈ HB} :=
          { yes := Finset.univ.filter fun x => (⟨x.1, hHBsub x.2⟩ : {v // v ∈ H}) ∈ CA.yes
            no := Finset.univ.filter fun x => (⟨x.1, hHBsub x.2⟩ : {v // v ∈ H}) ∈ CA.no
            disjoint := by
              rw [Finset.disjoint_left]
              intro x hxY hxN
              exact Finset.disjoint_left.mp CA.disjoint
                (Finset.mem_filter.mp hxY).2 (Finset.mem_filter.mp hxN).2 }
        optRev (inducedSubgraph T HB) (restrictFinset HB P) (fun x => w x.1) CB =
          optRev (inducedSubgraph T comp) (restrictFinset comp P) (fun x => w x.1)
            (exactSoldCommitment (restrictFinset comp P) (pinnedComp ∪ restrictFinset comp A)) +
          ∑ q ∈ B,
            optRev (inducedSubgraph T (subtreeVerts T r q))
              (restrictFinset (subtreeVerts T r q) P) (fun x => w x.1)
              (if q ∈ A then
                Commitment.singletonYes ⟨q, mem_subtreeVerts.mpr (isAncestor_refl T r q)⟩
               else
                Commitment.singletonNo ⟨q, mem_subtreeVerts.mpr (isAncestor_refl T r q)⟩) := by
      intro B
      induction B using Finset.induction_on with
      | empty =>
        intro _
        dsimp only
        rw [Finset.sum_empty, add_zero]
        let e : {v // v ∈ comp ∪ (∅ : Finset V).biUnion (subtreeVerts T r)} ≃ {v // v ∈ comp} :=
          { toFun := fun x => ⟨x.1, by simpa using x.2⟩
            invFun := fun y => ⟨y.1, by simp [y.2]⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        apply iso_optRev_eq e
        · intro _ _; rfl
        · intro _; rw [mem_restrictFinset, mem_restrictFinset]; rfl
        · intro _; rfl
        · intro x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, CA, extendComm,
            Finset.mem_union, Finset.mem_inter, borderH, mem_restrictFinset,
            exactSoldCommitment_yes, pinnedComp, e]
          exact ⟨fun h => h.imp id (fun h2 => h2.1), fun h => h.imp id (fun h2 => ⟨h2, hA h2⟩)⟩
        · intro x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, CA, extendComm,
            Finset.mem_union, Finset.mem_sdiff, borderH, mem_restrictFinset,
            exactSoldCommitment_no, pinnedComp, e]
          constructor
          · rintro (hN | ⟨hB, hNotA⟩)
            · refine ⟨(hC₀_no _ hN).2.1, fun hU => ?_⟩
              rcases hU with hPin | hInA
              · exact Finset.disjoint_left.mp C₀.disjoint hPin hN
              · exact (hC₀_no _ hN).2.2 (hA hInA)
            · refine ⟨d.border_sub_P hB, fun hU => ?_⟩
              rcases hU with hPin | hInA
              · exact (hC₀_yes _ hPin).2 hB
              · exact hNotA hInA
          · rintro ⟨hxP, hxNotU⟩
            by_cases hxB : x.1 ∈ border
            · right
              exact ⟨hxB, fun hxA => hxNotU (Or.inr hxA)⟩
            · left
              obtain ⟨hvH, hvY | hvN⟩ := hC₀_exact x.1 (by simpa using x.2) hxP hxB
              · exact absurd (Or.inl hvY) hxNotU
              · exact hvN
      | @insert q B hqB ihB =>
        intro hqBsub
        dsimp only
        have hqBor : q ∈ border := hqBsub (Finset.mem_insert_self q B)
        have hBsub : B ⊆ border := fun x hx => hqBsub (Finset.mem_insert_of_mem hx)
        set HB := comp ∪ B.biUnion (subtreeVerts T r)
        set HB1 := comp ∪ (insert q B).biUnion (subtreeVerts T r)
        set Sq := subtreeVerts T r q
        have hHB_sub : HB ⊆ HB1 :=
          Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _
            (Finset.subset_insert q B))
        have hSq_sub : Sq ⊆ HB1 := fun x hx =>
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_insert_self q B, hx⟩)
        have hHB1_sub : HB1 ⊆ H := by
          rw [d.cover]
          exact Finset.union_subset_union_right
            (Finset.biUnion_subset_biUnion_of_subset_left _ hqBsub)
        have hqHB : q ∈ HB := Finset.mem_union_left _ (d.border_sub_comp hqBor)
        have hqSq : q ∈ Sq := mem_subtreeVerts.mpr (isAncestor_refl T r q)
        have hqHB1 : q ∈ HB1 := hHB_sub hqHB
        let qNode : {v // v ∈ HB1} := ⟨q, hqHB1⟩
        let CB1 : Commitment {v // v ∈ HB1} :=
          { yes := Finset.univ.filter fun x => (⟨x.1, hHB1_sub x.2⟩ : {v // v ∈ H}) ∈ CA.yes
            no := Finset.univ.filter fun x => (⟨x.1, hHB1_sub x.2⟩ : {v // v ∈ H}) ∈ CA.no
            disjoint := by
              rw [Finset.disjoint_left]
              intro x hxY hxN
              exact Finset.disjoint_left.mp CA.disjoint
                (Finset.mem_filter.mp hxY).2 (Finset.mem_filter.mp hxN).2 }
        have hCB1q : CB1.HasAt qNode := by
          rw [Commitment.hasAt_iff]
          by_cases hqA : q ∈ A
          · left
            simp only [CB1, Finset.mem_filter, Finset.mem_univ, true_and, CA, extendComm,
              Finset.mem_union, Finset.mem_inter, borderH, mem_restrictFinset, qNode]
            exact Or.inr ⟨hqA, hqBor⟩
          · right
            simp only [CB1, Finset.mem_filter, Finset.mem_univ, true_and, CA, extendComm,
              Finset.mem_union, Finset.mem_sdiff, borderH, mem_restrictFinset, qNode]
            exact Or.inr ⟨hqBor, hqA⟩
        let parts : Bool → Finset {v // v ∈ HB1} :=
          fun b => if b then restrictFinset HB1 HB else restrictFinset HB1 Sq
        have hMemHBOfNotSq : ∀ z : {v // v ∈ HB1}, z.1 ∉ Sq → z.1 ∈ HB := fun z hzNot => by
          rcases Finset.mem_union.mp z.2 with h | h
          · exact Finset.mem_union_left _ h
          · obtain ⟨q', hq'In, hzq'⟩ := Finset.mem_biUnion.mp h
            rcases Finset.mem_insert.mp hq'In with rfl | hq'B
            · exact absurd hzq' hzNot
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q', hq'B, hzq'⟩)
        have hSplit : IsSplitAt (inducedSubgraph T HB1) qNode parts := by
          refine ⟨⟨true⟩, fun b => ?_, fun x => ?_, fun i j hij x hx1 hx2 => ?_, fun x y hxy => ?_⟩
          · cases b <;> simp [parts, mem_restrictFinset, qNode, hqHB, hqSq]
          · by_cases hxSq : x.1 ∈ Sq
            · exact ⟨false, by simp [parts, mem_restrictFinset, hxSq]⟩
            · exact ⟨true, by simp [parts, mem_restrictFinset, hMemHBOfNotSq x hxSq]⟩
          · have hxPair : x.1 ∈ HB ∧ x.1 ∈ Sq := by
              cases i <;> cases j
              · exact absurd rfl hij
              · exact ⟨mem_restrictFinset.mp hx2, mem_restrictFinset.mp hx1⟩
              · exact ⟨mem_restrictFinset.mp hx1, mem_restrictFinset.mp hx2⟩
              · exact absurd rfl hij
            apply Subtype.ext
            rcases Finset.mem_union.mp hxPair.1 with hxComp | hxBi
            · have := Finset.mem_inter.mpr ⟨hxComp, hxPair.2⟩
              rw [d.comp_inter_sub q hqBor, Finset.mem_singleton] at this
              exact this
            · obtain ⟨q', hq'B, hxq'⟩ := Finset.mem_biUnion.mp hxBi
              exact absurd hxPair.2
                (Finset.disjoint_left.mp
                  (d.sub_disj q' (hBsub hq'B) q hqBor fun h => hqB (h ▸ hq'B)) hxq')
          · by_cases hxSq : x.1 ∈ Sq
            · by_cases hySq : y.1 ∈ Sq
              · exact ⟨false, by simp [parts, mem_restrictFinset, hxSq, hySq]⟩
              · have hxEq : x.1 = q :=
                  d.cut_edge q hqBor x.1 hxSq y.1 (hHB1_sub y.2) hySq hxy
                exact ⟨true, by simp [parts, mem_restrictFinset, hxEq, hqHB, hMemHBOfNotSq y hySq]⟩
            · by_cases hySq : y.1 ∈ Sq
              · have hyEq : y.1 = q :=
                  d.cut_edge q hqBor y.1 hySq x.1 (hHB1_sub x.2) hxSq hxy.symm
                exact ⟨true, by simp [parts, mem_restrictFinset, hyEq, hqHB, hMemHBOfNotSq x hxSq]⟩
              · exact ⟨true, by
                  simp [parts, mem_restrictFinset, hMemHBOfNotSq x hxSq, hMemHBOfNotSq y hySq]⟩
        have hSplitEq := optRev_split_at_priceable (hBipSub HB1) hSplit
          (restrictFinset HB1 P) (fun x => w x.1) CB1
          (mem_restrictFinset.mpr (d.border_sub_P hqBor)) hCB1q
        rw [Fintype.sum_bool] at hSplitEq
        have hTrue : optRev (inducedSubgraph (inducedSubgraph T HB1) (parts true))
            (restrictFinset (parts true) (restrictFinset HB1 P))
            (fun x => w x.1.1) (CB1.restrictSub (parts true)) =
            optRev (inducedSubgraph T HB) (restrictFinset HB P) (fun x => w x.1)
              { yes := Finset.univ.filter fun x : {v // v ∈ HB} =>
                  (⟨x.1, (hHB_sub.trans hHB1_sub) x.2⟩ : {v // v ∈ H}) ∈ CA.yes
                no := Finset.univ.filter fun x : {v // v ∈ HB} =>
                  (⟨x.1, (hHB_sub.trans hHB1_sub) x.2⟩ : {v // v ∈ H}) ∈ CA.no
                disjoint := by
                  rw [Finset.disjoint_left]
                  intro x hxY hxN
                  exact Finset.disjoint_left.mp CA.disjoint
                    (Finset.mem_filter.mp hxY).2 (Finset.mem_filter.mp hxN).2 } :=
          optRev_induced_sub_eq (G := T) hHB_sub P w CB1 _
            (fun _ => by simp [CB1]) (fun _ => by simp [CB1])
        have hFalse : optRev (inducedSubgraph (inducedSubgraph T HB1) (parts false))
            (restrictFinset (parts false) (restrictFinset HB1 P))
            (fun x => w x.1.1) (CB1.restrictSub (parts false)) =
            optRev (inducedSubgraph T Sq) (restrictFinset Sq P) (fun x => w x.1)
              (if q ∈ A then Commitment.singletonYes ⟨q, hqSq⟩
               else Commitment.singletonNo ⟨q, hqSq⟩) :=
          optRev_induced_sub_eq (G := T) hSq_sub P w CB1 _
            (fun x => by
              simp only [CB1, Finset.mem_filter, Finset.mem_univ, true_and, CA, extendComm,
                Finset.mem_union, Finset.mem_inter, borderH, mem_restrictFinset]
              have hxNotC₀ : (⟨x.1, hHB1_sub (hSq_sub x.2)⟩ : {v // v ∈ H}) ∉ C₀.yes := fun h => by
                have ⟨hxC, hxNB⟩ := hC₀_yes _ h
                have := Finset.mem_inter.mpr ⟨hxC, x.2⟩
                rw [d.comp_inter_sub q hqBor, Finset.mem_singleton] at this
                exact hxNB (this ▸ hqBor)
              by_cases hqA : q ∈ A
              · simp only [hqA, ↓reduceIte, Commitment.singletonYes_yes, Finset.mem_singleton,
                  hxNotC₀, false_or]
                constructor
                · rintro ⟨_, hxB⟩
                  apply Subtype.ext
                  have := Finset.mem_inter.mpr ⟨d.border_sub_comp hxB, x.2⟩
                  rw [d.comp_inter_sub q hqBor, Finset.mem_singleton] at this
                  exact this
                · intro hEq; subst hEq; exact ⟨hqA, hqBor⟩
              · simp only [hqA, ↓reduceIte, Commitment.singletonNo_yes, Finset.notMem_empty,
                  iff_false, hxNotC₀, false_or, not_and]
                intro hxA hxB
                have := Finset.mem_inter.mpr ⟨d.border_sub_comp hxB, x.2⟩
                rw [d.comp_inter_sub q hqBor, Finset.mem_singleton] at this
                exact hqA (this ▸ hxA))
            (fun x => by
              simp only [CB1, Finset.mem_filter, Finset.mem_univ, true_and, CA, extendComm,
                Finset.mem_union, Finset.mem_sdiff, borderH, mem_restrictFinset]
              have hxNotC₀ : (⟨x.1, hHB1_sub (hSq_sub x.2)⟩ : {v // v ∈ H}) ∉ C₀.no := fun h => by
                have ⟨hxC, _, hxNB⟩ := hC₀_no _ h
                have := Finset.mem_inter.mpr ⟨hxC, x.2⟩
                rw [d.comp_inter_sub q hqBor, Finset.mem_singleton] at this
                exact hxNB (this ▸ hqBor)
              by_cases hqA : q ∈ A
              · simp only [hqA, ↓reduceIte, Commitment.singletonYes_no, Finset.notMem_empty,
                  iff_false, hxNotC₀, false_or, not_and]
                intro hxB hxNA
                have := Finset.mem_inter.mpr ⟨d.border_sub_comp hxB, x.2⟩
                rw [d.comp_inter_sub q hqBor, Finset.mem_singleton] at this
                exact hxNA (this.symm ▸ hqA)
              · simp only [hqA, ↓reduceIte, Commitment.singletonNo_no, Finset.mem_singleton,
                  hxNotC₀, false_or]
                constructor
                · rintro ⟨hxB, _⟩
                  apply Subtype.ext
                  have := Finset.mem_inter.mpr ⟨d.border_sub_comp hxB, x.2⟩
                  rw [d.comp_inter_sub q hqBor, Finset.mem_singleton] at this
                  exact this
                · intro hEq; subst hEq; exact ⟨hqBor, hqA⟩)
        rw [hSplitEq, hTrue, hFalse, ihB hBsub, Finset.sum_insert hqB]
        abel
    have hFull := hIndB border Finset.Subset.rfl
    dsimp only at hFull
    let eH : {v // v ∈ comp ∪ border.biUnion (subtreeVerts T r)} ≃ {v // v ∈ H} :=
      { toFun := fun x => ⟨x.1, d.cover.symm ▸ x.2⟩
        invFun := fun y => ⟨y.1, d.cover ▸ y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hIsoH : optRev (inducedSubgraph T (comp ∪ border.biUnion (subtreeVerts T r)))
        (restrictFinset (comp ∪ border.biUnion (subtreeVerts T r)) P) (fun x => w x.1)
        { yes := Finset.univ.filter fun x => (⟨x.1, d.cover.symm ▸ x.2⟩ : {v // v ∈ H}) ∈ CA.yes
          no := Finset.univ.filter fun x => (⟨x.1, d.cover.symm ▸ x.2⟩ : {v // v ∈ H}) ∈ CA.no
          disjoint := by
            rw [Finset.disjoint_left]
            intro x hxY hxN
            exact Finset.disjoint_left.mp CA.disjoint
              (Finset.mem_filter.mp hxY).2 (Finset.mem_filter.mp hxN).2 } =
        optRev (inducedSubgraph T H) (restrictFinset H P) (fun x => w x.1) CA := by
      apply iso_optRev_eq eH
      · intro _ _; rfl
      · intro _; simp [eH, mem_restrictFinset]
      · intro _; rfl
      · intro _; simp [eH]
      · intro _; simp [eH]
    rw [← hIsoH, hFull]
  apply le_antisymm
  · refine iSup₂_le fun AH hAH => ?_
    let A : Finset V := AH.image Subtype.val
    have hA : A ⊆ border := by
      intro v hv
      obtain ⟨x, hxAH, rfl⟩ := Finset.mem_image.mp hv
      exact mem_restrictFinset.mp (hAH hxAH)
    have hEqAH : restrictFinset H A = AH := by
      ext x
      simp only [mem_restrictFinset, A, Finset.mem_image]
      exact ⟨fun ⟨y, hy, hEq⟩ => Subtype.ext hEq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    rw [← hEqAH, hSplitA A hA]
    exact le_iSup₂_of_le A hA le_rfl
  · refine iSup₂_le fun A hA => ?_
    rw [← hSplitA A hA]
    have hSub : restrictFinset H A ⊆ borderH := fun x hx =>
      mem_restrictFinset.mpr (hA (mem_restrictFinset.mp hx))
    exact le_iSup₂_of_le (restrictFinset H A) hSub le_rfl

end IteratedVisibilitySplit

end Papers.arxiv_2607_16078
