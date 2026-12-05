module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kellerhals, Mitja Krebs, André
   Nichterlein, Stefan Schmid, "Designing Approximate Binary Trees for Trees", arXiv:2604.20786,
   https://arxiv.org/abs/2604.20786. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.SimpleGraph.RootedTreePoset

/-!
# Core Definitions for Designing Approximate Binary Trees for Trees

This module defines the problems **Tree in Binary Tree** (`TBT`) and
**Tree in Binary Tree With Steiner Nodes** (`TBT-SN`) from Kellerhals, Krebs, Nichterlein,
and Schmid (*Designing Approximate Binary Trees for Trees*, `arXiv:2604.20786`, Section 1,
`main.tex:235-237, 484-512`), together with the objective function, rooted-tree cost
decomposition, binary-tree characterization, and trivial `|E(G)| = n - 1` lower bound.

## Main definitions

* `Papers.arxiv_2604_20786.IsBinaryTree`: a simple graph that is a tree of maximum degree `≤ 3`.
* `Papers.arxiv_2604_20786.IsRootedBinaryTree`: a rooted tree where every node has
  at most two children.
* `Papers.arxiv_2604_20786.numChildren`: number `c_v` of children of `v` in a rooted tree
  `(G, r)`.
* `Papers.arxiv_2604_20786.rootedLeaves`: number of vertices with `0` children in `(G, r)`.
* `Papers.arxiv_2604_20786.edgeCost`: sum of `H`-distances over edges of `G` via `ι : V ↪ W`.
* `Papers.arxiv_2604_20786.tbtCost`: `TBT` objective (`edgeCost` with `ι = .refl V`).
* `Papers.arxiv_2604_20786.vertexCost`: per-vertex cost `cost_H(u) = ∑_{p(v) = u} dist_H(u, v)`.
* `Papers.arxiv_2604_20786.bestCaseHeight`: height `h_v = 1 + ⌊log_{Δ - 1} ⌈c_v / Δ⌉⌋`.

## Main results

* `Papers.arxiv_2604_20786.isBinaryTree_iff_exists_isRootedBinaryTree`: finite binary trees
  (`IsTree` with maximum degree `≤ 3`) are equivalent to trees admitting a binary rooting.
* `Papers.arxiv_2604_20786.edgeCost_eq_sum_vertexCost`: `cost_H = ∑ u, cost_H(u)`.
* `Papers.arxiv_2604_20786.sum_numChildren_eq`: `∑ u, c_u = |V(G)| - 1`.
* `Papers.arxiv_2604_20786.card_sub_one_le_edgeCost`: `|V(G)| - 1 ≤ cost_H` for connected `H`.
-/

public section

namespace Papers.arxiv_2604_20786

open SimpleGraph

section BinaryTreeDefs

variable {W : Type*}

/-- A (unrooted) binary tree is a tree in which every vertex has degree at most `3`.
Every finite such tree admits a root with at most `2` children per node (see
`isBinaryTree_iff_exists_isRootedBinaryTree`). -/
def IsBinaryTree (H : SimpleGraph W) : Prop :=
  H.IsTree ∧ ∀ w : W, (H.neighborSet w).encard ≤ 3

/-- A rooted binary tree `(H, o)` is a tree `H` with root `o` in which every node has at most
two children. -/
def IsRootedBinaryTree (H : SimpleGraph W) (hH : H.IsTree) (o : W) : Prop :=
  ∀ w : W, (hH.children o w).encard ≤ 2

/-- Characterization of `IsBinaryTree`. -/
theorem isBinaryTree_iff {H : SimpleGraph W} :
    IsBinaryTree H ↔ H.IsTree ∧ ∀ w : W, (H.neighborSet w).encard ≤ 3 :=
  Iff.rfl

/-- Characterization of `IsRootedBinaryTree`. -/
theorem isRootedBinaryTree_iff {H : SimpleGraph W} {hH : H.IsTree} {o : W} :
    IsRootedBinaryTree H hH o ↔ ∀ w : W, (hH.children o w).encard ≤ 2 :=
  Iff.rfl

/-- Every binary tree is a tree. -/
theorem IsBinaryTree.isTree {H : SimpleGraph W} (h : IsBinaryTree H) : H.IsTree :=
  h.1

/-- In a finite binary tree, every vertex has degree at most `3`. -/
theorem IsBinaryTree.degree_le_three [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (h : IsBinaryTree H) (w : W) : H.degree w ≤ 3 := by
  have hle := h.2 w
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at hle
  rw [← H.card_neighborSet_eq_degree]
  exact Nat.cast_le.mp hle

/-- A finite simple graph is a binary tree iff it is a tree with `maxDegree ≤ 3`. -/
theorem isBinaryTree_iff_maxDegree_le_three [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] :
    IsBinaryTree H ↔ H.IsTree ∧ H.maxDegree ≤ 3 := by
  constructor
  · intro h
    exact ⟨h.1, H.maxDegree_le_of_forall_degree_le 3 h.degree_le_three⟩
  · rintro ⟨hT, hmax⟩
    refine ⟨hT, fun w ↦ ?_⟩
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, H.card_neighborSet_eq_degree]
    exact Nat.cast_le.mpr ((H.degree_le_maxDegree w).trans hmax)

/-- A binary-tree property transfers across graph isomorphisms. -/
theorem IsBinaryTree.of_iso {W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H ≃g H') (h : IsBinaryTree H) : IsBinaryTree H' := by
  refine ⟨e.isTree_iff.mp h.1, fun w' ↦ ?_⟩
  have hbij : Set.BijOn e.symm (H'.neighborSet w') (H.neighborSet (e.symm w')) := by
    refine ⟨fun x hx ↦ ?_, e.symm.injective.injOn, fun y hy ↦ ?_⟩
    · simpa [SimpleGraph.mem_neighborSet] using (e.symm.map_rel_iff).mpr hx
    · refine ⟨e y, ?_, e.symm_apply_apply y⟩
      have : H'.Adj (e (e.symm w')) (e y) := e.map_rel_iff.mpr hy
      simpa [SimpleGraph.mem_neighborSet] using this
  rw [← hbij.injOn.encard_image, hbij.image_eq]
  exact h.2 (e.symm w')

/-- At the root `o` of a rooted tree `(H, o)`, the neighbor set equals the child set. -/
theorem neighborSet_root_eq_children {H : SimpleGraph W} (hH : H.IsTree) (o : W) :
    H.neighborSet o = hH.children o o := by
  ext v
  simp only [SimpleGraph.mem_neighborSet, IsTree.mem_children_iff, hH.isChild_def,
    hH.isAncestor_root, and_true]

/-- At any non-root vertex `w ≠ o` of a rooted tree `(H, o)`, the neighbor set is the child set
together with the unique parent `hH.treeParent o w`. -/
theorem neighborSet_eq_insert_parent_children {H : SimpleGraph W} (hH : H.IsTree) {o w : W}
    (hwo : w ≠ o) :
    H.neighborSet w = insert (hH.treeParent o w) (hH.children o w) := by
  ext v
  simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, IsTree.mem_children_iff]
  rw [hH.adj_iff_isChild_or_isChild (o := o)]
  constructor
  · rintro (hvw | hvw)
    · exact Or.inr hvw
    · exact Or.inl ((hH.treeParent_eq_iff hwo).mpr hvw).symm
  · rintro (rfl | hvw)
    · exact Or.inr (hH.isChild_treeParent hwo)
    · exact Or.inl hvw

/-- Every rooted binary tree is a binary tree (degree `≤ 3`). -/
theorem IsRootedBinaryTree.isBinaryTree {H : SimpleGraph W} {hH : H.IsTree} {o : W}
    (h : IsRootedBinaryTree H hH o) : IsBinaryTree H := by
  refine ⟨hH, fun w ↦ ?_⟩
  by_cases hwo : w = o
  · subst hwo
    rw [neighborSet_root_eq_children hH w]
    exact (h w).trans (by norm_num)
  · rw [neighborSet_eq_insert_parent_children hH hwo]
    calc (insert (hH.treeParent o w) (hH.children o w)).encard
      _ ≤ (hH.children o w).encard + 1 := Set.encard_insert_le _ _
      _ ≤ 2 + 1 := add_le_add_left (h w) 1
      _ = 3 := by norm_num

/-- In a finite rooted tree `(H, o)`, the root has `degree o` children. -/
theorem card_childrenFinset_root [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H.IsTree) (o : W) :
    (hH.childrenFinset o o).card = H.degree o := by
  have hdeg : H.degree o = (H.neighborSet o).ncard := by
    rw [← H.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hch : (hH.childrenFinset o o).card = (hH.children o o).ncard := by
    rw [← hH.coe_childrenFinset o o, Set.ncard_coe_finset]
  rw [hdeg, hch, neighborSet_root_eq_children hH o]

/-- In a finite rooted tree `(H, o)`, every non-root vertex `w` has `degree w - 1` children. -/
theorem card_childrenFinset_of_ne_root [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H.IsTree) {o w : W} (hwo : w ≠ o) :
    (hH.childrenFinset o w).card = H.degree w - 1 := by
  have hdeg : H.degree w = (H.neighborSet w).ncard := by
    rw [← H.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hch : (hH.childrenFinset o w).card = (hH.children o w).ncard := by
    rw [← hH.coe_childrenFinset o w, Set.ncard_coe_finset]
  have hnot : hH.treeParent o w ∉ hH.children o w := by
    intro hc
    exact (hH.isChild_treeParent hwo).ne (hH.isAncestor_antisymm
      (hH.isChild_treeParent hwo).isAncestor hc.isAncestor)
  rw [hdeg, hch, neighborSet_eq_insert_parent_children hH hwo,
    Set.ncard_insert_of_notMem hnot (hH.finite_children o w)]
  omega

/-- Every finite tree has a vertex of degree at most `1`. -/
theorem exists_degree_le_one_of_isTree [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H.IsTree) : ∃ w : W, H.degree w ≤ 1 := by
  by_contra h
  push Not at h
  have hsum_ge : 2 * Fintype.card W ≤ ∑ w : W, H.degree w := by
    calc 2 * Fintype.card W
      _ = ∑ _w : W, 2 := by simp [mul_comm]
      _ ≤ ∑ w : W, H.degree w := Finset.sum_le_sum fun w _ ↦ h w
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hcard := hH.card_edgeFinset
  omega

/-- A finite graph is a binary tree iff it is a tree admitting a root in which every node has
at most two children. -/
theorem isBinaryTree_iff_exists_isRootedBinaryTree [Finite W] {H : SimpleGraph W} :
    IsBinaryTree H ↔ ∃ (hH : H.IsTree) (o : W), IsRootedBinaryTree H hH o := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  constructor
  · intro h
    obtain ⟨o, ho⟩ := exists_degree_le_one_of_isTree h.1
    refine ⟨h.1, o, fun w ↦ ?_⟩
    have hch : (h.1.children o w).encard = ((h.1.childrenFinset o w).card : ℕ∞) := by
      rw [← h.1.coe_childrenFinset o w, Set.encard_coe_eq_coe_finsetCard]
    rw [hch]
    by_cases hwo : w = o
    · subst hwo
      rw [card_childrenFinset_root h.1 w]
      exact_mod_cast (ho.trans (by omega : 1 ≤ 2))
    · rw [card_childrenFinset_of_ne_root h.1 hwo]
      have h3 := h.degree_le_three w
      exact_mod_cast (by omega : H.degree w - 1 ≤ 2)
  · rintro ⟨hH, o, hroot⟩
    exact hroot.isBinaryTree

end BinaryTreeDefs

section CostDefs

variable {V W : Type*}

/-- The number `c_u` of children of `u` in a rooted tree `(G, r)` (`main.tex:491`). -/
noncomputable def numChildren (G : SimpleGraph V) (hG : G.IsTree) (r u : V) : ℕ :=
  (hG.children r u).ncard

/-- `numChildren` equals the cardinality of `hG.childrenFinset r u` in locally finite trees. -/
theorem numChildren_eq_card_childrenFinset (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) (r u : V) :
    numChildren G hG r u = (hG.childrenFinset r u).card := by
  rw [numChildren, ← hG.coe_childrenFinset r u, Set.ncard_coe_finset]

/-- The number of leaves (vertices with `0` children) in the rooted tree `(G, r)`. -/
noncomputable def rootedLeaves [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) (r : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : V ↦ numChildren G hG r u = 0).card

/-- Total embedding cost `cost_H = ∑_{uv ∈ E(G)} dist_H(ι u, ι v)` (`main.tex:237, 497`). -/
noncomputable def edgeCost [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W) (ι : V ↪ W) : ℕ := by
  classical
  exact ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ H.dist (ι u) (ι v), fun _ _ ↦ H.dist_comm⟩ e

/-- The `Tree in Binary Tree` (`TBT`) cost for a host graph `H` on the same vertex set `V`. -/
noncomputable def tbtCost [Fintype V] (G H : SimpleGraph V) : ℕ :=
  edgeCost G H (Function.Embedding.refl V)

/-- Per-vertex cost contribution `cost_H(u) = ∑_{v : p(v) = u} dist_H(ι u, ι v)`
(`main.tex:500`). -/
noncomputable def vertexCost [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    (H : SimpleGraph W) (ι : V ↪ W) (u : V) : ℕ := by
  classical
  exact ∑ v ∈ hG.childrenFinset r u, H.dist (ι u) (ι v)

/-- Best-case height `h_v = 1 + ⌊log_{Δ - 1} ⌈c_v / Δ⌉⌋` (`main.tex:603`), written via
integer division and `Nat.log` (proved equal to `1 + ⌊Real.logb (Δ - 1) ⌈c / Δ⌉₊⌋` for
`Δ ≥ 3` and `c > 0` in `LowerBound.lean`). -/
@[expose] def bestCaseHeight (Δ c : ℕ) : ℕ :=
  1 + Nat.log (Δ - 1) ((c + Δ - 1) / Δ)

theorem bestCaseHeight_eq (Δ c : ℕ) :
    bestCaseHeight Δ c = 1 + Nat.log (Δ - 1) ((c + Δ - 1) / Δ) :=
  rfl

/-- `tbtCost G H` is `edgeCost` via the identity embedding. -/
theorem tbtCost_eq_edgeCost [Fintype V] (G H : SimpleGraph V) :
    tbtCost G H = edgeCost G H (Function.Embedding.refl V) := by
  rfl

/-- `edgeCost` written with an explicit `[DecidableRel G.Adj]` instance. -/
theorem edgeCost_eq_sum_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) (ι : V ↪ W) :
    edgeCost G H ι =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ H.dist (ι u) (ι v), fun _ _ ↦ H.dist_comm⟩ e := by
  unfold edgeCost
  congr 1
  ext e
  simp

/-- `vertexCost` written with an explicit `[DecidableRel G.Adj]` instance. -/
theorem vertexCost_eq_sum_childrenFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsTree) (r : V) (H : SimpleGraph W) (ι : V ↪ W) (u : V) :
    vertexCost G hG r H ι u = ∑ v ∈ hG.childrenFinset r u, H.dist (ι u) (ι v) := by
  unfold vertexCost
  congr 1

/-- Transporting `vertexCost` across a graph isomorphism `e : H ≃g H'`. -/
theorem vertexCost_congr_iso [Fintype V] {W' : Type*} (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') (ι : V ↪ W) (u : V) :
    vertexCost G hG r H' (ι.trans e.toEquiv.toEmbedding) u = vertexCost G hG r H ι u := by
  classical
  simp only [vertexCost]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hed : H'.edist (e (ι u)) (e (ι v)) = H.edist (ι u) (ι v) := e.edist_eq (ι u) (ι v)
  change (H'.edist (e (ι u)) (e (ι v))).toNat = (H.edist (ι u) (ι v)).toNat
  rw [hed]

/-- Transporting `edgeCost` across a graph isomorphism `e : H ≃g H'`. -/
theorem edgeCost_congr_iso [Fintype V] {W' : Type*} (G : SimpleGraph V)
    {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') (ι : V ↪ W) :
    edgeCost G H' (ι.trans e.toEquiv.toEmbedding) = edgeCost G H ι := by
  classical
  simp only [edgeCost]
  refine Finset.sum_congr rfl fun sym _ ↦ ?_
  induction sym using Sym2.ind with
  | _ u v =>
    have hed : H'.edist (e (ι u)) (e (ι v)) = H.edist (ι u) (ι v) := e.edist_eq (ι u) (ι v)
    change (H'.edist (e (ι u)) (e (ι v))).toNat = (H.edist (ι u) (ι v)).toNat
    rw [hed]

/-- Cost decomposition into per-vertex child sums: `cost_H = ∑ u, cost_H(u)`
(`main.tex:502-505`). -/
theorem edgeCost_eq_sum_vertexCost [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    (H : SimpleGraph W) (ι : V ↪ W) :
    edgeCost G H ι = ∑ u : V, vertexCost G hG r H ι u := by
  classical
  let f : V → ℕ := fun v ↦ H.dist (ι (hG.treeParent r v)) (ι v)
  have h1 : edgeCost G H ι = ∑ w : {v : V // v ≠ r}, f w.1 := by
    simp only [edgeCost]
    rw [← Finset.sum_attach G.edgeFinset]
    refine (Fintype.sum_equiv (hG.treeParentEdgeEquiv r) _ _ fun w ↦ ?_).symm
    change f w.1 = Sym2.lift ⟨fun u v ↦ H.dist (ι u) (ι v), fun _ _ ↦ H.dist_comm⟩
      ((hG.treeParentEdgeEquiv r w : G.edgeFinset) : Sym2 V)
    rw [hG.treeParentEdgeEquiv_apply_coe r w]
    rfl
  have h2 : ∑ w : {v : V // v ≠ r}, f w.1 =
      ∑ u : V, ∑ v ∈ hG.childrenFinset r u, H.dist (ι u) (ι v) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun v : V ↦ v ≠ r) (fun v ↦ by simp)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := hG.treeParent r) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfilt : (Finset.univ.filter fun v : V ↦ v ≠ r).filter (fun v ↦ hG.treeParent r v = u) =
        hG.childrenFinset r u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsTree.mem_childrenFinset_iff]
      constructor
      · rintro ⟨hv, hpu⟩
        exact (hG.treeParent_eq_iff hv).mp hpu
      · intro hch
        exact ⟨hch.ne_root, (hG.treeParent_eq_iff hch.ne_root).mpr hch⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hch : hG.IsChild r u v := (hG.mem_childrenFinset_iff).mp hv
    simp only [f, hG.isAncestor_treeParent_of_isChild hch]
  rw [h1, h2]
  rfl

/-- The sum of child counts over all vertices of a finite rooted tree equals `|V(G)| - 1`. -/
theorem sum_numChildren_eq [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) (r : V) :
    ∑ u : V, numChildren G hG r u = Fintype.card V - 1 := by
  classical
  have h1 : ∑ u : V, numChildren G hG r u =
      ∑ u : V, (hG.childrenFinset r u).card := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    exact numChildren_eq_card_childrenFinset G hG r u
  rw [h1]
  have h2 : ∑ u : V, (hG.childrenFinset r u).card =
      (Finset.univ.filter fun v : V ↦ v ≠ r).card := by
    rw [Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun v : V ↦ v ≠ r)
        (g := hG.treeParent r) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.card_eq_sum_ones]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsTree.mem_childrenFinset_iff]
    constructor
    · intro hch
      exact ⟨hch.ne_root, (hG.treeParent_eq_iff hch.ne_root).mpr hch⟩
    · rintro ⟨hv, hpu⟩
      exact (hG.treeParent_eq_iff hv).mp hpu
  rw [h2]
  have hfilt : (Finset.univ.filter fun v : V ↦ v ≠ r) = Finset.univ.erase r := by
    ext v
    simp [ne_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

/-- The sum `∑_{u : c_u ≥ 1} (c_u - 1)` equals `rootedLeaves G hG r - 1` (used in
`lem:approximation-steiner` to bound the number of Steiner nodes by the number of leaves in `G`). -/
theorem sum_numChildren_sub_one_eq_rootedLeaves_sub_one [Fintype V] (G : SimpleGraph V)
    (hG : G.IsTree) (r : V) :
    ∑ u : V, (numChildren G hG r u - 1) = rootedLeaves G hG r - 1 := by
  classical
  have hsum := sum_numChildren_eq G hG r
  let posSet := Finset.univ.filter fun u : V ↦ numChildren G hG r u ≠ 0
  let zeroSet := Finset.univ.filter fun u : V ↦ numChildren G hG r u = 0
  have hdisj : Disjoint posSet zeroSet :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hunion : posSet ∪ zeroSet = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, posSet, zeroSet]
    exact iff_true_intro (em' _)
  have hcard_add : posSet.card + zeroSet.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hpos_sum : ∑ u ∈ posSet, numChildren G hG r u = Fintype.card V - 1 := by
    rw [← hsum, ← hunion, Finset.sum_union hdisj]
    have hz : ∑ u ∈ zeroSet, numChildren G hG r u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ (Finset.mem_filter.mp hu).2
    omega
  have hsub_sum : ∑ u : V, (numChildren G hG r u - 1) =
      ∑ u ∈ posSet, (numChildren G hG r u - 1) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hz : ∑ u ∈ zeroSet, (numChildren G hG r u - 1) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
    omega
  have hsub_add : ∑ u ∈ posSet, (numChildren G hG r u - 1) + posSet.card =
      ∑ u ∈ posSet, numChildren G hG r u := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hne : numChildren G hG r u ≠ 0 := (Finset.mem_filter.mp hu).2
    omega
  have hVpos : 1 ≤ Fintype.card V := by
    have : Nonempty V := ⟨r⟩
    exact Fintype.card_pos
  have hleaves_pos : 1 ≤ zeroSet.card := by
    by_contra h0
    have hz0 : zeroSet.card = 0 := by omega
    have hpos_ge : posSet.card ≤ ∑ u ∈ posSet, numChildren G hG r u := by
      calc posSet.card
        _ = ∑ _u ∈ posSet, 1 := Finset.card_eq_sum_ones _
        _ ≤ ∑ u ∈ posSet, numChildren G hG r u := Finset.sum_le_sum fun u hu ↦ by
            have := (Finset.mem_filter.mp hu).2
            omega
    omega
  have hrl : rootedLeaves G hG r = zeroSet.card := by
    unfold rootedLeaves
    congr 1
  omega

/-- Every graph `H` in which adjacent vertices of `G` remain reachable incurs cost at least
`|E(G)| = |V(G)| - 1` (`main.tex:974`). -/
theorem card_sub_one_le_edgeCost [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (H : SimpleGraph W) (ι : V ↪ W) (hreach : ∀ u v, G.Adj u v → H.Reachable (ι u) (ι v)) :
    Fintype.card V - 1 ≤ edgeCost G H ι := by
  classical
  have hcard : G.edgeFinset.card = Fintype.card V - 1 := by
    have := hG.card_edgeFinset
    omega
  rw [← hcard, edgeCost]
  calc G.edgeFinset.card
    _ = ∑ _e ∈ G.edgeFinset, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ H.dist (ι u) (ι v), fun _ _ ↦ H.dist_comm⟩ e := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.lift_mk]
        have hadj : G.Adj u v := G.mem_edgeFinset.mp he
        have hne : ι u ≠ ι v := fun h ↦ hadj.ne (ι.injective h)
        exact (hreach u v hadj).pos_dist_of_ne hne

/-- Corollary of `card_sub_one_le_edgeCost` for any connected supergraph `H`. -/
theorem card_sub_one_le_edgeCost_of_connected [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (H : SimpleGraph W) (ι : V ↪ W) (hH : H.Connected) :
    Fintype.card V - 1 ≤ edgeCost G H ι :=
  card_sub_one_le_edgeCost G hG H ι fun u v _ ↦ hH (ι u) (ι v)

end CostDefs

end Papers.arxiv_2604_20786
