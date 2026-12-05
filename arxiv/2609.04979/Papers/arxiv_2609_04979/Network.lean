module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, Louxin Zhang, "A Short
   Combinatorial Proof of the Pons-Batle Identity for Counting Tree-Child Networks",
   arXiv:2609.04979, https://arxiv.org/abs/2609.04979v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Binary Phylogenetic Networks, Tree-Child Networks, and Basic Degree Identities

This module formalizes Section 2 of Yu and Zhang (`arXiv:2609.04979`), built
directly on canonical `Digraph` and `Digraph.IsAcyclic` carriers:

1. `BinaryPhylogeneticNetwork V L`: a finite acyclic digraph with no parallel edges, a unique
   root of indegree `0` and outdegree `1`, leaves of indegree `1` and outdegree `0` bijectively
   labeled by `L`, tree nodes of indegree `1` and outdegree `2`, and reticulation nodes of
   indegree `2` and outdegree `1`.
2. `BinaryPhylogeneticNetwork.IsTreeChild`, free nodes, free edges, tree edges, and reticulation
   edges.
3. Proposition 2.1: vertex, tree-node, free-tree-node, free-node, and
   tree-edge counts, together with `reticCount < Fintype.card L`.

## Main declarations

- `BinaryPhylogeneticNetwork`, `BinaryPhylogeneticNetwork.IsLeaf`,
  `BinaryPhylogeneticNetwork.IsTreeNode`, `BinaryPhylogeneticNetwork.IsReticNode`,
  `BinaryPhylogeneticNetwork.IsTreeChild`, `BinaryPhylogeneticNetwork.IsFreeNode`,
  `BinaryPhylogeneticNetwork.IsFreeEdge`, `BinaryPhylogeneticNetwork.IsTreeEdge`,
  `BinaryPhylogeneticNetwork.IsReticEdge`
- `BinaryPhylogeneticNetwork.card_treeNodes`,
  `BinaryPhylogeneticNetwork.card_freeTreeNodes`,
  `BinaryPhylogeneticNetwork.card_freeNodes`,
  `BinaryPhylogeneticNetwork.card_treeEdges`,
  `BinaryPhylogeneticNetwork.reticCount_lt_taxa`,
  `BinaryPhylogeneticNetwork.card_vertices_eq`

## Source correspondence

- `PB_Proof.tex`, Section 2 and Proposition 2.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04979

open Digraph Finset Function Relation

/-! ### 1. Binary Phylogenetic Networks and Node/Edge Classification -/

/-- A binary phylogenetic network on finite vertex type `V` with leaves labeled bijectively by
`L`. Since `digraph : Digraph V`, there are no parallel edges. -/
structure BinaryPhylogeneticNetwork (V L : Type*) [Fintype V] [Fintype L] where
  /-- Underlying directed graph (simple arcs, hence no parallel edges). -/
  digraph : Digraph V
  /-- Acyclicity of the network. -/
  acyclic : digraph.IsAcyclic
  /-- The unique root of indegree `0` and outdegree `1`. -/
  root : V
  /-- The root has indegree `0`. -/
  root_inDegree : digraph.inDegree root = 0
  /-- The root has outdegree `1`. -/
  root_outDegree : digraph.outDegree root = 1
  /-- Bijection between leaves (vertices of outdegree `0`) and taxon labels `L`. -/
  leafEquiv : {v : V // digraph.outDegree v = 0} ≃ L
  /-- Every vertex is the root, a leaf, a tree node, or a reticulation node. -/
  vertex_deg_dichotomy : ∀ v : V,
    v = root ∨
    (digraph.outDegree v = 0 ∧ digraph.inDegree v = 1) ∨
    (digraph.inDegree v = 1 ∧ digraph.outDegree v = 2) ∨
    (digraph.inDegree v = 2 ∧ digraph.outDegree v = 1)

namespace BinaryPhylogeneticNetwork

section Basic
variable {V L : Type*} [Fintype V] [Fintype L]

@[ext]
theorem ext {N₁ N₂ : BinaryPhylogeneticNetwork V L}
    (hd : N₁.digraph = N₂.digraph) (hr : N₁.root = N₂.root)
    (hl : ∀ v (h₁ : N₁.digraph.outDegree v = 0) (h₂ : N₂.digraph.outDegree v = 0),
      N₁.leafEquiv ⟨v, h₁⟩ = N₂.leafEquiv ⟨v, h₂⟩) : N₁ = N₂ := by
  cases N₁; cases N₂
  dsimp only at hd hr hl
  subst hd hr
  congr 1
  ext ⟨v, hv⟩
  exact hl v hv hv

/-- A vertex `v` is a leaf iff its outdegree is `0`. -/
def IsLeaf (N : BinaryPhylogeneticNetwork V L) (v : V) : Prop :=
  N.digraph.outDegree v = 0

lemma isLeaf_def (N : BinaryPhylogeneticNetwork V L) (v : V) :
    N.IsLeaf v = (N.digraph.outDegree v = 0) := by rfl

@[simp, grind =]
theorem isLeaf_iff {N : BinaryPhylogeneticNetwork V L} {v : V} :
    N.IsLeaf v ↔ N.digraph.outDegree v = 0 := by rw [isLeaf_def]

/-- A vertex `v` is a tree node iff it has indegree `1` and outdegree `2`. -/
def IsTreeNode (N : BinaryPhylogeneticNetwork V L) (v : V) : Prop :=
  N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 2

lemma isTreeNode_def (N : BinaryPhylogeneticNetwork V L) (v : V) :
    N.IsTreeNode v = (N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 2) := by rfl

@[simp, grind =]
theorem isTreeNode_iff {N : BinaryPhylogeneticNetwork V L} {v : V} :
    N.IsTreeNode v ↔ N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 2 := by
  rw [isTreeNode_def]

/-- A vertex `v` is a reticulation node iff it has indegree `2` and outdegree `1`. -/
def IsReticNode (N : BinaryPhylogeneticNetwork V L) (v : V) : Prop :=
  N.digraph.inDegree v = 2 ∧ N.digraph.outDegree v = 1

lemma isReticNode_def (N : BinaryPhylogeneticNetwork V L) (v : V) :
    N.IsReticNode v = (N.digraph.inDegree v = 2 ∧ N.digraph.outDegree v = 1) := by rfl

@[simp, grind =]
theorem isReticNode_iff {N : BinaryPhylogeneticNetwork V L} {v : V} :
    N.IsReticNode v ↔ N.digraph.inDegree v = 2 ∧ N.digraph.outDegree v = 1 := by
  rw [isReticNode_def]

theorem root_ne_of_isLeaf {N : BinaryPhylogeneticNetwork V L} {v : V} (hv : N.IsLeaf v) :
    v ≠ N.root := by
  intro h; rw [h, isLeaf_iff, N.root_outDegree] at hv; exact one_ne_zero hv

theorem root_ne_of_isTreeNode {N : BinaryPhylogeneticNetwork V L} {v : V}
    (hv : N.IsTreeNode v) : v ≠ N.root := by
  intro h; rw [h, isTreeNode_iff, N.root_inDegree] at hv; exact zero_ne_one hv.1

theorem root_ne_of_isReticNode {N : BinaryPhylogeneticNetwork V L} {v : V}
    (hv : N.IsReticNode v) : v ≠ N.root := by
  intro h; rw [h, isReticNode_iff, N.root_inDegree] at hv; omega

theorem isLeaf_inDegree_eq {N : BinaryPhylogeneticNetwork V L} {v : V} (hv : N.IsLeaf v) :
    N.digraph.inDegree v = 1 := by
  rcases N.vertex_deg_dichotomy v with rfl | h1 | h2 | h3
  · exact (root_ne_of_isLeaf hv rfl).elim
  · exact h1.2
  · rw [isLeaf_iff] at hv; omega
  · rw [isLeaf_iff] at hv; omega

theorem inDegree_eq_zero_iff {N : BinaryPhylogeneticNetwork V L} {v : V} :
    N.digraph.inDegree v = 0 ↔ v = N.root := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ N.root_inDegree⟩
  rcases N.vertex_deg_dichotomy v with rfl | h1 | h2 | h3
  · rfl
  · omega
  · omega
  · omega

theorem isSource_iff_eq_root {N : BinaryPhylogeneticNetwork V L} {v : V} :
    N.digraph.IsSource v ↔ v = N.root := by
  rw [Digraph.isSource_iff_inDegree_eq_zero, inDegree_eq_zero_iff]

theorem isSink_iff_isLeaf {N : BinaryPhylogeneticNetwork V L} {v : V} :
    N.digraph.IsSink v ↔ N.IsLeaf v := by
  rw [Digraph.isSink_iff_outDegree_eq_zero, isLeaf_iff]

theorem eq_or_isLeaf_or_isTreeNode_or_isReticNode (N : BinaryPhylogeneticNetwork V L) (v : V) :
    v = N.root ∨ N.IsLeaf v ∨ N.IsTreeNode v ∨ N.IsReticNode v := by
  rcases N.vertex_deg_dichotomy v with rfl | ⟨h0, _⟩ | h2 | h3
  · exact .inl rfl
  · exact .inr (.inl (isLeaf_iff.mpr h0))
  · exact .inr (.inr (.inl (isTreeNode_iff.mpr h2)))
  · exact .inr (.inr (.inr (isReticNode_iff.mpr h3)))

theorem not_isReticNode_iff_of_adj {N : BinaryPhylogeneticNetwork V L} {u c : V}
    (huc : N.digraph.Adj u c) : ¬ N.IsReticNode c ↔ N.IsLeaf c ∨ N.IsTreeNode c := by
  have hpos : 0 < N.digraph.inDegree c := Digraph.inDegree_pos_iff.mpr ⟨u, huc⟩
  rcases N.eq_or_isLeaf_or_isTreeNode_or_isReticNode c with rfl | hc | hc | hc
  · rw [N.root_inDegree] at hpos; exact (Nat.lt_irrefl 0 hpos).elim
  · exact iff_of_true (fun hr ↦ by rw [isLeaf_iff] at hc; rw [isReticNode_iff] at hr; omega)
      (.inl hc)
  · exact iff_of_true (fun hr ↦ by rw [isTreeNode_iff] at hc; rw [isReticNode_iff] at hr; omega)
      (.inr hc)
  · exact iff_of_false (fun h ↦ h hc) (by
      rintro (hl | ht)
      · rw [isLeaf_iff] at hl; rw [isReticNode_iff] at hc; omega
      · rw [isTreeNode_iff] at ht; rw [isReticNode_iff] at hc; omega)

theorem inDegree_eq_one_of_adj_of_not_isRetic {N : BinaryPhylogeneticNetwork V L} {u c : V}
    (huc : N.digraph.Adj u c) (hc : ¬ N.IsReticNode c) : N.digraph.inDegree c = 1 := by
  rcases (not_isReticNode_iff_of_adj huc).mp hc with hl | ht
  · exact isLeaf_inDegree_eq hl
  · exact ht.1

theorem eq_of_adj_of_not_isRetic {N : BinaryPhylogeneticNetwork V L} {u₁ u₂ c : V}
    (h₁ : N.digraph.Adj u₁ c) (h₂ : N.digraph.Adj u₂ c) (hc : ¬ N.IsReticNode c) : u₁ = u₂ := by
  classical
  have hind : N.digraph.inDegree c = 1 := inDegree_eq_one_of_adj_of_not_isRetic h₁ hc
  rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_one] at hind
  obtain ⟨u, hu⟩ := hind
  have hu₁ : u₁ ∈ Finset.univ.filter (fun x ↦ N.digraph.Adj x c) := by simpa using h₁
  have hu₂ : u₂ ∈ Finset.univ.filter (fun x ↦ N.digraph.Adj x c) := by simpa using h₂
  rw [hu, Finset.mem_singleton] at hu₁ hu₂
  exact hu₁.trans hu₂.symm

/-- Every vertex in `N` is reachable from `N.root`. -/
theorem reflTransGen_root (N : BinaryPhylogeneticNetwork V L) (v : V) :
    ReflTransGen N.digraph.Adj N.root v := by
  have hwf : WellFounded (TransGen N.digraph.Adj) := by
    have : IsTrans V (TransGen N.digraph.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
    have : Std.Irrefl (TransGen N.digraph.Adj) := ⟨N.acyclic⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction v using hwf.induction with
  | h x ih =>
    by_cases hrt : x = N.root
    · rw [hrt]
    · have hnz : N.digraph.inDegree x ≠ 0 := mt inDegree_eq_zero_iff.mp hrt
      obtain ⟨u, hux⟩ := Digraph.inDegree_pos_iff.mp (Nat.pos_of_ne_zero hnz)
      exact (ih u (TransGen.single hux)).tail hux

/-- The unique leaf vertex carrying taxon label `a : L`. -/
def leafOf (N : BinaryPhylogeneticNetwork V L) (a : L) : V :=
  (N.leafEquiv.symm a).1

lemma leafOf_def (N : BinaryPhylogeneticNetwork V L) (a : L) :
    N.leafOf a = (N.leafEquiv.symm a).1 := by rfl

theorem isLeaf_leafOf (N : BinaryPhylogeneticNetwork V L) (a : L) : N.IsLeaf (N.leafOf a) := by
  rw [leafOf_def, isLeaf_iff]; exact (N.leafEquiv.symm a).2

theorem leafOf_injective (N : BinaryPhylogeneticNetwork V L) : Injective N.leafOf := by
  intro a b hab
  rw [leafOf_def, leafOf_def] at hab
  exact N.leafEquiv.symm.injective (Subtype.ext hab)

@[simp]
theorem leafOf_inj {N : BinaryPhylogeneticNetwork V L} {a b : L} :
    N.leafOf a = N.leafOf b ↔ a = b :=
  N.leafOf_injective.eq_iff

@[simp]
theorem leafEquiv_leafOf (N : BinaryPhylogeneticNetwork V L) (a : L) :
    N.leafEquiv ⟨N.leafOf a, isLeaf_iff.mp (N.isLeaf_leafOf a)⟩ = a := by
  simp only [leafOf_def]
  exact N.leafEquiv.apply_symm_apply a

@[simp]
theorem leafOf_leafEquiv (N : BinaryPhylogeneticNetwork V L) (v : V)
    (hv : N.digraph.outDegree v = 0) : N.leafOf (N.leafEquiv ⟨v, hv⟩) = v := by
  rw [leafOf_def]
  exact congrArg Subtype.val (N.leafEquiv.symm_apply_apply ⟨v, hv⟩)

/-- A directed edge `(u, v)` is a reticulation edge iff `v` is a reticulation node. -/
def IsReticEdge (N : BinaryPhylogeneticNetwork V L) (u v : V) : Prop :=
  N.digraph.Adj u v ∧ N.IsReticNode v

lemma isReticEdge_def (N : BinaryPhylogeneticNetwork V L) (u v : V) :
    N.IsReticEdge u v = (N.digraph.Adj u v ∧ N.IsReticNode v) := by rfl

@[simp, grind =]
theorem isReticEdge_iff {N : BinaryPhylogeneticNetwork V L} {u v : V} :
    N.IsReticEdge u v ↔ N.digraph.Adj u v ∧ N.IsReticNode v := by rw [isReticEdge_def]

/-- A directed edge `(u, v)` is a tree edge iff `v` is a tree node or a leaf. -/
def IsTreeEdge (N : BinaryPhylogeneticNetwork V L) (u v : V) : Prop :=
  N.digraph.Adj u v ∧ ¬ N.IsReticNode v

lemma isTreeEdge_def (N : BinaryPhylogeneticNetwork V L) (u v : V) :
    N.IsTreeEdge u v = (N.digraph.Adj u v ∧ ¬ N.IsReticNode v) := by rfl

@[simp, grind =]
theorem isTreeEdge_iff {N : BinaryPhylogeneticNetwork V L} {u v : V} :
    N.IsTreeEdge u v ↔ N.digraph.Adj u v ∧ ¬ N.IsReticNode v := by rw [isTreeEdge_def]

theorem isTreeEdge_iff_isLeaf_or_isTreeNode {N : BinaryPhylogeneticNetwork V L} {u v : V} :
    N.IsTreeEdge u v ↔ N.digraph.Adj u v ∧ (N.IsLeaf v ∨ N.IsTreeNode v) := by
  rw [isTreeEdge_iff]
  refine ⟨fun ⟨huv, hv⟩ ↦ ⟨huv, (not_isReticNode_iff_of_adj huv).mp hv⟩, ?_⟩
  rintro ⟨huv, hv⟩
  exact ⟨huv, (not_isReticNode_iff_of_adj huv).mpr hv⟩

/-- A binary phylogenetic network is a *tree-child network* if every non-leaf vertex has at least
one child that is a leaf or a tree node (equivalently, not a reticulation node). -/
def IsTreeChild (N : BinaryPhylogeneticNetwork V L) : Prop :=
  ∀ v : V, ¬ N.IsLeaf v → ∃ c : V, N.digraph.Adj v c ∧ ¬ N.IsReticNode c

lemma isTreeChild_def (N : BinaryPhylogeneticNetwork V L) :
    N.IsTreeChild =
      (∀ v : V, ¬ N.IsLeaf v → ∃ c : V, N.digraph.Adj v c ∧ ¬ N.IsReticNode c) := by rfl

theorem isTreeChild_iff {N : BinaryPhylogeneticNetwork V L} :
    N.IsTreeChild ↔
      ∀ v : V, ¬ N.IsLeaf v → ∃ c : V, N.digraph.Adj v c ∧ (N.IsLeaf c ∨ N.IsTreeNode c) := by
  rw [isTreeChild_def]
  constructor
  · intro h v hv
    obtain ⟨c, hvc, hc⟩ := h v hv
    exact ⟨c, hvc, (not_isReticNode_iff_of_adj hvc).mp hc⟩
  · intro h v hv
    obtain ⟨c, hvc, hc⟩ := h v hv
    exact ⟨c, hvc, (not_isReticNode_iff_of_adj hvc).mpr hc⟩

/-- A vertex `v` is *free* if it is the root or a tree node with no reticulation child. -/
def IsFreeNode (N : BinaryPhylogeneticNetwork V L) (v : V) : Prop :=
  (v = N.root ∨ N.IsTreeNode v) ∧ ∀ c : V, N.digraph.Adj v c → ¬ N.IsReticNode c

lemma isFreeNode_def (N : BinaryPhylogeneticNetwork V L) (v : V) :
    N.IsFreeNode v =
      ((v = N.root ∨ N.IsTreeNode v) ∧ ∀ c : V, N.digraph.Adj v c → ¬ N.IsReticNode c) := by rfl

@[simp, grind =]
theorem isFreeNode_iff {N : BinaryPhylogeneticNetwork V L} {v : V} :
    N.IsFreeNode v ↔
      (v = N.root ∨ N.IsTreeNode v) ∧ ∀ c : V, N.digraph.Adj v c → ¬ N.IsReticNode c := by
  rw [isFreeNode_def]

/-- An edge `(u, v)` is a *free edge* if `u` is a free node. -/
def IsFreeEdge (N : BinaryPhylogeneticNetwork V L) (u v : V) : Prop :=
  N.digraph.Adj u v ∧ N.IsFreeNode u

lemma isFreeEdge_def (N : BinaryPhylogeneticNetwork V L) (u v : V) :
    N.IsFreeEdge u v = (N.digraph.Adj u v ∧ N.IsFreeNode u) := by rfl

@[simp, grind =]
theorem isFreeEdge_iff {N : BinaryPhylogeneticNetwork V L} {u v : V} :
    N.IsFreeEdge u v ↔ N.digraph.Adj u v ∧ N.IsFreeNode u := by rw [isFreeEdge_def]

theorem isTreeEdge_of_isFreeEdge {N : BinaryPhylogeneticNetwork V L} {u v : V}
    (h : N.IsFreeEdge u v) : N.IsTreeEdge u v := by
  rw [isFreeEdge_iff] at h
  exact isTreeEdge_iff.mpr ⟨h.1, (isFreeNode_iff.mp h.2).2 v h.1⟩

/-- The unique child of the root is never a reticulation node. -/
theorem not_isReticNode_of_adj_root {N : BinaryPhylogeneticNetwork V L} {w : V}
    (hrw : N.digraph.Adj N.root w) : ¬ N.IsReticNode w := by
  intro hr
  classical
  have hind : N.digraph.inDegree w = 2 := (isReticNode_iff.mp hr).1
  have hex : ∃ u, u ≠ N.root ∧ N.digraph.Adj u w := by
    by_contra hno
    push Not at hno
    have hsub : Finset.univ.filter (fun u ↦ N.digraph.Adj u w) = {N.root} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hu ↦ by_contra fun hne ↦ hno u hne hu, fun heq ↦ heq ▸ hrw⟩
    rw [Digraph.inDegree_eq_card_filter, hsub, Finset.card_singleton] at hind
    omega
  obtain ⟨u, hune, huw⟩ := hex
  have hru := N.reflTransGen_root u
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hru with rfl | hru'
  · exact hune rfl
  · obtain ⟨y, hry, hyu⟩ := Relation.TransGen.head'_iff.mp hru'
    have hyw : y = w := by
      classical
      have hout : N.digraph.outDegree N.root = 1 := N.root_outDegree
      rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one] at hout
      obtain ⟨z, hz⟩ := hout
      have hz₁ : y ∈ Finset.univ.filter (fun x ↦ N.digraph.Adj N.root x) := by simpa using hry
      have hz₂ : w ∈ Finset.univ.filter (fun x ↦ N.digraph.Adj N.root x) := by simpa using hrw
      rw [hz, Finset.mem_singleton] at hz₁ hz₂
      exact hz₁.trans hz₂.symm
    rw [hyw] at hyu
    exact N.acyclic w (Relation.TransGen.tail' hyu huw)

/-- The root of any binary phylogenetic network is always a free node. -/
theorem isFreeNode_root (N : BinaryPhylogeneticNetwork V L) : N.IsFreeNode N.root :=
  isFreeNode_iff.mpr ⟨.inl rfl, fun _ hrc ↦ N.not_isReticNode_of_adj_root hrc⟩

/-- Number of reticulation nodes in `N`. -/
noncomputable def reticCount (N : BinaryPhylogeneticNetwork V L) : ℕ :=
  (@Finset.filter V N.IsReticNode (Classical.decPred _) Finset.univ).card

lemma reticCount_def (N : BinaryPhylogeneticNetwork V L) :
    N.reticCount = (@Finset.filter V N.IsReticNode (Classical.decPred _) Finset.univ).card := by
  rfl

/-- Number of tree nodes in `N`. -/
noncomputable def treeNodeCount (N : BinaryPhylogeneticNetwork V L) : ℕ :=
  (@Finset.filter V N.IsTreeNode (Classical.decPred _) Finset.univ).card

lemma treeNodeCount_def (N : BinaryPhylogeneticNetwork V L) :
    N.treeNodeCount = (@Finset.filter V N.IsTreeNode (Classical.decPred _) Finset.univ).card := by
  rfl

/-- Number of free tree nodes in `N`. -/
noncomputable def freeTreeNodeCount (N : BinaryPhylogeneticNetwork V L) : ℕ :=
  (@Finset.filter V (fun v ↦ N.IsTreeNode v ∧ N.IsFreeNode v)
    (Classical.decPred _) Finset.univ).card

lemma freeTreeNodeCount_def (N : BinaryPhylogeneticNetwork V L) :
    N.freeTreeNodeCount =
      (@Finset.filter V (fun v ↦ N.IsTreeNode v ∧ N.IsFreeNode v)
        (Classical.decPred _) Finset.univ).card := by rfl

/-- Number of free nodes in `N` (the root together with free tree nodes). -/
noncomputable def freeNodeCount (N : BinaryPhylogeneticNetwork V L) : ℕ :=
  (@Finset.filter V N.IsFreeNode (Classical.decPred _) Finset.univ).card

lemma freeNodeCount_def (N : BinaryPhylogeneticNetwork V L) :
    N.freeNodeCount = (@Finset.filter V N.IsFreeNode (Classical.decPred _) Finset.univ).card := by
  rfl

/-- Number of tree edges in `N`. -/
noncomputable def treeEdgeCount (N : BinaryPhylogeneticNetwork V L) : ℕ :=
  (@Finset.filter (V × V) (fun p ↦ N.IsTreeEdge p.1 p.2)
    (Classical.decPred _) Finset.univ).card

lemma treeEdgeCount_def (N : BinaryPhylogeneticNetwork V L) :
    N.treeEdgeCount =
      (@Finset.filter (V × V) (fun p ↦ N.IsTreeEdge p.1 p.2)
        (Classical.decPred _) Finset.univ).card := by rfl

theorem card_leaves_eq (N : BinaryPhylogeneticNetwork V L) :
    (@Finset.filter V N.IsLeaf (Classical.decPred _) Finset.univ).card = Fintype.card L := by
  classical
  have h1 : (@Finset.filter V N.IsLeaf (Classical.decPred _) Finset.univ).card =
      Fintype.card {v : V // N.digraph.outDegree v = 0} := by
    rw [Fintype.card_subtype]
    congr 1; ext v; simp [isLeaf_iff]
  exact h1.trans (Fintype.card_congr N.leafEquiv)

theorem card_vertices_eq_one_add (N : BinaryPhylogeneticNetwork V L) :
    Fintype.card V = 1 + Fintype.card L + N.treeNodeCount + N.reticCount := by
  classical
  let sR : Finset V := {N.root}
  let sL := Finset.univ.filter N.IsLeaf
  let sT := Finset.univ.filter N.IsTreeNode
  let sK := Finset.univ.filter N.IsReticNode
  have hdisj1 : Disjoint sR sL := Finset.disjoint_singleton_left.mpr fun h ↦
    N.root_ne_of_isLeaf (Finset.mem_filter.mp h).2 rfl
  have hdisj2 : Disjoint (sR ∪ sL) sT := by
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_singleton_left.mpr fun h ↦
      N.root_ne_of_isTreeNode (Finset.mem_filter.mp h).2 rfl, ?_⟩
    rw [Finset.disjoint_filter]
    intro v _ hl ht
    rw [isLeaf_iff] at hl; rw [isTreeNode_iff] at ht; omega
  have hdisj3 : Disjoint (sR ∪ sL ∪ sT) sK := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    refine ⟨⟨Finset.disjoint_singleton_left.mpr fun h ↦
      N.root_ne_of_isReticNode (Finset.mem_filter.mp h).2 rfl, ?_⟩, ?_⟩
    · rw [Finset.disjoint_filter]; intro v _ hl hk
      rw [isLeaf_iff] at hl; rw [isReticNode_iff] at hk; omega
    · rw [Finset.disjoint_filter]; intro v _ ht hk
      rw [isTreeNode_iff] at ht; rw [isReticNode_iff] at hk; omega
  have hunion : sR ∪ sL ∪ sT ∪ sK = Finset.univ := by
    ext v
    simp only [sR, sL, sT, sK, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases N.eq_or_isLeaf_or_isTreeNode_or_isReticNode v with h | h | h | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h
  have hcard : Fintype.card V = (sR ∪ sL ∪ sT ∪ sK).card := by
    rw [hunion, Finset.card_univ]
  rw [hcard, Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj1, Finset.card_singleton]
  have hsL : sL.card = Fintype.card L := by convert N.card_leaves_eq
  have hsT : sT.card = N.treeNodeCount := by rw [treeNodeCount_def]
  have hsK : sK.card = N.reticCount := by rw [reticCount_def]
  rw [hsL, hsT, hsK]

/-! ### 2. Proposition 2.1: Tree Nodes, Free Nodes, Tree Edges, and `k < n` -/

/-- Proposition 2.1, part 1: the number of tree nodes plus `1` equals `n + k`.
-/
theorem treeNodeCount_add_one (N : BinaryPhylogeneticNetwork V L) :
    N.treeNodeCount + 1 = Fintype.card L + N.reticCount := by
  classical
  have hsum := N.digraph.sum_outDegree_eq_sum_inDegree
  have hout : ∑ v : V, N.digraph.outDegree v = 1 + 2 * N.treeNodeCount + N.reticCount := by
    have hsplit : ∀ v : V, N.digraph.outDegree v =
        (if v = N.root then 1 else 0) +
        (if N.IsTreeNode v then 2 else 0) +
        (if N.IsReticNode v then 1 else 0) := by
      intro v
      rcases N.eq_or_isLeaf_or_isTreeNode_or_isReticNode v with rfl | hl | ht | hk
      · have h1 : ¬ N.IsTreeNode N.root := fun h ↦ N.root_ne_of_isTreeNode h rfl
        have h2 : ¬ N.IsReticNode N.root := fun h ↦ N.root_ne_of_isReticNode h rfl
        simp only [N.root_outDegree, ↓reduceIte, h1, h2]
      · have h0 : v ≠ N.root := N.root_ne_of_isLeaf hl
        have h1 : ¬ N.IsTreeNode v := fun h ↦ by
          rw [isLeaf_iff] at hl; rw [isTreeNode_iff] at h; omega
        have h2 : ¬ N.IsReticNode v := fun h ↦ by
          rw [isLeaf_iff] at hl; rw [isReticNode_iff] at h; omega
        simp only [isLeaf_iff.mp hl, h0, ↓reduceIte, h1, h2]
      · have h0 : v ≠ N.root := N.root_ne_of_isTreeNode ht
        have h2 : ¬ N.IsReticNode v := fun h ↦ by
          rw [isTreeNode_iff] at ht; rw [isReticNode_iff] at h; omega
        simp only [(isTreeNode_iff.mp ht).2, h0, ↓reduceIte, ht, h2]
      · have h0 : v ≠ N.root := N.root_ne_of_isReticNode hk
        have h1 : ¬ N.IsTreeNode v := fun h ↦ by
          rw [isTreeNode_iff] at h; rw [isReticNode_iff] at hk; omega
        simp only [(isReticNode_iff.mp hk).2, h0, ↓reduceIte, h1, hk]
    have hsum_eq := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) ↦ hsplit v
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hsumT : ∑ x : V, (if N.IsTreeNode x then 2 else 0) = 2 * N.treeNodeCount := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, treeNodeCount_def]
    have hsumK : ∑ x : V, (if N.IsReticNode x then 1 else 0) = N.reticCount := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, reticCount_def]
    rw [hsumT, hsumK]
  have hin : ∑ v : V, N.digraph.inDegree v =
      N.treeNodeCount + 2 * N.reticCount + Fintype.card L := by
    have hsplit : ∀ v : V, N.digraph.inDegree v =
        (if N.IsTreeNode v then 1 else 0) +
        (if N.IsReticNode v then 2 else 0) +
        (if N.IsLeaf v then 1 else 0) := by
      intro v
      rcases N.eq_or_isLeaf_or_isTreeNode_or_isReticNode v with rfl | hl | ht | hk
      · have h1 : ¬ N.IsTreeNode N.root := fun h ↦ N.root_ne_of_isTreeNode h rfl
        have h2 : ¬ N.IsReticNode N.root := fun h ↦ N.root_ne_of_isReticNode h rfl
        have h3 : ¬ N.IsLeaf N.root := fun h ↦ N.root_ne_of_isLeaf h rfl
        simp only [N.root_inDegree, h1, h2, h3, ↓reduceIte]
      · have h1 : ¬ N.IsTreeNode v := fun h ↦ by
          rw [isLeaf_iff] at hl; rw [isTreeNode_iff] at h; omega
        have h2 : ¬ N.IsReticNode v := fun h ↦ by
          rw [isLeaf_iff] at hl; rw [isReticNode_iff] at h; omega
        simp only [isLeaf_inDegree_eq hl, hl, h1, h2, ↓reduceIte]
      · have h2 : ¬ N.IsReticNode v := fun h ↦ by
          rw [isTreeNode_iff] at ht; rw [isReticNode_iff] at h; omega
        have h3 : ¬ N.IsLeaf v := fun h ↦ by rw [isLeaf_iff] at h; rw [isTreeNode_iff] at ht; omega
        simp only [(isTreeNode_iff.mp ht).1, ht, h2, h3, ↓reduceIte]
      · have h1 : ¬ N.IsTreeNode v := fun h ↦ by
          rw [isTreeNode_iff] at h; rw [isReticNode_iff] at hk; omega
        have h3 : ¬ N.IsLeaf v := fun h ↦ by rw [isLeaf_iff] at h; rw [isReticNode_iff] at hk; omega
        simp only [(isReticNode_iff.mp hk).1, h1, hk, h3, ↓reduceIte]
    have hsum_eq := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) ↦ hsplit v
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsumT : ∑ x : V, (if N.IsTreeNode x then 1 else 0) = N.treeNodeCount := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, treeNodeCount_def]
    have hsumK : ∑ x : V, (if N.IsReticNode x then 2 else 0) = 2 * N.reticCount := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm, reticCount_def]
    have hsumL : ∑ x : V, (if N.IsLeaf x then 1 else 0) = Fintype.card L := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ← N.card_leaves_eq]
    rw [hsumT, hsumK, hsumL]
  omega

/-- Every binary phylogenetic network has at least one taxon (`1 ≤ Fintype.card L`). -/
theorem card_taxa_pos (N : BinaryPhylogeneticNetwork V L) : 0 < Fintype.card L := by
  have : Nonempty V := ⟨N.root⟩
  obtain ⟨v, hv⟩ := N.acyclic.exists_isSink
  have hleaf : N.IsLeaf v := isSink_iff_isLeaf.mp hv
  exact Fintype.card_pos_iff.mpr ⟨N.leafEquiv ⟨v, isLeaf_iff.mp hleaf⟩⟩

/-- Proposition 2.1, part 1 (subtraction form): `|T(N)| = n + k - 1`. -/
theorem card_treeNodes (N : BinaryPhylogeneticNetwork V L) :
    N.treeNodeCount = Fintype.card L + N.reticCount - 1 := by
  have h := N.treeNodeCount_add_one
  omega

/-- Every parent of a reticulation node in a tree-child network is a tree node. -/
theorem isTreeNode_of_adj_of_isReticNode {N : BinaryPhylogeneticNetwork V L}
    (hTC : N.IsTreeChild) {u r : V} (hur : N.digraph.Adj u r) (hr : N.IsReticNode r) :
    N.IsTreeNode u := by
  rcases N.eq_or_isLeaf_or_isTreeNode_or_isReticNode u with rfl | hl | ht | hk
  · exact (N.not_isReticNode_of_adj_root hur hr).elim
  · have := (Digraph.outDegree_eq_zero_iff (D := N.digraph) (v := u)).mp (isLeaf_iff.mp hl) r
    exact (this hur).elim
  · exact ht
  · have hnl : ¬ N.IsLeaf u := fun h ↦ by
      rw [isLeaf_iff] at h; rw [isReticNode_iff] at hk; omega
    obtain ⟨c, huc, hc⟩ := hTC u hnl
    have hcr : c = r := by
      classical
      have hout : N.digraph.outDegree u = 1 := (isReticNode_iff.mp hk).2
      rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one] at hout
      obtain ⟨z, hz⟩ := hout
      have h1 : c ∈ Finset.univ.filter (fun w ↦ N.digraph.Adj u w) := by simpa using huc
      have h2 : r ∈ Finset.univ.filter (fun w ↦ N.digraph.Adj u w) := by simpa using hur
      rw [hz, Finset.mem_singleton] at h1 h2
      exact h1.trans h2.symm
    exact (hc (hcr ▸ hr)).elim

/-- In a tree-child network, a tree node is non-free iff it has a unique reticulation child. -/
theorem existsUnique_reticChild_of_isTreeNode_not_isFree {N : BinaryPhylogeneticNetwork V L}
    (hTC : N.IsTreeChild) {u : V} (hu : N.IsTreeNode u) (hnf : ¬ N.IsFreeNode u) :
    ∃! r : V, N.digraph.Adj u r ∧ N.IsReticNode r := by
  have hex : ∃ r : V, N.digraph.Adj u r ∧ N.IsReticNode r := by
    by_contra hno
    push Not at hno
    exact hnf (isFreeNode_iff.mpr ⟨.inr hu, hno⟩)
  obtain ⟨r, hur, hr⟩ := hex
  refine ⟨r, ⟨hur, hr⟩, fun r' ⟨hur', hr'⟩ ↦ ?_⟩
  by_contra hne
  have hnl : ¬ N.IsLeaf u := fun h ↦ by
    rw [isLeaf_iff] at h; rw [isTreeNode_iff] at hu; omega
  obtain ⟨c, huc, hc⟩ := hTC u hnl
  classical
  have hout : N.digraph.outDegree u = 2 := (isTreeNode_iff.mp hu).2
  have hsub : ({r, r'} : Finset V) ⊆ Finset.univ.filter (fun w ↦ N.digraph.Adj u w) := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · simpa using hur
    · simpa using hur'
  have hcard2 : ({r, r'} : Finset V).card = 2 := Finset.card_pair (Ne.symm hne)
  rw [Digraph.outDegree_eq_card_filter] at hout
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hc_mem : c ∈ ({r, r'} : Finset V) := by rw [heq]; simpa using huc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
  rcases hc_mem with rfl | rfl
  · exact hc hr
  · exact hc hr'

/-- Proposition 2.1, non-free tree nodes equal `2 * k`. -/
theorem card_nonFreeTreeNodes {N : BinaryPhylogeneticNetwork V L} (hTC : N.IsTreeChild) :
    (@Finset.filter V (fun v ↦ N.IsTreeNode v ∧ ¬ N.IsFreeNode v)
      (Classical.decPred _) Finset.univ).card = 2 * N.reticCount := by
  classical
  let sNF := Finset.univ.filter (fun v : V ↦ N.IsTreeNode v ∧ ¬ N.IsFreeNode v)
  let sRE := Finset.univ.filter (fun p : V × V ↦ N.IsReticEdge p.1 p.2)
  have h1 : sRE.card = sNF.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [isReticEdge_iff] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        N.isTreeNode_of_adj_of_isReticNode hTC hp.2.1 hp.2.2,
        fun hfree ↦ (isFreeNode_iff.mp hfree).2 p.2 hp.2.1 hp.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ hfst
      rw [Finset.mem_filter] at hp₁ hp₂
      rw [isReticEdge_iff] at hp₁ hp₂
      have hT : N.IsTreeNode p₁.1 := N.isTreeNode_of_adj_of_isReticNode hTC hp₁.2.1 hp₁.2.2
      have hnf : ¬ N.IsFreeNode p₁.1 := fun hf ↦ (isFreeNode_iff.mp hf).2 p₁.2 hp₁.2.1 hp₁.2.2
      obtain ⟨r, _, hr_uniq⟩ := N.existsUnique_reticChild_of_isTreeNode_not_isFree hTC hT hnf
      have hr1 := hr_uniq p₁.2 hp₁.2
      have hr2 := hr_uniq p₂.2 ⟨hfst ▸ hp₂.2.1, hp₂.2.2⟩
      exact Prod.ext hfst (hr1.trans hr2.symm)
    · intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨huT, hunf⟩ := hu.2
      obtain ⟨r, hur, _⟩ := N.existsUnique_reticChild_of_isTreeNode_not_isFree hTC huT hunf
      exact ⟨(u, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, isReticEdge_iff.mpr hur⟩, rfl⟩
  have h2 : sRE.card = 2 * N.reticCount := by
    let sR := Finset.univ.filter N.IsReticNode
    have hfib : sRE = sR.biUnion (fun r ↦
        (Finset.univ.filter fun u : V ↦ N.digraph.Adj u r).map
          ⟨fun u ↦ (u, r), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩) := by
      ext ⟨u, r⟩
      simp only [sRE, sR, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, isReticEdge_iff]
      constructor
      · rintro ⟨hur, hr⟩; exact ⟨r, hr, u, hur, rfl⟩
      · rintro ⟨r', hr', u', hu', heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
        exact ⟨hu', hr'⟩
    rw [hfib, Finset.card_biUnion]
    · have hconst : ∀ r ∈ sR,
          ((Finset.univ.filter fun u : V ↦ N.digraph.Adj u r).map
            ⟨fun u ↦ (u, r), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩).card = 2 := by
        intro r hr
        rw [Finset.card_map]
        have hdeg := (isReticNode_iff.mp (Finset.mem_filter.mp hr).2).1
        rw [Digraph.inDegree_eq_card_filter] at hdeg
        convert hdeg
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm, reticCount_def]
    · intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨u, r⟩ hr1 hr2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      rcases hr1 with ⟨_, _, h1'⟩
      rcases hr2 with ⟨_, _, h2'⟩
      have e1 : r₁ = r := congrArg Prod.snd h1'
      have e2 : r₂ = r := congrArg Prod.snd h2'
      exact hne (e1.trans e2.symm)
  have hcongr : (@Finset.filter V (fun v ↦ N.IsTreeNode v ∧ ¬ N.IsFreeNode v)
      (Classical.decPred _) Finset.univ).card = sNF.card := by
    convert rfl
  rw [hcongr, ← h1, h2]

/-- Proposition 2.1, part 4: in a tree-child network, `0 ≤ k < n`. -/
theorem reticCount_lt_taxa {N : BinaryPhylogeneticNetwork V L} (hTC : N.IsTreeChild) :
    N.reticCount < Fintype.card L := by
  classical
  have hle : 2 * N.reticCount ≤ N.treeNodeCount := by
    rw [← N.card_nonFreeTreeNodes hTC, treeNodeCount_def]
    refine Finset.card_le_card fun v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.1
  have htn := N.treeNodeCount_add_one
  omega

/-- Proposition 2.1, part 2: free tree nodes equal `n - k - 1`. -/
theorem card_freeTreeNodes {N : BinaryPhylogeneticNetwork V L} (hTC : N.IsTreeChild) :
    N.freeTreeNodeCount = Fintype.card L - N.reticCount - 1 := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter N.IsTreeNode) (p := N.IsFreeNode)
  have h1 : (Finset.univ.filter N.IsTreeNode).filter N.IsFreeNode =
      Finset.univ.filter (fun v ↦ N.IsTreeNode v ∧ N.IsFreeNode v) := by
    ext v; simp [and_assoc]
  have h2 : (Finset.univ.filter N.IsTreeNode).filter (fun v ↦ ¬ N.IsFreeNode v) =
      Finset.univ.filter (fun v ↦ N.IsTreeNode v ∧ ¬ N.IsFreeNode v) := by
    ext v; simp [and_assoc]
  rw [h1, h2] at hpart
  have hnf := N.card_nonFreeTreeNodes hTC
  have htn := N.treeNodeCount_add_one
  have hlt := N.reticCount_lt_taxa hTC
  have hcard1 : (Finset.univ.filter (fun v ↦ N.IsTreeNode v ∧ N.IsFreeNode v)).card =
      N.freeTreeNodeCount := by rw [freeTreeNodeCount_def]; convert rfl
  have hcard2 : (Finset.univ.filter N.IsTreeNode).card = N.treeNodeCount := by
    rw [treeNodeCount_def]
  have hcard3 : (Finset.univ.filter (fun v ↦ N.IsTreeNode v ∧ ¬ N.IsFreeNode v)).card =
      2 * N.reticCount := by convert hnf
  rw [hcard1, hcard2, hcard3] at hpart
  omega

/-- Free nodes equal `n - k` (`1` root plus `n - k - 1` free tree nodes). -/
theorem card_freeNodes {N : BinaryPhylogeneticNetwork V L} (hTC : N.IsTreeChild) :
    N.freeNodeCount = Fintype.card L - N.reticCount := by
  classical
  have hunion : Finset.univ.filter N.IsFreeNode =
      insert N.root (Finset.univ.filter (fun v ↦ N.IsTreeNode v ∧ N.IsFreeNode v)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, isFreeNode_iff]
    constructor
    · rintro ⟨rfl | ht, hchildren⟩
      · exact .inl rfl
      · exact .inr ⟨ht, .inr ht, hchildren⟩
    · rintro (rfl | ⟨_, hf⟩)
      · exact isFreeNode_iff.mp N.isFreeNode_root
      · exact hf
  have hnot : N.root ∉ Finset.univ.filter (fun v ↦ N.IsTreeNode v ∧ N.IsFreeNode v) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro ht; exact (N.root_ne_of_isTreeNode ht rfl).elim
  rw [freeNodeCount_def]
  have hcongr : (@Finset.filter V N.IsFreeNode (Classical.decPred _) Finset.univ) =
      Finset.univ.filter N.IsFreeNode := by convert rfl
  rw [hcongr, hunion, Finset.card_insert_of_notMem hnot]
  have hft : (Finset.univ.filter (fun v ↦ N.IsTreeNode v ∧ N.IsFreeNode v)).card =
      N.freeTreeNodeCount := by rw [freeTreeNodeCount_def]; convert rfl
  rw [hft, N.card_freeTreeNodes hTC]
  have hlt := N.reticCount_lt_taxa hTC
  omega

/-- Proposition 2.1, part 3: tree edges equal `2 * n + k - 1`. -/
theorem card_treeEdges (N : BinaryPhylogeneticNetwork V L) :
    N.treeEdgeCount = 2 * Fintype.card L + N.reticCount - 1 := by
  classical
  let sTE := Finset.univ.filter (fun p : V × V ↦ N.IsTreeEdge p.1 p.2)
  let sTV := Finset.univ.filter (fun v : V ↦ N.IsLeaf v ∨ N.IsTreeNode v)
  have h1 : sTE.card = sTV.card := by
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isTreeEdge_iff_isLeaf_or_isTreeNode.mp hp.2).2⟩
    · intro p₁ hp₁ p₂ hp₂ hsnd
      rw [Finset.mem_filter] at hp₁ hp₂
      rw [isTreeEdge_iff] at hp₁ hp₂
      have hadj2 : N.digraph.Adj p₂.1 p₁.2 := hsnd ▸ hp₂.2.1
      have hfst := N.eq_of_adj_of_not_isRetic hp₁.2.1 hadj2 hp₁.2.2
      exact Prod.ext hfst hsnd
    · intro v hv
      rw [Finset.mem_filter] at hv
      have hind1 : N.digraph.inDegree v = 1 := by
        rcases hv.2 with hl | ht
        · exact isLeaf_inDegree_eq hl
        · exact (isTreeNode_iff.mp ht).1
      have hpos : 0 < N.digraph.inDegree v := by omega
      obtain ⟨u, huv⟩ := Digraph.inDegree_pos_iff.mp hpos
      refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact isTreeEdge_iff_isLeaf_or_isTreeNode.mpr ⟨huv, hv.2⟩
  have hdisj : Disjoint (Finset.univ.filter N.IsLeaf) (Finset.univ.filter N.IsTreeNode) := by
    rw [Finset.disjoint_filter]; intro v _ hl ht
    rw [isLeaf_iff] at hl; rw [isTreeNode_iff] at ht; omega
  have hunion : sTV = Finset.univ.filter N.IsLeaf ∪ Finset.univ.filter N.IsTreeNode := by
    ext v; simp [sTV]
  rw [treeEdgeCount_def]
  have hcongr : (@Finset.filter (V × V) (fun p ↦ N.IsTreeEdge p.1 p.2)
      (Classical.decPred _) Finset.univ) = sTE := by convert rfl
  rw [hcongr, h1, hunion, Finset.card_union_of_disjoint hdisj]
  have hL : (Finset.univ.filter N.IsLeaf).card = Fintype.card L := by convert N.card_leaves_eq
  have hT : (Finset.univ.filter N.IsTreeNode).card = N.treeNodeCount := by
    rw [treeNodeCount_def]
  rw [hL, hT, N.card_treeNodes]
  have hpos := N.card_taxa_pos
  omega

/-- Total number of vertices of `N` equals `2 * n + 2 * k`. -/
theorem card_vertices_eq (N : BinaryPhylogeneticNetwork V L) :
    Fintype.card V = 2 * Fintype.card L + 2 * N.reticCount := by
  have hv := N.card_vertices_eq_one_add
  have ht := N.treeNodeCount_add_one
  omega

end Basic
end BinaryPhylogeneticNetwork

end Papers.arxiv_2609_04979
