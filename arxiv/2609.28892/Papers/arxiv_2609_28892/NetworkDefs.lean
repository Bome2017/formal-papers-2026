module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexuan Liu, "Trident Tableaux for
   Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux",
   arXiv:2609.28892, https://arxiv.org/abs/2609.28892v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic

import Mathlib.Data.Fintype.EquivFin

/-!
# Binary Phylogenetic Networks, Tree-Child Networks, Tridents, and Subdivisions

This module formalizes the graph-theoretic foundations of Hexuan Liu, *Trident Tableaux for
Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux*
(`arXiv:2609.28892`), on canonical `Digraph` and `Digraph.IsAcyclic` carriers under standard Lean
axioms:

1. **Binary phylogenetic networks and degree handshaking**: `BinaryPhylogeneticNetwork V L`,
   vertex predicates `IsLeaf`, `IsTreeNode`, `IsRetNode`, their partition of `V \ {root}`,
   uniqueness of the root as the sole indegree-`0` vertex, and handshaking formulas
   (`treeNodes.card + 1 = retNodes.card + Fintype.card L` and
   `Fintype.card V = 2 * Fintype.card L + 2 * retNodes.card`).
2. **Isomorphisms and one-reticulation tree-child classes**: `NetworkIso`, equivalence classes
   `OneRetTreeChildClass m` (counted by `tcCount m`), and universality over finite vertex types
   (`exists_iso_fin_oneRetTreeChild`).
3. **Tridents and free tree nodes**: `HasTrident`, `HasTrident.distinct_vertices`,
   `HasTridentClass` (counted by `trCount m`), `IsFreeTreeNode`, `freeTreeNodes`, and the proof
   that a one-reticulation tree-child network with `m` leaves has `m - 2` free tree nodes
   (forcing `2 ≤ m`).
4. **Free-edge choices and the subdivision network**: `FreeEdgeChoice N` (cardinality
   `2 ^ freeTreeNodes.card = 2 ^ (m - 2)` and functoriality under `NetworkIso`), `otherFreeChild`,
   `subdivideDigraph`, acyclicity and `subdivideNetwork`, preservation of `IsTreeChild`,
   reticulation characterization, and exact single-reticulation / single-non-reticulation child
   structure at every tree node of `subdivideNetwork`.

## Main declarations

- `Papers.arxiv_2609_28892.BinaryPhylogeneticNetwork`,
  `Papers.arxiv_2609_28892.BinaryPhylogeneticNetwork.IsLeaf`,
  `Papers.arxiv_2609_28892.BinaryPhylogeneticNetwork.IsTreeNode`,
  `Papers.arxiv_2609_28892.BinaryPhylogeneticNetwork.IsRetNode`,
  `Papers.arxiv_2609_28892.BinaryPhylogeneticNetwork.IsTreeChild`
- `Papers.arxiv_2609_28892.NetworkIso`, `Papers.arxiv_2609_28892.OneRetTreeChild`,
  `Papers.arxiv_2609_28892.OneRetTreeChildClass`, `Papers.arxiv_2609_28892.tcCount`
- `Papers.arxiv_2609_28892.HasTrident`, `Papers.arxiv_2609_28892.HasTrident.distinct_vertices`,
  `Papers.arxiv_2609_28892.HasTridentClass`, `Papers.arxiv_2609_28892.trCount`,
  `Papers.arxiv_2609_28892.IsFreeTreeNode`, `Papers.arxiv_2609_28892.freeTreeNodes`
- `Papers.arxiv_2609_28892.FreeEdgeChoice`, `Papers.arxiv_2609_28892.otherFreeChild`,
  `Papers.arxiv_2609_28892.subdivideDigraph`, `Papers.arxiv_2609_28892.subdivideNetwork`,
  `Papers.arxiv_2609_28892.subdivideNetwork_treeNode_children`

## Source correspondence

- `arxiv.tex` §1: `BinaryPhylogeneticNetwork`, `BinaryPhylogeneticNetwork.IsLeaf`,
  `BinaryPhylogeneticNetwork.IsTreeNode`, `BinaryPhylogeneticNetwork.IsRetNode`,
  `BinaryPhylogeneticNetwork.IsTreeChild`, `NetworkIso`, `OneRetTreeChildClass`, `HasTrident`,
  `HasTrident.distinct_vertices`, `HasTridentClass`.
- `arxiv.tex` §2.1 & §5: `IsFreeTreeNode`, `freeTreeNodes`, `oneRetTreeChild_card_freeTreeNodes`,
  `FreeEdgeChoice`, `otherFreeChild`, `subdivideDigraph`, `subdivideNetwork`,
  `subdivideNetwork_treeNode_children`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2609_28892

section Networks
universe u v

/-- A binary phylogenetic network on vertex type `V` with leaves bijectively labelled by `L`. -/
structure BinaryPhylogeneticNetwork (V : Type u) (L : Type v) [Fintype V] [Fintype L] where
  /-- Underlying directed graph. -/
  digraph : Digraph V
  /-- Directed acyclicity of the network. -/
  acyclic : digraph.IsAcyclic
  /-- Unique root vertex. -/
  root : V
  /-- The root has indegree `0`. -/
  root_inDeg : digraph.inDegree root = 0
  /-- The root has outdegree `1`. -/
  root_outDeg : digraph.outDegree root = 1
  /-- Bijective leaf labelling onto sinks (outdegree-`0` vertices). -/
  leafLabel : L ≃ {v : V // digraph.outDegree v = 0}
  /-- Every leaf has indegree `1`. -/
  leaf_inDeg : ∀ l : L, digraph.inDegree (leafLabel l).1 = 1
  /-- Every non-root, non-leaf vertex is a tree node or a reticulation node. -/
  internal_deg : ∀ v : V, v ≠ root → digraph.outDegree v ≠ 0 →
    (digraph.inDegree v = 1 ∧ digraph.outDegree v = 2) ∨
    (digraph.inDegree v = 2 ∧ digraph.outDegree v = 1)

namespace BinaryPhylogeneticNetwork

section BasicAPI
variable {V : Type u} {L : Type v} [Fintype V] [Fintype L]

private theorem eq_of_fields {N₁ N₂ : BinaryPhylogeneticNetwork V L}
    (hd : N₁.digraph = N₂.digraph) (hr : N₁.root = N₂.root)
    (hl : ∀ l : L, (N₁.leafLabel l).1 = (N₂.leafLabel l).1) : N₁ = N₂ := by
  cases N₁; cases N₂; dsimp only at hd hr hl; subst hd; subst hr
  congr 1; ext l; exact hl l

/-- There are finitely many binary phylogenetic networks on given finite vertex and label types. -/
instance instFinite : Finite (BinaryPhylogeneticNetwork V L) := by
  classical
  let f : BinaryPhylogeneticNetwork V L → Digraph V × V × (L → V) :=
    fun N ↦ (N.digraph, N.root, fun l ↦ (N.leafLabel l).1)
  refine Finite.of_injective f fun N₁ N₂ h ↦ eq_of_fields (congrArg Prod.fst h)
    (congrArg (fun p ↦ p.2.1) h) (fun l ↦ congrFun (congrArg (fun p ↦ p.2.2) h) l)

/-- Predicate identifying leaves (vertices of outdegree `0`). -/
def IsLeaf (N : BinaryPhylogeneticNetwork V L) (v : V) : Prop := N.digraph.outDegree v = 0
/-- Definitional unfolding of `IsLeaf`. -/
lemma isLeaf_def (N : BinaryPhylogeneticNetwork V L) (v : V) :
    N.IsLeaf v = (N.digraph.outDegree v = 0) := by rfl
/-- A vertex is a leaf if and only if its outdegree is `0`. -/
theorem isLeaf_iff (N : BinaryPhylogeneticNetwork V L) {v : V} :
    N.IsLeaf v ↔ N.digraph.outDegree v = 0 := by rfl

/-- The root of a binary phylogenetic network is never a leaf. -/
theorem not_isLeaf_root (N : BinaryPhylogeneticNetwork V L) : ¬ N.IsLeaf N.root := by
  rw [isLeaf_iff, N.root_outDeg]; omega
/-- Every vertex in the image of `leafLabel` is a leaf. -/
theorem isLeaf_leafLabel (N : BinaryPhylogeneticNetwork V L) (l : L) :
    N.IsLeaf (N.leafLabel l).1 := (N.leafLabel l).2
/-- A vertex is a leaf if and only if it is the image of some label in `L`. -/
theorem isLeaf_iff_exists_leafLabel (N : BinaryPhylogeneticNetwork V L) {v : V} :
    N.IsLeaf v ↔ ∃ l : L, (N.leafLabel l).1 = v :=
  ⟨fun hv ↦ ⟨N.leafLabel.symm ⟨v, hv⟩, congrArg Subtype.val (N.leafLabel.apply_symm_apply _)⟩,
    fun ⟨l, hl⟩ ↦ hl ▸ (N.leafLabel l).2⟩
/-- Every leaf has indegree `1`. -/
theorem IsLeaf.inDegree_eq_one {N : BinaryPhylogeneticNetwork V L} {v : V} (hv : N.IsLeaf v) :
    N.digraph.inDegree v = 1 := by
  obtain ⟨l, rfl⟩ := N.isLeaf_iff_exists_leafLabel.mp hv; exact N.leaf_inDeg l
/-- No leaf equals the root. -/
theorem IsLeaf.ne_root {N : BinaryPhylogeneticNetwork V L} {v : V} (hv : N.IsLeaf v) :
    v ≠ N.root := fun h ↦ N.not_isLeaf_root (h ▸ hv)

/-- Predicate identifying tree nodes (indegree `1` and outdegree `2`). -/
def IsTreeNode (N : BinaryPhylogeneticNetwork V L) (v : V) : Prop :=
  N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 2
/-- Definitional unfolding of `IsTreeNode`. -/
lemma isTreeNode_def (N : BinaryPhylogeneticNetwork V L) (v : V) :
    N.IsTreeNode v = (N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 2) := by rfl
/-- A vertex is a tree node if and only if it has indegree `1` and outdegree `2`. -/
theorem isTreeNode_iff (N : BinaryPhylogeneticNetwork V L) {v : V} :
    N.IsTreeNode v ↔ N.digraph.inDegree v = 1 ∧ N.digraph.outDegree v = 2 := by rfl
/-- Every tree node has indegree `1`. -/
theorem IsTreeNode.inDegree_eq {N : BinaryPhylogeneticNetwork V L} {v : V} (hv : N.IsTreeNode v) :
    N.digraph.inDegree v = 1 := hv.1
/-- Every tree node has outdegree `2`. -/
theorem IsTreeNode.outDegree_eq {N : BinaryPhylogeneticNetwork V L} {v : V} (hv : N.IsTreeNode v) :
    N.digraph.outDegree v = 2 := hv.2
/-- No tree node equals the root. -/
theorem IsTreeNode.ne_root {N : BinaryPhylogeneticNetwork V L} {v : V} (hv : N.IsTreeNode v) :
    v ≠ N.root := by rintro rfl; have := hv.1; rw [N.root_inDeg] at this; omega
/-- No tree node is a leaf. -/
theorem IsTreeNode.not_isLeaf {N : BinaryPhylogeneticNetwork V L} {v : V} (hv : N.IsTreeNode v) :
    ¬ N.IsLeaf v := by rw [isLeaf_iff, hv.2]; omega

/-- Predicate identifying reticulation nodes (indegree `2` and outdegree `1`). -/
def IsRetNode (N : BinaryPhylogeneticNetwork V L) (v : V) : Prop :=
  N.digraph.inDegree v = 2 ∧ N.digraph.outDegree v = 1
/-- Definitional unfolding of `IsRetNode`. -/
lemma isRetNode_def (N : BinaryPhylogeneticNetwork V L) (v : V) :
    N.IsRetNode v = (N.digraph.inDegree v = 2 ∧ N.digraph.outDegree v = 1) := by rfl
/-- A vertex is a reticulation node if and only if it has indegree `2` and outdegree `1`. -/
theorem isRetNode_iff (N : BinaryPhylogeneticNetwork V L) {v : V} :
    N.IsRetNode v ↔ N.digraph.inDegree v = 2 ∧ N.digraph.outDegree v = 1 := by rfl
/-- Every reticulation node has indegree `2`. -/
theorem IsRetNode.inDegree_eq {N : BinaryPhylogeneticNetwork V L} {v : V} (hv : N.IsRetNode v) :
    N.digraph.inDegree v = 2 := hv.1
/-- Every reticulation node has outdegree `1`. -/
theorem IsRetNode.outDegree_eq {N : BinaryPhylogeneticNetwork V L} {v : V} (hv : N.IsRetNode v) :
    N.digraph.outDegree v = 1 := hv.2
/-- No reticulation node equals the root. -/
theorem IsRetNode.ne_root {N : BinaryPhylogeneticNetwork V L} {v : V} (hv : N.IsRetNode v) :
    v ≠ N.root := by rintro rfl; have := hv.1; rw [N.root_inDeg] at this; omega
/-- No reticulation node is a leaf. -/
theorem IsRetNode.not_isLeaf {N : BinaryPhylogeneticNetwork V L} {v : V} (hv : N.IsRetNode v) :
    ¬ N.IsLeaf v := by rw [isLeaf_iff, hv.2]; omega
/-- No reticulation node is a tree node. -/
theorem IsRetNode.not_isTreeNode {N : BinaryPhylogeneticNetwork V L} {v : V}
    (hv : N.IsRetNode v) : ¬ N.IsTreeNode v := by intro ht; have := hv.1; have := ht.1; omega

/-- Every vertex is the root, a leaf, a tree node, or a reticulation node. -/
theorem vertex_cases (N : BinaryPhylogeneticNetwork V L) (v : V) :
    v = N.root ∨ N.IsLeaf v ∨ N.IsTreeNode v ∨ N.IsRetNode v := by
  by_cases hr : v = N.root
  · exact .inl hr
  · by_cases hl : N.IsLeaf v
    · exact .inr (.inl hl)
    · rcases N.internal_deg v hr hl with ht | hret
      exacts [.inr (.inr (.inl ht)), .inr (.inr (.inr hret))]

/-- The root is the unique vertex of indegree `0`. -/
theorem inDegree_eq_zero_iff_eq_root (N : BinaryPhylogeneticNetwork V L) {v : V} :
    N.digraph.inDegree v = 0 ↔ v = N.root := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ N.root_inDeg⟩
  rcases N.vertex_cases v with rfl | hl | ht | hret
  · rfl
  · have := hl.inDegree_eq_one; omega
  · have := ht.1; omega
  · have := hret.1; omega

/-- Every binary phylogenetic network has at least one leaf, hence `L` is nonempty. -/
theorem nonempty_leaves (N : BinaryPhylogeneticNetwork V L) : Nonempty L := by
  have : Nonempty V := ⟨N.root⟩
  obtain ⟨v, hv⟩ := N.acyclic.exists_isSink
  exact ⟨N.leafLabel.symm ⟨v, Digraph.isSink_iff_outDegree_eq_zero.mp hv⟩⟩

/-- Every binary phylogenetic network has at least one leaf label. -/
theorem one_le_card_leaves (N : BinaryPhylogeneticNetwork V L) : 1 ≤ Fintype.card L := by
  have := N.nonempty_leaves; exact Fintype.card_pos

/-- The finite set of leaf vertices of `N`. -/
noncomputable def leafNodes (N : BinaryPhylogeneticNetwork V L) : Finset V := by
  classical exact Finset.univ.filter N.IsLeaf
@[simp] theorem mem_leafNodes_iff (N : BinaryPhylogeneticNetwork V L) {v : V} :
    v ∈ N.leafNodes ↔ N.IsLeaf v := by classical simp [leafNodes]

/-- The number of leaf vertices equals `Fintype.card L`. -/
theorem card_leafNodes (N : BinaryPhylogeneticNetwork V L) :
    N.leafNodes.card = Fintype.card L := by
  classical
  rw [← Fintype.card_coe N.leafNodes]
  exact Fintype.card_congr
    ((N.leafLabel.trans (Equiv.subtypeEquivRight fun v ↦ by simp [isLeaf_iff])).symm)

/-- The finite set of tree nodes of `N`. -/
noncomputable def treeNodes (N : BinaryPhylogeneticNetwork V L) : Finset V := by
  classical exact Finset.univ.filter N.IsTreeNode
@[simp] theorem mem_treeNodes_iff (N : BinaryPhylogeneticNetwork V L) {v : V} :
    v ∈ N.treeNodes ↔ N.IsTreeNode v := by classical simp [treeNodes]

/-- The finite set of reticulation nodes of `N`. -/
noncomputable def retNodes (N : BinaryPhylogeneticNetwork V L) : Finset V := by
  classical exact Finset.univ.filter N.IsRetNode
@[simp] theorem mem_retNodes_iff (N : BinaryPhylogeneticNetwork V L) {v : V} :
    v ∈ N.retNodes ↔ N.IsRetNode v := by classical simp [retNodes]

/-- Leaf nodes and tree nodes are disjoint. -/
theorem disjoint_leafNodes_treeNodes (N : BinaryPhylogeneticNetwork V L) :
    Disjoint N.leafNodes N.treeNodes :=
  Finset.disjoint_left.mpr fun _ hl ht ↦
    (N.mem_treeNodes_iff.mp ht).not_isLeaf (N.mem_leafNodes_iff.mp hl)
/-- Leaf nodes and reticulation nodes are disjoint. -/
theorem disjoint_leafNodes_retNodes (N : BinaryPhylogeneticNetwork V L) :
    Disjoint N.leafNodes N.retNodes :=
  Finset.disjoint_left.mpr fun _ hl hret ↦
    (N.mem_retNodes_iff.mp hret).not_isLeaf (N.mem_leafNodes_iff.mp hl)
/-- Tree nodes and reticulation nodes are disjoint. -/
theorem disjoint_treeNodes_retNodes (N : BinaryPhylogeneticNetwork V L) :
    Disjoint N.treeNodes N.retNodes :=
  Finset.disjoint_left.mpr fun _ ht hret ↦
    (N.mem_retNodes_iff.mp hret).not_isTreeNode (N.mem_treeNodes_iff.mp ht)

/-- The root does not belong to `leafNodes`. -/
theorem root_notMem_leafNodes (N : BinaryPhylogeneticNetwork V L) : N.root ∉ N.leafNodes := by
  rw [mem_leafNodes_iff]; exact N.not_isLeaf_root
/-- The root does not belong to `treeNodes`. -/
theorem root_notMem_treeNodes (N : BinaryPhylogeneticNetwork V L) : N.root ∉ N.treeNodes := by
  rw [mem_treeNodes_iff]; exact fun h ↦ h.ne_root rfl
/-- The root does not belong to `retNodes`. -/
theorem root_notMem_retNodes (N : BinaryPhylogeneticNetwork V L) : N.root ∉ N.retNodes := by
  rw [mem_retNodes_iff]; exact fun h ↦ h.ne_root rfl

/-- `leafNodes`, `treeNodes`, and `retNodes` partition `V \ {root}`. -/
theorem sdiff_singleton_root_eq_union [DecidableEq V] (N : BinaryPhylogeneticNetwork V L) :
    Finset.univ \ {N.root} = N.leafNodes ∪ N.treeNodes ∪ N.retNodes := by
  ext v
  simp only [mem_sdiff, mem_univ, mem_singleton, true_and, mem_union, mem_leafNodes_iff,
    mem_treeNodes_iff, mem_retNodes_iff]
  refine ⟨fun hv ↦ ?_, fun h ↦ ?_⟩
  · rcases N.vertex_cases v with rfl | hl | ht | hret
    exacts [(hv rfl).elim, .inl (.inl hl), .inl (.inr ht), .inr hret]
  · rcases h with ((hl | ht) | hret)
    exacts [hl.ne_root, ht.ne_root, hret.ne_root]

/-- Partition of `Finset.univ` into `{root}`, `leafNodes`, `treeNodes`, and `retNodes`. -/
theorem univ_eq_insert_root_union [DecidableEq V] (N : BinaryPhylogeneticNetwork V L) :
    Finset.univ = insert N.root (N.leafNodes ∪ N.treeNodes ∪ N.retNodes) := by
  rw [← N.sdiff_singleton_root_eq_union]
  ext v; by_cases hv : v = N.root <;> simp [hv]

private theorem root_notMem_union [DecidableEq V] (N : BinaryPhylogeneticNetwork V L) :
    N.root ∉ N.leafNodes ∪ N.treeNodes ∪ N.retNodes := by
  simp only [mem_union, not_or]
  exact ⟨⟨N.root_notMem_leafNodes, N.root_notMem_treeNodes⟩, N.root_notMem_retNodes⟩

/-- Vertex count decomposition in terms of leaves, tree nodes, and reticulation nodes. -/
theorem card_univ_eq (N : BinaryPhylogeneticNetwork V L) :
    Fintype.card V = 1 + Fintype.card L + N.treeNodes.card + N.retNodes.card := by
  classical
  have h1 := N.root_notMem_union
  have h2 : Disjoint (N.leafNodes ∪ N.treeNodes) N.retNodes :=
    Finset.disjoint_union_left.mpr ⟨N.disjoint_leafNodes_retNodes, N.disjoint_treeNodes_retNodes⟩
  have hcard : (Finset.univ : Finset V).card =
      N.leafNodes.card + N.treeNodes.card + N.retNodes.card + 1 := by
    rw [N.univ_eq_insert_root_union, card_insert_of_notMem h1, card_union_of_disjoint h2,
      card_union_of_disjoint N.disjoint_leafNodes_treeNodes]
  change (Finset.univ : Finset V).card = _; rw [hcard, N.card_leafNodes]; omega

/-- Sum of outdegrees across all vertices of `N`. -/
theorem sum_outDegree_eq (N : BinaryPhylogeneticNetwork V L) :
    ∑ v : V, N.digraph.outDegree v = 1 + 2 * N.treeNodes.card + N.retNodes.card := by
  classical
  have h1 := N.root_notMem_union
  have h2 : Disjoint (N.leafNodes ∪ N.treeNodes) N.retNodes :=
    Finset.disjoint_union_left.mpr ⟨N.disjoint_leafNodes_retNodes, N.disjoint_treeNodes_retNodes⟩
  conv_lhs => rw [N.univ_eq_insert_root_union]
  rw [Finset.sum_insert h1, Finset.sum_union h2,
    Finset.sum_union N.disjoint_leafNodes_treeNodes, N.root_outDeg,
    Finset.sum_eq_zero (fun v hv ↦ N.mem_leafNodes_iff.mp hv),
    Finset.sum_congr rfl (fun v hv ↦ (N.mem_treeNodes_iff.mp hv).2),
    Finset.sum_congr rfl (fun v hv ↦ (N.mem_retNodes_iff.mp hv).2)]
  simp only [sum_const, smul_eq_mul]; omega

/-- Sum of indegrees across all vertices of `N`. -/
theorem sum_inDegree_eq (N : BinaryPhylogeneticNetwork V L) :
    ∑ v : V, N.digraph.inDegree v = Fintype.card L + N.treeNodes.card + 2 * N.retNodes.card := by
  classical
  have h1 := N.root_notMem_union
  have h2 : Disjoint (N.leafNodes ∪ N.treeNodes) N.retNodes :=
    Finset.disjoint_union_left.mpr ⟨N.disjoint_leafNodes_retNodes, N.disjoint_treeNodes_retNodes⟩
  conv_lhs => rw [N.univ_eq_insert_root_union]
  rw [Finset.sum_insert h1, Finset.sum_union h2,
    Finset.sum_union N.disjoint_leafNodes_treeNodes, N.root_inDeg,
    Finset.sum_congr rfl (fun v hv ↦ (N.mem_leafNodes_iff.mp hv).inDegree_eq_one),
    Finset.sum_congr rfl (fun v hv ↦ (N.mem_treeNodes_iff.mp hv).1),
    Finset.sum_congr rfl (fun v hv ↦ (N.mem_retNodes_iff.mp hv).1)]
  simp only [sum_const, smul_eq_mul, N.card_leafNodes]; omega

/-- Handshaking relation between tree nodes, reticulation nodes, and leaves. -/
theorem treeNodes_card_add_one (N : BinaryPhylogeneticNetwork V L) :
    N.treeNodes.card + 1 = N.retNodes.card + Fintype.card L := by
  have hs := N.digraph.sum_outDegree_eq_sum_inDegree
  rw [N.sum_outDegree_eq, N.sum_inDegree_eq] at hs; omega
/-- Vertex count formula `|V| = 2|L| + 2|R|`. -/
theorem card_vertex_eq (N : BinaryPhylogeneticNetwork V L) :
    Fintype.card V = 2 * Fintype.card L + 2 * N.retNodes.card := by
  have hV := N.card_univ_eq; have ht := N.treeNodes_card_add_one; omega
/-- In a one-reticulation network, the number of tree nodes equals `Fintype.card L`. -/
theorem treeNodes_card_of_ret_one (N : BinaryPhylogeneticNetwork V L)
    (hret : N.retNodes.card = 1) : N.treeNodes.card = Fintype.card L := by
  have := N.treeNodes_card_add_one; omega
/-- In a one-reticulation network, the total number of vertices is `2 * Fintype.card L + 2`. -/
theorem card_vertex_of_ret_one (N : BinaryPhylogeneticNetwork V L)
    (hret : N.retNodes.card = 1) : Fintype.card V = 2 * Fintype.card L + 2 := by
  have := N.card_vertex_eq; omega

/-- A phylogenetic network is tree-child if every non-leaf vertex has a non-reticulation child. -/
def IsTreeChild (N : BinaryPhylogeneticNetwork V L) : Prop :=
  ∀ v : V, ¬ N.IsLeaf v → ∃ w : V, N.digraph.Adj v w ∧ ¬ N.IsRetNode w
/-- Definitional unfolding of `IsTreeChild`. -/
lemma isTreeChild_def (N : BinaryPhylogeneticNetwork V L) :
    N.IsTreeChild = ∀ v : V, ¬ N.IsLeaf v → ∃ w : V, N.digraph.Adj v w ∧ ¬ N.IsRetNode w := by rfl
/-- Characterization of the tree-child property. -/
theorem isTreeChild_iff (N : BinaryPhylogeneticNetwork V L) :
    N.IsTreeChild ↔ ∀ v : V, ¬ N.IsLeaf v → ∃ w : V, N.digraph.Adj v w ∧ ¬ N.IsRetNode w := by rfl

private theorem unique_child_not_ret {N : BinaryPhylogeneticNetwork V L} (hTC : N.IsTreeChild)
    {v w : V} (hv : N.digraph.outDegree v = 1) (hw : N.digraph.Adj v w) : ¬ N.IsRetNode w := by
  classical
  obtain ⟨w', hw', hnot⟩ := hTC v (by rw [isLeaf_iff, hv]; omega)
  have hcard : #{x : V | N.digraph.Adj v x} = 1 := by
    rw [← N.digraph.outDegree_eq_card_filter]; exact hv
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have h1 : w ∈ ({x} : Finset V) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  have h2 : w' ∈ ({x} : Finset V) := hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩
  rw [Finset.mem_singleton] at h1 h2; rwa [h1, ← h2]

/-- In a tree-child network, the unique child of the root is never a reticulation node. -/
theorem IsTreeChild.root_child_not_ret {N : BinaryPhylogeneticNetwork V L} (hTC : N.IsTreeChild)
    {w : V} (hw : N.digraph.Adj N.root w) : ¬ N.IsRetNode w :=
  unique_child_not_ret hTC N.root_outDeg hw
/-- In a tree-child network, the unique child of any reticulation node is not a reticulation
node. -/
theorem IsTreeChild.ret_child_not_ret {N : BinaryPhylogeneticNetwork V L} (hTC : N.IsTreeChild)
    {ρ w : V} (hρ : N.IsRetNode ρ) (hw : N.digraph.Adj ρ w) : ¬ N.IsRetNode w :=
  unique_child_not_ret hTC hρ.2 hw

end BasicAPI
end BinaryPhylogeneticNetwork
end Networks

section Isomorphism
universe u₁ u₂ u₃ v
variable {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃} {L : Type v}
variable [Fintype V₁] [Fintype V₂] [Fintype V₃] [Fintype L]

/-- An isomorphism of binary phylogenetic networks preserving the root and all leaf labels. -/
structure NetworkIso (N₁ : BinaryPhylogeneticNetwork V₁ L)
    (N₂ : BinaryPhylogeneticNetwork V₂ L) where
  /-- Underlying digraph isomorphism. -/
  toIso : N₁.digraph.Iso N₂.digraph
  /-- Root preservation. -/
  map_root : toIso N₁.root = N₂.root
  /-- Leaf-label preservation. -/
  map_leaf : ∀ l : L, toIso (N₁.leafLabel l).1 = (N₂.leafLabel l).1

namespace NetworkIso

/-- Coercion of a `NetworkIso` to its underlying vertex function. -/
instance instCoeFun {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L} :
    CoeFun (NetworkIso N₁ N₂) (fun _ ↦ V₁ → V₂) := ⟨fun e ↦ e.toIso⟩

/-- Two network isomorphisms are equal if they agree pointwise on vertices. -/
@[ext] theorem ext {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    {e₁ e₂ : NetworkIso N₁ N₂} (h : ∀ x : V₁, e₁ x = e₂ x) : e₁ = e₂ := by
  cases e₁; cases e₂; congr 1; exact RelIso.ext h

/-- Identity network isomorphism. -/
def refl (N : BinaryPhylogeneticNetwork V₁ L) : NetworkIso N N where
  toIso := RelIso.refl N.digraph.Adj
  map_root := rfl
  map_leaf _ := rfl
@[simp] theorem refl_apply (N : BinaryPhylogeneticNetwork V₁ L) (x : V₁) : refl N x = x := by rfl

/-- Inverse network isomorphism. -/
def symm {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (e : NetworkIso N₁ N₂) : NetworkIso N₂ N₁ where
  toIso := e.toIso.symm
  map_root := e.toIso.symm_apply_eq.mpr e.map_root.symm
  map_leaf l := e.toIso.symm_apply_eq.mpr (e.map_leaf l).symm
@[simp] theorem symm_apply_apply {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (e : NetworkIso N₁ N₂) (x : V₁) :
    e.symm (e x) = x := e.toIso.symm_apply_apply x
@[simp] theorem apply_symm_apply {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (e : NetworkIso N₁ N₂) (y : V₂) :
    e (e.symm y) = y := e.toIso.apply_symm_apply y

/-- Composition of network isomorphisms. -/
def trans {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    {N₃ : BinaryPhylogeneticNetwork V₃ L} (e₁ : NetworkIso N₁ N₂) (e₂ : NetworkIso N₂ N₃) :
    NetworkIso N₁ N₃ where
  toIso := e₁.toIso.trans e₂.toIso
  map_root := by simp [e₁.map_root, e₂.map_root]
  map_leaf l := by simp [e₁.map_leaf l, e₂.map_leaf l]
@[simp] theorem trans_apply {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} {N₃ : BinaryPhylogeneticNetwork V₃ L}
    (e₁ : NetworkIso N₁ N₂) (e₂ : NetworkIso N₂ N₃) (x : V₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

variable {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}

@[simp] theorem map_adj_iff (e : NetworkIso N₁ N₂) (x y : V₁) :
    N₂.digraph.Adj (e x) (e y) ↔ N₁.digraph.Adj x y := e.toIso.map_rel_iff
/-- Network isomorphisms preserve outdegrees. -/
theorem outDegree_eq (e : NetworkIso N₁ N₂) (v : V₁) :
    N₂.digraph.outDegree (e v) = N₁.digraph.outDegree v := e.toIso.outDegree_eq v
/-- Network isomorphisms preserve indegrees. -/
theorem inDegree_eq (e : NetworkIso N₁ N₂) (v : V₁) :
    N₂.digraph.inDegree (e v) = N₁.digraph.inDegree v := e.toIso.inDegree_eq v
@[simp] theorem isLeaf_iff (e : NetworkIso N₁ N₂) (v : V₁) :
    N₂.IsLeaf (e v) ↔ N₁.IsLeaf v := by simp [BinaryPhylogeneticNetwork.isLeaf_iff, e.outDegree_eq]
@[simp] theorem isTreeNode_iff (e : NetworkIso N₁ N₂) (v : V₁) :
    N₂.IsTreeNode (e v) ↔ N₁.IsTreeNode v := by
  simp [BinaryPhylogeneticNetwork.isTreeNode_iff, e.inDegree_eq, e.outDegree_eq]
@[simp] theorem isRetNode_iff (e : NetworkIso N₁ N₂) (v : V₁) :
    N₂.IsRetNode (e v) ↔ N₁.IsRetNode v := by
  simp [BinaryPhylogeneticNetwork.isRetNode_iff, e.inDegree_eq, e.outDegree_eq]

/-- Network isomorphisms preserve and reflect the tree-child property. -/
theorem isTreeChild_iff (e : NetworkIso N₁ N₂) : N₂.IsTreeChild ↔ N₁.IsTreeChild := by
  constructor
  · intro hTC v hv
    obtain ⟨w', hw', hnot⟩ := hTC (e v) (fun h ↦ hv ((e.isLeaf_iff v).mp h))
    refine ⟨e.symm w', ?_, ?_⟩
    · rw [← e.map_adj_iff, e.apply_symm_apply]; exact hw'
    · rw [← e.isRetNode_iff, e.apply_symm_apply]; exact hnot
  · intro hTC y hy
    have hv : ¬ N₁.IsLeaf (e.symm y) :=
      fun h ↦ hy (e.apply_symm_apply y ▸ (e.isLeaf_iff (e.symm y)).mpr h)
    obtain ⟨w, hw, hnot⟩ := hTC (e.symm y) hv
    refine ⟨e w, ?_, fun h ↦ hnot ((e.isRetNode_iff w).mp h)⟩
    have hw' := (e.map_adj_iff (e.symm y) w).mpr hw; rwa [e.apply_symm_apply] at hw'

private theorem card_filter_eq (e : NetworkIso N₁ N₂) {P₁ : V₁ → Prop} {P₂ : V₂ → Prop}
    [DecidablePred P₁] [DecidablePred P₂] (hP : ∀ x, P₂ (e x) ↔ P₁ x) :
    Fintype.card {y : V₂ // P₂ y} = Fintype.card {x : V₁ // P₁ x} := by
  have hsymm : ∀ y : V₂, P₂ y → P₁ (e.symm y) := fun y hy ↦
    (hP (e.symm y)).mp (by rwa [e.apply_symm_apply])
  exact Fintype.card_congr ⟨fun y ↦ ⟨e.symm y.1, hsymm y.1 y.2⟩,
    fun x ↦ ⟨e x.1, (hP x.1).mpr x.2⟩, fun y ↦ Subtype.ext (e.apply_symm_apply y.1),
    fun x ↦ Subtype.ext (e.symm_apply_apply x.1)⟩

/-- Network isomorphisms preserve the number of reticulation nodes. -/
theorem retNodes_card_eq (e : NetworkIso N₁ N₂) : N₂.retNodes.card = N₁.retNodes.card := by
  classical simpa [BinaryPhylogeneticNetwork.retNodes, Fintype.card_subtype] using
    card_filter_eq e e.isRetNode_iff
/-- Network isomorphisms preserve the number of tree nodes. -/
theorem treeNodes_card_eq (e : NetworkIso N₁ N₂) : N₂.treeNodes.card = N₁.treeNodes.card := by
  classical simpa [BinaryPhylogeneticNetwork.treeNodes, Fintype.card_subtype] using
    card_filter_eq e e.isTreeNode_iff
/-- Isomorphic binary phylogenetic networks have equal vertex counts. -/
theorem card_vertex_eq (e : NetworkIso N₁ N₂) : Fintype.card V₂ = Fintype.card V₁ :=
  Fintype.card_congr e.toIso.toEquiv.symm

end NetworkIso

namespace BinaryPhylogeneticNetwork

/-- Transport a binary phylogenetic network along an equivalence of vertex types. -/
def mapEquiv (N : BinaryPhylogeneticNetwork V₁ L) (e : V₁ ≃ V₂) :
    BinaryPhylogeneticNetwork V₂ L :=
  let D : Digraph V₂ := ⟨fun x y ↦ N.digraph.Adj (e.symm x) (e.symm y)⟩
  let φ : N.digraph.Iso D := { toEquiv := e, map_rel_iff' := by simp [D] }
  have hφ : ∀ x : V₁, φ x = e x := fun _ ↦ rfl
  { digraph := D
    acyclic := φ.isAcyclic_iff.mp N.acyclic
    root := e N.root
    root_inDeg := by rw [← hφ N.root, φ.inDegree_eq N.root, N.root_inDeg]
    root_outDeg := by rw [← hφ N.root, φ.outDegree_eq N.root, N.root_outDeg]
    leafLabel :=
      N.leafLabel.trans
        { toFun := fun v ↦ ⟨e v.1, by rw [← hφ v.1, φ.outDegree_eq v.1]; exact v.2⟩
          invFun := fun y ↦ ⟨e.symm y.1, by
            have := φ.outDegree_eq (e.symm y.1)
            rw [hφ, e.apply_symm_apply] at this; rw [← this]; exact y.2⟩
          left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    leaf_inDeg := fun l ↦ by
      dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
      rw [← hφ (N.leafLabel l).1, φ.inDegree_eq (N.leafLabel l).1, N.leaf_inDeg l]
    internal_deg := fun y hy_root hy_out ↦ by
      have hx_root : e.symm y ≠ N.root := fun h ↦ hy_root (e.symm_apply_eq.mp h)
      have hin : D.inDegree y = N.digraph.inDegree (e.symm y) := by
        have := φ.inDegree_eq (e.symm y); rwa [hφ, e.apply_symm_apply] at this
      have hout : D.outDegree y = N.digraph.outDegree (e.symm y) := by
        have := φ.outDegree_eq (e.symm y); rwa [hφ, e.apply_symm_apply] at this
      rw [hin, hout]
      exact N.internal_deg (e.symm y) hx_root (by rwa [← hout]) }

@[simp] theorem mapEquiv_digraph_adj (N : BinaryPhylogeneticNetwork V₁ L) (e : V₁ ≃ V₂)
    (x y : V₂) : (N.mapEquiv e).digraph.Adj x y ↔ N.digraph.Adj (e.symm x) (e.symm y) := by rfl
@[simp] theorem mapEquiv_root (N : BinaryPhylogeneticNetwork V₁ L) (e : V₁ ≃ V₂) :
    (N.mapEquiv e).root = e N.root := by rfl
@[simp] theorem mapEquiv_leafLabel_val (N : BinaryPhylogeneticNetwork V₁ L) (e : V₁ ≃ V₂)
    (l : L) : ((N.mapEquiv e).leafLabel l).1 = e (N.leafLabel l).1 := by rfl

/-- Canonical `NetworkIso` between `N` and `N.mapEquiv e`. -/
def isoMapEquiv (N : BinaryPhylogeneticNetwork V₁ L) (e : V₁ ≃ V₂) :
    NetworkIso N (N.mapEquiv e) where
  toIso := { toEquiv := e, map_rel_iff' := by simp }
  map_root := rfl
  map_leaf _ := rfl

end BinaryPhylogeneticNetwork

/-- Tree-child networks with `m` leaves labelled by `Fin m` and `1` reticulation node. -/
abbrev OneRetTreeChild (V : Type u₁) [Fintype V] (m : ℕ) :=
  { N : BinaryPhylogeneticNetwork V (Fin m) // N.IsTreeChild ∧ N.retNodes.card = 1 }

/-- Network isomorphism equivalence relation on `OneRetTreeChild V m`. -/
def networkSetoid (V : Type u₁) [Fintype V] (m : ℕ) : Setoid (OneRetTreeChild V m) where
  r N₁ N₂ := Nonempty (NetworkIso N₁.1 N₂.1)
  iseqv := ⟨fun N ↦ ⟨NetworkIso.refl N.1⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩
@[simp] theorem networkSetoid_r_iff {V : Type u₁} [Fintype V] {m : ℕ}
    (N₁ N₂ : OneRetTreeChild V m) :
    (networkSetoid V m).r N₁ N₂ ↔ Nonempty (NetworkIso N₁.1 N₂.1) := by rfl

/-- Isomorphism classes of one-reticulation tree-child networks with `m` labelled leaves. -/
def OneRetTreeChildClass (m : ℕ) : Type :=
  Quotient (networkSetoid (Fin (2 * m + 2)) m)
/-- Definitional unfolding of `OneRetTreeChildClass`. -/
lemma oneRetTreeChildClass_def (m : ℕ) :
    OneRetTreeChildClass m = Quotient (networkSetoid (Fin (2 * m + 2)) m) := by rfl

namespace OneRetTreeChildClass

/-- Quotient projection onto `OneRetTreeChildClass m`. -/
def mk {m : ℕ} (N : OneRetTreeChild (Fin (2 * m + 2)) m) : OneRetTreeChildClass m :=
  Quotient.mk (networkSetoid (Fin (2 * m + 2)) m) N
/-- Every isomorphism class in `OneRetTreeChildClass m` is represented by a network on
`Fin (2 * m + 2)`. -/
theorem mk_surjective (m : ℕ) : Surjective (mk (m := m)) := Quotient.mk_surjective
/-- Existence of a representative on `Fin (2 * m + 2)` for any class in `OneRetTreeChildClass m`. -/
theorem exists_rep {m : ℕ} (C : OneRetTreeChildClass m) :
    ∃ N : OneRetTreeChild (Fin (2 * m + 2)) m, mk N = C := Quotient.exists_rep C
/-- Isomorphic one-reticulation tree-child networks define equal classes. -/
theorem sound {m : ℕ} {N₁ N₂ : OneRetTreeChild (Fin (2 * m + 2)) m}
    (h : Nonempty (NetworkIso N₁.1 N₂.1)) : mk N₁ = mk N₂ := Quotient.sound h
@[simp] theorem eq_iff {m : ℕ} {N₁ N₂ : OneRetTreeChild (Fin (2 * m + 2)) m} :
    mk N₁ = mk N₂ ↔ Nonempty (NetworkIso N₁.1 N₂.1) := Quotient.eq
/-- Quotient induction principle for `OneRetTreeChildClass m`. -/
theorem ind {m : ℕ} {P : OneRetTreeChildClass m → Prop}
    (h : ∀ N, P (mk N)) (C : OneRetTreeChildClass m) : P C := Quotient.ind h C
/-- Lift an isomorphism-invariant function to `OneRetTreeChildClass m`. -/
def lift {α : Sort*} {m : ℕ} (f : OneRetTreeChild (Fin (2 * m + 2)) m → α)
    (hf : ∀ N₁ N₂, Nonempty (NetworkIso N₁.1 N₂.1) → f N₁ = f N₂) :
    OneRetTreeChildClass m → α := Quotient.lift f hf
@[simp] theorem lift_mk {α : Sort*} {m : ℕ}
    (f : OneRetTreeChild (Fin (2 * m + 2)) m → α)
    (hf : ∀ N₁ N₂, Nonempty (NetworkIso N₁.1 N₂.1) → f N₁ = f N₂)
    (N : OneRetTreeChild (Fin (2 * m + 2)) m) : lift f hf (mk N) = f N := by rfl

/-- Finite-type structure on isomorphism classes of one-reticulation tree-child networks. -/
noncomputable instance instFintype (m : ℕ) : Fintype (OneRetTreeChildClass m) := by
  have : Finite (OneRetTreeChildClass m) := by
    rw [oneRetTreeChildClass_def]; exact Quotient.finite (networkSetoid (Fin (2 * m + 2)) m)
  exact Fintype.ofFinite _

end OneRetTreeChildClass

/-- The number `TC_{m,1}` of one-reticulation tree-child network classes on `m` leaves. -/
noncomputable def tcCount (m : ℕ) : ℕ := Fintype.card (OneRetTreeChildClass m)
/-- Definitional unfolding of `tcCount`. -/
lemma tcCount_def (m : ℕ) : tcCount m = Fintype.card (OneRetTreeChildClass m) := by rfl

/-- Every one-reticulation tree-child network over an arbitrary finite vertex type is isomorphic to
a canonical representative on `Fin (2 * m + 2)`. -/
theorem exists_iso_fin_oneRetTreeChild {V : Type u₁} [Fintype V] {m : ℕ}
    (N : OneRetTreeChild V m) :
    ∃ N' : OneRetTreeChild (Fin (2 * m + 2)) m, Nonempty (NetworkIso N.1 N'.1) := by
  have hcard : Fintype.card V = 2 * m + 2 := by simpa using N.1.card_vertex_of_ret_one N.2.2
  let e : V ≃ Fin (2 * m + 2) := Fintype.equivFinOfCardEq hcard
  let φ : NetworkIso N.1 (N.1.mapEquiv e) := N.1.isoMapEquiv e
  exact ⟨⟨N.1.mapEquiv e, φ.isTreeChild_iff.mpr N.2.1, φ.retNodes_card_eq.trans N.2.2⟩, ⟨φ⟩⟩

end Isomorphism

section TridentsAndFreeNodes
universe u v w
variable {V : Type u} {L : Type v} [Fintype V] [Fintype L]

/-- Every leaf has a unique parent: any two vertices with an outgoing edge to `ℓ` are equal. -/
theorem BinaryPhylogeneticNetwork.IsLeaf.eq_of_adj {N : BinaryPhylogeneticNetwork V L}
    {ℓ u w : V} (hℓ : N.IsLeaf ℓ) (hu : N.digraph.Adj u ℓ) (hw : N.digraph.Adj w ℓ) :
    u = w := by
  classical
  have hcard : #{x : V | N.digraph.Adj x ℓ} = 1 := by
    rw [← N.digraph.inDegree_eq_card_filter]; exact hℓ.inDegree_eq_one
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have h1 : u ∈ ({x} : Finset V) := hx ▸ mem_filter.mpr ⟨mem_univ _, hu⟩
  have h2 : w ∈ ({x} : Finset V) := hx ▸ mem_filter.mpr ⟨mem_univ _, hw⟩
  rw [mem_singleton] at h1 h2; exact h1.trans h2.symm

/-- A trident configuration in a binary phylogenetic network: a reticulation node `ρ` whose child
`ℓ₀` is a leaf and whose two parents `p₁ ≠ p₂` each have a leaf (`ℓ₁`, `ℓ₂`) as their other
child. -/
def HasTrident (N : BinaryPhylogeneticNetwork V L) : Prop :=
  ∃ ρ p₁ p₂ ℓ₀ ℓ₁ ℓ₂ : V,
    N.IsRetNode ρ ∧ N.IsLeaf ℓ₀ ∧ N.IsLeaf ℓ₁ ∧ N.IsLeaf ℓ₂ ∧
    N.digraph.Adj ρ ℓ₀ ∧ N.digraph.Adj p₁ ρ ∧ N.digraph.Adj p₂ ρ ∧
    p₁ ≠ p₂ ∧ N.digraph.Adj p₁ ℓ₁ ∧ N.digraph.Adj p₂ ℓ₂
/-- Definitional unfolding of `HasTrident`. -/
lemma hasTrident_def (N : BinaryPhylogeneticNetwork V L) :
    HasTrident N =
      ∃ ρ p₁ p₂ ℓ₀ ℓ₁ ℓ₂ : V,
        N.IsRetNode ρ ∧ N.IsLeaf ℓ₀ ∧ N.IsLeaf ℓ₁ ∧ N.IsLeaf ℓ₂ ∧
        N.digraph.Adj ρ ℓ₀ ∧ N.digraph.Adj p₁ ρ ∧ N.digraph.Adj p₂ ρ ∧
        p₁ ≠ p₂ ∧ N.digraph.Adj p₁ ℓ₁ ∧ N.digraph.Adj p₂ ℓ₂ := by rfl
/-- Characterization of `HasTrident` by existence of the reticulation node, its two distinct
parents, and the three incident leaves. -/
theorem hasTrident_iff (N : BinaryPhylogeneticNetwork V L) :
    HasTrident N ↔
      ∃ ρ p₁ p₂ ℓ₀ ℓ₁ ℓ₂ : V,
        N.IsRetNode ρ ∧ N.IsLeaf ℓ₀ ∧ N.IsLeaf ℓ₁ ∧ N.IsLeaf ℓ₂ ∧
        N.digraph.Adj ρ ℓ₀ ∧ N.digraph.Adj p₁ ρ ∧ N.digraph.Adj p₂ ρ ∧
        p₁ ≠ p₂ ∧ N.digraph.Adj p₁ ℓ₁ ∧ N.digraph.Adj p₂ ℓ₂ := by rfl

/-- In any trident configuration `(ρ, p₁, p₂, ℓ₀, ℓ₁, ℓ₂)`, the leaf children `ℓ₁` and `ℓ₂` are
distinct from `ρ` (since leaves have outdegree `0` while `ρ` has outdegree `1`), and the three
leaves `ℓ₀, ℓ₁, ℓ₂` are pairwise distinct (since leaves have indegree `1` and their respective
parents `ρ, p₁, p₂` are pairwise distinct). -/
theorem HasTrident.distinct_vertices {N : BinaryPhylogeneticNetwork V L}
    {ρ p₁ p₂ ℓ₀ ℓ₁ ℓ₂ : V}
    (hρ : N.IsRetNode ρ) (h0 : N.IsLeaf ℓ₀) (h1 : N.IsLeaf ℓ₁) (h2 : N.IsLeaf ℓ₂)
    (a0 : N.digraph.Adj ρ ℓ₀) (a1 : N.digraph.Adj p₁ ρ) (a2 : N.digraph.Adj p₂ ρ)
    (hne : p₁ ≠ p₂) (b1 : N.digraph.Adj p₁ ℓ₁) (b2 : N.digraph.Adj p₂ ℓ₂) :
    ℓ₁ ≠ ρ ∧ ℓ₂ ≠ ρ ∧ ℓ₀ ≠ ℓ₁ ∧ ℓ₀ ≠ ℓ₂ ∧ ℓ₁ ≠ ℓ₂ :=
  have hp1ρ : p₁ ≠ ρ := N.acyclic.isLoopless.ne_of_adj a1
  have hp2ρ : p₂ ≠ ρ := N.acyclic.isLoopless.ne_of_adj a2
  ⟨fun h ↦ hρ.not_isLeaf (h ▸ h1), fun h ↦ hρ.not_isLeaf (h ▸ h2),
    fun h ↦ hp1ρ (h0.eq_of_adj (h ▸ b1) a0), fun h ↦ hp2ρ (h0.eq_of_adj (h ▸ b2) a0),
    fun h ↦ hne (h1.eq_of_adj b1 (h ▸ b2))⟩

private theorem NetworkIso.hasTrident_map {V₂ : Type w} [Fintype V₂]
    {N₁ : BinaryPhylogeneticNetwork V L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (e : NetworkIso N₁ N₂) : HasTrident N₁ → HasTrident N₂ := by
  rintro ⟨ρ, p₁, p₂, ℓ₀, ℓ₁, ℓ₂, hρ, h0, h1, h2, a0, a1, a2, hne, b1, b2⟩
  exact ⟨e ρ, e p₁, e p₂, e ℓ₀, e ℓ₁, e ℓ₂, (e.isRetNode_iff ρ).mpr hρ,
    (e.isLeaf_iff ℓ₀).mpr h0, (e.isLeaf_iff ℓ₁).mpr h1, (e.isLeaf_iff ℓ₂).mpr h2,
    (e.map_adj_iff ρ ℓ₀).mpr a0, (e.map_adj_iff p₁ ρ).mpr a1, (e.map_adj_iff p₂ ρ).mpr a2,
    fun h ↦ hne (e.toIso.injective h), (e.map_adj_iff p₁ ℓ₁).mpr b1,
    (e.map_adj_iff p₂ ℓ₂).mpr b2⟩

/-- `HasTrident` is invariant under network isomorphism. -/
theorem NetworkIso.hasTrident_iff {V₂ : Type w} [Fintype V₂]
    {N₁ : BinaryPhylogeneticNetwork V L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (e : NetworkIso N₁ N₂) : HasTrident N₂ ↔ HasTrident N₁ :=
  ⟨e.symm.hasTrident_map, e.hasTrident_map⟩

/-- Lifting `HasTrident` to isomorphism classes `OneRetTreeChildClass m`. -/
def HasTridentClass {m : ℕ} : OneRetTreeChildClass m → Prop :=
  OneRetTreeChildClass.lift (fun N ↦ HasTrident N.1) fun _ _ ⟨e⟩ ↦ propext e.hasTrident_iff.symm
@[simp] theorem hasTridentClass_mk {m : ℕ} (N : OneRetTreeChild (Fin (2 * m + 2)) m) :
    HasTridentClass (OneRetTreeChildClass.mk N) ↔ HasTrident N.1 := by rfl
/-- Classical decidability of `HasTridentClass`. -/
noncomputable instance instDecidablePredHasTridentClass {m : ℕ} :
    DecidablePred (HasTridentClass (m := m)) := Classical.decPred _

/-- The number `TR_{m,1}` of trident-containing one-reticulation tree-child network classes. -/
noncomputable def trCount (m : ℕ) : ℕ :=
  Fintype.card { C : OneRetTreeChildClass m // HasTridentClass C }
/-- Definitional unfolding of `trCount`. -/
lemma trCount_def (m : ℕ) :
    trCount m = Fintype.card { C : OneRetTreeChildClass m // HasTridentClass C } := by rfl

/-- A tree node is free if neither of its children is a reticulation node. -/
def IsFreeTreeNode (N : BinaryPhylogeneticNetwork V L) (u : V) : Prop :=
  N.IsTreeNode u ∧ ∀ w : V, N.digraph.Adj u w → ¬ N.IsRetNode w
/-- Definitional unfolding of `IsFreeTreeNode`. -/
lemma isFreeTreeNode_def (N : BinaryPhylogeneticNetwork V L) (u : V) :
    IsFreeTreeNode N u = (N.IsTreeNode u ∧ ∀ w : V, N.digraph.Adj u w → ¬ N.IsRetNode w) := by rfl
/-- Characterization of `IsFreeTreeNode`. -/
theorem isFreeTreeNode_iff (N : BinaryPhylogeneticNetwork V L) {u : V} :
    IsFreeTreeNode N u ↔ N.IsTreeNode u ∧ ∀ w : V, N.digraph.Adj u w → ¬ N.IsRetNode w := by rfl
/-- Classical decidability of `IsFreeTreeNode N`. -/
noncomputable instance instDecidablePredIsFreeTreeNode (N : BinaryPhylogeneticNetwork V L) :
    DecidablePred (IsFreeTreeNode N) := Classical.decPred _
/-- Every free tree node is a tree node. -/
theorem IsFreeTreeNode.isTreeNode {N : BinaryPhylogeneticNetwork V L} {u : V}
    (hu : IsFreeTreeNode N u) : N.IsTreeNode u := hu.1
/-- No child of a free tree node is a reticulation node. -/
theorem IsFreeTreeNode.not_isRetNode_of_adj {N : BinaryPhylogeneticNetwork V L} {u w : V}
    (hu : IsFreeTreeNode N u) (h : N.digraph.Adj u w) : ¬ N.IsRetNode w := hu.2 w h

/-- The finite set of free tree nodes of `N`. -/
noncomputable def freeTreeNodes (N : BinaryPhylogeneticNetwork V L) : Finset V :=
  Finset.univ.filter (IsFreeTreeNode N)
@[simp] theorem mem_freeTreeNodes_iff (N : BinaryPhylogeneticNetwork V L) {u : V} :
    u ∈ freeTreeNodes N ↔ IsFreeTreeNode N u := by simp [freeTreeNodes]
/-- Every free tree node belongs to `N.treeNodes`. -/
theorem freeTreeNodes_subset_treeNodes (N : BinaryPhylogeneticNetwork V L) :
    freeTreeNodes N ⊆ N.treeNodes := fun _ hu ↦
  N.mem_treeNodes_iff.mpr ((mem_freeTreeNodes_iff N).mp hu).isTreeNode

/-- In a one-reticulation network, there is a unique reticulation node. -/
theorem existsUnique_isRetNode (N : BinaryPhylogeneticNetwork V L)
    (hret : N.retNodes.card = 1) : ∃! ρ : V, N.IsRetNode ρ := by
  obtain ⟨ρ, hρ⟩ := Finset.card_eq_one.mp hret
  refine ⟨ρ, ?_, fun r hr ↦ ?_⟩
  · dsimp only; rw [← N.mem_retNodes_iff, hρ, Finset.mem_singleton]
  · dsimp only at hr; rwa [← N.mem_retNodes_iff, hρ, Finset.mem_singleton] at hr

/-- Every parent of a reticulation node in a tree-child network is a tree node. -/
theorem ret_parent_isTreeNode (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild)
    {ρ p : V} (hρ : N.IsRetNode ρ) (hp : N.digraph.Adj p ρ) : N.IsTreeNode p := by
  rcases N.vertex_cases p with rfl | hl | ht | hpret
  · exact (hTC.root_child_not_ret hp hρ).elim
  · exact absurd hp (Digraph.outDegree_eq_zero_iff.mp hl ρ)
  · exact ht
  · exact (hTC.ret_child_not_ret hpret hp hρ).elim

/-- Characterization of the unique reticulation node and its two distinct tree-node parents in a
one-reticulation tree-child network. -/
theorem exists_unique_ret_parents (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild)
    (hret : N.retNodes.card = 1) :
    ∃ ρ p₁ p₂ : V,
      N.IsRetNode ρ ∧ (∀ r : V, N.IsRetNode r → r = ρ) ∧
      p₁ ≠ p₂ ∧ (∀ x : V, N.digraph.Adj x ρ ↔ x = p₁ ∨ x = p₂) ∧
      N.IsTreeNode p₁ ∧ N.IsTreeNode p₂ := by
  classical
  obtain ⟨ρ, hρ, hρ_uniq⟩ := existsUnique_isRetNode N hret
  have hdeg : #{x : V | N.digraph.Adj x ρ} = 2 := by
    rw [← N.digraph.inDegree_eq_card_filter]; exact hρ.1
  obtain ⟨p₁, p₂, hne, hset⟩ := Finset.card_eq_two.mp hdeg
  have hadj_iff : ∀ x : V, N.digraph.Adj x ρ ↔ x = p₁ ∨ x = p₂ := fun x ↦ by
    simpa using (hset ▸ Iff.rfl :
      x ∈ Finset.univ.filter (fun y ↦ N.digraph.Adj y ρ) ↔ x ∈ ({p₁, p₂} : Finset V))
  exact ⟨ρ, p₁, p₂, hρ, hρ_uniq, hne, hadj_iff,
    ret_parent_isTreeNode N hTC hρ ((hadj_iff p₁).mpr (.inl rfl)),
    ret_parent_isTreeNode N hTC hρ ((hadj_iff p₂).mpr (.inr rfl))⟩

/-- In a one-reticulation tree-child network, `freeTreeNodes N = N.treeNodes \ {p₁, p₂}`. -/
theorem freeTreeNodes_eq_sdiff [DecidableEq V] (N : BinaryPhylogeneticNetwork V L)
    {ρ p₁ p₂ : V} (hρ : N.IsRetNode ρ) (hρ_uniq : ∀ r : V, N.IsRetNode r → r = ρ)
    (hparents : ∀ x : V, N.digraph.Adj x ρ ↔ x = p₁ ∨ x = p₂) :
    freeTreeNodes N = N.treeNodes \ {p₁, p₂} := by
  ext u
  simp only [mem_freeTreeNodes_iff, mem_sdiff, BinaryPhylogeneticNetwork.mem_treeNodes_iff,
    mem_insert, mem_singleton, isFreeTreeNode_iff, not_or]
  refine ⟨fun ⟨ht, hno⟩ ↦ ⟨ht, fun h ↦ hno ρ ((hparents u).mpr (.inl h)) hρ,
    fun h ↦ hno ρ ((hparents u).mpr (.inr h)) hρ⟩, fun ⟨ht, hn1, hn2⟩ ↦ ⟨ht, fun w huw hw ↦ ?_⟩⟩
  obtain rfl : w = ρ := hρ_uniq w hw
  exact ((hparents u).mp huw).elim hn1 hn2

/-- Number of free tree nodes in a one-reticulation tree-child network. -/
theorem card_freeTreeNodes_eq (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild)
    (hret : N.retNodes.card = 1) : (freeTreeNodes N).card = N.treeNodes.card - 2 := by
  classical
  obtain ⟨ρ, p₁, p₂, hρ, hρ_uniq, hne, hparents, hp₁, hp₂⟩ :=
    exists_unique_ret_parents N hTC hret
  have hsub : ({p₁, p₂} : Finset V) ⊆ N.treeNodes := fun x hx ↦ by
    rcases mem_insert.mp hx with rfl | hx
    · exact N.mem_treeNodes_iff.mpr hp₁
    · exact N.mem_treeNodes_iff.mpr (mem_singleton.mp hx ▸ hp₂)
  rw [freeTreeNodes_eq_sdiff N hρ hρ_uniq hparents, Finset.card_sdiff_of_subset hsub,
    Finset.card_pair hne]

/-- Network isomorphisms preserve and reflect free tree nodes. -/
theorem NetworkIso.isFreeTreeNode_iff {V₂ : Type w} [Fintype V₂]
    {N₁ : BinaryPhylogeneticNetwork V L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (e : NetworkIso N₁ N₂) (u : V) : IsFreeTreeNode N₂ (e u) ↔ IsFreeTreeNode N₁ u := by
  simp only [Papers.arxiv_2609_28892.isFreeTreeNode_iff, e.isTreeNode_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w huw hw ↦ ?_, fun h y hy hyret ↦ ?_⟩
  · exact h (e w) ((e.map_adj_iff u w).mpr huw) ((e.isRetNode_iff w).mpr hw)
  · have hy' : N₁.digraph.Adj u (e.symm y) := by
      rw [← e.map_adj_iff, e.apply_symm_apply]; exact hy
    exact h (e.symm y) hy' (by rwa [← e.isRetNode_iff, e.apply_symm_apply])

/-- Network isomorphisms preserve the number of free tree nodes. -/
theorem NetworkIso.freeTreeNodes_card_eq {V₂ : Type w} [Fintype V₂]
    {N₁ : BinaryPhylogeneticNetwork V L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (e : NetworkIso N₁ N₂) : (freeTreeNodes N₂).card = (freeTreeNodes N₁).card := by
  simpa [freeTreeNodes, Fintype.card_subtype] using
    NetworkIso.card_filter_eq e e.isFreeTreeNode_iff

/-- A one-reticulation tree-child network with `m` leaves has `m - 2` free tree nodes. -/
theorem oneRetTreeChild_card_freeTreeNodes {m : ℕ} (N : OneRetTreeChild V m) :
    (freeTreeNodes N.1).card = m - 2 := by
  rw [card_freeTreeNodes_eq N.1 N.2.1 N.2.2, N.1.treeNodes_card_of_ret_one N.2.2, Fintype.card_fin]

/-- Any one-reticulation tree-child network has at least `2` leaves. -/
theorem oneRetTreeChild_two_le_leaves {m : ℕ} (N : OneRetTreeChild V m) : 2 ≤ m := by
  classical
  obtain ⟨_, p₁, p₂, _, _, hne, _, hp₁, hp₂⟩ := exists_unique_ret_parents N.1 N.2.1 N.2.2
  have hsub : ({p₁, p₂} : Finset V) ⊆ N.1.treeNodes := fun x hx ↦ by
    rcases mem_insert.mp hx with rfl | hx
    · exact N.1.mem_treeNodes_iff.mpr hp₁
    · exact N.1.mem_treeNodes_iff.mpr (mem_singleton.mp hx ▸ hp₂)
  have h2 : 2 ≤ N.1.treeNodes.card := by
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  have ht : N.1.treeNodes.card = m := by simpa using N.1.treeNodes_card_of_ret_one N.2.2
  omega

end TridentsAndFreeNodes

section FreeChoicesAndSubdivision
universe u v w
variable {V : Type u} {L : Type v} [Fintype V] [Fintype L]

/-- A choice of one outgoing edge at each free tree node of `N`. -/
abbrev FreeEdgeChoice (N : BinaryPhylogeneticNetwork V L) :=
  ∀ u : {u : V // IsFreeTreeNode N u}, {w : V // N.digraph.Adj u.1 w}

/-- Finite-type structure on `FreeEdgeChoice N`. -/
noncomputable instance instFintypeFreeEdgeChoice (N : BinaryPhylogeneticNetwork V L) :
    Fintype (FreeEdgeChoice N) := by
  classical exact inferInstance

/-- The number of free-edge choices equals `2 ^ |freeTreeNodes N|`. -/
theorem card_freeEdgeChoice (N : BinaryPhylogeneticNetwork V L) :
    Fintype.card (FreeEdgeChoice N) = 2 ^ (freeTreeNodes N).card := by
  classical
  rw [Subsingleton.elim (instFintypeFreeEdgeChoice N) inferInstance, Fintype.card_pi]
  have hchild : ∀ u : {u : V // IsFreeTreeNode N u},
      Fintype.card {w : V // N.digraph.Adj u.1 w} = 2 := fun u ↦ by
    rw [Fintype.card_subtype, ← N.digraph.outDegree_eq_card_filter]; exact u.2.isTreeNode.2
  simp_rw [hchild, Finset.prod_const, Finset.card_univ, Fintype.card_subtype]
  rfl

/-- For a one-reticulation tree-child network with `m` leaves, there are `2 ^ (m - 2)` free-edge
choices. -/
theorem card_freeEdgeChoice_oneRetTreeChild {m : ℕ} (N : OneRetTreeChild V m) :
    Fintype.card (FreeEdgeChoice N.1) = 2 ^ (m - 2) := by
  rw [card_freeEdgeChoice N.1, oneRetTreeChild_card_freeTreeNodes N]

/-- Equivalence on free tree nodes induced by a `NetworkIso`. -/
@[expose] def NetworkIso.freeTreeEquiv {V₂ : Type w} [Fintype V₂]
    {N₁ : BinaryPhylogeneticNetwork V L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (e : NetworkIso N₁ N₂) :
    {u : V // IsFreeTreeNode N₁ u} ≃ {u : V₂ // IsFreeTreeNode N₂ u} where
  toFun u := ⟨e u.1, (e.isFreeTreeNode_iff u.1).mpr u.2⟩
  invFun u := ⟨e.symm u.1, by rw [← e.isFreeTreeNode_iff, e.apply_symm_apply]; exact u.2⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv u := Subtype.ext (e.apply_symm_apply u.1)

@[simp] theorem NetworkIso.freeTreeEquiv_apply {V₂ : Type w} [Fintype V₂]
    {N₁ : BinaryPhylogeneticNetwork V L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (e : NetworkIso N₁ N₂) (u : {u : V // IsFreeTreeNode N₁ u}) :
    (e.freeTreeEquiv u).1 = e u.1 := by rfl

@[simp] theorem NetworkIso.freeTreeEquiv_symm_apply {V₂ : Type w} [Fintype V₂]
    {N₁ : BinaryPhylogeneticNetwork V L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (e : NetworkIso N₁ N₂) (u : {u : V₂ // IsFreeTreeNode N₂ u}) :
    (e.freeTreeEquiv.symm u).1 = e.symm u.1 := by rfl

/-- Equivalence on outgoing children induced by a `NetworkIso`. -/
@[expose] def NetworkIso.outChildEquiv {V₂ : Type w} [Fintype V₂]
    {N₁ : BinaryPhylogeneticNetwork V L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (e : NetworkIso N₁ N₂) (u : V) :
    {w : V // N₁.digraph.Adj u w} ≃ {w : V₂ // N₂.digraph.Adj (e u) w} where
  toFun c := ⟨e c.1, (e.map_adj_iff u c.1).mpr c.2⟩
  invFun c := ⟨e.symm c.1, by rw [← e.map_adj_iff, e.apply_symm_apply]; exact c.2⟩
  left_inv c := Subtype.ext (e.symm_apply_apply c.1)
  right_inv c := Subtype.ext (e.apply_symm_apply c.1)

/-- Functorial equivalence on `FreeEdgeChoice` induced by a `NetworkIso`. -/
def NetworkIso.freeEdgeChoiceEquiv {V₂ : Type w} [Fintype V₂]
    {N₁ : BinaryPhylogeneticNetwork V L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (e : NetworkIso N₁ N₂) : FreeEdgeChoice N₁ ≃ FreeEdgeChoice N₂ where
  toFun ch u :=
    ⟨e (ch (e.freeTreeEquiv.symm u)).1, by
      have hadj : N₂.digraph.Adj (e (e.freeTreeEquiv.symm u).1)
          (e (ch (e.freeTreeEquiv.symm u)).1) :=
        (e.map_adj_iff _ _).mpr (ch (e.freeTreeEquiv.symm u)).2
      simpa using hadj⟩
  invFun ch u :=
    ⟨e.symm (ch (e.freeTreeEquiv u)).1, by
      rw [← e.map_adj_iff, e.apply_symm_apply]; exact (ch (e.freeTreeEquiv u)).2⟩
  left_inv ch := by
    funext u; apply Subtype.ext
    exact (e.symm_apply_apply _).trans (congrArg (fun x ↦ (ch x).1)
      (e.freeTreeEquiv.symm_apply_apply u))
  right_inv ch := by
    funext u; apply Subtype.ext
    exact (e.apply_symm_apply _).trans (congrArg (fun x ↦ (ch x).1)
      (e.freeTreeEquiv.apply_symm_apply u))

@[simp] theorem NetworkIso.freeEdgeChoiceEquiv_apply {V₂ : Type w} [Fintype V₂]
    {N₁ : BinaryPhylogeneticNetwork V L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (e : NetworkIso N₁ N₂) (ch : FreeEdgeChoice N₁)
    (u : {u : V₂ // IsFreeTreeNode N₂ u}) :
    (e.freeEdgeChoiceEquiv ch u).1 = e (ch (e.freeTreeEquiv.symm u)).1 := by rfl

@[simp] theorem NetworkIso.freeEdgeChoiceEquiv_symm_apply {V₂ : Type w} [Fintype V₂]
    {N₁ : BinaryPhylogeneticNetwork V L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (e : NetworkIso N₁ N₂) (ch : FreeEdgeChoice N₂)
    (u : {u : V // IsFreeTreeNode N₁ u}) :
    (e.freeEdgeChoiceEquiv.symm ch u).1 = e.symm (ch (e.freeTreeEquiv u)).1 := by rfl

/-- Any tree node `u` and child `c` determine a unique other child `c' ≠ c`. -/
theorem existsUnique_other_treeChild (N : BinaryPhylogeneticNetwork V L) {u : V}
    (hu : N.IsTreeNode u) (c : {w : V // N.digraph.Adj u w}) :
    ∃! c' : {w : V // N.digraph.Adj u w}, c' ≠ c := by
  classical
  have hcard : Fintype.card {w : V // N.digraph.Adj u w} = 2 := by
    rw [Fintype.card_subtype, ← N.digraph.outDegree_eq_card_filter]; exact hu.2
  have herase : (Finset.univ.erase c).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hcard]
  obtain ⟨c', hc'⟩ := Finset.card_eq_one.mp herase
  refine ⟨c', ?_, fun y hy ↦ ?_⟩
  · exact (Finset.mem_erase.mp (hc' ▸ Finset.mem_singleton_self c')).1
  · have hmem : y ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
    rwa [hc', Finset.mem_singleton] at hmem

/-- The unique other child of a free tree node `u` besides `c`. -/
noncomputable def otherFreeChild (N : BinaryPhylogeneticNetwork V L)
    (u : {u : V // IsFreeTreeNode N u}) (c : {w : V // N.digraph.Adj u.1 w}) :
    {w : V // N.digraph.Adj u.1 w} :=
  Classical.choose (existsUnique_other_treeChild N u.2.isTreeNode c).exists

/-- Definitional unfolding of `otherFreeChild`. -/
lemma otherFreeChild_def (N : BinaryPhylogeneticNetwork V L)
    (u : {u : V // IsFreeTreeNode N u}) (c : {w : V // N.digraph.Adj u.1 w}) :
    otherFreeChild N u c =
      Classical.choose (existsUnique_other_treeChild N u.2.isTreeNode c).exists := by rfl

/-- `otherFreeChild N u c` is distinct from `c`. -/
theorem otherFreeChild_ne (N : BinaryPhylogeneticNetwork V L)
    (u : {u : V // IsFreeTreeNode N u}) (c : {w : V // N.digraph.Adj u.1 w}) :
    otherFreeChild N u c ≠ c :=
  Classical.choose_spec (existsUnique_other_treeChild N u.2.isTreeNode c).exists

/-- The underlying vertex of `otherFreeChild N u c` is distinct from `c.1`. -/
theorem otherFreeChild_val_ne (N : BinaryPhylogeneticNetwork V L)
    (u : {u : V // IsFreeTreeNode N u}) (c : {w : V // N.digraph.Adj u.1 w}) :
    (otherFreeChild N u c).1 ≠ c.1 := fun h ↦ otherFreeChild_ne N u c (Subtype.ext h)

/-- Every outgoing child of a free tree node `u` equals either `c` or `otherFreeChild N u c`. -/
theorem eq_or_eq_otherFreeChild (N : BinaryPhylogeneticNetwork V L)
    (u : {u : V // IsFreeTreeNode N u}) (c c' : {w : V // N.digraph.Adj u.1 w}) :
    c' = c ∨ c' = otherFreeChild N u c := by
  by_cases h : c' = c
  · exact .inl h
  · exact .inr ((existsUnique_other_treeChild N u.2.isTreeNode c).unique h
      (otherFreeChild_ne N u c))

@[simp] theorem otherFreeChild_involutive (N : BinaryPhylogeneticNetwork V L)
    (u : {u : V // IsFreeTreeNode N u}) (c : {w : V // N.digraph.Adj u.1 w}) :
    otherFreeChild N u (otherFreeChild N u c) = c :=
  (eq_or_eq_otherFreeChild N u c _).resolve_right (otherFreeChild_ne N u _)

/-- Outgoing adjacency from a free tree node `u` splits into `c.1` and
`(otherFreeChild N u c).1`. -/
theorem adj_free_iff (N : BinaryPhylogeneticNetwork V L)
    (u : {u : V // IsFreeTreeNode N u}) (c : {w : V // N.digraph.Adj u.1 w}) (w : V) :
    N.digraph.Adj u.1 w ↔ w = c.1 ∨ w = (otherFreeChild N u c).1 := by
  refine ⟨fun hw ↦ (eq_or_eq_otherFreeChild N u c ⟨w, hw⟩).imp
    (congrArg Subtype.val) (congrArg Subtype.val), ?_⟩
  rintro (rfl | rfl); exacts [c.2, (otherFreeChild N u c).2]

/-- Network isomorphisms commute with `otherFreeChild`. -/
theorem NetworkIso.map_otherFreeChild {V₂ : Type w} [Fintype V₂]
    {N₁ : BinaryPhylogeneticNetwork V L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (e : NetworkIso N₁ N₂) (u : {u : V // IsFreeTreeNode N₁ u})
    (c : {x : V // N₁.digraph.Adj u.1 x}) :
    (otherFreeChild N₂ (e.freeTreeEquiv u) (e.outChildEquiv u.1 c)).1 =
      e (otherFreeChild N₁ u c).1 := by
  have h1 : N₂.digraph.Adj (e.freeTreeEquiv u).1 (e (otherFreeChild N₁ u c).1) :=
    (e.map_adj_iff u.1 (otherFreeChild N₁ u c).1).mpr (otherFreeChild N₁ u c).2
  have hne : e (otherFreeChild N₁ u c).1 ≠ (e.outChildEquiv u.1 c).1 := fun h ↦
    otherFreeChild_val_ne N₁ u c (e.toIso.injective h)
  rcases eq_or_eq_otherFreeChild N₂ (e.freeTreeEquiv u) (e.outChildEquiv u.1 c) ⟨_, h1⟩ with
    h | h
  · exact (hne (congrArg Subtype.val h)).elim
  · exact (congrArg Subtype.val h).symm

/-- Subdivided digraph `N'` obtained by subdividing both outgoing edges of every free tree node
`u` and adding an edge from the new vertex on `ch u` to the other new vertex. -/
noncomputable def subdivideDigraph (N : BinaryPhylogeneticNetwork V L) (ch : FreeEdgeChoice N) :
    Digraph (V ⊕ ({u : V // IsFreeTreeNode N u} × Bool)) where
  Adj x y := match x, y with
    | .inl v, .inl w => N.digraph.Adj v w ∧ ¬ IsFreeTreeNode N v
    | .inl v, .inr (u, _) => v = u.1
    | .inr (u, false), .inr (u', true) => u = u'
    | .inr (u, false), .inl w => w = (ch u).1
    | .inr (u, true), .inl w => w = (otherFreeChild N u (ch u)).1
    | .inr (_, true), .inr _ => False
    | .inr (_, false), .inr (_, false) => False

@[simp] theorem subdivideDigraph_adj_inl_inl (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (v w : V) :
    (subdivideDigraph N ch).Adj (.inl v) (.inl w) ↔
      N.digraph.Adj v w ∧ ¬ IsFreeTreeNode N v := by rfl
@[simp] theorem subdivideDigraph_adj_inl_inr (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (v : V) (u : {u : V // IsFreeTreeNode N u}) (b : Bool) :
    (subdivideDigraph N ch).Adj (.inl v) (.inr (u, b)) ↔ v = u.1 := by rfl
@[simp] theorem subdivideDigraph_adj_inr_false_inr_true (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u u' : {u : V // IsFreeTreeNode N u}) :
    (subdivideDigraph N ch).Adj (.inr (u, false)) (.inr (u', true)) ↔ u = u' := by rfl
@[simp] theorem subdivideDigraph_adj_inr_false_inl (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u : {u : V // IsFreeTreeNode N u}) (w : V) :
    (subdivideDigraph N ch).Adj (.inr (u, false)) (.inl w) ↔ w = (ch u).1 := by rfl
@[simp] theorem subdivideDigraph_adj_inr_true_inl (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u : {u : V // IsFreeTreeNode N u}) (w : V) :
    (subdivideDigraph N ch).Adj (.inr (u, true)) (.inl w) ↔
      w = (otherFreeChild N u (ch u)).1 := by rfl
@[simp] theorem subdivideDigraph_adj_inr_true_inr (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u u' : {u : V // IsFreeTreeNode N u}) (b : Bool) :
    ¬ (subdivideDigraph N ch).Adj (.inr (u, true)) (.inr (u', b)) := fun h ↦ h
@[simp] theorem subdivideDigraph_adj_inr_false_inr_false (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u u' : {u : V // IsFreeTreeNode N u}) :
    ¬ (subdivideDigraph N ch).Adj (.inr (u, false)) (.inr (u', false)) := fun h ↦ h

/-- The subdivided digraph is acyclic. -/
theorem isAcyclic_subdivideDigraph (N : BinaryPhylogeneticNetwork V L) (ch : FreeEdgeChoice N) :
    (subdivideDigraph N ch).IsAcyclic := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
  let rank : V ⊕ ({u : V // IsFreeTreeNode N u} × Bool) → ℕ
    | .inl v => 3 * (σ v).1
    | .inr (u, false) => 3 * (σ u.1).1 + 1
    | .inr (u, true) => 3 * (σ u.1).1 + 2
  have hstep : ∀ ⦃x y⦄, (subdivideDigraph N ch).Adj x y → rank x < rank y := by
    rintro (v | ⟨u, _ | _⟩) (w | ⟨u', _ | _⟩) hxy
    · have : (σ v).1 < (σ w).1 := hσ ((subdivideDigraph_adj_inl_inl N ch v w).mp hxy).1
      dsimp only [rank]; omega
    · subst hxy; dsimp only [rank]; omega
    · subst hxy; dsimp only [rank]; omega
    · subst hxy; have : (σ u.1).1 < (σ (ch u).1).1 := hσ (ch u).2; dsimp only [rank]; omega
    · exact hxy.elim
    · rw [subdivideDigraph_adj_inr_false_inr_true] at hxy; subst hxy; dsimp only [rank]; omega
    · subst hxy
      have : (σ u.1).1 < (σ (otherFreeChild N u (ch u)).1).1 := hσ (otherFreeChild N u (ch u)).2
      dsimp only [rank]; omega
    · exact hxy.elim
    · exact hxy.elim
  have htrans : ∀ {x y}, Relation.TransGen (subdivideDigraph N ch).Adj x y → rank x < rank y := by
    intro x y hxy
    induction hxy with
    | single hadj => exact hstep hadj
    | tail _ hadj ih => exact lt_trans ih (hstep hadj)
  exact fun x hx ↦ Nat.lt_irrefl _ (htrans hx)

private noncomputable def inEquivInl (N : BinaryPhylogeneticNetwork V L) (ch : FreeEdgeChoice N)
    (v : V) :
    {x : V ⊕ ({u : V // IsFreeTreeNode N u} × Bool) // (subdivideDigraph N ch).Adj x (.inl v)} ≃
      {p : V // N.digraph.Adj p v} := by
  classical
  refine
    { toFun := fun z ↦ ⟨z.1.elim id (fun q ↦ q.1.1), by
        rcases z with ⟨p | ⟨u, _ | _⟩, hx⟩
        · exact ((subdivideDigraph_adj_inl_inl N ch p v).mp hx).1
        · rw [subdivideDigraph_adj_inr_false_inl] at hx; exact hx ▸ (ch u).2
        · rw [subdivideDigraph_adj_inr_true_inl] at hx
          exact hx ▸ (otherFreeChild N u (ch u)).2⟩
      invFun := fun ⟨p, hp⟩ ↦
        if hf : IsFreeTreeNode N p then
          if hv : v = (ch ⟨p, hf⟩).1 then ⟨.inr (⟨p, hf⟩, false), by simp [hv]⟩
          else ⟨.inr (⟨p, hf⟩, true), by
            rw [subdivideDigraph_adj_inr_true_inl]
            exact ((adj_free_iff N ⟨p, hf⟩ (ch ⟨p, hf⟩) v).mp hp).resolve_left hv⟩
        else ⟨.inl p, (subdivideDigraph_adj_inl_inl N ch p v).mpr ⟨hp, hf⟩⟩
      left_inv := ?_, right_inv := ?_ }
  · rintro ⟨p | ⟨u, _ | _⟩, hx⟩ <;> apply Subtype.ext <;> dsimp only
    · rw [subdivideDigraph_adj_inl_inl] at hx; simp [hx.2]
    · rw [subdivideDigraph_adj_inr_false_inl] at hx; subst hx; simp [u.2]
    · rw [subdivideDigraph_adj_inr_true_inl] at hx; subst hx
      simp [u.2, otherFreeChild_val_ne N u (ch u)]
  · rintro ⟨p, hp⟩; apply Subtype.ext; dsimp only
    split_ifs <;> rfl

/-- Subdividing preserves indegrees at all original vertices `.inl v`. -/
theorem subdivideDigraph_inDegree_inl (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (v : V) :
    (subdivideDigraph N ch).inDegree (.inl v) = N.digraph.inDegree v := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (inEquivInl N ch v)

/-- Each newly inserted tree vertex `.inr (u, false)` has indegree `1`. -/
theorem subdivideDigraph_inDegree_inr_false (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u : {u : V // IsFreeTreeNode N u}) :
    (subdivideDigraph N ch).inDegree (.inr (u, false)) = 1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  have hset : Finset.univ.filter (fun x ↦ (subdivideDigraph N ch).Adj x (.inr (u, false))) =
      {.inl u.1} := by ext (v | ⟨u', _ | _⟩) <;> simp
  rw [hset, Finset.card_singleton]

/-- Each newly inserted reticulation vertex `.inr (u, true)` has indegree `2`. -/
theorem subdivideDigraph_inDegree_inr_true (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u : {u : V // IsFreeTreeNode N u}) :
    (subdivideDigraph N ch).inDegree (.inr (u, true)) = 2 := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  have hset : Finset.univ.filter (fun x ↦ (subdivideDigraph N ch).Adj x (.inr (u, true))) =
      {.inl u.1, .inr (u, false)} := by ext (v | ⟨u', _ | _⟩) <;> simp [eq_comm]
  rw [hset, Finset.card_pair]; intro h; cases h

/-- Subdividing preserves outdegrees at all non-free original vertices. -/
theorem subdivideDigraph_outDegree_inl_of_not_free (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) {v : V} (hv : ¬ IsFreeTreeNode N v) :
    (subdivideDigraph N ch).outDegree (.inl v) = N.digraph.outDegree v := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ⟨y, hy⟩ ↦
        match y with
        | .inl w => ⟨w, ((subdivideDigraph_adj_inl_inl N ch v w).mp hy).1⟩
        | .inr (u, b) => absurd (((subdivideDigraph_adj_inl_inr N ch v u b).mp hy) ▸ u.2) hv
      invFun := fun ⟨w, hw⟩ ↦ ⟨.inl w, (subdivideDigraph_adj_inl_inl N ch v w).mpr ⟨hw, hv⟩⟩
      left_inv := fun ⟨y, hy⟩ ↦ by
        rcases y with w | ⟨u, b⟩
        · rfl
        · exact absurd (((subdivideDigraph_adj_inl_inr N ch v u b).mp hy) ▸ u.2) hv
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Each free tree node `.inl u.1` retains outdegree `2` in `subdivideDigraph N ch`. -/
theorem subdivideDigraph_outDegree_inl_of_free (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u : {u : V // IsFreeTreeNode N u}) :
    (subdivideDigraph N ch).outDegree (.inl u.1) = 2 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hset : Finset.univ.filter (fun y ↦ (subdivideDigraph N ch).Adj (.inl u.1) y) =
      {.inr (u, false), .inr (u, true)} := by
    ext (w | ⟨u', _ | _⟩) <;> simp [u.2, Subtype.ext_iff, eq_comm]
  rw [hset, Finset.card_pair]; intro h; cases h

/-- Each newly inserted tree vertex `.inr (u, false)` has outdegree `2`. -/
theorem subdivideDigraph_outDegree_inr_false (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u : {u : V // IsFreeTreeNode N u}) :
    (subdivideDigraph N ch).outDegree (.inr (u, false)) = 2 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hset : Finset.univ.filter (fun y ↦ (subdivideDigraph N ch).Adj (.inr (u, false)) y) =
      {.inr (u, true), .inl (ch u).1} := by ext (w | ⟨u', _ | _⟩) <;> simp [eq_comm]
  rw [hset, Finset.card_pair]; intro h; cases h

/-- Each newly inserted reticulation vertex `.inr (u, true)` has outdegree `1`. -/
theorem subdivideDigraph_outDegree_inr_true (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u : {u : V // IsFreeTreeNode N u}) :
    (subdivideDigraph N ch).outDegree (.inr (u, true)) = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hset : Finset.univ.filter (fun y ↦ (subdivideDigraph N ch).Adj (.inr (u, true)) y) =
      {.inl (otherFreeChild N u (ch u)).1} := by ext (w | ⟨u', b⟩) <;> simp
  rw [hset, Finset.card_singleton]

/-- The subdivided phylogenetic network `N'` associated to a free-edge choice `ch`. -/
noncomputable def subdivideNetwork (N : BinaryPhylogeneticNetwork V L) (ch : FreeEdgeChoice N) :
    BinaryPhylogeneticNetwork (V ⊕ ({u : V // IsFreeTreeNode N u} × Bool)) L :=
  let D : Digraph (V ⊕ ({u : V // IsFreeTreeNode N u} × Bool)) := subdivideDigraph N ch
  have hout_inl_iff : ∀ v : V, D.outDegree (.inl v) = 0 ↔ N.digraph.outDegree v = 0 := fun v ↦ by
    by_cases hf : IsFreeTreeNode N v
    · rw [show D = subdivideDigraph N ch from rfl,
        subdivideDigraph_outDegree_inl_of_free N ch ⟨v, hf⟩]
      have := hf.isTreeNode.2; omega
    · rw [show D = subdivideDigraph N ch from rfl,
        subdivideDigraph_outDegree_inl_of_not_free N ch hf]
  have hout_inr_ne : ∀ u (b : Bool), D.outDegree (.inr (u, b)) ≠ 0 := fun u b ↦ by
    cases b
    · rw [show D = subdivideDigraph N ch from rfl, subdivideDigraph_outDegree_inr_false]; omega
    · rw [show D = subdivideDigraph N ch from rfl, subdivideDigraph_outDegree_inr_true]; omega
  { digraph := D
    acyclic := isAcyclic_subdivideDigraph N ch
    root := .inl N.root
    root_inDeg := (subdivideDigraph_inDegree_inl N ch N.root).trans N.root_inDeg
    root_outDeg :=
      (subdivideDigraph_outDegree_inl_of_not_free N ch (fun h ↦ h.isTreeNode.ne_root rfl)).trans
        N.root_outDeg
    leafLabel :=
      N.leafLabel.trans
        { toFun := fun v ↦ ⟨.inl v.1, (hout_inl_iff v.1).mpr v.2⟩
          invFun := fun y ↦
            match y with
            | ⟨.inl v, hv⟩ => ⟨v, (hout_inl_iff v).mp hv⟩
            | ⟨.inr (u, b), hv⟩ => absurd hv (hout_inr_ne u b)
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨y, hy⟩ ↦ by
            rcases y with v | ⟨u, b⟩
            · rfl
            · exact absurd hy (hout_inr_ne u b) }
    leaf_inDeg := fun l ↦ by
      dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
      exact (subdivideDigraph_inDegree_inl N ch (N.leafLabel l).1).trans (N.leaf_inDeg l)
    internal_deg := fun y hy_root hy_out ↦ by
      rcases y with v | ⟨u, b⟩
      · have hv_root : v ≠ N.root := fun h ↦ hy_root (congrArg Sum.inl h)
        have hv_out : N.digraph.outDegree v ≠ 0 := mt (hout_inl_iff v).mpr hy_out
        rw [show D = subdivideDigraph N ch from rfl, subdivideDigraph_inDegree_inl]
        by_cases hf : IsFreeTreeNode N v
        · rw [subdivideDigraph_outDegree_inl_of_free N ch ⟨v, hf⟩]
          exact .inl ⟨hf.isTreeNode.1, rfl⟩
        · rw [subdivideDigraph_outDegree_inl_of_not_free N ch hf]
          exact N.internal_deg v hv_root hv_out
      · cases b
        · exact .inl ⟨subdivideDigraph_inDegree_inr_false N ch u,
            subdivideDigraph_outDegree_inr_false N ch u⟩
        · exact .inr ⟨subdivideDigraph_inDegree_inr_true N ch u,
            subdivideDigraph_outDegree_inr_true N ch u⟩ }

@[simp] theorem subdivideNetwork_digraph (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) : (subdivideNetwork N ch).digraph = subdivideDigraph N ch := by rfl
@[simp] theorem subdivideNetwork_root (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) : (subdivideNetwork N ch).root = .inl N.root := by rfl
@[simp] theorem subdivideNetwork_leafLabel_val (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (l : L) :
    ((subdivideNetwork N ch).leafLabel l).1 = .inl (N.leafLabel l).1 := by rfl

@[simp] theorem subdivideNetwork_isLeaf_inl (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (v : V) :
    (subdivideNetwork N ch).IsLeaf (.inl v) ↔ N.IsLeaf v := by
  rw [BinaryPhylogeneticNetwork.isLeaf_iff, BinaryPhylogeneticNetwork.isLeaf_iff,
    subdivideNetwork_digraph]
  by_cases hf : IsFreeTreeNode N v
  · rw [subdivideDigraph_outDegree_inl_of_free N ch ⟨v, hf⟩]; have := hf.isTreeNode.2; omega
  · rw [subdivideDigraph_outDegree_inl_of_not_free N ch hf]

@[simp] theorem subdivideNetwork_not_isLeaf_inr (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u : {u : V // IsFreeTreeNode N u}) (b : Bool) :
    ¬ (subdivideNetwork N ch).IsLeaf (.inr (u, b)) := by
  rw [BinaryPhylogeneticNetwork.isLeaf_iff, subdivideNetwork_digraph]
  cases b
  · rw [subdivideDigraph_outDegree_inr_false]; omega
  · rw [subdivideDigraph_outDegree_inr_true]; omega

@[simp] theorem subdivideNetwork_isTreeNode_inl (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (v : V) :
    (subdivideNetwork N ch).IsTreeNode (.inl v) ↔ N.IsTreeNode v := by
  rw [BinaryPhylogeneticNetwork.isTreeNode_iff, BinaryPhylogeneticNetwork.isTreeNode_iff,
    subdivideNetwork_digraph, subdivideDigraph_inDegree_inl]
  by_cases hf : IsFreeTreeNode N v
  · rw [subdivideDigraph_outDegree_inl_of_free N ch ⟨v, hf⟩]
    exact ⟨fun _ ↦ hf.isTreeNode, fun h ↦ ⟨h.1, rfl⟩⟩
  · rw [subdivideDigraph_outDegree_inl_of_not_free N ch hf]

@[simp] theorem subdivideNetwork_isTreeNode_inr_false (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u : {u : V // IsFreeTreeNode N u}) :
    (subdivideNetwork N ch).IsTreeNode (.inr (u, false)) :=
  ⟨subdivideDigraph_inDegree_inr_false N ch u, subdivideDigraph_outDegree_inr_false N ch u⟩
@[simp] theorem subdivideNetwork_not_isTreeNode_inr_true (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u : {u : V // IsFreeTreeNode N u}) :
    ¬ (subdivideNetwork N ch).IsTreeNode (.inr (u, true)) := fun h ↦ by
  have := h.1; rw [subdivideNetwork_digraph, subdivideDigraph_inDegree_inr_true] at this; omega

@[simp] theorem subdivideNetwork_isRetNode_inl (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (v : V) :
    (subdivideNetwork N ch).IsRetNode (.inl v) ↔ N.IsRetNode v := by
  rw [BinaryPhylogeneticNetwork.isRetNode_iff, BinaryPhylogeneticNetwork.isRetNode_iff,
    subdivideNetwork_digraph, subdivideDigraph_inDegree_inl]
  by_cases hf : IsFreeTreeNode N v
  · rw [subdivideDigraph_outDegree_inl_of_free N ch ⟨v, hf⟩]; have := hf.isTreeNode.1; omega
  · rw [subdivideDigraph_outDegree_inl_of_not_free N ch hf]

@[simp] theorem subdivideNetwork_not_isRetNode_inr_false (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u : {u : V // IsFreeTreeNode N u}) :
    ¬ (subdivideNetwork N ch).IsRetNode (.inr (u, false)) := fun h ↦ by
  have := h.1; rw [subdivideNetwork_digraph, subdivideDigraph_inDegree_inr_false] at this; omega
@[simp] theorem subdivideNetwork_isRetNode_inr_true (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (u : {u : V // IsFreeTreeNode N u}) :
    (subdivideNetwork N ch).IsRetNode (.inr (u, true)) :=
  ⟨subdivideDigraph_inDegree_inr_true N ch u, subdivideDigraph_outDegree_inr_true N ch u⟩

/-- Characterization of the reticulation nodes of `subdivideNetwork N ch`. -/
theorem subdivideNetwork_mem_retNodes_iff (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (x : V ⊕ ({u : V // IsFreeTreeNode N u} × Bool)) :
    x ∈ (subdivideNetwork N ch).retNodes ↔
      (∃ ρ : V, x = .inl ρ ∧ N.IsRetNode ρ) ∨
      ∃ u : {u : V // IsFreeTreeNode N u}, x = .inr (u, true) := by
  rw [BinaryPhylogeneticNetwork.mem_retNodes_iff]
  rcases x with v | ⟨u, _ | _⟩ <;> simp

/-- Specialization of `subdivideNetwork_mem_retNodes_iff` for one-reticulation networks. -/
theorem subdivideNetwork_mem_retNodes_of_ret_one (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) {ρ : V} (hρ : N.IsRetNode ρ)
    (huniq : ∀ r : V, N.IsRetNode r → r = ρ)
    (x : V ⊕ ({u : V // IsFreeTreeNode N u} × Bool)) :
    x ∈ (subdivideNetwork N ch).retNodes ↔
      x = .inl ρ ∨ ∃ u : {u : V // IsFreeTreeNode N u}, x = .inr (u, true) := by
  rw [subdivideNetwork_mem_retNodes_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨r, hr, hrr⟩ ↦ .inl (hr ▸ congrArg Sum.inl (huniq r hrr))) .inr,
    fun h ↦ h.elim (fun hx ↦ .inl ⟨ρ, hx, hρ⟩) .inr⟩

/-- Every tree node of `subdivideNetwork N ch` has exactly one reticulation child and exactly one
non-reticulation child (assuming `N` is tree-child). -/
theorem subdivideNetwork_treeNode_children (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (hTC : N.IsTreeChild)
    {x : V ⊕ ({u : V // IsFreeTreeNode N u} × Bool)}
    (hx : (subdivideNetwork N ch).IsTreeNode x) :
    (∃! w, (subdivideNetwork N ch).digraph.Adj x w ∧ (subdivideNetwork N ch).IsRetNode w) ∧
    (∃! w, (subdivideNetwork N ch).digraph.Adj x w ∧ ¬ (subdivideNetwork N ch).IsRetNode w) := by
  rcases x with v | ⟨u, b⟩
  · rw [subdivideNetwork_isTreeNode_inl] at hx
    by_cases hf : IsFreeTreeNode N v
    · let u : {u : V // IsFreeTreeNode N u} := ⟨v, hf⟩
      refine ⟨⟨.inr (u, true), ⟨by simp [u], by simp⟩, fun y ⟨hy, hyr⟩ ↦ ?_⟩,
        ⟨.inr (u, false), ⟨by simp [u], by simp⟩, fun y ⟨hy, hyr⟩ ↦ ?_⟩⟩
      · rcases y with w | ⟨u', _ | _⟩
        · simp [hf] at hy
        · simp at hyr
        · rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inr] at hy
          exact congrArg (fun z ↦ Sum.inr (z, true)) (Subtype.ext hy.symm)
      · rcases y with w | ⟨u', _ | _⟩
        · simp [hf] at hy
        · rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inr] at hy
          exact congrArg (fun z ↦ Sum.inr (z, false)) (Subtype.ext hy.symm)
        · simp at hyr
    · have hex_ret : ∃ w₁, N.digraph.Adj v w₁ ∧ N.IsRetNode w₁ := by
        by_contra hnone; push Not at hnone; exact hf ⟨hx, hnone⟩
      obtain ⟨w₁, hw₁, hr₁⟩ := hex_ret
      obtain ⟨w₂, hw₂, hr₂⟩ := hTC v hx.not_isLeaf
      have hne : w₁ ≠ w₂ := fun h ↦ hr₂ (h ▸ hr₁)
      have hchildren : ∀ w, N.digraph.Adj v w → w = w₁ ∨ w = w₂ := by
        classical
        have hcard : #{w : V | N.digraph.Adj v w} = 2 := by
          rw [← N.digraph.outDegree_eq_card_filter]; exact hx.2
        have hsub : ({w₁, w₂} : Finset V) ⊆ Finset.univ.filter (fun w ↦ N.digraph.Adj v w) :=
          fun w hw ↦ by
            rcases mem_insert.mp hw with rfl | hw
            · exact mem_filter.mpr ⟨mem_univ _, hw₁⟩
            · exact mem_filter.mpr ⟨mem_univ _, mem_singleton.mp hw ▸ hw₂⟩
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])
        intro w hw
        simpa using (heq ▸ mem_filter.mpr ⟨mem_univ _, hw⟩ : w ∈ ({w₁, w₂} : Finset V))
      refine ⟨⟨.inl w₁, ⟨by simp [hw₁, hf], by simp [hr₁]⟩, fun y ⟨hy, hyr⟩ ↦ ?_⟩,
        ⟨.inl w₂, ⟨by simp [hw₂, hf], by simp [hr₂]⟩, fun y ⟨hy, hyr⟩ ↦ ?_⟩⟩
      · rcases y with w | ⟨u', b'⟩
        · rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inl] at hy
          rw [subdivideNetwork_isRetNode_inl] at hyr
          exact (hchildren w hy.1).elim (congrArg Sum.inl) fun h ↦ (hr₂ (h ▸ hyr)).elim
        · rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inr] at hy
          exact (hf (hy ▸ u'.2)).elim
      · rcases y with w | ⟨u', b'⟩
        · rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inl] at hy
          rw [subdivideNetwork_isRetNode_inl] at hyr
          exact (hchildren w hy.1).elim (fun h ↦ (hyr (h ▸ hr₁)).elim) (congrArg Sum.inl)
        · rw [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inr] at hy
          exact (hf (hy ▸ u'.2)).elim
  · cases b
    · have hnot : ¬ N.IsRetNode (ch u).1 := u.2.not_isRetNode_of_adj (ch u).2
      refine ⟨⟨.inr (u, true), ⟨by simp, by simp⟩, fun y ⟨hy, hyr⟩ ↦ ?_⟩,
        ⟨.inl (ch u).1, ⟨by simp, by simp [hnot]⟩, fun y ⟨hy, hyr⟩ ↦ ?_⟩⟩
      · rcases y with w | ⟨u', _ | _⟩
        · rw [subdivideNetwork_digraph, subdivideDigraph_adj_inr_false_inl] at hy
          subst hy; rw [subdivideNetwork_isRetNode_inl] at hyr; exact (hnot hyr).elim
        · exact False.elim (subdivideDigraph_adj_inr_false_inr_false N ch u u' hy)
        · rw [subdivideNetwork_digraph, subdivideDigraph_adj_inr_false_inr_true] at hy
          subst hy; rfl
      · rcases y with w | ⟨u', _ | _⟩
        · rw [subdivideNetwork_digraph, subdivideDigraph_adj_inr_false_inl] at hy; subst hy; rfl
        · exact False.elim (subdivideDigraph_adj_inr_false_inr_false N ch u u' hy)
        · exact (hyr (subdivideNetwork_isRetNode_inr_true N ch u')).elim
    · exact ((subdivideNetwork_not_isTreeNode_inr_true N ch u) hx).elim

/-- The subdivided network `subdivideNetwork N ch` is tree-child when `N` is tree-child. -/
theorem subdivideNetwork_isTreeChild (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (hTC : N.IsTreeChild) : (subdivideNetwork N ch).IsTreeChild := by
  intro x hx
  rcases (subdivideNetwork N ch).vertex_cases x with rfl | hl | ht | hret
  · have hnot : ¬ IsFreeTreeNode N N.root := fun h ↦ h.isTreeNode.ne_root rfl
    obtain ⟨w, hw, hnotret⟩ := hTC N.root N.not_isLeaf_root
    exact ⟨.inl w, by simp [hw, hnot], by simp [hnotret]⟩
  · exact (hx hl).elim
  · obtain ⟨w, hw, -⟩ := (subdivideNetwork_treeNode_children N ch hTC ht).2
    exact ⟨w, hw.1, hw.2⟩
  · rcases x with v | ⟨u, _ | _⟩
    · rw [subdivideNetwork_isRetNode_inl] at hret
      have hnot : ¬ IsFreeTreeNode N v := fun h ↦ hret.not_isTreeNode h.isTreeNode
      obtain ⟨w, hw, hnotret⟩ := hTC v hret.not_isLeaf
      exact ⟨.inl w, by simp [hw, hnot], by simp [hnotret]⟩
    · exact ((subdivideNetwork_not_isRetNode_inr_false N ch u) hret).elim
    · have hnotret : ¬ N.IsRetNode (otherFreeChild N u (ch u)).1 :=
        u.2.not_isRetNode_of_adj (otherFreeChild N u (ch u)).2
      exact ⟨.inl (otherFreeChild N u (ch u)).1, by simp, by simp [hnotret]⟩

/-- The subdivided network has no free tree nodes when `N` is tree-child. -/
theorem subdivideNetwork_freeTreeNodes_eq_empty (N : BinaryPhylogeneticNetwork V L)
    (ch : FreeEdgeChoice N) (hTC : N.IsTreeChild) :
    freeTreeNodes (subdivideNetwork N ch) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx; rw [mem_freeTreeNodes_iff] at hx
  obtain ⟨w, ⟨hw, hret⟩, -⟩ := (subdivideNetwork_treeNode_children N ch hTC hx.isTreeNode).1
  exact hx.not_isRetNode_of_adj hw hret

end FreeChoicesAndSubdivision
end Papers.arxiv_2609_28892
