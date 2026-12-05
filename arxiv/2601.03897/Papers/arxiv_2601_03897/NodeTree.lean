module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Detlef Plump,
   "Implementing Binary Search Trees in GP 2 (Extended Abstract)", arXiv:2601.03897v1,
   https://arxiv.org/abs/2601.03897v1, DOI: https://doi.org/10.4204/EPTCS.440.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03897.Program
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith

/-!
# Vertex-Indexed Binary Trees (`NodeTree`) and Tree-Rewriting Algebra

This module bridges GP 2 host graphs (`HostGraph`) and abstract binary search trees
(`BinaryTree ℤ`) via vertex-indexed trees `NodeTree := BinaryTree (ℕ × ℤ)`.

## Main definitions

- `NodeTree`, `NodeTree.keys`, `NodeTree.ids`, `NodeTree.IdsDistinct`, `NodeTree.topId`,
  `NodeTree.internalEdges`, `bstEdgePairs`, `NodeTree.subtreeAt`, `NodeTree.keyAt`,
  `NodeTree.subHeight`: algebraic invariants on vertex-labelled binary trees.
- `NodeTree.insertWithId`, `NodeTree.removeNode`, `NodeTree.swapNodes`: tree-level counterparts
  of `add_root`/`add_leaf`, `delete_leaf`/`delete_midl`, and `swap1`–`swap6`.

## Main results

- `NodeTree.subHeight_lt_of_internalEdge`, `NodeTree.subHeight_le_height`: height-descent
  measure driving termination and `O(h) ≤ O(n)` complexity bounds.
- `bstEdgePairs_unique_parent`, `bstEdgePairs_children_of_subtreeAt`: in-degree ≤ 1 and
  out-degree ≤ 2 characterizations for BST edges.
- `NodeTree.bstEdgePairs_swapNodes`, `NodeTree.keys_removeNode_swapNodes_eq_eraseLeftMax`:
  unified algebraic verification that swapping `(u, m)` followed by removing `u` realizes
  Section 2 LKCLS deletion `eraseLeftMax`.
-/

public section

namespace Papers.arxiv_2601_03897

open Cslib.DataStructure

/-! ### Vertex-Indexed Binary Trees (`NodeTree`) -/

/-- A binary tree whose internal nodes store `(hostVertexId, integerKey)` pairs. -/
public abbrev NodeTree := BinaryTree (ℕ × ℤ)

/-- Forget vertex IDs, extracting the underlying `BinaryTree ℤ` of integer keys. -/
@[expose] public def NodeTree.keys (nt : NodeTree) : BinaryTree ℤ :=
  nt.map Prod.snd

/-- Finite set of host vertex IDs occurring in `nt`. -/
@[expose] public def NodeTree.ids : NodeTree → Finset ℕ
  | .nil => ∅
  | .node (v, _) l r => insert v ((NodeTree.ids l) ∪ (NodeTree.ids r))

/-- Pairwise distinctness of host vertex IDs across all nodes of `nt`. -/
@[expose] public def NodeTree.IdsDistinct : NodeTree → Prop
  | .nil => True
  | .node (v, _) l r =>
    (NodeTree.IdsDistinct l) ∧ (NodeTree.IdsDistinct r) ∧ v ∉ (NodeTree.ids l) ∧
      v ∉ (NodeTree.ids r) ∧ Disjoint (NodeTree.ids l) (NodeTree.ids r)

/-- Top vertex ID of `nt`, or `none` if `nt` is empty. -/
@[expose] public def NodeTree.topId : NodeTree → Option ℕ
  | .nil => none
  | .node (v, _) _ _ => some v

/-- Directed parent-to-child vertex pairs internal to `nt`. -/
@[expose] public def NodeTree.internalEdges : NodeTree → Finset (ℕ × ℕ)
  | .nil => ∅
  | .node (v, _) l r =>
    let lEdge : Finset (ℕ × ℕ) := match l with | .nil => ∅ | .node (vl, _) _ _ => {(v, vl)}
    let rEdge : Finset (ℕ × ℕ) := match r with | .nil => ∅ | .node (vr, _) _ _ => {(v, vr)}
    lEdge ∪ rEdge ∪ (NodeTree.internalEdges l) ∪ (NodeTree.internalEdges r)

/-- All BST unmarked edge pairs in a GP 2 host graph with green dummy parent `g`:
the edge `(g, top)` (when `nt` is nonempty) together with `(NodeTree.internalEdges nt)`. -/
@[expose] public def bstEdgePairs (g : ℕ) : NodeTree → Finset (ℕ × ℕ)
  | .nil => ∅
  | .node (v, k) l r => insert (g, v) (NodeTree.internalEdges (.node (v, k) l r))

/-- Subtree of `nt` rooted at host vertex `v`, if `v ∈ (NodeTree.ids nt)`. -/
@[expose] public def NodeTree.subtreeAt (v : ℕ) : NodeTree → Option NodeTree
  | .nil => none
  | .node (w, k) l r =>
    if w = v then some (.node (w, k) l r)
    else (NodeTree.subtreeAt v l).or (NodeTree.subtreeAt v r)

/-- Integer key stored at host vertex `v` in `nt`, if `v ∈ (NodeTree.ids nt)`. -/
@[expose] public def NodeTree.keyAt (v : ℕ) (nt : NodeTree) : Option ℤ :=
  match (NodeTree.subtreeAt v nt) with
  | some (.node (_, k) _ _) => some k
  | _ => none

/-- Height of the subtree of `nt` rooted at `v` (`0` if `v ∉ (NodeTree.ids nt)`). -/
@[expose] public def NodeTree.subHeight (v : ℕ) (nt : NodeTree) : ℕ :=
  match (NodeTree.subtreeAt v nt) with
  | some s => s.height
  | none => 0

/-- `keys` of the empty `NodeTree` is `.nil`. -/
@[simp] public theorem NodeTree.keys_nil : NodeTree.keys .nil = .nil := rfl

/-- `keys` of a node `.node p l r`. -/
@[simp] public theorem NodeTree.keys_node (p : ℕ × ℤ) (l r : NodeTree) :
    NodeTree.keys (.node p l r) = .node p.2 (NodeTree.keys l) (NodeTree.keys r) := rfl

/-- `ids` of the empty `NodeTree` is `∅`. -/
@[simp] public theorem NodeTree.ids_nil : NodeTree.ids .nil = ∅ := rfl

/-- `ids` of a node `.node p l r`. -/
@[simp] public theorem NodeTree.ids_node (p : ℕ × ℤ) (l r : NodeTree) :
    NodeTree.ids (.node p l r) = insert p.1 (NodeTree.ids l ∪ NodeTree.ids r) := rfl

/-- The empty `NodeTree` is trivially ID-distinct. -/
@[simp] public theorem NodeTree.idsDistinct_nil : NodeTree.IdsDistinct .nil := trivial

/-- Structural characterization of `IdsDistinct` on `.node p l r`. -/
public theorem NodeTree.idsDistinct_node (p : ℕ × ℤ) (l r : NodeTree) :
    NodeTree.IdsDistinct (.node p l r) ↔
      NodeTree.IdsDistinct l ∧ NodeTree.IdsDistinct r ∧ p.1 ∉ NodeTree.ids l ∧
        p.1 ∉ NodeTree.ids r ∧ Disjoint (NodeTree.ids l) (NodeTree.ids r) := Iff.rfl

/-- `topId` of the empty `NodeTree` is `none`. -/
@[simp] public theorem NodeTree.topId_nil : NodeTree.topId .nil = none := rfl

/-- `topId` of `.node p l r` is `some p.1`. -/
@[simp] public theorem NodeTree.topId_node (p : ℕ × ℤ) (l r : NodeTree) :
    NodeTree.topId (.node p l r) = some p.1 := rfl

/-- `internalEdges` of the empty `NodeTree` is `∅`. -/
@[simp] public theorem NodeTree.internalEdges_nil : NodeTree.internalEdges .nil = ∅ := rfl

/-- Structural equation for `internalEdges` on `.node p l r`. -/
public theorem NodeTree.internalEdges_node (p : ℕ × ℤ) (l r : NodeTree) :
    NodeTree.internalEdges (.node p l r) =
      (match l with | .nil => ∅ | .node (vl, _) _ _ => {(p.1, vl)}) ∪
      (match r with | .nil => ∅ | .node (vr, _) _ _ => {(p.1, vr)}) ∪
      NodeTree.internalEdges l ∪ NodeTree.internalEdges r := rfl

/-- `bstEdgePairs` of the empty `NodeTree` is `∅`. -/
@[simp] public theorem bstEdgePairs_nil (g : ℕ) : bstEdgePairs g .nil = ∅ := rfl

/-- Structural equation for `bstEdgePairs` on `.node p l r`. -/
public theorem bstEdgePairs_node (g : ℕ) (p : ℕ × ℤ) (l r : NodeTree) :
    bstEdgePairs g (.node p l r) = insert (g, p.1) (NodeTree.internalEdges (.node p l r)) := rfl

/-- `subtreeAt` on the empty `NodeTree` is `none`. -/
@[simp] public theorem NodeTree.subtreeAt_nil (v : ℕ) : NodeTree.subtreeAt v .nil = none := rfl

/-- Structural equation for `subtreeAt` on `.node p l r`. -/
public theorem NodeTree.subtreeAt_node (v : ℕ) (p : ℕ × ℤ) (l r : NodeTree) :
    NodeTree.subtreeAt v (.node p l r) =
      if p.1 = v then some (.node p l r)
      else (NodeTree.subtreeAt v l).or (NodeTree.subtreeAt v r) := rfl

/-- `subtreeAt` at the top ID returns the tree itself. -/
@[simp] public theorem NodeTree.subtreeAt_node_self (p : ℕ × ℤ) (l r : NodeTree) :
    NodeTree.subtreeAt p.1 (.node p l r) = some (.node p l r) := by
  simp [NodeTree.subtreeAt]

/-- `keyAt` on the empty `NodeTree` is `none`. -/
@[simp] public theorem NodeTree.keyAt_nil (v : ℕ) : NodeTree.keyAt v .nil = none := rfl

/-- `keyAt v nt` equals `some k` whenever `subtreeAt v nt = some (.node (w, k) l r)`. -/
public theorem NodeTree.keyAt_of_subtreeAt_node {v w : ℕ} {k : ℤ} {l r nt : NodeTree}
    (h : NodeTree.subtreeAt v nt = some (.node (w, k) l r)) :
    NodeTree.keyAt v nt = some k := by
  simp [NodeTree.keyAt, h]

/-- `keyAt v nt` equals `none` whenever `subtreeAt v nt = none`. -/
public theorem NodeTree.keyAt_of_subtreeAt_none {v : ℕ} {nt : NodeTree}
    (h : NodeTree.subtreeAt v nt = none) :
    NodeTree.keyAt v nt = none := by
  simp [NodeTree.keyAt, h]

/-- `subHeight v nt` equals `s.height` whenever `subtreeAt v nt = some s`. -/
public theorem NodeTree.subHeight_of_subtreeAt {v : ℕ} {s nt : NodeTree}
    (h : NodeTree.subtreeAt v nt = some s) :
    NodeTree.subHeight v nt = s.height := by
  simp [NodeTree.subHeight, h]

/-- `keys` preserves node count. -/
@[simp]
public theorem NodeTree.keys_numNodes (nt : NodeTree) : (NodeTree.keys nt).numNodes =
    nt.numNodes := by
  induction nt with
  | nil => rfl
  | node _ l r ihl ihr =>
    simp only [NodeTree.keys, BinaryTree.map, BinaryTree.numNodes] at ihl ihr ⊢
    rw [ihl, ihr]

/-- `keys` preserves height. -/
@[simp]
public theorem NodeTree.keys_height (nt : NodeTree) : (NodeTree.keys nt).height = nt.height := by
  induction nt with
  | nil => rfl
  | node _ l r ihl ihr =>
    simp only [NodeTree.keys, BinaryTree.map, BinaryTree.height] at ihl ihr ⊢
    rw [ihl, ihr]

/-- An ID-distinct `NodeTree` has exactly `nt.numNodes` host vertex IDs. -/
public theorem NodeTree.card_ids_eq_numNodes {nt : NodeTree} (h : (NodeTree.IdsDistinct nt)) :
    (NodeTree.ids nt).card = nt.numNodes := by
  induction nt with
  | nil => rfl
  | node p l r ihl ihr =>
    obtain ⟨hl, hr, hnl, hnr, hdisj⟩ := h
    have hnotU : p.1 ∉ (NodeTree.ids l) ∪ (NodeTree.ids r) := by simp [hnl, hnr]
    simp only [NodeTree.ids, Finset.card_insert_of_notMem hnotU,
      Finset.card_union_of_disjoint hdisj, ihl hl, ihr hr, BinaryTree.numNodes]

/-- `topId` of a tree lies in `ids`. -/
public theorem NodeTree.mem_ids_of_topId {nt : NodeTree} {v : ℕ} (h : (NodeTree.topId nt) =
    some v) :
    v ∈ (NodeTree.ids nt) := by
  cases nt with
  | nil => simp [NodeTree.topId] at h
  | node p l r =>
    simp only [NodeTree.topId, Option.some.injEq] at h
    subst h
    simp [NodeTree.ids]

/-- Every internal edge has both endpoints in `(NodeTree.ids nt)`. -/
public theorem NodeTree.mem_ids_of_mem_internalEdges {nt : NodeTree} {u w : ℕ}
    (h : (u, w) ∈ (NodeTree.internalEdges nt)) : u ∈ (NodeTree.ids nt) ∧ w ∈ (NodeTree.ids nt) := by
  induction nt with
  | nil => simp [NodeTree.internalEdges] at h
  | node p l r ihl ihr =>
    simp only [NodeTree.internalEdges, Finset.mem_union] at h
    rcases h with (((hl | hr) | hli) | hri)
    · cases l with
      | nil => simp at hl
      | node pl ll lr =>
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hl
        rcases hl with ⟨rfl, rfl⟩
        simp [NodeTree.ids]
    · cases r with
      | nil => simp at hr
      | node pr rl rr =>
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl⟩
        simp [NodeTree.ids]
    · obtain ⟨hu, hw⟩ := ihl hli
      simp [NodeTree.ids, hu, hw]
    · obtain ⟨hu, hw⟩ := ihr hri
      simp [NodeTree.ids, hu, hw]

/-- No internal edge targets the top vertex of an ID-distinct tree. -/
public theorem NodeTree.not_mem_internalEdges_top {v : ℕ} {k : ℤ} {l r : NodeTree}
    (h : (NodeTree.IdsDistinct (BinaryTree.node (v, k) l r))) (u : ℕ) :
    (u, v) ∉ (NodeTree.internalEdges (BinaryTree.node (v, k) l r)) := by
  obtain ⟨_, _, hnl, hnr, _⟩ := h
  intro hm
  simp only [NodeTree.internalEdges, Finset.mem_union] at hm
  rcases hm with (((hl | hr) | hli) | hri)
  · cases l with
    | nil => simp at hl
    | node pl ll lr =>
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hl
      exact hnl (hl.2 ▸ by simp [NodeTree.ids])
  · cases r with
    | nil => simp at hr
    | node pr rl rr =>
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hr
      exact hnr (hr.2 ▸ by simp [NodeTree.ids])
  · exact hnl (NodeTree.mem_ids_of_mem_internalEdges hli).2
  · exact hnr (NodeTree.mem_ids_of_mem_internalEdges hri).2

/-- Every edge in `bstEdgePairs g nt` has target in `NodeTree.ids nt` and source equal to `g` or in
`(NodeTree.ids nt)`. -/
public theorem mem_bstEdgePairs_endpoints {g : ℕ} {nt : NodeTree} {p c : ℕ}
    (h : (p, c) ∈ bstEdgePairs g nt) : (p = g ∨ p ∈ (NodeTree.ids nt)) ∧ c ∈ (NodeTree.ids nt) := by
  cases nt with
  | nil => simp [bstEdgePairs] at h
  | node q l r =>
    simp only [bstEdgePairs, Finset.mem_insert, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hi
    · exact ⟨Or.inl rfl, by simp [NodeTree.ids]⟩
    · obtain ⟨hp, hc⟩ := NodeTree.mem_ids_of_mem_internalEdges hi
      exact ⟨Or.inr hp, hc⟩

/-- Characterization of outgoing edges from the green node `g` in `bstEdgePairs g nt`. -/
public theorem mem_bstEdgePairs_green_iff {g : ℕ} {nt : NodeTree} (hg : g ∉ (NodeTree.ids nt))
    (c : ℕ) :
    (g, c) ∈ bstEdgePairs g nt ↔ (NodeTree.topId nt) = some c := by
  cases nt with
  | nil => simp [bstEdgePairs, NodeTree.topId]
  | node q l r =>
    simp only [bstEdgePairs, Finset.mem_insert, Prod.mk.injEq, true_and, NodeTree.topId,
      Option.some.injEq]
    constructor
    · rintro (rfl | hi)
      · rfl
      · exact absurd (NodeTree.mem_ids_of_mem_internalEdges hi).1 hg
    · intro h; exact Or.inl h.symm

/-- `subtreeAt v nt` is `none` whenever `v ∉ (NodeTree.ids nt)`. -/
public theorem NodeTree.subtreeAt_eq_none_of_notMem {nt : NodeTree} {v : ℕ}
    (hv : v ∉ (NodeTree.ids nt)) :
    (NodeTree.subtreeAt v nt) = none := by
  induction nt with
  | nil => rfl
  | node p l r ihl ihr =>
    simp only [NodeTree.ids, Finset.mem_insert, Finset.mem_union, not_or] at hv
    obtain ⟨hne, hnl, hnr⟩ := hv
    simp only [NodeTree.subtreeAt, Ne.symm hne, ↓reduceIte, ihl hnl, ihr hnr, Option.or]

/-- `subtreeAt v nt` finds a `.node (v, k) l r` iff `v ∈ (NodeTree.ids nt)`. -/
public theorem NodeTree.exists_subtreeAt_of_mem {nt : NodeTree} {v : ℕ} (hv : v ∈ (NodeTree.ids nt))
    :
    ∃ k l r, (NodeTree.subtreeAt v nt) = some (.node (v, k) l r) := by
  induction nt with
  | nil => simp [NodeTree.ids] at hv
  | node p l r ihl ihr =>
    simp only [NodeTree.ids, Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | hl | hr
    · exact ⟨p.2, l, r, by simp [NodeTree.subtreeAt]⟩
    · by_cases hp : p.1 = v
      · subst hp; exact ⟨p.2, l, r, by simp [NodeTree.subtreeAt]⟩
      · obtain ⟨k, l', r', hsub⟩ := ihl hl
        exact ⟨k, l', r', by simp [NodeTree.subtreeAt, hp, hsub]⟩
    · by_cases hp : p.1 = v
      · subst hp; exact ⟨p.2, l, r, by simp [NodeTree.subtreeAt]⟩
      · cases hls : (NodeTree.subtreeAt v l) with
        | some s =>
          cases s with
          | nil =>
            exfalso
            have hne : ∀ (t : NodeTree), (NodeTree.subtreeAt v t) ≠ some .nil := by
              intro t
              induction t with
              | nil => simp [NodeTree.subtreeAt]
              | node q tl tr il ir =>
                dsimp only [NodeTree.subtreeAt]
                split_ifs
                · simp
                · cases h1 : (NodeTree.subtreeAt v tl) with
                  | some s1 =>
                    simp only [Option.some_or, ne_eq, Option.some.injEq]
                    exact fun h ↦ il (h ▸ h1)
                  | none => simp only [Option.none_or, ne_eq]; exact ir
            exact hne l hls
          | node q l' r' =>
            have hqv : q.1 = v := by
              have aux : ∀ (t : NodeTree) (q' : ℕ × ℤ) (a b : NodeTree),
                  (NodeTree.subtreeAt v t) = some (.node q' a b) → q'.1 = v := by
                intro t
                induction t with
                | nil => intro _ _ _ h; simp [NodeTree.subtreeAt] at h
                | node q0 tl tr il ir =>
                  intro q' a b h
                  dsimp only [NodeTree.subtreeAt] at h
                  split_ifs at h with h0
                  · simp only [Option.some.injEq, BinaryTree.node.injEq] at h
                    exact h.1 ▸ h0
                  · cases h1 : (NodeTree.subtreeAt v tl) with
                    | some s1 =>
                      rw [h1] at h; simp only [Option.or] at h
                      rw [Option.some.injEq] at h
                      exact il q' a b (h ▸ h1)
                    | none =>
                      rw [h1] at h; simp only [Option.or] at h
                      exact ir q' a b h
              exact aux l q l' r' hls
            refine ⟨q.2, l', r', ?_⟩
            simp only [NodeTree.subtreeAt, hp, ↓reduceIte, hls, Option.or]
            exact congrArg some (by rw [← hqv])
        | none =>
          obtain ⟨k, l', r', hsub⟩ := ihr hr
          exact ⟨k, l', r', by simp [NodeTree.subtreeAt, hp, hls, hsub]⟩

/-- Every `some s` returned by `subtreeAt v nt` is `.node (v, k) l r` with `ids s ⊆ ids nt` and
`s.height ≤ nt.height`. -/
public theorem NodeTree.subtreeAt_spec {nt s : NodeTree} {v : ℕ}
    (h : (NodeTree.subtreeAt v nt) = some s) :
    (∃ k l r, s = .node (v, k) l r) ∧ (NodeTree.ids s) ⊆ (NodeTree.ids nt) ∧
      s.height ≤ nt.height := by
  induction nt with
  | nil => simp [NodeTree.subtreeAt] at h
  | node p l r ihl ihr =>
    dsimp only [NodeTree.subtreeAt] at h
    split_ifs at h with hp
    · simp only [Option.some.injEq] at h
      subst h; subst hp
      exact ⟨⟨p.2, l, r, rfl⟩, Finset.Subset.refl _, le_rfl⟩
    · cases h1 : (NodeTree.subtreeAt v l) with
      | some s1 =>
        rw [h1] at h; simp only [Option.or, Option.some.injEq] at h; subst h
        obtain ⟨hnode, hsub, hh⟩ := ihl h1
        refine ⟨hnode, fun x hx ↦ ?_, by dsimp only [BinaryTree.height]; omega⟩
        simp [NodeTree.ids, hsub hx]
      | none =>
        rw [h1] at h; simp only [Option.or] at h
        obtain ⟨hnode, hsub, hh⟩ := ihr h
        refine ⟨hnode, fun x hx ↦ ?_, by dsimp only [BinaryTree.height]; omega⟩
        simp [NodeTree.ids, hsub hx]

/-- `subHeight v nt` never exceeds `nt.height`. -/
public theorem NodeTree.subHeight_le_height (v : ℕ) (nt : NodeTree) :
    (NodeTree.subHeight v nt) ≤ nt.height := by
  dsimp only [NodeTree.subHeight]
  cases h : (NodeTree.subtreeAt v nt) with
  | none => exact Nat.zero_le _
  | some s => exact (NodeTree.subtreeAt_spec h).2.2

/-- Structural equation for `keyAt` on `.node p l r`. -/
public theorem NodeTree.keyAt_node (v : ℕ) (p : ℕ × ℤ) (l r : NodeTree) :
    NodeTree.keyAt v (.node p l r) =
      if p.1 = v then some p.2 else (NodeTree.keyAt v l).or (NodeTree.keyAt v r) := by
  dsimp only [NodeTree.keyAt, NodeTree.subtreeAt]
  split_ifs with h
  · rfl
  · cases hl : NodeTree.subtreeAt v l with
    | none => rfl
    | some s =>
      obtain ⟨k, ls, rs, rfl⟩ := (NodeTree.subtreeAt_spec hl).1
      rfl

/-- Equal subtrees at `v` yield equal `keyAt v` values. -/
public theorem NodeTree.keyAt_eq_of_subtreeAt_eq {v : ℕ} {t₁ t₂ : NodeTree}
    (h : NodeTree.subtreeAt v t₁ = NodeTree.subtreeAt v t₂) :
    NodeTree.keyAt v t₁ = NodeTree.keyAt v t₂ := by
  simp only [NodeTree.keyAt, h]

/-- Every vertex in `(NodeTree.ids nt)` has positive `subHeight`. -/
public theorem NodeTree.subHeight_pos_of_mem {nt : NodeTree} {v : ℕ} (hv : v ∈ (NodeTree.ids nt)) :
    1 ≤ (NodeTree.subHeight v nt) := by
  obtain ⟨k, l, r, hsub⟩ := NodeTree.exists_subtreeAt_of_mem hv
  simp [NodeTree.subHeight, hsub, BinaryTree.height]

/-- At the top vertex of a nonempty tree, `subHeight` equals `nt.height`. -/
public theorem NodeTree.subHeight_top (v : ℕ) (k : ℤ) (l r : NodeTree) :
    NodeTree.subHeight v (BinaryTree.node (v, k) l r) = (BinaryTree.node (v, k) l r).height := by
  simp [NodeTree.subHeight, NodeTree.subtreeAt]

/-- In an ID-distinct tree, moving along any internal edge strictly decreases `subHeight`. -/
public theorem NodeTree.subHeight_lt_of_internalEdge {nt : NodeTree}
    (hnd : (NodeTree.IdsDistinct nt))
    {u w : ℕ} (he : (u, w) ∈ (NodeTree.internalEdges nt)) :
    (NodeTree.subHeight w nt) + 1 ≤ (NodeTree.subHeight u nt) := by
  induction nt with
  | nil => simp [NodeTree.internalEdges] at he
  | node p l r ihl ihr =>
    obtain ⟨hl, hr, hnl, hnr, hdisj⟩ := hnd
    simp only [NodeTree.internalEdges, Finset.mem_union] at he
    rcases he with (((heL | heR) | hli) | hri)
    · cases l with
      | nil => simp at heL
      | node pl ll lr =>
        simp only [Finset.mem_singleton, Prod.mk.injEq] at heL
        rcases heL with ⟨rfl, rfl⟩
        have hne : p.1 ≠ pl.1 := fun h ↦ hnl (h ▸ by simp [NodeTree.ids])
        simp only [NodeTree.subHeight, NodeTree.subtreeAt, ↓reduceIte, hne, Option.or,
          BinaryTree.height]
        omega
    · cases r with
      | nil => simp at heR
      | node pr rl rr =>
        simp only [Finset.mem_singleton, Prod.mk.injEq] at heR
        rcases heR with ⟨rfl, rfl⟩
        have hne : p.1 ≠ pr.1 := fun h ↦ hnr (h ▸ by simp [NodeTree.ids])
        have hnotL : pr.1 ∉ (NodeTree.ids l) :=
          Finset.disjoint_right.mp hdisj (by simp [NodeTree.ids])
        have hnone := NodeTree.subtreeAt_eq_none_of_notMem hnotL
        simp only [NodeTree.subHeight, NodeTree.subtreeAt, ↓reduceIte, hne, hnone, Option.or,
          BinaryTree.height]
        omega
    · obtain ⟨hu, hw⟩ := NodeTree.mem_ids_of_mem_internalEdges hli
      have hpu : p.1 ≠ u := fun h ↦ hnl (h ▸ hu)
      have hpw : p.1 ≠ w := fun h ↦ hnl (h ▸ hw)
      obtain ⟨ku, lu, ru, hsu⟩ := NodeTree.exists_subtreeAt_of_mem hu
      obtain ⟨kw, lw, rw_, hsw⟩ := NodeTree.exists_subtreeAt_of_mem hw
      have ih := ihl hl hli
      simp only [NodeTree.subHeight, NodeTree.subtreeAt, hpu, hpw, ↓reduceIte, hsu, hsw,
        Option.or] at ih ⊢
      exact ih
    · obtain ⟨hu, hw⟩ := NodeTree.mem_ids_of_mem_internalEdges hri
      have hpu : p.1 ≠ u := fun h ↦ hnr (h ▸ hu)
      have hpw : p.1 ≠ w := fun h ↦ hnr (h ▸ hw)
      have hunl : u ∉ (NodeTree.ids l) := Finset.disjoint_right.mp hdisj hu
      have hwnl : w ∉ (NodeTree.ids l) := Finset.disjoint_right.mp hdisj hw
      have hnu := NodeTree.subtreeAt_eq_none_of_notMem hunl
      have hnw := NodeTree.subtreeAt_eq_none_of_notMem hwnl
      have ih := ihr hr hri
      simp only [NodeTree.subHeight, NodeTree.subtreeAt, hpu, hpw, ↓reduceIte, hnu, hnw,
        Option.or] at ih ⊢
      exact ih

/-- Uniqueness of parent in `internalEdges` of an ID-distinct `NodeTree`. -/
public theorem NodeTree.internalEdges_unique_parent {nt : NodeTree}
    (hnd : (NodeTree.IdsDistinct nt))
    {p₁ p₂ c : ℕ} (h₁ : (p₁, c) ∈ (NodeTree.internalEdges nt)) (h₂ : (p₂,
      c) ∈ (NodeTree.internalEdges nt)) :
    p₁ = p₂ := by
  induction nt with
  | nil => simp [NodeTree.internalEdges] at h₁
  | node q l r ihl ihr =>
    obtain ⟨hl, hr, hnl, hnr, hdisj⟩ := hnd
    have hcases : ∀ {p : ℕ}, (p, c) ∈ (NodeTree.internalEdges (BinaryTree.node q l r)) →
        (p = q.1 ∧ (NodeTree.topId l) = some c) ∨ (p = q.1 ∧ (NodeTree.topId r) = some c) ∨
        (p, c) ∈ (NodeTree.internalEdges l) ∨ (p, c) ∈ (NodeTree.internalEdges r) := by
      intro p hp
      simp only [NodeTree.internalEdges, Finset.mem_union] at hp
      rcases hp with (((hL | hR) | hli) | hri)
      · cases l with
        | nil => simp at hL
        | node pl ll lr =>
          simp only [Finset.mem_singleton, Prod.mk.injEq] at hL
          exact Or.inl ⟨hL.1, by simp [NodeTree.topId, hL.2]⟩
      · cases r with
        | nil => simp at hR
        | node pr rl rr =>
          simp only [Finset.mem_singleton, Prod.mk.injEq] at hR
          exact Or.inr (Or.inl ⟨hR.1, by simp [NodeTree.topId, hR.2]⟩)
      · exact Or.inr (Or.inr (Or.inl hli))
      · exact Or.inr (Or.inr (Or.inr hri))
    have hc_not_l_top : ∀ {p : ℕ}, (NodeTree.topId l) = some c →
      (p, c) ∉ (NodeTree.internalEdges l) := by
      intro p htop
      cases l with
      | nil => simp [NodeTree.topId] at htop
      | node pl ll lr =>
        simp only [NodeTree.topId, Option.some.injEq] at htop; subst htop
        exact NodeTree.not_mem_internalEdges_top hl p
    have hc_not_r_top : ∀ {p : ℕ}, (NodeTree.topId r) = some c →
      (p, c) ∉ (NodeTree.internalEdges r) := by
      intro p htop
      cases r with
      | nil => simp [NodeTree.topId] at htop
      | node pr rl rr =>
        simp only [NodeTree.topId, Option.some.injEq] at htop; subst htop
        exact NodeTree.not_mem_internalEdges_top hr p
    rcases hcases h₁ with ⟨rfl, ht1⟩ | ⟨rfl, ht1⟩ | hi1 | hi1 <;>
    rcases hcases h₂ with ⟨h2, ht2⟩ | ⟨h2, ht2⟩ | hi2 | hi2
    · exact h2.symm
    · exact h2.symm
    · exact absurd hi2 (hc_not_l_top ht1)
    · exact absurd (NodeTree.mem_ids_of_mem_internalEdges hi2).2
        (Finset.disjoint_left.mp hdisj (NodeTree.mem_ids_of_topId ht1))
    · exact h2.symm
    · exact h2.symm
    · exact absurd (NodeTree.mem_ids_of_mem_internalEdges hi2).2
        (Finset.disjoint_right.mp hdisj (NodeTree.mem_ids_of_topId ht1))
    · exact absurd hi2 (hc_not_r_top ht1)
    · exact absurd hi1 (hc_not_l_top ht2)
    · exact absurd (NodeTree.mem_ids_of_mem_internalEdges hi1).2
        (Finset.disjoint_right.mp hdisj (NodeTree.mem_ids_of_topId ht2))
    · exact ihl hl hi1 hi2
    · exact absurd (NodeTree.mem_ids_of_mem_internalEdges hi2).2
        (Finset.disjoint_left.mp hdisj (NodeTree.mem_ids_of_mem_internalEdges hi1).2)
    · exact absurd (NodeTree.mem_ids_of_mem_internalEdges hi1).2
        (Finset.disjoint_left.mp hdisj (NodeTree.mem_ids_of_topId ht2))
    · exact absurd hi1 (hc_not_r_top ht2)
    · exact absurd (NodeTree.mem_ids_of_mem_internalEdges hi1).2
        (Finset.disjoint_left.mp hdisj (NodeTree.mem_ids_of_mem_internalEdges hi2).2)
    · exact ihr hr hi1 hi2

/-- Uniqueness of parent in `bstEdgePairs g nt` for an ID-distinct tree. -/
public theorem bstEdgePairs_unique_parent {g : ℕ} {nt : NodeTree} (hnd : (NodeTree.IdsDistinct nt))
    {p₁ p₂ c : ℕ} (h₁ : (p₁, c) ∈ bstEdgePairs g nt) (h₂ : (p₂, c) ∈ bstEdgePairs g nt) :
    p₁ = p₂ := by
  cases nt with
  | nil => simp [bstEdgePairs] at h₁
  | node q l r =>
    simp only [bstEdgePairs, Finset.mem_insert, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | hi1 <;> rcases h₂ with ⟨rfl, hq⟩ | hi2
    · rfl
    · exact absurd hi2 (NodeTree.not_mem_internalEdges_top hnd p₂)
    · subst hq; exact absurd hi1 (NodeTree.not_mem_internalEdges_top hnd p₁)
    · exact NodeTree.internalEdges_unique_parent hnd hi1 hi2

/-- Every vertex `v ∈ (NodeTree.ids nt)` has a parent in `bstEdgePairs g nt`. -/
public theorem bstEdgePairs_exists_parent {g : ℕ} {nt : NodeTree} {v : ℕ}
    (hv : v ∈ (NodeTree.ids nt)) :
    ∃ p, (p, v) ∈ bstEdgePairs g nt := by
  induction nt generalizing g with
  | nil => simp [NodeTree.ids] at hv
  | node q l r ihl ihr =>
    simp only [NodeTree.ids, Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | hl | hr
    · exact ⟨g, by simp [bstEdgePairs]⟩
    · obtain ⟨p, hp⟩ := ihl (g := q.1) hl
      refine ⟨p, ?_⟩
      cases l with
      | nil => simp [bstEdgePairs] at hp
      | node pl ll lr =>
        simp only [bstEdgePairs, Finset.mem_insert, Prod.mk.injEq] at hp ⊢
        right
        rcases hp with ⟨rfl, rfl⟩ | hi
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)
    · obtain ⟨p, hp⟩ := ihr (g := q.1) hr
      refine ⟨p, ?_⟩
      cases r with
      | nil => simp [bstEdgePairs] at hp
      | node pr rl rr =>
        simp only [bstEdgePairs, Finset.mem_insert, Prod.mk.injEq] at hp ⊢
        right
        rcases hp with ⟨rfl, rfl⟩ | hi
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
        · exact Finset.mem_union_right _ hi

/-- Exact characterization of children of `u` in `bstEdgePairs g nt` via `subtreeAt u nt`. -/
public theorem bstEdgePairs_children_of_subtreeAt {g : ℕ} {nt l r : NodeTree} {u : ℕ} {k : ℤ}
    (hnd : (NodeTree.IdsDistinct nt)) (hg : g ∉ (NodeTree.ids nt))
    (hsub : (NodeTree.subtreeAt u nt) = some (.node (u, k) l r)) (w : ℕ) :
    (u, w) ∈ bstEdgePairs g nt ↔ (NodeTree.topId l) = some w ∨ (NodeTree.topId r) = some w := by
  have hu_mem : u ∈ (NodeTree.ids nt) := (NodeTree.subtreeAt_spec hsub).2.1 (by simp [NodeTree.ids])
  have hgu : u ≠ g := fun h ↦ hg (h ▸ hu_mem)
  suffices h : (u, w) ∈ (NodeTree.internalEdges nt) ↔
    (NodeTree.topId l) = some w ∨ (NodeTree.topId r) = some w by
    cases nt with
    | nil => simp [NodeTree.subtreeAt] at hsub
    | node q tl tr =>
      simp only [bstEdgePairs, Finset.mem_insert, Prod.mk.injEq, hgu, false_and, false_or]
      exact h
  clear hg hu_mem hgu
  induction nt with
  | nil => simp [NodeTree.subtreeAt] at hsub
  | node q tl tr ihl ihr =>
    obtain ⟨hl, hr, hnl, hnr, hdisj⟩ := hnd
    dsimp only [NodeTree.subtreeAt] at hsub
    split_ifs at hsub with hqu
    · simp only [Option.some.injEq, BinaryTree.node.injEq] at hsub
      rcases hsub with ⟨_, rfl, rfl⟩
      subst hqu
      simp only [NodeTree.internalEdges, Finset.mem_union]
      constructor
      · rintro (((hL | hR) | hli) | hri)
        · cases tl with
          | nil => simp at hL
          | node pl ll lr =>
            simp only [Finset.mem_singleton, Prod.mk.injEq] at hL
            exact Or.inl (by simp [NodeTree.topId, hL.2])
        · cases tr with
          | nil => simp at hR
          | node pr rl rr =>
            simp only [Finset.mem_singleton, Prod.mk.injEq] at hR
            exact Or.inr (by simp [NodeTree.topId, hR.2])
        · exact absurd (NodeTree.mem_ids_of_mem_internalEdges hli).1 hnl
        · exact absurd (NodeTree.mem_ids_of_mem_internalEdges hri).1 hnr
      · rintro (hL | hR)
        · cases tl with
          | nil => simp [NodeTree.topId] at hL
          | node pl ll lr =>
            simp only [NodeTree.topId, Option.some.injEq] at hL; subst hL
            exact Or.inl (Or.inl (Or.inl (Finset.mem_singleton_self _)))
        · cases tr with
          | nil => simp [NodeTree.topId] at hR
          | node pr rl rr =>
            simp only [NodeTree.topId, Option.some.injEq] at hR; subst hR
            exact Or.inl (Or.inl (Or.inr (Finset.mem_singleton_self _)))
    · cases h1 : (NodeTree.subtreeAt u tl) with
      | some s1 =>
        rw [h1] at hsub; simp only [Option.or, Option.some.injEq] at hsub; subst hsub
        have huL : u ∈ (NodeTree.ids tl) :=
          (NodeTree.subtreeAt_spec h1).2.1 (by simp [NodeTree.ids])
        have huNotR : u ∉ (NodeTree.ids tr) := Finset.disjoint_left.mp hdisj huL
        rw [← ihl hl h1]
        simp only [NodeTree.internalEdges, Finset.mem_union]
        constructor
        · rintro (((hL | hR) | hli) | hri)
          · cases tl with
            | nil => simp at hL
            | node _ _ _ =>
              simp only [Finset.mem_singleton, Prod.mk.injEq] at hL
              exact absurd hL.1.symm hqu
          · cases tr with
            | nil => simp at hR
            | node _ _ _ =>
              simp only [Finset.mem_singleton, Prod.mk.injEq] at hR
              exact absurd hR.1.symm hqu
          · exact hli
          · exact absurd (NodeTree.mem_ids_of_mem_internalEdges hri).1 huNotR
        · intro hli; exact Or.inl (Or.inr hli)
      | none =>
        rw [h1] at hsub; simp only [Option.or] at hsub
        have huR : u ∈ (NodeTree.ids tr) :=
          (NodeTree.subtreeAt_spec hsub).2.1 (by simp [NodeTree.ids])
        have huNotL : u ∉ (NodeTree.ids tl) := Finset.disjoint_right.mp hdisj huR
        rw [← ihr hr hsub]
        simp only [NodeTree.internalEdges, Finset.mem_union]
        constructor
        · rintro (((hL | hR) | hli) | hri)
          · cases tl with
            | nil => simp at hL
            | node _ _ _ =>
              simp only [Finset.mem_singleton, Prod.mk.injEq] at hL
              exact absurd hL.1.symm hqu
          · cases tr with
            | nil => simp at hR
            | node _ _ _ =>
              simp only [Finset.mem_singleton, Prod.mk.injEq] at hR
              exact absurd hR.1.symm hqu
          · exact absurd (NodeTree.mem_ids_of_mem_internalEdges hli).1 huNotL
          · exact hri
        · intro hri; exact Or.inr hri

/-- At most 2 outgoing BST edges leave any vertex `u`. -/
public theorem bstEdgePairs_out_card_le_two {g : ℕ} {nt : NodeTree}
    (hnd : (NodeTree.IdsDistinct nt))
    (hg : g ∉ (NodeTree.ids nt)) (u : ℕ) :
    ((bstEdgePairs g nt).filter (fun p ↦ p.1 = u)).card ≤ 2 := by
  by_cases hu : u ∈ (NodeTree.ids nt)
  · obtain ⟨k, l, r, hsub⟩ := NodeTree.exists_subtreeAt_of_mem hu
    have hsubSet : (bstEdgePairs g nt).filter (fun p ↦ p.1 = u) ⊆
        ((NodeTree.topId l).toFinset.image (fun w ↦ (u,
          w))) ∪ ((NodeTree.topId r).toFinset.image (fun w ↦ (u, w))) := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      rcases p with ⟨p1, p2⟩
      dsimp only at hp
      rcases hp with ⟨hp1, rfl⟩
      rw [bstEdgePairs_children_of_subtreeAt hnd hg hsub] at hp1
      simp only [Finset.mem_union, Finset.mem_image, Option.mem_toFinset, Prod.mk.injEq, true_and]
      rcases hp1 with hL | hR
      · exact Or.inl ⟨p2, hL, rfl⟩
      · exact Or.inr ⟨p2, hR, rfl⟩
    calc ((bstEdgePairs g nt).filter (fun p ↦ p.1 = u)).card
        ≤ (((NodeTree.topId l).toFinset.image (fun w ↦ (u, w))) ∪
            ((NodeTree.topId r).toFinset.image (fun w ↦ (u, w)))).card :=
              Finset.card_le_card hsubSet
      _ ≤ ((NodeTree.topId l).toFinset.image (fun w ↦ (u, w))).card +
            ((NodeTree.topId r).toFinset.image (fun w ↦ (u, w))).card := Finset.card_union_le _ _
      _ ≤ (NodeTree.topId l).toFinset.card + (NodeTree.topId r).toFinset.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 1 + 1 := by
          apply Nat.add_le_add
          · cases (NodeTree.topId l) <;> simp
          · cases (NodeTree.topId r) <;> simp
      _ = 2 := rfl
  · by_cases hug : u = g
    · subst hug
      have hsubSet : (bstEdgePairs u nt).filter (fun p ↦ p.1 = u) ⊆
          (NodeTree.topId nt).toFinset.image (fun w ↦ (u, w)) := by
        intro p hp
        simp only [Finset.mem_filter] at hp
        rcases p with ⟨p1, p2⟩
        dsimp only at hp
        rcases hp with ⟨hp1, rfl⟩
        rw [mem_bstEdgePairs_green_iff hg] at hp1
        simp only [Finset.mem_image, Option.mem_toFinset, Prod.mk.injEq, true_and]
        exact ⟨p2, hp1, rfl⟩
      calc ((bstEdgePairs u nt).filter (fun p ↦ p.1 = u)).card
          ≤ ((NodeTree.topId nt).toFinset.image (fun w ↦ (u, w))).card :=
            Finset.card_le_card hsubSet
        _ ≤ (NodeTree.topId nt).toFinset.card := Finset.card_image_le
        _ ≤ 1 := by cases (NodeTree.topId nt) <;> simp
        _ ≤ 2 := by omega
    · have hempty : (bstEdgePairs g nt).filter (fun p ↦ p.1 = u) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp heq
        rcases p with ⟨p1, p2⟩
        dsimp only at heq
        subst heq
        rcases (mem_bstEdgePairs_endpoints hp).1 with rfl | hmem
        · exact hug rfl
        · exact hu hmem
      simp [hempty]

/-- At most 1 incoming BST edge enters any vertex `v`. -/
public theorem bstEdgePairs_in_card_le_one {g : ℕ} {nt : NodeTree} (hnd : (NodeTree.IdsDistinct nt))
    (v : ℕ) : ((bstEdgePairs g nt).filter (fun p ↦ p.2 = v)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  dsimp only at ha hb
  rcases ha with ⟨ha1, rfl⟩; rcases hb with ⟨hb1, rfl⟩
  exact Prod.ext (bstEdgePairs_unique_parent hnd ha1 hb1) rfl

/-! ### Tree Transformations Corresponding to GP 2 Rules -/

/-- Insert `(w, x)` into `nt` at the unique BST position (no-op if `x` is already present). -/
@[expose] public def NodeTree.insertWithId (w : ℕ) (x : ℤ) : NodeTree → NodeTree
  | .nil => .node (w, x) .nil .nil
  | .node (v, a) l r =>
    if x < a then .node (v, a) (NodeTree.insertWithId w x l) r
    else if a < x then .node (v, a) l (NodeTree.insertWithId w x r)
    else .node (v, a) l r

/-- Inserting into `.nil` yields a singleton `NodeTree`. -/
@[simp] public theorem NodeTree.insertWithId_nil (w : ℕ) (x : ℤ) :
    NodeTree.insertWithId w x .nil = .node (w, x) .nil .nil := rfl

/-- Structural equation for `insertWithId` on `.node p l r`. -/
public theorem NodeTree.insertWithId_node (w : ℕ) (x : ℤ) (p : ℕ × ℤ) (l r : NodeTree) :
    NodeTree.insertWithId w x (.node p l r) =
      if x < p.2 then .node p (NodeTree.insertWithId w x l) r
      else if p.2 < x then .node p l (NodeTree.insertWithId w x r)
      else .node p l r := rfl

/-- `insertWithId` projects under `keys` to `Cslib.DataStructure.SearchTree.insert`. -/
public theorem NodeTree.keys_insertWithId (w : ℕ) (x : ℤ) (nt : NodeTree) :
    NodeTree.keys (NodeTree.insertWithId w x nt) = SearchTree.insert x (NodeTree.keys nt) := by
  induction nt with
  | nil => rfl
  | node p l r ihl ihr =>
    simp only [NodeTree.insertWithId, NodeTree.keys, BinaryTree.map, SearchTree.insert]
      at ihl ihr ⊢
    split_ifs <;> simp only [BinaryTree.map, ihl, ihr]

/-- Vertex IDs of `(NodeTree.insertWithId w x` nt) are a subset of `insert w (NodeTree.ids nt)`. -/
public theorem NodeTree.ids_insertWithId_sub (w : ℕ) (x : ℤ) (nt : NodeTree) :
    NodeTree.ids (NodeTree.insertWithId w x nt) ⊆ insert w (NodeTree.ids nt) := by
  induction nt with
  | nil => simp [NodeTree.insertWithId, NodeTree.ids]
  | node p l r ihl ihr =>
    dsimp only [NodeTree.insertWithId]
    split_ifs
    · intro z hz
      simp only [NodeTree.ids, Finset.mem_insert, Finset.mem_union] at hz ⊢
      rcases hz with rfl | hl | hr
      · exact Or.inr (Or.inl rfl)
      · rcases Finset.mem_insert.mp (ihl hl) with rfl | hl'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl hl'))
      · exact Or.inr (Or.inr (Or.inr hr))
    · intro z hz
      simp only [NodeTree.ids, Finset.mem_insert, Finset.mem_union] at hz ⊢
      rcases hz with rfl | hl | hr
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl hl))
      · rcases Finset.mem_insert.mp (ihr hr) with rfl | hr'
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr hr'))
    · intro z hz; exact Finset.mem_insert_of_mem hz

/-- `insertWithId` preserves `IdsDistinct` whenever `w ∉ (NodeTree.ids nt)`. -/
public theorem NodeTree.idsDistinct_insertWithId {w : ℕ} {x : ℤ} {nt : NodeTree}
    (hnd : (NodeTree.IdsDistinct nt)) (hw : w ∉ (NodeTree.ids nt))
      : NodeTree.IdsDistinct (NodeTree.insertWithId w x nt) := by
  induction nt with
  | nil => simp [NodeTree.insertWithId, NodeTree.IdsDistinct, NodeTree.ids]
  | node p l r ihl ihr =>
    obtain ⟨hl, hr, hnl, hnr, hdisj⟩ := hnd
    simp only [NodeTree.ids, Finset.mem_insert, Finset.mem_union, not_or] at hw
    obtain ⟨hwp, hwl, hwr⟩ := hw
    dsimp only [NodeTree.insertWithId]
    split_ifs
    · refine ⟨ihl hl hwl, hr, ?_, hnr, ?_⟩
      · intro hmem
        rcases Finset.mem_insert.mp (NodeTree.ids_insertWithId_sub w x l hmem) with heq | hl'
        · exact hwp heq.symm
        · exact hnl hl'
      · rw [Finset.disjoint_left]
        intro z hz hzr
        rcases Finset.mem_insert.mp (NodeTree.ids_insertWithId_sub w x l hz) with rfl | hl'
        · exact hwr hzr
        · exact Finset.disjoint_left.mp hdisj hl' hzr
    · refine ⟨hl, ihr hr hwr, hnl, ?_, ?_⟩
      · intro hmem
        rcases Finset.mem_insert.mp (NodeTree.ids_insertWithId_sub w x r hmem) with heq | hr'
        · exact hwp heq.symm
        · exact hnr hr'
      · rw [Finset.disjoint_right]
        intro z hz hzl
        rcases Finset.mem_insert.mp (NodeTree.ids_insertWithId_sub w x r hz) with rfl | hr'
        · exact hwl hzl
        · exact Finset.disjoint_right.mp hdisj hr' hzl
    · exact ⟨hl, hr, hnl, hnr, hdisj⟩

/-- Remove vertex `u` from `nt` when `u` has at most one child (leaf or one-child node). -/
@[expose] public def NodeTree.removeNode (u : ℕ) : NodeTree → NodeTree
  | .nil => .nil
  | .node (v, k) l r =>
    if v = u then
      match l, r with
      | .nil, r => r
      | l, .nil => l
      | l, r => .node (v, k) l r
    else .node (v, k) (NodeTree.removeNode u l) (NodeTree.removeNode u r)

/-- Removing from `.nil` returns `.nil`. -/
@[simp] public theorem NodeTree.removeNode_nil (u : ℕ) : NodeTree.removeNode u .nil = .nil := rfl

/-- Structural equation for `removeNode` on `.node p l r`. -/
public theorem NodeTree.removeNode_node (u : ℕ) (p : ℕ × ℤ) (l r : NodeTree) :
    NodeTree.removeNode u (.node p l r) =
      if p.1 = u then
        match l, r with
        | .nil, r => r
        | l, .nil => l
        | l, r => .node p l r
      else .node p (NodeTree.removeNode u l) (NodeTree.removeNode u r) := rfl

/-- `removeNode u` leaves `nt` unchanged when `u ∉ (NodeTree.ids nt)`. -/
public theorem NodeTree.removeNode_eq_self_of_notMem {nt : NodeTree} {u : ℕ}
    (hu : u ∉ (NodeTree.ids nt)) :
    (NodeTree.removeNode u nt) = nt := by
  induction nt with
  | nil => rfl
  | node p l r ihl ihr =>
    simp only [NodeTree.ids, Finset.mem_insert, Finset.mem_union, not_or] at hu
    obtain ⟨hne, hnl, hnr⟩ := hu
    simp only [NodeTree.removeNode, Ne.symm hne, ↓reduceIte, ihl hnl, ihr hnr]

/-- Swap the `(id, key)` payload of node `u` with `(m, km)` and node `m` with `(u, ku)` across
all positions of `nt`, matching the exact edge-rewiring effect of `swap1`–`swap6`. -/
@[expose] public def NodeTree.swapNodes (u : ℕ) (ku : ℤ) (m : ℕ) (km : ℤ) :
    NodeTree → NodeTree :=
  BinaryTree.map (fun p ↦ if p.1 = u then (m, km) else if p.1 = m then (u, ku) else p)

/-- `swapNodes` on `.nil` returns `.nil`. -/
@[simp] public theorem NodeTree.swapNodes_nil (u : ℕ) (ku : ℤ) (m : ℕ) (km : ℤ) :
    NodeTree.swapNodes u ku m km .nil = .nil := rfl

/-- Structural equation for `swapNodes` on `.node p l r`. -/
public theorem NodeTree.swapNodes_node (u : ℕ) (ku : ℤ) (m : ℕ) (km : ℤ)
    (p : ℕ × ℤ) (l r : NodeTree) :
    NodeTree.swapNodes u ku m km (.node p l r) =
      .node (if p.1 = u then (m, km) else if p.1 = m then (u, ku) else p)
        (NodeTree.swapNodes u ku m km l) (NodeTree.swapNodes u ku m km r) := rfl

private theorem swapNodes_fst_eq (u : ℕ) (ku : ℤ) (m : ℕ) (km : ℤ) (p : ℕ × ℤ) :
    (if p.1 = u then (m, km) else if p.1 = m then (u, ku) else p).1 = Equiv.swap u m p.1 := by
  by_cases h1 : p.1 = u
  · subst h1; simp [Equiv.swap_apply_left]
  · by_cases h2 : p.1 = m
    · subst h2; simp [h1, Equiv.swap_apply_right]
    · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- `swapNodes` maps `(NodeTree.ids nt)` by `Equiv.swap u m`. -/
public theorem NodeTree.ids_swapNodes (u : ℕ) (ku : ℤ) (m : ℕ) (km : ℤ) (nt : NodeTree) :
    NodeTree.ids (NodeTree.swapNodes u ku m km nt) = (NodeTree.ids nt).image (Equiv.swap u m) := by
  induction nt with
  | nil => simp [NodeTree.swapNodes, BinaryTree.map, NodeTree.ids]
  | node p l r ihl ihr =>
    simp only [NodeTree.swapNodes, BinaryTree.map, NodeTree.ids, Finset.image_insert,
      Finset.image_union] at ihl ihr ⊢
    rw [swapNodes_fst_eq, ihl, ihr]

/-- When `u, m ∈ NodeTree.ids nt`, `swapNodes` preserves the exact set of vertex IDs. -/
public theorem NodeTree.ids_swapNodes_eq {u m : ℕ} {ku km : ℤ} {nt : NodeTree}
    (hu : u ∈ (NodeTree.ids nt)) (hm : m ∈ (NodeTree.ids nt))
      : NodeTree.ids (NodeTree.swapNodes u ku m km nt) = (NodeTree.ids nt) := by
  rw [NodeTree.ids_swapNodes]
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases h1 : y = u
    · subst h1; simpa [Equiv.swap_apply_left] using hm
    · by_cases h2 : y = m
      · subst h2; simpa [Equiv.swap_apply_right] using hu
      · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hy
  · intro hx
    refine ⟨Equiv.swap u m x, ?_, Equiv.swap_apply_self u m x⟩
    by_cases h1 : x = u
    · subst h1; simpa [Equiv.swap_apply_left] using hm
    · by_cases h2 : x = m
      · subst h2; simpa [Equiv.swap_apply_right] using hu
      · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hx

/-- `swapNodes` preserves `IdsDistinct`. -/
public theorem NodeTree.idsDistinct_swapNodes {u m : ℕ} {ku km : ℤ} {nt : NodeTree}
    (hnd : (NodeTree.IdsDistinct nt)) : NodeTree.IdsDistinct (NodeTree.swapNodes u ku m km nt) := by
  induction nt with
  | nil => exact trivial
  | node p l r ihl ihr =>
    obtain ⟨hl, hr, hnl, hnr, hdisj⟩ := hnd
    have hsw : ∀ (s : Finset ℕ) (x : ℕ), x ∉ s →
        Equiv.swap u m x ∉ s.image (Equiv.swap u m) := by
      intro s x hx hm
      rcases Finset.mem_image.mp hm with ⟨y, hy, heq⟩
      exact hx ((Equiv.swap u m).injective heq ▸ hy)
    change (NodeTree.IdsDistinct (NodeTree.swapNodes u ku m km l)) ∧
      (NodeTree.IdsDistinct (NodeTree.swapNodes u ku m km r)) ∧
      (if p.1 = u then (m, km) else if p.1 = m then (u, ku) else p).1 ∉
        NodeTree.ids (NodeTree.swapNodes u ku m km l) ∧
      (if p.1 = u then (m, km) else if p.1 = m then (u, ku) else p).1 ∉
        NodeTree.ids (NodeTree.swapNodes u ku m km r) ∧
      Disjoint (NodeTree.ids (NodeTree.swapNodes u ku m km l))
        (NodeTree.ids (NodeTree.swapNodes u ku m km r))
    refine ⟨ihl hl, ihr hr, ?_, ?_, ?_⟩
    · rw [swapNodes_fst_eq, NodeTree.ids_swapNodes]; exact hsw (NodeTree.ids l) p.1 hnl
    · rw [swapNodes_fst_eq, NodeTree.ids_swapNodes]; exact hsw (NodeTree.ids r) p.1 hnr
    · rw [NodeTree.ids_swapNodes, NodeTree.ids_swapNodes, Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨y, hy, heq⟩
      exact Finset.disjoint_left.mp hdisj hx ((Equiv.swap u m).injective heq ▸ hy)

/-- `swapNodes` transforms `internalEdges` by applying `Equiv.swap u m` to both endpoints. -/
public theorem NodeTree.internalEdges_swapNodes (u : ℕ) (ku : ℤ) (m : ℕ) (km : ℤ)
    (nt : NodeTree) :
    NodeTree.internalEdges (NodeTree.swapNodes u ku m km nt) =
      (NodeTree.internalEdges nt).image (Prod.map (Equiv.swap u m) (Equiv.swap u m)) := by
  induction nt with
  | nil => simp [NodeTree.swapNodes, BinaryTree.map, NodeTree.internalEdges]
  | node p l r ihl ihr =>
    simp only [NodeTree.swapNodes, BinaryTree.map, NodeTree.internalEdges, Finset.image_union]
      at ihl ihr ⊢
    rw [ihl, ihr]
    have hlEdge : (match BinaryTree.map
        (fun p ↦ if p.1 = u then (m, km) else if p.1 = m then (u, ku) else p) l with
        | .nil => (∅ : Finset (ℕ × ℕ))
        | .node (vl, _) _ _ =>
          {((if p.1 = u then (m, km) else if p.1 = m then (u, ku) else p).1, vl)}) =
        (match l with | .nil => (∅ : Finset (ℕ × ℕ)) | .node (vl, _) _ _ => {(p.1, vl)}).image
          (Prod.map (Equiv.swap u m) (Equiv.swap u m)) := by
      cases l with
      | nil => simp [BinaryTree.map]
      | node pl ll lr =>
        simp only [BinaryTree.map, Finset.image_singleton, Prod.map_apply]
        congr 1; exact Prod.ext (swapNodes_fst_eq u ku m km p) (swapNodes_fst_eq u ku m km pl)
    have hrEdge : (match BinaryTree.map
        (fun p ↦ if p.1 = u then (m, km) else if p.1 = m then (u, ku) else p) r with
        | .nil => (∅ : Finset (ℕ × ℕ))
        | .node (vr, _) _ _ =>
          {((if p.1 = u then (m, km) else if p.1 = m then (u, ku) else p).1, vr)}) =
        (match r with | .nil => (∅ : Finset (ℕ × ℕ)) | .node (vr, _) _ _ => {(p.1, vr)}).image
          (Prod.map (Equiv.swap u m) (Equiv.swap u m)) := by
      cases r with
      | nil => simp [BinaryTree.map]
      | node pr rl rr =>
        simp only [BinaryTree.map, Finset.image_singleton, Prod.map_apply]
        congr 1; exact Prod.ext (swapNodes_fst_eq u ku m km p) (swapNodes_fst_eq u ku m km pr)
    rw [hlEdge, hrEdge]

/-- Unified edge-rewiring characterization of all six `swap1`–`swap6` rules:
when `g ≠ u` and `g ≠ m`, `bstEdgePairs g ((NodeTree.swapNodes u ku m km)` nt) is the exact image of
`bstEdgePairs g nt` under `Prod.map (Equiv.swap u m) (Equiv.swap u m)`. -/
public theorem NodeTree.bstEdgePairs_swapNodes {g u m : ℕ} {ku km : ℤ} {nt : NodeTree}
    (hgu : g ≠ u) (hgm : g ≠ m) :
    bstEdgePairs g ((NodeTree.swapNodes u ku m km) nt) =
      (bstEdgePairs g nt).image (Prod.map (Equiv.swap u m) (Equiv.swap u m)) := by
  cases nt with
  | nil => simp [NodeTree.swapNodes, BinaryTree.map, bstEdgePairs]
  | node p l r =>
    simp only [NodeTree.swapNodes, BinaryTree.map, bstEdgePairs, Finset.image_insert,
      Prod.map_apply]
    have hgsw : Equiv.swap u m g = g := Equiv.swap_apply_of_ne_of_ne hgu hgm
    rw [hgsw, ← NodeTree.internalEdges_swapNodes u ku m km (.node p l r)]
    congr 1
    exact Prod.ext rfl (swapNodes_fst_eq u ku m km p)

/-- Rightmost node `(m, km)` of a nonempty `NodeTree` (exact counterpart of `go_right2!`). -/
@[expose] public def NodeTree.rightmost (p : ℕ × ℤ) : NodeTree → ℕ × ℤ
  | .nil => p
  | .node q _ rr => NodeTree.rightmost q rr

/-- Base case of `rightmost` when the right subtree is empty. -/
@[simp] public theorem NodeTree.rightmost_nil (p : ℕ × ℤ) : NodeTree.rightmost p .nil = p := rfl

/-- Recursive step of `rightmost` when the right subtree is nonempty. -/
@[simp] public theorem NodeTree.rightmost_node (p q : ℕ × ℤ) (rl rr : NodeTree) :
    NodeTree.rightmost p (.node q rl rr) = NodeTree.rightmost q rr := rfl

/-- The rightmost node of `.node p l r` has key equal to `(splitMax p.2 l.keys r.keys).1`,
belongs to `ids`, and has empty right subtree. -/
public theorem NodeTree.rightmost_spec (p : ℕ × ℤ) (l r : NodeTree)
    (hnd : NodeTree.IdsDistinct (.node p l r)) :
    let m := NodeTree.rightmost p r
    m.1 ∈ NodeTree.ids (.node p l r) ∧
    m.2 = (splitMax p.2 (NodeTree.keys l) (NodeTree.keys r)).1 ∧
    ∃ lm, NodeTree.subtreeAt m.1 (.node p l r) = some (.node m lm .nil) := by
  induction r generalizing p l with
  | nil =>
    refine ⟨by simp [NodeTree.rightmost, NodeTree.ids], rfl, l, ?_⟩
    simp [NodeTree.rightmost, NodeTree.subtreeAt]
  | node q rl rr _ ihr =>
    obtain ⟨hl, hr, hnl, hnr, hdisj⟩ := hnd
    obtain ⟨hmem, hkey, lm, hsub⟩ := ihr q rl hr
    have hm_ne_p : (NodeTree.rightmost q rr).1 ≠ p.1 := fun h ↦ hnr (h ▸ hmem)
    have hm_not_l : (NodeTree.rightmost q rr).1 ∉ NodeTree.ids l :=
      Finset.disjoint_right.mp hdisj hmem
    refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem), ?_, lm, ?_⟩
    · simp only [NodeTree.rightmost, NodeTree.keys, BinaryTree.map, splitMax_node]
      exact hkey
    · simp only [NodeTree.rightmost, NodeTree.subtreeAt, Ne.symm hm_ne_p, ↓reduceIte,
        NodeTree.subtreeAt_eq_none_of_notMem hm_not_l, Option.or]
      exact hsub

private theorem swapNodes_eq_self_of_notMem {t : NodeTree} {u m : ℕ} {ku km : ℤ}
    (hu : u ∉ NodeTree.ids t) (hm : m ∉ NodeTree.ids t) :
    NodeTree.swapNodes u ku m km t = t := by
  induction t with
  | nil => rfl
  | node x a b ia ib =>
    simp only [NodeTree.ids, Finset.mem_insert, Finset.mem_union, not_or] at hu hm
    simp only [NodeTree.swapNodes, BinaryTree.map, Ne.symm hu.1, Ne.symm hm.1, ↓reduceIte]
    congr 1
    · exact ia hu.2.1 hm.2.1
    · exact ib hu.2.2 hm.2.2

/-- Every subtree of an ID-distinct tree is ID-distinct. -/
public theorem NodeTree.idsDistinct_of_subtreeAt {t s : NodeTree} {u : ℕ}
    (hnd : NodeTree.IdsDistinct t) (ht : NodeTree.subtreeAt u t = some s) :
    NodeTree.IdsDistinct s := by
  induction t generalizing s with
  | nil => simp [NodeTree.subtreeAt] at ht
  | node x a b ia ib =>
    dsimp only [NodeTree.subtreeAt] at ht
    split_ifs at ht
    · simp only [Option.some.injEq] at ht; subst ht; exact hnd
    · cases ha : NodeTree.subtreeAt u a with
      | some sa =>
        rw [ha] at ht; simp only [Option.or, Option.some.injEq] at ht; subst ht
        exact ia hnd.1 ha
      | none =>
        rw [ha] at ht; simp only [Option.or] at ht
        exact ib hnd.2.1 ht

/-- If `subtreeAt u t = some (.node (u, k) l r)`, then `k` is in `elements (keys t)`. -/
public theorem NodeTree.key_mem_elements_of_subtreeAt {t l r : NodeTree} {u : ℕ} {k : ℤ}
    (ht : NodeTree.subtreeAt u t = some (.node (u, k) l r)) :
    k ∈ SearchTree.elements (NodeTree.keys t) := by
  induction t with
  | nil => simp [NodeTree.subtreeAt] at ht
  | node x a b ia ib =>
    dsimp only [NodeTree.subtreeAt] at ht
    split_ifs at ht with hx
    · simp only [Option.some.injEq, BinaryTree.node.injEq] at ht
      have hxk : x.2 = k := congrArg Prod.snd ht.1
      simp [NodeTree.keys, BinaryTree.map, SearchTree.elements, hxk]
    · cases ha : NodeTree.subtreeAt u a with
      | some sa =>
        rw [ha] at ht; simp only [Option.or, Option.some.injEq] at ht; subst ht
        have hm := ia ha
        simp only [NodeTree.keys, BinaryTree.map, SearchTree.elements] at hm ⊢
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hm)
      | none =>
        rw [ha] at ht; simp only [Option.or] at ht
        have hm := ib ht
        simp only [NodeTree.keys, BinaryTree.map, SearchTree.elements] at hm ⊢
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hm)

/-- Removing the swapped rightmost node from `l` produces the exact remaining key tree of
`splitMax`. -/
public theorem NodeTree.keys_removeNode_swapNodes_rightmost {u : ℕ} {ku : ℤ}
    {p : ℕ × ℤ} {l r : NodeTree}
    (hnd : NodeTree.IdsDistinct (.node p l r))
    (hu : u ∉ NodeTree.ids (.node p l r)) :
    let m := NodeTree.rightmost p r
    NodeTree.keys
      (NodeTree.removeNode u (NodeTree.swapNodes u ku m.1 m.2 (.node p l r))) =
      (splitMax p.2 (NodeTree.keys l) (NodeTree.keys r)).2 := by
  induction r generalizing p l with
  | nil =>
    simp only [NodeTree.ids, Finset.mem_insert, Finset.mem_union, not_or] at hu
    obtain ⟨hup, hul, _⟩ := hu
    have hswapL : NodeTree.swapNodes u ku p.1 p.2 l = l :=
      swapNodes_eq_self_of_notMem hul hnd.2.2.1
    change NodeTree.keys (NodeTree.removeNode u
      (.node (if p.1 = u then (p.1, p.2) else if p.1 = p.1 then (u, ku) else p)
        (NodeTree.swapNodes u ku p.1 p.2 l) .nil)) = NodeTree.keys l
    rw [hswapL]
    simp only [Ne.symm hup, ↓reduceIte, NodeTree.removeNode]
    cases l <;> rfl
  | node q rl rr _ ihr =>
    obtain ⟨hl, hr, hnl, hnr, hdisj⟩ := hnd
    have hu' := hu
    simp only [NodeTree.ids, Finset.mem_insert, Finset.mem_union, not_or] at hu'
    obtain ⟨hup, hul, hur_parts⟩ := hu'
    have hur : u ∉ NodeTree.ids (.node q rl rr) := by
      simp only [NodeTree.ids, Finset.mem_insert, Finset.mem_union, not_or]
      exact hur_parts
    have hms := NodeTree.rightmost_spec q rl rr hr
    set m := NodeTree.rightmost q rr
    have hmp : p.1 ≠ m.1 := fun h ↦ hnr (h ▸ hms.1)
    have hml : m.1 ∉ NodeTree.ids l := Finset.disjoint_right.mp hdisj hms.1
    have hswapL : NodeTree.swapNodes u ku m.1 m.2 l = l := swapNodes_eq_self_of_notMem hul hml
    have hremL : NodeTree.removeNode u l = l := NodeTree.removeNode_eq_self_of_notMem hul
    have ih := ihr hr hur
    change NodeTree.keys (NodeTree.removeNode u
      (.node (if p.1 = u then (m.1, m.2) else if p.1 = m.1 then (u, ku) else p)
        (NodeTree.swapNodes u ku m.1 m.2 l)
        (NodeTree.swapNodes u ku m.1 m.2 (.node q rl rr)))) =
      .node p.2 (NodeTree.keys l) (splitMax q.2 (NodeTree.keys rl) (NodeTree.keys rr)).2
    rw [hswapL]
    simp only [Ne.symm hup, hmp, ↓reduceIte, NodeTree.removeNode, hremL, NodeTree.keys,
      BinaryTree.map]
    congr 1

/-- Master algebraic theorem for Case 3 deletion:
if `nt` is ID-distinct and `SearchTree.Ordered (NodeTree.keys nt)`, vertex `u` has key `ku` with
two nonempty children `l = .node pl ll lr` and `r = .node pr rl rr`, and `m = rightmost pl lr`
(LKCLS), then swapping `(u, m)` and removing `u` yields a tree whose keys equal
`eraseLeftMax ku (NodeTree.keys nt)`. -/
public theorem NodeTree.keys_removeNode_swapNodes_eq_eraseLeftMax
    {nt : NodeTree} (hnd : NodeTree.IdsDistinct nt) (ho : SearchTree.Ordered (NodeTree.keys nt))
    {u : ℕ} {ku : ℤ} {pl pr : ℕ × ℤ} {ll lr rl rr : NodeTree}
    (hsub : NodeTree.subtreeAt u nt = some (.node (u, ku) (.node pl ll lr) (.node pr rl rr))) :
    let m := NodeTree.rightmost pl lr
    NodeTree.keys (NodeTree.removeNode u (NodeTree.swapNodes u ku m.1 m.2 nt)) =
      eraseLeftMax ku (NodeTree.keys nt) := by
  induction nt with
  | nil => simp [NodeTree.subtreeAt] at hsub
  | node q tl tr ihl ihr =>
    obtain ⟨hndl, hndr, hnl, hnr, hdisj⟩ := hnd
    obtain ⟨hol, hor, hla, har⟩ := ho
    dsimp only [NodeTree.subtreeAt] at hsub
    split_ifs at hsub with hqu
    · simp only [Option.some.injEq, BinaryTree.node.injEq] at hsub
      rcases hsub with ⟨hqeq, rfl, rfl⟩
      subst hqu
      have hq2 : q.2 = ku := congrArg Prod.snd hqeq
      subst hq2
      have hms := NodeTree.rightmost_spec pl ll lr hndl
      set m := NodeTree.rightmost pl lr
      have hmu : m.1 ≠ q.1 := fun h ↦ hnl (h ▸ hms.1)
      have hmr : m.1 ∉ NodeTree.ids (.node pr rl rr) := Finset.disjoint_left.mp hdisj hms.1
      have hswapR : NodeTree.swapNodes q.1 q.2 m.1 m.2 (.node pr rl rr) = .node pr rl rr :=
        swapNodes_eq_self_of_notMem hnr hmr
      have hremR : NodeTree.removeNode q.1 (.node pr rl rr) = .node pr rl rr :=
        NodeTree.removeNode_eq_self_of_notMem hnr
      have hleft := NodeTree.keys_removeNode_swapNodes_rightmost (u := q.1) (ku := q.2) hndl hnl
      change NodeTree.keys (NodeTree.removeNode q.1
        (.node (if q.1 = q.1 then (m.1, m.2) else if q.1 = m.1 then (q.1, q.2) else q)
          (NodeTree.swapNodes q.1 q.2 m.1 m.2 (.node pl ll lr))
          (NodeTree.swapNodes q.1 q.2 m.1 m.2 (.node pr rl rr)))) =
        eraseLeftMax q.2 (.node q.2 (NodeTree.keys (.node pl ll lr))
          (NodeTree.keys (.node pr rl rr)))
      rw [hswapR]
      simp only [↓reduceIte]
      change NodeTree.keys
        (if m.1 = q.1 then _ else .node (m.1, m.2)
          (NodeTree.removeNode q.1 (NodeTree.swapNodes q.1 q.2 m.1 m.2 (.node pl ll lr)))
          (NodeTree.removeNode q.1 (.node pr rl rr))) =
        eraseLeftMax q.2 (.node q.2 (NodeTree.keys (.node pl ll lr))
          (NodeTree.keys (.node pr rl rr)))
      simp only [hmu, ↓reduceIte]
      rw [hremR]
      simp only [NodeTree.keys, BinaryTree.map, eraseLeftMax_node, lt_irrefl, ↓reduceIte]
      have hleft' : BinaryTree.map Prod.snd
          (NodeTree.removeNode q.1 (NodeTree.swapNodes q.1 q.2 m.1 m.2 (.node pl ll lr))) =
          (splitMax pl.2 (BinaryTree.map Prod.snd ll) (BinaryTree.map Prod.snd lr)).2 := hleft
      rw [hleft', hms.2.1]
      rfl
    · cases h1 : NodeTree.subtreeAt u tl with
      | some s1 =>
        rw [h1] at hsub; simp only [Option.or, Option.some.injEq] at hsub; subst hsub
        have hsp := NodeTree.subtreeAt_spec h1
        have huL : u ∈ NodeTree.ids tl := hsp.2.1 (by simp [NodeTree.ids])
        have hku_mem : ku ∈ SearchTree.elements (NodeTree.keys tl) :=
          NodeTree.key_mem_elements_of_subtreeAt h1
        have hku_lt : ku < q.2 := hla ku hku_mem
        have hndSub : NodeTree.IdsDistinct (.node pl ll lr) :=
          (NodeTree.idsDistinct_of_subtreeAt hndl h1).1
        have hms := NodeTree.rightmost_spec pl ll lr hndSub
        set m := NodeTree.rightmost pl lr
        have hmL : m.1 ∈ NodeTree.ids tl := hsp.2.1 (by
          change m.1 ∈ insert u (NodeTree.ids (.node pl ll lr) ∪ NodeTree.ids (.node pr rl rr))
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hms.1))
        have hmq : q.1 ≠ m.1 := fun h ↦ hnl (h ▸ hmL)
        have huNotR : u ∉ NodeTree.ids tr := Finset.disjoint_left.mp hdisj huL
        have hmNotR : m.1 ∉ NodeTree.ids tr := Finset.disjoint_left.mp hdisj hmL
        have hswapR : NodeTree.swapNodes u ku m.1 m.2 tr = tr :=
          swapNodes_eq_self_of_notMem huNotR hmNotR
        have hremR : NodeTree.removeNode u tr = tr :=
          NodeTree.removeNode_eq_self_of_notMem huNotR
        have ih := ihl hndl hol h1
        change NodeTree.keys (NodeTree.removeNode u
          (.node (if q.1 = u then (m.1, m.2) else if q.1 = m.1 then (u, ku) else q)
            (NodeTree.swapNodes u ku m.1 m.2 tl)
            (NodeTree.swapNodes u ku m.1 m.2 tr))) =
          eraseLeftMax ku (.node q.2 (NodeTree.keys tl) (NodeTree.keys tr))
        rw [hswapR]
        simp only [hqu, hmq, ↓reduceIte, NodeTree.removeNode, hremR, NodeTree.keys,
          BinaryTree.map, eraseLeftMax_node, hku_lt]
        exact congrArg₂ (BinaryTree.node q.2) ih rfl
      | none =>
        rw [h1] at hsub; simp only [Option.or] at hsub
        have hsp := NodeTree.subtreeAt_spec hsub
        have huR : u ∈ NodeTree.ids tr := hsp.2.1 (by simp [NodeTree.ids])
        have hku_mem : ku ∈ SearchTree.elements (NodeTree.keys tr) :=
          NodeTree.key_mem_elements_of_subtreeAt hsub
        have hku_gt : q.2 < ku := har ku hku_mem
        have hndSub : NodeTree.IdsDistinct (.node pl ll lr) :=
          (NodeTree.idsDistinct_of_subtreeAt hndr hsub).1
        have hms := NodeTree.rightmost_spec pl ll lr hndSub
        set m := NodeTree.rightmost pl lr
        have hmR : m.1 ∈ NodeTree.ids tr := hsp.2.1 (by
          change m.1 ∈ insert u (NodeTree.ids (.node pl ll lr) ∪ NodeTree.ids (.node pr rl rr))
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hms.1))
        have hmq : q.1 ≠ m.1 := fun h ↦ hnr (h ▸ hmR)
        have huNotL : u ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj huR
        have hmNotL : m.1 ∉ NodeTree.ids tl := Finset.disjoint_right.mp hdisj hmR
        have hswapL : NodeTree.swapNodes u ku m.1 m.2 tl = tl :=
          swapNodes_eq_self_of_notMem huNotL hmNotL
        have hremL : NodeTree.removeNode u tl = tl :=
          NodeTree.removeNode_eq_self_of_notMem huNotL
        have ih := ihr hndr hor hsub
        have hnotlt : ¬ ku < q.2 := not_lt.mpr (le_of_lt hku_gt)
        change NodeTree.keys (NodeTree.removeNode u
          (.node (if q.1 = u then (m.1, m.2) else if q.1 = m.1 then (u, ku) else q)
            (NodeTree.swapNodes u ku m.1 m.2 tl)
            (NodeTree.swapNodes u ku m.1 m.2 tr))) =
          eraseLeftMax ku (.node q.2 (NodeTree.keys tl) (NodeTree.keys tr))
        rw [hswapL]
        simp only [hqu, hmq, ↓reduceIte, NodeTree.removeNode, hremL, NodeTree.keys,
          BinaryTree.map, eraseLeftMax_node, hnotlt, hku_gt]
        exact congrArg₂ (BinaryTree.node q.2) rfl ih

end Papers.arxiv_2601_03897

end
