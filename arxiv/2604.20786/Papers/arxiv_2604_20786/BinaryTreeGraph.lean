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

public import Mathlib.Data.Tree.Basic
public import Papers.arxiv_2604_20786.Defs

import Mathlib.Data.List.Nodup

/-!
# Graph Realization of Label-Distinct `BinaryTree`s

This module bridges Mathlib's inductive `BinaryTree α` (used both for binary search trees in
Section 2 via `Cslib.DataStructure.SearchTree` and for the binary trees constructed by
`Bracket Builder` and `Tournament Runner` in Sections 4–5 of `arXiv:2604.20786`) with
Mathlib's `SimpleGraph` API (`IsTree`, `dist`, `degree`, `IsBinaryTree`, `IsRootedBinaryTree`).

## Main definitions

* `Papers.arxiv_2604_20786.btNodes`: preorder list of node labels of a `BinaryTree α`.
* `Papers.arxiv_2604_20786.btNodup`: distinctness predicate `(btNodes t).Nodup`.
* `Papers.arxiv_2604_20786.btRoot?`: root label of a `BinaryTree α`.
* `Papers.arxiv_2604_20786.btParentChild`: parent-child edge relation in a `BinaryTree α`.
* `Papers.arxiv_2604_20786.btIsAnc`: ancestor relation in a `BinaryTree α`.
* `Papers.arxiv_2604_20786.btDepth`: root-to-node depth in a `BinaryTree α`.
* `Papers.arxiv_2604_20786.btGraph`: undirected `SimpleGraph α` induced by a `BinaryTree α`.
* `Papers.arxiv_2604_20786.btSubgraph`: induced `SimpleGraph` on `{x : α // x ∈ btNodes t}`.

## Main results

* `Papers.arxiv_2604_20786.btSubgraph_isTree`: every nonempty label-distinct `BinaryTree`
  induces a `SimpleGraph.IsTree`.
* `Papers.arxiv_2604_20786.btSubgraph_isRootedBinaryTree`,
  `Papers.arxiv_2604_20786.btSubgraph_isBinaryTree`: the induced tree is a rooted binary tree
  (and hence a binary tree of maximum degree `≤ 3`).
* `Papers.arxiv_2604_20786.btSubgraph_dist_root`,
  `Papers.arxiv_2604_20786.btSubgraph_dist_of_btIsAnc`: exact root depth and ancestor-descendant
  distance formula `dist(x, y) = depth(y) - depth(x)`.
* `Papers.arxiv_2604_20786.btGraph_isTree`,
  `Papers.arxiv_2604_20786.btGraph_isBinaryTree`: full-vertex-set specialization when
  `∀ x : α, x ∈ btNodes t`.
* `Papers.arxiv_2604_20786.btGraph_dist_ge_btDepth_of_outside_subtree`: subtree cut separation
  for Section 2's BST lower bound.
-/

public section

namespace Papers.arxiv_2604_20786

open SimpleGraph

section BasicTreeAPI

variable {α β : Type*}

/-- Preorder list of all node labels in a `BinaryTree α`. -/
@[expose] def btNodes : BinaryTree α → List α
  | .nil => []
  | .node a l r => a :: (btNodes l ++ btNodes r)

/-- A `BinaryTree α` has distinct node labels if its preorder traversal has no duplicates. -/
def btNodup (t : BinaryTree α) : Prop :=
  (btNodes t).Nodup

/-- Optional root label of a `BinaryTree α`. -/
@[expose] def btRoot? : BinaryTree α → Option α
  | .nil => none
  | .node a _ _ => some a

/-- Directed parent-child adjacency in a `BinaryTree α`. -/
def btParentChild : BinaryTree α → α → α → Prop
  | .nil, _, _ => False
  | .node a l r, x, y =>
    (x = a ∧ (btRoot? l = some y ∨ btRoot? r = some y)) ∨
      btParentChild l x y ∨ btParentChild r x y

/-- Ancestor relation in a `BinaryTree α` (`x` is an ancestor of `y`). -/
def btIsAnc : BinaryTree α → α → α → Prop
  | .nil, _, _ => False
  | .node a l r, x, y =>
    (x = a ∧ y ∈ btNodes (.node a l r)) ∨ btIsAnc l x y ∨ btIsAnc r x y

/-- Depth of a node label `x` from the root of a `BinaryTree α` (`0` at the root or if absent). -/
def btDepth [DecidableEq α] : BinaryTree α → α → ℕ
  | .nil, _ => 0
  | .node a l r, x =>
    if x = a then 0
    else if x ∈ btNodes l then btDepth l x + 1
    else if x ∈ btNodes r then btDepth r x + 1
    else 0

@[simp]
theorem btNodes_nil : btNodes (BinaryTree.nil : BinaryTree α) = [] := rfl

@[simp]
theorem btNodes_node (a : α) (l r : BinaryTree α) :
    btNodes (.node a l r) = a :: (btNodes l ++ btNodes r) := rfl

@[simp]
theorem btNodes_length (t : BinaryTree α) : (btNodes t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    simp [btNodes, ihl, ihr, BinaryTree.numNodes]

theorem mem_btNodes_node {a x : α} {l r : BinaryTree α} :
    x ∈ btNodes (.node a l r) ↔ x = a ∨ x ∈ btNodes l ∨ x ∈ btNodes r := by
  simp [btNodes]

theorem btNodes_map (f : α → β) (t : BinaryTree α) :
    btNodes (t.map f) = (btNodes t).map f := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    simp [BinaryTree.map, btNodes, ihl, ihr]

theorem btNodup_nil : btNodup (BinaryTree.nil : BinaryTree α) := by
  simp [btNodup]

theorem btNodup.nodup {t : BinaryTree α} (h : btNodup t) : (btNodes t).Nodup :=
  h

theorem btNodup_iff {t : BinaryTree α} : btNodup t ↔ (btNodes t).Nodup :=
  Iff.rfl

theorem btNodup_node_iff {a : α} {l r : BinaryTree α} :
    btNodup (.node a l r) ↔
      a ∉ btNodes l ∧ a ∉ btNodes r ∧ List.Disjoint (btNodes l) (btNodes r) ∧
        btNodup l ∧ btNodup r := by
  simp only [btNodup, btNodes_node, List.nodup_cons, List.mem_append, not_or, List.nodup_append,
    List.disjoint_iff_ne]
  tauto

theorem btNodup.left {a : α} {l r : BinaryTree α} (h : btNodup (.node a l r)) : btNodup l :=
  (btNodup_node_iff.mp h).2.2.2.1

theorem btNodup.right {a : α} {l r : BinaryTree α} (h : btNodup (.node a l r)) : btNodup r :=
  (btNodup_node_iff.mp h).2.2.2.2

theorem btNodup.notMem_left {a : α} {l r : BinaryTree α} (h : btNodup (.node a l r)) :
    a ∉ btNodes l :=
  (btNodup_node_iff.mp h).1

theorem btNodup.notMem_right {a : α} {l r : BinaryTree α} (h : btNodup (.node a l r)) :
    a ∉ btNodes r :=
  (btNodup_node_iff.mp h).2.1

theorem btNodup.disjoint {a : α} {l r : BinaryTree α} (h : btNodup (.node a l r)) :
    List.Disjoint (btNodes l) (btNodes r) :=
  (btNodup_node_iff.mp h).2.2.1

theorem btNodup_map_of_injective {f : α → β} (hf : Function.Injective f) {t : BinaryTree α}
    (ht : btNodup t) : btNodup (t.map f) := by
  rw [btNodup, btNodes_map]
  exact ht.map hf

@[simp]
theorem btRoot?_nil : btRoot? (BinaryTree.nil : BinaryTree α) = none := rfl

@[simp]
theorem btRoot?_node (a : α) (l r : BinaryTree α) :
    btRoot? (.node a l r) = some a := rfl

theorem btRoot?_eq_some_iff {t : BinaryTree α} {a : α} :
    btRoot? t = some a ↔ ∃ l r, t = .node a l r := by
  cases t with
  | nil => simp [btRoot?]
  | node b l r => simp [btRoot?, eq_comm]

theorem mem_btNodes_of_btRoot?_eq_some {t : BinaryTree α} {a : α} (h : btRoot? t = some a) :
    a ∈ btNodes t := by
  obtain ⟨l, r, rfl⟩ := btRoot?_eq_some_iff.mp h
  simp [btNodes]

theorem btRoot?_map (f : α → β) (t : BinaryTree α) :
    btRoot? (t.map f) = (btRoot? t).map f := by
  cases t <;> rfl

theorem btParentChild_nil {x y : α} : ¬btParentChild (.nil : BinaryTree α) x y :=
  id

theorem btParentChild_node_iff {a x y : α} {l r : BinaryTree α} :
    btParentChild (.node a l r) x y ↔
      (x = a ∧ (btRoot? l = some y ∨ btRoot? r = some y)) ∨
        btParentChild l x y ∨ btParentChild r x y :=
  Iff.rfl

theorem btParentChild_mem_left {t : BinaryTree α} {x y : α} (h : btParentChild t x y) :
    x ∈ btNodes t := by
  induction t with
  | nil => exact False.elim h
  | node a l r ihl ihr =>
    rcases h with ⟨rfl, _⟩ | hl | hr
    · exact mem_btNodes_node.mpr (Or.inl rfl)
    · exact mem_btNodes_node.mpr (Or.inr (Or.inl (ihl hl)))
    · exact mem_btNodes_node.mpr (Or.inr (Or.inr (ihr hr)))

theorem btParentChild_mem_right {t : BinaryTree α} {x y : α} (h : btParentChild t x y) :
    y ∈ btNodes t := by
  induction t with
  | nil => exact False.elim h
  | node a l r ihl ihr =>
    rcases h with ⟨_, hroot | hroot⟩ | hl | hr
    · exact mem_btNodes_node.mpr (Or.inr (Or.inl (mem_btNodes_of_btRoot?_eq_some hroot)))
    · exact mem_btNodes_node.mpr (Or.inr (Or.inr (mem_btNodes_of_btRoot?_eq_some hroot)))
    · exact mem_btNodes_node.mpr (Or.inr (Or.inl (ihl hl)))
    · exact mem_btNodes_node.mpr (Or.inr (Or.inr (ihr hr)))

theorem btParentChild_ne_of_btNodup {t : BinaryTree α} (ht : btNodup t) {x y : α}
    (h : btParentChild t x y) : x ≠ y := by
  induction t with
  | nil => exact False.elim h
  | node a l r ihl ihr =>
    rcases h with ⟨rfl, hroot | hroot⟩ | hl | hr
    · intro heq
      subst heq
      exact ht.notMem_left (mem_btNodes_of_btRoot?_eq_some hroot)
    · intro heq
      subst heq
      exact ht.notMem_right (mem_btNodes_of_btRoot?_eq_some hroot)
    · exact ihl ht.left hl
    · exact ihr ht.right hr

theorem btParentChild_map_iff {f : α → β} (hf : Function.Injective f) {t : BinaryTree α}
    {x y : α} :
    btParentChild (t.map f) (f x) (f y) ↔ btParentChild t x y := by
  induction t with
  | nil => simp [BinaryTree.map, btParentChild]
  | node a l r ihl ihr =>
    simp only [BinaryTree.map, btParentChild_node_iff, btRoot?_map, ihl, ihr, hf.eq_iff]
    constructor
    · rintro (⟨rfl, h | h⟩ | h | h)
      · obtain ⟨y', hy', hfy⟩ := Option.map_eq_some_iff.mp h
        exact Or.inl ⟨rfl, Or.inl (hf hfy ▸ hy')⟩
      · obtain ⟨y', hy', hfy⟩ := Option.map_eq_some_iff.mp h
        exact Or.inl ⟨rfl, Or.inr (hf hfy ▸ hy')⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (⟨rfl, h | h⟩ | h | h)
      · exact Or.inl ⟨rfl, Or.inl (by simp [h])⟩
      · exact Or.inl ⟨rfl, Or.inr (by simp [h])⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

theorem btIsAnc_nil {x y : α} : ¬btIsAnc (.nil : BinaryTree α) x y :=
  id

theorem btIsAnc_node_iff {a x y : α} {l r : BinaryTree α} :
    btIsAnc (.node a l r) x y ↔
      (x = a ∧ y ∈ btNodes (.node a l r)) ∨ btIsAnc l x y ∨ btIsAnc r x y :=
  Iff.rfl

theorem btIsAnc_mem_left {t : BinaryTree α} {x y : α} (h : btIsAnc t x y) :
    x ∈ btNodes t := by
  induction t with
  | nil => exact False.elim h
  | node a l r ihl ihr =>
    rcases h with ⟨rfl, _⟩ | hl | hr
    · exact mem_btNodes_node.mpr (Or.inl rfl)
    · exact mem_btNodes_node.mpr (Or.inr (Or.inl (ihl hl)))
    · exact mem_btNodes_node.mpr (Or.inr (Or.inr (ihr hr)))

theorem btIsAnc_mem_right {t : BinaryTree α} {x y : α} (h : btIsAnc t x y) :
    y ∈ btNodes t := by
  induction t with
  | nil => exact False.elim h
  | node a l r ihl ihr =>
    rcases h with ⟨_, hy⟩ | hl | hr
    · exact hy
    · exact mem_btNodes_node.mpr (Or.inr (Or.inl (ihl hl)))
    · exact mem_btNodes_node.mpr (Or.inr (Or.inr (ihr hr)))

theorem btIsAnc_refl {t : BinaryTree α} {x : α} (hx : x ∈ btNodes t) : btIsAnc t x x := by
  induction t with
  | nil => simp at hx
  | node a l r ihl ihr =>
    rcases mem_btNodes_node.mp hx with rfl | hl | hr
    · exact Or.inl ⟨rfl, hx⟩
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

theorem btIsAnc_root {a x : α} {l r : BinaryTree α} (hx : x ∈ btNodes (.node a l r)) :
    btIsAnc (.node a l r) a x :=
  Or.inl ⟨rfl, hx⟩

theorem btIsAnc_trans {t : BinaryTree α} (ht : btNodup t) {x y z : α}
    (hxy : btIsAnc t x y) (hyz : btIsAnc t y z) : btIsAnc t x z := by
  induction t with
  | nil => exact False.elim hxy
  | node a l r ihl ihr =>
    rcases hxy with ⟨rfl, _⟩ | hxy | hxy
    · exact Or.inl ⟨rfl, btIsAnc_mem_right hyz⟩
    · rcases hyz with ⟨rfl, _⟩ | hyz | hyz
      · exact False.elim (ht.notMem_left (btIsAnc_mem_right hxy))
      · exact Or.inr (Or.inl (ihl ht.left hxy hyz))
      · exact False.elim (ht.disjoint (btIsAnc_mem_right hxy) (btIsAnc_mem_left hyz))
    · rcases hyz with ⟨rfl, _⟩ | hyz | hyz
      · exact False.elim (ht.notMem_right (btIsAnc_mem_right hxy))
      · exact False.elim (ht.disjoint (btIsAnc_mem_left hyz) (btIsAnc_mem_right hxy))
      · exact Or.inr (Or.inr (ihr ht.right hxy hyz))

theorem btIsAnc_of_btParentChild {t : BinaryTree α} {x y : α} (h : btParentChild t x y) :
    btIsAnc t x y := by
  induction t with
  | nil => exact False.elim h
  | node a l r ihl ihr =>
    rcases h with ⟨rfl, hroot | hroot⟩ | hl | hr
    · exact Or.inl ⟨rfl, mem_btNodes_node.mpr (Or.inr (Or.inl
        (mem_btNodes_of_btRoot?_eq_some hroot)))⟩
    · exact Or.inl ⟨rfl, mem_btNodes_node.mpr (Or.inr (Or.inr
        (mem_btNodes_of_btRoot?_eq_some hroot)))⟩
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

theorem btIsAnc_map_iff {f : α → β} (hf : Function.Injective f) {t : BinaryTree α} {x y : α} :
    btIsAnc (t.map f) (f x) (f y) ↔ btIsAnc t x y := by
  induction t with
  | nil => simp [BinaryTree.map, btIsAnc]
  | node a l r ihl ihr =>
    have hmem : f y ∈ btNodes ((BinaryTree.node a l r).map f) ↔
        y ∈ btNodes (BinaryTree.node a l r) := by
      rw [btNodes_map, List.mem_map_of_injective hf]
    change (f x = f a ∧ f y ∈ btNodes ((BinaryTree.node a l r).map f)) ∨
        btIsAnc (l.map f) (f x) (f y) ∨ btIsAnc (r.map f) (f x) (f y) ↔
      (x = a ∧ y ∈ btNodes (BinaryTree.node a l r)) ∨ btIsAnc l x y ∨ btIsAnc r x y
    rw [hf.eq_iff, hmem, ihl, ihr]

@[simp]
theorem btDepth_root [DecidableEq α] (a : α) (l r : BinaryTree α) :
    btDepth (.node a l r) a = 0 := by
  simp [btDepth]

theorem btDepth_node_left [DecidableEq α] {a x : α} {l r : BinaryTree α}
    (ht : btNodup (.node a l r)) (hx : x ∈ btNodes l) :
    btDepth (.node a l r) x = btDepth l x + 1 := by
  have hne : x ≠ a := fun h ↦ ht.notMem_left (h ▸ hx)
  simp [btDepth, hne, hx]

theorem btDepth_node_right [DecidableEq α] {a x : α} {l r : BinaryTree α}
    (ht : btNodup (.node a l r)) (hx : x ∈ btNodes r) :
    btDepth (.node a l r) x = btDepth r x + 1 := by
  have hne : x ≠ a := fun h ↦ ht.notMem_right (h ▸ hx)
  have hnotl : x ∉ btNodes l := fun hl ↦ ht.disjoint hl hx
  simp [btDepth, hne, hnotl, hx]

theorem btDepth_btParentChild [DecidableEq α] {t : BinaryTree α} (ht : btNodup t) {x y : α}
    (h : btParentChild t x y) : btDepth t y = btDepth t x + 1 := by
  induction t with
  | nil => exact False.elim h
  | node a l r ihl ihr =>
    rcases h with ⟨rfl, hroot | hroot⟩ | hl | hr
    · obtain ⟨ll, lr, rfl⟩ := btRoot?_eq_some_iff.mp hroot
      rw [btDepth_root, btDepth_node_left ht (mem_btNodes_node.mpr (Or.inl rfl)), btDepth_root]
    · obtain ⟨rl, rr, rfl⟩ := btRoot?_eq_some_iff.mp hroot
      rw [btDepth_root, btDepth_node_right ht (mem_btNodes_node.mpr (Or.inl rfl)), btDepth_root]
    · rw [btDepth_node_left ht (btParentChild_mem_left hl),
        btDepth_node_left ht (btParentChild_mem_right hl), ihl ht.left hl]
    · rw [btDepth_node_right ht (btParentChild_mem_left hr),
        btDepth_node_right ht (btParentChild_mem_right hr), ihr ht.right hr]

theorem btDepth_map [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (t : BinaryTree α) (x : α) :
    btDepth (t.map f) (f x) = btDepth t x := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    simp only [BinaryTree.map, btDepth, hf.eq_iff, btNodes_map,
      List.mem_map_of_injective hf, ihl, ihr]

/-- Every node in a label-distinct `BinaryTree` has at most two children under `btParentChild`. -/
theorem encard_btParentChild_le_two {t : BinaryTree α} (ht : btNodup t) (x : α) :
    {y : α | btParentChild t x y}.encard ≤ 2 := by
  induction t with
  | nil =>
    simp [btParentChild]
  | node a l r ihl ihr =>
    by_cases hxa : x = a
    · subst hxa
      have hsub : {y : α | btParentChild (.node x l r) x y} ⊆
          {y : α | btRoot? l = some y} ∪ {y : α | btRoot? r = some y} := by
        intro y hy
        rcases hy with ⟨_, hl | hr⟩ | hl | hr
        · exact Or.inl hl
        · exact Or.inr hr
        · exact False.elim (ht.notMem_left (btParentChild_mem_left hl))
        · exact False.elim (ht.notMem_right (btParentChild_mem_left hr))
      have h1 : {y : α | btRoot? l = some y}.encard ≤ 1 := by
        cases l with
        | nil => simp [btRoot?]
        | node la _ _ => simp [btRoot?]
      have h2 : {y : α | btRoot? r = some y}.encard ≤ 1 := by
        cases r with
        | nil => simp [btRoot?]
        | node ra _ _ => simp [btRoot?]
      calc {y : α | btParentChild (.node x l r) x y}.encard
        _ ≤ ({y : α | btRoot? l = some y} ∪ {y : α | btRoot? r = some y}).encard :=
          Set.encard_le_encard hsub
        _ ≤ {y : α | btRoot? l = some y}.encard + {y : α | btRoot? r = some y}.encard :=
          Set.encard_union_le _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := rfl
    · by_cases hxl : x ∈ btNodes l
      · have heq : {y : α | btParentChild (.node a l r) x y} = {y : α | btParentChild l x y} := by
          ext y
          simp only [Set.mem_ofPred_eq, btParentChild_node_iff, hxa, false_and, false_or]
          exact ⟨fun h ↦ h.resolve_right fun hr ↦ ht.disjoint hxl (btParentChild_mem_left hr),
            Or.inl⟩
        rw [heq]
        exact ihl ht.left
      · have heq : {y : α | btParentChild (.node a l r) x y} = {y : α | btParentChild r x y} := by
          ext y
          simp only [Set.mem_ofPred_eq, btParentChild_node_iff, hxa, false_and, false_or]
          exact ⟨fun h ↦ h.resolve_left fun hl ↦ hxl (btParentChild_mem_left hl), Or.inr⟩
        rw [heq]
        exact ihr ht.right

end BasicTreeAPI

section GraphRealization

variable {α : Type*}

/-- Undirected `SimpleGraph α` whose edges are parent-child pairs of `t`. -/
def btGraph (t : BinaryTree α) : SimpleGraph α where
  Adj x y := x ≠ y ∧ (btParentChild t x y ∨ btParentChild t y x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Induced `SimpleGraph` on the subtype `{x : α // x ∈ btNodes t}` of labels appearing in `t`. -/
def btSubgraph (t : BinaryTree α) : SimpleGraph {x : α // x ∈ btNodes t} :=
  (btGraph t).induce {x : α | x ∈ btNodes t}

theorem btGraph_adj_iff {t : BinaryTree α} (ht : btNodup t) {x y : α} :
    (btGraph t).Adj x y ↔ btParentChild t x y ∨ btParentChild t y x := by
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h
    · exact btParentChild_ne_of_btNodup ht h
    · exact (btParentChild_ne_of_btNodup ht h).symm

theorem btSubgraph_adj_iff {t : BinaryTree α} (ht : btNodup t)
    {x y : {z : α // z ∈ btNodes t}} :
    (btSubgraph t).Adj x y ↔ btParentChild t x.1 y.1 ∨ btParentChild t y.1 x.1 :=
  btGraph_adj_iff ht

private def btSubgraphHomLeft {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r)) :
    btSubgraph l →g btSubgraph (.node a l r) where
  toFun v := ⟨v.1, mem_btNodes_node.mpr (Or.inr (Or.inl v.2))⟩
  map_rel' := fun {u v} huv ↦ by
    rw [btSubgraph_adj_iff ht]
    rw [btSubgraph_adj_iff ht.left] at huv
    rcases huv with h | h
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h))

private def btSubgraphHomRight {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r)) :
    btSubgraph r →g btSubgraph (.node a l r) where
  toFun v := ⟨v.1, mem_btNodes_node.mpr (Or.inr (Or.inr v.2))⟩
  map_rel' := fun {u v} huv ↦ by
    rw [btSubgraph_adj_iff ht]
    rw [btSubgraph_adj_iff ht.right] at huv
    rcases huv with h | h
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr h))

private lemma btGraph_walk_root_of_mem [DecidableEq α] :
    ∀ {a : α} {l r : BinaryTree α} (_ht : btNodup (.node a l r)) {x : α}
      (_hx : x ∈ btNodes (.node a l r)),
      ∃ p : (btSubgraph (.node a l r)).Walk
        ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩ ⟨x, _hx⟩,
        p.length = btDepth (.node a l r) x
  | a, l, r, ht, x, hx => by
    by_cases hxa : x = a
    · subst hxa
      refine ⟨.nil, ?_⟩
      rw [btDepth_root]
      rfl
    · rcases mem_btNodes_node.mp hx with rfl | hxl | hxr
      · exact False.elim (hxa rfl)
      · cases l with
        | nil => simp at hxl
        | node la ll lr =>
          obtain ⟨p, hp⟩ := btGraph_walk_root_of_mem ht.left hxl
          have hadj : (btSubgraph (.node a (.node la ll lr) r)).Adj
              ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩
              (btSubgraphHomLeft ht ⟨la, mem_btNodes_node.mpr (Or.inl rfl)⟩) := by
            rw [btSubgraph_adj_iff ht]
            exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
          have hfin : btSubgraphHomLeft ht ⟨x, hxl⟩ = ⟨x, hx⟩ := Subtype.ext rfl
          let p' := (Walk.cons hadj (p.map (btSubgraphHomLeft ht))).copy rfl hfin
          refine ⟨p', ?_⟩
          simp only [p', Walk.length_copy, Walk.length_cons, Walk.length_map, hp,
            btDepth_node_left ht hxl]
      · cases r with
        | nil => simp at hxr
        | node ra rl rr =>
          obtain ⟨p, hp⟩ := btGraph_walk_root_of_mem ht.right hxr
          have hadj : (btSubgraph (.node a l (.node ra rl rr))).Adj
              ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩
              (btSubgraphHomRight ht ⟨ra, mem_btNodes_node.mpr (Or.inl rfl)⟩) := by
            rw [btSubgraph_adj_iff ht]
            exact Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)
          have hfin : btSubgraphHomRight ht ⟨x, hxr⟩ = ⟨x, hx⟩ := Subtype.ext rfl
          let p' := (Walk.cons hadj (p.map (btSubgraphHomRight ht))).copy rfl hfin
          refine ⟨p', ?_⟩
          simp only [p', Walk.length_copy, Walk.length_cons, Walk.length_map, hp,
            btDepth_node_right ht hxr]
termination_by _ l r _ _ _ => l.numNodes + r.numNodes

private lemma btGraph_adj_left_mem {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r))
    {u v : α} (hadj : (btGraph (.node a l r)).Adj u v) (hu : u ∈ btNodes l) (hva : v ≠ a) :
    v ∈ btNodes l := by
  rw [btGraph_adj_iff ht] at hadj
  rcases hadj with (⟨rfl, _⟩ | hl | hr) | (⟨rfl, hl | hr⟩ | hl | hr)
  · exact False.elim (ht.notMem_left hu)
  · exact btParentChild_mem_right hl
  · exact False.elim (ht.disjoint hu (btParentChild_mem_left hr))
  · exact False.elim (hva rfl)
  · exact False.elim (hva rfl)
  · exact btParentChild_mem_left hl
  · exact False.elim (ht.disjoint hu (btParentChild_mem_right hr))

private lemma btGraph_adj_right_mem {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r))
    {u v : α} (hadj : (btGraph (.node a l r)).Adj u v) (hu : u ∈ btNodes r) (hva : v ≠ a) :
    v ∈ btNodes r := by
  rw [btGraph_adj_iff ht] at hadj
  rcases hadj with (⟨rfl, _⟩ | hl | hr) | (⟨rfl, hl | hr⟩ | hl | hr)
  · exact False.elim (ht.notMem_right hu)
  · exact False.elim (ht.disjoint (btParentChild_mem_left hl) hu)
  · exact btParentChild_mem_right hr
  · exact False.elim (hva rfl)
  · exact False.elim (hva rfl)
  · exact False.elim (ht.disjoint (btParentChild_mem_right hl) hu)
  · exact btParentChild_mem_left hr

private lemma btGraph_walk_stay_left {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r))
    {u v : {z : α // z ∈ btNodes (.node a l r)}}
    (p : (btSubgraph (.node a l r)).Walk u v)
    (hu : u.1 ∈ btNodes l)
    (hno : ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩ ∉ p.support) :
    v.1 ∈ btNodes l ∧ ∀ z ∈ p.support, z.1 ∈ btNodes l := by
  induction p with
  | nil =>
    refine ⟨hu, fun z hz ↦ ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hu
  | @cons x y w hxy tail ih =>
    have hya : y.1 ≠ a := by
      intro h
      apply hno
      have hy_eq : (⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩ :
          {z : α // z ∈ btNodes (.node a l r)}) = y := Subtype.ext h.symm
      rw [Walk.support_cons, hy_eq]
      exact List.mem_cons_of_mem _ tail.start_mem_support
    have hy : y.1 ∈ btNodes l := btGraph_adj_left_mem ht hxy hu hya
    have hno' : ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩ ∉ tail.support := fun h ↦
      hno (List.mem_cons_of_mem _ h)
    obtain ⟨hw, hall⟩ := ih hy hno'
    refine ⟨hw, fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact hall z hz

private lemma btGraph_walk_stay_right {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r))
    {u v : {z : α // z ∈ btNodes (.node a l r)}}
    (p : (btSubgraph (.node a l r)).Walk u v)
    (hu : u.1 ∈ btNodes r)
    (hno : ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩ ∉ p.support) :
    v.1 ∈ btNodes r ∧ ∀ z ∈ p.support, z.1 ∈ btNodes r := by
  induction p with
  | nil =>
    refine ⟨hu, fun z hz ↦ ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hu
  | @cons x y w hxy tail ih =>
    have hya : y.1 ≠ a := by
      intro h
      apply hno
      have hy_eq : (⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩ :
          {z : α // z ∈ btNodes (.node a l r)}) = y := Subtype.ext h.symm
      rw [Walk.support_cons, hy_eq]
      exact List.mem_cons_of_mem _ tail.start_mem_support
    have hy : y.1 ∈ btNodes r := btGraph_adj_right_mem ht hxy hu hya
    have hno' : ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩ ∉ tail.support := fun h ↦
      hno (List.mem_cons_of_mem _ h)
    obtain ⟨hw, hall⟩ := ih hy hno'
    refine ⟨hw, fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact hall z hz

private lemma btSubgraph_lift_left {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r))
    {u v : {z : α // z ∈ btNodes (.node a l r)}}
    (p : (btSubgraph (.node a l r)).Walk u v)
    (hall : ∀ z ∈ p.support, z.1 ∈ btNodes l) :
    ∃ q : (btSubgraph l).Walk ⟨u.1, hall u p.start_mem_support⟩
      ⟨v.1, hall v p.end_mem_support⟩,
      q.map (btSubgraphHomLeft ht) = p.copy (Subtype.ext rfl) (Subtype.ext rfl) := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y w hxy tail ih =>
    have hall' : ∀ z ∈ tail.support, z.1 ∈ btNodes l := fun z hz ↦
      hall z (List.mem_cons_of_mem _ hz)
    obtain ⟨q, hq⟩ := ih hall'
    have hx : x.1 ∈ btNodes l := hall x (List.mem_cons_self ..)
    have hy : y.1 ∈ btNodes l := hall y (List.mem_cons_of_mem _ tail.start_mem_support)
    have hadj : (btSubgraph l).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
      rw [btSubgraph_adj_iff ht.left]
      rw [btSubgraph_adj_iff ht] at hxy
      rcases hxy with (⟨hxa, _⟩ | hl | hr) | (⟨hya, _⟩ | hl | hr)
      · exact False.elim (ht.notMem_left (hxa ▸ hx))
      · exact Or.inl hl
      · exact False.elim (ht.disjoint hx (btParentChild_mem_left hr))
      · exact False.elim (ht.notMem_left (hya ▸ hy))
      · exact Or.inr hl
      · exact False.elim (ht.disjoint hy (btParentChild_mem_left hr))
    refine ⟨.cons hadj q, ?_⟩
    rw [Walk.map_cons, hq]
    rfl

private lemma btSubgraph_lift_right {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r))
    {u v : {z : α // z ∈ btNodes (.node a l r)}}
    (p : (btSubgraph (.node a l r)).Walk u v)
    (hall : ∀ z ∈ p.support, z.1 ∈ btNodes r) :
    ∃ q : (btSubgraph r).Walk ⟨u.1, hall u p.start_mem_support⟩
      ⟨v.1, hall v p.end_mem_support⟩,
      q.map (btSubgraphHomRight ht) = p.copy (Subtype.ext rfl) (Subtype.ext rfl) := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y w hxy tail ih =>
    have hall' : ∀ z ∈ tail.support, z.1 ∈ btNodes r := fun z hz ↦
      hall z (List.mem_cons_of_mem _ hz)
    obtain ⟨q, hq⟩ := ih hall'
    have hx : x.1 ∈ btNodes r := hall x (List.mem_cons_self ..)
    have hy : y.1 ∈ btNodes r := hall y (List.mem_cons_of_mem _ tail.start_mem_support)
    have hadj : (btSubgraph r).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
      rw [btSubgraph_adj_iff ht.right]
      rw [btSubgraph_adj_iff ht] at hxy
      rcases hxy with (⟨hxa, _⟩ | hl | hr) | (⟨hya, _⟩ | hl | hr)
      · exact False.elim (ht.notMem_right (hxa ▸ hx))
      · exact False.elim (ht.disjoint (btParentChild_mem_left hl) hx)
      · exact Or.inl hr
      · exact False.elim (ht.notMem_right (hya ▸ hy))
      · exact False.elim (ht.disjoint (btParentChild_mem_left hl) hy)
      · exact Or.inr hr
    refine ⟨.cons hadj q, ?_⟩
    rw [Walk.map_cons, hq]
    rfl

private lemma isCycle_of_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {v : V} {c : G.Walk v v} (hc : (c.map f).IsCycle) : c.IsCycle := by
  rw [Walk.isCycle_def] at hc ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def]
    have htr := hc.1
    rw [Walk.isTrail_def, Walk.edges_map] at htr
    exact List.Nodup.of_map _ htr
  · intro hnil
    exact hc.2.1 (by simp [hnil])
  · have htail : (c.map f).support.tail = c.support.tail.map f := by
      rw [Walk.support_map, List.map_tail]
    rw [htail] at hc
    exact List.Nodup.of_map _ hc.2.2

private lemma isCycle_copy {V : Type*} {G : SimpleGraph V} {u v : V}
    {c : G.Walk u u} (hc : c.IsCycle) (h : u = v) : (c.copy h h).IsCycle := by
  subst h
  exact hc

private lemma btSubgraph_isAcyclic :
    ∀ {t : BinaryTree α} (_ht : btNodup t), (btSubgraph t).IsAcyclic
  | .nil, _ => fun v _ _ ↦ by cases v.2
  | .node a l r, ht => by
    classical
    intro v c hc
    let root : {z : α // z ∈ btNodes (.node a l r)} := ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩
    by_cases hroot : root ∈ c.support
    · have hc' : (c.rotate root hroot).IsCycle := hc.rotate hroot
      generalize hc'_eq : c.rotate root hroot = c' at hc'
      cases c' with
      | nil => exact hc'.not_nil Walk.Nil.nil
      | @cons _ y _ hroot_y tail =>
        have htail_path : tail.IsPath := Walk.IsPath.mk' hc'.support_nodup
        cases tail with
        | nil => exact hroot_y.ne rfl
        | @cons _ z _ hyz rest =>
          let q := (Walk.cons hyz rest).reverse
          have hq_path : q.IsPath := htail_path.reverse
          cases hq_eq : q with
          | nil => exact hroot_y.ne rfl
          | @cons _ pen _ hroot_pen qtail =>
            have hpen_ne_y : pen ≠ y := by
              intro hpeq
              have hsnd : (Walk.cons hroot_y (Walk.cons hyz rest)).snd = y := rfl
              have hpen : (Walk.cons hroot_y (Walk.cons hyz rest)).penultimate = pen := by
                have hrev : (Walk.cons hroot_y (Walk.cons hyz rest)).reverse.snd = pen := by
                  have h1 : (Walk.cons hroot_y (Walk.cons hyz rest)).reverse =
                      q.concat hroot_y.symm := Walk.reverse_cons hroot_y (Walk.cons hyz rest)
                  rw [h1, hq_eq, Walk.concat_eq_append, Walk.cons_append]
                  exact Walk.getVert_zero _
                rwa [Walk.snd_reverse] at hrev
              exact hc'.snd_ne_penultimate (hsnd.trans (hpeq.symm.trans hpen.symm))
            have hno_qtail : root ∉ qtail.support := by
              have hnodup := hq_path.support_nodup
              rw [hq_eq, Walk.support_cons, List.nodup_cons] at hnodup
              exact hnodup.1
            have hy_nbr : btRoot? l = some y.1 ∨ btRoot? r = some y.1 := by
              have hw := (btSubgraph_adj_iff ht).mp hroot_y
              rcases hw with (⟨_, h⟩ | hl | hr) | (⟨hya, _⟩ | hl | hr)
              · exact h
              · exact False.elim (ht.notMem_left (btParentChild_mem_left hl))
              · exact False.elim (ht.notMem_right (btParentChild_mem_left hr))
              · exact False.elim (hroot_y.ne (Subtype.ext hya.symm))
              · exact False.elim (ht.notMem_left (btParentChild_mem_right hl))
              · exact False.elim (ht.notMem_right (btParentChild_mem_right hr))
            have hpen_nbr : btRoot? l = some pen.1 ∨ btRoot? r = some pen.1 := by
              have hw := (btSubgraph_adj_iff ht).mp hroot_pen
              rcases hw with (⟨_, h⟩ | hl | hr) | (⟨hpa, _⟩ | hl | hr)
              · exact h
              · exact False.elim (ht.notMem_left (btParentChild_mem_left hl))
              · exact False.elim (ht.notMem_right (btParentChild_mem_left hr))
              · exact False.elim (hroot_pen.ne (Subtype.ext hpa.symm))
              · exact False.elim (ht.notMem_left (btParentChild_mem_right hl))
              · exact False.elim (ht.notMem_right (btParentChild_mem_right hr))
            rcases hpen_nbr with hpenl | hpenr
            · have hy_in_l : y.1 ∈ btNodes l :=
                (btGraph_walk_stay_left ht qtail (mem_btNodes_of_btRoot?_eq_some hpenl)
                  hno_qtail).1
              rcases hy_nbr with hyl | hyr
              · exact hpen_ne_y (Subtype.ext (Option.some.inj (hpenl.symm.trans hyl)))
              · exact ht.disjoint hy_in_l (mem_btNodes_of_btRoot?_eq_some hyr)
            · have hy_in_r : y.1 ∈ btNodes r :=
                (btGraph_walk_stay_right ht qtail (mem_btNodes_of_btRoot?_eq_some hpenr)
                  hno_qtail).1
              rcases hy_nbr with hyl | hyr
              · exact ht.disjoint (mem_btNodes_of_btRoot?_eq_some hyl) hy_in_r
              · exact hpen_ne_y (Subtype.ext (Option.some.inj (hpenr.symm.trans hyr)))
    · rcases mem_btNodes_node.mp v.2 with hva | hvl | hvr
      · exact hroot (by convert c.start_mem_support; exact Subtype.ext hva.symm)
      · obtain ⟨_, hall⟩ := btGraph_walk_stay_left ht c hvl hroot
        obtain ⟨q, hq⟩ := btSubgraph_lift_left ht c hall
        have hc_eq : (q.map (btSubgraphHomLeft ht)).IsCycle := by
          rw [hq]
          exact isCycle_copy hc (Subtype.ext rfl)
        exact btSubgraph_isAcyclic ht.left q (isCycle_of_map (btSubgraphHomLeft ht) hc_eq)
      · obtain ⟨_, hall⟩ := btGraph_walk_stay_right ht c hvr hroot
        obtain ⟨q, hq⟩ := btSubgraph_lift_right ht c hall
        have hc_eq : (q.map (btSubgraphHomRight ht)).IsCycle := by
          rw [hq]
          exact isCycle_copy hc (Subtype.ext rfl)
        exact btSubgraph_isAcyclic ht.right q (isCycle_of_map (btSubgraphHomRight ht) hc_eq)

/-- Every nonempty label-distinct `BinaryTree` induces a tree on its vertex subtype. -/
theorem btSubgraph_isTree {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r)) :
    (btSubgraph (.node a l r)).IsTree := by
  classical
  have _ : Nonempty {x : α // x ∈ btNodes (.node a l r)} :=
    ⟨⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩⟩
  refine ⟨⟨fun u v ↦ ?_⟩, btSubgraph_isAcyclic ht⟩
  obtain ⟨pu, _⟩ := btGraph_walk_root_of_mem ht u.2
  obtain ⟨pv, _⟩ := btGraph_walk_root_of_mem ht v.2
  exact ⟨pu.reverse.append pv⟩

private lemma btDepth_sub_le_walk_length [DecidableEq α] {t : BinaryTree α} (ht : btNodup t)
    {u v : {z : α // z ∈ btNodes t}} (p : (btSubgraph t).Walk u v) :
    btDepth t v.1 ≤ btDepth t u.1 + p.length := by
  induction p with
  | nil => simp
  | @cons x y w hxy tail ih =>
    rw [Walk.length_cons]
    have hdiff : btDepth t y.1 ≤ btDepth t x.1 + 1 := by
      rcases (btSubgraph_adj_iff ht).mp hxy with h | h
      · rw [btDepth_btParentChild ht h]
      · rw [btDepth_btParentChild ht h]
        omega
    omega

/-- In `btSubgraph (.node a l r)`, the distance from the root `a` to any node `x` equals
`btDepth (.node a l r) x`. -/
theorem btSubgraph_dist_root [DecidableEq α] {a : α} {l r : BinaryTree α}
    (ht : btNodup (.node a l r)) (x : {z : α // z ∈ btNodes (.node a l r)}) :
    (btSubgraph (.node a l r)).dist ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩ x =
      btDepth (.node a l r) x.1 := by
  have hT := btSubgraph_isTree ht
  apply le_antisymm
  · obtain ⟨p, hp⟩ := btGraph_walk_root_of_mem ht x.2
    exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist
      ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩ x
    have hle := btDepth_sub_le_walk_length ht p
    rw [btDepth_root, zero_add, hp] at hle
    exact hle

/-- The rooted-tree child relation on `(btSubgraph (.node a l r), a)` coincides with
`btParentChild (.node a l r)`. -/
theorem btSubgraph_isChild_iff {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r))
    {x y : {z : α // z ∈ btNodes (.node a l r)}} :
    (btSubgraph_isTree ht).IsChild ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩ x y ↔
      btParentChild (.node a l r) x.1 y.1 := by
  classical
  rw [(btSubgraph_isTree ht).isChild_iff_adj_and_dist_eq, btSubgraph_adj_iff ht,
    btSubgraph_dist_root ht x, btSubgraph_dist_root ht y]
  constructor
  · rintro ⟨hxy | hyx, hdep⟩
    · exact hxy
    · have := btDepth_btParentChild ht hyx
      omega
  · intro hxy
    exact ⟨Or.inl hxy, btDepth_btParentChild ht hxy⟩

private lemma btSubgraph_isAncestor_of_btIsAnc {a : α} {l r : BinaryTree α}
    (ht : btNodup (.node a l r)) {x y : {z : α // z ∈ btNodes (.node a l r)}}
    (hanc : btIsAnc (.node a l r) x.1 y.1) :
    (btSubgraph_isTree ht).IsAncestor ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩ x y := by
  classical
  suffices ∀ d : ℕ, ∀ (t : BinaryTree α) (a : α) (l r : BinaryTree α) (ht_eq : t = .node a l r)
      (ht : btNodup t) (x y : {z : α // z ∈ btNodes t}),
      btIsAnc t x.1 y.1 → btDepth t y.1 - btDepth t x.1 = d →
      (btSubgraph_isTree (ht_eq ▸ ht)).IsAncestor ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩
        (ht_eq ▸ x) (ht_eq ▸ y) from
    this (btDepth (.node a l r) y.1 - btDepth (.node a l r) x.1)
      (.node a l r) a l r rfl ht x y hanc rfl
  intro d
  induction d with
  | zero =>
    intro t a l r ht_eq ht x y hanc hdiff
    subst ht_eq
    have hxy_eq : x = y := by
      have h_eq : ∀ {t : BinaryTree α} (_ht : btNodup t) {u v : α},
          btIsAnc t u v → btDepth t v ≤ btDepth t u → u = v := by
        intro t'
        induction t' with
        | nil => intro _ _ _ h; exact False.elim h
        | node a' l' r' ihl ihr =>
          intro ht' u v huv hle
          rcases huv with ⟨rfl, hv⟩ | hl | hr
          · rw [btDepth_root] at hle
            rcases mem_btNodes_node.mp hv with rfl | hvl | hvr
            · rfl
            · rw [btDepth_node_left ht' hvl] at hle; omega
            · rw [btDepth_node_right ht' hvr] at hle; omega
          · rw [btDepth_node_left ht' (btIsAnc_mem_left hl),
              btDepth_node_left ht' (btIsAnc_mem_right hl)] at hle
            exact ihl ht'.left hl (by omega)
          · rw [btDepth_node_right ht' (btIsAnc_mem_left hr),
              btDepth_node_right ht' (btIsAnc_mem_right hr)] at hle
            exact ihr ht'.right hr (by omega)
      exact Subtype.ext (h_eq ht hanc (by omega))
    subst hxy_eq
    exact (btSubgraph_isTree ht).isAncestor_refl _ _
  | succ d ih =>
    intro t a l r ht_eq ht x y hanc hdiff
    subst ht_eq
    have hya : y.1 ≠ a := by
      intro h
      rw [h, btDepth_root] at hdiff
      omega
    let root : {z : α // z ∈ btNodes (.node a l r)} := ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩
    have hy_ne_root : y ≠ root := fun h ↦ hya (congrArg Subtype.val h)
    let p := (btSubgraph_isTree ht).treeParent root y
    have hpy_child : (btSubgraph_isTree ht).IsChild root p y :=
      (btSubgraph_isTree ht).isChild_treeParent hy_ne_root
    have hpy : btParentChild (.node a l r) p.1 y.1 := (btSubgraph_isChild_iff ht).mp hpy_child
    have hp_dep : btDepth (.node a l r) y.1 = btDepth (.node a l r) p.1 + 1 :=
      btDepth_btParentChild ht hpy
    have hx_anc_p : btIsAnc (.node a l r) x.1 p.1 := by
      have hne_xy : x.1 ≠ y.1 := by
        intro h
        rw [h] at hdiff
        omega
      have h_step : ∀ {t' : BinaryTree α} (_ht' : btNodup t') {u w v : α},
          btIsAnc t' u v → btParentChild t' w v → u ≠ v → btIsAnc t' u w := by
        intro t'
        induction t' with
        | nil => intro _ _ _ _ h; exact False.elim h
        | node a' l' r' ihl ihr =>
          intro ht' u w v huv hwv hne
          rcases hwv with ⟨rfl, hroot | hroot⟩ | hl | hr
          · rcases huv with ⟨rfl, _⟩ | huvl | huvr
            · exact btIsAnc_root (mem_btNodes_node.mpr (Or.inl rfl))
            · exfalso
              obtain ⟨ll, lr, rfl⟩ := btRoot?_eq_some_iff.mp hroot
              rcases huvl with ⟨rfl, _⟩ | h1 | h2
              · exact hne rfl
              · exact ht'.left.notMem_left (btIsAnc_mem_right h1)
              · exact ht'.left.notMem_right (btIsAnc_mem_right h2)
            · exact False.elim (ht'.disjoint (mem_btNodes_of_btRoot?_eq_some hroot)
                (btIsAnc_mem_right huvr))
          · rcases huv with ⟨rfl, _⟩ | huvl | huvr
            · exact btIsAnc_root (mem_btNodes_node.mpr (Or.inl rfl))
            · exact False.elim (ht'.disjoint (btIsAnc_mem_right huvl)
                (mem_btNodes_of_btRoot?_eq_some hroot))
            · exfalso
              obtain ⟨rl, rr, rfl⟩ := btRoot?_eq_some_iff.mp hroot
              rcases huvr with ⟨rfl, _⟩ | h1 | h2
              · exact hne rfl
              · exact ht'.right.notMem_left (btIsAnc_mem_right h1)
              · exact ht'.right.notMem_right (btIsAnc_mem_right h2)
          · rcases huv with ⟨rfl, _⟩ | huvl | huvr
            · exact btIsAnc_root
                (mem_btNodes_node.mpr (Or.inr (Or.inl (btParentChild_mem_left hl))))
            · exact Or.inr (Or.inl (ihl ht'.left huvl hl hne))
            · exact False.elim (ht'.disjoint (btParentChild_mem_right hl) (btIsAnc_mem_right huvr))
          · rcases huv with ⟨rfl, _⟩ | huvl | huvr
            · exact btIsAnc_root
                (mem_btNodes_node.mpr (Or.inr (Or.inr (btParentChild_mem_left hr))))
            · exact False.elim (ht'.disjoint (btIsAnc_mem_right huvl) (btParentChild_mem_right hr))
            · exact Or.inr (Or.inr (ihr ht'.right huvr hr hne))
      exact h_step ht hanc hpy hne_xy
    have hanc_p := ih (.node a l r) a l r rfl ht x p hx_anc_p (by omega)
    exact (btSubgraph_isTree ht).isAncestor_trans hanc_p hpy_child.isAncestor

/-- The rooted-tree ancestor relation on `(btSubgraph (.node a l r), a)` coincides with
`btIsAnc (.node a l r)`. -/
theorem btSubgraph_isAncestor_iff {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r))
    {x y : {z : α // z ∈ btNodes (.node a l r)}} :
    (btSubgraph_isTree ht).IsAncestor ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩ x y ↔
      btIsAnc (.node a l r) x.1 y.1 := by
  classical
  constructor
  · intro hanc
    let root : {z : α // z ∈ btNodes (.node a l r)} := ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩
    suffices ∀ d : ℕ, ∀ y : {z : α // z ∈ btNodes (.node a l r)},
        (btSubgraph_isTree ht).IsAncestor root x y →
        (btSubgraph (.node a l r)).dist x y = d →
        btIsAnc (.node a l r) x.1 y.1 from
      this ((btSubgraph (.node a l r)).dist x y) y hanc rfl
    intro d
    induction d with
    | zero =>
      intro y _ hd
      have hxy : x = y := ((btSubgraph_isTree ht).connected.dist_eq_zero_iff).mp hd
      subst hxy
      exact btIsAnc_refl x.2
    | succ d ih =>
      intro y hanc hd
      have hne_xy : x ≠ y := by
        intro h
        subst h
        rw [SimpleGraph.dist_self] at hd
        omega
      have hy_ne_root : y ≠ root := by
        intro hyr
        subst hyr
        exact hne_xy ((btSubgraph_isTree ht).isAncestor_root_iff.mp hanc)
      have hanc_or :=
        ((btSubgraph_isTree ht).isAncestor_iff_eq_or_isAncestor_treeParent hy_ne_root).mp hanc
      have hanc_p :
          (btSubgraph_isTree ht).IsAncestor root x ((btSubgraph_isTree ht).treeParent root y) :=
        hanc_or.resolve_left hne_xy
      have hpy : btParentChild (.node a l r) ((btSubgraph_isTree ht).treeParent root y).1 y.1 :=
        (btSubgraph_isChild_iff ht).mp ((btSubgraph_isTree ht).isChild_treeParent hy_ne_root)
      have hdist_p : (btSubgraph (.node a l r)).dist x
          ((btSubgraph_isTree ht).treeParent root y) = d := by
        have h1 := (btSubgraph_isTree ht).isAncestor_iff_dist_add_dist_eq.mp hanc
        have h2 := (btSubgraph_isTree ht).isAncestor_iff_dist_add_dist_eq.mp hanc_p
        have h3 := (btSubgraph_isTree ht).vertexLength_treeParent_add_one hy_ne_root
        simp only [SimpleGraph.vertexLength_def] at h3
        omega
      exact btIsAnc_trans ht (ih _ hanc_p hdist_p) (btIsAnc_of_btParentChild hpy)
  · exact btSubgraph_isAncestor_of_btIsAnc ht

/-- If `x` is an ancestor of `y` in a label-distinct `BinaryTree`, their graph distance equals
`btDepth t y - btDepth t x`. -/
theorem btSubgraph_dist_of_btIsAnc [DecidableEq α] {a : α} {l r : BinaryTree α}
    (ht : btNodup (.node a l r)) {x y : {z : α // z ∈ btNodes (.node a l r)}}
    (hanc : btIsAnc (.node a l r) x.1 y.1) :
    (btSubgraph (.node a l r)).dist x y =
      btDepth (.node a l r) y.1 - btDepth (.node a l r) x.1 := by
  have h1 := (btSubgraph_isTree ht).isAncestor_iff_dist_add_dist_eq.mp
    ((btSubgraph_isAncestor_iff ht).mpr hanc)
  rw [btSubgraph_dist_root ht x, btSubgraph_dist_root ht y] at h1
  omega

/-- Every nonempty label-distinct `BinaryTree` induces a rooted binary tree at its root. -/
theorem btSubgraph_isRootedBinaryTree {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r)) :
    IsRootedBinaryTree (btSubgraph (.node a l r)) (btSubgraph_isTree ht)
      ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩ := by
  rw [isRootedBinaryTree_iff]
  intro w
  have himg : Subtype.val '' ((btSubgraph_isTree ht).children
      ⟨a, mem_btNodes_node.mpr (Or.inl rfl)⟩ w) ⊆
      {y : α | btParentChild (.node a l r) w.1 y} := by
    rintro y ⟨v, hv, rfl⟩
    exact (btSubgraph_isChild_iff ht).mp hv
  rw [← Set.InjOn.encard_image (Subtype.val_injective.injOn)]
  exact (Set.encard_le_encard himg).trans (encard_btParentChild_le_two ht w.1)

/-- Every nonempty label-distinct `BinaryTree` induces a binary tree (maximum degree `≤ 3`). -/
theorem btSubgraph_isBinaryTree {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r)) :
    IsBinaryTree (btSubgraph (.node a l r)) :=
  (btSubgraph_isRootedBinaryTree ht).isBinaryTree

/-- Canonical graph isomorphism between `btSubgraph t` and `btGraph t` when `t` covers all of
`α`. -/
def btSubgraphIsoGraph {t : BinaryTree α} (hcov : ∀ x : α, x ∈ btNodes t) :
    btSubgraph t ≃g btGraph t where
  toFun v := v.1
  invFun x := ⟨x, hcov x⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Full-vertex-set specialization: a label-distinct `BinaryTree` covering `α` induces a tree
directly on `α`. -/
theorem btGraph_isTree {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r))
    (hcov : ∀ x : α, x ∈ btNodes (.node a l r)) :
    (btGraph (.node a l r)).IsTree :=
  (btSubgraphIsoGraph hcov).isTree_iff.mp (btSubgraph_isTree ht)

/-- Full-vertex-set specialization: a label-distinct `BinaryTree` covering `α` induces a binary
tree directly on `α`. -/
theorem btGraph_isBinaryTree {a : α} {l r : BinaryTree α} (ht : btNodup (.node a l r))
    (hcov : ∀ x : α, x ∈ btNodes (.node a l r)) :
    IsBinaryTree (btGraph (.node a l r)) :=
  (btSubgraph_isBinaryTree ht).of_iso (btSubgraphIsoGraph hcov)

/-- Distance equality between `btGraph t` and `btSubgraph t` under full coverage. -/
theorem btGraph_dist_eq_btSubgraph_dist {t : BinaryTree α} (hcov : ∀ x : α, x ∈ btNodes t)
    (x y : α) :
    (btGraph t).dist x y = (btSubgraph t).dist ⟨x, hcov x⟩ ⟨y, hcov y⟩ := by
  have hed := (btSubgraphIsoGraph hcov).edist_eq ⟨x, hcov x⟩ ⟨y, hcov y⟩
  change ((btGraph t).edist ((btSubgraphIsoGraph hcov) ⟨x, hcov x⟩)
    ((btSubgraphIsoGraph hcov) ⟨y, hcov y⟩)).toNat =
    ((btSubgraph t).edist ⟨x, hcov x⟩ ⟨y, hcov y⟩).toNat
  rw [hed]

/-- Distance from root in `btGraph (.node a l r)` under full coverage. -/
theorem btGraph_dist_root [DecidableEq α] {a : α} {l r : BinaryTree α}
    (ht : btNodup (.node a l r)) (hcov : ∀ x : α, x ∈ btNodes (.node a l r)) (x : α) :
    (btGraph (.node a l r)).dist a x = btDepth (.node a l r) x := by
  rw [btGraph_dist_eq_btSubgraph_dist hcov a x]
  exact btSubgraph_dist_root ht ⟨x, hcov x⟩

/-- Ancestor-descendant distance in `btGraph (.node a l r)` under full coverage. -/
theorem btGraph_dist_of_btIsAnc [DecidableEq α] {a : α} {l r : BinaryTree α}
    (ht : btNodup (.node a l r)) (hcov : ∀ x : α, x ∈ btNodes (.node a l r))
    {x y : α} (hanc : btIsAnc (.node a l r) x y) :
    (btGraph (.node a l r)).dist x y =
      btDepth (.node a l r) y - btDepth (.node a l r) x := by
  rw [btGraph_dist_eq_btSubgraph_dist hcov x y]
  exact btSubgraph_dist_of_btIsAnc ht hanc

/-- Subtree predicate: `s` occurs as a subtree inside `t`. -/
def IsSubtree : BinaryTree α → BinaryTree α → Prop
  | s, .nil => s = .nil
  | s, .node a l r => s = .node a l r ∨ IsSubtree s l ∨ IsSubtree s r

theorem isSubtree_nil_iff {s : BinaryTree α} : IsSubtree s .nil ↔ s = .nil :=
  Iff.rfl

theorem isSubtree_node_iff {s l r : BinaryTree α} {a : α} :
    IsSubtree s (.node a l r) ↔ s = .node a l r ∨ IsSubtree s l ∨ IsSubtree s r :=
  Iff.rfl

theorem IsSubtree.refl (t : BinaryTree α) : IsSubtree t t := by
  cases t with
  | nil => rfl
  | node a l r => exact Or.inl rfl

theorem IsSubtree.of_left {s l r : BinaryTree α} {a : α} (h : IsSubtree s l) :
    IsSubtree s (.node a l r) :=
  Or.inr (Or.inl h)

theorem IsSubtree.of_right {s l r : BinaryTree α} {a : α} (h : IsSubtree s r) :
    IsSubtree s (.node a l r) :=
  Or.inr (Or.inr h)

theorem IsSubtree.mem_btNodes {s t : BinaryTree α} (h : IsSubtree s t) {x : α}
    (hx : x ∈ btNodes s) : x ∈ btNodes t := by
  induction t with
  | nil =>
    rw [h] at hx
    exact hx
  | node a l r ihl ihr =>
    rcases h with rfl | hl | hr
    · exact hx
    · exact mem_btNodes_node.mpr (Or.inr (Or.inl (ihl hl)))
    · exact mem_btNodes_node.mpr (Or.inr (Or.inr (ihr hr)))

theorem IsSubtree.nodup {s t : BinaryTree α} (h : IsSubtree s t) (ht : btNodup t) :
    btNodup s := by
  induction t with
  | nil =>
    rw [h]
    exact ht
  | node a l r ihl ihr =>
    rcases h with rfl | hl | hr
    · exact ht
    · exact ihl hl ht.left
    · exact ihr hr ht.right

theorem IsSubtree.btIsAnc_of_mem {a : α} {sl sr t : BinaryTree α}
    (h : IsSubtree (.node a sl sr) t) {x : α} (hx : x ∈ btNodes (.node a sl sr)) :
    btIsAnc t a x := by
  induction t with
  | nil => cases h
  | node b l r ihl ihr =>
    rcases h with heq | hl | hr
    · rw [← heq]
      exact btIsAnc_root hx
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

theorem IsSubtree.mem_of_btIsAnc {a : α} {sl sr t : BinaryTree α}
    (h : IsSubtree (.node a sl sr) t) (ht : btNodup t) {x : α} (hanc : btIsAnc t a x) :
    x ∈ btNodes (.node a sl sr) := by
  induction t with
  | nil => cases h
  | node b l r ihl ihr =>
    rcases h with heq | hl | hr
    · rw [heq]
      exact btIsAnc_mem_right hanc
    · have ha : a ∈ btNodes l := hl.mem_btNodes (mem_btNodes_node.mpr (Or.inl rfl))
      rcases hanc with ⟨hab, _⟩ | hlanc | hranc
      · exact False.elim (ht.notMem_left (hab ▸ ha))
      · exact ihl hl ht.left hlanc
      · exact False.elim (ht.disjoint ha (btIsAnc_mem_left hranc))
    · have ha : a ∈ btNodes r := hr.mem_btNodes (mem_btNodes_node.mpr (Or.inl rfl))
      rcases hanc with ⟨hab, _⟩ | hlanc | hranc
      · exact False.elim (ht.notMem_right (hab ▸ ha))
      · exact False.elim (ht.disjoint (btIsAnc_mem_left hlanc) ha)
      · exact ihr hr ht.right hranc

theorem IsSubtree.btDepth_add [DecidableEq α] {a : α} {sl sr t : BinaryTree α}
    (h : IsSubtree (.node a sl sr) t) (ht : btNodup t) {x : α}
    (hx : x ∈ btNodes (.node a sl sr)) :
    btDepth t x = btDepth t a + btDepth (.node a sl sr) x := by
  induction t with
  | nil => cases h
  | node b l r ihl ihr =>
    rcases h with heq | hl | hr
    · cases heq
      simp
    · have ha : a ∈ btNodes l := hl.mem_btNodes (mem_btNodes_node.mpr (Or.inl rfl))
      have hx' : x ∈ btNodes l := hl.mem_btNodes hx
      rw [btDepth_node_left ht hx', btDepth_node_left ht ha, ihl hl ht.left]
      omega
    · have ha : a ∈ btNodes r := hr.mem_btNodes (mem_btNodes_node.mpr (Or.inl rfl))
      have hx' : x ∈ btNodes r := hr.mem_btNodes hx
      rw [btDepth_node_right ht hx', btDepth_node_right ht ha, ihr hr ht.right]
      omega

/-- Subtree cut separation (used in Section 2, `main.tex:581`): if `s = .node r_s sl sr` is a
subtree of `t`, `x ∈ btNodes s`, and `y ∉ btNodes s`, then any path between `x` and `y` in
`btGraph t` traverses `r_s`, so `dist(x, y) ≥ btDepth s x`. -/
theorem btGraph_dist_ge_btDepth_of_outside_subtree [DecidableEq α] {r_t r_s : α}
    {lt rt sl sr : BinaryTree α}
    (ht : btNodup (.node r_t lt rt)) (hcov : ∀ z : α, z ∈ btNodes (.node r_t lt rt))
    (hsub : IsSubtree (.node r_s sl sr) (.node r_t lt rt))
    {x y : α} (hx : x ∈ btNodes (.node r_s sl sr)) (hy : y ∉ btNodes (.node r_s sl sr)) :
    btDepth (.node r_s sl sr) x ≤ (btGraph (.node r_t lt rt)).dist x y := by
  let t := BinaryTree.node r_t lt rt
  let G := btSubgraph t
  have hT : G.IsTree := btSubgraph_isTree ht
  let root : {z : α // z ∈ btNodes t} := ⟨r_t, hcov r_t⟩
  let rs : {z : α // z ∈ btNodes t} := ⟨r_s, hcov r_s⟩
  let xv : {z : α // z ∈ btNodes t} := ⟨x, hcov x⟩
  let yv : {z : α // z ∈ btNodes t} := ⟨y, hcov y⟩
  have hrs_x : hT.IsAncestor root rs xv :=
    (btSubgraph_isAncestor_iff ht).mpr (IsSubtree.btIsAnc_of_mem hsub hx)
  have hnot_rs_y : ¬hT.IsAncestor root rs yv := by
    intro h
    exact hy (IsSubtree.mem_of_btIsAnc hsub ht ((btSubgraph_isAncestor_iff ht).mp h))
  have hrs_mem : rs ∈ (hT.uniquePath xv yv).support := by
    by_contra hno
    let w : G.Walk root xv := (hT.uniquePath root yv).append (hT.uniquePath xv yv).reverse
    have hno_w : rs ∉ w.support := by
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
      rintro (h1 | h2)
      · exact hnot_rs_y h1
      · exact hno h2
    have hbypass_eq : w.toPath.1 = hT.uniquePath root xv :=
      hT.uniquePath_eq_of_isPath w.toPath.2
    have hrs_in_bypass : rs ∈ w.toPath.1.support := by
      rw [hbypass_eq]
      exact hrs_x
    exact hno_w (Walk.support_bypass_subset_support w hrs_in_bypass)
  have hdist_add := hT.dist_add_dist_eq_of_mem_uniquePath_support hrs_mem
  have hdist_rs_x : G.dist rs xv = btDepth (.node r_s sl sr) x := by
    rw [btSubgraph_dist_of_btIsAnc ht (IsSubtree.btIsAnc_of_mem hsub hx)]
    change btDepth (.node r_t lt rt) x - btDepth (.node r_t lt rt) r_s =
      btDepth (.node r_s sl sr) x
    rw [IsSubtree.btDepth_add hsub ht hx]
    omega
  rw [btGraph_dist_eq_btSubgraph_dist hcov x y]
  change btDepth (.node r_s sl sr) x ≤ G.dist xv yv
  rw [← hdist_add, SimpleGraph.dist_comm (u := xv) (v := rs), hdist_rs_x]
  exact Nat.le_add_right _ _

end GraphRealization

end Papers.arxiv_2604_20786
