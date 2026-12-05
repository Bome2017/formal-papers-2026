module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, Jean Cardinal,
   John Iacono, László Kozma, "The chromatic number of the associahedron: simple and
   logarithmic", arXiv:2610.11426, https://arxiv.org/abs/2610.11426. Original paper copyright
   (c) 2026 Benjamin Aram Berendsohn, Jean Cardinal, John Iacono, László Kozma, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Tamari
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Associahedron Graph and Tree-Coloring Definitions

This module defines the $(n-1)$-dimensional associahedron graph on rooted binary trees with $n$
internal nodes (`BinaryTree.treesOfNumNodesEq n`) using single tree rotations
(`BinaryTree.RotationStep`), together with the node-level invariants and first two color components
from the Preliminaries of Berendsohn, Cardinal, Iacono, and Kozma (`arXiv:2610.11426`):

* subtree sizes $s_T(x)$ (`subtreeSize`),
* left-heavy nodes $L(T)$ (`leftHeavySet`) and left color $c_\ell(T) = |L(T)| \bmod 3$
  (`leftColor`),
* heavy children $H(T)$ (`heavyChildSet`), heavy log-sum $\sum_{x \in H(T)} \log_2 s_T(x)$
  (`heavyLogSum`), and heavy child color $c_h(T)$ (`heavyColor`).

Heavy paths $P(T)$, path color $c_p(T)$, and the combined color $c(T)$ are defined in
`Papers.arxiv_2610_11426.HeavyPaths`.

## Main declarations

* `Papers.arxiv_2610_11426.associahedronGraph`: the $(n-1)$-dimensional associahedron graph on
  `BinaryTree.treesOfNumNodesEq n` with single-rotation adjacency.
* `Papers.arxiv_2610_11426.card_associahedronGraph_vertices`: vertex count equals `catalan n`.
* `Papers.arxiv_2610_11426.nodes`, `Papers.arxiv_2610_11426.subtreeSize`,
  `Papers.arxiv_2610_11426.leftHeavySet`, `Papers.arxiv_2610_11426.leftColor`: node addresses,
  subtree sizes $s_T(x)$, left-heavy node set $L(T)$, and left color $c_\ell(T)$.
* `Papers.arxiv_2610_11426.heavyChild?`, `Papers.arxiv_2610_11426.heavyChildSet`,
  `Papers.arxiv_2610_11426.heavyLogSum`, `Papers.arxiv_2610_11426.heavyModulus`,
  `Papers.arxiv_2610_11426.heavyColor`: heavy children $H(T)$ and heavy child color $c_h(T)$.
-/

@[expose] public section

namespace Papers.arxiv_2610_11426

open Finset PaperLib
open scoped BinaryTree

/-! ### The $(n-1)$-dimensional associahedron graph -/

/-- A single rotation changes the underlying binary tree. -/
theorem rotationStep_ne {t t' : BinaryTree Unit} (h : BinaryTree.RotationStep t t') :
    t ≠ t' := by
  intro heq
  subst heq
  have hlt := h.toPalloVec_lt
  simp at hlt

/-- The graph of the $(n-1)$-dimensional associahedron: vertices are rooted binary trees with $n$
internal nodes (`BinaryTree.treesOfNumNodesEq n`), and two trees are adjacent iff they differ by a
single rotation (`BinaryTree.RotationStep` in either direction). -/
def associahedronGraph (n : ℕ) : SimpleGraph (BinaryTree.treesOfNumNodesEq n) where
  Adj t t' := BinaryTree.RotationStep t.1 t'.1 ∨ BinaryTree.RotationStep t'.1 t.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun t h => by
    rcases h with h | h <;> exact rotationStep_ne h rfl⟩

/-- Characterization of adjacency in `associahedronGraph`. -/
@[simp]
theorem associahedronGraph_adj_iff {n : ℕ} (t t' : BinaryTree.treesOfNumNodesEq n) :
    (associahedronGraph n).Adj t t' ↔
      BinaryTree.RotationStep t.1 t'.1 ∨ BinaryTree.RotationStep t'.1 t.1 :=
  Iff.rfl

/-- The $(n-1)$-dimensional associahedron has $C_n$ vertices, where $C_n$ is the $n$-th Catalan
number. -/
theorem card_associahedronGraph_vertices (n : ℕ) :
    Fintype.card (BinaryTree.treesOfNumNodesEq n) = catalan n := by
  rw [Fintype.card_coe, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-! ### Internal node addresses and subtree sizes -/

/-- The finite set of internal node addresses of a rooted binary tree, represented as paths from
the root (`false` = left child, `true` = right child). -/
def nodes : BinaryTree Unit → Finset (List Bool)
  | .nil => ∅
  | .node () l r =>
      insert [] ((nodes l).image (false :: ·) ∪ (nodes r).image (true :: ·))

@[simp]
theorem nodes_nil : nodes .nil = ∅ := rfl

theorem nodes_node (l r : BinaryTree Unit) :
    nodes (l △ r) = insert [] ((nodes l).image (false :: ·) ∪ (nodes r).image (true :: ·)) :=
  rfl

/-- Membership characterization for `nodes (l △ r)`. -/
theorem mem_nodes_node_iff (l r : BinaryTree Unit) (x : List Bool) :
    x ∈ nodes (l △ r) ↔
      x = [] ∨ (∃ p ∈ nodes l, x = false :: p) ∨ (∃ p ∈ nodes r, x = true :: p) := by
  simp only [nodes_node, mem_insert, mem_union, mem_image, eq_comm]

@[simp]
theorem nil_mem_nodes_node (l r : BinaryTree Unit) : [] ∈ nodes (l △ r) := by
  simp [nodes_node]

@[simp]
theorem cons_false_mem_nodes_node {l r : BinaryTree Unit} {p : List Bool} :
    (false :: p) ∈ nodes (l △ r) ↔ p ∈ nodes l := by
  simp [nodes_node]

@[simp]
theorem cons_true_mem_nodes_node {l r : BinaryTree Unit} {p : List Bool} :
    (true :: p) ∈ nodes (l △ r) ↔ p ∈ nodes r := by
  simp [nodes_node]

/-- The number of node addresses equals `BinaryTree.numNodes`. -/
theorem card_nodes_eq_numNodes (t : BinaryTree Unit) : (nodes t).card = t.numNodes := by
  induction t using BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl ihr =>
    rw [nodes_node, card_insert_of_notMem, card_union_of_disjoint,
      card_image_of_injective _ (List.cons_injective),
      card_image_of_injective _ (List.cons_injective), ihl, ihr]
    · simp [BinaryTree.numNodes]
    · rw [Finset.disjoint_left]
      intro x hx hy
      rcases mem_image.mp hx with ⟨_, _, rfl⟩
      rcases mem_image.mp hy with ⟨_, _, h⟩
      exact Bool.noConfusion (List.cons.inj h).1
    · simp

/-- The subtree of `t` rooted at address `x` (returning `.nil` if `x` is not a node of `t`). -/
def subtreeAt : BinaryTree Unit → List Bool → BinaryTree Unit
  | t, [] => t
  | .nil, _ :: _ => .nil
  | .node () l _, false :: p => subtreeAt l p
  | .node () _ r, true :: p => subtreeAt r p

@[simp]
theorem subtreeAt_nil_path (t : BinaryTree Unit) : subtreeAt t [] = t := by
  cases t <;> rfl

@[simp]
theorem subtreeAt_nil_tree (x : List Bool) : subtreeAt .nil x = .nil := by
  cases x <;> rfl

@[simp]
theorem subtreeAt_node_false (l r : BinaryTree Unit) (p : List Bool) :
    subtreeAt (l △ r) (false :: p) = subtreeAt l p := rfl

@[simp]
theorem subtreeAt_node_true (l r : BinaryTree Unit) (p : List Bool) :
    subtreeAt (l △ r) (true :: p) = subtreeAt r p := rfl

/-- The subtree size $s_T(x)$: the number of internal nodes in the subtree of `x` in `t`. -/
def subtreeSize (t : BinaryTree Unit) (x : List Bool) : ℕ :=
  (subtreeAt t x).numNodes

/-- Definitional expansion of `subtreeSize`. -/
theorem subtreeSize_def (t : BinaryTree Unit) (x : List Bool) :
    subtreeSize t x = (subtreeAt t x).numNodes := rfl

@[simp]
theorem subtreeSize_nil_path (t : BinaryTree Unit) : subtreeSize t [] = t.numNodes := by
  simp [subtreeSize]

@[simp]
theorem subtreeSize_node_false (l r : BinaryTree Unit) (p : List Bool) :
    subtreeSize (l △ r) (false :: p) = subtreeSize l p := rfl

@[simp]
theorem subtreeSize_node_true (l r : BinaryTree Unit) (p : List Bool) :
    subtreeSize (l △ r) (true :: p) = subtreeSize r p := rfl

/-- Every internal node address `x ∈ nodes t` has positive subtree size $s_T(x) \ge 1$. -/
theorem subtreeSize_pos_of_mem_nodes {t : BinaryTree Unit} {x : List Bool} (hx : x ∈ nodes t) :
    0 < subtreeSize t x := by
  induction t using BinaryTree.unitRecOn generalizing x with
  | base => simp at hx
  | ind l r ihl ihr =>
    cases x with
    | nil => simp [subtreeSize, BinaryTree.numNodes]
    | cons b p =>
      cases b with
      | false => exact ihl (cons_false_mem_nodes_node.mp hx)
      | true => exact ihr (cons_true_mem_nodes_node.mp hx)

/-- An address `x` belongs to `nodes t` iff its subtree in `t` is nonempty. -/
theorem mem_nodes_iff_subtreeAt_ne_nil {t : BinaryTree Unit} {x : List Bool} :
    x ∈ nodes t ↔ subtreeAt t x ≠ .nil := by
  induction t using BinaryTree.unitRecOn generalizing x with
  | base => simp
  | ind l r ihl ihr =>
    cases x with
    | nil => simp
    | cons b p =>
      cases b with
      | false => simpa using ihl (x := p)
      | true => simpa using ihr (x := p)

/-! ### Left-heavy nodes $L(T)$ and left color $c_\ell(T)$ -/

/-- A node `x` of `t` is *left-heavy* if its left subtree has strictly more nodes than its right
subtree; otherwise it is *right-heavy*. -/
def isLeftHeavyAt (t : BinaryTree Unit) (x : List Bool) : Bool :=
  match subtreeAt t x with
  | .nil => false
  | .node () l r => decide (r.numNodes < l.numNodes)

@[simp]
theorem isLeftHeavyAt_root (l r : BinaryTree Unit) :
    isLeftHeavyAt (l △ r) [] = decide (r.numNodes < l.numNodes) := rfl

@[simp]
theorem isLeftHeavyAt_node_false (l r : BinaryTree Unit) (p : List Bool) :
    isLeftHeavyAt (l △ r) (false :: p) = isLeftHeavyAt l p := rfl

@[simp]
theorem isLeftHeavyAt_node_true (l r : BinaryTree Unit) (p : List Bool) :
    isLeftHeavyAt (l △ r) (true :: p) = isLeftHeavyAt r p := rfl

/-- The set $L(T)$ of left-heavy internal nodes in `t`. -/
def leftHeavySet (t : BinaryTree Unit) : Finset (List Bool) :=
  (nodes t).filter (fun x => isLeftHeavyAt t x)

@[simp]
theorem leftHeavySet_nil : leftHeavySet .nil = ∅ := rfl

@[simp]
theorem mem_leftHeavySet_iff {t : BinaryTree Unit} {x : List Bool} :
    x ∈ leftHeavySet t ↔ x ∈ nodes t ∧ isLeftHeavyAt t x = true := by
  simp [leftHeavySet]

/-- The left color $c_\ell(T) = |L(T)| \bmod 3$. -/
def leftColor (t : BinaryTree Unit) : ℕ :=
  (leftHeavySet t).card % 3

/-- Definitional expansion of `leftColor`. -/
theorem leftColor_def (t : BinaryTree Unit) :
    leftColor t = (leftHeavySet t).card % 3 := rfl

/-- Recursive count of left-heavy internal nodes in `t`. -/
def leftHeavyCount : BinaryTree Unit → ℕ
  | .nil => 0
  | .node () l r =>
      (if r.numNodes < l.numNodes then 1 else 0) + leftHeavyCount l + leftHeavyCount r

@[simp]
theorem leftHeavyCount_nil : leftHeavyCount .nil = 0 := rfl

@[simp]
theorem leftHeavyCount_node (l r : BinaryTree Unit) :
    leftHeavyCount (l △ r) =
      (if r.numNodes < l.numNodes then 1 else 0) + leftHeavyCount l + leftHeavyCount r := rfl

/-- The cardinality of $L(T)$ equals `leftHeavyCount t`. -/
theorem card_leftHeavySet_eq (t : BinaryTree Unit) :
    (leftHeavySet t).card = leftHeavyCount t := by
  induction t using BinaryTree.unitRecOn with
  | base => simp [leftHeavySet]
  | ind l r ihl ihr =>
    have hsplit : leftHeavySet (l △ r) =
        (if r.numNodes < l.numNodes then {[]} else ∅) ∪
          ((leftHeavySet l).image (false :: ·) ∪ (leftHeavySet r).image (true :: ·)) := by
      ext x
      cases x with
      | nil => by_cases h : r.numNodes < l.numNodes <;> simp [leftHeavySet, h]
      | cons b p =>
        cases b with
        | false => by_cases h : r.numNodes < l.numNodes <;> simp [leftHeavySet, h]
        | true => by_cases h : r.numNodes < l.numNodes <;> simp [leftHeavySet, h]
    rw [hsplit, card_union_of_disjoint, card_union_of_disjoint,
      card_image_of_injective _ (List.cons_injective),
      card_image_of_injective _ (List.cons_injective), ihl, ihr]
    · by_cases h : r.numNodes < l.numNodes <;> simp [h, Nat.add_assoc]
    · rw [Finset.disjoint_left]
      intro x hx hy
      rcases mem_image.mp hx with ⟨_, _, rfl⟩
      rcases mem_image.mp hy with ⟨_, _, h⟩
      exact Bool.noConfusion (List.cons.inj h).1
    · rw [Finset.disjoint_left]
      intro x hx hy
      have hx' : x = [] := by
        split_ifs at hx with h
        · exact mem_singleton.mp hx
        · simp at hx
      subst hx'
      simp at hy

/-- `leftColor t` equals `leftHeavyCount t % 3`. -/
theorem leftColor_eq_mod (t : BinaryTree Unit) :
    leftColor t = leftHeavyCount t % 3 := by
  rw [leftColor, card_leftHeavySet_eq]

/-- `leftColor t` lies in `{0, 1, 2}`. -/
theorem leftColor_lt (t : BinaryTree Unit) : leftColor t < 3 :=
  Nat.mod_lt _ (by decide)

/-! ### Heavy children $H(T)$ and heavy child color $c_h(T)$ -/

/-- The heavy child of a nonleaf internal node `x` in `t`: its left child if `x` is left-heavy,
its right child if `x` is right-heavy and has a nonempty right subtree, and `none` for leaf nodes
(or addresses outside `nodes t`). -/
def heavyChild? (t : BinaryTree Unit) (x : List Bool) : Option (List Bool) :=
  match subtreeAt t x with
  | .nil => none
  | .node () l r =>
      if r.numNodes < l.numNodes then some (x ++ [false])
      else if 0 < r.numNodes then some (x ++ [true])
      else none

@[simp]
theorem heavyChild?_root (l r : BinaryTree Unit) :
    heavyChild? (l △ r) [] =
      if r.numNodes < l.numNodes then some [false]
      else if 0 < r.numNodes then some [true]
      else none := rfl

@[simp]
theorem heavyChild?_node_false (l r : BinaryTree Unit) (p : List Bool) :
    heavyChild? (l △ r) (false :: p) = (heavyChild? l p).map (false :: ·) := by
  unfold heavyChild?
  rw [subtreeAt_node_false]
  cases h : subtreeAt l p with
  | nil => rfl
  | node u l' r' =>
    cases u
    dsimp only
    split_ifs <;> rfl

@[simp]
theorem heavyChild?_node_true (l r : BinaryTree Unit) (p : List Bool) :
    heavyChild? (l △ r) (true :: p) = (heavyChild? r p).map (true :: ·) := by
  unfold heavyChild?
  rw [subtreeAt_node_true]
  cases h : subtreeAt r p with
  | nil => rfl
  | node u l' r' =>
    cases u
    dsimp only
    split_ifs <;> rfl

/-- The heavy child of a node in `t` (when present) belongs to `nodes t`. -/
theorem mem_nodes_of_heavyChild?_eq_some {t : BinaryTree Unit} {x y : List Bool}
    (hx : x ∈ nodes t) (hy : heavyChild? t x = some y) : y ∈ nodes t := by
  induction t using BinaryTree.unitRecOn generalizing x y with
  | base => simp at hx
  | ind l r ihl ihr =>
    cases x with
    | nil =>
      rw [heavyChild?_root] at hy
      split_ifs at hy with hlr hr
      · cases hy
        have hl : l ≠ .nil := by
          intro h; subst h; simp at hlr
        simpa [mem_nodes_iff_subtreeAt_ne_nil] using hl
      · cases hy
        have hr' : r ≠ .nil := by
          intro h; subst h; simp at hr
        simpa [mem_nodes_iff_subtreeAt_ne_nil] using hr'
    | cons b p =>
      cases b with
      | false =>
        rw [heavyChild?_node_false, Option.map_eq_some_iff] at hy
        rcases hy with ⟨q, hq, rfl⟩
        exact cons_false_mem_nodes_node.mpr (ihl (cons_false_mem_nodes_node.mp hx) hq)
      | true =>
        rw [heavyChild?_node_true, Option.map_eq_some_iff] at hy
        rcases hy with ⟨q, hq, rfl⟩
        exact cons_true_mem_nodes_node.mpr (ihr (cons_true_mem_nodes_node.mp hx) hq)

/-- The set $H(T)$ of all heavy children of nonleaf nodes in `t`. -/
def heavyChildSet (t : BinaryTree Unit) : Finset (List Bool) :=
  (nodes t).biUnion fun x => (heavyChild? t x).toFinset

/-- Membership characterization for $H(T)$. -/
theorem mem_heavyChildSet_iff {t : BinaryTree Unit} {y : List Bool} :
    y ∈ heavyChildSet t ↔ ∃ x ∈ nodes t, heavyChild? t x = some y := by
  simp [heavyChildSet]

/-- Every heavy child in $H(T)$ is an internal node of `t`. -/
theorem heavyChildSet_subset_nodes (t : BinaryTree Unit) : heavyChildSet t ⊆ nodes t := by
  intro y hy
  rcases mem_heavyChildSet_iff.mp hy with ⟨x, hx, hxy⟩
  exact mem_nodes_of_heavyChild?_eq_some hx hxy

/-- Every heavy child $y \in H(T)$ has positive subtree size $s_T(y) \ge 1$. -/
theorem subtreeSize_pos_of_mem_heavyChildSet {t : BinaryTree Unit} {y : List Bool}
    (hy : y ∈ heavyChildSet t) : 0 < subtreeSize t y :=
  subtreeSize_pos_of_mem_nodes (heavyChildSet_subset_nodes t hy)

/-- The heavy-child log-sum $\sum_{x \in H(T)} \log_2 s_T(x)$. -/
noncomputable def heavyLogSum (t : BinaryTree Unit) : ℝ :=
  ∑ x ∈ heavyChildSet t, Real.logb 2 (subtreeSize t x : ℝ)

/-- Every term in `heavyLogSum t` is nonnegative, so `0 ≤ heavyLogSum t`. -/
theorem heavyLogSum_nonneg (t : BinaryTree Unit) : 0 ≤ heavyLogSum t := by
  apply Finset.sum_nonneg
  intro x hx
  have hpos : (1 : ℝ) ≤ (subtreeSize t x : ℝ) := by
    exact_mod_cast subtreeSize_pos_of_mem_heavyChildSet hx
  exact Real.logb_nonneg (by norm_num) hpos

/-- The modulus $\lceil \log_2 n + 1 \rceil$ used in the heavy child color $c_h(T)$. -/
noncomputable def heavyModulus (n : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 (n : ℝ) + 1)

/-- Definitional expansion of `heavyModulus`. -/
theorem heavyModulus_def (n : ℕ) :
    heavyModulus n = Nat.ceil (Real.logb 2 (n : ℝ) + 1) := rfl

/-- For $n \ge 1$, the modulus $\lceil \log_2 n + 1 \rceil$ is positive. -/
theorem heavyModulus_pos {n : ℕ} (hn : 0 < n) : 0 < heavyModulus n := by
  unfold heavyModulus
  have hlog : 0 ≤ Real.logb 2 (n : ℝ) := by
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast hn
  have hpos : (0 : ℝ) < Real.logb 2 (n : ℝ) + 1 := by linarith
  exact Nat.ceil_pos.mpr hpos

/-- For $n \ge 1$, $\lceil \log_2 n + 1 \rceil = \lceil \log_2 n \rceil + 1$. -/
theorem heavyModulus_eq_ceil_add_one {n : ℕ} (hn : 0 < n) :
    heavyModulus n = Nat.ceil (Real.logb 2 (n : ℝ)) + 1 := by
  unfold heavyModulus
  have hlog : 0 ≤ Real.logb 2 (n : ℝ) := by
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast hn
  exact Nat.ceil_add_one hlog

/-- For $n \ge 1$, $\lceil \log_2 n + 1 \rceil < \log_2 n + 2$. -/
theorem heavyModulus_lt_real {n : ℕ} (hn : 0 < n) :
    (heavyModulus n : ℝ) < Real.logb 2 (n : ℝ) + 2 := by
  unfold heavyModulus
  have hlog : 0 ≤ Real.logb 2 (n : ℝ) := by
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast hn
  have := Nat.ceil_lt_add_one (a := Real.logb 2 (n : ℝ) + 1) (by linarith)
  linarith

/-- The heavy child color
$c_h(T) = \lceil \sum_{x \in H(T)} \log_2 s_T(x) \rceil \bmod \lceil \log_2 n + 1 \rceil$. -/
noncomputable def heavyColor (n : ℕ) (t : BinaryTree Unit) : ℕ :=
  Nat.ceil (heavyLogSum t) % heavyModulus n

/-- Definitional expansion of `heavyColor`. -/
theorem heavyColor_def (n : ℕ) (t : BinaryTree Unit) :
    heavyColor n t = Nat.ceil (heavyLogSum t) % heavyModulus n := rfl

/-- For $n \ge 1$, `heavyColor n t < heavyModulus n`. -/
theorem heavyColor_lt {n : ℕ} (hn : 0 < n) (t : BinaryTree Unit) :
    heavyColor n t < heavyModulus n :=
  Nat.mod_lt _ (heavyModulus_pos hn)

/-- Recursive computation of $\sum_{x \in H(T)} \log_2 s_T(x)$. -/
noncomputable def heavyLogSumRec : BinaryTree Unit → ℝ
  | .nil => 0
  | .node () l r =>
      (if r.numNodes < l.numNodes then Real.logb 2 (l.numNodes : ℝ)
       else if 0 < r.numNodes then Real.logb 2 (r.numNodes : ℝ)
       else 0) + heavyLogSumRec l + heavyLogSumRec r

@[simp]
theorem heavyLogSumRec_nil : heavyLogSumRec .nil = 0 := rfl

@[simp]
theorem heavyLogSumRec_node (l r : BinaryTree Unit) :
    heavyLogSumRec (l △ r) =
      (if r.numNodes < l.numNodes then Real.logb 2 (l.numNodes : ℝ)
       else if 0 < r.numNodes then Real.logb 2 (r.numNodes : ℝ)
       else 0) + heavyLogSumRec l + heavyLogSumRec r := rfl

private lemma heavyChildSet_node (l r : BinaryTree Unit) :
    heavyChildSet (l △ r) =
      (if r.numNodes < l.numNodes then {[false]}
       else if 0 < r.numNodes then {[true]}
       else ∅) ∪
        ((heavyChildSet l).image (false :: ·) ∪ (heavyChildSet r).image (true :: ·)) := by
  ext y
  rw [mem_heavyChildSet_iff]
  constructor
  · rintro ⟨x, hx, hxy⟩
    cases x with
    | nil =>
      rw [heavyChild?_root] at hxy
      split_ifs at hxy with h1 h2
      · cases hxy; simp [h1]
      · cases hxy; simp [h1, h2]
    | cons b p =>
      cases b with
      | false =>
        rw [heavyChild?_node_false, Option.map_eq_some_iff] at hxy
        rcases hxy with ⟨q, hq, rfl⟩
        refine mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨q, ?_, rfl⟩))
        exact mem_heavyChildSet_iff.mpr ⟨p, cons_false_mem_nodes_node.mp hx, hq⟩
      | true =>
        rw [heavyChild?_node_true, Option.map_eq_some_iff] at hxy
        rcases hxy with ⟨q, hq, rfl⟩
        refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨q, ?_, rfl⟩))
        exact mem_heavyChildSet_iff.mpr ⟨p, cons_true_mem_nodes_node.mp hx, hq⟩
  · intro hy
    rcases mem_union.mp hy with hroot | hsub
    · refine ⟨[], nil_mem_nodes_node l r, ?_⟩
      rw [heavyChild?_root]
      split_ifs at hroot with h1 h2
      · rw [mem_singleton.mp hroot]; simp [h1]
      · rw [mem_singleton.mp hroot]; simp [h1, h2]
      · simp at hroot
    · rcases mem_union.mp hsub with hL | hR
      · rcases mem_image.mp hL with ⟨q, hq, rfl⟩
        rcases mem_heavyChildSet_iff.mp hq with ⟨p, hp, hpq⟩
        exact ⟨false :: p, cons_false_mem_nodes_node.mpr hp, by simp [hpq]⟩
      · rcases mem_image.mp hR with ⟨q, hq, rfl⟩
        rcases mem_heavyChildSet_iff.mp hq with ⟨p, hp, hpq⟩
        exact ⟨true :: p, cons_true_mem_nodes_node.mpr hp, by simp [hpq]⟩

private lemma nil_not_mem_heavyChildSet (t : BinaryTree Unit) : [] ∉ heavyChildSet t := by
  intro h
  rcases mem_heavyChildSet_iff.mp h with ⟨x, _, hx⟩
  unfold heavyChild? at hx
  cases hsub : subtreeAt t x with
  | nil => rw [hsub] at hx; simp at hx
  | node u l r =>
    cases u
    rw [hsub] at hx
    dsimp only at hx
    split_ifs at hx <;> simp at hx

/-- `heavyLogSum t` equals its structural recursion `heavyLogSumRec t`. -/
theorem heavyLogSum_eq_rec (t : BinaryTree Unit) : heavyLogSum t = heavyLogSumRec t := by
  induction t using BinaryTree.unitRecOn with
  | base => simp [heavyLogSum, heavyChildSet]
  | ind l r ihl ihr =>
    unfold heavyLogSum
    rw [heavyChildSet_node l r, sum_union, sum_union,
      sum_image (fun _ _ _ _ h => List.cons_injective h),
      sum_image (fun _ _ _ _ h => List.cons_injective h)]
    · have hL : (∑ x ∈ heavyChildSet l, Real.logb 2 (subtreeSize (l △ r) (false :: x) : ℝ)) =
          heavyLogSumRec l := by
        simpa [heavyLogSum] using ihl
      have hR : (∑ x ∈ heavyChildSet r, Real.logb 2 (subtreeSize (l △ r) (true :: x) : ℝ)) =
          heavyLogSumRec r := by
        simpa [heavyLogSum] using ihr
      rw [hL, hR, heavyLogSumRec_node]
      split_ifs with h1 h2
      · simp [add_assoc]
      · simp [add_assoc]
      · simp
    · rw [Finset.disjoint_left]
      intro x hx hy
      rcases mem_image.mp hx with ⟨_, _, rfl⟩
      rcases mem_image.mp hy with ⟨_, _, h⟩
      exact Bool.noConfusion (List.cons.inj h).1
    · rw [Finset.disjoint_left]
      intro x hx hy
      have hlen : x.length = 1 := by
        split_ifs at hx with h1 h2
        · rw [mem_singleton.mp hx]; rfl
        · rw [mem_singleton.mp hx]; rfl
        · simp at hx
      rcases mem_union.mp hy with hL | hR
      · rcases mem_image.mp hL with ⟨q, hq, rfl⟩
        have hqnil : q = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst hqnil
        exact nil_not_mem_heavyChildSet l hq
      · rcases mem_image.mp hR with ⟨q, hq, rfl⟩
        have hqnil : q = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst hqnil
        exact nil_not_mem_heavyChildSet r hq

end Papers.arxiv_2610_11426
