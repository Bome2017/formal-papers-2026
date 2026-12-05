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

public import CslibFrontier.DataStructure.SearchTree.Basic
public import CslibFrontier.DataStructure.SearchTree.Cost
public import CslibFrontier.DataStructure.SearchTree.Erase
public import CslibFrontier.DataStructure.AVLTree.Basic
public import Papers.arxiv_2601_03897.GP2
import Mathlib.Tactic.Linarith

/-!
# Abstract Binary Search Trees and Section 2 Specification

This module formalizes the abstract binary search tree (BST) model of Section 2 of
`arXiv:2601.03897` on top of Mathlib's `BinaryTree` and `CslibFrontier`'s
`Cslib.DataStructure.SearchTree` and `Cslib.DataStructure.AVLTree`.

## Main definitions

- `Op`: user instructions (`insert`, `search`, `delete`) and their GP 2 label encodings.
- `splitMax`, `eraseLeftMax`: Section 2 deletion replacing a two-child node by the largest key in
  its left subtree (LKCLS), matching the paper's `Case1`/`Case2`/`Case3` algorithm.
- `IsBalanced`, `IsPerfect`: height-balanced (sibling height difference at most 1) and fully
  balanced (perfect) binary trees from Sections 2 and 4.
- `execOp`, `execOps`: sequential reference semantics of instruction lists.
- `fig1BST`: the 6-node BST example from Figure 1 (`main.tex:58-75`).

## Main results

- `ordered_eraseLeftMax`, `elements_eraseLeftMax`, `elements_eraseLeftMax_eq_erase`:
  correctness of LKCLS deletion and equivalence of represented key sets with
  `Cslib.DataStructure.SearchTree.erase`.
- `height_le_two_mul_log_of_isBalanced`: logarithmic height bound for balanced BSTs via
  `Cslib.DataStructure.AVLTree.Valid.cachedHeight_le_two_mul_log`.
- `height_eq_log_of_isPerfect`: exact `Nat.log 2 (n + 1)` height for fully balanced trees.
-/

public section

namespace Papers.arxiv_2601_03897

open Cslib.DataStructure

/-- User instructions supported by the GP 2 program `bst` (Section 3, Input items 2–4). -/
public inductive Op where
  /-- Insert integer key `n` (label `"i":n`). -/
  | insert : ℤ → Op
  /-- Search for integer key `n` (label `"s":n`). -/
  | search : ℤ → Op
  /-- Delete integer key `n` (label `"d":n`). -/
  | delete : ℤ → Op
deriving DecidableEq, Repr

/-- GP 2 list label encoding of a user instruction. -/
@[expose] public def Op.toLabel : Op → Label
  | .insert n => [.char 'i', .int n]
  | .search n => [.char 's', .int n]
  | .delete n => [.char 'd', .int n]

/-- Operation tag character of a user instruction (`'i'`, `'s'`, or `'d'`). -/
@[expose] public def Op.tag : Op → Char
  | .insert _ => 'i'
  | .search _ => 's'
  | .delete _ => 'd'

/-- Integer key carried by a user instruction. -/
@[expose] public def Op.key : Op → ℤ
  | .insert n => n
  | .search n => n
  | .delete n => n

/-- `Op.toLabel` always equals `[.char op.tag, .int op.key]`. -/
@[simp]
public theorem Op.toLabel_eq (op : Op) : op.toLabel = [.char op.tag, .int op.key] := by
  cases op <;> rfl

/-- Operation tag of `.insert k` is `'i'`. -/
@[simp] public theorem Op.tag_insert (k : ℤ) : (Op.insert k).tag = 'i' := rfl

/-- Operation tag of `.search k` is `'s'`. -/
@[simp] public theorem Op.tag_search (k : ℤ) : (Op.search k).tag = 's' := rfl

/-- Operation tag of `.delete k` is `'d'`. -/
@[simp] public theorem Op.tag_delete (k : ℤ) : (Op.delete k).tag = 'd' := rfl

/-- Key of `.insert k` is `k`. -/
@[simp] public theorem Op.key_insert (k : ℤ) : (Op.insert k).key = k := rfl

/-- Key of `.search k` is `k`. -/
@[simp] public theorem Op.key_search (k : ℤ) : (Op.search k).key = k := rfl

/-- Key of `.delete k` is `k`. -/
@[simp] public theorem Op.key_delete (k : ℤ) : (Op.delete k).key = k := rfl

section Deletion

variable {α : Type*}

/-- Split out the largest key of a nonempty tree `.node a l r`, moving repeatedly to the right
child until no right child exists (Section 2, Deletion Case 3: LKCLS). -/
@[expose] public def splitMax (a : α) (l : BinaryTree α) : BinaryTree α → α × BinaryTree α
  | .nil => (a, l)
  | .node b rl rr =>
    let (m, r') := splitMax b rl rr
    (m, .node a l r')

/-- Base case of `splitMax` when the right subtree is empty. -/
@[simp] public theorem splitMax_nil (a : α) (l : BinaryTree α) :
    splitMax a l .nil = (a, l) := rfl

/-- Recursive step of `splitMax` when the right subtree is nonempty. -/
public theorem splitMax_node (a b : α) (l rl rr : BinaryTree α) :
    splitMax a l (.node b rl rr) =
      ((splitMax b rl rr).1, .node a l (splitMax b rl rr).2) := rfl

/-- Height of the tree remaining after `splitMax` does not exceed the original height. -/
public theorem height_splitMax_le (a : α) (l r : BinaryTree α) :
    (splitMax a l r).2.height ≤ (BinaryTree.node a l r).height := by
  induction r generalizing a l with
  | nil =>
    simp [splitMax, BinaryTree.height]
  | node b rl rr _ ihr =>
    have ih := ihr b rl
    dsimp only [splitMax, BinaryTree.height] at ih ⊢
    omega

/-- Node count drops by exactly `1` after `splitMax`. -/
public theorem numNodes_splitMax (a : α) (l r : BinaryTree α) :
    (splitMax a l r).2.numNodes + 1 = (BinaryTree.node a l r).numNodes := by
  induction r generalizing a l with
  | nil =>
    simp [splitMax, BinaryTree.numNodes]
  | node b rl rr _ ihr =>
    have ih := ihr b rl
    dsimp only [splitMax, BinaryTree.numNodes] at ih ⊢
    omega

variable [LinearOrder α]

/-- Section 2 deletion on a BST: leaves are removed, one-child nodes are spliced out, and
two-child nodes have their key replaced by the largest key in their left subtree (LKCLS). -/
@[expose] public def eraseLeftMax (x : α) : BinaryTree α → BinaryTree α
  | .nil => .nil
  | .node a l r =>
    if x < a then .node a (eraseLeftMax x l) r
    else if a < x then .node a l (eraseLeftMax x r)
    else match l, r with
      | .nil, .nil => .nil
      | .nil, r => r
      | l, .nil => l
      | .node b ll lr, r =>
        let (m, l') := splitMax b ll lr
        .node m l' r

/-- Deleting from the empty tree yields the empty tree. -/
@[simp] public theorem eraseLeftMax_nil (x : α) : eraseLeftMax x .nil = .nil := rfl

/-- Deleting from a nonempty node `.node a l r`. -/
public theorem eraseLeftMax_node (x a : α) (l r : BinaryTree α) :
    eraseLeftMax x (.node a l r) =
      if x < a then .node a (eraseLeftMax x l) r
      else if a < x then .node a l (eraseLeftMax x r)
      else match l, r with
        | .nil, .nil => .nil
        | .nil, r => r
        | l, .nil => l
        | .node b ll lr, r =>
          let (m, l') := splitMax b ll lr
          .node m l' r := rfl

/-- The key extracted by `splitMax` together with the remaining tree has the exact same element
set as the original nonempty tree. -/
public theorem elements_splitMax (a : α) (l r : BinaryTree α) :
    Insert.insert (splitMax a l r).1 (SearchTree.elements (splitMax a l r).2) =
      SearchTree.elements (.node a l r) := by
  induction r generalizing a l with
  | nil =>
    simp [splitMax, SearchTree.elements]
  | node b rl rr _ ihr =>
    have ih := ihr b rl
    dsimp only [splitMax]
    ext y
    simp only [SearchTree.elements, Finset.mem_insert, Finset.mem_union] at ih ⊢
    have hy := Finset.ext_iff.mp ih y
    simp only [Finset.mem_insert, Finset.mem_union] at hy
    tauto

/-- `splitMax` returns a key that lies in the original tree. -/
public theorem splitMax_fst_mem (a : α) (l r : BinaryTree α) :
    (splitMax a l r).1 ∈ SearchTree.elements (.node a l r) := by
  rw [← elements_splitMax a l r]
  exact Finset.mem_insert_self _ _

/-- `splitMax` preserves strict BST ordering and produces a key strictly greater than every
remaining key in the reduced tree. -/
public theorem ordered_splitMax {a : α} {l r : BinaryTree α}
    (h : SearchTree.Ordered (.node a l r)) :
    SearchTree.Ordered (splitMax a l r).2 ∧
      ∀ y ∈ SearchTree.elements (splitMax a l r).2, y < (splitMax a l r).1 := by
  induction r generalizing a l with
  | nil =>
    exact ⟨h.1, h.2.2.1⟩
  | node b rl rr _ ihr =>
    obtain ⟨hl, hr, hla, har⟩ := h
    obtain ⟨ho', hmax'⟩ := ihr hr
    dsimp only [splitMax]
    have hmem : (splitMax b rl rr).1 ∈ SearchTree.elements (.node b rl rr) :=
      splitMax_fst_mem b rl rr
    have hlt_a : a < (splitMax b rl rr).1 := har _ hmem
    have hsub : SearchTree.elements (splitMax b rl rr).2 ⊆
        SearchTree.elements (.node b rl rr) := by
      intro y hy
      rw [← elements_splitMax b rl rr]
      exact Finset.mem_insert_of_mem hy
    refine ⟨⟨hl, ho', hla, fun y hy ↦ har y (hsub hy)⟩, ?_⟩
    intro y hy
    rcases SearchTree.mem_elements_node.mp hy with rfl | hyl | hyr
    · exact hlt_a
    · exact (hla y hyl).trans hlt_a
    · exact hmax' y hyr

/-- `eraseLeftMax` removes exactly `x` from the represented key set of an ordered BST. -/
public theorem elements_eraseLeftMax {t : BinaryTree α} (ht : SearchTree.Ordered t) (x : α) :
    SearchTree.elements (eraseLeftMax x t) = (SearchTree.elements t).erase x := by
  induction t with
  | nil =>
    simp [eraseLeftMax, SearchTree.elements]
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    dsimp only [eraseLeftMax]
    split_ifs with hxa hax
    · ext y
      have ih := ihl hl
      simp only [SearchTree.elements, Finset.mem_insert, Finset.mem_union, Finset.mem_erase] at ih ⊢
      have hy := Finset.ext_iff.mp ih y
      simp only [Finset.mem_erase] at hy
      constructor
      · rintro (rfl | hyl | hyr)
        · exact ⟨ne_of_gt hxa, Or.inl rfl⟩
        · rw [hy] at hyl
          exact ⟨hyl.1, Or.inr (Or.inl hyl.2)⟩
        · exact ⟨ne_of_gt (hxa.trans (har y hyr)), Or.inr (Or.inr hyr)⟩
      · rintro ⟨hne, rfl | hyl | hyr⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (hy.mpr ⟨hne, hyl⟩))
        · exact Or.inr (Or.inr hyr)
    · ext y
      have ih := ihr hr
      simp only [SearchTree.elements, Finset.mem_insert, Finset.mem_union, Finset.mem_erase] at ih ⊢
      have hy := Finset.ext_iff.mp ih y
      simp only [Finset.mem_erase] at hy
      constructor
      · rintro (rfl | hyl | hyr)
        · exact ⟨ne_of_lt hax, Or.inl rfl⟩
        · exact ⟨ne_of_lt ((hla y hyl).trans hax), Or.inr (Or.inl hyl)⟩
        · rw [hy] at hyr
          exact ⟨hyr.1, Or.inr (Or.inr hyr.2)⟩
      · rintro ⟨hne, rfl | hyl | hyr⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hyl)
        · exact Or.inr (Or.inr (hy.mpr ⟨hne, hyr⟩))
    · have hEq : x = a := le_antisymm (le_of_not_gt hax) (le_of_not_gt hxa)
      subst hEq
      cases l with
      | nil =>
        cases r with
        | nil =>
          simp [SearchTree.elements]
        | node rb rl rr =>
          ext y
          simp only [SearchTree.elements, Finset.mem_erase, Finset.mem_insert, Finset.mem_union,
            Finset.notMem_empty, false_or]
          constructor
          · intro hy
            have hy' : y ∈ SearchTree.elements (.node rb rl rr) := by
              simpa [SearchTree.elements] using hy
            exact ⟨ne_of_gt (har y hy'), Or.inr hy⟩
          · rintro ⟨hne, rfl | hy⟩
            · exact absurd rfl hne
            · exact hy
      | node lb ll lr =>
        cases r with
        | nil =>
          ext y
          simp only [SearchTree.elements, Finset.mem_erase, Finset.mem_insert, Finset.mem_union,
            Finset.notMem_empty, or_false]
          constructor
          · intro hy
            have hy' : y ∈ SearchTree.elements (.node lb ll lr) := by
              simpa [SearchTree.elements] using hy
            exact ⟨ne_of_lt (hla y hy'), Or.inr hy⟩
          · rintro ⟨hne, rfl | hy⟩
            · exact absurd rfl hne
            · exact hy
        | node rb rl rr =>
          have hsp := elements_splitMax lb ll lr
          ext y
          have hy := Finset.ext_iff.mp hsp y
          simp only [SearchTree.elements, Finset.mem_insert, Finset.mem_union,
            Finset.mem_erase] at hy ⊢
          constructor
          · rintro (rfl | hyl | hyr)
            · have hm : (splitMax lb ll lr).1 ∈ SearchTree.elements (.node lb ll lr) :=
                splitMax_fst_mem lb ll lr
              exact ⟨ne_of_lt (hla _ hm), Or.inr (Or.inl (by simpa [SearchTree.elements] using hm))⟩
            · have hm : y ∈ SearchTree.elements (.node lb ll lr) := by
                rw [← hsp]
                exact Finset.mem_insert_of_mem hyl
              exact ⟨ne_of_lt (hla y hm), Or.inr (Or.inl (by simpa [SearchTree.elements] using hm))⟩
            · have hm : y ∈ SearchTree.elements (.node rb rl rr) := by
                simpa [SearchTree.elements] using hyr
              exact ⟨ne_of_gt (har y hm), Or.inr (Or.inr hyr)⟩
          · rintro ⟨hne, rfl | hyl | hyr⟩
            · exact absurd rfl hne
            · rcases hy.mpr hyl with rfl | hyl'
              · exact Or.inl rfl
              · exact Or.inr (Or.inl hyl')
            · exact Or.inr (Or.inr hyr)

/-- `eraseLeftMax` preserves strict BST ordering. -/
public theorem ordered_eraseLeftMax {t : BinaryTree α} (ht : SearchTree.Ordered t) (x : α) :
    SearchTree.Ordered (eraseLeftMax x t) := by
  induction t with
  | nil => exact trivial
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    dsimp only [eraseLeftMax]
    split_ifs with hxa hax
    · refine ⟨ihl hl, hr, fun y hy ↦ ?_, har⟩
      rw [elements_eraseLeftMax hl] at hy
      exact hla y (Finset.mem_of_mem_erase hy)
    · refine ⟨hl, ihr hr, hla, fun y hy ↦ ?_⟩
      rw [elements_eraseLeftMax hr] at hy
      exact har y (Finset.mem_of_mem_erase hy)
    · cases l with
      | nil =>
        cases r with
        | nil => exact trivial
        | node rb rl rr => exact hr
      | node lb ll lr =>
        cases r with
        | nil => exact hl
        | node rb rl rr =>
          obtain ⟨ho', hmax'⟩ := ordered_splitMax hl
          have hm : (splitMax lb ll lr).1 ∈ SearchTree.elements (.node lb ll lr) :=
            splitMax_fst_mem lb ll lr
          have hma : (splitMax lb ll lr).1 < a := hla _ hm
          exact ⟨ho', hr, hmax', fun y hy ↦ hma.trans (har y hy)⟩

/-- Deleting an absent key leaves the BST structurally unchanged. -/
public theorem eraseLeftMax_eq_self {t : BinaryTree α} {x : α}
    (hx : x ∉ SearchTree.elements t) : eraseLeftMax x t = t := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr =>
    simp only [SearchTree.mem_elements_node, not_or] at hx
    obtain ⟨hne, hxl, hxr⟩ := hx
    dsimp only [eraseLeftMax]
    split_ifs with hxa hax
    · rw [ihl hxl]
    · rw [ihr hxr]
    · exact absurd (le_antisymm (le_of_not_gt hax) (le_of_not_gt hxa)) hne

/-- `eraseLeftMax` produces the exact same represented key set as upstream
`Cslib.DataStructure.SearchTree.erase`. -/
public theorem elements_eraseLeftMax_eq_erase {t : BinaryTree α}
    (ht : SearchTree.Ordered t) (x : α) :
    SearchTree.elements (eraseLeftMax x t) = SearchTree.elements (SearchTree.erase x t) := by
  rw [elements_eraseLeftMax ht, SearchTree.elements_erase ht]

/-- `eraseLeftMax` never increases tree height. -/
public theorem height_eraseLeftMax_le (x : α) (t : BinaryTree α) :
    (eraseLeftMax x t).height ≤ t.height := by
  induction t with
  | nil => exact le_rfl
  | node a l r ihl ihr =>
    dsimp only [eraseLeftMax]
    split_ifs
    · dsimp only [BinaryTree.height]; omega
    · dsimp only [BinaryTree.height]; omega
    · cases l with
      | nil =>
        cases r with
        | nil => simp [BinaryTree.height]
        | node rb rl rr => dsimp only [BinaryTree.height]; omega
      | node lb ll lr =>
        cases r with
        | nil => dsimp only [BinaryTree.height]; omega
        | node rb rl rr =>
          have hsp := height_splitMax_le lb ll lr
          dsimp only [BinaryTree.height] at hsp ⊢
          omega

/-- `eraseLeftMax` never increases node count. -/
public theorem numNodes_eraseLeftMax_le (x : α) (t : BinaryTree α) :
    (eraseLeftMax x t).numNodes ≤ t.numNodes := by
  induction t with
  | nil => exact le_rfl
  | node a l r ihl ihr =>
    dsimp only [eraseLeftMax]
    split_ifs
    · dsimp only [BinaryTree.numNodes]; omega
    · dsimp only [BinaryTree.numNodes]; omega
    · cases l with
      | nil =>
        cases r with
        | nil => simp [BinaryTree.numNodes]
        | node rb rl rr => dsimp only [BinaryTree.numNodes]; omega
      | node lb ll lr =>
        cases r with
        | nil => dsimp only [BinaryTree.numNodes]; omega
        | node rb rl rr =>
          have hsp := numNodes_splitMax lb ll lr
          dsimp only [BinaryTree.numNodes] at hsp ⊢
          omega

end Deletion

section Balance

variable {α : Type*}

/-- Section 2 balance condition (`main.tex:87`): heights of left and right subtrees of every node
differ by at most `1`. -/
@[expose] public def IsBalanced : BinaryTree α → Prop
  | .nil => True
  | .node _ l r =>
    l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 ∧ IsBalanced l ∧ IsBalanced r

/-- Convert any `BinaryTree` to a height-consistent `AVLTree` by caching `.height` at every node. -/
@[expose] public def toAVLTree : BinaryTree α → AVLTree α
  | .nil => .nil
  | .node a l r => AVLTree.mkNode a (toAVLTree l) (toAVLTree r)

/-- `toAVLTree` projects back to the original `BinaryTree`. -/
@[simp]
public theorem toBinaryTree_toAVLTree (t : BinaryTree α) : (toAVLTree t).toBinaryTree = t := by
  induction t with
  | nil => rfl
  | node a l r ihl ihr => simp [toAVLTree, ihl, ihr]

/-- `toAVLTree` is always height-consistent. -/
public theorem heightConsistent_toAVLTree (t : BinaryTree α) :
    AVLTree.HeightConsistent (toAVLTree t) := by
  induction t with
  | nil => exact trivial
  | node a l r ihl ihr => exact AVLTree.heightConsistent_mkNode ihl ihr

/-- `toAVLTree` preserves `IsBalanced` as `AVLTree.Balanced`. -/
public theorem balanced_toAVLTree {t : BinaryTree α} (hb : IsBalanced t) :
    AVLTree.Balanced (toAVLTree t) := by
  induction t with
  | nil => exact trivial
  | node a l r ihl ihr =>
    obtain ⟨hlr, hrl, hbl, hbr⟩ := hb
    have hlh := AVLTree.cachedHeight_eq_height (heightConsistent_toAVLTree l)
    have hrh := AVLTree.cachedHeight_eq_height (heightConsistent_toAVLTree r)
    rw [toBinaryTree_toAVLTree] at hlh hrh
    refine ⟨?_, ?_, ihl hbl, ihr hbr⟩
    · rw [hlh, hrh]; exact hlr
    · rw [hlh, hrh]; exact hrl

/-- Logarithmic height bound for balanced BSTs (Section 2, `main.tex:87`), proved directly via
upstream `Cslib.DataStructure.AVLTree.Valid.cachedHeight_le_two_mul_log`. -/
public theorem height_le_two_mul_log_of_isBalanced [LinearOrder α] {t : BinaryTree α}
    (ho : SearchTree.Ordered t) (hb : IsBalanced t) :
    t.height ≤ 2 * Nat.log 2 (t.numNodes + 1) := by
  have hvalid : AVLTree.Valid (toAVLTree t) :=
    ⟨by simpa [AVLTree.Ordered] using ho, heightConsistent_toAVLTree t, balanced_toAVLTree hb⟩
  have hlog := hvalid.cachedHeight_le_two_mul_log
  have hch := AVLTree.cachedHeight_eq_height hvalid.heightConsistent
  have hcard : (AVLTree.elements (toAVLTree t)).card = t.numNodes := by
    rw [AVLTree.card_elements hvalid.ordered]
    simp [AVLTree.numNodes]
  rw [toBinaryTree_toAVLTree] at hch
  rw [hcard, hch] at hlog
  exact hlog

/-- Fully balanced (perfect) binary trees of exact height `h` (Section 4, Figure 5). -/
public inductive IsPerfect : ℕ → BinaryTree α → Prop where
  /-- The empty tree is perfect of height `0`. -/
  | nil : IsPerfect 0 .nil
  /-- A node with two perfect subtrees of height `h` is perfect of height `h + 1`. -/
  | node {h : ℕ} {a : α} {l r : BinaryTree α} :
      IsPerfect h l → IsPerfect h r → IsPerfect (h + 1) (.node a l r)

/-- A perfect binary tree of height `h` has height `h`. -/
public theorem height_of_isPerfect {h : ℕ} {t : BinaryTree α} (hp : IsPerfect h t) :
    t.height = h := by
  induction hp with
  | nil => rfl
  | node _ _ ihl ihr => simp [BinaryTree.height, ihl, ihr]

/-- A perfect binary tree of height `h` has `2 ^ h - 1` nodes (`t.numNodes + 1 = 2 ^ h`). -/
public theorem numNodes_of_isPerfect {h : ℕ} {t : BinaryTree α} (hp : IsPerfect h t) :
    t.numNodes + 1 = 2 ^ h := by
  induction hp with
  | nil => rfl
  | node _ _ ihl ihr =>
    dsimp only [BinaryTree.numNodes]
    rw [pow_succ]
    omega

/-- Every perfect binary tree is balanced. -/
public theorem isBalanced_of_isPerfect {h : ℕ} {t : BinaryTree α} (hp : IsPerfect h t) :
    IsBalanced t := by
  induction hp with
  | nil => exact trivial
  | node hl hr ihl ihr =>
    refine ⟨?_, ?_, ihl, ihr⟩
    · rw [height_of_isPerfect hl, height_of_isPerfect hr]; omega
    · rw [height_of_isPerfect hl, height_of_isPerfect hr]; omega

/-- A perfect binary tree of height `h` satisfies `t.height = Nat.log 2 (t.numNodes + 1)`. -/
public theorem height_eq_log_of_isPerfect {h : ℕ} {t : BinaryTree α} (hp : IsPerfect h t) :
    t.height = Nat.log 2 (t.numNodes + 1) := by
  rw [height_of_isPerfect hp, numNodes_of_isPerfect hp, Nat.log_pow (by decide : 1 < 2)]

end Balance

section Execution

/-- Abstract single-instruction execution on a BST (Section 2 & Section 3 specification):
returns the updated BST together with `some k` iff a search for `k` succeeded. -/
@[expose] public def execOp (t : BinaryTree ℤ) : Op → BinaryTree ℤ × Option ℤ
  | .insert k => (SearchTree.insert k t, none)
  | .search k => (t, if SearchTree.contains k t then some k else none)
  | .delete k => (eraseLeftMax k t, none)

/-- Execution of an insert instruction. -/
@[simp] public theorem execOp_insert (t : BinaryTree ℤ) (k : ℤ) :
    execOp t (.insert k) = (SearchTree.insert k t, none) := rfl

/-- Execution of a search instruction. -/
@[simp] public theorem execOp_search (t : BinaryTree ℤ) (k : ℤ) :
    execOp t (.search k) = (t, if SearchTree.contains k t then some k else none) := rfl

/-- Execution of a delete instruction. -/
@[simp] public theorem execOp_delete (t : BinaryTree ℤ) (k : ℤ) :
    execOp t (.delete k) = (eraseLeftMax k t, none) := rfl

/-- Sequential execution of a list of instructions starting from BST `t`, returning the final BST
and per-instruction search outcomes. -/
@[expose] public def execOps (t : BinaryTree ℤ) : List Op → BinaryTree ℤ × List (Option ℤ)
  | [] => (t, [])
  | op :: ops =>
    let (t₁, r₁) := execOp t op
    let (t₂, rs) := execOps t₁ ops
    (t₂, r₁ :: rs)

/-- Sequential execution of the empty instruction list. -/
@[simp] public theorem execOps_nil (t : BinaryTree ℤ) : execOps t [] = (t, []) := rfl

/-- Sequential execution of a nonempty instruction list. -/
@[simp] public theorem execOps_cons (t : BinaryTree ℤ) (op : Op) (ops : List Op) :
    execOps t (op :: ops) =
      ((execOps (execOp t op).1 ops).1, (execOp t op).2 :: (execOps (execOp t op).1 ops).2) := rfl

/-- Single-instruction execution preserves strict BST ordering. -/
public theorem ordered_execOp {t : BinaryTree ℤ} (ht : SearchTree.Ordered t) (op : Op) :
    SearchTree.Ordered (execOp t op).1 := by
  cases op with
  | insert k => exact SearchTree.ordered_insert ht k
  | search _ => exact ht
  | delete k => exact ordered_eraseLeftMax ht k

/-- Multi-instruction execution preserves strict BST ordering. -/
public theorem ordered_execOps {t : BinaryTree ℤ} (ht : SearchTree.Ordered t) (ops : List Op) :
    SearchTree.Ordered (execOps t ops).1 := by
  induction ops generalizing t with
  | nil => exact ht
  | cons op ops ih =>
    dsimp only [execOps]
    exact ih (ordered_execOp ht op)

/-- The concrete 6-node binary search tree depicted in Figure 1 (`main.tex:58-75`). -/
@[expose] public def fig1BST : BinaryTree ℤ :=
  .node 5
    (.node 2 (.node 1 .nil .nil) (.node 4 .nil .nil))
    (.node 7 .nil (.node 8 .nil .nil))

/-- Figure 1's tree satisfies the strict BST invariant. -/
public theorem fig1BST_ordered : SearchTree.Ordered fig1BST := by
  simp [fig1BST, SearchTree.Ordered, SearchTree.elements]

/-- Figure 1's tree has 6 nodes. -/
public theorem fig1BST_numNodes : fig1BST.numNodes = 6 := rfl

/-- Figure 1's tree stores the key set `{1, 2, 4, 5, 7, 8}`. -/
public theorem fig1BST_elements : SearchTree.elements fig1BST = {1, 2, 4, 5, 7, 8} := by
  decide

/-- Figure 1's tree is produced by sequentially inserting `[5, 2, 7, 1, 4, 8]`. -/
public theorem fig1BST_eq_execOps :
    (execOps .nil [.insert 5, .insert 2, .insert 7, .insert 1, .insert 4, .insert 8]).1 =
      fig1BST := by
  decide

end Execution

end Papers.arxiv_2601_03897

end
