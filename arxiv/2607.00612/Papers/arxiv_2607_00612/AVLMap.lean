module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Haruki Umezaki, Takuya
   Mieno, Yuto Nakashima, Shunsuke Inenaga, "Online computation of maximal closed substrings",
   arXiv:2607.00612, https://arxiv.org/abs/2607.00612. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.AVLTree.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log

/-!
# Key-Value Balanced Binary Search Trees (`AVLMap`)

This module wraps `Cslib.DataStructure.AVLTree` to provide a balanced key-value map `AVLMap α β`
for ordered keys `[LinearOrder α]`, supporting `lookup`, `insert` (inserting or updating a key's
value), and `toList`, together with exact step counts (`lookupCost`, `insertCost`) bounded by
`2 * Nat.log 2 (size + 1) + 1` via `Cslib.DataStructure.AVLTree.Valid.cachedHeight_le_two_mul_log`.

We use `AVLMap` for outgoing suffix-tree child edges and superimposed DAWG transitions in
`Papers.arxiv_2607_00612.SuffixTree` and `Papers.arxiv_2607_00612.Applications`.

## Main definitions

* `Papers.arxiv_2607_00612.AVLMap`: height-cached key-value AVL binary search tree.
* `Papers.arxiv_2607_00612.AVLMap.toAVLTree`: key projection into `Cslib.DataStructure.AVLTree`.
* `Papers.arxiv_2607_00612.AVLMap.Valid`: validity inherited directly from `AVLTree.Valid`.
* `Papers.arxiv_2607_00612.AVLMap.lookup`, `AVLMap.insert`, `AVLMap.toList`: operations.
* `Papers.arxiv_2607_00612.AVLMap.lookupCost`, `AVLMap.insertCost`: node-visit costs.

## Main results

* `Papers.arxiv_2607_00612.AVLMap.valid_insert`: insertion/update preserves AVL validity.
* `Papers.arxiv_2607_00612.AVLMap.lookup_insert`: exact lookup semantics after `insert`.
* `Papers.arxiv_2607_00612.AVLMap.lookupCost_le`, `AVLMap.insertCost_le`: logarithmic worst-case
  operation cost `≤ 2 * Nat.log 2 (size + 1) + 1`.

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.DataStructure

/-- Height-cached key-value AVL binary search tree. -/
inductive AVLMap (α : Type*) (β : Type*) where
  | nil : AVLMap α β
  | node : α → β → ℕ → AVLMap α β → AVLMap α β → AVLMap α β

namespace AVLMap

variable {α β : Type*}

/-- Key-only projection into `Cslib.DataStructure.AVLTree α`. -/
@[expose] def toAVLTree : AVLMap α β → AVLTree α
  | .nil => .nil
  | .node k _ h l r => .node k h l.toAVLTree r.toAVLTree

/-- Cached height of an `AVLMap`. -/
@[expose] def cachedHeight : AVLMap α β → ℕ
  | .nil => 0
  | .node _ _ h _ _ => h

/-- Number of entries stored in an `AVLMap`. -/
@[expose] def size : AVLMap α β → ℕ
  | .nil => 0
  | .node _ _ _ l r => 1 + l.size + r.size

theorem cachedHeight_eq_toAVLTree (t : AVLMap α β) :
    t.cachedHeight = t.toAVLTree.cachedHeight := by
  cases t <;> rfl

theorem size_eq_numNodes (t : AVLMap α β) :
    t.size = t.toAVLTree.numNodes := by
  induction t with
  | nil => rfl
  | node k v h l r ihl ihr =>
    simp [size, toAVLTree, AVLTree.numNodes_node, ihl, ihr]

/-- Construct a node with recomputed cached height. -/
@[expose] def mkNode (k : α) (v : β) (l r : AVLMap α β) : AVLMap α β :=
  .node k v (1 + max l.cachedHeight r.cachedHeight) l r

theorem toAVLTree_mkNode (k : α) (v : β) (l r : AVLMap α β) :
    (mkNode k v l r).toAVLTree = AVLTree.mkNode k l.toAVLTree r.toAVLTree := by
  simp [mkNode, toAVLTree, AVLTree.mkNode, cachedHeight_eq_toAVLTree]

/-- Single right rotation preserving in-order key-value pairs. -/
@[expose] def rotateRight (k : α) (v : β) : AVLMap α β → AVLMap α β → AVLMap α β
  | .node lk lv _ ll lr, r => mkNode lk lv ll (mkNode k v lr r)
  | .nil, r => mkNode k v .nil r

/-- Single left rotation preserving in-order key-value pairs. -/
@[expose] def rotateLeft (k : α) (v : β) (l : AVLMap α β) : AVLMap α β → AVLMap α β
  | .node rk rv _ rl rr => mkNode rk rv (mkNode k v l rl) rr
  | .nil => mkNode k v l .nil

/-- Rebalance a node whose subtrees differ in height by at most `2`. -/
@[expose] def balance (k : α) (v : β) (l r : AVLMap α β) : AVLMap α β :=
  if l.cachedHeight > r.cachedHeight + 1 then
    match l with
    | .node lk lv _ ll lr =>
      if ll.cachedHeight ≥ lr.cachedHeight then
        rotateRight k v l r
      else
        rotateRight k v (rotateLeft lk lv ll lr) r
    | .nil => mkNode k v l r
  else if r.cachedHeight > l.cachedHeight + 1 then
    match r with
    | .node rk rv _ rl rr =>
      if rr.cachedHeight ≥ rl.cachedHeight then
        rotateLeft k v l r
      else
        rotateLeft k v l (rotateRight rk rv rl rr)
    | .nil => mkNode k v l r
  else
    mkNode k v l r

theorem toAVLTree_rotateRight (k : α) (v : β) (l r : AVLMap α β) :
    (rotateRight k v l r).toAVLTree = AVLTree.rotateRight k l.toAVLTree r.toAVLTree := by
  cases l <;> simp [rotateRight, AVLTree.rotateRight, toAVLTree, toAVLTree_mkNode]

theorem toAVLTree_rotateLeft (k : α) (v : β) (l r : AVLMap α β) :
    (rotateLeft k v l r).toAVLTree = AVLTree.rotateLeft k l.toAVLTree r.toAVLTree := by
  cases r <;> simp [rotateLeft, AVLTree.rotateLeft, toAVLTree, toAVLTree_mkNode]

theorem toAVLTree_balance (k : α) (v : β) (l r : AVLMap α β) :
    (balance k v l r).toAVLTree = AVLTree.balance k l.toAVLTree r.toAVLTree := by
  unfold balance AVLTree.balance
  simp only [cachedHeight_eq_toAVLTree]
  by_cases h1 : l.toAVLTree.cachedHeight > r.toAVLTree.cachedHeight + 1
  · simp only [h1, ↓reduceIte]
    cases l with
    | nil => simp [toAVLTree, toAVLTree_mkNode]
    | node lk lv lh ll lr =>
      by_cases hll : ll.toAVLTree.cachedHeight ≥ lr.toAVLTree.cachedHeight
      · simp only [toAVLTree, hll, ↓reduceIte, toAVLTree_rotateRight]
      · simp only [toAVLTree, hll, ↓reduceIte, toAVLTree_rotateRight,
          toAVLTree_rotateLeft]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r.toAVLTree.cachedHeight > l.toAVLTree.cachedHeight + 1
    · simp only [h2, ↓reduceIte]
      cases r with
      | nil => simp [toAVLTree, toAVLTree_mkNode]
      | node rk rv rh rl rr =>
        by_cases hrr : rr.toAVLTree.cachedHeight ≥ rl.toAVLTree.cachedHeight
        · simp only [toAVLTree, hrr, ↓reduceIte, toAVLTree_rotateLeft]
        · simp only [toAVLTree, hrr, ↓reduceIte, toAVLTree_rotateLeft,
            toAVLTree_rotateRight]
    · simp only [h2, ↓reduceIte, toAVLTree_mkNode]

/-- In-order traversal of key-value pairs stored in `t`. -/
@[expose] def toList : AVLMap α β → List (α × β)
  | .nil => []
  | .node k v _ l r => l.toList ++ [(k, v)] ++ r.toList

theorem length_toList (t : AVLMap α β) : t.toList.length = t.size := by
  induction t with
  | nil => rfl
  | node k v h l r ihl ihr =>
    simp only [toList, size, List.length_append, List.length_singleton, ihl, ihr]
    omega

@[simp] theorem size_nil : (.nil : AVLMap α β).size = 0 := rfl

@[simp] theorem size_node (k : α) (v : β) (h : ℕ) (l r : AVLMap α β) :
    (AVLMap.node k v h l r).size = 1 + l.size + r.size := rfl

@[simp] theorem toAVLTree_nil : (.nil : AVLMap α β).toAVLTree = .nil := rfl

section Ordered

variable [LinearOrder α]

/-- Key set of an `AVLMap`. -/
@[expose] def keys (t : AVLMap α β) : Finset α :=
  AVLTree.elements t.toAVLTree

/-- Full AVL validity (`Ordered`, `HeightConsistent`, `Balanced`), delegated to
`Cslib.DataStructure.AVLTree.Valid`. -/
def Valid (t : AVLMap α β) : Prop :=
  AVLTree.Valid t.toAVLTree

theorem valid_nil : Valid (.nil : AVLMap α β) :=
  AVLTree.valid_nil

@[simp] theorem keys_nil : (.nil : AVLMap α β).keys = ∅ := rfl

theorem card_keys {t : AVLMap α β} (ht : Valid t) :
    t.keys.card = t.size := by
  rw [keys, AVLTree.card_elements ht.ordered, size_eq_numNodes]

theorem cachedHeight_le_two_mul_log {t : AVLMap α β} (ht : Valid t) :
    t.cachedHeight ≤ 2 * Nat.log 2 (t.size + 1) := by
  rw [cachedHeight_eq_toAVLTree, ← card_keys ht]
  exact ht.cachedHeight_le_two_mul_log

/-- Lookup the value associated with key `x` in `t`. -/
@[expose] def lookup (x : α) : AVLMap α β → Option β
  | .nil => none
  | .node k v _ l r =>
    if x < k then lookup x l
    else if k < x then lookup x r
    else some v

@[simp] theorem lookup_nil (x : α) : lookup x (.nil : AVLMap α β) = none := rfl

/-- Number of node comparisons performed by `lookup x t` (at least `1` for empty leaf check). -/
@[expose] def lookupCost (x : α) : AVLMap α β → ℕ
  | .nil => 1
  | .node k _ _ l r =>
    if x < k then 1 + lookupCost x l
    else if k < x then 1 + lookupCost x r
    else 1

/-- Insert or update the binding `(x, val)` in `t`, rebalancing along the path. -/
@[expose] def insert (x : α) (val : β) : AVLMap α β → AVLMap α β
  | .nil => mkNode x val .nil .nil
  | .node k v h l r =>
    if x < k then balance k v (insert x val l) r
    else if k < x then balance k v l (insert x val r)
    else .node k val h l r

/-- Number of node visits performed by `insert x val t`. -/
@[expose] def insertCost (x : α) : AVLMap α β → ℕ
  | .nil => 1
  | .node k _ _ l r =>
    if x < k then 1 + insertCost x l
    else if k < x then 1 + insertCost x r
    else 1

theorem toAVLTree_insert (x : α) (val : β) (t : AVLMap α β) :
    (insert x val t).toAVLTree = AVLTree.insert x t.toAVLTree := by
  induction t with
  | nil => simp [insert, toAVLTree, AVLTree.insert, toAVLTree_mkNode]
  | node k v h l r ihl ihr =>
    simp only [insert, toAVLTree, AVLTree.insert]
    split_ifs
    · rw [toAVLTree_balance, ihl]
    · rw [toAVLTree_balance, ihr]
    · rfl

theorem valid_insert {t : AVLMap α β} (ht : Valid t) (x : α) (val : β) :
    Valid (insert x val t) := by
  unfold Valid
  rw [toAVLTree_insert]
  exact AVLTree.valid_insert ht x

theorem keys_insert (x : α) (val : β) (t : AVLMap α β) :
    (insert x val t).keys = Insert.insert x t.keys := by
  simp only [keys, toAVLTree_insert, AVLTree.elements_insert]

theorem lookup_isSome_iff_mem_keys {t : AVLMap α β} (ht : Valid t) (x : α) :
    (lookup x t).isSome ↔ x ∈ t.keys := by
  unfold Valid at ht
  induction t with
  | nil => simp [lookup, keys, toAVLTree]
  | node k v h l r ihl ihr =>
    obtain ⟨⟨hol, hor, hl_k, hk_r⟩, ⟨_, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := ht
    have hvl : Valid l := ⟨hol, hcl, hbl⟩
    have hvr : Valid r := ⟨hor, hcr, hbr⟩
    simp only [lookup, keys, toAVLTree, AVLTree.mem_elements_node]
    split_ifs with h1 h2
    · rw [ihl hvl]
      constructor
      · exact fun h => Or.inr (Or.inl h)
      · rintro (rfl | h | h)
        · exact absurd h1 (lt_irrefl _)
        · exact h
        · exact absurd (lt_trans h1 (hk_r x h)) (lt_irrefl _)
    · rw [ihr hvr]
      constructor
      · exact fun h => Or.inr (Or.inr h)
      · rintro (rfl | h | h)
        · exact absurd h2 (lt_irrefl _)
        · exact absurd (lt_trans (hl_k x h) h2) (lt_irrefl _)
        · exact h
    · have hxk : x = k := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
      simp [hxk]

theorem lookup_eq_none_of_not_mem {t : AVLMap α β} (ht : Valid t) {x : α} (hx : x ∉ t.keys) :
    lookup x t = none := by
  cases h : lookup x t with
  | none => rfl
  | some _ => exact absurd ((lookup_isSome_iff_mem_keys ht x).mp (by simp [h])) hx

private theorem lookup_rotateRight {k : α} {v : β} {l r : AVLMap α β}
    (ho : AVLTree.Ordered (.node k 0 l.toAVLTree r.toAVLTree)) (x : α) :
    lookup x (rotateRight k v l r) =
      if x < k then lookup x l else if k < x then lookup x r else some v := by
  cases l with
  | nil => rfl
  | node lk lv lh ll lr =>
    obtain ⟨⟨holl, holr, hll_lk, hlk_lr⟩, hor, hl_k, hk_r⟩ := ho
    have hlk_k : lk < k := hl_k lk (by
      simp [toAVLTree, SearchTree.mem_elements_node])
    simp only [rotateRight, mkNode, lookup]
    by_cases h1 : x < lk
    · have hxk : x < k := lt_trans h1 hlk_k
      simp [h1, hxk]
    · by_cases h2 : lk < x
      · by_cases h3 : x < k
        · simp [h1, h2, h3]
        · by_cases h4 : k < x
          · simp [h1, h2, h3, h4]
          · simp [h1, h2, h3, h4]
      · have hxlk : x = lk := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        subst hxlk
        simp [hlk_k]

private theorem lookup_rotateLeft {k : α} {v : β} {l r : AVLMap α β}
    (ho : AVLTree.Ordered (.node k 0 l.toAVLTree r.toAVLTree)) (x : α) :
    lookup x (rotateLeft k v l r) =
      if x < k then lookup x l else if k < x then lookup x r else some v := by
  cases r with
  | nil => rfl
  | node rk rv rh rl rr =>
    obtain ⟨hol, ⟨horl, horr, hrl_rk, hrk_rr⟩, hl_k, hk_r⟩ := ho
    have hk_rk : k < rk := hk_r rk (by
      simp [toAVLTree, SearchTree.mem_elements_node])
    simp only [rotateLeft, mkNode, lookup]
    by_cases h1 : x < rk
    · by_cases h2 : x < k
      · simp [h1, h2]
      · by_cases h3 : k < x
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
    · by_cases h2 : rk < x
      · have hkx : k < x := lt_trans hk_rk h2
        have hxk : ¬ x < k := not_lt.mpr hkx.le
        simp [h1, h2, hkx, hxk]
      · have hxrk : x = rk := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        subst hxrk
        have hnk : ¬ x < k := not_lt.mpr hk_rk.le
        simp [hk_rk, hnk]

private theorem lookup_balance {k : α} {v : β} {l r : AVLMap α β}
    (ho : AVLTree.Ordered (.node k 0 l.toAVLTree r.toAVLTree)) (x : α) :
    lookup x (balance k v l r) =
      if x < k then lookup x l else if k < x then lookup x r else some v := by
  unfold balance
  by_cases h1 : l.cachedHeight > r.cachedHeight + 1
  · simp only [h1, ↓reduceIte]
    cases l with
    | nil => rfl
    | node lk lv lh ll lr =>
      dsimp only
      by_cases hll : ll.cachedHeight ≥ lr.cachedHeight
      · simp only [hll, ↓reduceIte]
        exact lookup_rotateRight ho x
      · simp only [hll, ↓reduceIte]
        obtain ⟨hol, hor, hl_k, hk_r⟩ := ho
        have hord_l : AVLTree.Ordered (rotateLeft lk lv ll lr).toAVLTree := by
          rw [toAVLTree_rotateLeft]
          exact AVLTree.ordered_rotateLeft hol
        have hsep_l : ∀ y ∈ AVLTree.elements (rotateLeft lk lv ll lr).toAVLTree, y < k := by
          rw [toAVLTree_rotateLeft, AVLTree.elements_rotateLeft]
          exact hl_k
        rw [lookup_rotateRight (k := k) (v := v) (l := rotateLeft lk lv ll lr) (r := r)
          ⟨hord_l, hor, hsep_l, hk_r⟩ x]
        rw [lookup_rotateLeft (k := lk) (v := lv) (l := ll) (r := lr) hol x]
        rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r.cachedHeight > l.cachedHeight + 1
    · simp only [h2, ↓reduceIte]
      cases r with
      | nil => rfl
      | node rk rv rh rl rr =>
        dsimp only
        by_cases hrr : rr.cachedHeight ≥ rl.cachedHeight
        · simp only [hrr, ↓reduceIte]
          exact lookup_rotateLeft ho x
        · simp only [hrr, ↓reduceIte]
          obtain ⟨hol, hor, hl_k, hk_r⟩ := ho
          have hord_r : AVLTree.Ordered (rotateRight rk rv rl rr).toAVLTree := by
            rw [toAVLTree_rotateRight]
            exact AVLTree.ordered_rotateRight hor
          have hsep_r : ∀ y ∈ AVLTree.elements (rotateRight rk rv rl rr).toAVLTree, k < y := by
            rw [toAVLTree_rotateRight, AVLTree.elements_rotateRight]
            exact hk_r
          rw [lookup_rotateLeft (k := k) (v := v) (l := l) (r := rotateRight rk rv rl rr)
            ⟨hol, hord_r, hl_k, hsep_r⟩ x]
          rw [lookup_rotateRight (k := rk) (v := rv) (l := rl) (r := rr) hor x]
          rfl
    · simp only [h2, ↓reduceIte]
      rfl

/-- Exact lookup semantics after `insert`. -/
theorem lookup_insert {t : AVLMap α β} (ht : Valid t) (x : α) (val : β) (y : α) :
    lookup y (insert x val t) = if y = x then some val else lookup y t := by
  induction t with
  | nil =>
    simp only [insert, mkNode, lookup]
    by_cases hyx : y = x
    · subst hyx; simp
    · rcases lt_or_gt_of_ne hyx with h | h
      · simp [hyx, h]
      · simp [hyx, not_lt.mpr h.le, h]
  | node k v h l r ihl ihr =>
    obtain ⟨⟨hol, hor, hl_k, hk_r⟩, ⟨_, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := ht
    have hvl : Valid l := ⟨hol, hcl, hbl⟩
    have hvr : Valid r := ⟨hor, hcr, hbr⟩
    simp only [insert]
    by_cases h1 : x < k
    · simp only [h1, ↓reduceIte]
      have hord' : AVLTree.Ordered (.node k 0 (insert x val l).toAVLTree r.toAVLTree) := by
        refine ⟨(valid_insert hvl x val).ordered, hor, ?_, hk_r⟩
        intro z hz
        change z ∈ AVLTree.elements (insert x val l).toAVLTree at hz
        rw [toAVLTree_insert, AVLTree.elements_insert, Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · exact h1
        · exact hl_k z hz
      rw [lookup_balance hord' y, ihl hvl]
      simp only [lookup]
      by_cases hyx : y = x
      · subst hyx; simp [h1]
      · by_cases hyk : y < k
        · simp [hyx, hyk]
        · simp [hyx, hyk]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : k < x
      · simp only [h2, ↓reduceIte]
        have hord' : AVLTree.Ordered (.node k 0 l.toAVLTree (insert x val r).toAVLTree) := by
          refine ⟨hol, (valid_insert hvr x val).ordered, hl_k, ?_⟩
          intro z hz
          change z ∈ AVLTree.elements (insert x val r).toAVLTree at hz
          rw [toAVLTree_insert, AVLTree.elements_insert, Finset.mem_insert] at hz
          rcases hz with rfl | hz
          · exact h2
          · exact hk_r z hz
        rw [lookup_balance hord' y, ihr hvr]
        simp only [lookup]
        by_cases hyx : y = x
        · subst hyx; simp [h1, h2]
        · by_cases hyk : y < k
          · simp [hyx, hyk]
          · by_cases hky : k < y
            · simp [hyx, hyk, hky]
            · simp [hyx, hyk, hky]
      · simp only [h2, ↓reduceIte]
        have hxk : x = k := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        subst hxk
        simp only [lookup]
        by_cases hyx : y = x
        · subst hyx; simp
        · rcases lt_or_gt_of_ne hyx with h | h
          · simp [hyx, h]
          · simp [hyx, not_lt.mpr h.le, h]

theorem lookup_insert_self {t : AVLMap α β} (ht : Valid t) (x : α) (val : β) :
    lookup x (insert x val t) = some val := by
  rw [lookup_insert ht x val x]
  simp

theorem lookup_insert_ne {t : AVLMap α β} (ht : Valid t) {x y : α} (val : β) (h : y ≠ x) :
    lookup y (insert x val t) = lookup y t := by
  rw [lookup_insert ht x val y]
  simp [h]

theorem mem_toList_iff {t : AVLMap α β} (ht : Valid t) {k : α} {v : β} :
    (k, v) ∈ t.toList ↔ lookup k t = some v := by
  induction t with
  | nil => simp [toList, lookup]
  | node a b h l r ihl ihr =>
    obtain ⟨⟨hol, hor, hl_a, ha_r⟩, ⟨_, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := ht
    have hvl : Valid l := ⟨hol, hcl, hbl⟩
    have hvr : Valid r := ⟨hor, hcr, hbr⟩
    simp only [toList, List.mem_append, List.mem_singleton, Prod.mk.injEq, lookup]
    rw [ihl hvl, ihr hvr]
    by_cases h1 : k < a
    · simp only [h1, ↓reduceIte, ne_of_lt h1, false_and, or_false]
      have hnone : lookup k r = none :=
        lookup_eq_none_of_not_mem hvr (fun hmem => (lt_trans h1 (ha_r k hmem)).false)
      simp [hnone]
    · by_cases h2 : a < k
      · simp only [h1, h2, ↓reduceIte, ne_of_gt h2, false_and, or_false]
        have hnone : lookup k l = none :=
          lookup_eq_none_of_not_mem hvl (fun hmem => (lt_trans (hl_a k hmem) h2).false)
        simp [hnone]
      · have hka : k = a := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        subst hka
        have hnl : lookup k l = none :=
          lookup_eq_none_of_not_mem hvl (fun hmem => (hl_a k hmem).false)
        have hnr : lookup k r = none :=
          lookup_eq_none_of_not_mem hvr (fun hmem => (ha_r k hmem).false)
        simp [hnl, hnr, eq_comm]

theorem size_insert_le {t : AVLMap α β} (ht : Valid t) (x : α) (val : β) :
    (insert x val t).size ≤ t.size + 1 := by
  rw [← card_keys (valid_insert ht x val), ← card_keys ht, keys_insert]
  exact Finset.card_insert_le x t.keys

theorem size_insert_eq_of_lookup_none {t : AVLMap α β} (ht : Valid t) {x : α} (val : β)
    (hnone : lookup x t = none) :
    (insert x val t).size = t.size + 1 := by
  have hx : x ∉ t.keys := fun hm => by
    have := (lookup_isSome_iff_mem_keys ht x).mpr hm
    simp [hnone] at this
  rw [← card_keys (valid_insert ht x val), ← card_keys ht, keys_insert,
    Finset.card_insert_of_notMem hx]

theorem size_insert_eq_of_lookup_some {t : AVLMap α β} (ht : Valid t) {x : α} {old : β}
    (val : β) (hsome : lookup x t = some old) :
    (insert x val t).size = t.size := by
  have hx : x ∈ t.keys := (lookup_isSome_iff_mem_keys ht x).mp (by simp [hsome])
  rw [← card_keys (valid_insert ht x val), ← card_keys ht, keys_insert,
    Finset.insert_eq_of_mem hx]

private theorem lookupCost_le_cachedHeight_add_one {t : AVLMap α β}
    (hc : AVLTree.HeightConsistent t.toAVLTree) (x : α) :
    lookupCost x t ≤ t.cachedHeight + 1 := by
  induction t with
  | nil => simp [lookupCost, cachedHeight]
  | node k v h l r ihl ihr =>
    obtain ⟨hh, hcl, hcr⟩ := hc
    have hh' : h = 1 + max l.cachedHeight r.cachedHeight := by
      simpa only [cachedHeight_eq_toAVLTree] using hh
    simp only [lookupCost, cachedHeight]
    split_ifs
    · have := ihl hcl; omega
    · have := ihr hcr; omega
    · omega

private theorem insertCost_le_cachedHeight_add_one {t : AVLMap α β}
    (hc : AVLTree.HeightConsistent t.toAVLTree) (x : α) :
    insertCost x t ≤ t.cachedHeight + 1 := by
  induction t with
  | nil => simp [insertCost, cachedHeight]
  | node k v h l r ihl ihr =>
    obtain ⟨hh, hcl, hcr⟩ := hc
    have hh' : h = 1 + max l.cachedHeight r.cachedHeight := by
      simpa only [cachedHeight_eq_toAVLTree] using hh
    simp only [insertCost, cachedHeight]
    split_ifs
    · have := ihl hcl; omega
    · have := ihr hcr; omega
    · omega

/-- Worst-case logarithmic lookup cost: at most `2 * Nat.log 2 (t.size + 1) + 1`. -/
theorem lookupCost_le {t : AVLMap α β} (ht : Valid t) (x : α) :
    lookupCost x t ≤ 2 * Nat.log 2 (t.size + 1) + 1 := by
  have h1 := lookupCost_le_cachedHeight_add_one ht.heightConsistent x
  have h2 := cachedHeight_le_two_mul_log ht
  omega

/-- Worst-case logarithmic insertion/update cost: at most `2 * Nat.log 2 (t.size + 1) + 1`. -/
theorem insertCost_le {t : AVLMap α β} (ht : Valid t) (x : α) :
    insertCost x t ≤ 2 * Nat.log 2 (t.size + 1) + 1 := by
  have h1 := insertCost_le_cachedHeight_add_one ht.heightConsistent x
  have h2 := cachedHeight_le_two_mul_log ht
  omega

/-- Bound `t.size` when all stored keys belong to a finite set `S`. -/
theorem size_le_card_of_keys_subset {t : AVLMap α β} (ht : Valid t) {S : Finset α}
    (hsub : t.keys ⊆ S) : t.size ≤ S.card := by
  rw [← card_keys ht]
  exact Finset.card_le_card hsub

/-- Bound `t.size` by the alphabet cardinality `[Fintype α]`. -/
theorem size_le_fintype_card [Fintype α] {t : AVLMap α β} (ht : Valid t) :
    t.size ≤ Fintype.card α := by
  rw [← card_keys ht]
  exact Finset.card_le_univ t.keys

end Ordered

end AVLMap

end Papers.arxiv_2607_00612
