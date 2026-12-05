module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan, "Bijective proofs of several conjectures on
   Jacobi permutations", arXiv:2608.11771, https://arxiv.org/abs/2608.11771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Tree.Basic
public import Papers.arxiv_2608_11771.Defs

import Mathlib.Data.Finset.Max

/-!
# Increasing Binary Trees, Tree Statistics, and Tree Classes (`arXiv:2608.11771`)

Increasing binary trees on `BinaryTree ℕ`, tree statistics (`leftArm`, `rightArm`, `larm`,
`leftEdgeCount`, `leftTops`, `firstTree?`, `firstTreeVal`, `lastTree?`, `lastTreeVal`,
`maxLabel?`, `maxLabel`, `orcStar`), the Cartesian tree map `theta`, and tree classes
(`IsIncBinTree`, `IsJacobiTree`, `IsAndreITree`, `IsAndreIITree`, `IsSimsunTree`) for
Zhicong Lin, Yongzhou Wen, and Sherry H. F. Yan, *Bijective proofs of several conjectures on
Jacobi permutations* (`Jacobi-V0804.tex`, Sections 3 and 4,
lines 1210–1509 and 2555–2777).

## Main declarations

- **Traversals and increasing binary trees**: `inorder`, `preorder`, `labelSet`,
  `isDistinctLabels`, `isHeapOrdered`, `IsIncBinTree`, `incBinTrees`, `theta`.
- **Tree statistics**: `leftArm`, `rightArm`, `larm`, `leftEdgeCount`, `leftTops`,
  `firstTree?`, `firstTreeVal`, `lastTree?`, `lastTreeVal`, `maxLabel?`, `maxLabel`, `orcStar`.
- **Tree classes**: `IsJacobiSubtree`, `IsJacobiTree`, `jacobiTrees`, `IsAndreINode`,
  `IsAndreISubtree`, `IsAndreITree`, `andreITrees`, `IsAndreIINode`, `IsAndreIISubtree`,
  `IsAndreIITree`, `andreIITrees`, `IsSimsunSubtree`, `IsSimsunTree`, `simsunTrees`.

## Source correspondence

Sections 3 and 4 of `Jacobi-V0804.tex`:
- Lines 1215–1251, 1499–1501 ($\mathsf{B}_S$, $\mathsf{AB}^{\mathrm{I}}_S$, $\mathsf{JB}_S$,
  $\mathsf{Lefttop}$, $\mathsf{first}$, $\mathsf{larm}$, $\mathsf{orc}^*$, $\theta$).
- Lines 2556–2560, 2750, 2763–2766 ($\mathsf{AB}^{\mathrm{II}}_S$, $\mathsf{left}$,
  $\mathsf{last}$, $\mathsf{ST}_n$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11771

/-! ### 1. Traversals, labels, increasing binary trees, and `theta` -/

section TraversalsAndIncreasingTrees

/-- In-order traversal of a binary tree on `ℕ`. -/
def inorder : BinaryTree ℕ → List ℕ
  | .nil => []
  | .node v l r => inorder l ++ [v] ++ inorder r

@[simp, grind =] theorem inorder_nil : inorder .nil = [] := by rw [inorder]
@[simp, grind =] theorem inorder_node (v : ℕ) (l r : BinaryTree ℕ) :
    inorder (.node v l r) = inorder l ++ [v] ++ inorder r := by rw [inorder]
@[simp, grind =] theorem inorder_eq_nil_iff {T : BinaryTree ℕ} :
    inorder T = [] ↔ T = .nil := by cases T <;> simp
theorem inorder_ne_nil_iff {T : BinaryTree ℕ} : inorder T ≠ [] ↔ T ≠ .nil :=
  inorder_eq_nil_iff.not
@[simp] theorem inorder_length (T : BinaryTree ℕ) : (inorder T).length = T.numNodes := by
  induction T with | nil => simp | node _ _ _ ihl ihr => simp [ihl, ihr]; omega

/-- Pre-order traversal of a binary tree on `ℕ`. -/
def preorder : BinaryTree ℕ → List ℕ
  | .nil => []
  | .node v l r => v :: preorder l ++ preorder r

@[simp, grind =] theorem preorder_nil : preorder .nil = [] := by rw [preorder]
@[simp, grind =] theorem preorder_node (v : ℕ) (l r : BinaryTree ℕ) :
    preorder (.node v l r) = v :: preorder l ++ preorder r := by rw [preorder]
@[simp, grind =] theorem preorder_eq_nil_iff {T : BinaryTree ℕ} :
    preorder T = [] ↔ T = .nil := by cases T <;> simp
@[simp] theorem preorder_length (T : BinaryTree ℕ) : (preorder T).length = T.numNodes := by
  induction T with | nil => simp | node _ _ _ ihl ihr => simp [ihl, ihr, Nat.add_assoc]

/-- The finset of labels appearing in a binary tree on `ℕ`. -/
def labelSet : BinaryTree ℕ → Finset ℕ
  | .nil => ∅
  | .node v l r => insert v (labelSet l ∪ labelSet r)

@[simp, grind =] theorem labelSet_nil : labelSet .nil = ∅ := by rw [labelSet]
@[simp, grind =] theorem labelSet_node (v : ℕ) (l r : BinaryTree ℕ) :
    labelSet (.node v l r) = insert v (labelSet l ∪ labelSet r) := by rw [labelSet]
@[simp] theorem inorder_toFinset (T : BinaryTree ℕ) : (inorder T).toFinset = labelSet T := by
  induction T with
  | nil => simp
  | node v l r ihl ihr =>
    ext x; simp only [inorder_node, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.mem_union, Finset.mem_singleton, ihl, ihr, labelSet_node,
      Finset.mem_insert]; tauto
theorem mem_labelSet_iff_mem_inorder {T : BinaryTree ℕ} {x : ℕ} :
    x ∈ labelSet T ↔ x ∈ inorder T := by rw [← inorder_toFinset, List.mem_toFinset]
@[simp, grind =] theorem labelSet_eq_empty_iff {T : BinaryTree ℕ} :
    labelSet T = ∅ ↔ T = .nil := by cases T <;> simp [Finset.insert_ne_empty]
theorem labelSet_nonempty_iff {T : BinaryTree ℕ} : (labelSet T).Nonempty ↔ T ≠ .nil := by
  simp [Finset.nonempty_iff_ne_empty]
theorem mem_labelSet_root (v : ℕ) (l r : BinaryTree ℕ) : v ∈ labelSet (.node v l r) := by simp
theorem labelSet_left_subset (v : ℕ) (l r : BinaryTree ℕ) :
    labelSet l ⊆ labelSet (.node v l r) := fun _ hx ↦ by simp [hx]
theorem labelSet_right_subset (v : ℕ) (l r : BinaryTree ℕ) :
    labelSet r ⊆ labelSet (.node v l r) := fun _ hx ↦ by simp [hx]

/-- Predicate asserting that all node labels in `T` are pairwise distinct. -/
def isDistinctLabels (T : BinaryTree ℕ) : Prop := (inorder T).Nodup

theorem isDistinctLabels_def (T : BinaryTree ℕ) :
    isDistinctLabels T ↔ (inorder T).Nodup := by rw [isDistinctLabels]
/-- Computable decidability of `isDistinctLabels`. -/
instance instDecidablePredIsDistinctLabels : DecidablePred isDistinctLabels := fun T ↦
  decidable_of_iff (inorder T).Nodup (isDistinctLabels_def T).symm
@[simp] theorem isDistinctLabels_nil : isDistinctLabels .nil := by simp [isDistinctLabels_def]

theorem isDistinctLabels_node_iff {v : ℕ} {l r : BinaryTree ℕ} :
    isDistinctLabels (.node v l r) ↔
      isDistinctLabels l ∧ isDistinctLabels r ∧ v ∉ labelSet l ∧ v ∉ labelSet r ∧
        Disjoint (labelSet l) (labelSet r) := by
  simp only [isDistinctLabels_def, inorder_node, List.append_assoc, List.singleton_append,
    List.nodup_append, List.nodup_cons, mem_labelSet_iff_mem_inorder, Finset.disjoint_left]
  refine ⟨fun ⟨hl, ⟨hvr, hr⟩, hd⟩ ↦ ⟨hl, hr, fun h ↦ hd v h v List.mem_cons_self rfl, hvr,
      fun x h1 h2 ↦ hd x h1 x (List.mem_cons_of_mem v h2) rfl⟩,
    fun ⟨hl, hr, hvl, hvr, hd⟩ ↦ ⟨hl, ⟨hvr, hr⟩, fun x hx y hy hxy ↦ ?_⟩⟩
  subst hxy; rcases List.mem_cons.mp hy with rfl | hy'
  · exact hvl hx
  · exact hd hx hy'

theorem isDistinctLabels_left {v : ℕ} {l r : BinaryTree ℕ}
    (h : isDistinctLabels (.node v l r)) : isDistinctLabels l :=
  (isDistinctLabels_node_iff.mp h).1
theorem isDistinctLabels_right {v : ℕ} {l r : BinaryTree ℕ}
    (h : isDistinctLabels (.node v l r)) : isDistinctLabels r :=
  (isDistinctLabels_node_iff.mp h).2.1
theorem isDistinctLabels_notMem_left {v : ℕ} {l r : BinaryTree ℕ}
    (h : isDistinctLabels (.node v l r)) : v ∉ labelSet l :=
  (isDistinctLabels_node_iff.mp h).2.2.1
theorem isDistinctLabels_notMem_right {v : ℕ} {l r : BinaryTree ℕ}
    (h : isDistinctLabels (.node v l r)) : v ∉ labelSet r :=
  (isDistinctLabels_node_iff.mp h).2.2.2.1
theorem isDistinctLabels_disjoint {v : ℕ} {l r : BinaryTree ℕ}
    (h : isDistinctLabels (.node v l r)) : Disjoint (labelSet l) (labelSet r) :=
  (isDistinctLabels_node_iff.mp h).2.2.2.2
theorem isDistinctLabels_isPermOf {T : BinaryTree ℕ} (h : isDistinctLabels T) :
    IsPermOf (labelSet T) (inorder T) :=
  (isPermOf_def _ _).mpr ⟨(isDistinctLabels_def T).mp h, inorder_toFinset T⟩

/-- Heap-order condition: every node's label is strictly less than all labels in both subtrees. -/
def isHeapOrdered : BinaryTree ℕ → Prop
  | .nil => True
  | .node v l r =>
    (∀ x ∈ labelSet l, v < x) ∧ (∀ x ∈ labelSet r, v < x) ∧ isHeapOrdered l ∧ isHeapOrdered r

@[simp] theorem isHeapOrdered_nil : isHeapOrdered .nil := by rw [isHeapOrdered]; trivial
@[simp, grind =] theorem isHeapOrdered_node_iff (v : ℕ) (l r : BinaryTree ℕ) :
    isHeapOrdered (.node v l r) ↔
      (∀ x ∈ labelSet l, v < x) ∧ (∀ x ∈ labelSet r, v < x) ∧
        isHeapOrdered l ∧ isHeapOrdered r := by rw [isHeapOrdered]
/-- Computable decidability of `isHeapOrdered`. -/
instance instDecidablePredIsHeapOrdered : DecidablePred isHeapOrdered
  | .nil => isTrue isHeapOrdered_nil
  | .node v l r =>
    let _ := instDecidablePredIsHeapOrdered l
    let _ := instDecidablePredIsHeapOrdered r
    decidable_of_iff ((∀ x ∈ labelSet l, v < x) ∧ (∀ x ∈ labelSet r, v < x) ∧
      isHeapOrdered l ∧ isHeapOrdered r) (isHeapOrdered_node_iff v l r).symm

theorem isHeapOrdered_left {v : ℕ} {l r : BinaryTree ℕ}
    (h : isHeapOrdered (.node v l r)) : isHeapOrdered l :=
  ((isHeapOrdered_node_iff v l r).mp h).2.2.1
theorem isHeapOrdered_right {v : ℕ} {l r : BinaryTree ℕ}
    (h : isHeapOrdered (.node v l r)) : isHeapOrdered r :=
  ((isHeapOrdered_node_iff v l r).mp h).2.2.2
theorem isHeapOrdered_lt_left {v : ℕ} {l r : BinaryTree ℕ}
    (h : isHeapOrdered (.node v l r)) {x : ℕ} (hx : x ∈ labelSet l) : v < x :=
  ((isHeapOrdered_node_iff v l r).mp h).1 x hx
theorem isHeapOrdered_lt_right {v : ℕ} {l r : BinaryTree ℕ}
    (h : isHeapOrdered (.node v l r)) {x : ℕ} (hx : x ∈ labelSet r) : v < x :=
  ((isHeapOrdered_node_iff v l r).mp h).2.1 x hx
theorem isHeapOrdered_root_le_mem {v : ℕ} {l r : BinaryTree ℕ}
    (h : isHeapOrdered (.node v l r)) {x : ℕ} (hx : x ∈ labelSet (.node v l r)) : v ≤ x := by
  simp only [labelSet_node, Finset.mem_insert, Finset.mem_union] at hx
  rcases hx with rfl | hxl | hxr
  · exact le_rfl
  · exact (isHeapOrdered_lt_left h hxl).le
  · exact (isHeapOrdered_lt_right h hxr).le

/-- Increasing binary tree on `S : Finset ℕ` (`\mathcal{B}_S`). -/
def IsIncBinTree (S : Finset ℕ) (T : BinaryTree ℕ) : Prop :=
  isDistinctLabels T ∧ isHeapOrdered T ∧ labelSet T = S

theorem isIncBinTree_def (S : Finset ℕ) (T : BinaryTree ℕ) :
    IsIncBinTree S T ↔ isDistinctLabels T ∧ isHeapOrdered T ∧ labelSet T = S := by
  rw [IsIncBinTree]
/-- Computable decidability of `IsIncBinTree S`. -/
instance instDecidablePredIsIncBinTree (S : Finset ℕ) : DecidablePred (IsIncBinTree S) := fun T ↦
  decidable_of_iff (isDistinctLabels T ∧ isHeapOrdered T ∧ labelSet T = S)
    (isIncBinTree_def S T).symm
@[simp, grind =] theorem isIncBinTree_nil_iff {S : Finset ℕ} :
    IsIncBinTree S .nil ↔ S = ∅ := by simp [isIncBinTree_def, eq_comm]

theorem isIncBinTree_node_iff {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ} :
    IsIncBinTree S (.node v l r) ↔
      IsIncBinTree (labelSet l) l ∧ IsIncBinTree (labelSet r) r ∧
        Disjoint (labelSet l) (labelSet r) ∧ v ∉ labelSet l ∧ v ∉ labelSet r ∧
        (∀ x ∈ labelSet l, v < x) ∧ (∀ x ∈ labelSet r, v < x) ∧
        insert v (labelSet l ∪ labelSet r) = S := by
  simp only [isIncBinTree_def, isDistinctLabels_node_iff, isHeapOrdered_node_iff, labelSet_node,
    and_true]; tauto

theorem isIncBinTree_node_split {S A B : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (hl : IsIncBinTree A l) (hr : IsIncBinTree B r) (hdisj : Disjoint A B)
    (hvl : v ∉ A) (hvr : v ∉ B) (halt : ∀ x ∈ A, v < x) (hart : ∀ x ∈ B, v < x)
    (hS : insert v (A ∪ B) = S) : IsIncBinTree S (.node v l r) := by
  rw [isIncBinTree_node_iff, hl.2.2, hr.2.2]; exact ⟨hl, hr, hdisj, hvl, hvr, halt, hart, hS⟩

theorem IsIncBinTree.distinctLabels {S : Finset ℕ} {T : BinaryTree ℕ}
    (h : IsIncBinTree S T) : isDistinctLabels T := h.1
theorem IsIncBinTree.heapOrdered {S : Finset ℕ} {T : BinaryTree ℕ}
    (h : IsIncBinTree S T) : isHeapOrdered T := h.2.1
theorem IsIncBinTree.labelSet_eq {S : Finset ℕ} {T : BinaryTree ℕ}
    (h : IsIncBinTree S T) : labelSet T = S := h.2.2
theorem IsIncBinTree.left {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsIncBinTree S (.node v l r)) : IsIncBinTree (labelSet l) l :=
  (isIncBinTree_node_iff.mp h).1
theorem IsIncBinTree.right {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsIncBinTree S (.node v l r)) : IsIncBinTree (labelSet r) r :=
  (isIncBinTree_node_iff.mp h).2.1
theorem IsIncBinTree.root_mem {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsIncBinTree S (.node v l r)) : v ∈ S := by rw [← h.labelSet_eq]; simp
theorem IsIncBinTree.root_le_mem {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsIncBinTree S (.node v l r)) {x : ℕ} (hx : x ∈ S) : v ≤ x :=
  isHeapOrdered_root_le_mem h.heapOrdered (h.labelSet_eq.symm ▸ hx)
theorem IsIncBinTree.root_lt_left {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsIncBinTree S (.node v l r)) {x : ℕ} (hx : x ∈ labelSet l) : v < x :=
  isHeapOrdered_lt_left h.heapOrdered hx
theorem IsIncBinTree.root_lt_right {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsIncBinTree S (.node v l r)) {x : ℕ} (hx : x ∈ labelSet r) : v < x :=
  isHeapOrdered_lt_right h.heapOrdered hx
theorem IsIncBinTree.notMem_left {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsIncBinTree S (.node v l r)) : v ∉ labelSet l :=
  isDistinctLabels_notMem_left h.distinctLabels
theorem IsIncBinTree.notMem_right {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsIncBinTree S (.node v l r)) : v ∉ labelSet r :=
  isDistinctLabels_notMem_right h.distinctLabels
theorem IsIncBinTree.disjoint {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsIncBinTree S (.node v l r)) : Disjoint (labelSet l) (labelSet r) :=
  isDistinctLabels_disjoint h.distinctLabels
theorem IsIncBinTree.isPermOf_inorder {S : Finset ℕ} {T : BinaryTree ℕ}
    (h : IsIncBinTree S T) : IsPermOf S (inorder T) :=
  h.labelSet_eq ▸ isDistinctLabels_isPermOf h.distinctLabels
theorem IsIncBinTree.numNodes_eq_card {S : Finset ℕ} {T : BinaryTree ℕ}
    (h : IsIncBinTree S T) : T.numNodes = S.card := by
  rw [← inorder_length, h.isPermOf_inorder.length_eq]

/-- The classical bijection `theta : List ℕ → BinaryTree ℕ` constructing the increasing binary
tree from the one-line notation of a word via recursive minimum splitting. -/
def theta (w : List ℕ) : BinaryTree ℕ :=
  if hw : w = [] then .nil
  else let p := splitMin w hw; .node p.2.1 (theta p.1) (theta p.2.2)
termination_by w.length
decreasing_by
  · exact splitMin_length_left_lt w hw
  · exact splitMin_length_right_lt w hw

@[simp, grind =] theorem theta_nil : theta [] = .nil := by rw [theta]; simp
theorem theta_ne_nil {w : List ℕ} (hw : w ≠ []) :
    theta w = let p := splitMin w hw; .node p.2.1 (theta p.1) (theta p.2.2) := by
  conv_lhs => rw [theta]; simp [hw]
@[simp, grind =] theorem theta_singleton (a : ℕ) : theta [a] = .node a .nil .nil := by
  rw [theta_ne_nil (List.cons_ne_nil a [])]; simp
@[simp, grind =] theorem theta_eq_nil_iff {w : List ℕ} : theta w = .nil ↔ w = [] := by
  by_cases hw : w = []
  · subst hw; simp
  · rw [theta_ne_nil hw]; simp [hw]
theorem theta_ne_nil_iff {w : List ℕ} : theta w ≠ .nil ↔ w ≠ [] := theta_eq_nil_iff.not

theorem theta_split {w α β : List ℕ} {m : ℕ} (hw : w ≠ []) (hnd : w.Nodup)
    (happ : w = α ++ [m] ++ β) (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    theta w = .node m (theta α) (theta β) := by
  rw [theta_ne_nil hw, (splitMin_eq_iff hw hnd).mpr ⟨happ, ha, hb⟩]

theorem theta_append_singleton_append {α β : List ℕ} {m : ℕ}
    (hnd : (α ++ [m] ++ β).Nodup) (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    theta (α ++ [m] ++ β) = .node m (theta α) (theta β) :=
  theta_split (by simp) hnd rfl ha hb

@[simp, grind =] theorem inorder_theta (w : List ℕ) : inorder (theta w) = w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    subst hn; by_cases hw : w = []
    · subst hw; simp
    · rw [theta_ne_nil hw]; dsimp only
      rw [inorder_node, ih _ (splitMin_length_left_lt w hw) _ rfl,
        ih _ (splitMin_length_right_lt w hw) _ rfl, splitMin_append w hw]

@[simp, grind =] theorem labelSet_theta (w : List ℕ) : labelSet (theta w) = w.toFinset := by
  rw [← inorder_toFinset, inorder_theta]
@[simp] theorem numNodes_theta (w : List ℕ) : (theta w).numNodes = w.length := by
  rw [← inorder_length, inorder_theta]
@[simp, grind =] theorem isDistinctLabels_theta_iff (w : List ℕ) :
    isDistinctLabels (theta w) ↔ w.Nodup := by simp [isDistinctLabels_def]

theorem isHeapOrdered_theta : ∀ {w : List ℕ}, w.Nodup → isHeapOrdered (theta w) := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    intro hnd; subst hn; by_cases hw : w = []
    · subst hw; simp
    · rw [theta_ne_nil hw]; dsimp only; rw [isHeapOrdered_node_iff, labelSet_theta, labelSet_theta]
      exact ⟨fun a ha ↦ splitMin_lt_left hw (List.mem_toFinset.mp ha),
        fun b hb ↦ splitMin_lt_right hw hnd (List.mem_toFinset.mp hb),
        ih _ (splitMin_length_left_lt w hw) rfl (splitMin_nodup_left hw hnd),
        ih _ (splitMin_length_right_lt w hw) rfl (splitMin_nodup_right hw hnd)⟩

@[simp, grind =] theorem isIncBinTree_theta_iff {S : Finset ℕ} {w : List ℕ} :
    IsIncBinTree S (theta w) ↔ IsPermOf S w := by
  rw [isIncBinTree_def, isDistinctLabels_theta_iff, labelSet_theta, isPermOf_def]
  exact ⟨fun ⟨hnd, _, hset⟩ ↦ ⟨hnd, hset⟩, fun ⟨hnd, hset⟩ ↦ ⟨hnd, isHeapOrdered_theta hnd, hset⟩⟩

theorem theta_inorder {T : BinaryTree ℕ} (hd : isDistinctLabels T) (hh : isHeapOrdered T) :
    theta (inorder T) = T := by
  induction T with
  | nil => simp
  | node v l r ihl ihr =>
    have hnd : (inorder l ++ [v] ++ inorder r).Nodup := by simpa [isDistinctLabels_def] using hd
    rw [inorder_node, theta_append_singleton_append hnd
        (fun a ha ↦ isHeapOrdered_lt_left hh (mem_labelSet_iff_mem_inorder.mpr ha))
        (fun b hb ↦ isHeapOrdered_lt_right hh (mem_labelSet_iff_mem_inorder.mpr hb)),
      ihl (isDistinctLabels_left hd) (isHeapOrdered_left hh),
      ihr (isDistinctLabels_right hd) (isHeapOrdered_right hh)]

theorem IsIncBinTree.theta_inorder {S : Finset ℕ} {T : BinaryTree ℕ} (h : IsIncBinTree S T) :
    theta (inorder T) = T :=
  Papers.arxiv_2608_11771.theta_inorder h.distinctLabels h.heapOrdered

theorem theta_injective : Function.Injective theta := fun _ _ h ↦ by
  simpa using congrArg inorder h

/-- Explicit equivalence between `PermOf S` and increasing binary trees on `S`. -/
def thetaEquivIncBinTree (S : Finset ℕ) :
    PermOf S ≃ { T : BinaryTree ℕ // IsIncBinTree S T } where
  toFun := fun w ↦ ⟨theta w.1, isIncBinTree_theta_iff.mpr w.2⟩
  invFun := fun T ↦ ⟨inorder T.1, T.2.isPermOf_inorder⟩
  left_inv := fun w ↦ Subtype.ext (inorder_theta w.1)
  right_inv := fun T ↦ Subtype.ext T.2.theta_inorder

@[simp] theorem thetaEquivIncBinTree_apply_coe (S : Finset ℕ) (w : PermOf S) :
    (thetaEquivIncBinTree S w).1 = theta w.1 := by rw [thetaEquivIncBinTree]; rfl
@[simp] theorem thetaEquivIncBinTree_symm_apply_coe (S : Finset ℕ)
    (T : { T : BinaryTree ℕ // IsIncBinTree S T }) :
    ((thetaEquivIncBinTree S).symm T).1 = inorder T.1 := by rw [thetaEquivIncBinTree]; rfl

/-- The finset of all increasing binary trees on `S : Finset ℕ`. -/
def incBinTrees (S : Finset ℕ) : Finset (BinaryTree ℕ) := (permFinset S).image theta

theorem incBinTrees_def (S : Finset ℕ) :
    incBinTrees S = (permFinset S).image theta := by rw [incBinTrees]
@[simp, grind =] theorem mem_incBinTrees_iff {S : Finset ℕ} {T : BinaryTree ℕ} :
    T ∈ incBinTrees S ↔ IsIncBinTree S T := by
  rw [incBinTrees_def, Finset.mem_image]
  exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ isIncBinTree_theta_iff.mpr (mem_permFinset_iff.mp hw),
    fun hT ↦ ⟨inorder T, mem_permFinset_iff.mpr hT.isPermOf_inorder, hT.theta_inorder⟩⟩
@[simp, grind =] theorem card_incBinTrees (S : Finset ℕ) :
    (incBinTrees S).card = S.card.factorial := by
  rw [incBinTrees_def, Finset.card_image_of_injective _ theta_injective, card_permFinset]

end TraversalsAndIncreasingTrees

/-! ### 2. Tree statistics and correspondences with `inorder` and `theta` -/

section TreeStatistics

/-- The left arm of `T`: labels along the maximal left chain starting at the root. -/
def leftArm : BinaryTree ℕ → List ℕ
  | .nil => []
  | .node v l _ => v :: leftArm l

@[simp, grind =] theorem leftArm_nil : leftArm .nil = [] := by rw [leftArm]
@[simp, grind =] theorem leftArm_node (v : ℕ) (l r : BinaryTree ℕ) :
    leftArm (.node v l r) = v :: leftArm l := by rw [leftArm]
@[simp, grind =] theorem leftArm_eq_nil_iff {T : BinaryTree ℕ} :
    leftArm T = [] ↔ T = .nil := by cases T <;> simp
theorem leftArm_ne_nil_iff {T : BinaryTree ℕ} : leftArm T ≠ [] ↔ T ≠ .nil :=
  leftArm_eq_nil_iff.not

theorem mem_labelSet_of_mem_leftArm :
    ∀ {T : BinaryTree ℕ} {x : ℕ}, x ∈ leftArm T → x ∈ labelSet T
  | .nil, _, hx => by simp at hx
  | .node v l r, _, hx => by
    simp only [leftArm_node, List.mem_cons, labelSet_node, Finset.mem_insert,
      Finset.mem_union] at hx ⊢
    exact hx.elim Or.inl fun h ↦ Or.inr (Or.inl (mem_labelSet_of_mem_leftArm h))

/-- The right arm of `T`: labels along the maximal right chain starting at the root. -/
def rightArm : BinaryTree ℕ → List ℕ
  | .nil => []
  | .node v _ r => v :: rightArm r

@[simp, grind =] theorem rightArm_nil : rightArm .nil = [] := by rw [rightArm]
@[simp, grind =] theorem rightArm_node (v : ℕ) (l r : BinaryTree ℕ) :
    rightArm (.node v l r) = v :: rightArm r := by rw [rightArm]
@[simp, grind =] theorem rightArm_eq_nil_iff {T : BinaryTree ℕ} :
    rightArm T = [] ↔ T = .nil := by cases T <;> simp
theorem rightArm_ne_nil_iff {T : BinaryTree ℕ} : rightArm T ≠ [] ↔ T ≠ .nil :=
  rightArm_eq_nil_iff.not

theorem mem_labelSet_of_mem_rightArm :
    ∀ {T : BinaryTree ℕ} {x : ℕ}, x ∈ rightArm T → x ∈ labelSet T
  | .nil, _, hx => by simp at hx
  | .node v l r, _, hx => by
    simp only [rightArm_node, List.mem_cons, labelSet_node, Finset.mem_insert,
      Finset.mem_union] at hx ⊢
    exact hx.elim Or.inl fun h ↦ Or.inr (Or.inr (mem_labelSet_of_mem_rightArm h))

/-- Size of the left arm of `T` (`\larm(T)`). -/
def larm (T : BinaryTree ℕ) : ℕ := (leftArm T).length

theorem larm_def (T : BinaryTree ℕ) : larm T = (leftArm T).length := by rw [larm]
@[simp, grind =] theorem larm_nil : larm .nil = 0 := by rw [larm_def]; simp
@[simp, grind =] theorem larm_node (v : ℕ) (l r : BinaryTree ℕ) :
    larm (.node v l r) = larm l + 1 := by simp [larm_def]
@[simp, grind =] theorem larm_eq_zero_iff {T : BinaryTree ℕ} :
    larm T = 0 ↔ T = .nil := by cases T <;> simp

/-- Number of left edges of `T` (`\l(T)`). -/
def leftEdgeCount : BinaryTree ℕ → ℕ
  | .nil => 0
  | .node _ l r => (if l = .nil then 0 else 1) + leftEdgeCount l + leftEdgeCount r

@[simp, grind =] theorem leftEdgeCount_nil : leftEdgeCount .nil = 0 := by rw [leftEdgeCount]
@[simp, grind =] theorem leftEdgeCount_node (v : ℕ) (l r : BinaryTree ℕ) :
    leftEdgeCount (.node v l r) =
      (if l = .nil then 0 else 1) + leftEdgeCount l + leftEdgeCount r := by rw [leftEdgeCount]

/-- Set of left tops of `T`: labels of nodes having a nonempty left child (`\Lefttop(T)`). -/
def leftTops : BinaryTree ℕ → Finset ℕ
  | .nil => ∅
  | .node v l r => leftTops l ∪ leftTops r ∪ if l = .nil then ∅ else {v}

@[simp, grind =] theorem leftTops_nil : leftTops .nil = ∅ := by rw [leftTops]
@[simp, grind =] theorem leftTops_node (v : ℕ) (l r : BinaryTree ℕ) :
    leftTops (.node v l r) =
      leftTops l ∪ leftTops r ∪ if l = .nil then ∅ else {v} := by rw [leftTops]

theorem leftTops_subset_labelSet : ∀ T : BinaryTree ℕ, leftTops T ⊆ labelSet T
  | .nil => by simp
  | .node v l r => fun x hx ↦ by
    simp only [leftTops_node, labelSet_node, Finset.mem_union, Finset.mem_insert] at hx ⊢
    rcases hx with (h | h) | h
    · exact Or.inr (Or.inl (leftTops_subset_labelSet l h))
    · exact Or.inr (Or.inr (leftTops_subset_labelSet r h))
    · split_ifs at h
      · simp at h
      · exact Or.inl (Finset.mem_singleton.mp h)

theorem card_leftTops_eq_leftEdgeCount {T : BinaryTree ℕ} (h : isDistinctLabels T) :
    (leftTops T).card = leftEdgeCount T := by
  induction T with
  | nil => simp
  | node v l r ihl ihr =>
    have hdisj : Disjoint (leftTops l) (leftTops r) :=
      (isDistinctLabels_disjoint h).mono (leftTops_subset_labelSet l) (leftTops_subset_labelSet r)
    have hv_not : v ∉ leftTops l ∪ leftTops r := fun hv ↦ (Finset.mem_union.mp hv).elim
      (fun h1 ↦ isDistinctLabels_notMem_left h (leftTops_subset_labelSet l h1))
      (fun h2 ↦ isDistinctLabels_notMem_right h (leftTops_subset_labelSet r h2))
    rw [leftTops_node, leftEdgeCount_node]
    by_cases hl : l = .nil
    · subst hl; simp [ihr (isDistinctLabels_right h)]
    · simp only [hl, ↓reduceIte]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hv_not),
        Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
        ihl (isDistinctLabels_left h), ihr (isDistinctLabels_right h)]
      omega

theorem desbot_inorder_eq_leftTops {T : BinaryTree ℕ} (h : isHeapOrdered T) :
    desbot (inorder T) = leftTops T := by
  induction T with
  | nil => simp
  | node v l r ihl ihr =>
    rw [inorder_node,
      desbot_split_min (fun a ha ↦ isHeapOrdered_lt_left h (mem_labelSet_iff_mem_inorder.mpr ha))
        (fun b hb ↦ isHeapOrdered_lt_right h (mem_labelSet_iff_mem_inorder.mpr hb)),
      ihl (isHeapOrdered_left h), ihr (isHeapOrdered_right h), leftTops_node]; simp

theorem desbot_eq_leftTops_theta {w : List ℕ} (hnd : w.Nodup) :
    desbot w = leftTops (theta w) := by
  conv_lhs => rw [← inorder_theta w]
  exact desbot_inorder_eq_leftTops (isHeapOrdered_theta hnd)

theorem des_inorder_eq_leftEdgeCount {T : BinaryTree ℕ} (hd : isDistinctLabels T)
    (hh : isHeapOrdered T) : des (inorder T) = leftEdgeCount T := by
  rw [des_def, desbot_inorder_eq_leftTops hh, card_leftTops_eq_leftEdgeCount hd]

theorem des_eq_leftEdgeCount_theta {w : List ℕ} (hnd : w.Nodup) :
    des w = leftEdgeCount (theta w) := by
  rw [des_def, desbot_eq_leftTops_theta hnd,
    card_leftTops_eq_leftEdgeCount ((isDistinctLabels_theta_iff w).mpr hnd)]

/-- Optional label of the leftmost node on the left arm of `T` (`\first(T)`). -/
def firstTree? (T : BinaryTree ℕ) : Option ℕ := (leftArm T).getLast?

theorem firstTree?_def (T : BinaryTree ℕ) :
    firstTree? T = (leftArm T).getLast? := by rw [firstTree?]
@[simp, grind =] theorem firstTree?_nil : firstTree? .nil = none := by rw [firstTree?_def]; simp
@[simp, grind =] theorem firstTree?_node (v : ℕ) (l r : BinaryTree ℕ) :
    firstTree? (.node v l r) = if l = .nil then some v else firstTree? l := by
  cases l <;> simp [firstTree?_def]
@[simp, grind =] theorem firstTree?_eq_none_iff {T : BinaryTree ℕ} :
    firstTree? T = none ↔ T = .nil := by
  cases T with | nil => simp | node v l r =>
    simp [firstTree?_def]

/-- Guarded label of the leftmost node on the left arm of a nonempty tree `T`. -/
def firstTreeVal (T : BinaryTree ℕ) (hT : T ≠ .nil) : ℕ :=
  (leftArm T).getLast (leftArm_ne_nil_iff.mpr hT)

theorem firstTreeVal_def (T : BinaryTree ℕ) (hT : T ≠ .nil) :
    firstTreeVal T hT = (leftArm T).getLast (leftArm_ne_nil_iff.mpr hT) := by rw [firstTreeVal]
theorem firstTree?_eq_some_firstTreeVal {T : BinaryTree ℕ} (hT : T ≠ .nil) :
    firstTree? T = some (firstTreeVal T hT) := by
  rw [firstTree?_def, firstTreeVal_def, List.getLast?_eq_some_getLast]
theorem firstTree?_eq_some_iff {T : BinaryTree ℕ} {k : ℕ} :
    firstTree? T = some k ↔ ∃ hT : T ≠ .nil, firstTreeVal T hT = k := by
  cases T with | nil => simp | node v l r => simp [firstTree?_eq_some_firstTreeVal]
theorem firstTreeVal_mem_labelSet {T : BinaryTree ℕ} (hT : T ≠ .nil) :
    firstTreeVal T hT ∈ labelSet T :=
  mem_labelSet_of_mem_leftArm (List.getLast_mem (leftArm_ne_nil_iff.mpr hT))
theorem firstTree?_eq_first?_inorder (T : BinaryTree ℕ) :
    firstTree? T = first? (inorder T) := by
  induction T with | nil => simp | node v l r ihl _ =>
    rw [firstTree?_node, inorder_node, first?_append_singleton_append, ihl]; simp
@[simp, grind =] theorem firstTree?_theta (w : List ℕ) : firstTree? (theta w) = first? w := by
  rw [firstTree?_eq_first?_inorder, inorder_theta]

/-- Optional label of the rightmost node on the right arm of `T` (`\last(T)`). -/
def lastTree? (T : BinaryTree ℕ) : Option ℕ := (rightArm T).getLast?

theorem lastTree?_def (T : BinaryTree ℕ) :
    lastTree? T = (rightArm T).getLast? := by rw [lastTree?]
@[simp, grind =] theorem lastTree?_nil : lastTree? .nil = none := by rw [lastTree?_def]; simp
@[simp, grind =] theorem lastTree?_node (v : ℕ) (l r : BinaryTree ℕ) :
    lastTree? (.node v l r) = if r = .nil then some v else lastTree? r := by
  cases r <;> simp [lastTree?_def]
@[simp, grind =] theorem lastTree?_eq_none_iff {T : BinaryTree ℕ} :
    lastTree? T = none ↔ T = .nil := by
  cases T with | nil => simp | node v l r =>
    simp [lastTree?_def]

/-- Guarded label of the rightmost node on the right arm of a nonempty tree `T`. -/
def lastTreeVal (T : BinaryTree ℕ) (hT : T ≠ .nil) : ℕ :=
  (rightArm T).getLast (rightArm_ne_nil_iff.mpr hT)

theorem lastTreeVal_def (T : BinaryTree ℕ) (hT : T ≠ .nil) :
    lastTreeVal T hT = (rightArm T).getLast (rightArm_ne_nil_iff.mpr hT) := by rw [lastTreeVal]
theorem lastTree?_eq_some_lastTreeVal {T : BinaryTree ℕ} (hT : T ≠ .nil) :
    lastTree? T = some (lastTreeVal T hT) := by
  rw [lastTree?_def, lastTreeVal_def, List.getLast?_eq_some_getLast]
theorem lastTree?_eq_some_iff {T : BinaryTree ℕ} {k : ℕ} :
    lastTree? T = some k ↔ ∃ hT : T ≠ .nil, lastTreeVal T hT = k := by
  cases T with | nil => simp | node v l r => simp [lastTree?_eq_some_lastTreeVal]
theorem lastTreeVal_mem_labelSet {T : BinaryTree ℕ} (hT : T ≠ .nil) :
    lastTreeVal T hT ∈ labelSet T :=
  mem_labelSet_of_mem_rightArm (List.getLast_mem (rightArm_ne_nil_iff.mpr hT))
theorem lastTree?_eq_last?_inorder (T : BinaryTree ℕ) :
    lastTree? T = last? (inorder T) := by
  induction T with | nil => simp | node v l r _ ihr =>
    rw [lastTree?_node, inorder_node, last?_append_singleton_append, ihr]; simp
@[simp, grind =] theorem lastTree?_theta (w : List ℕ) : lastTree? (theta w) = last? w := by
  rw [lastTree?_eq_last?_inorder, inorder_theta]

/-- Optional maximum label of `T` (`none` if `T = .nil`). -/
def maxLabel? (T : BinaryTree ℕ) : Option ℕ :=
  if h : (labelSet T).Nonempty then some ((labelSet T).max' h) else none

theorem maxLabel?_def (T : BinaryTree ℕ) :
    maxLabel? T = if h : (labelSet T).Nonempty then some ((labelSet T).max' h) else none := by
  rw [maxLabel?]
@[simp, grind =] theorem maxLabel?_nil : maxLabel? .nil = none := by simp [maxLabel?_def]

/-- Totalized maximum label of `T` (`0` if `T = .nil`, `\max(T)` otherwise). -/
def maxLabel (T : BinaryTree ℕ) : ℕ :=
  if h : (labelSet T).Nonempty then (labelSet T).max' h else 0

theorem maxLabel_def (T : BinaryTree ℕ) :
    maxLabel T = if h : (labelSet T).Nonempty then (labelSet T).max' h else 0 := by rw [maxLabel]
@[simp, grind =] theorem maxLabel_nil : maxLabel .nil = 0 := by simp [maxLabel_def]

theorem maxLabel?_eq_some_maxLabel {T : BinaryTree ℕ} (hT : T ≠ .nil) :
    maxLabel? T = some (maxLabel T) := by
  have hne := labelSet_nonempty_iff.mpr hT; simp [maxLabel?_def, maxLabel_def, hne]
@[simp, grind =] theorem maxLabel?_eq_none_iff {T : BinaryTree ℕ} :
    maxLabel? T = none ↔ T = .nil := by
  by_cases hT : T = .nil
  · subst hT; simp
  · simp [maxLabel?_eq_some_maxLabel hT, hT]
theorem maxLabel_mem {T : BinaryTree ℕ} (hT : T ≠ .nil) : maxLabel T ∈ labelSet T := by
  have hne := labelSet_nonempty_iff.mpr hT
  simpa only [maxLabel_def, hne, ↓reduceDIte] using (labelSet T).max'_mem hne
theorem le_maxLabel {T : BinaryTree ℕ} {x : ℕ} (hx : x ∈ labelSet T) : x ≤ maxLabel T := by
  have hne : (labelSet T).Nonempty := ⟨x, hx⟩
  simpa only [maxLabel_def, hne, ↓reduceDIte] using Finset.le_max' (labelSet T) x hx

@[simp] theorem maxLabel_node (v : ℕ) (l r : BinaryTree ℕ) :
    maxLabel (.node v l r) = max v (max (maxLabel l) (maxLabel r)) := by
  refine le_antisymm ?_ (max_le (le_maxLabel (mem_labelSet_root v l r)) (max_le ?_ ?_))
  · have hm := maxLabel_mem (T := .node v l r) (by simp)
    simp only [labelSet_node, Finset.mem_insert, Finset.mem_union] at hm
    rcases hm with h1 | h2 | h3
    · rw [h1]; exact le_max_left _ _
    · exact le_trans (le_maxLabel h2) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (le_maxLabel h3) (le_trans (le_max_right _ _) (le_max_right _ _))
  · by_cases hl : l = .nil
    · subst hl; simp
    · exact le_maxLabel (labelSet_left_subset v l r (maxLabel_mem hl))
  · by_cases hr : r = .nil
    · subst hr; simp
    · exact le_maxLabel (labelSet_right_subset v l r (maxLabel_mem hr))

/-- Total number of odd right chains excluding the right arm of `T` (`\orc^*(T)`). -/
def orcStar : BinaryTree ℕ → ℕ
  | .nil => 0
  | .node _ l r =>
    (if l ≠ .nil ∧ Odd (rightArm l).length then 1 else 0) + orcStar l + orcStar r

@[simp, grind =] theorem orcStar_nil : orcStar .nil = 0 := by rw [orcStar]
@[simp, grind =] theorem orcStar_node (v : ℕ) (l r : BinaryTree ℕ) :
    orcStar (.node v l r) =
      (if l ≠ .nil ∧ Odd (rightArm l).length then 1 else 0) + orcStar l + orcStar r := by
  rw [orcStar]

end TreeStatistics

/-! ### 3. Jacobi, André I, André II, and Simsun trees -/

section TreeClasses

/-- Structural Jacobi condition: every left child has an even-length right arm. -/
def IsJacobiSubtree : BinaryTree ℕ → Prop
  | .nil => True
  | .node _ l r => Even (rightArm l).length ∧ IsJacobiSubtree l ∧ IsJacobiSubtree r

@[simp] theorem isJacobiSubtree_nil : IsJacobiSubtree .nil := by rw [IsJacobiSubtree]; trivial
@[simp, grind =] theorem isJacobiSubtree_node_iff (v : ℕ) (l r : BinaryTree ℕ) :
    IsJacobiSubtree (.node v l r) ↔
      Even (rightArm l).length ∧ IsJacobiSubtree l ∧ IsJacobiSubtree r := by rw [IsJacobiSubtree]
/-- Computable decidability of `IsJacobiSubtree`. -/
instance instDecidablePredIsJacobiSubtree : DecidablePred IsJacobiSubtree
  | .nil => isTrue isJacobiSubtree_nil
  | .node v l r =>
    let _ := instDecidablePredIsJacobiSubtree l
    let _ := instDecidablePredIsJacobiSubtree r
    decidable_of_iff (Even (rightArm l).length ∧ IsJacobiSubtree l ∧ IsJacobiSubtree r)
      (isJacobiSubtree_node_iff v l r).symm

theorem orcStar_eq_zero_iff_isJacobiSubtree (T : BinaryTree ℕ) :
    orcStar T = 0 ↔ IsJacobiSubtree T := by
  induction T with | nil => simp | node v l r ihl ihr =>
    rw [orcStar_node, isJacobiSubtree_node_iff, ← ihl, ← ihr]
    by_cases hl : l = .nil
    · subst hl; simp
    · simp only [hl, ne_eq, not_false_eq_true, true_and, ← Nat.not_even_iff_odd]
      by_cases hev : Even (rightArm l).length <;> simp [hev, Nat.add_eq_zero_iff]

/-- Jacobi tree on `S : Finset ℕ` (`\mathcal{JB}_S`). -/
def IsJacobiTree (S : Finset ℕ) (T : BinaryTree ℕ) : Prop :=
  IsIncBinTree S T ∧ IsJacobiSubtree T

theorem isJacobiTree_def (S : Finset ℕ) (T : BinaryTree ℕ) :
    IsJacobiTree S T ↔ IsIncBinTree S T ∧ IsJacobiSubtree T := by rw [IsJacobiTree]
/-- Computable decidability of `IsJacobiTree S`. -/
instance instDecidablePredIsJacobiTree (S : Finset ℕ) : DecidablePred (IsJacobiTree S) := fun T ↦
  decidable_of_iff (IsIncBinTree S T ∧ IsJacobiSubtree T) (isJacobiTree_def S T).symm
@[simp, grind =] theorem isJacobiTree_nil_iff {S : Finset ℕ} :
    IsJacobiTree S .nil ↔ S = ∅ := by simp [isJacobiTree_def]
theorem isJacobiTree_node_iff {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ} :
    IsJacobiTree S (.node v l r) ↔
      IsIncBinTree S (.node v l r) ∧ Even (rightArm l).length ∧
        IsJacobiSubtree l ∧ IsJacobiSubtree r := by simp [isJacobiTree_def]
theorem IsJacobiTree.incBinTree {S : Finset ℕ} {T : BinaryTree ℕ}
    (h : IsJacobiTree S T) : IsIncBinTree S T := h.1
theorem IsJacobiTree.subtree {S : Finset ℕ} {T : BinaryTree ℕ}
    (h : IsJacobiTree S T) : IsJacobiSubtree T := h.2
theorem IsJacobiTree.even_left_rightArm {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsJacobiTree S (.node v l r)) : Even (rightArm l).length := h.2.1
theorem IsJacobiTree.left {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsJacobiTree S (.node v l r)) : IsJacobiTree (labelSet l) l :=
  ⟨h.incBinTree.left, h.2.2.1⟩
theorem IsJacobiTree.right {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsJacobiTree S (.node v l r)) : IsJacobiTree (labelSet r) r :=
  ⟨h.incBinTree.right, h.2.2.2⟩

/-- The finset of Jacobi trees on `S : Finset ℕ`. -/
def jacobiTrees (S : Finset ℕ) : Finset (BinaryTree ℕ) :=
  (incBinTrees S).filter IsJacobiSubtree

theorem jacobiTrees_def (S : Finset ℕ) :
    jacobiTrees S = (incBinTrees S).filter IsJacobiSubtree := by rw [jacobiTrees]
@[simp, grind =] theorem mem_jacobiTrees_iff {S : Finset ℕ} {T : BinaryTree ℕ} :
    T ∈ jacobiTrees S ↔ IsJacobiTree S T := by simp [jacobiTrees_def, isJacobiTree_def]

/-- Root-level parametric André condition: leaf, or `r ≠ .nil` and `∀ a ∈ l, ∃ b ∈ r, rel a b`. -/
def IsAndreNodeWith (rel : ℕ → ℕ → Prop) : BinaryTree ℕ → Prop
  | .nil => True
  | .node _ l r =>
    (l = .nil ∧ r = .nil) ∨ (r ≠ .nil ∧ ∀ a ∈ labelSet l, ∃ b ∈ labelSet r, rel a b)

@[simp] theorem isAndreNodeWith_nil (rel : ℕ → ℕ → Prop) : IsAndreNodeWith rel .nil := by
  rw [IsAndreNodeWith]; trivial
@[simp, grind =] theorem isAndreNodeWith_node_iff (rel : ℕ → ℕ → Prop) (v : ℕ)
    (l r : BinaryTree ℕ) :
    IsAndreNodeWith rel (.node v l r) ↔
      (l = .nil ∧ r = .nil) ∨
        (r ≠ .nil ∧ ∀ a ∈ labelSet l, ∃ b ∈ labelSet r, rel a b) := by
  rw [IsAndreNodeWith]
/-- Computable decidability of `IsAndreNodeWith rel`. -/
instance instDecidablePredIsAndreNodeWith (rel : ℕ → ℕ → Prop) [DecidableRel rel] :
    DecidablePred (IsAndreNodeWith rel)
  | .nil => isTrue (isAndreNodeWith_nil rel)
  | .node v l r => decidable_of_iff
      ((l = .nil ∧ r = .nil) ∨ (r ≠ .nil ∧ ∀ a ∈ labelSet l, ∃ b ∈ labelSet r, rel a b))
      (isAndreNodeWith_node_iff rel v l r).symm

/-- Structural parametric André condition: every node satisfies `IsAndreNodeWith rel`. -/
def IsAndreSubtreeWith (rel : ℕ → ℕ → Prop) : BinaryTree ℕ → Prop
  | .nil => True
  | .node v l r =>
    IsAndreNodeWith rel (.node v l r) ∧ IsAndreSubtreeWith rel l ∧ IsAndreSubtreeWith rel r

@[simp] theorem isAndreSubtreeWith_nil (rel : ℕ → ℕ → Prop) : IsAndreSubtreeWith rel .nil := by
  rw [IsAndreSubtreeWith]; trivial
@[simp, grind =] theorem isAndreSubtreeWith_node_iff (rel : ℕ → ℕ → Prop) (v : ℕ)
    (l r : BinaryTree ℕ) :
    IsAndreSubtreeWith rel (.node v l r) ↔
      IsAndreNodeWith rel (.node v l r) ∧
        IsAndreSubtreeWith rel l ∧ IsAndreSubtreeWith rel r := by
  rw [IsAndreSubtreeWith]
/-- Computable decidability of `IsAndreSubtreeWith rel`. -/
instance instDecidablePredIsAndreSubtreeWith (rel : ℕ → ℕ → Prop) [DecidableRel rel] :
    DecidablePred (IsAndreSubtreeWith rel)
  | .nil => isTrue (isAndreSubtreeWith_nil rel)
  | .node v l r =>
    let _ := instDecidablePredIsAndreSubtreeWith rel l
    let _ := instDecidablePredIsAndreSubtreeWith rel r
    decidable_of_iff
      (IsAndreNodeWith rel (.node v l r) ∧ IsAndreSubtreeWith rel l ∧ IsAndreSubtreeWith rel r)
      (isAndreSubtreeWith_node_iff rel v l r).symm

theorem isAndreSubtreeWith_theta_iff (rel : ℕ → ℕ → Prop) :
    ∀ {w : List ℕ}, w.Nodup → (IsAndreSubtreeWith rel (theta w) ↔ IsAndreWith rel w) := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    intro hnd; subst hn
    cases w with
    | nil => simp [isAndreWith_of_length_le_one]
    | cons a t =>
      cases t with
      | nil => simp [isAndreWith_of_length_le_one]
      | cons b bs =>
        let w' := a :: b :: bs
        have hge2 : 2 ≤ w'.length := by simp [w']
        have hw : w' ≠ [] := by simp [w']
        have happ : w' = (splitMin w' hw).1 ++ [(splitMin w' hw).2.1] ++ (splitMin w' hw).2.2 :=
          (splitMin_append w' hw).symm
        have ha : ∀ x ∈ (splitMin w' hw).1, (splitMin w' hw).2.1 < x :=
          fun _ hx ↦ splitMin_lt_left hw hx
        have hb : ∀ y ∈ (splitMin w' hw).2.2, (splitMin w' hw).2.1 < y :=
          fun _ hy ↦ splitMin_lt_right hw hnd hy
        have hnl : ¬ ((splitMin w' hw).1 = [] ∧ (splitMin w' hw).2.2 = []) := fun ⟨h1, h2⟩ ↦ by
          have hlen := congrArg List.length happ; simp [h1, h2] at hlen; omega
        rw [theta_ne_nil hw]; dsimp only
        rw [isAndreSubtreeWith_node_iff, isAndreNodeWith_node_iff,
          ih _ (splitMin_length_left_lt w' hw) rfl (splitMin_nodup_left hw hnd),
          ih _ (splitMin_length_right_lt w' hw) rfl (splitMin_nodup_right hw hnd),
          isAndreWith_split_iff rel hge2 hnd happ ha hb]
        simp only [theta_eq_nil_iff, theta_ne_nil_iff, labelSet_theta, List.mem_toFinset, hnl,
          false_or]
        tauto

/-- Root-level André I condition: either a leaf or `max(T)` lies in the right subtree. -/
def IsAndreINode (T : BinaryTree ℕ) : Prop := IsAndreNodeWith (· < ·) T

theorem isAndreINode_def (T : BinaryTree ℕ) :
    IsAndreINode T ↔ IsAndreNodeWith (· < ·) T := by rw [IsAndreINode]
/-- Computable decidability of `IsAndreINode`. -/
instance instDecidablePredIsAndreINode : DecidablePred IsAndreINode := fun T ↦
  decidable_of_iff (IsAndreNodeWith (· < ·) T) (isAndreINode_def T).symm
@[simp] theorem isAndreINode_nil : IsAndreINode .nil := by simp [isAndreINode_def]
@[simp, grind =] theorem isAndreINode_node_iff (v : ℕ) (l r : BinaryTree ℕ) :
    IsAndreINode (.node v l r) ↔
      (l = .nil ∧ r = .nil) ∨ (r ≠ .nil ∧ ∀ a ∈ labelSet l, ∃ b ∈ labelSet r, a < b) := by
  rw [isAndreINode_def, isAndreNodeWith_node_iff]

theorem isAndreINode_of_left_ne_nil_right_ne_nil (v : ℕ) {l r : BinaryTree ℕ}
    (hl : l ≠ .nil) (hr : r ≠ .nil) :
    IsAndreINode (.node v l r) ↔ maxLabel l < maxLabel r := by
  rw [isAndreINode_node_iff]
  simp only [hl, hr, ne_eq, not_false_eq_true, false_and, true_and, false_or]
  exact ⟨fun h ↦ let ⟨b, hbr, hlt⟩ := h (maxLabel l) (maxLabel_mem hl)
      lt_of_lt_of_le hlt (le_maxLabel hbr),
    fun hlt a ha ↦ ⟨maxLabel r, maxLabel_mem hr, lt_of_le_of_lt (le_maxLabel ha) hlt⟩⟩

theorem isAndreINode_iff_maxLabel_mem_right {v : ℕ} {l r : BinaryTree ℕ}
    (hd : isDistinctLabels (.node v l r)) (hh : isHeapOrdered (.node v l r))
    (hnonleaf : l ≠ .nil ∨ r ≠ .nil) :
    IsAndreINode (.node v l r) ↔ maxLabel (.node v l r) ∈ labelSet r := by
  by_cases hr : r = .nil
  · subst hr; have hl : l ≠ .nil := hnonleaf.resolve_right (fun h ↦ h rfl); simp [hl]
  · have hlt_v : v < maxLabel r := isHeapOrdered_lt_right hh (maxLabel_mem hr)
    by_cases hl : l = .nil
    · subst hl; simp [hr, hlt_v.le, maxLabel_mem hr]
    · rw [isAndreINode_of_left_ne_nil_right_ne_nil v hl hr]
      refine ⟨fun hlr ↦ ?_, fun hmem ↦ ?_⟩
      · have hm : maxLabel (.node v l r) = maxLabel r := by simp [maxLabel_node, hlr.le, hlt_v.le]
        rw [hm]; exact maxLabel_mem hr
      · rcases lt_or_ge (maxLabel l) (maxLabel r) with hlt | hle
        · exact hlt
        · have hm : maxLabel (.node v l r) = maxLabel l := by
            rw [maxLabel_node, max_eq_left hle,
              max_eq_right (isHeapOrdered_lt_left hh (maxLabel_mem hl)).le]
          rw [hm] at hmem
          exact absurd hmem (Finset.disjoint_left.mp (isDistinctLabels_disjoint hd)
            (maxLabel_mem hl))

/-- Structural André I condition: every node of `T` satisfies `IsAndreINode`. -/
def IsAndreISubtree (T : BinaryTree ℕ) : Prop := IsAndreSubtreeWith (· < ·) T

theorem isAndreISubtree_def (T : BinaryTree ℕ) :
    IsAndreISubtree T ↔ IsAndreSubtreeWith (· < ·) T := by rw [IsAndreISubtree]
/-- Computable decidability of `IsAndreISubtree`. -/
instance instDecidablePredIsAndreISubtree : DecidablePred IsAndreISubtree := fun T ↦
  decidable_of_iff (IsAndreSubtreeWith (· < ·) T) (isAndreISubtree_def T).symm
@[simp] theorem isAndreISubtree_nil : IsAndreISubtree .nil := by simp [isAndreISubtree_def]
@[simp, grind =] theorem isAndreISubtree_node_iff (v : ℕ) (l r : BinaryTree ℕ) :
    IsAndreISubtree (.node v l r) ↔
      IsAndreINode (.node v l r) ∧ IsAndreISubtree l ∧ IsAndreISubtree r := by
  simp [isAndreISubtree_def, isAndreINode_def]
theorem isAndreISubtree_theta_iff {w : List ℕ} (hnd : w.Nodup) :
    IsAndreISubtree (theta w) ↔ IsAndreIPerm w := by
  rw [isAndreISubtree_def, isAndreIPerm_def]; exact isAndreSubtreeWith_theta_iff (· < ·) hnd

/-- André I tree on `S : Finset ℕ` (`\mathcal{AB}^{\mathrm{I}}_S`). -/
def IsAndreITree (S : Finset ℕ) (T : BinaryTree ℕ) : Prop :=
  IsIncBinTree S T ∧ IsAndreISubtree T

theorem isAndreITree_def (S : Finset ℕ) (T : BinaryTree ℕ) :
    IsAndreITree S T ↔ IsIncBinTree S T ∧ IsAndreISubtree T := by rw [IsAndreITree]
/-- Computable decidability of `IsAndreITree S`. -/
instance instDecidablePredIsAndreITree (S : Finset ℕ) : DecidablePred (IsAndreITree S) := fun T ↦
  decidable_of_iff (IsIncBinTree S T ∧ IsAndreISubtree T) (isAndreITree_def S T).symm
@[simp, grind =] theorem isAndreITree_nil_iff {S : Finset ℕ} :
    IsAndreITree S .nil ↔ S = ∅ := by simp [isAndreITree_def]
theorem isAndreITree_node_iff {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ} :
    IsAndreITree S (.node v l r) ↔
      IsIncBinTree S (.node v l r) ∧ IsAndreINode (.node v l r) ∧
        IsAndreISubtree l ∧ IsAndreISubtree r := by simp [isAndreITree_def]
theorem IsAndreITree.incBinTree {S : Finset ℕ} {T : BinaryTree ℕ}
    (h : IsAndreITree S T) : IsIncBinTree S T := h.1
theorem IsAndreITree.subtree {S : Finset ℕ} {T : BinaryTree ℕ}
    (h : IsAndreITree S T) : IsAndreISubtree T := h.2
theorem IsAndreITree.root_node {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsAndreITree S (.node v l r)) : IsAndreINode (.node v l r) := h.2.1
theorem IsAndreITree.left {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsAndreITree S (.node v l r)) : IsAndreITree (labelSet l) l :=
  ⟨h.incBinTree.left, h.2.2.1⟩
theorem IsAndreITree.right {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsAndreITree S (.node v l r)) : IsAndreITree (labelSet r) r :=
  ⟨h.incBinTree.right, h.2.2.2⟩
@[simp, grind =] theorem isAndreITree_theta_iff {S : Finset ℕ} {w : List ℕ} :
    IsAndreITree S (theta w) ↔ w ∈ andreIPerms S := by
  rw [isAndreITree_def, isIncBinTree_theta_iff, mem_andreIPerms_iff]
  exact ⟨fun ⟨hp, hs⟩ ↦ ⟨hp, (isAndreISubtree_theta_iff hp.1).mp hs⟩,
    fun ⟨hp, ha⟩ ↦ ⟨hp, (isAndreISubtree_theta_iff hp.1).mpr ha⟩⟩

/-- The finset of André I trees on `S : Finset ℕ`. -/
def andreITrees (S : Finset ℕ) : Finset (BinaryTree ℕ) :=
  (incBinTrees S).filter IsAndreISubtree

theorem andreITrees_def (S : Finset ℕ) :
    andreITrees S = (incBinTrees S).filter IsAndreISubtree := by rw [andreITrees]
@[simp, grind =] theorem mem_andreITrees_iff {S : Finset ℕ} {T : BinaryTree ℕ} :
    T ∈ andreITrees S ↔ IsAndreITree S T := by simp [andreITrees_def, isAndreITree_def]

/-- Root-level André II condition: either a leaf or the smallest child is the right child. -/
def IsAndreIINode (T : BinaryTree ℕ) : Prop := IsAndreNodeWith (fun a b ↦ b < a) T

theorem isAndreIINode_def (T : BinaryTree ℕ) :
    IsAndreIINode T ↔ IsAndreNodeWith (fun a b ↦ b < a) T := by rw [IsAndreIINode]
/-- Computable decidability of `IsAndreIINode`. -/
instance instDecidablePredIsAndreIINode : DecidablePred IsAndreIINode := fun T ↦
  decidable_of_iff (IsAndreNodeWith (fun a b ↦ b < a) T) (isAndreIINode_def T).symm
@[simp] theorem isAndreIINode_nil : IsAndreIINode .nil := by simp [isAndreIINode_def]
@[simp, grind =] theorem isAndreIINode_node_iff (v : ℕ) (l r : BinaryTree ℕ) :
    IsAndreIINode (.node v l r) ↔
      (l = .nil ∧ r = .nil) ∨ (r ≠ .nil ∧ ∀ a ∈ labelSet l, ∃ b ∈ labelSet r, b < a) := by
  rw [isAndreIINode_def, isAndreNodeWith_node_iff]

theorem isAndreIINode_iff_right_lt_left {v a b : ℕ} {l₁ r₁ l₂ r₂ : BinaryTree ℕ}
    (hh : isHeapOrdered (.node v (.node a l₁ r₁) (.node b l₂ r₂))) :
    IsAndreIINode (.node v (.node a l₁ r₁) (.node b l₂ r₂)) ↔ b < a := by
  rw [isAndreIINode_node_iff]
  simp only [ne_eq, reduceCtorEq, false_and, not_false_eq_true, true_and, false_or]
  exact ⟨fun h ↦ let ⟨_, hy, hya⟩ := h a (mem_labelSet_root a l₁ r₁)
      lt_of_le_of_lt (isHeapOrdered_root_le_mem (isHeapOrdered_right hh) hy) hya,
    fun hba _ hx ↦ ⟨b, mem_labelSet_root b l₂ r₂,
      lt_of_lt_of_le hba (isHeapOrdered_root_le_mem (isHeapOrdered_left hh) hx)⟩⟩

/-- Structural André II condition: every node of `T` satisfies `IsAndreIINode`. -/
def IsAndreIISubtree (T : BinaryTree ℕ) : Prop := IsAndreSubtreeWith (fun a b ↦ b < a) T

theorem isAndreIISubtree_def (T : BinaryTree ℕ) :
    IsAndreIISubtree T ↔ IsAndreSubtreeWith (fun a b ↦ b < a) T := by rw [IsAndreIISubtree]
/-- Computable decidability of `IsAndreIISubtree`. -/
instance instDecidablePredIsAndreIISubtree : DecidablePred IsAndreIISubtree := fun T ↦
  decidable_of_iff (IsAndreSubtreeWith (fun a b ↦ b < a) T) (isAndreIISubtree_def T).symm
@[simp] theorem isAndreIISubtree_nil : IsAndreIISubtree .nil := by simp [isAndreIISubtree_def]
@[simp, grind =] theorem isAndreIISubtree_node_iff (v : ℕ) (l r : BinaryTree ℕ) :
    IsAndreIISubtree (.node v l r) ↔
      IsAndreIINode (.node v l r) ∧ IsAndreIISubtree l ∧ IsAndreIISubtree r := by
  simp [isAndreIISubtree_def, isAndreIINode_def]
theorem isAndreIISubtree_theta_iff {w : List ℕ} (hnd : w.Nodup) :
    IsAndreIISubtree (theta w) ↔ IsAndreIIPerm w := by
  rw [isAndreIISubtree_def, isAndreIIPerm_def]
  exact isAndreSubtreeWith_theta_iff (fun a b ↦ b < a) hnd

/-- André II tree on `S : Finset ℕ` (`\mathcal{AB}^{\mathrm{II}}_S`). -/
def IsAndreIITree (S : Finset ℕ) (T : BinaryTree ℕ) : Prop :=
  IsIncBinTree S T ∧ IsAndreIISubtree T

theorem isAndreIITree_def (S : Finset ℕ) (T : BinaryTree ℕ) :
    IsAndreIITree S T ↔ IsIncBinTree S T ∧ IsAndreIISubtree T := by rw [IsAndreIITree]
/-- Computable decidability of `IsAndreIITree S`. -/
instance instDecidablePredIsAndreIITree (S : Finset ℕ) :
    DecidablePred (IsAndreIITree S) := fun T ↦
  decidable_of_iff (IsIncBinTree S T ∧ IsAndreIISubtree T) (isAndreIITree_def S T).symm
@[simp, grind =] theorem isAndreIITree_nil_iff {S : Finset ℕ} :
    IsAndreIITree S .nil ↔ S = ∅ := by simp [isAndreIITree_def]
theorem isAndreIITree_node_iff {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ} :
    IsAndreIITree S (.node v l r) ↔
      IsIncBinTree S (.node v l r) ∧ IsAndreIINode (.node v l r) ∧
        IsAndreIISubtree l ∧ IsAndreIISubtree r := by simp [isAndreIITree_def]
theorem IsAndreIITree.incBinTree {S : Finset ℕ} {T : BinaryTree ℕ}
    (h : IsAndreIITree S T) : IsIncBinTree S T := h.1
theorem IsAndreIITree.subtree {S : Finset ℕ} {T : BinaryTree ℕ}
    (h : IsAndreIITree S T) : IsAndreIISubtree T := h.2
theorem IsAndreIITree.root_node {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsAndreIITree S (.node v l r)) : IsAndreIINode (.node v l r) := h.2.1
theorem IsAndreIITree.left {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsAndreIITree S (.node v l r)) : IsAndreIITree (labelSet l) l :=
  ⟨h.incBinTree.left, h.2.2.1⟩
theorem IsAndreIITree.right {S : Finset ℕ} {v : ℕ} {l r : BinaryTree ℕ}
    (h : IsAndreIITree S (.node v l r)) : IsAndreIITree (labelSet r) r :=
  ⟨h.incBinTree.right, h.2.2.2⟩
@[simp, grind =] theorem isAndreIITree_theta_iff {S : Finset ℕ} {w : List ℕ} :
    IsAndreIITree S (theta w) ↔ w ∈ andreIIPerms S := by
  rw [isAndreIITree_def, isIncBinTree_theta_iff, mem_andreIIPerms_iff]
  exact ⟨fun ⟨hp, hs⟩ ↦ ⟨hp, (isAndreIISubtree_theta_iff hp.1).mp hs⟩,
    fun ⟨hp, ha⟩ ↦ ⟨hp, (isAndreIISubtree_theta_iff hp.1).mpr ha⟩⟩

/-- The finset of André II trees on `S : Finset ℕ`. -/
def andreIITrees (S : Finset ℕ) : Finset (BinaryTree ℕ) :=
  (incBinTrees S).filter IsAndreIISubtree

theorem andreIITrees_def (S : Finset ℕ) :
    andreIITrees S = (incBinTrees S).filter IsAndreIISubtree := by rw [andreIITrees]
@[simp, grind =] theorem mem_andreIITrees_iff {S : Finset ℕ} {T : BinaryTree ℕ} :
    T ∈ andreIITrees S ↔ IsAndreIITree S T := by simp [andreIITrees_def, isAndreIITree_def]

/-- Structural Simsun condition: every left subtree off the right arm satisfies
`IsAndreIISubtree`. -/
def IsSimsunSubtree : BinaryTree ℕ → Prop
  | .nil => True
  | .node _ l r => IsAndreIISubtree l ∧ IsSimsunSubtree r

@[simp] theorem isSimsunSubtree_nil : IsSimsunSubtree .nil := by rw [IsSimsunSubtree]; trivial
@[simp, grind =] theorem isSimsunSubtree_node_iff (v : ℕ) (l r : BinaryTree ℕ) :
    IsSimsunSubtree (.node v l r) ↔ IsAndreIISubtree l ∧ IsSimsunSubtree r := by
  rw [IsSimsunSubtree]
/-- Computable decidability of `IsSimsunSubtree`. -/
instance instDecidablePredIsSimsunSubtree : DecidablePred IsSimsunSubtree
  | .nil => isTrue isSimsunSubtree_nil
  | .node v l r =>
    let _ := instDecidablePredIsSimsunSubtree r
    decidable_of_iff (IsAndreIISubtree l ∧ IsSimsunSubtree r)
      (isSimsunSubtree_node_iff v l r).symm

theorem isAndreIISubtree_imp_isSimsunSubtree {T : BinaryTree ℕ} (h : IsAndreIISubtree T) :
    IsSimsunSubtree T := by
  induction T with | nil => simp | node v l r _ ihr =>
    rw [isAndreIISubtree_node_iff] at h; exact ⟨h.2.1, ihr h.2.2⟩

/-- Simsun tree on `{1, ..., n}` (`\mathsf{ST}_n`). -/
def IsSimsunTree (n : ℕ) (T : BinaryTree ℕ) : Prop :=
  IsIncBinTree (posRange n) T ∧ IsSimsunSubtree T

theorem isSimsunTree_def (n : ℕ) (T : BinaryTree ℕ) :
    IsSimsunTree n T ↔ IsIncBinTree (posRange n) T ∧ IsSimsunSubtree T := by rw [IsSimsunTree]
/-- Computable decidability of `IsSimsunTree n`. -/
instance instDecidablePredIsSimsunTree (n : ℕ) : DecidablePred (IsSimsunTree n) := fun T ↦
  decidable_of_iff (IsIncBinTree (posRange n) T ∧ IsSimsunSubtree T) (isSimsunTree_def n T).symm
@[simp, grind =] theorem isSimsunTree_zero_iff {T : BinaryTree ℕ} :
    IsSimsunTree 0 T ↔ T = .nil := by
  have h0 : posRange 0 = ∅ := by ext x; simp; omega
  rw [isSimsunTree_def, h0]
  cases T with | nil => simp | node v l r =>
    simp only [reduceCtorEq, iff_false]; rintro ⟨hinc, _⟩; have hv := hinc.root_mem; simp at hv
theorem isSimsunTree_node_iff {n v : ℕ} {l r : BinaryTree ℕ} :
    IsSimsunTree n (.node v l r) ↔
      IsIncBinTree (posRange n) (.node v l r) ∧ IsAndreIISubtree l ∧ IsSimsunSubtree r := by
  simp [isSimsunTree_def]
theorem IsSimsunTree.incBinTree {n : ℕ} {T : BinaryTree ℕ}
    (h : IsSimsunTree n T) : IsIncBinTree (posRange n) T := h.1
theorem IsSimsunTree.subtree {n : ℕ} {T : BinaryTree ℕ}
    (h : IsSimsunTree n T) : IsSimsunSubtree T := h.2
theorem IsSimsunTree.left {n v : ℕ} {l r : BinaryTree ℕ}
    (h : IsSimsunTree n (.node v l r)) : IsAndreIITree (labelSet l) l :=
  ⟨h.incBinTree.left, h.2.1⟩
theorem IsSimsunTree.right_subtree {n v : ℕ} {l r : BinaryTree ℕ}
    (h : IsSimsunTree n (.node v l r)) : IsSimsunSubtree r := h.2.2

/-- The finset of Simsun trees on `{1, ..., n}`. -/
def simsunTrees (n : ℕ) : Finset (BinaryTree ℕ) :=
  (incBinTrees (posRange n)).filter IsSimsunSubtree

theorem simsunTrees_def (n : ℕ) :
    simsunTrees n = (incBinTrees (posRange n)).filter IsSimsunSubtree := by rw [simsunTrees]
@[simp, grind =] theorem mem_simsunTrees_iff {n : ℕ} {T : BinaryTree ℕ} :
    T ∈ simsunTrees n ↔ IsSimsunTree n T := by simp [simsunTrees_def, isSimsunTree_def]

end TreeClasses

end Papers.arxiv_2608_11771
