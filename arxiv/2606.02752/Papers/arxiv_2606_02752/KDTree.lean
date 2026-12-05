module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo V. L. Barboza, Robert Sabourin,
   Rafael M. O. Cruz, "Online K-d tree for approximate neighborhood search in data streams",
   arXiv:2606.02752, https://arxiv.org/abs/2606.02752. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# K-d Tree Structure, Node Invariants, and Median-Splitting Construction

Formalizes the K-d tree data structure, spatial node invariants, cyclic split dimensions, and
recursive median-splitting construction from Section 3 of Barboza, Sabourin, and Cruz, *Online
K-d tree for approximate neighborhood search in data streams* (`arXiv:2606.02752`,
`main.tex:181-194`).

## Main definitions

* `Instance`: a labeled data-stream instance `I = [x, y]` with feature vector in
  `EuclideanSpace ℝ (Fin d)` and label in `α` (`main.tex:181`).
* `KDTree`: binary K-d tree with per-node split dimension `s : Fin d` and lazy-deletion `active`
  flag (`main.tex:181, 204`).
* `KDTree.IsValid`: the K-d tree node invariants `∀ I ∈ t_l, I[s] < I_t[s]` and
  `∀ I ∈ t_r, I[s] ≥ I_t[s]` (`main.tex:184-185`).
* `KDTree.HasCyclicSplits`: cyclic level-by-level split-dimension assignment (`main.tex:194`).
* `KDTree.build`: recursive median-splitting construction (`main.tex:194`).
* `DistinctCoords`: pairwise distinctness of all feature coordinates across a list of instances.

## Main results

* `KDTree.size_eq_activeSize_add_deletedSize`: partition of total nodes into active and flagged
  (deleted) nodes.
* `KDTree.toMultiset_build`, `KDTree.activeMultiset_build`, `KDTree.deletedSize_build`:
  `KDTree.build` preserves the exact multiset of instances with zero deleted nodes.
* `KDTree.isValid_build`, `KDTree.hasCyclicSplits_build`: `KDTree.build` unconditionally
  establishes both the K-d tree spatial invariants and cyclic split dimensions.
* `KDTree.height_build_le_log`: for instances with pairwise distinct coordinates, median splitting
  yields a balanced tree of height at most `Nat.log 2 xs.length + 1`.
-/

public section

namespace Papers.arxiv_2606_02752

/-- A labeled streaming instance `I = [x, y]` with feature vector `x ∈ ℝ^d` and class/payload
label `y : α` (`main.tex:181`). -/
@[ext]
structure Instance (d : ℕ) (α : Type*) where
  /-- Feature vector in `EuclideanSpace ℝ (Fin d)`. -/
  features : EuclideanSpace ℝ (Fin d)
  /-- Associated instance label or payload. -/
  label : α

/-- A K-d tree over `d`-dimensional labeled instances, supporting lazy deletion via an `active`
flag on each node (`main.tex:181, 204`). -/
inductive KDTree (d : ℕ) (α : Type*) where
  /-- Empty subtree (null node). -/
  | empty : KDTree d α
  /-- Internal or leaf node storing an instance, split dimension, active flag, and two children. -/
  | node (inst : Instance d α) (splitDim : Fin d) (active : Bool)
      (left : KDTree d α) (right : KDTree d α) : KDTree d α

namespace KDTree

variable {d : ℕ} {α : Type*}

/-! ### Structural counts, traversals, and multisets -/

/-- Total number of nodes (active and lazy-deleted) in a K-d tree. -/
def size : KDTree d α → ℕ
  | .empty => 0
  | .node _ _ _ l r => 1 + l.size + r.size

/-- Total node count of an empty tree is `0`. -/
@[simp]
theorem size_empty : (.empty : KDTree d α).size = 0 := by
  rfl

/-- Total node count of a node equals `1 + l.size + r.size`. -/
@[simp]
theorem size_node (inst : Instance d α) (s : Fin d) (act : Bool) (l r : KDTree d α) :
    (KDTree.node inst s act l r).size = 1 + l.size + r.size := by
  rfl

/-- Number of active (non-deleted) nodes in a K-d tree. -/
def activeSize : KDTree d α → ℕ
  | .empty => 0
  | .node _ _ act l r => (if act then 1 else 0) + l.activeSize + r.activeSize

/-- Active node count of an empty tree is `0`. -/
@[simp]
theorem activeSize_empty : (.empty : KDTree d α).activeSize = 0 := by
  rfl

/-- Active node count of a node. -/
@[simp]
theorem activeSize_node (inst : Instance d α) (s : Fin d) (act : Bool) (l r : KDTree d α) :
    (KDTree.node inst s act l r).activeSize =
      (if act then 1 else 0) + l.activeSize + r.activeSize := by
  rfl

/-- Number of nodes flagged as deleted (lazy-deleted) in a K-d tree. -/
def deletedSize : KDTree d α → ℕ
  | .empty => 0
  | .node _ _ act l r => (if act then 0 else 1) + l.deletedSize + r.deletedSize

/-- Deleted node count of an empty tree is `0`. -/
@[simp]
theorem deletedSize_empty : (.empty : KDTree d α).deletedSize = 0 := by
  rfl

/-- Deleted node count of a node. -/
@[simp]
theorem deletedSize_node (inst : Instance d α) (s : Fin d) (act : Bool) (l r : KDTree d α) :
    (KDTree.node inst s act l r).deletedSize =
      (if act then 0 else 1) + l.deletedSize + r.deletedSize := by
  rfl

/-- Total node count equals active node count plus deleted node count. -/
theorem size_eq_activeSize_add_deletedSize (t : KDTree d α) :
    t.size = t.activeSize + t.deletedSize := by
  induction t with
  | empty => rfl
  | node inst s act l r ihl ihr =>
    cases act <;> simp only [size_node, activeSize_node, deletedSize_node, Bool.false_eq_true,
      ↓reduceIte] <;> omega

/-- Active node count never exceeds total node count. -/
theorem activeSize_le_size (t : KDTree d α) : t.activeSize ≤ t.size := by
  rw [size_eq_activeSize_add_deletedSize]
  exact Nat.le_add_right _ _

/-- Deleted node count never exceeds total node count. -/
theorem deletedSize_le_size (t : KDTree d α) : t.deletedSize ≤ t.size := by
  rw [size_eq_activeSize_add_deletedSize]
  exact Nat.le_add_left _ _

/-- Height (maximum number of nodes along any root-to-leaf path) of a K-d tree. -/
def height : KDTree d α → ℕ
  | .empty => 0
  | .node _ _ _ l r => 1 + max l.height r.height

/-- Height of an empty tree is `0`. -/
@[simp]
theorem height_empty : (.empty : KDTree d α).height = 0 := by
  rfl

/-- Height of a node equals `1 + max l.height r.height`. -/
@[simp]
theorem height_node (inst : Instance d α) (s : Fin d) (act : Bool) (l r : KDTree d α) :
    (KDTree.node inst s act l r).height = 1 + max l.height r.height := by
  rfl

/-- Preorder list of all instances (both active and lazy-deleted) stored in a K-d tree. -/
def toList : KDTree d α → List (Instance d α)
  | .empty => []
  | .node inst _ _ l r => inst :: (l.toList ++ r.toList)

/-- Instance list of an empty tree is `[]`. -/
@[simp]
theorem toList_empty : (.empty : KDTree d α).toList = [] := by
  rfl

/-- Preorder instance list of a node. -/
@[simp]
theorem toList_node (inst : Instance d α) (s : Fin d) (act : Bool) (l r : KDTree d α) :
    (KDTree.node inst s act l r).toList = inst :: (l.toList ++ r.toList) := by
  rfl

/-- Preorder list of all active (non-deleted) instances stored in a K-d tree. -/
def activeList : KDTree d α → List (Instance d α)
  | .empty => []
  | .node inst _ act l r =>
      if act then inst :: (l.activeList ++ r.activeList) else l.activeList ++ r.activeList

/-- Active instance list of an empty tree is `[]`. -/
@[simp]
theorem activeList_empty : (.empty : KDTree d α).activeList = [] := by
  rfl

/-- Active instance list of a node. -/
@[simp]
theorem activeList_node (inst : Instance d α) (s : Fin d) (act : Bool) (l r : KDTree d α) :
    (KDTree.node inst s act l r).activeList =
      if act then inst :: (l.activeList ++ r.activeList) else l.activeList ++ r.activeList := by
  rfl

/-- The length of `toList` equals `size`. -/
@[simp]
theorem length_toList (t : KDTree d α) : t.toList.length = t.size := by
  induction t with
  | empty => rfl
  | node inst s act l r ihl ihr =>
    simp only [toList_node, List.length_cons, List.length_append, size_node, ihl, ihr]
    omega

/-- The length of `activeList` equals `activeSize`. -/
@[simp]
theorem length_activeList (t : KDTree d α) : t.activeList.length = t.activeSize := by
  induction t with
  | empty => rfl
  | node inst s act l r ihl ihr =>
    cases act <;> simp only [activeList_node, activeSize_node, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_append, ihl, ihr] <;> omega

/-- Every active instance is an element of `toList`. -/
theorem mem_toList_of_mem_activeList {t : KDTree d α} {x : Instance d α}
    (hx : x ∈ t.activeList) : x ∈ t.toList := by
  induction t with
  | empty => simp at hx
  | node inst s act l r ihl ihr =>
    cases act
    · simp only [activeList_node, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hx
      simp only [toList_node, List.mem_cons, List.mem_append]
      rcases hx with hl | hr
      · exact Or.inr (Or.inl (ihl hl))
      · exact Or.inr (Or.inr (ihr hr))
    · simp only [activeList_node, ↓reduceIte, List.mem_cons, List.mem_append] at hx
      simp only [toList_node, List.mem_cons, List.mem_append]
      rcases hx with rfl | hl | hr
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ihl hl))
      · exact Or.inr (Or.inr (ihr hr))

/-- Multiset of all instances stored in a K-d tree. -/
def toMultiset (t : KDTree d α) : Multiset (Instance d α) :=
  (t.toList : Multiset (Instance d α))

/-- Multiset of all active instances stored in a K-d tree. -/
def activeMultiset (t : KDTree d α) : Multiset (Instance d α) :=
  (t.activeList : Multiset (Instance d α))

/-- `toMultiset` of an empty tree is `0`. -/
@[simp]
theorem toMultiset_empty : (.empty : KDTree d α).toMultiset = 0 := by
  rfl

/-- `toMultiset` of a node. -/
@[simp]
theorem toMultiset_node (inst : Instance d α) (s : Fin d) (act : Bool) (l r : KDTree d α) :
    (KDTree.node inst s act l r).toMultiset = inst ::ₘ (l.toMultiset + r.toMultiset) := by
  simp [toMultiset]

/-- `activeMultiset` of an empty tree is `0`. -/
@[simp]
theorem activeMultiset_empty : (.empty : KDTree d α).activeMultiset = 0 := by
  rfl

/-- `activeMultiset` of a node. -/
@[simp]
theorem activeMultiset_node (inst : Instance d α) (s : Fin d) (act : Bool) (l r : KDTree d α) :
    (KDTree.node inst s act l r).activeMultiset =
      if act then inst ::ₘ (l.activeMultiset + r.activeMultiset)
      else l.activeMultiset + r.activeMultiset := by
  cases act <;> simp [activeMultiset]

/-- Cardinality of `toMultiset` equals `size`. -/
@[simp]
theorem card_toMultiset (t : KDTree d α) : t.toMultiset.card = t.size := by
  simp [toMultiset]

/-- Cardinality of `activeMultiset` equals `activeSize`. -/
@[simp]
theorem card_activeMultiset (t : KDTree d α) : t.activeMultiset.card = t.activeSize := by
  simp [activeMultiset]

/-- Membership in `toMultiset` coincides with membership in `toList`. -/
theorem mem_toMultiset_iff {t : KDTree d α} {x : Instance d α} :
    x ∈ t.toMultiset ↔ x ∈ t.toList :=
  Multiset.mem_coe

/-- Membership in `activeMultiset` coincides with membership in `activeList`. -/
theorem mem_activeMultiset_iff {t : KDTree d α} {x : Instance d α} :
    x ∈ t.activeMultiset ↔ x ∈ t.activeList :=
  Multiset.mem_coe

/-- `activeMultiset` is a sub-multiset of `toMultiset`. -/
theorem activeMultiset_le_toMultiset (t : KDTree d α) : t.activeMultiset ≤ t.toMultiset := by
  induction t with
  | empty => exact le_refl 0
  | node inst s act l r ihl ihr =>
    cases act
    · simp only [activeMultiset_node, toMultiset_node, Bool.false_eq_true, ↓reduceIte]
      exact le_trans (add_le_add ihl ihr) (Multiset.le_cons_self _ _)
    · simp only [activeMultiset_node, toMultiset_node, ↓reduceIte]
      exact Multiset.cons_le_cons inst (add_le_add ihl ihr)

/-- If a tree has no deleted nodes, `activeMultiset` equals `toMultiset`. -/
theorem activeMultiset_eq_toMultiset_of_deletedSize_zero {t : KDTree d α}
    (hdel : t.deletedSize = 0) : t.activeMultiset = t.toMultiset := by
  induction t with
  | empty => rfl
  | node inst s act l r ihl ihr =>
    cases act
    · simp only [deletedSize_node, Bool.false_eq_true, ↓reduceIte] at hdel
      omega
    · simp only [deletedSize_node, ↓reduceIte, zero_add] at hdel
      have hl : l.deletedSize = 0 := by omega
      have hr : r.deletedSize = 0 := by omega
      simp [ihl hl, ihr hr]

/-- The active multiset coincides with the coercion of `activeList`. -/
theorem activeMultiset_eq_coe_activeList (t : KDTree d α) :
    t.activeMultiset = (t.activeList : Multiset (Instance d α)) := by
  rfl

/-! ### K-d tree spatial invariants and cyclic split dimensions -/

/-- The K-d tree node invariants (`main.tex:181-186`): at every node with instance `I_t` and
split dimension `s`, every instance `I` in the left subtree satisfies `I[s] < I_t[s]`, and every
instance `I` in the right subtree satisfies `I[s] ≥ I_t[s]`. -/
def IsValid : KDTree d α → Prop
  | .empty => True
  | .node inst s _ l r =>
      (∀ x ∈ l.toList, x.features s < inst.features s) ∧
      (∀ x ∈ r.toList, inst.features s ≤ x.features s) ∧
      l.IsValid ∧ r.IsValid

/-- An empty K-d tree is valid. -/
@[simp]
theorem isValid_empty : (.empty : KDTree d α).IsValid := by
  trivial

/-- Structural characterization of `IsValid` at a node (`main.tex:184-185`). -/
theorem isValid_node_iff (inst : Instance d α) (s : Fin d) (act : Bool) (l r : KDTree d α) :
    (KDTree.node inst s act l r).IsValid ↔
      (∀ x ∈ l.toList, x.features s < inst.features s) ∧
      (∀ x ∈ r.toList, inst.features s ≤ x.features s) ∧
      l.IsValid ∧ r.IsValid := by
  rfl

/-- Cyclic split-dimension invariant (`main.tex:194`): starting at `depth`, each node's split
dimension equals `depth % d`, incrementing by `1` at each level. -/
def HasCyclicSplits [NeZero d] (depth : ℕ) : KDTree d α → Prop
  | .empty => True
  | .node _ s _ l r =>
      s.val = depth % d ∧
      l.HasCyclicSplits (depth + 1) ∧
      r.HasCyclicSplits (depth + 1)

/-- An empty K-d tree trivially has cyclic splits at any depth. -/
@[simp]
theorem hasCyclicSplits_empty [NeZero d] (depth : ℕ) :
    (.empty : KDTree d α).HasCyclicSplits depth := by
  trivial

/-- Structural characterization of `HasCyclicSplits` at a node (`main.tex:194`). -/
theorem hasCyclicSplits_node_iff [NeZero d] (depth : ℕ) (inst : Instance d α) (s : Fin d)
    (act : Bool) (l r : KDTree d α) :
    (KDTree.node inst s act l r).HasCyclicSplits depth ↔
      s.val = depth % d ∧
      l.HasCyclicSplits (depth + 1) ∧
      r.HasCyclicSplits (depth + 1) := by
  rfl

/-! ### Recursive median-splitting construction (`main.tex:194`) -/

/-- Pairwise distinctness of all feature coordinates across a list of instances. -/
def DistinctCoords (xs : List (Instance d α)) : Prop :=
  xs.Pairwise (fun a b ↦ ∀ i : Fin d, a.features i ≠ b.features i)

/-- Classical Boolean `≤` comparator on coordinate `s` for median sorting. -/
private noncomputable def coordLE (s : Fin d) (a b : Instance d α) : Bool :=
  @decide (a.features s ≤ b.features s) (Classical.propDecidable _)

/-- Classical Boolean `<` predicate on coordinate `s` for left/right partitioning. -/
private noncomputable def coordLT (s : Fin d) (bound : ℝ) (x : Instance d α) : Bool :=
  @decide (x.features s < bound) (Classical.propDecidable _)

private lemma coordLE_eq_true (s : Fin d) (a b : Instance d α) :
    coordLE s a b = true ↔ a.features s ≤ b.features s := by
  unfold coordLE
  exact decide_eq_true_iff

private lemma coordLT_eq_true (s : Fin d) (bound : ℝ) (x : Instance d α) :
    coordLT s bound x = true ↔ x.features s < bound := by
  unfold coordLT
  exact decide_eq_true_iff

private lemma not_coordLT_eq_true (s : Fin d) (bound : ℝ) (x : Instance d α) :
    (!coordLT s bound x) = true ↔ bound ≤ x.features s := by
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, coordLT_eq_true, not_lt]

private lemma perm_filter_append_filter_not {β : Type*} (p : β → Bool) (l : List β) :
    (l.filter p ++ l.filter (fun x ↦ !p x)).Perm l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a
    · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.perm_middle).trans (ih.cons a)
    · simp only [List.filter_cons, hpa, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a

private lemma take_append_cons_drop {β : Type*} (l : List β) (m : ℕ) (hm : m < l.length) :
    l.take m ++ l[m] :: l.drop (m + 1) = l := by
  have hdrop : l.drop m = l[m] :: l.drop (m + 1) := List.drop_eq_getElem_cons hm
  rw [← hdrop, List.take_append_drop]

private lemma perm_cons_take_append_drop {β : Type*} (l : List β) (m : ℕ) (hm : m < l.length) :
    (l[m] :: (l.take m ++ l.drop (m + 1))).Perm l := by
  have hmid : (l[m] :: (l.take m ++ l.drop (m + 1))).Perm
      (l.take m ++ l[m] :: l.drop (m + 1)) := List.perm_middle.symm
  rw [take_append_cons_drop l m hm] at hmid
  exact hmid

private lemma length_take_append_drop_lt {β : Type*} (l : List β) (m : ℕ) (hm : m < l.length) :
    (l.take m ++ l.drop (m + 1)).length < l.length := by
  have hlen : (l[m] :: (l.take m ++ l.drop (m + 1))).length = l.length :=
    (perm_cons_take_append_drop l m hm).length_eq
  simp only [List.length_cons] at hlen
  omega

/-- Standard recursive median-splitting K-d tree construction (`main.tex:194`), cycling the split
dimension `depth % d` at each level. Sorts by the current split coordinate, selects the median
instance as root, and partitions the remaining instances strictly into `< pivot[s]` (left) and
`≥ pivot[s]` (right) so the K-d invariants hold unconditionally even when coordinates tie. -/
noncomputable def build [NeZero d] (xs : List (Instance d α)) (depth : ℕ := 0) : KDTree d α :=
  if hne : xs.length = 0 then
    .empty
  else
    let s : Fin d := ⟨depth % d, Nat.mod_lt depth (NeZero.pos d)⟩
    let sorted := xs.mergeSort (coordLE s)
    let hlen : sorted.length = xs.length := List.length_mergeSort xs
    let m : ℕ := xs.length / 2
    let hm : m < sorted.length := by
      rw [hlen]
      exact Nat.div_lt_self (by omega) (by omega)
    let pivot := sorted[m]
    let rest := sorted.take m ++ sorted.drop (m + 1)
    let leftList := rest.filter (coordLT s (pivot.features s))
    let rightList := rest.filter (fun x ↦ !coordLT s (pivot.features s) x)
    .node pivot s true (build leftList (depth + 1)) (build rightList (depth + 1))
termination_by xs.length
decreasing_by
  all_goals
    exact lt_of_le_of_lt (List.length_filter_le _ _) (by
      rw [List.length_append, List.length_take, List.length_drop, List.length_mergeSort]
      omega)

/-- Building from an empty list produces `.empty`. -/
@[simp]
theorem build_nil [NeZero d] (depth : ℕ) :
    build ([] : List (Instance d α)) depth = .empty := by
  unfold build
  simp

/-- Factored step characterization of `build` on a nonempty input list: yields the cyclic split
dimension, median pivot, and partitioned left/right sublists together with their permutation,
strict length decrease, and split-coordinate bounds. -/
private lemma build_nonempty_spec [NeZero d] {xs : List (Instance d α)} (hne : xs.length ≠ 0)
    (depth : ℕ) :
    let s : Fin d := ⟨depth % d, Nat.mod_lt depth (NeZero.pos d)⟩
    ∃ (pivot : Instance d α) (leftList rightList : List (Instance d α)),
      build xs depth = .node pivot s true (build leftList (depth + 1))
        (build rightList (depth + 1)) ∧
      leftList.length < xs.length ∧
      rightList.length < xs.length ∧
      (pivot :: (leftList ++ rightList)).Perm xs ∧
      (∀ x ∈ leftList, x.features s < pivot.features s) ∧
      (∀ x ∈ rightList, pivot.features s ≤ x.features s) := by
  intro s
  set sorted := xs.mergeSort (coordLE s)
  have hlen : sorted.length = xs.length := List.length_mergeSort xs
  set m : ℕ := xs.length / 2
  have hm : m < sorted.length := by
    rw [hlen]
    exact Nat.div_lt_self (by omega) (by omega)
  set pivot := sorted[m]
  set rest := sorted.take m ++ sorted.drop (m + 1)
  set leftList := rest.filter (coordLT s (pivot.features s))
  set rightList := rest.filter (fun x ↦ !coordLT s (pivot.features s) x)
  have hrest_lt : rest.length < xs.length := by
    rw [← hlen]
    exact length_take_append_drop_lt sorted m hm
  have hpart : (leftList ++ rightList).Perm rest :=
    perm_filter_append_filter_not (coordLT s (pivot.features s)) rest
  have hcons : (pivot :: (leftList ++ rightList)).Perm sorted :=
    (hpart.cons pivot).trans (perm_cons_take_append_drop sorted m hm)
  refine ⟨pivot, leftList, rightList, ?_,
    lt_of_le_of_lt (List.length_filter_le _ _) hrest_lt,
    lt_of_le_of_lt (List.length_filter_le _ _) hrest_lt,
    hcons.trans (List.mergeSort_perm xs (coordLE s)), ?_, ?_⟩
  · conv_lhs => unfold build
    simp only [hne, ↓reduceDIte]
    rfl
  · intro x hx
    exact (coordLT_eq_true s (pivot.features s) x).mp (List.mem_filter.mp hx).2
  · intro x hx
    exact (not_coordLT_eq_true s (pivot.features s) x).mp (List.mem_filter.mp hx).2

/-- `KDTree.build` preserves the exact multiset of instances. -/
theorem toMultiset_build [NeZero d] (xs : List (Instance d α)) (depth : ℕ) :
    (build xs depth).toMultiset = (xs : Multiset (Instance d α)) := by
  induction hlen_eq : xs.length using Nat.strong_induction_on generalizing xs depth with
  | _ n ih =>
    by_cases hne : xs.length = 0
    · have hxs : xs = [] := List.eq_nil_of_length_eq_zero hne
      subst hxs
      simp
    · obtain ⟨pivot, leftList, rightList, heq, hltL, hltR, hperm, _, _⟩ :=
        build_nonempty_spec hne depth
      rw [heq, toMultiset_node, ih leftList.length (by omega) leftList (depth + 1) rfl,
          ih rightList.length (by omega) rightList (depth + 1) rfl]
      have hcoe : ((pivot :: (leftList ++ rightList) : List (Instance d α)) :
          Multiset (Instance d α)) = (xs : Multiset (Instance d α)) :=
        Multiset.coe_eq_coe.mpr hperm
      rw [← hcoe]
      rfl

/-- Every node constructed by `KDTree.build` is active (`deletedSize = 0`). -/
@[simp]
theorem deletedSize_build [NeZero d] (xs : List (Instance d α)) (depth : ℕ) :
    (build xs depth).deletedSize = 0 := by
  induction hlen_eq : xs.length using Nat.strong_induction_on generalizing xs depth with
  | _ n ih =>
    by_cases hne : xs.length = 0
    · have hxs : xs = [] := List.eq_nil_of_length_eq_zero hne
      subst hxs
      simp
    · obtain ⟨_, leftList, rightList, heq, hltL, hltR, _, _, _⟩ :=
        build_nonempty_spec hne depth
      rw [heq, deletedSize_node]
      simp only [↓reduceIte, zero_add]
      rw [ih leftList.length (by omega) leftList (depth + 1) rfl,
          ih rightList.length (by omega) rightList (depth + 1) rfl]

/-- `KDTree.build` preserves the exact multiset of active instances. -/
theorem activeMultiset_build [NeZero d] (xs : List (Instance d α)) (depth : ℕ) :
    (build xs depth).activeMultiset = (xs : Multiset (Instance d α)) := by
  rw [activeMultiset_eq_toMultiset_of_deletedSize_zero (deletedSize_build xs depth),
      toMultiset_build]

/-- Total node count of `KDTree.build xs` equals `xs.length`. -/
@[simp]
theorem size_build [NeZero d] (xs : List (Instance d α)) (depth : ℕ) :
    (build xs depth).size = xs.length := by
  rw [← card_toMultiset, toMultiset_build, Multiset.coe_card]

/-- Active node count of `KDTree.build xs` equals `xs.length`. -/
@[simp]
theorem activeSize_build [NeZero d] (xs : List (Instance d α)) (depth : ℕ) :
    (build xs depth).activeSize = xs.length := by
  rw [← card_activeMultiset, activeMultiset_build, Multiset.coe_card]

/-- `KDTree.build` unconditionally produces a valid K-d tree satisfying the node invariants
(`main.tex:184-185, 194`). -/
theorem isValid_build [NeZero d] (xs : List (Instance d α)) (depth : ℕ) :
    (build xs depth).IsValid := by
  induction hlen_eq : xs.length using Nat.strong_induction_on generalizing xs depth with
  | _ n ih =>
    by_cases hne : xs.length = 0
    · have hxs : xs = [] := List.eq_nil_of_length_eq_zero hne
      subst hxs
      simp
    · obtain ⟨pivot, leftList, rightList, heq, hltL, hltR, _, hleft_lt, hright_ge⟩ :=
        build_nonempty_spec hne depth
      rw [heq, isValid_node_iff]
      refine ⟨?_, ?_, ih leftList.length (by omega) leftList (depth + 1) rfl,
        ih rightList.length (by omega) rightList (depth + 1) rfl⟩
      · intro x hx
        have hmem : x ∈ leftList := by
          have hms : x ∈ (build leftList (depth + 1)).toMultiset := mem_toMultiset_iff.mpr hx
          rw [toMultiset_build] at hms
          exact Multiset.mem_coe.mp hms
        exact hleft_lt x hmem
      · intro x hx
        have hmem : x ∈ rightList := by
          have hms : x ∈ (build rightList (depth + 1)).toMultiset := mem_toMultiset_iff.mpr hx
          rw [toMultiset_build] at hms
          exact Multiset.mem_coe.mp hms
        exact hright_ge x hmem

/-- `KDTree.build` unconditionally satisfies the cyclic split-dimension invariant
(`main.tex:194`). -/
theorem hasCyclicSplits_build [NeZero d] (xs : List (Instance d α)) (depth : ℕ) :
    (build xs depth).HasCyclicSplits depth := by
  induction hlen_eq : xs.length using Nat.strong_induction_on generalizing xs depth with
  | _ n ih =>
    by_cases hne : xs.length = 0
    · have hxs : xs = [] := List.eq_nil_of_length_eq_zero hne
      subst hxs
      simp
    · obtain ⟨_, leftList, rightList, heq, hltL, hltR, _, _, _⟩ :=
        build_nonempty_spec hne depth
      rw [heq, hasCyclicSplits_node_iff]
      exact ⟨rfl, ih leftList.length (by omega) leftList (depth + 1) rfl,
        ih rightList.length (by omega) rightList (depth + 1) rfl⟩

/-- `DistinctCoords` is preserved under list permutations. -/
theorem distinctCoords_of_perm {xs ys : List (Instance d α)} (hperm : xs.Perm ys)
    (h : DistinctCoords ys) : DistinctCoords xs := by
  unfold DistinctCoords at h ⊢
  refine (hperm.pairwise_iff ?_).mpr h
  intro a b hab i
  exact (hab i).symm

/-- `DistinctCoords` is preserved under sublists (in particular, `List.filter`). -/
theorem distinctCoords_of_sublist {xs ys : List (Instance d α)} (hsub : xs.Sublist ys)
    (h : DistinctCoords ys) : DistinctCoords xs :=
  List.Pairwise.sublist hsub h

private lemma pairwise_strict_coord (s : Fin d) {l : List (Instance d α)}
    (hle : l.Pairwise (fun a b ↦ coordLE s a b = true)) (hdist : DistinctCoords l) :
    l.Pairwise (fun a b ↦ a.features s < b.features s) := by
  unfold DistinctCoords at hdist
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.pairwise_cons] at hle hdist ⊢
    refine ⟨fun b hb ↦ ?_, ih hle.2 hdist.2⟩
    have h1 : a.features s ≤ b.features s := (coordLE_eq_true s a b).mp (hle.1 b hb)
    have h2 : a.features s ≠ b.features s := hdist.1 b hb s
    exact lt_of_le_of_ne h1 h2

private lemma filter_take_drop_eq_of_strict {s : Fin d} {sorted : List (Instance d α)}
    (hstrict : sorted.Pairwise (fun a b ↦ a.features s < b.features s))
    {m : ℕ} (hm : m < sorted.length) :
    let pivot := sorted[m]
    let rest := sorted.take m ++ sorted.drop (m + 1)
    rest.filter (coordLT s (pivot.features s)) = sorted.take m ∧
    rest.filter (fun x ↦ !coordLT s (pivot.features s) x) = sorted.drop (m + 1) := by
  intro pivot rest
  have hsplit : sorted = sorted.take m ++ pivot :: sorted.drop (m + 1) :=
    (take_append_cons_drop sorted m hm).symm
  rw [hsplit] at hstrict
  have h1 := List.pairwise_append.mp hstrict
  have hleft_lt : ∀ x ∈ sorted.take m, x.features s < pivot.features s := by
    intro x hx
    exact h1.2.2 x hx pivot (List.mem_cons_self ..)
  have hright_gt : ∀ x ∈ sorted.drop (m + 1), pivot.features s < x.features s := by
    intro x hx
    exact (List.pairwise_cons.mp h1.2.1).1 x hx
  have hflt1 : (sorted.take m).filter (coordLT s (pivot.features s)) = sorted.take m := by
    rw [List.filter_eq_self]
    intro x hx
    exact (coordLT_eq_true s (pivot.features s) x).mpr (hleft_lt x hx)
  have hflt2 : (sorted.drop (m + 1)).filter (coordLT s (pivot.features s)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [coordLT_eq_true]
    exact not_lt_of_gt (hright_gt x hx)
  have hflt3 : (sorted.take m).filter (fun x ↦ !coordLT s (pivot.features s) x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [not_coordLT_eq_true]
    exact not_le_of_gt (hleft_lt x hx)
  have hflt4 : (sorted.drop (m + 1)).filter (fun x ↦ !coordLT s (pivot.features s) x) =
      sorted.drop (m + 1) := by
    rw [List.filter_eq_self]
    intro x hx
    exact (not_coordLT_eq_true s (pivot.features s) x).mpr (le_of_lt (hright_gt x hx))
  constructor
  · simp [rest, List.filter_append, hflt1, hflt2]
  · simp [rest, List.filter_append, hflt3, hflt4]

/-- Logarithmic height bound for median-splitting construction (`main.tex:194`): when the input
instances have pairwise distinct coordinates, `KDTree.build` produces a balanced K-d tree of
height at most `Nat.log 2 xs.length + 1` (and `0` when `xs` is empty). -/
theorem height_build_le_log [NeZero d] {xs : List (Instance d α)} (hdist : DistinctCoords xs)
    (depth : ℕ) :
    (build xs depth).height ≤ if xs.length = 0 then 0 else Nat.log 2 xs.length + 1 := by
  induction hlen_eq : xs.length using Nat.strong_induction_on generalizing xs depth with
  | _ n ih =>
    by_cases hne : xs.length = 0
    · rw [build]
      simp [hne]
    · rw [build]
      simp only [hne, ↓reduceDIte, height_node]
      set s : Fin d := ⟨depth % d, Nat.mod_lt depth (NeZero.pos d)⟩
      set sorted := xs.mergeSort (coordLE s)
      have hlen : sorted.length = xs.length := List.length_mergeSort xs
      set m : ℕ := xs.length / 2
      have hm : m < sorted.length := by
        rw [hlen]
        exact Nat.div_lt_self (by omega) (by omega)
      set pivot := sorted[m]
      set rest := sorted.take m ++ sorted.drop (m + 1)
      set leftList := rest.filter (coordLT s (pivot.features s))
      set rightList := rest.filter (fun x ↦ !coordLT s (pivot.features s) x)
      have hsorted_dist : DistinctCoords sorted :=
        distinctCoords_of_perm (List.mergeSort_perm xs (coordLE s)) hdist
      have hsorted_le : sorted.Pairwise (fun a b ↦ coordLE s a b = true) := by
        refine List.pairwise_mergeSort (le := coordLE s) ?_ ?_ xs
        · intro a b c hab hbc
          rw [coordLE_eq_true] at hab hbc ⊢
          exact le_trans hab hbc
        · intro a b
          rw [Bool.or_eq_true]
          rcases le_total (a.features s) (b.features s) with h | h
          · exact Or.inl ((coordLE_eq_true s a b).mpr h)
          · exact Or.inr ((coordLE_eq_true s b a).mpr h)
      have hstrict := pairwise_strict_coord s hsorted_le hsorted_dist
      have ⟨hleft_eq, hright_eq⟩ := filter_take_drop_eq_of_strict hstrict hm
      change leftList = sorted.take m at hleft_eq
      change rightList = sorted.drop (m + 1) at hright_eq
      have hrest_sub : rest.Sublist sorted := by
        have hsplit : sorted = sorted.take m ++ pivot :: sorted.drop (m + 1) :=
          (take_append_cons_drop sorted m hm).symm
        rw [hsplit]
        exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)
      have hrest_dist : DistinctCoords rest := distinctCoords_of_sublist hrest_sub hsorted_dist
      have hleft_dist : DistinctCoords leftList :=
        distinctCoords_of_sublist (List.filter_sublist) hrest_dist
      have hright_dist : DistinctCoords rightList :=
        distinctCoords_of_sublist (List.filter_sublist) hrest_dist
      have hleft_len : leftList.length = n / 2 := by
        rw [hleft_eq, List.length_take]
        omega
      have hright_len : rightList.length = n - (n / 2 + 1) := by
        rw [hright_eq, List.length_drop]
        omega
      have hleft_lt : leftList.length < n := by omega
      have hright_lt : rightList.length < n := by omega
      have ihl := ih leftList.length hleft_lt hleft_dist (depth + 1) rfl
      have ihr := ih rightList.length hright_lt hright_dist (depth + 1) rfl
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte]
      have hbound_sub : ∀ k : ℕ, k ≤ n / 2 →
          (if k = 0 then 0 else Nat.log 2 k + 1) ≤ Nat.log 2 n := by
        intro k hk
        split_ifs with hk0
        · exact Nat.zero_le _
        · have hn2 : 2 ≤ n := by omega
          have hlog_mono : Nat.log 2 k ≤ Nat.log 2 (n / 2) := Nat.log_mono_right hk
          have hlog_eq : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
            Nat.log_of_one_lt_of_le (by omega) hn2
          omega
      have hl' : (build leftList (depth + 1)).height ≤ Nat.log 2 n :=
        le_trans ihl (hbound_sub leftList.length (by omega))
      have hr' : (build rightList (depth + 1)).height ≤ Nat.log 2 n :=
        le_trans ihr (hbound_sub rightList.length (by omega))
      have hmax : max (build leftList (depth + 1)).height (build rightList (depth + 1)).height ≤
          Nat.log 2 n := max_le hl' hr'
      omega

end KDTree

end Papers.arxiv_2606_02752
