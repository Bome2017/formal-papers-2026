module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Walid Klibi, Benoit Montreuil,
"Modular and Mobile Capacity Planning for Hyperconnected Supply Chain Networks",
arXiv:2601.11107 (v1), https://arxiv.org/abs/2601.11107. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Multi-Stage Scenario Trees and Conditional Subtree Expectations

This module formalizes the finite multi-stage scenario-tree structure, ancestral history paths,
subtree decompositions, unconditional and conditional probability laws, and recursive subtree
expectation telescoping under standard Lean axioms for *Modular and Mobile Capacity Planning for
Hyperconnected Supply Chain Networks* (`arXiv:2601.11107v1`).

## Main declarations

- `Papers.arxiv_2601_11107.ScenarioTree`: finite `T`-stage scenario tree over node carrier `Node`
  with stage map `stage`, unique root `root`, parent map `parent`, unconditional node probabilities
  `prob`, and conditional parent-to-child transition probabilities `transProb`.
- `Papers.arxiv_2601_11107.ScenarioTree.children`, `stageNodes`, `sameStageNodes`, `leafNodes`,
  `subtreeNodes`: finite node subsets defined without requiring `DecidableEq Node`.
- `Papers.arxiv_2601_11107.ScenarioTree.ancestorIter`, `historyAt`, `IsDescendant`: iterated
  ancestors, the unique root-to-node history path, and the subtree partial order.
- `Papers.arxiv_2601_11107.ScenarioTree.disjoint_subtreeNodes_children` and
  `Papers.arxiv_2601_11107.ScenarioTree.sum_subtreeNodes`: disjointness of child subtrees and
  recursive summation decomposition over subtrees.
- `Papers.arxiv_2601_11107.ScenarioTree.prob_nonneg`, `sum_transProb_children_finset`,
  `sum_prob_children`, `sum_prob_stageNodes`, `sum_prob_leafNodes`, `transProb_eq_div_prob`:
  unconditional and conditional probability laws across stages and leaves.
- `Papers.arxiv_2601_11107.ScenarioTree.condSubtreeSum`, `condSubtreeSum_eq`,
  `prob_mul_condSubtreeSum`, `condSubtreeSum_root`: recursive conditional subtree expectation and
  its exact telescoping identity with unconditional probability-weighted node sums.

## Source correspondence

- **Section 3.2 & Section 4.1**: `ScenarioTree`,
  `ScenarioTree.children`, `ScenarioTree.stageNodes`, `ScenarioTree.sameStageNodes`,
  `ScenarioTree.leafNodes`, `ScenarioTree.historyAt`, `ScenarioTree.IsDescendant`,
  `ScenarioTree.subtreeNodes`, `ScenarioTree.sum_subtreeNodes`, `ScenarioTree.sum_prob_children`,
  `ScenarioTree.sum_prob_stageNodes`, `ScenarioTree.sum_prob_leafNodes`,
  `ScenarioTree.transProb_eq_div_prob`, `ScenarioTree.condSubtreeSum`, and
  `ScenarioTree.condSubtreeSum_root`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2601_11107

@[expose] public section

/-- A finite multi-stage scenario tree over a `T`-period planning horizon, where stages are indexed
by `Fin T` (`0` represents stage `1`), `root` is the unique root node at stage `0`, `parent` maps
each non-root node to its unique ancestor in the preceding stage (totalized by
`parent root = root`), `prob` assigns unconditional node probabilities, and `transProb` assigns
conditional parent-to-child transition probabilities. -/
@[ext]
structure ScenarioTree (T : ℕ) (Node : Type*) [NeZero T] [Fintype Node] where
  /-- Stage index `t_n ∈ Fin T` of node `n` (`0` corresponds to period `1`). -/
  stage : Node → Fin T
  /-- Unique root node of the scenario tree at stage `0`. -/
  root : Node
  /-- Unique parent node `a(n)` in the preceding stage for `n ≠ root`, with `parent root = root`. -/
  parent : Node → Node
  /-- Unconditional realization probability `p_n` of node `n`. -/
  prob : Node → ℝ
  /-- Conditional transition probability `p_{n, ν}` from node `n` to child node `ν`. -/
  transProb : Node → Node → ℝ
  /-- The root node lies at initial stage `0`. -/
  stage_root : stage root = 0
  /-- A node lies at stage `0` if and only if it is the root node. -/
  stage_eq_zero_iff : ∀ n : Node, stage n = 0 ↔ n = root
  /-- Totalization convention fixing `parent root = root`. -/
  parent_root : parent root = root
  /-- Every non-root node's parent lies in the immediately preceding stage. -/
  stage_parent : ∀ n : Node, n ≠ root → (stage (parent n)).val + 1 = (stage n).val
  /-- Every non-leaf node at a stage strictly before `T - 1` has at least one child. -/
  children_nonempty : ∀ n : Node, (stage n).val + 1 < T → ∃ ν : Node, ν ≠ root ∧ parent ν = n
  /-- The root node has unconditional probability `1`. -/
  prob_root : prob root = 1
  /-- Conditional transition probabilities are nonnegative. -/
  transProb_nonneg : ∀ n ν : Node, 0 ≤ transProb n ν
  /-- Conditional transition probability `transProb n ν` vanishes unless `ν` is a child of `n`. -/
  transProb_eq_zero_of_not_child : ∀ n ν : Node, ¬ (ν ≠ root ∧ parent ν = n) → transProb n ν = 0
  /-- Conditional transition probabilities from any non-leaf node sum to `1`. -/
  sum_transProb_children : ∀ n : Node, (stage n).val + 1 < T → (∑ ν : Node, transProb n ν) = 1
  /-- Every non-root node's unconditional probability factors as its parent's probability times the
  conditional transition probability from its parent. -/
  prob_eq_mul_transProb :
    ∀ ν : Node, ν ≠ root → prob ν = prob (parent ν) * transProb (parent ν) ν

attribute [simp, grind =] ScenarioTree.stage_root ScenarioTree.stage_eq_zero_iff
  ScenarioTree.parent_root ScenarioTree.prob_root

namespace ScenarioTree

section TreeStructure

variable {T : ℕ} {Node : Type*} [NeZero T] [Fintype Node]

/-- The finite set of child nodes of `n` in `tree`. -/
noncomputable def children (tree : ScenarioTree T Node) (n : Node) : Finset Node :=
  @Finset.filter Node (fun ν ↦ ν ≠ tree.root ∧ tree.parent ν = n)
    (Classical.decPred _) Finset.univ

theorem children_def (tree : ScenarioTree T Node) (n : Node) :
    tree.children n =
      @Finset.filter Node (fun ν ↦ ν ≠ tree.root ∧ tree.parent ν = n)
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_children_iff (tree : ScenarioTree T Node) (n ν : Node) :
    ν ∈ tree.children n ↔ ν ≠ tree.root ∧ tree.parent ν = n := by
  rw [children_def]
  exact @Finset.mem_filter Node _ (Classical.decPred _) Finset.univ ν |>.trans
    (and_iff_right (Finset.mem_univ ν))

/-- The finite set of all nodes of `tree` at stage `t`. -/
noncomputable def stageNodes (tree : ScenarioTree T Node) (t : Fin T) : Finset Node :=
  @Finset.filter Node (fun n ↦ tree.stage n = t) (Classical.decPred _) Finset.univ

theorem stageNodes_def (tree : ScenarioTree T Node) (t : Fin T) :
    tree.stageNodes t =
      @Finset.filter Node (fun n ↦ tree.stage n = t) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_stageNodes_iff (tree : ScenarioTree T Node) (t : Fin T) (n : Node) :
    n ∈ tree.stageNodes t ↔ tree.stage n = t := by
  rw [stageNodes_def]
  exact @Finset.mem_filter Node _ (Classical.decPred _) Finset.univ n |>.trans
    (and_iff_right (Finset.mem_univ n))

/-- The finite set of all nodes of `tree` lying in the same stage as `n`. -/
noncomputable def sameStageNodes (tree : ScenarioTree T Node) (n : Node) : Finset Node :=
  @Finset.filter Node (fun m ↦ tree.stage m = tree.stage n) (Classical.decPred _) Finset.univ

theorem sameStageNodes_def (tree : ScenarioTree T Node) (n : Node) :
    tree.sameStageNodes n =
      @Finset.filter Node (fun m ↦ tree.stage m = tree.stage n)
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_sameStageNodes_iff (tree : ScenarioTree T Node) (n m : Node) :
    m ∈ tree.sameStageNodes n ↔ tree.stage m = tree.stage n := by
  rw [sameStageNodes_def]
  exact @Finset.mem_filter Node _ (Classical.decPred _) Finset.univ m |>.trans
    (and_iff_right (Finset.mem_univ m))

/-- `sameStageNodes n` coincides with `stageNodes (tree.stage n)`. -/
theorem sameStageNodes_eq_stageNodes (tree : ScenarioTree T Node) (n : Node) :
    tree.sameStageNodes n = tree.stageNodes (tree.stage n) := by
  ext m
  simp

/-- The finite set of leaf nodes at the terminal stage (`(stage n).val + 1 = T`) of `tree`. -/
noncomputable def leafNodes (tree : ScenarioTree T Node) : Finset Node :=
  @Finset.filter Node (fun n ↦ (tree.stage n).val + 1 = T) (Classical.decPred _) Finset.univ

theorem leafNodes_def (tree : ScenarioTree T Node) :
    tree.leafNodes =
      @Finset.filter Node (fun n ↦ (tree.stage n).val + 1 = T)
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_leafNodes_iff (tree : ScenarioTree T Node) (n : Node) :
    n ∈ tree.leafNodes ↔ (tree.stage n).val + 1 = T := by
  rw [leafNodes_def]
  exact @Finset.mem_filter Node _ (Classical.decPred _) Finset.univ n |>.trans
    (and_iff_right (Finset.mem_univ n))

/-- The leaf nodes are precisely the nodes at the terminal stage `T - 1`. -/
theorem leafNodes_eq_stageNodes_last (tree : ScenarioTree T Node) :
    tree.leafNodes = tree.stageNodes ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩ := by
  have hT : 0 < T := NeZero.pos T
  ext n
  simp only [mem_leafNodes_iff, mem_stageNodes_iff, Fin.ext_iff]
  omega

/-- Stage `0` contains only the root node. -/
@[simp, grind =]
theorem stageNodes_zero_eq_singleton_root (tree : ScenarioTree T Node) :
    tree.stageNodes 0 = {tree.root} := by
  ext n
  simp

/-- Every child of `n` lies at the stage immediately following `n`. -/
theorem stage_of_mem_children (tree : ScenarioTree T Node) {n ν : Node}
    (hν : ν ∈ tree.children n) :
    (tree.stage ν).val = (tree.stage n).val + 1 := by
  rw [mem_children_iff] at hν
  have hst := tree.stage_parent ν hν.1
  rw [hν.2] at hst
  exact hst.symm

/-- If `n` has a child, then `n` lies strictly before the terminal stage. -/
theorem stage_lt_of_mem_children (tree : ScenarioTree T Node) {n ν : Node}
    (hν : ν ∈ tree.children n) :
    (tree.stage n).val + 1 < T := by
  rw [← tree.stage_of_mem_children hν]
  exact (tree.stage ν).isLt

/-- Every leaf node has an empty set of children. -/
theorem children_eq_empty_of_mem_leafNodes (tree : ScenarioTree T Node) {n : Node}
    (hn : n ∈ tree.leafNodes) :
    tree.children n = ∅ := by
  rw [mem_leafNodes_iff] at hn
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ν hν
  have hlt := tree.stage_lt_of_mem_children hν
  omega

/-- Any node at the terminal stage `(stage n).val + 1 = T` has no children. -/
theorem children_eq_empty_of_stage_succ_eq (tree : ScenarioTree T Node) {n : Node}
    (hn : (tree.stage n).val + 1 = T) :
    tree.children n = ∅ :=
  tree.children_eq_empty_of_mem_leafNodes ((tree.mem_leafNodes_iff n).2 hn)

/-- Every non-leaf node has a nonempty set of children. -/
theorem children_nonempty_of_lt (tree : ScenarioTree T Node) {n : Node}
    (hn : (tree.stage n).val + 1 < T) :
    (tree.children n).Nonempty := by
  obtain ⟨ν, hν⟩ := tree.children_nonempty n hn
  exact ⟨ν, (tree.mem_children_iff n ν).2 hν⟩

/-- A node is a leaf node if and only if its child set is empty. -/
theorem mem_leafNodes_iff_children_eq_empty (tree : ScenarioTree T Node) (n : Node) :
    n ∈ tree.leafNodes ↔ tree.children n = ∅ := by
  constructor
  · exact tree.children_eq_empty_of_mem_leafNodes
  · intro hempty
    rw [mem_leafNodes_iff]
    by_contra hne
    have hlt : (tree.stage n).val + 1 < T := by
      have := (tree.stage n).isLt
      omega
    obtain ⟨ν, hν⟩ := tree.children_nonempty_of_lt hlt
    rw [hempty] at hν
    exact Finset.notMem_empty ν hν

/-- Distinct nodes have disjoint child sets because every child has a unique parent. -/
theorem disjoint_children (tree : ScenarioTree T Node) {n₁ n₂ : Node} (hne : n₁ ≠ n₂) :
    Disjoint (tree.children n₁) (tree.children n₂) := by
  rw [Finset.disjoint_left]
  intro ν h₁ h₂
  rw [mem_children_iff] at h₁ h₂
  exact hne (h₁.2.symm.trans h₂.2)

/-- The `k`-fold iterated parent map `parent^[k]` ascending `k` stages from `n`. -/
def ancestorIter (tree : ScenarioTree T Node) (k : ℕ) (n : Node) : Node :=
  tree.parent^[k] n

theorem ancestorIter_def (tree : ScenarioTree T Node) (k : ℕ) (n : Node) :
    tree.ancestorIter k n = tree.parent^[k] n :=
  rfl

@[simp, grind =]
theorem ancestorIter_zero (tree : ScenarioTree T Node) (n : Node) :
    tree.ancestorIter 0 n = n :=
  rfl

theorem ancestorIter_succ (tree : ScenarioTree T Node) (k : ℕ) (n : Node) :
    tree.ancestorIter (k + 1) n = tree.ancestorIter k (tree.parent n) :=
  Function.iterate_succ_apply tree.parent k n

theorem ancestorIter_succ' (tree : ScenarioTree T Node) (k : ℕ) (n : Node) :
    tree.ancestorIter (k + 1) n = tree.parent (tree.ancestorIter k n) :=
  Function.iterate_succ_apply' tree.parent k n

theorem ancestorIter_add (tree : ScenarioTree T Node) (j k : ℕ) (n : Node) :
    tree.ancestorIter (j + k) n = tree.ancestorIter j (tree.ancestorIter k n) :=
  Function.iterate_add_apply tree.parent j k n

@[simp, grind =]
theorem ancestorIter_root (tree : ScenarioTree T Node) (k : ℕ) :
    tree.ancestorIter k tree.root = tree.root := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ancestorIter_succ', ih, tree.parent_root]

/-- Ascending `k ≤ (stage n).val` steps from `n` reaches a node at stage `(stage n).val - k`. -/
theorem stage_ancestorIter (tree : ScenarioTree T Node) {k : ℕ} {n : Node}
    (hk : k ≤ (tree.stage n).val) :
    (tree.stage (tree.ancestorIter k n)).val = (tree.stage n).val - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ (tree.stage n).val := Nat.le_of_succ_le hk
    have hprev := ih hk'
    have hne : tree.ancestorIter k n ≠ tree.root := by
      intro hroot
      rw [hroot, tree.stage_root, Fin.val_zero] at hprev
      omega
    have hpar := tree.stage_parent (tree.ancestorIter k n) hne
    rw [ancestorIter_succ']
    omega

/-- Ascending `(stage n).val` parent steps from any node `n` reaches the unique root. -/
@[simp, grind =]
theorem ancestorIter_stage_eq_root (tree : ScenarioTree T Node) (n : Node) :
    tree.ancestorIter (tree.stage n).val n = tree.root := by
  have hst := tree.stage_ancestorIter (le_refl (tree.stage n).val)
  rw [Nat.sub_self] at hst
  have hzero : tree.stage (tree.ancestorIter (tree.stage n).val n) = 0 := by
    ext
    simpa using hst
  exact (tree.stage_eq_zero_iff _).1 hzero

/-- The ancestor of `n` at stage `s ≤ stage n` along the unique history path `ω(n)` from `root`
to `n`. -/
def historyAt (tree : ScenarioTree T Node) (n : Node)
    (s : Fin ((tree.stage n).val + 1)) : Node :=
  tree.ancestorIter ((tree.stage n).val - s.val) n

theorem historyAt_def (tree : ScenarioTree T Node) (n : Node)
    (s : Fin ((tree.stage n).val + 1)) :
    tree.historyAt n s = tree.ancestorIter ((tree.stage n).val - s.val) n :=
  rfl

/-- `historyAt n s` lies at stage `s`. -/
@[simp, grind =]
theorem stage_historyAt (tree : ScenarioTree T Node) (n : Node)
    (s : Fin ((tree.stage n).val + 1)) :
    tree.stage (tree.historyAt n s) =
      ⟨s.val, lt_of_le_of_lt (Nat.le_of_lt_succ s.isLt) (tree.stage n).isLt⟩ := by
  ext
  dsimp only
  rw [historyAt_def, tree.stage_ancestorIter (Nat.sub_le _ _)]
  have hs : s.val ≤ (tree.stage n).val := Nat.le_of_lt_succ s.isLt
  omega

/-- The stage value of `historyAt n s` equals `s.val`. -/
theorem stage_val_historyAt (tree : ScenarioTree T Node) (n : Node)
    (s : Fin ((tree.stage n).val + 1)) :
    (tree.stage (tree.historyAt n s)).val = s.val := by
  simp

@[simp, grind =]
theorem historyAt_zero (tree : ScenarioTree T Node) (n : Node) :
    tree.historyAt n 0 = tree.root := by
  simp [historyAt_def]

@[simp, grind =]
theorem historyAt_last (tree : ScenarioTree T Node) (n : Node) :
    tree.historyAt n (Fin.last (tree.stage n).val) = n := by
  simp [historyAt_def]

/-- Consecutive entries along `historyAt n` are linked by `parent`. -/
theorem parent_historyAt_succ (tree : ScenarioTree T Node) (n : Node)
    (s : Fin (tree.stage n).val) :
    tree.parent (tree.historyAt n s.succ) = tree.historyAt n s.castSucc := by
  rw [historyAt_def, historyAt_def, Fin.val_succ, Fin.val_castSucc]
  have hsub : (tree.stage n).val - s.val = ((tree.stage n).val - (s.val + 1)) + 1 := by
    have := s.isLt
    omega
  rw [hsub, ancestorIter_succ']

/-- `historyAt n` is the unique path `ω : Fin ((stage n).val + 1) → Node` ending at `n` that obeys
`ω(s) = parent(ω(s + 1))` at every transition. -/
theorem existsUnique_history_path (tree : ScenarioTree T Node) (n : Node) :
    ∃! ω : Fin ((tree.stage n).val + 1) → Node,
      ω (Fin.last (tree.stage n).val) = n ∧
        ∀ s : Fin (tree.stage n).val, ω s.castSucc = tree.parent (ω s.succ) := by
  refine ⟨tree.historyAt n, ⟨tree.historyAt_last n, fun s ↦ (tree.parent_historyAt_succ n s).symm⟩,
    ?_⟩
  rintro ω ⟨hlast, hstep⟩
  suffices ∀ k (hk : k ≤ (tree.stage n).val),
      ω ⟨(tree.stage n).val - k, by omega⟩ = tree.ancestorIter k n by
    ext s
    have hs : s.val ≤ (tree.stage n).val := Nat.le_of_lt_succ s.isLt
    have heq : (⟨(tree.stage n).val - ((tree.stage n).val - s.val), by omega⟩ :
        Fin ((tree.stage n).val + 1)) = s := by
      ext
      dsimp only
      omega
    rw [historyAt_def, ← this ((tree.stage n).val - s.val) (Nat.sub_le _ _), heq]
  intro k hk
  induction k with
  | zero =>
    simpa [Fin.last] using hlast
  | succ k ih =>
    have hklt : (tree.stage n).val - (k + 1) < (tree.stage n).val := by omega
    let idx : Fin (tree.stage n).val := ⟨(tree.stage n).val - (k + 1), hklt⟩
    have hcast : idx.castSucc = ⟨(tree.stage n).val - (k + 1), by omega⟩ := rfl
    have hsucc : idx.succ = ⟨(tree.stage n).val - k, by omega⟩ := by
      ext
      simp [idx]
      omega
    rw [← hcast, hstep idx, hsucc, ih (Nat.le_of_succ_le hk), ancestorIter_succ']

/-- Node `m` is a descendant of `n` (equivalently `m` belongs to the subtree rooted at `n`) when
`stage n ≤ stage m` and ascending `(stage m).val - (stage n).val` parent steps from `m` yields
`n`. -/
def IsDescendant (tree : ScenarioTree T Node) (n m : Node) : Prop :=
  (tree.stage n).val ≤ (tree.stage m).val ∧
    tree.ancestorIter ((tree.stage m).val - (tree.stage n).val) m = n

theorem isDescendant_iff (tree : ScenarioTree T Node) (n m : Node) :
    tree.IsDescendant n m ↔
      (tree.stage n).val ≤ (tree.stage m).val ∧
        tree.ancestorIter ((tree.stage m).val - (tree.stage n).val) m = n :=
  Iff.rfl

@[simp, grind .]
theorem isDescendant_refl (tree : ScenarioTree T Node) (n : Node) :
    tree.IsDescendant n n :=
  ⟨le_rfl, by simp⟩

/-- Antisymmetry of the scenario-tree descendant relation. -/
theorem isDescendant_antisymm (tree : ScenarioTree T Node) {n m : Node}
    (hnm : tree.IsDescendant n m) (hmn : tree.IsDescendant m n) :
    n = m := by
  have hst : (tree.stage m).val - (tree.stage n).val = 0 := by
    have := hnm.1
    have := hmn.1
    omega
  have heq := hnm.2
  rw [hst, ancestorIter_zero] at heq
  exact heq.symm

/-- Transitivity of the scenario-tree descendant relation. -/
theorem isDescendant_trans (tree : ScenarioTree T Node) {n m p : Node}
    (hnm : tree.IsDescendant n m) (hmp : tree.IsDescendant m p) :
    tree.IsDescendant n p := by
  refine ⟨le_trans hnm.1 hmp.1, ?_⟩
  have hsplit :
      (tree.stage p).val - (tree.stage n).val =
        ((tree.stage m).val - (tree.stage n).val) +
          ((tree.stage p).val - (tree.stage m).val) := by
    have := hnm.1
    have := hmp.1
    omega
  rw [hsplit, ancestorIter_add, hmp.2, hnm.2]

/-- Every node in `tree` is a descendant of `tree.root`. -/
@[simp, grind .]
theorem isDescendant_root (tree : ScenarioTree T Node) (m : Node) :
    tree.IsDescendant tree.root m := by
  refine ⟨by simp, ?_⟩
  simp

/-- `historyAt n s` is an ancestor of `n` (`n` is a descendant of `historyAt n s`). -/
theorem isDescendant_historyAt (tree : ScenarioTree T Node) (n : Node)
    (s : Fin ((tree.stage n).val + 1)) :
    tree.IsDescendant (tree.historyAt n s) n := by
  refine ⟨by simp [Nat.le_of_lt_succ s.isLt], ?_⟩
  rw [stage_val_historyAt, ← historyAt_def]

/-- `historyAt n s` is the unique ancestor of `n` at stage `s`. -/
theorem existsUnique_ancestor_of_stage (tree : ScenarioTree T Node) (n : Node)
    (s : Fin ((tree.stage n).val + 1)) :
    ∃! m : Node, tree.IsDescendant m n ∧ (tree.stage m).val = s.val := by
  refine ⟨tree.historyAt n s, ⟨tree.isDescendant_historyAt n s, tree.stage_val_historyAt n s⟩, ?_⟩
  rintro m ⟨⟨_, hanc⟩, hst⟩
  rw [historyAt_def, ← hst, hanc]

/-- Every child of `n` is a descendant of `n`. -/
theorem isDescendant_of_mem_children (tree : ScenarioTree T Node) {n ν : Node}
    (hν : ν ∈ tree.children n) :
    tree.IsDescendant n ν := by
  have hst := tree.stage_of_mem_children hν
  rw [mem_children_iff] at hν
  refine ⟨by omega, ?_⟩
  have hdiff : (tree.stage ν).val - (tree.stage n).val = 1 := by omega
  rw [hdiff, ancestorIter_succ, ancestorIter_zero, hν.2]

/-- The finite set of nodes in the subtree rooted at `n`. -/
noncomputable def subtreeNodes (tree : ScenarioTree T Node) (n : Node) : Finset Node :=
  @Finset.filter Node (fun m ↦ tree.IsDescendant n m) (Classical.decPred _) Finset.univ

theorem subtreeNodes_def (tree : ScenarioTree T Node) (n : Node) :
    tree.subtreeNodes n =
      @Finset.filter Node (fun m ↦ tree.IsDescendant n m) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_subtreeNodes_iff (tree : ScenarioTree T Node) (n m : Node) :
    m ∈ tree.subtreeNodes n ↔ tree.IsDescendant n m := by
  rw [subtreeNodes_def]
  exact @Finset.mem_filter Node _ (Classical.decPred _) Finset.univ m |>.trans
    (and_iff_right (Finset.mem_univ m))

/-- The subtree rooted at `tree.root` is the entire node set. -/
@[simp, grind =]
theorem subtreeNodes_root (tree : ScenarioTree T Node) :
    tree.subtreeNodes tree.root = Finset.univ := by
  ext m
  simp

/-- A node never belongs to the subtree of any of its children. -/
theorem notMem_children_subtreeNodes_self (tree : ScenarioTree T Node) {n ν : Node}
    (hν : ν ∈ tree.children n) :
    n ∉ tree.subtreeNodes ν := by
  rw [mem_subtreeNodes_iff, isDescendant_iff]
  have hst := tree.stage_of_mem_children hν
  rintro ⟨hle, -⟩
  omega

/-- Subtrees rooted at distinct children of `n` are disjoint. -/
theorem disjoint_subtreeNodes_children (tree : ScenarioTree T Node) {n ν₁ ν₂ : Node}
    (h₁ : ν₁ ∈ tree.children n) (h₂ : ν₂ ∈ tree.children n) (hne : ν₁ ≠ ν₂) :
    Disjoint (tree.subtreeNodes ν₁) (tree.subtreeNodes ν₂) := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  rw [mem_subtreeNodes_iff, isDescendant_iff] at hm₁ hm₂
  have hst₁ := tree.stage_of_mem_children h₁
  have hst₂ := tree.stage_of_mem_children h₂
  have hdiff : (tree.stage m).val - (tree.stage ν₁).val =
      (tree.stage m).val - (tree.stage ν₂).val := by omega
  apply hne
  calc
    ν₁ = tree.ancestorIter ((tree.stage m).val - (tree.stage ν₁).val) m := hm₁.2.symm
    _ = tree.ancestorIter ((tree.stage m).val - (tree.stage ν₂).val) m := by rw [hdiff]
    _ = ν₂ := hm₂.2

/-- Every proper descendant `m` of `n` lies in the subtree of some child of `n`. -/
theorem exists_mem_children_subtreeNodes_of_ne (tree : ScenarioTree T Node) {n m : Node}
    (hm : m ∈ tree.subtreeNodes n) (hne : m ≠ n) :
    ∃ ν ∈ tree.children n, m ∈ tree.subtreeNodes ν := by
  rw [mem_subtreeNodes_iff, isDescendant_iff] at hm
  have hlt : (tree.stage n).val < (tree.stage m).val := by
    by_contra hnotlt
    have heq : (tree.stage m).val - (tree.stage n).val = 0 := by
      have := hm.1
      omega
    have hm0 := hm.2
    rw [heq, ancestorIter_zero] at hm0
    exact hne hm0
  let k : ℕ := (tree.stage m).val - ((tree.stage n).val + 1)
  let ν : Node := tree.ancestorIter k m
  have hk_le : k ≤ (tree.stage m).val := Nat.sub_le _ _
  have hν_stage : (tree.stage ν).val = (tree.stage n).val + 1 := by
    dsimp only [ν, k]
    rw [tree.stage_ancestorIter hk_le]
    omega
  have hν_ne_root : ν ≠ tree.root := by
    intro hr
    rw [hr, tree.stage_root, Fin.val_zero] at hν_stage
    omega
  have hν_parent : tree.parent ν = n := by
    have hstep : k + 1 = (tree.stage m).val - (tree.stage n).val := by
      dsimp only [k]
      omega
    calc
      tree.parent ν = tree.ancestorIter (k + 1) m := (tree.ancestorIter_succ' k m).symm
      _ = tree.ancestorIter ((tree.stage m).val - (tree.stage n).val) m := by rw [hstep]
      _ = n := hm.2
  refine ⟨ν, (tree.mem_children_iff n ν).2 ⟨hν_ne_root, hν_parent⟩, ?_⟩
  rw [mem_subtreeNodes_iff, isDescendant_iff]
  refine ⟨by omega, ?_⟩
  have hdiff : (tree.stage m).val - (tree.stage ν).val = k := by
    rw [hν_stage]
  rw [hdiff]

/-- Recursive subtree partition identity: any real-valued sum over `subtreeNodes n` decomposes into
`f n` plus the sum of subtree sums across all children `ν ∈ children n`. -/
theorem sum_subtreeNodes (tree : ScenarioTree T Node) (n : Node) (f : Node → ℝ) :
    ∑ m ∈ tree.subtreeNodes n, f m =
      f n + ∑ ν ∈ tree.children n, ∑ m ∈ tree.subtreeNodes ν, f m := by
  classical
  have hpart :
      tree.subtreeNodes n = insert n ((tree.children n).biUnion tree.subtreeNodes) := by
    ext m
    simp only [Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · intro hm
      by_cases hmn : m = n
      · exact Or.inl hmn
      · exact Or.inr (tree.exists_mem_children_subtreeNodes_of_ne hm hmn)
    · rintro (rfl | ⟨ν, hν, hmν⟩)
      · simp
      · rw [mem_subtreeNodes_iff] at hmν ⊢
        exact tree.isDescendant_trans (tree.isDescendant_of_mem_children hν) hmν
  have hnotmem : n ∉ (tree.children n).biUnion tree.subtreeNodes := by
    simp only [Finset.mem_biUnion, not_exists, not_and]
    intro ν hν
    exact tree.notMem_children_subtreeNodes_self hν
  have hdisj : (tree.children n : Set Node).PairwiseDisjoint tree.subtreeNodes := by
    intro ν₁ h₁ ν₂ h₂ hne
    exact tree.disjoint_subtreeNodes_children h₁ h₂ hne
  rw [hpart, Finset.sum_insert hnotmem, Finset.sum_biUnion hdisj]

/-- The subtree rooted at a leaf node consists solely of the leaf itself. -/
theorem subtreeNodes_eq_singleton_of_mem_leafNodes (tree : ScenarioTree T Node) {n : Node}
    (hn : n ∈ tree.leafNodes) :
    tree.subtreeNodes n = {n} := by
  rw [mem_leafNodes_iff] at hn
  ext m
  simp only [mem_subtreeNodes_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hle, hanc⟩
    have hm_lt := (tree.stage m).isLt
    have hdiff : (tree.stage m).val - (tree.stage n).val = 0 := by omega
    rw [hdiff, ancestorIter_zero] at hanc
    exact hanc
  · rintro rfl
    exact tree.isDescendant_refl m

end TreeStructure

section Probabilities

variable {T : ℕ} {Node : Type*} [NeZero T] [Fintype Node]

/-- Every node in a scenario tree has nonnegative unconditional probability. -/
theorem prob_nonneg (tree : ScenarioTree T Node) (n : Node) : 0 ≤ tree.prob n := by
  suffices ∀ s : ℕ, ∀ m : Node, (tree.stage m).val = s → 0 ≤ tree.prob m from
    this (tree.stage n).val n rfl
  intro s
  induction s with
  | zero =>
    intro m hm
    have hst : tree.stage m = 0 := by
      ext
      simpa using hm
    rw [(tree.stage_eq_zero_iff m).1 hst, tree.prob_root]
    norm_num
  | succ s ih =>
    intro m hm
    have hm_ne : m ≠ tree.root := by
      intro hr
      rw [hr, tree.stage_root, Fin.val_zero] at hm
      omega
    have hpar_st := tree.stage_parent m hm_ne
    rw [tree.prob_eq_mul_transProb m hm_ne]
    exact mul_nonneg (ih (tree.parent m) (by omega))
      (tree.transProb_nonneg (tree.parent m) m)

/-- Summing `transProb n` over `children n` agrees with summing over all nodes. -/
theorem sum_transProb_children_eq_sum_univ (tree : ScenarioTree T Node) (n : Node) :
    ∑ ν ∈ tree.children n, tree.transProb n ν = ∑ ν : Node, tree.transProb n ν := by
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro ν _ hnot
  rw [mem_children_iff] at hnot
  exact tree.transProb_eq_zero_of_not_child n ν hnot

/-- Conditional transition probabilities from any non-leaf node `n` over `children n` sum to `1`. -/
theorem sum_transProb_children_finset (tree : ScenarioTree T Node) {n : Node}
    (hn : (tree.stage n).val + 1 < T) :
    ∑ ν ∈ tree.children n, tree.transProb n ν = 1 := by
  rw [tree.sum_transProb_children_eq_sum_univ n, tree.sum_transProb_children n hn]

/-- Conditional transition probabilities over `children n` always sum to at most `1` (summing to
`1` at non-leaf nodes and `0` at leaf nodes). -/
theorem sum_transProb_children_le_one (tree : ScenarioTree T Node) (n : Node) :
    ∑ ν ∈ tree.children n, tree.transProb n ν ≤ 1 := by
  by_cases hn : (tree.stage n).val + 1 < T
  · exact (tree.sum_transProb_children_finset hn).le
  · have hleaf : (tree.stage n).val + 1 = T := by
      have := (tree.stage n).isLt
      omega
    rw [tree.children_eq_empty_of_stage_succ_eq hleaf, Finset.sum_empty]
    norm_num

/-- For every child `ν` of `n`, `prob ν = prob n * transProb n ν`. -/
theorem prob_of_mem_children (tree : ScenarioTree T Node) {n ν : Node}
    (hν : ν ∈ tree.children n) :
    tree.prob ν = tree.prob n * tree.transProb n ν := by
  rw [mem_children_iff] at hν
  have hmul := tree.prob_eq_mul_transProb ν hν.1
  rwa [hν.2] at hmul

/-- The unconditional probabilities of all children of a non-leaf node `n` sum to `prob n`. -/
theorem sum_prob_children (tree : ScenarioTree T Node) {n : Node}
    (hn : (tree.stage n).val + 1 < T) :
    ∑ ν ∈ tree.children n, tree.prob ν = tree.prob n := by
  calc
    ∑ ν ∈ tree.children n, tree.prob ν
        = ∑ ν ∈ tree.children n, tree.prob n * tree.transProb n ν := by
          refine Finset.sum_congr rfl fun ν hν ↦ ?_
          exact tree.prob_of_mem_children hν
    _ = tree.prob n * ∑ ν ∈ tree.children n, tree.transProb n ν := (Finset.mul_sum _ _ _).symm
    _ = tree.prob n * 1 := by rw [tree.sum_transProb_children_finset hn]
    _ = tree.prob n := mul_one _

/-- The unconditional probabilities of all nodes within any fixed stage `t` sum to `1`. -/
theorem sum_prob_stageNodes (tree : ScenarioTree T Node) (t : Fin T) :
    ∑ n ∈ tree.stageNodes t, tree.prob n = 1 := by
  suffices ∀ k : ℕ, (hk : k < T) → ∑ n ∈ tree.stageNodes ⟨k, hk⟩, tree.prob n = 1 from
    this t.val t.isLt
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : (⟨0, hk⟩ : Fin T) = 0 := by
      ext
      simp
    rw [h0, tree.stageNodes_zero_eq_singleton_root, Finset.sum_singleton, tree.prob_root]
  | succ k ih =>
    intro hk1
    classical
    have hk : k < T := Nat.lt_of_succ_lt hk1
    have hbiUnion :
        tree.stageNodes ⟨k + 1, hk1⟩ = (tree.stageNodes ⟨k, hk⟩).biUnion tree.children := by
      ext ν
      simp only [mem_stageNodes_iff, Finset.mem_biUnion, mem_children_iff]
      constructor
      · intro hν
        have hν_val : (tree.stage ν).val = k + 1 := by simp [hν]
        have hν_ne : ν ≠ tree.root := by
          intro hr
          rw [hr, tree.stage_root, Fin.val_zero] at hν_val
          omega
        have hpar := tree.stage_parent ν hν_ne
        refine ⟨tree.parent ν, ?_, hν_ne, rfl⟩
        ext
        dsimp only
        omega
      · rintro ⟨n, hn, hν_ne, rfl⟩
        have hpar := tree.stage_parent ν hν_ne
        ext
        simp [hn] at hpar ⊢
        omega
    have hdisj : (tree.stageNodes ⟨k, hk⟩ : Set Node).PairwiseDisjoint tree.children := by
      intro n₁ _ n₂ _ hne
      exact tree.disjoint_children hne
    rw [hbiUnion, Finset.sum_biUnion hdisj]
    have hcongr :
        ∑ n ∈ tree.stageNodes ⟨k, hk⟩, ∑ ν ∈ tree.children n, tree.prob ν =
          ∑ n ∈ tree.stageNodes ⟨k, hk⟩, tree.prob n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [mem_stageNodes_iff] at hn
      apply tree.sum_prob_children
      simpa [hn] using hk1
    rw [hcongr, ih hk]

/-- Every node's unconditional probability is bounded above by `1`. -/
theorem prob_le_one (tree : ScenarioTree T Node) (n : Node) : tree.prob n ≤ 1 := by
  have hmem : n ∈ tree.stageNodes (tree.stage n) := by simp
  calc
    tree.prob n ≤ ∑ m ∈ tree.stageNodes (tree.stage n), tree.prob m :=
      Finset.single_le_sum (fun m _ ↦ tree.prob_nonneg m) hmem
    _ = 1 := tree.sum_prob_stageNodes (tree.stage n)

/-- The unconditional probabilities of all leaf nodes sum to `1`. -/
theorem sum_prob_leafNodes (tree : ScenarioTree T Node) :
    ∑ n ∈ tree.leafNodes, tree.prob n = 1 := by
  rw [tree.leafNodes_eq_stageNodes_last]
  exact tree.sum_prob_stageNodes _

/-- For any child `ν` of a node `n` with positive probability, the conditional transition
probability equals the ratio `prob ν / prob n`. -/
theorem transProb_eq_div_prob (tree : ScenarioTree T Node) {n ν : Node}
    (hν : ν ∈ tree.children n) (hp : 0 < tree.prob n) :
    tree.transProb n ν = tree.prob ν / tree.prob n :=
  eq_div_of_mul_eq (ne_of_gt hp) (by rw [mul_comm, ← tree.prob_of_mem_children hν])

/-- Stage-bounded conditional subtree expectation of `g : Node → ℝ` accumulating `rem`
child-transition steps starting at `n`. -/
noncomputable def condSubtreeSumSteps (tree : ScenarioTree T Node) (g : Node → ℝ) :
    ℕ → Node → ℝ
  | 0, n => g n
  | rem + 1, n =>
    g n + ∑ ν ∈ tree.children n, tree.transProb n ν * condSubtreeSumSteps tree g rem ν

/-- Recursive conditional subtree expectation of a node-cost function `g : Node → ℝ` starting at
node `n`, accumulating `g n` plus the transition-weighted subtree expectations across `children n`.
-/
noncomputable def condSubtreeSum (tree : ScenarioTree T Node) (g : Node → ℝ) (n : Node) : ℝ :=
  tree.condSubtreeSumSteps g (T - 1 - (tree.stage n).val) n

theorem condSubtreeSum_def (tree : ScenarioTree T Node) (g : Node → ℝ) (n : Node) :
    tree.condSubtreeSum g n = tree.condSubtreeSumSteps g (T - 1 - (tree.stage n).val) n :=
  rfl

/-- Bellman one-step unfolding of `condSubtreeSum` at any node `n` (leaf or non-leaf). -/
theorem condSubtreeSum_eq (tree : ScenarioTree T Node) (g : Node → ℝ) (n : Node) :
    tree.condSubtreeSum g n =
      g n + ∑ ν ∈ tree.children n, tree.transProb n ν * tree.condSubtreeSum g ν := by
  have hlt := (tree.stage n).isLt
  by_cases hleaf : (tree.stage n).val + 1 = T
  · have hrem : T - 1 - (tree.stage n).val = 0 := by omega
    rw [condSubtreeSum_def, hrem, condSubtreeSumSteps,
      tree.children_eq_empty_of_stage_succ_eq hleaf, Finset.sum_empty, add_zero]
  · obtain ⟨rem, hrem⟩ : ∃ rem, T - 1 - (tree.stage n).val = rem + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [condSubtreeSum_def, hrem, condSubtreeSumSteps]
    congr 1
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hst := tree.stage_of_mem_children hν
    have hremν : T - 1 - (tree.stage ν).val = rem := by omega
    rw [condSubtreeSum_def, hremν]

/-- Multiplying `condSubtreeSum g n` by `prob n` recovers the unconditional probability-weighted
sum of `g` over `subtreeNodes n`. -/
theorem prob_mul_condSubtreeSum (tree : ScenarioTree T Node) (g : Node → ℝ) (n : Node) :
    tree.prob n * tree.condSubtreeSum g n =
      ∑ m ∈ tree.subtreeNodes n, tree.prob m * g m := by
  suffices ∀ rem : ℕ, ∀ m : Node, T - 1 - (tree.stage m).val = rem →
      tree.prob m * tree.condSubtreeSum g m =
        ∑ q ∈ tree.subtreeNodes m, tree.prob q * g q from
    this (T - 1 - (tree.stage n).val) n rfl
  intro rem
  induction rem with
  | zero =>
    intro m hm
    have hlt := (tree.stage m).isLt
    have hleaf : m ∈ tree.leafNodes := by
      rw [mem_leafNodes_iff]
      omega
    rw [tree.condSubtreeSum_eq g m, tree.children_eq_empty_of_mem_leafNodes hleaf,
      Finset.sum_empty, add_zero, tree.subtreeNodes_eq_singleton_of_mem_leafNodes hleaf,
      Finset.sum_singleton]
  | succ rem ih =>
    intro m hm
    rw [tree.condSubtreeSum_eq g m, mul_add, Finset.mul_sum,
      tree.sum_subtreeNodes m (fun q ↦ tree.prob q * g q)]
    congr 1
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hst := tree.stage_of_mem_children hν
    have hlt := (tree.stage ν).isLt
    have hremν : T - 1 - (tree.stage ν).val = rem := by omega
    rw [← mul_assoc, ← tree.prob_of_mem_children hν, ih ν hremν]

/-- At `tree.root`, the recursive conditional subtree expectation equals the global expected value
`∑ m : Node, tree.prob m * g m` over the entire scenario tree. -/
theorem condSubtreeSum_root (tree : ScenarioTree T Node) (g : Node → ℝ) :
    tree.condSubtreeSum g tree.root = ∑ m : Node, tree.prob m * g m := by
  have h := tree.prob_mul_condSubtreeSum g tree.root
  rwa [tree.prob_root, one_mul, tree.subtreeNodes_root] at h

end Probabilities

end ScenarioTree

end

end Papers.arxiv_2601_11107
