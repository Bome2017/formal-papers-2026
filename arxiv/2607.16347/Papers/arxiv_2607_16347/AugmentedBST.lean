module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Matthew Menezes, C. Gregory Plaxton,
   "Moore's Greedy Algorithm for Minimizing the Number of Late Jobs: Structure and
   Implementation", arXiv:2607.16347 (v1), https://arxiv.org/abs/2607.16347. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16347.GreedyScan

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Augmented Binary Search Tree and Read-Only `admits` Query

This module formalizes Section 3 (`\label{sec:fast}`, specifically Section 3.1
`\label{sec:augment}`) and Appendix A (`\label{sec:variant}`, Algorithm 1 `\label{alg:admits}`) of
Dean Matthew Menezes and C. Gregory Plaxton, *"Moore's Greedy Algorithm for Minimizing the Number of
Late Jobs: Structure and Implementation"* (`arXiv:2607.16347v1`), under standard Lean axioms:

* **Augmented BST datatype & invariant (`sec:augment`, `main.tex:524–536`)**: `AugTree`,
  `AugTree.keys`, `AugTree.xVal`, `AugTree.yVal`, `AugTree.slackOp`, `subtreeJobs`,
  `AugTree.IsBST`, `AugTree.mkNode`, `AugTree.NodeInv`, and `AugTree.Inv`.
* **Subtree recurrences & `addOp` maintenance (`sec:augment`, `main.tex:538–569`)**:
  `AugTree.Inv.slackOp_eq`, `AugTree.Inv.isFeasible_iff`, `AugTree.Inv.mkNode_eq`,
  `AugTree.extractMin`, `AugTree.deleteRoot`, `AugTree.addOp`, `AugTree.Inv.addOp_insert`,
  `AugTree.Inv.addOp_erase`, `AugTree.Inv.addOp_tentative_feasible_iff`, and
  `AugTree.Inv.addOp_undo_inv`.
* **Read-only `admits` variant (`sec:variant`, Algorithm 1 `\label{alg:admits}`,
  `main.tex:1541–1605`)**: `AugTree.admits`, `AugTree.Inv.admits_eq_true_iff`,
  `AugTree.Inv.admits_job_iff`, `greedyWithTreeAux`, `greedyWithTree`, and `greedyWithTree_eq`.
* **Concrete 3-job verification (`fig:flow-threshold`, `main.tex:1198–1202`)**: `fig1Tree` and
  `fig1FeasTree` on `(4, 3), (1, 5), (1, 7)`.

## Source correspondence

In `main.tex` (`arXiv:2607.16347v1`):

* Section 3.1 (`\label{sec:augment}`, lines 508–575): `AugTree`, `AugTree.keys`, `AugTree.xVal`,
  `AugTree.yVal`, `AugTree.slackOp`, `subtreeJobs`, `AugTree.IsBST`, `AugTree.mkNode`,
  `AugTree.Inv`, `AugTree.Inv.slackOp_eq`, `AugTree.Inv.mkNode_eq`, `AugTree.addOp`,
  `AugTree.Inv.addOp_insert`, `AugTree.Inv.addOp_erase`,
  `AugTree.Inv.addOp_tentative_feasible_iff`, `AugTree.Inv.addOp_undo_inv`.
* Appendix A (`\label{sec:variant}`, Algorithm 1 `\label{alg:admits}`, lines 1505–1605):
  `AugTree.admits`, `AugTree.Inv.admits_eq_true_iff`, `AugTree.Inv.admits_job_iff`,
  `greedyWithTreeAux`, `greedyWithTree`, `greedyWithTree_eq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_16347

/-! ### 1. Augmented BST Datatype, Accessors, BST Order, and Invariant -/

/-- Augmented binary search tree (`main.tex:524–536`) storing distinct positive job deadlines `d`
as keys, positive total processing mass `p` at key `d`, subtree total processing time `x`, and
subtree minimum gap `y ∈ WithTop ℝ` (`⊤` on `nil`). -/
inductive AugTree : Type
  | nil : AugTree
  | node (d p x : ℝ) (y : WithTop ℝ) (left right : AugTree) : AugTree

/-- Finite set `\mathrm{keys}(T)` of deadline keys stored in `T` (`main.tex:528`). -/
noncomputable def AugTree.keys : AugTree → Finset ℝ
  | .nil => ∅
  | .node d _ _ _ l r => insert d (l.keys ∪ r.keys)

@[simp] theorem AugTree.keys_nil : AugTree.keys .nil = ∅ := by rfl

@[simp] theorem AugTree.keys_node (d p x : ℝ) (y : WithTop ℝ) (l r : AugTree) :
    (AugTree.node d p x y l r).keys = insert d (l.keys ∪ r.keys) := by rfl

/-- Auxiliary field `u.x` (`0` on `nil`, `main.tex:532–533`). -/
def AugTree.xVal : AugTree → ℝ
  | .nil => 0
  | .node _ _ x _ _ _ => x

@[simp] theorem AugTree.xVal_nil : AugTree.xVal .nil = 0 := by rfl

@[simp] theorem AugTree.xVal_node (d p x : ℝ) (y : WithTop ℝ) (l r : AugTree) :
    (AugTree.node d p x y l r).xVal = x := by rfl

/-- Auxiliary field `u.y` (`⊤ = +∞` on `nil`, `main.tex:532–533`). -/
def AugTree.yVal : AugTree → WithTop ℝ
  | .nil => ⊤
  | .node _ _ _ y _ _ => y

@[simp] theorem AugTree.yVal_nil : AugTree.yVal .nil = ⊤ := by rfl

@[simp] theorem AugTree.yVal_node (d p x : ℝ) (y : WithTop ℝ) (l r : AugTree) :
    (AugTree.node d p x y l r).yVal = y := by rfl

/-- Constant-time `T.slack()` query returning the root's `y`-value (`main.tex:538`). -/
def AugTree.slackOp (T : AugTree) : WithTop ℝ := T.yVal

/-- Definitional formula for `AugTree.slackOp`. -/
theorem AugTree.slackOp_def (T : AugTree) : T.slackOp = T.yVal := by rfl

@[simp] theorem AugTree.slackOp_nil : AugTree.slackOp .nil = ⊤ := by rfl

@[simp] theorem AugTree.slackOp_node (d p x : ℝ) (y : WithTop ℝ) (l r : AugTree) :
    (AugTree.node d p x y l r).slackOp = y := by rfl

/-- Subtree job subset `X_u = \{\alpha \in X \mid \alpha.d \in \mathrm{keys}(T_u)\}`
(`main.tex:531–532`). -/
noncomputable def subtreeJobs (T : AugTree) (X : Finset Job) : Finset Job :=
  X.filter (fun α ↦ α.d ∈ T.keys)

/-- Definitional formula for `subtreeJobs`. -/
theorem subtreeJobs_def (T : AugTree) (X : Finset Job) :
    subtreeJobs T X = X.filter (fun α ↦ α.d ∈ T.keys) := by rfl

@[simp] theorem subtreeJobs_nil (X : Finset Job) : subtreeJobs .nil X = ∅ := by
  simp [subtreeJobs_def]

@[simp] theorem mem_subtreeJobs_iff {T : AugTree} {X : Finset Job} {α : Job} :
    α ∈ subtreeJobs T X ↔ α ∈ X ∧ α.d ∈ T.keys := Finset.mem_filter

/-- Binary search tree ordering invariant on `AugTree`: all keys in the left subtree are
strictly less than the root key, and all keys in the right subtree are strictly greater
(`main.tex:525–527`). -/
def AugTree.IsBST : AugTree → Prop
  | .nil => True
  | .node d _ _ _ l r =>
    l.IsBST ∧ r.IsBST ∧ (∀ k ∈ l.keys, k < d) ∧ (∀ k ∈ r.keys, d < k)

@[simp] theorem AugTree.isBST_nil : AugTree.IsBST .nil ↔ True := Iff.rfl

@[simp] theorem AugTree.isBST_node (d p x : ℝ) (y : WithTop ℝ) (l r : AugTree) :
    (AugTree.node d p x y l r).IsBST ↔
      l.IsBST ∧ r.IsBST ∧ (∀ k ∈ l.keys, k < d) ∧ (∀ k ∈ r.keys, d < k) := Iff.rfl

theorem AugTree.IsBST.left {d p x : ℝ} {y : WithTop ℝ} {l r : AugTree}
    (h : (AugTree.node d p x y l r).IsBST) : l.IsBST := h.1

theorem AugTree.IsBST.right {d p x : ℝ} {y : WithTop ℝ} {l r : AugTree}
    (h : (AugTree.node d p x y l r).IsBST) : r.IsBST := h.2.1

theorem AugTree.IsBST.lt_root {d p x : ℝ} {y : WithTop ℝ} {l r : AugTree}
    (h : (AugTree.node d p x y l r).IsBST) {k : ℝ} (hk : k ∈ l.keys) : k < d := h.2.2.1 k hk

theorem AugTree.IsBST.root_lt {d p x : ℝ} {y : WithTop ℝ} {l r : AugTree}
    (h : (AugTree.node d p x y l r).IsBST) {k : ℝ} (hk : k ∈ r.keys) : d < k := h.2.2.2 k hk

theorem AugTree.IsBST.disjoint_left_right {d p x : ℝ} {y : WithTop ℝ} {l r : AugTree}
    (h : (AugTree.node d p x y l r).IsBST) : Disjoint l.keys r.keys :=
  Finset.disjoint_left.mpr fun _ hkl hkr ↦ (h.lt_root hkl).not_gt (h.root_lt hkr)

/-- Smart node constructor computing auxiliary fields `x` and `y` from primary fields `d, p`
and children `l, r` via the recurrences of `main.tex:559–560`. -/
def AugTree.mkNode (d p : ℝ) (l r : AugTree) : AugTree :=
  .node d p (p + l.xVal + r.xVal)
    (min l.yVal ((min (d : WithTop ℝ) r.yVal).map (· - l.xVal - p))) l r

/-- Definitional formula for `AugTree.mkNode`. -/
theorem AugTree.mkNode_def (d p : ℝ) (l r : AugTree) :
    AugTree.mkNode d p l r = .node d p (p + l.xVal + r.xVal)
      (min l.yVal ((min (d : WithTop ℝ) r.yVal).map (· - l.xVal - p))) l r := by rfl

@[simp] theorem AugTree.keys_mkNode (d p : ℝ) (l r : AugTree) :
    (AugTree.mkNode d p l r).keys = insert d (l.keys ∪ r.keys) := by rfl

@[simp] theorem AugTree.xVal_mkNode (d p : ℝ) (l r : AugTree) :
    (AugTree.mkNode d p l r).xVal = p + l.xVal + r.xVal := by rfl

@[simp] theorem AugTree.yVal_mkNode (d p : ℝ) (l r : AugTree) :
    (AugTree.mkNode d p l r).yVal =
      min l.yVal ((min (d : WithTop ℝ) r.yVal).map (· - l.xVal - p)) := by rfl

@[simp] theorem AugTree.isBST_mkNode (d p : ℝ) (l r : AugTree) :
    (AugTree.mkNode d p l r).IsBST ↔
      l.IsBST ∧ r.IsBST ∧ (∀ k ∈ l.keys, k < d) ∧ (∀ k ∈ r.keys, d < k) := Iff.rfl

/-- Node-level augmentation invariant at every node `u` of `T` relative to `X`
(`main.tex:535–536`): `0 < u.d`, `0 < u.p`, `u.p = ∑ α ∈ X with α.d = u.d, α.p`,
`u.x = work X_u`, and `u.y = slack X_u`. -/
noncomputable def AugTree.NodeInv : AugTree → Finset Job → Prop
  | .nil, _ => True
  | .node d p x y l r, X =>
    0 < d ∧ 0 < p ∧
    p = ∑ α ∈ X.filter (fun α ↦ α.d = d), α.p ∧
    x = work (subtreeJobs (.node d p x y l r) X) ∧
    y = slack (subtreeJobs (.node d p x y l r) X) ∧
    l.NodeInv X ∧ r.NodeInv X

@[simp] theorem AugTree.nodeInv_nil (X : Finset Job) : AugTree.NodeInv .nil X ↔ True := by rfl

@[simp] theorem AugTree.nodeInv_node (d p x : ℝ) (y : WithTop ℝ) (l r : AugTree) (X : Finset Job) :
    (AugTree.node d p x y l r).NodeInv X ↔
      0 < d ∧ 0 < p ∧
      p = ∑ α ∈ X.filter (fun α ↦ α.d = d), α.p ∧
      x = work (subtreeJobs (.node d p x y l r) X) ∧
      y = slack (subtreeJobs (.node d p x y l r) X) ∧
      l.NodeInv X ∧ r.NodeInv X := by rfl

/-- Full augmentation invariant relating an augmented BST `T` and a job collection `X`
(`main.tex:534–536`): `T` is a BST with `T.keys = X.image Job.d`, and every node satisfies
`NodeInv`. On `nil`, `.nil.Inv X ↔ X = ∅`. -/
noncomputable def AugTree.Inv (T : AugTree) (X : Finset Job) : Prop :=
  T.IsBST ∧ T.keys = X.image Job.d ∧ T.NodeInv X

/-- Definitional formula for `AugTree.Inv`. -/
theorem AugTree.inv_def (T : AugTree) (X : Finset Job) :
    T.Inv X = (T.IsBST ∧ T.keys = X.image Job.d ∧ T.NodeInv X) := by rfl

@[simp] theorem AugTree.inv_nil_iff {X : Finset Job} : AugTree.nil.Inv X ↔ X = ∅ := by
  simp [AugTree.inv_def]

theorem AugTree.Inv.isBST {T : AugTree} {X : Finset Job} (h : T.Inv X) : T.IsBST := h.1

theorem AugTree.Inv.keys_eq {T : AugTree} {X : Finset Job} (h : T.Inv X) :
    T.keys = X.image Job.d := h.2.1

theorem AugTree.Inv.nodeInv {T : AugTree} {X : Finset Job} (h : T.Inv X) : T.NodeInv X := h.2.2

theorem AugTree.Inv.subtreeJobs_eq {T : AugTree} {X : Finset Job} (h : T.Inv X) :
    subtreeJobs T X = X := by
  ext α
  simp only [mem_subtreeJobs_iff, h.keys_eq, Finset.mem_image]
  exact ⟨fun hα ↦ hα.1, fun hα ↦ ⟨hα, ⟨α, hα, rfl⟩⟩⟩

private lemma subtreeJobs_node_partition (d p x : ℝ) (y : WithTop ℝ) (l r : AugTree)
    (X : Finset Job) :
    subtreeJobs (.node d p x y l r) X =
      subtreeJobs l X ∪ (X.filter (fun α ↦ α.d = d) ∪ subtreeJobs r X) := by
  ext α
  simp only [mem_subtreeJobs_iff, AugTree.keys_node, Finset.mem_insert, Finset.mem_union,
    Finset.mem_filter]
  tauto

private lemma disjoint_subtreeJobs_left_mid {d p x : ℝ} {y : WithTop ℝ} {l r : AugTree}
    (hBST : (AugTree.node d p x y l r).IsBST) (X : Finset Job) :
    Disjoint (subtreeJobs l X) (X.filter (fun α ↦ α.d = d)) :=
  Finset.disjoint_left.mpr fun _ hl hm ↦
    (hBST.lt_root (mem_subtreeJobs_iff.mp hl).2).ne (Finset.mem_filter.mp hm).2

private lemma disjoint_subtreeJobs_mid_right {d p x : ℝ} {y : WithTop ℝ} {l r : AugTree}
    (hBST : (AugTree.node d p x y l r).IsBST) (X : Finset Job) :
    Disjoint (X.filter (fun α ↦ α.d = d)) (subtreeJobs r X) :=
  Finset.disjoint_left.mpr fun _ hm hr ↦
    (hBST.root_lt (mem_subtreeJobs_iff.mp hr).2).ne' (Finset.mem_filter.mp hm).2

private lemma inv_node_mem_cases {ud up ux : ℝ} {uy : WithTop ℝ} {l r : AugTree}
    {X : Finset Job} (h : (AugTree.node ud up ux uy l r).Inv X) {α : Job} (hα : α ∈ X) :
    α ∈ subtreeJobs l X ∨ α.d = ud ∨ α ∈ subtreeJobs r X := by
  have hmem : α ∈ subtreeJobs (.node ud up ux uy l r) X := h.subtreeJobs_eq.symm ▸ hα
  rw [subtreeJobs_node_partition, Finset.mem_union, Finset.mem_union, Finset.mem_filter] at hmem
  rcases hmem with h1 | ⟨_, h2⟩ | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

private lemma disjoint_subtreeJobs_left_right {d p x : ℝ} {y : WithTop ℝ} {l r : AugTree}
    (hBST : (AugTree.node d p x y l r).IsBST) (X : Finset Job) :
    Disjoint (subtreeJobs l X) (subtreeJobs r X) :=
  Finset.disjoint_left.mpr fun _ hl hr ↦
    Finset.disjoint_left.mp hBST.disjoint_left_right
      (mem_subtreeJobs_iff.mp hl).2 (mem_subtreeJobs_iff.mp hr).2

private lemma nodeInv_of_subtreeJobs_eq {T : AugTree} {X Y : Finset Job}
    (hsub : subtreeJobs T Y = subtreeJobs T X) (h : T.NodeInv X) : T.NodeInv Y := by
  induction T with
  | nil => trivial
  | node d p x y l r ihl ihr =>
    rw [AugTree.nodeInv_node] at h ⊢
    rcases h with ⟨hd, hp, hp_sum, hx, hy, hl, hr⟩
    have hmem_eq : ∀ α, α ∈ subtreeJobs (.node d p x y l r) Y ↔
        α ∈ subtreeJobs (.node d p x y l r) X := fun α ↦ by rw [hsub]
    have hfilter_d : Y.filter (fun α ↦ α.d = d) = X.filter (fun α ↦ α.d = d) := by
      ext α; have hm := hmem_eq α
      simp only [mem_subtreeJobs_iff, AugTree.keys_node, Finset.mem_insert,
        Finset.mem_union, Finset.mem_filter] at hm ⊢
      exact ⟨fun ⟨hY, hαd⟩ ↦ ⟨(hm.mp ⟨hY, Or.inl hαd⟩).1, hαd⟩,
        fun ⟨hX, hαd⟩ ↦ ⟨(hm.mpr ⟨hX, Or.inl hαd⟩).1, hαd⟩⟩
    have hsub_l : subtreeJobs l Y = subtreeJobs l X := by
      ext α; have hm := hmem_eq α
      simp only [mem_subtreeJobs_iff, AugTree.keys_node, Finset.mem_insert,
        Finset.mem_union] at hm ⊢
      exact ⟨fun ⟨hY, hαl⟩ ↦ ⟨(hm.mp ⟨hY, Or.inr (Or.inl hαl)⟩).1, hαl⟩,
        fun ⟨hX, hαl⟩ ↦ ⟨(hm.mpr ⟨hX, Or.inr (Or.inl hαl)⟩).1, hαl⟩⟩
    have hsub_r : subtreeJobs r Y = subtreeJobs r X := by
      ext α; have hm := hmem_eq α
      simp only [mem_subtreeJobs_iff, AugTree.keys_node, Finset.mem_insert,
        Finset.mem_union] at hm ⊢
      exact ⟨fun ⟨hY, hαr⟩ ↦ ⟨(hm.mp ⟨hY, Or.inr (Or.inr hαr)⟩).1, hαr⟩,
        fun ⟨hX, hαr⟩ ↦ ⟨(hm.mpr ⟨hX, Or.inr (Or.inr hαr)⟩).1, hαr⟩⟩
    exact ⟨hd, hp, by rw [hfilter_d, hp_sum], by rw [hsub, ← hx], by rw [hsub, ← hy],
      ihl hsub_l hl, ihr hsub_r hr⟩

private lemma child_inv_of_node {c : AugTree} {X : Finset Job}
    (hcBST : c.IsBST) (hcKeys : c.keys ⊆ X.image Job.d) (hcNode : c.NodeInv X) :
    c.Inv (subtreeJobs c X) := by
  refine ⟨hcBST, ?_, nodeInv_of_subtreeJobs_eq ?_ hcNode⟩
  · ext k; simp only [Finset.mem_image, mem_subtreeJobs_iff]
    refine ⟨fun hk ↦ ?_, fun ⟨α, ⟨_, hαc⟩, hαk⟩ ↦ hαk ▸ hαc⟩
    obtain ⟨α, hαX, hαk⟩ := Finset.mem_image.mp (hcKeys hk)
    exact ⟨α, ⟨hαX, hαk ▸ hk⟩, hαk⟩
  · ext α; simp only [mem_subtreeJobs_iff]; tauto

/-- Left child invariant restricted to `subtreeJobs l X`. -/
theorem AugTree.Inv.left {d p x : ℝ} {y : WithTop ℝ} {l r : AugTree} {X : Finset Job}
    (h : (AugTree.node d p x y l r).Inv X) : l.Inv (subtreeJobs l X) :=
  child_inv_of_node h.isBST.left
    (fun _ hk ↦ h.keys_eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hk))
    h.nodeInv.2.2.2.2.2.1

/-- Right child invariant restricted to `subtreeJobs r X`. -/
theorem AugTree.Inv.right {d p x : ℝ} {y : WithTop ℝ} {l r : AugTree} {X : Finset Job}
    (h : (AugTree.node d p x y l r).Inv X) : r.Inv (subtreeJobs r X) :=
  child_inv_of_node h.isBST.right
    (fun _ hk ↦ h.keys_eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hk))
    h.nodeInv.2.2.2.2.2.2

/-- Root `x`-value equals `work X` under `T.Inv X`. -/
theorem AugTree.Inv.xVal_eq {T : AugTree} {X : Finset Job} (h : T.Inv X) : T.xVal = work X := by
  cases T with
  | nil => rw [AugTree.inv_nil_iff.mp h, AugTree.xVal_nil, work_empty]
  | node d p x y l r =>
    have hsub := h.subtreeJobs_eq
    rw [AugTree.xVal_node, h.nodeInv.2.2.2.1, hsub]

/-- Root `y`-value equals `slack X` under `T.Inv X`. -/
theorem AugTree.Inv.yVal_eq {T : AugTree} {X : Finset Job} (h : T.Inv X) : T.yVal = slack X := by
  cases T with
  | nil => rw [AugTree.inv_nil_iff.mp h, AugTree.yVal_nil, slack_empty]
  | node d p x y l r =>
    have hsub := h.subtreeJobs_eq
    rw [AugTree.yVal_node, h.nodeInv.2.2.2.2.1, hsub]

/-- `T.slackOp = slack X` under `T.Inv X` (`main.tex:538, 565–567`). -/
theorem AugTree.Inv.slackOp_eq {T : AugTree} {X : Finset Job} (h : T.Inv X) :
    T.slackOp = slack X :=
  h.yVal_eq

/-- Feasibility test via `T.slackOp` (`main.tex:565–567`, Lemma `\ref{lem:feasibleSlack}`). -/
theorem AugTree.Inv.isFeasible_iff {T : AugTree} {X : Finset Job} (h : T.Inv X) :
    IsFeasible X ↔ (0 : WithTop ℝ) ≤ T.slackOp :=
  (feasibleSlack X).trans (by rw [h.slackOp_eq])

/-! ### 2. Subtree Recurrences and `addOp` Invariant Maintenance -/

private lemma withTop_map_sub_monotone (c : ℝ) :
    Monotone (fun z : WithTop ℝ ↦ z.map (· - c)) := by
  intro z₁ z₂ hle
  cases z₁ with
  | top => rw [top_le_iff.mp hle]
  | coe a =>
    cases z₂ with
    | top => simp only [WithTop.map_top, le_top]
    | coe b =>
      simp only [WithTop.map_coe, WithTop.coe_le_coe] at hle ⊢
      linarith

private lemma min_withTop_map_sub (a c : ℝ) (z : WithTop ℝ) :
    (min (a : WithTop ℝ) z).map (· - c) = min ((a - c : ℝ) : WithTop ℝ) (z.map (· - c)) := by
  cases z with
  | top => simp only [min_top_right, WithTop.map_coe, WithTop.map_top]
  | coe b =>
    simp only [← WithTop.coe_min, WithTop.map_coe, WithTop.coe_eq_coe]
    by_cases h : a ≤ b
    · rw [min_eq_left h, min_eq_left (by linarith)]
    · push Not at h
      rw [min_eq_right h.le, min_eq_right (by linarith)]

private lemma finset_min_map_sub {ι : Type*} (S : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (S.image f).min.map (· - c) = (S.image (fun s ↦ f s - c)).min := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [Finset.image_empty, Finset.min_empty, WithTop.map_top]
  · refine le_antisymm ?_ ?_
    · rw [Finset.le_min_iff]
      intro y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
      exact withTop_map_sub_monotone c (Finset.min_le (Finset.mem_image_of_mem f hs))
    · have hmin_mem := Finset.min'_mem (S.image f) (hS.image f)
      obtain ⟨s₀, hs₀, hs₀_eq⟩ := Finset.mem_image.mp hmin_mem
      have hmin_eq : (S.image f).min = ((f s₀ : ℝ) : WithTop ℝ) := by
        refine le_antisymm (Finset.min_le (Finset.mem_image_of_mem f hs₀)) ?_
        rw [Finset.le_min_iff]
        intro y hy
        rw [WithTop.coe_le_coe, hs₀_eq]
        exact Finset.min'_le _ _ hy
      rw [hmin_eq, WithTop.map_coe]
      exact Finset.min_le (Finset.mem_image_of_mem (fun s ↦ f s - c) hs₀)

private lemma node_recurrence_of_parts {d p : ℝ} {l r : AugTree} {X : Finset Job}
    (hBST : (AugTree.node d p 0 ⊤ l r).IsBST)
    (hl : l.Inv (subtreeJobs l X)) (hr : r.Inv (subtreeJobs r X))
    (hp : 0 < p) (hp_sum : p = ∑ α ∈ X.filter (fun α ↦ α.d = d), α.p) :
    work (subtreeJobs (.node d p 0 ⊤ l r) X) = p + l.xVal + r.xVal ∧
      slack (subtreeJobs (.node d p 0 ⊤ l r) X) =
        min l.yVal ((min (d : WithTop ℝ) r.yVal).map (· - l.xVal - p)) := by
  set Xu := subtreeJobs (.node d p 0 ⊤ l r) X
  set Xl := subtreeJobs l X
  set Xm := X.filter (fun α ↦ α.d = d)
  set Xr := subtreeJobs r X
  have hpart : Xu = Xl ∪ (Xm ∪ Xr) := subtreeJobs_node_partition d p 0 ⊤ l r X
  have hdisj_mr : Disjoint Xm Xr := disjoint_subtreeJobs_mid_right hBST X
  have hdisj_lmr : Disjoint Xl (Xm ∪ Xr) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_subtreeJobs_left_mid hBST X, disjoint_subtreeJobs_left_right hBST X⟩
  have hXm_ne : Xm.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hp_sum
    linarith
  have hwork_u : work Xu = p + l.xVal + r.xVal := by
    rw [hpart, work_union_of_disjoint hdisj_lmr, work_union_of_disjoint hdisj_mr,
      ← hl.xVal_eq, ← hr.xVal_eq, work_def, ← hp_sum]
    ring
  have hgap_l : ∀ α ∈ Xl, gap Xu α.d = gap Xl α.d := by
    intro α hα
    have hαd : α.d < d := hBST.lt_root (mem_subtreeJobs_iff.mp hα).2
    have hfilt : Xu.filter (fun β ↦ β.d ≤ α.d) = Xl.filter (fun β ↦ β.d ≤ α.d) := by
      ext β; simp only [Xu, Xl, Xm, Xr, hpart, Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hβ, hβle⟩ ↦ ⟨?_, hβle⟩, fun ⟨hβ, hβle⟩ ↦ ⟨Or.inl hβ, hβle⟩⟩
      rcases hβ with hβl | hβm | hβr
      · exact hβl
      · linarith [hβm.2]
      · linarith [hBST.root_lt (mem_subtreeJobs_iff.mp hβr).2]
    rw [gap_def, gap_def, workBefore_def, workBefore_def, hfilt]
  have hgap_m : ∀ α ∈ Xm, gap Xu α.d = d - l.xVal - p := by
    intro α hα
    have hαd : α.d = d := (Finset.mem_filter.mp hα).2
    have hfilt : Xu.filter (fun β ↦ β.d ≤ d) = Xl ∪ Xm := by
      ext β; simp only [Xu, Xl, Xm, Xr, hpart, Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hβ, hβle⟩ ↦ ?_, fun hβ ↦ ⟨?_, ?_⟩⟩
      · rcases hβ with hβl | hβm | hβr
        · exact Or.inl hβl
        · exact Or.inr hβm
        · linarith [hBST.root_lt (mem_subtreeJobs_iff.mp hβr).2]
      · rcases hβ with hβl | hβm
        · exact Or.inl hβl
        · exact Or.inr (Or.inl hβm)
      · rcases hβ with hβl | hβm
        · exact (hBST.lt_root (mem_subtreeJobs_iff.mp hβl).2).le
        · exact hβm.2.le
    rw [hαd, gap_def, workBefore_def, hfilt,
      Finset.sum_union (disjoint_subtreeJobs_left_mid hBST X), ← work_def, ← hl.xVal_eq, ← hp_sum]
    ring
  have hgap_r : ∀ α ∈ Xr, gap Xu α.d = gap Xr α.d - l.xVal - p := by
    intro α hα
    have hαd : d < α.d := hBST.root_lt (mem_subtreeJobs_iff.mp hα).2
    have hfilt : Xu.filter (fun β ↦ β.d ≤ α.d) = (Xl ∪ Xm) ∪ Xr.filter (fun β ↦ β.d ≤ α.d) := by
      ext β; simp only [Xu, Xl, Xm, Xr, hpart, Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hβ, hβle⟩ ↦ ?_, fun hβ ↦ ?_⟩
      · rcases hβ with hβl | hβm | hβr
        · exact Or.inl (Or.inl hβl)
        · exact Or.inl (Or.inr hβm)
        · exact Or.inr ⟨hβr, hβle⟩
      · rcases hβ with (hβl | hβm) | ⟨hβr, hβle⟩
        · exact ⟨Or.inl hβl, (hBST.lt_root (mem_subtreeJobs_iff.mp hβl).2).le.trans hαd.le⟩
        · exact ⟨Or.inr (Or.inl hβm), hβm.2.le.trans hαd.le⟩
        · exact ⟨Or.inr (Or.inr hβr), hβle⟩
    have hdisj_lm_rf : Disjoint (Xl ∪ Xm) (Xr.filter (fun β ↦ β.d ≤ α.d)) :=
      Finset.disjoint_union_left.mpr
        ⟨(disjoint_subtreeJobs_left_right hBST X).mono_right (Finset.filter_subset _ _),
         hdisj_mr.mono_right (Finset.filter_subset _ _)⟩
    rw [gap_def, gap_def, workBefore_def, workBefore_def, hfilt,
      Finset.sum_union hdisj_lm_rf, Finset.sum_union (disjoint_subtreeJobs_left_mid hBST X),
      ← work_def, ← hl.xVal_eq, ← hp_sum]
    ring
  have hslack_l : (Xl.image (fun α ↦ gap Xu α.d)).min = l.yVal := by
    rw [Finset.image_congr hgap_l, ← slack_def, ← hl.yVal_eq]
  have hslack_m : (Xm.image (fun α ↦ gap Xu α.d)).min = ((d - l.xVal - p : ℝ) : WithTop ℝ) := by
    have himg : Xm.image (fun α ↦ gap Xu α.d) = {d - l.xVal - p} := by
      ext v; simp only [Finset.mem_image, Finset.mem_singleton]
      refine ⟨fun ⟨α, hα, hv⟩ ↦ hv ▸ hgap_m α hα, fun hv ↦ ?_⟩
      obtain ⟨α₀, hα₀⟩ := hXm_ne
      exact ⟨α₀, hα₀, (hgap_m α₀ hα₀).trans hv.symm⟩
    rw [himg, Finset.min_singleton]
  have hslack_r : (Xr.image (fun α ↦ gap Xu α.d)).min = r.yVal.map (· - l.xVal - p) := by
    have himg : Xr.image (fun α ↦ gap Xu α.d) = Xr.image (fun α ↦ (gap Xr α.d - l.xVal) - p) :=
      Finset.image_congr fun α hα ↦ by rw [hgap_r α hα]
    rw [himg, ← finset_min_map_sub, ← finset_min_map_sub, ← slack_def, ← hr.yVal_eq]
    cases r.yVal with
    | top => simp only [WithTop.map_top]
    | coe b => simp only [WithTop.map_coe, sub_sub]
  have hslack_u : slack Xu = min l.yVal ((min (d : WithTop ℝ) r.yVal).map (· - l.xVal - p)) := by
    rw [slack_def, hpart, Finset.image_union, Finset.image_union, Finset.min_union,
      Finset.min_union, ← hpart, hslack_l, hslack_m, hslack_r]
    cases r.yVal with
    | top => simp only [min_top_right, WithTop.map_coe, WithTop.map_top]
    | coe b =>
      simp only [← WithTop.coe_min, WithTop.map_coe]
      congr 2
      by_cases hdb : d ≤ b
      · rw [min_eq_left hdb, min_eq_left (by linarith)]
      · push Not at hdb; rw [min_eq_right hdb.le, min_eq_right (by linarith)]
  exact ⟨hwork_u, hslack_u⟩

/-- **Subtree Recurrence Theorem (`main.tex:559–560`)**: at any node `(d, p, x, y, l, r)` satisfying
`Inv`, the auxiliary fields satisfy `x = p + l.xVal + r.xVal` and
`y = min l.yVal ((min (d : WithTop ℝ) r.yVal).map (· - l.xVal - p))`. -/
theorem AugTree.Inv.mkNode_eq {d p x : ℝ} {y : WithTop ℝ} {l r : AugTree} {X : Finset Job}
    (h : (AugTree.node d p x y l r).Inv X) :
    x = p + l.xVal + r.xVal ∧
      y = min l.yVal ((min (d : WithTop ℝ) r.yVal).map (· - l.xVal - p)) := by
  have hBST : (AugTree.node d p 0 ⊤ l r).IsBST := h.isBST
  have hnode := h.nodeInv
  have ⟨hx_rec, hy_rec⟩ := node_recurrence_of_parts hBST h.left h.right hnode.2.1 hnode.2.2.1
  exact ⟨hnode.2.2.2.1.trans hx_rec, hnode.2.2.2.2.1.trans hy_rec⟩

private lemma mkNode_inv {d p : ℝ} {l r : AugTree} {X : Finset Job}
    (hBST : (AugTree.mkNode d p l r).IsBST)
    (hkeys : (AugTree.mkNode d p l r).keys = X.image Job.d)
    (hl : l.Inv (subtreeJobs l X)) (hr : r.Inv (subtreeJobs r X))
    (hd : 0 < d) (hp : 0 < p) (hp_sum : p = ∑ α ∈ X.filter (fun α ↦ α.d = d), α.p) :
    (AugTree.mkNode d p l r).Inv X := by
  have hBST0 : (AugTree.node d p 0 ⊤ l r).IsBST := hBST
  have ⟨hx_rec, hy_rec⟩ := node_recurrence_of_parts hBST0 hl hr hp hp_sum
  have hsub_eq :
      subtreeJobs (.node d p (p + l.xVal + r.xVal)
        (min l.yVal ((min (d : WithTop ℝ) r.yVal).map (· - l.xVal - p))) l r) X =
      subtreeJobs (.node d p 0 ⊤ l r) X := by
    ext α; simp [mem_subtreeJobs_iff]
  refine ⟨hBST, hkeys, hd, hp, hp_sum, ?_, ?_, ?_, ?_⟩
  · rw [hsub_eq]; exact hx_rec.symm
  · rw [hsub_eq]; exact hy_rec.symm
  · refine nodeInv_of_subtreeJobs_eq ?_ hl.nodeInv
    ext α; simp [mem_subtreeJobs_iff]
  · refine nodeInv_of_subtreeJobs_eq ?_ hr.nodeInv
    ext α; simp [mem_subtreeJobs_iff]

/-- Extracts the minimum-key node `(md, mp)` from a non-empty subtree and returns `(md, mp, r')`
rebuilt bottom-up with `mkNode`. -/
def AugTree.extractMin : AugTree → ℝ × ℝ × AugTree
  | .nil => (0, 0, .nil)
  | .node rd rp _ _ .nil rr => (rd, rp, rr)
  | .node rd rp _ _ (.node ld lp lx ly ll lr) rr =>
    let res := (AugTree.node ld lp lx ly ll lr).extractMin
    (res.1, res.2.1, AugTree.mkNode rd rp res.2.2 rr)

/-- Deletes the root of a node with children `l` and `r`, replacing it by the minimum-key node
of `r` via `extractMin` when `r` is non-empty (`main.tex:543–544`). -/
def AugTree.deleteRoot (l r : AugTree) : AugTree :=
  match r with
  | .nil => l
  | .node _ _ _ _ _ _ =>
    let res := r.extractMin
    AugTree.mkNode res.1 res.2.1 l res.2.2

/-- Tree update `T.addOp d p` (`\label{sec:augment}`, `main.tex:540–552`): adds processing mass `p`
at key `d`, inserting a node if absent, deleting the node if its mass becomes `0`, and updating
auxiliary fields `x, y` along the search path. -/
noncomputable def AugTree.addOp : AugTree → ℝ → ℝ → AugTree
  | .nil, d, p => if p = 0 then .nil else AugTree.mkNode d p .nil .nil
  | .node ud up _ _ l r, d, p =>
    if d < ud then
      AugTree.mkNode ud up (l.addOp d p) r
    else if ud < d then
      AugTree.mkNode ud up l (r.addOp d p)
    else if up + p = 0 then
      AugTree.deleteRoot l r
    else
      AugTree.mkNode ud (up + p) l r

@[simp] theorem AugTree.addOp_nil (d p : ℝ) :
    AugTree.nil.addOp d p = if p = 0 then .nil else AugTree.mkNode d p .nil .nil := by rfl

@[simp] theorem AugTree.addOp_node (ud up ux : ℝ) (uy : WithTop ℝ) (l r : AugTree) (d p : ℝ) :
    (AugTree.node ud up ux uy l r).addOp d p =
      if d < ud then
        AugTree.mkNode ud up (l.addOp d p) r
      else if ud < d then
        AugTree.mkNode ud up l (r.addOp d p)
      else if up + p = 0 then
        AugTree.deleteRoot l r
      else
        AugTree.mkNode ud (up + p) l r := by rfl

private lemma inv_congr_deadlines {T : AugTree} {X Y : Finset Job}
    (hT : T.Inv X) (hkeysY : T.keys = Y.image Job.d)
    (hsum : ∀ k ∈ T.keys,
      ∑ α ∈ Y.filter (fun α ↦ α.d = k), α.p = ∑ α ∈ X.filter (fun α ↦ α.d = k), α.p) :
    T.Inv Y := by
  induction T generalizing X Y with
  | nil =>
    rw [AugTree.inv_nil_iff] at hT ⊢
    subst hT; simpa using hkeysY.symm
  | node d p x y l r ihl ihr =>
    have hBST := hT.isBST
    have hnode := hT.nodeInv
    have hkeys_l : l.keys = (subtreeJobs l Y).image Job.d := by
      ext k; simp only [Finset.mem_image, mem_subtreeJobs_iff]
      refine ⟨fun hk ↦ ?_, fun ⟨α, ⟨_, hαl⟩, hαk⟩ ↦ hαk ▸ hαl⟩
      have hkY : k ∈ Y.image Job.d :=
        hkeysY ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hk)
      obtain ⟨α, hαY, hαk⟩ := Finset.mem_image.mp hkY
      exact ⟨α, ⟨hαY, hαk ▸ hk⟩, hαk⟩
    have hkeys_r : r.keys = (subtreeJobs r Y).image Job.d := by
      ext k; simp only [Finset.mem_image, mem_subtreeJobs_iff]
      refine ⟨fun hk ↦ ?_, fun ⟨α, ⟨_, hαr⟩, hαk⟩ ↦ hαk ▸ hαr⟩
      have hkY : k ∈ Y.image Job.d :=
        hkeysY ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hk)
      obtain ⟨α, hαY, hαk⟩ := Finset.mem_image.mp hkY
      exact ⟨α, ⟨hαY, hαk ▸ hk⟩, hαk⟩
    have hfilt_eq : ∀ (c : AugTree) (Z : Finset Job) (k : ℝ), k ∈ c.keys →
        (subtreeJobs c Z).filter (fun α ↦ α.d = k) = Z.filter (fun α ↦ α.d = k) := by
      intro c Z k hk; ext α; simp only [Finset.mem_filter, mem_subtreeJobs_iff]
      exact ⟨fun ⟨⟨hZ, _⟩, hαk⟩ ↦ ⟨hZ, hαk⟩, fun ⟨hZ, hαk⟩ ↦ ⟨⟨hZ, hαk ▸ hk⟩, hαk⟩⟩
    have hlY : l.Inv (subtreeJobs l Y) := ihl hT.left hkeys_l fun k hk ↦ by
      rw [hfilt_eq l Y k hk, hfilt_eq l X k hk]
      exact hsum k (Finset.mem_insert_of_mem (Finset.mem_union_left _ hk))
    have hrY : r.Inv (subtreeJobs r Y) := ihr hT.right hkeys_r fun k hk ↦ by
      rw [hfilt_eq r Y k hk, hfilt_eq r X k hk]
      exact hsum k (Finset.mem_insert_of_mem (Finset.mem_union_right _ hk))
    have hp_sumY : p = ∑ α ∈ Y.filter (fun α ↦ α.d = d), α.p := by
      rw [hsum d (Finset.mem_insert_self _ _), hnode.2.2.1]
    have ⟨hx_recX, hy_recX⟩ := hT.mkNode_eq
    have ⟨hx_recY, hy_recY⟩ := node_recurrence_of_parts (by exact hBST) hlY hrY hnode.2.1 hp_sumY
    refine ⟨hBST, hkeysY, hnode.1, hnode.2.1, hp_sumY, hx_recX.trans hx_recY.symm,
      hy_recX.trans hy_recY.symm, ?_, ?_⟩
    · refine nodeInv_of_subtreeJobs_eq ?_ hlY.nodeInv
      ext α; simp [mem_subtreeJobs_iff]
    · refine nodeInv_of_subtreeJobs_eq ?_ hrY.nodeInv
      ext α; simp [mem_subtreeJobs_iff]

private lemma subtree_inv_of_untouched {c : AugTree} {X X' : Finset Job} {d : ℝ}
    (hc : c.Inv (subtreeJobs c X)) (hsub_keys : c.keys ⊆ X.image Job.d)
    (hd_not : d ∉ c.keys)
    (hother : ∀ k : ℝ, k ≠ d →
      (k ∈ X'.image Job.d ↔ k ∈ X.image Job.d) ∧
      ∑ α ∈ X'.filter (fun α ↦ α.d = k), α.p = ∑ α ∈ X.filter (fun α ↦ α.d = k), α.p) :
    c.Inv (subtreeJobs c X') := by
  have hkeys' : c.keys = (subtreeJobs c X').image Job.d := by
    ext k; simp only [Finset.mem_image, mem_subtreeJobs_iff]
    refine ⟨fun hk ↦ ?_, fun ⟨α, ⟨_, hαc⟩, hαk⟩ ↦ hαk ▸ hαc⟩
    have hkX' : k ∈ X'.image Job.d :=
      ((hother k (fun heq ↦ hd_not (heq ▸ hk))).1).mpr (hsub_keys hk)
    obtain ⟨α, hαX', hαk⟩ := Finset.mem_image.mp hkX'
    exact ⟨α, ⟨hαX', hαk ▸ hk⟩, hαk⟩
  refine inv_congr_deadlines hc hkeys' fun k hk ↦ ?_
  have hfilt : ∀ Z : Finset Job,
      (subtreeJobs c Z).filter (fun α ↦ α.d = k) = Z.filter (fun α ↦ α.d = k) := by
    intro Z; ext α; simp only [Finset.mem_filter, mem_subtreeJobs_iff]
    exact ⟨fun ⟨⟨hZ, _⟩, hαk⟩ ↦ ⟨hZ, hαk⟩, fun ⟨hZ, hαk⟩ ↦ ⟨⟨hZ, hαk ▸ hk⟩, hαk⟩⟩
  rw [hfilt X', hfilt X]
  exact (hother k (fun heq ↦ hd_not (heq ▸ hk))).2

private lemma delta_filter_pred {X X' : Finset Job} {d p : ℝ} (P : ℝ → Prop) [DecidablePred P]
    (hdP : P d)
    (hother : ∀ k : ℝ, k ≠ d →
      (k ∈ X'.image Job.d ↔ k ∈ X.image Job.d) ∧
      ∑ α ∈ X'.filter (fun α ↦ α.d = k), α.p = ∑ α ∈ X.filter (fun α ↦ α.d = k), α.p)
    (hsum_d : (∑ α ∈ X.filter (fun α ↦ α.d = d), α.p) + p =
      ∑ α ∈ X'.filter (fun α ↦ α.d = d), α.p)
    (hd_zero : ∑ α ∈ X'.filter (fun α ↦ α.d = d), α.p = 0 → d ∉ X'.image Job.d)
    (hd_pos : ∑ α ∈ X'.filter (fun α ↦ α.d = d), α.p ≠ 0 →
      0 < ∑ α ∈ X'.filter (fun α ↦ α.d = d), α.p ∧ d ∈ X'.image Job.d) :
    (∀ k : ℝ, k ≠ d →
      (k ∈ (X'.filter (fun α ↦ P α.d)).image Job.d ↔
        k ∈ (X.filter (fun α ↦ P α.d)).image Job.d) ∧
      ∑ α ∈ (X'.filter (fun α ↦ P α.d)).filter (fun α ↦ α.d = k), α.p =
        ∑ α ∈ (X.filter (fun α ↦ P α.d)).filter (fun α ↦ α.d = k), α.p) ∧
    ((∑ α ∈ (X.filter (fun α ↦ P α.d)).filter (fun α ↦ α.d = d), α.p) + p =
      ∑ α ∈ (X'.filter (fun α ↦ P α.d)).filter (fun α ↦ α.d = d), α.p) ∧
    (∑ α ∈ (X'.filter (fun α ↦ P α.d)).filter (fun α ↦ α.d = d), α.p = 0 →
      d ∉ (X'.filter (fun α ↦ P α.d)).image Job.d) ∧
    (∑ α ∈ (X'.filter (fun α ↦ P α.d)).filter (fun α ↦ α.d = d), α.p ≠ 0 →
      0 < ∑ α ∈ (X'.filter (fun α ↦ P α.d)).filter (fun α ↦ α.d = d), α.p ∧
        d ∈ (X'.filter (fun α ↦ P α.d)).image Job.d) := by
  have hf_d : ∀ Z : Finset Job,
      (Z.filter (fun α ↦ P α.d)).filter (fun α ↦ α.d = d) = Z.filter (fun α ↦ α.d = d) := by
    intro Z; ext α; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hα, _⟩, heq⟩ ↦ ⟨hα, heq⟩, fun ⟨hα, heq⟩ ↦ ⟨⟨hα, heq ▸ hdP⟩, heq⟩⟩
  refine ⟨fun k hkd ↦ ?_, by rw [hf_d X, hf_d X']; exact hsum_d, ?_, ?_⟩
  · by_cases hkP : P k
    · have himg : ∀ Z : Finset Job,
          k ∈ (Z.filter (fun α ↦ P α.d)).image Job.d ↔ k ∈ Z.image Job.d := by
        intro Z; simp only [Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨α, ⟨hα, _⟩, heq⟩ ↦ ⟨α, hα, heq⟩,
          fun ⟨α, hα, heq⟩ ↦ ⟨α, ⟨hα, heq ▸ hkP⟩, heq⟩⟩
      have hf : ∀ Z : Finset Job,
          (Z.filter (fun α ↦ P α.d)).filter (fun α ↦ α.d = k) = Z.filter (fun α ↦ α.d = k) := by
        intro Z; ext α; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hα, _⟩, heq⟩ ↦ ⟨hα, heq⟩, fun ⟨hα, heq⟩ ↦ ⟨⟨hα, heq ▸ hkP⟩, heq⟩⟩
      rw [himg X', himg X, hf X', hf X]; exact hother k hkd
    · have himg : ∀ Z : Finset Job, k ∉ (Z.filter (fun α ↦ P α.d)).image Job.d := by
        intro Z; simp only [Finset.mem_image, Finset.mem_filter, not_exists, not_and]
        rintro α ⟨_, hαP⟩ heq; exact hkP (heq ▸ hαP)
      have hf : ∀ Z : Finset Job, (Z.filter (fun α ↦ P α.d)).filter (fun α ↦ α.d = k) = ∅ := by
        intro Z; ext α; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hαP⟩, heq⟩; exact hkP (heq ▸ hαP)
      rw [hf X', hf X]; exact ⟨iff_of_false (himg X') (himg X), rfl⟩
  · rw [hf_d X']; intro h0
    have hnot := hd_zero h0
    simp only [Finset.mem_image, Finset.mem_filter, not_exists, not_and] at hnot ⊢
    rintro α ⟨hα, _⟩ heq; exact hnot α hα heq
  · rw [hf_d X']; intro hne
    obtain ⟨hp', hd'⟩ := hd_pos hne
    refine ⟨hp', ?_⟩
    obtain ⟨α, hα, heq⟩ := Finset.mem_image.mp hd'
    exact Finset.mem_image.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, heq ▸ hdP⟩, heq⟩

private lemma extractMin_spec :
    ∀ {r : AugTree} {Xr : Finset Job}, r ≠ .nil → r.Inv Xr →
      let res := r.extractMin
      0 < res.1 ∧ 0 < res.2.1 ∧
      res.2.1 = ∑ α ∈ Xr.filter (fun α ↦ α.d = res.1), α.p ∧
      res.1 ∈ r.keys ∧ (∀ k ∈ r.keys, res.1 ≤ k) ∧
      res.2.2.keys = r.keys.erase res.1 ∧
      res.2.2.Inv (Xr.filter (fun α ↦ α.d ≠ res.1))
  | .nil, _, hne, _ => absurd rfl hne
  | .node rd rp rx ry .nil rr, Xr, _, hr => by
    simp only [AugTree.extractMin, AugTree.keys_node, AugTree.keys_nil, Finset.empty_union]
    have hBST := hr.isBST
    have hnode := hr.nodeInv
    have hr_right : rr.Inv (subtreeJobs rr Xr) := hr.right
    have hkeys_r : (AugTree.node rd rp rx ry .nil rr).keys = insert rd rr.keys := by simp
    have hmin_le : ∀ k ∈ insert rd rr.keys, rd ≤ k := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkr
      · exact le_rfl
      · exact (hBST.root_lt hkr).le
    have hrd_not_rr : rd ∉ rr.keys := fun h ↦ (hBST.root_lt h).false
    have herase : rr.keys = (insert rd rr.keys).erase rd := (Finset.erase_insert hrd_not_rr).symm
    have hsub_rr : subtreeJobs rr Xr = Xr.filter (fun α ↦ α.d ≠ rd) := by
      ext α; simp only [mem_subtreeJobs_iff, Finset.mem_filter]
      refine ⟨fun ⟨hα, hαrr⟩ ↦ ⟨hα, fun heq ↦ hrd_not_rr (heq ▸ hαrr)⟩, fun ⟨hα, hne⟩ ↦ ?_⟩
      have hα_in : α.d ∈ insert rd rr.keys := by
        rw [← hkeys_r, hr.keys_eq]; exact Finset.mem_image_of_mem _ hα
      rcases Finset.mem_insert.mp hα_in with heq | hαrr
      · exact absurd heq hne
      · exact ⟨hα, hαrr⟩
    refine ⟨hnode.1, hnode.2.1, hnode.2.2.1, Finset.mem_insert_self _ _, hmin_le, herase, ?_⟩
    convert hr_right using 1
    exact hsub_rr.symm
  | .node rd rp rx ry (.node ld lp lx ly ll lr) rr, Xr, _, hr => by
    simp only [AugTree.extractMin]
    let rl := AugTree.node ld lp lx ly ll lr
    have hBST : (AugTree.node rd rp rx ry rl rr).IsBST := hr.isBST
    have hnode : (AugTree.node rd rp rx ry rl rr).NodeInv Xr := hr.nodeInv
    have hl_inv : rl.Inv (subtreeJobs rl Xr) := hr.left
    have hr_inv : rr.Inv (subtreeJobs rr Xr) := hr.right
    obtain ⟨hmd_pos, hmp_pos, hmp_sum, hmd_mem_l, hmd_le_l, hkeys_res, hinv_res⟩ :=
      extractMin_spec (by simp [rl]) hl_inv
    set res := rl.extractMin
    have hmd_lt_rd : res.1 < rd := hBST.lt_root hmd_mem_l
    have hmd_mem : res.1 ∈ (AugTree.node rd rp rx ry rl rr).keys :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ hmd_mem_l)
    have hmd_le : ∀ k ∈ (AugTree.node rd rp rx ry rl rr).keys, res.1 ≤ k := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hlr
      · exact hmd_lt_rd.le
      · rcases Finset.mem_union.mp hlr with hkl | hkr
        · exact hmd_le_l k hkl
        · exact hmd_lt_rd.le.trans (hBST.root_lt hkr).le
    have hkeys_new : (AugTree.mkNode rd rp res.2.2 rr).keys =
        (AugTree.node rd rp rx ry rl rr).keys.erase res.1 := by
      ext k; simp only [AugTree.keys_mkNode, AugTree.keys_node,
        ← show AugTree.node ld lp lx ly ll lr = rl from rfl, hkeys_res, Finset.mem_insert,
        Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (rfl | (⟨hne, hkl⟩ | hkr))
        · exact ⟨hmd_lt_rd.ne.symm, Or.inl rfl⟩
        · exact ⟨hne, Or.inr (Or.inl hkl)⟩
        · refine ⟨fun heq ↦ ?_, Or.inr (Or.inr hkr)⟩
          linarith [hBST.root_lt (heq ▸ hkr)]
      · rintro ⟨hne, rfl | hkl | hkr⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hne, hkl⟩)
        · exact Or.inr (Or.inr hkr)
    set Xr' := Xr.filter (fun α ↦ α.d ≠ res.1)
    have hBST_new : (AugTree.mkNode rd rp res.2.2 rr).IsBST := by
      refine ⟨hinv_res.isBST, hBST.right, fun k hk ↦ ?_, fun k hk ↦ hBST.root_lt hk⟩
      rw [hkeys_res] at hk
      exact hBST.lt_root (Finset.mem_of_mem_erase hk)
    have hkeys_Xr' : (AugTree.mkNode rd rp res.2.2 rr).keys = Xr'.image Job.d := by
      have hrk : (AugTree.node rd rp rx ry rl rr).keys = Xr.image Job.d := hr.keys_eq
      rw [hkeys_new, hrk]
      ext k; simp only [Xr', Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨hne, α, hα, hαk⟩ ↦ ⟨α, ⟨hα, hαk ▸ hne⟩, hαk⟩,
        fun ⟨α, ⟨hα, hne⟩, hαk⟩ ↦ ⟨hαk ▸ hne, α, hα, hαk⟩⟩
    have hsub_l' : subtreeJobs res.2.2 Xr' = (subtreeJobs rl Xr).filter (fun α ↦ α.d ≠ res.1) := by
      ext α; simp only [Xr', mem_subtreeJobs_iff, Finset.mem_filter, hkeys_res, Finset.mem_erase]
      tauto
    have hsub_r' : subtreeJobs rr Xr' = subtreeJobs rr Xr := by
      ext α; simp only [Xr', mem_subtreeJobs_iff, Finset.mem_filter]
      refine ⟨fun ⟨⟨hα, _⟩, hαr⟩ ↦ ⟨hα, hαr⟩, fun ⟨hα, hαr⟩ ↦ ⟨⟨hα, fun heq ↦ ?_⟩, hαr⟩⟩
      linarith [hBST.root_lt (heq ▸ hαr)]
    have hmp_sum' : res.2.1 = ∑ α ∈ Xr.filter (fun α ↦ α.d = res.1), α.p := by
      rw [hmp_sum]; congr 1; ext α; simp only [mem_subtreeJobs_iff, Finset.mem_filter]
      exact ⟨fun ⟨⟨hα, _⟩, heq⟩ ↦ ⟨hα, heq⟩, fun ⟨hα, heq⟩ ↦ ⟨⟨hα, heq ▸ hmd_mem_l⟩, heq⟩⟩
    have hrp_sum' : rp = ∑ α ∈ Xr'.filter (fun α ↦ α.d = rd), α.p := by
      rw [hnode.2.2.1]; congr 1; ext α; simp only [Xr', Finset.mem_filter]
      refine ⟨fun ⟨hα, heq⟩ ↦ ⟨⟨hα, ?_⟩, heq⟩, fun ⟨⟨hα, _⟩, heq⟩ ↦ ⟨hα, heq⟩⟩
      linarith
    refine ⟨hmd_pos, hmp_pos, hmp_sum', hmd_mem, hmd_le, hkeys_new, ?_⟩
    refine mkNode_inv hBST_new hkeys_Xr' ?_ ?_ hnode.1 hnode.2.1 hrp_sum'
    · change res.2.2.Inv (subtreeJobs res.2.2 Xr'); rwa [hsub_l']
    · change rr.Inv (subtreeJobs rr Xr'); rwa [hsub_r']

private lemma deleteRoot_inv {ud up ux : ℝ} {uy : WithTop ℝ} {l r : AugTree} {X' : Finset Job}
    (hBST : (AugTree.node ud up ux uy l r).IsBST)
    (hl : l.Inv (subtreeJobs l X')) (hr : r.Inv (subtreeJobs r X'))
    (hkeys : l.keys ∪ r.keys = X'.image Job.d) :
    (AugTree.deleteRoot l r).Inv X' := by
  cases r with
  | nil =>
    simp only [AugTree.deleteRoot]
    have hkeys_l : l.keys = X'.image Job.d := by simpa using hkeys
    have hsub_l : subtreeJobs l X' = X' := by
      ext α; simp only [mem_subtreeJobs_iff, hkeys_l, Finset.mem_image]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, α, h, rfl⟩⟩
    rwa [← hsub_l]
  | node rd rp rx ry rl rr =>
    simp only [AugTree.deleteRoot]
    have ⟨hmd_pos, hmp_pos, hmp_sum, hmd_mem, hmd_le, hkeys_res, hinv_res⟩ :=
      extractMin_spec (by simp) hr
    set res := (AugTree.node rd rp rx ry rl rr).extractMin
    have hud_lt_md : ud < res.1 := hBST.root_lt hmd_mem
    have hBST_new : (AugTree.mkNode res.1 res.2.1 l res.2.2).IsBST := by
      refine ⟨hBST.left, hinv_res.isBST, fun k hk ↦ (hBST.lt_root hk).trans hud_lt_md,
        fun k hk ↦ ?_⟩
      rw [hkeys_res] at hk
      obtain ⟨hne, hkr⟩ := Finset.mem_erase.mp hk
      exact lt_of_le_of_ne (hmd_le k hkr) hne.symm
    have hkeys_new : (AugTree.mkNode res.1 res.2.1 l res.2.2).keys = X'.image Job.d := by
      rw [AugTree.keys_mkNode, hkeys_res, ← hkeys]
      ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (rfl | hkl | ⟨_, hkr⟩)
        · exact Or.inr hmd_mem
        · exact Or.inl hkl
        · exact Or.inr hkr
      · rintro (hkl | hkr)
        · exact Or.inr (Or.inl hkl)
        · by_cases heq : k = res.1
          · exact Or.inl heq
          · exact Or.inr (Or.inr ⟨heq, hkr⟩)
    have hsub_r' : subtreeJobs res.2.2 X' =
        (subtreeJobs (.node rd rp rx ry rl rr) X').filter (fun α ↦ α.d ≠ res.1) := by
      ext α; simp only [mem_subtreeJobs_iff, Finset.mem_filter, hkeys_res, Finset.mem_erase]
      tauto
    have hmp_sum' : res.2.1 = ∑ α ∈ X'.filter (fun α ↦ α.d = res.1), α.p := by
      rw [hmp_sum]; congr 1; ext α; simp only [mem_subtreeJobs_iff, Finset.mem_filter]
      exact ⟨fun ⟨⟨hα, _⟩, heq⟩ ↦ ⟨hα, heq⟩, fun ⟨hα, heq⟩ ↦ ⟨⟨hα, heq ▸ hmd_mem⟩, heq⟩⟩
    refine mkNode_inv hBST_new hkeys_new hl ?_ hmd_pos hmp_pos hmp_sum'
    rwa [hsub_r']

private lemma addOp_inv_of_delta {T : AugTree} {X X' : Finset Job} {d p : ℝ}
    (hT : T.Inv X) (hd : 0 < d)
    (hother : ∀ k : ℝ, k ≠ d →
      (k ∈ X'.image Job.d ↔ k ∈ X.image Job.d) ∧
      ∑ α ∈ X'.filter (fun α ↦ α.d = k), α.p = ∑ α ∈ X.filter (fun α ↦ α.d = k), α.p)
    (hsum_d : (∑ α ∈ X.filter (fun α ↦ α.d = d), α.p) + p =
      ∑ α ∈ X'.filter (fun α ↦ α.d = d), α.p)
    (hd_zero : ∑ α ∈ X'.filter (fun α ↦ α.d = d), α.p = 0 → d ∉ X'.image Job.d)
    (hd_pos : ∑ α ∈ X'.filter (fun α ↦ α.d = d), α.p ≠ 0 →
      0 < ∑ α ∈ X'.filter (fun α ↦ α.d = d), α.p ∧ d ∈ X'.image Job.d) :
    (T.addOp d p).Inv X' := by
  induction T generalizing X X' with
  | nil =>
    have hX : X = ∅ := AugTree.inv_nil_iff.mp hT
    subst hX
    simp only [Finset.filter_empty, Finset.sum_empty, zero_add] at hsum_d
    simp only [AugTree.addOp_nil]
    split_ifs with hp0
    · rw [AugTree.inv_nil_iff, Finset.eq_empty_iff_forall_notMem]
      intro α hα
      have hmem : α.d ∈ X'.image Job.d := Finset.mem_image_of_mem _ hα
      rcases eq_or_ne α.d d with heq | hkd
      · exact hd_zero (hsum_d ▸ hp0) (heq ▸ hmem)
      · rw [(hother α.d hkd).1] at hmem; simp at hmem
    · obtain ⟨hp_pos, hd_mem⟩ := hd_pos (hsum_d ▸ hp0)
      rw [← hsum_d] at hp_pos
      have hkeys_X' : (AugTree.mkNode d p .nil .nil).keys = X'.image Job.d := by
        ext k; simp only [AugTree.keys_mkNode, AugTree.keys_nil, Finset.union_self,
          Finset.mem_insert, Finset.notMem_empty, or_false]
        rcases eq_or_ne k d with rfl | hkd
        · exact iff_of_true rfl hd_mem
        · rw [(hother k hkd).1]; simp [hkd]
      exact mkNode_inv (by simp) hkeys_X' (by simp) (by simp) hd hp_pos hsum_d
  | node ud up ux uy l r ihl ihr =>
    have hBST := hT.isBST
    have hnode := hT.nodeInv
    have hsub_l_keys : l.keys ⊆ X.image Job.d := fun k hk ↦
      hT.keys_eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hk)
    have hsub_r_keys : r.keys ⊆ X.image Job.d := fun k hk ↦
      hT.keys_eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hk)
    simp only [AugTree.addOp_node]
    split_ifs with hlt hgt hzero
    · -- Case 1: `d < ud`
      have hXl_def : subtreeJobs l X = X.filter (fun α ↦ α.d < ud) := by
        ext α; simp only [mem_subtreeJobs_iff, Finset.mem_filter]
        refine ⟨fun ⟨hα, hαl⟩ ↦ ⟨hα, hBST.lt_root hαl⟩, fun ⟨hα, hαlt⟩ ↦ ⟨hα, ?_⟩⟩
        rcases inv_node_mem_cases hT hα with hαl | hαm | hαr
        · exact (mem_subtreeJobs_iff.mp hαl).2
        · linarith
        · linarith [hBST.root_lt (mem_subtreeJobs_iff.mp hαr).2]
      set Yl' := X'.filter (fun α ↦ α.d < ud)
      obtain ⟨h1, h2, h3, h4⟩ := delta_filter_pred (· < ud) hlt hother hsum_d hd_zero hd_pos
      have hl_add : (l.addOp d p).Inv Yl' := ihl (hXl_def ▸ hT.left) h1 h2 h3 h4
      have hBST_new : (AugTree.mkNode ud up (l.addOp d p) r).IsBST := by
        refine ⟨hl_add.isBST, hBST.right, fun k hk ↦ ?_, fun k hk ↦ hBST.root_lt hk⟩
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp (hl_add.keys_eq ▸ hk)
        exact (Finset.mem_filter.mp hα).2
      have hkeys_new : (AugTree.mkNode ud up (l.addOp d p) r).keys = X'.image Job.d := by
        rw [AugTree.keys_mkNode, hl_add.keys_eq]
        ext k
        simp only [Yl', Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (hkud | ⟨α, ⟨hα, _⟩, rfl⟩ | hkr)
          · rw [hkud]
            have hud_mem : ud ∈ X.image Job.d := hT.keys_eq ▸ Finset.mem_insert_self _ _
            exact Finset.mem_image.mp (((hother ud hlt.ne.symm).1).mpr hud_mem)
          · exact ⟨α, hα, rfl⟩
          · have hkd : k ≠ d := fun heq ↦ (hlt.trans (hBST.root_lt (heq ▸ hkr))).false
            have hkX : k ∈ X.image Job.d :=
              hT.keys_eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hkr)
            exact Finset.mem_image.mp (((hother k hkd).1).mpr hkX)
        · rintro ⟨α, hα, rfl⟩
          rcases lt_trichotomy α.d ud with h1 | h2 | h3
          · exact Or.inr (Or.inl ⟨α, ⟨hα, h1⟩, rfl⟩)
          · exact Or.inl h2
          · have hkd : α.d ≠ d := (hlt.trans h3).ne.symm
            have hαX : α.d ∈ (AugTree.node ud up ux uy l r).keys := by
              rw [hT.keys_eq]; exact ((hother α.d hkd).1).mp (Finset.mem_image_of_mem _ hα)
            rw [AugTree.keys_node] at hαX
            rcases Finset.mem_insert.mp hαX with heq | hlr
            · linarith
            · rcases Finset.mem_union.mp hlr with hαl | hαr
              · linarith [hBST.lt_root hαl]
              · exact Or.inr (Or.inr hαr)
      have hsub_l_new : subtreeJobs (l.addOp d p) X' = Yl' := by
        ext α
        simp only [Yl', mem_subtreeJobs_iff, hl_add.keys_eq, Finset.mem_image, Finset.mem_filter]
        refine ⟨fun ⟨hα, β, ⟨_, hβlt⟩, heq⟩ ↦ ⟨hα, heq ▸ hβlt⟩,
          fun ⟨hα, hαlt⟩ ↦ ⟨hα, α, ⟨hα, hαlt⟩, rfl⟩⟩
      have hr' : r.Inv (subtreeJobs r X') :=
        subtree_inv_of_untouched hT.right hsub_r_keys
          (fun hd_r ↦ (hlt.trans (hBST.root_lt hd_r)).false) hother
      exact mkNode_inv hBST_new hkeys_new (hsub_l_new ▸ hl_add) hr' hnode.1 hnode.2.1
        (by rw [(hother ud hlt.ne.symm).2, hnode.2.2.1])
    · -- Case 2: `ud < d`
      have hXr_def : subtreeJobs r X = X.filter (fun α ↦ ud < α.d) := by
        ext α; simp only [mem_subtreeJobs_iff, Finset.mem_filter]
        refine ⟨fun ⟨hα, hαr⟩ ↦ ⟨hα, hBST.root_lt hαr⟩, fun ⟨hα, hαgt⟩ ↦ ⟨hα, ?_⟩⟩
        rcases inv_node_mem_cases hT hα with hαl | hαm | hαr
        · linarith [hBST.lt_root (mem_subtreeJobs_iff.mp hαl).2]
        · linarith
        · exact (mem_subtreeJobs_iff.mp hαr).2
      set Yr' := X'.filter (fun α ↦ ud < α.d)
      obtain ⟨h1, h2, h3, h4⟩ := delta_filter_pred (ud < ·) hgt hother hsum_d hd_zero hd_pos
      have hr_add : (r.addOp d p).Inv Yr' := ihr (hXr_def ▸ hT.right) h1 h2 h3 h4
      have hBST_new : (AugTree.mkNode ud up l (r.addOp d p)).IsBST := by
        refine ⟨hBST.left, hr_add.isBST, fun k hk ↦ hBST.lt_root hk, fun k hk ↦ ?_⟩
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp (hr_add.keys_eq ▸ hk)
        exact (Finset.mem_filter.mp hα).2
      have hkeys_new : (AugTree.mkNode ud up l (r.addOp d p)).keys = X'.image Job.d := by
        rw [AugTree.keys_mkNode, hr_add.keys_eq]
        ext k
        simp only [Yr', Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (hkud | hkl | ⟨α, ⟨hα, _⟩, rfl⟩)
          · rw [hkud]
            have hud_mem : ud ∈ X.image Job.d := hT.keys_eq ▸ Finset.mem_insert_self _ _
            exact Finset.mem_image.mp (((hother ud hgt.ne).1).mpr hud_mem)
          · have hkd : k ≠ d := fun heq ↦ ((hBST.lt_root (heq ▸ hkl)).trans hgt).false
            have hkX : k ∈ X.image Job.d :=
              hT.keys_eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hkl)
            exact Finset.mem_image.mp (((hother k hkd).1).mpr hkX)
          · exact ⟨α, hα, rfl⟩
        · rintro ⟨α, hα, rfl⟩
          rcases lt_trichotomy α.d ud with h1 | h2 | h3
          · have hkd : α.d ≠ d := (h1.trans hgt).ne
            have hαX : α.d ∈ (AugTree.node ud up ux uy l r).keys := by
              rw [hT.keys_eq]; exact ((hother α.d hkd).1).mp (Finset.mem_image_of_mem _ hα)
            rw [AugTree.keys_node] at hαX
            rcases Finset.mem_insert.mp hαX with heq | hlr
            · linarith
            · rcases Finset.mem_union.mp hlr with hαl | hαr
              · exact Or.inr (Or.inl hαl)
              · linarith [hBST.root_lt hαr]
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨α, ⟨hα, h3⟩, rfl⟩)
      have hsub_r_new : subtreeJobs (r.addOp d p) X' = Yr' := by
        ext α
        simp only [Yr', mem_subtreeJobs_iff, hr_add.keys_eq, Finset.mem_image, Finset.mem_filter]
        refine ⟨fun ⟨hα, β, ⟨_, hβgt⟩, heq⟩ ↦ ⟨hα, heq ▸ hβgt⟩,
          fun ⟨hα, hαgt⟩ ↦ ⟨hα, α, ⟨hα, hαgt⟩, rfl⟩⟩
      have hl' : l.Inv (subtreeJobs l X') :=
        subtree_inv_of_untouched hT.left hsub_l_keys
          (fun hd_l ↦ ((hBST.lt_root hd_l).trans hgt).false) hother
      exact mkNode_inv hBST_new hkeys_new hl' (hsub_r_new ▸ hr_add) hnode.1 hnode.2.1
        (by rw [(hother ud hgt.ne).2, hnode.2.2.1])
    · -- Case 3a: `d = ud` and `up + p = 0`
      have hud : d = ud := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hud
      have hsum_zero : ∑ α ∈ X'.filter (fun α ↦ α.d = d), α.p = 0 := by
        rw [← hsum_d, ← hnode.2.2.1]; exact hzero
      have hd_not_X' : d ∉ X'.image Job.d := hd_zero hsum_zero
      have hkeys_lr : l.keys ∪ r.keys = X'.image Job.d := by
        ext k; simp only [Finset.mem_union]
        rcases eq_or_ne k d with rfl | hkd
        · exact iff_of_false
            (fun h ↦ h.elim (fun h1 ↦ (hBST.lt_root h1).false) (fun h2 ↦ (hBST.root_lt h2).false))
            hd_not_X'
        · rw [(hother k hkd).1, ← hT.keys_eq]; simp [hkd]
      have hl' : l.Inv (subtreeJobs l X') :=
        subtree_inv_of_untouched hT.left hsub_l_keys
          (fun hd_l ↦ (hBST.lt_root hd_l).false) hother
      have hr' : r.Inv (subtreeJobs r X') :=
        subtree_inv_of_untouched hT.right hsub_r_keys
          (fun hd_r ↦ (hBST.root_lt hd_r).false) hother
      exact deleteRoot_inv hBST hl' hr' hkeys_lr
    · -- Case 3b: `d = ud` and `up + p ≠ 0`
      have hud : d = ud := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hud
      have hsum_eq : up + p = ∑ α ∈ X'.filter (fun α ↦ α.d = d), α.p := by
        rw [← hsum_d, ← hnode.2.2.1]
      obtain ⟨hp_new_pos, hd_in_X'⟩ := hd_pos (hsum_eq ▸ hzero)
      rw [← hsum_eq] at hp_new_pos
      have hkeys_new : (AugTree.mkNode d (up + p) l r).keys = X'.image Job.d := by
        ext k; simp only [AugTree.keys_mkNode, Finset.mem_insert, Finset.mem_union]
        rcases eq_or_ne k d with rfl | hkd
        · exact iff_of_true (Or.inl rfl) hd_in_X'
        · rw [(hother k hkd).1, ← hT.keys_eq]; simp [hkd]
      have hl' : l.Inv (subtreeJobs l X') :=
        subtree_inv_of_untouched hT.left hsub_l_keys
          (fun hd_l ↦ (hBST.lt_root hd_l).false) hother
      have hr' : r.Inv (subtreeJobs r X') :=
        subtree_inv_of_untouched hT.right hsub_r_keys
          (fun hd_r ↦ (hBST.root_lt hd_r).false) hother
      exact mkNode_inv hBST hkeys_new hl' hr' hnode.1 hp_new_pos hsum_eq

/-- Insertion maintenance (`main.tex:540–564`): if `T.Inv X` and `α ∉ X`, then
`(T.addOp α.d α.p).Inv (insert α X)`. -/
theorem AugTree.Inv.addOp_insert {T : AugTree} {X : Finset Job} (hT : T.Inv X)
    {α : Job} (hα : α ∉ X) :
    (T.addOp α.d α.p).Inv (insert α X) := by
  have hfilt_ne : ∀ k : ℝ, k ≠ α.d →
      (insert α X).filter (fun β ↦ β.d = k) = X.filter (fun β ↦ β.d = k) := by
    intro k hkd; ext β; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hβ, hβk⟩ ↦ ⟨hβ.elim (fun h ↦ absurd (h ▸ hβk) hkd.symm) id, hβk⟩,
      fun ⟨hβ, hβk⟩ ↦ ⟨Or.inr hβ, hβk⟩⟩
  have hfilt_d : (insert α X).filter (fun β ↦ β.d = α.d) =
      insert α (X.filter (fun β ↦ β.d = α.d)) := by
    ext β; simp only [Finset.mem_filter, Finset.mem_insert]; tauto
  have hsum_d : (∑ β ∈ X.filter (fun β ↦ β.d = α.d), β.p) + α.p =
      ∑ β ∈ (insert α X).filter (fun β ↦ β.d = α.d), β.p := by
    rw [hfilt_d, Finset.sum_insert (fun h ↦ hα (Finset.mem_filter.mp h).1), add_comm]
  have hsum_pos : 0 < ∑ β ∈ (insert α X).filter (fun β ↦ β.d = α.d), β.p := by
    rw [← hsum_d]
    have hnonneg : 0 ≤ ∑ β ∈ X.filter (fun β ↦ β.d = α.d), β.p :=
      Finset.sum_nonneg fun β _ ↦ β.hp.le
    linarith [α.hp]
  refine addOp_inv_of_delta hT α.hd (fun k hkd ↦ ?_) hsum_d
    (fun h0 ↦ absurd h0 hsum_pos.ne')
    (fun _ ↦ ⟨hsum_pos, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩)
  refine ⟨?_, by rw [hfilt_ne k hkd]⟩
  simp only [Finset.mem_image, Finset.mem_insert]
  exact ⟨fun ⟨β, hβ, hβk⟩ ↦ ⟨β, hβ.elim (fun h ↦ absurd (h ▸ hβk) hkd.symm) id, hβk⟩,
    fun ⟨β, hβ, hβk⟩ ↦ ⟨β, Or.inr hβ, hβk⟩⟩

/-- Deletion maintenance (`main.tex:540–544, 567–569`): if `T.Inv X` and `α ∈ X`, then
`(T.addOp α.d (-α.p)).Inv (X.erase α)`. -/
theorem AugTree.Inv.addOp_erase {T : AugTree} {X : Finset Job} (hT : T.Inv X)
    {α : Job} (hα : α ∈ X) :
    (T.addOp α.d (-α.p)).Inv (X.erase α) := by
  have hfilt_ne : ∀ k : ℝ, k ≠ α.d →
      (X.erase α).filter (fun β ↦ β.d = k) = X.filter (fun β ↦ β.d = k) := by
    intro k hkd; ext β; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hβ⟩, hβk⟩ ↦ ⟨hβ, hβk⟩,
      fun ⟨hβ, hβk⟩ ↦ ⟨⟨fun h ↦ hkd (h ▸ hβk).symm, hβ⟩, hβk⟩⟩
  have hfilt_d : (X.erase α).filter (fun β ↦ β.d = α.d) =
      (X.filter (fun β ↦ β.d = α.d)).erase α := by
    ext β; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  have hsum_d : (∑ β ∈ X.filter (fun β ↦ β.d = α.d), β.p) + (-α.p) =
      ∑ β ∈ (X.erase α).filter (fun β ↦ β.d = α.d), β.p := by
    rw [hfilt_d,
      Finset.sum_erase_eq_sub (s := X.filter (fun β ↦ β.d = α.d)) (a := α) (f := Job.p)
        (Finset.mem_filter.mpr ⟨hα, rfl⟩)]
    ring
  refine addOp_inv_of_delta hT α.hd (fun k hkd ↦ ?_) hsum_d ?_ ?_
  · refine ⟨?_, by rw [hfilt_ne k hkd]⟩
    simp only [Finset.mem_image, Finset.mem_erase]
    exact ⟨fun ⟨β, ⟨_, hβ⟩, hβk⟩ ↦ ⟨β, hβ, hβk⟩,
      fun ⟨β, hβ, hβk⟩ ↦ ⟨β, ⟨fun h ↦ hkd (h ▸ hβk).symm, hβ⟩, hβk⟩⟩
  · intro h0
    rw [hfilt_d] at h0
    have hempty : (X.filter (fun β ↦ β.d = α.d)).erase α = ∅ := by
      by_contra hne
      obtain ⟨β, hβ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hle : β.p ≤ ∑ γ ∈ (X.filter (fun β ↦ β.d = α.d)).erase α, γ.p :=
        Finset.single_le_sum (fun γ _ ↦ γ.hp.le) hβ
      linarith [β.hp]
    simp only [Finset.mem_image, Finset.mem_erase, not_exists, not_and]
    rintro β ⟨hne, hβ⟩ hβd
    have hmem : β ∈ (X.filter (fun γ ↦ γ.d = α.d)).erase α :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hβ, hβd⟩⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty β hmem
  · intro hne
    rw [hfilt_d] at hne ⊢
    have hnonempty : ((X.filter (fun β ↦ β.d = α.d)).erase α).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hne (by rw [hempty, Finset.sum_empty])
    obtain ⟨β, hβ⟩ := hnonempty
    have hpos : 0 < ∑ γ ∈ (X.filter (fun β ↦ β.d = α.d)).erase α, γ.p :=
      lt_of_lt_of_le β.hp (Finset.single_le_sum (fun γ _ ↦ γ.hp.le) hβ)
    obtain ⟨hneβ, hβfilt⟩ := Finset.mem_erase.mp hβ
    obtain ⟨hβX, hβd⟩ := Finset.mem_filter.mp hβfilt
    exact ⟨hpos, Finset.mem_image.mpr ⟨β, Finset.mem_erase.mpr ⟨hneβ, hβX⟩, hβd⟩⟩

/-- Tentative-update feasibility check (`main.tex:562–567`): after tentatively calling
`T.addOp α.d α.p`, `insert α X` is feasible if and only if `(T.addOp α.d α.p).slackOp ≥ 0`. -/
theorem AugTree.Inv.addOp_tentative_feasible_iff {T : AugTree} {X : Finset Job} (hT : T.Inv X)
    {α : Job} (hα : α ∉ X) :
    IsFeasible (insert α X) ↔ (0 : WithTop ℝ) ≤ (T.addOp α.d α.p).slackOp :=
  (hT.addOp_insert hα).isFeasible_iff

/-- Undo protocol (`main.tex:567–569`): calling `addOp α.d (-α.p)` after a tentative
`addOp α.d α.p` restores the invariant with respect to `X`. -/
theorem AugTree.Inv.addOp_undo_inv {T : AugTree} {X : Finset Job} (hT : T.Inv X)
    {α : Job} (hα : α ∉ X) :
    ((T.addOp α.d α.p).addOp α.d (-α.p)).Inv X := by
  have hins := (hT.addOp_insert hα).addOp_erase (Finset.mem_insert_self α X)
  rwa [Finset.erase_insert hα] at hins

/-! ### 3. Variant Read-Only `admits` Operation (Appendix A, Algorithm 1 `\label{alg:admits}`) -/

/-- Read-only feasibility query `T.admits d p` (`\label{alg:admits}`, `main.tex:1545–1562`),
testing whether `p ≤ slackAt X d` by walking down a single root-to-leaf path of `T` without
modifying `T`. -/
noncomputable def AugTree.admits : AugTree → ℝ → ℝ → Bool
  | .nil, d, p => decide (p ≤ d)
  | .node ud up _ _ l r, d, p =>
    if ud < d then
      r.admits d (p + l.xVal + up)
    else if ((p + l.xVal + up : ℝ) : WithTop ℝ) ≤ min (ud : WithTop ℝ) r.yVal then
      l.admits d p
    else
      false

@[simp] theorem AugTree.admits_nil (d p : ℝ) :
    AugTree.nil.admits d p = decide (p ≤ d) := by rfl

@[simp] theorem AugTree.admits_node (ud up ux : ℝ) (uy : WithTop ℝ) (l r : AugTree) (d p : ℝ) :
    (AugTree.node ud up ux uy l r).admits d p =
      if ud < d then
        r.admits d (p + l.xVal + up)
      else if ((p + l.xVal + up : ℝ) : WithTop ℝ) ≤ min (ud : WithTop ℝ) r.yVal then
        l.admits d p
      else
        false := by rfl

private lemma gap_node_lt {ud up ux : ℝ} {uy : WithTop ℝ} {l r : AugTree} {X : Finset Job}
    (h : (AugTree.node ud up ux uy l r).Inv X) {t : ℝ} (ht : t < ud) :
    gap X t = gap (subtreeJobs l X) t := by
  have hBST := h.isBST
  have hfilt : X.filter (fun β ↦ β.d ≤ t) = (subtreeJobs l X).filter (fun β ↦ β.d ≤ t) := by
    ext β; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hβ, hβle⟩ ↦ ?_, fun ⟨hβ, hβle⟩ ↦ ⟨(mem_subtreeJobs_iff.mp hβ).1, hβle⟩⟩
    rcases inv_node_mem_cases h hβ with hβl | hβm | hβr
    · exact ⟨hβl, hβle⟩
    · linarith
    · linarith [hBST.root_lt (mem_subtreeJobs_iff.mp hβr).2]
  rw [gap_def, gap_def, workBefore_def, workBefore_def, hfilt]

private lemma gap_node_ge {ud up ux : ℝ} {uy : WithTop ℝ} {l r : AugTree} {X : Finset Job}
    (h : (AugTree.node ud up ux uy l r).Inv X) {t : ℝ} (ht : ud ≤ t) :
    gap X t = gap (subtreeJobs r X) t - l.xVal - up := by
  have hBST := h.isBST
  set Xl := subtreeJobs l X
  set Xm := X.filter (fun α ↦ α.d = ud)
  set Xr := subtreeJobs r X
  have hfilt : X.filter (fun β ↦ β.d ≤ t) = (Xl ∪ Xm) ∪ Xr.filter (fun β ↦ β.d ≤ t) := by
    ext β; simp only [Xl, Xm, Xr, Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hβ, hβle⟩ ↦ ?_, fun hβ ↦ ?_⟩
    · rcases inv_node_mem_cases h hβ with hβl | hβm | hβr
      · exact Or.inl (Or.inl hβl)
      · exact Or.inl (Or.inr ⟨hβ, hβm⟩)
      · exact Or.inr ⟨hβr, hβle⟩
    · rcases hβ with (hβl | ⟨hβ, hβm⟩) | ⟨hβr, hβle⟩
      · exact ⟨(mem_subtreeJobs_iff.mp hβl).1,
          (hBST.lt_root (mem_subtreeJobs_iff.mp hβl).2).le.trans ht⟩
      · exact ⟨hβ, hβm.le.trans ht⟩
      · exact ⟨(mem_subtreeJobs_iff.mp hβr).1, hβle⟩
  have hdisj_lm := disjoint_subtreeJobs_left_mid hBST X
  have hdisj_lmr : Disjoint (Xl ∪ Xm) (Xr.filter (fun β ↦ β.d ≤ t)) :=
    Finset.disjoint_union_left.mpr
      ⟨(disjoint_subtreeJobs_left_right hBST X).mono_right (Finset.filter_subset _ _),
       (disjoint_subtreeJobs_mid_right hBST X).mono_right (Finset.filter_subset _ _)⟩
  rw [gap_def, gap_def, workBefore_def, workBefore_def, hfilt,
    Finset.sum_union hdisj_lmr, Finset.sum_union hdisj_lm, ← work_def, ← h.left.xVal_eq,
    ← h.nodeInv.2.2.1]
  ring

private lemma slackAt_of_node_lt {ud up ux : ℝ} {uy : WithTop ℝ} {l r : AugTree} {X : Finset Job}
    (h : (AugTree.node ud up ux uy l r).Inv X) {d : ℝ} (hud : ud < d) :
    slackAt X d = slackAt (subtreeJobs r X) d - l.xVal - up := by
  have hBST := h.isBST
  set Xr := subtreeJobs r X
  refine le_antisymm ?_ ?_
  · have hle : slackAt X d + l.xVal + up ≤ slackAt Xr d := by
      rw [le_slackAt_iff]
      refine ⟨?_, fun α hαXr hαge ↦ ?_⟩
      · have h0 := slackAt_le_gap X d; rw [gap_node_ge h hud.le] at h0; linarith
      · have h0 := slackAt_le_gap_of_mem (mem_subtreeJobs_iff.mp hαXr).1 hαge
        rw [gap_node_ge h (hud.le.trans hαge)] at h0; linarith
    linarith
  · rw [le_slackAt_iff]
    refine ⟨?_, fun α hα hαge ↦ ?_⟩
    · rw [gap_node_ge h hud.le]
      exact sub_le_sub_right (sub_le_sub_right (slackAt_le_gap Xr d) l.xVal) up
    · have hαXr : α ∈ Xr := by
        rcases inv_node_mem_cases h hα with hαl | hαm | hαr
        · linarith [hBST.lt_root (mem_subtreeJobs_iff.mp hαl).2]
        · linarith
        · exact hαr
      rw [gap_node_ge h (hud.le.trans hαge)]
      exact sub_le_sub_right (sub_le_sub_right (slackAt_le_gap_of_mem hαXr hαge) l.xVal) up

private lemma le_slackAt_of_node_le {ud up ux : ℝ} {uy : WithTop ℝ} {l r : AugTree} {X : Finset Job}
    (h : (AugTree.node ud up ux uy l r).Inv X) {d : ℝ} (hud : d ≤ ud) (c : ℝ) :
    c ≤ slackAt X d ↔
      c ≤ slackAt (subtreeJobs l X) d ∧
        ((c + l.xVal + up : ℝ) : WithTop ℝ) ≤ min (ud : WithTop ℝ) r.yVal := by
  have hBST := h.isBST
  have hnode := h.nodeInv
  set Xl := subtreeJobs l X
  set Xr := subtreeJobs r X
  have hXm_ne : (X.filter (fun α ↦ α.d = ud)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hp_sum : up = ∑ α ∈ X.filter (fun α ↦ α.d = ud), α.p := hnode.2.2.1
    rw [hempty, Finset.sum_empty] at hp_sum; linarith [hnode.2.1]
  have hgap_ud : gap X ud = ud - l.xVal - up := by
    have hfilt : Xr.filter (fun β ↦ β.d ≤ ud) = ∅ := Finset.filter_eq_empty_iff.mpr fun β hβ ↦
      not_le.mpr (hBST.root_lt (mem_subtreeJobs_iff.mp hβ).2)
    rw [gap_node_ge h le_rfl, gap_def, workBefore_def, hfilt, Finset.sum_empty]
    ring
  rw [le_slackAt_iff, le_slackAt_iff, le_min_iff, WithTop.coe_le_coe, h.right.yVal_eq,
    le_slack_iff]
  constructor
  · intro ⟨hgd, hall⟩
    refine ⟨⟨?_, fun α hαXl hαge ↦ ?_⟩, ⟨?_, fun α hαXr ↦ ?_⟩⟩
    · by_cases hlt : d < ud
      · rwa [← gap_node_lt h hlt]
      · have heq : d = ud := le_antisymm hud (not_lt.mp hlt)
        subst d
        have hfilt : Xl.filter (fun β ↦ β.d ≤ ud) = Xl := Finset.filter_true_of_mem fun β hβ ↦
          (hBST.lt_root (mem_subtreeJobs_iff.mp hβ).2).le
        have hgap_Xl_ud : gap Xl ud = ud - l.xVal := by
          rw [gap_def, workBefore_def, hfilt, ← work_def, h.left.xVal_eq]
        have h0 := hgd; rw [hgap_ud] at h0; rw [hgap_Xl_ud]; linarith [hnode.2.1]
    · rw [← gap_node_lt h (hBST.lt_root (mem_subtreeJobs_iff.mp hαXl).2)]
      exact hall α (mem_subtreeJobs_iff.mp hαXl).1 hαge
    · obtain ⟨α₀, hα₀⟩ := hXm_ne
      have h0 := hall α₀ (Finset.mem_filter.mp hα₀).1 ((Finset.mem_filter.mp hα₀).2 ▸ hud)
      rw [(Finset.mem_filter.mp hα₀).2, hgap_ud] at h0; linarith
    · have hαgt : ud < α.d := hBST.root_lt (mem_subtreeJobs_iff.mp hαXr).2
      have h0 := hall α (mem_subtreeJobs_iff.mp hαXr).1 (hud.trans hαgt.le)
      rw [gap_node_ge h hαgt.le] at h0; rw [WithTop.coe_le_coe]; linarith
  · rintro ⟨⟨hgd_l, hall_l⟩, ⟨hud_le, hall_r⟩⟩
    refine ⟨?_, fun α hαX hαge ↦ ?_⟩
    · by_cases hlt : d < ud
      · rwa [gap_node_lt h hlt]
      · have heq : d = ud := le_antisymm hud (not_lt.mp hlt)
        subst d; rw [hgap_ud]; linarith
    · rcases inv_node_mem_cases h hαX with hαl | hαm | hαr
      · rw [gap_node_lt h (hBST.lt_root (mem_subtreeJobs_iff.mp hαl).2)]
        exact hall_l α hαl hαge
      · rw [hαm, hgap_ud]; linarith
      · have hαgt : ud < α.d := hBST.root_lt (mem_subtreeJobs_iff.mp hαr).2
        rw [gap_node_ge h hαgt.le]
        have h0 := WithTop.coe_le_coe.mp (hall_r α hαr); linarith

/-- **Loop Invariant and Correctness of `AugTree.admits` (Appendix A, Algorithm 1
`\label{alg:admits}`, `main.tex:1566–1605`)**: if `T.Inv X`, then for all `d, p : ℝ`,
`T.admits d p = true ↔ p ≤ slackAt X d`. -/
theorem AugTree.Inv.admits_eq_true_iff {T : AugTree} {X : Finset Job} (hT : T.Inv X) (d p : ℝ) :
    T.admits d p = true ↔ p ≤ slackAt X d := by
  induction T generalizing X p with
  | nil =>
    rw [AugTree.inv_nil_iff.mp hT, AugTree.admits_nil, slackAt_empty, decide_eq_true_eq]
  | node ud up ux uy l r ihl ihr =>
    rw [AugTree.admits_node]
    by_cases hlt : ud < d
    · simp only [hlt, ↓reduceIte]
      rw [ihr hT.right (p + l.xVal + up), slackAt_of_node_lt hT hlt]
      constructor <;> intro h <;> linarith
    · simp only [hlt, ↓reduceIte]
      have hiff := le_slackAt_of_node_le hT (not_lt.mp hlt) p
      by_cases hle : ((p + l.xVal + up : ℝ) : WithTop ℝ) ≤ min (ud : WithTop ℝ) r.yVal
      · simp only [hle, ↓reduceIte, ihl hT.left p]; tauto
      · simp only [hle, ↓reduceIte, Bool.false_eq_true, false_iff]
        exact fun hp ↦ hle (hiff.mp hp).2

/-- Job admission equivalence (`main.tex:1522–1524`, Lemma `\ref{lem:feasibleToAdd}`): if `T.Inv X`,
`IsFeasible X`, and `α.id ∉ ids X`, then `T.admits α.d α.p = true ↔ IsFeasible (insert α X)`. -/
theorem AugTree.Inv.admits_job_iff {T : AugTree} {X : Finset Job} (hT : T.Inv X)
    (hFeas : IsFeasible X) {α : Job} (hid : α.id ∉ ids X) :
    T.admits α.d α.p = true ↔ IsFeasible (insert α X) :=
  (hT.admits_eq_true_iff α.d α.p).trans (feasibleToAdd hFeas hid).symm

/-- Auxiliary accumulator for Moore's greedy scan implemented with `T.admits` and `T.addOp`
(`main.tex:1518–1528`). -/
noncomputable def greedyWithTreeAux (X : Finset Job) (T : AugTree) :
    List Job → Finset Job × AugTree
  | [] => (X, T)
  | α :: σ =>
    if T.admits α.d α.p then
      greedyWithTreeAux (insert α X) (T.addOp α.d α.p) σ
    else
      greedyWithTreeAux X T σ

@[simp] theorem greedyWithTreeAux_nil (X : Finset Job) (T : AugTree) :
    greedyWithTreeAux X T [] = (X, T) := by rfl

@[simp] theorem greedyWithTreeAux_cons (X : Finset Job) (T : AugTree) (α : Job) (σ : List Job) :
    greedyWithTreeAux X T (α :: σ) =
      if T.admits α.d α.p then
        greedyWithTreeAux (insert α X) (T.addOp α.d α.p) σ
      else
        greedyWithTreeAux X T σ := by rfl

/-- Execution of Moore's greedy scan starting from `(∅, .nil)` using `T.admits` for feasibility
queries and `T.addOp` for updates (`main.tex:1518–1528`). -/
noncomputable def greedyWithTree (σ : List Job) : Finset Job × AugTree :=
  greedyWithTreeAux ∅ .nil σ

/-- Definitional formula for `greedyWithTree`. -/
theorem greedyWithTree_def (σ : List Job) :
    greedyWithTree σ = greedyWithTreeAux ∅ .nil σ := by rfl

private lemma greedyWithTreeAux_eq {X : Finset Job} {T : AugTree} {σ : List Job}
    (hT : T.Inv X) (hFeas : IsFeasible X)
    (hnodup : σ.Nodup) (hids : (σ.map Job.id).Nodup)
    (hfresh : ∀ β ∈ σ, β.id ∉ ids X) :
    greedyWithTreeAux X T σ = (greedySeqAux X σ, (greedyWithTreeAux X T σ).2) ∧
      (greedyWithTreeAux X T σ).2.Inv (greedySeqAux X σ) := by
  induction σ generalizing X T with
  | nil => simp [hT]
  | cons α τ ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.map_cons, List.nodup_cons] at hids
    have hα_fresh : α.id ∉ ids X := hfresh α List.mem_cons_self
    have hfresh_τ : ∀ β ∈ τ, β.id ∉ ids X := fun β hβ ↦ hfresh β (List.mem_cons_of_mem α hβ)
    have hadm : T.admits α.d α.p = true ↔ IsFeasible (insert α X) :=
      hT.admits_job_iff hFeas hα_fresh
    rw [greedyWithTreeAux_cons, greedySeqAux_cons]
    by_cases h1 : T.admits α.d α.p = true
    · have h2 : IsFeasible (insert α X) := hadm.mp h1
      simp only [h1, ↓reduceIte, h2]
      refine ih (hT.addOp_insert (notMem_of_id_notMem_ids hα_fresh)) h2 hnodup.2 hids.2 ?_
      intro β hβ hmem
      rcases Finset.mem_insert.mp (ids_insert α X ▸ hmem) with heq | hmemX
      · exact hids.1 (List.mem_map.mpr ⟨β, hβ, heq⟩)
      · exact hfresh_τ β hβ hmemX
    · have h2 : ¬ IsFeasible (insert α X) := fun hF ↦ h1 (hadm.mpr hF)
      simp only [h1, ↓reduceIte, h2]
      exact ih hT hFeas hnodup.2 hids.2 hfresh_τ

/-- **Equivalence of Tree-Guided Greedy Scan (`main.tex:1518–1528`)**: on any duplicate-free job
list `σ` with pairwise distinct job identifiers, `greedyWithTree σ` computes `greedySeq σ`
together with an augmented BST satisfying `Inv (greedySeq σ)`. -/
theorem greedyWithTree_eq {σ : List Job} (hnodup : σ.Nodup) (hids : (σ.map Job.id).Nodup) :
    greedyWithTree σ = (greedySeq σ, (greedyWithTree σ).2) ∧
      (greedyWithTree σ).2.Inv (greedySeq σ) := by
  rw [greedyWithTree_def, greedySeq_def]
  exact greedyWithTreeAux_eq (AugTree.inv_nil_iff.mpr rfl) isFeasible_empty hnodup hids
    (fun _ _ ↦ by simp)

/-! ### 4. Concrete Non-Vacuity Verification on the 3-Job Figure 1 Instance -/

/-- Job `\alpha` of Figure 1 (`main.tex:1198`): `(\alpha.p, \alpha.d) = (4, 3)`. -/
def fig1JobAlpha : Job := ⟨1, 3, 4, by norm_num, by norm_num⟩

/-- Job `\beta` of Figure 1 (`main.tex:1199`): `(\beta.p, \beta.d) = (1, 5)`. -/
def fig1JobBeta : Job := ⟨2, 5, 1, by norm_num, by norm_num⟩

/-- Job `\gamma` of Figure 1 (`main.tex:1200`): `(\gamma.p, \gamma.d) = (1, 7)`. -/
def fig1JobGamma : Job := ⟨3, 7, 1, by norm_num, by norm_num⟩

/-- Balanced augmented BST on all three Figure 1 jobs `\{(4,3), (1,5), (1,7)\}`
(`main.tex:1198–1200`). -/
def fig1Tree : AugTree :=
  AugTree.mkNode 5 1 (AugTree.mkNode 3 4 .nil .nil) (AugTree.mkNode 7 1 .nil .nil)

/-- Augmented BST built via `addOp` on the feasible 2-job subset `\{(1,5), (1,7)\}` of Figure 1. -/
noncomputable def fig1FeasTree : AugTree :=
  (AugTree.nil.addOp 5 1).addOp 7 1

private lemma fig1FeasTree_eq :
    fig1FeasTree = AugTree.mkNode 5 1 .nil (AugTree.mkNode 7 1 .nil .nil) := by
  unfold fig1FeasTree
  rw [AugTree.addOp_nil, ite_eq_right (by norm_num), AugTree.mkNode_def,
    AugTree.addOp_node, ite_eq_right (by norm_num), ite_eq_left (by norm_num),
    AugTree.addOp_nil, ite_eq_right (by norm_num)]

private lemma fig1Tree_eq_addOp :
    ((AugTree.nil.addOp 5 1).addOp 3 4).addOp 7 1 = fig1Tree := by
  rw [AugTree.addOp_nil, ite_eq_right (by norm_num), AugTree.mkNode_def,
    AugTree.addOp_node, ite_eq_left (by norm_num), AugTree.addOp_nil, ite_eq_right (by norm_num),
    AugTree.mkNode_def, AugTree.addOp_node, ite_eq_right (by norm_num), ite_eq_left (by norm_num),
    AugTree.addOp_nil, ite_eq_right (by norm_num), fig1Tree, AugTree.mkNode_def]

/-- `fig1Tree` satisfies `AugTree.Inv` for `{fig1JobAlpha, fig1JobBeta, fig1JobGamma}`. -/
theorem fig1Tree_inv :
    fig1Tree.Inv {fig1JobAlpha, fig1JobBeta, fig1JobGamma} := by
  have h1 := (AugTree.inv_nil_iff.mpr rfl).addOp_insert (by simp : fig1JobBeta ∉ (∅ : Finset Job))
  have h2 := h1.addOp_insert
    (by simp [fig1JobAlpha, fig1JobBeta] : fig1JobAlpha ∉ ({fig1JobBeta} : Finset Job))
  have h3 := h2.addOp_insert (by
    simp [fig1JobAlpha, fig1JobBeta, fig1JobGamma] :
      fig1JobGamma ∉ ({fig1JobAlpha, fig1JobBeta} : Finset Job))
  have hset : insert fig1JobGamma (insert fig1JobAlpha (insert fig1JobBeta (∅ : Finset Job))) =
      {fig1JobAlpha, fig1JobBeta, fig1JobGamma} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]; tauto
  rw [hset] at h3
  have h3' : (((AugTree.nil.addOp 5 1).addOp 3 4).addOp 7 1).Inv
      {fig1JobAlpha, fig1JobBeta, fig1JobGamma} := h3
  rwa [fig1Tree_eq_addOp] at h3'

/-- `fig1Tree.slackOp` equals `(-1 : ℝ)`, matching the `-1` gap at deadline `3` in Figure 1
(`main.tex:1204–1206`). -/
theorem fig1Tree_slackOp : fig1Tree.slackOp = ((-1 : ℝ) : WithTop ℝ) := by
  simp only [fig1Tree, AugTree.slackOp_def, AugTree.yVal_mkNode, AugTree.yVal_nil,
    AugTree.xVal_nil, AugTree.xVal_mkNode]
  have h4 : (min ((3 : ℝ) : WithTop ℝ) (⊤ : WithTop ℝ)).map (· - 0 - 4) =
      ((-1 : ℝ) : WithTop ℝ) := by
    rw [min_top_right, WithTop.map_coe, WithTop.coe_eq_coe]; norm_num
  have h5 : (min ((7 : ℝ) : WithTop ℝ) (⊤ : WithTop ℝ)).map (· - 0 - 1) =
      ((6 : ℝ) : WithTop ℝ) := by
    rw [min_top_right, WithTop.map_coe, WithTop.coe_eq_coe]; norm_num
  have h3 : (min ((5 : ℝ) : WithTop ℝ) ((6 : ℝ) : WithTop ℝ)).map
      (· - (4 + 0 + 0) - 1) = ((0 : ℝ) : WithTop ℝ) := by
    rw [← WithTop.coe_min, WithTop.map_coe, WithTop.coe_eq_coe]; norm_num
  rw [h4, h5, min_top_left, min_top_left, h3, ← WithTop.coe_min, WithTop.coe_eq_coe]; norm_num

/-- `fig1FeasTree` satisfies `AugTree.Inv` for `{fig1JobBeta, fig1JobGamma}`. -/
theorem fig1FeasTree_inv :
    fig1FeasTree.Inv {fig1JobBeta, fig1JobGamma} := by
  have h1 := (AugTree.inv_nil_iff.mpr rfl).addOp_insert (by simp : fig1JobBeta ∉ (∅ : Finset Job))
  have h2 := h1.addOp_insert
    (by simp [fig1JobBeta, fig1JobGamma] : fig1JobGamma ∉ ({fig1JobBeta} : Finset Job))
  have hset : insert fig1JobGamma (insert fig1JobBeta (∅ : Finset Job)) =
      {fig1JobBeta, fig1JobGamma} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]; tauto
  rw [hset] at h2
  simpa [fig1FeasTree, fig1JobBeta, fig1JobGamma] using h2

private lemma fig1_right_yVal :
    (min ((7 : ℝ) : WithTop ℝ) (⊤ : WithTop ℝ)).map (· - 0 - 1) = ((6 : ℝ) : WithTop ℝ) := by
  rw [min_top_right, WithTop.map_coe, WithTop.coe_eq_coe]; norm_num

private lemma fig1_cond_le :
    ((4 + 0 + 1 : ℝ) : WithTop ℝ) ≤ min ((5 : ℝ) : WithTop ℝ) ((6 : ℝ) : WithTop ℝ) := by
  rw [← WithTop.coe_min, WithTop.coe_le_coe]; norm_num

/-- `fig1FeasTree.slackOp` equals `(4 : ℝ)`, confirming feasibility of `{(1,5), (1,7)}`. -/
theorem fig1FeasTree_slackOp : fig1FeasTree.slackOp = ((4 : ℝ) : WithTop ℝ) := by
  rw [fig1FeasTree_eq]
  simp only [AugTree.slackOp_def, AugTree.yVal_mkNode, AugTree.yVal_nil, AugTree.xVal_nil]
  have h3 : (min ((5 : ℝ) : WithTop ℝ) ((6 : ℝ) : WithTop ℝ)).map (· - 0 - 1) =
      ((4 : ℝ) : WithTop ℝ) := by
    rw [← WithTop.coe_min, WithTop.map_coe, WithTop.coe_eq_coe]; norm_num
  rw [fig1_right_yVal, min_top_left, min_top_left, h3]

/-- `fig1FeasTree.admits` rejects `fig1JobAlpha = (4, 3)` (`false`), matching Figure 1. -/
theorem fig1FeasTree_admits_alpha :
    fig1FeasTree.admits fig1JobAlpha.d fig1JobAlpha.p = false := by
  rw [fig1FeasTree_eq]
  simp only [fig1JobAlpha, AugTree.mkNode_def, AugTree.admits_node, AugTree.admits_nil,
    AugTree.xVal_nil, AugTree.yVal_node, AugTree.yVal_nil]
  rw [ite_eq_right (by norm_num), fig1_right_yVal, min_top_left, ite_eq_left fig1_cond_le,
    decide_eq_false_iff_not]
  norm_num

/-- `fig1FeasTree.admits` accepts a job with `(p, d) = (4, 4)` (`true`). -/
theorem fig1FeasTree_admits_slack4 :
    fig1FeasTree.admits 4 4 = true := by
  rw [fig1FeasTree_eq]
  simp only [AugTree.mkNode_def, AugTree.admits_node, AugTree.admits_nil,
    AugTree.xVal_nil, AugTree.yVal_node, AugTree.yVal_nil]
  rw [ite_eq_right (by norm_num), fig1_right_yVal, min_top_left, ite_eq_left fig1_cond_le,
    decide_eq_true_eq]

end Papers.arxiv_2607_16347
