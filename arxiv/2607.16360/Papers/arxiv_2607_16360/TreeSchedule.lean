module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Günlü, "EML-AirComp: Layered
   Over-the-Air Computation from a Single Nomographic Gate", arXiv:2607.16360 (v1),
   https://arxiv.org/abs/2607.16360v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2607_16360.SingleGate

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval

/-!
# Explicit EML Trees and Layered AirComp Schedules

This module formalizes Section 3 of Onur Günlü, *"EML-AirComp: Layered
Over-the-Air Computation from a Single Nomographic Gate"* (`arXiv:2607.16360v1`,
`main_v3.tex`), verified under standard Lean axioms.

It develops:
1. Finite binary EML computation trees `EMLTree`, node occurrences `EMLNode`, leaf and internal
   node classifications `EMLLeaf` and `EMLInternalNode`, child maps `leftChild` and `rightChild`,
   tree and node evaluation `eval` and `nodeEval`, gate count `gateCount` ($W(T)$), dependency
   depth `depth` ($\mathrm{depth}(T)$), and node height `nodeHeight`.
2. Real-admissibility `IsRealAdmissible` of an EML tree on a domain $D \subseteq \mathbb{R}^K$,
   continuity of all node functions on $D$, and compactness of all node value ranges on compact $D$.
3. Admissible topological evaluation orders `IsAdmissibleOrder`, canonical postorder traversal
   `postorder`, sequential schedule execution `runSchedule`, and the tree compiler bounds
   `prop_compiler` covering exact evaluation in $W(T) = |\mathcal{V}_{\mathrm{int}}(T)|$ gate
   invocations, critical-path latency $\mathrm{depth}(T)$, and node-wise AWGN and coherent
   flat-fading peak-power sufficiency conditions.
4. Parallel schedule feasibility `HasParallelSchedule`, layer gate counts `layerGateCount`
   ($W_\ell$), minimum parallel scheduling latency `minScheduleLatency` ($D_P^\star(T)$), the
   two-sided resource-latency bounds `rem_parallelism_latency`, and the exact specializations
   $D_1^\star(T) = W(T)$ and $D_P^\star(T) = \mathrm{depth}(T)$ for $P \ge \max_\ell W_\ell$.

## Main declarations

- `Papers.arxiv_2607_16360.EMLTree`, `Papers.arxiv_2607_16360.EMLNode`,
  `Papers.arxiv_2607_16360.EMLLeaf`, `Papers.arxiv_2607_16360.EMLInternalNode`,
  `Papers.arxiv_2607_16360.leftChild`, `Papers.arxiv_2607_16360.rightChild`,
  `Papers.arxiv_2607_16360.subtree_leftChild`, `Papers.arxiv_2607_16360.subtree_rightChild`,
  `Papers.arxiv_2607_16360.subtree_leaf_eq`: EML tree syntax, node occurrences, and child maps.
- `Papers.arxiv_2607_16360.eval`, `Papers.arxiv_2607_16360.nodeEval`,
  `Papers.arxiv_2607_16360.nodeEval_def`, `Papers.arxiv_2607_16360.gateCount`,
  `Papers.arxiv_2607_16360.depth`, `Papers.arxiv_2607_16360.nodeHeight`,
  `Papers.arxiv_2607_16360.card_internalNode_eq_gateCount`,
  `Papers.arxiv_2607_16360.depth_le_gateCount`: tree evaluation, gate count, and depth.
- `Papers.arxiv_2607_16360.IsRealAdmissible`,
  `Papers.arxiv_2607_16360.isRealAdmissible_def`,
  `Papers.arxiv_2607_16360.isRealAdmissible_iff`,
  `Papers.arxiv_2607_16360.isRealAdmissible_gate_iff`,
  `Papers.arxiv_2607_16360.continuousOn_nodeEval`,
  `Papers.arxiv_2607_16360.isCompact_image_nodeEval`: real-admissibility and compact node ranges.
- `Papers.arxiv_2607_16360.IsAdmissibleOrder`,
  `Papers.arxiv_2607_16360.isAdmissibleOrder_def`,
  `Papers.arxiv_2607_16360.isAdmissibleOrder_iff`,
  `Papers.arxiv_2607_16360.postorder`,
  `Papers.arxiv_2607_16360.isAdmissibleOrder_postorder`,
  `Papers.arxiv_2607_16360.length_eq_gateCount_of_isAdmissibleOrder`,
  `Papers.arxiv_2607_16360.runSchedule`,
  `Papers.arxiv_2607_16360.runSchedule_eq_of_isAdmissibleOrder`,
  `Papers.arxiv_2607_16360.prop_compiler_awgn`,
  `Papers.arxiv_2607_16360.prop_compiler_fading`,
  `Papers.arxiv_2607_16360.prop_compiler`: admissible orders and compiler peak-power bounds.
- `Papers.arxiv_2607_16360.layerGateCount`,
  `Papers.arxiv_2607_16360.sum_layerGateCount_eq_gateCount`,
  `Papers.arxiv_2607_16360.one_le_layerGateCount`,
  `Papers.arxiv_2607_16360.HasParallelSchedule`,
  `Papers.arxiv_2607_16360.hasParallelSchedule_def`,
  `Papers.arxiv_2607_16360.hasParallelSchedule_iff`,
  `Papers.arxiv_2607_16360.minScheduleLatency`,
  `Papers.arxiv_2607_16360.rem_parallelism_latency`,
  `Papers.arxiv_2607_16360.minScheduleLatency_one`,
  `Papers.arxiv_2607_16360.minScheduleLatency_of_ge_max_layer`:
  parallel scheduling latency bounds.

## Source correspondence

`main_v3.tex`:
- `\label{sec:trees}` (Definition 1): `EMLTree`, `EMLNode`, `EMLLeaf`, `EMLInternalNode`,
  `leftChild`, `rightChild`, `eval`, `nodeEval`, `gateCount`, `depth`, `nodeHeight`,
  `card_internalNode_eq_gateCount`, `depth_le_gateCount`.
- `\label{sec:trees}` (Definition 2 & `\eqref{eq:node_intervals}`): `IsRealAdmissible`,
  `continuousOn_nodeEval`, `isCompact_image_nodeEval`.
- `\label{prop:compiler}` (`\eqref{eq:tree_awgn_A}`, `\eqref{eq:tree_fading_A}`):
  `IsAdmissibleOrder`, `postorder`, `isAdmissibleOrder_postorder`,
  `length_eq_gateCount_of_isAdmissibleOrder`, `runSchedule`,
  `runSchedule_eq_of_isAdmissibleOrder`, `prop_compiler_awgn`, `prop_compiler_fading`,
  `prop_compiler`.
- `\label{rem:parallelism_latency}` (`\eqref{eq:scheduling_bounds}`): `layerGateCount`,
  `sum_layerGateCount_eq_gateCount`, `one_le_layerGateCount`, `HasParallelSchedule`,
  `minScheduleLatency`, `rem_parallelism_latency`, `minScheduleLatency_one`,
  `minScheduleLatency_of_ge_max_layer`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_16360

/-! ### EML computation trees and node occurrences -/

/-- Finite binary EML computation tree over $K$ input variables $s = (s_1, \ldots, s_K)$,
whose leaves are either input variables $s_k$ or the constant $1$, and whose internal nodes are
two-input EML gates. -/
inductive EMLTree (K : ℕ) : Type
  | input (k : Fin K)
  | one
  | gate (left right : EMLTree K)
  deriving DecidableEq

/-- Default constant-$1$ EML computation tree. -/
instance instInhabitedEMLTree {K : ℕ} : Inhabited (EMLTree K) := ⟨.one⟩

/-- Concrete node occurrence in an EML computation tree $T$, indexed by the path from the root
$\rho$ of $T$. -/
inductive EMLNode {K : ℕ} : EMLTree K → Type
  | root {T : EMLTree K} : EMLNode T
  | left {L R : EMLTree K} (p : EMLNode L) : EMLNode (.gate L R)
  | right {L R : EMLTree K} (p : EMLNode R) : EMLNode (.gate L R)
  deriving DecidableEq

/-- Default root node occurrence of an EML tree. -/
instance instInhabitedEMLNode {K : ℕ} (T : EMLTree K) : Inhabited (EMLNode T) := ⟨.root⟩

/-- Input leaves have a unique node occurrence (the root). -/
instance instUniqueEMLNodeInput {K : ℕ} (k : Fin K) : Unique (EMLNode (.input k)) where
  default := .root
  uniq
    | .root => rfl

/-- Constant-$1$ leaves have a unique node occurrence (the root). -/
instance instUniqueEMLNodeOne {K : ℕ} : Unique (EMLNode (.one : EMLTree K)) where
  default := .root
  uniq
    | .root => rfl

/-- Decomposition equivalence `EMLNode (.gate L R) ≃ Unit ⊕ EMLNode L ⊕ EMLNode R` separating the
root gate from the left and right subtrees. -/
def nodeGateEquiv {K : ℕ} (L R : EMLTree K) :
    EMLNode (.gate L R) ≃ Unit ⊕ EMLNode L ⊕ EMLNode R where
  toFun
    | .root => Sum.inl ()
    | .left p => Sum.inr (Sum.inl p)
    | .right p => Sum.inr (Sum.inr p)
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl p) => .left p
    | Sum.inr (Sum.inr p) => .right p
  left_inv
    | .root => rfl
    | .left _ => rfl
    | .right _ => rfl
  right_inv
    | Sum.inl () => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl

/-- Finite enumeration of all node occurrences in an EML tree $T$. -/
instance instFintypeEMLNode {K : ℕ} : (T : EMLTree K) → Fintype (EMLNode T)
  | .input _ => Fintype.ofEquiv Unit
      { toFun := fun _ ↦ .root, invFun := fun _ ↦ (),
        left_inv := fun () ↦ rfl, right_inv := fun .root ↦ rfl }
  | .one => Fintype.ofEquiv Unit
      { toFun := fun _ ↦ .root, invFun := fun _ ↦ (),
        left_inv := fun () ↦ rfl, right_inv := fun .root ↦ rfl }
  | .gate L R =>
      @Fintype.ofEquiv (EMLNode (.gate L R)) (Unit ⊕ EMLNode L ⊕ EMLNode R)
        (@instFintypeSum Unit (EMLNode L ⊕ EMLNode R) inferInstance
          (@instFintypeSum (EMLNode L) (EMLNode R)
            (instFintypeEMLNode L) (instFintypeEMLNode R)))
        (nodeGateEquiv L R).symm

/-- Subtree rooted at node occurrence $p$ in $T$. -/
def EMLNode.subtree {K : ℕ} : {T : EMLTree K} → EMLNode T → EMLTree K
  | T, .root => T
  | _, .left p => p.subtree
  | _, .right p => p.subtree

@[simp]
theorem subtree_root {K : ℕ} (T : EMLTree K) : (.root : EMLNode T).subtree = T := rfl

@[simp]
theorem subtree_left {K : ℕ} {L R : EMLTree K} (p : EMLNode L) :
    (.left p : EMLNode (.gate L R)).subtree = p.subtree := rfl

@[simp]
theorem subtree_right {K : ℕ} {L R : EMLTree K} (p : EMLNode R) :
    (.right p : EMLNode (.gate L R)).subtree = p.subtree := rfl

/-- Boolean predicate testing whether a node occurrence is an internal EML gate node. -/
def EMLNode.isInternal {K : ℕ} : {T : EMLTree K} → EMLNode T → Bool
  | .input _, .root => false
  | .one, .root => false
  | .gate _ _, .root => true
  | _, .left p => p.isInternal
  | _, .right p => p.isInternal

@[simp] theorem isInternal_root_input {K : ℕ} (k : Fin K) :
    (.root : EMLNode (.input k)).isInternal = false := rfl
@[simp] theorem isInternal_root_one {K : ℕ} :
    (.root : EMLNode (.one : EMLTree K)).isInternal = false := rfl
@[simp] theorem isInternal_root_gate {K : ℕ} (L R : EMLTree K) :
    (.root : EMLNode (.gate L R)).isInternal = true := rfl
@[simp] theorem isInternal_left {K : ℕ} {L R : EMLTree K} (p : EMLNode L) :
    (.left p : EMLNode (.gate L R)).isInternal = p.isInternal := rfl
@[simp] theorem isInternal_right {K : ℕ} {L R : EMLTree K} (p : EMLNode R) :
    (.right p : EMLNode (.gate L R)).isInternal = p.isInternal := rfl

/-- Boolean predicate testing whether a node occurrence is a leaf (input variable or constant
$1$). -/
def EMLNode.isLeaf {K : ℕ} {T : EMLTree K} (p : EMLNode T) : Bool := !p.isInternal

theorem isLeaf_eq_not_isInternal {K : ℕ} {T : EMLTree K} (p : EMLNode T) :
    p.isLeaf = !p.isInternal := rfl
@[simp] theorem isLeaf_root_input {K : ℕ} (k : Fin K) :
    (.root : EMLNode (.input k)).isLeaf = true := rfl
@[simp] theorem isLeaf_root_one {K : ℕ} :
    (.root : EMLNode (.one : EMLTree K)).isLeaf = true := rfl
@[simp] theorem isLeaf_root_gate {K : ℕ} (L R : EMLTree K) :
    (.root : EMLNode (.gate L R)).isLeaf = false := rfl
@[simp] theorem isLeaf_left {K : ℕ} {L R : EMLTree K} (p : EMLNode L) :
    (.left p : EMLNode (.gate L R)).isLeaf = p.isLeaf := rfl
@[simp] theorem isLeaf_right {K : ℕ} {L R : EMLTree K} (p : EMLNode R) :
    (.right p : EMLNode (.gate L R)).isLeaf = p.isLeaf := rfl

theorem not_isInternal_iff_isLeaf {K : ℕ} {T : EMLTree K} (p : EMLNode T) :
    p.isInternal = false ↔ p.isLeaf = true := by
  cases hp : p.isInternal <;> simp [EMLNode.isLeaf, hp]

theorem not_isLeaf_iff_isInternal {K : ℕ} {T : EMLTree K} (p : EMLNode T) :
    p.isLeaf = false ↔ p.isInternal = true := by
  cases hp : p.isInternal <;> simp [EMLNode.isLeaf, hp]

/-- The finite set $\mathcal{V}_{\mathrm{leaf}}(T)$ of leaf occurrences of $T$. -/
abbrev EMLLeaf {K : ℕ} (T : EMLTree K) : Type :=
  { p : EMLNode T // p.isLeaf }

/-- The finite set $\mathcal{V}_{\mathrm{int}}(T)$ of internal gate occurrences of $T$. -/
abbrev EMLInternalNode {K : ℕ} (T : EMLTree K) : Type :=
  { p : EMLNode T // p.isInternal }

/-- Decomposition equivalence
`EMLInternalNode (.gate L R) ≃ Unit ⊕ EMLInternalNode L ⊕ EMLInternalNode R`
on internal gate nodes. -/
def internalNodeGateEquiv {K : ℕ} (L R : EMLTree K) :
    EMLInternalNode (.gate L R) ≃ Unit ⊕ EMLInternalNode L ⊕ EMLInternalNode R where
  toFun
    | ⟨.root, _⟩ => Sum.inl ()
    | ⟨.left p, hp⟩ => Sum.inr (Sum.inl ⟨p, hp⟩)
    | ⟨.right p, hp⟩ => Sum.inr (Sum.inr ⟨p, hp⟩)
  invFun
    | Sum.inl () => ⟨.root, rfl⟩
    | Sum.inr (Sum.inl ⟨p, hp⟩) => ⟨.left p, hp⟩
    | Sum.inr (Sum.inr ⟨p, hp⟩) => ⟨.right p, hp⟩
  left_inv
    | ⟨.root, _⟩ => rfl
    | ⟨.left _, _⟩ => rfl
    | ⟨.right _, _⟩ => rfl
  right_inv
    | Sum.inl () => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl

/-- Left child $\ell(q)$ of an internal node $q \in \mathcal{V}_{\mathrm{int}}(T)$. -/
def leftChild {K : ℕ} : {T : EMLTree K} → EMLInternalNode T → EMLNode T
  | .input _, ⟨.root, h⟩ => absurd h Bool.false_ne_true
  | .one, ⟨.root, h⟩ => absurd h Bool.false_ne_true
  | .gate _ _, ⟨.root, _⟩ => .left .root
  | .gate _ _, ⟨.left p, h⟩ => .left (leftChild ⟨p, h⟩)
  | .gate _ _, ⟨.right p, h⟩ => .right (leftChild ⟨p, h⟩)

/-- Right child $r(q)$ of an internal node $q \in \mathcal{V}_{\mathrm{int}}(T)$. -/
def rightChild {K : ℕ} : {T : EMLTree K} → EMLInternalNode T → EMLNode T
  | .input _, ⟨.root, h⟩ => absurd h Bool.false_ne_true
  | .one, ⟨.root, h⟩ => absurd h Bool.false_ne_true
  | .gate _ _, ⟨.root, _⟩ => .right .root
  | .gate _ _, ⟨.left p, h⟩ => .left (rightChild ⟨p, h⟩)
  | .gate _ _, ⟨.right p, h⟩ => .right (rightChild ⟨p, h⟩)

@[simp]
theorem leftChild_root {K : ℕ} (L R : EMLTree K) :
    leftChild (⟨.root, rfl⟩ : EMLInternalNode (.gate L R)) = .left .root := rfl

@[simp]
theorem leftChild_left {K : ℕ} {L R : EMLTree K} (p : EMLNode L) (hp : p.isInternal) :
    leftChild (⟨.left p, hp⟩ : EMLInternalNode (.gate L R)) = .left (leftChild ⟨p, hp⟩) := rfl

@[simp]
theorem leftChild_right {K : ℕ} {L R : EMLTree K} (p : EMLNode R) (hp : p.isInternal) :
    leftChild (⟨.right p, hp⟩ : EMLInternalNode (.gate L R)) = .right (leftChild ⟨p, hp⟩) := rfl

@[simp]
theorem rightChild_root {K : ℕ} (L R : EMLTree K) :
    rightChild (⟨.root, rfl⟩ : EMLInternalNode (.gate L R)) = .right .root := rfl

@[simp]
theorem rightChild_left {K : ℕ} {L R : EMLTree K} (p : EMLNode L) (hp : p.isInternal) :
    rightChild (⟨.left p, hp⟩ : EMLInternalNode (.gate L R)) = .left (rightChild ⟨p, hp⟩) := rfl

@[simp]
theorem rightChild_right {K : ℕ} {L R : EMLTree K} (p : EMLNode R) (hp : p.isInternal) :
    rightChild (⟨.right p, hp⟩ : EMLInternalNode (.gate L R)) = .right (rightChild ⟨p, hp⟩) := rfl

/-- The subtree at any internal node decomposes as the gate of its left and right child
subtrees. -/
theorem subtree_internal {K : ℕ} : {T : EMLTree K} → (q : EMLInternalNode T) →
    q.1.subtree = .gate (leftChild q).subtree (rightChild q).subtree
  | .input _, ⟨.root, h⟩ => absurd h Bool.false_ne_true
  | .one, ⟨.root, h⟩ => absurd h Bool.false_ne_true
  | .gate _ _, ⟨.root, _⟩ => rfl
  | .gate _ _, ⟨.left p, h⟩ => subtree_internal ⟨p, h⟩
  | .gate _ _, ⟨.right p, h⟩ => subtree_internal ⟨p, h⟩

/-- If the subtree at an internal node $q$ is `.gate L R`, then the subtree of `leftChild q`
is `L`. -/
theorem subtree_leftChild {K : ℕ} {T : EMLTree K} (q : EMLInternalNode T)
    {L R : EMLTree K} (h : q.1.subtree = .gate L R) :
    (leftChild q).subtree = L := by
  rw [subtree_internal] at h
  exact (EMLTree.gate.inj h).1

/-- If the subtree at an internal node $q$ is `.gate L R`, then the subtree of `rightChild q`
is `R`. -/
theorem subtree_rightChild {K : ℕ} {T : EMLTree K} (q : EMLInternalNode T)
    {L R : EMLTree K} (h : q.1.subtree = .gate L R) :
    (rightChild q).subtree = R := by
  rw [subtree_internal] at h
  exact (EMLTree.gate.inj h).2

/-- The left and right children of any internal node are distinct node occurrences. -/
theorem leftChild_ne_rightChild {K : ℕ} : {T : EMLTree K} → (q : EMLInternalNode T) →
    leftChild q ≠ rightChild q
  | .input _, ⟨.root, h⟩ => absurd h Bool.false_ne_true
  | .one, ⟨.root, h⟩ => absurd h Bool.false_ne_true
  | .gate _ _, ⟨.root, _⟩ => by simp
  | .gate _ _, ⟨.left p, h⟩ => fun heq ↦ leftChild_ne_rightChild ⟨p, h⟩ (EMLNode.left.inj heq)
  | .gate _ _, ⟨.right p, h⟩ => fun heq ↦ leftChild_ne_rightChild ⟨p, h⟩ (EMLNode.right.inj heq)

/-- Every leaf occurrence $i \in \mathcal{V}_{\mathrm{leaf}}(T)$ has subtree either an input
variable `.input k` or the constant `.one`. -/
theorem subtree_leaf_eq {K : ℕ} : {T : EMLTree K} → (i : EMLLeaf T) →
    (∃ k : Fin K, i.1.subtree = .input k) ∨ i.1.subtree = .one
  | .input k, ⟨.root, _⟩ => Or.inl ⟨k, rfl⟩
  | .one, ⟨.root, _⟩ => Or.inr rfl
  | .gate _ _, ⟨.root, h⟩ => absurd h Bool.false_ne_true
  | .gate _ _, ⟨.left p, h⟩ => subtree_leaf_eq ⟨p, h⟩
  | .gate _ _, ⟨.right p, h⟩ => subtree_leaf_eq ⟨p, h⟩

/-! ### Tree evaluation, gate count, depth, and node height -/

/-- Recursive evaluation $F_T(s)$ of an EML computation tree $T$ on input $s \in \mathbb{R}^K$. -/
def eval {K : ℕ} : EMLTree K → (Fin K → ℝ) → ℝ
  | .input k, s => s k
  | .one, _ => 1
  | .gate L R, s => eml (eval L s) (eval R s)

@[simp] theorem eval_input {K : ℕ} (k : Fin K) (s : Fin K → ℝ) :
    eval (.input k) s = s k := rfl
@[simp] theorem eval_one {K : ℕ} (s : Fin K → ℝ) :
    eval (.one : EMLTree K) s = 1 := rfl
@[simp] theorem eval_gate {K : ℕ} (L R : EMLTree K) (s : Fin K → ℝ) :
    eval (.gate L R) s = eml (eval L s) (eval R s) := rfl

/-- Value $F_p(s) = F_{\mathrm{subtree}(p)}(s)$ computed at node occurrence $p$ of $T$. -/
def nodeEval {K : ℕ} {T : EMLTree K} (p : EMLNode T) (s : Fin K → ℝ) : ℝ :=
  eval p.subtree s

/-- Definitional unfolding of `nodeEval`. -/
theorem nodeEval_def {K : ℕ} {T : EMLTree K} (p : EMLNode T) (s : Fin K → ℝ) :
    nodeEval p s = eval p.subtree s := rfl

@[simp] theorem nodeEval_root {K : ℕ} (T : EMLTree K) (s : Fin K → ℝ) :
    nodeEval (.root : EMLNode T) s = eval T s := rfl
@[simp] theorem nodeEval_left {K : ℕ} {L R : EMLTree K} (p : EMLNode L) (s : Fin K → ℝ) :
    nodeEval (.left p : EMLNode (.gate L R)) s = nodeEval p s := rfl
@[simp] theorem nodeEval_right {K : ℕ} {L R : EMLTree K} (p : EMLNode R) (s : Fin K → ℝ) :
    nodeEval (.right p : EMLNode (.gate L R)) s = nodeEval p s := rfl
@[simp] theorem nodeEval_internal {K : ℕ} {T : EMLTree K} (q : EMLInternalNode T) (s : Fin K → ℝ) :
    nodeEval q.1 s = eml (nodeEval (leftChild q) s) (nodeEval (rightChild q) s) := by
  rw [nodeEval_def, subtree_internal, eval_gate, ← nodeEval_def, ← nodeEval_def]
@[simp] theorem nodeEval_leaf_input {K : ℕ} {T : EMLTree K} {p : EMLNode T} {k : Fin K}
    (h : p.subtree = .input k) (s : Fin K → ℝ) :
    nodeEval p s = s k := by
  rw [nodeEval_def, h, eval_input]
@[simp] theorem nodeEval_leaf_one {K : ℕ} {T : EMLTree K} {p : EMLNode T}
    (h : p.subtree = .one) (s : Fin K → ℝ) :
    nodeEval p s = 1 := by
  rw [nodeEval_def, h, eval_one]

/-- Leaf value classification: at every leaf $i \in \mathcal{V}_{\mathrm{leaf}}(T)$, either
$F_i(s) = s_k$ for some $k \in \mathrm{Fin}\,K$, or $F_i(s) = 1$. -/
theorem nodeEval_leaf_eq {K : ℕ} {T : EMLTree K} (i : EMLLeaf T) (s : Fin K → ℝ) :
    (∃ k : Fin K, nodeEval i.1 s = s k) ∨ nodeEval i.1 s = 1 := by
  rcases subtree_leaf_eq i with ⟨k, hk⟩ | hone
  · exact Or.inl ⟨k, nodeEval_leaf_input hk s⟩
  · exact Or.inr (nodeEval_leaf_one hone s)

/-- Number of EML gates $W(T)$ in the computation tree $T$. -/
def gateCount {K : ℕ} : EMLTree K → ℕ
  | .input _ => 0
  | .one => 0
  | .gate L R => 1 + gateCount L + gateCount R

@[simp] theorem gateCount_input {K : ℕ} (k : Fin K) : gateCount (.input k) = 0 := rfl
@[simp] theorem gateCount_one {K : ℕ} : gateCount (.one : EMLTree K) = 0 := rfl
@[simp] theorem gateCount_gate {K : ℕ} (L R : EMLTree K) :
    gateCount (.gate L R) = 1 + gateCount L + gateCount R := rfl

/-- Dependency depth $\mathrm{depth}(T)$, equal to the largest number of EML gates on any
leaf-to-root path in $T$. -/
def depth {K : ℕ} : EMLTree K → ℕ
  | .input _ => 0
  | .one => 0
  | .gate L R => 1 + max (depth L) (depth R)

@[simp] theorem depth_input {K : ℕ} (k : Fin K) : depth (.input k) = 0 := rfl
@[simp] theorem depth_one {K : ℕ} : depth (.one : EMLTree K) = 0 := rfl
@[simp] theorem depth_gate {K : ℕ} (L R : EMLTree K) :
    depth (.gate L R) = 1 + max (depth L) (depth R) := rfl

/-- Height of node occurrence $p$, equal to $\mathrm{depth}(\mathrm{subtree}(p))$, the largest
number of EML gates on any path from a leaf to $p$. -/
def nodeHeight {K : ℕ} {T : EMLTree K} (p : EMLNode T) : ℕ :=
  depth p.subtree

/-- Definitional unfolding of `nodeHeight`. -/
theorem nodeHeight_def {K : ℕ} {T : EMLTree K} (p : EMLNode T) :
    nodeHeight p = depth p.subtree := rfl

@[simp] theorem nodeHeight_root {K : ℕ} (T : EMLTree K) :
    nodeHeight (.root : EMLNode T) = depth T := rfl
@[simp] theorem nodeHeight_left {K : ℕ} {L R : EMLTree K} (p : EMLNode L) :
    nodeHeight (.left p : EMLNode (.gate L R)) = nodeHeight p := rfl
@[simp] theorem nodeHeight_right {K : ℕ} {L R : EMLTree K} (p : EMLNode R) :
    nodeHeight (.right p : EMLNode (.gate L R)) = nodeHeight p := rfl

@[simp]
theorem nodeHeight_internal {K : ℕ} {T : EMLTree K} (q : EMLInternalNode T) :
    nodeHeight q.1 = 1 + max (nodeHeight (leftChild q)) (nodeHeight (rightChild q)) := by
  rw [nodeHeight_def, subtree_internal, depth_gate, ← nodeHeight_def, ← nodeHeight_def]

/-- The number of internal gate occurrences $|\mathcal{V}_{\mathrm{int}}(T)|$ equals the gate
count $W(T)$. -/
theorem card_internalNode_eq_gateCount {K : ℕ} (T : EMLTree K) :
    Fintype.card (EMLInternalNode T) = gateCount T := by
  induction T with
  | input k =>
      have hemp : IsEmpty (EMLInternalNode (.input k)) :=
        ⟨by rintro ⟨p, hp⟩; cases p; exact absurd hp Bool.false_ne_true⟩
      exact Fintype.card_eq_zero
  | one =>
      have hemp : IsEmpty (EMLInternalNode (.one : EMLTree K)) :=
        ⟨by rintro ⟨p, hp⟩; cases p; exact absurd hp Bool.false_ne_true⟩
      exact Fintype.card_eq_zero
  | gate L R ihL ihR =>
      rw [Fintype.card_congr (internalNodeGateEquiv L R)]
      simp only [Fintype.card_sum, Fintype.card_unit, ihL, ihR, gateCount_gate]
      omega

/-- Dependency depth is bounded above by the total gate count: $\mathrm{depth}(T) \le W(T)$. -/
theorem depth_le_gateCount {K : ℕ} (T : EMLTree K) :
    depth T ≤ gateCount T := by
  induction T with
  | input _ => simp
  | one => simp
  | gate L R ihL ihR =>
      simp only [depth_gate, gateCount_gate]
      omega

/-- Every internal node $q \in \mathcal{V}_{\mathrm{int}}(T)$ has node height at least $1$. -/
theorem one_le_nodeHeight_of_internal {K : ℕ} {T : EMLTree K} (q : EMLInternalNode T) :
    1 ≤ nodeHeight q.1 := by
  rw [nodeHeight_internal]
  omega

/-- Every node occurrence $p$ has node height at most $\mathrm{depth}(T)$. -/
theorem nodeHeight_le_depth {K : ℕ} {T : EMLTree K} (p : EMLNode T) :
    nodeHeight p ≤ depth T := by
  induction p with
  | root => exact le_rfl
  | left p ih =>
      simp only [nodeHeight_left, depth_gate]
      omega
  | right p ih =>
      simp only [nodeHeight_right, depth_gate]
      omega

/-- The left child of an internal node has strictly smaller node height than its parent. -/
theorem nodeHeight_leftChild_lt {K : ℕ} {T : EMLTree K} (q : EMLInternalNode T) :
    nodeHeight (leftChild q) < nodeHeight q.1 := by
  rw [nodeHeight_internal]
  omega

/-- The right child of an internal node has strictly smaller node height than its parent. -/
theorem nodeHeight_rightChild_lt {K : ℕ} {T : EMLTree K} (q : EMLInternalNode T) :
    nodeHeight (rightChild q) < nodeHeight q.1 := by
  rw [nodeHeight_internal]
  omega

/-- A node occurrence has height $0$ if and only if it is a leaf. -/
theorem nodeHeight_eq_zero_iff_isLeaf {K : ℕ} {T : EMLTree K} (p : EMLNode T) :
    nodeHeight p = 0 ↔ p.isLeaf := by
  constructor
  · intro h0
    by_contra hnot
    have hp : p.isInternal = true := (not_isLeaf_iff_isInternal p).mp (Bool.eq_false_iff.mpr hnot)
    have h1 : 1 ≤ nodeHeight p := one_le_nodeHeight_of_internal ⟨p, hp⟩
    omega
  · intro hleaf
    rcases subtree_leaf_eq ⟨p, hleaf⟩ with ⟨k, hk⟩ | hone
    · rw [nodeHeight_def, hk, depth_input]
    · rw [nodeHeight_def, hone, depth_one]

/-- Bottom-up induction on node occurrences of $T$: to prove $P(p)$ for all $p$, it suffices to
prove $P(i)$ for all leaves $i$ and $P(q)$ from $P(\ell(q))$ and $P(r(q))$ for all internal
nodes $q$. -/
theorem node_bottom_up_induction {K : ℕ} {T : EMLTree K} (P : EMLNode T → Prop)
    (hleaf : ∀ i : EMLLeaf T, P i.1)
    (hgate : ∀ q : EMLInternalNode T, P (leftChild q) → P (rightChild q) → P q.1)
    (p : EMLNode T) : P p := by
  suffices h : ∀ n : ℕ, ∀ p : EMLNode T, nodeHeight p ≤ n → P p from h (nodeHeight p) p le_rfl
  intro n
  induction n with
  | zero =>
      intro p hp
      have h0 : nodeHeight p = 0 := Nat.eq_zero_of_le_zero hp
      exact hleaf ⟨p, (nodeHeight_eq_zero_iff_isLeaf p).mp h0⟩
  | succ n ih =>
      intro p hp
      by_cases hInt : p.isInternal
      · have hL : nodeHeight (leftChild ⟨p, hInt⟩) ≤ n :=
          Nat.le_of_lt_succ ((nodeHeight_leftChild_lt ⟨p, hInt⟩).trans_le hp)
        have hR : nodeHeight (rightChild ⟨p, hInt⟩) ≤ n :=
          Nat.le_of_lt_succ ((nodeHeight_rightChild_lt ⟨p, hInt⟩).trans_le hp)
        exact hgate ⟨p, hInt⟩ (ih (leftChild ⟨p, hInt⟩) hL) (ih (rightChild ⟨p, hInt⟩) hR)
      · exact hleaf ⟨p, (not_isInternal_iff_isLeaf p).mp (Bool.eq_false_iff.mpr hInt)⟩

/-! ### Real-admissibility and compactness of node ranges -/

/-- An EML tree $T$ is *real-admissible* on $D \subseteq \mathbb{R}^K$ if the right-child
logarithm input $F_{r(q)}(s)$ at every internal node $q \in \mathcal{V}_{\mathrm{int}}(T)$ is
strictly positive for all $s \in D$. -/
def IsRealAdmissible {K : ℕ} (T : EMLTree K) (D : Set (Fin K → ℝ)) : Prop :=
  ∀ s ∈ D, ∀ q : EMLInternalNode T, 0 < nodeEval (rightChild q) s

/-- Definitional unfolding of `IsRealAdmissible`. -/
theorem isRealAdmissible_def {K : ℕ} (T : EMLTree K) (D : Set (Fin K → ℝ)) :
    IsRealAdmissible T D ↔ ∀ s ∈ D, ∀ q : EMLInternalNode T, 0 < nodeEval (rightChild q) s :=
  Iff.rfl

/-- Characterization of `IsRealAdmissible`. -/
theorem isRealAdmissible_iff {K : ℕ} (T : EMLTree K) (D : Set (Fin K → ℝ)) :
    IsRealAdmissible T D ↔ ∀ s ∈ D, ∀ q : EMLInternalNode T, 0 < nodeEval (rightChild q) s :=
  Iff.rfl

@[simp]
theorem isRealAdmissible_input {K : ℕ} (k : Fin K) (D : Set (Fin K → ℝ)) :
    IsRealAdmissible (.input k) D := by
  rintro _ _ ⟨p, hp⟩
  cases p
  exact absurd hp Bool.false_ne_true

@[simp]
theorem isRealAdmissible_one {K : ℕ} (D : Set (Fin K → ℝ)) :
    IsRealAdmissible (.one : EMLTree K) D := by
  rintro _ _ ⟨p, hp⟩
  cases p
  exact absurd hp Bool.false_ne_true

/-- Recursive decomposition of real-admissibility on a gate tree `.gate L R`. -/
theorem isRealAdmissible_gate_iff {K : ℕ} (L R : EMLTree K) (D : Set (Fin K → ℝ)) :
    IsRealAdmissible (.gate L R) D ↔
      IsRealAdmissible L D ∧ IsRealAdmissible R D ∧ ∀ s ∈ D, 0 < eval R s := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro s hs qL
      exact h s hs ⟨.left qL.1, qL.2⟩
    · intro s hs qR
      exact h s hs ⟨.right qR.1, qR.2⟩
    · intro s hs
      simpa using h s hs ⟨.root, rfl⟩
  · rintro ⟨hL, hR, hRpos⟩ s hs q
    rcases q with ⟨p, hp⟩
    cases p with
    | root => simpa using hRpos s hs
    | left p => exact hL s hs ⟨p, hp⟩
    | right p => exact hR s hs ⟨p, hp⟩

/-- Real-admissibility on $D$ passes to every subtree of $T$. -/
theorem isRealAdmissible_subtree {K : ℕ} {T : EMLTree K} {D : Set (Fin K → ℝ)}
    (hT : IsRealAdmissible T D) (p : EMLNode T) :
    IsRealAdmissible p.subtree D := by
  induction p with
  | root => exact hT
  | left p ih => exact ih (isRealAdmissible_gate_iff _ _ D |>.1 hT).1
  | right p ih => exact ih (isRealAdmissible_gate_iff _ _ D |>.1 hT).2.1

/-- On a domain $D$ where $T$ is real-admissible, the tree evaluation function $F_T$ is
continuous on $D$. -/
theorem continuousOn_eval {K : ℕ} {T : EMLTree K} {D : Set (Fin K → ℝ)}
    (hT : IsRealAdmissible T D) :
    ContinuousOn (eval T) D := by
  induction T with
  | input k => exact (continuous_apply k).continuousOn
  | one => exact continuousOn_const
  | gate L R ihL ihR =>
      obtain ⟨hL, hR, hRpos⟩ := (isRealAdmissible_gate_iff L R D).1 hT
      have hexp : ContinuousOn (fun s ↦ Real.exp (eval L s)) D :=
        Real.continuous_exp.comp_continuousOn (ihL hL)
      have hlog : ContinuousOn (fun s ↦ Real.log (eval R s)) D :=
        (ihR hR).log (fun s hs ↦ (hRpos s hs).ne')
      exact (hexp.sub hlog).congr (fun s _ ↦ by simp [eval_gate, eml_def])

/-- On a domain $D$ where $T$ is real-admissible, every node evaluation function $F_p$ is
continuous on $D$. -/
theorem continuousOn_nodeEval {K : ℕ} {T : EMLTree K} {D : Set (Fin K → ℝ)}
    (hT : IsRealAdmissible T D) (p : EMLNode T) :
    ContinuousOn (nodeEval p) D :=
  continuousOn_eval (isRealAdmissible_subtree hT p)

/-- If $D \subseteq \mathbb{R}^K$ is compact and $T$ is real-admissible on $D$, then the value
range $F_p(D)$ of every node occurrence $p$ is compact. -/
theorem isCompact_image_nodeEval {K : ℕ} {T : EMLTree K} {D : Set (Fin K → ℝ)}
    (hD : IsCompact D) (hT : IsRealAdmissible T D) (p : EMLNode T) :
    IsCompact (nodeEval p '' D) :=
  hD.image_of_continuousOn (continuousOn_nodeEval hT p)

/-! ### Admissible evaluation orders and compiler peak-power bounds -/

/-- An evaluation order `order : List (EMLInternalNode T)` is *admissible* if it lists every
internal node of $T$ without duplicates and schedules both children of every internal node $q$
before $q$ itself. -/
def IsAdmissibleOrder {K : ℕ} (T : EMLTree K) (order : List (EMLInternalNode T)) : Prop :=
  order.Nodup ∧ (∀ q : EMLInternalNode T, q ∈ order) ∧
    (∀ (q : EMLInternalNode T) (c : EMLNode T),
      (c = leftChild q ∨ c = rightChild q) → (hc : c.isInternal) →
        order.idxOf ⟨c, hc⟩ < order.idxOf q)

/-- Definitional unfolding of `IsAdmissibleOrder`. -/
theorem isAdmissibleOrder_def {K : ℕ} (T : EMLTree K) (order : List (EMLInternalNode T)) :
    IsAdmissibleOrder T order ↔
      order.Nodup ∧ (∀ q : EMLInternalNode T, q ∈ order) ∧
        (∀ (q : EMLInternalNode T) (c : EMLNode T),
          (c = leftChild q ∨ c = rightChild q) → (hc : c.isInternal) →
            order.idxOf ⟨c, hc⟩ < order.idxOf q) :=
  Iff.rfl

/-- Characterization of `IsAdmissibleOrder`. -/
theorem isAdmissibleOrder_iff {K : ℕ} (T : EMLTree K) (order : List (EMLInternalNode T)) :
    IsAdmissibleOrder T order ↔
      order.Nodup ∧ (∀ q : EMLInternalNode T, q ∈ order) ∧
        (∀ (q : EMLInternalNode T) (c : EMLNode T),
          (c = leftChild q ∨ c = rightChild q) → (hc : c.isInternal) →
            order.idxOf ⟨c, hc⟩ < order.idxOf q) :=
  Iff.rfl

/-- Lift an internal node of the left subtree `L` to an internal node of `.gate L R`. -/
def liftLeftInternal {K : ℕ} {L R : EMLTree K} (q : EMLInternalNode L) :
    EMLInternalNode (.gate L R) :=
  ⟨.left q.1, q.2⟩

/-- Lift an internal node of the right subtree `R` to an internal node of `.gate L R`. -/
def liftRightInternal {K : ℕ} {L R : EMLTree K} (q : EMLInternalNode R) :
    EMLInternalNode (.gate L R) :=
  ⟨.right q.1, q.2⟩

private lemma liftLeftInternal_injective {K : ℕ} {L R : EMLTree K} :
    Function.Injective (@liftLeftInternal K L R) :=
  fun _ _ h ↦ Subtype.ext (EMLNode.left.inj (congrArg Subtype.val h))

private lemma liftRightInternal_injective {K : ℕ} {L R : EMLTree K} :
    Function.Injective (@liftRightInternal K L R) :=
  fun _ _ h ↦ Subtype.ext (EMLNode.right.inj (congrArg Subtype.val h))

/-- Canonical postorder traversal of the internal gates of $T$. -/
def postorder {K : ℕ} : (T : EMLTree K) → List (EMLInternalNode T)
  | .input _ => []
  | .one => []
  | .gate L R =>
      (postorder L).map liftLeftInternal ++
        (postorder R).map liftRightInternal ++
        [⟨.root, rfl⟩]

private lemma idxOf_append_of_mem {α : Type*} [BEq α] [LawfulBEq α] {l₁ l₂ : List α} {a : α}
    (ha : a ∈ l₁) : (l₁ ++ l₂).idxOf a = l₁.idxOf a := by
  rw [List.idxOf_append, ite_eq_left ha]

private lemma idxOf_append_of_notMem {α : Type*} [BEq α] [LawfulBEq α] {l₁ l₂ : List α} {a : α}
    (ha : a ∉ l₁) : (l₁ ++ l₂).idxOf a = l₂.idxOf a + l₁.length := by
  rw [List.idxOf_append, ite_eq_right ha]

private lemma idxOf_map_of_injective {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).idxOf (f a) = xs.idxOf a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.idxOf_cons, beq_iff_eq]
      by_cases hxa : x = a
      · subst hxa; simp
      · have hfxa : f x ≠ f a := fun h ↦ hxa (hf h)
        simp [hxa, hfxa, ih]

private lemma idxOf_append_last_lt {α : Type*} [BEq α] [LawfulBEq α] {xs : List α} {x y : α}
    (hx : x ∈ xs) (hy : y ∉ xs) :
    (xs ++ [y]).idxOf x < (xs ++ [y]).idxOf y := by
  rw [idxOf_append_of_mem hx, idxOf_append_of_notMem hy]
  simp only [List.idxOf_cons, beq_self_eq_true, ↓reduceIte, zero_add]
  exact List.idxOf_lt_length_of_mem hx

/-- The canonical postorder traversal of $T$ is an admissible evaluation order. -/
theorem isAdmissibleOrder_postorder {K : ℕ} (T : EMLTree K) :
    IsAdmissibleOrder T (postorder T) := by
  induction T with
  | input k =>
      refine ⟨List.nodup_nil, ?_, ?_⟩ <;>
        (rintro ⟨p, hp⟩; cases p; exact absurd hp Bool.false_ne_true)
  | one =>
      refine ⟨List.nodup_nil, ?_, ?_⟩ <;>
        (rintro ⟨p, hp⟩; cases p; exact absurd hp Bool.false_ne_true)
  | gate L R ihL ihR =>
      rw [postorder]
      let ll := (postorder L).map (@liftLeftInternal K L R)
      let rr := (postorder R).map (@liftRightInternal K L R)
      let rt : EMLInternalNode (.gate L R) := ⟨.root, rfl⟩
      have hdisj_lr : List.Disjoint ll rr := by
        intro x hxL hxR
        rcases List.mem_map.mp hxL with ⟨a, _, rfl⟩
        rcases List.mem_map.mp hxR with ⟨b, _, h⟩
        exact absurd (congrArg Subtype.val h) (by simp [liftLeftInternal, liftRightInternal])
      have hlr_nodup : (ll ++ rr).Nodup :=
        List.nodup_append.mpr
          ⟨ihL.1.map liftLeftInternal_injective, ihR.1.map liftRightInternal_injective,
            fun a ha b hb h ↦ hdisj_lr ha (h ▸ hb)⟩
      have hrt_notMem : rt ∉ ll ++ rr := by
        intro hmem
        rcases List.mem_append.mp hmem with hxL | hxR
        · rcases List.mem_map.mp hxL with ⟨a, _, h⟩
          exact absurd (congrArg Subtype.val h) (by simp [liftLeftInternal, rt])
        · rcases List.mem_map.mp hxR with ⟨b, _, h⟩
          exact absurd (congrArg Subtype.val h) (by simp [liftRightInternal, rt])
      have hnodup : (ll ++ rr ++ [rt]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hlr_nodup, List.nodup_singleton rt, fun x hx y hy ↦ ?_⟩
        rw [List.mem_singleton] at hy
        subst y
        exact fun h ↦ hrt_notMem (h ▸ hx)
      have hmem : ∀ q : EMLInternalNode (.gate L R), q ∈ ll ++ rr ++ [rt] := by
        rintro ⟨p, hp⟩
        cases p with
        | root => simp [rt]
        | left p =>
            exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_map.mpr ⟨⟨p, hp⟩, ihL.2.1 ⟨p, hp⟩, rfl⟩))
        | right p =>
            exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨⟨p, hp⟩, ihR.2.1 ⟨p, hp⟩, rfl⟩))
      refine ⟨hnodup, hmem, ?_⟩
      rintro ⟨p, hp⟩ c hc_eq hc
      cases p with
      | root =>
          have hc_mem : ⟨c, hc⟩ ∈ ll ++ rr := by
            have hne : (⟨c, hc⟩ : EMLInternalNode (.gate L R)) ≠ rt := by
              rcases hc_eq with rfl | rfl <;> intro h <;>
                exact absurd (congrArg Subtype.val h) (by simp [rt])
            rcases List.mem_append.mp (hmem ⟨c, hc⟩) with h1 | h2
            · exact h1
            · exact absurd (List.mem_singleton.mp h2) hne
          exact idxOf_append_last_lt hc_mem hrt_notMem
      | left p =>
          let qL : EMLInternalNode L := ⟨p, hp⟩
          have hc_left :
              ∃ cL : EMLNode L, c = .left cL ∧ (cL = leftChild qL ∨ cL = rightChild qL) := by
            rcases hc_eq with rfl | rfl
            · exact ⟨leftChild qL, rfl, Or.inl rfl⟩
            · exact ⟨rightChild qL, rfl, Or.inr rfl⟩
          rcases hc_left with ⟨cL, rfl, hcL_eq⟩
          have hcL_int : cL.isInternal := hc
          have hc_mem : liftLeftInternal ⟨cL, hcL_int⟩ ∈ ll :=
            List.mem_map.mpr ⟨⟨cL, hcL_int⟩, ihL.2.1 ⟨cL, hcL_int⟩, rfl⟩
          have hq_mem : liftLeftInternal qL ∈ ll :=
            List.mem_map.mpr ⟨qL, ihL.2.1 qL, rfl⟩
          rw [List.append_assoc]
          change (ll ++ (rr ++ [rt])).idxOf (liftLeftInternal ⟨cL, hcL_int⟩) <
            (ll ++ (rr ++ [rt])).idxOf (liftLeftInternal qL)
          rw [idxOf_append_of_mem hc_mem, idxOf_map_of_injective liftLeftInternal_injective,
            idxOf_append_of_mem hq_mem, idxOf_map_of_injective liftLeftInternal_injective]
          exact ihL.2.2 qL cL hcL_eq hcL_int
      | right p =>
          let qR : EMLInternalNode R := ⟨p, hp⟩
          have hc_right :
              ∃ cR : EMLNode R, c = .right cR ∧ (cR = leftChild qR ∨ cR = rightChild qR) := by
            rcases hc_eq with rfl | rfl
            · exact ⟨leftChild qR, rfl, Or.inl rfl⟩
            · exact ⟨rightChild qR, rfl, Or.inr rfl⟩
          rcases hc_right with ⟨cR, rfl, hcR_eq⟩
          have hcR_int : cR.isInternal := hc
          have hc_mem : liftRightInternal ⟨cR, hcR_int⟩ ∈ rr :=
            List.mem_map.mpr ⟨⟨cR, hcR_int⟩, ihR.2.1 ⟨cR, hcR_int⟩, rfl⟩
          have hq_mem : liftRightInternal qR ∈ rr :=
            List.mem_map.mpr ⟨qR, ihR.2.1 qR, rfl⟩
          rw [List.append_assoc]
          change (ll ++ (rr ++ [rt])).idxOf (liftRightInternal ⟨cR, hcR_int⟩) <
            (ll ++ (rr ++ [rt])).idxOf (liftRightInternal qR)
          rw [idxOf_append_of_notMem (fun h ↦ hdisj_lr h hc_mem),
            idxOf_append_of_mem hc_mem, idxOf_map_of_injective liftRightInternal_injective,
            idxOf_append_of_notMem (fun h ↦ hdisj_lr h hq_mem),
            idxOf_append_of_mem hq_mem, idxOf_map_of_injective liftRightInternal_injective]
          exact Nat.add_lt_add_right (ihR.2.2 qR cR hcR_eq hcR_int) ll.length

/-- Every admissible evaluation order has length equal to the gate count $W(T)$. -/
theorem length_eq_gateCount_of_isAdmissibleOrder {K : ℕ} {T : EMLTree K}
    {order : List (EMLInternalNode T)} (hord : IsAdmissibleOrder T order) :
    order.length = gateCount T := by
  classical
  have huniv : order.toFinset = Finset.univ := by
    ext q
    simp [hord.2.1 q]
  rw [← List.toFinset_card_of_nodup hord.1, huniv, Finset.card_univ,
    card_internalNode_eq_gateCount]

/-- Initial node environment assigning leaf values to $\mathcal{V}_{\mathrm{leaf}}(T)$ and $0$
to unevaluated internal gates. -/
def initNodeEnv {K : ℕ} {T : EMLTree K} (leafVal : EMLLeaf T → ℝ) (p : EMLNode T) : ℝ :=
  if hp : p.isLeaf then leafVal ⟨p, hp⟩ else 0

/-- Single sequential gate-evaluation step updating node environment `env` at internal gate
`q`. -/
def stepSchedule {K : ℕ} {T : EMLTree K} (gateOp : EMLInternalNode T → ℝ → ℝ → ℝ)
    (env : EMLNode T → ℝ) (q : EMLInternalNode T) : EMLNode T → ℝ :=
  fun p ↦ if p = q.1 then gateOp q (env (leftChild q)) (env (rightChild q)) else env p

/-- Sequential schedule evaluator executing `gateOp` along `order` starting from leaf values
`leafVal`. -/
def runSchedule {K : ℕ} {T : EMLTree K} (leafVal : EMLLeaf T → ℝ)
    (gateOp : EMLInternalNode T → ℝ → ℝ → ℝ) (order : List (EMLInternalNode T)) :
    EMLNode T → ℝ :=
  order.foldl (stepSchedule gateOp) (initNodeEnv leafVal)

/-- Definitional unfolding of `runSchedule`. -/
theorem runSchedule_def {K : ℕ} {T : EMLTree K} (leafVal : EMLLeaf T → ℝ)
    (gateOp : EMLInternalNode T → ℝ → ℝ → ℝ) (order : List (EMLInternalNode T)) :
    runSchedule leafVal gateOp order =
      order.foldl (stepSchedule gateOp) (initNodeEnv leafVal) := rfl

private lemma foldl_stepSchedule_leaf {K : ℕ} {T : EMLTree K}
    (gateOp : EMLInternalNode T → ℝ → ℝ → ℝ) (l : List (EMLInternalNode T))
    (env : EMLNode T → ℝ) (i : EMLLeaf T) :
    (l.foldl (stepSchedule gateOp) env) i.1 = env i.1 := by
  induction l generalizing env with
  | nil => rfl
  | cons q l ih =>
      rw [List.foldl_cons, ih]
      have hne : i.1 ≠ q.1 := by
        intro h
        have h1 : i.1.isLeaf = true := i.2
        rw [h, ← not_isInternal_iff_isLeaf] at h1
        exact Bool.false_ne_true (h1.symm.trans q.2)
      simp [stepSchedule, hne]

private lemma foldl_stepSchedule_of_notMem {K : ℕ} {T : EMLTree K}
    (gateOp : EMLInternalNode T → ℝ → ℝ → ℝ) (l : List (EMLInternalNode T))
    (env : EMLNode T → ℝ) {p : EMLNode T} (hp : ∀ q ∈ l, p ≠ q.1) :
    (l.foldl (stepSchedule gateOp) env) p = env p := by
  induction l generalizing env with
  | nil => rfl
  | cons hd tl ih =>
      rw [List.foldl_cons,
        ih (stepSchedule gateOp env hd) (fun q hq ↦ hp q (List.mem_cons.mpr (Or.inr hq)))]
      simp [stepSchedule, hp hd (List.mem_cons.mpr (Or.inl rfl))]

/-- For any admissible evaluation order `order`, `runSchedule` reproduces `leafVal` at every leaf
and evaluates `gateOp q` on the computed values of `leftChild q` and `rightChild q` at every
internal node `q`. -/
theorem runSchedule_eq_of_isAdmissibleOrder {K : ℕ} {T : EMLTree K}
    (leafVal : EMLLeaf T → ℝ) (gateOp : EMLInternalNode T → ℝ → ℝ → ℝ)
    {order : List (EMLInternalNode T)} (hord : IsAdmissibleOrder T order) :
    (∀ i : EMLLeaf T, runSchedule leafVal gateOp order i.1 = leafVal i) ∧
      (∀ q : EMLInternalNode T,
        runSchedule leafVal gateOp order q.1 =
          gateOp q (runSchedule leafVal gateOp order (leftChild q))
            (runSchedule leafVal gateOp order (rightChild q))) := by
  have hleaf : ∀ i : EMLLeaf T, runSchedule leafVal gateOp order i.1 = leafVal i := by
    intro i
    rw [runSchedule_def, foldl_stepSchedule_leaf, initNodeEnv, dite_eq_left i.2]
  refine ⟨hleaf, fun q ↦ ?_⟩
  rcases List.append_of_mem (hord.2.1 q) with ⟨l₁, l₂, hsplit⟩
  have hnodup_split : (l₁ ++ q :: l₂).Nodup := hsplit ▸ hord.1
  rcases List.nodup_append.mp hnodup_split with ⟨_, hql₂_nodup, hdisj⟩
  have hq_not_l₁ : q ∉ l₁ := fun h ↦ hdisj q h q (List.mem_cons.mpr (Or.inl rfl)) rfl
  have hq_not_l₂ : q ∉ l₂ := (List.nodup_cons.mp hql₂_nodup).1
  have hidx_q : order.idxOf q = l₁.length := by
    rw [hsplit, idxOf_append_of_notMem hq_not_l₁]
    simp only [List.idxOf_cons, beq_self_eq_true, ↓reduceIte, zero_add]
  let env₁ := l₁.foldl (stepSchedule gateOp) (initNodeEnv leafVal)
  have hchild : ∀ c : EMLNode T, (c = leftChild q ∨ c = rightChild q) →
      runSchedule leafVal gateOp order c = env₁ c := by
    intro c hc_eq
    by_cases hcInt : c.isInternal
    · let c' : EMLInternalNode T := ⟨c, hcInt⟩
      have hidx_lt : order.idxOf c' < l₁.length := hidx_q ▸ hord.2.2 q c hc_eq hcInt
      have hc'_not_ql₂ : c' ∉ q :: l₂ := by
        intro hc'_mem
        have hc'_not_l₁ : c' ∉ l₁ := fun h ↦ hdisj c' h c' hc'_mem rfl
        have hidx_ge : l₁.length ≤ order.idxOf c' := by
          rw [hsplit, idxOf_append_of_notMem hc'_not_l₁]
          exact Nat.le_add_left _ _
        omega
      have hc_not_ql₂ : ∀ q' ∈ q :: l₂, c ≠ q'.1 := by
        intro q' hq' hceq
        exact hc'_not_ql₂ ((Subtype.ext hceq : c' = q') ▸ hq')
      rw [runSchedule_def, hsplit, List.foldl_append]
      exact foldl_stepSchedule_of_notMem gateOp (q :: l₂) env₁ hc_not_ql₂
    · have hcLeaf : c.isLeaf := (not_isInternal_iff_isLeaf c).mp (Bool.eq_false_iff.mpr hcInt)
      rw [hleaf ⟨c, hcLeaf⟩]
      exact (dite_eq_left hcLeaf).symm.trans
        (foldl_stepSchedule_leaf gateOp l₁ (initNodeEnv leafVal) ⟨c, hcLeaf⟩).symm
  have hq_not_l₂_val : ∀ q' ∈ l₂, q.1 ≠ q'.1 := by
    intro q' hq' heq
    exact hq_not_l₂ ((Subtype.ext heq : q = q') ▸ hq')
  have hlhs : runSchedule leafVal gateOp order q.1 =
      gateOp q (env₁ (leftChild q)) (env₁ (rightChild q)) := by
    rw [runSchedule_def, hsplit, List.foldl_append, List.foldl_cons]
    change (l₂.foldl (stepSchedule gateOp) (stepSchedule gateOp env₁ q)) q.1 = _
    rw [foldl_stepSchedule_of_notMem gateOp l₂ (stepSchedule gateOp env₁ q) hq_not_l₂_val]
    simp [stepSchedule]
  rw [hlhs, hchild (leftChild q) (Or.inl rfl), hchild (rightChild q) (Or.inr rfl)]

/-- Executing the exact EML gate along any admissible evaluation order reproduces $F_p(s)$ at
every node occurrence $p$. -/
theorem runSchedule_exact_eq_nodeEval {K : ℕ} {T : EMLTree K}
    {order : List (EMLInternalNode T)} (hord : IsAdmissibleOrder T order)
    (s : Fin K → ℝ) (p : EMLNode T) :
    runSchedule (fun i ↦ nodeEval i.1 s) (fun _ u v ↦ eml u v) order p = nodeEval p s := by
  obtain ⟨hleaf, hgate⟩ :=
    runSchedule_eq_of_isAdmissibleOrder (fun i ↦ nodeEval i.1 s) (fun _ u v ↦ eml u v) hord
  refine node_bottom_up_induction (fun p ↦
    runSchedule (fun i ↦ nodeEval i.1 s) (fun _ u v ↦ eml u v) order p = nodeEval p s)
    (fun i ↦ hleaf i) (fun q ihL ihR ↦ ?_) p
  rw [hgate q, ihL, ihR, nodeEval_internal]

/-- Executing the exact EML gate along any admissible evaluation order evaluates $F_T(s)$ at the
root. -/
theorem runSchedule_exact_root_eq_eval {K : ℕ} {T : EMLTree K}
    {order : List (EMLInternalNode T)} (hord : IsAdmissibleOrder T order) (s : Fin K → ℝ) :
    runSchedule (fun i ↦ nodeEval i.1 s) (fun _ u v ↦ eml u v) order .root = eval T s :=
  (runSchedule_exact_eq_nodeEval hord s .root).trans (nodeEval_root T s)

/-- Node-wise AWGN peak-power sufficiency condition for an EML tree over enclosing intervals
$I_q \subseteq [a_q, b_q]$ and $J_q \subseteq [c_q, d_q] \subset \mathbb{R}_{++}$. -/
theorem prop_compiler_awgn {K : ℕ} {T : EMLTree K} {D : Set (Fin K → ℝ)}
    {a b c d P_L P_R A : EMLInternalNode T → ℝ}
    (hI : ∀ q, nodeEval (leftChild q) '' D ⊆ Set.Icc (a q) (b q))
    (hJ : ∀ q, nodeEval (rightChild q) '' D ⊆ Set.Icc (c q) (d q))
    (hc : ∀ q, 0 < c q) (hPL : ∀ q, 0 < P_L q) (hPR : ∀ q, 0 < P_R q) (hA : ∀ q, 0 < A q)
    (hA_le : ∀ q, ENNReal.ofReal (A q) ≤
      awgnMaxScaling (P_L q) (P_R q) (b q) (intervalLogBound (c q) (d q))) :
    ∀ s ∈ D, ∀ q : EMLInternalNode T,
      awgnTxLeft (A q) (nodeEval (leftChild q) s) ^ 2 ≤ P_L q ∧
        awgnTxRight (A q) (nodeEval (rightChild q) s) ^ 2 ≤ P_R q := by
  intro s hs q
  have hu : nodeEval (leftChild q) s ∈ Set.Icc (a q) (b q) := hI q ⟨s, hs, rfl⟩
  have hv : nodeEval (rightChild q) s ∈ Set.Icc (c q) (d q) := hJ q ⟨s, hs, rfl⟩
  exact fact_awgn_gate_feasible (hu.1.trans hu.2) (hc q) (hv.1.trans hv.2)
    (hPL q) (hPR q) (hA q) (hA_le q) _ hu _ hv

/-- Node-wise coherent flat-fading peak-power sufficiency condition for an EML tree over enclosing
intervals $I_q \subseteq [a_q, b_q]$ and $J_q \subseteq [c_q, d_q] \subset \mathbb{R}_{++}$. -/
theorem prop_compiler_fading {K : ℕ} {T : EMLTree K} {D : Set (Fin K → ℝ)}
    {a b c d P_L P_R A : EMLInternalNode T → ℝ} {h_L h_R : EMLInternalNode T → ℂ}
    (hI : ∀ q, nodeEval (leftChild q) '' D ⊆ Set.Icc (a q) (b q))
    (hJ : ∀ q, nodeEval (rightChild q) '' D ⊆ Set.Icc (c q) (d q))
    (hc : ∀ q, 0 < c q) (hPL : ∀ q, 0 < P_L q) (hPR : ∀ q, 0 < P_R q) (hA : ∀ q, 0 < A q)
    (hhL : ∀ q, h_L q ≠ 0) (hhR : ∀ q, h_R q ≠ 0)
    (hA_le : ∀ q, ENNReal.ofReal (A q) ≤
      fadingMaxScaling (P_L q) (P_R q) (b q) (intervalLogBound (c q) (d q)) (h_L q) (h_R q)) :
    ∀ s ∈ D, ∀ q : EMLInternalNode T,
      ‖fadingTxLeft (A q) (nodeEval (leftChild q) s) (h_L q)‖ ^ 2 ≤ P_L q ∧
        ‖fadingTxRight (A q) (nodeEval (rightChild q) s) (h_R q)‖ ^ 2 ≤ P_R q := by
  intro s hs q
  have hu : nodeEval (leftChild q) s ∈ Set.Icc (a q) (b q) := hI q ⟨s, hs, rfl⟩
  have hv : nodeEval (rightChild q) s ∈ Set.Icc (c q) (d q) := hJ q ⟨s, hs, rfl⟩
  exact (fact_fading_gate_feasible (hhL q) (hhR q) (hu.1.trans hu.2) (hc q) (hv.1.trans hv.2)
    (hPL q) (hPR q) (hA q)).1 (hA_le q) _ hu _ hv

/-! ### Parallel scheduling latency bounds -/

/-- Number of internal gates $W_\ell$ in dependency layer $\ell$, i.e., internal nodes whose
longest leaf-to-node path contains $\ell$ gates. -/
def layerGateCount {K : ℕ} (T : EMLTree K) (ℓ : ℕ) : ℕ :=
  (Finset.univ.filter (fun q : EMLInternalNode T ↦ nodeHeight q.1 = ℓ)).card

/-- Definitional unfolding of `layerGateCount`. -/
theorem layerGateCount_def {K : ℕ} (T : EMLTree K) (ℓ : ℕ) :
    layerGateCount T ℓ =
      (Finset.univ.filter (fun q : EMLInternalNode T ↦ nodeHeight q.1 = ℓ)).card := rfl

/-- The layer gate counts sum to the total gate count:
$\sum_{\ell = 1}^{\mathrm{depth}(T)} W_\ell = W(T)$. -/
theorem sum_layerGateCount_eq_gateCount {K : ℕ} (T : EMLTree K) :
    ∑ ℓ ∈ Finset.Icc 1 (depth T), layerGateCount T ℓ = gateCount T := by
  have hmaps : ∀ q ∈ (Finset.univ : Finset (EMLInternalNode T)),
      nodeHeight q.1 ∈ Finset.Icc 1 (depth T) := fun q _ ↦
    Finset.mem_Icc.mpr ⟨one_le_nodeHeight_of_internal q, nodeHeight_le_depth q.1⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun q : EMLInternalNode T ↦ nodeHeight q.1)
    hmaps
  rw [Finset.card_univ, card_internalNode_eq_gateCount] at hfib
  exact hfib.symm

/-- Every dependency layer $1 \le \ell \le \mathrm{depth}(T)$ contains at least one internal
gate ($W_\ell \ge 1$). -/
theorem one_le_layerGateCount {K : ℕ} (T : EMLTree K) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ depth T) :
    1 ≤ layerGateCount T ℓ := by
  induction T with
  | input _ => simp at h2; omega
  | one => simp at h2; omega
  | gate L R ihL ihR =>
      rw [depth_gate] at h2
      rcases lt_or_eq_of_le h2 with hlt | heq
      · have hle : ℓ ≤ max (depth L) (depth R) := by omega
        rcases le_max_iff.mp hle with hL | hR
        · obtain ⟨qL, hqL⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (ihL hL))
          rw [Finset.mem_filter] at hqL
          refine Finset.card_pos.mpr ⟨liftLeftInternal qL, Finset.mem_filter.mpr ?_⟩
          exact ⟨Finset.mem_univ _, hqL.2⟩
        · obtain ⟨qR, hqR⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (ihR hR))
          rw [Finset.mem_filter] at hqR
          refine Finset.card_pos.mpr ⟨liftRightInternal qR, Finset.mem_filter.mpr ?_⟩
          exact ⟨Finset.mem_univ _, hqR.2⟩
      · refine Finset.card_pos.mpr ⟨⟨.root, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [nodeHeight_root, depth_gate, heq]

/-- A parallel schedule of latency $L$ with parallelism limit $P$ assigns each internal gate $q$
to a time slot in $\mathrm{Fin}\,L$ such that internal children are scheduled strictly earlier
than their parents and at most $P$ gates occupy any single time slot. -/
def HasParallelSchedule {K : ℕ} (T : EMLTree K) (P L : ℕ) : Prop :=
  ∃ slot : EMLInternalNode T → Fin L,
    (∀ (q : EMLInternalNode T) (c : EMLNode T),
      (c = leftChild q ∨ c = rightChild q) → (hc : c.isInternal) →
        slot ⟨c, hc⟩ < slot q) ∧
    (∀ t : Fin L, (Finset.univ.filter (fun q ↦ slot q = t)).card ≤ P)

/-- Definitional unfolding of `HasParallelSchedule`. -/
theorem hasParallelSchedule_def {K : ℕ} (T : EMLTree K) (P L : ℕ) :
    HasParallelSchedule T P L ↔
      ∃ slot : EMLInternalNode T → Fin L,
        (∀ (q : EMLInternalNode T) (c : EMLNode T),
          (c = leftChild q ∨ c = rightChild q) → (hc : c.isInternal) →
            slot ⟨c, hc⟩ < slot q) ∧
        (∀ t : Fin L, (Finset.univ.filter (fun q ↦ slot q = t)).card ≤ P) :=
  Iff.rfl

/-- Characterization of `HasParallelSchedule`. -/
theorem hasParallelSchedule_iff {K : ℕ} (T : EMLTree K) (P L : ℕ) :
    HasParallelSchedule T P L ↔
      ∃ slot : EMLInternalNode T → Fin L,
        (∀ (q : EMLInternalNode T) (c : EMLNode T),
          (c = leftChild q ∨ c = rightChild q) → (hc : c.isInternal) →
            slot ⟨c, hc⟩ < slot q) ∧
        (∀ t : Fin L, (Finset.univ.filter (fun q ↦ slot q = t)).card ≤ P) :=
  Iff.rfl

/-- Minimum number of intervals $D_P^\star(T)$ required by an admissible parallel schedule with
at most $P$ gates per interval. -/
def minScheduleLatency {K : ℕ} (T : EMLTree K) (P : ℕ) : ℕ :=
  sInf { L : ℕ | HasParallelSchedule T P L }

/-- Definitional unfolding of `minScheduleLatency`. -/
theorem minScheduleLatency_def {K : ℕ} (T : EMLTree K) (P : ℕ) :
    minScheduleLatency T P = sInf { L : ℕ | HasParallelSchedule T P L } := rfl

private lemma nodeHeight_le_slot_succ {K : ℕ} {T : EMLTree K} {L : ℕ}
    {slot : EMLInternalNode T → Fin L}
    (hdep : ∀ (q : EMLInternalNode T) (c : EMLNode T),
      (c = leftChild q ∨ c = rightChild q) → (hc : c.isInternal) → slot ⟨c, hc⟩ < slot q)
    (q : EMLInternalNode T) :
    nodeHeight q.1 ≤ (slot q).1 + 1 := by
  suffices h : ∀ p : EMLNode T, ∀ hp : p.isInternal, nodeHeight p ≤ (slot ⟨p, hp⟩).1 + 1 from
    h q.1 q.2
  refine node_bottom_up_induction
    (fun p ↦ ∀ hp : p.isInternal, nodeHeight p ≤ (slot ⟨p, hp⟩).1 + 1) ?_ ?_
  · intro i hp
    have hfalse : i.1.isLeaf = false := (not_isLeaf_iff_isInternal i.1).mpr hp
    rw [i.2] at hfalse
    exact absurd hfalse.symm Bool.false_ne_true
  · intro q ihL ihR hp
    have hq_eta : (⟨q.1, hp⟩ : EMLInternalNode T) = q := rfl
    rw [hq_eta]
    have hleft : nodeHeight (leftChild q) ≤ (slot q).1 := by
      by_cases hL : (leftChild q).isInternal
      · have h1 := ihL hL
        have h2 : (slot ⟨leftChild q, hL⟩).1 < (slot q).1 :=
          hdep q (leftChild q) (Or.inl rfl) hL
        omega
      · have hleaf : (leftChild q).isLeaf :=
          (not_isInternal_iff_isLeaf (leftChild q)).mp (Bool.eq_false_iff.mpr hL)
        rw [(nodeHeight_eq_zero_iff_isLeaf (leftChild q)).mpr hleaf]
        exact Nat.zero_le _
    have hright : nodeHeight (rightChild q) ≤ (slot q).1 := by
      by_cases hR : (rightChild q).isInternal
      · have h1 := ihR hR
        have h2 : (slot ⟨rightChild q, hR⟩).1 < (slot q).1 :=
          hdep q (rightChild q) (Or.inr rfl) hR
        omega
      · have hleaf : (rightChild q).isLeaf :=
          (not_isInternal_iff_isLeaf (rightChild q)).mp (Bool.eq_false_iff.mpr hR)
        rw [(nodeHeight_eq_zero_iff_isLeaf (rightChild q)).mpr hleaf]
        exact Nat.zero_le _
    rw [nodeHeight_internal]
    omega

/-- Critical-path lower bound: any parallel schedule for $T$ requires at least $\mathrm{depth}(T)$
intervals. -/
theorem depth_le_of_hasParallelSchedule {K : ℕ} {T : EMLTree K} {P L : ℕ}
    (hsched : HasParallelSchedule T P L) :
    depth T ≤ L := by
  rcases hsched with ⟨slot, hdep, _⟩
  cases T with
  | input _ => simp
  | one => simp
  | gate L' R' =>
      let rt : EMLInternalNode (.gate L' R') := ⟨.root, rfl⟩
      have h1 : nodeHeight rt.1 ≤ (slot rt).1 + 1 := nodeHeight_le_slot_succ hdep rt
      have h2 : (slot rt).1 < L := (slot rt).2
      rw [nodeHeight_root] at h1
      omega

private lemma ceil_gateCount_div_le_of_hasParallelSchedule {K : ℕ} {T : EMLTree K} {P L : ℕ}
    (hP : 1 ≤ P) (hsched : HasParallelSchedule T P L) :
    ⌈(gateCount T : ℝ) / P⌉₊ ≤ L := by
  rcases hsched with ⟨slot, _, hcap⟩
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := slot) (s := (Finset.univ : Finset (EMLInternalNode T)))
    (t := (Finset.univ : Finset (Fin L))) (fun q _ ↦ Finset.mem_univ (slot q))
  have hsum : ∑ t ∈ (Finset.univ : Finset (Fin L)),
      (Finset.univ.filter (fun q : EMLInternalNode T ↦ slot q = t)).card ≤ L * P := by
    calc
      ∑ t ∈ (Finset.univ : Finset (Fin L)),
          (Finset.univ.filter (fun q : EMLInternalNode T ↦ slot q = t)).card
          ≤ (Finset.univ : Finset (Fin L)).card • P :=
            Finset.sum_le_card_nsmul _ _ P (fun t _ ↦ hcap t)
      _ = L * P := by simp
  have hW : gateCount T ≤ L * P := by
    rw [← card_internalNode_eq_gateCount, ← Finset.card_univ, hfib]
    exact hsum
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hP)
  rw [Nat.ceil_le, div_le_iff₀ hP_pos]
  exact_mod_cast hW

private def layerSet {K : ℕ} (T : EMLTree K) (ℓ : ℕ) : Finset (EMLInternalNode T) :=
  Finset.univ.filter (fun q : EMLInternalNode T ↦ nodeHeight q.1 = ℓ)

private def layerSlots {K : ℕ} (T : EMLTree K) (P ℓ : ℕ) : ℕ :=
  ⌈(layerGateCount T ℓ : ℝ) / P⌉₊

private def layerOffset {K : ℕ} (T : EMLTree K) (P ℓ : ℕ) : ℕ :=
  ∑ m ∈ Finset.Ico 1 ℓ, layerSlots T P m

private def totalLayerSlots {K : ℕ} (T : EMLTree K) (P : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.Icc 1 (depth T), layerSlots T P ℓ

private lemma layerGateCount_le_layerSlots_mul {K : ℕ} (T : EMLTree K) {P : ℕ}
    (hP : 1 ≤ P) (ℓ : ℕ) :
    layerGateCount T ℓ ≤ layerSlots T P ℓ * P := by
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hP)
  have hceil : (layerGateCount T ℓ : ℝ) / P ≤ (layerSlots T P ℓ : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hP_pos] at hceil
  exact_mod_cast hceil

private def localSlotAux {K : ℕ} {T : EMLTree K} (P : ℕ) (q : EMLInternalNode T) : ℕ :=
  ((layerSet T (nodeHeight q.1)).equivFin
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩).1 / P

private lemma localSlotAux_eq_of_eq {K : ℕ} {T : EMLTree K} (P : ℕ) (q : EMLInternalNode T)
    {ℓ : ℕ} (hh : nodeHeight q.1 = ℓ) :
    ((layerSet T ℓ).equivFin ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hh⟩⟩).1 / P =
      localSlotAux P q := by
  subst ℓ
  rfl

private lemma localSlotAux_lt_layerSlots {K : ℕ} {T : EMLTree K} {P : ℕ}
    (hP : 1 ≤ P) (q : EMLInternalNode T) :
    localSlotAux P q < layerSlots T P (nodeHeight q.1) := by
  let idx := ((layerSet T (nodeHeight q.1)).equivFin
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩)
  have hlt : idx.1 < layerGateCount T (nodeHeight q.1) := idx.2
  have hle : layerGateCount T (nodeHeight q.1) ≤ P * layerSlots T P (nodeHeight q.1) :=
    (layerGateCount_le_layerSlots_mul T hP (nodeHeight q.1)).trans_eq (Nat.mul_comm _ _)
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hlt hle)

private lemma layerOffset_add_slots_le_offset {K : ℕ} (T : EMLTree K) (P : ℕ)
    {ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (hlt : ℓ₁ < ℓ₂) :
    layerOffset T P ℓ₁ + layerSlots T P ℓ₁ ≤ layerOffset T P ℓ₂ := by
  have heq : layerOffset T P ℓ₁ + layerSlots T P ℓ₁ =
      ∑ m ∈ Finset.Ico 1 (ℓ₁ + 1), layerSlots T P m := by
    rw [layerOffset, Finset.sum_Ico_succ_top h1]
  rw [heq, layerOffset]
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hlt)

private lemma layerOffset_add_slots_le_total {K : ℕ} (T : EMLTree K) (P : ℕ)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ depth T) :
    layerOffset T P ℓ + layerSlots T P ℓ ≤ totalLayerSlots T P := by
  have heq : layerOffset T P ℓ + layerSlots T P ℓ =
      ∑ m ∈ Finset.Ico 1 (ℓ + 1), layerSlots T P m := by
    rw [layerOffset, Finset.sum_Ico_succ_top h1]
  rw [heq, totalLayerSlots]
  refine Finset.sum_le_sum_of_subset (fun m hm ↦ ?_)
  rw [Finset.mem_Ico] at hm
  rw [Finset.mem_Icc]
  exact ⟨hm.1, by omega⟩

private def globalSlotVal {K : ℕ} {T : EMLTree K} (P : ℕ) (q : EMLInternalNode T) : ℕ :=
  layerOffset T P (nodeHeight q.1) + localSlotAux P q

private lemma globalSlotVal_lt_total {K : ℕ} {T : EMLTree K} {P : ℕ}
    (hP : 1 ≤ P) (q : EMLInternalNode T) :
    globalSlotVal P q < totalLayerSlots T P := by
  have h1 : 1 ≤ nodeHeight q.1 := one_le_nodeHeight_of_internal q
  have h2 : nodeHeight q.1 ≤ depth T := nodeHeight_le_depth q.1
  calc
    globalSlotVal P q = layerOffset T P (nodeHeight q.1) + localSlotAux P q := rfl
    _ < layerOffset T P (nodeHeight q.1) + layerSlots T P (nodeHeight q.1) :=
      Nat.add_lt_add_left (localSlotAux_lt_layerSlots hP q) _
    _ ≤ totalLayerSlots T P := layerOffset_add_slots_le_total T P h1 h2

private lemma hasParallelSchedule_layer_slots {K : ℕ} (T : EMLTree K) {P : ℕ} (hP : 1 ≤ P) :
    HasParallelSchedule T P (totalLayerSlots T P) := by
  have hP_pos : 0 < P := lt_of_lt_of_le Nat.zero_lt_one hP
  let slot : EMLInternalNode T → Fin (totalLayerSlots T P) :=
    fun q ↦ ⟨globalSlotVal P q, globalSlotVal_lt_total hP q⟩
  refine ⟨slot, ?_, ?_⟩
  · intro q c hc_eq hc
    let c' : EMLInternalNode T := ⟨c, hc⟩
    have hlt_h : nodeHeight c'.1 < nodeHeight q.1 := by
      rcases hc_eq with rfl | rfl
      · exact nodeHeight_leftChild_lt q
      · exact nodeHeight_rightChild_lt q
    have h1_c : 1 ≤ nodeHeight c'.1 := one_le_nodeHeight_of_internal c'
    change globalSlotVal P c' < globalSlotVal P q
    calc
      globalSlotVal P c'
          < layerOffset T P (nodeHeight c'.1) + layerSlots T P (nodeHeight c'.1) :=
            Nat.add_lt_add_left (localSlotAux_lt_layerSlots hP c') _
      _ ≤ layerOffset T P (nodeHeight q.1) :=
            layerOffset_add_slots_le_offset T P h1_c hlt_h
      _ ≤ layerOffset T P (nodeHeight q.1) + localSlotAux P q :=
            Nat.le_add_right _ _
  · intro t
    let F := Finset.univ.filter (fun q : EMLInternalNode T ↦ slot q = t)
    rcases F.eq_empty_or_nonempty with hF | ⟨q₀, hq₀⟩
    · simp [F, hF]
    · have hq₀_eq : globalSlotVal P q₀ = t.1 := congrArg Fin.val (Finset.mem_filter.mp hq₀).2
      let ℓ := nodeHeight q₀.1
      let r := localSlotAux P q₀
      have hlayer : ∀ q ∈ F, nodeHeight q.1 = ℓ ∧ localSlotAux P q = r := by
        intro q hq
        have hq_eq : globalSlotVal P q = t.1 := congrArg Fin.val (Finset.mem_filter.mp hq).2
        have hval_eq : layerOffset T P (nodeHeight q.1) + localSlotAux P q =
            layerOffset T P ℓ + r := hq_eq.trans hq₀_eq.symm
        have hh_eq : nodeHeight q.1 = ℓ := by
          rcases lt_trichotomy (nodeHeight q.1) ℓ with hlt | heq | hgt
          · have hcontra : globalSlotVal P q < layerOffset T P ℓ + r := by
              calc
                globalSlotVal P q
                    < layerOffset T P (nodeHeight q.1) + layerSlots T P (nodeHeight q.1) :=
                      Nat.add_lt_add_left (localSlotAux_lt_layerSlots hP q) _
                _ ≤ layerOffset T P ℓ :=
                      layerOffset_add_slots_le_offset T P (one_le_nodeHeight_of_internal q) hlt
                _ ≤ layerOffset T P ℓ + r := Nat.le_add_right _ _
            exact absurd hval_eq (ne_of_lt hcontra)
          · exact heq
          · have hcontra : layerOffset T P ℓ + r < globalSlotVal P q := by
              calc
                layerOffset T P ℓ + r
                    < layerOffset T P ℓ + layerSlots T P ℓ :=
                      Nat.add_lt_add_left (localSlotAux_lt_layerSlots hP q₀) _
                _ ≤ layerOffset T P (nodeHeight q.1) :=
                      layerOffset_add_slots_le_offset T P (one_le_nodeHeight_of_internal q₀) hgt
                _ ≤ globalSlotVal P q := Nat.le_add_right _ _
            exact absurd hval_eq (ne_of_gt hcontra)
        refine ⟨hh_eq, ?_⟩
        rw [hh_eq] at hval_eq
        exact Nat.add_left_cancel hval_eq
      let f : EMLInternalNode T → ℕ := fun q ↦
        if h : nodeHeight q.1 = ℓ then
          ((layerSet T ℓ).equivFin ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩⟩).1
        else 0
      have hmaps : Set.MapsTo f F (Finset.Ico (r * P) ((r + 1) * P)) := by
        intro q hq
        obtain ⟨hh, hr⟩ := hlayer q hq
        have hf_eq : f q = ((layerSet T ℓ).equivFin
            ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hh⟩⟩).1 := dite_eq_left hh
        have hdiv : f q / P = r := by
          rw [hf_eq, localSlotAux_eq_of_eq P q hh, hr]
        rw [Finset.mem_coe, Finset.mem_Ico]
        refine ⟨?_, ?_⟩
        · calc
            r * P = (f q / P) * P := by rw [hdiv]
            _ ≤ f q := Nat.div_mul_le_self (f q) P
        · have hlt : f q < P * (f q / P + 1) := Nat.lt_mul_div_succ (f q) hP_pos
          rw [mul_comm, hdiv] at hlt
          exact hlt
      have hinj : Set.InjOn f F := by
        intro q₁ hq₁ q₂ hq₂ hfeq
        have hh₁ := (hlayer q₁ hq₁).1
        have hh₂ := (hlayer q₂ hq₂).1
        dsimp only [f] at hfeq
        rw [dite_eq_left hh₁, dite_eq_left hh₂] at hfeq
        have hsub : (⟨q₁, Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, hh₁⟩⟩ :
            {x // x ∈ layerSet T ℓ}) =
            ⟨q₂, Finset.mem_filter.mpr ⟨Finset.mem_univ q₂, hh₂⟩⟩ :=
          (layerSet T ℓ).equivFin.injective (Fin.ext hfeq)
        exact congrArg Subtype.val hsub
      calc
        F.card ≤ (Finset.Ico (r * P) ((r + 1) * P)).card :=
          Finset.card_le_card_of_injOn f hmaps hinj
        _ = (r + 1) * P - r * P := Nat.card_Ico _ _
        _ = P := by ring_nf; omega

private lemma totalLayerSlots_eq_depth_of_le {K : ℕ} (T : EMLTree K) {P : ℕ}
    (hP1 : 1 ≤ P) (hP : ∀ ℓ ∈ Finset.Icc 1 (depth T), layerGateCount T ℓ ≤ P) :
    totalLayerSlots T P = depth T := by
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hP1)
  rw [totalLayerSlots]
  have hterm : ∀ ℓ ∈ Finset.Icc 1 (depth T), layerSlots T P ℓ = 1 := by
    intro ℓ hℓ
    have h1 : 1 ≤ layerGateCount T ℓ :=
      one_le_layerGateCount T (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2
    have hpos : (0 : ℝ) < (layerGateCount T ℓ : ℝ) / P :=
      div_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one h1)) hP_pos
    have hle1 : (layerGateCount T ℓ : ℝ) / P ≤ 1 := by
      rw [div_le_one hP_pos]
      exact_mod_cast (hP ℓ hℓ)
    exact le_antisymm (Nat.ceil_le.mpr (by simpa using hle1))
      (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne')
  rw [Finset.sum_congr rfl hterm]
  simp

/-- Two-sided resource-latency bounds on the minimum parallel scheduling latency $D_P^\star(T)$
for $P \ge 1$:
$$\max\left\{\mathrm{depth}(T), \left\lceil\frac{W(T)}{P}\right\rceil\right\} \le D_P^\star(T)
\le \sum_{\ell=1}^{\mathrm{depth}(T)} \left\lceil\frac{W_\ell}{P}\right\rceil.$$ -/
theorem rem_parallelism_latency {K : ℕ} (T : EMLTree K) {P : ℕ} (hP : 1 ≤ P) :
    max (depth T) ⌈(gateCount T : ℝ) / P⌉₊ ≤ minScheduleLatency T P ∧
      minScheduleLatency T P ≤ ∑ ℓ ∈ Finset.Icc 1 (depth T), ⌈(layerGateCount T ℓ : ℝ) / P⌉₊ := by
  have hnonempty : { L : ℕ | HasParallelSchedule T P L }.Nonempty :=
    ⟨totalLayerSlots T P, hasParallelSchedule_layer_slots T hP⟩
  refine ⟨?_, ?_⟩
  · refine le_csInf hnonempty fun L hL ↦ ?_
    exact max_le (depth_le_of_hasParallelSchedule hL)
      (ceil_gateCount_div_le_of_hasParallelSchedule hP hL)
  · exact csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ (hasParallelSchedule_layer_slots T hP)

/-- Sequential execution ($P = 1$) requires exactly $W(T)$ gate-evaluation intervals:
$D_1^\star(T) = W(T)$. -/
theorem minScheduleLatency_one {K : ℕ} (T : EMLTree K) :
    minScheduleLatency T 1 = gateCount T := by
  obtain ⟨hlow, hhigh⟩ := rem_parallelism_latency T (le_refl 1)
  have hceil_W : ⌈(gateCount T : ℝ) / (1 : ℕ)⌉₊ = gateCount T := by
    simp
  have hsum_1 : ∑ ℓ ∈ Finset.Icc 1 (depth T), ⌈(layerGateCount T ℓ : ℝ) / (1 : ℕ)⌉₊ =
      gateCount T := by
    simp_rw [Nat.cast_one, div_one, Nat.ceil_natCast]
    exact sum_layerGateCount_eq_gateCount T
  rw [hceil_W] at hlow
  rw [hsum_1] at hhigh
  exact le_antisymm hhigh ((le_max_right _ _).trans hlow)

/-- When at least as many parallel gates are available as the maximum layer width ($P \ge W_\ell$
for all $1 \le \ell \le \mathrm{depth}(T)$), the minimum schedule latency achieves the critical-path
bound: $D_P^\star(T) = \mathrm{depth}(T)$. -/
theorem minScheduleLatency_of_ge_max_layer {K : ℕ} (T : EMLTree K) {P : ℕ}
    (hP1 : 1 ≤ P) (hP : ∀ ℓ ∈ Finset.Icc 1 (depth T), layerGateCount T ℓ ≤ P) :
    minScheduleLatency T P = depth T := by
  obtain ⟨hlow, hhigh⟩ := rem_parallelism_latency T hP1
  have hsum_depth : ∑ ℓ ∈ Finset.Icc 1 (depth T), ⌈(layerGateCount T ℓ : ℝ) / P⌉₊ = depth T :=
    totalLayerSlots_eq_depth_of_le T hP1 hP
  rw [hsum_depth] at hhigh
  exact le_antisymm hhigh ((le_max_left _ _).trans hlow)

/-- Compiler characterization for an explicit real-admissible EML tree $T$ on a compact domain
$D \subseteq \mathbb{R}^K$: (i) every node range $F_p(D)$ is compact and every admissible
evaluation order evaluates $F_T(s)$ in $W(T) = |\mathcal{V}_{\mathrm{int}}(T)|$ gate invocations
with strictly positive right inputs, (ii) $\mathrm{depth}(T)$ is a critical-path lower bound on
parallel schedule latency achieved whenever $P \ge \max_\ell W_\ell$, and (iii) the node-wise
AWGN and coherent flat-fading scaling conditions guarantee all peak-power constraints on $D$. -/
theorem prop_compiler {K : ℕ} {T : EMLTree K} {D : Set (Fin K → ℝ)}
    (hD : IsCompact D) (hT : IsRealAdmissible T D) :
    (∀ p : EMLNode T, IsCompact (nodeEval p '' D)) ∧
      (∀ order : List (EMLInternalNode T), IsAdmissibleOrder T order →
        order.length = gateCount T ∧ gateCount T = Fintype.card (EMLInternalNode T) ∧
          ∀ s ∈ D,
            runSchedule (fun i ↦ nodeEval i.1 s) (fun _ u v ↦ eml u v) order .root = eval T s ∧
              ∀ q : EMLInternalNode T,
                0 < runSchedule (fun i ↦ nodeEval i.1 s) (fun _ u v ↦ eml u v) order
                  (rightChild q)) ∧
      ((∀ P L : ℕ, HasParallelSchedule T P L → depth T ≤ L) ∧
        (∀ P : ℕ, 1 ≤ P → (∀ ℓ ∈ Finset.Icc 1 (depth T), layerGateCount T ℓ ≤ P) →
          HasParallelSchedule T P (depth T))) ∧
      (∀ (a b c d P_L P_R A : EMLInternalNode T → ℝ),
        (∀ q, nodeEval (leftChild q) '' D ⊆ Set.Icc (a q) (b q)) →
        (∀ q, nodeEval (rightChild q) '' D ⊆ Set.Icc (c q) (d q)) →
        (∀ q, 0 < c q) → (∀ q, 0 < P_L q) → (∀ q, 0 < P_R q) → (∀ q, 0 < A q) →
        (∀ q, ENNReal.ofReal (A q) ≤
          awgnMaxScaling (P_L q) (P_R q) (b q) (intervalLogBound (c q) (d q))) →
        ∀ s ∈ D, ∀ q : EMLInternalNode T,
          awgnTxLeft (A q) (nodeEval (leftChild q) s) ^ 2 ≤ P_L q ∧
            awgnTxRight (A q) (nodeEval (rightChild q) s) ^ 2 ≤ P_R q) ∧
      (∀ (a b c d P_L P_R A : EMLInternalNode T → ℝ) (h_L h_R : EMLInternalNode T → ℂ),
        (∀ q, nodeEval (leftChild q) '' D ⊆ Set.Icc (a q) (b q)) →
        (∀ q, nodeEval (rightChild q) '' D ⊆ Set.Icc (c q) (d q)) →
        (∀ q, 0 < c q) → (∀ q, 0 < P_L q) → (∀ q, 0 < P_R q) → (∀ q, 0 < A q) →
        (∀ q, h_L q ≠ 0) → (∀ q, h_R q ≠ 0) →
        (∀ q, ENNReal.ofReal (A q) ≤
          fadingMaxScaling (P_L q) (P_R q) (b q) (intervalLogBound (c q) (d q))
            (h_L q) (h_R q)) →
        ∀ s ∈ D, ∀ q : EMLInternalNode T,
          ‖fadingTxLeft (A q) (nodeEval (leftChild q) s) (h_L q)‖ ^ 2 ≤ P_L q ∧
            ‖fadingTxRight (A q) (nodeEval (rightChild q) s) (h_R q)‖ ^ 2 ≤ P_R q) := by
  refine ⟨fun p ↦ isCompact_image_nodeEval hD hT p, ?_, ?_, ?_, ?_⟩
  · intro order hord
    refine ⟨length_eq_gateCount_of_isAdmissibleOrder hord,
      (card_internalNode_eq_gateCount T).symm, fun s hs ↦ ?_⟩
    refine ⟨runSchedule_exact_root_eq_eval hord s, fun q ↦ ?_⟩
    rw [runSchedule_exact_eq_nodeEval hord s (rightChild q)]
    exact hT s hs q
  · refine ⟨fun P L hsched ↦ depth_le_of_hasParallelSchedule hsched, fun P hP1 hP ↦ ?_⟩
    exact totalLayerSlots_eq_depth_of_le T hP1 hP ▸ hasParallelSchedule_layer_slots T hP1
  · intro a b c d P_L P_R A hI hJ hc hPL hPR hA hA_le
    exact prop_compiler_awgn hI hJ hc hPL hPR hA hA_le
  · intro a b c d P_L P_R A h_L h_R hI hJ hc hPL hPR hA hhL hhR hA_le
    exact prop_compiler_fading hI hJ hc hPL hPR hA hhL hhR hA_le

end Papers.arxiv_2607_16360
