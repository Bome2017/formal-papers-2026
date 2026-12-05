module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiyi Zhan, Dajun Huang, Lu Shi, Shaoshuai
   Zhang, "Revisiting Eigenvalue-Only Divide-and-Conquer Tridiagonal Eigensolver from
   Algorithmic Perspective", arXiv:2605.26599 (v1), https://arxiv.org/abs/2605.26599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2605_26599.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity, Tree Work Sums, and Workspace Bounds (`arXiv:2605.26599v1`)

Pass-count merge work model, merge-tree square and linear sums, balanced-tree `O(n log n)`
asymptotics, persistent boundary-row level storage, and CPU workspace query bounds for Ruiyi
Zhan, Dajun Huang, Lu Shi, and Shaoshuai Zhang, *"Reducing Internal State in Eigenvalue-Only
Divide-and-Conquer Tridiagonal Eigensolvers"* (arXiv listing title: *"Revisiting Eigenvalue-Only
Divide-and-Conquer Tridiagonal Eigensolver from Algorithmic Perspective"*), `arXiv:2605.26599v1`,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_26599.lazyMergeCost`, `Papers.arxiv_2605_26599.brNonrootMergeCost`,
  `Papers.arxiv_2605_26599.brRootMergeCost`, `Papers.arxiv_2605_26599.lazyMergeWork`,
  `Papers.arxiv_2605_26599.brSubtreeWork`, `Papers.arxiv_2605_26599.brRootWork`,
  `Papers.arxiv_2605_26599.totalLazyTreeWork`, `Papers.arxiv_2605_26599.totalBrSubtreeWork`,
  `Papers.arxiv_2605_26599.totalBrRootTreeWork`.
- `Papers.arxiv_2605_26599.MergeTree.internalSquareSum`, `MergeTree.nonrootSquareSum`,
  `MergeTree.internalLinearSum`, `MergeTree.activeLevelSizeSum`, `boundaryState_level_storage_le`.
- `Papers.arxiv_2605_26599.balancedMergeTree`, `balancedMergeTree_internalSquareSum`,
  `balancedMergeTree_nonrootSquareSum`, `balancedMergeTree_internalLinearSum`,
  `balanced_tree_work_savings`, `balanced_tree_work_asymptotics`.
- `Papers.arxiv_2605_26599.brRealWorkspace`, `brIntWorkspace`, `dlaed0RealWorkspace`,
  `dlaed0IntWorkspace`, `brRealWorkspace_lt_dlaed0`, `dlaed0RealWorkspace_gap_ge`,
  `brIntWorkspace_lt_dlaed0`, `brRealWorkspace_isBigO`, `brIntWorkspace_isBigO`.

## Source correspondence

- `sections/method.tex` lines 142–197: `\eqref{eq:lazy-merge-cost}`, `\eqref{eq:br-nonroot-cost}`,
  `\eqref{eq:br-root-cost}`, `\eqref{eq:tree-square-sum}`, balanced-tree `O(n log n)` merge-path
  expansions (lines 176–194), and `O(n)` persistent boundary storage (line 196).
- `sections/implementation.tex` Section 4.2 line 50 and `sections/experiments.tex` Section 5.3
  lines 31–50: workspace query formulas and comparisons.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26599

/-! ### Pass-count merge costs, tree sums, and active level storage -/

/-- Leading quadratic pass-count cost `(c_sec + c_rep + 4) K²` of a lazy-replay merge. -/
def lazyMergeCost (c_sec c_rep : ℝ) (K : ℕ) : ℝ := (c_sec + c_rep + 4) * (K : ℝ) ^ 2
theorem lazyMergeCost_def :
    lazyMergeCost = fun c_sec c_rep (K : ℕ) ↦ (c_sec + c_rep + 4) * (K : ℝ) ^ 2 := by rfl
@[simp, grind =] theorem lazyMergeCost_apply (c_sec c_rep : ℝ) (K : ℕ) :
    lazyMergeCost c_sec c_rep K = (c_sec + c_rep + 4) * (K : ℝ) ^ 2 := by rfl

/-- Leading quadratic pass-count cost `(c_sec + 4) K²` of a non-root boundary-row merge. -/
def brNonrootMergeCost (c_sec : ℝ) (K : ℕ) : ℝ := (c_sec + 4) * (K : ℝ) ^ 2
theorem brNonrootMergeCost_def :
    brNonrootMergeCost = fun c_sec (K : ℕ) ↦ (c_sec + 4) * (K : ℝ) ^ 2 := by rfl
@[simp, grind =] theorem brNonrootMergeCost_apply (c_sec : ℝ) (K : ℕ) :
    brNonrootMergeCost c_sec K = (c_sec + 4) * (K : ℝ) ^ 2 := by rfl

/-- Leading quadratic pass-count cost `c_sec K²` of the root boundary-row merge. -/
def brRootMergeCost (c_sec : ℝ) (K : ℕ) : ℝ := c_sec * (K : ℝ) ^ 2
theorem brRootMergeCost_def :
    brRootMergeCost = fun c_sec (K : ℕ) ↦ c_sec * (K : ℝ) ^ 2 := by rfl
@[simp, grind =] theorem brRootMergeCost_apply (c_sec : ℝ) (K : ℕ) :
    brRootMergeCost c_sec K = c_sec * (K : ℝ) ^ 2 := by rfl

/-- Single non-root merge leading-work savings `c_rep K²` relative to lazy replay. -/
theorem lazyMergeCost_sub_brNonroot (c_sec c_rep : ℝ) (K : ℕ) :
    lazyMergeCost c_sec c_rep K - brNonrootMergeCost c_sec K = c_rep * (K : ℝ) ^ 2 := by
  simp only [lazyMergeCost_apply, brNonrootMergeCost_apply]; ring

/-- Root merge leading-work savings `4 K²` relative to a non-root boundary-row merge. -/
theorem brNonroot_sub_brRoot (c_sec : ℝ) (K : ℕ) :
    brNonrootMergeCost c_sec K - brRootMergeCost c_sec K = 4 * (K : ℝ) ^ 2 := by
  simp only [brNonrootMergeCost_apply, brRootMergeCost_apply]; ring

/-- Sum of `K²` over all internal merge nodes of `t : MergeTree`. -/
def MergeTree.internalSquareSum : MergeTree → ℕ
  | .leaf _ _ _ => 0
  | .node l r _ => (l.size + r.size) ^ 2 + l.internalSquareSum + r.internalSquareSum
@[simp, grind =] theorem MergeTree.internalSquareSum_leaf (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) : (MergeTree.leaf n hn mat).internalSquareSum = 0 := by rfl
@[simp, grind =] theorem MergeTree.internalSquareSum_node (l r : MergeTree) (rho : ℝ) :
    (MergeTree.node l r rho).internalSquareSum =
      (l.size + r.size) ^ 2 + l.internalSquareSum + r.internalSquareSum := by rfl

/-- Sum of `K²` over all non-root internal merge nodes of `t : MergeTree`. -/
def MergeTree.nonrootSquareSum : MergeTree → ℕ
  | .leaf _ _ _ => 0
  | .node l r _ => l.internalSquareSum + r.internalSquareSum
@[simp, grind =] theorem MergeTree.nonrootSquareSum_leaf (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) : (MergeTree.leaf n hn mat).nonrootSquareSum = 0 := by rfl
@[simp, grind =] theorem MergeTree.nonrootSquareSum_node (l r : MergeTree) (p : ℝ) :
    (MergeTree.node l r p).nonrootSquareSum = l.internalSquareSum + r.internalSquareSum := by rfl

/-- Decomposition of `internalSquareSum` into root square plus non-root internal square sum. -/
theorem internalSquareSum_eq_root_add_nonroot (l r : MergeTree) (rho : ℝ) :
    (MergeTree.node l r rho).internalSquareSum =
      (l.size + r.size) ^ 2 + (MergeTree.node l r rho).nonrootSquareSum := by simp [Nat.add_assoc]

/-- Sum of linear merge dimensions `K` over all internal merge nodes of `t : MergeTree`. -/
def MergeTree.internalLinearSum : MergeTree → ℕ
  | .leaf _ _ _ => 0
  | .node l r _ => (l.size + r.size) + l.internalLinearSum + r.internalLinearSum
@[simp, grind =] theorem MergeTree.internalLinearSum_leaf (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) : (MergeTree.leaf n hn mat).internalLinearSum = 0 := by rfl
@[simp, grind =] theorem MergeTree.internalLinearSum_node (l r : MergeTree) (rho : ℝ) :
    (MergeTree.node l r rho).internalLinearSum =
      (l.size + r.size) + l.internalLinearSum + r.internalLinearSum := by rfl

/-- Sum of active subproblem dimensions at depth `d` of `t : MergeTree`. -/
def MergeTree.activeLevelSizeSum : ℕ → MergeTree → ℕ
  | 0, t => t.size
  | _ + 1, .leaf _ _ _ => 0
  | d + 1, .node l r _ => l.activeLevelSizeSum d + r.activeLevelSizeSum d
@[simp, grind =] theorem MergeTree.activeLevelSizeSum_zero (t : MergeTree) :
    t.activeLevelSizeSum 0 = t.size := by rfl
@[simp, grind =] theorem MergeTree.activeLevelSizeSum_succ_leaf (d n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) :
    (MergeTree.leaf n hn mat).activeLevelSizeSum (d + 1) = 0 := by rfl
@[simp, grind =] theorem MergeTree.activeLevelSizeSum_succ_node (d : ℕ) (l r : MergeTree)
    (rho : ℝ) : (MergeTree.node l r rho).activeLevelSizeSum (d + 1) =
      l.activeLevelSizeSum d + r.activeLevelSizeSum d := by rfl

/-- Sum of active subproblem dimensions at any depth `d` is bounded by `t.size`. -/
theorem activeLevelSizeSum_le_size :
    ∀ (t : MergeTree) (d : ℕ), t.activeLevelSizeSum d ≤ t.size
  | _, 0 => le_rfl
  | .leaf _ _ _, _ + 1 => Nat.zero_le _
  | .node l r _, d + 1 =>
      Nat.add_le_add (activeLevelSizeSum_le_size l d) (activeLevelSizeSum_le_size r d)

/-- Persistent boundary-row storage (`2 * K` entries per active node) is at most `2 * t.size`. -/
theorem boundaryState_level_storage_le (t : MergeTree) (d : ℕ) :
    2 * t.activeLevelSizeSum d ≤ 2 * t.size :=
  Nat.mul_le_mul_left 2 (activeLevelSizeSum_le_size t d)

/-- Recursive leading quadratic merge-path work of lazy-replay divide-and-conquer on `t`. -/
def lazyMergeWork (c_sec c_rep : ℝ) : MergeTree → ℝ
  | .leaf _ _ _ => 0
  | .node l r _ => lazyMergeCost c_sec c_rep (l.size + r.size) +
      lazyMergeWork c_sec c_rep l + lazyMergeWork c_sec c_rep r
@[simp, grind =] theorem lazyMergeWork_leaf (c_sec c_rep : ℝ) (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) : lazyMergeWork c_sec c_rep (.leaf n hn mat) = 0 := by rfl
@[grind =] theorem lazyMergeWork_node (c_sec c_rep : ℝ) (l r : MergeTree) (rho : ℝ) :
    lazyMergeWork c_sec c_rep (.node l r rho) = lazyMergeCost c_sec c_rep (l.size + r.size) +
      lazyMergeWork c_sec c_rep l + lazyMergeWork c_sec c_rep r := by rfl

/-- Recursive leading quadratic merge-path work of a non-root boundary-row subtree `t`. -/
def brSubtreeWork (c_sec : ℝ) : MergeTree → ℝ
  | .leaf _ _ _ => 0
  | .node l r _ => brNonrootMergeCost c_sec (l.size + r.size) +
      brSubtreeWork c_sec l + brSubtreeWork c_sec r
@[simp, grind =] theorem brSubtreeWork_leaf (c_sec : ℝ) (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) : brSubtreeWork c_sec (.leaf n hn mat) = 0 := by rfl
@[grind =] theorem brSubtreeWork_node (c_sec : ℝ) (l r : MergeTree) (rho : ℝ) :
    brSubtreeWork c_sec (.node l r rho) = brNonrootMergeCost c_sec (l.size + r.size) +
      brSubtreeWork c_sec l + brSubtreeWork c_sec r := by rfl

/-- Recursive leading quadratic merge-path work of root boundary-row divide-and-conquer on `t`. -/
def brRootWork (c_sec : ℝ) : MergeTree → ℝ
  | .leaf _ _ _ => 0
  | .node l r _ => brRootMergeCost c_sec (l.size + r.size) +
      brSubtreeWork c_sec l + brSubtreeWork c_sec r
@[simp, grind =] theorem brRootWork_leaf (c_sec : ℝ) (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) : brRootWork c_sec (.leaf n hn mat) = 0 := by rfl
@[grind =] theorem brRootWork_node (c_sec : ℝ) (l r : MergeTree) (rho : ℝ) :
    brRootWork c_sec (.node l r rho) = brRootMergeCost c_sec (l.size + r.size) +
      brSubtreeWork c_sec l + brSubtreeWork c_sec r := by rfl

/-- Closed-form expression for `lazyMergeWork` in terms of `t.internalSquareSum`. -/
theorem lazyMergeWork_eq (c_sec c_rep : ℝ) :
    ∀ t : MergeTree, lazyMergeWork c_sec c_rep t = (c_sec + c_rep + 4) * (t.internalSquareSum : ℝ)
  | .leaf _ _ _ => by simp
  | .node l r _ => by
      rw [lazyMergeWork_node, lazyMergeWork_eq c_sec c_rep l, lazyMergeWork_eq c_sec c_rep r,
        lazyMergeCost_apply]
      simp only [MergeTree.internalSquareSum_node, Nat.cast_add, Nat.cast_pow]; ring

/-- Closed-form expression for `brSubtreeWork` in terms of `t.internalSquareSum`. -/
theorem brSubtreeWork_eq (c_sec : ℝ) :
    ∀ t : MergeTree, brSubtreeWork c_sec t = (c_sec + 4) * (t.internalSquareSum : ℝ)
  | .leaf _ _ _ => by simp
  | .node l r _ => by
      rw [brSubtreeWork_node, brSubtreeWork_eq c_sec l, brSubtreeWork_eq c_sec r,
        brNonrootMergeCost_apply]
      simp only [MergeTree.internalSquareSum_node, Nat.cast_add, Nat.cast_pow]; ring

/-- Closed-form expression for `brRootWork` at an internal root `.node l r rho`. -/
theorem brRootWork_node_eq (c_sec : ℝ) (l r : MergeTree) (rho : ℝ) :
    brRootWork c_sec (.node l r rho) = c_sec * ((l.size + r.size : ℕ) : ℝ) ^ 2 +
      (c_sec + 4) * ((MergeTree.node l r rho).nonrootSquareSum : ℝ) := by
  rw [brRootWork_node, brRootMergeCost_apply, brSubtreeWork_eq, brSubtreeWork_eq]
  simp only [MergeTree.nonrootSquareSum_node, Nat.cast_add]; ring

/-- Exact leading-work savings `(c_rep + 4) K_root² + c_rep ∑_{nonroot} K²` on any merge tree. -/
theorem lazyMergeWork_sub_brRootWork (c_sec c_rep : ℝ) (l r : MergeTree) (rho : ℝ) :
    lazyMergeWork c_sec c_rep (.node l r rho) - brRootWork c_sec (.node l r rho) =
      (c_rep + 4) * ((l.size + r.size : ℕ) : ℝ) ^ 2 +
        c_rep * ((MergeTree.node l r rho).nonrootSquareSum : ℝ) := by
  rw [lazyMergeWork_eq, brRootWork_node_eq, internalSquareSum_eq_root_add_nonroot]
  simp only [Nat.cast_add, Nat.cast_pow]; ring

/-- Total lazy-replay merge-path work summing `lazyMergeCost c_sec c_rep K + remLazy K`. -/
def totalLazyTreeWork (c_sec c_rep : ℝ) (remLazy : ℕ → ℝ) : MergeTree → ℝ
  | .leaf _ _ _ => 0
  | .node l r _ => (lazyMergeCost c_sec c_rep (l.size + r.size) + remLazy (l.size + r.size)) +
      totalLazyTreeWork c_sec c_rep remLazy l + totalLazyTreeWork c_sec c_rep remLazy r
@[simp, grind =] theorem totalLazyTreeWork_leaf (c_sec c_rep : ℝ) (remLazy : ℕ → ℝ)
    (n : ℕ) (hn : 0 < n) (mat : Matrix (Fin n) (Fin n) ℝ) :
    totalLazyTreeWork c_sec c_rep remLazy (.leaf n hn mat) = 0 := by rfl
@[grind =] theorem totalLazyTreeWork_node (c_sec c_rep : ℝ) (remLazy : ℕ → ℝ)
    (l r : MergeTree) (rho : ℝ) : totalLazyTreeWork c_sec c_rep remLazy (.node l r rho) =
      (lazyMergeCost c_sec c_rep (l.size + r.size) + remLazy (l.size + r.size)) +
        totalLazyTreeWork c_sec c_rep remLazy l +
        totalLazyTreeWork c_sec c_rep remLazy r := by rfl

/-- Non-root boundary-row subtree work summing `brNonrootMergeCost c_sec K + remNonroot K`. -/
def totalBrSubtreeWork (c_sec : ℝ) (remNonroot : ℕ → ℝ) : MergeTree → ℝ
  | .leaf _ _ _ => 0
  | .node l r _ => (brNonrootMergeCost c_sec (l.size + r.size) + remNonroot (l.size + r.size)) +
      totalBrSubtreeWork c_sec remNonroot l + totalBrSubtreeWork c_sec remNonroot r
@[simp, grind =] theorem totalBrSubtreeWork_leaf (c_sec : ℝ) (remNonroot : ℕ → ℝ)
    (n : ℕ) (hn : 0 < n) (mat : Matrix (Fin n) (Fin n) ℝ) :
    totalBrSubtreeWork c_sec remNonroot (.leaf n hn mat) = 0 := by rfl
@[grind =] theorem totalBrSubtreeWork_node (c_sec : ℝ) (remNonroot : ℕ → ℝ)
    (l r : MergeTree) (rho : ℝ) : totalBrSubtreeWork c_sec remNonroot (.node l r rho) =
      (brNonrootMergeCost c_sec (l.size + r.size) + remNonroot (l.size + r.size)) +
        totalBrSubtreeWork c_sec remNonroot l + totalBrSubtreeWork c_sec remNonroot r := by rfl

/-- Total root boundary-row tree work with `remRoot` at the root and `remNonroot` below. -/
def totalBrRootTreeWork (c_sec : ℝ) (remNonroot remRoot : ℕ → ℝ) : MergeTree → ℝ
  | .leaf _ _ _ => 0
  | .node l r _ => (brRootMergeCost c_sec (l.size + r.size) + remRoot (l.size + r.size)) +
      totalBrSubtreeWork c_sec remNonroot l + totalBrSubtreeWork c_sec remNonroot r
@[simp, grind =] theorem totalBrRootTreeWork_leaf (c_sec : ℝ) (remNonroot remRoot : ℕ → ℝ)
    (n : ℕ) (hn : 0 < n) (mat : Matrix (Fin n) (Fin n) ℝ) :
    totalBrRootTreeWork c_sec remNonroot remRoot (.leaf n hn mat) = 0 := by rfl
@[grind =] theorem totalBrRootTreeWork_node (c_sec : ℝ) (remNonroot remRoot : ℕ → ℝ)
    (l r : MergeTree) (rho : ℝ) :
    totalBrRootTreeWork c_sec remNonroot remRoot (.node l r rho) =
      (brRootMergeCost c_sec (l.size + r.size) + remRoot (l.size + r.size)) +
        totalBrSubtreeWork c_sec remNonroot l + totalBrSubtreeWork c_sec remNonroot r := by rfl

private def treeRemSum (rem : ℕ → ℝ) : MergeTree → ℝ
  | .leaf _ _ _ => 0
  | .node l r _ => rem (l.size + r.size) + treeRemSum rem l + treeRemSum rem r

private theorem totalLazyTreeWork_eq_add_rem (c_sec c_rep : ℝ) (remLazy : ℕ → ℝ) :
    ∀ t : MergeTree, totalLazyTreeWork c_sec c_rep remLazy t =
      lazyMergeWork c_sec c_rep t + treeRemSum remLazy t
  | .leaf _ _ _ => by simp [treeRemSum]
  | .node l r _ => by
      rw [totalLazyTreeWork_node, lazyMergeWork_node, treeRemSum,
        totalLazyTreeWork_eq_add_rem c_sec c_rep remLazy l,
        totalLazyTreeWork_eq_add_rem c_sec c_rep remLazy r]; ring

private theorem totalBrSubtreeWork_eq_add_rem (c_sec : ℝ) (remNonroot : ℕ → ℝ) :
    ∀ t : MergeTree, totalBrSubtreeWork c_sec remNonroot t =
      brSubtreeWork c_sec t + treeRemSum remNonroot t
  | .leaf _ _ _ => by simp [treeRemSum]
  | .node l r _ => by
      rw [totalBrSubtreeWork_node, brSubtreeWork_node, treeRemSum,
        totalBrSubtreeWork_eq_add_rem c_sec remNonroot l,
        totalBrSubtreeWork_eq_add_rem c_sec remNonroot r]; ring

private theorem abs_treeRemSum_le {rem : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ K : ℕ, 1 ≤ K → |rem K| ≤ C * (K : ℝ)) :
    ∀ u : MergeTree, |treeRemSum rem u| ≤ C * (u.internalLinearSum : ℝ)
  | .leaf _ _ _ => by simp [treeRemSum]
  | .node l r _ => by
      have hK_pos : 1 ≤ l.size + r.size := by have := l.pos_size; omega
      have hK := hbound (l.size + r.size) hK_pos; push_cast at hK
      have ihL := abs_treeRemSum_le hC hbound l
      have ihR := abs_treeRemSum_le hC hbound r
      have htri1 := abs_add_le (rem (l.size + r.size) + treeRemSum rem l) (treeRemSum rem r)
      have htri2 := abs_add_le (rem (l.size + r.size)) (treeRemSum rem l)
      dsimp only [treeRemSum]; simp only [MergeTree.internalLinearSum_node, Nat.cast_add]; linarith

/-! ### Balanced binary merge trees, exact node sums, and `O(n log n)` work asymptotics -/

/-- Full balanced binary `MergeTree` of height `h` and uniform leaf dimension `b > 0`. -/
def balancedMergeTree (b : ℕ) (hb : 0 < b) (leafMat : Matrix (Fin b) (Fin b) ℝ)
    (rho : ℝ) : ℕ → MergeTree
  | 0 => .leaf b hb leafMat
  | h + 1 => let c := balancedMergeTree b hb leafMat rho h; .node c c rho
@[simp, grind =] theorem balancedMergeTree_zero (b : ℕ) (hb : 0 < b)
    (leafMat : Matrix (Fin b) (Fin b) ℝ) (rho : ℝ) :
    balancedMergeTree b hb leafMat rho 0 = .leaf b hb leafMat := by rfl
theorem balancedMergeTree_succ (b : ℕ) (hb : 0 < b) (leafMat : Matrix (Fin b) (Fin b) ℝ)
    (rho : ℝ) (h : ℕ) : balancedMergeTree b hb leafMat rho (h + 1) =
      .node (balancedMergeTree b hb leafMat rho h)
        (balancedMergeTree b hb leafMat rho h) rho := by rfl

/-- Total matrix dimension `b * 2^h` of `balancedMergeTree b hb leafMat rho h`. -/
@[simp, grind =] theorem balancedMergeTree_size (b : ℕ) (hb : 0 < b)
    (leafMat : Matrix (Fin b) (Fin b) ℝ) (rho : ℝ) (h : ℕ) :
    (balancedMergeTree b hb leafMat rho h).size = b * 2 ^ h := by
  induction h with
  | zero => simp
  | succ k ih => rw [balancedMergeTree_succ, MergeTree.size_node, ih, pow_succ]; ring

private theorem balancedMergeTree_internalSquareSum_aux (b : ℕ) (hb : 0 < b)
    (leafMat : Matrix (Fin b) (Fin b) ℝ) (rho : ℝ) (h : ℕ) :
    (balancedMergeTree b hb leafMat rho h).internalSquareSum + 2 * b * (b * 2 ^ h) =
      2 * (b * 2 ^ h) ^ 2 := by
  induction h with
  | zero => simp only [balancedMergeTree_zero, MergeTree.internalSquareSum_leaf]; ring
  | succ k ih =>
      rw [balancedMergeTree_succ, MergeTree.internalSquareSum_node, balancedMergeTree_size]
      have hid : (b * 2 ^ k + b * 2 ^ k) ^ 2 +
          (balancedMergeTree b hb leafMat rho k).internalSquareSum +
          (balancedMergeTree b hb leafMat rho k).internalSquareSum + 2 * b * (b * 2 ^ (k + 1)) =
          4 * (b * 2 ^ k) ^ 2 +
            2 * ((balancedMergeTree b hb leafMat rho k).internalSquareSum +
              2 * b * (b * 2 ^ k)) := by rw [pow_succ']; ring
      rw [hid, ih, pow_succ']; ring

/-- Exact internal square-sum identity `∑_{internal} K² = 2 n² - 2 b n` for `n = b * 2^h`. -/
theorem balancedMergeTree_internalSquareSum (b : ℕ) (hb : 0 < b)
    (leafMat : Matrix (Fin b) (Fin b) ℝ) (rho : ℝ) (h : ℕ) :
    ((balancedMergeTree b hb leafMat rho h).internalSquareSum : ℝ) =
      2 * ((b * 2 ^ h : ℕ) : ℝ) ^ 2 - 2 * (b : ℝ) * ((b * 2 ^ h : ℕ) : ℝ) := by
  have hr : ((balancedMergeTree b hb leafMat rho h).internalSquareSum : ℝ) +
      2 * (b : ℝ) * ((b * 2 ^ h : ℕ) : ℝ) = 2 * ((b * 2 ^ h : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast balancedMergeTree_internalSquareSum_aux b hb leafMat rho h
  linarith

/-- Exact non-root square-sum identity `∑_{nonroot} K² = n² - 2 b n` for `n = b * 2^(h+1)`. -/
theorem balancedMergeTree_nonrootSquareSum (b : ℕ) (hb : 0 < b)
    (leafMat : Matrix (Fin b) (Fin b) ℝ) (rho : ℝ) (h : ℕ) :
    ((balancedMergeTree b hb leafMat rho (h + 1)).nonrootSquareSum : ℝ) =
      ((b * 2 ^ (h + 1) : ℕ) : ℝ) ^ 2 - 2 * (b : ℝ) * ((b * 2 ^ (h + 1) : ℕ) : ℝ) := by
  rw [balancedMergeTree_succ, MergeTree.nonrootSquareSum_node, Nat.cast_add,
    balancedMergeTree_internalSquareSum]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ']; ring

/-- Exact internal linear-sum identity `∑_{internal} K = h * (b * 2^h)` on `balancedMergeTree`. -/
@[simp, grind =] theorem balancedMergeTree_internalLinearSum (b : ℕ) (hb : 0 < b)
    (leafMat : Matrix (Fin b) (Fin b) ℝ) (rho : ℝ) (h : ℕ) :
    (balancedMergeTree b hb leafMat rho h).internalLinearSum = h * (b * 2 ^ h) := by
  induction h with
  | zero => simp
  | succ k ih =>
      rw [balancedMergeTree_succ, MergeTree.internalLinearSum_node, balancedMergeTree_size,
        ih, pow_succ]; ring

/-- Closed-form leading quadratic merge work and savings on `balancedMergeTree` (`h + 1`). -/
theorem balanced_tree_work_savings (c_sec c_rep : ℝ) (b : ℕ) (hb : 0 < b)
    (leafMat : Matrix (Fin b) (Fin b) ℝ) (rho : ℝ) (h : ℕ) :
    let t := balancedMergeTree b hb leafMat rho (h + 1)
    let n : ℝ := (t.size : ℝ)
    lazyMergeWork c_sec c_rep t =
        (2 * c_sec + 2 * c_rep + 8) * n ^ 2 - 2 * (b : ℝ) * (c_sec + c_rep + 4) * n ∧
      brRootWork c_sec t =
        (2 * c_sec + 4) * n ^ 2 - 2 * (b : ℝ) * (c_sec + 4) * n ∧
      lazyMergeWork c_sec c_rep t - brRootWork c_sec t =
        (2 * c_rep + 4) * n ^ 2 - 2 * (b : ℝ) * c_rep * n := by
  intro t n
  set child := balancedMergeTree b hb leafMat rho h
  have ht : t = MergeTree.node child child rho := balancedMergeTree_succ b hb leafMat rho h
  have hchild_sz : (child.size : ℝ) = (b : ℝ) * (2 : ℝ) ^ h := by
    rw [balancedMergeTree_size]; push_cast; rfl
  have hnode_sz : n = (b : ℝ) * (2 : ℝ) ^ (h + 1) := by
    dsimp only [n, t]; rw [balancedMergeTree_size]; push_cast; rfl
  have h1 : lazyMergeWork c_sec c_rep t =
      (2 * c_sec + 2 * c_rep + 8) * n ^ 2 - 2 * (b : ℝ) * (c_sec + c_rep + 4) * n := by
    dsimp only [t]; rw [lazyMergeWork_eq, balancedMergeTree_internalSquareSum, hnode_sz]
    push_cast; ring
  have h2 : brRootWork c_sec t =
      (2 * c_sec + 4) * n ^ 2 - 2 * (b : ℝ) * (c_sec + 4) * n := by
    rw [ht, brRootWork_node_eq, ← ht]; dsimp only [t]
    rw [balancedMergeTree_nonrootSquareSum, hnode_sz]; push_cast; rw [hchild_sz]; ring
  exact ⟨h1, h2, by rw [h1, h2]; ring⟩

private theorem linear_bound_of_isBigO {rem : ℕ → ℝ}
    (hrem : rem =O[Filter.atTop] (fun K : ℕ ↦ (K : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → |rem K| ≤ C * (K : ℝ) := by
  obtain ⟨c, hc0, hc⟩ := hrem.exists_nonneg
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  let M : ℝ := ∑ j ∈ Finset.range N, |rem j|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨c + M, add_nonneg hc0 hM0, fun K hK1 ↦ ?_⟩
  have hK_real : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := by positivity
  by_cases hKN : K < N
  · have hleM := Finset.single_le_sum (fun j _ ↦ abs_nonneg (rem j)) (Finset.mem_range.mpr hKN)
    have hMK : M ≤ M * (K : ℝ) := by simpa using mul_le_mul_of_nonneg_left hK_real hM0
    nlinarith
  · have hKc := hN K (le_of_not_gt hKN)
    simp only [Real.norm_eq_abs, Nat.abs_cast] at hKc; nlinarith

private theorem linear_plus_tree_rem_isBigO (b : ℕ) (hb : 0 < b)
    (leafMat : Matrix (Fin b) (Fin b) ℝ) (rho : ℝ) {f remSeq : ℕ → ℝ} (D C : ℝ) (hC : 0 ≤ C)
    (hrem : ∀ h : ℕ, |remSeq h| ≤
      C * ((balancedMergeTree b hb leafMat rho (h + 1)).internalLinearSum : ℝ))
    (hf : ∀ h : ℕ,
      f h = D * ((balancedMergeTree b hb leafMat rho (h + 1)).size : ℝ) + remSeq h) :
    f =O[Filter.atTop] fun h : ℕ ↦
      ((balancedMergeTree b hb leafMat rho (h + 1)).size : ℝ) *
        Real.log ((balancedMergeTree b hb leafMat rho (h + 1)).size : ℝ) := by
  let A : ℝ := |D| + C
  have hA : 0 ≤ A := add_nonneg (abs_nonneg D) hC
  refine Asymptotics.IsBigO.of_bound (A * (1 / Real.log 2))
    (Filter.Eventually.of_forall fun h ↦ ?_)
  set n : ℝ := ((balancedMergeTree b hb leafMat rho (h + 1)).size : ℝ)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (h + 1) := by positivity
  have hn_eq : n = (b : ℝ) * (2 : ℝ) ^ (h + 1) := by
    dsimp only [n]; rw [balancedMergeTree_size]; push_cast; rfl
  have hn_ge_pow : (2 : ℝ) ^ (h + 1) ≤ n := by rw [hn_eq]; nlinarith
  have hn_nonneg : 0 ≤ n := le_trans (le_of_lt hpow_pos) hn_ge_pow
  have hh1 : (1 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos h
  have hlin : ((balancedMergeTree b hb leafMat rho (h + 1)).internalLinearSum : ℝ) =
      ((h + 1 : ℕ) : ℝ) * n := by
    dsimp only [n]; rw [balancedMergeTree_internalLinearSum, balancedMergeTree_size]
    push_cast; rfl
  have hrem_h := hrem h; rw [hlin] at hrem_h
  have hDn : |D * n| ≤ |D| * (((h + 1 : ℕ) : ℝ) * n) := by
    rw [abs_mul, abs_of_nonneg hn_nonneg]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg D)
  have hf_abs : |f h| ≤ A * (((h + 1 : ℕ) : ℝ) * n) := by
    rw [hf h]; exact le_trans (abs_add_le _ _) (by dsimp only [A]; linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : ((h + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    have hlp := Real.log_le_log hpow_pos hn_ge_pow; rwa [Real.log_pow] at hlp
  have hlog_nonneg : 0 ≤ Real.log n := le_trans (by positivity) hlog_ge
  have hh_le : ((h + 1 : ℕ) : ℝ) ≤ (1 / Real.log 2) * Real.log n := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2_pos]; exact hlog_ge
  have hprod : ((h + 1 : ℕ) : ℝ) * n ≤ (1 / Real.log 2) * (n * Real.log n) := by
    calc ((h + 1 : ℕ) * n : ℝ) ≤ ((1 / Real.log 2) * Real.log n) * n :=
          mul_le_mul_of_nonneg_right hh_le hn_nonneg
      _ = (1 / Real.log 2) * (n * Real.log n) := by ring
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn_nonneg hlog_nonneg)]
  calc |f h| ≤ A * (((h + 1 : ℕ) : ℝ) * n) := hf_abs
    _ ≤ A * ((1 / Real.log 2) * (n * Real.log n)) := mul_le_mul_of_nonneg_left hprod hA
    _ = A * (1 / Real.log 2) * (n * Real.log n) := by ring

/-- Asymptotic balanced-tree merge-path expansions with `O(n log n)` linear-pass remainders
whenever the per-merge linear remainders `remLazy`, `remNonroot`, and `remRoot` are `O(K)`. -/
theorem balanced_tree_work_asymptotics (c_sec c_rep : ℝ) (b : ℕ) (hb : 0 < b)
    (leafMat : Matrix (Fin b) (Fin b) ℝ) (rho : ℝ)
    {remLazy remNonroot remRoot : ℕ → ℝ}
    (hLazy : remLazy =O[Filter.atTop] (fun K : ℕ ↦ (K : ℝ)))
    (hNonroot : remNonroot =O[Filter.atTop] (fun K : ℕ ↦ (K : ℝ)))
    (hRoot : remRoot =O[Filter.atTop] (fun K : ℕ ↦ (K : ℝ))) :
    let t : ℕ → MergeTree := fun h ↦ balancedMergeTree b hb leafMat rho (h + 1)
    let n : ℕ → ℝ := fun h ↦ ((t h).size : ℝ)
    ((fun h : ℕ ↦ totalLazyTreeWork c_sec c_rep remLazy (t h) -
        (2 * c_sec + 2 * c_rep + 8) * (n h) ^ 2) =O[Filter.atTop]
      (fun h : ℕ ↦ n h * Real.log (n h))) ∧
    ((fun h : ℕ ↦ totalBrRootTreeWork c_sec remNonroot remRoot (t h) -
        (2 * c_sec + 4) * (n h) ^ 2) =O[Filter.atTop]
      (fun h : ℕ ↦ n h * Real.log (n h))) ∧
    ((fun h : ℕ ↦ (totalLazyTreeWork c_sec c_rep remLazy (t h) -
          totalBrRootTreeWork c_sec remNonroot remRoot (t h)) -
        (2 * c_rep + 4) * (n h) ^ 2) =O[Filter.atTop]
      (fun h : ℕ ↦ n h * Real.log (n h))) := by
  intro t n
  obtain ⟨CL, hCL0, hCL⟩ := linear_bound_of_isBigO hLazy
  obtain ⟨CN, hCN0, hCN⟩ := linear_bound_of_isBigO hNonroot
  obtain ⟨CR, hCR0, hCR⟩ := linear_bound_of_isBigO hRoot
  have hLazyBigO : (fun h : ℕ ↦ totalLazyTreeWork c_sec c_rep remLazy (t h) -
      (2 * c_sec + 2 * c_rep + 8) * (n h) ^ 2) =O[Filter.atTop]
      (fun h : ℕ ↦ n h * Real.log (n h)) := by
    refine linear_plus_tree_rem_isBigO b hb leafMat rho
      (-(2 * (b : ℝ) * (c_sec + c_rep + 4))) CL hCL0
      (fun h ↦ abs_treeRemSum_le hCL0 hCL (t h)) fun h ↦ ?_
    have hsav := (balanced_tree_work_savings c_sec c_rep b hb leafMat rho h).1
    have htot := totalLazyTreeWork_eq_add_rem c_sec c_rep remLazy (t h)
    dsimp only [t, n] at hsav htot ⊢; linarith
  have hBrBigO : (fun h : ℕ ↦ totalBrRootTreeWork c_sec remNonroot remRoot (t h) -
      (2 * c_sec + 4) * (n h) ^ 2) =O[Filter.atTop]
      (fun h : ℕ ↦ n h * Real.log (n h)) := by
    let remBr : ℕ → ℝ := fun h ↦
      let c := balancedMergeTree b hb leafMat rho h
      remRoot (c.size + c.size) + treeRemSum remNonroot c + treeRemSum remNonroot c
    refine linear_plus_tree_rem_isBigO b hb leafMat rho
      (-(2 * (b : ℝ) * (c_sec + 4))) (CR + CN) (add_nonneg hCR0 hCN0)
      (remSeq := remBr) (fun h ↦ ?_) (fun h ↦ ?_)
    · set c := balancedMergeTree b hb leafMat rho h
      have hK_pos : 1 ≤ c.size + c.size := by have := c.pos_size; omega
      have hremR := hCR (c.size + c.size) hK_pos; push_cast at hremR
      have hremN := abs_treeRemSum_le hCN0 hCN c
      have htri1 := abs_add_le (remRoot (c.size + c.size) + treeRemSum remNonroot c)
        (treeRemSum remNonroot c)
      have htri2 := abs_add_le (remRoot (c.size + c.size)) (treeRemSum remNonroot c)
      have hpos1 : (0 : ℝ) ≤ (c.size : ℝ) := by positivity
      have hpos2 : (0 : ℝ) ≤ (c.internalLinearSum : ℝ) := by positivity
      rw [balancedMergeTree_succ, MergeTree.internalLinearSum_node]; push_cast
      dsimp only [remBr]; nlinarith
    · set c := balancedMergeTree b hb leafMat rho h
      have ht : t h = .node c c rho := balancedMergeTree_succ b hb leafMat rho h
      have hsav := (balanced_tree_work_savings c_sec c_rep b hb leafMat rho h).2.1
      have htot : totalBrRootTreeWork c_sec remNonroot remRoot (t h) =
          brRootWork c_sec (t h) + remBr h := by
        rw [ht, totalBrRootTreeWork_node, brRootWork_node,
          totalBrSubtreeWork_eq_add_rem c_sec remNonroot c]; dsimp only [remBr]; ring
      dsimp only [t, n] at hsav htot ⊢; linarith
  refine ⟨hLazyBigO, hBrBigO, ?_⟩
  exact (hLazyBigO.sub hBrBigO).congr' (Filter.Eventually.of_forall fun h ↦ by ring)
    Filter.EventuallyEq.rfl

/-! ### Workspace query formulas and asymptotic scaling -/

/-- Queried real workspace (`16 N` entries) for large blocks in boundary-row D&C. -/
def brRealWorkspace (N : ℕ) : ℕ := 16 * N
theorem brRealWorkspace_def : brRealWorkspace = fun N ↦ 16 * N := by rfl
@[simp, grind =] theorem brRealWorkspace_apply (N : ℕ) : brRealWorkspace N = 16 * N := by rfl

/-- Queried integer workspace (`7 N` entries) for large blocks in boundary-row D&C. -/
def brIntWorkspace (N : ℕ) : ℕ := 7 * N
theorem brIntWorkspace_def : brIntWorkspace = fun N ↦ 7 * N := by rfl
@[simp, grind =] theorem brIntWorkspace_apply (N : ℕ) : brIntWorkspace N = 7 * N := by rfl

/-- Queried real workspace `1 + 3 N + 2 N ⌈log₂ N⌉ + 3 N²` for lazy-replay values-only D&C. -/
def dlaed0RealWorkspace (N : ℕ) : ℕ := 1 + 3 * N + 2 * N * Nat.clog 2 N + 3 * N ^ 2
theorem dlaed0RealWorkspace_def :
    dlaed0RealWorkspace = fun N ↦ 1 + 3 * N + 2 * N * Nat.clog 2 N + 3 * N ^ 2 := by rfl
@[simp, grind =] theorem dlaed0RealWorkspace_apply (N : ℕ) :
    dlaed0RealWorkspace N = 1 + 3 * N + 2 * N * Nat.clog 2 N + 3 * N ^ 2 := by rfl

/-- Queried integer workspace `6 + 6 N + 5 N ⌈log₂ N⌉` for lazy-replay values-only D&C. -/
def dlaed0IntWorkspace (N : ℕ) : ℕ := 6 + 6 * N + 5 * N * Nat.clog 2 N
theorem dlaed0IntWorkspace_def :
    dlaed0IntWorkspace = fun N ↦ 6 + 6 * N + 5 * N * Nat.clog 2 N := by rfl
@[simp, grind =] theorem dlaed0IntWorkspace_apply (N : ℕ) :
    dlaed0IntWorkspace N = 6 + 6 * N + 5 * N * Nat.clog 2 N := by rfl

/-- Strict real-workspace dominance `16 N < 1 + 3 N + 2 N ⌈log₂ N⌉ + 3 N²` for all `N ≥ 3`. -/
theorem brRealWorkspace_lt_dlaed0 {N : ℕ} (hN : 3 ≤ N) :
    brRealWorkspace N < dlaed0RealWorkspace N := by
  simp only [brRealWorkspace_apply, dlaed0RealWorkspace_apply]
  have hlt : 1 < Nat.clog 2 N := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
  have h2N : 2 * N * 2 ≤ 2 * N * Nat.clog 2 N := Nat.mul_le_mul_left (2 * N) (by omega)
  have hsq : 9 * N ≤ 3 * N ^ 2 := by nlinarith
  omega

/-- Sharpness of `3 ≤ N` in `brRealWorkspace_lt_dlaed0`: for `N = 1` and `N = 2`,
`dlaed0RealWorkspace N < brRealWorkspace N`. -/
theorem dlaed0RealWorkspace_lt_brRealWorkspace_small :
    dlaed0RealWorkspace 1 < brRealWorkspace 1 ∧ dlaed0RealWorkspace 2 < brRealWorkspace 2 := by
  decide

/-- Quadratic real-workspace gap `N² + 1 + brRealWorkspace N ≤ dlaed0RealWorkspace N` for `N ≥ 6`.
-/
theorem dlaed0RealWorkspace_gap_ge {N : ℕ} (hN : 6 ≤ N) :
    N ^ 2 + 1 + brRealWorkspace N ≤ dlaed0RealWorkspace N := by
  simp only [brRealWorkspace_apply, dlaed0RealWorkspace_apply]
  have hlt : 1 < Nat.clog 2 N := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
  have h2N : 2 * N * 2 ≤ 2 * N * Nat.clog 2 N := Nat.mul_le_mul_left (2 * N) (by omega)
  have hsq : 12 * N + N ^ 2 ≤ 3 * N ^ 2 := by nlinarith
  omega

/-- Strict integer-workspace dominance `7 N < 6 + 6 N + 5 N ⌈log₂ N⌉` for all `N : ℕ`. -/
theorem brIntWorkspace_lt_dlaed0 (N : ℕ) :
    brIntWorkspace N < dlaed0IntWorkspace N := by
  simp only [brIntWorkspace_apply, dlaed0IntWorkspace_apply]
  obtain rfl | rfl | hN2 : N = 0 ∨ N = 1 ∨ 2 ≤ N := by omega
  · simp
  · simp
  · have hlog : 1 ≤ Nat.clog 2 N := (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
    have h5N : 5 * N * 1 ≤ 5 * N * Nat.clog 2 N := Nat.mul_le_mul_left (5 * N) hlog
    omega

/-- Linear `O(N)` asymptotic bound on boundary-row real workspace `brRealWorkspace`. -/
theorem brRealWorkspace_isBigO :
    (fun N : ℕ ↦ (brRealWorkspace N : ℝ)) =O[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 16 (Filter.Eventually.of_forall fun N ↦ ?_); simp

/-- Linear `O(N)` asymptotic bound on boundary-row integer workspace `brIntWorkspace`. -/
theorem brIntWorkspace_isBigO :
    (fun N : ℕ ↦ (brIntWorkspace N : ℝ)) =O[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 7 (Filter.Eventually.of_forall fun N ↦ ?_); simp

end Papers.arxiv_2605_26599
