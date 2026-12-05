module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangchul Oh, "Frozen-Tree Sampling Refutes
   Quantum Advantage of Random Circuit Sampling", arXiv:2607.04054,
   https://arxiv.org/abs/2607.04054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Binary-Tree Combinatorics of $n$-Qubit Bitstrings and Branch Ratios

This module defines the combinatorial objects underlying the binary-tree representation of an
$n$-qubit probability distribution (`arXiv:2607.04054`, Section "Binary-tree representation of
$p(x)$" and Figs. 1–2): bitstrings `Bitstring n`, internal tree nodes `InternalNode n` indexed by
bit prefixes of length $d < n$, child-subtree sizes $K = 2^{n - d - 1}$, the recursive product
formula $p_F(x) = \prod_{k=1}^n R_{x_{<k}}^{1 - x_k} (1 - R_{x_{<k}})^{x_k}$, subtree masses
$P_u = \sum_w p(uw)$, and empirical branch ratios $R_u = P_{u0} / P_u$.

## Main definitions

- `Papers.arxiv_2607_04054.Bitstring`, `Papers.arxiv_2607_04054.bitVal`:
  $n$-bit strings (`false` for $0$, `true` for $1$) and real bit indicators.
- `Papers.arxiv_2607_04054.InternalNode`, `Papers.arxiv_2607_04054.TreeNode`,
  `Papers.arxiv_2607_04054.subtreeSize`, `Papers.arxiv_2607_04054.branchParam`:
  internal tree prefixes of depth $d < n$, general tree prefixes of depth $d \le n$, subtree leaf
  counts $S_d = 2^{n - d}$, and Beta shape parameters $K = 2^{n - d - 1}$.
- `Papers.arxiv_2607_04054.prefixAt`, `Papers.arxiv_2607_04054.branchFactor`,
  `Papers.arxiv_2607_04054.treeProb`, `Papers.arxiv_2607_04054.treeProbVec`:
  the recursive binary-tree probability product along a root-to-leaf bitstring path.
- `Papers.arxiv_2607_04054.subtreeMass`, `Papers.arxiv_2607_04054.empiricalBranchRatios`:
  subtree prefix masses and conditional left-branch ratios.

## Main results

- `Papers.arxiv_2607_04054.sum_treeProb_eq_one`, `Papers.arxiv_2607_04054.treeProb_nonneg`:
  exact probability normalization and nonnegativity of `treeProb`.
- `Papers.arxiv_2607_04054.treeProb_empiricalBranchRatios`,
  `Papers.arxiv_2607_04054.empiricalBranchRatios_treeProbVec`:
  mutually inverse bijection between strictly positive probability vectors and interior branch
  ratios in $(0, 1)^{2^n - 1}$.
- `Papers.arxiv_2607_04054.fig2_walk_example`: verified numerical walk example $p(0100)$ from
  Fig. 2 (`Frozen_Tree.tex:248-250`).
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2607_04054

/-! ### Bitstrings and Binary Tree Nodes -/

/-- An $n$-qubit computational-basis bitstring $x = x_1 \cdots x_n \in \{0, 1\}^n$, with `false`
representing bit `0` and `true` representing bit `1`. -/
abbrev Bitstring (n : ℕ) : Type := Fin n → Bool

/-- Real indicator $x_k \in \{0, 1\}$ of a Boolean bit (`false ↦ 0`, `true ↦ 1`). -/
def bitVal (b : Bool) : ℝ := if b then 1 else 0

/-- The `0`-bit (`false`) evaluates to `0 : ℝ`. -/
@[simp]
theorem bitVal_false : bitVal false = 0 := by
  simp [bitVal]

/-- The `1`-bit (`true`) evaluates to `1 : ℝ`. -/
@[simp]
theorem bitVal_true : bitVal true = 1 := by
  simp [bitVal]

/-- Every real bit indicator is nonnegative. -/
theorem bitVal_nonneg (b : Bool) : 0 ≤ bitVal b := by
  cases b <;> simp

/-- Every real bit indicator is at most `1`. -/
theorem bitVal_le_one (b : Bool) : bitVal b ≤ 1 := by
  cases b <;> simp

/-- An internal node of the $n$-qubit binary tree, identified with a prefix
$u \in \{0, 1\}^d$ at depth $d < n$. -/
abbrev InternalNode (n : ℕ) : Type := Σ d : Fin n, Bitstring d.val

/-- Any node of the $n$-qubit binary tree, identified with a prefix $u \in \{0, 1\}^d$ at depth
$d \le n$ (depth $n$ corresponds to leaves). -/
abbrev TreeNode (n : ℕ) : Type := Σ d : Fin (n + 1), Bitstring d.val

/-- Number of leaves $S_d = 2^{n - d}$ in a subtree rooted at depth $d$. -/
def subtreeSize (n d : ℕ) : ℕ := 2 ^ (n - d)

/-- `subtreeSize` at depth $d = 0$ equals $2^n$. -/
@[simp]
theorem subtreeSize_zero (n : ℕ) : subtreeSize n 0 = 2 ^ n := by
  simp [subtreeSize]

/-- `subtreeSize n d` equals `Fintype.card (Bitstring (n - d))`. -/
theorem card_bitstring_sub_eq_subtreeSize (n d : ℕ) :
    Fintype.card (Bitstring (n - d)) = subtreeSize n d := by
  simp [subtreeSize]

/-- Every subtree leaf count is at most $2^n$. -/
theorem subtreeSize_le_two_pow (n d : ℕ) : subtreeSize n d ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n d)

/-- Child-subtree leaf count $K = 2^{n - |u| - 1} > 0$ at an internal node $u$. -/
def branchParam {n : ℕ} (u : InternalNode n) : ℝ := (2 ^ (n - u.1.val - 1) : ℝ)

/-- At leaf-parent depth `u.1.val + 1 = n`, `branchParam u = 1`. -/
@[simp]
theorem branchParam_of_succ_eq {n : ℕ} {u : InternalNode n} (h : u.1.val + 1 = n) :
    branchParam u = 1 := by
  simp [branchParam, show n - u.1.val - 1 = 0 by omega]

/-- Every internal node has strictly positive Beta concentration parameter $K > 0$. -/
theorem branchParam_pos {n : ℕ} (u : InternalNode n) : 0 < branchParam u := by
  unfold branchParam
  positivity

/-- Cardinality of `Bitstring n` is $2^n$. -/
theorem card_bitstring (n : ℕ) : Fintype.card (Bitstring n) = 2 ^ n := by
  simp

/-- Cardinality of `InternalNode n` is $2^n - 1$. -/
theorem card_internalNode (n : ℕ) : Fintype.card (InternalNode n) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fintype.card_sigma] at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
      Fin.val_last] at ih ⊢
    rw [ih]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-! ### Recursive Tree Probability Product -/

/-- The length-$k$ prefix $x_{<k} = x_1 \cdots x_{k-1}$ of a bitstring $x$ at step $k$. -/
@[expose]
def prefixAt {n : ℕ} (x : Bitstring n) (k : Fin n) : InternalNode n :=
  ⟨k, fun j ↦ x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩⟩

/-- Depth of `prefixAt x k` is `k`. -/
@[simp]
theorem prefixAt_fst {n : ℕ} (x : Bitstring n) (k : Fin n) : (prefixAt x k).1 = k := rfl

/-- Bits of `prefixAt x k` agree with the first `k` bits of `x`. -/
@[simp]
theorem prefixAt_snd {n : ℕ} (x : Bitstring n) (k : Fin n) (j : Fin k.val) :
    (prefixAt x k).2 j = x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ := rfl

/-- Single-step branch probability factor $R_{x_{<k}}^{1 - x_k} (1 - R_{x_{<k}})^{x_k}$,
equal to $R_{x_{<k}}$ when $x_k = 0$ and $1 - R_{x_{<k}}$ when $x_k = 1$. -/
def branchFactor {n : ℕ} (R : InternalNode n → ℝ) (x : Bitstring n) (k : Fin n) : ℝ :=
  if x k then 1 - R (prefixAt x k) else R (prefixAt x k)

/-- On a `0`-bit (`false`), `branchFactor` selects the left branch ratio $R_{x_{<k}}$. -/
@[simp]
theorem branchFactor_false {n : ℕ} (R : InternalNode n → ℝ) {x : Bitstring n} {k : Fin n}
    (hx : x k = false) : branchFactor R x k = R (prefixAt x k) := by
  simp [branchFactor, hx]

/-- On a `1`-bit (`true`), `branchFactor` selects the right branch ratio $1 - R_{x_{<k}}$. -/
@[simp]
theorem branchFactor_true {n : ℕ} (R : InternalNode n → ℝ) {x : Bitstring n} {k : Fin n}
    (hx : x k = true) : branchFactor R x k = 1 - R (prefixAt x k) := by
  simp [branchFactor, hx]

/-- Equivalence between `branchFactor` and the exponential formula
$R_{x_{<k}}^{1 - x_k} (1 - R_{x_{<k}})^{x_k}$ (`Frozen_Tree.tex:140, 178`). -/
theorem branchFactor_eq_pow {n : ℕ} (R : InternalNode n → ℝ) (x : Bitstring n) (k : Fin n) :
    branchFactor R x k =
      R (prefixAt x k) ^ (1 - bitVal (x k)) * (1 - R (prefixAt x k)) ^ bitVal (x k) := by
  cases h : x k <;> simp [branchFactor, h]

/-- Recursive binary-tree leaf probability
$p_F(x) = \prod_{k=1}^n R_{x_{<k}}^{1 - x_k} (1 - R_{x_{<k}})^{x_k}$ (`Frozen_Tree.tex:140`). -/
def treeProb {n : ℕ} (R : InternalNode n → ℝ) (x : Bitstring n) : ℝ :=
  ∏ k : Fin n, branchFactor R x k

/-- Euclidean probability vector $p_F = (\mathrm{treeProb}(R, x))_{x \in \{0, 1\}^n}$. -/
def treeProbVec {n : ℕ} (R : InternalNode n → ℝ) : EuclideanSpace ℝ (Bitstring n) :=
  WithLp.toLp 2 (treeProb R)

/-- Coordinate evaluation of `treeProbVec` is `treeProb`. -/
@[simp]
theorem treeProbVec_apply {n : ℕ} (R : InternalNode n → ℝ) (x : Bitstring n) :
    treeProbVec R x = treeProb R x := by
  simp [treeProbVec]

/-- Exponential product representation of `treeProb` matching Eq. (4) (`Frozen_Tree.tex:140`). -/
theorem treeProb_eq_prod_pow {n : ℕ} (R : InternalNode n → ℝ) (x : Bitstring n) :
    treeProb R x = ∏ k : Fin n,
      R (prefixAt x k) ^ (1 - bitVal (x k)) * (1 - R (prefixAt x k)) ^ bitVal (x k) := by
  unfold treeProb
  exact Finset.prod_congr rfl fun k _ ↦ branchFactor_eq_pow R x k

/-- For $n = 0$ qubits, the empty product gives leaf probability `1`. -/
@[simp]
theorem treeProb_zero (R : InternalNode 0 → ℝ) (x : Bitstring 0) :
    treeProb R x = 1 := by
  simp [treeProb]

/-- Leaf probabilities are nonnegative whenever all branch ratios lie in $[0, 1]$. -/
theorem treeProb_nonneg {n : ℕ} {R : InternalNode n → ℝ}
    (hR : ∀ u, R u ∈ Set.Icc (0 : ℝ) 1) (x : Bitstring n) :
    0 ≤ treeProb R x := by
  unfold treeProb
  refine Finset.prod_nonneg fun k _ ↦ ?_
  have hk := hR (prefixAt x k)
  cases h : x k
  · rw [branchFactor_false R h]
    exact hk.1
  · rw [branchFactor_true R h]
    linarith [hk.2]

/-- Leaf probabilities are strictly positive whenever all branch ratios lie in $(0, 1)$. -/
theorem treeProb_pos {n : ℕ} {R : InternalNode n → ℝ}
    (hR : ∀ u, R u ∈ Set.Ioo (0 : ℝ) 1) (x : Bitstring n) :
    0 < treeProb R x := by
  unfold treeProb
  refine Finset.prod_pos fun k _ ↦ ?_
  have hk := hR (prefixAt x k)
  cases h : x k
  · rw [branchFactor_false R h]
    exact hk.1
  · rw [branchFactor_true R h]
    linarith [hk.2]

/-- `branchFactor` is measurable in the branch-ratio vector `R`. -/
@[fun_prop]
theorem measurable_branchFactor {n : ℕ} (x : Bitstring n) (k : Fin n) :
    Measurable (fun R : InternalNode n → ℝ ↦ branchFactor R x k) := by
  unfold branchFactor
  cases x k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/-- `treeProb` is measurable in the branch-ratio vector `R`. -/
@[fun_prop]
theorem measurable_treeProb {n : ℕ} (x : Bitstring n) :
    Measurable (fun R : InternalNode n → ℝ ↦ treeProb R x) := by
  unfold treeProb
  fun_prop

/-- `treeProbVec` is measurable from `InternalNode n → ℝ` to `EuclideanSpace ℝ (Bitstring n)`. -/
@[fun_prop]
theorem measurable_treeProbVec {n : ℕ} :
    Measurable (treeProbVec (n := n)) := by
  unfold treeProbVec
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun x ↦ ?_)
  fun_prop

/-! ### Recursive Bisection of Internal Nodes and `treeProb` -/

/-- Root internal node $\varnothing$ at depth $0$ of an $(n + 1)$-qubit tree. -/
@[expose]
def rootNode (n : ℕ) : InternalNode (n + 1) :=
  ⟨0, Fin.elim0⟩

/-- Embed an internal node $u$ of an $n$-qubit tree into the left ($x_1 = 0$) subtree of an
$(n + 1)$-qubit tree. -/
@[expose]
def leftChildNode {n : ℕ} (u : InternalNode n) : InternalNode (n + 1) :=
  ⟨u.1.succ, Fin.cons false u.2⟩

/-- Embed an internal node $u$ of an $n$-qubit tree into the right ($x_1 = 1$) subtree of an
$(n + 1)$-qubit tree. -/
@[expose]
def rightChildNode {n : ℕ} (u : InternalNode n) : InternalNode (n + 1) :=
  ⟨u.1.succ, Fin.cons true u.2⟩

/-- Beta shape parameter at `rootNode n` is $2^n$. -/
@[simp]
theorem branchParam_rootNode (n : ℕ) : branchParam (rootNode n) = (2 ^ n : ℝ) := by
  simp [branchParam, rootNode]

/-- `leftChildNode` preserves the child-subtree size parameter `branchParam`. -/
@[simp]
theorem branchParam_leftChildNode {n : ℕ} (u : InternalNode n) :
    branchParam (leftChildNode u) = branchParam u := by
  simp [branchParam, leftChildNode]

/-- `rightChildNode` preserves the child-subtree size parameter `branchParam`. -/
@[simp]
theorem branchParam_rightChildNode {n : ℕ} (u : InternalNode n) :
    branchParam (rightChildNode u) = branchParam u := by
  simp [branchParam, rightChildNode]

private def internalNodeToSum {n : ℕ} :
    InternalNode (n + 1) → Unit ⊕ (InternalNode n ⊕ InternalNode n)
  | ⟨⟨0, _⟩, _⟩ => Sum.inl ()
  | ⟨⟨d + 1, hd⟩, w⟩ =>
      if w 0 then
        Sum.inr (Sum.inr ⟨⟨d, Nat.lt_of_succ_lt_succ hd⟩, fun j ↦ w j.succ⟩)
      else
        Sum.inr (Sum.inl ⟨⟨d, Nat.lt_of_succ_lt_succ hd⟩, fun j ↦ w j.succ⟩)

private def sumToInternalNode {n : ℕ} :
    Unit ⊕ (InternalNode n ⊕ InternalNode n) → InternalNode (n + 1)
  | Sum.inl () => rootNode n
  | Sum.inr (Sum.inl u) => leftChildNode u
  | Sum.inr (Sum.inr u) => rightChildNode u

/-- Partition internal nodes of depth $< n + 1$ into the root node $\varnothing$, the left
subtree (`false`), and the right subtree (`true`). -/
def internalNodeSuccEquiv (n : ℕ) :
    InternalNode (n + 1) ≃ Unit ⊕ (InternalNode n ⊕ InternalNode n) where
  toFun := internalNodeToSum
  invFun := sumToInternalNode
  left_inv := by
    rintro ⟨⟨_ | d, hd⟩, w⟩
    · simp only [internalNodeToSum, sumToInternalNode, rootNode]
      congr 1
      funext i
      exact Fin.elim0 i
    · cases h0 : w 0
      · simp only [internalNodeToSum, h0, Bool.false_eq_true, ↓reduceIte, sumToInternalNode,
          leftChildNode]
        congr 1
        funext j
        refine Fin.cases ?_ (fun _ ↦ rfl) j
        exact h0.symm
      · simp only [internalNodeToSum, h0, ↓reduceIte, sumToInternalNode, rightChildNode]
        congr 1
        funext j
        refine Fin.cases ?_ (fun _ ↦ rfl) j
        exact h0.symm
  right_inv s := by
    cases s with
    | inl u =>
      cases u
      rfl
    | inr lr =>
      cases lr with
      | inl u =>
        rcases u with ⟨⟨d, hd⟩, w⟩
        simp only [sumToInternalNode, leftChildNode, Fin.succ, internalNodeToSum, Fin.cons_zero,
          Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq,
          true_and]
        funext j
        exact @Fin.cons_succ d (fun _ ↦ Bool) false w j
      | inr u =>
        rcases u with ⟨⟨d, hd⟩, w⟩
        simp only [sumToInternalNode, rightChildNode, Fin.succ, internalNodeToSum, Fin.cons_zero,
          ↓reduceIte, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
        funext j
        exact @Fin.cons_succ d (fun _ ↦ Bool) true w j

/-- Inverse of `internalNodeSuccEquiv` maps `Sum.inl ()` to `rootNode n`. -/
@[simp]
theorem internalNodeSuccEquiv_symm_inl (n : ℕ) :
    (internalNodeSuccEquiv n).symm (Sum.inl ()) = rootNode n := by
  simp [internalNodeSuccEquiv, sumToInternalNode]

/-- Inverse of `internalNodeSuccEquiv` maps `Sum.inr (Sum.inl u)` to `leftChildNode u`. -/
@[simp]
theorem internalNodeSuccEquiv_symm_inr_inl {n : ℕ} (u : InternalNode n) :
    (internalNodeSuccEquiv n).symm (Sum.inr (Sum.inl u)) = leftChildNode u := by
  simp [internalNodeSuccEquiv, sumToInternalNode]

/-- Inverse of `internalNodeSuccEquiv` maps `Sum.inr (Sum.inr u)` to `rightChildNode u`. -/
@[simp]
theorem internalNodeSuccEquiv_symm_inr_inr {n : ℕ} (u : InternalNode n) :
    (internalNodeSuccEquiv n).symm (Sum.inr (Sum.inr u)) = rightChildNode u := by
  simp [internalNodeSuccEquiv, sumToInternalNode]

private lemma prefixAt_cons_false {n : ℕ} (w : Bitstring n) (k : Fin n) :
    prefixAt (Fin.cons false w) k.succ = leftChildNode (prefixAt w k) := by
  ext
  · rfl
  · refine Fin.heq_fun_iff (by rfl) |>.mpr fun j ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> rfl

private lemma prefixAt_cons_true {n : ℕ} (w : Bitstring n) (k : Fin n) :
    prefixAt (Fin.cons true w) k.succ = rightChildNode (prefixAt w k) := by
  ext
  · rfl
  · refine Fin.heq_fun_iff (by rfl) |>.mpr fun j ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> rfl

/-- Left-branch recursion for `treeProb` on a bitstring starting with `0` (`false`). -/
theorem treeProb_cons_false {n : ℕ} (R : InternalNode (n + 1) → ℝ) (w : Bitstring n) :
    treeProb R (Fin.cons false w) =
      R (rootNode n) * treeProb (fun u ↦ R (leftChildNode u)) w := by
  unfold treeProb
  rw [Fin.prod_univ_succ]
  congr 1
  · have h0 : prefixAt (Fin.cons false w) 0 = rootNode n := by
      ext
      · rfl
      · exact Fin.heq_fun_iff (by rfl) |>.mpr fun j ↦ Fin.elim0 j
    simp [branchFactor, h0]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [branchFactor, prefixAt_cons_false]

/-- Right-branch recursion for `treeProb` on a bitstring starting with `1` (`true`). -/
theorem treeProb_cons_true {n : ℕ} (R : InternalNode (n + 1) → ℝ) (w : Bitstring n) :
    treeProb R (Fin.cons true w) =
      (1 - R (rootNode n)) * treeProb (fun u ↦ R (rightChildNode u)) w := by
  unfold treeProb
  rw [Fin.prod_univ_succ]
  congr 1
  · have h0 : prefixAt (Fin.cons true w) 0 = rootNode n := by
      ext
      · rfl
      · exact Fin.heq_fun_iff (by rfl) |>.mpr fun j ↦ Fin.elim0 j
    simp [branchFactor, h0]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [branchFactor, prefixAt_cons_true]

/-- Equivalence splitting an $(n + 1)$-bit string into its first bit and $n$-bit suffix. -/
def bitstringSuccEquiv (n : ℕ) : Bool × Bitstring n ≃ Bitstring (n + 1) where
  toFun bw := Fin.cons bw.1 bw.2
  invFun x := (x 0, fun k ↦ x k.succ)
  left_inv bw := by
    rcases bw with ⟨b, w⟩
    ext <;> rfl
  right_inv x := by
    funext k
    refine Fin.cases ?_ (fun j ↦ ?_) k <;> rfl

/-- Equivalence splitting `Bitstring (n + 1)` into the disjoint union `Bitstring n ⊕ Bitstring n`
of `0`-prefixed (`Sum.inl`) and `1`-prefixed (`Sum.inr`) bitstrings. -/
def bitstringSumEquiv (n : ℕ) : Bitstring (n + 1) ≃ Bitstring n ⊕ Bitstring n where
  toFun x := if x 0 then Sum.inr (fun k ↦ x k.succ) else Sum.inl (fun k ↦ x k.succ)
  invFun := Sum.elim (fun w ↦ Fin.cons false w) (fun w ↦ Fin.cons true w)
  left_inv x := by
    have hx := (bitstringSuccEquiv n).right_inv x
    cases h0 : x 0 <;> simpa [bitstringSuccEquiv, h0] using hx
  right_inv s := by
    cases s <;> simp

/-- `bitstringSumEquiv` sends `Fin.cons false w` to `Sum.inl w`. -/
@[simp]
theorem bitstringSumEquiv_cons_false {n : ℕ} (w : Bitstring n) :
    bitstringSumEquiv n (Fin.cons false w) = Sum.inl w := by
  simp [bitstringSumEquiv]

/-- `bitstringSumEquiv` sends `Fin.cons true w` to `Sum.inr w`. -/
@[simp]
theorem bitstringSumEquiv_cons_true {n : ℕ} (w : Bitstring n) :
    bitstringSumEquiv n (Fin.cons true w) = Sum.inr w := by
  simp [bitstringSumEquiv]

/-- `bitstringSumEquiv.symm` sends `Sum.inl w` to `Fin.cons false w`. -/
@[simp]
theorem bitstringSumEquiv_symm_inl {n : ℕ} (w : Bitstring n) :
    (bitstringSumEquiv n).symm (Sum.inl w) = Fin.cons false w := by
  simp [bitstringSumEquiv]

/-- `bitstringSumEquiv.symm` sends `Sum.inr w` to `Fin.cons true w`. -/
@[simp]
theorem bitstringSumEquiv_symm_inr {n : ℕ} (w : Bitstring n) :
    (bitstringSumEquiv n).symm (Sum.inr w) = Fin.cons true w := by
  simp [bitstringSumEquiv]

/-- Total leaf probability sums to $1$ for any assignment of branch ratios $R$. -/
@[simp]
theorem sum_treeProb_eq_one {n : ℕ} (R : InternalNode n → ℝ) :
    ∑ x : Bitstring n, treeProb R x = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.sum_comp (bitstringSuccEquiv n)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitstringSuccEquiv, Equiv.coe_fn_mk,
      treeProb_cons_true, treeProb_cons_false, ← Finset.mul_sum, ih, mul_one]
    ring

/-! ### Subtree Masses and Empirical Branch Ratios -/

/-- Concatenate a prefix $u \in \{0, 1\}^d$ ($d \le n$) with a suffix $w \in \{0, 1\}^{n - d}$
to form an $n$-bit string $x = u w$. -/
def appendPrefix {n : ℕ} (u : TreeNode n) (w : Bitstring (n - u.1.val)) : Bitstring n :=
  fun k ↦
    if hk : k.val < u.1.val then
      u.2 ⟨k.val, hk⟩
    else
      w ⟨k.val - u.1.val, Nat.sub_lt_sub_right (Nat.le_of_not_lt hk) k.isLt⟩

/-- On bit positions `k.val < u.1.val`, `appendPrefix u w k` returns the prefix bit `u.2`. -/
@[simp]
theorem appendPrefix_lt {n : ℕ} (u : TreeNode n) (w : Bitstring (n - u.1.val))
    {k : Fin n} (hk : k.val < u.1.val) :
    appendPrefix u w k = u.2 ⟨k.val, hk⟩ := by
  simp [appendPrefix, hk]

/-- Appending the empty root prefix at depth `0` acts as the identity on `Bitstring n`. -/
theorem appendPrefix_zero_depth {n : ℕ} (hd : 0 < n + 1) (ubits : Bitstring 0)
    (w : Bitstring n) :
    appendPrefix ⟨⟨0, hd⟩, ubits⟩ w = w := by
  funext k
  simp [appendPrefix]

/-- `appendPrefix u` is injective for every tree prefix `u : TreeNode n`. -/
theorem appendPrefix_injective {n : ℕ} (u : TreeNode n) :
    Function.Injective (appendPrefix u) := by
  intro w₁ w₂ h
  funext j
  have hk : u.1.val + j.val < n := by
    have hj := j.isLt
    have hu := Nat.lt_succ_iff.mp u.1.isLt
    omega
  have hval := congrFun h ⟨u.1.val + j.val, hk⟩
  have hnot : ¬ (u.1.val + j.val < u.1.val) := by omega
  simp only [appendPrefix, hnot, ↓reduceDIte] at hval
  have hidx : (⟨u.1.val + j.val - u.1.val, by omega⟩ : Fin (n - u.1.val)) = j := by
    ext
    dsimp
    omega
  simpa [hidx] using hval

/-- Subtree mass $P_u = \sum_w p(u w)$ of all leaves extending prefix $u$. -/
def subtreeMass {n : ℕ} (p : Bitstring n → ℝ) (u : TreeNode n) : ℝ :=
  ∑ w : Bitstring (n - u.1.val), p (appendPrefix u w)

/-- Summing `p (appendPrefix u w)` over all suffixes `w` equals `subtreeMass p u`. -/
@[simp]
theorem sum_appendPrefix_eq_subtreeMass {n : ℕ} (p : Bitstring n → ℝ) (u : TreeNode n) :
    (∑ w : Bitstring (n - u.1.val), p (appendPrefix u w)) = subtreeMass p u := by
  simp [subtreeMass]

/-- `subtreeMass p u` is strictly positive whenever all leaf weights `p x` are strictly positive. -/
theorem subtreeMass_pos {n : ℕ} {p : Bitstring n → ℝ} (hp : ∀ x, 0 < p x) (u : TreeNode n) :
    0 < subtreeMass p u :=
  Finset.sum_pos (fun _ _ ↦ hp _) Finset.univ_nonempty

/-- `subtreeMass p u` equals the sum of `p` over the finset image of `appendPrefix u`. -/
theorem subtreeMass_eq_sum_image {n : ℕ} [DecidableEq (Bitstring n)]
    (p : Bitstring n → ℝ) (u : TreeNode n) :
    subtreeMass p u = ∑ x ∈ Finset.univ.image (appendPrefix u), p x :=
  (Finset.sum_image fun _ _ _ _ h ↦ appendPrefix_injective u h).symm

/-- `subtreeMass` on the constant-`1` weight equals `(subtreeSize n u.1.val : ℝ)`. -/
@[simp]
theorem subtreeMass_const_one {n : ℕ} (u : TreeNode n) :
    subtreeMass (fun _ : Bitstring n ↦ (1 : ℝ)) u = (subtreeSize n u.1.val : ℝ) := by
  simp [subtreeMass, subtreeSize]

/-- View an internal node $u$ of depth $d < n$ as a `TreeNode n` at depth $d \le n$. -/
@[expose]
def asTreeNode {n : ℕ} (u : InternalNode n) : TreeNode n :=
  ⟨u.1.castSucc, u.2⟩

/-- Left child prefix $u 0$ at depth $d + 1 \le n$. -/
@[expose]
def leftExtension {n : ℕ} (u : InternalNode n) : TreeNode n :=
  ⟨⟨u.1.val + 1, Nat.succ_lt_succ u.1.isLt⟩, Fin.snoc u.2 false⟩

/-- Right child prefix $u 1$ at depth $d + 1 \le n$. -/
@[expose]
def rightExtension {n : ℕ} (u : InternalNode n) : TreeNode n :=
  ⟨⟨u.1.val + 1, Nat.succ_lt_succ u.1.isLt⟩, Fin.snoc u.2 true⟩

/-- Left child subtree leaf count on constant-`1` weights equals `branchParam u`. -/
theorem subtreeMass_leftExtension_const_one {n : ℕ} (u : InternalNode n) :
    subtreeMass (fun _ : Bitstring n ↦ (1 : ℝ)) (leftExtension u) = branchParam u := by
  unfold subtreeMass leftExtension branchParam
  dsimp
  simp [Nat.sub_sub]

/-- Right child subtree leaf count on constant-`1` weights equals `branchParam u`. -/
theorem subtreeMass_rightExtension_const_one {n : ℕ} (u : InternalNode n) :
    subtreeMass (fun _ : Bitstring n ↦ (1 : ℝ)) (rightExtension u) = branchParam u := by
  unfold subtreeMass rightExtension branchParam
  dsimp
  simp [Nat.sub_sub]

private lemma appendPrefix_asTreeNode_cons {n : ℕ} (d : Fin n) (u : Bitstring d.val)
    (b : Bool) (w : Bitstring (n - (d.val + 1))) :
    appendPrefix (asTreeNode ⟨d, u⟩)
        (Equiv.piCongrLeft' (fun _ ↦ Bool)
          (finCongr (by dsimp [asTreeNode]; have := d.isLt; omega))
          (Fin.cons b w)) =
      appendPrefix ⟨⟨d.val + 1, Nat.succ_lt_succ d.isLt⟩, Fin.snoc u b⟩ w := by
  have hd : d.val < n := d.isLt
  funext k
  unfold appendPrefix
  dsimp only [asTreeNode, Fin.val_castSucc]
  by_cases hk1 : k.val < d.val
  · have hk2 : k.val < d.val + 1 := Nat.lt_succ_of_lt hk1
    simp only [hk1, hk2, ↓reduceDIte]
    change u ⟨k.val, hk1⟩ = (Fin.snoc u b : Bitstring (d.val + 1)) ⟨k.val, hk2⟩
    simp [Fin.snoc, hk1]
  · simp only [hk1, ↓reduceDIte]
    by_cases hk2 : k.val < d.val + 1
    · have hkd : k.val = d.val := by omega
      simp only [hk2, ↓reduceDIte]
      have hidx : (⟨k.val - d.val, Nat.sub_lt_sub_right (Nat.le_of_not_lt hk1) k.isLt⟩ :
          Fin (n - d.val)) =
          finCongr (by omega : n - (d.val + 1) + 1 = n - d.val) 0 := by
        ext; simp; omega
      rw [hidx]
      dsimp [Equiv.piCongrLeft', finCongr]
      change b = (Fin.snoc u b : Bitstring (d.val + 1)) ⟨k.val, hk2⟩
      simp [Fin.snoc, hkd]
    · simp only [hk2, ↓reduceDIte]
      have hidx : (⟨k.val - d.val, Nat.sub_lt_sub_right (Nat.le_of_not_lt hk1) k.isLt⟩ :
          Fin (n - d.val)) =
          finCongr (by omega : n - (d.val + 1) + 1 = n - d.val)
            (⟨k.val - (d.val + 1), by omega⟩ : Fin (n - (d.val + 1))).succ := by
        ext; simp; omega
      rw [hidx]
      rfl

private lemma subtreeMass_mk {n d : ℕ} (hd : d < n + 1) (p : Bitstring n → ℝ)
    (ubits : Bitstring d) :
    subtreeMass p ⟨⟨d, hd⟩, ubits⟩ =
      ∑ w : Bitstring (n - d), p (appendPrefix ⟨⟨d, hd⟩, ubits⟩ w) := by
  simp [subtreeMass]

/-- Subtree mass splits as $P_u = P_{u0} + P_{u1}$ (`Frozen_Tree.tex:221`). -/
theorem subtreeMass_left_add_right {n : ℕ} (p : Bitstring n → ℝ) (u : InternalNode n) :
    subtreeMass p (asTreeNode u) =
      subtreeMass p (leftExtension u) + subtreeMass p (rightExtension u) := by
  rcases u with ⟨d, u⟩
  have hd : d.val < n := d.isLt
  have hsub : n - (d.val + 1) + 1 = n - d.val := by omega
  have hlhs : subtreeMass p (asTreeNode ⟨d, u⟩) =
      ∑ w : Bitstring (n - d.val), p (appendPrefix (asTreeNode ⟨d, u⟩) w) :=
    subtreeMass_mk d.castSucc.isLt p u
  rw [hlhs, leftExtension, subtreeMass_mk, rightExtension, subtreeMass_mk,
    ← Equiv.sum_comp ((bitstringSuccEquiv (n - (d.val + 1))).trans
      (Equiv.piCongrLeft' (fun _ ↦ Bool) (finCongr hsub))),
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ congrArg p ?_
    simp only [Equiv.trans_apply, bitstringSuccEquiv, Equiv.coe_fn_mk]
    exact appendPrefix_asTreeNode_cons d u false w
  · refine Finset.sum_congr rfl fun w _ ↦ congrArg p ?_
    simp only [Equiv.trans_apply, bitstringSuccEquiv, Equiv.coe_fn_mk]
    exact appendPrefix_asTreeNode_cons d u true w

/-- Empirical left-branch ratio $R_u(p) = P_{u0}(p) / P_u(p)$ at internal node $u$
(`Frozen_Tree.tex:193, 223`). -/
def empiricalBranchRatios {n : ℕ} (p : EuclideanSpace ℝ (Bitstring n))
    (u : InternalNode n) : ℝ :=
  subtreeMass (fun x ↦ p x) (leftExtension u) / subtreeMass (fun x ↦ p x) (asTreeNode u)

/-- `subtreeMass` is measurable as a linear functional on `EuclideanSpace ℝ (Bitstring n)`. -/
@[fun_prop]
theorem measurable_subtreeMass {n : ℕ} (u : TreeNode n) :
    Measurable (fun p : EuclideanSpace ℝ (Bitstring n) ↦ subtreeMass (fun x ↦ p x) u) := by
  unfold subtreeMass
  fun_prop

/-- `empiricalBranchRatios` is measurable on `EuclideanSpace ℝ (Bitstring n)`. -/
@[fun_prop]
theorem measurable_empiricalBranchRatios {n : ℕ} :
    Measurable (empiricalBranchRatios (n := n)) := by
  refine measurable_pi_iff.mpr fun u ↦ ?_
  unfold empiricalBranchRatios
  fun_prop

/-- When the parent subtree mass equals `1`, `empiricalBranchRatios p u` equals the left-child
subtree mass. -/
theorem empiricalBranchRatios_of_subtreeMass_eq_one {n : ℕ}
    {p : EuclideanSpace ℝ (Bitstring n)} {u : InternalNode n}
    (h : subtreeMass (fun x ↦ p x) (asTreeNode u) = 1) :
    empiricalBranchRatios p u = subtreeMass (fun x ↦ p x) (leftExtension u) := by
  rw [empiricalBranchRatios, h, div_one]

private lemma subtreeMass_reindex {n m : ℕ} (p : Bitstring n → ℝ) (u : TreeNode n)
    (hm : m = n - u.1.val) (f : Bitstring m → Bitstring n)
    (hf : ∀ w : Bitstring m,
      appendPrefix u (Equiv.piCongrLeft' (fun _ ↦ Bool) (finCongr hm) w) = f w) :
    subtreeMass p u = ∑ w : Bitstring m, p (f w) := by
  unfold subtreeMass
  rw [← Equiv.sum_comp (Equiv.piCongrLeft' (fun _ ↦ Bool) (finCongr hm))]
  exact Finset.sum_congr rfl fun w _ ↦ congrArg p (hf w)

/-- Left-extension subtree mass at `rootNode n` sums over `0`-prefixed bitstrings. -/
@[simp]
theorem subtreeMass_leftExtension_rootNode {n : ℕ} (p : Bitstring (n + 1) → ℝ) :
    subtreeMass p (leftExtension (rootNode n)) = ∑ w : Bitstring n, p (Fin.cons false w) := by
  refine subtreeMass_reindex (m := n) p (leftExtension (rootNode n))
    (by simp [leftExtension, rootNode]) (fun w ↦ Fin.cons false w) fun w ↦ ?_
  funext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp [appendPrefix, leftExtension, rootNode, Fin.snoc]
  · simp [appendPrefix, leftExtension, rootNode]
    rfl

/-- Right-extension subtree mass at `rootNode n` sums over `1`-prefixed bitstrings. -/
@[simp]
theorem subtreeMass_rightExtension_rootNode {n : ℕ} (p : Bitstring (n + 1) → ℝ) :
    subtreeMass p (rightExtension (rootNode n)) = ∑ w : Bitstring n, p (Fin.cons true w) := by
  refine subtreeMass_reindex (m := n) p (rightExtension (rootNode n))
    (by simp [rightExtension, rootNode]) (fun w ↦ Fin.cons true w) fun w ↦ ?_
  funext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp [appendPrefix, rightExtension, rootNode, Fin.snoc]
  · simp [appendPrefix, rightExtension, rootNode]
    rfl

/-- Total subtree mass at `asTreeNode (rootNode n)` equals the grand total `∑ x, p x`. -/
@[simp]
theorem subtreeMass_asTreeNode_rootNode {n : ℕ} (p : Bitstring (n + 1) → ℝ) :
    subtreeMass p (asTreeNode (rootNode n)) = ∑ x : Bitstring (n + 1), p x := by
  refine subtreeMass_reindex (m := n + 1) p (asTreeNode (rootNode n)) rfl id fun w ↦ ?_
  funext k
  simp [appendPrefix, asTreeNode, rootNode]
  rfl

/-- Root empirical branch ratio equals the total mass of bitstrings starting with `0` (`false`)
divided by the total mass. -/
theorem empiricalBranchRatios_rootNode {n : ℕ} (p : EuclideanSpace ℝ (Bitstring (n + 1))) :
    empiricalBranchRatios p (rootNode n) =
      (∑ w : Bitstring n, p (Fin.cons false w)) /
        ((∑ w : Bitstring n, p (Fin.cons false w)) +
          (∑ w : Bitstring n, p (Fin.cons true w))) := by
  unfold empiricalBranchRatios
  rw [subtreeMass_left_add_right, subtreeMass_leftExtension_rootNode,
    subtreeMass_rightExtension_rootNode]

private lemma subtreeMass_childNode_aux {n : ℕ} (b : Bool) (p : Bitstring (n + 1) → ℝ)
    (d : Fin n) (u : Bitstring d.val) :
    subtreeMass p (asTreeNode ⟨d.succ, Fin.cons b u⟩) =
      subtreeMass (fun w ↦ p (Fin.cons b w)) (asTreeNode ⟨d, u⟩) := by
  refine subtreeMass_reindex (m := n - d.val) p (asTreeNode ⟨d.succ, Fin.cons b u⟩)
    (by simp [asTreeNode]) (fun w ↦ Fin.cons b (appendPrefix (asTreeNode ⟨d, u⟩) w)) fun w ↦ ?_
  funext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp [appendPrefix, asTreeNode]
  · rw [Fin.cons_succ]
    unfold appendPrefix
    dsimp only [asTreeNode, Fin.val_castSucc, Fin.val_succ]
    by_cases hj : j.val < d.val
    · have hj' : j.val + 1 < d.val + 1 := Nat.succ_lt_succ hj
      simp only [hj, hj', ↓reduceDIte]
      exact @Fin.cons_succ d.val (fun _ ↦ Bool) b u ⟨j.val, hj⟩
    · have hj' : ¬ (j.val + 1 < d.val + 1) := by omega
      simp only [hj, hj', ↓reduceDIte]
      change w ⟨j.val + 1 - (d.val + 1), _⟩ = w ⟨j.val - d.val, _⟩
      congr 1; ext; dsimp; omega

private lemma subtreeMass_leftExtension_childNode_aux {n : ℕ} (b : Bool)
    (p : Bitstring (n + 1) → ℝ) (d : Fin n) (u : Bitstring d.val) :
    subtreeMass p (leftExtension ⟨d.succ, Fin.cons b u⟩) =
      subtreeMass (fun w ↦ p (Fin.cons b w)) (leftExtension ⟨d, u⟩) := by
  refine subtreeMass_reindex (m := n - (d.val + 1)) p (leftExtension ⟨d.succ, Fin.cons b u⟩)
    (by simp [leftExtension])
    (fun w ↦ Fin.cons b (appendPrefix (leftExtension ⟨d, u⟩) w)) fun w ↦ ?_
  funext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp [appendPrefix, leftExtension, Fin.snoc]
  · rw [Fin.cons_succ]
    unfold appendPrefix
    dsimp only [leftExtension, Fin.val_succ]
    by_cases hj : j.val < d.val + 1
    · have hj' : j.val + 1 < d.val + 1 + 1 := Nat.succ_lt_succ hj
      simp only [hj, hj', ↓reduceDIte]
      by_cases hjd : j.val < d.val
      · have hjd' : j.val + 1 < d.val + 1 := Nat.succ_lt_succ hjd
        simp only [Fin.snoc, hjd, hjd', ↓reduceDIte]
        exact @Fin.cons_succ d.val (fun _ ↦ Bool) b u ⟨j.val, hjd⟩
      · have hjd' : ¬ (j.val + 1 < d.val + 1) := by omega
        simp [Fin.snoc, hjd, hjd']
    · have hj' : ¬ (j.val + 1 < d.val + 1 + 1) := by omega
      simp only [hj, hj', ↓reduceDIte]
      change w ⟨j.val + 1 - (d.val + 1 + 1), _⟩ = w ⟨j.val - (d.val + 1), _⟩
      congr 1; ext; dsimp; omega

/-- Subtree mass on `leftChildNode u` equals the subtree mass of `u` on the `false`-prefix slice. -/
theorem subtreeMass_leftChildNode {n : ℕ} (p : Bitstring (n + 1) → ℝ)
    (u : InternalNode n) :
    subtreeMass p (asTreeNode (leftChildNode u)) =
      subtreeMass (fun w ↦ p (Fin.cons false w)) (asTreeNode u) :=
  subtreeMass_childNode_aux false p u.1 u.2

/-- Left-extension subtree mass on `leftChildNode u` restricts to the `false`-prefix slice. -/
theorem subtreeMass_leftExtension_leftChildNode {n : ℕ}
    (p : Bitstring (n + 1) → ℝ) (u : InternalNode n) :
    subtreeMass p (leftExtension (leftChildNode u)) =
      subtreeMass (fun w ↦ p (Fin.cons false w)) (leftExtension u) :=
  subtreeMass_leftExtension_childNode_aux false p u.1 u.2

/-- Right-extension subtree mass on `leftChildNode u` restricts to the `false`-prefix slice. -/
theorem subtreeMass_rightExtension_leftChildNode {n : ℕ}
    (p : Bitstring (n + 1) → ℝ) (u : InternalNode n) :
    subtreeMass p (rightExtension (leftChildNode u)) =
      subtreeMass (fun w ↦ p (Fin.cons false w)) (rightExtension u) := by
  have h1 := subtreeMass_left_add_right p (leftChildNode u)
  have h2 := subtreeMass_left_add_right (fun w ↦ p (Fin.cons false w)) u
  rw [subtreeMass_leftChildNode, subtreeMass_leftExtension_leftChildNode] at h1
  linarith

/-- Subtree mass on `rightChildNode u` equals the subtree mass of `u` on the `true`-prefix slice. -/
theorem subtreeMass_rightChildNode {n : ℕ} (p : Bitstring (n + 1) → ℝ)
    (u : InternalNode n) :
    subtreeMass p (asTreeNode (rightChildNode u)) =
      subtreeMass (fun w ↦ p (Fin.cons true w)) (asTreeNode u) :=
  subtreeMass_childNode_aux true p u.1 u.2

/-- Left-extension subtree mass on `rightChildNode u` restricts to the `true`-prefix slice. -/
theorem subtreeMass_leftExtension_rightChildNode {n : ℕ}
    (p : Bitstring (n + 1) → ℝ) (u : InternalNode n) :
    subtreeMass p (leftExtension (rightChildNode u)) =
      subtreeMass (fun w ↦ p (Fin.cons true w)) (leftExtension u) :=
  subtreeMass_leftExtension_childNode_aux true p u.1 u.2

/-- Right-extension subtree mass on `rightChildNode u` restricts to the `true`-prefix slice. -/
theorem subtreeMass_rightExtension_rightChildNode {n : ℕ}
    (p : Bitstring (n + 1) → ℝ) (u : InternalNode n) :
    subtreeMass p (rightExtension (rightChildNode u)) =
      subtreeMass (fun w ↦ p (Fin.cons true w)) (rightExtension u) := by
  rcases u with ⟨d, u⟩
  have h1 := subtreeMass_left_add_right p (rightChildNode ⟨d, u⟩)
  have h2 := subtreeMass_left_add_right (fun w ↦ p (Fin.cons true w)) ⟨d, u⟩
  rw [subtreeMass_rightChildNode, subtreeMass_leftExtension_rightChildNode] at h1
  linarith

/-- Empirical branch ratios on the left subtree coincide with the empirical branch ratios of the
left-prefix conditional vector. -/
theorem empiricalBranchRatios_leftChildNode {n : ℕ} (p : EuclideanSpace ℝ (Bitstring (n + 1)))
    (u : InternalNode n) :
    empiricalBranchRatios p (leftChildNode u) =
      empiricalBranchRatios ((EuclideanSpace.equiv (Bitstring n) ℝ).symm
        fun w ↦ p (Fin.cons false w)) u := by
  simp [empiricalBranchRatios, subtreeMass_leftExtension_leftChildNode, subtreeMass_leftChildNode]

/-- Empirical branch ratios on the right subtree coincide with the empirical branch ratios of the
right-prefix conditional vector. -/
theorem empiricalBranchRatios_rightChildNode {n : ℕ} (p : EuclideanSpace ℝ (Bitstring (n + 1)))
    (u : InternalNode n) :
    empiricalBranchRatios p (rightChildNode u) =
      empiricalBranchRatios ((EuclideanSpace.equiv (Bitstring n) ℝ).symm
        fun w ↦ p (Fin.cons true w)) u := by
  simp [empiricalBranchRatios, subtreeMass_leftExtension_rightChildNode,
    subtreeMass_rightChildNode]

/-- Rescaling all coordinates by a nonzero scalar preserves empirical branch ratios. -/
theorem empiricalBranchRatios_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (p : EuclideanSpace ℝ (Bitstring n)) :
    empiricalBranchRatios (c • p) = empiricalBranchRatios p := by
  funext u
  simp only [empiricalBranchRatios, subtreeMass, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    mul_div_mul_left _ _ hc]

/-- Empirical branch ratios of a strictly positive vector lie strictly in $(0, 1)$. -/
theorem empiricalBranchRatios_mem_Ioo {n : ℕ} {p : EuclideanSpace ℝ (Bitstring n)}
    (hpos : ∀ x, 0 < p x) (u : InternalNode n) :
    empiricalBranchRatios p u ∈ Set.Ioo (0 : ℝ) 1 := by
  have hl : 0 < subtreeMass (fun x ↦ p x) (leftExtension u) :=
    Finset.sum_pos (fun w _ ↦ hpos _) Finset.univ_nonempty
  have hr : 0 < subtreeMass (fun x ↦ p x) (rightExtension u) :=
    Finset.sum_pos (fun w _ ↦ hpos _) Finset.univ_nonempty
  have htot : subtreeMass (fun x ↦ p x) (asTreeNode u) =
      subtreeMass (fun x ↦ p x) (leftExtension u) +
        subtreeMass (fun x ↦ p x) (rightExtension u) :=
    subtreeMass_left_add_right (fun x ↦ p x) u
  have hden : 0 < subtreeMass (fun x ↦ p x) (asTreeNode u) := by linarith
  refine ⟨div_pos hl hden, (div_lt_one hden).mpr ?_⟩
  linarith

/-- Exact chain-rule reconstruction: for any strictly positive probability vector `p` on
`Bitstring n`, `treeProb (empiricalBranchRatios p) x = p x` (`Frozen_Tree.tex:159-181`). -/
theorem treeProb_empiricalBranchRatios {n : ℕ} {p : EuclideanSpace ℝ (Bitstring n)}
    (hpos : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1) (x : Bitstring n) :
    treeProb (empiricalBranchRatios p) x = p x := by
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset (Bitstring 0)) = {x} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ x, fun y _ ↦ Subsingleton.elim y x⟩
    rw [huniv, Finset.sum_singleton] at hsum
    simp [hsum]
  | succ n ih =>
    let s0 : ℝ := ∑ w : Bitstring n, p (Fin.cons false w)
    let s1 : ℝ := ∑ w : Bitstring n, p (Fin.cons true w)
    have hs0_pos : 0 < s0 := Finset.sum_pos (fun w _ ↦ hpos _) Finset.univ_nonempty
    have hs1_pos : 0 < s1 := Finset.sum_pos (fun w _ ↦ hpos _) Finset.univ_nonempty
    have hs_tot : s0 + s1 = 1 := by
      rw [← Equiv.sum_comp (bitstringSuccEquiv n)] at hsum
      simpa [s0, s1, Fintype.sum_prod_type, Fintype.sum_bool, bitstringSuccEquiv, add_comm]
        using hsum
    let p0 : EuclideanSpace ℝ (Bitstring n) :=
      (EuclideanSpace.equiv (Bitstring n) ℝ).symm fun w ↦ s0⁻¹ * p (Fin.cons false w)
    let p1 : EuclideanSpace ℝ (Bitstring n) :=
      (EuclideanSpace.equiv (Bitstring n) ℝ).symm fun w ↦ s1⁻¹ * p (Fin.cons true w)
    have hp0_pos : ∀ w, 0 < p0 w := fun w ↦ mul_pos (inv_pos.mpr hs0_pos) (hpos _)
    have hp1_pos : ∀ w, 0 < p1 w := fun w ↦ mul_pos (inv_pos.mpr hs1_pos) (hpos _)
    have hp0_sum : ∑ w, p0 w = 1 := by
      change ∑ w : Bitstring n, s0⁻¹ * p (Fin.cons false w) = 1
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hs0_pos.ne'
    have hp1_sum : ∑ w, p1 w = 1 := by
      change ∑ w : Bitstring n, s1⁻¹ * p (Fin.cons true w) = 1
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hs1_pos.ne'
    have hx_eq : x = Fin.cons (x 0) (fun k ↦ x k.succ) :=
      ((bitstringSuccEquiv n).right_inv x).symm
    rw [hx_eq]
    cases hb : x 0
    · rw [treeProb_cons_false]
      have hroot : empiricalBranchRatios p (rootNode n) = s0 := by
        rw [empiricalBranchRatios_rootNode]
        change s0 / (s0 + s1) = s0
        rw [hs_tot, div_one]
      have hleft : (fun u ↦ empiricalBranchRatios p (leftChildNode u)) =
          empiricalBranchRatios p0 := by
        funext u
        rw [empiricalBranchRatios_leftChildNode]
        have hp0_eq : p0 = s0⁻¹ • ((EuclideanSpace.equiv (Bitstring n) ℝ).symm
            fun w ↦ p (Fin.cons false w)) := by
          ext w; simp [p0]
        rw [hp0_eq, empiricalBranchRatios_smul (inv_ne_zero hs0_pos.ne')]
      rw [hroot, hleft, ih hp0_pos hp0_sum]
      simp [p0, mul_inv_cancel_left₀ hs0_pos.ne']
    · rw [treeProb_cons_true]
      have hroot : 1 - empiricalBranchRatios p (rootNode n) = s1 := by
        rw [empiricalBranchRatios_rootNode]
        change 1 - s0 / (s0 + s1) = s1
        rw [hs_tot, div_one]
        linarith
      have hright : (fun u ↦ empiricalBranchRatios p (rightChildNode u)) =
          empiricalBranchRatios p1 := by
        funext u
        rw [empiricalBranchRatios_rightChildNode]
        have hp1_eq : p1 = s1⁻¹ • ((EuclideanSpace.equiv (Bitstring n) ℝ).symm
            fun w ↦ p (Fin.cons true w)) := by
          ext w; simp [p1]
        rw [hp1_eq, empiricalBranchRatios_smul (inv_ne_zero hs1_pos.ne')]
      rw [hroot, hright, ih hp1_pos hp1_sum]
      simp [p1, mul_inv_cancel_left₀ hs1_pos.ne']

/-- Vector-level chain-rule reconstruction `treeProbVec (empiricalBranchRatios p) = p`. -/
theorem treeProbVec_empiricalBranchRatios {n : ℕ} {p : EuclideanSpace ℝ (Bitstring n)}
    (hpos : ∀ x, 0 < p x) (hsum : ∑ x, p x = 1) :
    treeProbVec (empiricalBranchRatios p) = p := by
  ext x
  exact treeProb_empiricalBranchRatios hpos hsum x

/-- Inverse branch-ratio recovery: for any interior branch-ratio assignment `R` in `(0, 1)`,
the empirical branch ratios of `treeProbVec R` recover `R` exactly. -/
@[simp]
theorem empiricalBranchRatios_treeProbVec {n : ℕ} {R : InternalNode n → ℝ}
    (hR : ∀ u, R u ∈ Set.Ioo (0 : ℝ) 1) :
    empiricalBranchRatios (treeProbVec R) = R := by
  induction n with
  | zero =>
    funext u
    exact Fin.elim0 u.1
  | succ n ih =>
    have h0_ne : R (rootNode n) ≠ 0 := (hR (rootNode n)).1.ne'
    have h1_ne : 1 - R (rootNode n) ≠ 0 := sub_ne_zero.mpr (hR (rootNode n)).2.ne'
    funext v
    obtain ⟨s, rfl⟩ := (internalNodeSuccEquiv n).symm.surjective v
    cases s with
    | inl unitVal =>
      cases unitVal
      rw [internalNodeSuccEquiv_symm_inl, empiricalBranchRatios_rootNode]
      simp only [treeProbVec_apply, treeProb_cons_false, treeProb_cons_true, ← Finset.mul_sum,
        sum_treeProb_eq_one, mul_one]
      have htot : R (rootNode n) + (1 - R (rootNode n)) = 1 := by ring
      rw [htot, div_one]
    | inr lr =>
      cases lr with
      | inl u =>
        rw [internalNodeSuccEquiv_symm_inr_inl, empiricalBranchRatios_leftChildNode]
        have hvec : ((EuclideanSpace.equiv (Bitstring n) ℝ).symm
            fun w ↦ treeProbVec R (Fin.cons false w)) =
            R (rootNode n) • treeProbVec (fun u' ↦ R (leftChildNode u')) := by
          ext w
          simp [treeProb_cons_false]
        rw [hvec, empiricalBranchRatios_smul h0_ne, ih (fun u' ↦ hR (leftChildNode u'))]
      | inr u =>
        rw [internalNodeSuccEquiv_symm_inr_inr, empiricalBranchRatios_rightChildNode]
        have hvec : ((EuclideanSpace.equiv (Bitstring n) ℝ).symm
            fun w ↦ treeProbVec R (Fin.cons true w)) =
            (1 - R (rootNode n)) • treeProbVec (fun u' ↦ R (rightChildNode u')) := by
          ext w
          simp [treeProb_cons_true]
        rw [hvec, empiricalBranchRatios_smul h1_ne, ih (fun u' ↦ hR (rightChildNode u'))]

/-- Verified $n = 4$ frozen-tree walk calculation from Fig. 2 (`Frozen_Tree.tex:248-250`):
for $x = 0100$ with $R_\varnothing = 0.53$, $1 - R_0 = 0.57$ ($R_0 = 0.43$), $R_{01} = 0.66$,
and $R_{010} = 0.99$, $p(0100) = 0.53 \times 0.57 \times 0.66 \times 0.99 = 0.19739214 \approx
0.1974$. -/
theorem fig2_walk_example (R : InternalNode 4 → ℝ)
    (h_root : R ⟨0, Fin.elim0⟩ = 53 / 100)
    (h_0 : R ⟨1, ![false]⟩ = 43 / 100)
    (h_01 : R ⟨2, ![false, true]⟩ = 66 / 100)
    (h_010 : R ⟨3, ![false, true, false]⟩ = 99 / 100) :
    treeProb R ![false, true, false, false] = 9869607 / 50000000 := by
  unfold treeProb
  rw [Fin.prod_univ_four]
  have hp0 : prefixAt ![false, true, false, false] 0 = ⟨0, Fin.elim0⟩ := by
    refine Sigma.ext rfl ?_
    exact Fin.heq_fun_iff rfl |>.mpr fun j ↦ Fin.elim0 j
  have hp1 : prefixAt ![false, true, false, false] 1 = ⟨1, ![false]⟩ := by
    refine Sigma.ext rfl ?_
    refine Fin.heq_fun_iff rfl |>.mpr fun j ↦ ?_
    fin_cases j
    rfl
  have hp2 : prefixAt ![false, true, false, false] 2 = ⟨2, ![false, true]⟩ := by
    refine Sigma.ext rfl ?_
    refine Fin.heq_fun_iff rfl |>.mpr fun j ↦ ?_
    fin_cases j <;> rfl
  have hp3 : prefixAt ![false, true, false, false] 3 = ⟨3, ![false, true, false]⟩ := by
    refine Sigma.ext rfl ?_
    refine Fin.heq_fun_iff rfl |>.mpr fun j ↦ ?_
    fin_cases j <;> rfl
  simp only [branchFactor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Bool.false_eq_true, ↓reduceIte, hp0, hp1, hp2, hp3,
    h_root, h_0, h_01, h_010]
  norm_num

end Papers.arxiv_2607_04054
