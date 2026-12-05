module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiantan Hong, Rupanshu Soi, Yihong Zhang,
   Alex Aiken, "Rewrite System Showdown: Stochastic Search vs. EqSat", arXiv:2605.19005,
   https://arxiv.org/abs/2605.19005. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2605_19005.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix Chain Multiplication: Cost, Dynamic Programming, and E-Graph Compression

Formalization of Section 3.1 (`sec:matmul`, `main.tex:270-341`) and the matrix-chain compression
analysis in Section 4 (`main.tex:591-593`) of Hong, Soi, Zhang, and Aiken,
*Rewrite System Showdown: Stochastic Search vs. EqSat* (`arXiv:2605.19005`).

## Main definitions

- `chainCost`: exact scalar multiplication cost of a parenthesization `t : BinaryTree Unit`
  of matrices with dimensions `d i × d (i + 1)` (`main.tex:277`).
- `dpCost`: standard `O(N^3)` dynamic programming optimal cost recurrence (`main.tex:283`).
- `RightAssocStep`, `AssocStep`: single-step associativity rewrites `(XY)Z → X(YZ)` and
  `X(YZ) → (XY)Z` forming the 1-skeleton of the associahedron `K_n` (`main.tex:279, 332`).
- `matmulEClasses`, `matmulSplitENodes`: e-classes and binary split e-nodes of the saturated
  e-graph for a matrix chain of length `n` (`main.tex:333, 593`).

## Main results

- `matmul_example_left_cost`, `matmul_example_right_cost`, `matmul_example_left_lt_right`:
  for the `2 × 3`, `3 × 4`, `4 × 5` chain (`main.tex:274-278`), `(AB)C` requires `64` scalar
  multiplications and `A(BC)` requires `90`, so `(AB)C` is strictly faster (noting the prose slip
  at `main.tex:278`).
- `dpCost_le_chainCost` and `exists_chainCost_eq_dpCost`: global optimality of the DP recurrence.
- `relatesInSteps_rightAssoc_rightComb` and `assocStep_connected`: every two parenthesizations of
  the same length are connected by associativity rewrites in at most `2 * m` steps.
- `card_parenthesizations_eq_catalan` and `catalan_exp_lower_bound`: the search space has exact
  cardinality `catalan m` with exponential lower bound `4 ^ m ≤ (2 * m + 1) * (m + 1) * catalan m`.
- `card_matmulEClasses`, `card_matmulSplitENodes`, `six_mul_card_matmulSplitENodes`, and
  `matmul_egraph_represents_all_trees`: exact `O(n^3)` saturated e-graph compression
  (`Nat.choose (n + 1) 2` e-classes and `n + Nat.choose (n + 1) 3` total e-nodes) representing all
  `catalan (n - 1)` parenthesizations.
-/

public section

namespace Papers.arxiv_2605_19005

/-! ### Parenthesizations, multiplication cost, and concrete 3-matrix example (`main.tex:273-278`)
-/

/-- Exact scalar multiplication cost of parenthesization `t : BinaryTree Unit` starting at matrix
index `i`, where matrix `r` has shape `d r × d (r + 1)` (`main.tex:277`).
`BinaryTree.nil` denotes a single matrix (cost `0`), and `BinaryTree.node () l r` multiplies
subchains `[i, k)` and `[k, j)` at cost `d i * d k * d j`. -/
public def chainCost (d : ℕ → ℕ) : ℕ → BinaryTree Unit → ℕ
  | _, .nil => 0
  | i, .node () l r =>
    let k := i + l.numNodes + 1
    let j := k + r.numNodes + 1
    chainCost d i l + chainCost d k r + d i * d k * d j

/-- Cost of a single matrix leaf is `0`. -/
@[simp] public theorem chainCost_nil (d : ℕ → ℕ) (i : ℕ) : chainCost d i .nil = 0 := by rfl

/-- Cost recurrence at an internal multiplication node. -/
@[simp] public theorem chainCost_node (d : ℕ → ℕ) (i : ℕ) (l r : BinaryTree Unit) :
    chainCost d i (.node () l r) =
      chainCost d i l + chainCost d (i + l.numNodes + 1) r +
        d i * d (i + l.numNodes + 1) * d (i + l.numNodes + 1 + r.numNodes + 1) := by
  rfl

/-- Dimension vector `2 × 3`, `3 × 4`, `4 × 5` from the Section 3.1 example (`main.tex:274`). -/
public def matmulExampleDims : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 5
  | _ => 1

/-- Left-associated 3-matrix product `(AB)C`. -/
public def treeLeft3 : BinaryTree Unit := .node () (.node () .nil .nil) .nil

/-- Right-associated 3-matrix product `A(BC)`. -/
public def treeRight3 : BinaryTree Unit := .node () .nil (.node () .nil .nil)

/-- `treeLeft3` has 2 internal multiplication nodes (3 matrices). -/
@[simp] public theorem treeLeft3_numNodes : treeLeft3.numNodes = 2 := by rfl

/-- `treeRight3` has 2 internal multiplication nodes (3 matrices). -/
@[simp] public theorem treeRight3_numNodes : treeRight3.numNodes = 2 := by rfl

/-- `(AB)C` requires `2 * 3 * 4 + 2 * 4 * 5 = 64` scalar multiplications (`main.tex:278`). -/
public theorem matmul_example_left_cost :
    chainCost matmulExampleDims 0 treeLeft3 = 64 := by
  simp [treeLeft3, matmulExampleDims, BinaryTree.numNodes]

/-- `A(BC)` requires `3 * 4 * 5 + 2 * 3 * 5 = 90` scalar multiplications (`main.tex:278`). -/
public theorem matmul_example_right_cost :
    chainCost matmulExampleDims 0 treeRight3 = 90 := by
  simp [treeRight3, matmulExampleDims, BinaryTree.numNodes]

/-- Discrepancy witness for `main.tex:278`: `(AB)C` (64 multiplications) is strictly faster than
`A(BC)` (90 multiplications), correcting the prose slip that named `A(BC)` faster. -/
public theorem matmul_example_left_lt_right :
    chainCost matmulExampleDims 0 treeLeft3 < chainCost matmulExampleDims 0 treeRight3 := by
  rw [matmul_example_left_cost, matmul_example_right_cost]
  omega

/-! ### Standard `O(N^3)` dynamic programming optimality (`main.tex:283`) -/

/-- Dynamic programming optimal multiplication cost for `m + 1` matrices starting at index `i`
(`main.tex:283`). -/
public def dpCost (d : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, m + 1 =>
    (Finset.univ : Finset (Fin (m + 1))).inf' Finset.univ_nonempty fun s ↦
      dpCost d i s.val + dpCost d (i + s.val + 1) (m - s.val) +
        d i * d (i + s.val + 1) * d (i + m + 2)
termination_by _ m => m
decreasing_by
  · exact s.isLt
  · omega

/-- Base case: optimal cost for a single matrix (`m = 0` multiplications) is `0`. -/
@[simp] public theorem dpCost_zero (d : ℕ → ℕ) (i : ℕ) : dpCost d i 0 = 0 := by
  rw [dpCost]

/-- Split bound for `dpCost`: for any split `s : Fin (m + 1)`, `dpCost` is at most the
split cost. -/
public theorem dpCost_le_split (d : ℕ → ℕ) (i m : ℕ) (s : Fin (m + 1)) :
    dpCost d i (m + 1) ≤
      dpCost d i s.val + dpCost d (i + s.val + 1) (m - s.val) +
        d i * d (i + s.val + 1) * d (i + m + 2) := by
  rw [dpCost]
  exact Finset.inf'_le _ (Finset.mem_univ s)

/-- Existence of an optimal split achieving `dpCost d i (m + 1)`. -/
public theorem exists_split_dpCost (d : ℕ → ℕ) (i m : ℕ) :
    ∃ s : Fin (m + 1),
      dpCost d i (m + 1) =
        dpCost d i s.val + dpCost d (i + s.val + 1) (m - s.val) +
          d i * d (i + s.val + 1) * d (i + m + 2) := by
  rw [dpCost]
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun s : Fin (m + 1) ↦
      dpCost d i s.val + dpCost d (i + s.val + 1) (m - s.val) +
        d i * d (i + s.val + 1) * d (i + m + 2))
  exact ⟨s, hs⟩

/-- **DP Lower Bound (`main.tex:283`)**: `dpCost d i t.numNodes` is a lower bound on
`chainCost d i t` for every parenthesization `t : BinaryTree Unit`. -/
public theorem dpCost_le_chainCost (d : ℕ → ℕ) :
    ∀ (t : BinaryTree Unit) (i : ℕ), dpCost d i t.numNodes ≤ chainCost d i t
  | .nil, i => by simp [BinaryTree.numNodes]
  | .node () l r, i => by
    have hnum : (BinaryTree.node () l r).numNodes = l.numNodes + r.numNodes + 1 := by
      simp [BinaryTree.numNodes]
    rw [hnum, chainCost_node]
    let s : Fin (l.numNodes + r.numNodes + 1) := ⟨l.numNodes, by omega⟩
    have hle := dpCost_le_split d i (l.numNodes + r.numNodes) s
    have hsub : l.numNodes + r.numNodes - s.val = r.numNodes := by simp [s]
    have hadd : i + (l.numNodes + r.numNodes) + 2 = i + l.numNodes + 1 + r.numNodes + 1 := by omega
    rw [hsub, hadd] at hle
    have hl := dpCost_le_chainCost d l i
    have hr := dpCost_le_chainCost d r (i + l.numNodes + 1)
    dsimp only [s] at hle
    omega

/-- **DP Achievability (`main.tex:283`)**: for every `m` and starting index `i`, there exists a
parenthesization of `m + 1` matrices achieving `dpCost d i m`. -/
public theorem exists_chainCost_eq_dpCost (d : ℕ → ℕ) :
    ∀ (m i : ℕ), ∃ t : BinaryTree Unit, t.numNodes = m ∧ chainCost d i t = dpCost d i m
  | 0, i => ⟨.nil, rfl, by simp⟩
  | m + 1, i => by
    obtain ⟨s, hs⟩ := exists_split_dpCost d i m
    have hlt1 : s.val < m + 1 := s.isLt
    have hlt2 : m - s.val < m + 1 := by omega
    obtain ⟨l, hl_num, hl_cost⟩ := exists_chainCost_eq_dpCost d s.val i
    obtain ⟨r, hr_num, hr_cost⟩ := exists_chainCost_eq_dpCost d (m - s.val) (i + s.val + 1)
    refine ⟨.node () l r, ?_, ?_⟩
    · simp only [BinaryTree.numNodes, hl_num, hr_num]
      omega
    · rw [chainCost_node, hl_num, hr_num, hl_cost, hr_cost, hs]
      have hidx : i + s.val + 1 + (m - s.val) + 1 = i + m + 2 := by omega
      rw [hidx]
termination_by m _ => m

/-- **Global DP Optimality (`main.tex:283`)**: `dpCost d 0 m` is the exact minimum of
`chainCost d 0` over all parenthesizations in `BinaryTree.treesOfNumNodesEq m`. -/
public theorem dpCost_is_global_optimum (d : ℕ → ℕ) (m : ℕ) :
    (∀ t ∈ BinaryTree.treesOfNumNodesEq m, dpCost d 0 m ≤ chainCost d 0 t) ∧
      ∃ t ∈ BinaryTree.treesOfNumNodesEq m, chainCost d 0 t = dpCost d 0 m := by
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [BinaryTree.mem_treesOfNumNodesEq] at ht
    simpa [ht] using dpCost_le_chainCost d t 0
  · obtain ⟨t, hnum, hcost⟩ := exists_chainCost_eq_dpCost d m 0
    exact ⟨t, BinaryTree.mem_treesOfNumNodesEq.mpr hnum, hcost⟩

/-- On the Section 3.1 concrete example (`2 × 3`, `3 × 4`, `4 × 5`), dynamic programming returns
the optimal cost `64` (attained by `(AB)C`). -/
public theorem dpCost_matmulExampleDims_eq : dpCost matmulExampleDims 0 2 = 64 := by
  have hglob := dpCost_is_global_optimum matmulExampleDims 2
  have hle : dpCost matmulExampleDims 0 2 ≤ 64 := by
    have hmem : treeLeft3 ∈ BinaryTree.treesOfNumNodesEq 2 := by
      rw [BinaryTree.mem_treesOfNumNodesEq, treeLeft3_numNodes]
    simpa [matmul_example_left_cost] using hglob.1 treeLeft3 hmem
  rcases hglob.2 with ⟨t, ht, hcost⟩
  rw [BinaryTree.mem_treesOfNumNodesEq] at ht
  have h64 : 64 ≤ chainCost matmulExampleDims 0 t := by
    cases t with
    | nil => simp [BinaryTree.numNodes] at ht
    | node u l r =>
      cases u
      cases l with
      | nil =>
        cases r with
        | nil => simp [BinaryTree.numNodes] at ht
        | node u' rl rr =>
          cases u'
          cases rl <;> cases rr <;> simp [BinaryTree.numNodes] at ht
          change 64 ≤ chainCost matmulExampleDims 0 treeRight3
          rw [matmul_example_right_cost]
          omega
      | node u' ll lr =>
        cases u'
        cases ll <;> cases lr <;> cases r <;> simp [BinaryTree.numNodes] at ht <;> try omega
        change 64 ≤ chainCost matmulExampleDims 0 treeLeft3
        rw [matmul_example_left_cost]
  omega

/-! ### Associativity rewrites and associahedron connectivity (`main.tex:279, 332`) -/

/-- Single-step right-associativity rewrite `(XY)Z → X(YZ)` applied at any subterm
(`main.tex:279`). -/
public inductive RightAssocStep : BinaryTree Unit → BinaryTree Unit → Prop
  | root (a b c : BinaryTree Unit) :
      RightAssocStep (.node () (.node () a b) c) (.node () a (.node () b c))
  | left {l l' r : BinaryTree Unit} :
      RightAssocStep l l' → RightAssocStep (.node () l r) (.node () l' r)
  | right {l r r' : BinaryTree Unit} :
      RightAssocStep r r' → RightAssocStep (.node () l r) (.node () l r')

/-- Two-way associativity rewrite `(XY)Z ↔ X(YZ)` (adjacency in the 1-skeleton of the
associahedron `K_n`, `main.tex:279, 332`). -/
public def AssocStep (s t : BinaryTree Unit) : Prop :=
  RightAssocStep s t ∨ RightAssocStep t s

/-- `RightAssocStep` preserves the number of internal multiplication nodes (chain length). -/
public theorem rightAssocStep_numNodes {s t : BinaryTree Unit} (h : RightAssocStep s t) :
    s.numNodes = t.numNodes := by
  induction h with
  | root a b c => simp [BinaryTree.numNodes]; omega
  | left _ ih => simp [BinaryTree.numNodes, ih]
  | right _ ih => simp [BinaryTree.numNodes, ih]

/-- `AssocStep` preserves the number of internal multiplication nodes. -/
public theorem assocStep_numNodes {s t : BinaryTree Unit} (h : AssocStep s t) :
    s.numNodes = t.numNodes := by
  rcases h with h | h
  · exact rightAssocStep_numNodes h
  · exact (rightAssocStep_numNodes h).symm

/-- Canonical right-associated comb of `m` multiplications (`A_0 (A_1 (⋯ A_m))`). -/
public def rightComb : ℕ → BinaryTree Unit
  | 0 => .nil
  | m + 1 => .node () .nil (rightComb m)

/-- Number of nodes in `rightComb m` is `m`. -/
@[simp] public theorem rightComb_numNodes (m : ℕ) : (rightComb m).numNodes = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [rightComb, BinaryTree.numNodes, ih]

/-- Length of the right spine of a binary tree. -/
public def rightSpineLen : BinaryTree Unit → ℕ
  | .nil => 0
  | .node () _ r => rightSpineLen r + 1

/-- The right spine length is always at most `numNodes`. -/
public theorem rightSpineLen_le_numNodes : ∀ t : BinaryTree Unit, rightSpineLen t ≤ t.numNodes
  | .nil => le_rfl
  | .node () l r => by
    have hr := rightSpineLen_le_numNodes r
    simp only [rightSpineLen, BinaryTree.numNodes]
    omega

/-- A binary tree has `rightSpineLen t = t.numNodes` iff it is the canonical `rightComb`. -/
public theorem eq_rightComb_of_rightSpineLen_eq :
    ∀ t : BinaryTree Unit, rightSpineLen t = t.numNodes → t = rightComb t.numNodes
  | .nil, _ => rfl
  | .node () l r, h => by
    have hr := rightSpineLen_le_numNodes r
    simp only [rightSpineLen, BinaryTree.numNodes] at h
    have hl0 : l.numNodes = 0 := by omega
    have hr_eq : rightSpineLen r = r.numNodes := by omega
    have hl : l = .nil := by
      cases l with
      | nil => rfl
      | node _ _ _ => simp [BinaryTree.numNodes] at hl0
    subst hl
    have hrec := eq_rightComb_of_rightSpineLen_eq r hr_eq
    have hnum : (BinaryTree.node () .nil r).numNodes = r.numNodes + 1 := by
      simp [BinaryTree.numNodes]
    rw [hnum, rightComb]
    exact congrArg (BinaryTree.node () .nil) hrec

/-- Every parenthesization `t` reaches `rightComb t.numNodes` in exactly
`t.numNodes - rightSpineLen t` right-associativity rewrites (`Relation.RelatesInSteps`). -/
public theorem relatesInSteps_rightAssoc_rightComb :
    ∀ (k : ℕ) (t : BinaryTree Unit), t.numNodes - rightSpineLen t = k →
      Relation.RelatesInSteps RightAssocStep t (rightComb t.numNodes) k
  | 0, t, hk => by
    have hle := rightSpineLen_le_numNodes t
    have heq : rightSpineLen t = t.numNodes := by omega
    rw [← eq_rightComb_of_rightSpineLen_eq t heq]
    exact Relation.RelatesInSteps.refl t
  | k + 1, .nil, hk => by simp [BinaryTree.numNodes, rightSpineLen] at hk
  | k + 1, .node () .nil r, hk => by
    have hnum : (BinaryTree.node () .nil r).numNodes = r.numNodes + 1 := by
      simp [BinaryTree.numNodes]
    have hsub : r.numNodes - rightSpineLen r = k + 1 := by
      simp only [hnum, rightSpineLen] at hk
      omega
    have hrec := relatesInSteps_rightAssoc_rightComb (k + 1) r hsub
    rw [hnum, rightComb]
    exact hrec.map (BinaryTree.node () .nil) (fun _ _ h ↦ RightAssocStep.right h)
  | k + 1, .node () (.node () a b) c, hk => by
    let t' : BinaryTree Unit := .node () a (.node () b c)
    have hstep : RightAssocStep (.node () (.node () a b) c) t' := RightAssocStep.root a b c
    have hnum : t'.numNodes = (BinaryTree.node () (.node () a b) c).numNodes :=
      (rightAssocStep_numNodes hstep).symm
    have hspine : rightSpineLen t' = rightSpineLen (.node () (.node () a b) c) + 1 := by
      simp [t', rightSpineLen]
    have hle := rightSpineLen_le_numNodes (.node () (.node () a b) c)
    have hsub : t'.numNodes - rightSpineLen t' = k := by omega
    have hrec := relatesInSteps_rightAssoc_rightComb k t' hsub
    rw [← hnum]
    exact Relation.RelatesInSteps.head _ _ _ _ hstep hrec

/-- **Associahedron Connectivity (`main.tex:279, 332`)**: any two parenthesizations `s, t` of the
same chain length (`s.numNodes = t.numNodes`) are connected by at most `2 * s.numNodes`
associativity rewrites (`AssocStep`). -/
public theorem assocStep_connected {s t : BinaryTree Unit} (h : s.numNodes = t.numNodes) :
    Relation.RelatesWithinSteps AssocStep s t (2 * s.numNodes) := by
  have hs := relatesInSteps_rightAssoc_rightComb (s.numNodes - rightSpineLen s) s rfl
  have ht := relatesInSteps_rightAssoc_rightComb (t.numNodes - rightSpineLen t) t rfl
  have hs' : Relation.RelatesInSteps AssocStep s (rightComb s.numNodes)
      (s.numNodes - rightSpineLen s) :=
    hs.map (r' := AssocStep) id (fun _ _ hr ↦ Or.inl hr)
  have ht_rev : ∀ {u v : BinaryTree Unit} {k : ℕ},
      Relation.RelatesInSteps RightAssocStep u v k →
      Relation.RelatesInSteps AssocStep v u k := by
    intro u v k hsteps
    induction hsteps with
    | refl => exact Relation.RelatesInSteps.refl _
    | tail _ _ _ _ hstep ih =>
      exact Relation.RelatesInSteps.head _ _ _ _ (Or.inr hstep) ih
  have ht' : Relation.RelatesInSteps AssocStep (rightComb s.numNodes) t
      (t.numNodes - rightSpineLen t) := by
    rw [h]
    exact ht_rev ht
  have hcomb := hs'.trans ht'
  refine ⟨(s.numNodes - rightSpineLen s) + (t.numNodes - rightSpineLen t), ?_, hcomb⟩
  omega

/-- Every two parenthesizations of the same chain length are equivalent under `RightAssocStep`
(`RewriteEquiv RightAssocStep s t`). -/
public theorem rightAssoc_rewriteEquiv_of_numNodes_eq {s t : BinaryTree Unit}
    (h : s.numNodes = t.numNodes) : RewriteEquiv RightAssocStep s t := by
  have hs := refines_imp_rewriteEquiv
    (refines_of_relatesInSteps (relatesInSteps_rightAssoc_rightComb _ s rfl))
  have ht := refines_imp_rewriteEquiv
    (refines_of_relatesInSteps (relatesInSteps_rightAssoc_rightComb _ t rfl))
  rw [h] at hs
  exact rewriteEquiv_trans hs (rewriteEquiv_symm ht)

/-! ### Exponential Catalan search space vs. `O(n^3)` saturated e-graph (`main.tex:333, 593`) -/

/-- Exact search-space cardinality: the number of parenthesizations of `m + 1` matrices is the
`m`-th Catalan number `catalan m` (reusing `Mathlib.Combinatorics.Enumerative.Catalan.Tree`). -/
public theorem card_parenthesizations_eq_catalan (m : ℕ) :
    (BinaryTree.treesOfNumNodesEq m).card = catalan m :=
  BinaryTree.treesOfNumNodesEq_card_eq_catalan m

/-- Exponential lower bound on the Catalan search space (`main.tex:593`):
`4 ^ m ≤ (2 * m + 1) * (m + 1) * #(BinaryTree.treesOfNumNodesEq m)`. -/
public theorem catalan_exp_lower_bound (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * (m + 1) * (BinaryTree.treesOfNumNodesEq m).card := by
  rw [card_parenthesizations_eq_catalan, mul_assoc, succ_mul_catalan_eq_centralBinom]
  have hfour : 4 ^ m = 2 ^ (2 * m) := by
    rw [pow_mul]
    norm_num
  have hsum : 2 ^ (2 * m) = ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k :=
    (Nat.sum_range_choose (2 * m)).symm
  rw [hfour, hsum]
  calc
    ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k
        ≤ ∑ _k ∈ Finset.range (2 * m + 1), m.centralBinom := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Nat.centralBinom_eq_two_mul_choose]
      have hmid : (2 * m) / 2 = m := by omega
      simpa [hmid] using Nat.choose_le_middle k (2 * m)
    _ = (2 * m + 1) * m.centralBinom := by
      simp [Finset.sum_const]

/-- E-classes of the saturated e-graph for a matrix chain of length `n`: all contiguous
subchains `(i, j)` with `0 ≤ i < j ≤ n`. -/
public def matmulEClasses (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun p ↦ p.1 < p.2

/-- Binary multiplication e-nodes of the saturated e-graph for a matrix chain of length `n`:
all triples `(i, k, j)` with `0 ≤ i < k < j ≤ n`, representing e-node `[i, k) * [k, j)`
inside e-class `[i, j)`. -/
public def matmulSplitENodes (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
    fun p ↦ p.1 < p.2.1 ∧ p.2.1 < p.2.2

/-- Membership characterization for `matmulEClasses`. -/
public theorem mem_matmulEClasses_iff {n i j : ℕ} :
    (i, j) ∈ matmulEClasses n ↔ i < j ∧ j ≤ n := by
  simp only [matmulEClasses, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Membership characterization for `matmulSplitENodes`. -/
public theorem mem_matmulSplitENodes_iff {n i k j : ℕ} :
    (i, k, j) ∈ matmulSplitENodes n ↔ i < k ∧ k < j ∧ j ≤ n := by
  simp only [matmulSplitENodes, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Exact e-class count of the saturated matrix-chain e-graph: `Nat.choose (n + 1) 2`. -/
public theorem card_matmulEClasses (n : ℕ) :
    (matmulEClasses n).card = Nat.choose (n + 1) 2 := by
  have hbij : (matmulEClasses n).card = ((Finset.range (n + 1)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset ℕ)) ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨i, j⟩
      rw [mem_matmulEClasses_iff] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (by omega)⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨i₁, j₁⟩
      rcases p₂ with ⟨i₂, j₂⟩
      rw [mem_matmulEClasses_iff] at hp₁ hp₂
      have h1 : i₁ ∈ ({i₂, j₂} : Finset ℕ) := heq ▸ Finset.mem_insert_self i₁ {j₁}
      have h2 : j₁ ∈ ({i₂, j₂} : Finset ℕ) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
      have h3 : i₂ ∈ ({i₁, j₁} : Finset ℕ) := heq.symm ▸ Finset.mem_insert_self i₂ {j₂}
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
      ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      have ha : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hs.1 (by simp)))
      have hb : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hs.1 (by simp)))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), mem_matmulEClasses_iff.mpr ⟨hlt, hb⟩, rfl⟩
      · exact ⟨(b, a), mem_matmulEClasses_iff.mpr ⟨hgt, ha⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_range]

/-- Exact binary e-node count of the saturated matrix-chain e-graph: `Nat.choose (n + 1) 3`. -/
public theorem card_matmulSplitENodes (n : ℕ) :
    (matmulSplitENodes n).card = Nat.choose (n + 1) 3 := by
  have hbij : (matmulSplitENodes n).card = ((Finset.range (n + 1)).powersetCard 3).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2.1, p.2.2} : Finset ℕ)) ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨i, k, j⟩
      rw [mem_matmulSplitENodes_iff] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      · rw [Finset.card_insert_of_notMem, Finset.card_pair (by dsimp only; omega)]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨i₁, k₁, j₁⟩
      rcases p₂ with ⟨i₂, k₂, j₂⟩
      rw [mem_matmulSplitENodes_iff] at hp₁ hp₂
      have hm1 : i₁ ∈ ({i₂, k₂, j₂} : Finset ℕ) := heq ▸ by simp
      have hm2 : k₁ ∈ ({i₂, k₂, j₂} : Finset ℕ) := heq ▸ by simp
      have hm3 : j₁ ∈ ({i₂, k₂, j₂} : Finset ℕ) := heq ▸ by simp
      have hn1 : i₂ ∈ ({i₁, k₁, j₁} : Finset ℕ) := heq.symm ▸ by simp
      have hn2 : k₂ ∈ ({i₁, k₁, j₁} : Finset ℕ) := heq.symm ▸ by simp
      have hn3 : j₂ ∈ ({i₁, k₁, j₁} : Finset ℕ) := heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hn1 hn2 hn3
      have hi : i₁ = i₂ := by omega
      have hj : j₁ = j₂ := by omega
      have hk : k₁ = k₂ := by omega
      simp [hi, hk, hj]
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_three.mp hs.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
      have ha : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hs.1 (by simp)))
      have hb : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hs.1 (by simp)))
      have hc : c ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hs.1 (by simp)))
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
        rcases lt_or_gt_of_ne hac with h2 | h2 <;>
        rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact ⟨(a, b, c), mem_matmulSplitENodes_iff.mpr ⟨h1, h3, hc⟩, rfl⟩
      · exact ⟨(a, c, b), mem_matmulSplitENodes_iff.mpr ⟨h2, h3, hb⟩, by ext x; simp; tauto⟩
      · omega
      · exact ⟨(c, a, b), mem_matmulSplitENodes_iff.mpr ⟨h2, h1, hb⟩, by ext x; simp; tauto⟩
      · exact ⟨(b, a, c), mem_matmulSplitENodes_iff.mpr ⟨h1, h2, hc⟩, by ext x; simp; tauto⟩
      · omega
      · exact ⟨(b, c, a), mem_matmulSplitENodes_iff.mpr ⟨h3, h2, ha⟩, by ext x; simp; tauto⟩
      · exact ⟨(c, b, a), mem_matmulSplitENodes_iff.mpr ⟨h3, h1, ha⟩, by ext x; simp; tauto⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_range]

/-- **Exact `O(n^3)` E-Graph Space Complexity (`main.tex:333, 593`)**:
`6 * #(matmulSplitENodes n) = (n + 1) * n * (n - 1)`, so the saturated e-graph has total e-node
count `n + (n + 1) * n * (n - 1) / 6 = Θ(n^3)` while compactly representing all `catalan (n - 1)`
parenthesizations. -/
public theorem six_mul_card_matmulSplitENodes (n : ℕ) :
    6 * (matmulSplitENodes n).card = (n + 1) * n * (n - 1) := by
  rw [card_matmulSplitENodes]
  cases n with
  | zero => decide
  | succ m =>
    cases m with
    | zero => decide
    | succ k =>
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (k + 3) 3
      have hdesc' : (k + 1) * (k + 2) * (k + 3) = 6 * Nat.choose (k + 3) 3 := by
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at hdesc
        have h1 : k + 3 - 2 = k + 1 := by omega
        have h2 : k + 3 - 1 = k + 2 := by omega
        have h3 : k + 3 - 0 = k + 3 := by omega
        rw [h1, h2, h3] at hdesc
        linarith
      have hsub : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hsub]
      linarith

/-- Predicate stating that every subterm span and internal split of parenthesization `t`
starting at index `i` is represented in the saturated e-graph `(matmulEClasses n,
matmulSplitENodes n)`. -/
public def RepresentedInMatmulEGraph (n : ℕ) : ℕ → BinaryTree Unit → Prop
  | i, .nil => (i, i + 1) ∈ matmulEClasses n
  | i, .node () l r =>
    let k := i + l.numNodes + 1
    let j := k + r.numNodes + 1
    (i, j) ∈ matmulEClasses n ∧
      (i, k, j) ∈ matmulSplitENodes n ∧
      RepresentedInMatmulEGraph n i l ∧
      RepresentedInMatmulEGraph n k r

/-- **Completeness of the Saturated Matrix-Chain E-Graph (`main.tex:593`)**: every
parenthesization `t` of a subchain `[i, i + t.numNodes + 1)` with `i + t.numNodes + 1 ≤ n`
is completely represented inside the `O(n^3)` saturated e-graph. -/
public theorem matmul_egraph_represents_all_trees (n : ℕ) :
    ∀ (t : BinaryTree Unit) (i : ℕ), i + t.numNodes + 1 ≤ n →
      RepresentedInMatmulEGraph n i t
  | .nil, i, hi => by
    simp only [BinaryTree.numNodes] at hi
    exact mem_matmulEClasses_iff.mpr ⟨by omega, by omega⟩
  | .node () l r, i, hi => by
    simp only [BinaryTree.numNodes] at hi
    refine ⟨mem_matmulEClasses_iff.mpr ⟨by omega, by omega⟩,
      mem_matmulSplitENodes_iff.mpr ⟨by omega, by omega, by omega⟩,
      matmul_egraph_represents_all_trees n l i (by omega),
      matmul_egraph_represents_all_trees n r (i + l.numNodes + 1) (by omega)⟩

end Papers.arxiv_2605_19005

end
