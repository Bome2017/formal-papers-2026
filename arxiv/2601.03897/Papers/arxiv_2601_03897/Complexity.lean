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

public import Papers.arxiv_2601_03897.Correctness
public import Papers.arxiv_2601_03897.Discrepancies
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Claim 1 Complexity Bounds, Balanced/Perfect Logarithmic Bounds, and Non-Vacuity Witnesses

This module proves the paper's main complexity statement (**Claim 1**, `c:complexity`,
`main.tex:347-352`), the Section 2 and Section 4 logarithmic bounds on balanced and fully balanced
(perfect) binary search trees (`main.tex:87, 609`), the total-degree per-rule work bound
parameterized by incident dashed-edge degree, and unconditional non-vacuity witnesses exercising
`repairedMain_correct` on Figure 1 and all Case 3 swap depths.

## Main definitions

- `opWorkBound`: uniform linear worst-case rooted-matching work bound
  `(n + 10) * (4 * ruleWorkConst)`.
- `totalDegWorkConst`: per-rule total-degree work bound parameterized by maximum incident dashed
  degree `D`.
- `balancedOpWorkBound`: uniform logarithmic work bound on balanced BSTs.
- `mkValidInputGraph`: constructive Section 3 linked-list input host graph builder.

## Main results

- `claim1_insert_linear`, `claim1_search_linear`, `claim1_delete_linear`: exact `n + c` step and
  `opWorkBound n` work bounds for all three operations (Claim 1, `main.tex:347-350`).
- `claim1_isBigO_linear`: formal `Asymptotics.IsBigO Filter.atTop` linear bound `O(n)`.
- `claim1_totalDeg_per_rule_bound`: constant per-rule `totalDegMatchWork` under bounded incident
  dashed degree `D`.
- `literal_searchLoop_terminates_le_numNodes`: direct proof of the paper's `main.tex:352` argument
  that `{go_right1, go_left1}!` terminates in at most `n` iterations.
- `balanced_insert_log_bound`, `balanced_search_log_bound`, `balanced_delete_log_bound`,
  `balanced_isBigO_log`, `perfect_delete_log_bound`, `perfect_searchLoop_le_log`: Section 2 & 4
  logarithmic bounds on balanced and perfect BSTs.
- `isValidInput_mkValidInputGraph`, `fig1_validInput_and_main_witness`, `case3_all_depths_witness`:
  unconditional concrete non-vacuity witnesses on intended-domain host graphs.
-/

public section

namespace Papers.arxiv_2601_03897

open Cslib.DataStructure Filter

/-! ### Height vs. Node Count and Claim 1 (`c:complexity`, `main.tex:347-352`) -/

/-- The height of any binary tree never exceeds its node count. -/
public theorem binaryTree_height_le_numNodes {α : Type*} (t : BinaryTree α) :
    t.height ≤ t.numNodes := by
  induction t with
  | nil => exact le_rfl
  | node _ l r ihl ihr =>
    dsimp only [BinaryTree.height, BinaryTree.numNodes]
    omega

/-- Uniform worst-case rooted-matching work bound across `Insert`, `Search`, and `Delete` on an
`n`-node BST (`(n + 10) * (4 * ruleWorkConst)`). -/
@[expose] public def opWorkBound (n : ℕ) : ℕ :=
  (n + 10) * (4 * ruleWorkConst)

/-- Claim 1 (Insertion, `main.tex:347-350`): `repairedInsertProg` terminates on every `n`-node BST
in at most `n + 3` rule attempts and at most `opWorkBound n` rooted-matching work. -/
public theorem claim1_insert_linear {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {k : ℤ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt .quiescent)
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hop : ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt) = .insert k) :
    let n := (NodeTree.keys nt).numNodes
    (∃ H steps work, Eval rootedMatchWork repairedInsertProg G (.ok H) steps work) ∧
    (∀ res steps work, Eval rootedMatchWork repairedInsertProg G res steps work →
      ∃ H nt', res = .ok H ∧
        GraphState H instIds ops idx g nt' .quiescent ∧
        NodeTree.keys nt' = SearchTree.insert k (NodeTree.keys nt) ∧
        steps ≤ n + 3 ∧ work ≤ opWorkBound n) := by
  have h := repairedInsert_correct hs ho hop
  have hle : nt.height ≤ (NodeTree.keys nt).numNodes := by
    rw [NodeTree.keys_numNodes]
    exact binaryTree_height_le_numNodes nt
  refine ⟨h.1, fun res steps work hev ↦ ?_⟩
  obtain ⟨H, nt', rfl, hs', hkeys', hsteps, hwork, _⟩ := h.2 res steps work hev
  refine ⟨H, nt', rfl, hs', hkeys', by omega, ?_⟩
  dsimp only [opWorkBound]
  nlinarith

/-- Claim 1 (Querying, `main.tex:347-350`): `repairedSearchProg` terminates on every `n`-node BST
in at most `n + 3` rule attempts and at most `opWorkBound n` rooted-matching work. -/
public theorem claim1_search_linear {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {k : ℤ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt .quiescent)
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hop : ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt) = .search k)
    (hkeys : NodeTree.keys nt = (execOps .nil (ops.take idx)).1)
    (hsd : SearchDashedSpec G instIds ops idx hs.inst.len_eq) :
    let n := (NodeTree.keys nt).numNodes
    (∃ H steps work, Eval rootedMatchWork repairedSearchProg G (.ok H) steps work) ∧
    (∀ res steps work, Eval rootedMatchWork repairedSearchProg G res steps work →
      ∃ H, res = .ok H ∧
        GraphState H instIds ops idx g nt .quiescent ∧
        SearchDashedSpec H instIds ops (idx + 1) hs.inst.len_eq ∧
        steps ≤ n + 3 ∧ work ≤ opWorkBound n) := by
  have h := repairedSearch_correct hs ho hop hkeys hsd
  have hle : nt.height ≤ (NodeTree.keys nt).numNodes := by
    rw [NodeTree.keys_numNodes]
    exact binaryTree_height_le_numNodes nt
  refine ⟨h.1, fun res steps work hev ↦ ?_⟩
  obtain ⟨H, rfl, hs', hsd', hsteps, hwork⟩ := h.2 res steps work hev
  refine ⟨H, rfl, hs', hsd', by omega, ?_⟩
  dsimp only [opWorkBound]
  nlinarith

/-- Claim 1 (Deletion, `main.tex:347-350`): `repairedDeleteProg` terminates on every `n`-node BST
in at most `n + 10` rule attempts and at most `opWorkBound n` rooted-matching work. -/
public theorem claim1_delete_linear {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {k : ℤ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt .quiescent)
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hop : ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt) = .delete k) :
    let n := (NodeTree.keys nt).numNodes
    (∃ H steps work, Eval rootedMatchWork repairedDeleteProg G (.ok H) steps work) ∧
    (∀ res steps work, Eval rootedMatchWork repairedDeleteProg G res steps work →
      ∃ H nt', res = .ok H ∧
        GraphState H instIds ops idx g nt' .quiescent ∧
        NodeTree.keys nt' = eraseLeftMax k (NodeTree.keys nt) ∧
        steps ≤ n + 10 ∧ work ≤ opWorkBound n) := by
  have h := repairedDelete_correct hs ho hop
  have hle : nt.height ≤ (NodeTree.keys nt).numNodes := by
    rw [NodeTree.keys_numNodes]
    exact binaryTree_height_le_numNodes nt
  refine ⟨h.1, fun res steps work hev ↦ ?_⟩
  obtain ⟨H, nt', rfl, hs', hkeys', hsteps, hwork, _⟩ := h.2 res steps work hev
  refine ⟨H, nt', rfl, hs', hkeys', by omega, ?_⟩
  dsimp only [opWorkBound]
  nlinarith

/-- Claim 1 (Asymptotic Big-O form, `main.tex:347-350`): the uniform worst-case operation work
bound `opWorkBound n` is `O(n)` as `n → ∞`. -/
public theorem claim1_isBigO_linear :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (opWorkBound n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (44 * (ruleWorkConst : ℝ)) ?_
  rw [eventually_atTop]
  refine ⟨1, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : opWorkBound n ≤ 44 * ruleWorkConst * n := by
    dsimp only [opWorkBound]
    nlinarith
  exact_mod_cast h1

/-- Constant per-rule total-degree matching work bound when every vertex has at most `D` incident
dashed search edges. -/
@[expose] public def totalDegWorkConst (D : ℕ) : ℕ :=
  (4 + 1) ^ 2 * (4 + D + 1) ^ 8 + 13 + 1

/-- Under bounded per-vertex incident dashed degree `D`, every rule in `allRepairedRules` matches
and applies in constant `totalDegMatchWork ≤ totalDegWorkConst D` on any `GraphState`. -/
public theorem claim1_totalDeg_per_rule_bound {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {nt : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase) (D : ℕ)
    (hD : ∀ v ∈ G.nodes,
      (G.edges.filter (fun e ↦ (G.src e = v ∨ G.tgt e = v) ∧ G.edgeMark e = .dashed)).card ≤ D)
    {r : Rule} (hr : r ∈ allRepairedRules) :
    totalDegMatchWork G r ≤ totalDegWorkConst D := by
  obtain ⟨hK, hN, hM⟩ := sizeBounds_repairedRules r hr
  exact totalDegMatchWork_le hs.roots_card_le_four (hs.maxTotalDeg_le_of_dashed_bound D hD)
    hK hN hM

/-- Direct proof of the paper's `main.tex:352` loop-termination statement on the literal Figure 2
search loop `{go_right1, go_left1}!`: every execution on an `n`-node ordered BST terminates in at
most `n` iterations (`steps ≤ n`) and at most `n * (2 * ruleWorkConst)` rooted-matching work. -/
public theorem literal_searchLoop_terminates_le_numNodes {G : HostGraph} {instIds : List ℕ}
    {ops : List Op} {idx g u : ℕ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.cursor u))
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hpath : NodeTree.OnSearchPath (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key u nt) :
    let n := (NodeTree.keys nt).numNodes
    (∃ H steps work,
      Eval rootedMatchWork (.loop (.ruleSet [ruleGoRight1, ruleGoLeft1])) G (.ok H) steps work) ∧
    (∀ res steps work,
      Eval rootedMatchWork (.loop (.ruleSet [ruleGoRight1, ruleGoLeft1])) G res steps work →
      ∃ H v, res = .ok H ∧
        GraphState H instIds ops idx g nt (.cursor v) ∧
        SearchStop (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key v nt ∧
        steps ≤ n ∧ work ≤ n * (2 * ruleWorkConst)) := by
  have h := eval_searchLoop hs ho hpath
  have hle : NodeTree.subHeight u nt ≤ (NodeTree.keys nt).numNodes := by
    calc NodeTree.subHeight u nt ≤ nt.height := NodeTree.subHeight_le_height u nt
      _ ≤ nt.numNodes := binaryTree_height_le_numNodes nt
      _ = (NodeTree.keys nt).numNodes := (NodeTree.keys_numNodes nt).symm
  refine ⟨h.1, fun res steps work hev ↦ ?_⟩
  obtain ⟨H, v, rfl, hs', hstop, hsteps, hwork, _⟩ := h.2 res steps work hev
  have hpos := NodeTree.subHeight_pos_of_mem (NodeTree.mem_ids_of_onSearchPath hstop.1)
  refine ⟨H, v, rfl, hs', hstop, by omega, ?_⟩
  nlinarith

/-! ### Section 2 & 4 Balanced and Perfect BST Logarithmic Bounds (`main.tex:87, 609`) -/

/-- Uniform worst-case rooted-matching work bound across `Insert`, `Search`, and `Delete` on a
balanced `n`-node BST (`IsBalanced`), proved via `Cslib.DataStructure.AVLTree`. -/
@[expose] public def balancedOpWorkBound (n : ℕ) : ℕ :=
  (2 * Nat.log 2 (n + 1) + 10) * (4 * ruleWorkConst)

/-- On any balanced `n`-node BST (`IsBalanced`), `repairedInsertProg` runs in at most
`2 * Nat.log 2 (n + 1) + 3` rule attempts and `balancedOpWorkBound n` work. -/
public theorem balanced_insert_log_bound {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {k : ℤ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt .quiescent)
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hb : IsBalanced (NodeTree.keys nt))
    (hop : ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt) = .insert k) :
    let n := (NodeTree.keys nt).numNodes
    ∀ res steps work, Eval rootedMatchWork repairedInsertProg G res steps work →
      steps ≤ 2 * Nat.log 2 (n + 1) + 3 ∧ work ≤ balancedOpWorkBound n := by
  intro n res steps work hev
  have hlog : nt.height ≤ 2 * Nat.log 2 (n + 1) := by
    rw [← NodeTree.keys_height nt]
    exact height_le_two_mul_log_of_isBalanced ho hb
  obtain ⟨_, _, _, _, _, hsteps, hwork, _⟩ :=
    (repairedInsert_correct hs ho hop).2 res steps work hev
  refine ⟨by omega, ?_⟩
  dsimp only [balancedOpWorkBound]
  nlinarith

/-- On any balanced `n`-node BST (`IsBalanced`), `repairedSearchProg` runs in at most
`2 * Nat.log 2 (n + 1) + 3` rule attempts and `balancedOpWorkBound n` work. -/
public theorem balanced_search_log_bound {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {k : ℤ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt .quiescent)
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hb : IsBalanced (NodeTree.keys nt))
    (hop : ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt) = .search k)
    (hkeys : NodeTree.keys nt = (execOps .nil (ops.take idx)).1)
    (hsd : SearchDashedSpec G instIds ops idx hs.inst.len_eq) :
    let n := (NodeTree.keys nt).numNodes
    ∀ res steps work, Eval rootedMatchWork repairedSearchProg G res steps work →
      steps ≤ 2 * Nat.log 2 (n + 1) + 3 ∧ work ≤ balancedOpWorkBound n := by
  intro n res steps work hev
  have hlog : nt.height ≤ 2 * Nat.log 2 (n + 1) := by
    rw [← NodeTree.keys_height nt]
    exact height_le_two_mul_log_of_isBalanced ho hb
  obtain ⟨_, _, _, _, hsteps, hwork⟩ :=
    (repairedSearch_correct hs ho hop hkeys hsd).2 res steps work hev
  refine ⟨by omega, ?_⟩
  dsimp only [balancedOpWorkBound]
  nlinarith

/-- On any balanced `n`-node BST (`IsBalanced`), `repairedDeleteProg` runs in at most
`2 * Nat.log 2 (n + 1) + 10` rule attempts and `balancedOpWorkBound n` work. -/
public theorem balanced_delete_log_bound {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {k : ℤ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt .quiescent)
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hb : IsBalanced (NodeTree.keys nt))
    (hop : ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt) = .delete k) :
    let n := (NodeTree.keys nt).numNodes
    ∀ res steps work, Eval rootedMatchWork repairedDeleteProg G res steps work →
      steps ≤ 2 * Nat.log 2 (n + 1) + 10 ∧ work ≤ balancedOpWorkBound n := by
  intro n res steps work hev
  have hlog : nt.height ≤ 2 * Nat.log 2 (n + 1) := by
    rw [← NodeTree.keys_height nt]
    exact height_le_two_mul_log_of_isBalanced ho hb
  obtain ⟨_, _, _, _, _, hsteps, hwork, _⟩ :=
    (repairedDelete_correct hs ho hop).2 res steps work hev
  refine ⟨by omega, ?_⟩
  dsimp only [balancedOpWorkBound]
  nlinarith

/-- Asymptotic Big-O form for balanced BSTs (Section 2, `main.tex:87`): `balancedOpWorkBound n` is
`O(log (n + 2))` as `n → ∞`. -/
public theorem balanced_isBigO_log :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (balancedOpWorkBound n : ℝ))
      (fun n : ℕ ↦ Real.log ((n : ℝ) + 2)) := by
  have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Asymptotics.IsBigO.of_bound (48 * (ruleWorkConst : ℝ) / Real.log 2) ?_
  filter_upwards with n
  have h2le : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog2Le : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by norm_num) h2le
  have hlogNonneg : 0 ≤ Real.log ((n : ℝ) + 2) := le_trans (le_of_lt hlog2Pos) hlog2Le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogNonneg]
  have hpow : (2 : ℕ) ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 (n + 1) ≤ (n : ℝ) + 2 := by
    have : ((2 ^ Nat.log 2 (n + 1) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hpow
    push_cast at this
    linarith
  have hnatLog : (Nat.log 2 (n + 1) : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 2) := by
    calc (Nat.log 2 (n + 1) : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ Nat.log 2 (n + 1)) := (Real.log_pow 2 _).symm
      _ ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (by positivity) hpowR
  have hstep : (2 * (Nat.log 2 (n + 1) : ℝ) + 10) * Real.log 2 ≤ 12 * Real.log ((n : ℝ) + 2) := by
    nlinarith
  have hdiv : 2 * (Nat.log 2 (n + 1) : ℝ) + 10 ≤ 12 * Real.log ((n : ℝ) + 2) / Real.log 2 :=
    (le_div_iff₀ hlog2Pos).mpr hstep
  have hbound : (balancedOpWorkBound n : ℝ) =
      (2 * (Nat.log 2 (n + 1) : ℝ) + 10) * (4 * (ruleWorkConst : ℝ)) := by
    simp only [balancedOpWorkBound]
    push_cast
    ring
  rw [hbound]
  have hC : (0 : ℝ) ≤ 4 * (ruleWorkConst : ℝ) := by positivity
  calc (2 * (Nat.log 2 (n + 1) : ℝ) + 10) * (4 * (ruleWorkConst : ℝ))
      ≤ (12 * Real.log ((n : ℝ) + 2) / Real.log 2) * (4 * (ruleWorkConst : ℝ)) :=
        mul_le_mul_of_nonneg_right hdiv hC
    _ = 48 * (ruleWorkConst : ℝ) / Real.log 2 * Real.log ((n : ℝ) + 2) := by ring

/-- Section 4 fully balanced (perfect) BST bound (`main.tex:609`): on a perfect BST of height `h`
(`n = 2^h - 1` nodes), `{go_right1, go_left1}!` takes at most `Nat.log 2 (n + 1) = h` iterations,
and `Delete` takes at most `Nat.log 2 (n + 1) + 10` rule attempts. -/
public theorem perfect_searchLoop_le_log {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g u h : ℕ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.cursor u))
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hp : IsPerfect h (NodeTree.keys nt))
    (hpath : NodeTree.OnSearchPath (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key u nt) :
    let n := (NodeTree.keys nt).numNodes
    ∀ res steps work,
      Eval rootedMatchWork (.loop (.ruleSet [ruleGoRight1, ruleGoLeft1])) G res steps work →
      steps ≤ Nat.log 2 (n + 1) ∧ work ≤ Nat.log 2 (n + 1) * (2 * ruleWorkConst) := by
  intro n res steps work hev
  have hh : nt.height = Nat.log 2 (n + 1) := by
    rw [← NodeTree.keys_height nt]
    exact height_eq_log_of_isPerfect hp
  obtain ⟨_, v, _, _, hstop, hsteps, hwork, _⟩ :=
    (eval_searchLoop hs ho hpath).2 res steps work hev
  have hpos := NodeTree.subHeight_pos_of_mem (NodeTree.mem_ids_of_onSearchPath hstop.1)
  have hle := NodeTree.subHeight_le_height u nt
  refine ⟨by omega, ?_⟩
  nlinarith

/-- On a fully balanced (perfect) BST of height `h` (`n = 2^h - 1` nodes), `repairedDeleteProg`
runs in at most `Nat.log 2 (n + 1) + 10` rule attempts and
`(Nat.log 2 (n + 1) + 10) * (4 * ruleWorkConst)` rooted-matching work. -/
public theorem perfect_delete_log_bound {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g h : ℕ} {k : ℤ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt .quiescent)
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hp : IsPerfect h (NodeTree.keys nt))
    (hop : ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt) = .delete k) :
    let n := (NodeTree.keys nt).numNodes
    ∀ res steps work, Eval rootedMatchWork repairedDeleteProg G res steps work →
      steps ≤ Nat.log 2 (n + 1) + 10 ∧ work ≤ (Nat.log 2 (n + 1) + 10) * (4 * ruleWorkConst) := by
  intro n res steps work hev
  have hh : nt.height = Nat.log 2 (n + 1) := by
    rw [← NodeTree.keys_height nt]
    exact height_eq_log_of_isPerfect hp
  obtain ⟨_, _, _, _, _, hsteps, hwork, _⟩ :=
    (repairedDelete_correct hs ho hop).2 res steps work hev
  refine ⟨by omega, ?_⟩
  nlinarith

/-! ### Constructive Input Graph Builder and Unconditional Non-Vacuity Witnesses -/

/-- Constructive Section 3 linked-list input host graph for any instruction sequence `ops`. -/
@[expose] public def mkValidInputGraph (ops : List Op) : HostGraph where
  nodes := Finset.range ops.length
  edges := Finset.range (ops.length - 1)
  src := fun e ↦ e
  tgt := fun e ↦ e + 1
  nodeLabel := fun v ↦ if h : v < ops.length then (ops[v]'h).toLabel else []
  nodeMark := fun _ ↦ .none
  edgeLabel := fun _ ↦ []
  edgeMark := fun _ ↦ .none
  roots := if ops.length = 0 then ∅ else {0}
  src_mem := fun e he ↦ by simp only [Finset.mem_range] at he ⊢; omega
  tgt_mem := fun e he ↦ by simp only [Finset.mem_range] at he ⊢; omega
  roots_sub := fun v hv ↦ by
    by_cases h0 : ops.length = 0
    · simp [h0] at hv
    · simp only [h0, ↓reduceIte, Finset.mem_singleton] at hv
      subst hv; simp only [Finset.mem_range]; omega

/-- For every nonempty instruction list `ops`, `mkValidInputGraph ops` satisfies `IsValidInput`. -/
public theorem isValidInput_mkValidInputGraph (ops : List Op) (hne : ops ≠ []) :
    IsValidInput (mkValidInputGraph ops) (List.range ops.length) ops := by
  have hpos : 0 < ops.length := List.length_pos_of_ne_nil hne
  have hne0 : ops.length ≠ 0 := Nat.ne_of_gt hpos
  have hInst : InstListSpec (mkValidInputGraph ops) (List.range ops.length) ops := by
    refine ⟨List.nodup_range, List.length_range, ?_, ?_, ?_, ?_⟩
    · intro hnil
      have := congrArg List.length hnil
      simp only [List.length_range, List.length_nil] at this
      exact hne0 this
    · intro v hv
      simp only [List.mem_range] at hv
      exact ⟨Finset.mem_range.mpr hv, rfl⟩
    · intro v hv _
      exact List.mem_range.mpr (Finset.mem_range.mp hv)
    · intro i hi
      simp [mkValidInputGraph, hi]
  refine ⟨hInst, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · simp [mkValidInputGraph, hne0]
  · intro e he
    simp only [mkValidInputGraph, Finset.mem_range] at he
    refine ⟨rfl, rfl, mem_listEdgePairs_iff.mpr ⟨e, by simp; omega, ?_, ?_⟩⟩
    · simp [mkValidInputGraph]
    · simp [mkValidInputGraph]
  · intro e₁ _ e₂ _ hs _
    exact hs
  · intro p hp
    obtain ⟨i, hi, h1, h2⟩ := mem_listEdgePairs_iff.mp hp
    simp only [List.length_range] at hi
    simp only [List.getElem_range] at h1 h2
    exact ⟨i, Finset.mem_range.mpr (by omega), h1, h2⟩

/-- Concrete instruction list exercising Figure 1's 6-node BST (`main.tex:58-75`), found and
unfound searches (`4` and `6`), leaf deletion (`1`), one-child deletion (`7`), and two-child
root deletion (`5`). -/
@[expose] public def fig1Workload : List Op :=
  [ .insert 5, .insert 2, .insert 7, .insert 1, .insert 4, .insert 8
  , .search 4, .search 6, .delete 1, .delete 7, .delete 5 ]

/-- Unconditional non-vacuity witness on Figure 1's BST and all three operation families:
`repairedMainProg` terminates on `mkValidInputGraph fig1Workload` with exact final BST
`.node 4 (.node 2 .nil .nil) (.node 8 .nil .nil)` and exact dashed-edge search witnesses. -/
public theorem fig1_validInput_and_main_witness :
    ∃ H g nt steps work,
      Eval rootedMatchWork repairedMainProg (mkValidInputGraph fig1Workload) (.ok H) steps work ∧
      GraphState H (List.range fig1Workload.length) fig1Workload
        (fig1Workload.length - 1) g nt .quiescent ∧
      NodeTree.keys nt = .node 4 (.node 2 .nil .nil) (.node 8 .nil .nil) ∧
      SearchDashedSpec H (List.range fig1Workload.length) fig1Workload fig1Workload.length
        List.length_range ∧
      work ≤ steps * (4 * ruleWorkConst) := by
  have hin := isValidInput_mkValidInputGraph fig1Workload (by decide)
  obtain ⟨⟨H, steps, work, hev⟩, hsound⟩ := repairedMain_correct hin
  obtain ⟨_, g, nt, hok, hsF, _, hkeysF, hsdF, _, hwF⟩ := hsound _ _ _ hev
  cases hok
  have hexec : (execOps .nil fig1Workload).1 = .node 4 (.node 2 .nil .nil) (.node 8 .nil .nil) := by
    decide
  exact ⟨H, g, nt, steps, work, hev, hsF, hkeysF.trans hexec, hsdF, hwF⟩

/-- Concrete workloads exercising Case 3 LKCLS deletion at depth 1 (`swap5`/`swap6`), depth 2
(`swap3`/`swap4`), and depth 3 (`swap1`/`swap2`). -/
@[expose] public def case3Depth1Ops : List Op :=
  [.insert 5, .insert 2, .insert 8, .insert 1, .delete 5]

/-- Depth-2 Case 3 deletion workload (`LKCLS` = right child of left child). -/
@[expose] public def case3Depth2Ops : List Op :=
  [.insert 10, .insert 5, .insert 15, .insert 8, .delete 10]

/-- Depth-3 Case 3 deletion workload (`LKCLS` at depth 3 with a left child, exercising `swap1`). -/
@[expose] public def case3Depth3Ops : List Op :=
  [.insert 20, .insert 5, .insert 30, .insert 10, .insert 15, .insert 12, .delete 20]

/-- Unconditional non-vacuity witness exercising all three Case 3 swap depths (`depth 1`, `depth 2`,
and `depth 3`) end-to-end through `repairedMainProg`. -/
public theorem case3_all_depths_witness :
    (∃ H g nt steps work,
      Eval rootedMatchWork repairedMainProg (mkValidInputGraph case3Depth1Ops) (.ok H) steps work ∧
      GraphState H (List.range case3Depth1Ops.length) case3Depth1Ops
        (case3Depth1Ops.length - 1) g nt .quiescent ∧
      NodeTree.keys nt = .node 2 (.node 1 .nil .nil) (.node 8 .nil .nil)) ∧
    (∃ H g nt steps work,
      Eval rootedMatchWork repairedMainProg (mkValidInputGraph case3Depth2Ops) (.ok H) steps work ∧
      GraphState H (List.range case3Depth2Ops.length) case3Depth2Ops
        (case3Depth2Ops.length - 1) g nt .quiescent ∧
      NodeTree.keys nt = .node 8 (.node 5 .nil .nil) (.node 15 .nil .nil)) ∧
    (∃ H g nt steps work,
      Eval rootedMatchWork repairedMainProg (mkValidInputGraph case3Depth3Ops) (.ok H) steps work ∧
      GraphState H (List.range case3Depth3Ops.length) case3Depth3Ops
        (case3Depth3Ops.length - 1) g nt .quiescent ∧
      NodeTree.keys nt =
        .node 15 (.node 5 .nil (.node 10 .nil (.node 12 .nil .nil))) (.node 30 .nil .nil)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hin := isValidInput_mkValidInputGraph case3Depth1Ops (by decide)
    obtain ⟨⟨H, steps, work, hev⟩, hsound⟩ := repairedMain_correct hin
    obtain ⟨_, g, nt, hok, hsF, _, hkeys, _, _, _⟩ := hsound _ _ _ hev
    cases hok
    exact ⟨H, g, nt, steps, work, hev, hsF, hkeys.trans (by decide)⟩
  · have hin := isValidInput_mkValidInputGraph case3Depth2Ops (by decide)
    obtain ⟨⟨H, steps, work, hev⟩, hsound⟩ := repairedMain_correct hin
    obtain ⟨_, g, nt, hok, hsF, _, hkeys, _, _, _⟩ := hsound _ _ _ hev
    cases hok
    exact ⟨H, g, nt, steps, work, hev, hsF, hkeys.trans (by decide)⟩
  · have hin := isValidInput_mkValidInputGraph case3Depth3Ops (by decide)
    obtain ⟨⟨H, steps, work, hev⟩, hsound⟩ := repairedMain_correct hin
    obtain ⟨_, g, nt, hok, hsF, _, hkeys, _, _, _⟩ := hsound _ _ _ hev
    cases hok
    exact ⟨H, g, nt, steps, work, hev, hsF, hkeys.trans (by decide)⟩

end Papers.arxiv_2601_03897

end
