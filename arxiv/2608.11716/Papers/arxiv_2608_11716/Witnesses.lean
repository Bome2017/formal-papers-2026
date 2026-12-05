module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjan Dutta, Anish Chakrabarty, Swagatam
   Das, "Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity",
   arXiv:2608.11716, https://arxiv.org/abs/2608.11716. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11716.FFNLemmas
public import Papers.arxiv_2608_11716.DfsCoT
public import Papers.arxiv_2608_11716.DijkstraCoT
public import Papers.arxiv_2608_11716.PathToTreeCoT
public import Papers.arxiv_2608_11716.TreeWidthCoT
public import Papers.arxiv_2608_11716.PathWidthCoT
public import Papers.arxiv_2608_11716.TreeStrahlerCoT
public import Papers.arxiv_2608_11716.PathStrahlerCoT

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses

This module constructs concrete, non-degenerate intended-domain graphs, trees, and Dyck paths and
instantiates every headline CoT theorem (`thm_cotdfs`, `thm_cotdijkstra`, `thm_cotpathtotree`,
`thm_cottreestrahler`, `thm_cotpathstrahler`, `thm_cotwidoftree`, `thm_cotwidofpath`) as well as
the repaired Lemma `lem:addwidplus1` (`exists_ffn_addWidPlusOne_nat`), confirming joint
satisfiability of all hypotheses on non-trivial branching instances.

## Main definitions

* `Papers.arxiv_2608_11716.sampleTreeOrd7`: 7-node complete binary ordered tree (`height = 2`,
  `width = 4`, `strahler = 2`).
* `Papers.arxiv_2608_11716.sampleDyck6`: Dyck word of semilength 6 (length 12) encoding
  `sampleTreeOrd7`.
* `Papers.arxiv_2608_11716.sampleTree7`: 7-vertex complete binary tree as a `SimpleGraph (Fin 7)`.
* `Papers.arxiv_2608_11716.sampleWeighted5`: 5-vertex directed graph with distinct non-unit
  positive real weights and `totalWeight = 17 < 20`.

## Main results

* `Papers.arxiv_2608_11716.witness_thm_cotdfs` through
  `Papers.arxiv_2608_11716.witness_lem_addwidplus1`: concrete joint-hypothesis instantiations of
  all seven main theorems and the sharp FFN repair.
-/

public section

namespace Papers.arxiv_2608_11716

/-! ### Section 1: Concrete Non-Degenerate Trees, Dyck Words, and Weighted Graphs -/

/-- 7-node complete binary ordered tree of height `2`, width `4`, and Strahler number `2`. -/
def sampleTreeOrd7 : OrderedTree :=
  .node [.node [.node [], .node []], .node [.node [], .node []]]

/-- Dyck word of semilength `6` (length `12`) corresponding to `sampleTreeOrd7`. -/
def sampleDyck6 : DyckWord := sampleTreeOrd7.toDyck

theorem sampleTreeOrd7_numNodes : sampleTreeOrd7.numNodes = 7 := by
  simp [sampleTreeOrd7, OrderedTree.numNodes_cons, OrderedTree.numNodes_nil]

theorem sampleTreeOrd7_height : sampleTreeOrd7.height = 2 := by
  simp [sampleTreeOrd7, OrderedTree.height_cons, OrderedTree.height_nil]

theorem sampleTreeOrd7_width : sampleTreeOrd7.width = 4 := by
  rw [OrderedTree.width_eq_max_pos_levels (by rw [sampleTreeOrd7_numNodes]; omega),
    sampleTreeOrd7_height]
  simp [sampleTreeOrd7, List.range_succ, OrderedTree.levelCount_cons_succ,
    OrderedTree.levelCount_zero, OrderedTree.levelCount_nil_succ]

theorem sampleTreeOrd7_strahler : sampleTreeOrd7.strahler = 2 := by
  simp [sampleTreeOrd7, OrderedTree.strahler_binary]

theorem sampleDyck6_semilength : sampleDyck6.semilength = 6 := by
  have h := semilength_toDyck sampleTreeOrd7
  rw [sampleTreeOrd7_numNodes] at h
  exact Nat.succ.inj h

theorem dyckToTree_sampleDyck6 : dyckToTree sampleDyck6 = sampleTreeOrd7 :=
  dyckToTree_toDyck sampleTreeOrd7

/-- Concrete 7-vertex complete binary tree (`0` has children `1, 2`; `1` has children `3, 4`;
`2` has children `5, 6`). -/
def sampleTree7Adj (u v : Fin 7) : Bool :=
  (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
  (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
  (u.val = 1 ∧ (v.val = 3 ∨ v.val = 4)) ∨
  (v.val = 1 ∧ (u.val = 3 ∨ u.val = 4)) ∨
  (u.val = 2 ∧ (v.val = 5 ∨ v.val = 6)) ∨
  (v.val = 2 ∧ (u.val = 5 ∨ u.val = 6))

/-- 7-vertex complete binary tree as a `SimpleGraph (Fin 7)`. -/
def sampleTree7 : SimpleGraph (Fin 7) where
  Adj u v := sampleTree7Adj u v = true
  symm := ⟨fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp_all [sampleTree7Adj]⟩
  loopless := ⟨fun u h ↦ by
    fin_cases u <;> simp [sampleTree7Adj] at h⟩

instance : DecidableRel sampleTree7.Adj := fun u v ↦
  inferInstanceAs (Decidable (sampleTree7Adj u v = true))

theorem sampleTree7_isTree : sampleTree7.IsTree := by
  refine isTree_of_unique_smaller_neighbor (by omega) sampleTree7 fun v hv ↦ ?_
  fin_cases v
  · simp at hv
  · exact ⟨0, ⟨by decide, by decide⟩, fun j hj ↦ by
      fin_cases j <;> simp_all [sampleTree7, sampleTree7Adj]⟩
  · exact ⟨0, ⟨by decide, by decide⟩, fun j hj ↦ by
      fin_cases j <;> simp_all [sampleTree7, sampleTree7Adj]⟩
  · exact ⟨1, ⟨by decide, by decide⟩, fun j hj ↦ by
      fin_cases j <;> simp_all [sampleTree7, sampleTree7Adj]⟩
  · exact ⟨1, ⟨by decide, by decide⟩, fun j hj ↦ by
      fin_cases j <;> simp_all [sampleTree7, sampleTree7Adj]⟩
  · exact ⟨2, ⟨by decide, by decide⟩, fun j hj ↦ by
      fin_cases j <;> simp_all [sampleTree7, sampleTree7Adj]⟩
  · exact ⟨2, ⟨by decide, by decide⟩, fun j hj ↦ by
      fin_cases j <;> simp_all [sampleTree7, sampleTree7Adj]⟩

/-- 5-vertex directed graph with distinct non-unit positive real edge weights:
`0→1 (2), 0→2 (5), 1→2 (1), 1→3 (4), 2→3 (2), 3→4 (3)` (so `0→1→2` has weight `3 < 5`). -/
def sampleWeighted5 : WeightedDigraph 5 where
  adj u v :=
    (u.val = 0 ∧ v.val = 1) ∨ (u.val = 0 ∧ v.val = 2) ∨
    (u.val = 1 ∧ v.val = 2) ∨ (u.val = 1 ∧ v.val = 3) ∨
    (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 4)
  loopless u := by fin_cases u <;> decide
  weight u v :=
    if u.val = 0 ∧ v.val = 1 then 2
    else if u.val = 0 ∧ v.val = 2 then 5
    else if u.val = 1 ∧ v.val = 2 then 1
    else if u.val = 1 ∧ v.val = 3 then 4
    else if u.val = 2 ∧ v.val = 3 then 2
    else if u.val = 3 ∧ v.val = 4 then 3
    else 1
  pos_weight u v h := by
    fin_cases u <;> fin_cases v <;> simp_all

theorem sampleWeighted5_reachable : ∀ v : Fin 5, sampleWeighted5.Reachable 0 v := by
  intro v
  have h01 : sampleWeighted5.adj 0 1 = true := by decide
  have h12 : sampleWeighted5.adj 1 2 = true := by decide
  have h23 : sampleWeighted5.adj 2 3 = true := by decide
  have h34 : sampleWeighted5.adj 3 4 = true := by decide
  have r0 : sampleWeighted5.Reachable 0 0 := sampleWeighted5.reachable_refl 0
  have r1 : sampleWeighted5.Reachable 0 1 := WeightedDigraph.reachable_tail r0 h01
  have r2 : sampleWeighted5.Reachable 0 2 := WeightedDigraph.reachable_tail r1 h12
  have r3 : sampleWeighted5.Reachable 0 3 := WeightedDigraph.reachable_tail r2 h23
  have r4 : sampleWeighted5.Reachable 0 4 := WeightedDigraph.reachable_tail r3 h34
  fin_cases v
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4

theorem sampleWeighted5_totalWeight : sampleWeighted5.totalWeight = 17 := by
  rw [WeightedDigraph.totalWeight_eq]
  simp only [Fin.sum_univ_five, sampleWeighted5]
  norm_num

/-! ### Section 2: Joint-Hypothesis Witness Theorems for All Seven Main Theorems -/

/-- Joint-hypothesis witness for Theorem 1 (`thm_cotdfs`) on `sampleTree7` rooted at `0`. -/
theorem witness_thm_cotdfs :
    ∃ dec : TransformerDecoder (dfsDim 7) 2 2,
      let G := SimpleDigraph.ofSimpleGraph sampleTree7
      dfsCur (dec.cotOutput (dfsPrompt G) (dfsInitToken G 0) 13) = 0 ∧
      ∀ v : Fin 7, dfsVis (dec.cotOutput (dfsPrompt G) (dfsInitToken G 0) 13) v = 1 := by
  obtain ⟨dec, _, hrun⟩ := thm_cotdfs 7
  refine ⟨dec, ?_⟩
  dsimp only
  set G := SimpleDigraph.ofSimpleGraph sampleTree7
  have hreach := SimpleDigraph.reachableFinset_ofSimpleGraph_connected
    sampleTree7 sampleTree7_isTree.1 0
  have hcard : (G.reachableFinset 0).card = 7 := by
    rw [show G.reachableFinset 0 = Finset.univ from hreach]; simp
  obtain ⟨_, hcur, hvis⟩ := hrun G 0
  have hT : 2 * (G.reachableFinset 0).card - 1 = 13 := by rw [hcard]
  rw [hT] at hcur hvis
  refine ⟨hcur, fun v ↦ ?_⟩
  rw [hvis v]
  have hmem : v ∈ G.reachableFinset 0 := by
    rw [show G.reachableFinset 0 = Finset.univ from hreach]; simp
  simp [hmem]

/-- Joint-hypothesis witness for Theorem 2 (`thm_cotdijkstra`) on `sampleWeighted5` with `λ = 20`.
-/
theorem witness_thm_cotdijkstra :
    ∃ dec : TransformerDecoder (dijDim 5) 2 1,
      ∀ v : Fin 5,
        dijVis (dec.cotOutput (dijPrompt sampleWeighted5 20) (dijInitToken 5 20 0) 4) v = 1 ∧
        dijDis (dec.cotOutput (dijPrompt sampleWeighted5 20) (dijInitToken 5 20 0) 4) v =
          shortestPathDist sampleWeighted5 0 v := by
  obtain ⟨dec, _, hrun⟩ := thm_cotdijkstra 5 (by omega) 20 (by norm_num)
  refine ⟨dec, hrun sampleWeighted5 0 sampleWeighted5_reachable ?_⟩
  rw [sampleWeighted5_totalWeight]
  norm_num

/-- Joint-hypothesis witness for Theorem 3 (`thm_cotpathtotree`) on `sampleDyck6`. -/
theorem witness_thm_cotpathtotree :
    ∃ dec : TransformerDecoder (p2tDim 7) 1 2,
      (∀ a b : Fin 7,
        p2tA (dec.cotOutput (p2tPrompt sampleDyck6 sampleDyck6_semilength) (p2tInitToken 6) 12)
          a b =
          (pathToTreeAdj sampleDyck6 ⟨a.val, by rw [sampleDyck6_semilength]; exact a.isLt⟩
            ⟨b.val, by rw [sampleDyck6_semilength]; exact b.isLt⟩ : ℝ)) ∧
      adjToOrderedTree (pathToTreeAdj sampleDyck6) 0 7 = sampleTreeOrd7 := by
  obtain ⟨dec, _, hrun⟩ := thm_cotpathtotree 6
  obtain ⟨hA, hrec⟩ := hrun sampleDyck6 sampleDyck6_semilength
  refine ⟨dec, hA, ?_⟩
  have h7 : sampleDyck6.semilength + 1 = 7 := by rw [sampleDyck6_semilength]
  exact (congrArg (adjToOrderedTree (pathToTreeAdj sampleDyck6) 0) h7.symm).trans
    (hrec.trans dyckToTree_sampleDyck6)

/-- Joint-hypothesis witness for Theorem 4 (`thm_cotwidoftree`) on `sampleTree7` rooted at `0`. -/
theorem witness_thm_cotwidoftree :
    ∃ dec : TransformerDecoder (twidDim 7) 3 1,
      twidMwd (dec.cotOutput (twidPrompt sampleTree7) (twidInitToken 7 0) 6) =
        (treeWidth sampleTree7 0 : ℝ) := by
  obtain ⟨dec, _, hrun⟩ := thm_cotwidoftree 7 (by omega)
  exact ⟨dec, hrun sampleTree7 sampleTree7_isTree 0⟩

/-- Joint-hypothesis witness for Theorem 5 (`thm_cotwidofpath`) on `sampleDyck6` (`width = 4`). -/
theorem witness_thm_cotwidofpath :
    ∃ dec : TransformerDecoder (pwidDim 6) 2 1,
      pwidWd (dec.cotOutput (pwidPrompt sampleDyck6 sampleDyck6_semilength)
        (pwidInitToken 6) 12) = 4 := by
  obtain ⟨dec, _, hrun⟩ := thm_cotwidofpath 6
  refine ⟨dec, ?_⟩
  rw [hrun sampleDyck6 sampleDyck6_semilength, dyckToTree_sampleDyck6, sampleTreeOrd7_width]
  norm_num

/-- Joint-hypothesis witness for Theorem 6 (`thm_cottreestrahler`) on `sampleTree7` rooted at `0`.
-/
theorem witness_thm_cottreestrahler :
    ∃ dec : TransformerDecoder (tstrDim 7) 4 2,
      tstrM (dec.cotOutput (tstrPrompt (SimpleDigraph.ofSimpleGraph sampleTree7))
        (tstrInitToken sampleTree7 0) 13) = (treeStrahler sampleTree7 0 : ℝ) := by
  obtain ⟨dec, _, hrun⟩ := thm_cottreestrahler 7
  exact ⟨dec, hrun sampleTree7 sampleTree7_isTree 0⟩

/-- Joint-hypothesis witness for Theorem 7 (`thm_cotpathstrahler`) on `sampleDyck6`
(`strahler = 2`). -/
theorem witness_thm_cotpathstrahler :
    ∃ dec : TransformerDecoder (pstrDim 12) 4 1,
      let y := dec.cotOutput (pstrPrompt sampleDyck6 sampleDyck6_semilength) (pstrInitToken 6) 12
      pstrM y = 2 ∧ pstrM y + (if 2 ≤ pstrC y then 1 else 0) = 2 := by
  obtain ⟨dec, _, hrun⟩ := thm_cotpathstrahler 6
  refine ⟨dec, ?_⟩
  have h := hrun sampleDyck6 sampleDyck6_semilength
  dsimp only at h ⊢
  rw [dyckToTree_sampleDyck6, sampleTreeOrd7_strahler] at h
  exact ⟨by simpa using h.1, by simpa using h.2⟩

/-- Joint-hypothesis witness for the sharp repair of Lemma `lem:addwidplus1`
(`exists_ffn_addWidPlusOne_nat`) exercising both the increment (`p = ![2, 4, 1], wd = 3 ↦ 4`)
and unchanged (`p = ![2, 3, 1], wd = 3 ↦ 3`) branches. -/
theorem witness_lem_addwidplus1 :
    ∃ net : ReLUFFN 4 7 4,
      net.eval (Fin.snoc (fun i : Fin 3 ↦ ((![2, 4, 1] : Fin 3 → ℕ) i : ℝ)) (3 : ℝ)) (Fin.last 3) =
        4 ∧
      net.eval (Fin.snoc (fun i : Fin 3 ↦ ((![2, 3, 1] : Fin 3 → ℕ) i : ℝ)) (3 : ℝ)) (Fin.last 3) =
        3 := by
  obtain ⟨net, hnet⟩ := exists_ffn_addWidPlusOne_nat 3
  refine ⟨net, ?_, ?_⟩
  · let v₁ : Fin 4 → ℝ := Fin.snoc (fun i : Fin 3 ↦ ((![2, 4, 1] : Fin 3 → ℕ) i : ℝ)) (3 : ℝ)
    have h1 := hnet ![2, 4, 1] 3
      (fun i ↦ by fin_cases i <;> decide)
      (fun i j hi hj ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    have h1' : net.eval v₁ (Fin.last 3) = addWidPlusOneTarget v₁ (Fin.last 3) := by
      simpa [v₁] using congrFun h1 (Fin.last 3)
    change net.eval v₁ (Fin.last 3) = 4
    rw [h1', addWidPlusOneTarget_last]
    have hex : ∃ i : Fin 3, v₁ i.castSucc = v₁ (Fin.last 3) + 1 := by
      refine ⟨1, ?_⟩
      dsimp only [v₁]
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      norm_num
    rw [ite_eq_left hex]
    dsimp only [v₁]; rw [Fin.snoc_last]; norm_num
  · let v₂ : Fin 4 → ℝ := Fin.snoc (fun i : Fin 3 ↦ ((![2, 3, 1] : Fin 3 → ℕ) i : ℝ)) (3 : ℝ)
    have h2 := hnet ![2, 3, 1] 3
      (fun i ↦ by fin_cases i <;> decide)
      (fun i j hi hj ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    have h2' : net.eval v₂ (Fin.last 3) = addWidPlusOneTarget v₂ (Fin.last 3) := by
      simpa [v₂] using congrFun h2 (Fin.last 3)
    change net.eval v₂ (Fin.last 3) = 3
    rw [h2', addWidPlusOneTarget_last]
    have hno : ¬ ∃ i : Fin 3, v₂ i.castSucc = v₂ (Fin.last 3) + 1 := by
      rintro ⟨i, hi⟩
      dsimp only [v₂] at hi
      rw [Fin.snoc_castSucc, Fin.snoc_last] at hi
      fin_cases i <;> norm_num at hi
    rw [ite_eq_right hno]
    dsimp only [v₂]; rw [Fin.snoc_last]

end Papers.arxiv_2608_11716
