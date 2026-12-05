module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.Sorting
public import Papers.arxiv_2608_08296.DegreeSort
public import Papers.arxiv_2608_08296.Benefit
public import Papers.arxiv_2608_08296.BitPair
public import Papers.arxiv_2608_08296.Sparsification
public import Papers.arxiv_2608_08296.AggregateSparsification
public import Papers.arxiv_2608_08296.LubyColoring
public import Papers.arxiv_2608_08296.LubyMIS
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, non-degenerate finite instances (the 5-cycle `C_5`, the non-regular
paw graph on 4 vertices, a non-monotone small-range key array, and multi-constraint XOR / bit-pair
benefit instances) and proves joint-hypothesis satisfiability witnesses for all headline theorems of
Hutton and Melrod (`arXiv:2608.08296`) under standard Lean axioms without `native_decide`.

## Main definitions

- `c5Graph`: the 5-cycle on `Fin 5` (non-bipartite, 5 vertices, 5 edges).
- `pawGraph`: the 4-vertex paw graph (triangle `0-1-2` plus pendant edge `0-3`, degrees `3,2,2,1`).
- `c5State`, `pawState`: concrete CSR PRAM input states encoding `c5Graph` and `pawGraph`.

## Main results

- `witness_small_range_sort`: non-degenerate witness for `small_range_sort`.
- `witness_degree_sort`: non-degenerate witness for `degree_sort` on `pawGraph`.
- `witness_monomial_linear`, `witness_bitPair_linear`: witnesses for `monomial_linear` and
  `bitPair_linear`.
- `witness_split_pair_balancing`, `witness_two_graph_sparsification`,
  `witness_aggregate_sparsification`: witnesses for the sparse partitioning results.
- `witness_coloring_c5`, `witness_mis_c5`: joint-hypothesis witnesses for the main coloring and
  MIS theorems (`coloring_linear`, `intro_coloring`, `mis_linear`, `intro_mis`) on `c5Graph`.
-/

namespace Papers.arxiv_2608_08296

public section

/-! ### Concrete Non-Degenerate Graphs -/

/-- The 5-cycle `C_5` on `Fin 5` (`0-1-2-3-4-0`), a non-bipartite graph with 5 vertices and 5
edges (`χ(C_5) = 3`, `α(C_5) = 2`). -/
@[expose] def c5Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.1 + 1) % 5 = v.1 ∨ (v.1 + 1) % 5 = u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by omega⟩

instance : DecidableRel c5Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 + 1) % 5 = v.1 ∨ (v.1 + 1) % 5 = u.1))

/-- The 4-vertex paw graph on `Fin 4`: triangle `{0, 1, 2}` plus pendant edge `{0, 3}`,
having non-uniform vertex degrees `3, 2, 2, 1` and 4 edges. -/
@[expose] def pawGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u.1 ≠ v.1) ∧
    ((u.1 < 3 ∧ v.1 < 3) ∨ (u.1 = 0 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,
    h.2.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)
      (fun h' ↦ h'.elim (fun ⟨a, b⟩ ↦ Or.inr (Or.inr ⟨b, a⟩))
        (fun ⟨a, b⟩ ↦ Or.inr (Or.inl ⟨b, a⟩)))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel pawGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 ≠ v.1) ∧
    ((u.1 < 3 ∧ v.1 < 3) ∨ (u.1 = 0 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 0))))

private theorem c5Graph_degree (v : Fin 5) : c5Graph.degree v = 2 := by
  fin_cases v <;> decide

private theorem c5Graph_edgeCard : c5Graph.edgeFinset.card = 5 := by
  decide

private theorem pawGraph_degree (v : Fin 4) :
    pawGraph.degree v = match v.1 with | 0 => 3 | 1 => 2 | 2 => 2 | _ => 1 := by
  fin_cases v <;> decide

private theorem pawGraph_maxDegree : pawGraph.maxDegree = 3 := by
  decide

private def c5AdjData : ℕ → ℕ
  | 0 => 1 | 1 => 4 | 2 => 0 | 3 => 2 | 4 => 1
  | 5 => 3 | 6 => 2 | 7 => 4 | 8 => 0 | 9 => 3
  | _ => 0

private def c5CSRMem : Mem := fun aid j ↦
  if aid = [0] then 2 * j
  else if aid = [1] then c5AdjData j
  else 0

/-- Concrete PRAM input state encoding the 5-cycle `c5Graph` in CSR format (`n = 5`, `m = 5`,
`env 0 = 5`, `env 1 = 2`, `arr 0 = adjOff`, `arr 1 = adjData`). -/
def c5State : PRAMState where
  mem := c5CSRMem
  env := fun r ↦ if r = 0 then 5 else if r = 1 then 2 else 0
  arrEnv := fun r ↦ [r]
  scope := []
  nextArr := 2

private theorem c5State_csr :
    CSRGraph c5Graph 120 c5State.mem (c5State.arrEnv 0) (c5State.arrEnv 1) := by
  refine ⟨by decide, fun v ↦ ?_, by norm_num [c5State, c5CSRMem], by norm_num,
    fun v j hj1 hj2 ↦ ?_, fun v j₁ j₂ h1 h2 h3 h4 hEq ↦ ?_⟩
  · fin_cases v <;> simp [c5State, c5CSRMem, c5Graph_degree]
  · fin_cases v <;> (
      simp only [c5State, c5CSRMem, ↓reduceIte, show ([1] : ArrId) ≠ [0] by decide] at hj1 hj2 ⊢
      interval_cases j <;> decide)
  · fin_cases v <;> (
      simp only [c5State, c5CSRMem, ↓reduceIte, show ([1] : ArrId) ≠ [0] by decide]
        at h1 h2 h3 h4 hEq
      interval_cases j₁ <;> interval_cases j₂ <;> simp_all [c5AdjData])

private theorem c5State_fresh0 : ¬ AllocUnder c5State.scope c5State.nextArr (c5State.arrEnv 0) :=
  not_allocUnder_cons_of_lt (by decide)

private theorem c5State_fresh1 : ¬ AllocUnder c5State.scope c5State.nextArr (c5State.arrEnv 1) :=
  not_allocUnder_cons_of_lt (by decide)

private def pawAdjOff : ℕ → ℕ
  | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 7 | 4 => 8 | _ => 0

private def pawAdjData : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 2 | 5 => 0 | 6 => 1 | 7 => 0 | _ => 0

private def pawCSRMem : Mem := fun aid j ↦
  if aid = [0] then pawAdjOff j
  else if aid = [1] then pawAdjData j
  else 0

/-- Concrete PRAM input state encoding the 4-vertex `pawGraph` in CSR format (`n = 4`, `m = 4`,
`env 0 = 4`, `arr 0 = adjOff`, `arr 1 = adjData`). -/
def pawState : PRAMState where
  mem := pawCSRMem
  env := fun r ↦ if r = 0 then 4 else 0
  arrEnv := fun r ↦ [r]
  scope := []
  nextArr := 2

private theorem pawState_csr :
    CSRGraph pawGraph 16 pawState.mem (pawState.arrEnv 0) (pawState.arrEnv 1) := by
  refine ⟨by decide, fun v ↦ ?_, by decide, by decide,
    fun v j hj1 hj2 ↦ ?_, fun v j₁ j₂ h1 h2 h3 h4 hEq ↦ ?_⟩
  · fin_cases v <;> simp [pawState, pawCSRMem, pawAdjOff, pawGraph_degree]
  · fin_cases v <;> (
      simp only [pawState, pawCSRMem, pawAdjOff, ↓reduceIte,
        show ([1] : ArrId) ≠ [0] by decide] at hj1 hj2 ⊢
      interval_cases j <;> decide)
  · fin_cases v <;> (
      simp only [pawState, pawCSRMem, pawAdjOff, ↓reduceIte,
        show ([1] : ArrId) ≠ [0] by decide] at h1 h2 h3 h4 hEq
      interval_cases j₁ <;> interval_cases j₂ <;> simp_all [pawAdjData])

private theorem clog2_7 : Nat.clog 2 7 = 3 := by
  refine le_antisymm ?_ ?_
  · exact (Nat.clog_le_iff_le_pow (by omega)).mpr (by norm_num)
  · exact (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by norm_num)

/-! ### Witnesses for Sorting, Benefit, and Sparsification Theorems -/

/-- Non-degenerate joint-hypothesis witness for `small_range_sort` on 5 items with non-monotone
keys `[3, 1, 2, 1, 3]` in `[1, 3]`. -/
theorem witness_small_range_sort :
    ∃ s' W D R_set T_set,
      let s : PRAMState :=
        { mem := fun aid j ↦
            if aid = [0] then 10 * (j + 1)
            else if aid = [1] then
              match j with | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 1 | _ => 3
            else 0
          env := fun r ↦ if r = 0 then 5 else if r = 1 then 3 else 0
          arrEnv := fun r ↦ [r]
          scope := []
          nextArr := 2 }
      Eval .crew 10 smallRangeSortProg s s' W D R_set T_set ∧
      IsStableSortPerm 5 (fun i ↦ s.mem (s.arrEnv 1) i) (fun p ↦ s'.mem (s'.arrEnv 2) p) := by
  let s : PRAMState :=
    { mem := fun aid j ↦
        if aid = [0] then 10 * (j + 1)
        else if aid = [1] then
          match j with | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 1 | _ => 3
        else 0
      env := fun r ↦ if r = 0 then 5 else if r = 1 then 3 else 0
      arrEnv := fun r ↦ [r]
      scope := []
      nextArr := 2 }
  have hF0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0) :=
    not_allocUnder_cons_of_lt (by dsimp [s]; omega)
  have hF1 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1) :=
    not_allocUnder_cons_of_lt (by dsimp [s]; omega)
  rcases small_range_sort (w := 10) (s := s) (by omega) (by decide) (by decide) hF0 hF1
      (fun i hi ↦ by dsimp [s] at hi ⊢; interval_cases i <;> decide)
      (fun i hi ↦ by dsimp [s] at hi ⊢; interval_cases i <;> decide) with
    ⟨s', W, D, R, T, hE, _, _, _, _, _, _, _, hStab, _, _, _, _⟩
  exact ⟨s', W, D, R, T, hE, hStab⟩

/-- Non-degenerate joint-hypothesis witness for `degree_sort` on the non-regular 4-vertex
`pawGraph` (degrees `3, 2, 2, 1`). -/
theorem witness_degree_sort :
    ∃ s' W D R T,
      Eval .crew 16 degreeSortProg pawState s' W D R T ∧
      IsStableSortPerm 4 (fun i ↦ if hi : i < 4 then pawGraph.degree ⟨i, hi⟩ else 0)
        (fun p ↦ s'.mem (s'.arrEnv 0) p) := by
  rcases degree_sort (G := pawGraph) (s := pawState) (adjData := pawState.arrEnv 1)
      (by omega) (by decide) rfl pawState_csr with
    ⟨s', W, D, R, T, hE, _, _, _, _, _, _, hStab, _, _, _⟩
  exact ⟨s', W, D, R, T, hE, hStab⟩

/-- Non-degenerate joint-hypothesis witness for `monomial_linear` on 4 variables and 3 XOR
constraints. -/
theorem witness_monomial_linear :
    let cs : List (XorConstraint 4) :=
      [⟨0, 1, 2, 5⟩, ⟨1, 2, 4, 1⟩, ⟨0, 3, 1, 3⟩]
    ∃ s s' W D R T,
      Eval .crew 12 monomialLinearProg s s' W D R T ∧
      IsGoodPoint (fun y ↦ (xorEval cs y : ℝ))
        (fun i ↦ decide (s'.mem (s'.arrEnv 0) i.1 = 1)) := by
  let cs : List (XorConstraint 4) := [⟨0, 1, 2, 5⟩, ⟨1, 2, 4, 1⟩, ⟨0, 3, 1, 3⟩]
  let s : PRAMState :=
    { mem := fun aid j ↦
        if aid = [0] then match j with | 0 => 0 | 1 => 1 | _ => 0
        else if aid = [1] then match j with | 0 => 1 | 1 => 2 | _ => 3
        else if aid = [2] then match j with | 0 => 2 | 1 => 4 | _ => 1
        else if aid = [3] then match j with | 0 => 5 | 1 => 1 | _ => 3
        else 0
      env := fun r ↦ if r = 0 then 4 else if r = 1 then 3 else 0
      arrEnv := fun r ↦ [r]
      scope := []
      nextArr := 4 }
  have hFresh : ∀ reg ≤ 3, ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg) := fun reg hr ↦
    not_allocUnder_cons_of_lt (by dsimp [s]; omega)
  rcases monomial_linear (w := 12) (n := 4) (m := 3) (cs := cs) (s := s) (by omega) (by decide)
      rfl (by decide) rfl rfl hFresh
      (fun e he ↦ by interval_cases e <;> simp [s, cs]) with
    ⟨s', W, D, R, T, hE, _, hGood, _, _⟩
  exact ⟨s, s', W, D, R, T, hE, hGood⟩

/-- Non-degenerate joint-hypothesis witness for `bitPair_linear` on 4 variables and 2 general
bit-pair constraints. -/
theorem witness_bitPair_linear :
    let cs : List (BitPairConstraint 4) :=
      [⟨0, 1, 1, 3, 2, 4⟩, ⟨2, 3, 5, 1, 2, 0⟩]
    ∃ s s' W D R T,
      Eval .crew 12 bitPairLinearProg s s' W D R T ∧
      IsGoodPoint (fun y ↦ (bitPairEval cs y : ℝ))
        (fun i ↦ decide (s'.mem (s'.arrEnv 0) i.1 = 1)) := by
  let cs : List (BitPairConstraint 4) := [⟨0, 1, 1, 3, 2, 4⟩, ⟨2, 3, 5, 1, 2, 0⟩]
  let s : PRAMState :=
    { mem := fun aid j ↦
        if aid = [0] then match j with | 0 => 0 | _ => 2
        else if aid = [1] then match j with | 0 => 1 | _ => 3
        else if aid = [2] then match j with | 0 => 1 | _ => 5
        else if aid = [3] then match j with | 0 => 3 | _ => 1
        else if aid = [4] then match j with | 0 => 2 | _ => 2
        else if aid = [5] then match j with | 0 => 4 | _ => 0
        else 0
      env := fun r ↦ if r = 0 then 4 else if r = 1 then 2 else 0
      arrEnv := fun r ↦ [r]
      scope := []
      nextArr := 6 }
  have hFresh : ∀ reg ≤ 5, ¬ AllocUnder s.scope s.nextArr (s.arrEnv reg) := fun reg hr ↦
    not_allocUnder_cons_of_lt (by dsimp [s]; omega)
  rcases bitPair_linear (w := 12) (n := 4) (m := 2) (cs := cs) (s := s) (by omega) (by decide)
      rfl (by decide) rfl rfl hFresh
      (fun e he ↦ by interval_cases e <;> simp [s, cs]) with
    ⟨s', W, D, R, T, hE, _, hGood, _, _⟩
  exact ⟨s, s', W, D, R, T, hE, hGood⟩

/-- Non-degenerate joint-hypothesis witness for `split_pair_balancing` on `pawGraph` with
degree-paired involution `(0 1)(2 3)`. -/
theorem witness_split_pair_balancing :
    |(inducedEdgeCount pawGraph ({0, 2} : Finset (Fin 4)) : ℝ) -
      (inducedEdgeCount pawGraph ({1, 3} : Finset (Fin 4)) : ℝ)| ≤
      (pawGraph.maxDegree : ℝ) / 2 := by
  let σ : Fin 4 ≃ Fin 4 :=
    { toFun := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
      invFun := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine split_pair_balancing pawGraph σ (fun u ↦ by fin_cases u <;> rfl) ?_
    ({0, 2} : Finset (Fin 4)) ({1, 3} : Finset (Fin 4)) (by decide) (by decide) (by decide)
  rw [pawGraph_maxDegree, Fin.sum_univ_four]
  simp only [σ, Equiv.coe_fn_mk, pawGraph_degree]
  norm_num

/-- Non-degenerate joint-hypothesis witness for `two_graph_sparsification` on `c5Graph`. -/
theorem witness_two_graph_sparsification :
    ∃ s' W D R T, ∃ side : Fin 5 → Bool,
      Eval .crew 120 twoGraphSparsificationProg c5State s' W D R T ∧
      12 * inducedEdgeCount c5Graph (Finset.univ.filter (fun v ↦ side v = false)) ≤
        5 * c5Graph.edgeFinset.card ∧
      12 * inducedEdgeCount c5Graph (Finset.univ.filter (fun v ↦ side v = true)) ≤
        5 * c5Graph.edgeFinset.card := by
  rcases two_graph_sparsification (G := c5Graph) (s := c5State) (by omega)
      (by rw [c5Graph_edgeCard]; norm_num) rfl c5State_fresh0 c5State_fresh1 c5State_csr with
    ⟨s', W, D, R, T, side, hE, _, _, h1, h2, _, _⟩
  exact ⟨s', W, D, R, T, side, hE, h1, h2⟩

/-- Non-degenerate joint-hypothesis witness for `aggregate_sparsification` on `c5Graph` with
`k = 2`. -/
theorem witness_aggregate_sparsification :
    ∃ s' W D R T,
      Eval .crew 120 aggregateSparsificationProg c5State s' W D R T ∧
      Nonempty (OrderedSparsePartition c5Graph 120 s'.mem (s'.arrEnv 10) (s'.arrEnv 1)
        (s'.arrEnv 2) (s'.arrEnv 3) (s'.arrEnv 7) (s'.arrEnv 0) (s'.arrEnv 15) (s'.arrEnv 16)
        (2 ^ (4 * Nat.clog 2 2)) 2) := by
  rcases aggregate_sparsification (G := c5Graph) (k := 2) (s := c5State) (by omega) (by omega)
      (by rw [c5Graph_edgeCard]; norm_num) rfl rfl c5State_fresh0 c5State_csr with
    ⟨s', W, D, R, T, hE, _, _, _, _, _, _, _, hOSP, _, _⟩
  exact ⟨s', W, D, R, T, hE, hOSP⟩

/-! ### Witnesses for Main Coloring and MIS Theorems -/

/-- Non-degenerate joint-hypothesis witness for `coloring_linear` and `intro_coloring` on `C_5`. -/
theorem witness_coloring_c5 :
    ∃ (s' : PRAMState) (W D : ℕ) (R T : ArrId × ℕ → Prop)
      (col : c5Graph.Coloring (Fin (c5Graph.maxDegree + 1))),
      Eval .commonCRCW 120 coloringLinearProg c5State s' W D R T ∧
      (∀ v : Fin 5, (col v).1 = s'.mem (s'.arrEnv 0) v.1) ∧
      (∀ v : Fin 5, (col v).1 < c5Graph.degree v + 1) ∧
      W ≤ coloringWorkConst * (5 + c5Graph.edgeFinset.card + 1) ∧
      D ≤ coloringDepthConst * (Nat.clog 2 7) ^ 20 := by
  have hBnd : 16000000 *
      ((5 + 2) ^ 14 + 2 * c5Graph.edgeFinset.card + 80 * (Nat.clog 2 (5 + 2)) ^ 15 + 2) <
      2 ^ 120 := by
    rw [c5Graph_edgeCard, show 5 + 2 = 7 from rfl, clog2_7]; norm_num
  rcases coloring_linear (G := c5Graph) (s := c5State) (by omega) hBnd rfl c5State_fresh0
      c5State_csr with
    ⟨s', W, D, R, T, hE, _, _, _, _, hDeg, hAdj, hMax, hW, hD⟩
  let col : c5Graph.Coloring (Fin (c5Graph.maxDegree + 1)) :=
    SimpleGraph.Coloring.mk (fun v ↦ ⟨s'.mem (s'.arrEnv 0) v.1, hMax v⟩)
      (fun hadj hEq ↦ hAdj _ _ hadj (congrArg Fin.val hEq))
  exact ⟨s', W, D, R, T, col, hE, fun _ ↦ rfl, hDeg, hW, hD⟩

/-- Non-degenerate joint-hypothesis witness for `mis_linear` and `intro_mis` on `C_5`. -/
theorem witness_mis_c5 :
    ∃ (s' : PRAMState) (W D : ℕ) (R T : ArrId × ℕ → Prop) (I : Set (Fin 5)),
      Eval .crew 120 misLinearProg c5State s' W D R T ∧
      (∀ v : Fin 5, v ∈ I ↔ s'.mem (s'.arrEnv 0) v.1 = 1) ∧
      Maximal c5Graph.IsIndepSet I ∧
      W ≤ misWorkConst * (5 + c5Graph.edgeFinset.card + 1) ∧
      D ≤ misDepthConst * (Nat.clog 2 7) ^ 29 := by
  have hBnd : 16000000 *
      ((5 + 2) ^ 14 + 2 * c5Graph.edgeFinset.card + 80 * (Nat.clog 2 (5 + 2)) ^ 25 + 2) <
      2 ^ 120 := by
    rw [c5Graph_edgeCard, show 5 + 2 = 7 from rfl, clog2_7]; norm_num
  rcases mis_linear (G := c5Graph) (s := c5State) (by omega) hBnd rfl c5State_fresh0
      c5State_csr with
    ⟨s', W, D, R, T, hE, _, _, _, _, h01, hInd, hDom, hW, hD⟩
  let I : Set (Fin 5) := {v | s'.mem (s'.arrEnv 0) v.1 = 1}
  have hIsInd : c5Graph.IsIndepSet I := fun u hu v hv _ hadj ↦ by
    have := hInd u v hadj hu
    have hv1 : s'.mem (s'.arrEnv 0) v.1 = 1 := hv
    omega
  have hMax : Maximal c5Graph.IsIndepSet I := by
    refine ⟨hIsInd, fun J hJ hIJ v hvJ ↦ ?_⟩
    by_contra hvNot
    have hv0 : s'.mem (s'.arrEnv 0) v.1 = 0 := by
      have h1 := h01 v; have hne : s'.mem (s'.arrEnv 0) v.1 ≠ 1 := hvNot; omega
    rcases hDom v hv0 with ⟨u, hadj, hu1⟩
    exact hJ hvJ (hIJ hu1) (c5Graph.ne_of_adj hadj) hadj
  exact ⟨s', W, D, R, T, I, hE, fun _ ↦ Iff.rfl, hMax, hW, hD⟩

end

end Papers.arxiv_2608_08296
