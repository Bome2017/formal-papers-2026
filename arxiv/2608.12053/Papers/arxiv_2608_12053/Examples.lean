module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heitor Melo de Lucas Brandão, Hebert Coelho
   da Silva, Julliano Rosa Nascimento, "Greedy approaches for Gold Grabbing on subclasses of
   split graphs", arXiv:2608.12053, https://arxiv.org/abs/2608.12053. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12053.Defs
public import Papers.arxiv_2608_12053.CompleteAndStar
public import Papers.arxiv_2608_12053.CompleteSplitTwo

import Mathlib.Tactic.Linarith

/-!
# Counterexample for General Split Graphs and Running Paper Examples

This module formalizes Section 3.1 (Counterexample for General Split Graphs, Figure
`fig:contra_split`) together with the paper's concrete running examples from Figures
`fig:exemplo-valG-P4`, `fig:cs23_exemplo`, and `fig:val_cs23`, and an even-order witness for the
Corollary in Brandão, Coelho da Silva, and Nascimento,
*Greedy approaches for Gold Grabbing on subclasses of split graphs* (`arXiv:2608.12053`).

## Main definitions

- `splitCounterexample`, `splitCounterexampleWeight`: the 4-vertex connected non-complete split
  graph (paw graph) of Figure `fig:contra_split` with strictly positive weights
  `w(a) = 50, w(b) = 51, w(c) = 100, w(d) = 2`.
- `pathFour`, `pathFourWeight`: the 4-vertex path `P_4` of Figure `fig:exemplo-valG-P4` with
  weights `5, 4, 1, 3`.
- `cs23ExampleWeight`: the `CS_{(2,3)}` weights `w(a) = 10, w(b) = 6, w(i_1) = 8, w(i_2) = 5,
  w(i_3) = 3` of Figures `fig:cs23_exemplo` and `fig:val_cs23`.

## Main results

- `splitCounterexample_connected`, `splitCounterexample_isSplit`, `splitCounterexample_ne_top`,
  `splitCounterexample_isCutVertex_c`: structural properties of the split-graph counterexample.
- `splitCounterexample_gameVal`: `val(G) = 97`, achieved by optimal play `[a, b, c, d]`.
- `splitCounterexample_forall_greedy_play`: the unique greedy play is `[b, c, a, d]` with payoff
  `-1`.
- `not_isGreedyOptimal_splitCounterexample`, `exists_connected_split_not_isGreedyOptimal`: the
  greedy strategy is not optimal on general connected split graphs (with strictly positive integer
  weights).
- `pathFour_gameVal`: `val(P_4) = 3`.
- `cs23Example_gameVal`, `cs23Example_star_b_val`, `cs23Example_greedy_and_optimal_play`: exact
  reproduction of Figures `fig:cs23_exemplo` and `fig:val_cs23` and Section 3.3.2 numerical
  examples.
-/

public section

namespace Papers.arxiv_2608_12053

open SimpleGraph SimpleGraph.CoreOps

section SplitCounterexample

/-- The 4-vertex split (non-complete) paw graph of Figure `fig:contra_split` (Section 3.1):
vertices `0 = a`, `1 = b`, `2 = c`, `3 = d`, with triangle `{a, c, d}` and pendant edge `b - c`.
-/
def splitCounterexample : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

/-- Vertex weights for Figure `fig:contra_split`: `w(a)=50, w(b)=51, w(c)=100, w(d)=2`. -/
def splitCounterexampleWeight : Fin 4 → ℤ
  | 0 => 50
  | 1 => 51
  | 2 => 100
  | 3 => 2

/-- All vertex weights of `splitCounterexampleWeight` are strictly positive. -/
theorem splitCounterexample_weight_pos (v : Fin 4) : 0 < splitCounterexampleWeight v := by
  fin_cases v <;> decide

/-- `splitCounterexample` is connected (every vertex is adjacent to `c = 2`). -/
theorem splitCounterexample_connected : splitCounterexample.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hto2 : ∀ x : Fin 4, splitCounterexample.Reachable 2 x := by
    intro x
    fin_cases x
    · exact (show splitCounterexample.Adj 2 0 by simp [splitCounterexample]).reachable
    · exact (show splitCounterexample.Adj 2 1 by simp [splitCounterexample]).reachable
    · exact SimpleGraph.Reachable.refl 2
    · exact (show splitCounterexample.Adj 2 3 by simp [splitCounterexample]).reachable
  exact (hto2 u).symm.trans (hto2 v)

/-- `splitCounterexample` is a split graph (`SimpleGraph.IsSplit` from `PaperLib`), with clique
`{c, d}` (`{2, 3}`) and independent set `{a, b}` (`{0, 1}`). -/
theorem splitCounterexample_isSplit : splitCounterexample.IsSplit := by
  refine ⟨({2, 3} : Set (Fin 4)), ({0, 1} : Set (Fin 4)), ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hy
    fin_cases x <;> simp at hx hy
  · ext x
    fin_cases x <;> simp
  · intro x hx y hy hxy
    fin_cases x <;> fin_cases y <;> simp [splitCounterexample] at hx hy hxy ⊢
  · intro x hx y hy hxy hadj
    fin_cases x <;> fin_cases y <;> simp [splitCounterexample] at hx hy hxy hadj

/-- `splitCounterexample` is not complete (vertices `a = 0` and `b = 1` are non-adjacent). -/
theorem splitCounterexample_ne_top : splitCounterexample ≠ ⊤ := by
  intro h
  have hadj : splitCounterexample.Adj 0 1 := by
    rw [h]
    decide
  simp [splitCounterexample] at hadj

/-- Vertex `c = 2` is a cut vertex of `splitCounterexample` (its removal isolates `b = 1`). -/
theorem splitCounterexample_isCutVertex_c : splitCounterexample.IsCutVertex 2 := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨1, 0, by decide, by decide, splitCounterexample_connected.preconnected 1 0, fun p ↦ ?_⟩
  cases p with
  | @cons _ w _ hadj _ =>
    have hw : w = 2 := by
      fin_cases w <;> simp [splitCounterexample] at hadj ⊢
    subst hw
    simp

/-- Deleting `b = 1` from `splitCounterexample` yields the triangle `K_3`. -/
private theorem deleteVert_splitCounterexample_1_eq_top :
    deleteVert splitCounterexample 1 = (⊤ : SimpleGraph {u : Fin 4 // u ≠ 1}) := by
  ext x y
  rw [deleteVert_adj]
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  fin_cases x <;> fin_cases y <;> simp [splitCounterexample] at hx hy ⊢

/-- Deleting `a = 0` from `splitCounterexample` yields the star centered at `c = 2`. -/
private theorem deleteVert_splitCounterexample_0_eq_starGraph :
    deleteVert splitCounterexample 0 =
      starGraph (⟨2, by decide⟩ : {u : Fin 4 // u ≠ 0}) := by
  ext x y
  rw [deleteVert_adj, starGraph_adj]
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  fin_cases x <;> fin_cases y <;> simp [splitCounterexample] at hx hy ⊢

/-- Deleting `d = 3` from `splitCounterexample` yields the star centered at `c = 2`. -/
private theorem deleteVert_splitCounterexample_3_eq_starGraph :
    deleteVert splitCounterexample 3 =
      starGraph (⟨2, by decide⟩ : {u : Fin 4 // u ≠ 3}) := by
  ext x y
  rw [deleteVert_adj, starGraph_adj]
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  fin_cases x <;> fin_cases y <;> simp [splitCounterexample] at hx hy ⊢

/-- Exact feasibility characterization for `splitCounterexample`: `{a, b, d}` are feasible, while
`c = 2` is not. -/
theorem splitCounterexample_feasible_iff (v : Fin 4) :
    IsFeasibleMove splitCounterexample (univFinset (Fin 4)) v ↔ v ≠ 2 := by
  constructor
  · intro hv hv2
    subst hv2
    exact (isFeasibleMove_univ_iff_not_isCutVertex splitCounterexample_connected 2).mp hv
      splitCounterexample_isCutVertex_c
  · intro hv2
    rw [isFeasibleMove_univ_iff_preconnected_deleteVert]
    match v with
    | 0 =>
      rw [deleteVert_splitCounterexample_0_eq_starGraph]
      exact (connected_starGraph _).preconnected
    | 1 =>
      rw [deleteVert_splitCounterexample_1_eq_top]
      intro x y
      by_cases hxy : x = y
      · subst hxy; exact SimpleGraph.Reachable.refl _
      · exact (show (⊤ : SimpleGraph {u : Fin 4 // u ≠ 1}).Adj x y from hxy).reachable
    | 2 => exact absurd rfl hv2
    | 3 =>
      rw [deleteVert_splitCounterexample_3_eq_starGraph]
      exact (connected_starGraph _).preconnected

/-- Helper to evaluate `sortedWeights` on a concrete list of vertices without duplicates. -/
private theorem sortedWeights_eq_of_perm {V : Type*} {S : Finset V} {w : V → ℤ} {L : List ℤ}
    (hL : L.Pairwise (· ≥ ·)) (hcoe : (L : Multiset ℤ) = S.val.map w) :
    sortedWeights S w = L :=
  eq_of_pairwise_ge_of_coe_eq (sortedWeights_pairwise S w) hL
    ((sortedWeights_coe S w).trans hcoe.symm)

/-- Subgame value after deleting `b = 1` from `splitCounterexample` is `52`. -/
theorem splitCounterexample_val_del_b :
    gameVal (deleteVert splitCounterexample 1) (fun u ↦ splitCounterexampleWeight u.1) = 52 := by
  rw [deleteVert_splitCounterexample_1_eq_top, gameVal_top_eq_altSum]
  have hcard : (univFinset {u : Fin 4 // u ≠ 1}).card = 3 := by
    rw [univFinset_eq_univ]
    decide
  have hsort : sortedWeights (univFinset {u : Fin 4 // u ≠ 1})
      (fun u ↦ splitCounterexampleWeight u.1) = [100, 50, 2] := by
    apply sortedWeights_eq_of_perm (by decide)
    rw [univFinset_eq_univ]
    decide
  rw [hcard, hsort]
  simp

/-- Subgame value after deleting `a = 0` from `splitCounterexample` is `-47`. -/
theorem splitCounterexample_val_del_a :
    gameVal (deleteVert splitCounterexample 0) (fun u ↦ splitCounterexampleWeight u.1) = -47 := by
  rw [deleteVert_splitCounterexample_0_eq_starGraph, gameVal_starGraph_eq]
  have hsort : sortedWeights
      (eraseVert (univFinset {u : Fin 4 // u ≠ 0}) ⟨2, by decide⟩)
      (fun u ↦ splitCounterexampleWeight u.1) = [51, 2] := by
    apply sortedWeights_eq_of_perm (by decide)
    rw [univFinset_eq_univ, eraseVert_eq_erase]
    decide
  rw [hsort]
  simp [splitCounterexampleWeight]

/-- Subgame value after deleting `d = 3` from `splitCounterexample` is `1`. -/
theorem splitCounterexample_val_del_d :
    gameVal (deleteVert splitCounterexample 3) (fun u ↦ splitCounterexampleWeight u.1) = 1 := by
  rw [deleteVert_splitCounterexample_3_eq_starGraph, gameVal_starGraph_eq]
  have hsort : sortedWeights
      (eraseVert (univFinset {u : Fin 4 // u ≠ 3}) ⟨2, by decide⟩)
      (fun u ↦ splitCounterexampleWeight u.1) = [51, 50] := by
    apply sortedWeights_eq_of_perm (by decide)
    rw [univFinset_eq_univ, eraseVert_eq_erase]
    decide
  rw [hsort]
  simp [splitCounterexampleWeight]

/-- Exact game value of `splitCounterexample`: `val(G) = 97` (Section 3.1). -/
theorem splitCounterexample_gameVal :
    gameVal splitCounterexample splitCounterexampleWeight = 97 := by
  rw [gameVal_eq_ggVal]
  have hfe : (feasibleFinset splitCounterexample (univFinset (Fin 4))).Nonempty :=
    ⟨0, mem_feasibleFinset.mpr ((splitCounterexample_feasible_iff 0).mpr (by decide))⟩
  refine le_antisymm ?_ ?_
  · rw [ggVal_le_iff hfe]
    intro v hv
    rw [ggVal_eraseVert_univ_eq_gameVal_deleteVert]
    have hv2 : v ≠ 2 := (splitCounterexample_feasible_iff v).mp hv
    match v with
    | 0 => rw [splitCounterexample_val_del_a]; decide
    | 1 => rw [splitCounterexample_val_del_b]; decide
    | 2 => exact absurd rfl hv2
    | 3 => rw [splitCounterexample_val_del_d]; decide
  · have hstep := le_ggVal_of_isFeasibleMove (w := splitCounterexampleWeight)
      ((splitCounterexample_feasible_iff 0).mpr (by decide))
    rw [ggVal_eraseVert_univ_eq_gameVal_deleteVert, splitCounterexample_val_del_a] at hstep
    simpa [splitCounterexampleWeight] using hstep

/-- Helper: `c = 2` is feasible in `{0, 2, 3}` for `splitCounterexample`. -/
private theorem splitCounterexample_feas_2_in_023 :
    IsFeasibleMove splitCounterexample {0, 2, 3} 2 := by
  have hS2 : eraseVert ({0, 2, 3} : Finset (Fin 4)) 2 = {0, 3} := by
    rw [eraseVert_eq_erase]; decide
  refine IsFeasibleMove.mk (by decide) ?_
  rw [hS2]
  intro x y
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  fin_cases x <;> fin_cases y <;> simp at hx hy
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by simp [splitCounterexample])
  · exact SimpleGraph.Adj.reachable (by simp [splitCounterexample])
  · exact SimpleGraph.Reachable.refl _

/-- Helper: `a = 0` is feasible in `{0, 3}` for `splitCounterexample`. -/
private theorem splitCounterexample_feas_0_in_03 :
    IsFeasibleMove splitCounterexample {0, 3} 0 := by
  have hS3 : eraseVert ({0, 3} : Finset (Fin 4)) 0 = {3} := by
    rw [eraseVert_eq_erase]; decide
  refine IsFeasibleMove.mk (by decide) ?_
  rw [hS3]
  intro x y
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  have hx3 : x = 3 := by simpa using hx
  have hy3 : y = 3 := by simpa using hy
  subst hx3; subst hy3
  exact SimpleGraph.Reachable.refl _

/-- The greedy sequence `[b, c, a, d]` (`[1, 2, 0, 3]`) is a valid greedy play on
`splitCounterexample`. -/
theorem splitCounterexample_isGreedyPlay :
    IsGreedyPlay splitCounterexample splitCounterexampleWeight (univFinset (Fin 4))
      [1, 2, 0, 3] := by
  have hm1 : IsGreedyMove splitCounterexample splitCounterexampleWeight (univFinset (Fin 4)) 1 := by
    refine IsGreedyMove.mk ((splitCounterexample_feasible_iff 1).mpr (by decide)) fun u hu ↦ ?_
    have hu2 := (splitCounterexample_feasible_iff u).mp hu
    fin_cases u <;> simp_all [splitCounterexampleWeight]
  have hS1 : eraseVert (univFinset (Fin 4)) 1 = {0, 2, 3} := by
    rw [univFinset_eq_univ, eraseVert_eq_erase]; decide
  have hS2 : eraseVert ({0, 2, 3} : Finset (Fin 4)) 2 = {0, 3} := by
    rw [eraseVert_eq_erase]; decide
  have hS3 : eraseVert ({0, 3} : Finset (Fin 4)) 0 = {3} := by
    rw [eraseVert_eq_erase]; decide
  have hS4 : eraseVert ({3} : Finset (Fin 4)) 3 = ∅ := by
    rw [eraseVert_eq_erase]; decide
  have hm2 : IsGreedyMove splitCounterexample splitCounterexampleWeight {0, 2, 3} 2 := by
    refine IsGreedyMove.mk splitCounterexample_feas_2_in_023 fun u hu ↦ ?_
    have hum := hu.mem
    fin_cases u <;> simp_all [splitCounterexampleWeight]
  have hm3 : IsGreedyMove splitCounterexample splitCounterexampleWeight {0, 3} 0 := by
    refine IsGreedyMove.mk splitCounterexample_feas_0_in_03 fun u hu ↦ ?_
    have hum := hu.mem
    fin_cases u <;> simp_all [splitCounterexampleWeight]
  have hm4 : IsGreedyMove splitCounterexample splitCounterexampleWeight {3} 3 := by
    refine IsGreedyMove.mk (isFeasibleMove_singleton splitCounterexample 3) fun u hu ↦ ?_
    have hum : u = 3 := Finset.mem_singleton.mp hu.mem
    subst hum; exact le_rfl
  refine .cons hm1 ?_
  rw [hS1]
  refine .cons hm2 ?_
  rw [hS2]
  refine .cons hm3 ?_
  rw [hS3]
  refine .cons hm4 ?_
  rw [hS4]
  exact .nil

/-- The greedy sequence `[b, c, a, d]` produces payoff `-1` (`51 - 100 + 50 - 2 = -1`). -/
theorem splitCounterexample_greedy_playValue :
    playValue splitCounterexampleWeight [1, 2, 0, 3] = -1 := by
  simp [splitCounterexampleWeight]

/-- Uniqueness of the greedy first move and full greedy play on `splitCounterexample`: every
greedy play equals `[1, 2, 0, 3]` (`[b, c, a, d]`) and achieves payoff `-1 ≠ 97`. -/
theorem splitCounterexample_forall_greedy_play {seq : List (Fin 4)}
    (hseq : IsGreedyPlay splitCounterexample splitCounterexampleWeight (univFinset (Fin 4)) seq) :
    seq = [1, 2, 0, 3] ∧ playValue splitCounterexampleWeight seq = -1 := by
  have hS1 : eraseVert (univFinset (Fin 4)) 1 = {0, 2, 3} := by
    rw [univFinset_eq_univ, eraseVert_eq_erase]; decide
  have hS2 : eraseVert ({0, 2, 3} : Finset (Fin 4)) 2 = {0, 3} := by
    rw [eraseVert_eq_erase]; decide
  have hS3 : eraseVert ({0, 3} : Finset (Fin 4)) 0 = {3} := by
    rw [eraseVert_eq_erase]; decide
  have hS4 : eraseVert ({3} : Finset (Fin 4)) 3 = ∅ := by
    rw [eraseVert_eq_erase]; decide
  have hne0 : (univFinset (Fin 4)) ≠ ∅ := by
    intro h; exact Finset.notMem_empty (0 : Fin 4) (h ▸ mem_univFinset 0)
  generalize hU : univFinset (Fin 4) = S0 at hseq
  cases hseq with
  | nil => exact absurd hU hne0
  | @cons _ v₁ rest₁ hm₁ hrest₁ =>
    subst hU
    have hv1 : v₁ = 1 := by
      have hfeas1 := (splitCounterexample_feasible_iff 1).mpr (by decide)
      have hle := hm₁.le_of_isFeasibleMove hfeas1
      have hne2 := (splitCounterexample_feasible_iff v₁).mp hm₁.isFeasibleMove
      fin_cases v₁ <;> simp_all [splitCounterexampleWeight]
    subst hv1
    rw [hS1] at hrest₁
    generalize hT1 : ({0, 2, 3} : Finset (Fin 4)) = S1 at hrest₁
    cases hrest₁ with
    | nil => exact absurd hT1 (by decide)
    | @cons _ v₂ rest₂ hm₂ hrest₂ =>
      subst hT1
      have hv2 : v₂ = 2 := by
        have hle := hm₂.le_of_isFeasibleMove splitCounterexample_feas_2_in_023
        have hum := hm₂.isFeasibleMove.mem
        fin_cases v₂ <;> simp_all [splitCounterexampleWeight]
      subst hv2
      rw [hS2] at hrest₂
      generalize hT2 : ({0, 3} : Finset (Fin 4)) = S2 at hrest₂
      cases hrest₂ with
      | nil => exact absurd hT2 (by decide)
      | @cons _ v₃ rest₃ hm₃ hrest₃ =>
        subst hT2
        have hv3 : v₃ = 0 := by
          have hle := hm₃.le_of_isFeasibleMove splitCounterexample_feas_0_in_03
          have hum := hm₃.isFeasibleMove.mem
          fin_cases v₃ <;> simp_all [splitCounterexampleWeight]
        subst hv3
        rw [hS3] at hrest₃
        generalize hT3 : ({3} : Finset (Fin 4)) = S3 at hrest₃
        cases hrest₃ with
        | nil => exact absurd hT3 (by decide)
        | @cons _ v₄ rest₄ hm₄ hrest₄ =>
          subst hT3
          have hv4 : v₄ = 3 := Finset.mem_singleton.mp hm₄.isFeasibleMove.mem
          subst hv4
          rw [hS4] at hrest₄
          generalize hT4 : (∅ : Finset (Fin 4)) = S4 at hrest₄
          cases hrest₄ with
          | nil => exact ⟨rfl, splitCounterexample_greedy_playValue⟩
          | cons hm₅ _ =>
            subst hT4
            exact absurd hm₅.isFeasibleMove.mem (Finset.notMem_empty _)

/-- The optimal sequence `[a, b, c, d]` (`[0, 1, 2, 3]`) is an optimal play on
`splitCounterexample` realizing `val(G) = 97` (Section 3.1). -/
theorem splitCounterexample_isOptimalPlay :
    IsOptimalPlay splitCounterexample splitCounterexampleWeight (univFinset (Fin 4))
      [0, 1, 2, 3] := by
  have hS1 : eraseVert (univFinset (Fin 4)) 0 = {1, 2, 3} := by
    rw [univFinset_eq_univ, eraseVert_eq_erase]; decide
  have hS2 : eraseVert ({1, 2, 3} : Finset (Fin 4)) 1 = {2, 3} := by
    rw [eraseVert_eq_erase]; decide
  have hS3 : eraseVert ({2, 3} : Finset (Fin 4)) 2 = {3} := by
    rw [eraseVert_eq_erase]; decide
  have hS4 : eraseVert ({3} : Finset (Fin 4)) 3 = ∅ := by
    rw [eraseVert_eq_erase]; decide
  have hval_S1 : ggVal splitCounterexample splitCounterexampleWeight {1, 2, 3} = -47 := by
    rw [← hS1, ggVal_eraseVert_univ_eq_gameVal_deleteVert, splitCounterexample_val_del_a]
  have hval_S2 : ggVal splitCounterexample splitCounterexampleWeight {2, 3} = 98 := by
    let he : splitCounterexample.induce (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) ≃g
        (⊤ : SimpleGraph (Fin 2)) :=
      { toFun := fun x ↦ if x.1 = 2 then 0 else 1
        invFun := fun y ↦ if y = 0 then ⟨2, by simp⟩ else ⟨3, by simp⟩
        left_inv := fun x ↦ by
          rcases x with ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
        right_inv := fun y ↦ by fin_cases y <;> simp
        map_rel_iff' := by
          intro x y
          rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
          fin_cases x <;> fin_cases y <;> simp [splitCounterexample] at hx hy ⊢ }
    rw [ggVal_eq_gameVal_induce]
    have hcongr := gameVal_congr_iso he
      (w := fun x : ↑(({2, 3} : Finset (Fin 4)) : Set (Fin 4)) ↦ splitCounterexampleWeight x.1)
      (w' := fun y : Fin 2 ↦ if y = 0 then (100 : ℤ) else 2)
      (fun x ↦ by
        rcases x with ⟨x, hx⟩
        fin_cases x <;> simp [splitCounterexampleWeight, he] at hx ⊢)
    rw [hcongr, gameVal_top_eq_altSum]
    have hcard : (univFinset (Fin 2)).card = 2 := by rw [univFinset_eq_univ]; decide
    have hsort : sortedWeights (univFinset (Fin 2))
        (fun y : Fin 2 ↦ if y = 0 then (100 : ℤ) else 2) = [100, 2] := by
      apply sortedWeights_eq_of_perm (by decide)
      rw [univFinset_eq_univ]; decide
    rw [hcard, hsort]
    simp
  have hf1 : IsFeasibleMove splitCounterexample (univFinset (Fin 4)) 0 :=
    (splitCounterexample_feasible_iff 0).mpr (by decide)
  have hm1 : IsOptimalMove splitCounterexample splitCounterexampleWeight (univFinset (Fin 4)) 0 :=
    IsOptimalMove.mk hf1 (by
      rw [← gameVal_eq_ggVal, splitCounterexample_gameVal, hS1, hval_S1]
      decide)
  have hf2 : IsFeasibleMove splitCounterexample {1, 2, 3} 1 := by
    refine IsFeasibleMove.mk (by decide) ?_
    rw [hS2]
    intro x y
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;> simp at hx hy
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by simp [splitCounterexample])
    · exact SimpleGraph.Adj.reachable (by simp [splitCounterexample])
    · exact SimpleGraph.Reachable.refl _
  have hm2 : IsOptimalMove splitCounterexample splitCounterexampleWeight {1, 2, 3} 1 :=
    IsOptimalMove.mk hf2 (by rw [hval_S1, hS2, hval_S2]; decide)
  have hf3 : IsFeasibleMove splitCounterexample {2, 3} 2 := by
    refine IsFeasibleMove.mk (by decide) ?_
    rw [hS3]
    intro x y
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    have hx3 : x = 3 := by simpa using hx
    have hy3 : y = 3 := by simpa using hy
    subst hx3; subst hy3
    exact SimpleGraph.Reachable.refl _
  have hm3 : IsOptimalMove splitCounterexample splitCounterexampleWeight {2, 3} 2 :=
    IsOptimalMove.mk hf3 (by rw [hval_S2, hS3, ggVal_singleton]; decide)
  have hm4 : IsOptimalMove splitCounterexample splitCounterexampleWeight {3} 3 :=
    IsOptimalMove.mk (isFeasibleMove_singleton splitCounterexample 3)
      (by rw [ggVal_singleton, hS4, ggVal_empty]; decide)
  refine .cons hm1 ?_
  rw [hS1]
  refine .cons hm2 ?_
  rw [hS2]
  refine .cons hm3 ?_
  rw [hS3]
  refine .cons hm4 ?_
  rw [hS4]
  exact .nil

/-- The greedy strategy is NOT optimal on `splitCounterexample` (Section 3.1). -/
theorem not_isGreedyOptimal_splitCounterexample :
    ¬ IsGreedyOptimal splitCounterexample splitCounterexampleWeight := by
  intro hopt
  have hval := hopt.playValue_eq splitCounterexample_isGreedyPlay
  rw [splitCounterexample_greedy_playValue, splitCounterexample_gameVal] at hval
  omega

/-- **Section 3.1 Main Counterexample Result**: there exists a finite connected split (non-complete)
graph `G` with strictly positive integer vertex weights on which the greedy strategy is not
optimal — in fact, every greedy play yields strictly less than `gameVal G w`. -/
theorem exists_connected_split_not_isGreedyOptimal :
    ∃ (G : SimpleGraph (Fin 4)) (w : Fin 4 → ℤ),
      G.Connected ∧ G.IsSplit ∧ G ≠ ⊤ ∧ (∀ v, 0 < w v) ∧
      ¬ IsGreedyOptimal G w ∧
      (∀ seq, IsGreedyPlay G w (univFinset (Fin 4)) seq → playValue w seq < gameVal G w) := by
  refine ⟨splitCounterexample, splitCounterexampleWeight, splitCounterexample_connected,
    splitCounterexample_isSplit, splitCounterexample_ne_top, splitCounterexample_weight_pos,
    not_isGreedyOptimal_splitCounterexample, fun seq hseq ↦ ?_⟩
  rw [(splitCounterexample_forall_greedy_play hseq).2, splitCounterexample_gameVal]
  omega

end SplitCounterexample

section PaperExamples

/-- The 4-vertex path `P_4: a - b - c - d` (`0 - 1 - 2 - 3`) of Figure `fig:exemplo-valG-P4`. -/
def pathFour : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

/-- Vertex weights of `P_4` in Figure `fig:exemplo-valG-P4`: `a=5, b=4, c=1, d=3`. -/
def pathFourWeight : Fin 4 → ℤ
  | 0 => 5
  | 1 => 4
  | 2 => 1
  | 3 => 3

/-- Deleting `0` from `P_4` yields the star centered at `2`. -/
private theorem deleteVert_pathFour_0_eq_starGraph :
    deleteVert pathFour 0 = starGraph (⟨2, by decide⟩ : {u : Fin 4 // u ≠ 0}) := by
  ext x y
  rw [deleteVert_adj, starGraph_adj]
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  fin_cases x <;> fin_cases y <;> simp [pathFour] at hx hy ⊢

/-- Deleting `3` from `P_4` yields the star centered at `1`. -/
private theorem deleteVert_pathFour_3_eq_starGraph :
    deleteVert pathFour 3 = starGraph (⟨1, by decide⟩ : {u : Fin 4 // u ≠ 3}) := by
  ext x y
  rw [deleteVert_adj, starGraph_adj]
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  fin_cases x <;> fin_cases y <;> simp [pathFour] at hx hy ⊢

/-- Feasible first moves in `P_4` are its endpoints `0` and `3`. -/
theorem pathFour_feasible_iff (v : Fin 4) :
    IsFeasibleMove pathFour (univFinset (Fin 4)) v ↔ v = 0 ∨ v = 3 := by
  rw [isFeasibleMove_univ_iff_preconnected_deleteVert]
  match v with
  | 0 =>
    rw [deleteVert_pathFour_0_eq_starGraph]
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ (connected_starGraph _).preconnected⟩
  | 1 =>
    refine ⟨fun hpre ↦ ?_, fun h ↦ by simp at h⟩
    exfalso
    obtain ⟨p⟩ := hpre ⟨0, by decide⟩ ⟨2, by decide⟩
    cases p with
    | @cons _ w _ hadj _ =>
      rcases w with ⟨w, hw⟩
      rw [deleteVert_adj] at hadj
      fin_cases w <;> simp [pathFour] at hw hadj
  | 2 =>
    refine ⟨fun hpre ↦ ?_, fun h ↦ by simp at h⟩
    exfalso
    obtain ⟨p⟩ := hpre ⟨3, by decide⟩ ⟨1, by decide⟩
    cases p with
    | @cons _ w _ hadj _ =>
      rcases w with ⟨w, hw⟩
      rw [deleteVert_adj] at hadj
      fin_cases w <;> simp [pathFour] at hw hadj
  | 3 =>
    rw [deleteVert_pathFour_3_eq_starGraph]
    exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ (connected_starGraph _).preconnected⟩

/-- Exact game value of `P_4` in Figure `fig:exemplo-valG-P4`: `val(P_4) = 3`. -/
theorem pathFour_gameVal : gameVal pathFour pathFourWeight = 3 := by
  have hval0 : gameVal (deleteVert pathFour 0) (fun u ↦ pathFourWeight u.1) = 2 := by
    rw [deleteVert_pathFour_0_eq_starGraph, gameVal_starGraph_eq]
    have hsort : sortedWeights (eraseVert (univFinset {u : Fin 4 // u ≠ 0}) ⟨2, by decide⟩)
        (fun u ↦ pathFourWeight u.1) = [4, 3] := by
      apply sortedWeights_eq_of_perm (by decide)
      rw [univFinset_eq_univ, eraseVert_eq_erase]; decide
    rw [hsort]; simp [pathFourWeight]
  have hval3 : gameVal (deleteVert pathFour 3) (fun u ↦ pathFourWeight u.1) = 2 := by
    rw [deleteVert_pathFour_3_eq_starGraph, gameVal_starGraph_eq]
    have hsort : sortedWeights (eraseVert (univFinset {u : Fin 4 // u ≠ 3}) ⟨1, by decide⟩)
        (fun u ↦ pathFourWeight u.1) = [5, 1] := by
      apply sortedWeights_eq_of_perm (by decide)
      rw [univFinset_eq_univ, eraseVert_eq_erase]; decide
    rw [hsort]; simp [pathFourWeight]
  rw [gameVal_eq_ggVal]
  have hfe : (feasibleFinset pathFour (univFinset (Fin 4))).Nonempty :=
    ⟨0, mem_feasibleFinset.mpr ((pathFour_feasible_iff 0).mpr (Or.inl rfl))⟩
  refine le_antisymm ?_ ?_
  · rw [ggVal_le_iff hfe]
    intro v hv
    rw [ggVal_eraseVert_univ_eq_gameVal_deleteVert]
    rcases (pathFour_feasible_iff v).mp hv with rfl | rfl
    · rw [hval0]; decide
    · rw [hval3]; decide
  · have hstep := le_ggVal_of_isFeasibleMove (w := pathFourWeight)
      ((pathFour_feasible_iff 0).mpr (Or.inl rfl))
    rw [ggVal_eraseVert_univ_eq_gameVal_deleteVert, hval0] at hstep
    simpa [pathFourWeight] using hstep

/-- Vertex weights for the running `CS_{(2,3)}` example of Figures `fig:cs23_exemplo` and
`fig:val_cs23`: `w(a) = 10, w(b) = 6, w(i_1) = 8, w(i_2) = 5, w(i_3) = 3`. -/
def cs23ExampleWeight : Fin 2 ⊕ Fin 3 → ℤ
  | .inl 0 => 10
  | .inl 1 => 6
  | .inr 0 => 8
  | .inr 1 => 5
  | .inr 2 => 3

/-- All weights in `cs23ExampleWeight` are strictly positive. -/
theorem cs23ExampleWeight_pos (v : Fin 2 ⊕ Fin 3) : 0 < cs23ExampleWeight v := by
  rcases v with a | i
  · fin_cases a <;> decide
  · fin_cases i <;> decide

/-- Exact value of the star `E(b, {8, 5, 3})` with `w(b) = 6` obtained by removing `a` from
`CS_{(2,3)}` (Section 3.3.2, Example): `val(E(b, {8, 5, 3})) = 6`. -/
theorem cs23Example_star_b_val :
    gameVal (deleteVert (completeSplitTwo 3) (.inl 0)) (fun u ↦ cs23ExampleWeight u.1) = 6 := by
  rw [deleteVert_completeSplitTwo_center_eq_starGraph, gameVal_starGraph_eq]
  have hsort : sortedWeights
      (eraseVert (univFinset {x : Fin 2 ⊕ Fin 3 // x ≠ .inl 0})
        ⟨.inl (otherCenter 0), fun h ↦ otherCenter_ne 0 (Sum.inl.inj h)⟩)
      (fun u ↦ cs23ExampleWeight u.1) = [8, 5, 3] := by
    apply sortedWeights_eq_of_perm (by decide)
    simp only [univFinset_eq_univ, eraseVert_eq_erase, otherCenter_zero]
    decide
  rw [hsort]
  simp [cs23ExampleWeight]

/-- Exact value of the running `CS_{(2,3)}` example (Figure `fig:val_cs23`): `val(CS_{(2,3)}) = 4`,
and the greedy strategy takes `a` (`Sum.inl 0`) first. -/
theorem cs23Example_gameVal :
    gameVal (completeSplitTwo 3) cs23ExampleWeight = 4 := by
  have hmax : IsGreedyMove (completeSplitTwo 3) cs23ExampleWeight (univFinset _) (.inl 0) := by
    refine IsGreedyMove.mk (completeSplitTwo_isFeasibleMove 3 (.inl 0)) fun u _ ↦ ?_
    rcases u with a | i
    · fin_cases a <;> decide
    · fin_cases i <;> decide
  rw [(isGreedyOptimal_completeSplitTwo 3 cs23ExampleWeight).gameVal_eq_of_isGreedyMove hmax,
    cs23Example_star_b_val]
  decide

/-- The move sequence `[a, i_1, i_2, b, i_3]` for the running `CS_{(2,3)}` example
(Section 2.1). -/
def cs23ExampleSeq : List (Fin 2 ⊕ Fin 3) :=
  [.inl 0, .inr 0, .inr 1, .inl 1, .inr 2]

/-- The complete sequence `[a, i_1, i_2, b, i_3]` is both a greedy play and an optimal play on
the running `CS_{(2,3)}` example, realizing `playValue = 4 = gameVal` (Section 2.1). -/
theorem cs23Example_greedy_and_optimal_play :
    IsGreedyPlay (completeSplitTwo 3) cs23ExampleWeight (univFinset _) cs23ExampleSeq ∧
      IsOptimalPlay (completeSplitTwo 3) cs23ExampleWeight (univFinset _) cs23ExampleSeq ∧
      playValue cs23ExampleWeight cs23ExampleSeq = 4 := by
  have hgreedy : IsGreedyPlay (completeSplitTwo 3) cs23ExampleWeight (univFinset _)
      cs23ExampleSeq := by
    rw [cs23ExampleSeq]
    have hm1 : IsGreedyMove (completeSplitTwo 3) cs23ExampleWeight (univFinset _) (.inl 0) := by
      refine IsGreedyMove.mk (completeSplitTwo_isFeasibleMove 3 (.inl 0)) fun u _ ↦ ?_
      rcases u with a | i
      · fin_cases a <;> decide
      · fin_cases i <;> decide
    have hS1 : eraseVert (univFinset (Fin 2 ⊕ Fin 3)) (.inl 0) =
        {.inl 1, .inr 0, .inr 1, .inr 2} := by
      rw [univFinset_eq_univ, eraseVert_eq_erase]; decide
    have hS2 : eraseVert ({.inl 1, .inr 0, .inr 1, .inr 2} : Finset (Fin 2 ⊕ Fin 3)) (.inr 0) =
        {.inl 1, .inr 1, .inr 2} := by
      rw [eraseVert_eq_erase]; decide
    have hS3 : eraseVert ({.inl 1, .inr 1, .inr 2} : Finset (Fin 2 ⊕ Fin 3)) (.inr 1) =
        {.inl 1, .inr 2} := by
      rw [eraseVert_eq_erase]; decide
    have hS4 : eraseVert ({.inl 1, .inr 2} : Finset (Fin 2 ⊕ Fin 3)) (.inl 1) = {.inr 2} := by
      rw [eraseVert_eq_erase]; decide
    have hS5 : eraseVert ({.inr 2} : Finset (Fin 2 ⊕ Fin 3)) (.inr 2) = ∅ := by
      rw [eraseVert_eq_erase]; decide
    have hstar_feas : ∀ (S : Finset (Fin 2 ⊕ Fin 3)) (v : Fin 2 ⊕ Fin 3),
        S ⊆ {.inl 1, .inr 0, .inr 1, .inr 2} →
        (IsFeasibleMove (completeSplitTwo 3) S v ↔ IsFeasibleMove (starGraph (.inl 1)) S v) := by
      intro S v hsub
      have hadj : ∀ x y : ↑(eraseVert S v : Set (Fin 2 ⊕ Fin 3)),
          ((completeSplitTwo 3).induce (eraseVert S v : Set (Fin 2 ⊕ Fin 3))).Adj x y ↔
            ((starGraph (.inl 1)).induce (eraseVert S v : Set (Fin 2 ⊕ Fin 3))).Adj x y := by
        intro x y
        have hx : x.1 ∈ ({.inl 1, .inr 0, .inr 1, .inr 2} : Finset (Fin 2 ⊕ Fin 3)) :=
          hsub (mem_eraseVert.mp x.2).2
        have hy : y.1 ∈ ({.inl 1, .inr 0, .inr 1, .inr 2} : Finset (Fin 2 ⊕ Fin 3)) :=
          hsub (mem_eraseVert.mp y.2).2
        rcases x with ⟨x, _⟩; rcases y with ⟨y, _⟩
        rcases x with a | i <;> rcases y with b | j
        · fin_cases a <;> fin_cases b <;> simp at hx hy ⊢
        · fin_cases a <;> fin_cases j <;> simp [starGraph_adj] at hx hy ⊢
        · fin_cases i <;> fin_cases b <;> simp [starGraph_adj] at hx hy ⊢
        · fin_cases i <;> fin_cases j <;> simp [starGraph_adj] at hx hy ⊢
      have heq : (completeSplitTwo 3).induce (eraseVert S v : Set (Fin 2 ⊕ Fin 3)) =
          (starGraph (.inl 1)).induce (eraseVert S v : Set (Fin 2 ⊕ Fin 3)) := by
        ext x y; exact hadj x y
      rw [isFeasibleMove_iff, isFeasibleMove_iff, heq]
    have hm2 : IsGreedyMove (completeSplitTwo 3) cs23ExampleWeight
        {.inl 1, .inr 0, .inr 1, .inr 2} (.inr 0) := by
      refine IsGreedyMove.mk ((hstar_feas _ _ Finset.Subset.rfl).mpr
        (isFeasibleMove_starGraph_leaf (by decide) (by decide) (by decide))) fun u hu ↦ ?_
      have hu' := (hstar_feas _ _ Finset.Subset.rfl).mp hu
      have hne1 : u ≠ .inl 1 := fun h ↦
        not_isFeasibleMove_starGraph_center (by decide) (by decide) (h ▸ hu')
      have hum := hu'.mem
      rcases u with a | i
      · fin_cases a <;> simp_all
      · fin_cases i <;> simp_all [cs23ExampleWeight]
    have hm3 : IsGreedyMove (completeSplitTwo 3) cs23ExampleWeight
        {.inl 1, .inr 1, .inr 2} (.inr 1) := by
      refine IsGreedyMove.mk ((hstar_feas _ _ (by decide)).mpr
        (isFeasibleMove_starGraph_leaf (by decide) (by decide) (by decide))) fun u hu ↦ ?_
      have hu' := (hstar_feas _ _ (by decide)).mp hu
      have hne1 : u ≠ .inl 1 := fun h ↦
        not_isFeasibleMove_starGraph_center (by decide) (by decide) (h ▸ hu')
      have hum := hu'.mem
      rcases u with a | i
      · fin_cases a <;> simp_all
      · fin_cases i <;> simp_all [cs23ExampleWeight]
    have hm4 : IsGreedyMove (completeSplitTwo 3) cs23ExampleWeight {.inl 1, .inr 2} (.inl 1) := by
      refine IsGreedyMove.mk ((hstar_feas _ _ (by decide)).mpr
        (isFeasibleMove_starGraph_of_card_le_two (by decide) (by decide))) fun u hu ↦ ?_
      have hum := hu.mem
      rcases u with a | i
      · fin_cases a <;> simp_all [cs23ExampleWeight]
      · fin_cases i <;> simp_all [cs23ExampleWeight]
    have hm5 : IsGreedyMove (completeSplitTwo 3) cs23ExampleWeight {.inr 2} (.inr 2) := by
      refine IsGreedyMove.mk (isFeasibleMove_singleton _ _) fun u hu ↦ ?_
      have hum : u = .inr 2 := Finset.mem_singleton.mp hu.mem
      subst hum; exact le_rfl
    refine .cons hm1 ?_
    rw [hS1]; refine .cons hm2 ?_
    rw [hS2]; refine .cons hm3 ?_
    rw [hS3]; refine .cons hm4 ?_
    rw [hS4]; refine .cons hm5 ?_
    rw [hS5]; exact .nil
  refine ⟨hgreedy,
    isGreedyOptimal_iff.mp (isGreedyOptimal_completeSplitTwo 3 cs23ExampleWeight) _ hgreedy, ?_⟩
  simp [cs23ExampleSeq, cs23ExampleWeight]

/-- Strictly positive distinct vertex weights on `CS_{(2,4)}` (6 vertices) serving as a
non-degenerate even-order witness for the Corollary. -/
def cs24EvenWitnessWeight : Fin 2 ⊕ Fin 4 → ℤ
  | .inl 0 => 10
  | .inl 1 => 9
  | .inr 0 => 12
  | .inr 1 => 7
  | .inr 2 => 4
  | .inr 3 => 1

/-- Non-degenerate even-order witness for the Corollary: `CS_{(2,4)}` (6 vertices) with strictly
positive distinct weights satisfies `0 ≤ gameVal (completeSplitTwo 4) cs24EvenWitnessWeight`. -/
theorem cs24EvenWitness_nonneg :
    (∀ v, 0 < cs24EvenWitnessWeight v) ∧ Even (Fintype.card (Fin 2 ⊕ Fin 4)) ∧
      0 ≤ gameVal (completeSplitTwo 4) cs24EvenWitnessWeight := by
  refine ⟨fun v ↦ ?_, ⟨3, by decide⟩,
    gameVal_completeSplitTwo_nonneg_of_even 4 ⟨3, by decide⟩ cs24EvenWitnessWeight⟩
  rcases v with a | i
  · fin_cases a <;> decide
  · fin_cases i <;> decide

end PaperExamples

end Papers.arxiv_2608_12053
