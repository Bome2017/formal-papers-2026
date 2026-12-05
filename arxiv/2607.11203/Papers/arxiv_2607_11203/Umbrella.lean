module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Júlia Baligács, Jan Hązła, Lena Volk,
   "Randomization Helps in Online Graph Exploration: Breaking the Deterministic Lower Bound on
   Cycles", arXiv:2607.11203, https://arxiv.org/abs/2607.11203. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11203.Cycle
public import Papers.arxiv_2607_11203.Model
public import Papers.arxiv_2607_11203.Boundary
public import Papers.arxiv_2607_11203.BoundaryBridge
public import Papers.arxiv_2607_11203.Deterministic
public import Papers.arxiv_2607_11203.Filtration
public import Papers.arxiv_2607_11203.Potential
public import Papers.arxiv_2607_11203.WalkCut
public import Papers.arxiv_2607_11203.YaoLowerBound
public import Papers.arxiv_2607_11203.LowerBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Randomization Helps in Online Graph Exploration: Breaking the Deterministic Lower Bound on Cycles

This root module exports the complete Lean 4 formalization of `arXiv:2607.11203`
(*Randomization Helps in Online Graph Exploration: Breaking the Deterministic Lower Bound on
Cycles* by Júlia Baligács, Jan Hązła, and Lena Volk) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2607_11203.WeightedCycle`, `WeightedCycle.opt`, `WeightedCycle.IsHeavyEdge`,
  `WeightedCycle.IsNontrivial`: weighted cycles on `SimpleGraph.cycleGraph n` (`3 ≤ n`), offline
  optimum spanning closed walk cost, heavy edges, and nontriviality.
* `Papers.arxiv_2607_11203.DetCycleAlg`, `Papers.arxiv_2607_11203.RandCycleAlg`,
  `DetCycleAlg.IsForwardGreedy`, `RandCycleAlg.IsForwardGreedy`: general deterministic and
  randomized online cycle exploration algorithms, expected cost, competitive ratio, and
  forward-greediness.
* `Papers.arxiv_2607_11203.heavyTest`, `Papers.arxiv_2607_11203.heavyTestAlg`: the
  deterministic algorithm `HeavyTest` (`def:simpledet`).
* `Papers.arxiv_2607_11203.pDir`, `Papers.arxiv_2607_11203.randHeavyTest`,
  `Papers.arxiv_2607_11203.randHeavyTestAlg`: the randomized algorithm `RandHeavyTest_α`
  (`def:distrand`).
* `Papers.arxiv_2607_11203.historyFiltration`, `Papers.arxiv_2607_11203.tStop`,
  `Papers.arxiv_2607_11203.phiPot`: history filtration, stopping time `T_stop`, and potential
  function `Φ(a, d, C) = C - a - g(a, d)`.

## Main results

* `Papers.arxiv_2607_11203.heavyTest_competitiveRatio_eq` &
  `Papers.arxiv_2607_11203.heavyTest_isLeast_competitive`: **Theorem 1 (`thm:simpledet`)** and
  Section 5 Corollary — `HeavyTest` has exact competitive ratio `(√3 + 1) / 2`.
* `Papers.arxiv_2607_11203.randHeavyTest_half_isCompetitive` &
  `Papers.arxiv_2607_11203.randHeavyTest_half_competitiveRatio_le`:
  **Theorem 2 (`thm:distrand`)** — `RandHeavyTest_{0.5}` has competitive ratio at most
  `1 + (3 - √2)² / 8`.
* `Papers.arxiv_2607_11203.randHeavyTest_beats_deterministic`: strict separation
  `1 + (3 - √2)² / 8 < (√3 + 1) / 2`.
* `Papers.arxiv_2607_11203.randomized_lower_bound` &
  `Papers.arxiv_2607_11203.randomized_lower_bound_isCompetitive`:
  **Theorem 3 (`thm:lowerbound`)** — every randomized cycle exploration algorithm has competitive
  ratio at least `1 + √2 / (8 + 3√2)`.
* `Papers.arxiv_2607_11203.forwardGreedy_lower_bound` &
  `Papers.arxiv_2607_11203.forwardGreedy_lower_bound_isCompetitive`:
  **Theorem 4 (`thm:lowerbound-specific`)** — every forward-greedy randomized cycle exploration
  algorithm has competitive ratio at least `(1 + √2) / 2`.
* `Papers.arxiv_2607_11203.forwardGreedy_deterministic_after_tStop` (`obs:tstop`),
  `Papers.arxiv_2607_11203.potential_function_bound` (`lem:potential_function`),
  `Papers.arxiv_2607_11203.potential_start_nonpos` (`obs:potential-start-non-positive`),
  `Papers.arxiv_2607_11203.last_step_bound` (`lem:last_step`),
  `Papers.arxiv_2607_11203.stopped_potential_supermartingale` (`lem:supermartingale`),
  `Papers.arxiv_2607_11203.prob_v_visited_before_u` (`cl:v-visited-before-u`),
  `Papers.arxiv_2607_11203.det_bound_competitive_ratio` (`thm:det-bound-comp-rat`), and
  `Papers.arxiv_2607_11203.cstar_bound_gen` (`lem:cstar-bound-gen`).

## References

* Júlia Baligács, Jan Hązła, Lena Volk,
  *Randomization Helps in Online Graph Exploration: Breaking the Deterministic Lower Bound on
  Cycles*, arXiv:2607.11203 (2026).
-/

namespace Papers.arxiv_2607_11203

public section

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for weighted cycles: there exist nontrivial 4-cycles with strictly
positive distinct edge weights both without a heavy edge (`(1, 2, 3, 4)`, `opt = 10`) and with a
non-incident heavy edge (`(1, 10, 2, 3)`, `opt = 12`). -/
theorem nonvacuity_weightedCycles :
    (∃ Γ : WeightedCycle, Γ.numVertices = 4 ∧ Γ.IsNontrivial ∧ ¬ Γ.HasHeavyEdge ∧ Γ.opt = 10) ∧
    (∃ Γ : WeightedCycle, Γ.numVertices = 4 ∧ Γ.IsNontrivial ∧ Γ.HasHeavyEdge ∧ Γ.opt = 12) := by
  constructor
  · let w₁ : Fin 4 → ℝ := ![1, 2, 3, 4]
    have hw₁ : ∀ i : Fin 4, 0 ≤ w₁ i := fun i ↦ by fin_cases i <;> norm_num [w₁]
    let Γ₁ := WeightedCycle.ofEdgeWeights (n := 4) (by omega) w₁ hw₁
    have hwe1 : ∀ i : Fin 4, Γ₁.edgeWeight i = w₁ i :=
      fun i ↦ WeightedCycle.edgeWeight_ofEdgeWeights (by omega) w₁ hw₁ i
    have htot : Γ₁.totalWeight = 10 := by
      dsimp only [Γ₁]
      rw [WeightedCycle.totalWeight_ofEdgeWeights, Fin.sum_univ_four]
      norm_num [w₁]
    have hmax : Γ₁.maxEdgeWeight = 4 := by
      apply le_antisymm
      · rw [WeightedCycle.maxEdgeWeight_le_iff]
        intro i
        have hi : Γ₁.edgeWeight i = w₁ ⟨i.val, i.isLt⟩ := hwe1 ⟨i.val, i.isLt⟩
        rw [hi]
        fin_cases i <;> norm_num [w₁]
      · have h3 := Γ₁.edgeWeight_le_maxEdgeWeight (3 : Fin 4)
        rw [hwe1 (3 : Fin 4)] at h3
        simpa [w₁] using h3
    have hnh : ¬ Γ₁.HasHeavyEdge := by
      rw [WeightedCycle.hasHeavyEdge_iff, htot, hmax]; norm_num
    refine ⟨Γ₁, rfl, ?_, hnh, ?_⟩
    · rw [WeightedCycle.isNontrivial_iff]
      intro e he
      exact absurd ((WeightedCycle.hasHeavyEdge_iff_exists Γ₁).mpr ⟨e, he⟩) hnh
    · rw [WeightedCycle.opt_eq_min, htot, hmax]
      norm_num
  · let w₂ : Fin 4 → ℝ := ![1, 10, 2, 3]
    have hw₂ : ∀ i : Fin 4, 0 ≤ w₂ i := fun i ↦ by fin_cases i <;> norm_num [w₂]
    let Γ₂ := WeightedCycle.ofEdgeWeights (n := 4) (by omega) w₂ hw₂
    have hwe2 : ∀ i : Fin 4, Γ₂.edgeWeight i = w₂ i :=
      fun i ↦ WeightedCycle.edgeWeight_ofEdgeWeights (by omega) w₂ hw₂ i
    have htot : Γ₂.totalWeight = 16 := by
      dsimp only [Γ₂]
      rw [WeightedCycle.totalWeight_ofEdgeWeights, Fin.sum_univ_four]
      norm_num [w₂]
    let e1 : Fin Γ₂.numVertices := (1 : Fin 4)
    have he1w : Γ₂.edgeWeight e1 = 10 := by
      exact (hwe2 (1 : Fin 4)).trans (by norm_num [w₂])
    have hhe1 : Γ₂.IsHeavyEdge e1 := by
      rw [WeightedCycle.isHeavyEdge_iff, htot, he1w]
      norm_num
    refine ⟨Γ₂, rfl, ?_, (WeightedCycle.hasHeavyEdge_iff_exists Γ₂).mpr ⟨e1, hhe1⟩, ?_⟩
    · rw [WeightedCycle.isNontrivial_iff]
      intro e he
      have huniq : e = e1 := he.unique hhe1
      subst huniq
      have hn2 : Γ₂.numVertices = 4 := rfl
      have he1v : e1.val = 1 := rfl
      rw [he1v, hn2]
      exact ⟨by omega, by omega⟩
    · rw [Γ₂.opt_eq_of_isHeavyEdge hhe1, htot, he1w]
      norm_num

/-- Joint non-vacuity witness for deterministic and randomized algorithms: `HeavyTest` and
`RandHeavyTest_{0.5}` simultaneously satisfy all hypotheses of Theorems 1–4 and witness the strict
separation between randomized and deterministic competitive ratios on cycles. -/
theorem nonvacuity_algorithms_and_separation :
    heavyTest.StartsWithLighter ∧
    heavyTest.MovesDirectBelow (Real.sqrt 3) ∧
    heavyTest.BacktracksAbove (Real.sqrt 3) ∧
    heavyTestAlg.IsForwardGreedy ∧
    heavyTestAlg.competitiveRatio = ENNReal.ofReal ((Real.sqrt 3 + 1) / 2) ∧
    (randHeavyTestAlg (1 / 2)).IsForwardGreedy ∧
    ENNReal.ofReal (1 + Real.sqrt 2 / (8 + 3 * Real.sqrt 2)) ≤
      (randHeavyTestAlg (1 / 2)).competitiveRatio ∧
    ENNReal.ofReal ((1 + Real.sqrt 2) / 2) ≤
      (randHeavyTestAlg (1 / 2)).competitiveRatio ∧
    (randHeavyTestAlg (1 / 2)).competitiveRatio ≤
      ENNReal.ofReal (1 + (3 - Real.sqrt 2) ^ 2 / 8) ∧
    (randHeavyTestAlg (1 / 2)).competitiveRatio < heavyTestAlg.competitiveRatio := by
  have hfg_det : heavyTestAlg.IsForwardGreedy := by
    rw [heavyTestAlg_eq]
    exact BoundaryDetAlg.isForwardGreedy_toDetCycleAlg heavyTest_isForwardGreedy
  have hfg_rand : (randHeavyTestAlg (1 / 2)).IsForwardGreedy :=
    randHeavyTestAlg_isForwardGreedy (1 / 2) (by norm_num)
  have hsep : (randHeavyTestAlg (1 / 2)).competitiveRatio < heavyTestAlg.competitiveRatio := by
    rw [heavyTest_competitiveRatio_eq]
    refine lt_of_le_of_lt randHeavyTest_half_competitiveRatio_le ?_
    exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr randHeavyTest_beats_deterministic
  exact ⟨heavyTest_startsWithLighter, heavyTest_movesDirectBelow, heavyTest_backtracksAbove,
    hfg_det, heavyTest_competitiveRatio_eq, hfg_rand,
    randomized_lower_bound (randHeavyTestAlg (1 / 2)),
    forwardGreedy_lower_bound (randHeavyTestAlg (1 / 2)) hfg_rand,
    randHeavyTest_half_competitiveRatio_le, hsep⟩

end

end Papers.arxiv_2607_11203
