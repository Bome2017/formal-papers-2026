module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Garbelli, "Data-Driven Stochastic
   VRP: Integration of Forecast Duration into Optimization for Utility Workforce Management",
   arXiv:2601.07514 (v1), https://arxiv.org/abs/2601.07514. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2601_07514.MOEA
public import Papers.arxiv_2601_07514.Forecasting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Concrete Stochastic CVRPTW Non-Vacuity and Pareto Landscape Distortion Witnesses

This module formalizes concrete Section 6.1–6.1.1 witnesses for `arXiv:2601.07514v1` under
standard Lean axioms:

1. **Joint non-vacuity witness (`witnessNet`, `witnessSched`, `witnessMeasure`)**: a
   non-degenerate 2-vehicle, 3-customer capacitated stochastic CVRPTW instance over
   `completeSplitDepotDigraph (Fin 3)` with binary product probability space `Fin 3 → Bool`,
   independent bounded symmetric residuals, heteroskedastic Hoeffding proxy variances `(4, 4, 16)`,
   waiting-free time windows (`IsRouteNoWait`) across both deterministic means and all stochastic
   realizations with zero tardiness, tight vehicle capacity `2 + 3 = 5`, and `α = 1 / 20` (95%)
   chance feasibility for both `IsRouteChanceFeasible` and `windowedEndTime`.
2. **Coherent Pareto landscape distortion witness (`distortNet`, `distortPlanOne`,
   `distortPlanTwo`)**: a concrete `RoutePlan (Fin 2) (Fin 1)` population demonstrating that static
   `defaultClassDuration` values invert strict Pareto dominance in `moeaPenalizedKPI` and
   `Multiobjective.frontZero` relative to true/forecast durations (Section 6.1.1).

## Source correspondence

From `manuscript.tex` (`arXiv:2601.07514v1`, Section 6.1):

- Risk tolerance `α_k = 0.05` (line 1094) & stochastic CVRPTW non-vacuity:
  `witnessNet_isWellFormed`, `witness_noWait`, `witness_noWait_stoch`,
  `witness_isFeasibleCapacitatedStochCVRPTW`, `witness_route_chance_feasible`,
  `witness_windowedEndTime_chance_feasible`, `witness_fleetBufferOverflow_zero`.
- Pareto landscape distortion under default durations (Section 6.1.1, line 1100):
  `distortNet_isWellFormed`, `pareto_distortion_default_vs_true`, `frontZero_distortion_flip`.
-/

public section

namespace Papers.arxiv_2601_07514

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-! ### Joint Non-Vacuity Witness: 2-Vehicle, 3-Customer Stochastic CVRPTW -/

section NonVacuityWitness

private lemma log_twenty_lt_four : Real.log 20 < 4 := by
  have h20 : Real.log 20 = 2 * Real.log 2 + Real.log 5 := by
    have hmul : (20 : ℝ) = (2 * 2) * 5 := by norm_num
    rw [hmul, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

/-- Explicit travel time/cost matrix for the 2-vehicle, 3-customer stochastic CVRPTW witness. -/
def witnessTravel (u v : DepotVertex (Fin 3)) : ℝ :=
  if u = v then 0
  else if u = .startDepot ∧ v = .customer 0 then 10
  else if u = .customer 0 ∧ v = .customer 1 then 15
  else if u = .customer 1 ∧ v = .endDepot then 10
  else if u = .startDepot ∧ v = .customer 2 then 12
  else if u = .customer 2 ∧ v = .endDepot then 12
  else 10

private lemma witnessTravel_nonneg (u v : DepotVertex (Fin 3)) : 0 ≤ witnessTravel u v := by
  dsimp [witnessTravel]; repeat' split_ifs <;> norm_num

private lemma witnessTravel_le_fifteen (u v : DepotVertex (Fin 3)) : witnessTravel u v ≤ 15 := by
  dsimp [witnessTravel]; repeat' split_ifs <;> norm_num

/-- Non-degenerate 2-vehicle, 3-customer CVRPTW network over `completeSplitDepotDigraph (Fin 3)`. -/
def witnessNet : CVRPTWNetwork (Fin 3) (Fin 2) where
  graph := completeSplitDepotDigraph (Fin 3)
  travelCost := witnessTravel
  travelTime := witnessTravel
  earliestStart := ![10, 40, 10]
  latestStart := ![30, 60, 30]
  shiftLimit := ![90, 80]
  demand := ![2, 3, 4]
  capacity := 5

/-- Well-formedness of the 2-vehicle, 3-customer CVRPTW witness network. -/
theorem witnessNet_isWellFormed : witnessNet.IsWellFormed := by
  rw [CVRPTWNetwork.isWellFormed_iff]
  refine ⟨isLoopless_completeSplitDepotDigraph (Fin 3), witnessTravel_nonneg,
    witnessTravel_nonneg, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [witnessNet]
  · intro k; fin_cases k <;> norm_num [witnessNet]
  · intro i; fin_cases i <;> norm_num [witnessNet]
  · norm_num [witnessNet]

/-- Point-forecast service durations for the three customers (`20`, `25`, `40` minutes). -/
def witnessMean : Fin 3 → ℝ := ![20, 25, 40]

/-- Disjoint route partition assigning `[0, 1]` to vehicle `0` and `[2]` to vehicle `1`. -/
def witnessRoutes : Fin 2 → List (Fin 3) := ![([0, 1] : List (Fin 3)), ([2] : List (Fin 3))]

/-- Canonical routing schedule generated by `scheduleOfRoutes` from departure time `0`. -/
noncomputable def witnessSched : RoutingSchedule (Fin 3) (Fin 2) :=
  scheduleOfRoutes witnessNet witnessMean witnessRoutes (fun _ ↦ 0)

/-- Operational risk tolerance `α = 1 / 20` (`5%`) for the stochastic CVRPTW witness. -/
noncomputable def witnessAlpha : Fin 2 → ℝ := fun _ ↦ 1 / 20

/-- Residual half-widths `(2, 2, 4)` distinguishing routine (`0, 1`) and Type-Z (`2`) tasks. -/
def witnessRad : Fin 3 → ℝ := ![2, 2, 4]

/-- Hoeffding proxy variances `(4, 4, 16)` for the three witness customers. -/
def witnessSigmaSq : Fin 3 → ℝ≥0 := ![4, 4, 16]

/-- Independent symmetric Bernoulli residuals on `Fin 3 → Bool`. -/
def witnessResidual : Fin 3 → (Fin 3 → Bool) → ℝ :=
  fun i ω ↦ if ω i then witnessRad i else -(witnessRad i)

/-- Fair product probability measure on `Fin 3 → Bool`. -/
noncomputable def witnessMeasure : Measure (Fin 3 → Bool) :=
  Measure.pi fun _ : Fin 3 ↦ ProbabilityTheory.uniformOn (.univ : Set Bool)

private lemma witnessMeasure_isProb : IsProbabilityMeasure witnessMeasure := by
  dsimp [witnessMeasure]; infer_instance

/-- Independence of the three customer residuals under `witnessMeasure`. -/
theorem witnessResidual_iIndepFun :
    ProbabilityTheory.iIndepFun witnessResidual witnessMeasure := by
  dsimp [witnessResidual, witnessMeasure]
  exact ProbabilityTheory.iIndepFun_pi fun i ↦
    (Measurable.of_discrete : Measurable (fun b : Bool ↦
      if b then witnessRad i else -(witnessRad i))).aemeasurable

private lemma witnessCoord_integral_eq_zero (i : Fin 3) :
    ∫ b : Bool, (if b then witnessRad i else -(witnessRad i))
      ∂ProbabilityTheory.uniformOn (.univ : Set Bool) = 0 := by
  have hint : Integrable (fun b : Bool ↦ if b then witnessRad i else -(witnessRad i))
      (ProbabilityTheory.uniformOn (.univ : Set Bool)) :=
    Integrable.of_finite
  rw [integral_fintype hint]
  have htrue : (ProbabilityTheory.uniformOn (.univ : Set Bool)).real {true} = 1 / 2 := by
    have heq := ProbabilityTheory.uniformOn_apply_finset (Ω := Bool)
      (s := (Finset.univ : Finset Bool)) (t := ({true} : Finset Bool))
    simp only [Finset.coe_univ, Finset.coe_singleton, Finset.univ_inter,
      Finset.card_singleton, Nat.cast_one] at heq
    rw [measureReal_def, heq]
    norm_num
  have hfalse : (ProbabilityTheory.uniformOn (.univ : Set Bool)).real {false} = 1 / 2 := by
    have heq := ProbabilityTheory.uniformOn_apply_finset (Ω := Bool)
      (s := (Finset.univ : Finset Bool)) (t := ({false} : Finset Bool))
    simp only [Finset.coe_univ, Finset.coe_singleton, Finset.univ_inter,
      Finset.card_singleton, Nat.cast_one] at heq
    rw [measureReal_def, heq]
    norm_num
  rw [Fintype.sum_bool, htrue, hfalse]
  simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  ring

/-- Hoeffding sub-Gaussian MGF property for each customer residual with proxy variance
`witnessSigmaSq i`. -/
theorem witnessResidual_hasSubgaussianMGF (i : Fin 3) :
    ProbabilityTheory.HasSubgaussianMGF (witnessResidual i) (witnessSigmaSq i) witnessMeasure := by
  have : IsProbabilityMeasure witnessMeasure := witnessMeasure_isProb
  let P0 : Fin 3 → Measure Bool := fun _ ↦ ProbabilityTheory.uniformOn (.univ : Set Bool)
  let g : Bool → ℝ := fun b ↦ if b then witnessRad i else -(witnessRad i)
  have hg_meas : Measurable g := Measurable.of_discrete
  have hmp := measurePreserving_eval P0 i
  have hint0 : ∫ ω, witnessResidual i ω ∂witnessMeasure = 0 := by
    calc ∫ ω, witnessResidual i ω ∂witnessMeasure
      _ = ∫ ω, g (ω i) ∂Measure.pi P0 := rfl
      _ = ∫ b, g b ∂Measure.map (fun ω : Fin 3 → Bool ↦ ω i) (Measure.pi P0) :=
          (integral_map (measurable_pi_apply i).aemeasurable
            hg_meas.aestronglyMeasurable).symm
      _ = ∫ b, g b ∂P0 i := by rw [hmp.map_eq]
      _ = 0 := witnessCoord_integral_eq_zero i
  have hae :
      ∀ᵐ ω ∂witnessMeasure, witnessResidual i ω ∈ Set.Icc (-(witnessRad i)) (witnessRad i) :=
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp [witnessResidual]; split_ifs
      · fin_cases i <;> simp [witnessRad]
      · fin_cases i <;> simp [witnessRad]
  have hmeas : AEMeasurable (witnessResidual i) witnessMeasure :=
    (hg_meas.comp (measurable_pi_apply i)).aemeasurable
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas hae hint0
  have hparam : (‖witnessRad i - -(witnessRad i)‖₊ / 2) ^ 2 = witnessSigmaSq i := by
    apply NNReal.coe_injective
    fin_cases i <;> simp [witnessRad, witnessSigmaSq, nnNorm] <;> norm_num
  rwa [hparam] at hsg

private lemma witnessSched_startTime_le_eighty (u : DepotVertex (Fin 3)) (k : Fin 2) :
    witnessSched.startTime u k + nodeMeanDuration witnessMean u ≤ 80 := by
  fin_cases k
  · rcases u with _ | i | _
    · simp [witnessSched, witnessRoutes, witnessMean, witnessNet]
    · fin_cases i <;> simp [witnessSched, witnessRoutes, witnessMean, witnessNet,
        witnessTravel] <;> norm_num
    · simp [witnessSched, witnessRoutes, witnessMean, witnessNet, witnessTravel]
      norm_num
  · rcases u with _ | i | _
    · simp [witnessSched, witnessRoutes, witnessMean, witnessNet]
    · fin_cases i <;> simp [witnessSched, witnessRoutes, witnessMean, witnessNet,
        witnessTravel] <;> norm_num
    · simp [witnessSched, witnessRoutes, witnessMean, witnessNet, witnessTravel]
      norm_num

/-- Every customer has zero planned tardiness under `witnessSched`. -/
theorem witnessSched_tardiness_zero (i : Fin 3) : witnessSched.tardiness i = 0 := by
  dsimp [witnessSched]
  rw [scheduleOfRoutes_tardiness_eq_zero_iff]
  intro k
  fin_cases i <;> fin_cases k <;>
    simp [witnessRoutes, witnessMean, witnessNet, witnessTravel] <;> norm_num

/-- Both planned witness routes satisfy the waiting-free condition `IsRouteNoWait`. -/
theorem witness_noWait (k : Fin 2) :
    IsRouteNoWait witnessNet witnessMean 0 (witnessRoutes k) := by
  fin_cases k
  · simp [witnessRoutes, witnessNet, witnessMean, witnessTravel]; norm_num
  · simp [witnessRoutes, witnessNet, witnessTravel]; norm_num

/-- Both stochastic witness routes stay waiting-free across every realization `ω : Fin 3 → Bool`. -/
theorem witness_noWait_stoch (k : Fin 2) (ω : Fin 3 → Bool) :
    IsRouteNoWait witnessNet (fun i ↦ serviceDuration witnessMean witnessResidual i ω) 0
      (witnessRoutes k) := by
  fin_cases k
  · by_cases h : ω 0 <;>
      simp [witnessRoutes, witnessNet, witnessMean, witnessResidual, witnessRad,
        witnessTravel, h] <;> norm_num
  · simp [witnessRoutes, witnessNet, witnessTravel]; norm_num

private lemma witness_buf_le (k : Fin 2) :
    routeMeanService witnessMean (witnessRoutes k) +
      routeTravelTime witnessNet.travelTime (witnessRoutes k) +
      subgaussianRouteBuffer witnessSigmaSq (witnessAlpha k) (witnessRoutes k) ≤
      witnessNet.shiftLimit k := by
  have hlog : Real.log (1 / (1 / 20 : ℝ)) < 4 := by
    simpa only [one_div_one_div] using log_twenty_lt_four
  fin_cases k
  · have hdet : routeMeanService witnessMean (witnessRoutes 0) +
        routeTravelTime witnessNet.travelTime (witnessRoutes 0) = 80 := by
      simp [witnessRoutes, witnessMean, witnessNet, routeTravelTime_eq_routeTravelFrom,
        witnessTravel]
      norm_num
    have hvar : (routeProxyVariance witnessSigmaSq (witnessRoutes 0) : ℝ) = 8 := by
      simp [witnessRoutes, witnessSigmaSq]
      norm_num
    have hbuf_lt :
        subgaussianRouteBuffer witnessSigmaSq (witnessAlpha 0) (witnessRoutes 0) < 8 := by
      rw [subgaussianRouteBuffer_def, hvar, show (witnessAlpha 0 : ℝ) = 1 / 20 by rfl]
      have hsq : 2 * (8 : ℝ) * Real.log (1 / (1 / 20 : ℝ)) < 8 ^ 2 := by linarith
      exact (Real.sqrt_lt' (by norm_num)).mpr hsq
    have hlim : witnessNet.shiftLimit 0 = 90 := by norm_num [witnessNet]
    change routeMeanService witnessMean (witnessRoutes 0) +
      routeTravelTime witnessNet.travelTime (witnessRoutes 0) +
      subgaussianRouteBuffer witnessSigmaSq (witnessAlpha 0) (witnessRoutes 0) ≤
      witnessNet.shiftLimit 0
    linarith
  · have hdet : routeMeanService witnessMean (witnessRoutes 1) +
        routeTravelTime witnessNet.travelTime (witnessRoutes 1) = 64 := by
      simp [witnessRoutes, witnessMean, witnessNet, routeTravelTime_eq_routeTravelFrom,
        witnessTravel]
      norm_num
    have hvar : (routeProxyVariance witnessSigmaSq (witnessRoutes 1) : ℝ) = 16 := by
      simp [witnessRoutes, witnessSigmaSq]
    have hbuf_lt :
        subgaussianRouteBuffer witnessSigmaSq (witnessAlpha 1) (witnessRoutes 1) < 12 := by
      rw [subgaussianRouteBuffer_def, hvar, show (witnessAlpha 1 : ℝ) = 1 / 20 by rfl]
      have hsq : 2 * (16 : ℝ) * Real.log (1 / (1 / 20 : ℝ)) < 12 ^ 2 := by linarith
      exact (Real.sqrt_lt' (by norm_num)).mpr hsq
    have hlim : witnessNet.shiftLimit 1 = 80 := by norm_num [witnessNet]
    change routeMeanService witnessMean (witnessRoutes 1) +
      routeTravelTime witnessNet.travelTime (witnessRoutes 1) +
      subgaussianRouteBuffer witnessSigmaSq (witnessAlpha 1) (witnessRoutes 1) ≤
      witnessNet.shiftLimit 1
    linarith

/-- Joint non-vacuity theorem: the concrete 2-vehicle, 3-customer stochastic CVRPTW plan
`(witnessSched, witnessRoutes)` satisfies `IsFeasibleCapacitatedStochCVRPTW` under
`witnessMeasure` at risk level `α = 1 / 20` and `bigM = 120`. -/
theorem witness_isFeasibleCapacitatedStochCVRPTW :
    IsFeasibleCapacitatedStochCVRPTW witnessMeasure witnessNet witnessMean 120
      (serviceDuration witnessMean witnessResidual) witnessAlpha witnessSched witnessRoutes := by
  have : IsProbabilityMeasure witnessMeasure := witnessMeasure_isProb
  refine isFeasibleCapacitatedStochCVRPTW_scheduleOfRoutes (P := witnessMeasure)
    (net := witnessNet) (μ := witnessMean) (ε := witnessResidual) (σSq := witnessSigmaSq)
    (α := witnessAlpha) (routes := witnessRoutes) (t₀ := fun _ ↦ 0) (bigM := 120)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ witness_noWait witnessResidual_iIndepFun ?_ ?_ witness_buf_le
  · intro k; fin_cases k <;> simp [witnessRoutes]
  · intro i; fin_cases i
    · refine ⟨0, by simp [witnessRoutes], fun k hk ↦ ?_⟩
      fin_cases k <;> simp [witnessRoutes] at hk ⊢
    · refine ⟨0, by simp [witnessRoutes], fun k hk ↦ ?_⟩
      fin_cases k <;> simp [witnessRoutes] at hk ⊢
    · refine ⟨1, by simp [witnessRoutes], fun k hk ↦ ?_⟩
      fin_cases k <;> simp [witnessRoutes] at hk ⊢
  · intro k; fin_cases k <;> simp [witnessRoutes, witnessNet] <;> norm_num
  · intro k e he; exact routeArcs_ne_of_nodup (by fin_cases k <;> simp [witnessRoutes]) he
  · exact witnessTravel_nonneg
  · intro i; fin_cases i <;> norm_num [witnessMean]
  · intro _; exact le_rfl
  · intro u v k _
    have hs := witnessSched_startTime_le_eighty u k
    have ht := witnessTravel_le_fifteen u v
    have h0 : 0 ≤ witnessSched.startTime v k := by
      have hb := isBinaryArcSchedule_scheduleOfRoutes witnessNet witnessMean witnessRoutes
        (fun _ ↦ 0)
        (fun k' e he ↦ routeArcs_ne_of_nodup (by fin_cases k' <;> simp [witnessRoutes]) he)
        witnessTravel_nonneg (fun i ↦ by fin_cases i <;> norm_num [witnessMean])
        (fun _ ↦ le_rfl)
      exact (isBinaryArcSchedule_iff.mp hb).2 v k
    have htr : witnessNet.travelTime u v ≤ 15 := ht
    change witnessSched.startTime u k + nodeMeanDuration witnessMean u +
      witnessNet.travelTime u v - witnessSched.startTime v k ≤ 120
    linarith
  · intro _ i _; exact witnessResidual_hasSubgaussianMGF i
  · intro _; simp only [witnessAlpha, Set.mem_Ioc]; constructor <;> norm_num

/-- Explicit `95%` (`19 / 20`) route shift chance feasibility for both vehicles of the witness. -/
theorem witness_route_chance_feasible (k : Fin 2) :
    (19 : ℝ) / 20 ≤ witnessMeasure.real
      {ω | stochasticRouteDuration (serviceDuration witnessMean witnessResidual)
        witnessNet.travelTime (witnessRoutes k) ω ≤ witnessNet.shiftLimit k} := by
  obtain ⟨hstoch, _⟩ := isFeasibleCapacitatedStochCVRPTW_iff.mp
    witness_isFeasibleCapacitatedStochCVRPTW
  obtain ⟨_, _, _, _, _, _, _, _, hfleet⟩ := isFeasibleStochCVRPTW_iff.mp hstoch
  have hf := isFleetChanceFeasible_iff.mp hfleet k
  rw [isRouteChanceFeasible_iff] at hf
  simpa only [witnessAlpha, show (1 : ℝ) - 1 / 20 = 19 / 20 by norm_num] using hf

/-- Time-window-clamped `windowedEndTime` shift chance feasibility at level `19 / 20` on the
concrete witness via `witness_noWait_stoch`. -/
theorem witness_windowedEndTime_chance_feasible (k : Fin 2) :
    (19 : ℝ) / 20 ≤ witnessMeasure.real
      {ω | windowedEndTime witnessNet
        (fun i ↦ serviceDuration witnessMean witnessResidual i ω) 0 (witnessRoutes k) ≤
          witnessNet.shiftLimit k} := by
  have : IsProbabilityMeasure witnessMeasure := witnessMeasure_isProb
  have h := windowedEndTime_chance_feasibility_of_subgaussian_buffer k 0
    (by fin_cases k <;> simp [witnessRoutes]) witnessResidual_iIndepFun
    (fun i _ ↦ witnessResidual_hasSubgaussianMGF i)
    (by simp only [witnessAlpha, Set.mem_Ioc]; constructor <;> norm_num)
    (witness_noWait_stoch k) (witness_buf_le k)
  simpa only [sub_zero, witnessAlpha, show (1 : ℝ) - 1 / 20 = 19 / 20 by norm_num] using h

/-- Zero fleet buffer overflow on the concrete witness routes under `subgaussianRouteBuffer`. -/
theorem witness_fleetBufferOverflow_zero :
    fleetBufferOverflow witnessNet witnessMean
      (fun k ↦ subgaussianRouteBuffer witnessSigmaSq (witnessAlpha k) (witnessRoutes k))
      witnessRoutes = 0 :=
  fleetBufferOverflow_eq_zero_iff.mpr fun k ↦ by
    simpa only [routeDeterministicDuration_apply] using witness_buf_le k

end NonVacuityWitness

/-! ### Coherent Pareto Landscape Distortion Witness (Section 6.1.1) -/

section ParetoDistortionWitness

private def distortTravelTime (u v : DepotVertex (Fin 2)) : ℝ :=
  if u = v then 0
  else if u = .startDepot ∧ v = .customer 0 then 10
  else if u = .customer 0 ∧ v = .endDepot then 10
  else if u = .startDepot ∧ v = .customer 1 then 10
  else if u = .customer 1 ∧ v = .endDepot then 10
  else 15

private def distortTravelCost (u v : DepotVertex (Fin 2)) : ℝ :=
  if u = v then 0
  else if u = .startDepot ∧ v = .customer 0 then 12
  else if u = .customer 0 ∧ v = .endDepot then 10
  else if u = .startDepot ∧ v = .customer 1 then 10
  else if u = .customer 1 ∧ v = .endDepot then 10
  else 15

private lemma distortTravelTime_nonneg (u v : DepotVertex (Fin 2)) :
    0 ≤ distortTravelTime u v := by
  dsimp [distortTravelTime]; repeat' split_ifs <;> norm_num

private lemma distortTravelCost_nonneg (u v : DepotVertex (Fin 2)) :
    0 ≤ distortTravelCost u v := by
  dsimp [distortTravelCost]; repeat' split_ifs <;> norm_num

/-- Two-customer, single-vehicle network exhibiting Pareto dominance inversion between default class
mean durations and true/forecast durations. -/
def distortNet : CVRPTWNetwork (Fin 2) (Fin 1) where
  graph := completeSplitDepotDigraph (Fin 2)
  travelCost := distortTravelCost
  travelTime := distortTravelTime
  earliestStart := ![0, 0]
  latestStart := ![100, 100]
  shiftLimit := ![53]
  demand := ![1, 1]
  capacity := 10

/-- Well-formedness of `distortNet`. -/
theorem distortNet_isWellFormed : distortNet.IsWellFormed := by
  rw [CVRPTWNetwork.isWellFormed_iff]
  refine ⟨isLoopless_completeSplitDepotDigraph (Fin 2), distortTravelCost_nonneg,
    distortTravelTime_nonneg, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [distortNet]
  · intro _; norm_num [distortNet]
  · intro i; fin_cases i <;> norm_num [distortNet]
  · norm_num [distortNet]

/-- True / forecast intervention durations (`15` and `45` minutes). -/
def distortTrueDuration : Fin 2 → ℝ := ![15, 45]

/-- Static activity-class default duration equal to `defaultClassDuration Finset.univ
distortTrueDuration = 30`. -/
noncomputable def distortDefaultDuration : Fin 2 → ℝ :=
  fun _ ↦ defaultClassDuration Finset.univ distortTrueDuration

@[simp]
theorem distortDefaultDuration_apply (i : Fin 2) : distortDefaultDuration i = 30 := by
  rw [distortDefaultDuration, defaultClassDuration_apply]
  dsimp [distortTrueDuration]
  norm_num [Fin.sum_univ_two]

/-- First candidate `RoutePlan` serving customer `0` (`travelCost = 22`). -/
def distortPlanOne : RoutePlan (Fin 2) (Fin 1) where
  routes := fun _ ↦ [0]
  departure := fun _ ↦ 0

/-- Second candidate `RoutePlan` serving customer `1` (`travelCost = 20`). -/
def distortPlanTwo : RoutePlan (Fin 2) (Fin 1) where
  routes := fun _ ↦ [1]
  departure := fun _ ↦ 0

/-- Distinctness of the two candidate Pareto distortion plans `distortPlanOne` and
`distortPlanTwo`. -/
theorem distortPlanOne_ne_distortPlanTwo : distortPlanOne ≠ distortPlanTwo := by
  intro h
  have hr := congrArg (fun p ↦ p.routes 0) h
  dsimp [distortPlanOne, distortPlanTwo] at hr
  simp at hr

private lemma distort_buf_lt_three (i : Fin 2) :
    subgaussianRouteBuffer (fun _ : Fin 2 ↦ (1 : ℝ≥0)) (1 / 20) [i] < 3 := by
  rw [subgaussianRouteBuffer_def]
  have hvar : (routeProxyVariance (fun _ : Fin 2 ↦ (1 : ℝ≥0)) [i] : ℝ) = 1 := by simp
  rw [hvar]
  have hsq : 2 * (1 : ℝ) * Real.log (1 / (1 / 20 : ℝ)) < 3 ^ 2 := by
    have h20 : Real.log (1 / (1 / 20 : ℝ)) < 4 := by
      simpa only [one_div_one_div] using log_twenty_lt_four
    linarith
  exact (Real.sqrt_lt' (by norm_num)).mpr hsq

private lemma distort_singleton_noWait (j : Fin 2) (μ : Fin 2 → ℝ) :
    IsRouteNoWait distortNet μ 0 [j] := by
  fin_cases j <;> simp [distortNet, distortTravelTime]

private lemma distort_planOne_tardiness_zero (μ : Fin 2 → ℝ) :
    ∑ i : Fin 2, (distortPlanOne.schedule distortNet μ).tardiness i = 0 := by
  have hz : ∀ i : Fin 2, (distortPlanOne.schedule distortNet μ).tardiness i = 0 := fun i ↦ by
    rw [RoutePlan.schedule_apply, scheduleOfRoutes_tardiness_eq_zero_iff]
    intro k; fin_cases k
    fin_cases i <;> simp [distortPlanOne, distortNet, distortTravelTime]; norm_num
  rw [Fin.sum_univ_two, hz 0, hz 1, add_zero]

private lemma distort_planTwo_tardiness_zero (μ : Fin 2 → ℝ) :
    ∑ i : Fin 2, (distortPlanTwo.schedule distortNet μ).tardiness i = 0 := by
  have hz : ∀ i : Fin 2, (distortPlanTwo.schedule distortNet μ).tardiness i = 0 := fun i ↦ by
    rw [RoutePlan.schedule_apply, scheduleOfRoutes_tardiness_eq_zero_iff]
    intro k; fin_cases k
    fin_cases i <;> simp [distortPlanTwo, distortNet, distortTravelTime]; norm_num
  rw [Fin.sum_univ_two, hz 0, hz 1, add_zero]

private lemma distort_planOne_cost (μ : Fin 2 → ℝ) :
    totalArcTravelCost distortNet (distortPlanOne.schedule distortNet μ) = 22 := by
  rw [RoutePlan.schedule_apply]
  dsimp [distortPlanOne]
  rw [totalArcTravelCost_scheduleOfRoutes distortNet μ (fun _ ↦ [0]) (fun _ ↦ 0) (fun _ ↦ by simp)]
  simp [routeTravelCost_eq_routeTravelFrom, distortNet, distortTravelCost]
  norm_num

private lemma distort_planTwo_cost (μ : Fin 2 → ℝ) :
    totalArcTravelCost distortNet (distortPlanTwo.schedule distortNet μ) = 20 := by
  rw [RoutePlan.schedule_apply]
  dsimp [distortPlanTwo]
  rw [totalArcTravelCost_scheduleOfRoutes distortNet μ (fun _ ↦ [1]) (fun _ ↦ 0) (fun _ ↦ by simp)]
  simp [routeTravelCost_eq_routeTravelFrom, distortNet, distortTravelCost]
  norm_num

/-- Coherent Pareto landscape distortion witness: on the fixed candidate plans `distortPlanOne` and
`distortPlanTwo`, static `defaultClassDuration` (`30` min) makes `distortPlanTwo` strictly
Pareto-dominate `distortPlanOne` (both in `moeaPenalizedKPI` and raw `multiObjVector`), whereas
under true/forecast durations (`15` vs `45` min), `distortPlanTwo` overflows the `53`-minute shift
limit and `distortPlanOne` strictly Pareto-dominates `distortPlanTwo` under
`moeaPenalizedKPI`. -/
theorem pareto_distortion_default_vs_true :
    let σSq : Fin 2 → ℝ≥0 := fun _ ↦ 1
    let α : Fin 1 → ℝ := fun _ ↦ 1 / 20
    moeaPenalizedKPI distortNet distortDefaultDuration σSq α 1 distortPlanTwo <
        moeaPenalizedKPI distortNet distortDefaultDuration σSq α 1 distortPlanOne ∧
      multiObjVector distortNet distortDefaultDuration distortPlanTwo <
        multiObjVector distortNet distortDefaultDuration distortPlanOne ∧
      moeaPenalizedKPI distortNet distortTrueDuration σSq α 1 distortPlanOne <
        moeaPenalizedKPI distortNet distortTrueDuration σSq α 1 distortPlanTwo ∧
      distortNet.shiftLimit 0 <
        routeDeterministicDuration distortTrueDuration distortNet.travelTime
          (distortPlanTwo.routes 0) ∧
      routeDeterministicDuration distortTrueDuration distortNet.travelTime
          (distortPlanOne.routes 0) +
        subgaussianRouteBuffer σSq (α 0) (distortPlanOne.routes 0) <
        distortNet.shiftLimit 0 := by
  dsimp only
  let σSq : Fin 2 → ℝ≥0 := fun _ ↦ 1
  let α : Fin 1 → ℝ := fun _ ↦ 1 / 20
  have hdur1_def : routeDeterministicDuration distortDefaultDuration distortNet.travelTime [0] =
      50 := by
    simp [routeDeterministicDuration_apply, routeMeanService_cons, distortNet,
      routeTravelTime_eq_routeTravelFrom, distortTravelTime]; norm_num
  have hdur2_def : routeDeterministicDuration distortDefaultDuration distortNet.travelTime [1] =
      50 := by
    simp [routeDeterministicDuration_apply, routeMeanService_cons, distortNet,
      routeTravelTime_eq_routeTravelFrom, distortTravelTime]; norm_num
  have hdur1_true : routeDeterministicDuration distortTrueDuration distortNet.travelTime [0] =
      35 := by
    simp [routeDeterministicDuration_apply, routeMeanService_cons, distortTrueDuration, distortNet,
      routeTravelTime_eq_routeTravelFrom, distortTravelTime]; norm_num
  have hdur2_true : routeDeterministicDuration distortTrueDuration distortNet.travelTime [1] =
      65 := by
    simp [routeDeterministicDuration_apply, routeMeanService_cons, distortTrueDuration, distortNet,
      routeTravelTime_eq_routeTravelFrom, distortTravelTime]; norm_num
  have hspan1 : ∀ μ : Fin 2 → ℝ,
      (distortPlanOne.schedule distortNet μ).startTime .endDepot 0 -
        (distortPlanOne.schedule distortNet μ).startTime .startDepot 0 =
      routeDeterministicDuration μ distortNet.travelTime [0] := fun μ ↦ by
    rw [RoutePlan.schedule_apply]
    exact scheduleOfRoutes_span_eq_routeDeterministicDuration_of_noWait distortNet μ _ _
      (distort_singleton_noWait 0 μ)
  have hspan2 : ∀ μ : Fin 2 → ℝ,
      (distortPlanTwo.schedule distortNet μ).startTime .endDepot 0 -
        (distortPlanTwo.schedule distortNet μ).startTime .startDepot 0 =
      routeDeterministicDuration μ distortNet.travelTime [1] := fun μ ↦ by
    rw [RoutePlan.schedule_apply]
    exact scheduleOfRoutes_span_eq_routeDeterministicDuration_of_noWait distortNet μ _ _
      (distort_singleton_noWait 1 μ)
  have hserv1 : distortPlanOne.servedCustomers.card = 1 := by
    rw [RoutePlan.servedCustomers_apply]; simp [distortPlanOne]
  have hserv2 : distortPlanTwo.servedCustomers.card = 1 := by
    rw [RoutePlan.servedCustomers_apply]; simp [distortPlanTwo]
  have hfeas1_def : routeDeterministicDuration distortDefaultDuration distortNet.travelTime [0] +
      subgaussianRouteBuffer σSq (α 0) [0] ≤ distortNet.shiftLimit 0 := by
    have hb := distort_buf_lt_three 0
    have hlim : distortNet.shiftLimit 0 = 53 := by norm_num [distortNet]
    linarith
  have hfeas2_def : routeDeterministicDuration distortDefaultDuration distortNet.travelTime [1] +
      subgaussianRouteBuffer σSq (α 0) [1] ≤ distortNet.shiftLimit 0 := by
    have hb := distort_buf_lt_three 1
    have hlim : distortNet.shiftLimit 0 = 53 := by norm_num [distortNet]
    linarith
  have hfeas1_true : routeDeterministicDuration distortTrueDuration distortNet.travelTime [0] +
      subgaussianRouteBuffer σSq (α 0) [0] < distortNet.shiftLimit 0 := by
    have hb := distort_buf_lt_three 0
    have hlim : distortNet.shiftLimit 0 = 53 := by norm_num [distortNet]
    linarith
  have hover2_true : distortNet.shiftLimit 0 <
      routeDeterministicDuration distortTrueDuration distortNet.travelTime [1] := by
    have hlim : distortNet.shiftLimit 0 = 53 := by norm_num [distortNet]
    linarith
  have hraw_def : multiObjVector distortNet distortDefaultDuration distortPlanTwo <
      multiObjVector distortNet distortDefaultDuration distortPlanOne := by
    rw [Pi.lt_def]
    refine ⟨fun j ↦ ?_, 0, ?_⟩
    · fin_cases j
      · change multiObjVector distortNet _ distortPlanTwo 0 ≤
          multiObjVector distortNet _ distortPlanOne 0
        simp only [multiObjVector_zero, distort_planOne_cost, distort_planTwo_cost]; norm_num
      · change multiObjVector distortNet _ distortPlanTwo 1 ≤
          multiObjVector distortNet _ distortPlanOne 1
        simp only [multiObjVector_one, distort_planOne_tardiness_zero,
          distort_planTwo_tardiness_zero, le_rfl]
      · change multiObjVector distortNet _ distortPlanTwo 2 ≤
          multiObjVector distortNet _ distortPlanOne 2
        simp only [multiObjVector_two, Fin.sum_univ_one, hspan1, hspan2, hdur1_def, hdur2_def,
          le_rfl]
      · change multiObjVector distortNet _ distortPlanTwo 3 ≤
          multiObjVector distortNet _ distortPlanOne 3
        simp only [multiObjVector_three, hserv1, hserv2, le_rfl]
    · simp only [multiObjVector_zero, distort_planOne_cost, distort_planTwo_cost]; norm_num
  have hpen_def : moeaPenalizedKPI distortNet distortDefaultDuration σSq α 1 distortPlanTwo <
      moeaPenalizedKPI distortNet distortDefaultDuration σSq α 1 distortPlanOne := by
    have heq2 : moeaPenalizedKPI distortNet distortDefaultDuration σSq α 1 distortPlanTwo =
        multiObjVector distortNet distortDefaultDuration distortPlanTwo :=
      moeaPenalizedKPI_eq_multiObjVector_of_zero_overflow distortNet distortDefaultDuration σSq α 1
        distortPlanTwo
        (fleetBufferOverflow_eq_zero_iff.mpr fun k ↦ by fin_cases k; exact hfeas2_def)
    have heq1 : moeaPenalizedKPI distortNet distortDefaultDuration σSq α 1 distortPlanOne =
        multiObjVector distortNet distortDefaultDuration distortPlanOne :=
      moeaPenalizedKPI_eq_multiObjVector_of_zero_overflow distortNet distortDefaultDuration σSq α 1
        distortPlanOne
        (fleetBufferOverflow_eq_zero_iff.mpr fun k ↦ by fin_cases k; exact hfeas1_def)
    rwa [heq2, heq1]
  have hpen_true : moeaPenalizedKPI distortNet distortTrueDuration σSq α 1 distortPlanOne <
      moeaPenalizedKPI distortNet distortTrueDuration σSq α 1 distortPlanTwo := by
    have heq1 : moeaPenalizedKPI distortNet distortTrueDuration σSq α 1 distortPlanOne =
        multiObjVector distortNet distortTrueDuration distortPlanOne :=
      moeaPenalizedKPI_eq_multiObjVector_of_zero_overflow distortNet distortTrueDuration σSq α 1
        distortPlanOne
        (fleetBufferOverflow_eq_zero_iff.mpr fun k ↦ by fin_cases k; exact hfeas1_true.le)
    have hbuf_nonneg : 0 ≤ subgaussianRouteBuffer σSq (α 0) [1] :=
      subgaussianRouteBuffer_nonneg _ _ _
    have hpen_lb :
        12 ≤ fleetBufferOverflow distortNet distortTrueDuration
          (fun k ↦ subgaussianRouteBuffer σSq (α k) (distortPlanTwo.routes k))
          distortPlanTwo.routes := by
      rw [fleetBufferOverflow_apply, Fin.sum_univ_one, routeBufferOverflow_apply]
      dsimp [distortPlanTwo]
      rw [hdur2_true]
      have hlim : distortNet.shiftLimit 0 = 53 := by norm_num [distortNet]
      linarith [le_max_right (0 : ℝ) (65 + subgaussianRouteBuffer σSq (α 0) [1] -
        distortNet.shiftLimit 0)]
    have hlt : ∀ j : Fin 4,
        moeaPenalizedKPI distortNet distortTrueDuration σSq α 1 distortPlanOne j <
        moeaPenalizedKPI distortNet distortTrueDuration σSq α 1 distortPlanTwo j := fun j ↦ by
      rw [heq1, moeaPenalizedKPI_apply]
      fin_cases j
      · change multiObjVector distortNet _ distortPlanOne 0 <
          multiObjVector distortNet _ distortPlanTwo 0 + _
        simp only [multiObjVector_zero, distort_planOne_cost, distort_planTwo_cost]; linarith
      · change multiObjVector distortNet _ distortPlanOne 1 <
          multiObjVector distortNet _ distortPlanTwo 1 + _
        simp only [multiObjVector_one, distort_planOne_tardiness_zero,
          distort_planTwo_tardiness_zero]; linarith
      · change multiObjVector distortNet _ distortPlanOne 2 <
          multiObjVector distortNet _ distortPlanTwo 2 + _
        simp only [multiObjVector_two, Fin.sum_univ_one, hspan1, hspan2, hdur1_true, hdur2_true]
        have hlim : distortNet.shiftLimit 0 = 53 := by norm_num [distortNet]
        have hv1 : vehicleOvertime 35 (distortNet.shiftLimit 0) = 0 :=
          vehicleOvertime_eq_zero_iff.mpr (by linarith)
        have hv2 : 12 ≤ vehicleOvertime 65 (distortNet.shiftLimit 0) := by
          rw [vehicleOvertime_apply]; linarith [le_max_right (0 : ℝ) (65 - distortNet.shiftLimit 0)]
        linarith [hpen_lb]
      · change multiObjVector distortNet _ distortPlanOne 3 <
          multiObjVector distortNet _ distortPlanTwo 3 + _
        simp only [multiObjVector_three, hserv1, hserv2]; linarith [hpen_lb]
    exact Pi.lt_def.mpr ⟨fun j ↦ (hlt j).le, 0, hlt 0⟩
  exact ⟨hpen_def, hraw_def, hpen_true, hover2_true, hfeas1_true⟩

/-- Front-zero inversion corollary: on the fixed candidate population
`{distortPlanOne, distortPlanTwo}`, only `distortPlanTwo` lies on `Multiobjective.frontZero` under
`defaultClassDuration`, whereas only `distortPlanOne` lies on `Multiobjective.frontZero` under
true/forecast durations. -/
theorem frontZero_distortion_flip :
    let σSq : Fin 2 → ℝ≥0 := fun _ ↦ 1
    let α : Fin 1 → ℝ := fun _ ↦ 1 / 20
    let F_def := moeaPenalizedKPI distortNet distortDefaultDuration σSq α 1
    let F_true := moeaPenalizedKPI distortNet distortTrueDuration σSq α 1
    let pop : Finset (RoutePlan (Fin 2) (Fin 1)) :=
      Finset.cons distortPlanOne {distortPlanTwo}
        (Finset.notMem_singleton.mpr distortPlanOne_ne_distortPlanTwo)
    (distortPlanTwo ∈ Multiobjective.frontZero pop F_def ∧
      distortPlanOne ∉ Multiobjective.frontZero pop F_def) ∧
    (distortPlanOne ∈ Multiobjective.frontZero pop F_true ∧
      distortPlanTwo ∉ Multiobjective.frontZero pop F_true) := by
  dsimp only
  have hpd := pareto_distortion_default_vs_true
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Multiobjective.mem_frontZero_iff]
    refine ⟨by simp, fun y hy ↦ ?_⟩
    simp only [Finset.mem_cons, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact not_lt_of_gt hpd.1
    · exact lt_irrefl _
  · intro hmem
    exact (Multiobjective.mem_frontZero_iff.mp hmem).2 _ (by simp) hpd.1
  · rw [Multiobjective.mem_frontZero_iff]
    refine ⟨by simp, fun y hy ↦ ?_⟩
    simp only [Finset.mem_cons, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact lt_irrefl _
    · exact not_lt_of_gt hpd.2.2.1
  · intro hmem
    exact (Multiobjective.mem_frontZero_iff.mp hmem).2 _ (by simp) hpd.2.2.1

end ParetoDistortionWitness

end Papers.arxiv_2601_07514
