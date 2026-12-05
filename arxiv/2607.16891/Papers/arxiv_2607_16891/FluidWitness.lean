module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Aswin Chandrasekaran,
  "Certified-Gap Dual-Price Policies for Real-Time Truckload Bid Acceptance with
  Relocating, Clock-Constrained Resources",
  arXiv:2607.16891 (v1), https://arxiv.org/abs/2607.16891v1.
Original paper copyright (c) 2026 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2607_16891/README.md.
-/

public import PaperLib.Probability.LevyProcess.UnitPoissonProcess
public import Papers.arxiv_2607_16891.Defs
public import Papers.arxiv_2607_16891.DantzigWolfe
public import Papers.arxiv_2607_16891.FluidLP
public import Papers.arxiv_2607_16891.DualStability
public import Papers.arxiv_2607_16891.FleetCoupling
public import Papers.arxiv_2607_16891.OccupancyTracking
public import Papers.arxiv_2607_16891.FluidExpectations
public import Papers.arxiv_2607_16891.FluidConsistency
public import Papers.arxiv_2607_16891.PoissonStream
public import Papers.arxiv_2607_16891.PoissonStreamMeasurability

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Vacuous Witnesses for Subcritical Fluid Consistency and Lemma 3(c)

This module constructs explicit, non-degenerate instantiations of Theorem 2 (`\label{thm:fluid}`,
`subcritical_fluid_consistency_from_training_poisson`) and Lemma 3(c) (`\label{lem:stability}`,
`arcFlow_sup_eq_chainPacking_sup`, `arcFlowDualBound_eq_lagrangianBound`,
`isOptimalDual_arcFlow_iff_lagrangian`) from Aswin Chandrasekaran, *"Certified-Gap Dual-Price
Policies for Real-Time Truckload Bid Acceptance with Relocating, Clock-Constrained Resources"*
(`arXiv:2607.16891v1`), using standard Lean axioms only (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `stochasticWitnessNet`, `stochasticWitnessPrimal`, `stochasticWitnessDual`: concrete
  2-market, 2-lane, 2-hour subcritical fluid network (`V_f = 17 / 4 > 0`, `zMin = 1 / 4`, `η = 2`)
  with its primal-dual fluid optimum.
* `stochasticWitnessDualOfArrival`, `stochasticWitnessPrimalOfArrival`: closed-form optimal
  dual and primal variables on `stochasticWitnessNet` under arbitrary nonnegative empirical
  arrival masses `lamHat : Fin 2 → Fin 2 → ℝ`.
* `stochasticWitnessGridLoads`: dual-netted discrete `(market, hour)` grid loads constructed from
  the training duals.
* `subcritical_fluid_consistency_stochastic_witness`: end-to-end non-vacuity witness showing that
  independent training and evaluation unit-rate Poisson families `Y_tr`, `Y_ev`, canonical
  jump-time arrival streams `poissonArrivalStream`, proportional initial fleet placement
  `proportionalInitMarket`, optimal training dual tables, and dual-netted grid loads satisfy every
  hypothesis and all five asymptotic fluid-consistency conclusions of
  `subcritical_fluid_consistency_from_training_poisson` with strictly positive limit
  `V_f = 17 / 4 > 0`.
* `arcFlowWitnessScenario`, `arcFlowWitnessFlow`, `arcFlowWitnessDual`,
  `arcFlow_chainPacking_witness`: unconditional concrete `K = 2`, `N = 2`, `M = Fin 2`
  clock-renewing `FleetScenario.ofClockModel` witness with a feasible 2-load chain `0 → 1`,
  nontrivial nonzero dispatch flow `F`, and optimal dual `λ* = (2, 5)` achieving optimal value
  `10 > 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_16891

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### Concrete 2-Market, 2-Lane, 2-Hour Subcritical Network and Primal-Dual Optimum -/

/-- Concrete 2-market, 2-lane, 2-hour subcritical fluid network for the stochastic witness:
- Lane 0 (`0 → 1`, `τ = 1`, `Λ = 1/4`, `r̄ = 5`): fluid-served in both hours (`r̄ - θ = 2 > 0`).
- Lane 1 (`1 → 0`, `τ = 1`, `Λ = 1/4`, `r̄ = -6`): fluid-rejected in both hours (`θ - r̄ = 3 > 0`).
- Initial mass `z^0 = (3/4, 1/4)`, terminal value `V = (4, 1)`, `ω = 1`, `V_f = 17/4 > 0`. -/
@[expose]
def stochasticWitnessNet : FluidNetworkData (Fin 2) (Fin 2) 2 where
  origin := fun l ↦ l
  dest := fun l ↦ 1 - l
  occTime := fun _ ↦ 1
  arrivalRate := fun _ _ ↦ 1 / 4
  meanReward := fun l _ ↦ if l = 0 then 5 else -6
  initMass := fun m ↦ if m = 0 then 3 / 4 else 1 / 4
  termVal := fun m ↦ if m = 0 then 4 else 1
  omega := 1

theorem stochasticWitnessNet_def :
    stochasticWitnessNet =
      { origin := fun l ↦ l
        dest := fun l ↦ 1 - l
        occTime := fun _ ↦ 1
        arrivalRate := fun _ _ ↦ 1 / 4
        meanReward := fun l _ ↦ if l = 0 then 5 else -6
        initMass := fun m ↦ if m = 0 then 3 / 4 else 1 / 4
        termVal := fun m ↦ if m = 0 then 4 else 1
        omega := 1 } := rfl

@[simp] theorem stochasticWitnessNet_origin (l : Fin 2) : stochasticWitnessNet.origin l = l := rfl
@[simp] theorem stochasticWitnessNet_dest (l : Fin 2) : stochasticWitnessNet.dest l = 1 - l := rfl
@[simp] theorem stochasticWitnessNet_occTime (l : Fin 2) : stochasticWitnessNet.occTime l = 1 := rfl
@[simp] theorem stochasticWitnessNet_arrivalRate (l h : Fin 2) :
    stochasticWitnessNet.arrivalRate l h = 1 / 4 := rfl
@[simp] theorem stochasticWitnessNet_meanReward (l h : Fin 2) :
    stochasticWitnessNet.meanReward l h = if l = 0 then 5 else -6 := rfl
@[simp] theorem stochasticWitnessNet_initMass (m : Fin 2) :
    stochasticWitnessNet.initMass m = if m = 0 then 3 / 4 else 1 / 4 := rfl
@[simp] theorem stochasticWitnessNet_termVal (m : Fin 2) :
    stochasticWitnessNet.termVal m = if m = 0 then 4 else 1 := rfl
@[simp] theorem stochasticWitnessNet_omega : stochasticWitnessNet.omega = 1 := rfl

/-- Optimal primal flow for `stochasticWitnessNet`: serve lane `0` in full, reject lane `1`. -/
@[expose]
def stochasticWitnessPrimal : Fin 2 → Fin 2 → ℝ :=
  fun l _ ↦ if l = 0 then 1 / 4 else 0

theorem stochasticWitnessPrimal_def :
    stochasticWitnessPrimal = fun l _ ↦ if l = 0 then 1 / 4 else 0 := rfl

@[simp] theorem stochasticWitnessPrimal_apply (l h : Fin 2) :
    stochasticWitnessPrimal l h = if l = 0 then 1 / 4 else 0 := rfl

/-- Optimal dual solution for `stochasticWitnessNet`: pinned potentials `w_m ≡ V(m)` and
rents `λ_0 = 2`, `λ_1 = 0`. -/
@[expose]
def stochasticWitnessDual : FluidDualVars (Fin 2) (Fin 2) 2 where
  loadDual := fun l _ ↦ if l = 0 then 2 else 0
  pot := fun m _ ↦ if m = 0 then 4 else 1

theorem stochasticWitnessDual_def :
    stochasticWitnessDual =
      { loadDual := fun l _ ↦ if l = 0 then 2 else 0
        pot := fun m _ ↦ if m = 0 then 4 else 1 } := rfl

@[simp] theorem stochasticWitnessDual_loadDual (l h : Fin 2) :
    stochasticWitnessDual.loadDual l h = if l = 0 then 2 else 0 := rfl

@[simp] theorem stochasticWitnessDual_pot (m : Fin 2) (t : ℕ) :
    stochasticWitnessDual.pot m t = if m = 0 then 4 else 1 := rfl

/-- `stochasticWitnessNet` is a valid fluid network. -/
theorem isValidFluidNetwork_stochasticWitnessNet :
    IsValidFluidNetwork stochasticWitnessNet := by
  rw [isValidFluidNetwork_def]
  refine ⟨by norm_num, fun _ ↦ by simp, fun _ _ ↦ by norm_num, fun m ↦ ?_, ?_⟩
  · fin_cases m <;> norm_num
  · rw [Fin.sum_univ_two]; norm_num

/-- Exact idle mass values on `stochasticWitnessNet` under `stochasticWitnessPrimal`:
always at least `1 / 4`. -/
theorem stochasticWitness_idle_ge (m : Fin 2) {t : ℕ} (ht : t ≤ 2) :
    (1 / 4 : ℝ) ≤ fluidIdleMass stochasticWitnessNet stochasticWitnessPrimal m t := by
  rw [fluidIdleMass_def]
  fin_cases m <;>
    (rcases t with _ | _ | _ | t <;> try omega) <;>
    simp [Fin.sum_univ_two] <;>
    norm_num

/-- `stochasticWitnessPrimal` is primal feasible and subcritical with `zMin = 1 / 4 > 0`. -/
theorem isSubcriticalFluid_stochasticWitness :
    IsFluidPrimalFeasible stochasticWitnessNet stochasticWitnessPrimal ∧
      IsSubcriticalFluid stochasticWitnessNet stochasticWitnessPrimal (1 / 4) := by
  rw [isFluidPrimalFeasible_def, isSubcriticalFluid_def]
  refine ⟨⟨fun l h ↦ ?_, fun m t ht ↦ le_trans (by norm_num) (stochasticWitness_idle_ge m ht)⟩,
    ⟨by norm_num, fun m t ht ↦ stochasticWitness_idle_ge m ht⟩⟩
  fin_cases l <;> norm_num

/-- `stochasticWitnessDual` is dual feasible, satisfies complementary slackness with
`stochasticWitnessPrimal`, satisfies `ThresholdSeparation` with `η = 2`, and attains strictly
positive optimal value `V_f = 17 / 4`. -/
theorem stochasticWitness_optimal_and_separated :
    IsFluidDualFeasible stochasticWitnessNet stochasticWitnessDual ∧
      SatisfiesFluidCompSlack stochasticWitnessNet stochasticWitnessPrimal
        stochasticWitnessDual ∧
      ThresholdSeparation stochasticWitnessNet stochasticWitnessPrimal
        stochasticWitnessDual 2 ∧
      fluidObj stochasticWitnessNet stochasticWitnessPrimal = 17 / 4 := by
  rw [isFluidDualFeasible_def, satisfiesFluidCompSlack_def, thresholdSeparation_def, fluidObj_def]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
  · intro l h; fin_cases l <;> norm_num
  · intro l h; fin_cases l <;> fin_cases h <;> simp <;> norm_num
  · intro m h; fin_cases m <;> norm_num
  · intro m; fin_cases m <;> norm_num
  · intro l h; fin_cases l <;> norm_num
  · intro l h; fin_cases l <;> fin_cases h <;> simp <;> norm_num
  · intro m h; fin_cases m <;> simp
  · intro m; fin_cases m <;> simp
  · intro l h; fin_cases l <;> fin_cases h
    · left; refine ⟨by norm_num, ?_⟩
      rw [fluidThreshold_def]; simp; norm_num
    · left; refine ⟨by norm_num, ?_⟩
      rw [fluidThreshold_def]; simp; norm_num
    · right; refine ⟨by norm_num, ?_⟩
      rw [fluidThreshold_def]; simp; norm_num
    · right; refine ⟨by norm_num, ?_⟩
      rw [fluidThreshold_def]; simp; norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, fluidTerminalMass_eq_init_add_netFlow]
    simp
    norm_num

/-! ### Closed-Form Optimal Training Primal and Dual Variables on `stochasticWitnessNet` -/

/-- Closed-form optimal dual variables for `stochasticWitnessNet` perturbed by nonnegative
empirical arrival masses `lamHat : Fin 2 → Fin 2 → ℝ`:
- when `lamHat 0 0 + lamHat 0 1 ≤ 3 / 4`, returns `stochasticWitnessDual`;
- when `3 / 4 < lamHat 0 0 + lamHat 0 1`, idle mass at market `0` binds at the horizon, raising
  market `0`'s potentials `(w_0(0), w_0(1), w_0(2))` to `(6, 6, 4)` with zero load duals. -/
@[expose]
def stochasticWitnessDualOfArrival (lamHat : Fin 2 → Fin 2 → ℝ) :
    FluidDualVars (Fin 2) (Fin 2) 2 :=
  if lamHat 0 0 + lamHat 0 1 ≤ 3 / 4 then
    stochasticWitnessDual
  else
    { loadDual := fun _ _ ↦ 0
      pot := fun m t ↦ if m = 0 then (if t ≤ 1 then 6 else 4) else 1 }

theorem stochasticWitnessDualOfArrival_def (lamHat : Fin 2 → Fin 2 → ℝ) :
    stochasticWitnessDualOfArrival lamHat =
      if lamHat 0 0 + lamHat 0 1 ≤ 3 / 4 then
        stochasticWitnessDual
      else
        { loadDual := fun _ _ ↦ 0
          pot := fun m t ↦ if m = 0 then (if t ≤ 1 then 6 else 4) else 1 } := rfl

/-- Closed-form optimal primal flow for `stochasticWitnessNet` perturbed by nonnegative
empirical arrival masses `lamHat : Fin 2 → Fin 2 → ℝ`: serves lane `0` greedily up to initial
market `0` supply `3 / 4` and rejects lane `1`. -/
@[expose]
def stochasticWitnessPrimalOfArrival (lamHat : Fin 2 → Fin 2 → ℝ) :
    Fin 2 → Fin 2 → ℝ :=
  if lamHat 0 0 + lamHat 0 1 ≤ 3 / 4 then
    fun l h ↦ if l = 0 then lamHat 0 h else 0
  else
    fun l h ↦
      if l = 0 then
        if h = 0 then min (lamHat 0 0) (3 / 4)
        else min (lamHat 0 1) (3 / 4 - min (lamHat 0 0) (3 / 4))
      else 0

theorem stochasticWitnessPrimalOfArrival_def (lamHat : Fin 2 → Fin 2 → ℝ) :
    stochasticWitnessPrimalOfArrival lamHat =
      if lamHat 0 0 + lamHat 0 1 ≤ 3 / 4 then
        fun l h ↦ if l = 0 then lamHat 0 h else 0
      else
        fun l h ↦
          if l = 0 then
            if h = 0 then min (lamHat 0 0) (3 / 4)
            else min (lamHat 0 1) (3 / 4 - min (lamHat 0 0) (3 / 4))
          else 0 := rfl

/-- Dual-netted grid loads on `stochasticWitnessNet` generated by training dual `d_tr`. -/
@[expose]
def stochasticWitnessGridLoads (d_tr : FluidDualVars (Fin 2) (Fin 2) 2) :
    List (GridLoad (Fin 2)) :=
  [ ⟨0, 0, 1, 1, 5 - loadDualRent 5 (fluidThreshold stochasticWitnessNet d_tr 0 0)⟩,
    ⟨1, 0, 1, 1, 5 - loadDualRent 5 (fluidThreshold stochasticWitnessNet d_tr 0 1)⟩,
    ⟨0, 1, 0, 1, -6 - loadDualRent (-6) (fluidThreshold stochasticWitnessNet d_tr 1 0)⟩,
    ⟨1, 1, 0, 1, -6 - loadDualRent (-6) (fluidThreshold stochasticWitnessNet d_tr 1 1)⟩ ]

theorem stochasticWitnessGridLoads_def (d_tr : FluidDualVars (Fin 2) (Fin 2) 2) :
    stochasticWitnessGridLoads d_tr =
      [ ⟨0, 0, 1, 1, 5 - loadDualRent 5 (fluidThreshold stochasticWitnessNet d_tr 0 0)⟩,
        ⟨1, 0, 1, 1, 5 - loadDualRent 5 (fluidThreshold stochasticWitnessNet d_tr 0 1)⟩,
        ⟨0, 1, 0, 1, -6 - loadDualRent (-6) (fluidThreshold stochasticWitnessNet d_tr 1 0)⟩,
        ⟨1, 1, 0, 1, -6 - loadDualRent (-6) (fluidThreshold stochasticWitnessNet d_tr 1 1)⟩ ] := rfl

private lemma isFluidDualFeasible_stochasticWitnessDualOfArrival
    (lamHat : Fin 2 → Fin 2 → ℝ) :
    IsFluidDualFeasible
      (perturbedNetwork stochasticWitnessNet lamHat stochasticWitnessNet.meanReward)
      (stochasticWitnessDualOfArrival lamHat) := by
  rw [stochasticWitnessDualOfArrival_def, isFluidDualFeasible_def]
  split_ifs with hle
  · refine ⟨fun l h ↦ ?_, fun l h ↦ ?_, fun m h ↦ ?_, fun m ↦ ?_⟩
    · fin_cases l <;> norm_num
    · fin_cases l <;> fin_cases h <;> simp <;> norm_num
    · fin_cases m <;> norm_num
    · fin_cases m <;> norm_num
  · refine ⟨fun _ _ ↦ le_rfl, fun l h ↦ ?_, fun m h ↦ ?_, fun m ↦ ?_⟩
    · fin_cases l <;> fin_cases h <;> simp <;> norm_num
    · fin_cases m <;> fin_cases h <;> simp ; norm_num
    · fin_cases m <;> simp

private lemma stochasticWitnessPrimalOfArrival_feasible_and_opt
    (lamHat : Fin 2 → Fin 2 → ℝ) (hnn : ∀ l h, 0 ≤ lamHat l h) :
    IsFluidPrimalFeasible
      (perturbedNetwork stochasticWitnessNet lamHat stochasticWitnessNet.meanReward)
      (stochasticWitnessPrimalOfArrival lamHat) ∧
    fluidDualObj
      (perturbedNetwork stochasticWitnessNet lamHat stochasticWitnessNet.meanReward)
      (stochasticWitnessDualOfArrival lamHat) =
    fluidObj
      (perturbedNetwork stochasticWitnessNet lamHat stochasticWitnessNet.meanReward)
      (stochasticWitnessPrimalOfArrival lamHat) := by
  set netHat := perturbedNetwork stochasticWitnessNet lamHat stochasticWitnessNet.meanReward
  rw [stochasticWitnessPrimalOfArrival_def, stochasticWitnessDualOfArrival_def]
  split_ifs with hle
  · have ha0 : 0 ≤ lamHat 0 0 := hnn 0 0
    have ha1 : 0 ≤ lamHat 0 1 := hnn 0 1
    rw [isFluidPrimalFeasible_def]
    refine ⟨⟨fun l h ↦ ?_, fun m t ht ↦ ?_⟩, ?_⟩
    · fin_cases l <;> fin_cases h <;> simp [netHat, hnn]
    · fin_cases m <;>
        (rcases t with _ | _ | _ | t <;> try omega) <;>
        rw [fluidIdleMass_def] <;>
        simp [netHat, Fin.sum_univ_two] <;>
        linarith
    · rw [fluidDualObj_def, fluidObj_def]
      simp only [fluidTerminalMass_eq_init_add_netFlow, netHat, Fin.sum_univ_two, Fin.isValue,
        perturbedNetwork_initMass, perturbedNetwork_arrivalRate, perturbedNetwork_meanReward,
        perturbedNetwork_omega, perturbedNetwork_termVal, perturbedNetwork_dest,
        perturbedNetwork_origin]
      simp
      ring
  · set a0 := lamHat 0 0
    set a1 := lamHat 0 1
    have ha0 : 0 ≤ a0 := hnn 0 0
    have ha1 : 0 ≤ a1 := hnn 0 1
    set u0 := min a0 (3 / 4 : ℝ)
    set u1 := min a1 (3 / 4 - u0)
    have hu0_nn : 0 ≤ u0 := le_min ha0 (by norm_num)
    have hu0_le_a0 : u0 ≤ a0 := min_le_left _ _
    have hu0_le_34 : u0 ≤ 3 / 4 := min_le_right _ _
    have hu1_nn : 0 ≤ u1 := le_min ha1 (by linarith)
    have hu1_le_a1 : u1 ≤ a1 := min_le_left _ _
    have hu1_le_rem : u1 ≤ 3 / 4 - u0 := min_le_right _ _
    have hsum_u : u0 + u1 = 3 / 4 := by
      rcases le_total a0 (3 / 4 : ℝ) with h0 | h0
      · have hu0_eq : u0 = a0 := min_eq_left h0
        have h1 : 3 / 4 - u0 ≤ a1 := by linarith
        have hu1_eq : u1 = 3 / 4 - u0 := min_eq_right h1
        linarith
      · have hu0_eq : u0 = 3 / 4 := min_eq_right h0
        have h1 : 3 / 4 - u0 ≤ a1 := by linarith
        have hu1_eq : u1 = 3 / 4 - u0 := min_eq_right h1
        linarith
    rw [isFluidPrimalFeasible_def]
    refine ⟨⟨fun l h ↦ ?_, fun m t ht ↦ ?_⟩, ?_⟩
    · rw [perturbedNetwork_arrivalRate]
      fin_cases l <;> fin_cases h
      · exact ⟨hu0_nn, hu0_le_a0⟩
      · exact ⟨hu1_nn, hu1_le_a1⟩
      · exact ⟨le_rfl, hnn 1 0⟩
      · exact ⟨le_rfl, hnn 1 1⟩
    · fin_cases m <;>
        (rcases t with _ | _ | _ | t <;> try omega) <;>
        rw [fluidIdleMass_def] <;>
        simp [netHat, Fin.sum_univ_two] <;>
        linarith
    · rw [fluidDualObj_def, fluidObj_def]
      simp only [fluidTerminalMass_eq_init_add_netFlow, netHat, Fin.sum_univ_two, Fin.isValue,
        perturbedNetwork_initMass, perturbedNetwork_arrivalRate, perturbedNetwork_meanReward,
        perturbedNetwork_omega, perturbedNetwork_termVal, perturbedNetwork_dest,
        perturbedNetwork_origin]
      simp
      linarith

private lemma measurable_stochasticWitnessDualOfArrival_loadDual
    {Ω_tr : Type*} (lamHat : Ω_tr → Fin 2 → Fin 2 → ℝ) [MeasurableSpace Ω_tr]
    (hlam : ∀ l h, Measurable fun ω ↦ lamHat ω l h) (l h : Fin 2) :
    Measurable fun ω ↦ (stochasticWitnessDualOfArrival (lamHat ω)).loadDual l h := by
  have hs : MeasurableSet {ω | lamHat ω 0 0 + lamHat ω 0 1 ≤ 3 / 4} :=
    measurableSet_Iic.preimage ((hlam 0 0).add (hlam 0 1))
  have hEq : (fun ω ↦ (stochasticWitnessDualOfArrival (lamHat ω)).loadDual l h) =
      fun ω ↦ if ω ∈ {ω | lamHat ω 0 0 + lamHat ω 0 1 ≤ 3 / 4} then
        stochasticWitnessDual.loadDual l h else 0 := by
    ext ω
    rw [stochasticWitnessDualOfArrival_def]
    by_cases hmem : lamHat ω 0 0 + lamHat ω 0 1 ≤ 3 / 4
    · simp [hmem]
    · simp [hmem]
  rw [hEq]
  exact Measurable.ite hs measurable_const measurable_const

private lemma measurable_aggValueToGo_stochasticWitness
    {Ω_tr : Type*} (lamHat : Ω_tr → Fin 2 → Fin 2 → ℝ) [MeasurableSpace Ω_tr]
    (hlam : ∀ l h, Measurable fun ω ↦ lamHat ω l h) (m : Fin 2) (t : ℕ) :
    Measurable fun ω ↦
      aggValueToGo 2 stochasticWitnessNet.omega stochasticWitnessNet.termVal
        (stochasticWitnessGridLoads (stochasticWitnessDualOfArrival (lamHat ω))) m t := by
  have hs : MeasurableSet {ω | lamHat ω 0 0 + lamHat ω 0 1 ≤ 3 / 4} :=
    measurableSet_Iic.preimage ((hlam 0 0).add (hlam 0 1))
  let d1 : FluidDualVars (Fin 2) (Fin 2) 2 := stochasticWitnessDual
  let d2 : FluidDualVars (Fin 2) (Fin 2) 2 :=
    { loadDual := fun _ _ ↦ 0
      pot := fun m' t' ↦ if m' = 0 then (if t' ≤ 1 then 6 else 4) else 1 }
  have hEq : (fun ω ↦
      aggValueToGo 2 stochasticWitnessNet.omega stochasticWitnessNet.termVal
        (stochasticWitnessGridLoads (stochasticWitnessDualOfArrival (lamHat ω))) m t) =
      fun ω ↦ if ω ∈ {ω | lamHat ω 0 0 + lamHat ω 0 1 ≤ 3 / 4} then
        aggValueToGo 2 stochasticWitnessNet.omega stochasticWitnessNet.termVal
          (stochasticWitnessGridLoads d1) m t
      else
        aggValueToGo 2 stochasticWitnessNet.omega stochasticWitnessNet.termVal
          (stochasticWitnessGridLoads d2) m t := by
    ext ω
    rw [stochasticWitnessDualOfArrival_def]
    by_cases hmem : lamHat ω 0 0 + lamHat ω 0 1 ≤ 3 / 4
    · simp [hmem, d1]
    · simp [hmem, d2]
  rw [hEq]
  exact Measurable.ite hs measurable_const measurable_const

/-! ### Main Non-Vacuous Stochastic Witness Theorem -/

/-- Concrete, non-vacuous stochastic witness for Theorem 2:
on the 2-market, 2-lane, 2-hour subcritical network `stochasticWitnessNet` (`V_f = 17 / 4 > 0`,
`zMin = 1 / 4`, `η = 2`), there exist probability spaces `(Ω_tr, μ_tr)` and `(Ω_ev, μ_ev)`
supporting independent unit-rate Poisson families `Y_tr`, `Y_ev`, canonical jump-time evaluation
streams `evalStream`, deterministic proportional initial fleet placement `initMarket`, optimal
training duals `d_tr`, and dual-netted grid loads `trainGridLoads` such that every hypothesis of
`subcritical_fluid_consistency_from_training_poisson` is satisfied and all five asymptotic
fluid-consistency conclusions hold with limit `V_f = 17 / 4 > 0`. -/
theorem subcritical_fluid_consistency_stochastic_witness :
    ∃ (Ω_tr Ω_ev : Type) (_ : MeasurableSpace Ω_tr) (_ : MeasurableSpace Ω_ev)
      (μ_tr : Measure Ω_tr) (μ_ev : Measure Ω_ev),
      IsProbabilityMeasure μ_tr ∧ IsProbabilityMeasure μ_ev ∧
      ∃ (Y_tr : Fin 2 → ℝ → Ω_tr → ℝ) (Y_ev : Fin 2 → ℝ → Ω_ev → ℝ)
        (initMarket : ∀ K : ℕ, Fin K → Fin 2)
        (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream (Fin 2) (Fin 2) 2 N)
        (rHat_tr : ℕ → Ω_tr → Fin 2 → Fin 2 → ℝ)
        (d_tr : ℕ → Ω_tr → FluidDualVars (Fin 2) (Fin 2) 2)
        (trainGridLoads : ℕ → Ω_tr → List (GridLoad (Fin 2)))
        (eps : ℕ → ℝ)
        (delta_tr delta_ev : ℕ → ℝ),
        let net := stochasticWitnessNet
        let u := stochasticWitnessPrimal
        let d := stochasticWitnessDual
        let zMin : ℝ := 1 / 4
        let eta : ℝ := 2
        let lamHat_tr : ℕ → Ω_tr → Fin 2 → Fin 2 → ℝ :=
          fun K ω_tr l h ↦ (d_tr K ω_tr).loadDual l h
        let What_tr : ℕ → Ω_tr → Fin 2 → ℕ → ℝ :=
          fun K ω_tr ↦ aggValueToGo 2 net.omega net.termVal (trainGridLoads K ω_tr)
        IsValidFluidNetwork net ∧
        IsFluidPrimalFeasible net u ∧
        IsFluidDualFeasible net d ∧
        SatisfiesFluidCompSlack net u d ∧
        IsSubcriticalFluid net u zMin ∧
        ThresholdSeparation net u d eta ∧
        0 < fluidObj net u ∧
        fluidObj net u = 17 / 4 ∧
        (∀ l : Fin 2, ProbabilityTheory.IsUnitPoissonProcess μ_tr (Y_tr l)) ∧
        (∀ l : Fin 2, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l)) ∧
        (∀ K : ℕ, ∀ᵐ ω_ev ∂μ_ev, ∀ l : Fin 2, ∀ t ∈ Set.Icc (0 : ℝ) (2 : ℝ),
          streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev) ∧
        (∀ K : ℕ, 0 ≤ delta_tr K) ∧
        Tendsto delta_tr Filter.atTop (𝓝 0) ∧
        (∀ K : ℕ, 0 ≤ delta_ev K) ∧
        Tendsto delta_ev Filter.atTop (𝓝 0) ∧
        (∀ K : ℕ, ∀ ω_tr : Ω_tr,
          IsFluidDualFeasible
            (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr)
              (rHat_tr K ω_tr))
            (d_tr K ω_tr)) ∧
        (∀ K : ℕ, ∀ ω_tr : Ω_tr, ∃ u_tr : Fin 2 → Fin 2 → ℝ,
          IsFluidPrimalFeasible
            (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr)
              (rHat_tr K ω_tr))
            u_tr ∧
          fluidDualObj
            (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr)
              (rHat_tr K ω_tr))
            (d_tr K ω_tr) =
          fluidObj
            (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr)
              (rHat_tr K ω_tr))
            u_tr) ∧
        (∀ K : ℕ, ∀ ω_tr : Ω_tr, ∀ l : Fin 2, ∀ h : Fin 2,
          |rHat_tr K ω_tr l h - net.meanReward l h| ≤ delta_tr K) ∧
        (∀ K : ℕ, ∀ ω_tr : Ω_tr, ∀ gl ∈ trainGridLoads K ω_tr,
          gl.depTime < 2 → 0 < gl.travelSteps →
          ∃ (l : Fin 2) (h : Fin 2) (r thetaHat : ℝ),
            net.origin l = gl.origin ∧ net.dest l = gl.dest ∧
            gl.netReward = r - loadDualRent r thetaHat ∧
            |thetaHat - fluidThreshold
              (perturbedNetwork net (fun l' h' ↦ empiricalArrivalMass net K Y_tr l' h' ω_tr)
                (rHat_tr K ω_tr)) (d_tr K ω_tr) l h| ≤ delta_tr K) ∧
        (∀ K : ℕ, ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
          |(evalStream K ω_ev).2.reward i -
            net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i)| ≤
            delta_ev K) ∧
        (∀ᶠ K : ℕ in Filter.atTop,
          3 * max (delta_ev K) (max (delta_tr K) (2 * (2 : ℝ) * delta_tr K)) ≤ eps K) ∧
        (∀ᶠ K : ℕ in Filter.atTop,
          2 * max (delta_ev K) (max (delta_tr K) (2 * (2 : ℝ) * delta_tr K)) + eps K < eta) ∧
        (∀ᶠ K : ℕ in Filter.atTop,
          (∑ m : Fin 2, |(initCount (initMarket K) m : ℝ) - (K : ℝ) * net.initMass m|) ≤ 4) ∧
        (∀ ε > 0, ∀ᶠ K : ℕ in Filter.atTop,
          (K : ℝ) * fluidObj net u - ε * (K : ℝ) ≤
            expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat_tr What_tr eps K) ∧
        (∀ ε > 0, ∀ᶠ K : ℕ in Filter.atTop,
          expectedOptValue net μ_ev initMarket evalStream K ≤
            (K : ℝ) * fluidObj net u + ε * (K : ℝ)) ∧
        Tendsto (fun K : ℕ ↦
          expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat_tr What_tr eps K /
            (K : ℝ))
          Filter.atTop (𝓝 (fluidObj net u)) ∧
        Tendsto (fun K : ℕ ↦
          expectedOptValue net μ_ev initMarket evalStream K / (K : ℝ))
          Filter.atTop (𝓝 (fluidObj net u)) ∧
        Tendsto (fun K : ℕ ↦
          expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat_tr What_tr eps K /
            expectedOptValue net μ_ev initMarket evalStream K)
          Filter.atTop (𝓝 1) := by
  obtain ⟨Ω_tr, m_tr, μ_tr, Y_tr, hY_tr_fam⟩ :=
    ProbabilityTheory.exists_indepUnitPoissonFamily (Fin 2)
  obtain ⟨Ω_ev, m_ev, μ_ev, Y_ev, hY_ev_fam⟩ :=
    ProbabilityTheory.exists_indepUnitPoissonFamily (Fin 2)
  have hY_tr : ∀ l : Fin 2, ProbabilityTheory.IsUnitPoissonProcess μ_tr (Y_tr l) :=
    (ProbabilityTheory.isIndepUnitPoissonFamily_iff.mp hY_tr_fam).2
  have hY_ev : ∀ l : Fin 2, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l) :=
    (ProbabilityTheory.isIndepUnitPoissonFamily_iff.mp hY_ev_fam).2
  have hProb_tr : IsProbabilityMeasure μ_tr := (hY_tr 0).isProbabilityMeasure
  have hProb_ev : IsProbabilityMeasure μ_ev := (hY_ev 0).isProbabilityMeasure
  let net := stochasticWitnessNet
  let u := stochasticWitnessPrimal
  let d := stochasticWitnessDual
  have hvalid : IsValidFluidNetwork net := isValidFluidNetwork_stochasticWitnessNet
  have hvalid' := (isValidFluidNetwork_def net).1 hvalid
  obtain ⟨hu, hsub⟩ := isSubcriticalFluid_stochasticWitness
  obtain ⟨hd, hcs, hsep, hobj_eq⟩ := stochasticWitness_optimal_and_separated
  have hpos : ∀ l : Fin 2, ∀ h : Fin 2, 0 < net.arrivalRate l h := fun _ _ ↦ by
    norm_num [net]
  have hobj_pos : 0 < fluidObj net u := by rw [hobj_eq]; norm_num
  let initMarket : ∀ K : ℕ, Fin K → Fin 2 :=
    proportionalInitMarket net.initMass hvalid'.2.2.2.1 hvalid'.2.2.2.2
  let evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream (Fin 2) (Fin 2) 2 N :=
    fun K ω_ev ↦ poissonArrivalStream net K Y_ev net.meanReward ω_ev
  let rHat_tr : ℕ → Ω_tr → Fin 2 → Fin 2 → ℝ := fun _ _ ↦ net.meanReward
  let d_tr : ℕ → Ω_tr → FluidDualVars (Fin 2) (Fin 2) 2 := fun K ω_tr ↦
    stochasticWitnessDualOfArrival (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr)
  let trainGridLoads : ℕ → Ω_tr → List (GridLoad (Fin 2)) :=
    fun K ω_tr ↦ stochasticWitnessGridLoads (d_tr K ω_tr)
  let eps : ℕ → ℝ := fun _ ↦ 1 / 2
  let delta_tr : ℕ → ℝ := fun _ ↦ 0
  let delta_ev : ℕ → ℝ := fun _ ↦ 0
  have hstream : ∀ K : ℕ, ∀ᵐ ω_ev ∂μ_ev, ∀ l : Fin 2, ∀ t ∈ Set.Icc (0 : ℝ) (2 : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev :=
    fun K ↦ ae_streamLaneArrivals_poissonArrivalStream net K Y_ev net.meanReward hY_ev_fam
      hvalid'.2.2.1
  have hdelta_tr_nn : ∀ᶠ K : ℕ in Filter.atTop, 0 ≤ delta_tr K :=
    Filter.Eventually.of_forall fun _ ↦ le_rfl
  have hdelta_tr_tend : Tendsto delta_tr Filter.atTop (𝓝 0) := tendsto_const_nhds
  have hdelta_ev_nn : ∀ᶠ K : ℕ in Filter.atTop, 0 ≤ delta_ev K :=
    Filter.Eventually.of_forall fun _ ↦ le_rfl
  have hdelta_ev_tend : Tendsto delta_ev Filter.atTop (𝓝 0) := tendsto_const_nhds
  have hrHat_tr : ∀ K : ℕ, ∀ ω_tr : Ω_tr, ∀ l : Fin 2, ∀ h : Fin 2,
      |rHat_tr K ω_tr l h - net.meanReward l h| ≤ delta_tr K := by
    intro K ω_tr l h
    simp [rHat_tr, delta_tr]
  have hemp_nn : ∀ (K : ℕ) (ω_tr : Ω_tr) (l h : Fin 2),
      0 ≤ empiricalArrivalMass net K Y_tr l h ω_tr := by
    intro K ω_tr l h
    rw [empiricalArrivalMass_apply]
    exact div_nonneg (nonneg_cellArrivalCount net K Y_tr l h (hY_tr l) (hvalid'.2.2.1 l) ω_tr)
      (Nat.cast_nonneg K)
  have hd_tr_feas : ∀ K : ℕ, ∀ ω_tr : Ω_tr,
      IsFluidDualFeasible
        (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr) (rHat_tr K ω_tr))
        (d_tr K ω_tr) :=
    fun K ω_tr ↦ isFluidDualFeasible_stochasticWitnessDualOfArrival _
  have hd_tr_opt : ∀ K : ℕ, ∀ ω_tr : Ω_tr, ∃ u_tr : Fin 2 → Fin 2 → ℝ,
      IsFluidPrimalFeasible
        (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr) (rHat_tr K ω_tr))
        u_tr ∧
      fluidDualObj
        (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr) (rHat_tr K ω_tr))
        (d_tr K ω_tr) =
      fluidObj
        (perturbedNetwork net (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr) (rHat_tr K ω_tr))
        u_tr :=
    fun K ω_tr ↦ ⟨stochasticWitnessPrimalOfArrival
      (fun l h ↦ empiricalArrivalMass net K Y_tr l h ω_tr),
      stochasticWitnessPrimalOfArrival_feasible_and_opt _ (hemp_nn K ω_tr)⟩
  have hloads : ∀ K : ℕ, ∀ ω_tr : Ω_tr, ∀ gl ∈ trainGridLoads K ω_tr,
      gl.depTime < 2 → 0 < gl.travelSteps →
      ∃ (l : Fin 2) (h : Fin 2) (r thetaHat : ℝ),
        net.origin l = gl.origin ∧ net.dest l = gl.dest ∧
        gl.netReward = r - loadDualRent r thetaHat ∧
        |thetaHat - fluidThreshold
          (perturbedNetwork net (fun l' h' ↦ empiricalArrivalMass net K Y_tr l' h' ω_tr)
            (rHat_tr K ω_tr)) (d_tr K ω_tr) l h| ≤ delta_tr K := by
    intro K ω_tr gl hgl _ _
    have hthresh_eq : ∀ (lamHat rHat : Fin 2 → Fin 2 → ℝ) (d' : FluidDualVars (Fin 2) (Fin 2) 2)
        (l h : Fin 2),
        fluidThreshold (perturbedNetwork net lamHat rHat) d' l h = fluidThreshold net d' l h := by
      intro lamHat rHat d' l h
      rw [fluidThreshold_def, fluidThreshold_def, perturbedNetwork_origin, perturbedNetwork_dest]
      congr 1
      rw [fluidPotExt_def, fluidPotExt_def, perturbedNetwork_occTime, perturbedNetwork_omega,
        perturbedNetwork_termVal]
    simp only [trainGridLoads, stochasticWitnessGridLoads_def, List.mem_cons,
      List.not_mem_nil, or_false] at hgl
    rcases hgl with rfl | rfl | rfl | rfl
    · refine ⟨0, 0, 5, fluidThreshold net (d_tr K ω_tr) 0 0, rfl, rfl, rfl, ?_⟩
      rw [hthresh_eq]; simp [delta_tr]
    · refine ⟨0, 1, 5, fluidThreshold net (d_tr K ω_tr) 0 1, rfl, rfl, rfl, ?_⟩
      rw [hthresh_eq]; simp [delta_tr]
    · refine ⟨1, 0, -6, fluidThreshold net (d_tr K ω_tr) 1 0, rfl, rfl, rfl, ?_⟩
      rw [hthresh_eq]; simp [delta_tr]
    · refine ⟨1, 1, -6, fluidThreshold net (d_tr K ω_tr) 1 1, rfl, rfl, rfl, ?_⟩
      rw [hthresh_eq]; simp [delta_tr]
  have hrew_ev : ∀ K : ℕ, ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i -
        net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i)| ≤
        delta_ev K := by
    intro K ω_ev i
    dsimp only [evalStream]
    rw [poissonArrivalStream_reward_eq]
    simp [delta_ev]
  have heps_low : ∀ᶠ K : ℕ in Filter.atTop,
      3 * max (delta_ev K) (max (delta_tr K) (2 * (2 : ℝ) * delta_tr K)) ≤ eps K :=
    Filter.Eventually.of_forall fun _ ↦ by norm_num [delta_ev, delta_tr, eps]
  have heps_high : ∀ᶠ K : ℕ in Filter.atTop,
      2 * max (delta_ev K) (max (delta_tr K) (2 * (2 : ℝ) * delta_tr K)) + eps K < 2 :=
    Filter.Eventually.of_forall fun _ ↦ by norm_num [delta_ev, delta_tr, eps]
  have hinit : ∀ᶠ K : ℕ in Filter.atTop,
      (∑ m : Fin 2, |(initCount (initMarket K) m : ℝ) - (K : ℝ) * net.initMass m|) ≤ 4 :=
    Filter.Eventually.of_forall fun K ↦ by
      dsimp only [initMarket]
      have hbd := sum_abs_initCount_sub_le net.initMass hvalid'.2.2.2.1 hvalid'.2.2.2.2 K
      have hcard : (2 : ℝ) * ((Fintype.card (Fin 2) : ℕ) : ℝ) = 4 := by norm_num
      exact le_trans hbd hcard.le
  have hmeas_opt :
      ∀ K : ℕ, AEStronglyMeasurable (evalOptValue net initMarket evalStream K) μ_ev := by
    intro K
    rw [evalOptValue_def]
    dsimp only [evalStream]
    exact aestronglyMeasurable_optimalJointValue_poissonArrivalStream net K Y_ev (initMarket K)
      net.meanReward hY_ev_fam hvalid'.2.2.1
  have hemp_meas : ∀ (K : ℕ) (l h : Fin 2),
      Measurable fun ω_tr ↦ empiricalArrivalMass net K Y_tr l h ω_tr := by
    intro K l h
    have hEq : (fun ω_tr ↦ empiricalArrivalMass net K Y_tr l h ω_tr) =
        fun ω_tr ↦ (Y_tr l ((K : ℝ) * fluidCumArrival net l ((h.val + 1 : ℕ) : ℝ)) ω_tr -
          Y_tr l ((K : ℝ) * fluidCumArrival net l (h.val : ℝ)) ω_tr) / (K : ℝ) := by
      ext ω_tr
      rw [empiricalArrivalMass_apply, cellArrivalCount_apply, laneCount_apply, laneCount_apply]
    rw [hEq]
    have hm1 := (hY_tr l).isLevyProcess.measurable_eval
      (mul_nonneg (Nat.cast_nonneg K)
        (fluidCumArrival_nonneg net l (hvalid'.2.2.1 l) ((h.val + 1 : ℕ) : ℝ)))
    have hm2 := (hY_tr l).isLevyProcess.measurable_eval
      (mul_nonneg (Nat.cast_nonneg K)
        (fluidCumArrival_nonneg net l (hvalid'.2.2.1 l) (h.val : ℝ)))
    exact (hm1.sub hm2).div_const _
  have hmeas_pol : ∀ K : ℕ, AEStronglyMeasurable
      (policyValue net initMarket evalStream (fun K ω_tr l h ↦ (d_tr K ω_tr).loadDual l h)
        (fun K ω_tr ↦ aggValueToGo 2 net.omega net.termVal (trainGridLoads K ω_tr)) eps K)
      (μ_tr.prod μ_ev) := by
    intro K
    rw [policyValue_def]
    dsimp only [evalStream]
    refine aestronglyMeasurable_policyValue_poissonArrivalStream (μ_tr := μ_tr) net K Y_ev
      (initMarket K) net.meanReward (fun ω_tr l h ↦ (d_tr K ω_tr).loadDual l h)
      (fun ω_tr ↦ aggValueToGo 2 net.omega net.termVal (trainGridLoads K ω_tr)) (eps K)
      hY_ev_fam hvalid'.2.2.1 ?_ ?_
    · intro l h
      exact measurable_stochasticWitnessDualOfArrival_loadDual
        (fun ω_tr l' h' ↦ empiricalArrivalMass net K Y_tr l' h' ω_tr)
        (fun l' h' ↦ hemp_meas K l' h') l h
    · intro m t
      exact measurable_aggValueToGo_stochasticWitness
        (fun ω_tr l' h' ↦ empiricalArrivalMass net K Y_tr l' h' ω_tr)
        (fun l' h' ↦ hemp_meas K l' h') m t
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := subcritical_fluid_consistency_from_training_poisson
    net Y_tr Y_ev initMarket evalStream rHat_tr d_tr trainGridLoads eps
    hvalid hu hd hcs hsub hsep hpos hobj_pos hY_tr hY_ev hstream
    hdelta_tr_nn hdelta_tr_tend hdelta_ev_nn hdelta_ev_tend
    hrHat_tr hd_tr_feas hd_tr_opt hloads hrew_ev heps_low heps_high hinit hmeas_opt hmeas_pol
  exact ⟨Ω_tr, Ω_ev, m_tr, m_ev, μ_tr, μ_ev, hProb_tr, hProb_ev,
    Y_tr, Y_ev, initMarket, evalStream, rHat_tr, d_tr, trainGridLoads, eps, delta_tr, delta_ev,
    hvalid, hu, hd, hcs, hsub, hsep, hobj_pos, hobj_eq,
    hY_tr, hY_ev, hstream, (fun _ ↦ le_rfl), hdelta_tr_tend, (fun _ ↦ le_rfl), hdelta_ev_tend,
    hd_tr_feas, hd_tr_opt, hrHat_tr, hloads, hrew_ev, heps_low, heps_high, hinit,
    hc1, hc2, hc3, hc4, hc5⟩

/-! ### Concrete Non-Degenerate Witness for Lemma 3(c) (Arc-Flow vs. Chain-Packing LP) -/

/-- Initial truck states for the concrete `K = 2`, `N = 2`, `M = Fin 2` Lemma 3(c) witness:
truck `0` starts at market `0` and truck `1` starts at market `1`, both available at `t = 0`
with full HOS clocks `(11, 14)`. -/
@[expose]
def arcFlowWitnessInitState : Fin 2 → ResourceState (Fin 2) :=
  fun k ↦ ⟨k, 0, 11, 14⟩

theorem arcFlowWitnessInitState_def :
    arcFlowWitnessInitState = fun k ↦ ⟨k, 0, 11, 14⟩ := rfl

@[simp] theorem arcFlowWitnessInitState_apply (k : Fin 2) :
    arcFlowWitnessInitState k = ⟨k, 0, 11, 14⟩ := rfl

/-- Two-load arrival sequence for the Lemma 3(c) witness forming a feasible 2-load chain `0 → 1`:
- Load `0`: `0 → 1` at `t = 0`, `travelTime = 1`, `baseReward = 3`, zero HOS clock depletion.
- Load `1`: `1 → 0` at `t = 1`, `travelTime = 1`, `baseReward = 4`, zero HOS clock depletion. -/
@[expose]
def arcFlowWitnessLoads : Fin 2 → LoadTender (Fin 2) :=
  fun i ↦ if i = 0 then ⟨0, 0, 1, 0, 1, 0, 0, 3⟩ else ⟨1, 1, 0, 1, 1, 0, 0, 4⟩

theorem arcFlowWitnessLoads_def :
    arcFlowWitnessLoads =
      fun i ↦ if i = 0 then ⟨0, 0, 1, 0, 1, 0, 0, 3⟩ else ⟨1, 1, 0, 1, 1, 0, 0, 4⟩ := rfl

@[simp] theorem arcFlowWitnessLoads_zero :
    arcFlowWitnessLoads 0 = ⟨0, 0, 1, 0, 1, 0, 0, 3⟩ := rfl

@[simp] theorem arcFlowWitnessLoads_one :
    arcFlowWitnessLoads 1 = ⟨1, 1, 0, 1, 1, 0, 0, 4⟩ := rfl

/-- Concrete `K = 2`, `N = 2`, `M = Fin 2` clock-renewing `FleetScenario.ofClockModel` witness
with `ω = 1` and terminal market values `V(0) = 2`, `V(1) = 1`. -/
@[expose]
def arcFlowWitnessScenario : FleetScenario (Fin 2) 2 2 :=
  FleetScenario.ofClockModel arcFlowWitnessInitState arcFlowWitnessLoads (fun _ ↦ 0)
    (fun _ l ↦ l.baseReward) 1 (fun m ↦ if m = 0 then 2 else 1)

theorem arcFlowWitnessScenario_def :
    arcFlowWitnessScenario =
      FleetScenario.ofClockModel arcFlowWitnessInitState arcFlowWitnessLoads (fun _ ↦ 0)
        (fun _ l ↦ l.baseReward) 1 (fun m ↦ if m = 0 then 2 else 1) := rfl

/-- Nontrivial multi-resource arc flow on `arcFlowWitnessScenario`: truck `0` executes the 2-load
chain `0 → 1` (`start 0 = step 0 1 = finish 1 = 1`) and truck `1` idles, achieving value `10`. -/
@[expose]
def arcFlowWitnessFlow : Fin 2 → UnitResourceFlow 2 :=
  fun k ↦ if k = 0 then chainToFlow (fun _ ↦ true) else chainToFlow (fun _ ↦ false)

theorem arcFlowWitnessFlow_def :
    arcFlowWitnessFlow =
      fun k ↦ if k = 0 then chainToFlow (fun _ ↦ true) else chainToFlow (fun _ ↦ false) := rfl

/-- Optimal nonnegative load dual vector `λ* = (2, 5)` for `arcFlowWitnessScenario`, achieving
`arcFlowDualBound = lagrangianBound = 10`. -/
@[expose]
def arcFlowWitnessDual : Fin 2 → ℝ := fun t ↦ if t = 0 then 2 else 5

theorem arcFlowWitnessDual_def :
    arcFlowWitnessDual = fun t ↦ if t = 0 then 2 else 5 := rfl

private lemma arcFlowWitness_clocks (k : Fin 2) (a : Fin 2 → Bool) (s : Fin 3) :
    (resourceTrajectory arcFlowWitnessScenario k a s).driveClock = 11 ∧
      (resourceTrajectory arcFlowWitnessScenario k a s).dutyClock = 14 := by
  have hidle : ∀ x l, arcFlowWitnessScenario.idleStep x l = x := fun x l ↦ by
    simp [arcFlowWitnessScenario_def]
  induction s using Fin.induction with
  | zero => simp [arcFlowWitnessScenario_def]
  | succ i ih =>
    rw [resourceTrajectory_succ]
    split_ifs
    · have hreq : (arcFlowWitnessLoads i).driveRequired = 0 ∧
          (arcFlowWitnessLoads i).dutyRequired = 0 := by
        fin_cases i <;> exact ⟨rfl, rfl⟩
      have ih1 := ih.1
      have ih2 := ih.2
      simp only [arcFlowWitnessScenario_def] at ih1 ih2
      have hdrive : (arcFlowWitnessScenario.serviceStep
          (resourceTrajectory arcFlowWitnessScenario k a i.castSucc)
          (arcFlowWitnessScenario.loads i)).driveClock = 11 := by
        simp only [arcFlowWitnessScenario_def, FleetScenario.ofClockModel_serviceStep,
          FleetScenario.ofClockModel_loads, relocateState_driveClock]
        rw [hreq.1, ih1]; norm_num
      have hduty : (arcFlowWitnessScenario.serviceStep
          (resourceTrajectory arcFlowWitnessScenario k a i.castSucc)
          (arcFlowWitnessScenario.loads i)).dutyClock = 14 := by
        simp only [arcFlowWitnessScenario_def, FleetScenario.ofClockModel_serviceStep,
          FleetScenario.ofClockModel_loads, relocateState_dutyClock]
        rw [hreq.2, ih2]; norm_num
      exact ⟨hdrive, hduty⟩
    · rw [hidle]
      exact ih

private lemma isClockRenewingScenario_arcFlowWitness :
    IsClockRenewingScenario arcFlowWitnessScenario := by
  rw [isClockRenewingScenario_def]
  refine ⟨fun x l ↦ by simp [arcFlowWitnessScenario_def],
    fun x l ↦ by simp [arcFlowWitnessScenario_def, relocateState_market],
    fun x l ↦ by simp [arcFlowWitnessScenario_def, relocateState_nextAvail], fun k a s i ↦ ?_,
    fun x y i ↦ by simp [arcFlowWitnessScenario_def]⟩
  obtain ⟨hd, hdu⟩ := arcFlowWitness_clocks k a s
  simp only [arcFlowWitnessScenario_def] at hd hdu
  simp only [arcFlowWitnessScenario_def, FleetScenario.ofClockModel_feasible,
    FleetScenario.ofClockModel_loads, isStateFeasible_iff]
  fin_cases i
  · simp [arcFlowWitnessLoads, hd, hdu]
  · simp [arcFlowWitnessLoads, hd, hdu]

private lemma isFeasibleResourcePlan_arcFlowWitness_chain :
    IsFeasibleResourcePlan arcFlowWitnessScenario 0 (fun _ ↦ true) := by
  rw [isFeasibleResourcePlan_iff]
  intro t _
  fin_cases t
  · simp [arcFlowWitnessScenario_def, isStateFeasible_iff]
  · change arcFlowWitnessScenario.feasible
      (resourceTrajectory arcFlowWitnessScenario 0 (fun _ ↦ true) (Fin.succ 0))
      (arcFlowWitnessScenario.loads 1)
    rw [resourceTrajectory_succ]
    simp [arcFlowWitnessScenario_def, isStateFeasible_iff, relocateState_market,
      relocateState_nextAvail, relocateState_driveClock, relocateState_dutyClock]

private lemma arcFlowWitness_traj_last (k : Fin 2) (a : Fin 2 → Bool) :
    resourceTrajectory arcFlowWitnessScenario k a (Fin.last 2) =
      let x1 := if a 0 = true then
          arcFlowWitnessScenario.serviceStep (arcFlowWitnessScenario.initState k)
            (arcFlowWitnessScenario.loads 0)
        else
          arcFlowWitnessScenario.idleStep (arcFlowWitnessScenario.initState k)
            (arcFlowWitnessScenario.loads 0)
      if a 1 = true then
        arcFlowWitnessScenario.serviceStep x1 (arcFlowWitnessScenario.loads 1)
      else
        arcFlowWitnessScenario.idleStep x1 (arcFlowWitnessScenario.loads 1) := by
  have hlast : (Fin.last 2 : Fin 3) = Fin.succ (1 : Fin 2) := rfl
  have h1 : ((1 : Fin 2).castSucc : Fin 3) = Fin.succ (0 : Fin 2) := rfl
  have h0 : ((0 : Fin 2).castSucc : Fin 3) = 0 := rfl
  rw [hlast, resourceTrajectory_succ, h1, resourceTrajectory_succ, h0, resourceTrajectory_zero]

private lemma arcFlowWitness_subproblem_zero :
    subproblemOptimalValue arcFlowWitnessScenario 0 arcFlowWitnessDual = 2 := by
  refine le_antisymm ?_ ?_
  · rw [subproblemOptimalValue_def]
    refine Finset.sup'_le _ _ fun a ha ↦ ?_
    have hfeas := (mem_feasibleResourcePlans_iff arcFlowWitnessScenario 0 a).mp ha
    rw [dualResourcePlanValue_eq_sub_sum, resourcePlanReward_def, Fin.sum_univ_two,
      Fin.sum_univ_two, arcFlowWitness_traj_last]
    cases h0 : a 0 <;> cases h1 : a 1
    · simp [arcFlowWitnessScenario_def]
    · exfalso
      have hf1 := (isFeasibleResourcePlan_iff _ _ _).mp hfeas 1 h1
      have h1_eq : (1 : Fin 2).castSucc = Fin.succ (0 : Fin 2) := rfl
      have h0_eq : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
      rw [h1_eq, resourceTrajectory_succ, h0_eq, resourceTrajectory_zero, h0] at hf1
      simp [arcFlowWitnessScenario_def, isStateFeasible_iff] at hf1
    · simp [arcFlowWitnessScenario_def, arcFlowWitnessDual_def]; norm_num
    · simp [arcFlowWitnessScenario_def, arcFlowWitnessDual_def]; norm_num
  · have hle := dualResourcePlanValue_le_subproblemOptimalValue
      (isFeasibleResourcePlan_false arcFlowWitnessScenario 0) arcFlowWitnessDual
    have hval : dualResourcePlanValue arcFlowWitnessScenario 0 arcFlowWitnessDual
        (fun _ ↦ false) = 2 := by
      rw [dualResourcePlanValue_eq_sub_sum, resourcePlanReward_def, Fin.sum_univ_two,
        Fin.sum_univ_two, arcFlowWitness_traj_last]
      simp [arcFlowWitnessScenario_def]
    linarith

private lemma arcFlowWitness_subproblem_one :
    subproblemOptimalValue arcFlowWitnessScenario 1 arcFlowWitnessDual = 1 := by
  refine le_antisymm ?_ ?_
  · rw [subproblemOptimalValue_def]
    refine Finset.sup'_le _ _ fun a ha ↦ ?_
    have hfeas := (mem_feasibleResourcePlans_iff arcFlowWitnessScenario 1 a).mp ha
    rw [dualResourcePlanValue_eq_sub_sum, resourcePlanReward_def, Fin.sum_univ_two,
      Fin.sum_univ_two, arcFlowWitness_traj_last]
    cases h0 : a 0 <;> cases h1 : a 1
    · simp [arcFlowWitnessScenario_def]
    · simp [arcFlowWitnessScenario_def, arcFlowWitnessDual_def]; norm_num
    · exfalso
      have hf0 := (isFeasibleResourcePlan_iff _ _ _).mp hfeas 0 h0
      rw [show (0 : Fin 2).castSucc = 0 from rfl, resourceTrajectory_zero] at hf0
      simp [arcFlowWitnessScenario_def, isStateFeasible_iff] at hf0
    · exfalso
      have hf0 := (isFeasibleResourcePlan_iff _ _ _).mp hfeas 0 h0
      rw [show (0 : Fin 2).castSucc = 0 from rfl, resourceTrajectory_zero] at hf0
      simp [arcFlowWitnessScenario_def, isStateFeasible_iff] at hf0
  · have hle := dualResourcePlanValue_le_subproblemOptimalValue
      (isFeasibleResourcePlan_false arcFlowWitnessScenario 1) arcFlowWitnessDual
    have hval : dualResourcePlanValue arcFlowWitnessScenario 1 arcFlowWitnessDual
        (fun _ ↦ false) = 1 := by
      rw [dualResourcePlanValue_eq_sub_sum, resourcePlanReward_def, Fin.sum_univ_two,
        Fin.sum_univ_two, arcFlowWitness_traj_last]
      simp [arcFlowWitnessScenario_def]
    linarith

/-- Unconditional, non-degenerate witness for Lemma 3(c) on the concrete
`K = 2`, `N = 2`, `M = Fin 2` scenario `arcFlowWitnessScenario` (`FleetScenario.ofClockModel`):
demonstrates `IsClockRenewingScenario`, a feasible 2-load chain `0 → 1`, a nontrivial nonzero
multi-resource dispatch flow `F` (`multiFlowObj = 10 > 0`), optimal nonnegative dual `λ* = (2, 5)`,
and concrete instantiations of `arcFlow_sup_eq_chainPacking_sup`,
`arcFlowDualBound_eq_lagrangianBound`, and `isOptimalDual_arcFlow_iff_lagrangian`. -/
theorem arcFlow_chainPacking_witness :
    let sc := arcFlowWitnessScenario
    let F := arcFlowWitnessFlow
    let lamStar := arcFlowWitnessDual
    let aChain : Fin 2 → Bool := fun _ ↦ true
    IsClockRenewingScenario sc ∧
    CanStartEdge sc 0 0 ∧ CanStepEdge sc 0 1 ∧
    IsFeasibleResourcePlan sc 0 aChain ∧
    IsMultiResourceFlow sc F ∧
    (F 0).start 0 = 1 ∧ (F 0).step 0 1 = 1 ∧ (F 0).finish 1 = 1 ∧
    multiFlowObj sc F = 10 ∧ 0 < multiFlowObj sc F ∧
    {v : ℝ | ∃ G, IsMultiResourceFlow sc G ∧ multiFlowObj sc G = v} =
      {v : ℝ | ∃ x, IsFeasibleChainPacking sc x ∧ chainPackingObj sc x = v} ∧
    sSup {v : ℝ | ∃ G, IsMultiResourceFlow sc G ∧ multiFlowObj sc G = v} =
      sSup {v : ℝ | ∃ x, IsFeasibleChainPacking sc x ∧ chainPackingObj sc x = v} ∧
    sSup {v : ℝ | ∃ G, IsMultiResourceFlow sc G ∧ multiFlowObj sc G = v} =
      sInf {v : ℝ | ∃ lam : Fin 2 → ℝ, (∀ t, 0 ≤ lam t) ∧ lagrangianBound sc lam = v} ∧
    sSup {v : ℝ | ∃ G, IsMultiResourceFlow sc G ∧ multiFlowObj sc G = v} = 10 ∧
    (∀ lam : Fin 2 → ℝ, arcFlowDualBound sc lam = lagrangianBound sc lam) ∧
    (∀ t : Fin 2, 0 ≤ lamStar t) ∧
    arcFlowDualBound sc lamStar = 10 ∧
    (∀ lam : Fin 2 → ℝ, (∀ t : Fin 2, 0 ≤ lam t) →
      arcFlowDualBound sc lamStar ≤ arcFlowDualBound sc lam) ∧
    (∀ lam : Fin 2 → ℝ, (∀ t : Fin 2, 0 ≤ lam t) →
      lagrangianBound sc lamStar ≤ lagrangianBound sc lam) := by
  dsimp only
  set sc := arcFlowWitnessScenario
  set F := arcFlowWitnessFlow
  set lamStar := arcFlowWitnessDual
  have hcr : IsClockRenewingScenario sc := isClockRenewingScenario_arcFlowWitness
  have hstart : CanStartEdge sc 0 0 := by
    rw [canStartEdge_iff]; simp [sc, arcFlowWitnessScenario_def]
  have hstep : CanStepEdge sc 0 1 := by
    rw [canStepEdge_iff]; refine ⟨by decide, ?_, ?_⟩ <;> simp [sc, arcFlowWitnessScenario_def]
  have hchain : IsFeasibleResourcePlan sc 0 (fun _ ↦ true) :=
    isFeasibleResourcePlan_arcFlowWitness_chain
  obtain ⟨hf0, huse0, hrew0⟩ := isUnitResourceFlow_chainToFlow hcr 0 hchain
  obtain ⟨hf1, huse1, hrew1⟩ :=
    isUnitResourceFlow_chainToFlow hcr 1 (isFeasibleResourcePlan_false sc 1)
  have hF_feas : IsMultiResourceFlow sc F := by
    rw [isMultiResourceFlow_iff]
    refine ⟨fun k ↦ ?_, fun t ↦ ?_⟩
    · fin_cases k
      · simpa [F, arcFlowWitnessFlow_def] using hf0
      · simpa [F, arcFlowWitnessFlow_def] using hf1
    · rw [Fin.sum_univ_two]
      simp [F, arcFlowWitnessFlow_def, huse0 t, huse1 t]
  have hF0_start : (F 0).start 0 = 1 := by
    simp [F, arcFlowWitnessFlow_def, chainToFlow_start]
  have hF0_step : (F 0).step 0 1 = 1 := by
    have hlt : (0 : Fin 2) < 1 := by decide
    simp [F, arcFlowWitnessFlow_def, chainToFlow_step, hlt]
  have hF0_fin : (F 0).finish 1 = 1 := by
    simp [F, arcFlowWitnessFlow_def, chainToFlow_finish]
  have hF_obj : multiFlowObj sc F = 10 := by
    rw [multiFlowObj_def, Fin.sum_univ_two]
    simp only [F, arcFlowWitnessFlow_def, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, hrew0, hrew1, resourcePlanReward_def, Fin.sum_univ_two]
    rw [show sc = arcFlowWitnessScenario from rfl, arcFlowWitness_traj_last,
      arcFlowWitness_traj_last]
    simp [arcFlowWitnessScenario_def]
    norm_num
  obtain ⟨hset_eq, hsup_eq, hinf_eq⟩ := arcFlow_sup_eq_chainPacking_sup hcr
  have hdual_eq : ∀ lam : Fin 2 → ℝ, arcFlowDualBound sc lam = lagrangianBound sc lam :=
    arcFlowDualBound_eq_lagrangianBound hcr
  have hlam_nn : ∀ t : Fin 2, 0 ≤ lamStar t := fun t ↦ by
    fin_cases t <;> simp [lamStar, arcFlowWitnessDual_def]
  have hL_val : lagrangianBound sc lamStar = 10 := by
    rw [lagrangianBound_def, Fin.sum_univ_two, Fin.sum_univ_two,
      arcFlowWitness_subproblem_zero, arcFlowWitness_subproblem_one]
    simp [lamStar, arcFlowWitnessDual_def]
    norm_num
  have hA_val : arcFlowDualBound sc lamStar = 10 := by rw [hdual_eq lamStar, hL_val]
  have hx_ex : ∃ x, IsFeasibleChainPacking sc x ∧ chainPackingObj sc x = 10 := by
    have hmem : (10 : ℝ) ∈ {v : ℝ | ∃ G, IsMultiResourceFlow sc G ∧ multiFlowObj sc G = v} :=
      ⟨F, hF_feas, hF_obj⟩
    rwa [hset_eq] at hmem
  obtain ⟨xStar, hxStar, hxStar_val⟩ := hx_ex
  have hL_opt : ∀ lam : Fin 2 → ℝ, (∀ t : Fin 2, 0 ≤ lam t) →
      lagrangianBound sc lamStar ≤ lagrangianBound sc lam := fun lam hlam ↦ by
    rw [hL_val, ← hxStar_val]
    exact chainPackingObj_le_lagrangianBound hxStar hlam
  have hA_opt : ∀ lam : Fin 2 → ℝ, (∀ t : Fin 2, 0 ≤ lam t) →
      arcFlowDualBound sc lamStar ≤ arcFlowDualBound sc lam :=
    ((isOptimalDual_arcFlow_iff_lagrangian hcr lamStar).mpr ⟨hlam_nn, hL_opt⟩).2
  have hsup_val : sSup {v : ℝ | ∃ G, IsMultiResourceFlow sc G ∧ multiFlowObj sc G = v} = 10 := by
    rw [hinf_eq]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨10, fun w ⟨lam, hlam, hw⟩ ↦ hw ▸ (hL_val ▸ hL_opt lam hlam)⟩
        ⟨lamStar, hlam_nn, hL_val⟩
    · exact le_csInf ⟨10, lamStar, hlam_nn, hL_val⟩
        fun w ⟨lam, hlam, hw⟩ ↦ hw ▸ (hL_val ▸ hL_opt lam hlam)
  exact ⟨hcr, hstart, hstep, hchain, hF_feas, hF0_start, hF0_step, hF0_fin, hF_obj,
    by linarith, hset_eq, hsup_eq, hinf_eq, hsup_val, hdual_eq, hlam_nn, hA_val, hA_opt, hL_opt⟩

end Papers.arxiv_2607_16891

end
