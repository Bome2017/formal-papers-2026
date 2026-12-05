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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2607_16891.Defs
public import Papers.arxiv_2607_16891.CertifiedGaps
public import Papers.arxiv_2607_16891.FluidLP
public import Papers.arxiv_2607_16891.ArrivalConcentration
public import Papers.arxiv_2607_16891.DualStability
public import Papers.arxiv_2607_16891.FleetCoupling
public import Papers.arxiv_2607_16891.OccupancyTracking
public import Papers.arxiv_2607_16891.ValueLedger

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic


/-!
# Expected Values, Integrability, and Fluid Upper Bound for Subcritical Fleets

This module establishes the core expected-value definitions (`evalOptValue`, `policyValue`,
`expectedOptValue`, `expectedPolicyValue`), `L^2`/integrability bounds from Poisson second
moments, measurability of the uniform arrival concentration event `E_1`, and Step 1 of Theorem 2
(`V*(K) ≤ K v_fluid + o(K)`) for Aswin Chandrasekaran, *"Certified-Gap Dual-Price Policies for
Real-Time Truckload Bid Acceptance with Relocating, Clock-Constrained Resources"*
(`arXiv:2607.16891v1`), using standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_16891

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### Core Definitions -/

section CoreDefs

variable {M L Ω_tr Ω_ev : Type*} {T : ℕ}

/-- Pathwise optimal joint scenario value `V*(ξ_ev)` on a realized evaluation arrival stream. -/
def evalOptValue (net : FluidNetworkData M L T) (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N) (K : ℕ) (ω_ev : Ω_ev) : ℝ :=
  optimalJointValue (streamToScenario net (initMarket K) (evalStream K ω_ev).2)

theorem evalOptValue_def (net : FluidNetworkData M L T) (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N) (K : ℕ) :
    evalOptValue net initMarket evalStream K =
      fun ω_ev ↦ optimalJointValue (streamToScenario net (initMarket K) (evalStream K ω_ev).2) := by
  rfl

@[simp]
theorem evalOptValue_apply (net : FluidNetworkData M L T) (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N) (K : ℕ) (ω_ev : Ω_ev) :
    evalOptValue net initMarket evalStream K ω_ev =
      optimalJointValue (streamToScenario net (initMarket K) (evalStream K ω_ev).2) := by
  rfl

/-- Pathwise realized value `V^{π^ε}(ξ_tr, ξ_ev)` of the frozen-table soft-margin dual-price
policy on the product sample space `Ω_tr × Ω_ev`. -/
def policyValue (net : FluidNetworkData M L T) (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (lamHat : ℕ → Ω_tr → L → Fin T → ℝ) (What : ℕ → Ω_tr → M → ℕ → ℝ) (eps : ℕ → ℝ)
    (K : ℕ) (p : Ω_tr × Ω_ev) : ℝ :=
  jointPlanValue (streamToScenario net (initMarket K) (evalStream K p.2).2)
    (streamDualPricePolicy net (initMarket K) (evalStream K p.2).2
      (lamHat K p.1) (What K p.1) (eps K))

theorem policyValue_def (net : FluidNetworkData M L T) (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (lamHat : ℕ → Ω_tr → L → Fin T → ℝ) (What : ℕ → Ω_tr → M → ℕ → ℝ) (eps : ℕ → ℝ) (K : ℕ) :
    policyValue net initMarket evalStream lamHat What eps K =
      fun p ↦ jointPlanValue (streamToScenario net (initMarket K) (evalStream K p.2).2)
        (streamDualPricePolicy net (initMarket K) (evalStream K p.2).2
          (lamHat K p.1) (What K p.1) (eps K)) := by
  rfl

@[simp]
theorem policyValue_apply (net : FluidNetworkData M L T) (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (lamHat : ℕ → Ω_tr → L → Fin T → ℝ) (What : ℕ → Ω_tr → M → ℕ → ℝ) (eps : ℕ → ℝ)
    (K : ℕ) (p : Ω_tr × Ω_ev) :
    policyValue net initMarket evalStream lamHat What eps K p =
      jointPlanValue (streamToScenario net (initMarket K) (evalStream K p.2).2)
        (streamDualPricePolicy net (initMarket K) (evalStream K p.2).2
          (lamHat K p.1) (What K p.1) (eps K)) := by
  rfl

/-- Expected hindsight-optimal scenario value `V*(K) = E[V*(ξ_ev)]`. -/
def expectedOptValue [MeasurableSpace Ω_ev] (net : FluidNetworkData M L T) (μ_ev : Measure Ω_ev)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N) (K : ℕ) : ℝ :=
  ∫ ω_ev, evalOptValue net initMarket evalStream K ω_ev ∂μ_ev

theorem expectedOptValue_def [MeasurableSpace Ω_ev] (net : FluidNetworkData M L T)
    (μ_ev : Measure Ω_ev) (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N) (K : ℕ) :
    expectedOptValue net μ_ev initMarket evalStream K =
      ∫ ω_ev, evalOptValue net initMarket evalStream K ω_ev ∂μ_ev := by
  rfl

/-- Expected value `V^{π^ε}(K) = E[V^{π^ε}(ξ_tr, ξ_ev)]` under independent training and
evaluation probability measures `μ_tr × μ_ev`. -/
def expectedPolicyValue [MeasurableSpace Ω_tr] [MeasurableSpace Ω_ev]
    (net : FluidNetworkData M L T) (μ_tr : Measure Ω_tr) (μ_ev : Measure Ω_ev)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (lamHat : ℕ → Ω_tr → L → Fin T → ℝ) (What : ℕ → Ω_tr → M → ℕ → ℝ) (eps : ℕ → ℝ)
    (K : ℕ) : ℝ :=
  ∫ p, policyValue net initMarket evalStream lamHat What eps K p ∂(μ_tr.prod μ_ev)

theorem expectedPolicyValue_def [MeasurableSpace Ω_tr] [MeasurableSpace Ω_ev]
    (net : FluidNetworkData M L T) (μ_tr : Measure Ω_tr) (μ_ev : Measure Ω_ev)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (lamHat : ℕ → Ω_tr → L → Fin T → ℝ) (What : ℕ → Ω_tr → M → ℕ → ℝ) (eps : ℕ → ℝ) (K : ℕ) :
    expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat What eps K =
      ∫ p, policyValue net initMarket evalStream lamHat What eps K p ∂(μ_tr.prod μ_ev) := by
  rfl

end CoreDefs

/-! ### Private Measure, Cauchy–Schwarz, and Counting Helpers -/

section PrivateHelpers

private lemma sum_ite_one_eq_card {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ a : α, if p a then (1 : ℝ) else 0) = ((Finset.univ.filter p).card : ℝ) := by
  simp [Finset.sum_boole]

private lemma sum_group_by {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (f : α → ℝ) :
    (∑ a : α, f a) = ∑ b : β, ∑ a : α, if g a = b then f a else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Finset.sum_eq_single (g a)] <;> simp_all [Ne.symm]

private lemma sum_streamLaneArrivals_horizon {M L : Type*} [Fintype L] [DecidableEq L]
    {T N : ℕ} (stream : ArrivalStream M L T N) :
    (∑ l : L, streamLaneArrivals stream l (T : ℝ)) = (N : ℝ) := by
  have h1 : (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
  rw [h1, sum_group_by stream.lane]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [streamLaneArrivals_def, ← sum_ite_one_eq_card]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiT : stream.time i ≤ (T : ℝ) := le_of_lt (stream.time_mem i).2
  by_cases hl : stream.lane i = l
  · simp [hl, hiT]
  · simp [hl]

private lemma continuous_fluidCumArrival {M L : Type*} {T : ℕ}
    (net : FluidNetworkData M L T) (l : L) :
    Continuous (fluidCumArrival net l) := by
  have hEq : fluidCumArrival net l =
      fun t : ℝ ↦ ∑ h : Fin T, net.arrivalRate l h * max 0 (min 1 (t - (h.val : ℝ))) := by
    ext t
    rw [fluidCumArrival_def, fluidCumDispatch_def]
  rw [hEq]
  have hterm : ∀ h : Fin T,
      Continuous (fun t : ℝ ↦ net.arrivalRate l h * max 0 (min 1 (t - (h.val : ℝ)))) := fun h ↦
    continuous_const.mul (continuous_const.max (continuous_const.min
      (continuous_id.sub continuous_const)))
  induction (Finset.univ : Finset (Fin T)) using Finset.cons_induction with
  | empty => simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))
  | cons a s ha ih =>
      convert (hterm a).add ih using 1
      ext t
      exact Finset.sum_cons ha

/-- Elementary Cauchy–Schwarz inequality on a set integral:
`∫ ω in S, |f ω| ∂μ ≤ √(∫ ω, (f ω)^2 ∂μ) * √(μ.real S)`, requiring no measurability of `S`. -/
theorem setIntegral_abs_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {S : Set Ω} (hf : MemLp f 2 μ) :
    ∫ ω in S, |f ω| ∂μ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (μ.real S) := by
  let ν : Measure Ω := μ.restrict S
  have : IsFiniteMeasure ν := inferInstance
  have hf_res : MemLp f 2 ν := hf.restrict S
  have hf_abs : Integrable (fun ω ↦ |f ω|) ν := (hf_res.integrable one_le_two).abs
  have hf_sq : Integrable (fun ω ↦ (f ω) ^ 2) ν := hf_res.integrable_sq
  have hA_le : ∫ ω, (f ω) ^ 2 ∂ν ≤ ∫ ω, (f ω) ^ 2 ∂μ :=
    setIntegral_le_integral hf.integrable_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hA_nn : 0 ≤ ∫ ω, (f ω) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ ∫ ω, |f ω| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
  have hC_eq : ν.real Set.univ = μ.real S := by
    simp [ν, Measure.real]
  have hC_nn : 0 ≤ μ.real S := measureReal_nonneg
  have hB_sq : (∫ ω, |f ω| ∂ν) ^ 2 ≤ (∫ ω, (f ω) ^ 2 ∂ν) * μ.real S := by
    by_cases hC0 : μ.real S = 0
    · have hμS : μ S = 0 := by
        have htop : μ S ≠ ⊤ := measure_ne_top μ S
        exact (ENNReal.toReal_eq_zero_iff (μ S)).mp hC0 |>.resolve_right htop
      have hν0 : ν = 0 := Measure.restrict_eq_zero.mpr hμS
      simp [hν0, hC0]
    · have hCpos : 0 < μ.real S := lt_of_le_of_ne hC_nn (Ne.symm hC0)
      let t : ℝ := (∫ ω, |f ω| ∂ν) / μ.real S
      have hq_nn : 0 ≤ ∫ ω, (|f ω| - t) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
      have hexpand : (fun ω ↦ (|f ω| - t) ^ 2) =
          fun ω ↦ (f ω) ^ 2 - 2 * t * |f ω| + t ^ 2 := by
        ext ω; rw [sub_sq, sq_abs]; ring
      have hint1 : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * t * |f ω|) ν :=
        hf_sq.sub (hf_abs.const_mul (2 * t))
      have hint2 : Integrable (fun _ : Ω ↦ t ^ 2) ν := integrable_const (t ^ 2)
      rw [hexpand, integral_add hint1 hint2, integral_sub hf_sq (hf_abs.const_mul (2 * t)),
        integral_const_mul, integral_const, smul_eq_mul, hC_eq] at hq_nn
      have hsimp : (∫ ω, (f ω) ^ 2 ∂ν) - 2 * t * (∫ ω, |f ω| ∂ν) + μ.real S * t ^ 2 =
          (∫ ω, (f ω) ^ 2 ∂ν) - (∫ ω, |f ω| ∂ν) ^ 2 / μ.real S := by
        dsimp only [t]; field_simp [hCpos.ne']; ring
      rw [hsimp] at hq_nn
      have hdiv : (∫ ω, |f ω| ∂ν) ^ 2 / μ.real S ≤ ∫ ω, (f ω) ^ 2 ∂ν := by linarith
      exact (div_le_iff₀ hCpos).mp hdiv
  calc
    ∫ ω in S, |f ω| ∂μ
      = Real.sqrt ((∫ ω, |f ω| ∂ν) ^ 2) := (Real.sqrt_sq hB_nn).symm
    _ ≤ Real.sqrt ((∫ ω, (f ω) ^ 2 ∂ν) * μ.real S) := Real.sqrt_le_sqrt hB_sq
    _ = Real.sqrt (∫ ω, (f ω) ^ 2 ∂ν) * Real.sqrt (μ.real S) := Real.sqrt_mul hA_nn _
    _ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (μ.real S) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hA_le) (Real.sqrt_nonneg _)

/-- The Poisson concentration threshold grows sublinearly: `a_K / K → 0`. -/
theorem tendsto_arrivalConcThreshold_div (lamMax : ℝ) (T : ℕ) (hlam : 0 ≤ lamMax) :
    Tendsto (fun K : ℕ ↦ arrivalConcThreshold lamMax T K / (K : ℝ)) atTop (𝓝 0) := by
  have htend_log : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
      Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop
  have hcoeff : Tendsto (fun K : ℕ ↦
      Real.sqrt (6 * lamMax * (T : ℝ) * (Real.log (K : ℝ) / (K : ℝ))))
      atTop (𝓝 (Real.sqrt (6 * lamMax * (T : ℝ) * 0))) :=
    (Real.continuous_sqrt.tendsto _).comp (htend_log.const_mul (6 * lamMax * (T : ℝ)))
  rw [mul_zero, Real.sqrt_zero] at hcoeff
  refine hcoeff.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlog_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK)
  rw [arrivalConcThreshold_def,
    show 6 * lamMax * (T : ℝ) * (Real.log (K : ℝ) / (K : ℝ)) =
      (6 * lamMax * (T : ℝ) * (K : ℝ) * Real.log (K : ℝ)) / (K : ℝ) ^ 2 by
        field_simp [hKpos.ne'],
    Real.sqrt_div (by positivity), Real.sqrt_sq hKpos.le]

end PrivateHelpers

/-! ### Part 1: Measurability, Integrability, and `L^2` Bounds -/

section IntegrabilityAndLp

variable {M L Ω_tr Ω_ev : Type*} {T : ℕ}

/-- The uniform arrival concentration event `E_1` is measurable because each lane Poisson process
is right-continuous (`IsCadlag`) and measurable at every nonnegative time. -/
theorem measurableSet_arrivalConcEvent [Finite L] [MeasurableSpace Ω_ev] {μ_ev : Measure Ω_ev}
    (net : FluidNetworkData M L T) (K : ℕ) (Y_ev : L → ℝ → Ω_ev → ℝ) (lamMax : ℝ)
    (hY_ev : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l))
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h) :
    MeasurableSet (arrivalConcEvent net K Y_ev lamMax) := by
  let a : ℝ := arrivalConcThreshold lamMax T K
  have hpt : ∀ (l : L) (t : ℝ),
      MeasurableSet {ω : Ω_ev | |laneCount net K Y_ev l t ω -
        (K : ℝ) * fluidCumArrival net l t| ≤ a} := fun l t ↦ by
    have hnn : 0 ≤ (K : ℝ) * fluidCumArrival net l t :=
      mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l (hnonneg l) t)
    have hm : Measurable (fun ω : Ω_ev ↦
        |laneCount net K Y_ev l t ω - (K : ℝ) * fluidCumArrival net l t|) := by
      rw [show (fun ω : Ω_ev ↦ |laneCount net K Y_ev l t ω - (K : ℝ) * fluidCumArrival net l t|) =
          fun ω ↦ |Y_ev l ((K : ℝ) * fluidCumArrival net l t) ω -
            (K : ℝ) * fluidCumArrival net l t| by
        ext ω; rw [laneCount_apply]]
      exact continuous_abs.measurable.comp
        ((hY_ev l).isLevyProcess.1.measurable_eval hnn |>.sub measurable_const)
    exact measurableSet_le hm measurable_const
  have heq : arrivalConcEvent net K Y_ev lamMax =
      (⋂ l : L, ⋂ q : ℚ, ⋂ (_ : (q : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ)),
        {ω : Ω_ev | |laneCount net K Y_ev l (q : ℝ) ω -
          (K : ℝ) * fluidCumArrival net l (q : ℝ)| ≤ a}) ∩
      (⋂ l : L, {ω : Ω_ev | |laneCount net K Y_ev l (T : ℝ) ω -
        (K : ℝ) * fluidCumArrival net l (T : ℝ)| ≤ a}) := by
    ext ω
    simp only [mem_arrivalConcEvent_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hω
      exact ⟨fun l q hq ↦ hω l (q : ℝ) hq,
        fun l ↦ hω l (T : ℝ) ⟨Nat.cast_nonneg T, le_rfl⟩⟩
    · rintro ⟨hQ, hT⟩ l t ht
      by_cases htT : t = (T : ℝ)
      · subst htT; exact hT l
      · have hlt : t < (T : ℝ) := lt_of_le_of_ne ht.2 htT
        have hex : ∀ n : ℕ, ∃ q : ℚ,
            t < (q : ℝ) ∧ (q : ℝ) < min (T : ℝ) (t + 1 / ((n : ℝ) + 1)) := fun n ↦
          exists_rat_btwn
            (lt_min hlt (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
        choose q hq_gt hq_lt using hex
        have hq_mem : ∀ n : ℕ, (q n : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := fun n ↦
          ⟨by linarith [ht.1, hq_gt n], le_of_lt (lt_of_lt_of_le (hq_lt n) (min_le_left _ _))⟩
        have hq_tend : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 t) := by
          have hhi : Tendsto (fun n : ℕ ↦ t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
            simpa using (tendsto_const_nhds (x := t)).add
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
            (fun n ↦ (hq_gt n).le)
            (fun n ↦ le_of_lt (lt_of_lt_of_le (hq_lt n) (min_le_right _ _)))
        let s0 : ℝ≥0 := ⟨(K : ℝ) * fluidCumArrival net l t,
          mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l (hnonneg l) t)⟩
        let sn : ℕ → ℝ≥0 := fun n ↦ ⟨(K : ℝ) * fluidCumArrival net l (q n : ℝ),
          mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l (hnonneg l) (q n : ℝ))⟩
        have hsn_ge : ∀ n : ℕ, s0 ≤ sn n := fun n ↦ by
          change (K : ℝ) * fluidCumArrival net l t ≤ (K : ℝ) * fluidCumArrival net l (q n : ℝ)
          exact mul_le_mul_of_nonneg_left
            (fluidCumArrival_mono net l (hnonneg l) (hq_gt n).le) (Nat.cast_nonneg K)
        have hsn_tend : Tendsto sn atTop (𝓝[Set.Ici s0] s0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.Eventually.of_forall hsn_ge⟩
          rw [← NNReal.tendsto_coe]
          exact ((continuous_const.mul (continuous_fluidCumArrival net l)).tendsto t).comp hq_tend
        have hY_tend : Tendsto (fun n : ℕ ↦ laneCount net K Y_ev l (q n : ℝ) ω) atTop
            (𝓝 (laneCount net K Y_ev l t ω)) := by
          have hrc : Tendsto (fun s : ℝ≥0 ↦ Y_ev l (s : ℝ) ω) (𝓝[Set.Ici s0] s0)
              (𝓝 (Y_ev l (s0 : ℝ) ω)) := by
            have hIci : Set.Ici s0 = Set.Ioi s0 ∪ {s0} := by
              ext x; simp [le_iff_lt_or_eq, eq_comm]
            rw [hIci, nhdsWithin_union, nhdsWithin_singleton]
            exact (((hY_ev l).isCadlag ω).isRightContinuous s0).tendsto.sup
              (tendsto_pure_nhds _ s0)
          have hs0 : (s0 : ℝ) = (K : ℝ) * fluidCumArrival net l t := rfl
          have hsn_val : ∀ n, (sn n : ℝ) = (K : ℝ) * fluidCumArrival net l (q n : ℝ) := fun _ ↦ rfl
          have hcomp : Tendsto (fun n ↦ Y_ev l (sn n : ℝ) ω) atTop (𝓝 (Y_ev l (s0 : ℝ) ω)) :=
            hrc.comp hsn_tend
          simp only [hs0, hsn_val] at hcomp
          simpa only [laneCount_apply] using hcomp
        have hdrift_tend : Tendsto (fun n : ℕ ↦ (K : ℝ) * fluidCumArrival net l (q n : ℝ)) atTop
            (𝓝 ((K : ℝ) * fluidCumArrival net l t)) :=
          ((continuous_const.mul (continuous_fluidCumArrival net l)).tendsto t).comp hq_tend
        exact le_of_tendsto ((hY_tend.sub hdrift_tend).abs)
          (Filter.Eventually.of_forall fun n ↦ hQ l (q n) (hq_mem n))
  rw [heq]
  have : Countable L := Finite.to_countable
  exact (MeasurableSet.iInter fun l : L ↦ MeasurableSet.iInter fun q : ℚ ↦
    MeasurableSet.iInter fun _ ↦ hpt l (q : ℝ)).inter
      (MeasurableSet.iInter fun l : L ↦ hpt l (T : ℝ))

/-- On the coupled Poisson probability space, the realized arrival stream length equals the total
Poisson arrival count almost surely. -/
theorem ae_arrivalCount_eq_totalArrivalCount [Fintype L] [DecidableEq L] [MeasurableSpace Ω_ev]
    {μ_ev : Measure Ω_ev} (net : FluidNetworkData M L T) (K : ℕ) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (hstream : ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev) :
    ∀ᵐ ω_ev ∂μ_ev, ((evalStream K ω_ev).1 : ℝ) = totalArrivalCount net K Y_ev ω_ev := by
  filter_upwards [hstream] with ω_ev hω
  rw [totalArrivalCount_apply, ← sum_streamLaneArrivals_horizon (evalStream K ω_ev).2]
  exact Finset.sum_congr rfl fun l _ ↦ hω l (T : ℝ) ⟨Nat.cast_nonneg T, le_rfl⟩

/-- On the coupled Poisson probability space, no arrival lands on an integer hour boundary almost
surely, so the hourly cell counts of `evalStream` coincide with `cellArrivalCount` a.e. -/
theorem ae_cellCount_eq_cellArrivalCount [Finite L] [DecidableEq L] [MeasurableSpace Ω_ev]
    {μ_ev : Measure Ω_ev} [IsProbabilityMeasure μ_ev] (net : FluidNetworkData M L T) (K : ℕ)
    (Y_ev : L → ℝ → Ω_ev → ℝ) (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (hY_ev : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l))
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h)
    (hstream : ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev) :
    ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ h : Fin T,
      ((Finset.univ.filter fun i : Fin (evalStream K ω_ev).1 ↦
          (evalStream K ω_ev).2.lane i = l ∧ (evalStream K ω_ev).2.hour i = h).card : ℝ) =
        cellArrivalCount net K Y_ev l h ω_ev := by
  have hno_int : ∀ (l : L) (k : Fin (T + 1)),
      ∀ᵐ ω_ev ∂μ_ev, ∀ i : Fin (evalStream K ω_ev).1,
        (evalStream K ω_ev).2.lane i = l → (evalStream K ω_ev).2.time i ≠ (k.val : ℝ) := by
    intro l k
    by_cases hk0 : k.val = 0
    · filter_upwards [hstream] with ω_ev hω i hli hti
      have h0 : streamLaneArrivals (evalStream K ω_ev).2 l 0 = 0 := by
        rw [hω l 0 ⟨le_rfl, Nat.cast_nonneg T⟩, laneCount_apply, fluidCumArrival_zero, mul_zero]
        exact (hY_ev l).zero_of_nonpos ω_ev le_rfl
      rw [streamLaneArrivals_def] at h0
      have hcard0 : (Finset.univ.filter fun j : Fin (evalStream K ω_ev).1 ↦
          (evalStream K ω_ev).2.lane j = l ∧ (evalStream K ω_ev).2.time j ≤ 0).card = 0 := by
        exact_mod_cast h0
      have hmem : i ∈ Finset.univ.filter fun j : Fin (evalStream K ω_ev).1 ↦
          (evalStream K ω_ev).2.lane j = l ∧ (evalStream K ω_ev).2.time j ≤ 0 := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ i, hli, by rw [hti, hk0]; simp⟩
      exact absurd (Finset.card_pos.mpr ⟨i, hmem⟩) (by omega)
    · have hk_pos : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr hk0
      let E : Set Ω_ev := {ω_ev |
        (∀ l' : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
          streamLaneArrivals (evalStream K ω_ev).2 l' t = laneCount net K Y_ev l' t ω_ev) ∧
        ∃ i : Fin (evalStream K ω_ev).1,
          (evalStream K ω_ev).2.lane i = l ∧ (evalStream K ω_ev).2.time i = (k.val : ℝ)}
      have hE_zero : μ_ev.real E = 0 := by
        have hle_n : ∀ n : ℕ, μ_ev.real E ≤
            (K : ℝ) * (∑ h : Fin T, net.arrivalRate l h) / ((n : ℝ) + 1) := by
          intro n
          let tn : ℝ := (k.val : ℝ) - 1 / ((n : ℝ) + 1)
          have htn_mem : tn ∈ Set.Icc (0 : ℝ) (T : ℝ) := by
            have hk1 : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk_pos
            have hkT : (k.val : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
            have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            exact ⟨by dsimp [tn]; linarith, by
              dsimp [tn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
          have hk_mem : (k.val : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
            ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)⟩
          let b : ℝ := (K : ℝ) * fluidCumArrival net l (k.val : ℝ)
          let an : ℝ := (K : ℝ) * fluidCumArrival net l tn
          have han_nn : 0 ≤ an := mul_nonneg (Nat.cast_nonneg K)
            (fluidCumArrival_nonneg net l (hnonneg l) tn)
          have han_le_b : an ≤ b := mul_le_mul_of_nonneg_left
            (fluidCumArrival_mono net l (hnonneg l) (by
              dsimp [tn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
            (Nat.cast_nonneg K)
          have hb_nn : 0 ≤ b := le_trans han_nn han_le_b
          have hsub : E ⊆ {ω_ev | (1 : ℝ) ≤ Y_ev l b ω_ev - Y_ev l an ω_ev} := by
            rintro ω_ev ⟨hω, i, hli, hti⟩
            rw [Set.mem_ofPred_eq]
            dsimp only [b, an]
            rw [← laneCount_apply net K Y_ev l (k.val : ℝ) ω_ev,
              ← laneCount_apply net K Y_ev l tn ω_ev,
              ← hω l (k.val : ℝ) hk_mem, ← hω l tn htn_mem, streamLaneArrivals_def,
              streamLaneArrivals_def]
            let A := Finset.univ.filter fun j : Fin (evalStream K ω_ev).1 ↦
              (evalStream K ω_ev).2.lane j = l ∧ (evalStream K ω_ev).2.time j ≤ tn
            let B := Finset.univ.filter fun j : Fin (evalStream K ω_ev).1 ↦
              (evalStream K ω_ev).2.lane j = l ∧ (evalStream K ω_ev).2.time j ≤ (k.val : ℝ)
            have hAB : A ⊂ B := by
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hli, hti.le⟩, ?_⟩
                rw [Finset.mem_filter, hti]; push Not; intro _ _
                dsimp [tn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
              · intro j hj; rw [Finset.mem_filter] at hj ⊢
                exact ⟨hj.1, hj.2.1, le_trans hj.2.2 (by
                  dsimp [tn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])⟩
            have hlt : A.card < B.card := Finset.card_lt_card hAB
            have hreal : (A.card : ℝ) + 1 ≤ (B.card : ℝ) := by exact_mod_cast hlt
            linarith
          have hint_b : Integrable (Y_ev l b) μ_ev :=
            (((hY_ev l).hasLaw hb_nn).memLp
              (TauCeti.Probability.memLp_id_map_cast_poissonMeasure _ 2)).integrable one_le_two
          have hint_an : Integrable (Y_ev l an) μ_ev :=
            (((hY_ev l).hasLaw han_nn).memLp
              (TauCeti.Probability.memLp_id_map_cast_poissonMeasure _ 2)).integrable one_le_two
          have hmarkov := mul_meas_ge_le_integral_of_nonneg
            (Filter.Eventually.of_forall fun ω_ev ↦ sub_nonneg.mpr
              ((hY_ev l).monotoneOn ω_ev han_nn hb_nn han_le_b))
            (hint_b.sub hint_an) (1 : ℝ)
          have hint_eq : ∫ ω_ev, (Y_ev l b ω_ev - Y_ev l an ω_ev) ∂μ_ev = b - an := by
            rw [integral_sub hint_b hint_an,
              TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure
                ((hY_ev l).hasLaw hb_nn),
              TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure
                ((hY_ev l).hasLaw han_nn),
              Real.coe_toNNReal _ hb_nn, Real.coe_toNNReal _ han_nn]
          have hdiff_le :
              b - an ≤ (K : ℝ) * (∑ h : Fin T, net.arrivalRate l h) / ((n : ℝ) + 1) := by
            dsimp only [b, an]
            rw [← mul_sub, fluidCumArrival_def, fluidCumArrival_def, fluidCumDispatch_def,
              fluidCumDispatch_def, ← Finset.sum_sub_distrib, mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
            rw [Finset.sum_div]
            refine Finset.sum_le_sum fun h _ ↦ ?_
            rw [← mul_sub, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (hnonneg l h)
            have hlip : max (0 : ℝ) (min 1 ((k.val : ℝ) - (h.val : ℝ))) -
                max (0 : ℝ) (min 1 (tn - (h.val : ℝ))) ≤ 1 / ((n : ℝ) + 1) := by
              have hinv_nn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
              have hmin : min (1 : ℝ) ((k.val : ℝ) - (h.val : ℝ)) ≤
                  min (1 : ℝ) (tn - (h.val : ℝ)) + 1 / ((n : ℝ) + 1) := by
                rcases le_total (1 : ℝ) (tn - (h.val : ℝ)) with h1 | h1
                · rw [min_eq_left h1]; linarith [min_le_left (1 : ℝ) ((k.val : ℝ) - (h.val : ℝ))]
                · rw [min_eq_right h1]
                  have h2 := min_le_right (1 : ℝ) ((k.val : ℝ) - (h.val : ℝ))
                  dsimp [tn] at h1 ⊢; linarith
              have hmax : max (0 : ℝ) (min 1 ((k.val : ℝ) - (h.val : ℝ))) ≤
                  max (0 : ℝ) (min 1 (tn - (h.val : ℝ))) + 1 / ((n : ℝ) + 1) :=
                max_le (by linarith [le_max_left (0 : ℝ) (min 1 (tn - (h.val : ℝ)))])
                  (le_trans hmin (by linarith [le_max_right (0 : ℝ) (min 1 (tn - (h.val : ℝ)))]))
              linarith
            simpa [one_div] using hlip
          calc
            μ_ev.real E
              ≤ μ_ev.real {ω_ev | (1 : ℝ) ≤ Y_ev l b ω_ev - Y_ev l an ω_ev} :=
                measureReal_mono hsub
            _ = 1 * μ_ev.real {ω_ev | (1 : ℝ) ≤ Y_ev l b ω_ev - Y_ev l an ω_ev} := by ring
            _ ≤ ∫ ω_ev, (Y_ev l b ω_ev - Y_ev l an ω_ev) ∂μ_ev := by
                simpa [Measure.real] using hmarkov
            _ = b - an := hint_eq
            _ ≤ (K : ℝ) * (∑ h : Fin T, net.arrivalRate l h) / ((n : ℝ) + 1) := hdiff_le
        have htend : Tendsto (fun n : ℕ ↦
            (K : ℝ) * (∑ h : Fin T, net.arrivalRate l h) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have h2 := h1.const_mul ((K : ℝ) * ∑ h : Fin T, net.arrivalRate l h)
          simpa [div_eq_mul_inv] using h2
        exact le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall hle_n))
          measureReal_nonneg
      have hμE : μ_ev E = 0 :=
        (ENNReal.toReal_eq_zero_iff (μ_ev E)).mp hE_zero |>.resolve_right (measure_ne_top μ_ev E)
      have hae_compl : ∀ᵐ ω_ev ∂μ_ev, ω_ev ∉ E := by
        rw [ae_iff]; simpa using hμE
      filter_upwards [hstream, hae_compl] with ω_ev hω hnotE i hli hti
      exact hnotE ⟨hω, i, hli, hti⟩
  have hno_all : ∀ᵐ ω_ev ∂μ_ev, ∀ (l : L) (k : Fin (T + 1)) (i : Fin (evalStream K ω_ev).1),
      (evalStream K ω_ev).2.lane i = l → (evalStream K ω_ev).2.time i ≠ (k.val : ℝ) := by
    rw [ae_all_iff]; intro l; rw [ae_all_iff]; intro k; exact hno_int l k
  filter_upwards [hstream, hno_all] with ω_ev hω hno l h
  set s := (evalStream K ω_ev).2
  have hh_mem : (h.val : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (le_of_lt h.isLt)⟩
  have hh1_mem : ((h.val + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr h.isLt⟩
  rw [cellArrivalCount_apply, ← hω l ((h.val + 1 : ℕ) : ℝ) hh1_mem, ← hω l (h.val : ℝ) hh_mem,
    streamLaneArrivals_def, streamLaneArrivals_def]
  let A := Finset.univ.filter fun i : Fin (evalStream K ω_ev).1 ↦
    s.lane i = l ∧ s.time i ≤ (h.val : ℝ)
  let B := Finset.univ.filter fun i : Fin (evalStream K ω_ev).1 ↦
    s.lane i = l ∧ s.hour i = h
  let C := Finset.univ.filter fun i : Fin (evalStream K ω_ev).1 ↦
    s.lane i = l ∧ s.time i ≤ ((h.val + 1 : ℕ) : ℝ)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
    have h1 := (Finset.mem_filter.mp hiA).2
    have h2 := (Finset.mem_filter.mp hiB).2
    have hge := ((arrivalStream_hour_eq_iff s i h).mp h2.2).1
    exact hno l ⟨h.val, Nat.lt_succ_of_lt h.isLt⟩ i h1.1 (le_antisymm h1.2 hge)
  have hunion : A ∪ B = C := by
    ext i
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      arrivalStream_hour_eq_iff]
    constructor
    · rintro (⟨hl, hle⟩ | ⟨hl, _, hlt⟩)
      · exact ⟨hl, by push_cast; linarith⟩
      · exact ⟨hl, by push_cast; linarith⟩
    · rintro ⟨hl, hle⟩
      by_cases hle0 : s.time i ≤ (h.val : ℝ)
      · exact Or.inl ⟨hl, hle0⟩
      · refine Or.inr ⟨hl, le_of_not_ge hle0, ?_⟩
        have hne := hno l ⟨h.val + 1, Nat.succ_lt_succ h.isLt⟩ i hl
        have hne' : s.time i ≠ (h.val : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using hne
        have hle' : s.time i ≤ (h.val : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using hle
        exact lt_of_le_of_ne hle' hne'
  have hcard : (A.card : ℝ) + (B.card : ℝ) = (C.card : ℝ) := by
    exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
  linarith

/-- Almost-sure pathwise absolute bound on `evalOptValue` in terms of the total Poisson arrival
count `totalArrivalCount`. -/
theorem ae_abs_evalOptValue_le [Fintype L] [DecidableEq L] [MeasurableSpace Ω_ev]
    {μ_ev : Measure Ω_ev} (net : FluidNetworkData M L T) (K : ℕ) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    {rMax VMax : ℝ} (hrMax : 0 ≤ rMax)
    (hrew_bd : ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i| ≤ rMax)
    (hV_bd : ∀ m : M, |net.termVal m| ≤ VMax)
    (hstream : ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev) :
    ∀ᵐ ω_ev ∂μ_ev, |evalOptValue net initMarket evalStream K ω_ev| ≤
      rMax * totalArrivalCount net K Y_ev ω_ev + |net.omega| * VMax * (K : ℝ) := by
  filter_upwards [ae_arrivalCount_eq_totalArrivalCount net K Y_ev evalStream hstream] with ω_ev hN
  rw [evalOptValue_apply, ← hN]
  exact abs_optimalJointValue_streamToScenario_le net (initMarket K) (evalStream K ω_ev).2 hrMax
    (hrew_bd ω_ev) hV_bd

/-- Almost-sure pathwise absolute bound on `policyValue` over `μ_tr.prod μ_ev`. -/
theorem ae_abs_policyValue_le [Fintype L] [DecidableEq L] [MeasurableSpace Ω_tr]
    [MeasurableSpace Ω_ev] {μ_tr : Measure Ω_tr} {μ_ev : Measure Ω_ev}
    [IsProbabilityMeasure μ_tr] [SFinite μ_ev]
    (net : FluidNetworkData M L T) (K : ℕ) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (lamHat : ℕ → Ω_tr → L → Fin T → ℝ) (What : ℕ → Ω_tr → M → ℕ → ℝ) (eps : ℕ → ℝ)
    {rMax VMax : ℝ} (hrMax : 0 ≤ rMax)
    (hrew_bd : ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i| ≤ rMax)
    (hV_bd : ∀ m : M, |net.termVal m| ≤ VMax)
    (hstream : ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev) :
    ∀ᵐ p ∂(μ_tr.prod μ_ev), |policyValue net initMarket evalStream lamHat What eps K p| ≤
      rMax * totalArrivalCount net K Y_ev p.2 + |net.omega| * VMax * (K : ℝ) := by
  have hae_ev := ae_arrivalCount_eq_totalArrivalCount net K Y_ev evalStream hstream
  have hae_prod : ∀ᵐ p : Ω_tr × Ω_ev ∂(μ_tr.prod μ_ev),
      ((evalStream K p.2).1 : ℝ) = totalArrivalCount net K Y_ev p.2 :=
    (MeasureTheory.measurePreserving_snd (μ := μ_tr) (ν := μ_ev)).quasiMeasurePreserving.ae hae_ev
  filter_upwards [hae_prod] with p hN
  rw [policyValue_apply, ← hN]
  exact abs_jointPlanValue_streamToScenario_le net (initMarket K) (evalStream K p.2).2 _ hrMax
    (hrew_bd p.2) hV_bd

/-- `evalOptValue` belongs to `L^2(μ_ev)`. -/
theorem memLp_two_evalOptValue [Finite L] [DecidableEq L] [MeasurableSpace Ω_ev]
    {μ_ev : Measure Ω_ev} [IsProbabilityMeasure μ_ev]
    (net : FluidNetworkData M L T) (K : ℕ) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    {rMax VMax : ℝ} (hY_ev : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l))
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h)
    (hrMax : 0 ≤ rMax)
    (hrew_bd : ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i| ≤ rMax)
    (hV_bd : ∀ m : M, |net.termVal m| ≤ VMax)
    (hstream : ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev)
    (hmeas : AEStronglyMeasurable (evalOptValue net initMarket evalStream K) μ_ev) :
    MemLp (evalOptValue net initMarket evalStream K) 2 μ_ev := by
  have : Fintype L := Fintype.ofFinite L
  have hg : MemLp (fun ω_ev ↦ rMax * totalArrivalCount net K Y_ev ω_ev +
      |net.omega| * VMax * (K : ℝ)) 2 μ_ev :=
    ((memLp_two_totalArrivalCount net K Y_ev hY_ev hnonneg).const_mul rMax).add (memLp_const _)
  refine hg.mono' hmeas ?_
  filter_upwards [ae_abs_evalOptValue_le net K Y_ev initMarket evalStream hrMax hrew_bd hV_bd
    hstream] with ω_ev hbd
  simpa [Real.norm_eq_abs] using hbd

/-- `evalOptValue` is integrable with respect to `μ_ev`. -/
theorem integrable_evalOptValue [Finite L] [DecidableEq L] [MeasurableSpace Ω_ev]
    {μ_ev : Measure Ω_ev} [IsProbabilityMeasure μ_ev]
    (net : FluidNetworkData M L T) (K : ℕ) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    {rMax VMax : ℝ} (hY_ev : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l))
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h)
    (hrMax : 0 ≤ rMax)
    (hrew_bd : ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i| ≤ rMax)
    (hV_bd : ∀ m : M, |net.termVal m| ≤ VMax)
    (hstream : ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev)
    (hmeas : AEStronglyMeasurable (evalOptValue net initMarket evalStream K) μ_ev) :
    Integrable (evalOptValue net initMarket evalStream K) μ_ev :=
  (memLp_two_evalOptValue net K Y_ev initMarket evalStream hY_ev hnonneg hrMax hrew_bd hV_bd
    hstream hmeas).integrable one_le_two

/-- `policyValue` belongs to `L^2(μ_tr.prod μ_ev)`. -/
theorem memLp_two_policyValue [Finite L] [DecidableEq L] [MeasurableSpace Ω_tr]
    [MeasurableSpace Ω_ev] {μ_tr : Measure Ω_tr} {μ_ev : Measure Ω_ev}
    [IsProbabilityMeasure μ_tr] [IsProbabilityMeasure μ_ev]
    (net : FluidNetworkData M L T) (K : ℕ) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (lamHat : ℕ → Ω_tr → L → Fin T → ℝ) (What : ℕ → Ω_tr → M → ℕ → ℝ) (eps : ℕ → ℝ)
    {rMax VMax : ℝ} (hY_ev : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l))
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h)
    (hrMax : 0 ≤ rMax)
    (hrew_bd : ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i| ≤ rMax)
    (hV_bd : ∀ m : M, |net.termVal m| ≤ VMax)
    (hstream : ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev)
    (hmeas : AEStronglyMeasurable (policyValue net initMarket evalStream lamHat What eps K)
      (μ_tr.prod μ_ev)) :
    MemLp (policyValue net initMarket evalStream lamHat What eps K) 2 (μ_tr.prod μ_ev) := by
  have : Fintype L := Fintype.ofFinite L
  have htot_prod : MemLp (fun p : Ω_tr × Ω_ev ↦ totalArrivalCount net K Y_ev p.2) 2
      (μ_tr.prod μ_ev) :=
    (memLp_two_totalArrivalCount net K Y_ev hY_ev hnonneg).comp_measurePreserving
      (MeasureTheory.measurePreserving_snd (μ := μ_tr) (ν := μ_ev))
  have hg : MemLp (fun p : Ω_tr × Ω_ev ↦ rMax * totalArrivalCount net K Y_ev p.2 +
      |net.omega| * VMax * (K : ℝ)) 2 (μ_tr.prod μ_ev) :=
    (htot_prod.const_mul rMax).add (memLp_const _)
  refine hg.mono' hmeas ?_
  filter_upwards [ae_abs_policyValue_le net K Y_ev initMarket evalStream lamHat What eps hrMax
    hrew_bd hV_bd hstream] with p hbd
  simpa [Real.norm_eq_abs] using hbd

/-- `policyValue` is integrable with respect to `μ_tr.prod μ_ev`. -/
theorem integrable_policyValue [Finite L] [DecidableEq L] [MeasurableSpace Ω_tr]
    [MeasurableSpace Ω_ev] {μ_tr : Measure Ω_tr} {μ_ev : Measure Ω_ev}
    [IsProbabilityMeasure μ_tr] [IsProbabilityMeasure μ_ev]
    (net : FluidNetworkData M L T) (K : ℕ) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (lamHat : ℕ → Ω_tr → L → Fin T → ℝ) (What : ℕ → Ω_tr → M → ℕ → ℝ) (eps : ℕ → ℝ)
    {rMax VMax : ℝ} (hY_ev : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l))
    (hnonneg : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h)
    (hrMax : 0 ≤ rMax)
    (hrew_bd : ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i| ≤ rMax)
    (hV_bd : ∀ m : M, |net.termVal m| ≤ VMax)
    (hstream : ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev)
    (hmeas : AEStronglyMeasurable (policyValue net initMarket evalStream lamHat What eps K)
      (μ_tr.prod μ_ev)) :
    Integrable (policyValue net initMarket evalStream lamHat What eps K) (μ_tr.prod μ_ev) :=
  (memLp_two_policyValue net K Y_ev initMarket evalStream lamHat What eps hY_ev hnonneg hrMax
    hrew_bd hV_bd hstream hmeas).integrable one_le_two

/-- Pointwise feasibility implies `V^{π^ε}(K) ≤ V*(K)` in expectation. -/
theorem expectedPolicyValue_le_expectedOptValue [MeasurableSpace Ω_tr] [MeasurableSpace Ω_ev]
    {μ_tr : Measure Ω_tr} {μ_ev : Measure Ω_ev}
    [IsProbabilityMeasure μ_tr] [IsProbabilityMeasure μ_ev]
    (net : FluidNetworkData M L T) (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    (lamHat : ℕ → Ω_tr → L → Fin T → ℝ) (What : ℕ → Ω_tr → M → ℕ → ℝ) (eps : ℕ → ℝ) (K : ℕ)
    (hpol_int : Integrable (policyValue net initMarket evalStream lamHat What eps K)
      (μ_tr.prod μ_ev))
    (hopt_int : Integrable (evalOptValue net initMarket evalStream K) μ_ev) :
    expectedPolicyValue net μ_tr μ_ev initMarket evalStream lamHat What eps K ≤
      expectedOptValue net μ_ev initMarket evalStream K := by
  rw [expectedPolicyValue_def, expectedOptValue_def]
  have hopt_prod : Integrable (fun p : Ω_tr × Ω_ev ↦ evalOptValue net initMarket evalStream K p.2)
      (μ_tr.prod μ_ev) :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hopt_int).comp_measurePreserving
        (MeasureTheory.measurePreserving_snd (μ := μ_tr) (ν := μ_ev)))
  have hpt : ∀ p : Ω_tr × Ω_ev,
      policyValue net initMarket evalStream lamHat What eps K p ≤
        evalOptValue net initMarket evalStream K p.2 := fun p ↦ by
    rw [policyValue_apply, evalOptValue_apply, streamDualPricePolicy_def]
    exact jointPlanValue_le_optimalJointValue (isFeasibleJointPlan_runDualPricePolicy _ _ _ _ _ _)
  calc
    ∫ p, policyValue net initMarket evalStream lamHat What eps K p ∂(μ_tr.prod μ_ev)
      ≤ ∫ p, evalOptValue net initMarket evalStream K p.2 ∂(μ_tr.prod μ_ev) :=
        MeasureTheory.integral_mono hpol_int hopt_prod hpt
    _ = ∫ ω_ev, evalOptValue net initMarket evalStream K ω_ev ∂μ_ev := by
        rw [MeasureTheory.integral_prod _ hopt_prod]
        simp

end IntegrabilityAndLp

/-! ### Part 2: Theorem 2, Step 1 — Upper Bound on `V*(K)` -/

section FluidUpperBound

variable {M L Ω_ev : Type*} {T : ℕ}

/-- Exact non-asymptotic fluid upper bound on `V*(K)`:
`V*(K) ≤ K v_fluid + |ω| VMax initErr + δ_K K ∑_l μ_l(T)`. -/
theorem expectedOptValue_le_fluid_add_bound [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]
    [MeasurableSpace Ω_ev] {μ_ev : Measure Ω_ev} [IsProbabilityMeasure μ_ev]
    (net : FluidNetworkData M L T) (K : ℕ) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    {u : L → Fin T → ℝ} {d : FluidDualVars M L T} {zMin deltaK initErr VMax : ℝ}
    (hvalid : IsValidFluidNetwork net) (hu : IsFluidPrimalFeasible net u)
    (hd : IsFluidDualFeasible net d) (hcs : SatisfiesFluidCompSlack net u d)
    (hsub : IsSubcriticalFluid net u zMin)
    (hY_ev : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l))
    (hcell : ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ h : Fin T,
      ((Finset.univ.filter fun i : Fin (evalStream K ω_ev).1 ↦
          (evalStream K ω_ev).2.lane i = l ∧ (evalStream K ω_ev).2.hour i = h).card : ℝ) =
        cellArrivalCount net K Y_ev l h ω_ev)
    (htot : ∀ᵐ ω_ev ∂μ_ev, ((evalStream K ω_ev).1 : ℝ) = totalArrivalCount net K Y_ev ω_ev)
    (hdeltaK : 0 ≤ deltaK)
    (hrew : ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i -
        net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i)| ≤ deltaK)
    (hinit : (∑ m : M, |(initCount (initMarket K) m : ℝ) - (K : ℝ) * net.initMass m|) ≤ initErr)
    (hVMax : 0 ≤ VMax) (hV_bd : ∀ m : M, |net.termVal m| ≤ VMax)
    (hint : Integrable (evalOptValue net initMarket evalStream K) μ_ev) :
    expectedOptValue net μ_ev initMarket evalStream K ≤
      (K : ℝ) * fluidObj net u + |net.omega| * VMax * initErr +
        deltaK * (K : ℝ) * (∑ l : L, fluidCumArrival net l (T : ℝ)) := by
  have hvalid' := (isValidFluidNetwork_def net).1 hvalid
  have hflat : ∀ m : M, ∀ t : ℕ, t ≤ T → d.pot m t = net.omega * net.termVal m :=
    fun m _ ht ↦ pot_eq_omega_mul_termVal_of_subcritical hsub hcs m ht
  have hinit_sum : (∑ k : Fin K, net.termVal (initMarket K k)) =
      ∑ m : M, net.termVal m * (initCount (initMarket K) m : ℝ) := by
    rw [sum_group_by (initMarket K)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [initCount_def, ← sum_ite_one_eq_card, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : initMarket K k = m <;> simp [h]
  have hinit_bd : net.omega * (∑ k : Fin K, net.termVal (initMarket K k)) ≤
      (K : ℝ) * (∑ m : M, d.pot m 0 * net.initMass m) + |net.omega| * VMax * initErr := by
    have hpot0 : (∑ m : M, d.pot m 0 * net.initMass m) =
        net.omega * ∑ m : M, net.termVal m * net.initMass m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hflat m 0 (Nat.zero_le T)]; ring
    have hdiff : net.omega * (∑ k : Fin K, net.termVal (initMarket K k)) -
        (K : ℝ) * (∑ m : M, d.pot m 0 * net.initMass m) =
        net.omega * ∑ m : M, net.termVal m *
          ((initCount (initMarket K) m : ℝ) - (K : ℝ) * net.initMass m) := by
      rw [hinit_sum, hpot0, ← mul_assoc, mul_comm (K : ℝ) net.omega, mul_assoc, ← mul_sub,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have habs : |net.omega * ∑ m : M, net.termVal m *
          ((initCount (initMarket K) m : ℝ) - (K : ℝ) * net.initMass m)| ≤
        |net.omega| * VMax * initErr := by
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ m : M, VMax * |(initCount (initMarket K) m : ℝ) - (K : ℝ) * net.initMass m| :=
            Finset.sum_le_sum fun m _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hV_bd m) (abs_nonneg _)
        _ = VMax * ∑ m : M, |(initCount (initMarket K) m : ℝ) - (K : ℝ) * net.initMass m| := by
            rw [Finset.mul_sum]
        _ ≤ VMax * initErr := mul_le_mul_of_nonneg_left hinit hVMax
    linarith [(abs_le.mp habs).2]
  let g : Ω_ev → ℝ := fun ω_ev ↦
    ((K : ℝ) * (∑ m : M, d.pot m 0 * net.initMass m) + |net.omega| * VMax * initErr) +
      (∑ l : L, ∑ h : Fin T, cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h) +
      deltaK * totalArrivalCount net K Y_ev ω_ev
  have hg_ae : evalOptValue net initMarket evalStream K ≤ᵐ[μ_ev] g := by
    filter_upwards [hcell, htot] with ω_ev hcell_ω htot_ω
    have hpath := optimalJointValue_streamToScenario_le_fluidDual net (initMarket K)
      (evalStream K ω_ev).2 hd hflat hdeltaK (hrew ω_ev)
    rw [sum_loadDual_eq_sum_cell_card] at hpath
    have hsum_eq : (∑ l : L, ∑ h : Fin T,
        ((Finset.univ.filter fun i : Fin (evalStream K ω_ev).1 ↦
            (evalStream K ω_ev).2.lane i = l ∧ (evalStream K ω_ev).2.hour i = h).card : ℝ) *
          d.loadDual l h) =
        ∑ l : L, ∑ h : Fin T, cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h :=
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun h _ ↦ by rw [hcell_ω l h]
    rw [hsum_eq, htot_ω] at hpath
    dsimp only [g]
    rw [evalOptValue_apply]
    linarith
  have hint_cell : ∀ l : L, ∀ h : Fin T,
      Integrable (fun ω_ev ↦ cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h) μ_ev :=
    fun l h ↦ (integrable_cellArrivalCount net K Y_ev l h (hY_ev l) (hvalid'.2.2.1 l)).mul_const _
  have hint_inner : ∀ l : L, Integrable
      (fun ω_ev ↦ ∑ h : Fin T, cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h) μ_ev := by
    intro l
    induction (Finset.univ : Finset (Fin T)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
        convert (hint_cell l a).add ih using 1
        ext ω_ev
        exact Finset.sum_cons ha
  have hint_sum_cell : Integrable
      (fun ω_ev ↦ ∑ l : L, ∑ h : Fin T, cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h)
      μ_ev := by
    induction (Finset.univ : Finset L) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
        convert (hint_inner a).add ih using 1
        ext ω_ev
        exact Finset.sum_cons ha
  have hint_tot : Integrable (fun ω_ev ↦ deltaK * totalArrivalCount net K Y_ev ω_ev) μ_ev :=
    (integrable_totalArrivalCount net K Y_ev hY_ev hvalid'.2.2.1).const_mul deltaK
  have hint_g : Integrable g μ_ev := ((integrable_const _).add hint_sum_cell).add hint_tot
  have hint_cell_val : (∫ ω_ev, (∑ l : L, ∑ h : Fin T,
      cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h) ∂μ_ev) =
      (K : ℝ) * ∑ l : L, ∑ h : Fin T, d.loadDual l h * net.arrivalRate l h := by
    have hsum_l : ∀ s : Finset L,
        (∫ ω_ev, (∑ l ∈ s, ∑ h : Fin T,
          cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h) ∂μ_ev) =
        ∑ l ∈ s, ∫ ω_ev, (∑ h : Fin T,
          cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h) ∂μ_ev := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s' ha ih =>
          have hs'_int : Integrable (fun ω_ev ↦ ∑ l ∈ s', ∑ h : Fin T,
              cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h) μ_ev := by
            clear ih ha
            induction s' using Finset.cons_induction with
            | empty => simp
            | cons b t hb iht =>
                convert (hint_inner b).add iht using 1
                ext ω_ev
                exact Finset.sum_cons hb
          simp only [Finset.sum_cons]
          rw [integral_add (hint_inner a) hs'_int, ih]
    have hsum_h : ∀ (l : L) (s : Finset (Fin T)),
        (∫ ω_ev, (∑ h ∈ s, cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h) ∂μ_ev) =
        ∑ h ∈ s, ∫ ω_ev, cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h ∂μ_ev := by
      intro l s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s' ha ih =>
          have hs'_int : Integrable (fun ω_ev ↦ ∑ h ∈ s',
              cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h) μ_ev := by
            clear ih ha
            induction s' using Finset.cons_induction with
            | empty => simp
            | cons b t hb iht =>
                convert (hint_cell l b).add iht using 1
                ext ω_ev
                exact Finset.sum_cons hb
          simp only [Finset.sum_cons]
          rw [integral_add (hint_cell l a) hs'_int, ih]
    rw [hsum_l Finset.univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hsum_h l Finset.univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [integral_mul_const, integral_cellArrivalCount net K Y_ev l h (hY_ev l) (hvalid'.2.2.1 l)]
    ring
  have hobj_eq : fluidObj net u = fluidDualObj net d :=
    (fluidObj_eq_fluidDualObj_of_compSlack hu hd hcs).1
  rw [expectedOptValue_def]
  calc
    ∫ ω_ev, evalOptValue net initMarket evalStream K ω_ev ∂μ_ev
      ≤ ∫ ω_ev, g ω_ev ∂μ_ev := MeasureTheory.integral_mono_ae hint hint_g hg_ae
    _ = ((K : ℝ) * (∑ m : M, d.pot m 0 * net.initMass m) + |net.omega| * VMax * initErr) +
          (K : ℝ) * (∑ l : L, ∑ h : Fin T, d.loadDual l h * net.arrivalRate l h) +
          deltaK * ((K : ℝ) * ∑ l : L, fluidCumArrival net l (T : ℝ)) := by
        have h1 : ∫ ω_ev, g ω_ev ∂μ_ev =
            (∫ ω_ev, ((K : ℝ) * (∑ m : M, d.pot m 0 * net.initMass m) +
              |net.omega| * VMax * initErr +
              ∑ l : L, ∑ h : Fin T, cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h) ∂μ_ev) +
            ∫ ω_ev, deltaK * totalArrivalCount net K Y_ev ω_ev ∂μ_ev :=
          integral_add ((integrable_const _).add hint_sum_cell) hint_tot
        have h2 : (∫ ω_ev, ((K : ℝ) * (∑ m : M, d.pot m 0 * net.initMass m) +
              |net.omega| * VMax * initErr +
              ∑ l : L, ∑ h : Fin T, cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h) ∂μ_ev) =
            (∫ _ω_ev : Ω_ev, ((K : ℝ) * (∑ m : M, d.pot m 0 * net.initMass m) +
              |net.omega| * VMax * initErr) ∂μ_ev) +
            ∫ ω_ev, (∑ l : L, ∑ h : Fin T,
              cellArrivalCount net K Y_ev l h ω_ev * d.loadDual l h) ∂μ_ev :=
          integral_add (integrable_const _) hint_sum_cell
        rw [h1, h2, integral_const, probReal_univ, one_smul, hint_cell_val,
          integral_const_mul, integral_totalArrivalCount net K Y_ev hY_ev hvalid'.2.2.1]
    _ = (K : ℝ) * fluidObj net u + |net.omega| * VMax * initErr +
          deltaK * (K : ℝ) * (∑ l : L, fluidCumArrival net l (T : ℝ)) := by
        rw [hobj_eq, fluidDualObj_def]; ring

/-- Asymptotic fluid upper bound (Theorem 2, Step 1): `V*(K) ≤ K v_fluid + o(K)`. -/
theorem expectedOptValue_le_fluid_add_oK [Fintype M] [DecidableEq M] [Fintype L] [DecidableEq L]
    [MeasurableSpace Ω_ev] {μ_ev : Measure Ω_ev} [IsProbabilityMeasure μ_ev]
    (net : FluidNetworkData M L T) (Y_ev : L → ℝ → Ω_ev → ℝ)
    (initMarket : ∀ K : ℕ, Fin K → M)
    (evalStream : ℕ → Ω_ev → Σ N : ℕ, ArrivalStream M L T N)
    {u : L → Fin T → ℝ} {d : FluidDualVars M L T} {zMin initErr : ℝ} {delta : ℕ → ℝ}
    (hvalid : IsValidFluidNetwork net) (hu : IsFluidPrimalFeasible net u)
    (hd : IsFluidDualFeasible net d) (hcs : SatisfiesFluidCompSlack net u d)
    (hsub : IsSubcriticalFluid net u zMin)
    (hY_ev : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ_ev (Y_ev l))
    (hstream : ∀ K : ℕ, ∀ᵐ ω_ev ∂μ_ev, ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      streamLaneArrivals (evalStream K ω_ev).2 l t = laneCount net K Y_ev l t ω_ev)
    (hdelta_nn : ∀ᶠ K : ℕ in Filter.atTop, 0 ≤ delta K)
    (hdelta_tend : Tendsto delta Filter.atTop (𝓝 0))
    (hrew : ∀ K : ℕ, ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i -
        net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i)| ≤ delta K)
    (hinit : ∀ᶠ K : ℕ in Filter.atTop,
      (∑ m : M, |(initCount (initMarket K) m : ℝ) - (K : ℝ) * net.initMass m|) ≤ initErr)
    (hmeas_opt : ∀ K : ℕ, AEStronglyMeasurable (evalOptValue net initMarket evalStream K) μ_ev) :
    ∀ ε > 0, ∀ᶠ K : ℕ in Filter.atTop,
      expectedOptValue net μ_ev initMarket evalStream K ≤
        (K : ℝ) * fluidObj net u + ε * (K : ℝ) := by
  have hvalid' := (isValidFluidNetwork_def net).1 hvalid
  let VMax : ℝ := ∑ m : M, |net.termVal m|
  have hVMax : 0 ≤ VMax := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hV_bd : ∀ m : M, |net.termVal m| ≤ VMax := fun m ↦
    Finset.single_le_sum (f := fun m' : M ↦ |net.termVal m'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ m)
  let rMax : ℝ := (∑ l : L, ∑ h : Fin T, |net.meanReward l h|) + 1
  have hrMax : 0 ≤ rMax := by
    dsimp [rMax]
    linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦
      Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) ↦ abs_nonneg (net.meanReward l h)]
  have hmean_bd : ∀ l : L, ∀ h : Fin T, |net.meanReward l h| ≤ rMax - 1 := fun l h ↦ by
    dsimp [rMax]
    have h1 : |net.meanReward l h| ≤ ∑ h' : Fin T, |net.meanReward l h'| :=
      Finset.single_le_sum (f := fun h' : Fin T ↦ |net.meanReward l h'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ h)
    have h2 : (∑ h' : Fin T, |net.meanReward l h'|) ≤
        ∑ l' : L, ∑ h' : Fin T, |net.meanReward l' h'| :=
      Finset.single_le_sum (f := fun l' : L ↦ ∑ h' : Fin T, |net.meanReward l' h'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
    linarith
  let C_arr : ℝ := ∑ l : L, fluidCumArrival net l (T : ℝ)
  have hC_arr_nn : 0 ≤ C_arr := Finset.sum_nonneg fun l _ ↦
    fluidCumArrival_nonneg net l (hvalid'.2.2.1 l) (T : ℝ)
  have hdelta_le1 : ∀ᶠ K : ℕ in Filter.atTop, delta K ≤ 1 :=
    (hdelta_tend.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  intro ε hε
  have herr_tend : Tendsto (fun K : ℕ ↦
      |net.omega| * VMax * initErr / (K : ℝ) + delta K * C_arr) Filter.atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ ↦ |net.omega| * VMax * initErr / (K : ℝ)) Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun K : ℕ ↦ delta K * C_arr) Filter.atTop (𝓝 0) := by
      simpa using hdelta_tend.mul_const C_arr
    simpa using h1.add h2
  filter_upwards [hdelta_nn, hdelta_le1, hinit, eventually_ge_atTop (1 : ℕ),
    herr_tend.eventually (Iio_mem_nhds hε)] with K hδ_nn hδ_1 hinitK hK1 herr
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hrew_bd : ∀ ω_ev : Ω_ev, ∀ i : Fin (evalStream K ω_ev).1,
      |(evalStream K ω_ev).2.reward i| ≤ rMax := fun ω_ev i ↦ by
    have h1 := hrew K ω_ev i
    have h2 := hmean_bd ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i)
    have h3 := abs_add_le
      ((evalStream K ω_ev).2.reward i -
        net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i))
      (net.meanReward ((evalStream K ω_ev).2.lane i) ((evalStream K ω_ev).2.hour i))
    rw [sub_add_cancel] at h3
    linarith
  have hint := integrable_evalOptValue net K Y_ev initMarket evalStream hY_ev hvalid'.2.2.1
    hrMax hrew_bd hV_bd (hstream K) (hmeas_opt K)
  have hbd := expectedOptValue_le_fluid_add_bound net K Y_ev initMarket evalStream hvalid hu hd
    hcs hsub hY_ev
    (ae_cellCount_eq_cellArrivalCount net K Y_ev evalStream hY_ev hvalid'.2.2.1 (hstream K))
    (ae_arrivalCount_eq_totalArrivalCount net K Y_ev evalStream (hstream K))
    hδ_nn (hrew K) hinitK hVMax hV_bd hint
  have hmul : |net.omega| * VMax * initErr + delta K * (K : ℝ) * C_arr ≤ ε * (K : ℝ) := by
    have h := (mul_lt_mul_of_pos_right herr hKpos).le
    have hrew_lhs : (|net.omega| * VMax * initErr / (K : ℝ) + delta K * C_arr) * (K : ℝ) =
        |net.omega| * VMax * initErr + delta K * (K : ℝ) * C_arr := by
      field_simp [hKpos.ne']
    linarith
  linarith

end FluidUpperBound


end Papers.arxiv_2607_16891

end
