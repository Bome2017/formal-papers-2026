module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswin Chandrasekaran, "Latency-Aware Bid
   Acceptance under Operational Feasibility: A Public Benchmark with Hindsight Ceilings",
   arXiv:2607.07343 (v1), https://arxiv.org/abs/2607.07343v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07343.Formulation
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lagrangian-per-Truck Information Relaxation

This module formalizes the Lagrangian-per-truck decomposition ceiling from Section 5.3 of
`arXiv:2607.07343v1`, retaining per-truck operational feasibility while dualizing the
cross-truck single-assignment coupling constraint.

## Main declarations

- `SingleTruckSchedule`, `zeroSchedule`, `PerTruckFeasibleSet`, `JointSchedule`,
  `IsJointFeasible`, `truckScheduleReward`, `jointScheduleReward`, `offlineJointOpt`:
  per-truck schedules, joint capacity constraints, and offline hindsight optimum.
- `operationalPerTruckFeasSet`, `scenarioValue_le_offlineJointOpt_operational`: upper bound on
  closed-loop MDP policies over operational HOS/window dynamics.
- `truckLagrangianVal`, `lagrangianBound`, `expectedLagrangian`: per-truck sub-MDP value and
  Lagrangian dual objective.
- `prop_lagrangian_weak_duality`, `prop_lagrangian_convex`, `prop_lagrangian_coercive`,
  `prop_lagrangian_exists_minimizer`: weak duality, convexity, coercivity on the non-negative
  orthant, and attainment of the dual infimum.
- `lagrangianSubgradient`, `projectedSubgradientStep`, `lagrangian_le_posProfit_bound`:
  subgradient characterization, projected subgradient update, and dominance over the
  positive-profit relaxation.
- `lagrangian_nonvacuity_witness`: concrete 2-truck, 2-load verification of strict duality gap at
  zero duals and tight attainment at optimal non-negative duals.

## Source correspondence

- Section 5.3 (`subsec:lagrangian`, `prop:lagrangian`): `truckLagrangianVal`, `lagrangianBound`,
  `expectedLagrangian`, `prop_lagrangian_weak_duality`, `prop_lagrangian_convex`,
  `prop_lagrangian_coercive`, `prop_lagrangian_exists_minimizer`, `lagrangianSubgradient`,
  `projectedSubgradientStep`, `lagrangian_le_posProfit_bound`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2607_07343

open MeasureTheory

public section

/-- Binary acceptance schedule for a single truck across `N` tendered loads. -/
abbrev SingleTruckSchedule (N : ℕ) := Fin N → Bool

/-- Idle single-truck schedule rejecting all `N` tendered loads. -/
def zeroSchedule (N : ℕ) : SingleTruckSchedule N := fun _ ↦ false

lemma zeroSchedule_def (N : ℕ) : zeroSchedule N = fun _ ↦ false := by unfold zeroSchedule; rfl

@[simp] lemma zeroSchedule_apply (N : ℕ) (t : Fin N) : zeroSchedule N t = false := by
  rw [zeroSchedule_def]

/-- Collection of per-truck feasible single-truck schedules for a fleet of `K` trucks. -/
abbrev PerTruckFeasibleSet (N K : ℕ) := Fin K → Finset (SingleTruckSchedule N)

/-- Joint binary acceptance schedule `a = (a^(1), …, a^(K))` across `K` trucks and `N` loads. -/
abbrev JointSchedule (N K : ℕ) := Fin K → SingleTruckSchedule N

/-- Jointly idle schedule in which every truck rejects every load. -/
def zeroJointSchedule (N K : ℕ) : JointSchedule N K := fun _ ↦ zeroSchedule N

lemma zeroJointSchedule_def (N K : ℕ) : zeroJointSchedule N K = fun _ ↦ zeroSchedule N := by
  unfold zeroJointSchedule; rfl

@[simp] lemma zeroJointSchedule_apply (N K : ℕ) (k : Fin K) (t : Fin N) :
    zeroJointSchedule N K k t = false := by
  rw [zeroJointSchedule_def]; exact zeroSchedule_apply N t

/-- Single-truck total reward `∑_t a^(k)_t r^(k)_t + ω V(ℓ^(k)_T)` on schedule `a`. -/
noncomputable def truckScheduleReward {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (k : Fin K) (a : SingleTruckSchedule N) : ℝ :=
  (∑ t : Fin N, if a t then loadReward k t else 0) + params.terminalWeight * valFn (endMarket k a)

lemma truckScheduleReward_def {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (k : Fin K) (a : SingleTruckSchedule N) :
    truckScheduleReward params valFn loadReward endMarket k a =
      (∑ t : Fin N, if a t then loadReward k t else 0) +
        params.terminalWeight * valFn (endMarket k a) := by unfold truckScheduleReward; rfl

lemma truckScheduleReward_zero {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (initMarket : Fin K → Market)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (hEndZero : ∀ k, endMarket k (zeroSchedule N) = initMarket k) (k : Fin K) :
    truckScheduleReward params valFn loadReward endMarket k (zeroSchedule N) =
      params.terminalWeight * valFn (initMarket k) := by
  simp [truckScheduleReward_def, hEndZero k]

/-- A joint schedule is feasible if every truck chooses a schedule in its feasible set and each
tendered load is assigned to at most one truck (`∑_k a^(k)_t ≤ 1`). -/
def IsJointFeasible {N K : ℕ} (feasSet : PerTruckFeasibleSet N K) (a : JointSchedule N K) : Prop :=
  (∀ k : Fin K, a k ∈ feasSet k) ∧ ∀ t : Fin N, (∑ k : Fin K, if a k t then (1 : ℝ) else 0) ≤ 1

lemma IsJointFeasible_def {N K : ℕ}
    (feasSet : PerTruckFeasibleSet N K) (a : JointSchedule N K) :
    IsJointFeasible feasSet a ↔
      (∀ k : Fin K, a k ∈ feasSet k) ∧
        ∀ t : Fin N, (∑ k : Fin K, if a k t then (1 : ℝ) else 0) ≤ 1 := by
  unfold IsJointFeasible; rfl

lemma isJointFeasible_zero {N K : ℕ} {feasSet : PerTruckFeasibleSet N K}
    (hZero : ∀ k, zeroSchedule N ∈ feasSet k) :
    IsJointFeasible feasSet (zeroJointSchedule N K) := by
  rw [IsJointFeasible_def]; exact ⟨hZero, fun t ↦ by simp⟩

/-- Total fleet reward `∑_k (∑_t a^(k)_t r^(k)_t + ω V(ℓ^(k)_T))` of a joint schedule. -/
noncomputable def jointScheduleReward {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (a : JointSchedule N K) : ℝ :=
  ∑ k : Fin K, truckScheduleReward params valFn loadReward endMarket k (a k)

lemma jointScheduleReward_def {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (a : JointSchedule N K) :
    jointScheduleReward params valFn loadReward endMarket a =
      ∑ k : Fin K, truckScheduleReward params valFn loadReward endMarket k (a k) := by
  unfold jointScheduleReward; rfl

lemma jointScheduleReward_zero {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (initMarket : Fin K → Market)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (hEndZero : ∀ k, endMarket k (zeroSchedule N) = initMarket k) :
    jointScheduleReward params valFn loadReward endMarket (zeroJointSchedule N K) =
      ∑ k : Fin K, params.terminalWeight * valFn (initMarket k) := by
  simp [jointScheduleReward_def, zeroJointSchedule_def,
    truckScheduleReward_zero params valFn initMarket loadReward endMarket hEndZero]

/-- Offline hindsight optimum over all jointly feasible schedules. -/
noncomputable def offlineJointOpt {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) : ℝ :=
  sSup { v : ℝ | ∃ a : JointSchedule N K, IsJointFeasible feasSet a ∧
    v = jointScheduleReward params valFn loadReward endMarket a }

lemma offlineJointOpt_def {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) :
    offlineJointOpt params valFn loadReward endMarket feasSet =
      sSup { v : ℝ | ∃ a : JointSchedule N K, IsJointFeasible feasSet a ∧
        v = jointScheduleReward params valFn loadReward endMarket a } := by
  unfold offlineJointOpt; rfl

lemma jointScheduleReward_le_offlineJointOpt {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) {a : JointSchedule N K} (ha : IsJointFeasible feasSet a) :
    jointScheduleReward params valFn loadReward endMarket a ≤
      offlineJointOpt params valFn loadReward endMarket feasSet := by
  rw [offlineJointOpt_def]
  refine le_csSup ⟨∑ a' : JointSchedule N K,
    |jointScheduleReward params valFn loadReward endMarket a'|, ?_⟩ ⟨a, ha, rfl⟩
  rintro v ⟨a', _, rfl⟩
  exact le_trans (le_abs_self _) (Finset.single_le_sum
    (f := fun x ↦ |jointScheduleReward params valFn loadReward endMarket x|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a'))

lemma offlineJointOpt_le {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    {feasSet : PerTruckFeasibleSet N K} (hZero : ∀ k, zeroSchedule N ∈ feasSet k)
    {B : ℝ} (hB : ∀ a : JointSchedule N K, IsJointFeasible feasSet a →
      jointScheduleReward params valFn loadReward endMarket a ≤ B) :
    offlineJointOpt params valFn loadReward endMarket feasSet ≤ B := by
  rw [offlineJointOpt_def]
  refine csSup_le ⟨_, ⟨zeroJointSchedule N K, isJointFeasible_zero hZero, rfl⟩⟩ ?_
  rintro v ⟨a, ha, rfl⟩; exact hB a ha

/-- Realized single-truck net profit `p - c_lin - c_ph m^p_dh - c_Y (Y^p + Y^d)` on load `ℓ`. -/
noncomputable def singleTruckLoadReward {Market : Type*}
    (params : FleetParams Market) (ℓ : LoadTender Market) : ℝ :=
  ℓ.price - ℓ.linehaulCost - params.deadheadCostPerMile * params.deadheadMiles ℓ.origin -
    params.yardCostPerHour * (ℓ.pickupYardDelay + ℓ.deliveryYardDelay)

lemma singleTruckLoadReward_def {Market : Type*}
    (params : FleetParams Market) (ℓ : LoadTender Market) :
    singleTruckLoadReward params ℓ =
      ℓ.price - ℓ.linehaulCost - params.deadheadCostPerMile * params.deadheadMiles ℓ.origin -
        params.yardCostPerHour * (ℓ.pickupYardDelay + ℓ.deliveryYardDelay) := by
  unfold singleTruckLoadReward; rfl

/-- Simulate a single truck along a tender stream under binary schedule `a`, returning `some uT`
with terminal truck state `uT` if every accepted load satisfies `evalCandidateTruck`, or `none`
otherwise. -/
noncomputable def runSingleTruckStream {Market : Type*} [DecidableEq Market]
    (params : FleetParams Market) (u : TruckState Market) :
    (stream : List (LoadTender Market × ℝ)) → SingleTruckSchedule stream.length →
      Option (TruckState Market)
  | [], _ => some u
  | (ℓ, _) :: rest, a =>
    let tail : SingleTruckSchedule rest.length := fun j ↦ a j.succ
    if a 0 then
      match evalCandidateTruck params u ℓ with
      | none => none
      | some (_, u') => runSingleTruckStream params u' rest tail
    else runSingleTruckStream params u rest tail

private lemma runSingleTruckStream_zero {Market : Type*} [DecidableEq Market]
    (params : FleetParams Market) (u : TruckState Market) :
    ∀ (stream : List (LoadTender Market × ℝ)),
      runSingleTruckStream params u stream (zeroSchedule stream.length) = some u
  | [] => rfl
  | _ :: rest => runSingleTruckStream_zero params u rest

private lemma streamValue_le_offline_aux {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K)
    (hPen : 0 ≤ params.failurePenalty) :
    ∀ (stream : List (LoadTender Market × ℝ)) (F : FleetState Market K),
      ∃ a : JointSchedule stream.length K,
        (∀ k : Fin K, (runSingleTruckStream params (F k) stream (a k)).isSome) ∧
        (∀ t : Fin stream.length, (∑ k : Fin K, if a k t then (1 : ℝ) else 0) ≤ 1) ∧
        streamValue params valFn π F stream ≤
          ∑ k : Fin K, ((∑ t : Fin stream.length,
            if a k t then singleTruckLoadReward params (stream[t].1) else 0) +
            params.terminalWeight *
              valFn ((runSingleTruckStream params (F k) stream (a k)).getD (F k)).market)
  | [], F => by
    refine ⟨zeroJointSchedule 0 K, fun _ ↦ rfl, fun t ↦ Fin.elim0 t, ?_⟩
    rw [streamValue_nil, terminalReward_def, Finset.mul_sum]; simp [runSingleTruckStream]
  | (ℓ, t) :: rest, F => by
    rw [streamValue_cons]; dsimp only
    set s : SystemState Market K := { fleet := F, load := ℓ, time := t }
    set q := π.acceptProb s
    let rhs (a : JointSchedule (rest.length + 1) K) : ℝ :=
      ∑ k : Fin K, ((∑ i : Fin (rest.length + 1),
        if a k i then singleTruckLoadReward params (((ℓ, t) :: rest)[i].1) else 0) +
        params.terminalWeight *
          valFn ((runSingleTruckStream params (F k) ((ℓ, t) :: rest) (a k)).getD (F k)).market)
    obtain ⟨aF, hValidF, hCapF, hValF⟩ := streamValue_le_offline_aux params valFn π hPen rest F
    let extFalse : JointSchedule (rest.length + 1) K := fun k ↦ Fin.cases false (aF k)
    have hExtFalseBound : stepReward params s false +
        streamValue params valFn π (stepFleet params s false) rest ≤ rhs extFalse := by
      rw [stepReward_false, stepFleet_false, zero_add]
      refine le_trans hValF (Finset.sum_le_sum fun k _ ↦ ?_)
      simp only [extFalse, Fin.sum_univ_succ, Fin.cases_zero, Bool.false_eq_true, ↓reduceIte,
        Fin.cases_succ, zero_add, runSingleTruckStream]
      exact le_rfl
    have hExtFalseValid : ∀ k, (runSingleTruckStream params (F k) ((ℓ, t) :: rest)
        (extFalse k)).isSome := fun k ↦ by simpa [extFalse, runSingleTruckStream] using hValidF k
    have hExtFalseCap : ∀ i, (∑ k : Fin K, if extFalse k i then (1 : ℝ) else 0) ≤ 1 :=
      fun i ↦ Fin.cases (by simp [extFalse]) (fun j ↦ hCapF j) i
    have hq0 : 0 ≤ q := π.nonneg s
    have hq1 : 0 ≤ 1 - q := sub_nonneg.mpr (π.le_one s)
    by_cases hOk : (feasibilityMap params F ℓ).ok = true
    · obtain ⟨kStar, uNew, tP, _, hNextFleet, hEvalK, _⟩ := feasibilityMap_ok_spec params F ℓ hOk
      let F' := Function.update F kStar uNew
      obtain ⟨aT, hValidT, hCapT, hValT⟩ := streamValue_le_offline_aux params valFn π hPen rest F'
      let extTrue : JointSchedule (rest.length + 1) K :=
        fun k ↦ Fin.cases (decide (k = kStar)) (aT k)
      have hExtTrueValid : ∀ k,
          (runSingleTruckStream params (F k) ((ℓ, t) :: rest) (extTrue k)).isSome := by
        intro k; by_cases hk : k = kStar
        · subst hk; simpa [extTrue, F', runSingleTruckStream, hEvalK] using hValidT k
        · simpa [extTrue, F', hk, runSingleTruckStream] using hValidT k
      have hExtTrueCap : ∀ i, (∑ k : Fin K, if extTrue k i then (1 : ℝ) else 0) ≤ 1 :=
        fun i ↦ Fin.cases (by simp [extTrue]) (fun j ↦ hCapT j) i
      have hExtTrueBound : stepReward params s true +
          streamValue params valFn π (stepFleet params s true) rest ≤ rhs extTrue := by
        have hStepT : stepFleet params s true = F' := by
          rw [stepFleet_def]; simp [s, hNextFleet, F']
        rw [stepReward_true_of_ok params s hOk, ← singleTruckLoadReward_def, hStepT]
        have hTermEq : ∀ k : Fin K,
            ((∑ i : Fin (rest.length + 1),
              if extTrue k i then singleTruckLoadReward params (((ℓ, t) :: rest)[i].1) else 0) +
              params.terminalWeight * valFn ((runSingleTruckStream params (F k) ((ℓ, t) :: rest)
                (extTrue k)).getD (F k)).market) =
            (if k = kStar then singleTruckLoadReward params ℓ else 0) +
              ((∑ j : Fin rest.length,
                if aT k j then singleTruckLoadReward params (rest[j].1) else 0) +
                params.terminalWeight *
                  valFn ((runSingleTruckStream params (F' k) rest (aT k)).getD (F' k)).market) := by
          intro k
          have hHead : ((ℓ, t) :: rest)[(0 : Fin (rest.length + 1))].1 = ℓ := rfl
          have hTail : ∀ j : Fin rest.length,
              ((ℓ, t) :: rest)[j.succ].1 = rest[j].1 := fun _ ↦ rfl
          by_cases hk : k = kStar
          · subst hk; have hv := hValidT k
            simp only [F', Function.update_self] at hv ⊢
            cases hRun : runSingleTruckStream params uNew rest (aT k) with
            | none => simp [hRun] at hv
            | some uEnd =>
              simp only [extTrue, Fin.sum_univ_succ, Fin.cases_zero, decide_true, ↓reduceIte,
                hHead, Fin.cases_succ, hTail, runSingleTruckStream, hEvalK, hRun,
                Option.getD_some]
              ring
          · have hUpd : F' k = F k := Function.update_of_ne hk uNew F
            simp only [extTrue, hUpd, hk, Fin.sum_univ_succ, Fin.cases_zero, decide_false,
              Bool.false_eq_true, ↓reduceIte, Fin.cases_succ, hTail, zero_add,
              runSingleTruckStream]
        dsimp only [rhs]; simp_rw [hTermEq, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact add_le_add_right
          (by simpa [Finset.sum_add_distrib] using hValT) (singleTruckLoadReward params ℓ)
      set vT := stepReward params s true + streamValue params valFn π (stepFleet params s true) rest
      set vF := stepReward params s false +
        streamValue params valFn π (stepFleet params s false) rest
      by_cases hBranch : vT ≤ vF
      · refine ⟨extFalse, hExtFalseValid, hExtFalseCap, ?_⟩
        calc q * vT + (1 - q) * vF ≤ q * vF + (1 - q) * vF := by gcongr
          _ = vF := by ring
          _ ≤ rhs extFalse := hExtFalseBound
      · push Not at hBranch
        refine ⟨extTrue, hExtTrueValid, hExtTrueCap, ?_⟩
        calc q * vT + (1 - q) * vF ≤ q * vT + (1 - q) * vT := by gcongr
          _ = vT := by ring
          _ ≤ rhs extTrue := hExtTrueBound
    · have hNotOk : (feasibilityMap params s.fleet s.load).ok = false :=
        Bool.eq_false_iff.mpr hOk
      set vF := stepReward params s false +
        streamValue params valFn π (stepFleet params s false) rest
      refine ⟨extFalse, hExtFalseValid, hExtFalseCap, ?_⟩
      have hBranch : -params.failurePenalty + streamValue params valFn π F rest ≤ vF := by
        dsimp [vF]; rw [stepReward_false, stepFleet_false]; linarith
      rw [stepFleet_eq_of_infeasible params s hNotOk true,
        stepReward_true_of_infeasible params s hNotOk]
      calc q * (-params.failurePenalty + streamValue params valFn π F rest) + (1 - q) * vF
        _ ≤ q * vF + (1 - q) * vF := by gcongr
        _ = vF := by ring
        _ ≤ rhs extFalse := hExtFalseBound

/-- Operational per-truck feasible set on scenario `ξ`: schedules `a` under which every accepted
load satisfies truck `k`'s HOS, reach, and appointment-window dynamics. -/
noncomputable def operationalPerTruckFeasSet {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (ξ : Scenario Market K) :
    PerTruckFeasibleSet ξ.tenders.length K :=
  fun k ↦ Finset.univ.filter fun a ↦
    (runSingleTruckStream params (ξ.initFleet k) ξ.tenders a).isSome

lemma zeroSchedule_mem_operationalPerTruckFeasSet {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (ξ : Scenario Market K) (k : Fin K) :
    zeroSchedule ξ.tenders.length ∈ operationalPerTruckFeasSet params ξ k := by
  simp [operationalPerTruckFeasSet, runSingleTruckStream_zero]

/-- Terminal market of truck `k` under schedule `a` on scenario `ξ`. -/
noncomputable def operationalEndMarket {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (ξ : Scenario Market K)
    (k : Fin K) (a : SingleTruckSchedule ξ.tenders.length) : Market :=
  ((runSingleTruckStream params (ξ.initFleet k) ξ.tenders a).getD (ξ.initFleet k)).market

/-- Any closed-loop policy's scenario value `J(π, ξ)` is bounded above by the offline joint
optimum over operationally feasible per-truck schedules. -/
theorem scenarioValue_le_offlineJointOpt_operational {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K)
    (ξ : Scenario Market K) (hPen : 0 ≤ params.failurePenalty) :
    scenarioValue params valFn π ξ ≤
      offlineJointOpt params valFn
        (fun _ (t : Fin ξ.tenders.length) ↦ singleTruckLoadReward params (ξ.tenders[t].1))
        (operationalEndMarket params ξ) (operationalPerTruckFeasSet params ξ) := by
  rw [scenarioValue_def]
  obtain ⟨a, hValid, hCap, hBound⟩ :=
    streamValue_le_offline_aux params valFn π hPen ξ.tenders ξ.initFleet
  have hFeas : IsJointFeasible (operationalPerTruckFeasSet params ξ) a := by
    rw [IsJointFeasible_def]; exact ⟨fun k ↦ by simp [operationalPerTruckFeasSet, hValid k], hCap⟩
  refine le_trans hBound ?_
  simpa [jointScheduleReward_def, truckScheduleReward_def, operationalEndMarket] using
    jointScheduleReward_le_offlineJointOpt params valFn
      (fun _ (t : Fin ξ.tenders.length) ↦ singleTruckLoadReward params (ξ.tenders[t].1))
      (operationalEndMarket params ξ) (operationalPerTruckFeasSet params ξ) hFeas

/-- Per-truck Lagrangian sub-MDP value `V^k_λ(u^(k)_0) = max_{a^(k)} (∑_t a^(k)_t (r^(k)_t - λ_t)
+ ω V(ℓ^(k)_T))` (Eq. (8)). -/
noncomputable def truckLagrangianVal {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k)
    (k : Fin K) (lam : Fin N → ℝ) : ℝ :=
  (feasSet k).sup' ⟨zeroSchedule N, hZero k⟩ fun a ↦
    (∑ t : Fin N, if a t then loadReward k t - lam t else 0) +
      params.terminalWeight * valFn (endMarket k a)

lemma truckLagrangianVal_def {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k)
    (k : Fin K) (lam : Fin N → ℝ) :
    truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam =
      (feasSet k).sup' ⟨zeroSchedule N, hZero k⟩ fun a ↦
        (∑ t : Fin N, if a t then loadReward k t - lam t else 0) +
          params.terminalWeight * valFn (endMarket k a) := by unfold truckLagrangianVal; rfl

lemma le_truckLagrangianVal {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k)
    (k : Fin K) (lam : Fin N → ℝ) {a : SingleTruckSchedule N} (ha : a ∈ feasSet k) :
    (∑ t : Fin N, if a t then loadReward k t - lam t else 0) +
        params.terminalWeight * valFn (endMarket k a) ≤
      truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam := by
  rw [truckLagrangianVal_def]
  exact Finset.le_sup' (f := fun a ↦
    (∑ t : Fin N, if a t then loadReward k t - lam t else 0) +
      params.terminalWeight * valFn (endMarket k a)) ha

lemma truckLagrangianVal_le {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k)
    (k : Fin K) (lam : Fin N → ℝ) {B : ℝ}
    (hB : ∀ a ∈ feasSet k, (∑ t : Fin N, if a t then loadReward k t - lam t else 0) +
      params.terminalWeight * valFn (endMarket k a) ≤ B) :
    truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam ≤ B := by
  rw [truckLagrangianVal_def]; exact Finset.sup'_le _ _ hB

/-- Pathwise Lagrangian-per-truck upper bound `L(λ; ξ) = ∑_t λ_t + ∑_k V^k_λ(u^(k)_0)`
(Eq. (7)). -/
noncomputable def lagrangianBound {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k)
    (lam : Fin N → ℝ) : ℝ :=
  (∑ t : Fin N, lam t) +
    ∑ k : Fin K, truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam

lemma lagrangianBound_def {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k)
    (lam : Fin N → ℝ) :
    lagrangianBound params valFn loadReward endMarket feasSet hZero lam =
      (∑ t : Fin N, lam t) +
        ∑ k : Fin K, truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam := by
  unfold lagrangianBound; rfl

/-- Expected Lagrangian-per-truck upper bound `L(λ) = 𝔼_ξ[L(λ; ξ)]`. -/
noncomputable def expectedLagrangian {Ω Market : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (ℙ : Measure Ω) (params : FleetParams Market) (valFn : Market → ℝ)
    (loadRewardOf : Ω → Fin K → Fin N → ℝ)
    (endMarketOf : Ω → Fin K → SingleTruckSchedule N → Market)
    (feasSetOf : Ω → PerTruckFeasibleSet N K)
    (hZeroOf : ∀ ω k, zeroSchedule N ∈ feasSetOf ω k) (lam : Fin N → ℝ) : ℝ :=
  ∫ ω, lagrangianBound params valFn (loadRewardOf ω) (endMarketOf ω)
    (feasSetOf ω) (hZeroOf ω) lam ∂ℙ

lemma expectedLagrangian_def {Ω Market : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (ℙ : Measure Ω) (params : FleetParams Market) (valFn : Market → ℝ)
    (loadRewardOf : Ω → Fin K → Fin N → ℝ)
    (endMarketOf : Ω → Fin K → SingleTruckSchedule N → Market)
    (feasSetOf : Ω → PerTruckFeasibleSet N K)
    (hZeroOf : ∀ ω k, zeroSchedule N ∈ feasSetOf ω k) (lam : Fin N → ℝ) :
    expectedLagrangian ℙ params valFn loadRewardOf endMarketOf feasSetOf hZeroOf lam =
      ∫ ω, lagrangianBound params valFn (loadRewardOf ω) (endMarketOf ω)
        (feasSetOf ω) (hZeroOf ω) lam ∂ℙ := by unfold expectedLagrangian; rfl

/-- Pathwise weak duality: for any `λ ≥ 0`, `offlineJointOpt ≤ L(λ; ξ)`. -/
theorem offlineJointOpt_le_lagrangianBound {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k)
    {lam : Fin N → ℝ} (hLam : ∀ t : Fin N, 0 ≤ lam t) :
    offlineJointOpt params valFn loadReward endMarket feasSet ≤
      lagrangianBound params valFn loadReward endMarket feasSet hZero lam := by
  refine offlineJointOpt_le params valFn loadReward endMarket hZero fun a ha ↦ ?_
  rw [IsJointFeasible_def] at ha; rw [jointScheduleReward_def, lagrangianBound_def]
  have hPerTruck : ∀ k : Fin K, truckScheduleReward params valFn loadReward endMarket k (a k) ≤
      truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam +
        ∑ t : Fin N, if a k t then lam t else 0 := fun k ↦ by
    have h1 := le_truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam (ha.1 k)
    rw [truckScheduleReward_def]
    have hSplit : (∑ t : Fin N, if a k t then loadReward k t - lam t else 0) +
        (∑ t : Fin N, if a k t then lam t else 0) =
        ∑ t : Fin N, if a k t then loadReward k t else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by by_cases hat : a k t <;> simp [hat]
    linarith
  have hTruckSum : (∑ k : Fin K, truckScheduleReward params valFn loadReward endMarket k (a k)) ≤
      (∑ k : Fin K, truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam) +
        ∑ t : Fin N, lam t * (∑ k : Fin K, if a k t then (1 : ℝ) else 0) := by
    calc ∑ k : Fin K, truckScheduleReward params valFn loadReward endMarket k (a k)
      _ ≤ ∑ k : Fin K, (truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam +
            ∑ t : Fin N, if a k t then lam t else 0) := Finset.sum_le_sum fun k _ ↦ hPerTruck k
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by by_cases hat : a k t <;> simp [hat]
  have hCapPenalty :
      (∑ t : Fin N, lam t * (∑ k : Fin K, if a k t then (1 : ℝ) else 0)) ≤ ∑ t : Fin N, lam t :=
    Finset.sum_le_sum fun t _ ↦ by simpa using mul_le_mul_of_nonneg_left (ha.2 t) (hLam t)
  linarith

/-- Proposition 3 (`prop:lagrangian`, weak duality): for any `λ ≥ 0`, closed-loop optimal value
`V^⋆ ≤ L(λ)` and `V^⋆ ≤ inf_{λ ≥ 0} L(λ)`. -/
theorem prop_lagrangian_weak_duality {Ω Market : Type*} [MeasurableSpace Ω] [DecidableEq Market]
    {N K : ℕ} (ℙ : Measure Ω) (scenarioOf : Ω → Scenario Market K)
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadRewardOf : Ω → Fin K → Fin N → ℝ)
    (endMarketOf : Ω → Fin K → SingleTruckSchedule N → Market)
    (feasSetOf : Ω → PerTruckFeasibleSet N K)
    (hZeroOf : ∀ ω k, zeroSchedule N ∈ feasSetOf ω k)
    (hPathwise : ∀ (π : Policy Market K) (ω : Ω),
      scenarioValue params valFn π (scenarioOf ω) ≤
        offlineJointOpt params valFn (loadRewardOf ω) (endMarketOf ω) (feasSetOf ω))
    (hIntPol : ∀ π : Policy Market K,
      Integrable (fun ω ↦ scenarioValue params valFn π (scenarioOf ω)) ℙ)
    (hIntLag : ∀ lam : Fin N → ℝ, (∀ t, 0 ≤ lam t) →
      Integrable (fun ω ↦ lagrangianBound params valFn (loadRewardOf ω) (endMarketOf ω)
        (feasSetOf ω) (hZeroOf ω) lam) ℙ) :
    (∀ lam : Fin N → ℝ, (∀ t, 0 ≤ lam t) →
      optimalValue ℙ scenarioOf params valFn ≤
        expectedLagrangian ℙ params valFn loadRewardOf endMarketOf feasSetOf hZeroOf lam) ∧
    optimalValue ℙ scenarioOf params valFn ≤
      sInf { v : ℝ | ∃ lam : Fin N → ℝ, (∀ t, 0 ≤ lam t) ∧
        v = expectedLagrangian ℙ params valFn loadRewardOf endMarketOf feasSetOf hZeroOf lam } := by
  have hWeak : ∀ lam : Fin N → ℝ, (∀ t, 0 ≤ lam t) →
      optimalValue ℙ scenarioOf params valFn ≤
        expectedLagrangian ℙ params valFn loadRewardOf endMarketOf feasSetOf hZeroOf lam := by
    intro lam hLam
    have : Nonempty (Policy Market K) := ⟨⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩⟩
    rw [optimalValue_def, expectedLagrangian_def]
    refine ciSup_le fun π ↦ ?_; rw [expectedValue_def]
    refine integral_mono (hIntPol π) (hIntLag lam hLam) fun ω ↦ ?_
    exact le_trans (hPathwise π ω)
      (offlineJointOpt_le_lagrangianBound params valFn (loadRewardOf ω) (endMarketOf ω)
        (feasSetOf ω) (hZeroOf ω) hLam)
  refine ⟨hWeak, le_csInf ⟨_, ⟨fun _ ↦ 0, fun _ ↦ le_rfl, rfl⟩⟩ ?_⟩
  rintro v ⟨lam, hLam, rfl⟩; exact hWeak lam hLam

/-- Proposition 3 (`prop:lagrangian`, convexity): `L(·; ξ)` is convex on `ℝ^N`. -/
theorem prop_lagrangian_convex {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k) :
    ConvexOn ℝ Set.univ (lagrangianBound params valFn loadReward endMarket feasSet hZero) := by
  refine ⟨convex_univ, fun lam1 _ lam2 _ u v hu hv huv ↦ ?_⟩
  simp only [lagrangianBound_def, smul_eq_mul]
  have hLin : (∑ t : Fin N, (u • lam1 + v • lam2) t) =
      u * (∑ t : Fin N, lam1 t) + v * (∑ t : Fin N, lam2 t) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hScale : ∀ c : ℝ, c = u * c + v * c := fun c ↦ by
    calc c = 1 * c := (one_mul c).symm
      _ = (u + v) * c := by rw [huv]
      _ = u * c + v * c := add_mul u v c
  have hTruck : ∀ k : Fin K,
      truckLagrangianVal params valFn loadReward endMarket feasSet hZero k (u • lam1 + v • lam2) ≤
        u * truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam1 +
          v * truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam2 := by
    intro k
    refine truckLagrangianVal_le params valFn loadReward endMarket feasSet hZero k
      (u • lam1 + v • lam2) fun a ha ↦ ?_
    have hTerm := hScale (params.terminalWeight * valFn (endMarket k a))
    have hSum : (∑ t : Fin N, if a t then loadReward k t - (u • lam1 + v • lam2) t else 0) =
        u * (∑ t : Fin N, if a t then loadReward k t - lam1 t else 0) +
          v * (∑ t : Fin N, if a t then loadReward k t - lam2 t else 0) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hat : a t
      · simp only [hat, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hr := hScale (loadReward k t); linarith
      · simp [hat]
    have h1 := le_truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam1 ha
    have h2 := le_truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam2 ha
    have hAffine : (∑ t : Fin N, if a t then loadReward k t - (u • lam1 + v • lam2) t else 0) +
        params.terminalWeight * valFn (endMarket k a) =
        u * ((∑ t : Fin N, if a t then loadReward k t - lam1 t else 0) +
            params.terminalWeight * valFn (endMarket k a)) +
          v * ((∑ t : Fin N, if a t then loadReward k t - lam2 t else 0) +
            params.terminalWeight * valFn (endMarket k a)) := by linarith
    rw [hAffine]; gcongr
  have hTruckSum : (∑ k : Fin K, truckLagrangianVal params valFn loadReward endMarket feasSet
        hZero k (u • lam1 + v • lam2)) ≤
      u * (∑ k : Fin K, truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam1) +
        v * (∑ k : Fin K,
          truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam2) := by
    calc ∑ k : Fin K, truckLagrangianVal params valFn loadReward endMarket feasSet hZero k
          (u • lam1 + v • lam2)
      _ ≤ ∑ k : Fin K, (u * truckLagrangianVal params valFn loadReward endMarket feasSet hZero k
            lam1 + v * truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam2) :=
          Finset.sum_le_sum fun k _ ↦ hTruck k
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  linarith

/-- Coercivity lower bound on `L(λ; ξ)`: because every truck may reject all loads,
`∑_k ω V(ℓ^(k)_0) + ∑_t λ_t ≤ L(λ; ξ)` for all `λ ∈ ℝ^N`. -/
theorem prop_lagrangian_coercive {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (initMarket : Fin K → Market)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k)
    (hEndZero : ∀ k, endMarket k (zeroSchedule N) = initMarket k) (lam : Fin N → ℝ) :
    (∑ k : Fin K, params.terminalWeight * valFn (initMarket k)) + ∑ t : Fin N, lam t ≤
      lagrangianBound params valFn loadReward endMarket feasSet hZero lam := by
  rw [lagrangianBound_def]
  have hEach : ∀ k : Fin K, params.terminalWeight * valFn (initMarket k) ≤
      truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam := fun k ↦ by
    simpa [hEndZero k] using
      le_truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam (hZero k)
  linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hEach k]

/-- Coordinate-wise coercivity on `λ ≥ 0`: `∑_k ω V(ℓ^(k)_0) + λ_{t_0} ≤ L(λ; ξ)`. -/
lemma prop_lagrangian_coercive_coord {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (initMarket : Fin K → Market)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k)
    (hEndZero : ∀ k, endMarket k (zeroSchedule N) = initMarket k)
    {lam : Fin N → ℝ} (hLam : ∀ t : Fin N, 0 ≤ lam t) (t0 : Fin N) :
    (∑ k : Fin K, params.terminalWeight * valFn (initMarket k)) + lam t0 ≤
      lagrangianBound params valFn loadReward endMarket feasSet hZero lam := by
  have hCoord : lam t0 ≤ ∑ t : Fin N, lam t :=
    Finset.single_le_sum (fun t _ ↦ hLam t) (Finset.mem_univ t0)
  linarith [prop_lagrangian_coercive params valFn initMarket loadReward endMarket feasSet hZero
    hEndZero lam]

/-- Filter coercivity: `L(λ; ξ) → +∞` as `∑_t λ_t → +∞`. -/
theorem prop_lagrangian_tendsto_atTop {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (initMarket : Fin K → Market)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k)
    (hEndZero : ∀ k, endMarket k (zeroSchedule N) = initMarket k) :
    Filter.Tendsto (lagrangianBound params valFn loadReward endMarket feasSet hZero)
      (Filter.comap (fun lam : Fin N → ℝ ↦ ∑ t : Fin N, lam t) Filter.atTop) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro b; rw [Filter.eventually_comap, Filter.eventually_atTop]
  let c0 := ∑ k : Fin K, params.terminalWeight * valFn (initMarket k)
  refine ⟨b - c0, fun y hy lam hSum ↦ ?_⟩
  have hCoerc := prop_lagrangian_coercive params valFn initMarket loadReward endMarket feasSet
    hZero hEndZero lam
  dsimp [c0] at hy; linarith

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.sup' hs (fun i ↦ f i x) := by
  induction s using Finset.cons_induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simp only [Finset.cons_empty, Finset.sup'_singleton]; exact hf a (Finset.mem_singleton_self a)
    · have hEq : (fun x ↦ (Finset.cons a s ha).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (s.sup' hs' (fun i ↦ f i x)) := by
        ext x; exact Finset.sup'_cons (f := fun i ↦ f i x) hs'
      rw [hEq]
      exact (hf a (Finset.mem_cons_self a _)).max
        (ih hs' fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Continuity of `L(·; ξ)` on `ℝ^N`. -/
theorem continuous_lagrangianBound {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k) :
    Continuous (lagrangianBound params valFn loadReward endMarket feasSet hZero) := by
  unfold lagrangianBound truckLagrangianVal
  refine Continuous.add (continuous_finset_sum' _ _ fun t _ ↦ continuous_apply t) ?_
  refine continuous_finset_sum' _ _ fun k _ ↦ continuous_finset_sup' _ _ fun a _ ↦ ?_
  refine Continuous.add (continuous_finset_sum' _ _ fun t _ ↦ ?_) continuous_const
  by_cases hat : a t
  · simp only [hat, ↓reduceIte]; exact continuous_const.sub (continuous_apply t)
  · simp only [hat, Bool.false_eq_true, ↓reduceIte]; exact continuous_const

/-- Proposition 3 (`prop:lagrangian`, attainment of infimum): there exists `λ⋆ ∈ ℝ_{≥ 0}^N`
minimizing `L(λ; ξ)` over `{λ | ∀ t, 0 ≤ λ_t}`. -/
theorem prop_lagrangian_exists_minimizer {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (initMarket : Fin K → Market)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k)
    (hEndZero : ∀ k, endMarket k (zeroSchedule N) = initMarket k) :
    ∃ lamStar : Fin N → ℝ, (∀ t : Fin N, 0 ≤ lamStar t) ∧
      ∀ lam : Fin N → ℝ, (∀ t : Fin N, 0 ≤ lam t) →
        lagrangianBound params valFn loadReward endMarket feasSet hZero lamStar ≤
          lagrangianBound params valFn loadReward endMarket feasSet hZero lam := by
  let L := lagrangianBound params valFn loadReward endMarket feasSet hZero
  let c0 := ∑ k : Fin K, params.terminalWeight * valFn (initMarket k)
  let box : Set (Fin N → ℝ) := { lam | ∀ t : Fin N, lam t ∈ Set.Icc 0 (L 0 - c0) }
  have hC0LeL0 : c0 ≤ L 0 := by
    simpa [c0, L] using prop_lagrangian_coercive params valFn initMarket loadReward endMarket
      feasSet hZero hEndZero 0
  have hBoxNonempty : box.Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, sub_nonneg.mpr hC0LeL0⟩⟩
  have hBoxCompact : IsCompact box := isCompact_pi_infinite fun _ ↦ isCompact_Icc
  obtain ⟨lamStar, hLamStarMem, hLamStarMin⟩ :=
    hBoxCompact.exists_isMinOn hBoxNonempty
      (continuous_lagrangianBound params valFn loadReward endMarket feasSet hZero).continuousOn
  refine ⟨lamStar, fun t ↦ (hLamStarMem t).1, fun lam hLam ↦ ?_⟩
  by_cases hIn : lam ∈ box
  · exact hLamStarMin hIn
  · dsimp only [box] at hIn
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_forall, not_and_or, not_le] at hIn
    obtain ⟨t0, hNeg | hLarge⟩ := hIn
    · exact False.elim (not_lt.mpr (hLam t0) hNeg)
    · have hCoord := prop_lagrangian_coercive_coord params valFn initMarket loadReward endMarket
        feasSet hZero hEndZero hLam t0
      have hMin0 : L lamStar ≤ L 0 := hLamStarMin (fun _ ↦ ⟨le_rfl, sub_nonneg.mpr hC0LeL0⟩)
      dsimp [c0, L] at hLarge hMin0; linarith

/-- Subgradient vector `g_t = 1 - ∑_k a^{(k)⋆}_t` at a joint per-truck maximizer `a⋆`. -/
noncomputable def lagrangianSubgradient {N K : ℕ} (aStar : JointSchedule N K) : Fin N → ℝ :=
  fun t ↦ 1 - ∑ k : Fin K, if aStar k t then (1 : ℝ) else 0

lemma lagrangianSubgradient_def {N K : ℕ} (aStar : JointSchedule N K) :
    lagrangianSubgradient aStar = fun t ↦ 1 - ∑ k : Fin K, if aStar k t then (1 : ℝ) else 0 := by
  unfold lagrangianSubgradient; rfl

/-- Subgradient inequality: when `a⋆` achieves each truck's Lagrangian supremum at `λ`,
`L(λ; ξ) + ⟨g, λ' - λ⟩ ≤ L(λ'; ξ)` for all `λ' ∈ ℝ^N`. -/
theorem lagrangianSubgradient_spec {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k)
    (lam lam' : Fin N → ℝ) (aStar : JointSchedule N K)
    (hFeas : ∀ k : Fin K, aStar k ∈ feasSet k)
    (hOpt : ∀ k : Fin K, truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam =
      (∑ t : Fin N, if aStar k t then loadReward k t - lam t else 0) +
        params.terminalWeight * valFn (endMarket k (aStar k))) :
    lagrangianBound params valFn loadReward endMarket feasSet hZero lam +
        ∑ t : Fin N, lagrangianSubgradient aStar t * (lam' t - lam t) ≤
      lagrangianBound params valFn loadReward endMarket feasSet hZero lam' := by
  rw [lagrangianBound_def, lagrangianBound_def, lagrangianSubgradient_def]
  have hSubExpand :
      (∑ t : Fin N, (1 - ∑ k : Fin K, if aStar k t then (1 : ℝ) else 0) * (lam' t - lam t)) =
        (∑ t : Fin N, (lam' t - lam t)) -
          ∑ k : Fin K, ∑ t : Fin N, (if aStar k t then (1 : ℝ) else 0) * (lam' t - lam t) := by
    have hTerm : ∀ t : Fin N,
        (1 - ∑ k : Fin K, if aStar k t then (1 : ℝ) else 0) * (lam' t - lam t) =
          (lam' t - lam t) - ∑ k : Fin K, (if aStar k t then (1 : ℝ) else 0) * (lam' t - lam t) :=
      fun t ↦ by rw [sub_mul, one_mul, Finset.sum_mul]
    simp_rw [hTerm, Finset.sum_sub_distrib]; rw [Finset.sum_comm]
  rw [hSubExpand]
  have hSumLam : (∑ t : Fin N, lam t) + (∑ t : Fin N, (lam' t - lam t)) = ∑ t : Fin N, lam' t := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hTruckSum :
      (∑ k : Fin K, truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam) -
          (∑ k : Fin K, ∑ t : Fin N, (if aStar k t then (1 : ℝ) else 0) * (lam' t - lam t)) ≤
        ∑ k : Fin K, truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam' := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_; rw [hOpt k]
    have hDiff : (∑ t : Fin N, if aStar k t then loadReward k t - lam t else 0) -
        (∑ t : Fin N, (if aStar k t then (1 : ℝ) else 0) * (lam' t - lam t)) =
        ∑ t : Fin N, if aStar k t then loadReward k t - lam' t else 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by by_cases hat : aStar k t <;> simp [hat]
    have hShift : (∑ t : Fin N, if aStar k t then loadReward k t - lam t else 0) +
        params.terminalWeight * valFn (endMarket k (aStar k)) -
        (∑ t : Fin N, (if aStar k t then (1 : ℝ) else 0) * (lam' t - lam t)) =
        (∑ t : Fin N, if aStar k t then loadReward k t - lam' t else 0) +
          params.terminalWeight * valFn (endMarket k (aStar k)) := by linarith
    rw [hShift]
    exact le_truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lam' (hFeas k)
  linarith

/-- Projected subgradient descent update `λ_{t} ← max(0, λ_{t} - α g_{t})`. -/
noncomputable def projectedSubgradientStep {N : ℕ}
    (lam g : Fin N → ℝ) (alpha : ℝ) : Fin N → ℝ :=
  fun t ↦ max 0 (lam t - alpha * g t)

lemma projectedSubgradientStep_def {N : ℕ} (lam g : Fin N → ℝ) (alpha : ℝ) :
    projectedSubgradientStep lam g alpha = fun t ↦ max 0 (lam t - alpha * g t) := by
  unfold projectedSubgradientStep; rfl

lemma projectedSubgradientStep_nonneg {N : ℕ}
    (lam g : Fin N → ℝ) (alpha : ℝ) (t : Fin N) :
    0 ≤ projectedSubgradientStep lam g alpha t := le_max_left 0 _

/-- Tightness relative to the positive-profit relaxation: if every truck's profit on load `t` is
bounded above by `freshProfit t` and terminal rewards are bounded above by `terminalBound`, then
`min_{λ ≥ 0} L(λ; ξ) ≤ ∑_t max(freshProfit t, 0) + K · terminalBound`. -/
theorem lagrangian_le_posProfit_bound {Market : Type*} {N K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ)
    (loadReward : Fin K → Fin N → ℝ) (endMarket : Fin K → SingleTruckSchedule N → Market)
    (feasSet : PerTruckFeasibleSet N K) (hZero : ∀ k, zeroSchedule N ∈ feasSet k)
    (freshProfit : Fin N → ℝ) (terminalBound : ℝ)
    (hLoad : ∀ (k : Fin K) (t : Fin N), loadReward k t ≤ freshProfit t)
    (hTerm : ∀ (k : Fin K) (a : SingleTruckSchedule N), a ∈ feasSet k →
      params.terminalWeight * valFn (endMarket k a) ≤ terminalBound) :
    ∃ lamPos : Fin N → ℝ, (∀ t : Fin N, 0 ≤ lamPos t) ∧
      lagrangianBound params valFn loadReward endMarket feasSet hZero lamPos ≤
        (∑ t : Fin N, max (freshProfit t) 0) + (K : ℝ) * terminalBound := by
  let lamPos : Fin N → ℝ := fun t ↦ max (freshProfit t) 0
  refine ⟨lamPos, fun t ↦ le_max_right _ 0, ?_⟩
  rw [lagrangianBound_def]
  have hEach : ∀ k : Fin K, truckLagrangianVal params valFn loadReward endMarket feasSet hZero
      k lamPos ≤ terminalBound := fun k ↦
    truckLagrangianVal_le params valFn loadReward endMarket feasSet hZero k lamPos fun a ha ↦ by
      have hNonpos : (∑ t : Fin N, if a t then loadReward k t - lamPos t else 0) ≤ 0 :=
        Finset.sum_nonpos fun t _ ↦ by
          by_cases hat : a t
          · simp only [hat, ↓reduceIte, sub_nonpos]; exact le_trans (hLoad k t) (le_max_left _ 0)
          · simp [hat]
      linarith [hTerm k a ha]
  have hSum : (∑ k : Fin K, truckLagrangianVal params valFn loadReward endMarket feasSet hZero
      k lamPos) ≤ (K : ℝ) * terminalBound := by
    calc ∑ k : Fin K, truckLagrangianVal params valFn loadReward endMarket feasSet hZero k lamPos
      _ ≤ ∑ _k : Fin K, terminalBound := Finset.sum_le_sum fun k _ ↦ hEach k
      _ = (K : ℝ) * terminalBound := by simp
  linarith

/-- Concrete 2-truck, 2-load non-vacuity check verifying strict duality gap at zero duals
(`offlineJointOpt = 17 < 19 = L(0)`) and exact attainment at optimal non-negative duals
(`L(λ⋆) = 17 = offlineJointOpt` at `λ⋆ = (2, 0)`). -/
theorem lagrangian_nonvacuity_witness :
    let params : FleetParams Unit :=
      { deadheadMiles := fun _ ↦ 0, speed := 50, maxDrive := 11, maxDuty := 14,
        restDuration := 10, deadheadCostPerMile := 0, yardCostPerHour := 0,
        failurePenalty := 10, terminalWeight := 0, terminalScale := 0 }
    let s10 : SingleTruckSchedule 2 := fun t ↦ t == 0
    let s01 : SingleTruckSchedule 2 := fun t ↦ t == 1
    let feasSet : PerTruckFeasibleSet 2 2 :=
      fun k ↦ if k = 0 then {zeroSchedule 2, s10, s01} else {zeroSchedule 2, s10}
    let hZero : ∀ k, zeroSchedule 2 ∈ feasSet k := fun k ↦ by fin_cases k <;> simp [feasSet]
    let loadReward : Fin 2 → Fin 2 → ℝ :=
      fun k t ↦ if k = 0 then (if t = 0 then 10 else 8) else (if t = 0 then 9 else 0)
    let endMarket : Fin 2 → SingleTruckSchedule 2 → Unit := fun _ _ ↦ ()
    let lamStar : Fin 2 → ℝ := fun t ↦ if t = 0 then 2 else 0
    offlineJointOpt params (fun _ ↦ 0) loadReward endMarket feasSet = 17 ∧
      lagrangianBound params (fun _ ↦ 0) loadReward endMarket feasSet hZero 0 = 19 ∧
      (∀ t : Fin 2, 0 ≤ lamStar t) ∧
      lagrangianBound params (fun _ ↦ 0) loadReward endMarket feasSet hZero lamStar = 17 := by
  intro params s10 s01 feasSet hZero loadReward endMarket lamStar
  have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  have hVal0_0 :
      truckLagrangianVal params (fun _ ↦ 0) loadReward endMarket feasSet hZero 0 0 = 10 := by
    apply le_antisymm
    · refine truckLagrangianVal_le _ _ _ _ _ _ _ _ fun a ha ↦ ?_
      simp only [feasSet, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha | ha | ha <;> simp [ha, s10, s01, loadReward, params]; norm_num
    · simpa [s10, loadReward, params] using le_truckLagrangianVal params (fun _ ↦ 0) loadReward
        endMarket feasSet hZero 0 0 (show s10 ∈ feasSet 0 by simp [feasSet])
  have hVal1_0 :
      truckLagrangianVal params (fun _ ↦ 0) loadReward endMarket feasSet hZero 1 0 = 9 := by
    apply le_antisymm
    · refine truckLagrangianVal_le _ _ _ _ _ _ _ _ fun a ha ↦ ?_
      simp only [feasSet, h1ne0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha | ha <;> simp [ha, s10, loadReward, params]
    · simpa [s10, loadReward, params] using le_truckLagrangianVal params (fun _ ↦ 0) loadReward
        endMarket feasSet hZero 1 0 (show s10 ∈ feasSet 1 by simp [feasSet])
  have hVal0_star :
      truckLagrangianVal params (fun _ ↦ 0) loadReward endMarket feasSet hZero 0 lamStar = 8 := by
    apply le_antisymm
    · refine truckLagrangianVal_le _ _ _ _ _ _ _ _ fun a ha ↦ ?_
      simp only [feasSet, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha | ha | ha <;> simp [ha, s10, s01, loadReward, lamStar, params]; norm_num
    · simpa [s01, loadReward, lamStar, params] using le_truckLagrangianVal params (fun _ ↦ 0)
        loadReward endMarket feasSet hZero 0 lamStar (show s01 ∈ feasSet 0 by simp [feasSet])
  have hVal1_star :
      truckLagrangianVal params (fun _ ↦ 0) loadReward endMarket feasSet hZero 1 lamStar = 7 := by
    apply le_antisymm
    · refine truckLagrangianVal_le _ _ _ _ _ _ _ _ fun a ha ↦ ?_
      simp only [feasSet, h1ne0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha | ha <;> simp [ha, s10, loadReward, lamStar, params]; norm_num
    · have h1 := le_truckLagrangianVal params (fun _ ↦ 0) loadReward endMarket feasSet hZero 1
        lamStar (show s10 ∈ feasSet 1 by simp [feasSet])
      simp only [s10, beq_iff_eq, ↓reduceIte, h1ne0, loadReward, lamStar, params] at h1
      norm_num at h1; exact h1
  have hLag0 : lagrangianBound params (fun _ ↦ 0) loadReward endMarket feasSet hZero 0 = 19 := by
    simp [lagrangianBound_def, hVal0_0, hVal1_0]; norm_num
  have hLagStar :
      lagrangianBound params (fun _ ↦ 0) loadReward endMarket feasSet hZero lamStar = 17 := by
    simp [lagrangianBound_def, lamStar, hVal0_star, hVal1_star]; norm_num
  have hOpt : offlineJointOpt params (fun _ ↦ 0) loadReward endMarket feasSet = 17 := by
    apply le_antisymm
    · rw [← hLagStar]
      exact offlineJointOpt_le_lagrangianBound params (fun _ ↦ 0) loadReward endMarket feasSet hZero
        (fun t ↦ by fin_cases t <;> simp [lamStar])
    · let aOpt : JointSchedule 2 2 := fun k ↦ if k = 0 then s01 else s10
      have haOpt : IsJointFeasible feasSet aOpt := by
        rw [IsJointFeasible_def]
        refine ⟨fun k ↦ by fin_cases k <;> simp [feasSet, aOpt], fun t ↦ ?_⟩
        fin_cases t <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Finset.sum_boole, Nat.cast_le_one] <;>
          decide
      have hRew : jointScheduleReward params (fun _ ↦ 0) loadReward endMarket aOpt = 17 := by
        simp [jointScheduleReward_def, truckScheduleReward_def, aOpt, s10, s01, loadReward, params]
        norm_num
      rw [← hRew]
      exact jointScheduleReward_le_offlineJointOpt params (fun _ ↦ 0) loadReward endMarket feasSet
        haOpt
  exact ⟨hOpt, hLag0, fun t ↦ by fin_cases t <;> simp [lamStar], hLagStar⟩

end

end Papers.arxiv_2607_07343
