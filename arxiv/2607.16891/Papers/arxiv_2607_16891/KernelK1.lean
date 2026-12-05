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

public import Papers.arxiv_2607_16891.Defs
public import Papers.arxiv_2607_16891.DantzigWolfe

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exhibited Kernel `K_1` and Persistent Per-Resource Lagrangian Slack (Theorem 3)

This module formalizes Kernel `K_1` and Theorem 3 from Section 6 of Aswin Chandrasekaran,
*"Certified-Gap Dual-Price Policies for Real-Time
Truckload Bid Acceptance with Relocating, Clock-Constrained Resources"* (`arXiv:2607.16891v1`),
using only standard Lean axioms:

1. **Kernel `K_1` construction and exhaustive chain enumeration**:
   the 3-resource, 6-load, 3-market cyclic clock-constrained instance (`kernelK1`,
   `kernelK1_eq_ofClockModel`, `benchmarkRenewClocks_unreachable_kernelK1`) with physically
   consistent clocks (`driveClock = 11`, `driveRequired = travelTime`, `dutyClock = 2`,
   `dutyRequired = 1`) and exact characterizations of all feasible single-resource chains
   (`isFeasibleResourcePlan_kernelK1_0_iff`, `isFeasibleResourcePlan_kernelK1_1_iff`,
   `isFeasibleResourcePlan_kernelK1_2_iff`).
2. **Checks 1–4**:
   - Check 1: integer optimum `V*(K_1) = 41` (`optimalJointValue_kernelK1`).
   - Checks 2–3: half-weight 5-chain fractional packing of value `89 / 2` (`kernelK1Packing`,
     `isFeasibleChainPacking_kernelK1Packing`, `chainPackingObj_kernelK1Packing`).
   - Check 4: dual optimum `89 / 2`, certified gap `7 / 2`, and per-resource slack `7 / 6`
     (`kernelK1OptDual`, `lagrangianBound_kernelK1OptDual`, `le_lagrangianBound_kernelK1`,
     `kernelK1_duality_gap`, `kernelK1_per_resource_slack`).
3. **Theorem 3**:
   - Clock-model replicated family `kernelK1Replicated n` of fleet sizes `K = n * 3` (`n ≥ 1`) with
     exact per-resource slack `7 / 6 > 0` (`per_resource_slack_replicate_kernelK1`,
     `per_resource_slack_kernelK1Replicated`, `exists_instance_family_per_resource_slack_ge`).
   - Padded clock-model family `kernelK1Padded K` covering **every** fleet size `K ≥ 3` (adding
     `K % 3` isolated-market idle resources to `⌊K / 3⌋` copies of `K_1`), establishing
     `optimalJointValue_kernelK1Padded`, `le_lagrangianBound_kernelK1Padded`, and a uniform
     strictly positive per-resource slack lower bound `γ = 7 / 10 > 0` across all `K ≥ 3`
     (`exists_instance_family_all_fleet_sizes_ge_three`).

## Source correspondence

* `\label{thm:kernel}` (§6, Kernel `K_1` Checks 1–4 and Theorem 3): `kernelK1`,
  `kernelK1_eq_ofClockModel`, `benchmarkRenewClocks_unreachable_kernelK1`,
  `isFeasibleResourcePlan_kernelK1_0_iff`, `isFeasibleResourcePlan_kernelK1_1_iff`,
  `isFeasibleResourcePlan_kernelK1_2_iff`, `optimalJointValue_kernelK1`, `kernelK1Packing`,
  `isFeasibleChainPacking_kernelK1Packing`, `chainPackingObj_kernelK1Packing`, `kernelK1OptDual`,
  `lagrangianBound_kernelK1OptDual`, `le_lagrangianBound_kernelK1`, `kernelK1_duality_gap`,
  `kernelK1_per_resource_slack`, `per_resource_slack_replicate_kernelK1`, `kernelK1Replicated`,
  `per_resource_slack_kernelK1Replicated`, `exists_instance_family_per_resource_slack_ge`,
  `kernelK1Padded`, `optimalJointValue_kernelK1Padded`, `le_lagrangianBound_kernelK1Padded`,
  `exists_instance_family_all_fleet_sizes_ge_three`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_16891

/-! ### Exhibited 3-resource, 6-load Kernel `K_1` -/

section KernelK1

/-- Initial states of the three resources `T_0, T_1, T_2` in Kernel `K_1` over three markets
`Fin 3`, with staggered availabilities (`4, 2, 1`), full 11-hour HOS drive clocks
(`driveClock = 11`), and service budget `dutyClock = 2`. -/
def kernelK1InitState : Fin 3 → ResourceState (Fin 3)
  | 0 => { market := 2, nextAvail := 4, driveClock := 11, dutyClock := 2 }
  | 1 => { market := 1, nextAvail := 2, driveClock := 11, dutyClock := 2 }
  | 2 => { market := 0, nextAvail := 1, driveClock := 11, dutyClock := 2 }

/-- The six load arrivals `L_0, ..., L_5` of Kernel `K_1` in cyclic geography over three markets
`Fin 3`, with physically consistent drive consumption `driveRequired = travelTime`. -/
def kernelK1Loads : Fin 6 → LoadTender (Fin 3)
  | 0 => { arrivalTime := 0, origin := 0, dest := 1, pickupDeadline := 0,
           travelTime := 1, driveRequired := 1, dutyRequired := 1, baseReward := 0 }
  | 1 => { arrivalTime := 1, origin := 0, dest := 2, pickupDeadline := 1,
           travelTime := 2, driveRequired := 2, dutyRequired := 1, baseReward := 13 }
  | 2 => { arrivalTime := 2, origin := 1, dest := 0, pickupDeadline := 2,
           travelTime := 1, driveRequired := 1, dutyRequired := 1, baseReward := 6 }
  | 3 => { arrivalTime := 3, origin := 0, dest := 1, pickupDeadline := 3,
           travelTime := 2, driveRequired := 2, dutyRequired := 1, baseReward := 14 }
  | 4 => { arrivalTime := 4, origin := 2, dest := 0, pickupDeadline := 4,
           travelTime := 2, driveRequired := 2, dutyRequired := 1, baseReward := 7 }
  | 5 => { arrivalTime := 5, origin := 1, dest := 2, pickupDeadline := 5,
           travelTime := 2, driveRequired := 2, dutyRequired := 1, baseReward := 14 }

/-- The 3-resource, 6-load, 3-market cyclic clock-constrained scenario `K_1` with service budget 2,
integer optimum `41`, and fractional chain-packing / Lagrangian dual optimum `89 / 2 = 44.5`. -/
def kernelK1 : FleetScenario (Fin 3) 3 6 :=
  FleetScenario.ofClockModel kernelK1InitState kernelK1Loads (fun _ ↦ 0)
    (fun _ l ↦ l.baseReward) 0 (fun _ ↦ 0)

/-- `kernelK1` is an instance of the clock-constrained model `FleetScenario.ofClockModel`. -/
theorem kernelK1_eq_ofClockModel :
    kernelK1 =
      FleetScenario.ofClockModel kernelK1InitState kernelK1Loads (fun _ ↦ 0)
        (fun _ l ↦ l.baseReward) 0 (fun _ ↦ 0) := by
  rfl

/-- On Kernel `K_1`, a 10-hour HOS rest (`benchmarkRenewClocks`) pushes every resource's
next-available time strictly beyond every load's pickup deadline on the horizon `[0, 5]`, so
autonomous clock renewal never triggers and the service budget `dutyClock = 2` is exact. -/
theorem benchmarkRenewClocks_unreachable_kernelK1 (k : Fin 3) (t : Fin 6) :
    (kernelK1Loads t).pickupDeadline < (benchmarkRenewClocks (kernelK1InitState k)).nextAvail := by
  rw [benchmarkRenewClocks_nextAvail]
  have hk : 1 ≤ (kernelK1InitState k).nextAvail := by
    rcases k with ⟨_ | _ | _ | k, hk⟩ <;> norm_num [kernelK1InitState]
    omega
  have ht : (kernelK1Loads t).pickupDeadline ≤ 5 := by
    rcases t with ⟨_ | _ | _ | _ | _ | _ | t, ht⟩ <;> norm_num [kernelK1Loads]
    omega
  linarith

private lemma kernelK1Loads_valid (t : Fin 6) :
    0 ≤ (kernelK1Loads t).travelTime ∧ 0 ≤ (kernelK1Loads t).driveRequired ∧
      (kernelK1Loads t).driveRequired ≤ (kernelK1Loads t).travelTime ∧
      0 ≤ (kernelK1Loads t).dutyRequired ∧
      (kernelK1Loads t).arrivalTime ≤ (kernelK1Loads t).pickupDeadline := by
  rcases t with ⟨_ | _ | _ | _ | _ | _ | t, ht⟩ <;> norm_num [kernelK1Loads]
  omega

private lemma kernelK1InitState_valid (k : Fin 3) :
    0 ≤ (kernelK1InitState k).driveClock ∧ 0 ≤ (kernelK1InitState k).dutyClock := by
  rcases k with ⟨_ | _ | _ | k, hk⟩ <;> norm_num [kernelK1InitState]
  omega

@[simp] private lemma kernelK1_initState : kernelK1.initState = kernelK1InitState := by
  rw [kernelK1, FleetScenario.ofClockModel_initState]
@[simp] private lemma kernelK1_loads : kernelK1.loads = kernelK1Loads := by
  rw [kernelK1, FleetScenario.ofClockModel_loads]
@[simp] private lemma kernelK1_feasible : kernelK1.feasible = IsStateFeasible := by
  rw [kernelK1, FleetScenario.ofClockModel_feasible]
@[simp] private lemma kernelK1_serviceStep :
    kernelK1.serviceStep = fun x l ↦ relocateState x l 0 := by
  rw [kernelK1, FleetScenario.ofClockModel_serviceStep]
@[simp] private lemma kernelK1_idleStep : kernelK1.idleStep = fun x _ ↦ x := by
  rw [kernelK1, FleetScenario.ofClockModel_idleStep]
@[simp] private lemma kernelK1_reward : kernelK1.reward = fun _ l ↦ l.baseReward := by
  rw [kernelK1, FleetScenario.ofClockModel_reward]
@[simp] private lemma kernelK1_omega : kernelK1.omega = 0 := by
  rw [kernelK1, FleetScenario.ofClockModel_omega]

/-- The empty (all-idle) service chain `∅` on `Fin 6`. -/
def chainEmpty : Fin 6 → Bool := fun _ ↦ false
/-- Single-load service chain `{L_1}` on `Fin 6`. -/
def chain1 : Fin 6 → Bool := fun t ↦ t == 1
/-- Single-load service chain `{L_2}` on `Fin 6`. -/
def chain2 : Fin 6 → Bool := fun t ↦ t == 2
/-- Single-load service chain `{L_3}` on `Fin 6`. -/
def chain3 : Fin 6 → Bool := fun t ↦ t == 3
/-- Single-load service chain `{L_4}` on `Fin 6`. -/
def chain4 : Fin 6 → Bool := fun t ↦ t == 4
/-- Single-load service chain `{L_5}` on `Fin 6`. -/
def chain5 : Fin 6 → Bool := fun t ↦ t == 5
/-- Two-load service chain `{L_1, L_4}` on `Fin 6`. -/
def chain14 : Fin 6 → Bool := fun t ↦ t == 1 || t == 4
/-- Two-load service chain `{L_2, L_3}` on `Fin 6`. -/
def chain23 : Fin 6 → Bool := fun t ↦ t == 2 || t == 3
/-- Two-load service chain `{L_3, L_5}` on `Fin 6`. -/
def chain35 : Fin 6 → Bool := fun t ↦ t == 3 || t == 5

@[simp] private lemma traj1 (k : Fin 3) (a : Fin 6 → Bool) :
    resourceTrajectory kernelK1 k a 1 =
      if a 0 then relocateState (resourceTrajectory kernelK1 k a 0) (kernelK1Loads 0) 0
      else resourceTrajectory kernelK1 k a 0 := by
  simpa using resourceTrajectory_succ kernelK1 k a 0

@[simp] private lemma traj2 (k : Fin 3) (a : Fin 6 → Bool) :
    resourceTrajectory kernelK1 k a 2 =
      if a 1 then relocateState (resourceTrajectory kernelK1 k a 1) (kernelK1Loads 1) 0
      else resourceTrajectory kernelK1 k a 1 := by
  simpa using resourceTrajectory_succ kernelK1 k a 1

@[simp] private lemma traj3 (k : Fin 3) (a : Fin 6 → Bool) :
    resourceTrajectory kernelK1 k a 3 =
      if a 2 then relocateState (resourceTrajectory kernelK1 k a 2) (kernelK1Loads 2) 0
      else resourceTrajectory kernelK1 k a 2 := by
  simpa using resourceTrajectory_succ kernelK1 k a 2

@[simp] private lemma traj4 (k : Fin 3) (a : Fin 6 → Bool) :
    resourceTrajectory kernelK1 k a 4 =
      if a 3 then relocateState (resourceTrajectory kernelK1 k a 3) (kernelK1Loads 3) 0
      else resourceTrajectory kernelK1 k a 3 := by
  simpa using resourceTrajectory_succ kernelK1 k a 3

@[simp] private lemma traj5 (k : Fin 3) (a : Fin 6 → Bool) :
    resourceTrajectory kernelK1 k a 5 =
      if a 4 then relocateState (resourceTrajectory kernelK1 k a 4) (kernelK1Loads 4) 0
      else resourceTrajectory kernelK1 k a 4 := by
  simpa using resourceTrajectory_succ kernelK1 k a 4

private lemma fin6_ext {a b : Fin 6 → Bool}
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2)
    (h3 : a 3 = b 3) (h4 : a 4 = b 4) (h5 : a 5 = b 5) : a = b := by
  ext ⟨n, hn⟩
  rcases n with _ | _ | _ | _ | _ | _ | n <;> first | assumption | omega

private lemma fin6_forall {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ t : Fin 6, P t := by
  intro ⟨n, hn⟩
  rcases n with _ | _ | _ | _ | _ | _ | n <;> first | assumption | omega

private lemma knf {k : Fin 3} {a : Fin 6 → Bool}
    (ha : IsFeasibleResourcePlan kernelK1 k a) (t : Fin 6)
    (h : ¬IsStateFeasible (resourceTrajectory kernelK1 k a t.castSucc) (kernelK1Loads t)) :
    a t = false := by
  cases hb : a t
  · rfl
  · exfalso
    exact h (by simpa using (isFeasibleResourcePlan_iff kernelK1 k a).1 ha t hb)

/-- Exhaustive characterization of feasible service chains for truck `T_0` (`k = 0`) in Kernel
`K_1`: only `∅` and `{L_4}` are feasible. -/
theorem isFeasibleResourcePlan_kernelK1_0_iff (a : Fin 6 → Bool) :
    IsFeasibleResourcePlan kernelK1 0 a ↔ a = chainEmpty ∨ a = chain4 := by
  constructor
  · intro ha
    have h0 : a 0 = false := knf ha 0 (by simp [kernelK1InitState, kernelK1Loads])
    have h1 : a 1 = false := knf ha 1 (by simp [h0, kernelK1InitState, kernelK1Loads])
    have h2 : a 2 = false := knf ha 2 (by simp [h0, h1, kernelK1InitState, kernelK1Loads])
    have h3 : a 3 = false := knf ha 3 (by simp [h0, h1, h2, kernelK1InitState, kernelK1Loads])
    cases h4 : a 4 <;>
      have h5 : a 5 = false :=
        knf ha 5 (by simp [h0, h1, h2, h3, h4, kernelK1InitState, kernelK1Loads])
    · exact Or.inl (fin6_ext h0 h1 h2 h3 h4 h5)
    · exact Or.inr (fin6_ext h0 h1 h2 h3 h4 h5)
  · rintro (rfl | rfl)
    · exact isFeasibleResourcePlan_false kernelK1 0
    · rw [isFeasibleResourcePlan_iff]
      exact fin6_forall (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
        (fun h ↦ by cases h)
        (fun _ ↦ by simp [chain4, kernelK1InitState, kernelK1Loads]; norm_num)
        (fun h ↦ by cases h)

/-- Exhaustive characterization of feasible service chains for truck `T_1` (`k = 1`) in Kernel
`K_1`: only `∅`, `{L_2}`, `{L_2, L_3}`, and `{L_5}` are feasible. -/
theorem isFeasibleResourcePlan_kernelK1_1_iff (a : Fin 6 → Bool) :
    IsFeasibleResourcePlan kernelK1 1 a ↔
      a = chainEmpty ∨ a = chain2 ∨ a = chain23 ∨ a = chain5 := by
  constructor
  · intro ha
    have h0 : a 0 = false := knf ha 0 (by simp [kernelK1InitState, kernelK1Loads])
    have h1 : a 1 = false := knf ha 1 (by simp [h0, kernelK1InitState, kernelK1Loads])
    cases h2 : a 2
    · have h3 : a 3 = false := knf ha 3 (by simp [h0, h1, h2, kernelK1InitState, kernelK1Loads])
      have h4 : a 4 = false :=
        knf ha 4 (by simp [h0, h1, h2, h3, kernelK1InitState, kernelK1Loads])
      cases h5 : a 5
      · exact Or.inl (fin6_ext h0 h1 h2 h3 h4 h5)
      · exact Or.inr (Or.inr (Or.inr (fin6_ext h0 h1 h2 h3 h4 h5)))
    · cases h3 : a 3
      · have h4 : a 4 = false :=
          knf ha 4 (by simp [h0, h1, h2, h3, kernelK1InitState, kernelK1Loads])
        have h5 : a 5 = false :=
          knf ha 5 (by simp [h0, h1, h2, h3, h4, kernelK1InitState, kernelK1Loads])
        exact Or.inr (Or.inl (fin6_ext h0 h1 h2 h3 h4 h5))
      · have h4 : a 4 = false :=
          knf ha 4 (by simp [h0, h1, h2, h3, kernelK1InitState, kernelK1Loads])
        have h5 : a 5 = false :=
          knf ha 5 (by simp [h0, h1, h2, h3, h4, kernelK1InitState, kernelK1Loads]; norm_num)
        exact Or.inr (Or.inr (Or.inl (fin6_ext h0 h1 h2 h3 h4 h5)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact isFeasibleResourcePlan_false kernelK1 1
    · exact (isFeasibleResourcePlan_iff _ _ _).2 (fin6_forall (fun h ↦ by cases h)
        (fun h ↦ by cases h) (fun _ ↦ by simp [chain2, kernelK1InitState, kernelK1Loads])
        (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h))
    · exact (isFeasibleResourcePlan_iff _ _ _).2 (fin6_forall (fun h ↦ by cases h)
        (fun h ↦ by cases h)
        (fun _ ↦ by simp [chain23, kernelK1InitState, kernelK1Loads])
        (fun _ ↦ by simp [chain23, kernelK1InitState, kernelK1Loads]; norm_num)
        (fun h ↦ by cases h) (fun h ↦ by cases h))
    · exact (isFeasibleResourcePlan_iff _ _ _).2 (fin6_forall (fun h ↦ by cases h)
        (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
        (fun _ ↦ by simp [chain5, kernelK1InitState, kernelK1Loads]; norm_num))

/-- Exhaustive characterization of feasible service chains for truck `T_2` (`k = 2`) in Kernel
`K_1`: only `∅`, `{L_1}`, `{L_1, L_4}`, `{L_3}`, and `{L_3, L_5}` are feasible. -/
theorem isFeasibleResourcePlan_kernelK1_2_iff (a : Fin 6 → Bool) :
    IsFeasibleResourcePlan kernelK1 2 a ↔
      a = chainEmpty ∨ a = chain1 ∨ a = chain14 ∨ a = chain3 ∨ a = chain35 := by
  constructor
  · intro ha
    have h0 : a 0 = false := knf ha 0 (by simp [kernelK1InitState, kernelK1Loads])
    cases h1 : a 1
    · have h2 : a 2 = false := knf ha 2 (by simp [h0, h1, kernelK1InitState, kernelK1Loads])
      cases h3 : a 3
      · have h4 : a 4 = false :=
          knf ha 4 (by simp [h0, h1, h2, h3, kernelK1InitState, kernelK1Loads])
        have h5 : a 5 = false :=
          knf ha 5 (by simp [h0, h1, h2, h3, h4, kernelK1InitState, kernelK1Loads])
        exact Or.inl (fin6_ext h0 h1 h2 h3 h4 h5)
      · have h4 : a 4 = false :=
          knf ha 4 (by simp [h0, h1, h2, h3, kernelK1InitState, kernelK1Loads])
        cases h5 : a 5
        · exact Or.inr (Or.inr (Or.inr (Or.inl (fin6_ext h0 h1 h2 h3 h4 h5))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (fin6_ext h0 h1 h2 h3 h4 h5))))
    · have h2 : a 2 = false := knf ha 2 (by simp [h0, h1, kernelK1InitState, kernelK1Loads])
      have h3 : a 3 = false := knf ha 3 (by simp [h0, h1, h2, kernelK1InitState, kernelK1Loads])
      cases h4 : a 4 <;>
        have h5 : a 5 = false :=
          knf ha 5 (by simp [h0, h1, h2, h3, h4, kernelK1InitState, kernelK1Loads])
      · exact Or.inr (Or.inl (fin6_ext h0 h1 h2 h3 h4 h5))
      · exact Or.inr (Or.inr (Or.inl (fin6_ext h0 h1 h2 h3 h4 h5)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact isFeasibleResourcePlan_false kernelK1 2
    · exact (isFeasibleResourcePlan_iff _ _ _).2 (fin6_forall (fun h ↦ by cases h)
        (fun _ ↦ by simp [chain1, kernelK1InitState, kernelK1Loads]; norm_num)
        (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h))
    · exact (isFeasibleResourcePlan_iff _ _ _).2 (fin6_forall (fun h ↦ by cases h)
        (fun _ ↦ by simp [chain14, kernelK1InitState, kernelK1Loads]; norm_num)
        (fun h ↦ by cases h) (fun h ↦ by cases h)
        (fun _ ↦ by simp [chain14, kernelK1InitState, kernelK1Loads]; norm_num)
        (fun h ↦ by cases h))
    · exact (isFeasibleResourcePlan_iff _ _ _).2 (fin6_forall (fun h ↦ by cases h)
        (fun h ↦ by cases h) (fun h ↦ by cases h)
        (fun _ ↦ by simp [chain3, kernelK1InitState, kernelK1Loads]; norm_num)
        (fun h ↦ by cases h) (fun h ↦ by cases h))
    · exact (isFeasibleResourcePlan_iff _ _ _).2 (fin6_forall (fun h ↦ by cases h)
        (fun h ↦ by cases h) (fun h ↦ by cases h)
        (fun _ ↦ by simp [chain35, kernelK1InitState, kernelK1Loads]; norm_num)
        (fun h ↦ by cases h)
        (fun _ ↦ by simp [chain35, kernelK1InitState, kernelK1Loads]; norm_num))

/-- On `kernelK1`, any single-resource plan's primal reward equals the sum of base rewards of its
accepted loads. -/
theorem resourcePlanReward_kernelK1 (k : Fin 3) (a : Fin 6 → Bool) :
    resourcePlanReward kernelK1 k a =
      ∑ t : Fin 6, if a t then (kernelK1Loads t).baseReward else 0 := by
  rw [resourcePlanReward_def]
  simp

/-- On `kernelK1`, any single-resource plan's dual-netted value equals the sum of `(baseReward - λ)`
over its accepted loads. -/
theorem dualResourcePlanValue_kernelK1 (k : Fin 3) (lam : Fin 6 → ℝ) (a : Fin 6 → Bool) :
    dualResourcePlanValue kernelK1 k lam a =
      ∑ t : Fin 6, if a t then (kernelK1Loads t).baseReward - lam t else 0 := by
  rw [dualResourcePlanValue_def]
  simp

@[simp] private lemma reward_chainEmpty (k : Fin 3) :
    resourcePlanReward kernelK1 k chainEmpty = 0 := by
  rw [resourcePlanReward_kernelK1]
  simp [chainEmpty]

@[simp] private lemma reward_chain1 (k : Fin 3) :
    resourcePlanReward kernelK1 k chain1 = 13 := by
  rw [resourcePlanReward_kernelK1, Fin.sum_univ_six]
  norm_num [chain1, kernelK1Loads]

@[simp] private lemma reward_chain2 (k : Fin 3) :
    resourcePlanReward kernelK1 k chain2 = 6 := by
  rw [resourcePlanReward_kernelK1, Fin.sum_univ_six]
  norm_num [chain2, kernelK1Loads]

@[simp] private lemma reward_chain3 (k : Fin 3) :
    resourcePlanReward kernelK1 k chain3 = 14 := by
  rw [resourcePlanReward_kernelK1, Fin.sum_univ_six]
  norm_num [chain3, kernelK1Loads]

@[simp] private lemma reward_chain4 (k : Fin 3) :
    resourcePlanReward kernelK1 k chain4 = 7 := by
  rw [resourcePlanReward_kernelK1, Fin.sum_univ_six]
  norm_num [chain4, kernelK1Loads]

@[simp] private lemma reward_chain5 (k : Fin 3) :
    resourcePlanReward kernelK1 k chain5 = 14 := by
  rw [resourcePlanReward_kernelK1, Fin.sum_univ_six]
  norm_num [chain5, kernelK1Loads]

@[simp] private lemma reward_chain14 (k : Fin 3) :
    resourcePlanReward kernelK1 k chain14 = 20 := by
  rw [resourcePlanReward_kernelK1, Fin.sum_univ_six]
  norm_num [chain14, kernelK1Loads]

@[simp] private lemma reward_chain23 (k : Fin 3) :
    resourcePlanReward kernelK1 k chain23 = 20 := by
  rw [resourcePlanReward_kernelK1, Fin.sum_univ_six]
  norm_num [chain23, kernelK1Loads]

@[simp] private lemma reward_chain35 (k : Fin 3) :
    resourcePlanReward kernelK1 k chain35 = 28 := by
  rw [resourcePlanReward_kernelK1, Fin.sum_univ_six]
  norm_num [chain35, kernelK1Loads]

private lemma reward_kernelK1_0_le {a : Fin 6 → Bool}
    (ha : IsFeasibleResourcePlan kernelK1 0 a) : resourcePlanReward kernelK1 0 a ≤ 7 := by
  rcases (isFeasibleResourcePlan_kernelK1_0_iff a).1 ha with rfl | rfl <;> norm_num

private lemma reward_kernelK1_0_le_of_false {a : Fin 6 → Bool}
    (ha : IsFeasibleResourcePlan kernelK1 0 a) (h4 : a 4 = false) :
    resourcePlanReward kernelK1 0 a ≤ 0 := by
  rcases (isFeasibleResourcePlan_kernelK1_0_iff a).1 ha with rfl | rfl <;>
    first | (norm_num; done) | cases h4

private lemma reward_kernelK1_1_le {a : Fin 6 → Bool}
    (ha : IsFeasibleResourcePlan kernelK1 1 a) : resourcePlanReward kernelK1 1 a ≤ 20 := by
  rcases (isFeasibleResourcePlan_kernelK1_1_iff a).1 ha with rfl | rfl | rfl | rfl <;> norm_num

private lemma reward_kernelK1_1_le_of_false {a : Fin 6 → Bool}
    (ha : IsFeasibleResourcePlan kernelK1 1 a) (h3 : a 3 = false) (h5 : a 5 = false) :
    resourcePlanReward kernelK1 1 a ≤ 6 := by
  rcases (isFeasibleResourcePlan_kernelK1_1_iff a).1 ha with rfl | rfl | rfl | rfl <;>
    first | (norm_num; done) | (cases h3; done) | cases h5

/-- Every feasible joint plan `π` on Kernel `K_1` has value at most `41`. -/
theorem jointPlanValue_kernelK1_le_41 {π : JointPlan 3 6}
    (hπ : IsFeasibleJointPlan kernelK1 π) : jointPlanValue kernelK1 π ≤ 41 := by
  rw [jointPlanValue_def, Fin.sum_univ_three]
  have hπ0 := (isFeasibleJointPlan_iff kernelK1 π).1 hπ 0
  have hπ1 := (isFeasibleJointPlan_iff kernelK1 π).1 hπ 1
  have hπ2 := (isFeasibleJointPlan_iff kernelK1 π).1 hπ 2
  have h0 := reward_kernelK1_0_le hπ0
  have h1 := reward_kernelK1_1_le hπ1
  rcases (isFeasibleResourcePlan_kernelK1_2_iff (jointAssignInd π 2)).1 hπ2 with
    h2 | h2 | h2 | h2 | h2
  · rw [h2]; norm_num; linarith
  · rw [h2]; norm_num; linarith
  · have h4_2 : jointAssignInd π 2 4 = true := by rw [h2]; rfl
    have h4_0 : jointAssignInd π 0 4 = false := by
      rw [jointAssignInd_eq_false_iff]
      rw [jointAssignInd_eq_true_iff] at h4_2
      rw [h4_2]
      decide
    have h0' := reward_kernelK1_0_le_of_false hπ0 h4_0
    rw [h2]; norm_num; linarith
  · rw [h2]; norm_num; linarith
  · have h3_2 : jointAssignInd π 2 3 = true := by rw [h2]; rfl
    have h5_2 : jointAssignInd π 2 5 = true := by rw [h2]; rfl
    have h3_1 : jointAssignInd π 1 3 = false := by
      rw [jointAssignInd_eq_false_iff]
      rw [jointAssignInd_eq_true_iff] at h3_2
      rw [h3_2]
      decide
    have h5_1 : jointAssignInd π 1 5 = false := by
      rw [jointAssignInd_eq_false_iff]
      rw [jointAssignInd_eq_true_iff] at h5_2
      rw [h5_2]
      decide
    have h1' := reward_kernelK1_1_le_of_false hπ1 h3_1 h5_1
    rw [h2]; norm_num; linarith

/-- Optimal integer joint plan on Kernel `K_1`: truck `T_0` serves `{L_4}` (`7`), truck `T_1`
serves `{L_2}` (`6`), and truck `T_2` serves `{L_3, L_5}` (`28`), achieving total value `41`. -/
def kernelK1OptJointPlan : JointPlan 3 6
  | 0 => none | 1 => none | 2 => some 1 | 3 => some 2 | 4 => some 0 | 5 => some 2

private lemma jointAssignInd_kernelK1OptJointPlan_0 :
    jointAssignInd kernelK1OptJointPlan 0 = chain4 := by
  exact fin6_ext (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain4])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain4])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain4])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain4])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain4])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain4])

private lemma jointAssignInd_kernelK1OptJointPlan_1 :
    jointAssignInd kernelK1OptJointPlan 1 = chain2 := by
  exact fin6_ext (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain2])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain2])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain2])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain2])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain2])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain2])

private lemma jointAssignInd_kernelK1OptJointPlan_2 :
    jointAssignInd kernelK1OptJointPlan 2 = chain35 := by
  exact fin6_ext (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain35])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain35])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain35])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain35])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain35])
    (by simp [jointAssignInd_def, kernelK1OptJointPlan, chain35])

/-- The joint plan `kernelK1OptJointPlan` is feasible on Kernel `K_1`. -/
theorem isFeasibleJointPlan_kernelK1OptJointPlan :
    IsFeasibleJointPlan kernelK1 kernelK1OptJointPlan := by
  rw [isFeasibleJointPlan_iff]
  intro ⟨k, hk⟩
  rcases k with _ | _ | _ | k
  · rw [show (⟨0, hk⟩ : Fin 3) = 0 from rfl, jointAssignInd_kernelK1OptJointPlan_0,
      isFeasibleResourcePlan_kernelK1_0_iff]
    exact Or.inr rfl
  · rw [show (⟨1, hk⟩ : Fin 3) = 1 from rfl, jointAssignInd_kernelK1OptJointPlan_1,
      isFeasibleResourcePlan_kernelK1_1_iff]
    exact Or.inr (Or.inl rfl)
  · rw [show (⟨2, hk⟩ : Fin 3) = 2 from rfl, jointAssignInd_kernelK1OptJointPlan_2,
      isFeasibleResourcePlan_kernelK1_2_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · omega

/-- The joint plan `kernelK1OptJointPlan` achieves total value `41` on Kernel `K_1`. -/
theorem jointPlanValue_kernelK1OptJointPlan :
    jointPlanValue kernelK1 kernelK1OptJointPlan = 41 := by
  rw [jointPlanValue_def, Fin.sum_univ_three, jointAssignInd_kernelK1OptJointPlan_0,
    jointAssignInd_kernelK1OptJointPlan_1, jointAssignInd_kernelK1OptJointPlan_2]
  norm_num

/-- The exact integer optimal value of `kernelK1` is `V*(K_1) = 41`. -/
theorem optimalJointValue_kernelK1 : optimalJointValue kernelK1 = 41 := by
  apply le_antisymm
  · rw [optimalJointValue_def, Finset.sup'_le_iff]
    exact fun π hπ ↦ jointPlanValue_kernelK1_le_41 ((mem_feasibleJointPlans_iff kernelK1 π).1 hπ)
  · rw [← jointPlanValue_kernelK1OptJointPlan]
    exact jointPlanValue_le_optimalJointValue isFeasibleJointPlan_kernelK1OptJointPlan

/-- Half-weight fractional chain packing on `kernelK1` placing weight `1 / 2` on each of the five
chains `T_0 : {L_4}`, `T_1 : {L_2, L_3}`, `T_1 : {L_5}`, `T_2 : {L_3, L_5}`, and `T_2 : {L_1, L_4}`
(plus residual weight `1 / 2` on `T_0 : ∅`). -/
def kernelK1Packing : Fin 3 → (Fin 6 → Bool) → ℝ
  | 0, a => (if a = chainEmpty then (1 / 2 : ℝ) else 0) + (if a = chain4 then (1 / 2 : ℝ) else 0)
  | 1, a => (if a = chain23 then (1 / 2 : ℝ) else 0) + (if a = chain5 then (1 / 2 : ℝ) else 0)
  | 2, a => (if a = chain35 then (1 / 2 : ℝ) else 0) + (if a = chain14 then (1 / 2 : ℝ) else 0)

private lemma sum_pair_indicator {α : Type*} [DecidableEq α] (s : Finset α)
    {c₁ c₂ : α} (h₁ : c₁ ∈ s) (h₂ : c₂ ∈ s) (f : α → ℝ) (w : ℝ) :
    (∑ a ∈ s, f a * ((if a = c₁ then w else 0) + (if a = c₂ then w else 0))) =
      f c₁ * w + f c₂ * w := by
  have hrew :
      (∑ a ∈ s, f a * ((if a = c₁ then w else 0) + (if a = c₂ then w else 0))) =
        (∑ a ∈ s, if a = c₁ then f c₁ * w else 0) +
          (∑ a ∈ s, if a = c₂ then f c₂ * w else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha₁ ha₂ ha₂ <;> subst_vars <;> ring
  rw [hrew, Finset.sum_ite_eq' s c₁, Finset.sum_ite_eq' s c₂]
  simp [h₁, h₂]

private lemma mem_feasible_0_chainEmpty : chainEmpty ∈ feasibleResourcePlans kernelK1 0 :=
  (mem_feasibleResourcePlans_iff kernelK1 0 chainEmpty).2
    ((isFeasibleResourcePlan_kernelK1_0_iff chainEmpty).2 (Or.inl rfl))

private lemma mem_feasible_0_chain4 : chain4 ∈ feasibleResourcePlans kernelK1 0 :=
  (mem_feasibleResourcePlans_iff kernelK1 0 chain4).2
    ((isFeasibleResourcePlan_kernelK1_0_iff chain4).2 (Or.inr rfl))

private lemma mem_feasible_1_chain23 : chain23 ∈ feasibleResourcePlans kernelK1 1 :=
  (mem_feasibleResourcePlans_iff kernelK1 1 chain23).2
    ((isFeasibleResourcePlan_kernelK1_1_iff chain23).2 (Or.inr (Or.inr (Or.inl rfl))))

private lemma mem_feasible_1_chain5 : chain5 ∈ feasibleResourcePlans kernelK1 1 :=
  (mem_feasibleResourcePlans_iff kernelK1 1 chain5).2
    ((isFeasibleResourcePlan_kernelK1_1_iff chain5).2 (Or.inr (Or.inr (Or.inr rfl))))

private lemma mem_feasible_2_chain35 : chain35 ∈ feasibleResourcePlans kernelK1 2 :=
  (mem_feasibleResourcePlans_iff kernelK1 2 chain35).2
    ((isFeasibleResourcePlan_kernelK1_2_iff chain35).2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

private lemma mem_feasible_2_chain14 : chain14 ∈ feasibleResourcePlans kernelK1 2 :=
  (mem_feasibleResourcePlans_iff kernelK1 2 chain14).2
    ((isFeasibleResourcePlan_kernelK1_2_iff chain14).2 (Or.inr (Or.inr (Or.inl rfl))))

/-- The half-weight 5-chain fractional packing `kernelK1Packing` is a feasible chain packing on
`kernelK1`. -/
theorem isFeasibleChainPacking_kernelK1Packing :
    IsFeasibleChainPacking kernelK1 kernelK1Packing := by
  rw [isFeasibleChainPacking_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨k, hk⟩ a _
    rcases k with _ | _ | _ | k <;>
      first | (dsimp [kernelK1Packing]; split_ifs <;> norm_num) | omega
  · intro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    · rw [show (⟨0, hk⟩ : Fin 3) = 0 from rfl, chainResourceWeight_def]
      have h := sum_pair_indicator (feasibleResourcePlans kernelK1 0) mem_feasible_0_chainEmpty
        mem_feasible_0_chain4 (fun _ ↦ 1) (1 / 2)
      simp only [one_mul] at h
      exact h.trans (by norm_num)
    · rw [show (⟨1, hk⟩ : Fin 3) = 1 from rfl, chainResourceWeight_def]
      have h := sum_pair_indicator (feasibleResourcePlans kernelK1 1) mem_feasible_1_chain23
        mem_feasible_1_chain5 (fun _ ↦ 1) (1 / 2)
      simp only [one_mul] at h
      exact h.trans (by norm_num)
    · rw [show (⟨2, hk⟩ : Fin 3) = 2 from rfl, chainResourceWeight_def]
      have h := sum_pair_indicator (feasibleResourcePlans kernelK1 2) mem_feasible_2_chain35
        mem_feasible_2_chain14 (fun _ ↦ 1) (1 / 2)
      simp only [one_mul] at h
      exact h.trans (by norm_num)
    · omega
  · intro t
    rw [chainLoadWeight_def, Fin.sum_univ_three]
    have hrew (k : Fin 3) :
        (∑ a ∈ feasibleResourcePlans kernelK1 k, if a t then kernelK1Packing k a else 0) =
          ∑ a ∈ feasibleResourcePlans kernelK1 k,
            (if a t then (1 : ℝ) else 0) * kernelK1Packing k a :=
      Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
    rw [hrew 0, hrew 1, hrew 2]
    have h0 := sum_pair_indicator (feasibleResourcePlans kernelK1 0) mem_feasible_0_chainEmpty
      mem_feasible_0_chain4 (fun a ↦ if a t then (1 : ℝ) else 0) (1 / 2)
    have h1 := sum_pair_indicator (feasibleResourcePlans kernelK1 1) mem_feasible_1_chain23
      mem_feasible_1_chain5 (fun a ↦ if a t then (1 : ℝ) else 0) (1 / 2)
    have h2 := sum_pair_indicator (feasibleResourcePlans kernelK1 2) mem_feasible_2_chain35
      mem_feasible_2_chain14 (fun a ↦ if a t then (1 : ℝ) else 0) (1 / 2)
    dsimp only [kernelK1Packing]
    rw [h0, h1, h2]
    rcases t with ⟨_ | _ | _ | _ | _ | _ | n, ht⟩ <;>
      norm_num [chainEmpty, chain4, chain23, chain5, chain35, chain14]
    omega

/-- The half-weight 5-chain fractional packing `kernelK1Packing` has objective value
`(7 + 20 + 14 + 28 + 20) / 2 = 89 / 2`. -/
theorem chainPackingObj_kernelK1Packing :
    chainPackingObj kernelK1 kernelK1Packing = 89 / 2 := by
  rw [chainPackingObj_def, Fin.sum_univ_three]
  have h0 := sum_pair_indicator (feasibleResourcePlans kernelK1 0) mem_feasible_0_chainEmpty
    mem_feasible_0_chain4 (resourcePlanReward kernelK1 0) (1 / 2)
  have h1 := sum_pair_indicator (feasibleResourcePlans kernelK1 1) mem_feasible_1_chain23
    mem_feasible_1_chain5 (resourcePlanReward kernelK1 1) (1 / 2)
  have h2 := sum_pair_indicator (feasibleResourcePlans kernelK1 2) mem_feasible_2_chain35
    mem_feasible_2_chain14 (resourcePlanReward kernelK1 2) (1 / 2)
  dsimp only [kernelK1Packing]
  rw [h0, h1, h2]
  norm_num

/-- Optimal load dual prices `λ* = (0, 0, 0, 21 / 2, 7, 9 / 2)` for Kernel `K_1`. -/
def kernelK1OptDual : Fin 6 → ℝ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 21 / 2 | 4 => 7 | 5 => 9 / 2

/-- The optimal dual vector `kernelK1OptDual` for Kernel `K_1` is componentwise nonnegative. -/
theorem kernelK1OptDual_nonneg (t : Fin 6) : 0 ≤ kernelK1OptDual t := by
  rcases t with ⟨_ | _ | _ | _ | _ | _ | n, ht⟩ <;> norm_num [kernelK1OptDual]
  omega

private lemma subproblemOptimalValue_kernelK1_0 :
    subproblemOptimalValue kernelK1 0 kernelK1OptDual = 0 := by
  apply le_antisymm
  · rw [subproblemOptimalValue_def, Finset.sup'_le_iff]
    intro a ha
    rcases (isFeasibleResourcePlan_kernelK1_0_iff a).1
      ((mem_feasibleResourcePlans_iff kernelK1 0 a).1 ha) with rfl | rfl <;>
      · rw [dualResourcePlanValue_kernelK1, Fin.sum_univ_six]
        norm_num [chainEmpty, chain4, kernelK1Loads, kernelK1OptDual]
  · have hle := dualResourcePlanValue_le_subproblemOptimalValue
      ((mem_feasibleResourcePlans_iff kernelK1 0 chainEmpty).1 mem_feasible_0_chainEmpty)
      kernelK1OptDual
    rw [dualResourcePlanValue_kernelK1, Fin.sum_univ_six] at hle
    norm_num [chainEmpty] at hle
    exact hle

private lemma subproblemOptimalValue_kernelK1_1 :
    subproblemOptimalValue kernelK1 1 kernelK1OptDual = 19 / 2 := by
  apply le_antisymm
  · rw [subproblemOptimalValue_def, Finset.sup'_le_iff]
    intro a ha
    rcases (isFeasibleResourcePlan_kernelK1_1_iff a).1
      ((mem_feasibleResourcePlans_iff kernelK1 1 a).1 ha) with rfl | rfl | rfl | rfl <;>
      · rw [dualResourcePlanValue_kernelK1, Fin.sum_univ_six]
        norm_num [chainEmpty, chain2, chain23, chain5, kernelK1Loads, kernelK1OptDual]
  · have hle := dualResourcePlanValue_le_subproblemOptimalValue
      ((mem_feasibleResourcePlans_iff kernelK1 1 chain5).1 mem_feasible_1_chain5)
      kernelK1OptDual
    rw [dualResourcePlanValue_kernelK1, Fin.sum_univ_six] at hle
    norm_num [chain5, kernelK1Loads, kernelK1OptDual] at hle
    exact hle

private lemma subproblemOptimalValue_kernelK1_2 :
    subproblemOptimalValue kernelK1 2 kernelK1OptDual = 13 := by
  apply le_antisymm
  · rw [subproblemOptimalValue_def, Finset.sup'_le_iff]
    intro a ha
    rcases (isFeasibleResourcePlan_kernelK1_2_iff a).1
      ((mem_feasibleResourcePlans_iff kernelK1 2 a).1 ha) with rfl | rfl | rfl | rfl | rfl <;>
      · rw [dualResourcePlanValue_kernelK1, Fin.sum_univ_six]
        norm_num [chainEmpty, chain1, chain14, chain3, chain35, kernelK1Loads, kernelK1OptDual]
  · have hle := dualResourcePlanValue_le_subproblemOptimalValue
      ((mem_feasibleResourcePlans_iff kernelK1 2 chain14).1 mem_feasible_2_chain14) kernelK1OptDual
    rw [dualResourcePlanValue_kernelK1, Fin.sum_univ_six] at hle
    norm_num [chain14, kernelK1Loads, kernelK1OptDual] at hle
    exact hle

/-- The dual vector `kernelK1OptDual` attains Lagrangian bound `L(λ*; K_1) = 89 / 2`, matching the
fractional chain-packing objective `chainPackingObj kernelK1 kernelK1Packing = 89 / 2`. -/
theorem lagrangianBound_kernelK1OptDual : lagrangianBound kernelK1 kernelK1OptDual = 89 / 2 := by
  rw [lagrangianBound_def, Fin.sum_univ_six, Fin.sum_univ_three, subproblemOptimalValue_kernelK1_0,
    subproblemOptimalValue_kernelK1_1, subproblemOptimalValue_kernelK1_2]
  norm_num [kernelK1OptDual]

/-- Every nonnegative dual vector `λ ≥ 0` on `kernelK1` satisfies `89 / 2 ≤ L(λ; K_1)`, with
equality at `kernelK1OptDual`. -/
theorem le_lagrangianBound_kernelK1 {lam : Fin 6 → ℝ} (hlam : ∀ t : Fin 6, 0 ≤ lam t) :
    (89 / 2 : ℝ) ≤ lagrangianBound kernelK1 lam := by
  rw [← chainPackingObj_kernelK1Packing]
  exact chainPackingObj_le_lagrangianBound isFeasibleChainPacking_kernelK1Packing hlam

/-- Certified duality gap `L(λ; K_1) - V*(K_1) ≥ 7 / 2` on `kernelK1` for every nonnegative dual
vector `λ ≥ 0`. -/
theorem kernelK1_duality_gap {lam : Fin 6 → ℝ} (hlam : ∀ t : Fin 6, 0 ≤ lam t) :
    optimalJointValue kernelK1 + 7 / 2 ≤ lagrangianBound kernelK1 lam := by
  have hlag := le_lagrangianBound_kernelK1 hlam
  rw [optimalJointValue_kernelK1]
  linarith

/-- The per-resource Lagrangian slack on `kernelK1` is at least `γ = 7 / 6 > 0` for every
nonnegative dual vector `λ ≥ 0`, and equals `7 / 6` at `kernelK1OptDual`. -/
theorem kernelK1_per_resource_slack {lam : Fin 6 → ℝ} (hlam : ∀ t : Fin 6, 0 ≤ lam t) :
    (7 / 6 : ℝ) ≤ (lagrangianBound kernelK1 lam - optimalJointValue kernelK1) / 3 ∧
      (lagrangianBound kernelK1 kernelK1OptDual - optimalJointValue kernelK1) / 3 = 7 / 6 := by
  have hgap := kernelK1_duality_gap hlam
  rw [optimalJointValue_kernelK1] at hgap ⊢
  rw [lagrangianBound_kernelK1OptDual]
  constructor <;> linarith

end KernelK1

/-! ### Section 6, Theorem 3: Replicated Family and All Fleet Sizes `K ≥ 3` -/

section Theorem3

/-- Replicating Kernel `K_1` into `n ≥ 1` disjoint copies yields a scenario of fleet size
`K = n * 3` whose per-resource Lagrangian slack is at least `γ = 7 / 6 > 0` for every nonnegative
dual vector `λ ≥ 0`, with equality attained at `replicateDual n kernelK1OptDual`. -/
theorem per_resource_slack_replicate_kernelK1 {n : ℕ} (hn : 0 < n)
    {lam : Fin (n * 6) → ℝ} (hlam : ∀ t : Fin (n * 6), 0 ≤ lam t) :
    (7 / 6 : ℝ) ≤ (lagrangianBound (replicateScenario n kernelK1) lam -
        optimalJointValue (replicateScenario n kernelK1)) / ((n * 3 : ℕ) : ℝ) ∧
      (lagrangianBound (replicateScenario n kernelK1) (replicateDual n kernelK1OptDual) -
        optimalJointValue (replicateScenario n kernelK1)) / ((n * 3 : ℕ) : ℝ) = 7 / 6 := by
  have hle := per_resource_slack_replicateScenario (sc := kernelK1) (g₀ := 7 / 2)
    (by decide) hn (fun _ hlam₀ ↦ kernelK1_duality_gap hlam₀) hlam
  refine ⟨by linarith, ?_⟩
  rw [lagrangianBound_replicateDual, optimalJointValue_replicateScenario,
    lagrangianBound_kernelK1OptDual, optimalJointValue_kernelK1, Nat.cast_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hrew : ((n : ℝ) * (89 / 2) - (n : ℝ) * 41) = (n : ℝ) * (7 / 2) := by ring
  rw [hrew, mul_div_mul_left (7 / 2 : ℝ) ((3 : ℕ) : ℝ) hn_ne]
  norm_num

/-- Clock-model `n`-fold disjoint replication of Kernel `K_1`, constructed directly via
`FleetScenario.ofClockModel` (`replicateClockModel`). -/
def kernelK1Replicated (n : ℕ) : FleetScenario (Fin n × Fin 3) (n * 3) (n * 6) :=
  replicateClockModel n kernelK1InitState kernelK1Loads (fun _ ↦ 0)
    (fun _ l ↦ l.baseReward) 0 (fun _ ↦ 0)

/-- The clock-model replicated Kernel `K_1` family `kernelK1Replicated n` (`n ≥ 1`) has
per-resource Lagrangian slack at least `γ = 7 / 6 > 0` for every nonnegative dual vector `λ ≥ 0`,
with equality attained at `replicateDual n kernelK1OptDual`. -/
theorem per_resource_slack_kernelK1Replicated {n : ℕ} (hn : 0 < n)
    {lam : Fin (n * 6) → ℝ} (hlam : ∀ t : Fin (n * 6), 0 ≤ lam t) :
    (7 / 6 : ℝ) ≤ (lagrangianBound (kernelK1Replicated n) lam -
        optimalJointValue (kernelK1Replicated n)) / ((n * 3 : ℕ) : ℝ) ∧
      (lagrangianBound (kernelK1Replicated n) (replicateDual n kernelK1OptDual) -
        optimalJointValue (kernelK1Replicated n)) / ((n * 3 : ℕ) : ℝ) = 7 / 6 := by
  simp only [kernelK1Replicated, lagrangianBound_replicateClockModel_eq,
    optimalJointValue_replicateClockModel_eq, ← kernelK1_eq_ofClockModel]
  exact per_resource_slack_replicate_kernelK1 hn hlam

/-- There exist clock-model instance families of the relocating, clock-constrained fleet model of
unbounded fleet size `K = n * 3` (`n ≥ 1`), explicitly realized via `FleetScenario.ofClockModel`
with physically valid load and clock parameters, and a strictly positive constant `γ = 7 / 6 > 0`
such that `[L(λ) - V*] / K ≥ γ` holds for every nonnegative dual vector `λ ≥ 0` (and the minimum
over `λ ≥ 0` equals `γ`). -/
theorem exists_instance_family_per_resource_slack_ge :
    ∃ (γ : ℝ) (scFamily : (n : ℕ) → FleetScenario (Fin n × Fin 3) (n * 3) (n * 6)),
      0 < γ ∧ ∀ (n : ℕ), 0 < n →
        (∃ (init : Fin (n * 3) → ResourceState (Fin n × Fin 3))
            (loads : Fin (n * 6) → LoadTender (Fin n × Fin 3))
            (rest : LoadTender (Fin n × Fin 3) → ℝ)
            (rew : ResourceState (Fin n × Fin 3) → LoadTender (Fin n × Fin 3) → ℝ)
            (omega : ℝ) (termVal : Fin n × Fin 3 → ℝ),
          scFamily n = FleetScenario.ofClockModel init loads rest rew omega termVal ∧
            (∀ t, 0 ≤ (loads t).travelTime ∧ 0 ≤ (loads t).driveRequired ∧
              (loads t).driveRequired ≤ (loads t).travelTime ∧ 0 ≤ (loads t).dutyRequired ∧
              (loads t).arrivalTime ≤ (loads t).pickupDeadline ∧ 0 ≤ rest (loads t)) ∧
            (∀ k, 0 ≤ (init k).driveClock ∧ 0 ≤ (init k).dutyClock)) ∧
        (∀ lam : Fin (n * 6) → ℝ, (∀ t : Fin (n * 6), 0 ≤ lam t) →
          γ ≤ (lagrangianBound (scFamily n) lam - optimalJointValue (scFamily n)) /
                ((n * 3 : ℕ) : ℝ)) ∧
        (∃ lamStar : Fin (n * 6) → ℝ, (∀ t : Fin (n * 6), 0 ≤ lamStar t) ∧
          (lagrangianBound (scFamily n) lamStar - optimalJointValue (scFamily n)) /
            ((n * 3 : ℕ) : ℝ) = γ) := by
  refine ⟨7 / 6, kernelK1Replicated, by norm_num, fun n hn ↦ ⟨?_, ?_, ?_⟩⟩
  · refine ⟨fun k ↦ tagResourceState k.divNat (kernelK1InitState k.modNat),
      fun t ↦ tagLoadTender t.divNat (kernelK1Loads t.modNat),
      fun _ ↦ 0, fun _ l ↦ (untagLoadTender l).baseReward, 0, fun _ ↦ 0,
      replicateClockModel_def n kernelK1InitState kernelK1Loads (fun _ ↦ 0)
        (fun _ l ↦ l.baseReward) 0 (fun _ ↦ 0), ?_, ?_⟩
    · intro t
      obtain ⟨h1, h2, h3, h4, h5⟩ := kernelK1Loads_valid t.modNat
      simp only [tagLoadTender_def]
      exact ⟨h1, h2, h3, h4, h5, le_rfl⟩
    · intro k
      simp only [tagResourceState_driveClock, tagResourceState_dutyClock]
      exact kernelK1InitState_valid k.modNat
  · exact fun _ hlam ↦ (per_resource_slack_kernelK1Replicated hn hlam).1
  · exact ⟨replicateDual n kernelK1OptDual,
      fun t ↦ by rw [replicateDual_def]; exact kernelK1OptDual_nonneg t.modNat,
      (per_resource_slack_kernelK1Replicated hn (fun t ↦ kernelK1OptDual_nonneg t.modNat)).2⟩

private def liftOptState {M : Type*} (x : ResourceState M) : ResourceState (Option M) where
  market := some x.market
  nextAvail := x.nextAvail
  driveClock := x.driveClock
  dutyClock := x.dutyClock

private def idleOptState {M : Type*} : ResourceState (Option M) where
  market := none
  nextAvail := 0
  driveClock := 0
  dutyClock := 0

private def liftOptLoad {M : Type*} (l : LoadTender M) : LoadTender (Option M) where
  arrivalTime := l.arrivalTime
  origin := some l.origin
  dest := some l.dest
  pickupDeadline := l.pickupDeadline
  travelTime := l.travelTime
  driveRequired := l.driveRequired
  dutyRequired := l.dutyRequired
  baseReward := l.baseReward

/-- Initial resource states for `kernelK1Padded K`: the first `(K / 3) * 3` resources replicate
`kernelK1` in markets `some (copy, m)`, while the `K % 3` remainder resources start in the
isolated market `none`. -/
def kernelK1PaddedInitState (K : ℕ) (k : Fin K) :
    ResourceState (Option (Fin (K / 3) × Fin 3)) :=
  if hk : k.val < (K / 3) * 3 then
    liftOptState ((replicateScenario (K / 3) kernelK1).initState ⟨k.val, hk⟩)
  else
    idleOptState

/-- Load tenders for `kernelK1Padded K`, lifted from `replicateScenario (K / 3) kernelK1` into
markets `some (copy, m)`. -/
def kernelK1PaddedLoads (K : ℕ) (t : Fin ((K / 3) * 6)) :
    LoadTender (Option (Fin (K / 3) × Fin 3)) :=
  liftOptLoad ((replicateScenario (K / 3) kernelK1).loads t)

/-- Padded Kernel `K_1` family for arbitrary fleet size `K`: `⌊K / 3⌋` disjoint copies of `K_1`
plus `K % 3` idle resources stationed in an isolated market `none` with no departing loads. -/
def kernelK1Padded (K : ℕ) : FleetScenario (Option (Fin (K / 3) × Fin 3)) K ((K / 3) * 6) :=
  FleetScenario.ofClockModel (kernelK1PaddedInitState K) (kernelK1PaddedLoads K)
    (fun _ ↦ 0) (fun _ l ↦ l.baseReward) 0 (fun _ ↦ 0)

/-- `kernelK1Padded K` is an instance of the clock-constrained model
`FleetScenario.ofClockModel`. -/
theorem kernelK1Padded_eq_ofClockModel (K : ℕ) :
    kernelK1Padded K =
      FleetScenario.ofClockModel (kernelK1PaddedInitState K) (kernelK1PaddedLoads K)
        (fun _ ↦ 0) (fun _ l ↦ l.baseReward) 0 (fun _ ↦ 0) := by
  rfl

@[simp] private lemma kernelK1Padded_initState (K : ℕ) :
    (kernelK1Padded K).initState = kernelK1PaddedInitState K := by
  rw [kernelK1Padded, FleetScenario.ofClockModel_initState]
@[simp] private lemma kernelK1Padded_loads (K : ℕ) :
    (kernelK1Padded K).loads = kernelK1PaddedLoads K := by
  rw [kernelK1Padded, FleetScenario.ofClockModel_loads]
@[simp] private lemma kernelK1Padded_feasible (K : ℕ) :
    (kernelK1Padded K).feasible = IsStateFeasible := by
  rw [kernelK1Padded, FleetScenario.ofClockModel_feasible]
@[simp] private lemma kernelK1Padded_serviceStep (K : ℕ) :
    (kernelK1Padded K).serviceStep = fun x l ↦ relocateState x l 0 := by
  rw [kernelK1Padded, FleetScenario.ofClockModel_serviceStep]
@[simp] private lemma kernelK1Padded_idleStep (K : ℕ) :
    (kernelK1Padded K).idleStep = fun x _ ↦ x := by
  rw [kernelK1Padded, FleetScenario.ofClockModel_idleStep]
@[simp] private lemma kernelK1Padded_reward (K : ℕ) :
    (kernelK1Padded K).reward = fun _ l ↦ l.baseReward := by
  rw [kernelK1Padded, FleetScenario.ofClockModel_reward]
@[simp] private lemma kernelK1Padded_omega (K : ℕ) :
    (kernelK1Padded K).omega = 0 := by
  rw [kernelK1Padded, FleetScenario.ofClockModel_omega]

private lemma replicateKernelK1_idleStep_eq (n : ℕ) (x : ResourceState (Fin n × Fin 3))
    (l : LoadTender (Fin n × Fin 3)) :
    (replicateScenario n kernelK1).idleStep x l = x := by
  rw [replicateScenario_idleStep]
  split_ifs
  · ext <;> simp [tagResourceState_def, untagResourceState_def]
  · rfl

private lemma kernelK1Padded_idle_market_eq_none (K : ℕ) {k : Fin K}
    (hk : ¬k.val < (K / 3) * 3) {a : Fin ((K / 3) * 6) → Bool}
    (ha : IsFeasibleResourcePlan (kernelK1Padded K) k a) (s : Fin ((K / 3) * 6 + 1)) :
    (resourceTrajectory (kernelK1Padded K) k a s).market = none := by
  induction s using Fin.induction with
  | zero =>
      rw [resourceTrajectory_zero]
      simp [kernelK1PaddedInitState, hk, idleOptState]
  | succ t ih =>
      rw [resourceTrajectory_succ]
      cases hat : a t
      · simpa using ih
      · exfalso
        have hfeas := (isFeasibleResourcePlan_iff (kernelK1Padded K) k a).1 ha t hat
        simp only [kernelK1Padded_feasible, kernelK1Padded_loads, isStateFeasible_iff] at hfeas
        rw [ih] at hfeas
        simp [kernelK1PaddedLoads, liftOptLoad] at hfeas

private lemma isFeasibleResourcePlan_kernelK1Padded_idle_iff (K : ℕ) {k : Fin K}
    (hk : ¬k.val < (K / 3) * 3) (a : Fin ((K / 3) * 6) → Bool) :
    IsFeasibleResourcePlan (kernelK1Padded K) k a ↔ a = fun _ ↦ false := by
  constructor
  · intro ha
    ext t
    cases hat : a t
    · rfl
    · exfalso
      have hfeas := (isFeasibleResourcePlan_iff (kernelK1Padded K) k a).1 ha t hat
      simp only [kernelK1Padded_feasible, kernelK1Padded_loads, isStateFeasible_iff] at hfeas
      rw [kernelK1Padded_idle_market_eq_none K hk ha t.castSucc] at hfeas
      simp [kernelK1PaddedLoads, liftOptLoad] at hfeas
  · rintro rfl
    exact isFeasibleResourcePlan_false (kernelK1Padded K) k

private lemma resourcePlanReward_kernelK1Padded_eq (K : ℕ) (k : Fin K)
    (a : Fin ((K / 3) * 6) → Bool) :
    resourcePlanReward (kernelK1Padded K) k a =
      ∑ t : Fin ((K / 3) * 6), if a t then (kernelK1Loads t.modNat).baseReward else 0 := by
  rw [resourcePlanReward_def]
  simp [kernelK1PaddedLoads, liftOptLoad]

private lemma dualResourcePlanValue_kernelK1Padded_eq (K : ℕ) (k : Fin K)
    (lam : Fin ((K / 3) * 6) → ℝ) (a : Fin ((K / 3) * 6) → Bool) :
    dualResourcePlanValue (kernelK1Padded K) k lam a =
      ∑ t : Fin ((K / 3) * 6),
        if a t then (kernelK1Loads t.modNat).baseReward - lam t else 0 := by
  rw [dualResourcePlanValue_def]
  simp [kernelK1PaddedLoads, liftOptLoad]

private lemma resourcePlanReward_replicateKernelK1_eq (n : ℕ) (k : Fin (n * 3))
    (a : Fin (n * 6) → Bool) :
    resourcePlanReward (replicateScenario n kernelK1) k a =
      ∑ t : Fin (n * 6), if a t then (kernelK1Loads t.modNat).baseReward else 0 := by
  rw [resourcePlanReward_def]
  simp [untagLoadTender_tagLoadTender]

private lemma dualResourcePlanValue_replicateKernelK1_eq (n : ℕ) (k : Fin (n * 3))
    (lam : Fin (n * 6) → ℝ) (a : Fin (n * 6) → Bool) :
    dualResourcePlanValue (replicateScenario n kernelK1) k lam a =
      ∑ t : Fin (n * 6), if a t then (kernelK1Loads t.modNat).baseReward - lam t else 0 := by
  rw [dualResourcePlanValue_def]
  simp [untagLoadTender_tagLoadTender]

private lemma subproblemOptimalValue_kernelK1Padded_idle (K : ℕ) {k : Fin K}
    (hk : ¬k.val < (K / 3) * 3) (lam : Fin ((K / 3) * 6) → ℝ) :
    subproblemOptimalValue (kernelK1Padded K) k lam = 0 := by
  apply le_antisymm
  · rw [subproblemOptimalValue_def, Finset.sup'_le_iff]
    intro a ha
    have ha_eq : a = fun _ ↦ false :=
      (isFeasibleResourcePlan_kernelK1Padded_idle_iff K hk a).1
        ((mem_feasibleResourcePlans_iff (kernelK1Padded K) k a).1 ha)
    rw [ha_eq, dualResourcePlanValue_kernelK1Padded_eq]
    simp
  · have hle := dualResourcePlanValue_le_subproblemOptimalValue
      (isFeasibleResourcePlan_false (kernelK1Padded K) k) lam
    rw [dualResourcePlanValue_kernelK1Padded_eq] at hle
    simpa using hle

private lemma kernelK1Padded_active_market_copy (K : ℕ) {k : Fin K}
    (hk : k.val < (K / 3) * 3) {a : Fin ((K / 3) * 6) → Bool}
    (ha : IsFeasibleResourcePlan (kernelK1Padded K) k a) (s : Fin ((K / 3) * 6 + 1)) :
    ∃ m : Fin 3,
      (resourceTrajectory (kernelK1Padded K) k a s).market =
        some ((⟨k.val, hk⟩ : Fin ((K / 3) * 3)).divNat, m) := by
  let k' : Fin ((K / 3) * 3) := ⟨k.val, hk⟩
  induction s using Fin.induction with
  | zero =>
      refine ⟨(kernelK1InitState k'.modNat).market, ?_⟩
      rw [resourceTrajectory_zero]
      simp [kernelK1PaddedInitState, hk, liftOptState, k']
  | succ t ih =>
      rcases ih with ⟨m, hm⟩
      rw [resourceTrajectory_succ]
      cases hat : a t
      · exact ⟨m, by simpa using hm⟩
      · have hfeas := (isFeasibleResourcePlan_iff (kernelK1Padded K) k a).1 ha t hat
        simp only [kernelK1Padded_feasible, kernelK1Padded_loads, isStateFeasible_iff] at hfeas
        rw [hm] at hfeas
        have hpair : (k'.divNat, m) = (t.divNat, (kernelK1Loads t.modNat).origin) := by
          simpa [kernelK1PaddedLoads, liftOptLoad] using Option.some.inj hfeas.1
        have hdiv : t.divNat = k'.divNat := (congrArg Prod.fst hpair).symm
        refine ⟨(kernelK1Loads t.modNat).dest, ?_⟩
        simp [kernelK1PaddedLoads, liftOptLoad, hdiv, k']

private lemma kernelK1Padded_active_trajectory_eq (K : ℕ) {k : Fin K}
    (hk : k.val < (K / 3) * 3) {a : Fin ((K / 3) * 6) → Bool}
    (hsupp : ∀ t : Fin ((K / 3) * 6),
      t.divNat ≠ (⟨k.val, hk⟩ : Fin ((K / 3) * 3)).divNat → a t = false)
    (s : Fin ((K / 3) * 6 + 1)) :
    resourceTrajectory (kernelK1Padded K) k a s =
      liftOptState (resourceTrajectory (replicateScenario (K / 3) kernelK1) ⟨k.val, hk⟩ a s) := by
  let k' : Fin ((K / 3) * 3) := ⟨k.val, hk⟩
  induction s using Fin.induction with
  | zero =>
      rw [resourceTrajectory_zero, resourceTrajectory_zero]
      simp [kernelK1PaddedInitState, hk]
  | succ t ih =>
      rw [resourceTrajectory_succ, resourceTrajectory_succ, ih]
      cases hat : a t
      · simp only [Bool.false_eq_true, ↓reduceIte, kernelK1Padded_idleStep]
        rw [replicateKernelK1_idleStep_eq]
      · have hdiv : t.divNat = k'.divNat := by
          by_contra hne
          rw [hsupp t hne] at hat
          cases hat
        have hcopy :
            (resourceTrajectory (replicateScenario (K / 3) kernelK1) k' a t.castSucc).market.1 =
              k'.divNat :=
          resourceTrajectory_replicateScenario_copy kernelK1 k' a t.castSucc
        simp only [↓reduceIte, kernelK1Padded_serviceStep, kernelK1Padded_loads,
          replicateScenario_serviceStep, replicateScenario_loads, kernelK1_serviceStep,
          kernelK1_loads, untagLoadTender_tagLoadTender]
        ext <;>
          simp [kernelK1PaddedLoads, liftOptState, liftOptLoad, tagLoadTender_def,
            untagResourceState_def, hcopy, hdiv, k']

private lemma isFeasibleResourcePlan_kernelK1Padded_active_iff (K : ℕ) {k : Fin K}
    (hk : k.val < (K / 3) * 3) (a : Fin ((K / 3) * 6) → Bool) :
    IsFeasibleResourcePlan (kernelK1Padded K) k a ↔
      IsFeasibleResourcePlan (replicateScenario (K / 3) kernelK1) ⟨k.val, hk⟩ a := by
  let k' : Fin ((K / 3) * 3) := ⟨k.val, hk⟩
  constructor
  · intro ha
    have hsupp : ∀ t : Fin ((K / 3) * 6), t.divNat ≠ k'.divNat → a t = false := by
      intro t ht
      cases hat : a t
      · rfl
      · exfalso
        have hfeas := (isFeasibleResourcePlan_iff (kernelK1Padded K) k a).1 ha t hat
        simp only [kernelK1Padded_feasible, kernelK1Padded_loads, isStateFeasible_iff] at hfeas
        rcases kernelK1Padded_active_market_copy K hk ha t.castSucc with ⟨m, hm⟩
        rw [hm] at hfeas
        have hpair : (k'.divNat, m) = (t.divNat, (kernelK1Loads t.modNat).origin) := by
          simpa [kernelK1PaddedLoads, liftOptLoad] using Option.some.inj hfeas.1
        exact ht (congrArg Prod.fst hpair).symm
    rw [isFeasibleResourcePlan_iff]
    intro t hat
    have hfeas := (isFeasibleResourcePlan_iff (kernelK1Padded K) k a).1 ha t hat
    rw [kernelK1Padded_active_trajectory_eq K hk hsupp t.castSucc] at hfeas
    simp only [kernelK1Padded_feasible, kernelK1Padded_loads, kernelK1PaddedLoads, liftOptState,
      liftOptLoad, isStateFeasible_iff, Option.some.injEq, replicateScenario_loads,
      kernelK1_loads, tagLoadTender_def] at hfeas
    rw [replicateScenario_feasible, replicateScenario_loads, kernelK1_feasible, kernelK1_loads,
      untagLoadTender_tagLoadTender, isStateFeasible_iff, tagLoadTender_origin,
      untagResourceState_def]
    exact ⟨congrArg Prod.fst hfeas.1, congrArg Prod.snd hfeas.1,
      hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2⟩
  · intro ha
    have hsupp : ∀ t : Fin ((K / 3) * 6), t.divNat ≠ k'.divNat → a t = false :=
      fun t ht ↦ eq_false_of_isFeasibleResourcePlan_replicateScenario ha ht
    rw [isFeasibleResourcePlan_iff]
    intro t hat
    have hfeas := (isFeasibleResourcePlan_iff (replicateScenario (K / 3) kernelK1) k' a).1 ha t hat
    rw [replicateScenario_feasible, replicateScenario_loads, kernelK1_feasible, kernelK1_loads,
      untagLoadTender_tagLoadTender, isStateFeasible_iff, tagLoadTender_origin,
      untagResourceState_def] at hfeas
    rw [kernelK1Padded_active_trajectory_eq K hk hsupp t.castSucc]
    simp only [kernelK1Padded_feasible, kernelK1Padded_loads, kernelK1PaddedLoads, liftOptState,
      liftOptLoad, isStateFeasible_iff, Option.some.injEq, replicateScenario_loads,
      kernelK1_loads, tagLoadTender_def]
    exact ⟨Prod.ext hfeas.1 hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2⟩

private lemma subproblemOptimalValue_kernelK1Padded_active (K : ℕ) {k : Fin K}
    (hk : k.val < (K / 3) * 3) (lam : Fin ((K / 3) * 6) → ℝ) :
    subproblemOptimalValue (kernelK1Padded K) k lam =
      subproblemOptimalValue (replicateScenario (K / 3) kernelK1) ⟨k.val, hk⟩ lam := by
  apply le_antisymm
  · rw [subproblemOptimalValue_def, Finset.sup'_le_iff]
    intro a ha
    have hfeas := (isFeasibleResourcePlan_kernelK1Padded_active_iff K hk a).1
      ((mem_feasibleResourcePlans_iff (kernelK1Padded K) k a).1 ha)
    rw [dualResourcePlanValue_kernelK1Padded_eq, ← dualResourcePlanValue_replicateKernelK1_eq]
    exact dualResourcePlanValue_le_subproblemOptimalValue hfeas lam
  · rw [subproblemOptimalValue_def, Finset.sup'_le_iff]
    intro a ha
    have hfeas := (isFeasibleResourcePlan_kernelK1Padded_active_iff K hk a).2
      ((mem_feasibleResourcePlans_iff (replicateScenario (K / 3) kernelK1) ⟨k.val, hk⟩ a).1 ha)
    rw [dualResourcePlanValue_replicateKernelK1_eq, ← dualResourcePlanValue_kernelK1Padded_eq]
    exact dualResourcePlanValue_le_subproblemOptimalValue hfeas lam

private lemma sum_fin_split {m K : ℕ} (hm : m ≤ K) (f : Fin K → ℝ)
    (hzero : ∀ k : Fin K, ¬k.val < m → f k = 0) :
    (∑ k : Fin K, f k) = ∑ k' : Fin m, f (Fin.castLE hm k') := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hm)))]
  · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hm h)]
  · intro k _ hk_not
    apply hzero k
    intro hlt
    apply hk_not
    rw [Finset.mem_image]
    exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- The Lagrangian upper bound on `kernelK1Padded K` coincides identically with the Lagrangian
bound on `replicateScenario (K / 3) kernelK1`, since the `K % 3` isolated-market resources
contribute zero subproblem value. -/
theorem lagrangianBound_kernelK1Padded_eq_replicate (K : ℕ) (lam : Fin ((K / 3) * 6) → ℝ) :
    lagrangianBound (kernelK1Padded K) lam =
      lagrangianBound (replicateScenario (K / 3) kernelK1) lam := by
  rw [lagrangianBound_def, lagrangianBound_def]
  congr 1
  rw [sum_fin_split (Nat.div_mul_le_self K 3)
    (fun k ↦ subproblemOptimalValue (kernelK1Padded K) k lam)
    (fun k hk ↦ subproblemOptimalValue_kernelK1Padded_idle K hk lam)]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  exact subproblemOptimalValue_kernelK1Padded_active K k'.isLt lam

/-- Every nonnegative dual vector `λ ≥ 0` on `kernelK1Padded K` satisfies
`⌊K / 3⌋ * (89 / 2) ≤ L(λ; kernelK1Padded K)`. -/
theorem le_lagrangianBound_kernelK1Padded (K : ℕ) {lam : Fin ((K / 3) * 6) → ℝ}
    (hlam : ∀ t : Fin ((K / 3) * 6), 0 ≤ lam t) :
    ((K / 3 : ℕ) : ℝ) * (89 / 2) ≤ lagrangianBound (kernelK1Padded K) lam := by
  rw [lagrangianBound_kernelK1Padded_eq_replicate]
  exact le_lagrangianBound_replicateScenario (fun _ h ↦ le_lagrangianBound_kernelK1 h) hlam

/-- The exact integer optimal value of `kernelK1Padded K` is `⌊K / 3⌋ * 41`. -/
theorem optimalJointValue_kernelK1Padded (K : ℕ) :
    optimalJointValue (kernelK1Padded K) = ((K / 3 : ℕ) : ℝ) * 41 := by
  have hm : (K / 3) * 3 ≤ K := Nat.div_mul_le_self K 3
  have hEq :
      optimalJointValue (kernelK1Padded K) =
        optimalJointValue (replicateScenario (K / 3) kernelK1) := by
    apply le_antisymm
    · rw [optimalJointValue_def, Finset.sup'_le_iff]
      intro π hπ_mem
      have hπ := (mem_feasibleJointPlans_iff (kernelK1Padded K) π).1 hπ_mem
      let πBase : JointPlan ((K / 3) * 3) ((K / 3) * 6) := fun t ↦
        match π t with
        | some k => if hk : k.val < (K / 3) * 3 then some ⟨k.val, hk⟩ else none
        | none => none
      have hind : ∀ k' : Fin ((K / 3) * 3),
          jointAssignInd πBase k' = jointAssignInd π (Fin.castLE hm k') := by
        intro k'
        ext t
        rw [jointAssignInd_def, jointAssignInd_def, Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, πBase]
        rcases π t with _ | k
        · simp
        · by_cases hk : k.val < (K / 3) * 3
          · simp [hk, Fin.ext_iff]
          · have hne : k ≠ Fin.castLE hm k' := fun heq ↦ hk (heq ▸ k'.isLt)
            simp [hk, hne]
      have hπBase : IsFeasibleJointPlan (replicateScenario (K / 3) kernelK1) πBase := by
        rw [isFeasibleJointPlan_iff]
        intro k'
        rw [hind k']
        exact (isFeasibleResourcePlan_kernelK1Padded_active_iff K k'.isLt _).1
          ((isFeasibleJointPlan_iff (kernelK1Padded K) π).1 hπ (Fin.castLE hm k'))
      have hval :
          jointPlanValue (kernelK1Padded K) π =
            jointPlanValue (replicateScenario (K / 3) kernelK1) πBase := by
        rw [jointPlanValue_def, jointPlanValue_def]
        rw [sum_fin_split hm
          (fun k ↦ resourcePlanReward (kernelK1Padded K) k (jointAssignInd π k))]
        · refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [hind k', resourcePlanReward_kernelK1Padded_eq,
            resourcePlanReward_replicateKernelK1_eq]
        · intro k hk
          have hfalse : jointAssignInd π k = fun _ ↦ false :=
            (isFeasibleResourcePlan_kernelK1Padded_idle_iff K hk _).1
              ((isFeasibleJointPlan_iff (kernelK1Padded K) π).1 hπ k)
          rw [hfalse, resourcePlanReward_kernelK1Padded_eq]
          simp
      rw [hval]
      exact jointPlanValue_le_optimalJointValue hπBase
    · obtain ⟨πBase, hπBase_mem, hπBase_eq⟩ :=
        Finset.exists_mem_eq_sup' (feasibleJointPlans_nonempty (replicateScenario (K / 3) kernelK1))
          (jointPlanValue (replicateScenario (K / 3) kernelK1))
      have hπBase := (mem_feasibleJointPlans_iff (replicateScenario (K / 3) kernelK1) πBase).1
        hπBase_mem
      let π : JointPlan K ((K / 3) * 6) := fun t ↦ (πBase t).map (Fin.castLE hm)
      have hind_active : ∀ k' : Fin ((K / 3) * 3),
          jointAssignInd π (Fin.castLE hm k') = jointAssignInd πBase k' := by
        intro k'
        ext t
        rw [jointAssignInd_def, jointAssignInd_def, Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, π]
        rcases πBase t with _ | j
        · simp
        · simp [(Fin.castLE_injective hm).eq_iff]
      have hind_idle : ∀ k : Fin K, ¬k.val < (K / 3) * 3 →
          jointAssignInd π k = fun _ ↦ false := by
        intro k hk
        ext t
        rw [jointAssignInd_def, decide_eq_false_iff_not]
        dsimp only [π]
        rcases πBase t with _ | j
        · simp
        · intro heq
          have hj : Fin.castLE hm j = k := Option.some.inj heq
          exact hk (hj ▸ j.isLt)
      have hπ : IsFeasibleJointPlan (kernelK1Padded K) π := by
        rw [isFeasibleJointPlan_iff]
        intro k
        by_cases hk : k.val < (K / 3) * 3
        · have hk_eq : k = Fin.castLE hm ⟨k.val, hk⟩ := Fin.ext rfl
          rw [hk_eq, hind_active ⟨k.val, hk⟩]
          exact (isFeasibleResourcePlan_kernelK1Padded_active_iff K hk _).2
            ((isFeasibleJointPlan_iff (replicateScenario (K / 3) kernelK1) πBase).1 hπBase
              ⟨k.val, hk⟩)
        · rw [hind_idle k hk]
          exact isFeasibleResourcePlan_false (kernelK1Padded K) k
      have hval :
          jointPlanValue (kernelK1Padded K) π =
            jointPlanValue (replicateScenario (K / 3) kernelK1) πBase := by
        rw [jointPlanValue_def, jointPlanValue_def]
        rw [sum_fin_split hm
          (fun k ↦ resourcePlanReward (kernelK1Padded K) k (jointAssignInd π k))]
        · refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [hind_active k', resourcePlanReward_kernelK1Padded_eq,
            resourcePlanReward_replicateKernelK1_eq]
        · intro k hk
          rw [hind_idle k hk, resourcePlanReward_kernelK1Padded_eq]
          simp
      rw [optimalJointValue_def, hπBase_eq, ← hval]
      exact jointPlanValue_le_optimalJointValue hπ
  rw [hEq, optimalJointValue_replicateScenario, optimalJointValue_kernelK1]

/-- Universal persistence of per-resource Lagrangian slack across **every** fleet size `K ≥ 3`:
there exists a uniform constant `γ = 7 / 10 > 0` such that for every `K ≥ 3`, the clock-model
instance `kernelK1Padded K` is explicitly realized via `FleetScenario.ofClockModel` with physically
valid load and clock parameters and satisfies `[L(λ) - V*] / K ≥ γ` for all nonnegative dual
vectors `λ ≥ 0`. -/
theorem exists_instance_family_all_fleet_sizes_ge_three :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ K : ℕ, 3 ≤ K →
        ∃ (M : Type) (N : ℕ) (sc : FleetScenario M K N)
          (init : Fin K → ResourceState M) (loads : Fin N → LoadTender M)
          (rest : LoadTender M → ℝ) (rew : ResourceState M → LoadTender M → ℝ)
          (omega : ℝ) (termVal : M → ℝ),
          sc = FleetScenario.ofClockModel init loads rest rew omega termVal ∧
            (∀ t, 0 ≤ (loads t).travelTime ∧ 0 ≤ (loads t).driveRequired ∧
              (loads t).driveRequired ≤ (loads t).travelTime ∧ 0 ≤ (loads t).dutyRequired ∧
              (loads t).arrivalTime ≤ (loads t).pickupDeadline ∧ 0 ≤ rest (loads t)) ∧
            (∀ k, 0 ≤ (init k).driveClock ∧ 0 ≤ (init k).dutyClock) ∧
            ∀ lam : Fin N → ℝ, (∀ t : Fin N, 0 ≤ lam t) →
              γ ≤ (lagrangianBound sc lam - optimalJointValue sc) / (K : ℝ) := by
  refine ⟨7 / 10, by norm_num, fun K hK ↦
    ⟨Option (Fin (K / 3) × Fin 3), (K / 3) * 6, kernelK1Padded K,
      kernelK1PaddedInitState K, kernelK1PaddedLoads K,
      fun _ ↦ 0, fun _ l ↦ l.baseReward, 0, fun _ ↦ 0, rfl, ?_, ?_, fun lam hlam ↦ ?_⟩⟩
  · intro t
    obtain ⟨h1, h2, h3, h4, h5⟩ := kernelK1Loads_valid t.modNat
    simp only [kernelK1PaddedLoads, liftOptLoad, replicateScenario_loads, kernelK1_loads,
      tagLoadTender_def]
    exact ⟨h1, h2, h3, h4, h5, le_rfl⟩
  · intro k
    unfold kernelK1PaddedInitState
    split_ifs with hk
    · simp only [liftOptState, replicateScenario_initState, kernelK1_initState,
        tagResourceState_driveClock, tagResourceState_dutyClock]
      exact kernelK1InitState_valid (⟨k.val, hk⟩ : Fin ((K / 3) * 3)).modNat
    · exact ⟨le_rfl, le_rfl⟩
  · have hlag := le_lagrangianBound_kernelK1Padded K hlam
    rw [optimalJointValue_kernelK1Padded K]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK_le : K ≤ 5 * (K / 3) := by omega
    have hK_le_real : (K : ℝ) ≤ 5 * ((K / 3 : ℕ) : ℝ) := by exact_mod_cast hK_le
    rw [le_div_iff₀ hK_pos]
    linarith

end Theorem3

end Papers.arxiv_2607_16891

end
