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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relocating Clock-Constrained Fleet Model and Online Dual-Price Policy

This module formalizes Sections 2 and 3 of Aswin Chandrasekaran, *"Certified-Gap Dual-Price
Policies for Real-Time
Truckload Bid Acceptance with Relocating, Clock-Constrained Resources"* (`arXiv:2607.16891v1`).

## Main declarations

* `ResourceState`, `LoadTender`, `IsStateFeasible`, `stateFeasibleInd`, `relocateState`,
  `renewClocks`, `benchmarkRenewClocks`: Section 2.1 model primitives.
* `FleetScenario`, `FleetScenario.ofClockModel`, `resourceTrajectory`, `IsFeasibleResourcePlan`,
  `feasibleResourcePlans`, `resourcePlanReward`, `JointPlan`, `jointAssignInd`,
  `sum_jointAssignInd_le_one`, `IsFeasibleJointPlan`, `feasibleJointPlans`, `jointPlanValue`,
  `optimalJointValue`: Section 2.2 finite-horizon joint control problem.
* `dualResourcePlanValue`, `subproblemOptimalValue`, `lagrangianBound`, `certifiedGap`:
  Section 2.3 Lagrangian per-resource decomposition.
* `GridLoad`, `aggValueToGo`, `spatialGradient`, `dualPriceScore`, `acceptZeroMargin`,
  `acceptWithMargin`, `IsBestFeasibleTruck`, `dualPriceDecision`: Section 3 surrogates and
  three-step decision rule.
* `runOnlinePolicy`, `runDualPricePolicy`, `isFeasibleJointPlan_runOnlinePolicy`,
  `isFeasibleJointPlan_runDualPricePolicy`: executable online policy producing a provably feasible
  `JointPlan` on any `FleetScenario`.

## Source correspondence

* `\label{sec:model}` (§2.1–2.2): `ResourceState`, `LoadTender`, `IsStateFeasible`,
  `relocateState`, `renewClocks`, `benchmarkRenewClocks`, `FleetScenario`, `resourceTrajectory`,
  `JointPlan`, `jointPlanValue`, `optimalJointValue`.
* `\label{sec:lagrangian}`, `\label{eq:lag}` (§2.3, Eq. (1)): `dualResourcePlanValue`,
  `subproblemOptimalValue`, `lagrangianBound`, `certifiedGap`.
* `\label{sec:policy}`, `\label{eq:policy}` (§3.1–3.2, Eqs. (2)–(5)): `GridLoad`,
  `aggValueToGo`, `spatialGradient`, `dualPriceScore`, `acceptZeroMargin`, `acceptWithMargin`,
  `IsBestFeasibleTruck`, `dualPriceDecision`, `runOnlinePolicy`, `runDualPricePolicy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_16891

/-! ### Section 2.1: Resources, requests, and controlled relocation -/

/-- State `x_k = (m_k, τ_k, h_k, d_k)` of a relocating, clock-constrained truck resource:
current market `market`, next-available time `nextAvail`, remaining drive clock `driveClock`,
and remaining duty clock `dutyClock`. -/
@[ext]
structure ResourceState (M : Type*) where
  /-- Current market location `m_k ∈ M`. -/
  market : M
  /-- Next-available timestamp `τ_k`. -/
  nextAvail : ℝ
  /-- Remaining HOS drive clock `h_k`. -/
  driveClock : ℝ
  /-- Remaining HOS duty clock `d_k`. -/
  dutyClock : ℝ

/-- A truckload request (load tender) `ℓ` arriving at `arrivalTime` from `origin` to `dest` with
appointment window deadline `pickupDeadline`, service travel time `travelTime`, HOS clock
consumption `(driveRequired, dutyRequired)`, and base reward `baseReward`. -/
@[ext]
structure LoadTender (M : Type*) where
  /-- Arrival timestamp `t_ℓ`. -/
  arrivalTime : ℝ
  /-- Origin market `o(ℓ)`. -/
  origin : M
  /-- Destination market `δ(ℓ)`. -/
  dest : M
  /-- Appointment window upper bound for pickup. -/
  pickupDeadline : ℝ
  /-- Service travel duration `tt(ℓ)`. -/
  travelTime : ℝ
  /-- Drive clock consumed by serving `ℓ`. -/
  driveRequired : ℝ
  /-- Duty clock consumed by serving `ℓ`. -/
  dutyRequired : ℝ
  /-- Base reward `r̄(ℓ)`. -/
  baseReward : ℝ

section Primitives

variable {M : Type*}

/-- State-dependent feasibility predicate `f(x, ℓ) = 1`: the resource is located in the load's
origin market, is available no later than the pickup deadline, and has sufficient remaining drive
and duty clocks to complete service. -/
def IsStateFeasible (x : ResourceState M) (l : LoadTender M) : Prop :=
  x.market = l.origin ∧
    x.nextAvail ≤ l.pickupDeadline ∧
    l.driveRequired ≤ x.driveClock ∧
    l.dutyRequired ≤ x.dutyClock

theorem isStateFeasible_def (x : ResourceState M) (l : LoadTender M) :
    IsStateFeasible x l ↔
      x.market = l.origin ∧
        x.nextAvail ≤ l.pickupDeadline ∧
        l.driveRequired ≤ x.driveClock ∧
        l.dutyRequired ≤ x.dutyClock := by
  rfl

@[simp, grind =]
theorem isStateFeasible_iff (x : ResourceState M) (l : LoadTender M) :
    IsStateFeasible x l ↔
      x.market = l.origin ∧
        x.nextAvail ≤ l.pickupDeadline ∧
        l.driveRequired ≤ x.driveClock ∧
        l.dutyRequired ≤ x.dutyClock := by
  rfl

/-- `{0, 1}`-valued state-dependent feasibility indicator `f(x, ℓ) ∈ {0, 1}`. -/
def stateFeasibleInd [DecidableEq M] (x : ResourceState M) (l : LoadTender M) : ℝ :=
  if x.market = l.origin ∧
      x.nextAvail ≤ l.pickupDeadline ∧
      l.driveRequired ≤ x.driveClock ∧
      l.dutyRequired ≤ x.dutyClock then 1 else 0

theorem stateFeasibleInd_def [DecidableEq M] (x : ResourceState M) (l : LoadTender M) :
    stateFeasibleInd x l =
      if x.market = l.origin ∧
          x.nextAvail ≤ l.pickupDeadline ∧
          l.driveRequired ≤ x.driveClock ∧
          l.dutyRequired ≤ x.dutyClock then 1 else 0 := by
  rfl

@[simp]
theorem stateFeasibleInd_eq_one_iff [DecidableEq M] (x : ResourceState M) (l : LoadTender M) :
    stateFeasibleInd x l = 1 ↔ IsStateFeasible x l := by
  rw [stateFeasibleInd_def, isStateFeasible_iff]
  split_ifs with h <;> simp [h]

@[simp]
theorem stateFeasibleInd_eq_zero_iff [DecidableEq M] (x : ResourceState M) (l : LoadTender M) :
    stateFeasibleInd x l = 0 ↔ ¬IsStateFeasible x l := by
  rw [stateFeasibleInd_def, isStateFeasible_iff]
  split_ifs with h <;> simp [h]

/-- The feasibility gate `f(x, ℓ)` takes values in `{0, 1}`. -/
theorem stateFeasibleInd_eq_zero_or_one [DecidableEq M] (x : ResourceState M) (l : LoadTender M) :
    stateFeasibleInd x l = 0 ∨ stateFeasibleInd x l = 1 := by
  rw [stateFeasibleInd_def]
  split_ifs <;> simp

/-- Controlled relocation operator `x ← S(x, ℓ)`: serving `ℓ` moves the resource to `l.dest`,
advances `nextAvail` to `max x.nextAvail l.arrivalTime + l.travelTime + restInserted`, and
subtracts `(l.driveRequired, l.dutyRequired)` from the drive and duty clocks. -/
def relocateState (x : ResourceState M) (l : LoadTender M) (restInserted : ℝ) :
    ResourceState M where
  market := l.dest
  nextAvail := max x.nextAvail l.arrivalTime + l.travelTime + restInserted
  driveClock := x.driveClock - l.driveRequired
  dutyClock := x.dutyClock - l.dutyRequired

theorem relocateState_def (x : ResourceState M) (l : LoadTender M) (restInserted : ℝ) :
    relocateState x l restInserted =
      { market := l.dest
        nextAvail := max x.nextAvail l.arrivalTime + l.travelTime + restInserted
        driveClock := x.driveClock - l.driveRequired
        dutyClock := x.dutyClock - l.dutyRequired } := by
  rfl

@[simp, grind =]
theorem relocateState_market (x : ResourceState M) (l : LoadTender M) (restInserted : ℝ) :
    (relocateState x l restInserted).market = l.dest := by
  rfl

@[simp, grind =]
theorem relocateState_nextAvail (x : ResourceState M) (l : LoadTender M) (restInserted : ℝ) :
    (relocateState x l restInserted).nextAvail =
      max x.nextAvail l.arrivalTime + l.travelTime + restInserted := by
  rfl

@[simp, grind =]
theorem relocateState_driveClock (x : ResourceState M) (l : LoadTender M) (restInserted : ℝ) :
    (relocateState x l restInserted).driveClock = x.driveClock - l.driveRequired := by
  rfl

@[simp, grind =]
theorem relocateState_dutyClock (x : ResourceState M) (l : LoadTender M) (restInserted : ℝ) :
    (relocateState x l restInserted).dutyClock = x.dutyClock - l.dutyRequired := by
  rfl

/-- Serving a cross-market load relocates the resource away from its prior pool market, and
positive drive-clock consumption strictly depletes `driveClock`. -/
theorem relocateState_relocates_and_depletes (x : ResourceState M) (l : LoadTender M)
    (restInserted : ℝ) (hdest : l.dest ≠ x.market) (hdrive : 0 < l.driveRequired) :
    (relocateState x l restInserted).market ≠ x.market ∧
      (relocateState x l restInserted).driveClock < x.driveClock := by
  refine ⟨by simpa using hdest, ?_⟩
  simp only [relocateState_driveClock]
  linarith

/-- Autonomous clock renewal operator: resting for `restDuration` in place preserves `x.market`,
advances `nextAvail` by `restDuration`, and restores `(driveClock, dutyClock)` to
`(fullDrive, fullDuty)`. -/
def renewClocks (x : ResourceState M) (restDuration fullDrive fullDuty : ℝ) : ResourceState M where
  market := x.market
  nextAvail := x.nextAvail + restDuration
  driveClock := fullDrive
  dutyClock := fullDuty

theorem renewClocks_def (x : ResourceState M) (restDuration fullDrive fullDuty : ℝ) :
    renewClocks x restDuration fullDrive fullDuty =
      { market := x.market
        nextAvail := x.nextAvail + restDuration
        driveClock := fullDrive
        dutyClock := fullDuty } := by
  rfl

@[simp, grind =]
theorem renewClocks_market (x : ResourceState M) (restDuration fullDrive fullDuty : ℝ) :
    (renewClocks x restDuration fullDrive fullDuty).market = x.market := by
  rfl

@[simp, grind =]
theorem renewClocks_nextAvail (x : ResourceState M) (restDuration fullDrive fullDuty : ℝ) :
    (renewClocks x restDuration fullDrive fullDuty).nextAvail = x.nextAvail + restDuration := by
  rfl

@[simp, grind =]
theorem renewClocks_driveClock (x : ResourceState M) (restDuration fullDrive fullDuty : ℝ) :
    (renewClocks x restDuration fullDrive fullDuty).driveClock = fullDrive := by
  rfl

@[simp, grind =]
theorem renewClocks_dutyClock (x : ResourceState M) (restDuration fullDrive fullDuty : ℝ) :
    (renewClocks x restDuration fullDrive fullDuty).dutyClock = fullDuty := by
  rfl

/-- The benchmark 11/14/10 HOS clock renewal: a 10-hour rest restores 11 hours of drive time and
14 hours of duty time. -/
def benchmarkRenewClocks (x : ResourceState M) : ResourceState M :=
  renewClocks x 10 11 14

theorem benchmarkRenewClocks_def (x : ResourceState M) :
    benchmarkRenewClocks x = renewClocks x 10 11 14 := by
  rfl

@[simp, grind =]
theorem benchmarkRenewClocks_market (x : ResourceState M) :
    (benchmarkRenewClocks x).market = x.market := by
  rfl

@[simp, grind =]
theorem benchmarkRenewClocks_nextAvail (x : ResourceState M) :
    (benchmarkRenewClocks x).nextAvail = x.nextAvail + 10 := by
  rfl

@[simp, grind =]
theorem benchmarkRenewClocks_driveClock (x : ResourceState M) :
    (benchmarkRenewClocks x).driveClock = 11 := by
  rfl

@[simp, grind =]
theorem benchmarkRenewClocks_dutyClock (x : ResourceState M) :
    (benchmarkRenewClocks x).dutyClock = 14 := by
  rfl

end Primitives

/-! ### Sections 2.2 & 2.3: Joint control problem and Lagrangian per-resource decomposition -/

/-- A realized fleet scenario `ξ` over `K` resources (`Fin K`) and `N` sequential load arrivals
(`Fin N`), packaging initial resource states `initState`, the arrival stream `loads`, the
deterministic `{0, 1}`-valued state-dependent feasibility gate `feasibleGate`, controlled
relocation `serviceStep`, between-arrival idle/renewal evolution `idleStep`, realized service
profit `reward`, terminal weight `omega`, and terminal market value potential `termVal`. -/
@[ext]
structure FleetScenario (M : Type*) (K N : ℕ) where
  /-- Initial resource states `x_k(0)`. -/
  initState : Fin K → ResourceState M
  /-- Sequential load arrivals `ℓ_1, ..., ℓ_N`. -/
  loads : Fin N → LoadTender M
  /-- Deterministic `{0, 1}`-valued state-dependent feasibility gate `f(x, ℓ) ∈ {0, 1}`. -/
  feasibleGate : ResourceState M → LoadTender M → Bool
  /-- Controlled relocation transition `S(x, ℓ)`. -/
  serviceStep : ResourceState M → LoadTender M → ResourceState M
  /-- Idle evolution / autonomous clock renewal when arrival `ℓ` is not served by the resource. -/
  idleStep : ResourceState M → LoadTender M → ResourceState M
  /-- Realized profit `r(x_k, ℓ_t)` upon feasible service. -/
  reward : ResourceState M → LoadTender M → ℝ
  /-- Terminal fleet potential weight `ω`. -/
  omega : ℝ
  /-- Terminal market potential `V : M → ℝ`. -/
  termVal : M → ℝ

/-- Predicate view `f(x, ℓ) = 1` of the deterministic `{0, 1}`-valued feasibility gate
`sc.feasibleGate`. -/
def FleetScenario.feasible {M : Type*} {K N : ℕ} (sc : FleetScenario M K N)
    (x : ResourceState M) (l : LoadTender M) : Prop :=
  sc.feasibleGate x l = true

theorem FleetScenario.feasible_def {M : Type*} {K N : ℕ} (sc : FleetScenario M K N)
    (x : ResourceState M) (l : LoadTender M) :
    sc.feasible x l ↔ sc.feasibleGate x l = true := by
  rfl

/-- Construct a `FleetScenario` directly from the clock-constrained feasibility and controlled
relocation primitives `IsStateFeasible` and `relocateState`. -/
def FleetScenario.ofClockModel {M : Type*} {K N : ℕ}
    (initState : Fin K → ResourceState M)
    (loads : Fin N → LoadTender M)
    (restInserted : LoadTender M → ℝ)
    (reward : ResourceState M → LoadTender M → ℝ)
    (omega : ℝ) (termVal : M → ℝ) : FleetScenario M K N where
  initState := initState
  loads := loads
  feasibleGate := fun x l ↦ @decide (IsStateFeasible x l) (Classical.propDecidable _)
  serviceStep := fun x l ↦ relocateState x l (restInserted l)
  idleStep := fun x _ ↦ x
  reward := reward
  omega := omega
  termVal := termVal

@[simp]
theorem FleetScenario.ofClockModel_initState {M : Type*} {K N : ℕ}
    (initState : Fin K → ResourceState M) (loads : Fin N → LoadTender M)
    (restInserted : LoadTender M → ℝ) (reward : ResourceState M → LoadTender M → ℝ)
    (omega : ℝ) (termVal : M → ℝ) :
    (FleetScenario.ofClockModel initState loads restInserted reward omega termVal).initState =
      initState := by
  rfl

@[simp]
theorem FleetScenario.ofClockModel_loads {M : Type*} {K N : ℕ}
    (initState : Fin K → ResourceState M) (loads : Fin N → LoadTender M)
    (restInserted : LoadTender M → ℝ) (reward : ResourceState M → LoadTender M → ℝ)
    (omega : ℝ) (termVal : M → ℝ) :
    (FleetScenario.ofClockModel initState loads restInserted reward omega termVal).loads =
      loads := by
  rfl

@[simp]
theorem FleetScenario.ofClockModel_feasibleGate {M : Type*} {K N : ℕ}
    (initState : Fin K → ResourceState M) (loads : Fin N → LoadTender M)
    (restInserted : LoadTender M → ℝ) (reward : ResourceState M → LoadTender M → ℝ)
    (omega : ℝ) (termVal : M → ℝ) (x : ResourceState M) (l : LoadTender M) :
    (FleetScenario.ofClockModel initState loads restInserted reward omega termVal).feasibleGate
        x l = true ↔
      IsStateFeasible x l := by
  exact @decide_eq_true_iff (IsStateFeasible x l) (Classical.propDecidable _)

@[simp]
theorem FleetScenario.ofClockModel_feasible {M : Type*} {K N : ℕ}
    (initState : Fin K → ResourceState M) (loads : Fin N → LoadTender M)
    (restInserted : LoadTender M → ℝ) (reward : ResourceState M → LoadTender M → ℝ)
    (omega : ℝ) (termVal : M → ℝ) :
    (FleetScenario.ofClockModel initState loads restInserted reward omega termVal).feasible =
      IsStateFeasible := by
  funext x l
  exact propext (@decide_eq_true_iff (IsStateFeasible x l) (Classical.propDecidable _))

@[simp]
theorem FleetScenario.ofClockModel_serviceStep {M : Type*} {K N : ℕ}
    (initState : Fin K → ResourceState M) (loads : Fin N → LoadTender M)
    (restInserted : LoadTender M → ℝ) (reward : ResourceState M → LoadTender M → ℝ)
    (omega : ℝ) (termVal : M → ℝ) :
    (FleetScenario.ofClockModel initState loads restInserted reward omega termVal).serviceStep =
      fun x l ↦ relocateState x l (restInserted l) := by
  rfl

@[simp]
theorem FleetScenario.ofClockModel_idleStep {M : Type*} {K N : ℕ}
    (initState : Fin K → ResourceState M) (loads : Fin N → LoadTender M)
    (restInserted : LoadTender M → ℝ) (reward : ResourceState M → LoadTender M → ℝ)
    (omega : ℝ) (termVal : M → ℝ) :
    (FleetScenario.ofClockModel initState loads restInserted reward omega termVal).idleStep =
      fun x _ ↦ x := by
  rfl

@[simp]
theorem FleetScenario.ofClockModel_reward {M : Type*} {K N : ℕ}
    (initState : Fin K → ResourceState M) (loads : Fin N → LoadTender M)
    (restInserted : LoadTender M → ℝ) (reward : ResourceState M → LoadTender M → ℝ)
    (omega : ℝ) (termVal : M → ℝ) :
    (FleetScenario.ofClockModel initState loads restInserted reward omega termVal).reward =
      reward := by
  rfl

@[simp]
theorem FleetScenario.ofClockModel_omega {M : Type*} {K N : ℕ}
    (initState : Fin K → ResourceState M) (loads : Fin N → LoadTender M)
    (restInserted : LoadTender M → ℝ) (reward : ResourceState M → LoadTender M → ℝ)
    (omega : ℝ) (termVal : M → ℝ) :
    (FleetScenario.ofClockModel initState loads restInserted reward omega termVal).omega =
      omega := by
  rfl

@[simp]
theorem FleetScenario.ofClockModel_termVal {M : Type*} {K N : ℕ}
    (initState : Fin K → ResourceState M) (loads : Fin N → LoadTender M)
    (restInserted : LoadTender M → ℝ) (reward : ResourceState M → LoadTender M → ℝ)
    (omega : ℝ) (termVal : M → ℝ) :
    (FleetScenario.ofClockModel initState loads restInserted reward omega termVal).termVal =
      termVal := by
  rfl

section TrajectoryAndDecomposition

variable {M : Type*} {K N : ℕ}

/-- Auxiliary recursion computing a single resource's state after the first `n ≤ N` arrivals. -/
private def resourceTrajectoryAux (sc : FleetScenario M K N) (k : Fin K) (a : Fin N → Bool) :
    (n : ℕ) → n ≤ N → ResourceState M
  | 0, _ => sc.initState k
  | n + 1, hn =>
      let t : Fin N := ⟨n, Nat.lt_of_succ_le hn⟩
      let prev := resourceTrajectoryAux sc k a n (Nat.le_of_succ_le hn)
      if a t then sc.serviceStep prev (sc.loads t) else sc.idleStep prev (sc.loads t)

/-- State trajectory `x_k(0), ..., x_k(N)` of resource `k` under single-resource acceptance plan
`a : Fin N → Bool`. -/
def resourceTrajectory (sc : FleetScenario M K N) (k : Fin K) (a : Fin N → Bool)
    (t : Fin (N + 1)) : ResourceState M :=
  resourceTrajectoryAux sc k a t.val (Nat.le_of_lt_succ t.isLt)

@[simp, grind =]
theorem resourceTrajectory_zero (sc : FleetScenario M K N) (k : Fin K) (a : Fin N → Bool) :
    resourceTrajectory sc k a 0 = sc.initState k := by
  rfl

@[simp, grind =]
theorem resourceTrajectory_succ (sc : FleetScenario M K N) (k : Fin K) (a : Fin N → Bool)
    (t : Fin N) :
    resourceTrajectory sc k a t.succ =
      if a t then
        sc.serviceStep (resourceTrajectory sc k a t.castSucc) (sc.loads t)
      else
        sc.idleStep (resourceTrajectory sc k a t.castSucc) (sc.loads t) := by
  rfl

/-- Prefix invariance of `resourceTrajectory`: the state at step `s` depends only on decisions
before step `s`. -/
theorem resourceTrajectory_congr_prefix (sc : FleetScenario M K N) (k : Fin K)
    {a b : Fin N → Bool} {s : Fin (N + 1)}
    (hab : ∀ t : Fin N, t.val < s.val → a t = b t) :
    resourceTrajectory sc k a s = resourceTrajectory sc k b s := by
  induction s using Fin.induction with
  | zero => rfl
  | succ t ih =>
      have hprev : resourceTrajectory sc k a t.castSucc = resourceTrajectory sc k b t.castSucc :=
        ih fun u hu ↦ hab u (Nat.lt_succ_of_lt hu)
      have hat : a t = b t := hab t (Nat.lt_succ_self t.val)
      rw [resourceTrajectory_succ, resourceTrajectory_succ, hprev, hat]

/-- Single-resource plan feasibility: resource `k` satisfies the state-dependent feasibility gate
`sc.feasible` at every arrival `t` where `a t = true`. -/
def IsFeasibleResourcePlan (sc : FleetScenario M K N) (k : Fin K) (a : Fin N → Bool) : Prop :=
  ∀ t : Fin N, a t = true → sc.feasible (resourceTrajectory sc k a t.castSucc) (sc.loads t)

theorem isFeasibleResourcePlan_def (sc : FleetScenario M K N) (k : Fin K) (a : Fin N → Bool) :
    IsFeasibleResourcePlan sc k a ↔
      ∀ t : Fin N, a t = true →
        sc.feasible (resourceTrajectory sc k a t.castSucc) (sc.loads t) := by
  rfl

@[simp, grind =]
theorem isFeasibleResourcePlan_iff (sc : FleetScenario M K N) (k : Fin K) (a : Fin N → Bool) :
    IsFeasibleResourcePlan sc k a ↔
      ∀ t : Fin N, a t = true →
        sc.feasible (resourceTrajectory sc k a t.castSucc) (sc.loads t) := by
  rfl

/-- The all-idle single-resource plan `fun _ ↦ false` is always feasible. -/
theorem isFeasibleResourcePlan_false (sc : FleetScenario M K N) (k : Fin K) :
    IsFeasibleResourcePlan sc k (fun _ ↦ false) := by
  intro t ht
  cases ht

/-- Finite set of feasible single-resource acceptance plans for resource `k`. -/
def feasibleResourcePlans (sc : FleetScenario M K N) (k : Fin K) : Finset (Fin N → Bool) := by
  classical
  exact Finset.univ.filter (IsFeasibleResourcePlan sc k)

@[simp, grind =]
theorem mem_feasibleResourcePlans_iff (sc : FleetScenario M K N) (k : Fin K) (a : Fin N → Bool) :
    a ∈ feasibleResourcePlans sc k ↔ IsFeasibleResourcePlan sc k a := by
  classical
  simp [feasibleResourcePlans]

/-- The set of feasible plans for resource `k` is nonempty (witnessed by the all-idle plan). -/
theorem feasibleResourcePlans_nonempty (sc : FleetScenario M K N) (k : Fin K) :
    (feasibleResourcePlans sc k).Nonempty :=
  ⟨fun _ ↦ false, (mem_feasibleResourcePlans_iff sc k _).2 (isFeasibleResourcePlan_false sc k)⟩

/-- Total primal reward earned by resource `k` under single-resource plan `a`, including terminal
market value `ω V(m_k(T))`. -/
def resourcePlanReward (sc : FleetScenario M K N) (k : Fin K) (a : Fin N → Bool) : ℝ :=
  (∑ t : Fin N,
      if a t then sc.reward (resourceTrajectory sc k a t.castSucc) (sc.loads t) else 0) +
    sc.omega * sc.termVal (resourceTrajectory sc k a (Fin.last N)).market

theorem resourcePlanReward_def (sc : FleetScenario M K N) (k : Fin K) (a : Fin N → Bool) :
    resourcePlanReward sc k a =
      (∑ t : Fin N,
          if a t then sc.reward (resourceTrajectory sc k a t.castSucc) (sc.loads t) else 0) +
        sc.omega * sc.termVal (resourceTrajectory sc k a (Fin.last N)).market := by
  rfl

/-- A joint control plan `a_t ∈ {0, 1, ..., K}` across `N` arrivals (`none` = reject arrival `t`,
`some k` = assign arrival `t` to resource `k`). -/
abbrev JointPlan (K N : ℕ) := Fin N → Option (Fin K)

/-- Per-resource assignment indicator `a_t^{(k)} = 1{a_t = k}`. -/
def jointAssignInd (π : JointPlan K N) (k : Fin K) (t : Fin N) : Bool :=
  decide (π t = some k)

theorem jointAssignInd_def (π : JointPlan K N) (k : Fin K) (t : Fin N) :
    jointAssignInd π k t = decide (π t = some k) := by
  rfl

@[simp, grind =]
theorem jointAssignInd_eq_true_iff (π : JointPlan K N) (k : Fin K) (t : Fin N) :
    jointAssignInd π k t = true ↔ π t = some k := by
  simp [jointAssignInd]

@[simp, grind =]
theorem jointAssignInd_eq_false_iff (π : JointPlan K N) (k : Fin K) (t : Fin N) :
    jointAssignInd π k t = false ↔ π t ≠ some k := by
  simp [jointAssignInd]

/-- When arrival `t` is rejected (`π t = none`), the sum of assignment indicators across all
resources is `0`. -/
theorem sum_jointAssignInd_eq_zero_of_none (π : JointPlan K N) (t : Fin N) (h : π t = none) :
    (∑ k : Fin K, if jointAssignInd π k t then (1 : ℝ) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  simp [jointAssignInd, h]

/-- When arrival `t` is assigned to resource `k₀` (`π t = some k₀`), the sum of assignment
indicators across all resources is `1`. -/
theorem sum_jointAssignInd_eq_one_of_some (π : JointPlan K N) (t : Fin N) (k₀ : Fin K)
    (h : π t = some k₀) :
    (∑ k : Fin K, if jointAssignInd π k t then (1 : ℝ) else 0) = 1 := by
  have hrew :
      (∑ k : Fin K, if jointAssignInd π k t then (1 : ℝ) else 0) =
        ∑ k : Fin K, if k = k₀ then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [jointAssignInd, h, eq_comm]
  rw [hrew]
  simp

/-- The sum of per-resource assignment indicators at arrival `t` is nonnegative. -/
theorem sum_jointAssignInd_nonneg (π : JointPlan K N) (t : Fin N) :
    0 ≤ ∑ k : Fin K, if jointAssignInd π k t then (1 : ℝ) else 0 := by
  apply Finset.sum_nonneg
  intro k _
  split_ifs <;> norm_num

/-- Joint linking constraint `∑_k a_t^{(k)} ≤ 1`: each arrival `t` is assigned to at most one
resource. -/
theorem sum_jointAssignInd_le_one (π : JointPlan K N) (t : Fin N) :
    (∑ k : Fin K, if jointAssignInd π k t then (1 : ℝ) else 0) ≤ 1 := by
  cases h : π t with
  | none =>
      rw [sum_jointAssignInd_eq_zero_of_none π t h]
      norm_num
  | some k₀ =>
      rw [sum_jointAssignInd_eq_one_of_some π t k₀ h]

/-- The always-reject joint plan `a_t = 0` for all `t`. -/
def rejectAllPlan : JointPlan K N :=
  fun _ ↦ none

@[simp, grind =]
theorem jointAssignInd_rejectAllPlan (k : Fin K) (t : Fin N) :
    jointAssignInd (rejectAllPlan (K := K) (N := N)) k t = false := by
  rfl

/-- Joint plan feasibility: a joint plan `π` is feasible if every resource `k`'s induced plan
`jointAssignInd π k` is state-feasible along its trajectory. -/
def IsFeasibleJointPlan (sc : FleetScenario M K N) (π : JointPlan K N) : Prop :=
  ∀ k : Fin K, IsFeasibleResourcePlan sc k (jointAssignInd π k)

theorem isFeasibleJointPlan_def (sc : FleetScenario M K N) (π : JointPlan K N) :
    IsFeasibleJointPlan sc π ↔
      ∀ k : Fin K, IsFeasibleResourcePlan sc k (jointAssignInd π k) := by
  rfl

@[simp, grind =]
theorem isFeasibleJointPlan_iff (sc : FleetScenario M K N) (π : JointPlan K N) :
    IsFeasibleJointPlan sc π ↔
      ∀ k : Fin K, IsFeasibleResourcePlan sc k (jointAssignInd π k) := by
  rfl

/-- The always-reject joint plan is always feasible. -/
theorem isFeasibleJointPlan_rejectAllPlan (sc : FleetScenario M K N) :
    IsFeasibleJointPlan sc rejectAllPlan := by
  intro k
  exact isFeasibleResourcePlan_false sc k

/-- Finite set of all feasible joint plans on scenario `sc`. -/
def feasibleJointPlans (sc : FleetScenario M K N) : Finset (JointPlan K N) := by
  classical
  exact Finset.univ.filter (IsFeasibleJointPlan sc)

@[simp, grind =]
theorem mem_feasibleJointPlans_iff (sc : FleetScenario M K N) (π : JointPlan K N) :
    π ∈ feasibleJointPlans sc ↔ IsFeasibleJointPlan sc π := by
  classical
  simp [feasibleJointPlans]

/-- The set of feasible joint plans is nonempty (witnessed by `rejectAllPlan`). -/
theorem feasibleJointPlans_nonempty (sc : FleetScenario M K N) :
    (feasibleJointPlans sc).Nonempty :=
  ⟨rejectAllPlan, (mem_feasibleJointPlans_iff sc _).2 (isFeasibleJointPlan_rejectAllPlan sc)⟩

/-- Realized fleet value `V^π(ξ)` of a joint control plan `π` on scenario `sc`, equal to the sum
of all resources' realized service rewards and terminal market values `Φ = ω ∑_k V(m_k(T))`. -/
def jointPlanValue (sc : FleetScenario M K N) (π : JointPlan K N) : ℝ :=
  ∑ k : Fin K, resourcePlanReward sc k (jointAssignInd π k)

theorem jointPlanValue_def (sc : FleetScenario M K N) (π : JointPlan K N) :
    jointPlanValue sc π = ∑ k : Fin K, resourcePlanReward sc k (jointAssignInd π k) := by
  rfl

/-- Optimal joint scenario value `V*(ξ) = max_{π feasible} V^π(ξ)`. -/
def optimalJointValue (sc : FleetScenario M K N) : ℝ :=
  (feasibleJointPlans sc).sup' (feasibleJointPlans_nonempty sc) (jointPlanValue sc)

theorem optimalJointValue_def (sc : FleetScenario M K N) :
    optimalJointValue sc =
      (feasibleJointPlans sc).sup' (feasibleJointPlans_nonempty sc) (jointPlanValue sc) := by
  rfl

/-- Dual-netted value of single-resource plan `a` for resource `k` under load dual prices
`lam : Fin N → ℝ`, where each accepted arrival `t` earns per-service reward
`r(x_k, ℓ_t) - λ_t`. -/
def dualResourcePlanValue (sc : FleetScenario M K N) (k : Fin K) (lam : Fin N → ℝ)
    (a : Fin N → Bool) : ℝ :=
  (∑ t : Fin N,
      if a t then
        sc.reward (resourceTrajectory sc k a t.castSucc) (sc.loads t) - lam t
      else 0) +
    sc.omega * sc.termVal (resourceTrajectory sc k a (Fin.last N)).market

theorem dualResourcePlanValue_def (sc : FleetScenario M K N) (k : Fin K) (lam : Fin N → ℝ)
    (a : Fin N → Bool) :
    dualResourcePlanValue sc k lam a =
      (∑ t : Fin N,
          if a t then
            sc.reward (resourceTrajectory sc k a t.castSucc) (sc.loads t) - lam t
          else 0) +
        sc.omega * sc.termVal (resourceTrajectory sc k a (Fin.last N)).market := by
  rfl

/-- The dual-netted per-resource plan value decomposes into the primal plan reward minus the sum
of dual prices on accepted loads. -/
theorem dualResourcePlanValue_eq_sub_sum (sc : FleetScenario M K N) (k : Fin K)
    (lam : Fin N → ℝ) (a : Fin N → Bool) :
    dualResourcePlanValue sc k lam a =
      resourcePlanReward sc k a - ∑ t : Fin N, if a t then lam t else 0 := by
  rw [dualResourcePlanValue_def, resourcePlanReward_def]
  have hsum :
      (∑ t : Fin N,
          if a t then
            sc.reward (resourceTrajectory sc k a t.castSucc) (sc.loads t) - lam t
          else 0) =
        (∑ t : Fin N,
            if a t then sc.reward (resourceTrajectory sc k a t.castSucc) (sc.loads t) else 0) -
          ∑ t : Fin N, if a t then lam t else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> ring
  linarith

/-- Resource `k`'s optimal value `V^k_λ(x_k(0); ξ)` in its own sub-MDP with dual-netted per-service
reward `r(x, ℓ_t) - λ_t`. -/
def subproblemOptimalValue (sc : FleetScenario M K N) (k : Fin K) (lam : Fin N → ℝ) : ℝ :=
  (feasibleResourcePlans sc k).sup' (feasibleResourcePlans_nonempty sc k)
    (dualResourcePlanValue sc k lam)

theorem subproblemOptimalValue_def (sc : FleetScenario M K N) (k : Fin K) (lam : Fin N → ℝ) :
    subproblemOptimalValue sc k lam =
      (feasibleResourcePlans sc k).sup' (feasibleResourcePlans_nonempty sc k)
        (dualResourcePlanValue sc k lam) := by
  rfl

/-- Any feasible single-resource plan `a` for resource `k` has dual-netted value at most
`subproblemOptimalValue sc k lam`. -/
theorem dualResourcePlanValue_le_subproblemOptimalValue {sc : FleetScenario M K N} {k : Fin K}
    {a : Fin N → Bool} (ha : IsFeasibleResourcePlan sc k a) (lam : Fin N → ℝ) :
    dualResourcePlanValue sc k lam a ≤ subproblemOptimalValue sc k lam := by
  exact Finset.le_sup' (dualResourcePlanValue sc k lam)
    ((mem_feasibleResourcePlans_iff sc k a).2 ha)

/-- Lagrangian per-resource upper bound `L(λ; ξ) = ∑_t λ_t + ∑_k V^k_λ(x_k(0); ξ)`. -/
def lagrangianBound (sc : FleetScenario M K N) (lam : Fin N → ℝ) : ℝ :=
  (∑ t : Fin N, lam t) + ∑ k : Fin K, subproblemOptimalValue sc k lam

theorem lagrangianBound_def (sc : FleetScenario M K N) (lam : Fin N → ℝ) :
    lagrangianBound sc lam =
      (∑ t : Fin N, lam t) + ∑ k : Fin K, subproblemOptimalValue sc k lam := by
  rfl

/-- Observable certified optimality gap `gap(ξ) := L(λ; ξ) - V^π(ξ)` of a joint policy `π`
with respect to dual prices `λ`. -/
def certifiedGap (sc : FleetScenario M K N) (lam : Fin N → ℝ) (π : JointPlan K N) : ℝ :=
  lagrangianBound sc lam - jointPlanValue sc π

theorem certifiedGap_def (sc : FleetScenario M K N) (lam : Fin N → ℝ) (π : JointPlan K N) :
    certifiedGap sc lam π = lagrangianBound sc lam - jointPlanValue sc π := by
  rfl

end TrajectoryAndDecomposition

/-! ### Section 3: The Dual-Price Policy and Online Execution -/

/-- A load on the discrete `(market, hour)` grid used in the backward value-to-go recursion,
carrying departure grid time `depTime`, origin `origin`, destination `dest`, travel steps
`travelSteps`, and dual-netted reward `netReward = r̄(ℓ) - λ_{t_ℓ}`. -/
@[ext]
structure GridLoad (M : Type*) where
  /-- Departure time step `t_ℓ` on the grid. -/
  depTime : ℕ
  /-- Origin market `o(ℓ)`. -/
  origin : M
  /-- Destination market `δ(ℓ)`. -/
  dest : M
  /-- Travel duration `tt(ℓ)` in grid steps. -/
  travelSteps : ℕ
  /-- Dual-netted base reward `r̄(ℓ) - λ_{t_ℓ}`. -/
  netReward : ℝ

section DualPricePolicy

variable {M : Type*}

/-- Aggregated value-to-go `Ŵ : M → ℕ → ℝ` computed by backward recursion on the `(market, hour)`
grid over a realized stream `loads` with terminal boundary `Ŵ(m, t) = ω V(m)` for `t ≥ T`. -/
def aggValueToGo [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) (m : M) (t : ℕ) : ℝ :=
  if T ≤ t then
    omega * termVal m
  else
    let waitVal := aggValueToGo T omega termVal loads m (t + 1)
    let matching :=
      loads.filter fun l ↦ decide (l.depTime = t ∧ l.origin = m ∧ 0 < l.travelSteps)
    let dispatchVals :=
      matching.map fun l ↦
        l.netReward +
          aggValueToGo T omega termVal loads l.dest (min T (t + max 1 l.travelSteps))
    max waitVal (List.foldr max waitVal dispatchVals)
termination_by T - t
decreasing_by
  all_goals omega

/-- At or beyond the horizon `T ≤ t`, the aggregated value-to-go equals the terminal market value
`ω V(m)`. -/
@[simp]
theorem aggValueToGo_of_ge [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) (m : M) {t : ℕ} (ht : T ≤ t) :
    aggValueToGo T omega termVal loads m t = omega * termVal m := by
  rw [aggValueToGo]
  simp [ht]

/-- Terminal boundary condition `Ŵ(m, T) = ω V(m)`. -/
theorem aggValueToGo_terminal [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) (m : M) :
    aggValueToGo T omega termVal loads m T = omega * termVal m :=
  aggValueToGo_of_ge T omega termVal loads m le_rfl

/-- One-step unfolding of the backward recursion `aggValueToGo` for `t < T`. -/
theorem aggValueToGo_of_lt [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) (m : M) {t : ℕ} (ht : t < T) :
    aggValueToGo T omega termVal loads m t =
      max (aggValueToGo T omega termVal loads m (t + 1))
        (List.foldr max (aggValueToGo T omega termVal loads m (t + 1))
          ((loads.filter fun l ↦
              decide (l.depTime = t ∧ l.origin = m ∧ 0 < l.travelSteps)).map fun l ↦
            l.netReward +
              aggValueToGo T omega termVal loads l.dest (min T (t + l.travelSteps)))) := by
  have hnot : ¬T ≤ t := Nat.not_le.mpr ht
  have hmap :
      List.map
          (fun l ↦
            l.netReward +
              aggValueToGo T omega termVal loads l.dest (min T (t + max 1 l.travelSteps)))
          (loads.filter fun l ↦ decide (l.depTime = t ∧ l.origin = m ∧ 0 < l.travelSteps)) =
        List.map
          (fun l ↦
            l.netReward +
              aggValueToGo T omega termVal loads l.dest (min T (t + l.travelSteps)))
          (loads.filter fun l ↦ decide (l.depTime = t ∧ l.origin = m ∧ 0 < l.travelSteps)) := by
    refine List.map_congr_left fun l hl ↦ ?_
    rw [List.mem_filter, decide_eq_true_eq] at hl
    have hmax : max 1 l.travelSteps = l.travelSteps := Nat.max_eq_right hl.2.2.2
    rw [hmax]
  conv_lhs => rw [aggValueToGo]
  simp only [hnot, ↓reduceIte, hmap]

/-- Wait-branch inequality of the backward recursion `Ŵ(m, t + 1) ≤ Ŵ(m, t)` for `t < T`. -/
theorem le_aggValueToGo_wait [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) (m : M) {t : ℕ} (ht : t < T) :
    aggValueToGo T omega termVal loads m (t + 1) ≤ aggValueToGo T omega termVal loads m t := by
  rw [aggValueToGo_of_lt T omega termVal loads m ht]
  exact le_max_left _ _

private lemma le_foldr_max_of_mem {b x : ℝ} {xs : List ℝ} (hx : x ∈ xs) :
    x ≤ List.foldr max b xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (ih hmem) (le_max_right _ _)

private lemma foldr_max_le_iff {b u : ℝ} {xs : List ℝ} (hb : b ≤ u) (hxs : ∀ x ∈ xs, x ≤ u) :
    List.foldr max b xs ≤ u := by
  induction xs with
  | nil => simpa using hb
  | cons y ys ih =>
      simp only [List.foldr_cons, max_le_iff]
      exact ⟨hxs y List.mem_cons_self, ih fun x hx ↦ hxs x (List.mem_cons_of_mem y hx)⟩

/-- Dispatch-branch inequality of the backward recursion: for any load `l ∈ loads` departing
`(m, t)` with `0 < l.travelSteps` and `t < T`,
`l.netReward + Ŵ(l.dest, min T (t + l.travelSteps)) ≤ Ŵ(m, t)`. -/
theorem le_aggValueToGo_dispatch [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) (m : M) {t : ℕ} {l : GridLoad M}
    (ht : t < T) (hl : l ∈ loads) (hdep : l.depTime = t) (horig : l.origin = m)
    (htt : 0 < l.travelSteps) :
    l.netReward + aggValueToGo T omega termVal loads l.dest (min T (t + l.travelSteps)) ≤
      aggValueToGo T omega termVal loads m t := by
  rw [aggValueToGo_of_lt T omega termVal loads m ht]
  refine le_trans ?_ (le_max_right _ _)
  apply le_foldr_max_of_mem
  rw [List.mem_map]
  refine ⟨l, ?_, rfl⟩
  rw [List.mem_filter]
  refine ⟨hl, ?_⟩
  simp [hdep, horig, htt]

/-- Least-upper-bound property of `aggValueToGo` at `t < T`: `Ŵ(m, t) ≤ u` whenever the wait branch
and every matching dispatch branch are bounded by `u`. -/
theorem aggValueToGo_le_of_wait_and_dispatch [DecidableEq M] (T : ℕ) (omega : ℝ)
    (termVal : M → ℝ) (loads : List (GridLoad M)) (m : M) {t : ℕ} {u : ℝ} (ht : t < T)
    (hwait : aggValueToGo T omega termVal loads m (t + 1) ≤ u)
    (hdisp : ∀ l ∈ loads, l.depTime = t → l.origin = m → 0 < l.travelSteps →
      l.netReward + aggValueToGo T omega termVal loads l.dest (min T (t + l.travelSteps)) ≤ u) :
    aggValueToGo T omega termVal loads m t ≤ u := by
  rw [aggValueToGo_of_lt T omega termVal loads m ht, max_le_iff]
  refine ⟨hwait, foldr_max_le_iff hwait ?_⟩
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨l, hl, rfl⟩
  rw [List.mem_filter, decide_eq_true_eq] at hl
  exact hdisp l hl.1 hl.2.1 hl.2.2.1 hl.2.2.2

/-- Same-time spatial gradient `g(ℓ, t) = Ŵ(δ(ℓ), t + tt(ℓ)) - Ŵ(o(ℓ), t + tt(ℓ))` comparing the
value of standing at the destination versus the origin at the same completion time `t + tt(ℓ)`. -/
def spatialGradient (What : M → ℕ → ℝ) (o d : M) (t tt : ℕ) : ℝ :=
  What d (t + tt) - What o (t + tt)

theorem spatialGradient_def (What : M → ℕ → ℝ) (o d : M) (t tt : ℕ) :
    spatialGradient What o d t tt = What d (t + tt) - What o (t + tt) := by
  rfl

@[simp, grind =]
theorem spatialGradient_self (What : M → ℕ → ℝ) (m : M) (t tt : ℕ) :
    spatialGradient What m m t tt = 0 := by
  exact sub_self _

/-- Dual-price policy score `score = r(x_{k*}, ℓ) - λ̂(o(ℓ), t) + g(ℓ, t)`. -/
def dualPriceScore (r lamHat : ℝ) (What : M → ℕ → ℝ) (o d : M) (t tt : ℕ) : ℝ :=
  r - lamHat + spatialGradient What o d t tt

theorem dualPriceScore_def (r lamHat : ℝ) (What : M → ℕ → ℝ) (o d : M) (t tt : ℕ) :
    dualPriceScore r lamHat What o d t tt = r - lamHat + spatialGradient What o d t tt := by
  rfl

/-- Zero-margin acceptance rule (`score ≥ 0`). -/
def acceptZeroMargin (score : ℝ) : Prop :=
  0 ≤ score

theorem acceptZeroMargin_def (score : ℝ) :
    acceptZeroMargin score ↔ 0 ≤ score := by
  rfl

@[simp, grind =]
theorem acceptZeroMargin_iff (score : ℝ) :
    acceptZeroMargin score ↔ 0 ≤ score := by
  rfl

/-- Soft-margin acceptance rule (`score ≥ -ε`). -/
def acceptWithMargin (score eps : ℝ) : Prop :=
  -eps ≤ score

theorem acceptWithMargin_def (score eps : ℝ) :
    acceptWithMargin score eps ↔ -eps ≤ score := by
  rfl

@[simp, grind =]
theorem acceptWithMargin_iff (score eps : ℝ) :
    acceptWithMargin score eps ↔ -eps ≤ score := by
  rfl

/-- Soft-margin acceptance at margin zero coincides with zero-margin acceptance. -/
theorem acceptWithMargin_zero_iff (score : ℝ) :
    acceptWithMargin score 0 ↔ acceptZeroMargin score := by
  simp [acceptWithMargin, acceptZeroMargin]

/-- Best-profit feasible truck selection `k* ∈ argmax_{k : f(x_k, ℓ) = 1} r(x_k, ℓ)` among the
fleet states `x : Fin K → ResourceState M` at arrival `l`. -/
def IsBestFeasibleTruck {K : ℕ} (feasible : ResourceState M → LoadTender M → Prop)
    (reward : ResourceState M → LoadTender M → ℝ) (x : Fin K → ResourceState M)
    (l : LoadTender M) (kStar : Fin K) : Prop :=
  feasible (x kStar) l ∧
    ∀ k : Fin K, feasible (x k) l → reward (x k) l ≤ reward (x kStar) l

theorem isBestFeasibleTruck_def {K : ℕ} (feasible : ResourceState M → LoadTender M → Prop)
    (reward : ResourceState M → LoadTender M → ℝ) (x : Fin K → ResourceState M)
    (l : LoadTender M) (kStar : Fin K) :
    IsBestFeasibleTruck feasible reward x l kStar ↔
      feasible (x kStar) l ∧
        ∀ k : Fin K, feasible (x k) l → reward (x k) l ≤ reward (x kStar) l := by
  rfl

@[simp, grind =]
theorem isBestFeasibleTruck_iff {K : ℕ} (feasible : ResourceState M → LoadTender M → Prop)
    (reward : ResourceState M → LoadTender M → ℝ) (x : Fin K → ResourceState M)
    (l : LoadTender M) (kStar : Fin K) :
    IsBestFeasibleTruck feasible reward x l kStar ↔
      feasible (x kStar) l ∧
        ∀ k : Fin K, feasible (x k) l → reward (x k) l ≤ reward (x kStar) l := by
  rfl

/-- Three-step dual-price dispatch decision for candidate truck `kStar`: assign arrival `l` to
`some kStar` if `score ≥ -eps`, and reject (`none`) otherwise. -/
def dualPriceDecision {K : ℕ} (kStar : Fin K) (score eps : ℝ) : Option (Fin K) :=
  if -eps ≤ score then some kStar else none

theorem dualPriceDecision_def {K : ℕ} (kStar : Fin K) (score eps : ℝ) :
    dualPriceDecision kStar score eps = if -eps ≤ score then some kStar else none := by
  rfl

@[simp]
theorem dualPriceDecision_eq_some_iff {K : ℕ} (kStar : Fin K) (score eps : ℝ) :
    dualPriceDecision kStar score eps = some kStar ↔ acceptWithMargin score eps := by
  simp [dualPriceDecision, acceptWithMargin]

@[simp]
theorem dualPriceDecision_eq_none_iff {K : ℕ} (kStar : Fin K) (score eps : ℝ) :
    dualPriceDecision kStar score eps = none ↔ ¬acceptWithMargin score eps := by
  simp [dualPriceDecision, acceptWithMargin]

/-! ### Executable online dual-price policy -/

/-- Select the highest-profit feasible truck `k* ∈ argmax_{k : f(x_k, ℓ)} r(x_k, ℓ)` (breaking
ties deterministically by smallest index `Fin K`), returning `none` if no resource is feasible. -/
def selectBestFeasibleTruck {K : ℕ} (feasible : ResourceState M → LoadTender M → Prop)
    (reward : ResourceState M → LoadTender M → ℝ) (x : Fin K → ResourceState M)
    (l : LoadTender M) : Option (Fin K) := by
  classical
  let s : Finset (Fin K) := Finset.univ.filter fun k ↦ feasible (x k) l
  exact if h : s.Nonempty then
    let rmax := s.sup' h fun k ↦ reward (x k) l
    let best := s.filter fun k ↦ reward (x k) l = rmax
    have hb : best.Nonempty := by
      obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' h fun k ↦ reward (x k) l
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkeq.symm⟩⟩
    some (best.min' hb)
  else none

/-- Specification of `selectBestFeasibleTruck`: whenever it returns `some kStar`, `kStar` is a
best-profit feasible truck; it returns `none` if and only if no truck is feasible. -/
theorem selectBestFeasibleTruck_spec {K : ℕ}
    (feasible : ResourceState M → LoadTender M → Prop)
    (reward : ResourceState M → LoadTender M → ℝ) (x : Fin K → ResourceState M)
    (l : LoadTender M) :
    (∀ kStar, selectBestFeasibleTruck feasible reward x l = some kStar →
      IsBestFeasibleTruck feasible reward x l kStar) ∧
    (selectBestFeasibleTruck feasible reward x l = none ↔ ∀ k : Fin K, ¬feasible (x k) l) := by
  classical
  set s : Finset (Fin K) := Finset.univ.filter fun k ↦ feasible (x k) l
  by_cases hs : s.Nonempty
  · have hsel : ∃ kStar ∈ s,
        reward (x kStar) l = s.sup' hs (fun k ↦ reward (x k) l) ∧
        selectBestFeasibleTruck feasible reward x l = some kStar := by
      let rmax := s.sup' hs fun k ↦ reward (x k) l
      let best := s.filter fun k ↦ reward (x k) l = rmax
      have hb : best.Nonempty := by
        obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' hs fun k ↦ reward (x k) l
        exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkeq.symm⟩⟩
      have hmem : best.min' hb ∈ best := Finset.min'_mem best hb
      rcases Finset.mem_filter.mp hmem with ⟨hmem_s, hrew⟩
      refine ⟨best.min' hb, hmem_s, hrew, ?_⟩
      simp only [selectBestFeasibleTruck, s, hs, dite_true, rmax, best]
    rcases hsel with ⟨k0, hk0_s, hk0_rew, hk0_eq⟩
    refine ⟨fun kStar hkStar ↦ ?_, ⟨fun hnone ↦ ?_, fun hno ↦ ?_⟩⟩
    · rw [hk0_eq] at hkStar
      cases hkStar
      refine ⟨(Finset.mem_filter.mp hk0_s).2, fun k hfk ↦ ?_⟩
      rw [hk0_rew]
      exact Finset.le_sup' (fun j ↦ reward (x j) l) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hfk⟩)
    · rw [hk0_eq] at hnone
      cases hnone
    · exfalso
      exact hno k0 (Finset.mem_filter.mp hk0_s).2
  · have hnone : selectBestFeasibleTruck feasible reward x l = none := by
      simp only [selectBestFeasibleTruck, s, hs, dite_false]
    refine ⟨fun kStar hkStar ↦ ?_,
      ⟨fun _ k hfk ↦ hs ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hfk⟩⟩, fun _ ↦ hnone⟩⟩
    rw [hnone] at hkStar
    cases hkStar

/-- Online step function updating fleet states after processing arrival `t` with acceptance
predicate `scoreAccept : Fin N → ResourceState M → Prop` (returning `some kStar` when `kStar` is
the best feasible truck and `scoreAccept t (x kStar)` holds, else `none`). -/
private def runOnlineStateAux {K N : ℕ} (sc : FleetScenario M K N)
    (scoreAccept : Fin N → ResourceState M → Prop) :
    (n : ℕ) → n ≤ N → (Fin K → ResourceState M)
  | 0, _ => sc.initState
  | n + 1, hn => by
      classical
      let t : Fin N := ⟨n, Nat.lt_of_succ_le hn⟩
      let x := runOnlineStateAux sc scoreAccept n (Nat.le_of_succ_le hn)
      let dec : Option (Fin K) :=
        match selectBestFeasibleTruck sc.feasible sc.reward x (sc.loads t) with
        | none => none
        | some kStar => if scoreAccept t (x kStar) then some kStar else none
      exact fun k ↦
        if dec = some k then sc.serviceStep (x k) (sc.loads t)
        else sc.idleStep (x k) (sc.loads t)

/-- Fleet state vector `(x_1(s), ..., x_K(s))` after processing the first `s` arrivals under an
online acceptance rule `scoreAccept`. -/
def onlineFleetState {K N : ℕ} (sc : FleetScenario M K N)
    (scoreAccept : Fin N → ResourceState M → Prop) (s : Fin (N + 1)) :
    Fin K → ResourceState M :=
  runOnlineStateAux sc scoreAccept s.val (Nat.le_of_lt_succ s.isLt)

/-- Joint plan produced by running an online acceptance rule `scoreAccept` sequentially across all
`N` arrivals of `sc`: at arrival `t`, pick the best feasible truck `k*` and assign `some k*` iff
`scoreAccept t (x_{k*}(t))` holds. -/
def runOnlinePolicy {K N : ℕ} (sc : FleetScenario M K N)
    (scoreAccept : Fin N → ResourceState M → Prop) : JointPlan K N := by
  classical
  exact fun t ↦
    let x := onlineFleetState sc scoreAccept t.castSucc
    match selectBestFeasibleTruck sc.feasible sc.reward x (sc.loads t) with
    | none => none
    | some kStar => if scoreAccept t (x kStar) then some kStar else none

theorem runOnlinePolicy_apply {K N : ℕ} (sc : FleetScenario M K N)
    (scoreAccept : Fin N → ResourceState M → Prop) (t : Fin N) :
    runOnlinePolicy sc scoreAccept t =
      let x := onlineFleetState sc scoreAccept t.castSucc
      match selectBestFeasibleTruck sc.feasible sc.reward x (sc.loads t) with
      | none => none
      | some kStar =>
          @ite _ (scoreAccept t (x kStar)) (Classical.propDecidable _) (some kStar) none := by
  rfl

/-- At every step `s`, each truck's state in `onlineFleetState` coincides with its
`resourceTrajectory` under the resulting joint plan `runOnlinePolicy`. -/
theorem onlineFleetState_eq_resourceTrajectory {K N : ℕ} (sc : FleetScenario M K N)
    (scoreAccept : Fin N → ResourceState M → Prop) (s : Fin (N + 1)) (k : Fin K) :
    onlineFleetState sc scoreAccept s k =
      resourceTrajectory sc k (jointAssignInd (runOnlinePolicy sc scoreAccept) k) s := by
  induction s using Fin.induction with
  | zero => rfl
  | succ t ih =>
      rw [resourceTrajectory_succ]
      change (if runOnlinePolicy sc scoreAccept t = some k then
          sc.serviceStep (onlineFleetState sc scoreAccept t.castSucc k) (sc.loads t)
        else
          sc.idleStep (onlineFleetState sc scoreAccept t.castSucc k) (sc.loads t)) = _
      rw [ih]
      by_cases h : runOnlinePolicy sc scoreAccept t = some k
      · simp [h]
      · simp [h]

/-- Every online policy `runOnlinePolicy` produces a provably feasible `JointPlan`. -/
theorem isFeasibleJointPlan_runOnlinePolicy {K N : ℕ} (sc : FleetScenario M K N)
    (scoreAccept : Fin N → ResourceState M → Prop) :
    IsFeasibleJointPlan sc (runOnlinePolicy sc scoreAccept) := by
  intro k t ht
  rw [jointAssignInd_eq_true_iff] at ht
  rw [← onlineFleetState_eq_resourceTrajectory sc scoreAccept t.castSucc k]
  rw [runOnlinePolicy_apply] at ht
  dsimp only at ht
  cases hsel : selectBestFeasibleTruck sc.feasible sc.reward
      (onlineFleetState sc scoreAccept t.castSucc) (sc.loads t) with
  | none => rw [hsel] at ht; cases ht
  | some kStar =>
      rw [hsel] at ht
      dsimp only at ht
      split_ifs at ht with hacc
      cases ht
      exact ((selectBestFeasibleTruck_spec sc.feasible sc.reward
        (onlineFleetState sc scoreAccept t.castSucc) (sc.loads t)).1 k hsel).1

/-- Executable dual-price policy `π_λ^ε` on a realized `FleetScenario` with arrival-indexed
price table `lamHat : Fin N → ℝ`, aggregated value-to-go `What : M → ℕ → ℝ`, arrival hour grid
index `hourOf : Fin N → ℕ`, travel-step duration `ttOf : Fin N → ℕ`, and soft margin `eps : ℝ`. -/
def runDualPricePolicy {K N : ℕ} (sc : FleetScenario M K N)
    (lamHat : Fin N → ℝ) (What : M → ℕ → ℝ) (hourOf ttOf : Fin N → ℕ) (eps : ℝ) :
    JointPlan K N :=
  runOnlinePolicy sc fun t x ↦
    acceptWithMargin
      (dualPriceScore (sc.reward x (sc.loads t)) (lamHat t) What
        (sc.loads t).origin (sc.loads t).dest (hourOf t) (ttOf t))
      eps

theorem runDualPricePolicy_def {K N : ℕ} (sc : FleetScenario M K N)
    (lamHat : Fin N → ℝ) (What : M → ℕ → ℝ) (hourOf ttOf : Fin N → ℕ) (eps : ℝ) :
    runDualPricePolicy sc lamHat What hourOf ttOf eps =
      runOnlinePolicy sc fun t x ↦
        acceptWithMargin
          (dualPriceScore (sc.reward x (sc.loads t)) (lamHat t) What
            (sc.loads t).origin (sc.loads t).dest (hourOf t) (ttOf t))
          eps := by
  rfl

/-- The executable dual-price policy `runDualPricePolicy` always produces a feasible `JointPlan`. -/
theorem isFeasibleJointPlan_runDualPricePolicy {K N : ℕ} (sc : FleetScenario M K N)
    (lamHat : Fin N → ℝ) (What : M → ℕ → ℝ) (hourOf ttOf : Fin N → ℕ) (eps : ℝ) :
    IsFeasibleJointPlan sc (runDualPricePolicy sc lamHat What hourOf ttOf eps) :=
  isFeasibleJointPlan_runOnlinePolicy sc _

end DualPricePolicy

end Papers.arxiv_2607_16891

end
