module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziheng Zhang, Dhivya Dharshini Kannan, Wei
   Zhang, "SLAB: Time-Lag-Aware Deep Reinforcement Learning for Flexible Job-Shop Scheduling in
   PPVC Module Factories", arXiv:2607.11725 (v2), https://arxiv.org/abs/2607.11725. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Flexible Job-Shop Scheduling With Post-Operation Time-Lags (FJSP-TL)

This module formalizes the mathematical problem formulation, constructive rollout dynamics,
right-shift schedule repair, and Gantt separation example from `arXiv:2607.11725v2` under
standard Lean axioms:

1. **FJSP-TL instances and schedules (`FJSPInstance`, `Operation`, `Schedule`)**:
   modules `i : Fin n` with ordered routes of length `opCount i`, stations `k : Fin m`,
   nonempty compatible station sets `eligible i j`, nonnegative processing durations `procTime`,
   nonnegative post-operation time-lags `lag`, categorical operation and station type indices,
   completion times `c_{i,j} = s_{i,j} + p_{i,j,k_{i,j}}`, and factory makespan `C_{\max}`.
2. **Feasibility and inflated-duration comparison (`IsFeasible`, `IsInflatedFeasible`)**:
   finish-start minimal time-lag precedence `s_{i,j+1} ≥ c_{i,j} + ℓ_{i,j}` and job-blocking,
   machine-free station capacity `[s_{i,j}, c_{i,j}) ∩ [s_{i',j'}, c_{i',j'}) = ∅`, reduction to
   classical FJSP when `lag = 0`, inclusion `IsInflatedFeasible.isFeasible`, and the two-module,
   two-station Gantt separation witness (`ganttInstance`) demonstrating strict station-side
   (`6 < 9`) and overall (`8 < 9`) makespan savings over inflated processing durations `p + ℓ`.
3. **Lag-aware constructive rollout and right-shift repair (`RolloutState`, `rightShiftRepair`)**:
   the constructive transition `s = max(ρ_i, free_k)`, `free'_k = c`, `ρ'_i = c + ℓ` preserving
   in-progress feasibility invariants across arbitrary valid action traces, and frozen-assignment
   right-shift schedule repair.

## Main declarations

- `Papers.arxiv_2607_11725.FJSPInstance`: flexible job-shop instance with post-operation lags and
  categorical operation/station type indices.
- `Papers.arxiv_2607_11725.Operation`: sigma type `(i : Fin n) × Fin (inst.opCount i)` of all
  operations across modules.
- `Papers.arxiv_2607_11725.Schedule`: station and start-time assignment for an `FJSPInstance`.
- `Papers.arxiv_2607_11725.Schedule.completionTime`,
  `Papers.arxiv_2607_11725.Schedule.jobCompletion`,
  `Papers.arxiv_2607_11725.Schedule.makespan`,
  `Papers.arxiv_2607_11725.Schedule.stationMakespan`: operation, module, factory, and per-station
  completion metrics.
- `Papers.arxiv_2607_11725.Schedule.SatisfiesLagPrecedence`,
  `Papers.arxiv_2607_11725.Schedule.SatisfiesMachineCapacity`,
  `Papers.arxiv_2607_11725.Schedule.IsFeasible`: FJSP-TL feasibility predicates.
- `Papers.arxiv_2607_11725.Schedule.IsInflatedFeasible`,
  `Papers.arxiv_2607_11725.Schedule.IsInflatedFeasible.isFeasible`: processing-time inflation
  model `p + ℓ` and its implication of FJSP-TL feasibility.
- `Papers.arxiv_2607_11725.ganttInstance`,
  `Papers.arxiv_2607_11725.ganttJobBlockingSchedule_strict_saving`: concrete two-module,
  two-station Gantt chart separation witness.
- `Papers.arxiv_2607_11725.RolloutState`,
  `Papers.arxiv_2607_11725.RolloutState.step`,
  `Papers.arxiv_2607_11725.RolloutState.isFeasible_of_complete`: constructive episode state and
  feasibility soundness of lag-aware rollouts.
- `Papers.arxiv_2607_11725.rightShiftRepair`,
  `Papers.arxiv_2607_11725.isFeasible_rightShiftRepair`: frozen-assignment right-shift repair
  along a topological machine-order trace.

## Source correspondence

- `main.tex` (`arXiv:2607.11725v2`), Section III-A:
  Equation (1) (`Schedule.SatisfiesLagPrecedence`), Equation (2)
  (`Schedule.SatisfiesMachineCapacity`, `Schedule.IsFeasible`), and factory makespan `C_{\max}`
  (`Schedule.makespan`).
- `fig_gantt_semantics.tex` (`Figure 2`, `main.tex:385–395`):
  `ganttInstance`, `ganttInflatedSchedule`, `ganttJobBlockingSchedule`, and
  `ganttJobBlockingSchedule_strict_saving`.
- `alg_rollout.tex` (`Algorithm 1`) and `main.tex`, Section IV-A (`Equation (3)`): `RolloutState`,
  `RolloutState.step`, and `RolloutState.isFeasible_of_complete`.
- `main.tex`, Sections III-B, V-D, and VI-D: `rightShiftRepair` and
  `isFeasible_rightShiftRepair`.
-/

public section

namespace Papers.arxiv_2607_11725

/-! ### FJSP-TL Instances, Operations, and Schedules -/

/-- An instance of the flexible job-shop scheduling problem with finish-start post-operation
time-lags (FJSP-TL), comprising `n` modules (jobs), `m` stations (machines), `nOpTypes` categorical
operation types, and `nStationTypes` categorical station types. -/
@[ext]
structure FJSPInstance (n m nOpTypes nStationTypes : ℕ) where
  /-- Number of ordered operations `n_i` on module `i`. -/
  opCount : Fin n → ℕ
  /-- Compatible station set `\mathcal{M}_{i,j}` for operation `O_{i,j}`. -/
  eligible : ∀ (i : Fin n), Fin (opCount i) → Finset (Fin m)
  /-- Every operation has at least one compatible station. -/
  eligible_nonempty : ∀ (i : Fin n) (j : Fin (opCount i)), (eligible i j).Nonempty
  /-- Processing time `p_{i,j,k}` of operation `O_{i,j}` on station `M_k`. -/
  procTime : ∀ (i : Fin n), Fin (opCount i) → Fin m → ℝ
  /-- Processing times are nonnegative. -/
  procTime_nonneg : ∀ (i : Fin n) (j : Fin (opCount i)) (k : Fin m), 0 ≤ procTime i j k
  /-- Post-operation finish-start time-lag `\ell_{i,j} ≥ 0` of operation `O_{i,j}`. -/
  lag : ∀ (i : Fin n), Fin (opCount i) → ℝ
  /-- Post-operation time-lags are nonnegative. -/
  lag_nonneg : ∀ (i : Fin n) (j : Fin (opCount i)), 0 ≤ lag i j
  /-- Categorical operation type index `\tau_{i,j}`. -/
  opType : ∀ (i : Fin n), Fin (opCount i) → Fin nOpTypes
  /-- Categorical station type index `\tau_k`. -/
  stationType : Fin m → Fin nStationTypes

/-- An operation `O_{i,j}` of an `FJSPInstance`, represented by its module index `i : Fin n` and
route position `j : Fin (inst.opCount i)`. -/
abbrev Operation {n m nOpTypes nStationTypes : ℕ}
    (inst : FJSPInstance n m nOpTypes nStationTypes) : Type :=
  Sigma fun i : Fin n ↦ Fin (inst.opCount i)

namespace FJSPInstance

variable {n m nOpTypes nStationTypes : ℕ}
  (inst : FJSPInstance n m nOpTypes nStationTypes)

/-- Minimum compatible processing duration `\min_{k ∈ \mathcal{M}_{i,j}} p_{i,j,k}` of operation
`O_{i,j}`. -/
@[expose]
noncomputable def minProcTime (i : Fin n) (j : Fin (inst.opCount i)) : ℝ :=
  (inst.eligible i j).inf' (inst.eligible_nonempty i j) (inst.procTime i j)

lemma minProcTime_def (i : Fin n) (j : Fin (inst.opCount i)) :
    inst.minProcTime i j =
      (inst.eligible i j).inf' (inst.eligible_nonempty i j) (inst.procTime i j) := rfl

/-- The minimum compatible processing duration is at most the processing duration on any eligible
station `k ∈ inst.eligible i j`. -/
theorem minProcTime_le {i : Fin n} {j : Fin (inst.opCount i)} {k : Fin m}
    (hk : k ∈ inst.eligible i j) :
    inst.minProcTime i j ≤ inst.procTime i j k :=
  Finset.inf'_le (inst.procTime i j) hk

/-- The minimum compatible processing duration of every operation is nonnegative. -/
theorem minProcTime_nonneg (i : Fin n) (j : Fin (inst.opCount i)) :
    0 ≤ inst.minProcTime i j := by
  rw [minProcTime_def, Finset.le_inf'_iff]
  intro k _
  exact inst.procTime_nonneg i j k

/-- Total number of operations `\sum_i n_i` across all modules in the instance. -/
@[expose]
def totalOps : ℕ :=
  ∑ i : Fin n, inst.opCount i

lemma totalOps_def : inst.totalOps = ∑ i : Fin n, inst.opCount i := rfl

theorem card_operation : Fintype.card (Operation inst) = inst.totalOps := by
  simp [totalOps_def]

/-- Positive time-scale transformation multiplying all processing durations and post-operation
lags by a common scalar `α ≥ 0` (zero-preserving, with no additive shift). -/
@[expose]
def scale (α : ℝ) (hα : 0 ≤ α) : FJSPInstance n m nOpTypes nStationTypes where
  opCount := inst.opCount
  eligible := inst.eligible
  eligible_nonempty := inst.eligible_nonempty
  procTime i j k := α * inst.procTime i j k
  procTime_nonneg i j k := mul_nonneg hα (inst.procTime_nonneg i j k)
  lag i j := α * inst.lag i j
  lag_nonneg i j := mul_nonneg hα (inst.lag_nonneg i j)
  opType := inst.opType
  stationType := inst.stationType

@[simp, grind =]
lemma scale_procTime (α : ℝ) (hα : 0 ≤ α) (i : Fin n) (j : Fin (inst.opCount i)) (k : Fin m) :
    (inst.scale α hα).procTime i j k = α * inst.procTime i j k := rfl

@[simp, grind =]
lemma scale_lag (α : ℝ) (hα : 0 ≤ α) (i : Fin n) (j : Fin (inst.opCount i)) :
    (inst.scale α hα).lag i j = α * inst.lag i j := rfl

/-- Zero-preserving scale equivariance of `minProcTime` for `α ≥ 0`. -/
theorem minProcTime_scale (α : ℝ) (hα : 0 ≤ α) (i : Fin n) (j : Fin (inst.opCount i)) :
    (inst.scale α hα).minProcTime i j = α * inst.minProcTime i j := by
  obtain ⟨k₀, hk₀, hmin⟩ :=
    Finset.exists_mem_eq_inf' (inst.eligible_nonempty i j) (inst.procTime i j)
  apply le_antisymm
  · calc
      (inst.scale α hα).minProcTime i j ≤ (inst.scale α hα).procTime i j k₀ :=
        (inst.scale α hα).minProcTime_le hk₀
      _ = α * inst.procTime i j k₀ := rfl
      _ = α * inst.minProcTime i j := by rw [← hmin, minProcTime_def]
  · change α * inst.minProcTime i j ≤
      ((inst.scale α hα).eligible i j).inf' ((inst.scale α hα).eligible_nonempty i j)
        ((inst.scale α hα).procTime i j)
    rw [Finset.le_inf'_iff]
    intro k hk
    exact mul_le_mul_of_nonneg_left (inst.minProcTime_le hk) hα

/-- Associated lag-free classical FJSP instance obtained by setting all post-operation lags to
zero while keeping routes, eligible stations, processing times, and types unchanged. -/
@[expose]
def withoutLags : FJSPInstance n m nOpTypes nStationTypes where
  opCount := inst.opCount
  eligible := inst.eligible
  eligible_nonempty := inst.eligible_nonempty
  procTime := inst.procTime
  procTime_nonneg := inst.procTime_nonneg
  lag _ _ := 0
  lag_nonneg _ _ := le_rfl
  opType := inst.opType
  stationType := inst.stationType

@[simp, grind =]
lemma withoutLags_lag (i : Fin n) (j : Fin (inst.opCount i)) :
    inst.withoutLags.lag i j = 0 := rfl

end FJSPInstance

/-- A schedule for an `FJSPInstance` assigns to every operation `O_{i,j}` a station
`station i j : Fin m` and a start time `startTime i j : ℝ`. -/
@[ext]
structure Schedule {n m nOpTypes nStationTypes : ℕ}
    (inst : FJSPInstance n m nOpTypes nStationTypes) where
  /-- Assigned station `k_{i,j}` for operation `O_{i,j}`. -/
  station : ∀ (i : Fin n), Fin (inst.opCount i) → Fin m
  /-- Start time `s_{i,j}` for operation `O_{i,j}`. -/
  startTime : ∀ (i : Fin n), Fin (inst.opCount i) → ℝ

namespace Schedule

variable {n m nOpTypes nStationTypes : ℕ}
  {inst : FJSPInstance n m nOpTypes nStationTypes}

/-- Physical station completion time `c_{i,j} = s_{i,j} + p_{i,j,k_{i,j}}` of operation `O_{i,j}`
under schedule `sched`. -/
@[expose]
def completionTime (sched : Schedule inst) (i : Fin n) (j : Fin (inst.opCount i)) : ℝ :=
  sched.startTime i j + inst.procTime i j (sched.station i j)

lemma completionTime_def (sched : Schedule inst) (i : Fin n) (j : Fin (inst.opCount i)) :
    sched.completionTime i j =
      sched.startTime i j + inst.procTime i j (sched.station i j) := rfl

theorem startTime_le_completionTime (sched : Schedule inst) (i : Fin n)
    (j : Fin (inst.opCount i)) :
    sched.startTime i j ≤ sched.completionTime i j :=
  le_add_of_nonneg_right (inst.procTime_nonneg i j (sched.station i j))

/-- Active station-occupation interval `[s_{i,j}, c_{i,j})` of operation `O_{i,j}`. -/
@[expose]
def execInterval (sched : Schedule inst) (i : Fin n) (j : Fin (inst.opCount i)) : Set ℝ :=
  Set.Ico (sched.startTime i j) (sched.completionTime i j)

lemma execInterval_def (sched : Schedule inst) (i : Fin n) (j : Fin (inst.opCount i)) :
    sched.execInterval i j = Set.Ico (sched.startTime i j) (sched.completionTime i j) := rfl

/-- Inflated occupation interval `[s_{i,j}, c_{i,j} + ℓ_{i,j})` that would result if the
post-operation time-lag blocked the station in addition to the module. -/
@[expose]
def inflatedInterval (sched : Schedule inst) (i : Fin n) (j : Fin (inst.opCount i)) : Set ℝ :=
  Set.Ico (sched.startTime i j) (sched.completionTime i j + inst.lag i j)

lemma inflatedInterval_def (sched : Schedule inst) (i : Fin n) (j : Fin (inst.opCount i)) :
    sched.inflatedInterval i j =
      Set.Ico (sched.startTime i j) (sched.completionTime i j + inst.lag i j) := rfl

/-- Physical station occupation is a subset of inflated occupation since `ℓ_{i,j} ≥ 0`. -/
theorem execInterval_subset_inflatedInterval (sched : Schedule inst) (i : Fin n)
    (j : Fin (inst.opCount i)) :
    sched.execInterval i j ⊆ sched.inflatedInterval i j := by
  rw [sched.execInterval_def, sched.inflatedInterval_def]
  exact Set.Ico_subset_Ico_right (le_add_of_nonneg_right (inst.lag_nonneg i j))

/-- Terminal station-side completion time of module `i` (`c_{i, n_i}` when `n_i > 0`, and `0` when
`n_i = 0`). -/
@[expose]
def jobCompletion (sched : Schedule inst) (i : Fin n) : ℝ :=
  if h : 0 < inst.opCount i then
    sched.completionTime i ⟨inst.opCount i - 1, Nat.sub_lt h Nat.zero_lt_one⟩
  else 0

lemma jobCompletion_def (sched : Schedule inst) (i : Fin n) :
    sched.jobCompletion i =
      if h : 0 < inst.opCount i then
        sched.completionTime i ⟨inst.opCount i - 1, Nat.sub_lt h Nat.zero_lt_one⟩
      else 0 := rfl

@[simp, grind =]
lemma jobCompletion_of_pos (sched : Schedule inst) {i : Fin n} (h : 0 < inst.opCount i) :
    sched.jobCompletion i =
      sched.completionTime i ⟨inst.opCount i - 1, Nat.sub_lt h Nat.zero_lt_one⟩ := by
  simp [sched.jobCompletion_def, h]

/-- Factory makespan `C_{\max} = \max_i c_{i, n_i}` across all modules (`0` if `n = 0` or all
modules have empty routes and nonnegative completions). -/
@[expose]
def makespan (sched : Schedule inst) : ℝ :=
  Finset.univ.fold max 0 sched.jobCompletion

lemma makespan_def (sched : Schedule inst) :
    sched.makespan = Finset.univ.fold max 0 sched.jobCompletion := rfl

/-- Every module's terminal completion time is bounded above by `sched.makespan`. -/
theorem jobCompletion_le_makespan (sched : Schedule inst) (i : Fin n) :
    sched.jobCompletion i ≤ sched.makespan := by
  rw [makespan_def, Finset.le_fold_max]
  exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

/-- `sched.makespan` is always nonnegative. -/
theorem makespan_nonneg (sched : Schedule inst) : 0 ≤ sched.makespan := by
  rw [sched.makespan_def, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Upper-bound characterization of `sched.makespan` for any nonnegative bound `B ≥ 0`. -/
theorem makespan_le_iff (sched : Schedule inst) {B : ℝ} (hB : 0 ≤ B) :
    sched.makespan ≤ B ↔ ∀ i : Fin n, sched.jobCompletion i ≤ B := by
  rw [makespan_def, Finset.fold_max_le]
  exact ⟨fun h i ↦ h.2 i (Finset.mem_univ i), fun h ↦ ⟨hB, fun i _ ↦ h i⟩⟩

/-- When at least one module has a nonnegative terminal completion (in particular whenever `0 < n`
and start times are nonnegative), `makespan` equals `Finset.univ.sup'` of `jobCompletion`. -/
theorem makespan_eq_sup' (sched : Schedule inst) (hn : 0 < n)
    (hnonneg : ∀ i : Fin n, 0 ≤ sched.jobCompletion i) :
    sched.makespan =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ sched.jobCompletion := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  change sched.makespan = Finset.univ.sup' hne sched.jobCompletion
  apply le_antisymm
  · rw [makespan_le_iff sched (le_trans (hnonneg ⟨0, hn⟩)
      (Finset.le_sup' sched.jobCompletion (Finset.mem_univ ⟨0, hn⟩)))]
    intro i
    exact Finset.le_sup' sched.jobCompletion (Finset.mem_univ i)
  · exact Finset.sup'_le hne sched.jobCompletion fun i _ ↦ sched.jobCompletion_le_makespan i

/-- Maximum physical completion time among operations assigned to a specific subset of stations
`S : Finset (Fin m)` (used to measure station-side completion on contended machines). -/
@[expose]
def stationMakespan (sched : Schedule inst) (S : Finset (Fin m)) : ℝ :=
  Finset.univ.fold max 0 fun op : Operation inst ↦
    if sched.station op.1 op.2 ∈ S then sched.completionTime op.1 op.2 else 0

lemma stationMakespan_def (sched : Schedule inst) (S : Finset (Fin m)) :
    sched.stationMakespan S =
      Finset.univ.fold max 0 fun op : Operation inst ↦
        if sched.station op.1 op.2 ∈ S then sched.completionTime op.1 op.2 else 0 := rfl

theorem completionTime_le_stationMakespan (sched : Schedule inst) {S : Finset (Fin m)}
    {i : Fin n} {j : Fin (inst.opCount i)} (hS : sched.station i j ∈ S) :
    sched.completionTime i j ≤ sched.stationMakespan S := by
  rw [stationMakespan_def, Finset.le_fold_max]
  refine Or.inr ⟨⟨i, j⟩, Finset.mem_univ _, ?_⟩
  simp [hS]

/-! ### FJSP-TL Feasibility Constraints -/

/-- Station-eligibility and start-time nonnegativity requirements: `k_{i,j} ∈ \mathcal{M}_{i,j}`
and `s_{i,j} ≥ 0` for every operation `O_{i,j}`. -/
@[expose]
def IsWellTyped (sched : Schedule inst) : Prop :=
  (∀ (i : Fin n) (j : Fin (inst.opCount i)), sched.station i j ∈ inst.eligible i j) ∧
    (∀ (i : Fin n) (j : Fin (inst.opCount i)), 0 ≤ sched.startTime i j)

lemma isWellTyped_def (sched : Schedule inst) :
    sched.IsWellTyped =
      ((∀ (i : Fin n) (j : Fin (inst.opCount i)), sched.station i j ∈ inst.eligible i j) ∧
        (∀ (i : Fin n) (j : Fin (inst.opCount i)), 0 ≤ sched.startTime i j)) := rfl

/-- Finish-start precedence constraint with minimal post-operation time-lags:
`s_{i, j+1} ≥ c_{i,j} + ℓ_{i,j}` for every module `i` and `j + 1 < n_i`. -/
@[expose]
def SatisfiesLagPrecedence (sched : Schedule inst) : Prop :=
  ∀ (i : Fin n) (j : ℕ) (hj : j + 1 < inst.opCount i),
    sched.completionTime i ⟨j, Nat.lt_of_succ_lt hj⟩ +
        inst.lag i ⟨j, Nat.lt_of_succ_lt hj⟩ ≤
      sched.startTime i ⟨j + 1, hj⟩

lemma satisfiesLagPrecedence_def (sched : Schedule inst) :
    sched.SatisfiesLagPrecedence =
      (∀ (i : Fin n) (j : ℕ) (hj : j + 1 < inst.opCount i),
        sched.completionTime i ⟨j, Nat.lt_of_succ_lt hj⟩ +
            inst.lag i ⟨j, Nat.lt_of_succ_lt hj⟩ ≤
          sched.startTime i ⟨j + 1, hj⟩) := rfl

/-- Job-blocking, machine-free station capacity constraint: distinct operations assigned to the
same station have disjoint half-open physical processing intervals `[s_{i,j}, c_{i,j})`. -/
@[expose]
def SatisfiesMachineCapacity (sched : Schedule inst) : Prop :=
  ∀ (op₁ op₂ : Operation inst),
    op₁ ≠ op₂ →
    sched.station op₁.1 op₁.2 = sched.station op₂.1 op₂.2 →
    Disjoint (sched.execInterval op₁.1 op₁.2) (sched.execInterval op₂.1 op₂.2)

lemma satisfiesMachineCapacity_def (sched : Schedule inst) :
    sched.SatisfiesMachineCapacity =
      (∀ (op₁ op₂ : Operation inst),
        op₁ ≠ op₂ →
        sched.station op₁.1 op₁.2 = sched.station op₂.1 op₂.2 →
        Disjoint (sched.execInterval op₁.1 op₁.2) (sched.execInterval op₂.1 op₂.2)) := rfl

/-- Full FJSP-TL schedule feasibility: eligible stations, nonnegative start times, finish-start
lag precedence, and job-blocking, machine-free station capacity. -/
@[expose]
def IsFeasible (sched : Schedule inst) : Prop :=
  sched.IsWellTyped ∧ sched.SatisfiesLagPrecedence ∧ sched.SatisfiesMachineCapacity

lemma isFeasible_def (sched : Schedule inst) :
    sched.IsFeasible =
      (sched.IsWellTyped ∧ sched.SatisfiesLagPrecedence ∧ sched.SatisfiesMachineCapacity) := rfl

@[simp, grind =]
lemma isFeasible_iff (sched : Schedule inst) :
    sched.IsFeasible ↔
      sched.IsWellTyped ∧ sched.SatisfiesLagPrecedence ∧ sched.SatisfiesMachineCapacity := by
  rw [sched.isFeasible_def]

/-- Under `SatisfiesLagPrecedence`, completion times along each module's route are monotone, so
every operation `O_{i,j}` completes no later than `sched.jobCompletion i` (and hence no later than
`sched.makespan`). -/
theorem completionTime_le_jobCompletion_of_lagPrecedence {sched : Schedule inst}
    (hprec : sched.SatisfiesLagPrecedence) (i : Fin n) (j : Fin (inst.opCount i)) :
    sched.completionTime i j ≤ sched.jobCompletion i := by
  have hpos : 0 < inst.opCount i := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
  rw [jobCompletion_of_pos sched hpos]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_one_of_lt j.2)
  have hchain : ∀ (k : ℕ) (hk : j.1 + k < inst.opCount i),
      sched.completionTime i j ≤ sched.completionTime i ⟨j.1 + k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact le_rfl
    | succ k ih =>
      intro hk
      have hk' : j.1 + k < inst.opCount i := Nat.lt_of_succ_lt hk
      have hstep := hprec i (j.1 + k) hk
      have hlag := inst.lag_nonneg i ⟨j.1 + k, hk'⟩
      have hproc := inst.procTime_nonneg i ⟨j.1 + k + 1, hk⟩ (sched.station i ⟨j.1 + k + 1, hk⟩)
      calc
        sched.completionTime i j ≤ sched.completionTime i ⟨j.1 + k, hk'⟩ := ih hk'
        _ ≤ sched.completionTime i ⟨j.1 + k, hk'⟩ + inst.lag i ⟨j.1 + k, hk'⟩ :=
          le_add_of_nonneg_right hlag
        _ ≤ sched.startTime i ⟨j.1 + k + 1, hk⟩ := hstep
        _ ≤ sched.completionTime i ⟨j.1 + k + 1, hk⟩ := le_add_of_nonneg_right hproc
  have htarget := hchain d (by omega)
  convert htarget using 2
  ext
  omega

/-- Every operation in a feasible schedule completes on or before `sched.makespan`. -/
theorem IsFeasible.completionTime_le_makespan {sched : Schedule inst} (hfeas : sched.IsFeasible)
    (i : Fin n) (j : Fin (inst.opCount i)) :
    sched.completionTime i j ≤ sched.makespan :=
  (completionTime_le_jobCompletion_of_lagPrecedence hfeas.2.1 i j).trans
    (sched.jobCompletion_le_makespan i)

/-- Every feasible FJSP-TL schedule is also feasible for the underlying lag-free FJSP instance
`inst.withoutLags`. -/
theorem IsFeasible.toWithoutLags {sched : Schedule inst} (hfeas : sched.IsFeasible) :
    Schedule.IsFeasible (inst := inst.withoutLags) ⟨sched.station, sched.startTime⟩ := by
  refine ⟨hfeas.1, ?_, hfeas.2.2⟩
  intro i j hj
  have hstep := hfeas.2.1 i j hj
  have hlag := inst.lag_nonneg i ⟨j, Nat.lt_of_succ_lt hj⟩
  change sched.completionTime i ⟨j, Nat.lt_of_succ_lt hj⟩ + 0 ≤ sched.startTime i ⟨j + 1, hj⟩
  linarith

/-- Inflated processing-time capacity model (`p + ℓ`): stations remain blocked throughout the
post-operation lag `[s_{i,j}, c_{i,j} + ℓ_{i,j})`. -/
@[expose]
def SatisfiesInflatedCapacity (sched : Schedule inst) : Prop :=
  ∀ (op₁ op₂ : Operation inst),
    op₁ ≠ op₂ →
    sched.station op₁.1 op₁.2 = sched.station op₂.1 op₂.2 →
    Disjoint (sched.inflatedInterval op₁.1 op₁.2) (sched.inflatedInterval op₂.1 op₂.2)

/-- Feasibility under inflated processing times `p + ℓ`. -/
@[expose]
def IsInflatedFeasible (sched : Schedule inst) : Prop :=
  sched.IsWellTyped ∧ sched.SatisfiesLagPrecedence ∧ sched.SatisfiesInflatedCapacity

/-- Any schedule feasible under inflated processing times `p + ℓ` is feasible under the
job-blocking, machine-free semantics of FJSP-TL, since `[s, c) ⊆ [s, c + ℓ)`. -/
theorem IsInflatedFeasible.isFeasible {sched : Schedule inst}
    (hinf : sched.IsInflatedFeasible) : sched.IsFeasible := by
  refine ⟨hinf.1, hinf.2.1, fun op₁ op₂ hne hst ↦ ?_⟩
  exact (hinf.2.2 op₁ op₂ hne hst).mono
    (sched.execInterval_subset_inflatedInterval op₁.1 op₁.2)
    (sched.execInterval_subset_inflatedInterval op₂.1 op₂.2)

/-- When all lags vanish (`∀ i j, inst.lag i j = 0`), inflated feasibility and FJSP-TL feasibility
coincide identically. -/
theorem isInflatedFeasible_iff_isFeasible_of_lag_zero
    (hlag : ∀ (i : Fin n) (j : Fin (inst.opCount i)), inst.lag i j = 0)
    (sched : Schedule inst) :
    sched.IsInflatedFeasible ↔ sched.IsFeasible := by
  refine ⟨IsInflatedFeasible.isFeasible, fun hfeas ↦ ⟨hfeas.1, hfeas.2.1, ?_⟩⟩
  intro op₁ op₂ hne hst
  have h1 : sched.inflatedInterval op₁.1 op₁.2 = sched.execInterval op₁.1 op₁.2 := by
    simp [inflatedInterval_def, execInterval_def, hlag]
  have h2 : sched.inflatedInterval op₂.1 op₂.2 = sched.execInterval op₂.1 op₂.2 := by
    simp [inflatedInterval_def, execInterval_def, hlag]
  rw [h1, h2]
  exact hfeas.2.2 op₁ op₂ hne hst

end Schedule

/-! ### Gantt Chart Separation Witness (Inflated Duration vs. Job-Blocking FJSP-TL) -/

/-- Concrete two-module, two-station FJSP-TL instance from the Gantt semantics schematic
(`fig_gantt_semantics.tex`, `Figure 2`):
- Module `0` has `2` operations: `O_{0,0}` on station `0` with `p = 3` and curing lag `ℓ = 3`,
  followed by `O_{0,1}` on station `1` with `p = 2` and `ℓ = 0`.
- Module `1` has `1` operation: `O_{1,0}` on station `0` with `p = 3` and `ℓ = 0`. -/
@[expose]
def ganttInstance : FJSPInstance 2 2 1 1 where
  opCount i := if i = 0 then 2 else 1
  eligible i j := if i = 0 ∧ j.1 = 1 then {1} else {0}
  eligible_nonempty i j := by
    by_cases h : i = 0 ∧ j.1 = 1 <;> simp [h]
  procTime i j _ := if i = 0 ∧ j.1 = 1 then 2 else 3
  procTime_nonneg i j _ := by
    by_cases h : i = 0 ∧ j.1 = 1 <;> simp [h]
  lag i j := if i = 0 ∧ j.1 = 0 then 3 else 0
  lag_nonneg i j := by
    by_cases h : i = 0 ∧ j.1 = 0
    · simp only [h, and_self, ↓reduceIte]; norm_num
    · simp only [h, ↓reduceIte, le_refl]
  opType _ _ := 0
  stationType _ := 0

@[simp, grind =]
lemma ganttInstance_minProcTime_00 :
    ganttInstance.minProcTime 0 ⟨0, by decide⟩ = 3 := by
  simp [FJSPInstance.minProcTime_def, ganttInstance]

@[simp, grind =]
lemma ganttInstance_minProcTime_01 :
    ganttInstance.minProcTime 0 ⟨1, by decide⟩ = 2 := by
  simp [FJSPInstance.minProcTime_def, ganttInstance]

@[simp, grind =]
lemma ganttInstance_minProcTime_10 :
    ganttInstance.minProcTime 1 ⟨0, by decide⟩ = 3 := by
  simp [FJSPInstance.minProcTime_def, ganttInstance]

/-- Panel (a) schedule on `ganttInstance` under inflated processing time `p_{0,0} + ℓ_{0,0} = 6`:
`O_{0,0}` runs `[0, 3)` (blocking `M_0` until `6`), forcing `O_{1,0}` on `M_0` into `[6, 9)`, while
`O_{0,1}` runs `[6, 8)` on `M_1`, giving makespan `9`. -/
@[expose]
def ganttInflatedSchedule : Schedule ganttInstance where
  station i j := if i = 0 ∧ j.1 = 1 then 1 else 0
  startTime i j := if i = 0 ∧ j.1 = 0 then 0 else 6

/-- Panel (b) schedule on `ganttInstance` under job-blocking, machine-free FJSP-TL semantics:
`M_0` is free at `c_{0,0} = 3` and immediately serves `O_{1,0}` during `[3, 6)` while module `0`
cures off-station during `[3, 6)` and executes `O_{0,1}` on `M_1` during `[6, 8)`. -/
@[expose]
def ganttJobBlockingSchedule : Schedule ganttInstance where
  station i j := if i = 0 ∧ j.1 = 1 then 1 else 0
  startTime i j :=
    if i = 0 ∧ j.1 = 0 then 0
    else if i = 1 then 3
    else 6

private lemma disjoint_Ico_of_le {a b c d : ℝ} (h : b ≤ c) :
    Disjoint (Set.Ico a b) (Set.Ico c d) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  linarith [hx₁.2, hx₂.1]

private lemma gantt_op_cases (op : Operation ganttInstance) :
    op = ⟨0, ⟨0, by decide⟩⟩ ∨ op = ⟨0, ⟨1, by decide⟩⟩ ∨ op = ⟨1, ⟨0, by decide⟩⟩ := by
  rcases op with ⟨i, j⟩
  fin_cases i
  · have hj : j.1 = 0 ∨ j.1 = 1 := by
      have hlt : j.1 < 2 := j.2
      omega
    rcases hj with h0 | h1
    · left; congr; exact Fin.ext h0
    · right; left; congr; exact Fin.ext h1
  · have hj : j.1 = 0 := by
      have hlt : j.1 < 1 := j.2
      omega
    right; right; congr; exact Fin.ext hj

private lemma gantt_jb_comp_00 :
    ganttJobBlockingSchedule.completionTime 0 ⟨0, by decide⟩ = 3 := by
  change (0 : ℝ) + 3 = 3
  norm_num

private lemma gantt_jb_comp_01 :
    ganttJobBlockingSchedule.completionTime 0 ⟨1, by decide⟩ = 8 := by
  change (6 : ℝ) + 2 = 8
  norm_num

private lemma gantt_jb_comp_10 :
    ganttJobBlockingSchedule.completionTime 1 ⟨0, by decide⟩ = 6 := by
  change (3 : ℝ) + 3 = 6
  norm_num

private lemma gantt_inf_comp_00 :
    ganttInflatedSchedule.completionTime 0 ⟨0, by decide⟩ = 3 := by
  change (0 : ℝ) + 3 = 3
  norm_num

private lemma gantt_inf_comp_01 :
    ganttInflatedSchedule.completionTime 0 ⟨1, by decide⟩ = 8 := by
  change (6 : ℝ) + 2 = 8
  norm_num

private lemma gantt_inf_comp_10 :
    ganttInflatedSchedule.completionTime 1 ⟨0, by decide⟩ = 9 := by
  change (6 : ℝ) + 3 = 9
  norm_num

/-- Exact feasibility and makespan separation for the Gantt schematic (`Figure 2`):
1. `ganttJobBlockingSchedule` is FJSP-TL feasible, achieves station-`0` makespan `6` and overall
   factory makespan `8`, and is NOT feasible under inflated processing times `p + ℓ`.
2. `ganttInflatedSchedule` is feasible under inflated processing times and achieves makespan `9`.
3. Moreover, *every* inflated-feasible schedule on `ganttInstance` has station-`0` makespan and
   overall factory makespan at least `9`, proving strict makespan inflation (`6 < 9` on `M_0` and
   `8 < 9` overall). -/
theorem ganttJobBlockingSchedule_strict_saving :
    ganttJobBlockingSchedule.IsFeasible ∧
    ¬ ganttJobBlockingSchedule.IsInflatedFeasible ∧
    ganttJobBlockingSchedule.stationMakespan {0} = 6 ∧
    ganttJobBlockingSchedule.makespan = 8 ∧
    ganttInflatedSchedule.IsInflatedFeasible ∧
    ganttInflatedSchedule.makespan = 9 ∧
    ∀ sched : Schedule ganttInstance, sched.IsInflatedFeasible → 9 ≤ sched.makespan := by
  have hjb_wt : ganttJobBlockingSchedule.IsWellTyped := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rcases gantt_op_cases ⟨i, j⟩ with h | h | h <;> cases h <;> decide
    · rcases gantt_op_cases ⟨i, j⟩ with h | h | h <;> cases h <;>
        (dsimp [ganttJobBlockingSchedule]; norm_num)
  have hjb_prec : ganttJobBlockingSchedule.SatisfiesLagPrecedence := by
    intro i j hj
    fin_cases i
    · have hj0 : j = 0 := by change j + 1 < 2 at hj; omega
      subst hj0
      change ganttJobBlockingSchedule.completionTime 0 ⟨0, by decide⟩ + 3 ≤ 6
      rw [gantt_jb_comp_00]
      norm_num
    · exfalso; change j + 1 < 1 at hj; omega
  have hjb_cap : ganttJobBlockingSchedule.SatisfiesMachineCapacity := by
    intro op₁ op₂ hne hst
    rcases gantt_op_cases op₁ with h₁ | h₁ | h₁ <;>
      rcases gantt_op_cases op₂ with h₂ | h₂ | h₂ <;>
      subst h₁ <;> subst h₂
    all_goals
      try exact (hne rfl).elim
    all_goals
      try (exfalso; revert hst; decide)
    · rw [Schedule.execInterval_def, Schedule.execInterval_def, gantt_jb_comp_00, gantt_jb_comp_10]
      exact disjoint_Ico_of_le (by dsimp [ganttJobBlockingSchedule]; norm_num)
    · rw [Schedule.execInterval_def, Schedule.execInterval_def, gantt_jb_comp_10, gantt_jb_comp_00]
      exact (disjoint_Ico_of_le (by dsimp [ganttJobBlockingSchedule]; norm_num)).symm
  have hjb_not_inf : ¬ ganttJobBlockingSchedule.IsInflatedFeasible := by
    intro hinf
    have hdisj := hinf.2.2 ⟨0, ⟨0, by decide⟩⟩ ⟨1, ⟨0, by decide⟩⟩ (by decide) (by decide)
    have hmem0 : (4 : ℝ) ∈ ganttJobBlockingSchedule.inflatedInterval 0 ⟨0, by decide⟩ := by
      rw [Schedule.inflatedInterval_def, gantt_jb_comp_00]
      change (4 : ℝ) ∈ Set.Ico 0 (3 + 3)
      norm_num
    have hmem1 : (4 : ℝ) ∈ ganttJobBlockingSchedule.inflatedInterval 1 ⟨0, by decide⟩ := by
      rw [Schedule.inflatedInterval_def, gantt_jb_comp_10]
      change (4 : ℝ) ∈ Set.Ico 3 (6 + 0)
      norm_num
    exact Set.disjoint_left.mp hdisj hmem0 hmem1
  have hjb_st : ganttJobBlockingSchedule.stationMakespan {0} = 6 := by
    apply le_antisymm
    · rw [Schedule.stationMakespan_def, Finset.fold_max_le]
      refine ⟨by norm_num, fun op _ ↦ ?_⟩
      rcases gantt_op_cases op with h | h | h <;> subst h
      · have hst0 : ganttJobBlockingSchedule.station 0 ⟨0, by decide⟩ ∈ ({0} : Finset (Fin 2)) := by
          decide
        simp only [hst0, ↓reduceIte, gantt_jb_comp_00]
        norm_num
      · have hst1 : ganttJobBlockingSchedule.station 0 ⟨1, by decide⟩ ∉ ({0} : Finset (Fin 2)) := by
          decide
        simp only [hst1, ↓reduceIte]
        norm_num
      · have hst2 : ganttJobBlockingSchedule.station 1 ⟨0, by decide⟩ ∈ ({0} : Finset (Fin 2)) := by
          decide
        simp only [hst2, ↓reduceIte, gantt_jb_comp_10]
        norm_num
    · have hle := ganttJobBlockingSchedule.completionTime_le_stationMakespan
        (S := {0}) (i := 1) (j := ⟨0, by decide⟩) (by decide)
      rw [gantt_jb_comp_10] at hle
      exact hle
  have hjb_mk : ganttJobBlockingSchedule.makespan = 8 := by
    have hjc0 : ganttJobBlockingSchedule.jobCompletion 0 = 8 := by
      rw [Schedule.jobCompletion_of_pos _ (by decide)]
      exact gantt_jb_comp_01
    have hjc1 : ganttJobBlockingSchedule.jobCompletion 1 = 6 := by
      rw [Schedule.jobCompletion_of_pos _ (by decide)]
      exact gantt_jb_comp_10
    apply le_antisymm
    · rw [ganttJobBlockingSchedule.makespan_le_iff (by norm_num)]
      intro i
      fin_cases i
      · change ganttJobBlockingSchedule.jobCompletion 0 ≤ 8; linarith
      · change ganttJobBlockingSchedule.jobCompletion 1 ≤ 8; linarith
    · have hle := ganttJobBlockingSchedule.jobCompletion_le_makespan 0
      rw [hjc0] at hle
      exact hle
  have hinf_feas : ganttInflatedSchedule.IsInflatedFeasible := by
    refine ⟨⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, ?_, ?_⟩
    · rcases gantt_op_cases ⟨i, j⟩ with h | h | h <;> cases h <;> decide
    · rcases gantt_op_cases ⟨i, j⟩ with h | h | h <;> cases h <;>
        (dsimp [ganttInflatedSchedule]; norm_num)
    · intro i j hj
      fin_cases i
      · have hj0 : j = 0 := by change j + 1 < 2 at hj; omega
        subst hj0
        change ganttInflatedSchedule.completionTime 0 ⟨0, by decide⟩ + 3 ≤ 6
        rw [gantt_inf_comp_00]
        norm_num
      · exfalso; change j + 1 < 1 at hj; omega
    · intro op₁ op₂ hne hst
      rcases gantt_op_cases op₁ with h₁ | h₁ | h₁ <;>
        rcases gantt_op_cases op₂ with h₂ | h₂ | h₂ <;>
        subst h₁ <;> subst h₂
      all_goals
        try exact (hne rfl).elim
      all_goals
        try (exfalso; revert hst; decide)
      · rw [Schedule.inflatedInterval_def, Schedule.inflatedInterval_def,
          gantt_inf_comp_00, gantt_inf_comp_10]
        exact disjoint_Ico_of_le (by change (3 : ℝ) + 3 ≤ 6; norm_num)
      · rw [Schedule.inflatedInterval_def, Schedule.inflatedInterval_def,
          gantt_inf_comp_10, gantt_inf_comp_00]
        exact (disjoint_Ico_of_le (by change (3 : ℝ) + 3 ≤ 6; norm_num)).symm
  have hinf_mk : ganttInflatedSchedule.makespan = 9 := by
    have hjc0 : ganttInflatedSchedule.jobCompletion 0 = 8 := by
      rw [Schedule.jobCompletion_of_pos _ (by decide)]
      exact gantt_inf_comp_01
    have hjc1 : ganttInflatedSchedule.jobCompletion 1 = 9 := by
      rw [Schedule.jobCompletion_of_pos _ (by decide)]
      exact gantt_inf_comp_10
    apply le_antisymm
    · rw [ganttInflatedSchedule.makespan_le_iff (by norm_num)]
      intro i
      fin_cases i
      · change ganttInflatedSchedule.jobCompletion 0 ≤ 9; linarith
      · change ganttInflatedSchedule.jobCompletion 1 ≤ 9; linarith
    · have hle := ganttInflatedSchedule.jobCompletion_le_makespan 1
      rw [hjc1] at hle
      exact hle
  refine ⟨⟨hjb_wt, hjb_prec, hjb_cap⟩, hjb_not_inf, hjb_st, hjb_mk, hinf_feas, hinf_mk, ?_⟩
  intro sched hsched
  let j00 : Fin (ganttInstance.opCount 0) := ⟨0, by decide⟩
  let j01 : Fin (ganttInstance.opCount 0) := ⟨1, by decide⟩
  let j10 : Fin (ganttInstance.opCount 1) := ⟨0, by decide⟩
  have hst00 : sched.station 0 j00 = 0 := by
    have hel := hsched.1.1 0 j00
    simpa [j00, ganttInstance] using hel
  have hst10 : sched.station 1 j10 = 0 := by
    have hel := hsched.1.1 1 j10
    simpa [j10, ganttInstance] using hel
  have hdisj := hsched.2.2 ⟨0, j00⟩ ⟨1, j10⟩ (by decide) (hst00.trans hst10.symm)
  have hs00 : 0 ≤ sched.startTime 0 j00 := hsched.1.2 0 j00
  have hs10 : 0 ≤ sched.startTime 1 j10 := hsched.1.2 1 j10
  have hp00 : ganttInstance.procTime 0 j00 (sched.station 0 j00) = 3 := rfl
  have hl00 : ganttInstance.lag 0 j00 = 3 := rfl
  have hp01 : ganttInstance.procTime 0 j01 (sched.station 0 j01) = 2 := rfl
  have hp10 : ganttInstance.procTime 1 j10 (sched.station 1 j10) = 3 := rfl
  have hl10 : ganttInstance.lag 1 j10 = 0 := rfl
  have hi00 : sched.inflatedInterval 0 j00 =
      Set.Ico (sched.startTime 0 j00) (sched.startTime 0 j00 + 6) := by
    rw [Schedule.inflatedInterval_def, Schedule.completionTime_def, hp00, hl00]
    congr 1
    ring
  have hi10 : sched.inflatedInterval 1 j10 =
      Set.Ico (sched.startTime 1 j10) (sched.startTime 1 j10 + 3) := by
    rw [Schedule.inflatedInterval_def, Schedule.completionTime_def, hp10, hl10]
    congr 1
    ring
  change Disjoint (sched.inflatedInterval 0 j00) (sched.inflatedInterval 1 j10) at hdisj
  rw [hi00, hi10] at hdisj
  rcases le_or_gt (sched.startTime 0 j00 + 6) (sched.startTime 1 j10) with hle | hgt
  · have hc10 : 9 ≤ sched.jobCompletion 1 := by
      rw [Schedule.jobCompletion_of_pos sched (by decide)]
      change 9 ≤ sched.startTime 1 j10 + ganttInstance.procTime 1 j10 (sched.station 1 j10)
      linarith
    exact hc10.trans (sched.jobCompletion_le_makespan 1)
  · have hle' : sched.startTime 1 j10 + 3 ≤ sched.startTime 0 j00 := by
      by_contra hlt
      push Not at hlt
      let x := max (sched.startTime 0 j00) (sched.startTime 1 j10)
      have hx0 : x ∈ Set.Ico (sched.startTime 0 j00) (sched.startTime 0 j00 + 6) :=
        ⟨le_max_left _ _, max_lt (by linarith) hgt⟩
      have hx1 : x ∈ Set.Ico (sched.startTime 1 j10) (sched.startTime 1 j10 + 3) :=
        ⟨le_max_right _ _, max_lt hlt (by linarith)⟩
      exact Set.disjoint_left.mp hdisj hx0 hx1
    have hprec0 := hsched.2.1 0 0 (by decide)
    change sched.completionTime 0 j00 + ganttInstance.lag 0 j00 ≤ sched.startTime 0 j01 at hprec0
    rw [Schedule.completionTime_def, hp00, hl00] at hprec0
    have hc01 : 11 ≤ sched.jobCompletion 0 := by
      rw [Schedule.jobCompletion_of_pos sched (by decide)]
      change 11 ≤ sched.startTime 0 j01 + ganttInstance.procTime 0 j01 (sched.station 0 j01)
      linarith
    linarith [sched.jobCompletion_le_makespan 0]

/-! ### Lag-Aware Constructive Rollout Dynamics (`Algorithm 1` & `Section IV-A`) -/

/-- State of one constructive scheduling episode (`Algorithm 1`):
- `nextOp i` tracks how many operations of module `i` have been scheduled (`0 ≤ nextOp i ≤ n_i`).
- `jobReady i` is the job ready time `\rho_i` (updated to `c_{i,j} + ℓ_{i,j}` upon scheduling).
- `stationFree k` is the station availability time `\mathrm{free}_k` (updated to `c_{i,j}`).
- `sched` records the stations and start times assigned so far. -/
structure RolloutState {n m nOpTypes nStationTypes : ℕ}
    (inst : FJSPInstance n m nOpTypes nStationTypes) where
  /-- Number of operations already scheduled on module `i`. -/
  nextOp : Fin n → ℕ
  /-- Route-prefix bound `nextOp i ≤ inst.opCount i`. -/
  nextOp_le : ∀ i : Fin n, nextOp i ≤ inst.opCount i
  /-- Job ready time `\rho_i` after post-operation curing/ponding/drying lag. -/
  jobReady : Fin n → ℝ
  /-- Station free time `\mathrm{free}_k` (machine-free during job lag). -/
  stationFree : Fin m → ℝ
  /-- Accumulated schedule assignments. -/
  sched : Schedule inst

namespace RolloutState

variable {n m nOpTypes nStationTypes : ℕ}
  {inst : FJSPInstance n m nOpTypes nStationTypes}

/-- Predicate indicating whether operation `O_{i,j}` has already been scheduled in state `st`. -/
@[expose]
def IsScheduled (st : RolloutState inst) (i : Fin n) (j : Fin (inst.opCount i)) : Prop :=
  j.1 < st.nextOp i

@[simp, grind =]
lemma isScheduled_iff (st : RolloutState inst) (i : Fin n) (j : Fin (inst.opCount i)) :
    st.IsScheduled i j ↔ j.1 < st.nextOp i := by
  change j.1 < st.nextOp i ↔ j.1 < st.nextOp i
  exact Iff.rfl

/-- Initial rollout state at episode start (`Algorithm 1`, lines 9–10): all operations unscheduled,
`\rho_i = 0`, and `\mathrm{free}_k = 0`. -/
@[expose]
noncomputable def init (inst : FJSPInstance n m nOpTypes nStationTypes) : RolloutState inst where
  nextOp _ := 0
  nextOp_le _ := Nat.zero_le _
  jobReady _ := 0
  stationFree _ := 0
  sched :=
    { station := fun i j ↦ (inst.eligible_nonempty i j).choose
      startTime := fun _ _ ↦ 0 }

@[simp, grind =]
lemma init_nextOp (i : Fin n) : (init inst).nextOp i = 0 := rfl

@[simp, grind =]
lemma init_jobReady (i : Fin n) : (init inst).jobReady i = 0 := rfl

@[simp, grind =]
lemma init_stationFree (k : Fin m) : (init inst).stationFree k = 0 := rfl

/-- Episode termination condition: every operation of every module has been scheduled. -/
@[expose]
def IsComplete (st : RolloutState inst) : Prop :=
  ∀ i : Fin n, st.nextOp i = inst.opCount i

/-- Structural invariant maintained throughout a constructive lag-aware rollout:
1. Scheduled operations use eligible stations and nonnegative start times.
2. Station free times and job ready times are nonnegative.
3. Every scheduled operation completes at or before its assigned station's `stationFree` time.
4. Every scheduled operation `O_{i,j}` satisfies `c_{i,j} + ℓ_{i,j} ≤ jobReady i`, and consecutive
   scheduled operations on module `i` satisfy finish-start lag precedence.
5. Distinct scheduled operations on the same station have disjoint execution intervals. -/
structure Invariant (st : RolloutState inst) : Prop where
  /-- Eligible station assignment on all scheduled operations. -/
  station_mem : ∀ (i : Fin n) (j : Fin (inst.opCount i)),
    st.IsScheduled i j → st.sched.station i j ∈ inst.eligible i j
  /-- Nonnegative start times on all scheduled operations. -/
  startTime_nonneg : ∀ (i : Fin n) (j : Fin (inst.opCount i)),
    st.IsScheduled i j → 0 ≤ st.sched.startTime i j
  /-- Nonnegative job ready times `\rho_i ≥ 0`. -/
  jobReady_nonneg : ∀ i : Fin n, 0 ≤ st.jobReady i
  /-- Nonnegative station free times `\mathrm{free}_k ≥ 0`. -/
  stationFree_nonneg : ∀ k : Fin m, 0 ≤ st.stationFree k
  /-- Station availability upper-bounds all scheduled completions on that station. -/
  completion_le_stationFree : ∀ (i : Fin n) (j : Fin (inst.opCount i)),
    st.IsScheduled i j → st.sched.completionTime i j ≤ st.stationFree (st.sched.station i j)
  /-- Job ready time upper-bounds `c_{i,j} + ℓ_{i,j}` for every scheduled operation of module `i`.
  -/
  completion_add_lag_le_jobReady : ∀ (i : Fin n) (j : Fin (inst.opCount i)),
    st.IsScheduled i j → st.sched.completionTime i j + inst.lag i j ≤ st.jobReady i
  /-- Finish-start lag precedence holds among all scheduled operations. -/
  lagPrecedence_scheduled : ∀ (i : Fin n) (j : ℕ) (hj : j + 1 < st.nextOp i),
    st.sched.completionTime i ⟨j, Nat.lt_of_succ_lt (Nat.lt_of_lt_of_le hj (st.nextOp_le i))⟩ +
        inst.lag i ⟨j, Nat.lt_of_succ_lt (Nat.lt_of_lt_of_le hj (st.nextOp_le i))⟩ ≤
      st.sched.startTime i ⟨j + 1, Nat.lt_of_lt_of_le hj (st.nextOp_le i)⟩
  /-- Disjoint machine occupation among all scheduled operations. -/
  capacity_scheduled : ∀ (op₁ op₂ : Operation inst),
    st.IsScheduled op₁.1 op₁.2 →
    st.IsScheduled op₂.1 op₂.2 →
    op₁ ≠ op₂ →
    st.sched.station op₁.1 op₁.2 = st.sched.station op₂.1 op₂.2 →
    Disjoint (st.sched.execInterval op₁.1 op₁.2) (st.sched.execInterval op₂.1 op₂.2)

/-- The initial state `RolloutState.init inst` satisfies the constructive rollout invariant. -/
theorem invariant_init (inst : FJSPInstance n m nOpTypes nStationTypes) :
    (init inst).Invariant where
  station_mem _ _ h := (Nat.not_lt_zero _ h).elim
  startTime_nonneg _ _ h := (Nat.not_lt_zero _ h).elim
  jobReady_nonneg _ := le_rfl
  stationFree_nonneg _ := le_rfl
  completion_le_stationFree _ _ h := (Nat.not_lt_zero _ h).elim
  completion_add_lag_le_jobReady _ _ h := (Nat.not_lt_zero _ h).elim
  lagPrecedence_scheduled _ _ h := (Nat.not_lt_zero _ h).elim
  capacity_scheduled _ _ h₁ _ _ _ := (Nat.not_lt_zero _ h₁).elim

/-- One constructive scheduling transition (`Algorithm 1`, lines 24–28, and `Section IV-A`,
`main.tex` equation (3)): schedule the next available operation `O_{i, nextOp i}` of module `i`
on an eligible station `k ∈ eligible i (nextOp i)` at `s = max(\rho_i, \mathrm{free}_k)`, freeing
station `k` at `c = s + p_{i,j,k}` while blocking module `i` until `\rho'_i = c + ℓ_{i,j}`. -/
@[expose]
def step (st : RolloutState inst) (i : Fin n) (hi : st.nextOp i < inst.opCount i)
    (k : Fin m) : RolloutState inst :=
  let j : Fin (inst.opCount i) := ⟨st.nextOp i, hi⟩
  let s : ℝ := max (st.jobReady i) (st.stationFree k)
  let c : ℝ := s + inst.procTime i j k
  { nextOp := fun i' ↦ if i' = i then st.nextOp i + 1 else st.nextOp i'
    nextOp_le := fun i' ↦ by
      split_ifs with h
      · subst h; exact Nat.succ_le_of_lt hi
      · exact st.nextOp_le i'
    jobReady := fun i' ↦ if i' = i then c + inst.lag i j else st.jobReady i'
    stationFree := fun k' ↦ if k' = k then c else st.stationFree k'
    sched :=
      { station := fun i' j' ↦ if i' = i ∧ j'.1 = st.nextOp i then k else st.sched.station i' j'
        startTime := fun i' j' ↦
          if i' = i ∧ j'.1 = st.nextOp i then s else st.sched.startTime i' j' } }

@[simp, grind =]
lemma step_jobReady_self (st : RolloutState inst) (i : Fin n) (hi : st.nextOp i < inst.opCount i)
    (k : Fin m) :
    (st.step i hi k).jobReady i =
      max (st.jobReady i) (st.stationFree k) +
        inst.procTime i ⟨st.nextOp i, hi⟩ k +
        inst.lag i ⟨st.nextOp i, hi⟩ := by
  change (if i = i then _ else st.jobReady i) = _
  simp

@[simp, grind =]
lemma step_stationFree_self (st : RolloutState inst) (i : Fin n)
    (hi : st.nextOp i < inst.opCount i) (k : Fin m) :
    (st.step i hi k).stationFree k =
      max (st.jobReady i) (st.stationFree k) + inst.procTime i ⟨st.nextOp i, hi⟩ k := by
  change (if k = k then _ else st.stationFree k) = _
  simp

private lemma step_sched_unchanged_of_old (st : RolloutState inst) (i : Fin n)
    (hi : st.nextOp i < inst.opCount i) (k : Fin m) {i' : Fin n} {j' : Fin (inst.opCount i')}
    (hold : st.IsScheduled i' j') :
    (st.step i hi k).sched.station i' j' = st.sched.station i' j' ∧
      (st.step i hi k).sched.startTime i' j' = st.sched.startTime i' j' ∧
      (st.step i hi k).sched.completionTime i' j' = st.sched.completionTime i' j' := by
  have hnot : ¬ (i' = i ∧ j'.1 = st.nextOp i) := by
    rintro ⟨rfl, hjeq⟩
    exact Nat.ne_of_lt hold hjeq
  have hst : (st.step i hi k).sched.station i' j' = st.sched.station i' j' := by
    simp [step, hnot]
  have htm : (st.step i hi k).sched.startTime i' j' = st.sched.startTime i' j' := by
    simp [step, hnot]
  exact ⟨hst, htm, by simp [Schedule.completionTime_def, hst, htm]⟩

private lemma step_isScheduled_cases (st : RolloutState inst) (i : Fin n)
    (hi : st.nextOp i < inst.opCount i) (k : Fin m) {i' : Fin n} {j' : Fin (inst.opCount i')}
    (h : (st.step i hi k).IsScheduled i' j') :
    st.IsScheduled i' j' ∨ (i' = i ∧ j'.1 = st.nextOp i) := by
  unfold IsScheduled at h ⊢
  by_cases hi' : i' = i
  · subst hi'
    simp only [step, ↓reduceIte] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, heq⟩
  · simp only [step, hi', ↓reduceIte] at h
    exact Or.inl h

/-- Already-scheduled operations remain scheduled and keep their completion time unchanged across
`RolloutState.step`. -/
theorem step_preserves_scheduled (st : RolloutState inst) (i : Fin n)
    (hi : st.nextOp i < inst.opCount i) (k : Fin m) {i' : Fin n} {j' : Fin (inst.opCount i')}
    (hold : st.IsScheduled i' j') :
    (st.step i hi k).IsScheduled i' j' ∧
      (st.step i hi k).sched.completionTime i' j' = st.sched.completionTime i' j' := by
  refine ⟨?_, (step_sched_unchanged_of_old st i hi k hold).2.2⟩
  rw [isScheduled_iff] at hold ⊢
  dsimp [step]
  split_ifs with heq
  · subst heq; exact Nat.lt_succ_of_lt hold
  · exact hold

/-- Scheduling an eligible `(O_{i, nextOp i}, M_k)` pair preserves `RolloutState.Invariant`. -/
theorem Invariant.step {st : RolloutState inst} (hinv : st.Invariant)
    (i : Fin n) (hi : st.nextOp i < inst.opCount i) {k : Fin m}
    (hk : k ∈ inst.eligible i ⟨st.nextOp i, hi⟩) :
    (st.step i hi k).Invariant := by
  set jNew : Fin (inst.opCount i) := ⟨st.nextOp i, hi⟩
  set sNew : ℝ := max (st.jobReady i) (st.stationFree k)
  set cNew : ℝ := sNew + inst.procTime i jNew k
  have hsNew_nonneg : 0 ≤ sNew := le_trans (hinv.jobReady_nonneg i) (le_max_left _ _)
  have hcNew_ge_s : sNew ≤ cNew := le_add_of_nonneg_right (inst.procTime_nonneg i jNew k)
  have hnew_vals :
      (st.step i hi k).sched.station i jNew = k ∧
      (st.step i hi k).sched.startTime i jNew = sNew ∧
      (st.step i hi k).sched.completionTime i jNew = cNew := by
    refine ⟨by simp [RolloutState.step, jNew], by simp [RolloutState.step, jNew, sNew], ?_⟩
    simp [Schedule.completionTime_def, RolloutState.step, jNew, sNew, cNew]
  refine
    { station_mem := fun i' j' hsch ↦ ?_
      startTime_nonneg := fun i' j' hsch ↦ ?_
      jobReady_nonneg := fun i' ↦ ?_
      stationFree_nonneg := fun k' ↦ ?_
      completion_le_stationFree := fun i' j' hsch ↦ ?_
      completion_add_lag_le_jobReady := fun i' j' hsch ↦ ?_
      lagPrecedence_scheduled := fun i' j hj ↦ ?_
      capacity_scheduled := fun op₁ op₂ h₁ h₂ hne hst ↦ ?_ }
  · rcases step_isScheduled_cases st i hi k hsch with hold | ⟨rfl, hjeq⟩
    · rw [(step_sched_unchanged_of_old st i hi k hold).1]
      exact hinv.station_mem i' j' hold
    · have hj' : j' = jNew := Fin.ext hjeq
      subst hj'
      rw [hnew_vals.1]
      exact hk
  · rcases step_isScheduled_cases st i hi k hsch with hold | ⟨rfl, hjeq⟩
    · rw [(step_sched_unchanged_of_old st i hi k hold).2.1]
      exact hinv.startTime_nonneg i' j' hold
    · have hj' : j' = jNew := Fin.ext hjeq
      subst hj'
      rw [hnew_vals.2.1]
      exact hsNew_nonneg
  · dsimp [RolloutState.step]
    split_ifs with h
    · exact add_nonneg (le_trans hsNew_nonneg hcNew_ge_s) (inst.lag_nonneg i jNew)
    · exact hinv.jobReady_nonneg i'
  · dsimp [RolloutState.step]
    split_ifs with h
    · exact le_trans hsNew_nonneg hcNew_ge_s
    · exact hinv.stationFree_nonneg k'
  · rcases step_isScheduled_cases st i hi k hsch with hold | ⟨rfl, hjeq⟩
    · obtain ⟨hst', _, hcmp'⟩ := step_sched_unchanged_of_old st i hi k hold
      rw [hst', hcmp']
      have hprev := hinv.completion_le_stationFree i' j' hold
      dsimp [RolloutState.step]
      split_ifs with hk'
      · subst hk'
        exact hprev.trans ((le_max_right _ _).trans hcNew_ge_s)
      · exact hprev
    · have hj' : j' = jNew := Fin.ext hjeq
      subst hj'
      rw [hnew_vals.1, hnew_vals.2.2, step_stationFree_self]
  · rcases step_isScheduled_cases st i hi k hsch with hold | ⟨rfl, hjeq⟩
    · obtain ⟨_, _, hcmp'⟩ := step_sched_unchanged_of_old st i hi k hold
      rw [hcmp']
      have hprev := hinv.completion_add_lag_le_jobReady i' j' hold
      dsimp [RolloutState.step]
      split_ifs with heq_i
      · subst heq_i
        exact hprev.trans
          (((le_max_left _ _).trans hcNew_ge_s).trans
            (le_add_of_nonneg_right (inst.lag_nonneg i' jNew)))
      · exact hprev
    · have hj' : j' = jNew := Fin.ext hjeq
      subst hj'
      rw [hnew_vals.2.2, step_jobReady_self]
  · by_cases heq_i : i' = i
    · subst heq_i
      have hj' : j + 1 < st.nextOp i' + 1 := by
        simpa [RolloutState.step] using hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
      · have hold0 : st.IsScheduled i' ⟨j, Nat.lt_of_succ_lt (Nat.lt_of_lt_of_le hlt
            (st.nextOp_le i'))⟩ := Nat.lt_of_succ_lt hlt
        have hold1 : st.IsScheduled i' ⟨j + 1, Nat.lt_of_lt_of_le hlt (st.nextOp_le i')⟩ := hlt
        rw [(step_sched_unchanged_of_old st i' hi k hold0).2.2,
          (step_sched_unchanged_of_old st i' hi k hold1).2.1]
        exact hinv.lagPrecedence_scheduled i' j hlt
      · have hj_lt_count : j < inst.opCount i' := by omega
        have hold0 : st.IsScheduled i' ⟨j, hj_lt_count⟩ := by
          change j < st.nextOp i'
          omega
        rw [(step_sched_unchanged_of_old st i' hi k hold0).2.2]
        have hj1 : (⟨j + 1, Nat.lt_of_lt_of_le hj ((st.step i' hi k).nextOp_le i')⟩ :
            Fin (inst.opCount i')) = jNew := by
          ext; dsimp [jNew]; omega
        rw [hj1, hnew_vals.2.1]
        exact (hinv.completion_add_lag_le_jobReady i' ⟨j, hj_lt_count⟩ hold0).trans
          (le_max_left _ _)
    · have hj' : j + 1 < st.nextOp i' := by
        simpa [RolloutState.step, heq_i] using hj
      have hold0 : st.IsScheduled i' ⟨j, Nat.lt_of_succ_lt (Nat.lt_of_lt_of_le hj'
          (st.nextOp_le i'))⟩ := Nat.lt_of_succ_lt hj'
      have hold1 : st.IsScheduled i' ⟨j + 1, Nat.lt_of_lt_of_le hj' (st.nextOp_le i')⟩ := hj'
      rw [(step_sched_unchanged_of_old st i hi k hold0).2.2,
        (step_sched_unchanged_of_old st i hi k hold1).2.1]
      exact hinv.lagPrecedence_scheduled i' j hj'
  · rcases step_isScheduled_cases st i hi k h₁ with hold₁ | ⟨h1i, h1j⟩
    · rcases step_isScheduled_cases st i hi k h₂ with hold₂ | ⟨h2i, h2j⟩
      · obtain ⟨hst₁, htm₁, hcmp₁⟩ := step_sched_unchanged_of_old st i hi k hold₁
        obtain ⟨hst₂, htm₂, hcmp₂⟩ := step_sched_unchanged_of_old st i hi k hold₂
        rw [Schedule.execInterval_def, Schedule.execInterval_def, htm₁, hcmp₁, htm₂, hcmp₂]
        exact hinv.capacity_scheduled op₁ op₂ hold₁ hold₂ hne (hst₁.symm.trans (hst.trans hst₂))
      · obtain ⟨hst₁, htm₁, hcmp₁⟩ := step_sched_unchanged_of_old st i hi k hold₁
        rcases op₂ with ⟨i₂, j₂⟩
        dsimp only at h2i h2j hst ⊢
        subst h2i
        have hj₂ : j₂ = jNew := Fin.ext h2j
        subst hj₂
        rw [hst₁, hnew_vals.1] at hst
        rw [Schedule.execInterval_def, Schedule.execInterval_def, htm₁, hcmp₁,
          hnew_vals.2.1, hnew_vals.2.2]
        refine disjoint_Ico_of_le ?_
        calc
          st.sched.completionTime op₁.1 op₁.2
            ≤ st.stationFree (st.sched.station op₁.1 op₁.2) :=
              hinv.completion_le_stationFree op₁.1 op₁.2 hold₁
          _ = st.stationFree k := by rw [hst]
          _ ≤ sNew := le_max_right _ _
    · rcases step_isScheduled_cases st i hi k h₂ with hold₂ | ⟨h2i, h2j⟩
      · obtain ⟨hst₂, htm₂, hcmp₂⟩ := step_sched_unchanged_of_old st i hi k hold₂
        rcases op₁ with ⟨i₁, j₁⟩
        dsimp only at h1i h1j hst ⊢
        subst h1i
        have hj₁ : j₁ = jNew := Fin.ext h1j
        subst hj₁
        rw [hnew_vals.1, hst₂] at hst
        rw [Schedule.execInterval_def, Schedule.execInterval_def, hnew_vals.2.1, hnew_vals.2.2,
          htm₂, hcmp₂]
        refine (disjoint_Ico_of_le ?_).symm
        calc
          st.sched.completionTime op₂.1 op₂.2
            ≤ st.stationFree (st.sched.station op₂.1 op₂.2) :=
              hinv.completion_le_stationFree op₂.1 op₂.2 hold₂
          _ = st.stationFree k := by rw [← hst]
          _ ≤ sNew := le_max_right _ _
      · exfalso
        apply hne
        rcases op₁ with ⟨i₁, j₁⟩
        rcases op₂ with ⟨i₂, j₂⟩
        dsimp only at h1i h1j h2i h2j
        subst h1i; subst h2i
        congr
        exact Fin.ext (h1j.trans h2j.symm)

/-- Soundness of the lag-aware constructive scheduler (`Algorithm 1`): whenever a rollout reaches a
complete state satisfying `Invariant`, its accumulated `Schedule` is fully FJSP-TL feasible. -/
theorem isFeasible_of_complete {st : RolloutState inst} (hinv : st.Invariant)
    (hcomp : st.IsComplete) : st.sched.IsFeasible := by
  have hall : ∀ (i : Fin n) (j : Fin (inst.opCount i)), st.IsScheduled i j := fun i j ↦ by
    unfold IsScheduled
    rw [hcomp i]
    exact j.2
  refine ⟨⟨fun i j ↦ hinv.station_mem i j (hall i j),
      fun i j ↦ hinv.startTime_nonneg i j (hall i j)⟩,
    fun i j hj ↦ ?_,
    fun op₁ op₂ hne hst ↦ hinv.capacity_scheduled op₁ op₂ (hall op₁.1 op₁.2)
      (hall op₂.1 op₂.2) hne hst⟩
  have hj' : j + 1 < st.nextOp i := by rw [hcomp i]; exact hj
  exact hinv.lagPrecedence_scheduled i j hj'

end RolloutState

/-! ### Frozen-Assignment Right-Shift Schedule Repair -/

/-- Execute a list of `(module, compatible station)` dispatch actions sequentially via
`RolloutState.step`, skipping any action whose module has already completed its route. -/
@[expose]
def executeDispatchTrace {n m nOpTypes nStationTypes : ℕ}
    (inst : FJSPInstance n m nOpTypes nStationTypes) :
    RolloutState inst → List (Fin n × Fin m) → RolloutState inst
  | st, [] => st
  | st, (i, k) :: rest =>
    if hi : st.nextOp i < inst.opCount i then
      if k ∈ inst.eligible i ⟨st.nextOp i, hi⟩ then
        executeDispatchTrace inst (st.step i hi k) rest
      else
        executeDispatchTrace inst st rest
    else
      executeDispatchTrace inst st rest

@[simp, grind =]
lemma executeDispatchTrace_nil {n m nOpTypes nStationTypes : ℕ}
    (inst : FJSPInstance n m nOpTypes nStationTypes) (st : RolloutState inst) :
    executeDispatchTrace inst st [] = st := rfl

@[simp, grind =]
lemma executeDispatchTrace_cons {n m nOpTypes nStationTypes : ℕ}
    (inst : FJSPInstance n m nOpTypes nStationTypes) (st : RolloutState inst)
    (i : Fin n) (k : Fin m) (rest : List (Fin n × Fin m)) :
    executeDispatchTrace inst st ((i, k) :: rest) =
      if hi : st.nextOp i < inst.opCount i then
        if k ∈ inst.eligible i ⟨st.nextOp i, hi⟩ then
          executeDispatchTrace inst (st.step i hi k) rest
        else
          executeDispatchTrace inst st rest
      else
        executeDispatchTrace inst st rest := rfl

/-- `executeDispatchTrace` preserves `RolloutState.Invariant` for any dispatch trace. -/
theorem invariant_executeDispatchTrace {n m nOpTypes nStationTypes : ℕ}
    (inst : FJSPInstance n m nOpTypes nStationTypes) (st : RolloutState inst)
    (hinv : st.Invariant) (trace : List (Fin n × Fin m)) :
    (executeDispatchTrace inst st trace).Invariant := by
  induction trace generalizing st with
  | nil => exact hinv
  | cons act rest ih =>
    rcases act with ⟨i, k⟩
    simp only [executeDispatchTrace]
    split_ifs with hi hk
    · exact ih (st.step i hi k) (hinv.step i hi hk)
    · exact ih st hinv
    · exact ih st hinv

/-- Frozen-assignment right-shift repair along an ordered operation sequence `order`: keeps every
operation's station assignment `station i j` fixed and pushes start times forward to
`max(ρ_i, free_{station i j})` under the true post-operation time-lags `inst.lag`. -/
@[expose]
noncomputable def rightShiftRepair {n m nOpTypes nStationTypes : ℕ}
    (inst : FJSPInstance n m nOpTypes nStationTypes)
    (station : ∀ (i : Fin n), Fin (inst.opCount i) → Fin m)
    (order : List (Fin n)) : RolloutState inst :=
  order.foldl
    (fun st i ↦
      if hi : st.nextOp i < inst.opCount i then
        st.step i hi (station i ⟨st.nextOp i, hi⟩)
      else st)
    (RolloutState.init inst)

/-- Right-shift repair preserves the frozen station assignments `station` and produces a
valid FJSP-TL feasible schedule whenever `station` is eligible and `order` schedules all operations
of every module. -/
theorem isFeasible_rightShiftRepair {n m nOpTypes nStationTypes : ℕ}
    (inst : FJSPInstance n m nOpTypes nStationTypes)
    (station : ∀ (i : Fin n), Fin (inst.opCount i) → Fin m)
    (helig : ∀ (i : Fin n) (j : Fin (inst.opCount i)), station i j ∈ inst.eligible i j)
    (order : List (Fin n))
    (hcomp : (rightShiftRepair inst station order).IsComplete) :
    (rightShiftRepair inst station order).sched.IsFeasible ∧
      (rightShiftRepair inst station order).sched.station = station := by
  let stepFn := fun (st : RolloutState inst) (i : Fin n) ↦
    if hi : st.nextOp i < inst.opCount i then
      st.step i hi (station i ⟨st.nextOp i, hi⟩)
    else st
  have hloop : ∀ (l : List (Fin n)) (st : RolloutState inst),
      st.Invariant →
      (∀ (i : Fin n) (j : Fin (inst.opCount i)),
        st.IsScheduled i j → st.sched.station i j = station i j) →
      (l.foldl stepFn st).Invariant ∧
        ∀ (i : Fin n) (j : Fin (inst.opCount i)),
          (l.foldl stepFn st).IsScheduled i j →
          (l.foldl stepFn st).sched.station i j = station i j := by
    intro l
    induction l with
    | nil =>
      intro st hinv hst
      exact ⟨hinv, hst⟩
    | cons i₀ rest ih =>
      intro st hinv hst
      dsimp only [List.foldl, stepFn]
      split_ifs with hi₀
      · apply ih
        · exact hinv.step i₀ hi₀ (helig i₀ ⟨st.nextOp i₀, hi₀⟩)
        · intro i j hsch
          rcases RolloutState.step_isScheduled_cases st i₀ hi₀
              (station i₀ ⟨st.nextOp i₀, hi₀⟩) hsch with hold | ⟨rfl, hjeq⟩
          · rw [(RolloutState.step_sched_unchanged_of_old st i₀ hi₀ _ hold).1]
            exact hst i j hold
          · have hj : j = ⟨st.nextOp i, hi₀⟩ := Fin.ext hjeq
            subst hj
            simp [RolloutState.step]
      · exact ih st hinv hst
  obtain ⟨hinv_end, hst_end⟩ := hloop order (RolloutState.init inst)
    (RolloutState.invariant_init inst)
    (fun _ _ h ↦ (Nat.not_lt_zero _ h).elim)
  refine ⟨RolloutState.isFeasible_of_complete hinv_end hcomp, ?_⟩
  funext i j
  have hsch : (rightShiftRepair inst station order).IsScheduled i j := by
    unfold RolloutState.IsScheduled
    rw [hcomp i]
    exact j.2
  exact hst_end i j hsch

end Papers.arxiv_2607_11725
