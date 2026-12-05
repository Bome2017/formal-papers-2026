module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Scheduling.SingleMachine
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalizations of Logic-Based Benders Decomposition to Blocking RCPSP and Flexible Job Shop

Lean 4 formalization of the generalized LBBD subproblem formulations in Section 7 and
Appendix G of Corentin Juvigny, Antonín Novák, Jan Mandík, and Zdeněk Hanzálek
(*Resource-constrained Project Scheduling with Time-of-Use Energy Tariffs and Machine States: A
Logic-based Benders Decomposition Approach*, `arXiv:2601.06542v2`):

1. **Subproblem 1 — RCPSP with blocking times and total weighted tardiness**:
   `Papers.arxiv_2601_06542.BlockingRCPSPInstance`, real single-task tardiness
   `Papers.arxiv_2601_06542.taskTardinessReal` (defined via `Scheduling.tardiness` from
   `PaperLib.Optimization.Scheduling.SingleMachine`, with exact identification with truncated
   natural subtraction `((C - d : ℕ) : ℝ)`), total weighted tardiness
   `Papers.arxiv_2601_06542.totalWeightedTardiness`, subproblem feasibility
   `Papers.arxiv_2601_06542.IsBlockingSubproblemFeasible`, nonnegativity and finite horizon
   Big-$M$ upper bound `Papers.arxiv_2601_06542.totalWeightedTardiness_le_horizonBound`, forced
   inactivity on blocked intervals `Papers.arxiv_2601_06542.not_active_of_blocked`, and a
   concrete 2-task, 2-resource non-vacuity witness with a blocking interval.
2. **Subproblem 2 — Flexible Job Shop Scheduling Problem (FJSP) disjunctive MILP**:
   `Papers.arxiv_2601_06542.FJSPInstance`, discrete schedule feasibility
   `Papers.arxiv_2601_06542.IsFJSPScheduleFeasible`, discrete makespan
   `Papers.arxiv_2601_06542.fjspMakespan`, the Dauzère-Pérès disjunctive Big-$M$ MILP subproblem
   `Papers.arxiv_2601_06542.IsFJSPDisjunctiveFeasible`, unconditional machine non-overlap
   soundness for arbitrary `M : ℝ`
   (`Papers.arxiv_2601_06542.fjspDisjunctive_nonoverlap_of_same_mach`), makespan upper-bound
   soundness (`Papers.arxiv_2601_06542.fjspMakespan_le_cmax_of_disjunctive`), exact completeness
   under box-valid Big-$M$ (`Papers.arxiv_2601_06542.fjspDisjunctive_of_schedule`), its
   specialization `M ≥ (I.horizon : ℝ)` when eligible completions fit in `I.horizon`
   (`Papers.arxiv_2601_06542.fjspDisjunctive_of_schedule_horizon`), full integer-rounding
   soundness (`Papers.arxiv_2601_06542.schedule_of_fjspDisjunctive`), and exact two-way
   equivalence (`Papers.arxiv_2601_06542.fjspDisjunctive_iff_schedule`) under the
   always-satisfiable Dauzère-Pérès Big-$M$ bound `0 ≤ M` and `h + p_i^k ≤ M`.
3. **Time-indexed monolithic FJSP MILP (Appendix G)**:
   `Papers.arxiv_2601_06542.IsFJSPTimeIndexedFeasible` with 1-indexed start-time variables
   `x : Op → Mach → ℕ → ℝ` and repaired precedence weighting `(t : ℝ) * x j k t`, proving exact
   two-way equivalence with discrete `IsFJSPScheduleFeasible`
   (`Papers.arxiv_2601_06542.fjspTimeIndexed_iff_schedule`), together with a concrete 2-operation,
   2-machine flexible-routing witness simultaneously inhabiting the discrete, disjunctive, and
   time-indexed formulations, plus a counterexample to the unweighted printed precedence sum in
   Appendix G (`Online_supplement.tex:553`).

## Main declarations

- **Blocking RCPSP & weighted tardiness**: `Papers.arxiv_2601_06542.BlockingRCPSPInstance`,
  `Papers.arxiv_2601_06542.taskTardinessReal`,
  `Papers.arxiv_2601_06542.taskTardinessReal_eq_scheduling_tardiness`,
  `Papers.arxiv_2601_06542.taskTardinessReal_eq_nat_sub`,
  `Papers.arxiv_2601_06542.totalWeightedTardiness`, `Papers.arxiv_2601_06542.IsActiveAt`,
  `Papers.arxiv_2601_06542.IsBlockingSubproblemFeasible`,
  `Papers.arxiv_2601_06542.totalWeightedTardiness_nonneg`,
  `Papers.arxiv_2601_06542.totalWeightedTardiness_le_horizonBound`,
  `Papers.arxiv_2601_06542.not_active_of_blocked`,
  `Papers.arxiv_2601_06542.exists_blockingRCPSP_witness_fin2`.
- **Flexible Job Shop discrete & disjunctive MILP**: `Papers.arxiv_2601_06542.FJSPInstance`,
  `Papers.arxiv_2601_06542.IsFJSPScheduleFeasible`, `Papers.arxiv_2601_06542.fjspMakespan`,
  `Papers.arxiv_2601_06542.IsFJSPDisjunctiveFeasible`,
  `Papers.arxiv_2601_06542.fjspDisjunctive_nonoverlap_of_same_mach`,
  `Papers.arxiv_2601_06542.fjspDisjunctive_of_schedule`,
  `Papers.arxiv_2601_06542.fjspDisjunctive_of_schedule_horizon`,
  `Papers.arxiv_2601_06542.schedule_of_fjspDisjunctive`,
  `Papers.arxiv_2601_06542.fjspDisjunctive_iff_schedule`,
  `Papers.arxiv_2601_06542.fjspMakespan_le_cmax_of_disjunctive`.
- **Time-indexed FJSP MILP & equivalence**:
  `Papers.arxiv_2601_06542.IsFJSPTimeIndexedFeasible`,
  `Papers.arxiv_2601_06542.schedule_of_fjspTimeIndexed`,
  `Papers.arxiv_2601_06542.fjspTimeIndexed_of_schedule`,
  `Papers.arxiv_2601_06542.fjspTimeIndexed_iff_schedule`,
  `Papers.arxiv_2601_06542.exists_fjsp_unweighted_precedence_counterexample`,
  `Papers.arxiv_2601_06542.exists_fjsp_models_witness_fin2`.

## Source correspondence

Corresponds to `main_arxiv.tex`, Section 7 and
`Online_supplement.tex`, Appendix G:
- Section 7.1 (`\label{subsection:RCPSP-with-blocking-time}`, `main_arxiv.tex:1471–1484`):
  `BlockingRCPSPInstance`, `taskTardinessReal`, `taskTardinessReal_eq_scheduling_tardiness`,
  `totalWeightedTardiness`, `IsBlockingSubproblemFeasible`, `totalWeightedTardiness_nonneg`,
  `totalWeightedTardiness_le_horizonBound`, `not_active_of_blocked`.
- Section 7.2 (`\label{subsection:fjsp}`, `main_arxiv.tex:1521–1536`): `FJSPInstance`,
  `IsFJSPScheduleFeasible`, `fjspMakespan`, `IsFJSPDisjunctiveFeasible`,
  `fjspDisjunctive_nonoverlap_of_same_mach`, `fjspDisjunctive_of_schedule`,
  `fjspDisjunctive_of_schedule_horizon`, `schedule_of_fjspDisjunctive`,
  `fjspDisjunctive_iff_schedule`, `fjspMakespan_le_cmax_of_disjunctive`.
- Appendix G (`\label{app:FJSP_monolithic_ilp}`, `Online_supplement.tex:543–561`, Eqs.
  `\eqref{eq:fjsp_all_operations_scheduled}`, `\eqref{eq:fjsp_precedences}`,
  `\eqref{eq:fjsp_one_operation_per_machine}`, `\eqref{eq:fjsp_cmax}`):
  `IsFJSPTimeIndexedFeasible`, `schedule_of_fjspTimeIndexed`, `fjspTimeIndexed_of_schedule`,
  `fjspTimeIndexed_iff_schedule`.

## Source formalization notes

In Section 7.1 (`main_arxiv.tex:1471–1484`), `taskTardinessReal` reuses `Scheduling.tardiness`
from `PaperLib.Optimization.Scheduling.SingleMachine`
(`taskTardinessReal_eq_scheduling_tardiness`), matching the continuous tardiness variable
`T_j ≥ max(C_j - d_j, 0)`. In Section 7.2 (`main_arxiv.tex:1530`), the disjunctive MILP writes
`p^m_{pr(i)}` instead of `p^k_{pr(i)}` inside the sum over `k ∈ \mathcal{M}_{pr(i)}`;
`IsFJSPDisjunctiveFeasible` uses `I.procTime u k * α u k`, and `schedule_of_fjspDisjunctive` /
`fjspDisjunctive_iff_schedule` establish exact two-way equivalence with discrete
`IsFJSPScheduleFeasible` via `Nat.floor` rounding of continuous start times `t : Op → ℝ` under the
always-satisfiable Dauzère-Pérès Big-$M$ bound `0 ≤ M` and
`(I.horizon : ℝ) + (I.procTime i k : ℝ) ≤ M`. In
Appendix G (`Online_supplement.tex:552–557`), `\eqref{eq:fjsp_all_operations_scheduled}` (line 552)
was updated in `v2` to `k \in \mathcal{M}_j`, `\eqref{eq:fjsp_precedences}` (line 553) omits
factor `t` in the first sum (counterexample in `exists_fjsp_unweighted_precedence_counterexample`),
and `\eqref{eq:fjsp_cmax}` (line 557) writes `(t + p_j^k) x_{jt}^k ≤ C_{\max}` using 1-indexed
`t = start j + 1`, shifting `C_{\max}` by `+1` relative to `fjspMakespan`.
`IsFJSPTimeIndexedFeasible` formalizes the repaired constraints with `(t : ℝ) * x j k t` and
`((t : ℝ) + (I.procTime j k : ℝ)) * x j k t ≤ cmax`.
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

open Optimization (IsBinary)

/-! ### 1. Subproblem 1: RCPSP with blocking times and total weighted tardiness -/

section BlockingRCPSP

/-- Instance of the RCPSP subproblem with time-variant blocking resource capacities and total
weighted tardiness criterion: finite time `horizon`, distinguished unitary-capacity `energyRes`,
strictly positive task durations `procTime`, due dates `dueDate`, nonnegative tardiness weights
`weight`, positive nominal capacities `nominalCap`, two-level blocking capacities `timeCap` taking
values in `{0, nominalCap k}` (and identically `1` on `energyRes`), time-dependent resource demands
`timeReq`, and task precedence edges `prec : Set (Task × Task)`. -/
@[ext]
structure BlockingRCPSPInstance (Task Res : Type*) where
  /-- Planning horizon length `h`. -/
  horizon : ℕ
  /-- Distinguished energy-intensive resource `R_0` of constant unit capacity. -/
  energyRes : Res
  /-- Non-preemptive processing duration `p_j` of each task `j`. -/
  procTime : Task → ℕ
  /-- Every task has strictly positive processing duration. -/
  procTime_pos : ∀ j : Task, 0 < procTime j
  /-- Due date `d_j` of each task `j`. -/
  dueDate : Task → ℕ
  /-- Nonnegative tardiness penalty weight `w_j` of each task `j`. -/
  weight : Task → ℝ
  /-- Every tardiness penalty weight is nonnegative. -/
  weight_nonneg : ∀ j : Task, 0 ≤ weight j
  /-- Nominal (unblocked) capacity `r_k` of resource `k`. -/
  nominalCap : Res → ℕ
  /-- Every resource has strictly positive nominal capacity. -/
  nominalCap_pos : ∀ k : Res, 0 < nominalCap k
  /-- Time-variant available capacity `\rho_k^{(t)}` of resource `k` during interval `t`. -/
  timeCap : Res → ℕ → ℕ
  /-- At each interval `t`, resource `k` is either blocked (`0`) or at nominal capacity. -/
  timeCap_blocking : ∀ (k : Res) (t : ℕ), timeCap k t = 0 ∨ timeCap k t = nominalCap k
  /-- The energy-intensive resource has constant capacity `1` at every interval. -/
  energyRes_timeCap : ∀ t : ℕ, timeCap energyRes t = 1
  /-- Resource consumption `r_{jk}^{(t)}` of task `j` on resource `k` if active at interval `t`. -/
  timeReq : Task → Res → ℕ → ℕ
  /-- Directed precedence arc set `{(u, v) | u ≺ v}` between tasks. -/
  prec : Set (Task × Task)

/-- Real-valued single-task tardiness `max ((C : ℝ) - (d : ℝ)) 0` for due date `d` and completion
time `C`, reusing `Scheduling.tardiness`. -/
noncomputable def taskTardinessReal (d C : ℕ) : ℝ := Scheduling.tardiness (d : ℝ) (C : ℝ)

lemma taskTardinessReal_def (d C : ℕ) :
    taskTardinessReal d C = max ((C : ℝ) - (d : ℝ)) 0 := by
  rw [taskTardinessReal, Scheduling.tardiness_def, max_comm]

@[simp, grind =] lemma taskTardinessReal_apply (d C : ℕ) :
    taskTardinessReal d C = max ((C : ℝ) - (d : ℝ)) 0 :=
  taskTardinessReal_def d C

/-- `taskTardinessReal d C` agrees definitionally with `Scheduling.tardiness (d : ℝ) (C : ℝ)`. -/
theorem taskTardinessReal_eq_scheduling_tardiness (d C : ℕ) :
    taskTardinessReal d C = Scheduling.tardiness (d : ℝ) (C : ℝ) := rfl

/-- `taskTardinessReal d C` coincides with the real cast of truncated natural subtraction
`((C - d : ℕ) : ℝ)`. -/
theorem taskTardinessReal_eq_nat_sub (d C : ℕ) : taskTardinessReal d C = ((C - d : ℕ) : ℝ) := by
  rw [taskTardinessReal_apply]
  rcases le_or_gt d C with hle | hgt
  · rw [Nat.cast_sub hle, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
  · rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hgt.le))]

/-- Single-task tardiness is nonnegative. -/
theorem taskTardinessReal_nonneg (d C : ℕ) : 0 ≤ taskTardinessReal d C :=
  Scheduling.tardiness_nonneg (d : ℝ) (C : ℝ)

/-- Single-task tardiness is monotone in the completion time `C`. -/
theorem taskTardinessReal_mono_completion (d : ℕ) {C₁ C₂ : ℕ} (hLe : C₁ ≤ C₂) :
    taskTardinessReal d C₁ ≤ taskTardinessReal d C₂ := by
  rw [taskTardinessReal_eq_nat_sub, taskTardinessReal_eq_nat_sub]
  exact_mod_cast Nat.sub_le_sub_right hLe d

/-- Total weighted tardiness objective
`∑ j, I.weight j * taskTardinessReal (I.dueDate j) (σ j + I.procTime j)` for start-time schedule
`σ : Task → ℕ`. -/
noncomputable def totalWeightedTardiness {Task Res : Type*} [Fintype Task]
    (I : BlockingRCPSPInstance Task Res) (σ : Task → ℕ) : ℝ :=
  ∑ j : Task, I.weight j * taskTardinessReal (I.dueDate j) (σ j + I.procTime j)

lemma totalWeightedTardiness_def {Task Res : Type*} [Fintype Task]
    (I : BlockingRCPSPInstance Task Res) (σ : Task → ℕ) :
    totalWeightedTardiness I σ =
      ∑ j : Task, I.weight j * taskTardinessReal (I.dueDate j) (σ j + I.procTime j) := rfl

@[simp, grind =] lemma totalWeightedTardiness_apply {Task Res : Type*} [Fintype Task]
    (I : BlockingRCPSPInstance Task Res) (σ : Task → ℕ) :
    totalWeightedTardiness I σ =
      ∑ j : Task, I.weight j * taskTardinessReal (I.dueDate j) (σ j + I.procTime j) := rfl

/-- Activity predicate for task `j` at discrete interval `t` under start-time schedule `σ`:
`σ j ≤ t ∧ t < σ j + I.procTime j`. -/
def IsActiveAt {Task Res : Type*} (I : BlockingRCPSPInstance Task Res)
    (σ : Task → ℕ) (j : Task) (t : ℕ) : Prop :=
  σ j ≤ t ∧ t < σ j + I.procTime j

lemma isActiveAt_def {Task Res : Type*} (I : BlockingRCPSPInstance Task Res)
    (σ : Task → ℕ) (j : Task) (t : ℕ) :
    IsActiveAt I σ j t = (σ j ≤ t ∧ t < σ j + I.procTime j) := rfl

@[simp, grind =] lemma isActiveAt_iff {Task Res : Type*} {I : BlockingRCPSPInstance Task Res}
    {σ : Task → ℕ} {j : Task} {t : ℕ} :
    IsActiveAt I σ j t ↔ σ j ≤ t ∧ t < σ j + I.procTime j := Iff.rfl

/-- Decidability of `IsActiveAt I σ j t`. -/
instance instDecidableIsActiveAt {Task Res : Type*} (I : BlockingRCPSPInstance Task Res)
    (σ : Task → ℕ) (j : Task) (t : ℕ) : Decidable (IsActiveAt I σ j t) :=
  inferInstanceAs (Decidable (σ j ≤ t ∧ t < σ j + I.procTime j))

/-- Feasibility of start-time schedule `σ : Task → ℕ` for the blocking RCPSP subproblem:
1. every task completes within the scheduling horizon (`σ j + I.procTime j ≤ I.horizon`);
2. every precedence arc `(u, v) ∈ I.prec` is respected (`σ u + I.procTime u ≤ σ v`);
3. at every interval `t < I.horizon`, the cumulative demand of tasks active at `t` on each resource
   `k` does not exceed `I.timeCap k t`. -/
def IsBlockingSubproblemFeasible {Task Res : Type*} [Fintype Task]
    (I : BlockingRCPSPInstance Task Res) (σ : Task → ℕ) : Prop :=
  (∀ j : Task, σ j + I.procTime j ≤ I.horizon) ∧
    (∀ u v : Task, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v) ∧
    ∀ (k : Res) (t : ℕ), t < I.horizon →
      ∑ j ∈ Finset.univ.filter (fun j : Task ↦ IsActiveAt I σ j t),
        I.timeReq j k t ≤ I.timeCap k t

lemma isBlockingSubproblemFeasible_def {Task Res : Type*} [Fintype Task]
    (I : BlockingRCPSPInstance Task Res) (σ : Task → ℕ) :
    IsBlockingSubproblemFeasible I σ =
      ((∀ j : Task, σ j + I.procTime j ≤ I.horizon) ∧
        (∀ u v : Task, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v) ∧
        ∀ (k : Res) (t : ℕ), t < I.horizon →
          ∑ j ∈ Finset.univ.filter (fun j : Task ↦ IsActiveAt I σ j t),
            I.timeReq j k t ≤ I.timeCap k t) := rfl

@[simp, grind =] lemma isBlockingSubproblemFeasible_iff {Task Res : Type*} [Fintype Task]
    {I : BlockingRCPSPInstance Task Res} {σ : Task → ℕ} :
    IsBlockingSubproblemFeasible I σ ↔
      (∀ j : Task, σ j + I.procTime j ≤ I.horizon) ∧
        (∀ u v : Task, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v) ∧
        ∀ (k : Res) (t : ℕ), t < I.horizon →
          ∑ j ∈ Finset.univ.filter (fun j : Task ↦ IsActiveAt I σ j t),
            I.timeReq j k t ≤ I.timeCap k t := Iff.rfl

/-- Total weighted tardiness is always nonnegative. -/
theorem totalWeightedTardiness_nonneg {Task Res : Type*} [Fintype Task]
    (I : BlockingRCPSPInstance Task Res) (σ : Task → ℕ) :
    0 ≤ totalWeightedTardiness I σ :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (I.weight_nonneg j) (taskTardinessReal_nonneg _ _)

/-- Finite Big-$M$ upper bound for LBBD optimality cuts on total weighted tardiness: whenever every
task completes by `I.horizon` (in particular for any feasible subproblem schedule `σ`),
`totalWeightedTardiness I σ` is bounded above by
`∑ j : Task, I.weight j * taskTardinessReal (I.dueDate j) I.horizon`. -/
theorem totalWeightedTardiness_le_horizonBound {Task Res : Type*} [Fintype Task]
    (I : BlockingRCPSPInstance Task Res) {σ : Task → ℕ}
    (hHoriz : ∀ j : Task, σ j + I.procTime j ≤ I.horizon) :
    totalWeightedTardiness I σ ≤
      ∑ j : Task, I.weight j * taskTardinessReal (I.dueDate j) I.horizon :=
  Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left
      (taskTardinessReal_mono_completion (I.dueDate j) (hHoriz j)) (I.weight_nonneg j)

/-- Blocking exclusion: in any feasible schedule `σ` of `I`, if resource `k` is blocked at
interval `t < I.horizon` (`I.timeCap k t = 0`) and task `j` has positive demand
`0 < I.timeReq j k t`, then task `j` cannot be active at interval `t`. -/
theorem not_active_of_blocked {Task Res : Type*} [Fintype Task]
    {I : BlockingRCPSPInstance Task Res} {σ : Task → ℕ}
    (hFeas : IsBlockingSubproblemFeasible I σ) {j : Task} {k : Res} {t : ℕ}
    (ht : t < I.horizon) (hBlocked : I.timeCap k t = 0) (hReqPos : 0 < I.timeReq j k t) :
    ¬ IsActiveAt I σ j t := by
  intro hAct
  have hCap := hFeas.2.2 k t ht
  rw [hBlocked] at hCap
  have hMem : j ∈ Finset.univ.filter (fun j' : Task ↦ IsActiveAt I σ j' t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hAct⟩
  have hSingle := Finset.single_le_sum (f := fun j' : Task ↦ I.timeReq j' k t)
    (fun _ _ ↦ Nat.zero_le _) hMem
  omega

/-- Concrete non-vacuity witness on `Task = Fin 2` and `Res = Fin 2` (`horizon = 4`, blocking
resource `1` at `t = 1` where task `1` requires `2` units, precedence `0 → 1`): schedule
`σ = ![0, 2]` is subproblem-feasible with positive total weighted tardiness `3`, whereas task `1`
is inactive during the blocked interval `t = 1`. -/
theorem exists_blockingRCPSP_witness_fin2 :
    ∃ (I : BlockingRCPSPInstance (Fin 2) (Fin 2)) (σ : Fin 2 → ℕ),
      I.timeCap 1 1 = 0 ∧ 0 < I.timeReq 1 1 1 ∧ IsBlockingSubproblemFeasible I σ ∧
      ¬ IsActiveAt I σ 1 1 ∧ 0 < totalWeightedTardiness I σ := by
  let I : BlockingRCPSPInstance (Fin 2) (Fin 2) := {
    horizon := 4
    energyRes := 0
    procTime := ![1, 2]
    procTime_pos := fun j ↦ by fin_cases j <;> decide
    dueDate := ![1, 1]
    weight := fun j ↦ if j = 0 then 2 else 1
    weight_nonneg := fun j ↦ by fin_cases j <;> norm_num
    nominalCap := ![1, 2]
    nominalCap_pos := fun k ↦ by fin_cases k <;> decide
    timeCap := fun k t ↦ if k = 0 then 1 else if t = 1 then 0 else 2
    timeCap_blocking := fun k t ↦ by
      fin_cases k
      · right; simp
      · by_cases ht : t = 1 <;> simp [ht]
    energyRes_timeCap := fun _ ↦ rfl
    timeReq := fun j k _ ↦ if j = 0 then (if k = 0 then 1 else 0) else (if k = 0 then 0 else 2)
    prec := {(0, 1)}
  }
  let σ : Fin 2 → ℕ := ![0, 2]
  have hFeas : IsBlockingSubproblemFeasible I σ := by
    rw [isBlockingSubproblemFeasible_iff]
    refine ⟨fun j ↦ by fin_cases j <;> decide, fun u v huv ↦ ?_, fun k t ht ↦ ?_⟩
    · rcases Prod.mk.inj (show (u, v) = (0, 1) from huv) with ⟨rfl, rfl⟩; decide
    · fin_cases k <;> interval_cases t <;> decide
  refine ⟨I, σ, rfl, by decide, hFeas,
    not_active_of_blocked (k := (1 : Fin 2)) hFeas (by decide) rfl (by decide), ?_⟩
  rw [totalWeightedTardiness_apply, Fin.sum_univ_two]
  norm_num [I, σ, taskTardinessReal_apply]

end BlockingRCPSP

/-! ### 2. Subproblem 2: Flexible Job Shop Scheduling Problem (disjunctive MILP) -/

section FJSP

/-- Instance of the Flexible Job Shop Scheduling Problem (FJSP) with a distinguished
energy-intensive machine: finite `horizon`, `energyMach`, nonempty eligible machine sets `eligible`
for each operation, strictly positive machine-dependent processing durations `procTime` on eligible
machines, precedence arc set `prec : Set (Op × Op)`, and subset `energyOps : Set Op` of
energy-intensive operations whose start times are fixed by the LBBD master problem. -/
@[ext]
structure FJSPInstance (Op Mach : Type*) where
  /-- Planning horizon length `h`. -/
  horizon : ℕ
  /-- Distinguished energy-intensive machine `k_0`. -/
  energyMach : Mach
  /-- Nonempty set `\mathcal{M}_i` of machines eligible to process operation `i`. -/
  eligible : Op → Finset Mach
  /-- Every operation admits at least one eligible machine. -/
  eligible_nonempty : ∀ i : Op, (eligible i).Nonempty
  /-- Processing duration `p_i^k` of operation `i` when assigned to machine `k`. -/
  procTime : Op → Mach → ℕ
  /-- Processing durations on eligible machines are strictly positive. -/
  procTime_pos : ∀ (i : Op) (k : Mach), k ∈ eligible i → 0 < procTime i k
  /-- Directed precedence arcs `{(u, v) | u ≺ v}` between operations. -/
  prec : Set (Op × Op)
  /-- Subset `\mathcal{J}` of energy-intensive operations linked to the LBBD master problem. -/
  energyOps : Set Op

/-- Discrete feasibility of an FJSP machine assignment `mach : Op → Mach` and start-time schedule
`start : Op → ℕ`:
1. every operation is assigned to an eligible machine (`mach i ∈ I.eligible i`);
2. every operation completes within the horizon (`start i + I.procTime i (mach i) ≤ I.horizon`);
3. every precedence arc `(u, v) ∈ I.prec` is respected
   (`start u + I.procTime u (mach u) ≤ start v`);
4. distinct operations assigned to the same machine do not overlap in time. -/
def IsFJSPScheduleFeasible {Op Mach : Type*} (I : FJSPInstance Op Mach)
    (mach : Op → Mach) (start : Op → ℕ) : Prop :=
  (∀ i : Op, mach i ∈ I.eligible i) ∧
    (∀ i : Op, start i + I.procTime i (mach i) ≤ I.horizon) ∧
    (∀ u v : Op, (u, v) ∈ I.prec → start u + I.procTime u (mach u) ≤ start v) ∧
    ∀ i j : Op, i ≠ j → mach i = mach j →
      start i + I.procTime i (mach i) ≤ start j ∨ start j + I.procTime j (mach j) ≤ start i

lemma isFJSPScheduleFeasible_def {Op Mach : Type*} (I : FJSPInstance Op Mach)
    (mach : Op → Mach) (start : Op → ℕ) :
    IsFJSPScheduleFeasible I mach start =
      ((∀ i : Op, mach i ∈ I.eligible i) ∧
        (∀ i : Op, start i + I.procTime i (mach i) ≤ I.horizon) ∧
        (∀ u v : Op, (u, v) ∈ I.prec → start u + I.procTime u (mach u) ≤ start v) ∧
        ∀ i j : Op, i ≠ j → mach i = mach j →
          start i + I.procTime i (mach i) ≤ start j ∨ start j + I.procTime j (mach j) ≤ start i) :=
  rfl

@[simp, grind =] lemma isFJSPScheduleFeasible_iff {Op Mach : Type*} {I : FJSPInstance Op Mach}
    {mach : Op → Mach} {start : Op → ℕ} :
    IsFJSPScheduleFeasible I mach start ↔
      (∀ i : Op, mach i ∈ I.eligible i) ∧
        (∀ i : Op, start i + I.procTime i (mach i) ≤ I.horizon) ∧
        (∀ u v : Op, (u, v) ∈ I.prec → start u + I.procTime u (mach u) ≤ start v) ∧
        ∀ i j : Op, i ≠ j → mach i = mach j →
          start i + I.procTime i (mach i) ≤ start j ∨ start j + I.procTime j (mach j) ≤ start i :=
  Iff.rfl

/-- Discrete makespan `C_{\max}` of an FJSP schedule `(mach, start)` over a finite operation set
`Op`, defined as `Finset.univ.sup (fun i ↦ start i + I.procTime i (mach i))` (defaulting to `0`
when `Op` is empty). -/
def fjspMakespan {Op Mach : Type*} [Fintype Op] (I : FJSPInstance Op Mach)
    (mach : Op → Mach) (start : Op → ℕ) : ℕ :=
  Finset.univ.sup fun i : Op ↦ start i + I.procTime i (mach i)

lemma fjspMakespan_def {Op Mach : Type*} [Fintype Op] (I : FJSPInstance Op Mach)
    (mach : Op → Mach) (start : Op → ℕ) :
    fjspMakespan I mach start = Finset.univ.sup fun i : Op ↦ start i + I.procTime i (mach i) := rfl

@[simp, grind =] lemma fjspMakespan_apply {Op Mach : Type*} [Fintype Op] (I : FJSPInstance Op Mach)
    (mach : Op → Mach) (start : Op → ℕ) :
    fjspMakespan I mach start = Finset.univ.sup fun i : Op ↦ start i + I.procTime i (mach i) := rfl

/-- Every operation's completion time is bounded above by `fjspMakespan I mach start`. -/
theorem completion_le_fjspMakespan {Op Mach : Type*} [Fintype Op] (I : FJSPInstance Op Mach)
    (mach : Op → Mach) (start : Op → ℕ) (i : Op) :
    start i + I.procTime i (mach i) ≤ fjspMakespan I mach start :=
  Finset.le_sup (f := fun i' : Op ↦ start i' + I.procTime i' (mach i')) (Finset.mem_univ i)

/-- If every operation completes by `B`, then `fjspMakespan I mach start ≤ B`. -/
theorem fjspMakespan_le {Op Mach : Type*} [Fintype Op] (I : FJSPInstance Op Mach)
    (mach : Op → Mach) (start : Op → ℕ) {B : ℕ}
    (hB : ∀ i : Op, start i + I.procTime i (mach i) ≤ B) :
    fjspMakespan I mach start ≤ B :=
  Finset.sup_le fun i _ ↦ hB i

/-- Feasibility of the Dauzère-Pérès disjunctive Big-$M$ MILP subproblem for FJSP with fixed
energy-intensive operation start times `fixedStart : Op → ℕ`:
- `α i k` is binary for `k ∈ I.eligible i` and sums to `1` across `I.eligible i`;
- `β i j` is binary for all `i, j : Op`;
- `0 ≤ t i` and `0 ≤ cmax`;
- precedence constraints `t u + ∑ k ∈ I.eligible u, p_u^k * α u k ≤ t v` hold for `(u, v) ∈ I.prec`;
- disjunctive Big-$M$ machine sequencing constraints hold for `i ≠ j` and
  `k ∈ I.eligible i ∩ I.eligible j`;
- makespan epigraph constraints `t i + ∑ k ∈ I.eligible i, p_i^k * α i k ≤ cmax` hold for all `i`;
- energy-intensive operations `j ∈ I.energyOps` have fixed start times `t j = (fixedStart j : ℝ)`.
-/
def IsFJSPDisjunctiveFeasible {Op Mach : Type*} [DecidableEq Mach]
    (I : FJSPInstance Op Mach) (M : ℝ)
    (α : Op → Mach → ℝ) (β : Op → Op → ℝ) (t : Op → ℝ) (cmax : ℝ)
    (fixedStart : Op → ℕ) : Prop :=
  (∀ i : Op, ∀ k ∈ I.eligible i, IsBinary (α i k)) ∧
    (∀ i : Op, ∑ k ∈ I.eligible i, α i k = 1) ∧
    (∀ i j : Op, IsBinary (β i j)) ∧
    (∀ i : Op, 0 ≤ t i) ∧
    0 ≤ cmax ∧
    (∀ u v : Op, (u, v) ∈ I.prec →
      t u + ∑ k ∈ I.eligible u, (I.procTime u k : ℝ) * α u k ≤ t v) ∧
    (∀ i j : Op, i ≠ j → ∀ k ∈ I.eligible i ∩ I.eligible j,
      t j + (I.procTime j k : ℝ) - M * (2 - α i k - α j k + β i j) ≤ t i) ∧
    (∀ i j : Op, i ≠ j → ∀ k ∈ I.eligible i ∩ I.eligible j,
      t i + (I.procTime i k : ℝ) - M * (3 - α i k - α j k - β i j) ≤ t j) ∧
    (∀ i : Op, t i + ∑ k ∈ I.eligible i, (I.procTime i k : ℝ) * α i k ≤ cmax) ∧
    ∀ j ∈ I.energyOps, t j = (fixedStart j : ℝ)

lemma isFJSPDisjunctiveFeasible_def {Op Mach : Type*} [DecidableEq Mach]
    (I : FJSPInstance Op Mach) (M : ℝ)
    (α : Op → Mach → ℝ) (β : Op → Op → ℝ) (t : Op → ℝ) (cmax : ℝ)
    (fixedStart : Op → ℕ) :
    IsFJSPDisjunctiveFeasible I M α β t cmax fixedStart =
      ((∀ i : Op, ∀ k ∈ I.eligible i, IsBinary (α i k)) ∧
        (∀ i : Op, ∑ k ∈ I.eligible i, α i k = 1) ∧
        (∀ i j : Op, IsBinary (β i j)) ∧
        (∀ i : Op, 0 ≤ t i) ∧
        0 ≤ cmax ∧
        (∀ u v : Op, (u, v) ∈ I.prec →
          t u + ∑ k ∈ I.eligible u, (I.procTime u k : ℝ) * α u k ≤ t v) ∧
        (∀ i j : Op, i ≠ j → ∀ k ∈ I.eligible i ∩ I.eligible j,
          t j + (I.procTime j k : ℝ) - M * (2 - α i k - α j k + β i j) ≤ t i) ∧
        (∀ i j : Op, i ≠ j → ∀ k ∈ I.eligible i ∩ I.eligible j,
          t i + (I.procTime i k : ℝ) - M * (3 - α i k - α j k - β i j) ≤ t j) ∧
        (∀ i : Op, t i + ∑ k ∈ I.eligible i, (I.procTime i k : ℝ) * α i k ≤ cmax) ∧
        ∀ j ∈ I.energyOps, t j = (fixedStart j : ℝ)) := rfl

@[simp, grind =] lemma isFJSPDisjunctiveFeasible_iff {Op Mach : Type*} [DecidableEq Mach]
    {I : FJSPInstance Op Mach} {M : ℝ}
    {α : Op → Mach → ℝ} {β : Op → Op → ℝ} {t : Op → ℝ} {cmax : ℝ}
    {fixedStart : Op → ℕ} :
    IsFJSPDisjunctiveFeasible I M α β t cmax fixedStart ↔
      (∀ i : Op, ∀ k ∈ I.eligible i, IsBinary (α i k)) ∧
        (∀ i : Op, ∑ k ∈ I.eligible i, α i k = 1) ∧
        (∀ i j : Op, IsBinary (β i j)) ∧
        (∀ i : Op, 0 ≤ t i) ∧
        0 ≤ cmax ∧
        (∀ u v : Op, (u, v) ∈ I.prec →
          t u + ∑ k ∈ I.eligible u, (I.procTime u k : ℝ) * α u k ≤ t v) ∧
        (∀ i j : Op, i ≠ j → ∀ k ∈ I.eligible i ∩ I.eligible j,
          t j + (I.procTime j k : ℝ) - M * (2 - α i k - α j k + β i j) ≤ t i) ∧
        (∀ i j : Op, i ≠ j → ∀ k ∈ I.eligible i ∩ I.eligible j,
          t i + (I.procTime i k : ℝ) - M * (3 - α i k - α j k - β i j) ≤ t j) ∧
        (∀ i : Op, t i + ∑ k ∈ I.eligible i, (I.procTime i k : ℝ) * α i k ≤ cmax) ∧
        ∀ j ∈ I.energyOps, t j = (fixedStart j : ℝ) := Iff.rfl

/-- Unconditional machine non-overlap soundness of the disjunctive MILP: for **every** scalar
`M : ℝ`, if distinct operations `i ≠ j` are both assigned to machine
`k ∈ I.eligible i ∩ I.eligible j` (`α i k = 1` and `α j k = 1`), then binary `β i j` forces either
`t j + (I.procTime j k : ℝ) ≤ t i` (when `β i j = 0`) or `t i + (I.procTime i k : ℝ) ≤ t j`
(when `β i j = 1`). -/
theorem fjspDisjunctive_nonoverlap_of_same_mach {Op Mach : Type*} [DecidableEq Mach]
    {I : FJSPInstance Op Mach} {M : ℝ}
    {α : Op → Mach → ℝ} {β : Op → Op → ℝ} {t : Op → ℝ} {cmax : ℝ} {fixedStart : Op → ℕ}
    (hFeas : IsFJSPDisjunctiveFeasible I M α β t cmax fixedStart)
    {i j : Op} (hij : i ≠ j) {k : Mach} (hk : k ∈ I.eligible i ∩ I.eligible j)
    (hαi : α i k = 1) (hαj : α j k = 1) :
    t j + (I.procTime j k : ℝ) ≤ t i ∨ t i + (I.procTime i k : ℝ) ≤ t j := by
  have hDisj1 := hFeas.2.2.2.2.2.2.1 i j hij k hk
  have hDisj2 := hFeas.2.2.2.2.2.2.2.1 i j hij k hk
  rcases hFeas.2.2.1 i j with hβ0 | hβ1
  · left; rw [hαi, hαj, hβ0] at hDisj1; linarith
  · right; rw [hαi, hαj, hβ1] at hDisj2; linarith

/-- Makespan upper-bound soundness of the disjunctive MILP: if `α` encodes a discrete machine
assignment `mach : Op → Mach` (`mach i ∈ I.eligible i` and `α i (mach i) = 1`), then `cmax` bounds
every operation's completion time `t i + (I.procTime i (mach i) : ℝ)` from above; if moreover
`(start i : ℝ) ≤ t i` for all `i`, then `(fjspMakespan I mach start : ℝ) ≤ cmax`. -/
theorem fjspMakespan_le_cmax_of_disjunctive {Op Mach : Type*} [Fintype Op] [DecidableEq Mach]
    {I : FJSPInstance Op Mach} {M : ℝ}
    {α : Op → Mach → ℝ} {β : Op → Op → ℝ} {t : Op → ℝ} {cmax : ℝ}
    {fixedStart : Op → ℕ} {mach : Op → Mach} {start : Op → ℕ}
    (hFeas : IsFJSPDisjunctiveFeasible I M α β t cmax fixedStart)
    (hMachElig : ∀ i : Op, mach i ∈ I.eligible i)
    (hαMach : ∀ i : Op, α i (mach i) = 1)
    (hStartLe : ∀ i : Op, (start i : ℝ) ≤ t i) :
    (∀ i : Op, t i + (I.procTime i (mach i) : ℝ) ≤ cmax) ∧
      (fjspMakespan I mach start : ℝ) ≤ cmax := by
  have hComp : ∀ i : Op, t i + (I.procTime i (mach i) : ℝ) ≤ cmax := fun i ↦ by
    have hSingle := Finset.single_le_sum
      (f := fun k ↦ (I.procTime i k : ℝ) * α i k)
      (fun k hk ↦ mul_nonneg (Nat.cast_nonneg _) (hFeas.1 i k hk).nonneg) (hMachElig i)
    rw [hαMach i, mul_one] at hSingle
    linarith [hFeas.2.2.2.2.2.2.2.2.1 i]
  refine ⟨hComp, ?_⟩
  by_cases hNe : (Finset.univ : Finset Op).Nonempty
  · obtain ⟨i₀, _, hi₀Sup⟩ :=
      Finset.exists_mem_eq_sup Finset.univ hNe (fun i : Op ↦ start i + I.procTime i (mach i))
    rw [fjspMakespan_apply, hi₀Sup, Nat.cast_add]
    linarith [hStartLe i₀, hComp i₀]
  · rw [Finset.not_nonempty_iff_eq_empty] at hNe
    rw [fjspMakespan_apply, hNe, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    exact hFeas.2.2.2.2.1

private lemma bigM_disj_lower {sA sB dur M a1 a2 b : ℝ}
    (hsA : 0 ≤ sA) (hBnd : sB + dur ≤ M) (hM : 0 ≤ M)
    (ha1 : IsBinary a1) (ha2 : IsBinary a2) (hb : 0 ≤ b)
    (hNotBoth : ¬ (a1 = 1 ∧ a2 = 1)) :
    sB + dur - M * (2 - a1 - a2 + b) ≤ sA := by
  rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
  · nlinarith
  · nlinarith
  · nlinarith
  · exact (hNotBoth ⟨rfl, rfl⟩).elim

private lemma bigM_disj_upper {sA sB dur M a1 a2 b : ℝ}
    (hsB : 0 ≤ sB) (hBnd : sA + dur ≤ M) (hM : 0 ≤ M)
    (ha1 : IsBinary a1) (ha2 : IsBinary a2) (hb : b ≤ 1)
    (hNotBoth : ¬ (a1 = 1 ∧ a2 = 1)) :
    sA + dur - M * (3 - a1 - a2 - b) ≤ sB := by
  rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
  · nlinarith
  · nlinarith
  · nlinarith
  · exact (hNotBoth ⟨rfl, rfl⟩).elim

private lemma fjspDisjunctive_of_schedule_with_cmax {Op Mach : Type*} [DecidableEq Mach]
    {I : FJSPInstance Op Mach} {mach : Op → Mach} {start fixedStart : Op → ℕ}
    (hSched : IsFJSPScheduleFeasible I mach start)
    (hFixed : ∀ j ∈ I.energyOps, start j = fixedStart j)
    {M cmax : ℝ} (hMNonneg : 0 ≤ M)
    (hM : ∀ i : Op, ∀ k ∈ I.eligible i, (start i : ℝ) + (I.procTime i k : ℝ) ≤ M)
    (hcmaxNonneg : 0 ≤ cmax)
    (hcmax : ∀ i : Op, (start i : ℝ) + (I.procTime i (mach i) : ℝ) ≤ cmax) :
    IsFJSPDisjunctiveFeasible I M
      (fun i k ↦ if k = mach i then 1 else 0)
      (fun i j ↦ if start i ≤ start j then 1 else 0)
      (fun i ↦ (start i : ℝ)) cmax fixedStart := by
  let α : Op → Mach → ℝ := fun i k ↦ if k = mach i then 1 else 0
  let β : Op → Op → ℝ := fun i j ↦ if start i ≤ start j then 1 else 0
  let t : Op → ℝ := fun i ↦ (start i : ℝ)
  have hDurSum : ∀ i : Op,
      ∑ k ∈ I.eligible i, (I.procTime i k : ℝ) * α i k = (I.procTime i (mach i) : ℝ) :=
    fun i ↦ by simp [α, hSched.1 i]
  change IsFJSPDisjunctiveFeasible I M α β t cmax fixedStart
  rw [isFJSPDisjunctiveFeasible_iff]
  refine ⟨fun i k _ ↦ Optimization.isBinary_ite (k = mach i),
    fun i ↦ by simp [α, hSched.1 i],
    fun i j ↦ Optimization.isBinary_ite (start i ≤ start j),
    fun i ↦ Nat.cast_nonneg (start i), hcmaxNonneg, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv; rw [hDurSum u]; dsimp [t]; exact_mod_cast hSched.2.2.1 u v huv
  · intro i j hij k hk
    have hkJ : k ∈ I.eligible j := (Finset.mem_inter.mp hk).2
    by_cases hBoth : k = mach i ∧ k = mach j
    · rcases hBoth with ⟨hki, hkj⟩
      have hαi1 : α i k = 1 := by simp [α, hki]
      have hαj1 : α j k = 1 := by simp [α, hkj]
      rcases hSched.2.2.2 i j hij (hki.symm.trans hkj) with hIJ | hJI
      · have hβ1 : β i j = 1 := by simp [β, le_trans (Nat.le_add_right _ _) hIJ]
        rw [hαi1, hαj1, hβ1]; dsimp [t]
        linarith [hM j k hkJ, Nat.cast_nonneg (α := ℝ) (start i)]
      · have hPosJ : 0 < I.procTime j (mach j) := I.procTime_pos j (mach j) (hSched.1 j)
        have hβ0 : β i j = 0 := by simp [β, show ¬ start i ≤ start j by omega]
        have hCast : (start j : ℝ) + (I.procTime j k : ℝ) ≤ (start i : ℝ) := by
          rw [hkj]; exact_mod_cast hJI
        rw [hαi1, hαj1, hβ0]; dsimp [t]; linarith
    · refine bigM_disj_lower (Nat.cast_nonneg _) (hM j k hkJ) hMNonneg
        (Optimization.isBinary_ite _) (Optimization.isBinary_ite _)
        (Optimization.isBinary_ite _).nonneg fun ⟨h1, h2⟩ ↦ hBoth ?_
      dsimp [α] at h1 h2
      split_ifs at h1 with hki
      · split_ifs at h2 with hkj
        · exact ⟨hki, hkj⟩
        · norm_num at h2
      · norm_num at h1
  · intro i j hij k hk
    have hkI : k ∈ I.eligible i := (Finset.mem_inter.mp hk).1
    by_cases hBoth : k = mach i ∧ k = mach j
    · rcases hBoth with ⟨hki, hkj⟩
      have hαi1 : α i k = 1 := by simp [α, hki]
      have hαj1 : α j k = 1 := by simp [α, hkj]
      rcases hSched.2.2.2 i j hij (hki.symm.trans hkj) with hIJ | hJI
      · have hβ1 : β i j = 1 := by simp [β, le_trans (Nat.le_add_right _ _) hIJ]
        have hCast : (start i : ℝ) + (I.procTime i k : ℝ) ≤ (start j : ℝ) := by
          rw [hki]; exact_mod_cast hIJ
        rw [hαi1, hαj1, hβ1]; dsimp [t]; linarith
      · have hPosJ : 0 < I.procTime j (mach j) := I.procTime_pos j (mach j) (hSched.1 j)
        have hβ0 : β i j = 0 := by simp [β, show ¬ start i ≤ start j by omega]
        rw [hαi1, hαj1, hβ0]; dsimp [t]
        linarith [hM i k hkI, Nat.cast_nonneg (α := ℝ) (start j)]
    · refine bigM_disj_upper (Nat.cast_nonneg _) (hM i k hkI) hMNonneg
        (Optimization.isBinary_ite _) (Optimization.isBinary_ite _)
        (Optimization.isBinary_ite _).le_one fun ⟨h1, h2⟩ ↦ hBoth ?_
      dsimp [α] at h1 h2
      split_ifs at h1 with hki
      · split_ifs at h2 with hkj
        · exact ⟨hki, hkj⟩
        · norm_num at h2
      · norm_num at h1
  · intro i
    rw [hDurSum i]; exact hcmax i
  · intro j hj; dsimp [t]; exact_mod_cast hFixed j hj

/-- Completeness of the disjunctive FJSP MILP: for any discrete feasible FJSP schedule
`(mach, start)` matching `fixedStart` on `I.energyOps` and any Big-$M$ constant `0 ≤ M` satisfying
`(start i : ℝ) + (I.procTime i k : ℝ) ≤ M` for all `i : Op` and `k ∈ I.eligible i`, setting
`α i k = if k = mach i then 1 else 0`, `β i j = if start i ≤ start j then 1 else 0`,
`t i = (start i : ℝ)`, and `cmax = (fjspMakespan I mach start : ℝ)` satisfies all disjunctive MILP
constraints. -/
theorem fjspDisjunctive_of_schedule {Op Mach : Type*} [Fintype Op] [DecidableEq Mach]
    {I : FJSPInstance Op Mach} {mach : Op → Mach} {start fixedStart : Op → ℕ}
    (hSched : IsFJSPScheduleFeasible I mach start)
    (hFixed : ∀ j ∈ I.energyOps, start j = fixedStart j)
    {M : ℝ} (hMNonneg : 0 ≤ M)
    (hM : ∀ i : Op, ∀ k ∈ I.eligible i, (start i : ℝ) + (I.procTime i k : ℝ) ≤ M) :
    let α : Op → Mach → ℝ := fun i k ↦ if k = mach i then 1 else 0
    let β : Op → Op → ℝ := fun i j ↦ if start i ≤ start j then 1 else 0
    let t : Op → ℝ := fun i ↦ (start i : ℝ)
    let cmax : ℝ := (fjspMakespan I mach start : ℝ)
    IsFJSPDisjunctiveFeasible I M α β t cmax fixedStart :=
  fjspDisjunctive_of_schedule_with_cmax hSched hFixed hMNonneg hM (Nat.cast_nonneg _)
    fun i ↦ by exact_mod_cast completion_le_fjspMakespan I mach start i

/-- Horizon Big-$M$ specialization: whenever `start i + I.procTime i k ≤ I.horizon` across all
eligible machine assignments `k ∈ I.eligible i`, any `M ≥ (I.horizon : ℝ)` suffices in
`fjspDisjunctive_of_schedule`. -/
theorem fjspDisjunctive_of_schedule_horizon {Op Mach : Type*} [Fintype Op] [DecidableEq Mach]
    {I : FJSPInstance Op Mach} {mach : Op → Mach} {start fixedStart : Op → ℕ}
    (hSched : IsFJSPScheduleFeasible I mach start)
    (hEligHoriz : ∀ i : Op, ∀ k ∈ I.eligible i, start i + I.procTime i k ≤ I.horizon)
    (hFixed : ∀ j ∈ I.energyOps, start j = fixedStart j)
    {M : ℝ} (hM : (I.horizon : ℝ) ≤ M) :
    let α : Op → Mach → ℝ := fun i k ↦ if k = mach i then 1 else 0
    let β : Op → Op → ℝ := fun i j ↦ if start i ≤ start j then 1 else 0
    let t : Op → ℝ := fun i ↦ (start i : ℝ)
    let cmax : ℝ := (fjspMakespan I mach start : ℝ)
    IsFJSPDisjunctiveFeasible I M α β t cmax fixedStart := by
  refine fjspDisjunctive_of_schedule hSched hFixed ((Nat.cast_nonneg I.horizon).trans hM)
    fun i k hk ↦ ?_
  have hNat : (start i : ℝ) + (I.procTime i k : ℝ) ≤ (I.horizon : ℝ) := by
    exact_mod_cast hEligHoriz i k hk
  exact hNat.trans hM

private lemma schedule_of_fjspDisjunctive_aux {Op Mach : Type*} [DecidableEq Mach]
    {I : FJSPInstance Op Mach} {M : ℝ}
    {α : Op → Mach → ℝ} {β : Op → Op → ℝ} {t : Op → ℝ} {cmax : ℝ}
    {fixedStart : Op → ℕ}
    (hFeas : IsFJSPDisjunctiveFeasible I M α β t cmax fixedStart)
    (hcmax : cmax ≤ (I.horizon : ℝ)) :
    ∃ (mach : Op → Mach) (start : Op → ℕ),
      IsFJSPScheduleFeasible I mach start ∧
      (∀ i : Op, α i (mach i) = 1) ∧
      (∀ i : Op, (start i : ℝ) ≤ t i) ∧
      ∀ j ∈ I.energyOps, start j = fixedStart j := by
  classical
  have hExMach : ∀ i : Op, ∃ k ∈ I.eligible i, α i k = 1 := fun i ↦ by
    by_contra hNone
    push Not at hNone
    have hZero : ∑ k ∈ I.eligible i, α i k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ (hFeas.1 i k hk).eq_zero_of_ne_one (hNone k hk)
    linarith [hFeas.2.1 i]
  choose mach hMachElig hαMach using hExMach
  let start : Op → ℕ := fun i ↦ Nat.floor (t i)
  have hStartLe : ∀ i : Op, (start i : ℝ) ≤ t i :=
    fun i ↦ Nat.floor_le (hFeas.2.2.2.1 i)
  have hDurLe : ∀ i : Op,
      (I.procTime i (mach i) : ℝ) ≤ ∑ k ∈ I.eligible i, (I.procTime i k : ℝ) * α i k :=
    fun i ↦ by
      have hSingle := Finset.single_le_sum
        (f := fun k ↦ (I.procTime i k : ℝ) * α i k)
        (fun k hk ↦ mul_nonneg (Nat.cast_nonneg _) (hFeas.1 i k hk).nonneg) (hMachElig i)
      rwa [hαMach i, mul_one] at hSingle
  refine ⟨mach, start, ⟨hMachElig, ?_, ?_, ?_⟩, hαMach, hStartLe, ?_⟩
  · intro i
    have hReal : ((start i + I.procTime i (mach i) : ℕ) : ℝ) ≤ (I.horizon : ℝ) := by
      rw [Nat.cast_add]
      linarith [hStartLe i, hDurLe i, hFeas.2.2.2.2.2.2.2.2.1 i, hcmax]
    exact Nat.cast_le.mp hReal
  · intro u v huv
    have hReal : ((start u + I.procTime u (mach u) : ℕ) : ℝ) ≤ t v := by
      rw [Nat.cast_add]
      linarith [hStartLe u, hDurLe u, hFeas.2.2.2.2.2.1 u v huv]
    exact Nat.le_floor hReal
  · intro i j hij hSame
    let k := mach i
    have hk : k ∈ I.eligible i ∩ I.eligible j :=
      Finset.mem_inter.mpr ⟨hMachElig i, by dsimp [k]; rw [hSame]; exact hMachElig j⟩
    have hαi : α i k = 1 := hαMach i
    have hαj : α j k = 1 := by dsimp [k]; rw [hSame]; exact hαMach j
    rcases fjspDisjunctive_nonoverlap_of_same_mach hFeas hij hk hαi hαj with hJI | hIJ
    · right
      have hReal : ((start j + I.procTime j (mach j) : ℕ) : ℝ) ≤ t i := by
        rw [Nat.cast_add, ← hSame]
        linarith [hStartLe j]
      exact Nat.le_floor hReal
    · left
      have hReal : ((start i + I.procTime i (mach i) : ℕ) : ℝ) ≤ t j := by
        rw [Nat.cast_add]
        linarith [hStartLe i]
      exact Nat.le_floor hReal
  · intro j hj
    dsimp [start]
    rw [hFeas.2.2.2.2.2.2.2.2.2 j hj, Nat.floor_natCast]

/-- Soundness of the disjunctive FJSP MILP via integer start-time rounding: for arbitrary `M : ℝ`,
any feasible solution `(α, β, t, cmax)` of `IsFJSPDisjunctiveFeasible I M α β t cmax fixedStart`
with `cmax ≤ (I.horizon : ℝ)` induces a discrete feasible schedule `(mach, start)` with
`start i = Nat.floor (t i)` satisfying `IsFJSPScheduleFeasible I mach start`,
`α i (mach i) = 1`, `(start i : ℝ) ≤ t i`, `start j = fixedStart j` for `j ∈ I.energyOps`, and
`(fjspMakespan I mach start : ℝ) ≤ cmax`. -/
theorem schedule_of_fjspDisjunctive {Op Mach : Type*} [Fintype Op] [DecidableEq Mach]
    {I : FJSPInstance Op Mach} {M : ℝ}
    {α : Op → Mach → ℝ} {β : Op → Op → ℝ} {t : Op → ℝ} {cmax : ℝ}
    {fixedStart : Op → ℕ}
    (hFeas : IsFJSPDisjunctiveFeasible I M α β t cmax fixedStart)
    (hcmax : cmax ≤ (I.horizon : ℝ)) :
    ∃ (mach : Op → Mach) (start : Op → ℕ),
      IsFJSPScheduleFeasible I mach start ∧
      (∀ i : Op, α i (mach i) = 1) ∧
      (∀ i : Op, (start i : ℝ) ≤ t i) ∧
      (∀ j ∈ I.energyOps, start j = fixedStart j) ∧
      (fjspMakespan I mach start : ℝ) ≤ cmax := by
  obtain ⟨mach, start, hSched, hαMach, hStartLe, hFixed⟩ :=
    schedule_of_fjspDisjunctive_aux hFeas hcmax
  exact ⟨mach, start, hSched, hαMach, hStartLe, hFixed,
    (fjspMakespan_le_cmax_of_disjunctive hFeas hSched.1 hαMach hStartLe).2⟩

/-- Exact two-way equivalence between feasibility of the disjunctive FJSP MILP within horizon
bound `cmax ≤ (I.horizon : ℝ)` and existence of a discrete feasible schedule `(mach, start)`
matching `fixedStart` on `I.energyOps`, under the always-satisfiable Dauzère-Pérès Big-$M$ bound
`0 ≤ M` and `(I.horizon : ℝ) + (I.procTime i k : ℝ) ≤ M` for all `i : Op` and
`k ∈ I.eligible i`. -/
theorem fjspDisjunctive_iff_schedule {Op Mach : Type*} [DecidableEq Mach]
    (I : FJSPInstance Op Mach) (fixedStart : Op → ℕ) {M : ℝ}
    (hMNonneg : 0 ≤ M)
    (hM : ∀ i : Op, ∀ k ∈ I.eligible i, (I.horizon : ℝ) + (I.procTime i k : ℝ) ≤ M) :
    (∃ (α : Op → Mach → ℝ) (β : Op → Op → ℝ) (t : Op → ℝ) (cmax : ℝ),
      IsFJSPDisjunctiveFeasible I M α β t cmax fixedStart ∧ cmax ≤ (I.horizon : ℝ)) ↔
      ∃ (mach : Op → Mach) (start : Op → ℕ),
        IsFJSPScheduleFeasible I mach start ∧ ∀ j ∈ I.energyOps, start j = fixedStart j := by
  constructor
  · rintro ⟨_, _, _, _, hFeas, hcmax⟩
    obtain ⟨mach, start, hSched, _, _, hFixed⟩ := schedule_of_fjspDisjunctive_aux hFeas hcmax
    exact ⟨mach, start, hSched, hFixed⟩
  · rintro ⟨mach, start, hSched, hFixed⟩
    refine ⟨fun i k ↦ if k = mach i then 1 else 0,
      fun i j ↦ if start i ≤ start j then 1 else 0,
      fun i ↦ (start i : ℝ), (I.horizon : ℝ),
      fjspDisjunctive_of_schedule_with_cmax hSched hFixed hMNonneg
        (fun i k hk ↦ ?_)
        (Nat.cast_nonneg I.horizon)
        (fun i ↦ by exact_mod_cast hSched.2.1 i),
      le_rfl⟩
    have hStartHoriz : (start i : ℝ) ≤ (I.horizon : ℝ) := by
      exact_mod_cast le_trans (Nat.le_add_right _ _) (hSched.2.1 i)
    exact (add_le_add hStartHoriz le_rfl).trans (hM i k hk)

/-! ### 3. Time-indexed monolithic FJSP MILP (Appendix G) -/

/-- Feasibility of the 1-indexed time-indexed FJSP MILP (Appendix G, `Online_supplement.tex`,
with repaired precedence constraint including factor `(t : ℝ)` in the successor start-time sum):
- `x j k t` is binary for `j : Op`, `k ∈ I.eligible j`, `t ∈ Finset.Icc 1 I.horizon`;
- `∑ t ∈ Icc 1 I.horizon, ∑ k ∈ I.eligible j, x j k t = 1` for every `j : Op`;
- repaired precedence: for `(u, v) ∈ I.prec`,
  `∑ t, ∑ k ∈ I.eligible u, (t + p_u^k) * x u k t ≤ ∑ t, ∑ k ∈ I.eligible v, t * x v k t`;
- machine capacity: for every `k : Mach` and `t ∈ Finset.Icc 1 I.horizon`,
  `∑ j ∈ {j | k ∈ I.eligible j}, ∑ l ∈ Finset.Icc (max 1 (t + 1 - p_j^k)) t, x j k l ≤ 1`;
- makespan epigraph: for every `j : Op`,
  `∑ t ∈ Icc 1 I.horizon, ∑ k ∈ I.eligible j, (t + p_j^k) * x j k t ≤ cmax`. -/
def IsFJSPTimeIndexedFeasible {Op Mach : Type*} [Fintype Op] [DecidableEq Mach]
    (I : FJSPInstance Op Mach) (x : Op → Mach → ℕ → ℝ) (cmax : ℝ) : Prop :=
  (∀ j : Op, ∀ k ∈ I.eligible j, ∀ t ∈ Finset.Icc 1 I.horizon, IsBinary (x j k t)) ∧
    (∀ j : Op, ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible j, x j k t = 1) ∧
    (∀ u v : Op, (u, v) ∈ I.prec →
      ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible u,
          ((t : ℝ) + (I.procTime u k : ℝ)) * x u k t ≤
        ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible v, (t : ℝ) * x v k t) ∧
    (∀ (k : Mach) (t : ℕ), t ∈ Finset.Icc 1 I.horizon →
      ∑ j ∈ Finset.univ.filter (fun j : Op ↦ k ∈ I.eligible j),
        ∑ l ∈ Finset.Icc (max 1 (t + 1 - I.procTime j k)) t, x j k l ≤ 1) ∧
    ∀ j : Op,
      ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible j,
        ((t : ℝ) + (I.procTime j k : ℝ)) * x j k t ≤ cmax

lemma isFJSPTimeIndexedFeasible_def {Op Mach : Type*} [Fintype Op] [DecidableEq Mach]
    (I : FJSPInstance Op Mach) (x : Op → Mach → ℕ → ℝ) (cmax : ℝ) :
    IsFJSPTimeIndexedFeasible I x cmax =
      ((∀ j : Op, ∀ k ∈ I.eligible j, ∀ t ∈ Finset.Icc 1 I.horizon, IsBinary (x j k t)) ∧
        (∀ j : Op, ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible j, x j k t = 1) ∧
        (∀ u v : Op, (u, v) ∈ I.prec →
          ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible u,
              ((t : ℝ) + (I.procTime u k : ℝ)) * x u k t ≤
            ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible v, (t : ℝ) * x v k t) ∧
        (∀ (k : Mach) (t : ℕ), t ∈ Finset.Icc 1 I.horizon →
          ∑ j ∈ Finset.univ.filter (fun j : Op ↦ k ∈ I.eligible j),
            ∑ l ∈ Finset.Icc (max 1 (t + 1 - I.procTime j k)) t, x j k l ≤ 1) ∧
        ∀ j : Op,
          ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible j,
            ((t : ℝ) + (I.procTime j k : ℝ)) * x j k t ≤ cmax) := rfl

@[simp, grind =] lemma isFJSPTimeIndexedFeasible_iff {Op Mach : Type*} [Fintype Op]
    [DecidableEq Mach] {I : FJSPInstance Op Mach} {x : Op → Mach → ℕ → ℝ} {cmax : ℝ} :
    IsFJSPTimeIndexedFeasible I x cmax ↔
      (∀ j : Op, ∀ k ∈ I.eligible j, ∀ t ∈ Finset.Icc 1 I.horizon, IsBinary (x j k t)) ∧
        (∀ j : Op, ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible j, x j k t = 1) ∧
        (∀ u v : Op, (u, v) ∈ I.prec →
          ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible u,
              ((t : ℝ) + (I.procTime u k : ℝ)) * x u k t ≤
            ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible v, (t : ℝ) * x v k t) ∧
        (∀ (k : Mach) (t : ℕ), t ∈ Finset.Icc 1 I.horizon →
          ∑ j ∈ Finset.univ.filter (fun j : Op ↦ k ∈ I.eligible j),
            ∑ l ∈ Finset.Icc (max 1 (t + 1 - I.procTime j k)) t, x j k l ≤ 1) ∧
        ∀ j : Op,
          ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible j,
            ((t : ℝ) + (I.procTime j k : ℝ)) * x j k t ≤ cmax := Iff.rfl

private lemma existsUnique_mach_time_of_oneHot {Op Mach : Type*}
    {I : FJSPInstance Op Mach} {x : Op → Mach → ℕ → ℝ}
    (hBin : ∀ j : Op, ∀ k ∈ I.eligible j, ∀ t ∈ Finset.Icc 1 I.horizon, IsBinary (x j k t))
    (hOne : ∀ j : Op, ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible j, x j k t = 1) (j : Op) :
    ∃ p : Mach × ℕ,
      (p.1 ∈ I.eligible j ∧ p.2 ∈ Finset.Icc 1 I.horizon ∧ x j p.1 p.2 = 1) ∧
      ∀ p' : Mach × ℕ, p'.1 ∈ I.eligible j → p'.2 ∈ Finset.Icc 1 I.horizon →
        x j p'.1 p'.2 = 1 → p' = p := by
  classical
  let S : Finset (ℕ × Mach) := Finset.Icc 1 I.horizon ×ˢ I.eligible j
  have hSumS : ∑ q ∈ S, x j q.2 q.1 = 1 := by
    rw [← hOne j]
    exact Finset.sum_product (Finset.Icc 1 I.horizon) (I.eligible j) (fun q ↦ x j q.2 q.1)
  have hPos : ∃ q ∈ S, x j q.2 q.1 = 1 := by
    by_contra hNone; push Not at hNone
    have hZero : ∑ q ∈ S, x j q.2 q.1 = 0 := Finset.sum_eq_zero fun q hq ↦
      (hBin j q.2 (Finset.mem_product.mp hq).2 q.1 (Finset.mem_product.mp hq).1).eq_zero_of_ne_one
        (hNone q hq)
    linarith
  rcases hPos with ⟨⟨t₀, k₀⟩, hMem₀, hOne₀⟩
  obtain ⟨ht₀, hk₀⟩ := Finset.mem_product.mp hMem₀
  refine ⟨(k₀, t₀), ⟨hk₀, ht₀, hOne₀⟩, fun ⟨k', t'⟩ hk' ht' hOne' ↦ ?_⟩
  by_contra hNe
  have hNeSwap : (t', k') ≠ (t₀, k₀) := fun hEq ↦ by
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact hNe rfl
  have hSub : ({(t', k'), (t₀, k₀)} : Finset (ℕ × Mach)) ⊆ S := fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact Finset.mem_product.mpr ⟨ht', hk'⟩
    · exact Finset.mem_singleton.mp hq' ▸ hMem₀
  have hLe := Finset.sum_le_sum_of_subset_of_nonneg hSub fun q hq _ ↦
    (hBin j q.2 (Finset.mem_product.mp hq).2 q.1 (Finset.mem_product.mp hq).1).nonneg
  rw [Finset.sum_pair hNeSwap, hOne', hOne₀, hSumS] at hLe
  linarith

/-- Soundness of the time-indexed FJSP MILP: any feasible solution `(x, cmax)` of
`IsFJSPTimeIndexedFeasible I x cmax` with `cmax ≤ (I.horizon : ℝ) + 1` induces a 0-based discrete
feasible schedule `(mach, start)` (`start j = start₁ j - 1`) satisfying
`IsFJSPScheduleFeasible I mach start`, `x j (mach j) (start j + 1) = 1`, and
`(fjspMakespan I mach start : ℝ) + 1 ≤ cmax` whenever `Op` is nonempty. -/
theorem schedule_of_fjspTimeIndexed {Op Mach : Type*} [Fintype Op] [DecidableEq Mach]
    {I : FJSPInstance Op Mach} {x : Op → Mach → ℕ → ℝ} {cmax : ℝ}
    (hFeas : IsFJSPTimeIndexedFeasible I x cmax) (hcmax : cmax ≤ (I.horizon : ℝ) + 1) :
    ∃ (mach : Op → Mach) (start : Op → ℕ),
      IsFJSPScheduleFeasible I mach start ∧
      (∀ j : Op, x j (mach j) (start j + 1) = 1) ∧
      ((Finset.univ : Finset Op).Nonempty → (fjspMakespan I mach start : ℝ) + 1 ≤ cmax) := by
  classical
  choose p hpSpec hpUniq using existsUnique_mach_time_of_oneHot hFeas.1 hFeas.2.1
  let mach : Op → Mach := fun j ↦ (p j).1
  let start₁ : Op → ℕ := fun j ↦ (p j).2
  let start : Op → ℕ := fun j ↦ start₁ j - 1
  have hStart1Ge1 : ∀ j : Op, 1 ≤ start₁ j := fun j ↦ (Finset.mem_Icc.mp (hpSpec j).2.1).1
  have hStart1LeH : ∀ j : Op, start₁ j ≤ I.horizon := fun j ↦ (Finset.mem_Icc.mp (hpSpec j).2.1).2
  have hStartAdd1 : ∀ j : Op, start j + 1 = start₁ j := fun j ↦ Nat.sub_add_cancel (hStart1Ge1 j)
  have hEvalWeighted : ∀ (j : Op) (f : Mach → ℕ → ℝ),
      ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible j, f k t * x j k t =
        f (mach j) (start₁ j) := fun j f ↦ by
    let S : Finset (ℕ × Mach) := Finset.Icc 1 I.horizon ×ˢ I.eligible j
    have hProd : ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible j, f k t * x j k t =
        ∑ q ∈ S, f q.2 q.1 * x j q.2 q.1 :=
      (Finset.sum_product (Finset.Icc 1 I.horizon) (I.eligible j)
        (fun q ↦ f q.2 q.1 * x j q.2 q.1)).symm
    rw [hProd, Finset.sum_eq_single (start₁ j, mach j)]
    · dsimp [mach, start₁]; rw [(hpSpec j).2.2, mul_one]
    · rintro ⟨t', k'⟩ hMem' hNe
      obtain ⟨ht', hk'⟩ := Finset.mem_product.mp hMem'
      have hx0 : x j k' t' = 0 := (hFeas.1 j k' hk' t' ht').eq_zero_of_ne_one fun hOne ↦ hNe (by
        rcases Prod.mk.inj (hpUniq j (k', t') hk' ht' hOne) with ⟨rfl, rfl⟩; rfl)
      rw [hx0, mul_zero]
    · exact fun hNotMem ↦ (hNotMem (Finset.mem_product.mpr ⟨(hpSpec j).2.1, (hpSpec j).1⟩)).elim
  have hCompLeCmax : ∀ j : Op, ((start₁ j : ℝ) + (I.procTime j (mach j) : ℝ)) ≤ cmax := fun j ↦ by
    have hCj := hFeas.2.2.2.2 j
    rwa [hEvalWeighted j (fun k t ↦ (t : ℝ) + (I.procTime j k : ℝ))] at hCj
  have hHoriz : ∀ j : Op, start j + I.procTime j (mach j) ≤ I.horizon := fun j ↦ by
    have hNat : start₁ j + I.procTime j (mach j) ≤ I.horizon + 1 := by
      exact_mod_cast (hCompLeCmax j).trans hcmax
    have hEq := hStartAdd1 j; omega
  refine ⟨mach, start, ⟨fun j ↦ (hpSpec j).1, hHoriz, ?_, ?_⟩, ?_, ?_⟩
  · intro u v huv
    have hPrec := hFeas.2.2.1 u v huv
    rw [hEvalWeighted u (fun k t ↦ (t : ℝ) + (I.procTime u k : ℝ)),
      hEvalWeighted v (fun _ t ↦ (t : ℝ))] at hPrec
    have hNat : start₁ u + I.procTime u (mach u) ≤ start₁ v := by exact_mod_cast hPrec
    have hEqU := hStartAdd1 u; have hEqV := hStartAdd1 v; omega
  · intro i j hij hSameMach
    by_contra hOverlap; push Not at hOverlap
    obtain ⟨hLt1, hLt2⟩ := hOverlap
    let k := mach i
    let tStar : ℕ := max (start₁ i) (start₁ j)
    have htStarLeH : tStar ≤ I.horizon := max_le (hStart1LeH i) (hStart1LeH j)
    have htStarMem : tStar ∈ Finset.Icc 1 I.horizon :=
      Finset.mem_Icc.mpr ⟨le_trans (hStart1Ge1 i) (le_max_left _ _), htStarLeH⟩
    have hkEligJ : k ∈ I.eligible j := by dsimp [k]; rw [hSameMach]; exact (hpSpec j).1
    have hSubPair : ({i, j} : Finset Op) ⊆
        Finset.univ.filter (fun op : Op ↦ k ∈ I.eligible op) := fun op hop ↦ by
      rcases Finset.mem_insert.mp hop with hopEq | hop'
      · rw [hopEq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hpSpec i).1⟩
      · rw [Finset.mem_singleton.mp hop']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkEligJ⟩
    have hPairSumLe :
        (∑ l ∈ Finset.Icc (max 1 (tStar + 1 - I.procTime i k)) tStar, x i k l) +
          (∑ l ∈ Finset.Icc (max 1 (tStar + 1 - I.procTime j k)) tStar, x j k l) ≤ 1 := by
      have hPair := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun op ↦ ∑ l ∈ Finset.Icc (max 1 (tStar + 1 - I.procTime op k)) tStar, x op k l)
        hSubPair fun op hop _ ↦ Finset.sum_nonneg fun l hl ↦ by
          obtain ⟨hlLo, hlHi⟩ := Finset.mem_Icc.mp hl
          exact (hFeas.1 op k (Finset.mem_filter.mp hop).2 l
            (Finset.mem_Icc.mpr ⟨le_trans (le_max_left 1 _) hlLo, le_trans hlHi htStarLeH⟩)).nonneg
      rw [Finset.sum_pair hij] at hPair
      exact hPair.trans (hFeas.2.2.2.1 k tStar htStarMem)
    have hEqI := hStartAdd1 i; have hEqJ := hStartAdd1 j
    have hiWindow : start₁ i ∈ Finset.Icc (max 1 (tStar + 1 - I.procTime i k)) tStar := by
      rw [Finset.mem_Icc]; refine ⟨max_le (hStart1Ge1 i) ?_, le_max_left _ _⟩
      have hBound : tStar + 1 ≤ start₁ i + I.procTime i (mach i) := by
        rcases max_cases (start₁ i) (start₁ j) with ⟨hM, _⟩ | ⟨hM, _⟩
        · have hPosI := I.procTime_pos i (mach i) (hpSpec i).1; dsimp [tStar]; omega
        · dsimp [tStar]; omega
      dsimp [k]; omega
    have hjWindow : start₁ j ∈ Finset.Icc (max 1 (tStar + 1 - I.procTime j k)) tStar := by
      rw [Finset.mem_Icc]; refine ⟨max_le (hStart1Ge1 j) ?_, le_max_right _ _⟩
      have hSameProc : I.procTime j k = I.procTime j (mach j) := by dsimp [k]; rw [hSameMach]
      rw [hSameProc]
      rcases max_cases (start₁ i) (start₁ j) with ⟨hM, _⟩ | ⟨hM, _⟩
      · dsimp [tStar]; omega
      · have hPosJ := I.procTime_pos j (mach j) (hpSpec j).1; dsimp [tStar]; omega
    have hiGe1 : 1 ≤ ∑ l ∈ Finset.Icc (max 1 (tStar + 1 - I.procTime i k)) tStar, x i k l := by
      have hSingle := Finset.single_le_sum (f := fun l ↦ x i k l)
        (fun l hl ↦ (hFeas.1 i k (hpSpec i).1 l
          (Finset.mem_Icc.mpr ⟨le_trans (le_max_left 1 _) (Finset.mem_Icc.mp hl).1,
            le_trans (Finset.mem_Icc.mp hl).2 htStarLeH⟩)).nonneg) hiWindow
      dsimp [k, mach, start₁] at hSingle ⊢; rwa [(hpSpec i).2.2] at hSingle
    have hjGe1 : 1 ≤ ∑ l ∈ Finset.Icc (max 1 (tStar + 1 - I.procTime j k)) tStar, x j k l := by
      have hSingle := Finset.single_le_sum (f := fun l ↦ x j k l)
        (fun l hl ↦ (hFeas.1 j k hkEligJ l
          (Finset.mem_Icc.mpr ⟨le_trans (le_max_left 1 _) (Finset.mem_Icc.mp hl).1,
            le_trans (Finset.mem_Icc.mp hl).2 htStarLeH⟩)).nonneg) hjWindow
      have hxJOne : x j k (start₁ j) = 1 := by dsimp [k]; rw [hSameMach]; exact (hpSpec j).2.2
      rwa [hxJOne] at hSingle
    linarith
  · intro j; rw [hStartAdd1 j]; exact (hpSpec j).2.2
  · intro hNe
    obtain ⟨j₀, _, hj₀Sup⟩ :=
      Finset.exists_mem_eq_sup Finset.univ hNe (fun j : Op ↦ start j + I.procTime j (mach j))
    rw [fjspMakespan_apply, hj₀Sup]
    have hNatEq : (start j₀ + I.procTime j₀ (mach j₀)) + 1 =
        start₁ j₀ + I.procTime j₀ (mach j₀) := by have hEq0 := hStartAdd1 j₀; omega
    have hEq1 : ((start j₀ + I.procTime j₀ (mach j₀) : ℕ) : ℝ) + 1 =
        (start₁ j₀ : ℝ) + (I.procTime j₀ (mach j₀) : ℝ) := by exact_mod_cast hNatEq
    rw [hEq1]; exact hCompLeCmax j₀

/-- Completeness of the time-indexed FJSP MILP: any 0-based discrete feasible schedule
`(mach, start)` (`IsFJSPScheduleFeasible I mach start`) induces 1-indexed binary variables
`x j k t = if k = mach j ∧ t = start j + 1 then 1 else 0` satisfying
`IsFJSPTimeIndexedFeasible I x ((fjspMakespan I mach start : ℝ) + 1)` with
`((fjspMakespan I mach start : ℝ) + 1) ≤ (I.horizon : ℝ) + 1`. -/
theorem fjspTimeIndexed_of_schedule {Op Mach : Type*} [Fintype Op] [DecidableEq Mach]
    {I : FJSPInstance Op Mach} {mach : Op → Mach} {start : Op → ℕ}
    (hSched : IsFJSPScheduleFeasible I mach start) :
    let x : Op → Mach → ℕ → ℝ := fun j k t ↦ if k = mach j ∧ t = start j + 1 then 1 else 0
    let cmax : ℝ := (fjspMakespan I mach start : ℝ) + 1
    IsFJSPTimeIndexedFeasible I x cmax ∧ cmax ≤ (I.horizon : ℝ) + 1 := by
  intro x cmax
  have hStart1Mem : ∀ j : Op, start j + 1 ∈ Finset.Icc 1 I.horizon := fun j ↦ by
    rw [Finset.mem_Icc]
    have hPos := I.procTime_pos j (mach j) (hSched.1 j)
    have hH := hSched.2.1 j; omega
  have hEval : ∀ (j : Op) (f : Mach → ℕ → ℝ),
      ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible j, f k t * x j k t =
        f (mach j) (start j + 1) := fun j f ↦ by
    have hInner : ∀ t ∈ Finset.Icc 1 I.horizon,
        ∑ k ∈ I.eligible j, f k t * x j k t = if t = start j + 1 then f (mach j) t else 0 := by
      intro t _
      have hCongr : ∑ k ∈ I.eligible j, f k t * x j k t =
          ∑ k ∈ I.eligible j, if k = mach j then (if t = start j + 1 then f k t else 0) else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp [x]; by_cases hk : k = mach j <;> by_cases ht : t = start j + 1 <;> simp [hk, ht]
      rw [hCongr]; simp [hSched.1 j]
    rw [Finset.sum_congr rfl hInner]; simp [hStart1Mem j]
  have hcmaxLe : cmax ≤ (I.horizon : ℝ) + 1 := by
    change (fjspMakespan I mach start : ℝ) + 1 ≤ (I.horizon : ℝ) + 1
    have hMReal : (fjspMakespan I mach start : ℝ) ≤ (I.horizon : ℝ) := by
      exact_mod_cast fjspMakespan_le I mach start hSched.2.1
    linarith
  refine ⟨isFJSPTimeIndexedFeasible_iff.mpr ⟨fun j k _ t _ ↦ Optimization.isBinary_ite _,
    fun j ↦ by simpa only [one_mul] using hEval j (fun _ _ ↦ 1), ?_, ?_, ?_⟩, hcmaxLe⟩
  · intro u v huv
    rw [hEval u (fun k t ↦ (t : ℝ) + (I.procTime u k : ℝ)), hEval v (fun _ t ↦ (t : ℝ))]
    have hPrec := hSched.2.2.1 u v huv
    exact_mod_cast (show (start u + 1) + I.procTime u (mach u) ≤ start v + 1 by omega)
  · intro k t ht
    classical
    let E : Finset Op := Finset.univ.filter fun j : Op ↦ k ∈ I.eligible j
    let P : Op → Prop := fun j ↦
      mach j = k ∧ start j + 1 ∈ Finset.Icc (max 1 (t + 1 - I.procTime j k)) t
    have hRow : ∀ j ∈ E,
        ∑ l ∈ Finset.Icc (max 1 (t + 1 - I.procTime j k)) t, x j k l =
          if P j then (1 : ℝ) else 0 := fun j _ ↦ by
      by_cases hMach : k = mach j
      · have hL : ∑ l ∈ Finset.Icc (max 1 (t + 1 - I.procTime j k)) t, x j k l =
            if start j + 1 ∈ Finset.Icc (max 1 (t + 1 - I.procTime j k)) t then 1 else 0 := by
          simp [x, hMach]
        rw [hL]
        by_cases hWin : start j + 1 ∈ Finset.Icc (max 1 (t + 1 - I.procTime j k)) t
        · simp [hWin, show P j from ⟨hMach.symm, hWin⟩]
        · simp [hWin, show ¬ P j from fun hp ↦ hWin hp.2]
      · have hZero : ∑ l ∈ Finset.Icc (max 1 (t + 1 - I.procTime j k)) t, x j k l = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by simp [x, hMach]
        simp [hZero, show ¬ P j from fun hp ↦ hMach hp.1.symm]
    change ∑ j ∈ E, ∑ l ∈ Finset.Icc (max 1 (t + 1 - I.procTime j k)) t, x j k l ≤ 1
    rw [Finset.sum_congr rfl hRow, Finset.sum_boole]
    have hCardLe1 : (E.filter P).card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro i j hi hj
      by_contra hij
      obtain ⟨_, hiMach, hiWin⟩ := Finset.mem_filter.mp hi
      obtain ⟨_, hjMach, hjWin⟩ := Finset.mem_filter.mp hj
      obtain ⟨hiLo, hiHi⟩ := Finset.mem_Icc.mp hiWin
      obtain ⟨hjLo, hjHi⟩ := Finset.mem_Icc.mp hjWin
      have hLoI := le_trans (le_max_right 1 _) hiLo
      have hLoJ := le_trans (le_max_right 1 _) hjLo
      have htGe1 := (Finset.mem_Icc.mp ht).1
      rcases hSched.2.2.2 i j hij (hiMach.trans hjMach.symm) with hIJ | hJI
      · rw [hiMach] at hIJ; omega
      · rw [hjMach] at hJI; omega
    exact_mod_cast hCardLe1
  · intro j
    rw [hEval j (fun k t ↦ (t : ℝ) + (I.procTime j k : ℝ))]
    change ((start j + 1 : ℕ) : ℝ) + (I.procTime j (mach j) : ℝ) ≤
      (fjspMakespan I mach start : ℝ) + 1
    have hReal : ((start j : ℝ) + (I.procTime j (mach j) : ℝ)) ≤
        (fjspMakespan I mach start : ℝ) := by
      exact_mod_cast completion_le_fjspMakespan I mach start j
    push_cast; linarith

/-- Exact equivalence between existence of a discrete feasible FJSP schedule and feasibility of the
repaired time-indexed FJSP MILP within the horizon bound `cmax ≤ (I.horizon : ℝ) + 1`. -/
theorem fjspTimeIndexed_iff_schedule {Op Mach : Type*} [Fintype Op] [DecidableEq Mach]
    (I : FJSPInstance Op Mach) :
    (∃ (x : Op → Mach → ℕ → ℝ) (cmax : ℝ),
      IsFJSPTimeIndexedFeasible I x cmax ∧ cmax ≤ (I.horizon : ℝ) + 1) ↔
      ∃ (mach : Op → Mach) (start : Op → ℕ), IsFJSPScheduleFeasible I mach start :=
  ⟨fun ⟨_, _, hFeas, hcmax⟩ ↦
      let ⟨mach, start, hSched, _, _⟩ := schedule_of_fjspTimeIndexed hFeas hcmax
      ⟨mach, start, hSched⟩,
    fun ⟨_, _, hSched⟩ ↦
      let ⟨hFeas, hcmax⟩ := fjspTimeIndexed_of_schedule hSched
      ⟨_, _, hFeas, hcmax⟩⟩

/-- Counterexample to the literal unweighted precedence sum printed in Appendix G
(`Online_supplement.tex:553`, `\eqref{eq:fjsp_precedences}`): on a 2-operation chain `0 ≺ 1` with
unit processing durations (`p = 1`) and `horizon = 2`, the unique feasible schedule starts operation
`0` at 1-indexed interval `t = 1` and operation `1` at `t = 2`, satisfying the repaired
time-weighted inequality `1 + 1 ≤ 2`, whereas the unweighted sum `∑_{t, k} x_{1, k, t} = 1` violates
`1 ≥ 1 + 1 = 2` for every one-hot assignment `x`. -/
theorem exists_fjsp_unweighted_precedence_counterexample :
    ∃ (I : FJSPInstance (Fin 2) (Fin 1)) (mach : Fin 2 → Fin 1) (start : Fin 2 → ℕ),
      IsFJSPScheduleFeasible I mach start ∧
      (∃ (x : Fin 2 → Fin 1 → ℕ → ℝ) (cmax : ℝ),
        IsFJSPTimeIndexedFeasible I x cmax ∧ cmax ≤ (I.horizon : ℝ) + 1) ∧
      ¬ ∃ x : Fin 2 → Fin 1 → ℕ → ℝ,
        (∀ j : Fin 2, ∀ k ∈ I.eligible j, ∀ t ∈ Finset.Icc 1 I.horizon, IsBinary (x j k t)) ∧
        (∀ j : Fin 2, ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible j, x j k t = 1) ∧
        ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible 0,
            ((t : ℝ) + (I.procTime 0 k : ℝ)) * x 0 k t ≤
          ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible 1, x 1 k t := by
  let I : FJSPInstance (Fin 2) (Fin 1) := {
    horizon := 2, energyMach := 0, eligible := fun _ ↦ {0},
    eligible_nonempty := fun _ ↦ Finset.singleton_nonempty 0,
    procTime := fun _ _ ↦ 1, procTime_pos := fun _ _ _ ↦ Nat.zero_lt_one,
    prec := {(0, 1)}, energyOps := {0}
  }
  let mach : Fin 2 → Fin 1 := fun _ ↦ 0
  let start : Fin 2 → ℕ := ![0, 1]
  have hSched : IsFJSPScheduleFeasible I mach start := by
    rw [isFJSPScheduleFeasible_iff]
    refine ⟨fun _ ↦ Finset.mem_singleton_self 0, fun i ↦ by fin_cases i <;> decide,
      fun u v huv ↦ ?_, fun i j hij _ ↦ ?_⟩
    · rcases Prod.mk.inj (show (u, v) = (0, 1) from huv) with ⟨rfl, rfl⟩; decide
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · left; decide
      · right; decide
      · exact (hij rfl).elim
  obtain ⟨hTI, hcmax⟩ := fjspTimeIndexed_of_schedule hSched
  refine ⟨I, mach, start, hSched, ⟨_, _, hTI, hcmax⟩, ?_⟩
  rintro ⟨x, hBin, hOne, hUnweighted⟩
  rw [hOne 1] at hUnweighted
  have hGe2 : (2 : ℝ) ≤ ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible 0,
      ((t : ℝ) + (I.procTime 0 k : ℝ)) * x 0 k t := by
    calc
      (2 : ℝ) = 2 * ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible 0, x 0 k t := by
        rw [hOne 0]; ring
      _ = ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible 0, 2 * x 0 k t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 I.horizon, ∑ k ∈ I.eligible 0,
            ((t : ℝ) + (I.procTime 0 k : ℝ)) * x 0 k t :=
        Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun k hk ↦ by
          have htGe1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
          have hpEq1 : (I.procTime 0 k : ℝ) = 1 := by simp [I]
          have hxNonneg := (hBin 0 k hk t ht).nonneg
          nlinarith
  linarith

/-- Concrete non-vacuity witness on `Op = Fin 2` and `Mach = Fin 2` with genuine flexible routing
(`eligible 0 = {0}`, `eligible 1 = {0, 1}`, precedence `0 ≺ 1`, `horizon = 5`, `M = 5`):
assigning operation `0` to `energyMach = 0` at `start 0 = 0` (`p_{0, 0} = 2`) and routing
operation `1` to machine `1` at `start 1 = 2` (`p_{1, 1} = 2` vs slower `p_{1, 0} = 3`) satisfies
discrete `IsFJSPScheduleFeasible`, disjunctive `IsFJSPDisjunctiveFeasible` (with `cmax = 4`), and
time-indexed `IsFJSPTimeIndexedFeasible` simultaneously. -/
theorem exists_fjsp_models_witness_fin2 :
    ∃ (I : FJSPInstance (Fin 2) (Fin 2)) (mach : Fin 2 → Fin 2) (start : Fin 2 → ℕ)
      (α : Fin 2 → Fin 2 → ℝ) (β : Fin 2 → Fin 2 → ℝ) (t : Fin 2 → ℝ)
      (x : Fin 2 → Fin 2 → ℕ → ℝ),
      1 < (I.eligible 1).card ∧ IsFJSPScheduleFeasible I mach start ∧
      fjspMakespan I mach start = 4 ∧
      IsFJSPDisjunctiveFeasible I 5 α β t 4 start ∧ IsFJSPTimeIndexedFeasible I x 5 := by
  let I : FJSPInstance (Fin 2) (Fin 2) := {
    horizon := 5, energyMach := 0,
    eligible := fun i ↦ if i = 0 then {0} else {0, 1},
    eligible_nonempty := fun i ↦ by fin_cases i <;> decide,
    procTime := fun i k ↦ if i = 0 then 2 else if k = 0 then 3 else 2,
    procTime_pos := fun i k _ ↦ by fin_cases i <;> fin_cases k <;> decide,
    prec := {(0, 1)}, energyOps := {0}
  }
  let mach : Fin 2 → Fin 2 := ![0, 1]
  let start : Fin 2 → ℕ := ![0, 2]
  have hSched : IsFJSPScheduleFeasible I mach start := by
    rw [isFJSPScheduleFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
      fun u v huv ↦ ?_, fun i j hij hSame ↦ ?_⟩
    · rcases Prod.mk.inj (show (u, v) = (0, 1) from huv) with ⟨rfl, rfl⟩; decide
    · fin_cases i <;> fin_cases j <;> simp_all [mach]
  have hEligHoriz : ∀ i : Fin 2, ∀ k ∈ I.eligible i, start i + I.procTime i k ≤ I.horizon :=
    fun i k _ ↦ by fin_cases i <;> fin_cases k <;> decide
  have hMake : fjspMakespan I mach start = 4 := by rw [fjspMakespan_apply]; decide
  let α : Fin 2 → Fin 2 → ℝ := fun i k ↦ if k = mach i then 1 else 0
  let β : Fin 2 → Fin 2 → ℝ := fun i j ↦ if start i ≤ start j then 1 else 0
  let t : Fin 2 → ℝ := fun i ↦ (start i : ℝ)
  have hDisjRaw : IsFJSPDisjunctiveFeasible I 5 α β t (fjspMakespan I mach start : ℝ) start :=
    fjspDisjunctive_of_schedule_horizon hSched hEligHoriz (fun _ _ ↦ rfl) (M := 5) (by norm_num [I])
  have hDisj : IsFJSPDisjunctiveFeasible I 5 α β t 4 start := by
    have h4 : (fjspMakespan I mach start : ℝ) = 4 := by rw [hMake]; norm_num
    rwa [h4] at hDisjRaw
  let x : Fin 2 → Fin 2 → ℕ → ℝ :=
    fun j k l ↦ if k = mach j ∧ l = start j + 1 then 1 else 0
  have hTIRaw : IsFJSPTimeIndexedFeasible I x ((fjspMakespan I mach start : ℝ) + 1) :=
    (fjspTimeIndexed_of_schedule hSched).1
  have hTI : IsFJSPTimeIndexedFeasible I x 5 := by
    have h5 : (fjspMakespan I mach start : ℝ) + 1 = 5 := by rw [hMake]; norm_num
    rwa [h5] at hTIRaw
  exact ⟨I, mach, start, α, β, t, x, by decide, hSched, hMake, hDisj, hTI⟩

end FJSP

end Papers.arxiv_2601_06542
