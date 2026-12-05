module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundations of RCPSP with Time-of-Use Energy Tariffs and Machine States

Foundational model for the Resource-Constrained Project Scheduling Problem with time-of-use (TOU)
energy tariffs and power-state machine transitions (`PS, 1TOU | prec, states | TEC, C_{max}`):
three-state transition diagrams, problem instances and task partitions, RCPSP feasibility,
makespan and normalized bi-objective cost functions, time-expanded state trajectories (`StatePath`),
SPACES shortest-path optimal transition costs and segment-replacement optimality, full feasibility
with start/end warm-up and shut-down bounds, and the 8-task illustrative example.

## Main declarations

- **Machine states & transition diagrams**: `Papers.arxiv_2601_06542.MachineState`,
  `Papers.arxiv_2601_06542.TransitionDiagram`,
  `Papers.arxiv_2601_06542.TransitionDiagram.transPowerNat`,
  `Papers.arxiv_2601_06542.TransitionDiagram.procPower`,
  `Papers.arxiv_2601_06542.TransitionDiagram.warmUpTime`,
  `Papers.arxiv_2601_06542.TransitionDiagram.shutDownTime`.
- **Instances & task partitions**: `Papers.arxiv_2601_06542.RCPSPTOUInstance`,
  `Papers.arxiv_2601_06542.horizonSet`, `Papers.arxiv_2601_06542.energyTasks`,
  `Papers.arxiv_2601_06542.nonEnergyTasks`, `Papers.arxiv_2601_06542.energyTasksFinset`,
  `Papers.arxiv_2601_06542.nonEnergyTasksFinset`, and partition/disjointness lemmas.
- **Schedules & objectives**: `Papers.arxiv_2601_06542.completionTime`,
  `Papers.arxiv_2601_06542.activeTasksAt`,
  `Papers.arxiv_2601_06542.mem_activeTasksAt_iff_mem_Icc_max`,
  `Papers.arxiv_2601_06542.IsRCPSPFeasible`, `Papers.arxiv_2601_06542.makespan`,
  `Papers.arxiv_2601_06542.jobEnergyCost`, `Papers.arxiv_2601_06542.combinedObj`, and boundary
  specializations/monotonicity.
- **Time-expanded machine trajectories & SPACES**: `Papers.arxiv_2601_06542.StatePath`,
  `Papers.arxiv_2601_06542.StatePath.le_end`, `Papers.arxiv_2601_06542.StatePath.comp`,
  `Papers.arxiv_2601_06542.StatePath.energyCost`,
  `Papers.arxiv_2601_06542.StatePath.transAt`,
  `Papers.arxiv_2601_06542.StatePath.energyCost_comp`,
  `Papers.arxiv_2601_06542.StatePath.energyCost_eq_sum_intervals`,
  `Papers.arxiv_2601_06542.StatePath.isProcInterval`,
  `Papers.arxiv_2601_06542.StatePath.startsOff`,
  `Papers.arxiv_2601_06542.StatePath.endsOff`, `Papers.arxiv_2601_06542.spacesOptCost`,
  `Papers.arxiv_2601_06542.exists_statePath_energyCost_eq_spacesOptCost`,
  `Papers.arxiv_2601_06542.spacesOptCost_le_comp_energyCost`,
  `Papers.arxiv_2601_06542.energyCost_replace_segment_le`,
  `Papers.arxiv_2601_06542.isFullFeasible_replace_proc_segment`,
  `Papers.arxiv_2601_06542.IsFullFeasible`,
  `Papers.arxiv_2601_06542.start_ge_warmup_of_isFullFeasible`, and
  `Papers.arxiv_2601_06542.completion_le_shutdown_of_isFullFeasible`.
- **Paper 8-task example witness**: `Papers.arxiv_2601_06542.exampleDiagram`,
  `Papers.arxiv_2601_06542.exampleInstance`, `Papers.arxiv_2601_06542.exampleSchedule`,
  `Papers.arxiv_2601_06542.exampleStatePath`, `Papers.arxiv_2601_06542.isFullFeasible_example`,
  `Papers.arxiv_2601_06542.makespan_example`, and `Papers.arxiv_2601_06542.energyCost_example`.

## Source correspondence

Corresponds to Section 3 (`\label{section:problem_statement}`, lines 303–560) of
`main_arxiv.tex` (`arXiv:2601.06542v2`):
- `\eqref{eq:ilp_resource_capacities}`–`\eqref{eq:ilp_precedences_1}`: `activeTasksAt`,
  `mem_activeTasksAt_iff_mem_Icc_max`, `IsRCPSPFeasible`.
- `\eqref{eq:energy_obj}`, `\eqref{eq:makespan_obj}`, `\eqref{eq:full_obj}`, `\eqref{eq:ilp_obj}`:
  `StatePath.energyCost_eq_sum_intervals`, `makespan`, `combinedObj`, `jobEnergyCost`,
  `spacesOptCost`.
- `\eqref{eq:ilp_start_end_time}`, `\eqref{eq:freecp-minimum-start}`,
  `\eqref{eq:freecp-maximum-end}`: `start_ge_warmup_of_isFullFeasible`,
  `completion_le_shutdown_of_isFullFeasible`.
- Figures 2–4 (`fig:example-func-power-time`, `tab:example-table`, `fig:example-requirements`,
  `fig:rcpsp-energy-sched1`): `exampleDiagram`, `exampleInstance`, `exampleSchedule`,
  `exampleStatePath`, `isFullFeasible_example`, `makespan_example`, `energyCost_example`.

## Source formalization notes

None. Revision `arXiv:2601.06542v2` corrected the interval-11 TEC bar in
`images_sources/project_schedule_050.tex:123` (Figure 4) from `6`
to `3`, matching `exampleStatePath` (`TEC = 172`, verified by `fig4_and_fig5_v2_verified`).
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

/-! ### Machine states and transition diagrams -/

/-- Operating states of the energy-intensive machine `R₀`: processing (`proc`), intermediate
power-saving (`idle`), and powered off (`off`). -/
inductive MachineState : Type
  /-- Active processing state required by energy-intensive tasks. -/
  | proc
  /-- Intermediate standby state with reduced power consumption. -/
  | idle
  /-- Powered-off state required at the start and end of the horizon. -/
  | off
  deriving DecidableEq, Repr

/-- Finite enumeration of the three machine states `proc`, `idle`, `off`. -/
instance instFintypeMachineState : Fintype MachineState where
  elems := ⟨[MachineState.proc, MachineState.idle, MachineState.off], by decide⟩
  complete s := by cases s <;> decide

/-- Transition diagram on `MachineState` specifying positive transition durations `T(s, s')` and
nonnegative transition power levels `P(s, s')`, with `⊤` marking infeasible transitions. -/
@[ext]
structure TransitionDiagram : Type where
  /-- Duration `T(s, s') ∈ ℕ₊ ∪ {⊤}` required to transition from `s` to `s'`. -/
  transTime : MachineState → MachineState → WithTop ℕ
  /-- Per-interval energy consumption `P(s, s') ∈ ℕ ∪ {⊤}` during `(s, s')`. -/
  transPower : MachineState → MachineState → WithTop ℕ
  /-- Every feasible transition has strictly positive duration. -/
  transTime_pos : ∀ s s' (d : ℕ), transTime s s' = d → 0 < d
  /-- Transition feasibility agrees between duration and power (`T = ⊤ ↔ P = ⊤`). -/
  transTime_eq_top_iff : ∀ s s', transTime s s' = ⊤ ↔ transPower s s' = ⊤

namespace TransitionDiagram

/-- Natural-number power consumption of a transition, defaulting to `0` if infeasible (`⊤`). -/
def transPowerNat (D : TransitionDiagram) (s s' : MachineState) : ℕ :=
  match D.transPower s s' with
  | ⊤ => 0
  | (p : ℕ) => p

/-- Definitional formula for `TransitionDiagram.transPowerNat`. -/
lemma transPowerNat_def (D : TransitionDiagram) (s s' : MachineState) :
    D.transPowerNat s s' = match D.transPower s s' with | ⊤ => 0 | (p : ℕ) => p := rfl

/-- Evaluation of `transPowerNat` when `D.transPower s s'` is a finite natural number `p`. -/
lemma transPowerNat_coe (D : TransitionDiagram) {s s' : MachineState} {p : ℕ}
    (hp : D.transPower s s' = p) : D.transPowerNat s s' = p := by
  simp [transPowerNat, hp]

/-- Evaluation of `transPowerNat` when `D.transPower s s' = ⊤`. -/
lemma transPowerNat_top (D : TransitionDiagram) {s s' : MachineState}
    (htop : D.transPower s s' = ⊤) : D.transPowerNat s s' = 0 := by
  simp [transPowerNat, htop]

/-- Per-interval power consumption while remaining in the processing state `(.proc, .proc)`. -/
def procPower (D : TransitionDiagram) : ℕ := D.transPowerNat .proc .proc

/-- Definitional formula for `TransitionDiagram.procPower`. -/
lemma procPower_def (D : TransitionDiagram) : D.procPower = D.transPowerNat .proc .proc := rfl

/-- Duration `T(off, proc)` required to warm up the machine from `off` to `proc`. -/
def warmUpTime (D : TransitionDiagram) : WithTop ℕ := D.transTime .off .proc

/-- Definitional formula for `TransitionDiagram.warmUpTime`. -/
lemma warmUpTime_def (D : TransitionDiagram) : D.warmUpTime = D.transTime .off .proc := rfl

/-- Duration `T(proc, off)` required to shut down the machine from `proc` to `off`. -/
def shutDownTime (D : TransitionDiagram) : WithTop ℕ := D.transTime .proc .off

/-- Definitional formula for `TransitionDiagram.shutDownTime`. -/
lemma shutDownTime_def (D : TransitionDiagram) : D.shutDownTime = D.transTime .proc .off := rfl

end TransitionDiagram

/-! ### Problem instances and task partitions -/

/-- Instance of the RCPSP with time-of-use energy tariffs and machine states over arbitrary task
type `Task` and resource type `Res`. -/
@[ext]
structure RCPSPTOUInstance (Task Res : Type*) where
  /-- Planning horizon length `h`, yielding 1-indexed intervals `{1, ..., h}`. -/
  horizon : ℕ
  /-- Time-of-use energy price `c_i ∈ ℝ` at interval `i` (possibly negative). -/
  energyCost : ℕ → ℝ
  /-- Distinguished energy-intensive machine resource `R₀`. -/
  energyRes : Res
  /-- Renewable capacity `ρ_k` of resource `k`. -/
  cap : Res → ℕ
  /-- Unitary capacity assumption `ρ_{R₀} = 1` for the energy-intensive machine. -/
  energyRes_cap : cap energyRes = 1
  /-- Processing duration `p_j` of task `j`. -/
  procTime : Task → ℕ
  /-- Every task has strictly positive processing duration. -/
  procTime_pos : ∀ j, 0 < procTime j
  /-- Resource requirement `r_k^j` of task `j` on resource `k`. -/
  req : Task → Res → ℕ
  /-- Directed precedence arc set `{(u, v) | u ≺ v}` between tasks. -/
  prec : Set (Task × Task)
  /-- Machine-state transition diagram governing `R₀`. -/
  diagram : TransitionDiagram

section InstanceSets
variable {Task Res : Type*}

/-- The finite set of 1-indexed unitary intervals `I = {1, ..., h}` of a horizon `h`. -/
def horizonSet (h : ℕ) : Finset ℕ := Finset.Icc 1 h

/-- Definitional formula for `horizonSet`. -/
lemma horizonSet_def (h : ℕ) : horizonSet h = Finset.Icc 1 h := rfl

/-- Membership characterization for `horizonSet`. -/
@[simp, grind =]
lemma mem_horizonSet {h i : ℕ} : i ∈ horizonSet h ↔ 1 ≤ i ∧ i ≤ h := Finset.mem_Icc

/-- A zero-length horizon has no unitary intervals. -/
@[simp]
lemma horizonSet_zero : horizonSet 0 = ∅ := by
  ext i
  simp only [mem_horizonSet, Finset.notMem_empty, iff_false, not_and]
  omega

/-- Cardinality of `horizonSet h` is `h`. -/
@[simp]
lemma card_horizonSet (h : ℕ) : (horizonSet h).card = h := by simp [horizonSet]

/-- The set `J` of energy-intensive tasks (`r_{R₀}^j > 0`). -/
def energyTasks (I : RCPSPTOUInstance Task Res) : Set Task := {j | 0 < I.req j I.energyRes}

/-- Definitional formula for `energyTasks`. -/
lemma energyTasks_def (I : RCPSPTOUInstance Task Res) :
    energyTasks I = {j | 0 < I.req j I.energyRes} := rfl

/-- Membership characterization for `energyTasks`. -/
@[simp, grind =]
lemma mem_energyTasks_iff (I : RCPSPTOUInstance Task Res) {j : Task} :
    j ∈ energyTasks I ↔ 0 < I.req j I.energyRes := Iff.rfl

/-- The complementary set `J̄` of non-energy-intensive tasks (`r_{R₀}^j = 0`). -/
def nonEnergyTasks (I : RCPSPTOUInstance Task Res) : Set Task := {j | I.req j I.energyRes = 0}

/-- Definitional formula for `nonEnergyTasks`. -/
lemma nonEnergyTasks_def (I : RCPSPTOUInstance Task Res) :
    nonEnergyTasks I = {j | I.req j I.energyRes = 0} := rfl

/-- Membership characterization for `nonEnergyTasks`. -/
@[simp, grind =]
lemma mem_nonEnergyTasks_iff (I : RCPSPTOUInstance Task Res) {j : Task} :
    j ∈ nonEnergyTasks I ↔ I.req j I.energyRes = 0 := Iff.rfl

/-- Energy-intensive and non-energy-intensive tasks partition the universe of tasks. -/
lemma energyTasks_union_nonEnergyTasks (I : RCPSPTOUInstance Task Res) :
    energyTasks I ∪ nonEnergyTasks I = Set.univ := by
  ext j; simp [Nat.pos_iff_ne_zero, em']

/-- Energy-intensive and non-energy-intensive task sets are disjoint. -/
lemma energyTasks_inter_nonEnergyTasks (I : RCPSPTOUInstance Task Res) :
    energyTasks I ∩ nonEnergyTasks I = ∅ := by
  ext j; simp [Nat.pos_iff_ne_zero]

/-- `nonEnergyTasks I` is the set complement of `energyTasks I`. -/
lemma nonEnergyTasks_eq_compl (I : RCPSPTOUInstance Task Res) :
    nonEnergyTasks I = (energyTasks I)ᶜ := by
  ext j; simp [Nat.pos_iff_ne_zero]

/-- Finset of energy-intensive tasks when `Task` is finite. -/
def energyTasksFinset [Fintype Task] (I : RCPSPTOUInstance Task Res) : Finset Task :=
  Finset.univ.filter fun j ↦ 0 < I.req j I.energyRes

/-- Definitional formula for `energyTasksFinset`. -/
lemma energyTasksFinset_def [Fintype Task] (I : RCPSPTOUInstance Task Res) :
    energyTasksFinset I = Finset.univ.filter fun j ↦ 0 < I.req j I.energyRes := rfl

/-- Membership characterization for `energyTasksFinset`. -/
@[simp, grind =]
lemma mem_energyTasksFinset [Fintype Task] (I : RCPSPTOUInstance Task Res) {j : Task} :
    j ∈ energyTasksFinset I ↔ 0 < I.req j I.energyRes := by simp [energyTasksFinset]

/-- Finset of non-energy-intensive tasks when `Task` is finite. -/
def nonEnergyTasksFinset [Fintype Task] (I : RCPSPTOUInstance Task Res) : Finset Task :=
  Finset.univ.filter fun j ↦ I.req j I.energyRes = 0

/-- Definitional formula for `nonEnergyTasksFinset`. -/
lemma nonEnergyTasksFinset_def [Fintype Task] (I : RCPSPTOUInstance Task Res) :
    nonEnergyTasksFinset I = Finset.univ.filter fun j ↦ I.req j I.energyRes = 0 := rfl

/-- Membership characterization for `nonEnergyTasksFinset`. -/
@[simp, grind =]
lemma mem_nonEnergyTasksFinset [Fintype Task] (I : RCPSPTOUInstance Task Res) {j : Task} :
    j ∈ nonEnergyTasksFinset I ↔ I.req j I.energyRes = 0 := by simp [nonEnergyTasksFinset]

/-- Coercion of `energyTasksFinset I` to `Set Task` equals `energyTasks I`. -/
@[simp]
lemma coe_energyTasksFinset [Fintype Task] (I : RCPSPTOUInstance Task Res) :
    (energyTasksFinset I : Set Task) = energyTasks I := by ext j; simp

/-- Coercion of `nonEnergyTasksFinset I` to `Set Task` equals `nonEnergyTasks I`. -/
@[simp]
lemma coe_nonEnergyTasksFinset [Fintype Task] (I : RCPSPTOUInstance Task Res) :
    (nonEnergyTasksFinset I : Set Task) = nonEnergyTasks I := by ext j; simp

/-- `energyTasksFinset I` and `nonEnergyTasksFinset I` are disjoint. -/
lemma disjoint_energyTasksFinset_nonEnergyTasksFinset [Fintype Task]
    (I : RCPSPTOUInstance Task Res) :
    Disjoint (energyTasksFinset I) (nonEnergyTasksFinset I) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  simp only [mem_energyTasksFinset, mem_nonEnergyTasksFinset] at hj1 hj2
  omega

/-- Union of `energyTasksFinset I` and `nonEnergyTasksFinset I` is `Finset.univ`. -/
lemma energyTasksFinset_union_nonEnergyTasksFinset [Fintype Task] [DecidableEq Task]
    (I : RCPSPTOUInstance Task Res) :
    energyTasksFinset I ∪ nonEnergyTasksFinset I = Finset.univ := by
  ext j
  simp only [Finset.mem_union, mem_energyTasksFinset, mem_nonEnergyTasksFinset, Finset.mem_univ,
    iff_true]
  omega

/-- Cardinality partition of `Task` into energy-intensive and non-energy-intensive tasks. -/
lemma card_energyTasksFinset_add_nonEnergyTasksFinset [Fintype Task]
    (I : RCPSPTOUInstance Task Res) :
    (energyTasksFinset I).card + (nonEnergyTasksFinset I).card = Fintype.card Task := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_energyTasksFinset_nonEnergyTasksFinset I),
    energyTasksFinset_union_nonEnergyTasksFinset, Finset.card_univ]

end InstanceSets

/-! ### Schedules, resource capacities, makespan, and objectives -/

section Schedules
variable {Task Res : Type*}

/-- Completion time `C_j = σ_j + p_j` of task `j` under 0-indexed start-time vector `σ`. -/
def completionTime (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) (j : Task) : ℕ :=
  σ j + I.procTime j

/-- Definitional formula for `completionTime`. -/
lemma completionTime_def (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) (j : Task) :
    completionTime I σ j = σ j + I.procTime j := rfl

/-- Pointwise evaluation of `completionTime`. -/
@[simp, grind =]
lemma completionTime_apply (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) (j : Task) :
    completionTime I σ j = σ j + I.procTime j := rfl

/-- Finset of tasks active during the 1-indexed unitary interval `i` under schedule `σ`:
a task `j` with 0-indexed start `σ j` is active at interval `i` iff `σ j + 1 ≤ i ≤ σ j + p_j`. -/
def activeTasksAt [Fintype Task] (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) (i : ℕ) :
    Finset Task :=
  Finset.univ.filter fun j ↦ σ j + 1 ≤ i ∧ i ≤ σ j + I.procTime j

/-- Definitional formula for `activeTasksAt`. -/
lemma activeTasksAt_def [Fintype Task] (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) (i : ℕ) :
    activeTasksAt I σ i = Finset.univ.filter fun j ↦ σ j + 1 ≤ i ∧ i ≤ σ j + I.procTime j := rfl

/-- Membership characterization for `activeTasksAt`. -/
@[simp, grind =]
lemma mem_activeTasksAt [Fintype Task] (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ)
    {i : ℕ} {j : Task} :
    j ∈ activeTasksAt I σ i ↔ σ j + 1 ≤ i ∧ i ≤ σ j + I.procTime j := by simp [activeTasksAt]

/-- Equivalence between 0-indexed activity at interval `i` and the 1-indexed time-indexed
ILP window `σ j + 1 ∈ {max 1 (i - p_j + 1), ..., i}`. -/
theorem mem_activeTasksAt_iff_mem_Icc_max [Fintype Task] (I : RCPSPTOUInstance Task Res)
    (σ : Task → ℕ) (i : ℕ) (j : Task) :
    j ∈ activeTasksAt I σ i ↔
      σ j + 1 ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i := by
  have hp := I.procTime_pos j
  simp only [mem_activeTasksAt, Finset.mem_Icc, max_le_iff]
  omega

/-- Classical RCPSP feasibility of a 0-indexed start-time schedule `σ`: all tasks complete within
`I.horizon`, all direct precedences `(u, v) ∈ I.prec` are respected, and every resource capacity
holds at every interval in `horizonSet I.horizon`. -/
def IsRCPSPFeasible [Fintype Task] (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) : Prop :=
  (∀ j, σ j + I.procTime j ≤ I.horizon) ∧
    (∀ u v, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v) ∧
    (∀ k, ∀ i ∈ horizonSet I.horizon, ∑ j ∈ activeTasksAt I σ i, I.req j k ≤ I.cap k)

/-- Definitional formula for `IsRCPSPFeasible`. -/
lemma isRCPSPFeasible_def [Fintype Task] (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) :
    IsRCPSPFeasible I σ =
      ((∀ j, σ j + I.procTime j ≤ I.horizon) ∧
        (∀ u v, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v) ∧
        (∀ k, ∀ i ∈ horizonSet I.horizon, ∑ j ∈ activeTasksAt I σ i, I.req j k ≤ I.cap k)) := rfl

/-- Characterization of `IsRCPSPFeasible`. -/
@[simp, grind =]
lemma isRCPSPFeasible_iff [Fintype Task] (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) :
    IsRCPSPFeasible I σ ↔
      (∀ j, σ j + I.procTime j ≤ I.horizon) ∧
        (∀ u v, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v) ∧
        (∀ k, ∀ i ∈ horizonSet I.horizon,
          ∑ j ∈ activeTasksAt I σ i, I.req j k ≤ I.cap k) := Iff.rfl

/-- Every task completes within `I.horizon` under an RCPSP-feasible schedule. -/
lemma IsRCPSPFeasible.within_horizon [Fintype Task] {I : RCPSPTOUInstance Task Res}
    {σ : Task → ℕ} (h : IsRCPSPFeasible I σ) (j : Task) : σ j + I.procTime j ≤ I.horizon := h.1 j

/-- Direct precedence constraints hold under an RCPSP-feasible schedule. -/
lemma IsRCPSPFeasible.prec_le [Fintype Task] {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ}
    (h : IsRCPSPFeasible I σ) {u v : Task} (huv : (u, v) ∈ I.prec) :
    σ u + I.procTime u ≤ σ v := h.2.1 u v huv

/-- Resource capacity constraints hold at every horizon interval under an RCPSP-feasible
schedule. -/
lemma IsRCPSPFeasible.cap_le [Fintype Task] {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ}
    (h : IsRCPSPFeasible I σ) (k : Res) {i : ℕ} (hi : i ∈ horizonSet I.horizon) :
    ∑ j ∈ activeTasksAt I σ i, I.req j k ≤ I.cap k := h.2.2 k i hi

/-- Under `IsRCPSPFeasible I σ`, at most one energy-intensive task is active in any horizon
interval `i`, because `R₀` has unitary capacity. -/
theorem IsRCPSPFeasible.eq_of_mem_activeTasksAt [Fintype Task] {I : RCPSPTOUInstance Task Res}
    {σ : Task → ℕ} (h : IsRCPSPFeasible I σ) {i : ℕ} (hi : i ∈ horizonSet I.horizon)
    {u v : Task} (hu : u ∈ energyTasks I) (hv : v ∈ energyTasks I)
    (hua : u ∈ activeTasksAt I σ i) (hva : v ∈ activeTasksAt I σ i) : u = v := by
  classical
  by_contra hne
  have hle : I.req u I.energyRes + I.req v I.energyRes ≤
      ∑ j ∈ activeTasksAt I σ i, I.req j I.energyRes := by
    have hpair : ({u, v} : Finset Task) ⊆ activeTasksAt I σ i := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset hpair (f := fun j ↦ I.req j I.energyRes)
    simpa [Finset.sum_pair hne] using hsum
  have hcap := h.cap_le I.energyRes hi
  rw [I.energyRes_cap] at hcap
  simp only [mem_energyTasks_iff] at hu hv
  omega

/-- Makespan `C_{max} = max_{j ∈ T} (σ_j + p_j)` of schedule `σ`. -/
def makespan [Fintype Task] (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) : ℕ :=
  Finset.univ.sup fun j ↦ σ j + I.procTime j

/-- Definitional formula for `makespan`. -/
lemma makespan_def [Fintype Task] (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) :
    makespan I σ = Finset.univ.sup fun j ↦ σ j + I.procTime j := rfl

/-- Every task's completion time is bounded above by the makespan. -/
lemma completionTime_le_makespan [Fintype Task] (I : RCPSPTOUInstance Task Res)
    (σ : Task → ℕ) (j : Task) : completionTime I σ j ≤ makespan I σ :=
  Finset.le_sup (f := fun t ↦ σ t + I.procTime t) (Finset.mem_univ j)

/-- Upper-bound characterization of `makespan`. -/
lemma makespan_le_iff [Fintype Task] (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) {q : ℕ} :
    makespan I σ ≤ q ↔ ∀ j, σ j + I.procTime j ≤ q := by simp [makespan, Finset.sup_le_iff]

/-- Any RCPSP-feasible schedule has makespan at most `I.horizon`. -/
lemma IsRCPSPFeasible.makespan_le_horizon [Fintype Task] {I : RCPSPTOUInstance Task Res}
    {σ : Task → ℕ} (h : IsRCPSPFeasible I σ) : makespan I σ ≤ I.horizon :=
  (makespan_le_iff I σ).mpr h.within_horizon

/-- On a nonempty task type, some task attains `makespan I σ`. -/
theorem exists_completionTime_eq_makespan [Fintype Task] [Nonempty Task]
    (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ) :
    ∃ j : Task, completionTime I σ j = makespan I σ := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun t ↦ σ t + I.procTime t
  exact ⟨j, hj.symm⟩

/-- Processing energy cost `c^{job}_{j, s} = ∑_{i=s+1}^{s+p_j} c_i · P(proc, proc)` of
starting task `j` at 0-indexed time `s`. -/
def jobEnergyCost (I : RCPSPTOUInstance Task Res) (j : Task) (s : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (s + 1) (s + I.procTime j), I.energyCost i * (I.diagram.procPower : ℝ)

/-- Definitional formula for `jobEnergyCost`. -/
lemma jobEnergyCost_def (I : RCPSPTOUInstance Task Res) (j : Task) (s : ℕ) :
    jobEnergyCost I j s =
      ∑ i ∈ Finset.Icc (s + 1) (s + I.procTime j), I.energyCost i * (I.diagram.procPower : ℝ) :=
  rfl

/-- Factored form of `jobEnergyCost` pulling out `P(proc, proc)`. -/
lemma jobEnergyCost_eq_mul_sum (I : RCPSPTOUInstance Task Res) (j : Task) (s : ℕ) :
    jobEnergyCost I j s =
      (I.diagram.procPower : ℝ) * ∑ i ∈ Finset.Icc (s + 1) (s + I.procTime j), I.energyCost i := by
  rw [jobEnergyCost_def, ← Finset.sum_mul, mul_comm]

/-- Equivalence of `jobEnergyCost` with the 1-indexed interval window `Icc i' (i' + p_j - 1)`
where `i' = s + 1`. -/
lemma jobEnergyCost_eq_Icc_one_indexed (I : RCPSPTOUInstance Task Res) (j : Task) (s : ℕ) :
    jobEnergyCost I j s =
      ∑ i ∈ Finset.Icc (s + 1) ((s + 1) + I.procTime j - 1),
        I.energyCost i * (I.diagram.procPower : ℝ) := by
  have hp := I.procTime_pos j
  have hsub : (s + 1) + I.procTime j - 1 = s + I.procTime j := by omega
  rw [hsub, jobEnergyCost_def]

/-- Normalized bi-objective cost `α · (1 / lbTEC) · tec + (1 - α) · (1 / lbRCPSP) · C_{max}`. -/
noncomputable def combinedObj (α lbTEC lbRCPSP : ℝ) (tec : ℝ) (cmax : ℕ) : ℝ :=
  α * (1 / lbTEC) * tec + (1 - α) * (1 / lbRCPSP) * (cmax : ℝ)

/-- Definitional formula for `combinedObj`. -/
lemma combinedObj_def (α lbTEC lbRCPSP : ℝ) (tec : ℝ) (cmax : ℕ) :
    combinedObj α lbTEC lbRCPSP tec cmax =
      α * (1 / lbTEC) * tec + (1 - α) * (1 / lbRCPSP) * (cmax : ℝ) := rfl

/-- At `α = 0`, `combinedObj` reduces to the normalized makespan objective. -/
@[simp]
lemma combinedObj_zero (lbTEC lbRCPSP tec : ℝ) (cmax : ℕ) :
    combinedObj 0 lbTEC lbRCPSP tec cmax = (1 / lbRCPSP) * (cmax : ℝ) := by simp [combinedObj]

/-- At `α = 1`, `combinedObj` reduces to the normalized total energy cost objective. -/
@[simp]
lemma combinedObj_one (lbTEC lbRCPSP tec : ℝ) (cmax : ℕ) :
    combinedObj 1 lbTEC lbRCPSP tec cmax = (1 / lbTEC) * tec := by simp [combinedObj]

/-- At `α = 1 / 2`, both normalized objectives enter with equal weight `1 / 2`. -/
lemma combinedObj_half (lbTEC lbRCPSP tec : ℝ) (cmax : ℕ) :
    combinedObj (1 / 2) lbTEC lbRCPSP tec cmax =
      (1 / 2) * ((1 / lbTEC) * tec + (1 / lbRCPSP) * (cmax : ℝ)) := by
  simp only [combinedObj]; ring

/-- Monotonicity of `combinedObj` in `tec` and `cmax` for `α ∈ [0, 1]` and positive normalization
constants `lbTEC > 0`, `lbRCPSP > 0`. -/
theorem combinedObj_mono {α lbTEC lbRCPSP tec₁ tec₂ : ℝ} {cmax₁ cmax₂ : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (htec_pos : 0 < lbTEC) (hrcpsp_pos : 0 < lbRCPSP)
    (htec : tec₁ ≤ tec₂) (hcmax : cmax₁ ≤ cmax₂) :
    combinedObj α lbTEC lbRCPSP tec₁ cmax₁ ≤ combinedObj α lbTEC lbRCPSP tec₂ cmax₂ := by
  unfold combinedObj
  have hc1 : 0 ≤ α * (1 / lbTEC) := mul_nonneg hα0 (one_div_nonneg.mpr htec_pos.le)
  have hc2 : 0 ≤ (1 - α) * (1 / lbRCPSP) :=
    mul_nonneg (sub_nonneg.mpr hα1) (one_div_nonneg.mpr hrcpsp_pos.le)
  exact add_le_add (mul_le_mul_of_nonneg_left htec hc1)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcmax) hc2)

end Schedules

/-! ### Time-expanded machine state trajectories and SPACES graph -/

section StatePaths

/-- Time-expanded state trajectory from `(s₁, t₁)` to `(s₂, t₂)` in the transition diagram `D`.
Each step transitions from `(s₂, t₂)` to `(s₃, t₂ + d)` along a feasible edge of duration
`d = T(s₂, s₃)`. -/
inductive StatePath (D : TransitionDiagram) :
    MachineState → ℕ → MachineState → ℕ → Type
  /-- Empty trajectory remaining at `(s, t)`. -/
  | nil (s : MachineState) (t : ℕ) : StatePath D s t s t
  /-- Append a single transition `(s₂, s₃)` of duration `d` starting at time `t₂`. -/
  | cons {s₁ t₁ s₂ t₂ s₃ : _} (p : StatePath D s₁ t₁ s₂ t₂) (d : ℕ)
      (hd : D.transTime s₂ s₃ = d) : StatePath D s₁ t₁ s₃ (t₂ + d)

namespace StatePath

/-- Any `StatePath` satisfies `t₁ ≤ t₂`. -/
theorem le_end {D : TransitionDiagram} {s₁ s₂ : MachineState} {t₁ t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) : t₁ ≤ t₂ := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ _ ih => omega

/-- Any `StatePath` whose start and end states differ satisfies `t₁ < t₂`. -/
lemma lt_end_of_ne {D : TransitionDiagram} {s₁ s₂ : MachineState} {t₁ t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) (hne : s₁ ≠ s₂) : t₁ < t₂ := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons s' t' s'' p' d hd _ =>
    have hdpos := D.transTime_pos s' s'' d hd
    have hle := p'.le_end
    omega

/-- Any `StatePath` with `t₂ ≤ t₁` has `s₁ = s₂`. -/
lemma eq_start_of_le {D : TransitionDiagram} {s₁ s₂ : MachineState} {t₁ t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) (hle : t₂ ≤ t₁) : s₁ = s₂ := by
  induction p with
  | nil => rfl
  | @cons s' t' s'' p' d hd _ =>
    have hdpos := D.transTime_pos s' s'' d hd
    have hp := p'.le_end
    omega

/-- Concatenation of compatible time-expanded state paths. -/
def comp {D : TransitionDiagram} {s₁ t₁ s₂ t₂ s₃ t₃}
    (p : StatePath D s₁ t₁ s₂ t₂) : StatePath D s₂ t₂ s₃ t₃ → StatePath D s₁ t₁ s₃ t₃
  | .nil _ _ => p
  | .cons q d hd => .cons (p.comp q) d hd

/-- Right identity for `StatePath.comp`. -/
@[simp]
lemma comp_nil {D : TransitionDiagram} {s₁ t₁ s₂ t₂} (p : StatePath D s₁ t₁ s₂ t₂) :
    p.comp (.nil s₂ t₂) = p := by simp [comp]

/-- Appending a `cons` step on the right of `StatePath.comp`. -/
@[simp]
lemma comp_cons {D : TransitionDiagram} {s₁ t₁ s₂ t₂ s₃ t₃ s₄}
    (p : StatePath D s₁ t₁ s₂ t₂) (q : StatePath D s₂ t₂ s₃ t₃)
    (d : ℕ) (hd : D.transTime s₃ s₄ = d) :
    p.comp (q.cons d hd) = (p.comp q).cons d hd := by simp [comp]

/-- Left identity for `StatePath.comp`. -/
@[simp]
lemma nil_comp {D : TransitionDiagram} {s₁ t₁ s₂ t₂} (q : StatePath D s₁ t₁ s₂ t₂) :
    (.nil s₁ t₁ : StatePath D s₁ t₁ s₁ t₁).comp q = q := by
  induction q with
  | nil => rfl
  | cons _ d hd ih => simp [comp_cons, ih]

/-- Associativity of `StatePath.comp`. -/
lemma comp_assoc {D : TransitionDiagram} {s₁ t₁ s₂ t₂ s₃ t₃ s₄ t₄}
    (p : StatePath D s₁ t₁ s₂ t₂) (q : StatePath D s₂ t₂ s₃ t₃) (r : StatePath D s₃ t₃ s₄ t₄) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  induction r with
  | nil => simp
  | cons _ d hd ih => simp [comp_cons, ih]

/-- Total TOU energy cost incurred along a `StatePath` under price profile `c`. -/
def energyCost {D : TransitionDiagram} (c : ℕ → ℝ) {s₁ : MachineState} {t₁ : ℕ}
    {s₂ : MachineState} {t₂ : ℕ} : StatePath D s₁ t₁ s₂ t₂ → ℝ
  | .nil _ _ => 0
  | @StatePath.cons _ _ _ s₂ t₂ s₃ p d _ =>
      p.energyCost c + (D.transPowerNat s₂ s₃ : ℝ) * ∑ i ∈ Finset.Icc (t₂ + 1) (t₂ + d), c i

/-- Energy cost of an empty path is `0`. -/
@[simp]
lemma energyCost_nil {D : TransitionDiagram} (c : ℕ → ℝ) (s : MachineState) (t : ℕ) :
    (StatePath.nil s t : StatePath D s t s t).energyCost c = 0 := by simp [energyCost]

/-- Energy cost of appending a transition step. -/
@[simp]
lemma energyCost_cons {D : TransitionDiagram} (c : ℕ → ℝ) {s₁ t₁ s₂ t₂ s₃ : _}
    (p : StatePath D s₁ t₁ s₂ t₂) (d : ℕ) (hd : D.transTime s₂ s₃ = d) :
    (p.cons d hd).energyCost c =
      p.energyCost c + (D.transPowerNat s₂ s₃ : ℝ) * ∑ i ∈ Finset.Icc (t₂ + 1) (t₂ + d), c i := by
  simp [energyCost]

/-- Additivity of `StatePath.energyCost` under path concatenation. -/
theorem energyCost_comp {D : TransitionDiagram} (c : ℕ → ℝ) {s₁ t₁ s₂ t₂ s₃ t₃}
    (p : StatePath D s₁ t₁ s₂ t₂) (q : StatePath D s₂ t₂ s₃ t₃) :
    (p.comp q).energyCost c = p.energyCost c + q.energyCost c := by
  induction q with
  | nil => simp
  | cons _ _ _ ih => simp [comp_cons, ih, add_assoc]

/-- Transition pair `(s, s')` executed by `p` during the 1-indexed interval `i ∈ Icc (t₁ + 1) t₂`
(defaulting to `(.off, .off)` outside the path's span). -/
def transAt {D : TransitionDiagram} {s₁ : MachineState} {t₁ : ℕ}
    {s₂ : MachineState} {t₂ : ℕ} : StatePath D s₁ t₁ s₂ t₂ → ℕ → MachineState × MachineState
  | .nil _ _, _ => (.off, .off)
  | @StatePath.cons _ _ _ s₂ t₂ s₃ p d _, i =>
      if t₂ + 1 ≤ i ∧ i ≤ t₂ + d then (s₂, s₃) else p.transAt i

/-- `transAt` evaluation on a `cons` step inside the appended transition window. -/
lemma transAt_cons_of_mem {D : TransitionDiagram} {s₁ t₁ s₂ t₂ s₃ : _}
    (p : StatePath D s₁ t₁ s₂ t₂) {d : ℕ} (hd : D.transTime s₂ s₃ = d)
    {i : ℕ} (hi1 : t₂ + 1 ≤ i) (hi2 : i ≤ t₂ + d) :
    (p.cons d hd).transAt i = (s₂, s₃) := by simp [transAt, hi1, hi2]

/-- `transAt` evaluation on a `cons` step before `t₂ + 1`. -/
lemma transAt_cons_of_le {D : TransitionDiagram} {s₁ t₁ s₂ t₂ s₃ : _}
    (p : StatePath D s₁ t₁ s₂ t₂) {d : ℕ} (hd : D.transTime s₂ s₃ = d)
    {i : ℕ} (hi : i ≤ t₂) :
    (p.cons d hd).transAt i = p.transAt i := by
  simp only [transAt]
  split_ifs
  · omega
  · rfl

/-- `transAt` on a concatenated path `p.comp q` for intervals `i ≤ t₂` agrees with `p.transAt i`. -/
lemma transAt_comp_left {D : TransitionDiagram} {s₁ t₁ s₂ t₂ s₃ t₃}
    (p : StatePath D s₁ t₁ s₂ t₂) (q : StatePath D s₂ t₂ s₃ t₃) {i : ℕ} (hi : i ≤ t₂) :
    (p.comp q).transAt i = p.transAt i := by
  induction q with
  | nil => simp
  | @cons s' t' s'' q' d hd ih =>
    have hle : t₂ ≤ t' := q'.le_end
    rw [comp_cons, transAt_cons_of_le (p.comp q') hd (hi.trans hle), ih]

/-- `transAt` on a concatenated path `p.comp q` for intervals `t₂ + 1 ≤ i ≤ t₃` agrees with
`q.transAt i`. -/
lemma transAt_comp_right {D : TransitionDiagram} {s₁ t₁ s₂ t₂ s₃ t₃}
    (p : StatePath D s₁ t₁ s₂ t₂) (q : StatePath D s₂ t₂ s₃ t₃) {i : ℕ}
    (hi1 : t₂ + 1 ≤ i) (hi2 : i ≤ t₃) :
    (p.comp q).transAt i = q.transAt i := by
  induction q with
  | nil => omega
  | @cons s' t' s'' q' d hd ih =>
    by_cases hwin : t' + 1 ≤ i ∧ i ≤ t' + d
    · rw [comp_cons, transAt_cons_of_mem (p.comp q') hd hwin.1 hwin.2,
        transAt_cons_of_mem q' hd hwin.1 hwin.2]
    · have hle : i ≤ t' := by omega
      rw [comp_cons, transAt_cons_of_le (p.comp q') hd hle, transAt_cons_of_le q' hd hle, ih hle]

/-- Equivalence of `StatePath.energyCost` with the interval-by-interval TOU formula
`∑ i ∈ Icc (t₁ + 1) t₂, c_i · P(Ω_i)`. -/
theorem energyCost_eq_sum_intervals {D : TransitionDiagram} (c : ℕ → ℝ)
    {s₁ t₁ s₂ t₂} (p : StatePath D s₁ t₁ s₂ t₂) :
    p.energyCost c =
      ∑ i ∈ Finset.Icc (t₁ + 1) t₂,
        c i * (D.transPowerNat (p.transAt i).1 (p.transAt i).2 : ℝ) := by
  induction p with
  | nil => simp
  | @cons s₂ t₂ s₃ p' d hd ih =>
    have hle : t₁ ≤ t₂ := p'.le_end
    have hpart : Finset.Icc (t₁ + 1) (t₂ + d) =
        Finset.Icc (t₁ + 1) t₂ ∪ Finset.Icc (t₂ + 1) (t₂ + d) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (t₁ + 1) t₂) (Finset.Icc (t₂ + 1) (t₂ + d)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_Icc] at hi1 hi2; omega
    rw [energyCost_cons, ih, hpart, Finset.sum_union hdisj]
    have hleft : ∑ i ∈ Finset.Icc (t₁ + 1) t₂,
        c i * (D.transPowerNat ((p'.cons d hd).transAt i).1 ((p'.cons d hd).transAt i).2 : ℝ) =
        ∑ i ∈ Finset.Icc (t₁ + 1) t₂,
          c i * (D.transPowerNat (p'.transAt i).1 (p'.transAt i).2 : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [transAt_cons_of_le p' hd (Finset.mem_Icc.mp hi).2]
    have hright : ∑ i ∈ Finset.Icc (t₂ + 1) (t₂ + d),
        c i * (D.transPowerNat ((p'.cons d hd).transAt i).1 ((p'.cons d hd).transAt i).2 : ℝ) =
        (D.transPowerNat s₂ s₃ : ℝ) * ∑ i ∈ Finset.Icc (t₂ + 1) (t₂ + d), c i := by
      calc ∑ i ∈ Finset.Icc (t₂ + 1) (t₂ + d),
            c i * (D.transPowerNat ((p'.cons d hd).transAt i).1
              ((p'.cons d hd).transAt i).2 : ℝ)
          = ∑ i ∈ Finset.Icc (t₂ + 1) (t₂ + d), c i * (D.transPowerNat s₂ s₃ : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hm := Finset.mem_Icc.mp hi
              rw [transAt_cons_of_mem p' hd hm.1 hm.2]
        _ = (D.transPowerNat s₂ s₃ : ℝ) * ∑ i ∈ Finset.Icc (t₂ + 1) (t₂ + d), c i := by
            rw [← Finset.sum_mul, mul_comm]
    rw [hleft, hright]

/-- Interval `i` is traversed by a `(.proc, .proc)` processing step of `p`. -/
def isProcInterval {D : TransitionDiagram} {s₁ s₂ : MachineState} {t₁ t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) (i : ℕ) : Prop :=
  t₁ + 1 ≤ i ∧ i ≤ t₂ ∧ p.transAt i = (.proc, .proc)

/-- Definitional formula for `StatePath.isProcInterval`. -/
lemma isProcInterval_def {D : TransitionDiagram} {s₁ s₂ : MachineState} {t₁ t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) (i : ℕ) :
    p.isProcInterval i = (t₁ + 1 ≤ i ∧ i ≤ t₂ ∧ p.transAt i = (.proc, .proc)) := rfl

/-- Characterization of `StatePath.isProcInterval`. -/
@[simp, grind =]
lemma isProcInterval_iff {D : TransitionDiagram} {s₁ s₂ : MachineState} {t₁ t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) (i : ℕ) :
    p.isProcInterval i ↔ t₁ + 1 ≤ i ∧ i ≤ t₂ ∧ p.transAt i = (.proc, .proc) := Iff.rfl

/-- Compatibility of `isProcInterval` with path concatenation on the left prefix. -/
lemma isProcInterval_comp_left {D : TransitionDiagram} {s₁ t₁ s₂ t₂ s₃ t₃}
    (p : StatePath D s₁ t₁ s₂ t₂) (q : StatePath D s₂ t₂ s₃ t₃) {i : ℕ}
    (hi : i ≤ t₂) (hp : p.isProcInterval i) : (p.comp q).isProcInterval i :=
  ⟨hp.1, hi.trans q.le_end, by rw [transAt_comp_left p q hi]; exact hp.2.2⟩

/-- Compatibility of `isProcInterval` with path concatenation on the right suffix. -/
lemma isProcInterval_comp_right {D : TransitionDiagram} {s₁ t₁ s₂ t₂ s₃ t₃}
    (p : StatePath D s₁ t₁ s₂ t₂) (q : StatePath D s₂ t₂ s₃ t₃) {i : ℕ}
    (hi : t₂ + 1 ≤ i) (hq : q.isProcInterval i) : (p.comp q).isProcInterval i := by
  have hle : t₁ ≤ t₂ := p.le_end
  exact ⟨by omega, hq.2.1, by rw [transAt_comp_right p q hi hq.2.1]; exact hq.2.2⟩

/-- Predicate asserting that `p` stays in state `off` during its first interval `t₁ + 1`. -/
def startsOff {D : TransitionDiagram} {s₁ s₂ : MachineState} {t₁ t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) : Prop :=
  t₁ < t₂ ∧ p.transAt (t₁ + 1) = (.off, .off)

/-- Definitional formula for `StatePath.startsOff`. -/
lemma startsOff_def {D : TransitionDiagram} {s₁ s₂ : MachineState} {t₁ t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) :
    p.startsOff = (t₁ < t₂ ∧ p.transAt (t₁ + 1) = (.off, .off)) := rfl

/-- Characterization of `StatePath.startsOff`. -/
@[simp, grind =]
lemma startsOff_iff {D : TransitionDiagram} {s₁ s₂ : MachineState} {t₁ t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) :
    p.startsOff ↔ t₁ < t₂ ∧ p.transAt (t₁ + 1) = (.off, .off) := Iff.rfl

/-- Predicate asserting that `p` stays in state `off` during its final interval `t₂`. -/
def endsOff {D : TransitionDiagram} {s₁ s₂ : MachineState} {t₁ t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) : Prop :=
  t₁ < t₂ ∧ p.transAt t₂ = (.off, .off)

/-- Definitional formula for `StatePath.endsOff`. -/
lemma endsOff_def {D : TransitionDiagram} {s₁ s₂ : MachineState} {t₁ t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) :
    p.endsOff = (t₁ < t₂ ∧ p.transAt t₂ = (.off, .off)) := rfl

/-- Characterization of `StatePath.endsOff`. -/
@[simp, grind =]
lemma endsOff_iff {D : TransitionDiagram} {s₁ s₂ : MachineState} {t₁ t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) :
    p.endsOff ↔ t₁ < t₂ ∧ p.transAt t₂ = (.off, .off) := Iff.rfl

private def revSources {D : TransitionDiagram} {s₁ : MachineState} {t₁ : ℕ}
    {s₂ : MachineState} {t₂ : ℕ} : StatePath D s₁ t₁ s₂ t₂ → List MachineState
  | .nil _ _ => []
  | @StatePath.cons _ _ _ s₂ _ _ p _ _ => s₂ :: p.revSources

@[simp]
private lemma revSources_nil {D : TransitionDiagram} (s : MachineState) (t : ℕ) :
    (StatePath.nil s t : StatePath D s t s t).revSources = [] := by simp [revSources]

@[simp]
private lemma revSources_cons {D : TransitionDiagram} {s₁ t₁ s₂ t₂ s₃ : _}
    (p : StatePath D s₁ t₁ s₂ t₂) (d : ℕ) (hd : D.transTime s₂ s₃ = d) :
    (p.cons d hd).revSources = s₂ :: p.revSources := by simp [revSources]

private lemma revSources_length_le {D : TransitionDiagram} {s₁ t₁ s₂ t₂}
    (p : StatePath D s₁ t₁ s₂ t₂) : p.revSources.length ≤ t₂ - t₁ := by
  induction p with
  | nil => simp
  | @cons s' t' s'' p' d hd ih =>
    have hpos := D.transTime_pos s' s'' d hd
    have hle := p'.le_end
    simp only [revSources_cons, List.length_cons]
    omega

private lemma revSources_injective_aux {D : TransitionDiagram} {s₁ t₁} :
    ∀ {s₂ t₂} (p₁ : StatePath D s₁ t₁ s₂ t₂) {s₂' t₂'} (p₂ : StatePath D s₁ t₁ s₂' t₂'),
      s₂ = s₂' → t₂ = t₂' → p₁.revSources = p₂.revSources → HEq p₁ p₂
  | _, _, .nil _ _, _, _, .nil _ _, _, _, _ => HEq.rfl
  | _, _, .nil _ _, _, _, @StatePath.cons _ _ _ _ _ _ _ _ _, _, _, h => by
    simp only [revSources_nil, revSources_cons] at h
    cases h
  | _, _, @StatePath.cons _ _ _ _ _ _ _ _ _, _, _, .nil _ _, _, _, h => by
    simp only [revSources_cons, revSources_nil] at h
    cases h
  | _, _, @StatePath.cons _ _ _ s' t' s'' p₁' d₁ hd₁,
    _, _, @StatePath.cons _ _ _ s''' t''' s'''' p₂' d₂ hd₂, hs, ht, h => by
    subst hs
    simp only [revSources_cons, List.cons.injEq] at h
    obtain ⟨rfl, htail⟩ := h
    obtain rfl : d₁ = d₂ := WithTop.coe_inj.mp (hd₁.symm.trans hd₂)
    have ht_eq : t' = t''' := by omega
    have ih := revSources_injective_aux p₁' p₂' rfl ht_eq htail
    subst ht_eq
    cases eq_of_heq ih
    exact HEq.rfl

private lemma revSourcesToFun_injective {D : TransitionDiagram} (s₁ : MachineState) (t₁ : ℕ)
    (s₂ : MachineState) (t₂ : ℕ) :
    Function.Injective
      (fun (p : StatePath D s₁ t₁ s₂ t₂) (i : Fin (t₂ - t₁ + 1)) ↦ p.revSources[i.1]?) := by
  intro p₁ p₂ h
  apply eq_of_heq
  refine revSources_injective_aux p₁ p₂ rfl rfl (List.ext_getElem? fun i ↦ ?_)
  by_cases hi : i < t₂ - t₁ + 1
  · exact congrFun h ⟨i, hi⟩
  · have h1 : p₁.revSources.length ≤ i := p₁.revSources_length_le.trans (by omega)
    have h2 : p₂.revSources.length ≤ i := p₂.revSources_length_le.trans (by omega)
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-- There are only finitely many `StatePath D s₁ t₁ s₂ t₂` trajectories between any two
time-indexed states. -/
instance instFinite {D : TransitionDiagram} (s₁ : MachineState) (t₁ : ℕ)
    (s₂ : MachineState) (t₂ : ℕ) : Finite (StatePath D s₁ t₁ s₂ t₂) :=
  Finite.of_injective _ (revSourcesToFun_injective s₁ t₁ s₂ t₂)

end StatePath

/-! ### SPACES optimal transition costs and segment-replacement optimality -/

/-- The set of energy costs achieved by all `StatePath D s₁ t₁ s₂ t₂` trajectories is finite. -/
theorem finite_range_statePath_energyCost (c : ℕ → ℝ) (D : TransitionDiagram)
    (s₁ : MachineState) (t₁ : ℕ) (s₂ : MachineState) (t₂ : ℕ) :
    (Set.range (fun p : StatePath D s₁ t₁ s₂ t₂ ↦ p.energyCost c)).Finite := Set.finite_range _

/-- Optimal SPACES transition cost `c^*(t₁, t₂)` in `WithTop ℝ` from `(s₁, t₁)` to `(s₂, t₂)`,
equal to the minimum energy cost over all feasible `StatePath` trajectories (and `⊤` when none
exists). -/
noncomputable def spacesOptCost (c : ℕ → ℝ) (D : TransitionDiagram)
    (s₁ : MachineState) (t₁ : ℕ) (s₂ : MachineState) (t₂ : ℕ) : WithTop ℝ := by
  classical
  exact if h : Nonempty (StatePath D s₁ t₁ s₂ t₂) then
    (((finite_range_statePath_energyCost c D s₁ t₁ s₂ t₂).toFinset.inf'
      ⟨h.some.energyCost c,
        (Set.Finite.mem_toFinset (finite_range_statePath_energyCost c D s₁ t₁ s₂ t₂)).mpr
          ⟨h.some, rfl⟩⟩
      (fun x : ℝ ↦ x) : ℝ) : WithTop ℝ)
  else ⊤

/-- Definitional formula for `spacesOptCost`. -/
lemma spacesOptCost_def (c : ℕ → ℝ) (D : TransitionDiagram)
    (s₁ : MachineState) (t₁ : ℕ) (s₂ : MachineState) (t₂ : ℕ) :
    spacesOptCost c D s₁ t₁ s₂ t₂ =
      (by classical
        exact if h : Nonempty (StatePath D s₁ t₁ s₂ t₂) then
          (((finite_range_statePath_energyCost c D s₁ t₁ s₂ t₂).toFinset.inf'
            ⟨h.some.energyCost c,
              (Set.Finite.mem_toFinset (finite_range_statePath_energyCost c D s₁ t₁ s₂ t₂)).mpr
                ⟨h.some, rfl⟩⟩
            (fun x : ℝ ↦ x) : ℝ) : WithTop ℝ)
        else ⊤) := rfl

/-- When no `StatePath` exists between `(s₁, t₁)` and `(s₂, t₂)`, `spacesOptCost` is `⊤`. -/
lemma spacesOptCost_eq_top_of_isEmpty (c : ℕ → ℝ) (D : TransitionDiagram)
    {s₁ : MachineState} {t₁ : ℕ} {s₂ : MachineState} {t₂ : ℕ}
    (h : IsEmpty (StatePath D s₁ t₁ s₂ t₂)) :
    spacesOptCost c D s₁ t₁ s₂ t₂ = ⊤ := by
  classical
  rw [spacesOptCost_def]
  split_ifs with hne
  · exact absurd hne (not_nonempty_iff.mpr h)
  · rfl

/-- `spacesOptCost c D s₁ t₁ s₂ t₂ ≠ ⊤` iff there exists a `StatePath` from `(s₁, t₁)` to
`(s₂, t₂)`. -/
@[grind =]
lemma spacesOptCost_ne_top_iff (c : ℕ → ℝ) (D : TransitionDiagram)
    (s₁ : MachineState) (t₁ : ℕ) (s₂ : MachineState) (t₂ : ℕ) :
    spacesOptCost c D s₁ t₁ s₂ t₂ ≠ ⊤ ↔ Nonempty (StatePath D s₁ t₁ s₂ t₂) := by
  classical
  rw [spacesOptCost_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ WithTop.coe_ne_top⟩
  · exact ⟨fun hne ↦ absurd rfl hne, fun hp ↦ absurd hp h⟩

/-- `spacesOptCost c D s₁ t₁ s₂ t₂ = ⊤` iff no `StatePath` connects `(s₁, t₁)` to `(s₂, t₂)`. -/
@[simp, grind =]
lemma spacesOptCost_eq_top_iff (c : ℕ → ℝ) (D : TransitionDiagram)
    (s₁ : MachineState) (t₁ : ℕ) (s₂ : MachineState) (t₂ : ℕ) :
    spacesOptCost c D s₁ t₁ s₂ t₂ = ⊤ ↔ IsEmpty (StatePath D s₁ t₁ s₂ t₂) := by
  rw [← not_iff_not, ← ne_eq, spacesOptCost_ne_top_iff, not_isEmpty_iff]

/-- Every `StatePath` has energy cost at least `spacesOptCost`. -/
theorem spacesOptCost_le_energyCost (c : ℕ → ℝ) {D : TransitionDiagram}
    {s₁ : MachineState} {t₁ : ℕ} {s₂ : MachineState} {t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) :
    spacesOptCost c D s₁ t₁ s₂ t₂ ≤ (p.energyCost c : WithTop ℝ) := by
  classical
  rw [spacesOptCost_def]
  split_ifs with h
  · rw [WithTop.coe_le_coe]
    exact Finset.inf'_le (f := fun x : ℝ ↦ x)
      ((Set.Finite.mem_toFinset (finite_range_statePath_energyCost c D s₁ t₁ s₂ t₂)).mpr ⟨p, rfl⟩)
  · exact absurd ⟨p⟩ h

/-- Whenever `(s₁, t₁)` can reach `(s₂, t₂)` in `D`, there exists an optimal `StatePath` attaining
`spacesOptCost` and minimizing energy cost over all trajectories. -/
theorem exists_statePath_energyCost_eq_spacesOptCost (c : ℕ → ℝ) {D : TransitionDiagram}
    {s₁ : MachineState} {t₁ : ℕ} {s₂ : MachineState} {t₂ : ℕ}
    (hne : Nonempty (StatePath D s₁ t₁ s₂ t₂)) :
    ∃ p : StatePath D s₁ t₁ s₂ t₂,
      (p.energyCost c : WithTop ℝ) = spacesOptCost c D s₁ t₁ s₂ t₂ ∧
        ∀ q : StatePath D s₁ t₁ s₂ t₂, p.energyCost c ≤ q.energyCost c := by
  classical
  have hfin_ne : (finite_range_statePath_energyCost c D s₁ t₁ s₂ t₂).toFinset.Nonempty :=
    ⟨hne.some.energyCost c,
      (Set.Finite.mem_toFinset (finite_range_statePath_energyCost c D s₁ t₁ s₂ t₂)).mpr
        ⟨hne.some, rfl⟩⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_inf' hfin_ne (fun x : ℝ ↦ x)
  obtain ⟨p, hp_eq⟩ :=
    (Set.Finite.mem_toFinset (finite_range_statePath_energyCost c D s₁ t₁ s₂ t₂)).mp hr_mem
  dsimp only at hp_eq
  refine ⟨p, ?_, fun q ↦ ?_⟩
  · rw [spacesOptCost_def]
    split_ifs
    rw [WithTop.coe_inj, hp_eq, ← hr_eq]
  · have hle := spacesOptCost_le_energyCost c q
    rw [spacesOptCost_def] at hle
    split_ifs at hle
    rw [WithTop.coe_le_coe] at hle
    rw [hp_eq, ← hr_eq]
    exact hle

/-- **SPACES decomposition bound**: `spacesOptCost` bounds every concatenated trajectory
`p₁.comp p₂` from below. -/
theorem spacesOptCost_le_comp_energyCost (c : ℕ → ℝ) {D : TransitionDiagram}
    {s₁ t₁ s₂ t₂ s₃ t₃} (p₁ : StatePath D s₁ t₁ s₂ t₂) (p₂ : StatePath D s₂ t₂ s₃ t₃) :
    spacesOptCost c D s₁ t₁ s₃ t₃ ≤ ((p₁.comp p₂).energyCost c : WithTop ℝ) :=
  spacesOptCost_le_energyCost c (p₁.comp p₂)

/-- Subadditivity of `spacesOptCost` across intermediate `(s₂, t₂)` states. -/
theorem spacesOptCost_le_add (c : ℕ → ℝ) (D : TransitionDiagram)
    (s₁ : MachineState) (t₁ : ℕ) (s₂ : MachineState) (t₂ : ℕ) (s₃ : MachineState) (t₃ : ℕ) :
    spacesOptCost c D s₁ t₁ s₃ t₃ ≤
      spacesOptCost c D s₁ t₁ s₂ t₂ + spacesOptCost c D s₂ t₂ s₃ t₃ := by
  by_cases h1 : Nonempty (StatePath D s₁ t₁ s₂ t₂)
  · by_cases h2 : Nonempty (StatePath D s₂ t₂ s₃ t₃)
    · obtain ⟨p₁, hp₁, _⟩ := exists_statePath_energyCost_eq_spacesOptCost c h1
      obtain ⟨p₂, hp₂, _⟩ := exists_statePath_energyCost_eq_spacesOptCost c h2
      rw [← hp₁, ← hp₂, ← WithTop.coe_add, ← StatePath.energyCost_comp]
      exact spacesOptCost_le_energyCost c (p₁.comp p₂)
    · rw [spacesOptCost_eq_top_of_isEmpty c D (not_nonempty_iff.mp h2), WithTop.add_top]
      exact le_top
  · rw [spacesOptCost_eq_top_of_isEmpty c D (not_nonempty_iff.mp h1), WithTop.top_add]
    exact le_top

/-- **SPACES segment-replacement optimality**: replacing any middle segment `seg` of
`(p₁.comp seg).comp p₂` by an optimal SPACES trajectory `seg*` never increases total energy
cost. -/
theorem energyCost_replace_segment_le (c : ℕ → ℝ) {D : TransitionDiagram}
    {s₁ t₁ s_a t_a s_b t_b s₃ t₃}
    (p₁ : StatePath D s₁ t₁ s_a t_a) (seg : StatePath D s_a t_a s_b t_b)
    (p₂ : StatePath D s_b t_b s₃ t₃) (segStar : StatePath D s_a t_a s_b t_b)
    (hopt : (segStar.energyCost c : WithTop ℝ) = spacesOptCost c D s_a t_a s_b t_b) :
    ((p₁.comp segStar).comp p₂).energyCost c ≤ ((p₁.comp seg).comp p₂).energyCost c := by
  have hseg : segStar.energyCost c ≤ seg.energyCost c := by
    have hle := spacesOptCost_le_energyCost c seg
    rw [← hopt, WithTop.coe_le_coe] at hle
    exact hle
  simp only [StatePath.energyCost_comp]
  linarith

end StatePaths

/-! ### Full feasibility and start/end warm-up & shut-down bounds -/

section FullFeasibility

/-- Full feasibility of a schedule-and-trajectory pair `(σ, p)` for an RCPSP-TOU instance `I`:
`σ` is RCPSP-feasible, `p` goes from `(.off, 0)` to `(.off, I.horizon)` starting and ending in
`off`, and every energy-intensive task runs exclusively during `(.proc, .proc)` intervals of `p`. -/
def IsFullFeasible {Task Res : Type*} [Fintype Task] (I : RCPSPTOUInstance Task Res)
    (σ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon) : Prop :=
  IsRCPSPFeasible I σ ∧ p.startsOff ∧ p.endsOff ∧
    ∀ j ∈ energyTasks I, ∀ i ∈ Finset.Icc (σ j + 1) (σ j + I.procTime j), p.isProcInterval i

/-- Definitional formula for `IsFullFeasible`. -/
lemma isFullFeasible_def {Task Res : Type*} [Fintype Task] (I : RCPSPTOUInstance Task Res)
    (σ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon) :
    IsFullFeasible I σ p =
      (IsRCPSPFeasible I σ ∧ p.startsOff ∧ p.endsOff ∧
        ∀ j ∈ energyTasks I, ∀ i ∈ Finset.Icc (σ j + 1) (σ j + I.procTime j),
          p.isProcInterval i) := rfl

/-- Characterization of `IsFullFeasible`. -/
@[simp, grind =]
lemma isFullFeasible_iff {Task Res : Type*} [Fintype Task] (I : RCPSPTOUInstance Task Res)
    (σ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon) :
    IsFullFeasible I σ p ↔
      IsRCPSPFeasible I σ ∧ p.startsOff ∧ p.endsOff ∧
        ∀ j ∈ energyTasks I, ∀ i ∈ Finset.Icc (σ j + 1) (σ j + I.procTime j),
          p.isProcInterval i := Iff.rfl

/-- Replacing an intermediate segment `seg` between `(.proc, t_a)` and `(.proc, t_b)` (disjoint
from all energy-intensive task execution intervals) by an optimal SPACES segment `seg*` preserves
full feasibility and never increases TEC. -/
theorem isFullFeasible_replace_proc_segment {Task Res : Type*} [Fintype Task]
    {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ} {t_a t_b : ℕ}
    (p₁ : StatePath I.diagram .off 0 .proc t_a)
    (seg : StatePath I.diagram .proc t_a .proc t_b)
    (p₂ : StatePath I.diagram .proc t_b .off I.horizon)
    (hfeas : IsFullFeasible I σ ((p₁.comp seg).comp p₂))
    (hdisj : ∀ j ∈ energyTasks I, ∀ i ∈ Finset.Icc (σ j + 1) (σ j + I.procTime j),
      i ≤ t_a ∨ t_b + 1 ≤ i)
    (segStar : StatePath I.diagram .proc t_a .proc t_b)
    (hopt : (segStar.energyCost I.energyCost : WithTop ℝ) =
      spacesOptCost I.energyCost I.diagram .proc t_a .proc t_b) :
    IsFullFeasible I σ ((p₁.comp segStar).comp p₂) ∧
      ((p₁.comp segStar).comp p₂).energyCost I.energyCost ≤
        ((p₁.comp seg).comp p₂).energyCost I.energyCost := by
  have ht_a : 0 < t_a := p₁.lt_end_of_ne (by decide)
  have ht_b : t_b < I.horizon := p₂.lt_end_of_ne (by decide)
  refine ⟨⟨hfeas.1, ?_, ?_, ?_⟩,
    energyCost_replace_segment_le I.energyCost p₁ seg p₂ segStar hopt⟩
  · have hs0 := hfeas.2.1
    simp only [StatePath.startsOff_iff, zero_add] at hs0 ⊢
    refine ⟨hs0.1, ?_⟩
    have h1 : 1 ≤ t_a := ht_a
    rw [StatePath.transAt_comp_left (p₁.comp segStar) p₂ (h1.trans segStar.le_end),
      StatePath.transAt_comp_left p₁ segStar h1]
    have hprev := hs0.2
    rw [StatePath.transAt_comp_left (p₁.comp seg) p₂ (h1.trans seg.le_end),
      StatePath.transAt_comp_left p₁ seg h1] at hprev
    exact hprev
  · have he0 := hfeas.2.2.1
    simp only [StatePath.endsOff_iff] at he0 ⊢
    refine ⟨he0.1, ?_⟩
    have hh : t_b + 1 ≤ I.horizon := ht_b
    rw [StatePath.transAt_comp_right (p₁.comp segStar) p₂ hh le_rfl]
    have hprev := he0.2
    rw [StatePath.transAt_comp_right (p₁.comp seg) p₂ hh le_rfl] at hprev
    exact hprev
  · intro j hj i hi
    have hproc := hfeas.2.2.2 j hj i hi
    rcases hdisj j hj i hi with hle | hge
    · have hproc1 : p₁.isProcInterval i := by
        refine ⟨hproc.1, hle, ?_⟩
        have htrans := hproc.2.2
        rw [StatePath.transAt_comp_left (p₁.comp seg) p₂ (hle.trans seg.le_end),
          StatePath.transAt_comp_left p₁ seg hle] at htrans
        exact htrans
      exact StatePath.isProcInterval_comp_left (p₁.comp segStar) p₂
        (hle.trans segStar.le_end) (StatePath.isProcInterval_comp_left p₁ segStar hle hproc1)
    · have hproc2 : p₂.isProcInterval i := by
        refine ⟨hge, hproc.2.1, ?_⟩
        have htrans := hproc.2.2
        rw [StatePath.transAt_comp_right (p₁.comp seg) p₂ hge hproc.2.1] at htrans
        exact htrans
      exact StatePath.isProcInterval_comp_right (p₁.comp segStar) p₂ hge hproc2

private lemma statePath_warmup_inv_aux {D : TransitionDiagram}
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    {T_up : ℕ} (h_up : D.transTime .off .proc = (T_up : WithTop ℕ))
    {s₁ : MachineState} {t₁ : ℕ} (hs₁ : s₁ = .off) (ht₁ : t₁ = 0)
    {s₂ : MachineState} {t₂ : ℕ} (p : StatePath D s₁ t₁ s₂ t₂) :
    0 < t₂ → p.transAt 1 = (.off, .off) →
      (s₂ ≠ .off → 1 + T_up ≤ t₂) ∧ (∀ i, p.isProcInterval i → 1 + T_up + 1 ≤ i) := by
  subst hs₁ ht₁
  induction p with
  | nil => intro ht _; exact absurd ht (lt_irrefl 0)
  | @cons s' t' s'' p' d hd ih =>
    intro _ h1
    by_cases ht0 : t' = 0
    · have hp_off : .off = s' := p'.eq_start_of_le (by omega)
      subst hp_off
      have hdpos := D.transTime_pos .off s'' d hd
      have htrans1 : (p'.cons d hd).transAt 1 = (.off, s'') :=
        StatePath.transAt_cons_of_mem p' hd (by omega) (by omega)
      rw [h1] at htrans1
      have hs2 : s'' = .off := (Prod.ext_iff.mp htrans1).2.symm
      refine ⟨fun hne ↦ absurd hs2 hne, fun i hi ↦ ?_⟩
      simp only [StatePath.isProcInterval_iff, zero_add] at hi
      have htrans_i := StatePath.transAt_cons_of_mem p' hd (by omega) hi.2.1
      rw [hi.2.2] at htrans_i
      have hcontra : MachineState.off = MachineState.proc := (Prod.ext_iff.mp htrans_i).1.symm
      cases hcontra
    · have htpos : 0 < t' := Nat.pos_of_ne_zero ht0
      have h1' : p'.transAt 1 = (.off, .off) := by
        rwa [StatePath.transAt_cons_of_le p' hd htpos] at h1
      obtain ⟨ihA, ihB⟩ := ih htpos h1'
      constructor
      · intro hs2_ne
        by_cases hs' : s' = .off
        · subst hs'
          have hne_top : D.transTime .off s'' ≠ ⊤ := by rw [hd]; exact WithTop.coe_ne_top
          rcases h_out s'' hne_top with rfl | rfl
          · exact absurd rfl hs2_ne
          · have hdeq : d = T_up := WithTop.coe_inj.mp (hd.symm.trans h_up)
            omega
        · have hle := ihA hs'; omega
      · intro i hi
        simp only [StatePath.isProcInterval_iff, zero_add] at hi
        by_cases hit' : i ≤ t'
        · have htr : p'.transAt i = (.proc, .proc) := by
            simpa [StatePath.transAt_cons_of_le p' hd hit'] using hi.2.2
          exact ihB i ⟨hi.1, hit', htr⟩
        · have htr := StatePath.transAt_cons_of_mem p' hd (by omega) hi.2.1
          rw [hi.2.2] at htr
          have hs'_proc : s' = .proc := (Prod.ext_iff.mp htr).1.symm
          have hle := ihA (by rw [hs'_proc]; decide)
          omega

/-- **Warm-up start-time lower bound**: if `(σ, p)` is fully feasible and `off → proc` is the
unique transition out of `off` other than `off → off`, then every energy-intensive task `j` starts
at `σ j ≥ 1 + T(off, proc)`. -/
theorem start_ge_warmup_of_isFullFeasible {Task Res : Type*} [Fintype Task]
    {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ}
    {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfeas : IsFullFeasible I σ p)
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    {T_up : ℕ} (h_up : I.diagram.transTime .off .proc = (T_up : WithTop ℕ))
    {j : Task} (hj : j ∈ energyTasks I) :
    1 + T_up ≤ σ j := by
  have hp_pos := I.procTime_pos j
  have hi_mem : σ j + 1 ∈ Finset.Icc (σ j + 1) (σ j + I.procTime j) := by
    simp only [Finset.mem_Icc]; omega
  have hproc := hfeas.2.2.2 j hj (σ j + 1) hi_mem
  have hs_off := hfeas.2.1
  simp only [StatePath.startsOff_iff, zero_add] at hs_off
  have hinv := (statePath_warmup_inv_aux h_out h_up rfl rfl p hs_off.1 hs_off.2).2 (σ j + 1) hproc
  omega

private lemma statePath_shutdown_inv {D : TransitionDiagram}
    (h_in : ∀ s, D.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {T_down : ℕ} (h_down : D.transTime .proc .off = (T_down : WithTop ℕ))
    {s₁ : MachineState} {t₁ : ℕ} {s₂ : MachineState} {t₂ : ℕ}
    (q : StatePath D s₁ t₁ s₂ t₂) {i : ℕ} :
    q.isProcInterval i → s₂ = .off → i + T_down ≤ t₂ := by
  induction q with
  | nil => intro hi _; simp only [StatePath.isProcInterval_iff] at hi; omega
  | @cons s' t' s'' q' d hd ih =>
    intro hi hs2
    subst hs2
    simp only [StatePath.isProcInterval_iff] at hi
    by_cases hit' : i ≤ t'
    · have htr : q'.transAt i = (.proc, .proc) := by
        simpa [StatePath.transAt_cons_of_le q' hd hit'] using hi.2.2
      have hqi : q'.isProcInterval i := ⟨hi.1, hit', htr⟩
      by_cases hs' : s' = .off
      · have hle := ih hqi hs'; omega
      · have hne_top : D.transTime s' .off ≠ ⊤ := by rw [hd]; exact WithTop.coe_ne_top
        rcases h_in s' hne_top with rfl | rfl
        · exact absurd rfl hs'
        · have hdeq : d = T_down := WithTop.coe_inj.mp (hd.symm.trans h_down)
          omega
    · have htr := StatePath.transAt_cons_of_mem q' hd (by omega) hi.2.1
      rw [hi.2.2] at htr
      have hcontra : MachineState.off = MachineState.proc := (Prod.ext_iff.mp htr).2.symm
      cases hcontra

private lemma exists_prefix_of_endsOff {D : TransitionDiagram}
    {s₁ : MachineState} {t₁ : ℕ} {s₂ : MachineState} {t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) (he : p.endsOff) :
    ∃ (t' : ℕ) (p' : StatePath D s₁ t₁ .off t'),
      t' < t₂ ∧ (∀ i ≤ t', p.transAt i = p'.transAt i) ∧
        (∀ i, t' + 1 ≤ i → i ≤ t₂ → p.transAt i = (.off, .off)) := by
  induction p with
  | nil => simp only [StatePath.endsOff_iff] at he; exact absurd he.1 (lt_irrefl _)
  | @cons s' t' s'' p' d hd _ =>
    have hdpos := D.transTime_pos s' s'' d hd
    have htr_last : (p'.cons d hd).transAt (t' + d) = (s', s'') :=
      StatePath.transAt_cons_of_mem p' hd (by omega) le_rfl
    simp only [StatePath.endsOff_iff] at he
    rw [he.2] at htr_last
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp htr_last
    refine ⟨t', p', by omega, fun i hi ↦ StatePath.transAt_cons_of_le p' hd hi, ?_⟩
    intro i hi1 hi2
    exact StatePath.transAt_cons_of_mem p' hd hi1 hi2

/-- **Shut-down completion-time upper bound** (unsubtracted form): under full feasibility and
unique `proc → off` transition into `off`, every energy-intensive task `j` satisfies
`σ j + p_j + T(proc, off) + 1 ≤ h`. -/
theorem completion_add_shutdown_le_horizon_of_isFullFeasible {Task Res : Type*} [Fintype Task]
    {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ}
    {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfeas : IsFullFeasible I σ p)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {T_down : ℕ} (h_down : I.diagram.transTime .proc .off = (T_down : WithTop ℕ))
    {j : Task} (hj : j ∈ energyTasks I) :
    σ j + I.procTime j + T_down + 1 ≤ I.horizon := by
  have hp_pos := I.procTime_pos j
  have hi_mem : σ j + I.procTime j ∈ Finset.Icc (σ j + 1) (σ j + I.procTime j) := by
    simp only [Finset.mem_Icc]; omega
  have hproc := hfeas.2.2.2 j hj (σ j + I.procTime j) hi_mem
  obtain ⟨t', p', ht'_lt, htr_le, htr_off⟩ := exists_prefix_of_endsOff p hfeas.2.2.1
  have h_not_last : σ j + I.procTime j ≤ t' := by
    by_contra hgt
    have hcontra := htr_off (σ j + I.procTime j) (by omega) hproc.2.1
    rw [hproc.2.2] at hcontra
    cases hcontra
  have hp'_i : p'.isProcInterval (σ j + I.procTime j) := by
    refine ⟨hproc.1, h_not_last, ?_⟩
    rw [← htr_le (σ j + I.procTime j) h_not_last]
    exact hproc.2.2
  have hbound := statePath_shutdown_inv h_in h_down p' hp'_i rfl
  omega

/-- **Shut-down completion-time upper bound**: under full feasibility and unique `proc → off`
transition into `off`, every energy-intensive task `j` satisfies
`σ j + p_j ≤ h - T(proc, off) - 1`. -/
theorem completion_le_shutdown_of_isFullFeasible {Task Res : Type*} [Fintype Task]
    {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ}
    {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfeas : IsFullFeasible I σ p)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {T_down : ℕ} (h_down : I.diagram.transTime .proc .off = (T_down : WithTop ℕ))
    {j : Task} (hj : j ∈ energyTasks I) :
    σ j + I.procTime j ≤ I.horizon - T_down - 1 := by
  have h := completion_add_shutdown_le_horizon_of_isFullFeasible hfeas h_in h_down hj
  omega

end FullFeasibility

/-! ### Non-vacuity witness: 8-task, 3-resource, 16-interval paper example -/

section PaperExample

/-- Transition diagram of the illustrative 3-state RCPSP-TOU example. -/
def exampleDiagram : TransitionDiagram where
  transTime s s' := match s, s' with
    | .proc, .proc => (1 : ℕ) | .proc, .idle => (1 : ℕ) | .proc, .off => (1 : ℕ)
    | .idle, .proc => (1 : ℕ) | .idle, .idle => (1 : ℕ) | .idle, .off => ⊤
    | .off, .proc => (2 : ℕ)  | .off, .idle => ⊤         | .off, .off => (1 : ℕ)
  transPower s s' := match s, s' with
    | .proc, .proc => (4 : ℕ) | .proc, .idle => (2 : ℕ) | .proc, .off => (1 : ℕ)
    | .idle, .proc => (2 : ℕ) | .idle, .idle => (2 : ℕ) | .idle, .off => ⊤
    | .off, .proc => (5 : ℕ)  | .off, .idle => ⊤         | .off, .off => (0 : ℕ)
  transTime_pos s s' d hd := by
    cases s <;> cases s' <;> dsimp only at hd
    all_goals first
      | exact absurd hd WithTop.top_ne_coe
      | exact_mod_cast (show (0 : WithTop ℕ) < (d : WithTop ℕ) from by rw [← hd]; decide)
  transTime_eq_top_iff s s' := by cases s <;> cases s' <;> decide

/-- TOU energy price profile `[2, 1, 2, 1, 6, 16, 14, 3, 2, 5, 3, 15, 3, 2, 1, 2]` on intervals
`1..16`. -/
def exampleCosts : ℕ → ℝ
  | 1 => 2  | 2 => 1  | 3 => 2  | 4 => 1  | 5 => 6  | 6 => 16 | 7 => 14 | 8 => 3
  | 9 => 2  | 10 => 5 | 11 => 3 | 12 => 15 | 13 => 3 | 14 => 2 | 15 => 1 | 16 => 2
  | _ => 0

/-- 8-task, 3-resource, 16-interval RCPSP-TOU illustrative instance, with tasks indexed `0..7`
corresponding to `T₁..T₈` and resources `0..2` to `R₀..R₂`. -/
def exampleInstance : RCPSPTOUInstance (Fin 8) (Fin 3) where
  horizon := 16
  energyCost := exampleCosts
  energyRes := 0
  cap k := match k with | 0 => 1 | 1 => 5 | 2 => 3
  energyRes_cap := rfl
  procTime j := match j with
    | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 2 | 6 => 2 | 7 => 2
  procTime_pos j := by fin_cases j <;> decide
  req j k := match j, k with
    | 0, 0 => 0 | 0, 1 => 5 | 0, 2 => 2
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 1
    | 3, 0 => 0 | 3, 1 => 3 | 3, 2 => 1
    | 4, 0 => 0 | 4, 1 => 2 | 4, 2 => 2
    | 5, 0 => 1 | 5, 1 => 0 | 5, 2 => 0
    | 6, 0 => 1 | 6, 1 => 0 | 6, 2 => 0
    | 7, 0 => 0 | 7, 1 => 3 | 7, 2 => 2
  prec := {(u, v) |
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 6) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5) ∨ (u = 6 ∧ v = 5) ∨
    (u = 6 ∧ v = 3) ∨ (u = 5 ∧ v = 7)}
  diagram := exampleDiagram

/-- 0-indexed start times `σ = [0, 3, 4, 6, 4, 8, 4, 10]` for tasks `0..7`. -/
def exampleSchedule : Fin 8 → ℕ
  | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 6 | 4 => 4 | 5 => 8 | 6 => 4 | 7 => 10

/-- Explicit durations of the feasible transitions used in `exampleStatePath`. -/
lemma exampleDiagram_transTime :
    exampleDiagram.transTime .off .off = (1 : ℕ) ∧
    exampleDiagram.transTime .off .proc = (2 : ℕ) ∧
    exampleDiagram.transTime .proc .proc = (1 : ℕ) ∧
    exampleDiagram.transTime .proc .idle = (1 : ℕ) ∧
    exampleDiagram.transTime .idle .proc = (1 : ℕ) ∧
    exampleDiagram.transTime .proc .off = (1 : ℕ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Optimal machine-state trajectory for `exampleSchedule`: `off` at interval 1, `off → proc` on
intervals 2–3, `proc` on intervals 4–6, `proc → idle → proc` on intervals 7–8, `proc` on
intervals 9–10, `proc → off` at interval 11, and `off` on intervals 12–16. -/
def exampleStatePath : StatePath exampleDiagram .off 0 .off 16 :=
  let p0 := StatePath.nil (D := exampleDiagram) .off 0
  let p1 := p0.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  let p2 := p1.cons (s₃ := .proc) 2 exampleDiagram_transTime.2.1
  let p3 := p2.cons (s₃ := .proc) 1 exampleDiagram_transTime.2.2.1
  let p4 := p3.cons (s₃ := .proc) 1 exampleDiagram_transTime.2.2.1
  let p5 := p4.cons (s₃ := .proc) 1 exampleDiagram_transTime.2.2.1
  let p6 := p5.cons (s₃ := .idle) 1 exampleDiagram_transTime.2.2.2.1
  let p7 := p6.cons (s₃ := .proc) 1 exampleDiagram_transTime.2.2.2.2.1
  let p8 := p7.cons (s₃ := .proc) 1 exampleDiagram_transTime.2.2.1
  let p9 := p8.cons (s₃ := .proc) 1 exampleDiagram_transTime.2.2.1
  let p10 := p9.cons (s₃ := .off) 1 exampleDiagram_transTime.2.2.2.2.2
  let p11 := p10.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  let p12 := p11.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  let p13 := p12.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  let p14 := p13.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  p14.cons (s₃ := .off) 1 exampleDiagram_transTime.1

private lemma exampleStatePath_transAt_one :
    exampleStatePath.transAt 1 = (.off, .off) := by
  decide

private lemma exampleStatePath_transAt_sixteen :
    exampleStatePath.transAt 16 = (.off, .off) := by
  decide

private lemma exampleStatePath_transAt_proc_lo {i : ℕ} (hi1 : 4 ≤ i) (hi2 : i ≤ 6) :
    exampleStatePath.transAt i = (.proc, .proc) := by
  interval_cases i <;> decide

private lemma exampleStatePath_transAt_proc_hi {i : ℕ} (hi1 : 9 ≤ i) (hi2 : i ≤ 10) :
    exampleStatePath.transAt i = (.proc, .proc) := by
  interval_cases i <;> decide

/-- The illustrative schedule and state trajectory `(exampleSchedule, exampleStatePath)` are
fully feasible for `exampleInstance`. -/
theorem isFullFeasible_example :
    IsFullFeasible exampleInstance exampleSchedule exampleStatePath := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> decide
  · intro u v huv; fin_cases u <;> fin_cases v <;> simp_all [exampleInstance, exampleSchedule]
  · intro k i hi
    rw [mem_horizonSet] at hi
    dsimp only [exampleInstance] at hi
    rcases hi with ⟨hi1, hi2⟩
    fin_cases k <;> dsimp only <;> interval_cases i <;> decide
  · exact ⟨by decide, exampleStatePath_transAt_one⟩
  · exact ⟨by decide, exampleStatePath_transAt_sixteen⟩
  · intro j hj i hi
    simp only [mem_energyTasks_iff] at hj
    rw [Finset.mem_Icc] at hi
    fin_cases j <;> simp only [exampleInstance, exampleSchedule] at hj hi ⊢
    all_goals first
      | exact absurd hj (by decide)
      | exact ⟨by omega, by omega, exampleStatePath_transAt_proc_lo (by omega) (by omega)⟩
      | exact ⟨by omega, by omega, exampleStatePath_transAt_proc_hi (by omega) (by omega)⟩

/-- The illustrative schedule achieves makespan `C_{max} = 12`. -/
theorem makespan_example : makespan exampleInstance exampleSchedule = 12 := by decide

/-- The illustrative machine-state trajectory incurs total energy cost `TEC = 172`. -/
theorem energyCost_example :
    exampleStatePath.energyCost exampleInstance.energyCost = 172 := by
  dsimp only [exampleInstance, exampleStatePath]
  repeat rw [StatePath.energyCost_cons]
  rw [StatePath.energyCost_nil]
  simp only [exampleDiagram, TransitionDiagram.transPowerNat, Nat.zero_add, Nat.reduceAdd,
    Finset.sum_Icc_succ_top (by decide : 2 ≤ 3), Finset.Icc_self, Finset.sum_singleton,
    exampleCosts]
  norm_num

end PaperExample

end Papers.arxiv_2601_06542
