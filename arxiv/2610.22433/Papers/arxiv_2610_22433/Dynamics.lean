module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziheng Zhang, Wei Zhang, Yunyi Zhao, Zuming
   Liu, Wei Zhou, Boon Ping Gan, "BOLT: Multi-Bottleneck Bound-Guided Learning for Flexible
   Job-Shop Scheduling with Time Lags and Resource-Coupled Transport", arXiv:2610.22433 (v1),
   https://arxiv.org/abs/2610.22433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22433.Instance
public import Mathlib.Logic.Relation

import Mathlib.Tactic.Linarith

/-!
# Partial-Schedule States, Constructive Dynamics, and Disjunctive Schedules

Formalization of the constructive scheduling decision model (`\mathcal{C}(s)`) and the relaxed
disjunctive constraint-programming space (`\mathcal{F}(s)`) for FJSP-TL-T.

## Main declarations

- `Papers.arxiv_2610_22433.OpStatus`, `Papers.arxiv_2610_22433.ServedTask`,
  `Papers.arxiv_2610_22433.ScheduleState`, `Papers.arxiv_2610_22433.rootState`.
- `Papers.arxiv_2610_22433.Step`, `Papers.arxiv_2610_22433.Reachable`,
  `Papers.arxiv_2610_22433.IsReachable`, `Papers.arxiv_2610_22433.IsTerminal`,
  `Papers.arxiv_2610_22433.ConstructiveClass`.
- `Papers.arxiv_2610_22433.Action`, `Papers.arxiv_2610_22433.IsFeasibleAction`,
  `Papers.arxiv_2610_22433.applyAction`.
- `Papers.arxiv_2610_22433.Schedule`, `Papers.arxiv_2610_22433.completion`,
  `Papers.arxiv_2610_22433.makespan`, `Papers.arxiv_2610_22433.IsDisjunctiveSchedule`,
  `Papers.arxiv_2610_22433.DisjunctiveClass`.

## Source correspondence

- `problem.tex`, `theory.tex`, `method.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22433

/-! ### Partial-schedule states and lifecycle transitions -/

/-- Lifecycle status of an operation in a partial schedule. -/
inductive OpStatus (inst : JobShopInstance) where
  /-- Not yet committed to a machine. -/
  | uncommitted
  /-- Committed to a different-cell machine `m` with task released at `release`, awaiting
  vehicle dispatch, with optimistic completion envelope `cHat`. -/
  | inTransitUnserved (m : Fin inst.numMachines) (pickupCell : Fin inst.numCells)
      (release cHat : ℝ)
  /-- Committed to machine `m` and dispatched on `vehicle` from `prevCell` at `emptyStart`
  and `depart`, arriving at `arrival` and completing at `completion`. -/
  | inTransitServed (m : Fin inst.numMachines) (pickupCell : Fin inst.numCells)
      (release cHat : ℝ) (vehicle : Fin inst.numVehicles) (prevCell : Fin inst.numCells)
      (emptyStart depart arrival completion : ℝ)
  /-- Started and realized on machine `m` over `[start, completion)`. -/
  | realized (m : Fin inst.numMachines) (start completion : ℝ)

/-- Record of a transport task assigned to a vehicle during state transitions. -/
@[ext]
structure ServedTask (inst : JobShopInstance) where
  /-- Operation whose incoming inter-cell transfer is served. -/
  op : OpId inst
  /-- Origin cell of the job before this transfer. -/
  pickupCell : Fin inst.numCells
  /-- Destination cell of the committed machine. -/
  dropoffCell : Fin inst.numCells
  /-- Cell where the serving vehicle was located prior to this task. -/
  prevCell : Fin inst.numCells
  /-- Start time of the empty repositioning leg. -/
  emptyStart : ℝ
  /-- Start time of the loaded leg. -/
  depart : ℝ
  /-- Completion time of the loaded leg at `dropoffCell`. -/
  arrival : ℝ

/-- Partial-schedule state tracking operation statuses, machine busy clocks `b_m`, vehicle
availability clocks `f_v` and cells, job-ready clocks `jr(i)`, and vehicle task logs. -/
@[ext]
structure ScheduleState (inst : JobShopInstance) where
  /-- Current status of each operation. -/
  opStatus : OpId inst → OpStatus inst
  /-- Busy-until clock `b_m` of each machine (including reserved in-transit horizons). -/
  mchBusy : Fin inst.numMachines → ℝ
  /-- Free-from clock `f_v` of each vehicle. -/
  vehFree : Fin inst.numVehicles → ℝ
  /-- Current layout cell of each vehicle. -/
  vehCell : Fin inst.numVehicles → Fin inst.numCells
  /-- Ready-time clock `jr(i)` of each job. -/
  jobReady : Fin inst.numJobs → ℝ
  /-- Ordered list of transport tasks served by each vehicle so far. -/
  vehLog : Fin inst.numVehicles → List (ServedTask inst)

/-- Initial root partial-schedule state `s_0` with all operations uncommitted and zero clocks. -/
def rootState (inst : JobShopInstance) : ScheduleState inst where
  opStatus := fun _ ↦ .uncommitted
  mchBusy := fun _ ↦ 0
  vehFree := fun _ ↦ 0
  vehCell := inst.vehInitCell
  jobReady := fun _ ↦ 0
  vehLog := fun _ ↦ []

@[simp]
lemma rootState_opStatus (inst : JobShopInstance) (o : OpId inst) :
    (rootState inst).opStatus o = .uncommitted := by rfl

@[simp]
lemma rootState_mchBusy (inst : JobShopInstance) (m : Fin inst.numMachines) :
    (rootState inst).mchBusy m = 0 := by rfl

@[simp]
lemma rootState_vehFree (inst : JobShopInstance) (v : Fin inst.numVehicles) :
    (rootState inst).vehFree v = 0 := by rfl

@[simp]
lemma rootState_vehCell (inst : JobShopInstance) (v : Fin inst.numVehicles) :
    (rootState inst).vehCell v = inst.vehInitCell v := by rfl

@[simp]
lemma rootState_jobReady (inst : JobShopInstance) (i : Fin inst.numJobs) :
    (rootState inst).jobReady i = 0 := by rfl

@[simp]
lemma rootState_vehLog (inst : JobShopInstance) (v : Fin inst.numVehicles) :
    (rootState inst).vehLog v = [] := by rfl

/-- Whether operation `o` currently holds an unrealized in-transit reservation on machine `m`. -/
def isInTransitOn (inst : JobShopInstance) (s : ScheduleState inst)
    (m : Fin inst.numMachines) (o : OpId inst) : Bool :=
  match s.opStatus o with
  | .inTransitUnserved m' _ _ _ => decide (m' = m)
  | .inTransitServed m' _ _ _ _ _ _ _ _ _ => decide (m' = m)
  | _ => false

lemma isInTransitOn_def (inst : JobShopInstance) (s : ScheduleState inst)
    (m : Fin inst.numMachines) (o : OpId inst) :
    isInTransitOn inst s m o =
      match s.opStatus o with
      | .inTransitUnserved m' _ _ _ => decide (m' = m)
      | .inTransitServed m' _ _ _ _ _ _ _ _ _ => decide (m' = m)
      | _ => false := by rfl

@[simp]
lemma isInTransitOn_uncommitted (inst : JobShopInstance) (s : ScheduleState inst)
    (m : Fin inst.numMachines) (o : OpId inst) (h : s.opStatus o = .uncommitted) :
    isInTransitOn inst s m o = false := by
  rw [isInTransitOn_def, h]

lemma isInTransitOn_realized (inst : JobShopInstance) (s : ScheduleState inst)
    (m m' : Fin inst.numMachines) (o : OpId inst) (st comp : ℝ)
    (h : s.opStatus o = .realized m' st comp) :
    isInTransitOn inst s m o = false := by
  rw [isInTransitOn_def, h]

lemma isInTransitOn_inTransitUnserved (inst : JobShopInstance) (s : ScheduleState inst)
    (m m' : Fin inst.numMachines) (o : OpId inst) (a : Fin inst.numCells) (rel cHat : ℝ)
    (h : s.opStatus o = .inTransitUnserved m' a rel cHat) :
    isInTransitOn inst s m o = decide (m' = m) := by
  rw [isInTransitOn_def, h]

lemma isInTransitOn_inTransitServed (inst : JobShopInstance) (s : ScheduleState inst)
    (m m' : Fin inst.numMachines) (o : OpId inst) (a : Fin inst.numCells)
    (rel cHat : ℝ) (v : Fin inst.numVehicles) (z : Fin inst.numCells)
    (e d ar c : ℝ)
    (h : s.opStatus o = .inTransitServed m' a rel cHat v z e d ar c) :
    isInTransitOn inst s m o = decide (m' = m) := by
  rw [isInTransitOn_def, h]

/-- Whether machine `m` is currently reserved idle by an in-transit operation. -/
def IsMchReserved (inst : JobShopInstance) (s : ScheduleState inst)
    (m : Fin inst.numMachines) : Prop :=
  ∃ o : OpId inst, isInTransitOn inst s m o = true

lemma isMchReserved_def (inst : JobShopInstance) (s : ScheduleState inst)
    (m : Fin inst.numMachines) :
    IsMchReserved inst s m = (∃ o : OpId inst, isInTransitOn inst s m o = true) := by rfl

@[simp, grind =]
lemma isMchReserved_iff (inst : JobShopInstance) (s : ScheduleState inst)
    (m : Fin inst.numMachines) :
    IsMchReserved inst s m ↔ ∃ o : OpId inst, isInTransitOn inst s m o = true := by rfl

lemma not_isMchReserved_iff (inst : JobShopInstance)
    (s : ScheduleState inst) (m : Fin inst.numMachines) :
    ¬ IsMchReserved inst s m ↔ ∀ o, isInTransitOn inst s m o = false := by
  rw [isMchReserved_iff]
  constructor
  · intro h o
    by_contra hne
    exact h ⟨o, Bool.eq_true_of_not_eq_false hne⟩
  · intro h ⟨o, ho⟩
    rw [h o] at ho
    exact Bool.false_ne_true ho

/-! ### Constructive state transition updates -/

/-- State update for committing an uncommitted same-cell (or first) operation `o` onto `m`. -/
noncomputable def commitSameCellState (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) : ScheduleState inst :=
  let st := max (s.jobReady o.job) (s.mchBusy m)
  let comp := st + inst.proc o.job o.idx m
  { s with
    opStatus := fun o' ↦ if o' = o then .realized m st comp else s.opStatus o'
    mchBusy := fun m' ↦ if m' = m then comp else s.mchBusy m'
    jobReady := fun i ↦ if i = o.job then comp + inst.lag o.job o.idx else s.jobReady i }

@[simp]
lemma commitSameCellState_opStatus (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (o' : OpId inst) :
    (commitSameCellState inst s o m).opStatus o' =
      if o' = o then
        .realized m (max (s.jobReady o.job) (s.mchBusy m))
          (max (s.jobReady o.job) (s.mchBusy m) + inst.proc o.job o.idx m)
      else s.opStatus o' := by rfl

@[simp]
lemma commitSameCellState_mchBusy (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m m' : Fin inst.numMachines) :
    (commitSameCellState inst s o m).mchBusy m' =
      if m' = m then max (s.jobReady o.job) (s.mchBusy m) + inst.proc o.job o.idx m
      else s.mchBusy m' := by rfl

@[simp]
lemma commitSameCellState_vehFree (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (v : Fin inst.numVehicles) :
    (commitSameCellState inst s o m).vehFree v = s.vehFree v := by rfl

@[simp]
lemma commitSameCellState_vehCell (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (v : Fin inst.numVehicles) :
    (commitSameCellState inst s o m).vehCell v = s.vehCell v := by rfl

@[simp]
lemma commitSameCellState_jobReady (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (i : Fin inst.numJobs) :
    (commitSameCellState inst s o m).jobReady i =
      if i = o.job then
        max (s.jobReady o.job) (s.mchBusy m) + inst.proc o.job o.idx m + inst.lag o.job o.idx
      else s.jobReady i := by rfl

@[simp]
lemma commitSameCellState_vehLog (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (v : Fin inst.numVehicles) :
    (commitSameCellState inst s o m).vehLog v = s.vehLog v := by rfl

/-- State update for committing an uncommitted different-cell operation `o` onto `m` from
pickup cell `a`. -/
noncomputable def commitInTransitState (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells) : ScheduleState inst :=
  let rel := max (s.jobReady o.job) (s.mchBusy m)
  let cHat := rel + inst.tau a (inst.cell m) + inst.proc o.job o.idx m
  { s with
    opStatus := fun o' ↦
      if o' = o then .inTransitUnserved m a rel cHat else s.opStatus o'
    mchBusy := fun m' ↦ if m' = m then cHat else s.mchBusy m' }

@[simp]
lemma commitInTransitState_opStatus (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells) (o' : OpId inst) :
    (commitInTransitState inst s o m a).opStatus o' =
      if o' = o then
        .inTransitUnserved m a (max (s.jobReady o.job) (s.mchBusy m))
          (max (s.jobReady o.job) (s.mchBusy m) + inst.tau a (inst.cell m) +
            inst.proc o.job o.idx m)
      else s.opStatus o' := by rfl

@[simp]
lemma commitInTransitState_mchBusy (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells)
    (m' : Fin inst.numMachines) :
    (commitInTransitState inst s o m a).mchBusy m' =
      if m' = m then
        max (s.jobReady o.job) (s.mchBusy m) + inst.tau a (inst.cell m) + inst.proc o.job o.idx m
      else s.mchBusy m' := by rfl

@[simp]
lemma commitInTransitState_vehFree (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells) (v : Fin inst.numVehicles) :
    (commitInTransitState inst s o m a).vehFree v = s.vehFree v := by rfl

@[simp]
lemma commitInTransitState_vehCell (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells) (v : Fin inst.numVehicles) :
    (commitInTransitState inst s o m a).vehCell v = s.vehCell v := by rfl

@[simp]
lemma commitInTransitState_jobReady (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells) (i : Fin inst.numJobs) :
    (commitInTransitState inst s o m a).jobReady i = s.jobReady i := by rfl

@[simp]
lemma commitInTransitState_vehLog (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells) (v : Fin inst.numVehicles) :
    (commitInTransitState inst s o m a).vehLog v = s.vehLog v := by rfl

/-- State update for dispatching vehicle `v` to serve an unserved transport task on `o`. -/
noncomputable def serveTransportState (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells)
    (rel cHat : ℝ) (v : Fin inst.numVehicles) : ScheduleState inst :=
  let z := s.vehCell v
  let dep := max (s.vehFree v) rel
  let emptyEnd := dep + inst.tauEmpty z a
  let arr := emptyEnd + inst.tau a (inst.cell m)
  let comp := arr + inst.proc o.job o.idx m
  let task : ServedTask inst := ⟨o, a, inst.cell m, z, dep, emptyEnd, arr⟩
  { s with
    opStatus := fun o' ↦
      if o' = o then .inTransitServed m a rel cHat v z dep emptyEnd arr comp
      else s.opStatus o'
    vehFree := fun v' ↦ if v' = v then arr else s.vehFree v'
    vehCell := fun v' ↦ if v' = v then inst.cell m else s.vehCell v'
    vehLog := fun v' ↦ if v' = v then s.vehLog v ++ [task] else s.vehLog v' }

@[simp]
lemma serveTransportState_opStatus (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells)
    (rel cHat : ℝ) (v : Fin inst.numVehicles) (o' : OpId inst) :
    (serveTransportState inst s o m a rel cHat v).opStatus o' =
      if o' = o then
        let z := s.vehCell v
        let dep := max (s.vehFree v) rel
        let emptyEnd := dep + inst.tauEmpty z a
        let arr := emptyEnd + inst.tau a (inst.cell m)
        .inTransitServed m a rel cHat v z dep emptyEnd arr (arr + inst.proc o.job o.idx m)
      else s.opStatus o' := by rfl

@[simp]
lemma serveTransportState_mchBusy (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells)
    (rel cHat : ℝ) (v : Fin inst.numVehicles) (m' : Fin inst.numMachines) :
    (serveTransportState inst s o m a rel cHat v).mchBusy m' = s.mchBusy m' := by rfl

@[simp]
lemma serveTransportState_vehFree (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells)
    (rel cHat : ℝ) (v v' : Fin inst.numVehicles) :
    (serveTransportState inst s o m a rel cHat v).vehFree v' =
      if v' = v then
        max (s.vehFree v) rel + inst.tauEmpty (s.vehCell v) a + inst.tau a (inst.cell m)
      else s.vehFree v' := by rfl

@[simp]
lemma serveTransportState_vehCell (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells)
    (rel cHat : ℝ) (v v' : Fin inst.numVehicles) :
    (serveTransportState inst s o m a rel cHat v).vehCell v' =
      if v' = v then inst.cell m else s.vehCell v' := by rfl

@[simp]
lemma serveTransportState_jobReady (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells)
    (rel cHat : ℝ) (v : Fin inst.numVehicles) (i : Fin inst.numJobs) :
    (serveTransportState inst s o m a rel cHat v).jobReady i = s.jobReady i := by rfl

@[simp]
lemma serveTransportState_vehLog (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (a : Fin inst.numCells)
    (rel cHat : ℝ) (v v' : Fin inst.numVehicles) :
    (serveTransportState inst s o m a rel cHat v).vehLog v' =
      if v' = v then
        let z := s.vehCell v
        let dep := max (s.vehFree v) rel
        let emptyEnd := dep + inst.tauEmpty z a
        let arr := emptyEnd + inst.tau a (inst.cell m)
        s.vehLog v ++ [⟨o, a, inst.cell m, z, dep, emptyEnd, arr⟩]
      else s.vehLog v' := by rfl

/-- State update for realizing a served in-transit operation `o` upon arrival at machine `m`. -/
def realizeArrivalState (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (arr comp : ℝ) : ScheduleState inst :=
  { s with
    opStatus := fun o' ↦ if o' = o then .realized m arr comp else s.opStatus o'
    mchBusy := fun m' ↦ if m' = m then comp else s.mchBusy m'
    jobReady := fun i ↦ if i = o.job then comp + inst.lag o.job o.idx else s.jobReady i }

@[simp]
lemma realizeArrivalState_opStatus (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (arr comp : ℝ) (o' : OpId inst) :
    (realizeArrivalState inst s o m arr comp).opStatus o' =
      if o' = o then .realized m arr comp else s.opStatus o' := by rfl

@[simp]
lemma realizeArrivalState_mchBusy (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (arr comp : ℝ) (m' : Fin inst.numMachines) :
    (realizeArrivalState inst s o m arr comp).mchBusy m' =
      if m' = m then comp else s.mchBusy m' := by rfl

@[simp]
lemma realizeArrivalState_vehFree (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (arr comp : ℝ) (v : Fin inst.numVehicles) :
    (realizeArrivalState inst s o m arr comp).vehFree v = s.vehFree v := by rfl

@[simp]
lemma realizeArrivalState_vehCell (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (arr comp : ℝ) (v : Fin inst.numVehicles) :
    (realizeArrivalState inst s o m arr comp).vehCell v = s.vehCell v := by rfl

@[simp]
lemma realizeArrivalState_jobReady (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (arr comp : ℝ) (i : Fin inst.numJobs) :
    (realizeArrivalState inst s o m arr comp).jobReady i =
      if i = o.job then comp + inst.lag o.job o.idx else s.jobReady i := by rfl

@[simp]
lemma realizeArrivalState_vehLog (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (arr comp : ℝ) (v : Fin inst.numVehicles) :
    (realizeArrivalState inst s o m arr comp).vehLog v = s.vehLog v := by rfl

/-! ### Constructive transition relation, reachability, and completion classes -/

/-- Valid single-step transitions of the constructive scheduling environment. -/
inductive Step (inst : JobShopInstance) : ScheduleState inst → ScheduleState inst → Prop where
  /-- Commit the first operation `O_{i, 0}` of job `i` onto an unreserved eligible machine `m`. -/
  | commitZero (s : ScheduleState inst) (i : Fin inst.numJobs) (h0 : 0 < inst.numOps i)
      (m : Fin inst.numMachines) (hm : m ∈ inst.elig i ⟨0, h0⟩)
      (huncomm : s.opStatus ⟨i, ⟨0, h0⟩⟩ = .uncommitted)
      (hunres : ¬ IsMchReserved inst s m) :
      Step inst s (commitSameCellState inst s ⟨i, ⟨0, h0⟩⟩ m)
  /-- Commit a same-cell successor `O_{i, j+1}` onto an unreserved eligible machine `m`. -/
  | commitSuccSameCell (s : ScheduleState inst) (i : Fin inst.numJobs) (j : ℕ)
      (hj : j + 1 < inst.numOps i) (m mPrev : Fin inst.numMachines) (stPrev compPrev : ℝ)
      (hm : m ∈ inst.elig i ⟨j + 1, hj⟩)
      (huncomm : s.opStatus ⟨i, ⟨j + 1, hj⟩⟩ = .uncommitted)
      (hunres : ¬ IsMchReserved inst s m)
      (hprev : s.opStatus ⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩ = .realized mPrev stPrev compPrev)
      (hsame : inst.cell mPrev = inst.cell m) :
      Step inst s (commitSameCellState inst s ⟨i, ⟨j + 1, hj⟩⟩ m)
  /-- Commit a different-cell successor `O_{i, j+1}` onto an unreserved eligible machine `m`,
  releasing a transport task and reserving `m`. -/
  | commitSuccInTransit (s : ScheduleState inst) (i : Fin inst.numJobs) (j : ℕ)
      (hj : j + 1 < inst.numOps i) (m mPrev : Fin inst.numMachines) (stPrev compPrev : ℝ)
      (hm : m ∈ inst.elig i ⟨j + 1, hj⟩)
      (huncomm : s.opStatus ⟨i, ⟨j + 1, hj⟩⟩ = .uncommitted)
      (hunres : ¬ IsMchReserved inst s m)
      (hprev : s.opStatus ⟨i, ⟨j, Nat.lt_of_succ_lt hj⟩⟩ = .realized mPrev stPrev compPrev)
      (hdiff : inst.cell mPrev ≠ inst.cell m) :
      Step inst s (commitInTransitState inst s ⟨i, ⟨j + 1, hj⟩⟩ m (inst.cell mPrev))
  /-- Dispatch vehicle `v` to serve an unserved in-transit task on operation `o`. -/
  | serveTransport (s : ScheduleState inst) (o : OpId inst) (m : Fin inst.numMachines)
      (a : Fin inst.numCells) (rel cHat : ℝ) (v : Fin inst.numVehicles)
      (hit : s.opStatus o = .inTransitUnserved m a rel cHat) :
      Step inst s (serveTransportState inst s o m a rel cHat v)
  /-- Realize a served in-transit operation `o` upon arrival at its reserved machine `m`. -/
  | realizeArrival (s : ScheduleState inst) (o : OpId inst) (m : Fin inst.numMachines)
      (a : Fin inst.numCells) (rel cHat : ℝ) (v : Fin inst.numVehicles)
      (z : Fin inst.numCells) (emptySt dep arr comp : ℝ)
      (hit : s.opStatus o = .inTransitServed m a rel cHat v z emptySt dep arr comp) :
      Step inst s (realizeArrivalState inst s o m arr comp)

/-- Multi-step reachability `s₁ →* s₂` in the constructive scheduling environment. -/
def Reachable (inst : JobShopInstance) (s₁ s₂ : ScheduleState inst) : Prop :=
  Relation.ReflTransGen (Step inst) s₁ s₂

lemma reachable_def (inst : JobShopInstance) (s₁ s₂ : ScheduleState inst) :
    Reachable inst s₁ s₂ = Relation.ReflTransGen (Step inst) s₁ s₂ := by rfl

lemma reachable_refl (inst : JobShopInstance) (s : ScheduleState inst) :
    Reachable inst s s := Relation.ReflTransGen.refl

lemma reachable_trans {inst : JobShopInstance} {s₁ s₂ s₃ : ScheduleState inst}
    (h12 : Reachable inst s₁ s₂) (h23 : Reachable inst s₂ s₃) :
    Reachable inst s₁ s₃ := Relation.ReflTransGen.trans h12 h23

lemma Reachable.step {inst : JobShopInstance} {s₁ s₂ s₃ : ScheduleState inst}
    (h12 : Reachable inst s₁ s₂) (h23 : Step inst s₂ s₃) :
    Reachable inst s₁ s₃ := Relation.ReflTransGen.tail h12 h23

lemma Reachable.head {inst : JobShopInstance} {s₁ s₂ s₃ : ScheduleState inst}
    (h12 : Step inst s₁ s₂) (h23 : Reachable inst s₂ s₃) :
    Reachable inst s₁ s₃ := Relation.ReflTransGen.head h12 h23

lemma Reachable.ind {inst : JobShopInstance} {s₁ : ScheduleState inst}
    {motive : ∀ s₂, Reachable inst s₁ s₂ → Prop}
    (refl : motive s₁ (reachable_refl inst s₁))
    (tail : ∀ {b c} (hab : Reachable inst s₁ b) (hbc : Step inst b c),
      motive b hab → motive c (hab.step hbc))
    {s₂ : ScheduleState inst} (h : Reachable inst s₁ s₂) :
    motive s₂ h :=
  Relation.ReflTransGen.rec refl (fun hab hbc ih ↦ tail hab hbc ih) h

lemma Reachable.ind_head {inst : JobShopInstance} {s₂ : ScheduleState inst}
    {motive : ScheduleState inst → Prop}
    (refl : motive s₂)
    (head : ∀ {a b}, Step inst a b → Reachable inst b s₂ → motive b → motive a)
    {s₁ : ScheduleState inst} (h : Reachable inst s₁ s₂) :
    motive s₁ :=
  Relation.ReflTransGen.head_induction_on h refl head

/-- Whether state `s` is reachable from the root state `s_0`. -/
def IsReachable (inst : JobShopInstance) (s : ScheduleState inst) : Prop :=
  Reachable inst (rootState inst) s

lemma isReachable_def (inst : JobShopInstance) (s : ScheduleState inst) :
    IsReachable inst s = Reachable inst (rootState inst) s := by rfl

@[simp, grind =]
lemma isReachable_iff (inst : JobShopInstance) (s : ScheduleState inst) :
    IsReachable inst s ↔ Reachable inst (rootState inst) s := by rfl

lemma isReachable_root (inst : JobShopInstance) : IsReachable inst (rootState inst) :=
  Relation.ReflTransGen.refl

lemma IsReachable.step {inst : JobShopInstance} {s s' : ScheduleState inst}
    (hs : IsReachable inst s) (hstep : Step inst s s') :
    IsReachable inst s' :=
  Relation.ReflTransGen.tail hs hstep

lemma IsReachable.trans {inst : JobShopInstance} {s₁ s₂ : ScheduleState inst}
    (h1 : IsReachable inst s₁) (h12 : Reachable inst s₁ s₂) :
    IsReachable inst s₂ :=
  reachable_trans h1 h12

lemma IsReachable.ind {inst : JobShopInstance}
    {motive : ∀ s, IsReachable inst s → Prop}
    (root : motive (rootState inst) (isReachable_root inst))
    (step : ∀ {b c} (hb : IsReachable inst b) (hbc : Step inst b c),
      motive b hb → motive c (hb.step hbc))
    {s : ScheduleState inst} (hs : IsReachable inst s) :
    motive s hs :=
  Reachable.ind root step hs

/-- Whether every operation in `s` has realized its execution on an eligible machine. -/
def IsTerminal (inst : JobShopInstance) (s : ScheduleState inst) : Prop :=
  ∀ o : OpId inst, ∃ m st comp, s.opStatus o = .realized m st comp

lemma isTerminal_def (inst : JobShopInstance) (s : ScheduleState inst) :
    IsTerminal inst s = (∀ o : OpId inst, ∃ m st comp, s.opStatus o = .realized m st comp) := by
  rfl

@[simp, grind =]
lemma isTerminal_iff (inst : JobShopInstance) (s : ScheduleState inst) :
    IsTerminal inst s ↔ ∀ o : OpId inst, ∃ m st comp, s.opStatus o = .realized m st comp := by
  rfl

/-- The constructive completion class `\mathcal{C}(s)` of terminal states reachable from `s`. -/
def ConstructiveClass (inst : JobShopInstance) (s : ScheduleState inst) :
    Set (ScheduleState inst) :=
  { sT | Reachable inst s sT ∧ IsTerminal inst sT }

lemma constructiveClass_def (inst : JobShopInstance) (s : ScheduleState inst) :
    ConstructiveClass inst s = { sT | Reachable inst s sT ∧ IsTerminal inst sT } := by rfl

@[simp, grind =]
lemma mem_constructiveClass_iff (inst : JobShopInstance) (s sT : ScheduleState inst) :
    sT ∈ ConstructiveClass inst s ↔ Reachable inst s sT ∧ IsTerminal inst sT := by rfl

lemma constructiveClass_mono_of_step (inst : JobShopInstance)
    {s₁ s₂ sT : ScheduleState inst} (h : sT ∈ ConstructiveClass inst s₂)
    (hstep : Step inst s₁ s₂) :
    sT ∈ ConstructiveClass inst s₁ :=
  ⟨Relation.ReflTransGen.head hstep h.1, h.2⟩

/-- Realized completion time of operation `o` in a state `s` (defaulting to `0` if unrealized). -/
def stateCompletion (inst : JobShopInstance) (s : ScheduleState inst) (o : OpId inst) : ℝ :=
  match s.opStatus o with
  | .realized _ _ comp => comp
  | _ => 0

lemma stateCompletion_def (inst : JobShopInstance) (s : ScheduleState inst) (o : OpId inst) :
    stateCompletion inst s o =
      match s.opStatus o with
      | .realized _ _ comp => comp
      | _ => 0 := by rfl

lemma stateCompletion_realized (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (st comp : ℝ)
    (h : s.opStatus o = .realized m st comp) :
    stateCompletion inst s o = comp := by
  rw [stateCompletion_def, h]

/-- Makespan `C_max(s) = \max_i C_{i, n_i - 1}` of a partial or terminal state `s`. -/
def stateMakespan (inst : JobShopInstance) (s : ScheduleState inst) : ℝ :=
  Finset.univ.sup' (jobUniv_nonempty inst)
    (fun i ↦ stateCompletion inst s (lastOpOfJob inst i))

lemma stateMakespan_def (inst : JobShopInstance) (s : ScheduleState inst) :
    stateMakespan inst s =
      Finset.univ.sup' (jobUniv_nonempty inst)
        (fun i ↦ stateCompletion inst s (lastOpOfJob inst i)) := by rfl

lemma stateCompletion_last_le_stateMakespan (inst : JobShopInstance) (s : ScheduleState inst)
    (i : Fin inst.numJobs) :
    stateCompletion inst s (lastOpOfJob inst i) ≤ stateMakespan inst s :=
  Finset.le_sup' (fun j ↦ stateCompletion inst s (lastOpOfJob inst j)) (Finset.mem_univ i)

/-! ### Candidate commitment actions (`a`) and successor states (`s \cdot a`) -/

/-- A candidate decision action at a partial-schedule state: assigning an operation to a machine
or dispatching a vehicle to an in-transit task. -/
inductive Action (inst : JobShopInstance) where
  /-- Assign operation `o` to eligible machine `m`. -/
  | assignOp (o : OpId inst) (m : Fin inst.numMachines)
  /-- Dispatch vehicle `v` to serve the released transport task for `o`. -/
  | dispatchVeh (o : OpId inst) (v : Fin inst.numVehicles)
  deriving DecidableEq

/-- Feasibility predicate for a candidate action `a` at partial-schedule state `s`. -/
def IsFeasibleAction (inst : JobShopInstance) (s : ScheduleState inst) :
    Action inst → Prop
  | .assignOp o m =>
    m ∈ inst.elig o.job o.idx ∧
    s.opStatus o = .uncommitted ∧
    ¬ IsMchReserved inst s m ∧
    match predOp? inst o with
    | none => True
    | some p => ∃ mPrev stPrev compPrev, s.opStatus p = .realized mPrev stPrev compPrev
  | .dispatchVeh o _ =>
    ∃ m a rel cHat, s.opStatus o = .inTransitUnserved m a rel cHat

/-- Successor state `s \cdot a` resulting from executing a feasible action `a` at state `s`. -/
noncomputable def applyAction (inst : JobShopInstance) (s : ScheduleState inst)
    (a : Action inst) : ScheduleState inst :=
  match a with
  | .assignOp o m =>
    match predOp? inst o with
    | none => commitSameCellState inst s o m
    | some p =>
      match s.opStatus p with
      | .realized mPrev _ _ =>
        if inst.cell mPrev = inst.cell m then
          commitSameCellState inst s o m
        else
          commitInTransitState inst s o m (inst.cell mPrev)
      | _ => s
  | .dispatchVeh o v =>
    match s.opStatus o with
    | .inTransitUnserved m cellA rel cHat => serveTransportState inst s o m cellA rel cHat v
    | _ => s

lemma isFeasibleAction_assignOp_iff (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) :
    IsFeasibleAction inst s (.assignOp o m) ↔
      m ∈ inst.elig o.job o.idx ∧
      s.opStatus o = .uncommitted ∧
      ¬ IsMchReserved inst s m ∧
      match predOp? inst o with
      | none => True
      | some p => ∃ mPrev stPrev compPrev, s.opStatus p = .realized mPrev stPrev compPrev := by
  rfl

lemma isFeasibleAction_dispatchVeh_iff (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (v : Fin inst.numVehicles) :
    IsFeasibleAction inst s (.dispatchVeh o v) ↔
      ∃ m a rel cHat, s.opStatus o = .inTransitUnserved m a rel cHat := by
  rfl

lemma applyAction_assignOp_none (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (m : Fin inst.numMachines) (hp : predOp? inst o = none) :
    applyAction inst s (.assignOp o m) = commitSameCellState inst s o m := by
  simp [applyAction, hp]

lemma applyAction_assignOp_some_diff (inst : JobShopInstance) (s : ScheduleState inst)
    (o p : OpId inst) (m mPrev : Fin inst.numMachines) (stPrev compPrev : ℝ)
    (hp : predOp? inst o = some p) (hprev : s.opStatus p = .realized mPrev stPrev compPrev)
    (hdiff : inst.cell mPrev ≠ inst.cell m) :
    applyAction inst s (.assignOp o m) =
      commitInTransitState inst s o m (inst.cell mPrev) := by
  simp [applyAction, hp, hprev, hdiff]

lemma applyAction_dispatchVeh (inst : JobShopInstance) (s : ScheduleState inst)
    (o : OpId inst) (v : Fin inst.numVehicles) (m : Fin inst.numMachines)
    (a : Fin inst.numCells) (rel cHat : ℝ)
    (hit : s.opStatus o = .inTransitUnserved m a rel cHat) :
    applyAction inst s (.dispatchVeh o v) = serveTransportState inst s o m a rel cHat v := by
  simp [applyAction, hit]

lemma applyAction_step {inst : JobShopInstance} {s : ScheduleState inst} {a : Action inst}
    (hfeas : IsFeasibleAction inst s a) :
    Step inst s (applyAction inst s a) := by
  cases a with
  | assignOp o m =>
    rcases hfeas with ⟨hm, huncomm, hunres, hpred⟩
    rcases o with ⟨i, ⟨j, hj⟩⟩
    cases j with
    | zero =>
      have hact : applyAction inst s (.assignOp ⟨i, ⟨0, hj⟩⟩ m) =
          commitSameCellState inst s ⟨i, ⟨0, hj⟩⟩ m := by
        simp [applyAction]
      rw [hact]
      exact Step.commitZero s i hj m hm huncomm hunres
    | succ k =>
      simp only [predOp?_succ] at hpred
      rcases hpred with ⟨mPrev, stPrev, compPrev, hprev⟩
      by_cases hsame : inst.cell mPrev = inst.cell m
      · have hact : applyAction inst s (.assignOp ⟨i, ⟨k + 1, hj⟩⟩ m) =
            commitSameCellState inst s ⟨i, ⟨k + 1, hj⟩⟩ m := by
          simp [applyAction, hprev, hsame]
        rw [hact]
        exact Step.commitSuccSameCell s i k hj m mPrev stPrev compPrev hm huncomm hunres hprev
          hsame
      · have hact : applyAction inst s (.assignOp ⟨i, ⟨k + 1, hj⟩⟩ m) =
            commitInTransitState inst s ⟨i, ⟨k + 1, hj⟩⟩ m (inst.cell mPrev) := by
          simp [applyAction, hprev, hsame]
        rw [hact]
        exact Step.commitSuccInTransit s i k hj m mPrev stPrev compPrev hm huncomm hunres hprev
          hsame
  | dispatchVeh o v =>
    rcases hfeas with ⟨m, cellA, rel, cHat, hit⟩
    have hact : applyAction inst s (.dispatchVeh o v) =
        serveTransportState inst s o m cellA rel cHat v := by
      simp [applyAction, hit]
    rw [hact]
    exact Step.serveTransport s o m cellA rel cHat v hit

/-! ### Complete schedules and the relaxed disjunctive space `\mathcal{F}(s)` -/

/-- A complete schedule specifying machine assignments, operation start times, per-vehicle
transport sequences, and empty/loaded departure times. -/
@[ext]
structure Schedule (inst : JobShopInstance) where
  /-- Assigned machine for each operation. -/
  machine : OpId inst → Fin inst.numMachines
  /-- Scheduled start time for each operation. -/
  start : OpId inst → ℝ
  /-- Ordered sequence of transport tasks served by each vehicle. -/
  vehSeq : Fin inst.numVehicles → List (OpId inst)
  /-- Start time of the empty repositioning leg for each operation (when transported). -/
  emptyStart : OpId inst → ℝ
  /-- Start time of the loaded leg for each operation (when transported). -/
  depart : OpId inst → ℝ

/-- Completion time `C_o = S_o + p(o, \mu_o)` of operation `o` in schedule `\pi`. -/
def completion (inst : JobShopInstance) (π : Schedule inst) (o : OpId inst) : ℝ :=
  π.start o + inst.proc o.job o.idx (π.machine o)

lemma completion_def (inst : JobShopInstance) (π : Schedule inst) (o : OpId inst) :
    completion inst π o = π.start o + inst.proc o.job o.idx (π.machine o) := by rfl

/-- Schedule makespan `C_max(\pi) = \max_i C_{i, n_i - 1}`. -/
def makespan (inst : JobShopInstance) (π : Schedule inst) : ℝ :=
  Finset.univ.sup' (jobUniv_nonempty inst)
    (fun i ↦ completion inst π (lastOpOfJob inst i))

lemma makespan_def (inst : JobShopInstance) (π : Schedule inst) :
    makespan inst π =
      Finset.univ.sup' (jobUniv_nonempty inst)
        (fun i ↦ completion inst π (lastOpOfJob inst i)) := by rfl

lemma completion_last_le_makespan (inst : JobShopInstance) (π : Schedule inst)
    (i : Fin inst.numJobs) :
    completion inst π (lastOpOfJob inst i) ≤ makespan inst π :=
  Finset.le_sup' (fun j ↦ completion inst π (lastOpOfJob inst j)) (Finset.mem_univ i)

/-- Whether transition into operation `o` requires inter-cell transport under `\pi`. -/
def needsTransport (inst : JobShopInstance) (π : Schedule inst) (o : OpId inst) : Bool :=
  match predOp? inst o with
  | none => false
  | some p => decide (inst.cell (π.machine p) ≠ inst.cell (π.machine o))

lemma needsTransport_def (inst : JobShopInstance) (π : Schedule inst) (o : OpId inst) :
    needsTransport inst π o =
      match predOp? inst o with
      | none => false
      | some p => decide (inst.cell (π.machine p) ≠ inst.cell (π.machine o)) := by rfl

/-- Pickup cell of a transported operation `o` under schedule `\pi`. -/
def pickupCell (inst : JobShopInstance) (π : Schedule inst) (o : OpId inst) :
    Fin inst.numCells :=
  match predOp? inst o with
  | none => inst.cell (π.machine o)
  | some p => inst.cell (π.machine p)

lemma pickupCell_def (inst : JobShopInstance) (π : Schedule inst) (o : OpId inst) :
    pickupCell inst π o =
      match predOp? inst o with
      | none => inst.cell (π.machine o)
      | some p => inst.cell (π.machine p) := by rfl

/-- Arrival time `\mathrm{depart}(o) + \tau(\mathrm{pickupCell}(o), \mathrm{cell}(\mu_o))`
of transport task `o`. -/
def arrival (inst : JobShopInstance) (π : Schedule inst) (o : OpId inst) : ℝ :=
  π.depart o + inst.tau (pickupCell inst π o) (inst.cell (π.machine o))

lemma arrival_def (inst : JobShopInstance) (π : Schedule inst) (o : OpId inst) :
    arrival inst π o =
      π.depart o + inst.tau (pickupCell inst π o) (inst.cell (π.machine o)) := by rfl

/-- Vehicle sequence timing validity from current cell `curCell` and free time `curFree`. -/
def isVehSeqValid (inst : JobShopInstance) (π : Schedule inst)
    (curCell : Fin inst.numCells) (curFree : ℝ) : List (OpId inst) → Prop
  | [] => True
  | o :: rest =>
    0 ≤ π.emptyStart o ∧
    curFree ≤ π.emptyStart o ∧
    π.emptyStart o + inst.tauEmpty curCell (pickupCell inst π o) ≤ π.depart o ∧
    isVehSeqValid inst π (inst.cell (π.machine o)) (arrival inst π o) rest

@[simp]
lemma isVehSeqValid_nil (inst : JobShopInstance) (π : Schedule inst)
    (curCell : Fin inst.numCells) (curFree : ℝ) :
    isVehSeqValid inst π curCell curFree [] = True := by rfl

@[simp]
lemma isVehSeqValid_cons (inst : JobShopInstance) (π : Schedule inst)
    (curCell : Fin inst.numCells) (curFree : ℝ) (o : OpId inst) (rest : List (OpId inst)) :
    isVehSeqValid inst π curCell curFree (o :: rest) =
      (0 ≤ π.emptyStart o ∧
      curFree ≤ π.emptyStart o ∧
      π.emptyStart o + inst.tauEmpty curCell (pickupCell inst π o) ≤ π.depart o ∧
      isVehSeqValid inst π (inst.cell (π.machine o)) (arrival inst π o) rest) := by rfl

/-- Whether `\pi` belongs to the relaxed CP-SAT disjunctive space `\mathcal{F}(s)` extending
partial state `s`. -/
def IsDisjunctiveSchedule (inst : JobShopInstance) (s : ScheduleState inst)
    (π : Schedule inst) : Prop :=
  (∀ o, π.machine o ∈ inst.elig o.job o.idx) ∧
  (∀ o, 0 ≤ π.start o) ∧
  (∀ o₁ o₂, o₁ ≠ o₂ → π.machine o₁ = π.machine o₂ →
    completion inst π o₁ ≤ π.start o₂ ∨ completion inst π o₂ ≤ π.start o₁) ∧
  (∀ o p, predOp? inst o = some p →
    (inst.cell (π.machine p) = inst.cell (π.machine o) →
      completion inst π p + inst.lag p.job p.idx ≤ π.start o) ∧
    (inst.cell (π.machine p) ≠ inst.cell (π.machine o) →
      completion inst π p + inst.lag p.job p.idx ≤ π.depart o ∧
      arrival inst π o ≤ π.start o)) ∧
  (∀ v, (π.vehSeq v).Nodup) ∧
  (∀ v₁ v₂, v₁ ≠ v₂ → List.Disjoint (π.vehSeq v₁) (π.vehSeq v₂)) ∧
  (∀ o, (∃ v, o ∈ π.vehSeq v) ↔ needsTransport inst π o = true) ∧
  (∀ v, isVehSeqValid inst π (inst.vehInitCell v) 0 (π.vehSeq v)) ∧
  (∀ o m st comp, s.opStatus o = .realized m st comp →
    π.machine o = m ∧ π.start o = st) ∧
  (∀ o m a rel cHat, s.opStatus o = .inTransitUnserved m a rel cHat →
    π.machine o = m) ∧
  (∀ o m a rel cHat v z emptySt dep arr comp,
    s.opStatus o = .inTransitServed m a rel cHat v z emptySt dep arr comp →
    π.machine o = m ∧ π.emptyStart o = emptySt ∧ π.depart o = dep ∧ o ∈ π.vehSeq v) ∧
  (∀ v o, o ∈ π.vehSeq v → o ∉ (s.vehLog v).map (·.op) →
    s.vehFree v ≤ π.emptyStart o)

lemma isDisjunctiveSchedule_def (inst : JobShopInstance) (s : ScheduleState inst)
    (π : Schedule inst) :
    IsDisjunctiveSchedule inst s π =
      ((∀ o, π.machine o ∈ inst.elig o.job o.idx) ∧
      (∀ o, 0 ≤ π.start o) ∧
      (∀ o₁ o₂, o₁ ≠ o₂ → π.machine o₁ = π.machine o₂ →
        completion inst π o₁ ≤ π.start o₂ ∨ completion inst π o₂ ≤ π.start o₁) ∧
      (∀ o p, predOp? inst o = some p →
        (inst.cell (π.machine p) = inst.cell (π.machine o) →
          completion inst π p + inst.lag p.job p.idx ≤ π.start o) ∧
        (inst.cell (π.machine p) ≠ inst.cell (π.machine o) →
          completion inst π p + inst.lag p.job p.idx ≤ π.depart o ∧
          arrival inst π o ≤ π.start o)) ∧
      (∀ v, (π.vehSeq v).Nodup) ∧
      (∀ v₁ v₂, v₁ ≠ v₂ → List.Disjoint (π.vehSeq v₁) (π.vehSeq v₂)) ∧
      (∀ o, (∃ v, o ∈ π.vehSeq v) ↔ needsTransport inst π o = true) ∧
      (∀ v, isVehSeqValid inst π (inst.vehInitCell v) 0 (π.vehSeq v)) ∧
      (∀ o m st comp, s.opStatus o = .realized m st comp →
        π.machine o = m ∧ π.start o = st) ∧
      (∀ o m a rel cHat, s.opStatus o = .inTransitUnserved m a rel cHat →
        π.machine o = m) ∧
      (∀ o m a rel cHat v z emptySt dep arr comp,
        s.opStatus o = .inTransitServed m a rel cHat v z emptySt dep arr comp →
        π.machine o = m ∧ π.emptyStart o = emptySt ∧ π.depart o = dep ∧ o ∈ π.vehSeq v) ∧
      (∀ v o, o ∈ π.vehSeq v → o ∉ (s.vehLog v).map (·.op) →
        s.vehFree v ≤ π.emptyStart o)) := by rfl

/-- The CP-SAT disjunctive completion class `\mathcal{F}(s)` at state `s`. -/
def DisjunctiveClass (inst : JobShopInstance) (s : ScheduleState inst) :
    Set (Schedule inst) :=
  { π | IsDisjunctiveSchedule inst s π }

lemma disjunctiveClass_def (inst : JobShopInstance) (s : ScheduleState inst) :
    DisjunctiveClass inst s = { π | IsDisjunctiveSchedule inst s π } := by rfl

@[simp, grind =]
lemma mem_disjunctiveClass_iff (inst : JobShopInstance) (s : ScheduleState inst)
    (π : Schedule inst) :
    π ∈ DisjunctiveClass inst s ↔ IsDisjunctiveSchedule inst s π := by rfl

/-! ### Delay semantics realized by feasible schedules -/

/-- A machine-free lag blocks only the job from `completion p` to `completion p + inst.lag p`,
releasing `π.machine p` immediately at `completion p` for any other non-identical operation. -/
theorem machineFree_lag_semantics {inst : JobShopInstance} {s : ScheduleState inst}
    {π : Schedule inst} (hπ : π ∈ DisjunctiveClass inst s)
    {o p : OpId inst} (hp : predOp? inst o = some p) :
    DelayClass.machineFree.blocks = .jobOnly ∧
    DelayClass.machineFree.durationSource = .instanceFixed ∧
    completion inst π p + inst.lag p.job p.idx ≤ π.start o ∧
    (∀ q : OpId inst, q ≠ p → π.machine q = π.machine p →
      completion inst π q ≤ π.start p ∨ completion inst π p ≤ π.start q) := by
  rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ
  rcases hπ with ⟨_, _, hnoov, hprec, _⟩
  refine ⟨DelayClass.blocks_machineFree, DelayClass.durationSource_machineFree, ?_,
    fun q hqp hmq ↦ hnoov q p hqp hmq⟩
  by_cases hcell : inst.cell (π.machine p) = inst.cell (π.machine o)
  · exact (hprec o p hp).1 hcell
  · obtain ⟨hdep, harr⟩ := (hprec o p hp).2 hcell
    have hτ : 0 ≤ inst.tau (pickupCell inst π o) (inst.cell (π.machine o)) :=
      inst.tau_nonneg _ _
    have ha : π.depart o ≤ arrival inst π o := by
      rw [arrival_def]
      linarith
    exact hdep.trans (ha.trans harr)

/-- An inter-cell job transition in any feasible schedule seizes a vehicle over
`[emptyStart o, arrival o)` and imposes an effective schedule-determined wait from
`completion p + inst.lag p` to `arrival o`, bounded below by `\tau(cell(\mu_p), cell(\mu_o))`. -/
theorem resourceCoupled_transport_semantics {inst : JobShopInstance} {s : ScheduleState inst}
    {π : Schedule inst} (hπ : π ∈ DisjunctiveClass inst s)
    {o p : OpId inst} (hp : predOp? inst o = some p)
    (hdiff : inst.cell (π.machine p) ≠ inst.cell (π.machine o)) :
    DelayClass.resourceCoupled.blocks = .jobAndThirdResource ∧
    DelayClass.resourceCoupled.durationSource = .scheduleDetermined ∧
    (∃ v : Fin inst.numVehicles, o ∈ π.vehSeq v) ∧
    completion inst π p + inst.lag p.job p.idx ≤ π.depart o ∧
    inst.tau (inst.cell (π.machine p)) (inst.cell (π.machine o)) ≤
      arrival inst π o - (completion inst π p + inst.lag p.job p.idx) ∧
    arrival inst π o ≤ π.start o := by
  rw [mem_disjunctiveClass_iff, isDisjunctiveSchedule_def] at hπ
  rcases hπ with ⟨_, _, _, hprec, _, _, hveh, _⟩
  obtain ⟨hdep, harr⟩ := (hprec o p hp).2 hdiff
  have hneed : needsTransport inst π o = true := by
    rw [needsTransport_def, hp]
    exact decide_eq_true hdiff
  have hpick : pickupCell inst π o = inst.cell (π.machine p) := by
    rw [pickupCell_def, hp]
  refine ⟨DelayClass.blocks_resourceCoupled, DelayClass.durationSource_resourceCoupled,
    (hveh o).mpr hneed, hdep, ?_, harr⟩
  rw [arrival_def, hpick]
  linarith

end Papers.arxiv_2610_22433
