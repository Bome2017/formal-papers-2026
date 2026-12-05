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

public import Papers.arxiv_2610_22433.Dynamics

import Mathlib.Tactic.Linarith

/-!
# Partial-Schedule State Invariants and Single-Step Clock Monotonicity

Structural invariants on `ScheduleState`, root satisfaction, single-step monotonicity of resource
clocks and vehicle logs, and operation lifecycle persistence under `Step`.

## Main declarations

- `Papers.arxiv_2610_22433.isVehLogChain`: exact timing and cell chain for `ScheduleState.vehLog`.
- `Papers.arxiv_2610_22433.StateInvariant`, `Papers.arxiv_2610_22433.stateInvariant_root`.
- `Papers.arxiv_2610_22433.mchBusy_mono_of_step`,
  `Papers.arxiv_2610_22433.vehFree_mono_of_step`,
  `Papers.arxiv_2610_22433.jobReady_mono_of_step`,
  `Papers.arxiv_2610_22433.vehLog_prefix_of_step`.
- `Papers.arxiv_2610_22433.opStatus_realized_of_step`,
  `Papers.arxiv_2610_22433.opStatus_inTransitServed_of_step`,
  `Papers.arxiv_2610_22433.opStatus_inTransitUnserved_of_step`.

## Source correspondence

- `theory.tex`,
  `supplementary.pdf` (Section XI).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22433

/-! ### Vehicle log chain invariants -/

/-- Exact empty/loaded timing and cell-chaining predicate on a vehicle task log from initial
`(curCell, curFree)` to ending `(endCell, endFree)`. -/
def isVehLogChain (inst : JobShopInstance) (curCell : Fin inst.numCells) (curFree : ℝ)
    (endCell : Fin inst.numCells) (endFree : ℝ) : List (ServedTask inst) → Prop
  | [] => curCell = endCell ∧ curFree = endFree
  | t :: rest =>
    t.prevCell = curCell ∧
    0 ≤ t.emptyStart ∧
    curFree ≤ t.emptyStart ∧
    t.depart = t.emptyStart + inst.tauEmpty curCell t.pickupCell ∧
    t.arrival = t.depart + inst.tau t.pickupCell t.dropoffCell ∧
    isVehLogChain inst t.dropoffCell t.arrival endCell endFree rest

@[simp]
lemma isVehLogChain_nil (inst : JobShopInstance) (c₀ : Fin inst.numCells) (f₀ : ℝ)
    (c₁ : Fin inst.numCells) (f₁ : ℝ) :
    isVehLogChain inst c₀ f₀ c₁ f₁ [] = (c₀ = c₁ ∧ f₀ = f₁) := by rfl

@[simp]
lemma isVehLogChain_cons (inst : JobShopInstance) (c₀ : Fin inst.numCells) (f₀ : ℝ)
    (c₁ : Fin inst.numCells) (f₁ : ℝ) (t : ServedTask inst) (rest : List (ServedTask inst)) :
    isVehLogChain inst c₀ f₀ c₁ f₁ (t :: rest) =
      (t.prevCell = c₀ ∧ 0 ≤ t.emptyStart ∧ f₀ ≤ t.emptyStart ∧
      t.depart = t.emptyStart + inst.tauEmpty c₀ t.pickupCell ∧
      t.arrival = t.depart + inst.tau t.pickupCell t.dropoffCell ∧
      isVehLogChain inst t.dropoffCell t.arrival c₁ f₁ rest) := by rfl

lemma isVehLogChain_append_singleton {inst : JobShopInstance} {c₀ c₁ : Fin inst.numCells}
    {f₀ f₁ : ℝ} {L : List (ServedTask inst)} (hL : isVehLogChain inst c₀ f₀ c₁ f₁ L)
    (t : ServedTask inst) (hpc : t.prevCell = c₁) (he : 0 ≤ t.emptyStart)
    (hf : f₁ ≤ t.emptyStart)
    (hd : t.depart = t.emptyStart + inst.tauEmpty c₁ t.pickupCell)
    (ha : t.arrival = t.depart + inst.tau t.pickupCell t.dropoffCell) :
    isVehLogChain inst c₀ f₀ t.dropoffCell t.arrival (L ++ [t]) := by
  induction L generalizing c₀ f₀ with
  | nil =>
    rw [isVehLogChain_nil] at hL
    rcases hL with ⟨rfl, rfl⟩
    exact ⟨hpc, he, hf, hd, ha, rfl, rfl⟩
  | cons x xs ih =>
    rw [isVehLogChain_cons] at hL
    rcases hL with ⟨hx1, hx2, hx3, hx4, hx5, hxs⟩
    exact ⟨hx1, hx2, hx3, hx4, hx5, ih hxs⟩

lemma isVehLogChain_curFree_le_endFree {inst : JobShopInstance} {c₀ c₁ : Fin inst.numCells}
    {f₀ f₁ : ℝ} {L : List (ServedTask inst)} (hL : isVehLogChain inst c₀ f₀ c₁ f₁ L) :
    f₀ ≤ f₁ := by
  induction L generalizing c₀ f₀ with
  | nil =>
    rw [isVehLogChain_nil] at hL
    exact le_of_eq hL.2
  | cons t rest ih =>
    rw [isVehLogChain_cons] at hL
    rcases hL with ⟨_, _, hf0, hd, ha, hrest⟩
    have hte := inst.tauEmpty_nonneg c₀ t.pickupCell
    have ht := inst.tau_nonneg t.pickupCell t.dropoffCell
    have hfa : f₀ ≤ t.arrival := by linarith
    exact hfa.trans (ih hrest)

lemma isVehLogChain_mem_ge_curFree {inst : JobShopInstance} {c₀ c₁ : Fin inst.numCells}
    {f₀ f₁ : ℝ} {L : List (ServedTask inst)} (hL : isVehLogChain inst c₀ f₀ c₁ f₁ L)
    {t : ServedTask inst} (ht : t ∈ L) :
    f₀ ≤ t.emptyStart := by
  induction L generalizing c₀ f₀ with
  | nil => simp at ht
  | cons x xs ih =>
    rw [isVehLogChain_cons] at hL
    rcases hL with ⟨_, _, hf0, hd, ha, hxs⟩
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact hf0
    · have hte := inst.tauEmpty_nonneg c₀ x.pickupCell
      have htτ := inst.tau_nonneg x.pickupCell x.dropoffCell
      have hfx : f₀ ≤ x.arrival := by linarith
      exact hfx.trans (ih hxs hmem)

lemma isVehLogChain_split {inst : JobShopInstance} {c₀ c₁ c₂ : Fin inst.numCells}
    {f₀ f₁ f₂ : ℝ} {L₁ L₂ : List (ServedTask inst)}
    (h1 : isVehLogChain inst c₀ f₀ c₁ f₁ L₁)
    (h12 : isVehLogChain inst c₀ f₀ c₂ f₂ (L₁ ++ L₂)) :
    isVehLogChain inst c₁ f₁ c₂ f₂ L₂ := by
  induction L₁ generalizing c₀ f₀ with
  | nil =>
    rw [isVehLogChain_nil] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa using h12
  | cons x xs ih =>
    rw [isVehLogChain_cons] at h1
    rw [List.cons_append, isVehLogChain_cons] at h12
    exact ih h1.2.2.2.2.2 h12.2.2.2.2.2

/-! ### Structural state invariants -/

/-- Structural state invariants maintained across all reachable partial-schedule states. -/
structure StateInvariant (inst : JobShopInstance) (s : ScheduleState inst) : Prop where
  /-- Machine busy clocks are nonnegative. -/
  mchBusy_nonneg : ∀ m, 0 ≤ s.mchBusy m
  /-- Vehicle free clocks are nonnegative. -/
  vehFree_nonneg : ∀ v, 0 ≤ s.vehFree v
  /-- Job ready clocks are nonnegative. -/
  jobReady_nonneg : ∀ i, 0 ≤ s.jobReady i
  /-- In-order execution along each job chain. -/
  in_order : ∀ (i : Fin inst.numJobs) (j₁ j₂ : ℕ)
      (h₁ : j₁ < inst.numOps i) (h₂ : j₂ < inst.numOps i),
      j₁ < j₂ → s.opStatus ⟨i, ⟨j₂, h₂⟩⟩ ≠ .uncommitted →
      ∃ m st comp, s.opStatus ⟨i, ⟨j₁, h₁⟩⟩ = .realized m st comp
  /-- Per-operation invariants by lifecycle status. -/
  op_inv : ∀ o : OpId inst,
    match s.opStatus o with
    | .uncommitted => True
    | .inTransitUnserved m a rel cHat =>
      m ∈ inst.elig o.job o.idx ∧
      (∃ p mPrev stPrev compPrev, predOp? inst o = some p ∧
        s.opStatus p = .realized mPrev stPrev compPrev ∧
        a = inst.cell mPrev ∧ a ≠ inst.cell m ∧
        compPrev + inst.lag p.job p.idx ≤ rel) ∧
      cHat = rel + inst.tau a (inst.cell m) + inst.proc o.job o.idx m ∧
      s.mchBusy m = cHat ∧
      s.jobReady o.job ≤ rel ∧
      (∀ o₂ st₂ comp₂, s.opStatus o₂ = .realized m st₂ comp₂ → comp₂ ≤ rel) ∧
      (∀ o', o' ≠ o → isInTransitOn inst s m o' = false)
    | .inTransitServed m a rel cHat v z emptySt dep arr comp =>
      m ∈ inst.elig o.job o.idx ∧
      (∃ p mPrev stPrev compPrev, predOp? inst o = some p ∧
        s.opStatus p = .realized mPrev stPrev compPrev ∧
        a = inst.cell mPrev ∧ a ≠ inst.cell m ∧
        compPrev + inst.lag p.job p.idx ≤ rel) ∧
      cHat = rel + inst.tau a (inst.cell m) + inst.proc o.job o.idx m ∧
      rel ≤ emptySt ∧
      dep = emptySt + inst.tauEmpty z a ∧
      arr = dep + inst.tau a (inst.cell m) ∧
      comp = arr + inst.proc o.job o.idx m ∧
      s.mchBusy m = cHat ∧
      s.jobReady o.job ≤ rel ∧
      arr ≤ s.vehFree v ∧
      (∀ o₂ st₂ comp₂, s.opStatus o₂ = .realized m st₂ comp₂ → comp₂ ≤ rel) ∧
      (∀ o', o' ≠ o → isInTransitOn inst s m o' = false)
    | .realized m st comp =>
      m ∈ inst.elig o.job o.idx ∧
      0 ≤ st ∧
      comp = st + inst.proc o.job o.idx m ∧
      comp ≤ s.mchBusy m ∧
      comp + inst.lag o.job o.idx ≤ s.jobReady o.job ∧
      (match predOp? inst o with
      | none => True
      | some p => ∃ mPrev stPrev compPrev,
        s.opStatus p = .realized mPrev stPrev compPrev ∧
        (inst.cell mPrev = inst.cell m → compPrev + inst.lag p.job p.idx ≤ st) ∧
        (inst.cell mPrev ≠ inst.cell m →
          compPrev + inst.lag p.job p.idx + inst.tau (inst.cell mPrev) (inst.cell m) ≤ st))
  /-- Non-overlap of distinct realized operations on the same machine. -/
  realized_disjoint : ∀ o₁ o₂ m st₁ comp₁ st₂ comp₂,
    o₁ ≠ o₂ →
    s.opStatus o₁ = .realized m st₁ comp₁ →
    s.opStatus o₂ = .realized m st₂ comp₂ →
    comp₁ ≤ st₂ ∨ comp₂ ≤ st₁
  /-- Machine busy clock is `0` or attained by an already-booked operation completion. -/
  mchBusy_upper : ∀ m, s.mchBusy m = 0 ∨
    (∃ o st comp, s.opStatus o = .realized m st comp ∧ s.mchBusy m = comp) ∨
    (∃ o a rel cHat, s.opStatus o = .inTransitUnserved m a rel cHat ∧ s.mchBusy m = cHat) ∨
    (∃ o a rel cHat v z emptySt dep arr comp,
      s.opStatus o = .inTransitServed m a rel cHat v z emptySt dep arr comp ∧
      s.mchBusy m = cHat)
  /-- Vehicle free clock is `0` or bounded by an already-dispatched task arrival/completion. -/
  vehFree_upper : ∀ v, s.vehFree v = 0 ∨
    (∃ o m a rel cHat z emptySt dep arr comp,
      s.opStatus o = .inTransitServed m a rel cHat v z emptySt dep arr comp ∧
      s.vehFree v = arr) ∨
    (∃ o m st comp, s.opStatus o = .realized m st comp ∧ s.vehFree v ≤ comp)
  /-- Each vehicle log forms an exact cell/timing chain from `(vehInitCell v, 0)` to
  `(vehCell v, vehFree v)`. -/
  vehLog_chain : ∀ v,
    isVehLogChain inst (inst.vehInitCell v) 0 (s.vehCell v) (s.vehFree v) (s.vehLog v)
  /-- No duplicate operations in any single vehicle log. -/
  vehLog_nodup : ∀ v, ((s.vehLog v).map (·.op)).Nodup
  /-- Vehicle logs are pairwise disjoint across distinct vehicles. -/
  vehLog_disjoint : ∀ v₁ v₂,
    v₁ ≠ v₂ → List.Disjoint ((s.vehLog v₁).map (·.op)) ((s.vehLog v₂).map (·.op))
  /-- Consistency of every logged `ServedTask` with current operation statuses. -/
  vehLog_task_inv : ∀ v (t : ServedTask inst), t ∈ s.vehLog v →
    (∃ p mPrev stPrev compPrev, predOp? inst t.op = some p ∧
      s.opStatus p = .realized mPrev stPrev compPrev ∧
      t.pickupCell = inst.cell mPrev ∧ t.pickupCell ≠ t.dropoffCell ∧
      compPrev + inst.lag p.job p.idx ≤ t.depart) ∧
    ((∃ m rel cHat comp,
      s.opStatus t.op = .inTransitServed m t.pickupCell rel cHat v
        t.prevCell t.emptyStart t.depart t.arrival comp ∧
      inst.cell m = t.dropoffCell) ∨
     (∃ m comp, s.opStatus t.op = .realized m t.arrival comp ∧ inst.cell m = t.dropoffCell))
  /-- Every served in-transit operation has its corresponding `ServedTask` in `s.vehLog v`. -/
  vehLog_mem_of_inTransitServed : ∀ o m a rel cHat v z e d ar comp,
    s.opStatus o = .inTransitServed m a rel cHat v z e d ar comp →
    (⟨o, a, inst.cell m, z, e, d, ar⟩ : ServedTask inst) ∈ s.vehLog v
  /-- Every realized operation whose predecessor is on a different cell is recorded in some
  vehicle log. -/
  vehLog_mem_of_realized_diff : ∀ o p m mPrev st comp stP compP,
    predOp? inst o = some p →
    s.opStatus o = .realized m st comp →
    s.opStatus p = .realized mPrev stP compP →
    inst.cell mPrev ≠ inst.cell m →
    ∃ v t, t ∈ s.vehLog v ∧ t.op = o

lemma stateInvariant_root (inst : JobShopInstance) :
    StateInvariant inst (rootState inst) where
  mchBusy_nonneg m := by simp
  vehFree_nonneg v := by simp
  jobReady_nonneg i := by simp
  in_order _ _ _ _ _ _ h := False.elim (h (by simp))
  op_inv o := by simp only [rootState_opStatus]
  realized_disjoint _ _ _ _ _ _ _ _ h1 _ := by simp at h1
  mchBusy_upper m := Or.inl (by simp)
  vehFree_upper v := Or.inl (by simp)
  vehLog_chain v := by simp
  vehLog_nodup v := by simp
  vehLog_disjoint v₁ v₂ _ := by
    simp only [rootState_vehLog, List.map_nil, List.disjoint_nil_left]
  vehLog_task_inv _ _ ht := by simp at ht
  vehLog_mem_of_inTransitServed _ _ _ _ _ _ _ _ _ _ _ h := by simp at h
  vehLog_mem_of_realized_diff _ _ _ _ _ _ _ _ _ h _ _ := by simp at h

/-! ### Single-step monotonicity and status persistence -/

lemma mchBusy_mono_of_step (inst : JobShopInstance) {s s' : ScheduleState inst}
    (hinv : StateInvariant inst s) (hstep : Step inst s s') (m : Fin inst.numMachines) :
    s.mchBusy m ≤ s'.mchBusy m := by
  cases hstep with
  | commitZero i h0 m₀ hm _ _ =>
    by_cases h : m = m₀
    · subst h
      have hp := inst.proc_pos i ⟨0, h0⟩ m hm
      simp only [commitSameCellState_mchBusy, ↓reduceIte]
      linarith [le_max_right (s.jobReady i) (s.mchBusy m)]
    · simp [commitSameCellState_mchBusy, h]
  | commitSuccSameCell i j hj m₀ _ _ _ hm _ _ _ _ =>
    by_cases h : m = m₀
    · subst h
      have hp := inst.proc_pos i ⟨j + 1, hj⟩ m hm
      simp only [commitSameCellState_mchBusy, ↓reduceIte]
      linarith [le_max_right (s.jobReady i) (s.mchBusy m)]
    · simp [commitSameCellState_mchBusy, h]
  | commitSuccInTransit i j hj m₀ mPrev _ _ hm _ _ _ _ =>
    by_cases h : m = m₀
    · subst h
      have hp := inst.proc_pos i ⟨j + 1, hj⟩ m hm
      have ht := inst.tau_nonneg (inst.cell mPrev) (inst.cell m)
      simp only [commitInTransitState_mchBusy, ↓reduceIte]
      linarith [le_max_right (s.jobReady i) (s.mchBusy m)]
    · simp [commitInTransitState_mchBusy, h]
  | serveTransport =>
    simp only [serveTransportState_mchBusy, le_rfl]
  | realizeArrival o m₀ a _ _ _ z _ _ _ comp hit =>
    by_cases h : m = m₀
    · subst h
      have ho := hinv.op_inv o
      rw [hit] at ho
      rcases ho with ⟨_, _, hcHat, hbusy, hrel, hdep, harr, hcomp, _⟩
      have hte := inst.tauEmpty_nonneg z a
      simp only [realizeArrivalState_mchBusy, ↓reduceIte]
      linarith
    · simp [realizeArrivalState_mchBusy, h]

lemma vehFree_mono_of_step (inst : JobShopInstance) {s s' : ScheduleState inst}
    (hstep : Step inst s s') (v : Fin inst.numVehicles) :
    s.vehFree v ≤ s'.vehFree v := by
  cases hstep with
  | commitZero => simp only [commitSameCellState_vehFree, le_rfl]
  | commitSuccSameCell => simp only [commitSameCellState_vehFree, le_rfl]
  | commitSuccInTransit => simp only [commitInTransitState_vehFree, le_rfl]
  | serveTransport o m a rel _ v₀ _ =>
    by_cases h : v = v₀
    · subst h
      have hte := inst.tauEmpty_nonneg (s.vehCell v) a
      have ht := inst.tau_nonneg a (inst.cell m)
      simp only [serveTransportState_vehFree, ↓reduceIte]
      linarith [le_max_left (s.vehFree v) rel]
    · simp [serveTransportState_vehFree, h]
  | realizeArrival => simp only [realizeArrivalState_vehFree, le_rfl]

lemma jobReady_mono_of_step (inst : JobShopInstance) {s s' : ScheduleState inst}
    (hinv : StateInvariant inst s) (hstep : Step inst s s') (i : Fin inst.numJobs) :
    s.jobReady i ≤ s'.jobReady i := by
  cases hstep with
  | commitZero i₀ h0 m hm _ _ =>
    by_cases h : i = i₀
    · subst h
      have hp := inst.proc_pos i ⟨0, h0⟩ m hm
      have hl := inst.lag_nonneg i ⟨0, h0⟩
      simp only [commitSameCellState_jobReady, ↓reduceIte]
      linarith [le_max_left (s.jobReady i) (s.mchBusy m)]
    · simp [commitSameCellState_jobReady, h]
  | commitSuccSameCell i₀ j hj m _ _ _ hm _ _ _ _ =>
    by_cases h : i = i₀
    · subst h
      have hp := inst.proc_pos i ⟨j + 1, hj⟩ m hm
      have hl := inst.lag_nonneg i ⟨j + 1, hj⟩
      simp only [commitSameCellState_jobReady, ↓reduceIte]
      linarith [le_max_left (s.jobReady i) (s.mchBusy m)]
    · simp [commitSameCellState_jobReady, h]
  | commitSuccInTransit => simp only [commitInTransitState_jobReady, le_rfl]
  | serveTransport => simp only [serveTransportState_jobReady, le_rfl]
  | realizeArrival o m a _ _ _ z _ _ _ comp hit =>
    by_cases h : i = o.job
    · subst h
      have ho := hinv.op_inv o
      rw [hit] at ho
      rcases ho with ⟨hm, _, _, hrel, hdep, harr, hcomp, _, hjr, _⟩
      have hte := inst.tauEmpty_nonneg z a
      have ht := inst.tau_nonneg a (inst.cell m)
      have hp := inst.proc_pos o.job o.idx m hm
      have hl := inst.lag_nonneg o.job o.idx
      simp only [realizeArrivalState_jobReady, ↓reduceIte]
      linarith
    · simp [realizeArrivalState_jobReady, h]

lemma vehLog_prefix_of_step (inst : JobShopInstance) {s₁ s₂ : ScheduleState inst}
    (hstep : Step inst s₁ s₂) (v : Fin inst.numVehicles) :
    s₁.vehLog v <+: s₂.vehLog v := by
  cases hstep with
  | commitZero => simp only [commitSameCellState_vehLog, List.prefix_rfl]
  | commitSuccSameCell => simp only [commitSameCellState_vehLog, List.prefix_rfl]
  | commitSuccInTransit => simp only [commitInTransitState_vehLog, List.prefix_rfl]
  | serveTransport _ _ _ _ _ v₀ _ =>
    by_cases h : v = v₀
    · subst h; simp [List.prefix_append]
    · simp [serveTransportState_vehLog, h]
  | realizeArrival => simp only [realizeArrivalState_vehLog, List.prefix_rfl]

lemma opStatus_realized_of_step {inst : JobShopInstance} {s₁ s₂ : ScheduleState inst}
    (hstep : Step inst s₁ s₂) {o : OpId inst} {m : Fin inst.numMachines} {st comp : ℝ}
    (h : s₁.opStatus o = .realized m st comp) :
    s₂.opStatus o = .realized m st comp := by
  cases hstep with
  | commitZero i h0 _ _ huncomm _ =>
    have hne : o ≠ ⟨i, ⟨0, h0⟩⟩ := fun heq ↦ by rw [heq, huncomm] at h; exact absurd h (by simp)
    simp [commitSameCellState_opStatus, hne, h]
  | commitSuccSameCell i j hj _ _ _ _ _ huncomm _ _ _ =>
    have hne : o ≠ ⟨i, ⟨j + 1, hj⟩⟩ := fun heq ↦ by rw [heq, huncomm] at h; exact absurd h (by simp)
    simp [commitSameCellState_opStatus, hne, h]
  | commitSuccInTransit i j hj _ _ _ _ _ huncomm _ _ _ =>
    have hne : o ≠ ⟨i, ⟨j + 1, hj⟩⟩ := fun heq ↦ by rw [heq, huncomm] at h; exact absurd h (by simp)
    simp [commitInTransitState_opStatus, hne, h]
  | serveTransport o' _ _ _ _ _ hit =>
    have hne : o ≠ o' := fun heq ↦ by rw [heq, hit] at h; exact absurd h (by simp)
    simp [serveTransportState_opStatus, hne, h]
  | realizeArrival o' _ _ _ _ _ _ _ _ _ _ hit =>
    have hne : o ≠ o' := fun heq ↦ by rw [heq, hit] at h; exact absurd h (by simp)
    simp [realizeArrivalState_opStatus, hne, h]

lemma opStatus_inTransitServed_of_step {inst : JobShopInstance} {s₁ s₂ : ScheduleState inst}
    (hstep : Step inst s₁ s₂) {o : OpId inst} {m : Fin inst.numMachines}
    {a : Fin inst.numCells} {rel cHat : ℝ} {v : Fin inst.numVehicles} {z : Fin inst.numCells}
    {e d ar comp : ℝ}
    (h : s₁.opStatus o = .inTransitServed m a rel cHat v z e d ar comp) :
    s₂.opStatus o = .inTransitServed m a rel cHat v z e d ar comp ∨
      s₂.opStatus o = .realized m ar comp := by
  cases hstep with
  | commitZero i h0 _ _ huncomm _ =>
    have hne : o ≠ ⟨i, ⟨0, h0⟩⟩ := fun heq ↦ by rw [heq, huncomm] at h; exact absurd h (by simp)
    exact Or.inl (by simp [commitSameCellState_opStatus, hne, h])
  | commitSuccSameCell i j hj _ _ _ _ _ huncomm _ _ _ =>
    have hne : o ≠ ⟨i, ⟨j + 1, hj⟩⟩ := fun heq ↦ by rw [heq, huncomm] at h; exact absurd h (by simp)
    exact Or.inl (by simp [commitSameCellState_opStatus, hne, h])
  | commitSuccInTransit i j hj _ _ _ _ _ huncomm _ _ _ =>
    have hne : o ≠ ⟨i, ⟨j + 1, hj⟩⟩ := fun heq ↦ by rw [heq, huncomm] at h; exact absurd h (by simp)
    exact Or.inl (by simp [commitInTransitState_opStatus, hne, h])
  | serveTransport o' _ _ _ _ _ hit =>
    have hne : o ≠ o' := fun heq ↦ by rw [heq, hit] at h; exact absurd h (by simp)
    exact Or.inl (by simp [serveTransportState_opStatus, hne, h])
  | realizeArrival o' _ _ _ _ _ _ _ _ _ _ hit =>
    by_cases hne : o = o'
    · subst hne; rw [hit, OpStatus.inTransitServed.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact Or.inr (by simp)
    · exact Or.inl (by simp [realizeArrivalState_opStatus, hne, h])

lemma opStatus_inTransitUnserved_of_step {inst : JobShopInstance} {s₁ s₂ : ScheduleState inst}
    (hstep : Step inst s₁ s₂) {o : OpId inst} {m : Fin inst.numMachines}
    {a : Fin inst.numCells} {rel cHat : ℝ}
    (h : s₁.opStatus o = .inTransitUnserved m a rel cHat) :
    s₂.opStatus o = .inTransitUnserved m a rel cHat ∨
      (∃ v z e d ar comp, s₂.opStatus o = .inTransitServed m a rel cHat v z e d ar comp) ∨
      (∃ st comp, s₂.opStatus o = .realized m st comp) := by
  cases hstep with
  | commitZero i h0 _ _ huncomm _ =>
    have hne : o ≠ ⟨i, ⟨0, h0⟩⟩ := fun heq ↦ by rw [heq, huncomm] at h; exact absurd h (by simp)
    exact Or.inl (by simp [commitSameCellState_opStatus, hne, h])
  | commitSuccSameCell i j hj _ _ _ _ _ huncomm _ _ _ =>
    have hne : o ≠ ⟨i, ⟨j + 1, hj⟩⟩ := fun heq ↦ by rw [heq, huncomm] at h; exact absurd h (by simp)
    exact Or.inl (by simp [commitSameCellState_opStatus, hne, h])
  | commitSuccInTransit i j hj _ _ _ _ _ huncomm _ _ _ =>
    have hne : o ≠ ⟨i, ⟨j + 1, hj⟩⟩ := fun heq ↦ by rw [heq, huncomm] at h; exact absurd h (by simp)
    exact Or.inl (by simp [commitInTransitState_opStatus, hne, h])
  | serveTransport o' m' a' rel' cHat' v' hit =>
    by_cases hne : o = o'
    · subst hne; rw [hit, OpStatus.inTransitUnserved.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      refine Or.inr (Or.inl ⟨v', s₁.vehCell v', max (s₁.vehFree v') rel',
        max (s₁.vehFree v') rel' + inst.tauEmpty (s₁.vehCell v') a',
        max (s₁.vehFree v') rel' + inst.tauEmpty (s₁.vehCell v') a' + inst.tau a' (inst.cell m'),
        max (s₁.vehFree v') rel' + inst.tauEmpty (s₁.vehCell v') a' + inst.tau a' (inst.cell m') +
          inst.proc o.job o.idx m',
        by simp⟩)
    · exact Or.inl (by simp [serveTransportState_opStatus, hne, h])
  | realizeArrival o' _ _ _ _ _ _ _ _ _ _ hit =>
    have hne : o ≠ o' := fun heq ↦ by rw [heq, hit] at h; exact absurd h (by simp)
    exact Or.inl (by simp [realizeArrivalState_opStatus, hne, h])

end Papers.arxiv_2610_22433
