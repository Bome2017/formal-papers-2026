module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Xie, Lei Wei, Nikola Bešinović, and
   Meng Wang, "Link-Based Multimodal Traffic Dynamics Model in Continuous-Time Framework",
   arXiv:2607.07152 (v1), https://arxiv.org/abs/2607.07152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   Papers/arxiv_2607_07152/README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Tram Stop Node Dynamics and Dwelling-Induced Road Blockage

Continuous-time macroscopic node model for an unprotected tram stop in the Multimodal Link
Transmission Model (M-LTM) of Ning Xie, Lei Wei, Nikola Bešinović, and Meng Wang, *Link-Based
Multimodal Traffic Dynamics Model in Continuous-Time Framework* (`arXiv:2607.07152v1`), formalized
under standard Lean axioms.

A tram stop is represented as a virtual transfer node parameterized by its positive berth capacity,
minimum tramway headway, and road saturation flow rate (`TramStop`). Scheduled tram arrivals
and dwell durations (`ScheduledTram`) generate the departure dwelling-time profile
(`tramDepartureDwell`) and the road waiting-time profile (`roadWaitingTime`) via pointwise maximum
updates (`dwellUpdate`) over each tram's active departure interval `(t, t + Δ]`. We prove
First-In-First-Out (FIFO) preservation, commutativity and schedule-permutation invariance, strict
causal lookback bounds, dwelling-induced road traffic blockage (both general pre-dwell
demand-supply upper bounds for overlapping schedules and exact flow freezing during unblocked dwell
intervals), stop berth capacity bounds, departure and entry headway bounds, and cumulative flow
monotonicity.

All public declarations in this module live in `namespace Papers.arxiv_2607_07152`.

## Main declarations

- **Stop parameters and scheduled tram arrivals**:
  - `TramStop`, `benchmarkSingleBerthStop`, `benchmarkTwoBerthStop`, `ScheduledTram`,
    `ScheduledTram.departureTime`.
- **FIFO dwelling profiles and schedule updates**:
  - `IsFIFODwell`, `dwellUpdate`, `tramDepartureDwell`, `roadWaitingTime`.
  - `isFIFODwell_const`, `isFIFODwell_dwellUpdate`, `isFIFODwell_tramDepartureDwell`,
    `isFIFODwell_roadWaitingTime`.
  - `dwellUpdate_comm`, `tramDepartureDwell_perm`, `roadWaitingTime_perm`,
    `tramDepartureDwell_eq_max_roadWaitingTime`, `tramDepartureDwell_strict_lookback`.
- **Dwell blockage, stop sending/receiving flows, and link-node boundary transfers**:
  - `sub_dwellUpdate_le`, `sub_tramDepartureDwell_le_arrivalTime`,
    `sub_roadWaitingTime_le_arrivalTime`, `roadWaitingTime_eq_sub_of_mem_Ioc`.
  - `tramStopSendingFlow`, `tramStopReceivingFlow`, `stopTramInLinkOutflow`,
    `stopTramOutLinkInflow`, `stopRoadTransfer`.
  - `stopRoadTransfer_le_preDwell`, `stopRoadTransfer_frozen_during_dwell`,
    `stopTramInLinkOutflow_sub_le_capacity`, `stopTramInLinkOutflow_queue_le_capacity`,
    `stopTramInLinkOutflow_sub_inLinkOutflow_le_one`, `stopTramOutLinkInflow_sub_le_one`,
    `stopTramOutLinkInflow_le_inLinkOutflow`, `stopTramInLinkOutflow_monoOn_Ici`,
    `stopTramInLinkOutflow_mono`, `stopTramOutLinkInflow_mono`.

## Source correspondence

Complete formalization of Section 3.1 (, `lines 175–252` of
`manuscript.tex`, together with the one-node tram stop benchmark
parameters of Section 4.1, Table 1 and `lines 483–501`):
- Arrival and departure dwelling times, Equations (5)–(6) (`lines 179–185`):
  `ScheduledTram`, `ScheduledTram.departureTime`,
  `tramDepartureDwell_singleton_departureTime`, `roadWaitingTime_singleton_departureTime`.
- Cumulative tramway stop sending flow, Equation (7) (,
  `lines 187–194`): `tramStopSendingFlow`, `tramStopSendingFlow_mono`.
- Cumulative tramway stop receiving flow, Equation (8) (,
  `lines 195–202`): `tramStopReceivingFlow`, `tramStopReceivingFlow_monoOn_Ici`,
  `tramStopReceivingFlow_mono`.
- Tramway departure dwelling-time transfer and FIFO preservation, Equation (9)
  (, `lines 206–212`): `IsFIFODwell`, `dwellUpdate`,
  `tramDepartureDwell`, `isFIFODwell_dwellUpdate`, `isFIFODwell_tramDepartureDwell`,
  `dwellUpdate_comm`, `tramDepartureDwell_perm`, `sub_tramDepartureDwell_le_arrivalTime`.
- Tramway incoming-link outflow and outgoing-link inflow, Equations (10)–(11)
  (,
  , `lines 213–221`):
  `stopTramInLinkOutflow`, `stopTramOutLinkInflow`, `stopTramInLinkOutflow_sub_le_capacity`,
  `stopTramInLinkOutflow_queue_le_capacity`, `stopTramOutLinkInflow_sub_le_one`,
  `stopTramInLinkOutflow_mono`, `stopTramOutLinkInflow_mono`.
- Road traffic waiting-time update, Equation (12) (, `lines 229–235`):
  `roadWaitingTime`, `isFIFODwell_roadWaitingTime`, `roadWaitingTime_perm`,
  `sub_roadWaitingTime_le_arrivalTime`, `roadWaitingTime_eq_sub_of_mem_Ioc`.
- Unprotected-stop road cumulative flow transfer and dwelling-induced blockage, Equation (13)
  (, `lines 237–245`): `stopRoadTransfer`,
  `stopRoadTransfer_le_preDwell`, `stopRoadTransfer_frozen_during_dwell`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07152

/-! ### Stop parameters and scheduled tram events -/

/-- Physical capacity, headway, and saturation parameters of an unprotected tram stop node:
positive tramway berth capacity `stopCapacity`, positive minimum tramway headway `minHeadway`, and
positive road saturation flow rate `roadSatFlow`. -/
@[ext]
structure TramStop where
  /-- Maximum number of trams that can dwell simultaneously at the stop. -/
  stopCapacity : ℝ
  /-- Minimum entry and departure time headway between consecutive trams at the stop. -/
  minHeadway : ℝ
  /-- Road traffic saturation flow rate through the unprotected tram stop. -/
  roadSatFlow : ℝ
  /-- The tram stop berth capacity is strictly positive. -/
  stopCapacity_pos : 0 < stopCapacity
  /-- The minimum tramway headway is strictly positive. -/
  minHeadway_pos : 0 < minHeadway
  /-- The road traffic saturation flow rate is strictly positive. -/
  roadSatFlow_pos : 0 < roadSatFlow

/-- The tram stop berth capacity is non-negative. -/
theorem TramStop.stopCapacity_nonneg (p : TramStop) : 0 ≤ p.stopCapacity :=
  le_of_lt p.stopCapacity_pos

/-- The minimum tramway headway at the stop is non-negative. -/
theorem TramStop.minHeadway_nonneg (p : TramStop) : 0 ≤ p.minHeadway :=
  le_of_lt p.minHeadway_pos

/-- The road saturation flow rate through the stop is non-negative. -/
theorem TramStop.roadSatFlow_nonneg (p : TramStop) : 0 ≤ p.roadSatFlow :=
  le_of_lt p.roadSatFlow_pos

/-- A scheduled tram stop event specified by its arrival time at the stop and its non-negative
scheduled dwelling duration. -/
@[ext]
structure ScheduledTram where
  /-- Time at which the tram arrives at the stop. -/
  arrivalTime : ℝ
  /-- Scheduled duration for which the tram dwells at the stop. -/
  dwellDuration : ℝ
  /-- Scheduled dwelling duration is non-negative. -/
  dwellDuration_nonneg : 0 ≤ dwellDuration

/-- Scheduled departure time `arrivalTime + dwellDuration` of a tram from the stop. -/
def ScheduledTram.departureTime (tr : ScheduledTram) : ℝ :=
  tr.arrivalTime + tr.dwellDuration

/-- Unfolding equation for `ScheduledTram.departureTime`. -/
theorem ScheduledTram.departureTime_def (tr : ScheduledTram) :
    tr.departureTime = tr.arrivalTime + tr.dwellDuration :=
  rfl

@[simp, grind =]
theorem ScheduledTram.departureTime_sub_arrivalTime (tr : ScheduledTram) :
    tr.departureTime - tr.arrivalTime = tr.dwellDuration :=
  add_sub_cancel_left tr.arrivalTime tr.dwellDuration

/-- A tram's scheduled departure time is at least its arrival time. -/
theorem ScheduledTram.arrivalTime_le_departureTime (tr : ScheduledTram) :
    tr.arrivalTime ≤ tr.departureTime :=
  le_add_of_nonneg_right tr.dwellDuration_nonneg

/-- A tram with strictly positive dwell duration departs strictly after its arrival time, so its
departure time lies in `Set.Ioc tr.arrivalTime (tr.arrivalTime + tr.dwellDuration)`. -/
theorem ScheduledTram.departureTime_mem_Ioc {tr : ScheduledTram} (hpos : 0 < tr.dwellDuration) :
    tr.departureTime ∈ Set.Ioc tr.arrivalTime (tr.arrivalTime + tr.dwellDuration) :=
  ⟨lt_add_of_pos_right tr.arrivalTime hpos, le_refl _⟩

/-! ### FIFO dwelling profiles and pointwise dwell updates -/

/-- A dwelling or waiting time profile `d : ℝ → ℝ` satisfies the First-In-First-Out (FIFO)
condition if all delays are non-negative and the effective lookup map `t ↦ t - d t` is monotone
non-decreasing. -/
def IsFIFODwell (d : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ d t) ∧ Monotone (fun t ↦ t - d t)

/-- Unfolding equation for `IsFIFODwell`. -/
theorem isFIFODwell_def (d : ℝ → ℝ) :
    IsFIFODwell d = ((∀ t, 0 ≤ d t) ∧ Monotone (fun t ↦ t - d t)) :=
  rfl

@[simp, grind =]
theorem isFIFODwell_iff {d : ℝ → ℝ} :
    IsFIFODwell d ↔ (∀ t, 0 ≤ d t) ∧ Monotone (fun t ↦ t - d t) :=
  Iff.rfl

/-- Every value of a FIFO dwelling profile is non-negative. -/
theorem IsFIFODwell.nonneg {d : ℝ → ℝ} (hd : IsFIFODwell d) (t : ℝ) : 0 ≤ d t :=
  hd.1 t

/-- Under a FIFO dwelling profile, the effective lookup time `t ↦ t - d t` is monotone. -/
theorem IsFIFODwell.monotone_sub {d : ℝ → ℝ} (hd : IsFIFODwell d) :
    Monotone (fun t ↦ t - d t) :=
  hd.2

/-- Under a FIFO dwelling profile, the effective lookup time never exceeds the current time. -/
theorem IsFIFODwell.sub_le_self {d : ℝ → ℝ} (hd : IsFIFODwell d) (t : ℝ) : t - d t ≤ t :=
  _root_.sub_le_self t (hd.nonneg t)

/-- Any non-negative constant delay profile satisfies the FIFO dwelling condition. -/
theorem isFIFODwell_const {c : ℝ} (hc : 0 ≤ c) : IsFIFODwell (fun _ ↦ c) :=
  ⟨fun _ ↦ hc, fun _ _ h ↦ sub_le_sub_right h c⟩

/-- A constant delay profile satisfies `IsFIFODwell` if and only if the constant is
non-negative. -/
theorem isFIFODwell_const_iff {c : ℝ} : IsFIFODwell (fun _ ↦ c) ↔ 0 ≤ c :=
  ⟨fun h ↦ h.1 0, isFIFODwell_const⟩

/-- Pointwise dwelling/waiting time update induced by a tram arriving at time `t` and dwelling for
duration `Δ`: on `Set.Ioc t (t + Δ)` the profile is raised to `max (d t') (t' - t)`, and outside
`Set.Ioc t (t + Δ)` it remains equal to `d t'`. -/
noncomputable def dwellUpdate (d : ℝ → ℝ) (t Δ : ℝ) (t' : ℝ) : ℝ :=
  if t' ∈ Set.Ioc t (t + Δ) then max (d t') (t' - t) else d t'

/-- Unfolding equation for `dwellUpdate`. -/
theorem dwellUpdate_def (d : ℝ → ℝ) (t Δ t' : ℝ) :
    dwellUpdate d t Δ t' = if t' ∈ Set.Ioc t (t + Δ) then max (d t') (t' - t) else d t' :=
  rfl

@[simp, grind =]
theorem dwellUpdate_of_mem_Ioc (d : ℝ → ℝ) {t Δ t' : ℝ} (ht' : t' ∈ Set.Ioc t (t + Δ)) :
    dwellUpdate d t Δ t' = max (d t') (t' - t) :=
  ite_eq_left ht'

@[simp, grind =]
theorem dwellUpdate_of_notMem_Ioc (d : ℝ → ℝ) {t Δ t' : ℝ} (ht' : t' ∉ Set.Ioc t (t + Δ)) :
    dwellUpdate d t Δ t' = d t' :=
  ite_eq_right ht'

@[grind =]
theorem dwellUpdate_self (d : ℝ → ℝ) (t Δ : ℝ) : dwellUpdate d t Δ t = d t := by
  have ht : t ∉ Set.Ioc t (t + Δ) := fun h ↦ lt_irrefl t h.1
  exact dwellUpdate_of_notMem_Ioc d ht

/-- When the dwell duration `Δ` is non-positive, `Set.Ioc t (t + Δ)` is empty and `dwellUpdate`
acts as the identity on profiles. -/
theorem dwellUpdate_of_nonpos (d : ℝ → ℝ) (t : ℝ) {Δ : ℝ} (hΔ : Δ ≤ 0) :
    dwellUpdate d t Δ = d := by
  ext t'
  have ht' : t' ∉ Set.Ioc t (t + Δ) := by
    intro ⟨h1, h2⟩
    linarith
  exact dwellUpdate_of_notMem_Ioc d ht'

/-- Applying `dwellUpdate` never decreases the dwelling or waiting time at any instant. -/
theorem le_dwellUpdate (d : ℝ → ℝ) (t Δ t' : ℝ) : d t' ≤ dwellUpdate d t Δ t' := by
  by_cases ht' : t' ∈ Set.Ioc t (t + Δ)
  · rw [dwellUpdate_of_mem_Ioc d ht']
    exact le_max_left (d t') (t' - t)
  · rw [dwellUpdate_of_notMem_Ioc d ht']

/-- Pointwise monotonicity of `dwellUpdate` with respect to the underlying delay profile. -/
theorem dwellUpdate_mono_left {d₁ d₂ : ℝ → ℝ} (h : ∀ s, d₁ s ≤ d₂ s) (t Δ s : ℝ) :
    dwellUpdate d₁ t Δ s ≤ dwellUpdate d₂ t Δ s := by
  by_cases hs : s ∈ Set.Ioc t (t + Δ)
  · simp only [dwellUpdate_of_mem_Ioc _ hs]
    exact max_le_max_right (s - t) (h s)
  · simp only [dwellUpdate_of_notMem_Ioc _ hs]
    exact h s

/-- On `Set.Ioc t (t + Δ)`, the updated delay `dwellUpdate d t Δ t'` is at least the elapsed dwell
time `t' - t`. -/
theorem sub_le_dwellUpdate_of_mem_Ioc (d : ℝ → ℝ) {t Δ t' : ℝ}
    (ht' : t' ∈ Set.Ioc t (t + Δ)) : t' - t ≤ dwellUpdate d t Δ t' := by
  rw [dwellUpdate_of_mem_Ioc d ht']
  exact le_max_right (d t') (t' - t)

/-- Exact identity for the updated lookup time `t' - dwellUpdate d t Δ t'` on `Set.Ioc t (t + Δ)`:
it clamps the prior lookup time `t' - d t'` from above at the arrival time `t`. -/
theorem sub_dwellUpdate_eq_min_of_mem_Ioc (d : ℝ → ℝ) {t Δ t' : ℝ}
    (ht' : t' ∈ Set.Ioc t (t + Δ)) :
    t' - dwellUpdate d t Δ t' = min (t' - d t') t := by
  rw [dwellUpdate_of_mem_Ioc d ht']
  rcases le_total (d t') (t' - t) with hle | hge
  · rw [max_eq_right hle, min_eq_right (by linarith)]
    linarith
  · rw [max_eq_left hge, min_eq_left (by linarith)]

/-- Dwell blockage upper bound for a single update: throughout `Set.Ioc t (t + Δ)`, the effective
lookup time `t' - dwellUpdate d t Δ t'` cannot exceed the arrival time `t`. -/
theorem sub_dwellUpdate_le (d : ℝ → ℝ) {t Δ t' : ℝ} (ht' : t' ∈ Set.Ioc t (t + Δ)) :
    t' - dwellUpdate d t Δ t' ≤ t := by
  rw [sub_dwellUpdate_eq_min_of_mem_Ioc d ht']
  exact min_le_right (t' - d t') t

/-- Two pointwise dwell updates commute regardless of their arrival times and durations. -/
theorem dwellUpdate_comm (d : ℝ → ℝ) (t₁ Δ₁ t₂ Δ₂ : ℝ) :
    dwellUpdate (dwellUpdate d t₁ Δ₁) t₂ Δ₂ = dwellUpdate (dwellUpdate d t₂ Δ₂) t₁ Δ₁ := by
  ext t'
  by_cases h₁ : t' ∈ Set.Ioc t₁ (t₁ + Δ₁) <;> by_cases h₂ : t' ∈ Set.Ioc t₂ (t₂ + Δ₂)
  · simp only [dwellUpdate_of_mem_Ioc _ h₁, dwellUpdate_of_mem_Ioc _ h₂]
    exact max_right_comm (d t') (t' - t₁) (t' - t₂)
  · simp only [dwellUpdate_of_notMem_Ioc _ h₂, dwellUpdate_of_mem_Ioc _ h₁]
  · simp only [dwellUpdate_of_mem_Ioc _ h₂, dwellUpdate_of_notMem_Ioc _ h₁]
  · simp only [dwellUpdate_of_notMem_Ioc _ h₂, dwellUpdate_of_notMem_Ioc _ h₁]

/-- Repeating the same dwell update is idempotent. -/
@[simp, grind =]
theorem dwellUpdate_idem (d : ℝ → ℝ) (t Δ : ℝ) :
    dwellUpdate (dwellUpdate d t Δ) t Δ = dwellUpdate d t Δ := by
  ext t'
  by_cases ht' : t' ∈ Set.Ioc t (t + Δ)
  · simp only [dwellUpdate_of_mem_Ioc _ ht']
    rw [max_assoc, max_self]
  · simp only [dwellUpdate_of_notMem_Ioc _ ht']

/-- Pointwise dwell updates preserve the FIFO dwelling condition `IsFIFODwell` for arbitrary
arrival time `t` and duration `Δ`. -/
theorem isFIFODwell_dwellUpdate {d : ℝ → ℝ} (hd : IsFIFODwell d) (t Δ : ℝ) :
    IsFIFODwell (dwellUpdate d t Δ) := by
  refine ⟨fun s ↦ le_trans (hd.nonneg s) (le_dwellUpdate d t Δ s), ?_⟩
  intro s₁ s₂ hs
  dsimp only
  by_cases h₁ : s₁ ∈ Set.Ioc t (t + Δ) <;> by_cases h₂ : s₂ ∈ Set.Ioc t (t + Δ)
  · rw [sub_dwellUpdate_eq_min_of_mem_Ioc d h₁, sub_dwellUpdate_eq_min_of_mem_Ioc d h₂]
    exact min_le_min_right t (hd.monotone_sub hs)
  · rw [sub_dwellUpdate_eq_min_of_mem_Ioc d h₁, dwellUpdate_of_notMem_Ioc d h₂]
    exact le_trans (min_le_left (s₁ - d s₁) t) (hd.monotone_sub hs)
  · rw [dwellUpdate_of_notMem_Ioc d h₁, sub_dwellUpdate_eq_min_of_mem_Ioc d h₂]
    have hs₁_le_t : s₁ ≤ t := by
      by_contra hlt
      exact h₁ ⟨lt_of_not_ge hlt, le_trans hs h₂.2⟩
    exact le_min (hd.monotone_sub hs) (le_trans (hd.sub_le_self s₁) hs₁_le_t)
  · rw [dwellUpdate_of_notMem_Ioc d h₁, dwellUpdate_of_notMem_Ioc d h₂]
    exact hd.monotone_sub hs

/-! ### Schedule-folded tram departure dwelling time and road waiting time -/

private theorem foldl_dwellUpdate_cons (d₀ : ℝ → ℝ) (tr : ScheduledTram)
    (sched : List ScheduledTram) :
    (tr :: sched).foldl (fun d s ↦ dwellUpdate d s.arrivalTime s.dwellDuration) d₀ =
      dwellUpdate (sched.foldl (fun d s ↦ dwellUpdate d s.arrivalTime s.dwellDuration) d₀)
        tr.arrivalTime tr.dwellDuration := by
  induction sched generalizing d₀ with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [dwellUpdate_comm]
    exact ih (dwellUpdate d₀ hd.arrivalTime hd.dwellDuration)

private theorem foldl_dwellUpdate_perm (d₀ : ℝ → ℝ) {sched₁ sched₂ : List ScheduledTram}
    (h : sched₁.Perm sched₂) :
    sched₁.foldl (fun d tr ↦ dwellUpdate d tr.arrivalTime tr.dwellDuration) d₀ =
      sched₂.foldl (fun d tr ↦ dwellUpdate d tr.arrivalTime tr.dwellDuration) d₀ := by
  have hrc : RightCommutative
      (fun (d : ℝ → ℝ) (tr : ScheduledTram) ↦ dwellUpdate d tr.arrivalTime tr.dwellDuration) :=
    ⟨fun d tr₁ tr₂ ↦ dwellUpdate_comm d tr₁.arrivalTime tr₁.dwellDuration
      tr₂.arrivalTime tr₂.dwellDuration⟩
  exact h.foldl_eq d₀

/-- Cumulative departure dwelling-time profile `t̄_d^[t]` at a tram stop with parameters `p` under
schedule `sched`, initialized to the minimum headway `p.minHeadway` and updated across `sched` via
`dwellUpdate`. -/
noncomputable def tramDepartureDwell (p : TramStop) (sched : List ScheduledTram) : ℝ → ℝ :=
  sched.foldl (fun d tr ↦ dwellUpdate d tr.arrivalTime tr.dwellDuration) (fun _ ↦ p.minHeadway)

/-- Unfolding equation for `tramDepartureDwell`. -/
theorem tramDepartureDwell_def (p : TramStop) (sched : List ScheduledTram) :
    tramDepartureDwell p sched =
      sched.foldl (fun d tr ↦ dwellUpdate d tr.arrivalTime tr.dwellDuration)
        (fun _ ↦ p.minHeadway) :=
  rfl

@[simp, grind =]
theorem tramDepartureDwell_nil (p : TramStop) (t : ℝ) :
    tramDepartureDwell p [] t = p.minHeadway :=
  rfl

@[simp, grind =]
theorem tramDepartureDwell_cons (p : TramStop) (tr : ScheduledTram)
    (sched : List ScheduledTram) :
    tramDepartureDwell p (tr :: sched) =
      dwellUpdate (tramDepartureDwell p sched) tr.arrivalTime tr.dwellDuration :=
  foldl_dwellUpdate_cons (fun _ ↦ p.minHeadway) tr sched

/-- Appending schedules composes `tramDepartureDwell` sequentially via `foldl`. -/
theorem tramDepartureDwell_append (p : TramStop) (sched₁ sched₂ : List ScheduledTram) :
    tramDepartureDwell p (sched₁ ++ sched₂) =
      sched₂.foldl (fun d tr ↦ dwellUpdate d tr.arrivalTime tr.dwellDuration)
        (tramDepartureDwell p sched₁) :=
  List.foldl_append

/-- Road traffic waiting-time profile `t̄_d^[r]` at an unprotected tram stop under schedule
`sched`, initialized to `0` and updated across `sched` via `dwellUpdate`. -/
noncomputable def roadWaitingTime (sched : List ScheduledTram) : ℝ → ℝ :=
  sched.foldl (fun d tr ↦ dwellUpdate d tr.arrivalTime tr.dwellDuration) (fun _ ↦ 0)

/-- Unfolding equation for `roadWaitingTime`. -/
theorem roadWaitingTime_def (sched : List ScheduledTram) :
    roadWaitingTime sched =
      sched.foldl (fun d tr ↦ dwellUpdate d tr.arrivalTime tr.dwellDuration) (fun _ ↦ 0) :=
  rfl

@[simp, grind =]
theorem roadWaitingTime_nil (t : ℝ) : roadWaitingTime [] t = 0 :=
  rfl

@[simp, grind =]
theorem roadWaitingTime_cons (tr : ScheduledTram) (sched : List ScheduledTram) :
    roadWaitingTime (tr :: sched) =
      dwellUpdate (roadWaitingTime sched) tr.arrivalTime tr.dwellDuration :=
  foldl_dwellUpdate_cons (fun _ ↦ 0) tr sched

/-- Appending schedules composes `roadWaitingTime` sequentially via `foldl`. -/
theorem roadWaitingTime_append (sched₁ sched₂ : List ScheduledTram) :
    roadWaitingTime (sched₁ ++ sched₂) =
      sched₂.foldl (fun d tr ↦ dwellUpdate d tr.arrivalTime tr.dwellDuration)
        (roadWaitingTime sched₁) :=
  List.foldl_append

/-- Schedule-order invariance for tram departure dwelling time: permuting `sched` leaves
`tramDepartureDwell p sched` unchanged. -/
theorem tramDepartureDwell_perm (p : TramStop) {sched₁ sched₂ : List ScheduledTram}
    (h : sched₁.Perm sched₂) :
    tramDepartureDwell p sched₁ = tramDepartureDwell p sched₂ :=
  foldl_dwellUpdate_perm (fun _ ↦ p.minHeadway) h

/-- Schedule-order invariance for road waiting time: permuting `sched` leaves
`roadWaitingTime sched` unchanged. -/
theorem roadWaitingTime_perm {sched₁ sched₂ : List ScheduledTram} (h : sched₁.Perm sched₂) :
    roadWaitingTime sched₁ = roadWaitingTime sched₂ :=
  foldl_dwellUpdate_perm (fun _ ↦ 0) h

/-- Exact algebraic relation between the tram departure dwelling time and road waiting time under
the same schedule: `tramDepartureDwell` is the pointwise maximum of `p.minHeadway` and
`roadWaitingTime`. -/
theorem tramDepartureDwell_eq_max_roadWaitingTime (p : TramStop)
    (sched : List ScheduledTram) (t : ℝ) :
    tramDepartureDwell p sched t = max p.minHeadway (roadWaitingTime sched t) := by
  induction sched with
  | nil =>
    simp only [tramDepartureDwell_nil, roadWaitingTime_nil]
    exact (max_eq_left p.minHeadway_nonneg).symm
  | cons tr tl ih =>
    simp only [tramDepartureDwell_cons, roadWaitingTime_cons]
    by_cases ht : t ∈ Set.Ioc tr.arrivalTime (tr.arrivalTime + tr.dwellDuration)
    · simp only [dwellUpdate_of_mem_Ioc _ ht, ih]
      exact max_assoc p.minHeadway (roadWaitingTime tl t) (t - tr.arrivalTime)
    · simp only [dwellUpdate_of_notMem_Ioc _ ht, ih]

/-- For every tram schedule, `tramDepartureDwell p sched` satisfies the FIFO condition
`IsFIFODwell`. -/
theorem isFIFODwell_tramDepartureDwell (p : TramStop) (sched : List ScheduledTram) :
    IsFIFODwell (tramDepartureDwell p sched) := by
  induction sched with
  | nil => exact isFIFODwell_const p.minHeadway_nonneg
  | cons tr tl ih =>
    rw [tramDepartureDwell_cons]
    exact isFIFODwell_dwellUpdate ih tr.arrivalTime tr.dwellDuration

/-- For every tram schedule, `roadWaitingTime sched` satisfies the FIFO condition
`IsFIFODwell`. -/
theorem isFIFODwell_roadWaitingTime (sched : List ScheduledTram) :
    IsFIFODwell (roadWaitingTime sched) := by
  induction sched with
  | nil => exact isFIFODwell_const le_rfl
  | cons tr tl ih =>
    rw [roadWaitingTime_cons]
    exact isFIFODwell_dwellUpdate ih tr.arrivalTime tr.dwellDuration

/-- The tram departure dwelling time is always at least the minimum headway `p.minHeadway`. -/
theorem minHeadway_le_tramDepartureDwell (p : TramStop) (sched : List ScheduledTram)
    (t : ℝ) : p.minHeadway ≤ tramDepartureDwell p sched t := by
  rw [tramDepartureDwell_eq_max_roadWaitingTime]
  exact le_max_left p.minHeadway (roadWaitingTime sched t)

/-- The tram departure dwelling time is strictly positive at every instant, ensuring a strictly
causal lookback `t - tramDepartureDwell p sched t < t`. -/
theorem tramDepartureDwell_strict_lookback (p : TramStop) (sched : List ScheduledTram)
    (t : ℝ) : t - tramDepartureDwell p sched t < t :=
  sub_lt_self t (lt_of_lt_of_le p.minHeadway_pos (minHeadway_le_tramDepartureDwell p sched t))

/-- Road waiting time is non-negative at every instant. -/
theorem roadWaitingTime_nonneg (sched : List ScheduledTram) (t : ℝ) :
    0 ≤ roadWaitingTime sched t :=
  (isFIFODwell_roadWaitingTime sched).nonneg t

/-- For a single scheduled tram whose dwell duration is at least `p.minHeadway`, the departure
dwelling time evaluated at `tr.departureTime` equals `tr.dwellDuration`. -/
@[simp, grind =]
theorem tramDepartureDwell_singleton_departureTime (p : TramStop) {tr : ScheduledTram}
    (h : p.minHeadway ≤ tr.dwellDuration) :
    tramDepartureDwell p [tr] tr.departureTime = tr.dwellDuration := by
  have hpos : 0 < tr.dwellDuration := lt_of_lt_of_le p.minHeadway_pos h
  rw [tramDepartureDwell_cons, dwellUpdate_of_mem_Ioc _ (tr.departureTime_mem_Ioc hpos),
    tramDepartureDwell_nil, tr.departureTime_sub_arrivalTime]
  exact max_eq_right h

/-- For a single scheduled tram, the road waiting time evaluated at `tr.departureTime` equals
`tr.dwellDuration`. -/
@[simp, grind =]
theorem roadWaitingTime_singleton_departureTime (tr : ScheduledTram) :
    roadWaitingTime [tr] tr.departureTime = tr.dwellDuration := by
  rcases eq_or_lt_of_le tr.dwellDuration_nonneg with hzero | hpos
  · have hnot : tr.departureTime ∉ Set.Ioc tr.arrivalTime (tr.arrivalTime + tr.dwellDuration) := by
      rw [ScheduledTram.departureTime_def, ← hzero]
      intro ⟨h1, h2⟩
      linarith
    rw [roadWaitingTime_cons, dwellUpdate_of_notMem_Ioc _ hnot, roadWaitingTime_nil, ← hzero]
  · rw [roadWaitingTime_cons, dwellUpdate_of_mem_Ioc _ (tr.departureTime_mem_Ioc hpos),
      roadWaitingTime_nil, tr.departureTime_sub_arrivalTime]
    exact max_eq_right tr.dwellDuration_nonneg

/-- Schedule-wide tram dwell blockage bound: for any `tr ∈ sched` and any time
`t' ∈ Set.Ioc tr.arrivalTime (tr.arrivalTime + tr.dwellDuration)`, the effective tram lookup time
`t' - tramDepartureDwell p sched t'` is at most `tr.arrivalTime`. -/
theorem sub_tramDepartureDwell_le_arrivalTime (p : TramStop) {sched : List ScheduledTram}
    {tr : ScheduledTram} (htr : tr ∈ sched) {t' : ℝ}
    (ht' : t' ∈ Set.Ioc tr.arrivalTime (tr.arrivalTime + tr.dwellDuration)) :
    t' - tramDepartureDwell p sched t' ≤ tr.arrivalTime := by
  induction sched with
  | nil => cases htr
  | cons hd tl ih =>
    rw [tramDepartureDwell_cons]
    rcases List.mem_cons.mp htr with rfl | hmem
    · exact sub_dwellUpdate_le (tramDepartureDwell p tl) ht'
    · have hprev : t' - tramDepartureDwell p tl t' ≤ tr.arrivalTime := ih hmem
      have hinc := le_dwellUpdate (tramDepartureDwell p tl) hd.arrivalTime hd.dwellDuration t'
      linarith

/-- Schedule-wide road waiting blockage bound: for any `tr ∈ sched` and any time
`t' ∈ Set.Ioc tr.arrivalTime (tr.arrivalTime + tr.dwellDuration)`, the effective road lookup time
`t' - roadWaitingTime sched t'` is at most `tr.arrivalTime`. -/
theorem sub_roadWaitingTime_le_arrivalTime {sched : List ScheduledTram} {tr : ScheduledTram}
    (htr : tr ∈ sched) {t' : ℝ}
    (ht' : t' ∈ Set.Ioc tr.arrivalTime (tr.arrivalTime + tr.dwellDuration)) :
    t' - roadWaitingTime sched t' ≤ tr.arrivalTime := by
  induction sched with
  | nil => cases htr
  | cons hd tl ih =>
    rw [roadWaitingTime_cons]
    rcases List.mem_cons.mp htr with rfl | hmem
    · exact sub_dwellUpdate_le (roadWaitingTime tl) ht'
    · have hprev : t' - roadWaitingTime tl t' ≤ tr.arrivalTime := ih hmem
      have hinc := le_dwellUpdate (roadWaitingTime tl) hd.arrivalTime hd.dwellDuration t'
      linarith

/-- Exact road waiting time during a tram's dwell when road traffic is clear upon its arrival:
if `tr ∈ sched` and `roadWaitingTime sched tr.arrivalTime = 0`, then throughout
`Set.Ioc tr.arrivalTime (tr.arrivalTime + tr.dwellDuration)` the road waiting time equals the
elapsed dwell `t' - tr.arrivalTime` (even if subsequent trams also arrive during the dwell). -/
theorem roadWaitingTime_eq_sub_of_mem_Ioc {sched : List ScheduledTram} {tr : ScheduledTram}
    (htr : tr ∈ sched) (hclear : roadWaitingTime sched tr.arrivalTime = 0) {t' : ℝ}
    (ht' : t' ∈ Set.Ioc tr.arrivalTime (tr.arrivalTime + tr.dwellDuration)) :
    roadWaitingTime sched t' = t' - tr.arrivalTime := by
  have hle : t' - roadWaitingTime sched t' ≤ tr.arrivalTime :=
    sub_roadWaitingTime_le_arrivalTime htr ht'
  have hge : tr.arrivalTime - roadWaitingTime sched tr.arrivalTime ≤
      t' - roadWaitingTime sched t' :=
    (isFIFODwell_roadWaitingTime sched).monotone_sub (le_of_lt ht'.1)
  linarith

/-! ### Tramway stop sending/receiving flows and link-node boundary transfers -/

/-- Cumulative tramway sending flow of a tram stop node with parameters `p`, departure
dwelling-time profile `dBar`, incoming-link cumulative outflow `inLinkOutflow`, and outgoing-link
cumulative inflow `outLinkInflow` at time `t`. -/
noncomputable def tramStopSendingFlow (p : TramStop) (dBar : ℝ → ℝ)
    (inLinkOutflow outLinkInflow : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t - dBar t < 0 then 0
  else min (inLinkOutflow (t - dBar t)) (outLinkInflow (t - p.minHeadway) + 1)

/-- Unfolding equation for `tramStopSendingFlow`. -/
theorem tramStopSendingFlow_def (p : TramStop) (dBar inLinkOutflow outLinkInflow : ℝ → ℝ)
    (t : ℝ) :
    tramStopSendingFlow p dBar inLinkOutflow outLinkInflow t =
      if t - dBar t < 0 then 0
      else min (inLinkOutflow (t - dBar t)) (outLinkInflow (t - p.minHeadway) + 1) :=
  rfl

@[simp, grind =]
theorem tramStopSendingFlow_of_sub_neg (p : TramStop)
    (dBar inLinkOutflow outLinkInflow : ℝ → ℝ) {t : ℝ} (h : t - dBar t < 0) :
    tramStopSendingFlow p dBar inLinkOutflow outLinkInflow t = 0 :=
  ite_eq_left h

@[simp, grind =]
theorem tramStopSendingFlow_of_sub_nonneg (p : TramStop)
    (dBar inLinkOutflow outLinkInflow : ℝ → ℝ) {t : ℝ} (h : 0 ≤ t - dBar t) :
    tramStopSendingFlow p dBar inLinkOutflow outLinkInflow t =
      min (inLinkOutflow (t - dBar t)) (outLinkInflow (t - p.minHeadway) + 1) :=
  ite_eq_right (not_lt.mpr h)

/-- Cumulative tramway receiving flow of a tram stop node with parameters `p`, incoming-link
cumulative outflow `inLinkOutflow`, and outgoing-link cumulative inflow `outLinkInflow` at time
`t`. -/
noncomputable def tramStopReceivingFlow (p : TramStop)
    (inLinkOutflow outLinkInflow : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t - p.minHeadway < 0 then p.stopCapacity
  else min (outLinkInflow (t - p.minHeadway) + p.stopCapacity)
    (inLinkOutflow (t - p.minHeadway) + 1)

/-- Unfolding equation for `tramStopReceivingFlow`. -/
theorem tramStopReceivingFlow_def (p : TramStop) (inLinkOutflow outLinkInflow : ℝ → ℝ)
    (t : ℝ) :
    tramStopReceivingFlow p inLinkOutflow outLinkInflow t =
      if t - p.minHeadway < 0 then p.stopCapacity
      else min (outLinkInflow (t - p.minHeadway) + p.stopCapacity)
        (inLinkOutflow (t - p.minHeadway) + 1) :=
  rfl

@[simp, grind =]
theorem tramStopReceivingFlow_of_sub_neg (p : TramStop)
    (inLinkOutflow outLinkInflow : ℝ → ℝ) {t : ℝ} (h : t - p.minHeadway < 0) :
    tramStopReceivingFlow p inLinkOutflow outLinkInflow t = p.stopCapacity :=
  ite_eq_left h

@[simp, grind =]
theorem tramStopReceivingFlow_of_sub_nonneg (p : TramStop)
    (inLinkOutflow outLinkInflow : ℝ → ℝ) {t : ℝ} (h : 0 ≤ t - p.minHeadway) :
    tramStopReceivingFlow p inLinkOutflow outLinkInflow t =
      min (outLinkInflow (t - p.minHeadway) + p.stopCapacity)
        (inLinkOutflow (t - p.minHeadway) + 1) :=
  ite_eq_right (not_lt.mpr h)

/-- Cumulative tramway outflow from the incoming link into the tram stop node, constrained by the
incoming-link sending flow `inLinkSend` and the stop receiving flow. -/
noncomputable def stopTramInLinkOutflow (p : TramStop)
    (inLinkSend inLinkOutflow outLinkInflow : ℝ → ℝ) (t : ℝ) : ℝ :=
  min (inLinkSend t) (tramStopReceivingFlow p inLinkOutflow outLinkInflow t)

/-- Unfolding equation for `stopTramInLinkOutflow`. -/
theorem stopTramInLinkOutflow_def (p : TramStop)
    (inLinkSend inLinkOutflow outLinkInflow : ℝ → ℝ) (t : ℝ) :
    stopTramInLinkOutflow p inLinkSend inLinkOutflow outLinkInflow t =
      min (inLinkSend t) (tramStopReceivingFlow p inLinkOutflow outLinkInflow t) :=
  rfl

/-- Cumulative tramway inflow into the outgoing link from the tram stop node, constrained by the
outgoing-link receiving flow `outLinkRecv` and the stop sending flow. -/
noncomputable def stopTramOutLinkInflow (p : TramStop) (dBar : ℝ → ℝ)
    (outLinkRecv inLinkOutflow outLinkInflow : ℝ → ℝ) (t : ℝ) : ℝ :=
  min (outLinkRecv t) (tramStopSendingFlow p dBar inLinkOutflow outLinkInflow t)

/-- Unfolding equation for `stopTramOutLinkInflow`. -/
theorem stopTramOutLinkInflow_def (p : TramStop) (dBar : ℝ → ℝ)
    (outLinkRecv inLinkOutflow outLinkInflow : ℝ → ℝ) (t : ℝ) :
    stopTramOutLinkInflow p dBar outLinkRecv inLinkOutflow outLinkInflow t =
      min (outLinkRecv t) (tramStopSendingFlow p dBar inLinkOutflow outLinkInflow t) :=
  rfl

/-- Cumulative road traffic transfer across an unprotected tram stop node (equal to both the
incoming-link road outflow and outgoing-link road inflow, since road traffic cannot be stored at
the stop), given road waiting-time profile `dRoad`, incoming-link road sending flow `roadSend`,
outgoing-link road receiving flow `roadRecv`, and incoming-link road outflow history
`roadOutflow`. -/
noncomputable def stopRoadTransfer (p : TramStop) (dRoad : ℝ → ℝ)
    (roadSend roadRecv roadOutflow : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t - dRoad t < 0 then 0
  else min (min (roadSend (t - dRoad t)) (roadRecv (t - dRoad t)))
    (roadOutflow (t - dRoad t) + p.roadSatFlow * dRoad t)

/-- Unfolding equation for `stopRoadTransfer`. -/
theorem stopRoadTransfer_def (p : TramStop) (dRoad : ℝ → ℝ)
    (roadSend roadRecv roadOutflow : ℝ → ℝ) (t : ℝ) :
    stopRoadTransfer p dRoad roadSend roadRecv roadOutflow t =
      if t - dRoad t < 0 then 0
      else min (min (roadSend (t - dRoad t)) (roadRecv (t - dRoad t)))
        (roadOutflow (t - dRoad t) + p.roadSatFlow * dRoad t) :=
  rfl

@[simp, grind =]
theorem stopRoadTransfer_of_sub_neg (p : TramStop) (dRoad : ℝ → ℝ)
    (roadSend roadRecv roadOutflow : ℝ → ℝ) {t : ℝ} (h : t - dRoad t < 0) :
    stopRoadTransfer p dRoad roadSend roadRecv roadOutflow t = 0 :=
  ite_eq_left h

@[simp, grind =]
theorem stopRoadTransfer_of_sub_nonneg (p : TramStop) (dRoad : ℝ → ℝ)
    (roadSend roadRecv roadOutflow : ℝ → ℝ) {t : ℝ} (h : 0 ≤ t - dRoad t) :
    stopRoadTransfer p dRoad roadSend roadRecv roadOutflow t =
      min (min (roadSend (t - dRoad t)) (roadRecv (t - dRoad t)))
        (roadOutflow (t - dRoad t) + p.roadSatFlow * dRoad t) :=
  ite_eq_right (not_lt.mpr h)

/-! ### Dwelling-induced road traffic blockage theorems -/

/-- General pre-dwell ceiling on road cumulative transfer during any scheduled tram's dwell:
for any `tr ∈ sched` (including schedules with overlapping trams) and any time
`t' ∈ Set.Ioc tr.arrivalTime (tr.arrivalTime + tr.dwellDuration)`, if `roadSend` and `roadRecv`
are monotone and non-negative at `tr.arrivalTime`, then `stopRoadTransfer` at `t'` cannot exceed
`min (roadSend tr.arrivalTime) (roadRecv tr.arrivalTime)`. -/
theorem stopRoadTransfer_le_preDwell (p : TramStop) {sched : List ScheduledTram}
    {tr : ScheduledTram} (htr : tr ∈ sched)
    {roadSend roadRecv roadOutflow : ℝ → ℝ}
    (hSend : Monotone roadSend) (hRecv : Monotone roadRecv)
    (hSend0 : 0 ≤ roadSend tr.arrivalTime) (hRecv0 : 0 ≤ roadRecv tr.arrivalTime)
    {t' : ℝ} (ht' : t' ∈ Set.Ioc tr.arrivalTime (tr.arrivalTime + tr.dwellDuration)) :
    stopRoadTransfer p (roadWaitingTime sched) roadSend roadRecv roadOutflow t' ≤
      min (roadSend tr.arrivalTime) (roadRecv tr.arrivalTime) := by
  by_cases hneg : t' - roadWaitingTime sched t' < 0
  · rw [stopRoadTransfer_of_sub_neg p _ _ _ _ hneg]
    exact le_min hSend0 hRecv0
  · rw [stopRoadTransfer_of_sub_nonneg p _ _ _ _ (not_lt.mp hneg)]
    have htau : t' - roadWaitingTime sched t' ≤ tr.arrivalTime :=
      sub_roadWaitingTime_le_arrivalTime htr ht'
    exact le_trans (min_le_left _ _) (min_le_min (hSend htau) (hRecv htau))

/-- Exact freezing of road traffic transfer throughout a tram's dwell interval: if `tr ∈ sched`
arrives when road traffic is unblocked (`roadWaitingTime sched tr.arrivalTime = 0`) and the
incoming-link road outflow at `tr.arrivalTime` meets the unobstructed demand-supply minimum
`min (roadSend tr.arrivalTime) (roadRecv tr.arrivalTime) ≤ roadOutflow tr.arrivalTime`, then for
every `t' ∈ Set.Ioc tr.arrivalTime (tr.arrivalTime + tr.dwellDuration)` the road cumulative
transfer equals its arrival-time value `stopRoadTransfer ... tr.arrivalTime`. -/
theorem stopRoadTransfer_frozen_during_dwell (p : TramStop) {sched : List ScheduledTram}
    {tr : ScheduledTram} (htr : tr ∈ sched)
    (hclear : roadWaitingTime sched tr.arrivalTime = 0)
    {roadSend roadRecv roadOutflow : ℝ → ℝ}
    (hnode : min (roadSend tr.arrivalTime) (roadRecv tr.arrivalTime) ≤
      roadOutflow tr.arrivalTime)
    {t' : ℝ} (ht' : t' ∈ Set.Ioc tr.arrivalTime (tr.arrivalTime + tr.dwellDuration)) :
    stopRoadTransfer p (roadWaitingTime sched) roadSend roadRecv roadOutflow t' =
      stopRoadTransfer p (roadWaitingTime sched) roadSend roadRecv roadOutflow tr.arrivalTime := by
  have hd_eq : roadWaitingTime sched t' = t' - tr.arrivalTime :=
    roadWaitingTime_eq_sub_of_mem_Ioc htr hclear ht'
  have htau : t' - roadWaitingTime sched t' = tr.arrivalTime := by linarith
  have htau0 : tr.arrivalTime - roadWaitingTime sched tr.arrivalTime = tr.arrivalTime := by
    linarith
  rcases lt_or_ge tr.arrivalTime 0 with hneg | hnonneg
  · rw [stopRoadTransfer_of_sub_neg p _ _ _ _ (htau.trans_lt hneg),
      stopRoadTransfer_of_sub_neg p _ _ _ _ (htau0.trans_lt hneg)]
  · rw [stopRoadTransfer_of_sub_nonneg p _ _ _ _ (htau.symm ▸ hnonneg),
      stopRoadTransfer_of_sub_nonneg p _ _ _ _ (htau0.symm ▸ hnonneg), htau, htau0, hd_eq, hclear,
      mul_zero, add_zero]
    have hpos : 0 < p.roadSatFlow * (t' - tr.arrivalTime) :=
      mul_pos p.roadSatFlow_pos (sub_pos.mpr ht'.1)
    have hlt : min (roadSend tr.arrivalTime) (roadRecv tr.arrivalTime) ≤
        roadOutflow tr.arrivalTime + p.roadSatFlow * (t' - tr.arrivalTime) := by linarith
    rw [min_eq_left hlt, min_eq_left hnode]

/-! ### Queue capacity, headway bounds, and cumulative flow monotonicity -/

/-- Lagged stop berth capacity bound: whenever `0 ≤ outLinkInflow (t - p.minHeadway)`, the
cumulative tramway incoming-link outflow at `t` exceeds the outgoing-link inflow at
`t - p.minHeadway` by at most `p.stopCapacity`. -/
theorem stopTramInLinkOutflow_sub_le_capacity (p : TramStop)
    (inLinkSend inLinkOutflow outLinkInflow : ℝ → ℝ) {t : ℝ}
    (hOut0 : 0 ≤ outLinkInflow (t - p.minHeadway)) :
    stopTramInLinkOutflow p inLinkSend inLinkOutflow outLinkInflow t -
      outLinkInflow (t - p.minHeadway) ≤ p.stopCapacity := by
  have hrecv : stopTramInLinkOutflow p inLinkSend inLinkOutflow outLinkInflow t ≤
      tramStopReceivingFlow p inLinkOutflow outLinkInflow t :=
    min_le_right _ _
  by_cases hneg : t - p.minHeadway < 0
  · rw [tramStopReceivingFlow_of_sub_neg p _ _ hneg] at hrecv
    linarith
  · rw [tramStopReceivingFlow_of_sub_nonneg p _ _ (not_lt.mp hneg)] at hrecv
    have hcap : min (outLinkInflow (t - p.minHeadway) + p.stopCapacity)
        (inLinkOutflow (t - p.minHeadway) + 1) ≤
        outLinkInflow (t - p.minHeadway) + p.stopCapacity :=
      min_le_left _ _
    linarith

/-- Instantaneous stop queue capacity bound: if `outLinkInflow` is monotone and non-negative at
`t`, the number of trams currently occupying the stop `N_i^[t](L_i, t) - N_j^[t](0, t)` is at most
`p.stopCapacity`. -/
theorem stopTramInLinkOutflow_queue_le_capacity (p : TramStop)
    (inLinkSend inLinkOutflow outLinkInflow : ℝ → ℝ)
    (hOut : Monotone outLinkInflow) {t : ℝ} (hOut0 : 0 ≤ outLinkInflow t) :
    stopTramInLinkOutflow p inLinkSend inLinkOutflow outLinkInflow t - outLinkInflow t ≤
      p.stopCapacity := by
  have hrecv : stopTramInLinkOutflow p inLinkSend inLinkOutflow outLinkInflow t ≤
      tramStopReceivingFlow p inLinkOutflow outLinkInflow t :=
    min_le_right _ _
  by_cases hneg : t - p.minHeadway < 0
  · rw [tramStopReceivingFlow_of_sub_neg p _ _ hneg] at hrecv
    linarith
  · rw [tramStopReceivingFlow_of_sub_nonneg p _ _ (not_lt.mp hneg)] at hrecv
    have hcap : min (outLinkInflow (t - p.minHeadway) + p.stopCapacity)
        (inLinkOutflow (t - p.minHeadway) + 1) ≤
        outLinkInflow (t - p.minHeadway) + p.stopCapacity :=
      min_le_left _ _
    have hlag : outLinkInflow (t - p.minHeadway) ≤ outLinkInflow t :=
      hOut (sub_le_self t p.minHeadway_nonneg)
    linarith

/-- Entry headway bound at the stop: for `p.minHeadway ≤ t`, at most one tram can enter the stop
over any window `[t - p.minHeadway, t]` of length `p.minHeadway`. -/
theorem stopTramInLinkOutflow_sub_inLinkOutflow_le_one (p : TramStop)
    (inLinkSend inLinkOutflow outLinkInflow : ℝ → ℝ) {t : ℝ} (ht : p.minHeadway ≤ t) :
    stopTramInLinkOutflow p inLinkSend inLinkOutflow outLinkInflow t -
      inLinkOutflow (t - p.minHeadway) ≤ 1 := by
  have hrecv : stopTramInLinkOutflow p inLinkSend inLinkOutflow outLinkInflow t ≤
      tramStopReceivingFlow p inLinkOutflow outLinkInflow t :=
    min_le_right _ _
  rw [tramStopReceivingFlow_of_sub_nonneg p _ _ (sub_nonneg.mpr ht)] at hrecv
  have hone : min (outLinkInflow (t - p.minHeadway) + p.stopCapacity)
      (inLinkOutflow (t - p.minHeadway) + 1) ≤ inLinkOutflow (t - p.minHeadway) + 1 :=
    min_le_right _ _
  linarith

/-- Departure headway bound: whenever `0 ≤ outLinkInflow (t - p.minHeadway)`, the cumulative
tramway outgoing-link inflow at `t` exceeds `outLinkInflow (t - p.minHeadway)` by at most `1`
(at most one tram departs per minimum headway `p.minHeadway`). -/
theorem stopTramOutLinkInflow_sub_le_one (p : TramStop) (dBar : ℝ → ℝ)
    (outLinkRecv inLinkOutflow outLinkInflow : ℝ → ℝ) {t : ℝ}
    (hOut0 : 0 ≤ outLinkInflow (t - p.minHeadway)) :
    stopTramOutLinkInflow p dBar outLinkRecv inLinkOutflow outLinkInflow t -
      outLinkInflow (t - p.minHeadway) ≤ 1 := by
  have hsend : stopTramOutLinkInflow p dBar outLinkRecv inLinkOutflow outLinkInflow t ≤
      tramStopSendingFlow p dBar inLinkOutflow outLinkInflow t :=
    min_le_right _ _
  by_cases hneg : t - dBar t < 0
  · rw [tramStopSendingFlow_of_sub_neg p _ _ _ hneg] at hsend
    linarith
  · rw [tramStopSendingFlow_of_sub_nonneg p _ _ _ (not_lt.mp hneg)] at hsend
    have hone : min (inLinkOutflow (t - dBar t)) (outLinkInflow (t - p.minHeadway) + 1) ≤
        outLinkInflow (t - p.minHeadway) + 1 :=
      min_le_right _ _
    linarith

/-- Causal dwelling conservation bound: whenever `0 ≤ inLinkOutflow (t - dBar t)`, cumulative
tramway departures into the outgoing link at `t` cannot exceed cumulative arrivals into the stop at
the effective departure-lookup time `t - dBar t`. -/
theorem stopTramOutLinkInflow_le_inLinkOutflow (p : TramStop) (dBar : ℝ → ℝ)
    (outLinkRecv inLinkOutflow outLinkInflow : ℝ → ℝ) {t : ℝ}
    (hIn0 : 0 ≤ inLinkOutflow (t - dBar t)) :
    stopTramOutLinkInflow p dBar outLinkRecv inLinkOutflow outLinkInflow t ≤
      inLinkOutflow (t - dBar t) := by
  have hsend : stopTramOutLinkInflow p dBar outLinkRecv inLinkOutflow outLinkInflow t ≤
      tramStopSendingFlow p dBar inLinkOutflow outLinkInflow t :=
    min_le_right _ _
  by_cases hneg : t - dBar t < 0
  · rw [tramStopSendingFlow_of_sub_neg p _ _ _ hneg] at hsend
    exact le_trans hsend hIn0
  · rw [tramStopSendingFlow_of_sub_nonneg p _ _ _ (not_lt.mp hneg)] at hsend
    exact le_trans hsend (min_le_left _ _)

/-- On `Set.Ici p.minHeadway`, the stop receiving flow is monotone for any monotone cumulative
flow histories `inLinkOutflow` and `outLinkInflow`. -/
theorem tramStopReceivingFlow_monoOn_Ici (p : TramStop)
    {inLinkOutflow outLinkInflow : ℝ → ℝ}
    (hIn : Monotone inLinkOutflow) (hOut : Monotone outLinkInflow) :
    MonotoneOn (tramStopReceivingFlow p inLinkOutflow outLinkInflow) (Set.Ici p.minHeadway) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [tramStopReceivingFlow_of_sub_nonneg p _ _ (sub_nonneg.mpr ht₁),
    tramStopReceivingFlow_of_sub_nonneg p _ _ (sub_nonneg.mpr ht₂)]
  have hlag : t₁ - p.minHeadway ≤ t₂ - p.minHeadway := sub_le_sub_right hle p.minHeadway
  exact min_le_min (by linarith [hOut hlag]) (by linarith [hIn hlag])

/-- Global monotonicity of `tramStopReceivingFlow` when `p.stopCapacity ≤ inLinkOutflow 0 + 1` and
`0 ≤ outLinkInflow 0`. -/
theorem tramStopReceivingFlow_mono (p : TramStop)
    {inLinkOutflow outLinkInflow : ℝ → ℝ}
    (hIn : Monotone inLinkOutflow) (hOut : Monotone outLinkInflow)
    (hOut0 : 0 ≤ outLinkInflow 0) (hCap : p.stopCapacity ≤ inLinkOutflow 0 + 1) :
    Monotone (tramStopReceivingFlow p inLinkOutflow outLinkInflow) := by
  intro t₁ t₂ hle
  by_cases h₁ : t₁ - p.minHeadway < 0 <;> by_cases h₂ : t₂ - p.minHeadway < 0
  · rw [tramStopReceivingFlow_of_sub_neg p _ _ h₁, tramStopReceivingFlow_of_sub_neg p _ _ h₂]
  · rw [tramStopReceivingFlow_of_sub_neg p _ _ h₁,
      tramStopReceivingFlow_of_sub_nonneg p _ _ (not_lt.mp h₂)]
    have h0 : 0 ≤ t₂ - p.minHeadway := not_lt.mp h₂
    have hOut_ge : 0 ≤ outLinkInflow (t₂ - p.minHeadway) := le_trans hOut0 (hOut h0)
    have hIn_ge : inLinkOutflow 0 ≤ inLinkOutflow (t₂ - p.minHeadway) := hIn h0
    exact le_min (by linarith) (by linarith)
  · exfalso
    linarith
  · exact tramStopReceivingFlow_monoOn_Ici p hIn hOut
      (sub_nonneg.mp (not_lt.mp h₁)) (sub_nonneg.mp (not_lt.mp h₂)) hle

/-- On `Set.Ici p.minHeadway`, the incoming-link tram cumulative outflow into the stop is monotone
for any monotone `inLinkSend`, `inLinkOutflow`, and `outLinkInflow` (regardless of berth
capacity). -/
theorem stopTramInLinkOutflow_monoOn_Ici (p : TramStop)
    {inLinkSend inLinkOutflow outLinkInflow : ℝ → ℝ}
    (hSend : Monotone inLinkSend) (hIn : Monotone inLinkOutflow)
    (hOut : Monotone outLinkInflow) :
    MonotoneOn (stopTramInLinkOutflow p inLinkSend inLinkOutflow outLinkInflow)
      (Set.Ici p.minHeadway) := by
  intro t₁ ht₁ t₂ ht₂ hle
  exact min_le_min (hSend hle) (tramStopReceivingFlow_monoOn_Ici p hIn hOut ht₁ ht₂ hle)

/-- Global monotonicity of `stopTramInLinkOutflow` across all times under monotone flow histories,
`0 ≤ outLinkInflow 0`, and initial-headway compatibility
`∀ t < p.minHeadway, min (inLinkSend t) p.stopCapacity ≤ inLinkOutflow 0 + 1` (which holds
automatically both for single-berth stops `p.stopCapacity ≤ 1` with `0 ≤ inLinkOutflow 0` and for
links with zero pre-headway arrivals `∀ t < p.minHeadway, inLinkSend t ≤ 0`). -/
theorem stopTramInLinkOutflow_mono (p : TramStop)
    {inLinkSend inLinkOutflow outLinkInflow : ℝ → ℝ}
    (hSend : Monotone inLinkSend) (hIn : Monotone inLinkOutflow)
    (hOut : Monotone outLinkInflow) (hOut0 : 0 ≤ outLinkInflow 0)
    (hInit : ∀ t < p.minHeadway, min (inLinkSend t) p.stopCapacity ≤ inLinkOutflow 0 + 1) :
    Monotone (stopTramInLinkOutflow p inLinkSend inLinkOutflow outLinkInflow) := by
  intro t₁ t₂ hle
  by_cases h₁ : t₁ - p.minHeadway < 0 <;> by_cases h₂ : t₂ - p.minHeadway < 0
  · simp only [stopTramInLinkOutflow_def, tramStopReceivingFlow_of_sub_neg p _ _ h₁,
      tramStopReceivingFlow_of_sub_neg p _ _ h₂]
    exact min_le_min_right p.stopCapacity (hSend hle)
  · simp only [stopTramInLinkOutflow_def, tramStopReceivingFlow_of_sub_neg p _ _ h₁,
      tramStopReceivingFlow_of_sub_nonneg p _ _ (not_lt.mp h₂)]
    have h0 : 0 ≤ t₂ - p.minHeadway := not_lt.mp h₂
    have hOut_ge : 0 ≤ outLinkInflow (t₂ - p.minHeadway) := le_trans hOut0 (hOut h0)
    have hIn_ge : inLinkOutflow 0 ≤ inLinkOutflow (t₂ - p.minHeadway) := hIn h0
    have hInit₁ := hInit t₁ (sub_lt_zero.mp h₁)
    refine le_min (le_trans (min_le_left _ _) (hSend hle)) (le_min ?_ ?_)
    · exact le_trans (min_le_right _ _) (by linarith)
    · linarith
  · exfalso
    linarith
  · exact stopTramInLinkOutflow_monoOn_Ici p hSend hIn hOut
      (sub_nonneg.mp (not_lt.mp h₁)) (sub_nonneg.mp (not_lt.mp h₂)) hle

/-- Global monotonicity of `tramStopSendingFlow` under any FIFO departure dwelling-time profile
`IsFIFODwell dBar` and monotone non-negative cumulative flow histories. -/
theorem tramStopSendingFlow_mono (p : TramStop) {dBar inLinkOutflow outLinkInflow : ℝ → ℝ}
    (hd : IsFIFODwell dBar) (hIn : Monotone inLinkOutflow) (hOut : Monotone outLinkInflow)
    (hIn0 : 0 ≤ inLinkOutflow 0) (hOut0 : ∀ t, 0 ≤ outLinkInflow t) :
    Monotone (tramStopSendingFlow p dBar inLinkOutflow outLinkInflow) := by
  intro t₁ t₂ hle
  have htau : t₁ - dBar t₁ ≤ t₂ - dBar t₂ := hd.monotone_sub hle
  have hlag : t₁ - p.minHeadway ≤ t₂ - p.minHeadway := sub_le_sub_right hle p.minHeadway
  by_cases h₁ : t₁ - dBar t₁ < 0 <;> by_cases h₂ : t₂ - dBar t₂ < 0
  · rw [tramStopSendingFlow_of_sub_neg p _ _ _ h₁, tramStopSendingFlow_of_sub_neg p _ _ _ h₂]
  · rw [tramStopSendingFlow_of_sub_neg p _ _ _ h₁,
      tramStopSendingFlow_of_sub_nonneg p _ _ _ (not_lt.mp h₂)]
    have hIn_nonneg : 0 ≤ inLinkOutflow (t₂ - dBar t₂) :=
      le_trans hIn0 (hIn (not_lt.mp h₂))
    have hOut_nonneg : 0 ≤ outLinkInflow (t₂ - p.minHeadway) + 1 := by
      linarith [hOut0 (t₂ - p.minHeadway)]
    exact le_min hIn_nonneg hOut_nonneg
  · exfalso
    linarith
  · rw [tramStopSendingFlow_of_sub_nonneg p _ _ _ (not_lt.mp h₁),
      tramStopSendingFlow_of_sub_nonneg p _ _ _ (not_lt.mp h₂)]
    exact min_le_min (hIn htau) (by linarith [hOut hlag])

/-- Global monotonicity of `stopTramOutLinkInflow` under any FIFO departure dwelling-time profile
`IsFIFODwell dBar`, monotone `outLinkRecv`, and monotone non-negative cumulative flow histories. -/
theorem stopTramOutLinkInflow_mono (p : TramStop)
    {dBar outLinkRecv inLinkOutflow outLinkInflow : ℝ → ℝ}
    (hd : IsFIFODwell dBar) (hRecv : Monotone outLinkRecv)
    (hIn : Monotone inLinkOutflow) (hOut : Monotone outLinkInflow)
    (hIn0 : 0 ≤ inLinkOutflow 0) (hOut0 : ∀ t, 0 ≤ outLinkInflow t) :
    Monotone (stopTramOutLinkInflow p dBar outLinkRecv inLinkOutflow outLinkInflow) := by
  intro t₁ t₂ hle
  exact min_le_min (hRecv hle)
    (tramStopSendingFlow_mono p hd hIn hOut hIn0 hOut0 hle)

/-! ### Concrete benchmark instantiation on the one-node tram stop scenarios -/

/-- Single-berth unprotected tram stop parameters from the one-node benchmark (`stopCapacity = 1`,
`minHeadway = 10` s, two-lane road saturation flow `roadSatFlow = 1` veh/s = `3600` veh/h). -/
def benchmarkSingleBerthStop : TramStop where
  stopCapacity := 1
  minHeadway := 10
  roadSatFlow := 1
  stopCapacity_pos := by norm_num
  minHeadway_pos := by norm_num
  roadSatFlow_pos := by norm_num

/-- Two-berth unprotected tram stop parameters from the one-node benchmark (`stopCapacity = 2`,
`minHeadway = 10` s, two-lane road saturation flow `roadSatFlow = 1` veh/s = `3600` veh/h). -/
def benchmarkTwoBerthStop : TramStop where
  stopCapacity := 2
  minHeadway := 10
  roadSatFlow := 1
  stopCapacity_pos := by norm_num
  minHeadway_pos := by norm_num
  roadSatFlow_pos := by norm_num

/-- Concrete two-line tram stop schedule from the benchmark scenario: a Line 1 tram arriving at
`40` s and dwelling for `100` s, and a Line 2 tram arriving at `100` s and dwelling for `150` s. -/
def benchmarkTwoLineSchedule : List ScheduledTram :=
  [{ arrivalTime := 40, dwellDuration := 100, dwellDuration_nonneg := by norm_num },
   { arrivalTime := 100, dwellDuration := 150, dwellDuration_nonneg := by norm_num }]

/-- Verification on `benchmarkTwoLineSchedule`: both profiles satisfy `IsFIFODwell`, and road
waiting time equals `80` s at `t = 120` s and `100` s at `t = 200` s. -/
theorem benchmarkTwoLineSchedule_fifo_and_values :
    IsFIFODwell (tramDepartureDwell benchmarkTwoBerthStop benchmarkTwoLineSchedule) ∧
      IsFIFODwell (roadWaitingTime benchmarkTwoLineSchedule) ∧
      roadWaitingTime benchmarkTwoLineSchedule 120 = 80 ∧
      roadWaitingTime benchmarkTwoLineSchedule 200 = 100 := by
  refine ⟨isFIFODwell_tramDepartureDwell _ _, isFIFODwell_roadWaitingTime _, ?_, ?_⟩
  · have h1 : (120 : ℝ) ∈ Set.Ioc 40 (40 + 100) := ⟨by norm_num, by norm_num⟩
    have h2 : (120 : ℝ) ∈ Set.Ioc 100 (100 + 150) := ⟨by norm_num, by norm_num⟩
    simp only [benchmarkTwoLineSchedule, roadWaitingTime_cons, dwellUpdate_of_mem_Ioc _ h1,
      dwellUpdate_of_mem_Ioc _ h2, roadWaitingTime_nil]
    norm_num
  · have h1 : (200 : ℝ) ∉ Set.Ioc 40 (40 + 100) := fun ⟨_, h⟩ ↦ by linarith
    have h2 : (200 : ℝ) ∈ Set.Ioc 100 (100 + 150) := ⟨by norm_num, by norm_num⟩
    simp only [benchmarkTwoLineSchedule, roadWaitingTime_cons, dwellUpdate_of_notMem_Ioc _ h1,
      dwellUpdate_of_mem_Ioc _ h2, roadWaitingTime_nil]
    norm_num

end Papers.arxiv_2607_07152
