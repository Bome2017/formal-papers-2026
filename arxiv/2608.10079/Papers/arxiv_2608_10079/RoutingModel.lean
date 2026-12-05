module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, "Thread Scaling of
   Hexaly on the TDVRPTW across Two Model Encodings. An Experimental Report: Binding Choice,
   Slice-Count Choice, and Two Thread Ladders", arXiv:2608.10079 (v3),
   https://arxiv.org/abs/2608.10079. Original paper copyright (c) 2026 Florian Rascoussier,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2608_10079.TravelTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact

/-!
# TDVRPTW Instance, Tier-1 Objective, MAMUT Reference Checker, and Non-Equivalence

This module formalizes under standard Lean axioms the exact Duration-Minimization TDVRPTW
routing model, the Tier-1 external-function encoding with lexicographic objective
`(totalLateness, totalDuration)`, the authoritative MAMUT reference checker with independent
per-route depot-departure optimization, compact attainment and checker dominance theorems, and a
concrete two-client strict-FIFO witness demonstrating strict non-equivalence (both waiting-time
elimination and strict objective order inversion).

## Main declarations

* `Papers.«arxiv-2608.10079».TDVRPTWInstance`, `Papers.«arxiv-2608.10079».IsWellFormedTDVRPTW`:
  TDVRPTW problem instances over `Option (Fin n)` and structural well-formedness.
* `Papers.«arxiv-2608.10079».propagateClients`, `Papers.«arxiv-2608.10079».evalRoute`,
  `Papers.«arxiv-2608.10079».routeLateness`, `Papers.«arxiv-2608.10079».routeDuration`:
  recursive route arrival, service-wait, lateness, and duration propagation.
* `Papers.«arxiv-2608.10079».IsTier1FeasibleSchedule`,
  `Papers.«arxiv-2608.10079».tier1LexObjective`: Tier-1 hard constraints and lexicographic
  `(totalScheduleLateness, totalScheduleDuration)` order.
* `Papers.«arxiv-2608.10079».checkerRouteDuration`,
  `Papers.«arxiv-2608.10079».checkerScheduleDuration`: authoritative MAMUT reference checker
  route and schedule duration evaluation.
* `Papers.«arxiv-2608.10079».exists_optimal_checkerDeparture`: compact attainment of the optimal
  checker depot departure when arc arrival maps are continuous.
* `Papers.«arxiv-2608.10079».checkerScheduleDuration_le_totalScheduleDuration`: checker dominance
  over every zero-lateness Tier-1 feasible schedule.
* `Papers.«arxiv-2608.10079».exists_strict_checker_dominance_two_clients`,
  `Papers.«arxiv-2608.10079».exists_tier1_checker_order_inversion_two_clients`: strict waiting-time
  elimination (`4 < 13`) and strict Tier-1/checker order inversion (`10 < 13` vs `4 < 10`) on a
  concrete two-client strict-FIFO TDVRPTW instance.

## Source correspondence

* `\label{sec:protocol}`, `\label{sec:model}`: TDVRPTW problem definition, Tier-1 external-function
  encoding with `(totalLateness, totalDuration)` lexicographic objective, and MAMUT reference
  checker with independent per-route depot-departure optimization.
-/

@[expose] public section

namespace Papers.arxiv_2608_10079

/-! ### 1. TDVRPTW Instance, Route Propagation, and Tier-1 Objective -/

/-- Problem instance of the Duration-Minimization Time-Dependent Vehicle Routing Problem with Time
Windows (TDVRPTW) over `n` clients (`some i`) and a single depot (`none`). -/
@[ext]
structure TDVRPTWInstance (n : ℕ) where
  /-- Arc arrival-time map `α u v t` giving arrival time at `v` for departure `t` from `u`. -/
  arrival : Option (Fin n) → Option (Fin n) → ℝ → ℝ
  /-- Earliest allowed service-start time at vertex `v`. -/
  windowEarly : Option (Fin n) → ℝ
  /-- Latest allowed arrival time (deadline) at vertex `v` before incurring lateness. -/
  windowLate : Option (Fin n) → ℝ
  /-- Service duration at vertex `v`. -/
  serviceTime : Option (Fin n) → ℝ
  /-- Demand of customer `i : Fin n`. -/
  demand : Fin n → ℝ
  /-- Homogeneous vehicle capacity. -/
  capacity : ℝ
  /-- Travel-time horizon start `h₀`. -/
  horizonStart : ℝ
  /-- Travel-time horizon end `h₁`. -/
  horizonEnd : ℝ
  /-- Maximum number of routes available (`n` when vehicle count is unconstrained). -/
  fleetBound : ℕ

/-- Structural well-formedness of a `TDVRPTWInstance`: `h₀ < h₁`, ordered time windows, and
nonnegative service times, demands, capacity, and arc travel times (`t ≤ arrival u v t`). -/
def IsWellFormedTDVRPTW {n : ℕ} (inst : TDVRPTWInstance n) : Prop :=
  inst.horizonStart < inst.horizonEnd ∧ (∀ v, inst.windowEarly v ≤ inst.windowLate v) ∧
    (∀ v, 0 ≤ inst.serviceTime v) ∧ (∀ i, 0 ≤ inst.demand i) ∧
    0 ≤ inst.capacity ∧ (∀ u v t, t ≤ inst.arrival u v t)

/-- Unfolding equation for `IsWellFormedTDVRPTW`. -/
theorem isWellFormedTDVRPTW_def {n : ℕ} (inst : TDVRPTWInstance n) :
    IsWellFormedTDVRPTW inst =
      (inst.horizonStart < inst.horizonEnd ∧ (∀ v, inst.windowEarly v ≤ inst.windowLate v) ∧
        (∀ v, 0 ≤ inst.serviceTime v) ∧ (∀ i, 0 ≤ inst.demand i) ∧
        0 ≤ inst.capacity ∧ (∀ u v t, t ≤ inst.arrival u v t)) := rfl

/-- Characterization of `IsWellFormedTDVRPTW`. -/
@[simp, grind =]
theorem isWellFormedTDVRPTW_iff {n : ℕ} {inst : TDVRPTWInstance n} :
    IsWellFormedTDVRPTW inst ↔
      inst.horizonStart < inst.horizonEnd ∧ (∀ v, inst.windowEarly v ≤ inst.windowLate v) ∧
        (∀ v, 0 ≤ inst.serviceTime v) ∧ (∀ i, 0 ≤ inst.demand i) ∧
        0 ≤ inst.capacity ∧ (∀ u v t, t ≤ inst.arrival u v t) := Iff.rfl

/-- Recursive propagation along the remaining client list of a non-empty route starting from `prev`
at departure `curDep`, returning `(depotReturnTime, accumulatedLateness)`. -/
def propagateClients {n : ℕ} (inst : TDVRPTWInstance n) :
    Option (Fin n) → ℝ → List (Fin n) → ℝ × ℝ
  | prev, curDep, [] =>
    let arrDepot := inst.arrival prev none curDep
    (arrDepot, max 0 (arrDepot - inst.windowLate none))
  | prev, curDep, c :: rest =>
    let arr := inst.arrival prev (some c) curDep
    let late := max 0 (arr - inst.windowLate (some c))
    let nextDep := max arr (inst.windowEarly (some c)) + inst.serviceTime (some c)
    let res := propagateClients inst (some c) nextDep rest
    (res.1, late + res.2)

/-- Base step of `propagateClients` at the depot return arc. -/
@[simp, grind =]
theorem propagateClients_nil {n : ℕ} (inst : TDVRPTWInstance n) (prev : Option (Fin n))
    (curDep : ℝ) :
    propagateClients inst prev curDep [] =
      (inst.arrival prev none curDep,
        max 0 (inst.arrival prev none curDep - inst.windowLate none)) := rfl

/-- Recursive customer step of `propagateClients`. -/
@[simp, grind =]
theorem propagateClients_cons {n : ℕ} (inst : TDVRPTWInstance n) (prev : Option (Fin n))
    (curDep : ℝ) (c : Fin n) (rest : List (Fin n)) :
    propagateClients inst prev curDep (c :: rest) =
      let arr := inst.arrival prev (some c) curDep
      let late := max 0 (arr - inst.windowLate (some c))
      let nextDep := max arr (inst.windowEarly (some c)) + inst.serviceTime (some c)
      let res := propagateClients inst (some c) nextDep rest
      (res.1, late + res.2) := rfl

/-- Route evaluation `(routeLateness, routeDuration)` from depot departure `tDep`. -/
def evalRoute {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n)) (tDep : ℝ) : ℝ × ℝ :=
  match clients with
  | [] => (0, 0)
  | c :: rest =>
    let res := propagateClients inst none tDep (c :: rest)
    (res.2, res.1 - tDep)

/-- Unfolding equation for `evalRoute`. -/
theorem evalRoute_def {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n)) (tDep : ℝ) :
    evalRoute inst clients tDep =
      match clients with
      | [] => (0, 0)
      | c :: rest =>
        let res := propagateClients inst none tDep (c :: rest)
        (res.2, res.1 - tDep) := rfl

/-- Total lateness incurred along `clients` (at visited customers plus depot return). -/
def routeLateness {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n)) (tDep : ℝ) : ℝ :=
  (evalRoute inst clients tDep).1

/-- Unfolding equation for `routeLateness`. -/
theorem routeLateness_def {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n)) (tDep : ℝ) :
    routeLateness inst clients tDep = (evalRoute inst clients tDep).1 := rfl

/-- Total route duration `arrDepot - tDep` (`0` for an idle empty route). -/
def routeDuration {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n)) (tDep : ℝ) : ℝ :=
  (evalRoute inst clients tDep).2

/-- Unfolding equation for `routeDuration`. -/
theorem routeDuration_def {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n)) (tDep : ℝ) :
    routeDuration inst clients tDep = (evalRoute inst clients tDep).2 := rfl

/-- An empty route has `(0, 0)` lateness and duration. -/
@[simp, grind =]
theorem evalRoute_nil {n : ℕ} (inst : TDVRPTWInstance n) (tDep : ℝ) :
    evalRoute inst [] tDep = (0, 0) := rfl

/-- An empty route incurs zero lateness. -/
@[simp, grind =]
theorem routeLateness_nil {n : ℕ} (inst : TDVRPTWInstance n) (tDep : ℝ) :
    routeLateness inst [] tDep = 0 := rfl

/-- An empty route has zero duration. -/
@[simp, grind =]
theorem routeDuration_nil {n : ℕ} (inst : TDVRPTWInstance n) (tDep : ℝ) :
    routeDuration inst [] tDep = 0 := rfl

/-- Explicit lateness formula for a singleton route `[i]`. -/
@[simp, grind =]
theorem routeLateness_singleton {n : ℕ} (inst : TDVRPTWInstance n) (i : Fin n) (tDep : ℝ) :
    routeLateness inst [i] tDep =
      let arr := inst.arrival none (some i) tDep
      let nextDep := max arr (inst.windowEarly (some i)) + inst.serviceTime (some i)
      let arrDepot := inst.arrival (some i) none nextDep
      max 0 (arr - inst.windowLate (some i)) + max 0 (arrDepot - inst.windowLate none) := rfl

/-- Explicit duration formula for a singleton route `[i]`. -/
@[simp, grind =]
theorem routeDuration_singleton {n : ℕ} (inst : TDVRPTWInstance n) (i : Fin n) (tDep : ℝ) :
    routeDuration inst [i] tDep =
      let arr := inst.arrival none (some i) tDep
      let nextDep := max arr (inst.windowEarly (some i)) + inst.serviceTime (some i)
      inst.arrival (some i) none nextDep - tDep := rfl

/-- Explicit lateness formula for a two-client route `[i, j]`. -/
@[simp, grind =]
theorem routeLateness_pair {n : ℕ} (inst : TDVRPTWInstance n) (i j : Fin n) (tDep : ℝ) :
    routeLateness inst [i, j] tDep =
      let arr₁ := inst.arrival none (some i) tDep
      let dep₁ := max arr₁ (inst.windowEarly (some i)) + inst.serviceTime (some i)
      let arr₂ := inst.arrival (some i) (some j) dep₁
      let dep₂ := max arr₂ (inst.windowEarly (some j)) + inst.serviceTime (some j)
      let arrDepot := inst.arrival (some j) none dep₂
      max 0 (arr₁ - inst.windowLate (some i)) +
        (max 0 (arr₂ - inst.windowLate (some j)) + max 0 (arrDepot - inst.windowLate none)) := rfl

/-- Explicit duration formula for a two-client route `[i, j]`. -/
@[simp, grind =]
theorem routeDuration_pair {n : ℕ} (inst : TDVRPTWInstance n) (i j : Fin n) (tDep : ℝ) :
    routeDuration inst [i, j] tDep =
      let arr₁ := inst.arrival none (some i) tDep
      let dep₁ := max arr₁ (inst.windowEarly (some i)) + inst.serviceTime (some i)
      let arr₂ := inst.arrival (some i) (some j) dep₁
      let dep₂ := max arr₂ (inst.windowEarly (some j)) + inst.serviceTime (some j)
      inst.arrival (some j) none dep₂ - tDep := rfl

private theorem propagateClients_lateness_nonneg {n : ℕ} (inst : TDVRPTWInstance n)
    (prev : Option (Fin n)) (curDep : ℝ) (clients : List (Fin n)) :
    0 ≤ (propagateClients inst prev curDep clients).2 := by
  induction clients generalizing prev curDep with
  | nil => exact le_max_left 0 _
  | cons _ _ ih => exact add_nonneg (le_max_left 0 _) (ih _ _)

private theorem curDep_le_propagateClients_fst {n : ℕ} {inst : TDVRPTWInstance n}
    (hwf : IsWellFormedTDVRPTW inst) (prev : Option (Fin n)) (curDep : ℝ)
    (clients : List (Fin n)) : curDep ≤ (propagateClients inst prev curDep clients).1 := by
  rcases hwf with ⟨_, _, hsvc, _, _, harr⟩
  induction clients generalizing prev curDep with
  | nil => exact harr prev none curDep
  | cons c rest ih =>
    dsimp only [propagateClients]
    have h1 := harr prev (some c) curDep
    have h2 : inst.arrival prev (some c) curDep ≤
        max (inst.arrival prev (some c) curDep) (inst.windowEarly (some c)) := le_max_left _ _
    have h3 := hsvc (some c)
    have h4 := ih (some c)
      (max (inst.arrival prev (some c) curDep) (inst.windowEarly (some c)) +
        inst.serviceTime (some c))
    linarith

/-- Route lateness is always nonnegative. -/
theorem routeLateness_nonneg {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n))
    (tDep : ℝ) : 0 ≤ routeLateness inst clients tDep := by
  cases clients with
  | nil => simp
  | cons c rest => exact propagateClients_lateness_nonneg inst none tDep (c :: rest)

/-- Under `IsWellFormedTDVRPTW`, route duration is always nonnegative. -/
theorem routeDuration_nonneg {n : ℕ} {inst : TDVRPTWInstance n} (hwf : IsWellFormedTDVRPTW inst)
    (clients : List (Fin n)) (tDep : ℝ) : 0 ≤ routeDuration inst clients tDep := by
  cases clients with
  | nil => simp
  | cons c rest =>
    have h := curDep_le_propagateClients_fst hwf none tDep (c :: rest)
    change 0 ≤ (propagateClients inst none tDep (c :: rest)).1 - tDep; linarith

private theorem continuous_propagateClients {n : ℕ} {inst : TDVRPTWInstance n}
    (hcont : ∀ u v, Continuous (inst.arrival u v)) (prev : Option (Fin n))
    (clients : List (Fin n)) :
    Continuous (fun curDep ↦ propagateClients inst prev curDep clients) := by
  induction clients generalizing prev with
  | nil =>
    exact (hcont prev none).prodMk
      (continuous_const.max ((hcont prev none).sub continuous_const))
  | cons c rest ih =>
    dsimp only [propagateClients]
    have harr : Continuous (fun curDep ↦ inst.arrival prev (some c) curDep) := hcont prev (some c)
    have hlate : Continuous (fun curDep ↦
        max (0 : ℝ) (inst.arrival prev (some c) curDep - inst.windowLate (some c))) :=
      continuous_const.max (harr.sub continuous_const)
    have hnext : Continuous (fun curDep ↦
        max (inst.arrival prev (some c) curDep) (inst.windowEarly (some c)) +
          inst.serviceTime (some c)) := (harr.max continuous_const).add continuous_const
    have hrec := (ih (some c)).comp hnext
    exact hrec.fst.prodMk (hlate.add hrec.snd)

/-- When every arc arrival-time function is continuous, `routeLateness` is continuous in `tDep`. -/
theorem continuous_routeLateness {n : ℕ} {inst : TDVRPTWInstance n}
    (hcont : ∀ u v, Continuous (inst.arrival u v)) (clients : List (Fin n)) :
    Continuous (routeLateness inst clients) := by
  cases clients with
  | nil => exact continuous_const
  | cons c rest => exact (continuous_propagateClients hcont none (c :: rest)).snd

/-- When every arc arrival-time function is continuous, `routeDuration` is continuous in `tDep`. -/
theorem continuous_routeDuration {n : ℕ} {inst : TDVRPTWInstance n}
    (hcont : ∀ u v, Continuous (inst.arrival u v)) (clients : List (Fin n)) :
    Continuous (routeDuration inst clients) := by
  cases clients with
  | nil => exact continuous_const
  | cons c rest => exact (continuous_propagateClients hcont none (c :: rest)).fst.sub continuous_id

/-- Partition constraint on `routes`: every customer `i : Fin n` is visited exactly once. -/
def IsClientPartition (n : ℕ) (routes : List (List (Fin n))) : Prop :=
  routes.flatten.Nodup ∧ ∀ i : Fin n, i ∈ routes.flatten

/-- Unfolding equation for `IsClientPartition`, with characterization theorem below. -/
theorem isClientPartition_def (n : ℕ) (routes : List (List (Fin n))) :
    IsClientPartition n routes = (routes.flatten.Nodup ∧ ∀ i : Fin n, i ∈ routes.flatten) := rfl

/-- Characterization of `IsClientPartition`. -/
@[simp, grind =]
theorem isClientPartition_iff {n : ℕ} {routes : List (List (Fin n))} :
    IsClientPartition n routes ↔ routes.flatten.Nodup ∧ ∀ i : Fin n, i ∈ routes.flatten := Iff.rfl

/-- Hard vehicle-capacity constraint on a single route `clients`. -/
def IsCapacityRespected {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n)) : Prop :=
  (clients.map inst.demand).sum ≤ inst.capacity

/-- Unfolding equation for `IsCapacityRespected`. -/
theorem isCapacityRespected_def {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n)) :
    IsCapacityRespected inst clients = ((clients.map inst.demand).sum ≤ inst.capacity) := rfl

/-- Characterization of `IsCapacityRespected`. -/
@[simp, grind =]
theorem isCapacityRespected_iff {n : ℕ} {inst : TDVRPTWInstance n} {clients : List (Fin n)} :
    IsCapacityRespected inst clients ↔ (clients.map inst.demand).sum ≤ inst.capacity := Iff.rfl

/-- Depot departure domain constraint: `tDep` lies in `[horizonStart, horizonEnd] ∩
[windowEarly none, windowLate none]`. -/
def IsDepotDepartureInDomain {n : ℕ} (inst : TDVRPTWInstance n) (tDep : ℝ) : Prop :=
  max inst.horizonStart (inst.windowEarly none) ≤ tDep ∧
    tDep ≤ min inst.horizonEnd (inst.windowLate none)

/-- Unfolding equation for `IsDepotDepartureInDomain`. -/
theorem isDepotDepartureInDomain_def {n : ℕ} (inst : TDVRPTWInstance n) (tDep : ℝ) :
    IsDepotDepartureInDomain inst tDep =
      (max inst.horizonStart (inst.windowEarly none) ≤ tDep ∧
        tDep ≤ min inst.horizonEnd (inst.windowLate none)) := rfl

/-- Characterization of `IsDepotDepartureInDomain`. -/
@[simp, grind =]
theorem isDepotDepartureInDomain_iff {n : ℕ} {inst : TDVRPTWInstance n} {tDep : ℝ} :
    IsDepotDepartureInDomain inst tDep ↔
      max inst.horizonStart (inst.windowEarly none) ≤ tDep ∧
        tDep ≤ min inst.horizonEnd (inst.windowLate none) := Iff.rfl

/-- Hard-constraint feasibility of a Tier-1 schedule `S : List (List (Fin n) × ℝ)` pairing each
route sequence with its assigned depot departure time. -/
def IsTier1FeasibleSchedule {n : ℕ} (inst : TDVRPTWInstance n)
    (S : List (List (Fin n) × ℝ)) : Prop :=
  S.length ≤ inst.fleetBound ∧ IsClientPartition n (S.map Prod.fst) ∧
    (∀ r ∈ S, IsCapacityRespected inst r.1) ∧
    (∀ r ∈ S, r.1 ≠ [] → IsDepotDepartureInDomain inst r.2)

/-- Unfolding equation for `IsTier1FeasibleSchedule`. -/
theorem isTier1FeasibleSchedule_def {n : ℕ} (inst : TDVRPTWInstance n)
    (S : List (List (Fin n) × ℝ)) :
    IsTier1FeasibleSchedule inst S =
      (S.length ≤ inst.fleetBound ∧ IsClientPartition n (S.map Prod.fst) ∧
        (∀ r ∈ S, IsCapacityRespected inst r.1) ∧
        (∀ r ∈ S, r.1 ≠ [] → IsDepotDepartureInDomain inst r.2)) := rfl

/-- Characterization of `IsTier1FeasibleSchedule`. -/
@[simp, grind =]
theorem isTier1FeasibleSchedule_iff {n : ℕ} {inst : TDVRPTWInstance n}
    {S : List (List (Fin n) × ℝ)} :
    IsTier1FeasibleSchedule inst S ↔
      S.length ≤ inst.fleetBound ∧ IsClientPartition n (S.map Prod.fst) ∧
        (∀ r ∈ S, IsCapacityRespected inst r.1) ∧
        (∀ r ∈ S, r.1 ≠ [] → IsDepotDepartureInDomain inst r.2) := Iff.rfl

/-- First-level Tier-1 objective: sum of `routeLateness` across all routes in `S`. -/
def totalScheduleLateness {n : ℕ} (inst : TDVRPTWInstance n)
    (S : List (List (Fin n) × ℝ)) : ℝ := (S.map fun r ↦ routeLateness inst r.1 r.2).sum

/-- Unfolding equation for `totalScheduleLateness`. -/
theorem totalScheduleLateness_def {n : ℕ} (inst : TDVRPTWInstance n)
    (S : List (List (Fin n) × ℝ)) :
    totalScheduleLateness inst S = (S.map fun r ↦ routeLateness inst r.1 r.2).sum := rfl

/-- Empty schedule has zero total lateness. -/
@[simp, grind =]
theorem totalScheduleLateness_nil {n : ℕ} (inst : TDVRPTWInstance n) :
    totalScheduleLateness inst [] = 0 := rfl

/-- Cons-step evaluation of `totalScheduleLateness`. -/
@[simp, grind =]
theorem totalScheduleLateness_cons {n : ℕ} (inst : TDVRPTWInstance n) (r : List (Fin n) × ℝ)
    (S : List (List (Fin n) × ℝ)) :
    totalScheduleLateness inst (r :: S) =
      routeLateness inst r.1 r.2 + totalScheduleLateness inst S := rfl

/-- Second-level Tier-1 objective: sum of `routeDuration` across all routes in `S`. -/
def totalScheduleDuration {n : ℕ} (inst : TDVRPTWInstance n)
    (S : List (List (Fin n) × ℝ)) : ℝ := (S.map fun r ↦ routeDuration inst r.1 r.2).sum

/-- Unfolding equation for `totalScheduleDuration`. -/
theorem totalScheduleDuration_def {n : ℕ} (inst : TDVRPTWInstance n)
    (S : List (List (Fin n) × ℝ)) :
    totalScheduleDuration inst S = (S.map fun r ↦ routeDuration inst r.1 r.2).sum := rfl

/-- Empty schedule has zero total duration. -/
@[simp, grind =]
theorem totalScheduleDuration_nil {n : ℕ} (inst : TDVRPTWInstance n) :
    totalScheduleDuration inst [] = 0 := rfl

/-- Cons-step evaluation of `totalScheduleDuration`. -/
@[simp, grind =]
theorem totalScheduleDuration_cons {n : ℕ} (inst : TDVRPTWInstance n) (r : List (Fin n) × ℝ)
    (S : List (List (Fin n) × ℝ)) :
    totalScheduleDuration inst (r :: S) =
      routeDuration inst r.1 r.2 + totalScheduleDuration inst S := rfl

/-- Native Tier-1 lexicographic objective `(totalScheduleLateness, totalScheduleDuration)` in
`ℝ ×ₗ ℝ`. -/
def tier1LexObjective {n : ℕ} (inst : TDVRPTWInstance n)
    (S : List (List (Fin n) × ℝ)) : ℝ ×ₗ ℝ :=
  toLex (totalScheduleLateness inst S, totalScheduleDuration inst S)

/-- Unfolding equation for `tier1LexObjective`. -/
theorem tier1LexObjective_def {n : ℕ} (inst : TDVRPTWInstance n)
    (S : List (List (Fin n) × ℝ)) :
    tier1LexObjective inst S =
      toLex (totalScheduleLateness inst S, totalScheduleDuration inst S) := rfl

/-- Strict improvement in the Tier-1 lexicographic objective. -/
@[simp, grind =]
theorem tier1LexObjective_lt_iff {n : ℕ} {inst : TDVRPTWInstance n}
    {S₁ S₂ : List (List (Fin n) × ℝ)} :
    tier1LexObjective inst S₁ < tier1LexObjective inst S₂ ↔
      totalScheduleLateness inst S₁ < totalScheduleLateness inst S₂ ∨
        totalScheduleLateness inst S₁ = totalScheduleLateness inst S₂ ∧
          totalScheduleDuration inst S₁ < totalScheduleDuration inst S₂ := Prod.Lex.toLex_lt_toLex

/-- Non-strict comparison of the Tier-1 lexicographic objective. -/
@[simp, grind =]
theorem tier1LexObjective_le_iff {n : ℕ} {inst : TDVRPTWInstance n}
    {S₁ S₂ : List (List (Fin n) × ℝ)} :
    tier1LexObjective inst S₁ ≤ tier1LexObjective inst S₂ ↔
      totalScheduleLateness inst S₁ < totalScheduleLateness inst S₂ ∨
        totalScheduleLateness inst S₁ = totalScheduleLateness inst S₂ ∧
          totalScheduleDuration inst S₁ ≤ totalScheduleDuration inst S₂ := Prod.Lex.toLex_le_toLex

/-- Transitivity of strict improvement under `tier1LexObjective`. -/
theorem tier1LexObjective_lt_trans {n : ℕ} {inst : TDVRPTWInstance n}
    {S₁ S₂ S₃ : List (List (Fin n) × ℝ)}
    (h₁₂ : tier1LexObjective inst S₁ < tier1LexObjective inst S₂)
    (h₂₃ : tier1LexObjective inst S₂ < tier1LexObjective inst S₃) :
    tier1LexObjective inst S₁ < tier1LexObjective inst S₃ := lt_trans h₁₂ h₂₃

/-- Total linear comparability of any two schedules under `tier1LexObjective`. -/
theorem tier1LexObjective_le_total {n : ℕ} (inst : TDVRPTWInstance n)
    (S₁ S₂ : List (List (Fin n) × ℝ)) :
    tier1LexObjective inst S₁ ≤ tier1LexObjective inst S₂ ∨
      tier1LexObjective inst S₂ ≤ tier1LexObjective inst S₁ := le_total _ _

/-- Total schedule lateness is always nonnegative. -/
theorem totalScheduleLateness_nonneg {n : ℕ} (inst : TDVRPTWInstance n)
    (S : List (List (Fin n) × ℝ)) : 0 ≤ totalScheduleLateness inst S := by
  induction S with
  | nil => simp
  | cons r _ ih => exact add_nonneg (routeLateness_nonneg inst r.1 r.2) ih

/-- Total schedule lateness vanishes if and only if every route in `S` has zero lateness. -/
theorem totalScheduleLateness_eq_zero_iff {n : ℕ} {inst : TDVRPTWInstance n}
    {S : List (List (Fin n) × ℝ)} :
    totalScheduleLateness inst S = 0 ↔ ∀ r ∈ S, routeLateness inst r.1 r.2 = 0 := by
  induction S with
  | nil => simp
  | cons r rest ih =>
    rw [totalScheduleLateness_cons]
    have hr := routeLateness_nonneg inst r.1 r.2
    have hrest := totalScheduleLateness_nonneg inst rest
    refine ⟨fun hsum x hx ↦ ?_, fun hall ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hmem
      · linarith
      · exact ih.mp (by linarith) x hmem
    · have hr0 := hall r List.mem_cons_self
      have hrest0 := ih.mpr fun x hx ↦ hall x (List.mem_cons_of_mem r hx)
      linarith

/-! ### 2. Authoritative MAMUT Reference Checker and Dominance -/

/-- Authoritative MAMUT reference-checker feasibility of route `clients` at departure `tDep`. -/
def IsCheckerFeasibleRouteAt {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n))
    (tDep : ℝ) : Prop :=
  IsCapacityRespected inst clients ∧
    (clients = [] ∨ (IsDepotDepartureInDomain inst tDep ∧ routeLateness inst clients tDep = 0))

/-- Unfolding equation for `IsCheckerFeasibleRouteAt`. -/
theorem isCheckerFeasibleRouteAt_def {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n))
    (tDep : ℝ) :
    IsCheckerFeasibleRouteAt inst clients tDep =
      (IsCapacityRespected inst clients ∧
        (clients = [] ∨
          (IsDepotDepartureInDomain inst tDep ∧ routeLateness inst clients tDep = 0))) := rfl

/-- Characterization of `IsCheckerFeasibleRouteAt`. -/
@[simp, grind =]
theorem isCheckerFeasibleRouteAt_iff {n : ℕ} {inst : TDVRPTWInstance n} {clients : List (Fin n)}
    {tDep : ℝ} :
    IsCheckerFeasibleRouteAt inst clients tDep ↔
      IsCapacityRespected inst clients ∧
        (clients = [] ∨
          (IsDepotDepartureInDomain inst tDep ∧ routeLateness inst clients tDep = 0)) := Iff.rfl

/-- Route `clients` is checker-feasible when some `tDep` satisfies `IsCheckerFeasibleRouteAt`. -/
def IsCheckerFeasibleRoute {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n)) : Prop :=
  ∃ tDep, IsCheckerFeasibleRouteAt inst clients tDep

/-- Unfolding equation for `IsCheckerFeasibleRoute`. -/
theorem isCheckerFeasibleRoute_def {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n)) :
    IsCheckerFeasibleRoute inst clients = ∃ tDep, IsCheckerFeasibleRouteAt inst clients tDep := rfl

/-- Characterization of `IsCheckerFeasibleRoute`. -/
@[simp, grind =]
theorem isCheckerFeasibleRoute_iff {n : ℕ} {inst : TDVRPTWInstance n} {clients : List (Fin n)} :
    IsCheckerFeasibleRoute inst clients ↔ ∃ tDep, IsCheckerFeasibleRouteAt inst clients tDep :=
  Iff.rfl

/-- Authoritative MAMUT checker route duration, independently minimizing `routeDuration` over all
checker-feasible depot departures `tDep` (`0` for an empty route). -/
noncomputable def checkerRouteDuration {n : ℕ} (inst : TDVRPTWInstance n)
    (clients : List (Fin n)) : ℝ :=
  if clients = [] then 0
  else sInf (routeDuration inst clients '' {tDep | IsCheckerFeasibleRouteAt inst clients tDep})

/-- Unfolding equation for `checkerRouteDuration`. -/
theorem checkerRouteDuration_def {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n)) :
    checkerRouteDuration inst clients =
      if clients = [] then 0
      else sInf (routeDuration inst clients ''
        {tDep | IsCheckerFeasibleRouteAt inst clients tDep}) := rfl

/-- Empty route has zero checker duration. -/
@[simp, grind =]
theorem checkerRouteDuration_nil {n : ℕ} (inst : TDVRPTWInstance n) :
    checkerRouteDuration inst [] = 0 := rfl

/-- Multi-route schedule feasibility under the MAMUT reference checker. -/
def IsCheckerFeasibleSchedule {n : ℕ} (inst : TDVRPTWInstance n)
    (routes : List (List (Fin n))) : Prop :=
  routes.length ≤ inst.fleetBound ∧ IsClientPartition n routes ∧
    ∀ clients ∈ routes, IsCheckerFeasibleRoute inst clients

/-- Unfolding equation for `IsCheckerFeasibleSchedule`. -/
theorem isCheckerFeasibleSchedule_def {n : ℕ} (inst : TDVRPTWInstance n)
    (routes : List (List (Fin n))) :
    IsCheckerFeasibleSchedule inst routes =
      (routes.length ≤ inst.fleetBound ∧ IsClientPartition n routes ∧
        ∀ clients ∈ routes, IsCheckerFeasibleRoute inst clients) := rfl

/-- Characterization of `IsCheckerFeasibleSchedule`. -/
@[simp, grind =]
theorem isCheckerFeasibleSchedule_iff {n : ℕ} {inst : TDVRPTWInstance n}
    {routes : List (List (Fin n))} :
    IsCheckerFeasibleSchedule inst routes ↔
      routes.length ≤ inst.fleetBound ∧ IsClientPartition n routes ∧
        ∀ clients ∈ routes, IsCheckerFeasibleRoute inst clients := Iff.rfl

/-- Authoritative MAMUT checker total duration of a route partition `routes`. -/
noncomputable def checkerScheduleDuration {n : ℕ} (inst : TDVRPTWInstance n)
    (routes : List (List (Fin n))) : ℝ := (routes.map (checkerRouteDuration inst)).sum

/-- Unfolding equation for `checkerScheduleDuration`. -/
theorem checkerScheduleDuration_def {n : ℕ} (inst : TDVRPTWInstance n)
    (routes : List (List (Fin n))) :
    checkerScheduleDuration inst routes = (routes.map (checkerRouteDuration inst)).sum := rfl

/-- Empty route list has zero checker schedule duration. -/
@[simp, grind =]
theorem checkerScheduleDuration_nil {n : ℕ} (inst : TDVRPTWInstance n) :
    checkerScheduleDuration inst [] = 0 := rfl

/-- Cons-step evaluation of `checkerScheduleDuration`. -/
@[simp, grind =]
theorem checkerScheduleDuration_cons {n : ℕ} (inst : TDVRPTWInstance n) (clients : List (Fin n))
    (routes : List (List (Fin n))) :
    checkerScheduleDuration inst (clients :: routes) =
      checkerRouteDuration inst clients + checkerScheduleDuration inst routes := rfl

/-- Compactness of `{tDep | IsCheckerFeasibleRouteAt inst clients tDep}` for any non-empty route
under continuous arrival-time functions. -/
theorem isCompact_checkerFeasibleDepartures {n : ℕ} {inst : TDVRPTWInstance n}
    (hcont : ∀ u v, Continuous (inst.arrival u v)) {clients : List (Fin n)}
    (hne : clients ≠ []) :
    IsCompact {tDep : ℝ | IsCheckerFeasibleRouteAt inst clients tDep} := by
  by_cases hcap : IsCapacityRespected inst clients
  · have hset :
        {tDep : ℝ | IsCheckerFeasibleRouteAt inst clients tDep} =
          Set.Icc (max inst.horizonStart (inst.windowEarly none))
              (min inst.horizonEnd (inst.windowLate none)) ∩
            (routeLateness inst clients ⁻¹' {0}) := by
      ext tDep
      simp only [Set.mem_ofPred_eq, isCheckerFeasibleRouteAt_def, hcap, true_and, hne, false_or,
        Set.mem_inter_iff, Set.mem_Icc, isDepotDepartureInDomain_def, Set.mem_preimage,
        Set.mem_singleton_iff]
    rw [hset]
    exact isCompact_Icc.inter_right
      (isClosed_singleton.preimage (continuous_routeLateness hcont clients))
  · have hset : {tDep : ℝ | IsCheckerFeasibleRouteAt inst clients tDep} = ∅ := by
      ext tDep
      simp only [Set.mem_ofPred_eq, isCheckerFeasibleRouteAt_def, hcap, false_and,
        Set.mem_empty_iff_false]
    rw [hset]; exact isCompact_empty

/-- Compact attainment: when all arc arrival-time functions are continuous, every checker-feasible
route attains its `checkerRouteDuration` at an optimal checker-feasible depot departure `tDep`. -/
theorem exists_optimal_checkerDeparture {n : ℕ} {inst : TDVRPTWInstance n}
    (hcont : ∀ u v, Continuous (inst.arrival u v)) {clients : List (Fin n)}
    (hfeas : IsCheckerFeasibleRoute inst clients) :
    ∃ tDep, IsCheckerFeasibleRouteAt inst clients tDep ∧
      routeDuration inst clients tDep = checkerRouteDuration inst clients := by
  by_cases hnil : clients = []
  · subst hnil; rcases hfeas with ⟨t₀, hcap, _⟩; exact ⟨t₀, ⟨hcap, Or.inl rfl⟩, by simp⟩
  · have hD_compact := isCompact_checkerFeasibleDepartures hcont hnil
    have hD_ne : {tDep : ℝ | IsCheckerFeasibleRouteAt inst clients tDep}.Nonempty := hfeas
    let S := routeDuration inst clients '' {tDep | IsCheckerFeasibleRouteAt inst clients tDep}
    have hS_compact : IsCompact S := hD_compact.image (continuous_routeDuration hcont clients)
    rcases hS_compact.isClosed.csInf_mem (hD_ne.image _) hS_compact.bddBelow with
      ⟨tDep, htDep, hdur⟩
    exact ⟨tDep, htDep, by simpa [checkerRouteDuration, hnil, S] using hdur⟩

/-- Under `IsWellFormedTDVRPTW`, `checkerRouteDuration` is always nonnegative. -/
theorem checkerRouteDuration_nonneg {n : ℕ} {inst : TDVRPTWInstance n}
    (hwf : IsWellFormedTDVRPTW inst) (clients : List (Fin n)) :
    0 ≤ checkerRouteDuration inst clients := by
  dsimp only [checkerRouteDuration]
  split_ifs with hnil
  · exact le_rfl
  · by_cases hne :
        (routeDuration inst clients ''
          {tDep | IsCheckerFeasibleRouteAt inst clients tDep}).Nonempty
    · refine le_csInf hne ?_; rintro y ⟨tDep, _, rfl⟩; exact routeDuration_nonneg hwf clients tDep
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Under `IsWellFormedTDVRPTW`, `checkerRouteDuration` is bounded above by the route duration at
any checker-feasible depot departure `tDep`. -/
theorem checkerRouteDuration_le_of_feasibleAt {n : ℕ} {inst : TDVRPTWInstance n}
    (hwf : IsWellFormedTDVRPTW inst) {clients : List (Fin n)} {tDep : ℝ}
    (hfeas : IsCheckerFeasibleRouteAt inst clients tDep) :
    checkerRouteDuration inst clients ≤ routeDuration inst clients tDep := by
  dsimp only [checkerRouteDuration]
  split_ifs with hnil
  · subst hnil; simp
  · refine csInf_le ⟨0, ?_⟩ ⟨tDep, hfeas, rfl⟩
    rintro y ⟨t, _, rfl⟩; exact routeDuration_nonneg hwf clients t

/-- Every Tier-1 feasible schedule with zero total lateness induces a checker-feasible route
schedule. -/
theorem isCheckerFeasibleSchedule_of_tier1_zero_lateness {n : ℕ} {inst : TDVRPTWInstance n}
    {S : List (List (Fin n) × ℝ)} (hTier1 : IsTier1FeasibleSchedule inst S)
    (hZero : totalScheduleLateness inst S = 0) :
    IsCheckerFeasibleSchedule inst (S.map Prod.fst) := by
  rcases hTier1 with ⟨hlen, hpart, hcap, hdom⟩
  have hallZero := totalScheduleLateness_eq_zero_iff.mp hZero
  refine ⟨by simpa using hlen, hpart, fun clients hmem ↦ ?_⟩
  rcases List.mem_map.mp hmem with ⟨r, hr_mem, rfl⟩
  by_cases hnil : r.1 = []
  · exact ⟨r.2, hcap r hr_mem, Or.inl hnil⟩
  · exact ⟨r.2, hcap r hr_mem, Or.inr ⟨hdom r hr_mem hnil, hallZero r hr_mem⟩⟩

private theorem sum_checkerRouteDuration_le {n : ℕ} {inst : TDVRPTWInstance n}
    (S : List (List (Fin n) × ℝ))
    (hpointwise : ∀ r ∈ S, checkerRouteDuration inst r.1 ≤ routeDuration inst r.1 r.2) :
    checkerScheduleDuration inst (S.map Prod.fst) ≤ totalScheduleDuration inst S := by
  induction S with
  | nil => simp
  | cons r rest ih =>
    simp only [List.map_cons, checkerScheduleDuration_cons, totalScheduleDuration_cons]
    exact add_le_add (hpointwise r List.mem_cons_self)
      (ih fun x hx ↦ hpointwise x (List.mem_cons_of_mem r hx))

/-- Checker dominance over Tier-1: on any well-formed TDVRPTW instance, every zero-lateness Tier-1
feasible schedule `S` satisfies `checkerScheduleDuration ≤ totalScheduleDuration`. -/
theorem checkerScheduleDuration_le_totalScheduleDuration {n : ℕ} {inst : TDVRPTWInstance n}
    (hwf : IsWellFormedTDVRPTW inst) {S : List (List (Fin n) × ℝ)}
    (hTier1 : IsTier1FeasibleSchedule inst S) (hZero : totalScheduleLateness inst S = 0) :
    checkerScheduleDuration inst (S.map Prod.fst) ≤ totalScheduleDuration inst S := by
  rcases hTier1 with ⟨_, _, hcap, hdom⟩
  have hallZero := totalScheduleLateness_eq_zero_iff.mp hZero
  refine sum_checkerRouteDuration_le S fun r hr_mem ↦
    checkerRouteDuration_le_of_feasibleAt hwf ⟨hcap r hr_mem, ?_⟩
  by_cases hnil : r.1 = []
  · exact Or.inl hnil
  · exact Or.inr ⟨hdom r hr_mem hnil, hallZero r hr_mem⟩

/-! ### 3. Concrete Strict Non-Equivalence on Two-Client Strict-FIFO Instances -/

/-- Concrete two-client (`n = 2`, `fleetBound = 2`) TDVRPTW instance with unit travel time `t + 1`
on every arc, horizon `[0, 20]`, depot window `[0, 20]`, an early-deadline customer `0` with window
`[0, 2]`, and a late-opening customer `1` with window `[10, 20]`. -/
def separationInstance : TDVRPTWInstance 2 where
  arrival _ _ t := t + 1
  windowEarly | none => 0 | some 0 => 0 | some 1 => 10
  windowLate | none => 20 | some 0 => 2 | some 1 => 20
  serviceTime _ := 0
  demand _ := 1
  capacity := 2
  horizonStart := 0
  horizonEnd := 20
  fleetBound := 2

/-- `separationInstance` is a well-formed TDVRPTW instance. -/
theorem isWellFormedTDVRPTW_separationInstance : IsWellFormedTDVRPTW separationInstance := by
  refine ⟨by norm_num [separationInstance], ?_, fun _ ↦ by norm_num [separationInstance],
    fun _ ↦ by norm_num [separationInstance], by norm_num [separationInstance],
    fun _ _ t ↦ by dsimp [separationInstance]; linarith⟩
  rintro (_ | i); · norm_num [separationInstance]
  fin_cases i <;> norm_num [separationInstance]

/-- Every arc of `separationInstance` satisfies strict FIFO (`StrictMono (fun t ↦ t + 1)`). -/
theorem isStrictFIFOArrival_separationInstance (u v : Option (Fin 2)) :
    IsStrictFIFOArrival (separationInstance.arrival u v) := by
  intro s t hst; dsimp [separationInstance]; linarith

/-- Every arc of `separationInstance` has a continuous arrival-time function. -/
theorem continuous_separationInstance_arrival (u v : Option (Fin 2)) :
    Continuous (separationInstance.arrival u v) := by
  dsimp [separationInstance]; exact continuous_id.add continuous_const

/-- Coupled single-route Tier-1 schedule `[([0, 1], 1)]` on `separationInstance`. -/
def coupledSingleRouteSchedule : List (List (Fin 2) × ℝ) := [([0, 1], 1)]

/-- Split two-route Tier-1 schedule `[([0], 0), ([1], 0)]` on `separationInstance`. -/
def unpolishedSplitSchedule : List (List (Fin 2) × ℝ) := [([0], 0), ([1], 0)]

private theorem isClientPartition_coupled :
    IsClientPartition 2 (coupledSingleRouteSchedule.map Prod.fst) :=
  ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩

private theorem isClientPartition_split :
    IsClientPartition 2 (unpolishedSplitSchedule.map Prod.fst) :=
  ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩

/-- `coupledSingleRouteSchedule` is Tier-1 feasible with zero lateness and native duration `10`. -/
theorem coupledSingleRouteSchedule_stats :
    IsTier1FeasibleSchedule separationInstance coupledSingleRouteSchedule ∧
      totalScheduleLateness separationInstance coupledSingleRouteSchedule = 0 ∧
      totalScheduleDuration separationInstance coupledSingleRouteSchedule = 10 := by
  refine ⟨⟨by decide, isClientPartition_coupled, ?_, ?_⟩,
    by norm_num [coupledSingleRouteSchedule, separationInstance],
    by norm_num [coupledSingleRouteSchedule, separationInstance]⟩
  · intro r hr; simp only [coupledSingleRouteSchedule, List.mem_singleton] at hr; subst hr
    norm_num [IsCapacityRespected, separationInstance]
  · intro r hr _; simp only [coupledSingleRouteSchedule, List.mem_singleton] at hr; subst hr
    norm_num [IsDepotDepartureInDomain, separationInstance]

/-- `unpolishedSplitSchedule` is Tier-1 feasible with zero lateness and native duration `13`. -/
theorem unpolishedSplitSchedule_stats :
    IsTier1FeasibleSchedule separationInstance unpolishedSplitSchedule ∧
      totalScheduleLateness separationInstance unpolishedSplitSchedule = 0 ∧
      totalScheduleDuration separationInstance unpolishedSplitSchedule = 13 := by
  refine ⟨⟨by decide, isClientPartition_split, ?_, ?_⟩,
    by norm_num [unpolishedSplitSchedule, separationInstance],
    by norm_num [unpolishedSplitSchedule, separationInstance]⟩
  · intro r hr
    simp only [unpolishedSplitSchedule, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> norm_num [IsCapacityRespected, separationInstance]
  · intro r hr _
    simp only [unpolishedSplitSchedule, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> norm_num [IsDepotDepartureInDomain, separationInstance]

private theorem checkerRouteDuration_coupled_eq_ten :
    checkerRouteDuration separationInstance [0, 1] = 10 := by
  have h1_feas : IsCheckerFeasibleRouteAt separationInstance [0, 1] 1 :=
    ⟨by norm_num [IsCapacityRespected, separationInstance],
      Or.inr ⟨by norm_num [IsDepotDepartureInDomain, separationInstance],
        by norm_num [separationInstance]⟩⟩
  apply le_antisymm
  · have h := checkerRouteDuration_le_of_feasibleAt isWellFormedTDVRPTW_separationInstance h1_feas
    have hdur1 : routeDuration separationInstance [0, 1] 1 = 10 := by norm_num [separationInstance]
    linarith
  · rw [checkerRouteDuration_def, ite_eq_right (List.cons_ne_nil _ _)]
    refine le_csInf ⟨routeDuration separationInstance [0, 1] 1, ⟨1, h1_feas, rfl⟩⟩ ?_
    rintro y ⟨t, ⟨_, hnil | ⟨hdom, hlate⟩⟩, rfl⟩
    · simp at hnil
    · simp only [IsDepotDepartureInDomain, separationInstance] at hdom
      have ht0 : 0 ≤ t := by norm_num at hdom; exact hdom.1
      simp only [routeLateness_pair, separationInstance] at hlate
      have hm1 : 0 ≤ max (0 : ℝ) (t + 1 - 2) := le_max_left _ _
      have hm2 : 0 ≤ max (0 : ℝ) (max (t + 1) 0 + 0 + 1 - 20) := le_max_left _ _
      have hm3 : 0 ≤ max (0 : ℝ) (max (max (t + 1) 0 + 0 + 1) 10 + 0 + 1 - 20) := le_max_left _ _
      have hm1_zero : max (0 : ℝ) (t + 1 - 2) = 0 := by linarith
      have ht1 : t ≤ 1 := by linarith [(max_le_iff.mp hm1_zero.le).2]
      simp only [routeDuration_pair, separationInstance]
      rw [max_eq_left (by linarith : 0 ≤ t + 1), max_eq_right (by linarith : t + 1 + 0 + 1 ≤ 10)]
      linarith

private theorem checkerRouteDuration_singleton_eq_two (i : Fin 2) (t₀ : ℝ)
    (ht₀ : IsCheckerFeasibleRouteAt separationInstance [i] t₀)
    (hdur : routeDuration separationInstance [i] t₀ = 2) :
    checkerRouteDuration separationInstance [i] = 2 := by
  apply le_antisymm
  · linarith [checkerRouteDuration_le_of_feasibleAt isWellFormedTDVRPTW_separationInstance ht₀]
  · rw [checkerRouteDuration_def, ite_eq_right (List.cons_ne_nil _ _)]
    refine le_csInf ⟨routeDuration separationInstance [i] t₀, ⟨t₀, ht₀, rfl⟩⟩ ?_
    rintro y ⟨t, _, rfl⟩
    have hmax := le_max_left (t + 1) (separationInstance.windowEarly (some i))
    have hsvc : separationInstance.serviceTime (some i) = 0 := rfl
    have harr : ∀ u, separationInstance.arrival (some i) none u = u + 1 := fun _ ↦ rfl
    have harr0 : separationInstance.arrival none (some i) t = t + 1 := rfl
    simp only [routeDuration_singleton, harr0, hsvc, harr]; linarith

private theorem checkerRouteDuration_singleton_zero_eq_two :
    checkerRouteDuration separationInstance [0] = 2 :=
  checkerRouteDuration_singleton_eq_two 0 0
    ⟨by norm_num [IsCapacityRespected, separationInstance],
      Or.inr ⟨by norm_num [IsDepotDepartureInDomain, separationInstance],
        by norm_num [separationInstance]⟩⟩
    (by norm_num [separationInstance])

private theorem checkerRouteDuration_singleton_one_eq_two :
    checkerRouteDuration separationInstance [1] = 2 :=
  checkerRouteDuration_singleton_eq_two 1 9
    ⟨by norm_num [IsCapacityRespected, separationInstance],
      Or.inr ⟨by norm_num [IsDepotDepartureInDomain, separationInstance],
        by norm_num [separationInstance]⟩⟩
    (by norm_num [separationInstance])

/-- Strict checker dominance on a concrete two-client strict-FIFO TDVRPTW instance: independent
per-route depot-departure optimization strictly reduces schedule duration (`4 < 13`). -/
theorem exists_strict_checker_dominance_two_clients :
    ∃ (inst : TDVRPTWInstance 2) (S : List (List (Fin 2) × ℝ)),
      IsWellFormedTDVRPTW inst ∧ inst.fleetBound = 2 ∧
        (∀ u v, IsStrictFIFOArrival (inst.arrival u v)) ∧
        (∀ u v, Continuous (inst.arrival u v)) ∧
        IsTier1FeasibleSchedule inst S ∧ totalScheduleLateness inst S = 0 ∧
        checkerScheduleDuration inst (S.map Prod.fst) < totalScheduleDuration inst S := by
  refine ⟨separationInstance, unpolishedSplitSchedule, isWellFormedTDVRPTW_separationInstance,
    rfl, isStrictFIFOArrival_separationInstance, continuous_separationInstance_arrival, ?_⟩
  rcases unpolishedSplitSchedule_stats with ⟨hfeas, hlate, hdur⟩
  have hchk : checkerScheduleDuration separationInstance (unpolishedSplitSchedule.map Prod.fst) =
      4 := by
    simp [unpolishedSplitSchedule, checkerRouteDuration_singleton_zero_eq_two,
      checkerRouteDuration_singleton_one_eq_two]
    norm_num
  exact ⟨hfeas, hlate, by linarith⟩

/-- Strict non-equivalence of native Tier-1 duration and authoritative MAMUT checker duration on a
concrete two-client strict-FIFO TDVRPTW instance: schedules `S₁, S₂` strictly invert order (`10 <
13` in Tier-1 duration and `tier1LexObjective`, while `4 < 10` in `checkerScheduleDuration`). -/
theorem exists_tier1_checker_order_inversion_two_clients :
    ∃ (inst : TDVRPTWInstance 2) (S₁ S₂ : List (List (Fin 2) × ℝ)),
      IsWellFormedTDVRPTW inst ∧ inst.fleetBound = 2 ∧
        (∀ u v, IsStrictFIFOArrival (inst.arrival u v)) ∧
        (∀ u v, Continuous (inst.arrival u v)) ∧
        IsTier1FeasibleSchedule inst S₁ ∧ IsTier1FeasibleSchedule inst S₂ ∧
        totalScheduleLateness inst S₁ = 0 ∧ totalScheduleLateness inst S₂ = 0 ∧
        tier1LexObjective inst S₁ < tier1LexObjective inst S₂ ∧
        totalScheduleDuration inst S₁ < totalScheduleDuration inst S₂ ∧
        checkerScheduleDuration inst (S₂.map Prod.fst) <
          checkerScheduleDuration inst (S₁.map Prod.fst) := by
  refine ⟨separationInstance, coupledSingleRouteSchedule, unpolishedSplitSchedule,
    isWellFormedTDVRPTW_separationInstance, rfl, isStrictFIFOArrival_separationInstance,
    continuous_separationInstance_arrival, ?_⟩
  rcases coupledSingleRouteSchedule_stats with ⟨hfeas₁, hlate₁, hdur₁⟩
  rcases unpolishedSplitSchedule_stats with ⟨hfeas₂, hlate₂, hdur₂⟩
  have hchk₁ :
      checkerScheduleDuration separationInstance (coupledSingleRouteSchedule.map Prod.fst) = 10 :=
    by simp [coupledSingleRouteSchedule, checkerRouteDuration_coupled_eq_ten]
  have hchk₂ :
      checkerScheduleDuration separationInstance (unpolishedSplitSchedule.map Prod.fst) = 4 := by
    simp [unpolishedSplitSchedule, checkerRouteDuration_singleton_zero_eq_two,
      checkerRouteDuration_singleton_one_eq_two]
    norm_num
  refine ⟨hfeas₁, hfeas₂, hlate₁, hlate₂, ?_, by linarith, by linarith⟩
  rw [tier1LexObjective_lt_iff]
  exact Or.inr ⟨by linarith, by linarith⟩

end Papers.arxiv_2608_10079
