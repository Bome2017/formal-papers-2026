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

public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2607_16891.Defs
public import Papers.arxiv_2607_16891.CertifiedGaps
public import Papers.arxiv_2607_16891.FluidLP
public import Papers.arxiv_2607_16891.FleetCoupling

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Occupancy Tracking for `runDualPricePolicy`

This module formalizes Appendix A.5 (Lemma 9, Eqs. (17)–(21)) of Aswin
Chandrasekaran, *"Certified-Gap Dual-Price Policies for Real-Time Truckload Bid Acceptance with
Relocating, Clock-Constrained Resources"* (`arXiv:2607.16891v1`), using standard Lean axioms only.

All results are proved directly for the executable online policy `runDualPricePolicy` acting on a
realized `(A2)` `FleetScenario` built via `FleetScenario.ofClockModel`:
* **Part 1**: `ArrivalStream`, `streamLoad`, `streamInitState`, `streamRewardFn`,
  `streamToScenario`, and clock/feasibility/trajectory invariants.
* **Part 2**: `streamLaneArrivals`, `planLaneDispatches`, `planStepAt`, `planIdleCount`,
  `planIdleCountBefore`, and exact flow-balance identities (`planIdleCount_eq_flow_balance`).
* **Part 3**: `streamDualPricePolicy`, `occupancyDeviation`, served-cell thinning bounds, and
  Lemma 9 (`occupancy_tracking_runDualPricePolicy`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_16891

/-! ### Private Finset and Summation Helpers -/

private lemma sum_ite_one_eq_card {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ a : α, if p a then (1 : ℝ) else 0) = ((Finset.univ.filter p).card : ℝ) := by
  simp [Finset.sum_boole]

private lemma sum_fin_lt_succ_split {N : ℕ} (f : Fin N → ℝ) (j : Fin N) :
    (∑ i : Fin N, if i.val < j.succ.val then f i else 0) =
      (∑ i : Fin N, if i.val < j.castSucc.val then f i else 0) + f j := by
  have hstep : (∑ i : Fin N, if i = j then f i else 0) = f j := by
    rw [Finset.sum_eq_single j] <;> simp_all
  rw [← hstep, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hlt : i.val < j.val
  · have hne : i ≠ j := fun heq ↦ by subst heq; omega
    simp [Fin.val_castSucc, Fin.val_succ, hlt, Nat.lt_succ_of_lt hlt, hne]
  · by_cases heq : i = j
    · subst heq; simp [Fin.val_castSucc, Fin.val_succ]
    · have hnot : ¬(i.val < j.val + 1) := fun h1 ↦ heq (Fin.ext (by omega))
      simp [Fin.val_castSucc, Fin.val_succ, hlt, heq, hnot]

private lemma sum_group_by {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (f : α → ℝ) :
    (∑ a : α, f a) = ∑ b : β, ∑ a : α, if g a = b then f a else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_eq_single (g a)] <;> simp_all [Ne.symm]

private lemma sum_market_lane {M L : Type*} [Fintype M] [DecidableEq M] [Fintype L]
    (v : M → ℝ) (p : L → M) (g : L → ℝ) :
    (∑ m : M, v m * ∑ l : L, if p l = m then g l else 0) = ∑ l : L, v (p l) * g l := by
  have h : (∑ m : M, v m * ∑ l : L, if p l = m then g l else 0) =
      ∑ m : M, ∑ l : L, if p l = m then v m * g l else 0 := Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_eq_single (p l)] <;> simp_all [Ne.symm]

private lemma sum_market_netflow_eq {M L : Type*} [Fintype M] [DecidableEq M] [Fintype L]
    (v : M → ℝ) (dest orig : L → M) (c : M → ℝ) (g : L → ℝ) :
    (∑ m : M, v m * (c m + (∑ l : L, if dest l = m then g l else 0) -
        ∑ l : L, if orig l = m then g l else 0)) =
      (∑ m : M, v m * c m) + ∑ l : L, (v (dest l) - v (orig l)) * g l := by
  have hmul : ∀ m : M, v m * (c m + (∑ l : L, if dest l = m then g l else 0) -
      ∑ l : L, if orig l = m then g l else 0) = v m * c m +
        v m * (∑ l : L, if dest l = m then g l else 0) -
        v m * (∑ l : L, if orig l = m then g l else 0) := fun _ ↦ by ring
  simp_rw [hmul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_market_lane v dest, sum_market_lane v orig]
  have hsub : (∑ l : L, v (dest l) * g l) - (∑ l : L, v (orig l) * g l) =
      ∑ l : L, (v (dest l) - v (orig l)) * g l := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma card_sub_of_disjoint_union {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hdisj : Disjoint B A) (hunion : B ∪ A = C) :
    (A.card : ℝ) = (C.card : ℝ) - (B.card : ℝ) := by
  have h : (B.card : ℝ) + (A.card : ℝ) = (C.card : ℝ) := by
    exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
  linarith

private lemma sum_jointAssignInd_ite {K N : ℕ} (π : JointPlan K N) (i : Fin N) (c : ℝ) :
    (∑ k : Fin K, if jointAssignInd π k i = true then c else 0) =
      if (π i).isSome then c else 0 := by
  cases h : π i with
  | none => simp [jointAssignInd_eq_true_iff, h]
  | some k₀ =>
      have hrew : (∑ k : Fin K, if jointAssignInd π k i = true then c else 0) =
          ∑ k : Fin K, if k = k₀ then c else 0 := Finset.sum_congr rfl fun _ _ ↦ by
        simp only [jointAssignInd_eq_true_iff, h, Option.some.injEq]
        exact if_congr eq_comm rfl rfl
      rw [hrew]; simp

private lemma abs_flow_balance_diff_le {M L : Type*} [DecidableEq M] [Fintype L]
    {initC initF : ℝ} {inP inF outP outF : L → ℝ} {dest orig : L → M}
    (m : M) {initErr B : ℝ} (hB : 0 ≤ B) (hinit : |initC - initF| ≤ initErr)
    (hin : ∀ l : L, dest l = m → |inP l - inF l| ≤ B)
    (hout : ∀ l : L, orig l = m → |outP l - outF l| ≤ B) :
    |(initC + (∑ l : L, if dest l = m then inP l else 0) -
        ∑ l : L, if orig l = m then outP l else 0) -
      (initF + (∑ l : L, if dest l = m then inF l else 0) -
        ∑ l : L, if orig l = m then outF l else 0)| ≤
      2 * (Fintype.card L : ℝ) * B + initErr := by
  have hsub : ∀ (p : L → M) (f g : L → ℝ),
      (∑ l : L, if p l = m then f l else 0) - (∑ l : L, if p l = m then g l else 0) =
        ∑ l : L, if p l = m then f l - g l else 0 := fun _ _ _ ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hbd : ∀ (p : L → M) (f g : L → ℝ), (∀ l, p l = m → |f l - g l| ≤ B) →
      |∑ l : L, if p l = m then f l - g l else 0| ≤ (Fintype.card L : ℝ) * B := fun p f g hf ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun l _ ↦ by
      split_ifs with h <;> [exact hf l h; simpa using hB]).trans_eq (by simp)
  have h1 := hsub dest inP inF; have h2 := hsub orig outP outF
  have hin_bd := hbd dest inP inF hin; have hout_bd := hbd orig outP outF hout
  rw [show (initC + (∑ l : L, if dest l = m then inP l else 0) -
        ∑ l : L, if orig l = m then outP l else 0) -
      (initF + (∑ l : L, if dest l = m then inF l else 0) -
        ∑ l : L, if orig l = m then outF l else 0) = (initC - initF) +
      (∑ l : L, if dest l = m then inP l - inF l else 0) -
      ∑ l : L, if orig l = m then outP l - outF l else 0 by linarith]
  linarith [abs_sub ((initC - initF) + ∑ l : L, if dest l = m then inP l - inF l else 0)
      (∑ l : L, if orig l = m then outP l - outF l else 0),
    abs_add_le (initC - initF) (∑ l : L, if dest l = m then inP l - inF l else 0)]

/-! ### Part 1: Realized `(A2)` Arrival Stream and Clock-Model `FleetScenario` -/

section ArrivalStreamModel

/-- A realized evaluation stream of `N` chronologically ordered load arrivals on `[0, T)` over
market space `M` and lane set `L`. -/
@[ext]
structure ArrivalStream (M L : Type*) (T N : ℕ) where
  /-- Strictly increasing arrival timestamps `t_0 < t_1 < ... < t_{N-1}` in `[0, T)`. -/
  time : Fin N → ℝ
  /-- Strict chronological ordering of arrivals (simple-jump continuous-time stream). -/
  strictMono_time : StrictMono time
  /-- Every arrival occurs inside `[0, T)`. -/
  time_mem : ∀ i : Fin N, 0 ≤ time i ∧ time i < (T : ℝ)
  /-- Lane index `l_i ∈ L` of arrival `i`. -/
  lane : Fin N → L
  /-- Hour bin `h_i ∈ Fin T` containing arrival `i`. -/
  hour : Fin N → Fin T
  /-- Arrival `i` falls at or after the start of its hour bin `h_i`. -/
  hour_le_time : ∀ i : Fin N, ((hour i).val : ℝ) ≤ time i
  /-- Arrival `i` falls strictly before the end of its hour bin `h_i + 1`. -/
  time_lt_hour_succ : ∀ i : Fin N, time i < ((hour i).val + 1 : ℝ)
  /-- Realized profit `r_i` of arrival `i`. -/
  reward : Fin N → ℝ

variable {M L : Type*} {T K N : ℕ}

/-- An arrival belongs to hour bin `h` if and only if its timestamp lies in `[h, h + 1)`. -/
theorem arrivalStream_hour_eq_iff (stream : ArrivalStream M L T N) (i : Fin N) (h : Fin T) :
    stream.hour i = h ↔
      ((h.val : ℝ) ≤ stream.time i ∧ stream.time i < ((h.val : ℝ) + 1)) := by
  constructor
  · rintro rfl; exact ⟨stream.hour_le_time i, stream.time_lt_hour_succ i⟩
  · rintro ⟨hle, hlt⟩
    have hn1 : h.val < (stream.hour i).val + 1 :=
      Nat.cast_lt (α := ℝ).mp (by push_cast; linarith [stream.time_lt_hour_succ i])
    have hn2 : (stream.hour i).val < h.val + 1 :=
      Nat.cast_lt (α := ℝ).mp (by push_cast; linarith [stream.hour_le_time i])
    exact Fin.ext (by omega)

/-- Load tender for arrival `i` under rest-inclusive `(A2)` occupation times. -/
def streamLoad (net : FluidNetworkData M L T) (stream : ArrivalStream M L T N)
    (i : Fin N) : LoadTender M where
  arrivalTime := stream.time i
  origin := net.origin (stream.lane i)
  dest := net.dest (stream.lane i)
  pickupDeadline := stream.time i
  travelTime := (net.occTime (stream.lane i) : ℝ)
  driveRequired := 0
  dutyRequired := 0
  baseReward := stream.reward i

@[simp, grind =] theorem streamLoad_arrivalTime (net : FluidNetworkData M L T)
    (s : ArrivalStream M L T N) (i : Fin N) : (streamLoad net s i).arrivalTime = s.time i := by rfl
@[simp, grind =] theorem streamLoad_origin (net : FluidNetworkData M L T)
    (s : ArrivalStream M L T N) (i : Fin N) :
    (streamLoad net s i).origin = net.origin (s.lane i) := by rfl
@[simp, grind =] theorem streamLoad_dest (net : FluidNetworkData M L T)
    (s : ArrivalStream M L T N) (i : Fin N) :
    (streamLoad net s i).dest = net.dest (s.lane i) := by rfl
@[simp, grind =] theorem streamLoad_pickupDeadline (net : FluidNetworkData M L T)
    (s : ArrivalStream M L T N) (i : Fin N) :
    (streamLoad net s i).pickupDeadline = s.time i := by rfl
@[simp, grind =] theorem streamLoad_travelTime (net : FluidNetworkData M L T)
    (s : ArrivalStream M L T N) (i : Fin N) :
    (streamLoad net s i).travelTime = (net.occTime (s.lane i) : ℝ) := by rfl
@[simp, grind =] theorem streamLoad_driveRequired (net : FluidNetworkData M L T)
    (s : ArrivalStream M L T N) (i : Fin N) : (streamLoad net s i).driveRequired = 0 := by rfl
@[simp, grind =] theorem streamLoad_dutyRequired (net : FluidNetworkData M L T)
    (s : ArrivalStream M L T N) (i : Fin N) : (streamLoad net s i).dutyRequired = 0 := by rfl
@[simp, grind =] theorem streamLoad_baseReward (net : FluidNetworkData M L T)
    (s : ArrivalStream M L T N) (i : Fin N) : (streamLoad net s i).baseReward = s.reward i := by rfl

/-- Distinct arrivals produce distinct load tenders because arrival timestamps are strictly
monotone. -/
theorem streamLoad_injective (net : FluidNetworkData M L T) (stream : ArrivalStream M L T N) :
    Function.Injective (streamLoad net stream) := fun _ _ hij ↦
  stream.strictMono_time.injective (congrArg LoadTender.arrivalTime hij)

/-- Initial resource state for truck `k` placed in market `initMarket k` at time `0` with full
benchmark 11/14 HOS clocks. -/
def streamInitState (initMarket : Fin K → M) (k : Fin K) : ResourceState M where
  market := initMarket k
  nextAvail := 0
  driveClock := 11
  dutyClock := 14

@[simp, grind =] theorem streamInitState_market (im : Fin K → M) (k : Fin K) :
    (streamInitState im k).market = im k := by rfl
@[simp, grind =] theorem streamInitState_nextAvail (im : Fin K → M) (k : Fin K) :
    (streamInitState im k).nextAvail = 0 := by rfl
@[simp, grind =] theorem streamInitState_driveClock (im : Fin K → M) (k : Fin K) :
    (streamInitState im k).driveClock = 11 := by rfl
@[simp, grind =] theorem streamInitState_dutyClock (im : Fin K → M) (k : Fin K) :
    (streamInitState im k).dutyClock = 14 := by rfl

/-- Realized reward function on the clock-model scenario recovering `stream.reward i` on
`streamLoad net stream i`. -/
def streamRewardFn (net : FluidNetworkData M L T) (stream : ArrivalStream M L T N) :
    ResourceState M → LoadTender M → ℝ := by
  classical
  exact fun _ l ↦
    if h : ∃ i : Fin N, streamLoad net stream i = l then stream.reward h.choose else 0

@[simp] theorem streamRewardFn_streamLoad (net : FluidNetworkData M L T)
    (stream : ArrivalStream M L T N) (x : ResourceState M) (i : Fin N) :
    streamRewardFn net stream x (streamLoad net stream i) = stream.reward i := by
  classical
  have hex : ∃ j : Fin N, streamLoad net stream j = streamLoad net stream i := ⟨i, rfl⟩
  simp only [streamRewardFn, hex, dite_true]
  rw [streamLoad_injective net stream hex.choose_spec]

/-- Realized `(A2)` `FleetScenario` constructed directly from `FleetScenario.ofClockModel`. -/
def streamToScenario (net : FluidNetworkData M L T) (initMarket : Fin K → M)
    (stream : ArrivalStream M L T N) : FleetScenario M K N :=
  FleetScenario.ofClockModel (streamInitState initMarket) (streamLoad net stream)
    (fun _ ↦ 0) (streamRewardFn net stream) net.omega net.termVal

theorem streamToScenario_def (net : FluidNetworkData M L T) (im : Fin K → M)
    (s : ArrivalStream M L T N) :
    streamToScenario net im s = FleetScenario.ofClockModel (streamInitState im)
      (streamLoad net s) (fun _ ↦ 0) (streamRewardFn net s) net.omega net.termVal := by rfl

@[simp] theorem streamToScenario_initState (net : FluidNetworkData M L T) (im : Fin K → M)
    (s : ArrivalStream M L T N) : (streamToScenario net im s).initState = streamInitState im := by
  rw [streamToScenario_def]; exact FleetScenario.ofClockModel_initState _ _ _ _ _ _
@[simp] theorem streamToScenario_loads (net : FluidNetworkData M L T) (im : Fin K → M)
    (s : ArrivalStream M L T N) : (streamToScenario net im s).loads = streamLoad net s := by
  rw [streamToScenario_def]; exact FleetScenario.ofClockModel_loads _ _ _ _ _ _
@[simp] theorem streamToScenario_feasible (net : FluidNetworkData M L T) (im : Fin K → M)
    (s : ArrivalStream M L T N) : (streamToScenario net im s).feasible = IsStateFeasible := by
  rw [streamToScenario_def]; exact FleetScenario.ofClockModel_feasible _ _ _ _ _ _
@[simp] theorem streamToScenario_serviceStep (net : FluidNetworkData M L T) (im : Fin K → M)
    (s : ArrivalStream M L T N) :
    (streamToScenario net im s).serviceStep = fun x l ↦ relocateState x l 0 := by
  rw [streamToScenario_def]; exact FleetScenario.ofClockModel_serviceStep _ _ _ _ _ _
@[simp] theorem streamToScenario_idleStep (net : FluidNetworkData M L T) (im : Fin K → M)
    (s : ArrivalStream M L T N) : (streamToScenario net im s).idleStep = fun x _ ↦ x := by
  rw [streamToScenario_def]; exact FleetScenario.ofClockModel_idleStep _ _ _ _ _ _
@[simp] theorem streamToScenario_reward (net : FluidNetworkData M L T) (im : Fin K → M)
    (s : ArrivalStream M L T N) : (streamToScenario net im s).reward = streamRewardFn net s := by
  rw [streamToScenario_def]; exact FleetScenario.ofClockModel_reward _ _ _ _ _ _
@[simp] theorem streamToScenario_omega (net : FluidNetworkData M L T) (im : Fin K → M)
    (s : ArrivalStream M L T N) : (streamToScenario net im s).omega = net.omega := by
  rw [streamToScenario_def]; exact FleetScenario.ofClockModel_omega _ _ _ _ _ _
@[simp] theorem streamToScenario_termVal (net : FluidNetworkData M L T) (im : Fin K → M)
    (s : ArrivalStream M L T N) : (streamToScenario net im s).termVal = net.termVal := by
  rw [streamToScenario_def]; exact FleetScenario.ofClockModel_termVal _ _ _ _ _ _

/-- Under rest-inclusive `(A2)` occupation times, every truck's drive clock stays at `11`. -/
theorem resourceTrajectory_driveClock_eq (net : FluidNetworkData M L T)
    (initMarket : Fin K → M) (stream : ArrivalStream M L T N) (k : Fin K)
    (a : Fin N → Bool) (s : Fin (N + 1)) :
    (resourceTrajectory (streamToScenario net initMarket stream) k a s).driveClock = 11 := by
  induction s using Fin.induction with
  | zero => simp
  | succ i ih => rw [resourceTrajectory_succ]; split_ifs <;> simp [ih]

/-- Under rest-inclusive `(A2)` occupation times, every truck's duty clock stays at `14`. -/
theorem resourceTrajectory_dutyClock_eq (net : FluidNetworkData M L T)
    (initMarket : Fin K → M) (stream : ArrivalStream M L T N) (k : Fin K)
    (a : Fin N → Bool) (s : Fin (N + 1)) :
    (resourceTrajectory (streamToScenario net initMarket stream) k a s).dutyClock = 14 := by
  induction s using Fin.induction with
  | zero => simp
  | succ i ih => rw [resourceTrajectory_succ]; split_ifs <;> simp [ih]

/-- For any state with renewed HOS clocks `(11, 14)`, feasibility for arrival `i` reduces to
being located in the origin market and available by `stream.time i`. -/
theorem isStateFeasible_streamLoad_iff (net : FluidNetworkData M L T)
    (initMarket : Fin K → M) (stream : ArrivalStream M L T N) (x : ResourceState M)
    (hdr : x.driveClock = 11) (hdu : x.dutyClock = 14) (i : Fin N) :
    (streamToScenario net initMarket stream).feasible x
        ((streamToScenario net initMarket stream).loads i) ↔
      x.market = net.origin (stream.lane i) ∧ x.nextAvail ≤ stream.time i := by
  simp only [streamToScenario_feasible, streamToScenario_loads, isStateFeasible_iff,
    streamLoad_origin, streamLoad_pickupDeadline, streamLoad_driveRequired,
    streamLoad_dutyRequired, hdr, hdu]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, by norm_num, by norm_num⟩⟩

/-- Whenever single-resource plan `a` is feasible and serves arrival `i`, truck `k` is in the
origin market with `nextAvail ≤ stream.time i` before service and transitions to
`(net.dest (stream.lane i), stream.time i + occTime)`. -/
theorem resourceTrajectory_nextAvail_le_of_feasible (net : FluidNetworkData M L T)
    (initMarket : Fin K → M) (stream : ArrivalStream M L T N) (k : Fin K)
    {a : Fin N → Bool} (ha : IsFeasibleResourcePlan (streamToScenario net initMarket stream) k a)
    {i : Fin N} (hai : a i = true) :
    (resourceTrajectory (streamToScenario net initMarket stream) k a i.castSucc).market =
        net.origin (stream.lane i) ∧
      (resourceTrajectory (streamToScenario net initMarket stream) k a i.castSucc).nextAvail ≤
        stream.time i ∧
      (resourceTrajectory (streamToScenario net initMarket stream) k a i.succ).market =
        net.dest (stream.lane i) ∧
      (resourceTrajectory (streamToScenario net initMarket stream) k a i.succ).nextAvail =
        stream.time i + (net.occTime (stream.lane i) : ℝ) := by
  have hfeas := (isFeasibleResourcePlan_iff _ _ _).1 ha i hai
  rw [isStateFeasible_streamLoad_iff net initMarket stream _
      (resourceTrajectory_driveClock_eq net initMarket stream k a i.castSucc)
      (resourceTrajectory_dutyClock_eq net initMarket stream k a i.castSucc) i] at hfeas
  refine ⟨hfeas.1, hfeas.2, ?_, ?_⟩
  · rw [resourceTrajectory_succ, hai]; simp
  · rw [resourceTrajectory_succ, hai]; simp [max_eq_right hfeas.2]

/-- Every truck's `nextAvail` timestamp remains nonnegative along any trajectory. -/
theorem resourceTrajectory_nextAvail_nonneg (net : FluidNetworkData M L T)
    (initMarket : Fin K → M) (stream : ArrivalStream M L T N) (k : Fin K)
    (a : Fin N → Bool) (s : Fin (N + 1)) :
    0 ≤ (resourceTrajectory (streamToScenario net initMarket stream) k a s).nextAvail := by
  induction s using Fin.induction with
  | zero => simp
  | succ i ih =>
      rw [resourceTrajectory_succ]; split_ifs
      · simp only [streamToScenario_serviceStep, streamToScenario_loads, relocateState_nextAvail,
          streamLoad_arrivalTime, streamLoad_travelTime, add_zero]
        have hmax : stream.time i ≤
            max (resourceTrajectory (streamToScenario net initMarket stream) k a
              i.castSucc).nextAvail (stream.time i) := le_max_right _ _
        linarith [(stream.time_mem i).1,
          Nat.cast_nonneg (α := ℝ) (net.occTime (stream.lane i)), hmax]
      · simpa using ih

end ArrivalStreamModel

/-! ### Part 2: Exact Flow-Balance Identity (Lemma 9, Step 1, Eq. (18)) -/

section FlowBalance

variable {M L : Type*} {T K N : ℕ}

/-- Cumulative realized arrivals on lane `l` in `[0, t]`. -/
def streamLaneArrivals [DecidableEq L] (s : ArrivalStream M L T N) (l : L) (t : ℝ) : ℝ :=
  ((Finset.univ.filter fun i : Fin N ↦ s.lane i = l ∧ s.time i ≤ t).card : ℝ)
theorem streamLaneArrivals_def [DecidableEq L] (s : ArrivalStream M L T N) (l : L) (t : ℝ) :
    streamLaneArrivals s l t =
      ((Finset.univ.filter fun i : Fin N ↦ s.lane i = l ∧ s.time i ≤ t).card : ℝ) := by rfl

/-- Cumulative realized arrivals on lane `l` strictly before `t` (`[0, t)`). -/
def streamLaneArrivalsLt [DecidableEq L] (s : ArrivalStream M L T N) (l : L) (t : ℝ) : ℝ :=
  ((Finset.univ.filter fun i : Fin N ↦ s.lane i = l ∧ s.time i < t).card : ℝ)
theorem streamLaneArrivalsLt_def [DecidableEq L] (s : ArrivalStream M L T N) (l : L) (t : ℝ) :
    streamLaneArrivalsLt s l t =
      ((Finset.univ.filter fun i : Fin N ↦ s.lane i = l ∧ s.time i < t).card : ℝ) := by rfl

/-- Cumulative dispatches on lane `l` in `[0, t]` under joint plan `π`. -/
def planLaneDispatches [DecidableEq L] (s : ArrivalStream M L T N) (π : JointPlan K N)
    (l : L) (t : ℝ) : ℝ :=
  ((Finset.univ.filter fun i : Fin N ↦ s.lane i = l ∧ s.time i ≤ t ∧ (π i).isSome).card : ℝ)
theorem planLaneDispatches_def [DecidableEq L] (s : ArrivalStream M L T N) (π : JointPlan K N)
    (l : L) (t : ℝ) : planLaneDispatches s π l t =
      ((Finset.univ.filter fun i : Fin N ↦
        s.lane i = l ∧ s.time i ≤ t ∧ (π i).isSome).card : ℝ) := by rfl

/-- Cumulative dispatches on lane `l` strictly before `t` (`[0, t)`) under joint plan `π`. -/
def planLaneDispatchesLt [DecidableEq L] (s : ArrivalStream M L T N) (π : JointPlan K N)
    (l : L) (t : ℝ) : ℝ :=
  ((Finset.univ.filter fun i : Fin N ↦ s.lane i = l ∧ s.time i < t ∧ (π i).isSome).card : ℝ)
theorem planLaneDispatchesLt_def [DecidableEq L] (s : ArrivalStream M L T N) (π : JointPlan K N)
    (l : L) (t : ℝ) : planLaneDispatchesLt s π l t =
      ((Finset.univ.filter fun i : Fin N ↦
        s.lane i = l ∧ s.time i < t ∧ (π i).isSome).card : ℝ) := by rfl

/-- Number of arrivals occurring at or before real time `t`, as a trajectory step `Fin (N + 1)`. -/
def planStepAt (s : ArrivalStream M L T N) (t : ℝ) : Fin (N + 1) :=
  ⟨(Finset.univ.filter fun i : Fin N ↦ s.time i ≤ t).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))⟩
theorem planStepAt_val (s : ArrivalStream M L T N) (t : ℝ) :
    (planStepAt s t).val = (Finset.univ.filter fun i : Fin N ↦ s.time i ≤ t).card := by rfl

private lemma card_fin_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ j.val < m).card = m := by
  have hbij : (Finset.univ.filter fun j : Fin N ↦ j.val < m).card =
      (Finset.univ : Finset (Fin m)).card :=
    Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun k _ ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
  rw [hbij]; simp

/-- Because timestamps are strictly increasing, arrival `i` precedes `planStepAt stream t` if and
only if `stream.time i ≤ t`. -/
theorem lt_planStepAt_iff (stream : ArrivalStream M L T N) (t : ℝ) (i : Fin N) :
    i.val < (planStepAt stream t).val ↔ stream.time i ≤ t := by
  rw [planStepAt_val]
  set S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ stream.time j ≤ t
  constructor
  · intro hlt; by_contra hnot
    have hsub : S ⊆ Finset.univ.filter fun j : Fin N ↦ j.val < i.val := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, stream.strictMono_time.lt_iff_lt.mp
        (lt_of_le_of_lt (Finset.mem_filter.mp hj).2 (lt_of_not_ge hnot))⟩
    have := (Finset.card_le_card hsub).trans_eq (card_fin_lt (le_of_lt i.isLt)); omega
  · intro hle
    have hsub : (Finset.univ.filter fun j : Fin N ↦ j.val < i.val + 1) ⊆ S := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_trans (stream.strictMono_time.monotone
        (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2))) hle⟩
    have := (card_fin_lt i.isLt).symm.trans_le (Finset.card_le_card hsub); omega

/-- State of truck `k` at real time `t` under joint plan `π`. -/
def planStateAt (sc : FleetScenario M K N) (s : ArrivalStream M L T N) (π : JointPlan K N)
    (t : ℝ) (k : Fin K) : ResourceState M :=
  resourceTrajectory sc k (jointAssignInd π k) (planStepAt s t)
theorem planStateAt_def (sc : FleetScenario M K N) (s : ArrivalStream M L T N) (π : JointPlan K N)
    (t : ℝ) (k : Fin K) :
    planStateAt sc s π t k = resourceTrajectory sc k (jointAssignInd π k) (planStepAt s t) := by rfl

/-- Number of idle trucks in market `m` at real time `t` under joint plan `π`. -/
def planIdleCount [DecidableEq M] (net : FluidNetworkData M L T) (im : Fin K → M)
    (s : ArrivalStream M L T N) (π : JointPlan K N) (m : M) (t : ℝ) : ℝ :=
  ((Finset.univ.filter fun k : Fin K ↦
    (planStateAt (streamToScenario net im s) s π t k).market = m ∧
    (planStateAt (streamToScenario net im s) s π t k).nextAvail ≤ t).card : ℝ)
theorem planIdleCount_def [DecidableEq M] (net : FluidNetworkData M L T) (im : Fin K → M)
    (s : ArrivalStream M L T N) (π : JointPlan K N) (m : M) (t : ℝ) :
    planIdleCount net im s π m t = ((Finset.univ.filter fun k : Fin K ↦
      (planStateAt (streamToScenario net im s) s π t k).market = m ∧
      (planStateAt (streamToScenario net im s) s π t k).nextAvail ≤ t).card : ℝ) := by rfl

/-- Number of idle trucks in market `m` immediately before arrival `j` under joint plan `π`. -/
def planIdleCountBefore [DecidableEq M] (net : FluidNetworkData M L T) (im : Fin K → M)
    (s : ArrivalStream M L T N) (π : JointPlan K N) (m : M) (j : Fin N) : ℝ :=
  ((Finset.univ.filter fun k : Fin K ↦
    (resourceTrajectory (streamToScenario net im s) k (jointAssignInd π k) j.castSucc).market = m ∧
    (resourceTrajectory (streamToScenario net im s) k (jointAssignInd π k)
      j.castSucc).nextAvail ≤ s.time j).card : ℝ)
theorem planIdleCountBefore_def [DecidableEq M] (net : FluidNetworkData M L T) (im : Fin K → M)
    (s : ArrivalStream M L T N) (π : JointPlan K N) (m : M) (j : Fin N) :
    planIdleCountBefore net im s π m j = ((Finset.univ.filter fun k : Fin K ↦
      (resourceTrajectory (streamToScenario net im s) k (jointAssignInd π k)
        j.castSucc).market = m ∧
      (resourceTrajectory (streamToScenario net im s) k (jointAssignInd π k)
        j.castSucc).nextAvail ≤ s.time j).card : ℝ) := by rfl

private lemma single_truck_idle_flow_balance [DecidableEq M] (net : FluidNetworkData M L T)
    (im : Fin K → M) (stream : ArrivalStream M L T N) (k : Fin K)
    {a : Fin N → Bool} (ha : IsFeasibleResourcePlan (streamToScenario net im stream) k a)
    (m : M) {t : ℝ} (ht0 : 0 ≤ t) (s : Fin (N + 1))
    (hs_le : ∀ i : Fin N, i.val < s.val → stream.time i ≤ t) :
    (if (resourceTrajectory (streamToScenario net im stream) k a s).market = m ∧
        (resourceTrajectory (streamToScenario net im stream) k a s).nextAvail ≤ t then
      (1 : ℝ) else 0) =
      (if im k = m then (1 : ℝ) else 0) +
        (∑ i : Fin N, if i.val < s.val then
          (if a i = true ∧ net.dest (stream.lane i) = m ∧
              stream.time i + (net.occTime (stream.lane i) : ℝ) ≤ t then (1 : ℝ) else 0) else 0) -
        ∑ i : Fin N, if i.val < s.val then
          (if a i = true ∧ net.origin (stream.lane i) = m then (1 : ℝ) else 0) else 0 := by
  induction s using Fin.induction with
  | zero => simp [ht0]
  | succ j ih =>
      have hih := ih fun i hi ↦ hs_le i (Nat.lt_succ_of_lt hi)
      rw [sum_fin_lt_succ_split _ j, sum_fin_lt_succ_split _ j]
      cases haj : a j
      · have hsame : resourceTrajectory (streamToScenario net im stream) k a j.succ =
            resourceTrajectory (streamToScenario net im stream) k a j.castSucc := by
          rw [resourceTrajectory_succ, haj]; simp
        rw [hsame]; simp only [Bool.false_eq_true, false_and, ↓reduceIte]; linarith
      · rcases resourceTrajectory_nextAvail_le_of_feasible net im stream k ha haj with
          ⟨hprev_mkt, hprev_av, hnext_mkt, hnext_av⟩
        have hprev_le : (resourceTrajectory (streamToScenario net im stream) k a
            j.castSucc).nextAvail ≤ t := le_trans hprev_av (hs_le j (Nat.lt_succ_self j.val))
        rw [hprev_mkt] at hih; simp only [hprev_le, and_true] at hih
        rw [hnext_mkt, hnext_av]; simp only [true_and]; linarith

private lemma aggregate_idle_flow_balance [DecidableEq M] [Fintype L] [DecidableEq L]
    (net : FluidNetworkData M L T) (im : Fin K → M) (stream : ArrivalStream M L T N)
    {π : JointPlan K N} (hπ : IsFeasibleJointPlan (streamToScenario net im stream) π)
    (m : M) {t : ℝ} (ht0 : 0 ≤ t) (s : Fin (N + 1))
    (hs_le : ∀ i : Fin N, i.val < s.val → stream.time i ≤ t) :
    ((Finset.univ.filter fun k : Fin K ↦
        (resourceTrajectory (streamToScenario net im stream) k (jointAssignInd π k) s).market = m ∧
        (resourceTrajectory (streamToScenario net im stream) k
            (jointAssignInd π k) s).nextAvail ≤ t).card : ℝ) =
      (initCount im m : ℝ) +
        (∑ l : L, if net.dest l = m then
          ((Finset.univ.filter fun i : Fin N ↦ i.val < s.val ∧ stream.lane i = l ∧
            stream.time i + (net.occTime l : ℝ) ≤ t ∧ (π i).isSome).card : ℝ) else 0) -
        ∑ l : L, if net.origin l = m then
          ((Finset.univ.filter fun i : Fin N ↦
            i.val < s.val ∧ stream.lane i = l ∧ (π i).isSome).card : ℝ) else 0 := by
  classical
  have hπ' := (isFeasibleJointPlan_iff _ _).1 hπ
  have hcollapse : ∀ (p : L → Fin N → Prop) [∀ l i, Decidable (p l i)],
      (∑ k : Fin K, ∑ i : Fin N, if i.val < s.val then
        (if jointAssignInd π k i = true ∧ p (stream.lane i) i then (1 : ℝ) else 0) else 0) =
        ∑ l : L, ∑ i : Fin N,
          if stream.lane i = l ∧ i.val < s.val ∧ p l i ∧ (π i).isSome then (1 : ℝ) else 0 := by
    intro p _; rw [Finset.sum_comm]
    have hstep : (∑ i : Fin N, ∑ k : Fin K, if i.val < s.val then
          (if jointAssignInd π k i = true ∧ p (stream.lane i) i then (1 : ℝ) else 0) else 0) =
          ∑ i : Fin N, if i.val < s.val ∧ p (stream.lane i) i ∧ (π i).isSome then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hc : i.val < s.val ∧ p (stream.lane i) i
        · simp only [hc.1, hc.2, ↓reduceIte, and_true, true_and, sum_jointAssignInd_ite]
        · have h0 : ∀ k : Fin K, (if i.val < s.val then
              (if jointAssignInd π k i = true ∧ p (stream.lane i) i then (1 : ℝ) else 0) else 0) =
              0 := fun k ↦ by split_ifs with h1 h2 <;> [exact False.elim (hc ⟨h1, h2.2⟩); rfl; rfl]
          simp only [h0, Finset.sum_const_zero]
          split_ifs with h2 <;> [exact False.elim (hc ⟨h2.1, h2.2.1⟩); rfl]
    rw [hstep, sum_group_by stream.lane]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      by_cases hli : stream.lane i = l
      · subst hli; simp
      · simp [hli]
  rw [← sum_ite_one_eq_card]
  have hsum : (∑ k : Fin K,
        if (resourceTrajectory (streamToScenario net im stream) k
              (jointAssignInd π k) s).market = m ∧
            (resourceTrajectory (streamToScenario net im stream) k
              (jointAssignInd π k) s).nextAvail ≤ t then (1 : ℝ) else 0) =
        (∑ k : Fin K, if im k = m then (1 : ℝ) else 0) +
          (∑ k : Fin K, ∑ i : Fin N, if i.val < s.val then
            (if jointAssignInd π k i = true ∧ net.dest (stream.lane i) = m ∧
                stream.time i + (net.occTime (stream.lane i) : ℝ) ≤ t then (1 : ℝ) else 0)
            else 0) -
          ∑ k : Fin K, ∑ i : Fin N, if i.val < s.val then
            (if jointAssignInd π k i = true ∧ net.origin (stream.lane i) = m then (1 : ℝ) else 0)
            else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦
      single_truck_idle_flow_balance net im stream k (hπ' k) m ht0 s hs_le
  rw [hsum, sum_ite_one_eq_card, ← initCount_def,
    hcollapse (fun l i ↦ net.dest l = m ∧ stream.time i + (net.occTime l : ℝ) ≤ t),
    hcollapse (fun l _ ↦ net.origin l = m)]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hdm : net.dest l = m
    · simp only [hdm, ↓reduceIte, ← sum_ite_one_eq_card]
      exact Finset.sum_congr rfl fun _ _ ↦ if_congr (by tauto) rfl rfl
    · simp [hdm]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hom : net.origin l = m
    · simp only [hom, ↓reduceIte, ← sum_ite_one_eq_card]
      exact Finset.sum_congr rfl fun _ _ ↦ if_congr (by tauto) rfl rfl
    · simp [hom]

/-- Exact flow-balance identity (Lemma 9, Step 1, Eq. (18)): for any feasible joint plan `π` and
real time `t ≥ 0`, the idle truck count in market `m` at time `t` equals the initial count plus
completed inbound dispatches minus cumulative outbound dispatches. -/
theorem planIdleCount_eq_flow_balance [DecidableEq M] [Fintype L] [DecidableEq L]
    (net : FluidNetworkData M L T) (initMarket : Fin K → M) (stream : ArrivalStream M L T N)
    {π : JointPlan K N} (hπ : IsFeasibleJointPlan (streamToScenario net initMarket stream) π)
    (m : M) {t : ℝ} (ht0 : 0 ≤ t) :
    planIdleCount net initMarket stream π m t =
      (initCount initMarket m : ℝ) +
        (∑ l : L, if net.dest l = m then
          planLaneDispatches stream π l (t - (net.occTime l : ℝ)) else 0) -
        ∑ l : L, if net.origin l = m then planLaneDispatches stream π l t else 0 := by
  rw [planIdleCount_def]
  have hagg := aggregate_idle_flow_balance net initMarket stream hπ m ht0 (planStepAt stream t)
    (fun i hi ↦ (lt_planStepAt_iff stream t i).mp hi)
  change ((Finset.univ.filter fun k : Fin K ↦
      (resourceTrajectory (streamToScenario net initMarket stream) k (jointAssignInd π k)
          (planStepAt stream t)).market = m ∧
      (resourceTrajectory (streamToScenario net initMarket stream) k (jointAssignInd π k)
          (planStepAt stream t)).nextAvail ≤ t).card : ℝ) = _
  rw [hagg]; congr 1
  · congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs
    · rw [planLaneDispatches_def]; congr 2; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_planStepAt_iff]
      exact ⟨fun ⟨_, hl, hle, hs⟩ ↦ ⟨hl, by linarith, hs⟩, fun ⟨hl, hle, hs⟩ ↦
        ⟨by linarith [Nat.cast_nonneg (α := ℝ) (net.occTime l)], hl, by linarith, hs⟩⟩
    · rfl
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs
    · rw [planLaneDispatches_def]; congr 2; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_planStepAt_iff]; tauto
    · rfl

/-- Exact pre-arrival flow-balance identity immediately before arrival `j`. -/
theorem planIdleCountBefore_eq_flow_balance [DecidableEq M] [Fintype L] [DecidableEq L]
    (net : FluidNetworkData M L T) (initMarket : Fin K → M) (stream : ArrivalStream M L T N)
    {π : JointPlan K N} (hπ : IsFeasibleJointPlan (streamToScenario net initMarket stream) π)
    (m : M) (j : Fin N) :
    planIdleCountBefore net initMarket stream π m j =
      (initCount initMarket m : ℝ) +
        (∑ l : L, if net.dest l = m then
          ((Finset.univ.filter fun i : Fin N ↦ i < j ∧ stream.lane i = l ∧
            stream.time i + (net.occTime l : ℝ) ≤ stream.time j ∧ (π i).isSome).card : ℝ)
          else 0) -
        ∑ l : L, if net.origin l = m then
          ((Finset.univ.filter fun i : Fin N ↦
            i < j ∧ stream.lane i = l ∧ (π i).isSome).card : ℝ) else 0 := by
  rw [planIdleCountBefore_def,
    aggregate_idle_flow_balance net initMarket stream hπ m (stream.time_mem j).1 j.castSucc
      (fun i hi ↦ le_of_lt (stream.strictMono_time hi))]
  simp only [Fin.val_castSucc, ← Fin.lt_def]

/-- When all lane occupation times are strictly positive, `planIdleCountBefore` rewrites directly
in terms of `planLaneDispatches` and `planLaneDispatchesLt`. -/
theorem planIdleCountBefore_eq_dispatches [DecidableEq M] [Fintype L] [DecidableEq L]
    (net : FluidNetworkData M L T) (initMarket : Fin K → M) (stream : ArrivalStream M L T N)
    (hocc : ∀ l : L, 0 < net.occTime l)
    {π : JointPlan K N} (hπ : IsFeasibleJointPlan (streamToScenario net initMarket stream) π)
    (m : M) (j : Fin N) :
    planIdleCountBefore net initMarket stream π m j =
      (initCount initMarket m : ℝ) +
        (∑ l : L, if net.dest l = m then
          planLaneDispatches stream π l (stream.time j - (net.occTime l : ℝ)) else 0) -
        ∑ l : L, if net.origin l = m then
          planLaneDispatchesLt stream π l (stream.time j) else 0 := by
  rw [planIdleCountBefore_eq_flow_balance net initMarket stream hπ m j]; congr 1
  · congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs
    · rw [planLaneDispatches_def]; congr 2; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hl, hle, hs⟩ ↦ ⟨hl, by linarith, hs⟩, fun ⟨hl, hle, hs⟩ ↦
        ⟨stream.strictMono_time.lt_iff_lt.mp (by linarith [Nat.cast_pos (α := ℝ).mpr (hocc l)]),
          hl, by linarith, hs⟩⟩
    · rfl
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs
    · rw [planLaneDispatchesLt_def]; congr 2; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← stream.strictMono_time.lt_iff_lt]; tauto
    · rfl

end FlowBalance

/-! ### Part 3: Lemma 9 (`\label{lem:track}`, Eqs. (17)–(21)) — Occupancy Tracking -/

section OccupancyTracking

variable {M L : Type*} {T K N : ℕ}

/-- Realized executable dual-price policy `runDualPricePolicy` instantiated on the `(A2)`
clock-model scenario `streamToScenario net initMarket stream`. -/
def streamDualPricePolicy (net : FluidNetworkData M L T) (initMarket : Fin K → M)
    (stream : ArrivalStream M L T N) (lamHat : L → Fin T → ℝ) (What : M → ℕ → ℝ) (eps : ℝ) :
    JointPlan K N :=
  runDualPricePolicy (streamToScenario net initMarket stream)
    (fun i ↦ lamHat (stream.lane i) (stream.hour i)) What
    (fun i ↦ (stream.hour i).val) (fun i ↦ net.occTime (stream.lane i)) eps

theorem streamDualPricePolicy_def (net : FluidNetworkData M L T) (initMarket : Fin K → M)
    (stream : ArrivalStream M L T N) (lamHat : L → Fin T → ℝ) (What : M → ℕ → ℝ) (eps : ℝ) :
    streamDualPricePolicy net initMarket stream lamHat What eps =
      runDualPricePolicy (streamToScenario net initMarket stream)
        (fun i ↦ lamHat (stream.lane i) (stream.hour i)) What
        (fun i ↦ (stream.hour i).val) (fun i ↦ net.occTime (stream.lane i)) eps := by rfl

/-- Total `L¹` fleet occupancy deviation `∑_m |X_m^π(t) - K z_m(t)|` at real time `t`. -/
def occupancyDeviation [Fintype M] [DecidableEq M] [Fintype L] (net : FluidNetworkData M L T)
    (initMarket : Fin K → M) (stream : ArrivalStream M L T N) (u : L → Fin T → ℝ)
    (π : JointPlan K N) (t : ℝ) : ℝ :=
  ∑ m : M, |planIdleCount net initMarket stream π m t - (K : ℝ) * fluidIdleMassCont net u m t|

theorem occupancyDeviation_def [Fintype M] [DecidableEq M] [Fintype L]
    (net : FluidNetworkData M L T) (initMarket : Fin K → M) (stream : ArrivalStream M L T N)
    (u : L → Fin T → ℝ) (π : JointPlan K N) (t : ℝ) :
    occupancyDeviation net initMarket stream u π t =
      ∑ m : M,
        |planIdleCount net initMarket stream π m t - (K : ℝ) * fluidIdleMassCont net u m t| := by
  rfl

private lemma ramp_sub_le {a b c : ℝ} (hab : a ≤ b) :
    0 ≤ max (0 : ℝ) (min 1 (b - c)) - max (0 : ℝ) (min 1 (a - c)) ∧
      max (0 : ℝ) (min 1 (b - c)) - max (0 : ℝ) (min 1 (a - c)) ≤ b - a := by
  have hmax_mono : max (0 : ℝ) (min 1 (a - c)) ≤ max (0 : ℝ) (min 1 (b - c)) :=
    max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have hmin_lip : min (1 : ℝ) (b - c) ≤ min (1 : ℝ) (a - c) + (b - a) := by
    rcases le_total (1 : ℝ) (a - c) with h1 | h1
    · rw [min_eq_left h1]; linarith [min_le_left (1 : ℝ) (b - c)]
    · rw [min_eq_right h1]; linarith [min_le_right (1 : ℝ) (b - c)]
  have hmax_lip : max (0 : ℝ) (min 1 (b - c)) ≤ max (0 : ℝ) (min 1 (a - c)) + (b - a) :=
    max_le (by linarith [le_max_left (0 : ℝ) (min 1 (a - c))])
      (by linarith [le_max_right (0 : ℝ) (min 1 (a - c))])
  exact ⟨by linarith, by linarith⟩

private lemma abs_fluidCumDispatch_sub_le (u : L → Fin T → ℝ) (l : L) {a b : ℝ} (hab : a ≤ b) :
    |fluidCumDispatch u l b - fluidCumDispatch u l a| ≤ (∑ h : Fin T, |u l h|) * (b - a) := by
  rw [fluidCumDispatch_def, fluidCumDispatch_def, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
  have hr := ramp_sub_le (c := (h.val : ℝ)) hab
  rw [show u l h * max 0 (min 1 (b - (h.val : ℝ))) - u l h * max 0 (min 1 (a - (h.val : ℝ))) =
      u l h * (max 0 (min 1 (b - (h.val : ℝ))) - max 0 (min 1 (a - (h.val : ℝ)))) by ring,
    abs_mul, abs_of_nonneg hr.1]
  exact mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _)

/-- Left-limit arrival-concentration bound: uniform concentration of `streamLaneArrivals` on
`[0, T]` transfers automatically to the strict-inequality count `streamLaneArrivalsLt`. -/
theorem abs_streamLaneArrivalsLt_sub_le [DecidableEq L] (net : FluidNetworkData M L T)
    (stream : ArrivalStream M L T N) {aK : ℝ} (haK : 0 ≤ aK)
    (hE1 : ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      |streamLaneArrivals stream l t - (K : ℝ) * fluidCumDispatch net.arrivalRate l t| ≤ aK)
    (l : L) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
    |streamLaneArrivalsLt stream l t - (K : ℝ) * fluidCumDispatch net.arrivalRate l t| ≤ aK := by
  by_cases ht0 : t = 0
  · subst ht0
    have hemp : (Finset.univ.filter fun i : Fin N ↦ stream.lane i = l ∧ stream.time i < 0) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨_, hlt⟩; linarith [(stream.time_mem i).1]
    rw [streamLaneArrivalsLt_def, hemp, Finset.card_empty, Nat.cast_zero,
      fluidCumDispatch_of_nonpos _ _ le_rfl]
    simpa using haK
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    set S_lt : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ stream.time i < t
    let t0 : ℝ := if hne : S_lt.Nonempty then S_lt.sup' hne stream.time else 0
    have ht0_b : 0 ≤ t0 ∧ t0 < t := by
      dsimp only [t0]; split_ifs with hne
      · obtain ⟨i0, hi0, heq⟩ := Finset.exists_mem_eq_sup' hne stream.time
        rw [heq]; exact ⟨(stream.time_mem i0).1, (Finset.mem_filter.mp hi0).2⟩
      · exact ⟨le_rfl, ht_pos⟩
    have hS_le : ∀ i : Fin N, stream.time i < t → stream.time i ≤ t0 := fun i hi ↦ by
      have hmem : i ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hne : S_lt.Nonempty := ⟨i, hmem⟩
      simp only [t0, hne, ↓reduceDIte]; exact Finset.le_sup' stream.time hmem
    by_contra hgt
    set eta :=
      |streamLaneArrivalsLt stream l t - (K : ℝ) * fluidCumDispatch net.arrivalRate l t| - aK
    have heta : 0 < eta := by linarith [lt_of_not_ge hgt]
    set C : ℝ := (K : ℝ) * ∑ h : Fin T, |net.arrivalRate l h|
    have hC0 : 0 ≤ C :=
      mul_nonneg (Nat.cast_nonneg K) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    set delta : ℝ := min ((t - t0) / 2) (eta / (2 * (C + 1)))
    have hdp : 0 < delta := lt_min (by linarith [ht0_b.2]) (div_pos heta (by linarith))
    have hdl : delta < t - t0 := lt_of_le_of_lt (min_le_left _ _) (by linarith [ht0_b.2])
    set t' : ℝ := t - delta
    have ht'_mem : t' ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨by linarith [ht0_b.1], by linarith [ht.2]⟩
    have harr_eq : streamLaneArrivals stream l t' = streamLaneArrivalsLt stream l t := by
      rw [streamLaneArrivals_def, streamLaneArrivalsLt_def]; congr 2; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hl, hle⟩ ↦ ⟨hl, by linarith⟩,
        fun ⟨hl, hlt⟩ ↦ ⟨hl, by linarith [hS_le i hlt]⟩⟩
    have hlip : |(K : ℝ) * fluidCumDispatch net.arrivalRate l t -
        (K : ℝ) * fluidCumDispatch net.arrivalRate l t'| ≤ C * delta := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg K)]
      have hfl := abs_fluidCumDispatch_sub_le net.arrivalRate l (by linarith : t' ≤ t)
      rw [show t - t' = delta by ring] at hfl
      exact (mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg K)).trans_eq (by dsimp only [C]; ring)
    have hCd : C * delta < eta := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC0)
      (by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith)
    have hE1_t' := hE1 l t' ht'_mem; rw [harr_eq] at hE1_t'
    have htri := abs_sub
      (streamLaneArrivalsLt stream l t - (K : ℝ) * fluidCumDispatch net.arrivalRate l t')
      ((K : ℝ) * fluidCumDispatch net.arrivalRate l t -
        (K : ℝ) * fluidCumDispatch net.arrivalRate l t')
    rw [show (streamLaneArrivalsLt stream l t - (K : ℝ) * fluidCumDispatch net.arrivalRate l t') -
        ((K : ℝ) * fluidCumDispatch net.arrivalRate l t -
          (K : ℝ) * fluidCumDispatch net.arrivalRate l t') =
        streamLaneArrivalsLt stream l t - (K : ℝ) * fluidCumDispatch net.arrivalRate l t by ring]
      at htri
    linarith

private lemma fluidCumDispatch_sub_hour (u : L → Fin T → ℝ) (l : L) (h : Fin T) {s : ℝ}
    (hs1 : (h.val : ℝ) ≤ s) (hs2 : s ≤ (h.val : ℝ) + 1) :
    fluidCumDispatch u l s - fluidCumDispatch u l (h.val : ℝ) = u l h * (s - (h.val : ℝ)) := by
  rw [fluidCumDispatch_def, fluidCumDispatch_def, ← Finset.sum_sub_distrib, Finset.sum_eq_single h]
  · rw [sub_self, min_eq_right (by norm_num : (0 : ℝ) ≤ 1), max_self,
      min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · intro h' _ hh'
    rcases lt_or_gt_of_ne (fun heq ↦ hh' (Fin.ext heq)) with hlt | hgt
    · have hle1 : ((h'.val + 1 : ℕ) : ℝ) ≤ (h.val : ℝ) := Nat.cast_le.mpr hlt
      push_cast at hle1; rw [min_eq_left (by linarith), min_eq_left (by linarith)]; ring
    · have hle1 : ((h.val + 1 : ℕ) : ℝ) ≤ (h'.val : ℝ) := Nat.cast_le.mpr hgt
      push_cast at hle1
      rw [max_eq_left (le_trans (min_le_right _ _) (by linarith)),
        max_eq_left (le_trans (min_le_right _ _) (by linarith))]; ring
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Cell arrival count tracking bound: on the uniform arrival concentration event `E_1`, realized
arrivals in cell `(l, h)` up to time `s ∈ [0, T]` track `K Λ_l(h) max(0, min(1, s - h))` within
`2 a_K`. -/
theorem abs_cell_arrivals_sub_le [DecidableEq L] (net : FluidNetworkData M L T)
    (stream : ArrivalStream M L T N) {aK : ℝ} (haK : 0 ≤ aK)
    (hE1 : ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      |streamLaneArrivals stream l t - (K : ℝ) * fluidCumDispatch net.arrivalRate l t| ≤ aK)
    (strict : Bool) (l : L) (h : Fin T) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
    |((Finset.univ.filter fun i : Fin N ↦
        stream.lane i = l ∧ stream.hour i = h ∧
        if strict then stream.time i < s else stream.time i ≤ s).card : ℝ) -
      (K : ℝ) * (net.arrivalRate l h * max 0 (min 1 (s - (h.val : ℝ))))| ≤ 2 * aK := by
  have hh_mem : (h.val : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (le_of_lt h.isLt)⟩
  have hh1_mem : ((h.val : ℝ) + 1) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) h.val],
      by have := Nat.cast_le (α := ℝ).mpr h.isLt; push_cast at this; exact this⟩
  have hdt : ∀ x y xf yf : ℝ, |x - xf| ≤ aK → |y - yf| ≤ aK → |(x - y) - (xf - yf)| ≤ 2 * aK :=
    fun x y xf yf h1 h2 ↦ by
      rw [show (x - y) - (xf - yf) = (x - xf) - (y - yf) by ring]
      linarith [abs_sub (x - xf) (y - yf)]
  by_cases hs_low : s < (h.val : ℝ) ∨ (strict = true ∧ s = (h.val : ℝ))
  · have hemp : (Finset.univ.filter fun i : Fin N ↦ stream.lane i = l ∧ stream.hour i = h ∧
        if strict then stream.time i < s else stream.time i ≤ s) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨_, hh, hc⟩
      have hge := ((arrivalStream_hour_eq_iff stream i h).mp hh).1
      rcases hs_low with hlt | ⟨hstr, heq⟩
      · cases strict <;> simp at hc <;> linarith
      · subst hstr; simp at hc; linarith
    have hs_le : s ≤ (h.val : ℝ) := by rcases hs_low with h1 | ⟨_, h2⟩ <;> linarith
    rw [hemp, Finset.card_empty, Nat.cast_zero,
      max_eq_left (le_trans (min_le_right _ _) (by linarith))]
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) haK
  · have hs_ge : (h.val : ℝ) ≤ s := by
      by_contra hlt; exact hs_low (Or.inl (lt_of_not_ge hlt))
    by_cases hs_mid : s < (h.val : ℝ) + 1
    · have hfl : net.arrivalRate l h * max 0 (min 1 (s - (h.val : ℝ))) =
          fluidCumDispatch net.arrivalRate l s -
            fluidCumDispatch net.arrivalRate l (h.val : ℝ) := by
        rw [fluidCumDispatch_sub_hour net.arrivalRate l h hs_ge (le_of_lt hs_mid),
          min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hfl, mul_sub]
      have hcard_le : ((Finset.univ.filter fun i : Fin N ↦ stream.lane i = l ∧ stream.hour i = h ∧
            (if strict then stream.time i < s else stream.time i ≤ s)).card : ℝ) =
          ((Finset.univ.filter fun i : Fin N ↦ stream.lane i = l ∧
            (if strict then stream.time i < s else stream.time i ≤ s)).card : ℝ) -
          streamLaneArrivalsLt stream l (h.val : ℝ) := by
        rw [streamLaneArrivalsLt_def]
        refine card_sub_of_disjoint_union (Finset.disjoint_left.mpr fun i hiB hiA ↦ ?_) ?_
        · linarith [(Finset.mem_filter.mp hiB).2.2,
            ((arrivalStream_hour_eq_iff stream i h).mp (Finset.mem_filter.mp hiA).2.2.1).1]
        · ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            arrivalStream_hour_eq_iff]
          constructor
          · rintro (⟨hl, hlt⟩ | ⟨hl, _, hc⟩)
            · refine ⟨hl, ?_⟩
              cases strict
              · simp; linarith
              · have : (h.val : ℝ) < s :=
                  lt_of_le_of_ne hs_ge (fun heq ↦ hs_low (Or.inr ⟨rfl, heq.symm⟩))
                simp; linarith
            · exact ⟨hl, hc⟩
          · rintro ⟨hl, hc⟩
            by_cases hlt0 : stream.time i < (h.val : ℝ)
            · exact Or.inl ⟨hl, hlt0⟩
            · refine Or.inr ⟨hl, ⟨le_of_not_gt hlt0, ?_⟩, hc⟩
              cases strict <;> simp at hc <;> linarith
      rw [hcard_le]
      cases strict
      · simp only [Bool.false_eq_true, ↓reduceIte, ← streamLaneArrivals_def]
        exact hdt _ _ _ _ (hE1 l s hs)
          (abs_streamLaneArrivalsLt_sub_le net stream haK hE1 l hh_mem)
      · simp only [↓reduceIte, ← streamLaneArrivalsLt_def]
        exact hdt _ _ _ _ (abs_streamLaneArrivalsLt_sub_le net stream haK hE1 l hs)
          (abs_streamLaneArrivalsLt_sub_le net stream haK hE1 l hh_mem)
    · have hs_top : (h.val : ℝ) + 1 ≤ s := le_of_not_gt hs_mid
      have hcard : ((Finset.univ.filter fun i : Fin N ↦ stream.lane i = l ∧ stream.hour i = h ∧
            if strict then stream.time i < s else stream.time i ≤ s).card : ℝ) =
          streamLaneArrivalsLt stream l ((h.val : ℝ) + 1) -
            streamLaneArrivalsLt stream l (h.val : ℝ) := by
        rw [streamLaneArrivalsLt_def, streamLaneArrivalsLt_def]
        refine card_sub_of_disjoint_union (Finset.disjoint_left.mpr fun i hiB hiA ↦ ?_) ?_
        · linarith [(Finset.mem_filter.mp hiB).2.2,
            ((arrivalStream_hour_eq_iff stream i h).mp (Finset.mem_filter.mp hiA).2.2.1).1]
        · ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            arrivalStream_hour_eq_iff]
          exact ⟨fun h1 ↦ h1.elim (fun ⟨hl, hlt⟩ ↦ ⟨hl, by linarith⟩)
              (fun ⟨hl, ⟨_, hlt⟩, _⟩ ↦ ⟨hl, hlt⟩),
            fun ⟨hl, hlt⟩ ↦ by
              by_cases hlt0 : stream.time i < (h.val : ℝ)
              · exact Or.inl ⟨hl, hlt0⟩
              · refine Or.inr ⟨hl, ⟨le_of_not_gt hlt0, hlt⟩, ?_⟩
                cases strict <;> simp <;> linarith⟩
      have hfl : net.arrivalRate l h * max 0 (min 1 (s - (h.val : ℝ))) =
          fluidCumDispatch net.arrivalRate l ((h.val : ℝ) + 1) -
            fluidCumDispatch net.arrivalRate l (h.val : ℝ) := by
        rw [fluidCumDispatch_sub_hour net.arrivalRate l h (by linarith) le_rfl,
          min_eq_left (by linarith), max_eq_right (by norm_num)]; ring
      rw [hcard, hfl, mul_sub]
      exact hdt _ _ _ _ (abs_streamLaneArrivalsLt_sub_le net stream haK hE1 l hh1_mem)
        (abs_streamLaneArrivalsLt_sub_le net stream haK hE1 l hh_mem)

private lemma abs_planDispatches_sub_fluidCumDispatch_aux [DecidableEq L]
    (net : FluidNetworkData M L T) (stream : ArrivalStream M L T N)
    {u : L → Fin T → ℝ} {π : JointPlan K N} {aK : ℝ} (haK : 0 ≤ aK)
    (hpos : ∀ l : L, ∀ h : Fin T, 0 < net.arrivalRate l h)
    (hbin : ∀ l : L, ∀ h : Fin T, u l h = net.arrivalRate l h ∨ u l h = 0)
    (hE1 : ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      |streamLaneArrivals stream l t - (K : ℝ) * fluidCumDispatch net.arrivalRate l t| ≤ aK)
    (strict : Bool) (l : L) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ))
    (hagree : ∀ i : Fin N, (if strict then stream.time i < s else stream.time i ≤ s) →
      ((π i).isSome ↔ u (stream.lane i) (stream.hour i) =
        net.arrivalRate (stream.lane i) (stream.hour i))) :
    |((Finset.univ.filter fun i : Fin N ↦ stream.lane i = l ∧
        (if strict then stream.time i < s else stream.time i ≤ s) ∧ (π i).isSome).card : ℝ) -
      (K : ℝ) * fluidCumDispatch u l s| ≤ 2 * (T : ℝ) * aK := by
  have hsplit :
      ((Finset.univ.filter fun i : Fin N ↦ stream.lane i = l ∧
          (if strict then stream.time i < s else stream.time i ≤ s) ∧ (π i).isSome).card : ℝ) =
        ∑ h : Fin T,
          ((Finset.univ.filter fun i : Fin N ↦ stream.lane i = l ∧ stream.hour i = h ∧
            (if strict then stream.time i < s else stream.time i ≤ s) ∧ (π i).isSome).card :
            ℝ) := by
    rw [← sum_ite_one_eq_card, sum_group_by stream.hour]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← sum_ite_one_eq_card]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hh : stream.hour i = h <;> simp [hh]
  rw [hsplit, fluidCumDispatch_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin T, (2 * aK) := Finset.sum_le_sum fun h _ ↦ by
      rcases hbin l h with hu_eq | hu_zero
      · have hfilt :
            (Finset.univ.filter fun i : Fin N ↦ stream.lane i = l ∧ stream.hour i = h ∧
              (if strict then stream.time i < s else stream.time i ≤ s) ∧ (π i).isSome) =
              Finset.univ.filter fun i : Fin N ↦ stream.lane i = l ∧ stream.hour i = h ∧
                if strict then stream.time i < s else stream.time i ≤ s := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hl, hh, hc, _⟩ ↦ ⟨hl, hh, hc⟩,
            fun ⟨hl, hh, hc⟩ ↦ ⟨hl, hh, hc, (hagree i hc).mpr (by rw [hl, hh]; exact hu_eq)⟩⟩
        rw [hfilt, hu_eq]; exact abs_cell_arrivals_sub_le net stream haK hE1 strict l h hs
      · have hemp :
            (Finset.univ.filter fun i : Fin N ↦ stream.lane i = l ∧ stream.hour i = h ∧
              (if strict then stream.time i < s else stream.time i ≤ s) ∧ (π i).isSome) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          rintro ⟨hl, hh, hc, hsome⟩
          have heq := (hagree i hc).mp hsome; rw [hl, hh] at heq; linarith [hpos l h]
        rw [hemp, Finset.card_empty, Nat.cast_zero, hu_zero]
        simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) haK
    _ = 2 * (T : ℝ) * aK := by simp; ring

/-- Served-cell thinning bound (Lemma 9, Step 2, Eq. (19)) for `planLaneDispatches` (`≤ s`). -/
theorem abs_planLaneDispatches_sub_fluidCumDispatch_le [DecidableEq L]
    (net : FluidNetworkData M L T) (stream : ArrivalStream M L T N)
    {u : L → Fin T → ℝ} {π : JointPlan K N} {aK : ℝ} (haK : 0 ≤ aK)
    (hpos : ∀ l : L, ∀ h : Fin T, 0 < net.arrivalRate l h)
    (hbin : ∀ l : L, ∀ h : Fin T, u l h = net.arrivalRate l h ∨ u l h = 0)
    (hE1 : ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      |streamLaneArrivals stream l t - (K : ℝ) * fluidCumDispatch net.arrivalRate l t| ≤ aK)
    (l : L) {s : ℝ} (hsT : s ≤ (T : ℝ))
    (hagree : ∀ i : Fin N, stream.time i ≤ s →
      ((π i).isSome ↔ u (stream.lane i) (stream.hour i) =
        net.arrivalRate (stream.lane i) (stream.hour i))) :
    |planLaneDispatches stream π l s - (K : ℝ) * fluidCumDispatch u l (max 0 s)| ≤
      2 * (T : ℝ) * aK := by
  by_cases hs0 : s < 0
  · have hemp : (Finset.univ.filter fun i : Fin N ↦
        stream.lane i = l ∧ stream.time i ≤ s ∧ (π i).isSome) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨_, hle, _⟩; linarith [(stream.time_mem i).1]
    rw [planLaneDispatches_def, hemp, Finset.card_empty, Nat.cast_zero,
      max_eq_left (le_of_lt hs0), fluidCumDispatch_of_nonpos _ _ le_rfl]
    simp only [mul_zero, sub_zero, abs_zero]; positivity
  · have hs_nn : 0 ≤ s := le_of_not_gt hs0
    rw [max_eq_right hs_nn, planLaneDispatches_def]
    simpa using abs_planDispatches_sub_fluidCumDispatch_aux net stream haK hpos hbin hE1 false l
      ⟨hs_nn, hsT⟩ (fun i hi ↦ hagree i (by simpa using hi))

/-- Served-cell thinning bound (Lemma 9, Step 2, Eq. (19)) for `planLaneDispatchesLt` (`< s`). -/
theorem abs_planLaneDispatchesLt_sub_fluidCumDispatch_le [DecidableEq L]
    (net : FluidNetworkData M L T) (stream : ArrivalStream M L T N)
    {u : L → Fin T → ℝ} {π : JointPlan K N} {aK : ℝ} (haK : 0 ≤ aK)
    (hpos : ∀ l : L, ∀ h : Fin T, 0 < net.arrivalRate l h)
    (hbin : ∀ l : L, ∀ h : Fin T, u l h = net.arrivalRate l h ∨ u l h = 0)
    (hE1 : ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      |streamLaneArrivals stream l t - (K : ℝ) * fluidCumDispatch net.arrivalRate l t| ≤ aK)
    (l : L) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ))
    (hagree : ∀ i : Fin N, stream.time i < s →
      ((π i).isSome ↔ u (stream.lane i) (stream.hour i) =
        net.arrivalRate (stream.lane i) (stream.hour i))) :
    |planLaneDispatchesLt stream π l s - (K : ℝ) * fluidCumDispatch u l s| ≤
      2 * (T : ℝ) * aK := by
  rw [planLaneDispatchesLt_def]
  simpa using abs_planDispatches_sub_fluidCumDispatch_aux net stream haK hpos hbin hE1 true l hs
    (fun i hi ↦ hagree i (by simpa using hi))

private lemma mul_fluidIdleMassCont_eq [DecidableEq M] [Fintype L]
    (net : FluidNetworkData M L T) (u : L → Fin T → ℝ) (K : ℕ) (m : M) (t : ℝ) :
    (K : ℝ) * fluidIdleMassCont net u m t =
      (K : ℝ) * net.initMass m +
        (∑ l : L, if net.dest l = m then
          (K : ℝ) * fluidCumDispatch u l (max 0 (t - (net.occTime l : ℝ))) else 0) -
        ∑ l : L, if net.origin l = m then (K : ℝ) * fluidCumDispatch u l t else 0 := by
  rw [fluidIdleMassCont_def]
  have h1 : (K : ℝ) * (∑ l : L, if net.dest l = m then
      fluidCumDispatch u l (max 0 (t - (net.occTime l : ℝ))) else 0) =
      ∑ l : L, if net.dest l = m then
        (K : ℝ) * fluidCumDispatch u l (max 0 (t - (net.occTime l : ℝ))) else 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have h2 : (K : ℝ) * (∑ l : L, if net.origin l = m then fluidCumDispatch u l t else 0) =
      ∑ l : L, if net.origin l = m then (K : ℝ) * fluidCumDispatch u l t else 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  linarith

/-- Lemma 9 (`\label{lem:track}`, Eqs. (17)–(21)): uniform occupancy tracking and zero forced
rejections for the executable online dual-price policy `streamDualPricePolicy` on `E_1 ∩ E_2`. -/
theorem occupancy_tracking_runDualPricePolicy [Fintype M] [DecidableEq M] [Fintype L]
    [DecidableEq L]
    (net : FluidNetworkData M L T) (initMarket : Fin K → M) (stream : ArrivalStream M L T N)
    {u : L → Fin T → ℝ} {d : FluidDualVars M L T} {lamHat : L → Fin T → ℝ}
    {What : M → ℕ → ℝ} {zMin eta delta eps aK initErr : ℝ}
    (hvalid : IsValidFluidNetwork net) (hd : IsFluidDualFeasible net d)
    (hcs : SatisfiesFluidCompSlack net u d) (hsub : IsSubcriticalFluid net u zMin)
    (hsep : ThresholdSeparation net u d eta)
    (hpos : ∀ l : L, ∀ h : Fin T, 0 < net.arrivalRate l h)
    (hE2 : IsGoodTableEvent net d lamHat What delta)
    (hrew : ∀ i : Fin N, |stream.reward i - net.meanReward (stream.lane i) (stream.hour i)| ≤ delta)
    (hmarg_low : 3 * delta ≤ eps) (hmarg_high : 2 * delta + eps < eta)
    (haK : 0 ≤ aK)
    (hE1 : ∀ l : L, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      |streamLaneArrivals stream l t - (K : ℝ) * fluidCumDispatch net.arrivalRate l t| ≤ aK)
    (hinit : (∑ m : M, |(initCount initMarket m : ℝ) - (K : ℝ) * net.initMass m|) ≤ initErr)
    (hbig : 4 * (Fintype.card L : ℝ) * (T : ℝ) * aK + initErr < zMin * (K : ℝ) / 2)
    (hminK : 1 ≤ zMin * (K : ℝ) / 2) :
    let π := streamDualPricePolicy net initMarket stream lamHat What eps
    (∀ i : Fin N,
      (π i).isSome ↔ u (stream.lane i) (stream.hour i) =
        net.arrivalRate (stream.lane i) (stream.hour i)) ∧
    (∀ m : M, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      |planIdleCount net initMarket stream π m t - (K : ℝ) * fluidIdleMassCont net u m t| ≤
        4 * (Fintype.card L : ℝ) * (T : ℝ) * aK + initErr) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      occupancyDeviation net initMarket stream u π t ≤
        4 * (Fintype.card M : ℝ) * (Fintype.card L : ℝ) * (T : ℝ) * aK +
          (Fintype.card M : ℝ) * initErr) ∧
    (∀ m : M, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      zMin * (K : ℝ) / 2 ≤ planIdleCount net initMarket stream π m t) := by
  dsimp only
  set sc := streamToScenario net initMarket stream
  set π := streamDualPricePolicy net initMarket stream lamHat What eps
  have hvalid' := (isValidFluidNetwork_def net).1 hvalid
  have hsub' := (isSubcriticalFluid_def net u zMin).1 hsub
  have hsep' := (thresholdSeparation_def net u d eta).1 hsep
  have hπ_feas : IsFeasibleJointPlan sc π := isFeasibleJointPlan_runDualPricePolicy sc _ _ _ _ _
  have hbin : ∀ l : L, ∀ h : Fin T, u l h = net.arrivalRate l h ∨ u l h = 0 := fun l h ↦
    (hsep'.2 l h).imp And.left And.left
  have hinit_pt : ∀ m : M, |(initCount initMarket m : ℝ) - (K : ℝ) * net.initMass m| ≤ initErr :=
    fun m ↦ le_trans (Finset.single_le_sum
      (f := fun m' : M ↦ |(initCount initMarket m' : ℝ) - (K : ℝ) * net.initMass m'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m)) hinit
  have hagree_prefix : ∀ n : ℕ, ∀ i : Fin N, i.val < n →
      ((π i).isSome ↔ u (stream.lane i) (stream.hour i) =
        net.arrivalRate (stream.lane i) (stream.hour i)) := by
    intro n; induction n with
    | zero => intro _ hi; omega
    | succ n ih =>
        intro j hj
        by_cases hlt : j.val < n
        · exact ih j hlt
        · have hprev : ∀ i : Fin N, stream.time i < stream.time j →
              ((π i).isSome ↔ u (stream.lane i) (stream.hour i) =
                net.arrivalRate (stream.lane i) (stream.hour i)) := fun i hi ↦
            ih i (by have := stream.strictMono_time.lt_iff_lt.mp hi; omega)
          have htj_mem : stream.time j ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
            ⟨(stream.time_mem j).1, le_of_lt (stream.time_mem j).2⟩
          set m := net.origin (stream.lane j)
          have hdev :
              |planIdleCountBefore net initMarket stream π m j -
                  (K : ℝ) * fluidIdleMassCont net u m (stream.time j)| ≤
                4 * (Fintype.card L : ℝ) * (T : ℝ) * aK + initErr := by
            rw [planIdleCountBefore_eq_dispatches net initMarket stream hvalid'.2.1 hπ_feas m j,
              mul_fluidIdleMassCont_eq]
            refine (abs_flow_balance_diff_le (dest := net.dest) (orig := net.origin) m
              (B := 2 * (T : ℝ) * aK) (by positivity) (hinit_pt m)
              (fun l _ ↦ abs_planLaneDispatches_sub_fluidCumDispatch_le net stream haK hpos hbin
                hE1 l (by linarith [htj_mem.2, Nat.cast_nonneg (α := ℝ) (net.occTime l)])
                (fun i hi ↦ hprev i (by linarith [Nat.cast_pos (α := ℝ).mpr (hvalid'.2.1 l)])))
              (fun l _ ↦ abs_planLaneDispatchesLt_sub_fluidCumDispatch_le net stream haK hpos hbin
                hE1 l htj_mem hprev)).trans_eq (by ring)
          have hfl_ge : zMin * (K : ℝ) ≤ (K : ℝ) * fluidIdleMassCont net u m (stream.time j) := by
            linarith [mul_le_mul_of_nonneg_left
              (fluidIdleMassCont_ge_of_discrete (hsub'.2 m) htj_mem.1 htj_mem.2)
              (Nat.cast_nonneg K)]
          have hidle_pos : 0 < planIdleCountBefore net initMarket stream π m j := by
            linarith [(abs_le.mp hdev).1]
          rw [planIdleCountBefore_def] at hidle_pos
          obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (by exact_mod_cast hidle_pos : 0 < _)
          rcases (Finset.mem_filter.mp hk0).2 with ⟨hk0_mkt, hk0_av⟩
          let scoreAccept : Fin N → ResourceState M → Prop := fun t x ↦
            acceptWithMargin (dualPriceScore (sc.reward x (sc.loads t))
              (lamHat (stream.lane t) (stream.hour t)) What (sc.loads t).origin (sc.loads t).dest
              (stream.hour t).val (net.occTime (stream.lane t))) eps
          have hπ_eq : π = runOnlinePolicy sc scoreAccept := by
            dsimp only [π, sc, scoreAccept]; rw [streamDualPricePolicy_def, runDualPricePolicy_def]
          have hk0_feas :
              sc.feasible (onlineFleetState sc scoreAccept j.castSucc k0) (sc.loads j) := by
            rw [onlineFleetState_eq_resourceTrajectory, ← hπ_eq,
              isStateFeasible_streamLoad_iff net initMarket stream _
                (resourceTrajectory_driveClock_eq net initMarket stream k0 _ j.castSucc)
                (resourceTrajectory_dutyClock_eq net initMarket stream k0 _ j.castSucc) j]
            exact ⟨hk0_mkt, hk0_av⟩
          cases hsel : selectBestFeasibleTruck sc.feasible sc.reward
              (onlineFleetState sc scoreAccept j.castSucc) (sc.loads j) with
          | none =>
              exact False.elim (((selectBestFeasibleTruck_spec sc.feasible sc.reward
                (onlineFleetState sc scoreAccept j.castSucc) (sc.loads j)).2.mp hsel k0) hk0_feas)
          | some kStar =>
              have hdec : π j =
                  @ite _ (scoreAccept j (onlineFleetState sc scoreAccept j.castSucc kStar))
                    (Classical.propDecidable _) (some kStar) none := by
                have hrun := runOnlinePolicy_apply sc scoreAccept j
                dsimp only at hrun; rw [hsel] at hrun; simpa [hπ_eq] using hrun
              have hisSome : (π j).isSome ↔
                  scoreAccept j (onlineFleetState sc scoreAccept j.castSucc kStar) := by
                rw [hdec]; split_ifs with hacc <;> simp [hacc]
              rw [hisSome]
              have hscore : scoreAccept j (onlineFleetState sc scoreAccept j.castSucc kStar) =
                  acceptWithMargin (dualPriceScore (stream.reward j)
                    (lamHat (stream.lane j) (stream.hour j)) What (net.origin (stream.lane j))
                    (net.dest (stream.lane j)) (stream.hour j).val
                    (net.occTime (stream.lane j))) eps := by
                dsimp only [scoreAccept]; simp [sc]
              rw [hscore]
              exact decision_agreement_iff_eq_arrivalRate hd hcs hsep hE2
                (hpos (stream.lane j) (stream.hour j)) (hrew j) hmarg_low hmarg_high
  have hagree : ∀ i : Fin N, (π i).isSome ↔
      u (stream.lane i) (stream.hour i) = net.arrivalRate (stream.lane i) (stream.hour i) :=
    fun i ↦ hagree_prefix N i i.isLt
  have hpoint : ∀ m : M, ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
      |planIdleCount net initMarket stream π m t - (K : ℝ) * fluidIdleMassCont net u m t| ≤
        4 * (Fintype.card L : ℝ) * (T : ℝ) * aK + initErr := fun m t ht ↦ by
    rw [planIdleCount_eq_flow_balance net initMarket stream hπ_feas m ht.1,
      mul_fluidIdleMassCont_eq]
    refine (abs_flow_balance_diff_le (dest := net.dest) (orig := net.origin) m
      (B := 2 * (T : ℝ) * aK) (by positivity) (hinit_pt m)
      (fun l _ ↦ abs_planLaneDispatches_sub_fluidCumDispatch_le net stream haK hpos hbin hE1 l
        (by linarith [ht.2, Nat.cast_nonneg (α := ℝ) (net.occTime l)]) (fun i _ ↦ hagree i))
      (fun l _ ↦ by
        simpa [max_eq_right ht.1] using
          abs_planLaneDispatches_sub_fluidCumDispatch_le net stream haK hpos hbin hE1 l ht.2
            (fun i _ ↦ hagree i))).trans_eq (by ring)
  refine ⟨hagree, hpoint, ?_, ?_⟩
  · intro t ht; rw [occupancyDeviation_def]
    calc
      _ ≤ ∑ _ : M, (4 * (Fintype.card L : ℝ) * (T : ℝ) * aK + initErr) :=
        Finset.sum_le_sum fun m _ ↦ hpoint m t ht
      _ = 4 * (Fintype.card M : ℝ) * (Fintype.card L : ℝ) * (T : ℝ) * aK +
            (Fintype.card M : ℝ) * initErr := by simp; ring
  · intro m t ht
    have hmul : zMin * (K : ℝ) ≤ (K : ℝ) * fluidIdleMassCont net u m t := by
      linarith [mul_le_mul_of_nonneg_left
        (fluidIdleMassCont_ge_of_discrete (hsub'.2 m) ht.1 ht.2) (Nat.cast_nonneg K)]
    linarith [(abs_le.mp (hpoint m t ht)).1]

end OccupancyTracking

end Papers.arxiv_2607_16891

end
