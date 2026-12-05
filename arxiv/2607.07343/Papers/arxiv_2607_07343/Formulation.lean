module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswin Chandrasekaran, "Latency-Aware Bid
   Acceptance under Operational Feasibility: A Public Benchmark with Hindsight Ceilings",
   arXiv:2607.07343 (v1), https://arxiv.org/abs/2607.07343v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Problem Formulation, Feasibility Layer, and Service-Failure Regret

This module formalizes the closed-loop truckload bid-acceptance Markov decision process (MDP),
operational feasibility map, reward structure (service-failure penalty L1, terminal fleet value
L2, and daily temporal price-premium window L3), and the feasibility-blind regret identity from
Sections 3 and 4 of `arXiv:2607.07343v1`.

## Main declarations

- `TruckState`, `FleetState`, `LoadTender`, `SystemState`: state and tender representations.
- `feasibilityMap`: deterministic operational feasibility and earliest-availability assignment map.
- `stepReward`, `pricePremiumMultiplier`, `marketValue`, `terminalReward`: v0.3 reward signals.
- `Policy`, `DetPolicy`, `scenarioValue`, `expectedValue`, `optimalValue`: closed-loop objectives.
- `feasibilityAwarePolicy`, `prop_l1_feasibility_blind_regret`: exact regret identity under L1.

## Source correspondence

- Section 3 (`sec:problem`): `TruckState`, `FleetState`, `LoadTender`, `SystemState`,
  `feasibilityMap`, `stepReward`, `terminalReward`, `scenarioValue`, `expectedValue`,
  `optimalValue`.
- Section 4.1 (`prop:l1`): `feasibilityAwarePolicy`, `scenarioValue_feasibilityAware_sub`,
  `prop_l1_feasibility_blind_regret`.
- Section 4.2–4.3: `terminalReward`, `pricePremiumMultiplier`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2607_07343

open MeasureTheory

public section

/-- State of a single truck `u^(k)_t = (ℓ^(k)_t, τ^(k)_t, h^(k)_t, d^(k)_t)`: current market,
next available time, remaining HOS drive-time budget, and remaining HOS duty-time budget. -/
@[ext]
structure TruckState (Market : Type*) where
  /-- Current geographic market of the truck. -/
  market : Market
  /-- Next available time (in hours). -/
  availTime : ℝ
  /-- Remaining HOS drive-time budget (in hours). -/
  driveBudget : ℝ
  /-- Remaining HOS duty-time budget (in hours). -/
  dutyBudget : ℝ

/-- Fleet state `F_t = (u^(1)_t, …, u^(K)_t)` indexed by `Fin K`. -/
abbrev FleetState (Market : Type*) (K : ℕ) := Fin K → TruckState Market

/-- Candidate load tender `ℓ_t = (o, d, p, c_lin, m, τ^p_e, τ^p_l, τ^d_e, τ^d_l, Y^p, Y^d)`. -/
@[ext]
structure LoadTender (Market : Type*) where
  /-- Origin market `o`. -/
  origin : Market
  /-- Destination market `d`. -/
  dest : Market
  /-- Posted price `p` (after any temporal premium). -/
  price : ℝ
  /-- Linehaul cost `c_lin`. -/
  linehaulCost : ℝ
  /-- Linehaul mileage `m`. -/
  mileage : ℝ
  /-- Earliest pickup appointment time `τ^p_e`. -/
  pickupEarliest : ℝ
  /-- Latest pickup appointment time `τ^p_l`. -/
  pickupLatest : ℝ
  /-- Earliest delivery appointment time `τ^d_e`. -/
  deliveryEarliest : ℝ
  /-- Latest delivery appointment time `τ^d_l`. -/
  deliveryLatest : ℝ
  /-- Stochastic yard-delay draw at pickup `Y^p`. -/
  pickupYardDelay : ℝ
  /-- Stochastic yard-delay draw at delivery `Y^d`. -/
  deliveryYardDelay : ℝ

/-- Decision-epoch system state `s_t = (F_t, ℓ_t, t)`. -/
@[ext]
structure SystemState (Market : Type*) (K : ℕ) where
  /-- Current fleet state `F_t`. -/
  fleet : FleetState Market K
  /-- Tendered candidate load `ℓ_t`. -/
  load : LoadTender Market
  /-- Decision timestamp `t` (in hours). -/
  time : ℝ

/-- Operational fleet parameters governing HOS clocks, speed, and cost rates. -/
structure FleetParams (Market : Type*) where
  /-- Deadhead pickup-reach mileage `m^p_dh(o)` for a truck stationed in market `o`. -/
  deadheadMiles : Market → ℝ
  /-- Average commercial driving speed (miles per hour). -/
  speed : ℝ
  /-- Maximum continuous HOS drive-time budget (hours, e.g. 11). -/
  maxDrive : ℝ
  /-- Maximum HOS duty-time window (hours, e.g. 14). -/
  maxDuty : ℝ
  /-- Mandatory off-duty HOS rest reset duration (hours, e.g. 10). -/
  restDuration : ℝ
  /-- Cost per deadhead mile `c_ph`. -/
  deadheadCostPerMile : ℝ
  /-- Per-hour yard-delay cost `c_Y`. -/
  yardCostPerHour : ℝ
  /-- Service-failure penalty `ρ ≥ 0` on infeasible accept. -/
  failurePenalty : ℝ
  /-- Terminal fleet value weight `ω ≥ 0`. -/
  terminalWeight : ℝ
  /-- Terminal state-value scale `σ`. -/
  terminalScale : ℝ

/-- Drive time in hours required to cover `dist` miles at speed `v`. -/
noncomputable def driveHours (v dist : ℝ) : ℝ := dist / v

lemma driveHours_def (v dist : ℝ) : driveHours v dist = dist / v := by
  unfold driveHours; rfl

/-- Simulate a leg of duration `legDrive` starting from `(t, h, d)` with simplified 11/14/10 HOS
rest insertions: if remaining drive or duty budget is insufficient for `legDrive`, a rest reset
of `restDur` hours restores `(maxDrive, maxDuty)` before driving `legDrive`. -/
noncomputable def advanceHosLeg (maxDrive maxDuty restDur t h d legDrive : ℝ) : ℝ × ℝ × ℝ :=
  if legDrive ≤ h ∧ legDrive ≤ d then
    (t + legDrive, h - legDrive, d - legDrive)
  else
    (t + restDur + legDrive, maxDrive - legDrive, maxDuty - legDrive)

lemma advanceHosLeg_def (maxDrive maxDuty restDur t h d legDrive : ℝ) :
    advanceHosLeg maxDrive maxDuty restDur t h d legDrive =
      if legDrive ≤ h ∧ legDrive ≤ d then
        (t + legDrive, h - legDrive, d - legDrive)
      else
        (t + restDur + legDrive, maxDrive - legDrive, maxDuty - legDrive) := by
  unfold advanceHosLeg; rfl

/-- Outcome of evaluating a single candidate truck `u` on load `ℓ`: returns `some (t_p, u')`
containing the pickup arrival time `t_p` and post-delivery truck state `u'` when HOS- and
window-feasible, or `none` otherwise. -/
noncomputable def evalCandidateTruck {Market : Type*} [DecidableEq Market]
    (params : FleetParams Market) (u : TruckState Market) (ℓ : LoadTender Market) :
    Option (ℝ × TruckState Market) :=
  if u.market ≠ ℓ.origin ∨ u.availTime > ℓ.pickupLatest then
    none
  else
    let dhDrive := driveHours params.speed (params.deadheadMiles ℓ.origin)
    let st1 := advanceHosLeg params.maxDrive params.maxDuty params.restDuration
      u.availTime u.driveBudget u.dutyBudget dhDrive
    let tPickupArr := st1.1
    if tPickupArr > ℓ.pickupLatest then
      none
    else
      let tPickupStart := max tPickupArr ℓ.pickupEarliest
      let waitPickup := tPickupStart - tPickupArr
      let tPickupDone := tPickupStart + ℓ.pickupYardDelay
      let dutyAfterPickup := st1.2.2 - (waitPickup + ℓ.pickupYardDelay)
      let lineDrive := driveHours params.speed ℓ.mileage
      let st2 := advanceHosLeg params.maxDrive params.maxDuty params.restDuration
        tPickupDone st1.2.1 dutyAfterPickup lineDrive
      let tDelivArr := st2.1
      if tDelivArr > ℓ.deliveryLatest then
        none
      else
        let tDelivStart := max tDelivArr ℓ.deliveryEarliest
        let waitDeliv := tDelivStart - tDelivArr
        let tDone := tDelivStart + ℓ.deliveryYardDelay
        let dutyDone := st2.2.2 - (waitDeliv + ℓ.deliveryYardDelay)
        if 0 ≤ st2.2.1 ∧ 0 ≤ dutyDone then
          some (tPickupArr,
            { market := ℓ.dest
              availTime := tDone
              driveBudget := st2.2.1
              dutyBudget := dutyDone })
        else
          none

lemma evalCandidateTruck_def {Market : Type*} [DecidableEq Market]
    (params : FleetParams Market) (u : TruckState Market) (ℓ : LoadTender Market) :
    evalCandidateTruck params u ℓ =
      if u.market ≠ ℓ.origin ∨ u.availTime > ℓ.pickupLatest then
        none
      else
        let dhDrive := driveHours params.speed (params.deadheadMiles ℓ.origin)
        let st1 := advanceHosLeg params.maxDrive params.maxDuty params.restDuration
          u.availTime u.driveBudget u.dutyBudget dhDrive
        let tPickupArr := st1.1
        if tPickupArr > ℓ.pickupLatest then
          none
        else
          let tPickupStart := max tPickupArr ℓ.pickupEarliest
          let waitPickup := tPickupStart - tPickupArr
          let tPickupDone := tPickupStart + ℓ.pickupYardDelay
          let dutyAfterPickup := st1.2.2 - (waitPickup + ℓ.pickupYardDelay)
          let lineDrive := driveHours params.speed ℓ.mileage
          let st2 := advanceHosLeg params.maxDrive params.maxDuty params.restDuration
            tPickupDone st1.2.1 dutyAfterPickup lineDrive
          let tDelivArr := st2.1
          if tDelivArr > ℓ.deliveryLatest then
            none
          else
            let tDelivStart := max tDelivArr ℓ.deliveryEarliest
            let waitDeliv := tDelivStart - tDelivArr
            let tDone := tDelivStart + ℓ.deliveryYardDelay
            let dutyDone := st2.2.2 - (waitDeliv + ℓ.deliveryYardDelay)
            if 0 ≤ st2.2.1 ∧ 0 ≤ dutyDone then
              some (tPickupArr,
                { market := ℓ.dest
                  availTime := tDone
                  driveBudget := st2.2.1
                  dutyBudget := dutyDone })
            else
              none := by
  unfold evalCandidateTruck; rfl

lemma evalCandidateTruck_eq_none_of_market_ne {Market : Type*} [DecidableEq Market]
    (params : FleetParams Market) (u : TruckState Market) (ℓ : LoadTender Market)
    (h : u.market ≠ ℓ.origin) :
    evalCandidateTruck params u ℓ = none := by
  simp [evalCandidateTruck_def, h]

lemma evalCandidateTruck_eq_none_of_availTime_gt {Market : Type*} [DecidableEq Market]
    (params : FleetParams Market) (u : TruckState Market) (ℓ : LoadTender Market)
    (h : u.availTime > ℓ.pickupLatest) :
    evalCandidateTruck params u ℓ = none := by
  simp [evalCandidateTruck_def, h]

lemma evalCandidateTruck_some_spec {Market : Type*} [DecidableEq Market]
    {params : FleetParams Market} {u u' : TruckState Market} {ℓ : LoadTender Market}
    {tPickupArr : ℝ}
    (h : evalCandidateTruck params u ℓ = some (tPickupArr, u')) :
    u.market = ℓ.origin ∧ u.availTime ≤ ℓ.pickupLatest ∧
      u'.market = ℓ.dest ∧ 0 ≤ u'.driveBudget ∧ 0 ≤ u'.dutyBudget := by
  rw [evalCandidateTruck_def] at h
  split_ifs at h with h1
  dsimp only at h
  split_ifs at h with h2 h3 h4
  cases h
  push Not at h1
  exact ⟨h1.1, h1.2, rfl, h4.1, h4.2⟩

/-- Output of the deterministic feasibility layer `Ψ : (F, ℓ) ↦ (k⋆, F', flag)`. -/
@[ext]
structure FeasibilityOutcome (Market : Type*) (K : ℕ) where
  /-- Assigned truck index `k⋆` (`none` if infeasible). -/
  assigned : Option (Fin K)
  /-- Updated fleet state `F'` (`F` unchanged if infeasible). -/
  nextFleet : FleetState Market K
  /-- Feasibility flag (`true` = `ok`, `false` = `infeasible`). -/
  ok : Bool

/-- Step function updating the running best feasible `(kBest, uBest)` candidate with truck `k`. -/
noncomputable def updateBestCandidate {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (F : FleetState Market K) (ℓ : LoadTender Market)
    (acc : Option (Fin K × TruckState Market)) (k : Fin K) :
    Option (Fin K × TruckState Market) :=
  match evalCandidateTruck params (F k) ℓ with
  | none => acc
  | some (_, u') =>
    match acc with
    | none => some (k, u')
    | some (kBest, uBest) =>
      if u'.availTime < uBest.availTime then some (k, u') else some (kBest, uBest)

lemma updateBestCandidate_def {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (F : FleetState Market K) (ℓ : LoadTender Market)
    (acc : Option (Fin K × TruckState Market)) (k : Fin K) :
    updateBestCandidate params F ℓ acc k =
      match evalCandidateTruck params (F k) ℓ with
      | none => acc
      | some (_, u') =>
        match acc with
        | none => some (k, u')
        | some (kBest, uBest) =>
          if u'.availTime < uBest.availTime then some (k, u') else some (kBest, uBest) := by
  unfold updateBestCandidate; rfl

/-- Select among feasible candidates `0, …, K - 1` the truck minimizing post-delivery
`availTime` (breaking ties by smallest fleet index). -/
noncomputable def selectBestCandidate {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (F : FleetState Market K) (ℓ : LoadTender Market) :
    Option (Fin K × TruckState Market) :=
  (List.finRange K).foldl (updateBestCandidate params F ℓ) none

lemma selectBestCandidate_def {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (F : FleetState Market K) (ℓ : LoadTender Market) :
    selectBestCandidate params F ℓ =
      (List.finRange K).foldl (updateBestCandidate params F ℓ) none := by
  unfold selectBestCandidate; rfl

private lemma foldl_updateBestCandidate_spec {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (F : FleetState Market K) (ℓ : LoadTender Market) :
    ∀ (l : List (Fin K)), l.Pairwise (· < ·) →
      ∀ (acc : Option (Fin K × TruckState Market)),
        (acc = none ∨
          ∃ k0 u0, acc = some (k0, u0) ∧
            (∃ t0, evalCandidateTruck params (F k0) ℓ = some (t0, u0)) ∧
            ∀ k ∈ l, k0 < k) →
        (l.foldl (updateBestCandidate params F ℓ) acc = none ∧
          acc = none ∧
          ∀ k ∈ l, evalCandidateTruck params (F k) ℓ = none) ∨
        (∃ kBest uBest,
          l.foldl (updateBestCandidate params F ℓ) acc = some (kBest, uBest) ∧
          (∃ tP, evalCandidateTruck params (F kBest) ℓ = some (tP, uBest)) ∧
          (∀ k0 u0, acc = some (k0, u0) →
            uBest.availTime ≤ u0.availTime ∧ (uBest.availTime = u0.availTime → kBest ≤ k0)) ∧
          ∀ (j : Fin K) (tJ : ℝ) (uJ : TruckState Market),
            j ∈ l → evalCandidateTruck params (F j) ℓ = some (tJ, uJ) →
            uBest.availTime ≤ uJ.availTime ∧
              (uBest.availTime = uJ.availTime → kBest ≤ j))
  | [], _, acc, hAcc => by
    rcases hAcc with rfl | ⟨k0, u0, rfl, hEval0, _⟩
    · left
      exact ⟨rfl, rfl, by simp⟩
    · right
      refine ⟨k0, u0, rfl, hEval0, fun k0' u0' hEq ↦ ?_, by simp⟩
      cases hEq
      exact ⟨le_rfl, fun _ ↦ le_rfl⟩
  | k :: rest, hPair, acc, hAcc => by
    rw [List.pairwise_cons] at hPair
    rcases hPair with ⟨hkLtRest, hPairRest⟩
    simp only [List.foldl_cons]
    have hAccNext :
        updateBestCandidate params F ℓ acc k = none ∨
        ∃ k1 u1, updateBestCandidate params F ℓ acc k = some (k1, u1) ∧
          (∃ t1, evalCandidateTruck params (F k1) ℓ = some (t1, u1)) ∧
          ∀ j ∈ rest, k1 < j := by
      rw [updateBestCandidate_def]
      cases hEvalK : evalCandidateTruck params (F k) ℓ with
      | none =>
        rcases hAcc with rfl | ⟨k0, u0, rfl, hEval0, hLt0⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨k0, u0, rfl, hEval0, fun j hj ↦ hLt0 j (List.mem_cons_of_mem k hj)⟩
      | some p =>
        rcases p with ⟨tP, u'⟩
        rcases hAcc with rfl | ⟨k0, u0, rfl, hEval0, hLt0⟩
        · exact Or.inr ⟨k, u', rfl, ⟨tP, hEvalK⟩, hkLtRest⟩
        · right
          by_cases hLt : u'.availTime < u0.availTime
          · exact ⟨k, u', by simp [hLt], ⟨tP, hEvalK⟩, hkLtRest⟩
          · exact ⟨k0, u0, by simp [hLt], hEval0,
              fun j hj ↦ hLt0 j (List.mem_cons_of_mem k hj)⟩
    have ih := foldl_updateBestCandidate_spec params F ℓ rest hPairRest
      (updateBestCandidate params F ℓ acc k) hAccNext
    rcases ih with ⟨hFoldNone, hUpdNone, hRestNone⟩ |
      ⟨kB, uB, hFoldSome, hEvalB, hBeatUpd, hBeatRest⟩
    · left
      have hAccNone : acc = none := by
        rw [updateBestCandidate_def] at hUpdNone
        cases hEvalK : evalCandidateTruck params (F k) ℓ with
        | none => simpa [hEvalK] using hUpdNone
        | some p =>
          rw [hEvalK] at hUpdNone
          cases acc <;> simp at hUpdNone
          split_ifs at hUpdNone
      have hKNone : evalCandidateTruck params (F k) ℓ = none := by
        rw [updateBestCandidate_def, hAccNone] at hUpdNone
        cases hEvalK : evalCandidateTruck params (F k) ℓ with
        | none => rfl
        | some p => rw [hEvalK] at hUpdNone; simp at hUpdNone
      refine ⟨hFoldNone, hAccNone, ?_⟩
      intro j hj
      rw [List.mem_cons] at hj
      rcases hj with rfl | hjRest
      · exact hKNone
      · exact hRestNone j hjRest
    · right
      refine ⟨kB, uB, hFoldSome, hEvalB, ?_, ?_⟩
      · intro k0 u0 hAccEq
        rw [updateBestCandidate_def, hAccEq] at hBeatUpd
        cases hEvalK : evalCandidateTruck params (F k) ℓ with
        | none =>
          rw [hEvalK] at hBeatUpd
          exact hBeatUpd k0 u0 rfl
        | some p =>
          rcases p with ⟨tP, u'⟩
          rw [hEvalK] at hBeatUpd
          by_cases hLt : u'.availTime < u0.availTime
          · have h1 := hBeatUpd k u' (by simp [hLt])
            exact ⟨le_of_lt (lt_of_le_of_lt h1.1 hLt),
              fun hEq ↦ False.elim (lt_irrefl _ (hEq ▸ lt_of_le_of_lt h1.1 hLt))⟩
          · exact hBeatUpd k0 u0 (by simp [hLt])
      · intro j tJ uJ hj hjEval
        rw [List.mem_cons] at hj
        rcases hj with rfl | hjRest
        · rw [updateBestCandidate_def, hjEval] at hBeatUpd
          rcases hAcc with rfl | ⟨k0, u0, rfl, _, hLt0⟩
          · exact hBeatUpd j uJ rfl
          · by_cases hLt : uJ.availTime < u0.availTime
            · exact hBeatUpd j uJ (by simp [hLt])
            · have h1 := hBeatUpd k0 u0 (by simp [hLt])
              have hk0LtJ : k0 < j := hLt0 j List.mem_cons_self
              exact ⟨le_trans h1.1 (not_lt.mp hLt),
                fun hEq ↦ le_trans (h1.2 (le_antisymm h1.1 (hEq ▸ not_lt.mp hLt)))
                  (le_of_lt hk0LtJ)⟩
        · exact hBeatRest j tJ uJ hjRest hjEval

/-- Deterministic operational feasibility map `Ψ : (F, ℓ) ↦ (k⋆, F', flag)`:
drops trucks not in `ℓ.origin` or with `τ^(k) > τ^p_l`, checks HOS and window feasibility,
returns `(none, F, false)` when no truck is feasible, and otherwise assigns the feasible truck
with earliest post-delivery availability (ties broken by smallest index). -/
noncomputable def feasibilityMap {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (F : FleetState Market K) (ℓ : LoadTender Market) :
    FeasibilityOutcome Market K :=
  match selectBestCandidate params F ℓ with
  | none => { assigned := none, nextFleet := F, ok := false }
  | some (kStar, uNew) =>
    { assigned := some kStar
      nextFleet := Function.update F kStar uNew
      ok := true }

lemma feasibilityMap_def {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (F : FleetState Market K) (ℓ : LoadTender Market) :
    feasibilityMap params F ℓ =
      match selectBestCandidate params F ℓ with
      | none => { assigned := none, nextFleet := F, ok := false }
      | some (kStar, uNew) =>
        { assigned := some kStar
          nextFleet := Function.update F kStar uNew
          ok := true } := by
  unfold feasibilityMap; rfl

/-- When the feasibility flag is `false` (`infeasible`), no truck is assigned and the fleet
state `F` is not mutated. -/
theorem feasibilityMap_infeasible_spec {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (F : FleetState Market K) (ℓ : LoadTender Market)
    (hNotOk : (feasibilityMap params F ℓ).ok = false) :
    (feasibilityMap params F ℓ).assigned = none ∧
      (feasibilityMap params F ℓ).nextFleet = F ∧
      ∀ k : Fin K, evalCandidateTruck params (F k) ℓ = none := by
  have hSpec := foldl_updateBestCandidate_spec params F ℓ (List.finRange K)
    (List.pairwise_lt_finRange K) none (Or.inl rfl)
  rw [← selectBestCandidate_def] at hSpec
  rcases hSpec with ⟨hNone, _, hAllNone⟩ | ⟨kB, uB, hSome, _⟩
  · rw [feasibilityMap_def, hNone]
    exact ⟨rfl, rfl, fun k ↦ hAllNone k (List.mem_finRange k)⟩
  · rw [feasibilityMap_def, hSome] at hNotOk
    simp at hNotOk

/-- When the feasibility flag is `true` (`ok`), a unique feasible truck `k⋆` is assigned,
only truck `k⋆` is updated, and `k⋆` minimizes post-delivery next-available time (ties
broken by fleet index) among all feasible candidates. -/
theorem feasibilityMap_ok_spec {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (F : FleetState Market K) (ℓ : LoadTender Market)
    (hOk : (feasibilityMap params F ℓ).ok = true) :
    ∃ kStar uNew tP,
      (feasibilityMap params F ℓ).assigned = some kStar ∧
      (feasibilityMap params F ℓ).nextFleet = Function.update F kStar uNew ∧
      evalCandidateTruck params (F kStar) ℓ = some (tP, uNew) ∧
      ∀ (j : Fin K) (tJ : ℝ) (uJ : TruckState Market),
        evalCandidateTruck params (F j) ℓ = some (tJ, uJ) →
        uNew.availTime ≤ uJ.availTime ∧
          (uNew.availTime = uJ.availTime → kStar.val ≤ j.val) := by
  have hSpec := foldl_updateBestCandidate_spec params F ℓ (List.finRange K)
    (List.pairwise_lt_finRange K) none (Or.inl rfl)
  rw [← selectBestCandidate_def] at hSpec
  rcases hSpec with ⟨hNone, _⟩ | ⟨kB, uB, hSome, ⟨tP, hEvalB⟩, _, hOpt⟩
  · rw [feasibilityMap_def, hNone] at hOk
    simp at hOk
  · rw [feasibilityMap_def, hSome]
    exact ⟨kB, uB, tP, rfl, rfl, hEvalB,
      fun j tJ uJ hj ↦ hOpt j tJ uJ (List.mem_finRange j) hj⟩

/-- Single-step reward `r_t(s_t, a_t)` (Section 3.3):
- `0` if `a_t = false` (`0`),
- `p - c_lin - c_ph * m^p_dh - c_Y * (Y^p + Y^d)` if `a_t = true` (`1`) and `flag = ok`,
- `-ρ` if `a_t = true` (`1`) and `flag = infeasible`. -/
noncomputable def stepReward {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (s : SystemState Market K) (a : Bool) : ℝ :=
  if !a then
    0
  else if (feasibilityMap params s.fleet s.load).ok then
    s.load.price - s.load.linehaulCost -
      params.deadheadCostPerMile * params.deadheadMiles s.load.origin -
      params.yardCostPerHour * (s.load.pickupYardDelay + s.load.deliveryYardDelay)
  else
    -params.failurePenalty

lemma stepReward_def {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (s : SystemState Market K) (a : Bool) :
    stepReward params s a =
      if !a then
        0
      else if (feasibilityMap params s.fleet s.load).ok then
        s.load.price - s.load.linehaulCost -
          params.deadheadCostPerMile * params.deadheadMiles s.load.origin -
          params.yardCostPerHour * (s.load.pickupYardDelay + s.load.deliveryYardDelay)
      else
        -params.failurePenalty := by
  unfold stepReward; rfl

@[simp]
lemma stepReward_false {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (s : SystemState Market K) :
    stepReward params s false = 0 := by
  simp [stepReward_def]

lemma stepReward_true_of_ok {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (s : SystemState Market K)
    (hOk : (feasibilityMap params s.fleet s.load).ok = true) :
    stepReward params s true =
      s.load.price - s.load.linehaulCost -
        params.deadheadCostPerMile * params.deadheadMiles s.load.origin -
        params.yardCostPerHour * (s.load.pickupYardDelay + s.load.deliveryYardDelay) := by
  simp [stepReward_def, hOk]

lemma stepReward_true_of_infeasible {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (s : SystemState Market K)
    (hNotOk : (feasibilityMap params s.fleet s.load).ok = false) :
    stepReward params s true = -params.failurePenalty := by
  simp [stepReward_def, hNotOk]

/-- Fleet state transition after action `a`: mutates the fleet via `feasibilityMap` when `a = true`
(leaving it unchanged if infeasible), and leaves it unchanged when `a = false`. -/
noncomputable def stepFleet {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (s : SystemState Market K) (a : Bool) :
    FleetState Market K :=
  if a then (feasibilityMap params s.fleet s.load).nextFleet else s.fleet

lemma stepFleet_def {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (s : SystemState Market K) (a : Bool) :
    stepFleet params s a =
      if a then (feasibilityMap params s.fleet s.load).nextFleet else s.fleet := by
  unfold stepFleet; rfl

@[simp]
lemma stepFleet_false {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (s : SystemState Market K) :
    stepFleet params s false = s.fleet := by
  simp [stepFleet_def]

lemma stepFleet_eq_of_infeasible {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (s : SystemState Market K)
    (hNotOk : (feasibilityMap params s.fleet s.load).ok = false) (a : Bool) :
    stepFleet params s a = s.fleet := by
  cases a
  · simp [stepFleet_def]
  · simp [stepFleet_def, (feasibilityMap_infeasible_spec params s.fleet s.load hNotOk).2.1]

/-- Daily temporal price-premium multiplier `μ(t)` (L3, Section 4.3): applies `μ_peak` during
daily hours `t mod 24 ∈ [8, 16)` and `1` otherwise. -/
noncomputable def pricePremiumMultiplier (muPeak t : ℝ) : ℝ :=
  let hourOfDay := t - 24 * (Int.floor (t / 24) : ℝ)
  if 8 ≤ hourOfDay ∧ hourOfDay < 16 then muPeak else 1

lemma pricePremiumMultiplier_def (muPeak t : ℝ) :
    pricePremiumMultiplier muPeak t =
      let hourOfDay := t - 24 * (Int.floor (t / 24) : ℝ)
      if 8 ≤ hourOfDay ∧ hourOfDay < 16 then muPeak else 1 := by
  unfold pricePremiumMultiplier; rfl

/-- Normalized outbound tonnage `b̂(ℓ) = 2 b(ℓ) / max_j b(j) - 1` (Eq. (4)). -/
noncomputable def normOutbound (maxOutbound bVal : ℝ) : ℝ :=
  2 * bVal / maxOutbound - 1

lemma normOutbound_def (maxOutbound bVal : ℝ) :
    normOutbound maxOutbound bVal = 2 * bVal / maxOutbound - 1 := by
  unfold normOutbound; rfl

/-- Normalized net outbound imbalance `ĝ(ℓ) = g(ℓ) / max_j |g(j)|` (Eq. (4)). -/
noncomputable def normImbalance (maxAbsImbalance gVal : ℝ) : ℝ :=
  gVal / maxAbsImbalance

lemma normImbalance_def (maxAbsImbalance gVal : ℝ) :
    normImbalance maxAbsImbalance gVal = gVal / maxAbsImbalance := by
  unfold normImbalance; rfl

/-- Market state-value signal `V(ℓ) = σ (0.70 b̂(ℓ) + 0.30 ĝ(ℓ))` (Eq. (4)). -/
noncomputable def marketValue (sigma maxOutbound maxAbsImbalance bVal gVal : ℝ) : ℝ :=
  sigma * (0.70 * normOutbound maxOutbound bVal + 0.30 * normImbalance maxAbsImbalance gVal)

lemma marketValue_def (sigma maxOutbound maxAbsImbalance bVal gVal : ℝ) :
    marketValue sigma maxOutbound maxAbsImbalance bVal gVal =
      sigma * (0.70 * normOutbound maxOutbound bVal +
        0.30 * normImbalance maxAbsImbalance gVal) := by
  unfold marketValue; rfl

lemma abs_normOutbound_le_one {maxOutbound bVal : ℝ}
    (hMax : 0 < maxOutbound) (hb0 : 0 ≤ bVal) (hbMax : bVal ≤ maxOutbound) :
    |normOutbound maxOutbound bVal| ≤ 1 := by
  rw [normOutbound_def, abs_le]
  constructor
  · have : 0 ≤ 2 * bVal / maxOutbound := div_nonneg (by linarith) (le_of_lt hMax)
    linarith
  · have : 2 * bVal / maxOutbound ≤ 2 := by
      rw [div_le_iff₀ hMax]
      linarith
    linarith

lemma abs_normImbalance_le_one {maxAbsImbalance gVal : ℝ}
    (hMax : 0 < maxAbsImbalance) (hg : |gVal| ≤ maxAbsImbalance) :
    |normImbalance maxAbsImbalance gVal| ≤ 1 := by
  rw [normImbalance_def, abs_div, abs_of_pos hMax, div_le_one hMax]
  exact hg

lemma abs_marketValue_le_scale {sigma maxOutbound maxAbsImbalance bVal gVal : ℝ}
    (hSigma : 0 ≤ sigma) (hB : 0 < maxOutbound) (hb0 : 0 ≤ bVal) (hbMax : bVal ≤ maxOutbound)
    (hG : 0 < maxAbsImbalance) (hg : |gVal| ≤ maxAbsImbalance) :
    |marketValue sigma maxOutbound maxAbsImbalance bVal gVal| ≤ sigma := by
  rw [marketValue_def, abs_mul, abs_of_nonneg hSigma]
  have h1 := abs_normOutbound_le_one hB hb0 hbMax
  have h2 := abs_normImbalance_le_one hG hg
  have h07 : |(0.70 : ℝ)| = 0.70 := abs_of_nonneg (by norm_num)
  have h03 : |(0.30 : ℝ)| = 0.30 := abs_of_nonneg (by norm_num)
  have hTri : |0.70 * normOutbound maxOutbound bVal + 0.30 * normImbalance maxAbsImbalance gVal| ≤
      0.70 * |normOutbound maxOutbound bVal| + 0.30 * |normImbalance maxAbsImbalance gVal| := by
    calc |0.70 * normOutbound maxOutbound bVal + 0.30 * normImbalance maxAbsImbalance gVal|
      _ ≤ |0.70 * normOutbound maxOutbound bVal| + |0.30 * normImbalance maxAbsImbalance gVal| :=
          abs_add_le _ _
      _ = 0.70 * |normOutbound maxOutbound bVal| + 0.30 * |normImbalance maxAbsImbalance gVal| := by
          rw [abs_mul, abs_mul, h07, h03]
  calc sigma * |0.70 * normOutbound maxOutbound bVal + 0.30 * normImbalance maxAbsImbalance gVal|
    _ ≤ sigma * (0.70 * 1 + 0.30 * 1) := by
        gcongr
        linarith
    _ = sigma := by ring

/-- Terminal fleet reward `Φ(F_T) = ω ∑_k V(ℓ^(k)_T)` (Eq. (3)). -/
noncomputable def terminalReward {Market : Type*} {K : ℕ}
    (omega : ℝ) (valFn : Market → ℝ) (F : FleetState Market K) : ℝ :=
  omega * ∑ k : Fin K, valFn (F k).market

lemma terminalReward_def {Market : Type*} {K : ℕ}
    (omega : ℝ) (valFn : Market → ℝ) (F : FleetState Market K) :
    terminalReward omega valFn F = omega * ∑ k : Fin K, valFn (F k).market := by
  unfold terminalReward; rfl

/-- A realized common-random-number scenario `ξ`: initial fleet position `F_0` and a finite
time-ordered stream of tendered loads `(ℓ_i, t_i)`. -/
structure Scenario (Market : Type*) (K : ℕ) where
  /-- Initial fleet state `F_0`. -/
  initFleet : FleetState Market K
  /-- Tendered load stream `[(ℓ_0, t_0), …, (ℓ_{N-1}, t_{N-1})]`. -/
  tenders : List (LoadTender Market × ℝ)

/-- Randomized behavioral policy mapping a system state `s` to its acceptance probability
`π(s) ∈ [0, 1]`. -/
@[ext]
structure Policy (Market : Type*) (K : ℕ) where
  /-- Acceptance probability `ℙ(a_t = 1 | s_t)`. -/
  acceptProb : SystemState Market K → ℝ
  /-- Acceptance probability is non-negative. -/
  nonneg : ∀ s, 0 ≤ acceptProb s
  /-- Acceptance probability is at most `1`. -/
  le_one : ∀ s, acceptProb s ≤ 1

/-- Deterministic policy mapping a system state `s` to a binary decision `a_t ∈ {false, true}`. -/
abbrev DetPolicy (Market : Type*) (K : ℕ) := SystemState Market K → Bool

/-- Embed a deterministic policy into `Policy` with acceptance probability `1` on `true` and `0`
on `false`. -/
noncomputable def DetPolicy.toPolicy {Market : Type*} {K : ℕ}
    (π : DetPolicy Market K) : Policy Market K where
  acceptProb s := if π s then 1 else 0
  nonneg s := by split_ifs <;> norm_num
  le_one s := by split_ifs <;> norm_num

@[simp]
lemma DetPolicy.toPolicy_acceptProb {Market : Type*} {K : ℕ}
    (π : DetPolicy Market K) (s : SystemState Market K) :
    π.toPolicy.acceptProb s = if π s then 1 else 0 := by
  unfold DetPolicy.toPolicy; rfl

/-- Expected cumulative reward from fleet `F` over remaining tender stream `stream` under
behavioral policy `π`. -/
noncomputable def streamValue {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K)
    (F : FleetState Market K) : List (LoadTender Market × ℝ) → ℝ
  | [] => terminalReward params.terminalWeight valFn F
  | (ℓ, t) :: rest =>
    let s : SystemState Market K := { fleet := F, load := ℓ, time := t }
    let q := π.acceptProb s
    q * (stepReward params s true + streamValue params valFn π (stepFleet params s true) rest) +
      (1 - q) * (stepReward params s false +
        streamValue params valFn π (stepFleet params s false) rest)

lemma streamValue_nil {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K)
    (F : FleetState Market K) :
    streamValue params valFn π F [] = terminalReward params.terminalWeight valFn F := by
  conv_lhs => unfold streamValue

lemma streamValue_cons {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K)
    (F : FleetState Market K) (ℓ : LoadTender Market) (t : ℝ)
    (rest : List (LoadTender Market × ℝ)) :
    streamValue params valFn π F ((ℓ, t) :: rest) =
      let s : SystemState Market K := { fleet := F, load := ℓ, time := t }
      let q := π.acceptProb s
      q * (stepReward params s true + streamValue params valFn π (stepFleet params s true) rest) +
        (1 - q) * (stepReward params s false +
          streamValue params valFn π (stepFleet params s false) rest) := by
  conv_lhs => unfold streamValue

/-- Realized scenario value `J(π, ξ)` on scenario `ξ` under policy `π`. -/
noncomputable def scenarioValue {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K)
    (ξ : Scenario Market K) : ℝ :=
  streamValue params valFn π ξ.initFleet ξ.tenders

lemma scenarioValue_def {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K)
    (ξ : Scenario Market K) :
    scenarioValue params valFn π ξ =
      streamValue params valFn π ξ.initFleet ξ.tenders := by
  unfold scenarioValue; rfl

/-- Expected number of infeasible accepts `𝔼_π[N(π, ξ)]` over remaining tender stream `stream`. -/
noncomputable def streamInfeasibleAccepts {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (π : Policy Market K)
    (F : FleetState Market K) : List (LoadTender Market × ℝ) → ℝ
  | [] => 0
  | (ℓ, t) :: rest =>
    let s : SystemState Market K := { fleet := F, load := ℓ, time := t }
    let q := π.acceptProb s
    let infFlag : ℝ := if (feasibilityMap params F ℓ).ok then 0 else 1
    q * (infFlag + streamInfeasibleAccepts params π (stepFleet params s true) rest) +
      (1 - q) * streamInfeasibleAccepts params π (stepFleet params s false) rest

lemma streamInfeasibleAccepts_nil {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (π : Policy Market K) (F : FleetState Market K) :
    streamInfeasibleAccepts params π F [] = 0 := by
  conv_lhs => unfold streamInfeasibleAccepts

lemma streamInfeasibleAccepts_cons {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (π : Policy Market K)
    (F : FleetState Market K) (ℓ : LoadTender Market) (t : ℝ)
    (rest : List (LoadTender Market × ℝ)) :
    streamInfeasibleAccepts params π F ((ℓ, t) :: rest) =
      let s : SystemState Market K := { fleet := F, load := ℓ, time := t }
      let q := π.acceptProb s
      let infFlag : ℝ := if (feasibilityMap params F ℓ).ok then 0 else 1
      q * (infFlag + streamInfeasibleAccepts params π (stepFleet params s true) rest) +
        (1 - q) * streamInfeasibleAccepts params π (stepFleet params s false) rest := by
  conv_lhs => unfold streamInfeasibleAccepts

/-- Expected number of infeasible accepts `𝔼_π[N(π, ξ)]` on scenario `ξ`. -/
noncomputable def expInfeasibleAccepts {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (π : Policy Market K) (ξ : Scenario Market K) : ℝ :=
  streamInfeasibleAccepts params π ξ.initFleet ξ.tenders

lemma expInfeasibleAccepts_def {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (π : Policy Market K) (ξ : Scenario Market K) :
    expInfeasibleAccepts params π ξ =
      streamInfeasibleAccepts params π ξ.initFleet ξ.tenders := by
  unfold expInfeasibleAccepts; rfl

/-- Closed-loop expected total reward `V^π = 𝔼_ξ[J(π, ξ)]` under scenario distribution `ℙ`. -/
noncomputable def expectedValue {Ω Market : Type*} [MeasurableSpace Ω] [DecidableEq Market]
    {K : ℕ} (ℙ : Measure Ω) (scenarioOf : Ω → Scenario Market K)
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K) : ℝ :=
  ∫ ω, scenarioValue params valFn π (scenarioOf ω) ∂ℙ

lemma expectedValue_def {Ω Market : Type*} [MeasurableSpace Ω] [DecidableEq Market]
    {K : ℕ} (ℙ : Measure Ω) (scenarioOf : Ω → Scenario Market K)
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K) :
    expectedValue ℙ scenarioOf params valFn π =
      ∫ ω, scenarioValue params valFn π (scenarioOf ω) ∂ℙ := by
  unfold expectedValue; rfl

/-- Optimal closed-loop expected reward `V^⋆ = sup_π V^π`. -/
noncomputable def optimalValue {Ω Market : Type*} [MeasurableSpace Ω] [DecidableEq Market]
    {K : ℕ} (ℙ : Measure Ω) (scenarioOf : Ω → Scenario Market K)
    (params : FleetParams Market) (valFn : Market → ℝ) : ℝ :=
  ⨆ π : Policy Market K, expectedValue ℙ scenarioOf params valFn π

lemma optimalValue_def {Ω Market : Type*} [MeasurableSpace Ω] [DecidableEq Market]
    {K : ℕ} (ℙ : Measure Ω) (scenarioOf : Ω → Scenario Market K)
    (params : FleetParams Market) (valFn : Market → ℝ) :
    optimalValue ℙ scenarioOf params valFn =
      ⨆ π : Policy Market K, expectedValue ℙ scenarioOf params valFn π := by
  unfold optimalValue; rfl

/-- Feasibility-aware variant `π'` of policy `π`: accepts iff `π` accepts and `flag = ok`. -/
noncomputable def feasibilityAwarePolicy {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (π : Policy Market K) : Policy Market K where
  acceptProb s := if (feasibilityMap params s.fleet s.load).ok then π.acceptProb s else 0
  nonneg s := by
    split_ifs
    · exact π.nonneg s
    · exact le_rfl
  le_one s := by
    split_ifs
    · exact π.le_one s
    · exact zero_le_one

lemma feasibilityAwarePolicy_acceptProb {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (π : Policy Market K) (s : SystemState Market K) :
    (feasibilityAwarePolicy params π).acceptProb s =
      if (feasibilityMap params s.fleet s.load).ok then π.acceptProb s else 0 := by
  unfold feasibilityAwarePolicy; rfl

/-- Feasibility-aware variant `π'` of a deterministic policy `π`. -/
noncomputable def DetPolicy.feasibilityAware {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (π : DetPolicy Market K) : DetPolicy Market K :=
  fun s ↦ π s && (feasibilityMap params s.fleet s.load).ok

lemma DetPolicy.feasibilityAware_toPolicy {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (π : DetPolicy Market K) :
    (π.feasibilityAware params).toPolicy = feasibilityAwarePolicy params π.toPolicy := by
  ext s
  simp only [DetPolicy.toPolicy_acceptProb, feasibilityAwarePolicy_acceptProb,
    DetPolicy.feasibilityAware, Bool.and_eq_true]
  by_cases hOk : (feasibilityMap params s.fleet s.load).ok = true
  · simp [hOk]
  · simp [hOk]

private lemma streamValue_feasibilityAware_sub_aux {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K) :
    ∀ (stream : List (LoadTender Market × ℝ)) (F : FleetState Market K),
      streamValue params valFn (feasibilityAwarePolicy params π) F stream -
          streamValue params valFn π F stream =
        params.failurePenalty * streamInfeasibleAccepts params π F stream
  | [], F => by
    simp [streamValue_nil, streamInfeasibleAccepts_nil]
  | (ℓ, t) :: rest, F => by
    rw [streamValue_cons, streamValue_cons, streamInfeasibleAccepts_cons]
    dsimp only
    set s : SystemState Market K := { fleet := F, load := ℓ, time := t }
    set q := π.acceptProb s
    have ihTrue := streamValue_feasibilityAware_sub_aux params valFn π rest
      (stepFleet params s true)
    have ihFalse := streamValue_feasibilityAware_sub_aux params valFn π rest
      (stepFleet params s false)
    cases hOk : (feasibilityMap params F ℓ).ok
    · have hNotOk : (feasibilityMap params s.fleet s.load).ok = false := hOk
      have hQ' : (feasibilityAwarePolicy params π).acceptProb s = 0 := by
        simp only [feasibilityAwarePolicy_acceptProb, hNotOk, Bool.false_eq_true, ↓reduceIte]
      have hFleetT : stepFleet params s true = F :=
        stepFleet_eq_of_infeasible params s hNotOk true
      have hFleetF : stepFleet params s false = F := stepFleet_false params s
      have hRewT : stepReward params s true = -params.failurePenalty :=
        stepReward_true_of_infeasible params s hNotOk
      rw [hQ', hFleetT, hFleetF, hRewT]
      simp only [stepReward_false, zero_mul, sub_zero, one_mul, zero_add, Bool.false_eq_true,
        ↓reduceIte]
      calc streamValue params valFn (feasibilityAwarePolicy params π) F rest -
            (q * (-params.failurePenalty + streamValue params valFn π F rest) +
              (1 - q) * streamValue params valFn π F rest)
        _ = streamValue params valFn (feasibilityAwarePolicy params π) F rest -
              streamValue params valFn π F rest + params.failurePenalty * q := by ring
        _ = params.failurePenalty * streamInfeasibleAccepts params π F rest +
              params.failurePenalty * q := by rw [← hFleetF]; rw [ihFalse]
        _ = params.failurePenalty * (q * (1 + streamInfeasibleAccepts params π F rest) +
              (1 - q) * streamInfeasibleAccepts params π F rest) := by ring
    · have hOkS : (feasibilityMap params s.fleet s.load).ok = true := hOk
      have hQ' : (feasibilityAwarePolicy params π).acceptProb s = q := by
        simp only [feasibilityAwarePolicy_acceptProb, hOkS, ↓reduceIte]; rfl
      rw [hQ']
      simp only [↓reduceIte, zero_add]
      calc q * (stepReward params s true +
              streamValue params valFn (feasibilityAwarePolicy params π)
                (stepFleet params s true) rest) +
            (1 - q) * (stepReward params s false +
              streamValue params valFn (feasibilityAwarePolicy params π)
                (stepFleet params s false) rest) -
          (q * (stepReward params s true +
              streamValue params valFn π (stepFleet params s true) rest) +
            (1 - q) * (stepReward params s false +
              streamValue params valFn π (stepFleet params s false) rest))
        _ = q * (streamValue params valFn (feasibilityAwarePolicy params π)
                (stepFleet params s true) rest -
              streamValue params valFn π (stepFleet params s true) rest) +
            (1 - q) * (streamValue params valFn (feasibilityAwarePolicy params π)
                (stepFleet params s false) rest -
              streamValue params valFn π (stepFleet params s false) rest) := by ring
        _ = q * (params.failurePenalty *
              streamInfeasibleAccepts params π (stepFleet params s true) rest) +
            (1 - q) * (params.failurePenalty *
              streamInfeasibleAccepts params π (stepFleet params s false) rest) := by
          rw [ihTrue, ihFalse]
        _ = params.failurePenalty *
            (q * streamInfeasibleAccepts params π (stepFleet params s true) rest +
              (1 - q) * streamInfeasibleAccepts params π (stepFleet params s false) rest) := by
          ring

/-- Pathwise L1 regret identity on scenario `ξ`: for any policy `π` and its feasibility-aware
variant `π'`, `J(π', ξ) - J(π, ξ) = ρ · 𝔼_π[N(π, ξ)]`. -/
theorem scenarioValue_feasibilityAware_sub {Market : Type*} [DecidableEq Market] {K : ℕ}
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K)
    (ξ : Scenario Market K) :
    scenarioValue params valFn (feasibilityAwarePolicy params π) ξ -
        scenarioValue params valFn π ξ =
      params.failurePenalty * expInfeasibleAccepts params π ξ :=
  streamValue_feasibilityAware_sub_aux params valFn π ξ.tenders ξ.initFleet

/-- Proposition 1 (`prop:l1`, Feasibility-blind regret under L1): for any policy `π` and its
feasibility-aware variant `π'`, `V^{π'} - V^π = ρ · 𝔼_ξ[N(π, ξ)]`. -/
theorem prop_l1_feasibility_blind_regret {Ω Market : Type*} [MeasurableSpace Ω]
    [DecidableEq Market] {K : ℕ}
    (ℙ : Measure Ω) (scenarioOf : Ω → Scenario Market K)
    (params : FleetParams Market) (valFn : Market → ℝ) (π : Policy Market K)
    (hInt1 : Integrable (fun ω ↦
      scenarioValue params valFn (feasibilityAwarePolicy params π) (scenarioOf ω)) ℙ)
    (hInt2 : Integrable (fun ω ↦ scenarioValue params valFn π (scenarioOf ω)) ℙ) :
    expectedValue ℙ scenarioOf params valFn (feasibilityAwarePolicy params π) -
        expectedValue ℙ scenarioOf params valFn π =
      params.failurePenalty * ∫ ω, expInfeasibleAccepts params π (scenarioOf ω) ∂ℙ := by
  rw [expectedValue_def, expectedValue_def, ← integral_sub hInt1 hInt2]
  have hFun : (fun ω ↦
      scenarioValue params valFn (feasibilityAwarePolicy params π) (scenarioOf ω) -
        scenarioValue params valFn π (scenarioOf ω)) =
      (fun ω ↦ params.failurePenalty * expInfeasibleAccepts params π (scenarioOf ω)) := by
    ext ω
    exact scenarioValue_feasibilityAware_sub params valFn π (scenarioOf ω)
  rw [hFun, integral_const_mul]

/-- Concrete 2-market, 2-truck non-vacuity check verifying joint feasibility of a valid load,
infeasibility of a mismatched-origin load, and the L1 regret identity. -/
theorem formulation_nonvacuity_witness :
    let params : FleetParams (Fin 2) :=
      { deadheadMiles := fun _ ↦ 0
        speed := 50
        maxDrive := 11
        maxDuty := 14
        restDuration := 10
        deadheadCostPerMile := 1.5
        yardCostPerHour := 25
        failurePenalty := 10
        terminalWeight := 0.25
        terminalScale := 100 }
    let F0 : FleetState (Fin 2) 2 :=
      fun k ↦ if k = 0 then ⟨0, 0, 11, 14⟩ else ⟨1, 0, 11, 14⟩
    let loadOk : LoadTender (Fin 2) :=
      { origin := 0, dest := 1, price := 500, linehaulCost := 200, mileage := 100,
        pickupEarliest := 0, pickupLatest := 2, deliveryEarliest := 1, deliveryLatest := 10,
        pickupYardDelay := 0.5, deliveryYardDelay := 0.5 }
    let loadBad : LoadTender (Fin 2) :=
      { origin := 0, dest := 1, price := 400, linehaulCost := 150, mileage := 100,
        pickupEarliest := 0, pickupLatest := 1, deliveryEarliest := 1, deliveryLatest := 10,
        pickupYardDelay := 0.5, deliveryYardDelay := 0.5 }
    let ξ : Scenario (Fin 2) 2 := { initFleet := F0, tenders := [(loadOk, 0), (loadBad, 0.5)] }
    let acceptAll : DetPolicy (Fin 2) 2 := fun _ ↦ true
    (feasibilityMap params F0 loadOk).ok = true ∧
      scenarioValue params (fun _ ↦ 0) (acceptAll.feasibilityAware params).toPolicy ξ -
        scenarioValue params (fun _ ↦ 0) acceptAll.toPolicy ξ = 10 := by
  intro params F0 loadOk loadBad ξ acceptAll
  have hEval0 : evalCandidateTruck params (F0 0) loadOk =
      some (0, { market := 1, availTime := 3, driveBudget := 9, dutyBudget := 11 }) := by
    simp only [evalCandidateTruck_def, advanceHosLeg_def, driveHours_def]
    norm_num [params, F0, loadOk]
  have hEval1 : evalCandidateTruck params (F0 1) loadOk = none := by
    simp only [evalCandidateTruck_def]
    norm_num [params, F0, loadOk]
  have hOk1 : (feasibilityMap params F0 loadOk).ok = true := by
    simp only [feasibilityMap_def, selectBestCandidate_def, List.finRange_succ,
      List.finRange_zero, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
      Fin.succ_zero_eq_one, updateBestCandidate_def, hEval0, hEval1]
  have hNext1 : (feasibilityMap params F0 loadOk).nextFleet =
      Function.update F0 0 { market := 1, availTime := 3, driveBudget := 9, dutyBudget := 11 } := by
    simp only [feasibilityMap_def, selectBestCandidate_def, List.finRange_succ,
      List.finRange_zero, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
      Fin.succ_zero_eq_one, updateBestCandidate_def, hEval0, hEval1]
  have hNotOk2 : (feasibilityMap params (feasibilityMap params F0 loadOk).nextFleet loadBad).ok =
      false := by
    cases hFlag : (feasibilityMap params (feasibilityMap params F0 loadOk).nextFleet loadBad).ok
    · rfl
    · rcases feasibilityMap_ok_spec params _ loadBad hFlag with ⟨kStar, uNew, tP, _, _, hEvalK, _⟩
      rw [hNext1] at hEvalK
      fin_cases kStar
      · simp only [evalCandidateTruck_def, Function.update_apply] at hEvalK
        norm_num [loadBad] at hEvalK
      · simp only [evalCandidateTruck_def, Function.update_apply] at hEvalK
        norm_num [F0, loadBad] at hEvalK
  refine ⟨hOk1, ?_⟩
  rw [DetPolicy.feasibilityAware_toPolicy, scenarioValue_feasibilityAware_sub]
  dsimp only [ξ]
  rw [expInfeasibleAccepts_def, streamInfeasibleAccepts_cons]
  dsimp only
  rw [hOk1]
  simp only [↓reduceIte, zero_add]
  have hStep : stepFleet params { fleet := F0, load := loadOk, time := 0 } true =
      (feasibilityMap params F0 loadOk).nextFleet := by
    rw [stepFleet_def]; rfl
  rw [hStep, streamInfeasibleAccepts_cons]
  dsimp only
  rw [hNotOk2]
  simp only [Bool.false_eq_true, ↓reduceIte, streamInfeasibleAccepts_nil,
    DetPolicy.toPolicy_acceptProb]
  norm_num [params, acceptAll]

end

end Papers.arxiv_2607_07343
