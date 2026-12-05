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
public import Papers.arxiv_2607_16891.OccupancyTracking

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pathwise Value Ledger Bounds for `runDualPricePolicy`

This module formalizes the deterministic pathwise value-ledger bounds supporting Appendix A.6
(Proposition 2) and Section 5.2 (Theorem 2) of
Aswin Chandrasekaran, *"Certified-Gap Dual-Price Policies for Real-Time Truckload Bid Acceptance
with Relocating, Clock-Constrained Resources"* (`arXiv:2607.16891v1`), using standard Lean axioms
only.

## Main declarations

* `jointPlanValue_streamToScenario_eq`, `jointPlanValue_streamToScenario_eq_market_sum`:
  exact terminal-value telescoping and market-grouped net-flow rewritings for any feasible joint
  plan on `streamToScenario`.
* `jointPlanValue_streamDualPricePolicy_ge_of_good`: pathwise lower bound on `E_1 ∩ E_2` for the
  executable dual-price policy `streamDualPricePolicy`.
* `optimalJointValue_streamToScenario_le_fluidDual`, `sum_loadDual_eq_sum_cell_card`: universal
  pathwise fluid-dual upper bound on `optimalJointValue` requiring no concentration event.
* `abs_jointPlanValue_streamToScenario_le`, `abs_optimalJointValue_streamToScenario_le`:
  pathwise absolute-value bounds `|V| ≤ rMax * N + |ω| * VMax * K` for tail truncation.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_16891

section PathwiseValueLedger

variable {M L : Type*} {T K N : ℕ}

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

private lemma sum_mul_sub {α : Type*} [Fintype α] (w f g : α → ℝ) (c : ℝ) :
    (∑ a : α, w a * (f a - c * g a)) = (∑ a : α, w a * f a) - c * ∑ a : α, w a * g a := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma single_truck_termVal_telescoping (net : FluidNetworkData M L T) (im : Fin K → M)
    (stream : ArrivalStream M L T N) (k : Fin K)
    {a : Fin N → Bool} (ha : IsFeasibleResourcePlan (streamToScenario net im stream) k a)
    (s : Fin (N + 1)) :
    net.termVal (resourceTrajectory (streamToScenario net im stream) k a s).market =
      net.termVal (im k) + ∑ i : Fin N, if i.val < s.val then
        (if a i = true then
          net.termVal (net.dest (stream.lane i)) - net.termVal (net.origin (stream.lane i))
        else 0) else 0 := by
  induction s using Fin.induction with
  | zero => simp
  | succ j ih =>
      rw [sum_fin_lt_succ_split _ j]
      cases haj : a j
      · have hsame : resourceTrajectory (streamToScenario net im stream) k a j.succ =
            resourceTrajectory (streamToScenario net im stream) k a j.castSucc := by
          rw [resourceTrajectory_succ, haj]; simp
        rw [hsame]; simp [ih]
      · rcases resourceTrajectory_nextAvail_le_of_feasible net im stream k ha haj with
          ⟨hprev_mkt, _, hnext_mkt, _⟩
        rw [hprev_mkt] at ih; rw [hnext_mkt]; simp only [↓reduceIte]; linarith

private lemma jointPlanValue_streamToScenario_split (net : FluidNetworkData M L T)
    (im : Fin K → M) (stream : ArrivalStream M L T N) (π : JointPlan K N) :
    jointPlanValue (streamToScenario net im stream) π =
      (∑ i : Fin N, if (π i).isSome then stream.reward i else 0) +
        net.omega * (∑ k : Fin K, net.termVal (resourceTrajectory
          (streamToScenario net im stream) k (jointAssignInd π k) (Fin.last N)).market) := by
  rw [jointPlanValue_def]
  have h1 : (∑ k : Fin K, resourcePlanReward (streamToScenario net im stream) k
        (jointAssignInd π k)) =
      (∑ k : Fin K, ∑ i : Fin N, if jointAssignInd π k i = true then stream.reward i else 0) +
      net.omega * (∑ k : Fin K, net.termVal (resourceTrajectory (streamToScenario net im stream) k
        (jointAssignInd π k) (Fin.last N)).market) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [resourcePlanReward_def]
    simp only [streamToScenario_reward, streamToScenario_loads, streamRewardFn_streamLoad,
      streamToScenario_omega, streamToScenario_termVal]
  rw [h1, Finset.sum_comm]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ sum_jointAssignInd_ite π i (stream.reward i)

/-- Exact terminal-value telescoping identity for any feasible joint plan `π` on
`streamToScenario net initMarket stream`. -/
theorem jointPlanValue_streamToScenario_eq (net : FluidNetworkData M L T)
    (initMarket : Fin K → M) (stream : ArrivalStream M L T N)
    {π : JointPlan K N} (hπ : IsFeasibleJointPlan (streamToScenario net initMarket stream) π) :
    jointPlanValue (streamToScenario net initMarket stream) π =
      (∑ i : Fin N, if (π i).isSome then stream.reward i else 0) +
        net.omega * (∑ k : Fin K, net.termVal (initMarket k)) +
        net.omega * (∑ i : Fin N, if (π i).isSome then
          net.termVal (net.dest (stream.lane i)) - net.termVal (net.origin (stream.lane i))
        else 0) := by
  have hπ' := (isFeasibleJointPlan_iff _ _).1 hπ
  rw [jointPlanValue_streamToScenario_split]
  have htele : (∑ k : Fin K, net.termVal (resourceTrajectory
        (streamToScenario net initMarket stream) k (jointAssignInd π k) (Fin.last N)).market) =
      (∑ k : Fin K, net.termVal (initMarket k)) +
        ∑ k : Fin K, ∑ i : Fin N, if jointAssignInd π k i = true then
          net.termVal (net.dest (stream.lane i)) - net.termVal (net.origin (stream.lane i))
        else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [single_truck_termVal_telescoping net initMarket stream k (hπ' k) (Fin.last N)]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_last, i.isLt]
  have hswap : (∑ k : Fin K, ∑ i : Fin N, if jointAssignInd π k i = true then
        net.termVal (net.dest (stream.lane i)) - net.termVal (net.origin (stream.lane i)) else 0) =
      ∑ i : Fin N, if (π i).isSome then
        net.termVal (net.dest (stream.lane i)) - net.termVal (net.origin (stream.lane i)) else 0 :=
    (Finset.sum_comm).trans <| Finset.sum_congr rfl fun i _ ↦ sum_jointAssignInd_ite π i _
  rw [htele, hswap]; ring

/-- Market-grouped terminal-mass rewriting of `jointPlanValue` for any feasible joint plan `π`. -/
theorem jointPlanValue_streamToScenario_eq_market_sum [Fintype M] [DecidableEq M] [Fintype L]
    [DecidableEq L] (net : FluidNetworkData M L T) (initMarket : Fin K → M)
    (stream : ArrivalStream M L T N) {π : JointPlan K N}
    (hπ : IsFeasibleJointPlan (streamToScenario net initMarket stream) π) :
    jointPlanValue (streamToScenario net initMarket stream) π =
      (∑ i : Fin N, if (π i).isSome then stream.reward i else 0) +
        net.omega * ∑ m : M, net.termVal m *
          ((initCount initMarket m : ℝ) +
            (∑ l : L, if net.dest l = m then planLaneDispatches stream π l (T : ℝ) else 0) -
            ∑ l : L, if net.origin l = m then planLaneDispatches stream π l (T : ℝ) else 0) := by
  rw [jointPlanValue_streamToScenario_eq net initMarket stream hπ,
    sum_market_netflow_eq net.termVal net.dest net.origin]
  have hinit : (∑ m : M, net.termVal m * (initCount initMarket m : ℝ)) =
      ∑ k : Fin K, net.termVal (initMarket k) := by
    rw [sum_group_by initMarket]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [initCount_def, ← sum_ite_one_eq_card, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : initMarket k = m <;> simp [h]
  have hdisp : (∑ l : L, (net.termVal (net.dest l) - net.termVal (net.origin l)) *
        planLaneDispatches stream π l (T : ℝ)) =
      ∑ i : Fin N, if (π i).isSome then
        net.termVal (net.dest (stream.lane i)) - net.termVal (net.origin (stream.lane i))
      else 0 := by
    rw [sum_group_by stream.lane]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [planLaneDispatches_def, ← sum_ite_one_eq_card, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiT : stream.time i ≤ (T : ℝ) := le_of_lt (stream.time_mem i).2
    by_cases hl : stream.lane i = l
    · subst hl; simp only [hiT, true_and, ↓reduceIte]; split_ifs <;> ring
    · simp [hl]
  rw [hinit, hdisp]; ring

/-- Pathwise policy value lower bound on the good event `E_1 ∩ E_2` for `streamDualPricePolicy`. -/
theorem jointPlanValue_streamDualPricePolicy_ge_of_good [Fintype M] [DecidableEq M] [Fintype L]
    [DecidableEq L]
    (net : FluidNetworkData M L T) (initMarket : Fin K → M) (stream : ArrivalStream M L T N)
    {u : L → Fin T → ℝ} {d : FluidDualVars M L T} {lamHat : L → Fin T → ℝ}
    {What : M → ℕ → ℝ} {zMin eta delta eps aK initErr rMax VMax : ℝ}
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
    (hminK : 1 ≤ zMin * (K : ℝ) / 2)
    (hrMax : 0 ≤ rMax) (hVMax : 0 ≤ VMax)
    (hmean_bd : ∀ l : L, ∀ h : Fin T, |net.meanReward l h| ≤ rMax)
    (hV_bd : ∀ m : M, |net.termVal m| ≤ VMax) :
    let sc := streamToScenario net initMarket stream
    let π := streamDualPricePolicy net initMarket stream lamHat What eps
    jointPlanValue sc π ≥
      (K : ℝ) * fluidObj net u -
        (2 * (Fintype.card L : ℝ) * (T : ℝ) * (rMax + 2 * |net.omega| * VMax)) * aK -
        delta * (N : ℝ) - |net.omega| * VMax * initErr := by
  dsimp only
  set sc := streamToScenario net initMarket stream
  set π := streamDualPricePolicy net initMarket stream lamHat What eps
  have hagree := (occupancy_tracking_runDualPricePolicy net initMarket stream hvalid hd hcs hsub
    hsep hpos hE2 hrew hmarg_low hmarg_high haK hE1 hinit hbig hminK).1
  have hπ_feas : IsFeasibleJointPlan sc π := by
    rw [show π = streamDualPricePolicy net initMarket stream lamHat What eps from rfl,
      streamDualPricePolicy_def]
    exact isFeasibleJointPlan_runDualPricePolicy sc _ _ _ _ _
  have hbin : ∀ l : L, ∀ h : Fin T, u l h = net.arrivalRate l h ∨ u l h = 0 := fun l h ↦
    ((thresholdSeparation_def net u d eta).1 hsep).2 l h |>.imp And.left And.left
  have hrew_step : (∑ i : Fin N, if (π i).isSome then stream.reward i else 0) ≥
      (∑ i : Fin N, if (π i).isSome then net.meanReward (stream.lane i) (stream.hour i) else 0) -
        delta * (N : ℝ) := by
    have hdiff : (∑ i : Fin N, if (π i).isSome then
          net.meanReward (stream.lane i) (stream.hour i) else 0) -
        (∑ i : Fin N, if (π i).isSome then stream.reward i else 0) ≤ delta * (N : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ _ : Fin N, delta := Finset.sum_le_sum fun i _ ↦ by
            have hdi := hrew i; have := le_trans (abs_nonneg _) hdi
            rw [abs_le] at hdi; split_ifs <;> linarith
        _ = delta * (N : ℝ) := by simp; ring
    linarith
  have hgroup_rew :
      (∑ i : Fin N, if (π i).isSome then net.meanReward (stream.lane i) (stream.hour i) else 0) =
        ∑ l : L, ∑ h : Fin T, net.meanReward l h * ((Finset.univ.filter fun i : Fin N ↦
          stream.lane i = l ∧ stream.hour i = h ∧ (π i).isSome).card : ℝ) := by
    rw [sum_group_by stream.lane]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sum_group_by stream.hour]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← sum_ite_one_eq_card, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : stream.hour i = h
    · subst h1; by_cases h2 : stream.lane i = l
      · subst h2; simp only [true_and, ↓reduceIte]; split_ifs <;> ring
      · simp [h2]
    · simp [h1]
  have hT_mem : (T : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨Nat.cast_nonneg T, le_rfl⟩
  have hrew_fluid_err : |(∑ l : L, ∑ h : Fin T, net.meanReward l h * ((Finset.univ.filter
        fun i : Fin N ↦ stream.lane i = l ∧ stream.hour i = h ∧ (π i).isSome).card : ℝ)) -
      (K : ℝ) * (∑ l : L, ∑ h : Fin T, net.meanReward l h * u l h)| ≤
      2 * (Fintype.card L : ℝ) * (T : ℝ) * rMax * aK := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hinner : ∀ l : L, (∑ h : Fin T, net.meanReward l h * ((Finset.univ.filter fun i : Fin N ↦
          stream.lane i = l ∧ stream.hour i = h ∧ (π i).isSome).card : ℝ)) -
        (K : ℝ) * ∑ h : Fin T, net.meanReward l h * u l h =
        ∑ h : Fin T, net.meanReward l h * (((Finset.univ.filter fun i : Fin N ↦
          stream.lane i = l ∧ stream.hour i = h ∧ (π i).isSome).card : ℝ) - (K : ℝ) * u l h) :=
      fun l ↦ (sum_mul_sub (net.meanReward l) _ (u l) (K : ℝ)).symm
    simp_rw [hinner]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _ : L, ∑ _ : Fin T, (rMax * (2 * aK)) :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun h _ ↦ by
            rw [abs_mul]; refine mul_le_mul (hmean_bd l h) ?_ (abs_nonneg _) hrMax
            rcases hbin l h with hu_eq | hu_zero
            · have hfilt : (Finset.univ.filter fun i : Fin N ↦
                    stream.lane i = l ∧ stream.hour i = h ∧ (π i).isSome) =
                  Finset.univ.filter fun i : Fin N ↦
                    stream.lane i = l ∧ stream.hour i = h ∧ stream.time i ≤ (T : ℝ) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨hl, hh, _⟩ ↦ ⟨hl, hh, le_of_lt (stream.time_mem i).2⟩,
                  fun ⟨hl, hh, _⟩ ↦ ⟨hl, hh, (hagree i).mpr (by rw [hl, hh]; exact hu_eq)⟩⟩
              have hle : ((h.val + 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr h.isLt
              push_cast at hle
              have hramp : max (0 : ℝ) (min 1 ((T : ℝ) - (h.val : ℝ))) = 1 := by
                rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
              have hb := abs_cell_arrivals_sub_le net stream haK hE1 false l h hT_mem
              simp only [Bool.false_eq_true, ↓reduceIte, hramp, mul_one] at hb
              rw [hfilt, hu_eq]; exact hb
            · have hemp : (Finset.univ.filter fun i : Fin N ↦
                  stream.lane i = l ∧ stream.hour i = h ∧ (π i).isSome) = ∅ := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false]
                rintro ⟨hl, hh, hsome⟩
                have heq := (hagree i).mp hsome; rw [hl, hh] at heq; linarith [hpos l h]
              rw [hemp, Finset.card_empty, Nat.cast_zero, hu_zero]
              simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) haK
      _ = 2 * (Fintype.card L : ℝ) * (T : ℝ) * rMax * aK := by simp; ring
  have hterm_fluid_err :
      |net.omega * (∑ m : M, net.termVal m * ((initCount initMarket m : ℝ) +
            (∑ l : L, if net.dest l = m then planLaneDispatches stream π l (T : ℝ) else 0) -
            ∑ l : L, if net.origin l = m then planLaneDispatches stream π l (T : ℝ) else 0)) -
        (K : ℝ) * (net.omega * ∑ m : M, net.termVal m * fluidTerminalMass net u m)| ≤
        4 * (Fintype.card L : ℝ) * (T : ℝ) * |net.omega| * VMax * aK +
          |net.omega| * VMax * initErr := by
    have hfl_T : ∀ l : L, fluidCumDispatch u l (T : ℝ) = ∑ h : Fin T, u l h := fun l ↦ by
      rw [fluidCumDispatch_natCast]; exact Finset.sum_congr rfl fun h _ ↦ by simp [h.isLt]
    have hsum_fluid : (∑ m : M, net.termVal m * fluidTerminalMass net u m) =
        (∑ m : M, net.termVal m * net.initMass m) +
          ∑ l : L, (net.termVal (net.dest l) - net.termVal (net.origin l)) *
            fluidCumDispatch u l (T : ℝ) := by
      have hrew : (∑ m : M, net.termVal m * fluidTerminalMass net u m) =
          ∑ m : M, net.termVal m * (net.initMass m +
            (∑ l : L, if net.dest l = m then fluidCumDispatch u l (T : ℝ) else 0) -
            ∑ l : L, if net.origin l = m then fluidCumDispatch u l (T : ℝ) else 0) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [fluidTerminalMass_eq_init_add_netFlow]; simp_rw [hfl_T]
      rw [hrew, sum_market_netflow_eq]
    rw [sum_market_netflow_eq, hsum_fluid]
    rw [show net.omega * ((∑ m : M, net.termVal m * (initCount initMarket m : ℝ)) +
          ∑ l : L, (net.termVal (net.dest l) - net.termVal (net.origin l)) *
            planLaneDispatches stream π l (T : ℝ)) -
        (K : ℝ) * (net.omega * ((∑ m : M, net.termVal m * net.initMass m) +
          ∑ l : L, (net.termVal (net.dest l) - net.termVal (net.origin l)) *
            fluidCumDispatch u l (T : ℝ))) =
        net.omega * (∑ m : M, net.termVal m * ((initCount initMarket m : ℝ) -
          (K : ℝ) * net.initMass m)) +
        net.omega * (∑ l : L, (net.termVal (net.dest l) - net.termVal (net.origin l)) *
          (planLaneDispatches stream π l (T : ℝ) - (K : ℝ) * fluidCumDispatch u l (T : ℝ))) by
      rw [sum_mul_sub net.termVal, sum_mul_sub (fun l ↦ net.termVal (net.dest l) -
        net.termVal (net.origin l))]; ring]
    have hbd1 : |net.omega * ∑ m : M, net.termVal m *
          ((initCount initMarket m : ℝ) - (K : ℝ) * net.initMass m)| ≤
        |net.omega| * VMax * initErr := by
      rw [abs_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ m : M, VMax * |(initCount initMarket m : ℝ) - (K : ℝ) * net.initMass m| :=
            Finset.sum_le_sum fun m _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hV_bd m) (abs_nonneg _)
        _ = VMax * ∑ m : M, |(initCount initMarket m : ℝ) - (K : ℝ) * net.initMass m| := by
            rw [Finset.mul_sum]
        _ ≤ VMax * initErr := mul_le_mul_of_nonneg_left hinit hVMax
    have hbd2 : |net.omega * ∑ l : L, (net.termVal (net.dest l) - net.termVal (net.origin l)) *
          (planLaneDispatches stream π l (T : ℝ) - (K : ℝ) * fluidCumDispatch u l (T : ℝ))| ≤
        4 * (Fintype.card L : ℝ) * (T : ℝ) * |net.omega| * VMax * aK := by
      rw [abs_mul]
      have hinner : |∑ l : L, (net.termVal (net.dest l) - net.termVal (net.origin l)) *
            (planLaneDispatches stream π l (T : ℝ) - (K : ℝ) * fluidCumDispatch u l (T : ℝ))| ≤
          4 * (Fintype.card L : ℝ) * (T : ℝ) * VMax * aK := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _ : L, (2 * VMax * (2 * (T : ℝ) * aK)) := Finset.sum_le_sum fun l _ ↦ by
              rw [abs_mul]
              have hVd : |net.termVal (net.dest l) - net.termVal (net.origin l)| ≤ 2 * VMax := by
                linarith [abs_sub (net.termVal (net.dest l)) (net.termVal (net.origin l)),
                  hV_bd (net.dest l), hV_bd (net.origin l)]
              have hdisp := abs_planLaneDispatches_sub_fluidCumDispatch_le net stream haK hpos hbin
                hE1 l le_rfl (fun i _ ↦ hagree i)
              rw [max_eq_right (Nat.cast_nonneg T)] at hdisp
              exact mul_le_mul hVd hdisp (abs_nonneg _) (by linarith)
          _ = 4 * (Fintype.card L : ℝ) * (T : ℝ) * VMax * aK := by simp; ring
      linarith [mul_le_mul_of_nonneg_left hinner (abs_nonneg net.omega)]
    linarith [abs_add_le
      (net.omega * ∑ m : M, net.termVal m *
        ((initCount initMarket m : ℝ) - (K : ℝ) * net.initMass m))
      (net.omega * ∑ l : L, (net.termVal (net.dest l) - net.termVal (net.origin l)) *
        (planLaneDispatches stream π l (T : ℝ) - (K : ℝ) * fluidCumDispatch u l (T : ℝ)))]
  rw [jointPlanValue_streamToScenario_eq_market_sum net initMarket stream hπ_feas, fluidObj_def]
  rw [hgroup_rew] at hrew_step
  linarith [(abs_le.mp hrew_fluid_err).1, (abs_le.mp hterm_fluid_err).1]

/-- Pathwise `V*(ξ)` upper bound on EVERY sample path (no concentration event required): for any
fluid dual-feasible `d` with flat potentials `w_m(t) = ω V(m)` (`t ≤ T`), `optimalJointValue` is
bounded above by the initial potential plus the realized load dual sum plus `δ N`. -/
theorem optimalJointValue_streamToScenario_le_fluidDual (net : FluidNetworkData M L T)
    (initMarket : Fin K → M) (stream : ArrivalStream M L T N)
    {d : FluidDualVars M L T} {delta : ℝ}
    (hd : IsFluidDualFeasible net d)
    (hflat : ∀ m : M, ∀ t : ℕ, t ≤ T → d.pot m t = net.omega * net.termVal m)
    (hdelta : 0 ≤ delta)
    (hrew : ∀ i : Fin N,
      |stream.reward i - net.meanReward (stream.lane i) (stream.hour i)| ≤ delta) :
    optimalJointValue (streamToScenario net initMarket stream) ≤
      net.omega * (∑ k : Fin K, net.termVal (initMarket k)) +
        (∑ i : Fin N, d.loadDual (stream.lane i) (stream.hour i)) +
        delta * (N : ℝ) := by
  have hd' := (isFluidDualFeasible_def net d).1 hd
  rw [optimalJointValue_def, Finset.sup'_le_iff]; intro π hπ
  rw [jointPlanValue_streamToScenario_eq net initMarket stream
    ((mem_feasibleJointPlans_iff _ _).mp hπ)]
  have hmerge : (∑ i : Fin N, if (π i).isSome then stream.reward i else 0) +
        net.omega * (∑ i : Fin N, if (π i).isSome then
          net.termVal (net.dest (stream.lane i)) - net.termVal (net.origin (stream.lane i))
        else 0) =
      ∑ i : Fin N, if (π i).isSome then stream.reward i + net.omega *
        (net.termVal (net.dest (stream.lane i)) - net.termVal (net.origin (stream.lane i)))
      else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hrhs : (∑ i : Fin N, d.loadDual (stream.lane i) (stream.hour i)) + delta * (N : ℝ) =
      ∑ i : Fin N, (d.loadDual (stream.lane i) (stream.hour i) + delta) := by
    rw [Finset.sum_add_distrib]; simp; ring
  have hcomb : (∑ i : Fin N, if (π i).isSome then stream.reward i + net.omega *
        (net.termVal (net.dest (stream.lane i)) - net.termVal (net.origin (stream.lane i)))
      else 0) ≤ ∑ i : Fin N, (d.loadDual (stream.lane i) (stream.hour i) + delta) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set l := stream.lane i; set h := stream.hour i
    split_ifs
    · have hd1 := hd'.2.1 l h
      have hpot_dest : fluidPotExt net d (net.dest l) (h.val + net.occTime l) =
          net.omega * net.termVal (net.dest l) := by
        rw [fluidPotExt_def]; split_ifs with hlt
        · exact hflat (net.dest l) (h.val + net.occTime l) (le_of_lt hlt)
        · rfl
      rw [hflat (net.origin l) h.val (le_of_lt h.isLt), hpot_dest] at hd1
      linarith [(abs_le.mp (hrew i)).2]
    · linarith [hd'.1 l h]
  linarith

/-- Cell-grouped identity for the realized load dual sum `∑_i λ_{l_i}(h_i)`. -/
theorem sum_loadDual_eq_sum_cell_card [Fintype L] [DecidableEq L]
    (stream : ArrivalStream M L T N) (d : FluidDualVars M L T) :
    (∑ i : Fin N, d.loadDual (stream.lane i) (stream.hour i)) =
      ∑ l : L, ∑ h : Fin T,
        ((Finset.univ.filter fun i : Fin N ↦ stream.lane i = l ∧ stream.hour i = h).card : ℝ) *
          d.loadDual l h := by
  rw [sum_group_by stream.lane]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sum_group_by stream.hour]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← sum_ite_one_eq_card, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : stream.hour i = h
  · subst h1; by_cases h2 : stream.lane i = l
    · subst h2; simp
    · simp [h2]
  · simp [h1]

/-- Pathwise absolute-value bound on `jointPlanValue` for any joint plan `π` under bounded rewards
and bounded terminal market potentials. -/
theorem abs_jointPlanValue_streamToScenario_le (net : FluidNetworkData M L T)
    (initMarket : Fin K → M) (stream : ArrivalStream M L T N) (π : JointPlan K N)
    {rMax VMax : ℝ} (hrMax : 0 ≤ rMax)
    (hrew_bd : ∀ i : Fin N, |stream.reward i| ≤ rMax)
    (hV_bd : ∀ m : M, |net.termVal m| ≤ VMax) :
    |jointPlanValue (streamToScenario net initMarket stream) π| ≤
      rMax * (N : ℝ) + |net.omega| * VMax * (K : ℝ) := by
  rw [jointPlanValue_streamToScenario_split]
  have hbd1 : |∑ i : Fin N, if (π i).isSome then stream.reward i else 0| ≤ rMax * (N : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact hrew_bd i; simpa using hrMax]).trans_eq
        (by simp; ring)
  have hbd2 : |net.omega * (∑ k : Fin K, net.termVal (resourceTrajectory
        (streamToScenario net initMarket stream) k (jointAssignInd π k) (Fin.last N)).market)| ≤
      |net.omega| * VMax * (K : ℝ) := by
    rw [abs_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun _ _ ↦ hV_bd _).trans_eq (by simp; ring)
  linarith [abs_add_le (∑ i : Fin N, if (π i).isSome then stream.reward i else 0)
    (net.omega * (∑ k : Fin K, net.termVal (resourceTrajectory
      (streamToScenario net initMarket stream) k (jointAssignInd π k) (Fin.last N)).market))]

/-- Pathwise absolute-value bound on `optimalJointValue` under bounded rewards and bounded
terminal market potentials. -/
theorem abs_optimalJointValue_streamToScenario_le (net : FluidNetworkData M L T)
    (initMarket : Fin K → M) (stream : ArrivalStream M L T N)
    {rMax VMax : ℝ} (hrMax : 0 ≤ rMax)
    (hrew_bd : ∀ i : Fin N, |stream.reward i| ≤ rMax)
    (hV_bd : ∀ m : M, |net.termVal m| ≤ VMax) :
    |optimalJointValue (streamToScenario net initMarket stream)| ≤
      rMax * (N : ℝ) + |net.omega| * VMax * (K : ℝ) := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hrej_le := jointPlanValue_le_optimalJointValue
      (isFeasibleJointPlan_rejectAllPlan (streamToScenario net initMarket stream))
    have hrej_abs := (abs_le.mp (abs_jointPlanValue_streamToScenario_le net initMarket stream
      rejectAllPlan hrMax hrew_bd hV_bd)).1
    linarith
  · rw [optimalJointValue_def, Finset.sup'_le_iff]
    exact fun π _ ↦ (abs_le.mp (abs_jointPlanValue_streamToScenario_le net initMarket stream π
      hrMax hrew_bd hV_bd)).2

end PathwiseValueLedger

end Papers.arxiv_2607_16891

end
