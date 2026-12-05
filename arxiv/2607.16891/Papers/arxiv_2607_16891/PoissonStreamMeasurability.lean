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

public import PaperLib.Probability.LevyProcess.UnitPoissonProcess
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2607_16891.ArrivalConcentration
public import Papers.arxiv_2607_16891.OccupancyTracking
public import Papers.arxiv_2607_16891.PoissonStream
public import Papers.arxiv_2607_16891.ValueLedger

import Mathlib.Data.Fintype.Sigma
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Measurability of Optimal and Dual-Price Policy Values on Poisson Streams

This module establishes `AEStronglyMeasurable` for both the offline optimal fleet value and the
realized online dual-price policy value evaluated on the canonical jump-time Poisson stream
`poissonArrivalStream` of `PoissonStream.lean`, supporting Appendix A.6 and Section 5.2 of
Aswin Chandrasekaran, *"Certified-Gap Dual-Price Policies for Real-Time Truckload Bid Acceptance
with Relocating, Clock-Constrained Resources"* (`arXiv:2607.16891v1`), using standard Lean
axioms only.

## Main declarations

* `aestronglyMeasurable_optimalJointValue_poissonArrivalStream`: `AEStronglyMeasurable` of the
  offline optimal value `optimalJointValue` on `poissonArrivalStream` with respect to `μ`.
* `aestronglyMeasurable_policyValue_poissonArrivalStream`: `AEStronglyMeasurable` of the realized
  dual-price policy value `jointPlanValue` on `poissonArrivalStream` with respect to
  `μ_tr.prod μ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_16891

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### Measurability of `optimalJointValue` and `streamDualPricePolicy` Value -/

section PoissonStreamMeasurability

variable {M L : Type*} {T K : ℕ} {Ω Ω_tr : Type*}

private lemma aestronglyMeasurable_of_countable_const_on {X α : Type*} [MeasurableSpace X]
    {ν : Measure X} [Countable α] {S : α → Set X} (hS : ∀ a, MeasurableSet (S a))
    {Good : Set X} (hGood : ∀ᵐ x ∂ν, x ∈ Good) (hcov : ∀ᵐ x ∂ν, ∃ a, x ∈ S a)
    {f : X → ℝ} (hconst : ∀ a, ∀ x ∈ S a ∩ Good, ∀ y ∈ S a ∩ Good, f x = f y) :
    AEStronglyMeasurable f ν := by
  classical
  let enc : Encodable α := Encodable.ofCountable α
  let A : ℕ → Set X := fun k ↦ match enc.decode k with | none => ∅ | some a => S a
  let B : ℕ → Set X := disjointed A
  let c : α → ℝ := fun a ↦ if h : (S a ∩ Good).Nonempty then f h.some else 0
  let d : ℕ → ℝ := fun k ↦ match enc.decode k with | none => 0 | some a => c a
  let g : X → ℝ := fun x ↦ if h : ∃ k : ℕ, x ∈ B k then d h.choose else 0
  let gn : ℕ → X → ℝ := fun n x ↦ ∑ k ∈ Finset.range n, (B k).indicator (fun _ ↦ d k) x
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ by
    dsimp [A]; cases enc.decode k with | none => exact MeasurableSet.empty | some a => exact hS a
  have hB_meas : ∀ k, MeasurableSet (B k) := MeasurableSet.disjointed hA_meas
  have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦
    Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator (hB_meas k)
  have htend : ∀ x, Tendsto (fun n ↦ gn n x) atTop (𝓝 (g x)) := by
    intro x
    by_cases hex : ∃ k : ℕ, x ∈ B k
    · set k₀ : ℕ := hex.choose
      have hk₀ : x ∈ B k₀ := hex.choose_spec
      refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun n hn ↦ ?_
      rw [show g x = d k₀ by simp [g, hex, k₀]]; dsimp only [gn]
      rw [Finset.sum_eq_single k₀]
      · exact Set.indicator_of_mem hk₀ _
      · intro k _ hne
        exact Set.indicator_of_notMem
          (Set.disjoint_left.mp (disjoint_disjointed A hne.symm) hk₀) _
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_of_succ_le hn)))
    · have hgx : g x = 0 := by simp only [g, hex, ↓reduceDIte]
      have hgn0 : ∀ n, gn n x = 0 := fun n ↦ Finset.sum_eq_zero fun k _ ↦
        Set.indicator_of_notMem (fun hx ↦ hex ⟨k, hx⟩) _
      simp [hgx, hgn0]
  have hg_meas : Measurable g :=
    measurable_of_tendsto_metrizable hgn_meas (tendsto_pi_nhds.mpr htend)
  refine hg_meas.aestronglyMeasurable.congr ?_
  filter_upwards [hGood, hcov] with x hxGood ⟨a, hxa⟩
  have hxU : x ∈ ⋃ k : ℕ, A k := Set.mem_iUnion.mpr ⟨enc.encode a, by simp [A, enc.encodek, hxa]⟩
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp ((iUnion_disjointed (f := A)).symm ▸ hxU)
  have hex : ∃ k : ℕ, x ∈ B k := ⟨k, hxk⟩
  have hxA : x ∈ A hex.choose := disjointed_subset A hex.choose hex.choose_spec
  rw [show g x = d hex.choose by simp [g, hex]]
  dsimp only [A, d] at hxA ⊢
  cases hdec : enc.decode hex.choose with
  | none => rw [hdec] at hxA; exact False.elim hxA
  | some a' =>
    rw [hdec] at hxA
    have hne : (S a' ∩ Good).Nonempty := ⟨x, hxA, hxGood⟩
    simp only [c, hne, ↓reduceDIte]
    exact hconst a' hne.some hne.some_mem x ⟨hxA, hxGood⟩

private def StateMatches {N : ℕ} (net : FluidNetworkData M L T) (s₁ s₂ : ArrivalStream M L T N)
    (x₁ x₂ : ResourceState M) : Prop :=
  x₁.market = x₂.market ∧ x₁.driveClock = 11 ∧ x₂.driveClock = 11 ∧
    x₁.dutyClock = 14 ∧ x₂.dutyClock = 14 ∧
    ((x₁.nextAvail = 0 ∧ x₂.nextAvail = 0) ∨
      ∃ i : Fin N, x₁.nextAvail = s₁.time i + (net.occTime (s₁.lane i) : ℝ) ∧
        x₂.nextAvail = s₂.time i + (net.occTime (s₂.lane i) : ℝ))

private lemma stateMatches_feasible_iff {N : ℕ} (net : FluidNetworkData M L T)
    (initMarket : Fin K → M) {s₁ s₂ : ArrivalStream M L T N}
    (hlane : s₁.lane = s₂.lane)
    (hrel : ∀ i j : Fin N,
      (s₁.time i + (net.occTime (s₁.lane i) : ℝ) ≤ s₁.time j) ↔
        (s₂.time i + (net.occTime (s₂.lane i) : ℝ) ≤ s₂.time j))
    {x₁ x₂ : ResourceState M} (hm : StateMatches net s₁ s₂ x₁ x₂) (j : Fin N) :
    (streamToScenario net initMarket s₁).feasible x₁
        ((streamToScenario net initMarket s₁).loads j) ↔
      (streamToScenario net initMarket s₂).feasible x₂
        ((streamToScenario net initMarket s₂).loads j) := by
  rcases hm with ⟨hmkt, hdr1, hdr2, hdu1, hdu2, hav⟩
  rw [isStateFeasible_streamLoad_iff net initMarket s₁ x₁ hdr1 hdu1 j,
    isStateFeasible_streamLoad_iff net initMarket s₂ x₂ hdr2 hdu2 j, hmkt, hlane]
  rcases hav with ⟨h01, h02⟩ | ⟨i, hi1, hi2⟩
  · rw [h01, h02]
    exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1, (s₂.time_mem j).1⟩, fun ⟨h1, _⟩ ↦ ⟨h1, (s₁.time_mem j).1⟩⟩
  · rw [hi1, hi2, hrel i j]

private lemma optimalJointValue_congr_of_rel {N : ℕ} (net : FluidNetworkData M L T)
    (initMarket : Fin K → M) {s₁ s₂ : ArrivalStream M L T N}
    (hlane : s₁.lane = s₂.lane) (hrew : s₁.reward = s₂.reward)
    (hrel : ∀ i j : Fin N,
      (s₁.time i + (net.occTime (s₁.lane i) : ℝ) ≤ s₁.time j) ↔
        (s₂.time i + (net.occTime (s₂.lane i) : ℝ) ≤ s₂.time j)) :
    optimalJointValue (streamToScenario net initMarket s₁) =
      optimalJointValue (streamToScenario net initMarket s₂) := by
  set sc₁ := streamToScenario net initMarket s₁
  set sc₂ := streamToScenario net initMarket s₂
  have hres : ∀ (k : Fin K) (a : Fin N → Bool),
      IsFeasibleResourcePlan sc₁ k a ↔ IsFeasibleResourcePlan sc₂ k a := by
    intro k a
    have hpref : ∀ n : Fin (N + 1),
        ((∀ t : Fin N, t.val < n.val → a t = true →
            sc₁.feasible (resourceTrajectory sc₁ k a t.castSucc) (sc₁.loads t)) ↔
          (∀ t : Fin N, t.val < n.val → a t = true →
            sc₂.feasible (resourceTrajectory sc₂ k a t.castSucc) (sc₂.loads t))) ∧
        ((∀ t : Fin N, t.val < n.val → a t = true →
            sc₁.feasible (resourceTrajectory sc₁ k a t.castSucc) (sc₁.loads t)) →
          StateMatches net s₁ s₂ (resourceTrajectory sc₁ k a n)
            (resourceTrajectory sc₂ k a n)) := by
      intro n
      induction n using Fin.induction with
      | zero =>
        exact ⟨⟨fun _ _ ht ↦ absurd ht (Nat.not_lt_zero _),
          fun _ _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩,
          fun _ ↦ by simp [resourceTrajectory_zero, sc₁, sc₂, StateMatches]⟩
      | succ j ih =>
        rcases ih with ⟨hiff, hmatch⟩
        have hstep_iff : ∀ hpre : ∀ t : Fin N, t.val < j.castSucc.val → a t = true →
            sc₁.feasible (resourceTrajectory sc₁ k a t.castSucc) (sc₁.loads t),
            sc₁.feasible (resourceTrajectory sc₁ k a j.castSucc) (sc₁.loads j) ↔
              sc₂.feasible (resourceTrajectory sc₂ k a j.castSucc) (sc₂.loads j) := fun hpre ↦
          stateMatches_feasible_iff net initMarket hlane hrel (hmatch hpre) j
        have hsucc_iff :
            (∀ t : Fin N, t.val < j.succ.val → a t = true →
              sc₁.feasible (resourceTrajectory sc₁ k a t.castSucc) (sc₁.loads t)) ↔
            (∀ t : Fin N, t.val < j.succ.val → a t = true →
              sc₂.feasible (resourceTrajectory sc₂ k a t.castSucc) (sc₂.loads t)) := by
          constructor
          · intro h1 t ht hat
            have hpre1 : ∀ u : Fin N, u.val < j.castSucc.val → a u = true →
                sc₁.feasible (resourceTrajectory sc₁ k a u.castSucc) (sc₁.loads u) :=
              fun u hu hau ↦ h1 u (Nat.lt_succ_of_lt hu) hau
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | hEq
            · exact hiff.mp hpre1 t hlt hat
            · cases Fin.ext hEq; exact (hstep_iff hpre1).mp (h1 _ (Nat.lt_succ_self _) hat)
          · intro h2 t ht hat
            have hpre2 : ∀ u : Fin N, u.val < j.castSucc.val → a u = true →
                sc₂.feasible (resourceTrajectory sc₂ k a u.castSucc) (sc₂.loads u) :=
              fun u hu hau ↦ h2 u (Nat.lt_succ_of_lt hu) hau
            have hpre1 := hiff.mpr hpre2
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | hEq
            · exact hpre1 t hlt hat
            · cases Fin.ext hEq; exact (hstep_iff hpre1).mpr (h2 _ (Nat.lt_succ_self _) hat)
        refine ⟨hsucc_iff, fun h1 ↦ ?_⟩
        have hpre1 : ∀ u : Fin N, u.val < j.castSucc.val → a u = true →
            sc₁.feasible (resourceTrajectory sc₁ k a u.castSucc) (sc₁.loads u) :=
          fun u hu hau ↦ h1 u (Nat.lt_succ_of_lt hu) hau
        have hm := hmatch hpre1
        rw [resourceTrajectory_succ, resourceTrajectory_succ]
        cases haj : a j
        · simp [sc₁, sc₂, hm]
        · have hf1 := h1 j (Nat.lt_succ_self _) haj
          have hf2 := (hstep_iff hpre1).mp hf1
          rw [isStateFeasible_streamLoad_iff net initMarket s₁ _ hm.2.1 hm.2.2.2.1 j] at hf1
          rw [isStateFeasible_streamLoad_iff net initMarket s₂ _ hm.2.2.1 hm.2.2.2.2.1 j] at hf2
          dsimp only [sc₁, sc₂] at hm hf1 hf2 ⊢
          simp only [↓reduceIte, streamToScenario_serviceStep, streamToScenario_loads]
          refine ⟨by simp [hlane], by simp [hm.2.1], by simp [hm.2.2.1], by simp [hm.2.2.2.1],
            by simp [hm.2.2.2.2.1], Or.inr ⟨j, ?_, ?_⟩⟩
          · simp [max_eq_right hf1.2]
          · simp [max_eq_right hf2.2]
    have hlast := (hpref (Fin.last N)).1
    simp only [Fin.val_last, isFeasibleResourcePlan_iff] at hlast ⊢
    exact ⟨fun h t ht ↦ hlast.mp (fun u _ hu ↦ h u hu) t t.isLt ht,
      fun h t ht ↦ hlast.mpr (fun u _ hu ↦ h u hu) t t.isLt ht⟩
  have hfeas_eq : feasibleJointPlans sc₁ = feasibleJointPlans sc₂ := by
    ext π
    simp only [mem_feasibleJointPlans_iff, isFeasibleJointPlan_iff]
    exact forall_congr' fun k ↦ hres k (jointAssignInd π k)
  rw [optimalJointValue_def, optimalJointValue_def]
  have hval : ∀ π ∈ feasibleJointPlans sc₁, jointPlanValue sc₁ π = jointPlanValue sc₂ π := by
    intro π hπ
    have hπ1 : IsFeasibleJointPlan sc₁ π := (mem_feasibleJointPlans_iff sc₁ π).mp hπ
    have hπ2 : IsFeasibleJointPlan sc₂ π := (mem_feasibleJointPlans_iff sc₂ π).mp (hfeas_eq ▸ hπ)
    rw [jointPlanValue_streamToScenario_eq net initMarket s₁ hπ1,
      jointPlanValue_streamToScenario_eq net initMarket s₂ hπ2, hlane, hrew]
  refine le_antisymm
    (Finset.sup'_le _ _ fun π hπ ↦ (hval π hπ).trans_le (Finset.le_sup' _ (hfeas_eq ▸ hπ)))
    (Finset.sup'_le _ _ fun π hπ ↦
      (hval π (hfeas_eq.symm ▸ hπ)).symm.trans_le (Finset.le_sup' _ (hfeas_eq.symm ▸ hπ)))

private lemma jointPlanValue_streamDualPricePolicy_congr_of_rel [Finite L]
    {N : ℕ} (net : FluidNetworkData M L T) (initMarket : Fin K → M)
    {s₁ s₂ : ArrivalStream M L T N} {lamHat₁ lamHat₂ : L → Fin T → ℝ}
    {What₁ What₂ : M → ℕ → ℝ} {eps : ℝ}
    (hlane : s₁.lane = s₂.lane) (hrew : s₁.reward = s₂.reward)
    (hrel : ∀ i j : Fin N,
      (s₁.time i + (net.occTime (s₁.lane i) : ℝ) ≤ s₁.time j) ↔
        (s₂.time i + (net.occTime (s₂.lane i) : ℝ) ≤ s₂.time j))
    (hacc : ∀ j : Fin N,
      acceptWithMargin
        (dualPriceScore (s₁.reward j) (lamHat₁ (s₁.lane j) (s₁.hour j)) What₁
          (net.origin (s₁.lane j)) (net.dest (s₁.lane j))
          (s₁.hour j).val (net.occTime (s₁.lane j))) eps ↔
      acceptWithMargin
        (dualPriceScore (s₂.reward j) (lamHat₂ (s₂.lane j) (s₂.hour j)) What₂
          (net.origin (s₂.lane j)) (net.dest (s₂.lane j))
          (s₂.hour j).val (net.occTime (s₂.lane j))) eps) :
    jointPlanValue (streamToScenario net initMarket s₁)
        (streamDualPricePolicy net initMarket s₁ lamHat₁ What₁ eps) =
      jointPlanValue (streamToScenario net initMarket s₂)
        (streamDualPricePolicy net initMarket s₂ lamHat₂ What₂ eps) := by
  classical
  have : Fintype L := Fintype.ofFinite L
  set sc₁ := streamToScenario net initMarket s₁
  set sc₂ := streamToScenario net initMarket s₂
  set π₁ := streamDualPricePolicy net initMarket s₁ lamHat₁ What₁ eps
  set π₂ := streamDualPricePolicy net initMarket s₂ lamHat₂ What₂ eps
  have hπ₁_feas : IsFeasibleJointPlan sc₁ π₁ := by
    dsimp only [π₁, sc₁]; rw [streamDualPricePolicy_def]
    exact isFeasibleJointPlan_runDualPricePolicy _ _ _ _ _ _
  have hπ₂_feas : IsFeasibleJointPlan sc₂ π₂ := by
    dsimp only [π₂, sc₂]; rw [streamDualPricePolicy_def]
    exact isFeasibleJointPlan_runDualPricePolicy _ _ _ _ _ _
  have hsome_iff : ∀ (s : ArrivalStream M L T N) (lamHat : L → Fin T → ℝ) (What : M → ℕ → ℝ)
      (j : Fin N),
      ((streamDualPricePolicy net initMarket s lamHat What eps j).isSome = true) ↔
        (0 < planIdleCountBefore net initMarket s
          (streamDualPricePolicy net initMarket s lamHat What eps) (net.origin (s.lane j)) j ∧
         acceptWithMargin
          (dualPriceScore (s.reward j) (lamHat (s.lane j) (s.hour j)) What
            (net.origin (s.lane j)) (net.dest (s.lane j))
            (s.hour j).val (net.occTime (s.lane j))) eps) := by
    intro s lamHat What j
    set sc := streamToScenario net initMarket s
    set sa : Fin N → ResourceState M → Prop := fun t x ↦
      acceptWithMargin
        (dualPriceScore (sc.reward x (sc.loads t)) (lamHat (s.lane t) (s.hour t)) What
          (sc.loads t).origin (sc.loads t).dest (s.hour t).val (net.occTime (s.lane t))) eps
    have hπ_eq : streamDualPricePolicy net initMarket s lamHat What eps =
        runOnlinePolicy sc sa := by
      rw [streamDualPricePolicy_def, runDualPricePolicy_def]
    have hex_iff : (0 < planIdleCountBefore net initMarket s (runOnlinePolicy sc sa)
        (net.origin (s.lane j)) j) ↔
        ∃ k : Fin K, sc.feasible (onlineFleetState sc sa j.castSucc k) (sc.loads j) := by
      rw [planIdleCountBefore_def]
      simp only [Nat.cast_pos, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine exists_congr fun k ↦ ?_
      rw [onlineFleetState_eq_resourceTrajectory sc sa j.castSucc k,
        isStateFeasible_streamLoad_iff net initMarket s _
          (resourceTrajectory_driveClock_eq net initMarket s k _ j.castSucc)
          (resourceTrajectory_dutyClock_eq net initMarket s k _ j.castSucc) j]
    have hsa_eq : ∀ x : ResourceState M, sa j x ↔
        acceptWithMargin
          (dualPriceScore (s.reward j) (lamHat (s.lane j) (s.hour j)) What
            (net.origin (s.lane j)) (net.dest (s.lane j))
            (s.hour j).val (net.occTime (s.lane j))) eps := fun x ↦ by
      simp [sa, sc, streamRewardFn_streamLoad]
    rw [hπ_eq, hex_iff, runOnlinePolicy_apply]; dsimp only
    cases hsel : selectBestFeasibleTruck sc.feasible sc.reward
        (onlineFleetState sc sa j.castSucc) (sc.loads j) with
    | none =>
      have hno := (selectBestFeasibleTruck_spec sc.feasible sc.reward
        (onlineFleetState sc sa j.castSucc) (sc.loads j)).2.mp hsel
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      rintro ⟨k, hk⟩ _
      exact hno k hk
    | some kStar =>
      have hfeas : sc.feasible (onlineFleetState sc sa j.castSucc kStar) (sc.loads j) :=
        ((isBestFeasibleTruck_iff _ _ _ _ _).mp
          ((selectBestFeasibleTruck_spec sc.feasible sc.reward
            (onlineFleetState sc sa j.castSucc) (sc.loads j)).1 kStar hsel)).1
      rw [← hsa_eq (onlineFleetState sc sa j.castSucc kStar)]
      by_cases hcond : sa j (onlineFleetState sc sa j.castSucc kStar)
      · simp only [hcond, ↓reduceIte, Option.isSome_some, true_iff, and_true]
        exact ⟨kStar, hfeas⟩
      · simp [hcond]
  have hagree_nat : ∀ (n : ℕ) (hn : n < N), (π₁ ⟨n, hn⟩).isSome = (π₂ ⟨n, hn⟩).isSome := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      set j : Fin N := ⟨n, hn⟩
      have hidle_eq :
          planIdleCountBefore net initMarket s₁ π₁ (net.origin (s₁.lane j)) j =
            planIdleCountBefore net initMarket s₂ π₂ (net.origin (s₂.lane j)) j := by
        rw [planIdleCountBefore_eq_flow_balance net initMarket s₁ hπ₁_feas,
          planIdleCountBefore_eq_flow_balance net initMarket s₂ hπ₂_feas, hlane]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs
          · congr 2; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun ⟨hij, hl, hle, hs⟩ ↦ ?_, fun ⟨hij, hl, hle, hs⟩ ↦ ?_⟩
            · refine ⟨hij, hl, ?_, by rw [← ih i.val hij i.isLt]; exact hs⟩
              have hrel' := hrel i j
              rw [hlane, hl] at hrel'
              exact hrel'.mp hle
            · refine ⟨hij, hl, ?_, by rw [ih i.val hij i.isLt]; exact hs⟩
              have hrel' := hrel i j
              rw [hlane, hl] at hrel'
              exact hrel'.mpr hle
          · rfl
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs
          · congr 2; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨hij, hl, hs⟩ ↦ ⟨hij, hl, by rw [← ih i.val hij i.isLt]; exact hs⟩,
              fun ⟨hij, hl, hs⟩ ↦ ⟨hij, hl, by rw [ih i.val hij i.isLt]; exact hs⟩⟩
          · rfl
      rw [Bool.eq_iff_iff, hsome_iff s₁ lamHat₁ What₁ j, hsome_iff s₂ lamHat₂ What₂ j,
        hidle_eq, hacc j]
  have hagree : ∀ j : Fin N, (π₁ j).isSome = (π₂ j).isSome := fun j ↦ hagree_nat j.val j.isLt
  rw [jointPlanValue_streamToScenario_eq net initMarket s₁ hπ₁_feas,
    jointPlanValue_streamToScenario_eq net initMarket s₂ hπ₂_feas]
  simp only [hagree, hlane, hrew]

private abbrev StreamCellKey (L : Type*) [Fintype L] (T : ℕ) :=
  Σ n : L → ℕ,
    (Fin (∑ l : L, n l) ≃ Σ l : L, Fin (n l)) ×
    (Fin (∑ l : L, n l) → Fin T) ×
    (Fin (∑ l : L, n l) → Fin (∑ l : L, n l) → Bool)

private def cellPiece [Fintype L] (net : FluidNetworkData M L T) (K : ℕ)
    (Y : L → ℝ → Ω → ℝ) (key : StreamCellKey L T) : Set Ω :=
  let n := key.1
  let e := key.2.1
  let hh := key.2.2.1
  let rel := key.2.2.2
  {ω | (∀ l : L, laneCount net K Y l (T : ℝ) ω = (n l : ℝ)) ∧
    (∀ i j : Fin (∑ l : L, n l), i < j →
      laneJumpTime net K Y (e i).1 (e i).2.val ω <
        laneJumpTime net K Y (e j).1 (e j).2.val ω) ∧
    (∀ i : Fin (∑ l : L, n l),
      ((hh i).val : ℝ) ≤ laneJumpTime net K Y (e i).1 (e i).2.val ω ∧
      laneJumpTime net K Y (e i).1 (e i).2.val ω < ((hh i).val : ℝ) + 1) ∧
    (∀ i j : Fin (∑ l : L, n l),
      rel i j = true ↔
        laneJumpTime net K Y (e i).1 (e i).2.val ω + (net.occTime (e i).1 : ℝ) ≤
          laneJumpTime net K Y (e j).1 (e j).2.val ω)}

private lemma measurableSet_cellPiece [Fintype L] [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (hY : ProbabilityTheory.IsIndepUnitPoissonFamily μ Y)
    (hnn : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h) (key : StreamCellKey L T) :
    MeasurableSet (cellPiece net K Y key) := by
  have hY' : ∀ l : L, ProbabilityTheory.IsUnitPoissonProcess μ (Y l) :=
    (ProbabilityTheory.isIndepUnitPoissonFamily_iff.mp hY).2
  rcases key with ⟨n, e, hh, rel⟩
  have jumpMeas : ∀ i : Fin (∑ l : L, n l),
      Measurable (laneJumpTime net K Y (e i).1 (e i).2.val) := fun i ↦
    measurable_laneJumpTime net K Y (e i).1 (e i).2.val (hY' _) (hnn _)
  have h1 : MeasurableSet {ω | ∀ l : L, laneCount net K Y l (T : ℝ) ω = (n l : ℝ)} := by
    rw [show {ω | ∀ l : L, laneCount net K Y l (T : ℝ) ω = (n l : ℝ)} =
        ⋂ l : L, (laneCount net K Y l (T : ℝ)) ⁻¹' {(n l : ℝ)} by ext; simp]
    exact MeasurableSet.iInter fun l ↦ (measurableSet_singleton _).preimage <| by
      rw [laneCount_def]
      exact (hY' l).isLevyProcess.measurable_eval
        (mul_nonneg (Nat.cast_nonneg K) (fluidCumArrival_nonneg net l (hnn l) (T : ℝ)))
  have h2 : MeasurableSet {ω | ∀ i j : Fin (∑ l : L, n l), i < j →
      laneJumpTime net K Y (e i).1 (e i).2.val ω <
        laneJumpTime net K Y (e j).1 (e j).2.val ω} := by
    rw [show {ω | ∀ i j : Fin (∑ l : L, n l), i < j →
        laneJumpTime net K Y (e i).1 (e i).2.val ω <
          laneJumpTime net K Y (e j).1 (e j).2.val ω} =
        ⋂ i, ⋂ j, ⋂ (_ : i < j), {ω | laneJumpTime net K Y (e i).1 (e i).2.val ω <
          laneJumpTime net K Y (e j).1 (e j).2.val ω} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (jumpMeas i) (jumpMeas j)
  have h3 : MeasurableSet {ω | ∀ i : Fin (∑ l : L, n l),
      ((hh i).val : ℝ) ≤ laneJumpTime net K Y (e i).1 (e i).2.val ω ∧
      laneJumpTime net K Y (e i).1 (e i).2.val ω < ((hh i).val : ℝ) + 1} := by
    rw [show {ω | ∀ i : Fin (∑ l : L, n l),
        ((hh i).val : ℝ) ≤ laneJumpTime net K Y (e i).1 (e i).2.val ω ∧
        laneJumpTime net K Y (e i).1 (e i).2.val ω < ((hh i).val : ℝ) + 1} =
        ⋂ i, (laneJumpTime net K Y (e i).1 (e i).2.val) ⁻¹'
          Set.Ico ((hh i).val : ℝ) (((hh i).val : ℝ) + 1) by ext; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage (jumpMeas i)
  have h4 : MeasurableSet {ω | ∀ i j : Fin (∑ l : L, n l),
      rel i j = true ↔
        laneJumpTime net K Y (e i).1 (e i).2.val ω + (net.occTime (e i).1 : ℝ) ≤
          laneJumpTime net K Y (e j).1 (e j).2.val ω} := by
    rw [show {ω | ∀ i j : Fin (∑ l : L, n l),
        rel i j = true ↔
          laneJumpTime net K Y (e i).1 (e i).2.val ω + (net.occTime (e i).1 : ℝ) ≤
            laneJumpTime net K Y (e j).1 (e j).2.val ω} =
        ⋂ i, ⋂ j, {ω | rel i j = true ↔
          laneJumpTime net K Y (e i).1 (e i).2.val ω + (net.occTime (e i).1 : ℝ) ≤
            laneJumpTime net K Y (e j).1 (e j).2.val ω} by ext; simp]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    cases hrij : rel i j
    · simp only [Bool.false_eq_true, false_iff, not_le]
      exact measurableSet_lt (jumpMeas j) ((jumpMeas i).add measurable_const)
    · simp only [true_iff]
      exact measurableSet_le ((jumpMeas i).add measurable_const) (jumpMeas j)
  exact h1.inter (h2.inter (h3.inter h4))

private lemma fin_strictMono_equiv_eq_refl {N : ℕ} (g : Fin N ≃ Fin N)
    (hg : StrictMono g) (hgs : StrictMono g.symm) : ∀ i : Fin N, g i = i := by
  have hle : ∀ (f : Fin N → Fin N), StrictMono f → ∀ i : Fin N, i.val ≤ (f i).val := by
    intro f hf ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk))
        (hf (Nat.lt_succ_self k)))
  intro i
  have h1 : i.val ≤ (g i).val := hle g hg i
  have h2 : (g i).val ≤ (g.symm (g i)).val := hle g.symm hgs (g i)
  rw [g.symm_apply_apply] at h2
  exact Fin.ext (le_antisymm h2 h1)

private lemma exists_cellPiece_of_simple [Fintype L]
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (cellReward : L → Fin T → ℝ) {ω : Ω} (hsimple : IsSimpleLaneFamily net K Y ω) :
    ∃ key : StreamCellKey L T, ω ∈ cellPiece net K Y key := by
  classical
  set ps := poissonArrivalStream net K Y cellReward ω
  have hN : ps.1 = ∑ l : L, Nat.floor (laneCount net K Y l (T : ℝ) ω) :=
    poissonArrivalStream_length_eq_of_simple net K Y cellReward hsimple
  obtain ⟨e0, he0⟩ := poissonArrivalStream_jump_bij_of_simple net K Y cellReward hsimple
  let n : L → ℕ := fun l ↦ Nat.floor (laneCount net K Y l (T : ℝ) ω)
  let e : Fin (∑ l : L, n l) ≃ Σ l : L, Fin (n l) :=
    (Fin.castOrderIso hN).symm.toEquiv.trans e0
  let hh : Fin (∑ l : L, n l) → Fin T := fun i ↦ ps.2.hour (Fin.cast hN.symm i)
  let rel : Fin (∑ l : L, n l) → Fin (∑ l : L, n l) → Bool := fun i j ↦
    decide (laneJumpTime net K Y (e i).1 (e i).2.val ω + (net.occTime (e i).1 : ℝ) ≤
      laneJumpTime net K Y (e j).1 (e j).2.val ω)
  have he_time : ∀ i : Fin (∑ l : L, n l),
      laneJumpTime net K Y (e i).1 (e i).2.val ω = ps.2.time (Fin.cast hN.symm i) :=
    fun i ↦ (he0 (Fin.cast hN.symm i)).2.symm
  refine ⟨⟨n, e, hh, rel⟩, fun l ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨m, hm⟩ := ((isSimpleLaneFamily_iff net K Y ω).mp hsimple).2.2.2.1 l (T : ℝ)
      ⟨Nat.cast_nonneg T, le_rfl⟩
    dsimp only [n]; rw [hm, Nat.floor_natCast]
  · rw [he_time i, he_time j]; exact ps.2.strictMono_time hij
  · rw [he_time i]; exact ⟨ps.2.hour_le_time _, ps.2.time_lt_hour_succ _⟩
  · simp [rel]

private lemma stream_data_of_mem_cellPiece [Fintype L]
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (cellReward : L → Fin T → ℝ) {key : StreamCellKey L T} {ω : Ω}
    (hsimple : IsSimpleLaneFamily net K Y ω) (hmem : ω ∈ cellPiece net K Y key) :
    let ps := poissonArrivalStream net K Y cellReward ω
    ∃ hN : ps.1 = ∑ l : L, key.1 l,
      (∀ i : Fin ps.1, ps.2.lane i = (key.2.1 (Fin.cast hN i)).1) ∧
      (∀ i : Fin ps.1, ps.2.hour i = key.2.2.1 (Fin.cast hN i)) ∧
      (∀ i : Fin ps.1, ps.2.reward i =
        cellReward (key.2.1 (Fin.cast hN i)).1 (key.2.2.1 (Fin.cast hN i))) ∧
      (∀ i j : Fin ps.1,
        (ps.2.time i + (net.occTime (ps.2.lane i) : ℝ) ≤ ps.2.time j) ↔
          key.2.2.2 (Fin.cast hN i) (Fin.cast hN j) = true) := by
  dsimp only
  rcases key with ⟨n, e, hh, rel⟩
  rcases hmem with ⟨hn_eq, he_mono, hhh, hrel⟩
  have hn : (fun l : L ↦ Nat.floor (laneCount net K Y l (T : ℝ) ω)) = n := by
    ext l; rw [hn_eq l, Nat.floor_natCast]
  set ps := poissonArrivalStream net K Y cellReward ω
  obtain ⟨e0, he0⟩ := poissonArrivalStream_jump_bij_of_simple net K Y cellReward hsimple
  have hN : ps.1 = ∑ l : L, n l := by
    rw [poissonArrivalStream_length_eq_of_simple net K Y cellReward hsimple, hn]
  refine ⟨hN, ?_⟩
  let e' : Fin (∑ l : L, n l) ≃ Σ l : L, Fin (n l) :=
    (Fin.castOrderIso hN).symm.toEquiv.trans
      (e0.trans (Equiv.sigmaCongrRight fun l ↦ (Fin.castOrderIso (congrFun hn l)).toEquiv))
  have he'_fst : ∀ i : Fin (∑ l : L, n l),
      (e' i).1 = ps.2.lane (Fin.cast hN.symm i) := fun i ↦
    (he0 (Fin.cast hN.symm i)).1.symm
  have he'_time : ∀ i : Fin (∑ l : L, n l),
      laneJumpTime net K Y (e' i).1 (e' i).2.val ω = ps.2.time (Fin.cast hN.symm i) := fun i ↦
    (he0 (Fin.cast hN.symm i)).2.symm
  have he'_mono : StrictMono (fun i ↦ laneJumpTime net K Y (e' i).1 (e' i).2.val ω) :=
    fun i j hij ↦ by dsimp only; rw [he'_time i, he'_time j]; exact ps.2.strictMono_time hij
  have he_eq : e' = e := by
    let g : Fin (∑ l : L, n l) ≃ Fin (∑ l : L, n l) := e.trans e'.symm
    have hg : StrictMono g := fun i j hij ↦ by
      by_contra hnot
      have hτle := he'_mono.monotone (le_of_not_gt hnot)
      have hgi : e' (g i) = e i := e'.apply_symm_apply (e i)
      have hgj : e' (g j) = e j := e'.apply_symm_apply (e j)
      rw [hgi, hgj] at hτle
      exact not_lt_of_ge hτle (he_mono i j hij)
    have hgs : StrictMono g.symm := fun i j hij ↦ by
      by_contra hnot
      have hτle : laneJumpTime net K Y (e (g.symm j)).1 (e (g.symm j)).2.val ω ≤
          laneJumpTime net K Y (e (g.symm i)).1 (e (g.symm i)).2.val ω := by
        rcases eq_or_lt_of_le (le_of_not_gt hnot) with hEq | hlt
        · rw [hEq]
        · exact (he_mono _ _ hlt).le
      have hgsi : e (g.symm i) = e' i := e.apply_symm_apply (e' i)
      have hgsj : e (g.symm j) = e' j := e.apply_symm_apply (e' j)
      rw [hgsi, hgsj] at hτle
      exact not_lt_of_ge hτle (he'_mono hij)
    refine Equiv.ext fun i ↦ ?_
    simpa [g] using (congrArg e' (fin_strictMono_equiv_eq_refl g hg hgs i)).symm
  have htime_eq : ∀ i : Fin ps.1, ps.2.time i =
      laneJumpTime net K Y (e (Fin.cast hN i)).1 (e (Fin.cast hN i)).2.val ω := fun i ↦ by
    rw [← he_eq, he'_time (Fin.cast hN i)]; simp
  have hlane_eq : ∀ i : Fin ps.1, ps.2.lane i = (e (Fin.cast hN i)).1 := fun i ↦ by
    rw [← he_eq, he'_fst (Fin.cast hN i)]; simp
  have hhour_eq : ∀ i : Fin ps.1, ps.2.hour i = hh (Fin.cast hN i) := fun i ↦ by
    rw [arrivalStream_hour_eq_iff, htime_eq i]; exact hhh (Fin.cast hN i)
  refine ⟨hlane_eq, hhour_eq, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [poissonArrivalStream_reward_eq net K Y cellReward ω i, hlane_eq i, hhour_eq i]
  · rw [htime_eq i, htime_eq j, hlane_eq i, hrel (Fin.cast hN i) (Fin.cast hN j)]

/-- The optimal offline fleet value on `poissonArrivalStream` is `AEStronglyMeasurable` with
respect to `μ`. -/
theorem aestronglyMeasurable_optimalJointValue_poissonArrivalStream [Fintype L]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (initMarket : Fin K → M) (cellReward : L → Fin T → ℝ)
    (hY : ProbabilityTheory.IsIndepUnitPoissonFamily μ Y)
    (hnn : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h) :
    AEStronglyMeasurable (fun ω ↦ optimalJointValue
      (streamToScenario net initMarket (poissonArrivalStream net K Y cellReward ω).2)) μ := by
  have hgood : ∀ᵐ ω ∂μ, ω ∈ {ω | IsSimpleLaneFamily net K Y ω} :=
    ae_isSimpleLaneFamily net K Y hY hnn
  have hcov : ∀ᵐ ω ∂μ, ∃ key : StreamCellKey L T, ω ∈ cellPiece net K Y key := by
    filter_upwards [hgood] with ω hsimple
    exact exists_cellPiece_of_simple net K Y cellReward hsimple
  refine aestronglyMeasurable_of_countable_const_on
    (measurableSet_cellPiece net K Y hY hnn) hgood hcov fun key ω₁ h₁ ω₂ h₂ ↦ ?_
  have hd₁ := stream_data_of_mem_cellPiece net K Y cellReward h₁.2 h₁.1
  have hd₂ := stream_data_of_mem_cellPiece net K Y cellReward h₂.2 h₂.1
  generalize hps₁ : poissonArrivalStream net K Y cellReward ω₁ = ps₁ at hd₁ ⊢
  generalize hps₂ : poissonArrivalStream net K Y cellReward ω₂ = ps₂ at hd₂ ⊢
  rcases ps₁ with ⟨N₁, s₁⟩; rcases ps₂ with ⟨N₂, s₂⟩
  rcases hd₁ with ⟨hN₁, hl₁, _, hr₁, hrel₁⟩
  rcases hd₂ with ⟨hN₂, hl₂, _, hr₂, hrel₂⟩
  have hN₁₂ : N₁ = N₂ := hN₁.trans hN₂.symm
  subst hN₁₂
  refine optimalJointValue_congr_of_rel net initMarket ?_ ?_ ?_
  · ext i; rw [hl₁ i, hl₂ i]
  · ext i; rw [hr₁ i, hr₂ i]
  · intro i j; rw [hrel₁ i j, hrel₂ i j]

/-- The realized online dual-price policy value on `poissonArrivalStream` is
`AEStronglyMeasurable` with respect to the product measure `μ_tr.prod μ`. -/
theorem aestronglyMeasurable_policyValue_poissonArrivalStream [Fintype L]
    [MeasurableSpace Ω_tr] [MeasurableSpace Ω]
    {μ_tr : Measure Ω_tr} {μ : Measure Ω}
    (net : FluidNetworkData M L T) (K : ℕ) (Y : L → ℝ → Ω → ℝ)
    (initMarket : Fin K → M) (cellReward : L → Fin T → ℝ)
    (lamHat : Ω_tr → L → Fin T → ℝ) (What : Ω_tr → M → ℕ → ℝ) (eps : ℝ)
    (hY : ProbabilityTheory.IsIndepUnitPoissonFamily μ Y)
    (hnn : ∀ l : L, ∀ h : Fin T, 0 ≤ net.arrivalRate l h)
    (hlam : ∀ l : L, ∀ h : Fin T, Measurable fun ω_tr ↦ lamHat ω_tr l h)
    (hW : ∀ m : M, ∀ t : ℕ, Measurable fun ω_tr ↦ What ω_tr m t) :
    AEStronglyMeasurable (fun p : Ω_tr × Ω ↦
      jointPlanValue
        (streamToScenario net initMarket (poissonArrivalStream net K Y cellReward p.2).2)
        (streamDualPricePolicy net initMarket (poissonArrivalStream net K Y cellReward p.2).2
          (lamHat p.1) (What p.1) eps)) (μ_tr.prod μ) := by
  rcases isEmpty_or_nonempty L with hEmp | ⟨⟨l₀⟩⟩
  · have hconst : ∀ p : Ω_tr × Ω,
        jointPlanValue
          (streamToScenario net initMarket (poissonArrivalStream net K Y cellReward p.2).2)
          (streamDualPricePolicy net initMarket (poissonArrivalStream net K Y cellReward p.2).2
            (lamHat p.1) (What p.1) eps) =
        net.omega * ∑ k : Fin K, net.termVal (initMarket k) := by
      intro p
      set ps := poissonArrivalStream net K Y cellReward p.2
      have hsimple : IsSimpleLaneFamily net K Y p.2 :=
        (isSimpleLaneFamily_iff net K Y p.2).mpr ⟨isEmptyElim, isEmptyElim, isEmptyElim,
          isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
      have hN0 : ps.1 = 0 :=
        (poissonArrivalStream_length_eq_of_simple net K Y cellReward hsimple).trans
          (Finset.sum_eq_zero fun l _ ↦ isEmptyElim l)
      have hfeas : IsFeasibleJointPlan (streamToScenario net initMarket ps.2)
          (streamDualPricePolicy net initMarket ps.2 (lamHat p.1) (What p.1) eps) := by
        rw [streamDualPricePolicy_def]
        exact isFeasibleJointPlan_runDualPricePolicy _ _ _ _ _ _
      rw [jointPlanValue_streamToScenario_eq net initMarket _ hfeas]
      have h0 : ∀ f : Fin ps.1 → ℝ, ∑ i, f i = 0 :=
        fun f ↦ Finset.sum_eq_zero fun i _ ↦ by have := i.isLt; omega
      rw [h0, h0, zero_add, mul_zero, add_zero]
    simpa [hconst] using aestronglyMeasurable_const
  · have : IsProbabilityMeasure μ :=
      ((ProbabilityTheory.isIndepUnitPoissonFamily_iff.mp hY).2 l₀).isProbabilityMeasure
    let acceptSet : (key : StreamCellKey L T) → (Fin (∑ l : L, key.1 l) → Bool) → Set Ω_tr :=
      fun key b ↦ {ω_tr | ∀ j : Fin (∑ l : L, key.1 l), b j = true ↔
        acceptWithMargin
          (dualPriceScore (cellReward (key.2.1 j).1 (key.2.2.1 j))
            (lamHat ω_tr (key.2.1 j).1 (key.2.2.1 j)) (What ω_tr)
            (net.origin (key.2.1 j).1) (net.dest (key.2.1 j).1)
            (key.2.2.1 j).val (net.occTime (key.2.1 j).1)) eps}
    let S : (Σ key : StreamCellKey L T, Fin (∑ l : L, key.1 l) → Bool) → Set (Ω_tr × Ω) :=
      fun ⟨key, b⟩ ↦ acceptSet key b ×ˢ cellPiece net K Y key
    have hS : ∀ a, MeasurableSet (S a) := by
      rintro ⟨⟨n, e, hh, rel⟩, b⟩
      refine MeasurableSet.prod ?_ (measurableSet_cellPiece net K Y hY hnn ⟨n, e, hh, rel⟩)
      have hEq : acceptSet ⟨n, e, hh, rel⟩ b =
          ⋂ j : Fin (∑ l : L, n l), {ω_tr | b j = true ↔
            -eps ≤ cellReward (e j).1 (hh j) - lamHat ω_tr (e j).1 (hh j) +
              (What ω_tr (net.dest (e j).1) ((hh j).val + net.occTime (e j).1) -
                What ω_tr (net.origin (e j).1) ((hh j).val + net.occTime (e j).1))} := by
        ext ω_tr
        simp only [acceptSet, Set.mem_iInter, Set.mem_ofPred_eq, acceptWithMargin_iff,
          dualPriceScore_def, spatialGradient_def]
      rw [hEq]
      refine MeasurableSet.iInter fun j ↦ ?_
      have hsc_meas : Measurable fun ω_tr ↦
          cellReward (e j).1 (hh j) - lamHat ω_tr (e j).1 (hh j) +
            (What ω_tr (net.dest (e j).1) ((hh j).val + net.occTime (e j).1) -
              What ω_tr (net.origin (e j).1) ((hh j).val + net.occTime (e j).1)) :=
        (measurable_const.sub (hlam (e j).1 (hh j))).add ((hW _ _).sub (hW _ _))
      cases hbj : b j
      · simp only [Bool.false_eq_true, false_iff, not_le]
        exact measurableSet_lt hsc_meas measurable_const
      · simp only [true_iff]
        exact measurableSet_le measurable_const hsc_meas
    have hgood : ∀ᵐ p : Ω_tr × Ω ∂(μ_tr.prod μ),
        p ∈ {p : Ω_tr × Ω | IsSimpleLaneFamily net K Y p.2} :=
      Measure.quasiMeasurePreserving_snd.ae (ae_isSimpleLaneFamily net K Y hY hnn)
    have hcov : ∀ᵐ p : Ω_tr × Ω ∂(μ_tr.prod μ),
        ∃ a : Σ key : StreamCellKey L T, Fin (∑ l : L, key.1 l) → Bool, p ∈ S a := by
      classical
      filter_upwards [hgood] with ⟨ω_tr, ω⟩ hsimple
      obtain ⟨key, hmem⟩ := exists_cellPiece_of_simple net K Y cellReward hsimple
      let b : Fin (∑ l : L, key.1 l) → Bool := fun j ↦
        decide (acceptWithMargin
          (dualPriceScore (cellReward (key.2.1 j).1 (key.2.2.1 j))
            (lamHat ω_tr (key.2.1 j).1 (key.2.2.1 j)) (What ω_tr)
            (net.origin (key.2.1 j).1) (net.dest (key.2.1 j).1)
            (key.2.2.1 j).val (net.occTime (key.2.1 j).1)) eps)
      exact ⟨⟨key, b⟩, fun j ↦ by simp [b], hmem⟩
    refine aestronglyMeasurable_of_countable_const_on hS hgood hcov
      fun ⟨key, b⟩ p₁ hp₁ p₂ hp₂ ↦ ?_
    rcases p₁ with ⟨ω_tr₁, ω₁⟩; rcases p₂ with ⟨ω_tr₂, ω₂⟩
    have hd₁ := stream_data_of_mem_cellPiece net K Y cellReward hp₁.2 hp₁.1.2
    have hd₂ := stream_data_of_mem_cellPiece net K Y cellReward hp₂.2 hp₂.1.2
    generalize hps₁ : poissonArrivalStream net K Y cellReward ω₁ = ps₁ at hd₁ ⊢
    generalize hps₂ : poissonArrivalStream net K Y cellReward ω₂ = ps₂ at hd₂ ⊢
    rcases ps₁ with ⟨N₁, s₁⟩; rcases ps₂ with ⟨N₂, s₂⟩
    rcases hd₁ with ⟨hN₁, hl₁, hh₁, hr₁, hrel₁⟩
    rcases hd₂ with ⟨hN₂, hl₂, hh₂, hr₂, hrel₂⟩
    have hN₁₂ : N₁ = N₂ := hN₁.trans hN₂.symm
    subst hN₁₂
    refine jointPlanValue_streamDualPricePolicy_congr_of_rel net initMarket ?_ ?_ ?_ ?_
    · ext i; rw [hl₁ i, hl₂ i]
    · ext i; rw [hr₁ i, hr₂ i]
    · intro i j; rw [hrel₁ i j, hrel₂ i j]
    · intro j
      rw [hr₁ j, hl₁ j, hh₁ j, hr₂ j, hl₂ j, hh₂ j, ← hp₁.1.1 (Fin.cast hN₁ j),
        ← hp₂.1.1 (Fin.cast hN₂ j)]

end PoissonStreamMeasurability

end Papers.arxiv_2607_16891

end
