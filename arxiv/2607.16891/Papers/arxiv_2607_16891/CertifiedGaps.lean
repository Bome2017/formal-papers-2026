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

public import Papers.arxiv_2607_16891.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certified Optimality Gaps, Exactness, and Busy-Time Double-Counting

This module formalizes Section 4 of Aswin Chandrasekaran, *"Certified-Gap
Dual-Price Policies for Real-Time Truckload Bid Acceptance with Relocating, Clock-Constrained
Resources"* (`arXiv:2607.16891v1`):

* **Theorem 1**: pointwise weak duality `V^π(ξ) ≤ V*(ξ) ≤ L(λ; ξ)`, exact
  Lagrangian gap decomposition, observable certificate `V*(ξ) - V^π(ξ) ≤ gap(ξ)` (including its
  specialization to `runDualPricePolicy`), and invariance under permissive-corner discretization.
* **Proposition 1**: primal-dual exactness and zero gap when per-resource
  optimizers satisfy joint primal feasibility and complementary slackness.
* **Lemma 1**: busy-time value drop `D_time = Ŵ(m, t) - Ŵ(m, t') ≥ 0`,
  splitting of the naive continuation `Ŵ(δ, t + tt) - Ŵ(o, t) = D_place - D_time`, and exact
  unrolling of `D_time` as the best dual-netted service chain departing `m` within `[t, t')`.

## Source correspondence

* `\label{thm:cert}` (§4, Theorem 1): `jointPlanValue_le_optimalJointValue`,
  `lagrangianBound_sub_jointPlanValue_eq`, `jointPlanValue_le_lagrangianBound`,
  `optimalJointValue_le_lagrangianBound`, `certified_optimality_gap`,
  `certified_optimality_gap_runDualPricePolicy`, `certified_gap_permissive_discretization`.
* `\label{prop:exact}` (§4, Proposition 1): `exactness_of_primalFeasible_and_compSlack`.
* `\label{lem:doublecount}` (§4, Lemma 1): `busyTimeDrop`, `naiveContinuation`, `naiveScore`,
  `aggValueToGo_antitone_on_grid`, `busyTimeDrop_aggValueToGo_nonneg`,
  `naiveContinuation_eq_spatialGradient_sub_busyTimeDrop`,
  `naiveScore_eq_dualPriceScore_sub_busyTimeDrop`, `IsValidGridChain`, `gridChainValue`,
  `gridChainValue_le_busyTimeDrop`, `exists_isValidGridChain_busyTimeDrop_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_16891

/-! ### Section 4: Theorem 1 and Proposition 1 -/

section CertifiedGaps

variable {M : Type*} {K N : ℕ}

/-- Any feasible joint plan `π` attains value at most the optimal scenario value `V*(ξ)`. -/
theorem jointPlanValue_le_optimalJointValue {sc : FleetScenario M K N} {π : JointPlan K N}
    (hπ : IsFeasibleJointPlan sc π) :
    jointPlanValue sc π ≤ optimalJointValue sc := by
  rw [optimalJointValue_def]
  exact Finset.le_sup' (jointPlanValue sc) ((mem_feasibleJointPlans_iff sc π).2 hπ)

/-- Exact Lagrangian gap decomposition: for any joint plan `π` and dual prices `lam`, the certified
gap `L(λ; ξ) - V^π(ξ)` decomposes into the sum of dual complementary-slackness terms
`∑_t λ_t (1 - ∑_k a_t^{(k)})` plus the sum of per-resource subproblem optimality gaps
`∑_k (V^k_λ - V^{k,π}_λ)`. -/
theorem lagrangianBound_sub_jointPlanValue_eq (sc : FleetScenario M K N) (lam : Fin N → ℝ)
    (π : JointPlan K N) :
    lagrangianBound sc lam - jointPlanValue sc π =
      (∑ t : Fin N,
          lam t * (1 - ∑ k : Fin K, if jointAssignInd π k t then (1 : ℝ) else 0)) +
        ∑ k : Fin K,
          (subproblemOptimalValue sc k lam -
            dualResourcePlanValue sc k lam (jointAssignInd π k)) := by
  rw [lagrangianBound_def, jointPlanValue_def]
  have hprimal :
      (∑ k : Fin K, resourcePlanReward sc k (jointAssignInd π k)) =
        (∑ k : Fin K, dualResourcePlanValue sc k lam (jointAssignInd π k)) +
          ∑ k : Fin K, ∑ t : Fin N, if jointAssignInd π k t then lam t else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h := dualResourcePlanValue_eq_sub_sum sc k lam (jointAssignInd π k)
    linarith
  have hswap :
      (∑ k : Fin K, ∑ t : Fin N, if jointAssignInd π k t then lam t else 0) =
        ∑ t : Fin N, lam t * ∑ k : Fin K, if jointAssignInd π k t then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  have hdual :
      (∑ t : Fin N, lam t) -
          (∑ t : Fin N, lam t * ∑ k : Fin K, if jointAssignInd π k t then (1 : ℝ) else 0) =
        ∑ t : Fin N,
          lam t * (1 - ∑ k : Fin K, if jointAssignInd π k t then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have hsub :
      (∑ k : Fin K, subproblemOptimalValue sc k lam) -
          (∑ k : Fin K, dualResourcePlanValue sc k lam (jointAssignInd π k)) =
        ∑ k : Fin K,
          (subproblemOptimalValue sc k lam -
            dualResourcePlanValue sc k lam (jointAssignInd π k)) := by
    rw [← Finset.sum_sub_distrib]
  linarith

/-- Weak duality for any feasible joint plan `π` and nonnegative dual prices `λ ≥ 0`:
`V^π(ξ) ≤ L(λ; ξ)`. -/
theorem jointPlanValue_le_lagrangianBound {sc : FleetScenario M K N} {π : JointPlan K N}
    (hπ : IsFeasibleJointPlan sc π) {lam : Fin N → ℝ} (hlam : ∀ t : Fin N, 0 ≤ lam t) :
    jointPlanValue sc π ≤ lagrangianBound sc lam := by
  have hdiff : 0 ≤ lagrangianBound sc lam - jointPlanValue sc π := by
    rw [lagrangianBound_sub_jointPlanValue_eq]
    refine add_nonneg (Finset.sum_nonneg fun t _ ↦ ?_) (Finset.sum_nonneg fun k _ ↦ ?_)
    · refine mul_nonneg (hlam t) ?_
      linarith [sum_jointAssignInd_le_one π t]
    · have hk := dualResourcePlanValue_le_subproblemOptimalValue
        ((isFeasibleJointPlan_iff sc π).1 hπ k) lam
      linarith
  linarith

/-- Pointwise weak duality `V*(ξ) ≤ L(λ; ξ)` holds on every scenario `sc` for every nonnegative dual
vector `λ ≥ 0`. -/
theorem optimalJointValue_le_lagrangianBound (sc : FleetScenario M K N) {lam : Fin N → ℝ}
    (hlam : ∀ t : Fin N, 0 ≤ lam t) :
    optimalJointValue sc ≤ lagrangianBound sc lam := by
  rw [optimalJointValue_def, Finset.sup'_le_iff]
  intro π hπ
  exact jointPlanValue_le_lagrangianBound ((mem_feasibleJointPlans_iff sc π).1 hπ) hlam

/-- Theorem 1: for any nonnegative dual vector `λ ≥ 0` and any feasible joint
policy `π` on scenario `sc`, `V^π(ξ) ≤ V*(ξ) ≤ L(λ; ξ)`, so the observable gap
`gap(ξ) = L(λ; ξ) - V^π(ξ)` is nonnegative and upper-bounds the true suboptimality
`V*(ξ) - V^π(ξ)`. -/
theorem certified_optimality_gap {sc : FleetScenario M K N} {π : JointPlan K N}
    (hπ : IsFeasibleJointPlan sc π) {lam : Fin N → ℝ} (hlam : ∀ t : Fin N, 0 ≤ lam t) :
    jointPlanValue sc π ≤ optimalJointValue sc ∧
      optimalJointValue sc ≤ lagrangianBound sc lam ∧
      optimalJointValue sc - jointPlanValue sc π ≤ certifiedGap sc lam π ∧
      0 ≤ certifiedGap sc lam π := by
  have h1 := jointPlanValue_le_optimalJointValue hπ
  have h2 := optimalJointValue_le_lagrangianBound sc hlam
  rw [certifiedGap_def]
  refine ⟨h1, h2, by linarith, by linarith⟩

/-- Theorem 1 applied directly to the executable dual-price policy `runDualPricePolicy` for
arbitrary surrogate tables `(lamHat, What)`, arbitrary margin `eps`, and arbitrary bound duals
`lam ≥ 0`: surrogate quality degrades policy value but never invalidates the certificate. -/
theorem certified_optimality_gap_runDualPricePolicy (sc : FleetScenario M K N)
    (lamHat : Fin N → ℝ) (What : M → ℕ → ℝ) (hourOf ttOf : Fin N → ℕ) (eps : ℝ)
    {lam : Fin N → ℝ} (hlam : ∀ t : Fin N, 0 ≤ lam t) :
    let π := runDualPricePolicy sc lamHat What hourOf ttOf eps
    jointPlanValue sc π ≤ optimalJointValue sc ∧
      optimalJointValue sc ≤ lagrangianBound sc lam ∧
      optimalJointValue sc - jointPlanValue sc π ≤ certifiedGap sc lam π ∧
      0 ≤ certifiedGap sc lam π :=
  certified_optimality_gap (isFeasibleJointPlan_runDualPricePolicy sc lamHat What hourOf ttOf eps)
    hlam

/-- Theorem 1 (permissive-corner discretization invariance): if per-resource discretized bounds
`Vtilde k` upper-bound the exact per-resource subproblem values `V^k_λ(x_k(0); ξ) ≤ Vtilde k`,
then the discretized Lagrangian bound `Ltilde = ∑_t λ_t + ∑_k Vtilde k` satisfies
`V^π(ξ) ≤ V*(ξ) ≤ L(λ; ξ) ≤ Ltilde` and `0 ≤ V*(ξ) - V^π(ξ) ≤ Ltilde - V^π(ξ)`. -/
theorem certified_gap_permissive_discretization {sc : FleetScenario M K N} {π : JointPlan K N}
    (hπ : IsFeasibleJointPlan sc π) {lam : Fin N → ℝ} (hlam : ∀ t : Fin N, 0 ≤ lam t)
    {Vtilde : Fin K → ℝ} (hperm : ∀ k : Fin K, subproblemOptimalValue sc k lam ≤ Vtilde k) :
    jointPlanValue sc π ≤ optimalJointValue sc ∧
      lagrangianBound sc lam ≤ (∑ t : Fin N, lam t) + (∑ k : Fin K, Vtilde k) ∧
      optimalJointValue sc - jointPlanValue sc π ≤
        ((∑ t : Fin N, lam t) + (∑ k : Fin K, Vtilde k)) - jointPlanValue sc π ∧
      0 ≤ ((∑ t : Fin N, lam t) + (∑ k : Fin K, Vtilde k)) - jointPlanValue sc π := by
  have hsum : (∑ k : Fin K, subproblemOptimalValue sc k lam) ≤ ∑ k : Fin K, Vtilde k :=
    Finset.sum_le_sum fun k _ ↦ hperm k
  have hlag : lagrangianBound sc lam ≤ (∑ t : Fin N, lam t) + ∑ k : Fin K, Vtilde k := by
    rw [lagrangianBound_def]
    linarith
  have hopt := optimalJointValue_le_lagrangianBound sc hlam
  have hval := jointPlanValue_le_optimalJointValue hπ
  exact ⟨hval, hlag, by linarith, by linarith⟩

/-- Proposition 1: if `lamStar ≥ 0` and a primal-feasible joint plan `π`
consists of per-resource optimizers satisfying complementary slackness, then `π` is optimal
(`V^π(ξ) = V*(ξ)`), the certificate is tight (`gap(ξ) = 0`), and `lamStar` minimizes `L(·; ξ)`
over all nonnegative dual vectors `λ ≥ 0`. -/
theorem exactness_of_primalFeasible_and_compSlack {sc : FleetScenario M K N}
    {lamStar : Fin N → ℝ} (hlamStar : ∀ t : Fin N, 0 ≤ lamStar t)
    {π : JointPlan K N} (hπ : IsFeasibleJointPlan sc π)
    (hsub : ∀ k : Fin K,
      dualResourcePlanValue sc k lamStar (jointAssignInd π k) =
        subproblemOptimalValue sc k lamStar)
    (hcs : ∀ t : Fin N,
      lamStar t * (1 - ∑ k : Fin K, if jointAssignInd π k t then (1 : ℝ) else 0) = 0) :
    jointPlanValue sc π = lagrangianBound sc lamStar ∧
      jointPlanValue sc π = optimalJointValue sc ∧
      certifiedGap sc lamStar π = 0 ∧
      ∀ lam : Fin N → ℝ, (∀ t : Fin N, 0 ≤ lam t) →
        lagrangianBound sc lamStar ≤ lagrangianBound sc lam := by
  have hgap : certifiedGap sc lamStar π = 0 := by
    rw [certifiedGap_def, lagrangianBound_sub_jointPlanValue_eq]
    have h1 :
        (∑ t : Fin N,
            lamStar t * (1 - ∑ k : Fin K, if jointAssignInd π k t then (1 : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ hcs t
    have h2 :
        (∑ k : Fin K,
            (subproblemOptimalValue sc k lamStar -
              dualResourcePlanValue sc k lamStar (jointAssignInd π k))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hsub k, sub_self]
    linarith
  have heq_lag : jointPlanValue sc π = lagrangianBound sc lamStar := by
    rw [certifiedGap_def] at hgap
    linarith
  have hle_opt := jointPlanValue_le_optimalJointValue hπ
  have hopt_le := optimalJointValue_le_lagrangianBound sc hlamStar
  have heq_opt : jointPlanValue sc π = optimalJointValue sc := by linarith
  refine ⟨heq_lag, heq_opt, hgap, ?_⟩
  intro lam hlam
  calc
    lagrangianBound sc lamStar = optimalJointValue sc := by linarith
    _ ≤ lagrangianBound sc lam := optimalJointValue_le_lagrangianBound sc hlam

end CertifiedGaps

/-! ### Section 4, Lemma 1: Busy-time double-counting -/

section BusyTimeDoubleCounting

variable {M : Type*}

/-- Busy-time value drop `D_time = Ŵ(m, t) - Ŵ(m, t')` over a window `[t, t')`. -/
def busyTimeDrop (What : M → ℕ → ℝ) (m : M) (t t' : ℕ) : ℝ :=
  What m t - What m t'

theorem busyTimeDrop_def (What : M → ℕ → ℝ) (m : M) (t t' : ℕ) :
    busyTimeDrop What m t t' = What m t - What m t' := by
  exact rfl

@[simp, grind =]
theorem busyTimeDrop_self (What : M → ℕ → ℝ) (m : M) (t : ℕ) :
    busyTimeDrop What m t t = 0 := by
  exact sub_self _

/-- Naive continuation value `Ŵ(δ, t') - Ŵ(o, t)` comparing destination value at completion time
`t'` against origin value at departure time `t`. -/
def naiveContinuation (What : M → ℕ → ℝ) (o d : M) (t t' : ℕ) : ℝ :=
  What d t' - What o t

theorem naiveContinuation_def (What : M → ℕ → ℝ) (o d : M) (t t' : ℕ) :
    naiveContinuation What o d t t' = What d t' - What o t := by
  exact rfl

/-- Naive acceptance score `r - λ̂ + (Ŵ(δ, t + tt) - Ŵ(o, t))` using the naive continuation instead
of the same-time spatial gradient. -/
def naiveScore (r lamHat : ℝ) (What : M → ℕ → ℝ) (o d : M) (t tt : ℕ) : ℝ :=
  r - lamHat + naiveContinuation What o d t (t + tt)

theorem naiveScore_def (r lamHat : ℝ) (What : M → ℕ → ℝ) (o d : M) (t tt : ℕ) :
    naiveScore r lamHat What o d t tt = r - lamHat + naiveContinuation What o d t (t + tt) := by
  exact rfl

/-- Lemma 1, Step 2: the naive continuation splits into the same-time spatial gradient `D_place`
minus the busy-time opportunity value drop `D_time`:
`Ŵ(δ, t + tt) - Ŵ(o, t) = D_place - D_time`. -/
theorem naiveContinuation_eq_spatialGradient_sub_busyTimeDrop
    (What : M → ℕ → ℝ) (o d : M) (t tt : ℕ) :
    naiveContinuation What o d t (t + tt) =
      spatialGradient What o d t tt - busyTimeDrop What o t (t + tt) := by
  rw [naiveContinuation_def, spatialGradient_def, busyTimeDrop_def]
  ring

/-- Lemma 1, Step 3: the naive score subtracts the busy-time drop `D_time` a second time on top of
`λ̂` relative to the same-time spatial-gradient score. -/
theorem naiveScore_eq_dualPriceScore_sub_busyTimeDrop
    (r lamHat : ℝ) (What : M → ℕ → ℝ) (o d : M) (t tt : ℕ) :
    naiveScore r lamHat What o d t tt =
      dualPriceScore r lamHat What o d t tt - busyTimeDrop What o t (t + tt) := by
  rw [naiveScore_def, dualPriceScore_def,
    naiveContinuation_eq_spatialGradient_sub_busyTimeDrop]
  ring

/-- The wait branch of the backward recursion makes `aggValueToGo T omega termVal loads m`
non-increasing in time across the grid (`t ≤ t'`). -/
theorem aggValueToGo_antitone_on_grid [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) (m : M) {t t' : ℕ} (htt' : t ≤ t') :
    aggValueToGo T omega termVal loads m t' ≤ aggValueToGo T omega termVal loads m t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htt'
  clear htt'
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep :
          aggValueToGo T omega termVal loads m (t + k + 1) ≤
            aggValueToGo T omega termVal loads m (t + k) := by
        by_cases hlt : t + k < T
        · exact le_aggValueToGo_wait T omega termVal loads m hlt
        · have hge : T ≤ t + k := Nat.le_of_not_lt hlt
          have hge' : T ≤ t + k + 1 := Nat.le_succ_of_le hge
          rw [aggValueToGo_of_ge T omega termVal loads m hge,
            aggValueToGo_of_ge T omega termVal loads m hge']
      exact le_trans hstep ih

/-- Nonnegativity of the busy-time value drop `D_time = Ŵ(m, t) - Ŵ(m, t') ≥ 0` for `t ≤ t'`. -/
theorem busyTimeDrop_aggValueToGo_nonneg [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) (m : M) {t t' : ℕ} (htt' : t ≤ t') :
    0 ≤ busyTimeDrop (aggValueToGo T omega termVal loads) m t t' := by
  rw [busyTimeDrop_def]
  linarith [aggValueToGo_antitone_on_grid T omega termVal loads m htt']

/-- Terminal market of a grid service chain starting from market `m`. -/
def gridChainEndMarket (m : M) : List (GridLoad M) → M
  | [] => m
  | l :: rest => gridChainEndMarket l.dest rest

@[simp, grind =]
theorem gridChainEndMarket_nil (m : M) :
    gridChainEndMarket m ([] : List (GridLoad M)) = m := by
  exact rfl

@[simp, grind =]
theorem gridChainEndMarket_cons (m : M) (l : GridLoad M) (rest : List (GridLoad M)) :
    gridChainEndMarket m (l :: rest) = gridChainEndMarket l.dest rest := by
  exact rfl

/-- Completion time of a grid service chain on `[t, t')` with horizon `T`, accounting for waiting
until `t'` when the final load completes at or before `t'`. -/
def gridChainEndTime (T t' : ℕ) : List (GridLoad M) → ℕ
  | [] => t'
  | [l] => max t' (min T (l.depTime + l.travelSteps))
  | _ :: l₂ :: rest => gridChainEndTime T t' (l₂ :: rest)

@[simp, grind =]
theorem gridChainEndTime_nil (T t' : ℕ) :
    gridChainEndTime T t' ([] : List (GridLoad M)) = t' := by
  exact rfl

@[simp, grind =]
theorem gridChainEndTime_singleton (T t' : ℕ) (l : GridLoad M) :
    gridChainEndTime T t' [l] = max t' (min T (l.depTime + l.travelSteps)) := by
  exact rfl

theorem gridChainEndTime_cons_of_le (T t' : ℕ) (l : GridLoad M) (rest : List (GridLoad M))
    (hle : min T (l.depTime + l.travelSteps) ≤ t') :
    gridChainEndTime T t' (l :: rest) = gridChainEndTime T t' rest := by
  cases rest with
  | nil => simp [gridChainEndTime, max_eq_left hle]
  | cons _ _ => rfl

/-- A valid sequential service chain of grid loads departing market `m` within `[t, t')` under
horizon `T`. -/
def IsValidGridChain (T : ℕ) (loads : List (GridLoad M)) :
    M → ℕ → ℕ → List (GridLoad M) → Prop
  | _, t, t', [] => t ≤ t' ∧ t' ≤ T
  | m, t, t', l :: rest =>
      t ≤ l.depTime ∧
        l.depTime < t' ∧
        t' ≤ T ∧
        l ∈ loads ∧
        l.origin = m ∧
        0 < l.travelSteps ∧
        ((min T (l.depTime + l.travelSteps) ≤ t' ∧
            IsValidGridChain T loads l.dest (min T (l.depTime + l.travelSteps)) t' rest) ∨
          (t' < min T (l.depTime + l.travelSteps) ∧ rest = []))

@[simp, grind =]
theorem isValidGridChain_nil_iff (T : ℕ) (loads : List (GridLoad M)) (m : M) (t t' : ℕ) :
    IsValidGridChain T loads m t t' [] ↔ t ≤ t' ∧ t' ≤ T := by
  exact Iff.rfl

/-- Weakening the start time `t₁ ≤ t₂` preserves validity of any grid service chain on
`[t₂, t')`. -/
theorem isValidGridChain_of_le_start {T : ℕ} {loads : List (GridLoad M)} {m : M}
    {t₁ t₂ t' : ℕ} {chain : List (GridLoad M)} (ht : t₁ ≤ t₂)
    (hchain : IsValidGridChain T loads m t₂ t' chain) :
    IsValidGridChain T loads m t₁ t' chain := by
  cases chain with
  | nil => exact ⟨le_trans ht hchain.1, hchain.2⟩
  | cons l rest =>
      rcases hchain with ⟨hdep, hlt, ht'T, hmem, horig, htt, hcont⟩
      exact ⟨le_trans ht hdep, hlt, ht'T, hmem, horig, htt, hcont⟩

/-- Total dual-netted reward of a grid service chain plus continuation value-to-go at its
completion state `(gridChainEndMarket m chain, gridChainEndTime T t' chain)`. -/
def gridChainRawValue [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) (m : M) (t' : ℕ) (chain : List (GridLoad M)) : ℝ :=
  (chain.map GridLoad.netReward).sum +
    aggValueToGo T omega termVal loads (gridChainEndMarket m chain) (gridChainEndTime T t' chain)

/-- Dual-netted value of a grid service chain departing `(m, t)` within `[t, t')` relative to the
idle continuation baseline `Ŵ(m, t')` at the end of the window. -/
def gridChainValue [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) (m : M) (t' : ℕ) (chain : List (GridLoad M)) : ℝ :=
  gridChainRawValue T omega termVal loads m t' chain -
    aggValueToGo T omega termVal loads m t'

theorem gridChainValue_def [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) (m : M) (t' : ℕ) (chain : List (GridLoad M)) :
    gridChainValue T omega termVal loads m t' chain =
      (chain.map GridLoad.netReward).sum +
        aggValueToGo T omega termVal loads
          (gridChainEndMarket m chain) (gridChainEndTime T t' chain) -
        aggValueToGo T omega termVal loads m t' := by
  exact rfl

@[simp]
theorem gridChainValue_nil [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) (m : M) (t' : ℕ) :
    gridChainValue T omega termVal loads m t' [] = 0 := by
  simp [gridChainValue, gridChainRawValue]

/-- Every valid service chain departing `(m, t)` within `[t, t')` has total dual-netted plus
continuation value at most `Ŵ(m, t)`. -/
theorem gridChainRawValue_le_aggValueToGo [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) {m : M} {t t' : ℕ} {chain : List (GridLoad M)}
    (hchain : IsValidGridChain T loads m t t' chain) :
    gridChainRawValue T omega termVal loads m t' chain ≤
      aggValueToGo T omega termVal loads m t := by
  induction chain generalizing m t with
  | nil =>
      rcases hchain with ⟨htt', _⟩
      simpa [gridChainRawValue] using aggValueToGo_antitone_on_grid T omega termVal loads m htt'
  | cons l rest ih =>
      rcases hchain with ⟨hdep, hlt, ht'T, hmem, horig, htt, hcont⟩
      have hdepT : l.depTime < T := lt_of_lt_of_le hlt ht'T
      have hdisp :=
        le_aggValueToGo_dispatch T omega termVal loads m hdepT hmem rfl horig htt
      have hmono := aggValueToGo_antitone_on_grid T omega termVal loads m hdep
      rcases hcont with ⟨hle, hrest⟩ | ⟨hgt, rfl⟩
      · have ih_rest := ih hrest
        have hrew :
            gridChainRawValue T omega termVal loads m t' (l :: rest) =
              l.netReward + gridChainRawValue T omega termVal loads l.dest t' rest := by
          simp [gridChainRawValue, gridChainEndTime_cons_of_le T t' l rest hle, add_assoc]
        linarith
      · have hrew :
            gridChainRawValue T omega termVal loads m t' [l] =
              l.netReward +
                aggValueToGo T omega termVal loads l.dest (min T (l.depTime + l.travelSteps)) := by
          simp [gridChainRawValue, max_eq_right (le_of_lt hgt)]
        linarith

/-- Lemma 1, Step 1 (upper bound): the busy-time value drop `D_time = Ŵ(m, t) - Ŵ(m, t')`
upper-bounds the dual-netted value of every valid service chain departing `m` within `[t, t')`. -/
theorem gridChainValue_le_busyTimeDrop [DecidableEq M] (T : ℕ) (omega : ℝ) (termVal : M → ℝ)
    (loads : List (GridLoad M)) {m : M} {t t' : ℕ} {chain : List (GridLoad M)}
    (hchain : IsValidGridChain T loads m t t' chain) :
    gridChainValue T omega termVal loads m t' chain ≤
      busyTimeDrop (aggValueToGo T omega termVal loads) m t t' := by
  rw [gridChainValue, busyTimeDrop_def]
  linarith [gridChainRawValue_le_aggValueToGo T omega termVal loads hchain]

private lemma foldr_max_eq_base_or_mem (b : ℝ) (xs : List ℝ) :
    List.foldr max b xs = b ∨ ∃ x ∈ xs, List.foldr max b xs = x := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
      simp only [List.foldr_cons]
      rcases le_total y (List.foldr max b ys) with hle | hle
      · rw [max_eq_right hle]
        rcases ih with hbase | ⟨x, hx, heq⟩
        · exact Or.inl hbase
        · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, heq⟩
      · rw [max_eq_left hle]
        exact Or.inr ⟨y, List.mem_cons_self, rfl⟩

private lemma exists_isValidGridChain_rawValue_eq_aux [DecidableEq M] (T : ℕ) (omega : ℝ)
    (termVal : M → ℝ) (loads : List (GridLoad M)) :
    ∀ (d : ℕ) (m : M) (t t' : ℕ), t' - t ≤ d → t ≤ t' → t' ≤ T →
      ∃ chain : List (GridLoad M),
        IsValidGridChain T loads m t t' chain ∧
          gridChainRawValue T omega termVal loads m t' chain =
            aggValueToGo T omega termVal loads m t
  | 0, m, t, t', hd, htt', ht'T => by
      have heq : t = t' := by omega
      subst heq
      exact ⟨[], ⟨le_rfl, ht'T⟩, by simp [gridChainRawValue]⟩
  | d + 1, m, t, t', hd, htt', ht'T => by
      by_cases heq : t = t'
      · subst heq
        exact ⟨[], ⟨le_rfl, ht'T⟩, by simp [gridChainRawValue]⟩
      · have hlt : t < t' := lt_of_le_of_ne htt' heq
        have htT : t < T := lt_of_lt_of_le hlt ht'T
        have hunfold := aggValueToGo_of_lt T omega termVal loads m htT
        set waitVal := aggValueToGo T omega termVal loads m (t + 1)
        set matching :=
          loads.filter fun l ↦ decide (l.depTime = t ∧ l.origin = m ∧ 0 < l.travelSteps)
        set dispatchVals :=
          matching.map fun l ↦
            l.netReward +
              aggValueToGo T omega termVal loads l.dest (min T (t + l.travelSteps))
        have hwait_le : waitVal ≤ List.foldr max waitVal dispatchVals := by
          clear hunfold
          induction dispatchVals with
          | nil => exact le_rfl
          | cons y ys ih =>
              simp only [List.foldr_cons]
              exact le_trans ih (le_max_right _ _)
        have hmax :
            aggValueToGo T omega termVal loads m t =
              List.foldr max waitVal dispatchVals := by
          rw [hunfold, max_eq_right hwait_le]
        rcases foldr_max_eq_base_or_mem waitVal dispatchVals with hbase | ⟨x, hx, hfold⟩
        · have hval : aggValueToGo T omega termVal loads m t = waitVal := by
            rw [hmax, hbase]
          have hd' : t' - (t + 1) ≤ d := by omega
          rcases exists_isValidGridChain_rawValue_eq_aux T omega termVal loads d m (t + 1) t'
              hd' (Nat.succ_le_of_lt hlt) ht'T with ⟨chain, hvalid, hraw⟩
          refine ⟨chain, isValidGridChain_of_le_start (Nat.le_succ t) hvalid, ?_⟩
          rw [hraw, hval]
        · rw [List.mem_map] at hx
          rcases hx with ⟨l, hl, rfl⟩
          rw [List.mem_filter, decide_eq_true_eq] at hl
          rcases hl with ⟨hmem, hdep, horig, htt⟩
          have hval :
              aggValueToGo T omega termVal loads m t =
                l.netReward +
                  aggValueToGo T omega termVal loads l.dest (min T (t + l.travelSteps)) := by
            rw [hmax, hfold]
          set t₁ := min T (l.depTime + l.travelSteps)
          have ht₁_eq : min T (t + l.travelSteps) = t₁ := by simp [t₁, hdep]
          by_cases hle : t₁ ≤ t'
          · have hd' : t' - t₁ ≤ d := by omega
            rcases exists_isValidGridChain_rawValue_eq_aux T omega termVal loads d l.dest t₁ t'
                hd' hle ht'T with ⟨rest, hrest, hraw⟩
            refine ⟨l :: rest, ?_, ?_⟩
            · refine ⟨by omega, by omega, ht'T, hmem, horig, htt, Or.inl ⟨hle, hrest⟩⟩
            · have hrew :
                  gridChainRawValue T omega termVal loads m t' (l :: rest) =
                    l.netReward + gridChainRawValue T omega termVal loads l.dest t' rest := by
                simp [gridChainRawValue, gridChainEndTime_cons_of_le T t' l rest hle, add_assoc]
              rw [hrew, hraw, ← ht₁_eq, hval]
          · have hgt : t' < t₁ := Nat.lt_of_not_le hle
            refine ⟨[l], ?_, ?_⟩
            · refine ⟨by omega, by omega, ht'T, hmem, horig, htt, Or.inr ⟨hgt, rfl⟩⟩
            · have hmax_t₁ : max t' (min T (l.depTime + l.travelSteps)) = t₁ :=
                max_eq_right (le_of_lt hgt)
              simp only [gridChainRawValue, gridChainEndMarket_cons, gridChainEndMarket_nil,
                gridChainEndTime_singleton, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, add_zero]
              rw [hmax_t₁, ← ht₁_eq, hval]

/-- Lemma 1, Step 1 (attainment): for any `t ≤ t' ≤ T`, there exists a valid service chain
departing `(m, t)` within `[t, t')` whose dual-netted value relative to `Ŵ(m, t')` equals the
busy-time drop `D_time = Ŵ(m, t) - Ŵ(m, t')`. -/
theorem exists_isValidGridChain_busyTimeDrop_eq [DecidableEq M] (T : ℕ) (omega : ℝ)
    (termVal : M → ℝ) (loads : List (GridLoad M)) (m : M) {t t' : ℕ}
    (htt' : t ≤ t') (ht'T : t' ≤ T) :
    ∃ chain : List (GridLoad M),
      IsValidGridChain T loads m t t' chain ∧
        busyTimeDrop (aggValueToGo T omega termVal loads) m t t' =
          gridChainValue T omega termVal loads m t' chain := by
  rcases exists_isValidGridChain_rawValue_eq_aux T omega termVal loads (t' - t) m t t'
      le_rfl htt' ht'T with ⟨chain, hvalid, hraw⟩
  refine ⟨chain, hvalid, ?_⟩
  rw [busyTimeDrop_def, gridChainValue, hraw]

end BusyTimeDoubleCounting

end Papers.arxiv_2607_16891

end
