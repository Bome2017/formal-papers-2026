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

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2607_16891.Defs
public import Papers.arxiv_2607_16891.CertifiedGaps

import PaperLib.Optimization.LinearProgramming.DantzigWolfe
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dantzig–Wolfe Chain-Packing Equivalence and Scenario Replication

This module formalizes the general structural results of Section 6 of
Aswin Chandrasekaran, *"Certified-Gap Dual-Price Policies for Real-Time Truckload Bid Acceptance
with Relocating, Clock-Constrained Resources"* (`arXiv:2607.16891v1`), using only standard Lean
axioms:

1. **Lemma 4 — Dantzig–Wolfe equivalence (`\label{lem:dw}`, Eq. `\ref{eq:chainlp}`)**:
   fractional service-chain packings (`chainResourceWeight`, `chainLoadWeight`,
   `IsFeasibleChainPacking`, `IsSubFeasibleChainPacking`, `chainPackingObj`), idle-chain padding
   (`padIdleChainPacking`, `isFeasibleChainPacking_padIdleChainPacking`,
   `chainPackingObj_padIdleChainPacking_of_omega_zero`), the Lagrangian difference identity
   (`lagrangianBound_sub_chainPackingObj_eq`), weak duality (`chainPackingObj_le_lagrangianBound`,
   `chainPackingObj_le_lagrangianBound_of_subFeasible`), integer joint-plan embedding
   (`jointPlanChainPacking`, `exists_isFeasibleChainPacking_optimalJointValue`), complementary
   slackness (`chainPackingObj_eq_lagrangianBound_of_compSlack`, `dantzig_wolfe_eq_of_eq`), and
   **unconditional strong Dantzig–Wolfe duality** (`exists_dantzig_wolfe_optimal_pair`,
   `chainPacking_sup_eq_lagrangian_inf`) proved from finite-pool LP strong duality.
2. **Lemma 5 — Replication**:
   `n`-fold disjoint scenario replication (`replicateScenario`) and its clock-model realization
   (`replicateClockModel`), trajectory and subproblem decoupling
   (`resourceTrajectory_replicateScenario_eq`, `isFeasibleResourcePlan_replicateScenario_iff`,
   `subproblemOptimalValue_replicateScenario`), additivity of the Lagrangian bound and integer
   optimum (`lagrangianBound_replicateScenario`, `lagrangianBound_replicateDual`,
   `optimalJointValue_replicateScenario`), unconditional optimal dual scaling
   (`exists_optimal_dual_replicateScenario`), scale-invariant per-resource slack
   (`per_resource_slack_replicateScenario`), and exact equivalence of `replicateClockModel` with
   `replicateScenario` on clock-model instances (`isFeasibleResourcePlan_replicateClockModel_iff`,
   `lagrangianBound_replicateClockModel_eq`, `optimalJointValue_replicateClockModel_eq`).

## Source correspondence

* `\label{lem:dw}`, `\label{eq:chainlp}` (§6, Lemma 4, Eq. (9)): `chainResourceWeight`,
  `chainLoadWeight`, `IsFeasibleChainPacking`, `IsSubFeasibleChainPacking`, `chainPackingObj`,
  `padIdleChainPacking`, `isFeasibleChainPacking_padIdleChainPacking`,
  `chainPackingObj_padIdleChainPacking_of_omega_zero`, `lagrangianBound_sub_chainPackingObj_eq`,
  `chainPackingObj_le_lagrangianBound`, `chainPackingObj_le_lagrangianBound_of_subFeasible`,
  `jointPlanChainPacking`, `isFeasibleChainPacking_jointPlanChainPacking`,
  `chainPackingObj_jointPlanChainPacking`, `exists_isFeasibleChainPacking_optimalJointValue`,
  `chainPackingObj_eq_lagrangianBound_of_compSlack`, `dantzig_wolfe_eq_of_eq`,
  `exists_dantzig_wolfe_optimal_pair`, `chainPacking_sup_eq_lagrangian_inf`.
* `\label{lem:replication}` (§6, Lemma 5): `replicateScenario`,
  `resourceTrajectory_replicateScenario_eq`, `isFeasibleResourcePlan_replicateScenario_iff`,
  `subproblemOptimalValue_replicateScenario`, `lagrangianBound_replicateScenario`,
  `lagrangianBound_replicateDual`, `optimalJointValue_replicateScenario`,
  `per_resource_slack_replicateScenario`, `exists_optimal_dual_replicateScenario`,
  `replicateClockModel`, `resourceTrajectory_replicateClockModel_eq`,
  `isFeasibleResourcePlan_replicateClockModel_iff`, `lagrangianBound_replicateClockModel_eq`,
  `optimalJointValue_replicateClockModel_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_16891

/-! ### Section 6, Lemma 4: Dantzig–Wolfe equivalence and chain-packing LP -/

section DantzigWolfe

variable {M : Type*} {K N : ℕ}

/-- Total fractional weight `∑_{S ∈ C_k} x_{k, S}` placed by a chain packing `x` on the feasible
service chains of resource `k`. -/
def chainResourceWeight (sc : FleetScenario M K N) (x : Fin K → (Fin N → Bool) → ℝ)
    (k : Fin K) : ℝ :=
  ∑ a ∈ feasibleResourcePlans sc k, x k a

theorem chainResourceWeight_def (sc : FleetScenario M K N) (x : Fin K → (Fin N → Bool) → ℝ)
    (k : Fin K) :
    chainResourceWeight sc x k = ∑ a ∈ feasibleResourcePlans sc k, x k a := by rfl

/-- Total fractional assignment weight `∑_k ∑_{S ∈ C_k : t ∈ S} x_{k, S}` placed by a chain
packing `x` on arrival `t`. -/
def chainLoadWeight (sc : FleetScenario M K N) (x : Fin K → (Fin N → Bool) → ℝ)
    (t : Fin N) : ℝ :=
  ∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k, if a t then x k a else 0

theorem chainLoadWeight_def (sc : FleetScenario M K N) (x : Fin K → (Fin N → Bool) → ℝ)
    (t : Fin N) :
    chainLoadWeight sc x t =
      ∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k, if a t then x k a else 0 := by rfl

/-- Feasibility of a normalized fractional service-chain packing `x` over the per-resource feasible
chain sets `feasibleResourcePlans sc k` (which include the all-idle chain `fun _ ↦ false`):
weights are nonnegative on feasible chains, sum to `1` on each resource `k`, and place total weight
at most `1` on each load arrival `t`. -/
def IsFeasibleChainPacking (sc : FleetScenario M K N)
    (x : Fin K → (Fin N → Bool) → ℝ) : Prop :=
  (∀ k : Fin K, ∀ a ∈ feasibleResourcePlans sc k, 0 ≤ x k a) ∧
    (∀ k : Fin K, chainResourceWeight sc x k = 1) ∧
    (∀ t : Fin N, chainLoadWeight sc x t ≤ 1)

theorem isFeasibleChainPacking_def (sc : FleetScenario M K N)
    (x : Fin K → (Fin N → Bool) → ℝ) :
    IsFeasibleChainPacking sc x ↔
      (∀ k : Fin K, ∀ a ∈ feasibleResourcePlans sc k, 0 ≤ x k a) ∧
        (∀ k : Fin K, chainResourceWeight sc x k = 1) ∧
        (∀ t : Fin N, chainLoadWeight sc x t ≤ 1) := by exact Iff.rfl

@[simp, grind =]
theorem isFeasibleChainPacking_iff (sc : FleetScenario M K N)
    (x : Fin K → (Fin N → Bool) → ℝ) :
    IsFeasibleChainPacking sc x ↔
      (∀ k : Fin K, ∀ a ∈ feasibleResourcePlans sc k, 0 ≤ x k a) ∧
        (∀ k : Fin K, chainResourceWeight sc x k = 1) ∧
        (∀ t : Fin N, chainLoadWeight sc x t ≤ 1) := by exact Iff.rfl

/-- Inequality-form feasibility of a fractional service-chain packing `x`: weights are nonnegative
on feasible chains, sum to at most `1` on each resource `k`, and place total weight at most `1` on
each arrival `t`. -/
def IsSubFeasibleChainPacking (sc : FleetScenario M K N)
    (x : Fin K → (Fin N → Bool) → ℝ) : Prop :=
  (∀ k : Fin K, ∀ a ∈ feasibleResourcePlans sc k, 0 ≤ x k a) ∧
    (∀ k : Fin K, chainResourceWeight sc x k ≤ 1) ∧
    (∀ t : Fin N, chainLoadWeight sc x t ≤ 1)

theorem isSubFeasibleChainPacking_def (sc : FleetScenario M K N)
    (x : Fin K → (Fin N → Bool) → ℝ) :
    IsSubFeasibleChainPacking sc x ↔
      (∀ k : Fin K, ∀ a ∈ feasibleResourcePlans sc k, 0 ≤ x k a) ∧
        (∀ k : Fin K, chainResourceWeight sc x k ≤ 1) ∧
        (∀ t : Fin N, chainLoadWeight sc x t ≤ 1) := by exact Iff.rfl

@[simp, grind =]
theorem isSubFeasibleChainPacking_iff (sc : FleetScenario M K N)
    (x : Fin K → (Fin N → Bool) → ℝ) :
    IsSubFeasibleChainPacking sc x ↔
      (∀ k : Fin K, ∀ a ∈ feasibleResourcePlans sc k, 0 ≤ x k a) ∧
        (∀ k : Fin K, chainResourceWeight sc x k ≤ 1) ∧
        (∀ t : Fin N, chainLoadWeight sc x t ≤ 1) := by exact Iff.rfl

/-- Every normalized feasible chain packing satisfies the inequality-form chain-packing
constraints. -/
theorem IsFeasibleChainPacking.isSubFeasibleChainPacking {sc : FleetScenario M K N}
    {x : Fin K → (Fin N → Bool) → ℝ} (hx : IsFeasibleChainPacking sc x) :
    IsSubFeasibleChainPacking sc x :=
  ⟨hx.1, fun k ↦ le_of_eq (hx.2.1 k), hx.2.2⟩

/-- Objective value `∑_k ∑_{S ∈ C_k} val(S) x_{k, S}` of a fractional chain packing `x` in the
Dantzig–Wolfe column LP. -/
def chainPackingObj (sc : FleetScenario M K N) (x : Fin K → (Fin N → Bool) → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k, resourcePlanReward sc k a * x k a

theorem chainPackingObj_def (sc : FleetScenario M K N) (x : Fin K → (Fin N → Bool) → ℝ) :
    chainPackingObj sc x =
      ∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k, resourcePlanReward sc k a * x k a := by rfl

/-- Completion of a sub-feasible chain packing `x` to a normalized chain packing by placing the
residual resource weight `1 - ∑_S x_{k, S}` onto the all-idle chain `fun _ ↦ false`. -/
def padIdleChainPacking (sc : FleetScenario M K N) (x : Fin K → (Fin N → Bool) → ℝ)
    (k : Fin K) (a : Fin N → Bool) : ℝ :=
  x k a + if a = (fun _ ↦ false) then 1 - chainResourceWeight sc x k else 0

theorem padIdleChainPacking_def (sc : FleetScenario M K N) (x : Fin K → (Fin N → Bool) → ℝ)
    (k : Fin K) (a : Fin N → Bool) :
    padIdleChainPacking sc x k a =
      x k a + if a = (fun _ ↦ false) then 1 - chainResourceWeight sc x k else 0 := by rfl

/-- Padding the residual capacity of any sub-feasible chain packing onto the all-idle chain yields
a normalized feasible chain packing with identical load weights. -/
theorem isFeasibleChainPacking_padIdleChainPacking {sc : FleetScenario M K N}
    {x : Fin K → (Fin N → Bool) → ℝ} (hx : IsSubFeasibleChainPacking sc x) :
    IsFeasibleChainPacking sc (padIdleChainPacking sc x) := by
  rcases hx with ⟨hnonneg, hres, hload⟩
  refine ⟨fun k a ha ↦ ?_, fun k ↦ ?_, fun t ↦ ?_⟩
  · rw [padIdleChainPacking_def]
    have h1 := hnonneg k a ha
    have h2 := hres k
    split_ifs <;> linarith
  · rw [chainResourceWeight_def]
    have hidle : (fun _ : Fin N ↦ false) ∈ feasibleResourcePlans sc k :=
      (mem_feasibleResourcePlans_iff sc k _).2 (isFeasibleResourcePlan_false sc k)
    have hsum :
        (∑ a ∈ feasibleResourcePlans sc k, padIdleChainPacking sc x k a) =
          chainResourceWeight sc x k + ∑ a ∈ feasibleResourcePlans sc k,
            if a = (fun _ ↦ false) then 1 - chainResourceWeight sc x k else 0 := by
      rw [chainResourceWeight_def, ← Finset.sum_add_distrib]
      rfl
    rw [hsum, Finset.sum_ite_eq' (feasibleResourcePlans sc k) (fun _ ↦ false)]
    simp [hidle]
  · have heq : chainLoadWeight sc (padIdleChainPacking sc x) t = chainLoadWeight sc x t := by
      rw [chainLoadWeight_def, chainLoadWeight_def]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [padIdleChainPacking_def]
      by_cases hat : a t = true
      · have hne : a ≠ (fun _ ↦ false) := fun h ↦ by
          rw [h] at hat
          cases hat
        simp [hat, hne]
      · simp [hat]
    rw [heq]
    exact hload t

/-- When `sc.omega = 0`, the all-idle chain has zero reward, so padding residual resource capacity
onto the all-idle chain preserves the chain-packing objective. -/
theorem chainPackingObj_padIdleChainPacking_of_omega_zero {sc : FleetScenario M K N}
    (homega : sc.omega = 0) (x : Fin K → (Fin N → Bool) → ℝ) :
    chainPackingObj sc (padIdleChainPacking sc x) = chainPackingObj sc x := by
  rw [chainPackingObj_def, chainPackingObj_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [padIdleChainPacking_def]
  by_cases ha : a = (fun _ ↦ false)
  · subst ha
    have hrew : resourcePlanReward sc k (fun _ ↦ false) = 0 := by
      rw [resourcePlanReward_def, homega]
      simp
    rw [hrew]
    ring
  · simp [ha]

/-- Exact Dantzig–Wolfe Lagrangian difference identity: for any normalized chain assignment `x`
(`∑_{S ∈ C_k} x_{k, S} = 1`) and dual vector `lam`, the difference `L(λ; ξ) - chainPackingObj sc x`
decomposes into the load-capacity complementary slackness sum plus the per-resource subproblem
optimality slack sum. -/
theorem lagrangianBound_sub_chainPackingObj_eq (sc : FleetScenario M K N)
    (x : Fin K → (Fin N → Bool) → ℝ)
    (hx : ∀ k : Fin K, chainResourceWeight sc x k = 1) (lam : Fin N → ℝ) :
    lagrangianBound sc lam - chainPackingObj sc x =
      (∑ t : Fin N, lam t * (1 - chainLoadWeight sc x t)) +
        ∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k,
          x k a * (subproblemOptimalValue sc k lam - dualResourcePlanValue sc k lam a) := by
  rw [lagrangianBound_def, chainPackingObj_def]
  have hobj :
      (∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k, resourcePlanReward sc k a * x k a) =
        (∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k,
            x k a * dualResourcePlanValue sc k lam a) +
          ∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k,
            ∑ t : Fin N, if a t then lam t * x k a else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hdual := dualResourcePlanValue_eq_sub_sum sc k lam a
    have hmul :
        (∑ t : Fin N, if a t then lam t else 0) * x k a =
          ∑ t : Fin N, if a t then lam t * x k a else 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> ring
    rw [← hmul, hdual]
    ring
  have hload_swap :
      (∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k,
          ∑ t : Fin N, if a t then lam t * x k a else 0) =
        ∑ t : Fin N, lam t * chainLoadWeight sc x t := by
    trans (∑ t : Fin N, ∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k,
        if a t then lam t * x k a else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [chainLoadWeight_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> ring
  have hsub_norm :
      (∑ k : Fin K, subproblemOptimalValue sc k lam) =
        ∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k, x k a * subproblemOptimalValue sc k lam := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, ← chainResourceWeight_def, hx k, one_mul]
  have hdual_diff :
      (∑ t : Fin N, lam t) - (∑ t : Fin N, lam t * chainLoadWeight sc x t) =
        ∑ t : Fin N, lam t * (1 - chainLoadWeight sc x t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hsub_diff :
      (∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k, x k a * subproblemOptimalValue sc k lam) -
        (∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k,
          x k a * dualResourcePlanValue sc k lam a) =
        ∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k,
          x k a * (subproblemOptimalValue sc k lam - dualResourcePlanValue sc k lam a) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  linarith

/-- Weak Dantzig–Wolfe duality: every feasible fractional service-chain packing `x` has objective
value at most the Lagrangian bound `L(λ; ξ)` for every nonnegative dual vector `λ ≥ 0`. -/
theorem chainPackingObj_le_lagrangianBound {sc : FleetScenario M K N}
    {x : Fin K → (Fin N → Bool) → ℝ} (hx : IsFeasibleChainPacking sc x)
    {lam : Fin N → ℝ} (hlam : ∀ t : Fin N, 0 ≤ lam t) :
    chainPackingObj sc x ≤ lagrangianBound sc lam := by
  have hdiff : 0 ≤ lagrangianBound sc lam - chainPackingObj sc x := by
    rw [lagrangianBound_sub_chainPackingObj_eq sc x hx.2.1 lam]
    refine add_nonneg
      (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hlam t) (by linarith [hx.2.2 t]))
      (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun a ha ↦ mul_nonneg (hx.1 k a ha) ?_)
    have hle := dualResourcePlanValue_le_subproblemOptimalValue
      ((mem_feasibleResourcePlans_iff sc k a).1 ha) lam
    linarith
  linarith

/-- Weak Dantzig–Wolfe duality for inequality-constrained fractional chain packings when
`sc.omega = 0`. -/
theorem chainPackingObj_le_lagrangianBound_of_subFeasible {sc : FleetScenario M K N}
    (homega : sc.omega = 0) {x : Fin K → (Fin N → Bool) → ℝ}
    (hx : IsSubFeasibleChainPacking sc x) {lam : Fin N → ℝ} (hlam : ∀ t : Fin N, 0 ≤ lam t) :
    chainPackingObj sc x ≤ lagrangianBound sc lam := by
  rw [← chainPackingObj_padIdleChainPacking_of_omega_zero homega x]
  exact chainPackingObj_le_lagrangianBound (isFeasibleChainPacking_padIdleChainPacking hx) hlam

/-- Integer service-chain packing induced by a joint control plan `π`, placing weight `1` on each
resource's induced plan `jointAssignInd π k` and `0` on all other chains. -/
def jointPlanChainPacking (π : JointPlan K N) (k : Fin K) (a : Fin N → Bool) : ℝ :=
  if a = jointAssignInd π k then 1 else 0

theorem jointPlanChainPacking_def (π : JointPlan K N) (k : Fin K) (a : Fin N → Bool) :
    jointPlanChainPacking π k a = if a = jointAssignInd π k then 1 else 0 := by
  rfl

/-- Every feasible joint plan `π` induces a feasible `{0, 1}`-valued chain packing. -/
theorem isFeasibleChainPacking_jointPlanChainPacking {sc : FleetScenario M K N}
    {π : JointPlan K N} (hπ : IsFeasibleJointPlan sc π) :
    IsFeasibleChainPacking sc (jointPlanChainPacking π) := by
  refine ⟨fun k a _ ↦ by rw [jointPlanChainPacking_def]; split_ifs <;> norm_num,
    fun k ↦ ?_, fun t ↦ ?_⟩
  · rw [chainResourceWeight_def]
    have hmem : jointAssignInd π k ∈ feasibleResourcePlans sc k :=
      (mem_feasibleResourcePlans_iff sc k _).2 ((isFeasibleJointPlan_iff sc π).1 hπ k)
    change (∑ a ∈ feasibleResourcePlans sc k, if a = jointAssignInd π k then (1 : ℝ) else 0) = 1
    rw [Finset.sum_ite_eq' (feasibleResourcePlans sc k) (jointAssignInd π k)]
    simp [hmem]
  · rw [chainLoadWeight_def]
    have hrew :
        (∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k,
            if a t then jointPlanChainPacking π k a else 0) =
          ∑ k : Fin K, if jointAssignInd π k t then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmem : jointAssignInd π k ∈ feasibleResourcePlans sc k :=
        (mem_feasibleResourcePlans_iff sc k _).2 ((isFeasibleJointPlan_iff sc π).1 hπ k)
      have hinner :
          (∑ a ∈ feasibleResourcePlans sc k, if a t then jointPlanChainPacking π k a else 0) =
            ∑ a ∈ feasibleResourcePlans sc k,
              if a = jointAssignInd π k then
                (if jointAssignInd π k t then (1 : ℝ) else 0) else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [jointPlanChainPacking_def]
        by_cases ha : a = jointAssignInd π k
        · subst ha
          split_ifs <;> rfl
        · simp [ha]
      rw [hinner, Finset.sum_ite_eq' (feasibleResourcePlans sc k) (jointAssignInd π k)]
      simp [hmem]
    rw [hrew]
    exact sum_jointAssignInd_le_one π t

/-- The chain-packing objective of the `{0, 1}` packing induced by a feasible joint plan `π` equals
its joint plan value `V^π(ξ)`. -/
theorem chainPackingObj_jointPlanChainPacking {sc : FleetScenario M K N}
    {π : JointPlan K N} (hπ : IsFeasibleJointPlan sc π) :
    chainPackingObj sc (jointPlanChainPacking π) = jointPlanValue sc π := by
  rw [chainPackingObj_def, jointPlanValue_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmem : jointAssignInd π k ∈ feasibleResourcePlans sc k :=
    (mem_feasibleResourcePlans_iff sc k _).2 ((isFeasibleJointPlan_iff sc π).1 hπ k)
  have hinner :
      (∑ a ∈ feasibleResourcePlans sc k, resourcePlanReward sc k a * jointPlanChainPacking π k a) =
        ∑ a ∈ feasibleResourcePlans sc k,
          if a = jointAssignInd π k then resourcePlanReward sc k (jointAssignInd π k) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [jointPlanChainPacking_def]
    by_cases ha : a = jointAssignInd π k
    · subst ha
      simp
    · simp [ha]
  rw [hinner, Finset.sum_ite_eq' (feasibleResourcePlans sc k) (jointAssignInd π k)]
  simp [hmem]

/-- There exists a feasible chain packing attaining the integer optimal value `V*(ξ)`. -/
theorem exists_isFeasibleChainPacking_optimalJointValue (sc : FleetScenario M K N) :
    ∃ x : Fin K → (Fin N → Bool) → ℝ,
      IsFeasibleChainPacking sc x ∧ chainPackingObj sc x = optimalJointValue sc := by
  obtain ⟨π, hπ_mem, hπ_eq⟩ :=
    Finset.exists_mem_eq_sup' (feasibleJointPlans_nonempty sc) (jointPlanValue sc)
  have hπ : IsFeasibleJointPlan sc π := (mem_feasibleJointPlans_iff sc π).1 hπ_mem
  refine ⟨jointPlanChainPacking π, isFeasibleChainPacking_jointPlanChainPacking hπ, ?_⟩
  rw [chainPackingObj_jointPlanChainPacking hπ, optimalJointValue_def, hπ_eq]

/-- Complementary slackness between a feasible fractional chain packing `xStar` and a dual vector
`lamStar` implies equality of the chain-packing LP value and the Lagrangian bound. -/
theorem chainPackingObj_eq_lagrangianBound_of_compSlack {sc : FleetScenario M K N}
    {xStar : Fin K → (Fin N → Bool) → ℝ} (hxStar : IsFeasibleChainPacking sc xStar)
    {lamStar : Fin N → ℝ}
    (hcs_load : ∀ t : Fin N, lamStar t * (1 - chainLoadWeight sc xStar t) = 0)
    (hcs_sub : ∀ k : Fin K, ∀ a ∈ feasibleResourcePlans sc k,
      xStar k a * (subproblemOptimalValue sc k lamStar - dualResourcePlanValue sc k lamStar a) =
        0) :
    chainPackingObj sc xStar = lagrangianBound sc lamStar := by
  have hdiff := lagrangianBound_sub_chainPackingObj_eq sc xStar hxStar.2.1 lamStar
  have h1 : (∑ t : Fin N, lamStar t * (1 - chainLoadWeight sc xStar t)) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ hcs_load t
  have h2 : (∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k, xStar k a *
      (subproblemOptimalValue sc k lamStar - dualResourcePlanValue sc k lamStar a)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun a ha ↦ hcs_sub k a ha
  linarith

/-- Dantzig–Wolfe strong duality certificate: if a feasible chain packing `xStar` and a nonnegative
dual vector `lamStar ≥ 0` attain equal objective values
`chainPackingObj sc xStar = lagrangianBound sc lamStar`, then `xStar` maximizes `chainPackingObj sc`
over all feasible chain packings and `lamStar` minimizes `lagrangianBound sc` over all nonnegative
dual vectors. -/
theorem dantzig_wolfe_eq_of_eq {sc : FleetScenario M K N}
    {xStar : Fin K → (Fin N → Bool) → ℝ} (hxStar : IsFeasibleChainPacking sc xStar)
    {lamStar : Fin N → ℝ} (hlamStar : ∀ t : Fin N, 0 ≤ lamStar t)
    (heq : chainPackingObj sc xStar = lagrangianBound sc lamStar) :
    (∀ x : Fin K → (Fin N → Bool) → ℝ,
        IsFeasibleChainPacking sc x → chainPackingObj sc x ≤ chainPackingObj sc xStar) ∧
      (∀ lam : Fin N → ℝ,
        (∀ t : Fin N, 0 ≤ lam t) → lagrangianBound sc lamStar ≤ lagrangianBound sc lam) :=
  ⟨fun _ hx ↦ heq ▸ chainPackingObj_le_lagrangianBound hx hlamStar,
    fun _ hlam ↦ heq ▸ chainPackingObj_le_lagrangianBound hxStar hlam⟩

/-- Unconditional Dantzig–Wolfe strong duality: on every scenario `sc`, there exist a feasible
fractional service-chain packing `xStar` and a nonnegative dual vector `lamStar ≥ 0` achieving
equal values `chainPackingObj sc xStar = lagrangianBound sc lamStar`, simultaneously maximizing the
chain-packing LP and minimizing the Lagrangian dual upper bound. -/
theorem exists_dantzig_wolfe_optimal_pair (sc : FleetScenario M K N) :
    ∃ (xStar : Fin K → (Fin N → Bool) → ℝ) (lamStar : Fin N → ℝ),
      IsFeasibleChainPacking sc xStar ∧
      (∀ t : Fin N, 0 ≤ lamStar t) ∧
      chainPackingObj sc xStar = lagrangianBound sc lamStar ∧
      (∀ x : Fin K → (Fin N → Bool) → ℝ,
        IsFeasibleChainPacking sc x → chainPackingObj sc x ≤ chainPackingObj sc xStar) ∧
      (∀ lam : Fin N → ℝ,
        (∀ t : Fin N, 0 ≤ lam t) → lagrangianBound sc lamStar ≤ lagrangianBound sc lam) := by
  classical
  let Q := ∀ k : Fin K, {a : Fin N → Bool // a ∈ feasibleResourcePlans sc k}
  let val : Q → ℝ := fun q ↦ ∑ k : Fin K, resourcePlanReward sc k (q k).1
  let res : Q → Fin N → ℝ := fun q t ↦ ∑ k : Fin K, if (q k).1 t then (1 : ℝ) else 0
  let rhs : Fin N → ℝ := fun _ ↦ 1
  let q₀ : Q := fun k ↦
    ⟨fun _ ↦ false, (mem_feasibleResourcePlans_iff sc k _).2 (isFeasibleResourcePlan_false sc k)⟩
  have hfeas₀ : LinearProgramming.IsDWMasterFeasible res rhs (Pi.single q₀ (1 : ℝ)) := by
    rw [LinearProgramming.isDWMasterFeasible_single_iff]
    intro t
    have hzero : res q₀ t = 0 := by
      simp [res, q₀]
    rw [hzero]
    norm_num [rhs]
  obtain ⟨zStar, lamStar, muStar, hzOpt, hdOpt, hValEq⟩ :=
    LinearProgramming.exists_isDWMasterOptimal_and_isDWDualOptimal_of_feasible
      (val := val) (res := res) (rhs := rhs) ⟨Pi.single q₀ (1 : ℝ), hfeas₀⟩
  have hzFeas := hzOpt.isDWMasterFeasible
  have hdFeas := hdOpt.isDWDualFeasible
  let xStar : Fin K → (Fin N → Bool) → ℝ := fun k a ↦
    ∑ q : Q, if (q k).1 = a then zStar q else 0
  have hmarg : ∀ (k : Fin K) (f : (Fin N → Bool) → ℝ),
      (∑ a ∈ feasibleResourcePlans sc k, f a * xStar k a) =
        ∑ q : Q, zStar q * f (q k).1 := by
    intro k f
    rw [← Finset.sum_coe_sort (feasibleResourcePlans sc k) (fun a ↦ f a * xStar k a)]
    have hstep :
        (∑ s : {a : Fin N → Bool // a ∈ feasibleResourcePlans sc k}, f s.1 * xStar k s.1) =
          ∑ s : {a : Fin N → Bool // a ∈ feasibleResourcePlans sc k},
            ∑ q : Q, if q k = s then zStar q * f s.1 else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [xStar, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases h : q k = s
      · subst h
        simp [mul_comm]
      · have hne : (q k).1 ≠ s.1 := fun hval ↦ h (Subtype.ext hval)
        simp [h, hne]
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ (q k)]
    simp
  have hxFeas : IsFeasibleChainPacking sc xStar := by
    refine ⟨?_, ?_, ?_⟩
    · intro k a _
      refine Finset.sum_nonneg fun q _ ↦ ?_
      split_ifs
      · exact hzFeas.isSimplexWeight.nonneg q
      · exact le_rfl
    · intro k
      rw [chainResourceWeight_def]
      have h1 := hmarg k (fun _ ↦ 1)
      simp only [one_mul, mul_one] at h1
      rw [h1, hzFeas.isSimplexWeight.sum_eq_one]
    · intro t
      rw [chainLoadWeight_def]
      have hrew :
          (∑ k : Fin K, ∑ a ∈ feasibleResourcePlans sc k, if a t then xStar k a else 0) =
            LinearProgramming.masterUsage res zStar t := by
        rw [LinearProgramming.masterUsage_def]
        have hk : ∀ k : Fin K,
            (∑ a ∈ feasibleResourcePlans sc k, if a t then xStar k a else 0) =
              ∑ q : Q, zStar q * (if (q k).1 t then (1 : ℝ) else 0) := by
          intro k
          have hcond :
              (∑ a ∈ feasibleResourcePlans sc k, if a t then xStar k a else 0) =
                ∑ a ∈ feasibleResourcePlans sc k, (if a t then (1 : ℝ) else 0) * xStar k a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            split_ifs <;> ring
          rw [hcond, hmarg k (fun a ↦ if a t then (1 : ℝ) else 0)]
        simp_rw [hk]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← Finset.mul_sum]
      rw [hrew]
      exact hzFeas.usage_le t
  have hObjEq : chainPackingObj sc xStar = LinearProgramming.masterObj val zStar := by
    rw [chainPackingObj_def, LinearProgramming.masterObj_def]
    simp_rw [hmarg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum]
  have hSubExists : ∀ k : Fin K,
      ∃ a ∈ feasibleResourcePlans sc k,
        subproblemOptimalValue sc k lamStar = dualResourcePlanValue sc k lamStar a := by
    intro k
    obtain ⟨a, ha, heq⟩ :=
      Finset.exists_mem_eq_sup' (feasibleResourcePlans_nonempty sc k)
        (dualResourcePlanValue sc k lamStar)
    exact ⟨a, ha, by rw [subproblemOptimalValue_def, heq]⟩
  choose aMax haMax hvalMax using hSubExists
  let qMax : Q := fun k ↦ ⟨aMax k, haMax k⟩
  have hrc := hdFeas.reducedCost_nonpos qMax
  rw [LinearProgramming.dwReducedCost_def] at hrc
  have hMaxEval :
      val qMax - ∑ t : Fin N, lamStar t * res qMax t =
        ∑ k : Fin K, subproblemOptimalValue sc k lamStar := by
    have hswap :
        (∑ t : Fin N, lamStar t * res qMax t) =
          ∑ k : Fin K, ∑ t : Fin N, if aMax k t then lamStar t else 0 := by
      calc
        (∑ t : Fin N, lamStar t * res qMax t)
            = ∑ t : Fin N, ∑ k : Fin K, if aMax k t then lamStar t else 0 := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              simp only [res, qMax, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              split_ifs <;> ring
        _ = ∑ k : Fin K, ∑ t : Fin N, if aMax k t then lamStar t else 0 := Finset.sum_comm
    rw [hswap]
    change (∑ k : Fin K, resourcePlanReward sc k (aMax k)) -
        (∑ k : Fin K, ∑ t : Fin N, if aMax k t then lamStar t else 0) =
      ∑ k : Fin K, subproblemOptimalValue sc k lamStar
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hvalMax k, dualResourcePlanValue_eq_sub_sum]
  have hLagLe : lagrangianBound sc lamStar ≤ chainPackingObj sc xStar := by
    rw [hObjEq, hValEq, LinearProgramming.dwDualObj_def, lagrangianBound_def]
    simp only [rhs, mul_one]
    linarith
  have hWeak := chainPackingObj_le_lagrangianBound hxFeas hdFeas.lam_nonneg
  have hEq : chainPackingObj sc xStar = lagrangianBound sc lamStar :=
    le_antisymm hWeak hLagLe
  obtain ⟨hMaxP, hMinD⟩ := dantzig_wolfe_eq_of_eq hxFeas hdFeas.lam_nonneg hEq
  exact ⟨xStar, lamStar, hxFeas, hdFeas.lam_nonneg, hEq, hMaxP, hMinD⟩

/-- Common optimal value formulation of Dantzig–Wolfe strong duality: the maximum of the fractional
chain-packing LP over feasible packings equals the minimum of the Lagrangian bound over nonnegative
dual vectors. -/
theorem chainPacking_sup_eq_lagrangian_inf (sc : FleetScenario M K N) :
    ∃ v : ℝ,
      (∃ x : Fin K → (Fin N → Bool) → ℝ,
        IsFeasibleChainPacking sc x ∧ chainPackingObj sc x = v) ∧
      (∀ x : Fin K → (Fin N → Bool) → ℝ,
        IsFeasibleChainPacking sc x → chainPackingObj sc x ≤ v) ∧
      (∃ lam : Fin N → ℝ, (∀ t : Fin N, 0 ≤ lam t) ∧ lagrangianBound sc lam = v) ∧
      (∀ lam : Fin N → ℝ, (∀ t : Fin N, 0 ≤ lam t) → v ≤ lagrangianBound sc lam) := by
  obtain ⟨xStar, lamStar, hxStar, hlamStar, hEq, hMax, hMin⟩ :=
    exists_dantzig_wolfe_optimal_pair sc
  exact ⟨chainPackingObj sc xStar, ⟨xStar, hxStar, rfl⟩, hMax,
    ⟨lamStar, hlamStar, hEq.symm⟩, fun lam hlam ↦ hEq.symm ▸ hMin lam hlam⟩

end DantzigWolfe

/-! ### Section 6, Lemma 5: Scenario replication and per-resource slack invariance -/

section Replication

variable {M : Type*} {n k₀ N : ℕ}

@[simp] private lemma finProdFinEquiv_divNat {m r : ℕ} (i : Fin m) (j : Fin r) :
    (finProdFinEquiv (i, j)).divNat = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))

@[simp] private lemma finProdFinEquiv_modNat {m r : ℕ} (i : Fin m) (j : Fin r) :
    (finProdFinEquiv (i, j)).modNat = j :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))

@[simp] private lemma finProdFinEquiv_divNat_modNat {m r : ℕ} (t : Fin (m * r)) :
    finProdFinEquiv (t.divNat, t.modNat) = t :=
  finProdFinEquiv.apply_symm_apply t

private lemma fin_div_add_mod {m r : ℕ} (s : Fin (m * r)) :
    (s.val / r) * r + s.val % r = s.val ∧ s.val % r < r := by
  refine ⟨by rw [Nat.mul_comm]; exact Nat.div_add_mod s.val r, Nat.mod_lt s.val ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · exact Fin.elim0 (Fin.cast (by simp) s)
  · exact hpos

/-- Tag a single-copy resource state `x : ResourceState M` with its copy index `i : Fin n`. -/
def tagResourceState (i : Fin n) (x : ResourceState M) : ResourceState (Fin n × M) where
  market := (i, x.market)
  nextAvail := x.nextAvail
  driveClock := x.driveClock
  dutyClock := x.dutyClock

theorem tagResourceState_def (i : Fin n) (x : ResourceState M) :
    tagResourceState i x =
      { market := (i, x.market)
        nextAvail := x.nextAvail
        driveClock := x.driveClock
        dutyClock := x.dutyClock } := by
  rfl

/-- Project a copy-tagged resource state `x : ResourceState (Fin n × M)` back to `M`. -/
def untagResourceState (x : ResourceState (Fin n × M)) : ResourceState M where
  market := x.market.2
  nextAvail := x.nextAvail
  driveClock := x.driveClock
  dutyClock := x.dutyClock

theorem untagResourceState_def (x : ResourceState (Fin n × M)) :
    untagResourceState x =
      { market := x.market.2
        nextAvail := x.nextAvail
        driveClock := x.driveClock
        dutyClock := x.dutyClock } := by
  rfl

@[simp, grind =]
theorem untagResourceState_tagResourceState (i : Fin n) (x : ResourceState M) :
    untagResourceState (tagResourceState i x) = x := by rfl

@[simp, grind =]
theorem tagResourceState_market (i : Fin n) (x : ResourceState M) :
    (tagResourceState i x).market = (i, x.market) := by rfl

@[simp, grind =]
theorem tagResourceState_nextAvail (i : Fin n) (x : ResourceState M) :
    (tagResourceState i x).nextAvail = x.nextAvail := by rfl

@[simp, grind =]
theorem tagResourceState_driveClock (i : Fin n) (x : ResourceState M) :
    (tagResourceState i x).driveClock = x.driveClock := by rfl

@[simp, grind =]
theorem tagResourceState_dutyClock (i : Fin n) (x : ResourceState M) :
    (tagResourceState i x).dutyClock = x.dutyClock := by rfl

/-- Tag a single-copy load tender `l : LoadTender M` with its copy index `i : Fin n`. -/
def tagLoadTender (i : Fin n) (l : LoadTender M) : LoadTender (Fin n × M) where
  arrivalTime := l.arrivalTime
  origin := (i, l.origin)
  dest := (i, l.dest)
  pickupDeadline := l.pickupDeadline
  travelTime := l.travelTime
  driveRequired := l.driveRequired
  dutyRequired := l.dutyRequired
  baseReward := l.baseReward

theorem tagLoadTender_def (i : Fin n) (l : LoadTender M) :
    tagLoadTender i l =
      { arrivalTime := l.arrivalTime
        origin := (i, l.origin)
        dest := (i, l.dest)
        pickupDeadline := l.pickupDeadline
        travelTime := l.travelTime
        driveRequired := l.driveRequired
        dutyRequired := l.dutyRequired
        baseReward := l.baseReward } := by
  rfl

/-- Project a copy-tagged load tender `l : LoadTender (Fin n × M)` back to `M`. -/
def untagLoadTender (l : LoadTender (Fin n × M)) : LoadTender M where
  arrivalTime := l.arrivalTime
  origin := l.origin.2
  dest := l.dest.2
  pickupDeadline := l.pickupDeadline
  travelTime := l.travelTime
  driveRequired := l.driveRequired
  dutyRequired := l.dutyRequired
  baseReward := l.baseReward

theorem untagLoadTender_def (l : LoadTender (Fin n × M)) :
    untagLoadTender l =
      { arrivalTime := l.arrivalTime
        origin := l.origin.2
        dest := l.dest.2
        pickupDeadline := l.pickupDeadline
        travelTime := l.travelTime
        driveRequired := l.driveRequired
        dutyRequired := l.dutyRequired
        baseReward := l.baseReward } := by
  rfl

@[simp, grind =]
theorem untagLoadTender_tagLoadTender (i : Fin n) (l : LoadTender M) :
    untagLoadTender (tagLoadTender i l) = l := by rfl

@[simp, grind =]
theorem tagLoadTender_origin (i : Fin n) (l : LoadTender M) :
    (tagLoadTender i l).origin = (i, l.origin) := by rfl

@[simp, grind =]
theorem tagLoadTender_dest (i : Fin n) (l : LoadTender M) :
    (tagLoadTender i l).dest = (i, l.dest) := by rfl

@[simp, grind =]
theorem tagLoadTender_baseReward (i : Fin n) (l : LoadTender M) :
    (tagLoadTender i l).baseReward = l.baseReward := by rfl

/-- Disjoint `n`-fold replication `I_0^n` of a base scenario `sc : FleetScenario M k₀ N` into
`n * k₀` resources and `n * N` load arrivals over `Fin n × M`, where no feasible transition or
arrival couples distinct copies. -/
def replicateScenario (n : ℕ) (sc : FleetScenario M k₀ N) :
    FleetScenario (Fin n × M) (n * k₀) (n * N) where
  initState k := tagResourceState k.divNat (sc.initState k.modNat)
  loads t := tagLoadTender t.divNat (sc.loads t.modNat)
  feasibleGate x l :=
    decide (x.market.1 = l.origin.1) &&
      sc.feasibleGate (untagResourceState x) (untagLoadTender l)
  serviceStep x l :=
    tagResourceState x.market.1 (sc.serviceStep (untagResourceState x) (untagLoadTender l))
  idleStep x l :=
    if x.market.1 = l.origin.1 then
      tagResourceState x.market.1 (sc.idleStep (untagResourceState x) (untagLoadTender l))
    else x
  reward x l := sc.reward (untagResourceState x) (untagLoadTender l)
  omega := sc.omega
  termVal m := sc.termVal m.2

@[simp]
theorem replicateScenario_initState (n : ℕ) (sc : FleetScenario M k₀ N) (k : Fin (n * k₀)) :
    (replicateScenario n sc).initState k =
      tagResourceState k.divNat (sc.initState k.modNat) := by rfl

@[simp]
theorem replicateScenario_loads (n : ℕ) (sc : FleetScenario M k₀ N) (t : Fin (n * N)) :
    (replicateScenario n sc).loads t = tagLoadTender t.divNat (sc.loads t.modNat) := by rfl

@[simp]
theorem replicateScenario_feasible (n : ℕ) (sc : FleetScenario M k₀ N)
    (x : ResourceState (Fin n × M)) (l : LoadTender (Fin n × M)) :
    (replicateScenario n sc).feasible x l ↔
      x.market.1 = l.origin.1 ∧
        sc.feasible (untagResourceState x) (untagLoadTender l) := by
  simp [FleetScenario.feasible_def, replicateScenario, Bool.and_eq_true]

@[simp]
theorem replicateScenario_serviceStep (n : ℕ) (sc : FleetScenario M k₀ N)
    (x : ResourceState (Fin n × M)) (l : LoadTender (Fin n × M)) :
    (replicateScenario n sc).serviceStep x l =
      tagResourceState x.market.1
        (sc.serviceStep (untagResourceState x) (untagLoadTender l)) := by rfl

@[simp]
theorem replicateScenario_idleStep (n : ℕ) (sc : FleetScenario M k₀ N)
    (x : ResourceState (Fin n × M)) (l : LoadTender (Fin n × M)) :
    (replicateScenario n sc).idleStep x l =
      if x.market.1 = l.origin.1 then
        tagResourceState x.market.1 (sc.idleStep (untagResourceState x) (untagLoadTender l))
      else x := by rfl

@[simp]
theorem replicateScenario_reward (n : ℕ) (sc : FleetScenario M k₀ N)
    (x : ResourceState (Fin n × M)) (l : LoadTender (Fin n × M)) :
    (replicateScenario n sc).reward x l =
      sc.reward (untagResourceState x) (untagLoadTender l) := by rfl

@[simp]
theorem replicateScenario_omega (n : ℕ) (sc : FleetScenario M k₀ N) :
    (replicateScenario n sc).omega = sc.omega := by rfl

@[simp]
theorem replicateScenario_termVal (n : ℕ) (sc : FleetScenario M k₀ N) (m : Fin n × M) :
    (replicateScenario n sc).termVal m = sc.termVal m.2 := by rfl

/-- Number of arrivals belonging to copy `i : Fin n` that have occurred prior to step
`s : Fin (n * N + 1)`. -/
def copyStep (i : Fin n) (N : ℕ) (s : Fin (n * N + 1)) : Fin (N + 1) :=
  ⟨min N (s.val - i.val * N), by omega⟩

theorem copyStep_def (i : Fin n) (N : ℕ) (s : Fin (n * N + 1)) :
    copyStep i N s = ⟨min N (s.val - i.val * N), by omega⟩ := by rfl

@[simp]
theorem copyStep_zero (i : Fin n) : copyStep i N 0 = 0 := by ext; simp [copyStep]

@[simp]
theorem copyStep_last (i : Fin n) : copyStep i N (Fin.last (n * N)) = Fin.last N := by
  ext; simp only [copyStep, Fin.val_last]
  have h : i.val * N + N ≤ n * N := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right N i.isLt
  omega

private lemma copyStep_castSucc_of_divNat_eq (i : Fin n) (s : Fin (n * N)) (h : s.divNat = i) :
    copyStep i N s.castSucc = s.modNat.castSucc := by
  ext; simp only [copyStep, Fin.val_castSucc, Fin.modNat]
  obtain ⟨hdiv, hmod⟩ := fin_div_add_mod s
  have hi : i.val = s.val / N := (congrArg Fin.val h).symm
  rw [hi]; omega

private lemma copyStep_succ_of_divNat_eq (i : Fin n) (s : Fin (n * N)) (h : s.divNat = i) :
    copyStep i N s.succ = s.modNat.succ := by
  ext; simp only [copyStep, Fin.val_succ, Fin.modNat]
  obtain ⟨hdiv, hmod⟩ := fin_div_add_mod s
  have hi : i.val = s.val / N := (congrArg Fin.val h).symm
  rw [hi]; omega

private lemma copyStep_succ_of_divNat_ne (i : Fin n) (s : Fin (n * N)) (h : s.divNat ≠ i) :
    copyStep i N s.succ = copyStep i N s.castSucc := by
  ext; simp only [copyStep, Fin.val_succ, Fin.val_castSucc]
  obtain ⟨hdiv, hmod⟩ := fin_div_add_mod s
  rcases lt_or_gt_of_ne (fun heq ↦ h (Fin.ext heq)) with hlt | hgt
  · have : (s.val / N) * N + N ≤ i.val * N := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right N hlt
    omega
  · have : i.val * N + N ≤ (s.val / N) * N := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right N hgt
    omega

/-- Restriction of a global acceptance plan `a : Fin (n * N) → Bool` to the arrivals of copy
`i : Fin n`. -/
def slicePlan (i : Fin n) (a : Fin (n * N) → Bool) (t₀ : Fin N) : Bool :=
  a (finProdFinEquiv (i, t₀))

theorem slicePlan_def (i : Fin n) (a : Fin (n * N) → Bool) (t₀ : Fin N) :
    slicePlan i a t₀ = a (finProdFinEquiv (i, t₀)) := by rfl

/-- Extension of a single-copy plan `a₀ : Fin N → Bool` to `Fin (n * N)` supported on copy
`i : Fin n` (rejecting all arrivals outside copy `i`). -/
def embedPlan (i : Fin n) (a₀ : Fin N → Bool) (t : Fin (n * N)) : Bool :=
  if t.divNat = i then a₀ t.modNat else false

theorem embedPlan_def (i : Fin n) (a₀ : Fin N → Bool) (t : Fin (n * N)) :
    embedPlan i a₀ t = if t.divNat = i then a₀ t.modNat else false := by rfl

@[simp, grind =]
theorem slicePlan_embedPlan (i : Fin n) (a₀ : Fin N → Bool) :
    slicePlan i (embedPlan i a₀) = a₀ := by ext t₀; simp [slicePlan, embedPlan]

theorem embedPlan_eq_false_of_ne (i : Fin n) (a₀ : Fin N → Bool) {t : Fin (n * N)}
    (ht : t.divNat ≠ i) : embedPlan i a₀ t = false := by simp [embedPlan, ht]

/-- Every resource `k` in `replicateScenario n sc` remains permanently in its initial copy
`k.divNat` along any trajectory. -/
theorem resourceTrajectory_replicateScenario_copy (sc : FleetScenario M k₀ N)
    (k : Fin (n * k₀)) (a : Fin (n * N) → Bool) (s : Fin (n * N + 1)) :
    (resourceTrajectory (replicateScenario n sc) k a s).market.1 = k.divNat := by
  induction s using Fin.induction with
  | zero =>
      rw [resourceTrajectory_zero]
      rfl
  | succ t ih =>
      rw [resourceTrajectory_succ]
      split_ifs with hat
      · change (tagResourceState _ _).market.1 = k.divNat
        simpa using ih
      · change (if (resourceTrajectory (replicateScenario n sc) k a t.castSucc).market.1 =
              t.divNat then tagResourceState _ _ else _).market.1 = k.divNat
        split_ifs <;> simpa using ih

/-- Any plan `a` that is feasible for resource `k` in `replicateScenario n sc` must reject all
arrivals `t` outside resource `k`'s copy (`t.divNat ≠ k.divNat`). -/
theorem eq_false_of_isFeasibleResourcePlan_replicateScenario {sc : FleetScenario M k₀ N}
    {k : Fin (n * k₀)} {a : Fin (n * N) → Bool}
    (ha : IsFeasibleResourcePlan (replicateScenario n sc) k a) {t : Fin (n * N)}
    (ht : t.divNat ≠ k.divNat) : a t = false := by
  cases hbool : a t
  · rfl
  · exfalso
    have hfeas := (replicateScenario_feasible n sc _ _).1
      ((isFeasibleResourcePlan_iff _ _ _).1 ha t hbool)
    exact ht (hfeas.1.symm.trans (resourceTrajectory_replicateScenario_copy sc k a t.castSucc))

/-- Trajectory decoupling on `replicateScenario n sc`: for any plan `a` supported on resource `k`'s
own copy `k.divNat`, the state at step `s` is the copy-tagged state of `sc` at local step
`copyStep k.divNat N s`. -/
theorem resourceTrajectory_replicateScenario_eq (sc : FleetScenario M k₀ N)
    (k : Fin (n * k₀)) {a : Fin (n * N) → Bool}
    (hsupp : ∀ t : Fin (n * N), t.divNat ≠ k.divNat → a t = false) (s : Fin (n * N + 1)) :
    resourceTrajectory (replicateScenario n sc) k a s =
      tagResourceState k.divNat
        (resourceTrajectory sc k.modNat (slicePlan k.divNat a) (copyStep k.divNat N s)) := by
  induction s using Fin.induction with
  | zero =>
      rw [resourceTrajectory_zero, copyStep_zero, resourceTrajectory_zero]
      rfl
  | succ t ih =>
      rw [resourceTrajectory_succ, ih]
      by_cases ht : t.divNat = k.divNat
      · rw [copyStep_succ_of_divNat_eq k.divNat t ht,
          copyStep_castSucc_of_divNat_eq k.divNat t ht, resourceTrajectory_succ]
        have hat : a t = slicePlan k.divNat a t.modNat := by
          rw [slicePlan_def, ← ht, finProdFinEquiv_divNat_modNat]
        rw [hat]
        split_ifs <;> simp [ht]
      · rw [hsupp t ht, copyStep_succ_of_divNat_ne k.divNat t ht]
        simp [Ne.symm ht]

/-- Characterization of feasible single-resource plans in `replicateScenario n sc`: a plan `a` is
feasible for resource `k` if and only if it rejects all arrivals outside copy `k.divNat` and its
slice on copy `k.divNat` is feasible for `k.modNat` in `sc`. -/
theorem isFeasibleResourcePlan_replicateScenario_iff (sc : FleetScenario M k₀ N)
    (k : Fin (n * k₀)) (a : Fin (n * N) → Bool) :
    IsFeasibleResourcePlan (replicateScenario n sc) k a ↔
      (∀ t : Fin (n * N), t.divNat ≠ k.divNat → a t = false) ∧
        IsFeasibleResourcePlan sc k.modNat (slicePlan k.divNat a) := by
  constructor
  · intro ha
    have hsupp : ∀ t : Fin (n * N), t.divNat ≠ k.divNat → a t = false :=
      fun t ht ↦ eq_false_of_isFeasibleResourcePlan_replicateScenario ha ht
    refine ⟨hsupp, (isFeasibleResourcePlan_iff sc k.modNat _).2 fun t₀ ht₀ ↦ ?_⟩
    let t : Fin (n * N) := finProdFinEquiv (k.divNat, t₀)
    have hdiv : t.divNat = k.divNat := finProdFinEquiv_divNat k.divNat t₀
    have hmod : t.modNat = t₀ := finProdFinEquiv_modNat k.divNat t₀
    have hfeas := (isFeasibleResourcePlan_iff _ _ _).1 ha t (by simpa [t, slicePlan] using ht₀)
    rw [resourceTrajectory_replicateScenario_eq sc k hsupp t.castSucc,
      copyStep_castSucc_of_divNat_eq k.divNat t hdiv, hmod] at hfeas
    simpa [t, hmod] using ((replicateScenario_feasible n sc _ _).1 hfeas).2
  · rintro ⟨hsupp, ha₀⟩
    rw [isFeasibleResourcePlan_iff]
    intro t hat
    have hdiv : t.divNat = k.divNat := by
      by_contra hne
      rw [hsupp t hne] at hat
      cases hat
    rw [resourceTrajectory_replicateScenario_eq sc k hsupp t.castSucc,
      copyStep_castSucc_of_divNat_eq k.divNat t hdiv]
    have hslice : slicePlan k.divNat a t.modNat = true := by
      rw [slicePlan_def, ← hdiv, finProdFinEquiv_divNat_modNat]
      exact hat
    exact (replicateScenario_feasible n sc _ _).2
      ⟨hdiv.symm, by simpa using (isFeasibleResourcePlan_iff _ _ _).1 ha₀ t.modNat hslice⟩

/-- Embedding a local plan `a₀ : Fin N → Bool` into copy `k.divNat` preserves single-resource
feasibility. -/
theorem isFeasibleResourcePlan_embedPlan_iff (sc : FleetScenario M k₀ N)
    (k : Fin (n * k₀)) (a₀ : Fin N → Bool) :
    IsFeasibleResourcePlan (replicateScenario n sc) k (embedPlan k.divNat a₀) ↔
      IsFeasibleResourcePlan sc k.modNat a₀ := by
  rw [isFeasibleResourcePlan_replicateScenario_iff, slicePlan_embedPlan]
  exact ⟨And.right, fun h ↦ ⟨fun _ ht ↦ embedPlan_eq_false_of_ne k.divNat a₀ ht, h⟩⟩

/-- For any plan `a` supported on copy `k.divNat`, its primal reward in `replicateScenario n sc`
equals the primal reward of its slice in `sc`. -/
theorem resourcePlanReward_replicateScenario (sc : FleetScenario M k₀ N)
    (k : Fin (n * k₀)) {a : Fin (n * N) → Bool}
    (hsupp : ∀ t : Fin (n * N), t.divNat ≠ k.divNat → a t = false) :
    resourcePlanReward (replicateScenario n sc) k a =
      resourcePlanReward sc k.modNat (slicePlan k.divNat a) := by
  rw [resourcePlanReward_def, resourcePlanReward_def]
  have hterm :
      (replicateScenario n sc).omega * (replicateScenario n sc).termVal
          (resourceTrajectory (replicateScenario n sc) k a (Fin.last (n * N))).market =
        sc.omega * sc.termVal
          (resourceTrajectory sc k.modNat (slicePlan k.divNat a) (Fin.last N)).market := by
    rw [resourceTrajectory_replicateScenario_eq sc k hsupp (Fin.last (n * N)), copyStep_last]
    rfl
  have hsum :
      (∑ t : Fin (n * N), if a t then (replicateScenario n sc).reward
          (resourceTrajectory (replicateScenario n sc) k a t.castSucc)
          ((replicateScenario n sc).loads t) else 0) =
        ∑ t₀ : Fin N, if slicePlan k.divNat a t₀ then sc.reward
          (resourceTrajectory sc k.modNat (slicePlan k.divNat a) t₀.castSucc)
          (sc.loads t₀) else 0 := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single k.divNat]
    · refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
      set t := finProdFinEquiv (k.divNat, t₀)
      have hdiv : t.divNat = k.divNat := finProdFinEquiv_divNat k.divNat t₀
      have hmod : t.modNat = t₀ := finProdFinEquiv_modNat k.divNat t₀
      rw [resourceTrajectory_replicateScenario_eq sc k hsupp t.castSucc,
        copyStep_castSucc_of_divNat_eq k.divNat t hdiv, hmod]
      dsimp [slicePlan]
      rw [replicateScenario_loads, hmod, replicateScenario_reward,
        untagResourceState_tagResourceState, untagLoadTender_tagLoadTender]
      rfl
    · intro i _ hi
      refine Finset.sum_eq_zero fun t₀ _ ↦ ?_
      have hdiv : (finProdFinEquiv (i, t₀)).divNat ≠ k.divNat := by simpa using hi
      simp [hsupp _ hdiv]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ k.divNat))
  rw [hsum, hterm]

/-- For any plan `a` supported on copy `k.divNat`, its dual-netted value in `replicateScenario n sc`
under dual vector `lam` equals the dual-netted value of its slice in `sc` under the copy-sliced
dual prices `fun t₀ ↦ lam (finProdFinEquiv (k.divNat, t₀))`. -/
theorem dualResourcePlanValue_replicateScenario (sc : FleetScenario M k₀ N)
    (k : Fin (n * k₀)) (lam : Fin (n * N) → ℝ) {a : Fin (n * N) → Bool}
    (hsupp : ∀ t : Fin (n * N), t.divNat ≠ k.divNat → a t = false) :
    dualResourcePlanValue (replicateScenario n sc) k lam a =
      dualResourcePlanValue sc k.modNat (fun t₀ ↦ lam (finProdFinEquiv (k.divNat, t₀)))
        (slicePlan k.divNat a) := by
  rw [dualResourcePlanValue_eq_sub_sum, dualResourcePlanValue_eq_sub_sum,
    resourcePlanReward_replicateScenario sc k hsupp]
  have hsum :
      (∑ t : Fin (n * N), if a t then lam t else 0) =
        ∑ t₀ : Fin N,
          if slicePlan k.divNat a t₀ then lam (finProdFinEquiv (k.divNat, t₀)) else 0 := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single k.divNat]
    · rfl
    · intro i _ hi
      refine Finset.sum_eq_zero fun t₀ _ ↦ ?_
      have hdiv : (finProdFinEquiv (i, t₀)).divNat ≠ k.divNat := by simpa using hi
      simp [hsupp _ hdiv]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ k.divNat))
  rw [hsum]

/-- Per-resource dual subproblem invariance on `replicateScenario n sc`: resource `k`'s optimal
subproblem value equals the base subproblem value of `k.modNat` under the copy-sliced dual vector
`fun t₀ ↦ lam (finProdFinEquiv (k.divNat, t₀))`. -/
theorem subproblemOptimalValue_replicateScenario (sc : FleetScenario M k₀ N)
    (k : Fin (n * k₀)) (lam : Fin (n * N) → ℝ) :
    subproblemOptimalValue (replicateScenario n sc) k lam =
      subproblemOptimalValue sc k.modNat (fun t₀ ↦ lam (finProdFinEquiv (k.divNat, t₀))) := by
  apply le_antisymm
  · rw [subproblemOptimalValue_def, Finset.sup'_le_iff]
    intro a ha
    have hfeas := (isFeasibleResourcePlan_replicateScenario_iff sc k a).1
      ((mem_feasibleResourcePlans_iff (replicateScenario n sc) k a).1 ha)
    rw [dualResourcePlanValue_replicateScenario sc k lam hfeas.1]
    exact dualResourcePlanValue_le_subproblemOptimalValue hfeas.2 _
  · rw [subproblemOptimalValue_def, Finset.sup'_le_iff]
    intro a₀ ha₀
    have hfeas : IsFeasibleResourcePlan (replicateScenario n sc) k (embedPlan k.divNat a₀) :=
      (isFeasibleResourcePlan_embedPlan_iff sc k a₀).2
        ((mem_feasibleResourcePlans_iff sc k.modNat a₀).1 ha₀)
    have hval := dualResourcePlanValue_replicateScenario sc k lam
      (fun _ ht ↦ embedPlan_eq_false_of_ne k.divNat a₀ ht)
    rw [slicePlan_embedPlan] at hval
    rw [← hval]
    exact dualResourcePlanValue_le_subproblemOptimalValue hfeas lam

/-- Lagrangian bound decomposition across copies: the Lagrangian bound on `replicateScenario n sc`
equals the sum over all `n` copies of the base Lagrangian bound on `sc` evaluated at each copy's
dual slice. -/
theorem lagrangianBound_replicateScenario (sc : FleetScenario M k₀ N)
    (lam : Fin (n * N) → ℝ) :
    lagrangianBound (replicateScenario n sc) lam =
      ∑ i : Fin n, lagrangianBound sc (fun t₀ ↦ lam (finProdFinEquiv (i, t₀))) := by
  rw [lagrangianBound_def]
  have hlam :
      (∑ t : Fin (n * N), lam t) =
        ∑ i : Fin n, ∑ t₀ : Fin N, lam (finProdFinEquiv (i, t₀)) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hsub :
      (∑ k : Fin (n * k₀), subproblemOptimalValue (replicateScenario n sc) k lam) =
        ∑ i : Fin n, ∑ k_loc : Fin k₀,
          subproblemOptimalValue sc k_loc (fun t₀ ↦ lam (finProdFinEquiv (i, t₀))) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k_loc _ ↦ ?_
    rw [subproblemOptimalValue_replicateScenario]
    simp
  rw [hlam, hsub, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [lagrangianBound_def]

/-- Replication of a single-copy dual vector `lam₀ : Fin N → ℝ` across all `n` copies. -/
def replicateDual (n : ℕ) (lam₀ : Fin N → ℝ) (t : Fin (n * N)) : ℝ :=
  lam₀ t.modNat

theorem replicateDual_def (n : ℕ) (lam₀ : Fin N → ℝ) (t : Fin (n * N)) :
    replicateDual n lam₀ t = lam₀ t.modNat := by
  rfl

/-- Evaluating `lagrangianBound` on `replicateScenario n sc` at the replicated dual vector
`replicateDual n lam₀` gives `(n : ℝ) * lagrangianBound sc lam₀`. -/
theorem lagrangianBound_replicateDual (sc : FleetScenario M k₀ N) (lam₀ : Fin N → ℝ) :
    lagrangianBound (replicateScenario n sc) (replicateDual n lam₀) =
      (n : ℝ) * lagrangianBound sc lam₀ := by
  rw [lagrangianBound_replicateScenario]
  have hslice :
      ∀ i : Fin n, (fun t₀ ↦ replicateDual n lam₀ (finProdFinEquiv (i, t₀))) = lam₀ :=
    fun i ↦ by ext t₀; simp [replicateDual]
  simp [hslice]

/-- If `B` lower-bounds `lagrangianBound sc lam₀` for all nonnegative dual vectors `lam₀ ≥ 0`, then
`(n : ℝ) * B` lower-bounds `lagrangianBound (replicateScenario n sc) lam` for all nonnegative dual
vectors `lam ≥ 0`. -/
theorem le_lagrangianBound_replicateScenario {sc : FleetScenario M k₀ N} {B : ℝ}
    (hB : ∀ lam₀ : Fin N → ℝ, (∀ t₀ : Fin N, 0 ≤ lam₀ t₀) → B ≤ lagrangianBound sc lam₀)
    {lam : Fin (n * N) → ℝ} (hlam : ∀ t : Fin (n * N), 0 ≤ lam t) :
    (n : ℝ) * B ≤ lagrangianBound (replicateScenario n sc) lam := by
  rw [lagrangianBound_replicateScenario]
  have hsum :
      (∑ _i : Fin n, B) ≤
        ∑ i : Fin n, lagrangianBound sc (fun t₀ ↦ lam (finProdFinEquiv (i, t₀))) :=
    Finset.sum_le_sum fun i _ ↦ hB _ fun t₀ ↦ hlam (finProdFinEquiv (i, t₀))
  simpa using hsum

/-- Unconditional optimal dual scaling under `n`-fold replication: there exist nonnegative optimal
dual vectors `lam₀` on `sc` and `lam` on `replicateScenario n sc` such that
`L(lam; I_0^n) = n * L(lam₀; I_0)`. -/
theorem exists_optimal_dual_replicateScenario (n : ℕ) (sc : FleetScenario M k₀ N) :
    ∃ (lam₀ : Fin N → ℝ) (lam : Fin (n * N) → ℝ),
      (∀ t₀ : Fin N, 0 ≤ lam₀ t₀) ∧
      (∀ t : Fin (n * N), 0 ≤ lam t) ∧
      (∀ lam₀' : Fin N → ℝ, (∀ t₀ : Fin N, 0 ≤ lam₀' t₀) →
        lagrangianBound sc lam₀ ≤ lagrangianBound sc lam₀') ∧
      (∀ lam' : Fin (n * N) → ℝ, (∀ t : Fin (n * N), 0 ≤ lam' t) →
        lagrangianBound (replicateScenario n sc) lam ≤
          lagrangianBound (replicateScenario n sc) lam') ∧
      lagrangianBound (replicateScenario n sc) lam =
        (n : ℝ) * lagrangianBound sc lam₀ := by
  obtain ⟨_, lam₀, _, hlam₀, _, _, hmin₀⟩ := exists_dantzig_wolfe_optimal_pair sc
  refine ⟨lam₀, replicateDual n lam₀, hlam₀, fun t ↦ hlam₀ t.modNat, hmin₀, ?_,
    lagrangianBound_replicateDual sc lam₀⟩
  intro lam' hlam'
  rw [lagrangianBound_replicateDual]
  exact le_lagrangianBound_replicateScenario hmin₀ hlam'

/-- Restriction of a global joint plan `π : JointPlan (n * k₀) (n * N)` to copy `i : Fin n`,
keeping assignments of copy-`i` arrivals to copy-`i` resources. -/
def sliceJointPlan (i : Fin n) (π : JointPlan (n * k₀) (n * N)) : JointPlan k₀ N :=
  fun t₀ ↦ match π (finProdFinEquiv (i, t₀)) with
    | some k => if k.divNat = i then some k.modNat else none
    | none => none

theorem sliceJointPlan_def (i : Fin n) (π : JointPlan (n * k₀) (n * N)) (t₀ : Fin N) :
    sliceJointPlan i π t₀ = match π (finProdFinEquiv (i, t₀)) with
      | some k => if k.divNat = i then some k.modNat else none
      | none => none := by
  rfl

/-- For any global joint plan `π`, the assignment indicator of `sliceJointPlan i π` on `k_loc`
coincides with the copy-`i` slice of `jointAssignInd π (finProdFinEquiv (i, k_loc))`. -/
theorem jointAssignInd_sliceJointPlan (i : Fin n) (π : JointPlan (n * k₀) (n * N))
    (k_loc : Fin k₀) :
    jointAssignInd (sliceJointPlan i π) k_loc =
      slicePlan i (jointAssignInd π (finProdFinEquiv (i, k_loc))) := by
  ext t₀
  rw [slicePlan_def, jointAssignInd_def, jointAssignInd_def, sliceJointPlan_def]
  cases h : π (finProdFinEquiv (i, t₀)) with
  | none => simp
  | some k =>
      dsimp only
      by_cases hk : k.divNat = i
      · have heq : k = finProdFinEquiv (i, k_loc) ↔ k.modNat = k_loc :=
          ⟨by rintro rfl; exact finProdFinEquiv_modNat i k_loc,
            fun hmod ↦ by rw [← hmod, ← hk, finProdFinEquiv_divNat_modNat]⟩
        simp [hk, heq]
      · have hne : k ≠ finProdFinEquiv (i, k_loc) := by
          rintro rfl
          exact hk (finProdFinEquiv_divNat i k_loc)
        simp [hk, hne]

/-- If `π` is a feasible joint plan on `replicateScenario n sc`, then each copy restriction
`sliceJointPlan i π` is a feasible joint plan on `sc`. -/
theorem isFeasibleJointPlan_sliceJointPlan {sc : FleetScenario M k₀ N}
    {π : JointPlan (n * k₀) (n * N)} (hπ : IsFeasibleJointPlan (replicateScenario n sc) π)
    (i : Fin n) : IsFeasibleJointPlan sc (sliceJointPlan i π) := by
  rw [isFeasibleJointPlan_iff]
  intro k_loc
  rw [jointAssignInd_sliceJointPlan]
  have hk := (isFeasibleResourcePlan_replicateScenario_iff sc (finProdFinEquiv (i, k_loc)) _).1
    ((isFeasibleJointPlan_iff _ _).1 hπ (finProdFinEquiv (i, k_loc)))
  simpa using hk.2

/-- For any feasible joint plan `π` on `replicateScenario n sc`, its joint plan value equals the
sum over all `n` copies of the base joint plan values of `sliceJointPlan i π`. -/
theorem jointPlanValue_replicateScenario_eq_sum {sc : FleetScenario M k₀ N}
    {π : JointPlan (n * k₀) (n * N)} (hπ : IsFeasibleJointPlan (replicateScenario n sc) π) :
    jointPlanValue (replicateScenario n sc) π =
      ∑ i : Fin n, jointPlanValue sc (sliceJointPlan i π) := by
  rw [jointPlanValue_def, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [jointPlanValue_def]
  refine Finset.sum_congr rfl fun k_loc _ ↦ ?_
  have hk := (isFeasibleResourcePlan_replicateScenario_iff sc (finProdFinEquiv (i, k_loc)) _).1
    ((isFeasibleJointPlan_iff _ _).1 hπ (finProdFinEquiv (i, k_loc)))
  rw [resourcePlanReward_replicateScenario sc (finProdFinEquiv (i, k_loc)) hk.1,
    jointAssignInd_sliceJointPlan]
  simp

/-- Replication of a base joint plan `π₀ : JointPlan k₀ N` across all `n` copies. -/
def replicateJointPlan (n : ℕ) (π₀ : JointPlan k₀ N) : JointPlan (n * k₀) (n * N) :=
  fun t ↦ (π₀ t.modNat).map fun k_loc ↦ finProdFinEquiv (t.divNat, k_loc)

theorem replicateJointPlan_def (n : ℕ) (π₀ : JointPlan k₀ N) (t : Fin (n * N)) :
    replicateJointPlan n π₀ t =
      (π₀ t.modNat).map fun k_loc ↦ finProdFinEquiv (t.divNat, k_loc) := by
  rfl

/-- The per-resource assignment indicator of `replicateJointPlan n π₀` on resource `k` is the
embedding of `jointAssignInd π₀ k.modNat` into copy `k.divNat`. -/
theorem jointAssignInd_replicateJointPlan (π₀ : JointPlan k₀ N) (k : Fin (n * k₀)) :
    jointAssignInd (replicateJointPlan n π₀) k =
      embedPlan k.divNat (jointAssignInd π₀ k.modNat) := by
  ext t
  rw [jointAssignInd_def, embedPlan_def, jointAssignInd_def, replicateJointPlan_def]
  cases h : π₀ t.modNat with
  | none => simp
  | some k_loc =>
      by_cases ht : t.divNat = k.divNat
      · have heq : finProdFinEquiv (k.divNat, k_loc) = k ↔ k_loc = k.modNat :=
          ⟨fun hk ↦ by rw [← hk, finProdFinEquiv_modNat],
            by rintro rfl; exact finProdFinEquiv_divNat_modNat k⟩
        simp [ht, heq]
      · have hne : finProdFinEquiv (t.divNat, k_loc) ≠ k :=
          fun hk ↦ ht (by rw [← hk, finProdFinEquiv_divNat])
        simp [ht, hne]

/-- Replicating any feasible joint plan `π₀` of `sc` yields a feasible joint plan on
`replicateScenario n sc`. -/
theorem isFeasibleJointPlan_replicateJointPlan {sc : FleetScenario M k₀ N}
    {π₀ : JointPlan k₀ N} (hπ₀ : IsFeasibleJointPlan sc π₀) :
    IsFeasibleJointPlan (replicateScenario n sc) (replicateJointPlan n π₀) := by
  rw [isFeasibleJointPlan_iff]
  intro k
  rw [jointAssignInd_replicateJointPlan, isFeasibleResourcePlan_embedPlan_iff]
  exact (isFeasibleJointPlan_iff sc π₀).1 hπ₀ k.modNat

/-- The joint plan value of `replicateJointPlan n π₀` on `replicateScenario n sc` is `n` times the
base joint plan value of `π₀` on `sc`. -/
theorem jointPlanValue_replicateJointPlan (sc : FleetScenario M k₀ N) (π₀ : JointPlan k₀ N) :
    jointPlanValue (replicateScenario n sc) (replicateJointPlan n π₀) =
      (n : ℝ) * jointPlanValue sc π₀ := by
  rw [jointPlanValue_def, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hcopy :
      ∀ i : Fin n, (∑ k_loc : Fin k₀,
          resourcePlanReward (replicateScenario n sc) (finProdFinEquiv (i, k_loc))
            (jointAssignInd (replicateJointPlan n π₀) (finProdFinEquiv (i, k_loc)))) =
        jointPlanValue sc π₀ := by
    intro i
    rw [jointPlanValue_def]
    refine Finset.sum_congr rfl fun k_loc _ ↦ ?_
    set k := finProdFinEquiv (i, k_loc)
    rw [jointAssignInd_replicateJointPlan,
      resourcePlanReward_replicateScenario sc k
        (fun _ ht ↦ embedPlan_eq_false_of_ne k.divNat _ ht),
      slicePlan_embedPlan]
    simp [k]
  simp [hcopy]

/-- Additivity of the joint integer optimum under `n`-fold disjoint replication:
`V*(I_0^n) = n V*(I_0)`. -/
theorem optimalJointValue_replicateScenario (sc : FleetScenario M k₀ N) :
    optimalJointValue (replicateScenario n sc) = (n : ℝ) * optimalJointValue sc := by
  apply le_antisymm
  · rw [optimalJointValue_def, Finset.sup'_le_iff]
    intro π hπ_mem
    have hπ := (mem_feasibleJointPlans_iff (replicateScenario n sc) π).1 hπ_mem
    rw [jointPlanValue_replicateScenario_eq_sum hπ]
    have hle :
        (∑ i : Fin n, jointPlanValue sc (sliceJointPlan i π)) ≤
          ∑ _i : Fin n, optimalJointValue sc :=
      Finset.sum_le_sum fun i _ ↦
        jointPlanValue_le_optimalJointValue (isFeasibleJointPlan_sliceJointPlan hπ i)
    simpa using hle
  · obtain ⟨π₀, hπ₀_mem, hπ₀_eq⟩ :=
      Finset.exists_mem_eq_sup' (feasibleJointPlans_nonempty sc) (jointPlanValue sc)
    have hπ₀ := (mem_feasibleJointPlans_iff sc π₀).1 hπ₀_mem
    have hle := jointPlanValue_le_optimalJointValue
      (isFeasibleJointPlan_replicateJointPlan (n := n) hπ₀)
    rw [optimalJointValue_def, hπ₀_eq, ← jointPlanValue_replicateJointPlan]
    exact hle

/-- Scale-invariance of per-resource Lagrangian slack under `n`-fold replication: if the base
scenario `sc` with `k₀ > 0` resources has duality gap at least `g₀` against every nonnegative dual
vector `lam₀ ≥ 0`, then for every `n ≥ 1` and every nonnegative dual vector `lam ≥ 0` on
`replicateScenario n sc`, the per-resource slack is at least `g₀ / k₀`. -/
theorem per_resource_slack_replicateScenario {sc : FleetScenario M k₀ N} {g₀ : ℝ}
    (hk₀ : 0 < k₀) (hn : 0 < n)
    (hgap : ∀ lam₀ : Fin N → ℝ, (∀ t₀ : Fin N, 0 ≤ lam₀ t₀) →
      optimalJointValue sc + g₀ ≤ lagrangianBound sc lam₀)
    {lam : Fin (n * N) → ℝ} (hlam : ∀ t : Fin (n * N), 0 ≤ lam t) :
    g₀ / (k₀ : ℝ) ≤
      (lagrangianBound (replicateScenario n sc) lam -
          optimalJointValue (replicateScenario n sc)) / ((n * k₀ : ℕ) : ℝ) := by
  have hlag := le_lagrangianBound_replicateScenario (n := n) hgap hlam
  rw [optimalJointValue_replicateScenario]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnk₀_pos : (0 : ℝ) < ((n * k₀ : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_pos hn_pos (Nat.cast_pos.mpr hk₀)
  have hdiv :
      ((n : ℝ) * g₀) / ((n * k₀ : ℕ) : ℝ) ≤
        (lagrangianBound (replicateScenario n sc) lam - (n : ℝ) * optimalJointValue sc) /
          ((n * k₀ : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hnk₀_pos)
  have hcancel : ((n : ℝ) * g₀) / ((n * k₀ : ℕ) : ℝ) = g₀ / (k₀ : ℝ) := by
    rw [Nat.cast_mul, mul_div_mul_left g₀ (k₀ : ℝ) (ne_of_gt hn_pos)]
  linarith

section ClockModelReplication

variable (n : ℕ) (init : Fin k₀ → ResourceState M) (loads : Fin N → LoadTender M)
  (rest : LoadTender M → ℝ) (rew : ResourceState M → LoadTender M → ℝ)
  (omega : ℝ) (termVal : M → ℝ)

/-- Clock-model `n`-fold disjoint replication constructed directly via
`FleetScenario.ofClockModel`. -/
def replicateClockModel : FleetScenario (Fin n × M) (n * k₀) (n * N) :=
  FleetScenario.ofClockModel
    (fun k ↦ tagResourceState k.divNat (init k.modNat))
    (fun t ↦ tagLoadTender t.divNat (loads t.modNat))
    (fun l ↦ rest (untagLoadTender l))
    (fun x l ↦ rew (untagResourceState x) (untagLoadTender l))
    omega (fun m ↦ termVal m.2)

theorem replicateClockModel_def :
    replicateClockModel n init loads rest rew omega termVal =
      FleetScenario.ofClockModel
        (fun k ↦ tagResourceState k.divNat (init k.modNat))
        (fun t ↦ tagLoadTender t.divNat (loads t.modNat))
        (fun l ↦ rest (untagLoadTender l))
        (fun x l ↦ rew (untagResourceState x) (untagLoadTender l))
        omega (fun m ↦ termVal m.2) := by rfl

/-- On any plan `a` supported on copy `k.divNat`, `replicateClockModel` and `replicateScenario`
produce the exact same state trajectory. -/
theorem resourceTrajectory_replicateClockModel_eq (k : Fin (n * k₀)) {a : Fin (n * N) → Bool}
    (hsupp : ∀ t : Fin (n * N), t.divNat ≠ k.divNat → a t = false) (s : Fin (n * N + 1)) :
    resourceTrajectory (replicateClockModel n init loads rest rew omega termVal) k a s =
      resourceTrajectory
        (replicateScenario n (FleetScenario.ofClockModel init loads rest rew omega termVal))
        k a s := by
  induction s using Fin.induction with
  | zero => rw [resourceTrajectory_zero, resourceTrajectory_zero]; simp [replicateClockModel]
  | succ t ih =>
      rw [resourceTrajectory_succ, resourceTrajectory_succ, ih]
      cases hat : a t
      · simp only [Bool.false_eq_true, ↓reduceIte, replicateClockModel,
          FleetScenario.ofClockModel_idleStep, replicateScenario_idleStep]
        split_ifs <;> ext <;> simp [tagResourceState_def, untagResourceState_def]
      · have hdiv : t.divNat = k.divNat :=
          by_contra fun hne ↦ by rw [hsupp t hne] at hat; cases hat
        have hcopy := resourceTrajectory_replicateScenario_copy
          (FleetScenario.ofClockModel init loads rest rew omega termVal) k a t.castSucc
        simp only [↓reduceIte, replicateClockModel, FleetScenario.ofClockModel_serviceStep,
          FleetScenario.ofClockModel_loads, replicateScenario_serviceStep,
          replicateScenario_loads, untagLoadTender_tagLoadTender]
        ext <;> simp [hdiv, hcopy, untagResourceState_def, tagLoadTender_def]

private lemma resourceTrajectory_replicateClockModel_copy {k : Fin (n * k₀)}
    {a : Fin (n * N) → Bool}
    (ha : IsFeasibleResourcePlan (replicateClockModel n init loads rest rew omega termVal) k a)
    (s : Fin (n * N + 1)) :
    (resourceTrajectory (replicateClockModel n init loads rest rew omega termVal) k a s).market.1 =
      k.divNat := by
  induction s using Fin.induction with
  | zero => rw [resourceTrajectory_zero]; simp [replicateClockModel]
  | succ t ih =>
      rw [resourceTrajectory_succ]
      cases hat : a t
      · simpa [replicateClockModel] using ih
      · have hfeas := (isFeasibleResourcePlan_iff _ _ _).1 ha t hat
        simp only [replicateClockModel, FleetScenario.ofClockModel_feasible,
          FleetScenario.ofClockModel_loads, isStateFeasible_iff] at hfeas
        have hm : t.divNat = k.divNat := (congrArg Prod.fst hfeas.1).symm.trans ih
        simp [replicateClockModel, hm]

/-- `replicateClockModel` and `replicateScenario` have identical feasible single-resource plans. -/
theorem isFeasibleResourcePlan_replicateClockModel_iff (k : Fin (n * k₀)) (a : Fin (n * N) → Bool) :
    IsFeasibleResourcePlan (replicateClockModel n init loads rest rew omega termVal) k a ↔
      IsFeasibleResourcePlan
        (replicateScenario n (FleetScenario.ofClockModel init loads rest rew omega termVal))
        k a := by
  constructor
  · intro ha
    have hsupp : ∀ t : Fin (n * N), t.divNat ≠ k.divNat → a t = false := fun t ht ↦ by
      cases hat : a t
      · rfl
      · exfalso
        have hfeas := (isFeasibleResourcePlan_iff _ _ _).1 ha t hat
        simp only [replicateClockModel, FleetScenario.ofClockModel_feasible,
          FleetScenario.ofClockModel_loads, isStateFeasible_iff] at hfeas
        exact ht ((congrArg Prod.fst hfeas.1).symm.trans
          (resourceTrajectory_replicateClockModel_copy n init loads rest rew omega termVal ha _))
    rw [isFeasibleResourcePlan_iff]; intro t hat
    have hfeas := (isFeasibleResourcePlan_iff _ _ _).1 ha t hat
    rw [resourceTrajectory_replicateClockModel_eq n init loads rest rew omega termVal k hsupp]
      at hfeas
    simpa only [replicateClockModel, FleetScenario.ofClockModel_feasible,
      FleetScenario.ofClockModel_loads, replicateScenario_feasible, replicateScenario_loads,
      isStateFeasible_iff, untagResourceState_def, untagLoadTender_def, Prod.ext_iff,
      and_assoc] using hfeas
  · intro ha
    have hsupp : ∀ t : Fin (n * N), t.divNat ≠ k.divNat → a t = false :=
      fun t ht ↦ eq_false_of_isFeasibleResourcePlan_replicateScenario ha ht
    rw [isFeasibleResourcePlan_iff]; intro t hat
    rw [resourceTrajectory_replicateClockModel_eq n init loads rest rew omega termVal k hsupp]
    simpa only [replicateClockModel, FleetScenario.ofClockModel_feasible,
      FleetScenario.ofClockModel_loads, replicateScenario_feasible, replicateScenario_loads,
      isStateFeasible_iff, untagResourceState_def, untagLoadTender_def, Prod.ext_iff,
      and_assoc] using (isFeasibleResourcePlan_iff _ _ _).1 ha t hat

/-- On any plan supported on copy `k.divNat`, `replicateClockModel` and `replicateScenario` yield
identical primal rewards. -/
theorem resourcePlanReward_replicateClockModel_eq (k : Fin (n * k₀)) {a : Fin (n * N) → Bool}
    (hsupp : ∀ t : Fin (n * N), t.divNat ≠ k.divNat → a t = false) :
    resourcePlanReward (replicateClockModel n init loads rest rew omega termVal) k a =
      resourcePlanReward
        (replicateScenario n (FleetScenario.ofClockModel init loads rest rew omega termVal))
        k a := by
  rw [resourcePlanReward_def, resourcePlanReward_def,
    resourceTrajectory_replicateClockModel_eq n init loads rest rew omega termVal k hsupp]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [resourceTrajectory_replicateClockModel_eq n init loads rest rew omega termVal k hsupp]
    simp [replicateClockModel]
  · simp [replicateClockModel]

/-- `replicateClockModel` and `replicateScenario` have identical Lagrangian upper bounds. -/
theorem lagrangianBound_replicateClockModel_eq (lam : Fin (n * N) → ℝ) :
    lagrangianBound (replicateClockModel n init loads rest rew omega termVal) lam =
      lagrangianBound
        (replicateScenario n (FleetScenario.ofClockModel init loads rest rew omega termVal))
        lam := by
  rw [lagrangianBound_def, lagrangianBound_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ le_antisymm ?_ ?_ <;>
    (rw [subproblemOptimalValue_def, Finset.sup'_le_iff]; intro a ha)
  · have hfeas := (isFeasibleResourcePlan_replicateClockModel_iff
      n init loads rest rew omega termVal k a).1 ((mem_feasibleResourcePlans_iff _ k a).1 ha)
    rw [dualResourcePlanValue_eq_sub_sum,
      resourcePlanReward_replicateClockModel_eq n init loads rest rew omega termVal k
        (fun _ ht ↦ eq_false_of_isFeasibleResourcePlan_replicateScenario hfeas ht),
      ← dualResourcePlanValue_eq_sub_sum]
    exact dualResourcePlanValue_le_subproblemOptimalValue hfeas lam
  · have hfeas := (mem_feasibleResourcePlans_iff _ k a).1 ha
    rw [dualResourcePlanValue_eq_sub_sum,
      ← resourcePlanReward_replicateClockModel_eq n init loads rest rew omega termVal k
        (fun _ ht ↦ eq_false_of_isFeasibleResourcePlan_replicateScenario hfeas ht),
      ← dualResourcePlanValue_eq_sub_sum]
    exact dualResourcePlanValue_le_subproblemOptimalValue
      ((isFeasibleResourcePlan_replicateClockModel_iff
        n init loads rest rew omega termVal k a).2 hfeas) lam

/-- `replicateClockModel` and `replicateScenario` have identical optimal joint values. -/
theorem optimalJointValue_replicateClockModel_eq :
    optimalJointValue (replicateClockModel n init loads rest rew omega termVal) =
      optimalJointValue
        (replicateScenario n (FleetScenario.ofClockModel init loads rest rew omega termVal)) := by
  have hval : ∀ π, IsFeasibleJointPlan
      (replicateScenario n (FleetScenario.ofClockModel init loads rest rew omega termVal)) π →
      jointPlanValue (replicateClockModel n init loads rest rew omega termVal) π =
        jointPlanValue
          (replicateScenario n (FleetScenario.ofClockModel init loads rest rew omega termVal))
          π := fun π hπ ↦ by
    rw [jointPlanValue_def, jointPlanValue_def]
    exact Finset.sum_congr rfl fun k _ ↦
      resourcePlanReward_replicateClockModel_eq n init loads rest rew omega termVal k
        (fun _ ht ↦ eq_false_of_isFeasibleResourcePlan_replicateScenario
          ((isFeasibleJointPlan_iff _ π).1 hπ k) ht)
  apply le_antisymm <;> (rw [optimalJointValue_def, Finset.sup'_le_iff]; intro π hπ)
  · have hfeas : IsFeasibleJointPlan
        (replicateScenario n (FleetScenario.ofClockModel init loads rest rew omega termVal)) π :=
      (isFeasibleJointPlan_iff _ π).2 fun k ↦ (isFeasibleResourcePlan_replicateClockModel_iff
        n init loads rest rew omega termVal k _).1
          ((isFeasibleJointPlan_iff _ π).1 ((mem_feasibleJointPlans_iff _ π).1 hπ) k)
    rw [hval π hfeas]
    exact jointPlanValue_le_optimalJointValue hfeas
  · have hfeas := (mem_feasibleJointPlans_iff _ π).1 hπ
    rw [← hval π hfeas]
    exact jointPlanValue_le_optimalJointValue ((isFeasibleJointPlan_iff _ π).2 fun k ↦
      (isFeasibleResourcePlan_replicateClockModel_iff n init loads rest rew omega termVal k _).2
        ((isFeasibleJointPlan_iff _ π).1 hfeas k))

end ClockModelReplication

end Replication

end Papers.arxiv_2607_16891

end
