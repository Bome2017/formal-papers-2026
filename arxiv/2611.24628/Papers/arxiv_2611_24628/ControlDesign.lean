module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ujjwal Pratap and Christian A. Hans, "Capacity-Aware Redistribution Control for Mitigation of
Cascading Failures in Networks", arXiv:2611.24628 (v1), https://arxiv.org/abs/2611.24628.
Original paper copyright (c) 2026 Ujjwal Pratap and Christian A. Hans, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2611_24628.LoadBalance
public import Papers.arxiv_2611_24628.Containment
import Mathlib.Topology.Order.Compact

/-!
# Optimization-Based Redistribution Control and Failure-Free Invariance

This module formalizes the two-stage linear programming control design of Section 4, the
failure-free invariance characterization (Proposition 3), and the directed-network counterexample
(Remark 3).

## Main declarations

- `CascadingFailure.StageOneFeasible`, `CascadingFailure.IsStageOneOptimal`,
  `CascadingFailure.exists_stageOneFeasible_iff`, `CascadingFailure.exists_stageOneOptimal`,
  `CascadingFailure.IsStageOneOptimal.sum_shed_eq`,
  `CascadingFailure.stageOne_optimal_val_eq_zero_iff`,
  `CascadingFailure.stageOne_optimal_val_pos_iff`: Problem 1 (minimum-shedding redistribution),
  feasibility characterization, existence of optimizers, optimal value `maxCutDeficiency`, and
  lossless characterization.
- `CascadingFailure.StageTwoFeasible`, `CascadingFailure.IsStageTwoOptimal`,
  `CascadingFailure.StageOneFeasible.stageTwoFeasible`,
  `CascadingFailure.StageTwoFeasible.stageOneFeasible`,
  `CascadingFailure.IsStageTwoOptimal.eta_le_one`,
  `CascadingFailure.IsStageTwoOptimal.shed_bounds`,
  `CascadingFailure.exists_stageTwoOptimal`: Problem 2 (utilization-balanced redistribution),
  feasibility from Stage 1, existence via compactness, `η⋆ ≤ 1`, and unserved-load bounds.
- `CascadingFailure.survivingBlock`, `CascadingFailure.failure_free_invariance_iff`,
  `CascadingFailure.surviving_intermediateLoad_eq_mulVec`,
  `CascadingFailure.stageOneFeasible_of_survivingBlock_mulVec_eq`,
  `CascadingFailure.no_additional_failures_after_stageTwo`,
  `CascadingFailure.uniform_cap_doublyStochastic_mulVec_eq`: surviving-node transfer block,
  failure-free invariance (Proposition 3), and permanent cascade containment after Stage 2.
- `CascadingFailure.directedCounterAdj`, `CascadingFailure.directedCounterexample`: two-node
  directed network violating `Bᵀ *ᵥ cS = cS` and overflowing in one nominal step (Remark 3).

## Source correspondence

Formalizes Section 4 (`sections/control_design.tex`, `arXiv:2611.24628v1`):
- Problem 1 (`\label{prob:stage-one}`, `\label{eq:stage-one}`–`\label{eq:stage-one-positive}`):
  `StageOneFeasible`, `IsStageOneOptimal`, `exists_stageOneFeasible_iff`,
  `not_stageOneFeasible_of_exists_lt`, `exists_stageOneOptimal`, `IsStageOneOptimal.sum_shed_eq`,
  `stageOne_optimal_val_eq_zero_iff`, `stageOne_optimal_val_pos_iff`.
- Problem 2 (`\label{prob:stage-two}`, `\label{eq:stage-two}`–`\label{eq:stage-two-positive}`,
  `\label{eq:sigma-opt}`): `StageTwoFeasible`, `IsStageTwoOptimal`,
  `StageOneFeasible.stageTwoFeasible`, `StageTwoFeasible.stageOneFeasible`,
  `IsStageTwoOptimal.eta_le_one`, `IsStageTwoOptimal.shed_bounds`, `exists_stageTwoOptimal`.
- Proposition 3 (`\label{cor:failure-free-invariance}`): `survivingBlock`,
  `failure_free_invariance_iff`, `surviving_intermediateLoad_eq_mulVec`,
  `stageOneFeasible_of_survivingBlock_mulVec_eq`, `no_additional_failures_after_stageTwo`,
  `uniform_cap_doublyStochastic_mulVec_eq`.
- Remark 3 (`\label{rem:directed}`): `directedCounterAdj`, `directedCounterexample`.

## Formalization notes

None.
-/

@[expose] public section

namespace CascadingFailure

open Finset Matrix

/-! ### Stage 1: Minimum-shedding redistribution (Problem 1) -/

section StageOne

variable {V : Type*} [DecidableEq V]

/-- Feasibility predicate for the minimum-shedding problem (Stage 1): `(q, s)` is an admissible
failed-load redistribution keeping every surviving node `j ∈ S` within capacity `c j`. -/
def StageOneFeasible (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (q : V → V → ℝ) (s : V → ℝ) : Prop :=
  IsAdmissibleRedistribution adj S F xhat x c q s

theorem stageOneFeasible_def (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (q : V → V → ℝ) (s : V → ℝ) :
    StageOneFeasible adj S F xhat x c q s ↔
      IsAdmissibleRedistribution adj S F xhat x c q s :=
  Iff.rfl

theorem stageOneFeasible_iff (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (q : V → V → ℝ) (s : V → ℝ) :
    StageOneFeasible adj S F xhat x c q s ↔
      (∀ i j, 0 ≤ q i j) ∧ (∀ i, 0 ≤ s i) ∧
        (∀ i ∈ F, ∑ j ∈ activeReceivers adj S i, q i j + s i = x i) ∧
        (∀ j ∈ S, stateUpdate xhat adj S F q j ≤ c j) :=
  isAdmissibleRedistribution_iff adj S F xhat x c q s

theorem StageOneFeasible.isAdmissibleRedistribution {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : StageOneFeasible adj S F xhat x c q s) :
    IsAdmissibleRedistribution adj S F xhat x c q s :=
  h

theorem StageOneFeasible.failedLoadBalanced {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : StageOneFeasible adj S F xhat x c q s) :
    IsFailedLoadBalanced adj S F x q s :=
  h.1

theorem StageOneFeasible.q_nonneg {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : StageOneFeasible adj S F xhat x c q s) :
    ∀ i j, 0 ≤ q i j :=
  h.1.q_nonneg

theorem StageOneFeasible.s_nonneg {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : StageOneFeasible adj S F xhat x c q s) :
    ∀ i, 0 ≤ s i :=
  h.1.s_nonneg

theorem StageOneFeasible.balance {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : StageOneFeasible adj S F xhat x c q s) {i : V} (hi : i ∈ F) :
    ∑ j ∈ activeReceivers adj S i, q i j + s i = x i :=
  h.1.balance hi

theorem StageOneFeasible.le_cap {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : StageOneFeasible adj S F xhat x c q s) {j : V} (hj : j ∈ S) :
    stateUpdate xhat adj S F q j ≤ c j :=
  h.2 j hj

/-- Optimality predicate for the minimum-shedding problem (Stage 1): `(q, s)` is Stage 1
feasible and minimizes `∑ i ∈ F, s i` among all Stage 1 feasible pairs. -/
def IsStageOneOptimal (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (q : V → V → ℝ) (s : V → ℝ) : Prop :=
  StageOneFeasible adj S F xhat x c q s ∧
    ∀ q' s', StageOneFeasible adj S F xhat x c q' s' → ∑ i ∈ F, s i ≤ ∑ i ∈ F, s' i

theorem isStageOneOptimal_def (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (q : V → V → ℝ) (s : V → ℝ) :
    IsStageOneOptimal adj S F xhat x c q s ↔
      StageOneFeasible adj S F xhat x c q s ∧
        ∀ q' s', StageOneFeasible adj S F xhat x c q' s' →
          ∑ i ∈ F, s i ≤ ∑ i ∈ F, s' i :=
  Iff.rfl

theorem isStageOneOptimal_iff (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (q : V → V → ℝ) (s : V → ℝ) :
    IsStageOneOptimal adj S F xhat x c q s ↔
      StageOneFeasible adj S F xhat x c q s ∧
        ∀ q' s', StageOneFeasible adj S F xhat x c q' s' →
          ∑ i ∈ F, s i ≤ ∑ i ∈ F, s' i :=
  Iff.rfl

theorem IsStageOneOptimal.feasible {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : IsStageOneOptimal adj S F xhat x c q s) :
    StageOneFeasible adj S F xhat x c q s :=
  h.1

theorem IsStageOneOptimal.le_of_feasible {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : IsStageOneOptimal adj S F xhat x c q s) {q' : V → V → ℝ} {s' : V → ℝ}
    (h' : StageOneFeasible adj S F xhat x c q' s') :
    ∑ i ∈ F, s i ≤ ∑ i ∈ F, s' i :=
  h.2 q' s' h'

/-- If any surviving node `j ∈ S` already exceeds its capacity before redistribution
(`c j < xhat j`), then Stage 1 is infeasible. -/
theorem not_stageOneFeasible_of_exists_lt {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} (q : V → V → ℝ) (s : V → ℝ)
    (hex : ∃ j ∈ S, c j < xhat j) :
    ¬ StageOneFeasible adj S F xhat x c q s := by
  intro h
  rcases hex with ⟨j, hjS, hlt⟩
  have hcap := h.le_cap hjS
  rw [stateUpdate_apply_mem _ _ _ _ _ hjS] at hcap
  have hsum : 0 ≤ ∑ i ∈ receiverSources adj F j, q i j :=
    Finset.sum_nonneg fun i _ ↦ h.q_nonneg i j
  linarith

/-- Stage 1 is feasible if and only if every surviving node satisfies `xhat j ≤ c j`
(assuming `∀ i ∈ F, 0 ≤ x i`). -/
theorem exists_stageOneFeasible_iff {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} (hx : ∀ i ∈ F, 0 ≤ x i) :
    (∃ q s, StageOneFeasible adj S F xhat x c q s) ↔ ∀ j ∈ S, xhat j ≤ c j := by
  constructor
  · rintro ⟨q, s, h⟩ j hjS
    by_contra hlt
    exact not_stageOneFeasible_of_exists_lt q s ⟨j, hjS, lt_of_not_ge hlt⟩ h
  · intro hxhat
    refine ⟨0, fun i ↦ if i ∈ F then x i else 0, ?_⟩
    rw [stageOneFeasible_iff]
    refine ⟨fun _ _ ↦ le_refl 0, fun i ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · split_ifs with hi
      · exact hx i hi
      · exact le_refl 0
    · simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, hi, ↓reduceIte]
    · rw [stateUpdate_apply_mem _ _ _ _ _ hj]
      simpa using hxhat j hj

/-- Existence of a Stage 1 optimizer under `Disjoint S F`, `∀ i ∈ F, 0 ≤ x i`, and
`∀ j ∈ S, xhat j ≤ c j`. -/
theorem exists_stageOneOptimal {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} (hDisj : Disjoint S F) (hx : ∀ i ∈ F, 0 ≤ x i)
    (hxhat : ∀ j ∈ S, xhat j ≤ c j) :
    ∃ q s, IsStageOneOptimal adj S F xhat x c q s := by
  obtain ⟨q, s, hadm, hs, _, _⟩ :=
    exists_admissibleRedistribution_sum_eq_maxCutDeficiency (adj := adj) hDisj hx hxhat
  refine ⟨q, s, hadm, fun q' s' h' ↦ ?_⟩
  rw [hs]
  exact maxCutDeficiency_le_sum_shed h'.isAdmissibleRedistribution

/-- The optimal objective value of Stage 1 equals `maxCutDeficiency adj S F x (residualCap c xhat)`.
-/
theorem IsStageOneOptimal.sum_shed_eq {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (hopt : IsStageOneOptimal adj S F xhat x c q s)
    (hDisj : Disjoint S F) (hx : ∀ i ∈ F, 0 ≤ x i) (hxhat : ∀ j ∈ S, xhat j ≤ c j) :
    ∑ i ∈ F, s i = maxCutDeficiency adj S F x (residualCap c xhat) := by
  obtain ⟨q', s', hadm', hs', _, _⟩ :=
    exists_admissibleRedistribution_sum_eq_maxCutDeficiency (adj := adj) hDisj hx hxhat
  have hle : ∑ i ∈ F, s i ≤ maxCutDeficiency adj S F x (residualCap c xhat) := by
    rw [← hs']
    exact hopt.le_of_feasible hadm'
  exact le_antisymm hle (maxCutDeficiency_le_sum_shed hopt.feasible.isAdmissibleRedistribution)

/-- Stage 1 optimal value is zero iff a lossless redistribution exists. -/
theorem stageOne_optimal_val_eq_zero_iff {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (hopt : IsStageOneOptimal adj S F xhat x c q s)
    (hDisj : Disjoint S F) (hx : ∀ i ∈ F, 0 ≤ x i) (hxhat : ∀ j ∈ S, xhat j ≤ c j) :
    ∑ i ∈ F, s i = 0 ↔ ∃ q', IsLosslessRedistribution adj S F xhat x c q' := by
  rw [hopt.sum_shed_eq hDisj hx hxhat, maxCutDeficiency_eq_zero_iff,
    ← exists_losslessRedistribution_iff hDisj hx hxhat]

/-- Stage 1 optimal value is strictly positive iff no lossless redistribution exists. -/
theorem stageOne_optimal_val_pos_iff {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (hopt : IsStageOneOptimal adj S F xhat x c q s)
    (hDisj : Disjoint S F) (hx : ∀ i ∈ F, 0 ≤ x i) (hxhat : ∀ j ∈ S, xhat j ≤ c j) :
    0 < ∑ i ∈ F, s i ↔ ¬ ∃ q', IsLosslessRedistribution adj S F xhat x c q' := by
  have hnonneg : 0 ≤ ∑ i ∈ F, s i := Finset.sum_nonneg fun i _ ↦ hopt.feasible.s_nonneg i
  rw [← stageOne_optimal_val_eq_zero_iff hopt hDisj hx hxhat]
  exact ⟨fun hpos hzero ↦ hpos.ne' hzero, fun hne ↦ lt_of_le_of_ne hnonneg (Ne.symm hne)⟩

end StageOne

/-! ### Stage 2: Utilization-balanced redistribution (Problem 2) -/

section StageTwo

variable {V : Type*} [DecidableEq V]

/-- Feasibility predicate for the utilization-balancing problem (Stage 2): `(q, s, η)` satisfies
failed-load balance, bounds every surviving node's updated load by `η * c j`, keeps total
unserved load at most `σStar + δ`, and satisfies `0 ≤ η`. -/
def StageTwoFeasible (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (σStar δ : ℝ) (q : V → V → ℝ) (s : V → ℝ) (η : ℝ) :
    Prop :=
  IsFailedLoadBalanced adj S F x q s ∧
    (∀ j ∈ S, stateUpdate xhat adj S F q j ≤ η * c j) ∧
    ∑ i ∈ F, s i ≤ σStar + δ ∧
    0 ≤ η

theorem stageTwoFeasible_def (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (σStar δ : ℝ) (q : V → V → ℝ) (s : V → ℝ) (η : ℝ) :
    StageTwoFeasible adj S F xhat x c σStar δ q s η ↔
      IsFailedLoadBalanced adj S F x q s ∧
        (∀ j ∈ S, stateUpdate xhat adj S F q j ≤ η * c j) ∧
        ∑ i ∈ F, s i ≤ σStar + δ ∧
        0 ≤ η :=
  Iff.rfl

theorem stageTwoFeasible_iff (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (σStar δ : ℝ) (q : V → V → ℝ) (s : V → ℝ) (η : ℝ) :
    StageTwoFeasible adj S F xhat x c σStar δ q s η ↔
      (∀ i j, 0 ≤ q i j) ∧ (∀ i, 0 ≤ s i) ∧
        (∀ i ∈ F, ∑ j ∈ activeReceivers adj S i, q i j + s i = x i) ∧
        (∀ j ∈ S, stateUpdate xhat adj S F q j ≤ η * c j) ∧
        ∑ i ∈ F, s i ≤ σStar + δ ∧
        0 ≤ η := by
  simp only [StageTwoFeasible, isFailedLoadBalanced_def, and_assoc]

theorem StageTwoFeasible.failedLoadBalanced {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {σStar δ : ℝ}
    {q : V → V → ℝ} {s : V → ℝ} {η : ℝ}
    (h : StageTwoFeasible adj S F xhat x c σStar δ q s η) :
    IsFailedLoadBalanced adj S F x q s :=
  h.1

theorem StageTwoFeasible.q_nonneg {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {σStar δ : ℝ} {q : V → V → ℝ} {s : V → ℝ} {η : ℝ}
    (h : StageTwoFeasible adj S F xhat x c σStar δ q s η) :
    ∀ i j, 0 ≤ q i j :=
  h.1.q_nonneg

theorem StageTwoFeasible.s_nonneg {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {σStar δ : ℝ} {q : V → V → ℝ} {s : V → ℝ} {η : ℝ}
    (h : StageTwoFeasible adj S F xhat x c σStar δ q s η) :
    ∀ i, 0 ≤ s i :=
  h.1.s_nonneg

theorem StageTwoFeasible.balance {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {σStar δ : ℝ} {q : V → V → ℝ} {s : V → ℝ} {η : ℝ}
    (h : StageTwoFeasible adj S F xhat x c σStar δ q s η) {i : V} (hi : i ∈ F) :
    ∑ j ∈ activeReceivers adj S i, q i j + s i = x i :=
  h.1.balance hi

theorem StageTwoFeasible.le_util {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {σStar δ : ℝ} {q : V → V → ℝ} {s : V → ℝ} {η : ℝ}
    (h : StageTwoFeasible adj S F xhat x c σStar δ q s η) {j : V} (hj : j ∈ S) :
    stateUpdate xhat adj S F q j ≤ η * c j :=
  h.2.1 j hj

theorem StageTwoFeasible.sum_shed_le {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {σStar δ : ℝ} {q : V → V → ℝ} {s : V → ℝ} {η : ℝ}
    (h : StageTwoFeasible adj S F xhat x c σStar δ q s η) :
    ∑ i ∈ F, s i ≤ σStar + δ :=
  h.2.2.1

theorem StageTwoFeasible.eta_nonneg {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {σStar δ : ℝ} {q : V → V → ℝ} {s : V → ℝ} {η : ℝ}
    (h : StageTwoFeasible adj S F xhat x c σStar δ q s η) :
    0 ≤ η :=
  h.2.2.2

/-- Optimality predicate for the utilization-balancing problem (Stage 2): `(q, s, η)` is Stage 2
feasible and minimizes `η` among all Stage 2 feasible triples. -/
def IsStageTwoOptimal (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (σStar δ : ℝ) (q : V → V → ℝ) (s : V → ℝ) (η : ℝ) :
    Prop :=
  StageTwoFeasible adj S F xhat x c σStar δ q s η ∧
    ∀ q' s' η', StageTwoFeasible adj S F xhat x c σStar δ q' s' η' → η ≤ η'

theorem isStageTwoOptimal_def (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (σStar δ : ℝ) (q : V → V → ℝ) (s : V → ℝ) (η : ℝ) :
    IsStageTwoOptimal adj S F xhat x c σStar δ q s η ↔
      StageTwoFeasible adj S F xhat x c σStar δ q s η ∧
        ∀ q' s' η', StageTwoFeasible adj S F xhat x c σStar δ q' s' η' → η ≤ η' :=
  Iff.rfl

theorem isStageTwoOptimal_iff (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (σStar δ : ℝ) (q : V → V → ℝ) (s : V → ℝ) (η : ℝ) :
    IsStageTwoOptimal adj S F xhat x c σStar δ q s η ↔
      StageTwoFeasible adj S F xhat x c σStar δ q s η ∧
        ∀ q' s' η', StageTwoFeasible adj S F xhat x c σStar δ q' s' η' → η ≤ η' :=
  Iff.rfl

theorem IsStageTwoOptimal.feasible {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {σStar δ : ℝ} {q : V → V → ℝ} {s : V → ℝ} {η : ℝ}
    (h : IsStageTwoOptimal adj S F xhat x c σStar δ q s η) :
    StageTwoFeasible adj S F xhat x c σStar δ q s η :=
  h.1

theorem IsStageTwoOptimal.le_of_feasible {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {σStar δ : ℝ}
    {q : V → V → ℝ} {s : V → ℝ} {η : ℝ}
    (h : IsStageTwoOptimal adj S F xhat x c σStar δ q s η)
    {q' : V → V → ℝ} {s' : V → ℝ} {η' : ℝ}
    (h' : StageTwoFeasible adj S F xhat x c σStar δ q' s' η') :
    η ≤ η' :=
  h.2 q' s' η' h'

/-- Any Stage 1 feasible point `(q, s)` with `∑ i ∈ F, s i ≤ σStar + δ` yields a Stage 2
feasible point `(q, s, 1)`. -/
theorem StageOneFeasible.stageTwoFeasible {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {σStar δ : ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : StageOneFeasible adj S F xhat x c q s) (hbound : ∑ i ∈ F, s i ≤ σStar + δ) :
    StageTwoFeasible adj S F xhat x c σStar δ q s 1 := by
  refine ⟨h.failedLoadBalanced, fun j hj ↦ ?_, hbound, zero_le_one⟩
  rw [one_mul]
  exact h.le_cap hj

/-- Any Stage 2 feasible point with `η ≤ 1` and nonnegative surviving capacities is Stage 1
feasible. -/
theorem StageTwoFeasible.stageOneFeasible {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {σStar δ : ℝ}
    {q : V → V → ℝ} {s : V → ℝ} {η : ℝ}
    (h : StageTwoFeasible adj S F xhat x c σStar δ q s η) (hη : η ≤ 1)
    (hc : ∀ j ∈ S, 0 ≤ c j) :
    StageOneFeasible adj S F xhat x c q s := by
  refine ⟨h.failedLoadBalanced, fun j hj ↦ ?_⟩
  calc
    stateUpdate xhat adj S F q j ≤ η * c j := h.le_util hj
    _ ≤ 1 * c j := mul_le_mul_of_nonneg_right hη (hc j hj)
    _ = c j := one_mul _

/-- Any Stage 2 optimizer with `σStar = maxCutDeficiency adj S F x (residualCap c xhat)` and
`0 ≤ δ` satisfies `η ≤ 1`. -/
theorem IsStageTwoOptimal.eta_le_one {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {δ : ℝ} {q : V → V → ℝ} {s : V → ℝ} {η : ℝ}
    (hopt : IsStageTwoOptimal adj S F xhat x c
      (maxCutDeficiency adj S F x (residualCap c xhat)) δ q s η)
    (hDisj : Disjoint S F) (hx : ∀ i ∈ F, 0 ≤ x i) (hxhat : ∀ j ∈ S, xhat j ≤ c j)
    (hδ : 0 ≤ δ) :
    η ≤ 1 := by
  obtain ⟨q1, s1, h1⟩ := exists_stageOneOptimal (adj := adj) hDisj hx hxhat
  have hs1 : ∑ i ∈ F, s1 i ≤ maxCutDeficiency adj S F x (residualCap c xhat) + δ := by
    rw [h1.sum_shed_eq hDisj hx hxhat]
    exact le_add_of_nonneg_right hδ
  exact hopt.le_of_feasible (h1.feasible.stageTwoFeasible hs1)

/-- Total unserved-load tolerance bounds for any Stage 2 optimizer:
`σStar ≤ ∑ i ∈ F, s i ≤ σStar + δ`. -/
theorem IsStageTwoOptimal.shed_bounds {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {δ : ℝ} {q : V → V → ℝ} {s : V → ℝ} {η : ℝ}
    (hopt : IsStageTwoOptimal adj S F xhat x c
      (maxCutDeficiency adj S F x (residualCap c xhat)) δ q s η)
    (hDisj : Disjoint S F) (hx : ∀ i ∈ F, 0 ≤ x i) (hxhat : ∀ j ∈ S, xhat j ≤ c j)
    (hc : ∀ j ∈ S, 0 ≤ c j) (hδ : 0 ≤ δ) :
    maxCutDeficiency adj S F x (residualCap c xhat) ≤ ∑ i ∈ F, s i ∧
      ∑ i ∈ F, s i ≤ maxCutDeficiency adj S F x (residualCap c xhat) + δ := by
  have hη : η ≤ 1 := hopt.eta_le_one hDisj hx hxhat hδ
  have h1 : StageOneFeasible adj S F xhat x c q s := hopt.feasible.stageOneFeasible hη hc
  exact ⟨maxCutDeficiency_le_sum_shed h1.isAdmissibleRedistribution, hopt.feasible.sum_shed_le⟩

private lemma sum_activeReceivers_lift {adj : V → V → Prop} [DecidableRel adj]
    (S F : Finset V) (q_sub : ↥F × ↥S → ℝ) {i : V} (hi : i ∈ F) :
    ∑ j ∈ activeReceivers adj S i,
        (if h : i ∈ F ∧ j ∈ S ∧ adj i j then q_sub (⟨i, h.1⟩, ⟨j, h.2.1⟩) else 0) =
      ∑ j : ↥S, if adj i j.1 then q_sub (⟨i, hi⟩, j) else 0 := by
  rw [activeReceivers_def, Finset.sum_filter]
  have h1 :
      ∑ j ∈ S,
          (if adj i j then
            (if h : i ∈ F ∧ j ∈ S ∧ adj i j then
              q_sub (⟨i, h.1⟩, ⟨j, h.2.1⟩) else 0)
          else 0) =
        ∑ j : ↥S,
          (if adj i j.1 then
            (if h : i ∈ F ∧ j.1 ∈ S ∧ adj i j.1 then
              q_sub (⟨i, h.1⟩, ⟨j.1, h.2.1⟩) else 0)
          else 0) :=
    (Finset.sum_coe_sort S _).symm
  rw [h1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : adj i j.1
  · simp only [hi, j.2, hadj, and_self, ↓reduceDIte, ↓reduceIte]
  · simp only [hadj, ↓reduceIte]

private lemma sum_receiverSources_lift {adj : V → V → Prop} [DecidableRel adj]
    (S F : Finset V) (q_sub : ↥F × ↥S → ℝ) {j : V} (hj : j ∈ S) :
    ∑ i ∈ receiverSources adj F j,
        (if h : i ∈ F ∧ j ∈ S ∧ adj i j then q_sub (⟨i, h.1⟩, ⟨j, h.2.1⟩) else 0) =
      ∑ i : ↥F, if adj i.1 j then q_sub (i, ⟨j, hj⟩) else 0 := by
  rw [receiverSources_def, Finset.sum_filter]
  have h1 :
      ∑ i ∈ F,
          (if adj i j then
            (if h : i ∈ F ∧ j ∈ S ∧ adj i j then
              q_sub (⟨i, h.1⟩, ⟨j, h.2.1⟩) else 0)
          else 0) =
        ∑ i : ↥F,
          (if adj i.1 j then
            (if h : i.1 ∈ F ∧ j ∈ S ∧ adj i.1 j then
              q_sub (⟨i.1, h.1⟩, ⟨j, h.2.1⟩) else 0)
          else 0) :=
    (Finset.sum_coe_sort F _).symm
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hadj : adj i.1 j
  · simp only [i.2, hj, hadj, and_self, ↓reduceDIte, ↓reduceIte]
  · simp only [hadj, ↓reduceIte]

omit [DecidableEq V] in
private lemma sum_activeReceivers_restrict {adj : V → V → Prop} [DecidableRel adj]
    (S : Finset V) (q : V → V → ℝ) (i : V) :
    ∑ j : ↥S, (if adj i j.1 then q i j.1 else 0) =
      ∑ j ∈ activeReceivers adj S i, q i j := by
  rw [Finset.sum_coe_sort S (fun j ↦ if adj i j then q i j else 0),
    activeReceivers_def, Finset.sum_filter]

omit [DecidableEq V] in
private lemma sum_receiverSources_restrict {adj : V → V → Prop} [DecidableRel adj]
    (F : Finset V) (q : V → V → ℝ) (j : V) :
    ∑ i : ↥F, (if adj i.1 j then q i.1 j else 0) =
      ∑ i ∈ receiverSources adj F j, q i j := by
  rw [Finset.sum_coe_sort F (fun i ↦ if adj i j then q i j else 0),
    receiverSources_def, Finset.sum_filter]

/-- Existence of a Stage 2 optimizer under `Disjoint S F`, `∀ i ∈ F, 0 ≤ x i`,
`∀ j ∈ S, xhat j ≤ c j`, and `0 ≤ δ`, proved via compactness on the bounded box
`0 ≤ q i j ≤ x i` (`F ×ˢ S`), `0 ≤ s i ≤ x i` (`F`), `0 ≤ η ≤ 1`. -/
theorem exists_stageTwoOptimal {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {δ : ℝ}
    (hDisj : Disjoint S F) (hx : ∀ i ∈ F, 0 ≤ x i) (hxhat : ∀ j ∈ S, xhat j ≤ c j)
    (hδ : 0 ≤ δ) :
    ∃ q s η,
      IsStageTwoOptimal adj S F xhat x c
        (maxCutDeficiency adj S F x (residualCap c xhat)) δ q s η := by
  let σStar : ℝ := maxCutDeficiency adj S F x (residualCap c xhat)
  let B : Set ((↥F × ↥S → ℝ) × (↥F → ℝ) × ℝ) :=
    Set.Icc (0, 0, (0 : ℝ)) (fun u ↦ x u.1.1, fun u ↦ x u.1, 1)
  let K : Set ((↥F × ↥S → ℝ) × (↥F → ℝ) × ℝ) :=
    B ∩
      (⋂ i : ↥F,
        {p | (∑ j : ↥S, if adj i.1 j.1 then p.1 (i, j) else 0) + p.2.1 i = x i.1}) ∩
      (⋂ j : ↥S,
        {p | xhat j.1 + (∑ i : ↥F, if adj i.1 j.1 then p.1 (i, j) else 0) ≤
          p.2.2 * c j.1}) ∩
      {p | (∑ i : ↥F, p.2.1 i) ≤ σStar + δ}
  have hB : IsCompact B := isCompact_Icc
  have hC1 :
      IsClosed (⋂ i : ↥F,
        {p : (↥F × ↥S → ℝ) × (↥F → ℝ) × ℝ |
          (∑ j : ↥S, if adj i.1 j.1 then p.1 (i, j) else 0) + p.2.1 i = x i.1}) := by
    refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
    refine Continuous.add (continuous_finsetSum Finset.univ fun j _ ↦ ?_) ?_
    · by_cases hadj : adj i.1 j.1
      · simp only [hadj, ↓reduceIte]
        exact (continuous_apply (i, j)).comp continuous_fst
      · simp only [hadj, ↓reduceIte]
        exact continuous_const
    · exact (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hC2 :
      IsClosed (⋂ j : ↥S,
        {p : (↥F × ↥S → ℝ) × (↥F → ℝ) × ℝ |
          xhat j.1 + (∑ i : ↥F, if adj i.1 j.1 then p.1 (i, j) else 0) ≤ p.2.2 * c j.1}) := by
    refine isClosed_iInter fun j ↦ isClosed_le ?_ ?_
    · refine continuous_const.add (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
      by_cases hadj : adj i.1 j.1
      · simp only [hadj, ↓reduceIte]
        exact (continuous_apply (i, j)).comp continuous_fst
      · simp only [hadj, ↓reduceIte]
        exact continuous_const
    · exact (continuous_snd.comp continuous_snd).mul continuous_const
  have hC3 :
      IsClosed
        {p : (↥F × ↥S → ℝ) × (↥F → ℝ) × ℝ |
          (∑ i : ↥F, p.2.1 i) ≤ σStar + δ} := by
    refine isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦ ?_) continuous_const
    exact (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hK_compact : IsCompact K := ((hB.inter_right hC1).inter_right hC2).inter_right hC3
  have h_mem_K : ∀ {q' : V → V → ℝ} {s' : V → ℝ} {η' : ℝ},
      StageTwoFeasible adj S F xhat x c σStar δ q' s' η' → η' ≤ 1 →
      ((fun u : ↥F × ↥S ↦ if adj u.1.1 u.2.1 then q' u.1.1 u.2.1 else 0),
        (fun u : ↥F ↦ s' u.1), η') ∈ K := by
    intro q' s' η' h2 hη1
    refine ⟨⟨⟨⟨⟨fun u ↦ ?_, fun u ↦ ?_, h2.eta_nonneg⟩,
        ⟨fun u ↦ ?_, fun u ↦ ?_, hη1⟩⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hadj : adj u.1.1 u.2.1
      · simp only [hadj, ↓reduceIte]
        exact h2.q_nonneg u.1.1 u.2.1
      · simp only [Pi.zero_apply, hadj, ↓reduceIte, le_refl]
    · exact h2.s_nonneg u.1
    · by_cases hadj : adj u.1.1 u.2.1
      · simp only [hadj, ↓reduceIte]
        have huN : u.2.1 ∈ activeReceivers adj S u.1.1 :=
          mem_activeReceivers.mpr ⟨u.2.2, hadj⟩
        have hle := Finset.single_le_sum (fun j _ ↦ h2.q_nonneg u.1.1 j) huN
        have hs0 := h2.s_nonneg u.1.1
        linarith [h2.balance u.1.2]
      · simp only [hadj, ↓reduceIte]
        exact hx u.1.1 u.1.2
    · have hsum0 : 0 ≤ ∑ j ∈ activeReceivers adj S u.1, q' u.1 j :=
        Finset.sum_nonneg fun j _ ↦ h2.q_nonneg u.1 j
      linarith [h2.balance u.2]
    · rw [Set.mem_iInter]
      intro i
      change (∑ j : ↥S, if adj i.1 j.1 then
          (if adj i.1 j.1 then q' i.1 j.1 else 0) else 0) + s' i.1 = x i.1
      have hsub :
          (∑ j : ↥S, if adj i.1 j.1 then
            (if adj i.1 j.1 then q' i.1 j.1 else 0) else 0) =
            ∑ j : ↥S, if adj i.1 j.1 then q' i.1 j.1 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hadj : adj i.1 j.1 <;> simp only [hadj, ↓reduceIte]
      rw [hsub, sum_activeReceivers_restrict S q' i.1]
      exact h2.balance i.2
    · rw [Set.mem_iInter]
      intro j
      change xhat j.1 + (∑ i : ↥F, if adj i.1 j.1 then
          (if adj i.1 j.1 then q' i.1 j.1 else 0) else 0) ≤ η' * c j.1
      have hsub :
          (∑ i : ↥F, if adj i.1 j.1 then
            (if adj i.1 j.1 then q' i.1 j.1 else 0) else 0) =
            ∑ i : ↥F, if adj i.1 j.1 then q' i.1 j.1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hadj : adj i.1 j.1 <;> simp only [hadj, ↓reduceIte]
      rw [hsub, sum_receiverSources_restrict F q' j.1,
        ← stateUpdate_apply_mem xhat adj S F q' j.2]
      exact h2.le_util j.2
    · change (∑ i : ↥F, s' i.1) ≤ σStar + δ
      rw [Finset.sum_coe_sort F s']
      exact h2.sum_shed_le
  obtain ⟨q0, s0, h1_opt⟩ := exists_stageOneOptimal (adj := adj) hDisj hx hxhat
  have hs0_bound : ∑ i ∈ F, s0 i ≤ σStar + δ := by
    rw [h1_opt.sum_shed_eq hDisj hx hxhat]
    exact le_add_of_nonneg_right hδ
  have h0_mem :
      ((fun u : ↥F × ↥S ↦ if adj u.1.1 u.2.1 then q0 u.1.1 u.2.1 else 0),
        (fun u : ↥F ↦ s0 u.1), (1 : ℝ)) ∈ K :=
    h_mem_K (h1_opt.feasible.stageTwoFeasible hs0_bound) le_rfl
  have hK_nonempty : K.Nonempty := ⟨_, h0_mem⟩
  have hcont : Continuous (fun p : (↥F × ↥S → ℝ) × (↥F → ℝ) × ℝ ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  obtain ⟨pStar, hpStar_mem, hpStar_min⟩ :=
    hK_compact.exists_isMinOn hK_nonempty hcont.continuousOn
  let q : V → V → ℝ :=
    fun i j ↦
      if h : i ∈ F ∧ j ∈ S ∧ adj i j then pStar.1 (⟨i, h.1⟩, ⟨j, h.2.1⟩) else 0
  let s : V → ℝ := fun i ↦ if h : i ∈ F then pStar.2.1 ⟨i, h⟩ else 0
  refine ⟨q, s, pStar.2.2, ?_, ?_⟩
  · rcases hpStar_mem with ⟨⟨⟨hpB, hp1⟩, hp2⟩, hp3⟩
    have hpB_lo := hpB.1
    refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩,
      fun j hj ↦ ?_, ?_, hpB_lo.2.2⟩
    · by_cases h : i ∈ F ∧ j ∈ S ∧ adj i j
      · simp only [q, h]
        exact hpB_lo.1 (⟨i, h.1⟩, ⟨j, h.2.1⟩)
      · simp only [q, h, ↓reduceDIte, le_refl]
    · by_cases h : i ∈ F
      · simp only [s, h, ↓reduceDIte]
        exact hpB_lo.2.1 ⟨i, h⟩
      · simp only [s, h, ↓reduceDIte, le_refl]
    · simp only [s, hi, ↓reduceDIte]
      rw [sum_activeReceivers_lift S F pStar.1 hi]
      exact Set.mem_iInter.mp hp1 ⟨i, hi⟩
    · rw [stateUpdate_apply_mem _ _ _ _ _ hj, sum_receiverSources_lift S F pStar.1 hj]
      exact Set.mem_iInter.mp hp2 ⟨j, hj⟩
    · have hsum_eq : ∑ i ∈ F, s i = ∑ i : ↥F, pStar.2.1 i := by
        rw [← Finset.sum_coe_sort F]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [s, i.2, ↓reduceDIte]
      rw [hsum_eq]
      exact hp3
  · intro q' s' η' h2'
    rcases le_or_gt η' 1 with hη1 | hη1
    · exact hpStar_min (h_mem_K h2' hη1)
    · have hle1 : pStar.2.2 ≤ 1 := hpStar_mem.1.1.1.2.2.2
      exact le_trans hle1 hη1.le

end StageTwo

/-! ### Proposition 3: Failure-free invariance -/

section FailureFreeInvariance

/-- Surviving-node principal submatrix `B = [P_{ij}]_{i,j ∈ S}` on `↥S`. -/
def survivingBlock {V : Type*} (P : Matrix V V ℝ) (S : Finset V) : Matrix ↥S ↥S ℝ :=
  P.submatrix Subtype.val Subtype.val

theorem survivingBlock_def {V : Type*} (P : Matrix V V ℝ) (S : Finset V) :
    survivingBlock P S = P.submatrix Subtype.val Subtype.val :=
  rfl

@[simp, grind =]
theorem survivingBlock_apply {V : Type*} (P : Matrix V V ℝ) (S : Finset V) (i j : ↥S) :
    survivingBlock P S i j = P i.1 j.1 :=
  rfl

theorem survivingBlock_transpose {V : Type*} (P : Matrix V V ℝ) (S : Finset V) :
    (survivingBlock P S)ᵀ = survivingBlock Pᵀ S :=
  rfl

/-- If `P` is row stochastic and isolates `Sᶜ`, then `survivingBlock P S` is row stochastic. -/
theorem survivingBlock_mem_rowStochastic_of_isIsolatedOff {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {S : Finset V} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (hiso : IsIsolatedOff P S) :
    survivingBlock P S ∈ Matrix.rowStochastic ℝ ↥S := by
  rw [Matrix.mem_rowStochastic_iff_sum] at hP ⊢
  refine ⟨fun i j ↦ hP.1 i.1 j.1, fun i ↦ ?_⟩
  simp only [survivingBlock_apply]
  rw [Finset.sum_coe_sort S (fun j ↦ P i.1 j),
    Finset.sum_subset (Finset.subset_univ S)]
  · exact hP.2 i.1
  · intro j _ hjS
    exact (isIsolatedOff_def P S).mp hiso |>.1 i.1 i.2 j hjS

/-- If `P` is row stochastic, `Disjoint S F`, and surviving rows of `P` vanish outside `S ∪ F`,
then `survivingBlock (topologyUpdate P S F) S` is row stochastic. -/
theorem survivingBlock_topologyUpdate_mem_rowStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {S F : Finset V} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (hdisj : Disjoint S F) (hzero : ∀ i ∈ S, ∀ j ∉ S ∪ F, P i j = 0) :
    survivingBlock (topologyUpdate P S F) S ∈ Matrix.rowStochastic ℝ ↥S :=
  survivingBlock_mem_rowStochastic_of_isIsolatedOff
    (topologyUpdate_mem_rowStochastic hP hdisj hzero)
    (isIsolatedOff_topologyUpdate P S F)

/-- If in addition `P` is symmetric (`Pᵀ = P`), then `survivingBlock (topologyUpdate P S F) S`
is doubly stochastic. -/
theorem survivingBlock_topologyUpdate_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} {S F : Finset V} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (hPsym : Pᵀ = P) (hdisj : Disjoint S F) (hzero : ∀ i ∈ S, ∀ j ∉ S ∪ F, P i j = 0) :
    survivingBlock (topologyUpdate P S F) S ∈ _root_.doublyStochastic ℝ ↥S := by
  rw [_root_.mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic]
  have hrow := survivingBlock_topologyUpdate_mem_rowStochastic hP hdisj hzero
  refine ⟨hrow, ?_⟩
  rw [← Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic, survivingBlock_transpose,
    topologyUpdate_transpose S F hPsym]
  exact hrow

/-- **Failure-free invariance**: for a row-stochastic matrix `B` and positive
capacities `cS > 0`, the nominal updates `x (h + 1) = Bᵀ *ᵥ x h` preserve `0 ≤ x h ≤ cS` for
every initial state within `[0, cS]` if and only if `Bᵀ *ᵥ cS = cS`. -/
theorem failure_free_invariance_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B ∈ Matrix.rowStochastic ℝ ι) {cS : ι → ℝ}
    (hcS : ∀ i, 0 < cS i) :
    (∀ x : ℕ → ι → ℝ, (∀ i, 0 ≤ x 0 i ∧ x 0 i ≤ cS i) →
      (∀ h, x (h + 1) = Bᵀ *ᵥ x h) → ∀ h i, 0 ≤ x h i ∧ x h i ≤ cS i) ↔
      Bᵀ *ᵥ cS = cS := by
  have hB_nonneg : ∀ i j, 0 ≤ B i j := (Matrix.mem_rowStochastic_iff_sum.mp hB).1
  constructor
  · intro hinv
    let x : ℕ → ι → ℝ := fun h ↦ Nat.rec cS (fun _ prev ↦ Bᵀ *ᵥ prev) h
    have hx0 : ∀ i, 0 ≤ x 0 i ∧ x 0 i ≤ cS i := fun i ↦ ⟨(hcS i).le, le_refl _⟩
    have hxstep : ∀ h, x (h + 1) = Bᵀ *ᵥ x h := fun _ ↦ rfl
    have h1 := hinv x hx0 hxstep 1
    have hle : ∀ i, (Bᵀ *ᵥ cS) i ≤ cS i := fun i ↦ (h1 i).2
    have hsum : ∑ i, (Bᵀ *ᵥ cS) i = ∑ i, cS i :=
      Matrix.sum_mulVec_of_mem_colStochastic
        (Matrix.transpose_mem_colStochastic_iff_mem_rowStochastic.mpr hB)
    have hdiff_sum : ∑ i, (cS i - (Bᵀ *ᵥ cS) i) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, sub_self]
    have hdiff_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hle i)).mp hdiff_sum
    ext i
    linarith [hdiff_zero i (Finset.mem_univ i)]
  · intro hBc x hx0 hxstep h
    induction h with
    | zero => exact hx0
    | succ h ih =>
      intro i
      rw [hxstep h, Matrix.mulVec_transpose]
      simp only [Matrix.vecMul, dotProduct]
      refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (ih j).1 (hB_nonneg j i), ?_⟩
      calc
        ∑ j, x h j * B j i ≤ ∑ j, cS j * B j i :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (ih j).2 (hB_nonneg j i)
        _ = (Bᵀ *ᵥ cS) i := by simp [Matrix.mulVec, dotProduct, mul_comm]
        _ = cS i := congrFun hBc i

/-- Restriction of `intermediateLoad P S F x` to `↥S` equals
`(survivingBlock (topologyUpdate P S F) S)ᵀ *ᵥ (fun i : ↥S ↦ x i.1)`. -/
theorem surviving_intermediateLoad_eq_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (S F : Finset V) (x : V → ℝ) (j : ↥S) :
    intermediateLoad P S F x j.1 =
      ((survivingBlock (topologyUpdate P S F) S)ᵀ *ᵥ (fun i : ↥S ↦ x i.1)) j := by
  rw [intermediateLoad_apply, Matrix.mulVec_transpose]
  simp only [Matrix.vecMul, dotProduct, survivingBlock_apply]
  rw [Finset.sum_coe_sort S (fun i ↦ x i * topologyUpdate P S F i j.1)]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · intro i _ hiS
    have hij : j.1 ≠ i := fun h ↦ hiS (h ▸ j.2)
    rw [topologyUpdate_apply_not_mem_offDiag P S F hiS hij, zero_mul]

/-- Under `Bᵀ *ᵥ cS = cS`, surviving states in `[0, c]` automatically yield `xhat j ≤ c j` on
`S`, making Stage 1 feasible. -/
theorem stageOneFeasible_of_survivingBlock_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] {P : Matrix V V ℝ}
    {S F : Finset V} {x c : V → ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V)
    (hBc : (survivingBlock (topologyUpdate P S F) S)ᵀ *ᵥ (fun i : ↥S ↦ c i.1) =
      fun i : ↥S ↦ c i.1)
    (hxS : ∀ j ∈ S, 0 ≤ x j ∧ x j ≤ c j) (hxF : ∀ i ∈ F, 0 ≤ x i) :
    ∃ q s, StageOneFeasible adj S F (intermediateLoad P S F x) x c q s := by
  rw [exists_stageOneFeasible_iff hxF]
  intro j hj
  have hP_nonneg : ∀ u v, 0 ≤ P u v := (Matrix.mem_rowStochastic_iff_sum.mp hP).1
  have hB_nonneg : ∀ u v : ↥S, 0 ≤ survivingBlock (topologyUpdate P S F) S u v :=
    fun u v ↦ topologyUpdate_nonneg S F hP_nonneg u.1 v.1
  let j' : ↥S := ⟨j, hj⟩
  change intermediateLoad P S F x j'.1 ≤ c j'.1
  rw [surviving_intermediateLoad_eq_mulVec P S F x j', Matrix.mulVec_transpose]
  simp only [Matrix.vecMul, dotProduct]
  calc
    ∑ i : ↥S, x i.1 * survivingBlock (topologyUpdate P S F) S i j'
        ≤ ∑ i : ↥S, c i.1 * survivingBlock (topologyUpdate P S F) S i j' :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hxS i.1 i.2).2 (hB_nonneg i j')
    _ = ((survivingBlock (topologyUpdate P S F) S)ᵀ *ᵥ (fun i : ↥S ↦ c i.1)) j' := by
      simp [Matrix.mulVec, dotProduct, mul_comm]
    _ = c j'.1 := congrFun hBc j'

/-- If `Bᵀ *ᵥ cS = cS`, then applying any Stage 2 feasible (or optimal) solution with `η ≤ 1`
produces zero additional failures (`newlyFailed S (y h) c = ∅`) under every subsequent nominal
update `y (h + 1) = nominalStep (topologyUpdate P S F) (y h)`. -/
theorem no_additional_failures_after_stageTwo {V : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] {P : Matrix V V ℝ} {S F : Finset V}
    {x c : V → ℝ} {σStar δ : ℝ} {q : V → V → ℝ} {s : V → ℝ} {η : ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) (hdisj : Disjoint S F)
    (hzero : ∀ i ∈ S, ∀ j ∉ S ∪ F, P i j = 0)
    (hxS : ∀ i ∈ S, 0 ≤ x i) (hcS : ∀ i ∈ S, 0 < c i)
    (hBc : (survivingBlock (topologyUpdate P S F) S)ᵀ *ᵥ (fun i : ↥S ↦ c i.1) =
      fun i : ↥S ↦ c i.1)
    (h2 : StageTwoFeasible adj S F (intermediateLoad P S F x) x c σStar δ q s η)
    (hη : η ≤ 1)
    (y : ℕ → V → ℝ)
    (hy0 : y 0 = stateUpdate (intermediateLoad P S F x) adj S F q)
    (hystep : ∀ h, y (h + 1) = nominalStep (topologyUpdate P S F) (y h)) :
    ∀ h, newlyFailed S (y h) c = ∅ := by
  let Pplus := topologyUpdate P S F
  let B := survivingBlock Pplus S
  have hB : B ∈ Matrix.rowStochastic ℝ ↥S :=
    survivingBlock_topologyUpdate_mem_rowStochastic hP hdisj hzero
  have hiso : IsIsolatedOff Pplus S := isIsolatedOff_topologyUpdate P S F
  have hP_nonneg : ∀ i j, 0 ≤ P i j := (Matrix.mem_rowStochastic_iff_sum.mp hP).1
  have hy_inactive : ∀ h, ∀ i ∉ S, y h i = 0 := by
    intro h
    induction h with
    | zero =>
      intro i hi
      rw [hy0, stateUpdate_apply_not_mem _ adj S F q hi]
    | succ h ih =>
      intro i hi
      rw [hystep h, nominalStep_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j ∈ S
      · rw [(isIsolatedOff_def (topologyUpdate P S F) S).mp hiso |>.1 j hj i hi, zero_mul]
      · rw [ih j hj, mul_zero]
  have hyS0 : ∀ i : ↥S, 0 ≤ y 0 i.1 ∧ y 0 i.1 ≤ c i.1 := by
    intro i
    rw [hy0, stateUpdate_apply_mem _ adj S F q i.2]
    refine ⟨?_, ?_⟩
    · have hxhat0 : 0 ≤ intermediateLoad P S F x i.1 := by
        rw [surviving_intermediateLoad_eq_mulVec P S F x i, Matrix.mulVec_transpose]
        simp only [Matrix.vecMul, dotProduct, survivingBlock_apply]
        exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hxS j.1 j.2) (topologyUpdate_nonneg S F hP_nonneg j.1 i.1)
      have hq0 : 0 ≤ ∑ j ∈ receiverSources adj F i.1, q j i.1 :=
        Finset.sum_nonneg fun j _ ↦ h2.q_nonneg j i.1
      exact add_nonneg hxhat0 hq0
    · have h1 := h2.stageOneFeasible hη fun j hj ↦ (hcS j hj).le
      have hcap := h1.le_cap i.2
      rwa [stateUpdate_apply_mem _ adj S F q i.2] at hcap
  have hyS_step :
      ∀ h, (fun i : ↥S ↦ y (h + 1) i.1) = Bᵀ *ᵥ (fun i : ↥S ↦ y h i.1) := by
    intro h
    ext i
    rw [hystep h, nominalStep_apply, Matrix.mulVec_transpose]
    simp only [Matrix.vecMul, dotProduct, B, survivingBlock_apply]
    rw [Finset.sum_coe_sort S (fun j ↦ y h j * Pplus j i.1),
      ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · intro j _ hjS
      rw [hy_inactive h j hjS, mul_zero]
  have hinv :=
    (failure_free_invariance_iff hB (fun i : ↥S ↦ hcS i.1 i.2)).mpr hBc
      (fun h i ↦ y h i.1) hyS0 hyS_step
  intro h
  rw [newlyFailed_eq_empty_iff]
  intro i hi
  exact (hinv h ⟨i, hi⟩).2

/-- Uniform capacities with a doubly stochastic matrix `B` always satisfy `Bᵀ *ᵥ cS = cS`. -/
theorem uniform_cap_doublyStochastic_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B ∈ _root_.doublyStochastic ℝ ι) (c₀ : ℝ) :
    Bᵀ *ᵥ (fun _ ↦ c₀) = fun _ ↦ c₀ := by
  have hBT : Bᵀ ∈ Matrix.rowStochastic ℝ ι :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr
      (_root_.mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hB).2
  have h1 : Bᵀ *ᵥ (1 : ι → ℝ) = 1 := (Matrix.mem_rowStochastic.mp hBT).2
  have hconst : (fun _ : ι ↦ c₀) = c₀ • (1 : ι → ℝ) := by
    ext i
    simp
  rw [hconst, Matrix.mulVec_smul, h1]

end FailureFreeInvariance

/-! ### Remark 3: Directed-network counterexample -/

section DirectedRemark

/-- Two-node directed adjacency matrix with a single directed edge `0 → 1`. -/
def directedCounterAdj : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- **Directed-network invariance counterexample**: on `directedCounterAdj` with `0 < ε ≤ 1` and
uniform capacities `c = 1`, `P(0) = initialTransfer directedCounterAdj ε` and
`B = survivingBlock P(0) univ` are row stochastic, yet `Bᵀ *ᵥ cS ≠ cS` and `x0 = c` violates
node `1`'s capacity in one nominal step. -/
theorem directedCounterexample {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let P0 := initialTransfer directedCounterAdj ε
    let S : Finset (Fin 2) := Finset.univ
    let B := survivingBlock P0 S
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let cS : ↥S → ℝ := fun i ↦ c i.1
    maxOutDegree directedCounterAdj = 1 ∧
      P0 ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      B ∈ Matrix.rowStochastic ℝ ↥S ∧
      Bᵀ *ᵥ cS ≠ cS ∧
      c 1 < nominalStep P0 c 1 ∧
      (1 : Fin 2) ∈ newlyFailed S (nominalStep P0 c) c := by
  intro P0 S B c cS
  have hA_nonneg : ∀ i j, 0 ≤ directedCounterAdj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [directedCounterAdj]
  have hmax : maxOutDegree directedCounterAdj = 1 := by
    rw [maxOutDegree_def]
    have h0 : ∑ j, directedCounterAdj 0 j = 1 := by
      simp [directedCounterAdj]
    have h1 : ∑ j, directedCounterAdj 1 j = 0 := by
      simp [directedCounterAdj]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      fin_cases i
      · exact h0.le
      · dsimp
        linarith [h1]
    · rw [← h0]
      exact Finset.le_sup' (fun i ↦ ∑ j, directedCounterAdj i j) (Finset.mem_univ 0)
  have hP0 : P0 ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    refine initialTransfer_mem_rowStochastic_of_le_inv_maxOutDegree hA_nonneg ?_ hε0.le ?_
    · rw [hmax]
      norm_num
    · rw [hmax, div_one]
      exact hε1
  have hB : B ∈ Matrix.rowStochastic ℝ ↥S :=
    survivingBlock_mem_rowStochastic_of_isIsolatedOff hP0 (isIsolatedOff_univ P0)
  have hnom1 : nominalStep P0 c 1 = 1 + ε := by
    dsimp only [P0]
    rw [nominalStep_apply, Fin.sum_univ_two,
      initialTransfer_apply_of_ne directedCounterAdj ε (by decide),
      initialTransfer_apply_same directedCounterAdj ε 1]
    simp only [directedCounterAdj, Matrix.of_apply, c, Fin.sum_univ_two]
    norm_num
    ring
  have hBc_ne : Bᵀ *ᵥ cS ≠ cS := by
    intro heq
    have h1 := congrFun heq ⟨1, Finset.mem_univ 1⟩
    have hcalc : (Bᵀ *ᵥ cS) ⟨1, Finset.mem_univ 1⟩ = 1 + ε := by
      rw [Matrix.mulVec_transpose]
      simp only [Matrix.vecMul, dotProduct, B, survivingBlock_apply, cS, c]
      rw [Finset.sum_coe_sort S (fun i ↦ 1 * P0 i 1), Fin.sum_univ_two]
      dsimp only [P0]
      rw [initialTransfer_apply_of_ne directedCounterAdj ε (by decide),
        initialTransfer_apply_same directedCounterAdj ε 1]
      simp only [directedCounterAdj, Matrix.of_apply, Fin.sum_univ_two]
      norm_num
      ring
    rw [hcalc] at h1
    have hc1 : cS ⟨1, Finset.mem_univ 1⟩ = 1 := rfl
    rw [hc1] at h1
    linarith
  have hlt : c 1 < nominalStep P0 c 1 := by
    rw [hnom1]
    have hc1 : c 1 = 1 := rfl
    rw [hc1]
    linarith
  refine ⟨hmax, hP0, hB, hBc_ne, hlt, ?_⟩
  rw [mem_newlyFailed]
  exact ⟨Finset.mem_univ 1, hlt⟩

end DirectedRemark

end CascadingFailure
