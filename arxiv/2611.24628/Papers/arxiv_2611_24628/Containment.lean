module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ujjwal Pratap and Christian A. Hans, "Capacity-Aware Redistribution Control for Mitigation of
Cascading Failures in Networks", arXiv:2611.24628 (v1), https://arxiv.org/abs/2611.24628.
Original paper copyright (c) 2026 Ujjwal Pratap and Christian A. Hans, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2611_24628.NetworkModel
import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Lossless Redistribution and Simultaneous Containment

This module formalizes residual capacities, receiver neighborhoods, admissible and lossless
failed-load redistributions, the cut-deficiency functional, the max-flow/min-cut characterization of
simultaneous containment (Theorem 1), the single-node specialization, and the shared-receiver
counterexample showing why aggregate residual capacity is insufficient.

## Main declarations

- `CascadingFailure.residualCap`: residual capacity `max (c j - xhat j) 0` after the topology
  update.
- `CascadingFailure.receiverUnion`: active receiver neighborhood `⋃_{i ∈ U} N_i` of a subset
  `U`.
- `CascadingFailure.IsAdmissibleRedistribution`, `CascadingFailure.IsLosslessRedistribution`:
  admissible failed-load redistributions within surviving node capacities, and lossless
  redistributions (`s = 0`).
- `CascadingFailure.cutDeficiency`, `CascadingFailure.maxCutDeficiency`: cut deficiency and minimum
  unavoidable unserved load `σ⋆`.
- `CascadingFailure.sum_shed_ge_cutDeficiency`, `CascadingFailure.maxCutDeficiency_le_sum_shed`,
  `CascadingFailure.exists_admissibleRedistribution_sum_eq_maxCutDeficiency`,
  `CascadingFailure.exists_losslessRedistribution_iff`,
  `CascadingFailure.isLeast_shed_sum_maxCutDeficiency`: weak duality, attainment via max-flow /
  min-cut on the auxiliary directed network, and the simultaneous-containment characterization.
- `CascadingFailure.exists_losslessRedistribution_singleton_iff`: single-node containment
  characterization.
- `CascadingFailure.sharedReceiver_aggregate_cap_iff`,
  `CascadingFailure.sharedReceiver_lossless_iff`,
  `CascadingFailure.sharedReceiver_equalRedist_lossless_iff`,
  `CascadingFailure.sharedReceiver_example`: four-node shared-receiver example comparing aggregate
  capacity, controlled lossless redistribution, and equal redistribution.

## Source correspondence

Formalizes the second half of Section 3 (`sections/analysis.tex`, `arXiv:2611.24628v1`):
- `\label{eq:residual-capacity}` (`residualCap`)
- `\label{eq:receiver-union}` (`receiverUnion`)
- `\label{thm:simultaneous-containment}` (`exists_losslessRedistribution_iff`,
  `isLeast_shed_sum_maxCutDeficiency`), `\label{eq:simultaneous-containment}`,
  `\label{eq:cut-deficiency}`
- `\label{ex:shared-receiver}` (`sharedReceiver_aggregate_cap_iff`,
  `sharedReceiver_lossless_iff`, `sharedReceiver_equalRedist_lossless_iff`,
  `sharedReceiver_example`)
- Single-node Remark (`exists_losslessRedistribution_singleton_iff`)

## Formalization notes

None.
-/

@[expose] public section

namespace CascadingFailure

open Finset

/-! ### Residual capacity and receiver union -/

section ResidualAndUnion

variable {V : Type*}

/-- Residual capacity `r_j = max (c_j - xhat_j) 0` of a node after the topology update. -/
def residualCap (c xhat : V → ℝ) (j : V) : ℝ :=
  max (c j - xhat j) 0

theorem residualCap_def (c xhat : V → ℝ) (j : V) :
    residualCap c xhat j = max (c j - xhat j) 0 :=
  rfl

@[simp]
theorem residualCap_nonneg (c xhat : V → ℝ) (j : V) :
    0 ≤ residualCap c xhat j :=
  le_max_right _ _

@[simp, grind =]
theorem residualCap_eq_sub {c xhat : V → ℝ} {j : V} (h : xhat j ≤ c j) :
    residualCap c xhat j = c j - xhat j :=
  max_eq_left (sub_nonneg.mpr h)

variable [DecidableEq V]

/-- Active receiver neighborhood `N(U) = ⋃_{i ∈ U} N_i` of a node subset `U`. -/
def receiverUnion (adj : V → V → Prop) [DecidableRel adj] (S U : Finset V) : Finset V :=
  U.biUnion (activeReceivers adj S)

theorem receiverUnion_def (adj : V → V → Prop) [DecidableRel adj] (S U : Finset V) :
    receiverUnion adj S U = U.biUnion (activeReceivers adj S) :=
  rfl

@[simp, grind =]
theorem mem_receiverUnion {adj : V → V → Prop} [DecidableRel adj] {S U : Finset V} {j : V} :
    j ∈ receiverUnion adj S U ↔ j ∈ S ∧ ∃ i ∈ U, adj i j := by
  simp only [receiverUnion, Finset.mem_biUnion, mem_activeReceivers]
  constructor
  · rintro ⟨i, hi, hjS, hadj⟩
    exact ⟨hjS, i, hi, hadj⟩
  · rintro ⟨hjS, i, hi, hadj⟩
    exact ⟨i, hi, hjS, hadj⟩

@[simp]
theorem receiverUnion_empty (adj : V → V → Prop) [DecidableRel adj] (S : Finset V) :
    receiverUnion adj S ∅ = ∅ := by
  simp [receiverUnion]

@[simp]
theorem receiverUnion_singleton (adj : V → V → Prop) [DecidableRel adj] (S : Finset V) (i : V) :
    receiverUnion adj S {i} = activeReceivers adj S i := by
  simp [receiverUnion]

theorem receiverUnion_subset (adj : V → V → Prop) [DecidableRel adj] (S U : Finset V) :
    receiverUnion adj S U ⊆ S := by
  intro j hj
  exact (mem_receiverUnion.mp hj).1

theorem receiverUnion_mono (adj : V → V → Prop) [DecidableRel adj] (S : Finset V)
    {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    receiverUnion adj S U₁ ⊆ receiverUnion adj S U₂ := by
  intro j hj
  rcases mem_receiverUnion.mp hj with ⟨hjS, i, hi, hadj⟩
  exact mem_receiverUnion.mpr ⟨hjS, i, h hi, hadj⟩

theorem activeReceivers_subset_receiverUnion (adj : V → V → Prop) [DecidableRel adj]
    (S : Finset V) {U : Finset V} {i : V} (hi : i ∈ U) :
    activeReceivers adj S i ⊆ receiverUnion adj S U := by
  intro j hj
  rcases mem_activeReceivers.mp hj with ⟨hjS, hadj⟩
  exact mem_receiverUnion.mpr ⟨hjS, i, hi, hadj⟩

end ResidualAndUnion

/-! ### Admissible and lossless redistributions -/

section RedistributionPredicates

variable {V : Type*} [DecidableEq V]

/-- An admissible failed-load redistribution `(q, s)` satisfies failed-load balance on `F` and
keeps every surviving node's updated load `stateUpdate xhat adj S F q j` within its capacity
`c j`. -/
def IsAdmissibleRedistribution (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (q : V → V → ℝ) (s : V → ℝ) : Prop :=
  IsFailedLoadBalanced adj S F x q s ∧ ∀ j ∈ S, stateUpdate xhat adj S F q j ≤ c j

theorem isAdmissibleRedistribution_def (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (q : V → V → ℝ) (s : V → ℝ) :
    IsAdmissibleRedistribution adj S F xhat x c q s ↔
      IsFailedLoadBalanced adj S F x q s ∧ ∀ j ∈ S, stateUpdate xhat adj S F q j ≤ c j :=
  Iff.rfl

theorem isAdmissibleRedistribution_iff (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (q : V → V → ℝ) (s : V → ℝ) :
    IsAdmissibleRedistribution adj S F xhat x c q s ↔
      (∀ i j, 0 ≤ q i j) ∧ (∀ i, 0 ≤ s i) ∧
        (∀ i ∈ F, ∑ j ∈ activeReceivers adj S i, q i j + s i = x i) ∧
        (∀ j ∈ S, stateUpdate xhat adj S F q j ≤ c j) := by
  simp [IsAdmissibleRedistribution, isFailedLoadBalanced_def, and_assoc]

theorem IsAdmissibleRedistribution.failedLoadBalanced {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : IsAdmissibleRedistribution adj S F xhat x c q s) :
    IsFailedLoadBalanced adj S F x q s :=
  h.1

theorem IsAdmissibleRedistribution.le_cap {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : IsAdmissibleRedistribution adj S F xhat x c q s) {j : V} (hj : j ∈ S) :
    stateUpdate xhat adj S F q j ≤ c j :=
  h.2 j hj

theorem IsAdmissibleRedistribution.q_nonneg {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : IsAdmissibleRedistribution adj S F xhat x c q s) :
    ∀ i j, 0 ≤ q i j :=
  h.1.q_nonneg

theorem IsAdmissibleRedistribution.s_nonneg {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : IsAdmissibleRedistribution adj S F xhat x c q s) :
    ∀ i, 0 ≤ s i :=
  h.1.s_nonneg

theorem IsAdmissibleRedistribution.balance {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : IsAdmissibleRedistribution adj S F xhat x c q s) {i : V} (hi : i ∈ F) :
    ∑ j ∈ activeReceivers adj S i, q i j + s i = x i :=
  h.1.balance hi

/-- A lossless failed-load redistribution is an admissible redistribution with zero unserved load
(`s = 0`). -/
def IsLosslessRedistribution (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (q : V → V → ℝ) : Prop :=
  IsAdmissibleRedistribution adj S F xhat x c q 0

theorem isLosslessRedistribution_def (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (q : V → V → ℝ) :
    IsLosslessRedistribution adj S F xhat x c q ↔
      IsAdmissibleRedistribution adj S F xhat x c q 0 :=
  Iff.rfl

theorem isLosslessRedistribution_iff (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (xhat x c : V → ℝ) (q : V → V → ℝ) :
    IsLosslessRedistribution adj S F xhat x c q ↔
      (∀ i j, 0 ≤ q i j) ∧ (∀ i ∈ F, ∑ j ∈ activeReceivers adj S i, q i j = x i) ∧
        (∀ j ∈ S, stateUpdate xhat adj S F q j ≤ c j) := by
  simp [IsLosslessRedistribution, isAdmissibleRedistribution_iff]

theorem IsLosslessRedistribution.isAdmissibleRedistribution {adj : V → V → Prop}
    [DecidableRel adj] {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ}
    (h : IsLosslessRedistribution adj S F xhat x c q) :
    IsAdmissibleRedistribution adj S F xhat x c q 0 :=
  h

theorem IsLosslessRedistribution.q_nonneg {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ}
    (h : IsLosslessRedistribution adj S F xhat x c q) :
    ∀ i j, 0 ≤ q i j :=
  h.1.q_nonneg

theorem IsLosslessRedistribution.balance {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ}
    (h : IsLosslessRedistribution adj S F xhat x c q) {i : V} (hi : i ∈ F) :
    ∑ j ∈ activeReceivers adj S i, q i j = x i := by
  simpa using h.1.balance hi

theorem IsLosslessRedistribution.le_cap {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ}
    (h : IsLosslessRedistribution adj S F xhat x c q) {j : V} (hj : j ∈ S) :
    stateUpdate xhat adj S F q j ≤ c j :=
  h.2 j hj

/-- An admissible redistribution whose total unserved load on `F` vanishes induces a lossless
redistribution using the same flow `q`. -/
theorem IsAdmissibleRedistribution.isLosslessRedistribution_of_sum_eq_zero {adj : V → V → Prop}
    [DecidableRel adj] {S F : Finset V} {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : IsAdmissibleRedistribution adj S F xhat x c q s) (hs : ∑ i ∈ F, s i = 0) :
    IsLosslessRedistribution adj S F xhat x c q := by
  have hs_zero : ∀ i ∈ F, s i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ h.s_nonneg i).mp hs
  rw [isLosslessRedistribution_iff]
  refine ⟨h.q_nonneg, fun i hi ↦ ?_, fun j hj ↦ h.le_cap hj⟩
  simpa [hs_zero i hi] using h.balance hi

end RedistributionPredicates

/-! ### Cut deficiency and minimum unavoidable unserved load -/

section CutDeficiency

variable {V : Type*} [DecidableEq V]

/-- Cut deficiency `max (∑_{i ∈ U} x_i - ∑_{j ∈ N(U)} r_j) 0` of a failed subset `U`. -/
def cutDeficiency (adj : V → V → Prop) [DecidableRel adj] (S : Finset V) (x r : V → ℝ)
    (U : Finset V) : ℝ :=
  max (∑ i ∈ U, x i - ∑ j ∈ receiverUnion adj S U, r j) 0

theorem cutDeficiency_def (adj : V → V → Prop) [DecidableRel adj] (S : Finset V)
    (x r : V → ℝ) (U : Finset V) :
    cutDeficiency adj S x r U = max (∑ i ∈ U, x i - ∑ j ∈ receiverUnion adj S U, r j) 0 :=
  rfl

@[simp]
theorem cutDeficiency_nonneg (adj : V → V → Prop) [DecidableRel adj] (S : Finset V)
    (x r : V → ℝ) (U : Finset V) :
    0 ≤ cutDeficiency adj S x r U :=
  le_max_right _ _

@[simp]
theorem cutDeficiency_empty (adj : V → V → Prop) [DecidableRel adj] (S : Finset V)
    (x r : V → ℝ) :
    cutDeficiency adj S x r ∅ = 0 := by
  simp [cutDeficiency]

/-- Maximum cut deficiency `σ⋆ = max_{U ⊆ F} [∑_{i ∈ U} x_i - ∑_{j ∈ N(U)} r_j]_+`. -/
def maxCutDeficiency (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x r : V → ℝ) : ℝ :=
  F.powerset.sup' (Finset.powerset_nonempty F) (cutDeficiency adj S x r)

theorem maxCutDeficiency_def (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x r : V → ℝ) :
    maxCutDeficiency adj S F x r =
      F.powerset.sup' (Finset.powerset_nonempty F) (cutDeficiency adj S x r) :=
  rfl

theorem cutDeficiency_le_maxCutDeficiency (adj : V → V → Prop) [DecidableRel adj]
    (S F : Finset V) (x r : V → ℝ) {U : Finset V} (hU : U ⊆ F) :
    cutDeficiency adj S x r U ≤ maxCutDeficiency adj S F x r :=
  Finset.le_sup' (cutDeficiency adj S x r) (Finset.mem_powerset.mpr hU)

theorem nonneg_maxCutDeficiency (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x r : V → ℝ) :
    0 ≤ maxCutDeficiency adj S F x r := by
  simpa using cutDeficiency_le_maxCutDeficiency adj S F x r (Finset.empty_subset F)

theorem maxCutDeficiency_le_iff (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x r : V → ℝ) (b : ℝ) :
    maxCutDeficiency adj S F x r ≤ b ↔ ∀ U ⊆ F, cutDeficiency adj S x r U ≤ b := by
  simp [maxCutDeficiency, Finset.sup'_le_iff]

/-- The maximum cut deficiency vanishes iff every subset `U ⊆ F` satisfies the simultaneous
containment inequality `∑_{i ∈ U} x_i ≤ ∑_{j ∈ N(U)} r_j`. -/
theorem maxCutDeficiency_eq_zero_iff (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x r : V → ℝ) :
    maxCutDeficiency adj S F x r = 0 ↔
      ∀ U ⊆ F, ∑ i ∈ U, x i ≤ ∑ j ∈ receiverUnion adj S U, r j := by
  rw [le_antisymm_iff, maxCutDeficiency_le_iff]
  simp only [nonneg_maxCutDeficiency, and_true, cutDeficiency, max_le_iff, sub_nonpos, le_refl,
    and_true]

@[simp]
theorem maxCutDeficiency_empty (adj : V → V → Prop) [DecidableRel adj] (S : Finset V)
    (x r : V → ℝ) :
    maxCutDeficiency adj S ∅ x r = 0 := by
  rw [maxCutDeficiency_eq_zero_iff]
  intro U hU
  rw [Finset.subset_empty.mp hU]
  simp

end CutDeficiency

/-! ### Simultaneous containment theorem (Theorem 1) -/

section SimultaneousContainment

variable {V : Type*} [DecidableEq V]

/-- **Weak duality for failed-load redistribution**: for any admissible redistribution `(q, s)`
and any subset `U ⊆ F`, the total unserved load on `F` is at least the cut deficiency of `U`. -/
theorem sum_shed_ge_cutDeficiency {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : IsAdmissibleRedistribution adj S F xhat x c q s) {U : Finset V} (hU : U ⊆ F) :
    cutDeficiency adj S x (residualCap c xhat) U ≤ ∑ i ∈ F, s i := by
  have hs_nonneg : 0 ≤ ∑ i ∈ F, s i := Finset.sum_nonneg fun i _ ↦ h.s_nonneg i
  rw [cutDeficiency_def, max_le_iff]
  refine ⟨?_, hs_nonneg⟩
  have hbal :
      ∑ i ∈ U, x i =
        ∑ i ∈ U, ∑ j ∈ activeReceivers adj S i, q i j + ∑ i ∈ U, s i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ (h.balance (hU hi)).symm
  have hflow_le :
      ∑ i ∈ U, ∑ j ∈ activeReceivers adj S i, q i j ≤
        ∑ j ∈ receiverUnion adj S U, residualCap c xhat j := by
    rw [sum_activeReceivers_eq_sum_receiverSources]
    calc
      ∑ j ∈ S, ∑ i ∈ receiverSources adj U j, q i j
          = ∑ j ∈ receiverUnion adj S U, ∑ i ∈ receiverSources adj U j, q i j := by
        symm
        refine Finset.sum_subset (receiverUnion_subset adj S U) fun j hjS hjN ↦ ?_
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hiU : i ∈ U := (mem_receiverSources.mp hi).1
        have hadj : adj i j := (mem_receiverSources.mp hi).2
        exact absurd (mem_receiverUnion.mpr ⟨hjS, i, hiU, hadj⟩) hjN
      _ ≤ ∑ j ∈ receiverUnion adj S U, ∑ i ∈ receiverSources adj F j, q i j := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro i hi
          rcases mem_receiverSources.mp hi with ⟨hiU, hadj⟩
          exact mem_receiverSources.mpr ⟨hU hiU, hadj⟩
        · intro i _ _
          exact h.q_nonneg i j
      _ ≤ ∑ j ∈ receiverUnion adj S U, residualCap c xhat j := by
        refine Finset.sum_le_sum fun j hjN ↦ ?_
        have hjS : j ∈ S := receiverUnion_subset adj S U hjN
        have hcap := h.le_cap hjS
        rw [stateUpdate_apply_mem _ _ _ _ _ hjS] at hcap
        exact le_trans (by linarith) (le_max_left (c j - xhat j) 0)
  have hs_le : ∑ i ∈ U, s i ≤ ∑ i ∈ F, s i :=
    Finset.sum_le_sum_of_subset_of_nonneg hU fun i _ _ ↦ h.s_nonneg i
  linarith

/-- For any admissible redistribution `(q, s)`, the total unserved load on `F` is at least the
maximum cut deficiency `maxCutDeficiency adj S F x (residualCap c xhat)`. -/
theorem maxCutDeficiency_le_sum_shed {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {xhat x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (h : IsAdmissibleRedistribution adj S F xhat x c q s) :
    maxCutDeficiency adj S F x (residualCap c xhat) ≤ ∑ i ∈ F, s i := by
  rw [maxCutDeficiency_le_iff]
  intro U hU
  exact sum_shed_ge_cutDeficiency h hU

/-- Boolean incidence predicate for the auxiliary directed network on `↥(F ∪ S) ⊕ Bool`:
- `Sum.inr false` is the source, `Sum.inr true` is the sink,
- `Sum.inl v` represents a node `v ∈ F ∪ S`,
- source-to-failed arcs exist for `i ∈ F`, failed-to-receiver arcs for `i ∈ F`, `j ∈ S`,
  `adj i j`, and receiver-to-sink arcs for `j ∈ S`. -/
private def hasArc (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V) :
    (↥(F ∪ S) ⊕ Bool) → (↥(F ∪ S) ⊕ Bool) → Bool
  | .inr false, .inl i => decide (i.1 ∈ F)
  | .inl i, .inl j => decide (i.1 ∈ F ∧ j.1 ∈ S ∧ adj i.1 j.1)
  | .inl j, .inr true => decide (j.1 ∈ S)
  | .inr false, .inr _ => false
  | .inr true, _ => false
  | .inl _, .inr false => false

/-- Arrow type of the auxiliary directed network on `↥(F ∪ S) ⊕ Bool`. -/
private abbrev AuxHom (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (u v : ↥(F ∪ S) ⊕ Bool) : Type :=
  { _u : Unit // hasArc adj S F u v = true }

private def auxCap (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x r : V → ℝ) : TauCeti.Assignment (AuxHom adj S F) ℝ
  | .inr false, .inl i, _ => x i.1
  | .inl _, .inl _, _ => ∑ k ∈ F, x k
  | .inl j, .inr true, _ => r j.1
  | .inr false, .inr _, _ => 0
  | .inr true, _, _ => 0
  | .inl _, .inr false, _ => 0

private lemma auxCap_nonneg (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    {x r : V → ℝ} (hx : ∀ i ∈ F, 0 ≤ x i) (hr : ∀ j ∈ S, 0 ≤ r j) :
    0 ≤ auxCap adj S F x r := by
  intro u v e
  have he := e.2
  rcases u with i | (_ | _) <;> rcases v with j | (_ | _)
  · simp only [auxCap]
    exact Finset.sum_nonneg hx
  · simp [hasArc] at he
  · simp only [hasArc, decide_eq_true_eq] at he
    exact hr i.1 he
  · simp only [hasArc, decide_eq_true_eq] at he
    exact hx j.1 he
  · simp [hasArc] at he
  · simp [hasArc] at he
  · simp [hasArc] at he
  · simp [hasArc] at he
  · simp [hasArc] at he

private lemma sum_auxHom (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (g : TauCeti.Assignment (AuxHom adj S F) ℝ) (u v : ↥(F ∪ S) ⊕ Bool) :
    (∑ e : AuxHom adj S F u v, g e) =
      if h : hasArc adj S F u v = true then g ⟨(), h⟩ else 0 := by
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨(), h⟩]
    intro e he
    exact absurd (Subsingleton.elim e ⟨(), h⟩) he
  · rw [Fintype.sum_eq_zero]
    intro e
    exact absurd e.2 h

private lemma sum_auxHom_false (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (g : TauCeti.Assignment (AuxHom adj S F) ℝ) {u v : ↥(F ∪ S) ⊕ Bool}
    (h : hasArc adj S F u v = false) :
    (∑ e : AuxHom adj S F u v, g e) = 0 := by
  simp [sum_auxHom, h]

private lemma sum_auxHom_true (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (g : TauCeti.Assignment (AuxHom adj S F) ℝ) {u v : ↥(F ∪ S) ⊕ Bool}
    (h : hasArc adj S F u v = true) :
    (∑ e : AuxHom adj S F u v, g e) = g ⟨(), h⟩ := by
  simp [sum_auxHom, h]

/-- **Attainment of minimum unserved load**: under `Disjoint S F`, `∀ i ∈ F, 0 ≤ x i`, and
`∀ j ∈ S, xhat j ≤ c j`, there exists an admissible redistribution `(q, s)` achieving the
minimum possible unserved load `maxCutDeficiency adj S F x (residualCap c xhat)`, supported
strictly on admissible `(i, j)` pairs and failed nodes `i ∈ F`. -/
theorem exists_admissibleRedistribution_sum_eq_maxCutDeficiency {adj : V → V → Prop}
    [DecidableRel adj] {S F : Finset V} {xhat x c : V → ℝ}
    (hDisj : Disjoint S F) (hx : ∀ i ∈ F, 0 ≤ x i) (hxhat : ∀ j ∈ S, xhat j ≤ c j) :
    ∃ q : V → V → ℝ, ∃ s : V → ℝ,
      IsAdmissibleRedistribution adj S F xhat x c q s ∧
        ∑ i ∈ F, s i = maxCutDeficiency adj S F x (residualCap c xhat) ∧
        (∀ i j, ¬ (i ∈ F ∧ j ∈ activeReceivers adj S i) → q i j = 0) ∧
        (∀ i ∉ F, s i = 0) := by
  let cap := auxCap adj S F x (residualCap c xhat)
  have hcap : 0 ≤ cap :=
    auxCap_nonneg adj S F hx fun j _ ↦ residualCap_nonneg c xhat j
  have hst : (Sum.inr false : ↥(F ∪ S) ⊕ Bool) ≠ Sum.inr true := by simp
  obtain ⟨f, T, hsrc, hsnk, hfT⟩ := TauCeti.Flow.exists_val_eq_arrowSum hst hcap
  let q : V → V → ℝ := fun i j ↦
    if h : i ∈ F ∧ j ∈ activeReceivers adj S i then
      let i' : ↥(F ∪ S) := ⟨i, Finset.mem_union_left S h.1⟩
      let j' : ↥(F ∪ S) := ⟨j, Finset.mem_union_right F (mem_activeReceivers.mp h.2).1⟩
      f.toFun (⟨(), by
        simp only [hasArc, decide_eq_true_eq]
        exact ⟨h.1, (mem_activeReceivers.mp h.2).1, (mem_activeReceivers.mp h.2).2⟩⟩ :
        AuxHom adj S F (.inl i') (.inl j'))
    else 0
  let s : V → ℝ := fun i ↦
    if hi : i ∈ F then
      let i' : ↥(F ∪ S) := ⟨i, Finset.mem_union_left S hi⟩
      x i - f.toFun (⟨(), by simp only [hasArc, decide_eq_true_eq]; exact hi⟩ :
        AuxHom adj S F (.inr false) (.inl i'))
    else 0
  have hq_supp : ∀ i j, ¬ (i ∈ F ∧ j ∈ activeReceivers adj S i) → q i j = 0 := by
    intro i j hij
    simp only [q, hij, ↓reduceDIte]
  have hs_supp : ∀ i ∉ F, s i = 0 := by
    intro i hi
    simp only [s, hi, ↓reduceDIte]
  have hq_nonneg : ∀ i j, 0 ≤ q i j := by
    intro i j
    by_cases h : i ∈ F ∧ j ∈ activeReceivers adj S i
    · simp only [q, h]
      exact f.nonneg _
    · simp only [q, h, ↓reduceDIte, le_refl]
  have hs_nonneg : ∀ i, 0 ≤ s i := by
    intro i
    by_cases hi : i ∈ F
    · simp only [s, hi, ↓reduceDIte]
      have hle := f.le_upper (⟨(), by simp only [hasArc, decide_eq_true_eq]; exact hi⟩ :
        AuxHom adj S F (.inr false) (.inl ⟨i, Finset.mem_union_left S hi⟩))
      simpa [cap, auxCap] using sub_nonneg.mpr hle
    · simp only [s, hi, ↓reduceDIte, le_refl]
  have hbal : ∀ i ∈ F, ∑ j ∈ activeReceivers adj S i, q i j + s i = x i := by
    intro i hi
    let i' : ↥(F ∪ S) := ⟨i, Finset.mem_union_left S hi⟩
    have hiS : i ∉ S := Finset.disjoint_right.mp hDisj hi
    have hcon := f.conserve (.inl i') (by simp) (by simp)
    rw [TauCeti.excessAt_def, sub_eq_zero] at hcon
    have hsrc_arc : hasArc adj S F (.inr false) (.inl i') = true := by
      simp only [hasArc, decide_eq_true_eq]
      exact hi
    have hin :
        ∑ w : ↥(F ∪ S) ⊕ Bool, ∑ e : AuxHom adj S F w (.inl i'), f.toFun e =
          f.toFun (⟨(), hsrc_arc⟩ : AuxHom adj S F (.inr false) (.inl i')) := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      have h1 :
          (∑ k : ↥(F ∪ S), ∑ e : AuxHom adj S F (.inl k) (.inl i'), f.toFun e) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ sum_auxHom_false adj S F f.toFun ?_
        simp only [hasArc, decide_eq_false_iff_not, not_and]
        intro _ hkS
        exact absurd hkS hiS
      have h2 : (∑ e : AuxHom adj S F (.inr true) (.inl i'), f.toFun e) = 0 :=
        sum_auxHom_false adj S F f.toFun rfl
      rw [h1, h2, zero_add, zero_add, sum_auxHom_true adj S F f.toFun hsrc_arc]
    have hout :
        ∑ w : ↥(F ∪ S) ⊕ Bool, ∑ e : AuxHom adj S F (.inl i') w, f.toFun e =
          ∑ j ∈ activeReceivers adj S i, q i j := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      have h2 : (∑ e : AuxHom adj S F (.inl i') (.inr false), f.toFun e) = 0 :=
        sum_auxHom_false adj S F f.toFun rfl
      have h3 : (∑ e : AuxHom adj S F (.inl i') (.inr true), f.toFun e) = 0 := by
        apply sum_auxHom_false
        simp only [hasArc, decide_eq_false_iff_not]
        exact hiS
      rw [h2, h3, zero_add, add_zero]
      have hstep :
          ∀ j : ↥(F ∪ S),
            (∑ e : AuxHom adj S F (.inl i') (.inl j), f.toFun e) =
              if j.1 ∈ activeReceivers adj S i then q i j.1 else 0 := by
        intro j
        by_cases hjN : j.1 ∈ activeReceivers adj S i
        · rw [sum_auxHom_true adj S F f.toFun (by
            simp only [hasArc, decide_eq_true_eq]
            exact ⟨hi, (mem_activeReceivers.mp hjN).1, (mem_activeReceivers.mp hjN).2⟩)]
          simp only [hjN, ↓reduceIte, q, hi, and_self, ↓reduceDIte]
        · rw [sum_auxHom_false adj S F f.toFun]
          · simp only [hjN, ↓reduceIte]
          · simp only [hasArc, decide_eq_false_iff_not, not_and]
            intro _ hjS hadj
            exact hjN (mem_activeReceivers.mpr ⟨hjS, hadj⟩)
      simp_rw [hstep]
      rw [Finset.sum_coe_sort (F ∪ S)
          (fun j ↦ if j ∈ activeReceivers adj S i then q i j else 0),
        ← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_union, and_iff_right_iff_imp]
      intro hjN
      exact Or.inr (activeReceivers_subset adj S i hjN)
    have hEq := hcon.symm
    rw [hin, hout] at hEq
    simp only [s, hi, ↓reduceDIte]
    linarith
  have hcap_sat : ∀ j ∈ S, stateUpdate xhat adj S F q j ≤ c j := by
    intro j hj
    let j' : ↥(F ∪ S) := ⟨j, Finset.mem_union_right F hj⟩
    have hjF : j ∉ F := Finset.disjoint_left.mp hDisj hj
    have hcon := f.conserve (.inl j') (by simp) (by simp)
    rw [TauCeti.excessAt_def, sub_eq_zero] at hcon
    have hsnk_arc : hasArc adj S F (.inl j') (.inr true) = true := by
      simp only [hasArc, decide_eq_true_eq]
      exact hj
    have hin :
        ∑ w : ↥(F ∪ S) ⊕ Bool, ∑ e : AuxHom adj S F w (.inl j'), f.toFun e =
          ∑ i ∈ receiverSources adj F j, q i j := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      have h2 : (∑ e : AuxHom adj S F (.inr false) (.inl j'), f.toFun e) = 0 := by
        apply sum_auxHom_false
        simp only [hasArc, decide_eq_false_iff_not]
        exact hjF
      have h3 : (∑ e : AuxHom adj S F (.inr true) (.inl j'), f.toFun e) = 0 :=
        sum_auxHom_false adj S F f.toFun rfl
      rw [h2, h3, zero_add, add_zero]
      have hstep :
          ∀ i : ↥(F ∪ S),
            (∑ e : AuxHom adj S F (.inl i) (.inl j'), f.toFun e) =
              if i.1 ∈ receiverSources adj F j then q i.1 j else 0 := by
        intro i
        by_cases hiL : i.1 ∈ receiverSources adj F j
        · have hiF : i.1 ∈ F := (mem_receiverSources.mp hiL).1
          have hadj : adj i.1 j := (mem_receiverSources.mp hiL).2
          have hjN : j ∈ activeReceivers adj S i.1 := mem_activeReceivers.mpr ⟨hj, hadj⟩
          rw [sum_auxHom_true adj S F f.toFun (by
            simp only [hasArc, decide_eq_true_eq]
            exact ⟨hiF, hj, hadj⟩)]
          simp only [hiL, ↓reduceIte, q, hiF, hjN, and_self, ↓reduceDIte]
        · rw [sum_auxHom_false adj S F f.toFun]
          · simp only [hiL, ↓reduceIte]
          · simp only [hasArc, decide_eq_false_iff_not, not_and]
            intro hiF _ hadj
            exact hiL (mem_receiverSources.mpr ⟨hiF, hadj⟩)
      simp_rw [hstep]
      rw [Finset.sum_coe_sort (F ∪ S)
          (fun i ↦ if i ∈ receiverSources adj F j then q i j else 0),
        ← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, and_iff_right_iff_imp]
      intro hiL
      exact Or.inl (receiverSources_subset adj F j hiL)
    have hout :
        ∑ w : ↥(F ∪ S) ⊕ Bool, ∑ e : AuxHom adj S F (.inl j') w, f.toFun e =
          f.toFun (⟨(), hsnk_arc⟩ : AuxHom adj S F (.inl j') (.inr true)) := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      have h1 :
          (∑ k : ↥(F ∪ S), ∑ e : AuxHom adj S F (.inl j') (.inl k), f.toFun e) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ sum_auxHom_false adj S F f.toFun ?_
        simp only [hasArc, decide_eq_false_iff_not, not_and]
        intro hj'
        exact absurd hj' hjF
      have h2 : (∑ e : AuxHom adj S F (.inl j') (.inr false), f.toFun e) = 0 :=
        sum_auxHom_false adj S F f.toFun rfl
      rw [h1, h2, zero_add, add_zero, sum_auxHom_true adj S F f.toFun hsnk_arc]
    rw [hin, hout] at hcon
    have hle := f.le_upper (⟨(), hsnk_arc⟩ : AuxHom adj S F (.inl j') (.inr true))
    have hcap_j : cap (⟨(), hsnk_arc⟩ : AuxHom adj S F (.inl j') (.inr true)) =
        residualCap c xhat j := rfl
    rw [hcap_j, residualCap_eq_sub (hxhat j hj)] at hle
    rw [stateUpdate_apply_mem _ _ _ _ _ hj, hcon]
    linarith
  have hadm : IsAdmissibleRedistribution adj S F xhat x c q s :=
    ⟨⟨hq_nonneg, hs_nonneg, hbal⟩, hcap_sat⟩
  refine ⟨q, s, hadm, ?_, hq_supp, hs_supp⟩
  have hf_val : f.val = ∑ i ∈ F, (x i - s i) := by
    have hex := f.toBoundedFlow.excessAt_source
    have hval_eq : f.val = -TauCeti.excessAt f.toFun (.inr false) := by linarith
    rw [hval_eq, TauCeti.excessAt_def, neg_sub]
    have hin0 :
        ∑ w : ↥(F ∪ S) ⊕ Bool, ∑ e : AuxHom adj S F w (.inr false), f.toFun e = 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      have h1 :
          (∑ i : ↥(F ∪ S), ∑ e : AuxHom adj S F (.inl i) (.inr false), f.toFun e) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ sum_auxHom_false adj S F f.toFun rfl
      have h2 : (∑ e : AuxHom adj S F (.inr false) (.inr false), f.toFun e) = 0 :=
        sum_auxHom_false adj S F f.toFun rfl
      have h3 : (∑ e : AuxHom adj S F (.inr true) (.inr false), f.toFun e) = 0 :=
        sum_auxHom_false adj S F f.toFun rfl
      rw [h1, h2, h3, add_zero, add_zero]
    rw [hin0, sub_zero, Fintype.sum_sum_type, Fintype.sum_bool]
    have hleft0 : (∑ e : AuxHom adj S F (.inr false) (.inr false), f.toFun e) = 0 :=
      sum_auxHom_false adj S F f.toFun rfl
    have hright1 : (∑ e : AuxHom adj S F (.inr false) (.inr true), f.toFun e) = 0 :=
      sum_auxHom_false adj S F f.toFun rfl
    rw [hleft0, hright1, zero_add, add_zero]
    have hstep :
        ∀ i : ↥(F ∪ S),
          (∑ e : AuxHom adj S F (.inr false) (.inl i), f.toFun e) =
            if i.1 ∈ F then x i.1 - s i.1 else 0 := by
      intro i
      rcases i with ⟨i, hiFS⟩
      dsimp only
      by_cases hi : i ∈ F
      · rw [sum_auxHom_true adj S F f.toFun (by
          simp only [hasArc, decide_eq_true_eq]
          exact hi)]
        simp only [hi, ↓reduceIte, s, ↓reduceDIte]
        ring
      · rw [sum_auxHom_false adj S F f.toFun]
        · simp only [hi, ↓reduceIte]
        · simp only [hasArc, decide_eq_false_iff_not]
          exact hi
    simp_rw [hstep]
    rw [Finset.sum_coe_sort (F ∪ S) (fun i ↦ if i ∈ F then x i - s i else 0),
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left]
  have hs_sum : ∑ i ∈ F, s i = ∑ i ∈ F, x i - f.val := by
    rw [hf_val, Finset.sum_sub_distrib]
    ring
  have hle_max : ∑ i ∈ F, s i ≤ maxCutDeficiency adj S F x (residualCap c xhat) := by
    rw [hs_sum, hfT]
    by_cases hcross :
        ∃ i j : ↥(F ∪ S), (.inl i : ↥(F ∪ S) ⊕ Bool) ∈ T ∧
          (.inl j : ↥(F ∪ S) ⊕ Bool) ∉ T ∧ Nonempty (AuxHom adj S F (.inl i) (.inl j))
    · rcases hcross with ⟨i, j, hiT, hjT, ⟨e⟩⟩
      have he_cap : cap e = ∑ k ∈ F, x k := rfl
      have hM_le : ∑ k ∈ F, x k ≤ TauCeti.arrowSum cap T Tᶜ := by
        rw [← he_cap]
        exact TauCeti.apply_le_arrowSum hcap hiT (Finset.mem_compl.mpr hjT) e
      linarith [nonneg_maxCutDeficiency adj S F x (residualCap c xhat)]
    · push Not at hcross
      let U : Finset V :=
        F.filter fun i ↦ ∃ h : i ∈ F ∪ S, (.inl ⟨i, h⟩ : ↥(F ∪ S) ⊕ Bool) ∈ T
      have hU_sub : U ⊆ F := Finset.filter_subset _ _
      have hN_in_T : ∀ j ∈ receiverUnion adj S U,
          ∃ hj : j ∈ F ∪ S, (.inl ⟨j, hj⟩ : ↥(F ∪ S) ⊕ Bool) ∈ T := by
        intro j hjN
        rcases mem_receiverUnion.mp hjN with ⟨hjS, i, hiU, hadj⟩
        have hiF : i ∈ F := (Finset.mem_filter.mp hiU).1
        obtain ⟨hiFS, hiT⟩ := (Finset.mem_filter.mp hiU).2
        have hjFS : j ∈ F ∪ S := Finset.mem_union_right F hjS
        refine ⟨hjFS, ?_⟩
        by_contra hjT
        exact (hcross ⟨i, hiFS⟩ ⟨j, hjFS⟩ hiT hjT).false
          ⟨(), by simp [hasArc, hiF, hjS, hadj]⟩
      let Tsrc : Finset (↥(F ∪ S) ⊕ Bool) := {.inr false}
      let Tfail : Finset (↥(F ∪ S) ⊕ Bool) :=
        (F \ U).attach.map ⟨fun i ↦ .inl ⟨i.1, Finset.mem_union_left S
          (Finset.sdiff_subset i.2)⟩, by
            intro a b hab
            injection hab with hab'
            exact Subtype.ext (congrArg (fun z : ↥(F ∪ S) ↦ z.1) hab')⟩
      let Trecv : Finset (↥(F ∪ S) ⊕ Bool) :=
        (receiverUnion adj S U).attach.map ⟨fun j ↦ .inl ⟨j.1, Finset.mem_union_right F
          (receiverUnion_subset adj S U j.2)⟩, by
            intro a b hab
            injection hab with hab'
            exact Subtype.ext (congrArg (fun z : ↥(F ∪ S) ↦ z.1) hab')⟩
      let Tsnk : Finset (↥(F ∪ S) ⊕ Bool) := {.inr true}
      have hTsrc_sub : Tsrc ⊆ T := by simp [Tsrc, hsrc]
      have hTsnk_sub : Tsnk ⊆ Tᶜ := by simp [Tsnk, hsnk]
      have hTfail_sub : Tfail ⊆ Tᶜ := by
        intro v hv
        simp only [Tfail, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_sdiff] at hv
        rcases hv with ⟨i, ⟨hiF, hiU⟩, rfl⟩
        rw [Finset.mem_compl]
        intro hiT
        exact hiU (Finset.mem_filter.mpr ⟨hiF, Finset.mem_union_left S hiF, hiT⟩)
      have hTrecv_sub : Trecv ⊆ T := by
        intro v hv
        simp only [Trecv, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at hv
        rcases hv with ⟨j, hjN, rfl⟩
        exact (hN_in_T j hjN).2
      have hdisj_LR : Disjoint Tsrc Trecv := by simp [Tsrc, Trecv]
      have hsum_ge :
          TauCeti.arrowSum cap Tsrc Tfail + TauCeti.arrowSum cap Trecv Tsnk ≤
            TauCeti.arrowSum cap T Tᶜ := by
        calc
          TauCeti.arrowSum cap Tsrc Tfail + TauCeti.arrowSum cap Trecv Tsnk
              ≤ TauCeti.arrowSum cap Tsrc Tᶜ + TauCeti.arrowSum cap Trecv Tᶜ :=
            add_le_add
              (TauCeti.arrowSum_mono_right hcap Tsrc hTfail_sub)
              (TauCeti.arrowSum_mono_right hcap Trecv hTsnk_sub)
          _ = TauCeti.arrowSum cap (Tsrc ∪ Trecv) Tᶜ :=
            (TauCeti.arrowSum_union_left cap hdisj_LR Tᶜ).symm
          _ ≤ TauCeti.arrowSum cap T Tᶜ :=
            TauCeti.arrowSum_mono_left hcap (Finset.union_subset hTsrc_sub hTrecv_sub) Tᶜ
      have hfail_sum : TauCeti.arrowSum cap Tsrc Tfail = ∑ i ∈ F \ U, x i := by
        rw [TauCeti.arrowSum_def]
        simp only [Tsrc, Finset.sum_singleton, Tfail, Finset.sum_map]
        rw [← Finset.sum_attach (F \ U) x]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hiF : i.1 ∈ F := (Finset.mem_sdiff.mp i.2).1
        have harc :
            hasArc adj S F (.inr false) (.inl ⟨i.1, Finset.mem_union_left S hiF⟩) = true := by
          simp only [hasArc, decide_eq_true_eq]
          exact hiF
        change (∑ e : AuxHom adj S F (.inr false)
          (.inl ⟨i.1, Finset.mem_union_left S hiF⟩), cap e) = x i.1
        rw [sum_auxHom_true adj S F cap harc]
        rfl
      have hrecv_sum :
          TauCeti.arrowSum cap Trecv Tsnk =
            ∑ j ∈ receiverUnion adj S U, residualCap c xhat j := by
        rw [TauCeti.arrowSum_def]
        simp only [Tsnk, Finset.sum_singleton, Trecv, Finset.sum_map]
        rw [← Finset.sum_attach (receiverUnion adj S U) (residualCap c xhat)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjS : j.1 ∈ S := receiverUnion_subset adj S U j.2
        have harc :
            hasArc adj S F (.inl ⟨j.1, Finset.mem_union_right F hjS⟩) (.inr true) = true := by
          simp only [hasArc, decide_eq_true_eq]
          exact hjS
        change (∑ e : AuxHom adj S F
          (.inl ⟨j.1, Finset.mem_union_right F hjS⟩) (.inr true), cap e) =
          residualCap c xhat j.1
        rw [sum_auxHom_true adj S F cap harc]
        rfl
      have hsdiff : ∑ i ∈ F \ U, x i = ∑ i ∈ F, x i - ∑ i ∈ U, x i := by
        rw [← Finset.sum_sdiff hU_sub]
        ring
      rw [hfail_sum, hrecv_sum, hsdiff] at hsum_ge
      have hcut :
          ∑ i ∈ U, x i - ∑ j ∈ receiverUnion adj S U, residualCap c xhat j ≤
            cutDeficiency adj S x (residualCap c xhat) U :=
        le_max_left _ _
      have hmax := cutDeficiency_le_maxCutDeficiency adj S F x (residualCap c xhat) hU_sub
      linarith
  exact le_antisymm hle_max (maxCutDeficiency_le_sum_shed hadm)

/-- **Simultaneous containment characterization**: under `Disjoint S F`,
`∀ i ∈ F, 0 ≤ x i`, and `∀ j ∈ S, xhat j ≤ c j`, a lossless redistribution within
surviving node capacities exists iff every subset `U ⊆ F` satisfies
`∑_{i ∈ U} x_i ≤ ∑_{j ∈ N(U)} r_j`. -/
theorem exists_losslessRedistribution_iff {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ}
    (hDisj : Disjoint S F) (hx : ∀ i ∈ F, 0 ≤ x i) (hxhat : ∀ j ∈ S, xhat j ≤ c j) :
    (∃ q, IsLosslessRedistribution adj S F xhat x c q) ↔
      ∀ U ⊆ F, ∑ i ∈ U, x i ≤ ∑ j ∈ receiverUnion adj S U, residualCap c xhat j := by
  constructor
  · rintro ⟨q, hq⟩ U hU
    have hweak := sum_shed_ge_cutDeficiency hq.isAdmissibleRedistribution hU
    simp only [Pi.zero_apply, Finset.sum_const_zero, cutDeficiency_def, max_le_iff,
      sub_nonpos, le_refl, and_true] at hweak
    exact hweak
  · intro hU
    have hzero : maxCutDeficiency adj S F x (residualCap c xhat) = 0 :=
      (maxCutDeficiency_eq_zero_iff adj S F x (residualCap c xhat)).mpr hU
    obtain ⟨q, s, hadm, hs, _, _⟩ :=
      exists_admissibleRedistribution_sum_eq_maxCutDeficiency (adj := adj) hDisj hx hxhat
    rw [hzero] at hs
    exact ⟨q, hadm.isLosslessRedistribution_of_sum_eq_zero hs⟩

/-- **Minimum unavoidable unserved load**: under `Disjoint S F`,
`∀ i ∈ F, 0 ≤ x i`, and `∀ j ∈ S, xhat j ≤ c j`,
`maxCutDeficiency adj S F x (residualCap c xhat)` is the least total unserved load
`∑_{i ∈ F} s_i` among all admissible redistributions `(q, s)`. -/
theorem isLeast_shed_sum_maxCutDeficiency {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {xhat x c : V → ℝ}
    (hDisj : Disjoint S F) (hx : ∀ i ∈ F, 0 ≤ x i) (hxhat : ∀ j ∈ S, xhat j ≤ c j) :
    IsLeast
      {∑ i ∈ F, s i |
        (q : V → V → ℝ) (s : V → ℝ) (_ : IsAdmissibleRedistribution adj S F xhat x c q s)}
      (maxCutDeficiency adj S F x (residualCap c xhat)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨q, s, hadm, hs, _, _⟩ :=
      exists_admissibleRedistribution_sum_eq_maxCutDeficiency (adj := adj) hDisj hx hxhat
    exact ⟨q, s, hadm, hs⟩
  · rintro _ ⟨q, s, hadm, rfl⟩
    exact maxCutDeficiency_le_sum_shed hadm

/-! ### Single-node Remark -/

/-- **Single-node lossless containment**: when a single node `i ∉ S` fails with `0 ≤ x i` and
`xhat j ≤ c j` on `S`, lossless redistribution within receiver capacities exists iff
`x i ≤ ∑ j ∈ activeReceivers adj S i, residualCap c xhat j`. -/
theorem exists_losslessRedistribution_singleton_iff {adj : V → V → Prop} [DecidableRel adj]
    {S : Finset V} {i : V} {xhat x c : V → ℝ}
    (hiS : i ∉ S) (hx : 0 ≤ x i) (hxhat : ∀ j ∈ S, xhat j ≤ c j) :
    (∃ q, IsLosslessRedistribution adj S {i} xhat x c q) ↔
      x i ≤ ∑ j ∈ activeReceivers adj S i, residualCap c xhat j := by
  have hDisj : Disjoint S {i} := Finset.disjoint_singleton_right.mpr hiS
  have hxF : ∀ k ∈ ({i} : Finset V), 0 ≤ x k := by
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    exact hx
  rw [exists_losslessRedistribution_iff hDisj hxF hxhat]
  constructor
  · intro hU
    simpa using hU {i} Subset.rfl
  · intro hxi U hU
    rcases Finset.subset_singleton_iff.mp hU with rfl | rfl
    · simp
    · simpa using hxi

end SimultaneousContainment

/-! ### Shared-receiver example (Example 1) -/

section SharedReceiverExample

/-- Network adjacency on `Fin 4` for the shared-receiver example: failed node `0` connects only
to surviving node `2`, while failed node `1` connects to both surviving nodes `2` and `3`. -/
def sharedReceiverAdj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
    ((u = 2 ∨ u = 3) ∧ v = 1)

instance instDecidableRelSharedReceiverAdj : DecidableRel sharedReceiverAdj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ ((u = 2 ∨ u = 3) ∧ v = 1)))

/-- Surviving node set `{2, 3}` in the shared-receiver example. -/
def sharedReceiverS : Finset (Fin 4) := {2, 3}

/-- Simultaneously failed node set `{0, 1}` in the shared-receiver example. -/
def sharedReceiverF : Finset (Fin 4) := {0, 1}

/-- Pre-redistribution loads `[0.8, 0.8, 0, 0]` in the shared-receiver example. -/
def sharedReceiverLoad : Fin 4 → ℝ := ![0.8, 0.8, 0, 0]

/-- Node capacities `[0, 0, ρ, 1]` in the shared-receiver example, matching residual capacities
`r_2 = ρ` and `r_3 = 1` when `xhat = 0` and `0 ≤ ρ`. -/
def sharedReceiverCap (ρ : ℝ) : Fin 4 → ℝ := ![0, 0, ρ, 1]

/-- Equal-split redistribution in the shared-receiver example: `0` sends `0.8` to `2`, and `1`
splits `0.8` equally (`0.4` each) between `2` and `3`. -/
def sharedReceiverEqualRedist : Fin 4 → Fin 4 → ℝ
  | 0, 2 => 0.8
  | 1, 2 => 0.4
  | 1, 3 => 0.4
  | _, _ => 0

private lemma sharedReceiver_activeReceivers_zero :
    activeReceivers sharedReceiverAdj sharedReceiverS 0 = {2} := by
  ext j
  fin_cases j <;> simp [sharedReceiverAdj, sharedReceiverS]

private lemma sharedReceiver_activeReceivers_one :
    activeReceivers sharedReceiverAdj sharedReceiverS 1 = {2, 3} := by
  ext j
  fin_cases j <;> simp [sharedReceiverAdj, sharedReceiverS]

private lemma sharedReceiver_receiverSources_two :
    receiverSources sharedReceiverAdj sharedReceiverF 2 = {0, 1} := by
  ext i
  fin_cases i <;> simp [sharedReceiverAdj, sharedReceiverF]

private lemma sharedReceiver_receiverSources_three :
    receiverSources sharedReceiverAdj sharedReceiverF 3 = {1} := by
  ext i
  fin_cases i <;> simp [sharedReceiverAdj, sharedReceiverF]

/-- Aggregate residual capacity condition in the shared-receiver network: total failed load
`0.8 + 0.8` is at most total residual capacity `max ρ 0 + 1` iff `0.6 ≤ ρ`. -/
theorem sharedReceiver_aggregate_cap_iff (ρ : ℝ) :
    ∑ i ∈ sharedReceiverF, sharedReceiverLoad i ≤
        ∑ j ∈ sharedReceiverS, residualCap (sharedReceiverCap ρ) 0 j ↔
      0.6 ≤ ρ := by
  have hF : ∑ i ∈ sharedReceiverF, sharedReceiverLoad i = 1.6 := by
    simp [sharedReceiverF, sharedReceiverLoad]
    norm_num
  have hS : ∑ j ∈ sharedReceiverS, residualCap (sharedReceiverCap ρ) 0 j = max ρ 0 + 1 := by
    simp [sharedReceiverS, sharedReceiverCap, residualCap]
  rw [hF, hS]
  constructor
  · intro h
    rcases le_total ρ 0 with hρ | hρ
    · rw [max_eq_right hρ] at h
      linarith
    · rw [max_eq_left hρ] at h
      linarith
  · intro h
    rw [max_eq_left (by linarith)]
    linarith

/-- Lossless redistribution in the shared-receiver network exists iff `0.8 ≤ ρ`. -/
theorem sharedReceiver_lossless_iff (ρ : ℝ) :
    (∃ q, IsLosslessRedistribution sharedReceiverAdj sharedReceiverS sharedReceiverF 0
      sharedReceiverLoad (sharedReceiverCap ρ) q) ↔ 0.8 ≤ ρ := by
  by_cases hρ : 0 ≤ ρ
  · have hDisj : Disjoint sharedReceiverS sharedReceiverF := by
      decide
    have hx : ∀ i ∈ sharedReceiverF, 0 ≤ sharedReceiverLoad i := by
      intro i hi
      fin_cases i <;> simp [sharedReceiverF, sharedReceiverLoad] at hi ⊢ <;> norm_num
    have hxhat : ∀ j ∈ sharedReceiverS, (0 : Fin 4 → ℝ) j ≤ sharedReceiverCap ρ j := by
      intro j hj
      fin_cases j
      · simp [sharedReceiverS] at hj
      · simp [sharedReceiverS] at hj
      · simpa [sharedReceiverCap] using hρ
      · simp [sharedReceiverCap]
    rw [exists_losslessRedistribution_iff hDisj hx hxhat]
    constructor
    · intro hU
      have h0 := hU {0} (by decide)
      simpa [sharedReceiverLoad, sharedReceiver_activeReceivers_zero, sharedReceiverCap,
        residualCap, hρ] using h0
    · intro hρ8 U hU
      have h0 : U ⊆ {0, 1} := hU
      rcases Finset.mem_powerset.mpr h0 with hU'
      have hcases : U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} := by
        revert U hU
        decide
      rcases hcases with rfl | rfl | rfl | rfl
      · simp
      · simpa [sharedReceiverLoad, sharedReceiver_activeReceivers_zero, sharedReceiverCap,
          residualCap, hρ] using hρ8
      · have hle : (0.8 : ℝ) ≤ ρ + 1 := by linarith
        rw [Finset.sum_singleton, receiverUnion_singleton, sharedReceiver_activeReceivers_one,
          Finset.sum_pair (by decide)]
        simpa [sharedReceiverLoad, sharedReceiverCap, residualCap, hρ] using hle
      · have hU_eq : receiverUnion sharedReceiverAdj sharedReceiverS {0, 1} = {2, 3} := by
          ext j
          fin_cases j <;> simp [sharedReceiverAdj, sharedReceiverS]
        rw [hU_eq, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
        have hle : (0.8 : ℝ) + 0.8 ≤ ρ + 1 := by linarith
        simpa [sharedReceiverLoad, sharedReceiverCap, residualCap, hρ] using hle
  · push Not at hρ
    constructor
    · rintro ⟨q, hq⟩
      have h2 := hq.le_cap (j := 2) (by decide)
      rw [stateUpdate_apply_mem _ _ _ _ _ (by decide), sharedReceiver_receiverSources_two] at h2
      have hsum : 0 ≤ ∑ i ∈ ({0, 1} : Finset (Fin 4)), q i 2 :=
        Finset.sum_nonneg fun i _ ↦ hq.q_nonneg i 2
      have hcap2 : sharedReceiverCap ρ 2 = ρ := by simp [sharedReceiverCap]
      simp only [Pi.zero_apply, zero_add, hcap2] at h2
      linarith
    · intro hρ8
      linarith

/-- Equal-split redistribution in the shared-receiver network stays within receiver capacities
(and is lossless) iff `1.2 ≤ ρ`. -/
theorem sharedReceiver_equalRedist_lossless_iff (ρ : ℝ) :
    IsLosslessRedistribution sharedReceiverAdj sharedReceiverS sharedReceiverF 0
      sharedReceiverLoad (sharedReceiverCap ρ) sharedReceiverEqualRedist ↔ 1.2 ≤ ρ := by
  rw [isLosslessRedistribution_iff]
  have hq_nonneg : ∀ i j, 0 ≤ sharedReceiverEqualRedist i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [sharedReceiverEqualRedist] <;> norm_num
  have hbal : ∀ i ∈ sharedReceiverF,
      ∑ j ∈ activeReceivers sharedReceiverAdj sharedReceiverS i,
        sharedReceiverEqualRedist i j = sharedReceiverLoad i := by
    intro i hi
    fin_cases i <;> dsimp
    · rw [sharedReceiver_activeReceivers_zero]
      simp [sharedReceiverEqualRedist, sharedReceiverLoad]
    · rw [sharedReceiver_activeReceivers_one]
      simp [sharedReceiverEqualRedist, sharedReceiverLoad]
      norm_num
    · simp [sharedReceiverF] at hi
    · simp [sharedReceiverF] at hi
  have hcap2 :
      stateUpdate 0 sharedReceiverAdj sharedReceiverS sharedReceiverF
        sharedReceiverEqualRedist 2 ≤ sharedReceiverCap ρ 2 ↔ 1.2 ≤ ρ := by
    rw [stateUpdate_apply_mem _ _ _ _ _ (by decide), sharedReceiver_receiverSources_two]
    simp [sharedReceiverEqualRedist, sharedReceiverCap]
    norm_num
  have hcap3 :
      stateUpdate 0 sharedReceiverAdj sharedReceiverS sharedReceiverF
        sharedReceiverEqualRedist 3 ≤ sharedReceiverCap ρ 3 := by
    rw [stateUpdate_apply_mem _ _ _ _ _ (by decide), sharedReceiver_receiverSources_three]
    simp [sharedReceiverEqualRedist, sharedReceiverCap]
    norm_num
  constructor
  · intro h
    exact hcap2.mp (h.2.2 2 (by decide))
  · intro hρ12
    refine ⟨hq_nonneg, hbal, fun j hj ↦ ?_⟩
    fin_cases j
    · simp [sharedReceiverS] at hj
    · simp [sharedReceiverS] at hj
    · exact hcap2.mpr hρ12
    · exact hcap3

/-- Combined separation in the shared-receiver example:
- for `0.6 ≤ ρ < 0.8`, aggregate residual capacity suffices, yet no lossless redistribution
  exists;
- for `0.8 ≤ ρ < 1.2`, controlled lossless redistribution succeeds, while equal redistribution
  violates node `2`'s capacity. -/
theorem sharedReceiver_example (ρ : ℝ) :
    ((0.6 ≤ ρ ∧ ρ < 0.8) →
      (∑ i ∈ sharedReceiverF, sharedReceiverLoad i ≤
        ∑ j ∈ sharedReceiverS, residualCap (sharedReceiverCap ρ) 0 j) ∧
      ¬ ∃ q, IsLosslessRedistribution sharedReceiverAdj sharedReceiverS sharedReceiverF 0
        sharedReceiverLoad (sharedReceiverCap ρ) q) ∧
    ((0.8 ≤ ρ ∧ ρ < 1.2) →
      (∃ q, IsLosslessRedistribution sharedReceiverAdj sharedReceiverS sharedReceiverF 0
        sharedReceiverLoad (sharedReceiverCap ρ) q) ∧
      ¬ IsLosslessRedistribution sharedReceiverAdj sharedReceiverS sharedReceiverF 0
        sharedReceiverLoad (sharedReceiverCap ρ) sharedReceiverEqualRedist) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(sharedReceiver_aggregate_cap_iff ρ).mpr h1, ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(sharedReceiver_lossless_iff ρ).mpr h1, ?_⟩⟩
  · rw [sharedReceiver_lossless_iff]
    linarith
  · rw [sharedReceiver_equalRedist_lossless_iff]
    linarith

end SharedReceiverExample

end CascadingFailure
