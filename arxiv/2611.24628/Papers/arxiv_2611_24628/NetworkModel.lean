module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ujjwal Pratap and Christian A. Hans, "Capacity-Aware Redistribution Control for Mitigation of
Cascading Failures in Networks", arXiv:2611.24628 (v1), https://arxiv.org/abs/2611.24628.
Original paper copyright (c) 2026 Ujjwal Pratap and Christian A. Hans, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Network Model and Failure Dynamics

This module formalizes the network model, nominal load dynamics, topology-preserving matrix
update, and failed-load redistribution update for irreversible cascading failures in networks with
finite node capacities.

## Main declarations

- `CascadingFailure.newlyFailed`, `CascadingFailure.prevFailed`, `CascadingFailure.surviving`:
  the newly failed, previously failed, and surviving node subsets induced by active nodes, loads,
  and capacities.
- `CascadingFailure.nominalStep`: nominal load transfer `Pᵀ *ᵥ x` and total-load conservation
  for row-stochastic matrices.
- `CascadingFailure.outDegreeMatrix`, `CascadingFailure.outLaplacian`,
  `CascadingFailure.maxOutDegree`, `CascadingFailure.initialTransfer`: construction of the initial
  diffusion matrix `I - ε L` and conditions ensuring row and double stochasticity.
- `CascadingFailure.topologyUpdate`, `CascadingFailure.intermediateLoad`: unit-row-sum topology
  update `P⁺` at failure and the resulting intermediate load vector `P⁺ᵀ *ᵥ x`, illustrated
  on a three-node complete graph.
- `CascadingFailure.activeReceivers`, `CascadingFailure.receiverSources`,
  `CascadingFailure.IsFailedLoadBalanced`, `CascadingFailure.stateUpdate`,
  `CascadingFailure.phiVec`: admissible redistribution neighborhoods, failed-load balance, and
  state update with additive perturbation representation.
- `CascadingFailure.IsIsolatedOff`: trajectory-level isolation invariant preserved by
  `topologyUpdate` along cascade steps.

## Source correspondence

Formalizes Section 2 (`sections/problem_formulation.tex`, `arXiv:2611.24628v1`):
- `\label{eq:failure-set}` (`newlyFailed`), `\label{eq:previous-set}` (`prevFailed`)
- `\label{eq:nominal-phi}` (`nominalStep`), `\label{eq:nominal-conservation}` (`sum_nominalStep_eq`)
- `\label{eq:initial-transition}` (`initialTransfer`, `initialTransfer_mem_rowStochastic`)
- `\label{eq:p-zero-column}`–`\label{eq:p-failed}` (`topologyUpdate`),
  `\label{eq:xhat}` (`intermediateLoad`)
- `\label{eq:three-node-update}` (`threeNodeCompleteUpdate`)
- `\label{eq:active-neighbors}` (`activeReceivers`),
  `\label{eq:failed-balance}` (`IsFailedLoadBalanced`)
- `\label{eq:survivor-state}`–`\label{eq:failed-state}` (`stateUpdate`),
  `\label{eq:phi-meaning}` (`phiVec`, `stateUpdate_eq_add_phiVec`)

## Formalization notes

None.
-/

@[expose] public section

namespace CascadingFailure

open Finset Matrix

/-! ### Active, newly failed, previously failed, and surviving node sets -/

section NodeSets

variable {V : Type*}

/-- The set of newly failed nodes in `A_set`, namely active nodes whose load `x i` strictly
exceeds their capacity `c i`. -/
noncomputable def newlyFailed (A_set : Finset V) (x c : V → ℝ) : Finset V :=
  A_set.filter (fun i ↦ c i < x i)

theorem newlyFailed_def (A_set : Finset V) (x c : V → ℝ) :
    newlyFailed A_set x c = A_set.filter (fun i ↦ c i < x i) :=
  rfl

@[simp, grind =]
theorem mem_newlyFailed {A_set : Finset V} {x c : V → ℝ} {i : V} :
    i ∈ newlyFailed A_set x c ↔ i ∈ A_set ∧ c i < x i :=
  Finset.mem_filter

theorem newlyFailed_subset (A_set : Finset V) (x c : V → ℝ) :
    newlyFailed A_set x c ⊆ A_set :=
  Finset.filter_subset _ _

/-- The set of newly failed nodes is empty iff no active node exceeds its capacity. -/
theorem newlyFailed_eq_empty_iff {A_set : Finset V} {x c : V → ℝ} :
    newlyFailed A_set x c = ∅ ↔ ∀ i ∈ A_set, x i ≤ c i := by
  simp [Finset.eq_empty_iff_forall_notMem]

section Decidable

variable [DecidableEq V]

/-- The set of surviving nodes after removing newly failed nodes from `A_set`. -/
noncomputable def surviving (A_set : Finset V) (x c : V → ℝ) : Finset V :=
  A_set \ newlyFailed A_set x c

theorem surviving_def (A_set : Finset V) (x c : V → ℝ) :
    surviving A_set x c = A_set \ newlyFailed A_set x c :=
  rfl

@[simp, grind =]
theorem mem_surviving {A_set : Finset V} {x c : V → ℝ} {i : V} :
    i ∈ surviving A_set x c ↔ i ∈ A_set ∧ x i ≤ c i := by
  simp only [surviving, Finset.mem_sdiff, mem_newlyFailed, not_and, not_lt]
  exact ⟨fun ⟨hA, h⟩ ↦ ⟨hA, h hA⟩, fun ⟨hA, h⟩ ↦ ⟨hA, fun _ ↦ h⟩⟩

theorem surviving_subset (A_set : Finset V) (x c : V → ℝ) :
    surviving A_set x c ⊆ A_set :=
  Finset.sdiff_subset

/-- Surviving and newly failed nodes are disjoint. -/
theorem disjoint_surviving_newlyFailed (A_set : Finset V) (x c : V → ℝ) :
    Disjoint (surviving A_set x c) (newlyFailed A_set x c) :=
  disjoint_sdiff_self_left

/-- Surviving and newly failed nodes partition the active set `A_set`. -/
@[simp, grind =]
theorem surviving_union_newlyFailed (A_set : Finset V) (x c : V → ℝ) :
    surviving A_set x c ∪ newlyFailed A_set x c = A_set :=
  Finset.sdiff_union_of_subset (newlyFailed_subset A_set x c)

/-- When no active node fails, the surviving set equals `A_set`. -/
theorem surviving_eq_self_of_newlyFailed_eq_empty {A_set : Finset V} {x c : V → ℝ}
    (hF : newlyFailed A_set x c = ∅) :
    surviving A_set x c = A_set := by
  simp [surviving, hF]

end Decidable

section Fintype

variable [Fintype V] [DecidableEq V]

/-- The set of previously failed nodes, defined as the complement of the active set `A_set`. -/
def prevFailed (A_set : Finset V) : Finset V :=
  A_setᶜ

theorem prevFailed_def (A_set : Finset V) : prevFailed A_set = A_setᶜ :=
  rfl

@[simp, grind =]
theorem mem_prevFailed {A_set : Finset V} {i : V} :
    i ∈ prevFailed A_set ↔ i ∉ A_set :=
  Finset.mem_compl

@[simp]
theorem prevFailed_univ : prevFailed (Finset.univ : Finset V) = ∅ := by
  simp [prevFailed]

/-- Surviving nodes and previously failed nodes are disjoint. -/
theorem disjoint_surviving_prevFailed (A_set : Finset V) (x c : V → ℝ) :
    Disjoint (surviving A_set x c) (prevFailed A_set) :=
  (disjoint_compl_right).mono_left (surviving_subset A_set x c)

/-- Newly failed nodes and previously failed nodes are disjoint. -/
theorem disjoint_newlyFailed_prevFailed (A_set : Finset V) (x c : V → ℝ) :
    Disjoint (newlyFailed A_set x c) (prevFailed A_set) :=
  (disjoint_compl_right).mono_left (newlyFailed_subset A_set x c)

/-- The previously failed set at the next step is the union of previously and newly failed nodes. -/
theorem prevFailed_surviving (A_set : Finset V) (x c : V → ℝ) :
    prevFailed (surviving A_set x c) = newlyFailed A_set x c ∪ prevFailed A_set := by
  ext i
  simp only [mem_prevFailed, mem_surviving, Finset.mem_union, mem_newlyFailed]
  by_cases hA : i ∈ A_set <;> simp [hA, not_le]

/-- Newly failed and previously failed nodes together form the complement of surviving nodes. -/
theorem newlyFailed_union_prevFailed (A_set : Finset V) (x c : V → ℝ) :
    newlyFailed A_set x c ∪ prevFailed A_set = (surviving A_set x c)ᶜ :=
  (prevFailed_surviving A_set x c).symm

/-- Surviving, newly failed, and previously failed nodes partition the full vertex set. -/
theorem surviving_union_newlyFailed_union_prevFailed (A_set : Finset V) (x c : V → ℝ) :
    surviving A_set x c ∪ newlyFailed A_set x c ∪ prevFailed A_set = Finset.univ := by
  rw [surviving_union_newlyFailed, prevFailed_def, Finset.union_compl]

end Fintype

end NodeSets

/-! ### Nominal load dynamics and conservation -/

section NominalDynamics

variable {V : Type*} [Fintype V]

/-- Nominal failure-free load update `Pᵀ *ᵥ x` for a load-transfer matrix `P`. -/
def nominalStep (P : Matrix V V ℝ) (x : V → ℝ) : V → ℝ :=
  Pᵀ *ᵥ x

theorem nominalStep_def (P : Matrix V V ℝ) (x : V → ℝ) :
    nominalStep P x = Pᵀ *ᵥ x :=
  rfl

@[simp, grind =]
theorem nominalStep_apply (P : Matrix V V ℝ) (x : V → ℝ) (j : V) :
    nominalStep P x j = ∑ i, P i j * x i := by
  simp [nominalStep, Matrix.mulVec, dotProduct]

/-- For any row-stochastic matrix `P`, the nominal load update preserves the total load. -/
theorem sum_nominalStep_eq [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) (x : V → ℝ) :
    ∑ j, nominalStep P x j = ∑ i, x i := by
  rw [nominalStep_def]
  exact Matrix.sum_mulVec_of_mem_colStochastic
    (Matrix.transpose_mem_colStochastic_iff_mem_rowStochastic.mpr hP)

/-- Entrywise nonnegativity of `P` and `x` guarantees nonnegativity of `nominalStep P x`. -/
theorem nonneg_nominalStep {P : Matrix V V ℝ} (hP : ∀ i j, 0 ≤ P i j) {x : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) (j : V) :
    0 ≤ nominalStep P x j := by
  rw [nominalStep_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP i j) (hx i)

end NominalDynamics

/-! ### Initial diffusion transfer matrix -/

section InitialTransfer

variable {V : Type*} [Fintype V]

section Decidable

variable [DecidableEq V]

/-- Out-degree diagonal matrix `D = diag(A *ᵥ 1)` of a weighted adjacency matrix `A`. -/
def outDegreeMatrix (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (A *ᵥ 1)

theorem outDegreeMatrix_def (A : Matrix V V ℝ) :
    outDegreeMatrix A = Matrix.diagonal (A *ᵥ 1) :=
  rfl

@[simp, grind =]
theorem outDegreeMatrix_apply (A : Matrix V V ℝ) (i j : V) :
    outDegreeMatrix A i j = if i = j then ∑ k, A i k else 0 := by
  simp [outDegreeMatrix, Matrix.diagonal_apply, Matrix.mulVec, dotProduct]

/-- The out-degree matrix is symmetric. -/
theorem outDegreeMatrix_transpose (A : Matrix V V ℝ) :
    (outDegreeMatrix A)ᵀ = outDegreeMatrix A := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- Out-degree Laplacian `L = D - A` of a weighted adjacency matrix `A`. -/
def outLaplacian (A : Matrix V V ℝ) : Matrix V V ℝ :=
  outDegreeMatrix A - A

theorem outLaplacian_def (A : Matrix V V ℝ) :
    outLaplacian A = outDegreeMatrix A - A :=
  rfl

@[simp, grind =]
theorem outLaplacian_apply (A : Matrix V V ℝ) (i j : V) :
    outLaplacian A i j = (if i = j then ∑ k, A i k else 0) - A i j := by
  simp [outLaplacian]

/-- Every row of the out-degree Laplacian sums to zero. -/
theorem sum_row_outLaplacian (A : Matrix V V ℝ) (i : V) :
    ∑ j, outLaplacian A i j = 0 := by
  simp [outLaplacian_apply, Finset.sum_sub_distrib]

/-- Multiplying the out-degree Laplacian on the right by the all-ones vector gives zero. -/
theorem outLaplacian_mulVec_one (A : Matrix V V ℝ) :
    outLaplacian A *ᵥ 1 = 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Symmetry of `A` implies symmetry of `outLaplacian A`. -/
theorem outLaplacian_transpose {A : Matrix V V ℝ} (hAsym : Aᵀ = A) :
    (outLaplacian A)ᵀ = outLaplacian A := by
  rw [outLaplacian_def, Matrix.transpose_sub, outDegreeMatrix_transpose, hAsym]

end Decidable

/-- Maximum weighted out-degree `d_max = max_{i ∈ V} ∑_{j ∈ V} A i j` on a nonempty vertex
set. -/
def maxOutDegree [Nonempty V] (A : Matrix V V ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, A i j)

theorem maxOutDegree_def [Nonempty V] (A : Matrix V V ℝ) :
    maxOutDegree A = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, A i j) :=
  rfl

/-- Every row sum of `A` is bounded above by `maxOutDegree A`. -/
theorem sum_row_le_maxOutDegree [Nonempty V] (A : Matrix V V ℝ) (i : V) :
    ∑ j, A i j ≤ maxOutDegree A :=
  Finset.le_sup' (fun k ↦ ∑ j, A k j) (Finset.mem_univ i)

/-- For a nonnegative matrix `A`, `maxOutDegree A` is nonnegative. -/
theorem nonneg_maxOutDegree [Nonempty V] {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ maxOutDegree A := by
  obtain ⟨i⟩ := ‹Nonempty V›
  exact le_trans (Finset.sum_nonneg fun j _ ↦ hA i j) (sum_row_le_maxOutDegree A i)

/-- If `A` is nonnegative and `maxOutDegree A = 0`, then every entry of `A` is zero. -/
theorem eq_zero_of_maxOutDegree_eq_zero [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hmax : maxOutDegree A = 0) (i j : V) :
    A i j = 0 := by
  have hsum_le : ∑ k, A i k ≤ 0 := by
    calc
      ∑ k, A i k ≤ maxOutDegree A := sum_row_le_maxOutDegree A i
      _ = 0 := hmax
  have hsum_eq : ∑ k, A i k = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun k _ ↦ hA i k)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hA i k).mp hsum_eq j (Finset.mem_univ j)

/-- For a nonnegative matrix `A`, `maxOutDegree A = 0` iff `A = 0`. -/
theorem maxOutDegree_eq_zero_iff [Nonempty V] {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    maxOutDegree A = 0 ↔ A = 0 := by
  constructor
  · intro hmax
    ext i j
    exact eq_zero_of_maxOutDegree_eq_zero hA hmax i j
  · rintro rfl
    simp [maxOutDegree]

section Transfer

variable [DecidableEq V]

/-- Initial diffusion load-transfer matrix `P(0) = I - ε L`, where `L = outLaplacian A`. -/
def initialTransfer (A : Matrix V V ℝ) (ε : ℝ) : Matrix V V ℝ :=
  1 - ε • outLaplacian A

theorem initialTransfer_def (A : Matrix V V ℝ) (ε : ℝ) :
    initialTransfer A ε = 1 - ε • outLaplacian A :=
  rfl

@[simp, grind =]
theorem initialTransfer_apply_same (A : Matrix V V ℝ) (ε : ℝ) (i : V) :
    initialTransfer A ε i i = 1 - ε * (∑ k, A i k - A i i) := by
  simp [initialTransfer]

@[simp, grind =]
theorem initialTransfer_apply_of_ne (A : Matrix V V ℝ) (ε : ℝ) {i j : V} (hne : i ≠ j) :
    initialTransfer A ε i j = ε * A i j := by
  simp [initialTransfer, Matrix.one_apply_ne hne, hne]

/-- Symmetry of `A` implies symmetry of `initialTransfer A ε`. -/
theorem initialTransfer_transpose {A : Matrix V V ℝ} (hAsym : Aᵀ = A) (ε : ℝ) :
    (initialTransfer A ε)ᵀ = initialTransfer A ε := by
  rw [initialTransfer_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    outLaplacian_transpose hAsym]

/-- When `A` is nonnegative and `maxOutDegree A = 0`, `initialTransfer A ε` equals the identity
matrix `1`. -/
theorem initialTransfer_eq_one_of_maxOutDegree_eq_zero [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hmax : maxOutDegree A = 0) (ε : ℝ) :
    initialTransfer A ε = 1 := by
  have hA0 : A = 0 := (maxOutDegree_eq_zero_iff hA).mp hmax
  ext i j
  by_cases h : i = j
  · subst h
    simp [hA0]
  · simp [h, hA0]

/-- The initial diffusion matrix `I - ε L` is row stochastic whenever `A` is nonnegative,
`0 ≤ ε`, and `ε * ∑ j, A i j ≤ 1` for every node `i`. -/
theorem initialTransfer_mem_rowStochastic {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 ≤ ε) (hbound : ∀ i, ε * (∑ j, A i j) ≤ 1) :
    initialTransfer A ε ∈ Matrix.rowStochastic ℝ V := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [initialTransfer_apply_same]
      have hsub : ∑ k, A i k - A i i ≤ ∑ k, A i k := sub_le_self _ (hA i i)
      have hmul : ε * (∑ k, A i k - A i i) ≤ ε * ∑ k, A i k :=
        mul_le_mul_of_nonneg_left hsub hε
      linarith [hbound i]
    · rw [initialTransfer_apply_of_ne A ε hij]
      exact mul_nonneg hε (hA i j)
  · rw [initialTransfer_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      outLaplacian_mulVec_one, smul_zero, sub_zero]

/-- On a nonempty graph with `0 < maxOutDegree A`, taking `0 ≤ ε ≤ 1 / maxOutDegree A` ensures
`initialTransfer A ε` is row stochastic. -/
theorem initialTransfer_mem_rowStochastic_of_le_inv_maxOutDegree [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hmax : 0 < maxOutDegree A) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / maxOutDegree A) :
    initialTransfer A ε ∈ Matrix.rowStochastic ℝ V := by
  refine initialTransfer_mem_rowStochastic hA hε0 fun i ↦ ?_
  calc
    ε * ∑ j, A i j ≤ ε * maxOutDegree A :=
      mul_le_mul_of_nonneg_left (sum_row_le_maxOutDegree A i) hε0
    _ ≤ (1 / maxOutDegree A) * maxOutDegree A :=
      mul_le_mul_of_nonneg_right hε1 hmax.le
    _ = 1 := one_div_mul_cancel hmax.ne'

/-- If in addition `A` is symmetric (`Aᵀ = A`), then `initialTransfer A ε` is doubly
stochastic. -/
theorem initialTransfer_mem_doublyStochastic {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAsym : Aᵀ = A) {ε : ℝ} (hε : 0 ≤ ε) (hbound : ∀ i, ε * (∑ j, A i j) ≤ 1) :
    initialTransfer A ε ∈ _root_.doublyStochastic ℝ V := by
  rw [_root_.mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic]
  have hrow : initialTransfer A ε ∈ Matrix.rowStochastic ℝ V :=
    initialTransfer_mem_rowStochastic hA hε hbound
  refine ⟨hrow, ?_⟩
  rw [← Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic,
    initialTransfer_transpose hAsym]
  exact hrow

/-- On a nonempty undirected graph (`Aᵀ = A`) with `0 < maxOutDegree A`, taking
`0 ≤ ε ≤ 1 / maxOutDegree A` ensures `initialTransfer A ε` is doubly stochastic. -/
theorem initialTransfer_mem_doublyStochastic_of_le_inv_maxOutDegree [Nonempty V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAsym : Aᵀ = A) (hmax : 0 < maxOutDegree A)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / maxOutDegree A) :
    initialTransfer A ε ∈ _root_.doublyStochastic ℝ V := by
  rw [_root_.mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic]
  have hrow := initialTransfer_mem_rowStochastic_of_le_inv_maxOutDegree hA hmax hε0 hε1
  refine ⟨hrow, ?_⟩
  rw [← Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic,
    initialTransfer_transpose hAsym]
  exact hrow

end Transfer

end InitialTransfer

/-! ### Topology update at failure and intermediate load -/

section TopologyUpdate

variable {V : Type*}

/-- Topology-updated load-transfer matrix `P⁺` for surviving set `S` and newly failed set `F`.
Surviving rows zero out entries outside `S` and absorb weights to `F` into their diagonal, while
non-surviving rows become identity rows. -/
def topologyUpdate [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i ∈ S then
      if j ∈ S then
        if j = i then P i i + ∑ l ∈ F, P i l else P i j
      else 0
    else if j = i then 1 else 0

theorem topologyUpdate_def [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V) :
    topologyUpdate P S F =
      Matrix.of fun i j ↦
        if i ∈ S then
          if j ∈ S then
            if j = i then P i i + ∑ l ∈ F, P i l else P i j
          else 0
        else if j = i then 1 else 0 :=
  rfl

theorem topologyUpdate_apply [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V) (i j : V) :
    topologyUpdate P S F i j =
      if i ∈ S then
        if j ∈ S then
          if j = i then P i i + ∑ l ∈ F, P i l else P i j
        else 0
      else if j = i then 1 else 0 :=
  rfl

@[simp, grind =]
theorem topologyUpdate_apply_surviving_diag [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V)
    {i : V} (hi : i ∈ S) :
    topologyUpdate P S F i i = P i i + ∑ l ∈ F, P i l := by
  simp [topologyUpdate, hi]

@[simp, grind =]
theorem topologyUpdate_apply_surviving_offDiag [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V)
    {i j : V} (hi : i ∈ S) (hj : j ∈ S) (hne : j ≠ i) :
    topologyUpdate P S F i j = P i j := by
  simp [topologyUpdate, hi, hj, hne]

@[simp, grind =]
theorem topologyUpdate_apply_surviving_not_mem [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V)
    {i j : V} (hi : i ∈ S) (hj : j ∉ S) :
    topologyUpdate P S F i j = 0 := by
  simp [topologyUpdate, hi, hj]

@[simp, grind =]
theorem topologyUpdate_apply_not_mem_diag [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V)
    {i : V} (hi : i ∉ S) :
    topologyUpdate P S F i i = 1 := by
  simp [topologyUpdate, hi]

@[simp, grind =]
theorem topologyUpdate_apply_not_mem_offDiag [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V)
    {i j : V} (hi : i ∉ S) (hne : j ≠ i) :
    topologyUpdate P S F i j = 0 := by
  simp [topologyUpdate, hi, hne]

theorem topologyUpdate_apply_not_mem [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V)
    {i : V} (hi : i ∉ S) (j : V) :
    topologyUpdate P S F i j = if j = i then 1 else 0 := by
  simp [topologyUpdate, hi]

/-- Every column `j ∉ S` of `topologyUpdate P S F` equals the corresponding identity column. -/
theorem topologyUpdate_col_not_mem [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V) {j : V}
    (hj : j ∉ S) (i : V) :
    topologyUpdate P S F i j = if j = i then 1 else 0 := by
  by_cases hi : i ∈ S
  · have hne : j ≠ i := fun h ↦ hj (h ▸ hi)
    simp [hi, hj, hne]
  · exact topologyUpdate_apply_not_mem P S F hi j

/-- Off-diagonal entries in non-surviving columns `j ∉ S` vanish. -/
theorem topologyUpdate_col_not_mem_of_ne [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V)
    {i j : V} (hj : j ∉ S) (hne : i ≠ j) :
    topologyUpdate P S F i j = 0 := by
  simp [topologyUpdate_col_not_mem P S F hj i, hne.symm]

/-- Intermediate load vector `xhat = (P⁺)ᵀ *ᵥ x` computed after the topology update and before
failed-load redistribution. -/
def intermediateLoad [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V)
    (x : V → ℝ) : V → ℝ :=
  (topologyUpdate P S F)ᵀ *ᵥ x

theorem intermediateLoad_def [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V)
    (x : V → ℝ) :
    intermediateLoad P S F x = (topologyUpdate P S F)ᵀ *ᵥ x :=
  rfl

@[simp, grind =]
theorem intermediateLoad_apply [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V)
    (x : V → ℝ) (j : V) :
    intermediateLoad P S F x j = ∑ i, topologyUpdate P S F i j * x i := by
  simp [intermediateLoad, Matrix.mulVec, dotProduct]

/-- On every non-surviving node `j ∉ S`, the intermediate load equals `x j`. -/
theorem intermediateLoad_not_mem [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V)
    (x : V → ℝ) {j : V} (hj : j ∉ S) :
    intermediateLoad P S F x j = x j := by
  rw [intermediateLoad_apply]
  simp [topologyUpdate_col_not_mem P S F hj]

end TopologyUpdate

/-! ### Three-node complete graph example -/

section ThreeNodeExample

/-- Unweighted adjacency matrix of the three-node complete graph on `Fin 3`. -/
def threeNodeAdj : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Updated matrix `P⁺ = (1/3) • [[2,0,1],[0,3,0],[1,0,2]]` after node `1` (the middle node)
fails in the three-node complete graph with `ε = 1/3`. -/
noncomputable def threeNodeTargetP : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • Matrix.of fun i j ↦
    if i = j then (if i = 1 then 3 else 2) else if i = 1 ∨ j = 1 then 0 else 1

/-- Naive row--column deletion matrix `P^{naive} = (1/3) • [[1,0,1],[0,3,0],[1,0,1]]` for
comparison on the three-node complete graph. -/
noncomputable def threeNodeNaiveP : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • Matrix.of fun i j ↦
    if i = 1 then (if j = 1 then 3 else 0) else if j = 1 then 0 else 1

/-- On the three-node complete graph with `ε = 1/3` and failure of node `1` (`S = {0, 2}`,
`F = {1}`), `topologyUpdate` produces `P⁺ = (1/3) • [[2,0,1],[0,3,0],[1,0,2]]` and preserves
unit row sums, whereas naive deletion reduces surviving row sums to `2/3` and loses
`(x 0 + x 2) / 3` total load under nominal transfers. -/
theorem threeNodeCompleteUpdate :
    let P0 := initialTransfer threeNodeAdj (1 / 3)
    let S : Finset (Fin 3) := {0, 2}
    let F : Finset (Fin 3) := {1}
    let Pplus := topologyUpdate P0 S F
    Pplus = threeNodeTargetP ∧
      Pplus ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      (∀ i ∈ S, ∑ j, threeNodeNaiveP i j = 2 / 3) ∧
      (∀ x : Fin 3 → ℝ,
        ∑ i, (threeNodeNaivePᵀ *ᵥ x) i = ∑ i, x i - (x 0 + x 2) / 3) := by
  intro P0 S F Pplus
  have hPplus : Pplus = threeNodeTargetP := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pplus, P0, threeNodeTargetP, threeNodeAdj, topologyUpdate, S, F,
        Fin.sum_univ_three] <;>
      norm_num
  refine ⟨hPplus, ?_, ?_, ?_⟩
  · rw [hPplus, Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [threeNodeTargetP]
    · fin_cases i <;> simp [threeNodeTargetP, Fin.sum_univ_three] <;> norm_num
  · intro i hi
    fin_cases i
    · simp [threeNodeNaiveP, Fin.sum_univ_three]
      norm_num
    · simp [S] at hi
    · simp [threeNodeNaiveP, Fin.sum_univ_three]
      norm_num
  · intro x
    simp [threeNodeNaiveP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

end ThreeNodeExample

/-! ### Failed-load redistribution and state update -/

section Redistribution

variable {V : Type*}

/-- Active receiving neighbors `N_i(k) = {j ∈ S : adj i j}` of node `i` inside surviving set
`S`. -/
def activeReceivers (adj : V → V → Prop) [DecidableRel adj] (S : Finset V) (i : V) : Finset V :=
  S.filter (adj i ·)

theorem activeReceivers_def (adj : V → V → Prop) [DecidableRel adj] (S : Finset V) (i : V) :
    activeReceivers adj S i = S.filter (adj i ·) :=
  rfl

@[simp, grind =]
theorem mem_activeReceivers {adj : V → V → Prop} [DecidableRel adj] {S : Finset V} {i j : V} :
    j ∈ activeReceivers adj S i ↔ j ∈ S ∧ adj i j :=
  Finset.mem_filter

theorem activeReceivers_subset (adj : V → V → Prop) [DecidableRel adj] (S : Finset V) (i : V) :
    activeReceivers adj S i ⊆ S :=
  Finset.filter_subset _ _

/-- In a simple graph, no node belongs to its own active receiving-neighbor set. -/
theorem not_mem_activeReceivers_self (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (i : V) :
    i ∉ activeReceivers G.Adj S i := by
  simp

/-- Newly failed source neighbors `L_j(k) = {i ∈ F : adj i j}` that can transfer load to `j`. -/
def receiverSources (adj : V → V → Prop) [DecidableRel adj] (F : Finset V) (j : V) : Finset V :=
  F.filter (fun i ↦ adj i j)

theorem receiverSources_def (adj : V → V → Prop) [DecidableRel adj] (F : Finset V) (j : V) :
    receiverSources adj F j = F.filter (fun i ↦ adj i j) :=
  rfl

@[simp, grind =]
theorem mem_receiverSources {adj : V → V → Prop} [DecidableRel adj] {F : Finset V} {i j : V} :
    i ∈ receiverSources adj F j ↔ i ∈ F ∧ adj i j :=
  Finset.mem_filter

theorem receiverSources_subset (adj : V → V → Prop) [DecidableRel adj] (F : Finset V) (j : V) :
    receiverSources adj F j ⊆ F :=
  Finset.filter_subset _ _

/-- For `i ∈ F` and `j ∈ S`, `j` is an active receiver of `i` iff `i` is a receiver source of
`j`. -/
theorem mem_activeReceivers_iff_mem_receiverSources {adj : V → V → Prop} [DecidableRel adj]
    {S F : Finset V} {i j : V} (hi : i ∈ F) (hj : j ∈ S) :
    j ∈ activeReceivers adj S i ↔ i ∈ receiverSources adj F j := by
  simp [hi, hj]

/-- Compatibility with `SimpleGraph`: for `i ∈ F` and `j ∈ S`, `j ∈ activeReceivers G.Adj S i`
iff `i ∈ receiverSources G.Adj F j`, equivalently `G.Adj j i`. -/
theorem mem_activeReceivers_iff_mem_receiverSources_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    {S F : Finset V} {i j : V} (hi : i ∈ F) (hj : j ∈ S) :
    (j ∈ activeReceivers G.Adj S i ↔ i ∈ receiverSources G.Adj F j) ∧
      (j ∈ activeReceivers G.Adj S i ↔ G.Adj j i) := by
  refine ⟨mem_activeReceivers_iff_mem_receiverSources hi hj, ?_⟩
  simp [hj, G.adj_comm]

/-- Double-sum interchange between `activeReceivers` over `F` and `receiverSources` over `S`. -/
theorem sum_activeReceivers_eq_sum_receiverSources (adj : V → V → Prop) [DecidableRel adj]
    (S F : Finset V) (q : V → V → ℝ) :
    ∑ i ∈ F, ∑ j ∈ activeReceivers adj S i, q i j =
      ∑ j ∈ S, ∑ i ∈ receiverSources adj F j, q i j := by
  classical
  simp only [activeReceivers, receiverSources, Finset.sum_filter]
  rw [Finset.sum_comm]

/-- Failed-load balance condition: redistribution flows `q` and unserved loads `s` are
nonnegative, and every newly failed node `i ∈ F` satisfies `∑ j ∈ N_i, q i j + s i = x i`. -/
def IsFailedLoadBalanced (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x : V → ℝ) (q : V → V → ℝ) (s : V → ℝ) : Prop :=
  (∀ i j, 0 ≤ q i j) ∧ (∀ i, 0 ≤ s i) ∧
    (∀ i ∈ F, ∑ j ∈ activeReceivers adj S i, q i j + s i = x i)

theorem isFailedLoadBalanced_def (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x : V → ℝ) (q : V → V → ℝ) (s : V → ℝ) :
    IsFailedLoadBalanced adj S F x q s ↔
      (∀ i j, 0 ≤ q i j) ∧ (∀ i, 0 ≤ s i) ∧
        (∀ i ∈ F, ∑ j ∈ activeReceivers adj S i, q i j + s i = x i) :=
  Iff.rfl

theorem IsFailedLoadBalanced.q_nonneg {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {x : V → ℝ} {q : V → V → ℝ} {s : V → ℝ} (h : IsFailedLoadBalanced adj S F x q s) :
    ∀ i j, 0 ≤ q i j :=
  h.1

theorem IsFailedLoadBalanced.s_nonneg {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {x : V → ℝ} {q : V → V → ℝ} {s : V → ℝ} (h : IsFailedLoadBalanced adj S F x q s) :
    ∀ i, 0 ≤ s i :=
  h.2.1

theorem IsFailedLoadBalanced.balance {adj : V → V → Prop} [DecidableRel adj] {S F : Finset V}
    {x : V → ℝ} {q : V → V → ℝ} {s : V → ℝ} (h : IsFailedLoadBalanced adj S F x q s)
    {i : V} (hi : i ∈ F) :
    ∑ j ∈ activeReceivers adj S i, q i j + s i = x i :=
  h.2.2 i hi

/-- Next-step load vector after failed-load redistribution: surviving nodes add incoming
redistribution flows to `xhat j`, while non-surviving nodes are set to zero. -/
def stateUpdate [DecidableEq V] (xhat : V → ℝ) (adj : V → V → Prop) [DecidableRel adj]
    (S F : Finset V) (q : V → V → ℝ) (j : V) : ℝ :=
  if j ∈ S then xhat j + ∑ i ∈ receiverSources adj F j, q i j else 0

theorem stateUpdate_def [DecidableEq V] (xhat : V → ℝ) (adj : V → V → Prop)
    [DecidableRel adj] (S F : Finset V) (q : V → V → ℝ) (j : V) :
    stateUpdate xhat adj S F q j =
      if j ∈ S then xhat j + ∑ i ∈ receiverSources adj F j, q i j else 0 :=
  rfl

@[simp, grind =]
theorem stateUpdate_apply_mem [DecidableEq V] (xhat : V → ℝ) (adj : V → V → Prop)
    [DecidableRel adj] (S F : Finset V) (q : V → V → ℝ) {j : V} (hj : j ∈ S) :
    stateUpdate xhat adj S F q j = xhat j + ∑ i ∈ receiverSources adj F j, q i j := by
  simp [stateUpdate, hj]

@[simp, grind =]
theorem stateUpdate_apply_not_mem [DecidableEq V] (xhat : V → ℝ) (adj : V → V → Prop)
    [DecidableRel adj] (S F : Finset V) (q : V → V → ℝ) {j : V} (hj : j ∉ S) :
    stateUpdate xhat adj S F q j = 0 := by
  simp [stateUpdate, hj]

/-- Additive perturbation vector `φ` representing failed-load removals and redistribution. -/
def phiVec [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x : V → ℝ) (q : V → V → ℝ) (j : V) : ℝ :=
  if j ∈ S then ∑ i ∈ receiverSources adj F j, q i j
  else if j ∈ F then -x j
  else 0

theorem phiVec_def [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V)
    (x : V → ℝ) (q : V → V → ℝ) (j : V) :
    phiVec adj S F x q j =
      if j ∈ S then ∑ i ∈ receiverSources adj F j, q i j
      else if j ∈ F then -x j
      else 0 :=
  rfl

@[simp, grind =]
theorem phiVec_apply_mem [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (S F : Finset V) (x : V → ℝ) (q : V → V → ℝ) {j : V} (hj : j ∈ S) :
    phiVec adj S F x q j = ∑ i ∈ receiverSources adj F j, q i j := by
  simp [phiVec, hj]

@[simp, grind =]
theorem phiVec_apply_failed [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (S F : Finset V) (x : V → ℝ) (q : V → V → ℝ) {j : V} (hjS : j ∉ S) (hjF : j ∈ F) :
    phiVec adj S F x q j = -x j := by
  simp [phiVec, hjS, hjF]

@[simp, grind =]
theorem phiVec_apply_prevFailed [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (S F : Finset V) (x : V → ℝ) (q : V → V → ℝ) {j : V} (hjS : j ∉ S) (hjF : j ∉ F) :
    phiVec adj S F x q j = 0 := by
  simp [phiVec, hjS, hjF]

/-- When no node fails (`F = ∅`), the perturbation vector `φ` vanishes identically. -/
@[simp]
theorem phiVec_empty [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (S : Finset V)
    (x : V → ℝ) (q : V → V → ℝ) :
    phiVec adj S ∅ x q = 0 := by
  ext j
  by_cases hj : j ∈ S <;> simp [phiVec, hj, receiverSources]

/-- Equivalence between `stateUpdate` and the additive form `P⁺ᵀ *ᵥ x + φ` when previously
failed nodes (outside `S ∪ F`) carry zero load. -/
theorem stateUpdate_eq_add_phiVec [Fintype V] [DecidableEq V] (P : Matrix V V ℝ)
    (adj : V → V → Prop) [DecidableRel adj] (S F : Finset V) (x : V → ℝ)
    (q : V → V → ℝ) (hx : ∀ i ∉ S ∪ F, x i = 0) :
    stateUpdate (intermediateLoad P S F x) adj S F q =
      intermediateLoad P S F x + phiVec adj S F x q := by
  ext j
  by_cases hjS : j ∈ S
  · simp [hjS]
  · by_cases hjF : j ∈ F
    · simp only [Pi.add_apply, stateUpdate_apply_not_mem _ adj S F q hjS,
        phiVec_apply_failed adj S F x q hjS hjF]
      rw [intermediateLoad_not_mem P S F x hjS]
      ring
    · have hjR : j ∉ S ∪ F := by simp [hjS, hjF]
      simp only [Pi.add_apply, stateUpdate_apply_not_mem _ adj S F q hjS,
        phiVec_apply_prevFailed adj S F x q hjS hjF]
      rw [intermediateLoad_not_mem P S F x hjS, hx j hjR, add_zero]

end Redistribution

/-! ### Trajectory isolation invariant and failure-free reduction -/

section TrajectoryIsolation

variable {V : Type*}

/-- Matrix isolation off an active set `A_set`: active rows have zero entries outside `A_set`, and
inactive rows equal the corresponding identity rows. -/
def IsIsolatedOff [DecidableEq V] (P : Matrix V V ℝ) (A_set : Finset V) : Prop :=
  (∀ i ∈ A_set, ∀ j ∉ A_set, P i j = 0) ∧
    (∀ i ∉ A_set, ∀ j, P i j = if j = i then 1 else 0)

theorem isIsolatedOff_def [DecidableEq V] (P : Matrix V V ℝ) (A_set : Finset V) :
    IsIsolatedOff P A_set ↔
      (∀ i ∈ A_set, ∀ j ∉ A_set, P i j = 0) ∧
        (∀ i ∉ A_set, ∀ j, P i j = if j = i then 1 else 0) :=
  Iff.rfl

/-- Every matrix isolates the empty complement of `Finset.univ`. -/
theorem isIsolatedOff_univ [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) :
    IsIsolatedOff P Finset.univ := by
  refine ⟨fun i _ j hj ↦ ?_, fun i hi _ ↦ ?_⟩
  · exact False.elim (hj (Finset.mem_univ j))
  · exact False.elim (hi (Finset.mem_univ i))

/-- Updating `P` via `topologyUpdate P S F` always isolates `Sᶜ`. -/
theorem isIsolatedOff_topologyUpdate [DecidableEq V] (P : Matrix V V ℝ) (S F : Finset V) :
    IsIsolatedOff (topologyUpdate P S F) S :=
  ⟨fun _ hi _ hj ↦ topologyUpdate_apply_surviving_not_mem P S F hi hj,
    fun _ hi j ↦ topologyUpdate_apply_not_mem P S F hi j⟩

/-- At a failure-free step (`F = ∅`) where `P` already isolates `Sᶜ`, `topologyUpdate` leaves
`P` unchanged. -/
theorem topologyUpdate_eq_self_of_empty [DecidableEq V] {P : Matrix V V ℝ} {S : Finset V}
    (hiso : IsIsolatedOff P S) :
    topologyUpdate P S ∅ = P := by
  ext i j
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · by_cases hji : j = i
      · subst hji
        simp [hi]
      · simp [hi, hj, hji]
    · rw [topologyUpdate_apply_surviving_not_mem P S ∅ hi hj]
      exact (hiso.1 i hi j hj).symm
  · rw [topologyUpdate_apply_not_mem P S ∅ hi j]
    exact (hiso.2 i hi j).symm

/-- At a failure-free step (`F = ∅`) where `P` isolates `Sᶜ`, the intermediate load reduces to
the nominal step `Pᵀ *ᵥ x`. -/
theorem intermediateLoad_eq_nominalStep_of_empty [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    {S : Finset V} (hiso : IsIsolatedOff P S) (x : V → ℝ) :
    intermediateLoad P S ∅ x = nominalStep P x := by
  rw [intermediateLoad_def, topologyUpdate_eq_self_of_empty hiso, nominalStep_def]

/-- At a failure-free step (`F = ∅`) where `P` isolates `Sᶜ` and inactive nodes carry zero load,
the full state update reduces to the nominal step `nominalStep P x`. -/
theorem stateUpdate_eq_nominalStep_of_empty [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    {S : Finset V} (adj : V → V → Prop) [DecidableRel adj] (x : V → ℝ) (q : V → V → ℝ)
    (hiso : IsIsolatedOff P S) (hx : ∀ i ∉ S, x i = 0) :
    stateUpdate (intermediateLoad P S ∅ x) adj S ∅ q = nominalStep P x := by
  rw [intermediateLoad_eq_nominalStep_of_empty hiso]
  ext j
  by_cases hj : j ∈ S
  · simp [hj, receiverSources]
  · simp only [stateUpdate_apply_not_mem _ adj S ∅ q hj, nominalStep_apply]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · rw [hiso.1 i hi j hj, zero_mul]
    · rw [hx i hi, mul_zero]

/-- Single-step preservation of matrix isolation and zero load on inactive nodes along a cascade
step. -/
theorem cascade_step_invariant [Fintype V] [DecidableEq V] (P : Matrix V V ℝ)
    (adj : V → V → Prop) [DecidableRel adj] (A_set : Finset V) (x c : V → ℝ)
    (q : V → V → ℝ) :
    let F := newlyFailed A_set x c
    let S := surviving A_set x c
    let P_next := topologyUpdate P S F
    let x_next := stateUpdate (intermediateLoad P S F x) adj S F q
    IsIsolatedOff P_next S ∧ ∀ i ∉ S, x_next i = 0 :=
  ⟨isIsolatedOff_topologyUpdate P _ _,
    fun _ hi ↦ stateUpdate_apply_not_mem _ adj _ _ q hi⟩

/-- Inductive preservation of `IsIsolatedOff (P k) (A_set k)` and zero inactive loads along any
discrete-time cascade trajectory initialized at `A_set 0 = Finset.univ`. -/
theorem cascade_trajectory_invariant [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (c : V → ℝ) (P : ℕ → Matrix V V ℝ) (A_set : ℕ → Finset V)
    (x : ℕ → V → ℝ) (q : ℕ → V → V → ℝ)
    (hA0 : A_set 0 = Finset.univ)
    (hA_succ : ∀ k, A_set (k + 1) = surviving (A_set k) (x k) c)
    (hP_succ : ∀ k,
      P (k + 1) = topologyUpdate (P k) (surviving (A_set k) (x k) c)
        (newlyFailed (A_set k) (x k) c))
    (hx_succ : ∀ k,
      x (k + 1) =
        stateUpdate (intermediateLoad (P k) (surviving (A_set k) (x k) c)
          (newlyFailed (A_set k) (x k) c) (x k))
          adj (surviving (A_set k) (x k) c) (newlyFailed (A_set k) (x k) c) (q k)) :
    ∀ k, IsIsolatedOff (P k) (A_set k) ∧ ∀ i ∉ A_set k, x k i = 0 := by
  intro k
  induction k with
  | zero =>
    rw [hA0]
    exact ⟨isIsolatedOff_univ (P 0), fun i hi ↦ False.elim (hi (Finset.mem_univ i))⟩
  | succ k _ =>
    rw [hA_succ k, hP_succ k, hx_succ k]
    exact cascade_step_invariant (P k) adj (A_set k) (x k) c (q k)

end TrajectoryIsolation

end CascadingFailure
