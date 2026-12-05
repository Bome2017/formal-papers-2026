module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenning Cai, Quanhui Zhu, "A General
   First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion",
   arXiv:2607.25427 (v1), https://arxiv.org/abs/2607.25427. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2607_25427.AuxiliaryDefs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Positivity

/-!
# First-Order Auxiliary-State Scheme, Diagrammatic Push-Forward Step, and Consistency

Formalization of the first-order numerical solver for linear non-Markovian quantum state
diffusion from Section 3.2, Appendix B, and Appendix C of Zhenning Cai and Quanhui Zhu, *A
General First- and
Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion* (`arXiv:2607.25427v1`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_25427.gridTime`, `Papers.arxiv_2607_25427.isFullFirstOrderConfig`,
  `Papers.arxiv_2607_25427.isFirstOrderConfig`,
  `Papers.arxiv_2607_25427.firstOrderConfigFinset`,
  `Papers.arxiv_2607_25427.firstOrderLevelFinset`.
* `Papers.arxiv_2607_25427.firstOrderFullMemoryOp`,
  `Papers.arxiv_2607_25427.firstOrderRetainedMemoryOp`,
  `Papers.arxiv_2607_25427.fullFirstOrderState`,
  `Papers.arxiv_2607_25427.retainedFirstOrderState`.
* `Papers.arxiv_2607_25427.firstOrderDiagramStep`,
  `Papers.arxiv_2607_25427.firstOrderDiagramStep_zero_outside`,
  `Papers.arxiv_2607_25427.retainedFirstOrderState_succ_eq_diagramStep`,
  `Papers.arxiv_2607_25427.thm_firstOrderDiagram_error`,
  `Papers.arxiv_2607_25427.firstOrder_example_step_two`.
* `Papers.arxiv_2607_25427.NmqsdRegularity.exists_fullFirstOrderState_bound`,
  `Papers.arxiv_2607_25427.firstOrderError`,
  `Papers.arxiv_2607_25427.firstOrderLevelError`,
  `Papers.arxiv_2607_25427.firstOrderDefect`,
  `Papers.arxiv_2607_25427.firstOrderWeightedError`,
  `Papers.arxiv_2607_25427.thm_error_first_order`.

## Source correspondence

* Section 3.2.1 (`\eqref{eq:first_order_memory_discrete}`,
  `\eqref{eq:first_order_configuration_set}`, `\eqref{eq:first_order_retained_Bn}`,
  `\eqref{eq:first_order_distinct_update}`, `\eqref{eq:first_order_initial_condition_discrete}`,
  `\eqref{eq:first_order_full_hierarchy}`): `gridTime`, `firstOrderConfigFinset`,
  `firstOrderFullMemoryOp`, `firstOrderRetainedMemoryOp`, `fullFirstOrderState`,
  `retainedFirstOrderState`.
* Theorem 3.2 (`\label{thm:error_first_order}`, `\eqref{eq:physical_state_repeated_error}`) and
  Appendix B (`\label{app:first_order_consistency}`, `\eqref{eq:admissible_set_level_k}` through
  `\eqref{eq:weighted_gronwall_repeated_admissible}`): `firstOrderLevelFinset`,
  `firstOrderLevelFinset_succ_succ`, `NmqsdRegularity.exists_fullFirstOrderState_bound`,
  `firstOrderDefect_le`, `firstOrderWeightedError_succ_le`, `thm_error_first_order`,
  `thm_firstOrderDiagram_error`.
* Section 3.2.2, Algorithm 3.1, and physical-state update:
  `firstOrderDiagramStep`, `firstOrderDiagramStep_zero_outside`,
  `retainedFirstOrderState_succ_eq_diagramStep`, `retainedFirstOrderState_succ_empty`.
* Appendix C: `firstOrder_example_step_two`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal

namespace Papers.arxiv_2607_25427

section GridAndConfigurations

/-- Uniform discrete grid time `n * τ` at step index `n` for step size `τ`. -/
def gridTime (τ : ℝ) (n : ℕ) : ℝ := (n : ℝ) * τ

/-- Unfolding identity for `gridTime`. -/
theorem gridTime_def (τ : ℝ) (n : ℕ) : gridTime τ n = (n : ℝ) * τ := by unfold gridTime; rfl

@[simp] theorem gridTime_zero (τ : ℝ) : gridTime τ 0 = 0 := by simp [gridTime_def]

theorem gridTime_succ (τ : ℝ) (n : ℕ) : gridTime τ (n + 1) = gridTime τ n + τ := by
  rw [gridTime_def, gridTime_def, Nat.cast_add, Nat.cast_one]; ring

theorem gridTime_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) : 0 ≤ gridTime τ n := by
  rw [gridTime_def]; exact mul_nonneg (Nat.cast_nonneg n) hτ

theorem gridTime_le_of_le {τ T : ℝ} {n N : ℕ} (hτ : 0 ≤ τ) (hn : n ≤ N)
    (hNT : (N : ℝ) * τ ≤ T) : gridTime τ n ≤ T := by
  rw [gridTime_def]; exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hτ).trans hNT

theorem gridTime_mem_Icc {τ T : ℝ} {n N : ℕ} (hτ : 0 ≤ τ) (hn : n ≤ N)
    (hNT : (N : ℝ) * τ ≤ T) : gridTime τ n ∈ Set.Icc 0 T :=
  ⟨gridTime_nonneg hτ n, gridTime_le_of_le hτ hn hNT⟩

/-- Admissibility predicate for configurations in the full first-order Euler hierarchy at step
`n`, allowing repeated grid indices strictly below `n`. -/
def isFullFirstOrderConfig (n : ℕ) (σ : Multiset ℕ) : Prop := ∀ j ∈ σ, j < n

theorem isFullFirstOrderConfig_iff (n : ℕ) (σ : Multiset ℕ) :
    isFullFirstOrderConfig n σ ↔ ∀ j ∈ σ, j < n := by unfold isFullFirstOrderConfig; rfl

instance instDecidableIsFullFirstOrderConfig (n : ℕ) (σ : Multiset ℕ) :
    Decidable (isFullFirstOrderConfig n σ) :=
  decidable_of_iff (∀ j ∈ σ, j < n) (isFullFirstOrderConfig_iff n σ).symm

@[simp] theorem isFullFirstOrderConfig_empty (n : ℕ) : isFullFirstOrderConfig n 0 := by
  simp [isFullFirstOrderConfig_iff]

@[simp] theorem isFullFirstOrderConfig_zero_iff (σ : Multiset ℕ) :
    isFullFirstOrderConfig 0 σ ↔ σ = 0 := by
  rw [isFullFirstOrderConfig_iff, Multiset.eq_zero_iff_forall_notMem]; simp

@[simp] theorem isFullFirstOrderConfig_cons_iff (n j : ℕ) (σ : Multiset ℕ) :
    isFullFirstOrderConfig n (j ::ₘ σ) ↔ j < n ∧ isFullFirstOrderConfig n σ := by
  simp [isFullFirstOrderConfig_iff]

theorem isFullFirstOrderConfig.mono {m n : ℕ} {σ : Multiset ℕ} (hmn : m ≤ n)
    (hσ : isFullFirstOrderConfig m σ) : isFullFirstOrderConfig n σ := by
  rw [isFullFirstOrderConfig_iff] at hσ ⊢; exact fun j hj ↦ lt_of_lt_of_le (hσ j hj) hmn

theorem isFullFirstOrderConfig.notMem_of_ge {n j : ℕ} {σ : Multiset ℕ}
    (hσ : isFullFirstOrderConfig n σ) (hj : n ≤ j) : j ∉ σ := by
  rw [isFullFirstOrderConfig_iff] at hσ; exact fun hmem ↦ Nat.not_lt.2 hj (hσ j hmem)

/-- Admissibility predicate for retained distinct-index first-order configurations at step `n`:
duplicate-free multisets of grid indices strictly below `n`. -/
def isFirstOrderConfig (n : ℕ) (σ : Multiset ℕ) : Prop := σ.Nodup ∧ ∀ j ∈ σ, j < n

theorem isFirstOrderConfig_iff (n : ℕ) (σ : Multiset ℕ) :
    isFirstOrderConfig n σ ↔ σ.Nodup ∧ ∀ j ∈ σ, j < n := by unfold isFirstOrderConfig; rfl

instance instDecidableIsFirstOrderConfig (n : ℕ) (σ : Multiset ℕ) :
    Decidable (isFirstOrderConfig n σ) :=
  decidable_of_iff (σ.Nodup ∧ ∀ j ∈ σ, j < n) (isFirstOrderConfig_iff n σ).symm

theorem isFirstOrderConfig.nodup {n : ℕ} {σ : Multiset ℕ} (hσ : isFirstOrderConfig n σ) :
    σ.Nodup := by exact ((isFirstOrderConfig_iff n σ).1 hσ).1

theorem isFirstOrderConfig.lt_of_mem {n j : ℕ} {σ : Multiset ℕ} (hσ : isFirstOrderConfig n σ)
    (hj : j ∈ σ) : j < n := by exact ((isFirstOrderConfig_iff n σ).1 hσ).2 j hj

theorem isFirstOrderConfig.isFullFirstOrderConfig {n : ℕ} {σ : Multiset ℕ}
    (hσ : isFirstOrderConfig n σ) : isFullFirstOrderConfig n σ := by
  exact (isFullFirstOrderConfig_iff n σ).2 ((isFirstOrderConfig_iff n σ).1 hσ).2

@[simp] theorem isFirstOrderConfig_empty (n : ℕ) : isFirstOrderConfig n 0 := by
  simp [isFirstOrderConfig_iff]

@[simp] theorem isFirstOrderConfig_zero_iff (σ : Multiset ℕ) :
    isFirstOrderConfig 0 σ ↔ σ = 0 := by
  rw [isFirstOrderConfig_iff]
  refine ⟨fun h ↦ Multiset.eq_zero_iff_forall_notMem.2 fun j hj ↦ Nat.not_lt_zero j (h.2 j hj),
    ?_⟩
  rintro rfl; exact ⟨Multiset.nodup_zero, fun _ hj ↦ False.elim (Multiset.notMem_zero _ hj)⟩

@[simp] theorem isFirstOrderConfig_cons_iff (n j : ℕ) (σ : Multiset ℕ) :
    isFirstOrderConfig n (j ::ₘ σ) ↔ j ∉ σ ∧ j < n ∧ isFirstOrderConfig n σ := by
  rw [isFirstOrderConfig_iff, isFirstOrderConfig_iff, Multiset.nodup_cons]
  refine ⟨fun ⟨⟨hj_not, hnodup⟩, hlt⟩ ↦ ⟨hj_not, hlt j (Multiset.mem_cons_self j σ), hnodup,
      fun m hm ↦ hlt m (Multiset.mem_cons_of_mem hm)⟩, ?_⟩
  rintro ⟨hj_not, hj_lt, hnodup, hlt⟩
  refine ⟨⟨hj_not, hnodup⟩, fun m hm ↦ ?_⟩
  rcases Multiset.mem_cons.1 hm with rfl | hm'
  · exact hj_lt
  · exact hlt m hm'

theorem isFirstOrderConfig.mono {m n : ℕ} {σ : Multiset ℕ} (hmn : m ≤ n)
    (hσ : isFirstOrderConfig m σ) : isFirstOrderConfig n σ := by
  rw [isFirstOrderConfig_iff]; exact ⟨hσ.nodup, fun _ hj ↦ lt_of_lt_of_le (hσ.lt_of_mem hj) hmn⟩

theorem isFirstOrderConfig.notMem_of_ge {n j : ℕ} {σ : Multiset ℕ}
    (hσ : isFirstOrderConfig n σ) (hj : n ≤ j) : j ∉ σ :=
  hσ.isFullFirstOrderConfig.notMem_of_ge hj

theorem isFirstOrderConfig.of_succ_of_notMem {n : ℕ} {σ : Multiset ℕ}
    (hσ : isFirstOrderConfig (n + 1) σ) (hn : n ∉ σ) : isFirstOrderConfig n σ := by
  rw [isFirstOrderConfig_iff]; refine ⟨hσ.nodup, fun j hj ↦ ?_⟩
  have hlt := hσ.lt_of_mem hj
  have hne : j ≠ n := fun h ↦ hn (h ▸ hj)
  omega

theorem isFirstOrderConfig.erase_self_of_succ {n : ℕ} {σ : Multiset ℕ}
    (hσ : isFirstOrderConfig (n + 1) σ) : isFirstOrderConfig n (σ.erase n) := by
  rw [isFirstOrderConfig_iff]; refine ⟨hσ.nodup.erase n, fun j hj ↦ ?_⟩
  have hlt := hσ.lt_of_mem (Multiset.mem_of_mem_erase hj)
  have hne : j ≠ n := fun h ↦ hσ.nodup.notMem_erase (h ▸ hj)
  omega

/-- Finite set of all retained distinct-index first-order configurations at step `n`, modeled as
the powerset of `Finset.range n` embedded into `Multiset ℕ`. -/
def firstOrderConfigFinset (n : ℕ) : Finset (Multiset ℕ) :=
  (Finset.range n).powerset.map ⟨Finset.val, Finset.val_injective⟩

/-- Unfolding identity for `firstOrderConfigFinset`. -/
theorem firstOrderConfigFinset_def (n : ℕ) :
    firstOrderConfigFinset n =
      (Finset.range n).powerset.map ⟨Finset.val, Finset.val_injective⟩ := by
  unfold firstOrderConfigFinset; rfl

@[simp] theorem mem_firstOrderConfigFinset_iff {n : ℕ} {σ : Multiset ℕ} :
    σ ∈ firstOrderConfigFinset n ↔ isFirstOrderConfig n σ := by
  rw [firstOrderConfigFinset_def, Finset.mem_map, isFirstOrderConfig_iff]
  refine ⟨?_, fun ⟨hnodup, hlt⟩ ↦
    ⟨⟨σ, hnodup⟩, Finset.mem_powerset.2 fun j hj ↦ Finset.mem_range.2 (hlt j hj), rfl⟩⟩
  rintro ⟨s, hs, rfl⟩
  exact ⟨s.nodup, fun j hj ↦ Finset.mem_range.1 (Finset.mem_powerset.1 hs hj)⟩

@[simp] theorem card_firstOrderConfigFinset (n : ℕ) :
    (firstOrderConfigFinset n).card = 2 ^ n := by
  rw [firstOrderConfigFinset_def, Finset.card_map, Finset.card_powerset, Finset.card_range]

@[simp] theorem firstOrderConfigFinset_zero : firstOrderConfigFinset 0 = {0} := by ext σ; simp

/-- Level-`k` subset of retained distinct-index first-order configurations at step `n`. -/
def firstOrderLevelFinset (n k : ℕ) : Finset (Multiset ℕ) :=
  (firstOrderConfigFinset n).filter fun σ ↦ σ.card = k

/-- Unfolding identity for `firstOrderLevelFinset`. -/
theorem firstOrderLevelFinset_def (n k : ℕ) :
    firstOrderLevelFinset n k = (firstOrderConfigFinset n).filter fun σ ↦ σ.card = k := by
  unfold firstOrderLevelFinset; rfl

@[simp] theorem mem_firstOrderLevelFinset_iff {n k : ℕ} {σ : Multiset ℕ} :
    σ ∈ firstOrderLevelFinset n k ↔ isFirstOrderConfig n σ ∧ σ.card = k := by
  rw [firstOrderLevelFinset_def, Finset.mem_filter, mem_firstOrderConfigFinset_iff]

@[simp] theorem firstOrderLevelFinset_zero_right (n : ℕ) : firstOrderLevelFinset n 0 = {0} := by
  ext σ; simp only [mem_firstOrderLevelFinset_iff, Finset.mem_singleton, Multiset.card_eq_zero]
  exact ⟨And.right, fun h ↦ ⟨h ▸ isFirstOrderConfig_empty n, h⟩⟩

theorem firstOrderLevelFinset_eq_empty_of_lt {n k : ℕ} (hnk : n < k) :
    firstOrderLevelFinset n k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro σ hσ
  rcases mem_firstOrderLevelFinset_iff.1 hσ with ⟨hcfg, rfl⟩
  have hsub : σ.toFinset ⊆ Finset.range n :=
    fun j hj ↦ Finset.mem_range.2 (hcfg.lt_of_mem (Multiset.mem_toFinset.1 hj))
  have hle : σ.card ≤ n := by
    simpa [Multiset.toFinset_card_of_nodup hcfg.nodup] using Finset.card_le_card hsub
  omega

/-- Decomposition of the level-`k + 1` admissible configuration set at step `n + 1` into already
admissible configurations at step `n` and newly inserted configurations containing `n`. -/
theorem firstOrderLevelFinset_succ_succ (n k : ℕ) :
    firstOrderLevelFinset (n + 1) (k + 1) =
      firstOrderLevelFinset n (k + 1) ∪
        (firstOrderLevelFinset n k).image (fun η ↦ n ::ₘ η) := by
  ext σ; simp only [Finset.mem_union, Finset.mem_image, mem_firstOrderLevelFinset_iff]
  constructor
  · rintro ⟨hσ, hcard⟩
    by_cases hn : n ∈ σ
    · refine Or.inr ⟨σ.erase n, ⟨hσ.erase_self_of_succ, ?_⟩, Multiset.cons_erase hn⟩
      have h1 : (σ.erase n).card + 1 = σ.card := by
        rw [← Multiset.card_cons n (σ.erase n), Multiset.cons_erase hn]
      omega
    · exact Or.inl ⟨hσ.of_succ_of_notMem hn, hcard⟩
  · rintro (⟨hσ, hcard⟩ | ⟨η, ⟨hη, hcard⟩, rfl⟩)
    · exact ⟨hσ.mono (Nat.le_succ n), hcard⟩
    · exact ⟨(isFirstOrderConfig_cons_iff (n + 1) n η).2
        ⟨hη.notMem_of_ge le_rfl, Nat.lt_succ_self n, hη.mono (Nat.le_succ n)⟩, by simp [hcard]⟩

/-- Partition of the retained configuration set at step `n` across levels `0 ≤ k ≤ n`. -/
theorem biUnion_firstOrderLevelFinset (n : ℕ) :
    (Finset.range (n + 1)).biUnion (firstOrderLevelFinset n) = firstOrderConfigFinset n := by
  ext σ; simp only [Finset.mem_biUnion, Finset.mem_range, mem_firstOrderLevelFinset_iff,
    mem_firstOrderConfigFinset_iff]
  refine ⟨fun ⟨_, _, hσ, _⟩ ↦ hσ, fun hσ ↦ ⟨σ.card, ?_, hσ, rfl⟩⟩
  by_contra hnot
  have hemp := firstOrderLevelFinset_eq_empty_of_lt (n := n) (k := σ.card) (by omega)
  have hmem : σ ∈ firstOrderLevelFinset n σ.card := mem_firstOrderLevelFinset_iff.2 ⟨hσ, rfl⟩
  rw [hemp] at hmem; exact Finset.notMem_empty σ hmem

end GridAndConfigurations

section DiscreteSchemes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Full discrete left-endpoint memory operator summing over all past grid indices `j < n`,
including repeated indices already present in `σ`. -/
def firstOrderFullMemoryOp (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (τ : ℝ) (n : ℕ)
    (φ : Multiset ℕ → H) (σ : Multiset ℕ) : H :=
  -(τ • (ContinuousLinearMap.adjoint (L (gridTime τ n)))
    (∑ j ∈ Finset.range n, α (gridTime τ n) (gridTime τ j) • φ (j ::ₘ σ)))

/-- Unfolding identity for `firstOrderFullMemoryOp`. -/
theorem firstOrderFullMemoryOp_def (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (τ : ℝ) (n : ℕ)
    (φ : Multiset ℕ → H) :
    firstOrderFullMemoryOp L α τ n φ = fun σ ↦
      -(τ • (ContinuousLinearMap.adjoint (L (gridTime τ n)))
        (∑ j ∈ Finset.range n, α (gridTime τ n) (gridTime τ j) • φ (j ::ₘ σ))) := by
  unfold firstOrderFullMemoryOp; rfl

@[simp] theorem firstOrderFullMemoryOp_apply (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (τ : ℝ)
    (n : ℕ) (φ : Multiset ℕ → H) (σ : Multiset ℕ) :
    firstOrderFullMemoryOp L α τ n φ σ =
      -(τ • (ContinuousLinearMap.adjoint (L (gridTime τ n)))
        (∑ j ∈ Finset.range n, α (gridTime τ n) (gridTime τ j) • φ (j ::ₘ σ))) := by
  unfold firstOrderFullMemoryOp; rfl

/-- Retained distinct-index discrete memory operator summing over past grid indices `j < n`
not already present in `σ`. -/
def firstOrderRetainedMemoryOp (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (τ : ℝ) (n : ℕ)
    (ψ : Multiset ℕ → H) (σ : Multiset ℕ) : H :=
  -(τ • (ContinuousLinearMap.adjoint (L (gridTime τ n)))
    (∑ j ∈ (Finset.range n).filter (fun j ↦ j ∉ σ),
      α (gridTime τ n) (gridTime τ j) • ψ (j ::ₘ σ)))

/-- Unfolding identity for `firstOrderRetainedMemoryOp`. -/
theorem firstOrderRetainedMemoryOp_def (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (τ : ℝ) (n : ℕ)
    (ψ : Multiset ℕ → H) :
    firstOrderRetainedMemoryOp L α τ n ψ = fun σ ↦
      -(τ • (ContinuousLinearMap.adjoint (L (gridTime τ n)))
        (∑ j ∈ (Finset.range n).filter (fun j ↦ j ∉ σ),
          α (gridTime τ n) (gridTime τ j) • ψ (j ::ₘ σ))) := by
  unfold firstOrderRetainedMemoryOp; rfl

@[simp] theorem firstOrderRetainedMemoryOp_apply (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (τ : ℝ)
    (n : ℕ) (ψ : Multiset ℕ → H) (σ : Multiset ℕ) :
    firstOrderRetainedMemoryOp L α τ n ψ σ =
      -(τ • (ContinuousLinearMap.adjoint (L (gridTime τ n)))
        (∑ j ∈ (Finset.range n).filter (fun j ↦ j ∉ σ),
          α (gridTime τ n) (gridTime τ j) • ψ (j ::ₘ σ))) := by
  unfold firstOrderRetainedMemoryOp; rfl

/-- Full first-order forward-Euler auxiliary-state hierarchy retaining all repeated-label
configurations, initialized by repeated coupling insertions `L(t_n)^r` when `n` occurs with
multiplicity `r ≥ 1` in `σ`. -/
def fullFirstOrderState (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) :
    ℕ → Multiset ℕ → H
  | 0, σ => if σ = 0 then ψ₀ else 0
  | n + 1, σ =>
      if n ∈ σ then
        let r := σ.count n
        let η := σ.filter (· ≠ n)
        if isFullFirstOrderConfig n η then
          ((L (gridTime τ n)) ^ r) (fullFirstOrderState L α z ψ₀ τ n η)
        else 0
      else if isFullFirstOrderConfig n σ then
        (ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ n))
            (fullFirstOrderState L α z ψ₀ τ n σ) +
          τ • firstOrderFullMemoryOp L α τ n (fullFirstOrderState L α z ψ₀ τ n) σ
      else 0

theorem fullFirstOrderState_zero (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H)
    (τ : ℝ) (σ : Multiset ℕ) :
    fullFirstOrderState L α z ψ₀ τ 0 σ = if σ = 0 then ψ₀ else 0 := by
  unfold fullFirstOrderState; rfl

private lemma fullFirstOrderState_succ_raw (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) (n : ℕ) (σ : Multiset ℕ) :
    fullFirstOrderState L α z ψ₀ τ (n + 1) σ =
      if n ∈ σ then
        if isFullFirstOrderConfig n (σ.filter (· ≠ n)) then
          ((L (gridTime τ n)) ^ (σ.count n))
            (fullFirstOrderState L α z ψ₀ τ n (σ.filter (· ≠ n)))
        else 0
      else if isFullFirstOrderConfig n σ then
        (ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ n))
            (fullFirstOrderState L α z ψ₀ τ n σ) +
          τ • firstOrderFullMemoryOp L α τ n (fullFirstOrderState L α z ψ₀ τ n) σ
      else 0 := by conv_lhs => unfold fullFirstOrderState

@[simp] theorem fullFirstOrderState_zero_empty (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) : fullFirstOrderState L α z ψ₀ τ 0 0 = ψ₀ := by
  simp [fullFirstOrderState_zero]

theorem fullFirstOrderState_eq_zero_of_not_config (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) {n : ℕ} {σ : Multiset ℕ} (hσ : ¬ isFullFirstOrderConfig n σ) :
    fullFirstOrderState L α z ψ₀ τ n σ = 0 := by
  cases n with
  | zero => rw [isFullFirstOrderConfig_zero_iff] at hσ; simp [fullFirstOrderState_zero, hσ]
  | succ n =>
    rw [fullFirstOrderState_succ_raw]; rw [isFullFirstOrderConfig_iff] at hσ; push Not at hσ
    rcases hσ with ⟨j, hj_mem, hj_ge⟩
    split_ifs with hn hη hσn
    · exact False.elim (Nat.not_lt.2 (by omega)
        (hη j (Multiset.mem_filter.2 ⟨hj_mem, by omega⟩)))
    · rfl
    · exact False.elim (Nat.not_lt.2 (by omega) (hσn j hj_mem))
    · rfl

/-- Forward-Euler evolution step of `fullFirstOrderState` on any configuration already active at
step `n`. -/
theorem fullFirstOrderState_succ_of_config (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) {n : ℕ} {σ : Multiset ℕ} (hσ : isFullFirstOrderConfig n σ) :
    fullFirstOrderState L α z ψ₀ τ (n + 1) σ =
      (ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ n))
          (fullFirstOrderState L α z ψ₀ τ n σ) +
        τ • firstOrderFullMemoryOp L α τ n (fullFirstOrderState L α z ψ₀ τ n) σ := by
  rw [fullFirstOrderState_succ_raw]; simp [hσ.notMem_of_ge le_rfl, hσ]

/-- Discrete initialization rule for `fullFirstOrderState` when inserting a fresh grid index `n`
into a configuration active at step `n`. -/
theorem fullFirstOrderState_succ_cons_self (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) {n : ℕ} {η : Multiset ℕ} (hη : isFullFirstOrderConfig n η) :
    fullFirstOrderState L α z ψ₀ τ (n + 1) (n ::ₘ η) =
      L (gridTime τ n) (fullFirstOrderState L α z ψ₀ τ n η) := by
  have hn_not : n ∉ η := hη.notMem_of_ge le_rfl
  have hcount : (n ::ₘ η).count n = 1 := by
    rw [Multiset.count_cons_self, Multiset.count_eq_zero.2 hn_not]
  have hfilt : (n ::ₘ η).filter (· ≠ n) = η := by
    rw [Multiset.filter_cons_of_neg _ (by simp), Multiset.filter_eq_self.2]
    exact fun j hj hjeq ↦ hn_not (hjeq ▸ hj)
  rw [fullFirstOrderState_succ_raw]; simp [hcount, hfilt, hη]

/-- Implemented first-order auxiliary-state scheme retaining only duplicate-free grid-index
configurations. -/
def retainedFirstOrderState (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H)
    (τ : ℝ) : ℕ → Multiset ℕ → H
  | 0, σ => if σ = 0 then ψ₀ else 0
  | n + 1, σ =>
      if isFirstOrderConfig (n + 1) σ then
        if n ∈ σ then
          L (gridTime τ n) (retainedFirstOrderState L α z ψ₀ τ n (σ.erase n))
        else
          (ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ n))
              (retainedFirstOrderState L α z ψ₀ τ n σ) +
            τ • firstOrderRetainedMemoryOp L α τ n (retainedFirstOrderState L α z ψ₀ τ n) σ
      else 0

theorem retainedFirstOrderState_zero (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H)
    (τ : ℝ) (σ : Multiset ℕ) :
    retainedFirstOrderState L α z ψ₀ τ 0 σ = if σ = 0 then ψ₀ else 0 := by
  unfold retainedFirstOrderState; rfl

private lemma retainedFirstOrderState_succ_raw (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) (n : ℕ) (σ : Multiset ℕ) :
    retainedFirstOrderState L α z ψ₀ τ (n + 1) σ =
      if isFirstOrderConfig (n + 1) σ then
        if n ∈ σ then
          L (gridTime τ n) (retainedFirstOrderState L α z ψ₀ τ n (σ.erase n))
        else
          (ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ n))
              (retainedFirstOrderState L α z ψ₀ τ n σ) +
            τ • firstOrderRetainedMemoryOp L α τ n (retainedFirstOrderState L α z ψ₀ τ n) σ
      else 0 := by conv_lhs => unfold retainedFirstOrderState

@[simp] theorem retainedFirstOrderState_zero_empty (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) : retainedFirstOrderState L α z ψ₀ τ 0 0 = ψ₀ := by
  simp [retainedFirstOrderState_zero]

theorem retainedFirstOrderState_eq_zero_of_not_config (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) {n : ℕ} {σ : Multiset ℕ} (hσ : ¬ isFirstOrderConfig n σ) :
    retainedFirstOrderState L α z ψ₀ τ n σ = 0 := by
  cases n with
  | zero => rw [isFirstOrderConfig_zero_iff] at hσ; simp [retainedFirstOrderState_zero, hσ]
  | succ n => rw [retainedFirstOrderState_succ_raw]; simp [hσ]

/-- Pull-back evolution step of `retainedFirstOrderState` on any distinct-index configuration
active at step `n`. -/
theorem retainedFirstOrderState_succ_of_config (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) {n : ℕ} {σ : Multiset ℕ} (hσ : isFirstOrderConfig n σ) :
    retainedFirstOrderState L α z ψ₀ τ (n + 1) σ =
      (ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ n))
          (retainedFirstOrderState L α z ψ₀ τ n σ) +
        τ • firstOrderRetainedMemoryOp L α τ n (retainedFirstOrderState L α z ψ₀ τ n) σ := by
  rw [retainedFirstOrderState_succ_raw]; simp [hσ.mono (Nat.le_succ n), hσ.notMem_of_ge le_rfl]

@[simp] theorem retainedFirstOrderState_succ_mem_config (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) {n : ℕ} {σ : Multiset ℕ} (hσ : σ ∈ firstOrderConfigFinset n) :
    retainedFirstOrderState L α z ψ₀ τ (n + 1) σ =
      (ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ n))
          (retainedFirstOrderState L α z ψ₀ τ n σ) +
        τ • firstOrderRetainedMemoryOp L α τ n (retainedFirstOrderState L α z ψ₀ τ n) σ :=
  retainedFirstOrderState_succ_of_config L α z ψ₀ τ (mem_firstOrderConfigFinset_iff.1 hσ)

/-- Discrete initialization rule for `retainedFirstOrderState` when inserting the new grid index
`n` into an active distinct-index configuration `η`. -/
theorem retainedFirstOrderState_succ_cons_self (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) {n : ℕ} {η : Multiset ℕ} (hη : isFirstOrderConfig n η) :
    retainedFirstOrderState L α z ψ₀ τ (n + 1) (n ::ₘ η) =
      L (gridTime τ n) (retainedFirstOrderState L α z ψ₀ τ n η) := by
  have hcons := (isFirstOrderConfig_cons_iff (n + 1) n η).2
    ⟨hη.notMem_of_ge le_rfl, Nat.lt_succ_self n, hη.mono (Nat.le_succ n)⟩
  rw [retainedFirstOrderState_succ_raw]; simp [hcons]

@[simp] theorem retainedFirstOrderState_succ_cons_mem_config (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) {n : ℕ} {η : Multiset ℕ}
    (hη : η ∈ firstOrderConfigFinset n) :
    retainedFirstOrderState L α z ψ₀ τ (n + 1) (n ::ₘ η) =
      L (gridTime τ n) (retainedFirstOrderState L α z ψ₀ τ n η) :=
  retainedFirstOrderState_succ_cons_self L α z ψ₀ τ (mem_firstOrderConfigFinset_iff.1 hη)

/-- Physical-state update combining stochastic propagation and singleton-configuration memory
pairings. -/
theorem retainedFirstOrderState_succ_empty (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) (n : ℕ) :
    retainedFirstOrderState L α z ψ₀ τ (n + 1) 0 =
      (ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ n))
          (retainedFirstOrderState L α z ψ₀ τ n 0) -
        τ ^ 2 • (ContinuousLinearMap.adjoint (L (gridTime τ n)))
          (∑ j ∈ Finset.range n,
            α (gridTime τ n) (gridTime τ j) • retainedFirstOrderState L α z ψ₀ τ n {j}) := by
  rw [retainedFirstOrderState_succ_of_config L α z ψ₀ τ (isFirstOrderConfig_empty n),
    firstOrderRetainedMemoryOp_apply]
  have hfilt : (Finset.range n).filter (fun j ↦ j ∉ (0 : Multiset ℕ)) = Finset.range n := by
    ext j; simp
  rw [hfilt, smul_neg, smul_smul, ← sq, sub_eq_add_neg]; rfl

end DiscreteSchemes

section DiagrammaticImplementation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Push-forward diagrammatic evolution step accumulating propagation, insertion, and memory
pairing transitions from each active configuration `σ ∈ firstOrderConfigFinset n`. -/
def firstOrderDiagramStep (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (τ : ℝ) (n : ℕ)
    (ψ_n : Multiset ℕ → H) (σ' : Multiset ℕ) : H :=
  ∑ σ ∈ firstOrderConfigFinset n,
    ((if σ' = σ then
        (ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ n)) (ψ_n σ) else 0) +
     (if σ' = n ::ₘ σ then L (gridTime τ n) (ψ_n σ) else 0) +
     (∑ s ∈ σ.toFinset, if σ' = σ.erase s then
        -((τ ^ 2 • α (gridTime τ n) (gridTime τ s)) •
          (ContinuousLinearMap.adjoint (L (gridTime τ n))) (ψ_n σ)) else 0))

/-- Unfolding identity for `firstOrderDiagramStep`. -/
theorem firstOrderDiagramStep_def (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (τ : ℝ)
    (n : ℕ) (ψ_n : Multiset ℕ → H) :
    firstOrderDiagramStep L α z τ n ψ_n = fun σ' ↦
      ∑ σ ∈ firstOrderConfigFinset n,
        ((if σ' = σ then
            (ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ n)) (ψ_n σ) else 0) +
         (if σ' = n ::ₘ σ then L (gridTime τ n) (ψ_n σ) else 0) +
         (∑ s ∈ σ.toFinset, if σ' = σ.erase s then
            -((τ ^ 2 • α (gridTime τ n) (gridTime τ s)) •
              (ContinuousLinearMap.adjoint (L (gridTime τ n))) (ψ_n σ)) else 0)) := by
  unfold firstOrderDiagramStep; rfl

@[simp] theorem firstOrderDiagramStep_apply (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (τ : ℝ) (n : ℕ) (ψ_n : Multiset ℕ → H) (σ' : Multiset ℕ) :
    firstOrderDiagramStep L α z τ n ψ_n σ' =
      ∑ σ ∈ firstOrderConfigFinset n,
        ((if σ' = σ then
            (ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ n)) (ψ_n σ) else 0) +
         (if σ' = n ::ₘ σ then L (gridTime τ n) (ψ_n σ) else 0) +
         (∑ s ∈ σ.toFinset, if σ' = σ.erase s then
            -((τ ^ 2 • α (gridTime τ n) (gridTime τ s)) •
              (ContinuousLinearMap.adjoint (L (gridTime τ n))) (ψ_n σ)) else 0)) := by
  unfold firstOrderDiagramStep; rfl

private lemma pairing_sum_eq_retainedMemoryOp (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (τ : ℝ)
    (n : ℕ) (ψ_n : Multiset ℕ → H) {σ' : Multiset ℕ} (hσ' : isFirstOrderConfig n σ') :
    (∑ σ ∈ firstOrderConfigFinset n, ∑ s ∈ σ.toFinset,
        if σ' = σ.erase s then -((τ ^ 2 • α (gridTime τ n) (gridTime τ s)) •
          (ContinuousLinearMap.adjoint (L (gridTime τ n))) (ψ_n σ)) else 0) =
      τ • firstOrderRetainedMemoryOp L α τ n ψ_n σ' := by
  let term : Multiset ℕ → ℕ → H := fun σ s ↦
    -((τ ^ 2 • α (gridTime τ n) (gridTime τ s)) •
      (ContinuousLinearMap.adjoint (L (gridTime τ n))) (ψ_n σ))
  have hinner : ∀ σ ∈ firstOrderConfigFinset n,
      (∑ s ∈ σ.toFinset, if σ' = σ.erase s then term σ s else 0) =
        ∑ s ∈ Finset.range n, if s ∈ σ ∧ σ' = σ.erase s then term σ s else 0 := fun σ hσ_mem ↦ by
    have hσ := mem_firstOrderConfigFinset_iff.1 hσ_mem
    have hfeq : σ.toFinset = (Finset.range n).filter (fun s ↦ s ∈ σ) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range, Multiset.mem_toFinset]
      exact ⟨fun hs ↦ ⟨hσ.lt_of_mem hs, hs⟩, And.right⟩
    rw [hfeq, Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ ↦ by by_cases hs : s ∈ σ <;> simp [hs]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hcol : ∀ s ∈ Finset.range n,
      (∑ σ ∈ firstOrderConfigFinset n, if s ∈ σ ∧ σ' = σ.erase s then term σ s else 0) =
        if s ∉ σ' then term (s ::ₘ σ') s else 0 := fun s hs_range ↦ by
    by_cases hs_mem : s ∈ σ'
    · simp only [hs_mem, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun σ hσ_mem ↦ ?_
      have hnot : ¬ (s ∈ σ ∧ σ' = σ.erase s) := fun ⟨_, heq⟩ ↦
        (mem_firstOrderConfigFinset_iff.1 hσ_mem).nodup.notMem_erase (heq ▸ hs_mem)
      simp [hnot]
    · simp only [hs_mem, not_false_eq_true, ↓reduceIte]
      have hcons_mem : s ::ₘ σ' ∈ firstOrderConfigFinset n := mem_firstOrderConfigFinset_iff.2
        ((isFirstOrderConfig_cons_iff n s σ').2 ⟨hs_mem, Finset.mem_range.1 hs_range, hσ'⟩)
      have hcond : ∀ σ ∈ firstOrderConfigFinset n,
          (s ∈ σ ∧ σ' = σ.erase s) ↔ σ = s ::ₘ σ' := fun σ _ ↦
        ⟨fun ⟨hsσ, heq⟩ ↦ heq ▸ (Multiset.cons_erase hsσ).symm, fun h ↦
          h ▸ ⟨Multiset.mem_cons_self s σ', (Multiset.erase_cons_head s σ').symm⟩⟩
      calc
        (∑ σ ∈ firstOrderConfigFinset n, if s ∈ σ ∧ σ' = σ.erase s then term σ s else 0)
          = ∑ σ ∈ firstOrderConfigFinset n, if σ = s ::ₘ σ' then term σ s else 0 :=
            Finset.sum_congr rfl fun σ hσ ↦ by simp [hcond σ hσ]
        _ = term (s ::ₘ σ') s := by simp [hcons_mem]
  rw [Finset.sum_congr rfl hcol, ← Finset.sum_filter, firstOrderRetainedMemoryOp_apply,
    smul_neg, smul_smul, ← sq, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change -((τ ^ 2 • α (gridTime τ n) (gridTime τ s)) •
      (ContinuousLinearMap.adjoint (L (gridTime τ n))) (ψ_n (s ::ₘ σ'))) =
    -(τ ^ 2 • (ContinuousLinearMap.adjoint (L (gridTime τ n)))
      (α (gridTime τ n) (gridTime τ s) • ψ_n (s ::ₘ σ')))
  rw [map_smul, smul_assoc]

/-- Equivalence between the pull-back retained first-order scheme and the push-forward
diagrammatic update on all admissible target configurations at step `n + 1`. -/
theorem retainedFirstOrderState_succ_eq_diagramStep (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) (n : ℕ) {σ' : Multiset ℕ}
    (hσ' : σ' ∈ firstOrderConfigFinset (n + 1)) :
    retainedFirstOrderState L α z ψ₀ τ (n + 1) σ' =
      firstOrderDiagramStep L α z τ n (retainedFirstOrderState L α z ψ₀ τ n) σ' := by
  let ψ_n := retainedFirstOrderState L α z ψ₀ τ n
  let P_n := ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ n)
  have hcfg : isFirstOrderConfig (n + 1) σ' := mem_firstOrderConfigFinset_iff.1 hσ'
  rw [firstOrderDiagramStep_apply, Finset.sum_add_distrib, Finset.sum_add_distrib]
  by_cases hn : n ∈ σ'
  · have hη_mem : σ'.erase n ∈ firstOrderConfigFinset n :=
      mem_firstOrderConfigFinset_iff.2 hcfg.erase_self_of_succ
    have hlhs : retainedFirstOrderState L α z ψ₀ τ (n + 1) σ' =
        L (gridTime τ n) (ψ_n (σ'.erase n)) := by
      rw [retainedFirstOrderState_succ_raw]; simp [hcfg, hn, ψ_n]
    have hprop : (∑ σ ∈ firstOrderConfigFinset n, if σ' = σ then P_n (ψ_n σ) else 0) = 0 :=
      Finset.sum_eq_zero fun σ hσ_mem ↦ by
        have hne : σ' ≠ σ := fun heq ↦
          (mem_firstOrderConfigFinset_iff.1 hσ_mem).notMem_of_ge le_rfl (heq ▸ hn)
        simp [hne]
    have heq_iff : ∀ σ, σ' = n ::ₘ σ ↔ σ = σ'.erase n := fun σ ↦
      ⟨fun h ↦ ((Multiset.cons_inj_right n).1 (by rw [Multiset.cons_erase hn, h])).symm,
       fun h ↦ by rw [h, Multiset.cons_erase hn]⟩
    have hins : (∑ σ ∈ firstOrderConfigFinset n,
        if σ' = n ::ₘ σ then L (gridTime τ n) (ψ_n σ) else 0) =
          L (gridTime τ n) (ψ_n (σ'.erase n)) := by
      calc
        (∑ σ ∈ firstOrderConfigFinset n,
          if σ' = n ::ₘ σ then L (gridTime τ n) (ψ_n σ) else 0)
          = ∑ σ ∈ firstOrderConfigFinset n,
              if σ = σ'.erase n then L (gridTime τ n) (ψ_n σ) else 0 :=
            Finset.sum_congr rfl fun σ _ ↦ by simp [heq_iff σ]
        _ = L (gridTime τ n) (ψ_n (σ'.erase n)) := by simp [hη_mem]
    have hpair : (∑ σ ∈ firstOrderConfigFinset n, ∑ s ∈ σ.toFinset,
        if σ' = σ.erase s then -((τ ^ 2 • α (gridTime τ n) (gridTime τ s)) •
          (ContinuousLinearMap.adjoint (L (gridTime τ n))) (ψ_n σ)) else 0) = 0 :=
      Finset.sum_eq_zero fun σ hσ_mem ↦ Finset.sum_eq_zero fun s _ ↦ by
        have hne : σ' ≠ σ.erase s := fun heq ↦
          (mem_firstOrderConfigFinset_iff.1 hσ_mem).notMem_of_ge le_rfl
            (Multiset.mem_of_mem_erase (heq ▸ hn))
        simp [hne]
    rw [hlhs]; change _ = (∑ σ ∈ firstOrderConfigFinset n, if σ' = σ then P_n (ψ_n σ) else 0) +
      (∑ σ ∈ firstOrderConfigFinset n, if σ' = n ::ₘ σ then L (gridTime τ n) (ψ_n σ) else 0) + _
    rw [hprop, hins, hpair, zero_add, add_zero]
  · have hσ'_n : isFirstOrderConfig n σ' := hcfg.of_succ_of_notMem hn
    have hσ'_mem : σ' ∈ firstOrderConfigFinset n := mem_firstOrderConfigFinset_iff.2 hσ'_n
    rw [retainedFirstOrderState_succ_of_config L α z ψ₀ τ hσ'_n]
    have hprop : (∑ σ ∈ firstOrderConfigFinset n, if σ' = σ then P_n (ψ_n σ) else 0) =
        P_n (ψ_n σ') := by simp [hσ'_mem]
    have hins : (∑ σ ∈ firstOrderConfigFinset n,
        if σ' = n ::ₘ σ then L (gridTime τ n) (ψ_n σ) else 0) = 0 :=
      Finset.sum_eq_zero fun σ _ ↦ by
        have hne : σ' ≠ n ::ₘ σ := fun heq ↦ hn (heq ▸ Multiset.mem_cons_self n σ)
        simp [hne]
    change P_n (ψ_n σ') + τ • firstOrderRetainedMemoryOp L α τ n ψ_n σ' =
      (∑ σ ∈ firstOrderConfigFinset n, if σ' = σ then P_n (ψ_n σ) else 0) +
      (∑ σ ∈ firstOrderConfigFinset n, if σ' = n ::ₘ σ then L (gridTime τ n) (ψ_n σ) else 0) + _
    rw [hprop, hins, add_zero, pairing_sum_eq_retainedMemoryOp L α τ n ψ_n hσ'_n]

/-- Support property of `firstOrderDiagramStep`: every push-forward diagrammatic transition from
`\mathcal{C}_n^{[1]}` vanishes outside `\mathcal{C}_{n+1}^{[1]}`. -/
theorem firstOrderDiagramStep_zero_outside (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (τ : ℝ) (n : ℕ) (ψ_n : Multiset ℕ → H) {σ' : Multiset ℕ}
    (hσ' : σ' ∉ firstOrderConfigFinset (n + 1)) :
    firstOrderDiagramStep L α z τ n ψ_n σ' = 0 := by
  rw [firstOrderDiagramStep_apply]
  refine Finset.sum_eq_zero fun σ hσ_mem ↦ ?_
  have hσ : isFirstOrderConfig n σ := mem_firstOrderConfigFinset_iff.1 hσ_mem
  have h1 : σ' ≠ σ := fun heq ↦ hσ' (mem_firstOrderConfigFinset_iff.2
    (heq ▸ hσ.mono (Nat.le_succ n)))
  have h2 : σ' ≠ n ::ₘ σ := fun heq ↦ hσ' (mem_firstOrderConfigFinset_iff.2
    (heq ▸ (isFirstOrderConfig_cons_iff (n + 1) n σ).2
      ⟨hσ.notMem_of_ge le_rfl, Nat.lt_succ_self n, hσ.mono (Nat.le_succ n)⟩))
  have h3 : ∀ s, σ' ≠ σ.erase s := fun s heq ↦ hσ' (mem_firstOrderConfigFinset_iff.2 <| by
    rw [heq, isFirstOrderConfig_iff]
    exact ⟨hσ.nodup.erase s, fun j hj ↦
      (hσ.lt_of_mem (Multiset.mem_of_mem_erase hj)).trans_le (Nat.le_succ n)⟩)
  simp [h1, h2, h3]

/-- Global equivalence between the push-forward diagrammatic step `firstOrderDiagramStep` and the
retained hierarchy `retainedFirstOrderState` at step `n + 1` across all multisets `σ'`. -/
theorem firstOrderDiagramStep_eq_retained_succ (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) (n : ℕ) (σ' : Multiset ℕ) :
    firstOrderDiagramStep L α z τ n (retainedFirstOrderState L α z ψ₀ τ n) σ' =
      retainedFirstOrderState L α z ψ₀ τ (n + 1) σ' := by
  by_cases hσ' : σ' ∈ firstOrderConfigFinset (n + 1)
  · exact (retainedFirstOrderState_succ_eq_diagramStep L α z ψ₀ τ n hσ').symm
  · rw [firstOrderDiagramStep_zero_outside L α z τ n _ hσ',
      retainedFirstOrderState_eq_zero_of_not_config L α z ψ₀ τ
        (mt mem_firstOrderConfigFinset_iff.2 hσ')]

/-- Explicit enumeration of the 4 active distinct-index configurations at `n = 2`. -/
theorem firstOrderConfigFinset_two :
    firstOrderConfigFinset 2 =
      {(0 : Multiset ℕ), ({0} : Multiset ℕ), ({1} : Multiset ℕ), ({0, 1} : Multiset ℕ)} := by
  decide

/-- Explicit enumeration of the 8 active distinct-index configurations at `n = 3`. -/
theorem firstOrderConfigFinset_three :
    firstOrderConfigFinset 3 =
      {(0 : Multiset ℕ), ({0} : Multiset ℕ), ({1} : Multiset ℕ), ({2} : Multiset ℕ),
       ({0, 1} : Multiset ℕ), ({0, 2} : Multiset ℕ), ({1, 2} : Multiset ℕ),
       ({0, 1, 2} : Multiset ℕ)} := by decide

/-- Fully expanded first-order evolution step from grid index `2` to grid index `3`, giving the
closed-form expressions for all eight target states `∅`, `{0}`, `{1}`, `{2}`, `{0, 1}`,
`{0, 2}`, `{1, 2}`, and `{0, 1, 2}`. -/
theorem firstOrder_example_step_two (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H)
    (τ : ℝ) :
    let ψ := retainedFirstOrderState L α z ψ₀ τ
    let P₂ := ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ 2)
    let L₂ := L (gridTime τ 2)
    let L₂_adj := ContinuousLinearMap.adjoint (L (gridTime τ 2))
    ψ 3 0 = P₂ (ψ 2 0) -
        (τ ^ 2 • α (gridTime τ 2) (gridTime τ 0)) • L₂_adj (ψ 2 {0}) -
        (τ ^ 2 • α (gridTime τ 2) (gridTime τ 1)) • L₂_adj (ψ 2 {1}) ∧
      ψ 3 {0} = P₂ (ψ 2 {0}) -
        (τ ^ 2 • α (gridTime τ 2) (gridTime τ 1)) • L₂_adj (ψ 2 {0, 1}) ∧
      ψ 3 {1} = P₂ (ψ 2 {1}) -
        (τ ^ 2 • α (gridTime τ 2) (gridTime τ 0)) • L₂_adj (ψ 2 {0, 1}) ∧
      ψ 3 {2} = L₂ (ψ 2 0) ∧
      ψ 3 {0, 1} = P₂ (ψ 2 {0, 1}) ∧
      ψ 3 {0, 2} = L₂ (ψ 2 {0}) ∧
      ψ 3 {1, 2} = L₂ (ψ 2 {1}) ∧
      ψ 3 {0, 1, 2} = L₂ (ψ 2 {0, 1}) := by
  dsimp only
  have hcfg0 : isFirstOrderConfig 2 (0 : Multiset ℕ) := by simp
  have hcfg_0 : isFirstOrderConfig 2 ({0} : Multiset ℕ) := by decide
  have hcfg_1 : isFirstOrderConfig 2 ({1} : Multiset ℕ) := by decide
  have hcfg_01 : isFirstOrderConfig 2 ({0, 1} : Multiset ℕ) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [retainedFirstOrderState_succ_empty, Finset.sum_range_succ, Finset.sum_range_one,
      map_add, map_smul, map_smul, smul_add, ← smul_assoc, ← smul_assoc, sub_sub]
  · rw [retainedFirstOrderState_succ_of_config L α z ψ₀ τ hcfg_0,
      firstOrderRetainedMemoryOp_apply]
    have hf : (Finset.range 2).filter (fun j ↦ j ∉ ({0} : Multiset ℕ)) = {1} := by decide
    have hpair : (1 ::ₘ ({0} : Multiset ℕ)) = ({0, 1} : Multiset ℕ) := Multiset.pair_comm 1 0
    rw [hf, Finset.sum_singleton, hpair, map_smul, smul_neg, smul_smul, ← sq, ← smul_assoc,
      sub_eq_add_neg]
  · rw [retainedFirstOrderState_succ_of_config L α z ψ₀ τ hcfg_1,
      firstOrderRetainedMemoryOp_apply]
    have hf : (Finset.range 2).filter (fun j ↦ j ∉ ({1} : Multiset ℕ)) = {0} := by decide
    rw [hf, Finset.sum_singleton]
    change _ + τ • -(τ • (ContinuousLinearMap.adjoint (L (gridTime τ 2)))
      (α (gridTime τ 2) (gridTime τ 0) • retainedFirstOrderState L α z ψ₀ τ 2 {0, 1})) = _
    rw [map_smul, smul_neg, smul_smul, ← sq, ← smul_assoc, sub_eq_add_neg]
  · simpa using retainedFirstOrderState_succ_cons_self L α z ψ₀ τ hcfg0
  · rw [retainedFirstOrderState_succ_of_config L α z ψ₀ τ hcfg_01,
      firstOrderRetainedMemoryOp_apply]
    have hf : (Finset.range 2).filter (fun j ↦ j ∉ ({0, 1} : Multiset ℕ)) = ∅ := by decide
    rw [hf, Finset.sum_empty, map_zero, smul_zero, neg_zero, smul_zero, add_zero]
  · have hswap : ({0, 2} : Multiset ℕ) = 2 ::ₘ ({0} : Multiset ℕ) := Multiset.pair_comm 0 2
    rw [hswap, retainedFirstOrderState_succ_cons_self L α z ψ₀ τ hcfg_0]
  · have hswap : ({1, 2} : Multiset ℕ) = 2 ::ₘ ({1} : Multiset ℕ) := Multiset.pair_comm 1 2
    rw [hswap, retainedFirstOrderState_succ_cons_self L α z ψ₀ τ hcfg_1]
  · have hswap : ({0, 1, 2} : Multiset ℕ) = 2 ::ₘ ({0, 1} : Multiset ℕ) := by
      change 0 ::ₘ 1 ::ₘ 2 ::ₘ 0 = 2 ::ₘ 0 ::ₘ 1 ::ₘ 0
      rw [Multiset.cons_swap 1 2, Multiset.cons_swap 0 2]
    rw [hswap, retainedFirstOrderState_succ_cons_self L α z ψ₀ τ hcfg_01]

end DiagrammaticImplementation

section ConsistencyAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def finsetSup₀ {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  ((s.sup fun i ↦ Real.toNNReal (f i) : ℝ≥0) : ℝ)

private lemma finsetSup₀_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) : 0 ≤ finsetSup₀ s f :=
  NNReal.coe_nonneg _

private lemma le_finsetSup₀ {ι : Type*} {s : Finset ι} (f : ι → ℝ) {i : ι}
    (hi : i ∈ s) (hf : 0 ≤ f i) : f i ≤ finsetSup₀ s f := by
  rw [finsetSup₀, ← Real.coe_toNNReal (f i) hf]
  exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun j ↦ Real.toNNReal (f j)) hi)

private lemma finsetSup₀_le_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) {B : ℝ}
    (hB : 0 ≤ B) : finsetSup₀ s f ≤ B ↔ ∀ i ∈ s, f i ≤ B := by
  rw [finsetSup₀, ← Real.coe_toNNReal B hB, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine forall₂_congr fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal B hB, Real.coe_toNNReal']
  exact ⟨fun h ↦ (le_max_left _ 0).trans h, fun h ↦ max_le h hB⟩

private lemma finsetSup₀_empty {ι : Type*} (f : ι → ℝ) : finsetSup₀ ∅ f = 0 := by
  simp [finsetSup₀]

private lemma finsetSup₀_singleton {ι : Type*} (i : ι) (f : ι → ℝ) (hf : 0 ≤ f i) :
    finsetSup₀ {i} f = f i := by simp [finsetSup₀, Real.coe_toNNReal (f i) hf]

omit [CompleteSpace H] in
private lemma norm_pow_clm_apply_le (K : H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C) (hK : ‖K‖ ≤ C) :
    ∀ (r : ℕ) (v : H), ‖(K ^ r) v‖ ≤ C ^ r * ‖v‖
  | 0, v => by simp
  | r + 1, v => by
      rw [pow_succ', pow_succ']; change ‖K ((K ^ r) v)‖ ≤ C * C ^ r * ‖v‖
      exact (K.le_opNorm _).trans
        ((mul_le_mul hK (norm_pow_clm_apply_le K hC hK r v) (norm_nonneg _) hC).trans_eq
          (by ring))

omit [CompleteSpace H] in
private lemma norm_euler_step_le {A : H →L[ℂ] H} {τ C_A : ℝ} (hτ : 0 ≤ τ) (hA : ‖A‖ ≤ C_A)
    (v : H) : ‖(ContinuousLinearMap.id ℂ H + τ • A) v‖ ≤ (1 + τ * C_A) * ‖v‖ := by
  change ‖v + τ • A v‖ ≤ (1 + τ * C_A) * ‖v‖
  calc
    ‖v + τ • A v‖ ≤ ‖v‖ + ‖τ • A v‖ := norm_add_le _ _
    _ = ‖v‖ + τ * ‖A v‖ := by rw [norm_smul, Real.norm_of_nonneg hτ]
    _ ≤ ‖v‖ + τ * (C_A * ‖v‖) := add_le_add_right
        (mul_le_mul_of_nonneg_left
          ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))) hτ) _
    _ = (1 + τ * C_A) * ‖v‖ := by ring

private lemma norm_adj_sum_smul_le {K : H →L[ℂ] H} {s : Finset ℕ} {c : ℕ → ℂ} {v : ℕ → H}
    {C_L C_α B : ℝ} (hCL_pos : 0 ≤ C_L) (hCα_pos : 0 ≤ C_α) (hK : ‖K‖ ≤ C_L)
    (hc : ∀ j ∈ s, ‖c j‖ ≤ C_α) (hv : ∀ j ∈ s, ‖v j‖ ≤ B) :
    ‖(ContinuousLinearMap.adjoint K) (∑ j ∈ s, c j • v j)‖ ≤
      C_L * ((s.card : ℝ) * (C_α * B)) := by
  refine ((ContinuousLinearMap.adjoint K).le_opNorm _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  refine mul_le_mul hK ((norm_sum_le _ _).trans ?_) (norm_nonneg _) hCL_pos
  calc
    (∑ j ∈ s, ‖c j • v j‖) ≤ ∑ _j ∈ s, C_α * B := Finset.sum_le_sum fun j hj ↦ by
        rw [norm_smul]; exact mul_le_mul (hc j hj) (hv j hj) (norm_nonneg _) hCα_pos
    _ = (s.card : ℝ) * (C_α * B) := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma filter_ne_card_add_count (σ : Multiset ℕ) (n : ℕ) :
    (σ.filter (· ≠ n)).card + σ.count n = σ.card := by
  have hpart := congrArg Multiset.card (Multiset.filter_add_not (· ≠ n) σ)
  rw [Multiset.card_add] at hpart
  have hfeq : σ.filter (fun x ↦ ¬ x ≠ n) = σ.filter (fun x ↦ n = x) :=
    Multiset.filter_congr fun x _ ↦ by omega
  rwa [hfeq, ← Multiset.count_eq_card_filter_eq] at hpart

/-- Stepwise exponential-geometric norm bound on `fullFirstOrderState` derived directly from the
bounded-coefficient conditions on `[0, T]`. -/
theorem fullFirstOrderState_norm_le_pow {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ}
    (ψ₀ : H) {T τ C_A C_L C_α : ℝ} {N : ℕ} (hT : 0 ≤ T) (hCA_pos : 0 ≤ C_A)
    (hCL_pos : 0 ≤ C_L) (hCα_pos : 0 ≤ C_α)
    (hCA : ∀ t ∈ Set.Icc 0 T, ‖stochPropOp L z t‖ ≤ C_A)
    (hCL : ∀ t ∈ Set.Icc 0 T, ‖L t‖ ≤ C_L)
    (hCα : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ‖α t s‖ ≤ C_α)
    (hτ : 0 ≤ τ) (hNT : (N : ℝ) * τ ≤ T) :
    let M₁ := max C_L 1
    let Λ_φ := C_A + T * C_L * C_α * M₁
    ∀ n ≤ N, ∀ σ : Multiset ℕ, isFullFirstOrderConfig n σ →
      ‖fullFirstOrderState L α z ψ₀ τ n σ‖ ≤ ‖ψ₀‖ * (1 + τ * Λ_φ) ^ n * M₁ ^ σ.card := by
  intro M₁ Λ_φ n hn
  have hM₁_pos : 0 ≤ M₁ := le_trans zero_le_one (le_max_right C_L 1)
  have hΛ_nonneg : 0 ≤ Λ_φ := by positivity
  have hbase_ge_one : 1 ≤ 1 + τ * Λ_φ := by linarith [mul_nonneg hτ hΛ_nonneg]
  induction n with
  | zero => intro σ hσ; rw [isFullFirstOrderConfig_zero_iff] at hσ; subst hσ; simp
  | succ n ih =>
    intro σ hσ
    have hn_lt : n < N := Nat.lt_of_succ_le hn
    have htn : gridTime τ n ∈ Set.Icc 0 T := gridTime_mem_Icc hτ hn_lt.le hNT
    have hnT : (n : ℝ) * τ ≤ T := gridTime_le_of_le hτ hn_lt.le hNT
    let B_n := ‖ψ₀‖ * (1 + τ * Λ_φ) ^ n
    have hBn_nonneg : 0 ≤ B_n := by positivity
    by_cases hn_mem : n ∈ σ
    · let r := σ.count n
      let η := σ.filter (· ≠ n)
      have hη : isFullFirstOrderConfig n η := fun j hj ↦ by
        have hlt := hσ j (Multiset.mem_filter.1 hj).1
        have hne := (Multiset.mem_filter.1 hj).2
        omega
      have hstep : fullFirstOrderState L α z ψ₀ τ (n + 1) σ =
          ((L (gridTime τ n)) ^ r) (fullFirstOrderState L α z ψ₀ τ n η) := by
        rw [fullFirstOrderState_succ_raw]; simp [hn_mem, hη, r, η]
      rw [hstep]
      have hcard : η.card + r = σ.card := filter_ne_card_add_count σ n
      calc
        ‖((L (gridTime τ n)) ^ r) (fullFirstOrderState L α z ψ₀ τ n η)‖
          ≤ C_L ^ r * ‖fullFirstOrderState L α z ψ₀ τ n η‖ :=
            norm_pow_clm_apply_le (L (gridTime τ n)) hCL_pos (hCL _ htn) r _
        _ ≤ M₁ ^ r * (B_n * M₁ ^ η.card) := mul_le_mul (pow_le_pow_left₀ hCL_pos
            (le_max_left C_L 1) r) (ih hn_lt.le η hη) (norm_nonneg _) (pow_nonneg hM₁_pos r)
        _ = B_n * M₁ ^ σ.card := by rw [← hcard, pow_add]; ring
        _ ≤ ‖ψ₀‖ * (1 + τ * Λ_φ) ^ (n + 1) * M₁ ^ σ.card :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hbase_ge_one (Nat.le_succ n)) (norm_nonneg ψ₀))
              (pow_nonneg hM₁_pos σ.card)
    · have hσn : isFullFirstOrderConfig n σ := fun j hj ↦ by
        have hlt := hσ j hj; have hne : j ≠ n := fun h ↦ hn_mem (h ▸ hj); omega
      rw [fullFirstOrderState_succ_of_config L α z ψ₀ τ hσn]
      have hprop := (norm_euler_step_le hτ (hCA _ htn) _).trans
        (mul_le_mul_of_nonneg_left (ih hn_lt.le σ hσn) (by positivity))
      have hadj := norm_adj_sum_smul_le hCL_pos hCα_pos (hCL _ htn) (s := Finset.range n)
        (c := fun j ↦ α (gridTime τ n) (gridTime τ j))
        (v := fun j ↦ fullFirstOrderState L α z ψ₀ τ n (j ::ₘ σ)) (B := B_n * M₁ ^ (σ.card + 1))
        (fun j hj ↦ hCα _ htn _ (gridTime_mem_Icc hτ
          ((Finset.mem_range.1 hj).le.trans hn_lt.le) hNT))
        (fun j hj ↦ by
          simpa [B_n] using ih hn_lt.le (j ::ₘ σ)
            ((isFullFirstOrderConfig_cons_iff n j σ).2 ⟨Finset.mem_range.1 hj, hσn⟩))
      rw [Finset.card_range] at hadj
      have hmem_term :
          ‖τ • firstOrderFullMemoryOp L α τ n (fullFirstOrderState L α z ψ₀ τ n) σ‖ ≤
            τ * (T * C_L * C_α * M₁) * (B_n * M₁ ^ σ.card) := by
        rw [firstOrderFullMemoryOp_apply, smul_neg, norm_neg, norm_smul, norm_smul,
          Real.norm_of_nonneg hτ]
        have hfac : ((n : ℝ) * τ) * C_L * C_α * M₁ ≤ T * C_L * C_α * M₁ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnT hCL_pos) hCα_pos) hM₁_pos
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadj hτ) hτ).trans
          ((by rw [pow_succ]; ring :
            τ * (τ * (C_L * ((n : ℝ) * (C_α * (B_n * M₁ ^ (σ.card + 1)))))) =
              τ * (((n : ℝ) * τ) * C_L * C_α * M₁) * (B_n * M₁ ^ σ.card)).trans_le
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hτ) (by positivity)))
      exact ((norm_add_le _ _).trans (add_le_add hprop hmem_term)).trans_eq
        (by dsimp [B_n, Λ_φ]; rw [pow_succ]; ring)

/-- Uniform step-size-independent level-wise geometric bound on `fullFirstOrderState` derived
solely from `NmqsdRegularity`. -/
theorem NmqsdRegularity.exists_fullFirstOrderState_bound {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ}
    {z : ℝ → ℂ} {ψ₀ : H} {T : ℝ} (hreg : NmqsdRegularity L α z ψ₀ T) :
    ∃ C_φ > 0, ∃ M₁ > 0,
      ∀ (τ : ℝ) (N : ℕ), 0 ≤ τ → (N : ℝ) * τ ≤ T →
        ∀ n ≤ N, ∀ σ : Multiset ℕ, isFullFirstOrderConfig n σ →
          ‖fullFirstOrderState L α z ψ₀ τ n σ‖ ≤ C_φ * M₁ ^ σ.card := by
  rw [nmqsdRegularity_iff] at hreg
  rcases hreg with ⟨hT, ⟨C_A, hCA_pos, hCA⟩, ⟨C_L, hCL_pos, hCL⟩, ⟨C_α, hCα_pos, hCα⟩, _⟩
  let M₁ := max C_L 1
  let Λ_φ := C_A + T * C_L * C_α * M₁
  let C_φ := max 1 (‖ψ₀‖ * Real.exp (Λ_φ * T))
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right C_L 1)
  have hΛ_pos : 0 ≤ Λ_φ := by positivity
  refine ⟨C_φ, lt_of_lt_of_le zero_lt_one (le_max_left 1 _), M₁, hM₁_pos,
    fun τ N hτ hNT n hn σ hσ ↦ ?_⟩
  have hstep := fullFirstOrderState_norm_le_pow ψ₀ hT.le hCA_pos.le hCL_pos.le hCα_pos.le
    hCA hCL hCα hτ hNT n hn σ hσ
  have hexp : (1 + τ * Λ_φ) ^ n ≤ Real.exp (Λ_φ * T) := by
    calc
      (1 + τ * Λ_φ) ^ n ≤ (Real.exp (τ * Λ_φ)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (τ * Λ_φ)]) n
      _ = Real.exp (Λ_φ * ((n : ℝ) * τ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (Λ_φ * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (gridTime_le_of_le hτ hn hNT) hΛ_pos)
  exact hstep.trans <|
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (norm_nonneg ψ₀))
      (pow_nonneg hM₁_pos.le σ.card)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (pow_nonneg hM₁_pos.le σ.card))

/-- Pointwise hierarchy error `ψ_n^σ - φ_n^σ` between the implemented distinct-index scheme
and the full first-order Euler hierarchy. -/
def firstOrderError (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) (n : ℕ)
    (σ : Multiset ℕ) : H :=
  retainedFirstOrderState L α z ψ₀ τ n σ - fullFirstOrderState L α z ψ₀ τ n σ

/-- Unfolding identity for `firstOrderError`. -/
theorem firstOrderError_def (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ)
    (n : ℕ) :
    firstOrderError L α z ψ₀ τ n = fun σ ↦
      retainedFirstOrderState L α z ψ₀ τ n σ - fullFirstOrderState L α z ψ₀ τ n σ := by
  unfold firstOrderError; rfl

theorem firstOrderError_apply (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H)
    (τ : ℝ) (n : ℕ) (σ : Multiset ℕ) :
    firstOrderError L α z ψ₀ τ n σ =
      retainedFirstOrderState L α z ψ₀ τ n σ - fullFirstOrderState L α z ψ₀ τ n σ := by
  unfold firstOrderError; rfl

@[simp] theorem firstOrderError_zero (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H)
    (τ : ℝ) (σ : Multiset ℕ) : firstOrderError L α z ψ₀ τ 0 σ = 0 := by
  rw [firstOrderError_apply, retainedFirstOrderState_zero, fullFirstOrderState_zero, sub_self]

/-- Repeated-index memory defect vector dropped by the retained first-order memory operator on
configuration `σ` at step `n`. -/
def firstOrderDefectVec (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ)
    (n : ℕ) (σ : Multiset ℕ) : H :=
  τ ^ 2 • (ContinuousLinearMap.adjoint (L (gridTime τ n)))
    (∑ j ∈ (Finset.range n).filter (fun j ↦ j ∈ σ),
      α (gridTime τ n) (gridTime τ j) • fullFirstOrderState L α z ψ₀ τ n (j ::ₘ σ))

/-- Unfolding identity for `firstOrderDefectVec`. -/
theorem firstOrderDefectVec_def (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H)
    (τ : ℝ) (n : ℕ) :
    firstOrderDefectVec L α z ψ₀ τ n = fun σ ↦
      τ ^ 2 • (ContinuousLinearMap.adjoint (L (gridTime τ n)))
        (∑ j ∈ (Finset.range n).filter (fun j ↦ j ∈ σ),
          α (gridTime τ n) (gridTime τ j) • fullFirstOrderState L α z ψ₀ τ n (j ::ₘ σ)) := by
  unfold firstOrderDefectVec; rfl

@[simp] theorem firstOrderDefectVec_apply (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) (n : ℕ) (σ : Multiset ℕ) :
    firstOrderDefectVec L α z ψ₀ τ n σ =
      τ ^ 2 • (ContinuousLinearMap.adjoint (L (gridTime τ n)))
        (∑ j ∈ (Finset.range n).filter (fun j ↦ j ∈ σ),
          α (gridTime τ n) (gridTime τ j) • fullFirstOrderState L α z ψ₀ τ n (j ::ₘ σ)) := by
  unfold firstOrderDefectVec; rfl

/-- Exact error recursion for already-admissible configurations `σ` at step `n`, isolating the
repeated-index memory defect. -/
theorem firstOrderError_succ_of_config (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) {n : ℕ} {σ : Multiset ℕ} (hσ : isFirstOrderConfig n σ) :
    firstOrderError L α z ψ₀ τ (n + 1) σ =
      (ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ n))
          (firstOrderError L α z ψ₀ τ n σ) +
        τ • firstOrderRetainedMemoryOp L α τ n (firstOrderError L α z ψ₀ τ n) σ +
        firstOrderDefectVec L α z ψ₀ τ n σ := by
  let P_n := ContinuousLinearMap.id ℂ H + τ • stochPropOp L z (gridTime τ n)
  let L_adj := ContinuousLinearMap.adjoint (L (gridTime τ n))
  rw [firstOrderError_apply, retainedFirstOrderState_succ_of_config L α z ψ₀ τ hσ,
    fullFirstOrderState_succ_of_config L α z ψ₀ τ hσ.isFullFirstOrderConfig]
  have hprop_sub : P_n (retainedFirstOrderState L α z ψ₀ τ n σ) -
      P_n (fullFirstOrderState L α z ψ₀ τ n σ) = P_n (firstOrderError L α z ψ₀ τ n σ) := by
    rw [← map_sub, ← firstOrderError_apply]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun j ↦ j ∉ σ)
    (fun j ↦ α (gridTime τ n) (gridTime τ j) • fullFirstOrderState L α z ψ₀ τ n (j ::ₘ σ))).symm
  have hnot_f : (Finset.range n).filter (fun j ↦ ¬ j ∉ σ) =
      (Finset.range n).filter (fun j ↦ j ∈ σ) := by ext j; simp
  rw [hnot_f] at hsplit
  have hdiff :
      L_adj (∑ j ∈ (Finset.range n).filter (fun j ↦ j ∉ σ),
          α (gridTime τ n) (gridTime τ j) • retainedFirstOrderState L α z ψ₀ τ n (j ::ₘ σ)) -
        L_adj (∑ j ∈ (Finset.range n).filter (fun j ↦ j ∉ σ),
          α (gridTime τ n) (gridTime τ j) • fullFirstOrderState L α z ψ₀ τ n (j ::ₘ σ)) =
        L_adj (∑ j ∈ (Finset.range n).filter (fun j ↦ j ∉ σ),
          α (gridTime τ n) (gridTime τ j) • firstOrderError L α z ψ₀ τ n (j ::ₘ σ)) := by
    rw [← map_sub, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_sub, ← firstOrderError_apply]
  have hmem_sub :
      τ • firstOrderRetainedMemoryOp L α τ n (retainedFirstOrderState L α z ψ₀ τ n) σ -
        τ • firstOrderFullMemoryOp L α τ n (fullFirstOrderState L α z ψ₀ τ n) σ =
        τ • firstOrderRetainedMemoryOp L α τ n (firstOrderError L α z ψ₀ τ n) σ +
          firstOrderDefectVec L α z ψ₀ τ n σ := by
    rw [firstOrderRetainedMemoryOp_apply, firstOrderRetainedMemoryOp_apply,
      firstOrderFullMemoryOp_apply, firstOrderDefectVec_apply, hsplit, map_add]
    change τ • -(τ • L_adj _) - τ • -(τ • (L_adj _ + L_adj _)) =
      τ • -(τ • L_adj _) + τ ^ 2 • L_adj _
    rw [← hdiff, smul_neg, smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, ← sq,
      smul_add, smul_sub]
    abel
  change (P_n _ + _) - (P_n _ + _) = P_n _ + _ + _
  rw [show (P_n (retainedFirstOrderState L α z ψ₀ τ n σ) +
        τ • firstOrderRetainedMemoryOp L α τ n (retainedFirstOrderState L α z ψ₀ τ n) σ) -
      (P_n (fullFirstOrderState L α z ψ₀ τ n σ) +
        τ • firstOrderFullMemoryOp L α τ n (fullFirstOrderState L α z ψ₀ τ n) σ) =
      (P_n (retainedFirstOrderState L α z ψ₀ τ n σ) -
        P_n (fullFirstOrderState L α z ψ₀ τ n σ)) +
      (τ • firstOrderRetainedMemoryOp L α τ n (retainedFirstOrderState L α z ψ₀ τ n) σ -
        τ • firstOrderFullMemoryOp L α τ n (fullFirstOrderState L α z ψ₀ τ n) σ) by abel,
    hprop_sub, hmem_sub, add_assoc]

/-- Error propagation rule under the shared discrete initialization of a newly inserted grid
index `n`. -/
theorem firstOrderError_succ_cons_self (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) {n : ℕ} {η : Multiset ℕ} (hη : isFirstOrderConfig n η) :
    firstOrderError L α z ψ₀ τ (n + 1) (n ::ₘ η) =
      L (gridTime τ n) (firstOrderError L α z ψ₀ τ n η) := by
  rw [firstOrderError_apply, retainedFirstOrderState_succ_cons_self L α z ψ₀ τ hη,
    fullFirstOrderState_succ_cons_self L α z ψ₀ τ hη.isFullFirstOrderConfig,
    ← map_sub, ← firstOrderError_apply]

/-- Level-`k` maximum admissible error `max_{σ ∈ Σ_n^{(k)}} ‖e_n^σ‖` at step `n`, vanishing
automatically for `k > n`. -/
def firstOrderLevelError (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ)
    (n k : ℕ) : ℝ :=
  finsetSup₀ (firstOrderLevelFinset n k) fun σ ↦ ‖firstOrderError L α z ψ₀ τ n σ‖

/-- Unfolding identity for `firstOrderLevelError`. -/
theorem firstOrderLevelError_def (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H)
    (τ : ℝ) (n k : ℕ) :
    firstOrderLevelError L α z ψ₀ τ n k =
      (((firstOrderLevelFinset n k).sup
        (fun σ ↦ Real.toNNReal ‖firstOrderError L α z ψ₀ τ n σ‖) : ℝ≥0) : ℝ) := by
  unfold firstOrderLevelError finsetSup₀; rfl

theorem firstOrderLevelError_nonneg (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H)
    (τ : ℝ) (n k : ℕ) : 0 ≤ firstOrderLevelError L α z ψ₀ τ n k := by
  unfold firstOrderLevelError; exact finsetSup₀_nonneg _ _

theorem norm_firstOrderError_le_levelError (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) {n k : ℕ} {σ : Multiset ℕ} (hσ : σ ∈ firstOrderLevelFinset n k) :
    ‖firstOrderError L α z ψ₀ τ n σ‖ ≤ firstOrderLevelError L α z ψ₀ τ n k := by
  unfold firstOrderLevelError
  exact le_finsetSup₀ (fun η ↦ ‖firstOrderError L α z ψ₀ τ n η‖) hσ (norm_nonneg _)

@[simp] theorem firstOrderLevelError_zero_left (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) (k : ℕ) : firstOrderLevelError L α z ψ₀ τ 0 k = 0 := by
  refine le_antisymm ((finsetSup₀_le_iff _ _ le_rfl).2 fun σ _ ↦ ?_)
    (firstOrderLevelError_nonneg L α z ψ₀ τ 0 k)
  rw [firstOrderError_zero, norm_zero]

@[simp] theorem firstOrderLevelError_zero_right (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) (n : ℕ) :
    firstOrderLevelError L α z ψ₀ τ n 0 = ‖firstOrderError L α z ψ₀ τ n 0‖ := by
  unfold firstOrderLevelError
  rw [firstOrderLevelFinset_zero_right,
    finsetSup₀_singleton 0 (fun σ ↦ ‖firstOrderError L α z ψ₀ τ n σ‖) (norm_nonneg _)]

theorem firstOrderLevelError_eq_zero_of_lt (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) {n k : ℕ} (hnk : n < k) : firstOrderLevelError L α z ψ₀ τ n k = 0 := by
  unfold firstOrderLevelError; rw [firstOrderLevelFinset_eq_empty_of_lt hnk, finsetSup₀_empty]

/-- Level-`k` maximum repeated-index memory defect `D_n^{(k)}` at step `n`. -/
def firstOrderDefect (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ)
    (n k : ℕ) : ℝ :=
  finsetSup₀ (firstOrderLevelFinset n k) fun σ ↦ ‖firstOrderDefectVec L α z ψ₀ τ n σ‖

/-- Unfolding identity for `firstOrderDefect`. -/
theorem firstOrderDefect_def (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ)
    (n k : ℕ) :
    firstOrderDefect L α z ψ₀ τ n k =
      (((firstOrderLevelFinset n k).sup
        (fun σ ↦ Real.toNNReal ‖firstOrderDefectVec L α z ψ₀ τ n σ‖) : ℝ≥0) : ℝ) := by
  unfold firstOrderDefect finsetSup₀; rfl

theorem firstOrderDefect_nonneg (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H)
    (τ : ℝ) (n k : ℕ) : 0 ≤ firstOrderDefect L α z ψ₀ τ n k := by
  unfold firstOrderDefect; exact finsetSup₀_nonneg _ _

@[simp] theorem firstOrderDefect_zero_right (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) (n : ℕ) : firstOrderDefect L α z ψ₀ τ n 0 = 0 := by
  unfold firstOrderDefect
  rw [firstOrderLevelFinset_zero_right,
    finsetSup₀_singleton 0 (fun σ ↦ ‖firstOrderDefectVec L α z ψ₀ τ n σ‖) (norm_nonneg _),
    firstOrderDefectVec_apply]
  have hf : (Finset.range n).filter (fun j ↦ j ∈ (0 : Multiset ℕ)) = ∅ := by ext j; simp
  rw [hf]; simp

/-- Level-wise bound `D_n^{(k)} ≤ τ^2 C_L k C_α C_φ M_1^{k+1}` on the repeated-index memory
defect. -/
theorem firstOrderDefect_le {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} {ψ₀ : H}
    {T τ C_L C_α C_φ M₁ : ℝ} {n N : ℕ} (hCL_pos : 0 ≤ C_L) (hCα_pos : 0 ≤ C_α)
    (hCφ_pos : 0 ≤ C_φ) (hM₁_pos : 0 ≤ M₁) (hCL : ∀ t ∈ Set.Icc 0 T, ‖L t‖ ≤ C_L)
    (hCα : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ‖α t s‖ ≤ C_α)
    (hφ : ∀ σ : Multiset ℕ, isFullFirstOrderConfig n σ →
      ‖fullFirstOrderState L α z ψ₀ τ n σ‖ ≤ C_φ * M₁ ^ σ.card)
    (hτ : 0 ≤ τ) (hn : n < N) (hNT : (N : ℝ) * τ ≤ T) (k : ℕ) :
    firstOrderDefect L α z ψ₀ τ n k ≤
      τ ^ 2 * C_L * (k : ℝ) * C_α * C_φ * M₁ ^ (k + 1) := by
  refine (finsetSup₀_le_iff _ _ (by positivity)).2 fun σ hσ_mem ↦ ?_
  rcases mem_firstOrderLevelFinset_iff.1 hσ_mem with ⟨hσ, hcard⟩
  have htn : gridTime τ n ∈ Set.Icc 0 T := gridTime_mem_Icc hτ hn.le hNT
  have hfeq : (Finset.range n).filter (fun j ↦ j ∈ σ) = σ.toFinset := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Multiset.mem_toFinset,
      and_iff_right_iff_imp]; exact fun hj ↦ hσ.lt_of_mem hj
  have hadj := norm_adj_sum_smul_le hCL_pos hCα_pos (hCL _ htn)
    (s := (Finset.range n).filter (fun j ↦ j ∈ σ))
    (c := fun j ↦ α (gridTime τ n) (gridTime τ j))
    (v := fun j ↦ fullFirstOrderState L α z ψ₀ τ n (j ::ₘ σ)) (B := C_φ * M₁ ^ (k + 1))
    (fun j hj ↦ hCα _ htn _ (gridTime_mem_Icc hτ
      ((Finset.mem_range.1 (Finset.mem_filter.1 hj).1).le.trans hn.le) hNT))
    (fun j hj ↦ by
      simpa [hcard] using hφ (j ::ₘ σ) ((isFullFirstOrderConfig_cons_iff n j σ).2
        ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, hσ.isFullFirstOrderConfig⟩))
  rw [hfeq, Multiset.toFinset_card_of_nodup hσ.nodup, hcard] at hadj
  rw [firstOrderDefectVec_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg τ), hfeq]
  exact (mul_le_mul_of_nonneg_left hadj (sq_nonneg τ)).trans_eq (by ring)

/-- Geometrically weighted hierarchy error `max_{0 ≤ k ≤ n} r^k E_n^{(k)}` across all admissible
levels at step `n`. -/
def firstOrderWeightedError (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ r : ℝ)
    (n : ℕ) : ℝ :=
  finsetSup₀ (Finset.range (n + 1)) fun k ↦ r ^ k * firstOrderLevelError L α z ψ₀ τ n k

/-- Unfolding identity for `firstOrderWeightedError`. -/
theorem firstOrderWeightedError_def (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H)
    (τ r : ℝ) (n : ℕ) :
    firstOrderWeightedError L α z ψ₀ τ r n =
      (((Finset.range (n + 1)).sup
        (fun k ↦ Real.toNNReal (r ^ k * firstOrderLevelError L α z ψ₀ τ n k)) : ℝ≥0) : ℝ) := by
  unfold firstOrderWeightedError finsetSup₀; rfl

theorem firstOrderWeightedError_nonneg (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ r : ℝ) (n : ℕ) : 0 ≤ firstOrderWeightedError L α z ψ₀ τ r n := by
  unfold firstOrderWeightedError; exact finsetSup₀_nonneg _ _

theorem mul_levelError_le_weightedError (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) {r : ℝ} (hr : 0 ≤ r) {n k : ℕ} (hk : k ≤ n) :
    r ^ k * firstOrderLevelError L α z ψ₀ τ n k ≤ firstOrderWeightedError L α z ψ₀ τ r n := by
  unfold firstOrderWeightedError
  exact le_finsetSup₀ (fun m ↦ r ^ m * firstOrderLevelError L α z ψ₀ τ n m)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    (mul_nonneg (pow_nonneg hr k) (firstOrderLevelError_nonneg L α z ψ₀ τ n k))

@[simp] theorem firstOrderWeightedError_zero (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ r : ℝ) : firstOrderWeightedError L α z ψ₀ τ r 0 = 0 := by
  refine le_antisymm ((finsetSup₀_le_iff _ _ le_rfl).2 fun k _ ↦ ?_)
    (firstOrderWeightedError_nonneg L α z ψ₀ τ r 0)
  rw [firstOrderLevelError_zero_left, mul_zero]

private lemma norm_oldConfig_error_succ_le {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ}
    (ψ₀ : H) {T τ C_A C_L C_α : ℝ} {n N k : ℕ} {σ : Multiset ℕ}
    (hCL_pos : 0 ≤ C_L) (hCα_pos : 0 ≤ C_α)
    (hCA : ∀ t ∈ Set.Icc 0 T, ‖stochPropOp L z t‖ ≤ C_A)
    (hCL : ∀ t ∈ Set.Icc 0 T, ‖L t‖ ≤ C_L)
    (hCα : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ‖α t s‖ ≤ C_α)
    (hτ : 0 ≤ τ) (hn : n < N) (hNT : (N : ℝ) * τ ≤ T)
    (hσ_mem : σ ∈ firstOrderLevelFinset n k) :
    ‖firstOrderError L α z ψ₀ τ (n + 1) σ‖ ≤
      (1 + τ * C_A) * firstOrderLevelError L α z ψ₀ τ n k +
        τ * C_L * (T * C_α) * firstOrderLevelError L α z ψ₀ τ n (k + 1) +
        firstOrderDefect L α z ψ₀ τ n k := by
  rcases mem_firstOrderLevelFinset_iff.1 hσ_mem with ⟨hσ, hcard⟩
  have htn : gridTime τ n ∈ Set.Icc 0 T := gridTime_mem_Icc hτ hn.le hNT
  have hnT : (n : ℝ) * τ ≤ T := gridTime_le_of_le hτ hn.le hNT
  have hCA_pos : 0 ≤ C_A := (norm_nonneg _).trans (hCA _ htn)
  rw [firstOrderError_succ_of_config L α z ψ₀ τ hσ]
  have h1 := (norm_euler_step_le hτ (hCA _ htn) _).trans
    (mul_le_mul_of_nonneg_left (norm_firstOrderError_le_levelError L α z ψ₀ τ hσ_mem)
      (by positivity))
  have hadj := norm_adj_sum_smul_le hCL_pos hCα_pos (hCL _ htn)
    (s := (Finset.range n).filter (fun j ↦ j ∉ σ))
    (c := fun j ↦ α (gridTime τ n) (gridTime τ j))
    (v := fun j ↦ firstOrderError L α z ψ₀ τ n (j ::ₘ σ))
    (B := firstOrderLevelError L α z ψ₀ τ n (k + 1))
    (fun j hj ↦ hCα _ htn _ (gridTime_mem_Icc hτ
      ((Finset.mem_range.1 (Finset.mem_filter.1 hj).1).le.trans hn.le) hNT))
    (fun j hj ↦ by
      rcases Finset.mem_filter.1 hj with ⟨hj_r, hj_not⟩
      exact norm_firstOrderError_le_levelError L α z ψ₀ τ (mem_firstOrderLevelFinset_iff.2
        ⟨(isFirstOrderConfig_cons_iff n j σ).2 ⟨hj_not, Finset.mem_range.1 hj_r, hσ⟩,
          by simp [hcard]⟩))
  have hcard_le : (((Finset.range n).filter (fun j ↦ j ∉ σ)).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_filter_le (Finset.range n) (fun j ↦ j ∉ σ)).trans_eq
      (Finset.card_range n)
  have hEk1 := firstOrderLevelError_nonneg L α z ψ₀ τ n (k + 1)
  have h2 :
      ‖τ • firstOrderRetainedMemoryOp L α τ n (firstOrderError L α z ψ₀ τ n) σ‖ ≤
        τ * C_L * (T * C_α) * firstOrderLevelError L α z ψ₀ τ n (k + 1) := by
    rw [firstOrderRetainedMemoryOp_apply, smul_neg, norm_neg, norm_smul, norm_smul,
      Real.norm_of_nonneg hτ]
    have hadj' := hadj.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcard_le (by positivity)) hCL_pos)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadj' hτ) hτ).trans
      ((by ring :
          τ * (τ * (C_L * ((n : ℝ) * (C_α * firstOrderLevelError L α z ψ₀ τ n (k + 1))))) =
            τ * C_L * (((n : ℝ) * τ) * C_α) * firstOrderLevelError L α z ψ₀ τ n (k + 1)).trans_le
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnT hCα_pos)
            (mul_nonneg hτ hCL_pos)) hEk1))
  have h3 : ‖firstOrderDefectVec L α z ψ₀ τ n σ‖ ≤ firstOrderDefect L α z ψ₀ τ n k :=
    le_finsetSup₀ (fun η ↦ ‖firstOrderDefectVec L α z ψ₀ τ n η‖) hσ_mem (norm_nonneg _)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add h1 h2) h3)

/-- Closed discrete Grönwall recursion for the full weighted hierarchy error `𝓔_n`, combining
the arithmetico-geometric defect tail on already-admissible configurations with the insertion
contraction `r * C_L ≤ 1` on newly generated configurations. -/
theorem firstOrderWeightedError_succ_le {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ}
    {ψ₀ : H} {T τ r C_A C_L C_α C_φ M₁ : ℝ} {n N : ℕ}
    (hT : 0 ≤ T) (hCA_pos : 0 ≤ C_A) (hCL_pos : 0 ≤ C_L) (hCα_pos : 0 ≤ C_α)
    (hCφ_pos : 0 ≤ C_φ) (hM₁_pos : 0 ≤ M₁)
    (hr_pos : 0 < r) (hrM : r * M₁ < 1) (hrCL : r * C_L ≤ 1)
    (hCA : ∀ t ∈ Set.Icc 0 T, ‖stochPropOp L z t‖ ≤ C_A)
    (hCL : ∀ t ∈ Set.Icc 0 T, ‖L t‖ ≤ C_L)
    (hCα : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ‖α t s‖ ≤ C_α)
    (hφ : ∀ σ : Multiset ℕ, isFullFirstOrderConfig n σ →
      ‖fullFirstOrderState L α z ψ₀ τ n σ‖ ≤ C_φ * M₁ ^ σ.card)
    (hτ : 0 ≤ τ) (hn : n < N) (hNT : (N : ℝ) * τ ≤ T) :
    let D_r := C_L * C_α * C_φ * M₁ * ((r * M₁) / (1 - r * M₁) ^ 2)
    let Λ_r := C_A + C_L * (T * C_α) / r
    firstOrderWeightedError L α z ψ₀ τ r (n + 1) ≤
      (1 + τ * Λ_r) * firstOrderWeightedError L α z ψ₀ τ r n + τ ^ 2 * D_r := by
  intro D_r Λ_r
  let E_n := firstOrderWeightedError L α z ψ₀ τ r n
  have hrM_nonneg : 0 ≤ r * M₁ := mul_nonneg hr_pos.le hM₁_pos
  have hDr_nonneg : 0 ≤ D_r := by positivity
  have hΛr_nonneg : 0 ≤ Λ_r := by positivity
  have hEn_nonneg : 0 ≤ E_n := firstOrderWeightedError_nonneg L α z ψ₀ τ r n
  have hRHS_nonneg : 0 ≤ (1 + τ * Λ_r) * E_n + τ ^ 2 * D_r := by positivity
  have htn : gridTime τ n ∈ Set.Icc 0 T := gridTime_mem_Icc hτ hn.le hNT
  have hold_weighted : ∀ k ≤ n, ∀ σ ∈ firstOrderLevelFinset n k,
      r ^ k * ‖firstOrderError L α z ψ₀ τ (n + 1) σ‖ ≤ (1 + τ * Λ_r) * E_n + τ ^ 2 * D_r := by
    intro k hk σ hσ_mem
    have hold := norm_oldConfig_error_succ_le ψ₀ hCL_pos hCα_pos hCA hCL hCα hτ hn hNT hσ_mem
    have hdef := firstOrderDefect_le hCL_pos hCα_pos hCφ_pos hM₁_pos hCL hCα hφ hτ hn hNT k
    have hterm1 : r ^ k * ((1 + τ * C_A) * firstOrderLevelError L α z ψ₀ τ n k) ≤
        (1 + τ * C_A) * E_n := by
      have hk_w := mul_levelError_le_weightedError L α z ψ₀ τ hr_pos.le hk
      exact ((by ring : r ^ k * ((1 + τ * C_A) * firstOrderLevelError L α z ψ₀ τ n k) =
        (1 + τ * C_A) * (r ^ k * firstOrderLevelError L α z ψ₀ τ n k)).trans_le
        (mul_le_mul_of_nonneg_left hk_w (by positivity)))
    have hshift : r ^ k * firstOrderLevelError L α z ψ₀ τ n (k + 1) ≤ E_n / r := by
      rcases eq_or_lt_of_le hk with rfl | hk_lt
      · rw [firstOrderLevelError_eq_zero_of_lt L α z ψ₀ τ (Nat.lt_succ_self k), mul_zero]
        exact div_nonneg hEn_nonneg hr_pos.le
      · rw [le_div_iff₀ hr_pos]
        exact ((by rw [pow_succ]; ring :
          r ^ k * firstOrderLevelError L α z ψ₀ τ n (k + 1) * r =
            r ^ (k + 1) * firstOrderLevelError L α z ψ₀ τ n (k + 1)).trans_le
          (mul_levelError_le_weightedError L α z ψ₀ τ hr_pos.le hk_lt))
    have hterm2 : r ^ k * (τ * C_L * (T * C_α) * firstOrderLevelError L α z ψ₀ τ n (k + 1)) ≤
        (τ * (C_L * (T * C_α) / r)) * E_n :=
      ((by ring : r ^ k * (τ * C_L * (T * C_α) * firstOrderLevelError L α z ψ₀ τ n (k + 1)) =
          (τ * C_L * (T * C_α)) * (r ^ k * firstOrderLevelError L α z ψ₀ τ n (k + 1))).trans_le
        (mul_le_mul_of_nonneg_left hshift (by positivity))).trans_eq (by ring)
    have hterm3 : r ^ k * firstOrderDefect L α z ψ₀ τ n k ≤ τ ^ 2 * D_r :=
      (mul_le_mul_of_nonneg_left hdef (pow_nonneg hr_pos.le k)).trans
        (((by rw [pow_succ, mul_pow]; ring :
            r ^ k * (τ ^ 2 * C_L * (k : ℝ) * C_α * C_φ * M₁ ^ (k + 1)) =
              τ ^ 2 * (C_L * C_α * C_φ * M₁) * ((k : ℝ) * (r * M₁) ^ k)).trans_le
          (mul_le_mul_of_nonneg_left (le_tsum_nat_mul_geometric hrM_nonneg hrM k)
            (by positivity))).trans_eq (by dsimp [D_r]; ring))
    exact (mul_le_mul_of_nonneg_left hold (pow_nonneg hr_pos.le k)).trans
      ((by ring : r ^ k * ((1 + τ * C_A) * firstOrderLevelError L α z ψ₀ τ n k +
          τ * C_L * (T * C_α) * firstOrderLevelError L α z ψ₀ τ n (k + 1) +
          firstOrderDefect L α z ψ₀ τ n k) =
        r ^ k * ((1 + τ * C_A) * firstOrderLevelError L α z ψ₀ τ n k) +
          r ^ k * (τ * C_L * (T * C_α) * firstOrderLevelError L α z ψ₀ τ n (k + 1)) +
          r ^ k * firstOrderDefect L α z ψ₀ τ n k).trans_le
        ((add_le_add (add_le_add hterm1 hterm2) hterm3).trans_eq (by dsimp [Λ_r]; ring)))
  refine (finsetSup₀_le_iff _ _ hRHS_nonneg).2 fun k hk_mem ↦ ?_
  have hk : k ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_mem)
  have hrpow_pos : 0 < r ^ k := pow_pos hr_pos k
  rw [← le_div_iff₀' hrpow_pos]
  refine (finsetSup₀_le_iff _ _ (div_nonneg hRHS_nonneg hrpow_pos.le)).2 fun σ hσ_mem ↦ ?_
  rw [le_div_iff₀' hrpow_pos]
  cases k with
  | zero =>
    rw [firstOrderLevelFinset_zero_right, Finset.mem_singleton] at hσ_mem; subst hσ_mem
    exact hold_weighted 0 (Nat.zero_le n) 0
      (by rw [firstOrderLevelFinset_zero_right]; exact Finset.mem_singleton_self 0)
  | succ m =>
    have hm_le : m ≤ n := Nat.le_of_succ_le_succ hk
    rw [firstOrderLevelFinset_succ_succ, Finset.mem_union, Finset.mem_image] at hσ_mem
    rcases hσ_mem with hσ_old | ⟨η, hη_mem, rfl⟩
    · rcases eq_or_lt_of_le hm_le with rfl | hm_lt
      · rw [firstOrderLevelFinset_eq_empty_of_lt (Nat.lt_succ_self m)] at hσ_old
        exact False.elim (Finset.notMem_empty σ hσ_old)
      · exact hold_weighted (m + 1) hm_lt σ hσ_old
    · rw [firstOrderError_succ_cons_self L α z ψ₀ τ (mem_firstOrderLevelFinset_iff.1 hη_mem).1]
      have hL_bound := ((L (gridTime τ n)).le_opNorm _).trans
        (mul_le_mul (hCL _ htn) (norm_firstOrderError_le_levelError L α z ψ₀ τ hη_mem)
          (norm_nonneg _) hCL_pos)
      have hnew : r ^ (m + 1) * ‖L (gridTime τ n) (firstOrderError L α z ψ₀ τ n η)‖ ≤ E_n :=
        (mul_le_mul_of_nonneg_left hL_bound hrpow_pos.le).trans
          (((by rw [pow_succ]; ring :
              r ^ (m + 1) * (C_L * firstOrderLevelError L α z ψ₀ τ n m) =
                (r * C_L) * (r ^ m * firstOrderLevelError L α z ψ₀ τ n m)).trans_le
            (mul_le_mul_of_nonneg_right hrCL (mul_nonneg (pow_nonneg hr_pos.le m)
              (firstOrderLevelError_nonneg L α z ψ₀ τ n m)))).trans
            ((one_mul _).trans_le (mul_levelError_le_weightedError L α z ψ₀ τ hr_pos.le hm_le)))
      exact hnew.trans ((by ring : E_n = 1 * E_n + 0).trans_le
        (add_le_add (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hτ hΛr_nonneg])
          hEn_nonneg) (by positivity)))

/-- Consistency of the retained distinct-index first-order memory operator: under the finite-time
regularity assumption, there exists a step-size-independent constant `C_T > 0` such that the
physical-state discrepancy between the retained first-order scheme and the full first-order Euler
hierarchy is bounded by `C_T * τ` uniformly over all `0 ≤ n ≤ N` whenever `0 ≤ τ` and
`N * τ ≤ T`. -/
theorem thm_error_first_order {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} {ψ₀ : H}
    {T : ℝ} (hreg : NmqsdRegularity L α z ψ₀ T) :
    ∃ C_T > 0, ∀ (τ : ℝ) (N : ℕ), 0 ≤ τ → (N : ℝ) * τ ≤ T →
      ∀ n ≤ N,
        ‖retainedFirstOrderState L α z ψ₀ τ n 0 -
            fullFirstOrderState L α z ψ₀ τ n 0‖ ≤ C_T * τ := by
  obtain ⟨C_φ, hCφ_pos, M₁, hM₁_pos, hφ_bound⟩ := hreg.exists_fullFirstOrderState_bound
  rw [nmqsdRegularity_iff] at hreg
  rcases hreg with ⟨hT, ⟨C_A, hCA_pos, hCA⟩, ⟨C_L, hCL_pos, hCL⟩, ⟨C_α, hCα_pos, hCα⟩, _⟩
  let B := max M₁ C_L
  have hB_pos : 0 < B := lt_of_lt_of_le hM₁_pos (le_max_left M₁ C_L)
  let r := (2 * B)⁻¹
  have hr_pos : 0 < r := inv_pos.2 (mul_pos zero_lt_two hB_pos)
  have hrB_eq : r * B = 1 / 2 := by dsimp [r]; field_simp [hB_pos.ne']
  have hrM_lt : r * M₁ < 1 := by
    have := (mul_le_mul_of_nonneg_left (le_max_left M₁ C_L) hr_pos.le).trans_eq hrB_eq; linarith
  have hrCL_le : r * C_L ≤ 1 := by
    have := (mul_le_mul_of_nonneg_left (le_max_right M₁ C_L) hr_pos.le).trans_eq hrB_eq; linarith
  let D_r := C_L * C_α * C_φ * M₁ * ((r * M₁) / (1 - r * M₁) ^ 2)
  let Λ_r := C_A + C_L * (T * C_α) / r
  have h1sub_pos : 0 < 1 - r * M₁ := by linarith
  have hDr_pos : 0 < D_r := by positivity
  have hΛr_pos : 0 < Λ_r := by positivity
  let C_T := D_r * ((Real.exp (Λ_r * T) - 1) / Λ_r)
  have hexp_sub_pos : 0 < Real.exp (Λ_r * T) - 1 :=
    sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hΛr_pos hT))
  refine ⟨C_T, mul_pos hDr_pos (div_pos hexp_sub_pos hΛr_pos), fun τ N hτ hNT n hn ↦ ?_⟩
  have hstep : ∀ m < N,
      firstOrderWeightedError L α z ψ₀ τ r (m + 1) ≤
        (1 + τ * Λ_r) * firstOrderWeightedError L α z ψ₀ τ r m + τ ^ 2 * D_r := fun m hm ↦
    firstOrderWeightedError_succ_le hT.le hCA_pos.le hCL_pos.le hCα_pos.le
      hCφ_pos.le hM₁_pos.le hr_pos hrM_lt hrCL_le hCA hCL hCα
      (hφ_bound τ N hτ hNT m hm.le) hτ hm hNT
  have hgronwall := discrete_gronwall_first_order hτ hΛr_pos hDr_pos.le hNT
    (by simp) hstep n hn
  have hphys :
      ‖retainedFirstOrderState L α z ψ₀ τ n 0 - fullFirstOrderState L α z ψ₀ τ n 0‖ ≤
        firstOrderWeightedError L α z ψ₀ τ r n := by
    rw [← firstOrderError_apply, ← firstOrderLevelError_zero_right]
    simpa using mul_levelError_le_weightedError L α z ψ₀ τ hr_pos.le (Nat.zero_le n)
  exact hphys.trans (hgronwall.trans_eq (by dsimp [C_T]; ring))

/-- Iterated push-forward diagrammatic hierarchy generated by repeatedly applying
`firstOrderDiagramStep` from the physical initial state `ψ₀`. -/
def firstOrderDiagramIter (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (τ : ℝ) :
    ℕ → Multiset ℕ → H
  | 0, σ => if σ = 0 then ψ₀ else 0
  | n + 1, σ => firstOrderDiagramStep L α z τ n (firstOrderDiagramIter L α z ψ₀ τ n) σ

theorem firstOrderDiagramIter_zero (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H)
    (τ : ℝ) (σ : Multiset ℕ) :
    firstOrderDiagramIter L α z ψ₀ τ 0 σ = if σ = 0 then ψ₀ else 0 := by
  unfold firstOrderDiagramIter; rfl

theorem firstOrderDiagramIter_succ (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H)
    (τ : ℝ) (n : ℕ) (σ : Multiset ℕ) :
    firstOrderDiagramIter L α z ψ₀ τ (n + 1) σ =
      firstOrderDiagramStep L α z τ n (firstOrderDiagramIter L α z ψ₀ τ n) σ := by
  unfold firstOrderDiagramIter; rfl

/-- Exact global equivalence between the iterated diagrammatic Algorithm 3.1 implementation
`firstOrderDiagramIter` and the retained hierarchy `retainedFirstOrderState`. -/
theorem firstOrderDiagramIter_eq_retained (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ)
    (ψ₀ : H) (τ : ℝ) :
    ∀ (n : ℕ) (σ : Multiset ℕ),
      firstOrderDiagramIter L α z ψ₀ τ n σ = retainedFirstOrderState L α z ψ₀ τ n σ
  | 0, σ => by rw [firstOrderDiagramIter_zero, retainedFirstOrderState_zero]
  | n + 1, σ => by
    rw [firstOrderDiagramIter_succ]
    have hprev : firstOrderDiagramIter L α z ψ₀ τ n =
        retainedFirstOrderState L α z ψ₀ τ n :=
      funext (firstOrderDiagramIter_eq_retained L α z ψ₀ τ n)
    rw [hprev, firstOrderDiagramStep_eq_retained_succ]

/-- Corollary of Theorem 3.2 (`thm_error_first_order`) for the iterated diagrammatic Algorithm 3.1
hierarchy (`firstOrderDiagramIter`): the physical-state discrepancy against the full first-order
Euler hierarchy is `O(τ)` uniformly on `[0, T]`. -/
theorem thm_firstOrderDiagram_error {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} {ψ₀ : H}
    {T : ℝ} (hreg : NmqsdRegularity L α z ψ₀ T) :
    ∃ C_T > 0, ∀ (τ : ℝ) (N : ℕ), 0 ≤ τ → (N : ℝ) * τ ≤ T →
      ∀ n ≤ N,
        ‖firstOrderDiagramIter L α z ψ₀ τ n 0 - fullFirstOrderState L α z ψ₀ τ n 0‖ ≤
          C_T * τ := by
  obtain ⟨C_T, hCT, hbound⟩ := thm_error_first_order hreg
  exact ⟨C_T, hCT, fun τ N hτ hNT n hn ↦ by
    simpa [firstOrderDiagramIter_eq_retained] using hbound τ N hτ hNT n hn⟩

end ConsistencyAnalysis

end Papers.arxiv_2607_25427
