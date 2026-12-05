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

/-!
# Load Balance and Stochasticity Preservation

This module formalizes the stochasticity preservation properties of the topology-updated
load-transfer matrix `P⁺` and the total-load balance under failed-load redistribution.

## Main declarations

- `CascadingFailure.topologyUpdate_nonneg`, `CascadingFailure.topologyUpdate_row_sum_surviving`,
  `CascadingFailure.topologyUpdate_row_sum_not_mem`,
  `CascadingFailure.topologyUpdate_mem_rowStochastic`: nonnegativity and row stochasticity of
  `topologyUpdate P S F`.
- `CascadingFailure.topologyUpdate_transpose`,
  `CascadingFailure.topologyUpdate_mem_doublyStochastic`: preservation of symmetry and double
  stochasticity by `topologyUpdate`.
- `CascadingFailure.trajectory_rowStochastic_of_isIsolatedOff`,
  `CascadingFailure.trajectory_rowStochastic`,
  `CascadingFailure.trajectory_doublyStochastic_of_isIsolatedOff`,
  `CascadingFailure.trajectory_doublyStochastic`: preservation of row and double stochasticity
  along discrete-time cascade trajectories.
- `CascadingFailure.sum_intermediateLoad_eq`, `CascadingFailure.intermediateLoad_failed`,
  `CascadingFailure.sum_surviving_intermediateLoad`: total-load conservation of the intermediate
  load `xhat` and its restriction to surviving nodes.
- `CascadingFailure.sum_stateUpdate_eq`, `CascadingFailure.sum_stateUpdate_eq_of_isIsolatedOff`,
  `CascadingFailure.sum_stateUpdate_eq_of_unserved_eq_zero`,
  `CascadingFailure.sum_stateUpdate_le`, `CascadingFailure.sum_stateUpdate_eq_iff`: total-load
  balance, lossless redistribution, and load-reduction characterizations under `stateUpdate`.

## Source correspondence

Formalizes the first half of Section 3 (`sections/analysis.tex`, `arXiv:2611.24628v1`):
- Proposition 1 (`\label{prop:stochasticity}`) and `\label{eq:prop1-rowsum}`:
  `topologyUpdate_nonneg`, `topologyUpdate_row_sum_surviving`, `topologyUpdate_row_sum_not_mem`,
  `topologyUpdate_mem_rowStochastic`, `topologyUpdate_transpose`,
  `topologyUpdate_mem_doublyStochastic`, and trajectory corollaries.
- Proposition 2 (`\label{prop:load-balance}`), `\label{eq:total-load-balance}`,
  `\label{eq:xhat-failed}`, `\label{eq:surviving-intermediate}`, `\label{eq:prop2-chain}`, and
  the lossless / total-load reduction corollaries:
  `sum_intermediateLoad_eq`, `intermediateLoad_failed`, `sum_surviving_intermediateLoad`,
  `sum_stateUpdate_eq`, `sum_stateUpdate_eq_of_isIsolatedOff`,
  `sum_stateUpdate_eq_of_unserved_eq_zero`, `sum_stateUpdate_le`, `sum_stateUpdate_eq_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace CascadingFailure

open Finset Matrix

/-! ### Proposition 1: Stochasticity preservation under topology update -/

section StochasticityPreservation

variable {V : Type*}

/-- Entrywise nonnegativity is preserved by `topologyUpdate`. -/
theorem topologyUpdate_nonneg [DecidableEq V] {P : Matrix V V ℝ} (S F : Finset V)
    (hP : ∀ i j, 0 ≤ P i j) (i j : V) :
    0 ≤ topologyUpdate P S F i j := by
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · by_cases hji : j = i
      · subst hji
        rw [topologyUpdate_apply_surviving_diag P S F hi]
        exact add_nonneg (hP _ _) (Finset.sum_nonneg fun _ _ ↦ hP _ _)
      · rw [topologyUpdate_apply_surviving_offDiag P S F hi hj hji]
        exact hP _ _
    · rw [topologyUpdate_apply_surviving_not_mem P S F hi hj]
  · rw [topologyUpdate_apply_not_mem P S F hi j]
    split_ifs <;> norm_num

section Fintype

variable [Fintype V] [DecidableEq V]

/-- For a surviving node `i ∈ S`, the row sum of `topologyUpdate P S F` equals `1` provided `S`
and `F` are disjoint, `P i j = 0` outside `S ∪ F`, and row `i` of `P` sums to `1`. -/
theorem topologyUpdate_row_sum_surviving {P : Matrix V V ℝ} {S F : Finset V}
    (hdisj : Disjoint S F) (hzero : ∀ i ∈ S, ∀ j ∉ S ∪ F, P i j = 0)
    (hsum : ∀ i, ∑ j, P i j = 1) {i : V} (hi : i ∈ S) :
    ∑ j, topologyUpdate P S F i j = 1 := by
  have hS : ∑ j, topologyUpdate P S F i j = ∑ j ∈ S, topologyUpdate P S F i j := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro j _ hj
    exact topologyUpdate_apply_surviving_not_mem P S F hi hj
  rw [hS, ← Finset.add_sum_erase S (fun j ↦ topologyUpdate P S F i j) hi]
  rw [topologyUpdate_apply_surviving_diag P S F hi]
  have h_off : ∑ j ∈ S.erase i, topologyUpdate P S F i j = ∑ j ∈ S.erase i, P i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hne, hjS⟩ := Finset.mem_erase.mp hj
    exact topologyUpdate_apply_surviving_offDiag P S F hi hjS hne
  rw [h_off, add_right_comm, Finset.add_sum_erase S (fun j ↦ P i j) hi]
  rw [← Finset.sum_union hdisj]
  have hSF : ∑ j ∈ S ∪ F, P i j = ∑ j, P i j := by
    rw [← Finset.sum_subset (Finset.subset_univ (S ∪ F))]
    intro j _ hj
    exact hzero i hi j hj
  rw [hSF, hsum i]

/-- For any non-surviving node `i ∉ S`, the row sum of `topologyUpdate P S F` equals `1`. -/
theorem topologyUpdate_row_sum_not_mem (P : Matrix V V ℝ) (S F : Finset V) {i : V}
    (hi : i ∉ S) :
    ∑ j, topologyUpdate P S F i j = 1 := by
  simp [topologyUpdate_apply_not_mem P S F hi]

/-- Updating a row-stochastic matrix `P` via `topologyUpdate P S F` preserves row stochasticity
when `S` and `F` are disjoint and surviving rows vanish outside `S ∪ F`. -/
theorem topologyUpdate_mem_rowStochastic {P : Matrix V V ℝ} {S F : Finset V}
    (hP : P ∈ Matrix.rowStochastic ℝ V) (hdisj : Disjoint S F)
    (hzero : ∀ i ∈ S, ∀ j ∉ S ∪ F, P i j = 0) :
    topologyUpdate P S F ∈ Matrix.rowStochastic ℝ V := by
  rw [Matrix.mem_rowStochastic_iff_sum] at hP ⊢
  refine ⟨topologyUpdate_nonneg S F hP.1, fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · exact topologyUpdate_row_sum_surviving hdisj hzero hP.2 hi
  · exact topologyUpdate_row_sum_not_mem P S F hi

/-- If `P` is row stochastic and isolates `(A_set)ᶜ`, then `topologyUpdate` at
`(surviving A_set x c, newlyFailed A_set x c)` is row stochastic. -/
theorem topologyUpdate_mem_rowStochastic_of_isIsolatedOff {P : Matrix V V ℝ} {A_set : Finset V}
    (x c : V → ℝ) (hP : P ∈ Matrix.rowStochastic ℝ V) (hiso : IsIsolatedOff P A_set) :
    topologyUpdate P (surviving A_set x c) (newlyFailed A_set x c) ∈
      Matrix.rowStochastic ℝ V := by
  refine topologyUpdate_mem_rowStochastic hP (disjoint_surviving_newlyFailed A_set x c) ?_
  intro i hi j hj
  rw [surviving_union_newlyFailed] at hj
  exact (isIsolatedOff_def P A_set).mp hiso |>.1 i (surviving_subset A_set x c hi) j hj

end Fintype

/-- Symmetry of `P` is preserved by `topologyUpdate`. -/
theorem topologyUpdate_transpose [DecidableEq V] {P : Matrix V V ℝ} (S F : Finset V)
    (hPsym : Pᵀ = P) :
    (topologyUpdate P S F)ᵀ = topologyUpdate P S F := by
  ext i j
  rw [Matrix.transpose_apply]
  have hPentry : P j i = P i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrArg (fun M ↦ M i) hPsym) j
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · by_cases hij : i = j
      · subst hij
        rfl
      · rw [topologyUpdate_apply_surviving_offDiag P S F hj hi hij,
          topologyUpdate_apply_surviving_offDiag P S F hi hj (Ne.symm hij), hPentry]
    · rw [topologyUpdate_apply_not_mem_offDiag P S F hj (fun h ↦ hj (h ▸ hi)),
        topologyUpdate_apply_surviving_not_mem P S F hi hj]
  · by_cases hj : j ∈ S
    · rw [topologyUpdate_apply_surviving_not_mem P S F hj hi,
        topologyUpdate_apply_not_mem_offDiag P S F hi (fun h ↦ hi (h ▸ hj))]
    · by_cases hij : i = j
      · subst hij
        rw [topologyUpdate_apply_not_mem_diag P S F hi]
      · rw [topologyUpdate_apply_not_mem_offDiag P S F hj hij,
          topologyUpdate_apply_not_mem_offDiag P S F hi (Ne.symm hij)]

section DoublyStochastic

variable [Fintype V] [DecidableEq V]

/-- If `P` is row stochastic and symmetric, and `S` and `F` are disjoint with surviving rows
vanishing outside `S ∪ F`, then `topologyUpdate P S F` is doubly stochastic. -/
theorem topologyUpdate_mem_doublyStochastic {P : Matrix V V ℝ} {S F : Finset V}
    (hP : P ∈ Matrix.rowStochastic ℝ V) (hPsym : Pᵀ = P) (hdisj : Disjoint S F)
    (hzero : ∀ i ∈ S, ∀ j ∉ S ∪ F, P i j = 0) :
    topologyUpdate P S F ∈ _root_.doublyStochastic ℝ V := by
  rw [_root_.mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic]
  have hrow : topologyUpdate P S F ∈ Matrix.rowStochastic ℝ V :=
    topologyUpdate_mem_rowStochastic hP hdisj hzero
  refine ⟨hrow, ?_⟩
  rw [← Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic,
    topologyUpdate_transpose S F hPsym]
  exact hrow

/-- If `P` is row stochastic, symmetric, and isolates `(A_set)ᶜ`, then `topologyUpdate` at
`(surviving A_set x c, newlyFailed A_set x c)` is doubly stochastic. -/
theorem topologyUpdate_mem_doublyStochastic_of_isIsolatedOff {P : Matrix V V ℝ} {A_set : Finset V}
    (x c : V → ℝ) (hP : P ∈ Matrix.rowStochastic ℝ V) (hPsym : Pᵀ = P)
    (hiso : IsIsolatedOff P A_set) :
    topologyUpdate P (surviving A_set x c) (newlyFailed A_set x c) ∈
      _root_.doublyStochastic ℝ V := by
  refine topologyUpdate_mem_doublyStochastic hP hPsym
    (disjoint_surviving_newlyFailed A_set x c) ?_
  intro i hi j hj
  rw [surviving_union_newlyFailed] at hj
  exact (isIsolatedOff_def P A_set).mp hiso |>.1 i (surviving_subset A_set x c hi) j hj

/-- Along any cascade trajectory starting from a row-stochastic matrix `P 0` that isolates
`(A_set 0)ᶜ`, every `P k` and updated matrix `P⁺ k` is row stochastic and isolates
`(A_set k)ᶜ`. -/
theorem trajectory_rowStochastic_of_isIsolatedOff (c : V → ℝ) (P : ℕ → Matrix V V ℝ)
    (A_set : ℕ → Finset V) (x : ℕ → V → ℝ)
    (hP0 : P 0 ∈ Matrix.rowStochastic ℝ V)
    (hiso0 : IsIsolatedOff (P 0) (A_set 0))
    (hA_succ : ∀ k, A_set (k + 1) = surviving (A_set k) (x k) c)
    (hP_succ : ∀ k,
      P (k + 1) = topologyUpdate (P k) (surviving (A_set k) (x k) c)
        (newlyFailed (A_set k) (x k) c)) :
    ∀ k, P k ∈ Matrix.rowStochastic ℝ V ∧
      topologyUpdate (P k) (surviving (A_set k) (x k) c) (newlyFailed (A_set k) (x k) c) ∈
        Matrix.rowStochastic ℝ V ∧
      IsIsolatedOff (P k) (A_set k) := by
  have hbase : ∀ k, P k ∈ Matrix.rowStochastic ℝ V ∧ IsIsolatedOff (P k) (A_set k) := by
    intro k
    induction k with
    | zero => exact ⟨hP0, hiso0⟩
    | succ k ih =>
      rw [hP_succ k, hA_succ k]
      exact ⟨topologyUpdate_mem_rowStochastic_of_isIsolatedOff (x k) c ih.1 ih.2,
        isIsolatedOff_topologyUpdate (P k) _ _⟩
  intro k
  obtain ⟨hPk, hisok⟩ := hbase k
  exact ⟨hPk, topologyUpdate_mem_rowStochastic_of_isIsolatedOff (x k) c hPk hisok, hisok⟩

/-- Along any cascade trajectory starting from a row-stochastic matrix `P 0` and
`A_set 0 = Finset.univ`, every `P k` and updated matrix `P⁺ k` is row stochastic. -/
theorem trajectory_rowStochastic (c : V → ℝ) (P : ℕ → Matrix V V ℝ)
    (A_set : ℕ → Finset V) (x : ℕ → V → ℝ)
    (hP0 : P 0 ∈ Matrix.rowStochastic ℝ V)
    (hA0 : A_set 0 = Finset.univ)
    (hA_succ : ∀ k, A_set (k + 1) = surviving (A_set k) (x k) c)
    (hP_succ : ∀ k,
      P (k + 1) = topologyUpdate (P k) (surviving (A_set k) (x k) c)
        (newlyFailed (A_set k) (x k) c)) :
    ∀ k, P k ∈ Matrix.rowStochastic ℝ V ∧
      topologyUpdate (P k) (surviving (A_set k) (x k) c) (newlyFailed (A_set k) (x k) c) ∈
        Matrix.rowStochastic ℝ V := by
  have hiso0 : IsIsolatedOff (P 0) (A_set 0) := by
    rw [hA0]
    exact isIsolatedOff_univ (P 0)
  intro k
  have h := trajectory_rowStochastic_of_isIsolatedOff c P A_set x hP0 hiso0 hA_succ hP_succ k
  exact ⟨h.1, h.2.1⟩

/-- Along any cascade trajectory starting from a symmetric row-stochastic matrix `P 0` that
isolates `(A_set 0)ᶜ`, every `P k` and `P⁺ k` is symmetric and doubly stochastic. -/
theorem trajectory_doublyStochastic_of_isIsolatedOff (c : V → ℝ) (P : ℕ → Matrix V V ℝ)
    (A_set : ℕ → Finset V) (x : ℕ → V → ℝ)
    (hP0 : P 0 ∈ Matrix.rowStochastic ℝ V)
    (hP0sym : (P 0)ᵀ = P 0)
    (hiso0 : IsIsolatedOff (P 0) (A_set 0))
    (hA_succ : ∀ k, A_set (k + 1) = surviving (A_set k) (x k) c)
    (hP_succ : ∀ k,
      P (k + 1) = topologyUpdate (P k) (surviving (A_set k) (x k) c)
        (newlyFailed (A_set k) (x k) c)) :
    ∀ k, P k ∈ _root_.doublyStochastic ℝ V ∧
      topologyUpdate (P k) (surviving (A_set k) (x k) c) (newlyFailed (A_set k) (x k) c) ∈
        _root_.doublyStochastic ℝ V := by
  have hsym : ∀ k, (P k)ᵀ = P k := by
    intro k
    induction k with
    | zero => exact hP0sym
    | succ k ih =>
      rw [hP_succ k]
      exact topologyUpdate_transpose _ _ ih
  intro k
  obtain ⟨hPk, _, hisok⟩ :=
    trajectory_rowStochastic_of_isIsolatedOff c P A_set x hP0 hiso0 hA_succ hP_succ k
  have hPkd : P k ∈ _root_.doublyStochastic ℝ V := by
    rw [_root_.mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic]
    refine ⟨hPk, ?_⟩
    rw [← Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic, hsym k]
    exact hPk
  exact ⟨hPkd,
    topologyUpdate_mem_doublyStochastic_of_isIsolatedOff (x k) c hPk (hsym k) hisok⟩

/-- Along any cascade trajectory starting from a symmetric row-stochastic matrix `P 0` and
`A_set 0 = Finset.univ`, every `P k` and `P⁺ k` is doubly stochastic. -/
theorem trajectory_doublyStochastic (c : V → ℝ) (P : ℕ → Matrix V V ℝ)
    (A_set : ℕ → Finset V) (x : ℕ → V → ℝ)
    (hP0 : P 0 ∈ Matrix.rowStochastic ℝ V)
    (hP0sym : (P 0)ᵀ = P 0)
    (hA0 : A_set 0 = Finset.univ)
    (hA_succ : ∀ k, A_set (k + 1) = surviving (A_set k) (x k) c)
    (hP_succ : ∀ k,
      P (k + 1) = topologyUpdate (P k) (surviving (A_set k) (x k) c)
        (newlyFailed (A_set k) (x k) c)) :
    ∀ k, P k ∈ _root_.doublyStochastic ℝ V ∧
      topologyUpdate (P k) (surviving (A_set k) (x k) c) (newlyFailed (A_set k) (x k) c) ∈
        _root_.doublyStochastic ℝ V := by
  have hiso0 : IsIsolatedOff (P 0) (A_set 0) := by
    rw [hA0]
    exact isIsolatedOff_univ (P 0)
  exact trajectory_doublyStochastic_of_isIsolatedOff c P A_set x hP0 hP0sym hiso0 hA_succ hP_succ

end DoublyStochastic

end StochasticityPreservation

/-! ### Proposition 2: Total-load balance under failed-load redistribution -/

section LoadBalance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `topologyUpdate P S F` is row stochastic, the intermediate load `xhat = (P⁺)ᵀ *ᵥ x`
conserves total load. -/
theorem sum_intermediateLoad_eq {P : Matrix V V ℝ} {S F : Finset V}
    (hPplus : topologyUpdate P S F ∈ Matrix.rowStochastic ℝ V) (x : V → ℝ) :
    ∑ i, intermediateLoad P S F x i = ∑ i, x i := by
  rw [intermediateLoad_def]
  exact Matrix.sum_mulVec_of_mem_colStochastic
    (Matrix.transpose_mem_colStochastic_iff_mem_rowStochastic.mpr hPplus)

/-- On every newly failed node `i ∈ F` disjoint from `S`, the intermediate load equals `x i`. -/
theorem intermediateLoad_failed (P : Matrix V V ℝ) {S F : Finset V} (hdisj : Disjoint S F)
    (x : V → ℝ) {i : V} (hi : i ∈ F) :
    intermediateLoad P S F x i = x i :=
  intermediateLoad_not_mem P S F x (Finset.disjoint_right.mp hdisj hi)

/-- When `topologyUpdate P S F` is row stochastic, `S` and `F` are disjoint, and inactive nodes
outside `S ∪ F` carry zero load, the total intermediate load on surviving nodes equals
`∑ i, x i - ∑ i ∈ F, x i`. -/
theorem sum_surviving_intermediateLoad {P : Matrix V V ℝ} {S F : Finset V} {x : V → ℝ}
    (hPplus : topologyUpdate P S F ∈ Matrix.rowStochastic ℝ V) (hdisj : Disjoint S F)
    (hx : ∀ i ∉ S ∪ F, x i = 0) :
    ∑ j ∈ S, intermediateLoad P S F x j = ∑ i, x i - ∑ i ∈ F, x i := by
  have hpart :
      ∑ j, intermediateLoad P S F x j =
        ∑ j ∈ S, intermediateLoad P S F x j + ∑ j ∈ F, intermediateLoad P S F x j +
          ∑ j ∈ (S ∪ F)ᶜ, intermediateLoad P S F x j := by
    rw [← Finset.sum_union hdisj, Finset.sum_add_sum_compl (S ∪ F)]
  have hF : ∑ j ∈ F, intermediateLoad P S F x j = ∑ i ∈ F, x i :=
    Finset.sum_congr rfl fun j hj ↦ intermediateLoad_failed P hdisj x hj
  have hR : ∑ j ∈ (S ∪ F)ᶜ, intermediateLoad P S F x j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjUF : j ∉ S ∪ F := Finset.mem_compl.mp hj
    have hjS : j ∉ S := fun h ↦ hjUF (Finset.mem_union_left F h)
    rw [intermediateLoad_not_mem P S F x hjS, hx j hjUF]
  have htot := sum_intermediateLoad_eq hPplus x
  linarith

/-- Total-load balance under `stateUpdate`: when `P` is row stochastic, `S` and `F` are disjoint,
surviving rows of `P` vanish outside `S ∪ F`, inactive nodes outside `S ∪ F` carry zero load,
and `(q, s)` satisfies failed-load balance, the total next-step load equals
`∑ i, x i - ∑ i ∈ F, s i`. -/
theorem sum_stateUpdate_eq {P : Matrix V V ℝ} (adj : V → V → Prop) [DecidableRel adj]
    {S F : Finset V} {x : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) (hdisj : Disjoint S F)
    (hzero : ∀ i ∈ S, ∀ j ∉ S ∪ F, P i j = 0) (hx : ∀ i ∉ S ∪ F, x i = 0)
    (hbal : IsFailedLoadBalanced adj S F x q s) :
    ∑ j, stateUpdate (intermediateLoad P S F x) adj S F q j = ∑ i, x i - ∑ i ∈ F, s i := by
  have hPplus : topologyUpdate P S F ∈ Matrix.rowStochastic ℝ V :=
    topologyUpdate_mem_rowStochastic hP hdisj hzero
  have hS :
      ∑ j, stateUpdate (intermediateLoad P S F x) adj S F q j =
        ∑ j ∈ S, stateUpdate (intermediateLoad P S F x) adj S F q j := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro j _ hj
    exact stateUpdate_apply_not_mem _ adj S F q hj
  rw [hS]
  have h_expand :
      ∑ j ∈ S, stateUpdate (intermediateLoad P S F x) adj S F q j =
        ∑ j ∈ S, intermediateLoad P S F x j +
          ∑ j ∈ S, ∑ i ∈ receiverSources adj F j, q i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact stateUpdate_apply_mem _ adj S F q hj
  rw [h_expand, sum_surviving_intermediateLoad hPplus hdisj hx,
    ← sum_activeReceivers_eq_sum_receiverSources adj S F q]
  have h_flows :
      ∑ i ∈ F, ∑ j ∈ activeReceivers adj S i, q i j = ∑ i ∈ F, (x i - s i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    linarith [hbal.balance hi]
  rw [h_flows, Finset.sum_sub_distrib]
  ring

/-- Trajectory-step form of total-load balance at `(surviving A_set x c, newlyFailed A_set x c)`
when `P` is row stochastic, isolates `(A_set)ᶜ`, and previously failed nodes carry zero load. -/
theorem sum_stateUpdate_eq_of_isIsolatedOff {P : Matrix V V ℝ} (adj : V → V → Prop)
    [DecidableRel adj] {A_set : Finset V} {x c : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) (hiso : IsIsolatedOff P A_set)
    (hx : ∀ i ∈ prevFailed A_set, x i = 0)
    (hbal : IsFailedLoadBalanced adj (surviving A_set x c) (newlyFailed A_set x c) x q s) :
    ∑ j, stateUpdate (intermediateLoad P (surviving A_set x c) (newlyFailed A_set x c) x)
        adj (surviving A_set x c) (newlyFailed A_set x c) q j =
      ∑ i, x i - ∑ i ∈ newlyFailed A_set x c, s i := by
  refine sum_stateUpdate_eq adj hP (disjoint_surviving_newlyFailed A_set x c) ?_ ?_ hbal
  · intro i hi j hj
    rw [surviving_union_newlyFailed] at hj
    exact (isIsolatedOff_def P A_set).mp hiso |>.1 i (surviving_subset A_set x c hi) j hj
  · intro i hi
    rw [surviving_union_newlyFailed] at hi
    exact hx i (mem_prevFailed.mpr hi)

/-- Lossless redistribution corollary: if every newly failed node has zero unserved load, then
`stateUpdate` conserves total load. -/
theorem sum_stateUpdate_eq_of_unserved_eq_zero {P : Matrix V V ℝ} (adj : V → V → Prop)
    [DecidableRel adj] {S F : Finset V} {x : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) (hdisj : Disjoint S F)
    (hzero : ∀ i ∈ S, ∀ j ∉ S ∪ F, P i j = 0) (hx : ∀ i ∉ S ∪ F, x i = 0)
    (hbal : IsFailedLoadBalanced adj S F x q s) (hs : ∀ i ∈ F, s i = 0) :
    ∑ j, stateUpdate (intermediateLoad P S F x) adj S F q j = ∑ i, x i := by
  rw [sum_stateUpdate_eq adj hP hdisj hzero hx hbal, Finset.sum_eq_zero hs, sub_zero]

/-- Total-load reduction corollary: under failed-load balance, the next-step total load never
exceeds the current total load. -/
theorem sum_stateUpdate_le {P : Matrix V V ℝ} (adj : V → V → Prop) [DecidableRel adj]
    {S F : Finset V} {x : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) (hdisj : Disjoint S F)
    (hzero : ∀ i ∈ S, ∀ j ∉ S ∪ F, P i j = 0) (hx : ∀ i ∉ S ∪ F, x i = 0)
    (hbal : IsFailedLoadBalanced adj S F x q s) :
    ∑ j, stateUpdate (intermediateLoad P S F x) adj S F q j ≤ ∑ i, x i := by
  rw [sum_stateUpdate_eq adj hP hdisj hzero hx hbal]
  exact sub_le_self _ (Finset.sum_nonneg fun i _ ↦ hbal.s_nonneg i)

/-- Under failed-load balance, `stateUpdate` conserves total load if and only if the total unserved
load over `F` vanishes. -/
theorem sum_stateUpdate_eq_iff {P : Matrix V V ℝ} (adj : V → V → Prop) [DecidableRel adj]
    {S F : Finset V} {x : V → ℝ} {q : V → V → ℝ} {s : V → ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) (hdisj : Disjoint S F)
    (hzero : ∀ i ∈ S, ∀ j ∉ S ∪ F, P i j = 0) (hx : ∀ i ∉ S ∪ F, x i = 0)
    (hbal : IsFailedLoadBalanced adj S F x q s) :
    ∑ j, stateUpdate (intermediateLoad P S F x) adj S F q j = ∑ i, x i ↔
      ∑ i ∈ F, s i = 0 := by
  rw [sum_stateUpdate_eq adj hP hdisj hzero hx hbal, sub_eq_self]

end LoadBalance

end CascadingFailure
