module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Experiment Design for Set-membership Identification: From Prior Knowledge to
   Universal Inputs", arXiv:2607.00844 (v1), https://arxiv.org/abs/2607.00844. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00844.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Papers.arxiv_2607_00844.InputOutput
import Papers.arxiv_2607_00844.MatrixTools
import Papers.arxiv_2607_00844.NoiselessUEDGeneral
import Papers.arxiv_2607_00844.NoiselessUEDOpen
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Example 1: Relative Orbital Motion (`arXiv:2607.00844v1`, Section 6.1)

This module formalizes Section 6.1 (`examples.tex:47-117`) of
Shakouri, van Waarde, and Camlibel (`arXiv:2607.00844v1`):

- **Euler-discretized Clohessy–Wiltshire ARX & state-space models (`ex1P`, `ex1Q`, `ex1A`, `ex1B`,
  `ex1SigmaPk`)**: exact trajectory correspondence between ARX trajectories (`InputOutput`) and the
  `4`-dimensional state-space realization (`ex1_arx_iff_stateSpace`), controllability of every pair
  in `ex1SigmaPk τ` when `τ ≠ 0` (`ex1SigmaPk_subset_controllablePairs`), and nonemptiness
  (`ex1SigmaPk_nonempty`).
- **Two-impulse hands-off universal input (`ex1U`, `T = 6`)**: `ex1U` is not persistently exciting
  of order `5` (`not_isPE_ex1U`), yet satisfies the repaired exact matrix identity
  `ex1_mul_MAB_DA_hankelH_eq` and is therefore `ex1SigmaPk τ`-universal for noiseless
  identification via `th:GM_noiseless_generalized` (`ex1_isUniversalInput`), even though every
  resulting stacked data matrix fails `rank [H_1(x); H_1(u)] = 6` (`ex1_dataMatrix_rank_lt`).

## Formalization Notes

- In `examples.tex:110-111` (`eq:ex1_nonzero`), the `(3, 1)` and `(4, 1)` entries omitted
  `(τ² / m) f₁` from `(3, 1)` and misplaced it into `(4, 1)` (disproved in `Errata.lean`);
  `ex1_mul_MAB_DA_hankelH_eq` proves the exact repaired formula.
-/

public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2607_00844

section ClohessyWiltshireModels

/-- ARX output parameter matrix `P(θ) ∈ ℝ^{2 × 4}` for Euler-discretized Clohessy–Wiltshire
dynamics (`examples.tex:53-56`). -/
def ex1P (τ θ : ℝ) : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, (0, 0) => 3 * τ ^ 2 * θ ^ 2 - 1
    | 0, (0, 1) => -2 * τ * θ
    | 0, (1, 0) => 2
    | 0, (1, 1) => 2 * τ * θ
    | 1, (0, 0) => 2 * τ * θ
    | 1, (0, 1) => -1
    | 1, (1, 0) => -2 * τ * θ
    | 1, (1, 1) => 2

/-- ARX input parameter matrix `Q(m) = (τ² / m) [I_2  0_{2×4}]` (`examples.tex:58-60`). -/
noncomputable def ex1Q (τ m : ℝ) : Matrix (Fin 2) (Fin 3 × Fin 2) ℝ :=
  Matrix.of fun r c ↦ if c.1 = 0 ∧ r = c.2 then τ ^ 2 / m else 0

/-- State matrix `A(θ) ∈ ℝ^{4 × 4}` of the Clohessy–Wiltshire state-space realization
(`examples.tex:67-71`). -/
def ex1A (τ θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![0, 0, 1, 0],
    ![0, 0, 0, 1],
    ![3 * τ ^ 2 * θ ^ 2 - 1, -2 * τ * θ, 2, 2 * τ * θ],
    ![2 * τ * θ, -1, -2 * τ * θ, 2]
  ]

/-- Input matrix `B(m) ∈ ℝ^{4 × 2}` of the Clohessy–Wiltshire state-space realization
(`examples.tex:72-77`). -/
noncomputable def ex1B (τ m : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![
    ![0, 0],
    ![0, 0],
    ![τ ^ 2 / m, 0],
    ![0, τ ^ 2 / m]
  ]

/-- Prior knowledge set `Σ_pk = {(A(θ), B(m)) | θ, m > 0}` (`examples.tex:82`). -/
def ex1SigmaPk (τ : ℝ) : Set (Matrix (Fin 4) (Fin 4) ℝ × Matrix (Fin 4) (Fin 2) ℝ) :=
  {p | ∃ θ m : ℝ, 0 < θ ∧ 0 < m ∧ p = (ex1A τ θ, ex1B τ m)}

/-- Stacked state vector `x(t) = [y(t)ᵀ, y(t + 1)ᵀ]ᵀ ∈ ℝ⁴` (`examples.tex:62-64`). -/
def ex1State (y : ℤ → Fin 2 → ℝ) (t : ℕ) : Fin 4 → ℝ :=
  ![y t 0, y t 1, y (t + 1) 0, y (t + 1) 1]

@[simp] theorem ex1SigmaPk_nonempty (τ : ℝ) : (ex1SigmaPk τ).Nonempty :=
  ⟨(ex1A τ 1, ex1B τ 1), 1, 1, one_pos, one_pos, rfl⟩

/-- **ARX/state-space correspondence (`examples.tex:62-77`)**: `y` satisfies the Clohessy–Wiltshire
ARX update at all shifted steps `t + 2` iff `t ↦ [y(t); y(t+1)]` satisfies the `4`-dimensional
state-space dynamics `(ex1A τ θ, ex1B τ m)`. -/
theorem ex1_arx_iff_stateSpace (τ θ m : ℝ) (u : ℤ → Fin 2 → ℝ) (y : ℤ → Fin 2 → ℝ) :
    (∀ t : ℕ, y ((t + 2 : ℕ) : ℤ) = arxStepOutput (ex1P τ θ) (ex1Q τ m) u y (t + 2)) ↔
      (∀ t : ℕ, ex1State y (t + 1) = ex1A τ θ *ᵥ ex1State y t + ex1B τ m *ᵥ u t) := by
  have hstep : ∀ t : ℕ,
      arxStepOutput (ex1P τ θ) (ex1Q τ m) u y (t + 2) = fun r : Fin 2 ↦
        match r with
        | 0 => (3 * τ ^ 2 * θ ^ 2 - 1) * y t 0 + (-2 * τ * θ) * y t 1 +
            2 * y (t + 1) 0 + (2 * τ * θ) * y (t + 1) 1 + (τ ^ 2 / m) * u t 0
        | 1 => (2 * τ * θ) * y t 0 + (-1) * y t 1 +
            (-2 * τ * θ) * y (t + 1) 0 + 2 * y (t + 1) 1 + (τ ^ 2 / m) * u t 1 := by
    intro t
    rw [arxStepOutput_def]
    ext r
    rw [Fin.sum_univ_two, Fin.sum_univ_three]
    simp_rw [Fin.sum_univ_two]
    have hzt0 : ((t + 2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) + ((0 : Fin 2) : ℤ) = (t : ℤ) := by omega
    have hzt1 : ((t + 2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) + ((1 : Fin 2) : ℤ) = (t : ℤ) + 1 := by omega
    have hzu0 : ((t + 2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) + ((0 : Fin 3) : ℤ) = (t : ℤ) := by omega
    have hzu1 : ((t + 2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) + ((1 : Fin 3) : ℤ) = (t : ℤ) + 1 := by omega
    have hzu2 : ((t + 2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) + ((2 : Fin 3) : ℤ) = (t : ℤ) + 2 := by omega
    rw [hzt0, hzt1, hzu0, hzu1, hzu2]
    fin_cases r
    · have h0 :
          (ex1P τ θ 0 (0, 0) * y (t : ℤ) 0 + ex1P τ θ 0 (0, 1) * y (t : ℤ) 1 +
              (ex1P τ θ 0 (1, 0) * y ((t : ℤ) + 1) 0 + ex1P τ θ 0 (1, 1) * y ((t : ℤ) + 1) 1)) +
            (ex1Q τ m 0 (0, 0) * u (t : ℤ) 0 + ex1Q τ m 0 (0, 1) * u (t : ℤ) 1 +
              (ex1Q τ m 0 (1, 0) * u ((t : ℤ) + 1) 0 + ex1Q τ m 0 (1, 1) * u ((t : ℤ) + 1) 1) +
              (ex1Q τ m 0 (2, 0) * u ((t : ℤ) + 2) 0 + ex1Q τ m 0 (2, 1) * u ((t : ℤ) + 2) 1)) =
            (3 * τ ^ 2 * θ ^ 2 - 1) * y (t : ℤ) 0 + (-2 * τ * θ) * y (t : ℤ) 1 +
              2 * y ((t : ℤ) + 1) 0 + (2 * τ * θ) * y ((t : ℤ) + 1) 1 +
              (τ ^ 2 / m) * u (t : ℤ) 0 := by
        have hP00 : ex1P τ θ 0 (0, 0) = 3 * τ ^ 2 * θ ^ 2 - 1 := rfl
        have hP01 : ex1P τ θ 0 (0, 1) = -2 * τ * θ := rfl
        have hP10 : ex1P τ θ 0 (1, 0) = 2 := rfl
        have hP11 : ex1P τ θ 0 (1, 1) = 2 * τ * θ := rfl
        have hQ00 : ex1Q τ m 0 (0, 0) = τ ^ 2 / m := by simp [ex1Q]
        have hQ01 : ex1Q τ m 0 (0, 1) = 0 := by simp [ex1Q]
        have hQ10 : ex1Q τ m 0 (1, 0) = 0 := by simp [ex1Q]
        have hQ11 : ex1Q τ m 0 (1, 1) = 0 := by simp [ex1Q]
        have hQ20 : ex1Q τ m 0 (2, 0) = 0 := by simp [ex1Q]
        have hQ21 : ex1Q τ m 0 (2, 1) = 0 := by simp [ex1Q]
        rw [hP00, hP01, hP10, hP11, hQ00, hQ01, hQ10, hQ11, hQ20, hQ21]
        ring
      exact h0
    · have h1 :
          (ex1P τ θ 1 (0, 0) * y (t : ℤ) 0 + ex1P τ θ 1 (0, 1) * y (t : ℤ) 1 +
              (ex1P τ θ 1 (1, 0) * y ((t : ℤ) + 1) 0 + ex1P τ θ 1 (1, 1) * y ((t : ℤ) + 1) 1)) +
            (ex1Q τ m 1 (0, 0) * u (t : ℤ) 0 + ex1Q τ m 1 (0, 1) * u (t : ℤ) 1 +
              (ex1Q τ m 1 (1, 0) * u ((t : ℤ) + 1) 0 + ex1Q τ m 1 (1, 1) * u ((t : ℤ) + 1) 1) +
              (ex1Q τ m 1 (2, 0) * u ((t : ℤ) + 2) 0 + ex1Q τ m 1 (2, 1) * u ((t : ℤ) + 2) 1)) =
            (2 * τ * θ) * y (t : ℤ) 0 + (-1) * y (t : ℤ) 1 +
              (-2 * τ * θ) * y ((t : ℤ) + 1) 0 + 2 * y ((t : ℤ) + 1) 1 +
              (τ ^ 2 / m) * u (t : ℤ) 1 := by
        have hP00 : ex1P τ θ 1 (0, 0) = 2 * τ * θ := rfl
        have hP01 : ex1P τ θ 1 (0, 1) = -1 := rfl
        have hP10 : ex1P τ θ 1 (1, 0) = -2 * τ * θ := rfl
        have hP11 : ex1P τ θ 1 (1, 1) = 2 := rfl
        have hQ00 : ex1Q τ m 1 (0, 0) = 0 := by simp [ex1Q]
        have hQ01 : ex1Q τ m 1 (0, 1) = τ ^ 2 / m := by simp [ex1Q]
        have hQ10 : ex1Q τ m 1 (1, 0) = 0 := by simp [ex1Q]
        have hQ11 : ex1Q τ m 1 (1, 1) = 0 := by simp [ex1Q]
        have hQ20 : ex1Q τ m 1 (2, 0) = 0 := by simp [ex1Q]
        have hQ21 : ex1Q τ m 1 (2, 1) = 0 := by simp [ex1Q]
        rw [hP00, hP01, hP10, hP11, hQ00, hQ01, hQ10, hQ11, hQ20, hQ21]
        ring
      exact h1
  constructor
  · intro harx t
    ext i
    have ht := congrFun ((harx t).trans (hstep t))
    fin_cases i
    · simp [ex1State, ex1A, ex1B, dotProduct]
    · simp [ex1State, ex1A, ex1B, dotProduct]
    · have h0 := ht 0
      change y (((t + 1 : ℕ) : ℤ) + 1) 0 = _
      rw [show (((t + 1 : ℕ) : ℤ) + 1) = ((t + 2 : ℕ) : ℤ) by omega, h0]
      simp [ex1State, ex1A, ex1B, dotProduct]
      ring
    · have h1 := ht 1
      change y (((t + 1 : ℕ) : ℤ) + 1) 1 = _
      rw [show (((t + 1 : ℕ) : ℤ) + 1) = ((t + 2 : ℕ) : ℤ) by omega, h1]
      simp [ex1State, ex1A, ex1B, dotProduct]
      ring
  · intro hss t
    rw [hstep t]
    have h2 := congrFun (hss t) 2
    have h3 := congrFun (hss t) 3
    have hex : ∀ i : Fin 4, (ex1A τ θ *ᵥ ex1State y t + ex1B τ m *ᵥ u ↑t) i =
        (ex1A τ θ *ᵥ ex1State y t) i + (ex1B τ m *ᵥ u ↑t) i := fun _ ↦ rfl
    have hmv2 : ex1State y (t + 1) 2 = y ((t : ℤ) + 2) 0 := by
      change y (((t + 1 : ℕ) : ℤ) + 1) 0 = y ((t : ℤ) + 2) 0
      exact congrFun (congrArg y (by omega)) 0
    have hmv3 : ex1State y (t + 1) 3 = y ((t : ℤ) + 2) 1 := by
      change y (((t + 1 : ℕ) : ℤ) + 1) 1 = y ((t : ℤ) + 2) 1
      exact congrFun (congrArg y (by omega)) 1
    have hA2 : (ex1A τ θ *ᵥ ex1State y t) 2 =
        (3 * τ ^ 2 * θ ^ 2 - 1) * y (t : ℤ) 0 + (-2 * τ * θ) * y (t : ℤ) 1 +
          2 * y ((t : ℤ) + 1) 0 + (2 * τ * θ) * y ((t : ℤ) + 1) 1 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      simp [ex1A, ex1State]
    have hA3 : (ex1A τ θ *ᵥ ex1State y t) 3 =
        (2 * τ * θ) * y (t : ℤ) 0 + (-1) * y (t : ℤ) 1 +
          (-2 * τ * θ) * y ((t : ℤ) + 1) 0 + 2 * y ((t : ℤ) + 1) 1 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      simp [ex1A, ex1State]
    have hB2 : (ex1B τ m *ᵥ u (t : ℤ)) 2 = (τ ^ 2 / m) * u (t : ℤ) 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [ex1B]
    have hB3 : (ex1B τ m *ᵥ u (t : ℤ)) 3 = (τ ^ 2 / m) * u (t : ℤ) 1 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [ex1B]
    rw [hmv2, hex 2, hA2, hB2] at h2
    rw [hmv3, hex 3, hA3, hB3] at h3
    ext r
    fin_cases r
    · simpa using h2
    · simpa using h3

/-- Every ARX noiseless trajectory `(u, y)` shifts (`t ↦ [y(t+2); y(t+3)]`) to a noiseless
state-space trajectory of `(ex1A τ θ, ex1B τ m)`. -/
theorem ex1_isTrajectory_of_isARXTrajectory (τ θ m : ℝ) {u : ℤ → Fin 2 → ℝ}
    {y : ℤ → Fin 2 → ℝ} (harx : IsARXTrajectory (ex1P τ θ) (ex1Q τ m) 0 u y) :
    IsTrajectory (ex1A τ θ) (ex1B τ m) 0 (fun t : ℕ ↦ u (t + 2))
      (fun t : ℕ ↦ ex1State (fun s ↦ y (s + 2)) t) := by
  rw [isTrajectory_zero_iff]
  rw [isARXTrajectory_def] at harx
  obtain ⟨v, hv, hy⟩ := harx
  have harx_shift : ∀ t : ℕ,
      y (((t + 2 : ℕ) : ℤ) + 2) =
        arxStepOutput (ex1P τ θ) (ex1Q τ m) (fun s ↦ u (s + 2)) (fun s ↦ y (s + 2)) (t + 2) := by
    intro t
    have hv0 : v (t + 4) = 0 :=
      (euclidNorm_eq_zero_iff _).mp (le_antisymm (hv (t + 4)) (euclidNorm_nonneg _))
    have hy4 := hy (t + 4)
    rw [hv0, add_zero] at hy4
    rw [show (((t + 2 : ℕ) : ℤ) + 2) = ((t + 4 : ℕ) : ℤ) by omega, hy4]
    ext r
    simp only [arxStepOutput_def]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      congr 2; omega
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      congr 2; omega
  have hss := (ex1_arx_iff_stateSpace τ θ m (fun s ↦ u (s + 2)) (fun s ↦ y (s + 2))).mp
    harx_shift
  intro t
  simpa using hss t

/-- **Controllability (`examples.tex:84`)**: every `(ex1A τ θ, ex1B τ m)` with `τ ≠ 0, m ≠ 0` is
controllable, hence `ex1SigmaPk τ ⊆ controllablePairs (Fin 4) (Fin 2)`. -/
theorem ex1SigmaPk_subset_controllablePairs {τ : ℝ} (hτ : τ ≠ 0) :
    ex1SigmaPk τ ⊆ controllablePairs (Fin 4) (Fin 2) := by
  rintro _ ⟨θ, m, _, hm, rfl⟩
  rw [mem_controllablePairs_iff, Matrix.isControllable_iff, Submodule.eq_top_iff']
  have hc : τ ^ 2 / m ≠ 0 := div_ne_zero (pow_ne_zero 2 hτ) hm.ne'
  let e0 : Fin 4 → ℝ := ![1, 0, 0, 0]
  let e1 : Fin 4 → ℝ := ![0, 1, 0, 0]
  let e2 : Fin 4 → ℝ := ![0, 0, 1, 0]
  let e3 : Fin 4 → ℝ := ![0, 0, 0, 1]
  have he2 : e2 ∈ Matrix.reachableSubmodule (ex1A τ θ) (ex1B τ m) := by
    have hmul : (ex1A τ θ ^ 0 * ex1B τ m) *ᵥ ![m / τ ^ 2, 0] = e2 := by
      ext i; fin_cases i <;>
        simp [e2, ex1B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hτ, hm.ne']
    rw [← hmul]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 _
  have he3 : e3 ∈ Matrix.reachableSubmodule (ex1A τ θ) (ex1B τ m) := by
    have hmul : (ex1A τ θ ^ 0 * ex1B τ m) *ᵥ ![0, m / τ ^ 2] = e3 := by
      ext i; fin_cases i <;>
        simp [e3, ex1B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hτ, hm.ne']
    rw [← hmul]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 _
  have hab0 : (ex1A τ θ ^ 1 * ex1B τ m) *ᵥ ![m / τ ^ 2, 0] = ![1, 0, 2, -2 * τ * θ] := by
    have hb : ex1B τ m *ᵥ ![m / τ ^ 2, 0] = e2 := by
      ext i; fin_cases i <;>
        simp [e2, ex1B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hτ, hm.ne']
    rw [pow_one, ← Matrix.mulVec_mulVec, hb]
    ext i; fin_cases i <;> simp [e2, ex1A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hab1 : (ex1A τ θ ^ 1 * ex1B τ m) *ᵥ ![0, m / τ ^ 2] = ![0, 1, 2 * τ * θ, 2] := by
    have hb : ex1B τ m *ᵥ ![0, m / τ ^ 2] = e3 := by
      ext i; fin_cases i <;>
        simp [e3, ex1B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hτ, hm.ne']
    rw [pow_one, ← Matrix.mulVec_mulVec, hb]
    ext i; fin_cases i <;> simp [e3, ex1A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hab0_mem : (![1, 0, 2, -2 * τ * θ] : Fin 4 → ℝ) ∈
      Matrix.reachableSubmodule (ex1A τ θ) (ex1B τ m) := by
    rw [← hab0]; exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 1 _
  have hab1_mem : (![0, 1, 2 * τ * θ, 2] : Fin 4 → ℝ) ∈
      Matrix.reachableSubmodule (ex1A τ θ) (ex1B τ m) := by
    rw [← hab1]; exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 1 _
  have he0 : e0 ∈ Matrix.reachableSubmodule (ex1A τ θ) (ex1B τ m) := by
    have hlin : e0 = ![1, 0, 2, -2 * τ * θ] - (2 : ℝ) • e2 + (2 * τ * θ) • e3 := by
      ext i; fin_cases i <;> simp [e0, e2, e3]
    rw [hlin]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hab0_mem (Submodule.smul_mem _ _ he2))
      (Submodule.smul_mem _ _ he3)
  have he1 : e1 ∈ Matrix.reachableSubmodule (ex1A τ θ) (ex1B τ m) := by
    have hlin : e1 = ![0, 1, 2 * τ * θ, 2] - (2 * τ * θ) • e2 - (2 : ℝ) • e3 := by
      ext i; fin_cases i <;> simp [e1, e2, e3]
    rw [hlin]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hab1_mem (Submodule.smul_mem _ _ he2))
      (Submodule.smul_mem _ _ he3)
  intro y
  have hy : y = y 0 • e0 + y 1 • e1 + y 2 • e2 + y 3 • e3 := by
    ext i; fin_cases i <;> simp [e0, e1, e2, e3]
  rw [hy]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
    (Submodule.smul_mem _ _ he2)) (Submodule.smul_mem _ _ he3)

end ClohessyWiltshireModels

section TwoImpulseUniversalInput

/-- Two-impulse hands-off input `u(0) = u(5) = [1, 0]ᵀ`, `u_{[1,4]} = 0` (`examples.tex:84-86`). -/
def ex1U : Fin 6 → Fin 2 → ℝ := fun t ↦ if t = 0 ∨ t = 5 then ![1, 0] else 0

/-- `ex1U` is not persistently exciting of order `5` (`examples.tex:86`): `H_5(ex1U)` has `10` rows
and only `2` columns. -/
theorem not_isPE_ex1U : ¬ IsPE ex1U 5 := by
  intro hPE
  have hrank := ((isPE_iff ex1U 5).mp hPE).2
  have hle := Matrix.rank_le_card_width (hankelH ex1U 5)
  rw [hrank, Fintype.card_fin] at hle
  omega

private lemma det_fin_three_eq {R : Type*} [CommRing R]
    (a b c d e f g h i : R) :
    (Matrix.of ![![a, b, c], ![d, e, f], ![g, h, i]]).det =
      a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g) := by
  rw [Matrix.det_fin_three]
  have h00 : Matrix.of ![![a, b, c], ![d, e, f], ![g, h, i]] 0 0 = a := rfl
  have h01 : Matrix.of ![![a, b, c], ![d, e, f], ![g, h, i]] 0 1 = b := rfl
  have h02 : Matrix.of ![![a, b, c], ![d, e, f], ![g, h, i]] 0 2 = c := rfl
  have h10 : Matrix.of ![![a, b, c], ![d, e, f], ![g, h, i]] 1 0 = d := rfl
  have h11 : Matrix.of ![![a, b, c], ![d, e, f], ![g, h, i]] 1 1 = e := rfl
  have h12 : Matrix.of ![![a, b, c], ![d, e, f], ![g, h, i]] 1 2 = f := rfl
  have h20 : Matrix.of ![![a, b, c], ![d, e, f], ![g, h, i]] 2 0 = g := rfl
  have h21 : Matrix.of ![![a, b, c], ![d, e, f], ![g, h, i]] 2 1 = h := rfl
  have h22 : Matrix.of ![![a, b, c], ![d, e, f], ![g, h, i]] 2 2 = i := rfl
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  ring

/-- Exact characteristic polynomial of `ex1A τ θ`:
`λ⁴ - 4 λ³ + (τ² θ² + 6) λ² - (2 τ² θ² + 4) λ + (τ² θ² + 1)`. -/
theorem charpoly_ex1A (τ θ : ℝ) :
    (ex1A τ θ).charpoly =
      Polynomial.C (τ ^ 2 * θ ^ 2 + 1) +
        Polynomial.C (-2 * τ ^ 2 * θ ^ 2 - 4) * Polynomial.X +
        Polynomial.C (τ ^ 2 * θ ^ 2 + 6) * Polynomial.X ^ 2 +
        Polynomial.C (-4) * Polynomial.X ^ 3 +
        Polynomial.X ^ 4 := by
  let M : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
    Matrix.of ![
      ![Polynomial.X, 0, -1, 0],
      ![0, Polynomial.X, 0, -1],
      ![Polynomial.C (1 - 3 * τ ^ 2 * θ ^ 2), Polynomial.C (2 * τ * θ),
        Polynomial.X - 2, Polynomial.C (-2 * τ * θ)],
      ![Polynomial.C (-2 * τ * θ), 1, Polynomial.C (2 * τ * θ), Polynomial.X - 2]
    ]
  have hM : Matrix.scalar (Fin 4) Polynomial.X - (ex1A τ θ).map Polynomial.C = M := by
    have hX : Polynomial.X - Polynomial.C (0 : ℝ) = Polynomial.X := by rw [Polynomial.C_0, sub_zero]
    have hX2 : Polynomial.X - Polynomial.C (2 : ℝ) = Polynomial.X - 2 := by rw [map_ofNat]
    have h0 : (0 : Polynomial ℝ) - Polynomial.C (0 : ℝ) = 0 := by
      rw [zero_sub, Polynomial.C_0, neg_zero]
    have hpos1 : (0 : Polynomial ℝ) - Polynomial.C (1 : ℝ) = -1 := by
      rw [zero_sub, Polynomial.C_1]
    have hneg1 : (0 : Polynomial ℝ) - Polynomial.C (-1 : ℝ) = 1 := by
      rw [zero_sub, Polynomial.C_neg, Polynomial.C_1, neg_neg]
    have hoff (x y : ℝ) (h : x = -y) :
        (0 : Polynomial ℝ) - Polynomial.C x = Polynomial.C y := by
      rw [zero_sub, ← Polynomial.C_neg, h, neg_neg]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply]
    fin_cases i <;> fin_cases j
    · exact hX
    · exact h0
    · exact hpos1
    · exact h0
    · exact h0
    · exact hX
    · exact h0
    · exact hpos1
    · exact hoff _ _ (by change 3 * τ ^ 2 * θ ^ 2 - 1 = -(1 - 3 * τ ^ 2 * θ ^ 2); ring)
    · exact hoff _ _ (by change -2 * τ * θ = -(2 * τ * θ); ring)
    · exact hX2
    · exact hoff _ _ (by change 2 * τ * θ = -(-2 * τ * θ); ring)
    · exact hoff _ _ (by change 2 * τ * θ = -(-2 * τ * θ); ring)
    · exact hneg1
    · exact hoff _ _ (by change -2 * τ * θ = -(2 * τ * θ); ring)
    · exact hX2
  change (Matrix.scalar (Fin 4) Polynomial.X - (ex1A τ θ).map Polynomial.C).det = _
  rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hM00 : M 0 0 = Polynomial.X := rfl
  have hM01 : M 0 1 = 0 := rfl
  have hM02 : M 0 2 = -1 := rfl
  have hM03 : M 0 3 = 0 := rfl
  have hsub0 : M.submatrix Fin.succ Fin.succ = Matrix.of ![
      ![Polynomial.X, 0, -1],
      ![Polynomial.C (2 * τ * θ), Polynomial.X - 2, Polynomial.C (-2 * τ * θ)],
      ![1, Polynomial.C (2 * τ * θ), Polynomial.X - 2]
    ] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsub2 : M.submatrix Fin.succ (Fin.succAbove 2) = Matrix.of ![
      ![0, Polynomial.X, -1],
      ![Polynomial.C (1 - 3 * τ ^ 2 * θ ^ 2), Polynomial.C (2 * τ * θ), Polynomial.C (-2 * τ * θ)],
      ![Polynomial.C (-2 * τ * θ), 1, Polynomial.X - 2]
    ] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 by rfl,
    Fin.succAbove_zero]
  rw [hM00, hM01, hM02, hM03]
  simp only [zero_mul, mul_zero, add_zero, pow_zero, one_mul]
  rw [hsub0, hsub2, det_fin_three_eq, det_fin_three_eq]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]
  ring

private lemma quartic_coeff (a b c d : ℝ) :
    let p : Polynomial ℝ :=
      Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 +
        Polynomial.C d * Polynomial.X ^ 3 + Polynomial.X ^ 4
    p.coeff 0 = a ∧ p.coeff 1 = b ∧ p.coeff 2 = c ∧ p.coeff 3 = d ∧ p.coeff 4 = 1 := by
  intro p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C] <;>
    norm_num

/-- Canonical degree-`4` annihilating coefficients of `ex1A τ θ` for `τ ≠ 0, θ ≠ 0`. -/
theorem annihilatingCoeffs_ex1A {τ θ : ℝ} (hτ : τ ≠ 0) (hθ : θ ≠ 0) :
    annihilatingCoeffs (ex1A τ θ) 4 =
      ![τ ^ 2 * θ ^ 2 + 1, -2 * τ ^ 2 * θ ^ 2 - 4, τ ^ 2 * θ ^ 2 + 6, -4, 1] := by
  let A := ex1A τ θ
  have hdeg : (minpoly ℝ A).natDegree ≤ 4 := by
    have hdiv := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
      (Matrix.charpoly_monic A).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdiv
  have hd4 : annihilatingCoeffs A 4 4 = 1 := annihilatingCoeffs_last hdeg
  have haev1' := annihilatingCoeffs_aeval hdeg
  have haev1 : annihilatingCoeffs A 4 0 • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
      annihilatingCoeffs A 4 1 • A +
      annihilatingCoeffs A 4 2 • (A ^ 2 : Matrix (Fin 4) (Fin 4) ℝ) +
      annihilatingCoeffs A 4 3 • (A ^ 3 : Matrix (Fin 4) (Fin 4) ℝ) +
      (A ^ 4 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
    rw [Fin.sum_univ_five] at haev1'
    simpa [pow_zero, pow_one, hd4, one_smul, add_assoc] using haev1'
  have haev2 : (τ ^ 2 * θ ^ 2 + 1) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
      (-2 * τ ^ 2 * θ ^ 2 - 4) • A + (τ ^ 2 * θ ^ 2 + 6) • (A ^ 2 : Matrix (Fin 4) (Fin 4) ℝ) +
      (-4 : ℝ) • (A ^ 3 : Matrix (Fin 4) (Fin 4) ℝ) +
      (A ^ 4 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
    have hch : Polynomial.aeval A (ex1A τ θ).charpoly = 0 := Matrix.aeval_self_charpoly A
    have hdeg_ch : (ex1A τ θ).charpoly.natDegree < 5 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
    rw [Polynomial.aeval_eq_sum_range' hdeg_ch, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_five]
      at hch
    have hq := quartic_coeff (τ ^ 2 * θ ^ 2 + 1) (-2 * τ ^ 2 * θ ^ 2 - 4)
      (τ ^ 2 * θ ^ 2 + 6) (-4)
    rw [← charpoly_ex1A τ θ] at hq
    simpa [A, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2, add_assoc] using hch
  let δ0 : ℝ := annihilatingCoeffs A 4 0 - (τ ^ 2 * θ ^ 2 + 1)
  let δ1 : ℝ := annihilatingCoeffs A 4 1 - (-2 * τ ^ 2 * θ ^ 2 - 4)
  let δ2 : ℝ := annihilatingCoeffs A 4 2 - (τ ^ 2 * θ ^ 2 + 6)
  let δ3 : ℝ := annihilatingCoeffs A 4 3 - (-4)
  have hdiff : δ0 • (1 : Matrix (Fin 4) (Fin 4) ℝ) + δ1 • A +
      δ2 • (A ^ 2 : Matrix (Fin 4) (Fin 4) ℝ) + δ3 • (A ^ 3 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
    calc δ0 • (1 : Matrix (Fin 4) (Fin 4) ℝ) + δ1 • A +
          δ2 • (A ^ 2 : Matrix (Fin 4) (Fin 4) ℝ) + δ3 • (A ^ 3 : Matrix (Fin 4) (Fin 4) ℝ)
        = (annihilatingCoeffs A 4 0 • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
            annihilatingCoeffs A 4 1 • A +
            annihilatingCoeffs A 4 2 • (A ^ 2 : Matrix (Fin 4) (Fin 4) ℝ) +
            annihilatingCoeffs A 4 3 • (A ^ 3 : Matrix (Fin 4) (Fin 4) ℝ) +
            (A ^ 4 : Matrix (Fin 4) (Fin 4) ℝ)) -
          ((τ ^ 2 * θ ^ 2 + 1) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
            (-2 * τ ^ 2 * θ ^ 2 - 4) • A +
            (τ ^ 2 * θ ^ 2 + 6) • (A ^ 2 : Matrix (Fin 4) (Fin 4) ℝ) +
            (-4 : ℝ) • (A ^ 3 : Matrix (Fin 4) (Fin 4) ℝ) +
            (A ^ 4 : Matrix (Fin 4) (Fin 4) ℝ)) := by
          simp only [δ0, δ1, δ2, δ3, sub_smul]
          abel
      _ = 0 - 0 := by rw [haev1, haev2]
      _ = 0 := sub_zero 0
  let e0 : Fin 4 → ℝ := ![1, 0, 0, 0]
  let e1 : Fin 4 → ℝ := ![0, 1, 0, 0]
  have hAe0 : A *ᵥ e0 = ![0, 0, 3 * τ ^ 2 * θ ^ 2 - 1, 2 * τ * θ] := by
    ext i; fin_cases i <;> simp [A, ex1A, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hA2e0 : (A ^ 2 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ e0 =
      ![3 * τ ^ 2 * θ ^ 2 - 1, 2 * τ * θ, 10 * τ ^ 2 * θ ^ 2 - 2,
        -6 * τ ^ 3 * θ ^ 3 + 6 * τ * θ] := by
    rw [pow_two, ← Matrix.mulVec_mulVec, hAe0]
    ext i; fin_cases i <;> simp [A, ex1A, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  have hA3e0_0 : ((A ^ 3 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ e0) 0 = 10 * τ ^ 2 * θ ^ 2 - 2 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hA2e0]
    simp [A, ex1A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hA3e0_1 : ((A ^ 3 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ e0) 1 =
      -6 * τ ^ 3 * θ ^ 3 + 6 * τ * θ := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hA2e0]
    simp [A, ex1A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hAe1 : A *ᵥ e1 = ![0, 0, -2 * τ * θ, -1] := by
    ext i; fin_cases i <;> simp [A, ex1A, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hA2e1 : (A ^ 2 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ e1 =
      ![-2 * τ * θ, -1, -6 * τ * θ, 4 * τ ^ 2 * θ ^ 2 - 2] := by
    rw [pow_two, ← Matrix.mulVec_mulVec, hAe1]
    ext i; fin_cases i <;> simp [A, ex1A, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  have hA3e1_0 : ((A ^ 3 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ e1) 0 = -6 * τ * θ := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hA2e1]
    simp [A, ex1A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hv0 : (δ0 • (1 : Matrix (Fin 4) (Fin 4) ℝ) + δ1 • A +
      δ2 • (A ^ 2 : Matrix (Fin 4) (Fin 4) ℝ) +
      δ3 • (A ^ 3 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ e0 = 0 := by rw [hdiff, Matrix.zero_mulVec]
  have hv1 : (δ0 • (1 : Matrix (Fin 4) (Fin 4) ℝ) + δ1 • A +
      δ2 • (A ^ 2 : Matrix (Fin 4) (Fin 4) ℝ) +
      δ3 • (A ^ 3 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ e1 = 0 := by rw [hdiff, Matrix.zero_mulVec]
  have eq_e1_0 : δ2 * (-2 * τ * θ) + δ3 * (-6 * τ * θ) = 0 := by
    have h := congrFun hv1 0
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [show e1 0 = 0 from rfl, hAe1, hA2e1, hA3e1_0] at h
    simpa using h
  have eq_e0_1 : δ2 * (2 * τ * θ) + δ3 * (-6 * τ ^ 3 * θ ^ 3 + 6 * τ * θ) = 0 := by
    have h := congrFun hv0 1
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [show e0 1 = 0 from rfl, hAe0, hA2e0, hA3e0_1] at h
    simpa using h
  have hδ3 : δ3 = 0 := by
    have hmul : 6 * τ ^ 3 * θ ^ 3 * δ3 = 0 := by linarith [eq_e1_0, eq_e0_1]
    exact (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hτ)) (pow_ne_zero 3 hθ))
  have hδ2 : δ2 = 0 := by
    have hmul : -2 * τ * θ * δ2 = 0 := by rw [hδ3, zero_mul, add_zero] at eq_e1_0; linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hτ) hθ)
  have hδ1 : δ1 = 0 := by
    have h := congrFun hv0 3
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hδ2, hδ3, zero_mul, add_zero] at h
    rw [show e0 3 = 0 from rfl, hAe0] at h
    simp only [Matrix.cons_val_three, mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (mul_ne_zero two_ne_zero hτ) hθ)
  have hδ0 : δ0 = 0 := by
    have h := congrFun hv0 0
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hδ1, hδ2, hδ3, zero_mul, add_zero] at h
    simpa [e0] using h
  have hd0 : annihilatingCoeffs A 4 0 = τ ^ 2 * θ ^ 2 + 1 := sub_eq_zero.mp hδ0
  have hd1 : annihilatingCoeffs A 4 1 = -2 * τ ^ 2 * θ ^ 2 - 4 := sub_eq_zero.mp hδ1
  have hd2 : annihilatingCoeffs A 4 2 = τ ^ 2 * θ ^ 2 + 6 := sub_eq_zero.mp hδ2
  have hd3 : annihilatingCoeffs A 4 3 = -4 := sub_eq_zero.mp hδ3
  ext i
  fin_cases i <;> simp [A, hd0, hd1, hd2, hd3, hd4]

/-- Exact repaired matrix identity (`examples.tex:107-112`): for arbitrary `τ ≠ 0, θ ≠ 0, m` and
`f₁, f₂, g`, `[F G] M_{A(θ), B(m)} D_{A(θ)} H_5(ex1U)` equals
`![![0, 0], ![0, 0], ![(τ² / m) f₁ - 2 (τ³ θ / m) f₂ + (τ² θ² + 1) g, g], ![(τ² / m) f₂, 0]]`. -/
theorem ex1_mul_MAB_DA_hankelH_eq {τ θ : ℝ} (hτ : τ ≠ 0) (hθ : θ ≠ 0) (m f₁ f₂ g : ℝ) :
    let F : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![f₁, -f₂, 0, f₂], ![f₂, 0, -f₂, 0]]
    let G : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of ![![0, 0], ![0, 0], ![g, 0], ![0, g]]
    Matrix.fromCols F G * MAB (ex1A τ θ) (ex1B τ m) 4 * DA (ex1A τ θ) (Fin 2) 4 *
        hankelH ex1U 5 =
      Matrix.of ![
        ![0, 0],
        ![0, 0],
        ![(τ ^ 2 / m) * f₁ - 2 * (τ ^ 3 * θ / m) * f₂ + (τ ^ 2 * θ ^ 2 + 1) * g, g],
        ![(τ ^ 2 / m) * f₂, 0]
      ] := by
  intro F G
  let A := ex1A τ θ
  let B := ex1B τ m
  let d := annihilatingCoeffs A 4
  have hd : d = ![τ ^ 2 * θ ^ 2 + 1, -2 * τ ^ 2 * θ ^ 2 - 4, τ ^ 2 * θ ^ 2 + 6, -4, 1] :=
    annihilatingCoeffs_ex1A hτ hθ
  have hH_col0 : ∀ p : Fin 5 × Fin 2, hankelH ex1U 5 p 0 = if p = (0, 0) then 1 else 0 := by
    rintro ⟨j, a⟩
    rw [hankelH_apply ex1U 5 (j, a) 0 (by decide)]
    fin_cases j <;> fin_cases a <;> simp [ex1U]
  have hH_col1 : ∀ p : Fin 5 × Fin 2, hankelH ex1U 5 p 1 = if p = (4, 0) then 1 else 0 := by
    rintro ⟨j, a⟩
    rw [hankelH_apply ex1U 5 (j, a) 1 (by decide)]
    fin_cases j <;> fin_cases a <;> simp [ex1U]
  have hDA_col0 : ∀ (j : Fin 5) (a : Fin 2), DA A (Fin 2) 4 (j, a) (0, 0) =
      if a = 0 then d j else 0 := fun j a ↦ by
    rw [DA_def, DAOf_apply]
    have hle : (j : ℕ) + ((0 : Fin 5) : ℕ) ≤ 4 := by have := j.isLt; omega
    rw [dite_eq_left hle]
    fin_cases a <;> simp [d, Matrix.one_apply]
  have hDA_col1 : ∀ (j : Fin 5) (a : Fin 2), DA A (Fin 2) 4 (j, a) (4, 0) =
      if j = 0 ∧ a = 0 then d 4 else 0 := fun j a ↦ by
    rw [DA_def, DAOf_apply]
    fin_cases j <;> fin_cases a <;> simp [d, Matrix.one_apply]
  have hAB1 : A ^ 0 * B = B := by rw [pow_zero, Matrix.one_mul]
  have hAB2 : A ^ (2 - 1) * B = A * B := by rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
  have hB0 : ∀ i : Fin 4, B i 0 = (![0, 0, τ ^ 2 / m, 0] : Fin 4 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp [B, ex1B]
  have hAB_col0 : ∀ i : Fin 4, (A * B) i 0 =
      (![τ ^ 2 / m, 0, 2 * (τ ^ 2 / m), -2 * τ * θ * (τ ^ 2 / m)] : Fin 4 → ℝ) i := fun i ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp_rw [hB0]
    fin_cases i <;> simp [A, ex1A]
  have hA2B_col0 : ∀ i : Fin 4, ((A ^ 2 : Matrix (Fin 4) (Fin 4) ℝ) * B) i 0 =
      (![2 * (τ ^ 2 / m), -2 * τ * θ * (τ ^ 2 / m),
        (3 - τ ^ 2 * θ ^ 2) * (τ ^ 2 / m), -6 * τ * θ * (τ ^ 2 / m)] : Fin 4 → ℝ) i := fun i ↦ by
    rw [pow_two, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_four]
    simp_rw [hAB_col0]
    fin_cases i <;> simp [A, ex1A] <;> ring
  have hA3B_col0 : ∀ i : Fin 4, ((A ^ 3 : Matrix (Fin 4) (Fin 4) ℝ) * B) i 0 =
      (![(3 - τ ^ 2 * θ ^ 2) * (τ ^ 2 / m), -6 * τ * θ * (τ ^ 2 / m),
        (4 - 4 * τ ^ 2 * θ ^ 2) * (τ ^ 2 / m),
        (-12 * τ * θ + 2 * τ ^ 3 * θ ^ 3) * (τ ^ 2 / m)] : Fin 4 → ℝ) i := fun i ↦ by
    rw [show (A ^ 3 : Matrix (Fin 4) (Fin 4) ℝ) * B =
        A * ((A ^ 2 : Matrix (Fin 4) (Fin 4) ℝ) * B) by rw [pow_succ', Matrix.mul_assoc],
      Matrix.mul_apply, Fin.sum_univ_four]
    simp_rw [hA2B_col0]
    fin_cases i <;> simp [A, ex1A] <;> ring
  have hMAB_col0 : ∀ r : Fin 4, (Matrix.fromCols F G * MAB A B 4) r (0, 0) =
      if r = 2 then g else 0 := fun r ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    fin_cases r <;> simp [F, G, Fin.sum_univ_two]
  have hMAB_col1 : ∀ r : Fin 4, (Matrix.fromCols F G * MAB A B 4) r (1, 0) =
      if r = 2 then 0 else if r = 3 then -(f₂ * (τ ^ 2 / m)) else 0 := fun r ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [MAB_inl, MAB_inr, Fin.val_one, Nat.one_pos, ↓reduceIte, Nat.sub_self, hAB1,
      Nat.one_ne_zero, mul_zero, Finset.sum_const_zero, add_zero, hB0]
    fin_cases r <;> simp [F, Fin.sum_univ_four]
  have hMAB_col2 : ∀ r : Fin 4, (Matrix.fromCols F G * MAB A B 4) r (2, 0) =
      if r = 2 then f₁ * (τ ^ 2 / m) - 2 * τ * θ * (τ ^ 2 / m) * f₂
      else if r = 3 then -(f₂ * (τ ^ 2 / m)) else 0 := fun r ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [MAB_inl, MAB_inr, Fin.val_two, show 0 < (2 : ℕ) by decide, ↓reduceIte, hAB2,
      show (2 : ℕ) ≠ 0 by decide, mul_zero, Finset.sum_const_zero, add_zero, hAB_col0]
    fin_cases r <;> simp [F, Fin.sum_univ_four] <;> ring
  have hMAB_col3 : ∀ r : Fin 4, (Matrix.fromCols F G * MAB A B 4) r (3, 0) =
      if r = 2 then 2 * f₁ * (τ ^ 2 / m) - 4 * τ * θ * (τ ^ 2 / m) * f₂
      else if r = 3 then (-1 + τ ^ 2 * θ ^ 2) * (τ ^ 2 / m) * f₂ else 0 := fun r ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [MAB_inl, MAB_inr, show ((3 : Fin 5) : ℕ) = 3 from rfl,
      show 0 < (3 : ℕ) by decide, ↓reduceIte,
      show (3 : ℕ) ≠ 0 by decide, mul_zero, Finset.sum_const_zero, add_zero, hA2B_col0]
    fin_cases r <;> simp [F, Fin.sum_univ_four] <;> ring
  have hMAB_col4 : ∀ r : Fin 4, (Matrix.fromCols F G * MAB A B 4) r (4, 0) =
      if r = 2 then (3 - τ ^ 2 * θ ^ 2) * (τ ^ 2 / m) * f₁ +
          (-6 * τ * θ + 2 * τ ^ 3 * θ ^ 3) * (τ ^ 2 / m) * f₂
      else if r = 3 then (-1 + 3 * τ ^ 2 * θ ^ 2) * (τ ^ 2 / m) * f₂ else 0 := fun r ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [MAB_inl, MAB_inr, show ((4 : Fin 5) : ℕ) = 4 from rfl,
      show 0 < (4 : ℕ) by decide, ↓reduceIte,
      show (4 : ℕ) ≠ 0 by decide, mul_zero, Finset.sum_const_zero, add_zero, hA3B_col0]
    fin_cases r <;> simp [F, Fin.sum_univ_four] <;> ring
  have hH0 (M : Matrix (Fin 4) (Fin (4 + 1) × Fin 2) ℝ) (r : Fin 4) :
      (M * hankelH ex1U 5) r 0 = M r (0, 0) := by
    rw [Matrix.mul_apply]
    have h : ∀ p : Fin (4 + 1) × Fin 2, M r p * hankelH ex1U 5 p 0 =
        if p = (0, 0) then M r (0, 0) else 0 := fun p ↦ by
      rw [hH_col0 p]; split_ifs with hp <;> simp [hp]
    simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hH1 (M : Matrix (Fin 4) (Fin (4 + 1) × Fin 2) ℝ) (r : Fin 4) :
      (M * hankelH ex1U 5) r 1 = M r (4, 0) := by
    rw [Matrix.mul_apply]
    have h : ∀ p : Fin (4 + 1) × Fin 2, M r p * hankelH ex1U 5 p 1 =
        if p = (4, 0) then M r (4, 0) else 0 := fun p ↦ by
      rw [hH_col1 p]; split_ifs with hp <;> simp [hp]
    simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hd0 : d 0 = τ ^ 2 * θ ^ 2 + 1 := by rw [hd]; rfl
  have hd1 : d 1 = -2 * τ ^ 2 * θ ^ 2 - 4 := by rw [hd]; rfl
  have hd2 : d 2 = τ ^ 2 * θ ^ 2 + 6 := by rw [hd]; rfl
  have hd3 : d 3 = -4 := by rw [hd]; rfl
  have hd4 : d 4 = 1 := by rw [hd]; rfl
  ext r c
  fin_cases c
  · change ((Matrix.fromCols F G * MAB A B 4 * DA A (Fin 2) 4) * hankelH ex1U 5) r 0 = _
    rw [hH0, Matrix.mul_apply, Fintype.sum_prod_type]
    have hterm : ∀ (j : Fin (4 + 1)) (a : Fin 2),
        (Matrix.fromCols F G * MAB A B 4) r (j, a) * DA A (Fin 2) 4 (j, a) (0, 0) =
          if a = 0 then (Matrix.fromCols F G * MAB A B 4) r (j, 0) * d j else 0 := by
      intro j a
      rw [hDA_col0 j a]
      split_ifs with ha <;> simp [ha]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change (∑ j : Fin 5, (Matrix.fromCols F G * MAB A B 4) r (j, 0) * d j) = _
    rw [Fin.sum_univ_five, hMAB_col0, hMAB_col1, hMAB_col2, hMAB_col3, hMAB_col4]
    fin_cases r <;> simp [hd0, hd1, hd2, hd3, hd4] <;> ring
  · change ((Matrix.fromCols F G * MAB A B 4 * DA A (Fin 2) 4) * hankelH ex1U 5) r 1 = _
    rw [hH1, Matrix.mul_apply, Fintype.sum_prod_type]
    have hterm : ∀ (j : Fin (4 + 1)) (a : Fin 2),
        (Matrix.fromCols F G * MAB A B 4) r (j, a) * DA A (Fin 2) 4 (j, a) (4, 0) =
          if j = 0 ∧ a = 0 then (Matrix.fromCols F G * MAB A B 4) r (0, 0) * d 4 else 0 := by
      intro j a
      rw [hDA_col1 j a]
      split_ifs with hja <;> simp [hja]
    simp_rw [hterm]
    have hsum : (∑ j : Fin 5, ∑ a : Fin 2,
        if j = 0 ∧ a = 0 then (Matrix.fromCols F G * MAB A B 4) r (0, 0) * d 4 else 0) =
        (Matrix.fromCols F G * MAB A B 4) r (0, 0) * d 4 := by
      rw [Finset.sum_eq_single (0 : Fin 5)]
      · rw [Finset.sum_eq_single (0 : Fin 2)]
        · simp
        · intro b _ hb; simp [hb]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro j _ hj; simp [hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum, hMAB_col0, hd4, mul_one]
    fin_cases r <;> simp

/-- **Example 1 universality (`examples.tex:114-117`)**: for every `τ > 0`, the two-impulse
hands-off input `ex1U` of horizon `T = 6` is `ex1SigmaPk τ`-universal for noiseless
identification via `th:GM_noiseless_generalized` (`k = 4`), despite not being persistently
exciting of order `5`. -/
theorem ex1_isUniversalInput {τ : ℝ} (hτ : 0 < τ) :
    IsUniversalInput (ex1SigmaPk τ) 0 0 6 ex1U := by
  have hMin : ex1SigmaPk τ ⊆ minPolyDegLe (Fin 4) (Fin 2) 4 := by
    rintro ⟨A, B⟩ _
    rw [mem_minPolyDegLe_iff]
    have hdiv := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
      (Matrix.charpoly_monic A).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdiv
  refine isUniversalInput_of_sub_mul_MAB_DA_hankelH_ne_zero hMin ?_
  rintro ⟨F, G⟩ hFG hFG0 ⟨A, B⟩ hp
  obtain ⟨p₁, hp₁, p₂, hp₂, hsub⟩ := Set.mem_sub.mp hFG
  obtain ⟨θ₁, m₁, _, _, rfl⟩ := hp₁
  obtain ⟨θ₂, m₂, _, _, rfl⟩ := hp₂
  obtain ⟨θ, m, hθ, hm, hAB⟩ := hp
  rcases Prod.ext_iff.mp hAB with ⟨rfl, rfl⟩
  have hF : F = Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0],
      ![(3 * τ ^ 2 * θ₁ ^ 2 - 1) - (3 * τ ^ 2 * θ₂ ^ 2 - 1), -(2 * τ * θ₁ - 2 * τ * θ₂),
        0, 2 * τ * θ₁ - 2 * τ * θ₂],
      ![2 * τ * θ₁ - 2 * τ * θ₂, 0, -(2 * τ * θ₁ - 2 * τ * θ₂), 0]] := by
    have hF1 : ex1A τ θ₁ - ex1A τ θ₂ = F := congrArg Prod.fst hsub
    rw [← hF1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex1A] <;> ring
  have hG : G = Matrix.of ![![0, 0], ![0, 0], ![τ ^ 2 / m₁ - τ ^ 2 / m₂, 0],
      ![0, τ ^ 2 / m₁ - τ ^ 2 / m₂]] := by
    have hG1 : ex1B τ m₁ - ex1B τ m₂ = G := congrArg Prod.snd hsub
    rw [← hG1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex1B]
  let f₁ : ℝ := (3 * τ ^ 2 * θ₁ ^ 2 - 1) - (3 * τ ^ 2 * θ₂ ^ 2 - 1)
  let f₂ : ℝ := 2 * τ * θ₁ - 2 * τ * θ₂
  let g : ℝ := τ ^ 2 / m₁ - τ ^ 2 / m₂
  have hF_eq : F = Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![f₁, -f₂, 0, f₂], ![f₂, 0, -f₂, 0]] :=
    hF
  have hG_eq : G = Matrix.of ![![0, 0], ![0, 0], ![g, 0], ![0, g]] := hG
  rw [hF_eq, hG_eq, ex1_mul_MAB_DA_hankelH_eq hτ.ne' hθ.ne' m f₁ f₂ g]
  intro hzero
  have hg0 : g = 0 := by
    simpa using congrFun (congrFun hzero 2) 1
  have hf20 : f₂ = 0 := by
    have h30 := congrFun (congrFun hzero 3) 0
    simp only [Matrix.of_apply, Matrix.zero_apply, Fin.isValue, Matrix.cons_val_three] at h30
    exact (mul_eq_zero.mp h30).resolve_left (div_ne_zero (pow_ne_zero 2 hτ.ne') hm.ne')
  have hf10 : f₁ = 0 := by
    have h20 := congrFun (congrFun hzero 2) 0
    simp only [Matrix.of_apply, Matrix.zero_apply, Fin.isValue, Matrix.cons_val_two,
      hg0, hf20, mul_zero, sub_zero, add_zero] at h20
    exact (mul_eq_zero.mp h20).resolve_left (div_ne_zero (pow_ne_zero 2 hτ.ne') hm.ne')
  apply hFG0
  ext i j
  · rw [hF_eq, hf10, hf20]; fin_cases i <;> fin_cases j <;> simp
  · rw [hG_eq, hg0]; fin_cases i <;> fin_cases j <;> simp

/-- Every trajectory driven by `ex1U` fails the prior-knowledge-free rank condition
`rank [H_1(x); H_1(u)] = 6` (`examples.tex:116-117`), because the second input channel is
identically zero. -/
theorem ex1_dataMatrix_rank_lt (x : Fin 7 → Fin 4 → ℝ) :
    (dataMatrix ex1U x).rank < Fintype.card (Fin 4) + Fintype.card (Fin 2) := by
  have hne : (dataMatrix ex1U x).rank ≠ Fintype.card (Fin 4 ⊕ Fin 2) := by
    intro hrank
    have hinj := (Matrix.rank_eq_card_iff_vecMul_injective (dataMatrix ex1U x)).mp hrank
    let v : Fin 4 ⊕ Fin 2 → ℝ := Pi.single (Sum.inr (1 : Fin 2)) 1
    have h0 : v ᵥ* dataMatrix ex1U x = 0 := by
      ext t
      rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply]
      have h1 : (∑ i : Fin 4, v (Sum.inl i) * dataMatrix ex1U x (Sum.inl i) t) = 0 := by
        simp [v]
      have h2 : (∑ a : Fin 2, v (Sum.inr a) * dataMatrix ex1U x (Sum.inr a) t) = 0 := by
        rw [Finset.sum_eq_single 1 _ (fun h ↦ absurd (Finset.mem_univ _) h)]
        · simp [v, dataMatrix_def, hankel1_apply, ex1U]; split_ifs <;> simp
        · intro a _ ha; simp [v, ha]
      rw [h1, h2, zero_add]
    have hcon := congrFun (hinj (h0.trans (Matrix.zero_vecMul _).symm)) (Sum.inr 1)
    simp [v] at hcon
  have hle := Matrix.rank_le_card_height (dataMatrix ex1U x)
  rw [Fintype.card_sum] at hne hle
  rw [Fintype.card_fin, Fintype.card_fin] at hle hne ⊢
  omega

end TwoImpulseUniversalInput

end Papers.arxiv_2607_00844
