module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ye Liang, "Parity-Skeleton First-Passage Dynamics and Optimal Intervention in Two-Sided Discrete
Monitoring Systems", arXiv:2609.13000v1, https://arxiv.org/abs/2609.13000v1.
Original paper copyright (c) 2026 Ye Liang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.TotalPositivity.KijimaMonotonicity
public import Papers.arxiv_2609_13000.RandomWalk

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity-Skeleton Weights, Transition Kernels, and Integer-Walk Equivalence

This module defines the even and odd parity-skeleton birth–death transition kernels
`evenSkeletonSubmatrix`, `evenSkeletonMatrix`, `oddSkeletonSubmatrix`, `oddSkeletonMatrix`
(eqs. `eq:even_prob`, `eq:odd_prob`) and proves their exact probabilistic correspondence with the
two-sided integer random walk `integerWalk p` via signed reflection symmetry (`eq:surv_even`,
`eq:surv_odd`), together with their row-stochasticity, substochasticity, and tridiagonal
structure.

## Main declarations

* **Parity weights and skeleton transition matrices (`eq:even_prob`, `eq:odd_prob`)**:
  - `symWeight`, `symWeight_pos`, `evenWeight`, `evenWeight_pos`, `oddWeight`, `oddWeight_pos`.
  - `paritySkeletonSubmatrix`, `paritySkeletonMatrix`.
  - `evenSkeletonSubmatrix`, `evenSkeletonMatrix`, `oddSkeletonSubmatrix`, `oddSkeletonMatrix`.
  - `evenSkeletonMatrix_mem_rowStochastic`, `oddSkeletonMatrix_mem_rowStochastic`,
    `isRowSubstochastic_evenSkeletonSubmatrix`, `isRowSubstochastic_oddSkeletonSubmatrix`.
* **Exact probabilistic bridge from `integerWalk p` (`eq:surv_even`, `eq:surv_odd`)**:
  - `pow_signedTransientMatrix_zero_reflect`, `pow_signedTransientMatrix_zero_parity_zero`,
    `cond_sign_prob_absorbed_eq`, `cond_sign_prob_eq`.
  - `paritySurv_even_eq_pow_mulVec_one`, `paritySurv_even_eq_absorbingSurvival`,
    `paritySurv_odd_succ_eq_pow_mulVec_one`, `paritySurv_odd_succ_eq_absorbingSurvival`.

## Source correspondence

`arxiv.tex` (`arXiv:2609.13000`):
* Section 2.2 (lines 335–365, eqs. `\label{eq:even_prob}`, `\label{eq:odd_prob}`):
  `symWeight`, `evenWeight`, `oddWeight`, `cond_sign_prob_eq`, `evenSkeletonSubmatrix`,
  `evenSkeletonMatrix`, `oddSkeletonSubmatrix`, `oddSkeletonMatrix`.
* Section 3.2 (lines 521–541, eqs. `\label{eq:surv_even}`, `\label{eq:surv_odd}`):
  `paritySurv_even_eq_pow_mulVec_one`, `paritySurv_odd_succ_eq_pow_mulVec_one`,
  `paritySurv_even_eq_absorbingSurvival`, `paritySurv_odd_succ_eq_absorbingSurvival`.
-/

@[expose] public section

namespace Papers.arxiv_2609_13000

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix Topology

/-! ### 1. Parity weights and parity-skeleton transition matrices -/

section ParitySkeletonDefs

/-- Symmetric power-sum weight `p^m + (1 - p)^m` for `p : unitInterval` and `m : ℕ`. -/
def symWeight (p : unitInterval) (m : ℕ) : ℝ :=
  (p : ℝ) ^ m + (1 - (p : ℝ)) ^ m

theorem symWeight_def (p : unitInterval) (m : ℕ) :
    symWeight p m = (p : ℝ) ^ m + (1 - (p : ℝ)) ^ m := rfl

/-- `symWeight p m` is strictly positive for all `p : unitInterval` and `m : ℕ`. -/
theorem symWeight_pos (p : unitInterval) (m : ℕ) : 0 < symWeight p m := by
  rw [symWeight_def]
  have hp : 0 ≤ (p : ℝ) := p.2.1
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  rcases hp.eq_or_lt with hp0 | hp_pos
  · rw [← hp0, sub_zero, one_pow]; linarith [pow_nonneg (le_refl (0 : ℝ)) m]
  · exact add_pos_of_pos_of_nonneg (pow_pos hp_pos m) (pow_nonneg hq m)

private lemma weight_step_identity (p : ℝ) (m : ℕ) :
    ((p ^ (m + 2) + (1 - p) ^ (m + 2)) + 2 * p * (1 - p) * (p ^ m + (1 - p) ^ m) +
      (p ^ m * (1 - p) ^ 2 + (1 - p) ^ m * p ^ 2)) = p ^ m + (1 - p) ^ m := by ring

/-- Even-parity symmetrization weight `a_i = p^(2i) + (1 - p)^(2i)`. -/
def evenWeight (p : unitInterval) (i : ℕ) : ℝ :=
  (p : ℝ) ^ (2 * i) + (1 - (p : ℝ)) ^ (2 * i)

theorem evenWeight_def (p : unitInterval) (i : ℕ) :
    evenWeight p i = (p : ℝ) ^ (2 * i) + (1 - (p : ℝ)) ^ (2 * i) := rfl

@[simp, grind =]
theorem evenWeight_zero (p : unitInterval) : evenWeight p 0 = 2 := by
  rw [evenWeight_def]; norm_num

/-- `evenWeight p i` is strictly positive for every `p : unitInterval` and `i : ℕ`. -/
theorem evenWeight_pos (p : unitInterval) (i : ℕ) : 0 < evenWeight p i :=
  symWeight_pos p (2 * i)

/-- Odd-parity symmetrization weight `a^{odd}_{i+1} = p^(2i+1) + (1 - p)^(2i+1)`. -/
def oddWeight (p : unitInterval) (i : ℕ) : ℝ :=
  (p : ℝ) ^ (2 * i + 1) + (1 - (p : ℝ)) ^ (2 * i + 1)

theorem oddWeight_def (p : unitInterval) (i : ℕ) :
    oddWeight p i = (p : ℝ) ^ (2 * i + 1) + (1 - (p : ℝ)) ^ (2 * i + 1) := rfl

@[simp, grind =]
theorem oddWeight_zero (p : unitInterval) : oddWeight p 0 = 1 := by
  rw [oddWeight_def]; ring

/-- `oddWeight p i` is strictly positive for every `p : unitInterval` and `i : ℕ`. -/
theorem oddWeight_pos (p : unitInterval) (i : ℕ) : 0 < oddWeight p i :=
  symWeight_pos p (2 * i + 1)

/-- Unified transient parity-skeleton matrix `Q` on `Fin r` with parity offset `off ∈ {0, 1}`. -/
noncomputable def paritySkeletonSubmatrix (p : unitInterval) (off r : ℕ) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun i j ↦
    if i.1 = 0 then
      if j.1 = 0 then (if off = 0 then 2 else 3) * (p : ℝ) * (1 - (p : ℝ))
      else if j.1 = 1 then (p : ℝ) ^ (off + 2) + (1 - (p : ℝ)) ^ (off + 2)
      else 0
    else if j.1 = i.1 + 1 then
      ((p : ℝ) ^ (2 * (i.1 + 1) + off) + (1 - (p : ℝ)) ^ (2 * (i.1 + 1) + off)) /
        ((p : ℝ) ^ (2 * i.1 + off) + (1 - (p : ℝ)) ^ (2 * i.1 + off))
    else if j.1 = i.1 then
      2 * (p : ℝ) * (1 - (p : ℝ))
    else if j.1 + 1 = i.1 then
      ((p : ℝ) ^ (2 * i.1 + off) * (1 - (p : ℝ)) ^ 2 +
        (1 - (p : ℝ)) ^ (2 * i.1 + off) * (p : ℝ) ^ 2) /
        ((p : ℝ) ^ (2 * i.1 + off) + (1 - (p : ℝ)) ^ (2 * i.1 + off))
    else 0

theorem paritySkeletonSubmatrix_apply (p : unitInterval) (off r : ℕ) (i j : Fin r) :
    paritySkeletonSubmatrix p off r i j =
      if i.1 = 0 then
        if j.1 = 0 then (if off = 0 then 2 else 3) * (p : ℝ) * (1 - (p : ℝ))
        else if j.1 = 1 then (p : ℝ) ^ (off + 2) + (1 - (p : ℝ)) ^ (off + 2)
        else 0
      else if j.1 = i.1 + 1 then
        ((p : ℝ) ^ (2 * (i.1 + 1) + off) + (1 - (p : ℝ)) ^ (2 * (i.1 + 1) + off)) /
          ((p : ℝ) ^ (2 * i.1 + off) + (1 - (p : ℝ)) ^ (2 * i.1 + off))
      else if j.1 = i.1 then
        2 * (p : ℝ) * (1 - (p : ℝ))
      else if j.1 + 1 = i.1 then
        ((p : ℝ) ^ (2 * i.1 + off) * (1 - (p : ℝ)) ^ 2 +
          (1 - (p : ℝ)) ^ (2 * i.1 + off) * (p : ℝ) ^ 2) /
          ((p : ℝ) ^ (2 * i.1 + off) + (1 - (p : ℝ)) ^ (2 * i.1 + off))
      else 0 := rfl

/-- Unified absorbing parity-skeleton matrix `P` on `Fin (r + 1)` with parity offset `off ∈ {0, 1}`.
-/
noncomputable def paritySkeletonMatrix (p : unitInterval) (off r : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun i j ↦
    if i.1 = r then
      if j.1 = r then 1 else 0
    else if i.1 = 0 then
      if j.1 = 0 then (if off = 0 then 2 else 3) * (p : ℝ) * (1 - (p : ℝ))
      else if j.1 = 1 then (p : ℝ) ^ (off + 2) + (1 - (p : ℝ)) ^ (off + 2)
      else 0
    else if j.1 = i.1 + 1 then
      ((p : ℝ) ^ (2 * (i.1 + 1) + off) + (1 - (p : ℝ)) ^ (2 * (i.1 + 1) + off)) /
        ((p : ℝ) ^ (2 * i.1 + off) + (1 - (p : ℝ)) ^ (2 * i.1 + off))
    else if j.1 = i.1 then
      2 * (p : ℝ) * (1 - (p : ℝ))
    else if j.1 + 1 = i.1 then
      ((p : ℝ) ^ (2 * i.1 + off) * (1 - (p : ℝ)) ^ 2 +
        (1 - (p : ℝ)) ^ (2 * i.1 + off) * (p : ℝ) ^ 2) /
        ((p : ℝ) ^ (2 * i.1 + off) + (1 - (p : ℝ)) ^ (2 * i.1 + off))
    else 0

theorem paritySkeletonMatrix_apply (p : unitInterval) (off r : ℕ) (i j : Fin (r + 1)) :
    paritySkeletonMatrix p off r i j =
      if i.1 = r then
        if j.1 = r then 1 else 0
      else if i.1 = 0 then
        if j.1 = 0 then (if off = 0 then 2 else 3) * (p : ℝ) * (1 - (p : ℝ))
        else if j.1 = 1 then (p : ℝ) ^ (off + 2) + (1 - (p : ℝ)) ^ (off + 2)
        else 0
      else if j.1 = i.1 + 1 then
        ((p : ℝ) ^ (2 * (i.1 + 1) + off) + (1 - (p : ℝ)) ^ (2 * (i.1 + 1) + off)) /
          ((p : ℝ) ^ (2 * i.1 + off) + (1 - (p : ℝ)) ^ (2 * i.1 + off))
      else if j.1 = i.1 then
        2 * (p : ℝ) * (1 - (p : ℝ))
      else if j.1 + 1 = i.1 then
        ((p : ℝ) ^ (2 * i.1 + off) * (1 - (p : ℝ)) ^ 2 +
          (1 - (p : ℝ)) ^ (2 * i.1 + off) * (p : ℝ) ^ 2) /
          ((p : ℝ) ^ (2 * i.1 + off) + (1 - (p : ℝ)) ^ (2 * i.1 + off))
      else 0 := rfl

/-- Transient parity-skeleton submatrix `Q_even` on `Fin r` (states `{0, …, r - 1}`) for even
barrier `k = 2 * r`. -/
noncomputable def evenSkeletonSubmatrix (p : unitInterval) (r : ℕ) :
    Matrix (Fin r) (Fin r) ℝ :=
  paritySkeletonSubmatrix p 0 r

theorem evenSkeletonSubmatrix_def (p : unitInterval) (r : ℕ) :
    evenSkeletonSubmatrix p r = paritySkeletonSubmatrix p 0 r := rfl

@[simp, grind =]
theorem evenSkeletonSubmatrix_apply (p : unitInterval) (r : ℕ) (i j : Fin r) :
    evenSkeletonSubmatrix p r i j =
      if i.1 = 0 then
        if j.1 = 0 then 2 * (p : ℝ) * (1 - (p : ℝ))
        else if j.1 = 1 then evenWeight p 1
        else 0
      else if j.1 = i.1 + 1 then
        evenWeight p (i.1 + 1) / evenWeight p i.1
      else if j.1 = i.1 then
        2 * (p : ℝ) * (1 - (p : ℝ))
      else if j.1 + 1 = i.1 then
        ((p : ℝ) ^ (2 * i.1) * (1 - (p : ℝ)) ^ 2 + (1 - (p : ℝ)) ^ (2 * i.1) * (p : ℝ) ^ 2) /
          evenWeight p i.1
      else 0 := by
  simp [evenSkeletonSubmatrix, paritySkeletonSubmatrix, evenWeight]

/-- Full absorbing parity-skeleton transition matrix `P_even` on `Fin (r + 1)` with absorbing top
state `Fin.last r`. -/
noncomputable def evenSkeletonMatrix (p : unitInterval) (r : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  paritySkeletonMatrix p 0 r

theorem evenSkeletonMatrix_def (p : unitInterval) (r : ℕ) :
    evenSkeletonMatrix p r = paritySkeletonMatrix p 0 r := rfl

@[simp, grind =]
theorem evenSkeletonMatrix_apply (p : unitInterval) (r : ℕ) (i j : Fin (r + 1)) :
    evenSkeletonMatrix p r i j =
      if i.1 = r then
        if j.1 = r then 1 else 0
      else if i.1 = 0 then
        if j.1 = 0 then 2 * (p : ℝ) * (1 - (p : ℝ))
        else if j.1 = 1 then evenWeight p 1
        else 0
      else if j.1 = i.1 + 1 then
        evenWeight p (i.1 + 1) / evenWeight p i.1
      else if j.1 = i.1 then
        2 * (p : ℝ) * (1 - (p : ℝ))
      else if j.1 + 1 = i.1 then
        ((p : ℝ) ^ (2 * i.1) * (1 - (p : ℝ)) ^ 2 + (1 - (p : ℝ)) ^ (2 * i.1) * (p : ℝ) ^ 2) /
          evenWeight p i.1
      else 0 := by
  simp [evenSkeletonMatrix, paritySkeletonMatrix, evenWeight]

/-- Transient parity-skeleton submatrix `Q_odd` on `Fin r` (0-based indexing of states
`{1, …, r}`) for odd barrier `k = 2 * r + 1`. -/
noncomputable def oddSkeletonSubmatrix (p : unitInterval) (r : ℕ) :
    Matrix (Fin r) (Fin r) ℝ :=
  paritySkeletonSubmatrix p 1 r

theorem oddSkeletonSubmatrix_def (p : unitInterval) (r : ℕ) :
    oddSkeletonSubmatrix p r = paritySkeletonSubmatrix p 1 r := rfl

@[simp, grind =]
theorem oddSkeletonSubmatrix_apply (p : unitInterval) (r : ℕ) (i j : Fin r) :
    oddSkeletonSubmatrix p r i j =
      if i.1 = 0 then
        if j.1 = 0 then 3 * (p : ℝ) * (1 - (p : ℝ))
        else if j.1 = 1 then oddWeight p 1
        else 0
      else if j.1 = i.1 + 1 then
        oddWeight p (i.1 + 1) / oddWeight p i.1
      else if j.1 = i.1 then
        2 * (p : ℝ) * (1 - (p : ℝ))
      else if j.1 + 1 = i.1 then
        ((p : ℝ) ^ (2 * i.1 + 1) * (1 - (p : ℝ)) ^ 2 +
          (1 - (p : ℝ)) ^ (2 * i.1 + 1) * (p : ℝ) ^ 2) / oddWeight p i.1
      else 0 := by
  simp [oddSkeletonSubmatrix, paritySkeletonSubmatrix, oddWeight]

/-- Full absorbing parity-skeleton transition matrix `P_odd` on `Fin (r + 1)` with absorbing top
state `Fin.last r`. -/
noncomputable def oddSkeletonMatrix (p : unitInterval) (r : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  paritySkeletonMatrix p 1 r

theorem oddSkeletonMatrix_def (p : unitInterval) (r : ℕ) :
    oddSkeletonMatrix p r = paritySkeletonMatrix p 1 r := rfl

@[simp, grind =]
theorem oddSkeletonMatrix_apply (p : unitInterval) (r : ℕ) (i j : Fin (r + 1)) :
    oddSkeletonMatrix p r i j =
      if i.1 = r then
        if j.1 = r then 1 else 0
      else if i.1 = 0 then
        if j.1 = 0 then 3 * (p : ℝ) * (1 - (p : ℝ))
        else if j.1 = 1 then oddWeight p 1
        else 0
      else if j.1 = i.1 + 1 then
        oddWeight p (i.1 + 1) / oddWeight p i.1
      else if j.1 = i.1 then
        2 * (p : ℝ) * (1 - (p : ℝ))
      else if j.1 + 1 = i.1 then
        ((p : ℝ) ^ (2 * i.1 + 1) * (1 - (p : ℝ)) ^ 2 +
          (1 - (p : ℝ)) ^ (2 * i.1 + 1) * (p : ℝ) ^ 2) / oddWeight p i.1
      else 0 := by
  simp [oddSkeletonMatrix, paritySkeletonMatrix, oddWeight]

/-- `paritySkeletonSubmatrix p off r` is the transient `Fin r × Fin r` principal submatrix of
`paritySkeletonMatrix p off r`. -/
theorem paritySkeletonMatrix_submatrix_castSucc (p : unitInterval) (off r : ℕ) :
    (paritySkeletonMatrix p off r).submatrix Fin.castSucc Fin.castSucc =
      paritySkeletonSubmatrix p off r := by
  ext i j
  have hi : i.1 ≠ r := i.isLt.ne
  rw [Matrix.submatrix_apply, paritySkeletonMatrix, paritySkeletonSubmatrix,
    Fin.val_castSucc, Fin.val_castSucc, ite_eq_right hi]

/-- `evenSkeletonSubmatrix p r` is the transient `Fin r × Fin r` principal submatrix of
`evenSkeletonMatrix p r`. -/
@[simp]
theorem evenSkeletonMatrix_submatrix_castSucc (p : unitInterval) (r : ℕ) :
    (evenSkeletonMatrix p r).submatrix Fin.castSucc Fin.castSucc =
      evenSkeletonSubmatrix p r :=
  paritySkeletonMatrix_submatrix_castSucc p 0 r

/-- `oddSkeletonSubmatrix p r` is the transient `Fin r × Fin r` principal submatrix of
`oddSkeletonMatrix p r`. -/
@[simp]
theorem oddSkeletonMatrix_submatrix_castSucc (p : unitInterval) (r : ℕ) :
    (oddSkeletonMatrix p r).submatrix Fin.castSucc Fin.castSucc =
      oddSkeletonSubmatrix p r :=
  paritySkeletonMatrix_submatrix_castSucc p 1 r

/-- The top state `Fin.last r` of `evenSkeletonMatrix p r` is absorbing. -/
theorem evenSkeletonMatrix_last_last (p : unitInterval) (r : ℕ) :
    evenSkeletonMatrix p r (Fin.last r) (Fin.last r) = 1 := by
  simp [evenSkeletonMatrix_apply]

/-- The top state `Fin.last r` of `oddSkeletonMatrix p r` is absorbing. -/
theorem oddSkeletonMatrix_last_last (p : unitInterval) (r : ℕ) :
    oddSkeletonMatrix p r (Fin.last r) (Fin.last r) = 1 := by
  simp [oddSkeletonMatrix_apply]

/-- `paritySkeletonMatrix p off r` is tridiagonal. -/
theorem paritySkeletonMatrix_tridiagonal (p : unitInterval) (off r : ℕ)
    (i j : Fin (r + 1)) (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    paritySkeletonMatrix p off r i j = 0 := by
  dsimp only [paritySkeletonMatrix]
  have hi_le : i.1 ≤ r := Nat.le_of_lt_succ i.2
  have hj_le : j.1 ≤ r := Nat.le_of_lt_succ j.2
  by_cases hir : i.1 = r
  · rw [ite_eq_left hir, ite_eq_right (by omega)]
  · rw [ite_eq_right hir]
    by_cases hi0 : i.1 = 0
    · rw [ite_eq_left hi0, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right hi0, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]

/-- `evenSkeletonMatrix p r` is tridiagonal. -/
theorem evenSkeletonMatrix_tridiagonal (p : unitInterval) (r : ℕ)
    (i j : Fin (r + 1)) (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    evenSkeletonMatrix p r i j = 0 :=
  paritySkeletonMatrix_tridiagonal p 0 r i j hij

/-- `oddSkeletonMatrix p r` is tridiagonal. -/
theorem oddSkeletonMatrix_tridiagonal (p : unitInterval) (r : ℕ)
    (i j : Fin (r + 1)) (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    oddSkeletonMatrix p r i j = 0 :=
  paritySkeletonMatrix_tridiagonal p 1 r i j hij

/-- Tridiagonal row-sum reduction on `Fin (r + 1)` at an interior index `0 < i < r`. -/
theorem sum_fin_tridiag {r : ℕ} (f : Fin (r + 1) → ℝ) {i : Fin (r + 1)}
    (hi0 : 0 < i.1) (hir : i.1 < r)
    (hzero : ∀ j : Fin (r + 1), j.1 ≠ i.1 - 1 → j.1 ≠ i.1 → j.1 ≠ i.1 + 1 → f j = 0) :
    ∑ j : Fin (r + 1), f j =
      f ⟨i.1 - 1, by omega⟩ + f i + f ⟨i.1 + 1, by omega⟩ := by
  let a : Fin (r + 1) := ⟨i.1 - 1, by omega⟩
  let c : Fin (r + 1) := ⟨i.1 + 1, by omega⟩
  have hai : a ≠ i := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [a] at hv; omega
  have hac : a ≠ c := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [a, c] at hv; omega
  have hic : i ≠ c := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [c] at hv; omega
  rw [← Finset.sum_subset (s₁ := {a, i, c}) (Finset.subset_univ _)]
  · rw [Finset.sum_insert (by simp [hai, hac]), Finset.sum_pair hic, add_assoc]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hzero j (fun h ↦ hj.1 (Fin.ext h)) (fun h ↦ hj.2.1 (Fin.ext h))
      (fun h ↦ hj.2.2 (Fin.ext h))

private lemma sum_fin_pair01 {r : ℕ} (hr : 0 < r) (f : Fin (r + 1) → ℝ)
    (hzero : ∀ j : Fin (r + 1), j.1 ≠ 0 → j.1 ≠ 1 → f j = 0) :
    ∑ j : Fin (r + 1), f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let a : Fin (r + 1) := ⟨0, by omega⟩
  let b : Fin (r + 1) := ⟨1, by omega⟩
  have hab : a ≠ b := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [a, b] at hv; omega
  rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _), Finset.sum_pair hab]
  intro j _ hj
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  exact hzero j (fun h ↦ hj.1 (Fin.ext h)) (fun h ↦ hj.2 (Fin.ext h))

/-- `paritySkeletonMatrix p off r` is row-stochastic whenever `off = 0` or `off = 1`. -/
lemma paritySkeletonMatrix_mem_rowStochastic (p : unitInterval) {off : ℕ}
    (hoff : off = 0 ∨ off = 1) (r : ℕ) :
    paritySkeletonMatrix p off r ∈ Matrix.rowStochastic ℝ (Fin (r + 1)) := by
  have hp : 0 ≤ (p : ℝ) := p.2.1
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [paritySkeletonMatrix]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (by norm_num) hp) hq
    · exact mul_nonneg (mul_nonneg (by norm_num) hp) hq
    · exact (symWeight_pos p (off + 2)).le
    · exact le_rfl
    · exact div_nonneg (symWeight_pos p _).le (symWeight_pos p _).le
    · positivity
    · exact div_nonneg (by positivity) (symWeight_pos p _).le
    · exact le_rfl
  · by_cases hir : i.1 = r
    · rw [Finset.sum_eq_single (Fin.last r)]
      · dsimp only [paritySkeletonMatrix]
        rw [ite_eq_left hir, ite_eq_left (Fin.val_last r)]
      · intro j _ hj
        dsimp only [paritySkeletonMatrix]
        rw [ite_eq_left hir, ite_eq_right (fun h ↦ hj (Fin.ext (h.trans (Fin.val_last r).symm)))]
      · exact fun hm ↦ absurd (Finset.mem_univ (Fin.last r)) hm
    · have hi_lt : i.1 < r := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) hir
      by_cases hi0 : i.1 = 0
      · rw [sum_fin_pair01 (by omega) (paritySkeletonMatrix p off r i) (fun j hj0 hj1 ↦ by
          dsimp only [paritySkeletonMatrix]
          rw [ite_eq_right hir, ite_eq_left hi0, ite_eq_right hj0, ite_eq_right hj1])]
        have h00 : paritySkeletonMatrix p off r i ⟨0, by omega⟩ =
            (if off = 0 then 2 else 3) * (p : ℝ) * (1 - (p : ℝ)) := by
          dsimp only [paritySkeletonMatrix]; rw [ite_eq_right hir, ite_eq_left hi0, ite_eq_left rfl]
        have h01 : paritySkeletonMatrix p off r i ⟨1, by omega⟩ = symWeight p (off + 2) := by
          dsimp only [paritySkeletonMatrix, symWeight]
          rw [ite_eq_right hir, ite_eq_left hi0, ite_eq_right one_ne_zero, ite_eq_left rfl]
        rw [h00, h01, symWeight]
        rcases hoff with rfl | rfl <;> [norm_num; norm_num] <;> ring
      · rw [sum_fin_tridiag (paritySkeletonMatrix p off r i) (by omega) hi_lt
          (fun j hm hz hp1 ↦ paritySkeletonMatrix_tridiagonal p off r i j (by omega))]
        have h1 : paritySkeletonMatrix p off r i ⟨i.1 - 1, by omega⟩ =
            ((p : ℝ) ^ (2 * i.1 + off) * (1 - (p : ℝ)) ^ 2 +
              (1 - (p : ℝ)) ^ (2 * i.1 + off) * (p : ℝ) ^ 2) / symWeight p (2 * i.1 + off) := by
          dsimp only [paritySkeletonMatrix, symWeight]
          have hc1 : ¬ i.1 - 1 = i.1 + 1 := by omega
          have hc2 : ¬ i.1 - 1 = i.1 := by omega
          have hc3 : i.1 - 1 + 1 = i.1 := by omega
          rw [ite_eq_right hir, ite_eq_right hi0, ite_eq_right hc1, ite_eq_right hc2,
            ite_eq_left hc3]
        have h2 : paritySkeletonMatrix p off r i i = 2 * (p : ℝ) * (1 - (p : ℝ)) := by
          dsimp only [paritySkeletonMatrix]
          rw [ite_eq_right hir, ite_eq_right hi0, ite_eq_right (by omega), ite_eq_left rfl]
        have h3 : paritySkeletonMatrix p off r i ⟨i.1 + 1, by omega⟩ =
            symWeight p (2 * (i.1 + 1) + off) / symWeight p (2 * i.1 + off) := by
          dsimp only [paritySkeletonMatrix, symWeight]
          rw [ite_eq_right hir, ite_eq_right hi0, ite_eq_left rfl]
        rw [h1, h2, h3]
        have hpos : symWeight p (2 * i.1 + off) ≠ 0 := (symWeight_pos p _).ne'
        field_simp [hpos]
        simp only [symWeight, show 2 * (i.1 + 1) + off = (2 * i.1 + off) + 2 by omega]
        linarith [weight_step_identity (p : ℝ) (2 * i.1 + off)]

/-- `evenSkeletonMatrix p r` is row-stochastic for every `p : unitInterval` and `r : ℕ`. -/
theorem evenSkeletonMatrix_mem_rowStochastic (p : unitInterval) (r : ℕ) :
    evenSkeletonMatrix p r ∈ Matrix.rowStochastic ℝ (Fin (r + 1)) :=
  paritySkeletonMatrix_mem_rowStochastic p (Or.inl rfl) r

/-- `oddSkeletonMatrix p r` is row-stochastic for every `p : unitInterval` and `r : ℕ`. -/
theorem oddSkeletonMatrix_mem_rowStochastic (p : unitInterval) (r : ℕ) :
    oddSkeletonMatrix p r ∈ Matrix.rowStochastic ℝ (Fin (r + 1)) :=
  paritySkeletonMatrix_mem_rowStochastic p (Or.inr rfl) r

/-- `paritySkeletonSubmatrix p off r` is row-substochastic whenever `off = 0` or `off = 1`. -/
lemma isRowSubstochastic_paritySkeletonSubmatrix (p : unitInterval) {off : ℕ}
    (hoff : off = 0 ∨ off = 1) (r : ℕ) : (paritySkeletonSubmatrix p off r).IsRowSubstochastic := by
  have hsto := paritySkeletonMatrix_mem_rowStochastic p hoff r
  rw [Matrix.isRowSubstochastic_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [← paritySkeletonMatrix_submatrix_castSucc p off r, Matrix.submatrix_apply]
    exact Matrix.nonneg_of_mem_rowStochastic hsto
  · have hrow := Matrix.sum_row_of_mem_rowStochastic hsto (Fin.castSucc i)
    rw [Fin.sum_univ_castSucc] at hrow
    have hlast : 0 ≤ paritySkeletonMatrix p off r (Fin.castSucc i) (Fin.last r) :=
      Matrix.nonneg_of_mem_rowStochastic hsto
    have hsub : ∑ j : Fin r, paritySkeletonSubmatrix p off r i j =
        ∑ j : Fin r, paritySkeletonMatrix p off r (Fin.castSucc i) (Fin.castSucc j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← paritySkeletonMatrix_submatrix_castSucc p off r, Matrix.submatrix_apply]
    linarith

/-- `evenSkeletonSubmatrix p r` is row-substochastic for every `p : unitInterval` and `r : ℕ`. -/
theorem isRowSubstochastic_evenSkeletonSubmatrix (p : unitInterval) (r : ℕ) :
    (evenSkeletonSubmatrix p r).IsRowSubstochastic :=
  isRowSubstochastic_paritySkeletonSubmatrix p (Or.inl rfl) r

/-- `oddSkeletonSubmatrix p r` is row-substochastic for every `p : unitInterval` and `r : ℕ`. -/
theorem isRowSubstochastic_oddSkeletonSubmatrix (p : unitInterval) (r : ℕ) :
    (oddSkeletonSubmatrix p r).IsRowSubstochastic :=
  isRowSubstochastic_paritySkeletonSubmatrix p (Or.inr rfl) r

end ParitySkeletonDefs

/-! ### 2. Probabilistic bridge from `integerWalk p` to `Q_even` and `Q_odd` -/

section ProbabilisticBridge

private lemma natAbs_natCast_lt {u k : ℕ} (h : u < k) : ((u : ℤ)).natAbs < k := by
  simpa using h

private lemma natAbs_neg_natCast_lt {u k : ℕ} (h : u < k) : (-(u : ℤ)).natAbs < k := by
  simpa using h

private lemma natAbs_natCast_sub_lt {u d k : ℕ} (hd : d ≤ u) (h : u - d < k) :
    ((u : ℤ) - d).natAbs < k := by
  have heq : (u : ℤ) - d = ((u - d : ℕ) : ℤ) := by omega
  rw [heq]; exact natAbs_natCast_lt h

private lemma natAbs_neg_natCast_add_lt {u d k : ℕ} (hd : d ≤ u) (h : u - d < k) :
    (-(u : ℤ) + d).natAbs < k := by
  have heq : -(u : ℤ) + d = -((u - d : ℕ) : ℤ) := by omega
  rw [heq]; exact natAbs_neg_natCast_lt h

private lemma natAbs_natCast_add_lt {u d k : ℕ} (h : u + d < k) :
    ((u : ℤ) + d).natAbs < k := by
  have heq : (u : ℤ) + d = ((u + d : ℕ) : ℤ) := by push_cast; ring
  rw [heq]; exact natAbs_natCast_lt h

private lemma natAbs_neg_natCast_sub_lt {u d k : ℕ} (h : u + d < k) :
    (-(u : ℤ) - d).natAbs < k := by
  have heq : -(u : ℤ) - d = -((u + d : ℕ) : ℤ) := by push_cast; ring
  rw [heq]; exact natAbs_neg_natCast_lt h

private lemma pow_signedTransientMatrix_succ_apply (p : unitInterval) {k : ℕ}
    (s t : SignedState k) (m : ℕ) :
    ((signedTransientMatrix p k) ^ (m + 1)) s t =
      (if h : (t.1 - 1).natAbs < k then
        ((signedTransientMatrix p k) ^ m) s ⟨t.1 - 1, h⟩ * (p : ℝ) else 0) +
      (if h : (t.1 + 1).natAbs < k then
        ((signedTransientMatrix p k) ^ m) s ⟨t.1 + 1, h⟩ * (1 - (p : ℝ)) else 0) := by
  rw [pow_succ, Matrix.mul_apply]
  have hsplit : ∀ u : SignedState k,
      ((signedTransientMatrix p k) ^ m) s u * signedTransientMatrix p k u t =
        (if u.1 = t.1 - 1 then ((signedTransientMatrix p k) ^ m) s u * (p : ℝ) else 0) +
        (if u.1 = t.1 + 1 then ((signedTransientMatrix p k) ^ m) s u * (1 - (p : ℝ)) else 0) := by
    intro u
    rw [signedTransientMatrix_apply]
    by_cases h1 : t.1 = u.1 + 1
    · rw [ite_eq_left h1, ite_eq_left (show u.1 = t.1 - 1 by omega),
        ite_eq_right (show ¬ u.1 = t.1 + 1 by omega), add_zero]
    · rw [ite_eq_right h1, ite_eq_right (show ¬ u.1 = t.1 - 1 by omega), zero_add]
      by_cases h2 : t.1 = u.1 - 1
      · rw [ite_eq_left h2, ite_eq_left (show u.1 = t.1 + 1 by omega)]
      · rw [ite_eq_right h2, ite_eq_right (show ¬ u.1 = t.1 + 1 by omega), mul_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · by_cases h : (t.1 - 1).natAbs < k
    · rw [dite_eq_left h]
      let u₀ : SignedState k := ⟨t.1 - 1, h⟩
      rw [Finset.sum_eq_single u₀ (fun u _ hu ↦ ite_eq_right fun hv ↦ hu (Subtype.ext hv))
        (fun hm ↦ absurd (Finset.mem_univ u₀) hm), ite_eq_left rfl]
    · rw [dite_eq_right h]
      exact Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun hv ↦ h (by have hu := u.2; omega)
  · by_cases h : (t.1 + 1).natAbs < k
    · rw [dite_eq_left h]
      let u₀ : SignedState k := ⟨t.1 + 1, h⟩
      rw [Finset.sum_eq_single u₀ (fun u _ hu ↦ ite_eq_right fun hv ↦ hu (Subtype.ext hv))
        (fun hm ↦ absurd (Finset.mem_univ u₀) hm), ite_eq_left rfl]
    · rw [dite_eq_right h]
      exact Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun hv ↦ h (by have hu := u.2; omega)

/-- **Signed reflection symmetry of surviving walk occupancies**: for every `m : ℕ` and
`0 ≤ u < k`, `(1 - p)^u * (P_sgn^m)_{0, +u} = p^u * (P_sgn^m)_{0, -u}`. -/
theorem pow_signedTransientMatrix_zero_reflect (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    ∀ (m u : ℕ) (hu : u < k),
      (1 - (p : ℝ)) ^ u *
          ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨(u : ℤ), by simp [hu]⟩ =
        (p : ℝ) ^ u *
          ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨-(u : ℤ), by simp [hu]⟩
  | 0, 0, hu => by
    simp only [Nat.cast_zero, neg_zero, pow_zero, one_mul]
  | 0, u + 1, hu => by
    rw [pow_zero]
    have hu_pos_lt : ((u + 1 : ℕ) : ℤ).natAbs < k := natAbs_natCast_lt hu
    have hu_neg_lt : (-((u + 1 : ℕ) : ℤ)).natAbs < k := natAbs_neg_natCast_lt hu
    have hne1 : (⟨0, by simp; omega⟩ : SignedState k) ≠
        ⟨((u + 1 : ℕ) : ℤ), hu_pos_lt⟩ := fun h ↦ by
      have := congrArg Subtype.val h
      simp only [Nat.cast_add, Nat.cast_one] at this
      omega
    have hne2 : (⟨0, by simp; omega⟩ : SignedState k) ≠
        ⟨-((u + 1 : ℕ) : ℤ), hu_neg_lt⟩ := fun h ↦ by
      have := congrArg Subtype.val h
      simp only [Nat.cast_add, Nat.cast_one] at this
      omega
    have h1 : (⟨((u + 1 : ℕ) : ℤ), by push_cast; omega⟩ : SignedState k) =
        ⟨((u + 1 : ℕ) : ℤ), hu_pos_lt⟩ := Subtype.ext rfl
    have h2 : (⟨-((u + 1 : ℕ) : ℤ), by push_cast; omega⟩ : SignedState k) =
        ⟨-((u + 1 : ℕ) : ℤ), hu_neg_lt⟩ := Subtype.ext rfl
    rw [h1, h2, Matrix.one_apply_ne hne1, Matrix.one_apply_ne hne2, mul_zero, mul_zero]
  | m + 1, 0, hu => by
    simp only [Nat.cast_zero, neg_zero, pow_zero, one_mul]
  | m + 1, u + 1, hu => by
    have hih_prev := pow_signedTransientMatrix_zero_reflect p hk m u (by omega)
    rw [pow_signedTransientMatrix_succ_apply, pow_signedTransientMatrix_succ_apply]
    have hu_lt : u < k := by omega
    have hu_pos_lt : ((u + 1 : ℕ) : ℤ).natAbs < k := natAbs_natCast_lt hu
    have hu_neg_lt : (-((u + 1 : ℕ) : ℤ)).natAbs < k := natAbs_neg_natCast_lt hu
    have h1_lt : (((u + 1 : ℕ) : ℤ) - 1).natAbs < k :=
      natAbs_natCast_sub_lt (Nat.le_add_left 1 u) (by omega)
    have h2_lt : (-((u + 1 : ℕ) : ℤ) + 1).natAbs < k :=
      natAbs_neg_natCast_add_lt (Nat.le_add_left 1 u) (by omega)
    have h1_eq : (⟨(((u + 1 : ℕ) : ℤ) - 1), h1_lt⟩ : SignedState k) =
        ⟨(u : ℤ), natAbs_natCast_lt hu_lt⟩ := Subtype.ext (by push_cast; ring)
    have h2_eq : (⟨(-((u + 1 : ℕ) : ℤ) + 1), h2_lt⟩ : SignedState k) =
        ⟨-(u : ℤ), natAbs_neg_natCast_lt hu_lt⟩ := Subtype.ext (by push_cast; ring)
    have hp_eq : (⟨((u + 1 : ℕ) : ℤ), by push_cast; omega⟩ : SignedState k) =
        ⟨((u + 1 : ℕ) : ℤ), hu_pos_lt⟩ := Subtype.ext rfl
    have hn_eq : (⟨-((u + 1 : ℕ) : ℤ), by push_cast; omega⟩ : SignedState k) =
        ⟨-((u + 1 : ℕ) : ℤ), hu_neg_lt⟩ := Subtype.ext rfl
    rw [hp_eq, hn_eq, dite_eq_left h1_lt, dite_eq_left h2_lt, h1_eq, h2_eq]
    by_cases hup : u + 2 < k
    · have h3_lt : (((u + 1 : ℕ) : ℤ) + 1).natAbs < k := natAbs_natCast_add_lt (by omega)
      have h4_lt : (-((u + 1 : ℕ) : ℤ) - 1).natAbs < k := natAbs_neg_natCast_sub_lt (by omega)
      have h3_eq : (⟨(((u + 1 : ℕ) : ℤ) + 1), h3_lt⟩ : SignedState k) =
          ⟨((u + 2 : ℕ) : ℤ), natAbs_natCast_lt hup⟩ := Subtype.ext (by push_cast; ring)
      have h4_eq : (⟨(-((u + 1 : ℕ) : ℤ) - 1), h4_lt⟩ : SignedState k) =
          ⟨-((u + 2 : ℕ) : ℤ), natAbs_neg_natCast_lt hup⟩ := Subtype.ext (by push_cast; ring)
      have hih_next := pow_signedTransientMatrix_zero_reflect p hk m (u + 2) hup
      rw [dite_eq_left h3_lt, dite_eq_left h4_lt, h3_eq, h4_eq]
      have hA : (1 - (p : ℝ)) ^ (u + 1) *
          (((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
            ⟨(u : ℤ), natAbs_natCast_lt hu_lt⟩ * (p : ℝ)) =
          (p : ℝ) ^ (u + 1) *
            (((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
              ⟨-(u : ℤ), natAbs_neg_natCast_lt hu_lt⟩ * (1 - (p : ℝ))) := by
        calc (1 - (p : ℝ)) ^ (u + 1) *
                (((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
                  ⟨(u : ℤ), natAbs_natCast_lt hu_lt⟩ * (p : ℝ))
            = (p : ℝ) * (1 - (p : ℝ)) * ((1 - (p : ℝ)) ^ u *
                ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
                  ⟨(u : ℤ), natAbs_natCast_lt hu_lt⟩) := by ring
          _ = (p : ℝ) * (1 - (p : ℝ)) * ((p : ℝ) ^ u *
                ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
                  ⟨-(u : ℤ), natAbs_neg_natCast_lt hu_lt⟩) := by rw [hih_prev]
          _ = (p : ℝ) ^ (u + 1) *
                (((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
                  ⟨-(u : ℤ), natAbs_neg_natCast_lt hu_lt⟩ * (1 - (p : ℝ))) := by ring
      have hB : (1 - (p : ℝ)) ^ (u + 1) *
          (((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
            ⟨((u + 2 : ℕ) : ℤ), natAbs_natCast_lt hup⟩ * (1 - (p : ℝ))) =
          (p : ℝ) ^ (u + 1) *
            (((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
              ⟨-((u + 2 : ℕ) : ℤ), natAbs_neg_natCast_lt hup⟩ * (p : ℝ)) := by
        calc (1 - (p : ℝ)) ^ (u + 1) *
                (((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
                  ⟨((u + 2 : ℕ) : ℤ), natAbs_natCast_lt hup⟩ * (1 - (p : ℝ)))
            = (1 - (p : ℝ)) ^ (u + 2) *
                ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
                  ⟨((u + 2 : ℕ) : ℤ), natAbs_natCast_lt hup⟩ := by ring
          _ = (p : ℝ) ^ (u + 2) *
                ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
                  ⟨-((u + 2 : ℕ) : ℤ), natAbs_neg_natCast_lt hup⟩ := hih_next
          _ = (p : ℝ) ^ (u + 1) *
                (((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
                  ⟨-((u + 2 : ℕ) : ℤ), natAbs_neg_natCast_lt hup⟩ * (p : ℝ)) := by ring
      linarith
    · have h3_not : ¬ (((u + 1 : ℕ) : ℤ) + 1).natAbs < k := by
        rw [show ((u + 1 : ℕ) : ℤ) + 1 = ((u + 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        exact hup
      have h4_not : ¬ (-((u + 1 : ℕ) : ℤ) - 1).natAbs < k := by
        rw [show -((u + 1 : ℕ) : ℤ) - 1 = -((u + 2 : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_neg, Int.natAbs_natCast]
        exact hup
      rw [dite_eq_right h3_not, dite_eq_right h4_not, add_zero, zero_add]
      calc (1 - (p : ℝ)) ^ (u + 1) *
              (((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
                ⟨(u : ℤ), natAbs_natCast_lt hu_lt⟩ * (p : ℝ))
          = (p : ℝ) * (1 - (p : ℝ)) * ((1 - (p : ℝ)) ^ u *
              ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
                ⟨(u : ℤ), natAbs_natCast_lt hu_lt⟩) := by ring
        _ = (p : ℝ) * (1 - (p : ℝ)) * ((p : ℝ) ^ u *
              ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
                ⟨-(u : ℤ), natAbs_neg_natCast_lt hu_lt⟩) := by rw [hih_prev]
        _ = (p : ℝ) ^ (u + 1) *
              (((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
                ⟨-(u : ℤ), natAbs_neg_natCast_lt hu_lt⟩ * (1 - (p : ℝ))) := by ring

/-- **Parity vanishing of signed occupancy probabilities**: starting at `0`,
`((signedTransientMatrix p k) ^ m) 0 t = 0` whenever `t.1.natAbs % 2 ≠ m % 2`. -/
theorem pow_signedTransientMatrix_zero_parity_zero (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) :
    ∀ (m : ℕ) (t : SignedState k), t.1.natAbs % 2 ≠ m % 2 →
      ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ t = 0
  | 0, t, hpar => by
    rw [pow_zero, Matrix.one_apply_ne]
    intro h
    have hv := congrArg Subtype.val h
    simp only at hv
    rw [← hv] at hpar
    exact hpar rfl
  | m + 1, t, hpar => by
    rw [pow_signedTransientMatrix_succ_apply]
    have h1 : (if h : (t.1 - 1).natAbs < k then
        ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨t.1 - 1, h⟩ * (p : ℝ) else 0) =
        0 := by
      split_ifs with h
      · rw [pow_signedTransientMatrix_zero_parity_zero p hk m ⟨t.1 - 1, h⟩ (by dsimp; omega),
          zero_mul]
      · rfl
    have h2 : (if h : (t.1 + 1).natAbs < k then
        ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨t.1 + 1, h⟩ * (1 - (p : ℝ))
      else 0) = 0 := by
      split_ifs with h
      · rw [pow_signedTransientMatrix_zero_parity_zero p hk m ⟨t.1 + 1, h⟩ (by dsimp; omega),
          zero_mul]
      · rfl
    rw [h1, h2, add_zero]

private noncomputable def foldedOcc (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) (m u : ℕ)
    (hu : u < k) : ℝ :=
  if u = 0 then ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨0, by simp; omega⟩
  else ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨(u : ℤ), natAbs_natCast_lt hu⟩ +
    ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨-(u : ℤ), natAbs_neg_natCast_lt hu⟩

private lemma foldedOcc_pos_neg_eq (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) (m u : ℕ)
    (hu0 : 0 < u) (hu : u < k) :
    ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨(u : ℤ), natAbs_natCast_lt hu⟩ =
        (p : ℝ) ^ u * foldedOcc p hk m u hu / symWeight p u ∧
      ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
          ⟨-(u : ℤ), natAbs_neg_natCast_lt hu⟩ =
        (1 - (p : ℝ)) ^ u * foldedOcc p hk m u hu / symWeight p u := by
  have href := pow_signedTransientMatrix_zero_reflect p hk m u hu
  have hw_ne : symWeight p u ≠ 0 := (symWeight_pos p u).ne'
  dsimp only [foldedOcc]
  rw [ite_eq_right (by omega)]
  constructor
  · exact (eq_div_iff hw_ne).mpr (by rw [symWeight]; linarith)
  · exact (eq_div_iff hw_ne).mpr (by rw [symWeight]; linarith)

private lemma pow_signedTransientMatrix_two_step (p : unitInterval) {k : ℕ} (hk : 1 ≤ k)
    (m : ℕ) (t : SignedState k) :
    ((signedTransientMatrix p k) ^ (m + 2)) ⟨0, by simp; omega⟩ t =
      (if h : (t.1 - 2).natAbs < k ∧ (t.1 - 1).natAbs < k then
        ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨t.1 - 2, h.1⟩ * (p : ℝ) ^ 2
      else 0) +
      ((if (t.1 - 1).natAbs < k then (p : ℝ) * (1 - (p : ℝ)) else 0) +
       (if (t.1 + 1).natAbs < k then (p : ℝ) * (1 - (p : ℝ)) else 0)) *
        ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ t +
      (if h : (t.1 + 2).natAbs < k ∧ (t.1 + 1).natAbs < k then
        ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨t.1 + 2, h.1⟩ * (1 - (p : ℝ)) ^ 2
      else 0) := by
  rw [show m + 2 = (m + 1) + 1 from rfl, pow_signedTransientMatrix_succ_apply]
  have hleft : (if h : (t.1 - 1).natAbs < k then
      ((signedTransientMatrix p k) ^ (m + 1)) ⟨0, by simp; omega⟩ ⟨t.1 - 1, h⟩ * (p : ℝ)
      else 0) =
      (if h : (t.1 - 2).natAbs < k ∧ (t.1 - 1).natAbs < k then
        ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨t.1 - 2, h.1⟩ * (p : ℝ) ^ 2
      else 0) +
      (if (t.1 - 1).natAbs < k then (p : ℝ) * (1 - (p : ℝ)) else 0) *
        ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ t := by
    by_cases h1 : (t.1 - 1).natAbs < k
    · rw [dite_eq_left h1, ite_eq_left h1, pow_signedTransientMatrix_succ_apply]
      have hmid_lt : (t.1 - 1 + 1).natAbs < k := by simpa [sub_add_cancel] using t.2
      have hmid_eq : (⟨t.1 - 1 + 1, hmid_lt⟩ : SignedState k) = t := Subtype.ext (by ring)
      rw [dite_eq_left hmid_lt, hmid_eq]
      by_cases h2 : (t.1 - 2).natAbs < k
      · have h2' : (t.1 - 1 - 1).natAbs < k := by
          simpa only [show t.1 - 1 - 1 = t.1 - 2 by ring] using h2
        have h2_eq : (⟨t.1 - 1 - 1, h2'⟩ : SignedState k) = ⟨t.1 - 2, h2⟩ :=
          Subtype.ext (by ring)
        rw [dite_eq_left h2', h2_eq, dite_eq_left ⟨h2, h1⟩]
        ring
      · have h2' : ¬ (t.1 - 1 - 1).natAbs < k := by
          simpa only [show t.1 - 1 - 1 = t.1 - 2 by ring] using h2
        rw [dite_eq_right h2', dite_eq_right (fun h ↦ h2 h.1)]
        ring
    · rw [dite_eq_right h1, ite_eq_right h1, dite_eq_right (fun h ↦ h1 h.2)]
      ring
  have hright : (if h : (t.1 + 1).natAbs < k then
      ((signedTransientMatrix p k) ^ (m + 1)) ⟨0, by simp; omega⟩ ⟨t.1 + 1, h⟩ * (1 - (p : ℝ))
      else 0) =
      (if (t.1 + 1).natAbs < k then (p : ℝ) * (1 - (p : ℝ)) else 0) *
        ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ t +
      (if h : (t.1 + 2).natAbs < k ∧ (t.1 + 1).natAbs < k then
        ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨t.1 + 2, h.1⟩ * (1 - (p : ℝ)) ^ 2
      else 0) := by
    by_cases h1 : (t.1 + 1).natAbs < k
    · rw [dite_eq_left h1, ite_eq_left h1, pow_signedTransientMatrix_succ_apply]
      have hmid_lt : (t.1 + 1 - 1).natAbs < k := by simpa [add_sub_cancel_right] using t.2
      have hmid_eq : (⟨t.1 + 1 - 1, hmid_lt⟩ : SignedState k) = t := Subtype.ext (by ring)
      rw [dite_eq_left hmid_lt, hmid_eq]
      by_cases h2 : (t.1 + 2).natAbs < k
      · have h2' : (t.1 + 1 + 1).natAbs < k := by
          simpa only [show t.1 + 1 + 1 = t.1 + 2 by ring] using h2
        have h2_eq : (⟨t.1 + 1 + 1, h2'⟩ : SignedState k) = ⟨t.1 + 2, h2⟩ :=
          Subtype.ext (by ring)
        rw [dite_eq_left h2', h2_eq, dite_eq_left ⟨h2, h1⟩]
        ring
      · have h2' : ¬ (t.1 + 1 + 1).natAbs < k := by
          simpa only [show t.1 + 1 + 1 = t.1 + 2 by ring] using h2
        rw [dite_eq_right h2', dite_eq_right (fun h ↦ h2 h.1)]
        ring
    · rw [dite_eq_right h1, ite_eq_right h1, dite_eq_right (fun h ↦ h1 h.2)]
      ring
  linarith

private lemma foldedOcc_two_step_pos (p : unitInterval) {k : ℕ} (hk : 1 ≤ k) (m u : ℕ)
    (hu2 : 2 ≤ u) (hu1 : u + 1 < k) :
    foldedOcc p hk (m + 2) u (by omega) =
      ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
          ⟨(u : ℤ) - 2, natAbs_natCast_sub_lt hu2 (by omega)⟩ * (p : ℝ) ^ 2 +
        ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
          ⟨-(u : ℤ) + 2, natAbs_neg_natCast_add_lt hu2 (by omega)⟩ * (1 - (p : ℝ)) ^ 2 +
        (2 * (p : ℝ) * (1 - (p : ℝ))) * foldedOcc p hk m u (by omega) +
        ((if h : u + 2 < k then
          ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
            ⟨((u + 2 : ℕ) : ℤ), natAbs_natCast_lt h⟩ * (1 - (p : ℝ)) ^ 2
        else 0) +
        (if h : u + 2 < k then
          ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
            ⟨-((u + 2 : ℕ) : ℤ), natAbs_neg_natCast_lt h⟩ * (p : ℝ) ^ 2
        else 0)) := by
  have hu : u < k := by omega
  dsimp only [foldedOcc]
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    pow_signedTransientMatrix_two_step p hk m ⟨(u : ℤ), natAbs_natCast_lt hu⟩,
    pow_signedTransientMatrix_two_step p hk m ⟨-(u : ℤ), natAbs_neg_natCast_lt hu⟩]
  have hm1p : ((u : ℤ) - 1).natAbs < k :=
    natAbs_natCast_sub_lt (Nat.le_trans one_le_two hu2) (by omega)
  have hp1p : ((u : ℤ) + 1).natAbs < k := natAbs_natCast_add_lt hu1
  have hm1n : (-(u : ℤ) - 1).natAbs < k := natAbs_neg_natCast_sub_lt hu1
  have hp1n : (-(u : ℤ) + 1).natAbs < k :=
    natAbs_neg_natCast_add_lt (Nat.le_trans one_le_two hu2) (by omega)
  have hm2p : ((u : ℤ) - 2).natAbs < k := natAbs_natCast_sub_lt hu2 (by omega)
  have hp2n : (-(u : ℤ) + 2).natAbs < k := natAbs_neg_natCast_add_lt hu2 (by omega)
  have he_m2p : (⟨(u : ℤ) - 2, hm2p⟩ : SignedState k) =
      ⟨(u : ℤ) - 2, natAbs_natCast_sub_lt hu2 (by omega)⟩ := rfl
  have he_p2n : (⟨-(u : ℤ) + 2, hp2n⟩ : SignedState k) =
      ⟨-(u : ℤ) + 2, natAbs_neg_natCast_add_lt hu2 (by omega)⟩ := rfl
  rw [ite_eq_left hm1p, ite_eq_left hp1p, ite_eq_left hm1n, ite_eq_left hp1n,
    dite_eq_left (show ((u : ℤ) - 2).natAbs < k ∧ ((u : ℤ) - 1).natAbs < k from ⟨hm2p, hm1p⟩),
    dite_eq_left (show (-(u : ℤ) + 2).natAbs < k ∧ (-(u : ℤ) + 1).natAbs < k from ⟨hp2n, hp1n⟩),
    he_m2p, he_p2n]
  by_cases hup2 : u + 2 < k
  · have hp2p : ((u : ℤ) + 2).natAbs < k := natAbs_natCast_add_lt hup2
    have hm2n : (-(u : ℤ) - 2).natAbs < k := natAbs_neg_natCast_sub_lt hup2
    have he1 : (⟨(u : ℤ) + 2, hp2p⟩ : SignedState k) =
        ⟨((u + 2 : ℕ) : ℤ), natAbs_natCast_lt hup2⟩ := Subtype.ext (by push_cast; ring)
    have he2 : (⟨-(u : ℤ) - 2, hm2n⟩ : SignedState k) =
        ⟨-((u + 2 : ℕ) : ℤ), natAbs_neg_natCast_lt hup2⟩ := Subtype.ext (by push_cast; ring)
    rw [dite_eq_left (show ((u : ℤ) + 2).natAbs < k ∧ ((u : ℤ) + 1).natAbs < k from ⟨hp2p, hp1p⟩),
      dite_eq_left (show (-(u : ℤ) - 2).natAbs < k ∧ (-(u : ℤ) - 1).natAbs < k from ⟨hm2n, hm1n⟩),
      dite_eq_left hup2, dite_eq_left hup2, he1, he2]
    ring
  · have hp2p : ¬ ((u : ℤ) + 2).natAbs < k := by
      rw [show (u : ℤ) + 2 = ((u + 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      exact hup2
    have hm2n : ¬ (-(u : ℤ) - 2).natAbs < k := by
      rw [show -(u : ℤ) - 2 = -((u + 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_neg,
        Int.natAbs_natCast]
      exact hup2
    rw [dite_eq_right (fun h ↦ hp2p h.1), dite_eq_right (fun h ↦ hm2n h.1),
      dite_eq_right hup2, dite_eq_right hup2]
    ring

private lemma foldedOcc_two_step_one (p : unitInterval) {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    foldedOcc p (Nat.le_trans (by decide) hk) (m + 2) 1 (Nat.lt_of_lt_of_le (by decide) hk) =
      (3 * (p : ℝ) * (1 - (p : ℝ))) *
          foldedOcc p (Nat.le_trans (by decide) hk) m 1 (Nat.lt_of_lt_of_le (by decide) hk) +
        ((if h : 3 < k then
          ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨(3 : ℤ), natAbs_natCast_lt h⟩ *
            (1 - (p : ℝ)) ^ 2
        else 0) +
        (if h : 3 < k then
          ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩
            ⟨(-3 : ℤ), natAbs_neg_natCast_lt h⟩ * (p : ℝ) ^ 2
        else 0)) := by
  dsimp only [foldedOcc]
  rw [ite_eq_right one_ne_zero]
  have h1p : ((1 : ℕ) : ℤ).natAbs < k := natAbs_natCast_lt (Nat.lt_of_lt_of_le (by decide) hk)
  have h1n : (-((1 : ℕ) : ℤ)).natAbs < k :=
    natAbs_neg_natCast_lt (Nat.lt_of_lt_of_le (by decide) hk)
  rw [pow_signedTransientMatrix_two_step p (Nat.le_trans (by decide) hk) m
      ⟨((1 : ℕ) : ℤ), natAbs_natCast_lt (Nat.lt_of_lt_of_le (by decide) hk)⟩,
    pow_signedTransientMatrix_two_step p (Nat.le_trans (by decide) hk) m
      ⟨-((1 : ℕ) : ℤ), natAbs_neg_natCast_lt (Nat.lt_of_lt_of_le (by decide) hk)⟩]
  simp only [Nat.cast_one, one_ne_zero, ↓reduceIte]
  have hm1p : ((1 : ℤ) - 1).natAbs < k := by
    rw [show (1 : ℤ) - 1 = (0 : ℕ) by rfl, Int.natAbs_natCast]; omega
  have hp1p : ((1 : ℤ) + 1).natAbs < k := by
    rw [show (1 : ℤ) + 1 = (2 : ℕ) by rfl, Int.natAbs_natCast]; exact hk
  have hm1n : ((-1 : ℤ) - 1).natAbs < k := by
    rw [show (-1 : ℤ) - 1 = -(2 : ℕ) by rfl, Int.natAbs_neg, Int.natAbs_natCast]; exact hk
  have hp1n : ((-1 : ℤ) + 1).natAbs < k := by
    rw [show (-1 : ℤ) + 1 = (0 : ℕ) by rfl, Int.natAbs_natCast]; omega
  have hm2p : ((1 : ℤ) - 2).natAbs < k := by
    rw [show (1 : ℤ) - 2 = -(1 : ℕ) by ring, Int.natAbs_neg, Int.natAbs_natCast]
    exact Nat.lt_of_lt_of_le (by decide) hk
  have hp2n : ((-1 : ℤ) + 2).natAbs < k := by
    rw [show (-1 : ℤ) + 2 = (1 : ℕ) by ring, Int.natAbs_natCast]
    exact Nat.lt_of_lt_of_le (by decide) hk
  rw [ite_eq_left hm1p, ite_eq_left hp1p, ite_eq_left hm1n, ite_eq_left hp1n,
    dite_eq_left (show ((1 : ℤ) - 2).natAbs < k ∧ ((1 : ℤ) - 1).natAbs < k from ⟨hm2p, hm1p⟩),
    dite_eq_left (show ((-1 : ℤ) + 2).natAbs < k ∧ ((-1 : ℤ) + 1).natAbs < k from ⟨hp2n, hp1n⟩)]
  have heq_m1 : (⟨(1 : ℤ) - 2, hm2p⟩ : SignedState k) = ⟨(-1 : ℤ), h1n⟩ :=
    Subtype.ext (by ring)
  have heq_p1 : (⟨(-1 : ℤ) + 2, hp2n⟩ : SignedState k) = ⟨(1 : ℤ), h1p⟩ :=
    Subtype.ext (by ring)
  rw [heq_m1, heq_p1]
  have href := pow_signedTransientMatrix_zero_reflect p (k := k) (Nat.le_trans (by decide) hk) m 1
    (Nat.lt_of_lt_of_le (by decide) hk)
  simp only [pow_one, Nat.cast_one] at href
  have hself :
      ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨(-1 : ℤ), h1n⟩ * (p : ℝ) ^ 2 +
        ((p : ℝ) * (1 - (p : ℝ)) + (p : ℝ) * (1 - (p : ℝ))) *
          ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨(1 : ℤ), h1p⟩ +
        (((p : ℝ) * (1 - (p : ℝ)) + (p : ℝ) * (1 - (p : ℝ))) *
          ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨(-1 : ℤ), h1n⟩ +
        ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨(1 : ℤ), h1p⟩ *
          (1 - (p : ℝ)) ^ 2) =
      3 * (p : ℝ) * (1 - (p : ℝ)) *
        (((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨(1 : ℤ), h1p⟩ +
          ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨(-1 : ℤ), h1n⟩) := by
    have hp1 : ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨(1 : ℤ), h1p⟩ *
        (1 - (p : ℝ)) =
        (p : ℝ) * ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨(-1 : ℤ), h1n⟩ := by
      linarith
    nlinarith [hp1]
  by_cases h3 : 3 < k
  · have h3_lt : ((1 : ℤ) + 2).natAbs < k := by
      rw [show (1 : ℤ) + 2 = (3 : ℕ) by rfl, Int.natAbs_natCast]; exact h3
    have hm3_lt : ((-1 : ℤ) - 2).natAbs < k := by
      rw [show (-1 : ℤ) - 2 = -(3 : ℕ) by rfl, Int.natAbs_neg, Int.natAbs_natCast]; exact h3
    have heq_3 : (⟨(1 : ℤ) + 2, h3_lt⟩ : SignedState k) = ⟨(3 : ℤ), natAbs_natCast_lt h3⟩ :=
      Subtype.ext (by ring)
    have heq_m3 : (⟨(-1 : ℤ) - 2, hm3_lt⟩ : SignedState k) =
        ⟨(-3 : ℤ), natAbs_neg_natCast_lt h3⟩ := Subtype.ext (by ring)
    rw [dite_eq_left (show ((1 : ℤ) + 2).natAbs < k ∧ ((1 : ℤ) + 1).natAbs < k from ⟨h3_lt, hp1p⟩),
      dite_eq_left (show ((-1 : ℤ) - 2).natAbs < k ∧ ((-1 : ℤ) - 1).natAbs < k from ⟨hm3_lt, hm1n⟩),
      dite_eq_left h3, dite_eq_left h3, heq_3, heq_m3]
    linarith
  · have h3_not : ¬ ((1 : ℤ) + 2).natAbs < k := by
      rw [show (1 : ℤ) + 2 = (3 : ℕ) by rfl, Int.natAbs_natCast]; exact h3
    have hm3_not : ¬ ((-1 : ℤ) - 2).natAbs < k := by
      rw [show (-1 : ℤ) - 2 = -(3 : ℕ) by rfl, Int.natAbs_neg, Int.natAbs_natCast]; exact h3
    rw [dite_eq_right (fun h ↦ h3_not h.1), dite_eq_right (fun h ↦ hm3_not h.1),
      dite_eq_right h3, dite_eq_right h3]
    linarith

private lemma foldedOcc_two_step_zero (p : unitInterval) {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    foldedOcc p (Nat.le_trans one_le_two hk) (m + 2) 0 (Nat.zero_lt_of_lt hk) =
      (2 * (p : ℝ) * (1 - (p : ℝ))) *
          foldedOcc p (Nat.le_trans one_le_two hk) m 0 (Nat.zero_lt_of_lt hk) +
        (if h : 2 < k then
          (((p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 + (1 - (p : ℝ)) ^ 2 * (p : ℝ) ^ 2) /
            symWeight p 2) * foldedOcc p (Nat.le_trans one_le_two hk) m 2 h
        else 0) := by
  change ((signedTransientMatrix p k) ^ (m + 2)) ⟨0, by simp; omega⟩ ⟨0, by simp; omega⟩ =
    (2 * (p : ℝ) * (1 - (p : ℝ))) *
        ((signedTransientMatrix p k) ^ m) ⟨0, by simp; omega⟩ ⟨0, by simp; omega⟩ +
      (if h : 2 < k then
        (((p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 + (1 - (p : ℝ)) ^ 2 * (p : ℝ) ^ 2) /
          symWeight p 2) * foldedOcc p (Nat.le_trans one_le_two hk) m 2 h
      else 0)
  rw [pow_signedTransientMatrix_two_step p (Nat.le_trans one_le_two hk)]
  simp only [zero_sub, zero_add]
  have h1 : (1 : ℤ).natAbs < k := natAbs_natCast_lt (Nat.lt_of_lt_of_le one_lt_two hk)
  have hm1 : (-1 : ℤ).natAbs < k := natAbs_neg_natCast_lt (Nat.lt_of_lt_of_le one_lt_two hk)
  rw [ite_eq_left hm1, ite_eq_left h1]
  by_cases h2 : 2 < k
  · have h2' : (2 : ℤ).natAbs < k := natAbs_natCast_lt h2
    have hm2 : (-2 : ℤ).natAbs < k := natAbs_neg_natCast_lt h2
    rw [dite_eq_left ⟨hm2, hm1⟩, dite_eq_left ⟨h2', h1⟩, dite_eq_left h2]
    obtain ⟨hpos, hneg⟩ := foldedOcc_pos_neg_eq p (k := k) (Nat.le_trans one_le_two hk) m 2
      (by omega) h2
    have hw_ne : symWeight p 2 ≠ 0 := (symWeight_pos p 2).ne'
    have he1 : (⟨-2, hm2⟩ : SignedState k) = ⟨-((2 : ℕ) : ℤ), natAbs_neg_natCast_lt h2⟩ := rfl
    have he2 : (⟨2, h2'⟩ : SignedState k) = ⟨((2 : ℕ) : ℤ), natAbs_natCast_lt h2⟩ := rfl
    rw [he1, he2, hpos, hneg]
    field_simp [hw_ne]; simp only [symWeight]; ring
  · have h2_not : ¬ (2 : ℤ).natAbs < k := by
      rw [show (2 : ℤ) = (2 : ℕ) by rfl, Int.natAbs_natCast]; exact h2
    have hm2_not : ¬ (-2 : ℤ).natAbs < k := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, Int.natAbs_neg, Int.natAbs_natCast]; exact h2
    rw [dite_eq_right (fun h ↦ hm2_not h.1), dite_eq_right (fun h ↦ h2_not h.1), dite_eq_right h2]
    ring

private lemma foldedOcc_two_step_up_next (p : unitInterval) {off r : ℕ}
    (m : ℕ) {j : Fin r} (htop : j.1 + 1 < r)
    (hp2 : ((2 * j.1 + off + 2 : ℕ) : ℤ).natAbs < 2 * r + off)
    (hm2 : (-((2 * j.1 + off + 2 : ℕ) : ℤ)).natAbs < 2 * r + off) :
    ((signedTransientMatrix p (2 * r + off)) ^ (2 * m + off)) ⟨0, by simp; omega⟩
        ⟨((2 * j.1 + off + 2 : ℕ) : ℤ), hp2⟩ * (1 - (p : ℝ)) ^ 2 +
      ((signedTransientMatrix p (2 * r + off)) ^ (2 * m + off)) ⟨0, by simp; omega⟩
        ⟨-((2 * j.1 + off + 2 : ℕ) : ℤ), hm2⟩ * (p : ℝ) ^ 2 =
      foldedOcc p (k := 2 * r + off) (by omega) (2 * m + off) (2 * (j.1 + 1) + off) (by omega) *
        paritySkeletonSubmatrix p off r ⟨j.1 + 1, htop⟩ j := by
  have heq_idx : 2 * j.1 + off + 2 = 2 * (j.1 + 1) + off := by omega
  have hlt : 2 * (j.1 + 1) + off < 2 * r + off := by omega
  have h1_eq : (⟨((2 * j.1 + off + 2 : ℕ) : ℤ), hp2⟩ : SignedState (2 * r + off)) =
      ⟨((2 * (j.1 + 1) + off : ℕ) : ℤ), natAbs_natCast_lt hlt⟩ := Subtype.ext (by simp [heq_idx])
  have h2_eq : (⟨-((2 * j.1 + off + 2 : ℕ) : ℤ), hm2⟩ : SignedState (2 * r + off)) =
      ⟨-((2 * (j.1 + 1) + off : ℕ) : ℤ), natAbs_neg_natCast_lt hlt⟩ :=
    Subtype.ext (by simp [heq_idx])
  rw [h1_eq, h2_eq]
  obtain ⟨hpos, hneg⟩ := foldedOcc_pos_neg_eq p (k := 2 * r + off) (by omega) (2 * m + off)
    (2 * (j.1 + 1) + off) (by omega) hlt
  have hw_ne : symWeight p (2 * (j.1 + 1) + off) ≠ 0 := (symWeight_pos p _).ne'
  have hsub : paritySkeletonSubmatrix p off r ⟨j.1 + 1, htop⟩ j =
      ((p : ℝ) ^ (2 * (j.1 + 1) + off) * (1 - (p : ℝ)) ^ 2 +
        (1 - (p : ℝ)) ^ (2 * (j.1 + 1) + off) * (p : ℝ) ^ 2) /
        symWeight p (2 * (j.1 + 1) + off) := by
    dsimp only [paritySkeletonSubmatrix, symWeight]
    rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl]
  rw [hpos, hneg, hsub]; field_simp [hw_ne]

private lemma foldedOcc_two_step_from_prev (p : unitInterval) {off r : ℕ}
    (hoff : off = 0 ∨ off = 1) (hr : 0 < r) (m : ℕ) {j : Fin r} (hj0 : 0 < j.1)
    (h1 : (((2 * j.1 + off : ℕ) : ℤ) - 2).natAbs < 2 * r + off)
    (h2 : (-((2 * j.1 + off : ℕ) : ℤ) + 2).natAbs < 2 * r + off) :
    ((signedTransientMatrix p (2 * r + off)) ^ (2 * m + off)) ⟨0, by simp; omega⟩
        ⟨((2 * j.1 + off : ℕ) : ℤ) - 2, h1⟩ * (p : ℝ) ^ 2 +
      ((signedTransientMatrix p (2 * r + off)) ^ (2 * m + off)) ⟨0, by simp; omega⟩
        ⟨-((2 * j.1 + off : ℕ) : ℤ) + 2, h2⟩ * (1 - (p : ℝ)) ^ 2 =
      foldedOcc p (k := 2 * r + off) (by omega) (2 * m + off) (2 * (j.1 - 1) + off) (by omega) *
        paritySkeletonSubmatrix p off r ⟨j.1 - 1, by omega⟩ j := by
  have heq1 : (⟨((2 * j.1 + off : ℕ) : ℤ) - 2, h1⟩ : SignedState (2 * r + off)) =
      ⟨((2 * (j.1 - 1) + off : ℕ) : ℤ), natAbs_natCast_lt (by omega)⟩ :=
    Subtype.ext (by simp; omega)
  have heq2 : (⟨-((2 * j.1 + off : ℕ) : ℤ) + 2, h2⟩ : SignedState (2 * r + off)) =
      ⟨-((2 * (j.1 - 1) + off : ℕ) : ℤ), natAbs_neg_natCast_lt (by omega)⟩ :=
    Subtype.ext (by simp; omega)
  rw [heq1, heq2]
  by_cases hprev0 : j.1 - 1 = 0 ∧ off = 0
  · obtain ⟨hj1, rfl⟩ := hprev0
    have hsub : paritySkeletonSubmatrix p 0 r ⟨j.1 - 1, by omega⟩ j = symWeight p 2 := by
      dsimp only [paritySkeletonSubmatrix, symWeight]
      rw [ite_eq_left hj1, ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [hsub]; dsimp only [foldedOcc]; rw [ite_eq_left (by omega)]
    have he0 : (⟨((2 * (j.1 - 1) + 0 : ℕ) : ℤ), natAbs_natCast_lt (by omega)⟩ :
        SignedState (2 * r + 0)) = ⟨0, by simp; omega⟩ := Subtype.ext (by simp [hj1])
    have he0' : (⟨-((2 * (j.1 - 1) + 0 : ℕ) : ℤ), natAbs_neg_natCast_lt (by omega)⟩ :
        SignedState (2 * r + 0)) = ⟨0, by simp; omega⟩ := Subtype.ext (by simp [hj1])
    rw [he0, he0']; simp only [symWeight]; ring
  · obtain ⟨hpos, hneg⟩ := foldedOcc_pos_neg_eq p (k := 2 * r + off) (by omega) (2 * m + off)
      (2 * (j.1 - 1) + off) (by omega) (by omega)
    have hw_ne : symWeight p (2 * (j.1 - 1) + off) ≠ 0 := (symWeight_pos p _).ne'
    have hsub : paritySkeletonSubmatrix p off r ⟨j.1 - 1, by omega⟩ j =
        symWeight p (2 * j.1 + off) / symWeight p (2 * (j.1 - 1) + off) := by
      dsimp only [paritySkeletonSubmatrix, symWeight]
      by_cases hj1 : j.1 = 1
      · have hoff1 : off = 1 := by omega
        subst hoff1
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hj1,
          show 2 * (j.1 - 1) + 1 = 1 by omega, show 2 * j.1 + 1 = 3 by omega]
        simp only [pow_one]; ring
      · have hp1 : j.1 = j.1 - 1 + 1 := by omega
        rw [ite_eq_right (by omega), ite_eq_left hp1, ← hp1]
    rw [hpos, hneg, hsub, symWeight, show 2 * j.1 + off = (2 * (j.1 - 1) + off) + 2 by omega]
    field_simp [hw_ne]; simp only [symWeight]; ring

private lemma foldedOcc_skel_eq_pow (p : unitInterval) {off r : ℕ} (hoff : off = 0 ∨ off = 1)
    (hr : 0 < r) :
    ∀ (n : ℕ) (j : Fin r),
      foldedOcc p (k := 2 * r + off) (by omega) (2 * n + off) (2 * j.1 + off) (by omega) =
        ((paritySkeletonSubmatrix p off r) ^ n) ⟨0, hr⟩ j
  | 0, j => by
    rw [pow_zero]
    by_cases hj : j.1 = 0
    · have hj_eq : j = ⟨0, hr⟩ := Fin.ext hj; subst hj_eq; rw [Matrix.one_apply_eq]
      rcases hoff with rfl | rfl
      · simp [foldedOcc]
      · simp [foldedOcc, pow_one, signedTransientMatrix_apply]
    · rw [Matrix.one_apply_ne (fun h ↦ hj (congrArg Fin.val h).symm)]
      rcases hoff with rfl | rfl
      · dsimp only [foldedOcc]; rw [ite_eq_right (by omega), pow_zero]
        have hjlt : 2 * j.1 + 0 < 2 * r + 0 := by have := j.2; omega
        have hne1 : (⟨0, by simp; omega⟩ : SignedState (2 * r + 0)) ≠
            ⟨((2 * j.1 + 0 : ℕ) : ℤ), natAbs_natCast_lt hjlt⟩ := fun h ↦ by
          have hv : (0 : ℤ) = 2 * (j.1 : ℤ) := by
            simpa only [Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat] using congrArg Subtype.val h
          exact hj (by omega)
        have hne2 : (⟨0, by simp; omega⟩ : SignedState (2 * r + 0)) ≠
            ⟨-((2 * j.1 + 0 : ℕ) : ℤ), natAbs_neg_natCast_lt hjlt⟩ := fun h ↦ by
          have hv : (0 : ℤ) = -(2 * (j.1 : ℤ)) := by
            simpa only [Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat] using congrArg Subtype.val h
          exact hj (by omega)
        rw [Matrix.one_apply_ne hne1, Matrix.one_apply_ne hne2, add_zero]
      · dsimp only [foldedOcc]; rw [ite_eq_right (by omega), pow_one]
        simp only [signedTransientMatrix_apply]
        have h1 : ¬ ((2 * j.1 + 1 : ℕ) : ℤ) = (0 : ℤ) + 1 := fun h ↦ hj (by omega)
        have h4 : ¬ -((2 * j.1 + 1 : ℕ) : ℤ) = (0 : ℤ) - 1 := fun h ↦ hj (by omega)
        rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h4,
          add_zero]
  | n + 1, j => by
    have ih := foldedOcc_skel_eq_pow p hoff hr n
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [show ∀ l : Fin r, ((paritySkeletonSubmatrix p off r) ^ n) ⟨0, hr⟩ l *
        paritySkeletonSubmatrix p off r l j =
      foldedOcc p (k := 2 * r + off) (by omega) (2 * n + off) (2 * l.1 + off) (by omega) *
        paritySkeletonSubmatrix p off r l j from fun l ↦ by rw [ih l]]
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, hr⟩ := Fin.ext hj0; subst hj_eq
      have hpair : ∑ l : Fin r,
          foldedOcc p (k := 2 * r + off) (by omega) (2 * n + off) (2 * l.1 + off) (by omega) *
            paritySkeletonSubmatrix p off r l ⟨0, hr⟩ =
          foldedOcc p (k := 2 * r + off) (by omega) (2 * n + off) off (by omega) *
            paritySkeletonSubmatrix p off r ⟨0, hr⟩ ⟨0, hr⟩ +
          (if h1 : 1 < r then
            foldedOcc p (k := 2 * r + off) (by omega) (2 * n + off) (2 + off) (by omega) *
              paritySkeletonSubmatrix p off r ⟨1, h1⟩ ⟨0, hr⟩
          else 0) := by
        by_cases h1 : 1 < r
        · rw [dite_eq_left h1,
            ← Finset.sum_subset (s₁ := {⟨0, hr⟩, ⟨1, h1⟩}) (Finset.subset_univ _),
            Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          · simp only [Nat.mul_zero, zero_add, Nat.mul_one]
          · intro l _ hl
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            have hl0 : l.1 ≠ 0 := fun h ↦ hl.1 (Fin.ext h)
            have hl1 : l.1 ≠ 1 := fun h ↦ hl.2 (Fin.ext h)
            have hzero : paritySkeletonSubmatrix p off r l ⟨0, hr⟩ = 0 := by
              dsimp only [paritySkeletonSubmatrix]
              rw [ite_eq_right hl0, ite_eq_right (by omega), ite_eq_right hl0.symm,
                ite_eq_right (by omega)]
            rw [hzero, mul_zero]
        · rw [dite_eq_right h1, add_zero, Finset.sum_eq_single ⟨0, hr⟩]
          · simp only [Nat.mul_zero, zero_add]
          · intro l _ hl; exfalso; exact hl (Fin.ext (by omega))
          · exact fun hm ↦ absurd (Finset.mem_univ (⟨0, hr⟩ : Fin r)) hm
      rw [hpair]
      rcases hoff with rfl | rfl
      · have hk2 : 2 ≤ 2 * r + 0 := Nat.le_trans (by decide) (Nat.mul_le_mul_left 2 hr)
        have hlhs : foldedOcc p (by omega) (2 * (n + 1) + 0)
            (2 * (⟨0, hr⟩ : Fin r).1 + 0) (Nat.zero_lt_of_lt hk2) =
            foldedOcc p (Nat.le_trans one_le_two hk2) ((2 * n + 0) + 2) 0
              (Nat.zero_lt_of_lt hk2) := rfl
        rw [hlhs, foldedOcc_two_step_zero p hk2 (2 * n + 0)]
        have h00 : paritySkeletonSubmatrix p 0 r ⟨0, hr⟩ ⟨0, hr⟩ = 2 * (p : ℝ) * (1 - (p : ℝ)) := by
          dsimp only [paritySkeletonSubmatrix]; rw [ite_eq_left rfl, ite_eq_left rfl]; norm_num
        rw [h00]
        by_cases h1r : 1 < r
        · have h2 : 2 < 2 * r + 0 := Nat.lt_of_lt_of_le (by decide) (Nat.mul_le_mul_left 2 h1r)
          have h10 : paritySkeletonSubmatrix p 0 r ⟨1, h1r⟩ ⟨0, hr⟩ =
              ((p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 + (1 - (p : ℝ)) ^ 2 * (p : ℝ) ^ 2) /
                symWeight p 2 := by
            dsimp only [paritySkeletonSubmatrix, symWeight]
            rw [ite_eq_right one_ne_zero, ite_eq_right (by omega), ite_eq_right zero_ne_one,
              ite_eq_left rfl]
          rw [dite_eq_left h2, dite_eq_left h1r, h10]
          have hf0 : foldedOcc p (Nat.le_trans one_le_two hk2) (2 * n + 0) 0
              (Nat.zero_lt_of_lt hk2) =
              foldedOcc p (k := 2 * r + 0) (Nat.le_trans one_le_two hk2) (2 * n + 0) 0
                (Nat.zero_lt_of_lt hk2) := rfl
          have hf2 : foldedOcc p (Nat.le_trans one_le_two hk2) (2 * n + 0) 2 h2 =
              foldedOcc p (k := 2 * r + 0) (Nat.le_trans one_le_two hk2) (2 * n + 0) (2 + 0)
                h2 := rfl
          rw [hf0, hf2]; ring
        · rw [dite_eq_right (by omega), dite_eq_right h1r]
          have hf0 : foldedOcc p (Nat.le_trans one_le_two hk2) (2 * n + 0) 0
              (Nat.zero_lt_of_lt hk2) =
              foldedOcc p (k := 2 * r + 0) (Nat.le_trans one_le_two hk2) (2 * n + 0) 0
                (Nat.zero_lt_of_lt hk2) := rfl
          rw [hf0]; ring
      · have hk3 : 3 ≤ 2 * r + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hr)
        have h1lt2r : 1 < 2 * r + 1 := Nat.lt_of_lt_of_le (by decide) hk3
        have hlhs : foldedOcc p (Nat.le_trans (by decide) hk3) (2 * (n + 1) + 1)
            (2 * (⟨0, hr⟩ : Fin r).1 + 1) h1lt2r =
            foldedOcc p (Nat.le_trans (by decide) hk3) ((2 * n + 1) + 2) 1 h1lt2r := rfl
        rw [hlhs, foldedOcc_two_step_one p hk3 (2 * n + 1)]
        have h00 : paritySkeletonSubmatrix p 1 r ⟨0, hr⟩ ⟨0, hr⟩ = 3 * (p : ℝ) * (1 - (p : ℝ)) := by
          dsimp only [paritySkeletonSubmatrix]; rw [ite_eq_left rfl, ite_eq_left rfl]; norm_num
        rw [h00]
        by_cases h1r : 1 < r
        · have h3 : 3 < 2 * r + 1 := by omega
          obtain ⟨hpos, hneg⟩ := foldedOcc_pos_neg_eq p (k := 2 * r + 1)
            (Nat.le_trans (by decide) hk3) (2 * n + 1) 3 (by omega) h3
          have hw_ne : symWeight p 3 ≠ 0 := (symWeight_pos p 3).ne'
          have h10 : paritySkeletonSubmatrix p 1 r ⟨1, h1r⟩ ⟨0, hr⟩ =
              ((p : ℝ) ^ 3 * (1 - (p : ℝ)) ^ 2 + (1 - (p : ℝ)) ^ 3 * (p : ℝ) ^ 2) /
                symWeight p 3 := by
            dsimp only [paritySkeletonSubmatrix, symWeight]
            rw [ite_eq_right one_ne_zero, ite_eq_right (by omega), ite_eq_right zero_ne_one,
              ite_eq_left rfl]
          have h3p : (⟨(3 : ℤ), natAbs_natCast_lt h3⟩ : SignedState (2 * r + 1)) =
              ⟨((3 : ℕ) : ℤ), natAbs_natCast_lt h3⟩ := rfl
          have h3n : (⟨(-3 : ℤ), natAbs_neg_natCast_lt h3⟩ : SignedState (2 * r + 1)) =
              ⟨-((3 : ℕ) : ℤ), natAbs_neg_natCast_lt h3⟩ := rfl
          rw [dite_eq_left h3, dite_eq_left h3, dite_eq_left h1r, h3p, h3n, hpos, hneg, h10]
          have hf1 : foldedOcc p (Nat.le_trans (by decide) hk3) (2 * n + 1) 1 h1lt2r =
              foldedOcc p (k := 2 * r + 1) (by omega) (2 * n + 1) 1 (by omega) := rfl
          rw [hf1]; field_simp [hw_ne]
        · have h3_not : ¬ 3 < 2 * r + 1 := by omega
          rw [dite_eq_right h3_not, dite_eq_right h3_not, dite_eq_right h1r]; ring
    · have hj_pos : 0 < j.1 := by omega
      have hge2 : 2 ≤ 2 * j.1 + off := by omega
      have hu1_lt : 2 * j.1 + off + 1 < 2 * r + off := by have := j.2; omega
      have hprev_lt : (((2 * j.1 + off : ℕ) : ℤ) - 2).natAbs < 2 * r + off :=
        natAbs_natCast_sub_lt hge2 (by omega)
      have hprev_lt' : (-((2 * j.1 + off : ℕ) : ℤ) + 2).natAbs < 2 * r + off :=
        natAbs_neg_natCast_add_lt hge2 (by omega)
      rw [show 2 * (n + 1) + off = (2 * n + off) + 2 by omega,
        foldedOcc_two_step_pos p (by omega) (2 * n + off) (2 * j.1 + off) hge2 hu1_lt,
        foldedOcc_two_step_from_prev p hoff hr n hj_pos]
      have hmid : paritySkeletonSubmatrix p off r j j = 2 * (p : ℝ) * (1 - (p : ℝ)) := by
        dsimp only [paritySkeletonSubmatrix]
        rw [ite_eq_right hj0, ite_eq_right (by omega), ite_eq_left rfl]
      by_cases htop : j.1 + 1 < r
      · have hlt2 : 2 * j.1 + off + 2 < 2 * r + off := by omega
        have hp2_lt : ((2 * j.1 + off + 2 : ℕ) : ℤ).natAbs < 2 * r + off :=
          natAbs_natCast_lt hlt2
        have hm2_lt : (-((2 * j.1 + off + 2 : ℕ) : ℤ)).natAbs < 2 * r + off :=
          natAbs_neg_natCast_lt hlt2
        rw [dite_eq_left hlt2, dite_eq_left hlt2,
          show ((⟨((2 * j.1 + off + 2 : ℕ) : ℤ), _⟩ : SignedState (2 * r + off))) =
            ⟨((2 * j.1 + off + 2 : ℕ) : ℤ), hp2_lt⟩ from rfl,
          show ((⟨-((2 * j.1 + off + 2 : ℕ) : ℤ), _⟩ : SignedState (2 * r + off))) =
            ⟨-((2 * j.1 + off + 2 : ℕ) : ℤ), hm2_lt⟩ from rfl,
          foldedOcc_two_step_up_next p n htop hp2_lt hm2_lt]
        have hsum_eq : ∑ l : Fin r,
            foldedOcc p (k := 2 * r + off) (by omega) (2 * n + off) (2 * l.1 + off) (by omega) *
              paritySkeletonSubmatrix p off r l j =
            foldedOcc p (k := 2 * r + off) (by omega) (2 * n + off)
              (2 * (j.1 - 1) + off) (by omega) *
              paritySkeletonSubmatrix p off r ⟨j.1 - 1, by omega⟩ j +
            foldedOcc p (k := 2 * r + off) (by omega) (2 * n + off)
              (2 * j.1 + off) (by omega) * paritySkeletonSubmatrix p off r j j +
            foldedOcc p (k := 2 * r + off) (by omega) (2 * n + off)
              (2 * (j.1 + 1) + off) (by omega) *
              paritySkeletonSubmatrix p off r ⟨j.1 + 1, htop⟩ j := by
          let a : Fin r := ⟨j.1 - 1, by omega⟩
          let c : Fin r := ⟨j.1 + 1, htop⟩
          have haj : a ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp only [a] at this; omega
          have hac : a ≠ c := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [a, c] at this; omega
          have hjc : j ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp only [c] at this; omega
          rw [← Finset.sum_subset (s₁ := {a, j, c}) (Finset.subset_univ _),
            Finset.sum_insert (by simp [haj, hac]), Finset.sum_pair hjc, add_assoc]
          intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          have h1 : l.1 ≠ j.1 - 1 := fun h ↦ hl.1 (Fin.ext h)
          have h2 : l.1 ≠ j.1 := fun h ↦ hl.2.1 (Fin.ext h)
          have h3 : l.1 ≠ j.1 + 1 := fun h ↦ hl.2.2 (Fin.ext h)
          have hzero : paritySkeletonSubmatrix p off r l j = 0 := by
            dsimp only [paritySkeletonSubmatrix]
            by_cases hl0 : l.1 = 0
            · rw [ite_eq_left hl0, ite_eq_right hj0, ite_eq_right (by omega)]
            · have hc1 : j.1 ≠ l.1 + 1 := by omega
              have hc2 : j.1 ≠ l.1 := h2.symm
              have hc3 : j.1 + 1 ≠ l.1 := by omega
              rw [ite_eq_right hl0, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3]
          rw [hzero, mul_zero]
        rw [hsum_eq, hmid]; linarith
      · have hnot2 : ¬ 2 * j.1 + off + 2 < 2 * r + off := by omega
        rw [dite_eq_right hnot2, dite_eq_right hnot2]
        have hsum_eq : ∑ l : Fin r,
            foldedOcc p (k := 2 * r + off) (by omega) (2 * n + off) (2 * l.1 + off) (by omega) *
              paritySkeletonSubmatrix p off r l j =
            foldedOcc p (k := 2 * r + off) (by omega) (2 * n + off)
              (2 * (j.1 - 1) + off) (by omega) *
              paritySkeletonSubmatrix p off r ⟨j.1 - 1, by omega⟩ j +
            foldedOcc p (k := 2 * r + off) (by omega) (2 * n + off)
              (2 * j.1 + off) (by omega) * paritySkeletonSubmatrix p off r j j := by
          let a : Fin r := ⟨j.1 - 1, by omega⟩
          have haj : a ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp only [a] at this; omega
          rw [← Finset.sum_subset (s₁ := {a, j}) (Finset.subset_univ _), Finset.sum_pair haj]
          intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          have h1 : l.1 ≠ j.1 - 1 := fun h ↦ hl.1 (Fin.ext h)
          have h2 : l.1 ≠ j.1 := fun h ↦ hl.2 (Fin.ext h)
          have hzero : paritySkeletonSubmatrix p off r l j = 0 := by
            dsimp only [paritySkeletonSubmatrix]
            by_cases hl0 : l.1 = 0
            · rw [ite_eq_left hl0, ite_eq_right hj0, ite_eq_right (by omega)]
            · have hc1 : j.1 ≠ l.1 + 1 := by omega
              have hc2 : j.1 ≠ l.1 := h2.symm
              have hc3 : j.1 + 1 ≠ l.1 := by omega
              rw [ite_eq_right hl0, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3]
          rw [hzero, mul_zero]
        rw [hsum_eq, hmid]; linarith

private lemma sum_signedState_eq_sum_folded_skel (p : unitInterval) {off r : ℕ}
    (hoff : off = 0 ∨ off = 1) (hr : 0 < r) (n : ℕ) :
    ∑ t : SignedState (2 * r + off),
        ((signedTransientMatrix p (2 * r + off)) ^ (2 * n + off)) ⟨0, by simp; omega⟩ t =
      ∑ j : Fin r,
        foldedOcc p (k := 2 * r + off) (by omega) (2 * n + off) (2 * j.1 + off) (by omega) := by
  let k := 2 * r + off
  let f : SignedState k → ℝ := fun t ↦
    ((signedTransientMatrix p k) ^ (2 * n + off)) ⟨0, by simp [k]; omega⟩ t
  have hfib : ∑ t : SignedState k, f t =
      ∑ u : Fin k, ∑ t ∈ Finset.univ.filter (fun t : SignedState k ↦ t.1.natAbs = u.1), f t := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun t : SignedState k ↦ (⟨t.1.natAbs, t.2⟩ : Fin k)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t; simp [Fin.ext_iff]
  have hfiber_val : ∀ u : Fin k,
      ∑ t ∈ Finset.univ.filter (fun t : SignedState k ↦ t.1.natAbs = u.1), f t =
        foldedOcc p (k := k) (by omega) (2 * n + off) u.1 u.2 := fun u ↦ by
    dsimp only [foldedOcc, f]
    by_cases hu0 : u.1 = 0
    · rw [ite_eq_left hu0]
      have hset : Finset.univ.filter (fun t : SignedState k ↦ t.1.natAbs = u.1) =
          {⟨0, by simp [k]; omega⟩} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Subtype.ext_iff]; omega
      rw [hset, Finset.sum_singleton]
    · rw [ite_eq_right hu0]
      let tp : SignedState k := ⟨(u.1 : ℤ), natAbs_natCast_lt u.2⟩
      let tn : SignedState k := ⟨-(u.1 : ℤ), natAbs_neg_natCast_lt u.2⟩
      have hne : tp ≠ tn := fun h ↦ by
        have := congrArg Subtype.val h; dsimp only [tp, tn] at this; omega
      have hset : Finset.univ.filter (fun t : SignedState k ↦ t.1.natAbs = u.1) =
          {tp, tn} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Subtype.ext_iff, tp, tn]; omega
      rw [hset, Finset.sum_pair hne]
  rw [hfib]
  simp_rw [hfiber_val]
  have hwrong_zero : ∀ u : Fin k, u.1 % 2 ≠ off % 2 →
      foldedOcc p (k := k) (by omega) (2 * n + off) u.1 u.2 = 0 := fun u hu ↦ by
    dsimp only [foldedOcc]
    by_cases hu0 : u.1 = 0
    · rw [ite_eq_left hu0,
        pow_signedTransientMatrix_zero_parity_zero p (by omega) (2 * n + off) _ (by simp; omega)]
    · rw [ite_eq_right hu0,
        pow_signedTransientMatrix_zero_parity_zero p (by omega) (2 * n + off) _ (by simp; omega),
        pow_signedTransientMatrix_zero_parity_zero p (by omega) (2 * n + off) _ (by simp; omega),
        add_zero]
  let emb : Fin r ↪ Fin k :=
    ⟨fun j ↦ ⟨2 * j.1 + off, by dsimp [k]; omega⟩, fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _), Finset.sum_map]
  · rfl
  · intro u _ hu
    apply hwrong_zero u
    intro hpar
    apply hu
    rw [Finset.mem_map]
    refine ⟨⟨u.1 / 2, by dsimp [k] at u; omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    change 2 * (u.1 / 2) + off = u.1
    omega

/-- **Exact even parity-skeleton survival formula (eq. `eq:surv_even`)**:
for `r > 0` and every `n : ℕ`, `paritySurv p (2 * r) n = ((evenSkeletonSubmatrix p r) ^ n *ᵥ 1) 0`.
-/
theorem paritySurv_even_eq_pow_mulVec_one (p : unitInterval) {r : ℕ} (hr : 0 < r) (n : ℕ) :
    paritySurv p (2 * r) n =
      (((evenSkeletonSubmatrix p r) ^ n) *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩ := by
  have hev : rawExitSurv p (2 * r) 0 (2 * n) = paritySurv p (2 * r) n := by
    simpa [Nat.mul_div_cancel_left n Nat.two_pos] using
      rawExitSurv_eq_paritySurv_of_even p (k := 2 * r) (by omega) ⟨r, by omega⟩ (2 * n)
  rw [← hev, rawExitSurv_eq_sum_pow p (2 * r) ⟨0, by simp; omega⟩ (2 * n)]
  have hfold := sum_signedState_eq_sum_folded_skel p (off := 0) (r := r) (Or.inl rfl) hr n
  simp only [Nat.add_zero] at hfold
  rw [hfold]
  simp only [Matrix.mulVec, dotProduct, mul_one, evenSkeletonSubmatrix_def]
  exact Finset.sum_congr rfl fun j _ ↦ foldedOcc_skel_eq_pow p (Or.inl rfl) hr n j

/-- **Even parity-skeleton absorbing-survival bridge**: for `r > 0` and every `n : ℕ`,
`paritySurv p (2 * r) n = Matrix.absorbingSurvival (evenSkeletonMatrix p r) n`. -/
theorem paritySurv_even_eq_absorbingSurvival (p : unitInterval) {r : ℕ} (hr : 0 < r) (n : ℕ) :
    paritySurv p (2 * r) n = Matrix.absorbingSurvival (evenSkeletonMatrix p r) n := by
  rw [paritySurv_even_eq_pow_mulVec_one p hr n,
    Matrix.absorbingSurvival_eq_sum_submatrix_pow hr (evenSkeletonMatrix_mem_rowStochastic p r)
      (evenSkeletonMatrix_last_last p r) n,
    evenSkeletonMatrix_submatrix_castSucc p r]
  simp [Matrix.mulVec, dotProduct]

/-- **Exact odd parity-skeleton survival formula (eq. `eq:surv_odd`)**:
for `r > 0` and every `n : ℕ`,
`paritySurv p (2 * r + 1) (n + 1) = ((oddSkeletonSubmatrix p r) ^ n *ᵥ 1) 0`. -/
theorem paritySurv_odd_succ_eq_pow_mulVec_one (p : unitInterval) {r : ℕ} (hr : 0 < r) (n : ℕ) :
    paritySurv p (2 * r + 1) (n + 1) =
      (((oddSkeletonSubmatrix p r) ^ n) *ᵥ (fun _ ↦ 1)) ⟨0, hr⟩ := by
  have hodd : ¬ Even (2 * r + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨r, rfl⟩
  have hraw : rawExitSurv p (2 * r + 1) 0 (2 * n + 1) = paritySurv p (2 * r + 1) (n + 1) := by
    have hdiv : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    simpa [hdiv] using rawExitSurv_eq_paritySurv_of_odd p (k := 2 * r + 1) (by omega) hodd
      (2 * n + 1)
  rw [← hraw, rawExitSurv_eq_sum_pow p (2 * r + 1) ⟨0, by simp⟩ (2 * n + 1),
    sum_signedState_eq_sum_folded_skel p (off := 1) (r := r) (Or.inr rfl) hr n]
  simp only [Matrix.mulVec, dotProduct, mul_one, oddSkeletonSubmatrix_def]
  exact Finset.sum_congr rfl fun j _ ↦ foldedOcc_skel_eq_pow p (Or.inr rfl) hr n j

/-- **Odd parity-skeleton absorbing-survival bridge**: for `r > 0` and every `n : ℕ`,
`paritySurv p (2 * r + 1) (n + 1) = Matrix.absorbingSurvival (oddSkeletonMatrix p r) n`. -/
theorem paritySurv_odd_succ_eq_absorbingSurvival (p : unitInterval) {r : ℕ} (hr : 0 < r) (n : ℕ) :
    paritySurv p (2 * r + 1) (n + 1) = Matrix.absorbingSurvival (oddSkeletonMatrix p r) n := by
  rw [paritySurv_odd_succ_eq_pow_mulVec_one p hr n,
    Matrix.absorbingSurvival_eq_sum_submatrix_pow hr (oddSkeletonMatrix_mem_rowStochastic p r)
      (oddSkeletonMatrix_last_last p r) n,
    oddSkeletonMatrix_submatrix_castSucc p r]
  simp only [Matrix.mulVec, dotProduct, mul_one]

/-- **Conditional sign probability before absorption**: for `1 ≤ i < k` and `n : ℕ`, whenever
`ℙ₀(N_k > n ∧ |S_n| = i) ≠ 0`,
`ℙ₀(N_k > n ∧ S_n = i) / ℙ₀(N_k > n ∧ |S_n| = i) = p^i / (p^i + (1 - p)^i)`. -/
theorem cond_sign_prob_absorbed_eq (p : unitInterval) {k n i : ℕ} (hi0 : 0 < i) (hi : i < k)
    (hpos : (markovChainLaw (Measure.dirac 0) (integerWalk p)).real
      {ω | (n : WithTop ℕ) < rawExitTime k ω ∧ (ω n).natAbs = i} ≠ 0) :
    (markovChainLaw (Measure.dirac 0) (integerWalk p)).real
        {ω | (n : WithTop ℕ) < rawExitTime k ω ∧ ω n = (i : ℤ)} /
      (markovChainLaw (Measure.dirac 0) (integerWalk p)).real
        {ω | (n : WithTop ℕ) < rawExitTime k ω ∧ (ω n).natAbs = i} =
      (p : ℝ) ^ i / ((p : ℝ) ^ i + (1 - (p : ℝ)) ^ i) := by
  have hk : 1 ≤ k := by omega
  let P := markovChainLaw (Measure.dirac 0) (integerWalk p)
  let Apos : Set (ℕ → ℤ) := {ω | (n : WithTop ℕ) < rawExitTime k ω ∧ ω n = (i : ℤ)}
  let Aneg : Set (ℕ → ℤ) := {ω | (n : WithTop ℕ) < rawExitTime k ω ∧ ω n = -(i : ℤ)}
  have hunion : {ω : ℕ → ℤ | (n : WithTop ℕ) < rawExitTime k ω ∧ (ω n).natAbs = i} =
      Apos ∪ Aneg := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Apos, Aneg]
    exact ⟨fun ⟨h1, h2⟩ ↦ (Int.natAbs_eq_iff.mp h2).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h1, h⟩),
      fun h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1, by rw [h2]; simp⟩⟩
  have hdisj : Disjoint Apos Aneg :=
    Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
      have : (i : ℤ) = -(i : ℤ) := h1.symm.trans h2
      omega
  have hmeas_neg : MeasurableSet Aneg :=
    ((measurableSet_Ioi : MeasurableSet (Set.Ioi (n : WithTop ℕ))).preimage
      (measurable_rawExitTime k)).inter
      ((measurableSet_singleton (-(i : ℤ))).preimage (measurable_pi_apply n))
  have hsum_occ : P.real {ω | (n : WithTop ℕ) < rawExitTime k ω ∧ (ω n).natAbs = i} =
      foldedOcc p hk n i hi := by
    rw [hunion, measureReal_union hdisj hmeas_neg]
    dsimp only [foldedOcc, Apos, Aneg, P]
    rw [ite_eq_right (by omega),
      ← pow_signedTransientMatrix_apply p k ⟨0, by simp; omega⟩
        ⟨(i : ℤ), natAbs_natCast_lt hi⟩ n,
      ← pow_signedTransientMatrix_apply p k ⟨0, by simp; omega⟩
        ⟨-(i : ℤ), natAbs_neg_natCast_lt hi⟩ n]
  have hpos_occ : P.real Apos = (p : ℝ) ^ i * foldedOcc p hk n i hi / symWeight p i := by
    dsimp only [Apos, P]
    rw [← pow_signedTransientMatrix_apply p k ⟨0, by simp; omega⟩
        ⟨(i : ℤ), natAbs_natCast_lt hi⟩ n,
      (foldedOcc_pos_neg_eq p hk n i hi0 hi).1]
  change P.real Apos / P.real {ω | (n : WithTop ℕ) < rawExitTime k ω ∧ (ω n).natAbs = i} = _
  rw [hsum_occ] at hpos ⊢
  rw [hpos_occ, div_right_comm, mul_div_cancel_right₀ _ hpos, symWeight]

/-- **Conditional sign probability of the integer random walk (`arxiv.tex`, Section 2.2)**:
for `1 ≤ i` and `n : ℕ`, whenever `ℙ₀(|S_n| = i) ≠ 0`,
`ℙ₀(S_n = i) / ℙ₀(|S_n| = i) = p^i / (p^i + (1 - p)^i)`. -/
theorem cond_sign_prob_eq (p : unitInterval) {n i : ℕ} (hi0 : 0 < i)
    (hpos : (markovChainLaw (Measure.dirac 0) (integerWalk p)).real
      {ω | (ω n).natAbs = i} ≠ 0) :
    (markovChainLaw (Measure.dirac 0) (integerWalk p)).real {ω | ω n = (i : ℤ)} /
      (markovChainLaw (Measure.dirac 0) (integerWalk p)).real {ω | (ω n).natAbs = i} =
      (p : ℝ) ^ i / ((p : ℝ) ^ i + (1 - (p : ℝ)) ^ i) := by
  let k : ℕ := max (n + 1) (i + 1)
  have hi : i < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)
  have hn_lt : n < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)
  have hae_surv : ∀ᵐ ω ∂markovChainLaw (Measure.dirac 0) (integerWalk p),
      (n : WithTop ℕ) < rawExitTime k ω := by
    filter_upwards [ae_unit_steps_integerWalk p 0] with ω ⟨h0, hstep⟩
    have hbd : ∀ m : ℕ, (ω m).natAbs ≤ m := fun m ↦ by
      induction m with
      | zero => simp [h0]
      | succ m ih => rcases hstep m with h1 | h2 <;> omega
    exact lt_rawExitTime_iff.mpr fun j hj ↦ Nat.lt_of_le_of_lt ((hbd j).trans hj) hn_lt
  have hcongr : ∀ Q : (ℕ → ℤ) → Prop,
      (markovChainLaw (Measure.dirac 0) (integerWalk p)).real {ω | Q ω} =
        (markovChainLaw (Measure.dirac 0) (integerWalk p)).real
          {ω | (n : WithTop ℕ) < rawExitTime k ω ∧ Q ω} := fun Q ↦ by
    simp only [measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [hae_surv] with ω hsurv
    exact ⟨fun hQ ↦ ⟨hsurv, hQ⟩, fun ⟨_, hQ⟩ ↦ hQ⟩
  rw [hcongr (fun ω ↦ ω n = (i : ℤ)), hcongr (fun ω ↦ (ω n).natAbs = i)]
  rw [hcongr (fun ω ↦ (ω n).natAbs = i)] at hpos
  exact cond_sign_prob_absorbed_eq p hi0 hi hpos

end ProbabilisticBridge

end Papers.arxiv_2609_13000

