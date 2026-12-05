module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhojan A. Rodriguez-Gil, César A. Uribe,
   "Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR",
   arXiv:2604.22138 (v2), https://arxiv.org/abs/2604.22138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_22138.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Piecewise-Quadratic Value Function and Scalar Discounted Riccati Solution

This module formalizes Lemma 1, the Bellman equation, the matrix-inverse structure of
`(I - γ A(μ))⁻¹`, and the optimal scalar discounted LQR Riccati solution from Sections 2 and 3 of
Jhojan A. Rodriguez-Gil and César A. Uribe, *Training Dynamics and Induced Preconditioning of ReLU
Policy Gradient for Scalar LQR* (`arXiv:2604.22138v2`, `main.tex`,
up to `\end{document}`), proved entirely under standard Lean axioms:

- The `2 × 2` closed-loop sign-transition matrix `closedLoopTransitionMatrix` ($\mathbf{A}(\mu)$),
  stage-cost vector `stageCostVec` ($\mathbf{f}(\mu)$), closed-form half-line value coefficients
  `valueCoeff1` ($P_{1,\mu}$), `valueCoeff2` ($P_{2,\mu}$), and `valueCoeffVec` ($\mathbf{P}(\mu)$).
- Closed-form determinant `transitionDet` and explicit nonnegativity and row-sum bounds for
  $(I - \gamma \mathbf{A}(\mu))^{-1}$ (`inv_one_sub_transitionMatrix_formula`,
  `inv_one_sub_transitionMatrix_nonneg`, `inv_one_sub_transitionMatrix_row_sum_le`).
- Existence and uniqueness of the solution to `(I - γ A(μ)) P(μ) = f(μ)`
  (`valueCoeffVec_mulVec_eq`, `valueCoeffVec_unique_of_mulVec_eq`).
- Exact piecewise-quadratic representation `stateValue_twoGainPolicy`, expected cost
  `expectedCost_twoGainPolicy` under `HasInitialMoments`, uniform bounds `valueCoeff_bounds`, and
  the Bellman equation `stateValue_bellman`.
- The scalar discounted Riccati solution `riccatiCoeff` ($P^\star$) and optimal linear LQR gain
  `optimalGain` ($K^\star$), common stability margin `commonMargin` ($\delta_0$), membership of
  baseline and optimal linear gains in `stabilizingSet a b δ`, statewise optimality
  `riccatiCoeff_le_valueCoeff`, `riccatiCoeff_ge_q`, `riccatiCoeff_lt_maxValueBound`, and
  $\mathcal{J}_\rho(\mu^\star) = \sigma_{\mathcal{D}}^2 P^\star$.

## Main declarations

- `Papers.«arxiv-2604.22138».closedLoopTransitionMatrix`,
  `Papers.«arxiv-2604.22138».stageCostVec`, `Papers.«arxiv-2604.22138».valueCoeff1`,
  `Papers.«arxiv-2604.22138».valueCoeff2`, `Papers.«arxiv-2604.22138».valueCoeffVec`.
- `Papers.«arxiv-2604.22138».transitionDet`,
  `Papers.«arxiv-2604.22138».transitionDet_eq_det`,
  `Papers.«arxiv-2604.22138».transitionDet_pos`,
  `Papers.«arxiv-2604.22138».transitionDet_ge_on_safeSet`,
  `Papers.«arxiv-2604.22138».inv_one_sub_transitionMatrix_formula`,
  `Papers.«arxiv-2604.22138».inv_one_sub_transitionMatrix_nonneg`,
  `Papers.«arxiv-2604.22138».inv_one_sub_transitionMatrix_row_sum_le`.
- `Papers.«arxiv-2604.22138».valueCoeffVec_mulVec_eq`,
  `Papers.«arxiv-2604.22138».valueCoeffVec_unique_of_mulVec_eq`,
  `Papers.«arxiv-2604.22138».stateValue_twoGainPolicy`,
  `Papers.«arxiv-2604.22138».stateValue_twoGainPolicy_of_mem_safeSet`,
  `Papers.«arxiv-2604.22138».expectedCost_twoGainPolicy`,
  `Papers.«arxiv-2604.22138».valueCoeff_bounds`,
  `Papers.«arxiv-2604.22138».stateValue_bellman`.
- `Papers.«arxiv-2604.22138».riccatiCoeff`, `Papers.«arxiv-2604.22138».optimalGain`,
  `Papers.«arxiv-2604.22138».optimalTwoGain`, `Papers.«arxiv-2604.22138».commonMargin`,
  `Papers.«arxiv-2604.22138».riccatiCoeff_pos`, `Papers.«arxiv-2604.22138».riccatiCoeff_eq`,
  `Papers.«arxiv-2604.22138».riccatiCoeff_ge_q`,
  `Papers.«arxiv-2604.22138».baselineTwoGain_mem_stabilizingSet`,
  `Papers.«arxiv-2604.22138».optimalTwoGain_mem_stabilizingSet`,
  `Papers.«arxiv-2604.22138».expectedCost_optimalTwoGain`,
  `Papers.«arxiv-2604.22138».one_sub_transitionMatrix_mulVec_sub_riccati`,
  `Papers.«arxiv-2604.22138».riccatiCoeff_le_valueCoeff`,
  `Papers.«arxiv-2604.22138».riccatiCoeff_lt_maxValueBound`.

## Source correspondence

- `main.tex` (Section 2 `\label{section_problem_formulation}` and
  Section 3 `\label{section_policy_level}`):
  - Eq. `\label{eq_riccati}`, Assumption 1 `\label{assumption_controllability}`, Eq.
    `\label{eq_delta_zero}`, and Assumption 2 `\label{assumption_initial_distribution}`:
    `riccatiCoeff`, `optimalGain`, `optimalTwoGain`, `commonMargin`, `riccatiCoeff_eq`,
    `baselineTwoGain_mem_stabilizingSet`, `optimalTwoGain_mem_stabilizingSet`,
    `expectedCost_optimalTwoGain`.
  - Lemma 1 `\label{lemma_state_value_function}` and Eq. `\label{eq_neumann}`:
    `closedLoopTransitionMatrix`, `stageCostVec`, `valueCoeff1`, `valueCoeff2`, `valueCoeffVec`,
    `transitionDet`, `inv_one_sub_transitionMatrix_formula`,
    `inv_one_sub_transitionMatrix_nonneg`, `inv_one_sub_transitionMatrix_row_sum_le`,
    `valueCoeffVec_mulVec_eq`, `valueCoeffVec_unique_of_mulVec_eq`, `stateValue_twoGainPolicy`,
    `expectedCost_twoGainPolicy`, `valueCoeff_bounds`, `stateValue_bellman`.
  - Statewise Riccati optimality (`main.tex` line 322):
    `one_sub_transitionMatrix_mulVec_sub_riccati`, `riccatiCoeff_le_valueCoeff`,
    `riccatiCoeff_ge_q`, `riccatiCoeff_lt_maxValueBound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Matrix BigOperators

namespace Papers.arxiv_2604_22138

/-! ### Closed-loop matrix representation and Lemma 1 (`lemma_state_value_function`) -/

/-- The `2 × 2` closed-loop sign-transition matrix `A(μ)` of squared closed-loop gains. -/
def closedLoopTransitionMatrix (a b : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    let a₁ := a + b * μ 0
    let a₂ := a + b * μ 1
    match i, j with
    | 0, 0 => if 0 ≤ a₁ then a₁ ^ 2 else 0
    | 0, 1 => if a₁ < 0 then a₁ ^ 2 else 0
    | 1, 0 => if a₂ < 0 then a₂ ^ 2 else 0
    | 1, 1 => if 0 ≤ a₂ then a₂ ^ 2 else 0

/-- Defining formula for `closedLoopTransitionMatrix`. -/
theorem closedLoopTransitionMatrix_def (a b : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    closedLoopTransitionMatrix a b μ =
      Matrix.of fun i j ↦
        let a₁ := a + b * μ 0
        let a₂ := a + b * μ 1
        match i, j with
        | 0, 0 => if 0 ≤ a₁ then a₁ ^ 2 else 0
        | 0, 1 => if a₁ < 0 then a₁ ^ 2 else 0
        | 1, 0 => if a₂ < 0 then a₂ ^ 2 else 0
        | 1, 1 => if 0 ≤ a₂ then a₂ ^ 2 else 0 := rfl

/-- Entrywise evaluation of `closedLoopTransitionMatrix`. -/
@[simp, grind =]
theorem closedLoopTransitionMatrix_apply (a b : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    closedLoopTransitionMatrix a b μ i j =
      match i, j with
      | 0, 0 => if 0 ≤ a + b * μ 0 then (a + b * μ 0) ^ 2 else 0
      | 0, 1 => if a + b * μ 0 < 0 then (a + b * μ 0) ^ 2 else 0
      | 1, 0 => if a + b * μ 1 < 0 then (a + b * μ 1) ^ 2 else 0
      | 1, 1 => if 0 ≤ a + b * μ 1 then (a + b * μ 1) ^ 2 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma ite_nonneg_sq_eq_max_sq (z : ℝ) :
    (if 0 ≤ z then z ^ 2 else 0) = (max 0 z) ^ 2 := by
  rcases le_total 0 z with hz | hz
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hz h, max_eq_right hz]
  · rcases eq_or_lt_of_le hz with h0 | hlt
    · simp [h0]
    · rw [ite_eq_right_iff.2 fun h ↦ absurd hlt (not_lt.mpr h), max_eq_left hlt.le,
        zero_pow two_ne_zero]

private lemma ite_neg_sq_eq_max_sq (z : ℝ) :
    (if z < 0 then z ^ 2 else 0) = (max 0 (-z)) ^ 2 := by
  rcases lt_or_ge z 0 with hz | hz
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hz h, max_eq_right (neg_nonneg.mpr hz.le), neg_sq]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h (not_lt.mpr hz), max_eq_left (neg_nonpos.mpr hz),
      zero_pow two_ne_zero]

/-- Entry `(0, 0)` of `closedLoopTransitionMatrix a b μ` as `(max 0 (a + b * μ 0)) ^ 2`. -/
theorem closedLoopTransitionMatrix_zero_zero (a b : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    closedLoopTransitionMatrix a b μ 0 0 = (max 0 (a + b * μ 0)) ^ 2 := by
  rw [closedLoopTransitionMatrix_apply]
  exact ite_nonneg_sq_eq_max_sq (a + b * μ 0)

/-- Entry `(0, 1)` of `closedLoopTransitionMatrix a b μ` as `(max 0 (-(a + b * μ 0))) ^ 2`. -/
theorem closedLoopTransitionMatrix_zero_one (a b : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    closedLoopTransitionMatrix a b μ 0 1 = (max 0 (-(a + b * μ 0))) ^ 2 := by
  rw [closedLoopTransitionMatrix_apply]
  exact ite_neg_sq_eq_max_sq (a + b * μ 0)

/-- Entry `(1, 0)` of `closedLoopTransitionMatrix a b μ` as `(max 0 (-(a + b * μ 1))) ^ 2`. -/
theorem closedLoopTransitionMatrix_one_zero (a b : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    closedLoopTransitionMatrix a b μ 1 0 = (max 0 (-(a + b * μ 1))) ^ 2 := by
  rw [closedLoopTransitionMatrix_apply]
  exact ite_neg_sq_eq_max_sq (a + b * μ 1)

/-- Entry `(1, 1)` of `closedLoopTransitionMatrix a b μ` as `(max 0 (a + b * μ 1)) ^ 2`. -/
theorem closedLoopTransitionMatrix_one_one (a b : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    closedLoopTransitionMatrix a b μ 1 1 = (max 0 (a + b * μ 1)) ^ 2 := by
  rw [closedLoopTransitionMatrix_apply]
  exact ite_nonneg_sq_eq_max_sq (a + b * μ 1)

/-- Every policy `μ ∈ safeSet a b δ` satisfies the open-domain contraction conditions
`γ * (a + b * μ 0)^2 < 1` and `γ * (a + b * μ 1)^2 < 1` when `0 ≤ γ < 1` and `0 < δ < 2`. -/
theorem safeSet_contraction_lt_one {a b γ δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ2 : δ < 2) {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    γ * (a + b * μ 0) ^ 2 < 1 ∧ γ * (a + b * μ 1) ^ 2 < 1 := by
  rw [mem_safeSet] at hμ
  have bound (K : ℝ) (hK : |a + b * K| ≤ 1 - δ / 2) : γ * (a + b * K) ^ 2 < 1 := by
    have hsq : (a + b * K) ^ 2 ≤ (1 - δ / 2) ^ 2 := by
      rw [← sq_abs (a + b * K)]
      exact sq_le_sq' (by linarith [abs_nonneg (a + b * K)]) hK
    have h1d : (1 - δ / 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (a + b * K)]
  exact ⟨bound (μ 0) hμ.1, bound (μ 1) hμ.2⟩

/-- Closed-form determinant `det(I - γ A(μ))` of the `2 × 2` discounted transition system. -/
def transitionDet (a b γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let p₁ := (max 0 (a + b * μ 0)) ^ 2
  let n₁ := (max 0 (-(a + b * μ 0))) ^ 2
  let p₂ := (max 0 (a + b * μ 1)) ^ 2
  let n₂ := (max 0 (-(a + b * μ 1))) ^ 2
  (1 - γ * p₁) * (1 - γ * p₂) - γ ^ 2 * n₁ * n₂

/-- Defining formula for `transitionDet`. -/
theorem transitionDet_def (a b γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    transitionDet a b γ μ =
      (1 - γ * (max 0 (a + b * μ 0)) ^ 2) * (1 - γ * (max 0 (a + b * μ 1)) ^ 2) -
        γ ^ 2 * (max 0 (-(a + b * μ 0))) ^ 2 * (max 0 (-(a + b * μ 1))) ^ 2 := rfl

/-- Determinant identity
`(1 - γ • closedLoopTransitionMatrix a b μ).det = transitionDet a b γ μ`. -/
theorem transitionDet_eq_det (a b γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    (1 - γ • closedLoopTransitionMatrix a b μ).det = transitionDet a b γ μ := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    closedLoopTransitionMatrix_zero_zero, closedLoopTransitionMatrix_zero_one,
    closedLoopTransitionMatrix_one_zero, closedLoopTransitionMatrix_one_one, transitionDet_def]
  norm_num
  ring

/-- Strict positivity of `transitionDet a b γ μ` whenever `0 ≤ γ` and
`γ * (a + b * μ i)^2 < 1` for `i = 0, 1`. -/
theorem transitionDet_pos {a b γ : ℝ} (hγ0 : 0 ≤ γ) {μ : EuclideanSpace ℝ (Fin 2)}
    (ha0 : γ * (a + b * μ 0) ^ 2 < 1) (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    0 < transitionDet a b γ μ := by
  rw [transitionDet_def]
  set a₁ := a + b * μ 0
  set a₂ := a + b * μ 1
  have ha01 : γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 < 1 := by
    have hnn1 : 0 ≤ γ * a₂ ^ 2 := mul_nonneg hγ0 (sq_nonneg _)
    calc
      γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 = (γ * a₁ ^ 2) * (γ * a₂ ^ 2) := by ring
      _ ≤ 1 * (γ * a₂ ^ 2) := mul_le_mul_of_nonneg_right ha0.le hnn1
      _ < 1 := by linarith
  rcases le_total 0 a₁ with h1 | h1 <;> rcases le_total 0 a₂ with h2 | h2
  · rw [max_eq_right h1, max_eq_left (neg_nonpos.mpr h1), max_eq_right h2,
      max_eq_left (neg_nonpos.mpr h2)]
    have hd1 : 0 < 1 - γ * a₁ ^ 2 := by linarith
    have hd2 : 0 < 1 - γ * a₂ ^ 2 := by linarith
    nlinarith
  · rw [max_eq_right h1, max_eq_left (neg_nonpos.mpr h1), max_eq_left h2,
      max_eq_right (neg_nonneg.mpr h2), neg_sq]
    linarith
  · rw [max_eq_left h1, max_eq_right (neg_nonneg.mpr h1), max_eq_right h2,
      max_eq_left (neg_nonpos.mpr h2), neg_sq]
    linarith
  · rw [max_eq_left h1, max_eq_right (neg_nonneg.mpr h1), max_eq_left h2,
      max_eq_right (neg_nonneg.mpr h2), neg_sq, neg_sq]
    linarith

private lemma safeSet_sq_le {a b γ δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hδ0 : 0 < δ)
    (hδ2 : δ < 2) {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    0 < 1 - γ * (1 - δ / 2) ^ 2 ∧
      (a + b * μ 0) ^ 2 ≤ (1 - δ / 2) ^ 2 ∧ (a + b * μ 1) ^ 2 ≤ (1 - δ / 2) ^ 2 := by
  rw [mem_safeSet] at hμ
  have hM0 : 0 < 1 - δ / 2 := by linarith
  have hM1 : 1 - δ / 2 < 1 := by linarith
  have hM2 : (1 - δ / 2) ^ 2 ≤ 1 := by nlinarith
  refine ⟨by nlinarith, ?_, ?_⟩
  · rw [← sq_abs (a + b * μ 0)]
    exact sq_le_sq' (by linarith [abs_nonneg (a + b * μ 0)]) hμ.1
  · rw [← sq_abs (a + b * μ 1)]
    exact sq_le_sq' (by linarith [abs_nonneg (a + b * μ 1)]) hμ.2

private lemma det_one_sub_transitionMatrix_ge_mul {a b γ M : ℝ} (hγ0 : 0 ≤ γ)
    (hd₀ : 0 < 1 - γ * M ^ 2) {μ : EuclideanSpace ℝ (Fin 2)}
    (ha0 : (a + b * μ 0) ^ 2 ≤ M ^ 2) (ha1 : (a + b * μ 1) ^ 2 ≤ M ^ 2) :
    let p₁ := (max 0 (a + b * μ 0)) ^ 2
    let n₁ := (max 0 (-(a + b * μ 0))) ^ 2
    let p₂ := (max 0 (a + b * μ 1)) ^ 2
    let n₂ := (max 0 (-(a + b * μ 1))) ^ 2
    ((1 - γ * p₂) + γ * n₁) * (1 - γ * M ^ 2) ≤ transitionDet a b γ μ ∧
      ((1 - γ * p₁) + γ * n₂) * (1 - γ * M ^ 2) ≤ transitionDet a b γ μ := by
  rw [transitionDet_def]
  set z₀ := a + b * μ 0
  set z₁ := a + b * μ 1
  have h1' : 1 - γ * M ^ 2 ≤ 1 - γ * z₀ ^ 2 := by nlinarith
  have h2' : 1 - γ * M ^ 2 ≤ 1 - γ * z₁ ^ 2 := by nlinarith
  have h1nn : 0 ≤ 1 - γ * z₀ ^ 2 := by linarith
  have h2nn : 0 ≤ 1 - γ * z₁ ^ 2 := by linarith
  have hnn1 : 0 ≤ γ * z₀ ^ 2 := mul_nonneg hγ0 (sq_nonneg _)
  have hnn2 : 0 ≤ γ * z₁ ^ 2 := mul_nonneg hγ0 (sq_nonneg _)
  have hn1' : γ * z₀ ^ 2 ≤ γ * M ^ 2 := by nlinarith
  have hn2' : γ * z₁ ^ 2 ≤ γ * M ^ 2 := by nlinarith
  have hprod : γ ^ 2 * z₀ ^ 2 * z₁ ^ 2 ≤ γ ^ 2 * M ^ 2 * M ^ 2 := by
    calc
      γ ^ 2 * z₀ ^ 2 * z₁ ^ 2 = (γ * z₀ ^ 2) * (γ * z₁ ^ 2) := by ring
      _ ≤ (γ * M ^ 2) * (γ * M ^ 2) := mul_le_mul hn1' hn2' hnn2 (by positivity)
      _ = γ ^ 2 * M ^ 2 * M ^ 2 := by ring
  rcases le_total 0 z₀ with h1 | h1 <;> rcases le_total 0 z₁ with h2 | h2
  · rw [max_eq_right h1, max_eq_left (neg_nonpos.mpr h1), max_eq_right h2,
      max_eq_left (neg_nonpos.mpr h2)]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [max_eq_right h1, max_eq_left (neg_nonpos.mpr h1), max_eq_left h2,
      max_eq_right (neg_nonneg.mpr h2), neg_sq]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [max_eq_left h1, max_eq_right (neg_nonneg.mpr h1), max_eq_right h2,
      max_eq_left (neg_nonpos.mpr h2), neg_sq]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [max_eq_left h1, max_eq_right (neg_nonneg.mpr h1), max_eq_left h2,
      max_eq_right (neg_nonneg.mpr h2), neg_sq, neg_sq]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Uniform positive lower bound `(1 - γ * (1 - δ / 2)^2)^2 ≤ transitionDet a b γ μ` on
`safeSet a b δ`. -/
theorem transitionDet_ge_on_safeSet {a b γ δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ2 : δ < 2) {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    0 < (1 - γ * (1 - δ / 2) ^ 2) ^ 2 ∧
      (1 - γ * (1 - δ / 2) ^ 2) ^ 2 ≤ transitionDet a b γ μ := by
  obtain ⟨hd₀, ha0, ha1⟩ := safeSet_sq_le hγ0 hγ1 hδ0 hδ2 hμ
  have hmul := (det_one_sub_transitionMatrix_ge_mul hγ0 hd₀ ha0 ha1).1
  have hp2 : (max 0 (a + b * μ 1)) ^ 2 ≤ (1 - δ / 2) ^ 2 := by
    rcases le_total 0 (a + b * μ 1) with h | h
    · rwa [max_eq_right h]
    · rw [max_eq_left h, zero_pow two_ne_zero]; positivity
  have hleft : 1 - γ * (1 - δ / 2) ^ 2 ≤
      1 - γ * (max 0 (a + b * μ 1)) ^ 2 + γ * (max 0 (-(a + b * μ 0))) ^ 2 := by
    have hnn : 0 ≤ γ * (max 0 (-(a + b * μ 0))) ^ 2 := by positivity
    nlinarith
  refine ⟨sq_pos_of_pos hd₀, ?_⟩
  calc
    (1 - γ * (1 - δ / 2) ^ 2) ^ 2 = (1 - γ * (1 - δ / 2) ^ 2) * (1 - γ * (1 - δ / 2) ^ 2) := sq _
    _ ≤ (1 - γ * (max 0 (a + b * μ 1)) ^ 2 + γ * (max 0 (-(a + b * μ 0))) ^ 2) *
          (1 - γ * (1 - δ / 2) ^ 2) := mul_le_mul_of_nonneg_right hleft hd₀.le
    _ ≤ transitionDet a b γ μ := hmul

/-- Explicit formula for the inverse `(1 - γ • closedLoopTransitionMatrix a b μ)⁻¹` whenever
`0 ≤ γ` and `γ * (a + b * μ i)^2 < 1` for `i = 0, 1`. -/
theorem inv_one_sub_transitionMatrix_formula {a b γ : ℝ} (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹ =
      Matrix.of fun i j ↦
        (match i, j with
        | 0, 0 => 1 - γ * (max 0 (a + b * μ 1)) ^ 2
        | 0, 1 => γ * (max 0 (-(a + b * μ 0))) ^ 2
        | 1, 0 => γ * (max 0 (-(a + b * μ 1))) ^ 2
        | 1, 1 => 1 - γ * (max 0 (a + b * μ 0)) ^ 2) / transitionDet a b γ μ := by
  have hd_ne : transitionDet a b γ μ ≠ 0 := (transitionDet_pos hγ0 ha0 ha1).ne'
  let Mmat : Matrix (Fin 2) (Fin 2) ℝ := 1 - γ • closedLoopTransitionMatrix a b μ
  let Bmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    (match i, j with
    | 0, 0 => 1 - γ * (max 0 (a + b * μ 1)) ^ 2
    | 0, 1 => γ * (max 0 (-(a + b * μ 0))) ^ 2
    | 1, 0 => γ * (max 0 (-(a + b * μ 1))) ^ 2
    | 1, 1 => 1 - γ * (max 0 (a + b * μ 0)) ^ 2) / transitionDet a b γ μ
  have hMB : Mmat * Bmat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, closedLoopTransitionMatrix_zero_zero,
        closedLoopTransitionMatrix_zero_one, closedLoopTransitionMatrix_one_zero,
        closedLoopTransitionMatrix_one_one, Mmat, Bmat, Matrix.of_apply, zero_ne_one, one_ne_zero,
        ↓reduceIte]
    · field_simp [hd_ne]; rw [transitionDet_def]; ring
    · field_simp [hd_ne]; ring
    · field_simp [hd_ne]; ring
    · field_simp [hd_ne]; rw [transitionDet_def]; ring
  exact Matrix.inv_eq_right_inv hMB

/-- Entrywise formula for `(1 - γ • closedLoopTransitionMatrix a b μ)⁻¹`. -/
theorem inv_one_sub_transitionMatrix_apply {a b γ : ℝ} (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (i j : Fin 2) :
    (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹ i j =
      (match i, j with
      | 0, 0 => 1 - γ * (max 0 (a + b * μ 1)) ^ 2
      | 0, 1 => γ * (max 0 (-(a + b * μ 0))) ^ 2
      | 1, 0 => γ * (max 0 (-(a + b * μ 1))) ^ 2
      | 1, 1 => 1 - γ * (max 0 (a + b * μ 0)) ^ 2) / transitionDet a b γ μ := by
  rw [inv_one_sub_transitionMatrix_formula hγ0 ha0 ha1, Matrix.of_apply]

/-- Entrywise nonnegativity of `(1 - γ • closedLoopTransitionMatrix a b μ)⁻¹` whenever
`0 ≤ γ` and `γ * (a + b * μ i)^2 < 1` for `i = 0, 1`. -/
theorem inv_one_sub_transitionMatrix_nonneg {a b γ : ℝ} (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (i j : Fin 2) :
    0 ≤ (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹ i j := by
  have hdet_pos : 0 < transitionDet a b γ μ := transitionDet_pos hγ0 ha0 ha1
  have hp_le (z : ℝ) : (max 0 z) ^ 2 ≤ z ^ 2 := by
    rcases le_total 0 z with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
  rw [inv_one_sub_transitionMatrix_apply hγ0 ha0 ha1]
  fin_cases i <;> fin_cases j
  · exact div_nonneg (by have := hp_le (a + b * μ 1); nlinarith) hdet_pos.le
  · exact div_nonneg (mul_nonneg hγ0 (sq_nonneg _)) hdet_pos.le
  · exact div_nonneg (mul_nonneg hγ0 (sq_nonneg _)) hdet_pos.le
  · exact div_nonneg (by have := hp_le (a + b * μ 0); nlinarith) hdet_pos.le

/-- General row-sum bound `‖(I - γ A(μ))⁻¹‖_∞ ≤ (1 - γ * M^2)⁻¹` whenever
`0 ≤ γ`, `γ * M^2 < 1`, and `(a + b * μ i)^2 ≤ M^2` for `i = 0, 1`. -/
theorem inv_one_sub_transitionMatrix_row_sum_le_of_sq_le {a b γ M : ℝ} (hγ0 : 0 ≤ γ)
    (hd₀ : 0 < 1 - γ * M ^ 2) {μ : EuclideanSpace ℝ (Fin 2)}
    (ha0 : (a + b * μ 0) ^ 2 ≤ M ^ 2) (ha1 : (a + b * μ 1) ^ 2 ≤ M ^ 2) (i : Fin 2) :
    (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹ i 0 +
      (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹ i 1 ≤ (1 - γ * M ^ 2)⁻¹ := by
  have ha0_lt : γ * (a + b * μ 0) ^ 2 < 1 := by
    have h : γ * (a + b * μ 0) ^ 2 ≤ γ * M ^ 2 := mul_le_mul_of_nonneg_left ha0 hγ0; linarith
  have ha1_lt : γ * (a + b * μ 1) ^ 2 < 1 := by
    have h : γ * (a + b * μ 1) ^ 2 ≤ γ * M ^ 2 := mul_le_mul_of_nonneg_left ha1 hγ0; linarith
  have hdet_pos : 0 < transitionDet a b γ μ := transitionDet_pos hγ0 ha0_lt ha1_lt
  have hdet_ge := det_one_sub_transitionMatrix_ge_mul hγ0 hd₀ ha0 ha1
  dsimp only at hdet_ge
  rw [inv_one_sub_transitionMatrix_apply hγ0 ha0_lt ha1_lt i 0,
    inv_one_sub_transitionMatrix_apply hγ0 ha0_lt ha1_lt i 1]
  fin_cases i
  · rw [← add_div, div_le_iff₀ hdet_pos, inv_mul_eq_div, le_div_iff₀ hd₀]; linarith [hdet_ge.1]
  · rw [← add_div, div_le_iff₀ hdet_pos, inv_mul_eq_div, le_div_iff₀ hd₀]; linarith [hdet_ge.2]

/-- Uniform row-sum bound `‖(I - γ A(μ))⁻¹‖_∞ ≤ (1 - γ * (1 - δ / 2)^2)⁻¹` for every
`μ ∈ safeSet a b δ` (Eq. `eq_neumann`). -/
theorem inv_one_sub_transitionMatrix_row_sum_le {a b γ δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ2 : δ < 2) {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ)
    (i : Fin 2) :
    (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹ i 0 +
      (1 - γ • closedLoopTransitionMatrix a b μ)⁻¹ i 1 ≤
      (1 - γ * (1 - δ / 2) ^ 2)⁻¹ := by
  obtain ⟨hd₀, ha0, ha1⟩ := safeSet_sq_le hγ0 hγ1 hδ0 hδ2 hμ
  exact inv_one_sub_transitionMatrix_row_sum_le_of_sq_le hγ0 hd₀ ha0 ha1 i

/-- Stage-cost vector `f(μ) = (q + r * K₁^2, q + r * K₂^2)`. -/
def stageCostVec (q r : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![q + r * μ 0 ^ 2, q + r * μ 1 ^ 2]

/-- Defining formula for `stageCostVec`. -/
theorem stageCostVec_def (q r : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    stageCostVec q r μ = ![q + r * μ 0 ^ 2, q + r * μ 1 ^ 2] := rfl

/-- Entry `0` of `stageCostVec`. -/
@[simp, grind =]
theorem stageCostVec_zero (q r : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    stageCostVec q r μ 0 = q + r * μ 0 ^ 2 := rfl

/-- Entry `1` of `stageCostVec`. -/
@[simp, grind =]
theorem stageCostVec_one (q r : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    stageCostVec q r μ 1 = q + r * μ 1 ^ 2 := rfl

/-- Closed-form positive-half-line quadratic value coefficient `P_{1,μ}` (`x₀ ≥ 0`). -/
def valueCoeff1 (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let a₁ := a + b * μ 0
  let a₂ := a + b * μ 1
  let f₁ := q + r * μ 0 ^ 2
  let f₂ := q + r * μ 1 ^ 2
  if 0 ≤ a₁ then
    f₁ / (1 - γ * a₁ ^ 2)
  else if 0 ≤ a₂ then
    f₁ + γ * f₂ * a₁ ^ 2 / (1 - γ * a₂ ^ 2)
  else
    (f₁ + γ * a₁ ^ 2 * f₂) / (1 - γ ^ 2 * a₁ ^ 2 * a₂ ^ 2)

/-- Closed-form negative-half-line quadratic value coefficient `P_{2,μ}` (`x₀ < 0`). -/
def valueCoeff2 (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let a₁ := a + b * μ 0
  let a₂ := a + b * μ 1
  let f₁ := q + r * μ 0 ^ 2
  let f₂ := q + r * μ 1 ^ 2
  if 0 ≤ a₂ then
    f₂ / (1 - γ * a₂ ^ 2)
  else if 0 ≤ a₁ then
    f₂ + γ * f₁ * a₂ ^ 2 / (1 - γ * a₁ ^ 2)
  else
    (f₂ + γ * a₂ ^ 2 * f₁) / (1 - γ ^ 2 * a₁ ^ 2 * a₂ ^ 2)

/-- Defining formula for `valueCoeff1`. -/
theorem valueCoeff1_def (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    valueCoeff1 a b q r γ μ =
      if 0 ≤ a + b * μ 0 then
        (q + r * μ 0 ^ 2) / (1 - γ * (a + b * μ 0) ^ 2)
      else if 0 ≤ a + b * μ 1 then
        (q + r * μ 0 ^ 2) + γ * (q + r * μ 1 ^ 2) * (a + b * μ 0) ^ 2 /
          (1 - γ * (a + b * μ 1) ^ 2)
      else
        ((q + r * μ 0 ^ 2) + γ * (a + b * μ 0) ^ 2 * (q + r * μ 1 ^ 2)) /
          (1 - γ ^ 2 * (a + b * μ 0) ^ 2 * (a + b * μ 1) ^ 2) := rfl

/-- Defining formula for `valueCoeff2`. -/
theorem valueCoeff2_def (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    valueCoeff2 a b q r γ μ =
      if 0 ≤ a + b * μ 1 then
        (q + r * μ 1 ^ 2) / (1 - γ * (a + b * μ 1) ^ 2)
      else if 0 ≤ a + b * μ 0 then
        (q + r * μ 1 ^ 2) + γ * (q + r * μ 0 ^ 2) * (a + b * μ 1) ^ 2 /
          (1 - γ * (a + b * μ 0) ^ 2)
      else
        ((q + r * μ 1 ^ 2) + γ * (a + b * μ 1) ^ 2 * (q + r * μ 0 ^ 2)) /
          (1 - γ ^ 2 * (a + b * μ 0) ^ 2 * (a + b * μ 1) ^ 2) := rfl

/-- Vector `[P_{1,μ}, P_{2,μ}] : Fin 2 → ℝ`. -/
def valueCoeffVec (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![valueCoeff1 a b q r γ μ, valueCoeff2 a b q r γ μ]

/-- Defining formula for `valueCoeffVec`. -/
theorem valueCoeffVec_def (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    valueCoeffVec a b q r γ μ = ![valueCoeff1 a b q r γ μ, valueCoeff2 a b q r γ μ] := rfl

/-- First coordinate of `valueCoeffVec`. -/
@[simp, grind =]
theorem valueCoeffVec_zero (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    valueCoeffVec a b q r γ μ 0 = valueCoeff1 a b q r γ μ := rfl

/-- Second coordinate of `valueCoeffVec`. -/
@[simp, grind =]
theorem valueCoeffVec_one (a b q r γ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    valueCoeffVec a b q r γ μ 1 = valueCoeff2 a b q r γ μ := rfl

/-- Private helper: component equations of `(1 - γ • A(μ)) *ᵥ P`. -/
private lemma sub_smul_transitionMatrix_mulVec_apply {a b γ : ℝ}
    (μ : EuclideanSpace ℝ (Fin 2)) (P : Fin 2 → ℝ) :
    ((1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ P) 0 =
        P 0 - γ * ((if 0 ≤ a + b * μ 0 then (a + b * μ 0) ^ 2 else 0) * P 0 +
          (if a + b * μ 0 < 0 then (a + b * μ 0) ^ 2 else 0) * P 1) ∧
      ((1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ P) 1 =
        P 1 - γ * ((if a + b * μ 1 < 0 then (a + b * μ 1) ^ 2 else 0) * P 0 +
          (if 0 ≤ a + b * μ 1 then (a + b * μ 1) ^ 2 else 0) * P 1) := by
  have hmul (i : Fin 2) :
      ((1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ P) i =
        P i - γ * (closedLoopTransitionMatrix a b μ i 0 * P 0 +
          closedLoopTransitionMatrix a b μ i 1 * P 1) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · rw [hmul 0, closedLoopTransitionMatrix_apply, closedLoopTransitionMatrix_apply]
  · rw [hmul 1, closedLoopTransitionMatrix_apply, closedLoopTransitionMatrix_apply]

/-- **Linear system characterization (Lemma 1)**: `(I - γ A(μ)) P(μ) = f(μ)` whenever
`γ * (a + b * μ i)^2 < 1` for `i = 0, 1` (with `0 ≤ γ`). -/
theorem valueCoeffVec_mulVec_eq {a b q r γ : ℝ} {μ : EuclideanSpace ℝ (Fin 2)}
    (hγ0 : 0 ≤ γ) (ha0 : γ * (a + b * μ 0) ^ 2 < 1) (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    (1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ valueCoeffVec a b q r γ μ =
      stageCostVec q r μ := by
  set a₁ := a + b * μ 0
  set a₂ := a + b * μ 1
  set f₁ := q + r * μ 0 ^ 2
  set f₂ := q + r * μ 1 ^ 2
  have ha₁ : a + b * μ 0 = a₁ := rfl
  have ha₂ : a + b * μ 1 = a₂ := rfl
  have hd0 : 1 - γ * a₁ ^ 2 ≠ 0 := by linarith
  have hd1 : 1 - γ * a₂ ^ 2 ≠ 0 := by linarith
  have ha01_lt : γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 < 1 := by
    have hnn1 : 0 ≤ γ * a₂ ^ 2 := mul_nonneg hγ0 (sq_nonneg _)
    calc
      γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 = (γ * a₁ ^ 2) * (γ * a₂ ^ 2) := by ring
      _ ≤ 1 * (γ * a₂ ^ 2) := mul_le_mul_of_nonneg_right ha0.le hnn1
      _ < 1 := by linarith
  have hd2 : 1 - γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 ≠ 0 := by linarith
  have hcomp := sub_smul_transitionMatrix_mulVec_apply (a := a) (b := b) (γ := γ) μ
    (valueCoeffVec a b q r γ μ)
  have hv1 := valueCoeff1_def a b q r γ μ
  have hv2 := valueCoeff2_def a b q r γ μ
  rw [ha₁, ha₂] at hv1 hv2
  have hrow0 : ((1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ valueCoeffVec a b q r γ μ) 0 =
      stageCostVec q r μ 0 := by
    rw [hcomp.1, valueCoeffVec_zero, valueCoeffVec_one, stageCostVec_zero, ha₁, hv1, hv2]
    change (if 0 ≤ a₁ then f₁ / (1 - γ * a₁ ^ 2)
      else if 0 ≤ a₂ then f₁ + γ * f₂ * a₁ ^ 2 / (1 - γ * a₂ ^ 2)
      else (f₁ + γ * a₁ ^ 2 * f₂) / (1 - γ ^ 2 * a₁ ^ 2 * a₂ ^ 2)) -
      γ * ((if 0 ≤ a₁ then a₁ ^ 2 else 0) * _ + (if a₁ < 0 then a₁ ^ 2 else 0) * _) = f₁
    by_cases h1 : 0 ≤ a₁
    · have h1not : ¬ (a₁ < 0) := not_lt.mpr h1
      simp only [h1, h1not, ↓reduceIte, zero_mul, add_zero]
      field_simp [hd0]
      dsimp [f₁]
      ring
    · have h1lt : a₁ < 0 := not_le.mp h1
      simp only [h1, h1lt, ↓reduceIte, zero_mul, zero_add]
      by_cases h2 : 0 ≤ a₂
      · simp only [h2, ↓reduceIte]
        field_simp [hd1]
        ring
      · simp only [h2, ↓reduceIte]
        field_simp [hd2]
        ring
  have hrow1 : ((1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ valueCoeffVec a b q r γ μ) 1 =
      stageCostVec q r μ 1 := by
    rw [hcomp.2, valueCoeffVec_zero, valueCoeffVec_one, stageCostVec_one, ha₂, hv1, hv2]
    change (if 0 ≤ a₂ then f₂ / (1 - γ * a₂ ^ 2)
      else if 0 ≤ a₁ then f₂ + γ * f₁ * a₂ ^ 2 / (1 - γ * a₁ ^ 2)
      else (f₂ + γ * a₂ ^ 2 * f₁) / (1 - γ ^ 2 * a₁ ^ 2 * a₂ ^ 2)) -
      γ * ((if a₂ < 0 then a₂ ^ 2 else 0) * _ + (if 0 ≤ a₂ then a₂ ^ 2 else 0) * _) = f₂
    by_cases h2 : 0 ≤ a₂
    · have h2not : ¬ (a₂ < 0) := not_lt.mpr h2
      simp only [h2, h2not, ↓reduceIte, zero_mul, zero_add]
      field_simp [hd1]
      dsimp [f₂]
      ring
    · have h2lt : a₂ < 0 := not_le.mp h2
      simp only [h2, h2lt, ↓reduceIte, zero_mul, add_zero]
      by_cases h1 : 0 ≤ a₁
      · simp only [h1, ↓reduceIte]
        field_simp [hd0]
        ring
      · simp only [h1, ↓reduceIte]
        have hhd2 : 1 - γ ^ 2 * a₂ ^ 2 * a₁ ^ 2 ≠ 0 := by linarith
        field_simp [hd2, hhd2]
        ring
  ext i
  fin_cases i
  · exact hrow0
  · exact hrow1

/-- **Uniqueness of `(I - γ A(μ)) P = f(μ)` (Lemma 1)**: any `P : Fin 2 → ℝ` solving
`(I - γ A(μ)) P = f(μ)` equals `valueCoeffVec a b q r γ μ` whenever `γ ≥ 0` and
`γ * (a + b * μ i)^2 < 1`. -/
theorem valueCoeffVec_unique_of_mulVec_eq {a b q r γ : ℝ} {μ : EuclideanSpace ℝ (Fin 2)}
    (hγ0 : 0 ≤ γ) (ha0 : γ * (a + b * μ 0) ^ 2 < 1) (ha1 : γ * (a + b * μ 1) ^ 2 < 1)
    {P : Fin 2 → ℝ} (hP : (1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ P = stageCostVec q r μ) :
    P = valueCoeffVec a b q r γ μ := by
  have hQ := valueCoeffVec_mulVec_eq (q := q) (r := r) hγ0 ha0 ha1
  set D : Fin 2 → ℝ := P - valueCoeffVec a b q r γ μ
  have hD : (1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ D = 0 := by
    simp only [D, Matrix.mulVec_sub, hP, hQ, sub_self]
  set a₁ := a + b * μ 0
  set a₂ := a + b * μ 1
  have hcomp := sub_smul_transitionMatrix_mulVec_apply (a := a) (b := b) (γ := γ) μ D
  have hD0 : D 0 - γ * ((if 0 ≤ a₁ then a₁ ^ 2 else 0) * D 0 +
      (if a₁ < 0 then a₁ ^ 2 else 0) * D 1) = 0 := by
    rw [← hcomp.1]
    exact congrFun hD 0
  have hD1 : D 1 - γ * ((if a₂ < 0 then a₂ ^ 2 else 0) * D 0 +
      (if 0 ≤ a₂ then a₂ ^ 2 else 0) * D 1) = 0 := by
    rw [← hcomp.2]
    exact congrFun hD 1
  have ha01_lt : γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 < 1 := by
    have hnn1 : 0 ≤ γ * a₂ ^ 2 := mul_nonneg hγ0 (sq_nonneg _)
    calc
      γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 = (γ * a₁ ^ 2) * (γ * a₂ ^ 2) := by ring
      _ ≤ 1 * (γ * a₂ ^ 2) := mul_le_mul_of_nonneg_right ha0.le hnn1
      _ < 1 := by linarith
  have hdz : D 0 = 0 ∧ D 1 = 0 := by
    by_cases h1 : 0 ≤ a₁ <;> by_cases h2 : 0 ≤ a₂
    · simp only [h1, h2, ↓reduceIte, not_lt.mpr h1, not_lt.mpr h2, zero_mul, add_zero, zero_add]
        at hD0 hD1
      exact ⟨(mul_eq_zero.mp (by linarith : (1 - γ * a₁ ^ 2) * D 0 = 0)).resolve_left (by linarith),
        (mul_eq_zero.mp (by linarith : (1 - γ * a₂ ^ 2) * D 1 = 0)).resolve_left (by linarith)⟩
    · have h2lt : a₂ < 0 := not_le.mp h2
      simp only [h1, h2, h2lt, ↓reduceIte, not_lt.mpr h1, zero_mul, add_zero] at hD0 hD1
      have hD0z : D 0 = 0 :=
        (mul_eq_zero.mp (by linarith : (1 - γ * a₁ ^ 2) * D 0 = 0)).resolve_left (by linarith)
      rw [hD0z, mul_zero, mul_zero, sub_zero] at hD1
      exact ⟨hD0z, hD1⟩
    · have h1lt : a₁ < 0 := not_le.mp h1
      simp only [h1, h2, h1lt, ↓reduceIte, not_lt.mpr h2, zero_mul, zero_add] at hD0 hD1
      have hD1z : D 1 = 0 :=
        (mul_eq_zero.mp (by linarith : (1 - γ * a₂ ^ 2) * D 1 = 0)).resolve_left (by linarith)
      rw [hD1z, mul_zero, mul_zero, sub_zero] at hD0
      exact ⟨hD0, hD1z⟩
    · have h1lt : a₁ < 0 := not_le.mp h1
      have h2lt : a₂ < 0 := not_le.mp h2
      simp only [h1, h2, h1lt, h2lt, ↓reduceIte, zero_mul, add_zero, zero_add] at hD0 hD1
      have hD0eq : D 0 = γ * a₁ ^ 2 * D 1 := by linarith
      have hD1eq : D 1 = γ * a₂ ^ 2 * D 0 := by linarith
      have hprod : (1 - γ ^ 2 * a₁ ^ 2 * a₂ ^ 2) * D 0 = 0 := by
        calc
          (1 - γ ^ 2 * a₁ ^ 2 * a₂ ^ 2) * D 0
              = D 0 - γ * a₁ ^ 2 * (γ * a₂ ^ 2 * D 0) := by ring
          _ = D 0 - γ * a₁ ^ 2 * D 1 := by rw [← hD1eq]
          _ = 0 := by rw [← hD0eq, sub_self]
      have hD0z : D 0 = 0 := (mul_eq_zero.mp hprod).resolve_left (by linarith)
      rw [hD0z, mul_zero] at hD1eq
      exact ⟨hD0z, hD1eq⟩
  ext i
  fin_cases i
  · exact sub_eq_zero.mp hdz.1
  · exact sub_eq_zero.mp hdz.2

/-- Private helper: stage cost of `twoGainPolicy μ` at `x`. -/
private lemma stageCost_twoGainPolicy_eq {q r : ℝ} (μ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    q * x ^ 2 + r * twoGainPolicy μ x ^ 2 =
      (if 0 ≤ x then stageCostVec q r μ 0 else stageCostVec q r μ 1) * x ^ 2 := by
  rw [twoGainPolicy_def]
  split_ifs <;> simp only [stageCostVec_zero, stageCostVec_one] <;> ring

/-- Private helper: one-step quadratic-value Bellman identity for `valueCoeff1, valueCoeff2`. -/
private lemma bellman_quad_twoGainPolicy {a b q r γ : ℝ} {μ : EuclideanSpace ℝ (Fin 2)}
    (hγ0 : 0 ≤ γ) (ha0 : γ * (a + b * μ 0) ^ 2 < 1) (ha1 : γ * (a + b * μ 1) ^ 2 < 1)
    (x : ℝ) :
    (if 0 ≤ x then valueCoeff1 a b q r γ μ else valueCoeff2 a b q r γ μ) * x ^ 2 =
      (q * x ^ 2 + r * twoGainPolicy μ x ^ 2) +
        γ * ((if 0 ≤ closedLoopNext a b (twoGainPolicy μ) x then valueCoeff1 a b q r γ μ
          else valueCoeff2 a b q r γ μ) * (closedLoopNext a b (twoGainPolicy μ) x) ^ 2) := by
  have hsys := valueCoeffVec_mulVec_eq (q := q) (r := r) hγ0 ha0 ha1
  have hcomp := sub_smul_transitionMatrix_mulVec_apply (a := a) (b := b) (γ := γ) μ
    (valueCoeffVec a b q r γ μ)
  set P₁ := valueCoeff1 a b q r γ μ
  set P₂ := valueCoeff2 a b q r γ μ
  set a₁ := a + b * μ 0
  set a₂ := a + b * μ 1
  have hrow0 : P₁ - γ * ((if 0 ≤ a₁ then a₁ ^ 2 else 0) * P₁ +
      (if a₁ < 0 then a₁ ^ 2 else 0) * P₂) = q + r * μ 0 ^ 2 := by
    have h0 := congrFun hsys 0
    rw [hcomp.1, stageCostVec_zero] at h0
    exact h0
  have hrow1 : P₂ - γ * ((if a₂ < 0 then a₂ ^ 2 else 0) * P₁ +
      (if 0 ≤ a₂ then a₂ ^ 2 else 0) * P₂) = q + r * μ 1 ^ 2 := by
    have h1 := congrFun hsys 1
    rw [hcomp.2, stageCostVec_one] at h1
    exact h1
  rw [stageCost_twoGainPolicy_eq, closedLoopNext_def, twoGainPolicy_def]
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · have hxnot : ¬ (0 ≤ x) := not_le.mpr hxneg
    have hstep : a * x + b * (μ 1 * x) = a₂ * x := by ring
    simp only [hxnot, ↓reduceIte, hstep]
    by_cases ha2 : 0 ≤ a₂
    · have ha2x : a₂ * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha2 hxneg.le
      rcases eq_or_lt_of_le ha2x with h0 | hlt
      · have hmul0 : a₂ = 0 := (mul_eq_zero.mp h0).resolve_right hxneg.ne
        rw [ite_eq_left_iff.2 (fun hn ↦ absurd h0.ge hn), stageCostVec_one]
        simp only [hmul0, lt_self_iff_false, ↓reduceIte, le_refl, zero_pow two_ne_zero, zero_mul,
          zero_add, mul_zero, sub_zero] at hrow1 ⊢
        rw [hrow1]
        ring
      · have hnot : ¬ (0 ≤ a₂ * x) := not_le.mpr hlt
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnot), stageCostVec_one]
        simp only [not_lt.mpr ha2, ↓reduceIte, ha2, zero_mul, zero_add] at hrow1
        have hP2 : P₂ = q + r * μ 1 ^ 2 + γ * (a₂ ^ 2 * P₂) := eq_add_of_sub_eq hrow1
        calc
          P₂ * x ^ 2 = (q + r * μ 1 ^ 2 + γ * (a₂ ^ 2 * P₂)) * x ^ 2 :=
            congrArg (· * x ^ 2) hP2
          _ = (q + r * μ 1 ^ 2) * x ^ 2 + γ * (P₂ * (a₂ * x) ^ 2) := by ring
    · have ha2lt : a₂ < 0 := not_le.mp ha2
      have ha2x : 0 < a₂ * x := mul_pos_of_neg_of_neg ha2lt hxneg
      rw [ite_eq_left_iff.2 (fun hn ↦ absurd ha2x.le hn), stageCostVec_one]
      simp only [ha2lt, ↓reduceIte, ha2, zero_mul, add_zero] at hrow1
      have hP2 : P₂ = q + r * μ 1 ^ 2 + γ * (a₂ ^ 2 * P₁) := eq_add_of_sub_eq hrow1
      calc
        P₂ * x ^ 2 = (q + r * μ 1 ^ 2 + γ * (a₂ ^ 2 * P₁)) * x ^ 2 :=
          congrArg (· * x ^ 2) hP2
        _ = (q + r * μ 1 ^ 2) * x ^ 2 + γ * (P₁ * (a₂ * x) ^ 2) := by ring
  · simp
  · have hstep : a * x + b * (μ 0 * x) = a₁ * x := by ring
    simp only [hxpos.le, ↓reduceIte, hstep, stageCostVec_zero]
    by_cases ha1 : 0 ≤ a₁
    · have ha1x : 0 ≤ a₁ * x := mul_nonneg ha1 hxpos.le
      rw [ite_eq_left_iff.2 (fun hn ↦ absurd ha1x hn)]
      simp only [ha1, ↓reduceIte, not_lt.mpr ha1, zero_mul, add_zero] at hrow0
      have hP1 : P₁ = q + r * μ 0 ^ 2 + γ * (a₁ ^ 2 * P₁) := eq_add_of_sub_eq hrow0
      calc
        P₁ * x ^ 2 = (q + r * μ 0 ^ 2 + γ * (a₁ ^ 2 * P₁)) * x ^ 2 :=
          congrArg (· * x ^ 2) hP1
        _ = (q + r * μ 0 ^ 2) * x ^ 2 + γ * (P₁ * (a₁ * x) ^ 2) := by ring
    · have ha1lt : a₁ < 0 := not_le.mp ha1
      have ha1x : a₁ * x < 0 := mul_neg_of_neg_of_pos ha1lt hxpos
      rw [ite_eq_right_iff.2 (fun h ↦ absurd ha1x (not_lt.mpr h))]
      simp only [ha1, ↓reduceIte, ha1lt, zero_mul, zero_add] at hrow0
      have hP1 : P₁ = q + r * μ 0 ^ 2 + γ * (a₁ ^ 2 * P₂) := eq_add_of_sub_eq hrow0
      calc
        P₁ * x ^ 2 = (q + r * μ 0 ^ 2 + γ * (a₁ ^ 2 * P₂)) * x ^ 2 :=
          congrArg (· * x ^ 2) hP1
        _ = (q + r * μ 0 ^ 2) * x ^ 2 + γ * (P₂ * (a₁ * x) ^ 2) := by ring

/-- **Lemma 1 (`lemma_state_value_function`), state-value formula**: for every `μ` satisfying
`γ * (a + b * μ i)^2 < 1` (in particular every `μ ∈ safeSet a b δ` with `0 < γ < 1, 0 < δ < 2`),
`J_{μ}(x₀) = P_{1,μ} x₀^2` for `x₀ ≥ 0` and `P_{2,μ} x₀^2` for `x₀ < 0`. -/
theorem stateValue_twoGainPolicy {a b q r γ : ℝ} {μ : EuclideanSpace ℝ (Fin 2)}
    (hγ0 : 0 ≤ γ) (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (x₀ : ℝ) :
    stateValue a b q r γ (twoGainPolicy μ) x₀ =
      (if 0 ≤ x₀ then valueCoeff1 a b q r γ μ else valueCoeff2 a b q r γ μ) * x₀ ^ 2 := by
  let V : ℝ → ℝ := fun x ↦
    (if 0 ≤ x then valueCoeff1 a b q r γ μ else valueCoeff2 a b q r γ μ) * x ^ 2
  let x : ℕ → ℝ := fun t ↦ closedLoopTraj a b (twoGainPolicy μ) x₀ t
  let c : ℕ → ℝ := fun t ↦ q * x t ^ 2 + r * twoGainPolicy μ (x t) ^ 2
  have htel : ∀ N : ℕ,
      (∑ t ∈ Finset.range N, γ ^ t * c t) = V x₀ - γ ^ N * V (x N) := by
    intro N
    induction N with
    | zero => simp [V, x]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hbell := bellman_quad_twoGainPolicy (q := q) (r := r) hγ0 ha0 ha1 (x N)
      have hxsucc : x (N + 1) = closedLoopNext a b (twoGainPolicy μ) (x N) := by
        simp [x, closedLoopTraj_def, Function.iterate_succ_apply', closedLoopNext_def]
      change V x₀ - γ ^ N * V (x N) + γ ^ N * c N = V x₀ - γ ^ (N + 1) * V (x (N + 1))
      rw [hxsucc]
      have hbellV : V (x N) = c N + γ * V (closedLoopNext a b (twoGainPolicy μ) (x N)) := hbell
      rw [hbellV, pow_succ']
      ring
  set M := max |a + b * μ 0| |a + b * μ 1|
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hγM2 : γ * M ^ 2 < 1 := by
    rcases le_max_iff.mp (le_rfl : M ≤ max |a + b * μ 0| |a + b * μ 1|) with hM | hM
    · have heq : M = |a + b * μ 0| := le_antisymm hM (le_max_left _ _)
      rw [heq, sq_abs]
      exact ha0
    · have heq : M = |a + b * μ 1| := le_antisymm hM (le_max_right _ _)
      rw [heq, sq_abs]
      exact ha1
  set C := max |valueCoeff1 a b q r γ μ| |valueCoeff2 a b q r γ μ|
  have hV_bound : ∀ N : ℕ, ‖γ ^ N * V (x N)‖ ≤ (γ * M ^ 2) ^ N * (C * x₀ ^ 2) := fun N ↦ by
    have hV_le : |V (x N)| ≤ C * (x N) ^ 2 := by
      dsimp [V]
      rw [abs_mul, abs_sq]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hx_le : |x N| ≤ M ^ N * |x₀| :=
      abs_closedLoopTraj_twoGainPolicy_le (le_max_left _ _) (le_max_right _ _) x₀ N
    have hx2_le : (x N) ^ 2 ≤ (M ^ 2) ^ N * x₀ ^ 2 := by
      rw [← sq_abs (x N), ← sq_abs x₀]
      calc
        |x N| ^ 2 ≤ (M ^ N * |x₀|) ^ 2 := by gcongr
        _ = (M ^ 2) ^ N * |x₀| ^ 2 := by ring
    have hC0 : 0 ≤ C := le_max_of_le_left (abs_nonneg _)
    calc
      ‖γ ^ N * V (x N)‖ = γ ^ N * |V (x N)| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 N)]
      _ ≤ γ ^ N * (C * (x N) ^ 2) := by gcongr
      _ ≤ γ ^ N * (C * ((M ^ 2) ^ N * x₀ ^ 2)) := by gcongr
      _ = (γ * M ^ 2) ^ N * (C * x₀ ^ 2) := by rw [mul_pow]; ring
  have hV_lim : Tendsto (fun N : ℕ ↦ γ ^ N * V (x N)) atTop (nhds 0) := by
    have hgeo : Tendsto (fun N : ℕ ↦ (γ * M ^ 2) ^ N * (C * x₀ ^ 2)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hγM2).mul_const _
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hV_bound hgeo)
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, γ ^ t * c t) atTop (nhds (V x₀)) := by
    have hsub : Tendsto (fun N : ℕ ↦ V x₀ - γ ^ N * V (x N)) atTop (nhds (V x₀ - 0)) :=
      tendsto_const_nhds.sub hV_lim
    rw [sub_zero] at hsub
    exact hsub.congr (fun N ↦ (htel N).symm)
  have hc_bound : ∀ t : ℕ,
      ‖γ ^ t * c t‖ ≤ (γ * M ^ 2) ^ t * ((|q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2)) * x₀ ^ 2) :=
      fun t ↦ by
    have hxt2 : (x t) ^ 2 ≤ (M ^ 2) ^ t * x₀ ^ 2 := by
      have hx_le := abs_closedLoopTraj_twoGainPolicy_le
        (a := a) (b := b) (μ := μ) (le_max_left _ _) (le_max_right _ _) x₀ t
      rw [← sq_abs (x t), ← sq_abs x₀]
      calc
        |x t| ^ 2 ≤ (M ^ t * |x₀|) ^ 2 := by gcongr
        _ = (M ^ 2) ^ t * |x₀| ^ 2 := by ring
    have hc_le : |c t| ≤ (|q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2)) * (x t) ^ 2 := by
      dsimp [c]
      rw [twoGainPolicy_def]
      calc
        |q * x t ^ 2 + r * (if 0 ≤ x t then μ 0 * x t else μ 1 * x t) ^ 2|
            ≤ |q * x t ^ 2| + |r * (if 0 ≤ x t then μ 0 * x t else μ 1 * x t) ^ 2| :=
              abs_add_le _ _
        _ = |q| * x t ^ 2 + |r| * (if 0 ≤ x t then μ 0 * x t else μ 1 * x t) ^ 2 := by
            rw [abs_mul, abs_mul, abs_sq, abs_sq]
        _ ≤ |q| * x t ^ 2 + |r| * (max (μ 0 ^ 2) (μ 1 ^ 2) * x t ^ 2) := by
            gcongr
            split_ifs
            · rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
            · rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
        _ = (|q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2)) * x t ^ 2 := by ring
    have hk_nn : 0 ≤ |q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2) :=
      add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (le_max_of_le_left (sq_nonneg _)))
    calc
      ‖γ ^ t * c t‖ = γ ^ t * |c t| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
      _ ≤ γ ^ t * ((|q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2)) * x t ^ 2) := by gcongr
      _ ≤ γ ^ t * ((|q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2)) * ((M ^ 2) ^ t * x₀ ^ 2)) := by gcongr
      _ = (γ * M ^ 2) ^ t * ((|q| + |r| * max (μ 0 ^ 2) (μ 1 ^ 2)) * x₀ ^ 2) := by
          rw [mul_pow]; ring
  have hsumm : Summable (fun t : ℕ ↦ γ ^ t * c t) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hγM2).mul_right _)
      hc_bound
  rw [stateValue_def]
  exact tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hsum_lim

/-- **Lemma 1 (`lemma_state_value_function`), safe-set specialization**: for `μ ∈ safeSet a b δ`,
`stateValue` is piecewise quadratic with coefficients `valueCoeff1` and `valueCoeff2`. -/
theorem stateValue_twoGainPolicy_of_mem_safeSet {a b q r γ δ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) (x₀ : ℝ) :
    stateValue a b q r γ (twoGainPolicy μ) x₀ =
      (if 0 ≤ x₀ then valueCoeff1 a b q r γ μ else valueCoeff2 a b q r γ μ) * x₀ ^ 2 := by
  have hcontr := safeSet_contraction_lt_one hγ0 hγ1 hδ0 hδ2 hμ
  exact stateValue_twoGainPolicy hγ0 hcontr.1 hcontr.2 x₀

/-- **Lemma 1 (`lemma_state_value_function`), expected cost**: under
`HasInitialMoments ρ σ₁Sq σ₂Sq`,
`expectedCost a b q r γ ρ (twoGainPolicy μ) = σ₁Sq * P₁ + σ₂Sq * P₂`. -/
theorem expectedCost_twoGainPolicy {a b q r γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hγ0 : 0 ≤ γ)
    {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    expectedCost a b q r γ ρ (twoGainPolicy μ) =
      σ₁Sq * valueCoeff1 a b q r γ μ + σ₂Sq * valueCoeff2 a b q r γ μ := by
  rw [expectedCost_def]
  have hfn : stateValue a b q r γ (twoGainPolicy μ) =
      fun x : ℝ ↦ (if 0 ≤ x then valueCoeff1 a b q r γ μ else valueCoeff2 a b q r γ μ) * x ^ 2 :=
    funext (stateValue_twoGainPolicy hγ0 ha0 ha1)
  rw [hfn]
  have hi := hρ.integrable_sq
  have hunion : Ici (0 : ℝ) ∪ Iio (0 : ℝ) = univ := by
    ext x
    simp only [mem_union, mem_Ici, mem_Iio, mem_univ, iff_true]
    exact le_or_gt 0 x
  have hdisj : Disjoint (Ici (0 : ℝ)) (Iio 0) := by
    rw [Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    exact absurd (hx1.trans_lt hx2) (lt_irrefl 0)
  have hint_piece : Integrable
      (fun x : ℝ ↦ (if 0 ≤ x then valueCoeff1 a b q r γ μ else valueCoeff2 a b q r γ μ) * x ^ 2)
      ρ := by
    refine Integrable.mono' (hi.const_mul (max |valueCoeff1 a b q r γ μ| |valueCoeff2 a b q r γ μ|))
      ?_ (Eventually.of_forall fun x ↦ ?_)
    · have hmeas : Measurable (fun x : ℝ ↦ if 0 ≤ x then valueCoeff1 a b q r γ μ
          else valueCoeff2 a b q r γ μ) :=
        Measurable.ite measurableSet_Ici measurable_const measurable_const
      exact (hmeas.mul (continuous_pow 2).measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_sq]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg x)
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
  rw [← setIntegral_univ, ← hunion,
    setIntegral_union hdisj measurableSet_Iio hint_piece.integrableOn hint_piece.integrableOn]
  have hpos_int :
      (∫ x in Ici (0 : ℝ),
          (if 0 ≤ x then valueCoeff1 a b q r γ μ else valueCoeff2 a b q r γ μ) * x ^ 2 ∂ρ) =
        valueCoeff1 a b q r γ μ * σ₁Sq := by
    rw [setIntegral_congr_fun measurableSet_Ici fun x hx ↦ by
      rw [ite_eq_left_iff.2 fun h ↦ absurd (mem_Ici.mp hx) h], integral_const_mul, hρ.2.2.1]
  have hneg_int :
      (∫ x in Iio (0 : ℝ),
          (if 0 ≤ x then valueCoeff1 a b q r γ μ else valueCoeff2 a b q r γ μ) * x ^ 2 ∂ρ) =
        valueCoeff2 a b q r γ μ * σ₂Sq := by
    rw [setIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
      rw [ite_eq_right_iff.2 fun h ↦ absurd (mem_Iio.mp hx) (not_lt.mpr h)],
      integral_const_mul, hρ.2.2.2]
  rw [hpos_int, hneg_int]
  ring

/-- **Lemma 1 (`lemma_state_value_function`), uniform bounds**: `q ≤ P₁, P₂` and on
`safeSet a b δ` we have `max P₁ P₂ ≤ maxValueBound a b q r γ δ`. -/
theorem valueCoeff_bounds {a b q r γ δ : ℝ} (hb : b ≠ 0) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    q ≤ valueCoeff1 a b q r γ μ ∧ q ≤ valueCoeff2 a b q r γ μ ∧
      valueCoeff1 a b q r γ μ ≤ maxValueBound a b q r γ δ ∧
      valueCoeff2 a b q r γ μ ≤ maxValueBound a b q r γ δ := by
  obtain ⟨hd_pos, ha₁2, ha₂2⟩ := safeSet_sq_le hγ0 hγ1 hδ0 hδ2 hμ
  set a₁ := a + b * μ 0
  set a₂ := a + b * μ 1
  set M := 1 - δ / 2
  have hd0_pos : 0 < 1 - γ * a₁ ^ 2 := by nlinarith
  have hd1_pos : 0 < 1 - γ * a₂ ^ 2 := by nlinarith
  have hd2_pos : 0 < 1 - γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 := by
    have h1 : γ * a₁ ^ 2 < 1 := by linarith
    have h2 : γ * a₂ ^ 2 < 1 := by linarith
    have hprod : γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 = (γ * a₁ ^ 2) * (γ * a₂ ^ 2) := by ring
    nlinarith [mul_nonneg hγ0 (sq_nonneg a₁), mul_nonneg hγ0 (sq_nonneg a₂)]
  have hK := abs_gain_le_maxGainBound hb hμ
  have hf₁_ge : q ≤ q + r * μ 0 ^ 2 := le_add_of_nonneg_right (mul_nonneg hr (sq_nonneg _))
  have hf₂_ge : q ≤ q + r * μ 1 ^ 2 := le_add_of_nonneg_right (mul_nonneg hr (sq_nonneg _))
  have hf₁_le : q + r * μ 0 ^ 2 ≤ maxStageCost a b q r δ := by
    rw [maxStageCost_def, ← sq_abs (μ 0)]
    gcongr; exact hK.1
  have hf₂_le : q + r * μ 1 ^ 2 ≤ maxStageCost a b q r δ := by
    rw [maxStageCost_def, ← sq_abs (μ 1)]
    gcongr; exact hK.2
  have hφ0 : 0 ≤ maxStageCost a b q r δ := by rw [maxStageCost_def]; positivity
  have hmax_eq : maxValueBound a b q r γ δ = maxStageCost a b q r δ / (1 - γ * M ^ 2) := rfl
  have hlow (x d : ℝ) (hx : q ≤ x) (hd1 : 0 < d) (hd2 : d ≤ 1) : q ≤ x / d :=
    (le_div_iff₀ hd1).mpr (by nlinarith)
  have hupp_diag (f a_sq : ℝ) (hf : f ≤ maxStageCost a b q r δ)
      (ha_le : a_sq ≤ M ^ 2) : f / (1 - γ * a_sq) ≤ maxValueBound a b q r γ δ := by
    rw [hmax_eq]; exact div_le_div₀ hφ0 hf hd_pos (by nlinarith)
  have hupp_chain (f₁ f₂ a_sq b_sq : ℝ) (hf₁ : f₁ ≤ maxStageCost a b q r δ)
      (hf₂ : f₂ ≤ maxStageCost a b q r δ) (ha0 : 0 ≤ a_sq) (ha_le : a_sq ≤ M ^ 2)
      (hb_le : b_sq ≤ M ^ 2) : f₁ + γ * f₂ * a_sq / (1 - γ * b_sq) ≤ maxValueBound a b q r γ δ := by
    have hstep1 : γ * f₂ * a_sq / (1 - γ * b_sq) ≤
        γ * maxStageCost a b q r δ * M ^ 2 / (1 - γ * M ^ 2) := by
      refine div_le_div₀ (by positivity) ?_ hd_pos (by nlinarith)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hf₂ hγ0) ha_le ha0 (by positivity)
    have hid : maxStageCost a b q r δ + γ * maxStageCost a b q r δ * M ^ 2 / (1 - γ * M ^ 2) =
        maxValueBound a b q r γ δ := by rw [hmax_eq]; field_simp [hd_pos.ne']; ring
    linarith
  have hupp_cross (f₁ f₂ a_sq b_sq : ℝ) (hf₁ : f₁ ≤ maxStageCost a b q r δ)
      (hf₂ : f₂ ≤ maxStageCost a b q r δ) (ha0 : 0 ≤ a_sq) (ha_le : a_sq ≤ M ^ 2)
      (hb0 : 0 ≤ b_sq) (hb_le : b_sq ≤ M ^ 2) :
      (f₁ + γ * a_sq * f₂) / (1 - γ ^ 2 * a_sq * b_sq) ≤ maxValueBound a b q r γ δ := by
    have hnum_le : f₁ + γ * a_sq * f₂ ≤ maxStageCost a b q r δ * (1 + γ * M ^ 2) := by
      have hterm : f₂ * (γ * a_sq) ≤ maxStageCost a b q r δ * (γ * M ^ 2) :=
        mul_le_mul hf₂ (mul_le_mul_of_nonneg_left ha_le hγ0) (mul_nonneg hγ0 ha0) hφ0
      linarith
    have hden_ge : (1 - γ * M ^ 2) * (1 + γ * M ^ 2) ≤ 1 - γ ^ 2 * a_sq * b_sq := by
      have hprod : (γ * a_sq) * (γ * b_sq) ≤ (γ * M ^ 2) * (γ * M ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha_le hγ0)
          (mul_le_mul_of_nonneg_left hb_le hγ0) (mul_nonneg hγ0 hb0) (by positivity)
      linarith
    have hpos_prod : 0 < (1 - γ * M ^ 2) * (1 + γ * M ^ 2) := mul_pos hd_pos (by positivity)
    have hcancel : (maxStageCost a b q r δ * (1 + γ * M ^ 2)) /
        ((1 - γ * M ^ 2) * (1 + γ * M ^ 2)) = maxValueBound a b q r γ δ := by
      rw [hmax_eq]; have hpos1 : (1 + γ * M ^ 2) ≠ 0 := by positivity
      field_simp [hd_pos.ne', hpos1]
    exact (div_le_div₀ (by positivity) hnum_le hpos_prod hden_ge).trans_eq hcancel
  have hf₁0 : 0 ≤ q + r * μ 0 ^ 2 := hq.trans hf₁_ge
  have hf₂0 : 0 ≤ q + r * μ 1 ^ 2 := hq.trans hf₂_ge
  have hd0_le1 : 1 - γ * a₁ ^ 2 ≤ 1 := by linarith [mul_nonneg hγ0 (sq_nonneg a₁)]
  have hd1_le1 : 1 - γ * a₂ ^ 2 ≤ 1 := by linarith [mul_nonneg hγ0 (sq_nonneg a₂)]
  have hd2_le1 : 1 - γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 ≤ 1 := by
    linarith [mul_nonneg (mul_nonneg (sq_nonneg γ) (sq_nonneg a₁)) (sq_nonneg a₂)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [valueCoeff1_def]
    split_ifs
    · exact hlow _ _ hf₁_ge hd0_pos hd0_le1
    · exact hf₁_ge.trans (le_add_of_nonneg_right (div_nonneg (by positivity) hd1_pos.le))
    · exact hlow _ _ (hf₁_ge.trans (le_add_of_nonneg_right (by positivity))) hd2_pos hd2_le1
  · rw [valueCoeff2_def]
    split_ifs
    · exact hlow _ _ hf₂_ge hd1_pos hd1_le1
    · exact hf₂_ge.trans (le_add_of_nonneg_right (div_nonneg (by positivity) hd0_pos.le))
    · exact hlow _ _ (hf₂_ge.trans (le_add_of_nonneg_right (by positivity))) hd2_pos hd2_le1
  · rw [valueCoeff1_def]
    split_ifs
    · exact hupp_diag _ _ hf₁_le ha₁2
    · exact hupp_chain _ _ _ _ hf₁_le hf₂_le (sq_nonneg _) ha₁2 ha₂2
    · exact hupp_cross _ _ _ _ hf₁_le hf₂_le (sq_nonneg _) ha₁2 (sq_nonneg _) ha₂2
  · rw [valueCoeff2_def]
    split_ifs
    · exact hupp_diag _ _ hf₂_le ha₂2
    · exact hupp_chain _ _ _ _ hf₂_le hf₁_le (sq_nonneg _) ha₂2 ha₁2
    · have hden_eq : (1 - γ ^ 2 * (a + b * μ 0) ^ 2 * (a + b * μ 1) ^ 2) =
          1 - γ ^ 2 * a₂ ^ 2 * a₁ ^ 2 := by
        change 1 - γ ^ 2 * a₁ ^ 2 * a₂ ^ 2 = 1 - γ ^ 2 * a₂ ^ 2 * a₁ ^ 2; ring
      rw [hden_eq]
      exact hupp_cross _ _ _ _ hf₂_le hf₁_le (sq_nonneg _) ha₂2 (sq_nonneg _) ha₁2

/-- **Bellman equation (`section_policy_level`)**: for any stabilizing two-gain policy with
`γ * (a + b * μ i)^2 < 1`, `J_μ(x) = q * x^2 + r * μ(x)^2 + γ * J_μ(a * x + b * μ(x))`. -/
theorem stateValue_bellman {a b q r γ : ℝ} {μ : EuclideanSpace ℝ (Fin 2)}
    (hγ0 : 0 ≤ γ) (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) (x : ℝ) :
    stateValue a b q r γ (twoGainPolicy μ) x =
      q * x ^ 2 + r * twoGainPolicy μ x ^ 2 +
        γ * stateValue a b q r γ (twoGainPolicy μ) (a * x + b * twoGainPolicy μ x) := by
  rw [stateValue_twoGainPolicy hγ0 ha0 ha1 x,
    stateValue_twoGainPolicy hγ0 ha0 ha1 (a * x + b * twoGainPolicy μ x)]
  exact bellman_quad_twoGainPolicy (a := a) (b := b) (q := q) (r := r) (γ := γ) hγ0 ha0 ha1 x

/-! ### Scalar discounted LQR Riccati coefficient and optimal linear controller -/

/-- Unique positive solution `P⋆` to the scalar discounted algebraic Riccati equation
`P⋆ = q + γ a^2 P⋆ - γ^2 a^2 b^2 (P⋆)^2 / (r + γ b^2 P⋆)`. -/
def riccatiCoeff (a b q r γ : ℝ) : ℝ :=
  let c₁ := r * (1 - γ * a ^ 2) - γ * b ^ 2 * q
  (-c₁ + Real.sqrt (c₁ ^ 2 + 4 * γ * b ^ 2 * q * r)) / (2 * γ * b ^ 2)

/-- Defining formula for `riccatiCoeff`. -/
theorem riccatiCoeff_def (a b q r γ : ℝ) :
    riccatiCoeff a b q r γ =
      (-(r * (1 - γ * a ^ 2) - γ * b ^ 2 * q) +
        Real.sqrt ((r * (1 - γ * a ^ 2) - γ * b ^ 2 * q) ^ 2 + 4 * γ * b ^ 2 * q * r)) /
        (2 * γ * b ^ 2) := rfl

/-- Optimal scalar LQR linear feedback gain `K⋆ = - γ a b P⋆ / (r + γ b^2 P⋆)`. -/
def optimalGain (a b q r γ : ℝ) : ℝ :=
  -(γ * a * b * riccatiCoeff a b q r γ) / (r + γ * b ^ 2 * riccatiCoeff a b q r γ)

/-- Defining formula for `optimalGain`. -/
theorem optimalGain_def (a b q r γ : ℝ) :
    optimalGain a b q r γ =
      -(γ * a * b * riccatiCoeff a b q r γ) / (r + γ * b ^ 2 * riccatiCoeff a b q r γ) := rfl

/-- Symmetric two-gain vector `μ⋆ = (K⋆, K⋆)` representing the optimal linear LQR policy. -/
def optimalTwoGain (a b q r γ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  twoGain (optimalGain a b q r γ) (optimalGain a b q r γ)

/-- Defining formula for `optimalTwoGain`. -/
theorem optimalTwoGain_def (a b q r γ : ℝ) :
    optimalTwoGain a b q r γ = twoGain (optimalGain a b q r γ) (optimalGain a b q r γ) := rfl

/-- Common baseline and optimum stability margin
`δ₀ = min (1 - |a + b * K₀|) (1 - |a + b * K⋆|)` from Eq. (`eq_delta_zero`). -/
def commonMargin (a b q r γ K₀ : ℝ) : ℝ :=
  min (1 - |a + b * K₀|) (1 - |a + b * optimalGain a b q r γ|)

/-- Defining formula for `commonMargin`. -/
theorem commonMargin_def (a b q r γ K₀ : ℝ) :
    commonMargin a b q r γ K₀ =
      min (1 - |a + b * K₀|) (1 - |a + b * optimalGain a b q r γ|) := rfl

/-- Positivity of `commonMargin a b q r γ K₀` under Assumption 1 (`|a + b * K₀| < 1` and
`|a + b * K⋆| < 1`). -/
theorem commonMargin_pos {a b q r γ K₀ : ℝ}
    (hK₀ : |a + b * K₀| < 1) (hopt : |a + b * optimalGain a b q r γ| < 1) :
    0 < commonMargin a b q r γ K₀ :=
  lt_min (sub_pos.mpr hK₀) (sub_pos.mpr hopt)

/-- Upper bound `commonMargin a b q r γ K₀ ≤ 1`. -/
theorem commonMargin_le_one (a b q r γ K₀ : ℝ) :
    commonMargin a b q r γ K₀ ≤ 1 := by
  rw [commonMargin_def]
  exact (min_le_left _ _).trans (sub_le_self _ (abs_nonneg _))

/-- Under Assumption 1 (`|a + b * K₀| ≤ 1 - δ₀`) and `δ ≤ δ₀`, the baseline linear policy
`twoGain K₀ K₀` belongs to `stabilizingSet a b δ`. -/
theorem baselineTwoGain_mem_stabilizingSet {a b K₀ δ δ₀ : ℝ}
    (hδ : δ ≤ δ₀) (hK₀ : |a + b * K₀| ≤ 1 - δ₀) :
    twoGain K₀ K₀ ∈ stabilizingSet a b δ := by
  have habs : |a + b * K₀| ≤ 1 - δ := hK₀.trans (by linarith)
  rw [mem_stabilizingSet, twoGain_apply_zero, twoGain_apply_one]
  exact ⟨habs, habs⟩

/-- For `δ ≤ commonMargin a b q r γ K₀`, the baseline linear policy `twoGain K₀ K₀` belongs
to `stabilizingSet a b δ`. -/
theorem baselineTwoGain_mem_stabilizingSet_of_le_commonMargin {a b q r γ K₀ δ : ℝ}
    (hδ : δ ≤ commonMargin a b q r γ K₀) :
    twoGain K₀ K₀ ∈ stabilizingSet a b δ := by
  have hle : commonMargin a b q r γ K₀ ≤ 1 - |a + b * K₀| := min_le_left _ _
  exact baselineTwoGain_mem_stabilizingSet hδ (by linarith)

/-- Positivity of `riccatiCoeff a b q r γ` when `b ≠ 0`, `q > 0`, `r > 0`, `γ > 0`. -/
theorem riccatiCoeff_pos {a b q r γ : ℝ} (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r) (hγ : 0 < γ) :
    0 < riccatiCoeff a b q r γ := by
  rw [riccatiCoeff_def]
  set c₁ := r * (1 - γ * a ^ 2) - γ * b ^ 2 * q
  have hden : 0 < 2 * γ * b ^ 2 := by positivity
  have hprod : 0 < 4 * γ * b ^ 2 * q * r := by positivity
  have hlt : |c₁| < Real.sqrt (c₁ ^ 2 + 4 * γ * b ^ 2 * q * r) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg c₁) (by linarith)
  have hnum : 0 < -c₁ + Real.sqrt (c₁ ^ 2 + 4 * γ * b ^ 2 * q * r) := by
    rw [neg_add_eq_sub]
    exact sub_pos.mpr (lt_of_le_of_lt (le_abs_self c₁) hlt)
  exact div_pos hnum hden

/-- Scalar discounted algebraic Riccati equation satisfied by `P⋆ = riccatiCoeff a b q r γ`. -/
theorem riccatiCoeff_eq {a b q r γ : ℝ} (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r) (hγ : 0 < γ) :
    riccatiCoeff a b q r γ =
      q + γ * a ^ 2 * r * riccatiCoeff a b q r γ /
        (r + γ * b ^ 2 * riccatiCoeff a b q r γ) := by
  set P := riccatiCoeff a b q r γ
  have hP : 0 < P := riccatiCoeff_pos (a := a) hb hq hr hγ
  have hden : r + γ * b ^ 2 * P ≠ 0 := by positivity
  set c₁ := r * (1 - γ * a ^ 2) - γ * b ^ 2 * q
  have hdisc : 0 ≤ c₁ ^ 2 + 4 * γ * b ^ 2 * q * r := by positivity
  have hquad : γ * b ^ 2 * P ^ 2 + c₁ * P - q * r = 0 := by
    have hPdef : P = (-c₁ + Real.sqrt (c₁ ^ 2 + 4 * γ * b ^ 2 * q * r)) / (2 * γ * b ^ 2) := rfl
    have h2 : 0 < 2 * γ * b ^ 2 := by positivity
    rw [hPdef]
    calc
      γ * b ^ 2 * ((-c₁ + Real.sqrt (c₁ ^ 2 + 4 * γ * b ^ 2 * q * r)) / (2 * γ * b ^ 2)) ^ 2 +
          c₁ * ((-c₁ + Real.sqrt (c₁ ^ 2 + 4 * γ * b ^ 2 * q * r)) / (2 * γ * b ^ 2)) - q * r
          = ((Real.sqrt (c₁ ^ 2 + 4 * γ * b ^ 2 * q * r)) ^ 2 - c₁ ^ 2 -
              4 * γ * b ^ 2 * q * r) / (4 * γ * b ^ 2) := by
            field_simp [h2.ne']
            ring
      _ = 0 := by
            rw [Real.sq_sqrt hdisc]
            ring
  have hrel : (r + γ * b ^ 2 * P) * P = q * (r + γ * b ^ 2 * P) + γ * a ^ 2 * r * P := by
    dsimp [c₁] at hquad
    linarith
  calc
    P = ((r + γ * b ^ 2 * P) * P) / (r + γ * b ^ 2 * P) :=
          (mul_div_cancel_left₀ P hden).symm
    _ = (q * (r + γ * b ^ 2 * P) + γ * a ^ 2 * r * P) / (r + γ * b ^ 2 * P) := by
          rw [hrel]
    _ = q + γ * a ^ 2 * r * P / (r + γ * b ^ 2 * P) := by
          field_simp [hden]

/-- Lower bound `q ≤ riccatiCoeff a b q r γ` on the scalar discounted Riccati coefficient. -/
theorem riccatiCoeff_ge_q {a b q r γ : ℝ}
    (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r) (hγ : 0 < γ) :
    q ≤ riccatiCoeff a b q r γ := by
  have hP := riccatiCoeff_pos (a := a) hb hq hr hγ
  have hric := riccatiCoeff_eq (a := a) hb hq hr hγ
  have hterm_nn : 0 ≤ γ * a ^ 2 * r * riccatiCoeff a b q r γ /
      (r + γ * b ^ 2 * riccatiCoeff a b q r γ) := by positivity
  linarith

/-- Closed-loop optimal gain identity `a + b * K⋆ = a * r / (r + γ * b^2 * P⋆)`. -/
theorem add_mul_optimalGain_eq {a b q r γ : ℝ} (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ : 0 < γ) :
    a + b * optimalGain a b q r γ =
      a * r / (r + γ * b ^ 2 * riccatiCoeff a b q r γ) := by
  have hP := riccatiCoeff_pos (a := a) hb hq hr hγ
  have hden : r + γ * b ^ 2 * riccatiCoeff a b q r γ ≠ 0 := by positivity
  rw [optimalGain_def]
  field_simp [hden]
  ring

/-- Under Assumption 1 (`|a + b * K⋆| ≤ 1 - δ₀`) and `δ ≤ δ₀`, the optimal linear LQR policy
`optimalTwoGain a b q r γ` belongs to `stabilizingSet a b δ` (and hence to `safeSet a b δ`). -/
theorem optimalTwoGain_mem_stabilizingSet {a b q r γ δ δ₀ : ℝ}
    (hδ : δ ≤ δ₀) (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀) :
    optimalTwoGain a b q r γ ∈ stabilizingSet a b δ := by
  have habs : |a + b * optimalGain a b q r γ| ≤ 1 - δ := hopt.trans (by linarith)
  rw [mem_stabilizingSet, optimalTwoGain_def, twoGain_apply_zero, twoGain_apply_one]
  exact ⟨habs, habs⟩

/-- For `δ ≤ commonMargin a b q r γ K₀`, the optimal linear LQR policy `optimalTwoGain a b q r γ`
belongs to `stabilizingSet a b δ`. -/
theorem optimalTwoGain_mem_stabilizingSet_of_le_commonMargin {a b q r γ K₀ δ : ℝ}
    (hδ : δ ≤ commonMargin a b q r γ K₀) :
    optimalTwoGain a b q r γ ∈ stabilizingSet a b δ := by
  have hle : commonMargin a b q r γ K₀ ≤ 1 - |a + b * optimalGain a b q r γ| := min_le_right _ _
  exact optimalTwoGain_mem_stabilizingSet hδ (by linarith)

private lemma riccati_optimal_quad_eq {a b q r γ : ℝ} (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ : 0 < γ) :
    q + r * optimalGain a b q r γ ^ 2 =
      riccatiCoeff a b q r γ * (1 - γ * (a + b * optimalGain a b q r γ) ^ 2) := by
  set P := riccatiCoeff a b q r γ
  set K := optimalGain a b q r γ
  have hP : 0 < P := riccatiCoeff_pos (a := a) hb hq hr hγ
  have hden : r + γ * b ^ 2 * P ≠ 0 := by positivity
  have hric : P = q + γ * a ^ 2 * r * P / (r + γ * b ^ 2 * P) := riccatiCoeff_eq hb hq hr hγ
  have haK : a + b * K = a * r / (r + γ * b ^ 2 * P) := add_mul_optimalGain_eq hb hq hr hγ
  have hKdef : K = -(γ * a * b * P) / (r + γ * b ^ 2 * P) := rfl
  have hrel : (r + γ * b ^ 2 * P) * P = q * (r + γ * b ^ 2 * P) + γ * a ^ 2 * r * P := by
    have hmul := congrArg (· * (r + γ * b ^ 2 * P)) hric
    rw [add_mul, div_mul_cancel₀ _ hden] at hmul
    linarith
  rw [haK, hKdef]
  field_simp [hden]
  calc
    q * (r + γ * b ^ 2 * P) ^ 2 + r * γ ^ 2 * a ^ 2 * b ^ 2 * P ^ 2
        = (q * (r + γ * b ^ 2 * P) + γ * a ^ 2 * r * P) * (r + γ * b ^ 2 * P) -
            P * r ^ 2 * γ * a ^ 2 := by ring
    _ = ((r + γ * b ^ 2 * P) * P) * (r + γ * b ^ 2 * P) - P * r ^ 2 * γ * a ^ 2 := by
          rw [← hrel]
    _ = P * ((r + γ * b ^ 2 * P) ^ 2 - r ^ 2 * γ * a ^ 2) := by ring

/-- At the optimal linear policy `μ⋆ = (K⋆, K⋆)`, both half-line value coefficients equal `P⋆`. -/
theorem valueCoeff_optimalTwoGain {a b q r γ : ℝ} (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ : 0 < γ) :
    valueCoeff1 a b q r γ (optimalTwoGain a b q r γ) = riccatiCoeff a b q r γ ∧
      valueCoeff2 a b q r γ (optimalTwoGain a b q r γ) = riccatiCoeff a b q r γ := by
  set P := riccatiCoeff a b q r γ
  set K := optimalGain a b q r γ
  have hP : 0 < P := riccatiCoeff_pos (a := a) hb hq hr hγ
  have hquad_id : q + r * K ^ 2 = P * (1 - γ * (a + b * K) ^ 2) :=
    riccati_optimal_quad_eq hb hq hr hγ
  have hd_pos : 0 < 1 - γ * (a + b * K) ^ 2 := by
    have hnum : 0 < q + r * K ^ 2 := by positivity
    rw [hquad_id] at hnum
    exact pos_of_mul_pos_right hnum hP.le
  have hdiag : (q + r * K ^ 2) / (1 - γ * (a + b * K) ^ 2) = P := by
    rw [hquad_id, mul_div_cancel_right₀ _ hd_pos.ne']
  have hcross : ((q + r * K ^ 2) + γ * (a + b * K) ^ 2 * (q + r * K ^ 2)) /
      (1 - γ ^ 2 * (a + b * K) ^ 2 * (a + b * K) ^ 2) = P := by
    have hd2 : 1 - γ ^ 2 * (a + b * K) ^ 2 * (a + b * K) ^ 2 ≠ 0 := by
      have hfac : 1 - γ ^ 2 * (a + b * K) ^ 2 * (a + b * K) ^ 2 =
          (1 - γ * (a + b * K) ^ 2) * (1 + γ * (a + b * K) ^ 2) := by ring
      rw [hfac]
      exact mul_ne_zero hd_pos.ne' (by positivity)
    rw [div_eq_iff hd2, hquad_id]
    ring
  rw [valueCoeff1_def, valueCoeff2_def, optimalTwoGain_def, twoGain_apply_zero, twoGain_apply_one]
  change (if 0 ≤ a + b * K then (q + r * K ^ 2) / (1 - γ * (a + b * K) ^ 2)
    else if 0 ≤ a + b * K then (q + r * K ^ 2) + γ * (q + r * K ^ 2) * (a + b * K) ^ 2 /
      (1 - γ * (a + b * K) ^ 2)
    else ((q + r * K ^ 2) + γ * (a + b * K) ^ 2 * (q + r * K ^ 2)) /
      (1 - γ ^ 2 * (a + b * K) ^ 2 * (a + b * K) ^ 2)) = P ∧
    (if 0 ≤ a + b * K then (q + r * K ^ 2) / (1 - γ * (a + b * K) ^ 2)
    else if 0 ≤ a + b * K then (q + r * K ^ 2) + γ * (q + r * K ^ 2) * (a + b * K) ^ 2 /
      (1 - γ * (a + b * K) ^ 2)
    else ((q + r * K ^ 2) + γ * (a + b * K) ^ 2 * (q + r * K ^ 2)) /
      (1 - γ ^ 2 * (a + b * K) ^ 2 * (a + b * K) ^ 2)) = P
  split_ifs
  · exact ⟨hdiag, hdiag⟩
  · exact ⟨hcross, hcross⟩

/-- Expected discounted cost of the optimal linear LQR policy `μ⋆ = (K⋆, K⋆)`:
`𝓙_ρ(μ⋆) = totalSecondMoment σ₁Sq σ₂Sq * riccatiCoeff a b q r γ`. -/
theorem expectedCost_optimalTwoGain {a b q r γ σ₁Sq σ₂Sq : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hopt : |a + b * optimalGain a b q r γ| < 1) :
    expectedCost a b q r γ ρ (twoGainPolicy (optimalTwoGain a b q r γ)) =
      totalSecondMoment σ₁Sq σ₂Sq * riccatiCoeff a b q r γ := by
  have ha0 : γ * (a + b * optimalTwoGain a b q r γ 0) ^ 2 < 1 := by
    rw [optimalTwoGain_def, twoGain_apply_zero]
    have hsq : (a + b * optimalGain a b q r γ) ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (a + b * optimalGain a b q r γ)]
    nlinarith [sq_nonneg (a + b * optimalGain a b q r γ)]
  have ha1 : γ * (a + b * optimalTwoGain a b q r γ 1) ^ 2 < 1 := by
    simpa [optimalTwoGain_def] using ha0
  rw [expectedCost_twoGainPolicy hρ hγ0.le ha0 ha1,
    (valueCoeff_optimalTwoGain hb hq hr hγ0).1, (valueCoeff_optimalTwoGain hb hq hr hγ0).2,
    totalSecondMoment_def]
  ring

/-- Margin-parameterized form of `expectedCost_optimalTwoGain` assuming
`0 < δ₀` and `|a + b * K⋆| ≤ 1 - δ₀`. -/
theorem expectedCost_optimalTwoGain_of_margin {a b q r γ σ₁Sq σ₂Sq δ₀ : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ₀ : 0 < δ₀)
    (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀) :
    expectedCost a b q r γ ρ (twoGainPolicy (optimalTwoGain a b q r γ)) =
      totalSecondMoment σ₁Sq σ₂Sq * riccatiCoeff a b q r γ :=
  expectedCost_optimalTwoGain hρ hb hq hr hγ0 hγ1 (by linarith)

/-- **Riccati completion-of-squares system (`section_policy_level`, line 322)**:
`(I - γ A(μ)) (P(μ) - P⋆ 1) = (r + γ b^2 P⋆) [(μ₀ - K⋆)^2, (μ₁ - K⋆)^2]ᵀ` whenever
`b ≠ 0`, `q, r, γ > 0`, and `γ * (a + b * μ i)^2 < 1` for `i = 0, 1`. -/
theorem one_sub_transitionMatrix_mulVec_sub_riccati {a b q r γ : ℝ} (hb : b ≠ 0)
    (hq : 0 < q) (hr : 0 < r) (hγ0 : 0 < γ) {μ : EuclideanSpace ℝ (Fin 2)}
    (ha0 : γ * (a + b * μ 0) ^ 2 < 1) (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    (1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ
        (fun i ↦ valueCoeffVec a b q r γ μ i - riccatiCoeff a b q r γ) =
      (r + γ * b ^ 2 * riccatiCoeff a b q r γ) •
        ![(μ 0 - optimalGain a b q r γ) ^ 2, (μ 1 - optimalGain a b q r γ) ^ 2] := by
  set P := riccatiCoeff a b q r γ
  set K := optimalGain a b q r γ
  have hP : 0 < P := riccatiCoeff_pos (a := a) hb hq hr hγ0
  have hden : r + γ * b ^ 2 * P ≠ 0 := by positivity
  have hK_rel : (r + γ * b ^ 2 * P) * K + γ * a * b * P = 0 := by
    rw [show K = -(γ * a * b * P) / (r + γ * b ^ 2 * P) from optimalGain_def a b q r γ,
      mul_div_cancel₀ _ hden]
    ring
  have hquad : q + r * K ^ 2 = P * (1 - γ * (a + b * K) ^ 2) :=
    riccati_optimal_quad_eq hb hq hr hγ0
  have hsq_id (z : ℝ) :
      (q + r * z ^ 2) - (P - γ * (a + b * z) ^ 2 * P) = (r + γ * b ^ 2 * P) * (z - K) ^ 2 := by
    calc
      (q + r * z ^ 2) - (P - γ * (a + b * z) ^ 2 * P)
          = (q + r * z ^ 2 + γ * (a + b * z) ^ 2 * P) -
              (q + r * K ^ 2 + γ * (a + b * K) ^ 2 * P) := by linarith
      _ = (r + γ * b ^ 2 * P) * (z - K) ^ 2 +
            2 * ((r + γ * b ^ 2 * P) * K + γ * a * b * P) * (z - K) := by ring
      _ = (r + γ * b ^ 2 * P) * (z - K) ^ 2 := by rw [hK_rel]; ring
  have hvec_sub : (fun i ↦ valueCoeffVec a b q r γ μ i - P) =
      valueCoeffVec a b q r γ μ - (fun _ ↦ P) := rfl
  rw [hvec_sub, Matrix.mulVec_sub, valueCoeffVec_mulVec_eq (q := q) (r := r) hγ0.le ha0 ha1]
  have hcomp := sub_smul_transitionMatrix_mulVec_apply (a := a) (b := b) (γ := γ) μ (fun _ ↦ P)
  have hconst0 : ((1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ (fun _ ↦ P)) 0 =
      P - γ * (a + b * μ 0) ^ 2 * P := by
    rw [hcomp.1]
    rcases le_or_gt 0 (a + b * μ 0) with h | h
    · simp [h, not_lt.mpr h]; ring
    · simp [not_le.mpr h, h]; ring
  have hconst1 : ((1 - γ • closedLoopTransitionMatrix a b μ) *ᵥ (fun _ ↦ P)) 1 =
      P - γ * (a + b * μ 1) ^ 2 * P := by
    rw [hcomp.2]
    rcases le_or_gt 0 (a + b * μ 1) with h | h
    · simp [h, not_lt.mpr h]; ring
    · simp [not_le.mpr h, h]; ring
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [stageCostVec_zero, hconst0]
    exact hsq_id (μ 0)
  · rw [stageCostVec_one, hconst1]
    exact hsq_id (μ 1)

/-- **Statewise Riccati lower bound (`section_policy_level`, line 322)**:
for every `μ` in the open stability domain `γ * (a + b * μ i)^2 < 1`,
`riccatiCoeff a b q r γ ≤ valueCoeff1 a b q r γ μ` and
`riccatiCoeff a b q r γ ≤ valueCoeff2 a b q r γ μ`. -/
theorem riccatiCoeff_le_valueCoeff {a b q r γ : ℝ} (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) {μ : EuclideanSpace ℝ (Fin 2)} (ha0 : γ * (a + b * μ 0) ^ 2 < 1)
    (ha1 : γ * (a + b * μ 1) ^ 2 < 1) :
    riccatiCoeff a b q r γ ≤ valueCoeff1 a b q r γ μ ∧
      riccatiCoeff a b q r γ ≤ valueCoeff2 a b q r γ μ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1 - γ • closedLoopTransitionMatrix a b μ
  let D : Fin 2 → ℝ := fun i ↦ valueCoeffVec a b q r γ μ i - riccatiCoeff a b q r γ
  let rhs : Fin 2 → ℝ := (r + γ * b ^ 2 * riccatiCoeff a b q r γ) •
    ![(μ 0 - optimalGain a b q r γ) ^ 2, (μ 1 - optimalGain a b q r γ) ^ 2]
  have hsys : M *ᵥ D = rhs :=
    one_sub_transitionMatrix_mulVec_sub_riccati hb hq hr hγ0 ha0 ha1
  have hunit : IsUnit M.det := by
    dsimp [M]
    rw [transitionDet_eq_det]
    exact (transitionDet_pos hγ0.le ha0 ha1).ne'.isUnit
  have hD : D = M⁻¹ *ᵥ rhs := by
    rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hMinv_nn := inv_one_sub_transitionMatrix_nonneg hγ0.le ha0 ha1
  have hP_pos := riccatiCoeff_pos (a := a) hb hq hr hγ0
  have hrhs_nn (j : Fin 2) : 0 ≤ rhs j := by
    fin_cases j
    · change 0 ≤ (r + γ * b ^ 2 * riccatiCoeff a b q r γ) * (μ 0 - optimalGain a b q r γ) ^ 2
      positivity
    · change 0 ≤ (r + γ * b ^ 2 * riccatiCoeff a b q r γ) * (μ 1 - optimalGain a b q r γ) ^ 2
      positivity
  have hD_nn (i : Fin 2) : 0 ≤ D i := by
    rw [hD, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_nonneg (hMinv_nn i 0) (hrhs_nn 0))
      (mul_nonneg (hMinv_nn i 1) (hrhs_nn 1))
  exact ⟨sub_nonneg.mp (hD_nn 0), sub_nonneg.mp (hD_nn 1)⟩

/-- Specialization of `riccatiCoeff_le_valueCoeff` to `μ ∈ safeSet a b δ`. -/
theorem riccatiCoeff_le_valueCoeff_of_mem_safeSet {a b q r γ δ : ℝ} (hb : b ≠ 0) (hq : 0 < q)
    (hr : 0 < r) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    riccatiCoeff a b q r γ ≤ valueCoeff1 a b q r γ μ ∧
      riccatiCoeff a b q r γ ≤ valueCoeff2 a b q r γ μ := by
  have hcontr := safeSet_contraction_lt_one hγ0.le hγ1 hδ0 hδ2 hμ
  exact riccatiCoeff_le_valueCoeff hb hq hr hγ0 hcontr.1 hcontr.2

/-- Strict upper bound `riccatiCoeff a b q r γ < maxValueBound a b q r γ δ` when
`|a + b * optimalGain a b q r γ| ≤ 1 - δ₀` and `0 < δ ≤ δ₀`. -/
theorem riccatiCoeff_lt_maxValueBound_of_le {a b q r γ δ δ₀ : ℝ}
    (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ : δ ≤ δ₀) (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀) :
    riccatiCoeff a b q r γ < maxValueBound a b q r γ δ := by
  set P := riccatiCoeff a b q r γ
  set K := optimalGain a b q r γ
  set M := 1 - δ / 2
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  have hδ₀_le1 : δ₀ ≤ 1 := by linarith [abs_nonneg (a + b * K)]
  have hM0 : 0 < M := by dsimp [M]; linarith
  have hM1 : M < 1 := by dsimp [M]; linarith
  have hM2_le : M ^ 2 ≤ 1 := by nlinarith
  have hd_pos : 0 < 1 - γ * M ^ 2 := by nlinarith
  have hlt_M : |a + b * K| < M := by
    have : 1 - δ₀ < 1 - δ / 2 := by linarith
    exact hopt.trans_lt this
  have hK_lt : |K| < maxGainBound a b δ := by
    rw [maxGainBound_def, lt_div_iff₀ hb_pos]
    calc
      |K| * |b| = |b * K| := by rw [mul_comm, abs_mul]
      _ = |(a + b * K) - a| := by ring_nf
      _ ≤ |a + b * K| + |a| := abs_sub _ _
      _ < M + |a| := by linarith
      _ = |a| + (1 - δ / 2) := by dsimp [M]; ring
  have hK2_lt : K ^ 2 < maxGainBound a b δ ^ 2 := by
    rw [← sq_abs K]
    exact sq_lt_sq' (by linarith [abs_nonneg K, hK_lt]) hK_lt
  have hnum_lt : q + r * K ^ 2 < maxStageCost a b q r δ := by
    rw [maxStageCost_def]
    linarith [mul_lt_mul_of_pos_left hK2_lt hr]
  have ha2_le : (a + b * K) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (a + b * K)]
    exact sq_le_sq' (by linarith [abs_nonneg (a + b * K)]) hlt_M.le
  have hden_ge : 1 - γ * M ^ 2 ≤ 1 - γ * (a + b * K) ^ 2 := by nlinarith
  have hdenK_pos : 0 < 1 - γ * (a + b * K) ^ 2 := lt_of_lt_of_le hd_pos hden_ge
  have hquad : q + r * K ^ 2 = P * (1 - γ * (a + b * K) ^ 2) :=
    riccati_optimal_quad_eq hb hq hr hγ0
  have hP_eq : P = (q + r * K ^ 2) / (1 - γ * (a + b * K) ^ 2) := by
    rw [hquad, mul_div_cancel_right₀ _ hdenK_pos.ne']
  have hφ_pos : 0 < maxStageCost a b q r δ := by
    have : 0 < q + r * K ^ 2 := by positivity
    linarith
  rw [hP_eq, maxValueBound_def]
  calc
    (q + r * K ^ 2) / (1 - γ * (a + b * K) ^ 2)
        < maxStageCost a b q r δ / (1 - γ * (a + b * K) ^ 2) :=
          div_lt_div_of_pos_right hnum_lt hdenK_pos
    _ ≤ maxStageCost a b q r δ / (1 - γ * M ^ 2) :=
          div_le_div_of_nonneg_left hφ_pos.le hd_pos hden_ge

/-- Strict upper bound `riccatiCoeff a b q r γ < maxValueBound a b q r γ δ` when
`|a + b * optimalGain a b q r γ| ≤ 1 - δ₀` and `0 < δ < δ₀`. -/
theorem riccatiCoeff_lt_maxValueBound {a b q r γ δ δ₀ : ℝ}
    (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ : δ < δ₀) (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀) :
    riccatiCoeff a b q r γ < maxValueBound a b q r γ δ :=
  riccatiCoeff_lt_maxValueBound_of_le hb hq hr hγ0 hγ1 hδ0 hδ.le hopt

end Papers.arxiv_2604_22138
