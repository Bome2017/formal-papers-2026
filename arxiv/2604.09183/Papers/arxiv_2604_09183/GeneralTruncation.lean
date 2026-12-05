module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Maria Cavallazzi, Miguel Pérez
   Cuadrado, Alfredo Pinelli, "Restoring Convergence Order in Explicit Runge-Kutta Integration
   of Hyperbolic PDE with Time-Dependent Boundary Conditions", arXiv:2604.09183 (v1),
   https://arxiv.org/abs/2604.09183. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09183.StencilFramework
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Explicit Runge–Kutta Boundary Truncation Theory

This module formalizes the general $s$-stage explicit Runge–Kutta boundary-overwrite truncation
theory of Cavallazzi, Pérez Cuadrado, and Pinelli (`arXiv:2604.09183v1`) in Lean with standard
axioms:

* Explicit Runge–Kutta stage recursion and one-step update with stagewise Dirichlet boundary
  overwrite (`rkBoundaryStages`, `rkBoundaryStep`), exact linearity in `(g, uₙ)`, finite-cone
  locality and supremum stability (`abs_rkBoundaryStep_le_of_cone_bound`,
  `abs_rkBoundaryStep_le_sup`), one-step local truncation error (`localTruncationError`), and cubic
  Taylor asymptotics of the stage boundary mismatch (`stageMismatch`,
  `stageMismatch_taylor_isBigO`).
* Tableau propagation scalars (`coeffP`, `coeffQ`, `coeffR`, `coeffS`), strict lower-triangular
  matrix action (`strictMatrixMulVec`), stage-order-2 defect (`stageDefect2`), recursive stage-error
  weights (`alphaCoeff`, `betaCoeff`), pure-polynomial quadratic truncation factor
  (`truncationQuadFactor`, `leadingTruncationCoeff`), universal identity `coeffR = 1 / 6` for
  explicit classical order-3 tableaux (`coeffR_eq_one_sixth_of_isExplicit_isOrderThree`), and exact
  polynomial advection wave identities for constant, linear, and quadratic traveling waves.
* Characteristic traveling-wave representation for $C^1$ solutions of $u_t + c\, u_x = 0$
  (`eq_travelingWave_of_advection_pde`), the sharp repaired $s$-stage boundary truncation theorem
  (`general_rk_boundary_truncation_isBigO`), and an explicit counterexample refuting the literal
  general truncation formula printed in the preprint (`paperTauFormula`,
  `thm_general_paper_formula_counterexample`).

## Main declarations

* `Papers.«arxiv-2604.09183».rkBoundaryStages`, `Papers.«arxiv-2604.09183».rkBoundaryStep`,
  `Papers.«arxiv-2604.09183».localTruncationError`, `Papers.«arxiv-2604.09183».stageMismatch`
* `Papers.«arxiv-2604.09183».coeffP`, `Papers.«arxiv-2604.09183».coeffQ`,
  `Papers.«arxiv-2604.09183».coeffR`, `Papers.«arxiv-2604.09183».coeffS`,
  `Papers.«arxiv-2604.09183».strictMatrixMulVec`, `Papers.«arxiv-2604.09183».stageDefect2`,
  `Papers.«arxiv-2604.09183».alphaCoeff`, `Papers.«arxiv-2604.09183».betaCoeff`,
  `Papers.«arxiv-2604.09183».truncationQuadFactor`,
  `Papers.«arxiv-2604.09183».leadingTruncationCoeff`
* `Papers.«arxiv-2604.09183».eq_travelingWave_of_advection_pde`,
  `Papers.«arxiv-2604.09183».general_rk_boundary_truncation_isBigO`,
  `Papers.«arxiv-2604.09183».paperTauFormula`,
  `Papers.«arxiv-2604.09183».thm_general_paper_formula_counterexample`

## Source correspondence

* `\label{eq:rk-stage-gen}`, `\label{eq:rk-update-gen}`, `\label{eq:stage-mismatch}`
  (`main.tex` lines 115–130): `rkBoundaryStages`, `rkBoundaryStep`,
  `localTruncationError`, `stageMismatch`, `stageMismatch_taylor_isBigO`.
* `\label{thm:general}`, `\label{eq:tau-general}`–`\label{eq:gamma-def}` (lines 142–210):
  `coeffP`, `coeffQ`, `coeffR`, `coeffS`, `strictMatrixMulVec`, `stageDefect2`, `alphaCoeff`,
  `betaCoeff`, `truncationQuadFactor`, `leadingTruncationCoeff`,
  `general_rk_boundary_truncation_isBigO`, `paperTauFormula`,
  `thm_general_paper_formula_counterexample`.
* `\label{cor:wso}` (lines 255–262, cubic tall-tree identity):
  `coeffR_eq_one_sixth_of_isExplicit_isOrderThree`.
-/

@[expose] public section

open scoped Topology Nat

namespace Papers.arxiv_2604_09183

/-! ### 1. Explicit RK Boundary-Overwrite Stages, Step, Stage Mismatch, and Stability -/

/-- Recursive explicit Runge–Kutta stage profiles `U^{(k)} : ℕ → ℝ` for the semi-discrete linear
advection equation $u_t + c\, u_x = 0$ with stagewise Dirichlet boundary overwrite
$U_0^{(k)} = g(t^n + c_k \Delta t)$ at inflow node `m = 0`. -/
noncomputable def rkBoundaryStages {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ : ℝ) (g : ℝ → ℝ) (uₙ : ℕ → ℝ) : Fin s → (ℕ → ℝ)
  | k => fun m ↦
    match m with
    | 0 => g (tₙ + T.nodes k * Δt)
    | m + 1 =>
      uₙ (m + 1) + Δt * ∑ j : Fin s,
        if _ : j.1 < k.1 then
          T.matrix k j * (-c * semiDiscreteDeriv w₁ w₂ Δx
            (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ j) (m + 1))
        else 0
termination_by k => k.1

theorem rkBoundaryStages_def {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ : ℝ) (g : ℝ → ℝ) (uₙ : ℕ → ℝ) (k : Fin s) (m : ℕ) :
    rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ k m =
      match m with
      | 0 => g (tₙ + T.nodes k * Δt)
      | m + 1 =>
        uₙ (m + 1) + Δt * ∑ j : Fin s,
          if j.1 < k.1 then
            T.matrix k j * (-c * semiDiscreteDeriv w₁ w₂ Δx
              (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ j) (m + 1))
          else 0 := by
  conv_lhs => rw [rkBoundaryStages]
  cases m <;> rfl

/-- Stagewise Dirichlet boundary overwrite $U_0^{(k)} = g(t^n + c_k \Delta t)$ at node `m = 0`. -/
@[simp, grind =]
theorem rkBoundaryStages_zero_node {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ : ℝ) (g : ℝ → ℝ) (uₙ : ℕ → ℝ) (k : Fin s) :
    rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ k 0 = g (tₙ + T.nodes k * Δt) := by
  rw [rkBoundaryStages_def]

/-- Interior and near-boundary stage recursion at `1 ≤ m`. -/
@[simp, grind =]
theorem rkBoundaryStages_pos_node {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ : ℝ) (g : ℝ → ℝ) (uₙ : ℕ → ℝ) (k : Fin s) {m : ℕ} (hm : 1 ≤ m) :
    rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ k m =
      uₙ m + Δt * ∑ j : Fin s,
        if j.1 < k.1 then
          T.matrix k j * (-c * semiDiscreteDeriv w₁ w₂ Δx
            (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ j) m)
        else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 n, rkBoundaryStages_def]

/-- One-step explicit Runge–Kutta update `u^{n+1} : ℕ → ℝ` with Dirichlet boundary overwrite
$u_0^{n+1} = g(t^n + \Delta t)$ at node `m = 0`. -/
noncomputable def rkBoundaryStep {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ : ℝ) (g : ℝ → ℝ) (uₙ : ℕ → ℝ) (m : ℕ) : ℝ :=
  match m with
  | 0 => g (tₙ + Δt)
  | m + 1 =>
    uₙ (m + 1) + Δt * ∑ k : Fin s,
      T.weights k * (-c * semiDiscreteDeriv w₁ w₂ Δx
        (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ k) (m + 1))

theorem rkBoundaryStep_def {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ : ℝ) (g : ℝ → ℝ) (uₙ : ℕ → ℝ) (m : ℕ) :
    rkBoundaryStep T c w₁ w₂ Δx Δt tₙ g uₙ m =
      match m with
      | 0 => g (tₙ + Δt)
      | m + 1 =>
        uₙ (m + 1) + Δt * ∑ k : Fin s,
          T.weights k * (-c * semiDiscreteDeriv w₁ w₂ Δx
            (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ k) (m + 1)) := rfl

@[simp, grind =]
theorem rkBoundaryStep_zero_node {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ : ℝ) (g : ℝ → ℝ) (uₙ : ℕ → ℝ) :
    rkBoundaryStep T c w₁ w₂ Δx Δt tₙ g uₙ 0 = g (tₙ + Δt) := rfl

@[simp, grind =]
theorem rkBoundaryStep_pos_node {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ : ℝ) (g : ℝ → ℝ) (uₙ : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    rkBoundaryStep T c w₁ w₂ Δx Δt tₙ g uₙ m =
      uₙ m + Δt * ∑ k : Fin s,
        T.weights k * (-c * semiDiscreteDeriv w₁ w₂ Δx
          (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ k) m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 n]; rfl

/-- Additivity of `rkBoundaryStages` in the boundary-and-initial-data pair `(g, uₙ)`. -/
theorem rkBoundaryStages_add {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ : ℝ) (g₁ g₂ : ℝ → ℝ) (u₁ u₂ : ℕ → ℝ) (k : Fin s) (m : ℕ) :
    rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ g₁ t + g₂ t) (fun j ↦ u₁ j + u₂ j) k m =
      rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g₁ u₁ k m +
        rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g₂ u₂ k m := by
  suffices hrec : ∀ n : ℕ, ∀ r : Fin s, r.1 = n → ∀ m : ℕ,
      rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ g₁ t + g₂ t) (fun j ↦ u₁ j + u₂ j) r m =
        rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g₁ u₁ r m +
          rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g₂ u₂ r m from hrec k.1 k rfl m
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr m; cases m with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      rw [rkBoundaryStages_pos_node _ _ _ _ _ _ _ _ _ _ hm1,
        rkBoundaryStages_pos_node _ _ _ _ _ _ _ _ _ _ hm1,
        rkBoundaryStages_pos_node _ _ _ _ _ _ _ _ _ _ hm1]
      have hcongr : ∀ j : Fin s,
          (if j.1 < r.1 then T.matrix r j * (-c * semiDiscreteDeriv w₁ w₂ Δx
            (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ g₁ t + g₂ t)
              (fun i ↦ u₁ i + u₂ i) j) (m + 1)) else 0) =
          (if j.1 < r.1 then T.matrix r j * (-c * semiDiscreteDeriv w₁ w₂ Δx
            (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g₁ u₁ j) (m + 1)) else 0) +
          (if j.1 < r.1 then T.matrix r j * (-c * semiDiscreteDeriv w₁ w₂ Δx
            (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g₂ u₂ j) (m + 1)) else 0) := fun j ↦ by
        by_cases hj : j.1 < r.1
        · simp only [hj, ↓reduceIte, funext (ih j.1 (hr ▸ hj) j rfl), semiDiscreteDeriv_add]; ring
        · simp [hj]
      simp_rw [hcongr, Finset.sum_add_distrib]; ring

/-- Scalar homogeneity of `rkBoundaryStages` in `(g, uₙ)`. -/
theorem rkBoundaryStages_const_mul {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ α : ℝ) (g : ℝ → ℝ) (uₙ : ℕ → ℝ) (k : Fin s) (m : ℕ) :
    rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ α * g t) (fun j ↦ α * uₙ j) k m =
      α * rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ k m := by
  suffices hrec : ∀ n : ℕ, ∀ r : Fin s, r.1 = n → ∀ m : ℕ,
      rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ α * g t) (fun j ↦ α * uₙ j) r m =
        α * rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ r m from hrec k.1 k rfl m
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr m; cases m with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      rw [rkBoundaryStages_pos_node _ _ _ _ _ _ _ _ _ _ hm1,
        rkBoundaryStages_pos_node _ _ _ _ _ _ _ _ _ _ hm1]
      have hcongr : ∀ j : Fin s,
          (if j.1 < r.1 then T.matrix r j * (-c * semiDiscreteDeriv w₁ w₂ Δx
            (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ α * g t)
              (fun i ↦ α * uₙ i) j) (m + 1)) else 0) =
          α * (if j.1 < r.1 then T.matrix r j * (-c * semiDiscreteDeriv w₁ w₂ Δx
            (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ j) (m + 1)) else 0) := fun j ↦ by
        by_cases hj : j.1 < r.1
        · simp only [hj, ↓reduceIte, funext (ih j.1 (hr ▸ hj) j rfl), semiDiscreteDeriv_const_mul]
          ring
        · simp [hj]
      simp_rw [hcongr, ← Finset.mul_sum]; ring

/-- Subtraction linearity of `rkBoundaryStages` in `(g, uₙ)`. -/
theorem rkBoundaryStages_sub {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ : ℝ) (g₁ g₂ : ℝ → ℝ) (u₁ u₂ : ℕ → ℝ) (k : Fin s) (m : ℕ) :
    rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ g₁ t - g₂ t) (fun j ↦ u₁ j - u₂ j) k m =
      rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g₁ u₁ k m -
        rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g₂ u₂ k m := by
  have hg : (fun t ↦ g₁ t - g₂ t) = fun t ↦ g₁ t + (-1 : ℝ) * g₂ t := by ext; ring
  have hu : (fun j ↦ u₁ j - u₂ j) = fun j ↦ u₁ j + (-1 : ℝ) * u₂ j := by ext; ring
  rw [hg, hu, rkBoundaryStages_add, rkBoundaryStages_const_mul]; ring

/-- Additivity of `rkBoundaryStep` in `(g, uₙ)`. -/
theorem rkBoundaryStep_add {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ : ℝ) (g₁ g₂ : ℝ → ℝ) (u₁ u₂ : ℕ → ℝ) (m : ℕ) :
    rkBoundaryStep T c w₁ w₂ Δx Δt tₙ (fun t ↦ g₁ t + g₂ t) (fun j ↦ u₁ j + u₂ j) m =
      rkBoundaryStep T c w₁ w₂ Δx Δt tₙ g₁ u₁ m +
        rkBoundaryStep T c w₁ w₂ Δx Δt tₙ g₂ u₂ m := by
  cases m with
  | zero => simp
  | succ m =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    rw [rkBoundaryStep_pos_node _ _ _ _ _ _ _ _ _ hm1,
      rkBoundaryStep_pos_node _ _ _ _ _ _ _ _ _ hm1, rkBoundaryStep_pos_node _ _ _ _ _ _ _ _ _ hm1]
    have hcongr : ∀ k : Fin s,
        T.weights k * (-c * semiDiscreteDeriv w₁ w₂ Δx
          (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ g₁ t + g₂ t) (fun j ↦ u₁ j + u₂ j) k)
            (m + 1)) =
        T.weights k * (-c * semiDiscreteDeriv w₁ w₂ Δx
          (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g₁ u₁ k) (m + 1)) +
        T.weights k * (-c * semiDiscreteDeriv w₁ w₂ Δx
          (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g₂ u₂ k) (m + 1)) := fun k ↦ by
      rw [funext (rkBoundaryStages_add T c w₁ w₂ Δx Δt tₙ g₁ g₂ u₁ u₂ k), semiDiscreteDeriv_add]
      ring
    simp_rw [hcongr, Finset.sum_add_distrib]; ring

/-- Scalar homogeneity of `rkBoundaryStep` in `(g, uₙ)`. -/
theorem rkBoundaryStep_const_mul {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ α : ℝ) (g : ℝ → ℝ) (uₙ : ℕ → ℝ) (m : ℕ) :
    rkBoundaryStep T c w₁ w₂ Δx Δt tₙ (fun t ↦ α * g t) (fun j ↦ α * uₙ j) m =
      α * rkBoundaryStep T c w₁ w₂ Δx Δt tₙ g uₙ m := by
  cases m with
  | zero => simp
  | succ m =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    rw [rkBoundaryStep_pos_node _ _ _ _ _ _ _ _ _ hm1,
      rkBoundaryStep_pos_node _ _ _ _ _ _ _ _ _ hm1]
    have hcongr : ∀ k : Fin s,
        T.weights k * (-c * semiDiscreteDeriv w₁ w₂ Δx
          (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ α * g t) (fun j ↦ α * uₙ j) k) (m + 1)) =
        α * (T.weights k * (-c * semiDiscreteDeriv w₁ w₂ Δx
          (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ k) (m + 1))) := fun k ↦ by
      rw [funext (rkBoundaryStages_const_mul T c w₁ w₂ Δx Δt tₙ α g uₙ k),
        semiDiscreteDeriv_const_mul]; ring
    simp_rw [hcongr, ← Finset.mul_sum]; ring

/-- Subtraction linearity of `rkBoundaryStep` in `(g, uₙ)`. -/
theorem rkBoundaryStep_sub {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ : ℝ) (g₁ g₂ : ℝ → ℝ) (u₁ u₂ : ℕ → ℝ) (m : ℕ) :
    rkBoundaryStep T c w₁ w₂ Δx Δt tₙ (fun t ↦ g₁ t - g₂ t) (fun j ↦ u₁ j - u₂ j) m =
      rkBoundaryStep T c w₁ w₂ Δx Δt tₙ g₁ u₁ m -
        rkBoundaryStep T c w₁ w₂ Δx Δt tₙ g₂ u₂ m := by
  have hg : (fun t ↦ g₁ t - g₂ t) = fun t ↦ g₁ t + (-1 : ℝ) * g₂ t := by ext; ring
  have hu : (fun j ↦ u₁ j - u₂ j) = fun j ↦ u₁ j + (-1 : ℝ) * u₂ j := by ext; ring
  rw [hg, hu, rkBoundaryStep_add, rkBoundaryStep_const_mul]; ring

/-- Combined $\ell^1$ stencil norm bounding `dimensionlessDeriv w₁ w₂` across all grid nodes. -/
noncomputable def stencilL1Norm (w₁ w₂ : Fin 5 → ℝ) : ℝ :=
  (∑ j : Fin 5, |w₁ j|) + (∑ j : Fin 5, |w₂ j|) + ∑ i : Fin 6, |upwind5Weights i|

theorem stencilL1Norm_nonneg (w₁ w₂ : Fin 5 → ℝ) : 0 ≤ stencilL1Norm w₁ w₂ := by
  unfold stencilL1Norm; positivity

private theorem abs_weighted_sum_le {ι : Type*} [Fintype ι] (α : ι → ℝ) {f : ι → ℝ} {B : ℝ}
    (hf : ∀ i, |f i| ≤ B) : |∑ i : ι, α i * f i| ≤ (∑ i : ι, |α i|) * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (Finset.sum_mul _ _ _).symm)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

private theorem abs_dimensionlessDeriv_le_of_cone (w₁ w₂ : Fin 5 → ℝ) {f : ℕ → ℝ} {m : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ j ≤ m + 3, |f j| ≤ B) :
    |dimensionlessDeriv w₁ w₂ f m| ≤ stencilL1Norm w₁ w₂ * B := by
  have hw1 : 0 ≤ ∑ j : Fin 5, |w₁ j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hw2 : 0 ≤ ∑ j : Fin 5, |w₂ j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hup : 0 ≤ ∑ i : Fin 6, |upwind5Weights i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases m with _ | _ | _ | k
  · simp only [dimensionlessDeriv_zero, abs_zero]; exact mul_nonneg (stencilL1Norm_nonneg w₁ w₂) hB
  · rw [dimensionlessDeriv_one, boundaryStencilRaw_def]
    exact (abs_weighted_sum_le w₁ fun j ↦ hf j.1 (by omega)).trans
      (by unfold stencilL1Norm; nlinarith)
  · rw [dimensionlessDeriv_two, boundaryStencilRaw_def]
    exact (abs_weighted_sum_le w₂ fun j ↦ hf j.1 (by omega)).trans
      (by unfold stencilL1Norm; nlinarith)
  · rw [dimensionlessDeriv_add_three, upwind5Raw_def]
    exact (abs_weighted_sum_le upwind5Weights fun i ↦ hf _ (by omega)).trans
      (by unfold stencilL1Norm; nlinarith)

private theorem dimensionlessDeriv_congr_cone (w₁ w₂ : Fin 5 → ℝ) {f₁ f₂ : ℕ → ℝ} {m : ℕ}
    (hf : ∀ j ≤ m + 3, f₁ j = f₂ j) :
    dimensionlessDeriv w₁ w₂ f₁ m = dimensionlessDeriv w₁ w₂ f₂ m := by
  rcases m with _ | _ | _ | k
  · rfl
  · rw [dimensionlessDeriv_one, dimensionlessDeriv_one, boundaryStencilRaw_def,
      boundaryStencilRaw_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hf j.1 (by omega)]
  · rw [dimensionlessDeriv_two, dimensionlessDeriv_two, boundaryStencilRaw_def,
      boundaryStencilRaw_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hf j.1 (by omega)]
  · rw [dimensionlessDeriv_add_three, dimensionlessDeriv_add_three, upwind5Raw_def, upwind5Raw_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hf (k + 3 - 3 + i.1) (by omega)]

/-- Finite-cone locality of `rkBoundaryStages`: stage `k` at node `m` depends only on the stage
boundary values `g (tₙ + c_r Δt)` (`r ≤ k`) and initial grid values `uₙ j` for `j ≤ m + 3 * k.1`. -/
theorem rkBoundaryStages_congr_cone {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ : ℝ) {g₁ g₂ : ℝ → ℝ} {u₁ u₂ : ℕ → ℝ} (k : Fin s) (m : ℕ)
    (hg : ∀ r : Fin s, g₁ (tₙ + T.nodes r * Δt) = g₂ (tₙ + T.nodes r * Δt))
    (hu : ∀ j ≤ m + 3 * k.1, u₁ j = u₂ j) :
    rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g₁ u₁ k m =
      rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g₂ u₂ k m := by
  suffices hrec : ∀ n : ℕ, ∀ r : Fin s, r.1 = n → ∀ m : ℕ, (∀ j ≤ m + 3 * r.1, u₁ j = u₂ j) →
      rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g₁ u₁ r m =
        rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g₂ u₂ r m from hrec k.1 k rfl m hu
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr m hm_cone; cases m with
    | zero => simp [hg r]
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      rw [rkBoundaryStages_pos_node _ _ _ _ _ _ _ _ _ _ hm1,
        rkBoundaryStages_pos_node _ _ _ _ _ _ _ _ _ _ hm1, hm_cone (m + 1) (by omega)]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 < r.1
      · simp only [hj, ↓reduceIte, semiDiscreteDeriv_def]; congr 3
        exact dimensionlessDeriv_congr_cone w₁ w₂ fun i hi ↦
          ih j.1 (hr ▸ hj) j rfl i fun l hl ↦ hm_cone l (by omega)
      · simp [hj]

/-- Explicit stability amplification factor bounding `rkBoundaryStep` on a finite spatial cone. -/
noncomputable def rkStepSupFactor {s : ℕ} (T : ButcherTableau s) (w₁ w₂ : Fin 5 → ℝ) (lam : ℝ) :
    ℝ :=
  1 + |lam| * T.weightNorm * stencilL1Norm w₁ w₂ *
    (1 + |lam| * T.rowSumNorm * stencilL1Norm w₁ w₂) ^ s

theorem rkStepSupFactor_nonneg {s : ℕ} (T : ButcherTableau s) (w₁ w₂ : Fin 5 → ℝ) (lam : ℝ) :
    0 ≤ rkStepSupFactor T w₁ w₂ lam := by
  have := T.weightNorm_nonneg; have := T.rowSumNorm_nonneg; have := stencilL1Norm_nonneg w₁ w₂
  unfold rkStepSupFactor; positivity

/-- Finite-cone supremum bound for `rkBoundaryStages`. -/
theorem abs_rkBoundaryStages_le_of_cone_bound {s : ℕ} (T : ButcherTableau s) (c : ℝ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt tₙ : ℝ) {g : ℝ → ℝ} {uₙ : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ r : Fin s, |g (tₙ + T.nodes r * Δt)| ≤ B) (k : Fin s) (m : ℕ)
    (hu : ∀ j ≤ m + 3 * k.1, |uₙ j| ≤ B) :
    |rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ k m| ≤
      (1 + |c * Δt / Δx| * T.rowSumNorm * stencilL1Norm w₁ w₂) ^ k.1 * B := by
  let α : ℝ := |c * Δt / Δx| * T.rowSumNorm * stencilL1Norm w₁ w₂
  have hα : 0 ≤ α := mul_nonneg (mul_nonneg (abs_nonneg _) T.rowSumNorm_nonneg)
    (stencilL1Norm_nonneg w₁ w₂)
  suffices hrec : ∀ n : ℕ, ∀ r : Fin s, r.1 = n → ∀ m : ℕ, (∀ j ≤ m + 3 * r.1, |uₙ j| ≤ B) →
      |rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ r m| ≤ (1 + α) ^ r.1 * B from hrec k.1 k rfl m hu
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr m hm_cone; cases m with
    | zero =>
      rw [rkBoundaryStages_zero_node]
      exact (hg r).trans (le_mul_of_one_le_left hB (one_le_pow₀ (by linarith)))
    | succ m =>
      let S := rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ
      rcases Nat.eq_zero_or_pos r.1 with hr0 | hr_pos
      · rw [rkBoundaryStages_pos_node _ _ _ _ _ _ _ _ _ _ (Nat.succ_pos m), hr0, pow_zero, one_mul]
        simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]
        exact hm_cone (m + 1) (by omega)
      · rw [rkBoundaryStages_pos_node _ _ _ _ _ _ _ _ _ _ (Nat.succ_pos m)]
        have hrew : Δt * (∑ j : Fin s, if j.1 < r.1 then
              T.matrix r j * (-c * semiDiscreteDeriv w₁ w₂ Δx (S j) (m + 1)) else 0) =
            -(c * Δt / Δx) * ∑ j : Fin s, (if j.1 < r.1 then T.matrix r j else 0) *
              (if j.1 < r.1 then dimensionlessDeriv w₁ w₂ (S j) (m + 1) else 0) := by
          simp only [semiDiscreteDeriv_def, div_eq_mul_inv, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        rw [hrew]
        have hsum_le : |∑ j : Fin s, (if j.1 < r.1 then T.matrix r j else 0) *
            (if j.1 < r.1 then dimensionlessDeriv w₁ w₂ (S j) (m + 1) else 0)| ≤
            T.rowSumNorm * (stencilL1Norm w₁ w₂ * ((1 + α) ^ (r.1 - 1) * B)) := by
          refine (abs_weighted_sum_le (B := stencilL1Norm w₁ w₂ * ((1 + α) ^ (r.1 - 1) * B))
            _ fun j ↦ ?_).trans ?_
          · by_cases hj : j.1 < r.1
            · rw [ite_eq_left hj]
              refine abs_dimensionlessDeriv_le_of_cone w₁ w₂ (by positivity) fun i hi ↦ ?_
              exact (ih j.1 (hr ▸ hj) j rfl i fun l hl ↦ hm_cone l (by omega)).trans
                (mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by linarith) (Nat.le_pred_of_lt hj)) hB)
            · rw [ite_eq_right hj, abs_zero]
              exact mul_nonneg (stencilL1Norm_nonneg w₁ w₂) (by positivity)
          · refine mul_le_mul_of_nonneg_right ((Finset.sum_le_sum fun j _ ↦ ?_).trans
              (T.sum_abs_matrix_le_rowSumNorm r))
              (mul_nonneg (stencilL1Norm_nonneg w₁ w₂) (by positivity))
            split_ifs <;> simp [abs_nonneg]
        have htri := abs_add_le (uₙ (m + 1)) (-(c * Δt / Δx) * ∑ j : Fin s,
          (if j.1 < r.1 then T.matrix r j else 0) *
            (if j.1 < r.1 then dimensionlessDeriv w₁ w₂ (S j) (m + 1) else 0))
        rw [abs_mul, abs_neg] at htri
        have hu_le : |uₙ (m + 1)| ≤ (1 + α) ^ (r.1 - 1) * B :=
          (hm_cone (m + 1) (by omega)).trans (le_mul_of_one_le_left hB (one_le_pow₀ (by linarith)))
        have hr_pow : (1 + α) ^ r.1 = (1 + α) ^ (r.1 - 1) * (1 + α) := by
          rw [← pow_succ, Nat.sub_add_cancel hr_pos]
        have hmul_le := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg (c * Δt / Δx))
        have heq : |c * Δt / Δx| *
            (T.rowSumNorm * (stencilL1Norm w₁ w₂ * ((1 + α) ^ (r.1 - 1) * B))) =
            α * ((1 + α) ^ (r.1 - 1) * B) := by dsimp [α]; ring
        linarith [htri, show (1 + α) ^ (r.1 - 1) * B + α * ((1 + α) ^ (r.1 - 1) * B) =
          (1 + α) ^ r.1 * B by rw [hr_pow]; ring]

/-- Finite-cone stability bound for `rkBoundaryStep`. -/
theorem abs_rkBoundaryStep_le_of_cone_bound {s : ℕ} (T : ButcherTableau s) (c : ℝ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt tₙ : ℝ) {g : ℝ → ℝ} {uₙ : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg_end : |g (tₙ + Δt)| ≤ B) (hg_stage : ∀ r : Fin s, |g (tₙ + T.nodes r * Δt)| ≤ B)
    (m : ℕ) (hu : ∀ j ≤ m + 3 * s + 3, |uₙ j| ≤ B) :
    |rkBoundaryStep T c w₁ w₂ Δx Δt tₙ g uₙ m| ≤
      rkStepSupFactor T w₁ w₂ (c * Δt / Δx) * B := by
  let α : ℝ := |c * Δt / Δx| * T.rowSumNorm * stencilL1Norm w₁ w₂
  have hα : 0 ≤ α := mul_nonneg (mul_nonneg (abs_nonneg _) T.rowSumNorm_nonneg)
    (stencilL1Norm_nonneg w₁ w₂)
  cases m with
  | zero =>
    rw [rkBoundaryStep_zero_node]
    have hw := T.weightNorm_nonneg; have hr := T.rowSumNorm_nonneg
    have hs := stencilL1Norm_nonneg w₁ w₂
    have h1 : 1 ≤ rkStepSupFactor T w₁ w₂ (c * Δt / Δx) := by
      unfold rkStepSupFactor
      linarith [show 0 ≤ |c * Δt / Δx| * T.weightNorm * stencilL1Norm w₁ w₂ *
        (1 + |c * Δt / Δx| * T.rowSumNorm * stencilL1Norm w₁ w₂) ^ s by positivity]
    exact hg_end.trans (le_mul_of_one_le_left hB h1)
  | succ m =>
    let S := rkBoundaryStages T c w₁ w₂ Δx Δt tₙ g uₙ
    rw [rkBoundaryStep_pos_node _ _ _ _ _ _ _ _ _ (Nat.succ_pos m)]
    have hrew : Δt * (∑ k : Fin s, T.weights k * (-c * semiDiscreteDeriv w₁ w₂ Δx (S k) (m + 1))) =
        -(c * Δt / Δx) * ∑ k : Fin s, T.weights k * dimensionlessDeriv w₁ w₂ (S k) (m + 1) := by
      simp only [semiDiscreteDeriv_def, div_eq_mul_inv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]
    have hsum_le : |∑ k : Fin s, T.weights k * dimensionlessDeriv w₁ w₂ (S k) (m + 1)| ≤
        T.weightNorm * (stencilL1Norm w₁ w₂ * ((1 + α) ^ s * B)) := by
      rw [ButcherTableau.weightNorm_def]; refine abs_weighted_sum_le T.weights fun k ↦ ?_
      refine abs_dimensionlessDeriv_le_of_cone w₁ w₂ (by positivity) fun i hi ↦ ?_
      exact (abs_rkBoundaryStages_le_of_cone_bound T c w₁ w₂ Δx Δt tₙ hB hg_stage k i
        fun l hl ↦ hu l (by nlinarith [k.2])).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (Nat.le_of_lt k.2)) hB)
    have htri := abs_add_le (uₙ (m + 1))
      (-(c * Δt / Δx) * ∑ k : Fin s, T.weights k * dimensionlessDeriv w₁ w₂ (S k) (m + 1))
    rw [abs_mul, abs_neg] at htri
    have hmul_le := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg (c * Δt / Δx))
    have heq : B + |c * Δt / Δx| * (T.weightNorm * (stencilL1Norm w₁ w₂ * ((1 + α) ^ s * B))) =
        rkStepSupFactor T w₁ w₂ (c * Δt / Δx) * B := by unfold rkStepSupFactor; dsimp [α]; ring
    linarith [htri, hu (m + 1) (by omega)]

/-- Explicit finite-supremum stability bound for `rkBoundaryStep` at node `m`. -/
theorem abs_rkBoundaryStep_le_sup {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt tₙ : ℝ) (g : ℝ → ℝ) (uₙ : ℕ → ℝ) (m : ℕ) :
    |rkBoundaryStep T c w₁ w₂ Δx Δt tₙ g uₙ m| ≤
      rkStepSupFactor T w₁ w₂ (c * Δt / Δx) *
        (max (|g (tₙ + Δt)| + ∑ r : Fin s, |g (tₙ + T.nodes r * Δt)|)
          ((Finset.range (m + 4 * s + 5)).sup'
            ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun j ↦ |uₙ j|)) := by
  let Bg : ℝ := |g (tₙ + Δt)| + ∑ r : Fin s, |g (tₙ + T.nodes r * Δt)|
  let Bu : ℝ := (Finset.range (m + 4 * s + 5)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun j ↦ |uₙ j|
  have hBg_nn : 0 ≤ Bg := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine abs_rkBoundaryStep_le_of_cone_bound T c w₁ w₂ Δx Δt tₙ (hBg_nn.trans (le_max_left Bg Bu))
    ?_ (fun r ↦ ?_) m fun j hj ↦ ?_
  · exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans
      (le_max_left Bg Bu)
  · exact ((Finset.single_le_sum (f := fun i : Fin s ↦ |g (tₙ + T.nodes i * Δt)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)).trans
      (le_add_of_nonneg_left (abs_nonneg _))).trans (le_max_left Bg Bu)
  · exact (Finset.le_sup' (fun i ↦ |uₙ i|) (Finset.mem_range.mpr (by omega))).trans
      (le_max_right Bg Bu)

/-- One-step local truncation error `τ_m = u_m^{n+1} - u(m Δx, t^n + Δt)` of the explicit
Runge–Kutta boundary-overwrite method on a smooth reference field `u : ℝ × ℝ → ℝ`. -/
noncomputable def localTruncationError {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt : ℝ) (u : ℝ × ℝ → ℝ) (tₙ : ℝ) (m : ℕ) : ℝ :=
  rkBoundaryStep T c w₁ w₂ Δx Δt tₙ (fun t ↦ u (0, t)) (fun j ↦ u ((j : ℝ) * Δx, tₙ)) m -
    u ((m : ℝ) * Δx, tₙ + Δt)

theorem localTruncationError_def {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt : ℝ) (u : ℝ × ℝ → ℝ) (tₙ : ℝ) (m : ℕ) :
    localTruncationError T c w₁ w₂ Δx Δt u tₙ m =
      rkBoundaryStep T c w₁ w₂ Δx Δt tₙ (fun t ↦ u (0, t)) (fun j ↦ u ((j : ℝ) * Δx, tₙ)) m -
        u ((m : ℝ) * Δx, tₙ + Δt) := rfl

@[simp, grind =] theorem localTruncationError_zero_node {s : ℕ} (T : ButcherTableau s) (c : ℝ)
    (w₁ w₂ : Fin 5 → ℝ) (Δx Δt : ℝ) (u : ℝ × ℝ → ℝ) (tₙ : ℝ) :
    localTruncationError T c w₁ w₂ Δx Δt u tₙ 0 = 0 := by simp [localTruncationError]

theorem localTruncationError_add {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt : ℝ) (u₁ u₂ : ℝ × ℝ → ℝ) (tₙ : ℝ) (m : ℕ) :
    localTruncationError T c w₁ w₂ Δx Δt (fun p ↦ u₁ p + u₂ p) tₙ m =
      localTruncationError T c w₁ w₂ Δx Δt u₁ tₙ m +
        localTruncationError T c w₁ w₂ Δx Δt u₂ tₙ m := by
  simp only [localTruncationError, rkBoundaryStep_add]; ring

theorem localTruncationError_const_mul {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt α : ℝ) (u : ℝ × ℝ → ℝ) (tₙ : ℝ) (m : ℕ) :
    localTruncationError T c w₁ w₂ Δx Δt (fun p ↦ α * u p) tₙ m =
      α * localTruncationError T c w₁ w₂ Δx Δt u tₙ m := by
  simp only [localTruncationError, rkBoundaryStep_const_mul]; ring

theorem localTruncationError_sub {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt : ℝ) (u₁ u₂ : ℝ × ℝ → ℝ) (tₙ : ℝ) (m : ℕ) :
    localTruncationError T c w₁ w₂ Δx Δt (fun p ↦ u₁ p - u₂ p) tₙ m =
      localTruncationError T c w₁ w₂ Δx Δt u₁ tₙ m -
        localTruncationError T c w₁ w₂ Δx Δt u₂ tₙ m := by
  simp only [localTruncationError, rkBoundaryStep_sub]; ring

/-- Stage boundary mismatch $\varepsilon_k := g(t^n + c_k \Delta t) - g(t^n)$. -/
def stageMismatch {s : ℕ} (T : ButcherTableau s) (g : ℝ → ℝ) (tₙ Δt : ℝ) (k : Fin s) : ℝ :=
  g (tₙ + T.nodes k * Δt) - g tₙ

theorem stageMismatch_def {s : ℕ} (T : ButcherTableau s) (g : ℝ → ℝ) (tₙ Δt : ℝ) (k : Fin s) :
    stageMismatch T g tₙ Δt k = g (tₙ + T.nodes k * Δt) - g tₙ := rfl

@[simp, grind =] theorem stageMismatch_zero_step {s : ℕ} (T : ButcherTableau s) (g : ℝ → ℝ)
    (tₙ : ℝ) (k : Fin s) : stageMismatch T g tₙ 0 k = 0 := by simp [stageMismatch]

/-- Cubic Taylor asymptotic expansion of `stageMismatch` for $C^3$ boundary data `g`. -/
theorem stageMismatch_taylor_isBigO {s : ℕ} (T : ButcherTableau s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) (tₙ : ℝ) (k : Fin s) :
    (fun Δt ↦ stageMismatch T g tₙ Δt k - T.nodes k * Δt * deriv g tₙ -
      (1 / 2) * (T.nodes k) ^ 2 * Δt ^ 2 * iteratedDeriv 2 g tₙ)
      =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3) := by
  let R : ℝ := |T.nodes k|
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuous_iteratedDeriv' 3).abs.continuousOn (s := Set.Icc (tₙ - R) (tₙ + R))
  let M : ℝ := max C 0
  have hM : ∀ ξ ∈ Set.Icc (tₙ - R) (tₙ + R), |iteratedDeriv 3 g ξ| ≤ M := fun ξ hξ ↦ by
    have h1 := hC ξ hξ; rw [Real.norm_eq_abs, abs_abs] at h1; exact h1.trans (le_max_left C 0)
  refine Asymptotics.IsBigO.of_bound (M / (3 ! : ℝ) * R ^ 3) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with Δt ⟨hΔt0, hΔt1⟩
  have hR_nn : 0 ≤ R := abs_nonneg _
  have hc_abs : -R ≤ T.nodes k ∧ T.nodes k ≤ R := abs_le.mp le_rfl
  have hy : tₙ ∈ Set.Icc (tₙ - R) (tₙ + R) := ⟨by linarith, by linarith⟩
  have hyh : tₙ + T.nodes k * Δt ∈ Set.Icc (tₙ - R) (tₙ + R) := ⟨by nlinarith, by nlinarith⟩
  have hrem := abs_lagrange_taylor_remainder_le_of_Icc (n := 2) hg hM hy hyh
  have h2fac : ((2 ! : ℝ))⁻¹ = (1 / 2 : ℝ) := by norm_num
  have hsum : (∑ r ∈ Finset.range 3,
      ((r ! : ℝ)⁻¹ * (T.nodes k * Δt) ^ r) * iteratedDeriv r g tₙ) =
      g tₙ + T.nodes k * Δt * deriv g tₙ +
        (1 / 2) * (T.nodes k) ^ 2 * Δt ^ 2 * iteratedDeriv 2 g tₙ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, iteratedDeriv_zero,
      Nat.factorial_one, pow_one, iteratedDeriv_one, h2fac]; ring
  have hlhs : stageMismatch T g tₙ Δt k - T.nodes k * Δt * deriv g tₙ -
      (1 / 2) * (T.nodes k) ^ 2 * Δt ^ 2 * iteratedDeriv 2 g tₙ =
      g (tₙ + T.nodes k * Δt) -
        ∑ r ∈ Finset.range 3, ((r ! : ℝ)⁻¹ * (T.nodes k * Δt) ^ r) * iteratedDeriv r g tₙ := by
    rw [hsum, stageMismatch]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hΔt0, hlhs]
  rw [abs_mul, abs_of_pos hΔt0, mul_pow] at hrem
  exact hrem.trans_eq (by dsimp [R]; ring)

/-! ### 2. Tableau Propagation Scalars and Exact Polynomial Wave Identities -/

/-- Classical quadrature-order-2 defect scalar $P(\mathbf{b}, \mathbf{c}) = \frac{1}{2} -
\sum_{k=1}^s b_k c_k$. -/
noncomputable def coeffP {s : ℕ} (T : ButcherTableau s) : ℝ :=
  1 / 2 - ∑ k : Fin s, T.weights k * T.nodes k

theorem coeffP_def {s : ℕ} (T : ButcherTableau s) :
    coeffP T = 1 / 2 - ∑ k : Fin s, T.weights k * T.nodes k := rfl

theorem coeffP_eq_zero_of_isOrderTwo {s : ℕ} {T : ButcherTableau s} (h : T.IsOrderTwo) :
    coeffP T = 0 := by rw [coeffP_def, (ButcherTableau.isOrderTwo_iff.mp h).2, sub_self]

/-- Direct stage-mismatch quadratic quadrature scalar
$Q(\mathbf{b}, \mathbf{c}) = \frac{1}{2}\sum_{k=1}^s b_k c_k^2$. -/
noncomputable def coeffQ {s : ℕ} (T : ButcherTableau s) : ℝ :=
  (1 / 2) * ∑ k : Fin s, T.weights k * T.nodes k ^ 2

theorem coeffQ_def {s : ℕ} (T : ButcherTableau s) :
    coeffQ T = (1 / 2) * ∑ k : Fin s, T.weights k * T.nodes k ^ 2 := rfl

theorem coeffQ_eq_one_sixth_of_isOrderThree {s : ℕ} {T : ButcherTableau s} (h : T.IsOrderThree) :
    coeffQ T = 1 / 6 := by rw [coeffQ_def, (ButcherTableau.isOrderThree_iff.mp h).2.1]; norm_num

/-- One-hop strict lower-triangular propagation scalar
$R(\mathbf{b}, \mathbf{c}, \mathsf{A}) = \sum_{k=1}^s b_k \sum_{j < k} a_{kj} c_j$. -/
def coeffR {s : ℕ} (T : ButcherTableau s) : ℝ :=
  ∑ k : Fin s, T.weights k * ∑ j : Fin s, if j.1 < k.1 then T.matrix k j * T.nodes j else 0

theorem coeffR_def {s : ℕ} (T : ButcherTableau s) :
    coeffR T =
      ∑ k : Fin s, T.weights k * ∑ j : Fin s, if j.1 < k.1 then T.matrix k j * T.nodes j else 0 :=
  rfl

/-- On an explicit Butcher tableau, `coeffR T` equals $\sum_{k, j} b_k a_{kj} c_j$. -/
theorem coeffR_eq_sum_of_isExplicit {s : ℕ} {T : ButcherTableau s} (hExp : T.IsExplicit) :
    coeffR T = ∑ k : Fin s, ∑ j : Fin s, T.weights k * T.matrix k j * T.nodes j := by
  rw [coeffR_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 < k.1
  · rw [ite_eq_left hj]; ring
  · rw [ite_eq_right hj,
      (ButcherTableau.isExplicit_iff.mp hExp) k j (Fin.le_def.mpr (Nat.le_of_not_lt hj))]; ring

/-- Every explicit Butcher tableau of classical order 3 satisfies `coeffR T = 1 / 6`. -/
theorem coeffR_eq_one_sixth_of_isExplicit_isOrderThree {s : ℕ} {T : ButcherTableau s}
    (hExp : T.IsExplicit) (hOrd : T.IsOrderThree) : coeffR T = 1 / 6 := by
  rw [coeffR_eq_sum_of_isExplicit hExp, (ButcherTableau.isOrderThree_iff.mp hOrd).2.2]

/-- Two-hop strict lower-triangular propagation scalar
$S(\mathbf{b}, \mathbf{c}, \mathsf{A}) = \sum_{k=1}^s b_k \sum_{j < k} a_{kj}
\sum_{\ell < j} a_{j\ell} c_\ell$. -/
def coeffS {s : ℕ} (T : ButcherTableau s) : ℝ :=
  ∑ k : Fin s, T.weights k * ∑ j : Fin s,
    if j.1 < k.1 then T.matrix k j * ∑ l : Fin s, if l.1 < j.1 then T.matrix j l * T.nodes l else 0
    else 0

theorem coeffS_def {s : ℕ} (T : ButcherTableau s) :
    coeffS T = ∑ k : Fin s, T.weights k * ∑ j : Fin s,
      if j.1 < k.1 then
        T.matrix k j * ∑ l : Fin s, if l.1 < j.1 then T.matrix j l * T.nodes l else 0
      else 0 := rfl

/-- Strict lower-triangular matrix-vector product $(A_{<} v)_i = \sum_{j < i} a_{ij} v_j$. -/
def strictMatrixMulVec {s : ℕ} (T : ButcherTableau s) (v : Fin s → ℝ) (i : Fin s) : ℝ :=
  ∑ j : Fin s, if j.1 < i.1 then T.matrix i j * v j else 0

theorem strictMatrixMulVec_def {s : ℕ} (T : ButcherTableau s) (v : Fin s → ℝ) (i : Fin s) :
    strictMatrixMulVec T v i = ∑ j : Fin s, if j.1 < i.1 then T.matrix i j * v j else 0 := rfl

theorem strictMatrixMulVec_sub {s : ℕ} (T : ButcherTableau s) (u v : Fin s → ℝ) (i : Fin s) :
    strictMatrixMulVec T (fun j ↦ u j - v j) i =
      strictMatrixMulVec T u i - strictMatrixMulVec T v i := by
  simp only [strictMatrixMulVec_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

theorem strictMatrixMulVec_const_mul {s : ℕ} (T : ButcherTableau s) (α : ℝ) (v : Fin s → ℝ)
    (i : Fin s) : strictMatrixMulVec T (fun j ↦ α * v j) i = α * strictMatrixMulVec T v i := by
  simp only [strictMatrixMulVec_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Nilpotent triangular vanishing: `((strictMatrixMulVec T)^[r] v) i = 0` whenever `i.1 < r`. -/
theorem strictMatrixMulVec_iterate_eq_zero_of_lt {s : ℕ} (T : ButcherTableau s)
    (v : Fin s → ℝ) (r : ℕ) {i : Fin s} (hi : i.1 < r) :
    ((strictMatrixMulVec T)^[r] v) i = 0 := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    rw [Function.iterate_succ_apply', strictMatrixMulVec_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.1 < i.1
    · rw [ite_eq_left hj, ih (by omega), mul_zero]
    · rw [ite_eq_right hj]

/-- `strictMatrixMulVec T` is nilpotent of index at most `s`: all `r ≥ s` iterates vanish. -/
theorem strictMatrixMulVec_iterate_eq_zero_of_ge {s : ℕ} (T : ButcherTableau s)
    (v : Fin s → ℝ) {r : ℕ} (hr : s ≤ r) (i : Fin s) : ((strictMatrixMulVec T)^[r] v) i = 0 :=
  strictMatrixMulVec_iterate_eq_zero_of_lt T v r (i.2.trans_le hr)

/-- Strengthened nilpotent vanishing when `v` vanishes on stage `0`. -/
theorem strictMatrixMulVec_iterate_eq_zero_of_le_of_zero {s : ℕ} (T : ButcherTableau s)
    {v : Fin s → ℝ} (hv0 : ∀ j : Fin s, j.1 = 0 → v j = 0) (r : ℕ) {i : Fin s} (hi : i.1 ≤ r) :
    ((strictMatrixMulVec T)^[r] v) i = 0 := by
  induction r generalizing i with
  | zero => exact hv0 i (Nat.le_zero.mp hi)
  | succ r ih =>
    rw [Function.iterate_succ_apply', strictMatrixMulVec_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.1 < i.1
    · rw [ite_eq_left hj, ih (by omega), mul_zero]
    · rw [ite_eq_right hj]

/-- Stage-order-2 defect vector $d_k^{(2)} = \sum_{j < k} a_{kj} c_j - \frac{1}{2} c_k^2$. -/
noncomputable def stageDefect2 {s : ℕ} (T : ButcherTableau s) (k : Fin s) : ℝ :=
  strictMatrixMulVec T T.nodes k - (1 / 2) * T.nodes k ^ 2

theorem stageDefect2_def {s : ℕ} (T : ButcherTableau s) (k : Fin s) :
    stageDefect2 T k = strictMatrixMulVec T T.nodes k - (1 / 2) * T.nodes k ^ 2 := rfl

/-- Recursive stage-order-2 boundary propagation scalar
$\alpha_r(T) = (-1)^{r+1} \sum_k b_k ((A_{<})^r d^{(2)})_k$. -/
noncomputable def alphaCoeff {s : ℕ} (T : ButcherTableau s) (r : ℕ) : ℝ :=
  (-1 : ℝ) ^ (r + 1) * ∑ k : Fin s, T.weights k * ((strictMatrixMulVec T)^[r] (stageDefect2 T) k)

theorem alphaCoeff_def {s : ℕ} (T : ButcherTableau s) (r : ℕ) :
    alphaCoeff T r = (-1 : ℝ) ^ (r + 1) *
      ∑ k : Fin s, T.weights k * ((strictMatrixMulVec T)^[r] (stageDefect2 T) k) := rfl

/-- Recursive second-moment propagation scalar
$\beta_r(T) = (-1)^r \sum_k b_k ((A_{<})^r \mathbf{c})_k$. -/
noncomputable def betaCoeff {s : ℕ} (T : ButcherTableau s) (r : ℕ) : ℝ :=
  (-1 : ℝ) ^ r * ∑ k : Fin s, T.weights k * ((strictMatrixMulVec T)^[r] T.nodes k)

theorem betaCoeff_def {s : ℕ} (T : ButcherTableau s) (r : ℕ) :
    betaCoeff T r =
      (-1 : ℝ) ^ r * ∑ k : Fin s, T.weights k * ((strictMatrixMulVec T)^[r] T.nodes k) := rfl

/-- Zeroth boundary propagation weight `alphaCoeff T 0 = coeffQ T - coeffR T`. -/
theorem alphaCoeff_zero {s : ℕ} (T : ButcherTableau s) : alphaCoeff T 0 = coeffQ T - coeffR T := by
  have hcR : coeffR T = ∑ k : Fin s, T.weights k * strictMatrixMulVec T T.nodes k := rfl
  rw [alphaCoeff_def, coeffQ_def, hcR, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Function.iterate_zero_apply, stageDefect2_def]; ring

/-- First recursive boundary propagation weight `alphaCoeff T 1` in terms of `coeffS T`. -/
theorem alphaCoeff_one {s : ℕ} (T : ButcherTableau s) :
    alphaCoeff T 1 = coeffS T -
      (1 / 2) * ∑ k : Fin s, T.weights k * strictMatrixMulVec T (fun j ↦ T.nodes j ^ 2) k := by
  have hcS : coeffS T =
      ∑ k : Fin s, T.weights k * strictMatrixMulVec T (strictMatrixMulVec T T.nodes) k := rfl
  have hlin : ∀ k : Fin s, strictMatrixMulVec T (stageDefect2 T) k =
      strictMatrixMulVec T (strictMatrixMulVec T T.nodes) k -
        (1 / 2) * strictMatrixMulVec T (fun j ↦ T.nodes j ^ 2) k := fun k ↦ by
    change strictMatrixMulVec T
      (fun j ↦ strictMatrixMulVec T T.nodes j - (1 / 2) * T.nodes j ^ 2) k = _
    rw [strictMatrixMulVec_sub, strictMatrixMulVec_const_mul]
  rw [alphaCoeff_def, hcS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Function.iterate_one, hlin]; ring

theorem alphaCoeff_eq_zero_of_ge {s : ℕ} (T : ButcherTableau s) {r : ℕ} (hr : s ≤ r) :
    alphaCoeff T r = 0 := by
  simp [alphaCoeff_def, strictMatrixMulVec_iterate_eq_zero_of_ge T (stageDefect2 T) hr]

theorem betaCoeff_eq_zero_of_ge {s : ℕ} (T : ButcherTableau s) {r : ℕ} (hr : s ≤ r) :
    betaCoeff T r = 0 := by
  simp [betaCoeff_def, strictMatrixMulVec_iterate_eq_zero_of_ge T T.nodes hr]

/-- On any explicit node-consistent Butcher tableau with `s ≤ 3`, `alphaCoeff T r = 0` for all
`r ≥ 2`. -/
theorem alphaCoeff_eq_zero_of_le_three {s : ℕ} {T : ButcherTableau s} (hs : s ≤ 3)
    (hExp : T.IsExplicit) (hNode : T.IsNodeConsistent) {r : ℕ} (hr : 2 ≤ r) :
    alphaCoeff T r = 0 := by
  have hd0 : ∀ j : Fin s, j.1 = 0 → stageDefect2 T j = 0 := fun j hj ↦ by
    have hc0 : T.nodes j = 0 := by
      rw [(ButcherTableau.isNodeConsistent_iff.mp hNode) j]
      exact Finset.sum_eq_zero fun l _ ↦
        (ButcherTableau.isExplicit_iff.mp hExp) j l (Fin.le_def.mpr (by omega))
    rw [stageDefect2_def, strictMatrixMulVec_def, hc0]
    have hs0 : (∑ l : Fin s, if l.1 < j.1 then T.matrix j l * T.nodes l else 0) = 0 := by simp [hj]
    rw [hs0]; ring
  rw [alphaCoeff_def]
  have hsum : (∑ k : Fin s, T.weights k * ((strictMatrixMulVec T)^[r] (stageDefect2 T) k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [strictMatrixMulVec_iterate_eq_zero_of_le_of_zero T hd0 r (by omega), mul_zero]
  rw [hsum, mul_zero]

/-- Pure-polynomial quadratic local truncation factor in the CFL ratio `lam = c * Δt / Δx`. -/
noncomputable def truncationQuadFactor {s : ℕ} (T : ButcherTableau s) (w₁ w₂ : Fin 5 → ℝ)
    (lam : ℝ) (m : ℕ) : ℝ :=
  -coeffP T * lam ^ 2 - (∑ k : Fin s, T.weights k) * lam * secondMomentVec w₁ w₂ m +
    ∑ r ∈ Finset.range s,
      (betaCoeff T r * lam ^ (r + 2) * ((interiorStencilOp w₁ w₂)^[r + 1] (secondMomentVec w₁ w₂) m)
        + alphaCoeff T r * lam ^ (r + 3) * ((interiorStencilOp w₁ w₂)^[r + 1] (fun _ ↦ 1) m))

theorem truncationQuadFactor_def {s : ℕ} (T : ButcherTableau s) (w₁ w₂ : Fin 5 → ℝ)
    (lam : ℝ) (m : ℕ) :
    truncationQuadFactor T w₁ w₂ lam m =
      -coeffP T * lam ^ 2 - (∑ k : Fin s, T.weights k) * lam * secondMomentVec w₁ w₂ m +
        ∑ r ∈ Finset.range s,
          (betaCoeff T r * lam ^ (r + 2) *
              ((interiorStencilOp w₁ w₂)^[r + 1] (secondMomentVec w₁ w₂) m) +
            alphaCoeff T r * lam ^ (r + 3) *
              ((interiorStencilOp w₁ w₂)^[r + 1] (fun _ ↦ 1) m)) := rfl

/-- Leading $\Delta t^2 g_{tt}(t^n)$ local truncation error coefficient at CFL ratio `lam`. -/
noncomputable def leadingTruncationCoeff {s : ℕ} (T : ButcherTableau s) (w₁ w₂ : Fin 5 → ℝ)
    (lam : ℝ) (m : ℕ) : ℝ :=
  lam⁻¹ ^ 2 * truncationQuadFactor T w₁ w₂ lam m

theorem leadingTruncationCoeff_def {s : ℕ} (T : ButcherTableau s) (w₁ w₂ : Fin 5 → ℝ)
    (lam : ℝ) (m : ℕ) :
    leadingTruncationCoeff T w₁ w₂ lam m = lam⁻¹ ^ 2 * truncationQuadFactor T w₁ w₂ lam m := rfl

/-- Exact stage reproduction of a constant field `a₀` under consistent near-boundary closures. -/
theorem rkBoundaryStages_const {s : ℕ} (T : ButcherTableau s) (c : ℝ) {w₁ w₂ : Fin 5 → ℝ}
    (hw : IsConsistentClosurePair w₁ w₂) (Δx Δt tₙ a₀ : ℝ) (k : Fin s) (m : ℕ) :
    rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun _ ↦ a₀) (fun _ ↦ a₀) k m = a₀ := by
  suffices hrec : ∀ n : ℕ, ∀ r : Fin s, r.1 = n → ∀ m : ℕ,
      rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun _ ↦ a₀) (fun _ ↦ a₀) r m = a₀ from hrec k.1 k rfl m
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr m; cases m with
    | zero => simp
    | succ m =>
      rw [rkBoundaryStages_pos_node _ _ _ _ _ _ _ _ _ _ (Nat.succ_pos m)]
      have h0 : (∑ j : Fin s, if j.1 < r.1 then T.matrix r j * (-c * semiDiscreteDeriv w₁ w₂ Δx
          (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun _ ↦ a₀) (fun _ ↦ a₀) j) (m + 1)) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          by_cases hj : j.1 < r.1
          · rw [ite_eq_left hj, funext (ih j.1 (hr ▸ hj) j rfl), semiDiscreteDeriv_const hw]; ring
          · rw [ite_eq_right hj]
      rw [h0]; ring

/-- Exact one-step reproduction of a constant field `a₀` under consistent near-boundary closures. -/
theorem rkBoundaryStep_const {s : ℕ} (T : ButcherTableau s) (c : ℝ) {w₁ w₂ : Fin 5 → ℝ}
    (hw : IsConsistentClosurePair w₁ w₂) (Δx Δt tₙ a₀ : ℝ) (m : ℕ) :
    rkBoundaryStep T c w₁ w₂ Δx Δt tₙ (fun _ ↦ a₀) (fun _ ↦ a₀) m = a₀ := by
  cases m with
  | zero => simp
  | succ m =>
    rw [rkBoundaryStep_pos_node _ _ _ _ _ _ _ _ _ (Nat.succ_pos m)]
    have h0 : (∑ k : Fin s, T.weights k * (-c * semiDiscreteDeriv w₁ w₂ Δx
        (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun _ ↦ a₀) (fun _ ↦ a₀) k) (m + 1))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [funext (rkBoundaryStages_const T c hw Δx Δt tₙ a₀ k), semiDiscreteDeriv_const hw]; ring
    rw [h0]; ring

/-- Constant advection waves have identically zero local truncation error at every grid node `m`. -/
theorem localTruncationError_const {s : ℕ} (T : ButcherTableau s) (c : ℝ) {w₁ w₂ : Fin 5 → ℝ}
    (hw : IsConsistentClosurePair w₁ w₂) (Δx Δt tₙ a₀ : ℝ) (m : ℕ) :
    localTruncationError T c w₁ w₂ Δx Δt (fun _ ↦ a₀) tₙ m = 0 := by
  rw [localTruncationError_def, rkBoundaryStep_const T c hw, sub_self]

private theorem strict_row_sum_eq_nodes {s : ℕ} {T : ButcherTableau s} (hExp : T.IsExplicit)
    (hNode : T.IsNodeConsistent) (k : Fin s) :
    (∑ j : Fin s, if j.1 < k.1 then T.matrix k j else 0) = T.nodes k := by
  rw [(ButcherTableau.isNodeConsistent_iff.mp hNode) k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 < k.1
  · exact ite_eq_left hj
  · rw [ite_eq_right hj]
    exact ((ButcherTableau.isExplicit_iff.mp hExp) k j (Fin.le_def.mpr (Nat.le_of_not_lt hj))).symm

/-- Exact stage reproduction of the linear traveling wave `u(x, t) = a₁ * (x - c * (t - tₙ))`. -/
theorem rkBoundaryStages_linearWave {s : ℕ} {T : ButcherTableau s} (hExp : T.IsExplicit)
    (hNode : T.IsNodeConsistent) (c : ℝ) {w₁ w₂ : Fin 5 → ℝ} (hw : IsConsistentClosurePair w₁ w₂)
    {Δx : ℝ} (hΔx : Δx ≠ 0) (Δt tₙ a₁ : ℝ) (k : Fin s) (m : ℕ) :
    rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ a₁ * (0 - c * (t - tₙ)))
      (fun j ↦ a₁ * ((j : ℝ) * Δx - c * (tₙ - tₙ))) k m =
      a₁ * ((m : ℝ) * Δx - c * T.nodes k * Δt) := by
  suffices hrec : ∀ n : ℕ, ∀ r : Fin s, r.1 = n → ∀ m : ℕ,
      rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ a₁ * (0 - c * (t - tₙ)))
        (fun j ↦ a₁ * ((j : ℝ) * Δx - c * (tₙ - tₙ))) r m =
        a₁ * ((m : ℝ) * Δx - c * T.nodes r * Δt) from hrec k.1 k rfl m
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr m; cases m with
    | zero => rw [rkBoundaryStages_zero_node]; push_cast; ring
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      rw [rkBoundaryStages_pos_node _ _ _ _ _ _ _ _ _ _ hm1]
      have hderiv : ∀ j : Fin s, j.1 < r.1 → semiDiscreteDeriv w₁ w₂ Δx
          (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ a₁ * (0 - c * (t - tₙ)))
            (fun i ↦ a₁ * ((i : ℝ) * Δx - c * (tₙ - tₙ))) j) (m + 1) = a₁ := fun j hj ↦ by
        have hfun : rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ a₁ * (0 - c * (t - tₙ)))
            (fun i ↦ a₁ * ((i : ℝ) * Δx - c * (tₙ - tₙ))) j =
            fun i : ℕ ↦ (a₁ * Δx) * (i : ℝ) + (-a₁ * c * T.nodes j * Δt) := by
          ext i; rw [ih j.1 (hr ▸ hj) j rfl i]; ring
        rw [hfun, semiDiscreteDeriv_add, semiDiscreteDeriv_const_mul, semiDiscreteDeriv_const hw,
          semiDiscreteDeriv_def, dimensionlessDeriv_natCast hw hm1]; field_simp [hΔx]; ring
      have hsum : (∑ j : Fin s, if j.1 < r.1 then T.matrix r j * (-c * semiDiscreteDeriv w₁ w₂ Δx
          (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ a₁ * (0 - c * (t - tₙ)))
            (fun i ↦ a₁ * ((i : ℝ) * Δx - c * (tₙ - tₙ))) j) (m + 1)) else 0) =
          -c * a₁ * T.nodes r := by
        calc
          _ = ∑ j : Fin s, (if j.1 < r.1 then T.matrix r j else 0) * (-c * a₁) :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases hj : j.1 < r.1
              · rw [ite_eq_left hj, ite_eq_left hj, hderiv j hj]
              · rw [ite_eq_right hj, ite_eq_right hj, zero_mul]
          _ = -c * a₁ * T.nodes r := by
            rw [← Finset.sum_mul, strict_row_sum_eq_nodes hExp hNode r]; ring
      rw [hsum]; ring

/-- Linear traveling advection waves have identically zero local truncation error. -/
theorem localTruncationError_linearWave {s : ℕ} {T : ButcherTableau s} (hExp : T.IsExplicit)
    (hNode : T.IsNodeConsistent) (hOrd1 : T.IsOrderOne) (c : ℝ) {w₁ w₂ : Fin 5 → ℝ}
    (hw : IsConsistentClosurePair w₁ w₂) {Δx : ℝ} (hΔx : Δx ≠ 0) (Δt tₙ a₁ : ℝ) (m : ℕ) :
    localTruncationError T c w₁ w₂ Δx Δt (fun p ↦ a₁ * (p.1 - c * (p.2 - tₙ))) tₙ m = 0 := by
  cases m with
  | zero => exact localTruncationError_zero_node _ _ _ _ _ _ _ _
  | succ m =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    rw [localTruncationError_def, rkBoundaryStep_pos_node _ _ _ _ _ _ _ _ _ hm1]
    have hderiv : ∀ k : Fin s, semiDiscreteDeriv w₁ w₂ Δx
        (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ a₁ * (0 - c * (t - tₙ)))
          (fun j ↦ a₁ * ((j : ℝ) * Δx - c * (tₙ - tₙ))) k) (m + 1) = a₁ := fun k ↦ by
      have hfun : rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ a₁ * (0 - c * (t - tₙ)))
          (fun j ↦ a₁ * ((j : ℝ) * Δx - c * (tₙ - tₙ))) k =
          fun j : ℕ ↦ (a₁ * Δx) * (j : ℝ) + (-a₁ * c * T.nodes k * Δt) := by
        ext j; rw [rkBoundaryStages_linearWave hExp hNode c hw hΔx Δt tₙ a₁ k j]; ring
      rw [hfun, semiDiscreteDeriv_add, semiDiscreteDeriv_const_mul, semiDiscreteDeriv_const hw,
        semiDiscreteDeriv_def, dimensionlessDeriv_natCast hw hm1]; field_simp [hΔx]; ring
    have hsum : (∑ k : Fin s, T.weights k * (-c * semiDiscreteDeriv w₁ w₂ Δx
        (rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ a₁ * (0 - c * (t - tₙ)))
          (fun j ↦ a₁ * ((j : ℝ) * Δx - c * (tₙ - tₙ))) k) (m + 1))) = -c * a₁ := by
      simp_rw [hderiv, ← Finset.sum_mul, ButcherTableau.isOrderOne_iff.mp hOrd1]; ring
    rw [hsum]; ring

private theorem interiorStencilOp_linear_sum {ι : Type*} (S : Finset ι) (w₁ w₂ : Fin 5 → ℝ)
    (a : ι → ℝ) (v : ι → ℕ → ℝ) (m : ℕ) :
    interiorStencilOp w₁ w₂ (fun j ↦ ∑ r ∈ S, a r * v r j) m =
      ∑ r ∈ S, a r * interiorStencilOp w₁ w₂ (v r) m := by
  have hmap : (fun j ↦ ∑ r ∈ S, a r * v r j) = ∑ r ∈ S, a r • v r := by
    ext j; simp [Finset.sum_apply, smul_eq_mul]
  change interiorStencilOpLinearMap w₁ w₂ (fun j ↦ ∑ r ∈ S, a r * v r j) m = _
  rw [hmap, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ interiorStencilOp_const_mul w₁ w₂ (a r) (v r) m

private noncomputable def rkQuadWaveDefectSum {s : ℕ} (T : ButcherTableau s) (w₁ w₂ : Fin 5 → ℝ)
    (L : ℝ) (k : Fin s) (j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range s,
    ((-1 : ℝ) ^ r * L ^ (r + 2) * ((strictMatrixMulVec T)^[r] (stageDefect2 T) k) *
        ((interiorStencilOp w₁ w₂)^[r] (fun _ ↦ 1) j) -
      (-1 : ℝ) ^ r * L ^ (r + 1) * ((strictMatrixMulVec T)^[r] T.nodes k) *
        ((interiorStencilOp w₁ w₂)^[r] (secondMomentVec w₁ w₂) j))

private theorem rkQuadWave_stageDeriv_and_defect {s : ℕ} {T : ButcherTableau s}
    (hExp : T.IsExplicit) (hNode : T.IsNodeConsistent) (c : ℝ) {w₁ w₂ : Fin 5 → ℝ}
    (hw : IsConsistentClosurePair w₁ w₂) {Δx : ℝ} (hΔx : Δx ≠ 0) (Δt tₙ : ℝ) :
    let L := c * Δt / Δx
    let u₀ : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * (p.1 / Δx - c * (p.2 - tₙ) / Δx) ^ 2
    let V := rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ u₀ (0, t))
      (fun j ↦ u₀ ((j : ℝ) * Δx, tₙ))
    (∀ k : Fin s, ∀ {i : ℕ}, 1 ≤ i →
      dimensionlessDeriv w₁ w₂ (V k) i = (i : ℝ) - T.nodes k * L + secondMomentVec w₁ w₂ i +
        interiorStencilOp w₁ w₂ (rkQuadWaveDefectSum T w₁ w₂ L k) i) ∧
    (∀ k : Fin s, ∀ i : ℕ, interiorStencilOp w₁ w₂ (rkQuadWaveDefectSum T w₁ w₂ L k) i =
      ∑ r ∈ Finset.range s,
        ((-1 : ℝ) ^ r * L ^ (r + 2) * ((strictMatrixMulVec T)^[r] (stageDefect2 T) k) *
            ((interiorStencilOp w₁ w₂)^[r + 1] (fun _ ↦ 1) i) -
          (-1 : ℝ) ^ r * L ^ (r + 1) * ((strictMatrixMulVec T)^[r] T.nodes k) *
            ((interiorStencilOp w₁ w₂)^[r + 1] (secondMomentVec w₁ w₂) i))) := by
  intro L u₀ V
  have hcΔt : c * Δt = L * Δx := by dsimp [L]; field_simp [hΔx]
  let Q : Fin s → ℕ → ℝ := fun k j ↦ (1 / 2) * ((j : ℝ) - T.nodes k * L) ^ 2
  let E : Fin s → ℕ → ℝ := fun k j ↦ V k j - Q k j
  let oneVec : ℕ → ℝ := fun _ ↦ 1
  let σVec : ℕ → ℝ := secondMomentVec w₁ w₂
  let D : (ℕ → ℝ) → (ℕ → ℝ) := interiorStencilOp w₁ w₂
  let A : (Fin s → ℝ) → (Fin s → ℝ) := strictMatrixMulVec T
  let F : Fin s → ℕ → ℝ := rkQuadWaveDefectSum T w₁ w₂ L
  have hinit_eq : ∀ j : ℕ, u₀ ((j : ℝ) * Δx, tₙ) = (1 / 2) * (j : ℝ) ^ 2 := fun j ↦ by
    dsimp [u₀]; field_simp [hΔx]; ring
  have hE_zero : ∀ k : Fin s, E k 0 = 0 := fun k ↦ by
    dsimp [E, V, Q, u₀]; rw [rkBoundaryStages_zero_node]
    have h1 : tₙ + T.nodes k * Δt - tₙ = T.nodes k * Δt := by ring
    have h2 : c * (T.nodes k * Δt) / Δx = T.nodes k * L := by
      rw [← mul_assoc c, mul_comm c (T.nodes k), mul_assoc, hcΔt]; field_simp [hΔx]
    rw [h1, h2]; norm_num
  have hderiv_V : ∀ (j : Fin s) {i : ℕ}, 1 ≤ i →
      dimensionlessDeriv w₁ w₂ (V j) i = (i : ℝ) - T.nodes j * L + σVec i + D (E j) i := by
    intro j i hi
    have hVQ : V j = fun n : ℕ ↦ ((1 / 2 : ℝ) * (n : ℝ) ^ 2 - (T.nodes j * L) * (n : ℝ) +
        (1 / 2 : ℝ) * (T.nodes j * L) ^ 2) + E j n := by ext n; dsimp [E, Q]; ring
    have hDE : dimensionlessDeriv w₁ w₂ (E j) i = D (E j) i := by
      dsimp [D]; rw [interiorStencilOp_def]
      have heq : (fun n ↦ if n = 0 then (0 : ℝ) else E j n) = E j := by
        ext n; split_ifs with hn; · rw [hn, hE_zero j]
        · rfl
      rw [heq]
    rw [hVQ, dimensionlessDeriv_add, dimensionlessDeriv_add, dimensionlessDeriv_sub,
      dimensionlessDeriv_half_sq hw hi, dimensionlessDeriv_const_mul,
      dimensionlessDeriv_natCast hw hi, dimensionlessDeriv_const hw, hDE]
    dsimp [σVec]; ring
  have hD_F : ∀ (j : Fin s) (i : ℕ), D (F j) i = ∑ r ∈ Finset.range s,
      ((-1 : ℝ) ^ r * L ^ (r + 2) * ((A^[r] (stageDefect2 T)) j) * (D^[r + 1] oneVec i) -
        (-1 : ℝ) ^ r * L ^ (r + 1) * ((A^[r] T.nodes) j) * (D^[r + 1] σVec i)) := fun j i ↦ by
    have hsplit : F j = fun n ↦
        (∑ r ∈ Finset.range s,
          ((-1 : ℝ) ^ r * L ^ (r + 2) * ((A^[r] (stageDefect2 T)) j)) * (D^[r] oneVec n)) -
        ∑ r ∈ Finset.range s,
          ((-1 : ℝ) ^ r * L ^ (r + 1) * ((A^[r] T.nodes) j)) * (D^[r] σVec n) := by
      ext n; dsimp [F, rkQuadWaveDefectSum, A, D, oneVec, σVec]; rw [Finset.sum_sub_distrib]
    change interiorStencilOp w₁ w₂ (F j) i = _
    rw [hsplit, interiorStencilOp_sub, interiorStencilOp_linear_sum, interiorStencilOp_linear_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Function.iterate_succ_apply' D r oneVec, Function.iterate_succ_apply' D r σVec]
  have hE_eq_F : ∀ k : Fin s, ∀ i : ℕ, i ≠ 0 → E k i = F k i := by
    suffices hrec : ∀ n : ℕ, ∀ k : Fin s, k.1 = n → ∀ i : ℕ, i ≠ 0 → E k i = F k i from
      fun k i hi ↦ hrec k.1 k rfl i hi
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k hk i hi0
      have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      have hVi : V k i = (1 / 2) * (i : ℝ) ^ 2 - L * ∑ j : Fin s,
          if j.1 < k.1 then T.matrix k j * dimensionlessDeriv w₁ w₂ (V j) i else 0 := by
        dsimp [V]; rw [rkBoundaryStages_pos_node _ _ _ _ _ _ _ _ _ _ hi1, hinit_eq i]
        have hrew : Δt * (∑ j : Fin s, if j.1 < k.1 then
            T.matrix k j * (-c * semiDiscreteDeriv w₁ w₂ Δx (V j) i) else 0) = -L * ∑ j : Fin s,
              if j.1 < k.1 then T.matrix k j * dimensionlessDeriv w₁ w₂ (V j) i else 0 := by
          simp only [semiDiscreteDeriv_def, L, div_eq_mul_inv, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        rw [hrew]; ring
      have hsum_V : (∑ j : Fin s,
          if j.1 < k.1 then T.matrix k j * dimensionlessDeriv w₁ w₂ (V j) i else 0) =
          T.nodes k * (i : ℝ) - L * A T.nodes k + T.nodes k * σVec i +
            ∑ j : Fin s, if j.1 < k.1 then T.matrix k j * D (F j) i else 0 := by
        have hcongr : (∑ j : Fin s,
            if j.1 < k.1 then T.matrix k j * dimensionlessDeriv w₁ w₂ (V j) i else 0) =
            ∑ j : Fin s, ((if j.1 < k.1 then T.matrix k j else 0) * ((i : ℝ) + σVec i) -
              L * (if j.1 < k.1 then T.matrix k j * T.nodes j else 0) +
              if j.1 < k.1 then T.matrix k j * D (F j) i else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by
            by_cases hj : j.1 < k.1
            · have hDF := congrFun (interiorStencilOp_congr w₁ w₂ (ih j.1 (hk ▸ hj) j rfl)) i
              simp only [hj, ↓reduceIte, hderiv_V j hi1, D, hDF]; ring
            · simp [hj]
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          strict_row_sum_eq_nodes hExp hNode k, ← Finset.mul_sum]
        dsimp [A, strictMatrixMulVec]; ring
      have hEk : E k i = L ^ 2 * stageDefect2 T k - L * T.nodes k * σVec i -
          L * ∑ j : Fin s, if j.1 < k.1 then T.matrix k j * D (F j) i else 0 := by
        dsimp [E, Q, stageDefect2, A]; rw [hVi, hsum_V]; ring
      have hrec_F : -L * (∑ j : Fin s, if j.1 < k.1 then T.matrix k j * D (F j) i else 0) =
          ∑ r ∈ Finset.range s, ((-1 : ℝ) ^ (r + 1) * L ^ (r + 3) *
            ((A^[r + 1] (stageDefect2 T)) k) * (D^[r + 1] oneVec i) - (-1 : ℝ) ^ (r + 1) *
              L ^ (r + 2) * ((A^[r + 1] T.nodes) k) * (D^[r + 1] σVec i)) := by
        simp_rw [hD_F]
        have hexch : (∑ j : Fin s, if j.1 < k.1 then T.matrix k j * (∑ r ∈ Finset.range s,
            ((-1 : ℝ) ^ r * L ^ (r + 2) * ((A^[r] (stageDefect2 T)) j) * (D^[r + 1] oneVec i) -
              (-1 : ℝ) ^ r * L ^ (r + 1) * ((A^[r] T.nodes) j) * (D^[r + 1] σVec i))) else 0) =
            ∑ r ∈ Finset.range s, ((-1 : ℝ) ^ r * L ^ (r + 2) * ((A^[r + 1] (stageDefect2 T)) k) *
              (D^[r + 1] oneVec i) - (-1 : ℝ) ^ r * L ^ (r + 1) * ((A^[r + 1] T.nodes) k) *
                (D^[r + 1] σVec i)) := by
          trans ∑ j : Fin s, ∑ r ∈ Finset.range s, if j.1 < k.1 then T.matrix k j *
            ((-1 : ℝ) ^ r * L ^ (r + 2) * ((A^[r] (stageDefect2 T)) j) * (D^[r + 1] oneVec i) -
              (-1 : ℝ) ^ r * L ^ (r + 1) * ((A^[r] T.nodes) j) * (D^[r + 1] σVec i)) else 0
          · exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> [rw [Finset.mul_sum]; simp]
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [Function.iterate_succ_apply', A, strictMatrixMulVec_def, Finset.mul_sum,
              Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        rw [hexch, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      let term : ℕ → ℝ := fun r ↦
        (-1 : ℝ) ^ r * L ^ (r + 2) * ((A^[r] (stageDefect2 T)) k) * (D^[r] oneVec i) -
          (-1 : ℝ) ^ r * L ^ (r + 1) * ((A^[r] T.nodes) k) * (D^[r] σVec i)
      have hterm_s : term s = 0 := by
        dsimp [term, A]; rw [strictMatrixMulVec_iterate_eq_zero_of_ge T _ le_rfl k,
          strictMatrixMulVec_iterate_eq_zero_of_ge T _ le_rfl k]; ring
      have hF_split : F k i = term 0 + ∑ r ∈ Finset.range s, term (r + 1) := by
        change (∑ r ∈ Finset.range s, term r) = _
        have h1 : (∑ r ∈ Finset.range (s + 1), term r) = (∑ r ∈ Finset.range s, term r) := by
          rw [Finset.sum_range_succ, hterm_s, add_zero]
        rw [← h1, Finset.sum_range_succ', add_comm]
      have hterm0 : term 0 = L ^ 2 * stageDefect2 T k - L * T.nodes k * σVec i := by
        dsimp [term, oneVec]; simp
      rw [hEk, sub_eq_add_neg _ (L * _), ← neg_mul, hrec_F, hF_split, hterm0]
  refine ⟨fun k {i} hi ↦ ?_, hD_F⟩
  have hDF := congrFun (interiorStencilOp_congr w₁ w₂ (hE_eq_F k)) i
  simpa [D, F, σVec, hDF] using hderiv_V k hi

/-- Exact closed-form local truncation error on the quadratic traveling wave
`u(x, t) = (1 / 2) * a₂ * (x - c * (t - tₙ)) ^ 2` at every interior/near-boundary node `1 ≤ m`. -/
theorem localTruncationError_quadWave {s : ℕ} {T : ButcherTableau s} (hExp : T.IsExplicit)
    (hNode : T.IsNodeConsistent) (hOrd1 : T.IsOrderOne) (c : ℝ) {w₁ w₂ : Fin 5 → ℝ}
    (hw : IsConsistentClosurePair w₁ w₂) {Δx : ℝ} (hΔx : Δx ≠ 0) (Δt tₙ a₂ : ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    localTruncationError T c w₁ w₂ Δx Δt
      (fun p ↦ (1 / 2) * a₂ * (p.1 - c * (p.2 - tₙ)) ^ 2) tₙ m =
      a₂ * Δx ^ 2 * truncationQuadFactor T w₁ w₂ (c * Δt / Δx) m := by
  let L : ℝ := c * Δt / Δx
  let u₀ : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * (p.1 / Δx - c * (p.2 - tₙ) / Δx) ^ 2
  have hu_scale : (fun p : ℝ × ℝ ↦ (1 / 2) * a₂ * (p.1 - c * (p.2 - tₙ)) ^ 2) =
      fun p ↦ (a₂ * Δx ^ 2) * u₀ p := by ext p; dsimp [u₀]; field_simp [hΔx]
  rw [hu_scale, localTruncationError_const_mul]
  suffices hnorm : localTruncationError T c w₁ w₂ Δx Δt u₀ tₙ m =
      truncationQuadFactor T w₁ w₂ L m by rw [hnorm]
  obtain ⟨hderiv_V, hD_F⟩ := rkQuadWave_stageDeriv_and_defect hExp hNode c hw hΔx Δt tₙ
  let V : Fin s → ℕ → ℝ := rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ u₀ (0, t))
    (fun j ↦ u₀ ((j : ℝ) * Δx, tₙ))
  let F : Fin s → ℕ → ℝ := rkQuadWaveDefectSum T w₁ w₂ L
  let D : (ℕ → ℝ) → (ℕ → ℝ) := interiorStencilOp w₁ w₂
  let σVec : ℕ → ℝ := secondMomentVec w₁ w₂
  rw [localTruncationError_def, rkBoundaryStep_pos_node _ _ _ _ _ _ _ _ _ hm]
  have hinit_m : u₀ ((m : ℝ) * Δx, tₙ) = (1 / 2) * (m : ℝ) ^ 2 := by
    dsimp [u₀]; field_simp [hΔx]; ring
  have hu_end : u₀ ((m : ℝ) * Δx, tₙ + Δt) = (1 / 2) * ((m : ℝ) - L) ^ 2 := by
    dsimp [u₀, L]; field_simp [hΔx]; ring
  have hstep_sum : Δt * (∑ k : Fin s, T.weights k * (-c * semiDiscreteDeriv w₁ w₂ Δx (V k) m)) =
      -L * (∑ k : Fin s, T.weights k) * ((m : ℝ) + σVec m) +
        L ^ 2 * (∑ k : Fin s, T.weights k * T.nodes k) -
        L * ∑ k : Fin s, T.weights k * D (F k) m := by
    have hrew : Δt * (∑ k : Fin s, T.weights k * (-c * semiDiscreteDeriv w₁ w₂ Δx (V k) m)) =
        ∑ k : Fin s, (-L * T.weights k) * dimensionlessDeriv w₁ w₂ (V k) m := by
      simp only [semiDiscreteDeriv_def, L, div_eq_mul_inv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcongr : (∑ k : Fin s, (-L * T.weights k) * dimensionlessDeriv w₁ w₂ (V k) m) =
        ∑ k : Fin s, ((-L * ((m : ℝ) + σVec m)) * T.weights k +
          L ^ 2 * (T.weights k * T.nodes k) - L * (T.weights k * D (F k) m)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hderiv_V k hm]; dsimp [D, F, σVec]; ring
    rw [hrew, hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have htail : -L * (∑ k : Fin s, T.weights k * D (F k) m) = ∑ r ∈ Finset.range s,
      (betaCoeff T r * L ^ (r + 2) * (D^[r + 1] σVec m) +
        alphaCoeff T r * L ^ (r + 3) * (D^[r + 1] (fun _ ↦ 1) m)) := by
    dsimp only [D, F, L, σVec]; rw [Finset.mul_sum]; simp_rw [hD_F, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [betaCoeff_def, alphaCoeff_def, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ (-1 : ℝ) r]; ring
  rw [hinit_m, hu_end, show rkBoundaryStages T c w₁ w₂ Δx Δt tₙ (fun t ↦ u₀ (0, t))
      (fun j ↦ u₀ ((j : ℝ) * Δx, tₙ)) = V from rfl, hstep_sum,
    sub_eq_add_neg _ (L * ∑ k : Fin s, T.weights k * D (F k) m), ← neg_mul, htail,
    truncationQuadFactor_def, coeffP_def, ButcherTableau.isOrderOne_iff.mp hOrd1]
  dsimp [D, σVec]; ring

/-! ### 3. Characteristic Representation and Repaired General Boundary Truncation Theorem -/

/-- Characteristic traveling-wave representation for $C^1$ solutions of the linear advection PDE
$u_t(x, t) + c\, u_x(x, t) = 0$: every solution satisfies $u(x, t) = u(x - c(t - t_0), t_0)$, and
for $c \neq 0$, $u(x, t) = g(t - x / c)$ where $g(t) = u(0, t)$. -/
theorem eq_travelingWave_of_advection_pde {u : ℝ × ℝ → ℝ} {c : ℝ}
    (hu : ContDiff ℝ 1 u)
    (hpde : ∀ x t : ℝ,
      deriv (fun τ ↦ u (x, τ)) t + c * deriv (fun ξ ↦ u (ξ, t)) x = 0) :
    (∀ x t t₀ : ℝ, u (x, t) = u (x - c * (t - t₀), t₀)) ∧
      (c ≠ 0 → ∀ x t : ℝ, u (x, t) = u (0, t - x / c)) := by
  have hdiff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hconst : ∀ x₀ t₀ τ : ℝ, u (x₀ + c * τ, t₀ + τ) = u (x₀, t₀) := by
    intro x₀ t₀
    let γ : ℝ → ℝ × ℝ := fun τ ↦ (x₀ + c * τ, t₀ + τ)
    have hderiv0 : ∀ τ : ℝ, HasDerivAt (u ∘ γ) 0 τ := fun τ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ x₀ + c * r) c τ := by
        simpa using ((hasDerivAt_id τ).const_mul c).const_add x₀
      have h2 : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 τ := by
        simpa using (hasDerivAt_id τ).const_add t₀
      have hγ : HasDerivAt γ (c, 1) τ := HasDerivAt.prodMk h1 h2
      have hp1 : HasDerivAt (fun ξ : ℝ ↦ (ξ, t₀ + τ)) (1, 0) (x₀ + c * τ) :=
        HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _)
      have hp2 : HasDerivAt (fun r : ℝ ↦ (x₀ + c * τ, r)) (0, 1) (t₀ + τ) :=
        HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _)
      have hux : HasDerivAt (fun ξ ↦ u (ξ, t₀ + τ)) ((fderiv ℝ u (γ τ)) (1, 0)) (x₀ + c * τ) :=
        HasFDerivAt.comp_hasDerivAt (x₀ + c * τ) (hdiff (γ τ)).hasFDerivAt hp1
      have hut : HasDerivAt (fun r ↦ u (x₀ + c * τ, r)) ((fderiv ℝ u (γ τ)) (0, 1)) (t₀ + τ) :=
        HasFDerivAt.comp_hasDerivAt (t₀ + τ) (hdiff (γ τ)).hasFDerivAt hp2
      have hchain : HasDerivAt (u ∘ γ) ((fderiv ℝ u (γ τ)) (c, 1)) τ :=
        HasFDerivAt.comp_hasDerivAt τ (hdiff (γ τ)).hasFDerivAt hγ
      have hdecomp : (c, (1 : ℝ)) = c • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have hval : (fderiv ℝ u (γ τ)) (c, 1) = 0 := by
        rw [hdecomp, map_add, map_smul, smul_eq_mul, ← hux.deriv, ← hut.deriv, add_comm]
        exact hpde (x₀ + c * τ) (t₀ + τ)
      exact hval ▸ hchain
    have hfn := is_const_of_deriv_eq_zero (fun τ ↦ (hderiv0 τ).differentiableAt)
      fun τ ↦ (hderiv0 τ).deriv
    intro τ; simpa [γ] using hfn τ 0
  refine ⟨fun x t t₀ ↦ ?_, fun hc x t ↦ ?_⟩
  · have h := hconst (x - c * (t - t₀)) t₀ (t - t₀)
    have hx : x - c * (t - t₀) + c * (t - t₀) = x := by ring
    have ht : t₀ + (t - t₀) = t := by ring
    rw [hx, ht] at h; exact h
  · have h := hconst 0 (t - x / c) (x / c)
    have hx : 0 + c * (x / c) = x := by field_simp [hc]; ring
    have ht : t - x / c + x / c = t := by ring
    rw [hx, ht] at h; exact h

/-- **Repaired General $s$-Stage Explicit RK Boundary Truncation Theorem**: for any explicit,
node-consistent, order-1 Butcher tableau `T`, consistent 5-point near-boundary closures `(w₁, w₂)`,
advection speed `c > 0`, fixed CFL ratio `lam > 0` (`Δx = c * Δt / lam`), and $C^3$ solution `u`
of $u_t + c\, u_x = 0$ with boundary trace $g(t) = u(0, t)$, the one-step local truncation error at
every grid node `1 ≤ m` satisfies
`localTruncationError … - leadingTruncationCoeff T w₁ w₂ lam m * Δt^2 * g''(tₙ) = O(Δt^3)` as
`Δt → 0⁺`. -/
theorem general_rk_boundary_truncation_isBigO {s : ℕ} {T : ButcherTableau s}
    (hExp : T.IsExplicit) (hNode : T.IsNodeConsistent) (hOrd1 : T.IsOrderOne)
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) {w₁ w₂ : Fin 5 → ℝ}
    (hw : IsConsistentClosurePair w₁ w₂) {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 3 u)
    (hpde : ∀ x t : ℝ,
      deriv (fun τ ↦ u (x, τ)) t + c * deriv (fun ξ ↦ u (ξ, t)) x = 0)
    (tₙ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    let g : ℝ → ℝ := fun t ↦ u (0, t)
    (fun Δt ↦
      localTruncationError T c w₁ w₂ (c * Δt / lam) Δt u tₙ m -
        leadingTruncationCoeff T w₁ w₂ lam m * Δt ^ 2 * iteratedDeriv 2 g tₙ)
      =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3) := by
  intro g
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hwave : ∀ x t : ℝ, u (x, t) = g (t - x / c) :=
    (eq_travelingWave_of_advection_pde (hu.of_le (by norm_num)) hpde).2 hc_ne
  have hg : ContDiff ℝ 3 g := hu.comp (contDiff_const.prodMk contDiff_id)
  let P₂ : ℝ → ℝ := fun τ ↦
    g tₙ + (τ - tₙ) * deriv g tₙ + (1 / 2) * (τ - tₙ) ^ 2 * iteratedDeriv 2 g tₙ
  let R₃ : ℝ → ℝ := fun τ ↦ g τ - P₂ τ
  let uP : ℝ × ℝ → ℝ := fun p ↦ P₂ (p.2 - p.1 / c)
  let uR : ℝ × ℝ → ℝ := fun p ↦ R₃ (p.2 - p.1 / c)
  have hu_split : u = fun p ↦ uP p + uR p := by
    ext ⟨x, t⟩; rw [hwave x t]; dsimp [uP, uR, R₃]; ring
  let bmax : ℝ := 1 + ∑ r : Fin s, |T.nodes r|
  let Rrad : ℝ := bmax + ((m + 4 * s + 5 : ℕ) : ℝ) / lam
  have hnodes_nn : 0 ≤ ∑ r : Fin s, |T.nodes r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcone_nn : 0 ≤ ((m + 4 * s + 5 : ℕ) : ℝ) / lam := by positivity
  have h1_le_Rrad : 1 ≤ Rrad := by dsimp [Rrad, bmax]; linarith
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuous_iteratedDeriv' 3).abs.continuousOn (s := Set.Icc (tₙ - Rrad) (tₙ + Rrad))
  let M₃ : ℝ := max C₀ 0
  have hM₃_nn : 0 ≤ M₃ := le_max_right C₀ 0
  have hM₃ : ∀ ξ ∈ Set.Icc (tₙ - Rrad) (tₙ + Rrad), |iteratedDeriv 3 g ξ| ≤ M₃ := fun ξ hξ ↦ by
    have h1 := hC₀ ξ hξ; rw [Real.norm_eq_abs, abs_abs] at h1; exact h1.trans (le_max_left C₀ 0)
  have hR₃_scaled : ∀ {α Δt : ℝ}, 0 < Δt → Δt ≤ 1 → |α| ≤ Rrad →
      |R₃ (tₙ + α * Δt)| ≤ M₃ / 6 * Rrad ^ 3 * Δt ^ 3 := by
    intro α Δt hΔt0 hΔt1 hα
    have hh : |α * Δt| ≤ Rrad := by rw [abs_mul, abs_of_pos hΔt0]; nlinarith [abs_nonneg α]
    have h_abs := abs_le.mp hh
    have hy : tₙ ∈ Set.Icc (tₙ - Rrad) (tₙ + Rrad) := ⟨by linarith, by linarith⟩
    have hyh : tₙ + α * Δt ∈ Set.Icc (tₙ - Rrad) (tₙ + Rrad) := ⟨by linarith, by linarith⟩
    have hrem := abs_lagrange_taylor_remainder_le_of_Icc (n := 2) hg hM₃ hy hyh
    have h2fac : ((2 ! : ℝ))⁻¹ = (1 / 2 : ℝ) := by norm_num
    have h3fac : ((3 ! : ℝ)) = 6 := by norm_num
    have hsum : (∑ r ∈ Finset.range 3, ((r ! : ℝ)⁻¹ * (α * Δt) ^ r) * iteratedDeriv r g tₙ) =
        P₂ (tₙ + α * Δt) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, iteratedDeriv_zero,
        Nat.factorial_one, pow_one, iteratedDeriv_one, h2fac, P₂]
      ring
    rw [hsum] at hrem
    have hrem' : |R₃ (tₙ + α * Δt)| ≤ M₃ / 6 * (|α| ^ 3 * Δt ^ 3) := by
      simpa [R₃, h3fac, abs_mul, abs_of_pos hΔt0, mul_pow] using hrem
    exact hrem'.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hα 3) (by positivity))
      (by positivity)).trans_eq (by ring))
  let C_R : ℝ := (rkStepSupFactor T w₁ w₂ lam + 1) * (M₃ / 6 * Rrad ^ 3)
  refine Asymptotics.IsBigO.of_bound C_R ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with Δt ⟨hΔt0, hΔt1⟩
  let Δx : ℝ := c * Δt / lam
  have hΔx_ne : Δx ≠ 0 := ne_of_gt (by dsimp [Δx]; positivity)
  have hratio : c * Δt / Δx = lam := by dsimp [Δx]; field_simp [hc_ne, ne_of_gt hΔt0, hlam_ne]
  have huP_decomp : uP = fun p ↦
      (g tₙ + (-deriv g tₙ / c) * (p.1 - c * (p.2 - tₙ))) +
        (1 / 2) * (iteratedDeriv 2 g tₙ / c ^ 2) * (p.1 - c * (p.2 - tₙ)) ^ 2 := by
    ext ⟨x, t⟩; dsimp [uP, P₂]; field_simp [hc_ne]; ring
  have hτ_P : localTruncationError T c w₁ w₂ Δx Δt uP tₙ m =
      leadingTruncationCoeff T w₁ w₂ lam m * Δt ^ 2 * iteratedDeriv 2 g tₙ := by
    rw [huP_decomp, localTruncationError_add, localTruncationError_add,
      localTruncationError_const T c hw, localTruncationError_linearWave hExp hNode hOrd1 c hw
        hΔx_ne, localTruncationError_quadWave hExp hNode hOrd1 c hw hΔx_ne Δt tₙ _ hm,
      hratio, leadingTruncationCoeff_def]
    dsimp [Δx]; field_simp [hc_ne, hlam_ne]; ring
  have hτ_split : localTruncationError T c w₁ w₂ Δx Δt u tₙ m -
      leadingTruncationCoeff T w₁ w₂ lam m * Δt ^ 2 * iteratedDeriv 2 g tₙ =
      localTruncationError T c w₁ w₂ Δx Δt uR tₙ m := by
    conv_lhs => rw [hu_split]
    rw [localTruncationError_add, hτ_P]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hΔt0, hτ_split,
    localTruncationError_def]
  let B : ℝ := M₃ / 6 * Rrad ^ 3 * Δt ^ 3
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hstep_le : |rkBoundaryStep T c w₁ w₂ Δx Δt tₙ (fun t ↦ uR (0, t))
      (fun j ↦ uR ((j : ℝ) * Δx, tₙ)) m| ≤ rkStepSupFactor T w₁ w₂ lam * B := by
    rw [← hratio]
    refine abs_rkBoundaryStep_le_of_cone_bound T c w₁ w₂ Δx Δt tₙ hB_nn ?_ (fun r ↦ ?_) m
      fun j hj ↦ ?_
    · simpa [uR, B] using hR₃_scaled (α := 1) hΔt0 hΔt1 (by simpa using h1_le_Rrad)
    · have hcr : |T.nodes r| ≤ Rrad := by
        have hmem := Finset.single_le_sum (f := fun i : Fin s ↦ |T.nodes i|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
        dsimp [Rrad, bmax]; linarith
      simpa [uR, B] using hR₃_scaled hΔt0 hΔt1 hcr
    · have hjx : tₙ - ((j : ℝ) * Δx) / c = tₙ + (-((j : ℝ) / lam)) * Δt := by
        dsimp [Δx]; field_simp [hc_ne, hlam_ne]; ring
      have hjl : |-((j : ℝ) / lam)| ≤ Rrad := by
        rw [abs_neg, abs_of_nonneg (by positivity)]
        have hj_lt : (j : ℝ) ≤ ((m + 4 * s + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ _)
        have hdiv := div_le_div_of_nonneg_right hj_lt hlam.le
        dsimp [Rrad, bmax]; linarith
      dsimp [uR]; rw [hjx]; exact hR₃_scaled hΔt0 hΔt1 hjl
  have hend_le : |uR ((m : ℝ) * Δx, tₙ + Δt)| ≤ B := by
    have hmx : tₙ + Δt - ((m : ℝ) * Δx) / c = tₙ + (1 - (m : ℝ) / lam) * Δt := by
      dsimp [Δx]; field_simp [hc_ne, hlam_ne]; ring
    have hml : |1 - (m : ℝ) / lam| ≤ Rrad := by
      have h1 : |1 - (m : ℝ) / lam| ≤ 1 + (m : ℝ) / lam :=
        (abs_sub _ _).trans (by rw [abs_one, abs_of_nonneg (by positivity)])
      have hm_le_nat : (m : ℝ) ≤ ((m + 4 * s + 5 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      have hm_le := div_le_div_of_nonneg_right hm_le_nat hlam.le
      dsimp [Rrad, bmax]; linarith
    dsimp [uR]; rw [hmx]; exact hR₃_scaled hΔt0 hΔt1 hml
  exact ((abs_sub _ _).trans (add_le_add hstep_le hend_le)).trans_eq (by dsimp [C_R, B]; ring)

/-- Literal leading truncation expression printed in `arXiv:2604.09183v1`, with the node-`1`
two-hop term suppressed as stated in the preprint prose. -/
noncomputable def paperTauFormula {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt : ℝ) (u_xx_m g_tt : ℝ) (m : ℕ) : ℝ :=
  let wm0 := match m with | 1 => w₁ 0 | 2 => w₂ 0 | _ => 0
  let γ1 := -(c * wm0 / Δx) * g_tt
  let γ2 := if m = 1 then 0 else -(c * w₁ 0 / Δx) * g_tt
  Δt ^ 2 * (coeffP T * c ^ 2 * u_xx_m + coeffQ T * g_tt + coeffR T * γ1 + coeffS T * γ2)

theorem paperTauFormula_def {s : ℕ} (T : ButcherTableau s) (c : ℝ) (w₁ w₂ : Fin 5 → ℝ)
    (Δx Δt : ℝ) (u_xx_m g_tt : ℝ) (m : ℕ) :
    paperTauFormula T c w₁ w₂ Δx Δt u_xx_m g_tt m =
      let wm0 := match m with | 1 => w₁ 0 | 2 => w₂ 0 | _ => 0
      let γ1 := -(c * wm0 / Δx) * g_tt
      let γ2 := if m = 1 then 0 else -(c * w₁ 0 / Δx) * g_tt
      Δt ^ 2 *
        (coeffP T * c ^ 2 * u_xx_m + coeffQ T * g_tt + coeffR T * γ1 + coeffS T * γ2) := rfl

theorem interiorStencilOp_iterate_zero (w₁ w₂ : Fin 5 → ℝ) (r m : ℕ) :
    ((interiorStencilOp w₁ w₂)^[r + 1] (fun _ ↦ (0 : ℝ))) m = 0 := by
  have hf : (interiorStencilOp w₁ w₂)^[r + 1] (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    induction r with
    | zero => ext; simp
    | succ r ih => rw [Function.iterate_succ_apply', ih]; ext; simp
  rw [hf]

theorem interiorStencilOp_const_one_at_three_four (w₁ w₂ : Fin 5 → ℝ) :
    interiorStencilOp w₁ w₂ (fun _ ↦ 1) 3 = 1 / 30 ∧
      interiorStencilOp w₁ w₂ (fun _ ↦ 1) 4 = 0 := by
  refine ⟨?_, ?_⟩
  · change upwind5Raw (0 + 3) (fun j ↦ if j = 0 then 0 else 1) = 1 / 30
    rw [upwind5Raw_def, Fin.sum_univ_six]; norm_num
  · change upwind5Raw (1 + 3) (fun j ↦ if j = 0 then 0 else 1) = 0
    rw [upwind5Raw_def, Fin.sum_univ_six]; norm_num

private theorem fin3_vals :
    (0 : Fin 3).1 = 0 ∧ (1 : Fin 3).1 = 1 ∧ (2 : Fin 3).1 = 2 := ⟨rfl, rfl, rfl⟩

private theorem fin5_vals :
    (0 : Fin 5).1 = 0 ∧ (1 : Fin 5).1 = 1 ∧ (2 : Fin 5).1 = 2 ∧
      (3 : Fin 5).1 = 3 ∧ (4 : Fin 5).1 = 4 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem shuOsher_coeffs :
    coeffP shuOsherRK3Tableau = 0 ∧ coeffQ shuOsherRK3Tableau = 1 / 6 ∧
      coeffR shuOsherRK3Tableau = 1 / 6 ∧ coeffS shuOsherRK3Tableau = 0 ∧
      alphaCoeff shuOsherRK3Tableau 0 = 0 ∧ alphaCoeff shuOsherRK3Tableau 1 = -1 / 12 := by
  have hOrd3 := shuOsherRK3Tableau_isOrderThree
  have hExp := shuOsherRK3Tableau_isExplicit
  have hP : coeffP shuOsherRK3Tableau = 0 := coeffP_eq_zero_of_isOrderTwo hOrd3.isOrderTwo
  have hQ : coeffQ shuOsherRK3Tableau = 1 / 6 := coeffQ_eq_one_sixth_of_isOrderThree hOrd3
  have hR : coeffR shuOsherRK3Tableau = 1 / 6 :=
    coeffR_eq_one_sixth_of_isExplicit_isOrderThree hExp hOrd3
  have hS : coeffS shuOsherRK3Tableau = 0 := by
    simp only [coeffS_def, Fin.sum_univ_three, fin3_vals,
      shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
      shuOsherRK3Tableau_weights_two, shuOsherRK3Tableau_matrix_one_zero,
      shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_nodes_zero, shuOsherRK3Tableau_nodes_one]
    norm_num
  have ha0 : alphaCoeff shuOsherRK3Tableau 0 = 0 := by rw [alphaCoeff_zero, hQ, hR, sub_self]
  have ha1 : alphaCoeff shuOsherRK3Tableau 1 = -1 / 12 := by
    rw [alphaCoeff_one, hS]
    simp only [strictMatrixMulVec_def, Fin.sum_univ_three, fin3_vals,
      shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
      shuOsherRK3Tableau_weights_two, shuOsherRK3Tableau_matrix_one_zero,
      shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_nodes_zero, shuOsherRK3Tableau_nodes_one]
    norm_num
  exact ⟨hP, hQ, hR, hS, ha0, ha1⟩

/-- Counterexample refuting `paperTauFormula` on `shuOsherRK3Tableau` paired with consistent
fourth-order closures `(taylor4Stencil1, taylor4Stencil2)` at CFL `lam = 1 / 2` and smooth
quadratic traveling wave `u(x, t) = (1 / 2) * (x - t) ^ 2`: at node `m = 2`, the discrepancy
equals `(1 / 144) * Δt - (707 / 4320) * Δt ^ 2` (and `(-11 / 72) * Δt ^ 2 + (13 / 1080) * Δt ^ 4`
when `Δx = 1`), which is not `=O[𝓝[>] 0] (fun Δt ↦ Δt ^ 3)`. -/
theorem thm_general_paper_formula_counterexample :
    shuOsherRK3Tableau.IsExplicit ∧ shuOsherRK3Tableau.IsNodeConsistent ∧
      shuOsherRK3Tableau.IsOrderThree ∧ IsConsistentClosurePair taylor4Stencil1 taylor4Stencil2 ∧
      (∀ Δt > 0,
        let u : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * (p.1 - p.2) ^ 2
        localTruncationError shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt u 0 2
          - paperTauFormula shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt 1 1 2
          = (1 / 144) * Δt - (707 / 4320) * Δt ^ 2) ∧
      (∀ Δt > 0,
        let u : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * (p.1 - p.2) ^ 2
        localTruncationError shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 1 Δt u 0 2
          - paperTauFormula shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 1 Δt 1 1 2
          = (-11 / 72) * Δt ^ 2 + (13 / 1080) * Δt ^ 4) ∧
      ¬ ((fun Δt : ℝ ↦
          let u : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * (p.1 - p.2) ^ 2
          localTruncationError shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt u 0
            2 - paperTauFormula shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt 1
              1 2)
        =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3)) := by
  obtain ⟨hP, hQ, hR, hS, ha0, ha1⟩ := shuOsher_coeffs
  have hExp := shuOsherRK3Tableau_isExplicit
  have hNode := shuOsherRK3Tableau_isNodeConsistent
  have hOrd3 := shuOsherRK3Tableau_isOrderThree
  have hw := isConsistentClosurePair_taylor4
  have hσ0 : secondMomentVec taylor4Stencil1 taylor4Stencil2 = fun _ ↦ 0 := by
    ext j; rcases j with _ | _ | _ | k <;> simp
  have ht1_0 : taylor4Stencil1 0 = -1 / 4 := rfl
  have ht2 : taylor4Stencil2 0 = 1 / 12 ∧ taylor4Stencil2 1 = -2 / 3 ∧ taylor4Stencil2 2 = 0 ∧
      taylor4Stencil2 3 = 2 / 3 ∧ taylor4Stencil2 4 = -1 / 12 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ht2_0, ht2_1, ht2_2, ht2_3, ht2_4⟩ := ht2
  have hd1 : interiorStencilOp taylor4Stencil1 taylor4Stencil2 (fun _ ↦ 1) 1 = 1 / 4 := by
    rw [interiorStencilOp_const_one_at_one _ hw.1.1, ht1_0]; norm_num
  have hd2 : interiorStencilOp taylor4Stencil1 taylor4Stencil2 (fun _ ↦ 1) 2 = -1 / 12 := by
    rw [interiorStencilOp_const_one_at_two _ hw.2.1, ht2_0]; norm_num
  obtain ⟨hd3, hd4⟩ := interiorStencilOp_const_one_at_three_four taylor4Stencil1 taylor4Stencil2
  have hD2 : ((interiorStencilOp taylor4Stencil1 taylor4Stencil2)^[2] (fun _ ↦ (1 : ℝ))) 2 =
      -13 / 90 := by
    rw [Function.iterate_succ_apply', Function.iterate_one,
      interiorStencilOp_def _ _ (interiorStencilOp _ _ _), dimensionlessDeriv_two,
      boundaryStencilRaw_def, Fin.sum_univ_five]
    simp only [fin5_vals, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [hd1, hd2, hd3, hd4, ht2_0, ht2_1, ht2_2, ht2_3, ht2_4]
    norm_num
  have hquad : ∀ (Δx : ℝ) (_ : Δx ≠ 0) (Δt : ℝ),
      localTruncationError shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 Δx Δt
        (fun p ↦ (1 / 2) * (p.1 - p.2) ^ 2) 0 2 = (13 / 1080) * Δt ^ 4 / Δx ^ 2 := by
    intro Δx hΔx Δt
    have hu : (fun p : ℝ × ℝ ↦ (1 / 2) * (p.1 - p.2) ^ 2) =
        fun p ↦ (1 / 2) * (1 : ℝ) * (p.1 - 1 * (p.2 - 0)) ^ 2 := by ext; ring
    rw [hu, localTruncationError_quadWave hExp hNode hOrd3.isOrderOne 1 hw hΔx Δt 0 1 (by omega),
      truncationQuadFactor_def, hP, hσ0, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, ha0, ha1, alphaCoeff_eq_zero_of_le_three le_rfl hExp hNode le_rfl,
      show 1 + 1 = 2 from rfl, hD2]
    simp only [interiorStencilOp_iterate_zero, mul_zero, zero_add, neg_zero, zero_mul, sub_zero,
      show 1 + 3 = 4 from rfl]
    field_simp [hΔx]; ring
  have hcfl : ∀ Δt > 0,
      localTruncationError shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt
        (fun p ↦ (1 / 2) * (p.1 - p.2) ^ 2) 0 2 -
        paperTauFormula shuOsherRK3Tableau 1 taylor4Stencil1 taylor4Stencil2 (2 * Δt) Δt 1 1 2 =
        (1 / 144) * Δt - (707 / 4320) * Δt ^ 2 := fun Δt hΔt ↦ by
    have h2Δt : 2 * Δt ≠ 0 := by linarith
    rw [hquad (2 * Δt) h2Δt Δt, paperTauFormula_def, hP, hQ, hR, hS]
    dsimp only; rw [ht1_0, ht2_0]
    field_simp [ne_of_gt hΔt]; ring
  refine ⟨hExp, hNode, hOrd3, hw, hcfl, fun Δt _ ↦ ?_, fun hO ↦ ?_⟩
  · dsimp only
    rw [hquad 1 one_ne_zero Δt, paperTauFormula_def, hP, hQ, hR, hS]
    dsimp only; rw [ht1_0, ht2_0]; norm_num; ring
  · obtain ⟨C, hCs⟩ := Asymptotics.isBigO_iff.mp hO
    let M : ℝ := max C 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hr2 : 0 < min (1 / 100 : ℝ) (1 / (500 * M)) := by positivity
    obtain ⟨δ, hbound, hδpos, hδle⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem hCs (Ioc_mem_nhdsGT hr2))
    have hδ_small : δ ≤ 1 / 100 := hδle.trans (min_le_left _ _)
    have hδ_M : δ ≤ 1 / (500 * M) := hδle.trans (min_le_right _ _)
    simp only [Set.mem_ofPred_eq, hcfl δ hδpos, Real.norm_eq_abs, abs_pow, abs_of_pos hδpos]
      at hbound
    have hpos_lhs : (1 / 288 : ℝ) * δ ≤ (1 / 144 : ℝ) * δ - (707 / 4320 : ℝ) * δ ^ 2 := by
      nlinarith
    have habs_ge : (1 / 288 : ℝ) * δ ≤ |(1 / 144 : ℝ) * δ - (707 / 4320 : ℝ) * δ ^ 2| :=
      hpos_lhs.trans (le_abs_self _)
    have h1 : (1 / 288 : ℝ) * δ ≤ M * δ ^ 3 :=
      (habs_ge.trans hbound).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
    have hMδ : M * δ ≤ 1 / 500 := by
      have hmul := mul_le_mul_of_nonneg_left hδ_M hMpos.le
      have hsimp : M * (1 / (500 * M)) = 1 / 500 := by field_simp [ne_of_gt hMpos]
      linarith
    have hδ2 : δ ^ 2 ≤ 1 / 10000 := by nlinarith
    have h2 : M * δ ^ 3 = (M * δ) * δ ^ 2 := by ring
    nlinarith

end Papers.arxiv_2604_09183
