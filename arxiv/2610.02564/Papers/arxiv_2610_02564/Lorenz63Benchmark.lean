module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, John Harlim, Senwei Liang,
   "Learning Closure of Dynamical Systems with Kernel Ridge Regression", arXiv:2610.02564,
   https://arxiv.org/abs/2610.02564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2610_02564.ClosureErrorTheory
public import Papers.arxiv_2610_02564.KRRAndDM

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Lorenz–63 Benchmark, Prediction Metrics, and Training Schedules

This module formalizes Section "Lorenz--63 benchmark: An ODE example" of Evan Habbershaw,
John Harlim, and Senwei Liang, *Learning Closure of Dynamical Systems with Kernel Ridge Regression*
(`arXiv:2610.02564`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_02564.lorenz63Field`, `lorenz63ResolvedField`, `lorenz63UnresolvedField`,
  `lorenz63Jacobian`, `lorenz63Symmetry`, `lorenz63EquilibriumPos`, `lorenz63EquilibriumNeg`:
  the Lorenz–63 vector field, resolved/unresolved decomposition via `concatState`, local Lipschitz
  bounds on closed balls, exact Fréchet derivative with constant negative divergence
  $-(\sigma + 1 + \beta)$ ($-41/3$ at standard parameters), $\mathbb{Z}_2$ reflection symmetry,
  equilibria, and Heun endpoint vs RK4 stage coupling (`lorenz63HeunStep`, `lorenz63RK4Step`).
* `Papers.arxiv_2610_02564.standardizedRMSE`, `validPredictionIndex`, `validPredictionTime`,
  `cosineAnnealingLR`, `lstmStepOps`: standardized prediction error metric $\mathcal{E}_i$ with
  metric properties, Valid Prediction Time (VPT) with prefix and monotonicity properties, cosine
  annealing learning-rate schedule bounds and monotonicity, and $O(m h^2)$ LSTM per-step cost.
* Concrete non-vacuity witnesses for Lorenz–63 divergence and equilibria, hybrid Heun stepping,
  VPT evaluation, and cosine annealing endpoints.

## Source correspondence

* `02_sections.tex` (Section "Lorenz--63 benchmark: An ODE
  example", `eq:L63`, `eq:L63VPT`, `eq:L63NormalizedError`, cosine annealing schedule, LSTM
  operation scaling).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02564

open Matrix
open scoped BigOperators InnerProductSpace Matrix

/-! ### Part 1: Lorenz–63 ODE System, Regularity, Divergence, Symmetries, and Coupling -/

section Lorenz63

/-- Standard Lorenz–63 Prandtl number $\sigma = 10$. -/
def lorenzSigma : ℝ := 10
/-- Standard Lorenz–63 Rayleigh number $\rho = 28$. -/
def lorenzRho : ℝ := 28
/-- Standard Lorenz–63 geometric factor $\beta = 8 / 3$. -/
def lorenzBeta : ℝ := 8 / 3

/-- Full 3D Lorenz–63 vector field `(σ (y - x), x (ρ - z) - y, x y - β z)`. -/
def lorenz63Field (sigma rho beta : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![sigma * (z 1 - z 0), z 0 * (rho - z 2) - z 1, z 0 * z 1 - beta * z 2]

/-- Unfolding formula for `lorenz63Field`. -/
theorem lorenz63Field_def (sigma rho beta : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field sigma rho beta z =
      WithLp.toLp 2 ![sigma * (z 1 - z 0), z 0 * (rho - z 2) - z 1, z 0 * z 1 - beta * z 2] := by
  rfl

/-- Coordinatewise evaluation of `lorenz63Field`. -/
@[simp, grind =]
theorem lorenz63Field_apply (sigma rho beta : ℝ) (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lorenz63Field sigma rho beta z i =
      ![sigma * (z 1 - z 0), z 0 * (rho - z 2) - z 1, z 0 * z 1 - beta * z 2] i := by rfl

/-- Resolved 2D Lorenz–63 vector field `(σ (y - x), x (ρ - z) - y)`. -/
def lorenz63ResolvedField (sigma rho : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![sigma * (x 1 - x 0), x 0 * (rho - y 0) - x 1]

/-- Unfolding formula for `lorenz63ResolvedField`. -/
theorem lorenz63ResolvedField_def (sigma rho : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1)) :
    lorenz63ResolvedField sigma rho x y =
      WithLp.toLp 2 ![sigma * (x 1 - x 0), x 0 * (rho - y 0) - x 1] := by rfl

/-- Coordinatewise evaluation of `lorenz63ResolvedField`. -/
@[simp, grind =]
theorem lorenz63ResolvedField_apply (sigma rho : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 2) :
    lorenz63ResolvedField sigma rho x y i =
      ![sigma * (x 1 - x 0), x 0 * (rho - y 0) - x 1] i := by rfl

/-- Unresolved 1D Lorenz–63 vector field `x₀ x₁ - β z`. -/
def lorenz63UnresolvedField (beta : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x 0 * x 1 - beta * y 0]

/-- Unfolding formula for `lorenz63UnresolvedField`. -/
theorem lorenz63UnresolvedField_def (beta : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1)) :
    lorenz63UnresolvedField beta x y = WithLp.toLp 2 ![x 0 * x 1 - beta * y 0] := by rfl

/-- Coordinatewise evaluation of `lorenz63UnresolvedField`. -/
@[simp, grind =]
theorem lorenz63UnresolvedField_apply (beta : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    lorenz63UnresolvedField beta x y i = ![x 0 * x 1 - beta * y 0] i := by rfl

/-- Concatenating `lorenz63ResolvedField` and `lorenz63UnresolvedField` recovers `lorenz63Field`. -/
theorem concatState_lorenz63Resolved_unresolved (sigma rho beta : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1)) :
    concatState (lorenz63ResolvedField sigma rho x y) (lorenz63UnresolvedField beta x y) =
      lorenz63Field sigma rho beta (concatState x y) := by
  ext i; fin_cases i <;> simp [lorenz63Field_apply, concatState_apply, Fin.addCases]

private lemma abs_apply_le_norm_euclidean {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |z i| ≤ ‖z‖ := by
  have hsq : |z i| ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [Real.norm_eq_abs] using Finset.single_le_sum (f := fun j : Fin n ↦ |z j| ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (norm_nonneg z)

private lemma norm_euclidean_three_le {w : EuclideanSpace ℝ (Fin 3)} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h0 : |w 0| ≤ a) (h1 : |w 1| ≤ b) (h2 : |w 2| ≤ c) :
    ‖w‖ ≤ a + b + c := by
  have hsq : ‖w‖ ^ 2 ≤ (a + b + c) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    have hs0 : |w 0| ^ 2 ≤ a ^ 2 := by nlinarith [abs_nonneg (w 0)]
    have hs1 : |w 1| ^ 2 ≤ b ^ 2 := by nlinarith [abs_nonneg (w 1)]
    have hs2 : |w 2| ^ 2 ≤ c ^ 2 := by nlinarith [abs_nonneg (w 2)]
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma norm_euclidean_two_le {w : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : |w 0| ≤ a) (h1 : |w 1| ≤ b) :
    ‖w‖ ≤ a + b := by
  have hsq : ‖w‖ ^ 2 ≤ (a + b) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    have hs0 : |w 0| ^ 2 ≤ a ^ 2 := by nlinarith [abs_nonneg (w 0)]
    have hs1 : |w 1| ^ 2 ≤ b ^ 2 := by nlinarith [abs_nonneg (w 1)]
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- Explicit Lipschitz constant for `lorenz63Field sigma rho beta` on the closed ball
`Metric.closedBall 0 R`. -/
def lorenz63LipschitzConst (sigma rho beta R : ℝ) : ℝ :=
  2 * |sigma| + |rho| + |beta| + 4 * max R 0 + 1

/-- Unfolding formula for `lorenz63LipschitzConst`. -/
theorem lorenz63LipschitzConst_def (sigma rho beta R : ℝ) :
    lorenz63LipschitzConst sigma rho beta R =
      2 * |sigma| + |rho| + |beta| + 4 * max R 0 + 1 := by rfl

/-- Nonnegativity of `lorenz63LipschitzConst`. -/
lemma lorenz63LipschitzConst_nonneg (sigma rho beta R : ℝ) :
    0 ≤ lorenz63LipschitzConst sigma rho beta R := by
  unfold lorenz63LipschitzConst
  positivity

/-- Explicit local Lipschitz bound for `lorenz63Field` on `Metric.closedBall 0 R`. -/
theorem lorenz63Field_lipschitzOn_closedBall (sigma rho beta R : ℝ)
    {z₁ z₂ : EuclideanSpace ℝ (Fin 3)}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :
    ‖lorenz63Field sigma rho beta z₁ - lorenz63Field sigma rho beta z₂‖ ≤
      lorenz63LipschitzConst sigma rho beta R * ‖z₁ - z₂‖ := by
  have hz₁_le : ‖z₁‖ ≤ max R 0 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz₁; exact hz₁.trans (le_max_left R 0)
  have hz₂_le : ‖z₂‖ ≤ max R 0 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz₂; exact hz₂.trans (le_max_left R 0)
  have hR_nn : 0 ≤ max R 0 := le_max_right R 0
  have hd0 : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := abs_apply_le_norm_euclidean (z₁ - z₂) 0
  have hd1 : |z₁ 1 - z₂ 1| ≤ ‖z₁ - z₂‖ := abs_apply_le_norm_euclidean (z₁ - z₂) 1
  have hd2 : |z₁ 2 - z₂ 2| ≤ ‖z₁ - z₂‖ := abs_apply_le_norm_euclidean (z₁ - z₂) 2
  have hz10 : |z₁ 0| ≤ max R 0 := (abs_apply_le_norm_euclidean z₁ 0).trans hz₁_le
  have hz22 : |z₂ 2| ≤ max R 0 := (abs_apply_le_norm_euclidean z₂ 2).trans hz₂_le
  have hz21 : |z₂ 1| ≤ max R 0 := (abs_apply_le_norm_euclidean z₂ 1).trans hz₂_le
  have hc0 : |(lorenz63Field sigma rho beta z₁ - lorenz63Field sigma rho beta z₂) 0| ≤
      (2 * |sigma|) * ‖z₁ - z₂‖ := by
    rw [show (lorenz63Field sigma rho beta z₁ - lorenz63Field sigma rho beta z₂) 0 =
        sigma * ((z₁ 1 - z₂ 1) - (z₁ 0 - z₂ 0)) by simp [lorenz63Field_apply]; ring, abs_mul]
    calc |sigma| * |(z₁ 1 - z₂ 1) - (z₁ 0 - z₂ 0)|
        ≤ |sigma| * (|z₁ 1 - z₂ 1| + |z₁ 0 - z₂ 0|) := by gcongr; exact abs_sub _ _
      _ ≤ |sigma| * (‖z₁ - z₂‖ + ‖z₁ - z₂‖) := by gcongr
      _ = (2 * |sigma|) * ‖z₁ - z₂‖ := by ring
  have hc1 : |(lorenz63Field sigma rho beta z₁ - lorenz63Field sigma rho beta z₂) 1| ≤
      (|rho| + 2 * max R 0 + 1) * ‖z₁ - z₂‖ := by
    rw [show (lorenz63Field sigma rho beta z₁ - lorenz63Field sigma rho beta z₂) 1 =
        rho * (z₁ 0 - z₂ 0) - z₁ 0 * (z₁ 2 - z₂ 2) - (z₁ 0 - z₂ 0) * z₂ 2 - (z₁ 1 - z₂ 1) by
      simp [lorenz63Field_apply]; ring]
    calc |rho * (z₁ 0 - z₂ 0) - z₁ 0 * (z₁ 2 - z₂ 2) - (z₁ 0 - z₂ 0) * z₂ 2 - (z₁ 1 - z₂ 1)|
        ≤ |rho * (z₁ 0 - z₂ 0)| + |z₁ 0 * (z₁ 2 - z₂ 2)| + |(z₁ 0 - z₂ 0) * z₂ 2| +
            |z₁ 1 - z₂ 1| := by
          have := abs_sub (rho * (z₁ 0 - z₂ 0) - z₁ 0 * (z₁ 2 - z₂ 2)) ((z₁ 0 - z₂ 0) * z₂ 2)
          have := abs_sub (rho * (z₁ 0 - z₂ 0)) (z₁ 0 * (z₁ 2 - z₂ 2))
          have := abs_sub (rho * (z₁ 0 - z₂ 0) - z₁ 0 * (z₁ 2 - z₂ 2) -
            (z₁ 0 - z₂ 0) * z₂ 2) (z₁ 1 - z₂ 1)
          linarith
      _ = |rho| * |z₁ 0 - z₂ 0| + |z₁ 0| * |z₁ 2 - z₂ 2| + |z₁ 0 - z₂ 0| * |z₂ 2| +
            |z₁ 1 - z₂ 1| := by simp only [abs_mul]
      _ ≤ |rho| * ‖z₁ - z₂‖ + max R 0 * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ * max R 0 + ‖z₁ - z₂‖ := by
          gcongr
      _ = (|rho| + 2 * max R 0 + 1) * ‖z₁ - z₂‖ := by ring
  have hc2 : |(lorenz63Field sigma rho beta z₁ - lorenz63Field sigma rho beta z₂) 2| ≤
      (2 * max R 0 + |beta|) * ‖z₁ - z₂‖ := by
    rw [show (lorenz63Field sigma rho beta z₁ - lorenz63Field sigma rho beta z₂) 2 =
        z₁ 0 * (z₁ 1 - z₂ 1) + (z₁ 0 - z₂ 0) * z₂ 1 - beta * (z₁ 2 - z₂ 2) by
      simp [lorenz63Field_apply]; ring]
    calc |z₁ 0 * (z₁ 1 - z₂ 1) + (z₁ 0 - z₂ 0) * z₂ 1 - beta * (z₁ 2 - z₂ 2)|
        ≤ |z₁ 0 * (z₁ 1 - z₂ 1)| + |(z₁ 0 - z₂ 0) * z₂ 1| + |beta * (z₁ 2 - z₂ 2)| := by
          have := abs_sub (z₁ 0 * (z₁ 1 - z₂ 1) + (z₁ 0 - z₂ 0) * z₂ 1) (beta * (z₁ 2 - z₂ 2))
          have := abs_add_le (z₁ 0 * (z₁ 1 - z₂ 1)) ((z₁ 0 - z₂ 0) * z₂ 1)
          linarith
      _ = |z₁ 0| * |z₁ 1 - z₂ 1| + |z₁ 0 - z₂ 0| * |z₂ 1| + |beta| * |z₁ 2 - z₂ 2| := by
          simp only [abs_mul]
      _ ≤ max R 0 * ‖z₁ - z₂‖ + ‖z₁ - z₂‖ * max R 0 + |beta| * ‖z₁ - z₂‖ := by gcongr
      _ = (2 * max R 0 + |beta|) * ‖z₁ - z₂‖ := by ring
  exact (norm_euclidean_three_le (by positivity) (by positivity) (by positivity)
    hc0 hc1 hc2).trans_eq (by unfold lorenz63LipschitzConst; ring)

/-- Local Lipschitz continuity of `lorenz63Field` on every closed ball `Metric.closedBall 0 R`. -/
theorem exists_lipschitz_lorenz63Field_closedBall (sigma rho beta R : ℝ) :
    ∃ L ≥ 0, ∀ z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ‖lorenz63Field sigma rho beta z₁ - lorenz63Field sigma rho beta z₂‖ ≤ L * ‖z₁ - z₂‖ :=
  ⟨lorenz63LipschitzConst sigma rho beta R, lorenz63LipschitzConst_nonneg sigma rho beta R,
    fun _ hz₁ _ hz₂ ↦ lorenz63Field_lipschitzOn_closedBall sigma rho beta R hz₁ hz₂⟩

/-- Explicit resolved-state Lipschitz constant `L_x` for `lorenz63ResolvedField`. -/
def lorenz63ResolvedLx (sigma rho Ry : ℝ) : ℝ := 2 * |sigma| + |rho| + max Ry 0 + 1

/-- Unfolding formula for `lorenz63ResolvedLx`. -/
theorem lorenz63ResolvedLx_def (sigma rho Ry : ℝ) :
    lorenz63ResolvedLx sigma rho Ry = 2 * |sigma| + |rho| + max Ry 0 + 1 := by rfl

/-- Explicit unresolved-state Lipschitz constant `L_y` for `lorenz63ResolvedField`. -/
def lorenz63ResolvedLy (Rx : ℝ) : ℝ := max Rx 0

/-- Unfolding formula for `lorenz63ResolvedLy`. -/
theorem lorenz63ResolvedLy_def (Rx : ℝ) : lorenz63ResolvedLy Rx = max Rx 0 := by rfl

/-- Local separated Lipschitz estimate for `lorenz63ResolvedField` on bounded balls. -/
theorem lorenz63ResolvedField_lipschitzOn_closedBall (sigma rho Rx Ry : ℝ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Rx)
    (hx₂ : x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Rx)
    {y₁ y₂ : EuclideanSpace ℝ (Fin 1)}
    (hy₁ : y₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) Ry)
    (hy₂ : y₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) Ry) :
    ‖lorenz63ResolvedField sigma rho x₁ y₁ - lorenz63ResolvedField sigma rho x₂ y₂‖ ≤
      lorenz63ResolvedLx sigma rho Ry * ‖x₁ - x₂‖ + lorenz63ResolvedLy Rx * ‖y₁ - y₂‖ := by
  have hx₁_le : ‖x₁‖ ≤ max Rx 0 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx₁; exact hx₁.trans (le_max_left Rx 0)
  have hx₂_le : ‖x₂‖ ≤ max Rx 0 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx₂; exact hx₂.trans (le_max_left Rx 0)
  have hy₁_le : ‖y₁‖ ≤ max Ry 0 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hy₁; exact hy₁.trans (le_max_left Ry 0)
  have hy₂_le : ‖y₂‖ ≤ max Ry 0 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hy₂; exact hy₂.trans (le_max_left Ry 0)
  have hx10 : |x₁ 0| ≤ max Rx 0 := (abs_apply_le_norm_euclidean x₁ 0).trans hx₁_le
  have hx20 : |x₂ 0| ≤ max Rx 0 := (abs_apply_le_norm_euclidean x₂ 0).trans hx₂_le
  have hy10 : |y₁ 0| ≤ max Ry 0 := (abs_apply_le_norm_euclidean y₁ 0).trans hy₁_le
  have hy20 : |y₂ 0| ≤ max Ry 0 := (abs_apply_le_norm_euclidean y₂ 0).trans hy₂_le
  have hysum : |(y₁ 0 + y₂ 0) / 2| ≤ max Ry 0 := by
    rw [abs_div, abs_two]; linarith [abs_add_le (y₁ 0) (y₂ 0)]
  have hxsum : |(x₁ 0 + x₂ 0) / 2| ≤ max Rx 0 := by
    rw [abs_div, abs_two]; linarith [abs_add_le (x₁ 0) (x₂ 0)]
  have hdx0 : |x₁ 0 - x₂ 0| ≤ ‖x₁ - x₂‖ := abs_apply_le_norm_euclidean (x₁ - x₂) 0
  have hdx1 : |x₁ 1 - x₂ 1| ≤ ‖x₁ - x₂‖ := abs_apply_le_norm_euclidean (x₁ - x₂) 1
  have hdy0 : |y₁ 0 - y₂ 0| ≤ ‖y₁ - y₂‖ := abs_apply_le_norm_euclidean (y₁ - y₂) 0
  have hc0 : |(lorenz63ResolvedField sigma rho x₁ y₁ - lorenz63ResolvedField sigma rho x₂ y₂) 0| ≤
      (2 * |sigma|) * ‖x₁ - x₂‖ := by
    rw [show (lorenz63ResolvedField sigma rho x₁ y₁ - lorenz63ResolvedField sigma rho x₂ y₂) 0 =
        sigma * ((x₁ 1 - x₂ 1) - (x₁ 0 - x₂ 0)) by simp [lorenz63ResolvedField_apply]; ring,
      abs_mul]
    calc |sigma| * |(x₁ 1 - x₂ 1) - (x₁ 0 - x₂ 0)|
        ≤ |sigma| * (|x₁ 1 - x₂ 1| + |x₁ 0 - x₂ 0|) := by gcongr; exact abs_sub _ _
      _ ≤ |sigma| * (‖x₁ - x₂‖ + ‖x₁ - x₂‖) := by gcongr
      _ = (2 * |sigma|) * ‖x₁ - x₂‖ := by ring
  have hc1 : |(lorenz63ResolvedField sigma rho x₁ y₁ - lorenz63ResolvedField sigma rho x₂ y₂) 1| ≤
      (|rho| + max Ry 0 + 1) * ‖x₁ - x₂‖ + max Rx 0 * ‖y₁ - y₂‖ := by
    rw [show (lorenz63ResolvedField sigma rho x₁ y₁ - lorenz63ResolvedField sigma rho x₂ y₂) 1 =
        rho * (x₁ 0 - x₂ 0) - (x₁ 0 - x₂ 0) * ((y₁ 0 + y₂ 0) / 2) -
          ((x₁ 0 + x₂ 0) / 2) * (y₁ 0 - y₂ 0) - (x₁ 1 - x₂ 1) by
      simp [lorenz63ResolvedField_apply]; ring]
    calc |rho * (x₁ 0 - x₂ 0) - (x₁ 0 - x₂ 0) * ((y₁ 0 + y₂ 0) / 2) -
            ((x₁ 0 + x₂ 0) / 2) * (y₁ 0 - y₂ 0) - (x₁ 1 - x₂ 1)|
        ≤ |rho * (x₁ 0 - x₂ 0)| + |(x₁ 0 - x₂ 0) * ((y₁ 0 + y₂ 0) / 2)| +
            |((x₁ 0 + x₂ 0) / 2) * (y₁ 0 - y₂ 0)| + |x₁ 1 - x₂ 1| := by
          have := abs_sub (rho * (x₁ 0 - x₂ 0) - (x₁ 0 - x₂ 0) * ((y₁ 0 + y₂ 0) / 2))
            (((x₁ 0 + x₂ 0) / 2) * (y₁ 0 - y₂ 0))
          have := abs_sub (rho * (x₁ 0 - x₂ 0)) ((x₁ 0 - x₂ 0) * ((y₁ 0 + y₂ 0) / 2))
          have := abs_sub (rho * (x₁ 0 - x₂ 0) - (x₁ 0 - x₂ 0) * ((y₁ 0 + y₂ 0) / 2) -
            ((x₁ 0 + x₂ 0) / 2) * (y₁ 0 - y₂ 0)) (x₁ 1 - x₂ 1)
          linarith
      _ = |rho| * |x₁ 0 - x₂ 0| + |x₁ 0 - x₂ 0| * |(y₁ 0 + y₂ 0) / 2| +
            |(x₁ 0 + x₂ 0) / 2| * |y₁ 0 - y₂ 0| + |x₁ 1 - x₂ 1| := by simp only [abs_mul]
      _ ≤ |rho| * ‖x₁ - x₂‖ + ‖x₁ - x₂‖ * max Ry 0 + max Rx 0 * ‖y₁ - y₂‖ + ‖x₁ - x₂‖ := by
          gcongr
      _ = (|rho| + max Ry 0 + 1) * ‖x₁ - x₂‖ + max Rx 0 * ‖y₁ - y₂‖ := by ring
  have hRx : 0 ≤ max Rx 0 := le_max_right Rx 0
  have hRy : 0 ≤ max Ry 0 := le_max_right Ry 0
  exact (norm_euclidean_two_le (by positivity) (by positivity) hc0 hc1).trans_eq
    (by unfold lorenz63ResolvedLx lorenz63ResolvedLy; ring)

/-- Local Lipschitz existence for `lorenz63ResolvedField` on bounded balls. -/
theorem exists_lipschitz_lorenz63ResolvedField_closedBall (sigma rho Rx Ry : ℝ) :
    ∃ (Lx Ly : ℝ), 0 ≤ Lx ∧ 0 ≤ Ly ∧
      ∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Rx,
      ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Rx,
      ∀ y₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) Ry,
      ∀ y₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) Ry,
      ‖lorenz63ResolvedField sigma rho x₁ y₁ - lorenz63ResolvedField sigma rho x₂ y₂‖ ≤
        Lx * ‖x₁ - x₂‖ + Ly * ‖y₁ - y₂‖ :=
  ⟨lorenz63ResolvedLx sigma rho Ry, lorenz63ResolvedLy Rx,
    by unfold lorenz63ResolvedLx; positivity, by unfold lorenz63ResolvedLy; exact le_max_right Rx 0,
    fun _ hx₁ _ hx₂ _ hy₁ _ hy₂ ↦
      lorenz63ResolvedField_lipschitzOn_closedBall sigma rho Rx Ry hx₁ hx₂ hy₁ hy₂⟩

private def lorenz63JacobianLM (sigma rho beta : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := WithLp.toLp 2
    ![sigma * (v 1 - v 0), (rho - z 2) * v 0 - v 1 - z 0 * v 2, z 1 * v 0 + z 0 * v 1 - beta * v 2]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> simp <;> ring

/-- Exact Fréchet Jacobian continuous linear map of `lorenz63Field sigma rho beta` at `z`. -/
def lorenz63Jacobian (sigma rho beta : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ⟨lorenz63JacobianLM sigma rho beta z, LinearMap.continuous_of_finiteDimensional _⟩

/-- Pointwise evaluation of `lorenz63Jacobian`. -/
@[simp, grind =]
theorem lorenz63Jacobian_apply (sigma rho beta : ℝ) (z v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lorenz63Jacobian sigma rho beta z v i =
      ![sigma * (v 1 - v 0), (rho - z 2) * v 0 - v 1 - z 0 * v 2,
        z 1 * v 0 + z 0 * v 1 - beta * v 2] i := by
  rfl

/-- `lorenz63Field sigma rho beta` is Fréchet differentiable at every `z` with derivative
`lorenz63Jacobian sigma rho beta z`. -/
theorem hasFDerivAt_lorenz63Field (sigma rho beta : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (lorenz63Field sigma rho beta) (lorenz63Jacobian sigma rho beta z) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc ↦ Metric.eventually_nhds_iff.2 ⟨c / 2, by positivity,
    fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hr0 : |(lorenz63Field sigma rho beta (z + h) - lorenz63Field sigma rho beta z -
      lorenz63Jacobian sigma rho beta z h) 0| ≤ 0 := by
    rw [show (lorenz63Field sigma rho beta (z + h) - lorenz63Field sigma rho beta z -
        lorenz63Jacobian sigma rho beta z h) 0 = 0 by
      simp [lorenz63Field_apply, lorenz63Jacobian_apply]; ring, abs_zero]
  have hr1 : |(lorenz63Field sigma rho beta (z + h) - lorenz63Field sigma rho beta z -
      lorenz63Jacobian sigma rho beta z h) 1| ≤ ‖h‖ * ‖h‖ := by
    rw [show (lorenz63Field sigma rho beta (z + h) - lorenz63Field sigma rho beta z -
        lorenz63Jacobian sigma rho beta z h) 1 = -(h 0 * h 2) by
      simp [lorenz63Field_apply, lorenz63Jacobian_apply]; ring, abs_neg, abs_mul]
    exact mul_le_mul (abs_apply_le_norm_euclidean h 0) (abs_apply_le_norm_euclidean h 2)
      (abs_nonneg _) (norm_nonneg _)
  have hr2 : |(lorenz63Field sigma rho beta (z + h) - lorenz63Field sigma rho beta z -
      lorenz63Jacobian sigma rho beta z h) 2| ≤ ‖h‖ * ‖h‖ := by
    rw [show (lorenz63Field sigma rho beta (z + h) - lorenz63Field sigma rho beta z -
        lorenz63Jacobian sigma rho beta z h) 2 = h 0 * h 1 by
      simp [lorenz63Field_apply, lorenz63Jacobian_apply]; ring, abs_mul]
    exact mul_le_mul (abs_apply_le_norm_euclidean h 0) (abs_apply_le_norm_euclidean h 1)
      (abs_nonneg _) (norm_nonneg _)
  calc ‖lorenz63Field sigma rho beta (z + h) - lorenz63Field sigma rho beta z -
        lorenz63Jacobian sigma rho beta z h‖
      ≤ 2 * ‖h‖ * ‖h‖ := (norm_euclidean_three_le le_rfl
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hr0 hr1 hr2).trans_eq (by ring)
    _ ≤ 2 * (c / 2) * ‖h‖ := by gcongr
    _ = c * ‖h‖ := by ring

/-- The Lorenz–63 vector field has constant negative phase-space divergence
`-(σ + 1 + β)`. -/
theorem trace_lorenz63Jacobian (sigma rho beta : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (lorenz63Jacobian sigma rho beta z :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      -(sigma + 1 + beta) := by
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (Pi.basisFun ℝ (Fin 3)).map (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
  have hdiag : ∀ i : Fin 3, LinearMap.toMatrix b b
      (lorenz63Jacobian sigma rho beta z :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) i i =
      ![-sigma, -1, -beta] i := fun i ↦ by
    fin_cases i <;> (rw [LinearMap.toMatrix_apply]; simp [b, LinearEquiv.trans_apply,
      Pi.basisFun_apply])
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  simp only [Matrix.diag_apply, Fin.sum_univ_three]
  have h0 : ![-sigma, -1, -beta] 0 = -sigma := by rfl
  have h1 : ![-sigma, -1, -beta] 1 = -1 := by rfl
  have h2 : ![-sigma, -1, -beta] 2 = -beta := by rfl
  rw [hdiag 0, hdiag 1, hdiag 2, h0, h1, h2]
  ring

/-- At the standard Lorenz–63 parameters `(σ, ρ, β) = (10, 28, 8/3)`, the divergence is
`-41 / 3 < 0`. -/
theorem trace_lorenz63Jacobian_std (z : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (lorenz63Jacobian lorenzSigma lorenzRho lorenzBeta z :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = -(41 / 3 : ℝ) := by
  rw [trace_lorenz63Jacobian]
  norm_num [lorenzSigma, lorenzRho, lorenzBeta]

/-- Reflection symmetry `(x, y, z) ↦ (-x, -y, z)` of the Lorenz–63 system. -/
def lorenz63Symmetry (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-z 0, -z 1, z 2]

/-- Unfolding formula for `lorenz63Symmetry`. -/
theorem lorenz63Symmetry_def (z : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Symmetry z = WithLp.toLp 2 ![-z 0, -z 1, z 2] := by rfl

/-- Coordinatewise evaluation of `lorenz63Symmetry`. -/
@[simp, grind =]
theorem lorenz63Symmetry_apply (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lorenz63Symmetry z i = ![-z 0, -z 1, z 2] i := by rfl

/-- `lorenz63Symmetry` is an involution. -/
@[simp]
theorem lorenz63Symmetry_involutive (z : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Symmetry (lorenz63Symmetry z) = z := by ext i; fin_cases i <;> simp

/-- Equivariance of `lorenz63Field` under the reflection symmetry `lorenz63Symmetry`. -/
theorem lorenz63Field_symmetry (sigma rho beta : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    lorenz63Field sigma rho beta (lorenz63Symmetry z) =
      lorenz63Symmetry (lorenz63Field sigma rho beta z) := by
  ext i; fin_cases i <;> simp <;> ring

/-- Origin equilibrium `lorenz63Field sigma rho beta 0 = 0`. -/
@[simp]
theorem lorenz63Field_zero (sigma rho beta : ℝ) :
    lorenz63Field sigma rho beta 0 = 0 := by ext i; fin_cases i <;> simp

/-- Positive nontrivial equilibrium `(√(β (ρ - 1)), √(β (ρ - 1)), ρ - 1)` of Lorenz–63. -/
def lorenz63EquilibriumPos (rho beta : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt (beta * (rho - 1)), Real.sqrt (beta * (rho - 1)), rho - 1]

/-- Unfolding formula for `lorenz63EquilibriumPos`. -/
theorem lorenz63EquilibriumPos_def (rho beta : ℝ) :
    lorenz63EquilibriumPos rho beta =
      WithLp.toLp 2 ![Real.sqrt (beta * (rho - 1)), Real.sqrt (beta * (rho - 1)), rho - 1] := by rfl

/-- Negative nontrivial equilibrium `(-√(β (ρ - 1)), -√(β (ρ - 1)), ρ - 1)` of Lorenz–63. -/
def lorenz63EquilibriumNeg (rho beta : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sqrt (beta * (rho - 1)), -Real.sqrt (beta * (rho - 1)), rho - 1]

/-- Unfolding formula for `lorenz63EquilibriumNeg`. -/
theorem lorenz63EquilibriumNeg_def (rho beta : ℝ) :
    lorenz63EquilibriumNeg rho beta =
      WithLp.toLp 2
        ![-Real.sqrt (beta * (rho - 1)), -Real.sqrt (beta * (rho - 1)), rho - 1] := by rfl

/-- Reflection symmetry maps `lorenz63EquilibriumPos` to `lorenz63EquilibriumNeg`. -/
@[simp]
theorem lorenz63Symmetry_equilibriumPos (rho beta : ℝ) :
    lorenz63Symmetry (lorenz63EquilibriumPos rho beta) = lorenz63EquilibriumNeg rho beta := by
  ext i; fin_cases i <;> rfl

/-- `lorenz63EquilibriumPos` is a zero of `lorenz63Field` when `1 ≤ ρ` and `0 < β`. -/
theorem lorenz63Field_equilibriumPos (sigma rho beta : ℝ) (hrho : 1 ≤ rho) (hbeta : 0 < beta) :
    lorenz63Field sigma rho beta (lorenz63EquilibriumPos rho beta) = 0 := by
  have hnonneg : 0 ≤ beta * (rho - 1) := mul_nonneg hbeta.le (sub_nonneg.2 hrho)
  ext i; fin_cases i
  · simp [lorenz63EquilibriumPos]
  · simp [lorenz63EquilibriumPos]
  · change Real.sqrt (beta * (rho - 1)) * Real.sqrt (beta * (rho - 1)) - beta * (rho - 1) = 0
    rw [← sq, Real.sq_sqrt hnonneg]; ring

/-- `lorenz63EquilibriumNeg` is a zero of `lorenz63Field` when `1 ≤ ρ` and `0 < β`. -/
theorem lorenz63Field_equilibriumNeg (sigma rho beta : ℝ) (hrho : 1 ≤ rho) (hbeta : 0 < beta) :
    lorenz63Field sigma rho beta (lorenz63EquilibriumNeg rho beta) = 0 := by
  rw [← lorenz63Symmetry_equilibriumPos, lorenz63Field_symmetry,
    lorenz63Field_equilibriumPos sigma rho beta hrho hbeta]
  ext i; fin_cases i <;> simp

/-- Endpoint-only second-order Heun update for the resolved Lorenz–63 dynamics using only
endpoint closure evaluations `y₀` (at `t_n`) and `y₁` (at `t_{n+1}`). -/
def lorenz63HeunStep (sigma rho dt : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (y₀ y₁ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  x + (dt / 2) • (lorenz63ResolvedField sigma rho x y₀ +
    lorenz63ResolvedField sigma rho (x + dt • lorenz63ResolvedField sigma rho x y₀) y₁)

/-- Unfolding formula for `lorenz63HeunStep`. -/
theorem lorenz63HeunStep_def (sigma rho dt : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (y₀ y₁ : EuclideanSpace ℝ (Fin 1)) :
    lorenz63HeunStep sigma rho dt x y₀ y₁ =
      x + (dt / 2) • (lorenz63ResolvedField sigma rho x y₀ +
        lorenz63ResolvedField sigma rho (x + dt • lorenz63ResolvedField sigma rho x y₀) y₁) := by
  rfl

/-- Zero-step identity `lorenz63HeunStep sigma rho 0 x y₀ y₁ = x`. -/
@[simp]
theorem lorenz63HeunStep_zero_step (sigma rho : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (y₀ y₁ : EuclideanSpace ℝ (Fin 1)) :
    lorenz63HeunStep sigma rho 0 x y₀ y₁ = x := by simp [lorenz63HeunStep_def]

/-- Identification of `lorenz63HeunStep` with `heunStep` when `y₀ = y₁`. -/
theorem lorenz63HeunStep_eq_heunStep_const (sigma rho dt : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (y₀ : EuclideanSpace ℝ (Fin 1)) :
    lorenz63HeunStep sigma rho dt x y₀ y₀ =
      heunStep (fun u ↦ lorenz63ResolvedField sigma rho u y₀) dt x := by
  rw [lorenz63HeunStep_def, heunStep_apply]

/-- Product-state `heunStep` along `y_curve` recovers `lorenz63HeunStep` at endpoint values. -/
theorem heunStep_prod_eq_lorenz63HeunStep (sigma rho dt t_n : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (y_curve : ℝ → EuclideanSpace ℝ (Fin 1))
    (y₀ y₁ : EuclideanSpace ℝ (Fin 1)) (h0 : y_curve t_n = y₀) (h1 : y_curve (t_n + dt) = y₁) :
    (heunStep (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (1, lorenz63ResolvedField sigma rho p.2 (y_curve p.1))) dt (t_n, x)).2 =
      lorenz63HeunStep sigma rho dt x y₀ y₁ := by
  rw [heunStep_apply, lorenz63HeunStep_def]; simp [h0, h1]

/-- Affine time-interpolant on `[t₀, t₀ + dt]` between endpoint values `y₀` and `y₁`. -/
def lorenz63AffineInterp (t₀ dt : ℝ) (y₀ y₁ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  y₀ + ((t - t₀) / dt) • (y₁ - y₀)

/-- Unfolding formula for `lorenz63AffineInterp`. -/
theorem lorenz63AffineInterp_def (t₀ dt : ℝ) (y₀ y₁ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    lorenz63AffineInterp t₀ dt y₀ y₁ t = y₀ + ((t - t₀) / dt) • (y₁ - y₀) := by rfl

/-- Endpoint and midpoint evaluations of `lorenz63AffineInterp`. -/
theorem lorenz63AffineInterp_eval {t₀ dt : ℝ} (hdt : dt ≠ 0)
    (y₀ y₁ : EuclideanSpace ℝ (Fin 1)) :
    lorenz63AffineInterp t₀ dt y₀ y₁ t₀ = y₀ ∧
      lorenz63AffineInterp t₀ dt y₀ y₁ (t₀ + dt) = y₁ ∧
      lorenz63AffineInterp t₀ dt y₀ y₁ (t₀ + dt / 2) = (1 / 2 : ℝ) • (y₀ + y₁) := by
  refine ⟨by simp [lorenz63AffineInterp], by simp [lorenz63AffineInterp, div_self hdt], ?_⟩
  ext i
  simp only [lorenz63AffineInterp, add_sub_cancel_left, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  field_simp [hdt]; ring

/-- Product-state `heunStep` on `lorenz63AffineInterp` equals `lorenz63HeunStep`. -/
theorem heunStep_affine_eq_lorenz63HeunStep (sigma rho t_n : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (y₀ y₁ : EuclideanSpace ℝ (Fin 1)) :
    (heunStep (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (1, lorenz63ResolvedField sigma rho p.2
          (lorenz63AffineInterp t_n dt y₀ y₁ p.1))) dt (t_n, x)).2 =
      lorenz63HeunStep sigma rho dt x y₀ y₁ := by
  have hev := lorenz63AffineInterp_eval (t₀ := t_n) hdt y₀ y₁
  exact heunStep_prod_eq_lorenz63HeunStep sigma rho dt t_n x
    (lorenz63AffineInterp t_n dt y₀ y₁) y₀ y₁ hev.1 hev.2.1

/-- Fourth-order Runge–Kutta step for the resolved Lorenz–63 dynamics coupled to `y_curve`. -/
def lorenz63RK4Step (sigma rho : ℝ) (y_curve : ℝ → EuclideanSpace ℝ (Fin 1))
    (dt t_n : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  rk4Step (fun t u ↦ lorenz63ResolvedField sigma rho u (y_curve t)) dt t_n x

/-- Unfolding formula for `lorenz63RK4Step`. -/
theorem lorenz63RK4Step_def (sigma rho : ℝ) (y_curve : ℝ → EuclideanSpace ℝ (Fin 1))
    (dt t_n : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lorenz63RK4Step sigma rho y_curve dt t_n x =
      rk4Step (fun t u ↦ lorenz63ResolvedField sigma rho u (y_curve t)) dt t_n x := by rfl

/-- Zero-step identity `lorenz63RK4Step sigma rho y_curve 0 t_n x = x`. -/
@[simp]
theorem lorenz63RK4Step_zero_step (sigma rho : ℝ) (y_curve : ℝ → EuclideanSpace ℝ (Fin 1))
    (t_n : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lorenz63RK4Step sigma rho y_curve 0 t_n x = x := by rw [lorenz63RK4Step_def, rk4Step_zero]

/-- Explicit 4-stage formula for `lorenz63RK4Step` under affine endpoint interpolation, exhibiting
its dependence on the midpoint `(1/2) • (y₀ + y₁)`. -/
theorem lorenz63RK4Step_affine (sigma rho t_n : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (y₀ y₁ : EuclideanSpace ℝ (Fin 1)) :
    let ym : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • (y₀ + y₁)
    let k1 := lorenz63ResolvedField sigma rho x y₀
    let k2 := lorenz63ResolvedField sigma rho (x + (dt / 2) • k1) ym
    let k3 := lorenz63ResolvedField sigma rho (x + (dt / 2) • k2) ym
    let k4 := lorenz63ResolvedField sigma rho (x + dt • k3) y₁
    lorenz63RK4Step sigma rho (lorenz63AffineInterp t_n dt y₀ y₁) dt t_n x =
      x + (dt / 6 : ℝ) • (k1 + (2 : ℝ) • k2 + (2 : ℝ) • k3 + k4) := by
  have hev := lorenz63AffineInterp_eval (t₀ := t_n) hdt y₀ y₁
  dsimp only
  rw [lorenz63RK4Step_def, rk4Step_eq_add_div_six_smul]
  simp only [rk4Stage1_apply, rk4Stage2_apply, rk4Stage3_apply, rk4Stage4_apply,
    hev.1, hev.2.1, hev.2.2]

/-- Lorenz–63 RK4 coupled propagator compatible with `hybridX` / `hybridRollout`. -/
def lorenz63RK4Propagator (sigma rho Δt : ℝ) (hΔt : 0 ≤ Δt) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2))
    (y_curve : C(Set.Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt),
      EuclideanSpace ℝ (Fin 1))) : EuclideanSpace ℝ (Fin 2) :=
  lorenz63RK4Step sigma rho
    (Set.IccExtend (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hΔt) y_curve)
    Δt ((n : ℝ) * Δt) x

/-- Unfolding formula for `lorenz63RK4Propagator`. -/
theorem lorenz63RK4Propagator_def (sigma rho Δt : ℝ) (hΔt : 0 ≤ Δt) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2))
    (y_curve : C(Set.Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt),
      EuclideanSpace ℝ (Fin 1))) :
    lorenz63RK4Propagator sigma rho Δt hΔt n x y_curve =
      lorenz63RK4Step sigma rho
        (Set.IccExtend (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hΔt) y_curve)
        Δt ((n : ℝ) * Δt) x := by rfl

/-- Lorenz–63 endpoint-only Heun coupled propagator compatible with `hybridX` / `hybridRollout`. -/
def lorenz63HeunPropagator (sigma rho Δt : ℝ) (hΔt : 0 ≤ Δt) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2))
    (y_curve : C(Set.Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt),
      EuclideanSpace ℝ (Fin 1))) : EuclideanSpace ℝ (Fin 2) :=
  have hle : (n : ℝ) * Δt ≤ ((n + 1 : ℕ) : ℝ) * Δt :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hΔt
  lorenz63HeunStep sigma rho Δt x
    (y_curve ⟨_, Set.left_mem_Icc.2 hle⟩) (y_curve ⟨_, Set.right_mem_Icc.2 hle⟩)

/-- Unfolding formula for `lorenz63HeunPropagator`. -/
theorem lorenz63HeunPropagator_def (sigma rho Δt : ℝ) (hΔt : 0 ≤ Δt) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2))
    (y_curve : C(Set.Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt),
      EuclideanSpace ℝ (Fin 1))) :
    lorenz63HeunPropagator sigma rho Δt hΔt n x y_curve =
      lorenz63HeunStep sigma rho Δt x
        (y_curve ⟨_, Set.left_mem_Icc.2
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hΔt)⟩)
        (y_curve ⟨_, Set.right_mem_Icc.2
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hΔt)⟩) := by rfl

/-- One step of `hybridX` with `lorenz63RK4Propagator` advances via `lorenz63RK4Step`. -/
theorem lorenz63RK4_hybridX_succ (sigma rho : ℝ) (p : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (I : ∀ n : ℕ, (Fin (p + 1) → EuclideanSpace ℝ (Fin 1)) →
      C(Set.Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), EuclideanSpace ℝ (Fin 1)))
    (phiTildeY : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (y₀_hist : ℤ → EuclideanSpace ℝ (Fin 1)) (n : ℕ) :
    hybridX p Δt I (lorenz63RK4Propagator sigma rho Δt hΔt) phiTildeY x₀ y₀_hist (n + 1) =
      lorenz63RK4Step sigma rho
        (Set.IccExtend (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hΔt)
          (I n fun j ↦ hybridYExt p Δt I (lorenz63RK4Propagator sigma rho Δt hΔt)
            phiTildeY x₀ y₀_hist ((n : ℤ) - (p : ℤ) + 1 + j.1)))
        Δt ((n : ℝ) * Δt)
        (hybridX p Δt I (lorenz63RK4Propagator sigma rho Δt hΔt) phiTildeY x₀ y₀_hist n) := by
  rw [hybridX_succ]; rfl

/-- When `p = 1` and `I` matches its endpoints, `hybridX` with `lorenz63HeunPropagator` equals
`lorenz63HeunStep` at `ŷ_n` and `ŷ_{n+1}`. -/
theorem lorenz63Heun_hybridX_succ (sigma rho : ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (I : ∀ n : ℕ, (Fin 2 → EuclideanSpace ℝ (Fin 1)) →
      C(Set.Icc ((n : ℝ) * Δt) (((n + 1 : ℕ) : ℝ) * Δt), EuclideanSpace ℝ (Fin 1)))
    (hI0 : ∀ n s,
      I n s ⟨(n : ℝ) * Δt,
        Set.left_mem_Icc.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hΔt)⟩ =
        s 0)
    (hI1 : ∀ n s,
      I n s ⟨((n + 1 : ℕ) : ℝ) * Δt,
        Set.right_mem_Icc.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hΔt)⟩ =
        s 1)
    (phiTildeY : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (x₀ : EuclideanSpace ℝ (Fin 2)) (y₀_hist : ℤ → EuclideanSpace ℝ (Fin 1)) (n : ℕ) :
    hybridX 1 Δt I (lorenz63HeunPropagator sigma rho Δt hΔt) phiTildeY x₀ y₀_hist (n + 1) =
      lorenz63HeunStep sigma rho Δt
        (hybridX 1 Δt I (lorenz63HeunPropagator sigma rho Δt hΔt) phiTildeY x₀ y₀_hist n)
        (hybridY 1 Δt I (lorenz63HeunPropagator sigma rho Δt hΔt) phiTildeY x₀ y₀_hist n)
        (hybridY 1 Δt I (lorenz63HeunPropagator sigma rho Δt hΔt)
          phiTildeY x₀ y₀_hist (n + 1)) := by
  rw [hybridX_succ, lorenz63HeunPropagator, hI0, hI1]
  simp only [Nat.cast_one, Fin.val_zero, Fin.val_one, CharP.cast_eq_zero, add_zero,
    sub_add_cancel]
  rw [← Nat.cast_succ n, hybridYExt_natCast, hybridYExt_natCast]

end Lorenz63

/-! ### Part 2: Standardized RMSE, Valid Prediction Time, Cosine Annealing LR, and LSTM Cost -/

section MetricsAndTraining

/-- Lorenz–63 leading Lyapunov exponent $\Lambda_1 = 0.91$. -/
def lorenzLyapunovExp : ℝ := 0.91

/-- Lorenz–63 integration time step $\Delta t = 0.01$. -/
def lorenzDt : ℝ := 0.01

/-- Lorenz–63 Valid Prediction Time error threshold $\gamma = 0.3$. -/
def lorenzVPTThreshold : ℝ := 0.3

/-- Lorenz–63 LSTM initial learning rate $\eta_{\max} = 10^{-3}$. -/
def lorenzLSTMEtaMax : ℝ := 1e-3

/-- Lorenz–63 LSTM minimum learning rate $\eta_{\min} = 10^{-6}$. -/
def lorenzLSTMEtaMin : ℝ := 1e-6

/-- Lorenz–63 LSTM cosine annealing epoch horizon $T_{\max} = 500$. -/
def lorenzLSTMTmax : ℕ := 500

/-- Standardized root-mean-square prediction error $\mathcal{E}_i$:
$\bigl[\frac{1}{d} \sum_{j=1}^d ((\widehat{z}_j - z_j) / s_j)^2\bigr]^{1/2}$. -/
def standardizedRMSE {d : ℕ} (s zHat z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt ((1 / (d : ℝ)) * ∑ j : Fin d, ((zHat j - z j) / s j) ^ 2)

/-- Unfolding formula for `standardizedRMSE`. -/
theorem standardizedRMSE_def {d : ℕ} (s zHat z : EuclideanSpace ℝ (Fin d)) :
    standardizedRMSE s zHat z =
      Real.sqrt ((1 / (d : ℝ)) * ∑ j : Fin d, ((zHat j - z j) / s j) ^ 2) := by rfl

/-- Nonnegativity of `standardizedRMSE`. -/
theorem standardizedRMSE_nonneg {d : ℕ} (s zHat z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ standardizedRMSE s zHat z := Real.sqrt_nonneg _

/-- Zero error identity `standardizedRMSE s z z = 0`. -/
@[simp]
theorem standardizedRMSE_self {d : ℕ} (s z : EuclideanSpace ℝ (Fin d)) :
    standardizedRMSE s z z = 0 := by simp [standardizedRMSE_def]

/-- Symmetry of `standardizedRMSE` in its two state arguments. -/
theorem standardizedRMSE_symm {d : ℕ} (s z₁ z₂ : EuclideanSpace ℝ (Fin d)) :
    standardizedRMSE s z₁ z₂ = standardizedRMSE s z₂ z₁ := by
  rw [standardizedRMSE_def, standardizedRMSE_def]; congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← neg_sub (z₁ j) (z₂ j), neg_div, neg_sq]

/-- When `0 < d` and all standard deviations `s j` are nonzero, `standardizedRMSE s zHat z = 0`
if and only if `zHat = z`. -/
theorem standardizedRMSE_eq_zero_iff {d : ℕ} (hd : 0 < d) {s : EuclideanSpace ℝ (Fin d)}
    (hs : ∀ j : Fin d, s j ≠ 0) (zHat z : EuclideanSpace ℝ (Fin d)) :
    standardizedRMSE s zHat z = 0 ↔ zHat = z := by
  constructor
  · intro hzero
    rw [standardizedRMSE_def, Real.sqrt_eq_zero'] at hzero
    have hinv : (0 : ℝ) < 1 / (d : ℝ) := by positivity
    have hsum_nn : 0 ≤ ∑ j : Fin d, ((zHat j - z j) / s j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_eq : ∑ j : Fin d, ((zHat j - z j) / s j) ^ 2 = 0 :=
      le_antisymm (by nlinarith) hsum_nn
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum_eq
    ext j
    rcases div_eq_zero_iff.1 (sq_eq_zero_iff.1 (hsum_eq j (Finset.mem_univ j))) with h | h
    · exact sub_eq_zero.1 h
    · exact (hs j h).elim
  · rintro rfl; exact standardizedRMSE_self s _

/-- Definiteness of `standardizedRMSE` for strictly positive coordinate scales `s j > 0`. -/
theorem standardizedRMSE_eq_zero_iff_pos {d : ℕ} (hd : 0 < d) {s : EuclideanSpace ℝ (Fin d)}
    (hs : ∀ j : Fin d, 0 < s j) (zHat z : EuclideanSpace ℝ (Fin d)) :
    standardizedRMSE s zHat z = 0 ↔ zHat = z :=
  standardizedRMSE_eq_zero_iff hd (fun j ↦ (hs j).ne') zHat z

private lemma standardizedRMSE_eq_scale_norm {d : ℕ} (s zHat z : EuclideanSpace ℝ (Fin d)) :
    standardizedRMSE s zHat z =
      Real.sqrt (1 / (d : ℝ)) * ‖WithLp.toLp 2 (fun j : Fin d ↦ (zHat j - z j) / s j)‖ := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j : Fin d ↦ (zHat j - z j) / s j)
  have hnorm_u : ‖u‖ = Real.sqrt (∑ j : Fin d, ((zHat j - z j) / s j) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg u), PiLp.norm_sq_eq_of_L2]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs])
  rw [standardizedRMSE_def, hnorm_u, ← Real.sqrt_mul (by positivity)]

/-- Triangle inequality for `standardizedRMSE` via the weighted `EuclideanSpace ℝ (Fin d)` norm. -/
theorem standardizedRMSE_triangle {d : ℕ} (s z₁ z₂ z₃ : EuclideanSpace ℝ (Fin d)) :
    standardizedRMSE s z₁ z₃ ≤ standardizedRMSE s z₁ z₂ + standardizedRMSE s z₂ z₃ := by
  rw [standardizedRMSE_eq_scale_norm, standardizedRMSE_eq_scale_norm,
    standardizedRMSE_eq_scale_norm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j : Fin d ↦ (z₁ j - z₂ j) / s j)
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j : Fin d ↦ (z₂ j - z₃ j) / s j)
  have huv : WithLp.toLp 2 (fun j : Fin d ↦ (z₁ j - z₃ j) / s j) = u + v := by
    ext j; simp only [PiLp.add_apply, u, v]; ring
  rw [huv]; exact norm_add_le u v

/-- Maximum valid prediction index $n_* \le N$ such that $\mathcal{E}_i \le \gamma$ for all
$i \le n$, returning `0` if $\mathcal{E}_0 > \gamma$. -/
def validPredictionIndex (N : ℕ) (err : ℕ → ℝ) (gamma : ℝ) : ℕ :=
  sSup {n : ℕ | n ≤ N ∧ ∀ i ≤ n, err i ≤ gamma}

/-- Unfolding formula for `validPredictionIndex`. -/
theorem validPredictionIndex_def (N : ℕ) (err : ℕ → ℝ) (gamma : ℝ) :
    validPredictionIndex N err gamma = sSup {n : ℕ | n ≤ N ∧ ∀ i ≤ n, err i ≤ gamma} := by rfl

private lemma bddAbove_validPredictionSet (N : ℕ) (err : ℕ → ℝ) (gamma : ℝ) :
    BddAbove {n : ℕ | n ≤ N ∧ ∀ i ≤ n, err i ≤ gamma} := ⟨N, fun _ hn ↦ hn.1⟩

private lemma nat_sSup_le {S : Set ℕ} {m : ℕ} (hm : ∀ n ∈ S, n ≤ m) : sSup S ≤ m := by
  by_cases hne : S.Nonempty
  · exact csSup_le hne hm
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, csSup_empty, Nat.bot_eq_zero]; exact Nat.zero_le m

/-- Upper bound `validPredictionIndex N err gamma ≤ N`. -/
theorem validPredictionIndex_le (N : ℕ) (err : ℕ → ℝ) (gamma : ℝ) :
    validPredictionIndex N err gamma ≤ N := nat_sSup_le fun _ hn ↦ hn.1

/-- Lower bound on `validPredictionIndex` from any prefix satisfying `err i ≤ gamma`. -/
theorem le_validPredictionIndex {N n : ℕ} {err : ℕ → ℝ} {gamma : ℝ}
    (hn : n ≤ N) (hpref : ∀ i ≤ n, err i ≤ gamma) : n ≤ validPredictionIndex N err gamma :=
  le_csSup (bddAbove_validPredictionSet N err gamma) ⟨hn, hpref⟩

/-- Prefix property: `err i ≤ gamma` for all `i ≤ validPredictionIndex N err gamma` when
`err 0 ≤ gamma`. -/
theorem validPredictionIndex_prefix (N : ℕ) {err : ℕ → ℝ} {gamma : ℝ} (h0 : err 0 ≤ gamma) :
    ∀ i ≤ validPredictionIndex N err gamma, err i ≤ gamma := by
  have hne : ({n : ℕ | n ≤ N ∧ ∀ i ≤ n, err i ≤ gamma}).Nonempty :=
    ⟨0, Nat.zero_le N, fun i hi ↦ by rw [Nat.le_zero.1 hi]; exact h0⟩
  exact (Nat.sSup_mem hne (bddAbove_validPredictionSet N err gamma)).2

/-- When `err 0 > gamma`, `validPredictionIndex N err gamma = 0`. -/
theorem validPredictionIndex_eq_zero_of_gt (N : ℕ) {err : ℕ → ℝ} {gamma : ℝ}
    (h0 : gamma < err 0) : validPredictionIndex N err gamma = 0 :=
  Nat.le_zero.1 (nat_sSup_le fun n hn ↦ by exfalso; linarith [hn.2 0 (Nat.zero_le n)])

/-- Maximality: if `validPredictionIndex N err gamma < N` and `err 0 ≤ gamma`, then the next step
exceeds `gamma`. -/
theorem validPredictionIndex_succ_gt {N : ℕ} {err : ℕ → ℝ} {gamma : ℝ} (h0 : err 0 ≤ gamma)
    (hlt : validPredictionIndex N err gamma < N) :
    gamma < err (validPredictionIndex N err gamma + 1) := by
  by_contra hle; push Not at hle
  have hpref : ∀ i ≤ validPredictionIndex N err gamma + 1, err i ≤ gamma := fun i hi ↦ by
    rcases Nat.le_succ_iff.1 hi with hilt | heq
    · exact validPredictionIndex_prefix N h0 i hilt
    · rw [heq]; exact hle
  have := le_validPredictionIndex hlt hpref; omega

/-- Monotonicity of `validPredictionIndex` in the error threshold `gamma`. -/
theorem validPredictionIndex_mono_gamma (N : ℕ) (err : ℕ → ℝ) {gamma₁ gamma₂ : ℝ}
    (hg : gamma₁ ≤ gamma₂) :
    validPredictionIndex N err gamma₁ ≤ validPredictionIndex N err gamma₂ := by
  by_cases hne : ({n : ℕ | n ≤ N ∧ ∀ i ≤ n, err i ≤ gamma₁}).Nonempty
  · exact csSup_le_csSup (bddAbove_validPredictionSet N err gamma₂) hne
      fun _ hn ↦ ⟨hn.1, fun i hi ↦ (hn.2 i hi).trans hg⟩
  · exact nat_sSup_le fun n hn ↦ (hne ⟨n, hn⟩).elim

/-- Antitonicity of `validPredictionIndex` in the error sequence `err`. -/
theorem validPredictionIndex_anti_err (N : ℕ) {err₁ err₂ : ℕ → ℝ} (gamma : ℝ)
    (herr : ∀ i ≤ N, err₂ i ≤ err₁ i) :
    validPredictionIndex N err₁ gamma ≤ validPredictionIndex N err₂ gamma := by
  by_cases hne : ({n : ℕ | n ≤ N ∧ ∀ i ≤ n, err₁ i ≤ gamma}).Nonempty
  · exact csSup_le_csSup (bddAbove_validPredictionSet N err₂ gamma) hne
      fun _ hn ↦ ⟨hn.1, fun i hi ↦ (herr i (hi.trans hn.1)).trans (hn.2 i hi)⟩
  · exact nat_sSup_le fun n hn ↦ (hne ⟨n, hn⟩).elim

/-- Valid Prediction Time $\mathrm{VPT} = \Lambda_1 (t_{n_*} - t_0) = \Lambda_1 n_* \Delta t$. -/
def validPredictionTime (Lambda1 dt : ℝ) (N : ℕ) (err : ℕ → ℝ) (gamma : ℝ) : ℝ :=
  Lambda1 * ((validPredictionIndex N err gamma : ℝ) * dt)

/-- Unfolding formula for `validPredictionTime`. -/
theorem validPredictionTime_def (Lambda1 dt : ℝ) (N : ℕ) (err : ℕ → ℝ) (gamma : ℝ) :
    validPredictionTime Lambda1 dt N err gamma =
      Lambda1 * ((validPredictionIndex N err gamma : ℝ) * dt) := by rfl

/-- Expression of `validPredictionTime` as `Λ₁ (t_{n_*} - t_0)` for any initial time `t₀`. -/
theorem validPredictionTime_eq_time_sub (Lambda1 t₀ dt : ℝ) (N : ℕ) (err : ℕ → ℝ) (gamma : ℝ) :
    validPredictionTime Lambda1 dt N err gamma =
      Lambda1 * ((t₀ + (validPredictionIndex N err gamma : ℝ) * dt) - (t₀ + (0 : ℕ) * dt)) := by
  simp [validPredictionTime]

/-- Nonnegativity of `validPredictionTime` when `0 ≤ Λ₁` and `0 ≤ Δt`. -/
theorem validPredictionTime_nonneg {Lambda1 dt : ℝ} (hL : 0 ≤ Lambda1) (hdt : 0 ≤ dt)
    (N : ℕ) (err : ℕ → ℝ) (gamma : ℝ) :
    0 ≤ validPredictionTime Lambda1 dt N err gamma := by unfold validPredictionTime; positivity

/-- Horizon upper bound `validPredictionTime ≤ Λ₁ N Δt` when `0 ≤ Λ₁` and `0 ≤ Δt`. -/
theorem validPredictionTime_le {Lambda1 dt : ℝ} (hL : 0 ≤ Lambda1) (hdt : 0 ≤ dt)
    (N : ℕ) (err : ℕ → ℝ) (gamma : ℝ) :
    validPredictionTime Lambda1 dt N err gamma ≤ Lambda1 * ((N : ℝ) * dt) := by
  unfold validPredictionTime
  have : (validPredictionIndex N err gamma : ℝ) ≤ N := Nat.cast_le.2 (validPredictionIndex_le _ _ _)
  gcongr

/-- Monotonicity of `validPredictionTime` in the error threshold `gamma`. -/
theorem validPredictionTime_mono_gamma {Lambda1 dt : ℝ} (hL : 0 ≤ Lambda1) (hdt : 0 ≤ dt)
    (N : ℕ) (err : ℕ → ℝ) {gamma₁ gamma₂ : ℝ} (hg : gamma₁ ≤ gamma₂) :
    validPredictionTime Lambda1 dt N err gamma₁ ≤
      validPredictionTime Lambda1 dt N err gamma₂ := by
  unfold validPredictionTime
  have : (validPredictionIndex N err gamma₁ : ℝ) ≤ validPredictionIndex N err gamma₂ :=
    Nat.cast_le.2 (validPredictionIndex_mono_gamma N err hg)
  gcongr

/-- Antitonicity of `validPredictionTime` in the error sequence `err`. -/
theorem validPredictionTime_anti_err {Lambda1 dt : ℝ} (hL : 0 ≤ Lambda1) (hdt : 0 ≤ dt)
    (N : ℕ) {err₁ err₂ : ℕ → ℝ} (gamma : ℝ) (herr : ∀ i ≤ N, err₂ i ≤ err₁ i) :
    validPredictionTime Lambda1 dt N err₁ gamma ≤
      validPredictionTime Lambda1 dt N err₂ gamma := by
  unfold validPredictionTime
  have : (validPredictionIndex N err₁ gamma : ℝ) ≤ validPredictionIndex N err₂ gamma :=
    Nat.cast_le.2 (validPredictionIndex_anti_err N gamma herr)
  gcongr

/-- Cosine annealing learning-rate schedule
$\eta_t = \eta_{\min} + \frac{1}{2}(\eta_{\max} - \eta_{\min})(1 + \cos(\frac{t}{T_{\max}} \pi))$.
-/
def cosineAnnealingLR (etaMin etaMax : ℝ) (Tmax t : ℕ) : ℝ :=
  etaMin + (1 / 2 : ℝ) * (etaMax - etaMin) * (1 + Real.cos (((t : ℝ) / (Tmax : ℝ)) * Real.pi))

/-- Unfolding formula for `cosineAnnealingLR`. -/
theorem cosineAnnealingLR_def (etaMin etaMax : ℝ) (Tmax t : ℕ) :
    cosineAnnealingLR etaMin etaMax Tmax t =
      etaMin + (1 / 2 : ℝ) * (etaMax - etaMin) *
        (1 + Real.cos (((t : ℝ) / (Tmax : ℝ)) * Real.pi)) := by rfl

/-- Initial value `cosineAnnealingLR etaMin etaMax Tmax 0 = etaMax`. -/
@[simp]
theorem cosineAnnealingLR_zero (etaMin etaMax : ℝ) (Tmax : ℕ) :
    cosineAnnealingLR etaMin etaMax Tmax 0 = etaMax := by
  rw [cosineAnnealingLR_def]; simp; ring

/-- Terminal value `cosineAnnealingLR etaMin etaMax Tmax Tmax = etaMin` for `0 < Tmax`. -/
theorem cosineAnnealingLR_Tmax (etaMin etaMax : ℝ) {Tmax : ℕ} (hT : 0 < Tmax) :
    cosineAnnealingLR etaMin etaMax Tmax Tmax = etaMin := by
  rw [cosineAnnealingLR_def, div_self (Nat.cast_ne_zero.2 hT.ne'), one_mul, Real.cos_pi]; ring

/-- Midpoint value `(etaMin + etaMax) / 2` when `2 * t = Tmax`. -/
theorem cosineAnnealingLR_midpoint (etaMin etaMax : ℝ) {Tmax t : ℕ} (hT : 0 < Tmax)
    (ht : 2 * t = Tmax) :
    cosineAnnealingLR etaMin etaMax Tmax t = (etaMin + etaMax) / 2 := by
  have hcast : ((t : ℝ) / (Tmax : ℝ)) * Real.pi = Real.pi / 2 := by
    have ht_real : (2 : ℝ) * t = Tmax := by exact_mod_cast ht
    have hT_ne : (Tmax : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
    field_simp [hT_ne]; linarith
  rw [cosineAnnealingLR_def, hcast, Real.cos_pi_div_two]; ring

/-- Range inclusion `cosineAnnealingLR etaMin etaMax Tmax t ∈ [etaMin, etaMax]`. -/
theorem cosineAnnealingLR_mem_Icc {etaMin etaMax : ℝ} (h : etaMin ≤ etaMax) (Tmax t : ℕ) :
    etaMin ≤ cosineAnnealingLR etaMin etaMax Tmax t ∧
      cosineAnnealingLR etaMin etaMax Tmax t ≤ etaMax := by
  have h1 := Real.neg_one_le_cos (((t : ℝ) / (Tmax : ℝ)) * Real.pi)
  have h2 := Real.cos_le_one (((t : ℝ) / (Tmax : ℝ)) * Real.pi)
  have hdiff : 0 ≤ etaMax - etaMin := sub_nonneg.2 h
  rw [cosineAnnealingLR_def]; constructor <;> nlinarith

/-- Monotone decay of `cosineAnnealingLR` across `0 ≤ t ≤ Tmax`. -/
theorem antitoneOn_cosineAnnealingLR {etaMin etaMax : ℝ} (h : etaMin ≤ etaMax)
    {Tmax : ℕ} (hT : 0 < Tmax) :
    AntitoneOn (fun t : ℕ ↦ cosineAnnealingLR etaMin etaMax Tmax t) (Set.Icc 0 Tmax) := by
  intro t₁ _ t₂ ht₂ hle
  have hT_pos : (0 : ℝ) < Tmax := Nat.cast_pos.2 hT
  have h1_nn : 0 ≤ ((t₁ : ℝ) / (Tmax : ℝ)) * Real.pi := by positivity
  have h2_le_pi : ((t₂ : ℝ) / (Tmax : ℝ)) * Real.pi ≤ Real.pi := by
    have : (t₂ : ℝ) / Tmax ≤ 1 := (div_le_one hT_pos).2 (Nat.cast_le.2 ht₂.2)
    nlinarith [Real.pi_pos]
  have harg_le : ((t₁ : ℝ) / (Tmax : ℝ)) * Real.pi ≤ ((t₂ : ℝ) / (Tmax : ℝ)) * Real.pi := by
    have : (t₁ : ℝ) ≤ t₂ := Nat.cast_le.2 hle
    gcongr
  have hcos : Real.cos (((t₂ : ℝ) / (Tmax : ℝ)) * Real.pi) ≤
      Real.cos (((t₁ : ℝ) / (Tmax : ℝ)) * Real.pi) :=
    Real.strictAntiOn_cos.antitoneOn ⟨h1_nn, harg_le.trans h2_le_pi⟩
      ⟨h1_nn.trans harg_le, h2_le_pi⟩ harg_le
  have hdiff : 0 ≤ etaMax - etaMin := sub_nonneg.2 h
  dsimp only; rw [cosineAnnealingLR_def, cosineAnnealingLR_def]; nlinarith

/-- Per-step LSTM operation count across `m` sequence steps and 4 gates. -/
def lstmStepOps (m h d_z : ℕ) : ℕ := 4 * m * (h * d_z + h ^ 2)

/-- Unfolding formula for `lstmStepOps`. -/
theorem lstmStepOps_def (m h d_z : ℕ) :
    lstmStepOps m h d_z = 4 * m * (h * d_z + h ^ 2) := by rfl

/-- Lower bound `4 m h² ≤ lstmStepOps m h d_z`. -/
theorem lstmStepOps_ge (m h d_z : ℕ) : 4 * (m * h ^ 2) ≤ lstmStepOps m h d_z := by
  rw [lstmStepOps_def, mul_add, mul_assoc 4 m (h ^ 2)]; exact Nat.le_add_left _ _

/-- Quadratic upper bound `lstmStepOps m h d_z ≤ 8 m h²` whenever `d_z ≤ h`. -/
theorem lstmStepOps_le_of_le {m h d_z : ℕ} (hd : d_z ≤ h) :
    lstmStepOps m h d_z ≤ 8 * (m * h ^ 2) := by
  rw [lstmStepOps_def]; have : h * d_z ≤ h ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left h hd
  nlinarith

end MetricsAndTraining

/-! ### Part 3: Concrete Non-Vacuity Witnesses -/

section Lorenz63Witnesses

/-- Non-vacuity witness for Lorenz–63: negative divergence `-41/3` and nonzero equilibrium. -/
theorem witness_lorenz63_std :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
        (lorenz63Jacobian lorenzSigma lorenzRho lorenzBeta 0 :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 ∧
      lorenz63EquilibriumPos lorenzRho lorenzBeta ≠ 0 ∧
      lorenz63Field lorenzSigma lorenzRho lorenzBeta
        (lorenz63EquilibriumPos lorenzRho lorenzBeta) = 0 := by
  refine ⟨?_, ?_, lorenz63Field_equilibriumPos lorenzSigma lorenzRho lorenzBeta
    (by norm_num [lorenzRho]) (by norm_num [lorenzBeta])⟩
  · rw [trace_lorenz63Jacobian_std]; norm_num
  · intro heq
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) heq
    simp [lorenz63EquilibriumPos, lorenzRho] at h2
    norm_num at h2

/-- Non-vacuity witness for `hybridX` coupled to `lorenz63HeunPropagator`: nontrivial step `1`. -/
theorem witness_lorenz63_hybridX_one_step :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let hdt : 0 ≤ lorenzDt := by norm_num [lorenzDt]
    let I : ∀ n : ℕ, (Fin 2 → EuclideanSpace ℝ (Fin 1)) →
        C(Set.Icc ((n : ℝ) * lorenzDt) (((n + 1 : ℕ) : ℝ) * lorenzDt),
          EuclideanSpace ℝ (Fin 1)) :=
      fun _ s ↦ ContinuousMap.const _ (s 1)
    let x₁ := hybridX 1 lorenzDt I (lorenz63HeunPropagator lorenzSigma lorenzRho lorenzDt hdt)
      (fun _ y ↦ y) x₀ (fun _ ↦ y₀) 1
    x₁ = lorenz63HeunStep lorenzSigma lorenzRho lorenzDt x₀ y₀ y₀ ∧ x₁ 0 ≠ x₀ 0 := by
  dsimp only
  have hdt : 0 ≤ lorenzDt := by norm_num [lorenzDt]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let y₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let I : ∀ n : ℕ, (Fin 2 → EuclideanSpace ℝ (Fin 1)) →
      C(Set.Icc ((n : ℝ) * lorenzDt) (((n + 1 : ℕ) : ℝ) * lorenzDt),
        EuclideanSpace ℝ (Fin 1)) :=
    fun _ s ↦ ContinuousMap.const _ (s 1)
  have hstep : hybridX 1 lorenzDt I (lorenz63HeunPropagator lorenzSigma lorenzRho lorenzDt hdt)
      (fun _ y ↦ y) x₀ (fun _ ↦ y₀) 1 =
      lorenz63HeunStep lorenzSigma lorenzRho lorenzDt x₀ y₀ y₀ := by
    rw [hybridX_succ, lorenz63HeunPropagator]; simp [I]
  refine ⟨hstep, ?_⟩
  rw [hstep, lorenz63HeunStep_def]
  norm_num [x₀, y₀, lorenzSigma, lorenzRho, lorenzDt]

/-- Non-vacuity witness for cosine annealing endpoints and L63 LSTM operation scaling. -/
theorem witness_cosineAnnealingLR_and_lstm :
    cosineAnnealingLR lorenzLSTMEtaMin lorenzLSTMEtaMax lorenzLSTMTmax 0 = 1e-3 ∧
      cosineAnnealingLR lorenzLSTMEtaMin lorenzLSTMEtaMax lorenzLSTMTmax lorenzLSTMTmax = 1e-6 ∧
      lstmStepOps 19 500 3 ≤ 8 * (19 * 500 ^ 2) :=
  ⟨by rw [cosineAnnealingLR_zero]; rfl,
    by rw [cosineAnnealingLR_Tmax _ _ (by norm_num [lorenzLSTMTmax])]; rfl,
    lstmStepOps_le_of_le (by decide)⟩

/-- Non-vacuity witness for `validPredictionIndex` and `validPredictionTime` at L63 parameters. -/
theorem witness_validPredictionTime :
    let err : ℕ → ℝ := fun n ↦ if n = 0 then 0.1 else if n = 1 then 0.25 else 0.4
    validPredictionIndex 3 err lorenzVPTThreshold = 1 ∧
      validPredictionTime lorenzLyapunovExp lorenzDt 3 err lorenzVPTThreshold = 0.0091 := by
  dsimp only
  let err : ℕ → ℝ := fun n ↦ if n = 0 then 0.1 else if n = 1 then 0.25 else 0.4
  have hidx : validPredictionIndex 3 err lorenzVPTThreshold = 1 := by
    refine le_antisymm ?_ (le_validPredictionIndex (by decide) fun i hi ↦ ?_)
    · by_contra hlt; push Not at hlt
      have h2 := validPredictionIndex_prefix 3 (by norm_num [err, lorenzVPTThreshold]) 2 hlt
      norm_num [err, lorenzVPTThreshold] at h2
    · rcases eq_or_ne i 0 with rfl | h0
      · norm_num [err, lorenzVPTThreshold]
      · have : i = 1 := by omega
        subst this; norm_num [err, lorenzVPTThreshold]
  refine ⟨hidx, ?_⟩
  rw [validPredictionTime, hidx]; norm_num [lorenzLyapunovExp, lorenzDt]

end Lorenz63Witnesses

end Papers.arxiv_2610_02564

end
