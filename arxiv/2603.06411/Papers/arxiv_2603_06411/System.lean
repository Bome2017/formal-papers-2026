module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Hayat, Nathan Lichtlé, "Exponential
   stability of the linearized viscous Saint-Venant equations using a quadratic Lyapunov
   function", arXiv:2603.06411 (v1), https://arxiv.org/abs/2603.06411v1, DOI:
   https://doi.org/10.1109/TAC.2025.3644127. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Viscous Saint-Venant System, Linearization, and Lyapunov Setup

This module defines the one-dimensional viscous Saint-Venant equations, the steady-state ODE, the
linearized second-order PDE system with boundary feedback conditions, the diagonal quadratic
Lyapunov functional, the unbounded spatial generator on `L²((0, L); ℝ²)`, and the notion of
exponential stability in the `L²` norm.

## Main declarations

* `frictionTerm`, `reducedFriction`, `frictionDerivH`: laminar friction term `f(H, V)` and its
  derivatives.
* `IsSubcritical`, `HasSteadyStateThreshold`: subcritical flow condition `g H* > V*²` and
  upper threshold `g H*(0) < (2 + √2) V*(0)²`.
* `IsSteadyState`: time-invariant `C²` equilibrium `(H*, V*)` of the viscous Saint-Venant system.
* `linMatrixA`, `linMatrixB`, `linMatrixC`: coefficient matrices of the linearized system.
* `bcB0Lower`, `bcB0Upper`, `bcB1Lower`, `bcB1Upper`, `bcC1Lower`, `bcC1Upper`,
  `SatisfiesBCConstraints`: critical boundary feedback parameter thresholds.
* `lyapWeightQ`, `lyapFunctional`: diagonal quadratic Lyapunov weight `Q(x)` and functional `W`.
* `L2StateSpace`, `IsInOperatorDomain`, `linSpatialOperator`, `IsExponentiallyStable`: Hilbert
  state space `L²((0, L); ℝ²)`, spatial differential operator `𝒜`, and `L²` exponential stability.

## Source correspondence

* Equations (1)–(3): `frictionTerm`.
* Equations (4)–(5): `IsSubcritical`, boundary conditions.
* Equations (7)–(10): `linMatrixA`, `linMatrixB`, `linMatrixC`, linearized boundary
  conditions.
* Definition 3.1: `IsExponentiallyStable`.
* Equations (15)–(18): `bcB0Lower`, `bcB0Upper`, `bcB1Lower`, `bcB1Upper`, `bcC1Lower`,
  `bcC1Upper`, `SatisfiesBCConstraints`.
* Equations (19)–(22): `lyapWeightQ`, `lyapTildeQ1`, `lyapTildeQ2`, `lyapFunctional`.
* Appendix D, Equations (69)–(70): `IsInOperatorDomain`, `linSpatialOperator`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2603_06411

/-! ## Friction Terms and Equilibrium Conditions -/

/-- The modified laminar friction term `f(H, V) = κ V / (1 + κ H / (3 μ))` in the viscous
Saint-Venant momentum equation. -/
def frictionTerm (κ μ H V : ℝ) : ℝ :=
  κ * V / (1 + κ * H / (3 * μ))

/-- Unfolding lemma for `frictionTerm`. -/
theorem frictionTerm_def (κ μ H V : ℝ) :
    frictionTerm κ μ H V = κ * V / (1 + κ * H / (3 * μ)) :=
  rfl

/-- Alternative cleared-denominator formula `f(H, V) = 3 μ κ V / (3 μ + κ H)` valid for
`μ ≠ 0` and `3 μ + κ H ≠ 0`. -/
theorem frictionTerm_eq_mul_div {κ μ H V : ℝ} (hμ : μ ≠ 0) (hden : 3 * μ + κ * H ≠ 0) :
    frictionTerm κ μ H V = 3 * μ * κ * V / (3 * μ + κ * H) := by
  rw [frictionTerm_def]
  have h1 : 1 + κ * H / (3 * μ) = (3 * μ + κ * H) / (3 * μ) := by
    field_simp
  rw [h1]
  field_simp

/-- Positivity of `frictionTerm` for positive parameters and states. -/
theorem frictionTerm_pos {κ μ H V : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hH : 0 < H) (hV : 0 < V) :
    0 < frictionTerm κ μ H V := by
  rw [frictionTerm_def]
  positivity

/-- The reduced friction function `f̃(y) = y² κ / (3 μ y + κ Q₀)` appearing in the steady-state
velocity ODE along `H* V* = Q₀`. -/
def reducedFriction (κ μ Q₀ y : ℝ) : ℝ :=
  y ^ 2 * κ / (3 * μ * y + κ * Q₀)

/-- Unfolding lemma for `reducedFriction`. -/
theorem reducedFriction_def (κ μ Q₀ y : ℝ) :
    reducedFriction κ μ Q₀ y = y ^ 2 * κ / (3 * μ * y + κ * Q₀) :=
  rfl

/-- Relation `f(Q₀ / y, y) = 3 μ f̃(y)` connecting `frictionTerm` and `reducedFriction`. -/
theorem frictionTerm_div_eq_mul_reducedFriction {κ μ Q₀ y : ℝ}
    (hμ : μ ≠ 0) (hy : y ≠ 0) :
    frictionTerm κ μ (Q₀ / y) y = 3 * μ * reducedFriction κ μ Q₀ y := by
  rw [frictionTerm_def, reducedFriction_def]
  have h1 : 1 + κ * (Q₀ / y) / (3 * μ) = (3 * μ * y + κ * Q₀) / (3 * μ * y) := by
    field_simp [hμ, hy]
  rw [h1]
  field_simp [hμ, hy]

/-- The auxiliary function `f₁(H, V) = -f(H, V) (3 μ + 2 κ H) / (3 μ H + κ H²)` arising from the
partial derivative `∂_H (f(H, V) / H) = f₁(H, V) / H`. -/
def frictionDerivH (κ μ H V : ℝ) : ℝ :=
  -frictionTerm κ μ H V * (3 * μ + 2 * κ * H) / (3 * μ * H + κ * H ^ 2)

/-- Unfolding lemma for `frictionDerivH`. -/
theorem frictionDerivH_def (κ μ H V : ℝ) :
    frictionDerivH κ μ H V =
      -frictionTerm κ μ H V * (3 * μ + 2 * κ * H) / (3 * μ * H + κ * H ^ 2) :=
  rfl

/-- Algebraic identity identifying the `(2, 1)` friction entry of the linearized matrix `C`
with `f₁(H, V) / H`. -/
theorem frictionDerivH_div_eq {κ μ H V : ℝ}
    (hμ : μ ≠ 0) (hH : H ≠ 0) (hV : V ≠ 0) (hden : 3 * μ + κ * H ≠ 0) :
    frictionDerivH κ μ H V / H =
      -frictionTerm κ μ H V / H ^ 2 - frictionTerm κ μ H V ^ 2 / (3 * μ * H * V) := by
  rw [frictionDerivH_def, frictionTerm_eq_mul_div hμ hden]
  have hden2 : 3 * μ * H + κ * H ^ 2 = H * (3 * μ + κ * H) := by ring
  rw [hden2]
  field_simp [hμ, hH, hV, hden]
  ring

/-- Nonpositivity of `frictionDerivH` for positive parameters and states. -/
theorem frictionDerivH_nonpos {κ μ H V : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (hH : 0 < H) (hV : 0 < V) :
    frictionDerivH κ μ H V ≤ 0 := by
  rw [frictionDerivH_def]
  have hf := frictionTerm_pos hκ hμ hH hV
  have hpos : 0 < 3 * μ + 2 * κ * H := by positivity
  have hnum : -frictionTerm κ μ H V * (3 * μ + 2 * κ * H) ≤ 0 := by nlinarith
  have hden : 0 < 3 * μ * H + κ * H ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

/-- Fluvial (subcritical) flow condition `V² < g H`. -/
def IsSubcritical (g H V : ℝ) : Prop :=
  V ^ 2 < g * H

/-- Unfolding lemma for `IsSubcritical`. -/
theorem isSubcritical_iff (g H V : ℝ) : IsSubcritical g H V ↔ V ^ 2 < g * H :=
  Iff.rfl

/-- Upper subcriticality threshold `g H₀ < (2 + √2) V₀²` required for stability of the viscous
linearized system with a diagonal quadratic Lyapunov function. -/
def HasSteadyStateThreshold (g H₀ V₀ : ℝ) : Prop :=
  g * H₀ < (2 + Real.sqrt 2) * V₀ ^ 2

/-- Unfolding lemma for `HasSteadyStateThreshold`. -/
theorem hasSteadyStateThreshold_iff (g H₀ V₀ : ℝ) :
    HasSteadyStateThreshold g H₀ V₀ ↔ g * H₀ < (2 + Real.sqrt 2) * V₀ ^ 2 :=
  Iff.rfl

/-- A `C²` steady-state equilibrium `(H*, V*)` of the viscous Saint-Venant system on `[0, L]`. -/
def IsSteadyState (L g κ μ : ℝ) (Hstar Vstar : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 Hstar ∧ ContDiff ℝ 2 Vstar ∧
    (∀ x ∈ Icc (0 : ℝ) L, 0 < Hstar x ∧ 0 < Vstar x) ∧
    (∀ x ∈ Icc (0 : ℝ) L, deriv (fun s => Hstar s * Vstar s) x = 0) ∧
    (∀ x ∈ Icc (0 : ℝ) L,
      Vstar x * deriv Vstar x + g * deriv Hstar x +
        frictionTerm κ μ (Hstar x) (Vstar x) / Hstar x -
        4 * μ * (deriv (fun s => Hstar s * deriv Vstar s) x / Hstar x) = 0)

/-! ## Linearized System Matrices and Boundary Thresholds -/

/-- Second-order diffusion matrix `A = diag(0, -4 μ)` of the linearized viscous Saint-Venant
system. -/
def linMatrixA (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 0, -4 * μ]

/-- Unfolding lemma for `linMatrixA`. -/
theorem linMatrixA_def (μ : ℝ) :
    linMatrixA μ = !![0, 0; 0, -4 * μ] :=
  rfl

/-- First-order transport/viscosity matrix `B(x)` of the linearized viscous Saint-Venant
system. -/
def linMatrixB (g μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Vstar x, Hstar x;
     g - 4 * μ * deriv Vstar x / Hstar x, Vstar x - 4 * μ * deriv Hstar x / Hstar x]

/-- Unfolding lemma for `linMatrixB`. -/
theorem linMatrixB_def (g μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) :
    linMatrixB g μ Hstar Vstar x =
      !![Vstar x, Hstar x;
         g - 4 * μ * deriv Vstar x / Hstar x, Vstar x - 4 * μ * deriv Hstar x / Hstar x] :=
  rfl

/-- Zero-order reaction/friction matrix `C(x)` of the linearized viscous Saint-Venant system. -/
def linMatrixC (κ μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![deriv Vstar x, deriv Hstar x;
     (4 * μ * deriv Hstar x * deriv Vstar x - frictionTerm κ μ (Hstar x) (Vstar x)) /
       Hstar x ^ 2 -
       frictionTerm κ μ (Hstar x) (Vstar x) ^ 2 / (3 * μ * Hstar x * Vstar x),
     deriv Vstar x + frictionTerm κ μ (Hstar x) (Vstar x) / (Hstar x * Vstar x)]

/-- Unfolding lemma for `linMatrixC`. -/
theorem linMatrixC_def (κ μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) :
    linMatrixC κ μ Hstar Vstar x =
      !![deriv Vstar x, deriv Hstar x;
         (4 * μ * deriv Hstar x * deriv Vstar x - frictionTerm κ μ (Hstar x) (Vstar x)) /
           Hstar x ^ 2 -
           frictionTerm κ μ (Hstar x) (Vstar x) ^ 2 / (3 * μ * Hstar x * Vstar x),
         deriv Vstar x + frictionTerm κ μ (Hstar x) (Vstar x) / (Hstar x * Vstar x)] :=
  rfl

/-- Lower boundary feedback threshold `b₀⁻` at `x = 0`. -/
def bcB0Lower (g H₀ V₀ : ℝ) : ℝ :=
  g * (1 / V₀ - Real.sqrt (1 / V₀ ^ 2 - 1 / (g * H₀)))

/-- Unfolding lemma for `bcB0Lower`. -/
theorem bcB0Lower_def (g H₀ V₀ : ℝ) :
    bcB0Lower g H₀ V₀ = g * (1 / V₀ - Real.sqrt (1 / V₀ ^ 2 - 1 / (g * H₀))) :=
  rfl

/-- Upper boundary feedback threshold `b₀⁺` at `x = 0`. -/
def bcB0Upper (g H₀ V₀ : ℝ) : ℝ :=
  g * (1 / V₀ + Real.sqrt (1 / V₀ ^ 2 - 1 / (g * H₀)))

/-- Unfolding lemma for `bcB0Upper`. -/
theorem bcB0Upper_def (g H₀ V₀ : ℝ) :
    bcB0Upper g H₀ V₀ = g * (1 / V₀ + Real.sqrt (1 / V₀ ^ 2 - 1 / (g * H₀))) :=
  rfl

/-- Lower boundary feedback threshold `b₁⁻` at `x = L`. -/
def bcB1Lower (g HL VL : ℝ) : ℝ :=
  g * (-1 / VL - Real.sqrt (1 / VL ^ 2 - 1 / (g * HL)))

/-- Unfolding lemma for `bcB1Lower`. -/
theorem bcB1Lower_def (g HL VL : ℝ) :
    bcB1Lower g HL VL = g * (-1 / VL - Real.sqrt (1 / VL ^ 2 - 1 / (g * HL))) :=
  rfl

/-- Upper boundary feedback threshold `b₁⁺` at `x = L`. -/
def bcB1Upper (g HL VL : ℝ) : ℝ :=
  g * (-1 / VL + Real.sqrt (1 / VL ^ 2 - 1 / (g * HL)))

/-- Unfolding lemma for `bcB1Upper`. -/
theorem bcB1Upper_def (g HL VL : ℝ) :
    bcB1Upper g HL VL = g * (-1 / VL + Real.sqrt (1 / VL ^ 2 - 1 / (g * HL))) :=
  rfl

/-- Lower boundary derivative feedback threshold `c₁⁻` at `x = L`. -/
def bcC1Lower (g HL VL b₁ : ℝ) : ℝ :=
  4 * (-VL - b₁ * HL - Real.sqrt (VL * (HL * VL * b₁ ^ 2 / g + 2 * HL * b₁ + VL))) /
    (HL * g - VL ^ 2)

/-- Unfolding lemma for `bcC1Lower`. -/
theorem bcC1Lower_def (g HL VL b₁ : ℝ) :
    bcC1Lower g HL VL b₁ =
      4 * (-VL - b₁ * HL - Real.sqrt (VL * (HL * VL * b₁ ^ 2 / g + 2 * HL * b₁ + VL))) /
        (HL * g - VL ^ 2) :=
  rfl

/-- Upper boundary derivative feedback threshold `c₁⁺` at `x = L`. -/
def bcC1Upper (g HL VL b₁ : ℝ) : ℝ :=
  4 * (-VL - b₁ * HL + Real.sqrt (VL * (HL * VL * b₁ ^ 2 / g + 2 * HL * b₁ + VL))) /
    (HL * g - VL ^ 2)

/-- Unfolding lemma for `bcC1Upper`. -/
theorem bcC1Upper_def (g HL VL b₁ : ℝ) :
    bcC1Upper g HL VL b₁ =
      4 * (-VL - b₁ * HL + Real.sqrt (VL * (HL * VL * b₁ ^ 2 / g + 2 * HL * b₁ + VL))) /
        (HL * g - VL ^ 2) :=
  rfl

/-- Boundary feedback parameter constraints `b₀ ∈ (b₀⁻, b₀⁺)`, `b₁ ∈ ℝ \ [b₁⁻, b₁⁺]`, and
`c₁ ∈ (c₁⁻, c₁⁺)`. -/
def SatisfiesBCConstraints (g H₀ V₀ HL VL b₀ b₁ c₁ : ℝ) : Prop :=
  bcB0Lower g H₀ V₀ < b₀ ∧ b₀ < bcB0Upper g H₀ V₀ ∧
    (b₁ < bcB1Lower g HL VL ∨ bcB1Upper g HL VL < b₁) ∧
    bcC1Lower g HL VL b₁ < c₁ ∧ c₁ < bcC1Upper g HL VL b₁

/-! ## Diagonal Quadratic Lyapunov Function -/

/-- Perturbation coefficient `q̃₁(x) = g - 4 (1 + μ) V*_x(x) / H*(x)`. -/
def lyapTildeQ1 (g μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) : ℝ :=
  g - 4 * (1 + μ) * deriv Vstar x / Hstar x

/-- Unfolding lemma for `lyapTildeQ1`. -/
theorem lyapTildeQ1_def (g μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) :
    lyapTildeQ1 g μ Hstar Vstar x = g - 4 * (1 + μ) * deriv Vstar x / Hstar x :=
  rfl

/-- Perturbation coefficient `q̃₂(x) = H*(x)`. -/
def lyapTildeQ2 (Hstar : ℝ → ℝ) (x : ℝ) : ℝ :=
  Hstar x

/-- Unfolding lemma for `lyapTildeQ2`. -/
theorem lyapTildeQ2_def (Hstar : ℝ → ℝ) (x : ℝ) :
    lyapTildeQ2 Hstar x = Hstar x :=
  rfl

/-- Diagonal Lyapunov weight matrix `Q(x) = diag(g + μ q̃₁(x), H*(x) + μ q̃₂(x))`. -/
def lyapWeightQ (g μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![g + μ * lyapTildeQ1 g μ Hstar Vstar x, 0;
     0, Hstar x + μ * lyapTildeQ2 Hstar x]

/-- Unfolding lemma for `lyapWeightQ`. -/
theorem lyapWeightQ_def (g μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) :
    lyapWeightQ g μ Hstar Vstar x =
      !![g + μ * lyapTildeQ1 g μ Hstar Vstar x, 0;
         0, Hstar x + μ * lyapTildeQ2 Hstar x] :=
  rfl

/-- Symmetry of the diagonal Lyapunov weight `Q(x)`. -/
theorem lyapWeightQ_transpose (g μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) :
    (lyapWeightQ g μ Hstar Vstar x)ᵀ = lyapWeightQ g μ Hstar Vstar x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lyapWeightQ]

/-- Symmetry condition `H* (g + μ q̃₁) = (H* + μ q̃₂) (g - 4 μ V*_x / H*)` making `Q(x) B(x)`
symmetric. -/
theorem lyapTildeQ_symmetry_relation {g μ : ℝ} {Hstar Vstar : ℝ → ℝ} {x : ℝ}
    (hH : Hstar x ≠ 0) :
    Hstar x * (g + μ * lyapTildeQ1 g μ Hstar Vstar x) =
      (Hstar x + μ * lyapTildeQ2 Hstar x) * (g - 4 * μ * deriv Vstar x / Hstar x) := by
  simp only [lyapTildeQ1, lyapTildeQ2]
  field_simp
  ring

/-- Symmetry of the matrix product `Q(x) B(x)`. -/
theorem lyapWeightQ_mul_linMatrixB_transpose {g μ : ℝ} {Hstar Vstar : ℝ → ℝ} {x : ℝ}
    (hH : Hstar x ≠ 0) :
    (lyapWeightQ g μ Hstar Vstar x * linMatrixB g μ Hstar Vstar x)ᵀ =
      lyapWeightQ g μ Hstar Vstar x * linMatrixB g μ Hstar Vstar x := by
  have hsym := lyapTildeQ_symmetry_relation (g := g) (μ := μ) (Hstar := Hstar) (Vstar := Vstar) hH
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [lyapWeightQ, linMatrixB, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.isValue, Fin.mk_one, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero,
      zero_add]
  · rw [mul_comm _ (Hstar x)]
    exact hsym.symm
  · rw [mul_comm _ (Hstar x)]
    exact hsym

/-- Quadratic Lyapunov functional `W(y) = ∫₀ᴸ y(x)ᵀ Q(x) y(x) dx`. -/
def lyapFunctional (L g μ : ℝ) (Hstar Vstar : ℝ → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x in (0 : ℝ)..L, dotProduct (y x) ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x))

/-- Unfolding lemma for `lyapFunctional`. -/
theorem lyapFunctional_def (L g μ : ℝ) (Hstar Vstar : ℝ → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    lyapFunctional L g μ Hstar Vstar y =
      ∫ x in (0 : ℝ)..L, dotProduct (y x) ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x)) :=
  rfl

/-! ## Hilbert State Space, Spatial Operator, and Exponential Stability -/

/-- The canonical Hilbert state space `L²((0, L); ℝ²)` equipped with Lebesgue measure on `(0, L)`
and standard Euclidean inner product on `ℝ²`. -/
abbrev L2StateSpace (L : ℝ) : Type :=
  MeasureTheory.Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Ioo (0 : ℝ) L))

/-- Membership in the domain `D(𝒜)` of the linearized spatial differential operator: an `L²`
class represented by a `C²` state `(h, v)` on `[0, L]` satisfying the linearized boundary
conditions `v(0) = -b₀ h(0)`, `v_x(0) = 0`, and `v(L) = b₁ h(L) + μ c₁ v_x(L)`. -/
def IsClassicalDomainState (L b₀ b₁ c₁ μ : ℝ) (h v : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 h ∧ ContDiff ℝ 2 v ∧
    v 0 = -b₀ * h 0 ∧
    deriv v 0 = 0 ∧
    v L = b₁ * h L + μ * c₁ * deriv v L

/-- Pointwise evaluation of the linearized differential expression
`-(A y_{xx} + B(x) y_x + C(x) y)` on a smooth state `(h, v)`. -/
def linDifferentialExpr (g κ μ : ℝ) (Hstar Vstar h v : ℝ → ℝ) (x : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let y : Fin 2 → ℝ := ![h x, v x]
  let yx : Fin 2 → ℝ := ![deriv h x, deriv v x]
  let yxx : Fin 2 → ℝ := ![deriv (deriv h) x, deriv (deriv v) x]
  WithLp.toLp 2 (-((linMatrixA μ).mulVec yxx + (linMatrixB g μ Hstar Vstar x).mulVec yx +
    (linMatrixC κ μ Hstar Vstar x).mulVec y))

/-- Unfolding lemma for `linDifferentialExpr`. -/
theorem linDifferentialExpr_def (g κ μ : ℝ) (Hstar Vstar h v : ℝ → ℝ) (x : ℝ) :
    linDifferentialExpr g κ μ Hstar Vstar h v x =
      let y : Fin 2 → ℝ := ![h x, v x]
      let yx : Fin 2 → ℝ := ![deriv h x, deriv v x]
      let yxx : Fin 2 → ℝ := ![deriv (deriv h) x, deriv (deriv v) x]
      WithLp.toLp 2 (-((linMatrixA μ).mulVec yxx + (linMatrixB g μ Hstar Vstar x).mulVec yx +
        (linMatrixC κ μ Hstar Vstar x).mulVec y)) :=
  rfl

/-- Exponential stability of the linearized viscous Saint-Venant Cauchy problem in the `L²` norm
(Definition 3.1): there exist `γ > 0` and `C > 0` such that for every initial condition
`y₀ ∈ L²((0, L); ℝ²)`, there is a unique mild solution `y ∈ C⁰([0, ∞); L²((0, L); ℝ²))` of
`y_t = 𝒜 y` with `y(0) = y₀`, satisfying `‖y(t)‖_{L²} ≤ C e^{-γ t} ‖y₀‖_{L²}` for all `t ≥ 0`. -/
def IsExponentiallyStable (L : ℝ) (𝒜 : L2StateSpace L →ₗ.[ℝ] L2StateSpace L) : Prop :=
  ∃ γ > 0, ∃ C > 0, ∀ y₀ : L2StateSpace L,
    ∃ y : ℝ → L2StateSpace L,
      TauCeti.Semigroups.IsMildSolution 𝒜 y₀ y ∧
      (∀ z : ℝ → L2StateSpace L,
        TauCeti.Semigroups.IsMildSolution 𝒜 y₀ z → EqOn z y (Ici 0)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ C * Real.exp (-γ * t) * ‖y₀‖)

end Papers.arxiv_2603_06411

end
