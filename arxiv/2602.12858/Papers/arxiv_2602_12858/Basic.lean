module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Felski, Andreas Fring, "Conformal
   bi-Hamiltonian structure and integrability of an interacting Pais-Uhlenbeck oscillator",
   arXiv:2602.12858 (v1), https://arxiv.org/abs/2602.12858. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Basic
public import PaperLib.LinearAlgebra.Determinant.Pfaffian

/-!
# Basic Definitions for the Interacting Pais-Uhlenbeck and Hénon-Heiles Systems

Defines the parameter structures, Lagrangians, fourth-order equations of motion, Hamiltonians,
Poisson tensors, conformal factors, and Lie symmetry generators for the interacting
Pais-Uhlenbeck (PU) oscillator with Landau-Ginzburg self-interaction and the integrable
generalised Hénon-Heiles model of `arXiv:2602.12858v1`.

## Main declarations

- `PUParams`, `HHParams`, `HHParams.toPUParams`: model parameters and reduction map.
- `puJet`, `hhJet`: phase-space jet embeddings into `Fin 4 → ℝ`.
- `lagrangianPUI`, `puFourthOrderResidual`, `ostrogradskyMomenta`,
  `hamiltonianPUIOstrogradsky`, `hamiltonianPUI`, `hamiltonianPU2`: PU Lagrangian, ODE, and
  Hamiltonians.
- `puVectorField`, `puPoissonJ1`, `puPoissonJ2`, `puConformalFactor`, `puSymmetryX1`,
  `puSymmetryX2`: PU dynamical flow, Poisson tensors, conformal factor, and Lie symmetries.
- `lagrangianHH`, `hamiltonianHH`, `hhFourthOrderResidual`, `hh1Hamiltonian`, `hh2Hamiltonian`,
  `hhVectorField`, `hhPoissonJ1`, `hhPoissonJ2`, `hhConformalFactor`, `hhSymmetryX1`,
  `hhSymmetryX2`: generalised Hénon-Heiles counterparts.

## Source correspondence

- `ConformalbiH.tex`: Sections 2 and 3, equations
  `\label{HHinter}`, `\label{Lie2}`.

## Formalization notes

- Section 2.1, Eq. (16): the printed second Hamiltonian `hamiltonianPU2Printed` carries the
  opposite sign (`+` instead of `-`) on its `g^2` block; `hamiltonianPU2` gives the corrected
  conserved Hamiltonian satisfying `f(q⃗) J₂ · ∇ℋ₂ = v⃗` and symmetry invariance.
- Section 3, Eq. (31): the printed polynomial `hhFourthOrderResidualPrinted` prints `α̃ q̈ + β̃ q`
  instead of `(α̃ + 4 β̃) q̈ + 4 α̃ β̃ q`; `hhFourthOrderResidual` gives the exact formula.
- Section 3.2, Eq. (40): the printed second symmetry generator `hhSymmetryX2Printed` has a
  spurious trailing factor `ẏ` in its `∂_y`-component; `hhSymmetryX2` removes it.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_12858

/-- Parameters `(α, β, g, E)` of the interacting Pais-Uhlenbeck oscillator with
Landau-Ginzburg self-interaction. -/
@[ext]
structure PUParams where
  /-- Standard Pais-Uhlenbeck quadratic frequency parameter `α`. -/
  α : ℝ
  /-- Standard Pais-Uhlenbeck quadratic restoring parameter `β`. -/
  β : ℝ
  /-- Landau-Ginzburg interaction coupling constant `g`. -/
  g : ℝ
  /-- Energy parameter `E` inherited from the Hénon-Heiles reduction. -/
  E : ℝ

/-- Parameters `(α̃, β̃, g₁, g₂)` of the generalised Hénon-Heiles model. -/
@[ext]
structure HHParams where
  /-- Harmonic frequency parameter `α̃` for `x`. -/
  αTilde : ℝ
  /-- Harmonic frequency parameter `β̃` for `y`. -/
  βTilde : ℝ
  /-- Cubic cross-coupling parameter `g₁` multiplying `x y²`. -/
  g₁ : ℝ
  /-- Cubic self-coupling parameter `g₂` multiplying `x³ / 3`. -/
  g₂ : ℝ

/-- Parameter map sending generalised Hénon-Heiles parameters `(α̃, β̃, g₁, g₂)` and energy `E`
to the interacting Pais-Uhlenbeck parameters `(α̃ + 4 β̃, 4 α̃ β̃, g₂, E)`. -/
def HHParams.toPUParams (p : HHParams) (E : ℝ) : PUParams where
  α := p.αTilde + 4 * p.βTilde
  β := 4 * p.αTilde * p.βTilde
  g := p.g₂
  E := E

@[simp]
theorem HHParams.toPUParams_α (p : HHParams) (E : ℝ) :
    (p.toPUParams E).α = p.αTilde + 4 * p.βTilde := rfl

@[simp]
theorem HHParams.toPUParams_β (p : HHParams) (E : ℝ) :
    (p.toPUParams E).β = 4 * p.αTilde * p.βTilde := rfl

@[simp]
theorem HHParams.toPUParams_g (p : HHParams) (E : ℝ) :
    (p.toPUParams E).g = p.g₂ := rfl

@[simp]
theorem HHParams.toPUParams_E (p : HHParams) (E : ℝ) :
    (p.toPUParams E).E = E := rfl

/-- Phase-space jet `(q(t), q̇(t), q̈(t), q⃛(t))` in `Fin 4 → ℝ` associated to `q : ℝ → ℝ`. -/
def puJet (q : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  ![q t, iteratedDeriv 1 q t, iteratedDeriv 2 q t, iteratedDeriv 3 q t]

@[simp]
theorem puJet_zero (q : ℝ → ℝ) (t : ℝ) : puJet q t 0 = q t := rfl

@[simp]
theorem puJet_one (q : ℝ → ℝ) (t : ℝ) : puJet q t 1 = iteratedDeriv 1 q t := rfl

@[simp]
theorem puJet_two (q : ℝ → ℝ) (t : ℝ) : puJet q t 2 = iteratedDeriv 2 q t := rfl

@[simp]
theorem puJet_three (q : ℝ → ℝ) (t : ℝ) : puJet q t 3 = iteratedDeriv 3 q t := rfl

/-- Phase-space vector `(x(t), y(t), ẋ(t), ẏ(t))` in `Fin 4 → ℝ` associated to `x, y : ℝ → ℝ`. -/
def hhJet (x y : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  ![x t, y t, iteratedDeriv 1 x t, iteratedDeriv 1 y t]

@[simp]
theorem hhJet_zero (x y : ℝ → ℝ) (t : ℝ) : hhJet x y t 0 = x t := rfl

@[simp]
theorem hhJet_one (x y : ℝ → ℝ) (t : ℝ) : hhJet x y t 1 = y t := rfl

@[simp]
theorem hhJet_two (x y : ℝ → ℝ) (t : ℝ) : hhJet x y t 2 = iteratedDeriv 1 x t := rfl

@[simp]
theorem hhJet_three (x y : ℝ → ℝ) (t : ℝ) : hhJet x y t 3 = iteratedDeriv 1 y t := rfl

/-- Second-order Lagrangian `ℒ_PUI(q, q̇, q̈)` of the interacting Pais-Uhlenbeck oscillator with
Landau-Ginzburg interaction term. -/
def lagrangianPUI (p : PUParams) (q dq ddq : ℝ) : ℝ :=
  ddq ^ 2 / 2 - p.α * dq ^ 2 / 2 + p.β * q ^ 2 / 2 +
    (p.g / 3) * (5 * q * dq ^ 2 - 2 * p.E * q - p.α * q ^ 3 + (5 / 6) * p.g * q ^ 4)

theorem lagrangianPUI_def (p : PUParams) (q dq ddq : ℝ) :
    lagrangianPUI p q dq ddq =
      ddq ^ 2 / 2 - p.α * dq ^ 2 / 2 + p.β * q ^ 2 / 2 +
        (p.g / 3) * (5 * q * dq ^ 2 - 2 * p.E * q - p.α * q ^ 3 + (5 / 6) * p.g * q ^ 4) := rfl

/-- Residual of the fourth-order Euler-Lagrange equation for the interacting
Pais-Uhlenbeck oscillator. -/
def puFourthOrderResidual (p : PUParams) (q dq ddq ddddq : ℝ) : ℝ :=
  ddddq + p.α * ddq + p.β * q - (10 / 3) * p.g * q * ddq - (5 * p.g * dq ^ 2) / 3 -
    (2 * p.E * p.g) / 3 - p.g * p.α * q ^ 2 + (10 / 9) * p.g ^ 2 * q ^ 3

theorem puFourthOrderResidual_def (p : PUParams) (q dq ddq ddddq : ℝ) :
    puFourthOrderResidual p q dq ddq ddddq =
      ddddq + p.α * ddq + p.β * q - (10 / 3) * p.g * q * ddq - (5 * p.g * dq ^ 2) / 3 -
        (2 * p.E * p.g) / 3 - p.g * p.α * q ^ 2 + (10 / 9) * p.g ^ 2 * q ^ 3 := rfl

/-- Ostrogradsky conjugate momenta `(π₁, π₂)` corresponding to
`(q, q̇, q̈, q⃛)`. -/
def ostrogradskyMomenta (p : PUParams) (q dq ddq dddq : ℝ) : ℝ × ℝ :=
  ((10 / 3) * p.g * q * dq - dddq - p.α * dq, ddq)

theorem ostrogradskyMomenta_def (p : PUParams) (q dq ddq dddq : ℝ) :
    ostrogradskyMomenta p q dq ddq dddq =
      ((10 / 3) * p.g * q * dq - dddq - p.α * dq, ddq) := rfl

/-- Ostrogradsky Hamiltonian `ℋ_PUI(q₁, q₂, π₁, π₂)` in canonical phase-space coordinates. -/
def hamiltonianPUIOstrogradsky (p : PUParams) (q₁ q₂ π₁ π₂ : ℝ) : ℝ :=
  π₁ * q₂ + π₂ ^ 2 / 2 + (p.α / 2) * q₂ ^ 2 - (p.β / 2) * q₁ ^ 2 +
    (p.g / 3) * (2 * p.E * q₁ + p.α * q₁ ^ 3 - 5 * q₁ * q₂ ^ 2 - (5 / 6) * p.g * q₁ ^ 4)

theorem hamiltonianPUIOstrogradsky_def (p : PUParams) (q₁ q₂ π₁ π₂ : ℝ) :
    hamiltonianPUIOstrogradsky p q₁ q₂ π₁ π₂ =
      π₁ * q₂ + π₂ ^ 2 / 2 + (p.α / 2) * q₂ ^ 2 - (p.β / 2) * q₁ ^ 2 +
        (p.g / 3) * (2 * p.E * q₁ + p.α * q₁ ^ 3 - 5 * q₁ * q₂ ^ 2 - (5 / 6) * p.g * q₁ ^ 4) := rfl

/-- First Hamiltonian `ℋ_PUI(q, q̇, q̈, q⃛)` on `Fin 4 → ℝ` expressed in higher-derivative
coordinates. -/
def hamiltonianPUI (p : PUParams) (x : Fin 4 → ℝ) : ℝ :=
  x 2 ^ 2 / 2 - (p.α / 2) * x 1 ^ 2 - (p.β / 2) * x 0 ^ 2 - x 1 * x 3 +
    (p.g / 3) * (2 * p.E * x 0 + p.α * x 0 ^ 3 - (5 / 6) * p.g * x 0 ^ 4 + 5 * x 0 * x 1 ^ 2)

theorem hamiltonianPUI_def (p : PUParams) (x : Fin 4 → ℝ) :
    hamiltonianPUI p x =
      x 2 ^ 2 / 2 - (p.α / 2) * x 1 ^ 2 - (p.β / 2) * x 0 ^ 2 - x 1 * x 3 +
        (p.g / 3) * (2 * p.E * x 0 + p.α * x 0 ^ 3 - (5 / 6) * p.g * x 0 ^ 4 +
          5 * x 0 * x 1 ^ 2) := rfl

/-- Corrected second conserved Hamiltonian `ℋ₂(q, q̇, q̈, q⃛)` of the interacting Pais-Uhlenbeck
system (with `-` on the `g²` block), generating `puVectorField` directly via
`puConformalFactor` and `puPoissonJ2`. -/
def hamiltonianPU2 (p : PUParams) (x : Fin 4 → ℝ) : ℝ :=
  p.β * x 1 ^ 2 / 2 - p.α * x 2 ^ 2 / 2 - x 3 ^ 2 / 2 - x 0 * p.β * x 2 +
    p.g * (2 * x 0 ^ 3 * p.β / 3 + 2 * p.E * x 2 / 3 + x 0 ^ 2 * p.α * x 2 -
      x 1 ^ 2 * x 2 / 3 + 2 * x 0 * x 2 ^ 2 / 3 + 2 * x 0 * x 1 * x 3) -
    p.g ^ 2 * (2 * p.E * x 0 ^ 2 / 3 + x 0 ^ 4 * p.α / 2 +
      (5 / 3) * x 0 ^ 2 * x 1 ^ 2 + (10 * x 0 ^ 3 * x 2) / 9) +
    p.g ^ 3 * (4 / 9) * x 0 ^ 5

theorem hamiltonianPU2_def (p : PUParams) (x : Fin 4 → ℝ) :
    hamiltonianPU2 p x =
      p.β * x 1 ^ 2 / 2 - p.α * x 2 ^ 2 / 2 - x 3 ^ 2 / 2 - x 0 * p.β * x 2 +
        p.g * (2 * x 0 ^ 3 * p.β / 3 + 2 * p.E * x 2 / 3 + x 0 ^ 2 * p.α * x 2 -
          x 1 ^ 2 * x 2 / 3 + 2 * x 0 * x 2 ^ 2 / 3 + 2 * x 0 * x 1 * x 3) -
        p.g ^ 2 * (2 * p.E * x 0 ^ 2 / 3 + x 0 ^ 4 * p.α / 2 +
          (5 / 3) * x 0 ^ 2 * x 1 ^ 2 + (10 * x 0 ^ 3 * x 2) / 9) +
        p.g ^ 3 * (4 / 9) * x 0 ^ 5 := rfl

/-- As-printed second Hamiltonian from Eq. (16) of `arXiv:2602.12858v1` (with `+` instead of `-`
on its `g²` term), retained for counterexample verification. -/
def hamiltonianPU2Printed (p : PUParams) (x : Fin 4 → ℝ) : ℝ :=
  p.β * x 1 ^ 2 / 2 - p.α * x 2 ^ 2 / 2 - x 3 ^ 2 / 2 - x 0 * p.β * x 2 +
    p.g * (2 * x 0 ^ 3 * p.β / 3 + 2 * p.E * x 2 / 3 + x 0 ^ 2 * p.α * x 2 -
      x 1 ^ 2 * x 2 / 3 + 2 * x 0 * x 2 ^ 2 / 3 + 2 * x 0 * x 1 * x 3) +
    p.g ^ 2 * (2 * p.E * x 0 ^ 2 / 3 + x 0 ^ 4 * p.α / 2 +
      (5 / 3) * x 0 ^ 2 * x 1 ^ 2 + (10 * x 0 ^ 3 * x 2) / 9) +
    p.g ^ 3 * (4 / 9) * x 0 ^ 5

theorem hamiltonianPU2Printed_def (p : PUParams) (x : Fin 4 → ℝ) :
    hamiltonianPU2Printed p x =
      p.β * x 1 ^ 2 / 2 - p.α * x 2 ^ 2 / 2 - x 3 ^ 2 / 2 - x 0 * p.β * x 2 +
        p.g * (2 * x 0 ^ 3 * p.β / 3 + 2 * p.E * x 2 / 3 + x 0 ^ 2 * p.α * x 2 -
          x 1 ^ 2 * x 2 / 3 + 2 * x 0 * x 2 ^ 2 / 3 + 2 * x 0 * x 1 * x 3) +
        p.g ^ 2 * (2 * p.E * x 0 ^ 2 / 3 + x 0 ^ 4 * p.α / 2 +
          (5 / 3) * x 0 ^ 2 * x 1 ^ 2 + (10 * x 0 ^ 3 * x 2) / 9) +
        p.g ^ 3 * (4 / 9) * x 0 ^ 5 := rfl

/-- First-order dynamical vector field `v⃗(q⃗)` of the
interacting Pais-Uhlenbeck system on `Fin 4 → ℝ`. -/
def puVectorField (p : PUParams) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 1, x 2, x 3,
    -(p.α * x 2 - (10 / 3) * p.g * x 0 * x 2 - (5 * p.g * x 1 ^ 2) / 3 -
      (2 * p.E * p.g) / 3 + p.β * x 0 - p.g * p.α * x 0 ^ 2 + (10 / 9) * p.g ^ 2 * x 0 ^ 3)]

@[simp]
theorem puVectorField_zero (p : PUParams) (x : Fin 4 → ℝ) :
    puVectorField p x 0 = x 1 := rfl

@[simp]
theorem puVectorField_one (p : PUParams) (x : Fin 4 → ℝ) :
    puVectorField p x 1 = x 2 := rfl

@[simp]
theorem puVectorField_two (p : PUParams) (x : Fin 4 → ℝ) :
    puVectorField p x 2 = x 3 := rfl

@[simp]
theorem puVectorField_three (p : PUParams) (x : Fin 4 → ℝ) :
    puVectorField p x 3 =
      -(p.α * x 2 - (10 / 3) * p.g * x 0 * x 2 - (5 * p.g * x 1 ^ 2) / 3 -
        (2 * p.E * p.g) / 3 + p.β * x 0 - p.g * p.α * x 0 ^ 2 +
        (10 / 9) * p.g ^ 2 * x 0 ^ 3) := rfl

/-- First Poisson tensor `J` of the interacting Pais-Uhlenbeck system. -/
def puPoissonJ1 (p : PUParams) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, 0, 0, -1],
      ![0, 0, 1, 0],
      ![0, -1, 0, p.α - (10 / 3) * p.g * x 0],
      ![1, 0, -p.α + (10 / 3) * p.g * x 0, 0]]

theorem puPoissonJ1_def (p : PUParams) (x : Fin 4 → ℝ) :
    puPoissonJ1 p x =
      Matrix.of
        ![![0, 0, 0, -1],
          ![0, 0, 1, 0],
          ![0, -1, 0, p.α - (10 / 3) * p.g * x 0],
          ![1, 0, -p.α + (10 / 3) * p.g * x 0, 0]] := rfl

/-- Second Poisson tensor `J₂` of the interacting Pais-Uhlenbeck system. -/
def puPoissonJ2 (p : PUParams) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, 1 / p.β, 0, 2 * p.g * x 0 / p.β],
      ![-(1 / p.β), 0, -(2 * p.g * x 0 / p.β), -(2 * p.g * x 1 / p.β)],
      ![0, 2 * p.g * x 0 / p.β, 0, -1 + (2 * p.g / p.β) * ((5 * p.g * x 0 ^ 2 + x 2) / 3)],
      ![-(2 * p.g * x 0 / p.β), 2 * p.g * x 1 / p.β,
        1 + (2 * p.g / p.β) * ((-5 * p.g * x 0 ^ 2 - x 2) / 3), 0]]

theorem puPoissonJ2_def (p : PUParams) (x : Fin 4 → ℝ) :
    puPoissonJ2 p x =
      Matrix.of
        ![![0, 1 / p.β, 0, 2 * p.g * x 0 / p.β],
          ![-(1 / p.β), 0, -(2 * p.g * x 0 / p.β), -(2 * p.g * x 1 / p.β)],
          ![0, 2 * p.g * x 0 / p.β, 0, -1 + (2 * p.g / p.β) * ((5 * p.g * x 0 ^ 2 + x 2) / 3)],
          ![-(2 * p.g * x 0 / p.β), 2 * p.g * x 1 / p.β,
            1 + (2 * p.g / p.β) * ((-5 * p.g * x 0 ^ 2 - x 2) / 3), 0]] := rfl

/-- Conformal factor `f(q⃗) = 3 β / (3 β + 2 g² q² - 2 g q̈)`. -/
def puConformalFactor (p : PUParams) (x : Fin 4 → ℝ) : ℝ :=
  3 * p.β / (3 * p.β + 2 * p.g ^ 2 * x 0 ^ 2 - 2 * p.g * x 2)

theorem puConformalFactor_def (p : PUParams) (x : Fin 4 → ℝ) :
    puConformalFactor p x = 3 * p.β / (3 * p.β + 2 * p.g ^ 2 * x 0 ^ 2 - 2 * p.g * x 2) := rfl

/-- First Lie symmetry generator `X₁` of the interacting Pais-Uhlenbeck flow (time translation,
coinciding with `puVectorField`). -/
def puSymmetryX1 (p : PUParams) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  puVectorField p x

theorem puSymmetryX1_def (p : PUParams) (x : Fin 4 → ℝ) :
    puSymmetryX1 p x = puVectorField p x := rfl

/-- Second non-trivial Lie point symmetry generator `X₂` of the interacting Pais-Uhlenbeck
flow on `Fin 4 → ℝ`. -/
def puSymmetryX2 (p : PUParams) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 3 - 2 * p.g * x 0 * x 1 + p.α * x 1,
    (p.g / 9) * (6 * p.E - 10 * p.g * x 0 ^ 3 + 9 * x 0 ^ 2 * p.α -
      3 * x 1 ^ 2 + 12 * x 0 * x 2) - x 0 * p.β,
    (1 / 3) * (4 * p.g * x 0 * x 3 - 10 * p.g ^ 2 * x 0 ^ 2 * x 1 - 3 * p.β * x 1 +
      2 * p.g * x 1 * (3 * x 0 * p.α + x 2)),
    (1 / 27) * (-9 * p.β * (4 * p.g * x 0 ^ 2 + 3 * x 2) +
      2 * p.g * (12 * p.E * p.g * x 0 - 20 * p.g ^ 2 * x 0 ^ 4 +
        27 * x 1 * (x 3 + p.α * x 1) + 9 * x 2 * (x 0 * p.α + x 2) +
        3 * p.g * x 0 * (x 0 * (6 * x 0 * p.α + 5 * x 2) - 20 * x 1 ^ 2)))]

@[simp]
theorem puSymmetryX2_zero (p : PUParams) (x : Fin 4 → ℝ) :
    puSymmetryX2 p x 0 = x 3 - 2 * p.g * x 0 * x 1 + p.α * x 1 := rfl

@[simp]
theorem puSymmetryX2_one (p : PUParams) (x : Fin 4 → ℝ) :
    puSymmetryX2 p x 1 =
      (p.g / 9) * (6 * p.E - 10 * p.g * x 0 ^ 3 + 9 * x 0 ^ 2 * p.α -
        3 * x 1 ^ 2 + 12 * x 0 * x 2) - x 0 * p.β := rfl

@[simp]
theorem puSymmetryX2_two (p : PUParams) (x : Fin 4 → ℝ) :
    puSymmetryX2 p x 2 =
      (1 / 3) * (4 * p.g * x 0 * x 3 - 10 * p.g ^ 2 * x 0 ^ 2 * x 1 - 3 * p.β * x 1 +
        2 * p.g * x 1 * (3 * x 0 * p.α + x 2)) := rfl

@[simp]
theorem puSymmetryX2_three (p : PUParams) (x : Fin 4 → ℝ) :
    puSymmetryX2 p x 3 =
      (1 / 27) * (-9 * p.β * (4 * p.g * x 0 ^ 2 + 3 * x 2) +
        2 * p.g * (12 * p.E * p.g * x 0 - 20 * p.g ^ 2 * x 0 ^ 4 +
          27 * x 1 * (x 3 + p.α * x 1) + 9 * x 2 * (x 0 * p.α + x 2) +
          3 * p.g * x 0 * (x 0 * (6 * x 0 * p.α + 5 * x 2) - 20 * x 1 ^ 2))) := rfl

/-- Lagrangian `ℒ_HH(x, y, ẋ, ẏ)` of the generalised Hénon-Heiles model. -/
def lagrangianHH (p : HHParams) (x y dx dy : ℝ) : ℝ :=
  dx ^ 2 / 2 + dy ^ 2 / 2 - p.αTilde * x ^ 2 / 2 - p.βTilde * y ^ 2 / 2 -
    p.g₁ * x * y ^ 2 + p.g₂ * x ^ 3 / 3

theorem lagrangianHH_def (p : HHParams) (x y dx dy : ℝ) :
    lagrangianHH p x y dx dy =
      dx ^ 2 / 2 + dy ^ 2 / 2 - p.αTilde * x ^ 2 / 2 - p.βTilde * y ^ 2 / 2 -
        p.g₁ * x * y ^ 2 + p.g₂ * x ^ 3 / 3 := rfl

/-- Hamiltonian `ℋ_HH(x, y, ẋ, ẏ)` of the generalised Hénon-Heiles model. -/
def hamiltonianHH (p : HHParams) (x y dx dy : ℝ) : ℝ :=
  dx ^ 2 / 2 + dy ^ 2 / 2 + p.αTilde * x ^ 2 / 2 + p.βTilde * y ^ 2 / 2 -
    (1 / 3) * p.g₂ * x ^ 3 + p.g₁ * x * y ^ 2

theorem hamiltonianHH_def (p : HHParams) (x y dx dy : ℝ) :
    hamiltonianHH p x y dx dy =
      dx ^ 2 / 2 + dy ^ 2 / 2 + p.αTilde * x ^ 2 / 2 + p.βTilde * y ^ 2 / 2 -
        (1 / 3) * p.g₂ * x ^ 3 + p.g₁ * x * y ^ 2 := rfl

/-- Corrected Fordy fourth-order scalar ODE residual `x⁽⁴⁾ + F(x, ẋ, ẍ)` obtained by
eliminating `y` from the generalised Hénon-Heiles system at
energy `E`. -/
def hhFourthOrderResidual (p : HHParams) (E x dx ddx ddddx : ℝ) : ℝ :=
  ddddx + (p.αTilde + 4 * p.βTilde) * ddx + 2 * (4 * p.g₁ - p.g₂) * x * ddx -
    2 * (p.g₁ + p.g₂) * dx ^ 2 + 4 * E * p.g₁ + 4 * p.αTilde * p.βTilde * x +
    (6 * p.αTilde * p.g₁ - 4 * p.βTilde * p.g₂) * x ^ 2 - (20 / 3) * p.g₁ * p.g₂ * x ^ 3

theorem hhFourthOrderResidual_def (p : HHParams) (E x dx ddx ddddx : ℝ) :
    hhFourthOrderResidual p E x dx ddx ddddx =
      ddddx + (p.αTilde + 4 * p.βTilde) * ddx +
        2 * (4 * p.g₁ - p.g₂) * x * ddx -
        2 * (p.g₁ + p.g₂) * dx ^ 2 + 4 * E * p.g₁ + 4 * p.αTilde * p.βTilde * x +
        (6 * p.αTilde * p.g₁ - 4 * p.βTilde * p.g₂) * x ^ 2 -
        (20 / 3) * p.g₁ * p.g₂ * x ^ 3 := rfl

/-- As-printed fourth-order residual from Eq. (31) of `arXiv:2602.12858v1` (with `α̃ ẍ + β̃ x`
instead of `(α̃ + 4 β̃) ẍ + 4 α̃ β̃ x`). -/
def hhFourthOrderResidualPrinted (p : HHParams) (E x dx ddx ddddx : ℝ) : ℝ :=
  ddddx + p.αTilde * ddx + 2 * (4 * p.g₁ - p.g₂) * x * ddx -
    2 * (p.g₁ + p.g₂) * dx ^ 2 + 4 * E * p.g₁ + p.βTilde * x +
    (6 * p.αTilde * p.g₁ - 4 * p.βTilde * p.g₂) * x ^ 2 - (20 / 3) * p.g₁ * p.g₂ * x ^ 3

theorem hhFourthOrderResidualPrinted_def (p : HHParams) (E x dx ddx ddddx : ℝ) :
    hhFourthOrderResidualPrinted p E x dx ddx ddddx =
      ddddx + p.αTilde * ddx + 2 * (4 * p.g₁ - p.g₂) * x * ddx -
        2 * (p.g₁ + p.g₂) * dx ^ 2 + 4 * E * p.g₁ + p.βTilde * x +
        (6 * p.αTilde * p.g₁ - 4 * p.βTilde * p.g₂) * x ^ 2 -
        (20 / 3) * p.g₁ * p.g₂ * x ^ 3 := rfl

/-- First Hamiltonian `ℋ₁(x, y, ẋ, ẏ)` of the integrable Hénon-Heiles case `g₁ = -1, g₂ = 6`
on `Fin 4 → ℝ`. -/
def hh1Hamiltonian (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  z 2 ^ 2 / 2 + z 3 ^ 2 / 2 + (αTilde / 2) * z 0 ^ 2 + (βTilde / 2) * z 1 ^ 2 -
    2 * z 0 ^ 3 - z 0 * z 1 ^ 2

theorem hh1Hamiltonian_def (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    hh1Hamiltonian αTilde βTilde z =
      z 2 ^ 2 / 2 + z 3 ^ 2 / 2 + (αTilde / 2) * z 0 ^ 2 + (βTilde / 2) * z 1 ^ 2 -
        2 * z 0 ^ 3 - z 0 * z 1 ^ 2 := rfl

/-- Second conserved Hamiltonian `ℋ₂(x, y, ẋ, ẏ)` of the integrable Hénon-Heiles case
`g₁ = -1, g₂ = 6` on `Fin 4 → ℝ`. -/
def hh2Hamiltonian (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  (4 * βTilde - αTilde) * (z 3 ^ 2 + βTilde * z 1 ^ 2) +
    4 * (z 0 ^ 2 * z 1 ^ 2 - z 0 * z 1 ^ 2 * βTilde - z 1 * z 2 * z 3 + z 0 * z 3 ^ 2) +
    z 1 ^ 4

theorem hh2Hamiltonian_def (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    hh2Hamiltonian αTilde βTilde z =
      (4 * βTilde - αTilde) * (z 3 ^ 2 + βTilde * z 1 ^ 2) +
        4 * (z 0 ^ 2 * z 1 ^ 2 - z 0 * z 1 ^ 2 * βTilde - z 1 * z 2 * z 3 + z 0 * z 3 ^ 2) +
        z 1 ^ 4 := rfl

/-- Dynamical vector field `v⃗` of the integrable Hénon-Heiles system
`g₁ = -1, g₂ = 6` on `Fin 4 → ℝ`. -/
def hhVectorField (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 2, z 3, 6 * z 0 ^ 2 + z 1 ^ 2 - αTilde * z 0, 2 * z 0 * z 1 - βTilde * z 1]

@[simp]
theorem hhVectorField_zero (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    hhVectorField αTilde βTilde z 0 = z 2 := rfl

@[simp]
theorem hhVectorField_one (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    hhVectorField αTilde βTilde z 1 = z 3 := rfl

@[simp]
theorem hhVectorField_two (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    hhVectorField αTilde βTilde z 2 = 6 * z 0 ^ 2 + z 1 ^ 2 - αTilde * z 0 := rfl

@[simp]
theorem hhVectorField_three (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    hhVectorField αTilde βTilde z 3 = 2 * z 0 * z 1 - βTilde * z 1 := rfl

/-- Canonical Poisson tensor `J₁` of the integrable Hénon-Heiles system. -/
def hhPoissonJ1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, 0, 1, 0],
      ![0, 0, 0, 1],
      ![-1, 0, 0, 0],
      ![0, -1, 0, 0]]

theorem hhPoissonJ1_def :
    hhPoissonJ1 =
      Matrix.of
        ![![0, 0, 1, 0],
          ![0, 0, 0, 1],
          ![-1, 0, 0, 0],
          ![0, -1, 0, 0]] := rfl

/-- Second Poisson tensor `J₂` of the integrable Hénon-Heiles system. -/
def hhPoissonJ2 (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, 0, 2 * (αTilde / 4 - βTilde - z 0), -z 1],
      ![0, 0, -z 1, 0],
      ![-(2 * (αTilde / 4 - βTilde - z 0)), z 1, 0, -z 3],
      ![z 1, 0, z 3, 0]]

theorem hhPoissonJ2_def (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    hhPoissonJ2 αTilde βTilde z =
      Matrix.of
        ![![0, 0, 2 * (αTilde / 4 - βTilde - z 0), -z 1],
          ![0, 0, -z 1, 0],
          ![-(2 * (αTilde / 4 - βTilde - z 0)), z 1, 0, -z 3],
          ![z 1, 0, z 3, 0]] := rfl

/-- Conformal factor `f(y) = 1 / (4 y²)` of the integrable Hénon-Heiles system. -/
def hhConformalFactor (z : Fin 4 → ℝ) : ℝ :=
  1 / (4 * z 1 ^ 2)

theorem hhConformalFactor_def (z : Fin 4 → ℝ) :
    hhConformalFactor z = 1 / (4 * z 1 ^ 2) := rfl

/-- First Lie symmetry generator `X₁` of the integrable Hénon-Heiles flow
(time translation). -/
def hhSymmetryX1 (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  hhVectorField αTilde βTilde z

theorem hhSymmetryX1_def (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    hhSymmetryX1 αTilde βTilde z = hhVectorField αTilde βTilde z := rfl

/-- Corrected second Lie symmetry generator `X₂` of the integrable Hénon-Heiles
flow on `Fin 4 → ℝ` (ordered `(x, y, ẋ, ẏ)`). -/
def hhSymmetryX2 (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![2 * (βTilde * z 2 + z 1 * z 3),
    2 * z 1 * z 2 + (αTilde - 2 * βTilde - 4 * z 0) * z 3,
    2 * (z 0 * (2 * z 1 ^ 2 + 6 * z 0 * βTilde - αTilde * βTilde) + z 3 ^ 2),
    (4 * z 0 ^ 2 + 2 * z 1 ^ 2 - αTilde * βTilde + 2 * βTilde ^ 2) * z 1 - 2 * z 2 * z 3]

@[simp]
theorem hhSymmetryX2_zero (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    hhSymmetryX2 αTilde βTilde z 0 = 2 * (βTilde * z 2 + z 1 * z 3) := rfl

@[simp]
theorem hhSymmetryX2_one (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    hhSymmetryX2 αTilde βTilde z 1 =
      2 * z 1 * z 2 + (αTilde - 2 * βTilde - 4 * z 0) * z 3 := rfl

@[simp]
theorem hhSymmetryX2_two (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    hhSymmetryX2 αTilde βTilde z 2 =
      2 * (z 0 * (2 * z 1 ^ 2 + 6 * z 0 * βTilde - αTilde * βTilde) + z 3 ^ 2) := rfl

@[simp]
theorem hhSymmetryX2_three (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    hhSymmetryX2 αTilde βTilde z 3 =
      (4 * z 0 ^ 2 + 2 * z 1 ^ 2 - αTilde * βTilde + 2 * βTilde ^ 2) * z 1 -
        2 * z 2 * z 3 := rfl

/-- As-printed second symmetry generator from Eq. (40) of `arXiv:2602.12858v1` (with a spurious
extra factor `ẏ` in its `∂_y`-component). -/
def hhSymmetryX2Printed (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![2 * (βTilde * z 2 + z 1 * z 3),
    (2 * z 1 * z 2 + (αTilde - 2 * βTilde - 4 * z 0) * z 3) * z 3,
    2 * (z 0 * (2 * z 1 ^ 2 + 6 * z 0 * βTilde - αTilde * βTilde) + z 3 ^ 2),
    (4 * z 0 ^ 2 + 2 * z 1 ^ 2 - αTilde * βTilde + 2 * βTilde ^ 2) * z 1 - 2 * z 2 * z 3]

theorem hhSymmetryX2Printed_def (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) :
    hhSymmetryX2Printed αTilde βTilde z =
      ![2 * (βTilde * z 2 + z 1 * z 3),
        (2 * z 1 * z 2 + (αTilde - 2 * βTilde - 4 * z 0) * z 3) * z 3,
        2 * (z 0 * (2 * z 1 ^ 2 + 6 * z 0 * βTilde - αTilde * βTilde) + z 3 ^ 2),
        (4 * z 0 ^ 2 + 2 * z 1 ^ 2 - αTilde * βTilde + 2 * βTilde ^ 2) * z 1 -
          2 * z 2 * z 3] := rfl

/-- Free-limit (`g = 0`) specialization of the interacting Pais-Uhlenbeck Lagrangian. -/
theorem lagrangianPUI_zero_g (α β E q dq ddq : ℝ) :
    lagrangianPUI ⟨α, β, 0, E⟩ q dq ddq = ddq ^ 2 / 2 - α * dq ^ 2 / 2 + β * q ^ 2 / 2 := by
  rw [lagrangianPUI_def]
  ring

/-- Free-limit (`g = 0`) specialization of the first Pais-Uhlenbeck Hamiltonian. -/
theorem hamiltonianPUI_zero_g (α β E : ℝ) (x : Fin 4 → ℝ) :
    hamiltonianPUI ⟨α, β, 0, E⟩ x =
      x 2 ^ 2 / 2 - (α / 2) * x 1 ^ 2 - (β / 2) * x 0 ^ 2 - x 1 * x 3 := by
  rw [hamiltonianPUI_def]
  ring

/-- Free-limit (`g = 0`) specialization of the conformal factor `f(q⃗) = 1` for `β ≠ 0`. -/
theorem puConformalFactor_zero_g {α β E : ℝ} (hβ : β ≠ 0) (x : Fin 4 → ℝ) :
    puConformalFactor ⟨α, β, 0, E⟩ x = 1 := by
  rw [puConformalFactor_def]
  have h3β : (3 : ℝ) * β ≠ 0 := mul_ne_zero (by norm_num) hβ
  have hden : 3 * β + 2 * (0 : ℝ) ^ 2 * x 0 ^ 2 - 2 * 0 * x 2 = 3 * β := by ring
  rw [hden, div_self h3β]

end Papers.arxiv_2602_12858
end
