module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Gargyants, Anna Konovalova, Olga
   Rozanova, "Internal free boundary problem for cold plasma equations", arXiv:2602.03463 (v1),
   https://arxiv.org/abs/2602.03463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Generalized Strongly Singular Shock Definitions

This module formalizes the singular shock profile ansatz (`\eqref{K19}`–`\eqref{K21}`) and
Definition 3.1 (`\eqref{K190}`, `\eqref{K200}`) from Section 3.1 of Lidia Gargyants, Anna
Konovalova, and Olga Rozanova, *Internal free boundary problem for cold plasma equations*
(`arXiv:2602.03463v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_03463.SingularShockProfile`: piecewise-smooth singular shock ansatz across
  a free boundary `x = Φ(t)` separating left (`x < Φ(t)`) and right (`x > Φ(t)`) plasma states.
* `Papers.arxiv_2602_03463.tangentialDeriv`, `Papers.arxiv_2602_03463.tangentialDeriv_eq`:
  tangential delta-derivative `\frac{\delta \varphi}{\delta t}|_\gamma =
  \frac{\mathrm{d}}{\mathrm{d}t}\varphi(t, \Phi(t))` along `x = Φ(t)` and its chain-rule expansion.
* `Papers.arxiv_2602_03463.IsGeneralizedSingularSol`,
  `Papers.arxiv_2602_03463.IsPrintedEnergyWeakForm`: weak formulations of the conservative mass
  and total energy system against smooth compactly supported test functions
  `φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ)` (both the consistent `1 / 2`-scaled form and the printed
  `\eqref{K200}` form).
* `Papers.arxiv_2602_03463.IsPiecewiseC1Sides`,
  `Papers.arxiv_2602_03463.IsClassicalConservativeSolOnSides`: piecewise `C^1` side-field
  regularity and classical conservative satisfaction on `{x < Φ(t)}` and `{x > Φ(t)}`.

## Source correspondence

* `Riemann_Lida31_12.tex` (`arXiv:2602.03463v1`):
  * Section 3.1, `\eqref{K19}`–`\eqref{K21}`, Definition 3.1, `\eqref{K190}`,
    `\eqref{K200}`: `SingularShockProfile`, `tangentialDeriv`, `tangentialDeriv_eq`,
    `IsGeneralizedSingularSol`, `IsPrintedEnergyWeakForm`, `IsPiecewiseC1Sides`,
    `IsClassicalConservativeSolOnSides`.

## Formalization Notes

* In Definition 3.1 (`\eqref{K200}`, lines 294–295 of `arXiv:2602.03463v1`), the weak total-energy
  identity prints `\hat{\rho} V^2 / 2 + E^2` and `\hat{\rho}^0 (V^0)^2 / 2 + (E^0)^2` without the
  factor `1 / 2` on `E^2`, whereas both the conservative PDE `\eqref{K4}` (line 265) and Theorem 1
  `\eqref{RH2}` (line 319) carry `(\hat{\rho} V^2 + E^2) / 2`. `IsGeneralizedSingularSol` uses the
  consistent factor `1 / 2`, while `IsPrintedEnergyWeakForm` records the printed formula (refuted
  in `SingularShockProfiles.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2602_03463

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions

/-- Piecewise-smooth singular shock profile across a free boundary `x = Φ(t)` separating left
(`x < Φ(t)`) and right (`x > Φ(t)`) plasma states, carrying regular components
`(V_±, E_±, \hat{ρ}_±)`, initial regular profiles `(V^0, E^0, \hat{ρ}^0)` at `t = 0`, singular
mass amplitude `e(t)` concentrated on `x = Φ(t)`, and initial delta amplitude `e^0`. -/
@[ext]
structure SingularShockProfile where
  /-- Interface trajectory `x = Φ(t)`. -/
  Φ : ℝ → ℝ
  /-- Singular mass amplitude `e(t)` concentrated along `x = Φ(t)`. -/
  e : ℝ → ℝ
  /-- Left-side velocity field `V_-(t, x)` for `x < Φ(t)`. -/
  Vₘ : ℝ → ℝ → ℝ
  /-- Right-side velocity field `V_+(t, x)` for `x > Φ(t)`. -/
  Vₚ : ℝ → ℝ → ℝ
  /-- Left-side electric field `E_-(t, x)` for `x < Φ(t)`. -/
  Eₘ : ℝ → ℝ → ℝ
  /-- Right-side electric field `E_+(t, x)` for `x > Φ(t)`. -/
  Eₚ : ℝ → ℝ → ℝ
  /-- Left-side regular electron density `\hat{ρ}_-(t, x)` for `x < Φ(t)`. -/
  ρₘ : ℝ → ℝ → ℝ
  /-- Right-side regular electron density `\hat{ρ}_+(t, x)` for `x > Φ(t)`. -/
  ρₚ : ℝ → ℝ → ℝ
  /-- Initial regular velocity profile `V^0(x)` at `t = 0`. -/
  V₀ : ℝ → ℝ
  /-- Initial regular electric field profile `E^0(x)` at `t = 0`. -/
  E₀ : ℝ → ℝ
  /-- Initial regular density profile `\hat{ρ}^0(x)` at `t = 0`. -/
  ρ₀ : ℝ → ℝ
  /-- Initial delta-function mass amplitude `e^0` at `(t, x) = (0, 0)`. -/
  e₀ : ℝ

/-- Tangential delta-derivative `\frac{\delta \varphi}{\delta t}|_\gamma =
\frac{\mathrm{d}}{\mathrm{d}t}\varphi(t, \Phi(t))` along the interface curve `x = Φ(t)`. -/
noncomputable def tangentialDeriv (Φ : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ φ (s, Φ s)) t

theorem tangentialDeriv_def (Φ : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (t : ℝ) :
    tangentialDeriv Φ φ t = deriv (fun s ↦ φ (s, Φ s)) t := rfl

/-- Expansion of the tangential derivative along `x = Φ(t)` into partial derivatives:
`\frac{\mathrm{d}}{\mathrm{d}t}\varphi(t, \Phi(t)) = \varphi_t(t, \Phi(t)) +
\Phi'(t)\,\varphi_x(t, \Phi(t))`. -/
theorem tangentialDeriv_eq {Φ : ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {t : ℝ}
    (hφ : ContDiff ℝ 1 φ) (hΦ : DifferentiableAt ℝ Φ t) :
    tangentialDeriv Φ φ t =
      deriv (fun s ↦ φ (s, Φ t)) t + deriv Φ t * deriv (fun y ↦ φ (t, y)) (Φ t) := by
  have hdiff : DifferentiableAt ℝ φ (t, Φ t) :=
    (hφ.differentiable one_ne_zero).differentiableAt
  set L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ φ (t, Φ t)
  have hL : HasFDerivAt φ L (t, Φ t) := hdiff.hasFDerivAt
  have hcurve : HasDerivAt (fun s ↦ φ (s, Φ s)) (L (1, deriv Φ t)) t :=
    hL.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hΦ.hasDerivAt)
  have ht_slice : HasDerivAt (fun s ↦ φ (s, Φ t)) (L (1, 0)) t :=
    hL.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (Φ t)))
  have hx_slice : HasDerivAt (fun y ↦ φ (t, y)) (L (0, 1)) (Φ t) :=
    hL.comp_hasDerivAt (Φ t) ((hasDerivAt_const (Φ t) t).prodMk (hasDerivAt_id (Φ t)))
  have hvec : ((1 : ℝ), deriv Φ t) = ((1 : ℝ), (0 : ℝ)) + deriv Φ t • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [tangentialDeriv_def, hcurve.deriv, ht_slice.deriv, hx_slice.deriv, hvec, map_add, map_smul,
    smul_eq_mul]

/-- Weak formulation of a generalized strongly singular solution for the conservative mass and
total energy cold plasma system against all smooth compactly supported test functions
`φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ)`, using the total energy density `(\hat{ρ} V^2 + E^2) / 2`. -/
def IsGeneralizedSingularSol (P : SingularShockProfile) : Prop :=
  P.Φ 0 = 0 ∧ ContDiff ℝ 1 P.Φ ∧ P.e 0 = P.e₀ ∧
    ∀ φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ),
      ((∫ t in Set.Ioi (0 : ℝ),
          (∫ x in Set.Iio (P.Φ t),
            P.ρₘ t x * (deriv (fun s ↦ φ (s, x)) t +
              P.Vₘ t x * deriv (fun y ↦ φ (t, y)) x)) +
          (∫ x in Set.Ioi (P.Φ t),
            P.ρₚ t x * (deriv (fun s ↦ φ (s, x)) t +
              P.Vₚ t x * deriv (fun y ↦ φ (t, y)) x))) +
        (∫ t in Set.Ioi (0 : ℝ), P.e t * tangentialDeriv P.Φ φ t) +
        (∫ x : ℝ, P.ρ₀ x * φ (0, x)) +
        P.e 0 * φ (0, 0) = 0) ∧
      ((∫ t in Set.Ioi (0 : ℝ),
          (∫ x in Set.Iio (P.Φ t),
            ((P.ρₘ t x * P.Vₘ t x ^ 2 + P.Eₘ t x ^ 2) / 2 * deriv (fun s ↦ φ (s, x)) t +
              (P.ρₘ t x * P.Vₘ t x ^ 3 / 2) * deriv (fun y ↦ φ (t, y)) x)) +
          (∫ x in Set.Ioi (P.Φ t),
            ((P.ρₚ t x * P.Vₚ t x ^ 2 + P.Eₚ t x ^ 2) / 2 * deriv (fun s ↦ φ (s, x)) t +
              (P.ρₚ t x * P.Vₚ t x ^ 3 / 2) * deriv (fun y ↦ φ (t, y)) x))) +
        (∫ t in Set.Ioi (0 : ℝ), (P.e t * deriv P.Φ t ^ 2 / 2) * tangentialDeriv P.Φ φ t) +
        (∫ x : ℝ, ((P.ρ₀ x * P.V₀ x ^ 2 + P.E₀ x ^ 2) / 2) * φ (0, x)) +
        (P.e 0 * deriv P.Φ 0 ^ 2 / 2) * φ (0, 0) = 0)

theorem isGeneralizedSingularSol_def (P : SingularShockProfile) :
    IsGeneralizedSingularSol P ↔
      P.Φ 0 = 0 ∧ ContDiff ℝ 1 P.Φ ∧ P.e 0 = P.e₀ ∧
        ∀ φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ),
          ((∫ t in Set.Ioi (0 : ℝ),
              (∫ x in Set.Iio (P.Φ t),
                P.ρₘ t x * (deriv (fun s ↦ φ (s, x)) t +
                  P.Vₘ t x * deriv (fun y ↦ φ (t, y)) x)) +
              (∫ x in Set.Ioi (P.Φ t),
                P.ρₚ t x * (deriv (fun s ↦ φ (s, x)) t +
                  P.Vₚ t x * deriv (fun y ↦ φ (t, y)) x))) +
            (∫ t in Set.Ioi (0 : ℝ), P.e t * tangentialDeriv P.Φ φ t) +
            (∫ x : ℝ, P.ρ₀ x * φ (0, x)) +
            P.e 0 * φ (0, 0) = 0) ∧
          ((∫ t in Set.Ioi (0 : ℝ),
              (∫ x in Set.Iio (P.Φ t),
                ((P.ρₘ t x * P.Vₘ t x ^ 2 + P.Eₘ t x ^ 2) / 2 * deriv (fun s ↦ φ (s, x)) t +
                  (P.ρₘ t x * P.Vₘ t x ^ 3 / 2) * deriv (fun y ↦ φ (t, y)) x)) +
              (∫ x in Set.Ioi (P.Φ t),
                ((P.ρₚ t x * P.Vₚ t x ^ 2 + P.Eₚ t x ^ 2) / 2 * deriv (fun s ↦ φ (s, x)) t +
                  (P.ρₚ t x * P.Vₚ t x ^ 3 / 2) * deriv (fun y ↦ φ (t, y)) x))) +
            (∫ t in Set.Ioi (0 : ℝ), (P.e t * deriv P.Φ t ^ 2 / 2) * tangentialDeriv P.Φ φ t) +
            (∫ x : ℝ, ((P.ρ₀ x * P.V₀ x ^ 2 + P.E₀ x ^ 2) / 2) * φ (0, x)) +
            (P.e 0 * deriv P.Φ 0 ^ 2 / 2) * φ (0, 0) = 0) := Iff.rfl

/-- Variant weak energy identity against smooth compactly supported test functions
`φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ)` in which the electric energy density is written as
`\hat{ρ} V^2 / 2 + E^2` without the factor `1 / 2` on `E^2`. -/
def IsPrintedEnergyWeakForm (P : SingularShockProfile) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ),
    (∫ t in Set.Ioi (0 : ℝ),
        (∫ x in Set.Iio (P.Φ t),
          ((P.ρₘ t x * P.Vₘ t x ^ 2 / 2 + P.Eₘ t x ^ 2) * deriv (fun s ↦ φ (s, x)) t +
            (P.ρₘ t x * P.Vₘ t x ^ 3 / 2) * deriv (fun y ↦ φ (t, y)) x)) +
        (∫ x in Set.Ioi (P.Φ t),
          ((P.ρₚ t x * P.Vₚ t x ^ 2 / 2 + P.Eₚ t x ^ 2) * deriv (fun s ↦ φ (s, x)) t +
            (P.ρₚ t x * P.Vₚ t x ^ 3 / 2) * deriv (fun y ↦ φ (t, y)) x))) +
      (∫ t in Set.Ioi (0 : ℝ), (P.e t * deriv P.Φ t ^ 2 / 2) * tangentialDeriv P.Φ φ t) +
      (∫ x : ℝ, (P.ρ₀ x * P.V₀ x ^ 2 / 2 + P.E₀ x ^ 2) * φ (0, x)) +
      (P.e 0 * deriv P.Φ 0 ^ 2 / 2) * φ (0, 0) = 0

theorem isPrintedEnergyWeakForm_def (P : SingularShockProfile) :
    IsPrintedEnergyWeakForm P ↔
      ∀ φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ),
        (∫ t in Set.Ioi (0 : ℝ),
            (∫ x in Set.Iio (P.Φ t),
              ((P.ρₘ t x * P.Vₘ t x ^ 2 / 2 + P.Eₘ t x ^ 2) * deriv (fun s ↦ φ (s, x)) t +
                (P.ρₘ t x * P.Vₘ t x ^ 3 / 2) * deriv (fun y ↦ φ (t, y)) x)) +
            (∫ x in Set.Ioi (P.Φ t),
              ((P.ρₚ t x * P.Vₚ t x ^ 2 / 2 + P.Eₚ t x ^ 2) * deriv (fun s ↦ φ (s, x)) t +
                (P.ρₚ t x * P.Vₚ t x ^ 3 / 2) * deriv (fun y ↦ φ (t, y)) x))) +
          (∫ t in Set.Ioi (0 : ℝ), (P.e t * deriv P.Φ t ^ 2 / 2) * tangentialDeriv P.Φ φ t) +
          (∫ x : ℝ, (P.ρ₀ x * P.V₀ x ^ 2 / 2 + P.E₀ x ^ 2) * φ (0, x)) +
          (P.e 0 * deriv P.Φ 0 ^ 2 / 2) * φ (0, 0) = 0 := Iff.rfl

/-- Piecewise `C^1` regularity of the left and right regular velocity, electric, and density
fields `(V_±, E_±, \hat{ρ}_±)` on spacetime `ℝ × ℝ`. -/
def IsPiecewiseC1Sides (P : SingularShockProfile) : Prop :=
  ContDiff ℝ 1 (Function.uncurry P.Vₘ) ∧ ContDiff ℝ 1 (Function.uncurry P.Vₚ) ∧
  ContDiff ℝ 1 (Function.uncurry P.Eₘ) ∧ ContDiff ℝ 1 (Function.uncurry P.Eₚ) ∧
  ContDiff ℝ 1 (Function.uncurry P.ρₘ) ∧ ContDiff ℝ 1 (Function.uncurry P.ρₚ)

theorem isPiecewiseC1Sides_def (P : SingularShockProfile) :
    IsPiecewiseC1Sides P ↔
      ContDiff ℝ 1 (Function.uncurry P.Vₘ) ∧ ContDiff ℝ 1 (Function.uncurry P.Vₚ) ∧
      ContDiff ℝ 1 (Function.uncurry P.Eₘ) ∧ ContDiff ℝ 1 (Function.uncurry P.Eₚ) ∧
      ContDiff ℝ 1 (Function.uncurry P.ρₘ) ∧ ContDiff ℝ 1 (Function.uncurry P.ρₚ) := Iff.rfl

/-- Classical `C^1` regularity, initial trace agreement at `t = 0`, and pointwise satisfaction of
the conservative mass and total energy equations on `{x < Φ(t)}` and `{x > Φ(t)}` for `t > 0`. -/
def IsClassicalConservativeSolOnSides (P : SingularShockProfile) : Prop :=
  ContDiff ℝ 1 (Function.uncurry P.Vₘ) ∧ ContDiff ℝ 1 (Function.uncurry P.Vₚ) ∧
  ContDiff ℝ 1 (Function.uncurry P.Eₘ) ∧ ContDiff ℝ 1 (Function.uncurry P.Eₚ) ∧
  ContDiff ℝ 1 (Function.uncurry P.ρₘ) ∧ ContDiff ℝ 1 (Function.uncurry P.ρₚ) ∧
  (∀ x < 0, P.Vₘ 0 x = P.V₀ x ∧ P.Eₘ 0 x = P.E₀ x ∧ P.ρₘ 0 x = P.ρ₀ x) ∧
  (∀ x > 0, P.Vₚ 0 x = P.V₀ x ∧ P.Eₚ 0 x = P.E₀ x ∧ P.ρₚ 0 x = P.ρ₀ x) ∧
  (∀ t > 0, ∀ x < P.Φ t,
    deriv (fun s ↦ P.ρₘ s x) t + deriv (fun y ↦ P.ρₘ t y * P.Vₘ t y) x = 0 ∧
    deriv (fun s ↦ (P.ρₘ s x * P.Vₘ s x ^ 2 + P.Eₘ s x ^ 2) / 2) t +
      deriv (fun y ↦ P.ρₘ t y * P.Vₘ t y ^ 3 / 2) x = 0) ∧
  (∀ t > 0, ∀ x > P.Φ t,
    deriv (fun s ↦ P.ρₚ s x) t + deriv (fun y ↦ P.ρₚ t y * P.Vₚ t y) x = 0 ∧
    deriv (fun s ↦ (P.ρₚ s x * P.Vₚ s x ^ 2 + P.Eₚ s x ^ 2) / 2) t +
      deriv (fun y ↦ P.ρₚ t y * P.Vₚ t y ^ 3 / 2) x = 0)

theorem isClassicalConservativeSolOnSides_def (P : SingularShockProfile) :
    IsClassicalConservativeSolOnSides P ↔
      ContDiff ℝ 1 (Function.uncurry P.Vₘ) ∧ ContDiff ℝ 1 (Function.uncurry P.Vₚ) ∧
      ContDiff ℝ 1 (Function.uncurry P.Eₘ) ∧ ContDiff ℝ 1 (Function.uncurry P.Eₚ) ∧
      ContDiff ℝ 1 (Function.uncurry P.ρₘ) ∧ ContDiff ℝ 1 (Function.uncurry P.ρₚ) ∧
      (∀ x < 0, P.Vₘ 0 x = P.V₀ x ∧ P.Eₘ 0 x = P.E₀ x ∧ P.ρₘ 0 x = P.ρ₀ x) ∧
      (∀ x > 0, P.Vₚ 0 x = P.V₀ x ∧ P.Eₚ 0 x = P.E₀ x ∧ P.ρₚ 0 x = P.ρ₀ x) ∧
      (∀ t > 0, ∀ x < P.Φ t,
        deriv (fun s ↦ P.ρₘ s x) t + deriv (fun y ↦ P.ρₘ t y * P.Vₘ t y) x = 0 ∧
        deriv (fun s ↦ (P.ρₘ s x * P.Vₘ s x ^ 2 + P.Eₘ s x ^ 2) / 2) t +
          deriv (fun y ↦ P.ρₘ t y * P.Vₘ t y ^ 3 / 2) x = 0) ∧
      (∀ t > 0, ∀ x > P.Φ t,
        deriv (fun s ↦ P.ρₚ s x) t + deriv (fun y ↦ P.ρₚ t y * P.Vₚ t y) x = 0 ∧
        deriv (fun s ↦ (P.ρₚ s x * P.Vₚ s x ^ 2 + P.Eₚ s x ^ 2) / 2) t +
          deriv (fun y ↦ P.ρₚ t y * P.Vₚ t y ^ 3 / 2) x = 0) := Iff.rfl

/-- Extracting `IsPiecewiseC1Sides` from `IsClassicalConservativeSolOnSides`. -/
theorem IsClassicalConservativeSolOnSides.isPiecewiseC1Sides {P : SingularShockProfile}
    (h : IsClassicalConservativeSolOnSides P) : IsPiecewiseC1Sides P :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

end Papers.arxiv_2602_03463
