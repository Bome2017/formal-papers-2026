module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael C. Dallaston, "Self-similar smoothing of a discontinuity by degenerate cross-diffusion",
arXiv:2606.15228 (2026), https://arxiv.org/abs/2606.15228. Original paper copyright (c) 2026
Michael C. Dallaston, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Degenerate Cross-Diffusion PDEs, Similarity Reductions, and Power-Law Traveling Waves

Core definitions and exact structural theorems for Michael C. Dallaston's analysis of degenerate
cross-diffusion systems modeling biological invasion with resident-population degradation.

## Main declarations

- **PDE solution predicates**:
  - `CrossDiffusion.IsPorousMediumEqSol`: classical positive solution of the 1D porous medium
    equation `v_t = (v^m v_x)_x`.
  - `CrossDiffusion.IsCrossDiffusionReactionSol`: classical solution of the two-species
    cross-diffusion-reaction system `\tilde u_t = -\tilde u v + F(\tilde u)`,
    `v_t = ((1 - \tilde u) v_x)_x + G(\tilde u, v)`.
  - `CrossDiffusion.IsIdealizedCrossDiffusionSol`: classical solution of the idealized
    cross-diffusion model `u_t = v`, `v_t = (u v_x)_x`.
  - `CrossDiffusion.HasStepInitialCondition`: right-hand time-zero step initial condition
    `u(x, 0^+) = 0` and `v(x, 0^+) = 1` (`x < x₀`), `v(x, 0^+) = ε` (`x > x₀`).
  - `CrossDiffusion.IsPowerLawCrossDiffusionSol`,
    `CrossDiffusion.isPowerLawCrossDiffusionSol_one_iff`: classical positive solution of the
    power-law cross-diffusion system `u_t = v`, `v_t = (u^m v_x)_x` (reducing to idealized
    cross-diffusion at `m = 1`).
  - `CrossDiffusion.IsCrossDiffusionFluxExtSol`,
    `CrossDiffusion.isCrossDiffusionFluxExtSol_zero_iff`: classical solution of the
    cross-diffusion extension `u_t = v`, `v_t = (u v_x + φ(v) u_x)_x`.
- **Similarity ODE and first-order system**:
  - `CrossDiffusion.IsSimilarityOdeSolOn`, `CrossDiffusion.IsSimilarityOdeSol`: similarity ODE
    system `f - η f' = g`, `-η g' = (f g')'` on `S` (and on `{0}ᶜ`).
  - `CrossDiffusion.HasSimilarityFarField`: far-field conditions `f, g → 1` at `-∞` and `ε` at
    `+∞`.
  - `CrossDiffusion.IsFirstOrderSimSolOn`: first-order system for `(f, g, h)` with scaled flux
    `h = f g'`.
  - `CrossDiffusion.IsFluxExtSimilarityOdeSolOn`,
    `CrossDiffusion.isFluxExtSimilarityOdeSolOn_zero_iff`: similarity ODE system
    `f - η f' = g`, `-η g' = (f g' + φ(g) f')'` for the `φ(v) u_x` cross-diffusion extension.
- **Structural theorems and exact solutions**:
  - `CrossDiffusion.isIdealizedCrossDiffusionSol_similarity_iff`: exact equivalence between
    the idealized cross-diffusion PDE on `{0 < t ∧ (x - x₀) / t ∈ S}` and the similarity ODE
    system on an open set `S` not containing `0`.
  - `CrossDiffusion.isCrossDiffusionFluxExtSol_similarity_iff`: exact equivalence between the
    `φ(v) u_x` cross-diffusion PDE on `{0 < t ∧ (x - x₀) / t ∈ S}` and
    `IsFluxExtSimilarityOdeSolOn φ f g S` on any open set `S`.
  - `CrossDiffusion.hasStepInitialCondition_of_hasSimilarityFarField`: far-field similarity
    conditions imply the `t → 0^+` step initial condition.
  - `CrossDiffusion.similarity_centerline_values`: values of `u`, `v`, and `v_x` along the
    centerline `x = x₀` for `t > 0`.
  - `CrossDiffusion.isSimilarityOdeSolOn_iff_isFirstOrderSimSolOn`,
    `CrossDiffusion.isSimilarityOdeSolOn_iff_isFirstOrderSimSolOn_of_eq`: equivalence between the
    similarity ODE system and the first-order `(f, g, h)` system away from `0` and zeros of `f`.
  - `CrossDiffusion.isSimilarityOdeSolOn_linear_const`,
    `CrossDiffusion.isSimilarityOdeSol_linear_const`,
    `CrossDiffusion.isFluxExtSimilarityOdeSolOn_linear_const`: exact affine-constant similarity
    solutions.
  - `CrossDiffusion.powerLawTravelingWave_solves_pde`: exact traveling-wave solution for the
    power-law cross-diffusion PDE (`0 < m < 1`) with vanishing interface limits.
- **Non-vacuity and sharpness witnesses**:
  - `CrossDiffusion.isPorousMediumEqSol_const`,
    `CrossDiffusion.isCrossDiffusionReactionSol_equilibrium`,
    `CrossDiffusion.isIdealizedCrossDiffusionSol_linear_const`,
    `CrossDiffusion.isCrossDiffusionFluxExtSol_linear_const`,
    `CrossDiffusion.hasSimilarityFarField_rational`,
    `CrossDiffusion.hasStepInitialCondition_rational`,
    `CrossDiffusion.isFirstOrderSimSolOn_const`: concrete intended-domain witnesses.
  - `CrossDiffusion.isIdealizedCrossDiffusionSol_abs_and_not_ode`: sharpness counterexample
    showing that `0 ∉ S` cannot be dropped in `isIdealizedCrossDiffusionSol_similarity_iff`.

## Source correspondence

Corresponds to `article.tex`:
- Section 1 (`\label{eq:pme}`, `\label{eq:pdeWithReactions}`, `\label{eq:pde}`, `\label{eq:pdeIC}`):
  Eq. (1), (3a–b), (5), (6).
- Section 2.1 (`\label{eq:simode}`, `\label{eq:odeBCs}`): Eq. (7) (line 119), Eq. (8), Eq. (9),
  similarity equivalence, and initial-condition implication.
- Section 2.2 (`\label{eq:odeSystem}`): Eq. (12a–c), first-order equivalence, and exact
  linear-constant seed solution (line 186).
- Section 2.3 (lines 193–195): centerline values `u(x₀^*, t)`, `v(x₀^*, t)`, `v_x(x₀^*, t)`.
- Section 4 (`article.tex:473-477`, `\label{eq:pdeWithPower}`, lines 480–488): unnumbered
  `\phi(v) u_x` cross-diffusion extension and its similarity reduction, Eq. (36), and exact
  power-law traveling wave.

-/

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2606_15228

/-! ### 1. PDE and Initial-Condition Predicates -/

section PdePredicates

/-- Classical positive solution predicate for the 1D porous medium equation
`\partial_t v = \partial_x (v^m \partial_x v)` on a space-time domain `D`. -/
def IsPorousMediumEqSol (m : ℝ) (v : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ x t, (x, t) ∈ D →
    0 < v x t ∧
      DifferentiableAt ℝ (fun s ↦ v x s) t ∧
      DifferentiableAt ℝ (fun y ↦ v y t) x ∧
      DifferentiableAt ℝ (fun y ↦ v y t ^ m * deriv (fun z ↦ v z t) y) x ∧
      deriv (fun s ↦ v x s) t = deriv (fun y ↦ v y t ^ m * deriv (fun z ↦ v z t) y) x

/-- Definitional equality for `CrossDiffusion.IsPorousMediumEqSol`. -/
theorem isPorousMediumEqSol_def (m : ℝ) (v : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    IsPorousMediumEqSol m v D =
      (∀ x t, (x, t) ∈ D →
        0 < v x t ∧
          DifferentiableAt ℝ (fun s ↦ v x s) t ∧
          DifferentiableAt ℝ (fun y ↦ v y t) x ∧
          DifferentiableAt ℝ (fun y ↦ v y t ^ m * deriv (fun z ↦ v z t) y) x ∧
          deriv (fun s ↦ v x s) t = deriv (fun y ↦ v y t ^ m * deriv (fun z ↦ v z t) y) x) :=
  rfl

@[simp, grind =]
theorem isPorousMediumEqSol_iff {m : ℝ} {v : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} :
    IsPorousMediumEqSol m v D ↔
      ∀ x t, (x, t) ∈ D →
        0 < v x t ∧
          DifferentiableAt ℝ (fun s ↦ v x s) t ∧
          DifferentiableAt ℝ (fun y ↦ v y t) x ∧
          DifferentiableAt ℝ (fun y ↦ v y t ^ m * deriv (fun z ↦ v z t) y) x ∧
          deriv (fun s ↦ v x s) t = deriv (fun y ↦ v y t ^ m * deriv (fun z ↦ v z t) y) x :=
  Iff.rfl

/-- Domain monotonicity for porous medium equation solutions. -/
theorem IsPorousMediumEqSol.mono {m : ℝ} {v : ℝ → ℝ → ℝ} {D₁ D₂ : Set (ℝ × ℝ)}
    (h : IsPorousMediumEqSol m v D₂) (hsub : D₁ ⊆ D₂) : IsPorousMediumEqSol m v D₁ :=
  fun x t hx ↦ h x t (hsub hx)

/-- Classical solution predicate for the two-species cross-diffusion-reaction system
`\partial_t \tilde u = -\tilde u v + F(\tilde u)` and
`\partial_t v = \partial_x ((1 - \tilde u) \partial_x v) + G(\tilde u, v)` on `D`. -/
def IsCrossDiffusionReactionSol (F : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (uTilde v : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ x t, (x, t) ∈ D →
    DifferentiableAt ℝ (fun s ↦ uTilde x s) t ∧
      DifferentiableAt ℝ (fun s ↦ v x s) t ∧
      DifferentiableAt ℝ (fun y ↦ v y t) x ∧
      DifferentiableAt ℝ (fun y ↦ (1 - uTilde y t) * deriv (fun z ↦ v z t) y) x ∧
      deriv (fun s ↦ uTilde x s) t = -(uTilde x t * v x t) + F (uTilde x t) ∧
      deriv (fun s ↦ v x s) t =
        deriv (fun y ↦ (1 - uTilde y t) * deriv (fun z ↦ v z t) y) x + G (uTilde x t) (v x t)

/-- Definitional equality for `CrossDiffusion.IsCrossDiffusionReactionSol`. -/
theorem isCrossDiffusionReactionSol_def (F : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (uTilde v : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    IsCrossDiffusionReactionSol F G uTilde v D =
      (∀ x t, (x, t) ∈ D →
        DifferentiableAt ℝ (fun s ↦ uTilde x s) t ∧
          DifferentiableAt ℝ (fun s ↦ v x s) t ∧
          DifferentiableAt ℝ (fun y ↦ v y t) x ∧
          DifferentiableAt ℝ (fun y ↦ (1 - uTilde y t) * deriv (fun z ↦ v z t) y) x ∧
          deriv (fun s ↦ uTilde x s) t = -(uTilde x t * v x t) + F (uTilde x t) ∧
          deriv (fun s ↦ v x s) t =
            deriv (fun y ↦ (1 - uTilde y t) * deriv (fun z ↦ v z t) y) x +
              G (uTilde x t) (v x t)) :=
  rfl

@[simp, grind =]
theorem isCrossDiffusionReactionSol_iff {F : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {uTilde v : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} :
    IsCrossDiffusionReactionSol F G uTilde v D ↔
      ∀ x t, (x, t) ∈ D →
        DifferentiableAt ℝ (fun s ↦ uTilde x s) t ∧
          DifferentiableAt ℝ (fun s ↦ v x s) t ∧
          DifferentiableAt ℝ (fun y ↦ v y t) x ∧
          DifferentiableAt ℝ (fun y ↦ (1 - uTilde y t) * deriv (fun z ↦ v z t) y) x ∧
          deriv (fun s ↦ uTilde x s) t = -(uTilde x t * v x t) + F (uTilde x t) ∧
          deriv (fun s ↦ v x s) t =
            deriv (fun y ↦ (1 - uTilde y t) * deriv (fun z ↦ v z t) y) x +
              G (uTilde x t) (v x t) :=
  Iff.rfl

/-- Domain monotonicity for cross-diffusion-reaction solutions. -/
theorem IsCrossDiffusionReactionSol.mono {F : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {uTilde v : ℝ → ℝ → ℝ} {D₁ D₂ : Set (ℝ × ℝ)}
    (h : IsCrossDiffusionReactionSol F G uTilde v D₂) (hsub : D₁ ⊆ D₂) :
    IsCrossDiffusionReactionSol F G uTilde v D₁ :=
  fun x t hx ↦ h x t (hsub hx)

/-- Classical solution predicate for the idealized cross-diffusion system
`\partial_t u = v` and `\partial_t v = \partial_x (u \partial_x v)` on `D`. -/
def IsIdealizedCrossDiffusionSol (u v : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ x t, (x, t) ∈ D →
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun s ↦ v x s) t ∧
      DifferentiableAt ℝ (fun y ↦ v y t) x ∧
      DifferentiableAt ℝ (fun y ↦ u y t * deriv (fun z ↦ v z t) y) x ∧
      deriv (fun s ↦ u x s) t = v x t ∧
      deriv (fun s ↦ v x s) t = deriv (fun y ↦ u y t * deriv (fun z ↦ v z t) y) x

/-- Definitional equality for `CrossDiffusion.IsIdealizedCrossDiffusionSol`. -/
theorem isIdealizedCrossDiffusionSol_def (u v : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    IsIdealizedCrossDiffusionSol u v D =
      (∀ x t, (x, t) ∈ D →
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          DifferentiableAt ℝ (fun s ↦ v x s) t ∧
          DifferentiableAt ℝ (fun y ↦ v y t) x ∧
          DifferentiableAt ℝ (fun y ↦ u y t * deriv (fun z ↦ v z t) y) x ∧
          deriv (fun s ↦ u x s) t = v x t ∧
          deriv (fun s ↦ v x s) t = deriv (fun y ↦ u y t * deriv (fun z ↦ v z t) y) x) :=
  rfl

@[simp, grind =]
theorem isIdealizedCrossDiffusionSol_iff {u v : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} :
    IsIdealizedCrossDiffusionSol u v D ↔
      ∀ x t, (x, t) ∈ D →
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          DifferentiableAt ℝ (fun s ↦ v x s) t ∧
          DifferentiableAt ℝ (fun y ↦ v y t) x ∧
          DifferentiableAt ℝ (fun y ↦ u y t * deriv (fun z ↦ v z t) y) x ∧
          deriv (fun s ↦ u x s) t = v x t ∧
          deriv (fun s ↦ v x s) t = deriv (fun y ↦ u y t * deriv (fun z ↦ v z t) y) x :=
  Iff.rfl

/-- Domain monotonicity for idealized cross-diffusion solutions. -/
theorem IsIdealizedCrossDiffusionSol.mono {u v : ℝ → ℝ → ℝ} {D₁ D₂ : Set (ℝ × ℝ)}
    (h : IsIdealizedCrossDiffusionSol u v D₂) (hsub : D₁ ⊆ D₂) :
    IsIdealizedCrossDiffusionSol u v D₁ :=
  fun x t hx ↦ h x t (hsub hx)

/-- Step initial condition as `t → 0⁺` with jump at `x₀` from `1` on the left to `ε` on the
right, and `u(x, 0⁺) = 0` everywhere. -/
def HasStepInitialCondition (x₀ ε : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, Tendsto (fun t ↦ u x t) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ x < x₀, Tendsto (fun t ↦ v x t) (𝓝[>] 0) (𝓝 1)) ∧
    (∀ x > x₀, Tendsto (fun t ↦ v x t) (𝓝[>] 0) (𝓝 ε))

/-- Definitional equality for `CrossDiffusion.HasStepInitialCondition`. -/
theorem hasStepInitialCondition_def (x₀ ε : ℝ) (u v : ℝ → ℝ → ℝ) :
    HasStepInitialCondition x₀ ε u v =
      ((∀ x, Tendsto (fun t ↦ u x t) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ x < x₀, Tendsto (fun t ↦ v x t) (𝓝[>] 0) (𝓝 1)) ∧
        (∀ x > x₀, Tendsto (fun t ↦ v x t) (𝓝[>] 0) (𝓝 ε))) :=
  rfl

@[simp, grind =]
theorem hasStepInitialCondition_iff {x₀ ε : ℝ} {u v : ℝ → ℝ → ℝ} :
    HasStepInitialCondition x₀ ε u v ↔
      (∀ x, Tendsto (fun t ↦ u x t) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ x < x₀, Tendsto (fun t ↦ v x t) (𝓝[>] 0) (𝓝 1)) ∧
        (∀ x > x₀, Tendsto (fun t ↦ v x t) (𝓝[>] 0) (𝓝 ε)) :=
  Iff.rfl

/-- Classical positive solution predicate for the power-law cross-diffusion system
`\partial_t u = v` and `\partial_t v = \partial_x (u^m \partial_x v)` on `D`. -/
def IsPowerLawCrossDiffusionSol (m : ℝ) (u v : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ x t, (x, t) ∈ D →
    0 < u x t ∧
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun s ↦ v x s) t ∧
      DifferentiableAt ℝ (fun y ↦ v y t) x ∧
      DifferentiableAt ℝ (fun y ↦ u y t ^ m * deriv (fun z ↦ v z t) y) x ∧
      deriv (fun s ↦ u x s) t = v x t ∧
      deriv (fun s ↦ v x s) t = deriv (fun y ↦ u y t ^ m * deriv (fun z ↦ v z t) y) x

/-- Definitional equality for `CrossDiffusion.IsPowerLawCrossDiffusionSol`. -/
theorem isPowerLawCrossDiffusionSol_def (m : ℝ) (u v : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    IsPowerLawCrossDiffusionSol m u v D =
      (∀ x t, (x, t) ∈ D →
        0 < u x t ∧
          DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          DifferentiableAt ℝ (fun s ↦ v x s) t ∧
          DifferentiableAt ℝ (fun y ↦ v y t) x ∧
          DifferentiableAt ℝ (fun y ↦ u y t ^ m * deriv (fun z ↦ v z t) y) x ∧
          deriv (fun s ↦ u x s) t = v x t ∧
          deriv (fun s ↦ v x s) t = deriv (fun y ↦ u y t ^ m * deriv (fun z ↦ v z t) y) x) :=
  rfl

@[simp, grind =]
theorem isPowerLawCrossDiffusionSol_iff {m : ℝ} {u v : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} :
    IsPowerLawCrossDiffusionSol m u v D ↔
      ∀ x t, (x, t) ∈ D →
        0 < u x t ∧
          DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          DifferentiableAt ℝ (fun s ↦ v x s) t ∧
          DifferentiableAt ℝ (fun y ↦ v y t) x ∧
          DifferentiableAt ℝ (fun y ↦ u y t ^ m * deriv (fun z ↦ v z t) y) x ∧
          deriv (fun s ↦ u x s) t = v x t ∧
          deriv (fun s ↦ v x s) t = deriv (fun y ↦ u y t ^ m * deriv (fun z ↦ v z t) y) x :=
  Iff.rfl

/-- Domain monotonicity for power-law cross-diffusion solutions. -/
theorem IsPowerLawCrossDiffusionSol.mono {m : ℝ} {u v : ℝ → ℝ → ℝ} {D₁ D₂ : Set (ℝ × ℝ)}
    (h : IsPowerLawCrossDiffusionSol m u v D₂) (hsub : D₁ ⊆ D₂) :
    IsPowerLawCrossDiffusionSol m u v D₁ :=
  fun x t hx ↦ h x t (hsub hx)

/-- At `m = 1`, power-law cross-diffusion solutions coincide with positive idealized
cross-diffusion solutions. -/
theorem isPowerLawCrossDiffusionSol_one_iff {u v : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} :
    IsPowerLawCrossDiffusionSol 1 u v D ↔
      (∀ x t, (x, t) ∈ D → 0 < u x t) ∧ IsIdealizedCrossDiffusionSol u v D := by
  simp only [isPowerLawCrossDiffusionSol_iff, isIdealizedCrossDiffusionSol_iff, Real.rpow_one]
  exact ⟨fun h ↦ ⟨fun x t hx ↦ (h x t hx).1, fun x t hx ↦ (h x t hx).2⟩,
    fun ⟨hpos, hsol⟩ x t hx ↦ ⟨hpos x t hx, hsol x t hx⟩⟩

/-- Classical solution predicate for the cross-diffusion flux extension
`\partial_t u = v` and
`\partial_t v = \partial_x (u \partial_x v + \phi(v) \partial_x u)` on `D`. -/
def IsCrossDiffusionFluxExtSol (φ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ x t, (x, t) ∈ D →
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun s ↦ v x s) t ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (fun y ↦ v y t) x ∧
      DifferentiableAt ℝ
        (fun y ↦ u y t * deriv (fun z ↦ v z t) y + φ (v y t) * deriv (fun z ↦ u z t) y) x ∧
      deriv (fun s ↦ u x s) t = v x t ∧
      deriv (fun s ↦ v x s) t =
        deriv (fun y ↦
          u y t * deriv (fun z ↦ v z t) y + φ (v y t) * deriv (fun z ↦ u z t) y) x

/-- Definitional equality for `CrossDiffusion.IsCrossDiffusionFluxExtSol`. -/
theorem isCrossDiffusionFluxExtSol_def (φ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    IsCrossDiffusionFluxExtSol φ u v D =
      (∀ x t, (x, t) ∈ D →
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          DifferentiableAt ℝ (fun s ↦ v x s) t ∧
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (fun y ↦ v y t) x ∧
          DifferentiableAt ℝ
            (fun y ↦
              u y t * deriv (fun z ↦ v z t) y + φ (v y t) * deriv (fun z ↦ u z t) y) x ∧
          deriv (fun s ↦ u x s) t = v x t ∧
          deriv (fun s ↦ v x s) t =
            deriv (fun y ↦
              u y t * deriv (fun z ↦ v z t) y + φ (v y t) * deriv (fun z ↦ u z t) y) x) :=
  rfl

@[simp, grind =]
theorem isCrossDiffusionFluxExtSol_iff {φ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} :
    IsCrossDiffusionFluxExtSol φ u v D ↔
      ∀ x t, (x, t) ∈ D →
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          DifferentiableAt ℝ (fun s ↦ v x s) t ∧
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (fun y ↦ v y t) x ∧
          DifferentiableAt ℝ
            (fun y ↦
              u y t * deriv (fun z ↦ v z t) y + φ (v y t) * deriv (fun z ↦ u z t) y) x ∧
          deriv (fun s ↦ u x s) t = v x t ∧
          deriv (fun s ↦ v x s) t =
            deriv (fun y ↦
              u y t * deriv (fun z ↦ v z t) y + φ (v y t) * deriv (fun z ↦ u z t) y) x :=
  Iff.rfl

/-- Domain monotonicity for cross-diffusion flux-extension solutions. -/
theorem IsCrossDiffusionFluxExtSol.mono {φ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {D₁ D₂ : Set (ℝ × ℝ)}
    (h : IsCrossDiffusionFluxExtSol φ u v D₂) (hsub : D₁ ⊆ D₂) :
    IsCrossDiffusionFluxExtSol φ u v D₁ :=
  fun x t hx ↦ h x t (hsub hx)

/-- When `φ = 0`, `IsCrossDiffusionFluxExtSol` reduces to `IsIdealizedCrossDiffusionSol`
together with spatial differentiability of `u`. -/
theorem isCrossDiffusionFluxExtSol_zero_iff {u v : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} :
    IsCrossDiffusionFluxExtSol (fun _ ↦ 0) u v D ↔
      (∀ x t, (x, t) ∈ D → DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
        IsIdealizedCrossDiffusionSol u v D := by
  simp only [isCrossDiffusionFluxExtSol_iff, isIdealizedCrossDiffusionSol_iff, zero_mul, add_zero]
  constructor
  · intro h
    exact ⟨fun x t hx ↦ (h x t hx).2.2.1,
      fun x t hx ↦ ⟨(h x t hx).1, (h x t hx).2.1, (h x t hx).2.2.2⟩⟩
  · rintro ⟨hu_x, hsol⟩ x t hx
    obtain ⟨hu_t, hv_t, hv_x, hflux, heq_u, heq_v⟩ := hsol x t hx
    exact ⟨hu_t, hv_t, hu_x x t hx, hv_x, hflux, heq_u, heq_v⟩

end PdePredicates

/-! ### 2. Similarity ODE and First-Order System Predicates -/

section OdePredicates

/-- Similarity ODE system `f - η f' = g` and `-η g' = (f g')'` on a set `S ⊆ ℝ`. -/
def IsSimilarityOdeSolOn (f g : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ η ∈ S,
    DifferentiableAt ℝ f η ∧
      DifferentiableAt ℝ g η ∧
      DifferentiableAt ℝ (fun ξ ↦ f ξ * deriv g ξ) η ∧
      f η - η * deriv f η = g η ∧
      -(η * deriv g η) = deriv (fun ξ ↦ f ξ * deriv g ξ) η

/-- Definitional equality for `CrossDiffusion.IsSimilarityOdeSolOn`. -/
theorem isSimilarityOdeSolOn_def (f g : ℝ → ℝ) (S : Set ℝ) :
    IsSimilarityOdeSolOn f g S =
      (∀ η ∈ S,
        DifferentiableAt ℝ f η ∧
          DifferentiableAt ℝ g η ∧
          DifferentiableAt ℝ (fun ξ ↦ f ξ * deriv g ξ) η ∧
          f η - η * deriv f η = g η ∧
          -(η * deriv g η) = deriv (fun ξ ↦ f ξ * deriv g ξ) η) :=
  rfl

@[simp, grind =]
theorem isSimilarityOdeSolOn_iff {f g : ℝ → ℝ} {S : Set ℝ} :
    IsSimilarityOdeSolOn f g S ↔
      ∀ η ∈ S,
        DifferentiableAt ℝ f η ∧
          DifferentiableAt ℝ g η ∧
          DifferentiableAt ℝ (fun ξ ↦ f ξ * deriv g ξ) η ∧
          f η - η * deriv f η = g η ∧
          -(η * deriv g η) = deriv (fun ξ ↦ f ξ * deriv g ξ) η :=
  Iff.rfl

/-- Domain monotonicity for similarity ODE solutions. -/
theorem IsSimilarityOdeSolOn.mono {f g : ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (h : IsSimilarityOdeSolOn f g S₂) (hsub : S₁ ⊆ S₂) : IsSimilarityOdeSolOn f g S₁ :=
  fun η hη ↦ h η (hsub hη)

/-- Similarity ODE solution away from the singular point `η = 0`. -/
def IsSimilarityOdeSol (f g : ℝ → ℝ) : Prop :=
  IsSimilarityOdeSolOn f g ({0}ᶜ)

/-- Definitional equality for `CrossDiffusion.IsSimilarityOdeSol`. -/
theorem isSimilarityOdeSol_def (f g : ℝ → ℝ) :
    IsSimilarityOdeSol f g = IsSimilarityOdeSolOn f g ({0}ᶜ) :=
  rfl

@[simp, grind =]
theorem isSimilarityOdeSol_iff {f g : ℝ → ℝ} :
    IsSimilarityOdeSol f g ↔ IsSimilarityOdeSolOn f g ({0}ᶜ) :=
  Iff.rfl

/-- Far-field boundary conditions for similarity profiles: `f, g → 1` as `η → -∞` and
`f, g → ε` as `η → +∞`. -/
def HasSimilarityFarField (f g : ℝ → ℝ) (ε : ℝ) : Prop :=
  Tendsto f atBot (𝓝 1) ∧
    Tendsto g atBot (𝓝 1) ∧
    Tendsto f atTop (𝓝 ε) ∧
    Tendsto g atTop (𝓝 ε)

/-- Definitional equality for `CrossDiffusion.HasSimilarityFarField`. -/
theorem hasSimilarityFarField_def (f g : ℝ → ℝ) (ε : ℝ) :
    HasSimilarityFarField f g ε =
      (Tendsto f atBot (𝓝 1) ∧
        Tendsto g atBot (𝓝 1) ∧
        Tendsto f atTop (𝓝 ε) ∧
        Tendsto g atTop (𝓝 ε)) :=
  rfl

@[simp, grind =]
theorem hasSimilarityFarField_iff {f g : ℝ → ℝ} {ε : ℝ} :
    HasSimilarityFarField f g ε ↔
      Tendsto f atBot (𝓝 1) ∧
        Tendsto g atBot (𝓝 1) ∧
        Tendsto f atTop (𝓝 ε) ∧
        Tendsto g atTop (𝓝 ε) :=
  Iff.rfl

/-- First-order ODE system `f' = (f - g) / η`, `g' = h / f`, `h' = -(η h / f)` on `S`. -/
def IsFirstOrderSimSolOn (f g h : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ η ∈ S,
    DifferentiableAt ℝ f η ∧
      DifferentiableAt ℝ g η ∧
      DifferentiableAt ℝ h η ∧
      f η ≠ 0 ∧
      η ≠ 0 ∧
      deriv f η = (f η - g η) / η ∧
      deriv g η = h η / f η ∧
      deriv h η = -(η * h η / f η)

/-- Definitional equality for `CrossDiffusion.IsFirstOrderSimSolOn`. -/
theorem isFirstOrderSimSolOn_def (f g h : ℝ → ℝ) (S : Set ℝ) :
    IsFirstOrderSimSolOn f g h S =
      (∀ η ∈ S,
        DifferentiableAt ℝ f η ∧
          DifferentiableAt ℝ g η ∧
          DifferentiableAt ℝ h η ∧
          f η ≠ 0 ∧
          η ≠ 0 ∧
          deriv f η = (f η - g η) / η ∧
          deriv g η = h η / f η ∧
          deriv h η = -(η * h η / f η)) :=
  rfl

@[simp, grind =]
theorem isFirstOrderSimSolOn_iff {f g h : ℝ → ℝ} {S : Set ℝ} :
    IsFirstOrderSimSolOn f g h S ↔
      ∀ η ∈ S,
        DifferentiableAt ℝ f η ∧
          DifferentiableAt ℝ g η ∧
          DifferentiableAt ℝ h η ∧
          f η ≠ 0 ∧
          η ≠ 0 ∧
          deriv f η = (f η - g η) / η ∧
          deriv g η = h η / f η ∧
          deriv h η = -(η * h η / f η) :=
  Iff.rfl

/-- Domain monotonicity for first-order similarity ODE solutions. -/
theorem IsFirstOrderSimSolOn.mono {f g h : ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (hsol : IsFirstOrderSimSolOn f g h S₂) (hsub : S₁ ⊆ S₂) : IsFirstOrderSimSolOn f g h S₁ :=
  fun η hη ↦ hsol η (hsub hη)

/-- Similarity ODE system `f - η f' = g` and `-η g' = (f g' + φ(g) f')'` on `S` for the
cross-diffusion flux extension `u_t = v`, `v_t = (u v_x + φ(v) u_x)_x`. -/
def IsFluxExtSimilarityOdeSolOn (φ f g : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ η ∈ S,
    DifferentiableAt ℝ f η ∧
      DifferentiableAt ℝ g η ∧
      DifferentiableAt ℝ (fun ξ ↦ f ξ * deriv g ξ + φ (g ξ) * deriv f ξ) η ∧
      f η - η * deriv f η = g η ∧
      -(η * deriv g η) = deriv (fun ξ ↦ f ξ * deriv g ξ + φ (g ξ) * deriv f ξ) η

/-- Definitional equality for `CrossDiffusion.IsFluxExtSimilarityOdeSolOn`. -/
theorem isFluxExtSimilarityOdeSolOn_def (φ f g : ℝ → ℝ) (S : Set ℝ) :
    IsFluxExtSimilarityOdeSolOn φ f g S =
      (∀ η ∈ S,
        DifferentiableAt ℝ f η ∧
          DifferentiableAt ℝ g η ∧
          DifferentiableAt ℝ (fun ξ ↦ f ξ * deriv g ξ + φ (g ξ) * deriv f ξ) η ∧
          f η - η * deriv f η = g η ∧
          -(η * deriv g η) = deriv (fun ξ ↦ f ξ * deriv g ξ + φ (g ξ) * deriv f ξ) η) :=
  rfl

@[simp, grind =]
theorem isFluxExtSimilarityOdeSolOn_iff {φ f g : ℝ → ℝ} {S : Set ℝ} :
    IsFluxExtSimilarityOdeSolOn φ f g S ↔
      ∀ η ∈ S,
        DifferentiableAt ℝ f η ∧
          DifferentiableAt ℝ g η ∧
          DifferentiableAt ℝ (fun ξ ↦ f ξ * deriv g ξ + φ (g ξ) * deriv f ξ) η ∧
          f η - η * deriv f η = g η ∧
          -(η * deriv g η) = deriv (fun ξ ↦ f ξ * deriv g ξ + φ (g ξ) * deriv f ξ) η :=
  Iff.rfl

/-- Domain monotonicity for flux-extension similarity ODE solutions. -/
theorem IsFluxExtSimilarityOdeSolOn.mono {φ f g : ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (h : IsFluxExtSimilarityOdeSolOn φ f g S₂) (hsub : S₁ ⊆ S₂) :
    IsFluxExtSimilarityOdeSolOn φ f g S₁ :=
  fun η hη ↦ h η (hsub hη)

/-- When `φ = 0`, `IsFluxExtSimilarityOdeSolOn` reduces to `IsSimilarityOdeSolOn`. -/
theorem isFluxExtSimilarityOdeSolOn_zero_iff {f g : ℝ → ℝ} {S : Set ℝ} :
    IsFluxExtSimilarityOdeSolOn (fun _ ↦ 0) f g S ↔ IsSimilarityOdeSolOn f g S := by
  simp only [isFluxExtSimilarityOdeSolOn_iff, isSimilarityOdeSolOn_iff, zero_mul, add_zero]

end OdePredicates

/-! ### 3. Similarity Reduction, Initial Condition, and Centerline Values -/

section SimilarityReduction

private lemma hasDerivAt_sub_div_const (x₀ t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y - x₀) / t) t⁻¹ x := by
  simpa only [one_div] using ((hasDerivAt_id' x).sub_const x₀).div_const t

private lemma hasDerivAt_const_sub_div (a t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ a / s) (-a / t ^ 2) t := by
  have hinv : HasDerivAt (fun s : ℝ ↦ a * s⁻¹) (a * -(t ^ 2)⁻¹) t :=
    (hasDerivAt_inv ht).const_mul a
  convert hinv using 1
  · ext s
    exact div_eq_mul_inv a s
  · ring

/-- The similarity ansatz `u(x, t) = t f((x - x₀) / t)`, `v(x, t) = g((x - x₀) / t)` satisfies the
idealized cross-diffusion PDE on `{0 < t ∧ (x - x₀) / t ∈ S}` if and only if `(f, g)` satisfies
the similarity ODE system on `S`, assuming `S` is open and `0 ∉ S`. -/
theorem isIdealizedCrossDiffusionSol_similarity_iff {f g : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (h0 : (0 : ℝ) ∉ S) (x₀ : ℝ) :
    IsIdealizedCrossDiffusionSol (fun x t ↦ t * f ((x - x₀) / t))
        (fun x t ↦ g ((x - x₀) / t)) {p | 0 < p.2 ∧ (p.1 - x₀) / p.2 ∈ S} ↔
      IsSimilarityOdeSolOn f g S := by
  rw [isIdealizedCrossDiffusionSol_iff, isSimilarityOdeSolOn_iff]
  constructor
  · intro hPDE η hη
    have hη0 : η ≠ 0 := fun h ↦ h0 (h ▸ hη)
    have hmem : (x₀ + η, (1 : ℝ)) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ (p.1 - x₀) / p.2 ∈ S} :=
      ⟨zero_lt_one, by simpa only [add_sub_cancel_left, div_one] using hη⟩
    obtain ⟨hu_t, hv_t, hv_x, hflux_x, heq_u, heq_v⟩ := hPDE (x₀ + η) 1 hmem
    have hf_diff : DifferentiableAt ℝ f η := by
      have hev : (fun r ↦ (r / η) * ((η / r) * f ((x₀ + η - x₀) / (η / r)))) =ᶠ[𝓝 η] f := by
        filter_upwards [isOpen_ne.eventually_mem hη0] with r hr
        have hr0 : r ≠ 0 := hr
        rw [add_sub_cancel_left, div_div_cancel₀ hη0]
        field_simp [hη0, hr0]
      have hcomp : DifferentiableAt ℝ
          (fun r ↦ (η / r) * f ((x₀ + η - x₀) / (η / r))) η := by
        have hdiv : HasDerivAt (fun r ↦ η / r) (-η / η ^ 2) η :=
          hasDerivAt_const_sub_div η η hη0
        have hu1 : DifferentiableAt ℝ (fun s ↦ s * f ((x₀ + η - x₀) / s)) (η / η) := by
          simpa only [div_self hη0] using hu_t
        exact hu1.comp η hdiv.differentiableAt
      exact (((differentiableAt_id.div_const η).mul hcomp).congr_of_eventuallyEq hev.symm)
    have hg_diff : DifferentiableAt ℝ g η := by
      have hshift : DifferentiableAt ℝ (fun ξ ↦ g ((x₀ + ξ - x₀) / 1)) η :=
        hv_x.comp η ((differentiableAt_const x₀).add differentiableAt_id)
      simpa only [add_sub_cancel_left, div_one] using hshift
    have hflux_eq :
        (fun y ↦ 1 * f ((y - x₀) / 1) * deriv (fun z ↦ g ((z - x₀) / 1)) y) =
          fun y ↦ f (y - x₀) * deriv g (y - x₀) := by
      ext y
      simp only [one_mul, div_one, deriv_comp_sub_const]
    have hfg_diff : DifferentiableAt ℝ (fun ξ ↦ f ξ * deriv g ξ) η := by
      have h1 : DifferentiableAt ℝ (fun y ↦ f (y - x₀) * deriv g (y - x₀)) (x₀ + η) := by
        simpa only [hflux_eq] using hflux_x
      have h2 := h1.comp η ((differentiableAt_const x₀).add differentiableAt_id)
      simpa only [Function.comp_def, add_sub_cancel_left] using h2
    have hd_inv : HasDerivAt (fun s : ℝ ↦ η / s) (-η) 1 := by
      simpa only [one_pow, div_one] using hasDerivAt_const_sub_div η 1 one_ne_zero
    have hdu : HasDerivAt (fun s : ℝ ↦ s * f ((x₀ + η - x₀) / s))
        (1 * f η + 1 * (deriv f η * -η)) 1 := by
      have hf1 : HasDerivAt (fun s : ℝ ↦ f ((x₀ + η - x₀) / s)) (deriv f η * -η) 1 := by
        simpa only [Function.comp_def, add_sub_cancel_left] using
          hf_diff.hasDerivAt.comp_of_eq 1 hd_inv (by simp)
      simpa only [add_sub_cancel_left, div_one] using (hasDerivAt_id' 1).fun_mul hf1
    have hdv : HasDerivAt (fun s : ℝ ↦ g ((x₀ + η - x₀) / s)) (deriv g η * -η) 1 := by
      simpa only [Function.comp_def, add_sub_cancel_left] using
        hg_diff.hasDerivAt.comp_of_eq 1 hd_inv (by simp)
    have heq1 : f η - η * deriv f η = g η := by
      have hleft : deriv (fun s : ℝ ↦ s * f ((x₀ + η - x₀) / s)) 1 = f η - η * deriv f η := by
        rw [hdu.deriv]
        ring
      have hright : g ((x₀ + η - x₀) / 1) = g η := by
        simp
      linarith [heq_u]
    have heq2 : -(η * deriv g η) = deriv (fun ξ ↦ f ξ * deriv g ξ) η := by
      have hleft : deriv (fun s : ℝ ↦ g ((x₀ + η - x₀) / s)) 1 = -(η * deriv g η) := by
        rw [hdv.deriv]
        ring
      have hright :
          deriv (fun y ↦ 1 * f ((y - x₀) / 1) * deriv (fun z ↦ g ((z - x₀) / 1)) y) (x₀ + η) =
            deriv (fun ξ ↦ f ξ * deriv g ξ) η := by
        rw [hflux_eq, deriv_comp_sub_const (fun ξ ↦ f ξ * deriv g ξ) x₀ (x₀ + η),
          add_sub_cancel_left]
      linarith [heq_v]
    exact ⟨hf_diff, hg_diff, hfg_diff, heq1, heq2⟩
  · intro hODE x t ⟨ht, hη⟩
    have ht0 : t ≠ 0 := ht.ne'
    set η : ℝ := (x - x₀) / t
    obtain ⟨hf_diff, hg_diff, hfg_diff, heq1, heq2⟩ := hODE η hη
    have hd_t_div : HasDerivAt (fun s : ℝ ↦ (x - x₀) / s) (-(x - x₀) / t ^ 2) t :=
      hasDerivAt_const_sub_div (x - x₀) t ht0
    have hdu : HasDerivAt (fun s : ℝ ↦ s * f ((x - x₀) / s))
        (1 * f η + t * (deriv f η * (-(x - x₀) / t ^ 2))) t :=
      (hasDerivAt_id' t).fun_mul (hf_diff.hasDerivAt.comp t hd_t_div)
    have hdv_t : HasDerivAt (fun s : ℝ ↦ g ((x - x₀) / s))
        (deriv g η * (-(x - x₀) / t ^ 2)) t :=
      hg_diff.hasDerivAt.comp t hd_t_div
    have hdv_x_all : ∀ y, (y - x₀) / t ∈ S →
        HasDerivAt (fun z : ℝ ↦ g ((z - x₀) / t)) (deriv g ((y - x₀) / t) * t⁻¹) y :=
      fun y hy ↦ (hODE _ hy).2.1.hasDerivAt.comp y (hasDerivAt_sub_div_const x₀ t y)
    have hdv_x : HasDerivAt (fun y : ℝ ↦ g ((y - x₀) / t)) (deriv g η * t⁻¹) x :=
      hdv_x_all x hη
    have hcont : Continuous (fun y : ℝ ↦ (y - x₀) / t) :=
      (continuous_id.sub continuous_const).div_const t
    have hev_flux :
        (fun y ↦ t * f ((y - x₀) / t) * deriv (fun z ↦ g ((z - x₀) / t)) y) =ᶠ[𝓝 x]
          fun y ↦ f ((y - x₀) / t) * deriv g ((y - x₀) / t) := by
      filter_upwards [(hS.preimage hcont).eventually_mem hη] with y hy
      rw [(hdv_x_all y hy).deriv]
      field_simp [ht0]
    have hd_rhs_comp : HasDerivAt (fun y ↦ f ((y - x₀) / t) * deriv g ((y - x₀) / t))
        (deriv (fun ξ ↦ f ξ * deriv g ξ) η * t⁻¹) x := by
      simpa only [Function.comp_def] using
        hfg_diff.hasDerivAt.comp x (hasDerivAt_sub_div_const x₀ t x)
    have hd_flux : HasDerivAt
        (fun y ↦ t * f ((y - x₀) / t) * deriv (fun z ↦ g ((z - x₀) / t)) y)
        (deriv (fun ξ ↦ f ξ * deriv g ξ) η * t⁻¹) x :=
      hd_rhs_comp.congr_of_eventuallyEq hev_flux
    refine ⟨hdu.differentiableAt, hdv_t.differentiableAt, hdv_x.differentiableAt,
      hd_flux.differentiableAt, ?_, ?_⟩
    · rw [hdu.deriv, ← heq1]
      dsimp only [η]
      field_simp [ht0]
      ring
    · rw [hdv_t.deriv, hd_flux.deriv, ← heq2]
      dsimp only [η]
      field_simp [ht0]

/-- Similarity far-field conditions (`f, g → 1` at `-∞` and `ε` at `+∞`) imply the step initial
condition as `t → 0⁺` around `x₀`. -/
theorem hasStepInitialCondition_of_hasSimilarityFarField {f g : ℝ → ℝ} {ε : ℝ}
    (x₀ : ℝ) (hff : HasSimilarityFarField f g ε) :
    HasStepInitialCondition x₀ ε
      (fun x t ↦ t * f ((x - x₀) / t)) (fun x t ↦ g ((x - x₀) / t)) := by
  obtain ⟨hf_bot, hg_bot, hf_top, hg_top⟩ := hff
  have hlim_bot : ∀ x < x₀, Tendsto (fun t : ℝ ↦ (x - x₀) / t) (𝓝[>] 0) atBot := by
    intro x hx
    simpa only [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr hx)
  have hlim_top : ∀ x > x₀, Tendsto (fun t : ℝ ↦ (x - x₀) / t) (𝓝[>] 0) atTop := by
    intro x hx
    simpa only [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.mpr hx)
  refine ⟨fun x ↦ ?_, fun x hx ↦ hg_bot.comp (hlim_bot x hx),
    fun x hx ↦ hg_top.comp (hlim_top x hx)⟩
  have ht_id : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · simpa only [Function.comp_def, zero_mul] using ht_id.mul (hf_bot.comp (hlim_bot x hlt))
  · simpa only [sub_self, zero_div, zero_mul] using
      ht_id.mul (tendsto_const_nhds (x := f 0))
  · simpa only [Function.comp_def, zero_mul] using ht_id.mul (hf_top.comp (hlim_top x hgt))

/-- Centerline values at `x = x₀` for `t > 0` under the similarity scaling:
`u(x₀, t) = t f(0)`, `u(x₀, t) / t = f(0)`, `v(x₀, t) = g(0)`, `v_x(x₀, t) = -a₁ / t`, and
`t v_x(x₀, t) = -a₁` when `g'(0) = -a₁`. -/
theorem similarity_centerline_values (f : ℝ → ℝ) {g : ℝ → ℝ} (x₀ : ℝ) {t a₁ : ℝ}
    (ht : 0 < t) (hg : HasDerivAt g (-a₁) 0) :
    t * f ((x₀ - x₀) / t) = t * f 0 ∧
      (t * f ((x₀ - x₀) / t)) / t = f 0 ∧
      g ((x₀ - x₀) / t) = g 0 ∧
      HasDerivAt (fun x ↦ g ((x - x₀) / t)) (-a₁ / t) x₀ ∧
      t * deriv (fun x ↦ g ((x - x₀) / t)) x₀ = -a₁ := by
  have hcomp : HasDerivAt (fun x ↦ g ((x - x₀) / t)) (-a₁ * t⁻¹) x₀ :=
    hg.comp_of_eq x₀ (hasDerivAt_sub_div_const x₀ t x₀) (by simp)
  have hcomp' : HasDerivAt (fun x ↦ g ((x - x₀) / t)) (-a₁ / t) x₀ := by
    simpa only [div_eq_mul_inv] using hcomp
  refine ⟨by simp, ?_, by simp, hcomp', ?_⟩
  · simp [mul_div_cancel_left₀ _ ht.ne']
  · rw [hcomp'.deriv, mul_div_cancel₀ _ ht.ne']

/-- The similarity ansatz `u(x, t) = t f((x - x₀) / t)`, `v(x, t) = g((x - x₀) / t)` satisfies the
cross-diffusion flux extension `u_t = v`, `v_t = (u v_x + φ(v) u_x)_x` on
`{0 < t ∧ (x - x₀) / t ∈ S}` if and only if `(f, g)` satisfies
`IsFluxExtSimilarityOdeSolOn φ f g S`, for any open set `S` and any coupling `φ : ℝ → ℝ`. -/
theorem isCrossDiffusionFluxExtSol_similarity_iff {φ f g : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (x₀ : ℝ) :
    IsCrossDiffusionFluxExtSol φ (fun x t ↦ t * f ((x - x₀) / t))
        (fun x t ↦ g ((x - x₀) / t)) {p | 0 < p.2 ∧ (p.1 - x₀) / p.2 ∈ S} ↔
      IsFluxExtSimilarityOdeSolOn φ f g S := by
  rw [isCrossDiffusionFluxExtSol_iff, isFluxExtSimilarityOdeSolOn_iff]
  constructor
  · intro hPDE η hη
    have hmem : (x₀ + η, (1 : ℝ)) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ (p.1 - x₀) / p.2 ∈ S} :=
      ⟨zero_lt_one, by simpa only [add_sub_cancel_left, div_one] using hη⟩
    obtain ⟨_, _, hu_x, hv_x, hflux_x, heq_u, heq_v⟩ := hPDE (x₀ + η) 1 hmem
    have hf_diff : DifferentiableAt ℝ f η := by
      have hshift : DifferentiableAt ℝ (fun ξ ↦ 1 * f ((x₀ + ξ - x₀) / 1)) η :=
        hu_x.comp η ((differentiableAt_const x₀).add differentiableAt_id)
      simpa only [one_mul, add_sub_cancel_left, div_one] using hshift
    have hg_diff : DifferentiableAt ℝ g η := by
      have hshift : DifferentiableAt ℝ (fun ξ ↦ g ((x₀ + ξ - x₀) / 1)) η :=
        hv_x.comp η ((differentiableAt_const x₀).add differentiableAt_id)
      simpa only [add_sub_cancel_left, div_one] using hshift
    have hflux_eq :
        (fun y ↦ 1 * f ((y - x₀) / 1) * deriv (fun z ↦ g ((z - x₀) / 1)) y +
          φ (g ((y - x₀) / 1)) * deriv (fun z ↦ 1 * f ((z - x₀) / 1)) y) =
          fun y ↦ f (y - x₀) * deriv g (y - x₀) + φ (g (y - x₀)) * deriv f (y - x₀) := by
      ext y
      simp only [one_mul, div_one, deriv_comp_sub_const]
    have hfg_diff : DifferentiableAt ℝ (fun ξ ↦ f ξ * deriv g ξ + φ (g ξ) * deriv f ξ) η := by
      have h1 :
          DifferentiableAt ℝ
            (fun y ↦ f (y - x₀) * deriv g (y - x₀) + φ (g (y - x₀)) * deriv f (y - x₀))
            (x₀ + η) := by
        simpa only [hflux_eq] using hflux_x
      have h2 := h1.comp η ((differentiableAt_const x₀).add differentiableAt_id)
      simpa only [Function.comp_def, add_sub_cancel_left] using h2
    have hd_inv : HasDerivAt (fun s : ℝ ↦ η / s) (-η) 1 := by
      simpa only [one_pow, div_one] using hasDerivAt_const_sub_div η 1 one_ne_zero
    have hdu : HasDerivAt (fun s : ℝ ↦ s * f ((x₀ + η - x₀) / s))
        (1 * f η + 1 * (deriv f η * -η)) 1 := by
      have hf1 : HasDerivAt (fun s : ℝ ↦ f ((x₀ + η - x₀) / s)) (deriv f η * -η) 1 := by
        simpa only [Function.comp_def, add_sub_cancel_left] using
          hf_diff.hasDerivAt.comp_of_eq 1 hd_inv (by simp)
      simpa only [add_sub_cancel_left, div_one] using (hasDerivAt_id' 1).fun_mul hf1
    have hdv : HasDerivAt (fun s : ℝ ↦ g ((x₀ + η - x₀) / s)) (deriv g η * -η) 1 := by
      simpa only [Function.comp_def, add_sub_cancel_left] using
        hg_diff.hasDerivAt.comp_of_eq 1 hd_inv (by simp)
    have heq1 : f η - η * deriv f η = g η := by
      have hleft : deriv (fun s : ℝ ↦ s * f ((x₀ + η - x₀) / s)) 1 = f η - η * deriv f η := by
        rw [hdu.deriv]
        ring
      have hright : g ((x₀ + η - x₀) / 1) = g η := by simp
      linarith [heq_u]
    have heq2 : -(η * deriv g η) = deriv (fun ξ ↦ f ξ * deriv g ξ + φ (g ξ) * deriv f ξ) η := by
      have hleft : deriv (fun s : ℝ ↦ g ((x₀ + η - x₀) / s)) 1 = -(η * deriv g η) := by
        rw [hdv.deriv]
        ring
      have hright :
          deriv (fun y ↦ 1 * f ((y - x₀) / 1) * deriv (fun z ↦ g ((z - x₀) / 1)) y +
              φ (g ((y - x₀) / 1)) * deriv (fun z ↦ 1 * f ((z - x₀) / 1)) y) (x₀ + η) =
            deriv (fun ξ ↦ f ξ * deriv g ξ + φ (g ξ) * deriv f ξ) η := by
        rw [hflux_eq,
          deriv_comp_sub_const
            (fun ξ ↦ f ξ * deriv g ξ + φ (g ξ) * deriv f ξ) x₀ (x₀ + η),
          add_sub_cancel_left]
      linarith [heq_v]
    exact ⟨hf_diff, hg_diff, hfg_diff, heq1, heq2⟩
  · intro hODE x t ⟨ht, hη⟩
    have ht0 : t ≠ 0 := ht.ne'
    set η : ℝ := (x - x₀) / t
    obtain ⟨hf_diff, hg_diff, hfg_diff, heq1, heq2⟩ := hODE η hη
    have hd_t_div : HasDerivAt (fun s : ℝ ↦ (x - x₀) / s) (-(x - x₀) / t ^ 2) t :=
      hasDerivAt_const_sub_div (x - x₀) t ht0
    have hdu : HasDerivAt (fun s : ℝ ↦ s * f ((x - x₀) / s))
        (1 * f η + t * (deriv f η * (-(x - x₀) / t ^ 2))) t :=
      (hasDerivAt_id' t).fun_mul (hf_diff.hasDerivAt.comp t hd_t_div)
    have hdv_t : HasDerivAt (fun s : ℝ ↦ g ((x - x₀) / s))
        (deriv g η * (-(x - x₀) / t ^ 2)) t :=
      hg_diff.hasDerivAt.comp t hd_t_div
    have hdv_x_all : ∀ y, (y - x₀) / t ∈ S →
        HasDerivAt (fun z : ℝ ↦ g ((z - x₀) / t)) (deriv g ((y - x₀) / t) * t⁻¹) y :=
      fun y hy ↦ (hODE _ hy).2.1.hasDerivAt.comp y (hasDerivAt_sub_div_const x₀ t y)
    have hdu_x_all : ∀ y, (y - x₀) / t ∈ S →
        HasDerivAt (fun z : ℝ ↦ t * f ((z - x₀) / t)) (deriv f ((y - x₀) / t)) y :=
      fun y hy ↦ by
        have h1 := ((hODE _ hy).1.hasDerivAt.comp y (hasDerivAt_sub_div_const x₀ t y)).const_mul t
        exact h1.congr_deriv (by field_simp [ht0])
    have hdu_x : HasDerivAt (fun y : ℝ ↦ t * f ((y - x₀) / t)) (deriv f η) x :=
      hdu_x_all x hη
    have hdv_x : HasDerivAt (fun y : ℝ ↦ g ((y - x₀) / t)) (deriv g η * t⁻¹) x :=
      hdv_x_all x hη
    have hcont : Continuous (fun y : ℝ ↦ (y - x₀) / t) :=
      (continuous_id.sub continuous_const).div_const t
    have hev_flux :
        (fun y ↦ t * f ((y - x₀) / t) * deriv (fun z ↦ g ((z - x₀) / t)) y +
          φ (g ((y - x₀) / t)) * deriv (fun z ↦ t * f ((z - x₀) / t)) y) =ᶠ[𝓝 x]
          fun y ↦ f ((y - x₀) / t) * deriv g ((y - x₀) / t) +
            φ (g ((y - x₀) / t)) * deriv f ((y - x₀) / t) := by
      filter_upwards [(hS.preimage hcont).eventually_mem hη] with y hy
      rw [(hdv_x_all y hy).deriv, (hdu_x_all y hy).deriv]
      field_simp [ht0]
    have hd_rhs_comp :
        HasDerivAt
          (fun y ↦ f ((y - x₀) / t) * deriv g ((y - x₀) / t) +
            φ (g ((y - x₀) / t)) * deriv f ((y - x₀) / t))
          (deriv (fun ξ ↦ f ξ * deriv g ξ + φ (g ξ) * deriv f ξ) η * t⁻¹) x := by
      simpa only [Function.comp_def] using
        hfg_diff.hasDerivAt.comp x (hasDerivAt_sub_div_const x₀ t x)
    have hd_flux :
        HasDerivAt
          (fun y ↦ t * f ((y - x₀) / t) * deriv (fun z ↦ g ((z - x₀) / t)) y +
            φ (g ((y - x₀) / t)) * deriv (fun z ↦ t * f ((z - x₀) / t)) y)
          (deriv (fun ξ ↦ f ξ * deriv g ξ + φ (g ξ) * deriv f ξ) η * t⁻¹) x :=
      hd_rhs_comp.congr_of_eventuallyEq hev_flux
    refine ⟨hdu.differentiableAt, hdv_t.differentiableAt, hdu_x.differentiableAt,
      hdv_x.differentiableAt, hd_flux.differentiableAt, ?_, ?_⟩
    · rw [hdu.deriv, ← heq1]
      dsimp only [η]
      field_simp [ht0]
      ring
    · rw [hdv_t.deriv, hd_flux.deriv, ← heq2]
      dsimp only [η]
      field_simp [ht0]

end SimilarityReduction

/-! ### 4. First-Order Reformulation and Exact Affine-Constant Seed Solution -/

section FirstOrderAndLinear

/-- Equivalence between the similarity ODE system `(f, g)` and the first-order system `(f, g, h)`
whenever `S` is open, `0 ∉ S`, `f ≠ 0` on `S`, and `h = f * deriv g` on `S`. -/
theorem isSimilarityOdeSolOn_iff_isFirstOrderSimSolOn_of_eq {f g h : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (h0 : (0 : ℝ) ∉ S) (hf : ∀ η ∈ S, f η ≠ 0)
    (hh : ∀ η ∈ S, h η = f η * deriv g η) :
    IsSimilarityOdeSolOn f g S ↔ IsFirstOrderSimSolOn f g h S := by
  rw [isSimilarityOdeSolOn_iff, isFirstOrderSimSolOn_iff]
  constructor
  · intro hSim η hη
    have hη0 : η ≠ 0 := fun h ↦ h0 (h ▸ hη)
    have hf0 : f η ≠ 0 := hf η hη
    obtain ⟨hf_diff, hg_diff, hfg_diff, heq1, heq2⟩ := hSim η hη
    have hev : h =ᶠ[𝓝 η] fun ξ ↦ f ξ * deriv g ξ :=
      (hS.eventually_mem hη).mono hh
    have hh_diff : DifferentiableAt ℝ h η :=
      hfg_diff.congr_of_eventuallyEq hev
    have hdh_eq : deriv h η = deriv (fun ξ ↦ f ξ * deriv g ξ) η :=
      hev.deriv_eq
    have hη_eq : h η = f η * deriv g η := hh η hη
    refine ⟨hf_diff, hg_diff, hh_diff, hf0, hη0, ?_, ?_, ?_⟩
    · rw [← heq1]
      field_simp [hη0]
      ring
    · rw [hη_eq]
      field_simp [hf0]
    · rw [hdh_eq, ← heq2, hη_eq]
      field_simp [hf0]
  · intro hFO η hη
    obtain ⟨hf_diff, hg_diff, hh_diff, hf0, hη0, hdf, hdg, hdh⟩ := hFO η hη
    have hev : (fun ξ ↦ f ξ * deriv g ξ) =ᶠ[𝓝 η] h :=
      (hS.eventually_mem hη).mono fun ξ hξ ↦ (hh ξ hξ).symm
    have hfg_diff : DifferentiableAt ℝ (fun ξ ↦ f ξ * deriv g ξ) η :=
      hh_diff.congr_of_eventuallyEq hev
    have hdh_eq : deriv (fun ξ ↦ f ξ * deriv g ξ) η = deriv h η :=
      hev.deriv_eq
    have hη_eq : h η = f η * deriv g η := hh η hη
    refine ⟨hf_diff, hg_diff, hfg_diff, ?_, ?_⟩
    · rw [hdf]
      field_simp [hη0]
      ring
    · rw [hdh_eq, hdh, hη_eq]
      field_simp [hf0]

/-- Equivalence between the similarity ODE system and the first-order `(f, g, f g')` system on any
open set `S` with `0 ∉ S` and `f ≠ 0` on `S`. -/
theorem isSimilarityOdeSolOn_iff_isFirstOrderSimSolOn {f g : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (h0 : (0 : ℝ) ∉ S) (hf : ∀ η ∈ S, f η ≠ 0) :
    IsSimilarityOdeSolOn f g S ↔ IsFirstOrderSimSolOn f g (fun η ↦ f η * deriv g η) S :=
  isSimilarityOdeSolOn_iff_isFirstOrderSimSolOn_of_eq hS h0 hf fun _ _ ↦ rfl

/-- The exact linear-constant family `f(η) = c + C₁ η`, `g(η) = c` solves the similarity ODE
system everywhere on `ℝ`. -/
theorem isSimilarityOdeSolOn_linear_const (c C₁ : ℝ) :
    IsSimilarityOdeSolOn (fun η ↦ c + C₁ * η) (fun _ ↦ c) Set.univ := by
  intro η _
  have hdf : HasDerivAt (fun ξ ↦ c + C₁ * ξ) C₁ η := by
    simpa only [mul_one] using ((hasDerivAt_id' η).const_mul C₁).const_add c
  have hdg : ∀ ξ, deriv (fun _ : ℝ ↦ c) ξ = 0 := fun ξ ↦ deriv_const ξ c
  have hflux_zero : (fun ξ ↦ (c + C₁ * ξ) * deriv (fun _ : ℝ ↦ c) ξ) = fun _ ↦ 0 := by
    ext ξ
    rw [hdg ξ, mul_zero]
  refine ⟨hdf.differentiableAt, differentiableAt_const c, ?_, ?_, ?_⟩
  · rw [hflux_zero]
    exact differentiableAt_const 0
  · rw [hdf.deriv]
    ring
  · rw [hdg η, hflux_zero, deriv_const]
    ring

/-- The affine-constant family `f(η) = c + C₁ η`, `g(η) = c` satisfies `IsSimilarityOdeSol`. -/
theorem isSimilarityOdeSol_linear_const (c C₁ : ℝ) :
    IsSimilarityOdeSol (fun η ↦ c + C₁ * η) (fun _ ↦ c) :=
  (isSimilarityOdeSolOn_linear_const c C₁).mono (Set.subset_univ _)

/-- The affine-constant family `f(η) = c + C₁ η`, `g(η) = c` satisfies
`IsFluxExtSimilarityOdeSolOn φ` on `Set.univ` for every flux coupling `φ : ℝ → ℝ`. -/
theorem isFluxExtSimilarityOdeSolOn_linear_const (φ : ℝ → ℝ) (c C₁ : ℝ) :
    IsFluxExtSimilarityOdeSolOn φ (fun η ↦ c + C₁ * η) (fun _ ↦ c) Set.univ := by
  intro η _
  have hdf : HasDerivAt (fun ξ ↦ c + C₁ * ξ) C₁ η := by
    simpa only [mul_one] using ((hasDerivAt_id' η).const_mul C₁).const_add c
  have hdg : ∀ ξ, deriv (fun _ : ℝ ↦ c) ξ = 0 := fun ξ ↦ deriv_const ξ c
  have hflux_const :
      (fun ξ ↦ (c + C₁ * ξ) * deriv (fun _ : ℝ ↦ c) ξ +
        φ c * deriv (fun ξ' ↦ c + C₁ * ξ') ξ) = fun _ ↦ φ c * C₁ := by
    ext ξ
    have hdfξ : HasDerivAt (fun ξ' ↦ c + C₁ * ξ') C₁ ξ := by
      simpa only [mul_one] using ((hasDerivAt_id' ξ).const_mul C₁).const_add c
    rw [hdg ξ, mul_zero, zero_add, hdfξ.deriv]
  refine ⟨hdf.differentiableAt, differentiableAt_const c, ?_, ?_, ?_⟩
  · rw [hflux_const]
    exact differentiableAt_const (φ c * C₁)
  · rw [hdf.deriv]
    ring
  · rw [hdg η, hflux_const, deriv_const]
    ring

end FirstOrderAndLinear

/-! ### 5. Power-Law Cross-Diffusion Traveling Wave and Sanity Witnesses -/

section PowerLawAndWitnesses

/-- For `0 < m < 1`, `U₀ > 0`, and `x₀ : ℝ`, the power-law traveling wave with speed
`c = ((1 - m) / m) U₀^m`, `u(x, t) = U₀ (x₀ + c t - x)^(1/m)`, and
`v(x, t) = ((1 - m) / m²) U₀^(m + 1) (x₀ + c t - x)^(1/m - 1)` is an exact positive classical
solution of the power-law cross-diffusion PDE behind the front `x < x₀ + c t`, and both `u` and
`v` vanish as `x → (x₀ + c t)⁻`. -/
theorem powerLawTravelingWave_solves_pde {m U₀ : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hU₀ : 0 < U₀)
    (x₀ : ℝ) :
    let c := (1 - m) / m * U₀ ^ m
    let u := fun x t ↦ U₀ * (x₀ + c * t - x) ^ m⁻¹
    let v := fun x t ↦ (1 - m) / m ^ 2 * U₀ ^ (m + 1) * (x₀ + c * t - x) ^ (m⁻¹ - 1)
    IsPowerLawCrossDiffusionSol m u v {p | p.1 < x₀ + c * p.2} ∧
      ∀ t : ℝ, Tendsto (fun x ↦ u x t) (𝓝[<] (x₀ + c * t)) (𝓝 0) ∧
        Tendsto (fun x ↦ v x t) (𝓝[<] (x₀ + c * t)) (𝓝 0) := by
  intro c u v
  have hm_ne : m ≠ 0 := hm₀.ne'
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm₁
  have hinv_pos : 0 < m⁻¹ := inv_pos.mpr hm₀
  have hinv_sub_pos : 0 < m⁻¹ - 1 := by
    rw [sub_pos]
    exact (one_lt_inv₀ hm₀).mpr hm₁
  refine ⟨fun x t hx ↦ ?_, fun t ↦ ?_⟩
  · have hξ : 0 < x₀ + c * t - x := sub_pos.mpr hx
    have hu_pos : 0 < u x t := mul_pos hU₀ (Real.rpow_pos_of_pos hξ _)
    have hd_t_arg : ∀ s : ℝ, HasDerivAt (fun r ↦ x₀ + c * r - x) c s := fun s ↦ by
      simpa only [mul_one] using (((hasDerivAt_id' s).const_mul c).const_add x₀).sub_const x
    have hdu : HasDerivAt (fun s ↦ u x s)
        (U₀ * (c * m⁻¹ * (x₀ + c * t - x) ^ (m⁻¹ - 1))) t :=
      ((hd_t_arg t).rpow_const (Or.inl hξ.ne')).const_mul U₀
    have hdu_eq : deriv (fun s ↦ u x s) t = v x t := by
      rw [hdu.deriv]
      have hU : U₀ * U₀ ^ m = U₀ ^ (m + 1) := by
        calc
          U₀ * U₀ ^ m = U₀ ^ (1 : ℝ) * U₀ ^ m := by rw [Real.rpow_one]
          _ = U₀ ^ (1 + m) := (Real.rpow_add hU₀ _ _).symm
          _ = U₀ ^ (m + 1) := by rw [add_comm]
      dsimp only [v, c]
      calc
        U₀ * ((1 - m) / m * U₀ ^ m * m⁻¹ * (x₀ + ((1 - m) / m * U₀ ^ m) * t - x) ^ (m⁻¹ - 1)) =
            (1 - m) / m ^ 2 * (U₀ * U₀ ^ m) *
              (x₀ + ((1 - m) / m * U₀ ^ m) * t - x) ^ (m⁻¹ - 1) := by
          field_simp [hm_ne]
        _ = (1 - m) / m ^ 2 * U₀ ^ (m + 1) *
              (x₀ + ((1 - m) / m * U₀ ^ m) * t - x) ^ (m⁻¹ - 1) := by
          rw [hU]
    have hdv_t : HasDerivAt (fun s ↦ v x s)
        ((1 - m) / m ^ 2 * U₀ ^ (m + 1) *
          (c * (m⁻¹ - 1) * (x₀ + c * t - x) ^ (m⁻¹ - 1 - 1))) t :=
      ((hd_t_arg t).rpow_const (Or.inl hξ.ne')).const_mul _
    have hd_x_arg : ∀ y : ℝ, HasDerivAt (fun z ↦ x₀ + c * t - z) (-1) y := fun y ↦
      (hasDerivAt_id' y).const_sub (x₀ + c * t)
    have hdv_x_all : ∀ y < x₀ + c * t,
        HasDerivAt (fun z ↦ v z t)
          ((1 - m) / m ^ 2 * U₀ ^ (m + 1) *
            ((-1) * (m⁻¹ - 1) * (x₀ + c * t - y) ^ (m⁻¹ - 1 - 1))) y := by
      intro y hy
      have hξy : 0 < x₀ + c * t - y := sub_pos.mpr hy
      exact ((hd_x_arg y).rpow_const (Or.inl hξy.ne')).const_mul _
    have hdv_x : DifferentiableAt ℝ (fun y ↦ v y t) x :=
      (hdv_x_all x hx).differentiableAt
    have hev_flux : (fun y ↦ u y t ^ m * deriv (fun z ↦ v z t) y) =ᶠ[𝓝 x]
        fun y ↦ (-((1 - m) ^ 2 / m ^ 3 * (U₀ ^ m * U₀ ^ (m + 1)))) *
          (x₀ + c * t - y) ^ (m⁻¹ - 1) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      have hξy : 0 < x₀ + c * t - y := sub_pos.mpr hy
      rw [(hdv_x_all y hy).deriv]
      have hum : u y t ^ m = U₀ ^ m * (x₀ + c * t - y) := by
        dsimp only [u]
        rw [Real.mul_rpow hU₀.le (Real.rpow_nonneg hξy.le _),
          ← Real.rpow_mul hξy.le, inv_mul_cancel₀ hm_ne, Real.rpow_one]
      have hpow_merge : (x₀ + c * t - y) * (x₀ + c * t - y) ^ (m⁻¹ - 1 - 1) =
          (x₀ + c * t - y) ^ (m⁻¹ - 1) := by
        calc
          (x₀ + c * t - y) * (x₀ + c * t - y) ^ (m⁻¹ - 1 - 1) =
              (x₀ + c * t - y) ^ (1 : ℝ) * (x₀ + c * t - y) ^ (m⁻¹ - 1 - 1) := by
            rw [Real.rpow_one]
          _ = (x₀ + c * t - y) ^ (1 + (m⁻¹ - 1 - 1)) := (Real.rpow_add hξy _ _).symm
          _ = (x₀ + c * t - y) ^ (m⁻¹ - 1) := by ring_nf
      rw [hum]
      have hm1 : m⁻¹ - 1 = (1 - m) / m := by
        field_simp [hm_ne]
      calc
        U₀ ^ m * (x₀ + c * t - y) *
            ((1 - m) / m ^ 2 * U₀ ^ (m + 1) *
              ((-1) * (m⁻¹ - 1) * (x₀ + c * t - y) ^ (m⁻¹ - 1 - 1))) =
            (-((1 - m) / m ^ 2 * (m⁻¹ - 1) * (U₀ ^ m * U₀ ^ (m + 1)))) *
              ((x₀ + c * t - y) * (x₀ + c * t - y) ^ (m⁻¹ - 1 - 1)) := by
          ring
        _ = (-((1 - m) ^ 2 / m ^ 3 * (U₀ ^ m * U₀ ^ (m + 1)))) *
              (x₀ + c * t - y) ^ (m⁻¹ - 1) := by
          rw [hpow_merge, hm1]
          ring
    have hd_flux : HasDerivAt (fun y ↦ u y t ^ m * deriv (fun z ↦ v z t) y)
        ((-((1 - m) ^ 2 / m ^ 3 * (U₀ ^ m * U₀ ^ (m + 1)))) *
          ((-1) * (m⁻¹ - 1) * (x₀ + c * t - x) ^ (m⁻¹ - 1 - 1))) x :=
      (((hd_x_arg x).rpow_const (Or.inl hξ.ne')).const_mul _).congr_of_eventuallyEq hev_flux
    refine ⟨hu_pos, hdu.differentiableAt, hdv_t.differentiableAt, hdv_x,
      hd_flux.differentiableAt, hdu_eq, ?_⟩
    rw [hdv_t.deriv, hd_flux.deriv]
    dsimp only [c]
    have hm1 : m⁻¹ - 1 = (1 - m) / m := by
      field_simp [hm_ne]
    rw [hm1]
    ring
  · have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] (x₀ + c * t)) (𝓝 (x₀ + c * t)) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    have harg : Tendsto (fun x ↦ x₀ + c * t - x) (𝓝[<] (x₀ + c * t)) (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := x₀ + c * t)).sub hid
    refine ⟨?_, ?_⟩
    · simpa only [mul_zero] using
        tendsto_const_nhds.mul (harg.rpow_const_nhds_zero hinv_pos)
    · simpa only [mul_zero] using
        tendsto_const_nhds.mul (harg.rpow_const_nhds_zero hinv_sub_pos)

/-- Constant positive functions solve the porous medium equation on `Set.univ` (non-vacuity). -/
theorem isPorousMediumEqSol_const (m : ℝ) {c : ℝ} (hc : 0 < c) :
    IsPorousMediumEqSol m (fun _ _ ↦ c) Set.univ := by
  intro x t _
  have hdz : ∀ y, deriv (fun _ : ℝ ↦ c) y = 0 := fun y ↦ deriv_const y c
  have hflux : (fun y ↦ (c : ℝ) ^ m * deriv (fun _ : ℝ ↦ c) y) = fun _ ↦ 0 := by
    ext y
    rw [hdz y, mul_zero]
  refine ⟨hc, differentiableAt_const c, differentiableAt_const c, ?_, ?_⟩
  · rw [hflux]
    exact differentiableAt_const 0
  · rw [deriv_const, hflux, deriv_const]

/-- Equilibrium witness `(uTilde = 1, v = 0)` for the cross-diffusion-reaction system when
`F 1 = 0` and `G 1 0 = 0` (non-vacuity). -/
theorem isCrossDiffusionReactionSol_equilibrium {F : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hF : F 1 = 0) (hG : G 1 0 = 0) :
    IsCrossDiffusionReactionSol F G (fun _ _ ↦ 1) (fun _ _ ↦ 0) Set.univ := by
  intro x t _
  have hdz : ∀ y, deriv (fun _ : ℝ ↦ (0 : ℝ)) y = 0 := fun y ↦ deriv_const y 0
  have hflux : (fun y ↦ (1 - (1 : ℝ)) * deriv (fun _ : ℝ ↦ (0 : ℝ)) y) = fun _ ↦ 0 := by
    ext y
    rw [hdz y, mul_zero]
  refine ⟨differentiableAt_const 1, differentiableAt_const 0, differentiableAt_const 0, ?_, ?_, ?_⟩
  · rw [hflux]
    exact differentiableAt_const 0
  · rw [deriv_const, mul_zero, neg_zero, zero_add, hF]
  · rw [deriv_const, hflux, deriv_const, zero_add, hG]

/-- Affine-constant global witness `u(x, t) = c t + C₁ (x - x₀)`, `v(x, t) = c` for the
idealized cross-diffusion PDE on `Set.univ`. -/
theorem isIdealizedCrossDiffusionSol_linear_const (c C₁ x₀ : ℝ) :
    IsIdealizedCrossDiffusionSol (fun x t ↦ c * t + C₁ * (x - x₀)) (fun _ _ ↦ c) Set.univ := by
  intro x t _
  have hdu : HasDerivAt (fun s ↦ c * s + C₁ * (x - x₀)) c t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul c).add_const (C₁ * (x - x₀))
  have hdz : ∀ y, deriv (fun _ : ℝ ↦ c) y = 0 := fun y ↦ deriv_const y c
  have hflux :
      (fun y ↦ (c * t + C₁ * (y - x₀)) * deriv (fun _ : ℝ ↦ c) y) = fun _ ↦ 0 := by
    ext y
    rw [hdz y, mul_zero]
  refine ⟨hdu.differentiableAt, differentiableAt_const c, differentiableAt_const c, ?_,
    hdu.deriv, ?_⟩
  · rw [hflux]
    exact differentiableAt_const 0
  · rw [deriv_const, hflux, deriv_const]

/-- Affine-constant global witness `u(x, t) = c t + C₁ (x - x₀)`, `v(x, t) = c` for the
cross-diffusion flux extension `IsCrossDiffusionFluxExtSol φ` on `Set.univ`,
for every coupling function `φ : ℝ → ℝ`. -/
theorem isCrossDiffusionFluxExtSol_linear_const (φ : ℝ → ℝ) (c C₁ x₀ : ℝ) :
    IsCrossDiffusionFluxExtSol φ (fun x t ↦ c * t + C₁ * (x - x₀)) (fun _ _ ↦ c) Set.univ := by
  intro x t _
  have hdu_t : HasDerivAt (fun s ↦ c * s + C₁ * (x - x₀)) c t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul c).add_const (C₁ * (x - x₀))
  have hdu_x : ∀ y, HasDerivAt (fun z ↦ c * t + C₁ * (z - x₀)) C₁ y := fun y ↦ by
    simpa only [mul_one] using
      (((hasDerivAt_id' y).sub_const x₀).const_mul C₁).const_add (c * t)
  have hdz : ∀ y, deriv (fun _ : ℝ ↦ c) y = 0 := fun y ↦ deriv_const y c
  have hflux_const :
      (fun y ↦ (c * t + C₁ * (y - x₀)) * deriv (fun _ : ℝ ↦ c) y +
        φ c * deriv (fun z ↦ c * t + C₁ * (z - x₀)) y) = fun _ ↦ φ c * C₁ := by
    ext y
    rw [hdz y, mul_zero, zero_add, (hdu_x y).deriv]
  refine ⟨hdu_t.differentiableAt, differentiableAt_const c, (hdu_x x).differentiableAt,
    differentiableAt_const c, ?_, hdu_t.deriv, ?_⟩
  · rw [hflux_const]
    exact differentiableAt_const (φ c * C₁)
  · rw [deriv_const, hflux_const, deriv_const]

/-- Concrete rational profile witnessing `HasSimilarityFarField` for any target height `ε : ℝ`. -/
theorem hasSimilarityFarField_rational (ε : ℝ) :
    HasSimilarityFarField
      (fun η ↦ (1 + ε) / 2 + (ε - 1) / 2 * (η / (1 + |η|)))
      (fun η ↦ (1 + ε) / 2 + (ε - 1) / 2 * (η / (1 + |η|))) ε := by
  have h_top_step : Tendsto (fun η : ℝ ↦ η / (1 + |η|)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun η : ℝ ↦ (1 + η)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id).inv_tendsto_atTop
    have hlim : Tendsto (fun η : ℝ ↦ 1 - (1 + η)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with η hη
    have hη0 : 0 < η := lt_of_lt_of_le zero_lt_one hη
    rw [abs_of_pos hη0]
    field_simp [(by linarith : 1 + η ≠ 0)]
    ring
  have h_bot_step : Tendsto (fun η : ℝ ↦ η / (1 + |η|)) atBot (𝓝 (-1)) := by
    have hneg : Tendsto (fun η : ℝ ↦ 1 - η) atBot atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_left atBot (1 : ℝ) tendsto_neg_atBot_atTop
    have hinv : Tendsto (fun η : ℝ ↦ (1 - η)⁻¹) atBot (𝓝 0) :=
      hneg.inv_tendsto_atTop
    have hlim : Tendsto (fun η : ℝ ↦ -(1 - (1 - η)⁻¹)) atBot (𝓝 (-(1 - 0))) :=
      (tendsto_const_nhds.sub hinv).neg
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with η hη
    have hη0 : η < 0 := lt_of_le_of_lt hη (by norm_num)
    rw [abs_of_neg hη0, ← sub_eq_add_neg]
    field_simp [(by linarith : 1 - η ≠ 0)]
    ring
  have h_top : Tendsto (fun η ↦ (1 + ε) / 2 + (ε - 1) / 2 * (η / (1 + |η|))) atTop (𝓝 ε) := by
    have h1 : Tendsto (fun η ↦ (1 + ε) / 2 + (ε - 1) / 2 * (η / (1 + |η|))) atTop
        (𝓝 ((1 + ε) / 2 + (ε - 1) / 2 * 1)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul h_top_step)
    simpa only [mul_one, show (1 + ε) / 2 + (ε - 1) / 2 = ε by ring] using h1
  have h_bot : Tendsto (fun η ↦ (1 + ε) / 2 + (ε - 1) / 2 * (η / (1 + |η|))) atBot (𝓝 1) := by
    have h1 : Tendsto (fun η ↦ (1 + ε) / 2 + (ε - 1) / 2 * (η / (1 + |η|))) atBot
        (𝓝 ((1 + ε) / 2 + (ε - 1) / 2 * (-1))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul h_bot_step)
    simpa only [show (1 + ε) / 2 + (ε - 1) / 2 * (-1) = 1 by ring] using h1
  exact ⟨h_bot, h_bot, h_top, h_top⟩

/-- Concrete self-similar witness for `HasStepInitialCondition` for any `x₀` and `ε`. -/
theorem hasStepInitialCondition_rational (x₀ ε : ℝ) :
    HasStepInitialCondition x₀ ε
      (fun x t ↦ t * ((1 + ε) / 2 + (ε - 1) / 2 * (((x - x₀) / t) / (1 + |(x - x₀) / t|))))
      (fun x t ↦ (1 + ε) / 2 + (ε - 1) / 2 * (((x - x₀) / t) / (1 + |(x - x₀) / t|))) :=
  hasStepInitialCondition_of_hasSimilarityFarField x₀ (hasSimilarityFarField_rational ε)

/-- Nonzero constant witness for the first-order similarity ODE system away from `0`. -/
theorem isFirstOrderSimSolOn_const {c : ℝ} (hc : c ≠ 0) :
    IsFirstOrderSimSolOn (fun _ ↦ c) (fun _ ↦ c) (fun _ ↦ 0) ({0}ᶜ) := by
  have hSim : IsSimilarityOdeSolOn (fun _ ↦ c) (fun _ ↦ c) ({0}ᶜ) := by
    simpa only [zero_mul, add_zero] using (isSimilarityOdeSolOn_linear_const c 0).mono
      (Set.subset_univ _)
  have hFO := (isSimilarityOdeSolOn_iff_isFirstOrderSimSolOn isOpen_compl_singleton
    (by simp) (fun _ _ ↦ hc)).mp hSim
  simpa only [deriv_const, mul_zero] using hFO

/-- Sharpness witness for `0 ∉ S` in `isIdealizedCrossDiffusionSol_similarity_iff`:
`u(x, t) = t |(x - x₀)/t|`, `v(x, t) = 0` solves the PDE on `{0 < t}`, yet `f(η) = |η|` fails
differentiability at `η = 0`. -/
theorem isIdealizedCrossDiffusionSol_abs_and_not_ode (x₀ : ℝ) :
    IsIdealizedCrossDiffusionSol (fun x t ↦ t * |(x - x₀) / t|) (fun _ _ ↦ 0) {p | 0 < p.2} ∧
      ¬ IsSimilarityOdeSolOn (fun η ↦ |η|) (fun _ ↦ 0) Set.univ := by
  refine ⟨fun x t ht ↦ ?_, fun h ↦ not_differentiableAt_abs_zero (h 0 (Set.mem_univ 0)).1⟩
  have hev : (fun s ↦ s * |(x - x₀) / s|) =ᶠ[𝓝 t] fun _ ↦ |x - x₀| := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs0 : 0 < s := hs
    rw [abs_div, abs_of_pos hs0, mul_div_cancel₀ _ hs0.ne']
  have hdu : HasDerivAt (fun s ↦ s * |(x - x₀) / s|) 0 t :=
    (hasDerivAt_const t |x - x₀|).congr_of_eventuallyEq hev
  have hdz : ∀ y, deriv (fun _ : ℝ ↦ (0 : ℝ)) y = 0 := fun y ↦ deriv_const y 0
  have hflux : (fun y ↦ (t * |(y - x₀) / t|) * deriv (fun _ : ℝ ↦ (0 : ℝ)) y) = fun _ ↦ 0 := by
    ext y
    rw [hdz y, mul_zero]
  refine ⟨hdu.differentiableAt, differentiableAt_const 0, differentiableAt_const 0, ?_,
    hdu.deriv, ?_⟩
  · rw [hflux]
    exact differentiableAt_const 0
  · rw [deriv_const, hflux, deriv_const]

end PowerLawAndWitnesses

end Papers.arxiv_2606_15228
