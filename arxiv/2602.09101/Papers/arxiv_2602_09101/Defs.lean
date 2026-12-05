module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Heredia, "From Adam to Adam-Like
   Lagrangians: Second-Order Nonlocal Dynamics", arXiv:2602.09101 (v1),
   https://arxiv.org/abs/2602.09101. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.IsotropicAdamState.Basic
public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Core Definitions for Second-Order Nonlocal Adam Dynamics

Paper-specific perturbation scales, inertial integro-differential equations, and Lyapunov
functionals for `arXiv:2602.09101v1` (*From Adam to Adam-Like Lagrangians: Second-Order Nonlocal
Dynamics* by Carlos Heredia), building on the reusable isotropic Adam, damped memory kernel,
causal moment convolution, and adaptive drift foundations in
`PaperLib.Optimization.FirstOrder.IsotropicAdamState.Basic` and `Optimization.sublevelSet` in
`PaperLib.Optimization.FirstOrder.Zoutendijk`.

## Main declarations

- **Reused from `PaperLib.Optimization.FirstOrder.IsotropicAdamState.Basic`**:
  `Optimization.IsotropicAdamState`, `Optimization.isotropicFirstMomentHat`,
  `Optimization.isotropicSecondMomentHat`, `Optimization.isotropicAdamStep`,
  `Optimization.isotropicAdamRollout`, `Optimization.overdampedKappa`,
  `Optimization.underdampedRho`, `Optimization.underdampedDecayFactor`, `Optimization.adamKernel`,
  `Optimization.adamKernelPos`, `Optimization.adamKernelNeg`, `Optimization.adamKernelPosInt`,
  `Optimization.adamKernelNegInt`, `Optimization.momentRate`, `Optimization.firstOrderKernel`,
  `Optimization.secondOrderKernel`, `Optimization.adamMoment1`, `Optimization.adamMoment2`,
  `Optimization.firstOrderMoment1`, `Optimization.firstOrderMoment2`, `Optimization.adamEta`,
  `Optimization.adamEps`, `Optimization.adamNormalizedForce`,
  `Optimization.firstOrderNormalizedForce`, `Optimization.effectiveStep`, and
  `Optimization.firstOrderDrift`.
- **Perturbation scale & inertial dynamics**: `adamRho`, `SolvesInertialAdamOn`,
  `SolvesShiftedInertialAdamOn`.
- **Objective residual & Lyapunov functional**: `objectiveGap`, `adamLyapunov` (with sublevel sets
  represented via `Optimization.sublevelSet`).

## Source correspondence

Read against `iclr_conference.tex` (`arXiv:2602.09101v1`), under
standard Lean axioms:
- Algorithm 1 (`\label{alg:Adam}`, lines 159–180): `Optimization.IsotropicAdamState`,
  `Optimization.isotropicAdamStep`, `Optimization.isotropicAdamRollout`, alongside coordinatewise
  `Optimization.adamStep`.
- Proposition 1 (`\label{prop:Adam2}`, lines 184–220):
  `Optimization.overdampedKappa`, `Optimization.underdampedRho`, `Optimization.adamKernel`,
  `Optimization.adamEta`, `Optimization.adamEps`, `Optimization.adamMoment1`,
  `Optimization.adamMoment2`, `Optimization.adamNormalizedForce`, `SolvesInertialAdamOn`,
  `SolvesShiftedInertialAdamOn`.
- Lemma 1 (`\label{lemma:vp}`, lines 329–360): `Optimization.underdampedDecayFactor`,
  `Optimization.adamKernelPos`, `Optimization.adamKernelNeg`, `Optimization.adamKernelPosInt`,
  `Optimization.adamKernelNegInt`.
- Proposition 2 (`\label{prop:alpha-recovery}`, lines 410–463): `Optimization.momentRate`,
  `Optimization.firstOrderKernel`, `Optimization.secondOrderKernel`,
  `Optimization.firstOrderMoment1`, `Optimization.firstOrderMoment2`,
  `Optimization.firstOrderNormalizedForce`, `adamRho`.
- Section 3 (`\label{sec:stability}`, lines 650–690):
  `Optimization.sublevelSet`, `objectiveGap`, `Optimization.effectiveStep`,
  `Optimization.firstOrderDrift`, `adamLyapunov`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09101

open Optimization

/-! ### 1. Perturbation Scale and Second-Order Inertial Adam Flow -/

/-- Perturbation parameter `ρ = max(α, max((α / (1 - β₁))^2, α / (1 - β₂)))` governing the
`α`-refinement error between second-order and first-order nonlocal Adam dynamics. -/
def adamRho (cfg : AdamParams) : ℝ :=
  max cfg.lr (max ((cfg.lr / (1 - cfg.beta1)) ^ 2) (cfg.lr / (1 - cfg.beta2)))

/-- Unfolding equation for `adamRho`. -/
theorem adamRho_def (cfg : AdamParams) :
    adamRho cfg =
      max cfg.lr (max ((cfg.lr / (1 - cfg.beta1)) ^ 2) (cfg.lr / (1 - cfg.beta2))) := rfl

/-- Step size `α` is bounded above by `adamRho`. -/
theorem lr_le_adamRho (cfg : AdamParams) : cfg.lr ≤ adamRho cfg :=
  le_max_left _ _

/-- Quadratic first-moment scale `(α / (1 - β₁))^2` is bounded above by `adamRho`. -/
theorem beta1_term_le_adamRho (cfg : AdamParams) :
    (cfg.lr / (1 - cfg.beta1)) ^ 2 ≤ adamRho cfg :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- Second-moment scale `α / (1 - β₂)` is bounded above by `adamRho`. -/
theorem beta2_term_le_adamRho (cfg : AdamParams) :
    cfg.lr / (1 - cfg.beta2) ≤ adamRho cfg :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Strict positivity of `adamRho` for admissible hyperparameters. -/
theorem adamRho_pos {cfg : AdamParams} (h : cfg.IsAdmissible) : 0 < adamRho cfg :=
  h.lr_pos.trans_le (lr_le_adamRho cfg)

/-- A trajectory `θ : ℝ → EuclideanSpace ℝ (Fin d)` solves the second-order inertial nonlocal Adam
integro-differential equation `(α / 2) θ̈(t) + θ̇(t) = -η(t + α) T(θ, t + α)` on a time set `I`. -/
def SolvesInertialAdamOn {d : ℕ} (cfg : AdamParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    (cfg.lr / 2) • deriv (deriv θ) t + deriv θ t =
      -(adamEta cfg (t + cfg.lr) • adamNormalizedForce cfg f θ (t + cfg.lr))

/-- Unfolding equivalence for `SolvesInertialAdamOn`. -/
@[simp, grind =]
theorem solvesInertialAdamOn_iff {d : ℕ} {cfg : AdamParams} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)} {I : Set ℝ} :
    SolvesInertialAdamOn cfg f θ I ↔
      ∀ t ∈ I,
        (cfg.lr / 2) • deriv (deriv θ) t + deriv θ t =
          -(adamEta cfg (t + cfg.lr) • adamNormalizedForce cfg f θ (t + cfg.lr)) := Iff.rfl

/-- Shifted-time form `(α / 2) θ̈(s - α) + θ̇(s - α) = -η(s) T(θ, s)` on `J` (`s = t + α`). -/
def SolvesShiftedInertialAdamOn {d : ℕ} (cfg : AdamParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) (J : Set ℝ) : Prop :=
  ∀ s ∈ J,
    (cfg.lr / 2) • deriv (deriv θ) (s - cfg.lr) + deriv θ (s - cfg.lr) =
      -(adamEta cfg s • adamNormalizedForce cfg f θ s)

/-- Unfolding equivalence for `SolvesShiftedInertialAdamOn`. -/
@[simp, grind =]
theorem solvesShiftedInertialAdamOn_iff {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)} {J : Set ℝ} :
    SolvesShiftedInertialAdamOn cfg f θ J ↔
      ∀ s ∈ J,
        (cfg.lr / 2) • deriv (deriv θ) (s - cfg.lr) + deriv θ (s - cfg.lr) =
          -(adamEta cfg s • adamNormalizedForce cfg f θ s) := Iff.rfl

/-! ### 2. Objective Residual and Lyapunov Functional -/

/-- Objective residual `Φ(t) = f(θ(t)) - f_⋆` along a trajectory `θ` relative to reference level
`fStar`. -/
def objectiveGap {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  f (θ t) - fStar

/-- Unfolding equation for `objectiveGap`. -/
theorem objectiveGap_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    objectiveGap f fStar θ t = f (θ t) - fStar := rfl

/-- Belotto–Gazeau / Heredia Lyapunov functional
`V(t) = Φ(t) + (μ(t) / (2 * λ₁)) * ‖M₁(t)‖^2` associated with the nonlocal Adam flow. -/
def adamLyapunov {d : ℕ} (cfg : AdamParams) (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  objectiveGap f fStar θ t +
    (effectiveStep cfg f θ t / (2 * momentRate cfg.lr cfg.beta1)) *
      ‖firstOrderMoment1 cfg f θ t‖ ^ 2

/-- Unfolding equation for `adamLyapunov`. -/
theorem adamLyapunov_def {d : ℕ} (cfg : AdamParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar : ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    adamLyapunov cfg f fStar θ t =
      objectiveGap f fStar θ t +
        (effectiveStep cfg f θ t / (2 * momentRate cfg.lr cfg.beta1)) *
          ‖firstOrderMoment1 cfg f θ t‖ ^ 2 := rfl

end Papers.arxiv_2602_09101
