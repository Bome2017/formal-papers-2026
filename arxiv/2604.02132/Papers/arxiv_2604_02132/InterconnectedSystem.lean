module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
   Giuseppe Notarstefano, "Safe Control of Feedback-Interconnected Systems via Singular
   Perturbations", arXiv:2604.02132, https://arxiv.org/abs/2604.02132. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02132.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Two-Timescale Interconnected Framework, Standing Assumptions, and Composite Barrier

Two-timescale singular-perturbation problem setup, standing assumptions, boundary-layer exponential
stability, and composite Control Barrier Function (CBF) geometry (`arXiv:2604.02132`, Sections III
and V):

1. **Interconnected dynamics and standing assumptions**:
   `interconnectedSafeSet`, `IsLipschitzInterconnected`, `IsFastEquilibriumMap`,
   `reducedDynamics`, `IsReducedOrderRobustCBF`, and boundary regularity deduced from `η > 0`.
2. **Boundary-layer system and quadratic Lyapunov stability**:
   `boundaryLayerDynamics`, stretched-time derivative and global ODE equivalence
   (`hasDerivWithinAt_stretched_boundaryLayer_iff`,
   `isGlobalForwardODESol_stretched_boundaryLayer_iff`),
   `IsBoundaryLayerLyapunov`, and uniform exponential decay
   (`IsBoundaryLayerLyapunov.boundaryLayer_uniform_exp_decay`).
3. **Composite barrier function and closed-loop interconnected field (`\eqref{eq:V}`)**:
   `compositeBarrier`, `compositeSafeSet`, compactness (`isCompact_compositeSafeSet`),
   `closedLoopInterconnectedField`, `IsClosedLoopInterconnectedSol`, and equivalence with
   singularly perturbed derivative form (`isClosedLoopInterconnectedSol_iff_smul_deriv`).

## Main declarations

* `Papers.arxiv_2604_02132.interconnectedSafeSet`,
  `Papers.arxiv_2604_02132.IsLipschitzInterconnected`,
  `Papers.arxiv_2604_02132.IsFastEquilibriumMap`,
  `Papers.arxiv_2604_02132.reducedDynamics`,
  `Papers.arxiv_2604_02132.IsReducedOrderRobustCBF`
* `Papers.arxiv_2604_02132.boundaryLayerDynamics`,
  `Papers.arxiv_2604_02132.isGlobalForwardODESol_stretched_boundaryLayer_iff`,
  `Papers.arxiv_2604_02132.IsBoundaryLayerLyapunov`,
  `Papers.arxiv_2604_02132.IsBoundaryLayerLyapunov.boundaryLayer_uniform_exp_decay`
* `Papers.arxiv_2604_02132.compositeBarrier`,
  `Papers.arxiv_2604_02132.compositeSafeSet`,
  `Papers.arxiv_2604_02132.isCompact_compositeSafeSet`,
  `Papers.arxiv_2604_02132.closedLoopInterconnectedField`,
  `Papers.arxiv_2604_02132.IsClosedLoopInterconnectedSol`,
  `Papers.arxiv_2604_02132.isGlobalForwardODESol_closedLoopInterconnectedField_iff`,
  `Papers.arxiv_2604_02132.isClosedLoopInterconnectedSol_iff_smul_deriv`

## Source correspondence

- Source file: `1st_sbm_cdc_cbf_timescale_.tex` (`arXiv:2604.02132`).
- Section III, `\eqref{eq:interconnected_system_generic}`,
  `\eqref{eq:safesetint}`, `\eqref{eq:reduced}`, `\label{ass:cbf}`
  (lines 925–1041): `interconnectedSafeSet`, `IsLipschitzInterconnected`,
  `IsFastEquilibriumMap`, `reducedDynamics`, and `IsReducedOrderRobustCBF`.
- Section III-B, `\eqref{eq:bl}`, `\eqref{eq:dbl_def}`, `\label{ass:bl}` (lines 1085–1170):
  `boundaryLayerDynamics`, `hasDerivWithinAt_stretched_boundaryLayer_iff`,
  `isGlobalForwardODESol_stretched_boundaryLayer_iff`, `IsBoundaryLayerLyapunov`, and
  `IsBoundaryLayerLyapunov.boundaryLayer_uniform_exp_decay`.
- Section V, `\eqref{eq:V}`, `\label{th:SP}` closed-loop setup (lines 1421–1448, 1542–1560):
  `compositeBarrier`, `compositeSafeSet`, `isCompact_compositeSafeSet`,
  `closedLoopInterconnectedField`, and `IsClosedLoopInterconnectedSol`.

## Formalization Notes

- Formalization note on `\label{ass:bl}` (lines 1142–1170): equations `\eqref{eq:U_minus_generic}`
  and `\eqref{eq:lipshcitz_hessian_u}` evaluate $\nabla U(\tilde{z})$; `IsBoundaryLayerLyapunov`
  records `Differentiable ℝ U` explicitly and derives `Continuous U` via
  `IsBoundaryLayerLyapunov.continuous`.
-/

@[expose] public section

namespace Papers.arxiv_2604_02132

open Filter Function InnerProductSpace Metric ODE Set
open scoped NNReal RealInnerProductSpace Topology

/-! ## 1. Standing Assumptions and Composite Barrier Definitions -/

section InterconnectedDefs

variable {n p m : ℕ}

/-- Overall interconnected safe set `{(x, z) | x ∈ Sx}` lifting a slow-subsystem safe set `Sx`. -/
def interconnectedSafeSet (Sx : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) := {xz | xz.1 ∈ Sx}

theorem interconnectedSafeSet_def (Sx : Set (EuclideanSpace ℝ (Fin n))) :
    interconnectedSafeSet (p := p) Sx = {xz | xz.1 ∈ Sx} := rfl

@[simp, grind =] theorem mem_interconnectedSafeSet_iff {Sx : Set (EuclideanSpace ℝ (Fin n))}
    {xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)} :
    xz ∈ interconnectedSafeSet Sx ↔ xz.1 ∈ Sx := Iff.rfl

/-- `interconnectedSafeSet Sx` coincides with `Sx ×ˢ univ`. -/
theorem interconnectedSafeSet_eq_prod_univ (Sx : Set (EuclideanSpace ℝ (Fin n))) :
    interconnectedSafeSet (p := p) Sx = Sx ×ˢ univ := by ext xz; simp

/-- Global Euclidean Lipschitz hypothesis for the slow dynamics `f` and fast dynamics `g` with
positive Lipschitz constants `Lf, Lg > 0`. -/
def IsLipschitzInterconnected
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p)) (Lf Lg : ℝ) : Prop :=
  0 < Lf ∧ 0 < Lg ∧
    (∀ x₁ z₁ u₁ x₂ z₂ u₂, ‖f x₁ z₁ u₁ - f x₂ z₂ u₂‖ ≤
      Lf * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2)) ∧
    ∀ z₁ x₁ u₁ z₂ x₂ u₂, ‖g z₁ x₁ u₁ - g z₂ x₂ u₂‖ ≤
      Lg * Real.sqrt (‖z₁ - z₂‖ ^ 2 + ‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2)

/-- Parametrized fast-subsystem equilibrium map hypothesis: `(x, u) ↦ zeq x u` is $C^1$ at every
`(x, u) ∈ Sx × Uset` and satisfies `g (zeq x u) x u = 0` on `Sx × Uset`. -/
def IsFastEquilibriumMap
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p))
    (Sx : Set (EuclideanSpace ℝ (Fin n))) (Uset : Set (EuclideanSpace ℝ (Fin m)))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ x ∈ Sx, ∀ u ∈ Uset, ContDiffAt ℝ 1 (Function.uncurry zeq) (x, u)) ∧
    ∀ x ∈ Sx, ∀ u ∈ Uset, g (zeq x u) x u = 0

/-- Reduced-order slow dynamics `f x (zeq x u) u` on the equilibrium manifold `z = zeq x u`. -/
def reducedDynamics
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  f x (zeq x u) u

/-- Reduced-order robustly safe CBF hypothesis with compact safe set `zeroSuperlevelSet h ⊆ Sx`,
`Lπ`-Lipschitz differentiable policy `π` on `zeroSuperlevelSet h`, `Lα`-Lipschitz
class-$\mathcal{K}_\infty$ comparison function `α`, and strict safety margin `η > 0`. -/
def IsReducedOrderRobustCBF
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (Sx : Set (EuclideanSpace ℝ (Fin n))) (Uset : Set (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (α : ℝ → ℝ) (Lπ Lα η : ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ IsCompact (zeroSuperlevelSet h) ∧ zeroSuperlevelSet h ⊆ Sx ∧ 0 ≤ Lπ ∧
    MapsTo π (zeroSuperlevelSet h) Uset ∧
    (∀ x ∈ zeroSuperlevelSet h, ∀ y ∈ zeroSuperlevelSet h, ‖π x - π y‖ ≤ Lπ * ‖x - y‖) ∧
    DifferentiableOn ℝ π (zeroSuperlevelSet h) ∧ 0 ≤ Lα ∧ IsClassKInf α ∧
    (∀ r₁ ∈ Ici (0 : ℝ), ∀ r₂ ∈ Ici (0 : ℝ), |α r₁ - α r₂| ≤ Lα * |r₁ - r₂|) ∧
    0 < η ∧ ∀ x ∈ zeroSuperlevelSet h,
      -α (h x) + η ≤ ⟪gradient h x, reducedDynamics f zeq x (π x)⟫_ℝ

/-- Boundary-layer vector field `g (ztilde + zeq x u) x u` in fast error coordinates. -/
def boundaryLayerDynamics
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (ztilde : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin p) :=
  g (ztilde + zeq x u) x u

/-- Quadratic Lyapunov hypothesis for the boundary-layer system, uniform over `(xbar, ubar)`. -/
def IsBoundaryLayerLyapunov
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (Sx : Set (EuclideanSpace ℝ (Fin n))) (Uset : Set (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → ℝ) (b₁ b₂ b₃ b₄ : ℝ) : Prop :=
  Differentiable ℝ U ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 < b₄ ∧
    (∀ ztilde, b₁ * ‖ztilde‖ ^ 2 ≤ U ztilde ∧ U ztilde ≤ b₂ * ‖ztilde‖ ^ 2) ∧
    (∀ ztilde, ∀ xbar ∈ Sx, ∀ ubar ∈ Uset,
      ⟪gradient U ztilde, boundaryLayerDynamics g zeq ztilde xbar ubar⟫_ℝ ≤ -b₃ * ‖ztilde‖ ^ 2) ∧
    ∀ ztilde, ‖gradient U ztilde‖ ≤ b₄ * ‖ztilde‖

/-- Composite barrier function `h x - U (z - zeq x (π x))`. -/
def compositeBarrier (h : EuclideanSpace ℝ (Fin n) → ℝ) (U : EuclideanSpace ℝ (Fin p) → ℝ)
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  h x - U (z - zeq x (π x))

/-- Zero-superlevel set `{xz | 0 ≤ compositeBarrier h U zeq π xz.1 xz.2}` of the composite CBF. -/
def compositeSafeSet (h : EuclideanSpace ℝ (Fin n) → ℝ) (U : EuclideanSpace ℝ (Fin p) → ℝ)
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) :=
  {xz | 0 ≤ compositeBarrier h U zeq π xz.1 xz.2}

/-- Closed-loop autonomous vector field `(f x z (π x), ε⁻¹ • g z x (π x))`. -/
noncomputable def closedLoopInterconnectedField
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) :=
  (f xz.1 xz.2 (π xz.1), ε⁻¹ • g xz.2 xz.1 (π xz.1))

/-- Componentwise forward solution predicate on `[0, ∞)` for the closed-loop singularly perturbed
interconnected system `dx/dt = f (x t) (z t) (π (x t))`, `dz/dt = ε⁻¹ • g (z t) (x t) (π (x t))`. -/
def IsClosedLoopInterconnectedSol
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  x 0 = x₀ ∧ z 0 = z₀ ∧
    (∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t) (z t) (π (x t))) (Ici 0) t) ∧
    ∀ t ∈ Ici 0, HasDerivWithinAt z (ε⁻¹ • g (z t) (x t) (π (x t))) (Ici 0) t

end InterconnectedDefs

/-! ## 2. Explicit Definitions, Unfolding Lemmas, and Projections -/

section InterconnectedExplicitAPI

variable {n p m : ℕ}
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin p))
  (h : EuclideanSpace ℝ (Fin n) → ℝ) (U : EuclideanSpace ℝ (Fin p) → ℝ)
  (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
  (Sx : Set (EuclideanSpace ℝ (Fin n))) (Uset : Set (EuclideanSpace ℝ (Fin m)))
  (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (α : ℝ → ℝ) (Lf Lg Lπ Lα η b₁ b₂ b₃ b₄ ε : ℝ)

theorem isLipschitzInterconnected_def :
    IsLipschitzInterconnected f g Lf Lg = (0 < Lf ∧ 0 < Lg ∧
      (∀ x₁ z₁ u₁ x₂ z₂ u₂, ‖f x₁ z₁ u₁ - f x₂ z₂ u₂‖ ≤
        Lf * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2)) ∧
      ∀ z₁ x₁ u₁ z₂ x₂ u₂, ‖g z₁ x₁ u₁ - g z₂ x₂ u₂‖ ≤
        Lg * Real.sqrt (‖z₁ - z₂‖ ^ 2 + ‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2)) := rfl
theorem reducedDynamics_def (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    reducedDynamics f zeq x u = f x (zeq x u) u := rfl
@[simp, grind =] theorem reducedDynamics_apply (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : reducedDynamics f zeq x u = f x (zeq x u) u := rfl
theorem isReducedOrderRobustCBF_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (Sx : Set (EuclideanSpace ℝ (Fin n))) (Uset : Set (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (α : ℝ → ℝ) (Lπ Lα η : ℝ) :
    IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η =
      (ContDiff ℝ 1 h ∧ IsCompact (zeroSuperlevelSet h) ∧ zeroSuperlevelSet h ⊆ Sx ∧ 0 ≤ Lπ ∧
        MapsTo π (zeroSuperlevelSet h) Uset ∧
        (∀ x ∈ zeroSuperlevelSet h, ∀ y ∈ zeroSuperlevelSet h, ‖π x - π y‖ ≤ Lπ * ‖x - y‖) ∧
        DifferentiableOn ℝ π (zeroSuperlevelSet h) ∧ 0 ≤ Lα ∧ IsClassKInf α ∧
        (∀ r₁ ∈ Ici (0 : ℝ), ∀ r₂ ∈ Ici (0 : ℝ), |α r₁ - α r₂| ≤ Lα * |r₁ - r₂|) ∧
        0 < η ∧ ∀ x ∈ zeroSuperlevelSet h,
          -α (h x) + η ≤ ⟪gradient h x, reducedDynamics f zeq x (π x)⟫_ℝ) := rfl
theorem isFastEquilibriumMap_def
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p))
    (Sx : Set (EuclideanSpace ℝ (Fin n))) (Uset : Set (EuclideanSpace ℝ (Fin m)))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)) :
    IsFastEquilibriumMap g Sx Uset zeq =
      ((∀ x ∈ Sx, ∀ u ∈ Uset, ContDiffAt ℝ 1 (Function.uncurry zeq) (x, u)) ∧
        ∀ x ∈ Sx, ∀ u ∈ Uset, g (zeq x u) x u = 0) := rfl
theorem boundaryLayerDynamics_def (ztilde : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    boundaryLayerDynamics g zeq ztilde x u = g (ztilde + zeq x u) x u := rfl
@[simp, grind =] theorem boundaryLayerDynamics_apply (ztilde : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    boundaryLayerDynamics g zeq ztilde x u = g (ztilde + zeq x u) x u := rfl
theorem isBoundaryLayerLyapunov_def
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p))
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (Sx : Set (EuclideanSpace ℝ (Fin n))) (Uset : Set (EuclideanSpace ℝ (Fin m)))
    (U : EuclideanSpace ℝ (Fin p) → ℝ) (b₁ b₂ b₃ b₄ : ℝ) :
    IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄ =
      (Differentiable ℝ U ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 < b₄ ∧
        (∀ ztilde, b₁ * ‖ztilde‖ ^ 2 ≤ U ztilde ∧ U ztilde ≤ b₂ * ‖ztilde‖ ^ 2) ∧
        (∀ ztilde, ∀ xbar ∈ Sx, ∀ ubar ∈ Uset,
          ⟪gradient U ztilde, boundaryLayerDynamics g zeq ztilde xbar ubar⟫_ℝ ≤
            -b₃ * ‖ztilde‖ ^ 2) ∧
        ∀ ztilde, ‖gradient U ztilde‖ ≤ b₄ * ‖ztilde‖) := rfl
theorem compositeBarrier_def (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p)) :
    compositeBarrier h U zeq π x z = h x - U (z - zeq x (π x)) := rfl
@[simp, grind =] theorem compositeBarrier_apply (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin p)) :
    compositeBarrier h U zeq π x z = h x - U (z - zeq x (π x)) := rfl
theorem compositeSafeSet_def :
    compositeSafeSet h U zeq π = {xz | 0 ≤ compositeBarrier h U zeq π xz.1 xz.2} := rfl
theorem closedLoopInterconnectedField_def
    (xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) :
    closedLoopInterconnectedField f g π ε xz =
      (f xz.1 xz.2 (π xz.1), ε⁻¹ • g xz.2 xz.1 (π xz.1)) := rfl
@[simp, grind =] theorem closedLoopInterconnectedField_apply
    (xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) :
    closedLoopInterconnectedField f g π ε xz =
      (f xz.1 xz.2 (π xz.1), ε⁻¹ • g xz.2 xz.1 (π xz.1)) := rfl
theorem isClosedLoopInterconnectedSol_def
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin p)) :
    IsClosedLoopInterconnectedSol f g π ε x₀ z₀ x z =
      (x 0 = x₀ ∧ z 0 = z₀ ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t) (z t) (π (x t))) (Ici 0) t) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt z (ε⁻¹ • g (z t) (x t) (π (x t))) (Ici 0) t) := rfl

end InterconnectedExplicitAPI

section InterconnectedAPI

variable {n p m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin p)}
  {Sx : Set (EuclideanSpace ℝ (Fin n))} {Uset : Set (EuclideanSpace ℝ (Fin m))}
  {h : EuclideanSpace ℝ (Fin n) → ℝ} {U : EuclideanSpace ℝ (Fin p) → ℝ}
  {zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
  {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {α : ℝ → ℝ} {Lf Lg Lπ Lα η b₁ b₂ b₃ b₄ ε : ℝ}

@[grind =] theorem isLipschitzInterconnected_iff :
    IsLipschitzInterconnected f g Lf Lg ↔ 0 < Lf ∧ 0 < Lg ∧
      (∀ x₁ z₁ u₁ x₂ z₂ u₂, ‖f x₁ z₁ u₁ - f x₂ z₂ u₂‖ ≤
        Lf * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2)) ∧
      ∀ z₁ x₁ u₁ z₂ x₂ u₂, ‖g z₁ x₁ u₁ - g z₂ x₂ u₂‖ ≤
        Lg * Real.sqrt (‖z₁ - z₂‖ ^ 2 + ‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2) := Iff.rfl
@[grind =] theorem isFastEquilibriumMap_iff :
    IsFastEquilibriumMap g Sx Uset zeq ↔
      (∀ x ∈ Sx, ∀ u ∈ Uset, ContDiffAt ℝ 1 (Function.uncurry zeq) (x, u)) ∧
        ∀ x ∈ Sx, ∀ u ∈ Uset, g (zeq x u) x u = 0 := Iff.rfl
@[grind =] theorem isReducedOrderRobustCBF_iff :
    IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η ↔
      ContDiff ℝ 1 h ∧ IsCompact (zeroSuperlevelSet h) ∧ zeroSuperlevelSet h ⊆ Sx ∧ 0 ≤ Lπ ∧
        MapsTo π (zeroSuperlevelSet h) Uset ∧
        (∀ x ∈ zeroSuperlevelSet h, ∀ y ∈ zeroSuperlevelSet h, ‖π x - π y‖ ≤ Lπ * ‖x - y‖) ∧
        DifferentiableOn ℝ π (zeroSuperlevelSet h) ∧ 0 ≤ Lα ∧ IsClassKInf α ∧
        (∀ r₁ ∈ Ici (0 : ℝ), ∀ r₂ ∈ Ici (0 : ℝ), |α r₁ - α r₂| ≤ Lα * |r₁ - r₂|) ∧
        0 < η ∧ ∀ x ∈ zeroSuperlevelSet h,
          -α (h x) + η ≤ ⟪gradient h x, reducedDynamics f zeq x (π x)⟫_ℝ := Iff.rfl
@[grind =] theorem isBoundaryLayerLyapunov_iff :
    IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄ ↔
      Differentiable ℝ U ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 < b₄ ∧
        (∀ ztilde, b₁ * ‖ztilde‖ ^ 2 ≤ U ztilde ∧ U ztilde ≤ b₂ * ‖ztilde‖ ^ 2) ∧
        (∀ ztilde, ∀ xbar ∈ Sx, ∀ ubar ∈ Uset,
          ⟪gradient U ztilde, boundaryLayerDynamics g zeq ztilde xbar ubar⟫_ℝ ≤
            -b₃ * ‖ztilde‖ ^ 2) ∧
        ∀ ztilde, ‖gradient U ztilde‖ ≤ b₄ * ‖ztilde‖ := Iff.rfl
@[simp, grind =] theorem mem_compositeSafeSet_iff
    {xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)} :
    xz ∈ compositeSafeSet h U zeq π ↔ 0 ≤ compositeBarrier h U zeq π xz.1 xz.2 := Iff.rfl
@[grind =] theorem isClosedLoopInterconnectedSol_iff
    {x₀ : EuclideanSpace ℝ (Fin n)} {z₀ : EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin p)} :
    IsClosedLoopInterconnectedSol f g π ε x₀ z₀ x z ↔
      x 0 = x₀ ∧ z 0 = z₀ ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t) (z t) (π (x t))) (Ici 0) t) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt z (ε⁻¹ • g (z t) (x t) (π (x t))) (Ici 0) t := Iff.rfl

private lemma lipschitzWith_uncurry_three {E₁ E₂ E₃ F : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃] [NormedAddCommGroup F]
    {Φ : E₁ → E₂ → E₃ → F} {L : ℝ} (hL : 0 < L)
    (hb : ∀ a₁ b₁ c₁ a₂ b₂ c₂, ‖Φ a₁ b₁ c₁ - Φ a₂ b₂ c₂‖ ≤
      L * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖b₁ - b₂‖ ^ 2 + ‖c₁ - c₂‖ ^ 2)) :
    LipschitzWith (Real.toNNReal (3 * L)) (fun q : E₁ × E₂ × E₃ ↦ Φ q.1 q.2.1 q.2.2) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  let M : ℝ := ‖q₁ - q₂‖
  have ha : ‖q₁.1 - q₂.1‖ ≤ M := norm_fst_le (q₁ - q₂)
  have hb' : ‖q₁.2.1 - q₂.2.1‖ ≤ M := (norm_fst_le (q₁.2 - q₂.2)).trans (norm_snd_le (q₁ - q₂))
  have hc : ‖q₁.2.2 - q₂.2.2‖ ≤ M := (norm_snd_le (q₁.2 - q₂.2)).trans (norm_snd_le (q₁ - q₂))
  have hM : 0 ≤ M := norm_nonneg _
  have hsq : Real.sqrt (‖q₁.1 - q₂.1‖ ^ 2 + ‖q₁.2.1 - q₂.2.1‖ ^ 2 + ‖q₁.2.2 - q₂.2.2‖ ^ 2) ≤
      3 * M := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg (q₁.1 - q₂.1), norm_nonneg (q₁.2.1 - q₂.2.1),
      norm_nonneg (q₁.2.2 - q₂.2.2)]
  nlinarith [hb q₁.1 q₁.2.1 q₁.2.2 q₂.1 q₂.2.1 q₂.2.2]

namespace IsLipschitzInterconnected

theorem pos_Lf (hlip : IsLipschitzInterconnected f g Lf Lg) : 0 < Lf := hlip.1
theorem pos_Lg (hlip : IsLipschitzInterconnected f g Lf Lg) : 0 < Lg := hlip.2.1
theorem norm_f_sub_le (hlip : IsLipschitzInterconnected f g Lf Lg)
    (x₁ : EuclideanSpace ℝ (Fin n)) (z₁ : EuclideanSpace ℝ (Fin p))
    (u₁ : EuclideanSpace ℝ (Fin m)) (x₂ : EuclideanSpace ℝ (Fin n))
    (z₂ : EuclideanSpace ℝ (Fin p)) (u₂ : EuclideanSpace ℝ (Fin m)) :
    ‖f x₁ z₁ u₁ - f x₂ z₂ u₂‖ ≤ Lf * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2) :=
  hlip.2.2.1 x₁ z₁ u₁ x₂ z₂ u₂
theorem norm_g_sub_le (hlip : IsLipschitzInterconnected f g Lf Lg)
    (z₁ : EuclideanSpace ℝ (Fin p)) (x₁ : EuclideanSpace ℝ (Fin n))
    (u₁ : EuclideanSpace ℝ (Fin m)) (z₂ : EuclideanSpace ℝ (Fin p))
    (x₂ : EuclideanSpace ℝ (Fin n)) (u₂ : EuclideanSpace ℝ (Fin m)) :
    ‖g z₁ x₁ u₁ - g z₂ x₂ u₂‖ ≤ Lg * Real.sqrt (‖z₁ - z₂‖ ^ 2 + ‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2) :=
  hlip.2.2.2 z₁ x₁ u₁ z₂ x₂ u₂

/-- Single-variable Lipschitz bound for `f` in the slow state `x`. -/
theorem norm_f_sub_le_left (hlip : IsLipschitzInterconnected f g Lf Lg)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p))
    (u : EuclideanSpace ℝ (Fin m)) : ‖f x₁ z u - f x₂ z u‖ ≤ Lf * ‖x₁ - x₂‖ := by
  simpa [Real.sqrt_sq (norm_nonneg _)] using hlip.norm_f_sub_le x₁ z u x₂ z u

/-- Single-variable Lipschitz bound for `f` in the fast state `z`. -/
theorem norm_f_sub_le_mid (hlip : IsLipschitzInterconnected f g Lf Lg)
    (x : EuclideanSpace ℝ (Fin n)) (z₁ z₂ : EuclideanSpace ℝ (Fin p))
    (u : EuclideanSpace ℝ (Fin m)) : ‖f x z₁ u - f x z₂ u‖ ≤ Lf * ‖z₁ - z₂‖ := by
  simpa [Real.sqrt_sq (norm_nonneg _)] using hlip.norm_f_sub_le x z₁ u x z₂ u

/-- Single-variable Lipschitz bound for `f` in the control input `u`. -/
theorem norm_f_sub_le_right (hlip : IsLipschitzInterconnected f g Lf Lg)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p))
    (u₁ u₂ : EuclideanSpace ℝ (Fin m)) : ‖f x z u₁ - f x z u₂‖ ≤ Lf * ‖u₁ - u₂‖ := by
  simpa [Real.sqrt_sq (norm_nonneg _)] using hlip.norm_f_sub_le x z u₁ x z u₂

/-- Single-variable Lipschitz bound for `g` in the fast state `z`. -/
theorem norm_g_sub_le_left (hlip : IsLipschitzInterconnected f g Lf Lg)
    (z₁ z₂ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : ‖g z₁ x u - g z₂ x u‖ ≤ Lg * ‖z₁ - z₂‖ := by
  simpa [Real.sqrt_sq (norm_nonneg _)] using hlip.norm_g_sub_le z₁ x u z₂ x u

/-- Single-variable Lipschitz bound for `g` in the slow state `x`. -/
theorem norm_g_sub_le_mid (hlip : IsLipschitzInterconnected f g Lf Lg)
    (z : EuclideanSpace ℝ (Fin p)) (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : ‖g z x₁ u - g z x₂ u‖ ≤ Lg * ‖x₁ - x₂‖ := by
  simpa [Real.sqrt_sq (norm_nonneg _)] using hlip.norm_g_sub_le z x₁ u z x₂ u

/-- Single-variable Lipschitz bound for `g` in the control input `u`. -/
theorem norm_g_sub_le_right (hlip : IsLipschitzInterconnected f g Lf Lg)
    (z : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n))
    (u₁ u₂ : EuclideanSpace ℝ (Fin m)) : ‖g z x u₁ - g z x u₂‖ ≤ Lg * ‖u₁ - u₂‖ := by
  simpa [Real.sqrt_sq (norm_nonneg _)] using hlip.norm_g_sub_le z x u₁ z x u₂

/-- Global `LipschitzWith` bound for `(x, z, u) ↦ f x z u` on the product normed space. -/
theorem lipschitzWith_uncurry_f (hlip : IsLipschitzInterconnected f g Lf Lg) :
    LipschitzWith (Real.toNNReal (3 * Lf))
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) ↦
        f q.1 q.2.1 q.2.2) := lipschitzWith_uncurry_three hlip.pos_Lf hlip.norm_f_sub_le

/-- Global `LipschitzWith` bound for `(z, x, u) ↦ g z x u` on the product normed space. -/
theorem lipschitzWith_uncurry_g (hlip : IsLipschitzInterconnected f g Lf Lg) :
    LipschitzWith (Real.toNNReal (3 * Lg))
      (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        g q.1 q.2.1 q.2.2) := lipschitzWith_uncurry_three hlip.pos_Lg hlip.norm_g_sub_le

/-- Joint continuity of `(x, z, u) ↦ f x z u`. -/
theorem continuous_uncurry_f (hlip : IsLipschitzInterconnected f g Lf Lg) :
    Continuous
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) ↦
        f q.1 q.2.1 q.2.2) := hlip.lipschitzWith_uncurry_f.continuous

/-- Joint continuity of `(z, x, u) ↦ g z x u`. -/
theorem continuous_uncurry_g (hlip : IsLipschitzInterconnected f g Lf Lg) :
    Continuous
      (fun q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        g q.1 q.2.1 q.2.2) := hlip.lipschitzWith_uncurry_g.continuous

end IsLipschitzInterconnected

namespace IsFastEquilibriumMap

theorem contDiffAt (heq : IsFastEquilibriumMap g Sx Uset zeq)
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Sx) (hu : u ∈ Uset) : ContDiffAt ℝ 1 (Function.uncurry zeq) (x, u) := heq.1 x hx u hu
theorem differentiableAt (heq : IsFastEquilibriumMap g Sx Uset zeq)
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Sx) (hu : u ∈ Uset) : DifferentiableAt ℝ (Function.uncurry zeq) (x, u) :=
  (heq.contDiffAt hx hu).differentiableAt one_ne_zero
theorem continuousAt (heq : IsFastEquilibriumMap g Sx Uset zeq)
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Sx) (hu : u ∈ Uset) : ContinuousAt (Function.uncurry zeq) (x, u) :=
  (heq.contDiffAt hx hu).continuousAt
theorem eq_zero (heq : IsFastEquilibriumMap g Sx Uset zeq)
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Sx) (hu : u ∈ Uset) : g (zeq x u) x u = 0 := heq.2 x hx u hu

end IsFastEquilibriumMap

namespace IsReducedOrderRobustCBF

theorem contDiff_h (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    ContDiff ℝ 1 h := hcbf.1
theorem isCompact_zeroSuperlevelSet (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    IsCompact (zeroSuperlevelSet h) := hcbf.2.1
theorem zeroSuperlevelSet_subset (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    zeroSuperlevelSet h ⊆ Sx := hcbf.2.2.1
theorem nonneg_Lπ (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    0 ≤ Lπ := hcbf.2.2.2.1
theorem mapsTo_π (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    MapsTo π (zeroSuperlevelSet h) Uset := hcbf.2.2.2.2.1
theorem lipschitz_π (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zeroSuperlevelSet h)
    (hy : y ∈ zeroSuperlevelSet h) : ‖π x - π y‖ ≤ Lπ * ‖x - y‖ := hcbf.2.2.2.2.2.1 x hx y hy
theorem differentiableOn_π (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    DifferentiableOn ℝ π (zeroSuperlevelSet h) := hcbf.2.2.2.2.2.2.1
theorem continuousOn_π (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    ContinuousOn π (zeroSuperlevelSet h) := hcbf.differentiableOn_π.continuousOn
theorem lipschitzOnWith_π (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    LipschitzOnWith (Real.toNNReal Lπ) π (zeroSuperlevelSet h) :=
  LipschitzOnWith.of_dist_le_mul fun _ hx _ hy ↦ by
    rw [Real.coe_toNNReal _ hcbf.nonneg_Lπ, dist_eq_norm, dist_eq_norm]
    exact hcbf.lipschitz_π hx hy
theorem nonneg_Lα (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    0 ≤ Lα := hcbf.2.2.2.2.2.2.2.1
theorem isClassKInf_α (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    IsClassKInf α := hcbf.2.2.2.2.2.2.2.2.1
theorem lipschitz_α (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Ici (0 : ℝ)) (hr₂ : r₂ ∈ Ici (0 : ℝ)) :
    |α r₁ - α r₂| ≤ Lα * |r₁ - r₂| := hcbf.2.2.2.2.2.2.2.2.2.1 r₁ hr₁ r₂ hr₂
theorem pos_η (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    0 < η := hcbf.2.2.2.2.2.2.2.2.2.2.1
theorem robust_cbf_ineq (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zeroSuperlevelSet h) :
    -α (h x) + η ≤ ⟪gradient h x, reducedDynamics f zeq x (π x)⟫_ℝ :=
  hcbf.2.2.2.2.2.2.2.2.2.2.2 x hx

/-- Strict positivity `0 < Lα` forced by `IsClassKInf α` and `Lα`-Lipschitz continuity on
`[0, ∞)`. -/
theorem pos_Lα (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) : 0 < Lα := by
  have h1 : 0 < α 1 := hcbf.isClassKInf_α.isClassK.pos zero_lt_one
  have h2 := hcbf.lipschitz_α (show (1 : ℝ) ∈ Ici 0 by norm_num) (le_rfl : (0 : ℝ) ∈ Ici 0)
  rw [hcbf.isClassKInf_α.isClassK.map_zero, sub_zero, sub_zero, abs_one, mul_one,
    abs_of_pos h1] at h2
  exact h1.trans_le h2

/-- The strict margin `η > 0` forces `gradient h x ≠ 0` at every `x ∈ zeroLevelSet h`. -/
theorem gradient_ne_zero_of_mem_zeroLevelSet
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zeroLevelSet h) : gradient h x ≠ 0 := by
  intro hg0
  have hineq := hcbf.robust_cbf_ineq (zeroLevelSet_subset_zeroSuperlevelSet hx)
  rw [mem_zeroLevelSet_iff.mp hx, hcbf.isClassKInf_α.isClassK.map_zero, neg_zero, zero_add,
    hg0, inner_zero_left] at hineq
  exact not_lt_of_ge hineq hcbf.pos_η

/-- Under `IsReducedOrderRobustCBF`, `frontier (zeroSuperlevelSet h) = zeroLevelSet h`. -/
theorem frontier_eq_zeroLevelSet (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    frontier (zeroSuperlevelSet h) = zeroLevelSet h :=
  frontier_zeroSuperlevelSet_eq_zeroLevelSet_of_regular hcbf.contDiff_h
    fun _ hx ↦ hcbf.gradient_ne_zero_of_mem_zeroLevelSet hx

/-- Under `IsReducedOrderRobustCBF`, `closure (interior (zeroSuperlevelSet h))` equals
`zeroSuperlevelSet h`. -/
theorem closure_interior_eq_zeroSuperlevelSet
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    closure (interior (zeroSuperlevelSet h)) = zeroSuperlevelSet h :=
  closure_interior_zeroSuperlevelSet_eq_of_regular hcbf.contDiff_h
    fun _ hx ↦ hcbf.gradient_ne_zero_of_mem_zeroLevelSet hx

/-- Under `IsReducedOrderRobustCBF`, `zeroSuperlevelSet h` satisfies `UniqueDiffOn ℝ`. -/
theorem uniqueDiffOn_zeroSuperlevelSet
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η) :
    UniqueDiffOn ℝ (zeroSuperlevelSet h) :=
  uniqueDiffOn_zeroSuperlevelSet_of_regular hcbf.contDiff_h
    fun _ hx ↦ hcbf.gradient_ne_zero_of_mem_zeroLevelSet hx

end IsReducedOrderRobustCBF

/-- Under `IsFastEquilibriumMap`, `ztilde = 0` is an equilibrium of `boundaryLayerDynamics`
for every frozen `(x, u) ∈ Sx × Uset`. -/
theorem boundaryLayerDynamics_zero_of_equilibrium (heq : IsFastEquilibriumMap g Sx Uset zeq)
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ Sx) (hu : u ∈ Uset) : boundaryLayerDynamics g zeq 0 x u = 0 := by
  simp [heq.eq_zero hx hu]

/-- Pointwise stretched-time derivative equivalence (`τ = t / ε`, `t = ε * τ`, `0 < ε`) between the
frozen-(xbar, ubar) fast dynamics `dz/dt = ε⁻¹ • g (z t) xbar ubar` and the boundary-layer dynamics
for `τ ↦ z (ε * τ) - zeq xbar ubar`. -/
theorem hasDerivWithinAt_stretched_boundaryLayer_iff
    {z : ℝ → EuclideanSpace ℝ (Fin p)} {xbar : EuclideanSpace ℝ (Fin n)}
    {ubar : EuclideanSpace ℝ (Fin m)} {τ : ℝ} (hε : 0 < ε) :
    HasDerivWithinAt (fun s ↦ z (ε * s) - zeq xbar ubar)
        (boundaryLayerDynamics g zeq (z (ε * τ) - zeq xbar ubar) xbar ubar) (Ici 0) τ ↔
      HasDerivWithinAt z (ε⁻¹ • g (z (ε * τ)) xbar ubar) (Ici 0) (ε * τ) := by
  constructor
  · intro hbl
    have hmaps : MapsTo (fun t : ℝ ↦ ε⁻¹ * t) (Ici 0) (Ici 0) :=
      fun _ ht ↦ mul_nonneg (inv_nonneg.mpr hε.le) ht
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ ε⁻¹ * t) ε⁻¹ (Ici 0) (ε * τ) := by
      simpa using ((hasDerivAt_id (ε * τ)).const_mul ε⁻¹).hasDerivWithinAt
    have hbl' : HasDerivWithinAt (fun s ↦ z (ε * s) - zeq xbar ubar)
        (boundaryLayerDynamics g zeq (z (ε * τ) - zeq xbar ubar) xbar ubar)
        (Ici 0) (ε⁻¹ * (ε * τ)) := by rwa [inv_mul_cancel_left₀ hε.ne' τ]
    have hcomp := (hbl'.scomp (ε * τ) hlin hmaps).add_const (zeq xbar ubar)
    have hfn : (fun t ↦ (fun s ↦ z (ε * s) - zeq xbar ubar) (ε⁻¹ * t) + zeq xbar ubar) = z := by
      ext t; simp [mul_inv_cancel_left₀ hε.ne' t]
    rw [Function.comp_def, hfn, boundaryLayerDynamics_apply, sub_add_cancel] at hcomp
    exact hcomp
  · intro hz
    have hmaps : MapsTo (fun s : ℝ ↦ ε * s) (Ici 0) (Ici 0) := fun _ hs ↦ mul_nonneg hε.le hs
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ ε * s) ε (Ici 0) τ := by
      simpa using ((hasDerivAt_id τ).const_mul ε).hasDerivWithinAt
    refine ((hz.scomp τ hlin hmaps).sub_const (zeq xbar ubar)).congr_deriv ?_
    rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, boundaryLayerDynamics_apply, sub_add_cancel]

/-- Global forward ODE solution equivalence (`0 < ε`) between the frozen-(xbar, ubar) fast equation
and the stretched-time boundary-layer ODE on `[0, ∞)`. -/
theorem isGlobalForwardODESol_stretched_boundaryLayer_iff
    {z : ℝ → EuclideanSpace ℝ (Fin p)} {z₀ : EuclideanSpace ℝ (Fin p)}
    {xbar : EuclideanSpace ℝ (Fin n)} {ubar : EuclideanSpace ℝ (Fin m)} (hε : 0 < ε) :
    IsGlobalForwardODESol (fun ztilde ↦ boundaryLayerDynamics g zeq ztilde xbar ubar) univ
        (z₀ - zeq xbar ubar) (fun s ↦ z (ε * s) - zeq xbar ubar) ↔
      IsGlobalForwardODESol (fun w ↦ ε⁻¹ • g w xbar ubar) univ z₀ z := by
  simp only [isGlobalForwardODESol_iff, mem_univ, implies_true, true_and, mul_zero, sub_left_inj]
  refine and_congr_right fun _ ↦ ⟨fun hbl t ht ↦ ?_, fun hz τ hτ ↦
    (hasDerivWithinAt_stretched_boundaryLayer_iff hε).mpr (hz (ε * τ) (mul_nonneg hε.le hτ))⟩
  have hτ : 0 ≤ ε⁻¹ * t := mul_nonneg (inv_nonneg.mpr hε.le) ht
  have hd := (hasDerivWithinAt_stretched_boundaryLayer_iff (z := z) (zeq := zeq) hε).mp
    (hbl (ε⁻¹ * t) hτ)
  rwa [mul_inv_cancel_left₀ hε.ne' t] at hd

namespace IsBoundaryLayerLyapunov

theorem differentiable (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄) :
    Differentiable ℝ U := hU.1
theorem pos_b₁ (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄) : 0 < b₁ := hU.2.1
theorem pos_b₂ (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄) : 0 < b₂ := hU.2.2.1
theorem pos_b₃ (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄) : 0 < b₃ := hU.2.2.2.1
theorem pos_b₄ (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄) : 0 < b₄ := hU.2.2.2.2.1
theorem bounds (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄)
    (ztilde : EuclideanSpace ℝ (Fin p)) :
    b₁ * ‖ztilde‖ ^ 2 ≤ U ztilde ∧ U ztilde ≤ b₂ * ‖ztilde‖ ^ 2 := hU.2.2.2.2.2.1 ztilde
theorem lower_bound (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄)
    (ztilde : EuclideanSpace ℝ (Fin p)) : b₁ * ‖ztilde‖ ^ 2 ≤ U ztilde := (hU.bounds ztilde).1
theorem upper_bound (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄)
    (ztilde : EuclideanSpace ℝ (Fin p)) : U ztilde ≤ b₂ * ‖ztilde‖ ^ 2 := (hU.bounds ztilde).2
theorem lie_le (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄)
    (ztilde : EuclideanSpace ℝ (Fin p)) {xbar : EuclideanSpace ℝ (Fin n)}
    {ubar : EuclideanSpace ℝ (Fin m)} (hx : xbar ∈ Sx) (hu : ubar ∈ Uset) :
    ⟪gradient U ztilde, boundaryLayerDynamics g zeq ztilde xbar ubar⟫_ℝ ≤ -b₃ * ‖ztilde‖ ^ 2 :=
  hU.2.2.2.2.2.2.1 ztilde xbar hx ubar hu
theorem norm_gradient_le (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄)
    (ztilde : EuclideanSpace ℝ (Fin p)) : ‖gradient U ztilde‖ ≤ b₄ * ‖ztilde‖ :=
  hU.2.2.2.2.2.2.2 ztilde

/-- Continuity of `U` deduced from `Differentiable ℝ U`. -/
theorem continuous (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄) : Continuous U :=
  hU.differentiable.continuous

/-- The boundary-layer Lyapunov function vanishes at the origin. -/
theorem apply_zero (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄) : U 0 = 0 := by
  have h1 := hU.lower_bound 0; have h2 := hU.upper_bound 0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h1 h2
  exact le_antisymm h2 h1

/-- `U` is nonnegative everywhere on `EuclideanSpace ℝ (Fin p)`. -/
theorem nonneg (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄)
    (ztilde : EuclideanSpace ℝ (Fin p)) : 0 ≤ U ztilde :=
  (mul_nonneg hU.pos_b₁.le (sq_nonneg _)).trans (hU.lower_bound ztilde)

/-- Global exponential decay of every boundary-layer trajectory on `[0, ∞)`, with rate `b₃ / (2*b₂)`
and overshoot factor `√(b₂ / b₁)` uniform in `(xbar, ubar) ∈ Sx × Uset`. -/
theorem boundaryLayer_uniform_exp_decay
    (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄)
    {xbar : EuclideanSpace ℝ (Fin n)} {ubar : EuclideanSpace ℝ (Fin m)}
    {ztilde₀ : EuclideanSpace ℝ (Fin p)} {ztilde : ℝ → EuclideanSpace ℝ (Fin p)}
    (hxbar : xbar ∈ Sx) (hubar : ubar ∈ Uset)
    (hsol : IsGlobalForwardODESol
      (fun w ↦ boundaryLayerDynamics g zeq w xbar ubar) univ ztilde₀ ztilde)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖ztilde τ‖ ≤ Real.sqrt (b₂ / b₁) * ‖ztilde 0‖ * Real.exp (-(b₃ / (2 * b₂)) * τ) := by
  let V : ℝ → ℝ := fun s ↦ U (ztilde s)
  let V' : ℝ → ℝ :=
    fun s ↦ ⟪gradient U (ztilde s), boundaryLayerDynamics g zeq (ztilde s) xbar ubar⟫_ℝ
  have hV_cont : ContinuousOn V (Ici 0) := hU.continuous.comp_continuousOn hsol.continuousOn
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    have hcomp := (hU.differentiable (ztilde s)).hasFDerivAt.comp_hasDerivWithinAt s
      (hsol.hasDerivWithinAt_Ici hs)
    rw [← inner_gradient_left] at hcomp; exact hcomp
  have hq := (quadraticLyapunov_exp_decay hU.pos_b₁ hU.pos_b₂ hU.pos_b₃.le hV_cont hVd
    (fun s _ ↦ hU.lower_bound (ztilde s)) (fun s _ ↦ hU.upper_bound (ztilde s))
    (fun s _ ↦ hU.lie_le (ztilde s) hxbar hubar) hτ).2
  simpa only [sub_zero] using hq

end IsBoundaryLayerLyapunov

/-- Nonnegativity of `U` forces the slow component of every `(x, z) ∈ compositeSafeSet h U zeq π`
to belong to `zeroSuperlevelSet h`. -/
theorem fst_mem_zeroSuperlevelSet_of_mem_compositeSafeSet
    {xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)}
    (hU_nn : ∀ ztilde, 0 ≤ U ztilde) (hxz : xz ∈ compositeSafeSet h U zeq π) :
    xz.1 ∈ zeroSuperlevelSet h := by
  have hcb : 0 ≤ h xz.1 - U (xz.2 - zeq xz.1 (π xz.1)) := by
    simpa using mem_compositeSafeSet_iff.mp hxz
  exact mem_zeroSuperlevelSet_iff.mpr (by linarith [hU_nn (xz.2 - zeq xz.1 (π xz.1))])

/-- Whenever `zeroSuperlevelSet h ⊆ Sx` and `U` is nonnegative, the composite safe set is contained
in `interconnectedSafeSet Sx`. -/
theorem compositeSafeSet_subset_interconnectedSafeSet
    (hsub : zeroSuperlevelSet h ⊆ Sx) (hU_nn : ∀ ztilde, 0 ≤ U ztilde) :
    compositeSafeSet h U zeq π ⊆ interconnectedSafeSet Sx :=
  fun _ hxz ↦ mem_interconnectedSafeSet_iff.mpr
    (hsub (fst_mem_zeroSuperlevelSet_of_mem_compositeSafeSet hU_nn hxz))

/-- When `U 0 = 0`, every slow safe state `x ∈ zeroSuperlevelSet h` lifts to the composite safe set
along the equilibrium manifold `(x, zeq x (π x))`. -/
theorem equilibrium_mem_compositeSafeSet_of_mem_zeroSuperlevelSet
    {x : EuclideanSpace ℝ (Fin n)} (hU0 : U 0 = 0) (hx : x ∈ zeroSuperlevelSet h) :
    (x, zeq x (π x)) ∈ compositeSafeSet h U zeq π := by simp [hU0, mem_zeroSuperlevelSet_iff.mp hx]

/-- Under the standing equilibrium, reduced-order CBF, and boundary-layer Lyapunov hypotheses,
`compositeSafeSet h U zeq π` is compact in the product state space. -/
theorem isCompact_compositeSafeSet (heq : IsFastEquilibriumMap g Sx Uset zeq)
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄) :
    IsCompact (compositeSafeSet h U zeq π) := by
  have hzeq_cont : ContinuousOn (fun x ↦ zeq x (π x)) (zeroSuperlevelSet h) := fun x hx ↦
    ContinuousAt.comp_continuousWithinAt (g := Function.uncurry zeq) (f := fun y ↦ (y, π y))
      (heq.continuousAt (hcbf.zeroSuperlevelSet_subset hx) (hcbf.mapsTo_π hx))
      (continuousWithinAt_id.prodMk (hcbf.continuousOn_π x hx))
  have hV_cont : ContinuousOn (fun xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
      compositeBarrier h U zeq π xz.1 xz.2) (zeroSuperlevelSet h ×ˢ univ) :=
    ((hcbf.contDiff_h.continuous.comp continuous_fst).continuousOn).sub <|
      hU.continuous.comp_continuousOn <|
        continuousOn_snd.sub (hzeq_cont.comp continuousOn_fst fun _ hxz ↦ hxz.1)
  have heq_set : compositeSafeSet h U zeq π =
      {xz ∈ zeroSuperlevelSet h ×ˢ univ | 0 ≤ compositeBarrier h U zeq π xz.1 xz.2} := by
    ext xz; refine ⟨fun hxz ↦ ⟨⟨fst_mem_zeroSuperlevelSet_of_mem_compositeSafeSet hU.nonneg hxz,
      mem_univ _⟩, mem_compositeSafeSet_iff.mp hxz⟩, fun hxz ↦ mem_compositeSafeSet_iff.mpr hxz.2⟩
  have hclosed : IsClosed (compositeSafeSet h U zeq π) := by
    rw [heq_set]; exact hV_cont.preimage_isClosed_of_isClosed
      ((isClosed_zeroSuperlevelSet hcbf.contDiff_h.continuous).prod isClosed_univ) isClosed_Ici
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  obtain ⟨Rx, hRx⟩ := hcbf.isCompact_zeroSuperlevelSet.isBounded.subset_closedBall 0
  obtain ⟨Rz, hRz⟩ :=
    (hcbf.isCompact_zeroSuperlevelSet.image_of_continuousOn hzeq_cont).isBounded.subset_closedBall 0
  obtain ⟨Mh, hMh⟩ :=
    (hcbf.isCompact_zeroSuperlevelSet.image_of_continuousOn
      hcbf.contDiff_h.continuous.continuousOn).bddAbove
  let R : ℝ := max (max Rx 0) (max Rz 0 + Real.sqrt (max Mh 0 / b₁))
  refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)))
    (r := R)).subset fun xz hxz ↦ mem_closedBall_zero_iff.mpr ?_
  have hxC : xz.1 ∈ zeroSuperlevelSet h :=
    fst_mem_zeroSuperlevelSet_of_mem_compositeSafeSet hU.nonneg hxz
  have hx_le : ‖xz.1‖ ≤ max Rx 0 :=
    (mem_closedBall_zero_iff.mp (hRx hxC)).trans (le_max_left Rx 0)
  have hzeq_le : ‖zeq xz.1 (π xz.1)‖ ≤ max Rz 0 :=
    (mem_closedBall_zero_iff.mp (hRz ⟨xz.1, hxC, rfl⟩)).trans (le_max_left Rz 0)
  have hU_le : b₁ * ‖xz.2 - zeq xz.1 (π xz.1)‖ ^ 2 ≤ max Mh 0 := by
    have hcb : 0 ≤ h xz.1 - U (xz.2 - zeq xz.1 (π xz.1)) := by
      simpa using mem_compositeSafeSet_iff.mp hxz
    linarith [(hMh ⟨xz.1, hxC, rfl⟩).trans (le_max_left Mh 0),
      hU.lower_bound (xz.2 - zeq xz.1 (π xz.1))]
  have herr_le : ‖xz.2 - zeq xz.1 (π xz.1)‖ ≤ Real.sqrt (max Mh 0 / b₁) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt ((le_div_iff₀' hU.pos_b₁).mpr hU_le))
  have hz_le : ‖xz.2‖ ≤ max Rz 0 + Real.sqrt (max Mh 0 / b₁) := by
    linarith [norm_le_norm_sub_add xz.2 (zeq xz.1 (π xz.1))]
  exact max_le (hx_le.trans (le_max_left _ _)) (hz_le.trans (le_max_right _ _))

/-- Equivalence between `IsGlobalForwardODESol` for `closedLoopInterconnectedField` and the
componentwise `IsClosedLoopInterconnectedSol` predicate. -/
theorem isGlobalForwardODESol_closedLoopInterconnectedField_iff
    {x₀ : EuclideanSpace ℝ (Fin n)} {z₀ : EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin p)} :
    IsGlobalForwardODESol (closedLoopInterconnectedField f g π ε) univ (x₀, z₀)
        (fun t ↦ (x t, z t)) ↔
      IsClosedLoopInterconnectedSol f g π ε x₀ z₀ x z := by
  rw [isGlobalForwardODESol_iff, isClosedLoopInterconnectedSol_iff]
  refine ⟨fun ⟨h0, _, hd⟩ ↦ ⟨(Prod.mk.inj h0).1, (Prod.mk.inj h0).2,
    fun t ht ↦ (hd t ht).fst, fun t ht ↦ (hd t ht).snd⟩,
    fun ⟨hx0, hz0, hx, hz⟩ ↦ ⟨Prod.ext hx0 hz0, fun _ _ ↦ mem_univ _,
      fun t ht ↦ (hx t ht).prodMk (hz t ht)⟩⟩

@[simp] theorem isGlobalODESolutionIci_closedLoopInterconnectedField_iff
    {x₀ : EuclideanSpace ℝ (Fin n)} {z₀ : EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin p)} :
    IsGlobalODESolutionIci (fun _ ↦ closedLoopInterconnectedField f g π ε) (x₀, z₀)
        (fun t ↦ (x t, z t)) ↔
      IsClosedLoopInterconnectedSol f g π ε x₀ z₀ x z := by
  rw [← isGlobalForwardODESol_univ_iff, isGlobalForwardODESol_closedLoopInterconnectedField_iff]

/-- For `0 < ε`, the fast derivative equation `dz/dt = ε⁻¹ • g (z t) (x t) (π (x t))` is equivalent
to the singularly perturbed form `d(ε • z)/dt = g (z t) (x t) (π (x t))`. -/
theorem hasDerivWithinAt_fast_smul_iff {t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin p)} (hε : 0 < ε) :
    HasDerivWithinAt (fun s ↦ ε • z s) (g (z t) (x t) (π (x t))) (Ici 0) t ↔
      HasDerivWithinAt z (ε⁻¹ • g (z t) (x t) (π (x t))) (Ici 0) t := by
  constructor
  · intro h
    have h1 := h.const_smul ε⁻¹
    have hfn : (ε⁻¹ • fun s ↦ ε • z s) = z := by ext s; simp [smul_smul, inv_mul_cancel₀ hε.ne']
    rwa [hfn] at h1
  · intro h
    have h1 := h.const_smul ε
    rwa [smul_smul, mul_inv_cancel₀ hε.ne', one_smul] at h1

/-- For `0 < ε`, `IsClosedLoopInterconnectedSol` is equivalent to the singularly perturbed
derivative formulation `d(ε • z)/dt = g (z t) (x t) (π (x t))` on `[0, ∞)`. -/
theorem isClosedLoopInterconnectedSol_iff_smul_deriv
    {x₀ : EuclideanSpace ℝ (Fin n)} {z₀ : EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {z : ℝ → EuclideanSpace ℝ (Fin p)} (hε : 0 < ε) :
    IsClosedLoopInterconnectedSol f g π ε x₀ z₀ x z ↔
      x 0 = x₀ ∧ z 0 = z₀ ∧
        (∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t) (z t) (π (x t))) (Ici 0) t) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt (fun s ↦ ε • z s) (g (z t) (x t) (π (x t))) (Ici 0) t := by
  rw [isClosedLoopInterconnectedSol_iff]; simp_rw [hasDerivWithinAt_fast_smul_iff hε]

end InterconnectedAPI

end Papers.arxiv_2604_02132
