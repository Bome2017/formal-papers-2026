module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, Michael Y. Li,
   "MCMC Methods for Parameter Inference in Structurally Nonidentifiable Models",
   arXiv:2607.13243 (v1), https://arxiv.org/abs/2607.13243. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Analysis.InnerProductSpace.NormDet

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.MeasureTheory.Function.Coarea.Integral
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Structural Non-Identifiability and Coarea Posterior Disintegration

Formalizes the foundational setup of parametric ODE models, structural global identifiability and
local non-identifiability, rational identifiable parameter combinations
`\boldsymbol{\xi}(\boldsymbol{\theta}) = \boldsymbol{P}(\boldsymbol{\theta}) /
\boldsymbol{Q}(\boldsymbol{\theta})`, level-set manifolds `\mathcal{M}_{\boldsymbol{c}}`,
coarea Jacobians `J_{\boldsymbol{\xi}}(\boldsymbol{\theta})`, and the coarea disintegration of
the Bayesian posterior density `\pi(\boldsymbol{\theta}) = \pi_{\mathcal{C}}(\boldsymbol{c})
\pi(\boldsymbol{\theta} \mid \boldsymbol{c})`.

## Main declarations
- `Papers.arxiv_2607_13243.ParametricODEModel`: parametric ODE state–observation model on
  Euclidean spaces.
- `Papers.arxiv_2607_13243.IsStructurallyGloballyIdentifiableCoord`,
  `Papers.arxiv_2607_13243.IsStructurallyGloballyIdentifiable`,
  `Papers.arxiv_2607_13243.IsStructurallyNonIdentifiableCoord`: structural identifiability and
  non-identifiability predicates.
- `Papers.arxiv_2607_13243.RationalCombinationMap`,
  `Papers.arxiv_2607_13243.identifiableLevelSet`,
  `Papers.arxiv_2607_13243.levelSetPoly`: rational identifiable combination map and algebraic
  level-set formulation.
- `Papers.arxiv_2607_13243.coareaJacobian`,
  `Papers.arxiv_2607_13243.marginalPosteriorDensity`,
  `Papers.arxiv_2607_13243.conditionalPosteriorDensity`,
  `Papers.arxiv_2607_13243.lintegral_posterior_eq_lintegral_marginal`: coarea posterior
  disintegration into marginal and conditional densities.

## Source correspondence
- `Journal_of_Computational_and_Graphical_Statistics_template.tex`:
  Section 2 (`\label{sec:pre}`, `\eqref{eq:ade}`, `\eqref{eq:prior}`) and
  Section 3 (`\label{sec:meth}`, `\eqref{eq:xi}`–`\eqref{eq:decom}`).

## Formalization Notes
- In `\label{def:noniden}`, the prose states "A parameter `\theta_i` ... is said to be structurally
  globally identifiable if ... `\Sigma(\boldsymbol{\theta}) = \Sigma(\boldsymbol{\theta}^*)
  \Rightarrow \boldsymbol{\theta} = \boldsymbol{\theta}^*`", writing `\boldsymbol{\theta} =
  \boldsymbol{\theta}^*` in place of the coordinate equality `\theta_i = \theta_i^*` (and
  similarly in the local non-identifiability clause). Both the coordinate-level predicate
  `IsStructurallyGloballyIdentifiableCoord` and full-vector predicate
  `IsStructurallyGloballyIdentifiable` are provided here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Set Filter Function
open scoped ENNReal Topology

namespace Papers.arxiv_2607_13243

/-! ### 1. Parametric ODE Models and Structural Identifiability -/

section ODEModel

/-- Split a full parameter vector `θ ∈ ℝ^(p + n)` into model parameters `β ∈ ℝ^p` and initial
state `x₀ ∈ ℝ^n`. -/
def splitParam {p n : ℕ} (θ : EuclideanSpace ℝ (Fin (p + n))) :
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n) :=
  (WithLp.toLp 2 fun i ↦ θ (Fin.castAdd n i), WithLp.toLp 2 fun j ↦ θ (Fin.natAdd p j))

/-- Combine model parameters `β ∈ ℝ^p` and initial state `x₀ ∈ ℝ^n` into a full parameter vector
`θ ∈ ℝ^(p + n)`. -/
def joinParam {p n : ℕ} (β : EuclideanSpace ℝ (Fin p)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (p + n)) :=
  WithLp.toLp 2 (Fin.addCases β x₀)

theorem splitParam_def {p n : ℕ} (θ : EuclideanSpace ℝ (Fin (p + n))) :
    splitParam θ =
      (WithLp.toLp 2 fun i ↦ θ (Fin.castAdd n i), WithLp.toLp 2 fun j ↦ θ (Fin.natAdd p j)) :=
  rfl

theorem joinParam_def {p n : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    joinParam β x₀ = WithLp.toLp 2 (Fin.addCases β x₀) :=
  rfl

@[simp, grind =]
theorem joinParam_apply {p n : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : Fin (p + n)) :
    joinParam β x₀ k = Fin.addCases β x₀ k := rfl

@[simp, grind =]
theorem splitParam_fst_apply {p n : ℕ} (θ : EuclideanSpace ℝ (Fin (p + n))) (i : Fin p) :
    (splitParam θ).1 i = θ (Fin.castAdd n i) := rfl

@[simp, grind =]
theorem splitParam_snd_apply {p n : ℕ} (θ : EuclideanSpace ℝ (Fin (p + n))) (j : Fin n) :
    (splitParam θ).2 j = θ (Fin.natAdd p j) := rfl

@[simp]
theorem splitParam_joinParam {p n : ℕ} (β : EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    splitParam (joinParam β x₀) = (β, x₀) := by
  ext i <;> simp

@[simp]
theorem joinParam_splitParam {p n : ℕ} (θ : EuclideanSpace ℝ (Fin (p + n))) :
    joinParam (splitParam θ).1 (splitParam θ).2 = θ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Parametric ordinary differential equation system
`\boldsymbol{x}'(t, \boldsymbol{\theta}) = \boldsymbol{f}(\boldsymbol{x}(t), \boldsymbol{\beta})`,
`\boldsymbol{y}(t, \boldsymbol{\theta}) = \boldsymbol{g}(\boldsymbol{x}(t), \boldsymbol{\beta})`,
`\boldsymbol{x}(0) = \boldsymbol{x}_0` over admissible parameter set
`\Theta \subseteq \mathbb{R}^{p+n}`. -/
@[ext]
structure ParametricODEModel (p n m : ℕ) where
  /-- Right-hand side vector field `\boldsymbol{f}(\boldsymbol{x}, \boldsymbol{\beta})`. -/
  drift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)
  /-- Observation map `\boldsymbol{g}(\boldsymbol{x}, \boldsymbol{\beta})`. -/
  obs : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)
  /-- Admissible parameter space `\Theta \subseteq \mathbb{R}^{p+n}`. -/
  admissible : Set (EuclideanSpace ℝ (Fin (p + n)))

/-- Trajectory solution predicate for `M : ParametricODEModel p n m` at parameter `θ` on time
domain `I` containing `0`. -/
def ParametricODEModel.IsTrajectory {p n m : ℕ} (M : ParametricODEModel p n m)
    (θ : EuclideanSpace ℝ (Fin (p + n))) (I : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ∈ I ∧ x 0 = (splitParam θ).2 ∧
    ∀ t ∈ I, HasDerivWithinAt x (M.drift (x t) (splitParam θ).1) I t

theorem ParametricODEModel.isTrajectory_def {p n m : ℕ} (M : ParametricODEModel p n m)
    (θ : EuclideanSpace ℝ (Fin (p + n))) (I : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    M.IsTrajectory θ I x = (0 ∈ I ∧ x 0 = (splitParam θ).2 ∧
      ∀ t ∈ I, HasDerivWithinAt x (M.drift (x t) (splitParam θ).1) I t) := rfl

@[simp, grind =]
theorem ParametricODEModel.isTrajectory_iff {p n m : ℕ} (M : ParametricODEModel p n m)
    {θ : EuclideanSpace ℝ (Fin (p + n))} {I : Set ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    M.IsTrajectory θ I x ↔ (0 ∈ I ∧ x 0 = (splitParam θ).2 ∧
      ∀ t ∈ I, HasDerivWithinAt x (M.drift (x t) (splitParam θ).1) I t) := Iff.rfl

/-- Observable output `\boldsymbol{y}(t, \boldsymbol{\theta}) =
\boldsymbol{g}(\boldsymbol{x}(t), \boldsymbol{\beta})` along a state trajectory `x`. -/
def ParametricODEModel.outputAt {p n m : ℕ} (M : ParametricODEModel p n m)
    (θ : EuclideanSpace ℝ (Fin (p + n))) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  M.obs (x t) (splitParam θ).1

@[simp, grind =]
theorem ParametricODEModel.outputAt_apply {p n m : ℕ} (M : ParametricODEModel p n m)
    (θ : EuclideanSpace ℝ (Fin (p + n))) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    M.outputAt θ x t = M.obs (x t) (splitParam θ).1 := rfl

/-- Two parameter vectors `θ₁` and `θ₂` are observationally equivalent on time domain `I` if
all trajectories `x₁, x₂` starting from `θ₁, θ₂` produce identical observable outputs
`\boldsymbol{y}(t, \boldsymbol{\theta}_1) = \boldsymbol{y}(t, \boldsymbol{\theta}_2)` for
all `t ∈ I`. -/
def ParametricODEModel.IsObsEquivalentOn {p n m : ℕ} (M : ParametricODEModel p n m)
    (I : Set ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin (p + n))) : Prop :=
  ∀ x₁ x₂, M.IsTrajectory θ₁ I x₁ → M.IsTrajectory θ₂ I x₂ →
    ∀ t ∈ I, M.outputAt θ₁ x₁ t = M.outputAt θ₂ x₂ t

theorem ParametricODEModel.isObsEquivalentOn_def {p n m : ℕ} (M : ParametricODEModel p n m)
    (I : Set ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin (p + n))) :
    M.IsObsEquivalentOn I θ₁ θ₂ = (∀ x₁ x₂, M.IsTrajectory θ₁ I x₁ →
      M.IsTrajectory θ₂ I x₂ → ∀ t ∈ I, M.outputAt θ₁ x₁ t = M.outputAt θ₂ x₂ t) := rfl

@[simp, grind =]
theorem ParametricODEModel.isObsEquivalentOn_iff {p n m : ℕ} (M : ParametricODEModel p n m)
    {I : Set ℝ} {θ₁ θ₂ : EuclideanSpace ℝ (Fin (p + n))} :
    M.IsObsEquivalentOn I θ₁ θ₂ ↔ (∀ x₁ x₂, M.IsTrajectory θ₁ I x₁ →
      M.IsTrajectory θ₂ I x₂ → ∀ t ∈ I, M.outputAt θ₁ x₁ t = M.outputAt θ₂ x₂ t) := Iff.rfl

/-- A parameter coordinate `\theta_i` is **structurally globally identifiable** on `I` if for
Lebesgue-a.e. `\boldsymbol{\theta}^* \in \Theta`, every `\boldsymbol{\theta} \in \Theta`
observationally equivalent to `\boldsymbol{\theta}^*` satisfies `\theta_i = \theta_i^*`. -/
def IsStructurallyGloballyIdentifiableCoord {p n m : ℕ} (M : ParametricODEModel p n m)
    (I : Set ℝ) (i : Fin (p + n)) : Prop :=
  ∀ᵐ θStar ∂(volume.restrict M.admissible),
    ∀ θ ∈ M.admissible, M.IsObsEquivalentOn I θ θStar → θ i = θStar i

theorem isStructurallyGloballyIdentifiableCoord_def {p n m : ℕ} (M : ParametricODEModel p n m)
    (I : Set ℝ) (i : Fin (p + n)) :
    IsStructurallyGloballyIdentifiableCoord M I i =
      (∀ᵐ θStar ∂(volume.restrict M.admissible),
        ∀ θ ∈ M.admissible, M.IsObsEquivalentOn I θ θStar → θ i = θStar i) := rfl

@[simp, grind =]
theorem isStructurallyGloballyIdentifiableCoord_iff {p n m : ℕ} (M : ParametricODEModel p n m)
    {I : Set ℝ} {i : Fin (p + n)} :
    IsStructurallyGloballyIdentifiableCoord M I i ↔
      (∀ᵐ θStar ∂(volume.restrict M.admissible),
        ∀ θ ∈ M.admissible, M.IsObsEquivalentOn I θ θStar → θ i = θStar i) := Iff.rfl

/-- Full-vector **structural global identifiability**: for Lebesgue-a.e.
`\boldsymbol{\theta}^* \in \Theta`, observational equivalence implies
`\boldsymbol{\theta} = \boldsymbol{\theta}^*`. -/
def IsStructurallyGloballyIdentifiable {p n m : ℕ} (M : ParametricODEModel p n m)
    (I : Set ℝ) : Prop :=
  ∀ᵐ θStar ∂(volume.restrict M.admissible),
    ∀ θ ∈ M.admissible, M.IsObsEquivalentOn I θ θStar → θ = θStar

theorem isStructurallyGloballyIdentifiable_def {p n m : ℕ} (M : ParametricODEModel p n m)
    (I : Set ℝ) :
    IsStructurallyGloballyIdentifiable M I =
      (∀ᵐ θStar ∂(volume.restrict M.admissible),
        ∀ θ ∈ M.admissible, M.IsObsEquivalentOn I θ θStar → θ = θStar) := rfl

@[simp, grind =]
theorem isStructurallyGloballyIdentifiable_iff {p n m : ℕ} (M : ParametricODEModel p n m)
    {I : Set ℝ} :
    IsStructurallyGloballyIdentifiable M I ↔
      (∀ᵐ θStar ∂(volume.restrict M.admissible),
        ∀ θ ∈ M.admissible, M.IsObsEquivalentOn I θ θStar → θ = θStar) := Iff.rfl

/-- Full-vector structural global identifiability holds if and only if every coordinate
`\theta_i` is structurally globally identifiable. -/
theorem isStructurallyGloballyIdentifiable_iff_forall_coord {p n m : ℕ}
    (M : ParametricODEModel p n m) (I : Set ℝ) :
    IsStructurallyGloballyIdentifiable M I ↔
      ∀ i : Fin (p + n), IsStructurallyGloballyIdentifiableCoord M I i := by
  simp only [isStructurallyGloballyIdentifiable_iff, isStructurallyGloballyIdentifiableCoord_iff]
  rw [← ae_all_iff]
  refine ⟨fun h ↦ h.mono fun θStar hStar i θ hθ heq ↦ congrArg (fun v ↦ v i) (hStar θ hθ heq),
    fun h ↦ h.mono fun θStar hStar θ hθ heq ↦ ?_⟩
  ext i
  exact hStar i θ hθ heq

/-- A parameter coordinate `\theta_i` is **structurally locally non-identifiable** on `I` if for
Lebesgue-a.e. `\boldsymbol{\theta}^* \in \Theta`, there is no open neighborhood
`V` of `\boldsymbol{\theta}^*` on which observational equivalence implies `\theta_i = \theta_i^*`.
-/
def IsStructurallyNonIdentifiableCoord {p n m : ℕ} (M : ParametricODEModel p n m)
    (I : Set ℝ) (i : Fin (p + n)) : Prop :=
  ∀ᵐ θStar ∂(volume.restrict M.admissible),
    ¬ ∃ V : Set (EuclideanSpace ℝ (Fin (p + n))), IsOpen V ∧ θStar ∈ V ∧
      ∀ θ ∈ M.admissible ∩ V, M.IsObsEquivalentOn I θ θStar → θ i = θStar i

theorem isStructurallyNonIdentifiableCoord_def {p n m : ℕ} (M : ParametricODEModel p n m)
    (I : Set ℝ) (i : Fin (p + n)) :
    IsStructurallyNonIdentifiableCoord M I i =
      (∀ᵐ θStar ∂(volume.restrict M.admissible),
        ¬ ∃ V : Set (EuclideanSpace ℝ (Fin (p + n))), IsOpen V ∧ θStar ∈ V ∧
          ∀ θ ∈ M.admissible ∩ V, M.IsObsEquivalentOn I θ θStar → θ i = θStar i) := rfl

@[simp, grind =]
theorem isStructurallyNonIdentifiableCoord_iff {p n m : ℕ} (M : ParametricODEModel p n m)
    {I : Set ℝ} {i : Fin (p + n)} :
    IsStructurallyNonIdentifiableCoord M I i ↔
      (∀ᵐ θStar ∂(volume.restrict M.admissible),
        ¬ ∃ V : Set (EuclideanSpace ℝ (Fin (p + n))), IsOpen V ∧ θStar ∈ V ∧
          ∀ θ ∈ M.admissible ∩ V, M.IsObsEquivalentOn I θ θStar → θ i = θStar i) := Iff.rfl

/-- Sufficient geometric condition for structural local non-identifiability of coordinate `i`:
if every open neighborhood of `\boldsymbol{\theta}^*` contains an admissible point
`\boldsymbol{\theta} \in \Theta` that is observationally equivalent to `\boldsymbol{\theta}^*`
with `\theta_i \neq \theta_i^*`, then `\theta_i` is structurally non-identifiable. -/
theorem isStructurallyNonIdentifiableCoord_of_ae_exists_nearby {p n m : ℕ}
    (M : ParametricODEModel p n m) (I : Set ℝ) (i : Fin (p + n))
    (h : ∀ᵐ θStar ∂(volume.restrict M.admissible),
      ∀ V : Set (EuclideanSpace ℝ (Fin (p + n))), IsOpen V → θStar ∈ V →
        ∃ θ ∈ M.admissible ∩ V, M.IsObsEquivalentOn I θ θStar ∧ θ i ≠ θStar i) :
    IsStructurallyNonIdentifiableCoord M I i := by
  rw [isStructurallyNonIdentifiableCoord_iff]
  refine h.mono fun θStar hStar ⟨V, hVopen, hVmem, huniq⟩ ↦ ?_
  obtain ⟨θ, hθmem, heq, hne⟩ := hStar V hVopen hVmem
  exact hne (huniq θ hθmem heq)

end ODEModel

/-! ### 2. Rational Identifiable Combinations and Algebraic Level Sets -/

section RationalCombinations

/-- Rational mapping of identifiable parameter combinations
`\boldsymbol{\xi}(\boldsymbol{\theta}) = \boldsymbol{P}(\boldsymbol{\theta}) /
\boldsymbol{Q}(\boldsymbol{\theta})` from `\mathbb{R}^d` to `\mathbb{R}^q`. -/
@[ext]
structure RationalCombinationMap (d q : ℕ) where
  /-- Numerator multivariate polynomials `P_1, \dots, P_q`. -/
  num : Fin q → MvPolynomial (Fin d) ℝ
  /-- Denominator multivariate polynomials `Q_1, \dots, Q_q`. -/
  den : Fin q → MvPolynomial (Fin d) ℝ

/-- Evaluate a multivariate polynomial on `EuclideanSpace ℝ (Fin d)`. -/
def evalPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval (fun i ↦ θ i) P

theorem evalPoly_def {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    evalPoly P θ = MvPolynomial.eval (fun i ↦ θ i) P := rfl

@[simp, grind =]
theorem evalPoly_apply {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    evalPoly P θ = MvPolynomial.eval (fun i ↦ θ i) P := rfl

/-- Evaluation of the rational identifiable combination mapping
`\boldsymbol{\xi}(\boldsymbol{\theta})` with coordinatewise quotient
`P_j(\boldsymbol{\theta}) / Q_j(\boldsymbol{\theta})`. -/
def RationalCombinationMap.eval {d q : ℕ} (ξ : RationalCombinationMap d q)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun j ↦ evalPoly (ξ.num j) θ / evalPoly (ξ.den j) θ

theorem RationalCombinationMap.eval_def {d q : ℕ} (ξ : RationalCombinationMap d q)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ξ.eval θ = WithLp.toLp 2 fun j ↦ evalPoly (ξ.num j) θ / evalPoly (ξ.den j) θ := rfl

@[simp, grind =]
theorem RationalCombinationMap.eval_apply {d q : ℕ} (ξ : RationalCombinationMap d q)
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin q) :
    ξ.eval θ j = evalPoly (ξ.num j) θ / evalPoly (ξ.den j) θ := rfl

/-- Regular domain `\Theta_{\mathrm{reg}} = \{\boldsymbol{\theta} \in \mathbb{R}^d :
\forall j, Q_j(\boldsymbol{\theta}) \neq 0\}` where all rational denominators are nonzero. -/
def RationalCombinationMap.regularDomain {d q : ℕ} (ξ : RationalCombinationMap d q) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | ∀ j : Fin q, evalPoly (ξ.den j) θ ≠ 0}

theorem RationalCombinationMap.regularDomain_def {d q : ℕ} (ξ : RationalCombinationMap d q) :
    ξ.regularDomain = {θ | ∀ j : Fin q, evalPoly (ξ.den j) θ ≠ 0} := rfl

@[simp, grind =]
theorem RationalCombinationMap.mem_regularDomain_iff {d q : ℕ} (ξ : RationalCombinationMap d q)
    {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ ξ.regularDomain ↔ ∀ j : Fin q, evalPoly (ξ.den j) θ ≠ 0 := Iff.rfl

/-- Observationally equivalent level set `\mathcal{M}_{\boldsymbol{c}} :=
\{\boldsymbol{\theta} \in \Theta : \boldsymbol{\xi}(\boldsymbol{\theta}) = \boldsymbol{c}\}`. -/
def identifiableLevelSet {d q : ℕ} (ξ : RationalCombinationMap d q)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin q)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {θ ∈ Θ | ξ.eval θ = c}

theorem identifiableLevelSet_def {d q : ℕ} (ξ : RationalCombinationMap d q)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin q)) :
    identifiableLevelSet ξ Θ c = {θ ∈ Θ | ξ.eval θ = c} := rfl

@[simp, grind =]
theorem mem_identifiableLevelSet_iff {d q : ℕ} (ξ : RationalCombinationMap d q)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin q)}
    {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ identifiableLevelSet ξ Θ c ↔ θ ∈ Θ ∧ ξ.eval θ = c := Iff.rfl

/-- Clearing-denominators polynomial map
`\boldsymbol{F}_{\boldsymbol{c}}(\boldsymbol{\theta}) :=
\boldsymbol{P}(\boldsymbol{\theta}) - \boldsymbol{c}\,\boldsymbol{Q}(\boldsymbol{\theta})`. -/
def levelSetPoly {d q : ℕ} (ξ : RationalCombinationMap d q) (c : EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun j ↦ evalPoly (ξ.num j) θ - c j * evalPoly (ξ.den j) θ

theorem levelSetPoly_def {d q : ℕ} (ξ : RationalCombinationMap d q) (c : EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin d)) :
    levelSetPoly ξ c θ =
      WithLp.toLp 2 fun j ↦ evalPoly (ξ.num j) θ - c j * evalPoly (ξ.den j) θ := rfl

@[simp, grind =]
theorem levelSetPoly_apply {d q : ℕ} (ξ : RationalCombinationMap d q)
    (c : EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin d)) (j : Fin q) :
    levelSetPoly ξ c θ j = evalPoly (ξ.num j) θ - c j * evalPoly (ξ.den j) θ := rfl

/-- On the regular domain where all denominators `Q_j(\boldsymbol{\theta})` are nonzero,
`\boldsymbol{\theta} \in \mathcal{M}_{\boldsymbol{c}}` is equivalent to
`\boldsymbol{F}_{\boldsymbol{c}}(\boldsymbol{\theta}) = 0` (`\eqref{eq:poly}`). -/
theorem mem_identifiableLevelSet_iff_levelSetPoly_eq_zero {d q : ℕ}
    (ξ : RationalCombinationMap d q) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin q)) {θ : EuclideanSpace ℝ (Fin d)}
    (hreg : θ ∈ ξ.regularDomain) :
    θ ∈ identifiableLevelSet ξ Θ c ↔ θ ∈ Θ ∧ levelSetPoly ξ c θ = 0 := by
  rw [mem_identifiableLevelSet_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [PiLp.ext_iff, PiLp.ext_iff]
  refine forall_congr' fun j ↦ ?_
  have hQ : evalPoly (ξ.den j) θ ≠ 0 := hreg j
  simp only [RationalCombinationMap.eval_apply, levelSetPoly_apply, PiLp.zero_apply]
  rw [div_eq_iff hQ, sub_eq_zero]

/-- Smoothness of multivariate polynomial evaluation on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_evalPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ⊤ (evalPoly P) := by
  have hcont : ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ MvPolynomial.eval x P) := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      simpa using (contDiff_const (c := a) : ContDiff ℝ ⊤ (fun _ : Fin d → ℝ ↦ a))
    | add p q hp hq =>
      simpa [map_add] using hp.add hq
    | mul_X p i hp =>
      have hproj : ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ x i) :=
        contDiff_pi.mp contDiff_id i
      simpa [map_mul, MvPolynomial.eval_X] using hp.mul hproj
  have hlin : ContDiff ℝ ⊤ (fun θ : EuclideanSpace ℝ (Fin d) ↦ (fun i ↦ θ i)) := by
    rw [contDiff_pi]
    intro i
    exact contDiff_piLp_apply (𝕜 := ℝ) (n := ⊤) (p := 2) (E := fun _ : Fin d ↦ ℝ)
  exact hcont.comp hlin

/-- The regular domain `\{\boldsymbol{\theta} : \forall j, Q_j(\boldsymbol{\theta}) \neq 0\}`
is open in `\mathbb{R}^d`. -/
theorem isOpen_regularDomain {d q : ℕ} (ξ : RationalCombinationMap d q) :
    IsOpen ξ.regularDomain := by
  have heq : ξ.regularDomain = ⋂ j : Fin q, {θ | evalPoly (ξ.den j) θ ≠ 0} := by
    ext θ; simp
  rw [heq]
  refine isOpen_iInter_of_finite fun j ↦ ?_
  exact (contDiff_evalPoly (ξ.den j)).continuous.isOpen_preimage _ isOpen_ne

/-- If every denominator polynomial `Q_j` is nonzero in `MvPolynomial (Fin d) ℝ`, then the
denominator zero locus has Lebesgue measure zero (`\eqref{eq:xi}`). -/
theorem volume_compl_regularDomain_eq_zero {d q : ℕ} (ξ : RationalCombinationMap d q)
    (hQ : ∀ j : Fin q, ξ.den j ≠ 0) :
    volume (ξ.regularDomainᶜ) = 0 := by
  have hsub : ξ.regularDomainᶜ ⊆ ⋃ j : Fin q, {θ : EuclideanSpace ℝ (Fin d) |
      evalPoly (ξ.den j) θ = 0} := by
    intro θ hθ
    simp only [mem_compl_iff, RationalCombinationMap.mem_regularDomain_iff, not_forall,
      not_not] at hθ
    exact mem_iUnion.mpr hθ
  refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
  have hvol : (volume : Measure (Fin d → ℝ)).map (MeasurableEquiv.toLp 2 (Fin d → ℝ)) = volume :=
    (PiLp.volume_preserving_toLp (Fin d)).map_eq
  rw [← hvol, MeasurableEquiv.map_apply]
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ⁻¹'
      {θ : EuclideanSpace ℝ (Fin d) | evalPoly (ξ.den j) θ = 0} =
      {x : Fin d → ℝ | MvPolynomial.eval x (ξ.den j) = 0} := by
    ext x; rfl
  rw [hpre]
  exact MvPolynomial.volume_setOfPred_eval_eq_zero (ξ.den j) (hQ j)

/-- Smoothness (`ContDiff ℝ ⊤`) of the clearing-denominators polynomial map
`\boldsymbol{F}_{\boldsymbol{c}}`. -/
theorem contDiff_levelSetPoly {d q : ℕ} (ξ : RationalCombinationMap d q)
    (c : EuclideanSpace ℝ (Fin q)) :
    ContDiff ℝ ⊤ (levelSetPoly ξ c) := by
  rw [contDiff_piLp]
  intro j
  have heq : (fun x ↦ levelSetPoly ξ c x j) =
      fun x ↦ evalPoly (ξ.num j) x - c j * evalPoly (ξ.den j) x := by
    ext x; simp
  rw [heq]
  exact (contDiff_evalPoly (ξ.num j)).sub (contDiff_const.mul (contDiff_evalPoly (ξ.den j)))

/-- Smoothness (`ContDiffOn ℝ ⊤`) of the rational map `\boldsymbol{\xi}` on its regular domain. -/
theorem contDiffOn_eval {d q : ℕ} (ξ : RationalCombinationMap d q) :
    ContDiffOn ℝ ⊤ ξ.eval ξ.regularDomain := by
  intro θ hθ
  rw [contDiffWithinAt_piLp]
  intro j
  have heq : (fun x ↦ ξ.eval x j) = fun x ↦ evalPoly (ξ.num j) x / evalPoly (ξ.den j) x := by
    ext x; simp
  rw [heq]
  exact ((contDiff_evalPoly (ξ.num j)).contDiffAt.div
    (contDiff_evalPoly (ξ.den j)).contDiffAt (hθ j)).contDiffWithinAt

/-- Quotient-rule Jacobian formula for `fderiv ℝ ξ.eval θ` on the regular domain
(`\eqref{eq:dxi}`). -/
theorem fderiv_eval_apply {d q : ℕ} (ξ : RationalCombinationMap d q)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ ξ.regularDomain)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin q) :
    fderiv ℝ ξ.eval θ v j =
      (fderiv ℝ (evalPoly (ξ.num j)) θ v * evalPoly (ξ.den j) θ -
        evalPoly (ξ.num j) θ * fderiv ℝ (evalPoly (ξ.den j)) θ v) /
      (evalPoly (ξ.den j) θ) ^ 2 := by
  have hdiv : ∀ k : Fin q,
      HasFDerivAt (fun x ↦ evalPoly (ξ.num k) x / evalPoly (ξ.den k) x)
        (((evalPoly (ξ.den k) θ)⁻¹ • fderiv ℝ (evalPoly (ξ.num k)) θ -
          (evalPoly (ξ.num k) θ / (evalPoly (ξ.den k) θ) ^ 2) •
            fderiv ℝ (evalPoly (ξ.den k)) θ)) θ := by
    intro k
    have hnum := ((contDiff_evalPoly (ξ.num k)).differentiable (by simp) θ).hasFDerivAt
    have hden := ((contDiff_evalPoly (ξ.den k)).differentiable (by simp) θ).hasFDerivAt
    have hinv : HasFDerivAt (fun x ↦ (evalPoly (ξ.den k) x)⁻¹)
        (-((evalPoly (ξ.den k) θ ^ 2)⁻¹) • fderiv ℝ (evalPoly (ξ.den k)) θ) θ := by
      have hcomp := (hasFDerivAt_inv (hθ k)).comp θ hden
      have hlin : -((evalPoly (ξ.den k) θ ^ 2)⁻¹) • fderiv ℝ (evalPoly (ξ.den k)) θ =
          ContinuousLinearMap.toSpanSingleton ℝ (-(evalPoly (ξ.den k) θ ^ 2)⁻¹) ∘L
            fderiv ℝ (evalPoly (ξ.den k)) θ := by
        ext w
        simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
      rw [hlin]
      exact hcomp
    convert hnum.mul hinv using 1
    · ext x; simp [div_eq_mul_inv]
    · ext w
      have hQ : evalPoly (ξ.den k) θ ≠ 0 := hθ k
      simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      field_simp [hQ]
      ring
  have hpi : HasFDerivAt
      (fun x ↦ fun k : Fin q ↦ evalPoly (ξ.num k) x / evalPoly (ξ.den k) x)
      (ContinuousLinearMap.pi fun k ↦
        ((evalPoly (ξ.den k) θ)⁻¹ • fderiv ℝ (evalPoly (ξ.num k)) θ -
          (evalPoly (ξ.num k) θ / (evalPoly (ξ.den k) θ) ^ 2) •
            fderiv ℝ (evalPoly (ξ.den k)) θ)) θ :=
    hasFDerivAt_pi.mpr hdiv
  have hfull : HasFDerivAt ξ.eval
      ((WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦
          ((evalPoly (ξ.den k) θ)⁻¹ • fderiv ℝ (evalPoly (ξ.num k)) θ -
            (evalPoly (ξ.num k) θ / (evalPoly (ξ.den k) θ) ^ 2) •
              fderiv ℝ (evalPoly (ξ.den k)) θ))) θ :=
    (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp θ hpi
  rw [hfull.fderiv]
  have hQ : evalPoly (ξ.den j) θ ≠ 0 := hθ j
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.coe_coe, ContinuousLinearMap.coe_pi', _root_.sub_apply, _root_.smul_apply,
    smul_eq_mul]
  change (evalPoly (ξ.den j) θ)⁻¹ * fderiv ℝ (evalPoly (ξ.num j)) θ v -
      evalPoly (ξ.num j) θ / evalPoly (ξ.den j) θ ^ 2 *
        fderiv ℝ (evalPoly (ξ.den j)) θ v = _
  field_simp [hQ]

/-- Derivative of `levelSetPoly ξ c` in terms of `fderiv ℝ ξ.eval θ` on
`\mathcal{M}_{\boldsymbol{c}}` (`\eqref{eq:poly}` Jacobian relation
`D\boldsymbol{F}_{\boldsymbol{c}}(\boldsymbol{\theta}) =
\mathrm{diag}(\boldsymbol{Q}(\boldsymbol{\theta})) D\boldsymbol{\xi}(\boldsymbol{\theta})`).
-/
theorem fderiv_levelSetPoly_apply_of_mem {d q : ℕ} (ξ : RationalCombinationMap d q)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin q)}
    {θ : EuclideanSpace ℝ (Fin d)} (hmem : θ ∈ identifiableLevelSet ξ Θ c)
    (hreg : θ ∈ ξ.regularDomain) (v : EuclideanSpace ℝ (Fin d)) (j : Fin q) :
    fderiv ℝ (levelSetPoly ξ c) θ v j = evalPoly (ξ.den j) θ * fderiv ℝ ξ.eval θ v j := by
  have hc : evalPoly (ξ.num j) θ / evalPoly (ξ.den j) θ = c j := by
    simpa [RationalCombinationMap.eval_apply] using congrArg (fun u ↦ u j) hmem.2
  have hQ : evalPoly (ξ.den j) θ ≠ 0 := hreg j
  have hpi : HasFDerivAt
      (fun x ↦ fun k : Fin q ↦ evalPoly (ξ.num k) x - c k * evalPoly (ξ.den k) x)
      (ContinuousLinearMap.pi fun k ↦
        fderiv ℝ (evalPoly (ξ.num k)) θ - c k • fderiv ℝ (evalPoly (ξ.den k)) θ) θ := by
    rw [hasFDerivAt_pi]
    intro k
    exact ((contDiff_evalPoly (ξ.num k)).differentiable (by simp) θ).hasFDerivAt.sub
      (((contDiff_evalPoly (ξ.den k)).differentiable (by simp) θ).hasFDerivAt.const_smul (c k))
  have hfull : HasFDerivAt (levelSetPoly ξ c)
      ((WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦
          fderiv ℝ (evalPoly (ξ.num k)) θ - c k • fderiv ℝ (evalPoly (ξ.den k)) θ)) θ :=
    (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp θ hpi
  rw [hfull.fderiv, fderiv_eval_apply ξ hreg v j]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.coe_coe, ContinuousLinearMap.coe_pi']
  change (fderiv ℝ (evalPoly (ξ.num j)) θ v - c j * fderiv ℝ (evalPoly (ξ.den j)) θ v) = _
  rw [← hc]
  field_simp [hQ]

end RationalCombinations

/-! ### 3. Coarea Jacobian and Posterior Disintegration (`\eqref{eq:pic}`–`\eqref{eq:decom}`) -/

section CoareaDisintegration

/-- Coarea Jacobian `J_f(\boldsymbol{\theta}) := \sqrt{\det(Df(\boldsymbol{\theta})
Df(\boldsymbol{\theta})^\top)}`, realized via `LinearMap.normDet` of the adjoint derivative. -/
def coareaJacobian {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) (θ : E) : ℝ :=
  (fderiv ℝ f θ).adjoint.normDet

theorem coareaJacobian_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) (θ : E) :
    coareaJacobian f θ = (fderiv ℝ f θ).adjoint.normDet := rfl

@[simp, grind =]
theorem coareaJacobian_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) (θ : E) :
    coareaJacobian f θ = (fderiv ℝ f θ).adjoint.normDet := rfl

theorem coareaJacobian_nonneg {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) (θ : E) :
    0 ≤ coareaJacobian f θ :=
  LinearMap.normDet_nonneg _

theorem coareaJacobian_pos_iff_surjective {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (f : E → F) (θ : E) :
    0 < coareaJacobian f θ ↔ Function.Surjective (fderiv ℝ f θ) :=
  LinearMap.normDet_adjoint_pos_iff

/-- Squared coarea Jacobian equals `\det(Df(\boldsymbol{\theta}) \circ
Df(\boldsymbol{\theta})^\top)`. -/
theorem coareaJacobian_sq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) (θ : E) :
    coareaJacobian f θ ^ 2 =
      LinearMap.det ((fderiv ℝ f θ).toLinearMap.comp (fderiv ℝ f θ).adjoint.toLinearMap) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [coareaJacobian_apply]
  have hsq : (((fderiv ℝ f θ).adjoint : F →L[ℝ] E).normDet) ^ 2 =
      (((fderiv ℝ f θ).adjoint).adjoint ∘L (fderiv ℝ f θ).adjoint).det :=
    ContinuousLinearMap.normDet_sq (fderiv ℝ f θ).adjoint
  simpa [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.det] using hsq

/-- Unnormalized Bayesian posterior density
`\tilde{\pi}(\boldsymbol{\theta}) = \mathbf{1}_{\boldsymbol{\theta} \in \Theta}
L(\boldsymbol{\theta}; D) p_0(\boldsymbol{\theta})` (`\eqref{eq:prior}`). -/
def unnormalizedPosterior {E : Type*} (likelihood prior₀ : E → ℝ) (Θ : Set E) (θ : E) : ℝ :=
  Θ.indicator (fun x ↦ likelihood x * prior₀ x) θ

theorem unnormalizedPosterior_def {E : Type*} (likelihood prior₀ : E → ℝ) (Θ : Set E) (θ : E) :
    unnormalizedPosterior likelihood prior₀ Θ θ =
      Θ.indicator (fun x ↦ likelihood x * prior₀ x) θ := rfl

@[simp, grind =]
theorem unnormalizedPosterior_apply {E : Type*} (likelihood prior₀ : E → ℝ) (Θ : Set E) (θ : E) :
    unnormalizedPosterior likelihood prior₀ Θ θ =
      Θ.indicator (fun x ↦ likelihood x * prior₀ x) θ := rfl

/-- Marginal posterior density `\pi_{\mathcal{C}}(\boldsymbol{c}) =
\int_{\mathcal{M}_{\boldsymbol{c}}} \frac{\pi(\boldsymbol{\theta})}{J_f(\boldsymbol{\theta})}
\,\mathrm{d}\mathcal{H}^{d-q}(\boldsymbol{\theta})` (`\eqref{eq:pic}`). -/
def marginalPosteriorDensity {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (f : E → F) (π : E → ℝ) (Θ : Set E)
    (c : F) : ℝ :=
  ∫ θ in Θ ∩ f ⁻¹' {c}, π θ / coareaJacobian f θ ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F]

theorem marginalPosteriorDensity_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (f : E → F) (π : E → ℝ) (Θ : Set E)
    (c : F) :
    marginalPosteriorDensity f π Θ c =
      ∫ θ in Θ ∩ f ⁻¹' {c},
        π θ / coareaJacobian f θ ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] := rfl

/-- Conditional posterior density `\pi(\boldsymbol{\theta} \mid \boldsymbol{c}) =
\frac{\pi(\boldsymbol{\theta}) / J_f(\boldsymbol{\theta})}{\pi_{\mathcal{C}}(\boldsymbol{c})}`
on `\mathcal{M}_{\boldsymbol{c}}` (`\eqref{eq:picond}`). -/
def conditionalPosteriorDensity {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (f : E → F) (π : E → ℝ) (Θ : Set E)
    (c : F) (θ : E) : ℝ :=
  (π θ / coareaJacobian f θ) / marginalPosteriorDensity f π Θ c

theorem conditionalPosteriorDensity_def {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (f : E → F)
    (π : E → ℝ) (Θ : Set E) (c : F) (θ : E) :
    conditionalPosteriorDensity f π Θ c θ =
      (π θ / coareaJacobian f θ) / marginalPosteriorDensity f π Θ c := rfl

@[simp, grind =]
theorem conditionalPosteriorDensity_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (f : E → F)
    (π : E → ℝ) (Θ : Set E) (c : F) (θ : E) :
    conditionalPosteriorDensity f π Θ c θ =
      (π θ / coareaJacobian f θ) / marginalPosteriorDensity f π Θ c := rfl

/-- Pointwise posterior density decomposition `\pi(\boldsymbol{\theta}) / J_f(\boldsymbol{\theta})
= \pi_{\mathcal{C}}(\boldsymbol{c})\,\pi(\boldsymbol{\theta} \mid \boldsymbol{c})`
whenever `\pi_{\mathcal{C}}(\boldsymbol{c}) \neq 0` (`\eqref{eq:decom}`). -/
theorem div_coareaJacobian_eq_marginal_mul_conditional {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (f : E → F)
    (π : E → ℝ) (Θ : Set E) {c : F} (hc : marginalPosteriorDensity f π Θ c ≠ 0) (θ : E) :
    π θ / coareaJacobian f θ =
      marginalPosteriorDensity f π Θ c * conditionalPosteriorDensity f π Θ c θ := by
  rw [conditionalPosteriorDensity_apply, mul_div_cancel₀ _ hc]

/-- Coarea disintegration in `ℝ≥0∞` for nonnegative measurable functions along fibers of a
submersion (`\eqref{eq:pic}`). -/
theorem lintegral_eq_lintegral_fiber_div_coareaJacobian {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] {f : E → F} {s : Set E} (hs : NullMeasurableSet s volume)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hsurj : ∀ x ∈ s, Surjective (fderiv ℝ f x))
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in s, g x =
      ∫⁻ y, ∫⁻ x in s ∩ f ⁻¹' {y},
        g x / ENNReal.ofReal (coareaJacobian f x)
          ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] := by
  have hJ_meas : Measurable fun x ↦ ENNReal.ofReal (coareaJacobian f x) :=
    ENNReal.measurable_ofReal.comp (ContinuousLinearMap.continuous_normDet.measurable.comp
      (ContinuousLinearMap.adjoint.continuous.measurable.comp (measurable_fderiv ℝ f)))
  have hco := lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber hs hd hsurj
    (hg.div hJ_meas)
  have hlhs : ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).adjoint.normDet *
      (g x / ENNReal.ofReal (coareaJacobian f x)) = ∫⁻ x in s, g x := by
    refine setLIntegral_congr_fun_ae₀ hs (ae_of_all _ fun x hx ↦ ?_)
    have hpos : 0 < coareaJacobian f x := (coareaJacobian_pos_iff_surjective f x).mpr (hsurj x hx)
    have hJ_ne0 : ENNReal.ofReal (coareaJacobian f x) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    rw [← coareaJacobian_apply, ENNReal.mul_div_cancel hJ_ne0 ENNReal.ofReal_ne_top]
  exact hlhs.symm.trans hco

/-- Coarea marginal density identity in `ℝ≥0∞`: for an integrable nonnegative density `\pi` on
a measurable set `\Theta`, `\int_\Theta \pi(\boldsymbol{\theta})\,\mathrm{d}\boldsymbol{\theta} =
\int_{\mathcal{C}} \pi_{\mathcal{C}}(\boldsymbol{c})\,\mathrm{d}\boldsymbol{c}` (`\eqref{eq:pic}`).
-/
theorem lintegral_posterior_eq_lintegral_marginal {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] {f : E → F} {Θ : Set E} (hΘ : MeasurableSet Θ)
    (hd : ∀ x ∈ Θ, DifferentiableAt ℝ f x) (hsurj : ∀ x ∈ Θ, Surjective (fderiv ℝ f x))
    {π : E → ℝ} (hπ_meas : Measurable π) (hπ_nn : ∀ x ∈ Θ, 0 ≤ π x)
    (hπ_int : IntegrableOn π Θ volume) (hf_meas : Measurable f) :
    ∫⁻ x in Θ, ENNReal.ofReal (π x) =
      ∫⁻ c, ENNReal.ofReal (marginalPosteriorDensity f π Θ c) := by
  have hco := lintegral_eq_lintegral_fiber_div_coareaJacobian hΘ.nullMeasurableSet hd hsurj
    hπ_meas.ennreal_ofReal
  have htot_lt : (∫⁻ x in Θ, ENNReal.ofReal (π x)) < ∞ := by
    refine (lintegral_mono_ae (ae_restrict_of_forall_mem hΘ fun x hx ↦ ?_)).trans_lt
      hπ_int.hasFiniteIntegral
    simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hπ_nn x hx)]
  have hmeas_div : Measurable fun x ↦ π x / coareaJacobian f x :=
    hπ_meas.div (ContinuousLinearMap.continuous_normDet.measurable.comp
      (ContinuousLinearMap.adjoint.continuous.measurable.comp (measurable_fderiv ℝ f)))
  have hae_lt : ∀ᵐ c,
      (∫⁻ x in Θ ∩ f ⁻¹' {c}, ENNReal.ofReal (π x) / ENNReal.ofReal (coareaJacobian f x)
        ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F]) < ∞ := by
    refine ae_lt_top' ?_ (by rw [← hco]; exact htot_lt.ne)
    exact aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt volume hΘ.nullMeasurableSet
      (fun x hx ↦ (hd x hx).hasFDerivAt.hasFDerivWithinAt)
      (hπ_meas.ennreal_ofReal.div (ENNReal.measurable_ofReal.comp
        (ContinuousLinearMap.continuous_normDet.measurable.comp
          (ContinuousLinearMap.adjoint.continuous.measurable.comp (measurable_fderiv ℝ f)))))
  rw [hco]
  refine lintegral_congr_ae (hae_lt.mono fun c hc_lt ↦ ?_)
  have hset : MeasurableSet (Θ ∩ f ⁻¹' {c}) := hΘ.inter (hf_meas (measurableSet_singleton c))
  have hfiber : ∫⁻ x in Θ ∩ f ⁻¹' {c}, ENNReal.ofReal (π x) / ENNReal.ofReal (coareaJacobian f x)
      ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] =
      ∫⁻ x in Θ ∩ f ⁻¹' {c}, ENNReal.ofReal (π x / coareaJacobian f x)
        ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] := by
    refine setLIntegral_congr_fun hset fun x hx ↦ ?_
    have hpos : 0 < coareaJacobian f x := (coareaJacobian_pos_iff_surjective f x).mpr (hsurj x hx.1)
    exact (ENNReal.ofReal_div_of_pos hpos).symm
  have hfib_lt : (∫⁻ x in Θ ∩ f ⁻¹' {c}, ENNReal.ofReal (π x / coareaJacobian f x)
      ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F]) < ∞ := hfiber ▸ hc_lt
  have hfib_int : IntegrableOn (fun x ↦ π x / coareaJacobian f x) (Θ ∩ f ⁻¹' {c})
      μHE[Module.finrank ℝ E - Module.finrank ℝ F] := by
    refine ⟨hmeas_div.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_mono_ae (ae_restrict_of_forall_mem hset fun x hx ↦ ?_)).trans_lt hfib_lt
    have hnn : 0 ≤ π x / coareaJacobian f x := div_nonneg (hπ_nn x hx.1) (coareaJacobian_nonneg f x)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
  have heq_real : ∫⁻ x in Θ ∩ f ⁻¹' {c}, ENNReal.ofReal (π x / coareaJacobian f x)
      ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] =
      ENNReal.ofReal (marginalPosteriorDensity f π Θ c) := by
    rw [marginalPosteriorDensity_def]
    exact (ofReal_integral_eq_lintegral_ofReal hfib_int
      (ae_restrict_of_forall_mem hset fun x hx ↦
        div_nonneg (hπ_nn x hx.1) (coareaJacobian_nonneg f x))).symm
  exact hfiber.trans heq_real

end CoareaDisintegration

end Papers.arxiv_2607_13243
