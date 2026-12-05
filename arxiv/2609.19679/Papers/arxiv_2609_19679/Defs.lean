module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Y. Zhong, "Contact Large Deviations of
   Stochastic Vector Bundles", arXiv:2609.19679 (v1), https://arxiv.org/abs/2609.19679. Original
   paper copyright (c) 2026 D. Y. Zhong, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Analysis.Viscosity.HamiltonJacobi
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Contact.Standard

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Contact Large Deviations of Stochastic Vector Bundles

Shared geometric, PDE, variational, and probabilistic definitions on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers for `arXiv:2609.19679v1`.

## Main declarations

- **Contact geometry & Hamilton–Jacobi structures**: `contactOneForm`, `contactVectorField`,
  `contactPoissonBracket`, `eulerOp`, `constraintOp`, `constraintLagrangian`, `constraintAction`,
  `legendrianSection`, `IsTimeDepHJSubsolutionOn`, `IsTimeDepHJSupersolutionOn`,
  `IsTimeDepHJSolutionOn`.
- **Contact potential construction**: `IsPhiHomogeneous`, `truncatedPotential`,
  `consistencyBracketTerm`, `consistencyTerm`, `materialDeriv`, `matrixMaterialDeriv`,
  `driftJacobian`, `quadContactPotential`, `rankOneOuter`, `levelSetProjector`, `reducedJacobian`,
  `rotationalCompensator`, `spatialDivergence`, `contractionRate`, `zeroOrderPotential`,
  `stochasticCoupling`.
- **Path measure, action, tilted SCGF & fluctuation duality**: `StandingAssumptions`,
  `charVelocity`, `posSemidefPseudoDet`, `stepNormalization`, `stepKernel`, `stepMeasure`,
  `discretePathWeight`, `discreteTransitionWeight`, `contactPathDensity`, `contactPathMeasure`,
  `velocityConstraintDensity`, `IsAdmissiblePathOn`, `pathAction`, `intervalTwoPointAction`,
  `twoPointAction`, `controlValueFunction`, `endpointDensity`, `logDensityGrad`,
  `entropyProdRate`, `tiltedContactPotential`, `statZeroOrderPotential`, `statTiltedPotential`,
  `tiltedHJBOperator`, `normalizedSCGF`, `timeReversalInvolution`, `reversedDrift`,
  `reversedContactPotential`, `reversedTiltedPotential`, `reversedTiltedHJBOperator`.

## Source correspondence

- `CLDT-theory-2026-09-14-ver-2.4.tex` (`arXiv:2609.19679v1`):
  - Definition 2.1, Eqs. (2.4), (2.5), (2.9): `contactOneForm`, `contactVectorField`,
    `contactPoissonBracket`, `constraintLagrangian`, `constraintAction`, `legendrianSection`.
  - Remark 2.4: `IsTimeDepHJSubsolutionOn`, `IsTimeDepHJSupersolutionOn`,
    `IsTimeDepHJSolutionOn`.
  - Definition 3.1, Definition 3.2, Proposition 3.3, Proposition 3.5: `eulerOp`, `constraintOp`,
    `IsPhiHomogeneous`, `truncatedPotential`, `consistencyBracketTerm`, `consistencyTerm`,
    `materialDeriv`, `driftJacobian`, `quadContactPotential`, `levelSetProjector`,
    `reducedJacobian`, `rotationalCompensator`, `spatialDivergence`, `contractionRate`,
    `zeroOrderPotential`, `stochasticCoupling`.
  - Assumption 4.1, Definition 4.4, Definition 4.7, Sections 4.3–4.4:
    `StandingAssumptions`, `charVelocity`, `posSemidefPseudoDet`, `stepNormalization`,
    `stepKernel`, `stepMeasure`, `discretePathWeight`, `velocityConstraintDensity`, `pathAction`,
    `twoPointAction`, `endpointDensity`, `logDensityGrad`, `entropyProdRate`,
    `tiltedContactPotential`, `tiltedHJBOperator`, `normalizedSCGF`, `timeReversalInvolution`,
    `reversedDrift`, `reversedContactPotential`, `reversedTiltedPotential`.

## Formalization notes

None in definitions; downstream repairs and explicit counterexamples are documented in
`Papers/arxiv_2609_19679/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19679

open MeasureTheory Filter Topology Set Real InnerProductSpace
open scoped ENNReal NNReal Matrix

/-! ### Section 2: Contact 1-form, dynamics, constraint operator, and viscosity HJ -/

/-- The **contact 1-form** $\Theta = H(t, y, \phi)\,dt - \langle \phi, dy\rangle$ on the extended
phase space $\mathbb{R} \times E \times E$ with coordinates $(t, y, \phi)$, modeled as a continuous
alternating 1-form. -/
def contactOneForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : ℝ → E → E → ℝ) (p : ℝ × E × E) :
    (ℝ × E × E) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × E × E) ℝ (0 : Fin 1)
    (H p.1 p.2.1 p.2.2 • ContinuousLinearMap.fst ℝ ℝ (E × E) -
      (innerSL ℝ p.2.2).comp
        ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))))

theorem contactOneForm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : ℝ → E → E → ℝ) (p : ℝ × E × E) :
    contactOneForm H p =
      ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × E × E) ℝ (0 : Fin 1)
        (H p.1 p.2.1 p.2.2 • ContinuousLinearMap.fst ℝ ℝ (E × E) -
          (innerSL ℝ p.2.2).comp
            ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E)))) := by
  rfl

@[simp]
theorem contactOneForm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : ℝ → E → E → ℝ) (p : ℝ × E × E) (v : Fin 1 → ℝ × E × E) :
    contactOneForm H p v = H p.1 p.2.1 p.2.2 * (v 0).1 - ⟪p.2.2, (v 0).2.1⟫_ℝ := by
  simp [contactOneForm]

/-- The **contact dynamical vector field** $X_H(t, y, \phi) = (1, \nabla_\phi H, -\nabla_y H)$ on
$\mathbb{R} \times E \times E$. -/
def contactVectorField {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : ℝ → E → E → ℝ) (p : ℝ × E × E) : ℝ × E × E :=
  (1, gradient (fun φ ↦ H p.1 p.2.1 φ) p.2.2, -gradient (fun y ↦ H p.1 y p.2.2) p.2.1)

theorem contactVectorField_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : ℝ → E → E → ℝ) (p : ℝ × E × E) :
    contactVectorField H p =
      (1, gradient (fun φ ↦ H p.1 p.2.1 φ) p.2.2, -gradient (fun y ↦ H p.1 y p.2.2) p.2.1) := by
  rfl

@[simp]
theorem contactVectorField_fst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : ℝ → E → E → ℝ) (p : ℝ × E × E) :
    (contactVectorField H p).1 = 1 := by
  rfl

@[simp]
theorem contactVectorField_snd_fst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : ℝ → E → E → ℝ) (p : ℝ × E × E) :
    (contactVectorField H p).2.1 = gradient (fun φ ↦ H p.1 p.2.1 φ) p.2.2 := by
  rfl

@[simp]
theorem contactVectorField_snd_snd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : ℝ → E → E → ℝ) (p : ℝ × E × E) :
    (contactVectorField H p).2.2 = -gradient (fun y ↦ H p.1 y p.2.2) p.2.1 := by
  rfl

/-- The **canonical spatial–fibre Poisson bracket**
$\{F, G\}(t, y, \phi) = \langle \nabla_y F, \nabla_\phi G\rangle -
\langle \nabla_\phi F, \nabla_y G\rangle$. -/
def contactPoissonBracket {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F G : ℝ → E → E → ℝ) (t : ℝ) (y φ : E) : ℝ :=
  ⟪gradient (fun y' ↦ F t y' φ) y, gradient (fun φ' ↦ G t y φ') φ⟫_ℝ -
    ⟪gradient (fun φ' ↦ F t y φ') φ, gradient (fun y' ↦ G t y' φ) y⟫_ℝ

theorem contactPoissonBracket_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F G : ℝ → E → E → ℝ) (t : ℝ) (y φ : E) :
    contactPoissonBracket F G t y φ =
      ⟪gradient (fun y' ↦ F t y' φ) y, gradient (fun φ' ↦ G t y φ') φ⟫_ℝ -
        ⟪gradient (fun φ' ↦ F t y φ') φ, gradient (fun y' ↦ G t y' φ) y⟫_ℝ := by
  rfl

@[simp]
theorem contactPoissonBracket_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : ℝ → E → E → ℝ) (t : ℝ) (y φ : E) :
    contactPoissonBracket F F t y φ = 0 := by
  rw [contactPoissonBracket, real_inner_comm]
  ring

/-- The **fibre Euler operator** $E[H](t, y, \phi) =
\langle \phi, \nabla_\phi H(t, y, \phi)\rangle$. -/
def eulerOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : ℝ → E → E → ℝ) (t : ℝ) (y φ : E) : ℝ :=
  ⟪φ, gradient (fun φ' ↦ H t y φ') φ⟫_ℝ

theorem eulerOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : ℝ → E → E → ℝ) (t : ℝ) (y φ : E) :
    eulerOp H t y φ = ⟪φ, gradient (fun φ' ↦ H t y φ') φ⟫_ℝ := by
  rfl

/-- The **constraint operator** $\mathcal{D}[H] = (E - 1)[H] =
\langle \phi, \nabla_\phi H\rangle - H$ on the extended phase space. -/
def constraintOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : ℝ → E → E → ℝ) (t : ℝ) (y φ : E) : ℝ :=
  eulerOp H t y φ - H t y φ

theorem constraintOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : ℝ → E → E → ℝ) (t : ℝ) (y φ : E) :
    constraintOp H t y φ = ⟪φ, gradient (fun φ' ↦ H t y φ') φ⟫_ℝ - H t y φ := by
  rfl

@[simp]
theorem constraintOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : ℝ → E → E → ℝ) (t : ℝ) (y φ : E) :
    constraintOp H t y φ = eulerOp H t y φ - H t y φ := by
  rfl

/-- The **trajectory constraint Lagrangian** $\varepsilon(t, y, \phi, \dot y) =
\langle \phi, \dot y\rangle - H(t, y, \phi)$. -/
def constraintLagrangian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : ℝ → E → E → ℝ) (t : ℝ) (y φ yDot : E) : ℝ :=
  ⟪φ, yDot⟫_ℝ - H t y φ

@[simp]
theorem constraintLagrangian_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : ℝ → E → E → ℝ) (t : ℝ) (y φ yDot : E) :
    constraintLagrangian H t y φ yDot = ⟪φ, yDot⟫_ℝ - H t y φ := by
  rfl

/-- The **constraint action functional** $\mathcal{S}[y, \phi] =
\int_{t_1}^{t_2} (\langle \phi(s), \dot y(s)\rangle - H(s, y(s), \phi(s)))\,ds$. -/
def constraintAction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : ℝ → E → E → ℝ) (t₁ t₂ : ℝ) (y φ : ℝ → E) : ℝ :=
  ∫ s in t₁..t₂, constraintLagrangian H s (y s) (φ s) (deriv y s)

theorem constraintAction_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : ℝ → E → E → ℝ) (t₁ t₂ : ℝ) (y φ : ℝ → E) :
    constraintAction H t₁ t₂ y φ =
      ∫ s in t₁..t₂, constraintLagrangian H s (y s) (φ s) (deriv y s) := by
  rfl

/-- The **spatial gradient graph section** $(t, y) \mapsto (t, y, \nabla_y S(t, y))$ into the
extended phase space $\mathbb{R} \times E \times E$. -/
def legendrianSection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (S : ℝ → E → ℝ) (q : ℝ × E) : ℝ × E × E :=
  (q.1, q.2, gradient (S q.1) q.2)

@[simp]
theorem legendrianSection_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (S : ℝ → E → ℝ) (t : ℝ) (y : E) :
    legendrianSection S (t, y) = (t, y, gradient (S t) y) := by
  rfl

/-- Viscosity **subsolution** of the non-autonomous Hamilton–Jacobi equation
$\partial_t u + H(t, y, \nabla_y u) = 0$ on $I \times \Omega$, using upstream
`TauCeti.PDE.TouchesEvoFromAboveOn`. -/
def IsTimeDepHJSubsolutionOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
    deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0

/-- Viscosity **supersolution** of the non-autonomous Hamilton–Jacobi equation
$\partial_t u + H(t, y, \nabla_y u) = 0$ on $I \times \Omega$, using upstream
`TauCeti.PDE.TouchesEvoFromBelowOn`. -/
def IsTimeDepHJSupersolutionOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
    0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀)

/-- Viscosity **solution** of $\partial_t u + H(t, y, \nabla_y u) = 0$ on $I \times \Omega$ in the
sense of Crandall–Lions. -/
def IsTimeDepHJSolutionOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (H : ℝ → E → E → ℝ) (I : Set ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  IsTimeDepHJSubsolutionOn H I Ω u ∧ IsTimeDepHJSupersolutionOn H I Ω u

@[simp]
theorem isTimeDepHJSubsolutionOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ} :
    IsTimeDepHJSubsolutionOn H I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn I Ω u φ t₀ x₀ →
        deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) ≤ 0 := by
  rfl

@[simp]
theorem isTimeDepHJSupersolutionOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ} :
    IsTimeDepHJSupersolutionOn H I Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn I Ω u φ t₀ x₀ →
        0 ≤ deriv (fun t ↦ φ t x₀) t₀ + H t₀ x₀ (gradient (φ t₀) x₀) := by
  rfl

@[simp]
theorem isTimeDepHJSolutionOn_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {H : ℝ → E → E → ℝ} {I : Set ℝ} {Ω : Set E} {u : ℝ → E → ℝ} :
    IsTimeDepHJSolutionOn H I Ω u ↔
      IsTimeDepHJSubsolutionOn H I Ω u ∧ IsTimeDepHJSupersolutionOn H I Ω u := by
  rfl

theorem isTimeDepHJSolutionOn_of_const_time {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {H : E → E → ℝ} {I : Set ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} :
    IsTimeDepHJSolutionOn (fun _ y p ↦ H y p) I Ω u ↔
      TauCeti.PDE.IsEvolutiveHJSolutionOn H I Ω u := by
  simp [IsTimeDepHJSolutionOn, TauCeti.PDE.isEvolutiveHJSolutionOn_iff,
    TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff, TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff]

/-! ### Section 3: Homogeneous expansion, projected Lie transport, and $H^{(0)}$ construction -/

/-- A potential component $H^{(k)}(t, y, \phi)$ is **$\phi$-homogeneous of degree $k$** if
$H^{(k)}(t, y, c \cdot \phi) = c^k H^{(k)}(t, y, \phi)$ for all $c \in \mathbb{R}$. -/
def IsPhiHomogeneous {E : Type*} [SMul ℝ E] (k : ℕ) (Hk : ℝ → E → E → ℝ) : Prop :=
  ∀ t y (c : ℝ) φ, Hk t y (c • φ) = c ^ k * Hk t y φ

@[simp]
theorem isPhiHomogeneous_iff {E : Type*} [SMul ℝ E] {k : ℕ} {Hk : ℝ → E → E → ℝ} :
    IsPhiHomogeneous k Hk ↔ ∀ t y (c : ℝ) φ, Hk t y (c • φ) = c ^ k * Hk t y φ := by
  rfl

/-- Finite **$N$-truncated contact potential** $H(t, y, \phi) = \sum_{k=0}^N H^{(k)}(t, y, \phi)$.
-/
def truncatedPotential {E : Type*} (N : ℕ) (Hseq : ℕ → ℝ → E → E → ℝ)
    (t : ℝ) (y φ : E) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), Hseq k t y φ

theorem truncatedPotential_def {E : Type*} (N : ℕ) (Hseq : ℕ → ℝ → E → E → ℝ)
    (t : ℝ) (y φ : E) :
    truncatedPotential N Hseq t y φ = ∑ k ∈ Finset.range (N + 1), Hseq k t y φ := by
  rfl

/-- Bracket-only consistency term
$C_p = \sum_{n=0}^{p+1} (n - 1)\,\{H^{(n)}, H^{(p + 1 - n)}\}$ at homogeneous degree $p$. -/
def consistencyBracketTerm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Hseq : ℕ → ℝ → E → E → ℝ) (p : ℕ) (t : ℝ) (y φ : E) : ℝ :=
  ∑ k ∈ Finset.range (p + 2),
    ((k : ℝ) - 1) * contactPoissonBracket (Hseq k) (Hseq (p + 1 - k)) t y φ

theorem consistencyBracketTerm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Hseq : ℕ → ℝ → E → E → ℝ) (p : ℕ) (t : ℝ) (y φ : E) :
    consistencyBracketTerm Hseq p t y φ =
      ∑ k ∈ Finset.range (p + 2),
        ((k : ℝ) - 1) * contactPoissonBracket (Hseq k) (Hseq (p + 1 - k)) t y φ := by
  rfl

/-- Full order-$p$ master-equation consistency term
$\widetilde{C}_p = (p - 1)\,\partial_t H^{(p)} + C_p$. -/
def consistencyTerm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Hseq : ℕ → ℝ → E → E → ℝ) (p : ℕ) (t : ℝ) (y φ : E) : ℝ :=
  ((p : ℝ) - 1) * deriv (fun s ↦ Hseq p s y φ) t + consistencyBracketTerm Hseq p t y φ

theorem consistencyTerm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Hseq : ℕ → ℝ → E → E → ℝ) (p : ℕ) (t : ℝ) (y φ : E) :
    consistencyTerm Hseq p t y φ =
      ((p : ℝ) - 1) * deriv (fun s ↦ Hseq p s y φ) t + consistencyBracketTerm Hseq p t y φ := by
  rfl

/-- Scalar **material derivative** $\frac{Df}{Dt}(t, y) = \partial_t f(t, y) +
\langle v(t, y), \nabla_y f(t, y)\rangle$ along a drift field $v$. -/
def materialDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (v : ℝ → E → E) (f : ℝ → E → ℝ) (t : ℝ) (y : E) : ℝ :=
  deriv (fun s ↦ f s y) t + ⟪v t y, gradient (f t) y⟫_ℝ

@[simp]
theorem materialDeriv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : ℝ → E → E) (f : ℝ → E → ℝ) (t : ℝ) (y : E) :
    materialDeriv v f t y = deriv (fun s ↦ f s y) t + ⟪v t y, gradient (f t) y⟫_ℝ := by
  rfl

/-- Entrywise **matrix material derivative** $\frac{DA}{Dt}(t, y)$ along $v(t, y)$. -/
def matrixMaterialDeriv {ι : Type*} [Fintype ι]
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ materialDeriv v (fun s z ↦ A s z i j) t y

@[simp]
theorem matrixMaterialDeriv_apply {ι : Type*} [Fintype ι]
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ ι) (i j : ι) :
    matrixMaterialDeriv v A t y i j = materialDeriv v (fun s z ↦ A s z i j) t y := by
  rfl

/-- The **drift Jacobian matrix** $M^{ij}(t, y) = \frac{\partial v^i}{\partial y^j}(t, y)$ on
`EuclideanSpace ℝ ι`. -/
def driftJacobian {ι : Type*} [DecidableEq ι]
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (y : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ (v t) y (EuclideanSpace.single j 1)) i

@[simp]
theorem driftJacobian_apply {ι : Type*} [DecidableEq ι]
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (y : EuclideanSpace ℝ ι) (i j : ι) :
    driftJacobian v t y i j = (fderiv ℝ (v t) y (EuclideanSpace.single j 1)) i := by
  rfl

/-- The **$N = 2$ quadratic contact potential**
$H(t, y, \phi) = H^{(0)}(t, y) + \langle v(t, y), \phi\rangle +
\frac{1}{2}\langle \phi, A(t, y)\phi\rangle$. -/
def quadContactPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y φ : EuclideanSpace ℝ ι) : ℝ :=
  H₀ t y + ⟪v t y, φ⟫_ℝ + (1 / 2 : ℝ) * ⟪φ, (A t y).toEuclideanLin φ⟫_ℝ

@[simp]
theorem quadContactPotential_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y φ : EuclideanSpace ℝ ι) :
    quadContactPotential H₀ v A t y φ =
      H₀ t y + ⟪v t y, φ⟫_ℝ + (1 / 2 : ℝ) * ⟪φ, (A t y).toEuclideanLin φ⟫_ℝ := by
  rfl

/-- Outer-product matrix $(u \otimes w)^{ij} = u^i w^j$. -/
def rankOneOuter {ι : Type*} (u w : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ u i * w j

@[simp]
theorem rankOneOuter_apply {ι : Type*} (u w : EuclideanSpace ℝ ι) (i j : ι) :
    rankOneOuter u w i j = u i * w j := by
  rfl

/-- The **orthogonal projector onto the level sets of $H^{(0)}$**:
$P = I - \frac{\nabla H^{(0)} \otimes \nabla H^{(0)}}{\|\nabla H^{(0)}\|^2}$ when
$\nabla H^{(0)} \neq 0$, and $P = I$ when $\nabla H^{(0)} = 0$. -/
def levelSetProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  let g := gradient (H₀ t) y
  if ‖g‖ = 0 then 1 else 1 - (‖g‖ ^ 2)⁻¹ • rankOneOuter g g

theorem levelSetProjector_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ ι) :
    levelSetProjector H₀ t y =
      if ‖gradient (H₀ t) y‖ = 0 then 1
      else 1 - (‖gradient (H₀ t) y‖ ^ 2)⁻¹ •
        rankOneOuter (gradient (H₀ t) y) (gradient (H₀ t) y) := by
  rfl

/-- The **reduced Jacobian** $\widetilde{M} = P M P$. -/
def reducedJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (y : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  levelSetProjector H₀ t y * driftJacobian v t y * levelSetProjector H₀ t y

theorem reducedJacobian_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (y : EuclideanSpace ℝ ι) :
    reducedJacobian H₀ v t y =
      levelSetProjector H₀ t y * driftJacobian v t y * levelSetProjector H₀ t y := by
  rfl

/-- The **rotational compensator**
$R_A = (I - P) M A + A M^T (I - P)$ tracking rotation of the normal direction $\nabla H^{(0)}$. -/
def rotationalCompensator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  let P := levelSetProjector H₀ t y
  let M := driftJacobian v t y
  (1 - P) * M * A t y + A t y * Mᵀ * (1 - P)

theorem rotationalCompensator_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ ι) :
    rotationalCompensator H₀ v A t y =
      (1 - levelSetProjector H₀ t y) * driftJacobian v t y * A t y +
        A t y * (driftJacobian v t y)ᵀ * (1 - levelSetProjector H₀ t y) := by
  rfl

/-- **Spatial divergence** $\nabla \cdot w(y) = \sum_i \frac{\partial w^i}{\partial y^i}(y) =
\mathrm{tr}(Df(y))$ on `EuclideanSpace ℝ ι`. -/
def spatialDivergence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, (fderiv ℝ w y (EuclideanSpace.single i 1)) i

theorem spatialDivergence_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) :
    spatialDivergence w y = ∑ i : ι, (fderiv ℝ w y (EuclideanSpace.single i 1)) i := by
  rfl

/-- Local phase-space **contraction rate** $\sigma(t, y) = -\nabla \cdot v(t, y)$. -/
def contractionRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  -spatialDivergence (v t) y

@[simp]
theorem contractionRate_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (y : EuclideanSpace ℝ ι) :
    contractionRate v t y = -spatialDivergence (v t) y := by
  rfl

/-- The **zero-order contact potential**
$H^{(0)}(t, y) = \gamma_0 \ln(\rho(\Phi_{0 \leftarrow t}(y)) / \rho_0)$ constructed from an
invariant density $\rho$, backward flow $\Phi_{\mathrm{back}}(t, y) = \Phi_{0 \leftarrow t}(y)$,
uniform reference density $\rho_0 > 0$, and scale parameter $\gamma_0 > 0$. -/
def zeroOrderPotential {Y : Type*} (γ₀ ρ₀ : ℝ) (ρ : Y → ℝ)
    (Φback : ℝ → Y → Y) (t : ℝ) (y : Y) : ℝ :=
  γ₀ * Real.log (ρ (Φback t y) / ρ₀)

@[simp]
theorem zeroOrderPotential_apply {Y : Type*} (γ₀ ρ₀ : ℝ) (ρ : Y → ℝ)
    (Φback : ℝ → Y → Y) (t : ℝ) (y : Y) :
    zeroOrderPotential γ₀ ρ₀ ρ Φback t y = γ₀ * Real.log (ρ (Φback t y) / ρ₀) := by
  rfl

/-- The **effective stochastic coupling** $\xi(t, y, \phi) = A(t, y)\phi$. -/
def stochasticCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y φ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (A t y).toEuclideanLin φ

@[simp]
theorem stochasticCoupling_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y φ : EuclideanSpace ℝ ι) :
    stochasticCoupling A t y φ = (A t y).toEuclideanLin φ := by
  rfl

/-! ### Section 4: Standing assumptions, path measure, action, SCGF, and GC duality -/

/-- **Standing assumptions** of Section 4 (Assumption 4.1): smooth drift $v$ with
two-parameter flow $\Phi(s, t, y)$ ($\Phi_{s \leftarrow t}(y)$), smooth symmetric positive
semidefinite fluctuation tensor $A$ of constant rank $r$ satisfying projected Lie transport and
first-order degeneracy $A \nabla H^{(0)} = 0$, and smooth strictly positive invariant density
$\rho > 0$ satisfying $\nabla \cdot (\rho v) = 0$. -/
structure StandingAssumptions (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Free inverse-time scale parameter $\gamma_0 > 0$. -/
  γ₀ : ℝ
  /-- Positivity of $\gamma_0$. -/
  hγ₀ : 0 < γ₀
  /-- Spatially uniform reference density $\rho_0 > 0$. -/
  ρ₀ : ℝ
  /-- Positivity of $\rho_0$. -/
  hρ₀ : 0 < ρ₀
  /-- Base-space drift field $v(t, y)$. -/
  v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι
  /-- Smoothness of the drift field. -/
  hv_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry v)
  /-- Two-parameter flow $\Phi(s, t, y) = \Phi_{s \leftarrow t}(y)$ of $v$. -/
  flow : ℝ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι
  /-- Identity of the flow at equal times. -/
  hflow_id : ∀ t y, flow t t y = y
  /-- Groupoid composition law of the two-parameter flow. -/
  hflow_comp : ∀ r s t y, flow r s (flow s t y) = flow r t y
  /-- Differential equation $\partial_s \Phi(s, t, y) = v(s, \Phi(s, t, y))$ of the flow. -/
  hflow_ode : ∀ s t y, HasDerivAt (fun τ ↦ flow τ t y) (v s (flow s t y)) s
  /-- Smoothness of the two-parameter flow. -/
  hflow_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦
    flow p.1 p.2.1 p.2.2)
  /-- Invariant measure density $\rho(y)$. -/
  ρ : EuclideanSpace ℝ ι → ℝ
  /-- Smoothness of $\rho$. -/
  hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ
  /-- Strict positivity $\rho(y) > 0$. -/
  hρ_pos : ∀ y, 0 < ρ y
  /-- Stationary Liouville continuity identity $\nabla \cdot (\rho v(t, \cdot)) = 0$. -/
  hliouville : ∀ t y, spatialDivergence (fun z ↦ ρ z • v t z) y = 0
  /-- Fluctuation stiffness tensor $A(t, y)$. -/
  A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ
  /-- Entrywise smoothness of $A$. -/
  hA_smooth : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ ι ↦ A p.1 p.2 i j)
  /-- Positive semidefiniteness (hence symmetry) of $A(t, y)$. -/
  hA_psd : ∀ t y, (A t y).PosSemidef
  /-- Constant rank $r$ of $A(t, y)$. -/
  rankA : ℕ
  /-- Rank constancy $\mathrm{rank}(A(t, y)) = r$. -/
  hA_rank : ∀ t y, (A t y).rank = rankA
  /-- First-order degeneracy $A(t, y)\nabla_y H^{(0)}(t, y) = 0$. -/
  hA_deg : ∀ t y, (A t y).toEuclideanLin
    (gradient (zeroOrderPotential γ₀ ρ₀ ρ (fun τ z ↦ flow 0 τ z) t) y) = 0
  /-- Projected Lie transport $\frac{DA}{Dt} = \widetilde{M}A + A\widetilde{M}^T + R_A$. -/
  hA_transport : ∀ t y,
    let H₀ := zeroOrderPotential γ₀ ρ₀ ρ (fun τ z ↦ flow 0 τ z)
    matrixMaterialDeriv v A t y =
      reducedJacobian H₀ v t y * A t y + A t y * (reducedJacobian H₀ v t y)ᵀ +
        rotationalCompensator H₀ v A t y

/-- Modified **characteristic velocity** $w(t, y, \phi) = v(t, y) + A(t, y)\phi$. -/
def charVelocity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y φ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  v t y + (A t y).toEuclideanLin φ

@[simp]
theorem charVelocity_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y φ : EuclideanSpace ℝ ι) :
    charVelocity v A t y φ = v t y + (A t y).toEuclideanLin φ := by
  rfl

/-- **Pseudo-determinant** $\det_+ A$ of a symmetric/Hermitian matrix $A$: the product of its
nonzero eigenvalues (returning `0` if `A` is not Hermitian). -/
def posSemidefPseudoDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ℝ :=
  if hA : A.IsHermitian then
    ∏ i : ι, if hA.eigenvalues i = 0 then 1 else hA.eigenvalues i
  else 0

theorem posSemidefPseudoDet_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    posSemidefPseudoDet A =
      ∏ i : ι, if hA.eigenvalues i = 0 then 1 else hA.eigenvalues i := by
  simp only [posSemidefPseudoDet, hA, ↓reduceDIte]

theorem posSemidefPseudoDet_of_not_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ¬ A.IsHermitian) :
    posSemidefPseudoDet A = 0 := by
  simp only [posSemidefPseudoDet, hA, ↓reduceDIte]

theorem posSemidefPseudoDet_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    posSemidefPseudoDet A =
      if hA : A.IsHermitian then
        ∏ i : ι, if hA.eigenvalues i = 0 then 1 else hA.eigenvalues i
      else 0 := by
  rfl

/-- Discrete segment **Gaussian normalization prefactor**
$C_{\Delta t}(A) = (2\pi \Delta t)^{-r/2} (\det_+ A)^{-1/2}$ with $r = \mathrm{rank}(A)$. -/
def stepNormalization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δt : ℝ) (A : Matrix ι ι ℝ) : ℝ :=
  (2 * Real.pi * Δt) ^ (-(A.rank : ℝ) / 2) * (posSemidefPseudoDet A) ^ (-(1 : ℝ) / 2)

theorem stepNormalization_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δt : ℝ) (A : Matrix ι ι ℝ) :
    stepNormalization Δt A =
      (2 * Real.pi * Δt) ^ (-(A.rank : ℝ) / 2) * (posSemidefPseudoDet A) ^ (-(1 : ℝ) / 2) := by
  rfl

/-- Discrete **$y$-step scalar kernel** $K_{\Delta t}(s, x, y)$ (Eq. (4.18)) with
subspace constraint $(y - x)/\Delta t - v(s, x) \in \mathrm{im}(A(s, x))$. -/
def stepKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δt : ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (s : ℝ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  Set.indicator (LinearMap.range (A s x).toEuclideanLin : Set (EuclideanSpace ℝ ι))
    (fun z ↦ stepNormalization Δt (A s x) *
      Real.exp (-Δt * ((1 / 2 : ℝ) * ⟪z, (A s x).hermitianPseudoInverse.toEuclideanLin z⟫_ℝ -
        H₀ s x))) (Δt⁻¹ • (y - x) - v s x)

theorem stepKernel_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δt : ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (s : ℝ) (x y : EuclideanSpace ℝ ι) :
    stepKernel Δt H₀ v A s x y =
      Set.indicator (LinearMap.range (A s x).toEuclideanLin : Set (EuclideanSpace ℝ ι))
        (fun z ↦ stepNormalization Δt (A s x) *
          Real.exp (-Δt * ((1 / 2 : ℝ) *
            ⟪z, (A s x).hermitianPseudoInverse.toEuclideanLin z⟫_ℝ - H₀ s x)))
        (Δt⁻¹ • (y - x) - v s x) := by
  rfl

/-- Unnormalized **measure-valued step kernel**
$\kappa_{\Delta t}(s, x) = e^{\Delta t H^{(0)}(s, x)} \mathcal{N}(x + \Delta t\,v(s, x),
\Delta t\,A(s, x))$ on `EuclideanSpace ℝ ι`, capturing the distributional $\delta_{\ker A}$ factor
rigorously for arbitrary rank $0 \le r \le n$. -/
def stepMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δt : ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (s : ℝ) (x : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  ENNReal.ofReal (Real.exp (Δt * H₀ s x)) •
    ProbabilityTheory.multivariateGaussian (x + Δt • v s x) (Δt • A s x)

theorem stepMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δt : ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (s : ℝ) (x : EuclideanSpace ℝ ι) :
    stepMeasure Δt H₀ v A s x =
      ENNReal.ofReal (Real.exp (Δt * H₀ s x)) •
        ProbabilityTheory.multivariateGaussian (x + Δt • v s x) (Δt • A s x) := by
  rfl

/-- Unnormalized $N$-step discrete transition density product
$\prod_{k=0}^{N-1} K_{t/N}(k t/N, y_k, y_{k+1})$ along a discrete path
$y : \mathrm{Fin}(N+1) \to Y$. -/
def discretePathWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (t : ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y : Fin (N + 1) → EuclideanSpace ℝ ι) : ℝ :=
  let Δt := t / (N : ℝ)
  ∏ k : Fin N, stepKernel Δt H₀ v A ((k : ℝ) * Δt) (y k.castSucc) (y k.succ)

theorem discretePathWeight_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (t : ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y : Fin (N + 1) → EuclideanSpace ℝ ι) :
    discretePathWeight N t H₀ v A y =
      ∏ k : Fin N,
        stepKernel (t / (N : ℝ)) H₀ v A ((k : ℝ) * (t / (N : ℝ))) (y k.castSucc) (y k.succ) := by
  rfl

/-- Unnormalized **$N$-step transition weight**
$W_t^{(N)}(y_0, y) = \int_{Y^{N-1}} \prod_{k=0}^{N-1} K_{\Delta t}(t_k, y_k, y_{k+1})\,
dy_1 \cdots dy_{N-1}$ with fixed endpoints $y_0$ and $y_N = y$. -/
def discreteTransitionWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (t : ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y₀ y : EuclideanSpace ℝ ι) : ℝ :=
  match N with
  | 0 => 0
  | m + 1 =>
    ∫ z : Fin m → EuclideanSpace ℝ ι,
      discretePathWeight (m + 1) t H₀ v A
        (Fin.cons y₀ (Fin.snoc z y))

@[simp]
theorem discreteTransitionWeight_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y₀ y : EuclideanSpace ℝ ι) :
    discreteTransitionWeight 0 t H₀ v A y₀ y = 0 := by
  rfl

theorem discreteTransitionWeight_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (t : ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y₀ y : EuclideanSpace ℝ ι) :
    discreteTransitionWeight (m + 1) t H₀ v A y₀ y =
      ∫ z : Fin m → EuclideanSpace ℝ ι,
        discretePathWeight (m + 1) t H₀ v A (Fin.cons y₀ (Fin.snoc z y)) := by
  rfl

/-- Normalized **$N$-step discrete contact path measure** density on interior nodes
$z \in Y^{N-1}$ given fixed endpoints $(y_0, y)$ (Definition 4.4). -/
def contactPathDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (t : ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y₀ y : EuclideanSpace ℝ ι) (z : Fin m → EuclideanSpace ℝ ι) : ℝ :=
  discretePathWeight (m + 1) t H₀ v A (Fin.cons y₀ (Fin.snoc z y)) /
    discreteTransitionWeight (m + 1) t H₀ v A y₀ y

theorem contactPathDensity_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (t : ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y₀ y : EuclideanSpace ℝ ι) (z : Fin m → EuclideanSpace ℝ ι) :
    contactPathDensity m t H₀ v A y₀ y z =
      discretePathWeight (m + 1) t H₀ v A (Fin.cons y₀ (Fin.snoc z y)) /
        discreteTransitionWeight (m + 1) t H₀ v A y₀ y := by
  rfl

/-- Normalized **$N$-step discrete contact path measure** on $Y^m$ ($N = m + 1$ steps) with fixed
endpoints $(y_0, y)$. -/
def contactPathMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (t : ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y₀ y : EuclideanSpace ℝ ι) : Measure (Fin m → EuclideanSpace ℝ ι) :=
  volume.withDensity fun z ↦ ENNReal.ofReal (contactPathDensity m t H₀ v A y₀ y z)

theorem contactPathMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (t : ℝ) (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y₀ y : EuclideanSpace ℝ ι) :
    contactPathMeasure m t H₀ v A y₀ y =
      volume.withDensity fun z ↦ ENNReal.ofReal (contactPathDensity m t H₀ v A y₀ y z) := by
  rfl

/-- Tangent-bundle **velocity constraint density**
$\varepsilon(t, y, \dot y) = \frac{1}{2}\langle \dot y - v(t, y),
A(t, y)^+(\dot y - v(t, y))\rangle - H^{(0)}(t, y)$ (Eq. (4.21)). -/
def velocityConstraintDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y yDot : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) *
      ⟪yDot - v t y, (A t y).hermitianPseudoInverse.toEuclideanLin (yDot - v t y)⟫_ℝ -
    H₀ t y

@[simp]
theorem velocityConstraintDensity_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y yDot : EuclideanSpace ℝ ι) :
    velocityConstraintDensity H₀ v A t y yDot =
      (1 / 2 : ℝ) *
          ⟪yDot - v t y, (A t y).hermitianPseudoInverse.toEuclideanLin (yDot - v t y)⟫_ℝ -
        H₀ t y := by
  rfl

/-- Predicates that $\gamma : \mathbb{R} \to Y$ is a $C^1$ **admissible path** on $[t_1, t_2]$ with
$\gamma(t_1) = y_0$, $\gamma(t_2) = y$, and $\dot\gamma(s) - v(s, \gamma(s)) \in \mathrm{im}\,A$. -/
def IsAdmissiblePathOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t₁ t₂ : ℝ) (y₀ y : EuclideanSpace ℝ ι) (γ : ℝ → EuclideanSpace ℝ ι) : Prop :=
  ContDiffOn ℝ 1 γ (uIcc t₁ t₂) ∧ γ t₁ = y₀ ∧ γ t₂ = y ∧
    ∀ s ∈ Icc t₁ t₂, deriv γ s - v s (γ s) ∈ LinearMap.range (A s (γ s)).toEuclideanLin

@[simp]
theorem isAdmissiblePathOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {t₁ t₂ : ℝ} {y₀ y : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι} :
    IsAdmissiblePathOn v A t₁ t₂ y₀ y γ ↔
      ContDiffOn ℝ 1 γ (uIcc t₁ t₂) ∧ γ t₁ = y₀ ∧ γ t₂ = y ∧
        ∀ s ∈ Icc t₁ t₂, deriv γ s - v s (γ s) ∈ LinearMap.range (A s (γ s)).toEuclideanLin := by
  rfl

/-- Continuum **path action** $\mathcal{A}_{t_1 \to t_2}[\gamma] =
\int_{t_1}^{t_2} \varepsilon(s, \gamma(s), \dot\gamma(s))\,ds$. -/
def pathAction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t₁ t₂ : ℝ) (γ : ℝ → EuclideanSpace ℝ ι) : ℝ :=
  ∫ s in t₁..t₂, velocityConstraintDensity H₀ v A s (γ s) (deriv γ s)

theorem pathAction_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t₁ t₂ : ℝ) (γ : ℝ → EuclideanSpace ℝ ι) :
    pathAction H₀ v A t₁ t₂ γ =
      ∫ s in t₁..t₂, velocityConstraintDensity H₀ v A s (γ s) (deriv γ s) := by
  rfl

/-- Constrained **interval two-point action** $\mathcal{S}_{t_1 \to t_2}(y_0, y)$ valued in
`EReal` so empty admissible sets cleanly evaluate to `⊤` (`+∞`) without junk totalization. -/
def intervalTwoPointAction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t₁ t₂ : ℝ) (y₀ y : EuclideanSpace ℝ ι) : EReal :=
  sInf ((fun γ ↦ (pathAction H₀ v A t₁ t₂ γ : EReal)) ''
    {γ | IsAdmissiblePathOn v A t₁ t₂ y₀ y γ})

theorem intervalTwoPointAction_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t₁ t₂ : ℝ) (y₀ y : EuclideanSpace ℝ ι) :
    intervalTwoPointAction H₀ v A t₁ t₂ y₀ y =
      sInf ((fun γ ↦ (pathAction H₀ v A t₁ t₂ γ : EReal)) ''
        {γ | IsAdmissiblePathOn v A t₁ t₂ y₀ y γ}) := by
  rfl

/-- The **two-point action** $\mathcal{S}_t(y_0, y) = \mathcal{S}_{0 \to t}(y_0, y)$
(Definition 4.7). -/
def twoPointAction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y₀ y : EuclideanSpace ℝ ι) : EReal :=
  intervalTwoPointAction H₀ v A 0 t y₀ y

theorem twoPointAction_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y₀ y : EuclideanSpace ℝ ι) :
    twoPointAction H₀ v A t y₀ y = intervalTwoPointAction H₀ v A 0 t y₀ y := by
  rfl

/-- Real-valued **optimal-control value function** $V(t, y) = \inf_{\gamma(t)=y} (S_0(\gamma(0)) +
\mathcal{A}_{0 \to t}[\gamma])$ from smooth initial data $S_0$. -/
def controlValueFunction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₀ : EuclideanSpace ℝ ι → ℝ)
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  sInf ((fun γ : ℝ → EuclideanSpace ℝ ι ↦ S₀ (γ 0) + pathAction H₀ v A 0 t γ) ''
    {γ | ContDiffOn ℝ 1 γ (uIcc 0 t) ∧ γ t = y ∧
      ∀ s ∈ Icc 0 t, deriv γ s - v s (γ s) ∈ LinearMap.range (A s (γ s)).toEuclideanLin})

theorem controlValueFunction_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₀ : EuclideanSpace ℝ ι → ℝ)
    (H₀ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ ι) :
    controlValueFunction S₀ H₀ v A t y =
      sInf ((fun γ : ℝ → EuclideanSpace ℝ ι ↦ S₀ (γ 0) + pathAction H₀ v A 0 t γ) ''
        {γ | ContDiffOn ℝ 1 γ (uIcc 0 t) ∧ γ t = y ∧
          ∀ s ∈ Icc 0 t,
            deriv γ s - v s (γ s) ∈ LinearMap.range (A s (γ s)).toEuclideanLin}) := by
  rfl

/-- Normalized **endpoint density** $p_t(y \mid y_0) = W_t(y_0 \to y) / \int_Y W_t(y_0 \to y')\,dy'$
(Theorem 4.8(iii)). -/
def endpointDensity {Y : Type*} [MeasureSpace Y]
    (W : Y → Y → ℝ) (y₀ y : Y) : ℝ :=
  W y₀ y / ∫ y', W y₀ y'

@[simp]
theorem endpointDensity_apply {Y : Type*} [MeasureSpace Y]
    (W : Y → Y → ℝ) (y₀ y : Y) :
    endpointDensity W y₀ y = W y₀ y / ∫ y', W y₀ y' := by
  rfl

/-- Spatial **log-density gradient** $g(y) = \nabla \ln \rho(y)$. -/
def logDensityGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ρ : E → ℝ) (y : E) : E :=
  gradient (fun z ↦ Real.log (ρ z)) y

@[simp]
theorem logDensityGrad_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ρ : E → ℝ) (y : E) :
    logDensityGrad ρ y = gradient (fun z ↦ Real.log (ρ z)) y := by
  rfl

/-- Stationary **entropy production rate**
$e(y) = \frac{1}{2}\langle g(y), A(y)g(y)\rangle - \sigma(y)$ (Section 4.3). -/
def entropyProdRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪logDensityGrad ρ y, (A y).toEuclideanLin (logDensityGrad ρ y)⟫_ℝ -
    (-spatialDivergence v y)

theorem entropyProdRate_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) :
    entropyProdRate ρ v A y =
      (1 / 2 : ℝ) * ⟪logDensityGrad ρ y, (A y).toEuclideanLin (logDensityGrad ρ y)⟫_ℝ -
        (-spatialDivergence v y) := by
  rfl

/-- **Tilted contact potential** $H_q(t, y, \phi) = H(t, y, \phi) + q\,e(y)$
(Section 4.3). -/
def tiltedContactPotential {Y Φ : Type*} (H : ℝ → Y → Φ → ℝ)
    (e : Y → ℝ) (q t : ℝ) (y : Y) (φ : Φ) : ℝ :=
  H t y φ + q * e y

@[simp]
theorem tiltedContactPotential_apply {Y Φ : Type*} (H : ℝ → Y → Φ → ℝ)
    (e : Y → ℝ) (q t : ℝ) (y : Y) (φ : Φ) :
    tiltedContactPotential H e q t y φ = H t y φ + q * e y := by
  rfl

/-- Stationary zero-order potential $H^{(0)}_{\mathrm{stat}}(y) = \gamma_0 \ln(\rho(y) / \rho_0)$
(Section 4.3). -/
def statZeroOrderPotential {Y : Type*} (γ₀ ρ₀ : ℝ) (ρ : Y → ℝ) (y : Y) : ℝ :=
  γ₀ * Real.log (ρ y / ρ₀)

@[simp]
theorem statZeroOrderPotential_apply {Y : Type*} (γ₀ ρ₀ : ℝ) (ρ : Y → ℝ) (y : Y) :
    statZeroOrderPotential γ₀ ρ₀ ρ y = γ₀ * Real.log (ρ y / ρ₀) := by
  rfl

/-- Stationary **tilted contact potential**
$H_q^{\mathrm{stat}}(y, \phi) = \gamma_0 \ln(\rho(y)/\rho_0) + \langle v(y), \phi\rangle +
\frac{1}{2}\langle \phi, A(y)\phi\rangle + q\,e(y)$. -/
def statTiltedPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (q : ℝ) (y φ : EuclideanSpace ℝ ι) : ℝ :=
  statZeroOrderPotential γ₀ ρ₀ ρ y + ⟪v y, φ⟫_ℝ +
    (1 / 2 : ℝ) * ⟪φ, (A y).toEuclideanLin φ⟫_ℝ + q * entropyProdRate ρ v A y

@[simp]
theorem statTiltedPotential_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (q : ℝ) (y φ : EuclideanSpace ℝ ι) :
    statTiltedPotential γ₀ ρ₀ ρ v A q y φ =
      statZeroOrderPotential γ₀ ρ₀ ρ y + ⟪v y, φ⟫_ℝ +
        (1 / 2 : ℝ) * ⟪φ, (A y).toEuclideanLin φ⟫_ℝ + q * entropyProdRate ρ v A y := by
  rfl

/-- Stationary **tilted Hamilton–Jacobi–Bellman operator** $\mathcal{H}_q[W](y) =
H_q^{\mathrm{stat}}(y, \nabla W(y))$ (Section 4.3). -/
def tiltedHJBOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (q : ℝ) (W : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  statTiltedPotential γ₀ ρ₀ ρ v A q y (gradient W y)

@[simp]
theorem tiltedHJBOperator_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (q : ℝ) (W : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    tiltedHJBOperator γ₀ ρ₀ ρ v A q W y =
      statTiltedPotential γ₀ ρ₀ ρ v A q y (gradient W y) := by
  rfl

/-- **Normalized scaled cumulant generating function (SCGF)** $\lambda(q) = \mu(q) - \mu(0)$
(Section 4.3). -/
def normalizedSCGF (μ : ℝ → ℝ) (q : ℝ) : ℝ :=
  μ q - μ 0

@[simp]
theorem normalizedSCGF_apply (μ : ℝ → ℝ) (q : ℝ) :
    normalizedSCGF μ q = μ q - μ 0 := by
  rfl

theorem normalizedSCGF_zero (μ : ℝ → ℝ) :
    normalizedSCGF μ 0 = 0 := by
  simp [normalizedSCGF]

/-- The **time-reversal involution** $J(t, y, \phi) = (t, y, -\phi - \nabla \ln \rho(y))$ on
$\mathbb{R} \times E \times E$ (Section 4.4). -/
def timeReversalInvolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ρ : E → ℝ) (p : ℝ × E × E) : ℝ × E × E :=
  (p.1, p.2.1, -p.2.2 - logDensityGrad ρ p.2.1)

@[simp]
theorem timeReversalInvolution_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ρ : E → ℝ) (t : ℝ) (y φ : E) :
    timeReversalInvolution ρ (t, y, φ) = (t, y, -φ - logDensityGrad ρ y) := by
  rfl

/-- Osmotic-corrected **reversed drift** $v^{\mathrm{rev}}(y) = -v(y) + A(y)\nabla \ln \rho(y)$. -/
def reversedDrift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  -v y + (A y).toEuclideanLin (logDensityGrad ρ y)

@[simp]
theorem reversedDrift_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) :
    reversedDrift ρ v A y = -v y + (A y).toEuclideanLin (logDensityGrad ρ y) := by
  rfl

/-- Stationary **reversed contact potential**
$H^{\mathrm{rev}}(y, \phi) = H^{(0)}_{\mathrm{stat}}(y) + \langle v^{\mathrm{rev}}(y), \phi\rangle +
\frac{1}{2}\langle \phi, A(y)\phi\rangle$ (Section 4.4). -/
def reversedContactPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y φ : EuclideanSpace ℝ ι) : ℝ :=
  statZeroOrderPotential γ₀ ρ₀ ρ y + ⟪reversedDrift ρ v A y, φ⟫_ℝ +
    (1 / 2 : ℝ) * ⟪φ, (A y).toEuclideanLin φ⟫_ℝ

@[simp]
theorem reversedContactPotential_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (y φ : EuclideanSpace ℝ ι) :
    reversedContactPotential γ₀ ρ₀ ρ v A y φ =
      statZeroOrderPotential γ₀ ρ₀ ρ y + ⟪reversedDrift ρ v A y, φ⟫_ℝ +
        (1 / 2 : ℝ) * ⟪φ, (A y).toEuclideanLin φ⟫_ℝ := by
  rfl

/-- **Tilted reversed contact potential**
$H^{\mathrm{rev}}_r(y, \phi) = H^{\mathrm{rev}}(y, \phi) + r\,e(y)$ (Proposition 4.23). -/
def reversedTiltedPotential {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (r : ℝ) (y φ : EuclideanSpace ℝ ι) : ℝ :=
  reversedContactPotential γ₀ ρ₀ ρ v A y φ + r * entropyProdRate ρ v A y

@[simp]
theorem reversedTiltedPotential_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (r : ℝ) (y φ : EuclideanSpace ℝ ι) :
    reversedTiltedPotential γ₀ ρ₀ ρ v A r y φ =
      reversedContactPotential γ₀ ρ₀ ρ v A y φ + r * entropyProdRate ρ v A y := by
  rfl

/-- Stationary **reversed tilted HJB operator**
$\mathcal{H}^{\mathrm{rev}}_r[W](y) = H^{\mathrm{rev}}_r(y, \nabla W(y))$. -/
def reversedTiltedHJBOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (r : ℝ) (W : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  reversedTiltedPotential γ₀ ρ₀ ρ v A r y (gradient W y)

@[simp]
theorem reversedTiltedHJBOperator_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ₀ ρ₀ : ℝ) (ρ : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (r : ℝ) (W : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    reversedTiltedHJBOperator γ₀ ρ₀ ρ v A r W y =
      reversedTiltedPotential γ₀ ρ₀ ρ v A r y (gradient W y) := by
  rfl

end Papers.arxiv_2609_19679
