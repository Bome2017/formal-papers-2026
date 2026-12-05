module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huilong Ren, "Plasticity as Directional
   Stationarity: Yielding, Flow, and Hardening from One Functional", arXiv:2608.25991 (v1),
   https://arxiv.org/abs/2608.25991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.TensorInvariants
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Shared Constitutive and Variational Definitions for Directional-Stationarity Plasticity

Core definitions and `@[simp]` evaluation interfaces for the variational formulation of small-strain
rate-independent and rate-dependent plasticity from a single generating functional over one-sided
admissible plastic paths, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_25991.scalarFunctional`,
  `Papers.arxiv_2608_25991.scalarReducedForce`,
  `Papers.arxiv_2608_25991.IsScalarKKT`,
  `Papers.arxiv_2608_25991.quadElasticDensity`,
  `Papers.arxiv_2608_25991.quadKinematicDensity`,
  `Papers.arxiv_2608_25991.linearIsoResistanceDensity`,
  `Papers.arxiv_2608_25991.scalarMixedYield`: scalar prototype functionals, densities, and
  one-sided KKT complementarity relations.
- `Papers.arxiv_2608_25991.admissiblePlasticCone`,
  `Papers.arxiv_2608_25991.continuumStrainField`,
  `Papers.arxiv_2608_25991.singleMechFunctional`,
  `Papers.arxiv_2608_25991.quadraticTensorEnergy`,
  `Papers.arxiv_2608_25991.reducedForce`,
  `Papers.arxiv_2608_25991.multiReducedForce`,
  `Papers.arxiv_2608_25991.IsDirectionalKKT`,
  `Papers.arxiv_2608_25991.activeMechanismSet`: multidimensional admissible plastic cones,
  small-strain continuum functional, reduced directional driving forces, and complementarity.
- `Papers.arxiv_2608_25991.plasticSupportFun`,
  `Papers.arxiv_2608_25991.plasticActiveDirections`,
  `Papers.arxiv_2608_25991.rescaledNonAssocDirection`,
  `Papers.arxiv_2608_25991.selfSimilarGaugePotential`,
  `Papers.arxiv_2608_25991.selfSimilarTangent`,
  `Papers.arxiv_2608_25991.selfSimilarYield`: support-function directional metrics, non-associated
  work rescaling, and self-similar homogeneous gauge families.
- `Papers.arxiv_2608_25991.vonMisesStress`,
  `Papers.arxiv_2608_25991.vonMisesUnitSet`,
  `Papers.arxiv_2608_25991.vonMisesNormal`,
  `Papers.arxiv_2608_25991.j2MixedEnergyDensity`,
  `Papers.arxiv_2608_25991.j2YieldForce`,
  `Papers.arxiv_2608_25991.hillPolarForce`,
  `Papers.arxiv_2608_25991.perzynaModePotential`,
  `Papers.arxiv_2608_25991.perzynaPotential`,
  `Papers.arxiv_2608_25991.perzynaRate`,
  `Papers.arxiv_2608_25991.perzynaDualPotential`: $J_2$ mixed-hardening, polar pressure-sensitive,
  and Perzyna viscoplastic constitutive primitives.

## Source correspondence

- `main.tex` (`arXiv:2608.25991v1`):
  `\label{eq:ss_1d_functional_general}`, `\label{eq:ss_vp_dual}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25991

open MeasureTheory Matrix Elasticity
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Scalar Prototype Primitives -/

/-- One-dimensional generating functional
$\Pi[u, \varepsilon^p, \lambda] = \int_\Omega [\phi(u'(x) - \varepsilon^p(x)) +
\psi^p(\varepsilon^p(x)) + W(\lambda(x))]\,\mathrm{d}x - \ell(u)$ on a domain
$\Omega \subseteq \mathbb{R}$. -/
noncomputable def scalarFunctional (Ω : Set ℝ) (φ ψp W : ℝ → ℝ)
    (ℓ : (ℝ → ℝ) →L[ℝ] ℝ) (u εp lam : ℝ → ℝ) : ℝ :=
  (∫ x in Ω, (φ (deriv u x - εp x) + ψp (εp x) + W (lam x))) - ℓ u

theorem scalarFunctional_def (Ω : Set ℝ) (φ ψp W : ℝ → ℝ)
    (ℓ : (ℝ → ℝ) →L[ℝ] ℝ) :
    scalarFunctional Ω φ ψp W ℓ =
      fun u εp lam ↦ (∫ x in Ω, (φ (deriv u x - εp x) + ψp (εp x) + W (lam x))) - ℓ u := by rfl

@[simp, grind =]
theorem scalarFunctional_apply (Ω : Set ℝ) (φ ψp W : ℝ → ℝ)
    (ℓ : (ℝ → ℝ) →L[ℝ] ℝ) (u εp lam : ℝ → ℝ) :
    scalarFunctional Ω φ ψp W ℓ u εp lam =
      (∫ x in Ω, (φ (deriv u x - εp x) + ψp (εp x) + W (lam x))) - ℓ u := by rfl

/-- Scalar reduced directional force $F_G = \xi M - R$. -/
def scalarReducedForce (ξ M R : ℝ) : ℝ := ξ * M - R

theorem scalarReducedForce_def : scalarReducedForce = fun ξ M R ↦ ξ * M - R := by rfl

@[simp, grind =]
theorem scalarReducedForce_apply (ξ M R : ℝ) : scalarReducedForce ξ M R = ξ * M - R := by rfl

/-- Pointwise one-dimensional Kuhn--Tucker and plastic-path relations
$F \le 0$, $\delta\lambda \ge 0$, $F\,\delta\lambda = 0$, and
$\delta\varepsilon^p = M\,\delta\lambda$. -/
def IsScalarKKT (F δlam δεp M : ℝ) : Prop :=
  F ≤ 0 ∧ 0 ≤ δlam ∧ F * δlam = 0 ∧ δεp = M * δlam

theorem isScalarKKT_def :
    IsScalarKKT = fun F δlam δεp M ↦ F ≤ 0 ∧ 0 ≤ δlam ∧ F * δlam = 0 ∧ δεp = M * δlam := by rfl

@[simp, grind =]
theorem isScalarKKT_iff {F δlam δεp M : ℝ} :
    IsScalarKKT F δlam δεp M ↔ F ≤ 0 ∧ 0 ≤ δlam ∧ F * δlam = 0 ∧ δεp = M * δlam := by rfl

/-- Quadratic scalar elastic energy density
$\phi(\varepsilon^e) = \frac{1}{2} E (\varepsilon^e)^2$. -/
noncomputable def quadElasticDensity (E εe : ℝ) : ℝ := (1 / 2 : ℝ) * E * εe ^ 2

theorem quadElasticDensity_def (E : ℝ) :
    quadElasticDensity E = fun εe ↦ (1 / 2 : ℝ) * E * εe ^ 2 := by rfl

@[simp, grind =]
theorem quadElasticDensity_apply (E εe : ℝ) :
    quadElasticDensity E εe = (1 / 2 : ℝ) * E * εe ^ 2 := by rfl

/-- Quadratic scalar kinematic storage density
$\psi^p(\varepsilon^p) = \frac{1}{2} C_p (\varepsilon^p)^2$. -/
noncomputable def quadKinematicDensity (Cp εp : ℝ) : ℝ := (1 / 2 : ℝ) * Cp * εp ^ 2

theorem quadKinematicDensity_def (Cp : ℝ) :
    quadKinematicDensity Cp = fun εp ↦ (1 / 2 : ℝ) * Cp * εp ^ 2 := by rfl

@[simp, grind =]
theorem quadKinematicDensity_apply (Cp εp : ℝ) :
    quadKinematicDensity Cp εp = (1 / 2 : ℝ) * Cp * εp ^ 2 := by rfl

/-- Elementary linear-plus-quadratic activity resistance density
$W(\lambda) = \sigma_0 \lambda + \frac{1}{2} H \lambda^2$. -/
noncomputable def linearIsoResistanceDensity (σ₀ H lam : ℝ) : ℝ :=
  σ₀ * lam + (1 / 2 : ℝ) * H * lam ^ 2

theorem linearIsoResistanceDensity_def (σ₀ H : ℝ) :
    linearIsoResistanceDensity σ₀ H = fun lam ↦ σ₀ * lam + (1 / 2 : ℝ) * H * lam ^ 2 := by rfl

@[simp, grind =]
theorem linearIsoResistanceDensity_apply (σ₀ H lam : ℝ) :
    linearIsoResistanceDensity σ₀ H lam = σ₀ * lam + (1 / 2 : ℝ) * H * lam ^ 2 := by rfl

/-- Scalar mixed-hardening yield function $F = |\sigma - \sigma_p| - \sigma_0 - H \lambda$. -/
def scalarMixedYield (σ σp σ₀ H lam : ℝ) : ℝ := |σ - σp| - σ₀ - H * lam

theorem scalarMixedYield_def :
    scalarMixedYield = fun σ σp σ₀ H lam ↦ |σ - σp| - σ₀ - H * lam := by rfl

@[simp, grind =]
theorem scalarMixedYield_apply (σ σp σ₀ H lam : ℝ) :
    scalarMixedYield σ σp σ₀ H lam = |σ - σp| - σ₀ - H * lam := by rfl

/-! ### 2. Multidimensional & Multi-Mechanism Directional Primitives -/

/-- The one-sided admissible plastic tangent cone
$\mathcal{K} = \{(\delta z, \delta\lambda) :
\delta z_I = \sum_a \delta\lambda_a \mathcal{M}_{Ia},\ \delta\lambda_a \ge 0\}$ at a material
state with direction family $\mathcal{M}$. -/
def admissiblePlasticCone {ιI ιA : Type*} [Fintype ιA] {Z : ιI → Type*}
    [∀ I, AddCommMonoid (Z I)] [∀ I, Module ℝ (Z I)]
    (M : ∀ I, ιA → Z I) : Set ((∀ I, Z I) × (ιA → ℝ)) :=
  {p | (∀ I, p.1 I = ∑ a, p.2 a • M I a) ∧ ∀ a, 0 ≤ p.2 a}

theorem admissiblePlasticCone_def {ιI ιA : Type*} [Fintype ιA] {Z : ιI → Type*}
    [∀ I, AddCommMonoid (Z I)] [∀ I, Module ℝ (Z I)] (M : ∀ I, ιA → Z I) :
    admissiblePlasticCone M = {p | (∀ I, p.1 I = ∑ a, p.2 a • M I a) ∧ ∀ a, 0 ≤ p.2 a} := by rfl

@[simp, grind =]
theorem mem_admissiblePlasticCone_iff {ιI ιA : Type*} [Fintype ιA] {Z : ιI → Type*}
    [∀ I, AddCommMonoid (Z I)] [∀ I, Module ℝ (Z I)]
    {M : ∀ I, ιA → Z I} {p : (∀ I, Z I) × (ιA → ℝ)} :
    p ∈ admissiblePlasticCone M ↔ (∀ I, p.1 I = ∑ a, p.2 a • M I a) ∧ ∀ a, 0 ≤ p.2 a := by rfl

/-- Small-strain continuum strain field $\varepsilon(x) = \mathrm{sym}\,\nabla u(x)$ of a
displacement field $u : \mathbb{R}^\iota \to \mathbb{R}^\iota$, represented via
`Matrix.infinitesimalStrain` and `Matrix.deformationMatrix`. -/
noncomputable def continuumStrainField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)

theorem continuumStrainField_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    continuumStrainField u = fun x ↦ Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := by
  rfl

@[simp, grind =]
theorem continuumStrainField_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    continuumStrainField u x = Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := by rfl

/-- Single-mechanism multidimensional generating functional
$\Pi_t[u, \varepsilon^p, \lambda] = \int_\Omega [\phi(\mathrm{sym}\,\nabla u - \varepsilon^p) +
\psi^p(\varepsilon^p) + W(\lambda)]\,\mathrm{d}x - \ell_t(u)$ on
$\Omega \subseteq \mathbb{R}^d$. -/
noncomputable def singleMechFunctional {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ ψp : Matrix (Fin d) (Fin d) ℝ → ℝ) (W : ℝ → ℝ)
    (ℓ : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (εp : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, (φ (continuumStrainField u x - εp x) + ψp (εp x) + W (lam x))) - ℓ u

theorem singleMechFunctional_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ ψp : Matrix (Fin d) (Fin d) ℝ → ℝ) (W : ℝ → ℝ)
    (ℓ : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) :
    singleMechFunctional Ω φ ψp W ℓ =
      fun u εp lam ↦
        (∫ x in Ω, (φ (continuumStrainField u x - εp x) + ψp (εp x) + W (lam x))) - ℓ u := by
  rfl

@[simp, grind =]
theorem singleMechFunctional_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ ψp : Matrix (Fin d) (Fin d) ℝ → ℝ) (W : ℝ → ℝ)
    (ℓ : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (εp : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) :
    singleMechFunctional Ω φ ψp W ℓ u εp lam =
      (∫ x in Ω, (φ (continuumStrainField u x - εp x) + ψp (εp x) + W (lam x))) - ℓ u := by
  rfl

/-- Quadratic second-order tensor energy density
$\frac{1}{2} A : \mathbb{C} : A = \frac{1}{2} \langle A, \mathbb{C} : A \rangle_{\mathrm{F}}$
associated to a fourth-order tensor $\mathbb{C}$. -/
noncomputable def quadraticTensorEnergy {ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (A : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪A, applyMatrix C A⟫_ℝ

theorem quadraticTensorEnergy_def {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι) :
    quadraticTensorEnergy C = fun A ↦ (1 / 2 : ℝ) * ⟪A, applyMatrix C A⟫_ℝ := by rfl

@[simp, grind =]
theorem quadraticTensorEnergy_apply {ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (A : Matrix ι ι ℝ) :
    quadraticTensorEnergy C A = (1 / 2 : ℝ) * ⟪A, applyMatrix C A⟫_ℝ := by rfl

/-- Single-mechanism reduced directional driving force $F = \langle \xi, M \rangle - R$ in a real
inner product space $H$. -/
noncomputable def reducedForce {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ξ M : H) (R : ℝ) : ℝ :=
  ⟪ξ, M⟫_ℝ - R

theorem reducedForce_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (reducedForce : H → H → ℝ → ℝ) = fun ξ M R ↦ ⟪ξ, M⟫_ℝ - R := by rfl

@[simp, grind =]
theorem reducedForce_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ξ M : H) (R : ℝ) :
    reducedForce ξ M R = ⟪ξ, M⟫_ℝ - R := by rfl

/-- Multi-mechanism reduced directional driving force
$F_a = \sum_I \langle \mathcal{X}_I, \mathcal{M}_{Ia} \rangle - R_a$ across finitely many
generalized internal-variable pairs. -/
noncomputable def multiReducedForce {ιI ιA : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (R : ιA → ℝ) (a : ιA) : ℝ :=
  (∑ I, ⟪X I, M I a⟫_ℝ) - R a

theorem multiReducedForce_def {ιI ιA : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (R : ιA → ℝ) :
    multiReducedForce X M R = fun a ↦ (∑ I, ⟪X I, M I a⟫_ℝ) - R a := by rfl

@[simp, grind =]
theorem multiReducedForce_apply {ιI ιA : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (R : ιA → ℝ) (a : ιA) :
    multiReducedForce X M R a = (∑ I, ⟪X I, M I a⟫_ℝ) - R a := by rfl

/-- Multi-mechanism Kuhn--Tucker admissibility and complementarity system:
$F_a \le 0$, $\delta\lambda_a \ge 0$, and $F_a\,\delta\lambda_a = 0$ for every mechanism $a$. -/
def IsDirectionalKKT {ιA : Type*} (F δlam : ιA → ℝ) : Prop :=
  (∀ a, F a ≤ 0) ∧ (∀ a, 0 ≤ δlam a) ∧ ∀ a, F a * δlam a = 0

theorem isDirectionalKKT_def {ιA : Type*} :
    (IsDirectionalKKT : (ιA → ℝ) → (ιA → ℝ) → Prop) =
      fun F δlam ↦ (∀ a, F a ≤ 0) ∧ (∀ a, 0 ≤ δlam a) ∧ ∀ a, F a * δlam a = 0 := by rfl

@[simp, grind =]
theorem isDirectionalKKT_iff {ιA : Type*} {F δlam : ιA → ℝ} :
    IsDirectionalKKT F δlam ↔ (∀ a, F a ≤ 0) ∧ (∀ a, 0 ≤ δlam a) ∧ ∀ a, F a * δlam a = 0 := by
  rfl

/-- Active mechanism set $\mathcal{A} = \{a \mid F_a = 0\}$ for a finite mechanism family. -/
noncomputable def activeMechanismSet {ιA : Type*} [Fintype ιA] (F : ιA → ℝ) : Finset ιA := by
  classical exact Finset.univ.filter fun a ↦ F a = 0

theorem activeMechanismSet_def {ιA : Type*} [Fintype ιA] (F : ιA → ℝ) :
    activeMechanismSet F = @Finset.filter ιA (fun a ↦ F a = 0) (Classical.decPred _) Finset.univ :=
  by rfl

@[simp, grind =]
theorem mem_activeMechanismSet_iff {ιA : Type*} [Fintype ιA] {F : ιA → ℝ} {a : ιA} :
    a ∈ activeMechanismSet F ↔ F a = 0 := by
  classical simp [activeMechanismSet_def]

/-! ### 3. Support Gauges, Non-Associated Rescaling & Self-Similar Families -/

/-- Support function $G(\xi) = \sup_{N \in \mathcal{U}} \langle \xi, N \rangle$ of an admissible
plastic unit direction set $\mathcal{U} \subseteq H$, defined via `Optimization.supEnvelope`. -/
noncomputable def plasticSupportFun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Set H) (ξ : H) : ℝ :=
  Optimization.supEnvelope U (fun N y ↦ ⟪y, N⟫_ℝ) ξ

theorem plasticSupportFun_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Set H) :
    plasticSupportFun U = fun ξ ↦ Optimization.supEnvelope U (fun N y ↦ ⟪y, N⟫_ℝ) ξ := by rfl

@[simp, grind =]
theorem plasticSupportFun_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Set H) (ξ : H) :
    plasticSupportFun U ξ = Optimization.supEnvelope U (fun N y ↦ ⟪y, N⟫_ℝ) ξ := by rfl

/-- Set of directional-work maximizers
$\mathrm{arg\,max}_{N \in \mathcal{U}} \langle \xi, N \rangle =
\{N \in \mathcal{U} \mid \langle \xi, N \rangle = G(\xi)\}$, defined via
`Optimization.activeSupSet`. -/
noncomputable def plasticActiveDirections {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Set H) (ξ : H) : Set H :=
  Optimization.activeSupSet U (fun N y ↦ ⟪y, N⟫_ℝ) ξ

theorem plasticActiveDirections_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Set H) :
    plasticActiveDirections U = fun ξ ↦ Optimization.activeSupSet U (fun N y ↦ ⟪y, N⟫_ℝ) ξ := by
  rfl

@[simp, grind =]
theorem mem_plasticActiveDirections_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : Set H} {ξ N : H} :
    N ∈ plasticActiveDirections U ξ ↔ N ∈ U ∧ ⟪ξ, N⟫_ℝ = plasticSupportFun U ξ := by
  simp [plasticActiveDirections_def, plasticSupportFun_apply]

/-- Work-normalized non-associated plastic direction
$M = (\varphi / \langle \xi, m \rangle) m$ reproducing a prescribed boundary $\varphi - R$ on a
work-positive region $\langle \xi, m \rangle > 0$. -/
noncomputable def rescaledNonAssocDirection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : ℝ) (ξ m : H) : H :=
  (φ / ⟪ξ, m⟫_ℝ) • m

theorem rescaledNonAssocDirection_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (rescaledNonAssocDirection : ℝ → H → H → H) = fun φ ξ m ↦ (φ / ⟪ξ, m⟫_ℝ) • m := by rfl

@[simp, grind =]
theorem rescaledNonAssocDirection_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : ℝ) (ξ m : H) :
    rescaledNonAssocDirection φ ξ m = (φ / ⟪ξ, m⟫_ℝ) • m := by rfl

/-- Homogeneous degree-$m$ self-similar gauge potential
$G_m = \frac{\sigma_*}{m} (\rho / \sigma_*)^m$ parameterized by reference stress $\sigma_*$,
exponent $m$, and degree-one stress gauge value $\rho$. -/
noncomputable def selfSimilarGaugePotential (σStar m ρ : ℝ) : ℝ :=
  (σStar / m) * (ρ / σStar) ^ m

theorem selfSimilarGaugePotential_def (σStar m : ℝ) :
    selfSimilarGaugePotential σStar m = fun ρ ↦ (σStar / m) * (ρ / σStar) ^ m := by rfl

@[simp, grind =]
theorem selfSimilarGaugePotential_apply (σStar m ρ : ℝ) :
    selfSimilarGaugePotential σStar m ρ = (σStar / m) * (ρ / σStar) ^ m := by rfl

/-- Associated plastic tangent $M_m = (\rho / \sigma_*)^{m - 1} \nabla\rho$ of the degree-$m$
self-similar gauge family. -/
noncomputable def selfSimilarTangent {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (σStar m ρ : ℝ) (gradρ : H) : H :=
  ((ρ / σStar) ^ (m - 1)) • gradρ

theorem selfSimilarTangent_def {H : Type*} [AddCommMonoid H] [Module ℝ H] (σStar m : ℝ) :
    (selfSimilarTangent σStar m : ℝ → H → H) = fun ρ gradρ ↦ ((ρ / σStar) ^ (m - 1)) • gradρ := by
  rfl

@[simp, grind =]
theorem selfSimilarTangent_apply {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (σStar m ρ : ℝ) (gradρ : H) :
    selfSimilarTangent σStar m ρ gradρ = ((ρ / σStar) ^ (m - 1)) • gradρ := by rfl

/-- Reduced directional yield function
$F_m = \sigma_* (\rho / \sigma_*)^m - R$ of the degree-$m$ self-similar gauge family. -/
noncomputable def selfSimilarYield (σStar m ρ R : ℝ) : ℝ :=
  σStar * (ρ / σStar) ^ m - R

theorem selfSimilarYield_def (σStar m : ℝ) :
    selfSimilarYield σStar m = fun ρ R ↦ σStar * (ρ / σStar) ^ m - R := by rfl

@[simp, grind =]
theorem selfSimilarYield_apply (σStar m ρ R : ℝ) :
    selfSimilarYield σStar m ρ R = σStar * (ρ / σStar) ^ m - R := by rfl

/-! ### 4. $J_2$ Plasticity, Polar Yield, and Perzyna Viscoplasticity Primitives -/

/-- Equivalent von Mises stress norm
$q(\xi) = \sqrt{\frac{3}{2} \langle \xi, \xi \rangle_{\mathrm{F}}}$ of a relative stress tensor
$\xi$. -/
noncomputable def vonMisesStress {ι : Type*} [Fintype ι] (ξ : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt ((3 / 2 : ℝ) * ⟪ξ, ξ⟫_ℝ)

theorem vonMisesStress_def {ι : Type*} [Fintype ι] :
    (vonMisesStress : Matrix ι ι ℝ → ℝ) = fun ξ ↦ Real.sqrt ((3 / 2 : ℝ) * ⟪ξ, ξ⟫_ℝ) := by rfl

@[simp, grind =]
theorem vonMisesStress_apply {ι : Type*} [Fintype ι] (ξ : Matrix ι ι ℝ) :
    vonMisesStress ξ = Real.sqrt ((3 / 2 : ℝ) * ⟪ξ, ξ⟫_ℝ) := by rfl

/-- Normalized deviatoric plastic unit direction set
$\mathcal{U}_{J_2} = \{N : \mathrm{tr}\,N = 0,\ \sqrt{\frac{2}{3} N : N} \le 1\}$. -/
def vonMisesUnitSet (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℝ) :=
  {N | N.trace = 0 ∧ Real.sqrt ((2 / 3 : ℝ) * ⟪N, N⟫_ℝ) ≤ 1}

theorem vonMisesUnitSet_def (ι : Type*) [Fintype ι] :
    vonMisesUnitSet ι = {N | N.trace = 0 ∧ Real.sqrt ((2 / 3 : ℝ) * ⟪N, N⟫_ℝ) ≤ 1} := by rfl

@[simp, grind =]
theorem mem_vonMisesUnitSet_iff {ι : Type*} [Fintype ι] {N : Matrix ι ι ℝ} :
    N ∈ vonMisesUnitSet ι ↔ N.trace = 0 ∧ Real.sqrt ((2 / 3 : ℝ) * ⟪N, N⟫_ℝ) ≤ 1 := by rfl

/-- Prandtl--Reuss / Huber--von Mises support direction
$N(\xi) = \frac{3}{2 q(\xi)} \xi$. -/
noncomputable def vonMisesNormal {ι : Type*} [Fintype ι] (ξ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((3 / 2 : ℝ) / vonMisesStress ξ) • ξ

theorem vonMisesNormal_def {ι : Type*} [Fintype ι] :
    (vonMisesNormal : Matrix ι ι ℝ → Matrix ι ι ℝ) =
      fun ξ ↦ ((3 / 2 : ℝ) / vonMisesStress ξ) • ξ := by rfl

@[simp, grind =]
theorem vonMisesNormal_apply {ι : Type*} [Fintype ι] (ξ : Matrix ι ι ℝ) :
    vonMisesNormal ξ = ((3 / 2 : ℝ) / vonMisesStress ξ) • ξ := by rfl

/-- Local constitutive energy density
$\frac{1}{2} (\varepsilon - \varepsilon^p) : \mathbb{C} : (\varepsilon - \varepsilon^p) +
\frac{1}{3} C_k (\varepsilon^p : \varepsilon^p) + \sigma_y p + \frac{1}{2} H_i p^2$ for
mixed-hardening $J_2$ plasticity. -/
noncomputable def j2MixedEnergyDensity {ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (Ck σy Hi : ℝ) (ε εp : Matrix ι ι ℝ) (p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪ε - εp, applyMatrix C (ε - εp)⟫_ℝ +
    (1 / 3 : ℝ) * Ck * ⟪εp, εp⟫_ℝ + σy * p + (1 / 2 : ℝ) * Hi * p ^ 2

theorem j2MixedEnergyDensity_def {ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (Ck σy Hi : ℝ) :
    j2MixedEnergyDensity C Ck σy Hi =
      fun ε εp p ↦ (1 / 2 : ℝ) * ⟪ε - εp, applyMatrix C (ε - εp)⟫_ℝ +
        (1 / 3 : ℝ) * Ck * ⟪εp, εp⟫_ℝ + σy * p + (1 / 2 : ℝ) * Hi * p ^ 2 := by rfl

@[simp, grind =]
theorem j2MixedEnergyDensity_apply {ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (Ck σy Hi : ℝ) (ε εp : Matrix ι ι ℝ) (p : ℝ) :
    j2MixedEnergyDensity C Ck σy Hi ε εp p =
      (1 / 2 : ℝ) * ⟪ε - εp, applyMatrix C (ε - εp)⟫_ℝ +
        (1 / 3 : ℝ) * Ck * ⟪εp, εp⟫_ℝ + σy * p + (1 / 2 : ℝ) * Hi * p ^ 2 := by rfl

/-- Reduced directional activation force $F = q(\xi) - \sigma_y - H_i p$ for mixed-hardening $J_2$
plasticity. -/
noncomputable def j2YieldForce {ι : Type*} [Fintype ι]
    (ξ : Matrix ι ι ℝ) (σy Hi p : ℝ) : ℝ :=
  vonMisesStress ξ - σy - Hi * p

theorem j2YieldForce_def {ι : Type*} [Fintype ι] :
    (j2YieldForce : Matrix ι ι ℝ → ℝ → ℝ → ℝ → ℝ) =
      fun ξ σy Hi p ↦ vonMisesStress ξ - σy - Hi * p := by rfl

@[simp, grind =]
theorem j2YieldForce_apply {ι : Type*} [Fintype ι]
    (ξ : Matrix ι ι ℝ) (σy Hi p : ℝ) :
    j2YieldForce ξ σy Hi p = vonMisesStress ξ - σy - Hi * p := by rfl

/-- Pressure-sensitive polar directional force
$F_\alpha(\sigma_r, \sigma_\theta) = (\sigma_\theta - \sigma_r) +
\alpha (\sigma_\theta + \sigma_r) - k$ governing the Hill-type annulus and cylindrical cavity
expansion problems. -/
def hillPolarForce (α k σr σθ : ℝ) : ℝ := (σθ - σr) + α * (σθ + σr) - k

theorem hillPolarForce_def (α k : ℝ) :
    hillPolarForce α k = fun σr σθ ↦ (σθ - σr) + α * (σθ + σr) - k := by rfl

@[simp, grind =]
theorem hillPolarForce_apply (α k σr σθ : ℝ) :
    hillPolarForce α k σr σθ = (σθ - σr) + α * (σθ + σr) - k := by rfl

/-- Single-mechanism Perzyna power-law viscous potential
$\mathcal{V}_a(\dot\lambda_a) = \frac{\eta_a \dot\lambda_{0a}}{m_a + 1}
(\dot\lambda_a / \dot\lambda_{0a})^{m_a + 1}$. -/
noncomputable def perzynaModePotential (η dlam₀ m dlam : ℝ) : ℝ :=
  (η * dlam₀ / (m + 1)) * (dlam / dlam₀) ^ (m + 1)

theorem perzynaModePotential_def (η dlam₀ m : ℝ) :
    perzynaModePotential η dlam₀ m =
      fun dlam ↦ (η * dlam₀ / (m + 1)) * (dlam / dlam₀) ^ (m + 1) := by rfl

@[simp, grind =]
theorem perzynaModePotential_apply (η dlam₀ m dlam : ℝ) :
    perzynaModePotential η dlam₀ m dlam =
      (η * dlam₀ / (m + 1)) * (dlam / dlam₀) ^ (m + 1) := by rfl

/-- Separable multi-mechanism Perzyna power-law viscous potential
$\mathcal{V}(\dot\lambda) = \sum_a \frac{\eta_a \dot\lambda_{0a}}{m_a + 1}
(\dot\lambda_a / \dot\lambda_{0a})^{m_a + 1}$. -/
noncomputable def perzynaPotential {ιA : Type*} [Fintype ιA]
    (η dlam₀ m dlam : ιA → ℝ) : ℝ :=
  ∑ a, perzynaModePotential (η a) (dlam₀ a) (m a) (dlam a)

theorem perzynaPotential_def {ιA : Type*} [Fintype ιA] (η dlam₀ m : ιA → ℝ) :
    perzynaPotential η dlam₀ m =
      fun dlam ↦ ∑ a, perzynaModePotential (η a) (dlam₀ a) (m a) (dlam a) := by rfl

@[simp, grind =]
theorem perzynaPotential_apply {ιA : Type*} [Fintype ιA]
    (η dlam₀ m dlam : ιA → ℝ) :
    perzynaPotential η dlam₀ m dlam =
      ∑ a, perzynaModePotential (η a) (dlam₀ a) (m a) (dlam a) := by rfl

/-- Perzyna overstress activity rate
$\dot\lambda_a = \dot\lambda_{0a} \langle F_a / \eta_a \rangle_+^{1 / m_a}$. -/
noncomputable def perzynaRate (η dlam₀ m F : ℝ) : ℝ :=
  dlam₀ * (max (F / η) 0) ^ (1 / m)

theorem perzynaRate_def (η dlam₀ m : ℝ) :
    perzynaRate η dlam₀ m = fun F ↦ dlam₀ * (max (F / η) 0) ^ (1 / m) := by rfl

@[simp, grind =]
theorem perzynaRate_apply (η dlam₀ m F : ℝ) :
    perzynaRate η dlam₀ m F = dlam₀ * (max (F / η) 0) ^ (1 / m) := by rfl

/-- Force-space Fenchel dual viscous potential
$\mathcal{V}_a^*(F_a) = \frac{m_a}{m_a + 1} \eta_a \dot\lambda_{0a}
\langle F_a / \eta_a \rangle_+^{(m_a + 1) / m_a}$. -/
noncomputable def perzynaDualPotential (η dlam₀ m F : ℝ) : ℝ :=
  (m / (m + 1)) * η * dlam₀ * (max (F / η) 0) ^ ((m + 1) / m)

theorem perzynaDualPotential_def (η dlam₀ m : ℝ) :
    perzynaDualPotential η dlam₀ m =
      fun F ↦ (m / (m + 1)) * η * dlam₀ * (max (F / η) 0) ^ ((m + 1) / m) := by rfl

@[simp, grind =]
theorem perzynaDualPotential_apply (η dlam₀ m F : ℝ) :
    perzynaDualPotential η dlam₀ m F =
      (m / (m + 1)) * η * dlam₀ * (max (F / η) 0) ^ ((m + 1) / m) := by rfl

end Papers.arxiv_2608_25991
