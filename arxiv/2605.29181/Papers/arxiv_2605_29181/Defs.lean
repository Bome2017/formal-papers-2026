module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Caglar Oskay, "A
   Variational Quantum Algorithm for Nonlinear Finite Element Analysis of Hyperelastic
   Materials", arXiv:2605.29181 (v2), https://arxiv.org/abs/2605.29181, DOI:
   https://doi.org/10.13140/RG.2.2.21331.75040. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.GlobalSpace
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Continuum, Approximation, and Finite Element Definitions for Neo-Hookean Elasticity

Foundational continuum hyperelasticity functionals, Taylor and inverse-hyperbolic-tangent (IHT)
strain-energy approximations, and first- and second-order one-dimensional Lagrange finite element
discretizations under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_29181.neoHookeanDensity3D`, `neoHookeanStretchDensity`,
  `neoHookeanGradDensity`, `piolaStress1D`: three-dimensional and uniaxial Neo-Hookean strain
  energy densities and first Piola–Kirchhoff stress.
- `Papers.arxiv_2605_29181.potentialEnergy1D`, `firstVariation1D`, `secondVariation1D`,
  `IsWeakSolution1D`, `IsStrongSolution1D`, `exactDisplacement1D`: continuum variational model,
  weak and strong boundary-value formulations, and closed-form exact displacement.
- `Papers.arxiv_2605_29181.taylorPotentialEnergy1D`, `ihtPenaltyEnergy1D`: Taylor-series and
  IHT penalty approximations of the Neo-Hookean energy functional.
- `Papers.arxiv_2605_29181.p1TaylorEnergy`, `p1IhtPenaltyEnergy`, `p2TaylorEnergy`: first- and
  second-order Lagrange finite element and two-point Gauss–Legendre quadrature discretizations.

## Source correspondence

- `arXiv:2605.29181v2`, `main.tex`: Sections `\ref{sec:math_model}`,
  `\ref{sec:NeoHookean_developement}`, and Appendices `\ref{app:energy_func}`,
  `\ref{app:penalty_formulation}`.
-/

public section

namespace Papers.arxiv_2605_29181

open MeasureTheory Set
open scoped Matrix

/-! ### 1. Continuum Hyperelasticity and Uniaxial Neo-Hookean Model -/

/-- Uniaxial three-dimensional deformation gradient `\mathrm{diag}(\lambda, 1, 1)` for a
prismatic bar with axial principal stretch `lam`. -/
def uniaxialDeformationGradient (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![lam, 1, 1]

theorem uniaxialDeformationGradient_def (lam : ℝ) :
    uniaxialDeformationGradient lam = Matrix.diagonal ![lam, 1, 1] := by rfl

@[simp, grind =] theorem uniaxialDeformationGradient_apply (lam : ℝ) (i j : Fin 3) :
    uniaxialDeformationGradient lam i j = Matrix.diagonal ![lam, 1, 1] i j := by rfl

/-- Three-dimensional compressible Neo-Hookean strain energy density with Lamé parameters `μ` and
`Λ` evaluated at a `3 × 3` deformation gradient `F`. -/
noncomputable def neoHookeanDensity3D (μ Λ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (μ / 2) * (Matrix.trace (Fᵀ * F) - 3) - μ * Real.log F.det + (Λ / 2) * (Real.log F.det) ^ 2

theorem neoHookeanDensity3D_def (μ Λ : ℝ) :
    neoHookeanDensity3D μ Λ = fun F ↦
      (μ / 2) * (Matrix.trace (Fᵀ * F) - 3) - μ * Real.log F.det +
        (Λ / 2) * (Real.log F.det) ^ 2 := by rfl

@[simp, grind =] theorem neoHookeanDensity3D_apply (μ Λ : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    neoHookeanDensity3D μ Λ F =
      (μ / 2) * (Matrix.trace (Fᵀ * F) - 3) - μ * Real.log F.det +
        (Λ / 2) * (Real.log F.det) ^ 2 := by rfl

/-- Reduced one-dimensional Neo-Hookean strain energy density `(μ / 2) * (lam^2 - 1 - 2 log lam)`
as a function of axial principal stretch `lam` when `Λ = 0`. -/
noncomputable def neoHookeanStretchDensity (μ lam : ℝ) : ℝ :=
  (μ / 2) * (lam ^ 2 - 1 - 2 * Real.log lam)

theorem neoHookeanStretchDensity_def (μ : ℝ) :
    neoHookeanStretchDensity μ = fun lam ↦ (μ / 2) * (lam ^ 2 - 1 - 2 * Real.log lam) := by rfl

@[simp, grind =] theorem neoHookeanStretchDensity_apply (μ lam : ℝ) :
    neoHookeanStretchDensity μ lam = (μ / 2) * (lam ^ 2 - 1 - 2 * Real.log lam) := by rfl

/-- One-dimensional Neo-Hookean strain energy density expressed in terms of the axial
displacement gradient `ξ = u'` via `lam = 1 + ξ`. -/
noncomputable def neoHookeanGradDensity (μ ξ : ℝ) : ℝ :=
  μ * (ξ + (1 / 2) * ξ ^ 2 - Real.log (1 + ξ))

theorem neoHookeanGradDensity_def (μ : ℝ) :
    neoHookeanGradDensity μ = fun ξ ↦ μ * (ξ + (1 / 2) * ξ ^ 2 - Real.log (1 + ξ)) := by rfl

@[simp, grind =] theorem neoHookeanGradDensity_apply (μ ξ : ℝ) :
    neoHookeanGradDensity μ ξ = μ * (ξ + (1 / 2) * ξ ^ 2 - Real.log (1 + ξ)) := by rfl

/-- One-dimensional Neo-Hookean first Piola–Kirchhoff axial stress `μ * (lam - lam⁻¹)`. -/
noncomputable def piolaStress1D (μ lam : ℝ) : ℝ := μ * (lam - lam⁻¹)

theorem piolaStress1D_def (μ : ℝ) : piolaStress1D μ = fun lam ↦ μ * (lam - lam⁻¹) := by rfl

@[simp, grind =] theorem piolaStress1D_apply (μ lam : ℝ) :
    piolaStress1D μ lam = μ * (lam - lam⁻¹) := by rfl

/-- Axial principal stretch `1 + u'(x)` associated with a one-dimensional displacement `u`. -/
noncomputable def axialStretch (u : ℝ → ℝ) (x : ℝ) : ℝ := 1 + deriv u x

theorem axialStretch_def (u : ℝ → ℝ) : axialStretch u = fun x ↦ 1 + deriv u x := by rfl

@[simp, grind =] theorem axialStretch_apply (u : ℝ → ℝ) (x : ℝ) :
    axialStretch u x = 1 + deriv u x := by rfl

/-- Physical and kinematic admissibility of an `H¹(0, L)` displacement field `u` satisfying
left Dirichlet condition `u 0 = uBar` and uniform essential positivity `1 + deriv u ≥ δ > 0`
almost everywhere on `(0, L)`. -/
def IsAdmissibleDisplacement (L uBar : ℝ) (u : ℝ → ℝ) : Prop :=
  TauCeti.IsInH1Interval 0 L (fun t ↦ (u t : ℂ)) ∧ u 0 = uBar ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L), δ ≤ 1 + deriv u x

theorem isAdmissibleDisplacement_def (L uBar : ℝ) (u : ℝ → ℝ) :
    IsAdmissibleDisplacement L uBar u =
      (TauCeti.IsInH1Interval 0 L (fun t ↦ (u t : ℂ)) ∧ u 0 = uBar ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L), δ ≤ 1 + deriv u x) := by rfl

@[simp, grind =] theorem isAdmissibleDisplacement_iff (L uBar : ℝ) (u : ℝ → ℝ) :
    IsAdmissibleDisplacement L uBar u ↔
      TauCeti.IsInH1Interval 0 L (fun t ↦ (u t : ℂ)) ∧ u 0 = uBar ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 L), δ ≤ 1 + deriv u x := by rfl

/-- Test displacement space `H¹(0, L)` of variations vanishing at `x = 0`. -/
def IsTestDisplacement (L : ℝ) (v : ℝ → ℝ) : Prop :=
  TauCeti.IsInH1Interval 0 L (fun t ↦ (v t : ℂ)) ∧ v 0 = 0

theorem isTestDisplacement_def (L : ℝ) (v : ℝ → ℝ) :
    IsTestDisplacement L v =
      (TauCeti.IsInH1Interval 0 L (fun t ↦ (v t : ℂ)) ∧ v 0 = 0) := by rfl

@[simp, grind =] theorem isTestDisplacement_iff (L : ℝ) (v : ℝ → ℝ) :
    IsTestDisplacement L v ↔
      TauCeti.IsInH1Interval 0 L (fun t ↦ (v t : ℂ)) ∧ v 0 = 0 := by rfl

/-- Total potential energy functional of the one-dimensional Neo-Hookean bar on `[0, L]`. -/
noncomputable def potentialEnergy1D (L μ pBar : ℝ) (B u : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, (neoHookeanGradDensity μ (deriv u x) - B x * u x)) - pBar * u L

theorem potentialEnergy1D_def (L μ pBar : ℝ) (B : ℝ → ℝ) :
    potentialEnergy1D L μ pBar B = fun u ↦
      (∫ x in (0 : ℝ)..L, (neoHookeanGradDensity μ (deriv u x) - B x * u x)) -
        pBar * u L := by rfl

@[simp, grind =] theorem potentialEnergy1D_apply (L μ pBar : ℝ) (B u : ℝ → ℝ) :
    potentialEnergy1D L μ pBar B u =
      (∫ x in (0 : ℝ)..L, (neoHookeanGradDensity μ (deriv u x) - B x * u x)) -
        pBar * u L := by rfl

/-- First variation of the one-dimensional Neo-Hookean potential energy at `u` in direction `v`. -/
noncomputable def firstVariation1D (L μ pBar : ℝ) (B u v : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, piolaStress1D μ (1 + deriv u x) * deriv v x) -
    (∫ x in (0 : ℝ)..L, B x * v x) - pBar * v L

theorem firstVariation1D_def (L μ pBar : ℝ) (B u : ℝ → ℝ) :
    firstVariation1D L μ pBar B u = fun v ↦
      (∫ x in (0 : ℝ)..L, piolaStress1D μ (1 + deriv u x) * deriv v x) -
        (∫ x in (0 : ℝ)..L, B x * v x) - pBar * v L := by rfl

@[simp, grind =] theorem firstVariation1D_apply (L μ pBar : ℝ) (B u v : ℝ → ℝ) :
    firstVariation1D L μ pBar B u v =
      (∫ x in (0 : ℝ)..L, piolaStress1D μ (1 + deriv u x) * deriv v x) -
        (∫ x in (0 : ℝ)..L, B x * v x) - pBar * v L := by rfl

/-- Weak solution predicate for the one-dimensional Neo-Hookean boundary-value problem. -/
def IsWeakSolution1D (L μ uBar pBar : ℝ) (B u : ℝ → ℝ) : Prop :=
  IsAdmissibleDisplacement L uBar u ∧
    ∀ v : ℝ → ℝ, IsTestDisplacement L v → firstVariation1D L μ pBar B u v = 0

theorem isWeakSolution1D_def (L μ uBar pBar : ℝ) (B u : ℝ → ℝ) :
    IsWeakSolution1D L μ uBar pBar B u =
      (IsAdmissibleDisplacement L uBar u ∧
        ∀ v : ℝ → ℝ, IsTestDisplacement L v → firstVariation1D L μ pBar B u v = 0) := by rfl

@[simp, grind =] theorem isWeakSolution1D_iff (L μ uBar pBar : ℝ) (B u : ℝ → ℝ) :
    IsWeakSolution1D L μ uBar pBar B u ↔
      IsAdmissibleDisplacement L uBar u ∧
        ∀ v : ℝ → ℝ, IsTestDisplacement L v → firstVariation1D L μ pBar B u v = 0 := by rfl

/-- Strong-form equilibrium solution predicate for the one-dimensional Neo-Hookean boundary-value
problem with `C¹` displacement `u` on `[0, L]`, Dirichlet condition `u 0 = uBar`, and traction
condition `P(1 + derivWithin u (Icc 0 L) L) = pBar`. -/
def IsStrongSolution1D (L μ uBar pBar : ℝ) (B u : ℝ → ℝ) : Prop :=
  IsAdmissibleDisplacement L uBar u ∧
    ContDiffOn ℝ 1 u (Icc 0 L) ∧
    ContDiffOn ℝ 1 (fun x ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) x)) (Icc 0 L) ∧
    (∀ x ∈ Ioo 0 L, deriv (fun s ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) s)) x + B x = 0) ∧
    piolaStress1D μ (1 + derivWithin u (Icc 0 L) L) = pBar

theorem isStrongSolution1D_def (L μ uBar pBar : ℝ) (B u : ℝ → ℝ) :
    IsStrongSolution1D L μ uBar pBar B u =
      (IsAdmissibleDisplacement L uBar u ∧
        ContDiffOn ℝ 1 u (Icc 0 L) ∧
        ContDiffOn ℝ 1 (fun x ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) x)) (Icc 0 L) ∧
        (∀ x ∈ Ioo 0 L,
          deriv (fun s ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) s)) x + B x = 0) ∧
        piolaStress1D μ (1 + derivWithin u (Icc 0 L) L) = pBar) := by rfl

@[simp, grind =] theorem isStrongSolution1D_iff (L μ uBar pBar : ℝ) (B u : ℝ → ℝ) :
    IsStrongSolution1D L μ uBar pBar B u ↔
      IsAdmissibleDisplacement L uBar u ∧
        ContDiffOn ℝ 1 u (Icc 0 L) ∧
        ContDiffOn ℝ 1 (fun x ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) x)) (Icc 0 L) ∧
        (∀ x ∈ Ioo 0 L,
          deriv (fun s ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) s)) x + B x = 0) ∧
        piolaStress1D μ (1 + derivWithin u (Icc 0 L) L) = pBar := by rfl

/-- Second variation bilinear form of the Neo-Hookean potential energy at `u` along `v` and `w`. -/
noncomputable def secondVariation1D (L μ : ℝ) (u v w : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, μ * (1 + ((1 + deriv u x) ^ 2)⁻¹) * deriv v x * deriv w x

theorem secondVariation1D_def (L μ : ℝ) (u : ℝ → ℝ) :
    secondVariation1D L μ u = fun v w ↦
      ∫ x in (0 : ℝ)..L, μ * (1 + ((1 + deriv u x) ^ 2)⁻¹) * deriv v x * deriv w x := by rfl

@[simp, grind =] theorem secondVariation1D_apply (L μ : ℝ) (u v w : ℝ → ℝ) :
    secondVariation1D L μ u v w =
      ∫ x in (0 : ℝ)..L, μ * (1 + ((1 + deriv u x) ^ 2)⁻¹) * deriv v x * deriv w x := by rfl

/-- Normalized axial stress first integral `H(x) = (1 / μ) ∫_x^L B(s) ds + pBar / μ`. -/
noncomputable def normalizedStressIntegral (L μ pBar : ℝ) (B : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / μ) * (∫ s in x..L, B s) + pBar / μ

theorem normalizedStressIntegral_def (L μ pBar : ℝ) (B : ℝ → ℝ) :
    normalizedStressIntegral L μ pBar B =
      fun x ↦ (1 / μ) * (∫ s in x..L, B s) + pBar / μ := by rfl

@[simp, grind =] theorem normalizedStressIntegral_apply (L μ pBar : ℝ) (B : ℝ → ℝ) (x : ℝ) :
    normalizedStressIntegral L μ pBar B x = (1 / μ) * (∫ s in x..L, B s) + pBar / μ := by rfl

/-- Closed-form physically admissible principal stretch `(H(x) + √(H(x)^2 + 4)) / 2`. -/
noncomputable def exactStretch1D (L μ pBar : ℝ) (B : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * (normalizedStressIntegral L μ pBar B x +
    Real.sqrt (normalizedStressIntegral L μ pBar B x ^ 2 + 4))

theorem exactStretch1D_def (L μ pBar : ℝ) (B : ℝ → ℝ) :
    exactStretch1D L μ pBar B = fun x ↦
      (1 / 2) * (normalizedStressIntegral L μ pBar B x +
        Real.sqrt (normalizedStressIntegral L μ pBar B x ^ 2 + 4)) := by rfl

@[simp, grind =] theorem exactStretch1D_apply (L μ pBar : ℝ) (B : ℝ → ℝ) (x : ℝ) :
    exactStretch1D L μ pBar B x =
      (1 / 2) * (normalizedStressIntegral L μ pBar B x +
        Real.sqrt (normalizedStressIntegral L μ pBar B x ^ 2 + 4)) := by rfl

/-- Closed-form exact analytical displacement `uBar + ∫_0^x (exactStretch1D(s) - 1) ds`. -/
noncomputable def exactDisplacement1D (L μ uBar pBar : ℝ) (B : ℝ → ℝ) (x : ℝ) : ℝ :=
  uBar + ∫ s in (0 : ℝ)..x, (exactStretch1D L μ pBar B s - 1)

theorem exactDisplacement1D_def (L μ uBar pBar : ℝ) (B : ℝ → ℝ) :
    exactDisplacement1D L μ uBar pBar B =
      fun x ↦ uBar + ∫ s in (0 : ℝ)..x, (exactStretch1D L μ pBar B s - 1) := by rfl

@[simp, grind =] theorem exactDisplacement1D_apply (L μ uBar pBar : ℝ) (B : ℝ → ℝ) (x : ℝ) :
    exactDisplacement1D L μ uBar pBar B x =
      uBar + ∫ s in (0 : ℝ)..x, (exactStretch1D L μ pBar B s - 1) := by rfl

/-! ### 2. Taylor and Inverse Hyperbolic Tangent Energy Approximations -/

/-- Degree-`n` Taylor polynomial `∑_{k=1}^n ((-1)^(k+1) / k) ξ^k` of `log (1 + ξ)` at `ξ = 0`. -/
noncomputable def logTaylorPoly (n : ℕ) (ξ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (k + 1) / (k : ℝ)) * ξ ^ k

theorem logTaylorPoly_def (n : ℕ) :
    logTaylorPoly n = fun ξ ↦ ∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (k + 1) / (k : ℝ)) * ξ ^ k := by
  rfl

@[simp, grind =] theorem logTaylorPoly_apply (n : ℕ) (ξ : ℝ) :
    logTaylorPoly n ξ = ∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (k + 1) / (k : ℝ)) * ξ ^ k := by rfl

/-- Truncated polynomial Neo-Hookean strain energy density substituting `logTaylorPoly` for
`Real.log (1 + ξ)`. -/
noncomputable def neoHookeanTaylorDensity (n : ℕ) (μ ξ : ℝ) : ℝ :=
  μ * (ξ + (1 / 2) * ξ ^ 2 - logTaylorPoly n ξ)

theorem neoHookeanTaylorDensity_def (n : ℕ) (μ : ℝ) :
    neoHookeanTaylorDensity n μ = fun ξ ↦ μ * (ξ + (1 / 2) * ξ ^ 2 - logTaylorPoly n ξ) := by rfl

@[simp, grind =] theorem neoHookeanTaylorDensity_apply (n : ℕ) (μ ξ : ℝ) :
    neoHookeanTaylorDensity n μ ξ = μ * (ξ + (1 / 2) * ξ ^ 2 - logTaylorPoly n ξ) := by rfl

/-- Body-force contribution `-∫_0^L B(x) u(x) dx` to the continuum energy functional. -/
noncomputable def energyBodyTerm (L : ℝ) (B u : ℝ → ℝ) : ℝ := -∫ x in (0 : ℝ)..L, B x * u x

theorem energyBodyTerm_def (L : ℝ) (B : ℝ → ℝ) :
    energyBodyTerm L B = fun u ↦ -∫ x in (0 : ℝ)..L, B x * u x := by rfl

@[simp, grind =] theorem energyBodyTerm_apply (L : ℝ) (B u : ℝ → ℝ) :
    energyBodyTerm L B u = -∫ x in (0 : ℝ)..L, B x * u x := by rfl

/-- Quadratic strain-energy contribution `∫_0^L μ (u'(x))^2 dx` in the Taylor approximation. -/
noncomputable def energyQuadTerm (L μ : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, μ * (deriv u x) ^ 2

theorem energyQuadTerm_def (L μ : ℝ) :
    energyQuadTerm L μ = fun u ↦ ∫ x in (0 : ℝ)..L, μ * (deriv u x) ^ 2 := by rfl

@[simp, grind =] theorem energyQuadTerm_apply (L μ : ℝ) (u : ℝ → ℝ) :
    energyQuadTerm L μ u = ∫ x in (0 : ℝ)..L, μ * (deriv u x) ^ 2 := by rfl

/-- Degree-`i` strain-energy contribution `((-1)^i / i) ∫_0^L μ (u'(x))^i dx`. -/
noncomputable def energyHigherTerm (i : ℕ) (L μ : ℝ) (u : ℝ → ℝ) : ℝ :=
  ((-1 : ℝ) ^ i / (i : ℝ)) * ∫ x in (0 : ℝ)..L, μ * (deriv u x) ^ i

theorem energyHigherTerm_def (i : ℕ) (L μ : ℝ) :
    energyHigherTerm i L μ =
      fun u ↦ ((-1 : ℝ) ^ i / (i : ℝ)) * ∫ x in (0 : ℝ)..L, μ * (deriv u x) ^ i := by rfl

@[simp, grind =] theorem energyHigherTerm_apply (i : ℕ) (L μ : ℝ) (u : ℝ → ℝ) :
    energyHigherTerm i L μ u =
      ((-1 : ℝ) ^ i / (i : ℝ)) * ∫ x in (0 : ℝ)..L, μ * (deriv u x) ^ i := by rfl

/-- Truncated order-`n` Taylor polynomial approximation of the Neo-Hookean potential energy. -/
noncomputable def taylorPotentialEnergy1D (n : ℕ) (L μ pBar : ℝ) (B u : ℝ → ℝ) : ℝ :=
  energyBodyTerm L B u + energyQuadTerm L μ u +
    (∑ i ∈ Finset.Icc 3 n, energyHigherTerm i L μ u) - pBar * u L

theorem taylorPotentialEnergy1D_def (n : ℕ) (L μ pBar : ℝ) (B : ℝ → ℝ) :
    taylorPotentialEnergy1D n L μ pBar B = fun u ↦
      energyBodyTerm L B u + energyQuadTerm L μ u +
        (∑ i ∈ Finset.Icc 3 n, energyHigherTerm i L μ u) - pBar * u L := by rfl

@[simp, grind =] theorem taylorPotentialEnergy1D_apply (n : ℕ) (L μ pBar : ℝ) (B u : ℝ → ℝ) :
    taylorPotentialEnergy1D n L μ pBar B u =
      energyBodyTerm L B u + energyQuadTerm L μ u +
        (∑ i ∈ Finset.Icc 3 n, energyHigherTerm i L μ u) - pBar * u L := by rfl

/-- Auxiliary rational variable `ξ / (ξ + 2)` mapping `(-1, ∞)` into `(-1, 1)`. -/
noncomputable def ihtRatio (ξ : ℝ) : ℝ := ξ / (ξ + 2)

theorem ihtRatio_def : ihtRatio = fun ξ ↦ ξ / (ξ + 2) := by rfl

@[simp, grind =] theorem ihtRatio_apply (ξ : ℝ) : ihtRatio ξ = ξ / (ξ + 2) := by rfl

/-- `n`-term inverse hyperbolic tangent approximation to `Real.log (1 + ξ)`. -/
noncomputable def logIhtPoly (n : ℕ) (ξ : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range n, (1 / (2 * (k : ℝ) + 1)) * (ihtRatio ξ) ^ (2 * k + 1)

theorem logIhtPoly_def (n : ℕ) :
    logIhtPoly n = fun ξ ↦
      2 * ∑ k ∈ Finset.range n, (1 / (2 * (k : ℝ) + 1)) * (ihtRatio ξ) ^ (2 * k + 1) := by rfl

@[simp, grind =] theorem logIhtPoly_apply (n : ℕ) (ξ : ℝ) :
    logIhtPoly n ξ =
      2 * ∑ k ∈ Finset.range n, (1 / (2 * (k : ℝ) + 1)) * (ihtRatio ξ) ^ (2 * k + 1) := by rfl

/-- Augmented two-term IHT penalty energy functional with auxiliary field `y` and penalty `pen`. -/
noncomputable def ihtPenaltyEnergy1D (L μ pBar pen : ℝ) (B u y : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L,
    (μ * (deriv u x + (1 / 2) * (deriv u x) ^ 2 - 2 * (y x + (1 / 3) * (y x) ^ 3)) -
      B x * u x + (pen / 2) * (deriv u x * y x + 2 * y x - deriv u x) ^ 2)) - pBar * u L

theorem ihtPenaltyEnergy1D_def (L μ pBar pen : ℝ) (B : ℝ → ℝ) :
    ihtPenaltyEnergy1D L μ pBar pen B = fun u y ↦
      (∫ x in (0 : ℝ)..L,
        (μ * (deriv u x + (1 / 2) * (deriv u x) ^ 2 - 2 * (y x + (1 / 3) * (y x) ^ 3)) -
          B x * u x + (pen / 2) * (deriv u x * y x + 2 * y x - deriv u x) ^ 2)) -
        pBar * u L := by rfl

@[simp, grind =] theorem ihtPenaltyEnergy1D_apply (L μ pBar pen : ℝ) (B u y : ℝ → ℝ) :
    ihtPenaltyEnergy1D L μ pBar pen B u y =
      (∫ x in (0 : ℝ)..L,
        (μ * (deriv u x + (1 / 2) * (deriv u x) ^ 2 - 2 * (y x + (1 / 3) * (y x) ^ 3)) -
          B x * u x + (pen / 2) * (deriv u x * y x + 2 * y x - deriv u x) ^ 2)) -
        pBar * u L := by rfl

/-! ### 3. First- and Second-Order Finite Element Discretizations -/

/-- Physical length `X e.succ - X e.castSucc` of mesh element `e`. -/
def meshStep {N : ℕ} (X : Fin (N + 1) → ℝ) (e : Fin N) : ℝ := X e.succ - X e.castSucc

theorem meshStep_def {N : ℕ} (X : Fin (N + 1) → ℝ) :
    meshStep X = fun e ↦ X e.succ - X e.castSucc := by rfl

@[simp, grind =] theorem meshStep_apply {N : ℕ} (X : Fin (N + 1) → ℝ) (e : Fin N) :
    meshStep X e = X e.succ - X e.castSucc := by rfl

/-- Two-point Gauss–Legendre quadrature nodes `∓ 1 / √3` on `[-1, 1]`. -/
noncomputable def refGaussPoint (g : Fin 2) : ℝ :=
  match g with | ⟨0, _⟩ => -1 / Real.sqrt 3 | ⟨1, _⟩ => 1 / Real.sqrt 3

theorem refGaussPoint_def :
    refGaussPoint = fun g ↦
      match g with | ⟨0, _⟩ => -1 / Real.sqrt 3 | ⟨1, _⟩ => 1 / Real.sqrt 3 := by rfl

@[simp, grind =] theorem refGaussPoint_zero : refGaussPoint 0 = -1 / Real.sqrt 3 := by rfl
@[simp, grind =] theorem refGaussPoint_one : refGaussPoint 1 = 1 / Real.sqrt 3 := by rfl

/-- First-order Gauss–Legendre interpolation weight `(√3 + 1) / (2 √3)`. -/
noncomputable def gaussAlpha : ℝ := (Real.sqrt 3 + 1) / (2 * Real.sqrt 3)

theorem gaussAlpha_def : gaussAlpha = (Real.sqrt 3 + 1) / (2 * Real.sqrt 3) := by rfl

/-- Physical coordinate of Gauss point `g` inside element `[X e.castSucc, X e.succ]`. -/
noncomputable def elemGaussCoord {N : ℕ} (X : Fin (N + 1) → ℝ) (e : Fin N) (g : Fin 2) : ℝ :=
  (X e.castSucc + X e.succ) / 2 + (meshStep X e / 2) * refGaussPoint g

theorem elemGaussCoord_def {N : ℕ} (X : Fin (N + 1) → ℝ) (e : Fin N) :
    elemGaussCoord X e =
      fun g ↦ (X e.castSucc + X e.succ) / 2 + (meshStep X e / 2) * refGaussPoint g := by rfl

@[simp, grind =] theorem elemGaussCoord_apply {N : ℕ} (X : Fin (N + 1) → ℝ) (e : Fin N)
    (g : Fin 2) :
    elemGaussCoord X e g =
      (X e.castSucc + X e.succ) / 2 + (meshStep X e / 2) * refGaussPoint g := by rfl

/-- Reference linear Lagrange shape functions on `[-1, 1]`. -/
noncomputable def refLinearShape (i : Fin 2) (ξ : ℝ) : ℝ :=
  FiniteElement.linearLagrangeShape (-1) 1 i ξ

theorem refLinearShape_def (i : Fin 2) :
    refLinearShape i = FiniteElement.linearLagrangeShape (-1) 1 i := by rfl

@[simp, grind =] theorem refLinearShape_apply (i : Fin 2) (ξ : ℝ) :
    refLinearShape i ξ = FiniteElement.linearLagrangeShape (-1) 1 i ξ := by rfl

/-- Constant derivatives of the reference linear Lagrange shape functions on `[-1, 1]`. -/
noncomputable def refLinearShapeDeriv (i : Fin 2) : ℝ :=
  FiniteElement.linearLagrangeShapeDeriv (-1) 1 i

theorem refLinearShapeDeriv_def :
    refLinearShapeDeriv = FiniteElement.linearLagrangeShapeDeriv (-1) 1 := by rfl

@[simp, grind =] theorem refLinearShapeDeriv_apply (i : Fin 2) :
    refLinearShapeDeriv i = FiniteElement.linearLagrangeShapeDeriv (-1) 1 i := by rfl

/-- Evaluation coefficients `α_i^(I,g)` of the reference linear shape functions at Gauss points. -/
noncomputable def alphaI (i g : Fin 2) : ℝ := refLinearShape i (refGaussPoint g)

theorem alphaI_def (i g : Fin 2) : alphaI i g = refLinearShape i (refGaussPoint g) := by rfl

@[simp, grind =] theorem alphaI_apply (i g : Fin 2) :
    alphaI i g = refLinearShape i (refGaussPoint g) := by rfl

/-- Derivative coefficients `α_i^(II,g)` of the reference linear shape functions on `[-1, 1]`. -/
noncomputable def alphaII (i : Fin 2) : ℝ := refLinearShapeDeriv i

theorem alphaII_def (i : Fin 2) : alphaII i = refLinearShapeDeriv i := by rfl

@[simp, grind =] theorem alphaII_apply (i : Fin 2) : alphaII i = refLinearShapeDeriv i := by rfl

/-- Reference quadratic Lagrange shape functions on `[-1, 1]` with nodes `-1, 0, 1`. -/
noncomputable def refQuadShape (i : Fin 3) (ξ : ℝ) : ℝ :=
  FiniteElement.quadLagrangeShape (-1) 0 1 i ξ

theorem refQuadShape_def (i : Fin 3) :
    refQuadShape i = FiniteElement.quadLagrangeShape (-1) 0 1 i := by rfl

@[simp, grind =] theorem refQuadShape_apply (i : Fin 3) (ξ : ℝ) :
    refQuadShape i ξ = FiniteElement.quadLagrangeShape (-1) 0 1 i ξ := by rfl

/-- First derivatives of the reference quadratic Lagrange shape functions on `[-1, 1]`. -/
noncomputable def refQuadShapeDeriv (i : Fin 3) (ξ : ℝ) : ℝ :=
  FiniteElement.quadLagrangeShapeDeriv (-1) 0 1 i ξ

theorem refQuadShapeDeriv_def (i : Fin 3) :
    refQuadShapeDeriv i = FiniteElement.quadLagrangeShapeDeriv (-1) 0 1 i := by rfl

@[simp, grind =] theorem refQuadShapeDeriv_apply (i : Fin 3) (ξ : ℝ) :
    refQuadShapeDeriv i ξ = FiniteElement.quadLagrangeShapeDeriv (-1) 0 1 i ξ := by rfl

/-- Evaluation coefficients `β_i^(I,g)` of the reference quadratic shape functions at Gauss
points. -/
noncomputable def betaI (i : Fin 3) (g : Fin 2) : ℝ := refQuadShape i (refGaussPoint g)

theorem betaI_def (i : Fin 3) (g : Fin 2) : betaI i g = refQuadShape i (refGaussPoint g) := by rfl

@[simp, grind =] theorem betaI_apply (i : Fin 3) (g : Fin 2) :
    betaI i g = refQuadShape i (refGaussPoint g) := by rfl

/-- Derivative coefficients `β_i^(II,g)` of the reference quadratic shape functions at Gauss
points. -/
noncomputable def betaII (i : Fin 3) (g : Fin 2) : ℝ := refQuadShapeDeriv i (refGaussPoint g)

theorem betaII_def (i : Fin 3) (g : Fin 2) :
    betaII i g = refQuadShapeDeriv i (refGaussPoint g) := by rfl

@[simp, grind =] theorem betaII_apply (i : Fin 3) (g : Fin 2) :
    betaII i g = refQuadShapeDeriv i (refGaussPoint g) := by rfl

/-- Global first-order (`P¹`) finite element field reconstructed via `globalHatBasis`. -/
noncomputable def p1Field {M : ℕ} (X : Fin (M + 2) → ℝ) (u : Fin (M + 2) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (M + 2), u i * FiniteElement.globalHatBasis X i x

theorem p1Field_def {M : ℕ} (X u : Fin (M + 2) → ℝ) :
    p1Field X u = fun x ↦ ∑ i : Fin (M + 2), u i * FiniteElement.globalHatBasis X i x := by rfl

@[simp, grind =] theorem p1Field_apply {M : ℕ} (X u : Fin (M + 2) → ℝ) (x : ℝ) :
    p1Field X u x = ∑ i : Fin (M + 2), u i * FiniteElement.globalHatBasis X i x := by rfl

/-- Global second-order (`P²`) finite element field with midpoint interior nodes reconstructed via
`FiniteElement.globalQuadBasis`. -/
noncomputable def p2Field {M : ℕ} (X : Fin (M + 2) → ℝ) (u : Fin (2 * M + 3) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (2 * M + 3),
    u i * FiniteElement.globalQuadBasis X (FiniteElement.midpointNodes X) i x

theorem p2Field_def {M : ℕ} (X : Fin (M + 2) → ℝ) (u : Fin (2 * M + 3) → ℝ) :
    p2Field X u = fun x ↦ ∑ i : Fin (2 * M + 3),
      u i * FiniteElement.globalQuadBasis X (FiniteElement.midpointNodes X) i x := by rfl

@[simp, grind =] theorem p2Field_apply {M : ℕ} (X : Fin (M + 2) → ℝ) (u : Fin (2 * M + 3) → ℝ)
    (x : ℝ) :
    p2Field X u x = ∑ i : Fin (2 * M + 3),
      u i * FiniteElement.globalQuadBasis X (FiniteElement.midpointNodes X) i x := by rfl

/-- Elementwise slope `(u e.succ - u e.castSucc) / h e` of a first-order finite element field. -/
noncomputable def p1ElemDeriv {N : ℕ} (h : Fin N → ℝ) (u : Fin (N + 1) → ℝ) (e : Fin N) : ℝ :=
  (u e.succ - u e.castSucc) / h e

theorem p1ElemDeriv_def {N : ℕ} (h : Fin N → ℝ) (u : Fin (N + 1) → ℝ) :
    p1ElemDeriv h u = fun e ↦ (u e.succ - u e.castSucc) / h e := by rfl

@[simp, grind =] theorem p1ElemDeriv_apply {N : ℕ} (h : Fin N → ℝ) (u : Fin (N + 1) → ℝ)
    (e : Fin N) : p1ElemDeriv h u e = (u e.succ - u e.castSucc) / h e := by rfl

/-- Discrete first-order finite element quadratic strain energy
`μ ∑_e h_e ((u_{e+1} - u_e) / h_e)^2`. -/
noncomputable def p1QuadEnergy {N : ℕ} (μ : ℝ) (h : Fin N → ℝ) (u : Fin (N + 1) → ℝ) : ℝ :=
  μ * ∑ e : Fin N, h e * (p1ElemDeriv h u e) ^ 2

theorem p1QuadEnergy_def {N : ℕ} (μ : ℝ) (h : Fin N → ℝ) :
    p1QuadEnergy μ h = fun u ↦ μ * ∑ e : Fin N, h e * (p1ElemDeriv h u e) ^ 2 := by rfl

@[simp, grind =] theorem p1QuadEnergy_apply {N : ℕ} (μ : ℝ) (h : Fin N → ℝ)
    (u : Fin (N + 1) → ℝ) :
    p1QuadEnergy μ h u = μ * ∑ e : Fin N, h e * (p1ElemDeriv h u e) ^ 2 := by rfl

/-- Discrete first-order finite element degree-`i` strain energy
`μ ((-1)^i / i) ∑_e h_e ((u_{e+1} - u_e) / h_e)^i`. -/
noncomputable def p1HigherEnergy (i : ℕ) {N : ℕ} (μ : ℝ) (h : Fin N → ℝ)
    (u : Fin (N + 1) → ℝ) : ℝ :=
  μ * ((-1 : ℝ) ^ i / (i : ℝ)) * ∑ e : Fin N, h e * (p1ElemDeriv h u e) ^ i

theorem p1HigherEnergy_def (i : ℕ) {N : ℕ} (μ : ℝ) (h : Fin N → ℝ) :
    p1HigherEnergy i μ h =
      fun u ↦ μ * ((-1 : ℝ) ^ i / (i : ℝ)) * ∑ e : Fin N, h e * (p1ElemDeriv h u e) ^ i := by rfl

@[simp, grind =] theorem p1HigherEnergy_apply (i : ℕ) {N : ℕ} (μ : ℝ) (h : Fin N → ℝ)
    (u : Fin (N + 1) → ℝ) :
    p1HigherEnergy i μ h u =
      μ * ((-1 : ℝ) ^ i / (i : ℝ)) * ∑ e : Fin N, h e * (p1ElemDeriv h u e) ^ i := by rfl

/-- Unsigned two-point Gauss–Legendre quadrature sum of `∫_0^L B(x) \tilde{u}(x) dx` over `N`
first-order elements. -/
noncomputable def p1BodyForceQuadrature {N : ℕ} (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : ℝ :=
  ∑ e : Fin N, ∑ g : Fin 2,
    (meshStep X e / 2) * B (elemGaussCoord X e g) *
      (u e.castSucc * alphaI 0 g + u e.succ * alphaI 1 g)

theorem p1BodyForceQuadrature_def {N : ℕ} (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ) :
    p1BodyForceQuadrature X B = fun u ↦ ∑ e : Fin N, ∑ g : Fin 2,
      (meshStep X e / 2) * B (elemGaussCoord X e g) *
        (u e.castSucc * alphaI 0 g + u e.succ * alphaI 1 g) := by rfl

@[simp, grind =] theorem p1BodyForceQuadrature_apply {N : ℕ} (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) :
    p1BodyForceQuadrature X B u = ∑ e : Fin N, ∑ g : Fin 2,
      (meshStep X e / 2) * B (elemGaussCoord X e g) *
        (u e.castSucc * alphaI 0 g + u e.succ * alphaI 1 g) := by rfl

/-- Signed discrete first-order body-force potential energy `-p1BodyForceQuadrature X B u`. -/
noncomputable def p1BodyEnergy {N : ℕ} (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : ℝ := -p1BodyForceQuadrature X B u

theorem p1BodyEnergy_def {N : ℕ} (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ) :
    p1BodyEnergy X B = fun u ↦ -p1BodyForceQuadrature X B u := by rfl

@[simp, grind =] theorem p1BodyEnergy_apply {N : ℕ} (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) : p1BodyEnergy X B u = -p1BodyForceQuadrature X B u := by rfl

/-- Total discrete order-`nOrd` Taylor potential energy for first-order finite elements. -/
noncomputable def p1TaylorEnergy (nOrd : ℕ) {N : ℕ} (μ pBar : ℝ) (X : Fin (N + 1) → ℝ)
    (B : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : ℝ :=
  p1BodyEnergy X B u + p1QuadEnergy μ (meshStep X) u +
    (∑ i ∈ Finset.Icc 3 nOrd, p1HigherEnergy i μ (meshStep X) u) - pBar * u (Fin.last N)

theorem p1TaylorEnergy_def (nOrd : ℕ) {N : ℕ} (μ pBar : ℝ) (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ) :
    p1TaylorEnergy nOrd μ pBar X B = fun u ↦
      p1BodyEnergy X B u + p1QuadEnergy μ (meshStep X) u +
        (∑ i ∈ Finset.Icc 3 nOrd, p1HigherEnergy i μ (meshStep X) u) -
          pBar * u (Fin.last N) := by rfl

@[simp, grind =] theorem p1TaylorEnergy_apply (nOrd : ℕ) {N : ℕ} (μ pBar : ℝ)
    (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    p1TaylorEnergy nOrd μ pBar X B u =
      p1BodyEnergy X B u + p1QuadEnergy μ (meshStep X) u +
        (∑ i ∈ Finset.Icc 3 nOrd, p1HigherEnergy i μ (meshStep X) u) -
          pBar * u (Fin.last N) := by rfl

/-- Discrete augmented IHT penalty energy for first-order displacement `u` and piecewise-constant
auxiliary field `y`. -/
noncomputable def p1IhtPenaltyEnergy {N : ℕ} (μ pBar pen : ℝ) (X : Fin (N + 1) → ℝ)
    (B : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (y : Fin N → ℝ) : ℝ :=
  (∑ e : Fin N, meshStep X e *
    (μ * (p1ElemDeriv (meshStep X) u e + (1 / 2) * (p1ElemDeriv (meshStep X) u e) ^ 2 -
        2 * (y e + (1 / 3) * (y e) ^ 3)) +
      (pen / 2) *
        (y e * (p1ElemDeriv (meshStep X) u e + 2) - p1ElemDeriv (meshStep X) u e) ^ 2)) -
    p1BodyForceQuadrature X B u - pBar * u (Fin.last N)

theorem p1IhtPenaltyEnergy_def {N : ℕ} (μ pBar pen : ℝ) (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ) :
    p1IhtPenaltyEnergy μ pBar pen X B = fun u y ↦
      (∑ e : Fin N, meshStep X e *
        (μ * (p1ElemDeriv (meshStep X) u e + (1 / 2) * (p1ElemDeriv (meshStep X) u e) ^ 2 -
            2 * (y e + (1 / 3) * (y e) ^ 3)) +
          (pen / 2) *
            (y e * (p1ElemDeriv (meshStep X) u e + 2) - p1ElemDeriv (meshStep X) u e) ^ 2)) -
        p1BodyForceQuadrature X B u - pBar * u (Fin.last N) := by rfl

@[simp, grind =] theorem p1IhtPenaltyEnergy_apply {N : ℕ} (μ pBar pen : ℝ) (X : Fin (N + 1) → ℝ)
    (B : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (y : Fin N → ℝ) :
    p1IhtPenaltyEnergy μ pBar pen X B u y =
      (∑ e : Fin N, meshStep X e *
        (μ * (p1ElemDeriv (meshStep X) u e + (1 / 2) * (p1ElemDeriv (meshStep X) u e) ^ 2 -
            2 * (y e + (1 / 3) * (y e) ^ 3)) +
          (pen / 2) *
            (y e * (p1ElemDeriv (meshStep X) u e + 2) - p1ElemDeriv (meshStep X) u e) ^ 2)) -
        p1BodyForceQuadrature X B u - pBar * u (Fin.last N) := by rfl

/-- Local-to-global node index `2 * e + j` for `Nel` second-order (`P²`) elements. -/
def p2LocalNode (Nel : ℕ) (e : Fin Nel) (j : Fin 3) : Fin (2 * Nel + 1) :=
  ⟨2 * e.val + j.val, by omega⟩

theorem p2LocalNode_def (Nel : ℕ) (e : Fin Nel) (j : Fin 3) :
    p2LocalNode Nel e j = ⟨2 * e.val + j.val, by omega⟩ := by rfl

@[simp, grind =] theorem p2LocalNode_val (Nel : ℕ) (e : Fin Nel) (j : Fin 3) :
    (p2LocalNode Nel e j).val = 2 * e.val + j.val := by rfl

/-- Discrete second-order (`P²`) quadratic strain energy under two-point Gauss quadrature. -/
noncomputable def p2QuadEnergy {Nel : ℕ} (μ : ℝ) (h : Fin Nel → ℝ)
    (u : Fin (2 * Nel + 1) → ℝ) : ℝ :=
  μ * ∑ e : Fin Nel, ∑ g : Fin 2,
    (2 / h e) * (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaII j g) ^ 2

theorem p2QuadEnergy_def {Nel : ℕ} (μ : ℝ) (h : Fin Nel → ℝ) :
    p2QuadEnergy μ h = fun u ↦ μ * ∑ e : Fin Nel, ∑ g : Fin 2,
      (2 / h e) * (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaII j g) ^ 2 := by rfl

@[simp, grind =] theorem p2QuadEnergy_apply {Nel : ℕ} (μ : ℝ) (h : Fin Nel → ℝ)
    (u : Fin (2 * Nel + 1) → ℝ) :
    p2QuadEnergy μ h u = μ * ∑ e : Fin Nel, ∑ g : Fin 2,
      (2 / h e) * (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaII j g) ^ 2 := by rfl

/-- Discrete second-order (`P²`) degree-`k` strain energy under two-point Gauss quadrature. -/
noncomputable def p2HigherEnergy (k : ℕ) {Nel : ℕ} (μ : ℝ) (h : Fin Nel → ℝ)
    (u : Fin (2 * Nel + 1) → ℝ) : ℝ :=
  μ * ((-1 : ℝ) ^ k / (k : ℝ)) * ∑ e : Fin Nel, ∑ g : Fin 2,
    (2 / h e) ^ (k - 1) * (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaII j g) ^ k

theorem p2HigherEnergy_def (k : ℕ) {Nel : ℕ} (μ : ℝ) (h : Fin Nel → ℝ) :
    p2HigherEnergy k μ h = fun u ↦ μ * ((-1 : ℝ) ^ k / (k : ℝ)) * ∑ e : Fin Nel, ∑ g : Fin 2,
      (2 / h e) ^ (k - 1) * (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaII j g) ^ k := by rfl

@[simp, grind =] theorem p2HigherEnergy_apply (k : ℕ) {Nel : ℕ} (μ : ℝ) (h : Fin Nel → ℝ)
    (u : Fin (2 * Nel + 1) → ℝ) :
    p2HigherEnergy k μ h u = μ * ((-1 : ℝ) ^ k / (k : ℝ)) * ∑ e : Fin Nel, ∑ g : Fin 2,
      (2 / h e) ^ (k - 1) * (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaII j g) ^ k := by rfl

/-- Discrete second-order (`P²`) body-force energy under two-point Gauss quadrature. -/
noncomputable def p2BodyEnergy {Nel : ℕ} (X : Fin (Nel + 1) → ℝ) (B : ℝ → ℝ)
    (u : Fin (2 * Nel + 1) → ℝ) : ℝ :=
  -∑ e : Fin Nel, ∑ g : Fin 2,
    (meshStep X e / 2) * (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaI j g) *
      B (elemGaussCoord X e g)

theorem p2BodyEnergy_def {Nel : ℕ} (X : Fin (Nel + 1) → ℝ) (B : ℝ → ℝ) :
    p2BodyEnergy X B = fun u ↦ -∑ e : Fin Nel, ∑ g : Fin 2,
      (meshStep X e / 2) * (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaI j g) *
        B (elemGaussCoord X e g) := by rfl

@[simp, grind =] theorem p2BodyEnergy_apply {Nel : ℕ} (X : Fin (Nel + 1) → ℝ) (B : ℝ → ℝ)
    (u : Fin (2 * Nel + 1) → ℝ) :
    p2BodyEnergy X B u = -∑ e : Fin Nel, ∑ g : Fin 2,
      (meshStep X e / 2) * (∑ j : Fin 3, u (p2LocalNode Nel e j) * betaI j g) *
        B (elemGaussCoord X e g) := by rfl

/-- Total discrete order-`nOrd` Taylor potential energy for second-order (`P²`) finite elements. -/
noncomputable def p2TaylorEnergy (nOrd : ℕ) {Nel : ℕ} (μ pBar : ℝ) (X : Fin (Nel + 1) → ℝ)
    (B : ℝ → ℝ) (u : Fin (2 * Nel + 1) → ℝ) : ℝ :=
  p2BodyEnergy X B u + p2QuadEnergy μ (meshStep X) u +
    (∑ k ∈ Finset.Icc 3 nOrd, p2HigherEnergy k μ (meshStep X) u) - pBar * u (Fin.last (2 * Nel))

theorem p2TaylorEnergy_def (nOrd : ℕ) {Nel : ℕ} (μ pBar : ℝ) (X : Fin (Nel + 1) → ℝ)
    (B : ℝ → ℝ) :
    p2TaylorEnergy nOrd μ pBar X B = fun u ↦
      p2BodyEnergy X B u + p2QuadEnergy μ (meshStep X) u +
        (∑ k ∈ Finset.Icc 3 nOrd, p2HigherEnergy k μ (meshStep X) u) -
          pBar * u (Fin.last (2 * Nel)) := by rfl

@[simp, grind =] theorem p2TaylorEnergy_apply (nOrd : ℕ) {Nel : ℕ} (μ pBar : ℝ)
    (X : Fin (Nel + 1) → ℝ) (B : ℝ → ℝ) (u : Fin (2 * Nel + 1) → ℝ) :
    p2TaylorEnergy nOrd μ pBar X B u =
      p2BodyEnergy X B u + p2QuadEnergy μ (meshStep X) u +
        (∑ k ∈ Finset.Icc 3 nOrd, p2HigherEnergy k μ (meshStep X) u) -
          pBar * u (Fin.last (2 * Nel)) := by rfl

end Papers.arxiv_2605_29181
