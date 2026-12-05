module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Klein, Benjamin Sanderse, Pedro
   Costa, Rene Pecnik, Ruud Henkes, "Generalized Tadmor Conditions and Structure-Preserving
   Numerical Fluxes for the Compressible Flow of Real Gases", arXiv:2603.15112 (v1),
   https://arxiv.org/abs/2603.15112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Core Definitions for Generalized Tadmor Conditions and Secondary Structures

This module defines the differential and semi-discrete mathematical objects of
`arXiv:2603.15112v1` (Sections 2 and 3.1-3.3, Appendix A) on canonical Euclidean state spaces and
upstream two-point numerical flux predicates from
`PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux`.

## Main declarations

- `Papers.arxiv_2603_15112.partialTimeWithin`, `Papers.arxiv_2603_15112.partialSpace`,
  `Papers.arxiv_2603_15112.IsSmoothSpacetimeField`,
  `Papers.arxiv_2603_15112.IsConservationLawSolution`: multi-dimensional conservation laws on
  open state sets.
- `Papers.arxiv_2603_15112.EntropyPair`, `Papers.arxiv_2603_15112.entropyFluxPotential`,
  `Papers.arxiv_2603_15112.SatisfiesEntropyPrimalCompatibility`,
  `Papers.arxiv_2603_15112.SatisfiesEntropyDualCompatibility`,
  `Papers.arxiv_2603_15112.SatisfiesEntropyConservationLaw`: classical convex entropy analysis.
- `Papers.arxiv_2603_15112.SecondaryStructure`,
  `Papers.arxiv_2603_15112.SecondaryStructure.IsConservative`,
  `Papers.arxiv_2603_15112.fluxResidual`,
  `Papers.arxiv_2603_15112.SatisfiesGeneralizedPrimalCompatibility`,
  `Papers.arxiv_2603_15112.SatisfiesGeneralizedDualCompatibility`,
  `Papers.arxiv_2603_15112.SatisfiesSecondaryBalanceLaw`,
  `Papers.arxiv_2603_15112.hessian`, `Papers.arxiv_2603_15112.SatisfiesNullConsistency`:
  general non-convex secondary structures and differential null-consistency.
- `Papers.arxiv_2603_15112.GridIndex`, `Papers.arxiv_2603_15112.gridUnit`,
  `Papers.arxiv_2603_15112.avg`, `Papers.arxiv_2603_15112.jump`,
  `Papers.arxiv_2603_15112.SatisfiesSemiDiscreteSchemeAt`,
  `Papers.arxiv_2603_15112.numericalSecondaryFlux`,
  `Papers.arxiv_2603_15112.SatisfiesTadmorCondition`,
  `Papers.arxiv_2603_15112.SatisfiesDiscreteEntropyConservationAt`,
  `Papers.arxiv_2603_15112.IsAntiSymmetricFlux`,
  `Papers.arxiv_2603_15112.IsConsistentWorkTerm`,
  `Papers.arxiv_2603_15112.SatisfiesWeakDiscreteNullConsistency`,
  `Papers.arxiv_2603_15112.SatisfiesGeneralizedTadmor`,
  `Papers.arxiv_2603_15112.SatisfiesDiscreteBalanceLawAt`: structure-preserving finite-volume
  schemes and generalized Tadmor conditions.

## Source correspondence

- `shortened_sections/differential.tex`: `\label{eq:cl}`, Definition
  (Secondary structures, lines 67-69),
  `\label{eq:solvacond}`.
- `shortened_sections/discrete.tex`: `\label{eq:disc}`, `\label{def:tadmor}` /
  `\label{eq:tadcond}`, `\label{def:discnull}` /
  `\label{eq:weaknullcons}`, `\label{def:gentad}` / `\label{eq:gentadcond}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15112

open NumericalAnalysis.SummationByParts
open scoped InnerProductSpace

/-! ### 1. Spacetime Derivatives and Conservation Laws -/

/-- Temporal derivative `∂g/∂t` on the closed time interval `[0, tf]`. -/
def partialTimeWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tf : ℝ) (g : ℝ → E) (t : ℝ) : E :=
  derivWithin g (Set.Icc 0 tf) t

@[simp, grind =]
theorem partialTimeWithin_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tf : ℝ) (g : ℝ → E) (t : ℝ) :
    partialTimeWithin tf g t = derivWithin g (Set.Icc 0 tf) t := by
  rfl

/-- Spatial partial derivative `∂g/∂x_i` in coordinate direction `i : Fin d` on
`EuclideanSpace ℝ (Fin d)`. -/
def partialSpace {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (g : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) : E :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

@[simp, grind =]
theorem partialSpace_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (g : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) :
    partialSpace i g x = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  rfl

/-- A continuously differentiable spacetime field `u : ℝ^d × [0, tf] → U` with `tf > 0`. -/
def IsSmoothSpacetimeField {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (tf : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < tf ∧ ContDiffOn ℝ 1 (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 tf) ∧
    ∀ x, ∀ t ∈ Set.Icc 0 tf, u x t ∈ U

@[simp, grind =]
theorem isSmoothSpacetimeField_iff {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (tf : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsSmoothSpacetimeField U tf u ↔
      0 < tf ∧ ContDiffOn ℝ 1 (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 tf) ∧
        ∀ x, ∀ t ∈ Set.Icc 0 tf, u x t ∈ U := by
  rfl

/-- Smooth solution of the multi-dimensional conservation law `∂_t u + ∑_i ∂_{x_i}(f^i(u)) = 0` on
`ℝ^d × (0, tf]` taking values in `U`. -/
def IsConservationLawSolution {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (tf : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsSmoothSpacetimeField U tf u ∧
    ∀ x, ∀ t ∈ Set.Ioc 0 tf,
      partialTimeWithin tf (fun τ ↦ u x τ) t +
        ∑ i : Fin d, partialSpace i (fun y ↦ f i (u y t)) x = 0

@[simp, grind =]
theorem isConservationLawSolution_iff {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (tf : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsConservationLawSolution U f tf u ↔
      IsSmoothSpacetimeField U tf u ∧
        ∀ x, ∀ t ∈ Set.Ioc 0 tf,
          partialTimeWithin tf (fun τ ↦ u x τ) t +
            ∑ i : Fin d, partialSpace i (fun y ↦ f i (u y t)) x = 0 := by
  rfl

/-! ### 2. Entropy Pairs, Secondary Structures, and Differential Compatibility -/

/-- Primal entropy compatibility condition `⟨∇s(u), Df^i(u) δu⟩ = DF^i(u) δu` for all `u ∈ U`. -/
def SatisfiesEntropyPrimalCompatibility {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ i : Fin d, ∀ u ∈ U, ∀ δu : EuclideanSpace ℝ (Fin n),
    ⟪gradient s u, fderiv ℝ (f i) u δu⟫_ℝ = fderiv ℝ (F i) u δu

@[simp, grind =]
theorem satisfiesEntropyPrimalCompatibility_iff {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) :
    SatisfiesEntropyPrimalCompatibility U f s F ↔
      ∀ i : Fin d, ∀ u ∈ U, ∀ δu : EuclideanSpace ℝ (Fin n),
        ⟪gradient s u, fderiv ℝ (f i) u δu⟫_ℝ = fderiv ℝ (F i) u δu := by
  rfl

/-- An entropy pair `(s, F)` of a conservation law on `U`: a strictly convex `C^2` mathematical
entropy `s` and `C^1` entropy fluxes `F^i` satisfying primal compatibility. -/
structure EntropyPair {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) where
  /-- Strictly convex `C^2` mathematical entropy `s : U → ℝ`. -/
  s : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Coordinate entropy fluxes `F^i : U → ℝ`. -/
  F : Fin d → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Strict convexity of `s` on `U`. -/
  strictConvexOn_s : StrictConvexOn ℝ U s
  /-- `C^2` regularity of `s` on `U`. -/
  contDiffOn_s : ContDiffOn ℝ 2 s U
  /-- `C^1` regularity of each entropy flux `F i` on `U`. -/
  contDiffOn_F : ∀ i : Fin d, ContDiffOn ℝ 1 (F i) U
  /-- Primal compatibility `⟨∇s(u), Df^i(u) δu⟩ = DF^i(u) δu` on `U`. -/
  primal_compat : SatisfiesEntropyPrimalCompatibility U f s F

/-- Conservative flux residual `ψ_q^i(u) := ⟨∇q(u), f^i(u)⟩ - F_q^i(u)`. -/
def fluxResidual {d n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Fq : Fin d → EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin d) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪gradient q u, f i u⟫_ℝ - Fq i u

@[simp, grind =]
theorem fluxResidual_apply {d n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Fq : Fin d → EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin d) (u : EuclideanSpace ℝ (Fin n)) :
    fluxResidual q f Fq i u = ⟪gradient q u, f i u⟫_ℝ - Fq i u := by
  rfl

/-- Entropy flux potential `ψ_s^i(u) = ⟨∇s(u), f^i(u)⟩ - F^i(u)` of an entropy pair. -/
def entropyFluxPotential {d n : ℕ} (s : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : Fin d → EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin d) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fluxResidual s f F i u

@[simp, grind =]
theorem entropyFluxPotential_apply {d n : ℕ} (s : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : Fin d → EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin d) (u : EuclideanSpace ℝ (Fin n)) :
    entropyFluxPotential s f F i u = ⟪gradient s u, f i u⟫_ℝ - F i u := by
  rfl

/-- Dual entropy compatibility condition `⟨f^i(u), D(∇s)(u) δu⟩ = Dψ^i(u) δu` on `U`. -/
def SatisfiesEntropyDualCompatibility {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → ℝ)
    (psi : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ i : Fin d, ∀ u ∈ U, ∀ δu : EuclideanSpace ℝ (Fin n),
    ⟪f i u, fderiv ℝ (gradient s) u δu⟫_ℝ = fderiv ℝ (psi i) u δu

@[simp, grind =]
theorem satisfiesEntropyDualCompatibility_iff {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → ℝ)
    (psi : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) :
    SatisfiesEntropyDualCompatibility U f s psi ↔
      ∀ i : Fin d, ∀ u ∈ U, ∀ δu : EuclideanSpace ℝ (Fin n),
        ⟪f i u, fderiv ℝ (gradient s) u δu⟫_ℝ = fderiv ℝ (psi i) u δu := by
  rfl

/-- Additional entropy conservation law `∂_t(s(u)) + ∑_i ∂_{x_i}(F^i(u)) = 0` on `ℝ^d × (0, tf]`. -/
def SatisfiesEntropyConservationLaw {d n : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) (tf : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x, ∀ t ∈ Set.Ioc 0 tf,
    partialTimeWithin tf (fun τ ↦ s (u x τ)) t +
      ∑ i : Fin d, partialSpace i (fun y ↦ F i (u y t)) x = 0

@[simp, grind =]
theorem satisfiesEntropyConservationLaw_iff {d n : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) (tf : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)) :
    SatisfiesEntropyConservationLaw s F tf u ↔
      ∀ x, ∀ t ∈ Set.Ioc 0 tf,
        partialTimeWithin tf (fun τ ↦ s (u x τ)) t +
          ∑ i : Fin d, partialSpace i (fun y ↦ F i (u y t)) x = 0 := by
  rfl

/-- Generalized primal compatibility condition
`⟨∇q(u), Df^i(u) δu⟩ = DF_q^i(u) δu + c_q^i(u) DG_q^i(u) δu` on `U`. -/
def SatisfiesGeneralizedPrimalCompatibility {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Fq Gq cq : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ i : Fin d, ∀ u ∈ U, ∀ δu : EuclideanSpace ℝ (Fin n),
    ⟪gradient q u, fderiv ℝ (f i) u δu⟫_ℝ =
      fderiv ℝ (Fq i) u δu + cq i u * fderiv ℝ (Gq i) u δu

@[simp, grind =]
theorem satisfiesGeneralizedPrimalCompatibility_iff {d n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Fq Gq cq : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) :
    SatisfiesGeneralizedPrimalCompatibility U f q Fq Gq cq ↔
      ∀ i : Fin d, ∀ u ∈ U, ∀ δu : EuclideanSpace ℝ (Fin n),
        ⟪gradient q u, fderiv ℝ (f i) u δu⟫_ℝ =
          fderiv ℝ (Fq i) u δu + cq i u * fderiv ℝ (Gq i) u δu := by
  rfl

/-- A secondary structure `(q, F_q, G_q, c_q)` of a conservation law on `U`: a (possibly
non-convex) `C^2` secondary quantity `q`, `C^1` conservative fluxes `F_q^i`, `C^1` non-conservative
fluxes `G_q^i`, and coefficients `c_q^i` satisfying generalized primal compatibility. -/
structure SecondaryStructure {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) where
  /-- Secondary quantity `q : U → ℝ`. -/
  q : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Conservative `q`-fluxes `F_q^i : U → ℝ`. -/
  Fq : Fin d → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Non-conservative `q`-fluxes `G_q^i : U → ℝ`. -/
  Gq : Fin d → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Non-conservative `q`-flux coefficients `c_q^i : U → ℝ`. -/
  cq : Fin d → EuclideanSpace ℝ (Fin n) → ℝ
  /-- `C^2` regularity of `q` on `U`. -/
  contDiffOn_q : ContDiffOn ℝ 2 q U
  /-- `C^1` regularity of each conservative flux `Fq i` on `U`. -/
  contDiffOn_Fq : ∀ i : Fin d, ContDiffOn ℝ 1 (Fq i) U
  /-- `C^1` regularity of each non-conservative flux `Gq i` on `U`. -/
  contDiffOn_Gq : ∀ i : Fin d, ContDiffOn ℝ 1 (Gq i) U
  /-- Generalized primal compatibility on `U`. -/
  primal_compat : SatisfiesGeneralizedPrimalCompatibility U f q Fq Gq cq

/-- A secondary structure is conservative on `U` when `G_q` and `c_q` vanish on `U`. -/
def SecondaryStructure.IsConservative {d n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : SecondaryStructure U f) : Prop :=
  ∀ i : Fin d, ∀ u ∈ U, S.Gq i u = 0 ∧ S.cq i u = 0

@[simp, grind =]
theorem SecondaryStructure.isConservative_iff {d n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (S : SecondaryStructure U f) :
    S.IsConservative ↔ ∀ i : Fin d, ∀ u ∈ U, S.Gq i u = 0 ∧ S.cq i u = 0 := by
  rfl

/-- Generalized dual compatibility condition
`Dψ_q^i(u) δu - ⟨f^i(u), D(∇q)(u) δu⟩ = c_q^i(u) DG_q^i(u) δu` on `U`. -/
def SatisfiesGeneralizedDualCompatibility {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (psi Gq cq : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ i : Fin d, ∀ u ∈ U, ∀ δu : EuclideanSpace ℝ (Fin n),
    fderiv ℝ (psi i) u δu - ⟪f i u, fderiv ℝ (gradient q) u δu⟫_ℝ =
      cq i u * fderiv ℝ (Gq i) u δu

@[simp, grind =]
theorem satisfiesGeneralizedDualCompatibility_iff {d n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (psi Gq cq : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) :
    SatisfiesGeneralizedDualCompatibility U f q psi Gq cq ↔
      ∀ i : Fin d, ∀ u ∈ U, ∀ δu : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (psi i) u δu - ⟪f i u, fderiv ℝ (gradient q) u δu⟫_ℝ =
          cq i u * fderiv ℝ (Gq i) u δu := by
  rfl

/-- General secondary balance law
`∂_t(q(u)) + ∑_i ∂_{x_i}(F_q^i(u)) + ∑_i c_q^i(u) ∂_{x_i}(G_q^i(u)) = 0` on `ℝ^d × (0, tf]`. -/
def SatisfiesSecondaryBalanceLaw {d n : ℕ}
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Fq Gq cq : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) (tf : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x, ∀ t ∈ Set.Ioc 0 tf,
    partialTimeWithin tf (fun τ ↦ q (u x τ)) t +
      ∑ i : Fin d, partialSpace i (fun y ↦ Fq i (u y t)) x +
      ∑ i : Fin d, cq i (u x t) * partialSpace i (fun y ↦ Gq i (u y t)) x = 0

@[simp, grind =]
theorem satisfiesSecondaryBalanceLaw_iff {d n : ℕ}
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Fq Gq cq : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) (tf : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)) :
    SatisfiesSecondaryBalanceLaw q Fq Gq cq tf u ↔
      ∀ x, ∀ t ∈ Set.Ioc 0 tf,
        partialTimeWithin tf (fun τ ↦ q (u x τ)) t +
          ∑ i : Fin d, partialSpace i (fun y ↦ Fq i (u y t)) x +
          ∑ i : Fin d, cq i (u x t) * partialSpace i (fun y ↦ Gq i (u y t)) x = 0 := by
  rfl

/-- Hessian operator `H_q(u) := D(∇q)(u)` of a secondary quantity `q` at `u`. -/
def hessian {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (gradient q) u

theorem hessian_def {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    hessian q u = fderiv ℝ (gradient q) u := by
  rfl

@[simp, grind =]
theorem hessian_apply {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (u δu : EuclideanSpace ℝ (Fin n)) :
    hessian q u δu = fderiv ℝ (gradient q) u δu := by
  rfl

/-- Differential null-consistency property: for every `u_s ∈ U` and every `δu ∈ ker(H_q(u_s))`,
`⟨∇ψ_q^i(u_s), δu⟩ = c_q^i(u_s) ⟨∇G_q^i(u_s), δu⟩`. -/
def SatisfiesNullConsistency {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (psi Gq cq : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ i : Fin d, ∀ us ∈ U, ∀ δu ∈ LinearMap.ker (hessian q us).toLinearMap,
    ⟪gradient (psi i) us, δu⟫_ℝ = cq i us * ⟪gradient (Gq i) us, δu⟫_ℝ

@[simp, grind =]
theorem satisfiesNullConsistency_iff {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (psi Gq cq : Fin d → EuclideanSpace ℝ (Fin n) → ℝ) :
    SatisfiesNullConsistency U q psi Gq cq ↔
      ∀ i : Fin d, ∀ us ∈ U, ∀ δu ∈ LinearMap.ker (hessian q us).toLinearMap,
        ⟪gradient (psi i) us, δu⟫_ℝ = cq i us * ⟪gradient (Gq i) us, δu⟫_ℝ := by
  rfl

/-! ### 3. Semi-Discrete Schemes, Tadmor Condition, and Generalized Tadmor Condition -/

/-- Multi-index grid `ℤ^d` for finite-volume spatial cells. -/
abbrev GridIndex (d : ℕ) : Type := Fin d → ℤ

/-- Unit multi-index shift `1_j` in coordinate direction `j : Fin d`. -/
def gridUnit {d : ℕ} (j : Fin d) : GridIndex d :=
  Pi.single j 1

theorem gridUnit_def {d : ℕ} (j : Fin d) :
    gridUnit j = Pi.single j (1 : ℤ) := by
  rfl

@[simp, grind =]
theorem gridUnit_apply {d : ℕ} (j k : Fin d) :
    gridUnit j k = (Pi.single j (1 : ℤ) : GridIndex d) k := by
  rfl

/-- Two-point arithmetic average `ḡ(u, v) := (g(v) + g(u)) / 2`. -/
def avg {α β : Type*} [AddCommMonoid β] [Module ℝ β] (g : α → β) (u v : α) : β :=
  (2⁻¹ : ℝ) • (g v + g u)

@[simp, grind =]
theorem avg_apply {α β : Type*} [AddCommMonoid β] [Module ℝ β] (g : α → β) (u v : α) :
    avg g u v = (2⁻¹ : ℝ) • (g v + g u) := by
  rfl

/-- Two-point jump operator `Δg(u, v) := g(v) - g(u)`. -/
def jump {α β : Type*} [Sub β] (g : α → β) (u v : α) : β :=
  g v - g u

@[simp, grind =]
theorem jump_apply {α β : Type*} [Sub β] (g : α → β) (u v : α) :
    jump g u v = g v - g u := by
  rfl

/-- Semi-discrete finite-volume conservation law at cell `I` and time `t ∈ [0, tf]`:
`du_I/dt + ∑_j (1 / Δx_j) (f_h^j(u_I, u_{I+1_j}) - f_h^j(u_{I-1_j}, u_I)) = 0`. -/
def SatisfiesSemiDiscreteSchemeAt {d n : ℕ}
    (Δx : Fin d → ℝ)
    (fh : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (tf : ℝ) (uGrid : GridIndex d → ℝ → EuclideanSpace ℝ (Fin n))
    (I : GridIndex d) (t : ℝ) : Prop :=
  partialTimeWithin tf (uGrid I) t +
    ∑ j : Fin d, (1 / Δx j) •
      (fh j (uGrid I t) (uGrid (I + gridUnit j) t) -
        fh j (uGrid (I - gridUnit j) t) (uGrid I t)) = 0

@[simp, grind =]
theorem satisfiesSemiDiscreteSchemeAt_iff {d n : ℕ}
    (Δx : Fin d → ℝ)
    (fh : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (tf : ℝ) (uGrid : GridIndex d → ℝ → EuclideanSpace ℝ (Fin n))
    (I : GridIndex d) (t : ℝ) :
    SatisfiesSemiDiscreteSchemeAt Δx fh tf uGrid I t ↔
      partialTimeWithin tf (uGrid I) t +
        ∑ j : Fin d, (1 / Δx j) •
          (fh j (uGrid I t) (uGrid (I + gridUnit j) t) -
            fh j (uGrid (I - gridUnit j) t) (uGrid I t)) = 0 := by
  rfl

/-- Two-point numerical conservative secondary / entropy flux
`F_{q,h}^j(u, v) := ⟨ξ̄(u, v), f_h^j(u, v)⟩ - ψ̄_q^j(u, v)`. -/
def numericalSecondaryFlux {n : ℕ} (q psi : EuclideanSpace ℝ (Fin n) → ℝ)
    (fh : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪avg (gradient q) u v, fh u v⟫_ℝ - avg psi u v

@[simp, grind =]
theorem numericalSecondaryFlux_apply {n : ℕ} (q psi : EuclideanSpace ℝ (Fin n) → ℝ)
    (fh : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) :
    numericalSecondaryFlux q psi fh u v =
      ⟪avg (gradient q) u v, fh u v⟫_ℝ - avg psi u v := by
  rfl

/-- Classical Tadmor condition: `fh` is symmetric and consistent with `f j`
on `U`, and satisfies `Δψ_s^j(u, v) = ⟨fh(u, v), Δη(u, v)⟩` for all `u, v ∈ U`. -/
def SatisfiesTadmorCondition {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (E : EntropyPair U f) (j : Fin d)
    (fh : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  IsSymmetricFlux U fh ∧ IsConsistentFlux U (f j) fh ∧
    ∀ u ∈ U, ∀ v ∈ U,
      jump (entropyFluxPotential E.s f E.F j) u v = ⟪fh u v, jump (gradient E.s) u v⟫_ℝ

@[simp, grind =]
theorem satisfiesTadmorCondition_iff {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (E : EntropyPair U f) (j : Fin d)
    (fh : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    SatisfiesTadmorCondition U f E j fh ↔
      IsSymmetricFlux U fh ∧ IsConsistentFlux U (f j) fh ∧
        ∀ u ∈ U, ∀ v ∈ U,
          jump (entropyFluxPotential E.s f E.F j) u v =
            ⟪fh u v, jump (gradient E.s) u v⟫_ℝ := by
  rfl

/-- Semi-discrete local entropy conservation law at cell `I` and time `t`:
`ds_I/dt + ∑_j (1 / Δx_j) (F_{s,h}^j(u_I, u_{I+1_j}) - F_{s,h}^j(u_{I-1_j}, u_I)) = 0`. -/
def SatisfiesDiscreteEntropyConservationAt {d n : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → ℝ)
    (Δx : Fin d → ℝ)
    (Fsh : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (tf : ℝ) (uGrid : GridIndex d → ℝ → EuclideanSpace ℝ (Fin n))
    (I : GridIndex d) (t : ℝ) : Prop :=
  partialTimeWithin tf (fun τ ↦ s (uGrid I τ)) t +
    ∑ j : Fin d, (1 / Δx j) *
      (Fsh j (uGrid I t) (uGrid (I + gridUnit j) t) -
        Fsh j (uGrid (I - gridUnit j) t) (uGrid I t)) = 0

@[simp, grind =]
theorem satisfiesDiscreteEntropyConservationAt_iff {d n : ℕ}
    (s : EuclideanSpace ℝ (Fin n) → ℝ)
    (Δx : Fin d → ℝ)
    (Fsh : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (tf : ℝ) (uGrid : GridIndex d → ℝ → EuclideanSpace ℝ (Fin n))
    (I : GridIndex d) (t : ℝ) :
    SatisfiesDiscreteEntropyConservationAt s Δx Fsh tf uGrid I t ↔
      partialTimeWithin tf (fun τ ↦ s (uGrid I τ)) t +
        ∑ j : Fin d, (1 / Δx j) *
          (Fsh j (uGrid I t) (uGrid (I + gridUnit j) t) -
            Fsh j (uGrid (I - gridUnit j) t) (uGrid I t)) = 0 := by
  rfl

/-- Anti-symmetry of a two-point numerical work term on `U`: `W(u, v) = -W(v, u)`. -/
def IsAntiSymmetricFlux {α β : Type*} [Neg β] (U : Set α) (W : α → α → β) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, W u v = -W v u

@[simp, grind =]
theorem isAntiSymmetricFlux_iff {α β : Type*} [Neg β] (U : Set α) (W : α → α → β) :
    IsAntiSymmetricFlux U W ↔ ∀ u ∈ U, ∀ v ∈ U, W u v = -W v u := by
  rfl

/-- Consistency of a two-point numerical work term `W` with `c_q(u) DG_q(u)` on `U`: at every
`u ∈ U`, `v ↦ W(u, v)` has Fréchet derivative `c_q(u) • fderiv ℝ G_q u` at `v = u`. -/
def IsConsistentWorkTerm {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (cq Gq : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ u ∈ U, HasFDerivAt (W u) (cq u • fderiv ℝ Gq u) u

@[simp, grind =]
theorem isConsistentWorkTerm_iff {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (cq Gq : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsConsistentWorkTerm U cq Gq W ↔
      ∀ u ∈ U, HasFDerivAt (W u) (cq u • fderiv ℝ Gq u) u := by
  rfl

/-- Weak discrete null-consistency: `W` is anti-symmetric and consistent
on `U`, and satisfies `Δ(∇q)(u, v) = 0 → Δψ_q^j(u, v) = W(u, v)` for all `u, v ∈ U`. -/
def SatisfiesWeakDiscreteNullConsistency {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (q psi cq Gq : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsAntiSymmetricFlux U W ∧ IsConsistentWorkTerm U cq Gq W ∧
    ∀ u ∈ U, ∀ v ∈ U, jump (gradient q) u v = 0 → jump psi u v = W u v

@[simp, grind =]
theorem satisfiesWeakDiscreteNullConsistency_iff {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (q psi cq Gq : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    SatisfiesWeakDiscreteNullConsistency U q psi cq Gq W ↔
      IsAntiSymmetricFlux U W ∧ IsConsistentWorkTerm U cq Gq W ∧
        ∀ u ∈ U, ∀ v ∈ U, jump (gradient q) u v = 0 → jump psi u v = W u v := by
  rfl

/-- Generalized Tadmor condition: `fh` is symmetric and consistent with
`f j` on `U`, `W` satisfies weak discrete null-consistency, and
`Δψ_q^j(u, v) - ⟨fh(u, v), Δ(∇q)(u, v)⟩ = W(u, v)` for all `u, v ∈ U`. -/
def SatisfiesGeneralizedTadmor {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : SecondaryStructure U f) (j : Fin d)
    (fh : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsSymmetricFlux U fh ∧ IsConsistentFlux U (f j) fh ∧
    SatisfiesWeakDiscreteNullConsistency U S.q (fluxResidual S.q f S.Fq j)
      (S.cq j) (S.Gq j) W ∧
    ∀ u ∈ U, ∀ v ∈ U,
      jump (fluxResidual S.q f S.Fq j) u v - ⟪fh u v, jump (gradient S.q) u v⟫_ℝ = W u v

@[simp, grind =]
theorem satisfiesGeneralizedTadmor_iff {d n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (S : SecondaryStructure U f) (j : Fin d)
    (fh : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    SatisfiesGeneralizedTadmor U f S j fh W ↔
      IsSymmetricFlux U fh ∧ IsConsistentFlux U (f j) fh ∧
        SatisfiesWeakDiscreteNullConsistency U S.q (fluxResidual S.q f S.Fq j)
          (S.cq j) (S.Gq j) W ∧
        ∀ u ∈ U, ∀ v ∈ U,
          jump (fluxResidual S.q f S.Fq j) u v - ⟪fh u v, jump (gradient S.q) u v⟫_ℝ =
            W u v := by
  rfl

/-- Semi-discrete secondary balance law at cell `I` and time `t`:
`dq_I/dt + ∑_j (1 / Δx_j) (F_{q,h}^j(u_I, u_{I+1_j}) - F_{q,h}^j(u_{I-1_j}, u_I)) +
  ∑_j (1/2) (W^j(u_I, u_{I+1_j}) / Δx_j + W^j(u_{I-1_j}, u_I) / Δx_j) = 0`. -/
def SatisfiesDiscreteBalanceLawAt {d n : ℕ}
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Δx : Fin d → ℝ)
    (Fqh W : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (tf : ℝ) (uGrid : GridIndex d → ℝ → EuclideanSpace ℝ (Fin n))
    (I : GridIndex d) (t : ℝ) : Prop :=
  partialTimeWithin tf (fun τ ↦ q (uGrid I τ)) t +
    ∑ j : Fin d, (1 / Δx j) *
      (Fqh j (uGrid I t) (uGrid (I + gridUnit j) t) -
        Fqh j (uGrid (I - gridUnit j) t) (uGrid I t)) +
    ∑ j : Fin d, (1 / 2) *
      (W j (uGrid I t) (uGrid (I + gridUnit j) t) / Δx j +
        W j (uGrid (I - gridUnit j) t) (uGrid I t) / Δx j) = 0

@[simp, grind =]
theorem satisfiesDiscreteBalanceLawAt_iff {d n : ℕ}
    (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Δx : Fin d → ℝ)
    (Fqh W : Fin d → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (tf : ℝ) (uGrid : GridIndex d → ℝ → EuclideanSpace ℝ (Fin n))
    (I : GridIndex d) (t : ℝ) :
    SatisfiesDiscreteBalanceLawAt q Δx Fqh W tf uGrid I t ↔
      partialTimeWithin tf (fun τ ↦ q (uGrid I τ)) t +
        ∑ j : Fin d, (1 / Δx j) *
          (Fqh j (uGrid I t) (uGrid (I + gridUnit j) t) -
            Fqh j (uGrid (I - gridUnit j) t) (uGrid I t)) +
        ∑ j : Fin d, (1 / 2) *
          (W j (uGrid I t) (uGrid (I + gridUnit j) t) / Δx j +
            W j (uGrid (I - gridUnit j) t) (uGrid I t) / Δx j) = 0 := by
  rfl

end Papers.arxiv_2603_15112
