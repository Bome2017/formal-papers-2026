module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.LocalHierarchy

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Macroscopic Densities, Formal Balance Equations, and Exchange Symmetries

Formalization of the first part of Section 2.2 (`(2.7)`–`(2.15)`) of *Morrey's Derivation of
Hydrodynamics from Statistical Mechanics: A Modern Exposition* (`arXiv:2608.10612`) under standard
Lean axioms. Equations `(2.16)`–`(2.18)` and `errata_2_13_2_15_counterexample` follow in
`MacroscopicEnergyBalance.lean`.

## Main declarations

* `Papers.«arxiv-2608.10612».phi1`, `Papers.«arxiv-2608.10612».phi2`,
  `Papers.«arxiv-2608.10612».macroMass`, `Papers.«arxiv-2608.10612».macroMomentum`,
  `Papers.«arxiv-2608.10612».macroMeanVel`, `Papers.«arxiv-2608.10612».macroKineticEnergy`,
  `Papers.«arxiv-2608.10612».macroPotentialEnergy`, `Papers.«arxiv-2608.10612».macroTotalEnergy`,
  `Papers.«arxiv-2608.10612».macroInternalEnergy`, `Papers.«arxiv-2608.10612».forceDensity1`,
  `Papers.«arxiv-2608.10612».kinStressTensor`, `Papers.«arxiv-2608.10612».spatialForceDensity`,
  `Papers.«arxiv-2608.10612».energyFlux`: macroscopic observables, stresses, and fluxes.
* `Papers.«arxiv-2608.10612».phi1_hierarchy_eq`,
  `Papers.«arxiv-2608.10612».macroMass_continuity_eq`,
  `Papers.«arxiv-2608.10612».macroMomentum_balance_eq`,
  `Papers.«arxiv-2608.10612».macroKineticEnergy_balance_eq`: single-particle local balance and
  mass, momentum, and kinetic-energy balance laws.
* `Papers.«arxiv-2608.10612».phi2_exchange_symmetry`,
  `Papers.«arxiv-2608.10612».phi2_weighted_exchange_symmetry`,
  `Papers.«arxiv-2608.10612».phi2_symmetrized_eq`,
  `Papers.«arxiv-2608.10612».spatialForceDensity_diffQuotient_eq`: particle-exchange
  symmetrization and difference-quotient force identity.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`, Section 2.2, lines 538–762):
  - `(2.7)` (lines 539–549): `phi1`, `phi2`, `macroMass`, `macroMomentum`, `macroMeanVel`,
    `macroKineticEnergy`, `macroPotentialEnergy`, `macroTotalEnergy`, `macroInternalEnergy`,
    `energyFlux`.
  - `(2.8)`–`(2.11)` (lines 552–609): `forceDensity1`, `kinStressTensor`, `spatialForceDensity`,
    `phi1_hierarchy_eq`, `macroMass_continuity_eq`, `macroMomentum_balance_eq`,
    `macroKineticEnergy_balance_eq`.
  - `(2.12)`–`(2.15)` (lines 611–672): `phi2_exchange_symmetry`,
    `phi2_weighted_exchange_symmetry`, `phi2_symmetrized_eq`, `spatialForceDensity_diffQuotient_eq`.

## Formalization notes

* Equation `(2.13)` (line 628) prints `u^β` instead of `u'^β` on the RHS (`u' = u + v_1`),
  which fails whenever `v_1^β ≠ 0`.
* Equation `(2.15)` derivation (line 669 vs. line 623) requires `u' = u - v_1` (as noted at
  line 671) rather than `u' = u + v_1` from `(2.12)`. See `MacroscopicEnergyBalance.lean` for
  counterexamples `errata_2_13_2_15_counterexample` and `Papers/arxiv-2608.10612/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset MeasureTheory Metric Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

section

local instance instSigmaFiniteSpace3MacB : SigmaFinite (volume : Measure Space3) := inferInstance

/-! ### 1. Macroscopic Quantities and Flux/Force Densities -/

/-- One-particle local distribution in Eulerian position and velocity. -/
def phi1 {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ) (x u : Space3) : ℝ :=
  phiMarginal (m := 0) hl₁ mN ε pi_t x u Fin.elim0 Fin.elim0

theorem phi1_def {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ) (x u : Space3) :
    phi1 hl₁ mN ε pi_t x u = phiMarginal (m := 0) hl₁ mN ε pi_t x u Fin.elim0 Fin.elim0 := by
  unfold phi1; rfl

/-- Two-particle local distribution centered at `(x, u)` with relative offset `(ξ₁, v₁)`. -/
def phi2 {N : ℕ} (hl₂ : 2 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ) (x u ξ₁ v₁ : Space3) : ℝ :=
  phiMarginal (m := 1) hl₂ mN ε pi_t x u ![ξ₁] ![v₁]

theorem phi2_def {N : ℕ} (hl₂ : 2 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ) (x u ξ₁ v₁ : Space3) :
    phi2 hl₂ mN ε pi_t x u ξ₁ v₁ = phiMarginal (m := 1) hl₂ mN ε pi_t x u ![ξ₁] ![v₁] := by
  unfold phi2; rfl

private lemma snoc_elim0_eq (a : Space3) :
    Fin.snoc (Fin.elim0 : Fin 0 → Space3) a = ![a] := by
  funext i; fin_cases i; exact Fin.snoc_last (α := fun _ ↦ Space3) a Fin.elim0

private lemma snoc_singleton_eq (a b : Space3) : Fin.snoc ![a] b = ![a, b] := by
  funext i; fin_cases i <;> simp

/-- Continuous macroscopic mass density obtained by velocity integration of `phi1`. -/
def macroMass {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ) (x : Space3) : ℝ :=
  ∫ u : Space3, phi1 hl₁ mN ε pi_t x u

theorem macroMass_def {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ) (x : Space3) :
    macroMass hl₁ mN ε pi_t x = ∫ u : Space3, phi1 hl₁ mN ε pi_t x u := by unfold macroMass; rfl

/-- Continuous macroscopic momentum density in coordinate direction `α`. -/
def macroMomentum {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ)
    (x : Space3) (α : Fin 3) : ℝ :=
  ∫ u : Space3, u α * phi1 hl₁ mN ε pi_t x u

theorem macroMomentum_def {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ)
    (x : Space3) (α : Fin 3) :
    macroMomentum hl₁ mN ε pi_t x α = ∫ u : Space3, u α * phi1 hl₁ mN ε pi_t x u := by
  unfold macroMomentum; rfl

/-- Macroscopic mean velocity vector field obtained by dividing momentum by mass. -/
def macroMeanVel {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ) (x : Space3) : Space3 :=
  (macroMass hl₁ mN ε pi_t x)⁻¹ •
    ∑ α : Fin 3, macroMomentum hl₁ mN ε pi_t x α • EuclideanSpace.single α (1 : ℝ)

theorem macroMeanVel_def {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ) (x : Space3) :
    macroMeanVel hl₁ mN ε pi_t x = (macroMass hl₁ mN ε pi_t x)⁻¹ •
      ∑ α : Fin 3, macroMomentum hl₁ mN ε pi_t x α • EuclideanSpace.single α (1 : ℝ) := by
  unfold macroMeanVel; rfl

@[simp]
theorem macroMeanVel_apply {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ)
    (x : Space3) (β : Fin 3) :
    macroMeanVel hl₁ mN ε pi_t x β =
      (macroMass hl₁ mN ε pi_t x)⁻¹ * macroMomentum hl₁ mN ε pi_t x β := by
  rw [macroMeanVel_def, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_eq_single β]
  · simp
  · intro α _ hα; simp [hα.symm]
  · simp

/-- When `macroMass` is nonzero, `macroMass * macroMeanVel α = macroMomentum α`. -/
theorem macroMass_mul_macroMeanVel {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ)
    {x : Space3} (hρ : macroMass hl₁ mN ε pi_t x ≠ 0) (α : Fin 3) :
    macroMass hl₁ mN ε pi_t x * macroMeanVel hl₁ mN ε pi_t x α =
      macroMomentum hl₁ mN ε pi_t x α := by rw [macroMeanVel_apply]; field_simp [hρ]

/-- Macroscopic kinetic energy density. -/
def macroKineticEnergy {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ) (x : Space3) : ℝ :=
  (1 / 2 : ℝ) * ∫ u : Space3, ‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u

theorem macroKineticEnergy_def {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ)
    (x : Space3) :
    macroKineticEnergy hl₁ mN ε pi_t x =
      (1 / 2 : ℝ) * ∫ u : Space3, ‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u := by
  unfold macroKineticEnergy; rfl

/-- Macroscopic pair-interaction potential energy density. -/
def macroPotentialEnergy {N : ℕ} (hl₂ : 2 ≤ N) (K D mN ε : ℝ) (Φ : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (x : Space3) : ℝ :=
  (K / (2 * D)) * ∫ u : Space3, ∫ ξv : Space3 × Space3,
    Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2

theorem macroPotentialEnergy_def {N : ℕ} (hl₂ : 2 ≤ N) (K D mN ε : ℝ) (Φ : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (x : Space3) :
    macroPotentialEnergy hl₂ K D mN ε Φ pi_t x = (K / (2 * D)) * ∫ u : Space3,
      ∫ ξv : Space3 × Space3, Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2 := by
  unfold macroPotentialEnergy; rfl

/-- Macroscopic total energy density, sum of kinetic and potential energy densities. -/
def macroTotalEnergy {N : ℕ} (hl₁ : 1 ≤ N) (hl₂ : 2 ≤ N) (K D mN ε : ℝ) (Φ : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (x : Space3) : ℝ :=
  macroKineticEnergy hl₁ mN ε pi_t x + macroPotentialEnergy hl₂ K D mN ε Φ pi_t x

theorem macroTotalEnergy_def {N : ℕ} (hl₁ : 1 ≤ N) (hl₂ : 2 ≤ N) (K D mN ε : ℝ) (Φ : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (x : Space3) :
    macroTotalEnergy hl₁ hl₂ K D mN ε Φ pi_t x =
      macroKineticEnergy hl₁ mN ε pi_t x + macroPotentialEnergy hl₂ K D mN ε Φ pi_t x := by
  unfold macroTotalEnergy; rfl

/-- Macroscopic specific internal energy `e_N / ρ_N - (1 / 2) ‖ū_N‖²`. -/
def macroInternalEnergy {N : ℕ} (hl₁ : 1 ≤ N) (hl₂ : 2 ≤ N) (K D mN ε : ℝ) (Φ : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (x : Space3) : ℝ :=
  macroTotalEnergy hl₁ hl₂ K D mN ε Φ pi_t x / macroMass hl₁ mN ε pi_t x -
    (1 / 2 : ℝ) * ‖macroMeanVel hl₁ mN ε pi_t x‖ ^ 2

theorem macroInternalEnergy_def {N : ℕ} (hl₁ : 1 ≤ N) (hl₂ : 2 ≤ N) (K D mN ε : ℝ) (Φ : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (x : Space3) :
    macroInternalEnergy hl₁ hl₂ K D mN ε Φ pi_t x =
      macroTotalEnergy hl₁ hl₂ K D mN ε Φ pi_t x / macroMass hl₁ mN ε pi_t x -
        (1 / 2 : ℝ) * ‖macroMeanVel hl₁ mN ε pi_t x‖ ^ 2 := by unfold macroInternalEnergy; rfl

/-- When `macroMass` is nonzero, `ρ_N * ((1 / 2) ‖ū_N‖² + ε_N) = e_N`. -/
theorem macroMass_mul_energy_eq_macroTotalEnergy {N : ℕ} (hl₁ : 1 ≤ N) (hl₂ : 2 ≤ N)
    (K D mN ε : ℝ) (Φ : ℝ → ℝ) (pi_t : Phase3 N → ℝ) {x : Space3}
    (hρ : macroMass hl₁ mN ε pi_t x ≠ 0) :
    macroMass hl₁ mN ε pi_t x * ((1 / 2 : ℝ) * ‖macroMeanVel hl₁ mN ε pi_t x‖ ^ 2 +
        macroInternalEnergy hl₁ hl₂ K D mN ε Φ pi_t x) =
      macroTotalEnergy hl₁ hl₂ K D mN ε Φ pi_t x := by
  rw [macroInternalEnergy_def]; field_simp [hρ]; ring

/-- Phase-space force density `f_{N1}^α(t; x, u)` induced by two-particle interactions. -/
def forceDensity1 {N : ℕ} (hl₂ : 2 ≤ N) (K D mN ε : ℝ) (Φ' : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (x u : Space3) (α : Fin 3) : ℝ :=
  (K / (D * ε)) * ∫ ξv : Space3 × Space3,
    Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2

theorem forceDensity1_def {N : ℕ} (hl₂ : 2 ≤ N) (K D mN ε : ℝ) (Φ' : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (x u : Space3) (α : Fin 3) :
    forceDensity1 hl₂ K D mN ε Φ' pi_t x u α = (K / (D * ε)) * ∫ ξv : Space3 × Space3,
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2 := by
  unfold forceDensity1; rfl

/-- Kinetic Reynolds stress tensor `ψ_{N1}^{αβ}(t; x)`. -/
def kinStressTensor {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ)
    (x : Space3) (α β : Fin 3) : ℝ :=
  ∫ u : Space3,
    (u α - macroMeanVel hl₁ mN ε pi_t x α) * (u β - macroMeanVel hl₁ mN ε pi_t x β) *
      phi1 hl₁ mN ε pi_t x u

theorem kinStressTensor_def {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ)
    (x : Space3) (α β : Fin 3) :
    kinStressTensor hl₁ mN ε pi_t x α β = ∫ u : Space3,
      (u α - macroMeanVel hl₁ mN ε pi_t x α) * (u β - macroMeanVel hl₁ mN ε pi_t x β) *
        phi1 hl₁ mN ε pi_t x u := by unfold kinStressTensor; rfl

/-- Reynolds decomposition of the second velocity moment when `macroMass` is nonzero. -/
theorem reynolds_stress_decomp {N : ℕ} (hl₁ : 1 ≤ N) (mN ε : ℝ) (pi_t : Phase3 N → ℝ)
    {x : Space3} (hρ : macroMass hl₁ mN ε pi_t x ≠ 0) (α β : Fin 3)
    (h0 : Integrable (fun u : Space3 ↦ phi1 hl₁ mN ε pi_t x u) volume)
    (hα : Integrable (fun u : Space3 ↦ u α * phi1 hl₁ mN ε pi_t x u) volume)
    (hβ : Integrable (fun u : Space3 ↦ u β * phi1 hl₁ mN ε pi_t x u) volume)
    (hαβ : Integrable (fun u : Space3 ↦ u α * u β * phi1 hl₁ mN ε pi_t x u) volume) :
    ∫ u : Space3, u α * u β * phi1 hl₁ mN ε pi_t x u =
      macroMass hl₁ mN ε pi_t x * macroMeanVel hl₁ mN ε pi_t x α *
        macroMeanVel hl₁ mN ε pi_t x β + kinStressTensor hl₁ mN ε pi_t x α β := by
  let ubar := macroMeanVel hl₁ mN ε pi_t x
  have h1 : Integrable (fun u : Space3 ↦ u α * u β * phi1 hl₁ mN ε pi_t x u -
      ubar α * (u β * phi1 hl₁ mN ε pi_t x u)) volume := hαβ.sub (hβ.const_mul (ubar α))
  have h2 : Integrable (fun u : Space3 ↦ (u α * u β * phi1 hl₁ mN ε pi_t x u -
      ubar α * (u β * phi1 hl₁ mN ε pi_t x u)) -
      ubar β * (u α * phi1 hl₁ mN ε pi_t x u)) volume := h1.sub (hα.const_mul (ubar β))
  have h3 : Integrable (fun u : Space3 ↦ ubar α * ubar β * phi1 hl₁ mN ε pi_t x u) volume :=
    h0.const_mul (ubar α * ubar β)
  rw [kinStressTensor_def]
  change _ = macroMass hl₁ mN ε pi_t x * ubar α * ubar β +
    ∫ u : Space3, (u α - ubar α) * (u β - ubar β) * phi1 hl₁ mN ε pi_t x u
  have hcongr : (∫ u : Space3, (u α - ubar α) * (u β - ubar β) * phi1 hl₁ mN ε pi_t x u) =
      ∫ u : Space3, ((u α * u β * phi1 hl₁ mN ε pi_t x u -
        ubar α * (u β * phi1 hl₁ mN ε pi_t x u)) - ubar β * (u α * phi1 hl₁ mN ε pi_t x u)) +
        ubar α * ubar β * phi1 hl₁ mN ε pi_t x u :=
    integral_congr_ae (Eventually.of_forall fun u ↦ by ring)
  rw [hcongr, integral_add h2 h3, integral_sub h1 (hα.const_mul _),
    integral_sub hαβ (hβ.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    ← macroMomentum_def, ← macroMomentum_def, ← macroMass_mul_macroMeanVel hl₁ mN ε pi_t hρ α,
    ← macroMass_mul_macroMeanVel hl₁ mN ε pi_t hρ β, ← macroMass_def]; ring

/-- Spatial force density `F_{N1}^β(t; x)` obtained by integrating `forceDensity1` over `u`. -/
def spatialForceDensity {N : ℕ} (hl₂ : 2 ≤ N) (K D mN ε : ℝ) (Φ' : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (x : Space3) (β : Fin 3) : ℝ :=
  ∫ u : Space3, forceDensity1 hl₂ K D mN ε Φ' pi_t x u β

theorem spatialForceDensity_def {N : ℕ} (hl₂ : 2 ≤ N) (K D mN ε : ℝ) (Φ' : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (x : Space3) (β : Fin 3) :
    spatialForceDensity hl₂ K D mN ε Φ' pi_t x β =
      ∫ u : Space3, forceDensity1 hl₂ K D mN ε Φ' pi_t x u β := by
  unfold spatialForceDensity; rfl

/-- Expanded triple-integral representation of `spatialForceDensity`. -/
theorem spatialForceDensity_eq_integral {N : ℕ} (hl₂ : 2 ≤ N) (K D mN ε : ℝ) (Φ' : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (x : Space3) (β : Fin 3) :
    spatialForceDensity hl₂ K D mN ε Φ' pi_t x β =
      (K / (D * ε)) * ∫ u : Space3, ∫ ξv : Space3 × Space3,
        Φ' ‖ξv.1‖ * (ξv.1 β / ‖ξv.1‖) * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2 := by
  simp only [spatialForceDensity_def, forceDensity1_def, integral_const_mul]

/-- Fluctuation energy flux `χ_N^β(t; x)` appearing in the total-energy balance. -/
def energyFlux {N : ℕ} (hl₁ : 1 ≤ N) (hl₂ : 2 ≤ N) (K D mN ε : ℝ) (Φ : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (x : Space3) (β : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∫ u : Space3, (u β - macroMeanVel hl₁ mN ε pi_t x β) *
    (‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u +
      (K / D) * ∫ ξv : Space3 × Space3, Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2)

theorem energyFlux_def {N : ℕ} (hl₁ : 1 ≤ N) (hl₂ : 2 ≤ N) (K D mN ε : ℝ) (Φ : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (x : Space3) (β : Fin 3) :
    energyFlux hl₁ hl₂ K D mN ε Φ pi_t x β =
      (1 / 2 : ℝ) * ∫ u : Space3, (u β - macroMeanVel hl₁ mN ε pi_t x β) *
        (‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u +
          (K / D) * ∫ ξv : Space3 × Space3, Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2) := by
  unfold energyFlux; rfl

/-- Decomposition of `ū_N^β e_N + χ_N^β` into raw kinetic and potential advective fluxes. -/
theorem energyFlux_decomp {N : ℕ} (hl₁ : 1 ≤ N) (hl₂ : 2 ≤ N) (K D mN ε : ℝ) (Φ : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) (x : Space3) (β : Fin 3)
    (hk0 : Integrable (fun u : Space3 ↦ ‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u) volume)
    (hk1 : Integrable (fun u : Space3 ↦ u β * ‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u) volume)
    (hp0 : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * phi2 hl₂ mN ε pi_t x uξv.1 uξv.2.1 uξv.2.2) volume)
    (hp1 : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      uξv.1 β * Φ ‖uξv.2.1‖ * phi2 hl₂ mN ε pi_t x uξv.1 uξv.2.1 uξv.2.2) volume) :
    macroMeanVel hl₁ mN ε pi_t x β * macroTotalEnergy hl₁ hl₂ K D mN ε Φ pi_t x +
        energyFlux hl₁ hl₂ K D mN ε Φ pi_t x β =
      ((1 / 2 : ℝ) * ∫ u : Space3, u β * ‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u) +
        (K / (2 * D)) * ∫ u : Space3, ∫ ξv : Space3 × Space3,
          u β * Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2 := by
  have hp0_p : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * phi2 hl₂ mN ε pi_t x uξv.1 uξv.2.1 uξv.2.2) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hp0
  have hp1_p : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      uξv.1 β * Φ ‖uξv.2.1‖ * phi2 hl₂ mN ε pi_t x uξv.1 uξv.2.1 uξv.2.2)
      (volume.prod volume) := by simpa only [Measure.volume_eq_prod] using hp1
  have hp0_i : Integrable (fun u : Space3 ↦
      ∫ ξv : Space3 × Space3, Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2) volume :=
    hp0_p.integral_prod_left
  have hp_ae : (fun u : Space3 ↦ u β *
        ∫ ξv : Space3 × Space3, Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2) =ᵐ[volume]
      fun u ↦ ∫ ξv : Space3 × Space3, u β * Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2 := by
    filter_upwards [hp0_p.prod_right_ae] with u _
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun ξv ↦ by ring)
  have hp1_i : Integrable (fun u : Space3 ↦ u β *
      ∫ ξv : Space3 × Space3, Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2) volume :=
    (hp1_p.integral_prod_left).congr hp_ae.symm
  have hp0_c : Integrable (fun u : Space3 ↦ (K / D) *
      ∫ ξv : Space3 × Space3, Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2) volume :=
    hp0_i.const_mul _
  have hs1 : Integrable (fun u : Space3 ↦ u β * ‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u + (K / D) *
      (u β * ∫ ξv : Space3 × Space3, Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2)) volume :=
    hk1.add (hp1_i.const_mul _)
  have hs0 : Integrable (fun u : Space3 ↦ ‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u + (K / D) *
      ∫ ξv : Space3 × Space3, Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2) volume :=
    hk0.add hp0_c
  have hcongr : (∫ u : Space3, (u β - macroMeanVel hl₁ mN ε pi_t x β) *
        (‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u + (K / D) *
          ∫ ξv : Space3 × Space3, Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2)) =
      ∫ u : Space3, (u β * ‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u + (K / D) * (u β *
          ∫ ξv : Space3 × Space3, Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2)) -
        macroMeanVel hl₁ mN ε pi_t x β * (‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u + (K / D) *
          ∫ ξv : Space3 × Space3, Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2) :=
    integral_congr_ae (Eventually.of_forall fun u ↦ by ring)
  have hi1 : (∫ u : Space3, u β * ‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u + (K / D) *
        (u β * ∫ ξv : Space3 × Space3, Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2)) =
      (∫ u : Space3, u β * ‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u) + (K / D) *
        ∫ u : Space3, u β * ∫ ξv : Space3 × Space3,
          Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2 := by
    rw [integral_add hk1 (hp1_i.const_mul _), integral_const_mul]
  have hi0 : (∫ u : Space3, macroMeanVel hl₁ mN ε pi_t x β * (‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u +
        (K / D) * ∫ ξv : Space3 × Space3, Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2)) =
      macroMeanVel hl₁ mN ε pi_t x β * ((∫ u : Space3, ‖u‖ ^ 2 * phi1 hl₁ mN ε pi_t x u) +
        (K / D) * ∫ u : Space3, ∫ ξv : Space3 × Space3,
          Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2) := by
    rw [integral_const_mul, integral_add hk0 hp0_c, integral_const_mul]
  rw [energyFlux_def, macroTotalEnergy_def, macroKineticEnergy_def, macroPotentialEnergy_def,
    hcongr, integral_sub hs1 (hs0.const_mul _), hi1, hi0, integral_congr_ae hp_ae]; ring

/-! ### 2. Single-Particle Local Hierarchy and Hydrodynamic Balance `(2.8)`–`(2.11)` -/

private lemma integral_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {g : E → ℝ} {v : E}
    (hg_int : Integrable g volume) (hg'_int : Integrable (fun x ↦ fderiv ℝ g x v) volume)
    (hg_diff : ∀ x : E, DifferentiableAt ℝ g x) : ∫ x : E, fderiv ℝ g x v = 0 := by
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E ↦ (1 : ℝ)) (g := g) (v := v) (by simp) (by simpa using hg'_int)
    (by simpa using hg_int) (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hg_diff x)

private lemma hasDerivAt_integral_mul {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {w : Y → ℝ} {g : ℝ → Y → ℝ} {t₀ rt : ℝ} (hrt : 0 < rt)
    (hMeas : ∀ τ ∈ ball t₀ rt, AEStronglyMeasurable (fun y ↦ w y * g τ y) μ)
    (hInt : Integrable (fun y ↦ w y * g t₀ y) μ)
    (hMeas_d : AEStronglyMeasurable (fun y ↦ w y * deriv (fun τ ↦ g τ y) t₀) μ)
    (hdiff : ∀ᵐ y ∂μ, ∀ τ ∈ ball t₀ rt, DifferentiableAt ℝ (fun τ' ↦ g τ' y) τ)
    {bound : Y → ℝ} (hb_int : Integrable bound μ)
    (hb : ∀ᵐ y ∂μ, ∀ τ ∈ ball t₀ rt, ‖w y * deriv (fun τ' ↦ g τ' y) τ‖ ≤ bound y) :
    Integrable (fun y ↦ w y * deriv (fun τ ↦ g τ y) t₀) μ ∧
      HasDerivAt (fun τ ↦ ∫ y, w y * g τ y ∂μ) (∫ y, w y * deriv (fun τ ↦ g τ y) t₀ ∂μ) t₀ :=
  hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t₀ hrt)
    (Eventually.mono (ball_mem_nhds t₀ hrt) hMeas) hInt hMeas_d hb hb_int
    (hdiff.mono fun y hy τ hτ ↦ (hy τ hτ).hasDerivAt.const_mul (w y))

private lemma hasFDerivAt_integral_mul_apply {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Y] {μ : Measure Y} {w : Y → ℝ} {g : E → Y → ℝ}
    {p₀ : E} (v : E) {rp : ℝ} (hrp : 0 < rp)
    (hMeas : ∀ p ∈ ball p₀ rp, AEStronglyMeasurable (fun y ↦ w y * g p y) μ)
    (hInt : Integrable (fun y ↦ w y * g p₀ y) μ)
    (hMeas_d : AEStronglyMeasurable (fun y ↦ (w y) • fderiv ℝ (fun p ↦ g p y) p₀) μ)
    (hdiff : ∀ᵐ y ∂μ, ∀ p ∈ ball p₀ rp, DifferentiableAt ℝ (fun p' ↦ g p' y) p)
    {bound : Y → ℝ} (hb_int : Integrable bound μ)
    (hb : ∀ᵐ y ∂μ, ∀ p ∈ ball p₀ rp, ‖(w y) • fderiv ℝ (fun p' ↦ g p' y) p‖ ≤ bound y) :
    Integrable (fun y ↦ w y * fderiv ℝ (fun p ↦ g p y) p₀ v) μ ∧
      HasFDerivAt (fun p ↦ ∫ y, w y * g p y ∂μ)
        (∫ y, (w y) • fderiv ℝ (fun p ↦ g p y) p₀ ∂μ) p₀ ∧
      fderiv ℝ (fun p ↦ ∫ y, w y * g p y ∂μ) p₀ v =
        ∫ y, w y * fderiv ℝ (fun p ↦ g p y) p₀ v ∂μ := by
  have hs := ball_mem_nhds p₀ hrp
  have hMeas_d' : AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun p ↦ w y * g p y) p₀) μ :=
    hMeas_d.congr (hdiff.mono fun y hy ↦ (((hy p₀ (mem_ball_self hrp)).hasFDerivAt.const_mul
      _).fderiv.trans (by ext u; simp [smul_eq_mul])).symm)
  have hb' : ∀ᵐ y ∂μ, ∀ p ∈ ball p₀ rp, ‖fderiv ℝ (fun p' ↦ w y * g p' y) p‖ ≤ bound y := by
    filter_upwards [hdiff, hb] with y hy hbd p hp
    have hfe : fderiv ℝ (fun p' ↦ w y * g p' y) p = (w y) • fderiv ℝ (fun p' ↦ g p' y) p :=
      ((hy p hp).hasFDerivAt.const_mul _).fderiv.trans (by ext u; simp [smul_eq_mul])
    rw [hfe]; exact hbd p hp
  have hd0 := hasFDerivAt_integral_of_dominated_of_fderiv_le hs (Eventually.mono hs hMeas)
    hInt hMeas_d' hb' hb_int (hdiff.mono fun y hy p hp ↦ ((hy p hp).const_mul _).hasFDerivAt)
  have hcongr : ∫ y, fderiv ℝ (fun p ↦ w y * g p y) p₀ ∂μ =
      ∫ y, (w y) • fderiv ℝ (fun p ↦ g p y) p₀ ∂μ := integral_congr_ae (hdiff.mono fun y hy ↦
    ((hy p₀ (mem_ball_self hrp)).hasFDerivAt.const_mul _).fderiv.trans
      (by ext u; simp [smul_eq_mul]))
  rw [hcongr] at hd0
  have hInt_clm : Integrable (fun y ↦ (w y) • fderiv ℝ (fun p ↦ g p y) p₀) μ :=
    hb_int.mono' hMeas_d (hb.mono fun y hbd ↦ hbd p₀ (mem_ball_self hrp))
  exact ⟨(ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hInt_clm, hd0,
    by rw [hd0.fderiv, ContinuousLinearMap.integral_apply hInt_clm]; rfl⟩

private def pairVelDiagCLM : Space3 →L[ℝ] Config3 2 :=
  ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ Space3

private lemma differentiableAt_u_phi2_of_piMarginal {N : ℕ} (hl₂ : 2 ≤ N) (mN ε : ℝ)
    (pi_t : Phase3 N → ℝ) (x u ξ₁ v₁ : Space3)
    (hdiff : DifferentiableAt ℝ (piMarginal hl₂ pi_t) (localToEulerian ε x u ![ξ₁] ![v₁])) :
    DifferentiableAt ℝ (fun u' ↦ phi2 hl₂ mN ε pi_t x u' ξ₁ v₁) u := by
  have heq : (fun u' ↦ localToEulerian ε x u' ![ξ₁] ![v₁]) =
      fun u' ↦ ((localToEulerian ε x 0 ![ξ₁] ![v₁]).1, pairVelDiagCLM u' + Fin.cases 0 ![v₁]) := by
    funext u'; refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · cases i using Fin.cases <;> simp
    · cases i using Fin.cases with
      | zero => simp [pairVelDiagCLM]
      | succ j =>
        rw [Fin.eq_zero j, localToEulerian_snd_succ]
        simp only [Matrix.cons_val_zero, Pi.add_apply, Fin.cases_succ]; rfl
  have hL : DifferentiableAt ℝ (fun u' ↦ localToEulerian ε x u' ![ξ₁] ![v₁]) u := by
    rw [heq]; exact (differentiableAt_const _).prodMk
      (pairVelDiagCLM.differentiableAt.add (differentiableAt_const _))
  simp_rw [phi2_def, phiMarginal_def, pMarginal_def]
  exact (DifferentiableAt.comp (f := fun u' ↦ localToEulerian ε x u' ![ξ₁] ![v₁]) u hdiff hL)
    |>.const_mul _

private lemma hasFDerivAt_and_apply_forceDensity1 {N : ℕ} (hl₂ : 2 ≤ N) (K D mN ε : ℝ)
    (Φ' : ℝ → ℝ) (pi_t : Phase3 N → ℝ) (x u : Space3) (α : Fin 3) {ru : ℝ} (hru : 0 < ru)
    (hMeas_f : ∀ u' ∈ ball u ru, AEStronglyMeasurable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * phi2 hl₂ mN ε pi_t x u' ξv.1 ξv.2) volume)
    (hInt_f : Integrable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2) volume)
    (hMeas_df : AEStronglyMeasurable (fun ξv : Space3 × Space3 ↦ (Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖)) •
      fderiv ℝ (fun u' ↦ phi2 hl₂ mN ε pi_t x u' ξv.1 ξv.2) u) volume)
    (hdiff_u : ∀ᵐ ξv : Space3 × Space3 ∂volume, ∀ u' ∈ ball u ru,
      DifferentiableAt ℝ (fun u'' ↦ phi2 hl₂ mN ε pi_t x u'' ξv.1 ξv.2) u')
    {bound_f : Space3 × Space3 → ℝ} (hb_f_int : Integrable bound_f volume)
    (hb_f : ∀ᵐ ξv : Space3 × Space3 ∂volume, ∀ u' ∈ ball u ru,
      ‖(Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖)) •
        fderiv ℝ (fun u'' ↦ phi2 hl₂ mN ε pi_t x u'' ξv.1 ξv.2) u'‖ ≤ bound_f ξv) :
    DifferentiableAt ℝ (fun u' ↦ forceDensity1 hl₂ K D mN ε Φ' pi_t x u' α) u ∧
      fderiv ℝ (fun u' ↦ forceDensity1 hl₂ K D mN ε Φ' pi_t x u' α) u
          (EuclideanSpace.single α (1 : ℝ)) =
        (K / (D * ε)) * ∫ ξv : Space3 × Space3, Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) *
          fderiv ℝ (fun u'' ↦ phi2 hl₂ mN ε pi_t x u'' ξv.1 ξv.2) u
            (EuclideanSpace.single α (1 : ℝ)) := by
  have h := hasFDerivAt_integral_mul_apply (EuclideanSpace.single α (1 : ℝ)) hru hMeas_f hInt_f
    hMeas_df hdiff_u hb_f_int hb_f
  have hd : HasFDerivAt (fun u' ↦ forceDensity1 hl₂ K D mN ε Φ' pi_t x u' α) _ u :=
    (h.2.1.const_mul (K / (D * ε))).congr_of_eventuallyEq
      (Eventually.of_forall fun u' ↦ (forceDensity1_def hl₂ K D mN ε Φ' pi_t x u' α).symm)
  exact ⟨hd.differentiableAt, by rw [hd.fderiv, smul_apply, smul_eq_mul, ← h.2.1.fderiv, h.2.2]⟩

/-- Single-particle local hierarchy equation for `phi1` expressed via `forceDensity1`. -/
theorem phi1_hierarchy_eq {N : ℕ} (hl : 1 < N) {I : Set ℝ} {D K ε mN : ℝ} {Φ' : ℝ → ℝ}
    (hmN : mN = D * ε ^ 3) (hD : D ≠ 0) (hε : 0 < ε)
    {pi : ℝ → Phase3 N → ℝ} (hpi : IsLiouvilleEquationSolution I K ε Φ' pi)
    {t r : ℝ} (hr : 0 < r) (hI : ball t r ⊆ I) (hsym : IsSymmetricParticles (pi t)) (x u : Space3)
    (hInt_pi : Integrable (fun rest : Phase3 (N - 1) ↦
      pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u Fin.elim0 Fin.elim0) rest)) volume)
    (hMeas_d : AEStronglyMeasurable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ (fun tp : ℝ × Phase3 1 ↦
      pi tp.1 (joinPhase (le_of_lt hl) tp.2 rest))
      (t, localToEulerian ε x u Fin.elim0 Fin.elim0)) volume)
    {bound : Phase3 (N - 1) → ℝ} (hb_int : Integrable bound volume)
    (hb : ∀ᵐ rest ∂volume, ∀ tp ∈ ball (t, localToEulerian ε x u Fin.elim0 Fin.elim0) r,
      ‖fderiv ℝ (fun tp' : ℝ × Phase3 1 ↦
        pi tp'.1 (joinPhase (le_of_lt hl) tp'.2 rest)) tp‖ ≤ bound rest)
    (hInt_tail_x : ∀ k : Fin (N - 1), Integrable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ (fun r' ↦
      pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u Fin.elim0 Fin.elim0) (r', rest.2)))
      rest.1 (Pi.single k (rest.2 k))) volume)
    (hInt_tail_u : ∀ k : Fin (N - 1), Integrable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ (fun w ↦
      pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u Fin.elim0 Fin.elim0) (rest.1, w)))
      rest.2 (Pi.single k (pairForce K ε Φ' (joinPhase (le_of_lt hl)
        (localToEulerian ε x u Fin.elim0 Fin.elim0) rest).1 ⟨1 + k.1, by omega⟩))) volume)
    (hInt_cross : ∀ α : Fin 3, Integrable (fun rest : Phase3 (N - 1) ↦ (K / ε) *
      (Φ' (‖x - rest.1 ⟨0, by omega⟩‖ / ε) / ‖x - rest.1 ⟨0, by omega⟩‖) *
      (rest.1 ⟨0, by omega⟩ α - x α) * fderiv ℝ (fun vel ↦ pi t (joinPhase (le_of_lt hl)
        ((localToEulerian ε x u Fin.elim0 Fin.elim0).1, vel) rest))
      (localToEulerian ε x u Fin.elim0 Fin.elim0).2 (Pi.single 0 (EuclideanSpace.single α 1)))
      volume)
    {ru : ℝ} (hru : 0 < ru)
    (hdiff_succ : ∀ u' ∈ ball u ru, ∀ ηw : Space3 × Space3,
      DifferentiableAt ℝ (piMarginal hl (pi t)) (localToEulerian ε x u' ![ηw.1] ![ηw.2]))
    (hMeas_f : ∀ u' ∈ ball u ru, ∀ α : Fin 3, AEStronglyMeasurable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * phi2 hl mN ε (pi t) x u' ξv.1 ξv.2) volume)
    (hInt_succ_w : ∀ α : Fin 3, Integrable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * phi2 hl mN ε (pi t) x u ξv.1 ξv.2) volume)
    (hInt_succ_dw : ∀ α : Fin 3, Integrable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * fderiv ℝ (fun w' ↦ phi2 hl mN ε (pi t) x u ξv.1 w') ξv.2
        (EuclideanSpace.single α 1)) volume)
    (hMeas_df : ∀ α : Fin 3, AEStronglyMeasurable (fun ξv : Space3 × Space3 ↦
      (Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖)) • fderiv ℝ (fun u' ↦ phi2 hl mN ε (pi t) x u' ξv.1 ξv.2) u)
      volume)
    {bound_f : Space3 × Space3 → ℝ} (hb_f_int : Integrable bound_f volume)
    (hb_f : ∀ α : Fin 3, ∀ᵐ ξv : Space3 × Space3 ∂volume, ∀ u' ∈ ball u ru,
      ‖(Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖)) •
        fderiv ℝ (fun u'' ↦ phi2 hl mN ε (pi t) x u'' ξv.1 ξv.2) u'‖ ≤ bound_f ξv) :
    deriv (fun τ ↦ phi1 (le_of_lt hl) mN ε (pi τ) x u) t +
        ∑ α : Fin 3, u α * fderiv ℝ (fun x' ↦ phi1 (le_of_lt hl) mN ε (pi t) x' u) x
          (EuclideanSpace.single α (1 : ℝ)) =
      - ∑ α : Fin 3, fderiv ℝ (fun u' ↦ forceDensity1 hl K D mN ε Φ' (pi t) x u' α) u
          (EuclideanSpace.single α (1 : ℝ)) := by
  have hdiff_u : ∀ ξv : Space3 × Space3, ∀ u' ∈ ball u ru,
      DifferentiableAt ℝ (fun u'' ↦ phi2 hl mN ε (pi t) x u'' ξv.1 ξv.2) u' := fun ξv u' hu' ↦
    differentiableAt_u_phi2_of_piMarginal hl mN ε (pi t) x u' ξv.1 ξv.2 (hdiff_succ u' hu' ξv)
  have hfd (α : Fin 3) := hasFDerivAt_and_apply_forceDensity1 hl K D mN ε Φ' (pi t) x u α hru
    (fun u' hu' ↦ hMeas_f u' hu' α) (hInt_succ_w α) (hMeas_df α)
    (Eventually.of_forall (hdiff_u ·)) hb_f_int (hb_f α)
  have hInt_term (α : Fin 3) : Integrable (fun ηw : Space3 × Space3 ↦ Φ' ‖ηw.1‖ *
      (ηw.1 α / ‖ηw.1‖) * fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
        (Fin.snoc Fin.elim0 ηw.1) (Fin.snoc Fin.elim0 ηw.2)) u
      (EuclideanSpace.single α 1)) volume := by
    have hsm : AEStronglyMeasurable (fun ηw : Space3 × Space3 ↦ Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        fderiv ℝ (fun u' ↦ phi2 hl mN ε (pi t) x u' ηw.1 ηw.2) u
          (EuclideanSpace.single α 1)) volume :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single α 1)).continuous
        |>.comp_aestronglyMeasurable (hMeas_df α)
    have hbd : ∀ᵐ ηw : Space3 × Space3 ∂volume,
        ‖Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) * fderiv ℝ (fun u' ↦ phi2 hl mN ε (pi t) x u' ηw.1 ηw.2) u
          (EuclideanSpace.single α 1)‖ ≤ bound_f ηw := by
      filter_upwards [hb_f α] with ηw hηw
      have h1 := (ContinuousLinearMap.le_opNorm
        ((Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) •
          fderiv ℝ (fun u' ↦ phi2 hl mN ε (pi t) x u' ηw.1 ηw.2) u)
        (EuclideanSpace.single α (1 : ℝ))).trans
          (mul_le_mul_of_nonneg_right (hηw u (mem_ball_self hru)) (norm_nonneg _))
      have hnorm : ‖(EuclideanSpace.single α (1 : ℝ) : Space3)‖ = 1 := by simp
      rwa [hnorm, mul_one] at h1
    simpa only [snoc_elim0_eq, ← phi2_def] using hb_f_int.mono' hsm hbd
  have hInt_rhs : Integrable (fun ηw : Space3 × Space3 ↦ ∑ α : Fin 3, (Φ' ‖ηw.1‖ *
      (ηw.1 α / ‖ηw.1‖) * fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
        (Fin.snoc Fin.elim0 ηw.1) (Fin.snoc Fin.elim0 ηw.2)) u (EuclideanSpace.single α 1) +
      ∑ i : Fin 0, (Φ' ‖ηw.1 - (Fin.elim0 i : Space3)‖ *
          ((ηw.1 α - (Fin.elim0 i : Space3) α) / ‖ηw.1 - (Fin.elim0 i : Space3)‖) -
          Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) * fderiv ℝ (fun v' ↦ phiMarginal hl mN ε (pi t) x u
            (Fin.snoc Fin.elim0 ηw.1) (Fin.snoc v' ηw.2)) Fin.elim0
            (Pi.single i (EuclideanSpace.single α 1)))) volume := by
    refine (integrable_finsetSum Finset.univ fun α _ ↦ hInt_term α).congr
      (Eventually.of_forall fun ηw ↦ ?_)
    simp
  have hbb := bbgky_phi_local_hierarchy (m := 0) hl hmN hD hε hpi hr hI hsym x u Fin.elim0
    Fin.elim0 hInt_pi hMeas_d hb_int hb hInt_tail_x hInt_tail_u
    (fun j α ↦ by rw [show j = 0 from Fin.ext (by omega)]; simpa using hInt_cross α)
    (fun ηw ↦ by rw [snoc_elim0_eq, snoc_elim0_eq]; exact hdiff_succ u (mem_ball_self hru) ηw)
    (fun α ↦ by simpa only [snoc_elim0_eq, ← phi2_def] using hInt_succ_w α)
    (fun α ↦ by simpa only [snoc_elim0_eq, ← phi2_def] using hInt_succ_dw α) hInt_rhs
  simp only [B_l0_zero, zero_mul, Finset.sum_const_zero, Fin.sum_univ_zero, add_zero,
    snoc_elim0_eq, ← phi1_def, ← phi2_def] at hbb
  have hsum_int : (∫ ηw : Space3 × Space3, ∑ α : Fin 3, Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        fderiv ℝ (fun u' ↦ phi2 hl mN ε (pi t) x u' ηw.1 ηw.2) u (EuclideanSpace.single α 1)) =
      ∑ α : Fin 3, ∫ ηw : Space3 × Space3, Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        fderiv ℝ (fun u' ↦ phi2 hl mN ε (pi t) x u' ηw.1 ηw.2) u (EuclideanSpace.single α 1) :=
    integral_finsetSum _ fun α _ ↦ by simpa only [snoc_elim0_eq, ← phi2_def] using hInt_term α
  rw [hsum_int] at hbb; simp_rw [fun α ↦ (hfd α).2, ← Finset.mul_sum]
  exact mul_left_cancel₀ hε.ne' (by rw [hbb]; field_simp [hε.ne', hD])

private lemma weighted_phi1_balance_of_hierarchy {N : ℕ} (hl₁ : 1 ≤ N) (hl₂ : 2 ≤ N)
    (K D mN ε : ℝ) (Φ' : ℝ → ℝ) (pi : ℝ → Phase3 N → ℝ) (t : ℝ) (x : Space3) (w : Space3 → ℝ)
    (hw_cont : Continuous w)
    (h28 : ∀ u : Space3, deriv (fun τ ↦ phi1 hl₁ mN ε (pi τ) x u) t +
      ∑ α : Fin 3, u α * fderiv ℝ (fun x' ↦ phi1 hl₁ mN ε (pi t) x' u) x
        (EuclideanSpace.single α 1) = - ∑ α : Fin 3, fderiv ℝ (fun u' ↦
          forceDensity1 hl₂ K D mN ε Φ' (pi t) x u' α) u (EuclideanSpace.single α 1))
    {rt rx : ℝ} (hrt : 0 < rt) (hrx : 0 < rx)
    (hMeas_phi1_t : ∀ τ ∈ ball t rt,
      AEStronglyMeasurable (fun u : Space3 ↦ phi1 hl₁ mN ε (pi τ) x u) volume)
    (hInt_t : Integrable (fun u : Space3 ↦ w u * phi1 hl₁ mN ε (pi t) x u) volume)
    (hMeas_dphi1_t : AEStronglyMeasurable
      (fun u : Space3 ↦ deriv (fun τ ↦ phi1 hl₁ mN ε (pi τ) x u) t) volume)
    (hdiff_phi1_t : ∀ᵐ u : Space3 ∂volume, ∀ τ ∈ ball t rt,
      DifferentiableAt ℝ (fun τ' ↦ phi1 hl₁ mN ε (pi τ') x u) τ)
    {bound_t : Space3 → ℝ} (hb_t_int : Integrable bound_t volume)
    (hb_t : ∀ᵐ u : Space3 ∂volume, ∀ τ ∈ ball t rt,
      ‖w u * deriv (fun τ' ↦ phi1 hl₁ mN ε (pi τ') x u) τ‖ ≤ bound_t u)
    (hMeas_phi1_x : ∀ x' ∈ ball x rx,
      AEStronglyMeasurable (fun u : Space3 ↦ phi1 hl₁ mN ε (pi t) x' u) volume)
    (hInt_x : ∀ α : Fin 3,
      Integrable (fun u : Space3 ↦ (u α * w u) * phi1 hl₁ mN ε (pi t) x u) volume)
    (hMeas_dphi1_x : AEStronglyMeasurable
      (fun u : Space3 ↦ fderiv ℝ (fun x' ↦ phi1 hl₁ mN ε (pi t) x' u) x) volume)
    (hdiff_phi1_x : ∀ᵐ u : Space3 ∂volume, ∀ x' ∈ ball x rx,
      DifferentiableAt ℝ (fun x'' ↦ phi1 hl₁ mN ε (pi t) x'' u) x')
    {bound_x : Space3 → ℝ} (hb_x_int : Integrable bound_x volume)
    (hb_x : ∀ᵐ u : Space3 ∂volume, ∀ x' ∈ ball x rx,
      ‖u‖ * ‖w u‖ * ‖fderiv ℝ (fun x'' ↦ phi1 hl₁ mN ε (pi t) x'' u) x'‖ ≤ bound_x u)
    (hInt_w_df1 : ∀ α : Fin 3, Integrable (fun u : Space3 ↦ w u * fderiv ℝ
      (fun u' ↦ forceDensity1 hl₂ K D mN ε Φ' (pi t) x u' α) u (EuclideanSpace.single α 1))
      volume) :
    HasDerivAt (fun τ ↦ ∫ u : Space3, w u * phi1 hl₁ mN ε (pi τ) x u)
        (∫ u : Space3, w u * deriv (fun τ ↦ phi1 hl₁ mN ε (pi τ) x u) t) t ∧
      (∀ α : Fin 3, DifferentiableAt ℝ
        (fun x' ↦ ∫ u : Space3, (u α * w u) * phi1 hl₁ mN ε (pi t) x' u) x) ∧
      deriv (fun τ ↦ ∫ u : Space3, w u * phi1 hl₁ mN ε (pi τ) x u) t +
          ∑ α : Fin 3, fderiv ℝ (fun x' ↦ ∫ u : Space3, (u α * w u) *
            phi1 hl₁ mN ε (pi t) x' u) x (EuclideanSpace.single α 1) =
        - ∑ α : Fin 3, ∫ u : Space3, w u * fderiv ℝ (fun u' ↦
            forceDensity1 hl₂ K D mN ε Φ' (pi t) x u' α) u (EuclideanSpace.single α 1) := by
  have hdt := hasDerivAt_integral_mul hrt
    (fun τ hτ ↦ hw_cont.aestronglyMeasurable.mul (hMeas_phi1_t τ hτ)) hInt_t
    (hw_cont.aestronglyMeasurable.mul hMeas_dphi1_t) hdiff_phi1_t hb_t_int hb_t
  have hdx (α : Fin 3) := hasFDerivAt_integral_mul_apply (w := fun u : Space3 ↦ u α * w u)
    (EuclideanSpace.single α (1 : ℝ)) hrx
    (fun x' hx' ↦ ((show Continuous (fun u : Space3 ↦ u α * w u) from
      (EuclideanSpace.proj α).continuous.mul hw_cont).aestronglyMeasurable).mul
      (hMeas_phi1_x x' hx')) (hInt_x α)
    ((show Continuous (fun u : Space3 ↦ u α * w u) from
      (EuclideanSpace.proj α).continuous.mul hw_cont).aestronglyMeasurable.smul hMeas_dphi1_x)
    hdiff_phi1_x hb_x_int (hb_x.mono fun u hu x' hx' ↦ by
      have h2 : |u α| ≤ ‖u‖ := by
        have hp := PiLp.norm_apply_le u α; rwa [Real.norm_eq_abs] at hp
      dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
        (norm_nonneg _)).trans (hu x' hx'))
  refine ⟨hdt.2, fun α ↦ (hdx α).2.1.differentiableAt, ?_⟩
  rw [hdt.2.deriv]
  simp_rw [fun α ↦ (hdx α).2.2, ← integral_finsetSum _ fun α _ ↦ (hdx α).1,
    ← integral_add hdt.1 (integrable_finsetSum _ fun α _ ↦ (hdx α).1)]
  have hcongr : (∫ u : Space3, w u * deriv (fun τ ↦ phi1 hl₁ mN ε (pi τ) x u) t +
        ∑ α : Fin 3, (u α * w u) * fderiv ℝ (fun x' ↦ phi1 hl₁ mN ε (pi t) x' u) x
          (EuclideanSpace.single α 1)) =
      ∫ u : Space3, - ∑ α : Fin 3, w u * fderiv ℝ
        (fun u' ↦ forceDensity1 hl₂ K D mN ε Φ' (pi t) x u' α) u (EuclideanSpace.single α 1) := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hmul := congrArg (w u * ·) (h28 u)
    dsimp only at hmul; rw [mul_add, Finset.mul_sum, mul_neg, Finset.mul_sum] at hmul
    calc w u * deriv (fun τ ↦ phi1 hl₁ mN ε (pi τ) x u) t + ∑ α : Fin 3, (u α * w u) *
          fderiv ℝ (fun x' ↦ phi1 hl₁ mN ε (pi t) x' u) x (EuclideanSpace.single α 1)
        = w u * deriv (fun τ ↦ phi1 hl₁ mN ε (pi τ) x u) t + ∑ α : Fin 3, w u * (u α *
            fderiv ℝ (fun x' ↦ phi1 hl₁ mN ε (pi t) x' u) x (EuclideanSpace.single α 1)) := by
          congr 1; exact Finset.sum_congr rfl fun α _ ↦ by ring
      _ = _ := hmul
  rw [hcongr, integral_neg, integral_finsetSum Finset.univ fun α _ ↦ hInt_w_df1 α]

/-- Macroscopic continuity equation `∂_t ρ_N + ∑ α, ∂_{x^α}(ρ_N ū_N^α) = 0` on a non-vacuum
spatial neighborhood. -/
theorem macroMass_continuity_eq {N : ℕ} (hl : 1 < N) {I : Set ℝ} {D K ε mN : ℝ} {Φ' : ℝ → ℝ}
    (hmN : mN = D * ε ^ 3) (hD : D ≠ 0) (hε : 0 < ε)
    {pi : ℝ → Phase3 N → ℝ} (hpi : IsLiouvilleEquationSolution I K ε Φ' pi)
    {t r : ℝ} (hr : 0 < r) (hI : ball t r ⊆ I) (hsym : IsSymmetricParticles (pi t)) (x : Space3)
    (hInt_pi : ∀ u, Integrable (fun rest : Phase3 (N - 1) ↦
      pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u Fin.elim0 Fin.elim0) rest)) volume)
    (hMeas_d : ∀ u, AEStronglyMeasurable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ (fun tp : ℝ ×
      Phase3 1 ↦ pi tp.1 (joinPhase (le_of_lt hl) tp.2 rest))
      (t, localToEulerian ε x u Fin.elim0 Fin.elim0)) volume)
    (bound : Space3 → Phase3 (N - 1) → ℝ) (hb_int : ∀ u, Integrable (bound u) volume)
    (hb : ∀ u, ∀ᵐ rest ∂volume, ∀ tp ∈ ball (t, localToEulerian ε x u Fin.elim0 Fin.elim0) r,
      ‖fderiv ℝ (fun tp' : ℝ × Phase3 1 ↦
        pi tp'.1 (joinPhase (le_of_lt hl) tp'.2 rest)) tp‖ ≤ bound u rest)
    (hInt_tail_x : ∀ u, ∀ k : Fin (N - 1), Integrable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ
      (fun r' ↦ pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u Fin.elim0 Fin.elim0)
        (r', rest.2))) rest.1 (Pi.single k (rest.2 k))) volume)
    (hInt_tail_u : ∀ u, ∀ k : Fin (N - 1), Integrable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ
      (fun w ↦ pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u Fin.elim0 Fin.elim0)
        (rest.1, w))) rest.2 (Pi.single k (pairForce K ε Φ' (joinPhase (le_of_lt hl)
        (localToEulerian ε x u Fin.elim0 Fin.elim0) rest).1 ⟨1 + k.1, by omega⟩))) volume)
    (hInt_cross : ∀ u, ∀ α : Fin 3, Integrable (fun rest : Phase3 (N - 1) ↦ (K / ε) *
      (Φ' (‖x - rest.1 ⟨0, by omega⟩‖ / ε) / ‖x - rest.1 ⟨0, by omega⟩‖) *
      (rest.1 ⟨0, by omega⟩ α - x α) * fderiv ℝ (fun vel ↦ pi t (joinPhase (le_of_lt hl)
        ((localToEulerian ε x u Fin.elim0 Fin.elim0).1, vel) rest))
      (localToEulerian ε x u Fin.elim0 Fin.elim0).2 (Pi.single 0 (EuclideanSpace.single α 1)))
      volume)
    (ru : Space3 → ℝ) (hru : ∀ u, 0 < ru u)
    (hdiff_succ : ∀ u, ∀ u' ∈ ball u (ru u), ∀ ηw : Space3 × Space3,
      DifferentiableAt ℝ (piMarginal hl (pi t)) (localToEulerian ε x u' ![ηw.1] ![ηw.2]))
    (hMeas_f : ∀ u' : Space3, ∀ α : Fin 3, AEStronglyMeasurable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * phi2 hl mN ε (pi t) x u' ξv.1 ξv.2) volume)
    (hInt_succ_w : ∀ u, ∀ α : Fin 3, Integrable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * phi2 hl mN ε (pi t) x u ξv.1 ξv.2) volume)
    (hInt_succ_dw : ∀ u, ∀ α : Fin 3, Integrable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * fderiv ℝ (fun w' ↦ phi2 hl mN ε (pi t) x u ξv.1 w') ξv.2
        (EuclideanSpace.single α 1)) volume)
    (hMeas_df : ∀ u, ∀ α : Fin 3, AEStronglyMeasurable (fun ξv : Space3 × Space3 ↦
      (Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖)) • fderiv ℝ (fun u' ↦ phi2 hl mN ε (pi t) x u' ξv.1 ξv.2) u)
      volume)
    (bound_f : Space3 → Space3 × Space3 → ℝ) (hb_f_int : ∀ u, Integrable (bound_f u) volume)
    (hb_f : ∀ u, ∀ α : Fin 3, ∀ᵐ ξv : Space3 × Space3 ∂volume, ∀ u' ∈ ball u (ru u),
      ‖(Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖)) •
        fderiv ℝ (fun u'' ↦ phi2 hl mN ε (pi t) x u'' ξv.1 ξv.2) u'‖ ≤ bound_f u ξv)
    {rt rx : ℝ} (hrt : 0 < rt) (hrx : 0 < rx)
    (hρ : ∀ x' ∈ ball x rx, macroMass (le_of_lt hl) mN ε (pi t) x' ≠ 0)
    (hMeas_phi1_t : ∀ τ ∈ ball t rt,
      AEStronglyMeasurable (fun u : Space3 ↦ phi1 (le_of_lt hl) mN ε (pi τ) x u) volume)
    (hInt_phi1_t : Integrable (fun u : Space3 ↦ phi1 (le_of_lt hl) mN ε (pi t) x u) volume)
    (hMeas_dphi1_t : AEStronglyMeasurable
      (fun u : Space3 ↦ deriv (fun τ ↦ phi1 (le_of_lt hl) mN ε (pi τ) x u) t) volume)
    (hdiff_phi1_t : ∀ᵐ u : Space3 ∂volume, ∀ τ ∈ ball t rt,
      DifferentiableAt ℝ (fun τ' ↦ phi1 (le_of_lt hl) mN ε (pi τ') x u) τ)
    {bound_t : Space3 → ℝ} (hb_t_int : Integrable bound_t volume)
    (hb_t : ∀ᵐ u : Space3 ∂volume, ∀ τ ∈ ball t rt,
      ‖deriv (fun τ' ↦ phi1 (le_of_lt hl) mN ε (pi τ') x u) τ‖ ≤ bound_t u)
    (hMeas_phi1_x : ∀ x' ∈ ball x rx,
      AEStronglyMeasurable (fun u : Space3 ↦ phi1 (le_of_lt hl) mN ε (pi t) x' u) volume)
    (hInt_u_phi1 : ∀ α : Fin 3,
      Integrable (fun u : Space3 ↦ u α * phi1 (le_of_lt hl) mN ε (pi t) x u) volume)
    (hMeas_dphi1_x : AEStronglyMeasurable
      (fun u : Space3 ↦ fderiv ℝ (fun x' ↦ phi1 (le_of_lt hl) mN ε (pi t) x' u) x) volume)
    (hdiff_phi1_x : ∀ᵐ u : Space3 ∂volume, ∀ x' ∈ ball x rx,
      DifferentiableAt ℝ (fun x'' ↦ phi1 (le_of_lt hl) mN ε (pi t) x'' u) x')
    {bound_x : Space3 → ℝ} (hb_x_int : Integrable bound_x volume)
    (hb_x : ∀ᵐ u : Space3 ∂volume, ∀ x' ∈ ball x rx,
      ‖u‖ * ‖fderiv ℝ (fun x'' ↦ phi1 (le_of_lt hl) mN ε (pi t) x'' u) x'‖ ≤ bound_x u)
    (hInt_f1 : ∀ α : Fin 3,
      Integrable (fun u : Space3 ↦ forceDensity1 hl K D mN ε Φ' (pi t) x u α) volume)
    (hInt_df1 : ∀ α : Fin 3, Integrable (fun u : Space3 ↦ fderiv ℝ (fun u' ↦
      forceDensity1 hl K D mN ε Φ' (pi t) x u' α) u (EuclideanSpace.single α 1)) volume) :
    deriv (fun τ ↦ macroMass (le_of_lt hl) mN ε (pi τ) x) t + ∑ α : Fin 3, fderiv ℝ (fun x' ↦
      macroMass (le_of_lt hl) mN ε (pi t) x' * macroMeanVel (le_of_lt hl) mN ε (pi t) x' α) x
      (EuclideanSpace.single α (1 : ℝ)) = 0 := by
  have hev (α : Fin 3) : (fun x' ↦ macroMass (le_of_lt hl) mN ε (pi t) x' *
      macroMeanVel (le_of_lt hl) mN ε (pi t) x' α) =ᶠ[𝓝 x]
      fun x' ↦ macroMomentum (le_of_lt hl) mN ε (pi t) x' α :=
    Eventually.mono (ball_mem_nhds x hrx) fun x' hx' ↦
      macroMass_mul_macroMeanVel (le_of_lt hl) mN ε (pi t) (hρ x' hx') α
  have hsum_eq : (∑ α : Fin 3, fderiv ℝ (fun x' ↦ macroMass (le_of_lt hl) mN ε (pi t) x' *
        macroMeanVel (le_of_lt hl) mN ε (pi t) x' α) x (EuclideanSpace.single α 1)) =
      ∑ α : Fin 3, fderiv ℝ (fun x' ↦ macroMomentum (le_of_lt hl) mN ε (pi t) x' α) x
        (EuclideanSpace.single α 1) := Finset.sum_congr rfl fun α _ ↦
    congrArg (fun L : Space3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single α 1)) (hev α).fderiv_eq
  rw [hsum_eq]
  have h28 (u : Space3) := phi1_hierarchy_eq hl hmN hD hε hpi hr hI hsym x u (hInt_pi u)
    (hMeas_d u) (hb_int u) (hb u) (hInt_tail_x u) (hInt_tail_u u) (hInt_cross u) (hru u)
    (hdiff_succ u) (fun u' _ α ↦ hMeas_f u' α) (hInt_succ_w u) (hInt_succ_dw u)
    (hMeas_df u) (hb_f_int u) (hb_f u)
  have hbal := (weighted_phi1_balance_of_hierarchy (le_of_lt hl) hl K D mN ε Φ' pi t x
    (fun _ ↦ 1) continuous_const h28 hrt hrx hMeas_phi1_t
    (hInt_phi1_t.congr (Eventually.of_forall fun u ↦ (one_mul _).symm))
    hMeas_dphi1_t hdiff_phi1_t hb_t_int
    (hb_t.mono fun u hu τ hτ ↦ by rw [one_mul]; exact hu τ hτ) hMeas_phi1_x
    (fun α ↦ (hInt_u_phi1 α).congr (Eventually.of_forall fun u ↦ by ring))
    hMeas_dphi1_x hdiff_phi1_x hb_x_int
    (hb_x.mono fun u hu x' hx' ↦ by rw [norm_one, mul_one]; exact hu x' hx')
    (fun α ↦ (hInt_df1 α).congr (Eventually.of_forall fun u ↦ (one_mul _).symm))).2.2
  have hibp (α : Fin 3) : ∫ u : Space3, fderiv ℝ
      (fun u' ↦ forceDensity1 hl K D mN ε Φ' (pi t) x u' α) u (EuclideanSpace.single α 1) = 0 :=
    integral_fderiv_eq_zero (hInt_f1 α) (hInt_df1 α) fun u ↦
      (hasFDerivAt_and_apply_forceDensity1 hl K D mN ε Φ' (pi t) x u α (hru u)
        (fun u' _ ↦ hMeas_f u' α) (hInt_succ_w u α) (hMeas_df u α)
        (Eventually.of_forall fun ξv u' hu' ↦ differentiableAt_u_phi2_of_piMarginal hl mN ε (pi t)
          x u' ξv.1 ξv.2 (hdiff_succ u u' hu' ξv)) (hb_f_int u) (hb_f u α)).1
  simp only [one_mul, mul_one, macroMass_def, macroMomentum_def] at hbal ⊢
  rw [hbal]; simp_rw [hibp, Finset.sum_const_zero, neg_zero]

/-- Macroscopic momentum balance equation with Reynolds stress and spatial force density. -/
theorem macroMomentum_balance_eq {N : ℕ} (hl : 1 < N) {I : Set ℝ} {D K ε mN : ℝ} {Φ' : ℝ → ℝ}
    (hmN : mN = D * ε ^ 3) (hD : D ≠ 0) (hε : 0 < ε)
    {pi : ℝ → Phase3 N → ℝ} (hpi : IsLiouvilleEquationSolution I K ε Φ' pi)
    {t r : ℝ} (hr : 0 < r) (hI : ball t r ⊆ I) (hsym : IsSymmetricParticles (pi t))
    (x : Space3) (β : Fin 3)
    (hInt_pi : ∀ u, Integrable (fun rest : Phase3 (N - 1) ↦
      pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u Fin.elim0 Fin.elim0) rest)) volume)
    (hMeas_d : ∀ u, AEStronglyMeasurable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ (fun tp : ℝ ×
      Phase3 1 ↦ pi tp.1 (joinPhase (le_of_lt hl) tp.2 rest))
      (t, localToEulerian ε x u Fin.elim0 Fin.elim0)) volume)
    (bound : Space3 → Phase3 (N - 1) → ℝ) (hb_int : ∀ u, Integrable (bound u) volume)
    (hb : ∀ u, ∀ᵐ rest ∂volume, ∀ tp ∈ ball (t, localToEulerian ε x u Fin.elim0 Fin.elim0) r,
      ‖fderiv ℝ (fun tp' : ℝ × Phase3 1 ↦
        pi tp'.1 (joinPhase (le_of_lt hl) tp'.2 rest)) tp‖ ≤ bound u rest)
    (hInt_tail_x : ∀ u, ∀ k : Fin (N - 1), Integrable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ
      (fun r' ↦ pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u Fin.elim0 Fin.elim0)
        (r', rest.2))) rest.1 (Pi.single k (rest.2 k))) volume)
    (hInt_tail_u : ∀ u, ∀ k : Fin (N - 1), Integrable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ
      (fun w ↦ pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u Fin.elim0 Fin.elim0)
        (rest.1, w))) rest.2 (Pi.single k (pairForce K ε Φ' (joinPhase (le_of_lt hl)
        (localToEulerian ε x u Fin.elim0 Fin.elim0) rest).1 ⟨1 + k.1, by omega⟩))) volume)
    (hInt_cross : ∀ u, ∀ α : Fin 3, Integrable (fun rest : Phase3 (N - 1) ↦ (K / ε) *
      (Φ' (‖x - rest.1 ⟨0, by omega⟩‖ / ε) / ‖x - rest.1 ⟨0, by omega⟩‖) *
      (rest.1 ⟨0, by omega⟩ α - x α) * fderiv ℝ (fun vel ↦ pi t (joinPhase (le_of_lt hl)
        ((localToEulerian ε x u Fin.elim0 Fin.elim0).1, vel) rest))
      (localToEulerian ε x u Fin.elim0 Fin.elim0).2 (Pi.single 0 (EuclideanSpace.single α 1)))
      volume)
    (ru : Space3 → ℝ) (hru : ∀ u, 0 < ru u)
    (hdiff_succ : ∀ u, ∀ u' ∈ ball u (ru u), ∀ ηw : Space3 × Space3,
      DifferentiableAt ℝ (piMarginal hl (pi t)) (localToEulerian ε x u' ![ηw.1] ![ηw.2]))
    (hMeas_f : ∀ u' : Space3, ∀ α : Fin 3, AEStronglyMeasurable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * phi2 hl mN ε (pi t) x u' ξv.1 ξv.2) volume)
    (hInt_succ_w : ∀ u, ∀ α : Fin 3, Integrable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * phi2 hl mN ε (pi t) x u ξv.1 ξv.2) volume)
    (hInt_succ_dw : ∀ u, ∀ α : Fin 3, Integrable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * fderiv ℝ (fun w' ↦ phi2 hl mN ε (pi t) x u ξv.1 w') ξv.2
        (EuclideanSpace.single α 1)) volume)
    (hMeas_df : ∀ u, ∀ α : Fin 3, AEStronglyMeasurable (fun ξv : Space3 × Space3 ↦
      (Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖)) • fderiv ℝ (fun u' ↦ phi2 hl mN ε (pi t) x u' ξv.1 ξv.2) u)
      volume)
    (bound_f : Space3 → Space3 × Space3 → ℝ) (hb_f_int : ∀ u, Integrable (bound_f u) volume)
    (hb_f : ∀ u, ∀ α : Fin 3, ∀ᵐ ξv : Space3 × Space3 ∂volume, ∀ u' ∈ ball u (ru u),
      ‖(Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖)) •
        fderiv ℝ (fun u'' ↦ phi2 hl mN ε (pi t) x u'' ξv.1 ξv.2) u'‖ ≤ bound_f u ξv)
    {rt rx : ℝ} (hrt : 0 < rt) (hrx : 0 < rx)
    (hρt : ∀ τ ∈ ball t rt, macroMass (le_of_lt hl) mN ε (pi τ) x ≠ 0)
    (hρx : ∀ x' ∈ ball x rx, macroMass (le_of_lt hl) mN ε (pi t) x' ≠ 0)
    (hMeas_phi1_t : ∀ τ ∈ ball t rt,
      AEStronglyMeasurable (fun u : Space3 ↦ phi1 (le_of_lt hl) mN ε (pi τ) x u) volume)
    (hInt_u_phi1_t : Integrable (fun u : Space3 ↦ u β * phi1 (le_of_lt hl) mN ε (pi t) x u) volume)
    (hMeas_dphi1_t : AEStronglyMeasurable
      (fun u : Space3 ↦ deriv (fun τ ↦ phi1 (le_of_lt hl) mN ε (pi τ) x u) t) volume)
    (hdiff_phi1_t : ∀ᵐ u : Space3 ∂volume, ∀ τ ∈ ball t rt,
      DifferentiableAt ℝ (fun τ' ↦ phi1 (le_of_lt hl) mN ε (pi τ') x u) τ)
    {bound_t : Space3 → ℝ} (hb_t_int : Integrable bound_t volume)
    (hb_t : ∀ᵐ u : Space3 ∂volume, ∀ τ ∈ ball t rt,
      ‖u β * deriv (fun τ' ↦ phi1 (le_of_lt hl) mN ε (pi τ') x u) τ‖ ≤ bound_t u)
    (hMeas_phi1_x : ∀ x' ∈ ball x rx,
      AEStronglyMeasurable (fun u : Space3 ↦ phi1 (le_of_lt hl) mN ε (pi t) x' u) volume)
    (hInt_phi1_x : ∀ x' ∈ ball x rx,
      Integrable (fun u : Space3 ↦ phi1 (le_of_lt hl) mN ε (pi t) x' u) volume)
    (hInt_u_phi1_x : ∀ x' ∈ ball x rx, ∀ α : Fin 3,
      Integrable (fun u : Space3 ↦ u α * phi1 (le_of_lt hl) mN ε (pi t) x' u) volume)
    (hInt_uu_phi1_x : ∀ x' ∈ ball x rx, ∀ α : Fin 3,
      Integrable (fun u : Space3 ↦ (u α * u β) * phi1 (le_of_lt hl) mN ε (pi t) x' u) volume)
    (hMeas_dphi1_x : AEStronglyMeasurable
      (fun u : Space3 ↦ fderiv ℝ (fun x' ↦ phi1 (le_of_lt hl) mN ε (pi t) x' u) x) volume)
    (hdiff_phi1_x : ∀ᵐ u : Space3 ∂volume, ∀ x' ∈ ball x rx,
      DifferentiableAt ℝ (fun x'' ↦ phi1 (le_of_lt hl) mN ε (pi t) x'' u) x')
    {bound_x : Space3 → ℝ} (hb_x_int : Integrable bound_x volume)
    (hb_x : ∀ᵐ u : Space3 ∂volume, ∀ x' ∈ ball x rx,
      ‖u‖ ^ 2 * ‖fderiv ℝ (fun x'' ↦ phi1 (le_of_lt hl) mN ε (pi t) x'' u) x'‖ ≤ bound_x u)
    (hInt_f1 : ∀ α : Fin 3,
      Integrable (fun u : Space3 ↦ forceDensity1 hl K D mN ε Φ' (pi t) x u α) volume)
    (hInt_u_f1 : ∀ α : Fin 3,
      Integrable (fun u : Space3 ↦ u β * forceDensity1 hl K D mN ε Φ' (pi t) x u α) volume)
    (hInt_u_df1 : ∀ α : Fin 3, Integrable (fun u : Space3 ↦ u β * fderiv ℝ (fun u' ↦
      forceDensity1 hl K D mN ε Φ' (pi t) x u' α) u (EuclideanSpace.single α 1)) volume) :
    deriv (fun τ ↦ macroMass (le_of_lt hl) mN ε (pi τ) x *
        macroMeanVel (le_of_lt hl) mN ε (pi τ) x β) t +
      ∑ α : Fin 3, fderiv ℝ (fun x' ↦ macroMass (le_of_lt hl) mN ε (pi t) x' *
          macroMeanVel (le_of_lt hl) mN ε (pi t) x' α *
          macroMeanVel (le_of_lt hl) mN ε (pi t) x' β +
        kinStressTensor (le_of_lt hl) mN ε (pi t) x' α β) x (EuclideanSpace.single α (1 : ℝ)) =
      spatialForceDensity hl K D mN ε Φ' (pi t) x β := by
  have hev_t : (fun τ ↦ macroMass (le_of_lt hl) mN ε (pi τ) x *
      macroMeanVel (le_of_lt hl) mN ε (pi τ) x β) =ᶠ[𝓝 t]
      fun τ ↦ macroMomentum (le_of_lt hl) mN ε (pi τ) x β :=
    Eventually.mono (ball_mem_nhds t hrt) fun τ hτ ↦
      macroMass_mul_macroMeanVel (le_of_lt hl) mN ε (pi τ) (hρt τ hτ) β
  have hev_x (α : Fin 3) : (fun x' ↦ macroMass (le_of_lt hl) mN ε (pi t) x' *
      macroMeanVel (le_of_lt hl) mN ε (pi t) x' α *
      macroMeanVel (le_of_lt hl) mN ε (pi t) x' β +
      kinStressTensor (le_of_lt hl) mN ε (pi t) x' α β) =ᶠ[𝓝 x]
      fun x' ↦ ∫ u : Space3, (u α * u β) * phi1 (le_of_lt hl) mN ε (pi t) x' u :=
    Eventually.mono (ball_mem_nhds x hrx) fun x' hx' ↦ (reynolds_stress_decomp (le_of_lt hl) mN ε
      (pi t) (hρx x' hx') α β (hInt_phi1_x x' hx') (hInt_u_phi1_x x' hx' α)
      (hInt_u_phi1_x x' hx' β) (hInt_uu_phi1_x x' hx' α)).symm
  have hsum_eq : (∑ α : Fin 3, fderiv ℝ (fun x' ↦ macroMass (le_of_lt hl) mN ε (pi t) x' *
        macroMeanVel (le_of_lt hl) mN ε (pi t) x' α *
        macroMeanVel (le_of_lt hl) mN ε (pi t) x' β +
        kinStressTensor (le_of_lt hl) mN ε (pi t) x' α β) x (EuclideanSpace.single α 1)) =
      ∑ α : Fin 3, fderiv ℝ (fun x' ↦ ∫ u : Space3, (u α * u β) *
        phi1 (le_of_lt hl) mN ε (pi t) x' u) x (EuclideanSpace.single α 1) :=
    Finset.sum_congr rfl fun α _ ↦ congrArg (fun L : Space3 →L[ℝ] ℝ ↦
      L (EuclideanSpace.single α 1)) (hev_x α).fderiv_eq
  rw [hev_t.deriv_eq, hsum_eq]
  have h28 (u : Space3) := phi1_hierarchy_eq hl hmN hD hε hpi hr hI hsym x u (hInt_pi u)
    (hMeas_d u) (hb_int u) (hb u) (hInt_tail_x u) (hInt_tail_u u) (hInt_cross u) (hru u)
    (hdiff_succ u) (fun u' _ α ↦ hMeas_f u' α) (hInt_succ_w u) (hInt_succ_dw u)
    (hMeas_df u) (hb_f_int u) (hb_f u)
  have hbal := (weighted_phi1_balance_of_hierarchy (le_of_lt hl) hl K D mN ε Φ' pi t x
    (fun u ↦ u β) (EuclideanSpace.proj β).continuous h28 hrt hrx hMeas_phi1_t hInt_u_phi1_t
    hMeas_dphi1_t hdiff_phi1_t hb_t_int hb_t hMeas_phi1_x (hInt_uu_phi1_x x (mem_ball_self hrx))
    hMeas_dphi1_x hdiff_phi1_x hb_x_int (hb_x.mono fun u hu x' hx' ↦ by
      have h2 : |u β| ≤ ‖u‖ := by
        have hp := PiLp.norm_apply_le u β; rwa [Real.norm_eq_abs] at hp
      have hsq : ‖u‖ * ‖u β‖ ≤ ‖u‖ ^ 2 := by
        rw [sq, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans (hu x' hx'))
    hInt_u_df1).2.2
  have hdiff_f (u : Space3) (α : Fin 3) :
      DifferentiableAt ℝ (fun u' ↦ forceDensity1 hl K D mN ε Φ' (pi t) x u' α) u :=
    (hasFDerivAt_and_apply_forceDensity1 hl K D mN ε Φ' (pi t) x u α (hru u)
      (fun u' _ ↦ hMeas_f u' α) (hInt_succ_w u α) (hMeas_df u α)
      (Eventually.of_forall fun ξv u' hu' ↦ differentiableAt_u_phi2_of_piMarginal hl mN ε (pi t)
        x u' ξv.1 ξv.2 (hdiff_succ u u' hu' ξv)) (hb_f_int u) (hb_f u α)).1
  have hibp (α : Fin 3) : ∫ u : Space3, u β * fderiv ℝ (fun u' ↦
      forceDensity1 hl K D mN ε Φ' (pi t) x u' α) u (EuclideanSpace.single α 1) =
      - ∫ u : Space3, (if α = β then (1 : ℝ) else 0) *
        forceDensity1 hl K D mN ε Φ' (pi t) x u α := by
    let pβ : Space3 →L[ℝ] ℝ := EuclideanSpace.proj β
    have hfd (u : Space3) : fderiv ℝ pβ u (EuclideanSpace.single α 1) =
        if α = β then 1 else 0 := by
      rw [(pβ.hasFDerivAt (x := u)).fderiv]; simp [pβ, PiLp.single_apply, eq_comm]
    have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := pβ) (g := fun u' ↦ forceDensity1 hl K D mN ε Φ' (pi t) x u' α)
      (v := EuclideanSpace.single α 1)
      (by simp_rw [hfd]; by_cases hαβ : α = β <;> simp [hαβ, hInt_f1 β])
      (hInt_u_df1 α) (hInt_u_f1 α) (fun u _ ↦ pβ.differentiableAt) (fun u _ ↦ hdiff_f u α)
    change ∫ u : Space3, pβ u * fderiv ℝ _ u _ = _
    rw [hp]; congr 1; exact integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only; rw [hfd])
  simp only [macroMomentum_def] at hbal ⊢
  rw [hbal]; simp_rw [hibp, Finset.sum_neg_distrib, neg_neg]
  have hsingle (α : Fin 3) : (∫ u : Space3, (if α = β then (1 : ℝ) else 0) *
      forceDensity1 hl K D mN ε Φ' (pi t) x u α) =
      if α = β then spatialForceDensity hl K D mN ε Φ' (pi t) x β else 0 := by
    by_cases hαβ : α = β
    · subst hαβ; simp [spatialForceDensity_def]
    · simp [hαβ]
  simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Macroscopic kinetic-energy balance equation obtained from the velocity-squared moment of the
single-particle hierarchy. -/
theorem macroKineticEnergy_balance_eq {N : ℕ} (hl : 1 < N) {I : Set ℝ} {D K ε mN : ℝ}
    {Φ' : ℝ → ℝ} (hmN : mN = D * ε ^ 3) (hD : D ≠ 0) (hε : 0 < ε)
    {pi : ℝ → Phase3 N → ℝ} (hpi : IsLiouvilleEquationSolution I K ε Φ' pi)
    {t r : ℝ} (hr : 0 < r) (hI : ball t r ⊆ I) (hsym : IsSymmetricParticles (pi t)) (x : Space3)
    (hInt_pi : ∀ u, Integrable (fun rest : Phase3 (N - 1) ↦
      pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u Fin.elim0 Fin.elim0) rest)) volume)
    (hMeas_d : ∀ u, AEStronglyMeasurable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ (fun tp : ℝ ×
      Phase3 1 ↦ pi tp.1 (joinPhase (le_of_lt hl) tp.2 rest))
      (t, localToEulerian ε x u Fin.elim0 Fin.elim0)) volume)
    (bound : Space3 → Phase3 (N - 1) → ℝ) (hb_int : ∀ u, Integrable (bound u) volume)
    (hb : ∀ u, ∀ᵐ rest ∂volume, ∀ tp ∈ ball (t, localToEulerian ε x u Fin.elim0 Fin.elim0) r,
      ‖fderiv ℝ (fun tp' : ℝ × Phase3 1 ↦
        pi tp'.1 (joinPhase (le_of_lt hl) tp'.2 rest)) tp‖ ≤ bound u rest)
    (hInt_tail_x : ∀ u, ∀ k : Fin (N - 1), Integrable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ
      (fun r' ↦ pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u Fin.elim0 Fin.elim0)
        (r', rest.2))) rest.1 (Pi.single k (rest.2 k))) volume)
    (hInt_tail_u : ∀ u, ∀ k : Fin (N - 1), Integrable (fun rest : Phase3 (N - 1) ↦ fderiv ℝ
      (fun w ↦ pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u Fin.elim0 Fin.elim0)
        (rest.1, w))) rest.2 (Pi.single k (pairForce K ε Φ' (joinPhase (le_of_lt hl)
        (localToEulerian ε x u Fin.elim0 Fin.elim0) rest).1 ⟨1 + k.1, by omega⟩))) volume)
    (hInt_cross : ∀ u, ∀ α : Fin 3, Integrable (fun rest : Phase3 (N - 1) ↦ (K / ε) *
      (Φ' (‖x - rest.1 ⟨0, by omega⟩‖ / ε) / ‖x - rest.1 ⟨0, by omega⟩‖) *
      (rest.1 ⟨0, by omega⟩ α - x α) * fderiv ℝ (fun vel ↦ pi t (joinPhase (le_of_lt hl)
        ((localToEulerian ε x u Fin.elim0 Fin.elim0).1, vel) rest))
      (localToEulerian ε x u Fin.elim0 Fin.elim0).2 (Pi.single 0 (EuclideanSpace.single α 1)))
      volume)
    (ru : Space3 → ℝ) (hru : ∀ u, 0 < ru u)
    (hdiff_succ : ∀ u, ∀ u' ∈ ball u (ru u), ∀ ηw : Space3 × Space3,
      DifferentiableAt ℝ (piMarginal hl (pi t)) (localToEulerian ε x u' ![ηw.1] ![ηw.2]))
    (hMeas_f : ∀ u' : Space3, ∀ α : Fin 3, AEStronglyMeasurable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * phi2 hl mN ε (pi t) x u' ξv.1 ξv.2) volume)
    (hInt_succ_w : ∀ u, ∀ α : Fin 3, Integrable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * phi2 hl mN ε (pi t) x u ξv.1 ξv.2) volume)
    (hInt_succ_dw : ∀ u, ∀ α : Fin 3, Integrable (fun ξv : Space3 × Space3 ↦
      Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * fderiv ℝ (fun w' ↦ phi2 hl mN ε (pi t) x u ξv.1 w') ξv.2
        (EuclideanSpace.single α 1)) volume)
    (hMeas_df : ∀ u, ∀ α : Fin 3, AEStronglyMeasurable (fun ξv : Space3 × Space3 ↦
      (Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖)) • fderiv ℝ (fun u' ↦ phi2 hl mN ε (pi t) x u' ξv.1 ξv.2) u)
      volume)
    (bound_f : Space3 → Space3 × Space3 → ℝ) (hb_f_int : ∀ u, Integrable (bound_f u) volume)
    (hb_f : ∀ u, ∀ α : Fin 3, ∀ᵐ ξv : Space3 × Space3 ∂volume, ∀ u' ∈ ball u (ru u),
      ‖(Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖)) •
        fderiv ℝ (fun u'' ↦ phi2 hl mN ε (pi t) x u'' ξv.1 ξv.2) u'‖ ≤ bound_f u ξv)
    {rt rx : ℝ} (hrt : 0 < rt) (hrx : 0 < rx)
    (hMeas_phi1_t : ∀ τ ∈ ball t rt,
      AEStronglyMeasurable (fun u : Space3 ↦ phi1 (le_of_lt hl) mN ε (pi τ) x u) volume)
    (hInt_u2_phi1_t :
      Integrable (fun u : Space3 ↦ ‖u‖ ^ 2 * phi1 (le_of_lt hl) mN ε (pi t) x u) volume)
    (hMeas_dphi1_t : AEStronglyMeasurable
      (fun u : Space3 ↦ deriv (fun τ ↦ phi1 (le_of_lt hl) mN ε (pi τ) x u) t) volume)
    (hdiff_phi1_t : ∀ᵐ u : Space3 ∂volume, ∀ τ ∈ ball t rt,
      DifferentiableAt ℝ (fun τ' ↦ phi1 (le_of_lt hl) mN ε (pi τ') x u) τ)
    {bound_t : Space3 → ℝ} (hb_t_int : Integrable bound_t volume)
    (hb_t : ∀ᵐ u : Space3 ∂volume, ∀ τ ∈ ball t rt,
      ‖‖u‖ ^ 2 * deriv (fun τ' ↦ phi1 (le_of_lt hl) mN ε (pi τ') x u) τ‖ ≤ bound_t u)
    (hMeas_phi1_x : ∀ x' ∈ ball x rx,
      AEStronglyMeasurable (fun u : Space3 ↦ phi1 (le_of_lt hl) mN ε (pi t) x' u) volume)
    (hInt_uu2_phi1_x : ∀ α : Fin 3,
      Integrable (fun u : Space3 ↦ (u α * ‖u‖ ^ 2) * phi1 (le_of_lt hl) mN ε (pi t) x u) volume)
    (hMeas_dphi1_x : AEStronglyMeasurable
      (fun u : Space3 ↦ fderiv ℝ (fun x' ↦ phi1 (le_of_lt hl) mN ε (pi t) x' u) x) volume)
    (hdiff_phi1_x : ∀ᵐ u : Space3 ∂volume, ∀ x' ∈ ball x rx,
      DifferentiableAt ℝ (fun x'' ↦ phi1 (le_of_lt hl) mN ε (pi t) x'' u) x')
    {bound_x : Space3 → ℝ} (hb_x_int : Integrable bound_x volume)
    (hb_x : ∀ᵐ u : Space3 ∂volume, ∀ x' ∈ ball x rx,
      ‖u‖ ^ 3 * ‖fderiv ℝ (fun x'' ↦ phi1 (le_of_lt hl) mN ε (pi t) x'' u) x'‖ ≤ bound_x u)
    (hInt_u_f1 : ∀ α : Fin 3,
      Integrable (fun u : Space3 ↦ u α * forceDensity1 hl K D mN ε Φ' (pi t) x u α) volume)
    (hInt_u2_f1 : ∀ α : Fin 3,
      Integrable (fun u : Space3 ↦ ‖u‖ ^ 2 * forceDensity1 hl K D mN ε Φ' (pi t) x u α) volume)
    (hInt_u2_df1 : ∀ α : Fin 3, Integrable (fun u : Space3 ↦ ‖u‖ ^ 2 * fderiv ℝ (fun u' ↦
      forceDensity1 hl K D mN ε Φ' (pi t) x u' α) u (EuclideanSpace.single α 1)) volume)
    (hInt_work_k_α : ∀ α : Fin 3, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * uξv.1 α *
        phi2 hl mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2) volume) :
    deriv (fun τ ↦ macroKineticEnergy (le_of_lt hl) mN ε (pi τ) x) t +
        ∑ α : Fin 3, fderiv ℝ (fun x' ↦ (1 / 2 : ℝ) *
          ∫ u : Space3, u α * ‖u‖ ^ 2 * phi1 (le_of_lt hl) mN ε (pi t) x' u) x
          (EuclideanSpace.single α (1 : ℝ)) =
      (K / (D * ε)) * ∫ u : Space3, ∫ ξv : Space3 × Space3, ∑ α : Fin 3,
        Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * u α * phi2 hl mN ε (pi t) x u ξv.1 ξv.2 := by
  have h28 (u : Space3) := phi1_hierarchy_eq hl hmN hD hε hpi hr hI hsym x u (hInt_pi u)
    (hMeas_d u) (hb_int u) (hb u) (hInt_tail_x u) (hInt_tail_u u) (hInt_cross u) (hru u)
    (hdiff_succ u) (fun u' _ α ↦ hMeas_f u' α) (hInt_succ_w u) (hInt_succ_dw u)
    (hMeas_df u) (hb_f_int u) (hb_f u)
  have hdiff_f (u : Space3) (α : Fin 3) :
      DifferentiableAt ℝ (fun u' ↦ forceDensity1 hl K D mN ε Φ' (pi t) x u' α) u :=
    (hasFDerivAt_and_apply_forceDensity1 hl K D mN ε Φ' (pi t) x u α (hru u)
      (fun u' _ ↦ hMeas_f u' α) (hInt_succ_w u α) (hMeas_df u α)
      (Eventually.of_forall fun ξv u' hu' ↦ differentiableAt_u_phi2_of_piMarginal hl mN ε (pi t)
        x u' ξv.1 ξv.2 (hdiff_succ u u' hu' ξv)) (hb_f_int u) (hb_f u α)).1
  have hbal := weighted_phi1_balance_of_hierarchy (le_of_lt hl) hl K D mN ε Φ' pi t x
    (fun u ↦ ‖u‖ ^ 2) (continuous_norm.pow 2) h28 hrt hrx hMeas_phi1_t hInt_u2_phi1_t
    hMeas_dphi1_t hdiff_phi1_t hb_t_int hb_t hMeas_phi1_x hInt_uu2_phi1_x hMeas_dphi1_x
    hdiff_phi1_x hb_x_int (hb_x.mono fun u hu x' hx' ↦ by
      rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← pow_succ']
      exact hu x' hx') hInt_u2_df1
  have hd_k : HasDerivAt (fun τ ↦ macroKineticEnergy (le_of_lt hl) mN ε (pi τ) x) ((1 / 2 : ℝ) *
      ∫ u : Space3, ‖u‖ ^ 2 * deriv (fun τ ↦ phi1 (le_of_lt hl) mN ε (pi τ) x u) t) t := by
    simp_rw [macroKineticEnergy_def]; exact hbal.1.const_mul (1 / 2 : ℝ)
  have hdx_eq (α : Fin 3) : fderiv ℝ (fun x' ↦ (1 / 2 : ℝ) *
        ∫ u : Space3, u α * ‖u‖ ^ 2 * phi1 (le_of_lt hl) mN ε (pi t) x' u) x
        (EuclideanSpace.single α 1) =
      (1 / 2 : ℝ) * fderiv ℝ (fun x' ↦ ∫ u : Space3, (u α * ‖u‖ ^ 2) *
        phi1 (le_of_lt hl) mN ε (pi t) x' u) x (EuclideanSpace.single α 1) := by
    rw [((hbal.2.1 α).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv]; simp [smul_eq_mul]
  have hibp (α : Fin 3) : (1 / 2 : ℝ) * ∫ u : Space3, ‖u‖ ^ 2 * fderiv ℝ (fun u' ↦
      forceDensity1 hl K D mN ε Φ' (pi t) x u' α) u (EuclideanSpace.single α 1) =
      - ∫ u : Space3, u α * forceDensity1 hl K D mN ε Φ' (pi t) x u α := by
    have hfd (u : Space3) : fderiv ℝ (fun v : Space3 ↦ ‖v‖ ^ 2) u (EuclideanSpace.single α 1) =
        2 * u α := by
      rw [(hasStrictFDerivAt_norm_sq u).hasFDerivAt.fderiv]
      simp [two_smul, EuclideanSpace.inner_single_right]; ring
    have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun u : Space3 ↦ ‖u‖ ^ 2) (g := fun u' ↦ forceDensity1 hl K D mN ε Φ' (pi t) x u' α)
      (v := EuclideanSpace.single α 1) (by
        simp_rw [hfd]
        exact ((hInt_u_f1 α).const_mul 2).congr (Eventually.of_forall fun u ↦ by ring))
      (hInt_u2_df1 α) (hInt_u2_f1 α)
      (fun u _ ↦ (hasStrictFDerivAt_norm_sq u).differentiableAt) (fun u _ ↦ hdiff_f u α)
    rw [hp]
    have heq : (∫ u : Space3, fderiv ℝ (fun v : Space3 ↦ ‖v‖ ^ 2) u (EuclideanSpace.single α 1) *
        forceDensity1 hl K D mN ε Φ' (pi t) x u α) =
        2 * ∫ u : Space3, u α * forceDensity1 hl K D mN ε Φ' (pi t) x u α := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only; rw [hfd]; ring)
    rw [heq]; ring
  have hprod_α (α : Fin 3) : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * uξv.1 α *
        phi2 hl mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hInt_work_k_α α
  have hprod_eq (α : Fin 3) : (∫ u : Space3, u α * ((K / (D * ε)) * ∫ ξv : Space3 × Space3,
        Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * phi2 hl mN ε (pi t) x u ξv.1 ξv.2)) =
      (K / (D * ε)) * ∫ u : Space3, ∫ ξv : Space3 × Space3,
        Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * u α * phi2 hl mN ε (pi t) x u ξv.1 ξv.2 := by
    have hmul : (fun u : Space3 ↦ u α * ((K / (D * ε)) * ∫ ξv : Space3 × Space3,
        Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * phi2 hl mN ε (pi t) x u ξv.1 ξv.2)) =ᵐ[volume]
        fun u ↦ (K / (D * ε)) * ∫ ξv : Space3 × Space3,
          Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * u α * phi2 hl mN ε (pi t) x u ξv.1 ξv.2 := by
      filter_upwards [(hprod_α α).prod_right_ae] with u _
      rw [mul_left_comm, ← integral_const_mul]; congr 1
      exact integral_congr_ae (Eventually.of_forall fun ξv ↦ by ring)
    rw [integral_congr_ae hmul, integral_const_mul]
  rw [hd_k.deriv, ← hbal.1.deriv]; simp_rw [hdx_eq, ← Finset.mul_sum, ← mul_add, hbal.2.2,
    mul_neg, Finset.mul_sum, hibp, Finset.sum_neg_distrib, neg_neg, forceDensity1_def,
    hprod_eq, ← Finset.mul_sum]
  congr 1; simp_rw [← integral_prod _ (hprod_α _), ← integral_finsetSum _ (fun α _ ↦ hprod_α α)]
  exact integral_prod _ (integrable_finsetSum Finset.univ fun α _ ↦ hprod_α α)

/-! ### 3. Exchange Symmetry `(2.12)`–`(2.15)` and Errata Counterexamples -/

private def negPairMeas : Space3 × Space3 ≃ᵐ Space3 × Space3 where
  toFun p := -p
  invFun p := -p
  left_inv := neg_neg
  right_inv := neg_neg
  measurable_toFun := measurable_neg
  measurable_invFun := measurable_neg

private lemma mp_negPairMeas : MeasurePreserving negPairMeas volume volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg (volume : Measure Space3)).prod
    (Measure.measurePreserving_neg (volume : Measure Space3))

private def tripleNegMeas : Space3 × (Space3 × Space3) ≃ᵐ Space3 × (Space3 × Space3) :=
  (MeasurableEquiv.refl Space3).prodCongr negPairMeas

private lemma mp_tripleNegMeas : MeasurePreserving tripleNegMeas volume volume := by
  rw [Measure.volume_eq_prod]; exact (MeasurePreserving.id _).prod mp_negPairMeas

private def tripleAddSndMeas : Space3 × (Space3 × Space3) ≃ᵐ Space3 × (Space3 × Space3) where
  toFun p := (p.1 + p.2.2, p.2)
  invFun p := (p.1 - p.2.2, p.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  measurable_toFun := (measurable_fst.add measurable_snd.snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub measurable_snd.snd).prodMk measurable_snd

private lemma mp_tripleAddSndMeas : MeasurePreserving tripleAddSndMeas volume volume := by
  refine ⟨tripleAddSndMeas.measurable, ?_⟩
  rw [Measure.volume_eq_prod]; refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply tripleAddSndMeas.measurable hs,
    Measure.prod_apply_symm (tripleAddSndMeas.measurable hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun ξv ↦ ?_
  have hpre : (fun x : Space3 ↦ (x, ξv)) ⁻¹' (tripleAddSndMeas ⁻¹' s) =
      (fun x : Space3 ↦ x + ξv.2) ⁻¹' ((fun x : Space3 ↦ (x, ξv)) ⁻¹' s) := rfl
  rw [hpre, measure_preimage_add_right]

private def tripleShearMeas : Space3 × (Space3 × Space3) ≃ᵐ Space3 × (Space3 × Space3) :=
  tripleAddSndMeas.trans tripleNegMeas

private lemma mp_tripleShearMeas : MeasurePreserving tripleShearMeas volume volume :=
  mp_tripleNegMeas.comp mp_tripleAddSndMeas

/-- Particle-exchange symmetry of `phi2`:
`phi2 x u ξ₁ v₁ = phi2 (x + ε • ξ₁) (u + v₁) (-ξ₁) (-v₁)` `(2.12)`. -/
theorem phi2_exchange_symmetry {N : ℕ} (hl₂ : 2 ≤ N) (mN ε : ℝ) {pi_t : Phase3 N → ℝ}
    (hsym : IsSymmetricParticles pi_t) (x u ξ₁ v₁ : Space3) :
    phi2 hl₂ mN ε pi_t x u ξ₁ v₁ =
      phi2 hl₂ mN ε pi_t (x + ε • ξ₁) (u + v₁) (-ξ₁) (-v₁) := by
  simp only [phi2_def, phiMarginal_def]
  have hp := isSymmetricParticles_pMarginal hl₂ mN hsym (Equiv.swap 0 1)
    (localToEulerian ε x u ![ξ₁] ![v₁])
  rw [← hp]; congr 1; refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i
    · dsimp; rw [Equiv.swap_apply_left, show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
        localToEulerian_def, localToEulerian_def]; rfl
    · dsimp; rw [Equiv.swap_apply_right, show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
        localToEulerian_def, localToEulerian_def]
      change x = x + ε • ξ₁ + ε • (-ξ₁); simp [smul_neg]
  · fin_cases i
    · dsimp; rw [Equiv.swap_apply_left, show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
        localToEulerian_def, localToEulerian_def]; rfl
    · dsimp; rw [Equiv.swap_apply_right, show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
        localToEulerian_def, localToEulerian_def]
      change u = u + v₁ + (-v₁); simp

/-- Negated-offset form of `(2.12)`: `phi2 x u (-ξ₁) (-v₁) = phi2 (x - ε • ξ₁) (u - v₁) ξ₁ v₁`. -/
theorem phi2_exchange_symmetry_neg {N : ℕ} (hl₂ : 2 ≤ N) (mN ε : ℝ) {pi_t : Phase3 N → ℝ}
    (hsym : IsSymmetricParticles pi_t) (x u ξ₁ v₁ : Space3) :
    phi2 hl₂ mN ε pi_t x u (-ξ₁) (-v₁) =
      phi2 hl₂ mN ε pi_t (x - ε • ξ₁) (u - v₁) ξ₁ v₁ := by
  simpa [sub_eq_add_neg, smul_neg] using phi2_exchange_symmetry hl₂ mN ε hsym x u (-ξ₁) (-v₁)

/-- Weighted exchange symmetry `(2.13)` (repaired RHS prefactor `u' = u + v₁` vs printed `u`). -/
theorem phi2_weighted_exchange_symmetry {N : ℕ} (hl₂ : 2 ≤ N) (mN ε : ℝ) {pi_t : Phase3 N → ℝ}
    (hsym : IsSymmetricParticles pi_t) (x u ξ₁ v₁ : Space3) (β : Fin 3) :
    (u β + (1 / 2 : ℝ) * v₁ β) * phi2 hl₂ mN ε pi_t x u ξ₁ v₁ =
      ((u + v₁) β + (1 / 2 : ℝ) * (-v₁) β) *
        phi2 hl₂ mN ε pi_t (x - ε • (-ξ₁)) (u + v₁) (-ξ₁) (-v₁) := by
  rw [show (u + v₁) β + (1 / 2 : ℝ) * (-v₁) β = u β + (1 / 2 : ℝ) * v₁ β by simp; ring,
    show x - ε • (-ξ₁) = x + ε • ξ₁ by simp, ← phi2_exchange_symmetry hl₂ mN ε hsym]

/-- Averaged symmetric representation `(2.14)` of `phi2`. -/
theorem phi2_symmetrized_eq {N : ℕ} (hl₂ : 2 ≤ N) (mN ε : ℝ) {pi_t : Phase3 N → ℝ}
    (hsym : IsSymmetricParticles pi_t) (x u ξ₁ v₁ : Space3) :
    phi2 hl₂ mN ε pi_t x u ξ₁ v₁ =
      (1 / 2 : ℝ) * phi2 hl₂ mN ε pi_t x u ξ₁ v₁ +
        (1 / 2 : ℝ) * phi2 hl₂ mN ε pi_t (x - ε • (-ξ₁)) (u + v₁) (-ξ₁) (-v₁) := by
  rw [show x - ε • (-ξ₁) = x + ε • ξ₁ by simp, ← phi2_exchange_symmetry hl₂ mN ε hsym]; ring

/-- Difference-quotient representation `(2.15)` of `spatialForceDensity` using `u' = u - v₁`. -/
theorem spatialForceDensity_diffQuotient_eq {N : ℕ} (hl₂ : 2 ≤ N) (K D mN ε : ℝ)
    (Φ' : ℝ → ℝ) {pi_t : Phase3 N → ℝ} (hsym : IsSymmetricParticles pi_t)
    (x : Space3) (β : Fin 3)
    (hInt : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ' ‖uξv.2.1‖ * (uξv.2.1 β / ‖uξv.2.1‖) *
        phi2 hl₂ mN ε pi_t x uξv.1 uξv.2.1 uξv.2.2) volume) :
    spatialForceDensity hl₂ K D mN ε Φ' pi_t x β =
      (K / (2 * D)) * ∫ u : Space3, ∫ ξv : Space3 × Space3,
        Φ' ‖ξv.1‖ * (ξv.1 β / ‖ξv.1‖) *
          ((phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2 -
            phi2 hl₂ mN ε pi_t (x - ε • ξv.1) (u - ξv.2) ξv.1 ξv.2) / ε) := by
  by_cases hε : ε = 0
  · subst hε; simp [spatialForceDensity_eq_integral]
  · by_cases hD : D = 0
    · subst hD; simp [spatialForceDensity_eq_integral]
    · rw [spatialForceDensity_eq_integral]
      let g (u : Space3) (ξv : Space3 × Space3) : ℝ :=
        Φ' ‖ξv.1‖ * (ξv.1 β / ‖ξv.1‖) * phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2
      have hInt_p : Integrable (fun p : Space3 × (Space3 × Space3) ↦ g p.1 p.2)
          (volume.prod volume) := by simpa only [Measure.volume_eq_prod] using hInt
      have hInt_neg : Integrable (fun p : Space3 × (Space3 × Space3) ↦ g p.1 (-p.2)) volume :=
        (mp_tripleNegMeas.integrable_comp_emb tripleNegMeas.measurableEmbedding).mpr hInt
      have hInt_neg_p : Integrable (fun p : Space3 × (Space3 × Space3) ↦ g p.1 (-p.2))
          (volume.prod volume) := by simpa only [Measure.volume_eq_prod] using hInt_neg
      have hint_neg_eq : (∫ p : Space3 × (Space3 × Space3), g p.1 (-p.2)) =
          ∫ p : Space3 × (Space3 × Space3), g p.1 p.2 :=
        mp_tripleNegMeas.integral_comp' (fun p ↦ g p.1 p.2)
      have hadd : (2 : ℝ) * (∫ u : Space3, ∫ ξv : Space3 × Space3, g u ξv) =
          ∫ u : Space3, ∫ ξv : Space3 × Space3, (g u ξv + g u (-ξv)) := by
        rw [← integral_prod _ hInt_p, ← Measure.volume_eq_prod, two_mul]
        conv_lhs => rhs; rw [← hint_neg_eq]
        rw [← integral_add hInt hInt_neg, Measure.volume_eq_prod]
        change (∫ p : Space3 × (Space3 × Space3), g p.1 p.2 + g p.1 (-p.2) ∂(volume.prod volume)) =
          _
        exact integral_prod (fun p : Space3 × (Space3 × Space3) ↦ g p.1 p.2 + g p.1 (-p.2))
          (hInt_p.add hInt_neg_p)
      have hcongr : (∫ u : Space3, ∫ ξv : Space3 × Space3, (g u ξv + g u (-ξv))) =
          ∫ u : Space3, ∫ ξv : Space3 × Space3, Φ' ‖ξv.1‖ * (ξv.1 β / ‖ξv.1‖) *
            (phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2 -
              phi2 hl₂ mN ε pi_t (x - ε • ξv.1) (u - ξv.2) ξv.1 ξv.2) := by
        refine integral_congr_ae (Eventually.of_forall fun u ↦
          integral_congr_ae (Eventually.of_forall fun ξv ↦ ?_))
        dsimp [g]; rw [phi2_exchange_symmetry_neg hl₂ mN ε hsym x u ξv.1 ξv.2]
        simp only [norm_neg, neg_div]; ring
      have hdiv_pull : (∫ u : Space3, ∫ ξv : Space3 × Space3, Φ' ‖ξv.1‖ * (ξv.1 β / ‖ξv.1‖) *
            ((phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2 -
              phi2 hl₂ mN ε pi_t (x - ε • ξv.1) (u - ξv.2) ξv.1 ξv.2) / ε)) =
          ε⁻¹ * ∫ u : Space3, ∫ ξv : Space3 × Space3, Φ' ‖ξv.1‖ * (ξv.1 β / ‖ξv.1‖) *
            (phi2 hl₂ mN ε pi_t x u ξv.1 ξv.2 -
              phi2 hl₂ mN ε pi_t (x - ε • ξv.1) (u - ξv.2) ξv.1 ξv.2) := by
        simp_rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun u ↦
          integral_congr_ae (Eventually.of_forall fun ξv ↦ by ring))
      change (K / (D * ε)) * (∫ u : Space3, ∫ ξv : Space3 × Space3, g u ξv) = _
      rw [hdiv_pull, ← hcongr, ← hadd]; field_simp [hε, hD]

end

end Papers.arxiv_2608_10612

