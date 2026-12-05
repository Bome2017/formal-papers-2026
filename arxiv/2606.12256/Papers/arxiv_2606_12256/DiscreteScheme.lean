module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. F. P. ten Eikelder, A. Brunk, "Symmetric
   structure-preserving discretization of N-phase incompressible fluid mixtures with arbitrary
   density ratios", arXiv:2606.12256, https://arxiv.org/abs/2606.12256. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12256.AlgebraicStructure
public import Papers.arxiv_2606_12256.DiscreteSpaces
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fully-Discrete Structure-Preserving Scheme for the N-Phase NSCH Mixture Model

This module formalizes the fully-discrete finite element scheme, its conservation, energy
dissipation, and saturation-preservation theorems, and the conforming `P₁/P₂` finite element space
instantiation under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Discrete operators, regularized energies, and dissipations: `discreteSkewConv`,
  `sobolevJacobianMatrix`, `discreteViscousPairing`, `regKineticIntegral`, `gravIntegral`,
  `discreteHelmholtzIntegral`, `regTotalEnergy`, `discreteDissipation`,
  `numericalKineticDissipation`, `numericalCapillaryDissipation`.
* Fully-discrete variational problem: `gravPotentialW1p`, `DiscreteMomentumEq`,
  `DiscretePhaseEq`, `DiscreteChemEq`, `DiscreteDivEq`, `SolvesDiscreteScheme`.
* Structure-preserving theorems: `thm_phase_volume_conservation`, `thm_phase_mass_conservation`,
  `thm_total_volume_conservation`, `thm_total_mass_conservation`, `thm_discrete_energy_identity`,
  `thm_discrete_energy_dissipation`, `thm_saturation_preservation`, `thm_discreten_stable`, and
  `thm_discreten_stable_lagrangeP1P2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2606_12256

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "H1(" Ω ")" => TauCeti.W1p MeasureTheory.volume Ω 2
local notation "H1V(" Ω ")" => PDE.SobolevH1Vec Ω
local notation "μ[" Ω "]" => volume.restrict (Ω : Set _)

/-! ### Section 1: Discrete Operators, Regularized Energy, and Dissipation -/

section DiscreteOperators

variable {d N : ℕ}

/-- Discrete skew-symmetric convective form `(1/2) ⟨(u* · ∇) v, w⟩ - (1/2) ⟨(u* · ∇) w, v⟩`. -/
@[expose] def discreteSkewConv (Ω : Opens E(d)) (uStar : E(d) → E(d)) (v w : H1V(Ω)) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in (Ω : Set E(d)), ∑ i : Fin d, ∑ j : Fin d,
    uStar x j * PDE.w1pPartialDerivL j (v i) x * W1p.value (w i) x) -
  (1 / 2 : ℝ) * (∫ x in (Ω : Set E(d)), ∑ i : Fin d, ∑ j : Fin d,
    uStar x j * PDE.w1pPartialDerivL j (w i) x * W1p.value (v i) x)

theorem discreteSkewConv_def (Ω : Opens E(d)) (uStar : E(d) → E(d)) :
    discreteSkewConv Ω uStar = fun v w ↦
      (1 / 2 : ℝ) * (∫ x in (Ω : Set E(d)), ∑ i : Fin d, ∑ j : Fin d,
        uStar x j * PDE.w1pPartialDerivL j (v i) x * W1p.value (w i) x) -
      (1 / 2 : ℝ) * (∫ x in (Ω : Set E(d)), ∑ i : Fin d, ∑ j : Fin d,
        uStar x j * PDE.w1pPartialDerivL j (w i) x * W1p.value (v i) x) := rfl

@[simp] theorem discreteSkewConv_apply (Ω : Opens E(d)) (uStar : E(d) → E(d)) (v w : H1V(Ω)) :
    discreteSkewConv Ω uStar v w = (1 / 2 : ℝ) * (∫ x in (Ω : Set E(d)), ∑ i : Fin d, ∑ j : Fin d,
      uStar x j * PDE.w1pPartialDerivL j (v i) x * W1p.value (w i) x) - (1 / 2 : ℝ) *
      (∫ x in (Ω : Set E(d)), ∑ i : Fin d, ∑ j : Fin d,
        uStar x j * PDE.w1pPartialDerivL j (w i) x * W1p.value (v i) x) := rfl

theorem discreteSkewConv_self (Ω : Opens E(d)) (uStar : E(d) → E(d)) (v : H1V(Ω)) :
    discreteSkewConv Ω uStar v v = 0 := by rw [discreteSkewConv_apply, sub_self]

theorem discreteSkewConv_skew (Ω : Opens E(d)) (uStar : E(d) → E(d)) (v w : H1V(Ω)) :
    discreteSkewConv Ω uStar v w = -discreteSkewConv Ω uStar w v := by
  rw [discreteSkewConv_apply, discreteSkewConv_apply, neg_sub]

/-- Pointwise weak Jacobian matrix `(∇v)_{ij}(x) = ∂_j v_i(x)` of an `H¹` vector field `v`. -/
@[expose] def sobolevJacobianMatrix {Ω : Opens E(d)} (v : H1V(Ω)) (x : E(d)) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ PDE.w1pPartialDerivL j (v i) x

theorem sobolevJacobianMatrix_def {Ω : Opens E(d)} (v : H1V(Ω)) :
    sobolevJacobianMatrix v = fun x ↦ Matrix.of fun i j ↦ PDE.w1pPartialDerivL j (v i) x := rfl

@[simp] theorem sobolevJacobianMatrix_apply {Ω : Opens E(d)} (v : H1V(Ω)) (x : E(d))
    (i j : Fin d) : sobolevJacobianMatrix v x i j = PDE.w1pPartialDerivL j (v i) x := rfl

/-- The trace of the weak Jacobian matrix agrees a.e. on `Ω` with `PDE.sobolevDivL v`. -/
theorem trace_sobolevJacobianMatrix_ae {Ω : Opens E(d)} (v : H1V(Ω)) :
    (fun x ↦ Matrix.trace (sobolevJacobianMatrix v x)) =ᵐ[μ[Ω]] PDE.sobolevDivL v := by
  have hsum : (PDE.sobolevDivL v : E(d) → ℝ) =ᵐ[μ[Ω]]
      fun x ↦ ∑ i : Fin d, PDE.w1pPartialDerivL i (v i) x := by
    rw [PDE.sobolevDivL_apply]
    exact Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ PDE.w1pPartialDerivL i (v i)
  filter_upwards [hsum] with x hx; rw [hx, Matrix.trace]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Discrete viscous stress pairing `⟨S(φ†, ∇v), ∇w⟩_Ω`. -/
@[expose] def discreteViscousPairing (Ω : Opens E(d)) (νh : E(d) → ℝ) (barLam : ℝ)
    (v w : H1V(Ω)) : ℝ := ∫ x in (Ω : Set E(d)), frobeniusInner
  (viscousStress (νh x) barLam (sobolevJacobianMatrix v x)) (sobolevJacobianMatrix w x)

theorem discreteViscousPairing_def (Ω : Opens E(d)) (νh : E(d) → ℝ) (barLam : ℝ) :
    discreteViscousPairing Ω νh barLam = fun v w ↦ ∫ x in (Ω : Set E(d)), frobeniusInner
      (viscousStress (νh x) barLam (sobolevJacobianMatrix v x)) (sobolevJacobianMatrix w x) := rfl

@[simp] theorem discreteViscousPairing_apply (Ω : Opens E(d)) (νh : E(d) → ℝ) (barLam : ℝ)
    (v w : H1V(Ω)) : discreteViscousPairing Ω νh barLam v w = ∫ x in (Ω : Set E(d)),
      frobeniusInner (viscousStress (νh x) barLam (sobolevJacobianMatrix v x))
        (sobolevJacobianMatrix w x) := rfl

/-- Viscous dissipation pairing is nonnegative for `d > 0`, `νh ≥ 0` on `Ω`, `barLam ≥ -2 / d`. -/
theorem discreteViscousPairing_nonneg (hd : 0 < d) (Ω : Opens E(d)) {νh : E(d) → ℝ}
    (hν : ∀ x ∈ (Ω : Set E(d)), 0 ≤ νh x) {barLam : ℝ} (hlam : -(2 / (d : ℝ)) ≤ barLam)
    (v : H1V(Ω)) : 0 ≤ discreteViscousPairing Ω νh barLam v v :=
  setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦
    frobeniusInner_viscousStress_nonneg hd (hν x hx) hlam (sobolevJacobianMatrix v x)

/-- Regularized kinetic energy integral `∫_Ω (1/2) \tilde ρ(φ) |v|²`. -/
@[expose] def regKineticIntegral (Ω : Opens E(d)) (ρ : Fin N → ℝ) (δ : ℝ)
    (φ : Fin N → E(d) → ℝ) (v : H1V(Ω)) : ℝ := ∫ x in (Ω : Set E(d)),
  (1 / 2 : ℝ) * regTotalDensity ρ δ (fun α ↦ φ α x) * ∑ i : Fin d, (W1p.value (v i) x) ^ 2

theorem regKineticIntegral_def (Ω : Opens E(d)) (ρ : Fin N → ℝ) (δ : ℝ) :
    regKineticIntegral Ω ρ δ = fun φ v ↦ ∫ x in (Ω : Set E(d)), (1 / 2 : ℝ) *
      regTotalDensity ρ δ (fun α ↦ φ α x) * ∑ i : Fin d, (W1p.value (v i) x) ^ 2 := rfl

@[simp] theorem regKineticIntegral_apply (Ω : Opens E(d)) (ρ : Fin N → ℝ) (δ : ℝ)
    (φ : Fin N → E(d) → ℝ) (v : H1V(Ω)) : regKineticIntegral Ω ρ δ φ v = ∫ x in (Ω : Set E(d)),
      (1 / 2 : ℝ) * regTotalDensity ρ δ (fun α ↦ φ α x) *
        ∑ i : Fin d, (W1p.value (v i) x) ^ 2 := rfl

/-- Gravitational potential energy integral `∫_Ω ρ(φ) g ⟪jVec, x⟫`. -/
@[expose] def gravIntegral (Ω : Opens E(d)) (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : E(d))
    (φ : Fin N → H1(Ω)) : ℝ :=
  ∫ x in (Ω : Set E(d)), totalDensity ρ (fun α ↦ W1p.value (φ α) x) * gGrav * ⟪jVec, x⟫_ℝ

theorem gravIntegral_def (Ω : Opens E(d)) (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : E(d)) :
    gravIntegral Ω ρ gGrav jVec = fun φ ↦ ∫ x in (Ω : Set E(d)),
      totalDensity ρ (fun α ↦ W1p.value (φ α) x) * gGrav * ⟪jVec, x⟫_ℝ := rfl

@[simp] theorem gravIntegral_apply (Ω : Opens E(d)) (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : E(d))
    (φ : Fin N → H1(Ω)) : gravIntegral Ω ρ gGrav jVec φ = ∫ x in (Ω : Set E(d)),
      totalDensity ρ (fun α ↦ W1p.value (φ α) x) * gGrav * ⟪jVec, x⟫_ℝ := rfl

/-- Helmholtz free-energy integral `∫_Ω (ψ₀(φ) + gradientEnergy ε₀ κ (∇φ))`. -/
@[expose] def discreteHelmholtzIntegral (Ω : Opens E(d)) (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ)
    (κ : Fin N → Fin N → ℝ) (φCont : Fin N → E(d) → ℝ) (φ : Fin N → H1(Ω)) : ℝ :=
  (∫ x in (Ω : Set E(d)), ψ₀ (fun α ↦ φCont α x)) +
    ∫ x in (Ω : Set E(d)), gradientEnergy ε₀ κ (fun α ↦ W1p.gradient (φ α) x)

theorem discreteHelmholtzIntegral_def (Ω : Opens E(d)) (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ)
    (κ : Fin N → Fin N → ℝ) : discreteHelmholtzIntegral Ω ψ₀ ε₀ κ = fun φCont φ ↦
      (∫ x in (Ω : Set E(d)), ψ₀ (fun α ↦ φCont α x)) +
        ∫ x in (Ω : Set E(d)), gradientEnergy ε₀ κ (fun α ↦ W1p.gradient (φ α) x) := rfl

@[simp] theorem discreteHelmholtzIntegral_apply (Ω : Opens E(d)) (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ)
    (κ : Fin N → Fin N → ℝ) (φCont : Fin N → E(d) → ℝ) (φ : Fin N → H1(Ω)) :
    discreteHelmholtzIntegral Ω ψ₀ ε₀ κ φCont φ = (∫ x in (Ω : Set E(d)), ψ₀ (fun α ↦ φCont α x))
      + ∫ x in (Ω : Set E(d)), gradientEnergy ε₀ κ (fun α ↦ W1p.gradient (φ α) x) := rfl

/-- Regularized total discrete energy `\tilde{\mathcal{E}}(v, φ)`. -/
@[expose] def regTotalEnergy (Ω : Opens E(d)) (ρ : Fin N → ℝ) (δ gGrav : ℝ) (jVec : E(d))
    (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) (φCont : Fin N → E(d) → ℝ)
    (φ : Fin N → H1(Ω)) (v : H1V(Ω)) : ℝ := discreteHelmholtzIntegral Ω ψ₀ ε₀ κ φCont φ +
  regKineticIntegral Ω ρ δ φCont v + gravIntegral Ω ρ gGrav jVec φ

theorem regTotalEnergy_def (Ω : Opens E(d)) (ρ : Fin N → ℝ) (δ gGrav : ℝ) (jVec : E(d))
    (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) :
    regTotalEnergy Ω ρ δ gGrav jVec ψ₀ ε₀ κ = fun φCont φ v ↦
      discreteHelmholtzIntegral Ω ψ₀ ε₀ κ φCont φ + regKineticIntegral Ω ρ δ φCont v +
        gravIntegral Ω ρ gGrav jVec φ := rfl

@[simp] theorem regTotalEnergy_apply (Ω : Opens E(d)) (ρ : Fin N → ℝ) (δ gGrav : ℝ) (jVec : E(d))
    (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) (φCont : Fin N → E(d) → ℝ)
    (φ : Fin N → H1(Ω)) (v : H1V(Ω)) : regTotalEnergy Ω ρ δ gGrav jVec ψ₀ ε₀ κ φCont φ v =
      discreteHelmholtzIntegral Ω ψ₀ ε₀ κ φCont φ + regKineticIntegral Ω ρ δ φCont v +
        gravIntegral Ω ρ gGrav jVec φ := rfl

/-- Physical discrete dissipation `\mathcal{D}_h^{n+1}`. -/
@[expose] def discreteDissipation (Ω : Opens E(d)) (νh : E(d) → ℝ) (barLam : ℝ)
    (m : Fin N → Fin N → ℝ) (δ : ℝ) (φDagger2 : Fin N → E(d) → ℝ) (v : H1V(Ω))
    (g : Fin N → H1(Ω)) : ℝ := discreteViscousPairing Ω νh barLam v v + ∫ x in (Ω : Set E(d)),
  ∑ α : Fin N, ∑ β : Fin N, regMobilityMatrix m δ (fun γ ↦ φDagger2 γ x) α β *
    ⟪W1p.gradient (g β) x, W1p.gradient (g α) x⟫_ℝ

theorem discreteDissipation_def (Ω : Opens E(d)) (νh : E(d) → ℝ) (barLam : ℝ)
    (m : Fin N → Fin N → ℝ) (δ : ℝ) (φDagger2 : Fin N → E(d) → ℝ) :
    discreteDissipation Ω νh barLam m δ φDagger2 = fun v g ↦
      discreteViscousPairing Ω νh barLam v v + ∫ x in (Ω : Set E(d)), ∑ α : Fin N, ∑ β : Fin N,
        regMobilityMatrix m δ (fun γ ↦ φDagger2 γ x) α β *
          ⟪W1p.gradient (g β) x, W1p.gradient (g α) x⟫_ℝ := rfl

@[simp] theorem discreteDissipation_apply (Ω : Opens E(d)) (νh : E(d) → ℝ) (barLam : ℝ)
    (m : Fin N → Fin N → ℝ) (δ : ℝ) (φDagger2 : Fin N → E(d) → ℝ) (v : H1V(Ω))
    (g : Fin N → H1(Ω)) : discreteDissipation Ω νh barLam m δ φDagger2 v g =
      discreteViscousPairing Ω νh barLam v v + ∫ x in (Ω : Set E(d)), ∑ α : Fin N, ∑ β : Fin N,
        regMobilityMatrix m δ (fun γ ↦ φDagger2 γ x) α β *
          ⟪W1p.gradient (g β) x, W1p.gradient (g α) x⟫_ℝ := rfl

/-- Nonnegativity of the physical discrete dissipation `\mathcal{D}_h^{n+1} ≥ 0`. -/
theorem discreteDissipation_nonneg (hd : 0 < d) (Ω : Opens E(d)) {νh : E(d) → ℝ}
    (hν : ∀ x ∈ (Ω : Set E(d)), 0 ≤ νh x) {barLam : ℝ} (hlam : -(2 / (d : ℝ)) ≤ barLam)
    {m : Fin N → Fin N → ℝ} (hm_symm : ∀ α β, m α β = m β α) (hm_nonneg : ∀ α β, 0 ≤ m α β)
    {δ : ℝ} (hδ : 0 ≤ δ) (φDagger2 : Fin N → E(d) → ℝ) (v : H1V(Ω)) (g : Fin N → H1(Ω)) :
    0 ≤ discreteDissipation Ω νh barLam m δ φDagger2 v g := by
  refine add_nonneg (discreteViscousPairing_nonneg hd Ω hν hlam v)
    (setIntegral_nonneg Ω.isOpen.measurableSet fun x _ ↦ ?_)
  rw [show (∑ α : Fin N, ∑ β : Fin N, regMobilityMatrix m δ (fun γ ↦ φDagger2 γ x) α β *
      ⟪W1p.gradient (g β) x, W1p.gradient (g α) x⟫_ℝ) = ∑ α : Fin N, ∑ β : Fin N,
    regMobilityMatrix m δ (fun γ ↦ φDagger2 γ x) α β *
      ⟪W1p.gradient (g α) x, W1p.gradient (g β) x⟫_ℝ from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm]]
  exact regMobilityQuadratic_nonneg hm_symm hm_nonneg hδ _ _

/-- Numerical kinetic dissipation `(τ / 2) ∫_Ω \tilde ρ^n |d_τ v|²` from implicit stepping. -/
@[expose] def numericalKineticDissipation (Ω : Opens E(d)) (ρ : Fin N → ℝ) (δ τ : ℝ)
    (φPrev : Fin N → E(d) → ℝ) (vPrev vNext : H1V(Ω)) : ℝ := ∫ x in (Ω : Set E(d)),
  τ * (regTotalDensity ρ δ (fun α ↦ φPrev α x) / 2) *
    ∑ i : Fin d, (W1p.value (discreteDeriv τ (vPrev i) (vNext i)) x) ^ 2

theorem numericalKineticDissipation_def (Ω : Opens E(d)) (ρ : Fin N → ℝ) (δ τ : ℝ) :
    numericalKineticDissipation Ω ρ δ τ = fun φPrev vPrev vNext ↦ ∫ x in (Ω : Set E(d)),
      τ * (regTotalDensity ρ δ (fun α ↦ φPrev α x) / 2) *
        ∑ i : Fin d, (W1p.value (discreteDeriv τ (vPrev i) (vNext i)) x) ^ 2 := rfl

@[simp] theorem numericalKineticDissipation_apply (Ω : Opens E(d)) (ρ : Fin N → ℝ) (δ τ : ℝ)
    (φPrev : Fin N → E(d) → ℝ) (vPrev vNext : H1V(Ω)) :
    numericalKineticDissipation Ω ρ δ τ φPrev vPrev vNext = ∫ x in (Ω : Set E(d)),
      τ * (regTotalDensity ρ δ (fun α ↦ φPrev α x) / 2) *
        ∑ i : Fin d, (W1p.value (discreteDeriv τ (vPrev i) (vNext i)) x) ^ 2 := rfl

theorem numericalKineticDissipation_nonneg (Ω : Opens E(d)) {ρ : Fin N → ℝ} (hρ : ∀ α, 0 ≤ ρ α)
    {δ τ : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (φPrev : Fin N → E(d) → ℝ) (vPrev vNext : H1V(Ω)) :
    0 ≤ numericalKineticDissipation Ω ρ δ τ φPrev vPrev vNext :=
  setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ ↦
    mul_nonneg (mul_nonneg hτ (div_nonneg (regTotalDensity_nonneg hδ hρ _) (by norm_num)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Numerical capillary dissipation `(ε₀ τ / 2) ∫_Ω ∑_{α,β} κ_{αβ} ⟪∇ d_τ φ_α, ∇ d_τ φ_β⟫`. -/
@[expose] def numericalCapillaryDissipation (Ω : Opens E(d)) (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ)
    (τ : ℝ) (φPrev φNext : Fin N → H1(Ω)) : ℝ := ∫ x in (Ω : Set E(d)),
  (ε₀ * τ / 2) * ∑ α : Fin N, ∑ β : Fin N, κ α β *
    ⟪W1p.gradient (discreteDeriv τ (φPrev α) (φNext α)) x,
      W1p.gradient (discreteDeriv τ (φPrev β) (φNext β)) x⟫_ℝ

theorem numericalCapillaryDissipation_def (Ω : Opens E(d)) (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ)
    (τ : ℝ) : numericalCapillaryDissipation Ω ε₀ κ τ = fun φPrev φNext ↦ ∫ x in (Ω : Set E(d)),
      (ε₀ * τ / 2) * ∑ α : Fin N, ∑ β : Fin N, κ α β *
        ⟪W1p.gradient (discreteDeriv τ (φPrev α) (φNext α)) x,
          W1p.gradient (discreteDeriv τ (φPrev β) (φNext β)) x⟫_ℝ := rfl

@[simp] theorem numericalCapillaryDissipation_apply (Ω : Opens E(d)) (ε₀ : ℝ)
    (κ : Fin N → Fin N → ℝ) (τ : ℝ) (φPrev φNext : Fin N → H1(Ω)) :
    numericalCapillaryDissipation Ω ε₀ κ τ φPrev φNext = ∫ x in (Ω : Set E(d)),
      (ε₀ * τ / 2) * ∑ α : Fin N, ∑ β : Fin N, κ α β *
        ⟪W1p.gradient (discreteDeriv τ (φPrev α) (φNext α)) x,
          W1p.gradient (discreteDeriv τ (φPrev β) (φNext β)) x⟫_ℝ := rfl

theorem numericalCapillaryDissipation_nonneg (Ω : Opens E(d)) {ε₀ τ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hτ : 0 ≤ τ) {κ : Fin N → Fin N → ℝ}
    (hκ_psd : ∀ u : Fin N → E(d), 0 ≤ ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪u α, u β⟫_ℝ)
    (φPrev φNext : Fin N → H1(Ω)) : 0 ≤ numericalCapillaryDissipation Ω ε₀ κ τ φPrev φNext :=
  setIntegral_nonneg Ω.isOpen.measurableSet fun x _ ↦
    mul_nonneg (div_nonneg (mul_nonneg hε₀ hτ) (by norm_num))
      (hκ_psd fun α ↦ W1p.gradient (discreteDeriv τ (φPrev α) (φNext α)) x)

end DiscreteOperators

/-! ### Section 2: Fully-Discrete Variational Formulation (Problem 4.1) -/

section DiscreteVariationalProblem

variable {d N nT : ℕ}

/-- Gravity potential `x ↦ gGrav * ⟪jVec, x⟫` embedded in `W^{1,2}(Ω)` on a bounded domain `Ω`. -/
@[expose] def gravPotentialW1p (Ω : Opens E(d)) (hbdd : Bornology.IsBounded (Ω : Set E(d)))
    (gGrav : ℝ) (jVec : E(d)) : H1(Ω) := gGrav • ∑ i : Fin d, jVec i • coordW1p Ω hbdd i

theorem gravPotentialW1p_def (Ω : Opens E(d)) (hbdd : Bornology.IsBounded (Ω : Set E(d)))
    (gGrav : ℝ) (jVec : E(d)) :
    gravPotentialW1p Ω hbdd gGrav jVec = gGrav • ∑ i : Fin d, jVec i • coordW1p Ω hbdd i := rfl

theorem value_gravPotentialW1p_ae (Ω : Opens E(d)) (hbdd : Bornology.IsBounded (Ω : Set E(d)))
    (gGrav : ℝ) (jVec : E(d)) :
    (W1p.value (gravPotentialW1p Ω hbdd gGrav jVec) : E(d) → ℝ) =ᵐ[μ[Ω]]
      fun x ↦ gGrav * ⟪jVec, x⟫_ℝ := by
  rw [gravPotentialW1p_def]
  have ht : ∀ i : Fin d, (W1p.value (jVec i • coordW1p Ω hbdd i) : E(d) → ℝ) =ᵐ[μ[Ω]]
      fun x ↦ jVec i * x i := fun i ↦ by
    filter_upwards [W1p.value_smul_ae (jVec i) (coordW1p Ω hbdd i), value_coordW1p_ae hbdd i]
      with x h1 h2; simp only [Pi.smul_apply, smul_eq_mul] at h1; rw [h1, h2]
  filter_upwards [W1p.value_smul_ae gGrav (∑ i : Fin d, jVec i • coordW1p Ω hbdd i),
    W1p.value_finsetSum_ae Finset.univ (fun i ↦ jVec i • coordW1p Ω hbdd i),
    ae_all_iff.2 ht] with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [h3 i, mul_comm]

theorem gradient_gravPotentialW1p_ae (Ω : Opens E(d)) (hbdd : Bornology.IsBounded (Ω : Set E(d)))
    (gGrav : ℝ) (jVec : E(d)) :
    (W1p.gradient (gravPotentialW1p Ω hbdd gGrav jVec) : E(d) → E(d)) =ᵐ[μ[Ω]]
      fun _ ↦ gGrav • jVec := by
  have hgl : W1p.gradient (gravPotentialW1p Ω hbdd gGrav jVec) =
      gGrav • ∑ i : Fin d, jVec i • W1p.gradient (coordW1p Ω hbdd i) := by
    rw [gravPotentialW1p_def]; simp only [← W1p.gradientL_apply, map_smul, map_sum]
  have ht : ∀ i : Fin d, ((jVec i • W1p.gradient (coordW1p Ω hbdd i) : Lp E(d) 2 μ[Ω]) : E(d) →
      E(d)) =ᵐ[μ[Ω]] fun _ ↦ jVec i • EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
    filter_upwards [Lp.coeFn_smul (jVec i) (W1p.gradient (coordW1p Ω hbdd i)),
      gradient_coordW1p_ae hbdd i] with x h1 h2; simp only [Pi.smul_apply] at h1; rw [h1, h2]
  rw [hgl]; filter_upwards [Lp.coeFn_smul gGrav (∑ i : Fin d, jVec i • W1p.gradient
      (coordW1p Ω hbdd i)), Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin d ↦
      jVec i • W1p.gradient (coordW1p Ω hbdd i)), ae_all_iff.2 ht] with x h1 h2 h3
  simp only [Pi.smul_apply] at h1; rw [h1, h2]; congr 1; ext k
  have hk : (∑ i : Fin d, (jVec i • W1p.gradient (coordW1p Ω hbdd i)) x) k =
      ∑ i : Fin d, (jVec i • EuclideanSpace.single i (1 : ℝ)) k := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [h3 i]
  rw [hk]; simp [PiLp.smul_apply, PiLp.single_apply]

theorem gravPotentialW1p_mem_of_coordW1p_mem {Ω : Opens E(d)}
    (hbdd : Bornology.IsBounded (Ω : Set E(d))) {Vh : Submodule ℝ H1(Ω)}
    (hcoord : ∀ i : Fin d, coordW1p Ω hbdd i ∈ Vh) (gGrav : ℝ) (jVec : E(d)) :
    gravPotentialW1p Ω hbdd gGrav jVec ∈ Vh :=
  Vh.smul_mem gGrav (Submodule.sum_mem Vh fun i _ ↦ Vh.smul_mem (jVec i) (hcoord i))

/-- Discrete momentum balance equation at a single step with test velocity `w`. -/
@[expose] def DiscreteMomentumEq (Ω : Opens E(d)) (ρ : Fin N → ℝ) (δ gGrav barLam : ℝ)
    (jVec : E(d)) (τ : ℝ) (uStar : E(d) → E(d)) (νh : E(d) → ℝ)
    (φPrevCont φNextCont : Fin N → E(d) → ℝ) (vPrev vNext : H1V(Ω)) (gNext : Fin N → H1(Ω))
    (lamNext : H1(Ω)) (w : H1V(Ω)) : Prop :=
  (∫ x in (Ω : Set E(d)), ∑ i : Fin d, ((1 / 2 : ℝ) * W1p.value (vNext i) x * discreteDeriv τ
        (regTotalDensity ρ δ (fun α ↦ φPrevCont α x))
        (regTotalDensity ρ δ (fun α ↦ φNextCont α x)) + regTotalDensity ρ δ
        (fun α ↦ φPrevCont α x) * W1p.value (discreteDeriv τ (vPrev i) (vNext i)) x) *
      W1p.value (w i) x) + discreteSkewConv Ω uStar vNext w +
    discreteViscousPairing Ω νh barLam vNext w -
    (∫ x in (Ω : Set E(d)), W1p.value lamNext x * PDE.sobolevDivL w x) +
    (∑ α : Fin N, ∫ x in (Ω : Set E(d)), φPrevCont α x * ∑ i : Fin d,
      W1p.gradient (ρ α • gNext α - lamNext) x i * W1p.value (w i) x) +
    (∫ x in (Ω : Set E(d)), totalDensity ρ (fun α ↦ φPrevCont α x) * gGrav *
      ∑ i : Fin d, jVec i * W1p.value (w i) x) = 0

@[simp] theorem discreteMomentumEq_iff (Ω : Opens E(d)) (ρ : Fin N → ℝ) (δ gGrav barLam : ℝ)
    (jVec : E(d)) (τ : ℝ) (uStar : E(d) → E(d)) (νh : E(d) → ℝ)
    (φPrevCont φNextCont : Fin N → E(d) → ℝ) (vPrev vNext : H1V(Ω)) (gNext : Fin N → H1(Ω))
    (lamNext : H1(Ω)) (w : H1V(Ω)) :
    DiscreteMomentumEq Ω ρ δ gGrav barLam jVec τ uStar νh φPrevCont φNextCont vPrev vNext
      gNext lamNext w ↔
    (∫ x in (Ω : Set E(d)), ∑ i : Fin d, ((1 / 2 : ℝ) * W1p.value (vNext i) x * discreteDeriv τ
          (regTotalDensity ρ δ (fun α ↦ φPrevCont α x))
          (regTotalDensity ρ δ (fun α ↦ φNextCont α x)) + regTotalDensity ρ δ
          (fun α ↦ φPrevCont α x) * W1p.value (discreteDeriv τ (vPrev i) (vNext i)) x) *
        W1p.value (w i) x) + discreteSkewConv Ω uStar vNext w +
      discreteViscousPairing Ω νh barLam vNext w -
      (∫ x in (Ω : Set E(d)), W1p.value lamNext x * PDE.sobolevDivL w x) +
      (∑ α : Fin N, ∫ x in (Ω : Set E(d)), φPrevCont α x * ∑ i : Fin d,
        W1p.gradient (ρ α • gNext α - lamNext) x i * W1p.value (w i) x) +
      (∫ x in (Ω : Set E(d)), totalDensity ρ (fun α ↦ φPrevCont α x) * gGrav *
        ∑ i : Fin d, jVec i * W1p.value (w i) x) = 0 := Iff.rfl

/-- Discrete phase-fraction balance equation for phase `α` with scalar test function `ψ`. -/
@[expose] def DiscretePhaseEq (Ω : Opens E(d)) (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ)
    (δ τ : ℝ) (φPrevCont φDagger2 : Fin N → E(d) → ℝ) (φPrev φNext : Fin N → H1(Ω))
    (vNext : H1V(Ω)) (gNext : Fin N → H1(Ω)) (α : Fin N) (ψ : H1(Ω)) : Prop :=
  (∫ x in (Ω : Set E(d)), W1p.value (discreteDeriv τ (φPrev α) (φNext α)) x * W1p.value ψ x) -
    (∫ x in (Ω : Set E(d)), φPrevCont α x *
      ∑ i : Fin d, W1p.value (vNext i) x * W1p.gradient ψ x i) +
    (∫ x in (Ω : Set E(d)), (ρ α)⁻¹ * ∑ β : Fin N, regMobilityMatrix m δ
      (fun γ ↦ φDagger2 γ x) α β * ⟪W1p.gradient (gNext β) x, W1p.gradient ψ x⟫_ℝ) = 0

@[simp] theorem discretePhaseEq_iff (Ω : Opens E(d)) (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ)
    (δ τ : ℝ) (φPrevCont φDagger2 : Fin N → E(d) → ℝ) (φPrev φNext : Fin N → H1(Ω))
    (vNext : H1V(Ω)) (gNext : Fin N → H1(Ω)) (α : Fin N) (ψ : H1(Ω)) :
    DiscretePhaseEq Ω ρ m δ τ φPrevCont φDagger2 φPrev φNext vNext gNext α ψ ↔
    (∫ x in (Ω : Set E(d)), W1p.value (discreteDeriv τ (φPrev α) (φNext α)) x * W1p.value ψ x) -
      (∫ x in (Ω : Set E(d)), φPrevCont α x *
        ∑ i : Fin d, W1p.value (vNext i) x * W1p.gradient ψ x i) +
      (∫ x in (Ω : Set E(d)), (ρ α)⁻¹ * ∑ β : Fin N, regMobilityMatrix m δ
        (fun γ ↦ φDagger2 γ x) α β * ⟪W1p.gradient (gNext β) x, W1p.gradient ψ x⟫_ℝ) = 0 :=
  Iff.rfl

/-- Discrete chemical-potential equation for phase `α` with scalar test function `ξ`. -/
@[expose] def DiscreteChemEq (Ω : Opens E(d)) (ρ : Fin N → ℝ) (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ)
    (κ : Fin N → Fin N → ℝ) (φPrevCont φNextCont : Fin N → E(d) → ℝ)
    (φNext gNext : Fin N → H1(Ω)) (lamNext : H1(Ω)) (α : Fin N) (ξ : H1(Ω)) : Prop :=
  (∫ x in (Ω : Set E(d)), ρ α * W1p.value (gNext α) x * W1p.value ξ x) -
    (∫ x in (Ω : Set E(d)), timeAvgPartialPsi0 ψ₀ (fun β ↦ φPrevCont β x)
      (fun β ↦ φNextCont β x) α * W1p.value ξ x) -
    (∫ x in (Ω : Set E(d)), ε₀ * ∑ β : Fin N,
      κ α β * ⟪W1p.gradient (φNext β) x, W1p.gradient ξ x⟫_ℝ) -
    (∫ x in (Ω : Set E(d)), W1p.value lamNext x * W1p.value ξ x) = 0

@[simp] theorem discreteChemEq_iff (Ω : Opens E(d)) (ρ : Fin N → ℝ) (ψ₀ : (Fin N → ℝ) → ℝ)
    (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) (φPrevCont φNextCont : Fin N → E(d) → ℝ)
    (φNext gNext : Fin N → H1(Ω)) (lamNext : H1(Ω)) (α : Fin N) (ξ : H1(Ω)) :
    DiscreteChemEq Ω ρ ψ₀ ε₀ κ φPrevCont φNextCont φNext gNext lamNext α ξ ↔
    (∫ x in (Ω : Set E(d)), ρ α * W1p.value (gNext α) x * W1p.value ξ x) -
      (∫ x in (Ω : Set E(d)), timeAvgPartialPsi0 ψ₀ (fun β ↦ φPrevCont β x)
        (fun β ↦ φNextCont β x) α * W1p.value ξ x) -
      (∫ x in (Ω : Set E(d)), ε₀ * ∑ β : Fin N,
        κ α β * ⟪W1p.gradient (φNext β) x, W1p.gradient ξ x⟫_ℝ) -
      (∫ x in (Ω : Set E(d)), W1p.value lamNext x * W1p.value ξ x) = 0 := Iff.rfl

/-- Discrete quasi-incompressibility (divergence) equation with zero-mean test function `q`. -/
@[expose] def DiscreteDivEq (Ω : Opens E(d)) (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ) (δ : ℝ)
    (φDagger2 : Fin N → E(d) → ℝ) (vNext : H1V(Ω)) (gNext : Fin N → H1(Ω)) (q : H1(Ω)) : Prop :=
  (∫ x in (Ω : Set E(d)), PDE.sobolevDivL vNext x * W1p.value q x) +
    (∫ x in (Ω : Set E(d)), ∑ α : Fin N, ∑ β : Fin N, (ρ α)⁻¹ * regMobilityMatrix m δ
      (fun γ ↦ φDagger2 γ x) α β * ⟪W1p.gradient (gNext β) x, W1p.gradient q x⟫_ℝ) = 0

@[simp] theorem discreteDivEq_iff (Ω : Opens E(d)) (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ)
    (δ : ℝ) (φDagger2 : Fin N → E(d) → ℝ) (vNext : H1V(Ω)) (gNext : Fin N → H1(Ω))
    (q : H1(Ω)) : DiscreteDivEq Ω ρ m δ φDagger2 vNext gNext q ↔
    (∫ x in (Ω : Set E(d)), PDE.sobolevDivL vNext x * W1p.value q x) +
      (∫ x in (Ω : Set E(d)), ∑ α : Fin N, ∑ β : Fin N, (ρ α)⁻¹ * regMobilityMatrix m δ
        (fun γ ↦ φDagger2 γ x) α β * ⟪W1p.gradient (gNext β) x, W1p.gradient q x⟫_ℝ) = 0 :=
  Iff.rfl

/-- Complete specification of a solution `(φh, vh, gh, lamh)` to the fully-discrete scheme across
all time steps `n : Fin nT` on conforming spaces `(Vh, Xh)` with `Vh ≤ h1ContinuousSubmodule Ω`
and zero-mean pressure space `Qh = zeroMeanScalarSubmodule Ω Vh`. -/
@[expose] def SolvesDiscreteScheme (Ω : Opens E(d)) (Vh : Submodule ℝ H1(Ω))
    (hVh_cont : Vh ≤ h1ContinuousSubmodule Ω) (Xh : Submodule ℝ H1V(Ω))
    (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ) (δ gGrav barLam : ℝ) (jVec : E(d))
    (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) (τ : Fin nT → ℝ)
    (uStar : Fin nT → E(d) → E(d)) (νh : Fin nT → E(d) → ℝ) (φDagger2 : Fin nT → Fin N → E(d) → ℝ)
    (φh : Fin (nT + 1) → Fin N → H1(Ω)) (vh : Fin (nT + 1) → H1V(Ω))
    (gh : Fin nT → Fin N → H1(Ω)) (lamh : Fin nT → H1(Ω)) : Prop :=
  ∃ (hφh : ∀ k α, φh k α ∈ Vh), (∀ k, vh k ∈ Xh) ∧ (∀ n α, gh n α ∈ Vh) ∧
    (∀ n, ∃ hmem : lamh n ∈ Vh, (⟨lamh n, hmem⟩ : Vh) ∈ zeroMeanScalarSubmodule Ω Vh) ∧
    (∀ n : Fin nT,
      (∀ w ∈ Xh, DiscreteMomentumEq Ω ρ δ gGrav barLam jVec (τ n) (uStar n) (νh n)
        (fun α ↦ continuousRep (hVh_cont (hφh n.castSucc α)))
        (fun α ↦ continuousRep (hVh_cont (hφh n.succ α)))
        (vh n.castSucc) (vh n.succ) (gh n) (lamh n) w) ∧
      (∀ (α : Fin N), ∀ ψ ∈ Vh, DiscretePhaseEq Ω ρ m δ (τ n)
        (fun β ↦ continuousRep (hVh_cont (hφh n.castSucc β)))
        (φDagger2 n) (φh n.castSucc) (φh n.succ) (vh n.succ) (gh n) α ψ) ∧
      (∀ (α : Fin N), ∀ ξ ∈ Vh, DiscreteChemEq Ω ρ ψ₀ ε₀ κ
        (fun β ↦ continuousRep (hVh_cont (hφh n.castSucc β)))
        (fun β ↦ continuousRep (hVh_cont (hφh n.succ β)))
        (φh n.succ) (gh n) (lamh n) α ξ) ∧
      (∀ q : Vh, q ∈ zeroMeanScalarSubmodule Ω Vh →
        DiscreteDivEq Ω ρ m δ (φDagger2 n) (vh n.succ) (gh n) q.1))

theorem solvesDiscreteScheme_iff (Ω : Opens E(d)) (Vh : Submodule ℝ H1(Ω))
    (hVh_cont : Vh ≤ h1ContinuousSubmodule Ω) (Xh : Submodule ℝ H1V(Ω))
    (ρ : Fin N → ℝ) (m : Fin N → Fin N → ℝ) (δ gGrav barLam : ℝ) (jVec : E(d))
    (ψ₀ : (Fin N → ℝ) → ℝ) (ε₀ : ℝ) (κ : Fin N → Fin N → ℝ) (τ : Fin nT → ℝ)
    (uStar : Fin nT → E(d) → E(d)) (νh : Fin nT → E(d) → ℝ) (φDagger2 : Fin nT → Fin N → E(d) → ℝ)
    (φh : Fin (nT + 1) → Fin N → H1(Ω)) (vh : Fin (nT + 1) → H1V(Ω))
    (gh : Fin nT → Fin N → H1(Ω)) (lamh : Fin nT → H1(Ω)) :
    SolvesDiscreteScheme Ω Vh hVh_cont Xh ρ m δ gGrav barLam jVec ψ₀ ε₀ κ τ
      uStar νh φDagger2 φh vh gh lamh ↔
    ∃ (hφh : ∀ k α, φh k α ∈ Vh), (∀ k, vh k ∈ Xh) ∧ (∀ n α, gh n α ∈ Vh) ∧
      (∀ n, ∃ hmem : lamh n ∈ Vh, (⟨lamh n, hmem⟩ : Vh) ∈ zeroMeanScalarSubmodule Ω Vh) ∧
      (∀ n : Fin nT,
        (∀ w ∈ Xh, DiscreteMomentumEq Ω ρ δ gGrav barLam jVec (τ n) (uStar n) (νh n)
          (fun α ↦ continuousRep (hVh_cont (hφh n.castSucc α)))
          (fun α ↦ continuousRep (hVh_cont (hφh n.succ α)))
          (vh n.castSucc) (vh n.succ) (gh n) (lamh n) w) ∧
        (∀ (α : Fin N), ∀ ψ ∈ Vh, DiscretePhaseEq Ω ρ m δ (τ n)
          (fun β ↦ continuousRep (hVh_cont (hφh n.castSucc β)))
          (φDagger2 n) (φh n.castSucc) (φh n.succ) (vh n.succ) (gh n) α ψ) ∧
        (∀ (α : Fin N), ∀ ξ ∈ Vh, DiscreteChemEq Ω ρ ψ₀ ε₀ κ
          (fun β ↦ continuousRep (hVh_cont (hφh n.castSucc β)))
          (fun β ↦ continuousRep (hVh_cont (hφh n.succ β)))
          (φh n.succ) (gh n) (lamh n) α ξ) ∧
        (∀ q : Vh, q ∈ zeroMeanScalarSubmodule Ω Vh →
          DiscreteDivEq Ω ρ m δ (φDagger2 n) (vh n.succ) (gh n) q.1)) := Iff.rfl

end DiscreteVariationalProblem

/-! ### Section 3: Private Integrability and Energy-Balance Helpers -/

section PrivateHelpers

variable {d N : ℕ}

private theorem integrable_val {Ω : Opens E(d)} (hfin : volume (Ω : Set E(d)) < ⊤) (u : H1(Ω)) :
    Integrable (W1p.value u : E(d) → ℝ) μ[Ω] :=
  have : IsFiniteMeasure μ[Ω] := ⟨by simpa using hfin⟩
  (Lp.memLp (W1p.value u)).integrable one_le_two

private theorem integrable_cont_mul {Ω : Opens E(d)} (hbdd : Bornology.IsBounded (Ω : Set E(d)))
    {f g : E(d) → ℝ} (hf : ContinuousOn f (closure (Ω : Set E(d)))) (hg : Integrable g μ[Ω]) :
    Integrable (fun x ↦ f x * g x) μ[Ω] := by
  obtain ⟨M, hM⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hf.norm
  refine hg.bdd_mul (c := M)
    ((hf.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simpa [Real.norm_eq_abs, norm_norm] using hM x (subset_closure hx)

private theorem integrable_regMob_inner {Ω : Opens E(d)} (m : Fin N → Fin N → ℝ) (δ : ℝ)
    (φD : Fin N → E(d) → ℝ) (hφD : ∀ α, AEStronglyMeasurable (φD α) μ[Ω])
    (u v : H1(Ω)) (α β : Fin N) :
    Integrable (fun x ↦ regMobilityMatrix m δ (fun γ ↦ φD γ x) α β *
      ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ) μ[Ω] := by
  have hcb : ∀ y : ℝ, |clampFraction δ y| ≤ max |δ| 1 := fun y ↦ by
    rw [clampFraction_apply, abs_le]
    exact ⟨((neg_le_neg (le_max_left |δ| 1)).trans (neg_abs_le δ)).trans (le_max_left _ _),
      max_le ((le_abs_self δ).trans (le_max_left _ _))
        ((min_le_left 1 y).trans (le_max_right _ _))⟩
  have hcm : ∀ γ, AEStronglyMeasurable (fun x ↦ clampFraction δ (φD γ x)) μ[Ω] :=
    fun γ ↦ (continuous_clampFraction δ).comp_aestronglyMeasurable (hφD γ)
  have hb := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u) (W1p.gradient v)
  by_cases h : α = β
  · subst h
    refine hb.bdd_mul (c := max |δ| 1 * ∑ γ ∈ Finset.univ.erase α, |m α γ| * max |δ| 1) ?_ ?_
    · rw [show (fun x ↦ regMobilityMatrix m δ (fun γ ↦ φD γ x) α α) = fun x ↦ clampFraction δ
          (φD α x) * ∑ γ ∈ Finset.univ.erase α, m α γ * clampFraction δ (φD γ x) from
        funext fun _ ↦ by simp [regMobilityMatrix_apply, clampFraction_apply]]
      exact (hcm α).mul (Finset.aestronglyMeasurable_fun_sum _ fun γ _ ↦
        aestronglyMeasurable_const.mul (hcm γ))
    · filter_upwards with x
      simp only [Real.norm_eq_abs, regMobilityMatrix_apply, ↓reduceIte, ← clampFraction_apply,
        abs_mul]
      exact mul_le_mul (hcb _) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
        fun γ _ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcb _) (abs_nonneg _)))
        (abs_nonneg _) (le_trans (abs_nonneg _) (hcb 0))
  · refine hb.bdd_mul (c := |m α β| * max |δ| 1 * max |δ| 1) ?_ ?_
    · rw [show (fun x ↦ regMobilityMatrix m δ (fun γ ↦ φD γ x) α β) = fun x ↦
          -m α β * clampFraction δ (φD α x) * clampFraction δ (φD β x) from funext fun _ ↦ by
        simp [regMobilityMatrix_apply, clampFraction_apply, h]]
      exact (aestronglyMeasurable_const.mul (hcm α)).mul (hcm β)
    · filter_upwards with x
      simp only [Real.norm_eq_abs, regMobilityMatrix_apply, h, ↓reduceIte, ← clampFraction_apply,
        abs_mul, abs_neg]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hcb _) (abs_nonneg _)) (hcb _)
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) (le_trans (abs_nonneg _) (hcb 0)))

private theorem integrable_val_mul {Ω : Opens E(d)} (u v : H1(Ω)) :
    Integrable (fun x ↦ W1p.value u x * W1p.value v x) μ[Ω] :=
  (Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value v))

private theorem integrable_val_grad {Ω : Opens E(d)} (u v : H1(Ω)) (i : Fin d) :
    Integrable (fun x ↦ W1p.value u x * W1p.gradient v x i) μ[Ω] :=
  (Lp.memLp (W1p.value u)).integrable_mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp (W1p.gradient v))

private theorem val_smul_ae {Ω : Opens E(d)} (c : ℝ) (u : H1(Ω)) :
    (W1p.value (c • u) : E(d) → ℝ) =ᵐ[μ[Ω]] fun x ↦ c * W1p.value u x := by
  filter_upwards [W1p.value_smul_ae c u] with x hx; simpa [Pi.smul_apply, smul_eq_mul] using hx

private theorem grad_smul_ae {Ω : Opens E(d)} (c : ℝ) (u : H1(Ω)) :
    (W1p.gradient (c • u) : E(d) → E(d)) =ᵐ[μ[Ω]] fun x ↦ c • W1p.gradient u x := by
  rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  filter_upwards [Lp.coeFn_smul c (W1p.gradient u)] with x hx; simpa [Pi.smul_apply] using hx

private theorem val_dt_ae {Ω : Opens E(d)} (τ : ℝ) (u v : H1(Ω)) :
    (W1p.value (discreteDeriv τ u v) : E(d) → ℝ) =ᵐ[μ[Ω]]
      fun x ↦ τ⁻¹ * (W1p.value v x - W1p.value u x) := by
  rw [discreteDeriv_def]
  filter_upwards [val_smul_ae τ⁻¹ (v - u), W1p.value_sub_ae v u] with x h1 h2
  simp only [Pi.sub_apply] at h2; rw [h1, h2]

private theorem grad_dt_ae {Ω : Opens E(d)} (τ : ℝ) (u v : H1(Ω)) :
    (W1p.gradient (discreteDeriv τ u v) : E(d) → E(d)) =ᵐ[μ[Ω]]
      fun x ↦ τ⁻¹ • (W1p.gradient v x - W1p.gradient u x) := by
  rw [discreteDeriv_def]
  filter_upwards [grad_smul_ae τ⁻¹ (v - u), W1p.gradient_sub v u ▸
    Lp.coeFn_sub (W1p.gradient v) (W1p.gradient u)] with x h1 h2
  simp only [Pi.sub_apply] at h2; rw [h1, h2]

private theorem integral_dt_split {Ω : Opens E(d)} {fP fN fD : E(d) → ℝ} (τ : ℝ)
    (hiP : Integrable fP μ[Ω]) (hiN : Integrable fN μ[Ω]) (hiD : Integrable fD μ[Ω]) :
    (∫ x in (Ω : Set E(d)), (τ⁻¹ * (fN x - fP x) + fD x)) =
      discreteDeriv τ (∫ x in (Ω : Set E(d)), fP x) (∫ x in (Ω : Set E(d)), fN x) +
        ∫ x in (Ω : Set E(d)), fD x := by
  have h1 : (∫ x in (Ω : Set E(d)), (τ⁻¹ * (fN x - fP x) + fD x)) =
      (∫ x in (Ω : Set E(d)), τ⁻¹ * (fN x - fP x)) + ∫ x in (Ω : Set E(d)), fD x :=
    integral_add ((hiN.sub hiP).const_mul τ⁻¹) hiD
  rw [h1, integral_const_mul, show (∫ x in (Ω : Set E(d)), (fN x - fP x)) =
    (∫ x in (Ω : Set E(d)), fN x) - ∫ x in (Ω : Set E(d)), fP x from integral_sub hiN hiP,
    discreteDeriv_real]; ring

private theorem integral_val_mul_neg {Ω : Opens E(d)} (F : E(d) → ℝ) (u : H1(Ω)) :
    (∫ x in (Ω : Set E(d)), F x * W1p.value (-u) x) =
      -(∫ x in (Ω : Set E(d)), F x * W1p.value u x) := by
  rw [← integral_neg]; refine integral_congr_ae ?_
  filter_upwards [W1p.value_neg_ae u] with x hx; simp only [Pi.neg_apply] at hx; rw [hx]; ring

private theorem energy_kinetic_step {Ω : Opens E(d)} (hbdd : Bornology.IsBounded (Ω : Set E(d)))
    (ρ : Fin N → ℝ) (δ τ : ℝ) (hτ_ne : τ ≠ 0) {φP φN : Fin N → H1(Ω)}
    (hφP : ∀ α, φP α ∈ h1ContinuousSubmodule Ω) (hφN : ∀ α, φN α ∈ h1ContinuousSubmodule Ω)
    (vP vN : H1V(Ω)) :
    (∫ x in (Ω : Set E(d)), ∑ i : Fin d, ((1 / 2 : ℝ) * W1p.value (vN i) x *
          discreteDeriv τ (regTotalDensity ρ δ (fun α ↦ continuousRep (hφP α) x))
            (regTotalDensity ρ δ (fun α ↦ continuousRep (hφN α) x)) +
        regTotalDensity ρ δ (fun α ↦ continuousRep (hφP α) x) *
          W1p.value (discreteDeriv τ (vP i) (vN i)) x) * W1p.value (vN i) x) =
      discreteDeriv τ (regKineticIntegral Ω ρ δ (fun α ↦ continuousRep (hφP α)) vP)
          (regKineticIntegral Ω ρ δ (fun α ↦ continuousRep (hφN α)) vN) +
        numericalKineticDissipation Ω ρ δ τ (fun α ↦ continuousRep (hφP α)) vP vN := by
  let φPC : Fin N → E(d) → ℝ := fun α ↦ continuousRep (hφP α)
  let φNC : Fin N → E(d) → ℝ := fun α ↦ continuousRep (hφN α)
  have hiQ : ∀ (c : ℝ) {φ : Fin N → H1(Ω)} (hφ : ∀ α, φ α ∈ h1ContinuousSubmodule Ω)
      (v : Fin d → H1(Ω)), Integrable (fun x ↦ c * regTotalDensity ρ δ
        (fun α ↦ continuousRep (hφ α) x) * ∑ i, (W1p.value (v i) x) ^ 2) μ[Ω] := fun c _ hφ v ↦ by
    have hc : ContinuousOn (fun x ↦ regTotalDensity ρ δ (fun α ↦ continuousRep (hφ α) x))
        (closure (Ω : Set E(d))) := by
      simp only [regTotalDensity_apply, ← clampFraction_apply]
      exact continuousOn_finsetSum Finset.univ fun α _ ↦ continuousOn_const.mul
        ((continuous_clampFraction δ).comp_continuousOn (continuousOn_continuousRep (hφ α)))
    exact ((integrable_cont_mul hbdd hc (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_val_mul (v i) (v i)).congr (Eventually.of_forall fun _ ↦
        (sq _).symm))).const_mul c).congr (Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  have hae : (fun x ↦ ∑ i : Fin d, ((1 / 2 : ℝ) * W1p.value (vN i) x *
          discreteDeriv τ (regTotalDensity ρ δ (fun α ↦ φPC α x))
            (regTotalDensity ρ δ (fun α ↦ φNC α x)) + regTotalDensity ρ δ (fun α ↦ φPC α x) *
          W1p.value (discreteDeriv τ (vP i) (vN i)) x) * W1p.value (vN i) x) =ᵐ[μ[Ω]]
      fun x ↦ τ⁻¹ * ((1 / 2 : ℝ) * regTotalDensity ρ δ (fun α ↦ φNC α x) *
          ∑ i, (W1p.value (vN i) x) ^ 2 - (1 / 2 : ℝ) * regTotalDensity ρ δ (fun α ↦ φPC α x) *
          ∑ i, (W1p.value (vP i) x) ^ 2) + τ * (regTotalDensity ρ δ (fun α ↦ φPC α x) / 2) *
          ∑ i, (W1p.value (discreteDeriv τ (vP i) (vN i)) x) ^ 2 := by
    filter_upwards [ae_all_iff.2 fun i ↦ val_dt_ae τ (vP i) (vN i)] with x hx
    let aP : E(d) := WithLp.toLp 2 fun i ↦ W1p.value (vP i) x
    let aN : E(d) := WithLp.toLp 2 fun i ↦ W1p.value (vN i) x
    have hid := discreteDeriv_kinetic_identity (regTotalDensity ρ δ (fun α ↦ φPC α x))
      (regTotalDensity ρ δ (fun α ↦ φNC α x)) τ aP aN hτ_ne
    simp only [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Real.norm_eq_abs, sq_abs, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, aP, aN]
      at hid
    rw [show ∑ i, (τ⁻¹ * (W1p.value (vN i) x - W1p.value (vP i) x)) ^ 2 =
        ∑ i, (W1p.value (discreteDeriv τ (vP i) (vN i)) x) ^ 2 from
        Finset.sum_congr rfl fun i _ ↦ by rw [hx i],
      show ∑ i, W1p.value (vN i) x * (τ⁻¹ * (W1p.value (vN i) x - W1p.value (vP i) x)) =
        ∑ i, W1p.value (discreteDeriv τ (vP i) (vN i)) x * W1p.value (vN i) x from
        Finset.sum_congr rfl fun i _ ↦ by rw [hx i, mul_comm]] at hid
    have hlhs : (∑ i : Fin d, ((1 / 2 : ℝ) * W1p.value (vN i) x *
            discreteDeriv τ (regTotalDensity ρ δ (fun α ↦ φPC α x))
              (regTotalDensity ρ δ (fun α ↦ φNC α x)) + regTotalDensity ρ δ (fun α ↦ φPC α x) *
            W1p.value (discreteDeriv τ (vP i) (vN i)) x) * W1p.value (vN i) x) =
        (1 / 2 : ℝ) * ((regTotalDensity ρ δ (fun α ↦ φNC α x) -
            regTotalDensity ρ δ (fun α ↦ φPC α x)) / τ) * (∑ i, (W1p.value (vN i) x) ^ 2) +
          regTotalDensity ρ δ (fun α ↦ φPC α x) *
            ∑ i, W1p.value (discreteDeriv τ (vP i) (vN i)) x * W1p.value (vN i) x := by
      simp only [discreteDeriv_real, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs, hid]; ring
  exact (integral_congr_ae hae).trans (integral_dt_split τ (hiQ (1 / 2 : ℝ) hφP vP)
    (hiQ (1 / 2 : ℝ) hφN vN) ((hiQ (τ / 2) hφP fun i ↦ discreteDeriv τ (vP i) (vN i)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [φPC]; ring)))

private theorem energy_phase_t1 {Ω : Opens E(d)} (hbdd : Bornology.IsBounded (Ω : Set E(d)))
    (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : E(d)) (τ : ℝ) (φP φN gN : Fin N → H1(Ω)) (lamN : H1(Ω)) :
    (∑ α : Fin N, ∫ x in (Ω : Set E(d)), W1p.value (discreteDeriv τ (φP α) (φN α)) x *
        W1p.value (ρ α • gN α + ρ α • gravPotentialW1p Ω hbdd gGrav jVec - lamN) x) =
      (∑ α : Fin N, ∫ x in (Ω : Set E(d)), ρ α * W1p.value (gN α) x *
          W1p.value (discreteDeriv τ (φP α) (φN α)) x) +
      discreteDeriv τ (gravIntegral Ω ρ gGrav jVec φP) (gravIntegral Ω ρ gGrav jVec φN) -
      (∑ α : Fin N, ∫ x in (Ω : Set E(d)),
        W1p.value lamN x * W1p.value (discreteDeriv τ (φP α) (φN α)) x) := by
  let gW := gravPotentialW1p Ω hbdd gGrav jVec
  have hterm : ∀ α : Fin N, (∫ x in (Ω : Set E(d)), W1p.value (discreteDeriv τ (φP α) (φN α)) x *
        W1p.value (ρ α • gN α + ρ α • gW - lamN) x) =
      (∫ x in (Ω : Set E(d)), ρ α * W1p.value (gN α) x *
        W1p.value (discreteDeriv τ (φP α) (φN α)) x) +
      (∫ x in (Ω : Set E(d)), ρ α * W1p.value (discreteDeriv τ (φP α) (φN α)) x * W1p.value gW x)
      - (∫ x in (Ω : Set E(d)), W1p.value lamN x * W1p.value (discreteDeriv τ (φP α) (φN α)) x) :=
    fun α ↦ by
      have hae : (fun x ↦ W1p.value (discreteDeriv τ (φP α) (φN α)) x *
            W1p.value (ρ α • gN α + ρ α • gW - lamN) x) =ᵐ[μ[Ω]]
          fun x ↦ (ρ α * W1p.value (gN α) x * W1p.value (discreteDeriv τ (φP α) (φN α)) x +
              ρ α * W1p.value (discreteDeriv τ (φP α) (φN α)) x * W1p.value gW x) -
            W1p.value lamN x * W1p.value (discreteDeriv τ (φP α) (φN α)) x := by
        filter_upwards [W1p.value_sub_ae (ρ α • gN α + ρ α • gW) lamN,
          W1p.value_add_ae (ρ α • gN α) (ρ α • gW), val_smul_ae (ρ α) (gN α),
          val_smul_ae (ρ α) gW] with x h1 h2 h3 h4
        simp only [Pi.sub_apply, Pi.add_apply] at h1 h2; rw [h1, h2, h3, h4]; ring
      have hi1 : Integrable (fun x ↦ ρ α * W1p.value (gN α) x *
          W1p.value (discreteDeriv τ (φP α) (φN α)) x) μ[Ω] :=
        ((integrable_val_mul (gN α) (discreteDeriv τ (φP α) (φN α))).const_mul (ρ α)).congr
          (Eventually.of_forall fun _ ↦ by ring)
      have hi2 : Integrable (fun x ↦ ρ α * W1p.value (discreteDeriv τ (φP α) (φN α)) x *
          W1p.value gW x) μ[Ω] :=
        ((integrable_val_mul (discreteDeriv τ (φP α) (φN α)) gW).const_mul (ρ α)).congr
          (Eventually.of_forall fun _ ↦ by ring)
      have hi3 := integrable_val_mul lamN (discreteDeriv τ (φP α) (φN α))
      rw [integral_congr_ae hae, show (∫ x in (Ω : Set E(d)), (ρ α * W1p.value (gN α) x *
          W1p.value (discreteDeriv τ (φP α) (φN α)) x + ρ α * W1p.value (discreteDeriv τ (φP α)
          (φN α)) x * W1p.value gW x) - W1p.value lamN x * W1p.value (discreteDeriv τ (φP α)
          (φN α)) x) = (∫ x in (Ω : Set E(d)), ρ α * W1p.value (gN α) x * W1p.value
          (discreteDeriv τ (φP α) (φN α)) x + ρ α * W1p.value (discreteDeriv τ (φP α) (φN α)) x
          * W1p.value gW x) - ∫ x in (Ω : Set E(d)), W1p.value lamN x * W1p.value
          (discreteDeriv τ (φP α) (φN α)) x from integral_sub (hi1.add hi2) hi3,
        integral_add hi1 hi2]
  have hgi : ∀ φ : Fin N → H1(Ω), Integrable (fun x ↦
      totalDensity ρ (fun α ↦ W1p.value (φ α) x) * gGrav * ⟪jVec, x⟫_ℝ) μ[Ω] := fun φ ↦
    ((integrable_cont_mul hbdd (innerSL ℝ jVec).continuous.continuousOn (integrable_finsetSum
      Finset.univ fun α _ ↦ (integrable_val hbdd.measure_lt_top (φ α)).const_mul (ρ α))).const_mul
      gGrav).congr (Eventually.of_forall fun _ ↦ by simp [totalDensity_apply]; ring)
  have hgrav : (∑ α : Fin N, ∫ x in (Ω : Set E(d)),
        ρ α * W1p.value (discreteDeriv τ (φP α) (φN α)) x * W1p.value gW x) =
      discreteDeriv τ (gravIntegral Ω ρ gGrav jVec φP) (gravIntegral Ω ρ gGrav jVec φN) := by
    rw [← integral_finsetSum Finset.univ fun α _ ↦ ((integrable_val_mul (discreteDeriv τ (φP α)
      (φN α)) gW).const_mul (ρ α)).congr (Eventually.of_forall fun _ ↦ by ring)]
    have hae : (fun x ↦ ∑ α, ρ α * W1p.value (discreteDeriv τ (φP α) (φN α)) x *
          W1p.value gW x) =ᵐ[μ[Ω]]
        fun x ↦ τ⁻¹ * (totalDensity ρ (fun α ↦ W1p.value (φN α) x) * gGrav * ⟪jVec, x⟫_ℝ -
          totalDensity ρ (fun α ↦ W1p.value (φP α) x) * gGrav * ⟪jVec, x⟫_ℝ) := by
      filter_upwards [ae_all_iff.2 fun α ↦ val_dt_ae τ (φP α) (φN α),
        value_gravPotentialW1p_ae Ω hbdd gGrav jVec] with x h1 h2
      simp only [totalDensity_apply]
      rw [show (∑ α, ρ α * W1p.value (discreteDeriv τ (φP α) (φN α)) x * W1p.value gW x) =
          τ⁻¹ * ∑ α, (ρ α * W1p.value (φN α) x * gGrav * ⟪jVec, x⟫_ℝ -
            ρ α * W1p.value (φP α) x * gGrav * ⟪jVec, x⟫_ℝ) from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by rw [h1 α, h2]; ring,
        Finset.sum_sub_distrib]
      congr 1; simp only [← Finset.sum_mul]
    rw [integral_congr_ae hae, integral_const_mul, integral_sub (hgi φN) (hgi φP)]
    simp only [discreteDeriv_real, gravIntegral_apply]; ring
  rw [Finset.sum_congr rfl fun α _ ↦ hterm α, Finset.sum_sub_distrib, Finset.sum_add_distrib, hgrav]

private theorem energy_phase_t2 {Ω : Opens E(d)} (hbdd : Bornology.IsBounded (Ω : Set E(d)))
    (ρ : Fin N → ℝ) (gGrav : ℝ) (jVec : E(d)) {φP : Fin N → H1(Ω)}
    (hφP : ∀ α, φP α ∈ h1ContinuousSubmodule Ω) (vN : H1V(Ω))
    (gN : Fin N → H1(Ω)) (lamN : H1(Ω)) :
    (∑ α : Fin N, ∫ x in (Ω : Set E(d)), continuousRep (hφP α) x * ∑ i : Fin d,
        W1p.value (vN i) x *
          W1p.gradient (ρ α • gN α + ρ α • gravPotentialW1p Ω hbdd gGrav jVec - lamN) x i) =
      (∑ α : Fin N, ∫ x in (Ω : Set E(d)), continuousRep (hφP α) x * ∑ i : Fin d,
          W1p.gradient (ρ α • gN α - lamN) x i * W1p.value (vN i) x) +
      (∫ x in (Ω : Set E(d)), totalDensity ρ (fun α ↦ continuousRep (hφP α) x) * gGrav *
        ∑ i : Fin d, jVec i * W1p.value (vN i) x) := by
  have hi_g : ∀ α : Fin N, Integrable (fun x ↦ ρ α * continuousRep (hφP α) x * gGrav *
        ∑ i : Fin d, jVec i * W1p.value (vN i) x) μ[Ω] := fun α ↦
    ((integrable_cont_mul hbdd (continuousOn_continuousRep (hφP α)) (integrable_finsetSum
      Finset.univ fun i _ ↦ (integrable_val hbdd.measure_lt_top (vN i)).const_mul (jVec i))
      ).const_mul (ρ α * gGrav)).congr (Eventually.of_forall fun _ ↦ by ring)
  have hsplit : ∀ α : Fin N,
      (∫ x in (Ω : Set E(d)), continuousRep (hφP α) x * ∑ i : Fin d, W1p.value (vN i) x *
          W1p.gradient (ρ α • gN α + ρ α • gravPotentialW1p Ω hbdd gGrav jVec - lamN) x i) =
        (∫ x in (Ω : Set E(d)), continuousRep (hφP α) x * ∑ i : Fin d,
            W1p.gradient (ρ α • gN α - lamN) x i * W1p.value (vN i) x) +
        (∫ x in (Ω : Set E(d)), ρ α * continuousRep (hφP α) x * gGrav *
            ∑ i : Fin d, jVec i * W1p.value (vN i) x) := fun α ↦ by
    have hga : (W1p.gradient
          (ρ α • gN α + ρ α • gravPotentialW1p Ω hbdd gGrav jVec - lamN) : E(d) → E(d)) =ᵐ[μ[Ω]]
        fun x ↦ W1p.gradient (ρ α • gN α - lamN) x + (ρ α * gGrav) • jVec := by
      rw [show ρ α • gN α + ρ α • gravPotentialW1p Ω hbdd gGrav jVec - lamN =
          (ρ α • gN α - lamN) + ρ α • gravPotentialW1p Ω hbdd gGrav jVec by abel,
        W1p.gradient_add]
      filter_upwards [Lp.coeFn_add (W1p.gradient (ρ α • gN α - lamN))
          (W1p.gradient (ρ α • gravPotentialW1p Ω hbdd gGrav jVec)),
        grad_smul_ae (ρ α) (gravPotentialW1p Ω hbdd gGrav jVec),
        gradient_gravPotentialW1p_ae Ω hbdd gGrav jVec] with x h1 h2 h3
      simp only [Pi.add_apply] at h1; rw [h1, h2, h3, smul_smul]
    have hae : (fun x ↦ continuousRep (hφP α) x * ∑ i : Fin d, W1p.value (vN i) x *
          W1p.gradient (ρ α • gN α + ρ α • gravPotentialW1p Ω hbdd gGrav jVec - lamN) x i)
        =ᵐ[μ[Ω]] fun x ↦ continuousRep (hφP α) x * ∑ i : Fin d,
            W1p.gradient (ρ α • gN α - lamN) x i * W1p.value (vN i) x +
          ρ α * continuousRep (hφP α) x * gGrav * ∑ i : Fin d, jVec i * W1p.value (vN i) x := by
      filter_upwards [hga] with x hx
      have hs : (∑ i : Fin d, W1p.value (vN i) x * W1p.gradient
            (ρ α • gN α + ρ α • gravPotentialW1p Ω hbdd gGrav jVec - lamN) x i) =
          (∑ i : Fin d, W1p.gradient (ρ α • gN α - lamN) x i * W1p.value (vN i) x) +
          (ρ α * gGrav) * ∑ i : Fin d, jVec i * W1p.value (vN i) x := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := congrArg (fun v : E(d) ↦ v i) hx
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; rw [hi]; ring
      rw [hs]; ring
    exact (integral_congr_ae hae).trans (integral_add (integrable_cont_mul hbdd
      (continuousOn_continuousRep (hφP α)) (integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_val_grad (vN i) (ρ α • gN α - lamN) i).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _))) (hi_g α))
  exact (Finset.sum_congr rfl fun α _ ↦ hsplit α).trans ((Finset.sum_add_distrib).trans
    (congrArg (_ + ·) ((integral_finsetSum Finset.univ fun α _ ↦ hi_g α).symm.trans
      (integral_congr_ae (Eventually.of_forall fun _ ↦ by
        simp only [totalDensity_apply, Finset.sum_mul])))))

private theorem energy_phase_t3 {Ω : Opens E(d)} (hbdd : Bornology.IsBounded (Ω : Set E(d)))
    {ρ : Fin N → ℝ} (hρ_ne : ∀ α, ρ α ≠ 0) {m : Fin N → Fin N → ℝ}
    (hm_symm : ∀ α β, m α β = m β α) (δ gGrav : ℝ) (jVec : E(d)) (φD : Fin N → E(d) → ℝ)
    (hφD : ∀ α, AEStronglyMeasurable (φD α) μ[Ω]) (gN : Fin N → H1(Ω)) (lamN : H1(Ω)) :
    (∑ α : Fin N, ∫ x in (Ω : Set E(d)), (ρ α)⁻¹ * ∑ β : Fin N,
        regMobilityMatrix m δ (fun γ ↦ φD γ x) α β * ⟪W1p.gradient (gN β) x,
          W1p.gradient (ρ α • gN α + ρ α • gravPotentialW1p Ω hbdd gGrav jVec - lamN) x⟫_ℝ) =
      (∫ x in (Ω : Set E(d)), ∑ α : Fin N, ∑ β : Fin N,
        regMobilityMatrix m δ (fun γ ↦ φD γ x) α β *
          ⟪W1p.gradient (gN β) x, W1p.gradient (gN α) x⟫_ℝ) -
      (∫ x in (Ω : Set E(d)), ∑ α : Fin N, ∑ β : Fin N,
        (ρ α)⁻¹ * regMobilityMatrix m δ (fun γ ↦ φD γ x) α β *
          ⟪W1p.gradient (gN β) x, W1p.gradient lamN x⟫_ℝ) := by
  let gW := gravPotentialW1p Ω hbdd gGrav jVec
  have hgc : ∀ α : Fin N, (W1p.gradient (ρ α • gN α + ρ α • gW - lamN) : E(d) → E(d)) =ᵐ[μ[Ω]]
      fun x ↦ ρ α • W1p.gradient (gN α) x + (ρ α * gGrav) • jVec - W1p.gradient lamN x :=
    fun α ↦ by
      rw [W1p.gradient_sub, W1p.gradient_add]
      filter_upwards [Lp.coeFn_sub (W1p.gradient (ρ α • gN α) + W1p.gradient (ρ α • gW))
          (W1p.gradient lamN), Lp.coeFn_add (W1p.gradient (ρ α • gN α)) (W1p.gradient (ρ α • gW)),
        grad_smul_ae (ρ α) (gN α), grad_smul_ae (ρ α) gW,
        gradient_gravPotentialW1p_ae Ω hbdd gGrav jVec] with x h1 h2 h3 h4 h5
      simp only [Pi.sub_apply, Pi.add_apply] at h1 h2; rw [h1, h2, h3, h4, h5, smul_smul]
  rw [← integral_finsetSum Finset.univ fun α _ ↦ (integrable_finsetSum Finset.univ fun β _ ↦
    integrable_regMob_inner m δ φD hφD (gN β) (ρ α • gN α + ρ α • gW - lamN) α β).const_mul _]
  have hae : (fun x ↦ ∑ α, (ρ α)⁻¹ * ∑ β, regMobilityMatrix m δ (fun γ ↦ φD γ x) α β *
        ⟪W1p.gradient (gN β) x, W1p.gradient (ρ α • gN α + ρ α • gW - lamN) x⟫_ℝ) =ᵐ[μ[Ω]]
      fun x ↦ (∑ α, ∑ β, regMobilityMatrix m δ (fun γ ↦ φD γ x) α β *
          ⟪W1p.gradient (gN β) x, W1p.gradient (gN α) x⟫_ℝ) -
        (∑ α, ∑ β, (ρ α)⁻¹ * regMobilityMatrix m δ (fun γ ↦ φD γ x) α β *
          ⟪W1p.gradient (gN β) x, W1p.gradient lamN x⟫_ℝ) := by
    filter_upwards [ae_all_iff.2 hgc] with x hx
    have hg0 : ∑ α, ∑ β, regMobilityMatrix m δ (fun γ ↦ φD γ x) α β *
        ⟪W1p.gradient (gN β) x, gGrav • jVec⟫_ℝ = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun β _ ↦ by
        rw [← Finset.sum_mul, sum_regMobilityMatrix_col hm_symm, zero_mul]
    have hpt : ∀ α, (ρ α)⁻¹ * ∑ β, regMobilityMatrix m δ (fun γ ↦ φD γ x) α β *
          ⟪W1p.gradient (gN β) x, W1p.gradient (ρ α • gN α + ρ α • gW - lamN) x⟫_ℝ =
        (∑ β, regMobilityMatrix m δ (fun γ ↦ φD γ x) α β *
            ⟪W1p.gradient (gN β) x, W1p.gradient (gN α) x⟫_ℝ) +
        (∑ β, regMobilityMatrix m δ (fun γ ↦ φD γ x) α β *
            ⟪W1p.gradient (gN β) x, gGrav • jVec⟫_ℝ) -
        (∑ β, (ρ α)⁻¹ * regMobilityMatrix m δ (fun γ ↦ φD γ x) α β *
            ⟪W1p.gradient (gN β) x, W1p.gradient lamN x⟫_ℝ) := fun α ↦ by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [hx α, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]; have hρα := hρ_ne α; field_simp [hρα]
    rw [Finset.sum_congr rfl fun α _ ↦ hpt α, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hg0, add_zero]
  exact (integral_congr_ae hae).trans (integral_sub
    (integrable_finsetSum Finset.univ fun α _ ↦ integrable_finsetSum Finset.univ fun β _ ↦
      integrable_regMob_inner m δ φD hφD (gN β) (gN α) α β)
    (integrable_finsetSum Finset.univ fun α _ ↦ integrable_finsetSum Finset.univ fun β _ ↦
      ((integrable_regMob_inner m δ φD hφD (gN β) lamN α β).const_mul (ρ α)⁻¹).congr
        (Eventually.of_forall fun _ ↦ by ring)))

private theorem energy_chem_step {Ω : Opens E(d)} (hbdd : Bornology.IsBounded (Ω : Set E(d)))
    (ρ : Fin N → ℝ) {ψ₀ : (Fin N → ℝ) → ℝ} (hψ₀ : ContDiff ℝ 1 ψ₀) (ε₀ : ℝ)
    {κ : Fin N → Fin N → ℝ} (hκ_symm : ∀ α β, κ α β = κ β α) (τ : ℝ) (hτ_ne : τ ≠ 0)
    {φP φN : Fin N → H1(Ω)} (hφP : ∀ α, φP α ∈ h1ContinuousSubmodule Ω)
    (hφN : ∀ α, φN α ∈ h1ContinuousSubmodule Ω) (gN : Fin N → H1(Ω)) (lamN : H1(Ω))
    (hchem : ∀ α : Fin N, DiscreteChemEq Ω ρ ψ₀ ε₀ κ (fun β ↦ continuousRep (hφP β))
      (fun β ↦ continuousRep (hφN β)) φN gN lamN α (-discreteDeriv τ (φP α) (φN α))) :
    (-(∑ α : Fin N, ∫ x in (Ω : Set E(d)), ρ α * W1p.value (gN α) x *
          W1p.value (discreteDeriv τ (φP α) (φN α)) x)) +
      discreteDeriv τ (∫ x in (Ω : Set E(d)), ψ₀ (fun α ↦ continuousRep (hφP α) x))
        (∫ x in (Ω : Set E(d)), ψ₀ (fun α ↦ continuousRep (hφN α) x)) +
      (discreteDeriv τ
          (∫ x in (Ω : Set E(d)), gradientEnergy ε₀ κ (fun α ↦ W1p.gradient (φP α) x))
          (∫ x in (Ω : Set E(d)), gradientEnergy ε₀ κ (fun α ↦ W1p.gradient (φN α) x)) +
        numericalCapillaryDissipation Ω ε₀ κ τ φP φN) +
      (∑ α : Fin N, ∫ x in (Ω : Set E(d)),
        W1p.value lamN x * W1p.value (discreteDeriv τ (φP α) (φN α)) x) = 0 := by
  let φPC : Fin N → E(d) → ℝ := fun β ↦ continuousRep (hφP β)
  let φNC : Fin N → E(d) → ℝ := fun β ↦ continuousRep (hφN β)
  have hneg : ∀ α : Fin N, (-(∫ x in (Ω : Set E(d)), ρ α * W1p.value (gN α) x *
        W1p.value (discreteDeriv τ (φP α) (φN α)) x)) +
      (∫ x in (Ω : Set E(d)), timeAvgPartialPsi0 ψ₀ (fun β ↦ φPC β x) (fun β ↦ φNC β x) α *
        W1p.value (discreteDeriv τ (φP α) (φN α)) x) +
      (∫ x in (Ω : Set E(d)), ε₀ * ∑ β, κ α β * ⟪W1p.gradient (φN β) x,
        W1p.gradient (discreteDeriv τ (φP α) (φN α)) x⟫_ℝ) +
      (∫ x in (Ω : Set E(d)),
        W1p.value lamN x * W1p.value (discreteDeriv τ (φP α) (φN α)) x) = 0 := fun α ↦ by
    have h3 : (∫ x in (Ω : Set E(d)), ε₀ * ∑ β, κ α β * ⟪W1p.gradient (φN β) x,
          W1p.gradient (-discreteDeriv τ (φP α) (φN α)) x⟫_ℝ) =
        -(∫ x in (Ω : Set E(d)), ε₀ * ∑ β, κ α β * ⟪W1p.gradient (φN β) x,
          W1p.gradient (discreteDeriv τ (φP α) (φN α)) x⟫_ℝ) := by
      rw [← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_neg (discreteDeriv τ (φP α) (φN α)) ▸
        Lp.coeFn_neg (W1p.gradient (discreteDeriv τ (φP α) (φN α)))] with x hx
      simp only [Pi.neg_apply] at hx
      simp only [hx, inner_neg_right, mul_neg, Finset.sum_neg_distrib]
    have hc := hchem α
    rw [discreteChemEq_iff, integral_val_mul_neg (fun x ↦ ρ α * W1p.value (gN α) x),
      integral_val_mul_neg (fun x ↦ timeAvgPartialPsi0 ψ₀ (fun β ↦ φPC β x)
        (fun β ↦ φNC β x) α), h3, integral_val_mul_neg (fun x ↦ W1p.value lamN x)] at hc
    linarith
  have hbulk : (∑ α : Fin N, ∫ x in (Ω : Set E(d)), timeAvgPartialPsi0 ψ₀ (fun β ↦ φPC β x)
        (fun β ↦ φNC β x) α * W1p.value (discreteDeriv τ (φP α) (φN α)) x) =
      discreteDeriv τ (∫ x in (Ω : Set E(d)), ψ₀ (fun α ↦ φPC α x))
        (∫ x in (Ω : Set E(d)), ψ₀ (fun α ↦ φNC α x)) := by
    have hterm : ∀ α : Fin N, (∫ x in (Ω : Set E(d)), timeAvgPartialPsi0 ψ₀ (fun β ↦ φPC β x)
          (fun β ↦ φNC β x) α * W1p.value (discreteDeriv τ (φP α) (φN α)) x) =
        ∫ x in (Ω : Set E(d)), timeAvgPartialPsi0 ψ₀ (fun β ↦ φPC β x) (fun β ↦ φNC β x) α *
          discreteDeriv τ (φPC α x) (φNC α x) := fun α ↦ integral_congr_ae (by
      filter_upwards [val_dt_ae τ (φP α) (φN α), value_ae_eq_continuousRep (hφP α),
        value_ae_eq_continuousRep (hφN α)] with x h1 hP hN
      rw [h1, hP, hN, discreteDeriv_real]; ring)
    have hcP : ContinuousOn (fun x α ↦ φPC α x) (closure (Ω : Set E(d))) :=
      continuousOn_pi.2 fun α ↦ continuousOn_continuousRep (hφP α)
    have hcN : ContinuousOn (fun x α ↦ φNC α x) (closure (Ω : Set E(d))) :=
      continuousOn_pi.2 fun α ↦ continuousOn_continuousRep (hφN α)
    obtain ⟨MP, hMP⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hcP.norm
    obtain ⟨MN, hMN⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hcN.norm
    rw [Finset.sum_congr rfl fun α _ ↦ hterm α]
    exact setIntegral_sum_timeAvgPartialPsi0_mul_discreteDeriv hbdd hψ₀ (hcP.mono subset_closure)
      (hcN.mono subset_closure)
      ⟨MP, fun x hx ↦ by simpa [norm_norm] using hMP x (subset_closure hx)⟩
      ⟨MN, fun x hx ↦ by simpa [norm_norm] using hMN x (subset_closure hx)⟩ τ
  have hcap : (∑ α : Fin N, ∫ x in (Ω : Set E(d)), ε₀ * ∑ β, κ α β *
        ⟪W1p.gradient (φN β) x, W1p.gradient (discreteDeriv τ (φP α) (φN α)) x⟫_ℝ) =
      discreteDeriv τ
          (∫ x in (Ω : Set E(d)), gradientEnergy ε₀ κ (fun α ↦ W1p.gradient (φP α) x))
          (∫ x in (Ω : Set E(d)), gradientEnergy ε₀ κ (fun α ↦ W1p.gradient (φN α) x)) +
        numericalCapillaryDissipation Ω ε₀ κ τ φP φN := by
    let gN_f : E(d) → ℝ := fun x ↦ gradientEnergy ε₀ κ (fun α ↦ W1p.gradient (φN α) x)
    let gP_f : E(d) → ℝ := fun x ↦ gradientEnergy ε₀ κ (fun α ↦ W1p.gradient (φP α) x)
    rw [← integral_finsetSum Finset.univ fun α _ ↦ (integrable_finsetSum Finset.univ fun β _ ↦
      (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (W1p.gradient (φN β))
        (W1p.gradient (discreteDeriv τ (φP α) (φN α)))).const_mul (κ α β)).const_mul ε₀]
    have hae : (fun x ↦ ∑ α, ε₀ * ∑ β, κ α β * ⟪W1p.gradient (φN β) x,
          W1p.gradient (discreteDeriv τ (φP α) (φN α)) x⟫_ℝ) =ᵐ[μ[Ω]]
        fun x ↦ τ⁻¹ * (gN_f x - gP_f x) + (ε₀ * τ / 2) * ∑ α, ∑ β, κ α β *
          ⟪W1p.gradient (discreteDeriv τ (φP α) (φN α)) x,
            W1p.gradient (discreteDeriv τ (φP β) (φN β)) x⟫_ℝ := by
      filter_upwards [ae_all_iff.2 fun α ↦ grad_dt_ae τ (φP α) (φN α)] with x hx
      have hid := discreteDeriv_symm_quadratic_identity κ hκ_symm
        (fun α ↦ W1p.gradient (φP α) x) (fun α ↦ W1p.gradient (φN α) x) τ hτ_ne
      rw [show (∑ α, ε₀ * ∑ β, κ α β * ⟪W1p.gradient (φN β) x,
            W1p.gradient (discreteDeriv τ (φP α) (φN α)) x⟫_ℝ) = ε₀ * ∑ α, ∑ β, κ α β *
          ⟪W1p.gradient (φN β) x, τ⁻¹ • (W1p.gradient (φN α) x - W1p.gradient (φP α) x)⟫_ℝ from by
          rw [← Finset.mul_sum]; exact congrArg (ε₀ * ·) (Finset.sum_congr rfl fun α _ ↦
            Finset.sum_congr rfl fun β _ ↦ by rw [hx α]), hid,
        show (∑ α, ∑ β, κ α β * ⟪τ⁻¹ • (W1p.gradient (φN α) x - W1p.gradient (φP α) x),
            τ⁻¹ • (W1p.gradient (φN β) x - W1p.gradient (φP β) x)⟫_ℝ) = ∑ α, ∑ β, κ α β *
          ⟪W1p.gradient (discreteDeriv τ (φP α) (φN α)) x,
            W1p.gradient (discreteDeriv τ (φP β) (φN β)) x⟫_ℝ from
          Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [hx α, hx β]]
      simp only [gN_f, gP_f, gradientEnergy_apply]; field_simp [hτ_ne]
    have hiQ : ∀ (c : ℝ) (u : Fin N → H1(Ω)), Integrable (fun x ↦ c * ∑ α, ∑ β, κ α β *
        ⟪W1p.gradient (u α) x, W1p.gradient (u β) x⟫_ℝ) μ[Ω] := fun c u ↦
      (integrable_finsetSum Finset.univ fun α _ ↦ integrable_finsetSum Finset.univ fun β _ ↦
        (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (W1p.gradient (u α))
          (W1p.gradient (u β))).const_mul (κ α β)).const_mul c
    exact (integral_congr_ae hae).trans (integral_dt_split τ (by
      simpa only [gP_f, gradientEnergy_apply] using hiQ (ε₀ / 2) φP) (by
      simpa only [gN_f, gradientEnergy_apply] using hiQ (ε₀ / 2) φN)
      (hiQ (ε₀ * τ / 2) (fun α ↦ discreteDeriv τ (φP α) (φN α))))
  have hsum := Finset.sum_eq_zero (s := Finset.univ) fun α _ ↦ hneg α
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  rw [hbulk, hcap] at hsum; simpa only [φPC, φNC] using hsum

end PrivateHelpers

/-! ### Section 4: Conservation Laws, Discrete Energy Balance, and Saturation (Theorem 4.2) -/

section StructurePreservingTheorems

variable {d N nT : ℕ}

/-- Exact phase volume conservation across all discrete time levels. -/
theorem thm_phase_volume_conservation {Ω : Opens E(d)} (hfin : volume (Ω : Set E(d)) < ⊤)
    {Vh : Submodule ℝ H1(Ω)} (hVh_cont : Vh ≤ h1ContinuousSubmodule Ω)
    (hconst_mem : PDE.constW1p hfin 1 ∈ Vh) {Xh : Submodule ℝ H1V(Ω)} {ρ : Fin N → ℝ}
    {m : Fin N → Fin N → ℝ} {δ gGrav barLam : ℝ} {jVec : E(d)} {ψ₀ : (Fin N → ℝ) → ℝ}
    {ε₀ : ℝ} {κ : Fin N → Fin N → ℝ} {τ : Fin nT → ℝ} (hτ : ∀ n, 0 < τ n)
    {uStar : Fin nT → E(d) → E(d)} {νh : Fin nT → E(d) → ℝ}
    {φDagger2 : Fin nT → Fin N → E(d) → ℝ} {φh : Fin (nT + 1) → Fin N → H1(Ω)}
    {vh : Fin (nT + 1) → H1V(Ω)} {gh : Fin nT → Fin N → H1(Ω)} {lamh : Fin nT → H1(Ω)}
    (hsol : SolvesDiscreteScheme Ω Vh hVh_cont Xh ρ m δ gGrav barLam jVec ψ₀ ε₀ κ τ uStar νh
      φDagger2 φh vh gh lamh) (k : Fin (nT + 1)) (α : Fin N) :
    ∫ x in (Ω : Set E(d)), W1p.value (φh k α) x =
      ∫ x in (Ω : Set E(d)), W1p.value (φh 0 α) x := by
  obtain ⟨hφh, _, _, _, hstep⟩ := hsol
  have hone : ∀ n : Fin nT, ∫ x in (Ω : Set E(d)), W1p.value (φh n.succ α) x =
      ∫ x in (Ω : Set E(d)), W1p.value (φh n.castSucc α) x := fun n ↦ by
    have hph := (hstep n).2.1 α (PDE.constW1p hfin 1) hconst_mem; rw [discretePhaseEq_iff] at hph
    have hg0 : (W1p.gradient (PDE.constW1p hfin 1) : E(d) → E(d)) =ᵐ[μ[Ω]] 0 := by
      rw [PDE.gradient_constW1p hfin 1]; exact Lp.coeFn_zero E(d) 2 _
    have hc0 : ∫ x in (Ω : Set E(d)), continuousRep (hVh_cont (hφh n.castSucc α)) x *
        ∑ i : Fin d, W1p.value (vh n.succ i) x * W1p.gradient (PDE.constW1p hfin 1) x i = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [hg0] with x hx; rw [hx]; simp)
    have hd0 : ∫ x in (Ω : Set E(d)), (ρ α)⁻¹ * ∑ β : Fin N, regMobilityMatrix m δ
        (fun γ ↦ φDagger2 n γ x) α β * ⟪W1p.gradient (gh n β) x,
          W1p.gradient (PDE.constW1p hfin 1) x⟫_ℝ = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [hg0] with x hx; rw [hx]; simp)
    have hae : (fun x ↦ W1p.value (discreteDeriv (τ n) (φh n.castSucc α) (φh n.succ α)) x *
          W1p.value (PDE.constW1p hfin 1) x) =ᵐ[μ[Ω]]
        fun x ↦ (τ n)⁻¹ * (W1p.value (φh n.succ α) x - W1p.value (φh n.castSucc α) x) := by
      filter_upwards [val_dt_ae (τ n) (φh n.castSucc α) (φh n.succ α),
        PDE.value_constW1p_ae hfin 1] with x h1 h2; rw [h1, h2, mul_one]
    rw [hc0, hd0, sub_zero, add_zero, integral_congr_ae hae, integral_const_mul,
      integral_sub (integrable_val hfin _) (integrable_val hfin _)] at hph
    exact sub_eq_zero.mp ((mul_eq_zero.mp hph).resolve_left (inv_ne_zero (ne_of_gt (hτ n))))
  induction k using Fin.induction with | zero => rfl | succ n ih => exact (hone n).trans ih

/-- Exact phase mass conservation across all discrete time levels. -/
theorem thm_phase_mass_conservation {Ω : Opens E(d)} (hfin : volume (Ω : Set E(d)) < ⊤)
    {Vh : Submodule ℝ H1(Ω)} (hVh_cont : Vh ≤ h1ContinuousSubmodule Ω)
    (hconst_mem : PDE.constW1p hfin 1 ∈ Vh) {Xh : Submodule ℝ H1V(Ω)} {ρ : Fin N → ℝ}
    {m : Fin N → Fin N → ℝ} {δ gGrav barLam : ℝ} {jVec : E(d)} {ψ₀ : (Fin N → ℝ) → ℝ}
    {ε₀ : ℝ} {κ : Fin N → Fin N → ℝ} {τ : Fin nT → ℝ} (hτ : ∀ n, 0 < τ n)
    {uStar : Fin nT → E(d) → E(d)} {νh : Fin nT → E(d) → ℝ}
    {φDagger2 : Fin nT → Fin N → E(d) → ℝ} {φh : Fin (nT + 1) → Fin N → H1(Ω)}
    {vh : Fin (nT + 1) → H1V(Ω)} {gh : Fin nT → Fin N → H1(Ω)} {lamh : Fin nT → H1(Ω)}
    (hsol : SolvesDiscreteScheme Ω Vh hVh_cont Xh ρ m δ gGrav barLam jVec ψ₀ ε₀ κ τ uStar νh
      φDagger2 φh vh gh lamh) (k : Fin (nT + 1)) (α : Fin N) :
    ∫ x in (Ω : Set E(d)), partialDensity ρ (fun β ↦ W1p.value (φh k β) x) α =
      ∫ x in (Ω : Set E(d)), partialDensity ρ (fun β ↦ W1p.value (φh 0 β) x) α := by
  simp only [partialDensity_apply, integral_const_mul]
  rw [thm_phase_volume_conservation hfin hVh_cont hconst_mem hτ hsol k α]

/-- Exact total volume conservation across all discrete time levels. -/
theorem thm_total_volume_conservation {Ω : Opens E(d)} (hfin : volume (Ω : Set E(d)) < ⊤)
    {Vh : Submodule ℝ H1(Ω)} (hVh_cont : Vh ≤ h1ContinuousSubmodule Ω)
    (hconst_mem : PDE.constW1p hfin 1 ∈ Vh) {Xh : Submodule ℝ H1V(Ω)} {ρ : Fin N → ℝ}
    {m : Fin N → Fin N → ℝ} {δ gGrav barLam : ℝ} {jVec : E(d)} {ψ₀ : (Fin N → ℝ) → ℝ}
    {ε₀ : ℝ} {κ : Fin N → Fin N → ℝ} {τ : Fin nT → ℝ} (hτ : ∀ n, 0 < τ n)
    {uStar : Fin nT → E(d) → E(d)} {νh : Fin nT → E(d) → ℝ}
    {φDagger2 : Fin nT → Fin N → E(d) → ℝ} {φh : Fin (nT + 1) → Fin N → H1(Ω)}
    {vh : Fin (nT + 1) → H1V(Ω)} {gh : Fin nT → Fin N → H1(Ω)} {lamh : Fin nT → H1(Ω)}
    (hsol : SolvesDiscreteScheme Ω Vh hVh_cont Xh ρ m δ gGrav barLam jVec ψ₀ ε₀ κ τ uStar νh
      φDagger2 φh vh gh lamh) (k : Fin (nT + 1)) :
    ∫ x in (Ω : Set E(d)), (∑ α : Fin N, W1p.value (φh k α) x) =
      ∫ x in (Ω : Set E(d)), (∑ α : Fin N, W1p.value (φh 0 α) x) := by
  rw [integral_finsetSum Finset.univ fun α _ ↦ integrable_val hfin (φh k α),
    integral_finsetSum Finset.univ fun α _ ↦ integrable_val hfin (φh 0 α)]
  exact Finset.sum_congr rfl fun α _ ↦
    thm_phase_volume_conservation hfin hVh_cont hconst_mem hτ hsol k α

/-- Exact total mass conservation across all discrete time levels. -/
theorem thm_total_mass_conservation {Ω : Opens E(d)} (hfin : volume (Ω : Set E(d)) < ⊤)
    {Vh : Submodule ℝ H1(Ω)} (hVh_cont : Vh ≤ h1ContinuousSubmodule Ω)
    (hconst_mem : PDE.constW1p hfin 1 ∈ Vh) {Xh : Submodule ℝ H1V(Ω)} {ρ : Fin N → ℝ}
    {m : Fin N → Fin N → ℝ} {δ gGrav barLam : ℝ} {jVec : E(d)} {ψ₀ : (Fin N → ℝ) → ℝ}
    {ε₀ : ℝ} {κ : Fin N → Fin N → ℝ} {τ : Fin nT → ℝ} (hτ : ∀ n, 0 < τ n)
    {uStar : Fin nT → E(d) → E(d)} {νh : Fin nT → E(d) → ℝ}
    {φDagger2 : Fin nT → Fin N → E(d) → ℝ} {φh : Fin (nT + 1) → Fin N → H1(Ω)}
    {vh : Fin (nT + 1) → H1V(Ω)} {gh : Fin nT → Fin N → H1(Ω)} {lamh : Fin nT → H1(Ω)}
    (hsol : SolvesDiscreteScheme Ω Vh hVh_cont Xh ρ m δ gGrav barLam jVec ψ₀ ε₀ κ τ uStar νh
      φDagger2 φh vh gh lamh) (k : Fin (nT + 1)) :
    ∫ x in (Ω : Set E(d)), totalDensity ρ (fun α ↦ W1p.value (φh k α) x) =
      ∫ x in (Ω : Set E(d)), totalDensity ρ (fun α ↦ W1p.value (φh 0 α) x) := by
  simp only [totalDensity_apply]
  rw [integral_finsetSum Finset.univ fun α _ ↦ (integrable_val hfin (φh k α)).const_mul (ρ α),
    integral_finsetSum Finset.univ fun α _ ↦ (integrable_val hfin (φh 0 α)).const_mul (ρ α)]
  exact Finset.sum_congr rfl fun α _ ↦ by
    simpa [partialDensity_apply] using
      thm_phase_mass_conservation hfin hVh_cont hconst_mem hτ hsol k α

/-- Exact one-step discrete energy balance identity for the fully-discrete scheme. -/
theorem thm_discrete_energy_identity {Ω : Opens E(d)}
    (hbdd : Bornology.IsBounded (Ω : Set E(d))) {Vh : Submodule ℝ H1(Ω)}
    (hVh_cont : Vh ≤ h1ContinuousSubmodule Ω) {gGrav : ℝ} {jVec : E(d)}
    (hgrav_mem : gravPotentialW1p Ω hbdd gGrav jVec ∈ Vh) {Xh : Submodule ℝ H1V(Ω)}
    {ρ : Fin N → ℝ} (hρ_ne : ∀ α, ρ α ≠ 0) {m : Fin N → Fin N → ℝ}
    (hm_symm : ∀ α β, m α β = m β α) {δ barLam : ℝ} {ψ₀ : (Fin N → ℝ) → ℝ}
    (hψ₀ : ContDiff ℝ 1 ψ₀) {ε₀ : ℝ} {κ : Fin N → Fin N → ℝ} (hκ_symm : ∀ α β, κ α β = κ β α)
    {τ : Fin nT → ℝ} (hτ : ∀ n, 0 < τ n) {uStar : Fin nT → E(d) → E(d)}
    {νh : Fin nT → E(d) → ℝ} {φDagger2 : Fin nT → Fin N → E(d) → ℝ}
    (hφD_meas : ∀ n α, AEStronglyMeasurable (φDagger2 n α) μ[Ω])
    {φh : Fin (nT + 1) → Fin N → H1(Ω)} {vh : Fin (nT + 1) → H1V(Ω)} {gh : Fin nT → Fin N → H1(Ω)}
    {lamh : Fin nT → H1(Ω)} (hsol : SolvesDiscreteScheme Ω Vh hVh_cont Xh ρ m δ gGrav barLam jVec
      ψ₀ ε₀ κ τ uStar νh φDagger2 φh vh gh lamh) (n : Fin nT)
    (hφ_prev : ∀ α, φh n.castSucc α ∈ h1ContinuousSubmodule Ω)
    (hφ_next : ∀ α, φh n.succ α ∈ h1ContinuousSubmodule Ω) :
    discreteDeriv (τ n) (regTotalEnergy Ω ρ δ gGrav jVec ψ₀ ε₀ κ
          (fun α ↦ continuousRep (hφ_prev α)) (φh n.castSucc) (vh n.castSucc))
        (regTotalEnergy Ω ρ δ gGrav jVec ψ₀ ε₀ κ (fun α ↦ continuousRep (hφ_next α))
          (φh n.succ) (vh n.succ)) =
      -discreteDissipation Ω (νh n) barLam m δ (φDagger2 n) (vh n.succ) (gh n) -
        numericalKineticDissipation Ω ρ δ (τ n) (fun α ↦ continuousRep (hφ_prev α))
          (vh n.castSucc) (vh n.succ) -
        numericalCapillaryDissipation Ω ε₀ κ (τ n) (φh n.castSucc) (φh n.succ) := by
  obtain ⟨hφh, hvh, hgh, hlamh, hstep⟩ := hsol
  have hτ_ne : τ n ≠ 0 := ne_of_gt (hτ n)
  let hP : ∀ α, φh n.castSucc α ∈ h1ContinuousSubmodule Ω := fun α ↦ hVh_cont (hφh n.castSucc α)
  let hN : ∀ α, φh n.succ α ∈ h1ContinuousSubmodule Ω := fun α ↦ hVh_cont (hφh n.succ α)
  have hmom := (hstep n).1 (vh n.succ) (hvh n.succ)
  rw [discreteMomentumEq_iff, discreteSkewConv_self, add_zero,
    energy_kinetic_step hbdd ρ δ (τ n) hτ_ne hP hN (vh n.castSucc) (vh n.succ)] at hmom
  obtain ⟨hlam_mem, hlam_q⟩ := hlamh n
  let gW := gravPotentialW1p Ω hbdd gGrav jVec
  have hph : ∑ α : Fin N, ((∫ x in (Ω : Set E(d)), W1p.value (discreteDeriv (τ n)
          (φh n.castSucc α) (φh n.succ α)) x * W1p.value (ρ α • gh n α + ρ α • gW - lamh n) x) -
        (∫ x in (Ω : Set E(d)), continuousRep (hP α) x * ∑ i : Fin d, W1p.value (vh n.succ i) x *
          W1p.gradient (ρ α • gh n α + ρ α • gW - lamh n) x i) +
        (∫ x in (Ω : Set E(d)), (ρ α)⁻¹ * ∑ β : Fin N, regMobilityMatrix m δ
          (fun γ ↦ φDagger2 n γ x) α β * ⟪W1p.gradient (gh n β) x,
            W1p.gradient (ρ α • gh n α + ρ α • gW - lamh n) x⟫_ℝ)) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ (hstep n).2.1 α _ (Vh.sub_mem
      (Vh.add_mem (Vh.smul_mem (ρ α) (hgh n α)) (Vh.smul_mem (ρ α) hgrav_mem)) hlam_mem)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    energy_phase_t1 hbdd ρ gGrav jVec (τ n) (φh n.castSucc) (φh n.succ) (gh n) (lamh n),
    energy_phase_t2 hbdd ρ gGrav jVec hP (vh n.succ) (gh n) (lamh n),
    energy_phase_t3 hbdd hρ_ne hm_symm δ gGrav jVec (φDagger2 n) (hφD_meas n) (gh n) (lamh n)]
    at hph
  have hchem := energy_chem_step hbdd ρ hψ₀ ε₀ hκ_symm (τ n) hτ_ne hP hN (gh n) (lamh n)
    fun α ↦ (hstep n).2.2.1 α _ (Vh.neg_mem (by
      rw [discreteDeriv_def]
      exact Vh.smul_mem (τ n)⁻¹ (Vh.sub_mem (hφh n.succ α) (hφh n.castSucc α))))
  have hdiv := (hstep n).2.2.2 ⟨lamh n, hlam_mem⟩ hlam_q
  rw [discreteDivEq_iff, integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)] at hdiv
  have hdt_add : ∀ a1 a2 b1 b2 : ℝ, discreteDeriv (τ n) (a1 + b1) (a2 + b2) =
      discreteDeriv (τ n) a1 a2 + discreteDeriv (τ n) b1 b2 := fun _ _ _ _ ↦ by
    simp only [discreteDeriv_real]; ring
  simp only [regTotalEnergy_apply, discreteHelmholtzIntegral_apply, discreteDissipation_apply,
    hdt_add]
  linarith [hmom, hph, hchem, hdiv]

/-- Unconditional one-step discrete energy dissipation inequality for the scheme. -/
theorem thm_discrete_energy_dissipation {Ω : Opens E(d)}
    (hbdd : Bornology.IsBounded (Ω : Set E(d))) {Vh : Submodule ℝ H1(Ω)}
    (hVh_cont : Vh ≤ h1ContinuousSubmodule Ω) {gGrav : ℝ} {jVec : E(d)}
    (hgrav_mem : gravPotentialW1p Ω hbdd gGrav jVec ∈ Vh) {Xh : Submodule ℝ H1V(Ω)}
    {ρ : Fin N → ℝ} (hρ_pos : ∀ α, 0 < ρ α) {m : Fin N → Fin N → ℝ}
    (hm_symm : ∀ α β, m α β = m β α) {δ barLam : ℝ} (hδ : 0 < δ) {ψ₀ : (Fin N → ℝ) → ℝ}
    (hψ₀ : ContDiff ℝ 1 ψ₀) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {κ : Fin N → Fin N → ℝ}
    (hκ_symm : ∀ α β, κ α β = κ β α)
    (hκ_psd : ∀ u : Fin N → E(d), 0 ≤ ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪u α, u β⟫_ℝ)
    {τ : Fin nT → ℝ} (hτ : ∀ n, 0 < τ n) {uStar : Fin nT → E(d) → E(d)}
    {νh : Fin nT → E(d) → ℝ} {φDagger2 : Fin nT → Fin N → E(d) → ℝ}
    (hφD_meas : ∀ n α, AEStronglyMeasurable (φDagger2 n α) μ[Ω])
    {φh : Fin (nT + 1) → Fin N → H1(Ω)} {vh : Fin (nT + 1) → H1V(Ω)} {gh : Fin nT → Fin N → H1(Ω)}
    {lamh : Fin nT → H1(Ω)} (hsol : SolvesDiscreteScheme Ω Vh hVh_cont Xh ρ m δ gGrav barLam jVec
      ψ₀ ε₀ κ τ uStar νh φDagger2 φh vh gh lamh) (n : Fin nT)
    (hφ_prev : ∀ α, φh n.castSucc α ∈ h1ContinuousSubmodule Ω)
    (hφ_next : ∀ α, φh n.succ α ∈ h1ContinuousSubmodule Ω) :
    regTotalEnergy Ω ρ δ gGrav jVec ψ₀ ε₀ κ
        (fun α ↦ continuousRep (hφ_next α)) (φh n.succ) (vh n.succ) +
      τ n * discreteDissipation Ω (νh n) barLam m δ (φDagger2 n) (vh n.succ) (gh n) ≤
      regTotalEnergy Ω ρ δ gGrav jVec ψ₀ ε₀ κ
        (fun α ↦ continuousRep (hφ_prev α)) (φh n.castSucc) (vh n.castSucc) := by
  have hid := thm_discrete_energy_identity hbdd hVh_cont hgrav_mem (fun α ↦ ne_of_gt (hρ_pos α))
    hm_symm hψ₀ hκ_symm hτ hφD_meas hsol n hφ_prev hφ_next
  rw [discreteDeriv_real] at hid
  have hnk := numericalKineticDissipation_nonneg Ω (fun α ↦ (hρ_pos α).le) hδ.le (hτ n).le
    (fun α ↦ continuousRep (hφ_prev α)) (vh n.castSucc) (vh n.succ)
  have hnc := numericalCapillaryDissipation_nonneg Ω hε₀ (hτ n).le hκ_psd
    (φh n.castSucc) (φh n.succ)
  have hle : (regTotalEnergy Ω ρ δ gGrav jVec ψ₀ ε₀ κ (fun α ↦ continuousRep (hφ_next α))
          (φh n.succ) (vh n.succ) - regTotalEnergy Ω ρ δ gGrav jVec ψ₀ ε₀ κ
          (fun α ↦ continuousRep (hφ_prev α)) (φh n.castSucc) (vh n.castSucc)) / τ n ≤
      -discreteDissipation Ω (νh n) barLam m δ (φDagger2 n) (vh n.succ) (gh n) := by linarith
  have hmul := (div_le_iff₀ (hτ n)).mp hle; linarith

/-- Exact pointwise volume-saturation preservation across all discrete time levels. -/
theorem thm_saturation_preservation {Ω : Opens E(d)} (hbdd : Bornology.IsBounded (Ω : Set E(d)))
    {Vh : Submodule ℝ H1(Ω)} (hVh_cont : Vh ≤ h1ContinuousSubmodule Ω)
    (hconst_mem : PDE.constW1p hbdd.measure_lt_top 1 ∈ Vh) {Xh : Submodule ℝ H1V(Ω)}
    (hXh_ibp : ∀ w ∈ Xh, ∀ ψ ∈ Vh, (∫ x in (Ω : Set E(d)), PDE.sobolevDivL w x * W1p.value ψ x) +
      (∫ x in (Ω : Set E(d)), ∑ i : Fin d, W1p.value (w i) x * PDE.w1pPartialDerivL i ψ x) = 0)
    {ρ : Fin N → ℝ} {m : Fin N → Fin N → ℝ} {δ gGrav barLam : ℝ} {jVec : E(d)}
    {ψ₀ : (Fin N → ℝ) → ℝ} {ε₀ : ℝ} {κ : Fin N → Fin N → ℝ} {τ : Fin nT → ℝ} (hτ : ∀ n, 0 < τ n)
    {uStar : Fin nT → E(d) → E(d)} {νh : Fin nT → E(d) → ℝ} {φDagger2 : Fin nT → Fin N → E(d) → ℝ}
    (hφD_meas : ∀ n α, AEStronglyMeasurable (φDagger2 n α) μ[Ω])
    {φh : Fin (nT + 1) → Fin N → H1(Ω)} {vh : Fin (nT + 1) → H1V(Ω)} {gh : Fin nT → Fin N → H1(Ω)}
    {lamh : Fin nT → H1(Ω)} (hsol : SolvesDiscreteScheme Ω Vh hVh_cont Xh ρ m δ gGrav barLam jVec
      ψ₀ ε₀ κ τ uStar νh φDagger2 φh vh gh lamh)
    (hφ_cont : ∀ k α, φh k α ∈ h1ContinuousSubmodule Ω)
    (hsat0 : ∀ x ∈ (Ω : Set E(d)), ∑ α : Fin N, continuousRep (hφ_cont 0 α) x = 1)
    (k : Fin (nT + 1)) :
    ∀ x ∈ (Ω : Set E(d)), ∑ α : Fin N, continuousRep (hφ_cont k α) x = 1 := by
  have hfin : volume (Ω : Set E(d)) < ⊤ := hbdd.measure_lt_top
  have htotCons := thm_total_volume_conservation hfin hVh_cont hconst_mem hτ hsol
  obtain ⟨hφh, hvh, _, _, hstep⟩ := hsol
  have hval_ae : ∀ l : Fin (nT + 1),
      (W1p.value ((∑ α : Fin N, φh l α) - PDE.constW1p hfin 1) : E(d) → ℝ) =ᵐ[μ[Ω]]
        fun x ↦ (∑ α : Fin N, W1p.value (φh l α) x) - 1 := fun l ↦ by
    filter_upwards [W1p.value_sub_ae (∑ α : Fin N, φh l α) (PDE.constW1p hfin 1),
      W1p.value_finsetSum_ae Finset.univ (fun α ↦ φh l α), PDE.value_constW1p_ae hfin 1]
      with x h1 h2 h3; simp only [Pi.sub_apply] at h1; rw [h1, h2, h3]
  have htotVol : ∀ j : Fin (nT + 1),
      ∫ x in (Ω : Set E(d)), W1p.value ((∑ α : Fin N, φh j α) - PDE.constW1p hfin 1) x = 0 :=
    fun j ↦ by
      have : IsFiniteMeasure μ[Ω] := ⟨by simpa using hfin⟩
      rw [integral_congr_ae (hval_ae j), integral_sub (integrable_finsetSum Finset.univ fun α _ ↦
          integrable_val hfin (φh j α)) (integrable_const 1), htotCons j,
        ← integral_sub (integrable_finsetSum Finset.univ fun α _ ↦
          integrable_val hfin (φh 0 α)) (integrable_const 1), ← integral_congr_ae (hval_ae 0)]
      exact integral_eq_zero_of_ae (by
        filter_upwards [hval_ae 0, ae_all_iff.2 fun α ↦ value_ae_eq_continuousRep (hφ_cont 0 α),
          ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 hx
        simp only [Pi.zero_apply]
        rw [h1, Finset.sum_congr rfl (fun α _ ↦ h2 α), hsat0 x hx, sub_self])
  induction k using Fin.induction with
  | zero => exact hsat0
  | succ n ih =>
    let sN := (∑ α : Fin N, φh n.succ α) - PDE.constW1p hfin 1
    have hsV : sN ∈ Vh := Vh.sub_mem (Submodule.sum_mem Vh fun α _ ↦ hφh n.succ α) hconst_mem
    have hsQ : (⟨sN, hsV⟩ : Vh) ∈ zeroMeanScalarSubmodule Ω Vh :=
      (zeroMeanScalarSubmodule_mem_iff_of_measure_lt_top hfin Vh ⟨sN, hsV⟩).mpr (htotVol n.succ)
    have hph : ∑ α : Fin N, ((∫ x in (Ω : Set E(d)), W1p.value
            (discreteDeriv (τ n) (φh n.castSucc α) (φh n.succ α)) x * W1p.value sN x) -
          (∫ x in (Ω : Set E(d)), continuousRep (hVh_cont (hφh n.castSucc α)) x * ∑ i : Fin d,
            W1p.value (vh n.succ i) x * W1p.gradient sN x i) +
          (∫ x in (Ω : Set E(d)), (ρ α)⁻¹ * ∑ β : Fin N, regMobilityMatrix m δ
            (fun γ ↦ φDagger2 n γ x) α β * ⟪W1p.gradient (gh n β) x, W1p.gradient sN x⟫_ℝ)) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ (hstep n).2.1 α sN hsV
    have hdiv := (hstep n).2.2.2 ⟨sN, hsV⟩ hsQ; rw [discreteDivEq_iff] at hdiv
    have hmob : (∑ α : Fin N, ∫ x in (Ω : Set E(d)), (ρ α)⁻¹ * ∑ β : Fin N, regMobilityMatrix m δ
          (fun γ ↦ φDagger2 n γ x) α β * ⟪W1p.gradient (gh n β) x, W1p.gradient sN x⟫_ℝ) =
        ∫ x in (Ω : Set E(d)), ∑ α : Fin N, ∑ β : Fin N, (ρ α)⁻¹ * regMobilityMatrix m δ
          (fun γ ↦ φDagger2 n γ x) α β * ⟪W1p.gradient (gh n β) x, W1p.gradient sN x⟫_ℝ := by
      rw [← integral_finsetSum Finset.univ fun α _ ↦ (integrable_finsetSum Finset.univ fun β _ ↦
        integrable_regMob_inner m δ (φDagger2 n) (hφD_meas n) (gh n β) sN α β).const_mul (ρ α)⁻¹]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hconv : (∑ α : Fin N, ∫ x in (Ω : Set E(d)),
          continuousRep (hVh_cont (hφh n.castSucc α)) x *
            ∑ i : Fin d, W1p.value (vh n.succ i) x * W1p.gradient sN x i) =
        -∫ x in (Ω : Set E(d)), PDE.sobolevDivL (vh n.succ) x * W1p.value sN x := by
      rw [← integral_finsetSum Finset.univ fun α _ ↦
        integrable_cont_mul hbdd (continuousOn_continuousRep (hVh_cont (hφh n.castSucc α)))
          (integrable_finsetSum Finset.univ fun i _ ↦ integrable_val_grad (vh n.succ i) sN i)]
      have hae : (fun x ↦ ∑ α, continuousRep (hVh_cont (hφh n.castSucc α)) x *
            ∑ i, W1p.value (vh n.succ i) x * W1p.gradient sN x i) =ᵐ[μ[Ω]]
          fun x ↦ ∑ i, W1p.value (vh n.succ i) x * PDE.w1pPartialDerivL i sN x := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, ae_all_iff.2 fun i ↦
          PDE.w1pPartialDerivL_apply_ae i sN] with x hx hpx
        have hs1 : ∑ α, continuousRep (hVh_cont (hφh n.castSucc α)) x = 1 := by
          rw [Finset.sum_congr rfl fun α _ ↦ continuousRep_eqOn_of_ae_eq (hVh_cont (hφh _ α))
            ((continuousOn_continuousRep (hφ_cont _ α)).mono subset_closure)
            (value_ae_eq_continuousRep (hφ_cont _ α)) hx]
          exact ih x hx
        rw [← Finset.sum_mul, hs1, one_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hpx i, EuclideanSpace.inner_single_right]; simp
      rw [integral_congr_ae hae]; linarith [hXh_ibp (vh n.succ) (hvh n.succ) sN hsV]
    have hdt : (∑ α : Fin N, ∫ x in (Ω : Set E(d)), W1p.value
          (discreteDeriv (τ n) (φh n.castSucc α) (φh n.succ α)) x * W1p.value sN x) =
        (τ n)⁻¹ * ∫ x in (Ω : Set E(d)), (W1p.value sN x) ^ 2 := by
      rw [← integral_finsetSum Finset.univ fun α _ ↦
        integrable_val_mul (discreteDeriv (τ n) (φh n.castSucc α) (φh n.succ α)) sN]
      have hae : (fun x ↦ ∑ α, W1p.value (discreteDeriv (τ n) (φh n.castSucc α) (φh n.succ α)) x
            * W1p.value sN x) =ᵐ[μ[Ω]] fun x ↦ (τ n)⁻¹ * (W1p.value sN x) ^ 2 := by
        filter_upwards [ae_all_iff.2 fun α ↦ val_dt_ae (τ n) (φh n.castSucc α) (φh n.succ α),
          hval_ae n.succ, ae_all_iff.2 fun α ↦ value_ae_eq_continuousRep (hφ_cont n.castSucc α),
          ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3 hx
        have hp1 : ∑ α, W1p.value (φh n.castSucc α) x = 1 := by
          rw [Finset.sum_congr rfl fun α _ ↦ h3 α]; exact ih x hx
        rw [← Finset.sum_mul, Finset.sum_congr rfl fun α _ ↦ h1 α, ← Finset.mul_sum,
          Finset.sum_sub_distrib, hp1, h2]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hdt, hconv, hmob] at hph
    have hsq0 : (τ n)⁻¹ * ∫ x in (Ω : Set E(d)), (W1p.value sN x) ^ 2 = 0 := by linarith
    have hrep0 := continuousRep_eq_zero_of_integral_sq_eq_zero (hVh_cont hsV)
      ((mul_eq_zero.mp hsq0).resolve_left (inv_ne_zero (ne_of_gt (hτ n))))
    intro x hx
    have hsm : (∑ α : Fin N, φh n.succ α) ∈ h1ContinuousSubmodule Ω :=
      Submodule.sum_mem (h1ContinuousSubmodule Ω) fun α _ ↦ hφ_cont n.succ α
    have hsub := continuousRep_sub_apply hsm (constW1p_mem_h1ContinuousSubmodule hfin 1)
      (hVh_cont hsV) hx
    rw [continuousRep_finsetSum_apply Finset.univ (hφ_cont n.succ) hsm hx,
      continuousRep_constW1p_apply hfin 1 hx] at hsub
    linarith [hrep0 x hx]

/-- Bundled fully-discrete structure-preserving theorem at conforming-space generality: every
solution satisfies exact phase volume/mass conservation, total volume/mass conservation,
unconditional discrete energy dissipation, and pointwise volume-saturation preservation. -/
theorem thm_discreten_stable {Ω : Opens E(d)} (hbdd : Bornology.IsBounded (Ω : Set E(d)))
    {Vh : Submodule ℝ H1(Ω)} (hVh_cont : Vh ≤ h1ContinuousSubmodule Ω)
    (hconst_mem : PDE.constW1p hbdd.measure_lt_top 1 ∈ Vh) {gGrav : ℝ} {jVec : E(d)}
    (hgrav_mem : gravPotentialW1p Ω hbdd gGrav jVec ∈ Vh) {Xh : Submodule ℝ H1V(Ω)}
    (hXh_ibp : ∀ w ∈ Xh, ∀ ψ ∈ Vh, (∫ x in (Ω : Set E(d)), PDE.sobolevDivL w x * W1p.value ψ x) +
      (∫ x in (Ω : Set E(d)), ∑ i : Fin d, W1p.value (w i) x * PDE.w1pPartialDerivL i ψ x) = 0)
    {ρ : Fin N → ℝ} (hρ_pos : ∀ α, 0 < ρ α) {m : Fin N → Fin N → ℝ}
    (hm_symm : ∀ α β, m α β = m β α) {δ barLam : ℝ} (hδ : 0 < δ) {ψ₀ : (Fin N → ℝ) → ℝ}
    (hψ₀ : ContDiff ℝ 1 ψ₀) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {κ : Fin N → Fin N → ℝ}
    (hκ_symm : ∀ α β, κ α β = κ β α)
    (hκ_psd : ∀ u : Fin N → E(d), 0 ≤ ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪u α, u β⟫_ℝ)
    {τ : Fin nT → ℝ} (hτ : ∀ n, 0 < τ n) {uStar : Fin nT → E(d) → E(d)} {νh : Fin nT → E(d) → ℝ}
    {φDagger2 : Fin nT → Fin N → E(d) → ℝ}
    (hφD_meas : ∀ n α, AEStronglyMeasurable (φDagger2 n α) μ[Ω])
    {φh : Fin (nT + 1) → Fin N → H1(Ω)} {vh : Fin (nT + 1) → H1V(Ω)} {gh : Fin nT → Fin N → H1(Ω)}
    {lamh : Fin nT → H1(Ω)}
    (hsol : SolvesDiscreteScheme Ω Vh hVh_cont Xh ρ m δ gGrav barLam jVec
      ψ₀ ε₀ κ τ uStar νh φDagger2 φh vh gh lamh)
    (hφ_cont : ∀ k α, φh k α ∈ h1ContinuousSubmodule Ω) :
    (∀ (k : Fin (nT + 1)) (α : Fin N),
      ∫ x in (Ω : Set E(d)), W1p.value (φh k α) x = ∫ x in (Ω : Set E(d)), W1p.value (φh 0 α) x) ∧
    (∀ (k : Fin (nT + 1)) (α : Fin N),
      ∫ x in (Ω : Set E(d)), partialDensity ρ (fun β ↦ W1p.value (φh k β) x) α =
        ∫ x in (Ω : Set E(d)), partialDensity ρ (fun β ↦ W1p.value (φh 0 β) x) α) ∧
    (∀ k : Fin (nT + 1), ∫ x in (Ω : Set E(d)), (∑ α : Fin N, W1p.value (φh k α) x) =
      ∫ x in (Ω : Set E(d)), (∑ α : Fin N, W1p.value (φh 0 α) x)) ∧
    (∀ k : Fin (nT + 1), ∫ x in (Ω : Set E(d)), totalDensity ρ (fun α ↦ W1p.value (φh k α) x) =
      ∫ x in (Ω : Set E(d)), totalDensity ρ (fun α ↦ W1p.value (φh 0 α) x)) ∧
    (∀ n : Fin nT, regTotalEnergy Ω ρ δ gGrav jVec ψ₀ ε₀ κ
          (fun α ↦ continuousRep (hφ_cont n.succ α)) (φh n.succ) (vh n.succ) +
        τ n * discreteDissipation Ω (νh n) barLam m δ (φDagger2 n) (vh n.succ) (gh n) ≤
        regTotalEnergy Ω ρ δ gGrav jVec ψ₀ ε₀ κ
          (fun α ↦ continuousRep (hφ_cont n.castSucc α)) (φh n.castSucc) (vh n.castSucc)) ∧
    ((∀ x ∈ (Ω : Set E(d)), ∑ α : Fin N, continuousRep (hφ_cont 0 α) x = 1) →
      ∀ (k : Fin (nT + 1)), ∀ x ∈ (Ω : Set E(d)),
        ∑ α : Fin N, continuousRep (hφ_cont k α) x = 1) :=
  ⟨fun k α ↦ thm_phase_volume_conservation hbdd.measure_lt_top hVh_cont hconst_mem hτ hsol k α,
   fun k α ↦ thm_phase_mass_conservation hbdd.measure_lt_top hVh_cont hconst_mem hτ hsol k α,
   fun k ↦ thm_total_volume_conservation hbdd.measure_lt_top hVh_cont hconst_mem hτ hsol k,
   fun k ↦ thm_total_mass_conservation hbdd.measure_lt_top hVh_cont hconst_mem hτ hsol k,
   fun n ↦ thm_discrete_energy_dissipation hbdd hVh_cont hgrav_mem hρ_pos hm_symm hδ hψ₀ hε₀
     hκ_symm hκ_psd hτ hφD_meas hsol n (hφ_cont n.castSucc) (hφ_cont n.succ),
   fun hsat0 k ↦ thm_saturation_preservation hbdd hVh_cont hconst_mem hXh_ibp hτ hφD_meas
     hsol hφ_cont hsat0 k⟩

/-- Specialization of `thm_discreten_stable` directly to the `P₁/P₂` Lagrange finite element
spaces `Vh = lagrangeSpace Ω cells 1` and `Xh = smoothDomainZeroNormalSubmodule hd hΩ ρDom cells`
on a smooth bounded domain `Ω ⊆ ℝ^d` (`d ≥ 2`). -/
theorem thm_discreten_stable_lagrangeP1P2 (hd : 2 ≤ d) {Ω : Opens E(d)}
    (hΩ : PDE.IsSmoothBoundedDomain (Ω : Set E(d))) {ρDom : E(d) → ℝ}
    (hρDom_cd : ContDiff ℝ ∞ ρDom) (hρDom_pos : ∀ x ∈ (Ω : Set E(d)), 0 < ρDom x)
    (hρDom_zero : ∀ x ∈ frontier (Ω : Set E(d)), ρDom x = 0)
    (hρDom_norm : ∀ x ∈ frontier (Ω : Set E(d)), ‖gradient ρDom x‖ = 1) (cells : Set (Set E(d)))
    {ρ : Fin N → ℝ} (hρ_pos : ∀ α, 0 < ρ α) {m : Fin N → Fin N → ℝ}
    (hm_symm : ∀ α β, m α β = m β α) {δ gGrav barLam : ℝ} (hδ : 0 < δ) {jVec : E(d)}
    {ψ₀ : (Fin N → ℝ) → ℝ} (hψ₀ : ContDiff ℝ 1 ψ₀) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {κ : Fin N → Fin N → ℝ} (hκ_symm : ∀ α β, κ α β = κ β α)
    (hκ_psd : ∀ u : Fin N → E(d), 0 ≤ ∑ α : Fin N, ∑ β : Fin N, κ α β * ⟪u α, u β⟫_ℝ)
    {τ : Fin nT → ℝ} (hτ : ∀ n, 0 < τ n) {uStar : Fin nT → E(d) → E(d)} {νh : Fin nT → E(d) → ℝ}
    {φDagger2 : Fin nT → Fin N → E(d) → ℝ}
    (hφD_meas : ∀ n α, AEStronglyMeasurable (φDagger2 n α) μ[Ω])
    {φh : Fin (nT + 1) → Fin N → H1(Ω)} {vh : Fin (nT + 1) → H1V(Ω)} {gh : Fin nT → Fin N → H1(Ω)}
    {lamh : Fin nT → H1(Ω)} (hsol : SolvesDiscreteScheme Ω (lagrangeSpace Ω cells 1)
      (lagrangeSpace_le_h1ContinuousSubmodule Ω cells 1)
      (smoothDomainZeroNormalSubmodule hd hΩ ρDom cells)
      ρ m δ gGrav barLam jVec ψ₀ ε₀ κ τ uStar νh φDagger2 φh vh gh lamh)
    (hφ_cont : ∀ k α, φh k α ∈ h1ContinuousSubmodule Ω) :
    (∀ (k : Fin (nT + 1)) (α : Fin N),
      ∫ x in (Ω : Set E(d)), W1p.value (φh k α) x = ∫ x in (Ω : Set E(d)), W1p.value (φh 0 α) x) ∧
    (∀ (k : Fin (nT + 1)) (α : Fin N),
      ∫ x in (Ω : Set E(d)), partialDensity ρ (fun β ↦ W1p.value (φh k β) x) α =
        ∫ x in (Ω : Set E(d)), partialDensity ρ (fun β ↦ W1p.value (φh 0 β) x) α) ∧
    (∀ k : Fin (nT + 1), ∫ x in (Ω : Set E(d)), (∑ α : Fin N, W1p.value (φh k α) x) =
      ∫ x in (Ω : Set E(d)), (∑ α : Fin N, W1p.value (φh 0 α) x)) ∧
    (∀ k : Fin (nT + 1), ∫ x in (Ω : Set E(d)), totalDensity ρ (fun α ↦ W1p.value (φh k α) x) =
      ∫ x in (Ω : Set E(d)), totalDensity ρ (fun α ↦ W1p.value (φh 0 α) x)) ∧
    (∀ n : Fin nT, regTotalEnergy Ω ρ δ gGrav jVec ψ₀ ε₀ κ
          (fun α ↦ continuousRep (hφ_cont n.succ α)) (φh n.succ) (vh n.succ) +
        τ n * discreteDissipation Ω (νh n) barLam m δ (φDagger2 n) (vh n.succ) (gh n) ≤
        regTotalEnergy Ω ρ δ gGrav jVec ψ₀ ε₀ κ
          (fun α ↦ continuousRep (hφ_cont n.castSucc α)) (φh n.castSucc) (vh n.castSucc)) ∧
    ((∀ x ∈ (Ω : Set E(d)), ∑ α : Fin N, continuousRep (hφ_cont 0 α) x = 1) →
      ∀ (k : Fin (nT + 1)), ∀ x ∈ (Ω : Set E(d)),
        ∑ α : Fin N, continuousRep (hφ_cont k α) x = 1) :=
  thm_discreten_stable hΩ.isBounded (lagrangeSpace_le_h1ContinuousSubmodule Ω cells 1)
    (constW1p_mem_lagrangeSpace hΩ.isBounded.measure_lt_top cells 1 1)
    (gravPotentialW1p_mem_of_coordW1p_mem hΩ.isBounded
      (fun i ↦ coordW1p_mem_lagrangeSpace hΩ.isBounded cells le_rfl i) gGrav jVec)
    (fun _ hw ψ _ ↦ ibp_zeroNormalFlux_smoothDomainZeroNormalSubmodule hd hΩ hρDom_cd
      hρDom_pos hρDom_zero hρDom_norm hw ψ)
    hρ_pos hm_symm hδ hψ₀ hε₀ hκ_symm hκ_psd hτ hφD_meas hsol hφ_cont

end StructurePreservingTheorems

end Papers.arxiv_2606_12256
