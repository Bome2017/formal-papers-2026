/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Critical coupling thresholds for tilted Kuramoto-Vicsek models with
   a confining potential", arXiv:2603.18185 (v1), https://arxiv.org/abs/2603.18185. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2603_18185.CircleHarmonics
public import Papers.arxiv_2603_18185.EigenvalueBranch
public import Papers.arxiv_2603_18185.LinearisedOperator
public import Papers.arxiv_2603_18185.LinearisedPerturbation
public import Papers.arxiv_2603_18185.Model
public import Papers.arxiv_2603_18185.StationaryBranch
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.Circle.Derivative
import TauCeti.Analysis.Sobolev.Circle.Multiplier

/-!
# Homogeneous PDE Gâteaux Linearisations Around the Stationary Branch `ρ_h` (`h ≠ 0`)

Rigorous Gâteaux directional linearisations of the nonlinear, nonlocal Fokker–Planck PDE operator
`fpOperator` around the stationary branch `ρ_h = branchDensity` in the spatially homogeneous
fully normalised setting (Section 4.2, `eq:Lh-operator`) of Bertoli, Goddard, and Pavliotis
(`arXiv:2603.18185v1`), under standard Lean axioms. Spatially extended `eq:Lh-spatial`
linearisations are in `SpatialBranchPDEBridges.lean`.

## Main declarations

* `Papers.«arxiv-2603.18185».hasDerivAt_branchDensity_theta`,
  `hasDerivAt_deriv_branchDensity_theta`, `hasDerivAt_fpOperator_affine`,
  `circleSobolev3_hasDerivAt2`: stationary-branch `θ`-derivatives, general affine Gâteaux bridge
  for `fpOperator`, and classical `C²` regularity of `CircleSobolev 3 ℂ`.
* `Papers.«arxiv-2603.18185».exists_circleSobolev3_of_eigenpair_homogLinearisedOp`,
  `exists_circleSobolev3_eigenvecBranchℂ`: elliptic `H² → H³` regularity lifting eigenpairs of
  `homogLinearisedOp` (and specifically `eigenvecBranchℂ`) to `CircleSobolev 3 ℂ`.
* `Papers.«arxiv-2603.18185».normalisationFactor_full_branch_add`,
  `alignmentInteraction_full_branch_add`, `hasDerivAt_fpOperator_branch_homog`: exact affine
  interaction law on mean-zero perturbations around `ρ_h` and Gâteaux linearisation of
  `fpOperator` (`alignmentInteraction .full R`) onto `∂_t η - L_h η` (`eq:Lh-operator`).
* `Papers.«arxiv-2603.18185».hasDerivAt_fpOperator_branch_homog_mode`,
  `fpOperator_branch_homog_linearised_zero_of_eigenpair`,
  `fpOperator_branch_homog_linearised_zero_eigenvecBranch`: decoupling onto `homogLinearisedOp`
  and vanishing of the Gâteaux derivative on eigenpairs (including `eigenvecBranchℂ` at `h ≠ 0`).
* `Papers.«arxiv-2603.18185».nonvacuity_fpOperator_branch_homog_mode`,
  `nonvacuity_fpOperator_branch_homog_eigenvecBranch`: concrete non-vacuity witnesses at
  `(v₀, F, Γ, R, γ₀) = (1, 1, 1, 1, 2)` and `h ≠ 0`.

## Source correspondence

* `main_draft.tex` (lines 634–639), `arXiv:2603.18185v1`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter TauCeti
open scoped Topology RealInnerProductSpace ContDiff

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosBranchPDE : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Part 1: Stationary branch regularity, common Gâteaux lemma, and `H² → H³` elliptic lift -/

/-- Exact first derivative in `θ` of the real stationary branch `branchDensity`. -/
theorem hasDerivAt_branchDensity_theta (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ h γ θ : ℝ) :
    let rc : ℕ → ℝ := fun _ ↦ branchCosMoment F hF hΓ κ γ₀ h γ
    let rs : ℕ → ℝ := fun _ ↦ branchSinMoment F hF hΓ κ γ₀ h γ
    let b := homogDrift F h γ κ 1 (fun _ ↦ 1) rc rs
    let Z : ℝ := ∫ φ in (0 : ℝ)..(2 * π),
      selfConsistKernel Γ (homogPotential F h γ κ 1 (fun _ ↦ 1) rc rs) φ
    HasDerivAt (fun φ : ℝ ↦ branchDensity F hF hΓ κ γ₀ h γ (φ : AddCircle (2 * π)))
      (Z⁻¹ * (Γ⁻¹ * b θ *
        selfConsistKernel Γ (homogPotential F h γ κ 1 (fun _ ↦ 1) rc rs) θ +
        (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1))) θ := by
  let rc : ℕ → ℝ := fun _ ↦ branchCosMoment F hF hΓ κ γ₀ h γ
  let rs : ℕ → ℝ := fun _ ↦ branchSinMoment F hF hΓ κ γ₀ h γ
  let Z : ℝ := ∫ φ in (0 : ℝ)..(2 * π),
    selfConsistKernel Γ (homogPotential F h γ κ 1 (fun _ ↦ 1) rc rs) φ
  exact ((hasDerivAt_selfConsistKernel F h γ κ Γ 1 (fun _ ↦ 1) rc rs θ).const_mul
    Z⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun φ ↦ (branchDensity_coe F hF hΓ κ γ₀ h γ φ).symm)

/-- Exact second derivative in `θ` of the real stationary branch `branchDensity`. -/
theorem hasDerivAt_deriv_branchDensity_theta (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ h γ θ : ℝ) :
    let rc : ℕ → ℝ := fun _ ↦ branchCosMoment F hF hΓ κ γ₀ h γ
    let rs : ℕ → ℝ := fun _ ↦ branchSinMoment F hF hΓ κ γ₀ h γ
    let K : ℝ → ℝ := selfConsistKernel Γ (homogPotential F h γ κ 1 (fun _ ↦ 1) rc rs)
    let Z : ℝ := ∫ φ in (0 : ℝ)..(2 * π), K φ
    let b := homogDrift F h γ κ 1 (fun _ ↦ 1) rc rs
    let b' := homogDriftDeriv h γ κ 1 (fun _ ↦ 1) rc rs
    HasDerivAt
      (deriv fun φ : ℝ ↦ branchDensity F hF hΓ κ γ₀ h γ (φ : AddCircle (2 * π)))
      (Z⁻¹ * (Γ⁻¹ * (b' θ * K θ +
        b θ * (Γ⁻¹ * b θ * K θ + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1))))) θ := by
  let rc : ℕ → ℝ := fun _ ↦ branchCosMoment F hF hΓ κ γ₀ h γ
  let rs : ℕ → ℝ := fun _ ↦ branchSinMoment F hF hΓ κ γ₀ h γ
  let K : ℝ → ℝ := selfConsistKernel Γ (homogPotential F h γ κ 1 (fun _ ↦ 1) rc rs)
  let Z : ℝ := ∫ φ in (0 : ℝ)..(2 * π), K φ
  let b := homogDrift F h γ κ 1 (fun _ ↦ 1) rc rs
  rw [show deriv (fun φ : ℝ ↦ branchDensity F hF hΓ κ γ₀ h γ (φ : AddCircle (2 * π))) =
      fun φ : ℝ ↦ Z⁻¹ * (Γ⁻¹ * b φ * K φ + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1)) from
    funext fun φ ↦ (hasDerivAt_branchDensity_theta F hF hΓ κ γ₀ h γ φ).deriv]
  exact ((((hasDerivAt_homogDrift F h γ κ 1 (fun _ ↦ 1) rc rs θ).const_mul Γ⁻¹).mul
    (hasDerivAt_selfConsistKernel F h γ κ Γ 1 (fun _ ↦ 1) rc rs θ)).add_const _ |>.const_mul
      Z⁻¹).congr_deriv (by ring)

/-- General affine Gâteaux directional derivative of `fpOperator` around a `C²` stationary
angular profile `ρ₀` when the alignment operator `Iop` satisfies an exact affine identity
`Iop (ρ₀ + ε η) = I₀ + ε I₁`. -/
theorem hasDerivAt_fpOperator_affine
    (v₀ F h γ Γ : ℝ)
    (Iop : (EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ) →
      EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (ρ₀ : C(AddCircle (2 * π), ℝ))
    (η : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (I₀ I₁ : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (hρ₀_d1 : ∀ φ : ℝ, DifferentiableAt ℝ (fun ψ : ℝ ↦ ρ₀ (ψ : AddCircle (2 * π))) φ)
    (hρ₀_d2 : DifferentiableAt ℝ (deriv fun ψ : ℝ ↦ ρ₀ (ψ : AddCircle (2 * π))) θ)
    (hI₀ : DifferentiableAt ℝ I₀ θ) (hI₁ : DifferentiableAt ℝ I₁ θ)
    (hI_aff : ∀ (ε φ : ℝ),
      Iop (fun y ψ ↦ ρ₀ ψ + ε * η t y ψ) x (φ : AddCircle (2 * π)) = I₀ φ + ε * I₁ φ)
    (hη_t : DifferentiableAt ℝ (fun s ↦ η s x (θ : AddCircle (2 * π))) t)
    (hη_x : DifferentiableAt ℝ (fun y ↦ η t y (θ : AddCircle (2 * π))) x)
    (hη_θ1 : ∀ φ : ℝ, DifferentiableAt ℝ (fun ψ : ℝ ↦ η t x (ψ : AddCircle (2 * π))) φ)
    (hη_θ2 : DifferentiableAt ℝ
      (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ η t x (ψ : AddCircle (2 * π))) φ) θ) :
    HasDerivAt
      (fun ε : ℝ ↦ fpOperator v₀ F h γ Γ Iop (fun s y ψ ↦ ρ₀ ψ + ε * η s y ψ) t x θ)
      (deriv (fun s ↦ η s x (θ : AddCircle (2 * π))) t +
        fderiv ℝ (fun y ↦ η t y (θ : AddCircle (2 * π))) x (posDrift v₀ θ) +
        deriv (fun φ : ℝ ↦
          (F - h * Real.sin φ - γ * I₀ φ) * η t x (φ : AddCircle (2 * π)) -
            γ * ρ₀ (φ : AddCircle (2 * π)) * I₁ φ) θ -
        Γ * deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ η t x (ψ : AddCircle (2 * π))) φ) θ)
      0 := by
  let b : ℝ → ℝ := fun φ ↦ F - h * Real.sin φ - γ * I₀ φ
  let g₀ : ℝ → ℝ := fun φ ↦ ρ₀ (φ : AddCircle (2 * π))
  let u₀ : ℝ → ℝ := fun φ ↦ η t x (φ : AddCircle (2 * π))
  have hb_diff : DifferentiableAt ℝ b θ :=
    ((differentiableAt_const F).sub (Real.differentiableAt_sin.const_mul h)).sub (hI₀.const_mul γ)
  let f₀ : ℝ → ℝ := fun φ ↦ b φ * g₀ φ
  let f₁ : ℝ → ℝ := fun φ ↦ b φ * u₀ φ - γ * g₀ φ * I₁ φ
  let f₂ : ℝ → ℝ := fun φ ↦ -γ * I₁ φ * u₀ φ
  have hf₀_diff : DifferentiableAt ℝ f₀ θ := hb_diff.mul (hρ₀_d1 θ)
  have hf₁_diff : DifferentiableAt ℝ f₁ θ :=
    (hb_diff.mul (hη_θ1 θ)).sub (((hρ₀_d1 θ).const_mul γ).mul hI₁)
  have hf₂_diff : DifferentiableAt ℝ f₂ θ := (hI₁.const_mul (-γ)).mul (hη_θ1 θ)
  let c_t : ℝ := deriv (fun s ↦ η s x (θ : AddCircle (2 * π))) t
  let c_x : ℝ := fderiv ℝ (fun y ↦ η t y (θ : AddCircle (2 * π))) x (posDrift v₀ θ)
  have hfp_eq (ε : ℝ) :
      fpOperator v₀ F h γ Γ Iop (fun s y ψ ↦ ρ₀ ψ + ε * η s y ψ) t x θ =
        (ε * c_t) + (ε * c_x) + (deriv f₀ θ + ε * deriv f₁ θ + ε ^ 2 * deriv f₂ θ) -
          Γ * (deriv (deriv g₀) θ + ε * deriv (deriv u₀) θ) := by
    rw [fpOperator_def]
    have ht_eq : deriv (fun s ↦ ρ₀ (θ : AddCircle (2 * π)) + ε * η s x (θ : AddCircle (2 * π))) t =
        ε * c_t :=
      ((hη_t.hasDerivAt.const_mul ε).const_add (ρ₀ (θ : AddCircle (2 * π)))).deriv
    have hx_eq :
        fderiv ℝ (fun y ↦ ρ₀ (θ : AddCircle (2 * π)) + ε * η t y (θ : AddCircle (2 * π))) x
          (posDrift v₀ θ) = ε * c_x := by
      have hfd : HasFDerivAt
          (fun y ↦ ρ₀ (θ : AddCircle (2 * π)) + ε * η t y (θ : AddCircle (2 * π)))
          (ε • fderiv ℝ (fun y ↦ η t y (θ : AddCircle (2 * π))) x) x := by
        simpa [smul_eq_mul] using
          (hη_x.hasFDerivAt.const_smul ε).const_add (ρ₀ (θ : AddCircle (2 * π)))
      rw [hfd.fderiv, smul_apply, smul_eq_mul]
    have hflux_eq : deriv (fun φ : ℝ ↦
          (F - h * Real.sin φ - γ * Iop (fun y ψ ↦ ρ₀ ψ + ε * η t y ψ) x (φ : AddCircle (2 * π))) *
            (ρ₀ (φ : AddCircle (2 * π)) + ε * η t x (φ : AddCircle (2 * π)))) θ =
        deriv f₀ θ + ε * deriv f₁ θ + ε ^ 2 * deriv f₂ θ := by
      rw [show (fun φ : ℝ ↦
          (F - h * Real.sin φ - γ * Iop (fun y ψ ↦ ρ₀ ψ + ε * η t y ψ) x (φ : AddCircle (2 * π))) *
            (ρ₀ (φ : AddCircle (2 * π)) + ε * η t x (φ : AddCircle (2 * π)))) =
          fun φ ↦ f₀ φ + ε * f₁ φ + ε ^ 2 * f₂ φ from
        funext fun φ ↦ by rw [hI_aff ε φ]; dsimp only [f₀, f₁, f₂, b, g₀, u₀]; ring]
      exact (((hf₀_diff.hasDerivAt.add (hf₁_diff.hasDerivAt.const_mul ε)).add
        (hf₂_diff.hasDerivAt.const_mul (ε ^ 2))).congr_deriv (by ring)).deriv
    have hd2_eq : deriv (fun φ : ℝ ↦
          deriv (fun ψ : ℝ ↦ ρ₀ (ψ : AddCircle (2 * π)) + ε * η t x (ψ : AddCircle (2 * π))) φ) θ =
        deriv (deriv g₀) θ + ε * deriv (deriv u₀) θ := by
      rw [show (fun φ : ℝ ↦
          deriv (fun ψ : ℝ ↦ ρ₀ (ψ : AddCircle (2 * π)) + ε * η t x (ψ : AddCircle (2 * π))) φ) =
          fun φ ↦ deriv g₀ φ + ε * deriv u₀ φ from funext fun φ ↦
        (((hρ₀_d1 φ).hasDerivAt.add ((hη_θ1 φ).hasDerivAt.const_mul ε)).congr_deriv
          (by ring)).deriv]
      exact ((hρ₀_d2.hasDerivAt.add (hη_θ2.hasDerivAt.const_mul ε)).congr_deriv (by ring)).deriv
    rw [ht_eq, hx_eq, hflux_eq, hd2_eq]
  simp_rw [hfp_eq]
  have hd_t := ((hasDerivAt_id' (0 : ℝ)).mul_const c_t).congr_deriv (one_mul _)
  have hd_x := ((hasDerivAt_id' (0 : ℝ)).mul_const c_x).congr_deriv (one_mul _)
  have hd_fl : HasDerivAt (fun ε : ℝ ↦ deriv f₀ θ + ε * deriv f₁ θ + ε ^ 2 * deriv f₂ θ)
      (deriv f₁ θ) 0 :=
    ((((((hasDerivAt_id' (0 : ℝ)).mul_const (deriv f₁ θ)).const_add (deriv f₀ θ)).congr_deriv
      (one_mul _)).add (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (deriv f₂ θ)).congr_deriv
      (by simp))).congr_deriv (add_zero _))
  have hd_d2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (deriv (deriv u₀) θ)).const_add
    (deriv (deriv g₀) θ)).congr_deriv (one_mul _)).const_mul Γ
  exact ((hd_t.add hd_x).add hd_fl).sub hd_d2

private theorem contDiff_real_ofReal_sin : ContDiff ℝ ∞ (fun φ : ℝ ↦ Complex.sin (φ : ℂ)) :=
  (show (fun φ : ℝ ↦ Complex.sin (φ : ℂ)) = fun φ : ℝ ↦ (Real.sin φ : ℂ) from
    funext fun φ ↦ (Complex.ofReal_sin φ).symm) ▸ Complex.ofRealCLM.contDiff.comp Real.contDiff_sin

private theorem contDiff_real_ofReal_cos : ContDiff ℝ ∞ (fun φ : ℝ ↦ Complex.cos (φ : ℂ)) :=
  (show (fun φ : ℝ ↦ Complex.cos (φ : ℂ)) = fun φ : ℝ ↦ (Real.cos φ : ℂ) from
    funext fun φ ↦ (Complex.ofReal_cos φ).symm) ▸ Complex.ofRealCLM.contDiff.comp Real.contDiff_cos

private theorem contDiff_branchDriftCℂ_theta (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) (p : ℂ × ℂ) :
    ContDiff ℝ ∞ (fun φ : ℝ ↦ branchDriftCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π))) := by
  rw [show (fun φ : ℝ ↦ branchDriftCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π))) =
      fun φ : ℝ ↦ (F : ℂ) - p.1 * Complex.sin (φ : ℂ) -
        (p.2 * (κ : ℂ)) * ((branchMomentsℂ F hF hΓ κ γ₀ p).1 * Complex.sin (φ : ℂ) -
          (branchMomentsℂ F hF hΓ κ γ₀ p).2 * Complex.cos (φ : ℂ)) from
    funext fun φ ↦ by rw [branchDriftCℂ_def]; simp]
  exact ((contDiff_const.sub (contDiff_const.mul contDiff_real_ofReal_sin)).sub
    (contDiff_const.mul ((contDiff_const.mul contDiff_real_ofReal_sin).sub
      (contDiff_const.mul contDiff_real_ofReal_cos))))

private theorem contDiff_branchDriftDerivCℂ_theta (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) (p : ℂ × ℂ) :
    ContDiff ℝ ∞ (fun φ : ℝ ↦ branchDriftDerivCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π))) := by
  rw [show (fun φ : ℝ ↦ branchDriftDerivCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π))) =
      fun φ : ℝ ↦ (-p.1) * Complex.cos (φ : ℂ) -
        (p.2 * (κ : ℂ)) * ((branchMomentsℂ F hF hΓ κ γ₀ p).1 * Complex.cos (φ : ℂ) +
          (branchMomentsℂ F hF hΓ κ γ₀ p).2 * Complex.sin (φ : ℂ)) from
    funext fun φ ↦ by rw [branchDriftDerivCℂ_def]; simp; ring]
  exact ((contDiff_const.mul contDiff_real_ofReal_cos).sub
    (contDiff_const.mul ((contDiff_const.mul contDiff_real_ofReal_cos).add
      (contDiff_const.mul contDiff_real_ofReal_sin))))

private theorem contDiff_branchDensityCℂ_theta (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) (p : ℂ × ℂ) :
    ContDiff ℝ ∞ (fun φ : ℝ ↦ branchDensityCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π))) := by
  rw [contDiff_infty]
  let ρ : ℝ → ℂ := fun φ ↦ branchDensityCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π))
  let b : ℝ → ℂ := fun φ ↦ branchDriftCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π))
  let m := branchMomentsℂ F hF hΓ κ γ₀ p
  let c : ℂ := (normZℂ F Γ κ p.1 p.2 m.1 m.2)⁻¹ *
    (Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * (F : ℂ) * (2 * π)) - 1)
  have hρ_der (φ : ℝ) : HasDerivAt ρ (((Γ⁻¹ : ℝ) : ℂ) * (b φ * ρ φ) + c) φ := by
    have hd := hasDerivAt_branchDensityCℂ_theta F hF hΓ κ γ₀ p φ
    rw [branchDensityDerivCℂ_def] at hd; simpa [ρ, b, c, m] using hd
  have hb : ContDiff ℝ ∞ b := contDiff_branchDriftCℂ_theta F hF hΓ κ γ₀ p
  intro n
  induction n with
  | zero =>
    change ContDiff ℝ (0 : WithTop ℕ∞) ρ
    rw [contDiff_zero]
    exact (branchDensityCℂ F hF hΓ κ γ₀ p).continuous.comp (AddCircle.continuous_mk' (2 * π))
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun φ ↦ (hρ_der φ).differentiableAt, fun hk ↦ by simp at hk, ?_⟩
    rw [show deriv ρ = fun φ ↦ ((Γ⁻¹ : ℝ) : ℂ) * (b φ * ρ φ) + c from
      funext fun φ ↦ (hρ_der φ).deriv]
    exact (contDiff_const.mul ((hb.of_le (by simp)).mul ih)).add contDiff_const

private theorem contDiff_branchDensityDerivCℂ_theta (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) (p : ℂ × ℂ) :
    ContDiff ℝ ∞ (fun φ : ℝ ↦ branchDensityDerivCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π))) := by
  rw [show (fun φ : ℝ ↦ branchDensityDerivCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π))) =
      fun φ : ℝ ↦ ((Γ⁻¹ : ℝ) : ℂ) *
          (branchDriftCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π)) *
            branchDensityCℂ F hF hΓ κ γ₀ p (φ : AddCircle (2 * π))) +
        (normZℂ F Γ κ p.1 p.2 (branchMomentsℂ F hF hΓ κ γ₀ p).1
            (branchMomentsℂ F hF hΓ κ γ₀ p).2)⁻¹ *
          (Complex.exp (-((Γ⁻¹ : ℝ) : ℂ) * (F : ℂ) * (2 * π)) - 1) from
    funext fun φ ↦ by rw [branchDensityDerivCℂ_def]; simp]
  exact ((contDiff_const.mul ((contDiff_branchDriftCℂ_theta F hF hΓ κ γ₀ p).mul
    (contDiff_branchDensityCℂ_theta F hF hΓ κ γ₀ p))).add contDiff_const)

private theorem ofContinuousMap_derivMulC1Op (f f' : C(AddCircle (2 * π), ℂ))
    (u : CircleSobolev 2 ℂ) :
    CircleSobolev.ofContinuousMap (2 * π)
        (f' * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) u +
          f * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
            (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) u)) =
      derivMulC1Op f f' u := by
  have hu_inc := CircleSobolev.toContinuousMap_inclusion (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
    (by norm_num : (1 : ℝ) ≤ 2) u
  rw [derivMulC1Op_def, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    mulContToH0_apply, mulContToH0_apply, hu_inc, ← map_add]

private theorem ofContinuousMap_deriv2Circle20 (φ : CircleSobolev 3 ℂ) :
    CircleSobolev.ofContinuousMap (2 * π)
        (CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
          (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ))) =
      deriv2Circle20 (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) := by
  rw [CircleSobolev.ofContinuousMap_toContinuousMap]
  refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
  simp only [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative, coeff_deriv2Circle20]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show 2 * (π : ℂ) * Complex.I * (n : ℂ) / ((2 * π : ℝ) : ℂ) = Complex.I * (n : ℂ) by
    push_cast; field_simp [hpi], smul_eq_mul, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

/-- First and second classical derivatives of a `CircleSobolev 3 ℂ` function along `ℝ`. -/
theorem circleSobolev3_hasDerivAt2 (φ : CircleSobolev 3 ℂ) :
    let u := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
    let u' := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2)
      (CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ)
    let u'' := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
      (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ))
    (∀ ψ : ℝ, HasDerivAt (fun x : ℝ ↦ u (x : AddCircle (2 * π)))
        (u' (ψ : AddCircle (2 * π))) ψ) ∧
      (∀ ψ : ℝ, HasDerivAt (fun x : ℝ ↦ u' (x : AddCircle (2 * π)))
        (u'' (ψ : AddCircle (2 * π))) ψ) :=
  ⟨CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π) (by norm_num) (by norm_num) φ,
    CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π) (by norm_num) (by norm_num) _⟩

private theorem exists_inclusion_derivMulC1Op {f f' : C(AddCircle (2 * π), ℂ)}
    (hf : ContDiff ℝ ∞ (fun φ : ℝ ↦ f (φ : AddCircle (2 * π))))
    (hf' : ContDiff ℝ ∞ (fun φ : ℝ ↦ f' (φ : AddCircle (2 * π))))
    (u : CircleSobolev 2 ℂ) :
    ∃ w : CircleSobolev 1 ℂ,
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w = derivMulC1Op f f' u := by
  let u₁ : CircleSobolev 1 ℂ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) u
  let u'₁ : CircleSobolev 1 ℂ := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) u
  let w : CircleSobolev 1 ℂ :=
    CircleSobolev.mulFourierSeries (fourierCoeff (f' : AddCircle (2 * π) → ℂ)) u₁ +
      CircleSobolev.mulFourierSeries (fourierCoeff (f : AddCircle (2 * π) → ℂ)) u'₁
  refine ⟨w, ?_⟩
  have hcont : CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) w =
      f' * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) u +
        f * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) u'₁ := by
    ext θ; dsimp only [w]
    rw [map_add, ContinuousMap.add_apply, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      ContinuousMap.mul_apply,
      CircleSobolev.toContinuousMap_mulFourierSeries_fourierCoeff_of_contDiff
        (by norm_num : (1 : ℝ) / 2 < 1) hf' u₁ θ,
      CircleSobolev.toContinuousMap_mulFourierSeries_fourierCoeff_of_contDiff
        (by norm_num : (1 : ℝ) / 2 < 1) hf u'₁ θ,
      CircleSobolev.toContinuousMap_inclusion (2 * π) (by norm_num) (by norm_num) u,
      smul_eq_mul, smul_eq_mul]
  have hof := congrArg (CircleSobolev.ofContinuousMap (2 * π)) hcont
  rwa [CircleSobolev.ofContinuousMap_toContinuousMap, ofContinuousMap_derivMulC1Op] at hof

/-- Elliptic `H² → H³` regularity: every eigenfunction `φ ∈ CircleSobolev 2 ℂ` of
`homogLinearisedOp` belongs to `CircleSobolev 3 ℂ`. -/
theorem exists_circleSobolev3_of_eigenpair_homogLinearisedOp {F : ℝ} (hF : F ≠ 0) {Γ : ℝ}
    (hΓ : Γ ≠ 0) (κ γ₀ : ℝ) (p : ℂ × ℂ) {φ : CircleSobolev 2 ℂ} {μ : ℂ}
    (heig : homogLinearisedOp F hF hΓ κ γ₀ p φ =
      μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ) :
    ∃ φ₃ : CircleSobolev 3 ℂ,
      CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ₃ = φ := by
  obtain ⟨wb, hwb⟩ := exists_inclusion_derivMulC1Op
    (contDiff_branchDriftCℂ_theta F hF hΓ κ γ₀ p)
    (contDiff_branchDriftDerivCℂ_theta F hF hΓ κ γ₀ p) φ
  obtain ⟨wρ, hwρ⟩ := exists_inclusion_derivMulC1Op
    (contDiff_branchDensityCℂ_theta F hF hΓ κ γ₀ p)
    (contDiff_branchDensityDerivCℂ_theta F hF hΓ κ γ₀ p) (homogAlignOp 2 2 φ)
  let wtot : CircleSobolev 1 ℂ :=
    (Γ : ℂ)⁻¹ • (μ • CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤
      2) φ + wb - (p.2 * (κ : ℂ)) • wρ)
  have hderiv2 : deriv2Circle20 φ = CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) wtot := by
    have hh : -derivMulC1Op (branchDriftCℂ F hF hΓ κ γ₀ p)
          (branchDriftDerivCℂ F hF hΓ κ γ₀ p) φ +
        (p.2 * (κ : ℂ)) • derivMulC1Op (branchDensityCℂ F hF hΓ κ γ₀ p)
          (branchDensityDerivCℂ F hF hΓ κ γ₀ p) (homogAlignOp 2 2 φ) +
        (Γ : ℂ) • deriv2Circle20 φ =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ := by
      simpa [homogLinearisedOp_apply] using heig
    have hbal : (Γ : ℂ) • deriv2Circle20 φ =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ +
          derivMulC1Op (branchDriftCℂ F hF hΓ κ γ₀ p) (branchDriftDerivCℂ F hF hΓ κ γ₀ p) φ -
          (p.2 * (κ : ℂ)) • derivMulC1Op (branchDensityCℂ F hF hΓ κ γ₀ p)
            (branchDensityDerivCℂ F hF hΓ κ γ₀ p) (homogAlignOp 2 2 φ) := by rw [← hh]; abel
    simp only [wtot, map_smul, map_sub, map_add, hwb, hwρ, CircleSobolev.inclusion_inclusion]
    rw [← hbal, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hΓ), one_smul]
  have hcoeff_eq (n : ℤ) : -((n : ℂ) ^ 2) * φ.coeff n = wtot.coeff n := by
    simpa [coeff_deriv2Circle20, CircleSobolev.coeff_inclusion] using
      congrArg (fun u : CircleSobolev 0 ℂ ↦ u.coeff n) hderiv2
  have hsum3 : Summable fun n : ℤ ↦ (CircleSobolev.weight 3 n * ‖φ.coeff n‖) ^ 2 := by
    refine ((wtot.hasSum_sq_weight_mul_norm_coeff.summable.mul_left 16).add
      φ.hasSum_sq_weight_mul_norm_coeff.summable).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Int.cast_zero, abs_zero, CircleSobolev.weight_def, add_zero, Real.one_rpow,
        one_mul]
      exact le_add_of_nonneg_left (by positivity)
    · have h1_le : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have hw2 : CircleSobolev.weight 2 n ≤ 4 * (n : ℝ) ^ 2 := by
        rw [CircleSobolev.weight_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        nlinarith [sq_abs (n : ℝ)]
      have hwnorm : ‖wtot.coeff n‖ = (n : ℝ) ^ 2 * ‖φ.coeff n‖ := by
        rw [← hcoeff_eq n, norm_mul, norm_neg, norm_pow, Complex.norm_intCast, sq_abs]
      have h31 : CircleSobolev.weight 3 n * ‖φ.coeff n‖ ≤
          4 * (CircleSobolev.weight 1 n * ‖wtot.coeff n‖) := by
        rw [show (3 : ℝ) = 2 + 1 by norm_num, CircleSobolev.weight_add, hwnorm]
        calc CircleSobolev.weight 2 n * CircleSobolev.weight 1 n * ‖φ.coeff n‖
            ≤ (4 * (n : ℝ) ^ 2) * CircleSobolev.weight 1 n * ‖φ.coeff n‖ := by
              gcongr; exact CircleSobolev.weight_nonneg _ _
          _ = 4 * (CircleSobolev.weight 1 n * ((n : ℝ) ^ 2 * ‖φ.coeff n‖)) := by ring
      have hsq : (CircleSobolev.weight 3 n * ‖φ.coeff n‖) ^ 2 ≤
          16 * (CircleSobolev.weight 1 n * ‖wtot.coeff n‖) ^ 2 := by
        have h1 := pow_le_pow_left₀
          (mul_nonneg (CircleSobolev.weight_nonneg _ _) (norm_nonneg _)) h31 2
        linarith [show (4 * (CircleSobolev.weight 1 n * ‖wtot.coeff n‖)) ^ 2 =
          16 * (CircleSobolev.weight 1 n * ‖wtot.coeff n‖) ^ 2 by ring]
      exact hsq.trans (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨φ₃, hφ₃⟩ := (CircleSobolev.exists_coeff_eq_iff (s := 3) φ.coeff).mpr
    ((CircleSobolev.memℓp_weight_smul_iff (s := 3) φ.coeff).mpr hsum3)
  exact ⟨φ₃, CircleSobolev.coeff_injective (funext fun n ↦ by
    rw [CircleSobolev.coeff_inclusion]; exact congrFun hφ₃ n)⟩

/-- Along the analytic continuation branch `(0, γ₀)`, `eigenvecBranchℂ` lifts to a nonzero,
mean-zero element of `CircleSobolev 3 ℂ`. -/
theorem exists_circleSobolev3_eigenvecBranchℂ {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (κ γ₀ : ℝ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)), ∃ φ₃ : CircleSobolev 3 ℂ,
      CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ₃ = eigenvecBranchℂ hF hΓ κ γ₀ p ∧
        φ₃.coeff 0 = 0 ∧ φ₃ ≠ 0 := by
  have hne0 : eigenvalueBranchℂ hF hΓ κ γ₀ (0, (γ₀ : ℂ)) ≠ 0 := by
    rw [eigenvalueBranchℂ_base, lambda0Perturb_def]
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, Complex.zero_im] at him
    exact hF (neg_eq_zero.mp him)
  filter_upwards [homogLinearisedOp_eigenpair hF hΓ κ γ₀,
    (eigenvalueBranchℂ_analyticAt hF hΓ κ γ₀).continuousAt.eventually_ne hne0] with p heig hμ_ne
  obtain ⟨φ₃, hinc⟩ := exists_circleSobolev3_of_eigenpair_homogLinearisedOp hF hΓ κ γ₀ p heig
  have hmean : φ₃.coeff 0 = 0 := by
    have h0 := congrArg (fun u : CircleSobolev 0 ℂ ↦ u.coeff 0) heig
    rw [coeff_zero_homogLinearisedOp, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
      CircleSobolev.coeff_inclusion] at h0
    simpa [← hinc, CircleSobolev.coeff_inclusion] using (mul_eq_zero.mp h0.symm).resolve_left hμ_ne
  have hne : φ₃ ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun u : CircleSobolev 3 ℂ ↦ u.coeff 1) h0
    have h1 : φ₃.coeff 1 = 1 := by
      simpa [← hinc, CircleSobolev.coeff_inclusion] using coeff_one_eigenvecBranchℂ hF hΓ κ γ₀ p
    rw [h1, CircleSobolev.coeff_zero] at hc1
    exact one_ne_zero hc1
  exact ⟨φ₃, hinc, hmean, hne⟩

/-! ### Part 2: Homogeneous Gâteaux linearisation around `ρ_h` (`eq:Lh-operator`) -/

/-- Exact integral identity `homogInteraction 1 1 (fun _ ↦ 1) g θ = ∫ θ', sin(θ - θ') g(θ') dθ'`
for integrable `g : AddCircle (2 * π) → ℝ`. -/
theorem homogInteraction_one_eq_integral {g : AddCircle (2 * π) → ℝ} (hg : Integrable g)
    (θ : AddCircle (2 * π)) :
    homogInteraction 1 1 (fun _ ↦ 1) g θ =
      ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * g θ' := by
  have hcos_int : Integrable (fun θ' : AddCircle (2 * π) ↦ circleCos 1 θ' * g θ') :=
    hg.bdd_mul (circleCos 1).continuous.aestronglyMeasurable (Eventually.of_forall fun θ' ↦ by
      rw [Real.norm_eq_abs]; exact abs_circleCos_le_one 1 θ')
  have hsin_int : Integrable (fun θ' : AddCircle (2 * π) ↦ circleSin 1 θ' * g θ') :=
    hg.bdd_mul (circleSin 1).continuous.aestronglyMeasurable (Eventually.of_forall fun θ' ↦ by
      rw [Real.norm_eq_abs]; exact abs_circleSin_le_one 1 θ')
  rw [show (fun θ' : AddCircle (2 * π) ↦ circleSin 1 (θ - θ') * g θ') =
      fun θ' ↦ circleSin 1 θ * (circleCos 1 θ' * g θ') -
        circleCos 1 θ * (circleSin 1 θ' * g θ') from funext fun θ' ↦ by rw [circleSin_sub]; ring,
    integral_sub (hcos_int.const_mul _) (hsin_int.const_mul _), integral_const_mul,
    integral_const_mul]
  simp only [homogInteraction_def, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul,
    cosMoment_def, sinMoment_def]

/-- For spatially homogeneous mean-zero perturbations `g` (`∫ g = 0`), the full normalisation
denominator `normalisationFactor .full R` around `ρ_h` equals `π * R ^ 2` for all `ε : ℝ`. -/
theorem normalisationFactor_full_branch_add {R : ℝ} (hR : 0 < R) (F : ℝ) (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : Γ ≠ 0) (γ₀ h γ : ℝ) {g : AddCircle (2 * π) → ℝ} (hg_int : Integrable g)
    (hg_mean : ∫ θ' : AddCircle (2 * π), g θ' = 0) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (θ : AddCircle (2 * π)) :
    normalisationFactor .full R
        (fun _ θ' ↦ branchDensity F hF hΓ 1 γ₀ h γ θ' + ε * g θ') x θ =
      π * R ^ 2 := by
  have hρ_int : Integrable (fun θ' ↦ branchDensity F hF hΓ 1 γ₀ h γ θ') :=
    (branchDensity F hF hΓ 1 γ₀ h γ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinner : (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      ∫ θ' : AddCircle (2 * π), branchDensity F hF hΓ 1 γ₀ h γ θ' + ε * g θ') = fun _ ↦ 1 :=
    funext fun _ ↦ by
      rw [integral_add hρ_int (hg_int.const_mul ε), integral_const_mul,
        branchDensity_integral_eq_one, hg_mean, mul_zero, add_zero]
  rw [normalisationFactor_def, hinner]
  exact kappa_unnormalised_disk x hR.le

/-- Exact affinity in `ε` of the fully normalised disk alignment interaction on spatially
homogeneous mean-zero perturbations `ρ_h + ε g`. -/
theorem alignmentInteraction_full_branch_add {R : ℝ} (hR : 0 < R) (F : ℝ) (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : Γ ≠ 0) (γ₀ h γ : ℝ) {g : AddCircle (2 * π) → ℝ} (hg_int : Integrable g)
    (hg_mean : ∫ θ' : AddCircle (2 * π), g θ' = 0) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (θ : AddCircle (2 * π)) :
    alignmentInteraction .full R
        (fun _ θ' ↦ branchDensity F hF hΓ 1 γ₀ h γ θ' + ε * g θ') x θ =
      (∫ θ' : AddCircle (2 * π),
          circleSin 1 (θ - θ') * branchDensity F hF hΓ 1 γ₀ h γ θ') +
        ε * ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * g θ' := by
  have hρ_int : Integrable (fun θ' ↦ branchDensity F hF hΓ 1 γ₀ h γ θ') :=
    (branchDensity F hF hΓ 1 γ₀ h γ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs_cont : Continuous (fun θ' : AddCircle (2 * π) ↦ circleSin 1 (θ - θ')) :=
    (circleSin 1).continuous.comp (continuous_const.sub continuous_id)
  have hbnd : ∀ θ' : AddCircle (2 * π), ‖circleSin 1 (θ - θ')‖ ≤ 1 := fun θ' ↦ by
    rw [Real.norm_eq_abs]; exact abs_circleSin_le_one 1 _
  have hinner : (∫ θ' : AddCircle (2 * π),
        circleSin 1 (θ - θ') * (branchDensity F hF hΓ 1 γ₀ h γ θ' + ε * g θ')) =
      (∫ θ' : AddCircle (2 * π),
          circleSin 1 (θ - θ') * branchDensity F hF hΓ 1 γ₀ h γ θ') +
        ε * ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * g θ' := by
    rw [show (fun θ' : AddCircle (2 * π) ↦
          circleSin 1 (θ - θ') * (branchDensity F hF hΓ 1 γ₀ h γ θ' + ε * g θ')) =
        fun θ' ↦ circleSin 1 (θ - θ') * branchDensity F hF hΓ 1 γ₀ h γ θ' +
          ε * (circleSin 1 (θ - θ') * g θ') from funext fun _ ↦ by ring,
      integral_add (hρ_int.bdd_mul hs_cont.aestronglyMeasurable (Eventually.of_forall hbnd))
        ((hg_int.bdd_mul hs_cont.aestronglyMeasurable (Eventually.of_forall hbnd)).const_mul ε),
      integral_const_mul]
  rw [alignmentInteraction_def, interactionNumerator_def,
    normalisationFactor_full_branch_add hR F hF hΓ γ₀ h γ hg_int hg_mean ε x θ]
  simp_rw [hinner]
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, EuclideanSpace.volume_closedBall_fin_two,
    ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (pow_nonneg hR.le 2),
    ENNReal.toReal_ofReal (by positivity), show R ^ 2 * π = π * R ^ 2 by ring,
    mul_div_cancel_left₀ _ (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hR.ne'))]

private theorem differentiable_circleSin_integral {g : AddCircle (2 * π) → ℝ}
    (hg : Integrable g) :
    Differentiable ℝ (fun φ : ℝ ↦
      ∫ θ' : AddCircle (2 * π), circleSin 1 ((φ : AddCircle (2 * π)) - θ') * g θ') := by
  rw [show (fun φ : ℝ ↦
        ∫ θ' : AddCircle (2 * π), circleSin 1 ((φ : AddCircle (2 * π)) - θ') * g θ') =
      fun φ : ℝ ↦ Real.sin φ * cosMoment 1 g - Real.cos φ * sinMoment 1 g from funext fun φ ↦ by
    have heq := homogInteraction_one_eq_integral hg (φ : AddCircle (2 * π))
    rw [homogInteraction_def] at heq
    simpa [circleSin_coe, circleCos_coe] using heq.symm]
  exact (Real.differentiable_sin.mul_const _).sub (Real.differentiable_cos.mul_const _)

private theorem hasDerivAt_fpOperator_branch_homog_all {R : ℝ} (hR : 0 < R) (v₀ F : ℝ)
    (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) (γ₀ : ℝ) (p : ℝ × ℝ) (η : ℝ → AddCircle (2 * π) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (hη_t : DifferentiableAt ℝ (fun s ↦ η s (θ : AddCircle (2 * π))) t)
    (hη_θ1 : ∀ φ : ℝ, DifferentiableAt ℝ (fun ψ : ℝ ↦ η t (ψ : AddCircle (2 * π))) φ)
    (hη_θ2 : DifferentiableAt ℝ (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ η t (ψ : AddCircle (2 * π))) φ) θ)
    (hη_mean : ∫ θ' : AddCircle (2 * π), η t θ' = 0) :
    let ρh := branchDensity F hF hΓ.ne' 1 γ₀ p.1 p.2
    HasDerivAt
      (fun ε : ℝ ↦ fpOperator v₀ F p.1 p.2 Γ (alignmentInteraction .full R)
        (fun s _ ψ ↦ ρh ψ + ε * η s ψ) t x θ)
      (deriv (fun s ↦ η s (θ : AddCircle (2 * π))) t +
        deriv (fun φ : ℝ ↦
          (F - p.1 * Real.sin φ - p.2 *
              ∫ θ' : AddCircle (2 * π), circleSin 1 ((φ : AddCircle (2 * π)) - θ') * ρh θ') *
            η t (φ : AddCircle (2 * π)) -
          p.2 * ρh (φ : AddCircle (2 * π)) *
            ∫ θ' : AddCircle (2 * π), circleSin 1 ((φ : AddCircle (2 * π)) - θ') * η t θ') θ -
        Γ * deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ η t (ψ : AddCircle (2 * π))) φ) θ)
      0 := by
  let ρh := branchDensity F hF hΓ.ne' 1 γ₀ p.1 p.2
  have hη_int : Integrable (η t) :=
    (continuous_coinduced_dom.mpr (Differentiable.continuous
      hη_θ1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hρ_int : Integrable (fun θ' ↦ ρh θ') :=
    ρh.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let I₀ : ℝ → ℝ := fun φ ↦
    ∫ θ' : AddCircle (2 * π), circleSin 1 ((φ : AddCircle (2 * π)) - θ') * ρh θ'
  let I₁ : ℝ → ℝ := fun φ ↦
    ∫ θ' : AddCircle (2 * π), circleSin 1 ((φ : AddCircle (2 * π)) - θ') * η t θ'
  have hbase := hasDerivAt_fpOperator_affine v₀ F p.1 p.2 Γ (alignmentInteraction .full R) ρh
    (fun s _ ψ ↦ η s ψ) I₀ I₁ t x θ
    (fun φ ↦ (hasDerivAt_branchDensity_theta F hF hΓ.ne' 1 γ₀ p.1 p.2 φ).differentiableAt)
    (hasDerivAt_deriv_branchDensity_theta F hF hΓ.ne' 1 γ₀ p.1 p.2 θ).differentiableAt
    (differentiable_circleSin_integral hρ_int θ) (differentiable_circleSin_integral hη_int θ)
    (fun ε φ ↦ alignmentInteraction_full_branch_add hR F hF hΓ.ne' γ₀ p.1 p.2 hη_int hη_mean ε x
      (φ : AddCircle (2 * π)))
    hη_t (differentiableAt_const _) hη_θ1 hη_θ2
  simpa only [fderiv_const_apply, zero_apply, add_zero] using hbase

/-- Homogeneous Gâteaux linearisation of `fpOperator` (`alignmentInteraction .full R`) around the
stationary branch `ρ_h = branchDensity F hF hΓ.ne' 1 γ₀ h γ` (`eq:Lh-operator`). -/
theorem hasDerivAt_fpOperator_branch_homog {R : ℝ} (hR : 0 < R) (v₀ F : ℝ) (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : 0 < Γ) (γ₀ : ℝ) (η : ℝ → AddCircle (2 * π) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (hη_t : DifferentiableAt ℝ (fun s ↦ η s (θ : AddCircle (2 * π))) t)
    (hη_θ1 : ∀ φ : ℝ, DifferentiableAt ℝ (fun ψ : ℝ ↦ η t (ψ : AddCircle (2 * π))) φ)
    (hη_θ2 : DifferentiableAt ℝ (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ η t (ψ : AddCircle (2 * π))) φ) θ)
    (hη_mean : ∫ θ' : AddCircle (2 * π), η t θ' = 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      let ρh := branchDensity F hF hΓ.ne' 1 γ₀ p.1 p.2
      HasDerivAt
        (fun ε : ℝ ↦ fpOperator v₀ F p.1 p.2 Γ (alignmentInteraction .full R)
          (fun s _ ψ ↦ ρh ψ + ε * η s ψ) t x θ)
        (deriv (fun s ↦ η s (θ : AddCircle (2 * π))) t +
          deriv (fun φ : ℝ ↦
            (F - p.1 * Real.sin φ - p.2 *
                ∫ θ' : AddCircle (2 * π), circleSin 1 ((φ : AddCircle (2 * π)) - θ') * ρh θ') *
              η t (φ : AddCircle (2 * π)) -
            p.2 * ρh (φ : AddCircle (2 * π)) *
              ∫ θ' : AddCircle (2 * π), circleSin 1 ((φ : AddCircle (2 * π)) - θ') * η t θ') θ -
          Γ * deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ η t (ψ : AddCircle (2 * π))) φ) θ)
        0 :=
  Eventually.of_forall fun p ↦
    hasDerivAt_fpOperator_branch_homog_all hR v₀ F hF hΓ γ₀ p η t x θ hη_t hη_θ1 hη_θ2 hη_mean

private theorem integral_toContinuousMap_eq_zero_of_coeff_zero {s : ℝ} (hs : 1 / 2 < s)
    {φ : CircleSobolev s ℂ} (hmean : φ.coeff 0 = 0) :
    ∫ θ' : AddCircle (2 * π), CircleSobolev.toContinuousMap (2 * π) hs φ θ' = 0 := by
  have hfc : fourierCoeff (CircleSobolev.toContinuousMap (2 * π) hs φ) 0 = 0 := by
    rw [CircleSobolev.fourierCoeff_toContinuousMap, hmean]
  rw [fourierCoeff_eq_intervalIntegral _ 0 0, zero_add] at hfc
  simp only [neg_zero, fourier_zero, one_smul, Complex.real_smul, one_div] at hfc
  rw [← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
  exact (mul_eq_zero.mp hfc).resolve_left
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero Real.two_pi_pos.ne'))

private theorem tendsto_ofReal_prod_nhds (γ₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ ((p.1 : ℂ), (p.2 : ℂ))) (𝓝 (0, γ₀)) (𝓝 (0, (γ₀ : ℂ))) :=
  (show (((0 : ℝ) : ℂ), (γ₀ : ℂ)) = (0, (γ₀ : ℂ)) by simp) ▸
    ((Complex.continuous_ofReal.comp continuous_fst).prodMk
      (Complex.continuous_ofReal.comp continuous_snd)).continuousAt.tendsto

private theorem hasDerivAt_fpOperator_branch_homog_mode_forall {R : ℝ} (hR : 0 < R) (v₀ F : ℝ)
    (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) (γ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀), ∀ (φ : CircleSobolev 3 ℂ), φ.coeff 0 = 0 → ∀ (μ : ℂ),
      ∃ ψ : C(AddCircle (2 * π), ℂ),
        CircleSobolev.ofContinuousMap (2 * π) ψ =
          homogLinearisedOp F hF hΓ.ne' 1 γ₀ ((p.1 : ℂ), (p.2 : ℂ))
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ∧
        ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
          HasDerivAt
            (fun ε : ℝ ↦ fpOperator v₀ F p.1 p.2 Γ (alignmentInteraction .full R)
              (fun s _ θ' ↦ branchDensity F hF hΓ.ne' 1 γ₀ p.1 p.2 θ' +
                ε * (Complex.exp (μ * (s : ℂ)) *
                  CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ θ').re)
              t x θ)
            ((Complex.exp (μ * (t : ℂ)) *
              (μ * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
                (θ : AddCircle (2 * π)) - ψ (θ : AddCircle (2 * π)))).re)
            0 := by
  filter_upwards [branchDensityCℂ_ofReal hF hΓ.ne' 1 γ₀,
    (tendsto_ofReal_prod_nhds γ₀).eventually (branchDriftCℂ_eq_integral hF hΓ.ne' 1 γ₀)]
    with p hρ_real hdrift φ hmean μ
  let pℂ : ℂ × ℂ := ((p.1 : ℂ), (p.2 : ℂ))
  let b := branchDriftCℂ F hF hΓ.ne' 1 γ₀ pℂ
  let b' := branchDriftDerivCℂ F hF hΓ.ne' 1 γ₀ pℂ
  let ρc := branchDensityCℂ F hF hΓ.ne' 1 γ₀ pℂ
  let ρc' := branchDensityDerivCℂ F hF hΓ.ne' 1 γ₀ pℂ
  let ρh := branchDensity F hF hΓ.ne' 1 γ₀ p.1 p.2
  let φ₂ : CircleSobolev 2 ℂ := CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ
  let u := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) φ₂
  let u' := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
    (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) φ₂)
  let u'' := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
    (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
      (CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ))
  let w₂ : CircleSobolev 2 ℂ := homogAlignOp 2 2 φ₂
  let w := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) w₂
  let w' := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
    (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) w₂)
  let ψ : C(AddCircle (2 * π), ℂ) := -(b' * u + b * u') + pℂ.2 • (ρc' * w + ρc * w') + (Γ : ℂ) • u''
  refine ⟨ψ, ?_, fun t x θ ↦ ?_⟩
  · dsimp only [ψ]
    rw [map_add, map_add, map_neg, map_smul, map_smul, ofContinuousMap_derivMulC1Op,
      ofContinuousMap_derivMulC1Op, ofContinuousMap_deriv2Circle20, homogLinearisedOp_apply]
    simp [pℂ, b, b', ρc, ρc', w₂, φ₂]
  · have hu3 : CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ = u :=
      (CircleSobolev.toContinuousMap_inclusion (2 * π) (by norm_num : (1 : ℝ) / 2 < 2)
        (by norm_num : (2 : ℝ) ≤ 3) φ).symm
    have hu_der := CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π)
      (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) + 1 ≤ 2) φ₂
    have hu'_eq : CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2)
        (CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ) = u' := by
      have hinc : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ) =
          CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) φ₂ :=
        CircleSobolev.coeff_injective (funext fun n ↦ by simp [CircleSobolev.coeff_derivative, φ₂])
      rw [← CircleSobolev.toContinuousMap_inclusion (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
        (by norm_num : (1 : ℝ) ≤ 2), hinc]
    have hu'_der (φ₀ : ℝ) : HasDerivAt (fun ψ₀ : ℝ ↦ u' (ψ₀ : AddCircle (2 * π)))
        (u'' (φ₀ : AddCircle (2 * π))) φ₀ := by
      rw [← hu'_eq]
      exact (circleSobolev3_hasDerivAt2 φ).2 φ₀
    have hw_der := CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π)
      (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) + 1 ≤ 2) w₂
    let E_t : ℂ := Complex.exp (μ * (t : ℂ))
    let S : ℂ →L[ℝ] ℝ := Complex.reCLM.comp ((ContinuousLinearMap.mul ℂ ℂ E_t).restrictScalars ℝ)
    have hS_def (z : ℂ) : S z = (E_t * z).re := rfl
    have hS_real (r : ℝ) (z : ℂ) : S ((r : ℂ) * z) = r * S z := by
      simp only [hS_def]
      rw [show E_t * ((r : ℂ) * z) = (r : ℂ) * (E_t * z) by ring, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    let η : ℝ → AddCircle (2 * π) → ℝ := fun s θ' ↦ (Complex.exp (μ * (s : ℂ)) * u θ').re
    have hη_t_der : HasDerivAt (fun s ↦ η s (θ : AddCircle (2 * π)))
        ((μ * E_t * u (θ : AddCircle (2 * π))).re) t := by
      have hm : HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ)) μ t := by
        simpa using ((hasDerivAt_id' t).ofReal_comp.const_mul μ)
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hm.cexp.mul_const _)).congr_deriv (by
        dsimp [E_t]; congr 1; ring)
    have hη_θ1_der (φ₀ : ℝ) : HasDerivAt (fun ψ₀ : ℝ ↦ η t (ψ₀ : AddCircle (2 * π)))
        (S (u' (φ₀ : AddCircle (2 * π)))) φ₀ := S.hasFDerivAt.comp_hasDerivAt φ₀ (hu_der φ₀)
    have hη_θ2_der : HasDerivAt (fun φ₀ : ℝ ↦ deriv (fun ψ₀ : ℝ ↦ η t (ψ₀ : AddCircle (2 * π))) φ₀)
        (S (u'' (θ : AddCircle (2 * π)))) θ := by
      rw [show (fun φ₀ : ℝ ↦ deriv (fun ψ₀ : ℝ ↦ η t (ψ₀ : AddCircle (2 * π))) φ₀) =
        fun φ₀ : ℝ ↦ S (u' (φ₀ : AddCircle (2 * π))) from funext fun φ₀ ↦ (hη_θ1_der φ₀).deriv]
      exact S.hasFDerivAt.comp_hasDerivAt θ (hu'_der θ)
    have hη_mean : ∫ θ' : AddCircle (2 * π), η t θ' = 0 := by
      have hint : Integrable (fun θ' : AddCircle (2 * π) ↦ u θ') :=
        u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∫ θ' : AddCircle (2 * π), S (u θ') = 0
      rw [S.integral_comp_comm hint, ← hu3,
        integral_toContinuousMap_eq_zero_of_coeff_zero (by norm_num : (1 : ℝ) / 2 < 3) hmean,
        map_zero]
    have hbase := hasDerivAt_fpOperator_branch_homog_all hR v₀ F hF hΓ γ₀ p η t x θ
      hη_t_der.differentiableAt (fun φ₀ ↦ (hη_θ1_der φ₀).differentiableAt)
      hη_θ2_der.differentiableAt hη_mean
    have hw_int (φ₀ : ℝ) :
        (∫ θ' : AddCircle (2 * π), circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') * η t θ') =
          S (w (φ₀ : AddCircle (2 * π))) := by
      have hint_c : Integrable (fun θ' : AddCircle (2 * π) ↦
          (circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) * u θ') :=
        ((Complex.continuous_ofReal.comp ((circleSin 1).continuous.comp
          (continuous_const.sub (continuous_id : Continuous fun θ' : AddCircle (2 * π) ↦ θ')))).mul
          u.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [show (fun θ' : AddCircle (2 * π) ↦ circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') * η t θ') =
          fun θ' ↦ S ((circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) * u θ') from
        funext fun θ' ↦ (hS_real _ _).symm,
        S.integral_comp_comm hint_c,
        ← toContinuousMap_homogAlignOp (by norm_num : (1 : ℝ) / 2 < 2)
          (by norm_num : (1 : ℝ) / 2 < 2) φ₂ (φ₀ : AddCircle (2 * π))]
    have hb_real (φ₀ : ℝ) : b (φ₀ : AddCircle (2 * π)) =
        ((F - p.1 * Real.sin φ₀ -
          p.2 * ∫ θ' : AddCircle (2 * π),
            circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') * ρh θ' : ℝ) : ℂ) := by
      have hb_φ := hdrift (φ₀ : AddCircle (2 * π))
      rw [circleSinℂ_coe, Int.cast_one, one_mul] at hb_φ
      rw [hb_φ, show (fun θ' : AddCircle (2 * π) ↦
            (circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) * ρc θ') =
          fun θ' ↦ ((circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') * ρh θ' : ℝ) : ℂ) from
        funext fun θ' ↦ by rw [hρ_real θ']; push_cast; rfl, integral_complex_ofReal]
      push_cast; ring
    have hflux_eq : (fun φ₀ : ℝ ↦
          (F - p.1 * Real.sin φ₀ - p.2 * ∫ θ' : AddCircle (2 * π),
              circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') * ρh θ') * η t (φ₀ : AddCircle (2 * π)) -
          p.2 * ρh (φ₀ : AddCircle (2 * π)) *
            ∫ θ' : AddCircle (2 * π), circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') * η t θ') =
        fun φ₀ : ℝ ↦ S (b (φ₀ : AddCircle (2 * π)) * u (φ₀ : AddCircle (2 * π)) -
          pℂ.2 * (ρc (φ₀ : AddCircle (2 * π)) * w (φ₀ : AddCircle (2 * π)))) := by
      ext φ₀
      have hρp : pℂ.2 * (ρc (φ₀ : AddCircle (2 * π)) * w (φ₀ : AddCircle (2 * π))) =
          ((p.2 * ρh (φ₀ : AddCircle (2 * π)) : ℝ) : ℂ) * w (φ₀ : AddCircle (2 * π)) := by
        dsimp only [pℂ]; rw [hρ_real]; push_cast; ring
      rw [hw_int φ₀, hb_real φ₀, hρp, map_sub, hS_real, hS_real]; rfl
    have hflux_der : HasDerivAt (fun φ₀ : ℝ ↦
          S (b (φ₀ : AddCircle (2 * π)) * u (φ₀ : AddCircle (2 * π)) -
            pℂ.2 * (ρc (φ₀ : AddCircle (2 * π)) * w (φ₀ : AddCircle (2 * π)))))
        (S ((b' (θ : AddCircle (2 * π)) * u (θ : AddCircle (2 * π)) +
            b (θ : AddCircle (2 * π)) * u' (θ : AddCircle (2 * π))) -
          pℂ.2 * (ρc' (θ : AddCircle (2 * π)) * w (θ : AddCircle (2 * π)) +
            ρc (θ : AddCircle (2 * π)) * w' (θ : AddCircle (2 * π))))) θ :=
      S.hasFDerivAt.comp_hasDerivAt θ
        (((hasDerivAt_branchDriftCℂ_theta F hF hΓ.ne' 1 γ₀ pℂ θ).mul (hu_der θ)).sub
          (((hasDerivAt_branchDensityCℂ_theta F hF hΓ.ne' 1 γ₀ pℂ θ).mul
            (hw_der θ)).const_mul pℂ.2))
    simp only [hu3] at hbase ⊢
    refine hbase.congr_deriv ?_
    rw [hη_t_der.deriv, hflux_eq, hflux_der.deriv, hη_θ2_der.deriv]
    have hsub : E_t * (μ * u (θ : AddCircle (2 * π)) - ψ (θ : AddCircle (2 * π))) =
        μ * E_t * u (θ : AddCircle (2 * π)) +
          E_t * ((b' (θ : AddCircle (2 * π)) * u (θ : AddCircle (2 * π)) +
              b (θ : AddCircle (2 * π)) * u' (θ : AddCircle (2 * π))) -
            pℂ.2 * (ρc' (θ : AddCircle (2 * π)) * w (θ : AddCircle (2 * π)) +
              ρc (θ : AddCircle (2 * π)) * w' (θ : AddCircle (2 * π)))) -
          (Γ : ℂ) * (E_t * u'' (θ : AddCircle (2 * π))) := by
      dsimp only [ψ]
      simp only [ContinuousMap.add_apply, ContinuousMap.neg_apply, ContinuousMap.mul_apply,
        ContinuousMap.smul_apply, smul_eq_mul]; ring
    rw [hS_def, ← hS_real Γ (u'' (θ : AddCircle (2 * π))), hS_def, ← Complex.add_re,
      ← Complex.sub_re]
    rw [show μ * E_t * u (θ : AddCircle (2 * π)) +
          E_t * ((b' (θ : AddCircle (2 * π)) * u (θ : AddCircle (2 * π)) +
              b (θ : AddCircle (2 * π)) * u' (θ : AddCircle (2 * π))) -
            pℂ.2 * (ρc' (θ : AddCircle (2 * π)) * w (θ : AddCircle (2 * π)) +
              ρc (θ : AddCircle (2 * π)) * w' (θ : AddCircle (2 * π)))) -
          E_t * ((Γ : ℂ) * u'' (θ : AddCircle (2 * π))) =
        E_t * (μ * u (θ : AddCircle (2 * π)) - ψ (θ : AddCircle (2 * π))) by
      rw [hsub]; ring]

/-- Decoupling of the homogeneous Gâteaux derivative of `fpOperator` around `ρ_h` onto
`homogLinearisedOp` on time-exponential Sobolev perturbations `Re(exp(μ t) φ(θ))`. -/
theorem hasDerivAt_fpOperator_branch_homog_mode {R : ℝ} (hR : 0 < R) (v₀ F : ℝ) (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : 0 < Γ) (γ₀ : ℝ) (φ : CircleSobolev 3 ℂ) (hmean : φ.coeff 0 = 0) (μ : ℂ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      ∃ ψ : C(AddCircle (2 * π), ℂ),
        CircleSobolev.ofContinuousMap (2 * π) ψ =
          homogLinearisedOp F hF hΓ.ne' 1 γ₀ ((p.1 : ℂ), (p.2 : ℂ))
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ∧
        ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
          HasDerivAt
            (fun ε : ℝ ↦ fpOperator v₀ F p.1 p.2 Γ (alignmentInteraction .full R)
              (fun s _ θ' ↦ branchDensity F hF hΓ.ne' 1 γ₀ p.1 p.2 θ' +
                ε * (Complex.exp (μ * (s : ℂ)) *
                  CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ θ').re)
              t x θ)
            ((Complex.exp (μ * (t : ℂ)) *
              (μ * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
                (θ : AddCircle (2 * π)) - ψ (θ : AddCircle (2 * π)))).re)
            0 :=
  (hasDerivAt_fpOperator_branch_homog_mode_forall hR v₀ F hF hΓ γ₀).mono fun _ hp ↦ hp φ hmean μ

/-- Vanishing of the Gâteaux linearisation of `fpOperator` around `ρ_h` on every eigenpair
`(φ, μ)` of `homogLinearisedOp`. -/
theorem fpOperator_branch_homog_linearised_zero_of_eigenpair {R : ℝ} (hR : 0 < R) (v₀ F : ℝ)
    (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) (γ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀), ∀ (φ : CircleSobolev 3 ℂ) (μ : ℂ),
      φ.coeff 0 = 0 →
      homogLinearisedOp F hF hΓ.ne' 1 γ₀ ((p.1 : ℂ), (p.2 : ℂ))
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 3) φ →
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
        HasDerivAt
          (fun ε : ℝ ↦ fpOperator v₀ F p.1 p.2 Γ (alignmentInteraction .full R)
            (fun s _ θ' ↦ branchDensity F hF hΓ.ne' 1 γ₀ p.1 p.2 θ' +
              ε * (Complex.exp (μ * (s : ℂ)) *
                CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ θ').re)
            t x θ)
          0 0 := by
  filter_upwards [hasDerivAt_fpOperator_branch_homog_mode_forall hR v₀ F hF hΓ γ₀]
    with p hp φ μ hmean heig t x θ
  obtain ⟨ψ, hψ_op, hder⟩ := hp φ hmean μ
  have hψ_eq : ψ = μ • CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ := by
    apply CircleSobolev.ofContinuousMap_injective (T := 2 * π)
    rw [hψ_op, heig, map_smul, CircleSobolev.ofContinuousMap_toContinuousMap]
  refine (hder t x θ).congr_deriv ?_
  rw [hψ_eq, ContinuousMap.smul_apply, smul_eq_mul, sub_self, mul_zero, Complex.zero_re]

/-- Vanishing of the Gâteaux linearisation of `fpOperator` around `ρ_h` along the analytic
eigenpair branch `(eigenvecBranchℂ, eigenvalueBranchℂ)` for real `(h, γ)` near `(0, γ₀)`. -/
theorem fpOperator_branch_homog_linearised_zero_eigenvecBranch {R : ℝ} (hR : 0 < R) (v₀ F : ℝ)
    (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) (γ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀), ∃ φ₃ : CircleSobolev 3 ℂ,
      CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ₃ =
        eigenvecBranchℂ hF hΓ.ne' 1 γ₀ ((p.1 : ℂ), (p.2 : ℂ)) ∧
      φ₃.coeff 0 = 0 ∧ φ₃ ≠ 0 ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
        HasDerivAt
          (fun ε : ℝ ↦ fpOperator v₀ F p.1 p.2 Γ (alignmentInteraction .full R)
            (fun s _ θ' ↦ branchDensity F hF hΓ.ne' 1 γ₀ p.1 p.2 θ' +
              ε * (Complex.exp (eigenvalueBranchℂ hF hΓ.ne' 1 γ₀ ((p.1 : ℂ), (p.2 : ℂ)) *
                  (s : ℂ)) *
                CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ₃ θ').re)
            t x θ)
          0 0 := by
  filter_upwards [fpOperator_branch_homog_linearised_zero_of_eigenpair hR v₀ F hF hΓ γ₀,
    (tendsto_ofReal_prod_nhds γ₀).eventually (exists_circleSobolev3_eigenvecBranchℂ hF hΓ.ne' 1 γ₀),
    (tendsto_ofReal_prod_nhds γ₀).eventually (homogLinearisedOp_eigenpair hF hΓ.ne' 1 γ₀)]
    with p hzero ⟨φ₃, hinc, hmean, hne⟩ heig
  refine ⟨φ₃, hinc, hmean, hne, fun t x θ ↦ hzero φ₃ _ hmean ?_ t x θ⟩
  rw [hinc, heig, ← hinc, CircleSobolev.inclusion_inclusion]

/-! ### Part 3: Concrete intended-domain non-vacuity witnesses -/

private theorem single_one_mem_three_ne_zero :
    CircleSobolev.single (s := 3) (1 : ℤ) (1 : ℂ) ≠ 0 := by
  intro h0
  have hc := congrArg (fun u : CircleSobolev 3 ℂ ↦ u.coeff 1) h0
  simp [CircleSobolev.coeff_single] at hc

private theorem exists_nonzero_h_slice {P : ℝ × ℝ → Prop} {γ₀ : ℝ}
    (hP : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀), P p) :
    ∃ h : ℝ, h ≠ 0 ∧ P (h, γ₀) := by
  have hcont : ContinuousAt (fun h : ℝ ↦ (h, γ₀)) 0 := continuousAt_id.prodMk continuousAt_const
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.tendsto.eventually hP)
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
  exact ⟨δ / 2, (half_pos hδ).ne', hball hdist⟩

/-- Concrete non-vacuity witness at `(v₀, F, Γ, R, γ₀) = (1, 1, 1, 1, 2)` with
`φ = CircleSobolev.single 1 1` and nonzero confinement `h ≠ 0`, jointly instantiating
`branchDensity_fpOperator_zero` and `hasDerivAt_fpOperator_branch_homog_mode`. -/
theorem nonvacuity_fpOperator_branch_homog_mode :
    let φ : CircleSobolev 3 ℂ := CircleSobolev.single 1 1
    φ ≠ 0 ∧ φ.coeff 0 = 0 ∧
      ∃ h : ℝ, h ≠ 0 ∧
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
          fpOperator 1 1 h 2 1 (alignmentInteraction .full 1)
            (fun _ _ θ' ↦ branchDensity 1 (one_ne_zero : (1 : ℝ) ≠ 0)
              (one_ne_zero : (1 : ℝ) ≠ 0) 1 2 h 2 θ') t x θ = 0) ∧
        ∃ ψ : C(AddCircle (2 * π), ℂ),
          CircleSobolev.ofContinuousMap (2 * π) ψ =
            homogLinearisedOp 1 (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 1 2
              ((h : ℂ), (2 : ℂ)) (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ∧
          ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
            HasDerivAt
              (fun ε : ℝ ↦ fpOperator 1 1 h 2 1 (alignmentInteraction .full 1)
                (fun s _ θ' ↦ branchDensity 1 (one_ne_zero : (1 : ℝ) ≠ 0)
                  (one_ne_zero : (1 : ℝ) ≠ 0) 1 2 h 2 θ' +
                  ε * (Complex.exp (-Complex.I * (s : ℂ)) *
                    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
                      θ').re)
                t x θ)
              ((Complex.exp (-Complex.I * (t : ℂ)) *
                (-Complex.I * CircleSobolev.toContinuousMap (2 * π)
                  (by norm_num : (1 : ℝ) / 2 < 3) φ
                  (θ : AddCircle (2 * π)) - ψ (θ : AddCircle (2 * π)))).re)
              0 := by
  let φ : CircleSobolev 3 ℂ := CircleSobolev.single 1 1
  have hmean : φ.coeff 0 = 0 := by simp [φ, CircleSobolev.coeff_single]
  have hfp := branchDensity_fpOperator_zero (one_ne_zero : (1 : ℝ) ≠ 0) (zero_lt_one : (0 : ℝ) < 1)
    (zero_lt_one : (0 : ℝ) < 1) 1 2
  have hmod := hasDerivAt_fpOperator_branch_homog_mode (zero_lt_one : (0 : ℝ) < 1) 1 1
    (one_ne_zero : (1 : ℝ) ≠ 0) (zero_lt_one : (0 : ℝ) < 1) 2 φ hmean (-Complex.I)
  obtain ⟨h, hh, h1, h2⟩ := exists_nonzero_h_slice (hfp.and hmod)
  exact ⟨single_one_mem_three_ne_zero, hmean, h, hh, h1, h2⟩

/-- Concrete non-vacuity witness at `(v₀, F, Γ, R, γ₀) = (1, 1, 1, 1, 2)` exhibiting a genuine
nonzero confinement parameter `h ≠ 0` along the analytic eigenpair branch `eigenvecBranchℂ` where
the stationary branch solves `fpOperator = 0` and the homogeneous Gâteaux derivative vanishes
identically. -/
theorem nonvacuity_fpOperator_branch_homog_eigenvecBranch :
    ∃ h : ℝ, h ≠ 0 ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
        fpOperator 1 1 h 2 1 (alignmentInteraction .full 1)
          (fun _ _ θ' ↦ branchDensity 1 (one_ne_zero : (1 : ℝ) ≠ 0)
            (one_ne_zero : (1 : ℝ) ≠ 0) 1 2 h 2 θ') t x θ = 0) ∧
      ∃ φ₃ : CircleSobolev 3 ℂ,
        CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ₃ =
          eigenvecBranchℂ (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 1 2
            ((h : ℂ), (2 : ℂ)) ∧
        φ₃.coeff 0 = 0 ∧ φ₃ ≠ 0 ∧
        ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
          HasDerivAt
            (fun ε : ℝ ↦ fpOperator 1 1 h 2 1 (alignmentInteraction .full 1)
              (fun s _ θ' ↦ branchDensity 1 (one_ne_zero : (1 : ℝ) ≠ 0)
                (one_ne_zero : (1 : ℝ) ≠ 0) 1 2 h 2 θ' +
                ε * (Complex.exp (eigenvalueBranchℂ (one_ne_zero : (1 : ℝ) ≠ 0)
                    (one_ne_zero : (1 : ℝ) ≠ 0) 1 2 ((h : ℂ), (2 : ℂ)) * (s : ℂ)) *
                  CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ₃
                    θ').re)
              t x θ)
            0 0 := by
  have hfp := branchDensity_fpOperator_zero (one_ne_zero : (1 : ℝ) ≠ 0) (zero_lt_one : (0 : ℝ) < 1)
    (zero_lt_one : (0 : ℝ) < 1) 1 2
  have heig := fpOperator_branch_homog_linearised_zero_eigenvecBranch (zero_lt_one : (0 : ℝ) < 1)
    1 1 (one_ne_zero : (1 : ℝ) ≠ 0) (zero_lt_one : (0 : ℝ) < 1) 2
  exact exists_nonzero_h_slice (hfp.and heig)

end Papers.arxiv_2603_18185
