module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Kieran Ricardo, Oswald
   Knoth, Peter Spichtinger, Hendrik Ranocha, "Entropy-Stable and Well-Balanced Discontinuous
   Galerkin Methods for the Compressible Euler Equations in Vector-Invariant Form",
   arXiv:2610.05820, https://arxiv.org/abs/2610.05820. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.NonconservativeFlux
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2610_05820.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compressible Euler Equations in Vector-Invariant Form: Entropy Analysis

Continuous and semidiscrete mathematical entropy analysis for the compressible Euler equations in
vector-invariant form from `arXiv:2610.05820`
(`2_vector_invariant_form.tex`, Section 2 and Subsection 2.1),
proved under standard Lean axioms.

## Main declarations

* **Compact nonconservative PDE equivalence**: `viCartesianResidual2D`, `viNonconsResidual2D`,
  `hasDerivAt_exnerPressure`, `hasDerivAt_pressure`, `hasDerivAt_viPhysFlux_zero`,
  `hasDerivAt_viPhysFlux_one`, `hasDerivAt_viPhysNonconsVec_zero`,
  `hasDerivAt_viPhysNonconsVec_one`, `viNonconsResidual2D_eq_viCartesianResidual2D`,
  `viNonconsForm_iff_cartesianForm_2d`.
* **2D entropy gradients and smooth conservation laws**: `hasFDerivAt_totalEnergy2D`,
  `hasFDerivAt_thermoEntropy2D`, `hasDerivAt_totalEnergy2D_conservation`,
  `hasDerivAt_thermoEntropy2D_conservation`, `contact_wave_conservation_witness`.
* **1D entropy variables, Hessians, eigenvalues, and convexity**: `totalEnergy1DVars`,
  `thermoEntropy1DVars`, `hasFDerivAt_totalEnergy1D`, `hasFDerivAt_thermoEntropy1D`,
  `totalEnergy1DHessian`, `thermoEntropy1DHessian`, `hasFDerivAt_totalEnergy1DVars`,
  `hasFDerivAt_thermoEntropy1DVars`, `totalEnergy1DEigPlus`, `totalEnergy1DEigMinus`,
  `totalEnergy1DEigThermo`, `thermoEntropy1DEigPos`, `det_totalEnergy1DHessian_sub_smul`,
  `det_totalEnergy1DHessian_sub_smul_eq_zero_iff`, `totalEnergy1DHessian_mulVec_eigPlus`,
  `totalEnergy1DHessian_mulVec_eigMinus`, `totalEnergy1DHessian_mulVec_eigThermo`,
  `totalEnergy1DHessian_indefinite`, `not_convexOn_totalEnergy1D`,
  `det_thermoEntropy1DHessian_sub_smul`, `thermoEntropy1DHessian_mulVec_eigPos`,
  `thermoEntropy1DHessian_quadForm_eq_sq`, `thermoEntropy1DHessian_posSemidef`,
  `thermoEntropy1DHessian_kernel_basis`, `convexOn_thermoEntropy1D`,
  `not_strictConvexOn_thermoEntropy1D`.
* **Generalized Tadmor condition and geopotential central-flux equivalence**:
  `thm_tadmor_form3_ec`, `thm_tadmor_form3_es`, `fv2D_semidiscrete_entropy_ineq`,
  `geopotential_noncons_eq_central_diff`, `fvNonconsFluxDiff_geopotential_central_eq`,
  `tec_geopotential_jump_cancel`.

## Source correspondence

* `2_vector_invariant_form.tex`:
  - Section 2 (`\label{sec:vector_invariant_form}`, `\eqref{eq:entropy_conservation_law}`):
    continuous total-energy and thermodynamic-entropy conservation laws for smooth solutions.
  - Subsection 2.1 (`\label{sec:entropy_analysis}`, `\eqref{eq:vector_invariant_form_2d}`--
    `\eqref{eq:fv_nonconservative_form}`): equivalence between the 2D Cartesian vector-invariant
    PDE and compact nonconservative form, geopotential nonconservative vs. conservative central
    discretization, 1D entropy Hessians and eigenvalues, indefiniteness of total energy,
    convexity without strict convexity of thermodynamic entropy, and Theorem 2.1
    (`\label{th:tadmor_form3}`, `\eqref{eq:TadmorDef_form3}`).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_05820

open NumericalAnalysis.SummationByParts

/-! ### 1. Compact Nonconservative Form Equivalence in 2D Cartesian Coordinates -/

/-- Five-component residual of the 2D Cartesian vector-invariant compressible Euler system
augmented by stationary geopotential evolution `∂_t φ = 0`. -/
noncomputable def viCartesianResidual2D (cp : ℝ) (u ut ux uz : Fin 5 → ℝ)
    (dRhoV1x dRhoV3z dKx dKz dPix dPiz dRhoThetaV1x dRhoThetaV3z : ℝ) : Fin 5 → ℝ :=
  ![ut 0 + dRhoV1x + dRhoV3z,
    ut 1 + u 2 * (uz 1 - ux 2) + dKx + cp * potentialTemp (u 0) (u 3) * dPix + ux 4,
    ut 2 + u 1 * (ux 2 - uz 1) + dKz + cp * potentialTemp (u 0) (u 3) * dPiz + uz 4,
    ut 3 + dRhoThetaV1x + dRhoThetaV3z, ut 4]

theorem viCartesianResidual2D_def (cp : ℝ) (u ut ux uz : Fin 5 → ℝ)
    (dRhoV1x dRhoV3z dKx dKz dPix dPiz dRhoThetaV1x dRhoThetaV3z : ℝ) :
    viCartesianResidual2D cp u ut ux uz dRhoV1x dRhoV3z dKx dKz dPix dPiz dRhoThetaV1x
      dRhoThetaV3z =
      ![ut 0 + dRhoV1x + dRhoV3z,
        ut 1 + u 2 * (uz 1 - ux 2) + dKx + cp * potentialTemp (u 0) (u 3) * dPix + ux 4,
        ut 2 + u 1 * (ux 2 - uz 1) + dKz + cp * potentialTemp (u 0) (u 3) * dPiz + uz 4,
        ut 3 + dRhoThetaV1x + dRhoThetaV3z, ut 4] := by rfl

@[simp, grind =] theorem viCartesianResidual2D_zero (cp : ℝ) (u ut ux uz : Fin 5 → ℝ)
    (dRV1x dRV3z dKx dKz dPix dPiz dRTV1x dRTV3z : ℝ) :
    viCartesianResidual2D cp u ut ux uz dRV1x dRV3z dKx dKz dPix dPiz dRTV1x dRTV3z 0 =
      ut 0 + dRV1x + dRV3z := by rfl
@[simp, grind =] theorem viCartesianResidual2D_one (cp : ℝ) (u ut ux uz : Fin 5 → ℝ)
    (dRV1x dRV3z dKx dKz dPix dPiz dRTV1x dRTV3z : ℝ) :
    viCartesianResidual2D cp u ut ux uz dRV1x dRV3z dKx dKz dPix dPiz dRTV1x dRTV3z 1 =
      ut 1 + u 2 * (uz 1 - ux 2) + dKx + cp * potentialTemp (u 0) (u 3) * dPix + ux 4 := by rfl
@[simp, grind =] theorem viCartesianResidual2D_two (cp : ℝ) (u ut ux uz : Fin 5 → ℝ)
    (dRV1x dRV3z dKx dKz dPix dPiz dRTV1x dRTV3z : ℝ) :
    viCartesianResidual2D cp u ut ux uz dRV1x dRV3z dKx dKz dPix dPiz dRTV1x dRTV3z 2 =
      ut 2 + u 1 * (ux 2 - uz 1) + dKz + cp * potentialTemp (u 0) (u 3) * dPiz + uz 4 := by rfl
@[simp, grind =] theorem viCartesianResidual2D_three (cp : ℝ) (u ut ux uz : Fin 5 → ℝ)
    (dRV1x dRV3z dKx dKz dPix dPiz dRTV1x dRTV3z : ℝ) :
    viCartesianResidual2D cp u ut ux uz dRV1x dRV3z dKx dKz dPix dPiz dRTV1x dRTV3z 3 =
      ut 3 + dRTV1x + dRTV3z := by rfl
@[simp, grind =] theorem viCartesianResidual2D_four (cp : ℝ) (u ut ux uz : Fin 5 → ℝ)
    (dRV1x dRV3z dKx dKz dPix dPiz dRTV1x dRTV3z : ℝ) :
    viCartesianResidual2D cp u ut ux uz dRV1x dRV3z dKx dKz dPix dPiz dRTV1x dRTV3z 4 =
      ut 4 := by rfl

/-- Compact nonconservative system residual
`ut + (dfx + viPhysNonconsMat cp 0 u *ᵥ dgx) + (dfz + viPhysNonconsMat cp 1 u *ᵥ dgz)`. -/
noncomputable def viNonconsResidual2D (cp : ℝ) (u ut dfx dfz : Fin 5 → ℝ)
    (dgx dgz : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ut + (dfx + viPhysNonconsMat cp 0 u *ᵥ dgx) + (dfz + viPhysNonconsMat cp 1 u *ᵥ dgz)

theorem viNonconsResidual2D_def (cp : ℝ) (u ut dfx dfz : Fin 5 → ℝ) (dgx dgz : Fin 3 → ℝ) :
    viNonconsResidual2D cp u ut dfx dfz dgx dgz =
      ut + (dfx + viPhysNonconsMat cp 0 u *ᵥ dgx) +
        (dfz + viPhysNonconsMat cp 1 u *ᵥ dgz) := by rfl

@[simp, grind =] theorem viNonconsResidual2D_apply (cp : ℝ) (u ut dfx dfz : Fin 5 → ℝ)
    (dgx dgz : Fin 3 → ℝ) (i : Fin 5) :
    viNonconsResidual2D cp u ut dfx dfz dgx dgz i =
      ut i + (dfx i + (viPhysNonconsMat cp 0 u *ᵥ dgx) i) +
        (dfz i + (viPhysNonconsMat cp 1 u *ᵥ dgz) i) := by rfl

/-- Derivative of `exnerPressure cp cv p0` with respect to positive `mθ = ρθ`. -/
theorem hasDerivAt_exnerPressure {cp cv p0 mθ : ℝ} (hcp : cv < cp) (hp0 : 0 < p0)
    (hmθ : 0 < mθ) :
    HasDerivAt (exnerPressure cp cv p0)
      ((gasConst cp cv / cv) * exnerPressure cp cv p0 mθ / mθ) mθ := by
  have hR : 0 < gasConst cp cv := gasConst_pos hcp
  have hbase : 0 < mθ * gasConst cp cv / p0 := div_pos (mul_pos hmθ hR) hp0
  have hlin : HasDerivAt (fun s : ℝ ↦ s * gasConst cp cv / p0) (gasConst cp cv / p0) mθ := by
    simpa [mul_div_assoc] using (hasDerivAt_id mθ).mul_const (gasConst cp cv / p0)
  have hrpow := (Real.hasDerivAt_rpow_const (p := gasConst cp cv / cv)
    (Or.inl hbase.ne')).comp mθ hlin
  have hpow : (mθ * gasConst cp cv / p0) ^ (gasConst cp cv / cv - 1) * (gasConst cp cv / p0) =
      exnerPressure cp cv p0 mθ / mθ := by
    rw [exnerPressure_apply, Real.rpow_sub hbase, Real.rpow_one]
    have hmθ_ne := hmθ.ne'; have hR_ne := hR.ne'; have hp0_ne := hp0.ne'; field_simp
  have hfun : exnerPressure cp cv p0 =
      ((fun x : ℝ ↦ x ^ (gasConst cp cv / cv)) ∘ fun s ↦ s * gasConst cp cv / p0) := by
    ext s; rw [exnerPressure_apply, Function.comp_apply]
  conv => arg 1; rw [hfun]
  refine hrpow.congr_deriv ?_
  calc gasConst cp cv / cv * (mθ * gasConst cp cv / p0) ^ (gasConst cp cv / cv - 1) *
        (gasConst cp cv / p0)
      = (gasConst cp cv / cv) * ((mθ * gasConst cp cv / p0) ^ (gasConst cp cv / cv - 1) *
          (gasConst cp cv / p0)) := by ring
    _ = (gasConst cp cv / cv) * exnerPressure cp cv p0 mθ / mθ := by rw [hpow]; ring

/-- Derivative of `pressure cp cv p0` with respect to positive `mθ = ρθ`. -/
theorem hasDerivAt_pressure {cp cv p0 mθ : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (hmθ : 0 < mθ) :
    HasDerivAt (pressure cp cv p0)
      (heatRatio cp cv * gasConst cp cv * exnerPressure cp cv p0 mθ) mθ := by
  have hbase : 0 < mθ * gasConst cp cv / p0 := div_pos (mul_pos hmθ (gasConst_pos hcp)) hp0
  have hlin : HasDerivAt (fun s : ℝ ↦ s * gasConst cp cv / p0) (gasConst cp cv / p0) mθ := by
    simpa [mul_div_assoc] using (hasDerivAt_id mθ).mul_const (gasConst cp cv / p0)
  have hfun : pressure cp cv p0 = fun s ↦ p0 *
      (((fun x : ℝ ↦ x ^ heatRatio cp cv) ∘ fun y ↦ y * gasConst cp cv / p0) s) := by
    ext s; rw [pressure_apply, Function.comp_apply]
  rw [hfun]
  refine (((Real.hasDerivAt_rpow_const (p := heatRatio cp cv)
    (Or.inl hbase.ne')).comp mθ hlin).const_mul p0).congr_deriv ?_
  rw [← exnerPressure_eq_rpow_sub_one hcv.ne']
  have hp0_ne := hp0.ne'; field_simp

private lemma hasDerivAt_kineticEnergy2D_comp {γ : ℝ → Fin 5 → ℝ} {dγ : Fin 5 → ℝ} {s : ℝ}
    (hγ : HasDerivAt γ dγ s) :
    HasDerivAt (fun ξ ↦ kineticEnergy2D (γ ξ 1) (γ ξ 2))
      (γ s 1 * dγ 1 + γ s 2 * dγ 2) s := by
  have hpi := hasDerivAt_pi.mp hγ
  have hraw := (((hpi 1).mul (hpi 1)).add ((hpi 2).mul (hpi 2))).div_const 2
  have hfun : (fun ξ ↦ (((fun x ↦ γ x 1) * fun x ↦ γ x 1) +
      ((fun x ↦ γ x 2) * fun x ↦ γ x 2)) ξ / 2) =
      fun ξ ↦ kineticEnergy2D (γ ξ 1) (γ ξ 2) := by
    ext ξ; simp only [Pi.add_apply, Pi.mul_apply, kineticEnergy2D_apply]; ring
  rw [← hfun]
  exact hraw.congr_deriv (by ring)

/-- Directional derivative of `viPhysFlux 0` along a smooth curve `s ↦ γ s`. -/
theorem hasDerivAt_viPhysFlux_zero {γ : ℝ → Fin 5 → ℝ} {dγ : Fin 5 → ℝ} {s : ℝ}
    (hγ : HasDerivAt γ dγ s) :
    HasDerivAt (fun ξ ↦ viPhysFlux 0 (γ ξ))
      ![dγ 0 * γ s 1 + γ s 0 * dγ 1, γ s 1 * dγ 1 + γ s 2 * dγ 2, 0,
        dγ 3 * γ s 1 + γ s 3 * dγ 1, 0] s := by
  have hpi := hasDerivAt_pi.mp hγ
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simp only [Fin.zero_eta, viPhysFlux_zero, dirVel2D_zero, Matrix.cons_val_zero]
    exact (hpi 0).mul (hpi 1)
  · simp only [Fin.mk_one, viPhysFlux_one, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hasDerivAt_kineticEnergy2D_comp hγ
  · simp only [Fin.reduceFinMk, viPhysFlux_two, ↓reduceIte, Matrix.cons_val]
    exact hasDerivAt_const s 0
  · simp only [Fin.reduceFinMk, viPhysFlux_three, dirVel2D_zero, Matrix.cons_val]
    exact (hpi 3).mul (hpi 1)
  · simp only [Fin.reduceFinMk, viPhysFlux_four, Matrix.cons_val]
    exact hasDerivAt_const s 0

/-- Directional derivative of `viPhysFlux 1` along a smooth curve `s ↦ γ s`. -/
theorem hasDerivAt_viPhysFlux_one {γ : ℝ → Fin 5 → ℝ} {dγ : Fin 5 → ℝ} {s : ℝ}
    (hγ : HasDerivAt γ dγ s) :
    HasDerivAt (fun ζ ↦ viPhysFlux 1 (γ ζ))
      ![dγ 0 * γ s 2 + γ s 0 * dγ 2, 0, γ s 1 * dγ 1 + γ s 2 * dγ 2,
        dγ 3 * γ s 2 + γ s 3 * dγ 2, 0] s := by
  have hpi := hasDerivAt_pi.mp hγ
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simp only [Fin.zero_eta, viPhysFlux_zero, dirVel2D_one, Matrix.cons_val_zero]
    exact (hpi 0).mul (hpi 2)
  · simp only [Fin.mk_one, viPhysFlux_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_one,
      Matrix.cons_val_zero]; exact hasDerivAt_const s 0
  · simp only [Fin.reduceFinMk, viPhysFlux_two, one_ne_zero, ↓reduceIte, Matrix.cons_val]
    exact hasDerivAt_kineticEnergy2D_comp hγ
  · simp only [Fin.reduceFinMk, viPhysFlux_three, dirVel2D_one, Matrix.cons_val]
    exact (hpi 3).mul (hpi 2)
  · simp only [Fin.reduceFinMk, viPhysFlux_four, Matrix.cons_val]
    exact hasDerivAt_const s 0

/-- Directional derivative of `viPhysNonconsVec cp cv p0 0` along an admissible smooth curve. -/
theorem hasDerivAt_viPhysNonconsVec_zero {cp cv p0 : ℝ} (hcp : cv < cp) (hp0 : 0 < p0)
    {γ : ℝ → Fin 5 → ℝ} {dγ : Fin 5 → ℝ} {s : ℝ} (hγ : HasDerivAt γ dγ s)
    (hadm : γ s ∈ admissibleAugSet2D) :
    HasDerivAt (fun ξ ↦ viPhysNonconsVec cp cv p0 0 (γ ξ))
      ![dγ 2, (gasConst cp cv / cv) * exnerPressure cp cv p0 (γ s 3) / γ s 3 * dγ 3, dγ 4] s := by
  rw [hasDerivAt_pi] at hγ ⊢; intro i; fin_cases i
  · simp only [Fin.zero_eta, viPhysNonconsVec_zero, ↓reduceIte, Matrix.cons_val_zero]; exact hγ 2
  · simp only [Fin.mk_one, viPhysNonconsVec_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (hasDerivAt_exnerPressure hcp hp0 (mem_admissibleAugSet2D_iff.mp hadm).2).comp s (hγ 3)
  · simp only [Fin.reduceFinMk, viPhysNonconsVec_two, Matrix.cons_val]; exact hγ 4

/-- Directional derivative of `viPhysNonconsVec cp cv p0 1` along an admissible smooth curve. -/
theorem hasDerivAt_viPhysNonconsVec_one {cp cv p0 : ℝ} (hcp : cv < cp) (hp0 : 0 < p0)
    {γ : ℝ → Fin 5 → ℝ} {dγ : Fin 5 → ℝ} {s : ℝ} (hγ : HasDerivAt γ dγ s)
    (hadm : γ s ∈ admissibleAugSet2D) :
    HasDerivAt (fun ζ ↦ viPhysNonconsVec cp cv p0 1 (γ ζ))
      ![dγ 1, (gasConst cp cv / cv) * exnerPressure cp cv p0 (γ s 3) / γ s 3 * dγ 3, dγ 4] s := by
  rw [hasDerivAt_pi] at hγ ⊢; intro i; fin_cases i
  · simp only [Fin.zero_eta, viPhysNonconsVec_zero, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero]
    exact hγ 1
  · simp only [Fin.mk_one, viPhysNonconsVec_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (hasDerivAt_exnerPressure hcp hp0 (mem_admissibleAugSet2D_iff.mp hadm).2).comp s (hγ 3)
  · simp only [Fin.reduceFinMk, viPhysNonconsVec_two, Matrix.cons_val]; exact hγ 4

/-- Componentwise identity between the compact nonconservative residual `viNonconsResidual2D`
and the 2D Cartesian PDE residual `viCartesianResidual2D` along any smooth trajectory. -/
theorem viNonconsResidual2D_eq_viCartesianResidual2D {cp cv p0 : ℝ} (hcp : cv < cp)
    (hp0 : 0 < p0) {u : ℝ → ℝ → ℝ → Fin 5 → ℝ} {t x z : ℝ} {ut ux uz dfx dfz : Fin 5 → ℝ}
    {dgx dgz : Fin 3 → ℝ} {dRhoV1x dRhoV3z dKx dKz dPix dPiz dRhoThetaV1x dRhoThetaV3z : ℝ}
    (hadm : u t x z ∈ admissibleAugSet2D)
    (hux : HasDerivAt (fun ξ ↦ u t ξ z) ux x) (huz : HasDerivAt (fun ζ ↦ u t x ζ) uz z)
    (hdfx : HasDerivAt (fun ξ ↦ viPhysFlux 0 (u t ξ z)) dfx x)
    (hdfz : HasDerivAt (fun ζ ↦ viPhysFlux 1 (u t x ζ)) dfz z)
    (hdgx : HasDerivAt (fun ξ ↦ viPhysNonconsVec cp cv p0 0 (u t ξ z)) dgx x)
    (hdgz : HasDerivAt (fun ζ ↦ viPhysNonconsVec cp cv p0 1 (u t x ζ)) dgz z)
    (hRhoV1x : HasDerivAt (fun ξ ↦ u t ξ z 0 * u t ξ z 1) dRhoV1x x)
    (hRhoV3z : HasDerivAt (fun ζ ↦ u t x ζ 0 * u t x ζ 2) dRhoV3z z)
    (hKx : HasDerivAt (fun ξ ↦ kineticEnergy2D (u t ξ z 1) (u t ξ z 2)) dKx x)
    (hKz : HasDerivAt (fun ζ ↦ kineticEnergy2D (u t x ζ 1) (u t x ζ 2)) dKz z)
    (hPix : HasDerivAt (fun ξ ↦ exnerPressure cp cv p0 (u t ξ z 3)) dPix x)
    (hPiz : HasDerivAt (fun ζ ↦ exnerPressure cp cv p0 (u t x ζ 3)) dPiz z)
    (hRhoThetaV1x : HasDerivAt (fun ξ ↦ u t ξ z 3 * u t ξ z 1) dRhoThetaV1x x)
    (hRhoThetaV3z : HasDerivAt (fun ζ ↦ u t x ζ 3 * u t x ζ 2) dRhoThetaV3z z) :
    viNonconsResidual2D cp (u t x z) ut dfx dfz dgx dgz =
      viCartesianResidual2D cp (u t x z) ut ux uz dRhoV1x dRhoV3z dKx dKz dPix dPiz
        dRhoThetaV1x dRhoThetaV3z := by
  have hdfx_eq := hdfx.unique (hasDerivAt_viPhysFlux_zero hux)
  have hdfz_eq := hdfz.unique (hasDerivAt_viPhysFlux_one huz)
  have hdgx_eq := hdgx.unique (hasDerivAt_viPhysNonconsVec_zero hcp hp0 hux hadm)
  have hdgz_eq := hdgz.unique (hasDerivAt_viPhysNonconsVec_one hcp hp0 huz hadm)
  have hux_pi := hasDerivAt_pi.mp hux; have huz_pi := hasDerivAt_pi.mp huz
  have hmθ : 0 < u t x z 3 := (mem_admissibleAugSet2D_iff.mp hadm).2
  have eqRV1 := hRhoV1x.unique ((hux_pi 0).mul (hux_pi 1))
  have eqRV3 := hRhoV3z.unique ((huz_pi 0).mul (huz_pi 2))
  have eqRTV1 := hRhoThetaV1x.unique ((hux_pi 3).mul (hux_pi 1))
  have eqRTV3 := hRhoThetaV3z.unique ((huz_pi 3).mul (huz_pi 2))
  have eqPix := hPix.unique ((hasDerivAt_exnerPressure hcp hp0 hmθ).comp x (hux_pi 3))
  have eqPiz := hPiz.unique ((hasDerivAt_exnerPressure hcp hp0 hmθ).comp z (huz_pi 3))
  have eqKx := hKx.unique (hasDerivAt_kineticEnergy2D_comp hux)
  have eqKz := hKz.unique (hasDerivAt_kineticEnergy2D_comp huz)
  subst hdfx_eq hdfz_eq hdgx_eq hdgz_eq eqRV1 eqRV3 eqRTV1 eqRTV3 eqPix eqPiz eqKx eqKz
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, viNonconsResidual2D_apply,
      viPhysNonconsMat_apply, viNonconsMatFrom_mulVec_zero, viNonconsMatFrom_mulVec_one,
      viNonconsMatFrom_mulVec_two, viNonconsMatFrom_mulVec_three, viNonconsMatFrom_mulVec_four,
      viCartesianResidual2D_zero, viCartesianResidual2D_one, viCartesianResidual2D_two,
      viCartesianResidual2D_three, viCartesianResidual2D_four, ↓reduceIte, one_ne_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Equivalence between the compact nonconservative 2D Euler system and the componentwise
Cartesian vector-invariant PDE system with stationary geopotential. -/
theorem viNonconsForm_iff_cartesianForm_2d {cp cv p0 : ℝ} (hcp : cv < cp) (hp0 : 0 < p0)
    {u : ℝ → ℝ → ℝ → Fin 5 → ℝ} {t x z : ℝ} {ut ux uz dfx dfz : Fin 5 → ℝ}
    {dgx dgz : Fin 3 → ℝ} {dRhoV1x dRhoV3z dKx dKz dPix dPiz dRhoThetaV1x dRhoThetaV3z : ℝ}
    (hadm : u t x z ∈ admissibleAugSet2D)
    (hux : HasDerivAt (fun ξ ↦ u t ξ z) ux x) (huz : HasDerivAt (fun ζ ↦ u t x ζ) uz z)
    (hdfx : HasDerivAt (fun ξ ↦ viPhysFlux 0 (u t ξ z)) dfx x)
    (hdfz : HasDerivAt (fun ζ ↦ viPhysFlux 1 (u t x ζ)) dfz z)
    (hdgx : HasDerivAt (fun ξ ↦ viPhysNonconsVec cp cv p0 0 (u t ξ z)) dgx x)
    (hdgz : HasDerivAt (fun ζ ↦ viPhysNonconsVec cp cv p0 1 (u t x ζ)) dgz z)
    (hRhoV1x : HasDerivAt (fun ξ ↦ u t ξ z 0 * u t ξ z 1) dRhoV1x x)
    (hRhoV3z : HasDerivAt (fun ζ ↦ u t x ζ 0 * u t x ζ 2) dRhoV3z z)
    (hKx : HasDerivAt (fun ξ ↦ kineticEnergy2D (u t ξ z 1) (u t ξ z 2)) dKx x)
    (hKz : HasDerivAt (fun ζ ↦ kineticEnergy2D (u t x ζ 1) (u t x ζ 2)) dKz z)
    (hPix : HasDerivAt (fun ξ ↦ exnerPressure cp cv p0 (u t ξ z 3)) dPix x)
    (hPiz : HasDerivAt (fun ζ ↦ exnerPressure cp cv p0 (u t x ζ 3)) dPiz z)
    (hRhoThetaV1x : HasDerivAt (fun ξ ↦ u t ξ z 3 * u t ξ z 1) dRhoThetaV1x x)
    (hRhoThetaV3z : HasDerivAt (fun ζ ↦ u t x ζ 3 * u t x ζ 2) dRhoThetaV3z z) :
    ut + (dfx + viPhysNonconsMat cp 0 (u t x z) *ᵥ dgx) +
        (dfz + viPhysNonconsMat cp 1 (u t x z) *ᵥ dgz) = 0 ↔
      ut 0 + dRhoV1x + dRhoV3z = 0 ∧
      ut 1 + u t x z 2 * (uz 1 - ux 2) + dKx +
        cp * potentialTemp (u t x z 0) (u t x z 3) * dPix + ux 4 = 0 ∧
      ut 2 + u t x z 1 * (ux 2 - uz 1) + dKz +
        cp * potentialTemp (u t x z 0) (u t x z 3) * dPiz + uz 4 = 0 ∧
      ut 3 + dRhoThetaV1x + dRhoThetaV3z = 0 ∧ ut 4 = 0 := by
  have heq := viNonconsResidual2D_eq_viCartesianResidual2D hcp hp0 hadm hux huz hdfx hdfz hdgx
    hdgz hRhoV1x hRhoV3z hKx hKz hPix hPiz hRhoThetaV1x hRhoThetaV3z (ut := ut)
  rw [← viNonconsResidual2D_def, heq]
  refine ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2, congr_fun h 3, congr_fun h 4⟩,
    fun ⟨h0, h1, h2, h3, h4⟩ ↦ ?_⟩
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-! ### 2. 2D Entropy Variables as Exact Fréchet Derivatives and Smooth Conservation Laws -/

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {u : E} (hf : HasFDerivAt f f' u)
    (hg : HasFDerivAt g g' u) (hgu : g u ≠ 0) :
    HasFDerivAt (fun v ↦ f v / g v) ((g u)⁻¹ • f' - (f u / g u ^ 2) • g') u := by
  have hmul := hf.mul ((hasDerivAt_inv hgu).comp_hasFDerivAt u hg)
  have hfun : (f * ((fun y : ℝ ↦ y⁻¹) ∘ g)) = fun v ↦ f v / g v := by
    ext v; simp [div_eq_mul_inv]
  rw [hfun] at hmul
  refine hmul.congr_fderiv ?_; ext dv
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  field_simp; ring

private lemma hasFDerivAt_specificEntropy_proj {m : ℕ} {cp cv p0 : ℝ} (hcv : 0 < cv)
    (hcp : cv < cp) (hp0 : 0 < p0) (iRho iTheta : Fin m) {u : Fin m → ℝ}
    (hρ : 0 < u iRho) (hmθ : 0 < u iTheta) :
    HasFDerivAt (fun v : Fin m → ℝ ↦ specificEntropy cp cv p0 (v iRho) (v iTheta))
      (-(heatRatio cp cv / u iRho) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) iRho +
        (heatRatio cp cv / u iTheta) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) iTheta) u := by
  let pRho : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) iRho
  let pTheta : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) iTheta
  have hP_pos : 0 < pressure cp cv p0 (u iTheta) := pressure_pos hcp hp0 hmθ
  have hQ_pos : 0 < (u iRho) ^ heatRatio cp cv := Real.rpow_pos_of_pos hρ _
  have hdP : HasFDerivAt (fun v : Fin m → ℝ ↦ pressure cp cv p0 (v iTheta))
      ((heatRatio cp cv * pressure cp cv p0 (u iTheta) / u iTheta) • pTheta) u := by
    refine ((hasDerivAt_pressure hcv hcp hp0 hmθ).comp_hasFDerivAt u
      pTheta.hasFDerivAt).congr_fderiv ?_
    ext dv; simp only [smul_apply, smul_eq_mul, pressure_eq_mul_exnerPressure hcv hcp hp0 hmθ]
    have hmθ_ne := hmθ.ne'; field_simp
  have hdQ : HasFDerivAt (fun v : Fin m → ℝ ↦ (v iRho) ^ heatRatio cp cv)
      ((heatRatio cp cv * (u iRho) ^ heatRatio cp cv / u iRho) • pRho) u := by
    refine ((Real.hasDerivAt_rpow_const (p := heatRatio cp cv)
      (Or.inl hρ.ne')).comp_hasFDerivAt u pRho.hasFDerivAt).congr_fderiv ?_
    ext dv; simp only [smul_apply, smul_eq_mul, Real.rpow_sub hρ, Real.rpow_one]; ring
  have hlog := (hasFDerivAt_div_real hdP hdQ hQ_pos.ne').log (div_pos hP_pos hQ_pos).ne'
  have hfun : (fun v : Fin m → ℝ ↦ Real.log (pressure cp cv p0 (v iTheta) /
      (v iRho) ^ heatRatio cp cv)) =
      fun v : Fin m → ℝ ↦ specificEntropy cp cv p0 (v iRho) (v iTheta) := by
    ext v; rw [specificEntropy_apply]
  rw [hfun] at hlog; refine hlog.congr_fderiv ?_; ext dv
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  have hP_ne := hP_pos.ne'; have hQ_ne := hQ_pos.ne'
  have hρ_ne := hρ.ne'; have hmθ_ne := hmθ.ne'
  field_simp; ring

/-- Exact Fréchet derivative of the 2D total energy `totalEnergy2D` on `admissibleAugSet2D`,
identifying `totalEnergyEntropyVars` as the gradient `U_{ρE}'(u)`. -/
theorem hasFDerivAt_totalEnergy2D {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    {u : Fin 5 → ℝ} (hu : u ∈ admissibleAugSet2D) :
    HasFDerivAt (totalEnergy2D cp cv p0)
      (∑ i : Fin 5, totalEnergyEntropyVars cp cv p0 u i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) u := by
  have hmθ : 0 < u 3 := (mem_admissibleAugSet2D_iff.mp hu).2
  let pr := fun i : Fin 5 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
  have hpr : ∀ j : Fin 5, HasFDerivAt (fun v : Fin 5 → ℝ ↦ v j) (pr j) u :=
    fun j ↦ (pr j).hasFDerivAt
  have hp : HasFDerivAt (fun v : Fin 5 → ℝ ↦ pressure cp cv p0 (v 3) / (heatRatio cp cv - 1))
      ((cp * exnerPressure cp cv p0 (u 3)) • pr 3) u := by
    refine (((hasDerivAt_pressure hcv hcp hp0 hmθ).div_const
      (heatRatio cp cv - 1)).comp_hasFDerivAt u (hpr 3)).congr_fderiv ?_
    ext dv; simp only [smul_apply, smul_eq_mul, ← cp_mul_heatRatio_sub_one hcv.ne']
    have hsub_ne := (heatRatio_sub_one_pos hcv hcp).ne'; field_simp
  have hK : HasFDerivAt (fun v : Fin 5 → ℝ ↦ v 0 * kineticEnergy2D (v 1) (v 2))
      (kineticEnergy2D (u 1) (u 2) • pr 0 + (u 0 * u 1) • pr 1 + (u 0 * u 2) • pr 2) u := by
    have hprod := (hpr 0).mul ((((hpr 1).mul (hpr 1)).add
      ((hpr 2).mul (hpr 2))).const_smul (2⁻¹ : ℝ))
    have hfun : ((fun v : Fin 5 → ℝ ↦ v 0) * ((2⁻¹ : ℝ) •
        ((fun v : Fin 5 → ℝ ↦ v 1) * (fun v : Fin 5 → ℝ ↦ v 1) +
          (fun v : Fin 5 → ℝ ↦ v 2) * (fun v : Fin 5 → ℝ ↦ v 2)))) =
        fun v : Fin 5 → ℝ ↦ v 0 * kineticEnergy2D (v 1) (v 2) := by
      ext v; simp only [Pi.mul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        kineticEnergy2D_apply]; ring
    rw [hfun] at hprod; refine hprod.congr_fderiv ?_; ext dv
    simp only [pr, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul, kineticEnergy2D_apply]; ring
  have hφ : HasFDerivAt (fun v : Fin 5 → ℝ ↦ v 0 * v 4) (u 4 • pr 0 + u 0 • pr 4) u := by
    refine ((hpr 0).mul (hpr 4)).congr_fderiv ?_
    ext dv; simp only [pr, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have htot := (hp.add hK).add hφ
  have hfun : (((fun v : Fin 5 → ℝ ↦ pressure cp cv p0 (v 3) / (heatRatio cp cv - 1)) +
      fun v : Fin 5 → ℝ ↦ v 0 * kineticEnergy2D (v 1) (v 2)) +
      fun v : Fin 5 → ℝ ↦ v 0 * v 4) = totalEnergy2D cp cv p0 := by
    ext v; rw [totalEnergy2D_apply]; rfl
  rw [hfun] at htot; refine htot.congr_fderiv ?_; ext dv; rw [Fin.sum_univ_five]
  simp only [pr, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    totalEnergyEntropyVars_zero, totalEnergyEntropyVars_one, totalEnergyEntropyVars_two,
    totalEnergyEntropyVars_three, totalEnergyEntropyVars_four, smul_eq_mul]; ring

/-- Applying the Fréchet derivative of `totalEnergy2D` equals the dot product with
`totalEnergyEntropyVars`. -/
theorem totalEnergy2D_fderiv_apply (cp cv p0 : ℝ) (u du : Fin 5 → ℝ) :
    (∑ i : Fin 5, totalEnergyEntropyVars cp cv p0 u i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) du =
      totalEnergyEntropyVars cp cv p0 u ⬝ᵥ du := by simp [dotProduct]

/-- Exact Fréchet derivative of the 2D mathematical thermodynamic entropy `thermoEntropy2D` on
`admissibleAugSet2D`, identifying `thermoEntropyVars` as the gradient `U_{ρs}'(u)`. -/
theorem hasFDerivAt_thermoEntropy2D {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    {u : Fin 5 → ℝ} (hu : u ∈ admissibleAugSet2D) :
    HasFDerivAt (thermoEntropy2D cp cv p0)
      (∑ i : Fin 5, thermoEntropyVars cp cv p0 u i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) u := by
  rcases mem_admissibleAugSet2D_iff.mp hu with ⟨hρ, hmθ⟩
  have hs := hasFDerivAt_specificEntropy_proj hcv hcp hp0 (0 : Fin 5) (3 : Fin 5) hρ hmθ
  have hp0' : HasFDerivAt (fun v : Fin 5 → ℝ ↦ v 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin 5)) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) (0 : Fin 5)).hasFDerivAt
  have hmul := (hp0'.mul hs).const_smul (-(heatRatio cp cv - 1)⁻¹)
  have hfun : (-(heatRatio cp cv - 1)⁻¹) • ((fun v : Fin 5 → ℝ ↦ v 0) *
      fun v : Fin 5 → ℝ ↦ specificEntropy cp cv p0 (v 0) (v 3)) = thermoEntropy2D cp cv p0 := by
    ext v; rw [thermoEntropy2D_apply]; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  rw [hfun] at hmul; refine hmul.congr_fderiv ?_; ext dv; rw [Fin.sum_univ_five]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    thermoEntropyVars_zero, thermoEntropyVars_one, thermoEntropyVars_two,
    thermoEntropyVars_three, thermoEntropyVars_four, smul_eq_mul]
  have hρ_ne := hρ.ne'; have hmθ_ne := hmθ.ne'
  have hsub_ne := (heatRatio_sub_one_pos hcv hcp).ne'
  field_simp; ring

/-- Applying the Fréchet derivative of `thermoEntropy2D` equals the dot product with
`thermoEntropyVars`. -/
theorem thermoEntropy2D_fderiv_apply (cp cv p0 : ℝ) (u du : Fin 5 → ℝ) :
    (∑ i : Fin 5, thermoEntropyVars cp cv p0 u i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) du =
      thermoEntropyVars cp cv p0 u ⬝ᵥ du := by simp [dotProduct]

private lemma hasDerivAt_totalEnergyFlux2D_dir {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) (j : Fin 2) {γ : ℝ → Fin 5 → ℝ} {dγ : Fin 5 → ℝ} {s : ℝ}
    (hγ : HasDerivAt γ dγ s) (hadm : γ s ∈ admissibleAugSet2D) :
    HasDerivAt (fun ξ ↦ totalEnergyFlux2D cp cv p0 j (γ ξ))
      ((totalEnergyEntropyVars cp cv p0 (γ s) ⬝ᵥ dγ +
          heatRatio cp cv * gasConst cp cv * exnerPressure cp cv p0 (γ s 3) * dγ 3) *
        dirVel2D j (γ s 1) (γ s 2) +
        (totalEnergy2D cp cv p0 (γ s) + pressure cp cv p0 (γ s 3)) *
          dirVel2D j (dγ 1) (dγ 2)) s := by
  have hE : HasDerivAt (fun ξ ↦ totalEnergy2D cp cv p0 (γ ξ))
      (totalEnergyEntropyVars cp cv p0 (γ s) ⬝ᵥ dγ) s :=
    ((hasFDerivAt_totalEnergy2D hcv hcp hp0 hadm).comp_hasDerivAt s hγ).congr_deriv
      (totalEnergy2D_fderiv_apply _ _ _ _ _)
  have hγ_pi := hasDerivAt_pi.mp hγ
  have hp : HasDerivAt (fun ξ ↦ pressure cp cv p0 (γ ξ 3))
      (heatRatio cp cv * gasConst cp cv * exnerPressure cp cv p0 (γ s 3) * dγ 3) s :=
    (hasDerivAt_pressure hcv hcp hp0 (mem_admissibleAugSet2D_iff.mp hadm).2).comp s (hγ_pi 3)
  have hv : HasDerivAt (fun ξ ↦ dirVel2D j (γ ξ 1) (γ ξ 2)) (dirVel2D j (dγ 1) (dγ 2)) s := by
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, dirVel2D_zero, dirVel2D_one]
    · exact hγ_pi 1
    · exact hγ_pi 2
  have hfun : (fun ξ ↦ totalEnergyFlux2D cp cv p0 j (γ ξ)) =
      (((fun ξ ↦ totalEnergy2D cp cv p0 (γ ξ)) + fun ξ ↦ pressure cp cv p0 (γ ξ 3)) *
        fun ξ ↦ dirVel2D j (γ ξ 1) (γ ξ 2)) := by
    ext ξ; simp [totalEnergyFlux2D_apply]
  rw [hfun]
  exact ((hE.add hp).mul hv).congr_deriv rfl

private lemma hasDerivAt_thermoEntropyFlux2D_dir {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) (j : Fin 2) {γ : ℝ → Fin 5 → ℝ} {dγ : Fin 5 → ℝ} {s : ℝ}
    (hγ : HasDerivAt γ dγ s) (hadm : γ s ∈ admissibleAugSet2D) :
    HasDerivAt (fun ξ ↦ thermoEntropyFlux2D cp cv p0 j (γ ξ))
      ((thermoEntropyVars cp cv p0 (γ s) ⬝ᵥ dγ) * dirVel2D j (γ s 1) (γ s 2) +
        thermoEntropy2D cp cv p0 (γ s) * dirVel2D j (dγ 1) (dγ 2)) s := by
  have hS : HasDerivAt (fun ξ ↦ thermoEntropy2D cp cv p0 (γ ξ))
      (thermoEntropyVars cp cv p0 (γ s) ⬝ᵥ dγ) s :=
    ((hasFDerivAt_thermoEntropy2D hcv hcp hp0 hadm).comp_hasDerivAt s hγ).congr_deriv
      (thermoEntropy2D_fderiv_apply _ _ _ _ _)
  have hγ_pi := hasDerivAt_pi.mp hγ
  have hv : HasDerivAt (fun ξ ↦ dirVel2D j (γ ξ 1) (γ ξ 2)) (dirVel2D j (dγ 1) (dγ 2)) s := by
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, dirVel2D_zero, dirVel2D_one]
    · exact hγ_pi 1
    · exact hγ_pi 2
  have hfun : (fun ξ ↦ thermoEntropyFlux2D cp cv p0 j (γ ξ)) =
      ((fun ξ ↦ thermoEntropy2D cp cv p0 (γ ξ)) * fun ξ ↦ dirVel2D j (γ ξ 1) (γ ξ 2)) := by
    ext ξ; simp [thermoEntropyFlux2D_apply]
  rw [hfun]
  exact hS.mul hv

/-- Smooth solutions of the 2D vector-invariant compressible Euler system in `admissibleAugSet2D`
satisfy the exact total-energy conservation law
`∂_t U_{ρE}(u) + ∂_x F^1_{ρE}(u) + ∂_z F^3_{ρE}(u) = 0`. -/
theorem hasDerivAt_totalEnergy2D_conservation {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) {u : ℝ → ℝ → ℝ → Fin 5 → ℝ} {t x z : ℝ} {ut ux uz dfx dfz : Fin 5 → ℝ}
    {dgx dgz : Fin 3 → ℝ} (hadm : u t x z ∈ admissibleAugSet2D)
    (hut : HasDerivAt (fun τ ↦ u τ x z) ut t)
    (hux : HasDerivAt (fun ξ ↦ u t ξ z) ux x) (huz : HasDerivAt (fun ζ ↦ u t x ζ) uz z)
    (hdfx : HasDerivAt (fun ξ ↦ viPhysFlux 0 (u t ξ z)) dfx x)
    (hdfz : HasDerivAt (fun ζ ↦ viPhysFlux 1 (u t x ζ)) dfz z)
    (hdgx : HasDerivAt (fun ξ ↦ viPhysNonconsVec cp cv p0 0 (u t ξ z)) dgx x)
    (hdgz : HasDerivAt (fun ζ ↦ viPhysNonconsVec cp cv p0 1 (u t x ζ)) dgz z)
    (hpde : ut + (dfx + viPhysNonconsMat cp 0 (u t x z) *ᵥ dgx) +
        (dfz + viPhysNonconsMat cp 1 (u t x z) *ᵥ dgz) = 0) :
    ∃ dEt dFx dFz : ℝ,
      HasDerivAt (fun τ ↦ totalEnergy2D cp cv p0 (u τ x z)) dEt t ∧
      HasDerivAt (fun ξ ↦ totalEnergyFlux2D cp cv p0 0 (u t ξ z)) dFx x ∧
      HasDerivAt (fun ζ ↦ totalEnergyFlux2D cp cv p0 1 (u t x ζ)) dFz z ∧
      dEt + dFx + dFz = 0 ∧
      deriv (fun τ ↦ totalEnergy2D cp cv p0 (u τ x z)) t +
        deriv (fun ξ ↦ totalEnergyFlux2D cp cv p0 0 (u t ξ z)) x +
        deriv (fun ζ ↦ totalEnergyFlux2D cp cv p0 1 (u t x ζ)) z = 0 := by
  rcases mem_admissibleAugSet2D_iff.mp hadm with ⟨hρ, hmθ⟩
  have hEt : HasDerivAt (fun τ ↦ totalEnergy2D cp cv p0 (u τ x z))
      (totalEnergyEntropyVars cp cv p0 (u t x z) ⬝ᵥ ut) t :=
    ((hasFDerivAt_totalEnergy2D hcv hcp hp0 hadm).comp_hasDerivAt t hut).congr_deriv
      (totalEnergy2D_fderiv_apply _ _ _ _ _)
  have hFx := hasDerivAt_totalEnergyFlux2D_dir hcv hcp hp0 0 hux hadm
  have hFz := hasDerivAt_totalEnergyFlux2D_dir hcv hcp hp0 1 huz hadm
  have hsum : totalEnergyEntropyVars cp cv p0 (u t x z) ⬝ᵥ ut +
      ((totalEnergyEntropyVars cp cv p0 (u t x z) ⬝ᵥ ux +
          heatRatio cp cv * gasConst cp cv * exnerPressure cp cv p0 (u t x z 3) * ux 3) *
        dirVel2D 0 (u t x z 1) (u t x z 2) +
        (totalEnergy2D cp cv p0 (u t x z) + pressure cp cv p0 (u t x z 3)) *
          dirVel2D 0 (ux 1) (ux 2)) +
      ((totalEnergyEntropyVars cp cv p0 (u t x z) ⬝ᵥ uz +
          heatRatio cp cv * gasConst cp cv * exnerPressure cp cv p0 (u t x z 3) * uz 3) *
        dirVel2D 1 (u t x z 1) (u t x z 2) +
        (totalEnergy2D cp cv p0 (u t x z) + pressure cp cv p0 (u t x z 3)) *
          dirVel2D 1 (uz 1) (uz 2)) = 0 := by
    have hdfx_eq := hdfx.unique (hasDerivAt_viPhysFlux_zero hux)
    have hdfz_eq := hdfz.unique (hasDerivAt_viPhysFlux_one huz)
    have hdgx_eq := hdgx.unique (hasDerivAt_viPhysNonconsVec_zero hcp hp0 hux hadm)
    have hdgz_eq := hdgz.unique (hasDerivAt_viPhysNonconsVec_one hcp hp0 huz hadm)
    have hut_eq : ut = -((dfx + viPhysNonconsMat cp 0 (u t x z) *ᵥ dgx) +
        (dfz + viPhysNonconsMat cp 1 (u t x z) *ᵥ dgz)) :=
      eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hpde)
    subst hdfx_eq hdfz_eq hdgx_eq hdgz_eq
    rw [hut_eq, dotProduct, dotProduct, dotProduct, Fin.sum_univ_five, Fin.sum_univ_five,
      Fin.sum_univ_five]
    have hsub_ne : cp / cv - 1 ≠ 0 := by
      rw [← heatRatio_apply]; exact (heatRatio_sub_one_pos hcv hcp).ne'
    simp only [Pi.neg_apply, Pi.add_apply, totalEnergyEntropyVars_zero,
      totalEnergyEntropyVars_one, totalEnergyEntropyVars_two, totalEnergyEntropyVars_three,
      totalEnergyEntropyVars_four, totalEnergy2D_apply, dirVel2D_zero, dirVel2D_one,
      viPhysNonconsMat_apply, viNonconsMatFrom_mulVec_zero, viNonconsMatFrom_mulVec_one,
      viNonconsMatFrom_mulVec_two, viNonconsMatFrom_mulVec_three, viNonconsMatFrom_mulVec_four,
      ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      potentialTemp_apply, kineticEnergy2D_apply, pressure_eq_mul_exnerPressure hcv hcp hp0 hmθ,
      heatRatio_apply, gasConst_apply]
    have hcv_ne := hcv.ne'; have hρ_ne := hρ.ne'; have hmθ_ne := hmθ.ne'
    field_simp; ring
  refine ⟨_, _, _, hEt, hFx, hFz, hsum, ?_⟩
  rw [hEt.deriv, hFx.deriv, hFz.deriv]; exact hsum

/-- Smooth solutions of the 2D vector-invariant compressible Euler system in `admissibleAugSet2D`
satisfy the exact thermodynamic-entropy conservation law
`∂_t U_{ρs}(u) + ∂_x F^1_{ρs}(u) + ∂_z F^3_{ρs}(u) = 0`. -/
theorem hasDerivAt_thermoEntropy2D_conservation {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) {u : ℝ → ℝ → ℝ → Fin 5 → ℝ} {t x z : ℝ} {ut ux uz dfx dfz : Fin 5 → ℝ}
    {dgx dgz : Fin 3 → ℝ} (hadm : u t x z ∈ admissibleAugSet2D)
    (hut : HasDerivAt (fun τ ↦ u τ x z) ut t)
    (hux : HasDerivAt (fun ξ ↦ u t ξ z) ux x) (huz : HasDerivAt (fun ζ ↦ u t x ζ) uz z)
    (hdfx : HasDerivAt (fun ξ ↦ viPhysFlux 0 (u t ξ z)) dfx x)
    (hdfz : HasDerivAt (fun ζ ↦ viPhysFlux 1 (u t x ζ)) dfz z)
    (hdgx : HasDerivAt (fun ξ ↦ viPhysNonconsVec cp cv p0 0 (u t ξ z)) dgx x)
    (hdgz : HasDerivAt (fun ζ ↦ viPhysNonconsVec cp cv p0 1 (u t x ζ)) dgz z)
    (hpde : ut + (dfx + viPhysNonconsMat cp 0 (u t x z) *ᵥ dgx) +
        (dfz + viPhysNonconsMat cp 1 (u t x z) *ᵥ dgz) = 0) :
    ∃ dSt dFx dFz : ℝ,
      HasDerivAt (fun τ ↦ thermoEntropy2D cp cv p0 (u τ x z)) dSt t ∧
      HasDerivAt (fun ξ ↦ thermoEntropyFlux2D cp cv p0 0 (u t ξ z)) dFx x ∧
      HasDerivAt (fun ζ ↦ thermoEntropyFlux2D cp cv p0 1 (u t x ζ)) dFz z ∧
      dSt + dFx + dFz = 0 ∧
      deriv (fun τ ↦ thermoEntropy2D cp cv p0 (u τ x z)) t +
        deriv (fun ξ ↦ thermoEntropyFlux2D cp cv p0 0 (u t ξ z)) x +
        deriv (fun ζ ↦ thermoEntropyFlux2D cp cv p0 1 (u t x ζ)) z = 0 := by
  have hmθ : 0 < u t x z 3 := (mem_admissibleAugSet2D_iff.mp hadm).2
  have hSt : HasDerivAt (fun τ ↦ thermoEntropy2D cp cv p0 (u τ x z))
      (thermoEntropyVars cp cv p0 (u t x z) ⬝ᵥ ut) t :=
    ((hasFDerivAt_thermoEntropy2D hcv hcp hp0 hadm).comp_hasDerivAt t hut).congr_deriv
      (thermoEntropy2D_fderiv_apply _ _ _ _ _)
  have hFx := hasDerivAt_thermoEntropyFlux2D_dir hcv hcp hp0 0 hux hadm
  have hFz := hasDerivAt_thermoEntropyFlux2D_dir hcv hcp hp0 1 huz hadm
  have hsum : thermoEntropyVars cp cv p0 (u t x z) ⬝ᵥ ut +
      ((thermoEntropyVars cp cv p0 (u t x z) ⬝ᵥ ux) * dirVel2D 0 (u t x z 1) (u t x z 2) +
        thermoEntropy2D cp cv p0 (u t x z) * dirVel2D 0 (ux 1) (ux 2)) +
      ((thermoEntropyVars cp cv p0 (u t x z) ⬝ᵥ uz) * dirVel2D 1 (u t x z 1) (u t x z 2) +
        thermoEntropy2D cp cv p0 (u t x z) * dirVel2D 1 (uz 1) (uz 2)) = 0 := by
    have hdfx_eq := hdfx.unique (hasDerivAt_viPhysFlux_zero hux)
    have hdfz_eq := hdfz.unique (hasDerivAt_viPhysFlux_one huz)
    have hdgx_eq := hdgx.unique (hasDerivAt_viPhysNonconsVec_zero hcp hp0 hux hadm)
    have hdgz_eq := hdgz.unique (hasDerivAt_viPhysNonconsVec_one hcp hp0 huz hadm)
    have hut_eq : ut = -((dfx + viPhysNonconsMat cp 0 (u t x z) *ᵥ dgx) +
        (dfz + viPhysNonconsMat cp 1 (u t x z) *ᵥ dgz)) :=
      eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hpde)
    subst hdfx_eq hdfz_eq hdgx_eq hdgz_eq
    rw [hut_eq, dotProduct, dotProduct, dotProduct, Fin.sum_univ_five, Fin.sum_univ_five,
      Fin.sum_univ_five]
    simp only [Pi.neg_apply, Pi.add_apply, thermoEntropyVars_zero, thermoEntropyVars_one,
      thermoEntropyVars_two, thermoEntropyVars_three, thermoEntropyVars_four,
      thermoEntropy2D_apply, dirVel2D_zero, dirVel2D_one, viPhysNonconsMat_apply,
      viNonconsMatFrom_mulVec_zero, viNonconsMatFrom_mulVec_three, viNonconsMatFrom_mulVec_four,
      zero_mul, Matrix.cons_val_zero, Matrix.cons_val]
    have hmθ_ne := hmθ.ne'; have hsub_ne := (heatRatio_sub_one_pos hcv hcp).ne'
    field_simp; ring
  refine ⟨_, _, _, hSt, hFx, hFz, hsum, ?_⟩
  rw [hSt.deriv, hFx.deriv, hFz.deriv]; exact hsum

/-- Non-stationary contact-wave witness `u(t, x, z) = (2 + x - 3t, 3, -1, 1, 0)` satisfying all
hypotheses of both 2D smooth entropy conservation laws with nonzero velocity and time
derivative. -/
theorem contact_wave_conservation_witness {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) :
    let u : ℝ → ℝ → ℝ → Fin 5 → ℝ := fun t x _ ↦ ![2 + x - 3 * t, 3, -1, 1, 0]
    u 0 0 0 ∈ admissibleAugSet2D ∧ u 0 0 0 1 ≠ 0 ∧
      deriv (fun τ ↦ totalEnergy2D cp cv p0 (u τ 0 0)) 0 ≠ 0 ∧
      deriv (fun τ ↦ totalEnergy2D cp cv p0 (u τ 0 0)) 0 +
        deriv (fun ξ ↦ totalEnergyFlux2D cp cv p0 0 (u 0 ξ 0)) 0 +
        deriv (fun ζ ↦ totalEnergyFlux2D cp cv p0 1 (u 0 0 ζ)) 0 = 0 ∧
      deriv (fun τ ↦ thermoEntropy2D cp cv p0 (u τ 0 0)) 0 +
        deriv (fun ξ ↦ thermoEntropyFlux2D cp cv p0 0 (u 0 ξ 0)) 0 +
        deriv (fun ζ ↦ thermoEntropyFlux2D cp cv p0 1 (u 0 0 ζ)) 0 = 0 := by
  intro u
  have hadm : u 0 0 0 ∈ admissibleAugSet2D := by
    rw [mem_admissibleAugSet2D_iff]; norm_num [u]
  have hut : HasDerivAt (fun τ ↦ u τ 0 0) ![-3, 0, 0, 0, 0] 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simp only [Fin.zero_eta, u, Matrix.cons_val_zero, add_zero]
      exact (((hasDerivAt_id (0 : ℝ)).const_mul 3).const_sub 2).congr_deriv (by ring)
    · exact hasDerivAt_const 0 3
    · exact hasDerivAt_const 0 (-1)
    · exact hasDerivAt_const 0 1
    · exact hasDerivAt_const 0 0
  have hux : HasDerivAt (fun ξ ↦ u 0 ξ 0) ![1, 0, 0, 0, 0] 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simp only [Fin.zero_eta, u, Matrix.cons_val_zero, mul_zero, sub_zero]
      exact (hasDerivAt_id (0 : ℝ)).const_add 2
    · exact hasDerivAt_const 0 3
    · exact hasDerivAt_const 0 (-1)
    · exact hasDerivAt_const 0 1
    · exact hasDerivAt_const 0 0
  have huz : HasDerivAt (fun ζ ↦ u 0 0 ζ) 0 0 := hasDerivAt_const 0 _
  have hdfx := hasDerivAt_viPhysFlux_zero hux
  have hdfz := hasDerivAt_viPhysFlux_one huz
  have hdgx := hasDerivAt_viPhysNonconsVec_zero hcp hp0 hux hadm
  have hdgz := hasDerivAt_viPhysNonconsVec_one hcp hp0 huz hadm
  have hpde : ![-3, 0, 0, 0, 0] +
      (![(![1, 0, 0, 0, 0] : Fin 5 → ℝ) 0 * u 0 0 0 1 +
          u 0 0 0 0 * (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 1,
          u 0 0 0 1 * (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 1 +
          u 0 0 0 2 * (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 2, 0,
          (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 3 * u 0 0 0 1 +
          u 0 0 0 3 * (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 1, 0] +
        viPhysNonconsMat cp 0 (u 0 0 0) *ᵥ
          ![(![1, 0, 0, 0, 0] : Fin 5 → ℝ) 2,
            (gasConst cp cv / cv) * exnerPressure cp cv p0 (u 0 0 0 3) / u 0 0 0 3 *
              (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 3,
            (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 4]) +
      (![(0 : Fin 5 → ℝ) 0 * u 0 0 0 2 + u 0 0 0 0 * (0 : Fin 5 → ℝ) 2, 0,
          u 0 0 0 1 * (0 : Fin 5 → ℝ) 1 + u 0 0 0 2 * (0 : Fin 5 → ℝ) 2,
          (0 : Fin 5 → ℝ) 3 * u 0 0 0 2 + u 0 0 0 3 * (0 : Fin 5 → ℝ) 2, 0] +
        viPhysNonconsMat cp 1 (u 0 0 0) *ᵥ
          ![(0 : Fin 5 → ℝ) 1,
            (gasConst cp cv / cv) * exnerPressure cp cv p0 (u 0 0 0 3) / u 0 0 0 3 *
              (0 : Fin 5 → ℝ) 3, (0 : Fin 5 → ℝ) 4]) = 0 := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.zero_apply,
        viPhysNonconsMat_apply, viNonconsMatFrom_mulVec_zero, viNonconsMatFrom_mulVec_one,
        viNonconsMatFrom_mulVec_two, viNonconsMatFrom_mulVec_three, viNonconsMatFrom_mulVec_four,
        ↓reduceIte, one_ne_zero, u, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> ring
  rcases hasDerivAt_totalEnergy2D_conservation hcv hcp hp0 hadm hut hux huz hdfx hdfz hdgx hdgz
    hpde with ⟨dEt, _, _, hEt, _, _, _, hE_cons⟩
  rcases hasDerivAt_thermoEntropy2D_conservation hcv hcp hp0 hadm hut hux huz hdfx hdfz hdgx hdgz
    hpde with ⟨_, _, _, _, _, _, _, hS_cons⟩
  have hEt_val : dEt = -15 := by
    let γ : ℝ → Fin 5 → ℝ := fun τ ↦ u τ 0 0
    have hadm' : γ 0 ∈ admissibleAugSet2D := hadm
    have hut' : HasDerivAt γ ![-3, 0, 0, 0, 0] 0 := hut
    have hEt' : HasDerivAt (fun τ ↦ totalEnergy2D cp cv p0 (u τ 0 0))
        (totalEnergyEntropyVars cp cv p0 (u 0 0 0) ⬝ᵥ ![-3, 0, 0, 0, 0]) 0 :=
      ((hasFDerivAt_totalEnergy2D hcv hcp hp0 hadm').comp_hasDerivAt 0 hut').congr_deriv
        (totalEnergy2D_fderiv_apply _ _ _ _ _)
    rw [hEt.unique hEt', dotProduct, Fin.sum_univ_five]
    simp [u]; norm_num
  refine ⟨hadm, by simp [u], ?_, hE_cons, hS_cons⟩
  rw [hEt.deriv, hEt_val]; norm_num

/-! ### 3. 1D Entropy Gradients, Exact Hessians, Eigenvalues, Indefiniteness, and Convexity -/

/-- One-dimensional total-energy entropy variables
`ω_{ρE} = (v ^ 2 / 2 + φ, ρ * v, cp * Π)` on `u = (ρ, v, ρθ)`. -/
noncomputable def totalEnergy1DVars (cp cv p0 φ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 ^ 2 / 2 + φ, u 0 * u 1, cp * exnerPressure cp cv p0 (u 2)]

theorem totalEnergy1DVars_def (cp cv p0 φ : ℝ) (u : Fin 3 → ℝ) :
    totalEnergy1DVars cp cv p0 φ u =
      ![u 1 ^ 2 / 2 + φ, u 0 * u 1, cp * exnerPressure cp cv p0 (u 2)] := by rfl
@[simp, grind =] theorem totalEnergy1DVars_zero (cp cv p0 φ : ℝ) (u : Fin 3 → ℝ) :
    totalEnergy1DVars cp cv p0 φ u 0 = u 1 ^ 2 / 2 + φ := by rfl
@[simp, grind =] theorem totalEnergy1DVars_one (cp cv p0 φ : ℝ) (u : Fin 3 → ℝ) :
    totalEnergy1DVars cp cv p0 φ u 1 = u 0 * u 1 := by rfl
@[simp, grind =] theorem totalEnergy1DVars_two (cp cv p0 φ : ℝ) (u : Fin 3 → ℝ) :
    totalEnergy1DVars cp cv p0 φ u 2 = cp * exnerPressure cp cv p0 (u 2) := by rfl

/-- One-dimensional thermodynamic-entropy variables
`ω_{ρs} = (-(s - γ) / (γ - 1), 0, -(γ / (γ - 1)) * (ρ / ρθ))` on `u = (ρ, v, ρθ)`. -/
noncomputable def thermoEntropy1DVars (cp cv p0 : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(specificEntropy cp cv p0 (u 0) (u 2) - heatRatio cp cv) / (heatRatio cp cv - 1),
    0, -(heatRatio cp cv / (heatRatio cp cv - 1)) * (u 0 / u 2)]

theorem thermoEntropy1DVars_def (cp cv p0 : ℝ) (u : Fin 3 → ℝ) :
    thermoEntropy1DVars cp cv p0 u =
      ![-(specificEntropy cp cv p0 (u 0) (u 2) - heatRatio cp cv) / (heatRatio cp cv - 1),
        0, -(heatRatio cp cv / (heatRatio cp cv - 1)) * (u 0 / u 2)] := by rfl
@[simp, grind =] theorem thermoEntropy1DVars_zero (cp cv p0 : ℝ) (u : Fin 3 → ℝ) :
    thermoEntropy1DVars cp cv p0 u 0 =
      -(specificEntropy cp cv p0 (u 0) (u 2) - heatRatio cp cv) / (heatRatio cp cv - 1) := by rfl
@[simp, grind =] theorem thermoEntropy1DVars_one (cp cv p0 : ℝ) (u : Fin 3 → ℝ) :
    thermoEntropy1DVars cp cv p0 u 1 = 0 := by rfl
@[simp, grind =] theorem thermoEntropy1DVars_two (cp cv p0 : ℝ) (u : Fin 3 → ℝ) :
    thermoEntropy1DVars cp cv p0 u 2 =
      -(heatRatio cp cv / (heatRatio cp cv - 1)) * (u 0 / u 2) := by rfl

/-- Exact Fréchet derivative of `totalEnergy1D` on `admissibleSet1D`. -/
theorem hasFDerivAt_totalEnergy1D {cp cv p0 φ : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    HasFDerivAt (totalEnergy1D cp cv p0 φ)
      (∑ i : Fin 3, totalEnergy1DVars cp cv p0 φ u i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) u := by
  have hmθ : 0 < u 2 := (mem_admissibleSet1D_iff.mp hu).2
  let pr := fun i : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
  have hpr : ∀ j : Fin 3, HasFDerivAt (fun v : Fin 3 → ℝ ↦ v j) (pr j) u :=
    fun j ↦ (pr j).hasFDerivAt
  have hp : HasFDerivAt (fun v : Fin 3 → ℝ ↦ pressure cp cv p0 (v 2) / (heatRatio cp cv - 1))
      ((cp * exnerPressure cp cv p0 (u 2)) • pr 2) u := by
    refine (((hasDerivAt_pressure hcv hcp hp0 hmθ).div_const
      (heatRatio cp cv - 1)).comp_hasFDerivAt u (hpr 2)).congr_fderiv ?_
    ext dv; simp only [smul_apply, smul_eq_mul, ← cp_mul_heatRatio_sub_one hcv.ne']
    have hsub_ne := (heatRatio_sub_one_pos hcv hcp).ne'; field_simp
  have hK : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 0 * (v 1 ^ 2 / 2))
      ((u 1 ^ 2 / 2) • pr 0 + (u 0 * u 1) • pr 1) u := by
    have hprod := (hpr 0).mul (((hpr 1).mul (hpr 1)).const_smul (2⁻¹ : ℝ))
    have hfun : ((fun v : Fin 3 → ℝ ↦ v 0) * ((2⁻¹ : ℝ) •
        ((fun v : Fin 3 → ℝ ↦ v 1) * fun v : Fin 3 → ℝ ↦ v 1))) =
        fun v : Fin 3 → ℝ ↦ v 0 * (v 1 ^ 2 / 2) := by
      ext v; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun] at hprod; refine hprod.congr_fderiv ?_; ext dv
    simp only [pr, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  have hφ : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 0 * φ) (φ • pr 0) u := by
    have hfunφ : (φ • fun v : Fin 3 → ℝ ↦ v 0) = fun v ↦ v 0 * φ := by
      ext v; simp [mul_comm]
    rw [← hfunφ]; exact (hpr 0).const_smul φ
  have htot := (hp.add hK).add hφ
  have hfun : (((fun v : Fin 3 → ℝ ↦ pressure cp cv p0 (v 2) / (heatRatio cp cv - 1)) +
      fun v : Fin 3 → ℝ ↦ v 0 * (v 1 ^ 2 / 2)) +
      fun v : Fin 3 → ℝ ↦ v 0 * φ) = totalEnergy1D cp cv p0 φ := by
    ext v; rw [totalEnergy1D_apply]; rfl
  rw [hfun] at htot; refine htot.congr_fderiv ?_; ext dv; rw [Fin.sum_univ_three]
  simp only [pr, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    totalEnergy1DVars_zero, totalEnergy1DVars_one, totalEnergy1DVars_two, smul_eq_mul]; ring

/-- Exact Fréchet derivative of `thermoEntropy1D` on `admissibleSet1D`. -/
theorem hasFDerivAt_thermoEntropy1D {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    HasFDerivAt (thermoEntropy1D cp cv p0)
      (∑ i : Fin 3, thermoEntropy1DVars cp cv p0 u i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) u := by
  rcases mem_admissibleSet1D_iff.mp hu with ⟨hρ, hmθ⟩
  have hs := hasFDerivAt_specificEntropy_proj hcv hcp hp0 (0 : Fin 3) (2 : Fin 3) hρ hmθ
  have hp0' : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin 3)) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).hasFDerivAt
  have hmul := (hp0'.mul hs).const_smul (-(heatRatio cp cv - 1)⁻¹)
  have hfun : (-(heatRatio cp cv - 1)⁻¹) • ((fun v : Fin 3 → ℝ ↦ v 0) *
      fun v : Fin 3 → ℝ ↦ specificEntropy cp cv p0 (v 0) (v 2)) = thermoEntropy1D cp cv p0 := by
    ext v; rw [thermoEntropy1D_apply]; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  rw [hfun] at hmul; refine hmul.congr_fderiv ?_; ext dv; rw [Fin.sum_univ_three]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    thermoEntropy1DVars_zero, thermoEntropy1DVars_one, thermoEntropy1DVars_two, smul_eq_mul]
  have hρ_ne := hρ.ne'; have hmθ_ne := hmθ.ne'
  have hsub_ne := (heatRatio_sub_one_pos hcv hcp).ne'
  field_simp; ring

/-- Exact `3 × 3` Hessian matrix `U_{ρE}''(u)` of the 1D total energy on `u = (ρ, v, ρθ)`. -/
noncomputable def totalEnergy1DHessian (cp cv p0 : ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, u 1, 0], ![u 1, u 0, 0],
    ![0, 0, heatRatio cp cv * gasConst cp cv * exnerPressure cp cv p0 (u 2) / u 2]]

theorem totalEnergy1DHessian_def (cp cv p0 : ℝ) (u : Fin 3 → ℝ) :
    totalEnergy1DHessian cp cv p0 u = Matrix.of ![![0, u 1, 0], ![u 1, u 0, 0],
      ![0, 0, heatRatio cp cv * gasConst cp cv * exnerPressure cp cv p0 (u 2) / u 2]] := by rfl

@[simp, grind =] theorem totalEnergy1DHessian_apply (cp cv p0 : ℝ) (u : Fin 3 → ℝ)
    (i j : Fin 3) :
    totalEnergy1DHessian cp cv p0 u i j =
      (![![0, u 1, 0], ![u 1, u 0, 0],
        ![0, 0, heatRatio cp cv * gasConst cp cv * exnerPressure cp cv p0 (u 2) / u 2]] :
        Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Exact `3 × 3` Hessian matrix `U_{ρs}''(u)` of the 1D thermodynamic entropy on
`u = (ρ, v, ρθ)`. -/
noncomputable def thermoEntropy1DHessian (cp cv : ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (heatRatio cp cv / (heatRatio cp cv - 1)) •
    Matrix.of ![![1 / u 0, 0, -(1 / u 2)], ![0, 0, 0], ![-(1 / u 2), 0, u 0 / (u 2) ^ 2]]

theorem thermoEntropy1DHessian_def (cp cv : ℝ) (u : Fin 3 → ℝ) :
    thermoEntropy1DHessian cp cv u = (heatRatio cp cv / (heatRatio cp cv - 1)) •
      Matrix.of ![![1 / u 0, 0, -(1 / u 2)], ![0, 0, 0], ![-(1 / u 2), 0, u 0 / (u 2) ^ 2]] := by
  rfl

@[simp, grind =] theorem thermoEntropy1DHessian_apply (cp cv : ℝ) (u : Fin 3 → ℝ)
    (i j : Fin 3) :
    thermoEntropy1DHessian cp cv u i j = (heatRatio cp cv / (heatRatio cp cv - 1)) *
      (![![1 / u 0, 0, -(1 / u 2)], ![0, 0, 0], ![-(1 / u 2), 0, u 0 / (u 2) ^ 2]] :
        Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Symmetry of `totalEnergy1DHessian`. -/
theorem isSymm_totalEnergy1DHessian (cp cv p0 : ℝ) (u : Fin 3 → ℝ) :
    (totalEnergy1DHessian cp cv p0 u).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Symmetry of `thermoEntropy1DHessian`. -/
theorem isSymm_thermoEntropy1DHessian (cp cv : ℝ) (u : Fin 3 → ℝ) :
    (thermoEntropy1DHessian cp cv u).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Exact Fréchet derivative of `totalEnergy1DVars` on `admissibleSet1D`, proving that
`totalEnergy1DHessian` is the genuine second derivative `U_{ρE}''(u)`. -/
theorem hasFDerivAt_totalEnergy1DVars {cp cv p0 φ : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    HasFDerivAt (totalEnergy1DVars cp cv p0 φ)
      (Matrix.toLin' (totalEnergy1DHessian cp cv p0 u)).toContinuousLinearMap u := by
  have hmθ : 0 < u 2 := (mem_admissibleSet1D_iff.mp hu).2
  let pr := fun i : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
  have hpr : ∀ j : Fin 3, HasFDerivAt (fun v : Fin 3 → ℝ ↦ v j) (pr j) u :=
    fun j ↦ (pr j).hasFDerivAt
  rw [hasFDerivAt_pi']; intro i; fin_cases i
  · simp only [Fin.zero_eta, totalEnergy1DVars_zero]
    have h1 := (((hpr 1).mul (hpr 1)).const_smul (2⁻¹ : ℝ)).add_const φ
    have hfun : ((2⁻¹ : ℝ) • ((fun v : Fin 3 → ℝ ↦ v 1) * fun v : Fin 3 → ℝ ↦ v 1)) =
        fun v : Fin 3 → ℝ ↦ v 1 ^ 2 / 2 := by
      ext v; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
    rw [hfun] at h1; refine h1.congr_fderiv ?_; ext dv
    simp only [pr, smul_apply, add_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, totalEnergy1DHessian_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]; ring
  · simp only [Fin.mk_one, totalEnergy1DVars_one]
    refine ((hpr 0).mul (hpr 1)).congr_fderiv ?_; ext dv
    simp only [pr, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, totalEnergy1DHessian_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]; ring
  · simp only [Fin.reduceFinMk, totalEnergy1DVars_two]
    refine (((hasDerivAt_exnerPressure hcp hp0 hmθ).const_mul cp).comp_hasFDerivAt u
      (hpr 2)).congr_fderiv ?_; ext dv
    simp only [pr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, totalEnergy1DHessian_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, smul_apply, smul_eq_mul, ← cp_mul_heatRatio_sub_one hcv.ne',
      heatRatio_sub_one hcv.ne']; ring

/-- Exact Fréchet derivative of `thermoEntropy1DVars` on `admissibleSet1D`, proving that
`thermoEntropy1DHessian` is the genuine second derivative `U_{ρs}''(u)`. -/
theorem hasFDerivAt_thermoEntropy1DVars {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    HasFDerivAt (thermoEntropy1DVars cp cv p0)
      (Matrix.toLin' (thermoEntropy1DHessian cp cv u)).toContinuousLinearMap u := by
  rcases mem_admissibleSet1D_iff.mp hu with ⟨hρ, hmθ⟩
  let pr := fun i : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
  have hpr : ∀ j : Fin 3, HasFDerivAt (fun v : Fin 3 → ℝ ↦ v j) (pr j) u :=
    fun j ↦ (pr j).hasFDerivAt
  rw [hasFDerivAt_pi']; intro i; fin_cases i
  · simp only [Fin.zero_eta, thermoEntropy1DVars_zero]
    have hs := ((hasFDerivAt_specificEntropy_proj hcv hcp hp0 (0 : Fin 3) (2 : Fin 3)
      hρ hmθ).sub_const (heatRatio cp cv)).const_smul (-(heatRatio cp cv - 1)⁻¹)
    have hfun : (-(heatRatio cp cv - 1)⁻¹) •
        (fun v : Fin 3 → ℝ ↦ specificEntropy cp cv p0 (v 0) (v 2) - heatRatio cp cv) =
        fun v : Fin 3 → ℝ ↦
          -(specificEntropy cp cv p0 (v 0) (v 2) - heatRatio cp cv) / (heatRatio cp cv - 1) := by
      ext v; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun] at hs; refine hs.congr_fderiv ?_; ext dv
    simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, thermoEntropy1DHessian_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]; ring
  · simp only [Fin.mk_one, thermoEntropy1DVars_one]
    refine (hasFDerivAt_const (0 : ℝ) u).congr_fderiv ?_; ext dv
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp only [Fin.reduceFinMk, thermoEntropy1DVars_two]
    have hq := (hasFDerivAt_div_real (hpr 0) (hpr 2) hmθ.ne').const_smul
      (-(heatRatio cp cv / (heatRatio cp cv - 1)))
    have hfun : (-(heatRatio cp cv / (heatRatio cp cv - 1))) • (fun v : Fin 3 → ℝ ↦ v 0 / v 2) =
        fun v : Fin 3 → ℝ ↦ -(heatRatio cp cv / (heatRatio cp cv - 1)) * (v 0 / v 2) := by
      ext v; simp only [Pi.smul_apply, smul_eq_mul]
    rw [hfun] at hq; refine hq.congr_fderiv ?_; ext dv
    simp only [pr, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, thermoEntropy1DHessian_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
    have hmθ_ne := hmθ.ne'; field_simp; ring

/-- Upper mechanical eigenvalue `(ρ + √(ρ ^ 2 + 4 * v ^ 2)) / 2` of `totalEnergy1DHessian`. -/
noncomputable def totalEnergy1DEigPlus (u : Fin 3 → ℝ) : ℝ :=
  (u 0 + Real.sqrt (u 0 ^ 2 + 4 * u 1 ^ 2)) / 2

theorem totalEnergy1DEigPlus_def : totalEnergy1DEigPlus =
    fun u ↦ (u 0 + Real.sqrt (u 0 ^ 2 + 4 * u 1 ^ 2)) / 2 := by rfl
@[simp, grind =] theorem totalEnergy1DEigPlus_apply (u : Fin 3 → ℝ) :
    totalEnergy1DEigPlus u = (u 0 + Real.sqrt (u 0 ^ 2 + 4 * u 1 ^ 2)) / 2 := by rfl

/-- Lower mechanical eigenvalue `(ρ - √(ρ ^ 2 + 4 * v ^ 2)) / 2` of `totalEnergy1DHessian`. -/
noncomputable def totalEnergy1DEigMinus (u : Fin 3 → ℝ) : ℝ :=
  (u 0 - Real.sqrt (u 0 ^ 2 + 4 * u 1 ^ 2)) / 2

theorem totalEnergy1DEigMinus_def : totalEnergy1DEigMinus =
    fun u ↦ (u 0 - Real.sqrt (u 0 ^ 2 + 4 * u 1 ^ 2)) / 2 := by rfl
@[simp, grind =] theorem totalEnergy1DEigMinus_apply (u : Fin 3 → ℝ) :
    totalEnergy1DEigMinus u = (u 0 - Real.sqrt (u 0 ^ 2 + 4 * u 1 ^ 2)) / 2 := by rfl

/-- Thermodynamic eigenvalue `γ * R * Π / (ρθ)` of `totalEnergy1DHessian`. -/
noncomputable def totalEnergy1DEigThermo (cp cv p0 : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  heatRatio cp cv * gasConst cp cv * exnerPressure cp cv p0 (u 2) / u 2

theorem totalEnergy1DEigThermo_def : totalEnergy1DEigThermo = fun cp cv p0 u ↦
    heatRatio cp cv * gasConst cp cv * exnerPressure cp cv p0 (u 2) / u 2 := by rfl
@[simp, grind =] theorem totalEnergy1DEigThermo_apply (cp cv p0 : ℝ) (u : Fin 3 → ℝ) :
    totalEnergy1DEigThermo cp cv p0 u =
      heatRatio cp cv * gasConst cp cv * exnerPressure cp cv p0 (u 2) / u 2 := by rfl

/-- Nonzero eigenvalue `(γ / (γ - 1)) * (1 / ρ + ρ / (ρθ) ^ 2)` of `thermoEntropy1DHessian`. -/
noncomputable def thermoEntropy1DEigPos (cp cv : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (heatRatio cp cv / (heatRatio cp cv - 1)) * (1 / u 0 + u 0 / (u 2) ^ 2)

theorem thermoEntropy1DEigPos_def : thermoEntropy1DEigPos = fun cp cv u ↦
    (heatRatio cp cv / (heatRatio cp cv - 1)) * (1 / u 0 + u 0 / (u 2) ^ 2) := by rfl
@[simp, grind =] theorem thermoEntropy1DEigPos_apply (cp cv : ℝ) (u : Fin 3 → ℝ) :
    thermoEntropy1DEigPos cp cv u =
      (heatRatio cp cv / (heatRatio cp cv - 1)) * (1 / u 0 + u 0 / (u 2) ^ 2) := by rfl

/-- Exact characteristic polynomial factorization of `totalEnergy1DHessian`. -/
theorem det_totalEnergy1DHessian_sub_smul (cp cv p0 : ℝ) (u : Fin 3 → ℝ) (lam : ℝ) :
    Matrix.det (totalEnergy1DHessian cp cv p0 u - lam • 1) =
      -((lam - totalEnergy1DEigPlus u) * (lam - totalEnergy1DEigMinus u) *
        (lam - totalEnergy1DEigThermo cp cv p0 u)) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, Fin.isValue,
    Fin.reduceEq, one_ne_zero, zero_ne_one, smul_eq_mul, mul_one, mul_zero, sub_zero,
    totalEnergy1DHessian_apply, totalEnergy1DEigPlus_apply, totalEnergy1DEigMinus_apply,
    totalEnergy1DEigThermo_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  generalize hs : Real.sqrt (u 0 ^ 2 + 4 * u 1 ^ 2) = s
  have hsq : s ^ 2 = u 0 ^ 2 + 4 * u 1 ^ 2 := by rw [← hs]; exact Real.sq_sqrt (by positivity)
  ring_nf; rw [hsq]; ring

/-- Root characterization of the characteristic polynomial of `totalEnergy1DHessian`. -/
theorem det_totalEnergy1DHessian_sub_smul_eq_zero_iff (cp cv p0 : ℝ) (u : Fin 3 → ℝ) (lam : ℝ) :
    Matrix.det (totalEnergy1DHessian cp cv p0 u - lam • 1) = 0 ↔
      lam = totalEnergy1DEigPlus u ∨ lam = totalEnergy1DEigMinus u ∨
        lam = totalEnergy1DEigThermo cp cv p0 u := by
  rw [det_totalEnergy1DHessian_sub_smul, neg_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero,
    sub_eq_zero, sub_eq_zero, or_assoc]

/-- Positivity of `totalEnergy1DEigPlus` on `admissibleSet1D`. -/
theorem totalEnergy1DEigPlus_pos {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    0 < totalEnergy1DEigPlus u := by
  rw [totalEnergy1DEigPlus_apply]
  linarith [(mem_admissibleSet1D_iff.mp hu).1, Real.sqrt_nonneg (u 0 ^ 2 + 4 * u 1 ^ 2)]

/-- Positivity of `totalEnergy1DEigThermo` on `admissibleSet1D`. -/
theorem totalEnergy1DEigThermo_pos {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    0 < totalEnergy1DEigThermo cp cv p0 u := by
  have hmθ : 0 < u 2 := (mem_admissibleSet1D_iff.mp hu).2
  rw [totalEnergy1DEigThermo_apply]
  exact div_pos (mul_pos (mul_pos (heatRatio_pos hcv hcp) (gasConst_pos hcp))
    (exnerPressure_pos hcp hp0 hmθ)) hmθ

/-- Explicit nonzero eigenvector `![u 1, totalEnergy1DEigPlus u, 0]` for
`totalEnergy1DEigPlus`. -/
theorem totalEnergy1DHessian_mulVec_eigPlus (cp cv p0 : ℝ) {u : Fin 3 → ℝ}
    (hu : u ∈ admissibleSet1D) :
    ![u 1, totalEnergy1DEigPlus u, 0] ≠ 0 ∧
      totalEnergy1DHessian cp cv p0 u *ᵥ ![u 1, totalEnergy1DEigPlus u, 0] =
        totalEnergy1DEigPlus u • ![u 1, totalEnergy1DEigPlus u, 0] := by
  refine ⟨fun h ↦ (totalEnergy1DEigPlus_pos hu).ne' (by simpa using congr_fun h 1), ?_⟩
  have hsq : Real.sqrt (u 0 ^ 2 + 4 * u 1 ^ 2) ^ 2 = u 0 ^ 2 + 4 * u 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, totalEnergy1DHessian_apply, totalEnergy1DEigPlus_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · ring
  · nlinarith [hsq]
  · ring

/-- Explicit nonzero eigenvector `![totalEnergy1DEigPlus u, -u 1, 0]` for
`totalEnergy1DEigMinus`. -/
theorem totalEnergy1DHessian_mulVec_eigMinus (cp cv p0 : ℝ) {u : Fin 3 → ℝ}
    (hu : u ∈ admissibleSet1D) :
    ![totalEnergy1DEigPlus u, -u 1, 0] ≠ 0 ∧
      totalEnergy1DHessian cp cv p0 u *ᵥ ![totalEnergy1DEigPlus u, -u 1, 0] =
        totalEnergy1DEigMinus u • ![totalEnergy1DEigPlus u, -u 1, 0] := by
  refine ⟨fun h ↦ (totalEnergy1DEigPlus_pos hu).ne' (by simpa using congr_fun h 0), ?_⟩
  have hsq : Real.sqrt (u 0 ^ 2 + 4 * u 1 ^ 2) ^ 2 = u 0 ^ 2 + 4 * u 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, totalEnergy1DHessian_apply, totalEnergy1DEigPlus_apply,
      totalEnergy1DEigMinus_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  · nlinarith [hsq]
  · ring
  · ring

/-- Explicit nonzero eigenvector `![0, 0, 1]` for `totalEnergy1DEigThermo`. -/
theorem totalEnergy1DHessian_mulVec_eigThermo (cp cv p0 : ℝ) (u : Fin 3 → ℝ) :
    (![0, 0, (1 : ℝ)] : Fin 3 → ℝ) ≠ 0 ∧
      totalEnergy1DHessian cp cv p0 u *ᵥ (![0, 0, (1 : ℝ)] : Fin 3 → ℝ) =
        totalEnergy1DEigThermo cp cv p0 u • (![0, 0, (1 : ℝ)] : Fin 3 → ℝ) := by
  refine ⟨fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h (2 : Fin 3)), ?_⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Indefiniteness of `totalEnergy1DHessian` on `admissibleSet1D` whenever the velocity `u 1` is
nonzero, witnessed both by opposite-sign eigenvalues and explicit quadratic-form vectors. -/
theorem totalEnergy1DHessian_indefinite (cp cv p0 : ℝ) {u : Fin 3 → ℝ}
    (hu : u ∈ admissibleSet1D) (hv : u 1 ≠ 0) :
    totalEnergy1DEigMinus u < 0 ∧ 0 < totalEnergy1DEigPlus u ∧
      (∃ ξNeg : Fin 3 → ℝ, ξNeg ⬝ᵥ (totalEnergy1DHessian cp cv p0 u *ᵥ ξNeg) < 0) ∧
      (∃ ξPos : Fin 3 → ℝ, 0 < ξPos ⬝ᵥ (totalEnergy1DHessian cp cv p0 u *ᵥ ξPos)) := by
  have hρ : 0 < u 0 := (mem_admissibleSet1D_iff.mp hu).1
  have hv_sq : 0 < u 1 ^ 2 := sq_pos_of_ne_zero hv
  have hlt : u 0 < Real.sqrt (u 0 ^ 2 + 4 * u 1 ^ 2) :=
    calc u 0 = Real.sqrt (u 0 ^ 2) := (Real.sqrt_sq hρ.le).symm
      _ < Real.sqrt (u 0 ^ 2 + 4 * u 1 ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hminus : totalEnergy1DEigMinus u < 0 := by rw [totalEnergy1DEigMinus_apply]; linarith
  have hplus : 0 < totalEnergy1DEigPlus u := totalEnergy1DEigPlus_pos hu
  refine ⟨hminus, hplus, ⟨![totalEnergy1DEigPlus u, -u 1, 0], ?_⟩, ⟨![0, 1, 0], ?_⟩⟩
  · rw [(totalEnergy1DHessian_mulVec_eigMinus cp cv p0 hu).2, dotProduct_smul, smul_eq_mul]
    have hnorm : 0 < (![totalEnergy1DEigPlus u, -u 1, 0] : Fin 3 → ℝ) ⬝ᵥ
        ![totalEnergy1DEigPlus u, -u 1, 0] := by
      rw [dotProduct, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; nlinarith
    exact mul_neg_of_neg_of_pos hminus hnorm
  · rw [dotProduct, Fin.sum_univ_three]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, totalEnergy1DHessian_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith

/-- Total energy `totalEnergy1D` is not convex on `admissibleSet1D`. -/
theorem not_convexOn_totalEnergy1D (cp cv p0 φ : ℝ) :
    ¬ ConvexOn ℝ admissibleSet1D (totalEnergy1D cp cv p0 φ) := by
  intro hconv
  let u : Fin 3 → ℝ := ![1, 4, 1]; let w : Fin 3 → ℝ := ![3, 2, 1]
  have hu : u ∈ admissibleSet1D := by rw [mem_admissibleSet1D_iff]; norm_num [u]
  have hw : w ∈ admissibleSet1D := by rw [mem_admissibleSet1D_iff]; norm_num [w]
  have hineq := hconv.2 hu hw (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w = (![2, 3, 1] : Fin 3 → ℝ) := by
    ext i; fin_cases i <;> simp [u, w] <;> norm_num
  rw [hmid] at hineq
  simp only [u, w, totalEnergy1D_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hineq
  linarith

/-- Exact characteristic polynomial factorization of `thermoEntropy1DHessian` on
`admissibleSet1D`, showing `0` has algebraic multiplicity two and `thermoEntropy1DEigPos` is the
remaining root. -/
theorem det_thermoEntropy1DHessian_sub_smul (cp cv : ℝ) {u : Fin 3 → ℝ}
    (hu : u ∈ admissibleSet1D) (lam : ℝ) :
    Matrix.det (thermoEntropy1DHessian cp cv u - lam • 1) =
      -(lam ^ 2 * (lam - thermoEntropy1DEigPos cp cv u)) := by
  rcases mem_admissibleSet1D_iff.mp hu with ⟨hρ, hmθ⟩
  have hρ_ne := hρ.ne'; have hmθ_ne := hmθ.ne'
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, Fin.isValue,
    Fin.reduceEq, one_ne_zero, zero_ne_one, smul_eq_mul, mul_one, mul_zero, sub_zero,
    thermoEntropy1DHessian_apply, thermoEntropy1DEigPos_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  generalize heatRatio cp cv / (heatRatio cp cv - 1) = κ
  field_simp; ring

/-- Strict positivity of `thermoEntropy1DEigPos` on `admissibleSet1D`. -/
theorem thermoEntropy1DEigPos_pos {cp cv : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) :
    0 < thermoEntropy1DEigPos cp cv u := by
  rcases mem_admissibleSet1D_iff.mp hu with ⟨hρ, hmθ⟩
  rw [thermoEntropy1DEigPos_apply]
  have hκ := div_pos (heatRatio_pos hcv hcp) (heatRatio_sub_one_pos hcv hcp)
  positivity

/-- Root characterization of the characteristic polynomial of `thermoEntropy1DHessian` on
`admissibleSet1D`. -/
theorem det_thermoEntropy1DHessian_sub_smul_eq_zero_iff (cp cv : ℝ) {u : Fin 3 → ℝ}
    (hu : u ∈ admissibleSet1D) (lam : ℝ) :
    Matrix.det (thermoEntropy1DHessian cp cv u - lam • 1) = 0 ↔
      lam = 0 ∨ lam = thermoEntropy1DEigPos cp cv u := by
  rw [det_thermoEntropy1DHessian_sub_smul cp cv hu, neg_eq_zero, mul_eq_zero, sq_eq_zero_iff,
    sub_eq_zero]

/-- Explicit nonzero eigenvector `![-u 2, 0, u 0]` of `thermoEntropy1DHessian` with eigenvalue
`thermoEntropy1DEigPos`. -/
theorem thermoEntropy1DHessian_mulVec_eigPos (cp cv : ℝ) {u : Fin 3 → ℝ}
    (hu : u ∈ admissibleSet1D) :
    ![-u 2, 0, u 0] ≠ 0 ∧
      thermoEntropy1DHessian cp cv u *ᵥ ![-u 2, 0, u 0] =
        thermoEntropy1DEigPos cp cv u • ![-u 2, 0, u 0] := by
  rcases mem_admissibleSet1D_iff.mp hu with ⟨hρ, hmθ⟩
  refine ⟨fun h ↦ hρ.ne' (by simpa using congr_fun h 2), ?_⟩
  have hρ_ne := hρ.ne'; have hmθ_ne := hmθ.ne'
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, thermoEntropy1DHessian_apply, thermoEntropy1DEigPos_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · field_simp; ring
  · ring
  · field_simp; ring

/-- Exact rank-one square identity for the quadratic form of `thermoEntropy1DHessian` on
`admissibleSet1D`. -/
theorem thermoEntropy1DHessian_quadForm_eq_sq (cp cv : ℝ) {u : Fin 3 → ℝ}
    (hu : u ∈ admissibleSet1D) (ξ : Fin 3 → ℝ) :
    ξ ⬝ᵥ (thermoEntropy1DHessian cp cv u *ᵥ ξ) =
      (heatRatio cp cv / (heatRatio cp cv - 1)) *
        (ξ 0 / Real.sqrt (u 0) - Real.sqrt (u 0) * ξ 2 / u 2) ^ 2 := by
  rcases mem_admissibleSet1D_iff.mp hu with ⟨hρ, hmθ⟩
  have hsqrt_ne : Real.sqrt (u 0) ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  have hρ_ne := hρ.ne'; have hmθ_ne := hmθ.ne'
  rw [dotProduct, Fin.sum_univ_three]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, thermoEntropy1DHessian_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp; rw [Real.sq_sqrt hρ.le]; ring

/-- Positive semidefiniteness of `thermoEntropy1DHessian` on `admissibleSet1D`. -/
theorem thermoEntropy1DHessian_posSemidef {cp cv : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    {u : Fin 3 → ℝ} (hu : u ∈ admissibleSet1D) (ξ : Fin 3 → ℝ) :
    0 ≤ ξ ⬝ᵥ (thermoEntropy1DHessian cp cv u *ᵥ ξ) := by
  rw [thermoEntropy1DHessian_quadForm_eq_sq cp cv hu]
  have hκ := div_pos (heatRatio_pos hcv hcp) (heatRatio_sub_one_pos hcv hcp)
  positivity

/-- Two linearly independent null vectors `![0, 1, 0]` and `![u 0, 0, u 2]` spanning the
two-dimensional kernel of `thermoEntropy1DHessian` on `admissibleSet1D`. -/
theorem thermoEntropy1DHessian_kernel_basis (cp cv : ℝ) {u : Fin 3 → ℝ}
    (hu : u ∈ admissibleSet1D) :
    thermoEntropy1DHessian cp cv u *ᵥ (![0, 1, 0] : Fin 3 → ℝ) = 0 ∧
      thermoEntropy1DHessian cp cv u *ᵥ ![u 0, 0, u 2] = 0 ∧
      LinearIndependent ℝ ![![0, 1, 0], ![u 0, 0, u 2]] := by
  rcases mem_admissibleSet1D_iff.mp hu with ⟨hρ, hmθ⟩
  have hρ_ne := hρ.ne'; have hmθ_ne := hmθ.ne'
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, thermoEntropy1DHessian_apply, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    · field_simp; ring
    · ring
    · field_simp; ring
  · rw [Fintype.linearIndependent_iff]; intro c hc k
    have hc0 := congr_fun hc 0; have hc1 := congr_fun hc 1
    rw [Fin.sum_univ_two] at hc0 hc1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hc0 hc1
    fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · linarith
    · exact (mul_eq_zero.mp (by linarith : c 1 * u 0 = 0)).resolve_right hρ_ne

/-- Convexity of `thermoEntropy1D` on `admissibleSet1D`. -/
theorem convexOn_thermoEntropy1D {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) :
    ConvexOn ℝ admissibleSet1D (thermoEntropy1D cp cv p0) := by
  rw [convexOn_iff_forall_pos]; refine ⟨?_, fun u hu v hv a b ha hb _ ↦ ?_⟩
  · intro u hu v hv a b ha hb hab
    rcases mem_admissibleSet1D_iff.mp hu with ⟨hu0, hu2⟩
    rcases mem_admissibleSet1D_iff.mp hv with ⟨hv0, hv2⟩
    have hpos : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < a * x + b * y := fun hx hy ↦ by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
    rw [mem_admissibleSet1D_iff]
    exact ⟨hpos hu0 hv0, hpos hu2 hv2⟩
  · rcases mem_admissibleSet1D_iff.mp hu with ⟨hu0, hu2⟩
    rcases mem_admissibleSet1D_iff.mp hv with ⟨hv0, hv2⟩
    set w := a • u + b • v
    have hw0 : 0 < w 0 := by simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
    have hw2 : 0 < w 2 := by simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
    have hqu := potentialTemp_pos hu0 hu2; have hqv := potentialTemp_pos hv0 hv2
    have hqw := potentialTemp_pos hw0 hw2
    have hlu := Real.log_le_sub_one_of_pos (div_pos hqu hqw)
    have hlv := Real.log_le_sub_one_of_pos (div_pos hqv hqw)
    rw [Real.log_div hqu.ne' hqw.ne'] at hlu; rw [Real.log_div hqv.ne' hqw.ne'] at hlv
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hlu (mul_pos ha hu0).le)
      (mul_le_mul_of_nonneg_left hlv (mul_pos hb hv0).le)
    have hrhs : a * u 0 * (potentialTemp (u 0) (u 2) / potentialTemp (w 0) (w 2) - 1) +
        b * v 0 * (potentialTemp (v 0) (v 2) / potentialTemp (w 0) (w 2) - 1) = 0 := by
      simp only [w, potentialTemp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hu0_ne := hu0.ne'; have hv0_ne := hv0.ne'
      have hw0_ne : a * u 0 + b * v 0 ≠ 0 := hw0.ne'
      have hw2_ne : a * u 2 + b * v 2 ≠ 0 := hw2.ne'
      field_simp; ring
    rw [hrhs] at hsum
    have hκ := div_pos (heatRatio_pos hcv hcp) (heatRatio_sub_one_pos hcv hcp)
    have hscaled := mul_nonpos_of_nonneg_of_nonpos hκ.le hsum
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hscaled
    have hsub_ne := (heatRatio_sub_one_pos hcv hcp).ne'
    have hdiff : thermoEntropy1D cp cv p0 (a • u + b • v) -
        (a • thermoEntropy1D cp cv p0 u + b • thermoEntropy1D cp cv p0 v) =
        (heatRatio cp cv / (heatRatio cp cv - 1)) *
          (a * u 0 * (Real.log (potentialTemp (u 0) (u 2)) -
              Real.log (potentialTemp (a * u 0 + b * v 0) (a * u 2 + b * v 2))) +
            b * v 0 * (Real.log (potentialTemp (v 0) (v 2)) -
              Real.log (potentialTemp (a * u 0 + b * v 0) (a * u 2 + b * v 2)))) := by
      rw [thermoEntropy1D_apply, thermoEntropy1D_apply, thermoEntropy1D_apply,
        specificEntropy_eq hcp hp0 hw0 hw2, specificEntropy_eq hcp hp0 hu0 hu2,
        specificEntropy_eq hcp hp0 hv0 hv2]
      simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
    linarith

/-- Lack of strict convexity of `thermoEntropy1D` on `admissibleSet1D`. -/
theorem not_strictConvexOn_thermoEntropy1D (cp cv p0 : ℝ) :
    ¬ StrictConvexOn ℝ admissibleSet1D (thermoEntropy1D cp cv p0) := by
  intro hstrict
  let u : Fin 3 → ℝ := ![1, 0, 1]; let v : Fin 3 → ℝ := ![1, 2, 1]
  have hu : u ∈ admissibleSet1D := by rw [mem_admissibleSet1D_iff]; norm_num [u]
  have hv : v ∈ admissibleSet1D := by rw [mem_admissibleSet1D_iff]; norm_num [v]
  have huv : u ≠ v := fun h ↦ by simpa [u, v] using congr_fun h 1
  have hlt := hstrict.2 hu hv huv (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid0 : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) 0 = 1 := by simp [u, v]; norm_num
  have hmid2 : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) 2 = 1 := by simp [u, v]; norm_num
  simp only [thermoEntropy1D_apply, hmid0, hmid2, u, v, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val] at hlt
  linarith

/-! ### 4. Generalized Tadmor Characterization and Geopotential Central-Flux Equivalence -/

/-- Uniform-grid 2D finite-volume entropy conservation iff the directional generalized Tadmor
equality holds on `Ω`. -/
theorem thm_tadmor_form3_ec {m r : ℕ} {Ω : Set (Fin m → ℝ)} {Δx : Fin 2 → ℝ}
    (hΔx : ∀ j : Fin 2, Δx j ≠ 0)
    {f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ)} {F : Fin 2 → (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)} {g : Fin 2 → (Fin m → ℝ) → (Fin r → ℝ)}
    {fNum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {HNum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
    (hcons : ∀ j : Fin 2, IsConsistentFlux Ω (f j) (fNum j)) :
    (∃ Fhat : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → ℝ,
        (∀ j : Fin 2, IsConsistentFlux Ω (F j) (Fhat j)) ∧
        ∀ (j : Fin 2), ∀ uL ∈ Ω, ∀ uC ∈ Ω, ∀ uR ∈ Ω,
          (1 / Δx j) * (w uC ⬝ᵥ fvNonconsFluxDiff (g j) (fNum j) (HNum j) uL uC uR) =
            (1 / Δx j) * (Fhat j uC uR - Fhat j uL uC)) ↔
      ∀ (j : Fin 2), ∀ uL ∈ Ω, ∀ uR ∈ Ω,
        nonconsTadmorLHS w (g j) (fNum j) (HNum j) uL uR =
          fluxPotential (f j) (F j) w uR - fluxPotential (f j) (F j) w uL := by
  have hinv_ne : ∀ j : Fin 2, 1 / Δx j ≠ 0 := fun j ↦ one_div_ne_zero (hΔx j)
  refine ⟨fun ⟨Fhat, hFcons, hcell⟩ j uL huL uR huR ↦ ?_, fun htad ↦ ?_⟩
  · refine (exists_consistent_entropyFlux_eq_iff_tadmor (hcons j)).mp
      ⟨Fhat j, hFcons j, fun vL hvL vC hvC vR hvR ↦
        mul_left_cancel₀ (hinv_ne j) (hcell j vL hvL vC hvC vR hvR)⟩ uL huL uR huR
  · refine ⟨fun j ↦ nonconsNumericalEntropyFlux (f j) (F j) w (g j) (fNum j) (HNum j),
      fun j ↦ isConsistentFlux_nonconsNumericalEntropyFlux (F j) w (g j) (HNum j) (hcons j),
      fun j uL huL uC huC uR huR ↦ congr_arg ((1 / Δx j) * ·) ?_⟩
    have hid := dotProduct_fvNonconsFluxDiff_sub_entropyFlux (f j) (F j) w (g j) (fNum j)
      (HNum j) uL uC uR
    rw [htad j uC huC uR huR, htad j uL huL uC huC] at hid; linarith

/-- Uniform-grid 2D finite-volume entropy stability iff the directional generalized Tadmor
inequality holds on `Ω`. -/
theorem thm_tadmor_form3_es {m r : ℕ} {Ω : Set (Fin m → ℝ)} {Δx : Fin 2 → ℝ}
    (hΔx : ∀ j : Fin 2, 0 < Δx j)
    {f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ)} {F : Fin 2 → (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)} {g : Fin 2 → (Fin m → ℝ) → (Fin r → ℝ)}
    {fNum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {HNum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
    (hcons : ∀ j : Fin 2, IsConsistentFlux Ω (f j) (fNum j)) :
    (∃ Fhat : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → ℝ,
        (∀ j : Fin 2, IsConsistentFlux Ω (F j) (Fhat j)) ∧
        ∀ (j : Fin 2), ∀ uL ∈ Ω, ∀ uC ∈ Ω, ∀ uR ∈ Ω,
          (1 / Δx j) * (Fhat j uC uR - Fhat j uL uC) ≤
            (1 / Δx j) * (w uC ⬝ᵥ fvNonconsFluxDiff (g j) (fNum j) (HNum j) uL uC uR)) ↔
      ∀ (j : Fin 2), ∀ uL ∈ Ω, ∀ uR ∈ Ω,
        nonconsTadmorLHS w (g j) (fNum j) (HNum j) uL uR ≤
          fluxPotential (f j) (F j) w uR - fluxPotential (f j) (F j) w uL := by
  have hinv_pos : ∀ j : Fin 2, 0 < 1 / Δx j := fun j ↦ one_div_pos.mpr (hΔx j)
  refine ⟨fun ⟨Fhat, hFcons, hcell⟩ j uL huL uR huR ↦ ?_, fun htad ↦ ?_⟩
  · refine (exists_consistent_entropyFlux_le_iff_tadmor (hcons j)).mp
      ⟨Fhat j, hFcons j, fun vL hvL vC hvC vR hvR ↦
        (mul_le_mul_iff_right₀ (hinv_pos j)).mp (hcell j vL hvL vC hvC vR hvR)⟩ uL huL uR huR
  · refine ⟨fun j ↦ nonconsNumericalEntropyFlux (f j) (F j) w (g j) (fNum j) (HNum j),
      fun j ↦ isConsistentFlux_nonconsNumericalEntropyFlux (F j) w (g j) (HNum j) (hcons j),
      fun j uL huL uC huC uR huR ↦ mul_le_mul_of_nonneg_left ?_ (hinv_pos j).le⟩
    have hid := dotProduct_fvNonconsFluxDiff_sub_entropyFlux (f j) (F j) w (g j) (fNum j)
      (HNum j) uL uC uR
    linarith [htad j uC huC uR huR, htad j uL huL uC huC]

/-- Summed 2D semidiscrete cellwise entropy inequality for the finite-volume scheme
`ut + ∑ j, (1 / Δx j) • fvNonconsFluxDiff (g j) (fNum j) (HNum j) (uMinus j) uC (uPlus j) = 0`
whenever the generalized Tadmor inequality holds in both directions. -/
theorem fv2D_semidiscrete_entropy_ineq {m r : ℕ} {Ω : Set (Fin m → ℝ)} {Δx : Fin 2 → ℝ}
    (hΔx : ∀ j : Fin 2, 0 < Δx j)
    {f : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ)} {F : Fin 2 → (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)} {g : Fin 2 → (Fin m → ℝ) → (Fin r → ℝ)}
    {fNum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {HNum : Fin 2 → (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin r) ℝ}
    (htad : ∀ (j : Fin 2), ∀ uL ∈ Ω, ∀ uR ∈ Ω,
      nonconsTadmorLHS w (g j) (fNum j) (HNum j) uL uR ≤
        fluxPotential (f j) (F j) w uR - fluxPotential (f j) (F j) w uL)
    {uC : Fin m → ℝ} {uMinus uPlus : Fin 2 → Fin m → ℝ} {ut : Fin m → ℝ}
    (huC : uC ∈ Ω) (huMinus : ∀ j, uMinus j ∈ Ω) (huPlus : ∀ j, uPlus j ∈ Ω)
    (hscheme : ut + ∑ j : Fin 2,
        (1 / Δx j) • fvNonconsFluxDiff (g j) (fNum j) (HNum j) (uMinus j) uC (uPlus j) = 0) :
    w uC ⬝ᵥ ut + ∑ j : Fin 2, (1 / Δx j) *
        (nonconsNumericalEntropyFlux (f j) (F j) w (g j) (fNum j) (HNum j) uC (uPlus j) -
          nonconsNumericalEntropyFlux (f j) (F j) w (g j) (fNum j) (HNum j) (uMinus j) uC) ≤
        0 := by
  have hut := eq_neg_of_add_eq_zero_left hscheme
  rw [hut, dotProduct_neg, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hid0 := dotProduct_fvNonconsFluxDiff_sub_entropyFlux (f 0) (F 0) w (g 0) (fNum 0) (HNum 0)
    (uMinus 0) uC (uPlus 0)
  have hid1 := dotProduct_fvNonconsFluxDiff_sub_entropyFlux (f 1) (F 1) w (g 1) (fNum 1) (HNum 1)
    (uMinus 1) uC (uPlus 1)
  have hmul0 := mul_le_mul_of_nonneg_left
    (by linarith [htad 0 uC huC (uPlus 0) (huPlus 0), htad 0 (uMinus 0) (huMinus 0) uC huC] :
      nonconsNumericalEntropyFlux (f 0) (F 0) w (g 0) (fNum 0) (HNum 0) uC (uPlus 0) -
        nonconsNumericalEntropyFlux (f 0) (F 0) w (g 0) (fNum 0) (HNum 0) (uMinus 0) uC ≤
        w uC ⬝ᵥ fvNonconsFluxDiff (g 0) (fNum 0) (HNum 0) (uMinus 0) uC (uPlus 0))
    (one_div_pos.mpr (hΔx 0)).le
  have hmul1 := mul_le_mul_of_nonneg_left
    (by linarith [htad 1 uC huC (uPlus 1) (huPlus 1), htad 1 (uMinus 1) (huMinus 1) uC huC] :
      nonconsNumericalEntropyFlux (f 1) (F 1) w (g 1) (fNum 1) (HNum 1) uC (uPlus 1) -
        nonconsNumericalEntropyFlux (f 1) (F 1) w (g 1) (fNum 1) (HNum 1) (uMinus 1) uC ≤
        w uC ⬝ᵥ fvNonconsFluxDiff (g 1) (fNum 1) (HNum 1) (uMinus 1) uC (uPlus 1))
    (one_div_pos.mpr (hΔx 1)).le
  linarith

/-- The nonconservative geopotential fluctuation `(1 / 2) * (⟦φ⟧_{i+1/2} + ⟦φ⟧_{i-1/2})`
coincides identically with the conservative central numerical flux difference
`{{φ}}_{i+1/2} - {{φ}}_{i-1/2}`. -/
theorem geopotential_noncons_eq_central_diff (uL uC uR : Fin 5 → ℝ) :
    (1 / 2 : ℝ) * (twoPointJump (uC 4) (uR 4) + twoPointJump (uL 4) (uC 4)) =
      twoPointMean (uC 4) (uR 4) - twoPointMean (uL 4) (uC 4) := by
  simp only [twoPointJump_apply, twoPointMean_apply]; ring

/-- Moving the geopotential gradient `∂_{x_j} φ` from the nonconservative matrix
`viNonconsMatFrom` into a conservative central numerical flux `twoPointMean (uL 4) (uR 4)` in
momentum row `j + 1` leaves the three-point finite-volume residual `fvNonconsFluxDiff`
identically unchanged. -/
theorem fvNonconsFluxDiff_geopotential_central_eq (cp cv p0 : ℝ) (j : Fin 2)
    (fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (v1Num v3Num θNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (uL uC uR : Fin 5 → ℝ) :
    fvNonconsFluxDiff (viPhysNonconsVec cp cv p0 j) fNum
        (fun a b ↦ viNonconsMatFrom cp j (v1Num a b) (v3Num a b) (θNum a b)) uL uC uR =
      fvNonconsFluxDiff
        (fun u ↦ ![if j = 0 then u 2 else u 1, exnerPressure cp cv p0 (u 3)])
        (fun a b row ↦ fNum a b row +
          if j = 0 then (if row = 1 then twoPointMean (a 4) (b 4) else 0)
          else (if row = 2 then twoPointMean (a 4) (b 4) else 0))
        (fun a b ↦ Matrix.of fun row (col : Fin 2) ↦
          viNonconsMatFrom cp j (v1Num a b) (v3Num a b) (θNum a b) row col.castSucc)
        uL uC uR := by
  ext row
  fin_cases j <;> fin_cases row <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, fvNonconsFluxDiff_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, viNonconsMatFrom_row_zero,
      viNonconsMatFrom_row_one, viNonconsMatFrom_row_two, viNonconsMatFrom_row_three,
      viNonconsMatFrom_row_four, viPhysNonconsVec_zero, viPhysNonconsVec_one,
      viPhysNonconsVec_two, twoPointMean_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, ↓reduceIte, one_ne_zero, zero_ne_one, Fin.reduceEq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Exact cancellation of the geopotential jump terms in the total-energy Tadmor condition when
the density flux equals the arithmetic mean `twoPointMean (ρ v_j)`. -/
theorem tec_geopotential_jump_cancel (j : Fin 2) (uL uR : Fin 5 → ℝ) :
    twoPointJump (uL 4) (uR 4) *
        twoPointMean (uL 0 * dirVel2D j (uL 1) (uL 2)) (uR 0 * dirVel2D j (uR 1) (uR 2)) -
      twoPointMean (uL 0 * dirVel2D j (uL 1) (uL 2)) (uR 0 * dirVel2D j (uR 1) (uR 2)) *
        twoPointJump (uL 4) (uR 4) = 0 := by
  ring

end Papers.arxiv_2610_05820
