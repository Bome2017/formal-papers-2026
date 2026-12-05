module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, John Harlim, Senwei Liang,
   "Learning Closure of Dynamical Systems with Kernel Ridge Regression", arXiv:2610.02564,
   https://arxiv.org/abs/2610.02564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.KineticFlux
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Continuum 1D BGK Equation and Mieussens' Conservative Discrete Maxwellian

Formalization of the continuum 1D BGK kinetic equation, local Maxwellian moments and flux
identities, macroscopic flux Jacobian eigenvalues, and Mieussens' conservative discrete Maxwellian
theory from Section "Application to a kinetic closure problem" and Appendix "Kinetic solver,
datasets, and experimental protocol" of Evan Habbershaw, John Harlim, and Senwei Liang, *Learning
Closure of Dynamical Systems with Kernel Ridge Regression* (`arXiv:2610.02564`), in Lean with
standard axioms.

## Main declarations

* Continuum 1D BGK setup (`eq:bgk_1d`–`eq:kinetic_macro_system`):
  `psi`, `stdGaussianKernel`, `isKineticKernel_stdGaussianKernel`, `contMaxwellian`,
  `contMaxwellian_eq_gibbsMaxwellian`, `integral_contMaxwellian`, `integral_mul_contMaxwellian`,
  `integral_sq_mul_contMaxwellian`, `integral_energy_contMaxwellian`,
  `integral_centered_cubed_contMaxwellian`, `macroState`, `macroVelocity`, `macroTemp`,
  `macroFluxFromPrim`, `macroFlux`, `bgkCollision`, `kineticMoments`, `kineticHeatFlux`,
  `kineticMomentFlux`, `kineticMoments_bgkCollision_eq_zero`, `kineticMomentFlux_eq_macroFlux`,
  `macroFluxZeroJacobian`, `det_sub_macroFluxZeroJacobian_waveSpeeds`.
* Conservative discrete Maxwellian of Mieussens (`app:kinetic_solver`,
  `eq:discrete_maxwellian_constraints`):
  `discreteMaxwellian`, `HasMomentConstraints`, `mieussensPartition`, `mieussensAlpha0`,
  `mieussensDualObj`, `mieussensDualGrad`, `mieussensDualHess`, `mieussensNewtonDir`,
  `strictConvexOn_mieussensDualObj`, `mieussensDualHess_posDef`,
  `unique_discreteMaxwellian_of_hasMomentConstraints`,
  `existsUnique_discreteMaxwellian_of_realizable`,
  `dotProduct_mieussensDualGrad_newtonDir_neg`.
* Concrete non-vacuity witnesses:
  `witness_stdGaussianKernel_and_contMaxwellian`, `witness_mieussens_discreteMaxwellian`.

## Source correspondence

* `02_sections.tex`, `03_appendix.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_02564

open MeasureTheory Set Filter Matrix
open scoped BigOperators InnerProductSpace Matrix Topology

/-! ### 1. Continuum 1D BGK Equation, Maxwellian, and Moment Flux -/

section ContinuumBGK

/-- Collision-invariant basis vector `ψ(v) = (1, v, v^2 / 2)^T` for the 1D BGK system. -/
def psi (v : ℝ) : Fin 3 → ℝ := ![1, v, v ^ 2 / 2]

/-- Unfolding formula for `psi`. -/
theorem psi_def (v : ℝ) : psi v = ![1, v, v ^ 2 / 2] := rfl

@[simp, grind =] theorem psi_zero (v : ℝ) : psi v 0 = 1 := rfl
@[simp, grind =] theorem psi_one (v : ℝ) : psi v 1 = v := rfl
@[simp, grind =] theorem psi_two (v : ℝ) : psi v 2 = v ^ 2 / 2 := rfl

/-- Standard 1D Gaussian kinetic kernel `(2π)^(-1/2) exp(-w^2 / 2)`. -/
def stdGaussianKernel (w : ℝ) : ℝ := (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(w ^ 2 / 2))

/-- Unfolding formula for `stdGaussianKernel`. -/
theorem stdGaussianKernel_def (w : ℝ) :
    stdGaussianKernel w = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(w ^ 2 / 2)) := rfl

private lemma tendsto_neg_mul_exp_atTop :
    Tendsto (fun w : ℝ ↦ (-w) * Real.exp (-(w ^ 2 / 2))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun w : ℝ ↦ (2 : ℝ) / w) atTop (𝓝 0))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hw, abs_of_pos (Real.exp_pos _),
    Real.exp_neg, ← div_eq_mul_inv]
  have hexp : w ^ 2 / 2 ≤ Real.exp (w ^ 2 / 2) := by linarith [Real.add_one_le_exp (w ^ 2 / 2)]
  calc w / Real.exp (w ^ 2 / 2) ≤ w / (w ^ 2 / 2) :=
        div_le_div_of_nonneg_left hw.le (by positivity) hexp
    _ = 2 / w := by field_simp [hw.ne']

private lemma tendsto_neg_mul_exp_atBot :
    Tendsto (fun w : ℝ ↦ (-w) * Real.exp (-(w ^ 2 / 2))) atBot (𝓝 0) := by
  rw [show (fun w : ℝ ↦ (-w) * Real.exp (-(w ^ 2 / 2))) =
      fun w ↦ -((-(-w)) * Real.exp (-((-w) ^ 2 / 2))) by ext w; simp, show (0 : ℝ) = -0 by norm_num]
  exact tendsto_neg_mul_exp_atTop.neg.comp tendsto_neg_atBot_atTop

/-- The standard Gaussian kernel satisfies `IsKineticKernel`. -/
theorem isKineticKernel_stdGaussianKernel :
    NumericalAnalysis.FiniteVolume.IsKineticKernel stdGaussianKernel := by
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hint_exp : Integrable (fun w : ℝ ↦ Real.exp (-(w ^ 2 / 2))) volume := by
    simpa [div_eq_inv_mul, neg_mul] using integrable_exp_neg_mul_sq hb
  have hint_mul : Integrable (fun w : ℝ ↦ w * Real.exp (-(w ^ 2 / 2))) volume := by
    simpa [div_eq_inv_mul, neg_mul] using integrable_mul_exp_neg_mul_sq hb
  have hint_sq : Integrable (fun w : ℝ ↦ w ^ 2 * Real.exp (-(w ^ 2 / 2))) volume := by
    simpa [div_eq_inv_mul, neg_mul, Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  have hgauss : (∫ w : ℝ, Real.exp (-(w ^ 2 / 2))) = Real.sqrt (2 * Real.pi) := by
    simpa [div_eq_inv_mul, neg_mul, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring] using
      integral_gaussian (1 / 2 : ℝ)
  have hvar_zero : (∫ w : ℝ, (w ^ 2 - 1) * Real.exp (-(w ^ 2 / 2))) = 0 := by
    have hderiv : ∀ w : ℝ, HasDerivAt (fun x ↦ (-x) * Real.exp (-(x ^ 2 / 2)))
        ((w ^ 2 - 1) * Real.exp (-(w ^ 2 / 2))) w := fun w ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) w := (hasDerivAt_id w).neg
      have h2 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-w) w :=
        (((hasDerivAt_pow 2 w).div_const 2).neg).congr_deriv (by simp)
      exact (h1.mul h2.exp).congr_deriv (by ring)
    have hsub : Integrable (fun w : ℝ ↦ (w ^ 2 - 1) * Real.exp (-(w ^ 2 / 2))) volume :=
      (hint_sq.sub hint_exp).congr (Eventually.of_forall fun w ↦ by dsimp; ring)
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hsub
      tendsto_neg_mul_exp_atBot tendsto_neg_mul_exp_atTop
  have hsq_eq : (∫ w : ℝ, w ^ 2 * Real.exp (-(w ^ 2 / 2))) = Real.sqrt (2 * Real.pi) := by
    rw [show (fun w : ℝ ↦ (w ^ 2 - 1) * Real.exp (-(w ^ 2 / 2))) =
      fun w ↦ w ^ 2 * Real.exp (-(w ^ 2 / 2)) - Real.exp (-(w ^ 2 / 2)) by ext w; ring,
      integral_sub hint_sq hint_exp] at hvar_zero; linarith
  let c := 1 / Real.sqrt (2 * Real.pi)
  refine ⟨by unfold stdGaussianKernel; fun_prop, fun w ↦ by unfold stdGaussianKernel; positivity,
    fun w ↦ by simp [stdGaussianKernel],
    (hint_exp.const_mul c).congr (Eventually.of_forall fun _ ↦ rfl), ?_,
    (hint_mul.const_mul c).congr (Eventually.of_forall fun w ↦ by
      dsimp; rw [stdGaussianKernel_def]; ring),
    (hint_sq.const_mul c).congr (Eventually.of_forall fun w ↦ by
      dsimp; rw [stdGaussianKernel_def]; ring), ?_⟩
  · simp_rw [stdGaussianKernel_def]
    rw [integral_const_mul, hgauss, one_div_mul_cancel hsqrt_pos.ne']
  · rw [show (fun w : ℝ ↦ w ^ 2 * stdGaussianKernel w) =
        fun w ↦ c * (w ^ 2 * Real.exp (-(w ^ 2 / 2))) by ext w; rw [stdGaussianKernel_def]; ring,
      integral_const_mul, hsq_eq, one_div_mul_cancel hsqrt_pos.ne']

/-- Continuum 1D local Maxwellian `M(ρ, u, θ, v) = (ρ / √(2 π θ)) exp(-(v - u)^2 / (2 θ))`. -/
def contMaxwellian (rho u theta v : ℝ) : ℝ :=
  (rho / Real.sqrt (2 * Real.pi * theta)) * Real.exp (-((v - u) ^ 2 / (2 * theta)))

/-- Unfolding formula for `contMaxwellian`. -/
theorem contMaxwellian_def (rho u theta v : ℝ) : contMaxwellian rho u theta v =
    (rho / Real.sqrt (2 * Real.pi * theta)) * Real.exp (-((v - u) ^ 2 / (2 * theta))) := rfl

/-- Identification of `contMaxwellian` with `gibbsMaxwellian` using `stdGaussianKernel`. -/
theorem contMaxwellian_eq_gibbsMaxwellian (rho u : ℝ) {theta : ℝ} (htheta : 0 < theta) (v : ℝ) :
    contMaxwellian rho u theta v =
      NumericalAnalysis.FiniteVolume.gibbsMaxwellian stdGaussianKernel rho u (Real.sqrt theta)
        v := by
  rw [contMaxwellian_def, NumericalAnalysis.FiniteVolume.gibbsMaxwellian_def,
    stdGaussianKernel_def, Real.sqrt_mul (by positivity) theta, div_pow, Real.sq_sqrt htheta.le,
    ← mul_assoc, show (rho / Real.sqrt theta) * (1 / Real.sqrt (2 * Real.pi)) =
      rho / (Real.sqrt (2 * Real.pi) * Real.sqrt theta) by ring,
    show -(((v - u) ^ 2 / theta) / 2) = -((v - u) ^ 2 / (2 * theta)) by ring]

/-- Zeroth moment (density) of the continuum local Maxwellian for `0 < θ`. -/
theorem integral_contMaxwellian (rho u : ℝ) {theta : ℝ} (htheta : 0 < theta) :
    (∫ v : ℝ, contMaxwellian rho u theta v) = rho := by
  simp_rw [contMaxwellian_eq_gibbsMaxwellian rho u htheta]
  exact NumericalAnalysis.FiniteVolume.integral_gibbsMaxwellian isKineticKernel_stdGaussianKernel
    rho u (Real.sqrt_pos.mpr htheta)

/-- First moment (momentum) of the continuum local Maxwellian for `0 < θ`. -/
theorem integral_mul_contMaxwellian (rho u : ℝ) {theta : ℝ} (htheta : 0 < theta) :
    (∫ v : ℝ, v * contMaxwellian rho u theta v) = rho * u := by
  simp_rw [contMaxwellian_eq_gibbsMaxwellian rho u htheta]
  exact NumericalAnalysis.FiniteVolume.integral_mul_gibbsMaxwellian
    isKineticKernel_stdGaussianKernel rho u (Real.sqrt_pos.mpr htheta)

/-- Second moment of the continuum local Maxwellian for `0 < θ`. -/
theorem integral_sq_mul_contMaxwellian (rho u : ℝ) {theta : ℝ} (htheta : 0 < theta) :
    (∫ v : ℝ, v ^ 2 * contMaxwellian rho u theta v) = rho * (u ^ 2 + theta) := by
  simp_rw [contMaxwellian_eq_gibbsMaxwellian rho u htheta]
  simpa [Real.sq_sqrt htheta.le] using
    NumericalAnalysis.FiniteVolume.integral_sq_mul_gibbsMaxwellian
      isKineticKernel_stdGaussianKernel rho u (Real.sqrt_pos.mpr htheta)

/-- Total energy moment of the continuum local Maxwellian for `0 < θ`. -/
theorem integral_energy_contMaxwellian (rho u : ℝ) {theta : ℝ} (htheta : 0 < theta) :
    (∫ v : ℝ, (v ^ 2 / 2) * contMaxwellian rho u theta v) =
      rho * u ^ 2 / 2 + rho * theta / 2 := by
  rw [show (fun v : ℝ ↦ (v ^ 2 / 2) * contMaxwellian rho u theta v) =
      fun v ↦ (1 / 2 : ℝ) * (v ^ 2 * contMaxwellian rho u theta v) by ext v; ring,
    integral_const_mul, integral_sq_mul_contMaxwellian rho u htheta]; ring

/-- Vanishing centered third moment (heat flux) of the continuum Maxwellian for `0 < θ`. -/
theorem integral_centered_cubed_contMaxwellian (rho u : ℝ) {theta : ℝ} (htheta : 0 < theta) :
    (∫ v : ℝ, (v - u) ^ 3 * contMaxwellian rho u theta v) = 0 := by
  simp_rw [contMaxwellian_eq_gibbsMaxwellian rho u htheta]
  have hodd : ∀ w : ℝ, (-w) ^ 3 * NumericalAnalysis.FiniteVolume.gibbsMaxwellian
      stdGaussianKernel rho u (Real.sqrt theta) ((-w) + u) =
      -(w ^ 3 * NumericalAnalysis.FiniteVolume.gibbsMaxwellian
        stdGaussianKernel rho u (Real.sqrt theta) (w + u)) := fun w ↦ by
    simp only [NumericalAnalysis.FiniteVolume.gibbsMaxwellian_def, stdGaussianKernel_def,
      add_sub_cancel_right, Odd.neg_pow (by decide : Odd 3), neg_div, neg_sq]
    ring
  have hneg := Measure.integral_comp_div
    (fun w : ℝ ↦ w ^ 3 * NumericalAnalysis.FiniteVolume.gibbsMaxwellian
      stdGaussianKernel rho u (Real.sqrt theta) (w + u)) (-1 : ℝ)
  simp only [div_neg, div_one, abs_neg, abs_one, one_smul] at hneg
  have h0 : (∫ w : ℝ, w ^ 3 * NumericalAnalysis.FiniteVolume.gibbsMaxwellian
      stdGaussianKernel rho u (Real.sqrt theta) (w + u)) = 0 := by
    have hneg' : (∫ w : ℝ, w ^ 3 * NumericalAnalysis.FiniteVolume.gibbsMaxwellian
          stdGaussianKernel rho u (Real.sqrt theta) (w + u)) =
        -(∫ w : ℝ, w ^ 3 * NumericalAnalysis.FiniteVolume.gibbsMaxwellian
          stdGaussianKernel rho u (Real.sqrt theta) (w + u)) := by
      conv_lhs => rw [← hneg]
      rw [integral_congr_ae (Eventually.of_forall hodd), integral_neg]
    linarith
  rw [show (fun v : ℝ ↦ (v - u) ^ 3 * NumericalAnalysis.FiniteVolume.gibbsMaxwellian
        stdGaussianKernel rho u (Real.sqrt theta) v) =
      fun v ↦ (v - u) ^ 3 * NumericalAnalysis.FiniteVolume.gibbsMaxwellian
        stdGaussianKernel rho u (Real.sqrt theta) ((v - u) + u) by ext v; simp,
    integral_sub_right_eq_self (μ := volume)
      (fun w : ℝ ↦ w ^ 3 * NumericalAnalysis.FiniteVolume.gibbsMaxwellian
        stdGaussianKernel rho u (Real.sqrt theta) (w + u)) u, h0]

/-- Conserved macroscopic state `(ρ, ρ u, ρ u^2 / 2 + ρ θ / 2)` from primitive variables. -/
def macroState (rho u theta : ℝ) : Fin 3 → ℝ := ![rho, rho * u, rho * u ^ 2 / 2 + rho * theta / 2]

/-- Unfolding formula for `macroState`. -/
theorem macroState_def (rho u theta : ℝ) :
    macroState rho u theta = ![rho, rho * u, rho * u ^ 2 / 2 + rho * theta / 2] := rfl

@[simp, grind =] theorem macroState_zero (rho u theta : ℝ) : macroState rho u theta 0 = rho := rfl
@[simp, grind =] theorem macroState_one (rho u theta : ℝ) :
    macroState rho u theta 1 = rho * u := rfl
@[simp, grind =] theorem macroState_two (rho u theta : ℝ) :
    macroState rho u theta 2 = rho * u ^ 2 / 2 + rho * theta / 2 := rfl

/-- Bulk macroscopic velocity `u = U_1 / U_0` extracted from conserved state `U`. -/
def macroVelocity (U : Fin 3 → ℝ) : ℝ := U 1 / U 0

/-- Unfolding formula for `macroVelocity`. -/
theorem macroVelocity_def (U : Fin 3 → ℝ) : macroVelocity U = U 1 / U 0 := rfl

/-- Macroscopic temperature `θ = 2 (U_2 / U_0) - (U_1 / U_0)^2` extracted from `U`. -/
def macroTemp (U : Fin 3 → ℝ) : ℝ := 2 * (U 2 / U 0) - (U 1 / U 0) ^ 2

/-- Unfolding formula for `macroTemp`. -/
theorem macroTemp_def (U : Fin 3 → ℝ) : macroTemp U = 2 * (U 2 / U 0) - (U 1 / U 0) ^ 2 := rfl

@[simp] theorem macroVelocity_macroState {rho : ℝ} (hrho : rho ≠ 0) (u theta : ℝ) :
    macroVelocity (macroState rho u theta) = u := by
  rw [macroVelocity_def, macroState_zero, macroState_one, mul_div_cancel_left₀ u hrho]

@[simp] theorem macroTemp_macroState {rho : ℝ} (hrho : rho ≠ 0) (u theta : ℝ) :
    macroTemp (macroState rho u theta) = theta := by
  rw [macroTemp_def, macroState_zero, macroState_one, macroState_two]; field_simp [hrho]; ring

/-- Round-trip reconstruction of `U` from `(U 0, macroVelocity U, macroTemp U)` for `U 0 ≠ 0`. -/
theorem macroState_eq_self {U : Fin 3 → ℝ} (h0 : U 0 ≠ 0) :
    macroState (U 0) (macroVelocity U) (macroTemp U) = U := by
  have h1 : macroState (U 0) (macroVelocity U) (macroTemp U) 1 = U 1 := by
    simp [macroVelocity_def, mul_div_cancel₀ _ h0]
  have h2 : macroState (U 0) (macroVelocity U) (macroTemp U) 2 = U 2 := by
    rw [macroState_two, macroVelocity_def, macroTemp_def]; field_simp [h0]; ring
  ext i; fin_cases i
  · rfl
  · exact h1
  · exact h2

/-- Macroscopic moment flux `G(ρ, u, θ, q)` written in primitive variables and heat flux `q`. -/
def macroFluxFromPrim (rho u theta q : ℝ) : Fin 3 → ℝ :=
  ![rho * u, rho * u ^ 2 + rho * theta, (rho * u ^ 2 / 2 + rho * theta / 2 + rho * theta) * u + q]

/-- Unfolding formula for `macroFluxFromPrim`. -/
theorem macroFluxFromPrim_def (rho u theta q : ℝ) :
    macroFluxFromPrim rho u theta q =
      ![rho * u, rho * u ^ 2 + rho * theta,
        (rho * u ^ 2 / 2 + rho * theta / 2 + rho * theta) * u + q] := rfl

@[simp, grind =] theorem macroFluxFromPrim_zero (rho u theta q : ℝ) :
    macroFluxFromPrim rho u theta q 0 = rho * u := rfl

/-- Macroscopic moment flux `G(U, q)` evaluated on conserved state `U` and heat flux `q`. -/
def macroFlux (U : Fin 3 → ℝ) (q : ℝ) : Fin 3 → ℝ :=
  macroFluxFromPrim (U 0) (macroVelocity U) (macroTemp U) q

/-- Unfolding formula for `macroFlux`. -/
theorem macroFlux_def (U : Fin 3 → ℝ) (q : ℝ) :
    macroFlux U q = macroFluxFromPrim (U 0) (macroVelocity U) (macroTemp U) q := rfl

/-- Evaluation of `macroFlux` on `macroState rho u theta` for `rho ≠ 0`. -/
theorem macroFlux_macroState {rho : ℝ} (hrho : rho ≠ 0) (u theta q : ℝ) :
    macroFlux (macroState rho u theta) q = macroFluxFromPrim rho u theta q := by
  rw [macroFlux_def, macroState_zero, macroVelocity_macroState hrho, macroTemp_macroState hrho]

/-- Explicit conserved-variable expression for `macroFlux U q` when `U 0 ≠ 0`. -/
theorem macroFlux_apply_of_ne_zero {U : Fin 3 → ℝ} (h0 : U 0 ≠ 0) (q : ℝ) :
    macroFlux U q = ![U 1, 2 * U 2, (3 * U 2 - U 1 ^ 2 / U 0) * (U 1 / U 0) + q] := by
  have hc0 : macroFlux U q 0 = U 1 := by change U 0 * (U 1 / U 0) = U 1; field_simp [h0]
  have hc1 : macroFlux U q 1 = 2 * U 2 := by
    change U 0 * (U 1 / U 0) ^ 2 + U 0 * (2 * (U 2 / U 0) - (U 1 / U 0) ^ 2) = 2 * U 2
    field_simp [h0]; ring
  have hc2 : macroFlux U q 2 = (3 * U 2 - U 1 ^ 2 / U 0) * (U 1 / U 0) + q := by
    change (U 0 * (U 1 / U 0) ^ 2 / 2 + U 0 * (2 * (U 2 / U 0) - (U 1 / U 0) ^ 2) / 2 +
      U 0 * (2 * (U 2 / U 0) - (U 1 / U 0) ^ 2)) * (U 1 / U 0) + q = _; field_simp [h0]; ring
  ext i; fin_cases i <;> [exact hc0; exact hc1; exact hc2]

/-- BGK relaxation collision operator `(M(v) - f(v)) / Kn`. -/
def bgkCollision (Kn : ℝ) (M f : ℝ → ℝ) (v : ℝ) : ℝ := (M v - f v) / Kn

/-- Unfolding formula for `bgkCollision`. -/
theorem bgkCollision_def (Kn : ℝ) (M f : ℝ → ℝ) (v : ℝ) :
    bgkCollision Kn M f v = (M v - f v) / Kn := rfl

/-- Macroscopic moment vector `∫_ℝ ψ(v) f(v) dv` of a distribution `f`. -/
def kineticMoments (f : ℝ → ℝ) : Fin 3 → ℝ := fun a ↦ ∫ v : ℝ, psi v a * f v

/-- Unfolding formula for `kineticMoments`. -/
theorem kineticMoments_def (f : ℝ → ℝ) :
    kineticMoments f = fun a ↦ ∫ v : ℝ, psi v a * f v := rfl

/-- Kinetic heat flux `q = (1/2) ∫_ℝ (v - u)^3 f(v) dv`. -/
def kineticHeatFlux (f : ℝ → ℝ) (u : ℝ) : ℝ := (1 / 2 : ℝ) * ∫ v : ℝ, (v - u) ^ 3 * f v

/-- Unfolding formula for `kineticHeatFlux`. -/
theorem kineticHeatFlux_def (f : ℝ → ℝ) (u : ℝ) :
    kineticHeatFlux f u = (1 / 2 : ℝ) * ∫ v : ℝ, (v - u) ^ 3 * f v := rfl

/-- Kinetic moment flux vector `∫_ℝ v ψ(v) f(v) dv`. -/
def kineticMomentFlux (f : ℝ → ℝ) : Fin 3 → ℝ := fun a ↦ ∫ v : ℝ, v * (psi v a * f v)

/-- Unfolding formula for `kineticMomentFlux`. -/
theorem kineticMomentFlux_def (f : ℝ → ℝ) :
    kineticMomentFlux f = fun a ↦ ∫ v : ℝ, v * (psi v a * f v) := rfl

/-- Moments of `contMaxwellian rho u theta` equal `macroState rho u theta` for `0 < theta`. -/
theorem kineticMoments_contMaxwellian (rho u : ℝ) {theta : ℝ} (htheta : 0 < theta) :
    kineticMoments (contMaxwellian rho u theta) = macroState rho u theta := by
  ext a; fin_cases a
  · simpa [kineticMoments, psi_zero] using integral_contMaxwellian rho u htheta
  · simpa [kineticMoments, psi_one] using integral_mul_contMaxwellian rho u htheta
  · simpa [kineticMoments, psi_two] using integral_energy_contMaxwellian rho u htheta

/-- Exact vanishing of the continuum BGK collision invariants. -/
theorem kineticMoments_bgkCollision_eq_zero (Kn : ℝ) {f : ℝ → ℝ}
    (hf0 : Integrable f volume) (hf1 : Integrable (fun v ↦ v * f v) volume)
    (hf2 : Integrable (fun v ↦ v ^ 2 * f v) volume)
    (hpos : 0 < macroTemp (kineticMoments f)) :
    let U := kineticMoments f
    let M := contMaxwellian (U 0) (macroVelocity U) (macroTemp U)
    ∀ a : Fin 3, (∫ v : ℝ, psi v a * bgkCollision Kn M f v) = 0 := by
  intro U M a
  have hrho_ne : U 0 ≠ 0 := fun h0 ↦ by
    have h0' : kineticMoments f 0 = 0 := h0
    have htemp := hpos; rw [macroTemp_def, h0'] at htemp; simp at htemp
  have hM_eq : M = fun v ↦ NumericalAnalysis.FiniteVolume.gibbsMaxwellian
      stdGaussianKernel (U 0) (macroVelocity U) (Real.sqrt (macroTemp U)) v :=
    funext (contMaxwellian_eq_gibbsMaxwellian (U 0) (macroVelocity U) hpos)
  have hM0 : Integrable M volume := hM_eq ▸
    NumericalAnalysis.FiniteVolume.integrable_gibbsMaxwellian
      isKineticKernel_stdGaussianKernel (U 0) (macroVelocity U) (Real.sqrt_pos.mpr hpos)
  have hM1 : Integrable (fun v ↦ v * M v) volume := hM_eq ▸
    NumericalAnalysis.FiniteVolume.integrable_mul_gibbsMaxwellian
      isKineticKernel_stdGaussianKernel (U 0) (macroVelocity U) (Real.sqrt_pos.mpr hpos)
  have hM2 : Integrable (fun v ↦ v ^ 2 * M v) volume := hM_eq ▸
    NumericalAnalysis.FiniteVolume.integrable_sq_mul_gibbsMaxwellian
      isKineticKernel_stdGaussianKernel (U 0) (macroVelocity U) (Real.sqrt_pos.mpr hpos)
  have haM : Integrable (fun v ↦ psi v a * M v) volume := by
    fin_cases a
    · simpa [psi_zero] using hM0
    · simpa [psi_one] using hM1
    · simpa [psi_two, div_eq_inv_mul, mul_assoc] using hM2.const_mul (1 / 2 : ℝ)
  have haf : Integrable (fun v ↦ psi v a * f v) volume := by
    fin_cases a
    · simpa [psi_zero] using hf0
    · simpa [psi_one] using hf1
    · simpa [psi_two, div_eq_inv_mul, mul_assoc] using hf2.const_mul (1 / 2 : ℝ)
  rw [show (fun v : ℝ ↦ psi v a * bgkCollision Kn M f v) =
      fun v ↦ Kn⁻¹ * (psi v a * M v - psi v a * f v) by ext v; rw [bgkCollision]; ring,
    integral_const_mul, integral_sub haM haf]
  have hmom : (∫ v : ℝ, psi v a * M v) = U a := by
    have hm := congrFun (kineticMoments_contMaxwellian (U 0) (macroVelocity U) hpos) a
    rwa [macroState_eq_self hrho_ne] at hm
  rw [hmom, show (∫ v : ℝ, psi v a * f v) = U a from rfl, sub_self, mul_zero]

/-- Exact continuum moment-flux identity `∫_ℝ v ψ(v) f(v) dv = G(U, q)`. -/
theorem kineticMomentFlux_eq_macroFlux {f : ℝ → ℝ}
    (hf0 : Integrable f volume) (hf1 : Integrable (fun v ↦ v * f v) volume)
    (hf2 : Integrable (fun v ↦ v ^ 2 * f v) volume)
    (hf3 : Integrable (fun v ↦ v ^ 3 * f v) volume) (h0 : kineticMoments f 0 ≠ 0) :
    let U := kineticMoments f
    kineticMomentFlux f = macroFlux U (kineticHeatFlux f (macroVelocity U)) := by
  intro U; set u := macroVelocity U
  have hU0 : (∫ v : ℝ, f v) = U 0 := by simp [U, kineticMoments, psi_zero]
  have hU1 : (∫ v : ℝ, v * f v) = U 1 := by simp [U, kineticMoments, psi_one]
  have hU2 : (∫ v : ℝ, v ^ 2 * f v) = 2 * U 2 := by
    have h : U 2 = (1 / 2 : ℝ) * ∫ v : ℝ, v ^ 2 * f v := by
      change (∫ v : ℝ, (v ^ 2 / 2) * f v) = _; rw [← integral_const_mul]; congr 1; ext v; ring
    linarith
  have hi1 : Integrable (fun v ↦ v ^ 3 * f v - 3 * u * (v ^ 2 * f v)) volume :=
    hf3.sub (hf2.const_mul (3 * u))
  have hi2 : Integrable (fun v ↦ (v ^ 3 * f v - 3 * u * (v ^ 2 * f v)) +
      3 * u ^ 2 * (v * f v)) volume := hi1.add (hf1.const_mul (3 * u ^ 2))
  have hq : kineticHeatFlux f u = (1 / 2 : ℝ) * (∫ v : ℝ, v ^ 3 * f v) -
      (3 / 2 : ℝ) * u * (2 * U 2) + (3 / 2 : ℝ) * u ^ 2 * U 1 - (1 / 2 : ℝ) * u ^ 3 * U 0 := by
    have hexp : (fun v : ℝ ↦ (v - u) ^ 3 * f v) = fun v ↦
        ((v ^ 3 * f v - 3 * u * (v ^ 2 * f v)) + 3 * u ^ 2 * (v * f v)) - u ^ 3 * f v := by
      ext v; ring
    rw [kineticHeatFlux, hexp, integral_sub hi2 (hf0.const_mul _),
      integral_add hi1 (hf1.const_mul _), integral_sub hf3 (hf2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hU0, hU1, hU2]; ring
  rw [macroFlux_apply_of_ne_zero h0]
  have hc0 : kineticMomentFlux f 0 = U 1 := by simpa [kineticMomentFlux, psi_zero] using hU1
  have hc1 : kineticMomentFlux f 1 = 2 * U 2 := by
    simpa [kineticMomentFlux, psi_one, sq, mul_assoc] using hU2
  have hc2 : kineticMomentFlux f 2 =
      (3 * U 2 - U 1 ^ 2 / U 0) * (U 1 / U 0) + kineticHeatFlux f u := by
    have h3 : (∫ v : ℝ, v * (psi v 2 * f v)) = (1 / 2 : ℝ) * ∫ v : ℝ, v ^ 3 * f v := by
      rw [← integral_const_mul]; congr 1; ext v; rw [psi_two]; ring
    have hdiff : (1 / 2 : ℝ) * (∫ v : ℝ, v ^ 3 * f v) =
        (3 * U 2 - U 1 ^ 2 / U 0) * (U 1 / U 0) + kineticHeatFlux f u := by
      rw [hq]; dsimp only [u, macroVelocity_def]; field_simp [h0]; ring
    rw [kineticMomentFlux, h3]; exact hdiff
  ext a; fin_cases a <;> [exact hc0; exact hc1; exact hc2]

/-- Jacobian matrix `∂G(U, 0)/∂U` of the zero-heat-flux macroscopic flux at `(u, θ)`. -/
def macroFluxZeroJacobian (u theta : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 2;
     u ^ 3 / 2 - (3 / 2) * u * theta, -(3 / 2) * u ^ 2 + (3 / 2) * theta, 3 * u]

/-- Unfolding formula for `macroFluxZeroJacobian`. -/
theorem macroFluxZeroJacobian_def (u theta : ℝ) :
    macroFluxZeroJacobian u theta = !![0, 1, 0; 0, 0, 2;
      u ^ 3 / 2 - (3 / 2) * u * theta, -(3 / 2) * u ^ 2 + (3 / 2) * theta, 3 * u] := rfl

/-- Characteristic polynomial of `macroFluxZeroJacobian u theta`. -/
theorem det_sub_macroFluxZeroJacobian (lam u theta : ℝ) :
    (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - macroFluxZeroJacobian u theta).det =
      (lam - u) * ((lam - u) ^ 2 - 3 * theta) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    macroFluxZeroJacobian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.isValue]; norm_num; ring

/-- Eigenvalue roots `u`, `u - √(3θ)`, and `u + √(3θ)` of `macroFluxZeroJacobian u theta`. -/
theorem det_sub_macroFluxZeroJacobian_waveSpeeds (u : ℝ) {theta : ℝ} (htheta : 0 ≤ theta) :
    let J := macroFluxZeroJacobian u theta
    (u • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J).det = 0 ∧
    ((u - Real.sqrt (3 * theta)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J).det = 0 ∧
    ((u + Real.sqrt (3 * theta)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J).det = 0 := by
  have hsq : Real.sqrt (3 * theta) ^ 2 = 3 * theta := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_⟩ <;> rw [det_sub_macroFluxZeroJacobian]
  · simp
  · rw [show u - Real.sqrt (3 * theta) - u = -Real.sqrt (3 * theta) by ring, neg_sq, hsq,
      sub_self, mul_zero]
  · rw [show u + Real.sqrt (3 * theta) - u = Real.sqrt (3 * theta) by ring, hsq, sub_self,
      mul_zero]

end ContinuumBGK

/-! ### 2. Mieussens' Conservative Discrete Maxwellian -/

section DiscreteMaxwellian

/-- Mieussens' discrete Maxwellian `exp(α₀ + α₁ v_k + α₂ v_k^2 / 2)` on velocity grid `v`. -/
def discreteMaxwellian {N_v : ℕ} (v : Fin N_v → ℝ) (alpha : Fin 3 → ℝ) (k : Fin N_v) : ℝ :=
  Real.exp (alpha 0 + alpha 1 * v k + alpha 2 * (v k ^ 2 / 2))

/-- Unfolding formula for `discreteMaxwellian`. -/
theorem discreteMaxwellian_def {N_v : ℕ} (v : Fin N_v → ℝ) (alpha : Fin 3 → ℝ) (k : Fin N_v) :
    discreteMaxwellian v alpha k =
      Real.exp (alpha 0 + alpha 1 * v k + alpha 2 * (v k ^ 2 / 2)) := rfl

/-- Strict positivity of `discreteMaxwellian`. -/
theorem discreteMaxwellian_pos {N_v : ℕ} (v : Fin N_v → ℝ) (alpha : Fin 3 → ℝ) (k : Fin N_v) :
    0 < discreteMaxwellian v alpha k := Real.exp_pos _

/-- Discrete moment constraints `∑_k ω_k ψ(v_k) M_k(α) = U` on quadrature `(v, ω)`. -/
def HasMomentConstraints {N_v : ℕ} (v ω : Fin N_v → ℝ) (U alpha : Fin 3 → ℝ) : Prop :=
  ∀ a : Fin 3, (∑ k : Fin N_v, ω k * psi (v k) a * discreteMaxwellian v alpha k) = U a

/-- Unfolding characterization of `HasMomentConstraints`. -/
theorem hasMomentConstraints_iff {N_v : ℕ} (v ω : Fin N_v → ℝ) (U alpha : Fin 3 → ℝ) :
    HasMomentConstraints v ω U alpha ↔
      ∀ a : Fin 3, (∑ k : Fin N_v, ω k * psi (v k) a * discreteMaxwellian v alpha k) = U a :=
  Iff.rfl

/-- Reduced partition function `Z(β) = ∑_k ω_k exp(β_0 v_k + β_1 v_k^2 / 2)`. -/
def mieussensPartition {N_v : ℕ} (v ω : Fin N_v → ℝ) (beta : Fin 2 → ℝ) : ℝ :=
  ∑ k : Fin N_v, ω k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))

/-- Unfolding formula for `mieussensPartition`. -/
theorem mieussensPartition_def {N_v : ℕ} (v ω : Fin N_v → ℝ) (beta : Fin 2 → ℝ) :
    mieussensPartition v ω beta =
      ∑ k : Fin N_v, ω k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2)) := rfl

/-- Normalization multiplier `α₀(ρ, β) = log ρ - log Z(β)` ensuring zeroth-moment match. -/
def mieussensAlpha0 {N_v : ℕ} (v ω : Fin N_v → ℝ) (rho : ℝ) (beta : Fin 2 → ℝ) : ℝ :=
  Real.log rho - Real.log (mieussensPartition v ω beta)

/-- Unfolding formula for `mieussensAlpha0`. -/
theorem mieussensAlpha0_def {N_v : ℕ} (v ω : Fin N_v → ℝ) (rho : ℝ) (beta : Fin 2 → ℝ) :
    mieussensAlpha0 v ω rho beta = Real.log rho - Real.log (mieussensPartition v ω beta) := rfl

/-- Reduced convex dual objective `Φ(β) = log Z(β) - (β_0 u + β_1 e)`. -/
def mieussensDualObj {N_v : ℕ} (v ω : Fin N_v → ℝ) (u e_per_rho : ℝ) (beta : Fin 2 → ℝ) : ℝ :=
  Real.log (mieussensPartition v ω beta) - (beta 0 * u + beta 1 * e_per_rho)

/-- Unfolding formula for `mieussensDualObj`. -/
theorem mieussensDualObj_def {N_v : ℕ} (v ω : Fin N_v → ℝ) (u e_per_rho : ℝ) (beta : Fin 2 → ℝ) :
    mieussensDualObj v ω u e_per_rho beta =
      Real.log (mieussensPartition v ω beta) - (beta 0 * u + beta 1 * e_per_rho) := rfl

/-- Gradient `∇Φ(β)` of Mieussens' reduced dual objective. -/
def mieussensDualGrad {N_v : ℕ} (v ω : Fin N_v → ℝ) (u e_per_rho : ℝ) (beta : Fin 2 → ℝ) :
    Fin 2 → ℝ := ![(∑ k : Fin N_v, ω k * v k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) /
        mieussensPartition v ω beta - u,
    (∑ k : Fin N_v, ω k * (v k ^ 2 / 2) * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) /
        mieussensPartition v ω beta - e_per_rho]

/-- Unfolding formula for `mieussensDualGrad`. -/
theorem mieussensDualGrad_def {N_v : ℕ} (v ω : Fin N_v → ℝ) (u e_per_rho : ℝ) (beta : Fin 2 → ℝ) :
    mieussensDualGrad v ω u e_per_rho beta =
      ![(∑ k : Fin N_v, ω k * v k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) /
          mieussensPartition v ω beta - u,
        (∑ k : Fin N_v,
          ω k * (v k ^ 2 / 2) * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) /
          mieussensPartition v ω beta - e_per_rho] := rfl

/-- Covariance Hessian `∇^2 Φ(β)` of Mieussens' reduced dual objective. -/
def mieussensDualHess {N_v : ℕ} (v ω : Fin N_v → ℝ) (beta : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let Z := mieussensPartition v ω beta
  let w : Fin N_v → ℝ := fun k ↦ ω k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2)) / Z
  let z : Fin N_v → Fin 2 → ℝ := fun k ↦ ![v k, v k ^ 2 / 2]
  let m : Fin 2 → ℝ := fun a ↦ ∑ k : Fin N_v, w k * z k a
  Matrix.of fun a b ↦ (∑ k : Fin N_v, w k * z k a * z k b) - m a * m b

/-- Unfolding formula for `mieussensDualHess`. -/
theorem mieussensDualHess_def {N_v : ℕ} (v ω : Fin N_v → ℝ) (beta : Fin 2 → ℝ) :
    mieussensDualHess v ω beta =
      let Z := mieussensPartition v ω beta
      let w : Fin N_v → ℝ := fun k ↦ ω k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2)) / Z
      let z : Fin N_v → Fin 2 → ℝ := fun k ↦ ![v k, v k ^ 2 / 2]
      let m : Fin 2 → ℝ := fun a ↦ ∑ k : Fin N_v, w k * z k a
      Matrix.of fun a b ↦ (∑ k : Fin N_v, w k * z k a * z k b) - m a * m b := rfl

/-- Positivity of `mieussensPartition` when weights are nonnegative and one weight is positive. -/
theorem mieussensPartition_pos {N_v : ℕ} {v ω : Fin N_v → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (hω_pos : ∃ k, 0 < ω k) (beta : Fin 2 → ℝ) : 0 < mieussensPartition v ω beta := by
  obtain ⟨k₀, hk₀⟩ := hω_pos
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hω k) (Real.exp_pos _).le)
    ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (Real.exp_pos _)⟩

private lemma mieussensDualGrad_eq_zero_iff_moments {N_v : ℕ} {v ω : Fin N_v → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (hω_pos : ∃ k, 0 < ω k) {U : Fin 3 → ℝ} (hU0 : 0 < U 0)
    (alpha : Fin 3 → ℝ) :
    HasMomentConstraints v ω U alpha ↔
      alpha 0 = mieussensAlpha0 v ω (U 0) ![alpha 1, alpha 2] ∧
        mieussensDualGrad v ω (U 1 / U 0) (U 2 / U 0) ![alpha 1, alpha 2] = 0 := by
  set beta : Fin 2 → ℝ := ![alpha 1, alpha 2]
  have hZpos := mieussensPartition_pos (v := v) hω hω_pos beta; have hZne := hZpos.ne'
  have hexp : ∀ k : Fin N_v, discreteMaxwellian v alpha k =
      Real.exp (alpha 0) * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2)) := fun k ↦ by
    rw [discreteMaxwellian_def, ← Real.exp_add]; congr 1; simp [beta, add_assoc]
  have hsum0 : (∑ k : Fin N_v, ω k * psi (v k) 0 * discreteMaxwellian v alpha k) =
      Real.exp (alpha 0) * mieussensPartition v ω beta := by
    simp_rw [psi_zero, mul_one, hexp, mul_left_comm (ω _), ← Finset.mul_sum]; rfl
  have hsum1 : (∑ k : Fin N_v, ω k * psi (v k) 1 * discreteMaxwellian v alpha k) =
      Real.exp (alpha 0) *
        ∑ k : Fin N_v, ω k * v k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2)) := by
    simp_rw [psi_one, hexp, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum2 : (∑ k : Fin N_v, ω k * psi (v k) 2 * discreteMaxwellian v alpha k) =
      Real.exp (alpha 0) *
        ∑ k : Fin N_v, ω k * (v k ^ 2 / 2) * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2)) := by
    simp_rw [psi_two, hexp, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  constructor
  · intro hC; have hc0 := hC 0; rw [hsum0] at hc0
    have ha0_exp : Real.exp (alpha 0) = U 0 / mieussensPartition v ω beta :=
      eq_div_of_mul_eq hZne hc0
    refine ⟨by rw [← Real.log_exp (alpha 0), ha0_exp, Real.log_div hU0.ne' hZne,
      mieussensAlpha0], ?_⟩
    have hc1 := hC 1; rw [hsum1, ha0_exp] at hc1
    have hc2 := hC 2; rw [hsum2, ha0_exp] at hc2
    ext i; fin_cases i
    · dsimp [mieussensDualGrad]; rw [sub_eq_zero, div_eq_div_iff hZne hU0.ne']
      calc (∑ k, ω k * v k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) * U 0 =
            (mieussensPartition v ω beta * (U 0 / mieussensPartition v ω beta)) *
              (∑ k, ω k * v k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) := by
            rw [mul_div_cancel₀ _ hZne, mul_comm]
        _ = mieussensPartition v ω beta * ((U 0 / mieussensPartition v ω beta) *
              ∑ k, ω k * v k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) := by ring
        _ = U 1 * mieussensPartition v ω beta := by rw [hc1, mul_comm]
    · dsimp [mieussensDualGrad]; rw [sub_eq_zero, div_eq_div_iff hZne hU0.ne']
      calc (∑ k, ω k * (v k ^ 2 / 2) * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) * U 0 =
            (mieussensPartition v ω beta * (U 0 / mieussensPartition v ω beta)) *
              (∑ k, ω k * (v k ^ 2 / 2) * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) := by
            rw [mul_div_cancel₀ _ hZne, mul_comm]
        _ = mieussensPartition v ω beta * ((U 0 / mieussensPartition v ω beta) *
              ∑ k, ω k * (v k ^ 2 / 2) * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) := by
            ring
        _ = U 2 * mieussensPartition v ω beta := by rw [hc2, mul_comm]
  · rintro ⟨ha0, hgrad⟩ a
    have ha0_exp : Real.exp (alpha 0) = U 0 / mieussensPartition v ω beta := by
      rw [ha0, mieussensAlpha0, Real.exp_sub, Real.exp_log hU0, Real.exp_log hZpos]
    have hg0 : (∑ k : Fin N_v, ω k * v k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) /
        mieussensPartition v ω beta = U 1 / U 0 := by
      have h0' := congrFun hgrad 0; dsimp [mieussensDualGrad] at h0'; linarith
    have hg1 : (∑ k : Fin N_v, ω k * (v k ^ 2 / 2) *
        Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) / mieussensPartition v ω beta =
        U 2 / U 0 := by
      have h1' := congrFun hgrad 1; dsimp [mieussensDualGrad] at h1'; linarith
    fin_cases a
    · change ∑ k, ω k * psi (v k) 0 * discreteMaxwellian v alpha k = U 0
      rw [hsum0, ha0_exp, div_mul_cancel₀ _ hZne]
    · change ∑ k, ω k * psi (v k) 1 * discreteMaxwellian v alpha k = U 1
      rw [hsum1, ha0_exp, show (U 0 / mieussensPartition v ω beta) * ∑ k, _ =
        U 0 * ((∑ k, _) / mieussensPartition v ω beta) by ring, hg0, mul_div_cancel₀ _ hU0.ne']
    · change ∑ k, ω k * psi (v k) 2 * discreteMaxwellian v alpha k = U 2
      rw [hsum2, ha0_exp, show (U 0 / mieussensPartition v ω beta) * ∑ k, _ =
        U 0 * ((∑ k, _) / mieussensPartition v ω beta) by ring, hg1, mul_div_cancel₀ _ hU0.ne']

private lemma lagrange_variance_identity {N_v : ℕ} (w s : Fin N_v → ℝ) :
    2 * ((∑ k : Fin N_v, s k ^ 2 * w k) * (∑ j : Fin N_v, w j) -
        (∑ k : Fin N_v, s k * w k) ^ 2) =
      ∑ j : Fin N_v, ∑ k : Fin N_v, w j * w k * (s j - s k) ^ 2 := by
  have hexp : ∀ j k : Fin N_v, w j * w k * (s j - s k) ^ 2 =
      (s j ^ 2 * w j) * w k + w j * (s k ^ 2 * w k) - 2 * ((s j * w j) * (s k * w k)) := fun j k ↦
    by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]; ring

private lemma exists_ne_on_three_nodes {N_v : ℕ} {v ω : Fin N_v → ℝ}
    {k₀ k₁ k₂ : Fin N_v} (h01 : v k₀ ≠ v k₁) (h02 : v k₀ ≠ v k₂) (h12 : v k₁ ≠ v k₂)
    (hω0 : 0 < ω k₀) (hω1 : 0 < ω k₁) (hω2 : 0 < ω k₂) {d : Fin 2 → ℝ} (hd : d ≠ 0) :
    ∃ j k : Fin N_v, 0 < ω j ∧ 0 < ω k ∧
      d 0 * v j + d 1 * (v j ^ 2 / 2) ≠ d 0 * v k + d 1 * (v k ^ 2 / 2) := by
  by_contra hnone; push Not at hnone
  have h01s := hnone k₀ k₁ hω0 hω1; have h02s := hnone k₀ k₂ hω0 hω2
  have h1 : d 0 + d 1 * ((v k₁ + v k₀) / 2) = 0 :=
    (mul_eq_zero.mp (show (v k₁ - v k₀) * (d 0 + d 1 * ((v k₁ + v k₀) / 2)) = 0 by
      linarith)).resolve_left (sub_ne_zero.mpr h01.symm)
  have h2 : d 0 + d 1 * ((v k₂ + v k₀) / 2) = 0 :=
    (mul_eq_zero.mp (show (v k₂ - v k₀) * (d 0 + d 1 * ((v k₂ + v k₀) / 2)) = 0 by
      linarith)).resolve_left (sub_ne_zero.mpr h02.symm)
  have hdiv2 : (v k₂ - v k₁) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr h12.symm) two_ne_zero
  have hd1 : d 1 = 0 :=
    (mul_eq_zero.mp (show d 1 * ((v k₂ - v k₁) / 2) = 0 by linarith)).resolve_right hdiv2
  have hd0 : d 0 = 0 := by rw [hd1, zero_mul, add_zero] at h1; exact h1
  exact hd (by ext i; fin_cases i <;> assumption)

private lemma mieussensVariance_pos {N_v : ℕ} {v ω : Fin N_v → ℝ} (hω : ∀ k, 0 ≤ ω k)
    {k₀ k₁ k₂ : Fin N_v} (h01 : v k₀ ≠ v k₁) (h02 : v k₀ ≠ v k₂) (h12 : v k₁ ≠ v k₂)
    (hω0 : 0 < ω k₀) (hω1 : 0 < ω k₁) (hω2 : 0 < ω k₂) (beta : Fin 2 → ℝ)
    {d : Fin 2 → ℝ} (hd : d ≠ 0) :
    let W : Fin N_v → ℝ := fun k ↦ ω k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))
    let s : Fin N_v → ℝ := fun k ↦ d 0 * v k + d 1 * (v k ^ 2 / 2)
    0 < (∑ k : Fin N_v, s k ^ 2 * W k) * (∑ k : Fin N_v, W k) - (∑ k : Fin N_v, s k * W k) ^ 2 := by
  intro W s
  obtain ⟨j', k', hj', hk', hsne⟩ := exists_ne_on_three_nodes h01 h02 h12 hω0 hω1 hω2 hd
  have hlag := lagrange_variance_identity W s
  have hsum_pos : 0 < ∑ j : Fin N_v, ∑ k : Fin N_v, W j * W k * (s j - s k) ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hω j) (Real.exp_pos _).le)
        (mul_nonneg (hω k) (Real.exp_pos _).le)) (sq_nonneg _))
      ⟨j', Finset.mem_univ j', Finset.sum_pos' (fun k _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (hω j') (Real.exp_pos _).le)
          (mul_nonneg (hω k) (Real.exp_pos _).le)) (sq_nonneg _))
        ⟨k', Finset.mem_univ k', mul_pos (mul_pos (mul_pos hj' (Real.exp_pos _))
          (mul_pos hk' (Real.exp_pos _))) (sq_pos_iff.mpr (sub_ne_zero.mpr hsne))⟩⟩
  linarith

private lemma hasDerivAt_mieussensDualRay {N_v : ℕ} {v ω : Fin N_v → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (hω_pos : ∃ k, 0 < ω k) (u e : ℝ) (beta d : Fin 2 → ℝ) (t : ℝ) :
    let Z_fn : ℝ → ℝ := fun r ↦ mieussensPartition v ω (beta + r • d)
    let W : ℝ → Fin N_v → ℝ := fun r k ↦
      ω k * Real.exp ((beta 0 + r * d 0) * v k + (beta 1 + r * d 1) * (v k ^ 2 / 2))
    let s : Fin N_v → ℝ := fun k ↦ d 0 * v k + d 1 * (v k ^ 2 / 2)
    HasDerivAt (fun r ↦ mieussensDualObj v ω u e (beta + r • d))
      ((∑ k : Fin N_v, s k * W t k) / Z_fn t - (d 0 * u + d 1 * e)) t ∧
    HasDerivAt (fun r ↦ (∑ k : Fin N_v, s k * W r k) / Z_fn r - (d 0 * u + d 1 * e))
      (((∑ k : Fin N_v, s k ^ 2 * W t k) * Z_fn t - (∑ k : Fin N_v, s k * W t k) ^ 2) /
        Z_fn t ^ 2) t := by
  intro Z_fn W s
  have hW_deriv : ∀ k r, HasDerivAt (fun x ↦ W x k) (s k * W r k) r := fun k r ↦ by
    have hlin : HasDerivAt
        (fun x : ℝ ↦ (beta 0 + x * d 0) * v k + (beta 1 + x * d 1) * (v k ^ 2 / 2)) (s k) r :=
      ((((hasDerivAt_id r).mul_const (d 0)).const_add (beta 0)).mul_const (v k) |>.congr_deriv
        (by simp)).add ((((hasDerivAt_id r).mul_const (d 1)).const_add (beta 1)).mul_const
          (v k ^ 2 / 2) |>.congr_deriv (by simp))
    simpa [W, mul_comm (ω k), mul_assoc, mul_left_comm] using hlin.exp.const_mul (ω k)
  have hZ_deriv : HasDerivAt Z_fn (∑ k : Fin N_v, s k * W t k) t := by
    rw [show Z_fn = fun r ↦ ∑ k : Fin N_v, W r k from funext fun r ↦ rfl]
    simpa using HasDerivAt.fun_sum fun k _ ↦ hW_deriv k t
  have hZ_ne : Z_fn t ≠ 0 := (mieussensPartition_pos (v := v) hω hω_pos _).ne'
  have hlin_deriv : HasDerivAt (fun r : ℝ ↦ (beta 0 + r * d 0) * u + (beta 1 + r * d 1) * e)
      (d 0 * u + d 1 * e) t :=
    ((((hasDerivAt_id t).mul_const (d 0)).const_add (beta 0)).mul_const u |>.congr_deriv
      (by simp)).add ((((hasDerivAt_id t).mul_const (d 1)).const_add (beta 1)).mul_const e
        |>.congr_deriv (by simp))
  have hderiv1 : HasDerivAt (fun r ↦ mieussensDualObj v ω u e (beta + r • d))
      ((∑ k : Fin N_v, s k * W t k) / Z_fn t - (d 0 * u + d 1 * e)) t :=
    (show (fun r ↦ mieussensDualObj v ω u e (beta + r • d)) =
      fun r ↦ Real.log (Z_fn r) - ((beta 0 + r * d 0) * u + (beta 1 + r * d 1) * e) from
      funext fun r ↦ rfl) ▸ (hZ_deriv.log hZ_ne).sub hlin_deriv
  have hnum_deriv : HasDerivAt (fun r ↦ ∑ k : Fin N_v, s k * W r k)
      (∑ k : Fin N_v, s k ^ 2 * W t k) t :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hW_deriv k t).const_mul (s k)).congr_deriv
      (Finset.sum_congr rfl fun k _ ↦ by ring)
  exact ⟨hderiv1, ((hnum_deriv.div hZ_deriv hZ_ne).sub_const (d 0 * u + d 1 * e)).congr_deriv
    (by ring)⟩

/-- **Strict convexity of Mieussens' dual objective**. -/
theorem strictConvexOn_mieussensDualObj {N_v : ℕ} {v ω : Fin N_v → ℝ}
    (hω : ∀ k, 0 ≤ ω k) {k₀ k₁ k₂ : Fin N_v}
    (h01 : v k₀ ≠ v k₁) (h02 : v k₀ ≠ v k₂) (h12 : v k₁ ≠ v k₂)
    (hω0 : 0 < ω k₀) (hω1 : 0 < ω k₁) (hω2 : 0 < ω k₂) (u e : ℝ) :
    StrictConvexOn ℝ Set.univ (mieussensDualObj v ω u e) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  set d : Fin 2 → ℝ := y - x; have hd : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  let h : ℝ → ℝ := fun t ↦ mieussensDualObj v ω u e (x + t • d)
  have h_cont : Continuous h := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_mieussensDualRay (v := v) hω ⟨k₀, hω0⟩ u e x d t).1.continuousAt
  have hderiv2_pos : ∀ t : ℝ, 0 < (deriv^[2] h) t := fun t ↦ by
    have h_deriv_eq : deriv h = fun r ↦ (∑ k : Fin N_v, (d 0 * v k + d 1 * (v k ^ 2 / 2)) *
        (ω k * Real.exp ((x 0 + r * d 0) * v k + (x 1 + r * d 1) * (v k ^ 2 / 2)))) /
        mieussensPartition v ω (x + r • d) - (d 0 * u + d 1 * e) :=
      funext fun r ↦ (hasDerivAt_mieussensDualRay (v := v) hω ⟨k₀, hω0⟩ u e x d r).1.deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [h_deriv_eq, (hasDerivAt_mieussensDualRay (v := v) hω ⟨k₀, hω0⟩ u e x d t).2.deriv]
    exact div_pos (mieussensVariance_pos hω h01 h02 h12 hω0 hω1 hω2 (x + t • d) hd)
      (sq_pos_of_pos (mieussensPartition_pos (v := v) hω ⟨k₀, hω0⟩ _))
  have h01_lt := (strictConvexOn_univ_of_deriv2_pos h_cont hderiv2_pos).2
    (Set.mem_univ 0) (Set.mem_univ 1) zero_ne_one ha hb hab
  have hpt : x + b • d = a • x + b • y := by
    ext i; simp only [d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [show a = 1 - b by linarith]; ring
  have hm : h b = mieussensDualObj v ω u e (a • x + b • y) := by simp [h, hpt]
  have hx : h 0 = mieussensDualObj v ω u e x := by simp [h]
  have hy : h 1 = mieussensDualObj v ω u e y := by simp [h, d]
  rw [show a • (0 : ℝ) + b • (1 : ℝ) = b by simp, hm, hx, hy] at h01_lt; exact h01_lt

/-- Any critical point `∇Φ(β) = 0` of Mieussens' dual objective is a global minimizer. -/
theorem isMinOn_of_mieussensDualGrad_eq_zero {N_v : ℕ} {v ω : Fin N_v → ℝ}
    (hω : ∀ k, 0 ≤ ω k) {k₀ k₁ k₂ : Fin N_v}
    (h01 : v k₀ ≠ v k₁) (h02 : v k₀ ≠ v k₂) (h12 : v k₁ ≠ v k₂)
    (hω0 : 0 < ω k₀) (hω1 : 0 < ω k₁) (hω2 : 0 < ω k₂) (u e : ℝ) {beta : Fin 2 → ℝ}
    (hgrad : mieussensDualGrad v ω u e beta = 0) :
    IsMinOn (mieussensDualObj v ω u e) Set.univ beta := by
  intro y _; let d : Fin 2 → ℝ := y - beta
  let h : ℝ → ℝ := fun t ↦ mieussensDualObj v ω u e (beta + t • d)
  have hline : h = (mieussensDualObj v ω u e) ∘ AffineMap.lineMap beta y := funext fun t ↦
    congrArg (mieussensDualObj v ω u e) (by
      rw [AffineMap.lineMap_apply_module]; ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d, Pi.sub_apply]; ring)
  have hconv : ConvexOn ℝ Set.univ h := hline ▸
    (strictConvexOn_mieussensDualObj hω h01 h02 h12 hω0 hω1 hω2 u e).convexOn.comp_affineMap
      (AffineMap.lineMap beta y)
  have hderiv0 : HasDerivAt h 0 0 := by
    have hd0 := (hasDerivAt_mieussensDualRay (v := v) hω ⟨k₀, hω0⟩ u e beta d 0).1
    dsimp only at hd0
    have hg0 : (∑ k : Fin N_v, ω k * v k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) /
        mieussensPartition v ω beta = u := by
      have h0 := congrFun hgrad 0; dsimp [mieussensDualGrad] at h0; linarith
    have hg1 : (∑ k : Fin N_v, ω k * (v k ^ 2 / 2) *
        Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) / mieussensPartition v ω beta = e := by
      have h1 := congrFun hgrad 1; dsimp [mieussensDualGrad] at h1; linarith
    have hsplit : (∑ k : Fin N_v, (d 0 * v k + d 1 * (v k ^ 2 / 2)) *
        (ω k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2)))) =
        d 0 * (∑ k, ω k * v k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) +
        d 1 * (∑ k, ω k * (v k ^ 2 / 2) * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hval : (∑ k : Fin N_v, (d 0 * v k + d 1 * (v k ^ 2 / 2)) *
        (ω k * Real.exp ((beta 0 + 0 * d 0) * v k + (beta 1 + 0 * d 1) * (v k ^ 2 / 2)))) /
        mieussensPartition v ω (beta + (0 : ℝ) • d) - (d 0 * u + d 1 * e) = 0 := by
      simp only [zero_mul, add_zero, zero_smul]
      rw [hsplit, add_div, mul_div_assoc, mul_div_assoc, hg0, hg1]; ring
    rw [hval] at hd0; exact hd0
  have hslope := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hderiv0
  rw [slope_def_field, sub_zero, div_one] at hslope
  exact sub_nonneg.mp (by simpa [h, d] using hslope)

/-- **Uniqueness of Mieussens' conservative discrete Maxwellian**. -/
theorem unique_discreteMaxwellian_of_hasMomentConstraints {N_v : ℕ} {v ω : Fin N_v → ℝ}
    (hω : ∀ k, 0 ≤ ω k) {k₀ k₁ k₂ : Fin N_v}
    (h01 : v k₀ ≠ v k₁) (h02 : v k₀ ≠ v k₂) (h12 : v k₁ ≠ v k₂)
    (hω0 : 0 < ω k₀) (hω1 : 0 < ω k₁) (hω2 : 0 < ω k₂) {U : Fin 3 → ℝ} (hU0 : 0 < U 0)
    {alpha₁ alpha₂ : Fin 3 → ℝ}
    (h1 : HasMomentConstraints v ω U alpha₁) (h2 : HasMomentConstraints v ω U alpha₂) :
    alpha₁ = alpha₂ := by
  obtain ⟨ha0₁, hg₁⟩ := (mieussensDualGrad_eq_zero_iff_moments hω ⟨k₀, hω0⟩ hU0 alpha₁).mp h1
  obtain ⟨ha0₂, hg₂⟩ := (mieussensDualGrad_eq_zero_iff_moments hω ⟨k₀, hω0⟩ hU0 alpha₂).mp h2
  have hbeta : ![alpha₁ 1, alpha₁ 2] = ![alpha₂ 1, alpha₂ 2] :=
    (strictConvexOn_mieussensDualObj hω h01 h02 h12 hω0 hω1 hω2 (U 1 / U 0)
      (U 2 / U 0)).eq_of_isMinOn
      (isMinOn_of_mieussensDualGrad_eq_zero hω h01 h02 h12 hω0 hω1 hω2 _ _ hg₁)
      (isMinOn_of_mieussensDualGrad_eq_zero hω h01 h02 h12 hω0 hω1 hω2 _ _ hg₂)
      (Set.mem_univ _) (Set.mem_univ _)
  have ha1 : alpha₁ 1 = alpha₂ 1 := by simpa using congrFun hbeta 0
  have ha2 : alpha₁ 2 = alpha₂ 2 := by simpa using congrFun hbeta 1
  have ha0 : alpha₁ 0 = alpha₂ 0 := by rw [ha0₁, ha0₂, hbeta]
  ext i; fin_cases i <;> assumption

/-- Symmetry (`IsHermitian`) of `mieussensDualHess`. -/
theorem mieussensDualHess_isHermitian {N_v : ℕ} (v ω : Fin N_v → ℝ) (beta : Fin 2 → ℝ) :
    (mieussensDualHess v ω beta).IsHermitian := by
  rw [Matrix.IsHermitian]; ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, mieussensDualHess, Matrix.of_apply]
  have hsum : (∑ k : Fin N_v,
      ω k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2)) / mieussensPartition v ω beta *
        (![v k, v k ^ 2 / 2] b) * (![v k, v k ^ 2 / 2] a)) =
      ∑ k : Fin N_v,
        ω k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2)) / mieussensPartition v ω beta *
          (![v k, v k ^ 2 / 2] a) * (![v k, v k ^ 2 / 2] b) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; ring

/-- Positive definiteness of the Mieussens dual Hessian. -/
theorem mieussensDualHess_posDef {N_v : ℕ} {v ω : Fin N_v → ℝ} (hω : ∀ k, 0 ≤ ω k)
    {k₀ k₁ k₂ : Fin N_v} (h01 : v k₀ ≠ v k₁) (h02 : v k₀ ≠ v k₂) (h12 : v k₁ ≠ v k₂)
    (hω0 : 0 < ω k₀) (hω1 : 0 < ω k₁) (hω2 : 0 < ω k₂) (beta : Fin 2 → ℝ) :
    (mieussensDualHess v ω beta).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (mieussensDualHess_isHermitian v ω beta)
    fun d hd ↦ ?_
  set Z := mieussensPartition v ω beta
  have hZpos : 0 < Z := mieussensPartition_pos (v := v) hω ⟨k₀, hω0⟩ beta
  set W : Fin N_v → ℝ := fun k ↦ ω k * Real.exp (beta 0 * v k + beta 1 * (v k ^ 2 / 2))
  set s : Fin N_v → ℝ := fun k ↦ d 0 * v k + d 1 * (v k ^ 2 / 2)
  have hexp1 : ∀ k : Fin N_v, s k ^ 2 * W k =
      d 0 * (d 0 * (W k * v k * v k) + d 1 * (W k * v k * (v k ^ 2 / 2))) +
      d 1 * (d 0 * (W k * (v k ^ 2 / 2) * v k) +
        d 1 * (W k * (v k ^ 2 / 2) * (v k ^ 2 / 2))) := fun k ↦ by dsimp only [s, W]; ring
  have heq1 : (∑ k : Fin N_v, s k ^ 2 * W k) =
      d 0 * (d 0 * (∑ k : Fin N_v, W k * v k * v k) +
        d 1 * (∑ k : Fin N_v, W k * v k * (v k ^ 2 / 2))) +
      d 1 * (d 0 * (∑ k : Fin N_v, W k * (v k ^ 2 / 2) * v k) +
        d 1 * (∑ k : Fin N_v, W k * (v k ^ 2 / 2) * (v k ^ 2 / 2))) := by
    simp only [hexp1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hexp2 : ∀ k : Fin N_v, s k * W k = d 0 * (W k * v k) + d 1 * (W k * (v k ^ 2 / 2)) :=
    fun k ↦ by dsimp only [s, W]; ring
  have heq2 : (∑ k : Fin N_v, s k * W k) =
      d 0 * (∑ k : Fin N_v, W k * v k) + d 1 * (∑ k : Fin N_v, W k * (v k ^ 2 / 2)) := by
    simp only [hexp2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiv : ∀ (p q : Fin N_v → ℝ), (∑ k : Fin N_v, W k / Z * p k * q k) =
      (∑ k : Fin N_v, W k * p k * q k) / Z := fun p q ↦ by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hdiv1 : ∀ (p : Fin N_v → ℝ), (∑ k : Fin N_v, W k / Z * p k) =
      (∑ k : Fin N_v, W k * p k) / Z := fun p ↦ by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hquad : star d ⬝ᵥ (mieussensDualHess v ω beta *ᵥ d) =
      ((∑ k : Fin N_v, s k ^ 2 * W k) * Z - (∑ k : Fin N_v, s k * W k) ^ 2) / Z ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, mieussensDualHess, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    change d 0 * ((∑ k : Fin N_v, W k / Z * v k * v k -
          (∑ k : Fin N_v, W k / Z * v k) * (∑ k : Fin N_v, W k / Z * v k)) * d 0 +
        (∑ k : Fin N_v, W k / Z * v k * (v k ^ 2 / 2) -
          (∑ k : Fin N_v, W k / Z * v k) * (∑ k : Fin N_v, W k / Z * (v k ^ 2 / 2))) * d 1) +
      d 1 * ((∑ k : Fin N_v, W k / Z * (v k ^ 2 / 2) * v k -
          (∑ k : Fin N_v, W k / Z * (v k ^ 2 / 2)) * (∑ k : Fin N_v, W k / Z * v k)) * d 0 +
        (∑ k : Fin N_v, W k / Z * (v k ^ 2 / 2) * (v k ^ 2 / 2) -
          (∑ k : Fin N_v, W k / Z * (v k ^ 2 / 2)) *
            (∑ k : Fin N_v, W k / Z * (v k ^ 2 / 2))) * d 1) = _
    rw [hdiv, hdiv, hdiv, hdiv, hdiv1, hdiv1, heq1, heq2]; field_simp [hZpos.ne']; ring
  rw [hquad]
  exact div_pos (mieussensVariance_pos hω h01 h02 h12 hω0 hω1 hω2 beta hd) (sq_pos_of_pos hZpos)

/-- Newton search direction `-(∇^2 Φ(β))^(-1) ∇Φ(β)` for Mieussens' dual problem. -/
def mieussensNewtonDir {N_v : ℕ} (v ω : Fin N_v → ℝ) (u e_per_rho : ℝ) (beta : Fin 2 → ℝ) :
    Fin 2 → ℝ := -((mieussensDualHess v ω beta)⁻¹ *ᵥ mieussensDualGrad v ω u e_per_rho beta)

/-- Unfolding formula for `mieussensNewtonDir`. -/
theorem mieussensNewtonDir_def {N_v : ℕ} (v ω : Fin N_v → ℝ) (u e_per_rho : ℝ) (beta : Fin 2 → ℝ) :
    mieussensNewtonDir v ω u e_per_rho beta =
      -((mieussensDualHess v ω beta)⁻¹ *ᵥ mieussensDualGrad v ω u e_per_rho beta) := rfl

/-- Strict descent property of the Mieussens Newton direction. -/
theorem dotProduct_mieussensDualGrad_newtonDir_neg {N_v : ℕ} {v ω : Fin N_v → ℝ}
    (hω : ∀ k, 0 ≤ ω k) {k₀ k₁ k₂ : Fin N_v}
    (h01 : v k₀ ≠ v k₁) (h02 : v k₀ ≠ v k₂) (h12 : v k₁ ≠ v k₂)
    (hω0 : 0 < ω k₀) (hω1 : 0 < ω k₁) (hω2 : 0 < ω k₂) (u e_per_rho : ℝ) (beta : Fin 2 → ℝ)
    (hgrad : mieussensDualGrad v ω u e_per_rho beta ≠ 0) :
    mieussensDualGrad v ω u e_per_rho beta ⬝ᵥ mieussensNewtonDir v ω u e_per_rho beta < 0 := by
  set H := mieussensDualHess v ω beta; set g := mieussensDualGrad v ω u e_per_rho beta
  have hH_pd : H.PosDef := mieussensDualHess_posDef hω h01 h02 h12 hω0 hω1 hω2 beta
  set p := H⁻¹ *ᵥ g
  have hHp : H *ᵥ p = g := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH_pd.isUnit),
      Matrix.one_mulVec]
  have hp_ne : p ≠ 0 := fun hp0 ↦ hgrad (by rw [← hHp, hp0, Matrix.mulVec_zero])
  have hpos : 0 < g ⬝ᵥ p := by
    rw [← hHp, dotProduct_comm]; simpa only [star_trivial] using hH_pd.dotProduct_mulVec_pos hp_ne
  rw [mieussensNewtonDir, dotProduct_neg]; change -(g ⬝ᵥ p) < 0; linarith

/-- **Existence and uniqueness of Mieussens' conservative discrete Maxwellian**. -/
theorem existsUnique_discreteMaxwellian_of_realizable {N_v : ℕ} {v ω : Fin N_v → ℝ}
    (hω : ∀ k, 0 ≤ ω k) {k₀ k₁ k₂ : Fin N_v}
    (h01 : v k₀ ≠ v k₁) (h02 : v k₀ ≠ v k₂) (h12 : v k₁ ≠ v k₂)
    (hω0 : 0 < ω k₀) (hω1 : 0 < ω k₁) (hω2 : 0 < ω k₂) {U : Fin 3 → ℝ} (hU0 : 0 < U 0)
    (hreal : ∃ w : Fin N_v → ℝ, (∀ k, 0 < w k) ∧
      (∑ k : Fin N_v, ω k * psi (v k) 0 * w k) = U 0 ∧
      (∑ k : Fin N_v, ω k * psi (v k) 1 * w k) = U 1 ∧
      (∑ k : Fin N_v, ω k * psi (v k) 2 * w k) = U 2) :
    ∃! alpha : Fin 3 → ℝ, HasMomentConstraints v ω U alpha := by
  classical
  obtain ⟨w, hw_pos, hw0, hw1, hw2⟩ := hreal
  let S : Finset (Fin N_v) := Finset.univ.filter fun k ↦ 0 < ω k
  have hk₀S : k₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω0⟩
  have hk₁S : k₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω1⟩
  have hk₂S : k₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω2⟩
  have hS : S.Nonempty := ⟨k₀, hk₀S⟩
  let q : Fin N_v → ℝ := fun k ↦ ω k * w k / U 0
  have hq_pos : ∀ k ∈ S, 0 < q k := fun k hk ↦
    div_pos (mul_pos (Finset.mem_filter.mp hk).2 (hw_pos k)) hU0
  have hq_zero : ∀ k ∉ S, ω k = 0 := fun k hk ↦ le_antisymm (by simpa [S] using hk) (hω k)
  have hq_sum : (∑ k ∈ S, q k) = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ by simp [q, hq_zero k hkS],
      show (∑ k : Fin N_v, q k) = (∑ k : Fin N_v, ω k * psi (v k) 0 * w k) / U 0 by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by simp [q, psi_zero],
      hw0, div_self hU0.ne']
  have hq_u : (∑ k ∈ S, q k * v k) = U 1 / U 0 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ by simp [q, hq_zero k hkS],
      show (∑ k : Fin N_v, q k * v k) = (∑ k : Fin N_v, ω k * psi (v k) 1 * w k) / U 0 by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by simp only [q, psi_one]; ring,
      hw1]
  have hq_e : (∑ k ∈ S, q k * (v k ^ 2 / 2)) = U 2 / U 0 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ by simp [q, hq_zero k hkS],
      show (∑ k : Fin N_v, q k * (v k ^ 2 / 2)) = (∑ k : Fin N_v, ω k * psi (v k) 2 * w k) / U 0 by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by simp only [q, psi_two]; ring,
      hw2]
  let q_min := S.inf' hS q; let ω_min := S.inf' hS ω
  have hq_min_pos : 0 < q_min := (Finset.lt_inf'_iff hS).mpr hq_pos
  have hω_min_pos : 0 < ω_min := (Finset.lt_inf'_iff hS).mpr fun k hk ↦ (Finset.mem_filter.mp hk).2
  let detV : ℝ := (v k₁ - v k₀) * (v k₂ - v k₀) * (v k₂ - v k₁) / 2
  have hdetV_abs : 0 < |detV| := abs_pos.mpr (by
    have h1 := sub_ne_zero.mpr h01.symm; have h2 := sub_ne_zero.mpr h02.symm
    have h3 := sub_ne_zero.mpr h12.symm; positivity)
  let C0 := (|v k₂ ^ 2 / 2 - v k₀ ^ 2 / 2| + |v k₁ ^ 2 / 2 - v k₀ ^ 2 / 2|) / |detV|
  let C1 := (|v k₂ - v k₀| + |v k₁ - v k₀|) / |detV|
  let C := max C0 C1 + 1
  have hC0_le : C0 ≤ C := (le_max_left C0 C1).trans (le_add_of_nonneg_right zero_le_one)
  have hC1_le : C1 ≤ C := (le_max_right C0 C1).trans (le_add_of_nonneg_right zero_le_one)
  have hC0_nn : 0 ≤ C0 := by positivity
  have hC_pos : 0 < C :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (le_max_of_le_left hC0_nn))
  have hcoercive : ∀ beta : Fin 2 → ℝ,
      Real.log ω_min + (q_min / C) * ‖beta‖ ≤
        mieussensDualObj v ω (U 1 / U 0) (U 2 / U 0) beta := by
    intro beta; let s : Fin N_v → ℝ := fun k ↦ beta 0 * v k + beta 1 * (v k ^ 2 / 2)
    obtain ⟨k_max, hk_max, hs_max⟩ := Finset.exists_mem_eq_sup' hS s
    obtain ⟨k_min, hk_min, hs_min⟩ := Finset.exists_mem_eq_inf' hS s
    let s_max := S.sup' hS s; let s_min := S.inf' hS s
    have hs_le : s_min ≤ s_max := by linarith [Finset.inf'_le s hk_max, hs_max]
    have hlog_ge : Real.log ω_min + s_max ≤ Real.log (mieussensPartition v ω beta) := by
      rw [← Real.log_exp s_max, ← Real.log_mul hω_min_pos.ne' (Real.exp_pos _).ne']
      exact Real.log_le_log (mul_pos hω_min_pos (Real.exp_pos _)) <|
        (show ω_min * Real.exp s_max ≤ ω k_max * Real.exp (s k_max) by
          rw [← hs_max]; exact mul_le_mul_of_nonneg_right (Finset.inf'_le ω hk_max)
            (Real.exp_pos _).le).trans <| Finset.single_le_sum
            (fun k _ ↦ mul_nonneg (hω k) (Real.exp_pos _).le) (Finset.mem_univ k_max)
    have hlin_le : beta 0 * (U 1 / U 0) + beta 1 * (U 2 / U 0) ≤
        s_max - q_min * (s_max - s_min) := by
      have hlin_eq : beta 0 * (U 1 / U 0) + beta 1 * (U 2 / U 0) =
          s_max - ∑ k ∈ S, q k * (s_max - s k) := by
        rw [← hq_u, ← hq_e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        have h1 : (∑ k ∈ S, q k * (s_max - s k)) =
            (∑ k ∈ S, q k) * s_max - ∑ k ∈ S, q k * s k := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [h1, hq_sum, one_mul, show (∑ k ∈ S, (beta 0 * (q k * v k) +
          beta 1 * (q k * (v k ^ 2 / 2)))) = ∑ k ∈ S, q k * s k from
            Finset.sum_congr rfl fun k _ ↦ by simp only [s]; ring]; ring
      have hsum_pos : q_min * (s_max - s_min) ≤ ∑ k ∈ S, q k * (s_max - s k) := by
        calc q_min * (s_max - s_min) ≤ q k_min * (s_max - s_min) :=
              mul_le_mul_of_nonneg_right (Finset.inf'_le q hk_min) (sub_nonneg.mpr hs_le)
          _ = q k_min * (s_max - s k_min) := by rw [← hs_min]
          _ ≤ ∑ k ∈ S, q k * (s_max - s k) := Finset.single_le_sum (fun k hk ↦
              mul_nonneg (hq_pos k hk).le (sub_nonneg.mpr (Finset.le_sup' s hk))) hk_min
      linarith
    have hgap : ∀ k ∈ S, |s k - s k₀| ≤ s_max - s_min := fun k hk ↦
      abs_le.mpr ⟨by linarith [Finset.inf'_le s hk, Finset.le_sup' s hk₀S],
        by linarith [Finset.le_sup' s hk, Finset.inf'_le s hk₀S]⟩
    have hc0 : detV * beta 0 = (s k₁ - s k₀) * (v k₂ ^ 2 / 2 - v k₀ ^ 2 / 2) -
        (s k₂ - s k₀) * (v k₁ ^ 2 / 2 - v k₀ ^ 2 / 2) := by simp only [detV, s]; ring
    have hc1 : detV * beta 1 = (v k₁ - v k₀) * (s k₂ - s k₀) -
        (v k₂ - v k₀) * (s k₁ - s k₀) := by simp only [detV, s]; ring
    have hnorm_le : ‖beta‖ ≤ C * (s_max - s_min) := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC_pos.le (sub_nonneg.mpr hs_le))).2 fun i ↦ ?_
      fin_cases i
      · have hm : |detV| * |beta 0| ≤
            (|v k₂ ^ 2 / 2 - v k₀ ^ 2 / 2| + |v k₁ ^ 2 / 2 - v k₀ ^ 2 / 2|) * (s_max - s_min) := by
          calc |detV| * |beta 0| = |(s k₁ - s k₀) * (v k₂ ^ 2 / 2 - v k₀ ^ 2 / 2) -
                  (s k₂ - s k₀) * (v k₁ ^ 2 / 2 - v k₀ ^ 2 / 2)| := by rw [← hc0, abs_mul]
            _ ≤ |(s k₁ - s k₀) * (v k₂ ^ 2 / 2 - v k₀ ^ 2 / 2)| +
                  |(s k₂ - s k₀) * (v k₁ ^ 2 / 2 - v k₀ ^ 2 / 2)| := abs_sub _ _
            _ = |s k₁ - s k₀| * |v k₂ ^ 2 / 2 - v k₀ ^ 2 / 2| +
                  |s k₂ - s k₀| * |v k₁ ^ 2 / 2 - v k₀ ^ 2 / 2| := by rw [abs_mul, abs_mul]
            _ ≤ (s_max - s_min) * |v k₂ ^ 2 / 2 - v k₀ ^ 2 / 2| +
                  (s_max - s_min) * |v k₁ ^ 2 / 2 - v k₀ ^ 2 / 2| :=
                add_le_add (mul_le_mul_of_nonneg_right (hgap k₁ hk₁S) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right (hgap k₂ hk₂S) (abs_nonneg _))
            _ = _ := by ring
        exact (by dsimp only [C0]; rw [div_mul_eq_mul_div, le_div_iff₀' hdetV_abs]; exact hm :
          |beta 0| ≤ C0 * (s_max - s_min)).trans
          (mul_le_mul_of_nonneg_right hC0_le (sub_nonneg.mpr hs_le))
      · have hm : |detV| * |beta 1| ≤ (|v k₂ - v k₀| + |v k₁ - v k₀|) * (s_max - s_min) := by
          calc |detV| * |beta 1| = |(v k₁ - v k₀) * (s k₂ - s k₀) -
                  (v k₂ - v k₀) * (s k₁ - s k₀)| := by rw [← hc1, abs_mul]
            _ ≤ |(v k₁ - v k₀) * (s k₂ - s k₀)| + |(v k₂ - v k₀) * (s k₁ - s k₀)| := abs_sub _ _
            _ = |v k₁ - v k₀| * |s k₂ - s k₀| +
                  |v k₂ - v k₀| * |s k₁ - s k₀| := by rw [abs_mul, abs_mul]
            _ ≤ |v k₁ - v k₀| * (s_max - s_min) + |v k₂ - v k₀| * (s_max - s_min) :=
                add_le_add (mul_le_mul_of_nonneg_left (hgap k₂ hk₂S) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left (hgap k₁ hk₁S) (abs_nonneg _))
            _ = _ := by ring
        exact (by dsimp only [C1]; rw [div_mul_eq_mul_div, le_div_iff₀' hdetV_abs]; exact hm :
          |beta 1| ≤ C1 * (s_max - s_min)).trans
          (mul_le_mul_of_nonneg_right hC1_le (sub_nonneg.mpr hs_le))
    have hqn : (q_min / C) * ‖beta‖ ≤ q_min * (s_max - s_min) := by
      calc (q_min / C) * ‖beta‖ = (q_min * ‖beta‖) / C := by ring
        _ ≤ (q_min * (C * (s_max - s_min))) / C :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_le hq_min_pos.le)
                hC_pos.le
        _ = q_min * (s_max - s_min) := by field_simp [hC_pos.ne']
    rw [mieussensDualObj]; linarith
  let phi : (Fin 2 → ℝ) → ℝ := mieussensDualObj v ω (U 1 / U 0) (U 2 / U 0)
  let R : ℝ := max 1 ((phi 0 - Real.log ω_min + 1) * (C / q_min))
  have hphi_cont : Continuous phi :=
    ((by unfold mieussensPartition; fun_prop : Continuous (mieussensPartition v ω)).log
      fun x ↦ (mieussensPartition_pos (v := v) hω ⟨k₀, hω0⟩ x).ne').sub
      (((continuous_apply 0).mul continuous_const).add ((continuous_apply 1).mul continuous_const))
  obtain ⟨betaStar, _, hmin_ball⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le⟩
    hphi_cont.continuousOn
  have hmin_univ : IsMinOn phi Set.univ betaStar := fun beta _ ↦ by
    by_cases hmem : beta ∈ Metric.closedBall (0 : Fin 2 → ℝ) R
    · exact hmin_ball hmem
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
      have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hmem.le)
        (div_pos hq_min_pos hC_pos).le
      rw [show q_min / C * ((phi 0 - Real.log ω_min + 1) * (C / q_min)) =
          phi 0 - Real.log ω_min + 1 by field_simp [hC_pos.ne', hq_min_pos.ne']] at hmul
      have h0_le : phi betaStar ≤ phi 0 :=
        hmin_ball (Metric.mem_closedBall_self (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le)
      calc phi betaStar ≤ phi 0 := h0_le
        _ ≤ phi 0 + 1 := le_add_of_nonneg_right zero_le_one
        _ = Real.log ω_min + (phi 0 - Real.log ω_min + 1) := by ring
        _ ≤ Real.log ω_min + (q_min / C) * ‖beta‖ := add_le_add_right hmul (Real.log ω_min)
        _ ≤ phi beta := hcoercive beta
  have hgrad_zero : mieussensDualGrad v ω (U 1 / U 0) (U 2 / U 0) betaStar = 0 := by
    have hray : ∀ d : Fin 2 → ℝ,
        (∑ k : Fin N_v, (d 0 * v k + d 1 * (v k ^ 2 / 2)) *
          (ω k * Real.exp (betaStar 0 * v k + betaStar 1 * (v k ^ 2 / 2)))) /
          mieussensPartition v ω betaStar - (d 0 * (U 1 / U 0) + d 1 * (U 2 / U 0)) = 0 :=
      fun d ↦ by
        have hd := (hasDerivAt_mieussensDualRay (v := v) hω ⟨k₀, hω0⟩
          (U 1 / U 0) (U 2 / U 0) betaStar d 0).1
        have hloc : IsLocalMin (fun r : ℝ ↦ phi (betaStar + r • d)) 0 :=
          Filter.Eventually.of_forall fun (r : ℝ) ↦
            show phi (betaStar + (0 : ℝ) • d) ≤ phi (betaStar + r • d) by
              rw [zero_smul, add_zero]; exact hmin_univ (Set.mem_univ (betaStar + r • d))
        simpa [zero_mul, add_zero, zero_smul] using hloc.hasDerivAt_eq_zero hd
    ext i; fin_cases i
    · have h0 := hray ![1, 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero] at h0
      dsimp [mieussensDualGrad]
      rw [show (∑ k : Fin N_v,
          ω k * v k * Real.exp (betaStar 0 * v k + betaStar 1 * (v k ^ 2 / 2))) =
        ∑ k : Fin N_v, v k * (ω k * Real.exp (betaStar 0 * v k + betaStar 1 * (v k ^ 2 / 2))) from
          Finset.sum_congr rfl fun k _ ↦ by ring]; exact h0
    · have h1 := hray ![0, 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add] at h1
      dsimp [mieussensDualGrad]
      rw [show (∑ k : Fin N_v, ω k * (v k ^ 2 / 2) *
          Real.exp (betaStar 0 * v k + betaStar 1 * (v k ^ 2 / 2))) =
        ∑ k : Fin N_v, (v k ^ 2 / 2) *
          (ω k * Real.exp (betaStar 0 * v k + betaStar 1 * (v k ^ 2 / 2))) from
          Finset.sum_congr rfl fun k _ ↦ by ring]; exact h1
  let alphaStar : Fin 3 → ℝ := ![mieussensAlpha0 v ω (U 0) betaStar, betaStar 0, betaStar 1]
  have hconst : HasMomentConstraints v ω U alphaStar := by
    rw [mieussensDualGrad_eq_zero_iff_moments hω ⟨k₀, hω0⟩ hU0]; exact ⟨rfl, hgrad_zero⟩
  exact ⟨alphaStar, hconst, fun alpha' h' ↦
    unique_discreteMaxwellian_of_hasMomentConstraints hω h01 h02 h12 hω0 hω1 hω2 hU0 h' hconst⟩

end DiscreteMaxwellian

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section BGKWitnesses

/-- Non-vacuity witness for the standard Gaussian kinetic kernel and continuum Maxwellian
moments. -/
theorem witness_stdGaussianKernel_and_contMaxwellian :
    NumericalAnalysis.FiniteVolume.IsKineticKernel stdGaussianKernel ∧
      kineticMoments (contMaxwellian 2 (-1) 3) = macroState 2 (-1) 3 ∧
      (∫ v : ℝ, (v - (-1)) ^ 3 * contMaxwellian 2 (-1) 3 v) = 0 :=
  ⟨isKineticKernel_stdGaussianKernel, kineticMoments_contMaxwellian 2 (-1) (by norm_num),
   integral_centered_cubed_contMaxwellian 2 (-1) (by norm_num)⟩

/-- Non-vacuity witness for Mieussens' discrete Maxwellian existence, uniqueness, and dual Hessian
positive definiteness on a 3-point velocity grid. -/
theorem witness_mieussens_discreteMaxwellian :
    let v : Fin 3 → ℝ := ![-1, 0, 1]
    let ω : Fin 3 → ℝ := fun _ ↦ 1
    let U : Fin 3 → ℝ := ![3, 0, 1]
    HasMomentConstraints v ω U 0 ∧
      (∃! alpha : Fin 3 → ℝ, HasMomentConstraints v ω U alpha) ∧
      (mieussensDualHess v ω 0).PosDef := by
  intro v ω U
  have h0 : HasMomentConstraints v ω U 0 := fun a ↦ by
    fin_cases a
    · simp [v, ω, U, psi, discreteMaxwellian]
    · simp [v, ω, U, psi, discreteMaxwellian, Fin.sum_univ_three]
    · simp [v, ω, U, psi, discreteMaxwellian, Fin.sum_univ_three]; norm_num
  refine ⟨h0, existsUnique_discreteMaxwellian_of_realizable (v := v) (ω := ω) (fun _ ↦ zero_le_one)
    (k₀ := 0) (k₁ := 1) (k₂ := 2) (by norm_num [v]) (by norm_num [v]) (by norm_num [v])
    zero_lt_one zero_lt_one zero_lt_one (by norm_num [U]) ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one,
      by simp [v, ω, U], by simp [v, ω, U, Fin.sum_univ_three],
      by simp [v, ω, U, Fin.sum_univ_three]; norm_num⟩,
    mieussensDualHess_posDef (fun _ ↦ zero_le_one) (k₀ := 0) (k₁ := 1) (k₂ := 2)
      (by norm_num [v]) (by norm_num [v]) (by norm_num [v]) zero_lt_one zero_lt_one zero_lt_one 0⟩

end BGKWitnesses

end Papers.arxiv_2610_02564
