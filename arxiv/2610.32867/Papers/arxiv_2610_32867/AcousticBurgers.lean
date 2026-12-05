module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Cattafesta, Scott T. M. Dawson, Ankit
   Srivastava, "Correlation-induced suppression of Granger causality and Gaussian transfer
   entropy", arXiv:2610.32867 (v1), https://arxiv.org/abs/2610.32867. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32867.LinearOperatorCausality
public import Papers.arxiv_2610_32867.MultivariatePenalty
public import PaperLib.Analysis.PDE.ViscousBurgers
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Acoustic Burgers Propagation, Exact DMD Debiasing, and fMRI Normalization

Formalizes the finite-amplitude acoustic Burgers test, empirical DMD least-squares and
errors-in-variables noise debiasing (`dmd_eiv_attenuation_eq`), and HCP resting-state fMRI
normalization diagnostics from Cattafesta, Dawson, and Srivastava (`arXiv:2610.32867v1`), under
standard Lean axioms. Covers `main.tex` lines 218–245 and 584–797 (`\label{si:burgers_nonlinear}`,
`\label{si:hcp_methods}`–`\label{si:fmri_diagnostics}`, `\label{si:acoustic}`, and
`\label{si:acoustic_noise}`). Source discrepancies: None.
-/

public section
noncomputable section
open MeasureTheory Matrix Unitary
open scoped Topology MatrixOrder
namespace Papers.arxiv_2610_32867

section GaussianShockTime
/-- Gaussian perturbation `q₀(x) = A₀ exp(-((x - x₀)/w)²)` (`\label{si:burgers_nonlinear}`). -/
def gaussianPulse (A₀ w x₀ x : ℝ) : ℝ := A₀ * Real.exp (-((x - x₀) / w) ^ 2)
theorem gaussianPulse_def (A₀ w x₀ : ℝ) : gaussianPulse A₀ w x₀ =
    fun x ↦ A₀ * Real.exp (-((x - x₀) / w) ^ 2) := funext fun _ ↦ by rw [gaussianPulse.eq_1]
@[simp] theorem gaussianPulse_apply (A₀ w x₀ x : ℝ) : gaussianPulse A₀ w x₀ x =
    A₀ * Real.exp (-((x - x₀) / w) ^ 2) := by rw [gaussianPulse_def]

/-- Exact derivative `q₀'(x)` of `gaussianPulse`. -/
theorem hasDerivAt_gaussianPulse (A₀ w x₀ x : ℝ) :
    HasDerivAt (gaussianPulse A₀ w x₀)
      (-(2 * A₀ * (x - x₀) / w ^ 2) * Real.exp (-((x - x₀) / w) ^ 2)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (y - x₀) / w) (1 / w) x :=
    (((hasDerivAt_id x).sub_const x₀).div_const w).congr_deriv (by ring)
  have hsq : HasDerivAt (fun y ↦ -((y - x₀) / w) ^ 2) (-(2 * ((x - x₀) / w) * (1 / w))) x :=
    (hlin.pow 2).neg.congr_deriv (by simp)
  rw [gaussianPulse_def]; exact (hsq.exp.const_mul A₀).congr_deriv (by ring)

/-- Derivative formula `deriv (gaussianPulse A₀ w x₀) x`. -/
theorem deriv_gaussianPulse (A₀ w x₀ x : ℝ) : deriv (gaussianPulse A₀ w x₀) x =
    -(2 * A₀ * (x - x₀) / w ^ 2) * Real.exp (-((x - x₀) / w) ^ 2) :=
  (hasDerivAt_gaussianPulse A₀ w x₀ x).deriv

/-- Uniform base flow `U₀` does not alter `deriv (gaussianPulse A₀ w x₀)`. -/
theorem deriv_const_add_gaussianPulse (U₀ A₀ w x₀ x : ℝ) :
    deriv (fun y ↦ U₀ + gaussianPulse A₀ w x₀ y) x = deriv (gaussianPulse A₀ w x₀) x := by
  rw [deriv_const_add]

private lemma mul_exp_neg_sq_le (y : ℝ) :
    y * Real.exp (-(y ^ 2)) ≤ (1 / Real.sqrt 2) * Real.exp (-(1 / 2 : ℝ)) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : y ≤ (y ^ 2 + 1 / 2) / Real.sqrt 2 := (le_div_iff₀ hs).mpr (by
    nlinarith [sq_nonneg (Real.sqrt 2 * y - 1), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  have hq : y ≤ (1 / Real.sqrt 2) * Real.exp (y ^ 2 - 1 / 2) := h1.trans (by
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (y ^ 2 - 1 / 2)])
      (by positivity))
  calc y * Real.exp (-(y ^ 2))
      ≤ (1 / Real.sqrt 2) * Real.exp (y ^ 2 - 1 / 2) * Real.exp (-(y ^ 2)) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- At `x = x₀ + w / √2` (`w ≠ 0`), `gaussianPulse` attains `-(√2 A₀ / w) exp(-1/2)`. -/
theorem deriv_gaussianPulse_at_min (A₀ : ℝ) {w : ℝ} (hw : w ≠ 0) (x₀ : ℝ) :
    deriv (gaussianPulse A₀ w x₀) (x₀ + w / Real.sqrt 2) =
      -(Real.sqrt 2 * A₀ / w) * Real.exp (-(1 / 2 : ℝ)) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [deriv_gaussianPulse, show ((x₀ + w / Real.sqrt 2 - x₀) / w) ^ 2 = 1 / 2 by
    rw [add_sub_cancel_left, div_div, mul_comm, ← div_div, div_self hw, one_div, inv_pow,
      Real.sq_sqrt (by norm_num)]; norm_num]
  congr 1; field_simp [hw, hs.ne']; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Global minimum-slope bound (`\label{si:burgers_nonlinear}`): for `0 < A₀`, `0 < w`,
`deriv (gaussianPulse A₀ w x₀) (x₀ + w / √2) = -(√2 A₀ / w) exp(-1/2) ≤ q₀'(x)` everywhere. -/
theorem deriv_gaussianPulse_ge_min {A₀ w : ℝ} (hA : 0 < A₀) (hw : 0 < w) (x₀ x : ℝ) :
    -(Real.sqrt 2 * A₀ / w) * Real.exp (-(1 / 2 : ℝ)) ≤ deriv (gaussianPulse A₀ w x₀) x ∧
      deriv (gaussianPulse A₀ w x₀) (x₀ + w / Real.sqrt 2) ≤ deriv (gaussianPulse A₀ w x₀) x := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hbound : -(Real.sqrt 2 * A₀ / w) * Real.exp (-(1 / 2 : ℝ)) ≤
      deriv (gaussianPulse A₀ w x₀) x := by
    rw [show deriv (gaussianPulse A₀ w x₀) x = -(2 * A₀ / w *
        (((x - x₀) / w) * Real.exp (-(((x - x₀) / w) ^ 2)))) by rw [deriv_gaussianPulse]; ring,
      show -(Real.sqrt 2 * A₀ / w) * Real.exp (-(1 / 2 : ℝ)) = -(2 * A₀ / w *
        ((1 / Real.sqrt 2) * Real.exp (-(1 / 2 : ℝ)))) by
        field_simp [hw.ne', hs.ne']; rw [Real.sq_sqrt (by norm_num)]]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (mul_exp_neg_sq_le _) (by positivity))
  exact ⟨hbound, (deriv_gaussianPulse_at_min A₀ hw.ne' x₀).symm ▸ hbound⟩

/-- Inviscid shock-formation time `t_sh = -1 / min_x q₀'(x) = w exp(1/2) / (√2 A₀)` and
`β`-scaled acoustic shock time (`\label{si:burgers_nonlinear}`, `\label{si:eq:tsh}`). -/
theorem gaussianPulse_shockTime_eq {A₀ w : ℝ} (hA : 0 < A₀) (hw : 0 < w) (x₀ : ℝ) :
    -1 / deriv (gaussianPulse A₀ w x₀) (x₀ + w / Real.sqrt 2) =
      w * Real.exp (1 / 2) / (Real.sqrt 2 * A₀) ∧
    ∀ {β : ℝ}, β ≠ 0 → 1 / (β * (-deriv (gaussianPulse A₀ w x₀) (x₀ + w / Real.sqrt 2))) =
      w * Real.exp (1 / 2) / (β * Real.sqrt 2 * A₀) := by
  have hs := (Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt 2).ne'
  rw [deriv_gaussianPulse_at_min A₀ hw.ne' x₀, Real.exp_neg]
  exact ⟨by field_simp [hw.ne', hA.ne', hs], fun hβ ↦ by field_simp [hw.ne', hA.ne', hs, hβ]⟩
end GaussianShockTime

section AcousticBurgersColeHopf
/-- Acoustic Burgers residual `∂_t u + β u ∂_ξ u - δ ∂_{ξξ} u` (`\label{si:eq:burgers_acoustic}`).
-/
def acousticBurgersResidual (β δ : ℝ) (u : ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun s ↦ u ξ s) t + β * u ξ t * deriv (fun y ↦ u y t) ξ -
    δ * deriv (deriv (fun y ↦ u y t)) ξ
theorem acousticBurgersResidual_def (β δ : ℝ) (u : ℝ → ℝ → ℝ) :
    acousticBurgersResidual β δ u = fun ξ t ↦ deriv (fun s ↦ u ξ s) t +
      β * u ξ t * deriv (fun y ↦ u y t) ξ - δ * deriv (deriv (fun y ↦ u y t)) ξ :=
  funext₂ fun _ _ ↦ by rw [acousticBurgersResidual.eq_1]
@[simp] theorem acousticBurgersResidual_apply (β δ : ℝ) (u : ℝ → ℝ → ℝ) (ξ t : ℝ) :
    acousticBurgersResidual β δ u ξ t = deriv (fun s ↦ u ξ s) t +
      β * u ξ t * deriv (fun y ↦ u y t) ξ - δ * deriv (deriv (fun y ↦ u y t)) ξ := by
  rw [acousticBurgersResidual_def]

/-- Linearized diffusion residual `∂_t u - δ ∂_{ξξ} u` (`\label{si:acoustic_linref}`). -/
def acousticLinearDiffResidual (δ : ℝ) (u : ℝ → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  deriv (fun s ↦ u ξ s) t - δ * deriv (deriv (fun y ↦ u y t)) ξ
theorem acousticLinearDiffResidual_def (δ : ℝ) (u : ℝ → ℝ → ℝ) : acousticLinearDiffResidual δ u =
    fun ξ t ↦ deriv (fun s ↦ u ξ s) t - δ * deriv (deriv (fun y ↦ u y t)) ξ :=
  funext₂ fun _ _ ↦ by rw [acousticLinearDiffResidual.eq_1]
@[simp] theorem acousticLinearDiffResidual_apply (δ : ℝ) (u : ℝ → ℝ → ℝ) (ξ t : ℝ) :
    acousticLinearDiffResidual δ u ξ t =
      deriv (fun s ↦ u ξ s) t - δ * deriv (deriv (fun y ↦ u y t)) ξ := by
  rw [acousticLinearDiffResidual_def]

/-- Linearization split `acousticBurgersResidual = acousticLinearDiffResidual + β u ∂_ξ u`. -/
theorem acousticBurgersResidual_eq_linearDiff_add (β δ : ℝ) (u : ℝ → ℝ → ℝ) (ξ t : ℝ) :
    acousticBurgersResidual β δ u ξ t =
      acousticLinearDiffResidual δ u ξ t + β * u ξ t * deriv (fun y ↦ u y t) ξ := by
  rw [acousticBurgersResidual_apply, acousticLinearDiffResidual_apply]; ring

/-- Exact `β`-scaling bridge (`\label{si:eq:colehopf}`): `viscousBurgersResidual δ (β u) =
β * acousticBurgersResidual β δ u`. -/
theorem viscousBurgersResidual_smul_eq_mul_acousticBurgersResidual
    (β δ : ℝ) (u : ℝ → ℝ → ℝ) (ξ t : ℝ) :
    TauCeti.PDE.viscousBurgersResidual δ (fun y s ↦ β * u y s) ξ t =
      β * acousticBurgersResidual β δ u ξ t := by
  rw [TauCeti.PDE.viscousBurgersResidual_apply, acousticBurgersResidual_apply]
  have hdx : (fun y ↦ deriv (fun z ↦ β * u z t) y) = fun y ↦ β * deriv (fun z ↦ u z t) y :=
    funext fun _ ↦ deriv_const_mul_field β
  rw [deriv_const_mul_field, deriv_const_mul_field,
    show (deriv fun y ↦ deriv (fun z ↦ β * u z t) y) ξ = β * deriv (deriv (fun y ↦ u y t)) ξ by
      rw [hdx, deriv_const_mul_field]]; ring

/-- Scaling reduction from `TauCeti.PDE.viscousBurgersResidual δ (β u) = 0` (`β ≠ 0`). -/
theorem acousticBurgersResidual_eq_zero_of_viscousBurgersResidual {β : ℝ} (hβ : β ≠ 0) (δ : ℝ)
    (u : ℝ → ℝ → ℝ) (ξ t : ℝ)
    (hv : TauCeti.PDE.viscousBurgersResidual δ (fun y s ↦ β * u y s) ξ t = 0) :
    acousticBurgersResidual β δ u ξ t = 0 :=
  (mul_eq_zero.mp (viscousBurgersResidual_smul_eq_mul_acousticBurgersResidual
    β δ u ξ t ▸ hv)).resolve_left hβ

/-- Cole–Hopf solution of the `β`-scaled acoustic Burgers PDE (`\label{si:eq:colehopf}`). -/
theorem acousticBurgersResidual_coleHopfTransform_eq_zero {β δ : ℝ} (hβ : β ≠ 0) (hδ : 0 < δ)
    {θ : ℝ → ℝ → ℝ} {Ω I : Set ℝ} (hΩ : IsOpen Ω) (hθ_ne : ∀ x ∈ Ω, ∀ t ∈ I, θ x t ≠ 0)
    (hθ_x : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun z ↦ θ z t) x)
    (hθ_xx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (deriv (fun z ↦ θ z t)) x)
    (hθ_xxx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (deriv (deriv (fun z ↦ θ z t))) x)
    (hθ_t : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ θ x s) t)
    (hθ_xt : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ deriv (fun y ↦ θ y s) x) t)
    (hheat : ∀ x ∈ Ω, ∀ t ∈ I, acousticLinearDiffResidual δ θ x t = 0)
    (hcomm : ∀ x ∈ Ω, ∀ t ∈ I,
      deriv (fun s ↦ deriv (fun y ↦ θ y s) x) t = deriv (fun y ↦ deriv (fun s ↦ θ y s) t) x) :
    ∀ x ∈ Ω, ∀ t ∈ I, acousticBurgersResidual β δ
      (fun y s ↦ β⁻¹ * TauCeti.PDE.coleHopfTransform δ θ y s) x t = 0 := by
  intro x hx t ht
  have hcl := TauCeti.PDE.isClassicalViscousBurgersOn_coleHopfTransform hδ hΩ hθ_ne hθ_x hθ_xx
    hθ_xxx hθ_t hθ_xt (fun x hx t ht ↦ sub_eq_zero.mp (acousticLinearDiffResidual_apply δ θ x t ▸
      hheat x hx t ht)) hcomm
  refine acousticBurgersResidual_eq_zero_of_viscousBurgersResidual hβ δ _ x t ?_
  rw [show (fun y s ↦ β * (β⁻¹ * TauCeti.PDE.coleHopfTransform δ θ y s)) =
    TauCeti.PDE.coleHopfTransform δ θ from funext₂ fun _ _ ↦ mul_inv_cancel_left₀ hβ _]
  exact (hcl.2 x hx t ht).2.2.2

/-- Non-vacuous smooth nontrivial solution of `acousticBurgersResidual β δ u = 0` via Wood's
exact Cole–Hopf solution (`β ≠ 0`, `δ > 0`). -/
theorem exists_nontrivial_acousticBurgers_solution {β δ : ℝ} (hβ : β ≠ 0) (hδ : 0 < δ) :
    ∃ u : ℝ → ℝ → ℝ, (∀ ξ : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), acousticBurgersResidual β δ u ξ t = 0) ∧
      u (1 / 2) 0 ≠ 0 := by
  let u : ℝ → ℝ → ℝ := fun y s ↦ β⁻¹ * TauCeti.PDE.woodBurgersSol 2 δ y s
  refine ⟨u, fun ξ t ht ↦ acousticBurgersResidual_eq_zero_of_viscousBurgersResidual hβ δ u ξ t ?_,
    mul_ne_zero (inv_ne_zero hβ) (TauCeti.PDE.woodBurgersSol_half_zero_ne_zero (by norm_num) hδ)⟩
  rw [show (fun y s ↦ β * u y s) = TauCeti.PDE.woodBurgersSol 2 δ from
    funext₂ fun _ _ ↦ mul_inv_cancel_left₀ hβ _]
  exact ((TauCeti.PDE.isClassicalViscousBurgersOn_woodBurgersSol (α := 2) (ν := δ)
    (by norm_num) hδ (Set.Subset.refl _)).2 ξ (Set.mem_univ ξ) t ht).2.2.2

/-- Windowed single-cycle source `u₀(ξ) = a sin(2π(ξ - ξ₀)/w) exp(-((ξ - ξ₀)/w)²)`. -/
def singleCycleSource (a w ξ₀ ξ : ℝ) : ℝ :=
  a * Real.sin (2 * Real.pi * (ξ - ξ₀) / w) * Real.exp (-((ξ - ξ₀) / w) ^ 2)
theorem singleCycleSource_def (a w ξ₀ : ℝ) : singleCycleSource a w ξ₀ = fun ξ ↦
    a * Real.sin (2 * Real.pi * (ξ - ξ₀) / w) * Real.exp (-((ξ - ξ₀) / w) ^ 2) :=
  funext fun _ ↦ by rw [singleCycleSource.eq_1]
@[simp] theorem singleCycleSource_apply (a w ξ₀ ξ : ℝ) : singleCycleSource a w ξ₀ ξ =
    a * Real.sin (2 * Real.pi * (ξ - ξ₀) / w) * Real.exp (-((ξ - ξ₀) / w) ^ 2) := by
  rw [singleCycleSource_def]

/-- Odd symmetry of `singleCycleSource` about `ξ₀` (`\label{si:acoustic_colehopf}`). -/
theorem singleCycleSource_odd (a w ξ₀ s : ℝ) :
    singleCycleSource a w ξ₀ (ξ₀ - s) = -singleCycleSource a w ξ₀ (ξ₀ + s) := by
  simp only [singleCycleSource_apply, sub_sub_cancel_left, add_sub_cancel_left, mul_neg,
    neg_div, Real.sin_neg, neg_sq]; ring

/-- Continuity of `singleCycleSource a w ξ₀` on `ℝ`. -/
theorem continuous_singleCycleSource (a w ξ₀ : ℝ) : Continuous (singleCycleSource a w ξ₀) := by
  rw [singleCycleSource_def]; fun_prop

/-- Vanishing symmetric integral `∫_{ξ₀-L}^{ξ₀+L} u₀ = 0` (`\label{si:acoustic_colehopf}`). -/
theorem singleCycleSource_intervalIntegral_eq_zero (a w ξ₀ L : ℝ) :
    ∫ ξ in (ξ₀ - L)..(ξ₀ + L), singleCycleSource a w ξ₀ ξ = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (a := -L) (b := L)
    (fun s ↦ singleCycleSource a w ξ₀ (s + ξ₀))
  simp only [neg_neg, show (fun s ↦ singleCycleSource a w ξ₀ (-s + ξ₀)) =
    fun s ↦ -singleCycleSource a w ξ₀ (s + ξ₀) from funext fun s ↦ by
      simpa [sub_eq_add_neg, add_comm] using singleCycleSource_odd a w ξ₀ s,
    intervalIntegral.integral_neg] at hcomp
  rw [show ∫ ξ in (ξ₀ - L)..(ξ₀ + L), singleCycleSource a w ξ₀ ξ =
    ∫ s in (-L)..L, singleCycleSource a w ξ₀ (s + ξ₀) from by simpa [sub_eq_add_neg, add_comm]
      using (intervalIntegral.integral_comp_add_right (singleCycleSource a w ξ₀) ξ₀).symm]
  linarith

/-- Equal endpoint potential `θ(ξ₀ + L, 0) = θ(ξ₀ - L, 0)` (`\label{si:acoustic_colehopf}`). -/
theorem singleCycleSource_coleHopf_potential_endpoint_eq (β δ a w ξ₀ L : ℝ) :
    Real.exp (-(β / (2 * δ)) * ∫ ξ in (0 : ℝ)..(ξ₀ + L), singleCycleSource a w ξ₀ ξ) =
      Real.exp (-(β / (2 * δ)) * ∫ ξ in (0 : ℝ)..(ξ₀ - L), singleCycleSource a w ξ₀ ξ) := by
  have hc := continuous_singleCycleSource a w ξ₀
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (ξ₀ - L)) (hc.intervalIntegrable (ξ₀ - L) (ξ₀ + L))
  rw [singleCycleSource_intervalIntegral_eq_zero, add_zero] at hadd; rw [hadd]
end AcousticBurgersColeHopf

section NonlinearityAndShockScale
/-- Normalized nonlinearity residual `‖A_clean - A_L‖_F / ‖A_L‖_F` (`\label{si:eq:R}`). -/
def nonlinearityResidual {n : Type*} [Fintype n] (A_clean A_L : Matrix n n ℝ) : ℝ :=
  open scoped Matrix.Norms.Frobenius in ‖A_clean - A_L‖ / ‖A_L‖
theorem nonlinearityResidual_def {n : Type*} [Fintype n] (A_clean A_L : Matrix n n ℝ) :
    nonlinearityResidual A_clean A_L =
      (open scoped Matrix.Norms.Frobenius in ‖A_clean - A_L‖ / ‖A_L‖) := by
  rw [nonlinearityResidual.eq_1]

open scoped Matrix.Norms.Frobenius in
/-- Nonnegativity and vanishing characterization of `nonlinearityResidual`. -/
theorem nonlinearityResidual_nonneg_and_eq_zero_iff {n : Type*} [Fintype n]
    (A_clean A_L : Matrix n n ℝ) : 0 ≤ nonlinearityResidual A_clean A_L ∧
      (A_L ≠ 0 → (nonlinearityResidual A_clean A_L = 0 ↔ A_clean = A_L)) := by
  rw [nonlinearityResidual_def]
  exact ⟨div_nonneg (norm_nonneg _) (norm_nonneg _), fun hL ↦ by
    rw [div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero, or_iff_left hL]⟩

/-- Taylor-shock thickness `ℓ_TS = 4 δ / (β Δu₀)` (`\label{si:acoustic_penalty_origin}`). -/
def taylorShockThickness (δ β Δu₀ : ℝ) : ℝ := 4 * δ / (β * Δu₀)
theorem taylorShockThickness_def (δ β Δu₀ : ℝ) :
    taylorShockThickness δ β Δu₀ = 4 * δ / (β * Δu₀) := by rw [taylorShockThickness.eq_1]

/-- Nonnegativity and anti-monotonicity of `taylorShockThickness` in `Δu₀`. -/
theorem taylorShockThickness_anti {δ β Δu₀₁ Δu₀₂ : ℝ} (hδ : 0 ≤ δ) (hβ : 0 < β)
    (h1 : 0 < Δu₀₁) (h12 : Δu₀₁ ≤ Δu₀₂) : 0 ≤ taylorShockThickness δ β Δu₀₂ ∧
      taylorShockThickness δ β Δu₀₂ ≤ taylorShockThickness δ β Δu₀₁ := by
  have h2 : 0 < Δu₀₂ := h1.trans_le h12
  rw [taylorShockThickness_def, taylorShockThickness_def]
  exact ⟨by positivity, div_le_div_of_nonneg_left (by positivity) (mul_pos hβ h1)
    (mul_le_mul_of_nonneg_left h12 hβ.le)⟩
end NonlinearityAndShockScale

section ExactDMDAndLyapunov
/-- Exact DMD one-step propagator `A_DMD = X₁ X₀ᵀ (X₀ X₀ᵀ)⁻¹` (`\label{si:eq:dmd}`). -/
def dmdOperator {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (X₀ X₁ : Matrix n m ℝ) : Matrix n n ℝ := X₁ * X₀ᵀ * (X₀ * X₀ᵀ)⁻¹
theorem dmdOperator_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (X₀ X₁ : Matrix n m ℝ) : dmdOperator X₀ X₁ = X₁ * X₀ᵀ * (X₀ * X₀ᵀ)⁻¹ := by
  rw [dmdOperator.eq_1]

/-- Exact DMD residual matrix `E = X₁ - A_DMD X₀` (`\label{si:eq:dmd}`). -/
def dmdResidual {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (X₀ X₁ : Matrix n m ℝ) : Matrix n m ℝ := X₁ - dmdOperator X₀ X₁ * X₀
theorem dmdResidual_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (X₀ X₁ : Matrix n m ℝ) : dmdResidual X₀ X₁ = X₁ - dmdOperator X₀ X₁ * X₀ := by
  rw [dmdResidual.eq_1]
@[simp] theorem dmdResidual_apply {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (X₀ X₁ : Matrix n m ℝ) (i : n) (k : m) : dmdResidual X₀ X₁ i k =
      X₁ i k - (dmdOperator X₀ X₁ * X₀) i k := by rw [dmdResidual_def, Matrix.sub_apply]

/-- Scaled empirical sample covariance `c • (M * Mᵀ)`. -/
def sampleCov {n m : Type*} [Fintype m] (c : ℝ) (M : Matrix n m ℝ) : Matrix n n ℝ := c • (M * Mᵀ)
theorem sampleCov_def {n m : Type*} [Fintype m] (c : ℝ) (M : Matrix n m ℝ) :
    sampleCov c M = c • (M * Mᵀ) := by rw [sampleCov.eq_1]
@[simp] theorem sampleCov_apply {n m : Type*} [Fintype m] (c : ℝ) (M : Matrix n m ℝ) (i j : n) :
    sampleCov c M i j = c * (M * Mᵀ) i j := by rw [sampleCov_def, Matrix.smul_apply, smul_eq_mul]

/-- Symmetry and positive semidefiniteness of `sampleCov`. -/
theorem isSymm_and_posSemidef_sampleCov {n m : Type*} [Finite n] [Fintype m]
    {c : ℝ} (hc : 0 ≤ c) (M : Matrix n m ℝ) :
    (sampleCov c M).IsSymm ∧ (sampleCov c M).PosSemidef := by
  have hpsd : (M * Mᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose M
  exact ⟨sampleCov_def c M ▸ hpsd.isHermitian.isSymm.smul c, sampleCov_def c M ▸ hpsd.smul hc⟩

/-- Exact DMD normal equations `A_DMD (X₀ X₀ᵀ) = X₁ X₀ᵀ` when `(X₀ X₀ᵀ).PosDef`. -/
theorem dmdOperator_mul_gram {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {X₀ : Matrix n m ℝ} (hG : (X₀ * X₀ᵀ).PosDef) (X₁ : Matrix n m ℝ) :
    dmdOperator X₀ X₁ * (X₀ * X₀ᵀ) = X₁ * X₀ᵀ := by
  rw [dmdOperator_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hG.det_pos.ne'.isUnit, Matrix.mul_one]

/-- Residual orthogonality (`\label{si:eq:dmd}`): `(X₁ - A_DMD X₀) X₀ᵀ = 0`. -/
theorem dmdResidual_mul_transpose {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {X₀ : Matrix n m ℝ} (hG : (X₀ * X₀ᵀ).PosDef) (X₁ : Matrix n m ℝ) :
    dmdResidual X₀ X₁ * X₀ᵀ = 0 := by
  rw [dmdResidual_def, Matrix.sub_mul, Matrix.mul_assoc, dmdOperator_mul_gram hG X₁, sub_self]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_sq_eq_trace_mul_transpose {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) : ‖M‖ ^ 2 = (M * Mᵀ).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Matrix.trace, Matrix.mul_apply, sq]

open scoped Matrix.Norms.Frobenius in
/-- Pythagorean Frobenius decomposition and global optimality (`\label{si:eq:dmd}`). -/
theorem dmdOperator_frobenius_min {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {X₀ : Matrix n m ℝ} (hG : (X₀ * X₀ᵀ).PosDef) (X₁ : Matrix n m ℝ) (A : Matrix n n ℝ) :
    ‖X₁ - A * X₀‖ ^ 2 = ‖dmdResidual X₀ X₁‖ ^ 2 + ‖(dmdOperator X₀ X₁ - A) * X₀‖ ^ 2 ∧
      ‖dmdResidual X₀ X₁‖ ≤ ‖X₁ - A * X₀‖ ∧
      (‖X₁ - A * X₀‖ = ‖dmdResidual X₀ X₁‖ ↔ A = dmdOperator X₀ X₁) := by
  let E := dmdResidual X₀ X₁; let D := (dmdOperator X₀ X₁ - A) * X₀
  have hc1 : E * Dᵀ = 0 := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, dmdResidual_mul_transpose hG X₁,
      Matrix.zero_mul]
  have hc2 : D * Eᵀ = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hc1
  have hpyth : ‖X₁ - A * X₀‖ ^ 2 = ‖E‖ ^ 2 + ‖D‖ ^ 2 := by
    rw [show X₁ - A * X₀ = E + D by simp only [E, D, dmdResidual_def, Matrix.sub_mul]; abel,
      frobenius_sq_eq_trace_mul_transpose, frobenius_sq_eq_trace_mul_transpose,
      frobenius_sq_eq_trace_mul_transpose, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, hc1, hc2, add_zero, zero_add, Matrix.trace_add]
  refine ⟨hpyth, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (hpyth ▸ le_add_of_nonneg_right (sq_nonneg _)), ⟨fun heq ↦ ?_, fun hA ↦ by
      rw [hA, dmdResidual_def]⟩⟩
  have hmat : D = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [congrArg (· ^ 2) heq]))
  have hinv := congrArg (· * (X₀ * X₀ᵀ)⁻¹) (show (dmdOperator X₀ X₁ - A) * (X₀ * X₀ᵀ) = 0 by
    rw [← Matrix.mul_assoc]; change D * X₀ᵀ = 0; rw [hmat, Matrix.zero_mul])
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG.det_pos.ne'.isUnit, Matrix.mul_one,
    Matrix.zero_mul] at hinv
  exact (sub_eq_zero.mp hinv).symm

/-- Row-wise `Matrix.IsLeastSquaresSol` characterization (`\label{si:eq:dmd}`). -/
theorem dmdOperator_isLeastSquaresSol {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {X₀ : Matrix n m ℝ} (hG : (X₀ * X₀ᵀ).PosDef) (X₁ : Matrix n m ℝ) (i : n) :
    X₀ᵀ.IsLeastSquaresSol (WithLp.toLp 2 (X₁ i)) (WithLp.toLp 2 (dmdOperator X₀ X₁ i)) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]; ext k
  have hnorm := congrFun (congrFun (dmdOperator_mul_gram hG X₁) i) k
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose, Matrix.mul_apply, Matrix.transpose_apply] at hnorm ⊢
  exact (Finset.sum_congr rfl fun x _ ↦ by
    rw [mul_comm]; exact congrArg (dmdOperator X₀ X₁ i x * ·) (Finset.sum_congr rfl fun j _ ↦
      mul_comm _ _)).trans (hnorm.trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))

/-- **Exact empirical discrete Lyapunov identity** (`\label{si:acoustic_sweep}`). -/
theorem dmd_lyapunov_identity {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (c : ℝ) {X₀ : Matrix n m ℝ} (hG : (X₀ * X₀ᵀ).PosDef) (X₁ : Matrix n m ℝ) :
    sampleCov c X₁ = dmdOperator X₀ X₁ * sampleCov c X₀ * (dmdOperator X₀ X₁)ᵀ +
        sampleCov c (dmdResidual X₀ X₁) := by
  let A := dmdOperator X₀ X₁; let E := dmdResidual X₀ X₁
  have hE1 : E * X₀ᵀ = 0 := dmdResidual_mul_transpose hG X₁
  have hE2 : X₀ * Eᵀ = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hE1
  have hprod : X₁ * X₁ᵀ = A * (X₀ * X₀ᵀ) * Aᵀ + E * Eᵀ := by
    rw [show X₁ = A * X₀ + E by simp only [A, E, dmdResidual_def]; abel, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E X₀ᵀ Aᵀ, hE1, hE2, Matrix.mul_zero, Matrix.zero_mul]; abel
  rw [sampleCov_def, sampleCov_def, sampleCov_def, hprod, smul_add, Matrix.mul_smul,
    Matrix.smul_mul]

/-- Lyapunov difference `Σ_lag - A_DMD Σ_lag A_DMDᵀ - Σ_ε = Σ_lag - Σ_led`. -/
theorem dmd_lyapunov_residual_eq_cov_diff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (c : ℝ) {X₀ : Matrix n m ℝ} (hG : (X₀ * X₀ᵀ).PosDef) (X₁ : Matrix n m ℝ) :
    sampleCov c X₀ - dmdOperator X₀ X₁ * sampleCov c X₀ * (dmdOperator X₀ X₁)ᵀ -
        sampleCov c (dmdResidual X₀ X₁) = sampleCov c X₀ - sampleCov c X₁ := by
  rw [dmd_lyapunov_identity c hG X₁]; abel

/-- **Unconditional algebraic 3-partition penalty identity** (`\label{si:acoustic_quantifiers}`,
`\label{si:acoustic_sweep}`): holds without stationarity or Gaussianity. -/
theorem dmd_groupGranger_eq_groupLoca_mul_one_sub_penalty {s r o : Type*}
    [Fintype s] [Fintype r] [Fintype o] [DecidableEq r] [DecidableEq o]
    (A_rs : Matrix r s ℝ) (S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ)
    (covEpsR : Matrix r r ℝ) (htr : 0 < (A_rs * S.submatrix Sum.inl Sum.inl * A_rsᵀ).trace) :
    groupGranger A_rs (condSourceCov S) covEpsR =
      groupLoca A_rs (S.submatrix Sum.inl Sum.inl) covEpsR *
        (1 - groupPenalty A_rs (S.submatrix Sum.inl Sum.inl) (condSourceCov S)) :=
  groupGranger_eq_groupLoca_mul_one_sub_penalty A_rs (S.submatrix Sum.inl Sum.inl)
    (condSourceCov S) covEpsR htr

/-- Empirical 3-partition ordering and bounds (`\label{si:acoustic_sweep}`). -/
theorem dmd_empirical_threePartition_bounds {n m s r o : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype s] [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o]
    {c : ℝ} (hc : 0 ≤ c) (X₀ X₁ : Matrix n m ℝ) (e : (s ⊕ (r ⊕ o)) ≃ n)
    (hZ : (((sampleCov c X₀).submatrix e e).submatrix Sum.inr Sum.inr).PosDef) :
    let A_rs := ((dmdOperator X₀ X₁).submatrix e e).submatrix (Sum.inr ∘ Sum.inl) Sum.inl
    let S := (sampleCov c X₀).submatrix e e
    let covEpsR := ((sampleCov c (dmdResidual X₀ X₁)).submatrix e e).submatrix
      (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
    0 ≤ groupGranger A_rs (condSourceCov S) covEpsR ∧
      groupGranger A_rs (condSourceCov S) covEpsR ≤
        groupLoca A_rs (S.submatrix Sum.inl Sum.inl) covEpsR ∧
      0 ≤ groupPenalty A_rs (S.submatrix Sum.inl Sum.inl) (condSourceCov S) ∧
      groupPenalty A_rs (S.submatrix Sum.inl Sum.inl) (condSourceCov S) ≤ 1 := by
  intro A_rs S covEpsR
  have hS_psd : S.PosSemidef := (isSymm_and_posSemidef_sampleCov hc X₀).2.submatrix e
  have htr_eps : 0 ≤ covEpsR.trace := Finset.sum_nonneg fun _ _ ↦
    (((isSymm_and_posSemidef_sampleCov hc (dmdResidual X₀ X₁)).2.submatrix e).submatrix
      _).diag_nonneg
  have hle : condSourceCov S ≤ S.submatrix Sum.inl Sum.inl := by
    rw [Matrix.le_iff, condSourceCov_def, Matrix.schurComplement_eq_sub_transpose, sub_sub_cancel]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hZ.inv.posSemidef.mul_mul_conjTranspose_same (S.submatrix Sum.inl Sum.inr)
  exact ⟨groupGranger_nonneg A_rs (posSemidef_condSourceCov hS_psd hZ) htr_eps,
    groupGranger_le_groupLoca A_rs hZ htr_eps, groupPenalty_nonneg A_rs hle (hS_psd.submatrix _),
    groupPenalty_le_one A_rs (posSemidef_condSourceCov hS_psd hZ) (hS_psd.submatrix _)⟩

/-- Scalar-probe acoustic quantifiers (`\label{si:eq:acoustic_quantifiers}`). -/
theorem acoustic_scalarProbe_formulas {o : Type*} [Fintype o] [DecidableEq o]
    (A_rs : Matrix (Fin 1) (Fin 1) ℝ) (S : Matrix (Fin 1 ⊕ (Fin 1 ⊕ o)) (Fin 1 ⊕ (Fin 1 ⊕ o)) ℝ)
    (covEpsR : Matrix (Fin 1) (Fin 1) ℝ)
    (hA : A_rs 0 0 ≠ 0) (hS0 : S (Sum.inl 0) (Sum.inl 0) ≠ 0) :
    groupLoca A_rs (S.submatrix Sum.inl Sum.inl) covEpsR =
        A_rs 0 0 ^ 2 * S (Sum.inl 0) (Sum.inl 0) / covEpsR 0 0 ∧
      groupGranger A_rs (condSourceCov S) covEpsR =
        A_rs 0 0 ^ 2 * condSourceCov S 0 0 / covEpsR 0 0 ∧
      groupPenalty A_rs (S.submatrix Sum.inl Sum.inl) (condSourceCov S) =
        1 - condSourceCov S 0 0 / S (Sum.inl 0) (Sum.inl 0) := by
  refine ⟨by rw [groupLoca_finOne_eq_scalarLoca, scalarLoca_def]; rfl, ?_,
    groupPenalty_finOne_source_eq_multipleR2 hA hS0⟩
  rw [groupGranger_def]; simp [Matrix.trace, Matrix.mul_apply]; ring
end ExactDMDAndLyapunov

section NoiseDebiasingAndAttenuation
/-- Noise-subtracted covariance `G_y - σ_n² I` (`\label{si:acoustic_debiasing}`). -/
def debiasedDmdCov {n : Type*} [DecidableEq n] (G_y : Matrix n n ℝ) (σ_n_sq : ℝ) : Matrix n n ℝ :=
  G_y - σ_n_sq • (1 : Matrix n n ℝ)
theorem debiasedDmdCov_def {n : Type*} [DecidableEq n] (G_y : Matrix n n ℝ) (σ_n_sq : ℝ) :
    debiasedDmdCov G_y σ_n_sq = G_y - σ_n_sq • (1 : Matrix n n ℝ) := by rw [debiasedDmdCov.eq_1]
@[simp] theorem debiasedDmdCov_apply {n : Type*} [DecidableEq n] (G_y : Matrix n n ℝ)
    (σ_n_sq : ℝ) (i j : n) : debiasedDmdCov G_y σ_n_sq i j =
      G_y i j - (if i = j then σ_n_sq else 0) := by simp [debiasedDmdCov_def, Matrix.one_apply]

/-- Debiased DMD propagator `C_y (G_y - σ_n² I)⁻¹` (`\label{si:acoustic_debiasing}`). -/
def debiasedDmdOperator {n : Type*} [Fintype n] [DecidableEq n]
    (C_y G_y : Matrix n n ℝ) (σ_n_sq : ℝ) : Matrix n n ℝ := C_y * (debiasedDmdCov G_y σ_n_sq)⁻¹
theorem debiasedDmdOperator_def {n : Type*} [Fintype n] [DecidableEq n]
    (C_y G_y : Matrix n n ℝ) (σ_n_sq : ℝ) : debiasedDmdOperator C_y G_y σ_n_sq =
      C_y * (debiasedDmdCov G_y σ_n_sq)⁻¹ := by rw [debiasedDmdOperator.eq_1]

/-- Noise-subtracted residual `Σ_ε - σ_n² (I + A_deb A_debᵀ)` (`\label{si:acoustic_debiasing}`).
-/
def debiasedDmdNoiseCov {n : Type*} [Fintype n] [DecidableEq n]
    (covEps_noisy A_deb : Matrix n n ℝ) (σ_n_sq : ℝ) : Matrix n n ℝ :=
  covEps_noisy - σ_n_sq • (1 + A_deb * A_debᵀ)
theorem debiasedDmdNoiseCov_def {n : Type*} [Fintype n] [DecidableEq n]
    (covEps_noisy A_deb : Matrix n n ℝ) (σ_n_sq : ℝ) : debiasedDmdNoiseCov covEps_noisy A_deb
    σ_n_sq = covEps_noisy - σ_n_sq • (1 + A_deb * A_debᵀ) := by rw [debiasedDmdNoiseCov.eq_1]
@[simp] theorem debiasedDmdNoiseCov_apply {n : Type*} [Fintype n] [DecidableEq n]
    (covEps_noisy A_deb : Matrix n n ℝ) (σ_n_sq : ℝ) (i j : n) :
    debiasedDmdNoiseCov covEps_noisy A_deb σ_n_sq i j =
      covEps_noisy i j - σ_n_sq * ((1 : Matrix n n ℝ) i j + (A_deb * A_debᵀ) i j) := by
  simp [debiasedDmdNoiseCov_def, mul_add]

private lemma matrix_inv_smul {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℝ} (hc : c ≠ 0) (M : Matrix n n ℝ) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases h : M.det = 0
  · simp [Matrix.inv_def, h]
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h)]

/-- Errors-in-variables attenuation (`\label{si:acoustic_debiasing}`): under sensor noise
`sampleCov c X₀ = Σ + σ_n² I` and `c • (X₁ X₀ᵀ) = A Σ`, `dmdOperator X₀ X₁ = A Σ (Σ + σ_n² I)⁻¹`.
-/
theorem dmd_eiv_attenuation_eq {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {c : ℝ} (hc : c ≠ 0) (X₀ X₁ : Matrix n m ℝ) (A S : Matrix n n ℝ) (σ_n_sq : ℝ)
    (hG : sampleCov c X₀ = S + σ_n_sq • (1 : Matrix n n ℝ)) (hC : c • (X₁ * X₀ᵀ) = A * S) :
    dmdOperator X₀ X₁ = A * S * (S + σ_n_sq • (1 : Matrix n n ℝ))⁻¹ := by
  rw [← hG, ← hC, sampleCov_def, matrix_inv_smul hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ hc, one_smul, dmdOperator_def]

/-- Exact noise-covariance subtraction debiasing (`\label{si:acoustic_debiasing}`): recovers
`Σ`, `A`, and `Σ_ε^{clean}` exactly under additive sensor noise when `Σ.PosDef`. -/
theorem debiasedDmdOperator_eq_of_eiv {n : Type*} [Fintype n] [DecidableEq n]
    (A S G_y C_y covEps_noisy covEps_clean : Matrix n n ℝ) (σ_n_sq : ℝ)
    (hS : S.PosDef) (hG : G_y = S + σ_n_sq • (1 : Matrix n n ℝ)) (hC : C_y = A * S)
    (hE : covEps_noisy = covEps_clean + σ_n_sq • (1 + A * Aᵀ)) :
    debiasedDmdCov G_y σ_n_sq = S ∧ debiasedDmdOperator C_y G_y σ_n_sq = A ∧
      debiasedDmdNoiseCov covEps_noisy (debiasedDmdOperator C_y G_y σ_n_sq) σ_n_sq =
        covEps_clean := by
  have hcov : debiasedDmdCov G_y σ_n_sq = S := by
    rw [debiasedDmdCov_def, hG, add_sub_cancel_right]
  have hop : debiasedDmdOperator C_y G_y σ_n_sq = A := by
    rw [debiasedDmdOperator_def, hcov, hC, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit, Matrix.mul_one]
  exact ⟨hcov, hop, by rw [debiasedDmdNoiseCov_def, hop, hE, add_sub_cancel_right]⟩

/-- Sample-Gram equivalence for debiased DMD (`\label{si:acoustic_debiasing}`). -/
theorem debiasedDmdOperator_gram_eq_cov {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {c : ℝ} (hc : c ≠ 0) (X₀ X₁ : Matrix n m ℝ) (σ_n_sq : ℝ) :
    (X₁ * X₀ᵀ) * (X₀ * X₀ᵀ - (σ_n_sq / c) • (1 : Matrix n n ℝ))⁻¹ =
      debiasedDmdOperator (c • (X₁ * X₀ᵀ)) (sampleCov c X₀) σ_n_sq := by
  rw [debiasedDmdOperator_def, debiasedDmdCov_def, sampleCov_def, show c • (X₀ * X₀ᵀ) -
      σ_n_sq • (1 : Matrix n n ℝ) = c • (X₀ * X₀ᵀ - (σ_n_sq / c) • (1 : Matrix n n ℝ)) by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ hc], matrix_inv_smul hc, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma conjStarAlgAut_diag_mul_add_smul_one_inv {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) {σ_n_sq : ℝ} (hσ : 0 < σ_n_sq) :
    let U := hS.isHermitian.eigenvectorUnitary; let μ := hS.isHermitian.eigenvalues
    S * (S + σ_n_sq • (1 : Matrix n n ℝ))⁻¹ =
      conjStarAlgAut ℝ (Matrix n n ℝ) U (diagonal fun j ↦ μ j * (μ j + σ_n_sq)⁻¹) := by
  intro U μ
  have hshift : S + σ_n_sq • (1 : Matrix n n ℝ) =
      conjStarAlgAut ℝ (Matrix n n ℝ) U (diagonal fun j ↦ μ j + σ_n_sq) := by
    rw [show (diagonal fun j ↦ μ j + σ_n_sq) = diagonal (RCLike.ofReal ∘ μ) +
        σ_n_sq • (1 : Matrix n n ℝ) by ext i j; by_cases hij : i = j <;> simp [hij],
      map_add, map_smul, map_one, ← hS.isHermitian.spectral_theorem]
  have hinv : (S + σ_n_sq • (1 : Matrix n n ℝ))⁻¹ =
      conjStarAlgAut ℝ (Matrix n n ℝ) U (diagonal fun j ↦ (μ j + σ_n_sq)⁻¹) := by
    refine inv_eq_right_inv ?_
    have hid : (diagonal fun j ↦ (μ j + σ_n_sq) * (μ j + σ_n_sq)⁻¹) = (1 : Matrix n n ℝ) := by
      rw [← diagonal_one]; exact congrArg diagonal (funext fun j ↦ mul_inv_cancel₀
        (add_pos_of_nonneg_of_pos (hS.eigenvalues_nonneg j) hσ).ne')
    rw [hshift, ← map_mul, diagonal_mul_diagonal, hid, map_one]
  rw [hinv]; conv_lhs => enter [1]; rw [hS.isHermitian.spectral_theorem]
  rw [← map_mul, diagonal_mul_diagonal]; rfl

private lemma unitary_conj_diag_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℝ) {d : n → ℝ} (hd : ∀ j, 0 ≤ d j) :
    (conjStarAlgAut ℝ (Matrix n n ℝ) U (diagonal d)).PosSemidef := by
  let B := (U : Matrix n n ℝ) * diagonal (fun j ↦ Real.sqrt (d j))
  rw [show conjStarAlgAut ℝ (Matrix n n ℝ) U (diagonal d) = B * Bᴴ by
    rw [conjStarAlgAut_apply, show diagonal d = diagonal (fun j ↦ Real.sqrt (d j)) *
        (diagonal (fun j ↦ Real.sqrt (d j)))ᴴ by ext i j; by_cases hij : i = j <;> simp [hij, hd],
      Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]
    simp only [B, Matrix.mul_assoc]]
  exact Matrix.posSemidef_self_mul_conjTranspose B

open scoped Matrix.Norms.L2Operator in
/-- Spectral operator-norm contraction (`\label{si:acoustic_debiasing}`): `‖Σ (Σ + σ_n² I)⁻¹‖_op
≤ 1` and `‖A Σ (Σ + σ_n² I)⁻¹‖_op ≤ ‖A‖_op`. -/
theorem l2_opNorm_dmd_attenuation_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) {σ_n_sq : ℝ} (hσ : 0 < σ_n_sq) :
    ‖S * (S + σ_n_sq • (1 : Matrix n n ℝ))⁻¹‖ ≤ 1 ∧
      ‖A * S * (S + σ_n_sq • (1 : Matrix n n ℝ))⁻¹‖ ≤ ‖A‖ := by
  have hfac : ‖S * (S + σ_n_sq • (1 : Matrix n n ℝ))⁻¹‖ ≤ 1 := by
    rw [conjStarAlgAut_diag_mul_add_smul_one_inv hS hσ, conjStarAlgAut_apply, ← coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_
    have hμ := hS.eigenvalues_nonneg j; have hpos := add_pos_of_nonneg_of_pos hμ hσ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hμ (inv_nonneg.mpr hpos.le))]
    exact (mul_inv_le_iff₀ hpos).mpr (by linarith)
  exact ⟨hfac, Matrix.mul_assoc A S _ ▸
    (Matrix.l2_opNorm_mul A _).trans (mul_le_of_le_one_right (norm_nonneg _) hfac)⟩

open scoped Matrix.Norms.Frobenius in
/-- Frobenius attenuation `‖A Σ (Σ + σ_n² I)⁻¹‖_F ≤ ‖A‖_F`, strict when `A ≠ 0`. -/
theorem frobenius_norm_dmd_attenuation_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) {σ_n_sq : ℝ} (hσ : 0 < σ_n_sq) :
    ‖A * S * (S + σ_n_sq • (1 : Matrix n n ℝ))⁻¹‖ ≤ ‖A‖ ∧
      (A ≠ 0 → ‖A * S * (S + σ_n_sq • (1 : Matrix n n ℝ))⁻¹‖ < ‖A‖) := by
  have hstrict : A ≠ 0 → ‖A * S * (S + σ_n_sq • (1 : Matrix n n ℝ))⁻¹‖ < ‖A‖ := fun hA ↦ by
    by_cases hne : IsEmpty n
    · exact absurd (Subsingleton.elim A 0) hA
    · have : Nonempty n := not_isEmpty_iff.mp hne
      let U := hS.isHermitian.eigenvectorUnitary; let μ := hS.isHermitian.eigenvalues
      let lam : n → ℝ := fun j ↦ μ j * (μ j + σ_n_sq)⁻¹
      let M := S * (S + σ_n_sq • (1 : Matrix n n ℝ))⁻¹
      have hM : M = conjStarAlgAut ℝ (Matrix n n ℝ) U (diagonal lam) :=
        conjStarAlgAut_diag_mul_add_smul_one_inv hS hσ
      have hM_sym : Mᵀ = M := by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (by rw [hM, ← map_star, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial, diagonal_transpose] : star M = M)
      have hlam (j : n) : 0 ≤ lam j ∧ lam j < 1 :=
        have hμ := hS.eigenvalues_nonneg j; have hpos := add_pos_of_nonneg_of_pos hμ hσ
        ⟨mul_nonneg hμ (inv_nonneg.mpr hpos.le), by
          dsimp [lam]; rw [← div_eq_mul_inv, div_lt_one hpos]; linarith⟩
      let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ 1 - lam j ^ 2)
      have hc_pos : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ by
        nlinarith [(hlam j).1, (hlam j).2]
      have hpsd_c : ((1 - M * Mᵀ) - c • (1 : Matrix n n ℝ)).PosSemidef := by
        rw [show (1 - M * Mᵀ) - c • (1 : Matrix n n ℝ) =
            conjStarAlgAut ℝ (Matrix n n ℝ) U (diagonal fun j ↦ 1 - lam j ^ 2 - c) by
          rw [hM_sym, hM, ← map_mul, diagonal_mul_diagonal,
            ← map_one (conjStarAlgAut ℝ (Matrix n n ℝ) U), ← map_smul, ← map_sub, ← map_sub]
          congr 1; ext i j; by_cases hij : i = j <;> simp [sq, hij]]
        exact unitary_conj_diag_posSemidef U fun j ↦
          sub_nonneg.mpr (Finset.inf'_le (fun j ↦ 1 - lam j ^ 2) (Finset.mem_univ j))
      have htr : (A * Aᵀ).trace - ((A * M) * (A * M)ᵀ).trace - c * (A * Aᵀ).trace =
          (A * ((1 - M * Mᵀ) - c • (1 : Matrix n n ℝ)) * Aᵀ).trace := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
          Matrix.transpose_mul, Matrix.mul_assoc]
      have hlt_sq : ‖A * M‖ ^ 2 < ‖A‖ ^ 2 := by
        rw [frobenius_sq_eq_trace_mul_transpose, frobenius_sq_eq_trace_mul_transpose]
        linarith [trace_mul_mul_transpose_nonneg A hpsd_c, mul_pos hc_pos
          (frobenius_sq_eq_trace_mul_transpose A ▸ sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hA))]
      simpa [M, Matrix.mul_assoc] using (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt_sq
  exact ⟨by by_cases hA : A = 0 <;> [simp [hA]; exact (hstrict hA).le], hstrict⟩

/-- Scalar EIV attenuation (`\label{si:acoustic_debiasing}`, `\label{si:acoustic_noise}`). -/
theorem scalar_dmd_attenuation_and_loca_lt {a σ_s_sq σ_n_sq σ_ε_sq extra_den : ℝ}
    (ha : a ≠ 0) (hs : 0 < σ_s_sq) (hn : 0 < σ_n_sq) (hε : 0 < σ_ε_sq) (he : 0 ≤ extra_den) :
    let a_dmd := a * (σ_s_sq / (σ_s_sq + σ_n_sq))
    |a_dmd| < |a| ∧
      scalarLoca a_dmd (σ_s_sq + σ_n_sq) (σ_ε_sq + extra_den) < scalarLoca a σ_s_sq σ_ε_sq := by
  intro a_dmd; have hden : 0 < σ_s_sq + σ_n_sq := add_pos hs hn
  have hfrac : σ_s_sq / (σ_s_sq + σ_n_sq) < 1 := (div_lt_one hden).mpr (by linarith)
  refine ⟨by rw [abs_mul, abs_of_pos (div_pos hs hden)]
             exact mul_lt_of_lt_one_right (abs_pos.mpr ha) hfrac, ?_⟩
  have hnum : a_dmd ^ 2 * (σ_s_sq + σ_n_sq) < a ^ 2 * σ_s_sq := by
    rw [show a_dmd ^ 2 * (σ_s_sq + σ_n_sq) = a ^ 2 * σ_s_sq * (σ_s_sq / (σ_s_sq + σ_n_sq)) by
      dsimp [a_dmd]; field_simp [hden.ne']]
    exact mul_lt_of_lt_one_right (mul_pos (sq_pos_of_ne_zero ha) hs) hfrac
  rw [scalarLoca_def, scalarLoca_def, div_lt_div_iff₀ (by linarith) hε]
  nlinarith [mul_nonneg (sq_nonneg a_dmd) hden.le]
end NoiseDebiasingAndAttenuation

section FMRINormalizationAndNoncommutativity
private lemma submatrix_smul {α β γ δ : Type*} (c : ℝ) (M : Matrix γ δ ℝ)
    (f : α → γ) (g : β → δ) : (c • M).submatrix f g = c • M.submatrix f g := rfl

/-- Scalar scaling equivariance of `condSourceCov` (`\label{si:hcp_methods}`). -/
theorem condSourceCov_smul {s r o : Type*} [Fintype r] [Fintype o]
    [DecidableEq r] [DecidableEq o] (α : ℝ) (S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ) :
    condSourceCov (α • S) = α • condSourceCov S := by
  by_cases hα : α = 0
  · subst hα; ext i j; simp [condSourceCov_apply]
  · rw [condSourceCov_def, condSourceCov_def, Matrix.schurComplement_eq_sub_transpose,
      Matrix.schurComplement_eq_sub_transpose, smul_sub, submatrix_smul, submatrix_smul,
      submatrix_smul, matrix_inv_smul hα, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα, one_smul]

/-- Scalar scaling equivariance of `condSourceCov2p` (`\label{si:hcp_methods}`). -/
theorem condSourceCov2p_smul {s r o : Type*} [Fintype r] [DecidableEq r] (α : ℝ)
    (S : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ) :
    condSourceCov2p (α • S) = α • condSourceCov2p S := by
  by_cases hα : α = 0
  · subst hα; ext i j; simp [condSourceCov2p_apply]
  · rw [condSourceCov2p_def, condSourceCov2p_def, Matrix.schurComplement_eq_sub_transpose,
      Matrix.schurComplement_eq_sub_transpose, smul_sub, submatrix_smul, submatrix_smul,
      submatrix_smul, matrix_inv_smul hα, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα, one_smul]

/-- Covariance scaling invariance of `groupLoca` (`\label{si:hcp_methods}`). -/
theorem groupLoca_smul {s r : Type*} [Fintype s] [Fintype r] (A_rs : Matrix r s ℝ)
    (covS : Matrix s s ℝ) (covEpsR : Matrix r r ℝ) {α : ℝ} (hα : α ≠ 0) :
    groupLoca A_rs (α • covS) (α • covEpsR) = groupLoca A_rs covS covEpsR := by
  rw [groupLoca_def, groupLoca_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hα]

/-- Covariance scaling invariance of `groupGranger` (`\label{si:hcp_methods}`). -/
theorem groupGranger_smul {s r : Type*} [Fintype s] [Fintype r] (A_rs : Matrix r s ℝ)
    (covS_cond : Matrix s s ℝ) (covEpsR : Matrix r r ℝ) {α : ℝ} (hα : α ≠ 0) :
    groupGranger A_rs (α • covS_cond) (α • covEpsR) = groupGranger A_rs covS_cond covEpsR := by
  rw [groupGranger_def, groupGranger_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hα]

/-- Covariance scaling invariance of `groupPenalty` (`\label{si:hcp_methods}`). -/
theorem groupPenalty_smul {s r : Type*} [Fintype s] [Fintype r]
    (A_rs : Matrix r s ℝ) (covS covS_cond : Matrix s s ℝ) {α : ℝ} (hα : α ≠ 0) :
    groupPenalty A_rs (α • covS) (α • covS_cond) = groupPenalty A_rs covS covS_cond := by
  rw [groupPenalty_def, groupPenalty_def, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, mul_div_mul_left _ _ hα]

/-- Unbiased `(T - 2)` sample covariance normalization invariance (`\label{si:hcp_methods}`). -/
theorem hcp_sampleCov_tSubTwo_invariant {s r o : Type*}
    [Fintype s] [Fintype r] [Fintype o] [DecidableEq r] [DecidableEq o]
    {T : ℕ} (hT : 2 < T) (A_rs : Matrix r s ℝ)
    (G : Matrix (s ⊕ (r ⊕ o)) (s ⊕ (r ⊕ o)) ℝ) (G_eps : Matrix r r ℝ) :
    let c : ℝ := 1 / ((T : ℝ) - 2); let S := c • G; let covEpsR := c • G_eps
    groupLoca A_rs (S.submatrix Sum.inl Sum.inl) covEpsR =
        groupLoca A_rs (G.submatrix Sum.inl Sum.inl) G_eps ∧
      groupGranger A_rs (condSourceCov S) covEpsR =
        groupGranger A_rs (condSourceCov G) G_eps ∧
      groupPenalty A_rs (S.submatrix Sum.inl Sum.inl) (condSourceCov S) =
        groupPenalty A_rs (G.submatrix Sum.inl Sum.inl) (condSourceCov G) := by
  intro c S covEpsR
  have hc : c ≠ 0 := div_ne_zero one_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hT.ne'))
  exact ⟨groupLoca_smul A_rs _ G_eps hc,
    by rw [show S = c • G from rfl, condSourceCov_smul]; exact groupGranger_smul A_rs _ G_eps hc,
    by rw [show S = c • G from rfl, condSourceCov_smul]; exact groupPenalty_smul A_rs _ _ hc⟩

/-- Source-block-size normalization invariance (`\label{si:hcp_block}`). -/
theorem hcp_sourceCard_normalization_invariant {s r : Type*} [Fintype s] [Fintype r]
    [Nonempty s] (A_rs : Matrix r s ℝ) (covS covS_cond : Matrix s s ℝ) (covEpsR : Matrix r r ℝ)
    (htr : 0 < (A_rs * covS * A_rsᵀ).trace) (hε : covEpsR.trace ≠ 0) :
    let fOp_norm := groupLoca A_rs covS covEpsR / (Fintype.card s : ℝ)
    let fGC_norm := groupGranger A_rs covS_cond covEpsR / (Fintype.card s : ℝ)
    fGC_norm / fOp_norm = groupGranger A_rs covS_cond covEpsR / groupLoca A_rs covS covEpsR ∧
      1 - fGC_norm / fOp_norm = groupPenalty A_rs covS covS_cond := by
  intro fOp_norm fGC_norm
  have hrat : fGC_norm / fOp_norm =
      groupGranger A_rs covS_cond covEpsR / groupLoca A_rs covS covEpsR :=
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _ _
  refine ⟨hrat, ?_⟩
  rw [hrat, groupGranger_eq_groupLoca_mul_one_sub_penalty A_rs covS covS_cond covEpsR htr,
    mul_div_cancel_left₀ _ (by rw [groupLoca_def]; exact div_ne_zero htr.ne' hε)]; ring

/-- Ratio-of-means penalty `1 - (∑_i F^{GC}_i / N) / (∑_i F^{op}_i / N)`. -/
def hcpRatioOfMeans {N : ℕ} (fOp fGC : Fin N → ℝ) : ℝ :=
  1 - (∑ i : Fin N, fGC i / (N : ℝ)) / (∑ i : Fin N, fOp i / (N : ℝ))
theorem hcpRatioOfMeans_def {N : ℕ} (fOp fGC : Fin N → ℝ) : hcpRatioOfMeans fOp fGC =
    1 - (∑ i : Fin N, fGC i / (N : ℝ)) / (∑ i : Fin N, fOp i / (N : ℝ)) := by
  rw [hcpRatioOfMeans.eq_1]

/-- Mean-of-ratios penalty `∑_i (1 - F^{GC}_i / F^{op}_i) / N`. -/
def hcpMeanOfRatios {N : ℕ} (fOp fGC : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (1 - fGC i / fOp i) / (N : ℝ)
theorem hcpMeanOfRatios_def {N : ℕ} (fOp fGC : Fin N → ℝ) : hcpMeanOfRatios fOp fGC =
    ∑ i : Fin N, (1 - fGC i / fOp i) / (N : ℝ) := by rw [hcpMeanOfRatios.eq_1]

/-- Non-commutativity of averaging and ratio formation (`\label{si:fmri_diagnostics}`): explicit
2-subject witness on positive-definite covariances (`11/16 ≠ 5/8`). -/
theorem exists_hcp_mean_ratio_noncommute :
    ∃ (A_rs : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (covS covS_cond covEpsR : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ i, (covS i).PosDef ∧ (covS_cond i).PosDef ∧ (covEpsR i).PosDef ∧
        covS_cond i ≤ covS i) ∧
      let fOp : Fin 2 → ℝ := fun i ↦ groupLoca (A_rs i) (covS i) (covEpsR i)
      let fGC : Fin 2 → ℝ := fun i ↦ groupGranger (A_rs i) (covS_cond i) (covEpsR i)
      hcpRatioOfMeans fOp fGC ≠ hcpMeanOfRatios fOp fGC := by
  let covS : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i = 0 then 1 else (3 : ℝ) • 1
  let covS_cond : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun i ↦ if i = 0 then (1 / 2 : ℝ) • 1 else (3 / 4 : ℝ) • 1
  have hle {M N : Matrix (Fin 1) (Fin 1) ℝ} (c : ℝ) (hc : 0 < c) (h : N - M = c • 1) : M ≤ N :=
    Matrix.le_iff.mpr (h ▸ ((Matrix.PosDef.one (n := Fin 1) (R := ℝ)).smul hc).posSemidef)
  refine ⟨fun _ ↦ 1, covS, covS_cond, fun _ ↦ 1, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact ⟨Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one,
        hle (1 / 2) (by norm_num) (by ext a b; simp [covS, covS_cond]; ring)⟩
    · exact ⟨Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one.smul (by norm_num),
        Matrix.PosDef.one, hle (9 / 4) (by norm_num) (by ext a b; simp [covS, covS_cond]; ring)⟩
  · dsimp only; rw [hcpRatioOfMeans_def, hcpMeanOfRatios_def]
    simp [Fin.sum_univ_two, groupLoca_def, groupGranger_def, covS, covS_cond, Matrix.trace]
    norm_num
end FMRINormalizationAndNoncommutativity

section NonVacuousAcousticWitness
private def mat3 (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ : ℝ) :
    Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  Matrix.of (Sum.elim (fun _ ↦ Sum.elim (fun _ ↦ a₁₁) (Sum.elim (fun _ ↦ a₁₂) (fun _ ↦ a₁₃)))
    (Sum.elim (fun _ ↦ Sum.elim (fun _ ↦ a₂₁) (Sum.elim (fun _ ↦ a₂₂) (fun _ ↦ a₂₃)))
      (fun _ ↦ Sum.elim (fun _ ↦ a₃₁) (Sum.elim (fun _ ↦ a₃₂) (fun _ ↦ a₃₃)))))
private def witnessX0 : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 4) ℝ := Matrix.of
  (Sum.elim (fun _ ↦ ![1, 0, 0, 0]) (Sum.elim (fun _ ↦ ![1, 1, 0, 0]) (fun _ ↦ ![0, 0, 1, 0])))
private def witnessX1 : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 4) ℝ := Matrix.of
  (Sum.elim (fun _ ↦ ![0, 0, 0, 0]) (Sum.elim (fun _ ↦ ![1, 0, 0, 1]) (fun _ ↦ ![0, 0, 0, 0])))

/-- Non-vacuous intended-domain witness for empirical DMD, the exact discrete Lyapunov identity,
and strict 3-partition penalty (`0 < F^{GC}_{3p} < F^{op}`) on a 3×4 snapshot ensemble. -/
theorem exists_dmd_lyapunov_penalty_witness :
    ∃ (X₀ X₁ : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 4) ℝ),
      (X₀ * X₀ᵀ).PosDef ∧ (((sampleCov 1 X₀).submatrix Sum.inr Sum.inr).PosDef) ∧
      sampleCov 1 X₁ = dmdOperator X₀ X₁ * sampleCov 1 X₀ * (dmdOperator X₀ X₁)ᵀ +
        sampleCov 1 (dmdResidual X₀ X₁) ∧
      let A_rs := (dmdOperator X₀ X₁).submatrix (Sum.inr ∘ Sum.inl) Sum.inl
      let S := sampleCov 1 X₀
      let covEpsR := (sampleCov 1 (dmdResidual X₀ X₁)).submatrix
        (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
      0 < groupGranger A_rs (condSourceCov S) covEpsR ∧
        groupGranger A_rs (condSourceCov S) covEpsR <
          groupLoca A_rs (S.submatrix Sum.inl Sum.inl) covEpsR := by
  let S_exp := mat3 1 1 0 1 2 0 0 0 1; let A_exp := mat3 0 0 0 1 0 0 0 0 0
  let E_exp : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 4) ℝ := Matrix.of (Sum.elim
    (fun _ ↦ ![0, 0, 0, 0]) (Sum.elim (fun _ ↦ ![0, 0, 0, 1]) (fun _ ↦ ![0, 0, 0, 0])))
  have hGG : witnessX0 * witnessX0ᵀ = S_exp := by
    ext (i | (i | i)) (j | (j | j)) <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, witnessX0, S_exp, mat3, Function.swap]; norm_num
  have hG : (witnessX0 * witnessX0ᵀ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.posSemidef_self_mul_conjTranspose witnessX0).isHermitian.isSymm,
      fun x hx ↦ ?_⟩
    let xs := x (Sum.inl 0); let xr := x (Sum.inr (Sum.inl 0)); let xo := x (Sum.inr (Sum.inr 0))
    rw [show star x ⬝ᵥ (witnessX0 * witnessX0ᵀ) *ᵥ x = (xs + xr) ^ 2 + xr ^ 2 + xo ^ 2 by
      rw [hGG]; simp [dotProduct, Matrix.mulVec, S_exp, mat3, xs, xr, xo]; ring]
    by_contra hle; push Not at hle
    have h2 : xr = 0 := by nlinarith [sq_nonneg (xs + xr), sq_nonneg xo]
    have h1 : xs = 0 := by nlinarith [sq_nonneg xr, sq_nonneg xo]
    have h3 : xo = 0 := by nlinarith [sq_nonneg (xs + xr), sq_nonneg xr]
    exact hx (funext fun i ↦ by rcases i with i | (i | i) <;> fin_cases i <;>
      simp [xs, xr, xo, h1, h2, h3])
  have hS : sampleCov 1 witnessX0 = S_exp := by rw [sampleCov_def, hGG, one_smul]
  have hG' : (sampleCov 1 witnessX0).PosDef := by simpa [sampleCov_def] using hG
  have hZ : ((sampleCov 1 witnessX0).submatrix Sum.inr Sum.inr).PosDef :=
    hG'.submatrix Sum.inr_injective
  have hA : dmdOperator witnessX0 witnessX1 = A_exp := by
    have hAS : A_exp * (witnessX0 * witnessX0ᵀ) = witnessX1 * witnessX0ᵀ := by
      rw [hGG]; ext (i | (i | i)) (j | (j | j)) <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, witnessX0, witnessX1, A_exp, S_exp, mat3,
          Function.swap]
    rw [dmdOperator_def, ← hAS, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hG.det_pos.ne'.isUnit, Matrix.mul_one]
  have hE : dmdResidual witnessX0 witnessX1 = E_exp := by
    rw [dmdResidual_def, hA]; ext (i | (i | i)) j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, witnessX0, witnessX1, A_exp, E_exp, mat3]
  have hS_inv : (S_exp.submatrix Sum.inr Sum.inr)⁻¹ = Matrix.of (Sum.elim
      (fun _ ↦ Sum.elim (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 0))
      (fun _ ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))) := by
    refine Matrix.inv_eq_right_inv ?_
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, S_exp, mat3]
  let A_rs := A_exp.submatrix (Sum.inr ∘ Sum.inl) Sum.inl
  let covE := (sampleCov 1 E_exp).submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
  have hgc : groupGranger A_rs (condSourceCov S_exp) covE = 1 / 2 := by
    rw [groupGranger_def, condSourceCov_def, Matrix.schurComplement_eq_sub_transpose, hS_inv]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, sampleCov_apply, A_rs, covE, A_exp,
      S_exp, E_exp, mat3, Function.swap]; norm_num
  have hlca : groupLoca A_rs (S_exp.submatrix Sum.inl Sum.inl) covE = 1 := by
    rw [groupLoca_def]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, sampleCov_apply, A_rs, covE, A_exp,
      S_exp, E_exp, mat3, Function.swap]
  exact ⟨witnessX0, witnessX1, hG, hZ, dmd_lyapunov_identity 1 hG witnessX1,
    by rw [hA, hS, hE, hgc]; norm_num, by rw [hA, hS, hE, hgc, hlca]; norm_num⟩
end NonVacuousAcousticWitness

end Papers.arxiv_2610_32867
