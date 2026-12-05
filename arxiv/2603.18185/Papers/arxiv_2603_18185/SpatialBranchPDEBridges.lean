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
public import Papers.arxiv_2603_18185.BranchPDEBridges
public import Papers.arxiv_2603_18185.CircleHarmonics
public import Papers.arxiv_2603_18185.LinearisedOperator
public import Papers.arxiv_2603_18185.Model
public import Papers.arxiv_2603_18185.SpatialConfinement
public import Papers.arxiv_2603_18185.StationaryBranch
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.Circle.Derivative

/-!
# Spatial PDE Gâteaux Linearisations Around the Stationary Branch `ρ_h` (`h ≠ 0`)

Rigorous Gâteaux directional linearisations of the nonlinear, nonlocal Fokker–Planck PDE operator
`fpOperator` around the stationary branch `ρ_h = branchDensity` in the spatially extended setting
with integrable translation-invariant kernel `K ∈ L¹(ℝ²)` (Section 5, `eq:Lh-spatial`, `eq:Lh-k`)
of Bertoli, Goddard, and Pavliotis (`arXiv:2603.18185v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.18185».spatialKernelInteraction`,
  `spatialKernelInteraction_diskIndicatorKernel`, `spatialKernelInteraction_homog`,
  `spatialAlignConv_ofReal`: spatially extended alignment operator `I_K`, exact coincidence with
  `alignmentInteraction .unnormalised` on `diskIndicatorKernel R`, and homogeneous factorisation.
* `Papers.«arxiv-2603.18185».branchDensity_fpOperator_spatial_zero`: stationarity of `ρ_h` for
  `fpOperator` with `spatialKernelInteraction K` and `κ = spatialKernelMass K`.
* `Papers.«arxiv-2603.18185».hasDerivAt_fpOperator_branch_spatial`,
  `hasDerivAt_fpOperator_branch_spatial_planeWave`, `spatialConfinedOp_zero_k_eq_homogLinearisedOp`,
  `fpOperator_branch_spatial_linearised_zero_of_eigenpair`,
  `hasDerivAt_fpOperator_branch_spatial_diskIndicatorKernel`: Gâteaux linearisation onto
  `spatialLinearisedPDE` (`eq:Lh-spatial`), plane-wave decoupling onto `spatialConfinedOp`
  (`eq:Lh-k`), and vanishing on eigenpairs.
* `Papers.«arxiv-2603.18185».nonvacuity_fpOperator_branch_spatial_planeWave`,
  `nonvacuity_fpOperator_branch_spatial_eigenpair`: concrete non-vacuity witnesses at
  `(v₀, F, Γ, R, γ₀) = (1, 1, 1, 1, 2)` (and `v₀ = 0, h = 0` for the exact spatial eigenpair)
  with `K = diskIndicatorKernel 1`.

## Source correspondence

* `main_draft.tex` (lines 835–851), `arXiv:2603.18185v1`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter TauCeti
open scoped Topology RealInnerProductSpace ContDiff

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosSpatialBranchPDE : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private theorem contDiff_real_ofReal_sin : ContDiff ℝ ∞ (fun φ : ℝ ↦ Complex.sin (φ : ℂ)) :=
  (show (fun φ : ℝ ↦ Complex.sin (φ : ℂ)) = fun φ : ℝ ↦ (Real.sin φ : ℂ) from
    funext fun φ ↦ (Complex.ofReal_sin φ).symm) ▸ Complex.ofRealCLM.contDiff.comp Real.contDiff_sin

private theorem contDiff_real_ofReal_cos : ContDiff ℝ ∞ (fun φ : ℝ ↦ Complex.cos (φ : ℂ)) :=
  (show (fun φ : ℝ ↦ Complex.cos (φ : ℂ)) = fun φ : ℝ ↦ (Real.cos φ : ℂ) from
    funext fun φ ↦ (Complex.ofReal_cos φ).symm) ▸ Complex.ofRealCLM.contDiff.comp Real.contDiff_cos

private theorem tendsto_ofReal_prod_nhds (γ₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ ((p.1 : ℂ), (p.2 : ℂ))) (𝓝 (0, γ₀)) (𝓝 (0, (γ₀ : ℂ))) :=
  (show (((0 : ℝ) : ℂ), (γ₀ : ℂ)) = (0, (γ₀ : ℂ)) by simp) ▸
    ((Complex.continuous_ofReal.comp continuous_fst).prodMk
      (Complex.continuous_ofReal.comp continuous_snd)).continuousAt.tendsto

/-! ### Part 1: Spatially dependent Gâteaux linearisation around `ρ_h` (`eq:Lh-spatial`) -/

/-- Unnormalised spatially nonlocal alignment operator (`eq:Lh-spatial`, Section 5):
`I_K[g](x, θ) = ∫_{ℝ²} ∫_0^{2π} K(x - x') sin(θ - θ') g(x', θ') dθ' dx'`. -/
def spatialKernelInteraction (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) : ℝ :=
  ∫ x' : EuclideanSpace ℝ (Fin 2), ∫ θ' : AddCircle (2 * π),
    K (x - x') * circleSin 1 (θ - θ') * g x' θ'

/-- Definitional unfolding of `spatialKernelInteraction`. -/
theorem spatialKernelInteraction_def (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    spatialKernelInteraction K g x θ =
      ∫ x' : EuclideanSpace ℝ (Fin 2), ∫ θ' : AddCircle (2 * π),
        K (x - x') * circleSin 1 (θ - θ') * g x' θ' := by
  rfl

/-- For `K = diskIndicatorKernel R`, `spatialKernelInteraction` coincides identically with
`alignmentInteraction .unnormalised R`. -/
theorem spatialKernelInteraction_diskIndicatorKernel (R : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    spatialKernelInteraction (diskIndicatorKernel R) g x θ =
      alignmentInteraction .unnormalised R g x θ := by
  rw [spatialKernelInteraction_def, alignmentInteraction_def, interactionNumerator_def,
    normalisationFactor_def, div_one]
  have hcongr : (fun x' : EuclideanSpace ℝ (Fin 2) ↦
        ∫ θ' : AddCircle (2 * π), diskIndicatorKernel R (x - x') * circleSin 1 (θ - θ') * g x' θ') =
      (Metric.closedBall x R).indicator
        (fun x' ↦ ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * g x' θ') := by
    ext x'
    rw [show (fun θ' : AddCircle (2 * π) ↦
          diskIndicatorKernel R (x - x') * circleSin 1 (θ - θ') * g x' θ') =
        fun θ' ↦ diskIndicatorKernel R (x - x') * (circleSin 1 (θ - θ') * g x' θ') from
      funext fun _ ↦ by ring, integral_const_mul, diskIndicatorKernel_apply]
    by_cases hx : x' ∈ Metric.closedBall x R
    · have hle : ‖x - x'‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hx
      simp [hx, hle]
    · have hgt : ¬ ‖x - x'‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hx
      simp [hx, hgt]
  rw [hcongr, integral_indicator measurableSet_closedBall]

/-- On a spatially homogeneous profile `g(θ)`, `spatialKernelInteraction K` factors as
`spatialKernelMass K * ∫ θ', sin(θ - θ') g(θ') dθ'`. -/
theorem spatialKernelInteraction_homog (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : AddCircle (2 * π) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    spatialKernelInteraction K (fun _ θ' ↦ g θ') x θ =
      spatialKernelMass K * ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * g θ' := by
  rw [spatialKernelInteraction_def,
    show (fun x' : EuclideanSpace ℝ (Fin 2) ↦
        ∫ θ' : AddCircle (2 * π), K (x - x') * circleSin 1 (θ - θ') * g θ') =
      fun x' ↦ K (x - x') * ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * g θ' from
    funext fun x' ↦ by
      rw [show (fun θ' : AddCircle (2 * π) ↦ K (x - x') * circleSin 1 (θ - θ') * g θ') =
        fun θ' ↦ K (x - x') * (circleSin 1 (θ - θ') * g θ') from funext fun _ ↦ by ring,
        integral_const_mul],
    integral_mul_const, MeasureTheory.integral_sub_left_eq_self K volume x, spatialKernelMass_def]

/-- Cast compatibility between `spatialAlignConv` and `spatialKernelInteraction` on real inputs. -/
theorem spatialAlignConv_ofReal (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    spatialAlignConv K (fun x' θ' ↦ (g x' θ' : ℂ)) x θ =
      (spatialKernelInteraction K g x θ : ℂ) := by
  rw [spatialAlignConv_def, spatialKernelInteraction_def]
  have hinner (x' : EuclideanSpace ℝ (Fin 2)) :
      (∫ θ' : AddCircle (2 * π), (K (x - x') : ℂ) * ((circleSin 1 (θ - θ') : ℂ) * (g x' θ' : ℂ))) =
        ((∫ θ' : AddCircle (2 * π), K (x - x') * circleSin 1 (θ - θ') * g x' θ' : ℝ) : ℂ) := by
    rw [show (fun θ' : AddCircle (2 * π) ↦
          (K (x - x') : ℂ) * ((circleSin 1 (θ - θ') : ℂ) * (g x' θ' : ℂ))) =
        fun θ' ↦ ((K (x - x') * circleSin 1 (θ - θ') * g x' θ' : ℝ) : ℂ) from
      funext fun θ' ↦ by push_cast; ring, integral_complex_ofReal]
  simp_rw [hinner, integral_complex_ofReal]

/-- Near `(0, γ₀)`, `branchDensity` (with `κ = spatialKernelMass K`) is a stationary solution of the
full spatially extended Fokker–Planck equation with interaction operator
`spatialKernelInteraction K`. -/
theorem branchDensity_fpOperator_spatial_zero {F : ℝ} (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ)
    (K : EuclideanSpace ℝ (Fin 2) → ℝ) (v₀ γ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
        fpOperator v₀ F p.1 p.2 Γ (spatialKernelInteraction K)
          (fun _ _ θ' ↦ branchDensity F hF hΓ.ne' (spatialKernelMass K) γ₀ p.1 p.2 θ') t x θ =
          0 := by
  let κ := spatialKernelMass K
  filter_upwards [branchDensity_moments hF hΓ.ne' κ γ₀] with p ⟨hrc, hrs⟩
  let ρbar := branchDensity F hF hΓ.ne' κ γ₀ p.1 p.2
  let rc : ℕ → ℝ := fun _ ↦ branchCosMoment F hF hΓ.ne' κ γ₀ p.1 p.2
  let rs : ℕ → ℝ := fun _ ↦ branchSinMoment F hF hΓ.ne' κ γ₀ p.1 p.2
  let ker : ℝ → ℝ := selfConsistKernel Γ (homogPotential F p.1 p.2 κ 1 (fun _ ↦ 1) rc rs)
  let Z : ℝ := ∫ φ in (0 : ℝ)..(2 * π), ker φ
  let b := homogDrift F p.1 p.2 κ 1 (fun _ ↦ 1) rc rs
  let b' := homogDriftDeriv p.1 p.2 κ 1 (fun _ ↦ 1) rc rs
  let g : ℝ → ℝ := fun φ ↦ ρbar (φ : AddCircle (2 * π))
  let g' : ℝ → ℝ := fun φ ↦ Z⁻¹ * (Γ⁻¹ * b φ * ker φ + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1))
  let g'' : ℝ → ℝ := fun φ ↦ Z⁻¹ * (Γ⁻¹ * (b' φ * ker φ +
    b φ * (Γ⁻¹ * b φ * ker φ + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1))))
  have hg_der (φ : ℝ) : HasDerivAt g (g' φ) φ :=
    hasDerivAt_branchDensity_theta F hF hΓ.ne' κ γ₀ p.1 p.2 φ
  have hg'_der (φ : ℝ) : HasDerivAt g' (g'' φ) φ := by
    have hd := hasDerivAt_deriv_branchDensity_theta F hF hΓ.ne' κ γ₀ p.1 p.2 φ
    rwa [show deriv (fun ψ : ℝ ↦ ρbar (ψ : AddCircle (2 * π))) = g' from
      funext fun ψ ↦ (hg_der ψ).deriv] at hd
  have hg_mass : ∫ φ in (0 : ℝ)..(2 * π), g φ = 1 := by
    have hi := branchDensity_integral_eq_one F hF hΓ.ne' κ γ₀ p.1 p.2
    rwa [← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add] at hi
  have hρbar_int : Integrable (fun θ' ↦ ρbar θ') :=
    ρbar.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIop (x : EuclideanSpace ℝ (Fin 2)) (φ : AddCircle (2 * π)) :
      spatialKernelInteraction K (fun _ θ' ↦ ρbar θ') x φ =
        homogInteraction κ 1 (fun _ ↦ 1) ρbar φ := by
    rw [spatialKernelInteraction_homog, ← homogInteraction_one_eq_integral hρbar_int φ,
      homogInteraction_def, homogInteraction_def]; simp [κ]
  have hpot_eq : homogPotential F p.1 p.2 κ 1 (fun _ ↦ 1)
      (fun k ↦ cosMoment k ρbar) (fun k ↦ sinMoment k ρbar) =
      homogPotential F p.1 p.2 κ 1 (fun _ ↦ 1) rc rs := by
    ext φ; simp [homogPotential_def, rc, rs, ρbar, hrc, hrs]
  refine (fpOperator_homog_iff_self_consist v₀ F p.1 p.2 κ hΓ 1 (fun _ ↦ 1)
    (spatialKernelInteraction K) g g' g'' (fun φ ↦ by dsimp [g]; simp [AddCircle.coe_period])
    hg_der hg'_der hg_mass ρbar (fun _ ↦ rfl) hIop).mpr fun θ ↦ ?_
  rw [hpot_eq]; exact branchDensity_coe F hF hΓ.ne' κ γ₀ p.1 p.2 θ

private theorem integrable_sub_left_kernel {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK_int : Integrable K volume) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x' : EuclideanSpace ℝ (Fin 2) ↦ K (x - x')) volume := by
  rw [show (fun x' ↦ K (x - x')) = K ∘ ((fun y ↦ x + y) ∘ Neg.neg) from
    funext fun y ↦ by simp [sub_eq_add_neg]]
  exact ((MeasureTheory.measurePreserving_add_left volume x).comp
    (Measure.measurePreserving_neg volume)).integrable_comp_of_integrable hK_int

private theorem continuous_spatial_circle_integral
    {F : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x' ↦ ∫ θ' : AddCircle (2 * π), F x' θ') := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ 1 |>.prod isCompact_univ).exists_bound_of_continuousOn
    hF.continuousOn
  exact MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ M)
    (Eventually.of_forall fun _ ↦
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.mono (Metric.closedBall_mem_nhds x₀ zero_lt_one) fun x' hx' ↦
      Eventually.of_forall fun θ' ↦ hM (x', θ') ⟨hx', Set.mem_univ _⟩)
    (integrable_const M)
    (Eventually.of_forall fun _ ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)

private theorem spatialAlignConv_eq_trig {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK_int : Integrable K volume) {η : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ}
    (hη_cont : Continuous (Function.uncurry η)) (hη_bdd : ∃ C : ℝ, ∀ y ψ, ‖η y ψ‖ ≤ C)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ C_K S_K : ℂ,
      (∀ φ : ℝ, spatialAlignConv K η x (φ : AddCircle (2 * π)) =
        Complex.sin (φ : ℂ) * C_K - Complex.cos (φ : ℂ) * S_K) ∧
      ∀ φ : AddCircle (2 * π), Integrable (fun x' ↦
        ∫ θ' : AddCircle (2 * π), (K (x - x') : ℂ) * ((circleSin 1 (φ - θ') : ℂ) * η x' θ'))
        volume := by
  rcases hη_bdd with ⟨C, hC⟩
  let cM : EuclideanSpace ℝ (Fin 2) → ℂ := fun x' ↦
    ∫ θ' : AddCircle (2 * π), (circleCos 1 θ' : ℂ) * η x' θ'
  let sM : EuclideanSpace ℝ (Fin 2) → ℂ := fun x' ↦
    ∫ θ' : AddCircle (2 * π), (circleSin 1 θ' : ℂ) * η x' θ'
  have hcM_cont : Continuous cM := continuous_spatial_circle_integral
    (show Continuous (Function.uncurry fun x' θ' ↦ (circleCos 1 θ' : ℂ) * η x' θ') from
      (Complex.continuous_ofReal.comp ((circleCos 1).continuous.comp continuous_snd)).mul hη_cont)
  have hsM_cont : Continuous sM := continuous_spatial_circle_integral
    (show Continuous (Function.uncurry fun x' θ' ↦ (circleSin 1 θ' : ℂ) * η x' θ') from
      (Complex.continuous_ofReal.comp ((circleSin 1).continuous.comp continuous_snd)).mul hη_cont)
  have hint_const : ∫ _ : AddCircle (2 * π), C = 2 * π * C := by
    rw [← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have bdd_trig : ∀ (f : C(AddCircle (2 * π), ℝ)) (_ : ∀ θ', |f θ'| ≤ 1)
      (g : EuclideanSpace ℝ (Fin 2) → ℂ) (_ : Continuous g)
      (_ : ∀ x', g x' = ∫ θ' : AddCircle (2 * π), (f θ' : ℂ) * η x' θ'),
      Integrable (fun x' ↦ (K (x - x') : ℂ) * g x') volume := fun f hf g hg_cont hg_eq ↦ by
    refine ((integrable_sub_left_kernel hK_int x).ofReal.bdd_mul (c := 2 * π * C)
      hg_cont.aestronglyMeasurable (Eventually.of_forall fun x' ↦ ?_)).congr
      (Eventually.of_forall fun x' ↦ mul_comm _ _)
    rw [hg_eq x']
    calc ‖∫ θ' : AddCircle (2 * π), (f θ' : ℂ) * η x' θ'‖
        ≤ ∫ θ' : AddCircle (2 * π), ‖(f θ' : ℂ) * η x' θ'‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : AddCircle (2 * π), C := integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const C)
          (Eventually.of_forall fun θ' ↦ by
            change ‖(f θ' : ℂ) * η x' θ'‖ ≤ C
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_mul (hf θ') (hC x' θ') (norm_nonneg _) zero_le_one).trans_eq (one_mul C))
      _ = 2 * π * C := hint_const
  have hcM_int := bdd_trig (circleCos 1) (abs_circleCos_le_one 1) cM hcM_cont fun _ ↦ rfl
  have hsM_int := bdd_trig (circleSin 1) (abs_circleSin_le_one 1) sM hsM_cont fun _ ↦ rfl
  have hinner_split (φ : AddCircle (2 * π)) (x' : EuclideanSpace ℝ (Fin 2)) :
      (∫ θ' : AddCircle (2 * π), (K (x - x') : ℂ) * ((circleSin 1 (φ - θ') : ℂ) * η x' θ')) =
        (circleSin 1 φ : ℂ) * ((K (x - x') : ℂ) * cM x') -
          (circleCos 1 φ : ℂ) * ((K (x - x') : ℂ) * sM x') := by
    have hη_x' : Continuous (η x') := hη_cont.comp (continuous_const.prodMk continuous_id)
    have h1 : Integrable (fun θ' : AddCircle (2 * π) ↦ (circleCos 1 θ' : ℂ) * η x' θ') :=
      ((Complex.continuous_ofReal.comp (circleCos 1).continuous).mul
        hη_x').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun θ' : AddCircle (2 * π) ↦ (circleSin 1 θ' : ℂ) * η x' θ') :=
      ((Complex.continuous_ofReal.comp (circleSin 1).continuous).mul
        hη_x').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show (fun θ' : AddCircle (2 * π) ↦
          (K (x - x') : ℂ) * ((circleSin 1 (φ - θ') : ℂ) * η x' θ')) =
        fun θ' ↦ (circleSin 1 φ : ℂ) * (K (x - x') : ℂ) * ((circleCos 1 θ' : ℂ) * η x' θ') -
          (circleCos 1 φ : ℂ) * (K (x - x') : ℂ) * ((circleSin 1 θ' : ℂ) * η x' θ') from
      funext fun θ' ↦ by rw [circleSin_sub, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_mul]; ring,
      integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]
    dsimp only [cM, sM]; ring
  refine ⟨∫ x', (K (x - x') : ℂ) * cM x', ∫ x', (K (x - x') : ℂ) * sM x', fun φ ↦ ?_, fun φ ↦ ?_⟩
  · rw [spatialAlignConv_def]; simp_rw [hinner_split (φ : AddCircle (2 * π))]
    rw [integral_sub (hcM_int.const_mul _) (hsM_int.const_mul _), integral_const_mul,
      integral_const_mul, circleSin_coe, circleCos_coe, Int.cast_one, one_mul,
      Complex.ofReal_sin, Complex.ofReal_cos]
  · simp_rw [hinner_split φ]
    exact (hcM_int.const_mul _).sub (hsM_int.const_mul _)

private theorem spatialKernelInteraction_eq_trig {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK_int : Integrable K volume) {η : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ}
    (hη_cont : Continuous (Function.uncurry η)) (hη_bdd : ∃ C : ℝ, ∀ y ψ, |η y ψ| ≤ C)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ C_K S_K : ℝ,
      (∀ φ : ℝ, spatialKernelInteraction K η x (φ : AddCircle (2 * π)) =
        Real.sin φ * C_K - Real.cos φ * S_K) ∧
      ∀ φ : AddCircle (2 * π), Integrable (fun x' ↦
        ∫ θ' : AddCircle (2 * π), K (x - x') * circleSin 1 (φ - θ') * η x' θ') volume := by
  rcases hη_bdd with ⟨C, hC⟩
  have hη_c : Continuous (Function.uncurry fun x' θ' ↦ (η x' θ' : ℂ)) :=
    Complex.continuous_ofReal.comp hη_cont
  obtain ⟨C_K, S_K, htrig, hint⟩ := spatialAlignConv_eq_trig hK_int hη_c
    ⟨C, fun y ψ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hC y ψ⟩ x
  refine ⟨C_K.re, S_K.re, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have h := congrArg Complex.re (htrig φ)
    rw [spatialAlignConv_ofReal, Complex.ofReal_re] at h
    simpa [Complex.sub_re, Complex.sin_ofReal_re, Complex.cos_ofReal_re] using h
  · rw [show (fun x' : EuclideanSpace ℝ (Fin 2) ↦
          ∫ θ' : AddCircle (2 * π), K (x - x') * circleSin 1 (φ - θ') * η x' θ') =
        fun x' ↦ Complex.reCLM (∫ θ' : AddCircle (2 * π),
          (K (x - x') : ℂ) * ((circleSin 1 (φ - θ') : ℂ) * (η x' θ' : ℂ))) from funext fun x' ↦ by
      rw [show (fun θ' : AddCircle (2 * π) ↦
            (K (x - x') : ℂ) * ((circleSin 1 (φ - θ') : ℂ) * (η x' θ' : ℂ))) =
          fun θ' ↦ ((K (x - x') * circleSin 1 (φ - θ') * η x' θ' : ℝ) : ℂ) from
        funext fun θ' ↦ by push_cast; ring, integral_complex_ofReal, Complex.reCLM_apply,
        Complex.ofReal_re]]
    exact Complex.reCLM.integrable_comp (hint φ)

private theorem spatial_branch_drift_eq {K : EuclideanSpace ℝ (Fin 2) → ℝ} (F : ℝ) (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : 0 < Γ) (γ₀ : ℝ) {p : ℝ × ℝ}
    (hρ_real : ∀ θ', branchDensityCℂ F hF hΓ.ne' (spatialKernelMass K) γ₀ ((p.1 : ℂ),
      (p.2 : ℂ)) θ' =
      (branchDensity F hF hΓ.ne' (spatialKernelMass K) γ₀ p.1 p.2 θ' : ℂ))
    (x : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    let κ := spatialKernelMass K
    let pℂ : ℂ × ℂ := ((p.1 : ℂ), (p.2 : ℂ))
    let ρh := branchDensity F hF hΓ.ne' κ γ₀ p.1 p.2
    (F : ℂ) - pℂ.1 * Complex.sin (φ : ℂ) -
        pℂ.2 * spatialAlignConv K
          (fun _ θ' ↦ branchDensityCℂ F hF hΓ.ne' κ γ₀ pℂ θ') x (φ : AddCircle (2 * π)) =
      ((F - p.1 * Real.sin φ -
          p.2 * (κ * (Real.sin φ * cosMoment 1 ρh - Real.cos φ * sinMoment 1 ρh)) : ℝ) : ℂ) := by
  let κ := spatialKernelMass K
  let pℂ : ℂ × ℂ := ((p.1 : ℂ), (p.2 : ℂ))
  let ρh := branchDensity F hF hΓ.ne' κ γ₀ p.1 p.2
  have hρ_int : Integrable (fun θ' ↦ ρh θ') :=
    ρh.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hρ_c : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ fun θ' : AddCircle (2 * π) ↦
        branchDensityCℂ F hF hΓ.ne' κ γ₀ pℂ θ') = fun _ θ' ↦ (ρh θ' : ℂ) :=
    funext fun _ ↦ funext hρ_real
  dsimp only
  dsimp only [κ, pℂ] at hρ_c
  rw [hρ_c, spatialAlignConv_ofReal, spatialKernelInteraction_homog,
    ← homogInteraction_one_eq_integral hρ_int, homogInteraction_def]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, circleSin_coe,
    circleCos_coe, Int.cast_one]
  push_cast; ring

private theorem hasDerivAt_fpOperator_branch_spatial_forall {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK_int : Integrable K volume) (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) (γ₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      ∀ (η : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
        (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
        Continuous (Function.uncurry (η t)) →
        (∃ C : ℝ, ∀ y ψ, |η t y ψ| ≤ C) →
        DifferentiableAt ℝ (fun s ↦ η s x (θ : AddCircle (2 * π))) t →
        DifferentiableAt ℝ (fun y ↦ η t y (θ : AddCircle (2 * π))) x →
        (∀ φ : ℝ, DifferentiableAt ℝ (fun ψ : ℝ ↦ η t x (ψ : AddCircle (2 * π))) φ) →
        DifferentiableAt ℝ
          (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ η t x (ψ : AddCircle (2 * π))) φ) θ →
        HasDerivAt
          (fun ε : ℝ ↦ fpOperator v₀ F p.1 p.2 Γ (spatialKernelInteraction K)
            (fun s y ψ ↦ branchDensity F hF hΓ.ne' (spatialKernelMass K) γ₀ p.1 p.2 ψ +
              ε * η s y ψ) t x θ)
          ((((deriv (fun s ↦ η s x (θ : AddCircle (2 * π))) t : ℝ) : ℂ) -
            spatialLinearisedPDE v₀ F hF hΓ.ne' γ₀ K ((p.1 : ℂ), (p.2 : ℂ))
              (fun y ψ ↦ (η t y ψ : ℂ)) x θ).re)
          0 := by
  let κ := spatialKernelMass K
  filter_upwards [branchDensityCℂ_ofReal hF hΓ.ne' κ γ₀] with p hρ_real η t x θ
    hη_cont hη_bdd hη_t hη_x hη_θ1 hη_θ2
  obtain ⟨C_K, S_K, hI1_trig, hI1_int⟩ :=
    spatialKernelInteraction_eq_trig hK_int hη_cont hη_bdd x
  let ρh := branchDensity F hF hΓ.ne' κ γ₀ p.1 p.2
  have hρ_int : Integrable (fun θ' ↦ ρh θ') :=
    ρh.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI0_int (φ : AddCircle (2 * π)) :
      Integrable (fun x' ↦
        ∫ θ' : AddCircle (2 * π), K (x - x') * circleSin 1 (φ - θ') * ρh θ') volume := by
    rw [show (fun x' : EuclideanSpace ℝ (Fin 2) ↦
          ∫ θ' : AddCircle (2 * π), K (x - x') * circleSin 1 (φ - θ') * ρh θ') =
        fun x' ↦ K (x - x') * ∫ θ' : AddCircle (2 * π), circleSin 1 (φ - θ') * ρh θ' from
      funext fun x' ↦ by
        rw [show (fun θ' : AddCircle (2 * π) ↦ K (x - x') * circleSin 1 (φ - θ') * ρh θ') =
          fun θ' ↦ K (x - x') * (circleSin 1 (φ - θ') * ρh θ') from funext fun _ ↦ by ring,
          integral_const_mul]]
    exact (integrable_sub_left_kernel hK_int x).mul_const _
  have hI_aff (ε φ : ℝ) :
      spatialKernelInteraction K (fun y ψ ↦ ρh ψ + ε * η t y ψ) x (φ : AddCircle (2 * π)) =
        spatialKernelInteraction K (fun _ ψ ↦ ρh ψ) x (φ : AddCircle (2 * π)) +
          ε * spatialKernelInteraction K (η t) x (φ : AddCircle (2 * π)) := by
    rw [spatialKernelInteraction_def, spatialKernelInteraction_def, spatialKernelInteraction_def]
    have hinner (x' : EuclideanSpace ℝ (Fin 2)) :
        (∫ θ' : AddCircle (2 * π),
            K (x - x') * circleSin 1 ((φ : AddCircle (2 * π)) - θ') * (ρh θ' + ε * η t x' θ')) =
          (∫ θ' : AddCircle (2 * π),
            K (x - x') * circleSin 1 ((φ : AddCircle (2 * π)) - θ') * ρh θ') +
            ε * ∫ θ' : AddCircle (2 * π),
              K (x - x') * circleSin 1 ((φ : AddCircle (2 * π)) - θ') * η t x' θ' := by
      have hη_x' : Integrable (η t x') :=
        (hη_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hs : Continuous (fun θ' : AddCircle (2 * π) ↦
          K (x - x') * circleSin 1 ((φ : AddCircle (2 * π)) - θ')) :=
        continuous_const.mul ((circleSin 1).continuous.comp
          (continuous_const.sub (continuous_id : Continuous fun θ' : AddCircle (2 * π) ↦ θ')))
      have hbnd : ∀ θ' : AddCircle (2 * π),
          ‖K (x - x') * circleSin 1 ((φ : AddCircle (2 * π)) - θ')‖ ≤ |K (x - x')| := fun θ' ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_circleSin_le_one 1 _) (abs_nonneg _)).trans_eq
          (mul_one _)
      rw [show (fun θ' : AddCircle (2 * π) ↦
            K (x - x') * circleSin 1 ((φ : AddCircle (2 * π)) - θ') * (ρh θ' + ε * η t x' θ')) =
          fun θ' ↦ K (x - x') * circleSin 1 ((φ : AddCircle (2 * π)) - θ') * ρh θ' +
            ε * (K (x - x') * circleSin 1 ((φ : AddCircle (2 * π)) - θ') * η t x' θ') from
        funext fun _ ↦ by ring,
        integral_add (hρ_int.bdd_mul hs.aestronglyMeasurable (Eventually.of_forall hbnd))
          ((hη_x'.bdd_mul hs.aestronglyMeasurable (Eventually.of_forall hbnd)).const_mul ε),
        integral_const_mul]
    simp_rw [hinner]
    rw [integral_add (hI0_int (φ : AddCircle (2 * π)))
      ((hI1_int (φ : AddCircle (2 * π))).const_mul ε), integral_const_mul]
  let I₀ : ℝ → ℝ := fun φ ↦ spatialKernelInteraction K (fun _ ψ ↦ ρh ψ) x (φ : AddCircle (2 * π))
  let I₁ : ℝ → ℝ := fun φ ↦ spatialKernelInteraction K (η t) x (φ : AddCircle (2 * π))
  have hI₀_diff : DifferentiableAt ℝ I₀ θ := by
    rw [show I₀ = fun ψ : ℝ ↦ κ * (Real.sin ψ * cosMoment 1 ρh - Real.cos ψ * sinMoment 1 ρh) from
      funext fun ψ ↦ by
        have heq := spatialKernelInteraction_homog K ρh x (ψ : AddCircle (2 * π))
        rw [← homogInteraction_one_eq_integral hρ_int, homogInteraction_def] at heq
        simpa [I₀, κ, circleSin_coe, circleCos_coe] using heq]
    exact (((Real.differentiableAt_sin.mul_const _).sub
      (Real.differentiableAt_cos.mul_const _)).const_mul κ)
  have hI₁_diff : DifferentiableAt ℝ I₁ θ := by
    rw [show I₁ = fun ψ : ℝ ↦ Real.sin ψ * C_K - Real.cos ψ * S_K from funext hI1_trig]
    exact (Real.differentiableAt_sin.mul_const C_K).sub (Real.differentiableAt_cos.mul_const S_K)
  have hbase := hasDerivAt_fpOperator_affine v₀ F p.1 p.2 Γ (spatialKernelInteraction K) ρh
    η I₀ I₁ t x θ
    (fun φ ↦ (hasDerivAt_branchDensity_theta F hF hΓ.ne' κ γ₀ p.1 p.2 φ).differentiableAt)
    (hasDerivAt_deriv_branchDensity_theta F hF hΓ.ne' κ γ₀ p.1 p.2 θ).differentiableAt
    hI₀_diff hI₁_diff hI_aff hη_t hη_x hη_θ1 hη_θ2
  refine hbase.congr_deriv ?_
  have hpde_x : fderiv ℝ (fun y ↦ (η t y (θ : AddCircle (2 * π)) : ℂ)) x (posDrift v₀ θ) =
      ((fderiv ℝ (fun y ↦ η t y (θ : AddCircle (2 * π))) x (posDrift v₀ θ) : ℝ) : ℂ) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ ↦ L (posDrift v₀ θ))
      (Complex.ofRealCLM.hasFDerivAt.comp x hη_x.hasFDerivAt).fderiv
  let f₁ : ℝ → ℝ := fun φ ↦
    (F - p.1 * Real.sin φ - p.2 * I₀ φ) * η t x (φ : AddCircle (2 * π)) -
      p.2 * ρh (φ : AddCircle (2 * π)) * I₁ φ
  have hf₁_diff : DifferentiableAt ℝ f₁ θ :=
    ((((differentiableAt_const F).sub (Real.differentiableAt_sin.const_mul p.1)).sub
      (hI₀_diff.const_mul p.2)).mul (hη_θ1 θ)).sub
      ((((hasDerivAt_branchDensity_theta F hF hΓ.ne' κ γ₀ p.1 p.2 θ).differentiableAt.const_mul
        p.2).mul hI₁_diff))
  have hpde_flux : deriv (fun φ : ℝ ↦
        ((F : ℂ) - (p.1 : ℂ) * Complex.sin (φ : ℂ) -
            (p.2 : ℂ) * spatialAlignConv K
              (fun _ θ' ↦ branchDensityCℂ F hF hΓ.ne' κ γ₀ ((p.1 : ℂ), (p.2 : ℂ)) θ')
              x (φ : AddCircle (2 * π))) *
          (η t x (φ : AddCircle (2 * π)) : ℂ) -
        (p.2 : ℂ) * branchDensityCℂ F hF hΓ.ne' κ γ₀ ((p.1 : ℂ), (p.2 : ℂ))
            (φ : AddCircle (2 * π)) *
          spatialAlignConv K (fun y ψ ↦ (η t y ψ : ℂ)) x (φ : AddCircle (2 * π))) θ =
      ((deriv f₁ θ : ℝ) : ℂ) := by
    rw [show (fun φ : ℝ ↦
          ((F : ℂ) - (p.1 : ℂ) * Complex.sin (φ : ℂ) -
              (p.2 : ℂ) * spatialAlignConv K
                (fun _ θ' ↦ branchDensityCℂ F hF hΓ.ne' κ γ₀ ((p.1 : ℂ), (p.2 : ℂ)) θ')
                x (φ : AddCircle (2 * π))) *
            (η t x (φ : AddCircle (2 * π)) : ℂ) -
          (p.2 : ℂ) * branchDensityCℂ F hF hΓ.ne' κ γ₀ ((p.1 : ℂ), (p.2 : ℂ))
              (φ : AddCircle (2 * π)) *
            spatialAlignConv K (fun y ψ ↦ (η t y ψ : ℂ)) x (φ : AddCircle (2 * π))) =
        fun φ ↦ (f₁ φ : ℂ) from funext fun φ ↦ by
      have hρ_c : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ fun θ' : AddCircle (2 * π) ↦
            branchDensityCℂ F hF hΓ.ne' κ γ₀ ((p.1 : ℂ), (p.2 : ℂ)) θ') =
          fun _ θ' ↦ (ρh θ' : ℂ) := funext fun _ ↦ funext hρ_real
      rw [hρ_c, spatialAlignConv_ofReal, spatialAlignConv_ofReal, hρ_real (φ : AddCircle (2 * π)),
        ← Complex.ofReal_sin]
      dsimp only [f₁, I₀, I₁]; push_cast; ring]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hf₁_diff.hasDerivAt).deriv
  have hpde_d2 : deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ (η t x (ψ : AddCircle (2 * π)) : ℂ)) φ) θ =
      ((deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ η t x (ψ : AddCircle (2 * π))) φ) θ : ℝ) : ℂ) := by
    have hd1 (φ : ℝ) : deriv (fun ψ : ℝ ↦ (η t x (ψ : AddCircle (2 * π)) : ℂ)) φ =
        ((deriv (fun ψ : ℝ ↦ η t x (ψ : AddCircle (2 * π))) φ : ℝ) : ℂ) :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt φ (hη_θ1 φ).hasDerivAt).deriv
    rw [funext hd1]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hη_θ2.hasDerivAt).deriv
  rw [spatialLinearisedPDE_def, hpde_x, hpde_flux, hpde_d2]
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  dsimp only [f₁, I₀, I₁]; ring

/-- Spatially dependent Gâteaux linearisation of `fpOperator` around the stationary branch
`ρ_h = branchDensity F hF hΓ.ne' (spatialKernelMass K) γ₀ h γ` for an integrable spatial kernel
`K ∈ L¹(ℝ²)` (`eq:Lh-spatial`, Section 5). -/
theorem hasDerivAt_fpOperator_branch_spatial {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK_int : Integrable K volume) (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) (γ₀ : ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (hη_cont : Continuous (Function.uncurry (η t)))
    (hη_bdd : ∃ C : ℝ, ∀ y ψ, |η t y ψ| ≤ C)
    (hη_t : DifferentiableAt ℝ (fun s ↦ η s x (θ : AddCircle (2 * π))) t)
    (hη_x : DifferentiableAt ℝ (fun y ↦ η t y (θ : AddCircle (2 * π))) x)
    (hη_θ1 : ∀ φ : ℝ, DifferentiableAt ℝ (fun ψ : ℝ ↦ η t x (ψ : AddCircle (2 * π))) φ)
    (hη_θ2 : DifferentiableAt ℝ
      (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ η t x (ψ : AddCircle (2 * π))) φ) θ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      HasDerivAt
        (fun ε : ℝ ↦ fpOperator v₀ F p.1 p.2 Γ (spatialKernelInteraction K)
          (fun s y ψ ↦ branchDensity F hF hΓ.ne' (spatialKernelMass K) γ₀ p.1 p.2 ψ +
            ε * η s y ψ) t x θ)
        ((((deriv (fun s ↦ η s x (θ : AddCircle (2 * π))) t : ℝ) : ℂ) -
          spatialLinearisedPDE v₀ F hF hΓ.ne' γ₀ K ((p.1 : ℂ), (p.2 : ℂ))
            (fun y ψ ↦ (η t y ψ : ℂ)) x θ).re)
        0 :=
  (hasDerivAt_fpOperator_branch_spatial_forall hK_int v₀ F hF hΓ γ₀).mono fun _ hp ↦
    hp η t x θ hη_cont hη_bdd hη_t hη_x hη_θ1 hη_θ2

private theorem spatialLinearisedPDE_re_const_mul {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK_int : Integrable K volume) (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) (γ₀ : ℝ)
    {p : ℝ × ℝ}
    (hρ_real : ∀ θ', branchDensityCℂ F hF hΓ.ne' (spatialKernelMass K) γ₀ ((p.1 : ℂ),
      (p.2 : ℂ)) θ' =
      (branchDensity F hF hΓ.ne' (spatialKernelMass K) γ₀ p.1 p.2 θ' : ℂ))
    (c : ℂ) {η : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ}
    (hη_cont : Continuous (Function.uncurry η)) (hη_bdd : ∃ C : ℝ, ∀ y ψ, ‖η y ψ‖ ≤ C)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (hη_x : DifferentiableAt ℝ (fun y ↦ η y (θ : AddCircle (2 * π))) x)
    (hη_θ1 : ∀ φ : ℝ, DifferentiableAt ℝ (fun ψ : ℝ ↦ η x (ψ : AddCircle (2 * π))) φ)
    (hη_θ2 : DifferentiableAt ℝ
      (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ η x (ψ : AddCircle (2 * π))) φ) θ) :
    (spatialLinearisedPDE v₀ F hF hΓ.ne' γ₀ K ((p.1 : ℂ), (p.2 : ℂ))
        (fun y ψ ↦ (((c * η y ψ).re : ℝ) : ℂ)) x θ).re =
      (c * spatialLinearisedPDE v₀ F hF hΓ.ne' γ₀ K ((p.1 : ℂ), (p.2 : ℂ)) η x θ).re := by
  let κ := spatialKernelMass K
  let pℂ : ℂ × ℂ := ((p.1 : ℂ), (p.2 : ℂ))
  let ρh := branchDensity F hF hΓ.ne' κ γ₀ p.1 p.2
  obtain ⟨C_K, S_K, hI_trig, hint_x⟩ := spatialAlignConv_eq_trig hK_int hη_cont hη_bdd x
  let T : ℂ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (Complex.reCLM.comp ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ))
  have hT_def (z : ℂ) : T z = (((c * z).re : ℝ) : ℂ) := rfl
  have hT_real_mul (r : ℝ) (z : ℂ) : T ((r : ℂ) * z) = (r : ℂ) * T z := by
    simp only [hT_def]
    rw [show c * ((r : ℂ) * z) = (r : ℂ) * (c * z) by ring, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_mul]
  have halign_T (φ : ℝ) :
      spatialAlignConv K (fun y ψ ↦ T (η y ψ)) x (φ : AddCircle (2 * π)) =
        T (spatialAlignConv K η x (φ : AddCircle (2 * π))) := by
    rw [spatialAlignConv_def, spatialAlignConv_def]
    have hinner (x' : EuclideanSpace ℝ (Fin 2)) :
        (∫ θ' : AddCircle (2 * π),
            (K (x - x') : ℂ) * ((circleSin 1 ((φ : AddCircle (2 * π)) - θ') : ℂ) * T (η x' θ'))) =
          T (∫ θ' : AddCircle (2 * π),
            (K (x - x') : ℂ) * ((circleSin 1 ((φ : AddCircle (2 * π)) - θ') : ℂ) * η x' θ')) := by
      have hint_c : Integrable (fun θ' : AddCircle (2 * π) ↦
          (K (x - x') : ℂ) * ((circleSin 1 ((φ : AddCircle (2 * π)) - θ') : ℂ) * η x' θ')) := by
        have hcont_c : Continuous (fun θ' : AddCircle (2 * π) ↦
            ((K (x - x') * circleSin 1 ((φ : AddCircle (2 * π)) - θ') : ℝ) : ℂ) * η x' θ') :=
          (Complex.continuous_ofReal.comp (continuous_const.mul ((circleSin 1).continuous.comp
            (continuous_const.sub
              (continuous_id : Continuous fun θ' : AddCircle (2 * π) ↦ θ'))))).mul
            (hη_cont.comp (continuous_const.prodMk continuous_id))
        simpa [Complex.ofReal_mul, mul_assoc] using
          hcont_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [show (fun θ' : AddCircle (2 * π) ↦
            (K (x - x') : ℂ) * ((circleSin 1 ((φ : AddCircle (2 * π)) - θ') : ℂ) * T (η x' θ'))) =
          fun θ' ↦ T ((K (x - x') : ℂ) *
            ((circleSin 1 ((φ : AddCircle (2 * π)) - θ') : ℂ) * η x' θ')) from funext fun θ' ↦ by
        rw [← mul_assoc, ← Complex.ofReal_mul, ← hT_real_mul, Complex.ofReal_mul, mul_assoc],
        T.integral_comp_comm hint_c]
    simp_rw [hinner]
    exact T.integral_comp_comm (hint_x (φ : AddCircle (2 * π)))
  have htr_T : fderiv ℝ (fun y ↦ T (η y (θ : AddCircle (2 * π)))) x (posDrift v₀ θ) =
      T (fderiv ℝ (fun y ↦ η y (θ : AddCircle (2 * π))) x (posDrift v₀ θ)) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ ↦ L (posDrift v₀ θ))
      (T.hasFDerivAt.comp x hη_x.hasFDerivAt).fderiv
  have hd2_T : deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ T (η x (ψ : AddCircle (2 * π)))) φ) θ =
      T (deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ η x (ψ : AddCircle (2 * π))) φ) θ) := by
    rw [show (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ T (η x (ψ : AddCircle (2 * π)))) φ) =
        fun φ ↦ T (deriv (fun ψ : ℝ ↦ η x (ψ : AddCircle (2 * π))) φ) from funext fun φ ↦
      (T.hasFDerivAt.comp_hasDerivAt φ (hη_θ1 φ).hasDerivAt).deriv]
    exact (T.hasFDerivAt.comp_hasDerivAt θ hη_θ2.hasDerivAt).deriv
  let bℂ : ℝ → ℂ := fun φ ↦
    (F : ℂ) - pℂ.1 * Complex.sin (φ : ℂ) -
      pℂ.2 * spatialAlignConv K
        (fun _ θ' ↦ branchDensityCℂ F hF hΓ.ne' κ γ₀ pℂ θ') x (φ : AddCircle (2 * π))
  have hbℂ_eq (φ : ℝ) := spatial_branch_drift_eq F hF hΓ γ₀ hρ_real x φ
  have hbℂ_diff : DifferentiableAt ℝ bℂ θ := by
    rw [show bℂ = _ from funext hbℂ_eq]
    exact Complex.ofRealCLM.hasFDerivAt.differentiableAt.comp θ
      (((differentiableAt_const F).sub (Real.differentiableAt_sin.const_mul p.1)).sub
        ((((Real.differentiableAt_sin.mul_const _).sub
          (Real.differentiableAt_cos.mul_const _)).const_mul κ).const_mul p.2))
  have halign_diff : DifferentiableAt ℝ
      (fun φ : ℝ ↦ spatialAlignConv K η x (φ : AddCircle (2 * π))) θ := by
    rw [show (fun φ : ℝ ↦ spatialAlignConv K η x (φ : AddCircle (2 * π))) =
      fun φ : ℝ ↦ Complex.sin (φ : ℂ) * C_K - Complex.cos (φ : ℂ) * S_K from funext hI_trig]
    exact (((contDiff_real_ofReal_sin.differentiable (by simp)) θ).mul_const C_K).sub
      (((contDiff_real_ofReal_cos.differentiable (by simp)) θ).mul_const S_K)
  have hρ_diff : DifferentiableAt ℝ
      (fun φ : ℝ ↦ branchDensityCℂ F hF hΓ.ne' κ γ₀ pℂ (φ : AddCircle (2 * π))) θ := by
    rw [show (fun φ : ℝ ↦ branchDensityCℂ F hF hΓ.ne' κ γ₀ pℂ (φ : AddCircle (2 * π))) =
      fun φ : ℝ ↦ (ρh (φ : AddCircle (2 * π)) : ℂ) from funext fun _ ↦ hρ_real _]
    exact Complex.ofRealCLM.hasFDerivAt.differentiableAt.comp θ
      (hasDerivAt_branchDensity_theta F hF hΓ.ne' κ γ₀ p.1 p.2 θ).differentiableAt
  let fluxη : ℝ → ℂ := fun φ ↦
    bℂ φ * η x (φ : AddCircle (2 * π)) -
      pℂ.2 * branchDensityCℂ F hF hΓ.ne' κ γ₀ pℂ (φ : AddCircle (2 * π)) *
        spatialAlignConv K η x (φ : AddCircle (2 * π))
  have hflux_diff := (hbℂ_diff.mul (hη_θ1 θ)).sub ((hρ_diff.const_mul pℂ.2).mul halign_diff)
  have hflux_T :
      deriv (fun φ : ℝ ↦
          bℂ φ * T (η x (φ : AddCircle (2 * π))) -
            pℂ.2 * branchDensityCℂ F hF hΓ.ne' κ γ₀ pℂ (φ : AddCircle (2 * π)) *
              spatialAlignConv K (fun y ψ ↦ T (η y ψ)) x (φ : AddCircle (2 * π))) θ =
        T (deriv fluxη θ) := by
    rw [show (fun φ : ℝ ↦
          bℂ φ * T (η x (φ : AddCircle (2 * π))) -
            pℂ.2 * branchDensityCℂ F hF hΓ.ne' κ γ₀ pℂ (φ : AddCircle (2 * π)) *
              spatialAlignConv K (fun y ψ ↦ T (η y ψ)) x (φ : AddCircle (2 * π))) =
        fun φ ↦ T (fluxη φ) from funext fun φ ↦ by
      have hρp : pℂ.2 * branchDensityCℂ F hF hΓ.ne' κ γ₀ pℂ (φ : AddCircle (2 * π)) =
          ((p.2 * ρh (φ : AddCircle (2 * π)) : ℝ) : ℂ) := by
        dsimp only [pℂ]; rw [hρ_real (φ : AddCircle (2 * π))]; push_cast; rfl
      have hbp : bℂ φ = ((F - p.1 * Real.sin φ -
          p.2 * (κ * (Real.sin φ * cosMoment 1 ρh - Real.cos φ * sinMoment 1 ρh)) : ℝ) : ℂ) := by
        have h := hbℂ_eq φ
        dsimp only at h
        simpa only [bℂ, pℂ, κ] using h
      rw [halign_T φ, hbp, hρp]
      dsimp only [fluxη]; rw [hbp, hρp, ← hT_real_mul, ← hT_real_mul, ← map_sub]]
    exact (T.hasFDerivAt.comp_hasDerivAt θ hflux_diff.hasDerivAt).deriv
  have hpde_T :
      spatialLinearisedPDE v₀ F hF hΓ.ne' γ₀ K pℂ (fun y ψ ↦ T (η y ψ)) x θ =
        T (spatialLinearisedPDE v₀ F hF hΓ.ne' γ₀ K pℂ η x θ) := by
    rw [spatialLinearisedPDE_def, spatialLinearisedPDE_def]
    change -fderiv ℝ (fun y ↦ T (η y (θ : AddCircle (2 * π)))) x (posDrift v₀ θ) -
        deriv (fun φ : ℝ ↦
          bℂ φ * T (η x (φ : AddCircle (2 * π))) -
            pℂ.2 * branchDensityCℂ F hF hΓ.ne' κ γ₀ pℂ (φ : AddCircle (2 * π)) *
              spatialAlignConv K (fun y ψ ↦ T (η y ψ)) x (φ : AddCircle (2 * π))) θ +
        (Γ : ℂ) * deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ T (η x (ψ : AddCircle (2 * π)))) φ) θ =
      T (-fderiv ℝ (fun y ↦ η y (θ : AddCircle (2 * π))) x (posDrift v₀ θ) - deriv fluxη θ +
        (Γ : ℂ) * deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ η x (ψ : AddCircle (2 * π))) φ) θ)
    rw [htr_T, hflux_T, hd2_T, ← map_neg, ← map_sub, ← hT_real_mul Γ, ← map_add]
  change (spatialLinearisedPDE v₀ F hF hΓ.ne' γ₀ K pℂ (fun y ψ ↦ T (η y ψ)) x θ).re = _
  rw [hpde_T, hT_def, Complex.ofReal_re]

private theorem planeWave_regularity {φ : CircleSobolev 3 ℂ} (k : EuclideanSpace ℝ (Fin 2))
    (μ : ℂ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    let u := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
    let ηℂ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ :=
      fun y ψ ↦ Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) * u ψ
    let η : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ :=
      fun s y ψ ↦ (Complex.exp (μ * (s : ℂ)) * ηℂ y ψ).re
    Continuous (Function.uncurry ηℂ) ∧ (∃ C : ℝ, ∀ y ψ, ‖ηℂ y ψ‖ ≤ C) ∧
      Continuous (Function.uncurry (η t)) ∧ (∃ C : ℝ, ∀ y ψ, |η t y ψ| ≤ C) ∧
      HasDerivAt (fun s ↦ η s x (θ : AddCircle (2 * π)))
        ((Complex.exp (μ * (t : ℂ)) * (μ * ηℂ x (θ : AddCircle (2 * π)))).re) t ∧
      DifferentiableAt ℝ (fun y ↦ ηℂ y (θ : AddCircle (2 * π))) x ∧
      DifferentiableAt ℝ (fun y ↦ η t y (θ : AddCircle (2 * π))) x ∧
      (∀ φ₀ : ℝ, DifferentiableAt ℝ (fun ψ : ℝ ↦ ηℂ x (ψ : AddCircle (2 * π))) φ₀) ∧
      (∀ φ₀ : ℝ, DifferentiableAt ℝ (fun ψ : ℝ ↦ η t x (ψ : AddCircle (2 * π))) φ₀) ∧
      DifferentiableAt ℝ (fun φ₀ : ℝ ↦ deriv (fun ψ : ℝ ↦ ηℂ x (ψ : AddCircle (2 * π))) φ₀) θ ∧
      DifferentiableAt ℝ (fun φ₀ : ℝ ↦ deriv (fun ψ : ℝ ↦ η t x (ψ : AddCircle (2 * π))) φ₀) θ := by
  let u := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
  let ηℂ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ :=
    fun y ψ ↦ Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) * u ψ
  let η : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ :=
    fun s y ψ ↦ (Complex.exp (μ * (s : ℂ)) * ηℂ y ψ).re
  have hηℂ_cont : Continuous (Function.uncurry ηℂ) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((innerSL ℝ k).continuous.comp continuous_fst)))).mul
      (u.continuous.comp continuous_snd)
  have hηℂ_bdd_u (y : EuclideanSpace ℝ (Fin 2)) (ψ : AddCircle (2 * π)) : ‖ηℂ y ψ‖ ≤ ‖u‖ := by
    dsimp [ηℂ]
    rw [norm_mul, show Complex.I * (⟪k, y⟫ : ℂ) = ((⟪k, y⟫ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact ContinuousMap.norm_coe_le_norm u ψ
  have hη_bdd : ∃ C : ℝ, ∀ y ψ, |η t y ψ| ≤ C := ⟨‖Complex.exp (μ * (t : ℂ))‖ * ‖u‖, fun y ψ ↦
    (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hηℂ_bdd_u y ψ) (norm_nonneg _))⟩
  have hη_t : HasDerivAt (fun s ↦ η s x (θ : AddCircle (2 * π)))
      ((Complex.exp (μ * (t : ℂ)) * (μ * ηℂ x (θ : AddCircle (2 * π)))).re) t := by
    have hm : HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ)) μ t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp.const_mul μ)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hm.cexp.mul_const _)).congr_deriv (by
      change ((Complex.exp (μ * (t : ℂ)) * μ) * ηℂ x (θ : AddCircle (2 * π))).re = _
      congr 1; ring)
  have hηℂ_x : DifferentiableAt ℝ (fun y ↦ ηℂ y (θ : AddCircle (2 * π))) x :=
    (((Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ k).hasFDerivAt).const_mul
      Complex.I).differentiableAt.cexp.mul_const _)
  let u' := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2)
    (CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ)
  have hu_der := (circleSobolev3_hasDerivAt2 φ).1
  have hu'_der := (circleSobolev3_hasDerivAt2 φ).2
  have hηℂ_θ1 (φ₀ : ℝ) : HasDerivAt (fun ψ : ℝ ↦ ηℂ x (ψ : AddCircle (2 * π)))
      (Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) * u' (φ₀ : AddCircle (2 * π))) φ₀ :=
    (hu_der φ₀).const_mul _
  have hη_θ1 (φ₀ : ℝ) : HasDerivAt (fun ψ : ℝ ↦ η t x (ψ : AddCircle (2 * π)))
      ((Complex.exp (μ * (t : ℂ)) *
        (Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) * u' (φ₀ : AddCircle (2 * π)))).re) φ₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ₀ ((hηℂ_θ1 φ₀).const_mul _)
  refine ⟨hηℂ_cont, ⟨‖u‖, hηℂ_bdd_u⟩, Complex.continuous_re.comp (continuous_const.mul hηℂ_cont),
    hη_bdd, hη_t, hηℂ_x, Complex.reCLM.hasFDerivAt.differentiableAt.comp x (hηℂ_x.const_mul _),
    fun φ₀ ↦ (hηℂ_θ1 φ₀).differentiableAt, fun φ₀ ↦ (hη_θ1 φ₀).differentiableAt, ?_, ?_⟩
  · rw [show (fun φ₀ : ℝ ↦ deriv (fun ψ : ℝ ↦ ηℂ x (ψ : AddCircle (2 * π))) φ₀) =
      fun φ₀ : ℝ ↦ Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) * u' (φ₀ : AddCircle (2 * π)) from
      funext fun φ₀ ↦ (hηℂ_θ1 φ₀).deriv]
    exact ((hu'_der θ).const_mul _).differentiableAt
  · rw [show (fun φ₀ : ℝ ↦ deriv (fun ψ : ℝ ↦ η t x (ψ : AddCircle (2 * π))) φ₀) =
      fun φ₀ : ℝ ↦ (Complex.exp (μ * (t : ℂ)) *
        (Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) * u' (φ₀ : AddCircle (2 * π)))).re from
      funext fun φ₀ ↦ (hη_θ1 φ₀).deriv]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ
      (((hu'_der θ).const_mul _).const_mul _)).differentiableAt

/-- Plane-wave decoupling of the spatially extended Gâteaux linearisation of `fpOperator` around
`ρ_h` onto `spatialConfinedOp`, using `spatialLinearisedPDE_planeWave` (`eq:Lh-spatial`,
`eq:Lh-k`). -/
theorem hasDerivAt_fpOperator_branch_spatial_planeWave {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK_int : Integrable K volume) (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) (γ₀ : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (φ : CircleSobolev 3 ℂ) (μ : ℂ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      ∃ ψ : C(AddCircle (2 * π), ℂ),
        CircleSobolev.ofContinuousMap (2 * π) ψ =
          spatialConfinedOp v₀ F hF hΓ.ne' γ₀ K ((p.1 : ℂ), (p.2 : ℂ)) k
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ∧
        ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
          HasDerivAt
            (fun ε : ℝ ↦ fpOperator v₀ F p.1 p.2 Γ (spatialKernelInteraction K)
              (fun s y θ' ↦ branchDensity F hF hΓ.ne' (spatialKernelMass K) γ₀ p.1 p.2 θ' +
                ε * (Complex.exp (μ * (s : ℂ) + Complex.I * (⟪k, y⟫ : ℂ)) *
                  CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ θ').re)
              t x θ)
            ((Complex.exp (μ * (t : ℂ) + Complex.I * (⟪k, x⟫ : ℂ)) *
              (μ * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
                (θ : AddCircle (2 * π)) - ψ (θ : AddCircle (2 * π)))).re)
            0 := by
  let u := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
  let ηℂ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ :=
    fun y θ' ↦ Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) * u θ'
  let η : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ :=
    fun s y θ' ↦ (Complex.exp (μ * (s : ℂ) + Complex.I * (⟪k, y⟫ : ℂ)) * u θ').re
  filter_upwards [(tendsto_ofReal_prod_nhds γ₀).eventually
      (spatialLinearisedPDE_planeWave v₀ F hF hΓ.ne' γ₀ K k φ),
    branchDensityCℂ_ofReal hF hΓ.ne' (spatialKernelMass K) γ₀,
    hasDerivAt_fpOperator_branch_spatial_forall hK_int v₀ F hF hΓ γ₀]
    with p ⟨ψ, hψ_op, hψ_pw⟩ hρ_real hsp_forall
  refine ⟨ψ, hψ_op, fun t x θ ↦ ?_⟩
  obtain ⟨hηℂ_cont, hηℂ_bdd, hη_cont, hη_bdd, hη_t, hηℂ_x, hη_x,
      hηℂ_θ1, hη_θ1, hηℂ_θ2, hη_θ2⟩ := planeWave_regularity (φ := φ) k μ t x θ
  have hsp := hsp_forall (fun (s : ℝ) y θ' ↦ (Complex.exp (μ * (s : ℂ)) * ηℂ y θ').re) t x θ
    hη_cont hη_bdd hη_t.differentiableAt hη_x hη_θ1 hη_θ2
  have hpw_arg (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (θ' : AddCircle (2 * π)) :
      (Complex.exp (μ * (s : ℂ) + Complex.I * (⟪k, y⟫ : ℂ)) * u θ').re =
        (Complex.exp (μ * (s : ℂ)) * ηℂ y θ').re := by
    dsimp [ηℂ]; rw [Complex.exp_add, mul_assoc]
  simp_rw [show ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (θ' : AddCircle (2 * π)),
      (Complex.exp (μ * (s : ℂ) + Complex.I * (⟪k, y⟫ : ℂ)) *
        CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ θ').re =
      (Complex.exp (μ * (s : ℂ)) * ηℂ y θ').re from hpw_arg]
  have hre_comm := spatialLinearisedPDE_re_const_mul hK_int v₀ F hF hΓ γ₀ hρ_real
    (Complex.exp (μ * (t : ℂ))) hηℂ_cont hηℂ_bdd x θ hηℂ_x hηℂ_θ1 hηℂ_θ2
  have hη_t_deriv :
      deriv (fun (s : ℝ) ↦ (Complex.exp (μ * (s : ℂ)) * ηℂ x (θ : AddCircle (2 * π))).re) t =
        (Complex.exp (μ * (t : ℂ)) * (μ * ηℂ x (θ : AddCircle (2 * π)))).re := hη_t.deriv
  refine hsp.congr_deriv ?_
  rw [Complex.sub_re, Complex.ofReal_re, hη_t_deriv, hre_comm, hψ_pw x θ,
    ← Complex.sub_re, Complex.exp_add]
  congr 1; dsimp [ηℂ]; ring

/-- Exact coincidence `spatialConfinedOp ... 0 = homogLinearisedOp` at zero wavenumber `k = 0`
with `κ = spatialKernelMass K`. -/
theorem spatialConfinedOp_zero_k_eq_homogLinearisedOp (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ}
    (hΓ : Γ ≠ 0) (γ₀ : ℝ) (K : EuclideanSpace ℝ (Fin 2) → ℝ) (p : ℂ × ℂ) :
    spatialConfinedOp v₀ F hF hΓ γ₀ K p 0 =
      homogLinearisedOp F hF hΓ (spatialKernelMass K) γ₀ p := by
  rw [spatialConfinedOp_zero_k, homogLinearisedOp_def]

/-- Vanishing of the spatially extended Gâteaux linearisation of `fpOperator` around `ρ_h` on
every plane-wave eigenpair `(φ, μ)` of `spatialConfinedOp`. -/
theorem fpOperator_branch_spatial_linearised_zero_of_eigenpair
    {K : EuclideanSpace ℝ (Fin 2) → ℝ} (hK_int : Integrable K volume)
    (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) (γ₀ : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (φ : CircleSobolev 3 ℂ) (μ : ℂ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      spatialConfinedOp v₀ F hF hΓ.ne' γ₀ K ((p.1 : ℂ), (p.2 : ℂ)) k
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 3) φ →
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
        HasDerivAt
          (fun ε : ℝ ↦ fpOperator v₀ F p.1 p.2 Γ (spatialKernelInteraction K)
            (fun s y θ' ↦ branchDensity F hF hΓ.ne' (spatialKernelMass K) γ₀ p.1 p.2 θ' +
              ε * (Complex.exp (μ * (s : ℂ) + Complex.I * (⟪k, y⟫ : ℂ)) *
                CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ θ').re)
            t x θ)
          0 0 := by
  filter_upwards [hasDerivAt_fpOperator_branch_spatial_planeWave hK_int v₀ F hF hΓ γ₀ k φ μ]
    with p ⟨ψ, hψ_op, hder⟩ heig t x θ
  have hψ_eq : ψ = μ • CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ := by
    apply CircleSobolev.ofContinuousMap_injective (T := 2 * π)
    rw [hψ_op, heig, map_smul, CircleSobolev.ofContinuousMap_toContinuousMap]
  refine (hder t x θ).congr_deriv ?_
  rw [hψ_eq, ContinuousMap.smul_apply, smul_eq_mul, sub_self, mul_zero, Complex.zero_re]

/-- Specialisation of `hasDerivAt_fpOperator_branch_spatial_planeWave` to the disk indicator
kernel `K = diskIndicatorKernel R` (`0 < R`), matching `alignmentInteraction .unnormalised R`
with `κ₀ = π * R ^ 2`. -/
theorem hasDerivAt_fpOperator_branch_spatial_diskIndicatorKernel {R : ℝ} (hR : 0 < R)
    (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : 0 < Γ) (γ₀ : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (φ : CircleSobolev 3 ℂ) (μ : ℂ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, γ₀),
      ∃ ψ : C(AddCircle (2 * π), ℂ),
        CircleSobolev.ofContinuousMap (2 * π) ψ =
          spatialConfinedOp v₀ F hF hΓ.ne' γ₀ (diskIndicatorKernel R) ((p.1 : ℂ), (p.2 : ℂ)) k
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ∧
        ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
          HasDerivAt
            (fun ε : ℝ ↦ fpOperator v₀ F p.1 p.2 Γ (alignmentInteraction .unnormalised R)
              (fun s y θ' ↦ branchDensity F hF hΓ.ne' (π * R ^ 2) γ₀ p.1 p.2 θ' +
                ε * (Complex.exp (μ * (s : ℂ) + Complex.I * (⟪k, y⟫ : ℂ)) *
                  CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ θ').re)
              t x θ)
            ((Complex.exp (μ * (t : ℂ) + Complex.I * (⟪k, x⟫ : ℂ)) *
              (μ * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
                (θ : AddCircle (2 * π)) - ψ (θ : AddCircle (2 * π)))).re)
            0 := by
  have hint_eq : spatialKernelInteraction (diskIndicatorKernel R) =
      alignmentInteraction .unnormalised R :=
    funext fun g ↦ funext fun x ↦ funext fun θ ↦
      spatialKernelInteraction_diskIndicatorKernel R g x θ
  have hpw := hasDerivAt_fpOperator_branch_spatial_planeWave (integrable_diskIndicatorKernel R)
    v₀ F hF hΓ γ₀ k φ μ
  simpa only [← spatialKernelMass_diskIndicatorKernel hR.le, hint_eq] using hpw

/-! ### Part 2: Concrete spatial intended-domain non-vacuity witnesses -/

private theorem wavevec_unit_x_ne_zero : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h0
  have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  norm_num at h00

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

/-- Concrete non-vacuity witness at `(v₀, F, Γ, R, γ₀) = (1, 1, 1, 1, 2)`, `k = !₂[1, 0]`,
`K = diskIndicatorKernel 1`, and `φ = CircleSobolev.single 1 1`, jointly instantiating
`branchDensity_fpOperator_spatial_zero` and `hasDerivAt_fpOperator_branch_spatial_planeWave` at a
nonzero confinement parameter `h ≠ 0`. -/
theorem nonvacuity_fpOperator_branch_spatial_planeWave :
    let φ : CircleSobolev 3 ℂ := CircleSobolev.single 1 1
    let k : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    φ ≠ 0 ∧ k ≠ 0 ∧ Integrable (diskIndicatorKernel 1) volume ∧
      spatialKernelMass (diskIndicatorKernel 1) = π ∧
      ∃ h : ℝ, h ≠ 0 ∧
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
          fpOperator 1 1 h 2 1 (spatialKernelInteraction (diskIndicatorKernel 1))
            (fun _ _ θ' ↦ branchDensity 1 (one_ne_zero : (1 : ℝ) ≠ 0)
              (one_ne_zero : (1 : ℝ) ≠ 0) (spatialKernelMass (diskIndicatorKernel 1)) 2 h 2 θ')
            t x θ = 0) ∧
        ∃ ψ : C(AddCircle (2 * π), ℂ),
          CircleSobolev.ofContinuousMap (2 * π) ψ =
            spatialConfinedOp 1 1 (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2
              (diskIndicatorKernel 1) ((h : ℂ), (2 : ℂ)) k
              (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ∧
          ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
            HasDerivAt
              (fun ε : ℝ ↦ fpOperator 1 1 h 2 1 (spatialKernelInteraction (diskIndicatorKernel 1))
                (fun s y θ' ↦ branchDensity 1 (one_ne_zero : (1 : ℝ) ≠ 0)
                  (one_ne_zero : (1 : ℝ) ≠ 0) (spatialKernelMass (diskIndicatorKernel 1)) 2 h 2 θ' +
                  ε * (Complex.exp ((-Complex.I) * (s : ℂ) + Complex.I * (⟪k, y⟫ : ℂ)) *
                    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
                      θ').re)
                t x θ)
              ((Complex.exp ((-Complex.I) * (t : ℂ) + Complex.I * (⟪k, x⟫ : ℂ)) *
                ((-Complex.I) * CircleSobolev.toContinuousMap (2 * π)
                  (by norm_num : (1 : ℝ) / 2 < 3)
                  φ (θ : AddCircle (2 * π)) - ψ (θ : AddCircle (2 * π)))).re)
              0 := by
  let φ : CircleSobolev 3 ℂ := CircleSobolev.single 1 1
  let k : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hmass : spatialKernelMass (diskIndicatorKernel 1) = π := by
    simpa using spatialKernelMass_diskIndicatorKernel (by norm_num : (0 : ℝ) ≤ 1)
  have hfp := branchDensity_fpOperator_spatial_zero (one_ne_zero : (1 : ℝ) ≠ 0)
    (zero_lt_one : (0 : ℝ) < 1) (diskIndicatorKernel 1) 1 2
  have hpw := hasDerivAt_fpOperator_branch_spatial_planeWave (integrable_diskIndicatorKernel 1)
    1 1 (one_ne_zero : (1 : ℝ) ≠ 0) (zero_lt_one : (0 : ℝ) < 1) 2 k φ (-Complex.I)
  obtain ⟨h, hh, h1, h2⟩ := exists_nonzero_h_slice (hfp.and hpw)
  exact ⟨single_one_mem_three_ne_zero, wavevec_unit_x_ne_zero, integrable_diskIndicatorKernel 1,
    hmass, h, hh, h1, h2⟩

/-- Concrete spatial eigenpair witness at `(v₀, F, Γ, R, γ₀) = (0, 1, 1, 1, 2)`,
`K = diskIndicatorKernel 1`, `h = 0`, `k = !₂[1, 0]`, and `φ = CircleSobolev.single 1 1`,
exhibiting an exact eigenpair where the spatially extended Gâteaux derivative of `fpOperator`
vanishes identically, instantiating `fpOperator_branch_spatial_linearised_zero_of_eigenpair`. -/
theorem nonvacuity_fpOperator_branch_spatial_eigenpair :
    let φ : CircleSobolev 3 ℂ := CircleSobolev.single 1 1
    let k : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let μ : ℂ := (2 : ℂ) * spatialKernelHat (diskIndicatorKernel 1) k / 2 - 1 - Complex.I
    φ ≠ 0 ∧ k ≠ 0 ∧
      spatialConfinedOp 0 1 (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2
          (diskIndicatorKernel 1) (0, (2 : ℂ)) k
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 3) φ ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
        HasDerivAt
          (fun ε : ℝ ↦ fpOperator 0 1 0 2 1 (spatialKernelInteraction (diskIndicatorKernel 1))
            (fun s y θ' ↦ branchDensity 1 (one_ne_zero : (1 : ℝ) ≠ 0)
              (one_ne_zero : (1 : ℝ) ≠ 0) (spatialKernelMass (diskIndicatorKernel 1)) 2 0 2 θ' +
              ε * (Complex.exp (μ * (s : ℂ) + Complex.I * (⟪k, y⟫ : ℂ)) *
                CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ θ').re)
            t x θ)
          0 0 := by
  let φ : CircleSobolev 3 ℂ := CircleSobolev.single 1 1
  let k : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let μ : ℂ := (2 : ℂ) * spatialKernelHat (diskIndicatorKernel 1) k / 2 - 1 - Complex.I
  have heig : spatialConfinedOp 0 1 (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2
      (diskIndicatorKernel 1) (0, (2 : ℂ)) k
      (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) =
      μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 3) φ := by
    have hcoeff := (coeff_spatialConfinedOp_zero_h 0 1 (one_ne_zero : (1 : ℝ) ≠ 0)
      (one_ne_zero : (1 : ℝ) ≠ 0) 2 (diskIndicatorKernel 1) k).self_of_nhds
    refine CircleSobolev.coeff_injective (funext fun m ↦ ?_)
    have hp2 : ((0 : ℂ), (2 : ℂ)) = (0, ((2 : ℝ) : ℂ)) := by simp
    rw [hp2, hcoeff (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) m,
      CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, CircleSobolev.coeff_inclusion,
      CircleSobolev.coeff_inclusion]
    simp only [φ, CircleSobolev.coeff_single, Pi.single_apply]
    rcases eq_or_ne m 1 with rfl | hm1
    · simp [μ]; ring
    · simp [hm1]
  have hzero := (fpOperator_branch_spatial_linearised_zero_of_eigenpair
    (integrable_diskIndicatorKernel 1) 0 1 (one_ne_zero : (1 : ℝ) ≠ 0)
    (zero_lt_one : (0 : ℝ) < 1) 2 k φ μ).self_of_nhds heig
  exact ⟨single_one_mem_three_ne_zero, wavevec_unit_x_ne_zero, heig, hzero⟩

end Papers.arxiv_2603_18185
