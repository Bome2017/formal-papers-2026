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
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2603_18185.HomogeneousUniqueness
public import Papers.arxiv_2603_18185.SpatialSelfConsistency
public import Papers.arxiv_2603_18185.HomogeneousReference
public import Papers.arxiv_2603_18185.OneDimReference
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.Circle.Derivative

/-!
# Fixed-Point-to-PDE Bridges and Nonlinear Gâteaux Linearisations

End-to-end bridges connecting the fixed-point, ODE, and Fourier-operator results of
`arXiv:2603.18185v1` to the full nonlinear Fokker–Planck PDE operators `fpOperator` and
`fpOperator1D` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Part 1 — Homogeneous fixed-point-to-PDE bridge**: existence and uniqueness of `C²` periodic
  probability-density solutions to `fpOperator = 0` from `existsUnique_selfConsistMap`.
* **Part 2 — Spatial `v₀ = 0` fixed-point-to-PDE bridge**: existence and `L^∞(ℝ²; L¹(𝕋))`
  uniqueness of stationary `fpOperator 0 = 0` solutions from `existsUnique_spatialSelfConsistMap`.
* **Part 3 — Gâteaux linearisations around `ρ₀ = 1/(2π)` at `h = 0`**: exact directional
  derivatives of `fpOperator` and `fpOperator1D`, decoupling onto `homogRefOperator` and
  `homogRefOperator1D`.

Concrete non-vacuity witnesses for Parts 1–3 are included at the end of this file. Gâteaux
linearisations around the stationary branch `ρ_h` at `h ≠ 0` (`eq:Lh-operator`, `eq:Lh-spatial`)
and their witnesses are provided in `BranchPDEBridges.lean` and `SpatialBranchPDEBridges.lean`.

## Main declarations

* `Papers.«arxiv-2603.18185».existsUnique_homogStationaryPDE`,
  `Papers.«arxiv-2603.18185».selfConsistFun_fpOperator_zero_of_fixedPoint`,
  `Papers.«arxiv-2603.18185».selfConsistFun_fpOperator_zero_full_disk`:
  homogeneous stationary PDE bridges.
* `Papers.«arxiv-2603.18185».existsUnique_spatialStationaryPDE_v0`,
  `Papers.«arxiv-2603.18185».existsUnique_spatialStationaryPDE_v0_disk`,
  `Papers.«arxiv-2603.18185».existsUnique_spatialStationaryPDE_v0_unitSquare`:
  spatial `v₀ = 0` stationary PDE bridges.
* `Papers.«arxiv-2603.18185».hasDerivAt_fpOperator_uniform`,
  `Papers.«arxiv-2603.18185».hasDerivAt_fpOperator_uniform_planeWave`,
  `Papers.«arxiv-2603.18185».fpOperator_uniform_linearised_zero_of_eigenpair`,
  `Papers.«arxiv-2603.18185».hasDerivAt_fpOperator1D_uniform`,
  `Papers.«arxiv-2603.18185».hasDerivAt_fpOperator1D_uniform_planeWave`,
  `Papers.«arxiv-2603.18185».fpOperator1D_uniform_linearised_zero_of_eigenpair`:
  2D and 1D Gâteaux linearisations at `h = 0`.
* `Papers.«arxiv-2603.18185».witness_homogStationaryPDE_full_disk`,
  `Papers.«arxiv-2603.18185».witness_spatialStationaryPDE_v0_disk`,
  `Papers.«arxiv-2603.18185».witness_fpOperator_uniform_linearised_zero`,
  `Papers.«arxiv-2603.18185».witness_fpOperator1D_uniform_linearised_zero`:
  intended-domain non-vacuity witnesses.

## Source correspondence

* `main_draft.tex` (`arXiv:2603.18185v1`), Sections 2.3, 3.1, and
  3.4.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter TauCeti
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosPDEBridges : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Shared circle, self-consistency, and Lp helpers -/

private theorem continuousMap_eq_of_toLp_eq {f g : C(AddCircle (2 * π), ℝ)}
    (h : ContinuousMap.toLp 1 (volume : Measure (AddCircle (2 * π))) ℝ f =
      ContinuousMap.toLp 1 (volume : Measure (AddCircle (2 * π))) ℝ g) : f = g := by
  have hf := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure (AddCircle (2 * π))) f
  have hg := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure (AddCircle (2 * π))) g
  have hae : (f : AddCircle (2 * π) → ℝ) =ᵐ[volume] (g : AddCircle (2 * π) → ℝ) := by
    filter_upwards [hf, hg] with θ h1 h2; rw [← h1, ← h2, h]
  exact ContinuousMap.coe_injective
    ((f.continuous.ae_eq_iff_eq (volume : Measure (AddCircle (2 * π))) g.continuous).mp hae)

private theorem integrable_of_toLp_eq {ρbar : C(AddCircle (2 * π), ℝ)} :
    Integrable (fun θ : AddCircle (2 * π) ↦ ρbar θ) volume :=
  ρbar.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem moments_eq_of_toLp_eq {ρbar : C(AddCircle (2 * π), ℝ)}
    {ρ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))}
    (h : ContinuousMap.toLp 1 (volume : Measure (AddCircle (2 * π))) ℝ ρbar = ρ) (k : ℤ) :
    cosMoment k ρbar = cosMoment k ρ ∧ sinMoment k ρbar = sinMoment k ρ := by
  have hae : (ρbar : AddCircle (2 * π) → ℝ) =ᵐ[volume] ρ := by
    have hcoe :=
      ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure (AddCircle (2 * π))) ρbar
    rw [h] at hcoe; exact hcoe.symm
  exact ⟨by rw [cosMoment_def, cosMoment_def]; exact integral_congr_ae (hae.mono fun θ hθ ↦ by
      dsimp only; rw [hθ]),
    by rw [sinMoment_def, sinMoment_def]; exact integral_congr_ae (hae.mono fun θ hθ ↦ by
      dsimp only; rw [hθ])⟩

private theorem toLp_mem_probDensity_of_continuous {ρtilde : C(AddCircle (2 * π), ℝ)}
    (h_nonneg : ∀ θ : AddCircle (2 * π), 0 ≤ ρtilde θ)
    (h_mass : ∫ θ : AddCircle (2 * π), ρtilde θ = 1) :
    ContinuousMap.toLp 1 (volume : Measure (AddCircle (2 * π))) ℝ ρtilde ∈ ProbDensity := by
  have hcoe :=
    ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure (AddCircle (2 * π))) ρtilde
  rw [probDensity_mem_iff]
  refine ⟨hcoe.mono fun θ hθ ↦ by rw [hθ]; exact h_nonneg θ, ?_⟩
  rw [integral_congr_ae hcoe, h_mass]

private theorem selfConsistKernel_Z_pos (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ) (rc rs : ℕ → ℝ) :
    0 < ∫ φ in (0 : ℝ)..(2 * π),
      selfConsistKernel Γ (homogPotential F h γ κ n a rc rs) φ :=
  intervalIntegral.integral_pos Real.two_pi_pos
    (continuous_selfConsistKernel F h γ κ Γ n a rc rs).continuousOn
    (fun φ _ ↦ (selfConsistKernel_pos F h γ κ Γ n a rc rs φ).le)
    ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le, selfConsistKernel_pos F h γ κ Γ n a rc rs 0⟩

private theorem hasDerivAt2_selfConsistProfile (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (rc rs : ℕ → ℝ) {g : ℝ → ℝ}
    (hg_eq : ∀ φ : ℝ, g φ =
      (∫ ψ in (0 : ℝ)..(2 * π), selfConsistKernel Γ (homogPotential F h γ κ n a rc rs) ψ)⁻¹ *
        selfConsistKernel Γ (homogPotential F h γ κ n a rc rs) φ) :
    ∃ g' g'' : ℝ → ℝ,
      (∀ φ : ℝ, HasDerivAt g (g' φ) φ) ∧ (∀ φ : ℝ, HasDerivAt g' (g'' φ) φ) := by
  let K := selfConsistKernel Γ (homogPotential F h γ κ n a rc rs)
  let Z := ∫ ψ in (0 : ℝ)..(2 * π), K ψ
  let b := homogDrift F h γ κ n a rc rs
  let b' := homogDriftDeriv h γ κ n a rc rs
  let c := Real.exp (-Γ⁻¹ * F * (2 * π)) - 1
  let g' : ℝ → ℝ := fun φ ↦ Z⁻¹ * (Γ⁻¹ * b φ * K φ + c)
  let g'' : ℝ → ℝ := fun φ ↦ Z⁻¹ * (Γ⁻¹ * (b' φ * K φ + b φ * (Γ⁻¹ * b φ * K φ + c)))
  have hK := hasDerivAt_selfConsistKernel F h γ κ Γ n a rc rs
  have hb := hasDerivAt_homogDrift F h γ κ n a rc rs
  exact ⟨g', g'', fun φ ↦ ((hK φ).const_mul Z⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall hg_eq),
    fun φ ↦ ((((hb φ).const_mul Γ⁻¹).mul (hK φ)).add_const c).const_mul Z⁻¹
      |>.congr_deriv (by ring)⟩

/-! ### Part 1: Homogeneous fixed-point-to-PDE bridge (`lem:uniqueness-homog` → `eq:FP`) -/

/-- Any fixed point `ρ ∈ L¹(AddCircle (2π))` of `selfConsistMap` produces a smooth, strictly
positive, unit-mass continuous representative `ρbar = selfConsistFun ... ρ` that matches `ρ` in
`L¹` and on all trigonometric moments, and is itself a pointwise fixed point of
`selfConsistFun`. -/
theorem selfConsistFun_fixedPoint_of_selfConsistMap (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (ρ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))))
    (hfix : selfConsistMap F h γ κ Γ n a ρ = ρ) :
    let ρbar := selfConsistFun F h γ κ Γ n a ρ
    ContinuousMap.toLp 1 volume ℝ ρbar = ρ ∧
      (∀ θ : AddCircle (2 * π), 0 < ρbar θ) ∧
      (∫ θ : AddCircle (2 * π), ρbar θ = 1) ∧
      (∀ k : ℤ, cosMoment k ρbar = cosMoment k ρ ∧ sinMoment k ρbar = sinMoment k ρ) ∧
      selfConsistFun F h γ κ Γ n a ρbar = ρbar := by
  dsimp only
  set ρbar := selfConsistFun F h γ κ Γ n a ρ
  have htoLp : ContinuousMap.toLp 1 volume ℝ ρbar = ρ := by
    simpa only [ρbar, selfConsistMap_def] using hfix
  let rc : ℕ → ℝ := fun k ↦ cosMoment k ρ
  let rs : ℕ → ℝ := fun k ↦ sinMoment k ρ
  have hZ_pos := selfConsistKernel_Z_pos F h γ κ Γ n a rc rs
  have hpos : ∀ θ : AddCircle (2 * π), 0 < ρbar θ := fun θ ↦ by
    induction θ using QuotientAddGroup.induction_on with | H x =>
    rw [selfConsistFun_coe]
    exact mul_pos (inv_pos.mpr hZ_pos) (selfConsistKernel_pos F h γ κ Γ n a rc rs x)
  have hmass : ∫ θ : AddCircle (2 * π), ρbar θ = 1 := by
    rw [← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
    simp_rw [ρbar, selfConsistFun_coe, intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ hZ_pos.ne'
  have hmom := moments_eq_of_toLp_eq htoLp
  have hself : selfConsistFun F h γ κ Γ n a ρbar = ρbar := by
    ext θ; induction θ using QuotientAddGroup.induction_on with | H x =>
    rw [selfConsistFun_coe, selfConsistFun_coe,
      show (fun k : ℕ ↦ cosMoment k ρbar) = rc from funext fun k ↦ (hmom k).1,
      show (fun k : ℕ ↦ sinMoment k ρbar) = rs from funext fun k ↦ (hmom k).2]
  exact ⟨htoLp, hpos, hmass, hmom, hself⟩

private theorem selfConsistFun_c2_and_fpOperator_zero (v₀ F h γ κ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ)
    (n : ℕ) (a : ℕ → ℝ) (Iop : (EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ) →
      EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (ρbar : C(AddCircle (2 * π), ℝ))
    (hself : selfConsistFun F h γ κ Γ n a ρbar = ρbar)
    (hmass : ∫ θ : AddCircle (2 * π), ρbar θ = 1)
    (hIop : ∀ x (φ : AddCircle (2 * π)),
      Iop (fun _ θ' ↦ ρbar θ') x φ = homogInteraction κ n a ρbar φ) :
    (∃ g' g'' : ℝ → ℝ,
      (∀ θ : ℝ, HasDerivAt (fun ψ : ℝ ↦ ρbar (ψ : AddCircle (2 * π))) (g' θ) θ) ∧
      (∀ θ : ℝ, HasDerivAt g' (g'' θ) θ)) ∧
    (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      fpOperator v₀ F h γ Γ Iop (fun _ _ θ' ↦ ρbar θ') t x θ = 0) := by
  let g : ℝ → ℝ := fun φ ↦ ρbar (φ : AddCircle (2 * π))
  have hg_eq : ∀ φ : ℝ, g φ = (∫ ψ in (0 : ℝ)..(2 * π), selfConsistKernel Γ
      (homogPotential F h γ κ n a (fun k ↦ cosMoment k ρbar) (fun k ↦ sinMoment k ρbar)) ψ)⁻¹ *
      selfConsistKernel Γ
        (homogPotential F h γ κ n a (fun k ↦ cosMoment k ρbar) (fun k ↦ sinMoment k ρbar)) φ :=
    fun φ ↦ by
      dsimp only [g]
      rw [← selfConsistFun_coe]
      exact congrArg (fun f : C(AddCircle (2 * π), ℝ) ↦ f (φ : AddCircle (2 * π))) hself.symm
  obtain ⟨g', g'', hg_der, hg'_der⟩ :=
    hasDerivAt2_selfConsistProfile F h γ κ Γ n a _ _ hg_eq
  have hg_per : Function.Periodic g (2 * π) := fun φ ↦ by
    dsimp only [g]; rw [AddCircle.coe_add_period (2 * π) φ]
  have hg_mass : ∫ φ in (0 : ℝ)..(2 * π), g φ = 1 := by
    rw [← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add] at hmass; exact hmass
  exact ⟨⟨g', g'', hg_der, hg'_der⟩, (fpOperator_homog_iff_self_consist v₀ F h γ κ hΓ n a Iop g g'
    g'' hg_per hg_der hg'_der hg_mass ρbar (fun _ ↦ rfl) hIop).mpr hg_eq⟩

/-- A fixed point of `selfConsistMap` yields a classical solution `selfConsistFun ... ρ` to the
full homogeneous nonlinear Fokker–Planck PDE `fpOperator = 0` (`lem:uniqueness-homog` → `eq:FP`). -/
theorem selfConsistFun_fpOperator_zero_of_fixedPoint (v₀ F h γ κ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ)
    (n : ℕ) (a : ℕ → ℝ) (ρ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))))
    (hfix : selfConsistMap F h γ κ Γ n a ρ = ρ)
    (Iop : (EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ) →
      EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (hIop : ∀ x (φ : AddCircle (2 * π)),
      Iop (fun _ θ' ↦ selfConsistFun F h γ κ Γ n a ρ θ') x φ =
        homogInteraction κ n a (selfConsistFun F h γ κ Γ n a ρ) φ) :
    ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      fpOperator v₀ F h γ Γ Iop (fun _ _ θ' ↦ selfConsistFun F h γ κ Γ n a ρ θ') t x θ = 0 := by
  obtain ⟨_, _, hmass, _, hself⟩ := selfConsistFun_fixedPoint_of_selfConsistMap F h γ κ Γ n a ρ hfix
  exact (selfConsistFun_c2_and_fpOperator_zero v₀ F h γ κ hΓ n a Iop _ hself hmass hIop).2

/-- Specialization of `selfConsistFun_fpOperator_zero_of_fixedPoint` to any unnormalised
multichromatic kernel `K` with constant spatial integral `∫ x', K x x' = κ`. -/
theorem selfConsistFun_fpOperator_zero_of_kernel (v₀ F h γ κ R : ℝ) {Γ : ℝ} (hΓ : 0 < Γ)
    (n : ℕ) (a : ℕ → ℝ) (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK : ∀ x, ∫ x', K x x' = κ)
    (ρ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))))
    (hfix : selfConsistMap F h γ κ Γ n a ρ = ρ) :
    ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      fpOperator v₀ F h γ Γ (multichromaticInteraction .unnormalised R n a K)
        (fun _ _ θ' ↦ selfConsistFun F h γ κ Γ n a ρ θ') t x θ = 0 := by
  refine selfConsistFun_fpOperator_zero_of_fixedPoint v₀ F h γ κ hΓ n a ρ hfix
    (multichromaticInteraction .unnormalised R n a K) fun x φ ↦ ?_
  rw [multichromaticInteraction_def, normalisationFactor_def, inv_one, one_mul]
  exact homogInteraction_factor K x κ (hK x) n a _ integrable_of_toLp_eq φ

private theorem alignmentInteraction_full_homog_of_mass {R : ℝ} (hR : 0 < R)
    (g : AddCircle (2 * π) → ℝ) (hg_mass : ∫ θ : AddCircle (2 * π), g θ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) (φ : AddCircle (2 * π)) :
    alignmentInteraction .full R (fun _ θ' ↦ g θ') x φ =
      homogInteraction 1 1 (fun _ ↦ 1) g φ := by
  have hg_int := MeasureTheory.integrable_of_integral_eq_one hg_mass
  have hcos_int : Integrable (fun θ' : AddCircle (2 * π) ↦ circleCos 1 θ' * g θ') :=
    hg_int.bdd_mul (circleCos 1).continuous.aestronglyMeasurable
      (Eventually.of_forall fun θ' ↦ by rw [Real.norm_eq_abs]; exact abs_circleCos_le_one 1 θ')
  have hsin_int : Integrable (fun θ' : AddCircle (2 * π) ↦ circleSin 1 θ' * g θ') :=
    hg_int.bdd_mul (circleSin 1).continuous.aestronglyMeasurable
      (Eventually.of_forall fun θ' ↦ by rw [Real.norm_eq_abs]; exact abs_circleSin_le_one 1 θ')
  have hinner : ∫ θ' : AddCircle (2 * π), circleSin 1 (φ - θ') * g θ' =
      homogInteraction 1 1 (fun _ ↦ 1) g φ := by
    have hcongr : (fun θ' : AddCircle (2 * π) ↦ circleSin 1 (φ - θ') * g θ') =
        fun θ' ↦ circleSin 1 φ * (circleCos 1 θ' * g θ') -
          circleCos 1 φ * (circleSin 1 θ' * g θ') := by
      ext θ'; rw [circleSin_sub]; ring
    rw [hcongr, integral_sub (hcos_int.const_mul _) (hsin_int.const_mul _),
      integral_const_mul, integral_const_mul]
    simp only [homogInteraction_def, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      one_mul, cosMoment_def, sinMoment_def]
  rw [alignmentInteraction_def, interactionNumerator_def, normalisationFactor_def]
  simp_rw [hinner]
  have hnum : (∫ _ in Metric.closedBall x R, homogInteraction 1 1 (fun _ ↦ 1) g φ) =
      homogInteraction 1 1 (fun _ ↦ 1) g φ * ∫ _ in Metric.closedBall x R, (1 : ℝ) := by
    rw [← integral_const_mul]; simp only [mul_one]
  rw [hnum, mul_div_assoc, kappa_full_homog x hR g hg_mass, mul_one]

/-- Specialization of `selfConsistFun_fpOperator_zero_of_fixedPoint` to the fully normalised
monochromatic disk interaction `alignmentInteraction .full R` (`0 < R`, `κ = 1, n = 1, a ≡ 1`). -/
theorem selfConsistFun_fpOperator_zero_full_disk (v₀ F h γ : ℝ) {R Γ : ℝ} (hR : 0 < R)
    (hΓ : 0 < Γ) (ρ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))))
    (hfix : selfConsistMap F h γ 1 Γ 1 (fun _ ↦ 1) ρ = ρ) :
    ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      fpOperator v₀ F h γ Γ (alignmentInteraction .full R)
        (fun _ _ θ' ↦ selfConsistFun F h γ 1 Γ 1 (fun _ ↦ 1) ρ θ') t x θ = 0 := by
  obtain ⟨_, _, hmass, _, _⟩ :=
    selfConsistFun_fixedPoint_of_selfConsistMap F h γ 1 Γ 1 (fun _ ↦ 1) ρ hfix
  exact selfConsistFun_fpOperator_zero_of_fixedPoint v₀ F h γ 1 hΓ 1 (fun _ ↦ 1) ρ hfix
    (alignmentInteraction .full R) fun x φ ↦ alignmentInteraction_full_homog_of_mass hR _ hmass x φ

/-- Existence and uniqueness of a `C²` periodic probability-density stationary solution to the
full homogeneous nonlinear Fokker–Planck PDE `fpOperator = 0` for sufficiently large diffusion `Γ`
(`lem:uniqueness-homog` → `eq:FP`). -/
theorem existsUnique_homogStationaryPDE (v₀ F h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (Iop : (EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ) →
      EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (hIop : ∀ (g : AddCircle (2 * π) → ℝ), (∀ θ, 0 ≤ g θ) →
      (∫ θ : AddCircle (2 * π), g θ = 1) →
      ∀ x φ, Iop (fun _ θ' ↦ g θ') x φ = homogInteraction κ n a g φ) :
    ∃ Γ₀ > 0, ∀ Γ > Γ₀, ∃! ρbar : C(AddCircle (2 * π), ℝ),
      (∀ θ, 0 ≤ ρbar θ) ∧ (∫ θ : AddCircle (2 * π), ρbar θ = 1) ∧
      (∃ g' g'' : ℝ → ℝ,
        (∀ θ : ℝ, HasDerivAt (fun ψ : ℝ ↦ ρbar (ψ : AddCircle (2 * π))) (g' θ) θ) ∧
        (∀ θ : ℝ, HasDerivAt g' (g'' θ) θ)) ∧
      (∀ t x θ, fpOperator v₀ F h γ Γ Iop (fun _ _ θ' ↦ ρbar θ') t x θ = 0) := by
  obtain ⟨Γ₀, hΓ₀, huniq⟩ := existsUnique_selfConsistMap F h γ κ n a
  refine ⟨Γ₀, hΓ₀, fun Γ hΓ ↦ ?_⟩
  have hΓ_pos : 0 < Γ := hΓ₀.trans hΓ
  obtain ⟨ρ, hρ_fix, hρ_uniq⟩ := huniq Γ hΓ
  set ρbar := selfConsistFun F h γ κ Γ n a ρ.1
  obtain ⟨hρbar_toLp, hρbar_pos, hρbar_mass, _, hρbar_self⟩ :=
    selfConsistFun_fixedPoint_of_selfConsistMap F h γ κ Γ n a ρ.1 hρ_fix
  have hρbar_nonneg : ∀ θ, 0 ≤ ρbar θ := fun θ ↦ (hρbar_pos θ).le
  obtain ⟨hc2, hfp⟩ := selfConsistFun_c2_and_fpOperator_zero v₀ F h γ κ hΓ_pos n a Iop ρbar
    hρbar_self hρbar_mass (hIop ρbar hρbar_nonneg hρbar_mass)
  refine ⟨ρbar, ⟨hρbar_nonneg, hρbar_mass, hc2, hfp⟩, ?_⟩
  rintro ρtilde ⟨ht_nonneg, ht_mass, ⟨g', g'', hg', hg''⟩, ht_fp⟩
  let g : ℝ → ℝ := fun θ ↦ ρtilde (θ : AddCircle (2 * π))
  have hg_per : Function.Periodic g (2 * π) := fun θ ↦ by
    dsimp only [g]; rw [AddCircle.coe_add_period (2 * π) θ]
  have hg_mass : ∫ θ in (0 : ℝ)..(2 * π), g θ = 1 := by
    have hm := ht_mass; rwa [← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add] at hm
  have hsc := (fpOperator_homog_iff_self_consist v₀ F h γ κ hΓ_pos n a Iop g g' g''
    hg_per hg' hg'' hg_mass ρtilde (fun _ ↦ rfl) (hIop ρtilde ht_nonneg ht_mass)).mp ht_fp
  let σ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))) := ContinuousMap.toLp 1 volume ℝ ρtilde
  have hσ_mem : σ ∈ ProbDensity := toLp_mem_probDensity_of_continuous ht_nonneg ht_mass
  have hσ_fix : selfConsistMap F h γ κ Γ n a σ = σ := by
    rw [selfConsistMap_def]
    congr 1; ext θ; induction θ using QuotientAddGroup.induction_on with | H x =>
    rw [selfConsistFun_coe,
      show (fun k : ℕ ↦ cosMoment k (⇑σ)) = fun k : ℕ ↦ cosMoment k ρtilde from
        funext fun k ↦ (moments_eq_of_toLp_eq (rfl : σ = σ) k).1.symm,
      show (fun k : ℕ ↦ sinMoment k (⇑σ)) = fun k : ℕ ↦ sinMoment k ρtilde from
        funext fun k ↦ (moments_eq_of_toLp_eq (rfl : σ = σ) k).2.symm]
    exact (hsc x).symm
  exact continuousMap_eq_of_toLp_eq (by
    calc ContinuousMap.toLp 1 volume ℝ ρtilde = σ := rfl
      _ = ρ.1 := congrArg Subtype.val (hρ_uniq ⟨σ, hσ_mem⟩ hσ_fix)
      _ = ContinuousMap.toLp 1 volume ℝ ρbar := hρbar_toLp.symm)

/-! ### Part 2: Spatial `v₀ = 0` fixed-point-to-PDE bridge (`eq:self-consist-full`) -/

private theorem spatial_convolved_eq_of_ae_toLp
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) {ρ : SpatialLInfL1}
    {ρ_fun : EuclideanSpace ℝ (Fin 2) → C(AddCircle (2 * π), ℝ)}
    (hae : ∀ᵐ x, ContinuousMap.toLp 1 volume ℝ (ρ_fun x) = ρ x) (k : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    convolvedCosMoment K (fun y θ ↦ ρ_fun y θ) k x = convolvedCosMoment K (fun y θ ↦ ρ y θ) k x ∧
      convolvedSinMoment K (fun y θ ↦ ρ_fun y θ) k x =
        convolvedSinMoment K (fun y θ ↦ ρ y θ) k x :=
  ⟨integral_congr_ae (hae.mono fun x' hx' ↦ by
      dsimp only; rw [(moments_eq_of_toLp_eq hx' k).1]),
   integral_congr_ae (hae.mono fun x' hx' ↦ by
      dsimp only; rw [(moments_eq_of_toLp_eq hx' k).2])⟩

private theorem spatial_integrable_moments_of_ae_toLp
    {K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK_int : ∀ x, Integrable (K x)) {ρ : SpatialLInfL1}
    {ρ_fun : EuclideanSpace ℝ (Fin 2) → C(AddCircle (2 * π), ℝ)}
    (hae : ∀ᵐ x, ContinuousMap.toLp 1 volume ℝ (ρ_fun x) = ρ x) (n : ℕ) :
    (∀ x, ∀ k ∈ Finset.Icc 1 n, Integrable (fun x' ↦ K x x' * cosMoment k (ρ_fun x'))) ∧
      (∀ x, ∀ k ∈ Finset.Icc 1 n, Integrable (fun x' ↦ K x x' * sinMoment k (ρ_fun x'))) :=
  ⟨fun x k _ ↦ (integrable_kernel_mul_cosMoment K hK_int ρ k x).congr
      (hae.mono fun x' hx' ↦ by dsimp only; rw [(moments_eq_of_toLp_eq hx' k).1]),
   fun x k _ ↦ (integrable_kernel_mul_sinMoment K hK_int ρ k x).congr
      (hae.mono fun x' hx' ↦ by dsimp only; rw [(moments_eq_of_toLp_eq hx' k).2])⟩

/-- Any fixed point `ρ ∈ SpatialLInfL1` of `spatialSelfConsistMap` produces a slicewise smooth,
strictly positive, unit-mass profile `ρbar x = spatialSelfConsistFun ... x` matching `ρ` a.e. in
`L¹(𝕋)`, matching all convolved moments everywhere, and solving the self-consistency map
everywhere. -/
theorem spatialSelfConsistFun_fixedPoint_of_spatialSelfConsistMap (F h γ Γ : ℝ) (n : ℕ)
    (a : ℕ → ℝ) (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (ρ : SpatialLInfL1)
    (hfix : spatialSelfConsistMap F h γ Γ n a K hK_meas ρ = ρ) :
    let ρbar := spatialSelfConsistFun F h γ Γ n a K (fun y φ ↦ ρ y φ)
    (∀ᵐ x, ContinuousMap.toLp 1 volume ℝ (ρbar x) = ρ x) ∧
      (∀ x (θ : AddCircle (2 * π)), 0 < ρbar x θ) ∧
      (∀ x, ∫ θ : AddCircle (2 * π), ρbar x θ = 1) ∧
      (∀ (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)),
        convolvedCosMoment K (fun y θ ↦ ρbar y θ) k x =
          convolvedCosMoment K (fun y θ ↦ ρ y θ) k x ∧
        convolvedSinMoment K (fun y θ ↦ ρbar y θ) k x =
          convolvedSinMoment K (fun y θ ↦ ρ y θ) k x) ∧
      (∀ x, spatialSelfConsistFun F h γ Γ n a K (fun y θ ↦ ρbar y θ) x = ρbar x) := by
  dsimp only
  set ρbar := spatialSelfConsistFun F h γ Γ n a K (fun y φ ↦ ρ y φ)
  have hae_toLp : ∀ᵐ x, ContinuousMap.toLp 1 volume ℝ (ρbar x) = ρ x := by
    filter_upwards [spatialSelfConsistMap_ae_eq F h γ Γ n a K hK_meas ρ] with x hx
    rw [hfix, spatialSelfConsistSlice_def] at hx; exact hx.symm
  have hZ (x : EuclideanSpace ℝ (Fin 2)) := selfConsistKernel_Z_pos F h γ 1 Γ n a
    (fun k ↦ convolvedCosMoment K (fun y φ ↦ ρ y φ) k x)
    (fun k ↦ convolvedSinMoment K (fun y φ ↦ ρ y φ) k x)
  have hpos : ∀ x (θ : AddCircle (2 * π)), 0 < ρbar x θ := fun x θ ↦ by
    induction θ using QuotientAddGroup.induction_on with | H t =>
    rw [spatialSelfConsistFun_coe, spatialPotential_eq_homogPotential]
    exact mul_pos (inv_pos.mpr (hZ x)) (selfConsistKernel_pos F h γ 1 Γ n a _ _ t)
  have hmass : ∀ x, ∫ θ : AddCircle (2 * π), ρbar x θ = 1 := fun x ↦ by
    rw [← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
    simp_rw [ρbar, spatialSelfConsistFun_coe, spatialPotential_eq_homogPotential,
      intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ (hZ x).ne'
  have hconv := spatial_convolved_eq_of_ae_toLp K hae_toLp
  have hself :
      ∀ x, spatialSelfConsistFun F h γ Γ n a K (fun y θ ↦ ρbar y θ) x = ρbar x := fun x ↦ by
    ext θ; induction θ using QuotientAddGroup.induction_on with | H t =>
    rw [spatialSelfConsistFun_coe, spatialSelfConsistFun_coe, show
        spatialPotential F h γ n a K (fun y φ ↦ ρbar y φ) x =
        spatialPotential F h γ n a K (fun y φ ↦ ρ y φ) x from by
      ext φ; simp only [spatialPotential_def]; congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [(hconv k x).1, (hconv k x).2]]
  exact ⟨hae_toLp, hpos, hmass, hconv, hself⟩

private theorem spatialSelfConsist_fpOperator_zero_of_eq (R F h γ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ)
    (n : ℕ) (a : ℕ → ℝ) (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρbar : EuclideanSpace ℝ (Fin 2) → C(AddCircle (2 * π), ℝ))
    (hmass : ∀ x, ∫ θ : AddCircle (2 * π), ρbar x θ = 1)
    (hself : ∀ x, spatialSelfConsistFun F h γ Γ n a K (fun y θ ↦ ρbar y θ) x = ρbar x)
    (hC : ∀ x, ∀ k ∈ Finset.Icc 1 n, Integrable (fun x' ↦ K x x' * cosMoment k (ρbar x')))
    (hS : ∀ x, ∀ k ∈ Finset.Icc 1 n, Integrable (fun x' ↦ K x x' * sinMoment k (ρbar x'))) :
    ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      fpOperator 0 F h γ Γ (multichromaticInteraction .unnormalised R n a K)
        (fun _ y φ ↦ ρbar y φ) t x θ = 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x φ ↦ ρbar x (φ : AddCircle (2 * π))
  have hg_eq : ∀ x φ, g x φ = (∫ ψ in (0 : ℝ)..(2 * π), selfConsistKernel Γ
      (spatialPotential F h γ n a K (fun y φ' ↦ ρbar y φ') x) ψ)⁻¹ *
      selfConsistKernel Γ (spatialPotential F h γ n a K (fun y φ' ↦ ρbar y φ') x) φ :=
    fun x φ ↦ by dsimp only [g]; rw [← hself x, spatialSelfConsistFun_coe]
  choose g' g'' hg_der hg'_der using fun x ↦ hasDerivAt2_selfConsistProfile F h γ 1 Γ n a
    (fun k ↦ convolvedCosMoment K (fun y φ' ↦ ρbar y φ') k x)
    (fun k ↦ convolvedSinMoment K (fun y φ' ↦ ρbar y φ') k x)
    (by intro φ; simpa only [← spatialPotential_eq_homogPotential] using hg_eq x φ)
  exact (stationary_fp_v0_iff_self_consist_full R F h γ hΓ n a K (fun y φ ↦ ρbar y φ)
    g g' g'' (fun _ _ ↦ rfl) hg_der hg'_der hmass hC hS).mpr hg_eq

/-- A fixed point `ρ ∈ SpatialLInfL1` of `spatialSelfConsistMap` yields a classical solution
`spatialSelfConsistFun ... ρ` to the stationary `v₀ = 0` Fokker–Planck PDE `fpOperator 0 = 0`
(`eq:self-consist-full` → `eq:stat-v0`). -/
theorem spatialSelfConsistFun_fpOperator_zero_of_fixedPoint (R F h γ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ)
    (n : ℕ) (a : ℕ → ℝ) (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK_int : ∀ x, Integrable (K x)) (ρ : SpatialLInfL1)
    (hfix : spatialSelfConsistMap F h γ Γ n a K hK_meas ρ = ρ) :
    ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      fpOperator 0 F h γ Γ (multichromaticInteraction .unnormalised R n a K)
        (fun _ y φ ↦ spatialSelfConsistFun F h γ Γ n a K (fun z ψ ↦ ρ z ψ) y φ) t x θ = 0 := by
  obtain ⟨hae_toLp, _, hmass, _, hself⟩ :=
    spatialSelfConsistFun_fixedPoint_of_spatialSelfConsistMap F h γ Γ n a K hK_meas ρ hfix
  obtain ⟨hC, hS⟩ := spatial_integrable_moments_of_ae_toLp hK_int hae_toLp n
  exact spatialSelfConsist_fpOperator_zero_of_eq R F h γ hΓ n a K _ hmass hself hC hS

/-- Existence and `L^∞(ℝ²; L¹(𝕋))` uniqueness of stationary `v₀ = 0` Fokker–Planck PDE solutions
for sufficiently large diffusion `Γ` (`eq:self-consist-full` → `eq:stat-v0`). -/
theorem existsUnique_spatialStationaryPDE_v0 (R F h γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) {κ : ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK_int : ∀ x, Integrable (K x)) (hK_bound : ∀ x, ∫ x', |K x x'| ≤ κ) :
    ∃ Γ₀ > 0, ∀ Γ > Γ₀,
      ∃ ρ : SpatialProbDensity,
        spatialSelfConsistMap F h γ Γ n a K hK_meas ρ.1 = ρ.1 ∧
        (∀ ρ' : SpatialProbDensity,
          spatialSelfConsistMap F h γ Γ n a K hK_meas ρ'.1 = ρ'.1 → ρ' = ρ) ∧
        let ρbar : EuclideanSpace ℝ (Fin 2) → C(AddCircle (2 * π), ℝ) :=
          spatialSelfConsistFun F h γ Γ n a K (fun y φ ↦ ρ.1 y φ)
        (∀ᵐ x, ContinuousMap.toLp 1 volume ℝ (ρbar x) = ρ.1 x) ∧
        (∀ x θ, 0 < ρbar x θ) ∧
        (∀ x, ∫ θ : AddCircle (2 * π), ρbar x θ = 1) ∧
        (∀ t x θ, fpOperator 0 F h γ Γ (multichromaticInteraction .unnormalised R n a K)
          (fun _ y φ ↦ ρbar y φ) t x θ = 0) ∧
        (∀ ρtilde : EuclideanSpace ℝ (Fin 2) → C(AddCircle (2 * π), ℝ),
          AEStronglyMeasurable
            (fun x ↦ ContinuousMap.toLp 1 (volume : Measure (AddCircle (2 * π))) ℝ (ρtilde x))
            volume →
          (∀ x θ, 0 ≤ ρtilde x θ) →
          (∀ x, ∫ θ : AddCircle (2 * π), ρtilde x θ = 1) →
          (∃ g' g'' : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
            (∀ x θ, HasDerivAt (fun ψ : ℝ ↦ ρtilde x (ψ : AddCircle (2 * π))) (g' x θ) θ) ∧
            (∀ x θ, HasDerivAt (g' x) (g'' x θ) θ)) →
          (∀ t x θ, fpOperator 0 F h γ Γ (multichromaticInteraction .unnormalised R n a K)
            (fun _ y φ ↦ ρtilde y φ) t x θ = 0) →
          ∀ᵐ x, ρtilde x = ρbar x) := by
  obtain ⟨Γ₀, hΓ₀, huniq⟩ := existsUnique_spatialSelfConsistMap F h γ n a K hK_meas hK_int hK_bound
  refine ⟨Γ₀, hΓ₀, fun Γ hΓ ↦ ?_⟩
  have hΓ_pos : 0 < Γ := hΓ₀.trans hΓ
  obtain ⟨ρ, hρ_fix, hρ_uniq⟩ := huniq Γ hΓ
  set ρbar := spatialSelfConsistFun F h γ Γ n a K (fun y φ ↦ ρ.1 y φ)
  obtain ⟨hae_toLp, hpos, hmass, _, _⟩ :=
    spatialSelfConsistFun_fixedPoint_of_spatialSelfConsistMap F h γ Γ n a K hK_meas ρ.1 hρ_fix
  refine ⟨ρ, hρ_fix, hρ_uniq, hae_toLp, hpos, hmass,
    spatialSelfConsistFun_fpOperator_zero_of_fixedPoint R F h γ hΓ_pos n a K hK_meas hK_int ρ.1
      hρ_fix, ?_⟩
  intro ρtilde h_meas ht_nonneg ht_mass ⟨g', g'', hg', hg''⟩ ht_fp
  let σ_fn := fun x ↦ ContinuousMap.toLp 1 (volume : Measure (AddCircle (2 * π))) ℝ (ρtilde x)
  have hσ_mem : ∀ x, σ_fn x ∈ ProbDensity := fun x ↦
    toLp_mem_probDensity_of_continuous (ht_nonneg x) (ht_mass x)
  have hσ_norm : ∀ x, ‖σ_fn x‖ = 1 := fun x ↦ by
    rw [norm_lp_one_eq_integral_abs,
      integral_congr_ae ((hσ_mem x).1.mono fun _ hθ ↦ abs_of_nonneg hθ), (hσ_mem x).2]
  have hσ_memLp : MemLp σ_fn ⊤ volume :=
    memLp_top_of_bound h_meas 1 (Eventually.of_forall fun x ↦ (hσ_norm x).le)
  let σ : SpatialLInfL1 := hσ_memLp.toLp σ_fn
  have hσ_ae : ∀ᵐ x, σ x = σ_fn x := hσ_memLp.coeFn_toLp
  have hae_symm : ∀ᵐ x, ContinuousMap.toLp 1 volume ℝ (ρtilde x) = σ x :=
    hσ_ae.mono fun _ hx ↦ hx.symm
  obtain ⟨hC, hS⟩ := spatial_integrable_moments_of_ae_toLp hK_int hae_symm n
  have hsc := (stationary_fp_v0_iff_self_consist_full R F h γ hΓ_pos n a K
    (fun y φ ↦ ρtilde y φ) (fun x φ ↦ ρtilde x (φ : AddCircle (2 * π))) g' g''
    (fun _ _ ↦ rfl) hg' hg'' ht_mass hC hS).mp ht_fp
  have hconv_eq := spatial_convolved_eq_of_ae_toLp K hae_symm
  have hself_σ : ∀ x, spatialSelfConsistFun F h γ Γ n a K (fun y θ ↦ σ y θ) x = ρtilde x :=
    fun x ↦ by
      ext θ; induction θ using QuotientAddGroup.induction_on with | H t =>
      rw [spatialSelfConsistFun_coe, show spatialPotential F h γ n a K (fun y φ ↦ σ y φ) x =
          spatialPotential F h γ n a K (fun y φ ↦ ρtilde y φ) x from by
        ext φ; simp only [spatialPotential_def]; congr 2
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [(hconv_eq k x).1, (hconv_eq k x).2]]
      exact (hsc x t).symm
  have hσ_fix : spatialSelfConsistMap F h γ Γ n a K hK_meas σ = σ := by
    refine Lp.ext ?_
    filter_upwards [spatialSelfConsistMap_ae_eq F h γ Γ n a K hK_meas σ, hσ_ae] with x h1 h2
    rw [h1, spatialSelfConsistSlice_def, hself_σ x, h2]
  have hσ_val : σ = ρ.1 :=
    congrArg Subtype.val (hρ_uniq ⟨σ, hσ_ae.mono fun _ hx ↦ by rw [hx]; exact hσ_mem _⟩ hσ_fix)
  filter_upwards [hσ_ae, hae_toLp] with x hxσ hxbar
  exact continuousMap_eq_of_toLp_eq (by
    calc ContinuousMap.toLp 1 volume ℝ (ρtilde x) = σ x := hxσ.symm
      _ = ρ.1 x := by rw [hσ_val]
      _ = ContinuousMap.toLp 1 volume ℝ (ρbar x) := hxbar.symm)

/-- Disk-kernel specialization (`K = diskKernel R`, `0 ≤ R`) of
`existsUnique_spatialStationaryPDE_v0`. -/
theorem existsUnique_spatialStationaryPDE_v0_disk (R F h γ : ℝ) (hR : 0 ≤ R) (n : ℕ)
    (a : ℕ → ℝ) :
    ∃ Γ₀ > 0, ∀ Γ > Γ₀,
      ∃ ρ : SpatialProbDensity,
        spatialSelfConsistMap F h γ Γ n a (diskKernel R) (aestronglyMeasurable_diskKernel R) ρ.1 =
          ρ.1 ∧
        (∀ ρ' : SpatialProbDensity,
          spatialSelfConsistMap F h γ Γ n a (diskKernel R)
            (aestronglyMeasurable_diskKernel R) ρ'.1 = ρ'.1 → ρ' = ρ) ∧
        let ρbar : EuclideanSpace ℝ (Fin 2) → C(AddCircle (2 * π), ℝ) :=
          spatialSelfConsistFun F h γ Γ n a (diskKernel R) (fun y φ ↦ ρ.1 y φ)
        (∀ᵐ x, ContinuousMap.toLp 1 volume ℝ (ρbar x) = ρ.1 x) ∧
        (∀ x θ, 0 < ρbar x θ) ∧
        (∀ x, ∫ θ : AddCircle (2 * π), ρbar x θ = 1) ∧
        (∀ t x θ, fpOperator 0 F h γ Γ
          (multichromaticInteraction .unnormalised R n a (diskKernel R))
          (fun _ y φ ↦ ρbar y φ) t x θ = 0) := by
  obtain ⟨Γ₀, hΓ₀, hex⟩ := existsUnique_spatialStationaryPDE_v0 R F h γ n a (diskKernel R)
    (aestronglyMeasurable_diskKernel R) (integrable_diskKernel R) (integral_abs_diskKernel_le hR)
  exact ⟨Γ₀, hΓ₀, fun Γ hΓ ↦ by
    obtain ⟨ρ, h1, h2, h3, h4, h5, h6, _⟩ := hex Γ hΓ; exact ⟨ρ, h1, h2, h3, h4, h5, h6⟩⟩

/-- Unit-square bounded-kernel specialization (`K` supported on `unitSquare`, `|K| ≤ M`) of
`existsUnique_spatialStationaryPDE_v0`. -/
theorem existsUnique_spatialStationaryPDE_v0_unitSquare (R F h γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK_slice : ∀ x, AEStronglyMeasurable (K x) volume)
    {M : ℝ} (hK_bdd : ∀ x x', |K x x'| ≤ M)
    (hK_supp : ∀ x x', x' ∉ unitSquare → K x x' = 0) :
    ∃ Γ₀ > 0, ∀ Γ > Γ₀,
      ∃ ρ : SpatialProbDensity,
        spatialSelfConsistMap F h γ Γ n a K hK_meas ρ.1 = ρ.1 ∧
        (∀ ρ' : SpatialProbDensity,
          spatialSelfConsistMap F h γ Γ n a K hK_meas ρ'.1 = ρ'.1 → ρ' = ρ) ∧
        let ρbar : EuclideanSpace ℝ (Fin 2) → C(AddCircle (2 * π), ℝ) :=
          spatialSelfConsistFun F h γ Γ n a K (fun y φ ↦ ρ.1 y φ)
        (∀ᵐ x, ContinuousMap.toLp 1 volume ℝ (ρbar x) = ρ.1 x) ∧
        (∀ x θ, 0 < ρbar x θ) ∧
        (∀ x, ∫ θ : AddCircle (2 * π), ρbar x θ = 1) ∧
        (∀ t x θ, fpOperator 0 F h γ Γ (multichromaticInteraction .unnormalised R n a K)
          (fun _ y φ ↦ ρbar y φ) t x θ = 0) := by
  obtain ⟨Γ₀, hΓ₀, hex⟩ := existsUnique_spatialStationaryPDE_v0 R F h γ n a K hK_meas
    (integrable_of_bounded_unitSquare K hK_slice hK_bdd hK_supp)
    (integral_abs_le_of_bounded_unitSquare K hK_slice hK_bdd hK_supp)
  exact ⟨Γ₀, hΓ₀, fun Γ hΓ ↦ by
    obtain ⟨ρ, h1, h2, h3, h4, h5, h6, _⟩ := hex Γ hΓ; exact ⟨ρ, h1, h2, h3, h4, h5, h6⟩⟩

/-! ### Part 3: Gâteaux linearisations around `ρ₀ = 1/(2π)` at `h = 0` (`eq:linearised-h0`) -/

private theorem continuous_integral_circle_gen {X E : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : X → AddCircle (2 * π) → E} (hG : Continuous (Function.uncurry G)) :
    Continuous (fun x : X ↦ ∫ θ' : AddCircle (2 * π), G x θ') := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨s, hs_comp, hs_mem⟩ := exists_compact_mem_nhds x₀
  obtain ⟨M, hM⟩ := (hs_comp.prod isCompact_univ).exists_bound_of_continuousOn hG.continuousOn
  exact MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ M)
    (Eventually.of_forall fun x ↦
      (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.mono hs_mem fun x hx ↦
      Eventually.of_forall fun θ' ↦ hM (x, θ') ⟨hx, Set.mem_univ _⟩)
    (integrable_const M)
    (Eventually.of_forall fun _ ↦ (hG.comp (continuous_id.prodMk continuous_const)).continuousAt)

private theorem hasDerivAt_setIntegral_closedBall {X : Type*} [NormedAddCommGroup X]
    [ProperSpace X] [MeasureSpace X] [BorelSpace X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)]
    {η η_θ : X → AddCircle (2 * π) → ℝ} (hη_cont : Continuous (Function.uncurry η))
    (hη_θ_cont : Continuous (Function.uncurry η_θ))
    (hθ_der : ∀ y (φ : ℝ),
      HasDerivAt (fun ψ : ℝ ↦ η y (ψ : AddCircle (2 * π))) (η_θ y (φ : AddCircle (2 * π))) φ)
    (x : X) (R θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ ∫ y in Metric.closedBall x R, η y (φ : AddCircle (2 * π)))
      (∫ y in Metric.closedBall x R, η_θ y (θ : AddCircle (2 * π))) θ := by
  let μ : Measure X := (volume : Measure X).restrict (Metric.closedBall x R)
  have hmk : Continuous (fun φ : ℝ ↦ (φ : AddCircle (2 * π))) := AddCircle.continuous_mk' (2 * π)
  have hc_η : Continuous (fun p : X × ℝ ↦ η p.1 (p.2 : AddCircle (2 * π))) :=
    hη_cont.comp (continuous_fst.prodMk (hmk.comp continuous_snd))
  have hc_θ : Continuous (fun p : X × ℝ ↦ η_θ p.1 (p.2 : AddCircle (2 * π))) :=
    hη_θ_cont.comp (continuous_fst.prodMk (hmk.comp continuous_snd))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x R).prod (isCompact_closedBall θ 1))
    |>.exists_bound_of_continuousOn hc_θ.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun (φ : ℝ) (y : X) ↦ η y (φ : AddCircle (2 * π)))
    (F' := fun (φ : ℝ) (y : X) ↦ η_θ y (φ : AddCircle (2 * π)))
    (Metric.closedBall_mem_nhds θ zero_lt_one)
    (Eventually.of_forall fun φ ↦
      (hc_η.comp (continuous_id.prodMk (continuous_const (y := φ)))).aestronglyMeasurable)
    ((hc_η.comp (continuous_id.prodMk (continuous_const (y :=
      θ)))).continuousOn.integrableOn_compact
      (isCompact_closedBall x R))
    (hc_θ.comp (continuous_id.prodMk (continuous_const (y := θ)))).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_closedBall fun y hy φ hφ ↦ hM (y, φ) ⟨hy, hφ⟩)
    (integrableOn_const (isCompact_closedBall x R).measure_lt_top.ne)
    (Eventually.of_forall fun y φ _ ↦ hθ_der y φ)).2

private theorem integral_circleSin_sub_mul_eq {g : AddCircle (2 * π) → ℝ}
    (hg : Integrable g (volume : Measure (AddCircle (2 * π)))) (φ : ℝ) :
    (∫ θ' : AddCircle (2 * π), circleSin 1 ((φ : AddCircle (2 * π)) - θ') * g θ') =
      Real.sin φ * cosMoment 1 g - Real.cos φ * sinMoment 1 g := by
  have hcos_int : Integrable (fun θ' : AddCircle (2 * π) ↦ circleCos 1 θ' * g θ') :=
    hg.bdd_mul (circleCos 1).continuous.aestronglyMeasurable
      (Eventually.of_forall fun θ' ↦ by rw [Real.norm_eq_abs]; exact abs_circleCos_le_one 1 θ')
  have hsin_int : Integrable (fun θ' : AddCircle (2 * π) ↦ circleSin 1 θ' * g θ') :=
    hg.bdd_mul (circleSin 1).continuous.aestronglyMeasurable
      (Eventually.of_forall fun θ' ↦ by rw [Real.norm_eq_abs]; exact abs_circleSin_le_one 1 θ')
  have hcongr : (fun θ' : AddCircle (2 * π) ↦
        circleSin 1 ((φ : AddCircle (2 * π)) - θ') * g θ') =
      fun θ' ↦ Real.sin φ * (circleCos 1 θ' * g θ') - Real.cos φ * (circleSin 1 θ' * g θ') := by
    ext θ'; rw [circleSin_sub, circleSin_coe, circleCos_coe, Int.cast_one, one_mul]; ring
  rw [hcongr, integral_sub (hcos_int.const_mul _) (hsin_int.const_mul _),
    integral_const_mul, integral_const_mul, cosMoment_def, sinMoment_def]

private theorem setIntegral_circleSin_eq {X : Type*} [NormedAddCommGroup X]
    [ProperSpace X] [MeasureSpace X] [BorelSpace X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)]
    {η : X → AddCircle (2 * π) → ℝ} (hη_cont : Continuous (Function.uncurry η)) (x : X) (R φ : ℝ) :
    (∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
        circleSin 1 ((φ : AddCircle (2 * π)) - θ') * η x' θ') =
      (∫ x' in Metric.closedBall x R, cosMoment 1 (η x')) * Real.sin φ -
        (∫ x' in Metric.closedBall x R, sinMoment 1 (η x')) * Real.cos φ := by
  have hη_int (x' : X) : Integrable (fun θ' : AddCircle (2 * π) ↦ η x' θ') :=
    (hη_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi1 : IntegrableOn (fun x' : X ↦ cosMoment 1 (η x')) (Metric.closedBall x R) := by
    simpa only [cosMoment_def] using (continuous_integral_circle_gen
      (((circleCos 1).continuous.comp continuous_snd).mul hη_cont)).continuousOn
      |>.integrableOn_compact (isCompact_closedBall x R)
  have hi2 : IntegrableOn (fun x' : X ↦ sinMoment 1 (η x')) (Metric.closedBall x R) := by
    simpa only [sinMoment_def] using (continuous_integral_circle_gen
      (((circleSin 1).continuous.comp continuous_snd).mul hη_cont)).continuousOn
      |>.integrableOn_compact (isCompact_closedBall x R)
  simp_rw [integral_circleSin_sub_mul_eq (hη_int _) φ]
  rw [integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
  ring

private theorem closedBall_num_uniform_eq {X : Type*} [NormedAddCommGroup X]
    [ProperSpace X] [MeasureSpace X] [BorelSpace X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)]
    {η : X → AddCircle (2 * π) → ℝ} (hη_cont : Continuous (Function.uncurry η))
    (x : X) (R ε φ : ℝ) :
    (∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
        circleSin 1 ((φ : AddCircle (2 * π)) - θ') * (uniformDensity + ε * η x' θ')) =
      ε * ((∫ x' in Metric.closedBall x R, cosMoment 1 (η x')) * Real.sin φ -
        (∫ x' in Metric.closedBall x R, sinMoment 1 (η x')) * Real.cos φ) := by
  have hunif : Integrable (fun θ' : AddCircle (2 * π) ↦
      circleSin 1 ((φ : AddCircle (2 * π)) - θ') * uniformDensity) :=
    (((circleSin 1).continuous.comp (continuous_const.sub continuous_id)).mul_const
      uniformDensity).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcongr : (fun x' : X ↦ ∫ θ' : AddCircle (2 * π),
        circleSin 1 ((φ : AddCircle (2 * π)) - θ') * (uniformDensity + ε * η x' θ')) =
      fun x' ↦ ε * ∫ θ' : AddCircle (2 * π),
        circleSin 1 ((φ : AddCircle (2 * π)) - θ') * η x' θ' := by
    ext x'
    have hη_int : Integrable (fun θ' : AddCircle (2 * π) ↦ η x' θ') :=
      (hη_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsin_int : Integrable (fun θ' : AddCircle (2 * π) ↦
        circleSin 1 ((φ : AddCircle (2 * π)) - θ') * η x' θ') := hη_int.bdd_mul
      ((circleSin 1).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_circleSin_le_one 1 _)
    have hmul : (fun θ' : AddCircle (2 * π) ↦
          circleSin 1 ((φ : AddCircle (2 * π)) - θ') * (uniformDensity + ε * η x' θ')) =
        fun θ' ↦ circleSin 1 ((φ : AddCircle (2 * π)) - θ') * uniformDensity +
          ε * (circleSin 1 ((φ : AddCircle (2 * π)) - θ') * η x' θ') := funext fun _ ↦ by ring
    rw [hmul, integral_add hunif (hsin_int.const_mul ε), integral_const_mul,
      integral_mul_const, integral_circleSin_sub_left 1 _, zero_mul, zero_add]
  rw [hcongr, integral_const_mul, setIntegral_circleSin_eq hη_cont x R φ]

private theorem hasDerivAt_flux_uniform (F γ : ℝ) {d₀ θ : ℝ} (hd₀ : d₀ ≠ 0) {d₁ N ηx : ℝ → ℝ}
    (hd₁ : DifferentiableAt ℝ d₁ θ) {N' ηθx : ℝ} (hN : HasDerivAt N N' θ)
    (hηx : HasDerivAt ηx ηθx θ) :
    HasDerivAt (fun ε : ℝ ↦ deriv (fun φ : ℝ ↦
        (F - 0 * Real.sin φ - γ * ((ε * N φ) / (d₀ + ε * d₁ φ))) *
          (uniformDensity + ε * ηx φ)) θ)
      (F * ηθx - γ * uniformDensity * (N' / d₀)) 0 := by
  let d₁' := deriv d₁ θ
  let G : ℝ → ℝ := fun ε ↦
    (-γ * (((ε * N') * (d₀ + ε * d₁ θ) - (ε * N θ) * (ε * d₁')) / (d₀ + ε * d₁ θ) ^ 2)) *
        (uniformDensity + ε * ηx θ) +
      (F - γ * ((ε * N θ) / (d₀ + ε * d₁ θ))) * (ε * ηθx)
  have hev_ne : ∀ᶠ ε : ℝ in 𝓝 0, d₀ + ε * d₁ θ ≠ 0 :=
    (by fun_prop : ContinuousAt (fun ε : ℝ ↦ d₀ + ε * d₁ θ) 0).eventually_ne (by simpa using hd₀)
  have hev_eq : (fun ε : ℝ ↦ deriv (fun φ : ℝ ↦
        (F - 0 * Real.sin φ - γ * ((ε * N φ) / (d₀ + ε * d₁ φ))) *
          (uniformDensity + ε * ηx φ)) θ) =ᶠ[𝓝 0] G := by
    filter_upwards [hev_ne] with ε hε
    have hI := (hN.const_mul ε).div ((hd₁.hasDerivAt.const_mul ε).const_add d₀) hε
    have hpre : HasDerivAt (fun φ : ℝ ↦ F - 0 * Real.sin φ - γ * ((ε * N φ) / (d₀ + ε * d₁ φ)))
        (-γ * (((ε * N') * (d₀ + ε * d₁ θ) - (ε * N θ) * (ε * d₁')) / (d₀ + ε * d₁ θ) ^ 2)) θ := by
      rw [show (fun φ : ℝ ↦ F - 0 * Real.sin φ - γ * ((ε * N φ) / (d₀ + ε * d₁ φ))) =
          fun φ ↦ F - γ * ((ε * N φ) / (d₀ + ε * d₁ φ)) from funext fun _ ↦ by ring]
      exact ((hI.const_mul γ).const_sub F).congr_deriv (by ring)
    exact (hpre.mul ((hηx.const_mul ε).const_add uniformDensity)).deriv.trans
      (by simp only [zero_mul, sub_zero, G])
  have hden0 : HasDerivAt (fun ε : ℝ ↦ d₀ + ε * d₁ θ) (d₁ θ) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const (d₁ θ)).const_add d₀ |>.congr_deriv (by ring)
  have hnum_der : HasDerivAt (fun ε : ℝ ↦ (ε * N') * (d₀ + ε * d₁ θ) - (ε * N θ) * (ε * d₁'))
      (N' * d₀) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const N').mul hden0 |>.sub
      (((hasDerivAt_id' (0 : ℝ)).mul_const (N θ)).mul
        ((hasDerivAt_id' (0 : ℝ)).mul_const d₁'))).congr_deriv (by ring)
  have hquot1 : HasDerivAt
      (fun ε : ℝ ↦ ((ε * N') * (d₀ + ε * d₁ θ) - (ε * N θ) * (ε * d₁')) / (d₀ + ε * d₁ θ) ^ 2)
      (N' / d₀) 0 := by
    refine (hnum_der.div (hden0.pow 2) (by simpa using pow_ne_zero 2 hd₀)).congr_deriv ?_
    simp only [Pi.pow_apply, zero_mul, mul_zero, add_zero, sub_zero]; field_simp [hd₀]
  have hquot2 : HasDerivAt (fun ε : ℝ ↦ F - γ * ((ε * N θ) / (d₀ + ε * d₁ θ)))
      (-γ * (N θ / d₀)) 0 := by
    refine ((((hasDerivAt_id' (0 : ℝ)).mul_const (N θ)).div hden0
      (by simpa using hd₀)).const_mul γ |>.const_sub F).congr_deriv ?_
    simp only [zero_mul, add_zero, sub_zero]; field_simp [hd₀]
  have hG : HasDerivAt G (F * ηθx - γ * uniformDensity * (N' / d₀)) 0 := by
    refine (((hquot1.const_mul (-γ)).mul
      (((hasDerivAt_id' (0 : ℝ)).mul_const (ηx θ)).const_add uniformDensity)).add
      (hquot2.mul ((hasDerivAt_id' (0 : ℝ)).mul_const ηθx))).congr_deriv ?_
    simp only [zero_mul, add_zero, sub_zero, zero_div, mul_zero]; ring
  exact hG.congr_of_eventuallyEq hev_eq

private def normDenom {X : Type*} [PseudoMetricSpace X] [MeasureSpace X]
    (norm : AlignmentNormalisation) (R : ℝ) (ρ : X → AddCircle (2 * π) → ℝ) (x : X)
    (φ : AddCircle (2 * π)) : ℝ :=
  match norm with
  | .full => ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), ρ x' θ'
  | .unnormalised => 1
  | .partialTheta => ∫ θ' : AddCircle (2 * π), ρ x θ'
  | .partialX => ∫ x' in Metric.closedBall x R, ρ x' φ

private theorem hasDerivAt_fpOperator_uniform_aux {X : Type*} [NormedAddCommGroup X]
    [ProperSpace X] [MeasureSpace X] [BorelSpace X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)]
    (norm : AlignmentNormalisation) {R F γ Γ d₀ t θ : ℝ} (hd₀ : 0 < d₀)
    (x : X) (η η_θ : ℝ → X → AddCircle (2 * π) → ℝ)
    (hη_cont : Continuous (Function.uncurry (η t)))
    (hη_θ_cont : Continuous (Function.uncurry (η_θ t)))
    (ht_diff : DifferentiableAt ℝ (fun s ↦ η s x (θ : AddCircle (2 * π))) t)
    (hθ_der : ∀ y (φ : ℝ),
      HasDerivAt (fun ψ : ℝ ↦ η t y (ψ : AddCircle (2 * π))) (η_θ t y (φ : AddCircle (2 * π))) φ)
    (hθ_der2 : DifferentiableAt ℝ (fun φ : ℝ ↦ η_θ t x (φ : AddCircle (2 * π))) θ)
    (adv : (ℝ → X → AddCircle (2 * π) → ℝ) → ℝ) {adv' : ℝ}
    (hadv : ∀ ε : ℝ, adv (fun s y ψ ↦ uniformDensity + ε * η s y ψ) = ε * adv')
    (alignInt linAlign : (X → AddCircle (2 * π) → ℝ) → X → AddCircle (2 * π) → ℝ)
    (hlin_norm : ∀ φ : ℝ, linAlign (η t) x (φ : AddCircle (2 * π)) =
      ((∫ x' in Metric.closedBall x R, cosMoment 1 (η t x')) * Real.sin φ -
        (∫ x' in Metric.closedBall x R, sinMoment 1 (η t x')) * Real.cos φ) / d₀)
    (hI_num : ∀ ε φ : ℝ, alignInt (fun y ψ ↦ uniformDensity +
      ε * η t y ψ) x (φ : AddCircle (2 * π)) =
      (∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
        circleSin 1 ((φ : AddCircle (2 * π)) - θ') * (uniformDensity + ε * η t x' θ')) /
      normDenom norm R (fun y ψ ↦ uniformDensity + ε * η t y ψ) x (φ : AddCircle (2 * π)))
    (hd₀_eq : normDenom norm R (fun _ _ ↦ uniformDensity) x 0 = d₀) :
    HasDerivAt
      (fun ε : ℝ ↦ deriv (fun s ↦ (fun s y ψ ↦ uniformDensity + ε * η s y ψ) s x
          (θ : AddCircle (2 * π))) t + adv (fun s y ψ ↦ uniformDensity + ε * η s y ψ) +
        deriv (fun φ : ℝ ↦ (F - 0 * Real.sin φ -
          γ * alignInt (fun y ψ ↦ uniformDensity + ε * η t y ψ) x (φ : AddCircle (2 * π))) *
            (uniformDensity + ε * η t x (φ : AddCircle (2 * π)))) θ -
        Γ * deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦
          uniformDensity + ε * η t x (ψ : AddCircle (2 * π))) φ) θ)
      (deriv (fun s ↦ η s x (θ : AddCircle (2 * π))) t + adv' +
        F * η_θ t x (θ : AddCircle (2 * π)) -
        γ * uniformDensity * deriv (fun φ : ℝ ↦ linAlign (η t) x (φ : AddCircle (2 * π))) θ -
        Γ * deriv (fun φ : ℝ ↦ η_θ t x (φ : AddCircle (2 * π))) θ) 0 := by
  let C₁ := ∫ x' in Metric.closedBall x R, cosMoment 1 (η t x')
  let C₂ := ∫ x' in Metric.closedBall x R, sinMoment 1 (η t x')
  let N : ℝ → ℝ := fun φ ↦ C₁ * Real.sin φ - C₂ * Real.cos φ
  let N' : ℝ := C₁ * Real.cos θ + C₂ * Real.sin θ
  let d₁ : ℝ → ℝ := fun φ ↦ match norm with
    | .full => ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), η t x' θ'
    | .unnormalised => 0
    | .partialTheta => ∫ θ' : AddCircle (2 * π), η t x θ'
    | .partialX => ∫ x' in Metric.closedBall x R, η t x' (φ : AddCircle (2 * π))
  have hN_der : HasDerivAt N N' θ := (((Real.hasDerivAt_sin θ).const_mul C₁).sub
    ((Real.hasDerivAt_cos θ).const_mul C₂)).congr_deriv (by dsimp only [N']; ring)
  have hd₁_diff : DifferentiableAt ℝ d₁ θ := by
    cases norm <;> first | exact differentiableAt_const _ |
      exact (hasDerivAt_setIntegral_closedBall hη_cont hη_θ_cont hθ_der x R θ).differentiableAt
  have hlin : deriv (fun φ : ℝ ↦ linAlign (η t) x (φ : AddCircle (2 * π))) θ = N' / d₀ := by
    rw [show (fun φ : ℝ ↦ linAlign (η t) x (φ : AddCircle (2 * π))) = fun φ : ℝ ↦ N φ / d₀ from
      funext hlin_norm]
    exact (hN_der.div_const d₀).deriv
  have hη_int (y : X) : Integrable (fun θ' : AddCircle (2 * π) ↦ η t y θ') :=
    (hη_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI (ε φ : ℝ) : alignInt (fun y ψ ↦ uniformDensity + ε * η t y ψ) x (φ : AddCircle (2 * π)) =
      (ε * N φ) / (d₀ + ε * d₁ φ) := by
    rw [hI_num ε φ, closedBall_num_uniform_eq hη_cont x R ε φ]
    congr 1; rw [← hd₀_eq]
    cases norm <;> dsimp only [normDenom, d₁]
    · have hinner : (fun x' : X ↦ ∫ θ' : AddCircle (2 * π), uniformDensity + ε * η t x' θ') =
          fun x' ↦ (1 : ℝ) + ε * ∫ θ' : AddCircle (2 * π), η t x' θ' := funext fun x' ↦ by
        rw [integral_add (integrable_const _) ((hη_int x').const_mul ε), integral_const_mul,
          integral_uniformDensity_circle]
      simp only [integral_uniformDensity_circle]
      rw [hinner, integral_add (integrableOn_const (isCompact_closedBall x R).measure_lt_top.ne)
        (((continuous_integral_circle_gen hη_cont).continuousOn.integrableOn_compact
          (isCompact_closedBall x R)).const_mul ε), integral_const_mul]
    · simp
    · rw [integral_add (integrable_const _) ((hη_int x).const_mul ε), integral_const_mul]
    · have hη_phi : IntegrableOn (fun x' : X ↦ η t x' (φ : AddCircle (2 * π)))
          (Metric.closedBall x R) :=
        (hη_cont.comp (continuous_id.prodMk
          (continuous_const (y := (φ : AddCircle (2 * π)))))).continuousOn.integrableOn_compact
          (isCompact_closedBall x R)
      rw [integral_add (integrableOn_const (isCompact_closedBall x R).measure_lt_top.ne)
        (hη_phi.const_mul ε), integral_const_mul]
  have hdt (ε : ℝ) : deriv (fun s ↦ uniformDensity + ε * η s x (θ : AddCircle (2 * π))) t =
      ε * deriv (fun s ↦ η s x (θ : AddCircle (2 * π))) t :=
    ((ht_diff.hasDerivAt.const_mul ε).const_add uniformDensity).deriv
  have hd2 (ε : ℝ) :
      deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ uniformDensity + ε * η t x (ψ : AddCircle (2 * π))) φ)
          θ = ε * deriv (fun φ : ℝ ↦ η_θ t x (φ : AddCircle (2 * π))) θ := by
    rw [show (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ uniformDensity +
      ε * η t x (ψ : AddCircle (2 * π))) φ) =
        fun φ : ℝ ↦ ε * η_θ t x (φ : AddCircle (2 * π)) from funext fun φ ↦
      (((hθ_der x φ).const_mul ε).const_add uniformDensity).deriv,
        (hθ_der2.hasDerivAt.const_mul ε).deriv]
  have hdt_der : HasDerivAt
      (fun ε : ℝ ↦ deriv (fun s ↦ uniformDensity + ε * η s x (θ : AddCircle (2 * π))) t)
      (deriv (fun s ↦ η s x (θ : AddCircle (2 * π))) t) 0 := by
    simp_rw [hdt]
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (deriv (fun s ↦ η s x (θ : AddCircle (2 * π))) t)
  have hadv_der : HasDerivAt (fun ε : ℝ ↦ adv (fun s y ψ ↦ uniformDensity +
    ε * η s y ψ)) adv' 0 := by
    simp_rw [hadv]; simpa using (hasDerivAt_id' (0 : ℝ)).mul_const adv'
  have hd2_der : HasDerivAt (fun ε : ℝ ↦ Γ * deriv (fun φ : ℝ ↦
        deriv (fun ψ : ℝ ↦ uniformDensity + ε * η t x (ψ : AddCircle (2 * π))) φ) θ)
      (Γ * deriv (fun φ : ℝ ↦ η_θ t x (φ : AddCircle (2 * π))) θ) 0 := by
    simp_rw [hd2]
    exact (((hasDerivAt_id' (0 : ℝ)).mul_const
      (deriv (fun φ : ℝ ↦ η_θ t x (φ : AddCircle (2 * π))) θ)).const_mul Γ).congr_deriv (by ring)
  simp_rw [hI]
  rw [hlin]
  exact (((hdt_der.add hadv_der).add
    (hasDerivAt_flux_uniform F γ hd₀.ne' hd₁_diff hN_der (hθ_der x θ))).sub hd2_der).congr_deriv
    (by ring)

/-- Gâteaux directional derivative of the 2D nonlinear Fokker–Planck PDE operator `fpOperator`
around the uniform density `ρ₀ = 1 / (2π)` at `h = 0` across all four `AlignmentNormalisation`
variants (`eq:linearised-h0`). -/
theorem hasDerivAt_fpOperator_uniform (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R)
    (v₀ F γ Γ : ℝ) (η η_θ : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (hη_cont : Continuous (Function.uncurry (η t)))
    (hη_θ_cont : Continuous (Function.uncurry (η_θ t)))
    (ht_diff : DifferentiableAt ℝ (fun s ↦ η s x (θ : AddCircle (2 * π))) t)
    (hx_diff : DifferentiableAt ℝ (fun y ↦ η t y (θ : AddCircle (2 * π))) x)
    (hθ_der : ∀ y (φ : ℝ),
      HasDerivAt (fun ψ : ℝ ↦ η t y (ψ : AddCircle (2 * π)))
        (η_θ t y (φ : AddCircle (2 * π))) φ)
    (hθ_der2 : DifferentiableAt ℝ (fun φ : ℝ ↦ η_θ t x (φ : AddCircle (2 * π))) θ) :
    HasDerivAt
      (fun ε : ℝ ↦ fpOperator v₀ F 0 γ Γ (alignmentInteraction norm R)
        (fun s y ψ ↦ uniformDensity + ε * η s y ψ) t x θ)
      (deriv (fun s ↦ η s x (θ : AddCircle (2 * π))) t
        + fderiv ℝ (fun y ↦ η t y (θ : AddCircle (2 * π))) x (posDrift v₀ θ)
        + F * η_θ t x (θ : AddCircle (2 * π))
        - γ * uniformDensity *
            deriv (fun φ : ℝ ↦ linearisedAlignment norm R (η t) x (φ : AddCircle (2 * π))) θ
        - Γ * deriv (fun φ : ℝ ↦ η_θ t x (φ : AddCircle (2 * π))) θ) 0 := by
  have hadv (ε : ℝ) :
      fderiv ℝ (fun y ↦ uniformDensity + ε * η t y (θ : AddCircle (2 * π))) x (posDrift v₀ θ) =
        ε * fderiv ℝ (fun y ↦ η t y (θ : AddCircle (2 * π))) x (posDrift v₀ θ) := by
    rw [show (fun y ↦ uniformDensity + ε * η t y (θ : AddCircle (2 * π))) =
        fun y ↦ uniformDensity + (ε • fun y' ↦ η t y' (θ : AddCircle (2 * π))) y from rfl,
      ((hx_diff.hasFDerivAt.const_smul ε).const_add uniformDensity).fderiv]
    simp [smul_eq_mul]
  have hlin (φ : ℝ) : linearisedAlignment norm R (η t) x (φ : AddCircle (2 * π)) =
      ((∫ x' in Metric.closedBall x R, cosMoment 1 (η t x')) * Real.sin φ -
        (∫ x' in Metric.closedBall x R, sinMoment 1 (η t x')) * Real.cos φ) /
      normalisationFactor norm R (fun _ _ ↦ uniformDensity) x 0 := by
    rw [linearisedAlignment_def, interactionNumerator_def, setIntegral_circleSin_eq hη_cont x R φ,
      normalisationFactor_uniform norm hR x _, normalisationFactor_uniform norm hR x 0]
  have hd0 : normDenom norm R (fun _ _ ↦ uniformDensity) x 0 =
      normalisationFactor norm R (fun _ _ ↦ uniformDensity) x 0 := by
    cases norm <;> simp [normDenom, normalisationFactor_def]
  simp_rw [fpOperator_def]
  exact hasDerivAt_fpOperator_uniform_aux norm (normalisationFactor_uniform_pos norm hR x 0)
    x η η_θ hη_cont hη_θ_cont ht_diff hθ_der hθ_der2
    (fun ρ ↦ fderiv ℝ (fun y ↦ ρ t y (θ : AddCircle (2 * π))) x (posDrift v₀ θ)) hadv
    (alignmentInteraction norm R) (linearisedAlignment norm R) hlin
    (fun ε φ ↦ by
      rw [alignmentInteraction_def, interactionNumerator_def, normalisationFactor_def]
      cases norm <;> rfl)
    hd0

private theorem differentiableAt_closedBall_circleSin_C {X : Type*} [NormedAddCommGroup X]
    [ProperSpace X] [MeasureSpace X] [BorelSpace X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)]
    {η₀ : X → AddCircle (2 * π) → ℂ} (hη₀_cont : Continuous (Function.uncurry η₀))
    (c : ℂ) (x : X) (R θ : ℝ) :
    DifferentiableAt ℝ (fun φ : ℝ ↦ c * ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
      (circleSin 1 ((φ : AddCircle (2 * π)) - θ') : ℂ) * η₀ x' θ') θ := by
  have hη₀_int (y : X) : Integrable (fun θ' : AddCircle (2 * π) ↦ η₀ y θ') :=
    (hη₀_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinner (φ : ℝ) (y : X) :
      (∫ θ' : AddCircle (2 * π), (circleSin 1 ((φ : AddCircle (2 * π)) - θ') : ℂ) * η₀ y θ') =
        (Real.sin φ : ℂ) * (∫ θ' : AddCircle (2 * π), (circleCos 1 θ' : ℂ) * η₀ y θ') -
          (Real.cos φ : ℂ) * (∫ θ' : AddCircle (2 * π), (circleSin 1 θ' : ℂ) * η₀ y θ') := by
    have hc_int : Integrable (fun θ' : AddCircle (2 * π) ↦ (circleCos 1 θ' : ℂ) * η₀ y θ') :=
      (hη₀_int y).bdd_mul
        (Complex.continuous_ofReal.comp (circleCos 1).continuous).aestronglyMeasurable
        (Eventually.of_forall fun θ' ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_circleCos_le_one 1 θ')
    have hs_int : Integrable (fun θ' : AddCircle (2 * π) ↦ (circleSin 1 θ' : ℂ) * η₀ y θ') :=
      (hη₀_int y).bdd_mul
        (Complex.continuous_ofReal.comp (circleSin 1).continuous).aestronglyMeasurable
        (Eventually.of_forall fun θ' ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_circleSin_le_one 1 θ')
    have hcon : (fun θ' : AddCircle (2 * π) ↦
          (circleSin 1 ((φ : AddCircle (2 * π)) - θ') : ℂ) * η₀ y θ') =
        fun θ' ↦ (Real.sin φ : ℂ) * ((circleCos 1 θ' : ℂ) * η₀ y θ') -
          (Real.cos φ : ℂ) * ((circleSin 1 θ' : ℂ) * η₀ y θ') := by
      ext θ'; rw [circleSin_sub, circleSin_coe, circleCos_coe, Int.cast_one,
        one_mul]; push_cast; ring
    rw [hcon, integral_sub (hc_int.const_mul _) (hs_int.const_mul _), integral_const_mul,
      integral_const_mul]
  have hi_c : IntegrableOn (fun y : X ↦
      ∫ θ' : AddCircle (2 * π), (circleCos 1 θ' : ℂ) * η₀ y θ') (Metric.closedBall x R) :=
    (continuous_integral_circle_gen
      (((Complex.continuous_ofReal.comp (circleCos 1).continuous).comp continuous_snd).mul
        hη₀_cont)).continuousOn.integrableOn_compact (isCompact_closedBall x R)
  have hi_s : IntegrableOn (fun y : X ↦
      ∫ θ' : AddCircle (2 * π), (circleSin 1 θ' : ℂ) * η₀ y θ') (Metric.closedBall x R) :=
    (continuous_integral_circle_gen
      (((Complex.continuous_ofReal.comp (circleSin 1).continuous).comp continuous_snd).mul
        hη₀_cont)).continuousOn.integrableOn_compact (isCompact_closedBall x R)
  let A₁ := c * ∫ y in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
    (circleCos 1 θ' : ℂ) * η₀ y θ'
  let A₂ := c * ∫ y in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
    (circleSin 1 θ' : ℂ) * η₀ y θ'
  have heq : (fun φ : ℝ ↦ c * ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
        (circleSin 1 ((φ : AddCircle (2 * π)) - θ') : ℂ) * η₀ x' θ') =
      fun φ ↦ A₁ * (Real.sin φ : ℂ) - A₂ * (Real.cos φ : ℂ) := by
    ext φ; simp_rw [hinner φ]
    rw [integral_sub (hi_c.const_mul _) (hi_s.const_mul _), integral_const_mul, integral_const_mul]
    dsimp only [A₁, A₂]; ring
  rw [heq]
  exact (((Real.hasDerivAt_sin θ).ofReal_comp.const_mul A₁).sub
    ((Real.hasDerivAt_cos θ).ofReal_comp.const_mul A₂)).differentiableAt

private theorem closedBall_circleSin_re_eq {X : Type*} [NormedAddCommGroup X]
    [ProperSpace X] [MeasureSpace X] [BorelSpace X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)]
    {η₀ : X → AddCircle (2 * π) → ℂ} (hη₀_cont : Continuous (Function.uncurry η₀))
    (c : ℂ) (d₀ : ℝ) (x : X) (R φ₀ : ℝ) :
    (∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
        circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') * (c * η₀ x' θ').re) / d₀ =
      (c * ((d₀⁻¹ : ℝ) : ℂ) * ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
        (circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) * η₀ x' θ').re := by
  have hinner_int (x' : X) : Integrable (fun θ' : AddCircle (2 * π) ↦
      (circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) * (c * η₀ x' θ')) :=
    (((Complex.continuous_ofReal.comp ((circleSin 1).continuous.comp
      (continuous_const.sub continuous_id))).mul
      ((hη₀_cont.comp (continuous_const.prodMk continuous_id)).const_mul
        _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinner_re (x' : X) : (∫ θ' : AddCircle (2 * π),
        circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') * (c * η₀ x' θ').re) =
      (∫ θ' : AddCircle (2 * π), (circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) *
        (c * η₀ x' θ')).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hinner_int x')]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Complex.mul_re])
  have hG_cont : Continuous (Function.uncurry fun (x' : X) (θ' : AddCircle (2 * π)) ↦
      (circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) * (c * η₀ x' θ')) := by
    change Continuous fun p : X × AddCircle (2 * π) ↦
      (circleSin 1 ((φ₀ : AddCircle (2 * π)) - p.2) : ℂ) * (c * η₀ p.1 p.2)
    exact (Complex.continuous_ofReal.comp ((circleSin 1).continuous.comp
      (continuous_const.sub continuous_snd))).mul (continuous_const.mul hη₀_cont)
  have houter_re := Complex.reCLM.integral_comp_comm ((continuous_integral_circle_gen
    hG_cont).continuousOn.integrableOn_compact (μ := (volume : Measure X))
      (isCompact_closedBall x R))
  have hpull : (∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
        (circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) * (c * η₀ x' θ')) =
      c * ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
        (circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) * η₀ x' θ' := by
    have h1 (x' : X) : (∫ θ' : AddCircle (2 * π),
          (circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) * (c * η₀ x' θ')) =
        c * ∫ θ' : AddCircle (2 * π),
          (circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) * η₀ x' θ' := by
      rw [← integral_const_mul]; congr 1; ext θ'; ring
    simp_rw [h1, integral_const_mul]
  simp_rw [hinner_re, ← Complex.reCLM_apply]
  rw [houter_re, Complex.reCLM_apply, hpull, div_eq_inv_mul,
    show c * ((d₀⁻¹ : ℝ) : ℂ) * (∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
      (circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) * η₀ x' θ') =
      ((d₀⁻¹ : ℝ) : ℂ) * (c * ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
        (circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) * η₀ x' θ') by ring]
  simp [Complex.mul_re]

private theorem hasDerivAt_planeWave_uniform_gen {X : Type*} [NormedAddCommGroup X]
    [ProperSpace X] [MeasureSpace X] [BorelSpace X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)]
    (t : ℝ) (x : X) (θ R F γ Γ d₀ : ℝ) (phase : X → ℝ) (hphase : Continuous phase) (μ : ℂ)
    (φ : CircleSobolev 3 ℂ) (ψ : C(AddCircle (2 * π), ℂ)) (fpFun : ℝ → ℝ) (adv_r : ℝ) (adv_c : ℂ)
    (linAlign : (X → AddCircle (2 * π) → ℝ) → X → AddCircle (2 * π) → ℝ)
    (linAlignC : (X → AddCircle (2 * π) → ℂ) → X → AddCircle (2 * π) → ℂ)
    (hlin_eq : ∀ g (φ₀ : ℝ), linAlign g x (φ₀ : AddCircle (2 * π)) =
      (∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
        circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') * g x' θ') / d₀)
    (hlinC_eq : ∀ g (φ₀ : ℝ), linAlignC g x (φ₀ : AddCircle (2 * π)) =
      ((d₀ : ℂ))⁻¹ * ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
        (circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) * g x' θ')
    (hfp_of : let u := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
      let φ' := CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ
      let u' := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) φ'
      let η : ℝ → X → AddCircle (2 * π) → ℝ :=
        fun s y ψ₀ ↦ (Complex.exp (μ * s + Complex.I * (phase y : ℂ)) * u ψ₀).re
      let η_θ : ℝ → X → AddCircle (2 * π) → ℝ :=
        fun s y ψ₀ ↦ (Complex.exp (μ * s + Complex.I * (phase y : ℂ)) * u' ψ₀).re
      Continuous (Function.uncurry (η t)) → Continuous (Function.uncurry (η_θ t)) →
        DifferentiableAt ℝ (fun s ↦ η s x (θ : AddCircle (2 * π))) t →
        (∀ y (φ₀ : ℝ), HasDerivAt (fun ψ₀ : ℝ ↦ η t y (ψ₀ : AddCircle (2 * π)))
          (η_θ t y (φ₀ : AddCircle (2 * π))) φ₀) →
        DifferentiableAt ℝ (fun φ₀ : ℝ ↦ η_θ t x (φ₀ : AddCircle (2 * π))) θ →
        HasDerivAt fpFun
          (deriv (fun s ↦ η s x (θ : AddCircle (2 * π))) t + adv_r +
            F * η_θ t x (θ : AddCircle (2 * π)) -
            γ * uniformDensity * deriv (fun φ₀ : ℝ ↦ linAlign (η t) x (φ₀ : AddCircle (2 * π))) θ -
            Γ * deriv (fun φ₀ : ℝ ↦ η_θ t x (φ₀ : AddCircle (2 * π))) θ) 0)
    (hadv_eq : adv_r = -(Complex.exp (μ * t) * adv_c).re)
    (hψ_pde : let u := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
      let η₀ : X → AddCircle (2 * π) → ℂ :=
        fun y ψ₀ ↦ Complex.exp (Complex.I * (phase y : ℂ)) * u ψ₀
      adv_c + (Γ : ℂ) *
          deriv (fun φ₀ : ℝ ↦ deriv (fun ψ₀ : ℝ ↦ η₀ x (ψ₀ : AddCircle (2 * π))) φ₀) θ +
        (γ : ℂ) * (uniformDensity : ℂ) *
          deriv (fun φ₀ : ℝ ↦ linAlignC η₀ x (φ₀ : AddCircle (2 * π))) θ -
        (F : ℂ) * deriv (fun φ₀ : ℝ ↦ η₀ x (φ₀ : AddCircle (2 * π))) θ =
        Complex.exp (Complex.I * (phase x : ℂ)) * ψ (θ : AddCircle (2 * π))) :
    let u := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
    HasDerivAt fpFun
      ((μ * Complex.exp (μ * t + Complex.I * (phase x : ℂ)) * u (θ : AddCircle (2 * π)) -
        Complex.exp (μ * t + Complex.I * (phase x : ℂ)) * ψ (θ : AddCircle (2 * π))).re) 0 := by
  dsimp only at hfp_of hψ_pde ⊢
  let u := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
  let φ' := CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ
  let u' := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) φ'
  let φ'' := CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) φ'
  let u'' := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) φ''
  let η₀ : X → AddCircle (2 * π) → ℂ := fun y ψ₀ ↦ Complex.exp (Complex.I * (phase y : ℂ)) * u ψ₀
  let η : ℝ → X → AddCircle (2 * π) → ℝ :=
    fun s y ψ₀ ↦ (Complex.exp (μ * s + Complex.I * (phase y : ℂ)) * u ψ₀).re
  let η_θ : ℝ → X → AddCircle (2 * π) → ℝ :=
    fun s y ψ₀ ↦ (Complex.exp (μ * s + Complex.I * (phase y : ℂ)) * u' ψ₀).re
  have hη₀_cont : Continuous (Function.uncurry η₀) := by
    change Continuous fun p : X × AddCircle (2 * π) ↦
      Complex.exp (Complex.I * (phase p.1 : ℂ)) * u p.2
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (hphase.comp continuous_fst)))).mul
      (u.continuous.comp continuous_snd)
  have hcont_re (w : C(AddCircle (2 * π), ℂ)) :
      Continuous (Function.uncurry fun (y : X) (ψ₀ : AddCircle (2 * π)) ↦
        (Complex.exp (μ * t + Complex.I * (phase y : ℂ)) * w ψ₀).re) := by
    change Continuous fun p : X × AddCircle (2 * π) ↦
      (Complex.exp (μ * t + Complex.I * (phase p.1 : ℂ)) * w p.2).re
    exact Complex.continuous_re.comp ((Complex.continuous_exp.comp (continuous_const.add
      (continuous_const.mul (Complex.continuous_ofReal.comp (hphase.comp continuous_fst))))).mul
      (w.continuous.comp continuous_snd))
  have ht_lin : HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ) + Complex.I * (phase x : ℂ)) μ t := by
    simpa [Complex.ofRealCLM_apply] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul μ).add_const
        (Complex.I * (phase x : ℂ))
  have ht_der : HasDerivAt (fun s ↦ η s x (θ : AddCircle (2 * π)))
      ((μ * Complex.exp (μ * t + Complex.I * (phase x : ℂ)) * u (θ : AddCircle (2 * π))).re) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((ht_lin.cexp.mul_const _).congr_deriv (by ring))
  have hθ_der : ∀ y (φ₀ : ℝ), HasDerivAt (fun ψ₀ : ℝ ↦ η t y (ψ₀ : AddCircle (2 * π)))
      (η_θ t y (φ₀ : AddCircle (2 * π))) φ₀ := fun y φ₀ ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt φ₀ ((CircleSobolev.hasDerivAt_toContinuousMap
      (T := 2 * π) (by norm_num : (1 : ℝ) / 2 < 2) (by norm_num : (2 : ℝ) + 1 ≤
        3) φ φ₀).const_mul _)
  have hθ_der2 : HasDerivAt (fun φ₀ : ℝ ↦ η_θ t x (φ₀ : AddCircle (2 * π)))
      ((Complex.exp (μ * t + Complex.I * (phase x : ℂ)) * u'' (θ : AddCircle (2 * π))).re) θ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ ((CircleSobolev.hasDerivAt_toContinuousMap
      (T := 2 * π) (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) + 1 ≤
        2) φ' θ).const_mul _)
  have halign_re (φ₀ : ℝ) : linAlign (η t) x (φ₀ : AddCircle (2 * π)) =
      (Complex.exp (μ * t) * linAlignC η₀ x (φ₀ : AddCircle (2 * π))).re := by
    rw [hlin_eq, hlinC_eq, show η t = fun y ψ₀ ↦ (Complex.exp (μ * t) * η₀ y ψ₀).re from by
      ext y ψ₀; simp only [η, η₀, Complex.exp_add, mul_assoc]]
    simpa [mul_assoc] using closedBall_circleSin_re_eq hη₀_cont (Complex.exp (μ * t)) d₀ x R φ₀
  have halign_der : deriv (fun φ₀ : ℝ ↦ linAlign (η t) x (φ₀ : AddCircle (2 * π))) θ =
      (Complex.exp (μ * t) *
        deriv (fun φ₀ : ℝ ↦ linAlignC η₀ x (φ₀ : AddCircle (2 * π))) θ).re := by
    simp_rw [halign_re]
    have hdiff_c : DifferentiableAt ℝ (fun φ₀ : ℝ ↦ linAlignC η₀ x (φ₀ : AddCircle (2 * π))) θ := by
      rw [show (fun φ₀ : ℝ ↦ linAlignC η₀ x (φ₀ : AddCircle (2 * π))) = fun φ₀ : ℝ ↦
        ((d₀ : ℂ))⁻¹ * ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
          (circleSin 1 ((φ₀ : AddCircle (2 * π)) - θ') : ℂ) * η₀ x' θ' from funext (hlinC_eq η₀)]
      exact differentiableAt_closedBall_circleSin_C hη₀_cont _ x R θ
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ
      (hdiff_c.hasDerivAt.const_mul (Complex.exp (μ * t)))).deriv
  have hd2_0 : deriv (fun φ₀ : ℝ ↦ deriv (fun ψ₀ : ℝ ↦ η₀ x (ψ₀ : AddCircle (2 * π))) φ₀) θ =
      Complex.exp (Complex.I * (phase x : ℂ)) * u'' (θ : AddCircle (2 * π)) := by
    rw [show (fun φ₀ : ℝ ↦ deriv (fun ψ₀ : ℝ ↦ η₀ x (ψ₀ : AddCircle (2 * π))) φ₀) =
        fun φ₀ : ℝ ↦ Complex.exp (Complex.I * (phase x : ℂ)) * u' (φ₀ : AddCircle (2 * π)) from
      funext fun φ₀ ↦ ((CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π)
        (by norm_num : (1 : ℝ) / 2 < 2) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ φ₀).const_mul _).deriv]
    exact ((CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π)
      (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) + 1 ≤ 2) φ' θ).const_mul _).deriv
  have hd1_0 : deriv (fun φ₀ : ℝ ↦ η₀ x (φ₀ : AddCircle (2 * π))) θ =
      Complex.exp (Complex.I * (phase x : ℂ)) * u' (θ : AddCircle (2 * π)) :=
    ((CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π)
      (by norm_num : (1 : ℝ) / 2 < 2) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ θ).const_mul _).deriv
  have hre (r : ℝ) (z : ℂ) : (Complex.exp (μ * t) * ((r : ℂ) * z)).re =
      r * (Complex.exp (μ * t) * z).re := by rw [mul_left_comm]; simp [Complex.mul_re]
  have hpde := congrArg Complex.re (congrArg (Complex.exp (μ * t) * ·) hψ_pde)
  rw [mul_sub, mul_add, mul_add, ← Complex.ofReal_mul, Complex.sub_re,
    Complex.add_re, Complex.add_re, hre Γ _, hre (γ * uniformDensity) _, hre F _] at hpde
  have h_et_k : Complex.exp (μ * t) * Complex.exp (Complex.I * (phase x : ℂ)) =
      Complex.exp (μ * t + Complex.I * (phase x : ℂ)) := (Complex.exp_add _ _).symm
  have hd2_re : (Complex.exp (μ * t + Complex.I * (phase x : ℂ)) * u'' (θ : AddCircle (2 * π))).re =
      (Complex.exp (μ * t) *
        deriv (fun φ₀ : ℝ ↦ deriv (fun ψ₀ : ℝ ↦ η₀ x (ψ₀ : AddCircle (2 * π))) φ₀) θ).re := by
    rw [hd2_0, ← h_et_k, mul_assoc]
  have hd1_re : (Complex.exp (μ * t + Complex.I * (phase x : ℂ)) * u' (θ : AddCircle (2 * π))).re =
      (Complex.exp (μ * t) * deriv (fun φ₀ : ℝ ↦ η₀ x (φ₀ : AddCircle (2 * π))) θ).re := by
    rw [hd1_0, ← h_et_k, mul_assoc]
  have hpsi_re : (Complex.exp (μ * t) *
      (Complex.exp (Complex.I * (phase x : ℂ)) * ψ (θ : AddCircle (2 * π)))).re =
      (Complex.exp (μ * t + Complex.I * (phase x : ℂ)) * ψ (θ : AddCircle (2 * π))).re := by
    rw [← mul_assoc, h_et_k]
  have hder := hfp_of (hcont_re u)
    (hcont_re u') ht_der.differentiableAt hθ_der hθ_der2.differentiableAt
  rw [ht_der.deriv, hadv_eq, hθ_der2.deriv, halign_der, hd2_re, hd1_re] at hder
  refine hder.congr_deriv ?_; rw [Complex.sub_re]; linarith [hpde, hpsi_re]

/-- Gâteaux directional derivative of `fpOperator` around `uniformDensity` at `h = 0` evaluated on
any plane wave `η(t, x, θ) = Re (exp(μ t + i ⟪k, x⟫) u(θ))`, decoupling onto `homogRefOperator`
via `linearisedPDE_h0_planeWave`. -/
theorem hasDerivAt_fpOperator_uniform_planeWave (norm : AlignmentNormalisation) {R : ℝ}
    (hR : 0 < R) (v₀ F γ Γ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) (μ : ℂ)
    (φ : CircleSobolev 3 ℂ) :
    let u : C(AddCircle (2 * π), ℂ) :=
      CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
    let η : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ :=
      fun s y ψ₀ ↦ (Complex.exp (μ * s + Complex.I * (⟪k, y⟫ : ℂ)) * u ψ₀).re
    ∃ ψ : C(AddCircle (2 * π), ℂ),
      CircleSobolev.ofContinuousMap (2 * π) ψ =
        homogRefOperator v₀ F Γ (linearisedPrefactor norm R γ) R k
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
        HasDerivAt
          (fun ε : ℝ ↦ fpOperator v₀ F 0 γ Γ (alignmentInteraction norm R)
            (fun s y ψ₀ ↦ uniformDensity + ε * η s y ψ₀) t x θ)
          ((μ * Complex.exp (μ * t + Complex.I * (⟪k, x⟫ : ℂ)) * u (θ : AddCircle (2 * π)) -
            Complex.exp (μ * t + Complex.I * (⟪k, x⟫ : ℂ)) * ψ (θ : AddCircle (2 * π))).re)
          0 := by
  dsimp only
  obtain ⟨ψ, hψ_eq, hψ_pde⟩ := linearisedPDE_h0_planeWave norm v₀ F γ Γ hR k φ
  refine ⟨ψ, hψ_eq, fun t x θ ↦ ?_⟩
  let u := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
  let φ' := CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ
  let u' := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) φ'
  let η₀ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ :=
    fun y ψ₀ ↦ Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) * u ψ₀
  let η : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ :=
    fun s y ψ₀ ↦ (Complex.exp (μ * s + Complex.I * (⟪k, y⟫ : ℂ)) * u ψ₀).re
  let η_θ : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ :=
    fun s y ψ₀ ↦ (Complex.exp (μ * s + Complex.I * (⟪k, y⟫ : ℂ)) * u' ψ₀).re
  have hx_fder0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ η₀ y (θ : AddCircle (2 * π)))
      (fderiv ℝ (fun y ↦ η₀ y (θ : AddCircle (2 * π))) x) x :=
    (((Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ k).hasFDerivAt).const_mul
      Complex.I).cexp.mul_const _).differentiableAt.hasFDerivAt
  have hx_fder : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ η t y (θ : AddCircle (2 * π)))
      (Complex.reCLM.comp (Complex.exp (μ * t) •
        fderiv ℝ (fun y ↦ η₀ y (θ : AddCircle (2 * π))) x)) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ η t y (θ : AddCircle (2 * π))) =
        fun y ↦ (Complex.exp (μ * t) • η₀ y (θ : AddCircle (2 * π))).re from by
      ext y; simp only [η, η₀, smul_eq_mul, Complex.exp_add, mul_assoc]]
    exact Complex.reCLM.hasFDerivAt.comp x (hx_fder0.const_smul (Complex.exp (μ * t)))
  exact hasDerivAt_planeWave_uniform_gen t x θ R F γ Γ
    (normalisationFactor norm R (fun _ _ ↦ uniformDensity) x 0) (fun y ↦ ⟪k, y⟫)
    (innerSL ℝ k).continuous μ φ ψ
    (fun ε : ℝ ↦ fpOperator v₀ F 0 γ Γ (alignmentInteraction norm R)
      (fun s y ψ₀ ↦ uniformDensity + ε * η s y ψ₀) t x θ)
    (fderiv ℝ (fun y ↦ η t y (θ : AddCircle (2 * π))) x (posDrift v₀ θ))
    (-fderiv ℝ (fun y ↦ η₀ y (θ : AddCircle (2 * π))) x (posDrift v₀ θ))
    (linearisedAlignment norm R) (linearisedAlignmentC norm R)
    (fun g φ₀ ↦ by rw [linearisedAlignment_def, interactionNumerator_def,
      normalisationFactor_uniform norm hR x _, normalisationFactor_uniform norm hR x 0])
    (fun g φ₀ ↦ by rw [linearisedAlignmentC_def, normalisationFactor_uniform norm hR x _,
      normalisationFactor_uniform norm hR x 0])
    (fun h1 h2 h3 h4 h5 ↦ hasDerivAt_fpOperator_uniform norm hR v₀ F γ Γ η η_θ t x θ h1 h2 h3
      hx_fder.differentiableAt h4 h5)
    (by rw [hx_fder.fderiv]; simp [Complex.reCLM_apply, mul_neg])
    (hψ_pde x θ)

/-- When `(φ, μ)` is an eigenpair of `homogRefOperator`, the Gâteaux derivative of `fpOperator`
around `uniformDensity` at `h = 0` along the corresponding plane wave vanishes identically. -/
theorem fpOperator_uniform_linearised_zero_of_eigenpair (norm : AlignmentNormalisation) {R : ℝ}
    (hR : 0 < R) (v₀ F γ Γ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) (μ : ℂ)
    (φ : CircleSobolev 3 ℂ)
    (heig : homogRefOperator v₀ F Γ (linearisedPrefactor norm R γ) R k
        (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) =
      μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 3) φ) :
    let u : C(AddCircle (2 * π), ℂ) :=
      CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
    let η : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ :=
      fun s y ψ₀ ↦ (Complex.exp (μ * s + Complex.I * (⟪k, y⟫ : ℂ)) * u ψ₀).re
    ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      HasDerivAt
        (fun ε : ℝ ↦ fpOperator v₀ F 0 γ Γ (alignmentInteraction norm R)
          (fun s y ψ₀ ↦ uniformDensity + ε * η s y ψ₀) t x θ) 0 0 := by
  dsimp only
  obtain ⟨ψ, hψ_eq, hder⟩ := hasDerivAt_fpOperator_uniform_planeWave norm hR v₀ F γ Γ k μ φ
  have hψ_u : ψ = μ • CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ := by
    apply CircleSobolev.ofContinuousMap_injective (T := 2 * π)
    rw [hψ_eq, heig, map_smul, CircleSobolev.ofContinuousMap_toContinuousMap]
  intro t x θ
  refine (hder t x θ).congr_deriv ?_
  rw [hψ_u, ContinuousMap.smul_apply, smul_eq_mul]; ring_nf; simp

/-- Gâteaux directional derivative of the 1D nonlinear Fokker–Planck PDE operator `fpOperator1D`
around `uniformDensity` at `h = 0` across all four `AlignmentNormalisation` variants
(`subsec:numerics-h0`). -/
theorem hasDerivAt_fpOperator1D_uniform (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R)
    (v₀ F γ Γ : ℝ) (η η_θ : ℝ → ℝ → AddCircle (2 * π) → ℝ) (t x θ : ℝ)
    (hη_cont : Continuous (Function.uncurry (η t)))
    (hη_θ_cont : Continuous (Function.uncurry (η_θ t)))
    (ht_diff : DifferentiableAt ℝ (fun s ↦ η s x (θ : AddCircle (2 * π))) t)
    (hx_diff : DifferentiableAt ℝ (fun y ↦ η t y (θ : AddCircle (2 * π))) x)
    (hθ_der : ∀ y (φ : ℝ),
      HasDerivAt (fun ψ : ℝ ↦ η t y (ψ : AddCircle (2 * π)))
        (η_θ t y (φ : AddCircle (2 * π))) φ)
    (hθ_der2 : DifferentiableAt ℝ (fun φ : ℝ ↦ η_θ t x (φ : AddCircle (2 * π))) θ) :
    HasDerivAt
      (fun ε : ℝ ↦ fpOperator1D v₀ F 0 γ Γ (alignmentInteraction1D norm R)
        (fun s y ψ ↦ uniformDensity + ε * η s y ψ) t x θ)
      (deriv (fun s ↦ η s x (θ : AddCircle (2 * π))) t
        + posDrift1D v₀ θ * deriv (fun y ↦ η t y (θ : AddCircle (2 * π))) x
        + F * η_θ t x (θ : AddCircle (2 * π))
        - γ * uniformDensity *
            deriv (fun φ : ℝ ↦ linearisedAlignment1D norm R (η t) x (φ : AddCircle (2 * π))) θ
        - Γ * deriv (fun φ : ℝ ↦ η_θ t x (φ : AddCircle (2 * π))) θ) 0 := by
  have hadv (ε : ℝ) :
      posDrift1D v₀ θ * deriv (fun y ↦ uniformDensity + ε * η t y (θ : AddCircle (2 * π))) x =
        ε * (posDrift1D v₀ θ * deriv (fun y ↦ η t y (θ : AddCircle (2 * π))) x) := by
    rw [((hx_diff.hasDerivAt.const_mul ε).const_add uniformDensity).deriv]; ring
  have hlin (φ : ℝ) : linearisedAlignment1D norm R (η t) x (φ : AddCircle (2 * π)) =
      ((∫ x' in Metric.closedBall x R, cosMoment 1 (η t x')) * Real.sin φ -
        (∫ x' in Metric.closedBall x R, sinMoment 1 (η t x')) * Real.cos φ) /
      normalisationFactor1D norm R (fun _ _ ↦ uniformDensity) x 0 := by
    rw [linearisedAlignment1D_def, interactionNumerator1D_def,
      setIntegral_circleSin_eq hη_cont x R φ,
      normalisationFactor1D_uniform norm hR x _, normalisationFactor1D_uniform norm hR x 0]
  have hd0 : normDenom norm R (fun _ _ ↦ uniformDensity) x 0 =
      normalisationFactor1D norm R (fun _ _ ↦ uniformDensity) x 0 := by
    cases norm <;> simp [normDenom, normalisationFactor1D_def]
  simp_rw [fpOperator1D_def]
  exact hasDerivAt_fpOperator_uniform_aux norm (normalisationFactor1D_uniform_pos norm hR x 0)
    x η η_θ hη_cont hη_θ_cont ht_diff hθ_der hθ_der2
    (fun ρ ↦ posDrift1D v₀ θ * deriv (fun y ↦ ρ t y (θ : AddCircle (2 * π))) x) hadv
    (alignmentInteraction1D norm R) (linearisedAlignment1D norm R) hlin
    (fun ε φ ↦ by
      rw [alignmentInteraction1D_def, interactionNumerator1D_def, normalisationFactor1D_def]
      cases norm <;> rfl)
    hd0

/-- Gâteaux directional derivative of `fpOperator1D` around `uniformDensity` at `h = 0` evaluated on
any 1D plane wave `η(t, x, θ) = Re (exp(μ t + i k x) u(θ))`, decoupling onto `homogRefOperator1D`
via `linearisedPDE1D_h0_planeWave`. -/
theorem hasDerivAt_fpOperator1D_uniform_planeWave (norm : AlignmentNormalisation) {R : ℝ}
    (hR : 0 < R) (v₀ F γ Γ k : ℝ) (μ : ℂ) (φ : CircleSobolev 3 ℂ) :
    let u : C(AddCircle (2 * π), ℂ) :=
      CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
    let η : ℝ → ℝ → AddCircle (2 * π) → ℝ :=
      fun s y ψ₀ ↦ (Complex.exp (μ * s + Complex.I * ((k * y : ℝ) : ℂ)) * u ψ₀).re
    ∃ ψ : C(AddCircle (2 * π), ℂ),
      CircleSobolev.ofContinuousMap (2 * π) ψ =
        homogRefOperator1D v₀ F Γ (linearisedPrefactor1D norm R γ) R k
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ∧
      ∀ (t x θ : ℝ),
        HasDerivAt
          (fun ε : ℝ ↦ fpOperator1D v₀ F 0 γ Γ (alignmentInteraction1D norm R)
            (fun s y ψ₀ ↦ uniformDensity + ε * η s y ψ₀) t x θ)
          ((μ * Complex.exp (μ * t + Complex.I * ((k * x : ℝ) : ℂ)) * u (θ : AddCircle (2 * π)) -
            Complex.exp (μ * t + Complex.I * ((k * x : ℝ) : ℂ)) * ψ (θ : AddCircle (2 * π))).re)
          0 := by
  dsimp only
  obtain ⟨ψ, hψ_eq, hψ_pde⟩ := linearisedPDE1D_h0_planeWave norm v₀ F γ Γ hR k φ
  refine ⟨ψ, hψ_eq, fun t x θ ↦ ?_⟩
  let u := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
  let φ' := CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ
  let u' := CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) φ'
  let η₀ : ℝ → AddCircle (2 * π) → ℂ :=
    fun y ψ₀ ↦ Complex.exp (Complex.I * ((k * y : ℝ) : ℂ)) * u ψ₀
  let η : ℝ → ℝ → AddCircle (2 * π) → ℝ :=
    fun s y ψ₀ ↦ (Complex.exp (μ * s + Complex.I * ((k * y : ℝ) : ℂ)) * u ψ₀).re
  let η_θ : ℝ → ℝ → AddCircle (2 * π) → ℝ :=
    fun s y ψ₀ ↦ (Complex.exp (μ * s + Complex.I * ((k * y : ℝ) : ℂ)) * u' ψ₀).re
  have hx_der0 : DifferentiableAt ℝ (fun y : ℝ ↦ η₀ y (θ : AddCircle (2 * π))) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * ((k * y : ℝ) : ℂ)) (Complex.I * (k : ℂ)) x :=
      ((((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (k : ℂ)).const_mul
        Complex.I).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          simp only [Complex.ofRealCLM_apply]; push_cast; ring)).congr_deriv (by simp)
    exact (hlin.cexp.mul_const _).differentiableAt
  have hx_der : HasDerivAt
      (fun y : ℝ ↦ η t y (θ : AddCircle (2 * π)))
      ((Complex.exp (μ * t) * deriv (fun y ↦ η₀ y (θ : AddCircle (2 * π))) x).re) x := by
    rw [show (fun y : ℝ ↦ η t y (θ : AddCircle (2 * π))) =
        fun y ↦ (Complex.exp (μ * t) * η₀ y (θ : AddCircle (2 * π))).re from by
      ext y; simp only [η, η₀, Complex.exp_add, mul_assoc]]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hx_der0.hasDerivAt.const_mul _)
  exact hasDerivAt_planeWave_uniform_gen t x θ R F γ Γ
    (normalisationFactor1D norm R (fun _ _ ↦ uniformDensity) x 0) (fun y ↦ k * y)
    (continuous_const.mul continuous_id) μ φ ψ
    (fun ε : ℝ ↦ fpOperator1D v₀ F 0 γ Γ (alignmentInteraction1D norm R)
      (fun s y ψ₀ ↦ uniformDensity + ε * η s y ψ₀) t x θ)
    (posDrift1D v₀ θ * deriv (fun y ↦ η t y (θ : AddCircle (2 * π))) x)
    (-(posDrift1D v₀ θ : ℂ) * deriv (fun y ↦ η₀ y (θ : AddCircle (2 * π))) x)
    (linearisedAlignment1D norm R) (linearisedAlignment1D_C norm R)
    (fun g φ₀ ↦ by rw [linearisedAlignment1D_def, interactionNumerator1D_def,
      normalisationFactor1D_uniform norm hR x _, normalisationFactor1D_uniform norm hR x 0])
    (fun g φ₀ ↦ by rw [linearisedAlignment1D_C_def, normalisationFactor1D_uniform norm hR x _,
      normalisationFactor1D_uniform norm hR x 0])
    (fun h1 h2 h3 h4 h5 ↦ hasDerivAt_fpOperator1D_uniform norm hR v₀ F γ Γ η η_θ t x θ h1 h2 h3
      hx_der.differentiableAt h4 h5)
    (by
      rw [hx_der.deriv, neg_mul, mul_neg, Complex.neg_re, neg_neg, mul_left_comm]
      simp [Complex.mul_re])
    (by simpa only [← neg_mul] using hψ_pde x θ)

/-- When `(φ, μ)` is an eigenpair of `homogRefOperator1D`, the Gâteaux derivative of `fpOperator1D`
around `uniformDensity` at `h = 0` along the corresponding 1D plane wave vanishes identically. -/
theorem fpOperator1D_uniform_linearised_zero_of_eigenpair (norm : AlignmentNormalisation) {R : ℝ}
    (hR : 0 < R) (v₀ F γ Γ k : ℝ) (μ : ℂ) (φ : CircleSobolev 3 ℂ)
    (heig : homogRefOperator1D v₀ F Γ (linearisedPrefactor1D norm R γ) R k
        (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) =
      μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 3) φ) :
    let u : C(AddCircle (2 * π), ℂ) :=
      CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
    let η : ℝ → ℝ → AddCircle (2 * π) → ℝ :=
      fun s y ψ₀ ↦ (Complex.exp (μ * s + Complex.I * ((k * y : ℝ) : ℂ)) * u ψ₀).re
    ∀ (t x θ : ℝ),
      HasDerivAt
        (fun ε : ℝ ↦ fpOperator1D v₀ F 0 γ Γ (alignmentInteraction1D norm R)
          (fun s y ψ₀ ↦ uniformDensity + ε * η s y ψ₀) t x θ) 0 0 := by
  dsimp only
  obtain ⟨ψ, hψ_eq, hder⟩ := hasDerivAt_fpOperator1D_uniform_planeWave norm hR v₀ F γ Γ k μ φ
  have hψ_u : ψ = μ • CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ := by
    apply CircleSobolev.ofContinuousMap_injective (T := 2 * π)
    rw [hψ_eq, heig, map_smul, CircleSobolev.ofContinuousMap_toContinuousMap]
  intro t x θ
  refine (hder t x θ).congr_deriv ?_
  rw [hψ_u, ContinuousMap.smul_apply, smul_eq_mul]; ring_nf; simp

/-! ### Concrete non-vacuity witnesses for Parts 1–3 -/

/-- Concrete non-vacuity witness for Part 1 (`existsUnique_homogStationaryPDE`) at
`v₀ = F = h = γ = κ = R = 1` with the fully normalised monochromatic disk interaction
`alignmentInteraction .full 1`. -/
theorem witness_homogStationaryPDE_full_disk :
    ∃ Γ₀ > 0, ∀ Γ > Γ₀, ∃! ρbar : C(AddCircle (2 * π), ℝ),
      (∀ θ, 0 ≤ ρbar θ) ∧ (∫ θ : AddCircle (2 * π), ρbar θ = 1) ∧
      (∃ g' g'' : ℝ → ℝ,
        (∀ θ : ℝ, HasDerivAt (fun ψ : ℝ ↦ ρbar (ψ : AddCircle (2 * π))) (g' θ) θ) ∧
        (∀ θ : ℝ, HasDerivAt g' (g'' θ) θ)) ∧
      (∀ t x θ, fpOperator 1 1 1 1 Γ (alignmentInteraction .full 1)
        (fun _ _ θ' ↦ ρbar θ') t x θ = 0) :=
  existsUnique_homogStationaryPDE 1 1 1 1 1 1 (fun _ ↦ 1) (alignmentInteraction .full 1)
    (fun g _ hg_mass x φ ↦ alignmentInteraction_full_homog_of_mass zero_lt_one g hg_mass x φ)

/-- Concrete non-vacuity witness for Part 2 (`existsUnique_spatialStationaryPDE_v0_disk`) at
`R = F = h = γ = 1`, `n = 1`, `a ≡ 1`. -/
theorem witness_spatialStationaryPDE_v0_disk :
    ∃ Γ₀ > 0, ∀ Γ > Γ₀,
      ∃ ρ : SpatialProbDensity,
        let ρbar : EuclideanSpace ℝ (Fin 2) → C(AddCircle (2 * π), ℝ) :=
          spatialSelfConsistFun 1 1 1 Γ 1 (fun _ ↦ 1) (diskKernel 1) (fun y φ ↦ ρ.1 y φ)
        (∀ᵐ x, ContinuousMap.toLp 1 volume ℝ (ρbar x) = ρ.1 x) ∧
        (∀ x θ, 0 < ρbar x θ) ∧
        (∀ x, ∫ θ : AddCircle (2 * π), ρbar x θ = 1) ∧
        (∀ t x θ, fpOperator 0 1 1 1 Γ
          (multichromaticInteraction .unnormalised 1 1 (fun _ ↦ 1) (diskKernel 1))
          (fun _ y φ ↦ ρbar y φ) t x θ = 0) := by
  obtain ⟨Γ₀, hΓ₀, hex⟩ := existsUnique_spatialStationaryPDE_v0_disk 1 1 1 1 zero_le_one 1
    (fun _ ↦ 1)
  exact ⟨Γ₀, hΓ₀, fun Γ hΓ ↦ by
    obtain ⟨ρ, _, _, h1, h2, h3, h4⟩ := hex Γ hΓ; exact ⟨ρ, h1, h2, h3, h4⟩⟩

/-- Concrete non-vacuity witness for Part 3 (`fpOperator_uniform_linearised_zero_of_eigenpair`) at
`norm = .full`, `R = 1`, `v₀ = 1`, `F = 1`, `γ = 2`, `Γ = 1`, `k = 0`, `μ = -I`, and the
nontrivial first-harmonic mode `φ = CircleSobolev.single 1 1 ≠ 0`. -/
theorem witness_fpOperator_uniform_linearised_zero :
    let φ : CircleSobolev 3 ℂ := CircleSobolev.single 1 1
    let u : C(AddCircle (2 * π), ℂ) :=
      CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
    let η : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ :=
      fun s y ψ₀ ↦ (Complex.exp ((-Complex.I) * s + Complex.I * (⟪(0 : EuclideanSpace ℝ (Fin 2)),
        y⟫ : ℂ)) * u ψ₀).re
    φ ≠ 0 ∧ ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      HasDerivAt
        (fun ε : ℝ ↦ fpOperator 1 1 0 2 1 (alignmentInteraction .full 1)
          (fun s y ψ₀ ↦ uniformDensity + ε * η s y ψ₀) t x θ) 0 0 := by
  dsimp only
  have hne : (CircleSobolev.single (s := (3 : ℝ)) 1 (1 : ℂ)) ≠ 0 := fun h ↦ by
    simpa [CircleSobolev.coeff_single] using congrArg (fun f : CircleSobolev 3 ℂ ↦ f.coeff 1) h
  refine ⟨hne, fpOperator_uniform_linearised_zero_of_eigenpair .full zero_lt_one 1 1 2 1 0
    (-Complex.I) (CircleSobolev.single 1 1) ?_⟩
  rw [show CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3)
      (CircleSobolev.single (s := (3 : ℝ)) 1 (1 : ℂ)) = CircleSobolev.single 1 1 by ext n; simp,
    show CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 3)
      (CircleSobolev.single (s := (3 : ℝ)) 1 (1 : ℂ)) = CircleSobolev.single 1 1 by ext n; simp,
    linearisedPrefactor_def, homogRefOperator_zero_k_single]
  norm_num

/-- Concrete non-vacuity witness for Part 3 (`fpOperator1D_uniform_linearised_zero_of_eigenpair`)
at `norm = .full`, `R = 1`, `v₀ = 1`, `F = 1`, `γ = 2`, `Γ = 1`, `k = 0`, `μ = -I`, and the
nontrivial first-harmonic mode `φ = CircleSobolev.single 1 1 ≠ 0`. -/
theorem witness_fpOperator1D_uniform_linearised_zero :
    let φ : CircleSobolev 3 ℂ := CircleSobolev.single 1 1
    let u : C(AddCircle (2 * π), ℂ) :=
      CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
    let η : ℝ → ℝ → AddCircle (2 * π) → ℝ :=
      fun s y ψ₀ ↦ (Complex.exp ((-Complex.I) * s + Complex.I * (((0 : ℝ) * y : ℝ) : ℂ)) * u ψ₀).re
    φ ≠ 0 ∧ ∀ (t x θ : ℝ),
      HasDerivAt
        (fun ε : ℝ ↦ fpOperator1D 1 1 0 2 1 (alignmentInteraction1D .full 1)
          (fun s y ψ₀ ↦ uniformDensity + ε * η s y ψ₀) t x θ) 0 0 := by
  dsimp only
  have hne : (CircleSobolev.single (s := (3 : ℝ)) 1 (1 : ℂ)) ≠ 0 := fun h ↦ by
    simpa [CircleSobolev.coeff_single] using congrArg (fun f : CircleSobolev 3 ℂ ↦ f.coeff 1) h
  refine ⟨hne, fpOperator1D_uniform_linearised_zero_of_eigenpair .full zero_lt_one 1 1 2 1 0
    (-Complex.I) (CircleSobolev.single 1 1) ?_⟩
  rw [show CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3)
      (CircleSobolev.single (s := (3 : ℝ)) 1 (1 : ℂ)) = CircleSobolev.single 1 1 by ext n; simp,
    show CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 3)
      (CircleSobolev.single (s := (3 : ℝ)) 1 (1 : ℂ)) = CircleSobolev.single 1 1 by ext n; simp,
    linearisedPrefactor1D_def, homogRefOperator1D_zero_k_single]
  norm_num

end Papers.arxiv_2603_18185
