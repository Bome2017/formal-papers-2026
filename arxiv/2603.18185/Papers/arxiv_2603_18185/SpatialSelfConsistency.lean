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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2603_18185.CircleHarmonics
public import Papers.arxiv_2603_18185.Model
public import Papers.arxiv_2603_18185.HomogeneousUniqueness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Sequences

/-!
# Full Spatial Self-Consistency (`v₀ = 0`) and `L^∞(ℝ²; L¹(𝕋))` Contraction

Formalization of Section 2.3.2 (`subsubsec:full-spatial`) of Bertoli, Goddard, and Pavliotis
(`arXiv:2603.18185v1`) under standard Lean axioms:

* Local angular Fourier moments (`localCosMoment`, `localSinMoment`) and spatially convolved
  moments (`convolvedCosMoment`, `convolvedSinMoment`).
* Fourier expansion of the unnormalised multichromatic interaction (`eq:I-fourier`,
  `multichromaticInteraction_unnormalised_eq`).
* Reduction of the stationary `v₀ = 0` Fokker–Planck PDE (`eq:stat-v0`) to a pointwise-in-`x`
  self-consistency equation (`eq:potential-U`, `eq:self-consist-full`,
  `stationary_fp_v0_iff_self_consist_full`).
* Complete metric space `SpatialProbDensity ⊂ L^∞(ℝ²; L¹(𝕋))`, generalized Lipschitz bound on
  the potential (`eq:U-Lip`), contraction and unique fixed point for large diffusion `Γ`
  (`existsUnique_spatialSelfConsistMap`), and concrete kernel instantiations (`diskKernel` and
  bounded kernels supported on `[0, 1]²`).

## Source correspondence

* `main_draft.tex` (lines 259–293), `arXiv:2603.18185v1`.

## Formalization notes

None for Section 2.3.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosSpatial : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Local and spatially convolved Fourier moments (`eq:I-fourier`) -/

/-- Local cosine Fourier moment `m_{k,c}(x) = ∫_0^{2π} cos(kθ) ρ(x, θ) dθ`. -/
def localCosMoment (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := cosMoment k (ρ x)

theorem localCosMoment_def (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : localCosMoment ρ k x = cosMoment k (ρ x) := rfl

/-- Local sine Fourier moment `m_{k,s}(x) = ∫_0^{2π} sin(kθ) ρ(x, θ) dθ`. -/
def localSinMoment (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := sinMoment k (ρ x)

theorem localSinMoment_def (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : localSinMoment ρ k x = sinMoment k (ρ x) := rfl

/-- Spatially convolved cosine moment `C_k(x) = ∫_{ℝ²} K(x, x') m_{k,c}(x') dx'`. -/
def convolvedCosMoment (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x' : EuclideanSpace ℝ (Fin 2), K x x' * cosMoment k (ρ x')

theorem convolvedCosMoment_def (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    convolvedCosMoment K ρ k x =
      ∫ x' : EuclideanSpace ℝ (Fin 2), K x x' * cosMoment k (ρ x') := rfl

/-- Spatially convolved sine moment `S_k(x) = ∫_{ℝ²} K(x, x') m_{k,s}(x') dx'`. -/
def convolvedSinMoment (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ x' : EuclideanSpace ℝ (Fin 2), K x x' * sinMoment k (ρ x')

theorem convolvedSinMoment_def (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    convolvedSinMoment K ρ k x =
      ∫ x' : EuclideanSpace ℝ (Fin 2), K x x' * sinMoment k (ρ x') := rfl

/-- Spatially extended multichromatic interaction field evaluated from moment profiles `(C, S)`
(`eq:I-fourier`). -/
def spatialInteraction (n : ℕ) (a C S : ℕ → ℝ) (θ : AddCircle (2 * π)) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * a k * (circleSin k θ * C k - circleCos k θ * S k)

theorem spatialInteraction_def (n : ℕ) (a C S : ℕ → ℝ) (θ : AddCircle (2 * π)) :
    spatialInteraction n a C S θ =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * a k * (circleSin k θ * C k - circleCos k θ * S k) := rfl

/-- Fourier representation of the unnormalised multichromatic interaction operator
(`eq:I-fourier`). -/
theorem multichromaticInteraction_unnormalised_eq (R : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ) (hρ : ∀ x', Integrable (ρ x'))
    (x : EuclideanSpace ℝ (Fin 2))
    (hC : ∀ k ∈ Finset.Icc 1 n, Integrable (fun x' ↦ K x x' * cosMoment k (ρ x')))
    (hS : ∀ k ∈ Finset.Icc 1 n, Integrable (fun x' ↦ K x x' * sinMoment k (ρ x')))
    (θ : AddCircle (2 * π)) :
    multichromaticInteraction .unnormalised R n a K ρ x θ =
      spatialInteraction n a (fun k ↦ convolvedCosMoment K ρ k x)
        (fun k ↦ convolvedSinMoment K ρ k x) θ := by
  rw [multichromaticInteraction_def, normalisationFactor_def, inv_one, one_mul,
    spatialInteraction_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hinner : ∀ x' : EuclideanSpace ℝ (Fin 2),
      ∫ θ' : AddCircle (2 * π), K x x' * (circleSin k (θ - θ') * ρ x' θ') =
        circleSin k θ * (K x x' * cosMoment k (ρ x')) -
          circleCos k θ * (K x x' * sinMoment k (ρ x')) := fun x' ↦ by
    have hcos_bd : ∀ θ' : AddCircle (2 * π), ‖circleCos k θ'‖ ≤ 1 := fun θ' ↦ by
      rw [Real.norm_eq_abs]; exact abs_circleCos_le_one k θ'
    have hcos_int : Integrable (fun θ' : AddCircle (2 * π) ↦ circleCos k θ' * ρ x' θ') :=
      (hρ x').bdd_mul (circleCos k).continuous.aestronglyMeasurable (Eventually.of_forall hcos_bd)
    have hsin_bd : ∀ θ' : AddCircle (2 * π), ‖circleSin k θ'‖ ≤ 1 := fun θ' ↦ by
      rw [Real.norm_eq_abs]; exact abs_circleSin_le_one k θ'
    have hsin_int : Integrable (fun θ' : AddCircle (2 * π) ↦ circleSin k θ' * ρ x' θ') :=
      (hρ x').bdd_mul (circleSin k).continuous.aestronglyMeasurable (Eventually.of_forall hsin_bd)
    have hcongr : (fun θ' : AddCircle (2 * π) ↦ circleSin k (θ - θ') * ρ x' θ') =
        fun θ' ↦ circleSin k θ * (circleCos k θ' * ρ x' θ') -
          circleCos k θ * (circleSin k θ' * ρ x' θ') := by
      ext θ'; rw [circleSin_sub]; ring
    rw [integral_const_mul, hcongr, integral_sub (hcos_int.const_mul _) (hsin_int.const_mul _),
      integral_const_mul, integral_const_mul, cosMoment_def, sinMoment_def]
    ring
  simp_rw [hinner]
  rw [integral_sub ((hC k hk).const_mul _) ((hS k hk).const_mul _),
    integral_const_mul, integral_const_mul, convolvedCosMoment_def, convolvedSinMoment_def]

/-! ### Pointwise potential and stationary self-consistency for `v₀ = 0` (`eq:self-consist-full`) -/

/-- Spatially dependent angular potential `U(x, θ)` (`eq:potential-U`). -/
def spatialPotential (F h γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℝ :=
  homogPotential F h γ 1 n a (fun k ↦ convolvedCosMoment K ρ k x)
    (fun k ↦ convolvedSinMoment K ρ k x) θ

theorem spatialPotential_eq_homogPotential (F h γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialPotential F h γ n a K ρ x =
      homogPotential F h γ 1 n a (fun k ↦ convolvedCosMoment K ρ k x)
        (fun k ↦ convolvedSinMoment K ρ k x) := rfl

theorem spatialPotential_def (F h γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    spatialPotential F h γ n a K ρ x θ =
      -F * θ - h * Real.cos θ -
        γ * ∑ k ∈ Finset.Icc 1 n, a k *
          (convolvedCosMoment K ρ k x * Real.cos (k * θ) +
            convolvedSinMoment K ρ k x * Real.sin (k * θ)) := by
  rw [spatialPotential_eq_homogPotential, homogPotential_def, mul_one]

private theorem integrable_slice_of_hasDerivAt
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (g g' : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (hρ_coe : ∀ y (φ : ℝ), ρ y (φ : AddCircle (2 * π)) = g y φ)
    (hg_der : ∀ y φ, HasDerivAt (g y) (g' y φ) φ)
    (x' : EuclideanSpace ℝ (Fin 2)) : Integrable (ρ x') := by
  have hc : Continuous (ρ x') := continuous_coinduced_dom.mpr <| by
    change Continuous fun φ : ℝ ↦ ρ x' (φ : AddCircle (2 * π))
    simp_rw [hρ_coe]
    exact Differentiable.continuous fun φ ↦ (hg_der x' φ).differentiableAt
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- When `v₀ = 0`, the stationary Fokker–Planck PDE operator (`eq:stat-v0`) coincides up to sign
with the pointwise-in-`x` ODE driven by the convolved Fourier moments `(C_k(x), S_k(x))`. -/
theorem fpOperator_v0_eq_neg_ode (R F h γ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (g g' g'' : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (hρ_coe : ∀ y (φ : ℝ), ρ y (φ : AddCircle (2 * π)) = g y φ)
    (hg_der : ∀ y φ, HasDerivAt (g y) (g' y φ) φ)
    (hg'_der : ∀ y φ, HasDerivAt (g' y) (g'' y φ) φ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (hC : ∀ k ∈ Finset.Icc 1 n, Integrable (fun x' ↦ K x x' * cosMoment k (ρ x')))
    (hS : ∀ k ∈ Finset.Icc 1 n, Integrable (fun x' ↦ K x x' * sinMoment k (ρ x')))
    (θ : ℝ) :
    fpOperator 0 F h γ Γ (multichromaticInteraction .unnormalised R n a K)
        (fun _ y φ ↦ ρ y φ) t x θ =
      -(-(homogDriftDeriv h γ 1 n a (fun k ↦ convolvedCosMoment K ρ k x)
            (fun k ↦ convolvedSinMoment K ρ k x) θ * g x θ +
          homogDrift F h γ 1 n a (fun k ↦ convolvedCosMoment K ρ k x)
            (fun k ↦ convolvedSinMoment K ρ k x) θ * g' x θ) + Γ * g'' x θ) := by
  have hρ_int : ∀ x', Integrable (ρ x') :=
    integrable_slice_of_hasDerivAt ρ g g' hρ_coe hg_der
  let C : ℕ → ℝ := fun k ↦ convolvedCosMoment K ρ k x
  let S : ℕ → ℝ := fun k ↦ convolvedSinMoment K ρ k x
  let b := homogDrift F h γ 1 n a C S
  let b' := homogDriftDeriv h γ 1 n a C S
  have hpos0 : posDrift 0 θ = 0 := by rw [posDrift_def, zero_smul]
  have hI_coe : ∀ φ : ℝ,
      multichromaticInteraction .unnormalised R n a K ρ x (φ : AddCircle (2 * π)) =
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * a k *
          (Real.sin (k * φ) * C k - Real.cos (k * φ) * S k) := fun φ ↦ by
    rw [multichromaticInteraction_unnormalised_eq R n a K ρ hρ_int x hC hS, spatialInteraction_def]
    simp only [circleSin_coe, circleCos_coe, Int.cast_natCast, C, S]
  have hflux_eq : (fun φ : ℝ ↦
        (F - h * Real.sin φ -
            γ * multichromaticInteraction .unnormalised R n a K ρ x (φ : AddCircle (2 * π))) *
          ρ x (φ : AddCircle (2 * π))) = fun φ ↦ b φ * g x φ := by
    ext φ; rw [hI_coe φ, hρ_coe x φ]; simp only [b, homogDrift_def, mul_one]
  have hd_eq : (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ ρ x (ψ : AddCircle (2 * π))) φ) = g' x := by
    ext φ; simp only [hρ_coe x]; exact (hg_der x φ).deriv
  rw [fpOperator_def, deriv_const, zero_add, hpos0, ContinuousLinearMap.map_zero, zero_add,
    hflux_eq, hd_eq]
  have hbg := ((hasDerivAt_homogDrift F h γ 1 n a C S θ).mul (hg_der x θ)).deriv
  change deriv (fun φ ↦ b φ * g x φ) θ = b' θ * g x θ + b θ * g' x θ at hbg
  rw [hbg, (hg'_der x θ).deriv]; dsimp only [b, b', C, S]; ring

/-- Equivalence between the stationary `v₀ = 0` Fokker–Planck PDE (`eq:stat-v0`) and the full
spatially dependent self-consistency equation (`eq:self-consist-full`). -/
theorem stationary_fp_v0_iff_self_consist_full (R F h γ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ)
    (n : ℕ) (a : ℕ → ℝ) (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (g g' g'' : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (hρ_coe : ∀ x (θ : ℝ), ρ x (θ : AddCircle (2 * π)) = g x θ)
    (hg_der : ∀ x θ, HasDerivAt (g x) (g' x θ) θ)
    (hg'_der : ∀ x θ, HasDerivAt (g' x) (g'' x θ) θ)
    (hρ_mass : ∀ x, ∫ θ : AddCircle (2 * π), ρ x θ = 1)
    (hC : ∀ x, ∀ k ∈ Finset.Icc 1 n, Integrable (fun x' ↦ K x x' * cosMoment k (ρ x')))
    (hS : ∀ x, ∀ k ∈ Finset.Icc 1 n, Integrable (fun x' ↦ K x x' * sinMoment k (ρ x'))) :
    (∀ t x θ, fpOperator 0 F h γ Γ (multichromaticInteraction .unnormalised R n a K)
        (fun _ y φ ↦ ρ y φ) t x θ = 0) ↔
      (∀ x (θ : ℝ), ρ x (θ : AddCircle (2 * π)) =
        (∫ φ in (0 : ℝ)..(2 * π),
          selfConsistKernel Γ (spatialPotential F h γ n a K ρ x) φ)⁻¹ *
          selfConsistKernel Γ (spatialPotential F h γ n a K ρ x) θ) := by
  have hg_per : ∀ x, Function.Periodic (g x) (2 * π) := fun x θ ↦ by
    rw [← hρ_coe x (θ + 2 * π), ← hρ_coe x θ, QuotientAddGroup.mk_add, AddCircle.coe_period,
      add_zero]
  have hg_mass : ∀ x, ∫ θ in (0 : ℝ)..(2 * π), g x θ = 1 := fun x ↦ by
    have hm := hρ_mass x
    rw [← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add] at hm
    simpa only [hρ_coe x] using hm
  constructor
  · intro hfp x θ
    have hode : ∀ φ, -(homogDriftDeriv h γ 1 n a (fun k ↦ convolvedCosMoment K ρ k x)
          (fun k ↦ convolvedSinMoment K ρ k x) φ * g x φ +
        homogDrift F h γ 1 n a (fun k ↦ convolvedCosMoment K ρ k x)
          (fun k ↦ convolvedSinMoment K ρ k x) φ * g' x φ) + Γ * g'' x φ = 0 := fun φ ↦ by
      have h0 := hfp 0 x φ
      rw [fpOperator_v0_eq_neg_ode R F h γ Γ n a K ρ g g' g'' hρ_coe hg_der hg'_der 0 x
        (hC x) (hS x) φ, neg_eq_zero] at h0
      exact h0
    have hsc := (stationary_fp_homog_iff_self_consist F h γ 1 hΓ n a
      (fun k ↦ convolvedCosMoment K ρ k x) (fun k ↦ convolvedSinMoment K ρ k x)
      (g x) (g' x) (g'' x) (hg_per x) (hg_der x) (hg'_der x) (hg_mass x)).mp hode θ
    simpa only [← hρ_coe x θ, ← spatialPotential_eq_homogPotential] using hsc
  · intro hsc t x θ
    have hsc_g : ∀ φ, g x φ = (∫ ψ in (0 : ℝ)..(2 * π),
        selfConsistKernel Γ (homogPotential F h γ 1 n a
          (fun k ↦ convolvedCosMoment K ρ k x) (fun k ↦ convolvedSinMoment K ρ k x)) ψ)⁻¹ *
        selfConsistKernel Γ (homogPotential F h γ 1 n a
          (fun k ↦ convolvedCosMoment K ρ k x) (fun k ↦ convolvedSinMoment K ρ k x)) φ :=
      fun φ ↦ by simpa only [← hρ_coe x φ, ← spatialPotential_eq_homogPotential] using hsc x φ
    have hode := (stationary_fp_homog_iff_self_consist F h γ 1 hΓ n a
      (fun k ↦ convolvedCosMoment K ρ k x) (fun k ↦ convolvedSinMoment K ρ k x)
      (g x) (g' x) (g'' x) (hg_per x) (hg_der x) (hg'_der x) (hg_mass x)).mpr hsc_g θ
    rw [fpOperator_v0_eq_neg_ode R F h γ Γ n a K ρ g g' g'' hρ_coe hg_der hg'_der t x
      (hC x) (hS x) θ, hode, neg_zero]

/-! ### The `L^∞(ℝ²; L¹(𝕋))` space, closedness, and moment bounds -/

/-- The Banach space `L^∞(ℝ²; L¹(AddCircle (2π)))` equipped with `essSup_x ‖ρ(x, ·)‖_{L¹}`. -/
abbrev SpatialLInfL1 :=
  Lp (Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))) ⊤
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))

/-- Closed subset of `L^∞(ℝ²; L¹(𝕋))` of fields whose `x`-slices are a.e. probability densities. -/
def SpatialProbDensity : Set SpatialLInfL1 := {ρ | ∀ᵐ x, ρ x ∈ ProbDensity}

theorem spatialProbDensity_mem_iff {ρ : SpatialLInfL1} :
    ρ ∈ SpatialProbDensity ↔ ∀ᵐ x, ρ x ∈ ProbDensity := Iff.rfl

/-- Every `ρ ∈ L^∞(ℝ²; L¹(𝕋))` satisfies `‖ρ x‖ ≤ ‖ρ‖` for almost every `x ∈ ℝ²`. -/
theorem ae_norm_le_norm_spatialLInfL1 (ρ : SpatialLInfL1) : ∀ᵐ x, ‖ρ x‖ ≤ ‖ρ‖ := by
  have h1 : ∀ᵐ x, ‖ρ x‖ₑ ≤ eLpNormEssSup (⇑ρ) volume := eNorm_ae_le_eLpNormEssSup (⇑ρ) volume
  have h2 : eLpNormEssSup (⇑ρ) volume = ENNReal.ofReal ‖ρ‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable ρ), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top ρ)]
  filter_upwards [h1] with x hx
  rwa [h2, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hx

/-- `SpatialProbDensity` is closed in `SpatialLInfL1`, hence complete. -/
theorem isClosed_spatialProbDensity : IsClosed SpatialProbDensity := by
  refine IsSeqClosed.isClosed fun u ρ hu hlim ↦ ?_
  have hnorm_lim : Tendsto (fun n ↦ ‖u n - ρ‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hae_le : ∀ᵐ x, ∀ n, ‖u n x - ρ x‖ ≤ ‖u n - ρ‖ := ae_all_iff.mpr fun n ↦ by
    filter_upwards [ae_norm_le_norm_spatialLInfL1 (u n - ρ), Lp.coeFn_sub (u n) ρ] with x h1 h2
    rw [h2, Pi.sub_apply] at h1; exact h1
  rw [spatialProbDensity_mem_iff]
  filter_upwards [hae_le, ae_all_iff.mpr hu] with x hx_le hx_mem
  have hx_lim : Tendsto (fun n ↦ u n x) atTop (𝓝 (ρ x)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) hx_le hnorm_lim
  exact isClosed_probDensity.mem_of_tendsto hx_lim (Eventually.of_forall hx_mem)

theorem isComplete_spatialProbDensity : IsComplete SpatialProbDensity :=
  isClosed_spatialProbDensity.isComplete

theorem aestronglyMeasurable_localCosMoment (ρ : SpatialLInfL1) (k : ℤ) :
    AEStronglyMeasurable (fun x ↦ cosMoment k (ρ x)) volume := by
  have hcont : Continuous (fun σ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))) ↦
      cosMoment k (⇑σ)) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun σ₁ σ₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
      exact abs_cosMoment_sub_le σ₁ σ₂ k).continuous
  exact hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ρ)

theorem aestronglyMeasurable_localSinMoment (ρ : SpatialLInfL1) (k : ℤ) :
    AEStronglyMeasurable (fun x ↦ sinMoment k (ρ x)) volume := by
  have hcont : Continuous (fun σ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))) ↦
      sinMoment k (⇑σ)) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun σ₁ σ₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
      exact abs_sinMoment_sub_le σ₁ σ₂ k).continuous
  exact hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ρ)

private theorem cosMoment_lp_zero (k : ℤ) :
    cosMoment k (⇑(0 : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))))) = 0 := by
  have hae : (fun θ : AddCircle (2 * π) ↦
      circleCos k θ * (0 : Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))) θ) =ᵐ[volume]
      fun _ ↦ 0 :=
    (Lp.coeFn_zero ℝ 1 volume).mono fun θ hθ ↦ by
      dsimp only; rw [hθ, Pi.zero_apply, mul_zero]
  rw [cosMoment_def, integral_congr_ae hae, integral_zero]

private theorem sinMoment_lp_zero (k : ℤ) :
    sinMoment k (⇑(0 : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))))) = 0 := by
  have hae : (fun θ : AddCircle (2 * π) ↦
      circleSin k θ * (0 : Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))) θ) =ᵐ[volume]
      fun _ ↦ 0 :=
    (Lp.coeFn_zero ℝ 1 volume).mono fun θ hθ ↦ by
      dsimp only; rw [hθ, Pi.zero_apply, mul_zero]
  rw [sinMoment_def, integral_congr_ae hae, integral_zero]

theorem integrable_kernel_mul_cosMoment
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_int : ∀ x, Integrable (K x))
    (ρ : SpatialLInfL1) (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x' ↦ K x x' * cosMoment k (ρ x')) := by
  have hbd : ∀ᵐ x', ‖cosMoment k (ρ x')‖ ≤ ‖ρ‖ :=
    (ae_norm_le_norm_spatialLInfL1 ρ).mono fun x' hx' ↦ by
      rw [Real.norm_eq_abs]
      have hle := abs_cosMoment_sub_le (ρ x') 0 k
      rw [cosMoment_lp_zero, sub_zero, sub_zero] at hle
      exact hle.trans hx'
  simpa only [mul_comm] using (hK_int x).bdd_mul (aestronglyMeasurable_localCosMoment ρ k) hbd

theorem integrable_kernel_mul_sinMoment
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_int : ∀ x, Integrable (K x))
    (ρ : SpatialLInfL1) (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x' ↦ K x x' * sinMoment k (ρ x')) := by
  have hbd : ∀ᵐ x', ‖sinMoment k (ρ x')‖ ≤ ‖ρ‖ :=
    (ae_norm_le_norm_spatialLInfL1 ρ).mono fun x' hx' ↦ by
      rw [Real.norm_eq_abs]
      have hle := abs_sinMoment_sub_le (ρ x') 0 k
      rw [sinMoment_lp_zero, sub_zero, sub_zero] at hle
      exact hle.trans hx'
  simpa only [mul_comm] using (hK_int x).bdd_mul (aestronglyMeasurable_localSinMoment ρ k) hbd

theorem aestronglyMeasurable_convolvedCosMoment
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (ρ : SpatialLInfL1) (k : ℤ) :
    AEStronglyMeasurable (fun x ↦ convolvedCosMoment K (fun y θ ↦ ρ y θ) k x) volume := by
  simp_rw [convolvedCosMoment_def]
  exact (hK_meas.mul (aestronglyMeasurable_localCosMoment ρ k).comp_snd).integral_prod_right'

theorem aestronglyMeasurable_convolvedSinMoment
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (ρ : SpatialLInfL1) (k : ℤ) :
    AEStronglyMeasurable (fun x ↦ convolvedSinMoment K (fun y θ ↦ ρ y θ) k x) volume := by
  simp_rw [convolvedSinMoment_def]
  exact (hK_meas.mul (aestronglyMeasurable_localSinMoment ρ k).comp_snd).integral_prod_right'

theorem abs_convolvedCosMoment_le
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) {κ : ℝ}
    (hK_int : ∀ x, Integrable (K x)) (hK_bound : ∀ x, ∫ x', |K x x'| ≤ κ)
    {ρ : SpatialLInfL1} (hρ : ρ ∈ SpatialProbDensity)
    (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    |convolvedCosMoment K (fun y θ ↦ ρ y θ) k x| ≤ κ := by
  rw [convolvedCosMoment_def]
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae
    (integrable_kernel_mul_cosMoment K hK_int ρ k x).abs (hK_int x).abs
    ((spatialProbDensity_mem_iff.mp hρ).mono fun x' hx' ↦ by
      dsimp only; rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cosMoment_le_one hx' k))).trans
    (hK_bound x))

theorem abs_convolvedSinMoment_le
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) {κ : ℝ}
    (hK_int : ∀ x, Integrable (K x)) (hK_bound : ∀ x, ∫ x', |K x x'| ≤ κ)
    {ρ : SpatialLInfL1} (hρ : ρ ∈ SpatialProbDensity)
    (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    |convolvedSinMoment K (fun y θ ↦ ρ y θ) k x| ≤ κ := by
  rw [convolvedSinMoment_def]
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae
    (integrable_kernel_mul_sinMoment K hK_int ρ k x).abs (hK_int x).abs
    ((spatialProbDensity_mem_iff.mp hρ).mono fun x' hx' ↦ by
      dsimp only; rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sinMoment_le_one hx' k))).trans
    (hK_bound x))

/-- Uniform Lipschitz bound for spatially convolved cosine moments wrt `‖ρ - ρ'‖` in
`L^∞(ℝ²; L¹(𝕋))`. -/
theorem norm_convolvedCosMoment_sub_le
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) {κ : ℝ}
    (hK_int : ∀ x, Integrable (K x)) (hK_bound : ∀ x, ∫ x', |K x x'| ≤ κ)
    (ρ ρ' : SpatialLInfL1) (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖convolvedCosMoment K (fun y θ ↦ ρ y θ) k x -
        convolvedCosMoment K (fun y θ ↦ ρ' y θ) k x‖ ≤ κ * ‖ρ - ρ'‖ := by
  have h1 := integrable_kernel_mul_cosMoment K hK_int ρ k x
  have h2 := integrable_kernel_mul_cosMoment K hK_int ρ' k x
  rw [Real.norm_eq_abs, convolvedCosMoment_def, convolvedCosMoment_def, ← integral_sub h1 h2]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ x', |K x x' * cosMoment k (ρ x') - K x x' * cosMoment k (ρ' x')|
      ≤ ∫ x', |K x x'| * ‖ρ - ρ'‖ := by
        refine integral_mono_ae (h1.sub h2).abs ((hK_int x).abs.mul_const _) ?_
        filter_upwards [ae_norm_le_norm_spatialLInfL1 (ρ - ρ'), Lp.coeFn_sub ρ ρ'] with x' ha hb
        rw [hb, Pi.sub_apply] at ha
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_cosMoment_sub_le (ρ x') (ρ' x') k).trans ha)
          (abs_nonneg _)
    _ = (∫ x', |K x x'|) * ‖ρ - ρ'‖ := integral_mul_const _ _
    _ ≤ κ * ‖ρ - ρ'‖ := mul_le_mul_of_nonneg_right (hK_bound x) (norm_nonneg _)

/-- Uniform Lipschitz bound for spatially convolved sine moments wrt `‖ρ - ρ'‖` in
`L^∞(ℝ²; L¹(𝕋))`. -/
theorem norm_convolvedSinMoment_sub_le
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) {κ : ℝ}
    (hK_int : ∀ x, Integrable (K x)) (hK_bound : ∀ x, ∫ x', |K x x'| ≤ κ)
    (ρ ρ' : SpatialLInfL1) (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖convolvedSinMoment K (fun y θ ↦ ρ y θ) k x -
        convolvedSinMoment K (fun y θ ↦ ρ' y θ) k x‖ ≤ κ * ‖ρ - ρ'‖ := by
  have h1 := integrable_kernel_mul_sinMoment K hK_int ρ k x
  have h2 := integrable_kernel_mul_sinMoment K hK_int ρ' k x
  rw [Real.norm_eq_abs, convolvedSinMoment_def, convolvedSinMoment_def, ← integral_sub h1 h2]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ x', |K x x' * sinMoment k (ρ x') - K x x' * sinMoment k (ρ' x')|
      ≤ ∫ x', |K x x'| * ‖ρ - ρ'‖ := by
        refine integral_mono_ae (h1.sub h2).abs ((hK_int x).abs.mul_const _) ?_
        filter_upwards [ae_norm_le_norm_spatialLInfL1 (ρ - ρ'), Lp.coeFn_sub ρ ρ'] with x' ha hb
        rw [hb, Pi.sub_apply] at ha
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sinMoment_sub_le (ρ x') (ρ' x') k).trans ha)
          (abs_nonneg _)
    _ = (∫ x', |K x x'|) * ‖ρ - ρ'‖ := integral_mul_const _ _
    _ ≤ κ * ‖ρ - ρ'‖ := mul_le_mul_of_nonneg_right (hK_bound x) (norm_nonneg _)

/-- Generalized potential Lipschitz estimate (`eq:U-Lip`) in `L^∞_{x,θ}` for spatial densities in
`L^∞(ℝ²; L¹(𝕋))`. -/
theorem abs_spatialPotential_sub_le (F h γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) {κ : ℝ}
    (hK_int : ∀ x, Integrable (K x)) (hK_bound : ∀ x, ∫ x', |K x x'| ≤ κ)
    (ρ ρ' : SpatialLInfL1) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    |spatialPotential F h γ n a K (fun y φ ↦ ρ y φ) x θ -
        spatialPotential F h γ n a K (fun y φ ↦ ρ' y φ) x θ| ≤
      2 * |γ| * (∑ k ∈ Finset.Icc 1 n, |a k|) * κ * ‖ρ - ρ'‖ := by
  let C₁ := fun k ↦ convolvedCosMoment K (fun y φ ↦ ρ y φ) k x
  let S₁ := fun k ↦ convolvedSinMoment K (fun y φ ↦ ρ y φ) k x
  let C₂ := fun k ↦ convolvedCosMoment K (fun y φ ↦ ρ' y φ) k x
  let S₂ := fun k ↦ convolvedSinMoment K (fun y φ ↦ ρ' y φ) k x
  simp only [spatialPotential_def]
  rw [show ∀ (X Y₁ Y₂ : ℝ), (X - γ * Y₁) - (X - γ * Y₂) = -γ * (Y₁ - Y₂) from fun _ _ _ ↦ by ring,
    ← Finset.sum_sub_distrib,
    show (∑ k ∈ Finset.Icc 1 n, (a k * (C₁ k * Real.cos (k * θ) + S₁ k * Real.sin (k * θ)) -
          a k * (C₂ k * Real.cos (k * θ) + S₂ k * Real.sin (k * θ)))) =
        ∑ k ∈ Finset.Icc 1 n, a k *
          ((C₁ k - C₂ k) * Real.cos (k * θ) + (S₁ k - S₂ k) * Real.sin (k * θ)) from
      Finset.sum_congr rfl fun _ _ ↦ by ring,
    abs_mul, abs_neg]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum (g := fun k ↦ |a k| * (2 * κ * ‖ρ - ρ'‖)) fun k _ ↦ ?_)
    (abs_nonneg _)).trans_eq ?_
  · rw [abs_mul]
    have hC_sub : |C₁ k - C₂ k| ≤ κ * ‖ρ - ρ'‖ := by
      simpa only [Real.norm_eq_abs] using norm_convolvedCosMoment_sub_le K hK_int hK_bound ρ ρ' k x
    have hS_sub : |S₁ k - S₂ k| ≤ κ * ‖ρ - ρ'‖ := by
      simpa only [Real.norm_eq_abs] using norm_convolvedSinMoment_sub_le K hK_int hK_bound ρ ρ' k x
    have ht1 : |(C₁ k - C₂ k) * Real.cos (k * θ)| ≤ κ * ‖ρ - ρ'‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hC_sub
    have ht2 : |(S₁ k - S₂ k) * Real.sin (k * θ)| ≤ κ * ‖ρ - ρ'‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hS_sub
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht1 ht2))
      (abs_nonneg _)).trans_eq (by ring)
  · rw [← Finset.sum_mul]; ring

/-! ### Spatial self-consistency operator and Banach fixed-point uniqueness -/

private def momentSelfConsistFun (F h γ Γ : ℝ) (n : ℕ) (a r_c r_s : ℕ → ℝ) :
    C(AddCircle (2 * π), ℝ) :=
  let K_sc := selfConsistKernel Γ (homogPotential F h γ 1 n a r_c r_s)
  let Z := ∫ φ in (0 : ℝ)..(2 * π), K_sc φ
  ⟨(periodic_inv_Z_mul_kernel F h γ 1 Γ n a r_c r_s Z).lift,
    continuous_coinduced_dom.mpr <| by
      change Continuous fun θ : ℝ ↦
        (periodic_inv_Z_mul_kernel F h γ 1 Γ n a r_c r_s Z).lift (θ : AddCircle (2 * π))
      simp_rw [Function.Periodic.lift_coe]
      exact (continuous_selfConsistKernel F h γ 1 Γ n a r_c r_s).const_mul Z⁻¹⟩

private theorem momentSelfConsistFun_coe (F h γ Γ : ℝ) (n : ℕ) (a r_c r_s : ℕ → ℝ) (θ : ℝ) :
    momentSelfConsistFun F h γ Γ n a r_c r_s (θ : AddCircle (2 * π)) =
      (∫ φ in (0 : ℝ)..(2 * π),
          selfConsistKernel Γ (homogPotential F h γ 1 n a r_c r_s) φ)⁻¹ *
        selfConsistKernel Γ (homogPotential F h γ 1 n a r_c r_s) θ :=
  (periodic_inv_Z_mul_kernel F h γ 1 Γ n a r_c r_s _).lift_coe θ

/-- Normalized pointwise-in-`x` self-consistency density `T[ρ](x, ·) ∈ C(𝕋)` associated with
`eq:self-consist-full`. -/
def spatialSelfConsistFun (F h γ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : C(AddCircle (2 * π), ℝ) :=
  let r_c : ℕ → ℝ := fun k ↦ convolvedCosMoment K ρ k x
  let r_s : ℕ → ℝ := fun k ↦ convolvedSinMoment K ρ k x
  let K_sc : ℝ → ℝ := selfConsistKernel Γ (homogPotential F h γ 1 n a r_c r_s)
  let Z : ℝ := ∫ φ in (0 : ℝ)..(2 * π), K_sc φ
  ⟨(periodic_inv_Z_mul_kernel F h γ 1 Γ n a r_c r_s Z).lift,
    continuous_coinduced_dom.mpr <| by
      change Continuous fun θ : ℝ ↦
        (periodic_inv_Z_mul_kernel F h γ 1 Γ n a r_c r_s Z).lift (θ : AddCircle (2 * π))
      simp_rw [Function.Periodic.lift_coe]
      exact (continuous_selfConsistKernel F h γ 1 Γ n a r_c r_s).const_mul Z⁻¹⟩

@[simp]
theorem spatialSelfConsistFun_coe (F h γ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    spatialSelfConsistFun F h γ Γ n a K ρ x (θ : AddCircle (2 * π)) =
      (∫ φ in (0 : ℝ)..(2 * π),
          selfConsistKernel Γ (spatialPotential F h γ n a K ρ x) φ)⁻¹ *
        selfConsistKernel Γ (spatialPotential F h γ n a K ρ x) θ :=
  (periodic_inv_Z_mul_kernel F h γ 1 Γ n a (fun k ↦ convolvedCosMoment K ρ k x)
    (fun k ↦ convolvedSinMoment K ρ k x) _).lift_coe θ

/-- `L¹(AddCircle (2π))` slice of the spatial self-consistency operator at `x ∈ ℝ²`. -/
def spatialSelfConsistSlice (F h γ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : SpatialLInfL1) (x : EuclideanSpace ℝ (Fin 2)) :
    Lp ℝ 1 (volume : Measure (AddCircle (2 * π))) :=
  ContinuousMap.toLp 1 volume ℝ (spatialSelfConsistFun F h γ Γ n a K (fun y θ ↦ ρ y θ) x)

theorem spatialSelfConsistSlice_def (F h γ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : SpatialLInfL1) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialSelfConsistSlice F h γ Γ n a K ρ x =
      ContinuousMap.toLp 1 volume ℝ
        (spatialSelfConsistFun F h γ Γ n a K (fun y θ ↦ ρ y θ) x) := rfl

private theorem momentSelfConsistFun_toLp_mem (F h γ Γ : ℝ) (n : ℕ) (a r_c r_s : ℕ → ℝ) :
    ContinuousMap.toLp 1 volume ℝ (momentSelfConsistFun F h γ Γ n a r_c r_s) ∈ ProbDensity := by
  let Z := ∫ φ in (0 : ℝ)..(2 * π), selfConsistKernel Γ (homogPotential F h γ 1 n a r_c r_s) φ
  have hZ_pos : 0 < Z := intervalIntegral.integral_pos (by linarith [Real.pi_pos])
    (continuous_selfConsistKernel F h γ 1 Γ n a r_c r_s).continuousOn
    (fun φ _ ↦ (selfConsistKernel_pos F h γ 1 Γ n a r_c r_s φ).le)
    ⟨0, left_mem_Icc.mpr (by linarith [Real.pi_pos]),
      selfConsistKernel_pos F h γ 1 Γ n a r_c r_s 0⟩
  have hcoe := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure (AddCircle (2 * π)))
    (momentSelfConsistFun F h γ Γ n a r_c r_s)
  rw [probDensity_mem_iff]
  refine ⟨hcoe.mono fun θ hθ ↦ ?_, ?_⟩
  · rw [hθ]
    induction θ using QuotientAddGroup.induction_on with | H t =>
    rw [momentSelfConsistFun_coe]
    exact mul_nonneg (inv_nonneg.mpr hZ_pos.le) (selfConsistKernel_pos F h γ 1 Γ n a r_c r_s t).le
  · rw [integral_congr_ae hcoe, ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
    simp_rw [momentSelfConsistFun_coe, intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ hZ_pos.ne'

theorem spatialSelfConsistSlice_mem_probDensity (F h γ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : SpatialLInfL1) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialSelfConsistSlice F h γ Γ n a K ρ x ∈ ProbDensity :=
  momentSelfConsistFun_toLp_mem F h γ Γ n a _ _

private theorem norm_eq_one_of_mem_probDensity
    {σ : Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))} (hσ : σ ∈ ProbDensity) : ‖σ‖ = 1 := by
  rw [norm_lp_one_eq_integral_abs,
    integral_congr_ae (hσ.1.mono fun _ hθ ↦ abs_of_nonneg hθ), hσ.2]

private def padMoments (n : ℕ) (v : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n + 1 then v ⟨k, hk⟩ else 0

private theorem padMoments_of_le (n : ℕ) (v : Fin (n + 1) → ℝ) {k : ℕ} (hk : k ≤ n) :
    padMoments n v k = v ⟨k, Nat.lt_succ_of_le hk⟩ := by
  rw [padMoments]; split_ifs with h
  · rfl
  · omega

private theorem continuous_momentSelfConsistLp (F h γ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    Continuous (fun r : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦
      ContinuousMap.toLp 1 (volume : Measure (AddCircle (2 * π))) ℝ
        (momentSelfConsistFun F h γ Γ n a (padMoments n r.1) (padMoments n r.2))) := by
  let P := (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)
  have hpad1 : ∀ k : ℕ, Continuous (fun r : P ↦ padMoments n r.1 k) := fun k ↦ by
    dsimp only [padMoments]; split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_const
  have hpad2 : ∀ k : ℕ, Continuous (fun r : P ↦ padMoments n r.2 k) := fun k ↦ by
    dsimp only [padMoments]; split_ifs
    · exact (continuous_apply _).comp continuous_snd
    · exact continuous_const
  have hUper : Continuous (fun p : P × ℝ ↦
      homogPotentialPer h γ 1 n a (padMoments n p.1.1) (padMoments n p.1.2) p.2) := by
    simp only [homogPotentialPer_def, mul_one]
    refine (continuous_const.neg.mul (Real.continuous_cos.comp continuous_snd)).sub ?_
    refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_const.mul ?_)
    exact (((hpad1 k).comp continuous_fst).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).add
      (((hpad2 k).comp continuous_fst).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))
  have hcalI : Continuous (fun p : P × ℝ ↦
      calI F h γ 1 Γ n a (padMoments n p.1.1) (padMoments n p.1.2) p.2) := by
    simp_rw [calI_def, mul_one]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π)
    change Continuous (fun q : (P × ℝ) × ℝ ↦ Real.exp (-Γ⁻¹ * (F * q.2 +
      h * Real.cos (q.2 + q.1.2) + γ * ∑ k ∈ Finset.Icc 1 n, a k *
        (padMoments n q.1.1.1 k * Real.cos (k * (q.2 + q.1.2)) +
          padMoments n q.1.1.2 k * Real.sin (k * (q.2 + q.1.2))))))
    refine Real.continuous_exp.comp (continuous_const.mul
      (((continuous_const.mul continuous_snd).add
        (continuous_const.mul (Real.continuous_cos.comp
          (continuous_snd.add (continuous_snd.comp continuous_fst))))).add
      (continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_const.mul ?_))))
    exact (((hpad1 k).comp (continuous_fst.comp continuous_fst)).mul
        (Real.continuous_cos.comp (continuous_const.mul
          (continuous_snd.add (continuous_snd.comp continuous_fst))))).add
      (((hpad2 k).comp (continuous_fst.comp continuous_fst)).mul
        (Real.continuous_sin.comp (continuous_const.mul
          (continuous_snd.add (continuous_snd.comp continuous_fst)))))
  have hK : Continuous (fun p : P × ℝ ↦ selfConsistKernel Γ
      (homogPotential F h γ 1 n a (padMoments n p.1.1) (padMoments n p.1.2)) p.2) := by
    have heq : (fun p : P × ℝ ↦ selfConsistKernel Γ (homogPotential F h γ 1 n a
        (padMoments n p.1.1) (padMoments n p.1.2)) p.2) = fun p ↦
        Real.exp (-Γ⁻¹ * homogPotentialPer h γ 1 n a
          (padMoments n p.1.1) (padMoments n p.1.2) p.2) *
          calI F h γ 1 Γ n a (padMoments n p.1.1) (padMoments n p.1.2) p.2 :=
      funext fun p ↦ selfConsistKernel_eq_exp_mul_calI F h γ 1 Γ n a _ _ p.2
    rw [heq]
    exact (Real.continuous_exp.comp (continuous_const.mul hUper)).mul hcalI
  have hZ : Continuous (fun r : P ↦ ∫ φ in (0 : ℝ)..(2 * π), selfConsistKernel Γ
      (homogPotential F h γ 1 n a (padMoments n r.1) (padMoments n r.2)) φ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK 0 (2 * π)
  have hZ_ne : ∀ r : P, ∫ φ in (0 : ℝ)..(2 * π), selfConsistKernel Γ
      (homogPotential F h γ 1 n a (padMoments n r.1) (padMoments n r.2)) φ ≠ 0 := fun r ↦
    (intervalIntegral.integral_pos (by linarith [Real.pi_pos])
      (continuous_selfConsistKernel F h γ 1 Γ n a _ _).continuousOn
      (fun φ _ ↦ (selfConsistKernel_pos F h γ 1 Γ n a _ _ φ).le)
      ⟨0, left_mem_Icc.mpr (by linarith [Real.pi_pos]),
        selfConsistKernel_pos F h γ 1 Γ n a _ _ 0⟩).ne'
  let f : P → ℝ → ℝ := fun r θ ↦
    (∫ φ in (0 : ℝ)..(2 * π), selfConsistKernel Γ
        (homogPotential F h γ 1 n a (padMoments n r.1) (padMoments n r.2)) φ)⁻¹ *
      selfConsistKernel Γ (homogPotential F h γ 1 n a (padMoments n r.1) (padMoments n r.2)) θ
  have hf_cont : Continuous (Function.uncurry f) :=
    ((hZ.comp continuous_fst).inv₀ (fun p ↦ hZ_ne p.1)).mul hK
  refine continuous_iff_continuousAt.mpr fun r₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hD_cont : Continuous (fun r : P ↦ ∫ θ in (0 : ℝ)..(2 * π), |f r θ - f r₀ θ|) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hf_cont.sub (hf_cont.comp (continuous_const.prodMk continuous_snd))).abs) 0 (2 * π)
  have hD_zero : (∫ θ in (0 : ℝ)..(2 * π), |f r₀ θ - f r₀ θ|) = 0 := by simp
  have hD_tend : Tendsto (fun r : P ↦ ∫ θ in (0 : ℝ)..(2 * π), |f r θ - f r₀ θ|)
      (𝓝 r₀) (𝓝 0) := by
    simpa only [hD_zero] using (hD_cont.continuousAt (x := r₀)).tendsto
  refine hD_tend.congr fun r ↦ Eq.symm ?_
  rw [norm_lp_one_eq_integral_abs]
  have hcoe₁ := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure (AddCircle (2 * π)))
    (momentSelfConsistFun F h γ Γ n a (padMoments n r.1) (padMoments n r.2))
  have hcoe₂ := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure (AddCircle (2 * π)))
    (momentSelfConsistFun F h γ Γ n a (padMoments n r₀.1) (padMoments n r₀.2))
  have hsub := Lp.coeFn_sub
    (ContinuousMap.toLp 1 (volume : Measure (AddCircle (2 * π))) ℝ
      (momentSelfConsistFun F h γ Γ n a (padMoments n r.1) (padMoments n r.2)))
    (ContinuousMap.toLp 1 (volume : Measure (AddCircle (2 * π))) ℝ
      (momentSelfConsistFun F h γ Γ n a (padMoments n r₀.1) (padMoments n r₀.2)))
  have hae : (fun θ : AddCircle (2 * π) ↦
      |(ContinuousMap.toLp 1 volume ℝ (momentSelfConsistFun F h γ Γ n a
          (padMoments n r.1) (padMoments n r.2)) -
        ContinuousMap.toLp 1 volume ℝ (momentSelfConsistFun F h γ Γ n a
          (padMoments n r₀.1) (padMoments n r₀.2))) θ|) =ᵐ[volume]
      fun θ ↦ |momentSelfConsistFun F h γ Γ n a (padMoments n r.1) (padMoments n r.2) θ -
        momentSelfConsistFun F h γ Γ n a (padMoments n r₀.1) (padMoments n r₀.2) θ| := by
    filter_upwards [hsub, hcoe₁, hcoe₂] with θ hsubθ h1 h2
    rw [hsubθ, Pi.sub_apply, h1, h2]
  rw [integral_congr_ae hae, ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [momentSelfConsistFun_coe, f]

theorem memLp_top_spatialSelfConsistSlice (F h γ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (ρ : SpatialLInfL1) :
    MemLp (spatialSelfConsistSlice F h γ Γ n a K ρ) ⊤ volume := by
  let mVec : EuclideanSpace ℝ (Fin 2) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) := fun x ↦
    (fun k ↦ convolvedCosMoment K (fun y θ ↦ ρ y θ) k x,
     fun k ↦ convolvedSinMoment K (fun y θ ↦ ρ y θ) k x)
  have hmVec_meas : AEStronglyMeasurable mVec volume := AEStronglyMeasurable.prodMk
    (aestronglyMeasurable_iff_aemeasurable.mpr <| aemeasurable_pi_iff.mpr fun k ↦
      (aestronglyMeasurable_convolvedCosMoment K hK_meas ρ k).aemeasurable)
    (aestronglyMeasurable_iff_aemeasurable.mpr <| aemeasurable_pi_iff.mpr fun k ↦
      (aestronglyMeasurable_convolvedSinMoment K hK_meas ρ k).aemeasurable)
  have hslice_eq : spatialSelfConsistSlice F h γ Γ n a K ρ = fun x ↦
      ContinuousMap.toLp 1 (volume : Measure (AddCircle (2 * π))) ℝ
        (momentSelfConsistFun F h γ Γ n a (padMoments n (mVec x).1) (padMoments n (mVec x).2)) := by
    ext1 x; rw [spatialSelfConsistSlice_def]; congr 1; ext1 θ
    induction θ using QuotientAddGroup.induction_on with | H t =>
    rw [spatialSelfConsistFun_coe, momentSelfConsistFun_coe, spatialPotential_eq_homogPotential]
    have hpot : homogPotential F h γ 1 n a (padMoments n (mVec x).1) (padMoments n (mVec x).2) =
        homogPotential F h γ 1 n a (fun k ↦ convolvedCosMoment K (fun y φ ↦ ρ y φ) k x)
          (fun k ↦ convolvedSinMoment K (fun y φ ↦ ρ y φ) k x) := by
      ext φ; simp only [homogPotential_def]; congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [padMoments_of_le n _ hk.2, padMoments_of_le n _ hk.2]
    rw [hpot]
  have hmeas : AEStronglyMeasurable (spatialSelfConsistSlice F h γ Γ n a K ρ) volume := by
    rw [hslice_eq]
    exact (continuous_momentSelfConsistLp F h γ Γ n a).comp_aestronglyMeasurable hmVec_meas
  refine memLp_top_of_bound hmeas 1 (Eventually.of_forall fun x ↦ ?_)
  rw [norm_eq_one_of_mem_probDensity (spatialSelfConsistSlice_mem_probDensity F h γ Γ n a K ρ x)]

/-- Spatial self-consistency operator `T : L^∞(ℝ²; L¹(𝕋)) → L^∞(ℝ²; L¹(𝕋))`
(`eq:self-consist-full`). -/
def spatialSelfConsistMap (F h γ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (ρ : SpatialLInfL1) : SpatialLInfL1 :=
  (memLp_top_spatialSelfConsistSlice F h γ Γ n a K hK_meas ρ).toLp _

theorem spatialSelfConsistMap_def (F h γ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (ρ : SpatialLInfL1) :
    spatialSelfConsistMap F h γ Γ n a K hK_meas ρ =
      (memLp_top_spatialSelfConsistSlice F h γ Γ n a K hK_meas ρ).toLp _ := rfl

theorem spatialSelfConsistMap_ae_eq (F h γ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (ρ : SpatialLInfL1) :
    ∀ᵐ x, spatialSelfConsistMap F h γ Γ n a K hK_meas ρ x =
      spatialSelfConsistSlice F h γ Γ n a K ρ x :=
  (memLp_top_spatialSelfConsistSlice F h γ Γ n a K hK_meas ρ).coeFn_toLp

theorem spatialSelfConsistMap_mem_spatialProbDensity (F h γ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (ρ : SpatialLInfL1) :
    spatialSelfConsistMap F h γ Γ n a K hK_meas ρ ∈ SpatialProbDensity := by
  rw [spatialProbDensity_mem_iff]
  filter_upwards [spatialSelfConsistMap_ae_eq F h γ Γ n a K hK_meas ρ] with x hx
  rw [hx]; exact spatialSelfConsistSlice_mem_probDensity F h γ Γ n a K ρ x

private theorem abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hab
      Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope
    rw [show Real.exp a - Real.exp b = -Real.exp c * (b - a) by linarith,
      abs_mul, abs_neg, abs_of_pos (Real.exp_pos c), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hc.2.le.trans hb)) (abs_nonneg _)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hba
      Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
    rw [eq_div_iff (sub_ne_zero.mpr hba.ne')] at hslope
    rw [show Real.exp a - Real.exp b = Real.exp c * (a - b) by linarith,
      abs_mul, abs_of_pos (Real.exp_pos c)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hc.2.le.trans ha)) (abs_nonneg _)

private theorem norm_momentSelfConsistLp_sub_le (F h γ κ : ℝ) (hκ : 0 ≤ κ)
    (n : ℕ) (a : ℕ → ℝ) {Γ : ℝ} (hΓ : 1 ≤ Γ) (r_c₁ r_s₁ r_c₂ r_s₂ : ℕ → ℝ)
    (hr₁ : ∀ k ∈ Finset.Icc 1 n, |r_c₁ k| ≤ κ ∧ |r_s₁ k| ≤ κ)
    (hr₂ : ∀ k ∈ Finset.Icc 1 n, |r_c₂ k| ≤ κ ∧ |r_s₂ k| ≤ κ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiff : ∀ k ∈ Finset.Icc 1 n, |r_c₁ k - r_c₂ k| ≤ κ * δ ∧ |r_s₁ k - r_s₂ k| ≤ κ * δ) :
    let Ma := ∑ k ∈ Finset.Icc 1 n, |a k|
    let M₀ := |F| * (2 * π) + 2 * |h| + 4 * |γ| * κ * Ma
    let L_K := 8 * π * |γ| * κ * Ma * Real.exp M₀
    let C₂ := (Real.exp M₀ + Real.exp (3 * M₀)) * L_K
    ‖ContinuousMap.toLp 1 (volume : Measure (AddCircle (2 * π))) ℝ
        (momentSelfConsistFun F h γ Γ n a r_c₁ r_s₁) -
      ContinuousMap.toLp 1 (volume : Measure (AddCircle (2 * π))) ℝ
        (momentSelfConsistFun F h γ Γ n a r_c₂ r_s₂)‖ ≤ C₂ * Γ⁻¹ * δ := by
  intro Ma M₀ L_K C₂
  have hΓ_pos : 0 < Γ := zero_lt_one.trans_le hΓ
  have hΓ_ge : Γ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΓ
  have hMa : 0 ≤ Ma := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM₀ : 0 ≤ M₀ := by positivity
  have hL_K : 0 ≤ L_K := by positivity
  let U₁ := homogPotential F h γ 1 n a r_c₁ r_s₁
  let U₂ := homogPotential F h γ 1 n a r_c₂ r_s₂
  let K₁ := selfConsistKernel Γ U₁
  let K₂ := selfConsistKernel Γ U₂
  let Z₁ := ∫ φ in (0 : ℝ)..(2 * π), K₁ φ
  let Z₂ := ∫ φ in (0 : ℝ)..(2 * π), K₂ φ
  have hU_diff_bound : ∀ (rc rs : ℕ → ℝ), (∀ k ∈ Finset.Icc 1 n, |rc k| ≤ κ ∧ |rs k| ≤ κ) →
      ∀ φ t : ℝ, t ∈ Set.uIcc 0 (2 * π) →
        |homogPotential F h γ 1 n a rc rs (φ + t) - homogPotential F h γ 1 n a rc rs φ| ≤ M₀ := by
    intro rc rs hrs φ t ht
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    simp only [homogPotential_def, mul_one]
    have hF_t : |-F * (φ + t) - -F * φ| ≤ |F| * (2 * π) := by
      rw [show -F * (φ + t) - -F * φ = -F * t by ring, abs_mul, abs_neg, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
    have hh_t : |-(h * Real.cos (φ + t)) - -(h * Real.cos φ)| ≤ 2 * |h| := by
      rw [show -(h * Real.cos (φ + t)) - -(h * Real.cos φ) =
        h * (Real.cos φ - Real.cos (φ + t)) by ring, abs_mul]
      exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (Real.abs_cos_le_one _)
        (Real.abs_cos_le_one _))) (abs_nonneg _)).trans_eq (by ring)
    have hsum_bd : ∑ k ∈ Finset.Icc 1 n, |a k * (rc k * Real.cos (k * (φ + t)) +
          rs k * Real.sin (k * (φ + t))) -
        a k * (rc k * Real.cos (k * φ) + rs k * Real.sin (k * φ))| ≤ 4 * κ * Ma := by
      refine (Finset.sum_le_sum (g := fun k ↦ |a k| * (4 * κ)) fun k hk ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul]; dsimp only [Ma]; ring)
      rw [← mul_sub, abs_mul]
      have hbd : ∀ ψ, |rc k * Real.cos (k * ψ) + rs k * Real.sin (k * ψ)| ≤ 2 * κ := fun ψ ↦ by
        have h1 : |rc k * Real.cos (k * ψ)| ≤ κ := by
          rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
            (Real.abs_cos_le_one _)).trans (hrs k hk).1
        have h2 : |rs k * Real.sin (k * ψ)| ≤ κ := by
          rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
            (Real.abs_sin_le_one _)).trans (hrs k hk).2
        exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hbd (φ + t)) (hbd φ)))
        (abs_nonneg _)).trans_eq (by ring)
    have hsum_t : |-(γ * ∑ k ∈ Finset.Icc 1 n, a k * (rc k * Real.cos (k * (φ + t)) +
          rs k * Real.sin (k * (φ + t)))) - -(γ * ∑ k ∈ Finset.Icc 1 n, a k *
          (rc k * Real.cos (k * φ) + rs k * Real.sin (k * φ)))| ≤ 4 * |γ| * κ * Ma := by
      rw [show ∀ x y : ℝ, -(γ * x) - -(γ * y) = -γ * (x - y) from fun _ _ ↦ by ring,
        abs_mul, abs_neg, ← Finset.sum_sub_distrib]
      exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum_bd)
        (abs_nonneg _)).trans_eq (by ring)
    rw [show ∀ A B C A' B' C' : ℝ, (A - B - C) - (A' - B' - C') =
      (A - A') + (-B - -B') + (-C - -C') from fun _ _ _ _ _ _ ↦ by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hF_t hh_t)) hsum_t)
  have hU_lip : ∀ φ : ℝ, |U₁ φ - U₂ φ| ≤ 2 * |γ| * Ma * κ * δ := fun φ ↦ by
    dsimp only [U₁, U₂]; simp only [homogPotential_def, mul_one]
    rw [show ∀ X Y₁ Y₂ : ℝ, (X - γ * Y₁) - (X - γ * Y₂) = -γ * (Y₁ - Y₂) from fun _ _ _ ↦ by ring,
      ← Finset.sum_sub_distrib,
      show (∑ k ∈ Finset.Icc 1 n, (a k * (r_c₁ k * Real.cos (k * φ) + r_s₁ k * Real.sin (k * φ)) -
            a k * (r_c₂ k * Real.cos (k * φ) + r_s₂ k * Real.sin (k * φ)))) =
          ∑ k ∈ Finset.Icc 1 n, a k *
            ((r_c₁ k - r_c₂ k) * Real.cos (k * φ) + (r_s₁ k - r_s₂ k) * Real.sin (k * φ)) from
        Finset.sum_congr rfl fun _ _ ↦ by ring, abs_mul, abs_neg]
    have hsum_bd : ∑ k ∈ Finset.Icc 1 n, |a k * ((r_c₁ k - r_c₂ k) * Real.cos (k * φ) +
        (r_s₁ k - r_s₂ k) * Real.sin (k * φ))| ≤ 2 * Ma * κ * δ := by
      refine (Finset.sum_le_sum (g := fun k ↦ |a k| * (2 * κ * δ)) fun k hk ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul]; dsimp only [Ma]; ring)
      rw [abs_mul]
      have ht1 : |(r_c₁ k - r_c₂ k) * Real.cos (k * φ)| ≤ κ * δ := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_cos_le_one _)).trans (hdiff k hk).1
      have ht2 : |(r_s₁ k - r_s₂ k) * Real.sin (k * φ)| ≤ κ * δ := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_sin_le_one _)).trans (hdiff k hk).2
      exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht1 ht2))
        (abs_nonneg _)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum_bd)
      (abs_nonneg _)).trans_eq (by ring)
  have hK_diff : ∀ φ : ℝ, |K₁ φ - K₂ φ| ≤ L_K * Γ⁻¹ * δ := fun φ ↦ by
    dsimp only [K₁, K₂]; rw [selfConsistKernel_eq_shift, selfConsistKernel_eq_shift]
    have hc1 : Continuous (fun t : ℝ ↦ Real.exp (Γ⁻¹ * (U₁ (φ + t) - U₁ φ))) := by
      dsimp only [U₁]; simp only [homogPotential_def]; fun_prop
    have hc2 : Continuous (fun t : ℝ ↦ Real.exp (Γ⁻¹ * (U₂ (φ + t) - U₂ φ))) := by
      dsimp only [U₂]; simp only [homogPotential_def]; fun_prop
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 (2 * π))
      (hc2.intervalIntegrable 0 (2 * π))]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans ?_
    let c₀ : ℝ := 4 * |γ| * κ * Ma * Real.exp M₀ * Γ⁻¹ * δ
    refine (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((hc1.sub hc2).abs.intervalIntegrable 0 (2 * π)) (intervalIntegrable_const (c := c₀))
      fun t ht ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; dsimp only [c₀, L_K]; ring)
    have hbd_exp : ∀ (rc rs : ℕ → ℝ) (hrs : ∀ k ∈ Finset.Icc 1 n, |rc k| ≤ κ ∧ |rs k| ≤ κ),
        Γ⁻¹ * (homogPotential F h γ 1 n a rc rs (φ + t) -
          homogPotential F h γ 1 n a rc rs φ) ≤ M₀ := fun rc rs hrs ↦ by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_pos (inv_pos.mpr hΓ_pos)]
      exact (mul_le_mul hΓ_ge (hU_diff_bound rc rs hrs φ t (Set.Icc_subset_uIcc ht))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M₀)
    refine (abs_exp_sub_exp_le (hbd_exp r_c₁ r_s₁ hr₁) (hbd_exp r_c₂ r_s₂ hr₂)).trans ?_
    rw [show Γ⁻¹ * (U₁ (φ + t) - U₁ φ) - Γ⁻¹ * (U₂ (φ + t) - U₂ φ) =
      Γ⁻¹ * ((U₁ (φ + t) - U₂ (φ + t)) - (U₁ φ - U₂ φ)) by ring,
      abs_mul, abs_of_pos (inv_pos.mpr hΓ_pos)]
    have hd : |(U₁ (φ + t) - U₂ (φ + t)) - (U₁ φ - U₂ φ)| ≤ 4 * |γ| * Ma * κ * δ :=
      (abs_sub _ _).trans ((add_le_add (hU_lip (φ + t)) (hU_lip φ)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (inv_pos.mpr hΓ_pos).le)
      (Real.exp_pos _).le).trans_eq (by dsimp only [c₀]; ring)
  have hK_bound : ∀ (rc rs : ℕ → ℝ), (∀ k ∈ Finset.Icc 1 n, |rc k| ≤ κ ∧ |rs k| ≤ κ) →
      ∀ φ : ℝ, 2 * π * Real.exp (-M₀) ≤ selfConsistKernel Γ (homogPotential F h γ 1 n a rc rs) φ ∧
        selfConsistKernel Γ (homogPotential F h γ 1 n a rc rs) φ ≤ 2 * π * Real.exp M₀ := by
    intro rc rs hrs φ; rw [selfConsistKernel_eq_shift]
    have hc : Continuous (fun t : ℝ ↦ Real.exp (Γ⁻¹ *
        (homogPotential F h γ 1 n a rc rs (φ + t) - homogPotential F h γ 1 n a rc rs φ))) := by
      simp only [homogPotential_def]; fun_prop
    have hbd : ∀ t ∈ Set.Icc 0 (2 * π), |Γ⁻¹ * (homogPotential F h γ 1 n a rc rs (φ + t) -
        homogPotential F h γ 1 n a rc rs φ)| ≤ M₀ := fun t ht ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hΓ_pos)]
      exact (mul_le_mul hΓ_ge (hU_diff_bound rc rs hrs φ t (Set.Icc_subset_uIcc ht))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M₀)
    have hc_lo : 2 * π * Real.exp (-M₀) = ∫ _ in (0 : ℝ)..(2 * π), Real.exp (-M₀) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hc_hi : ∫ _ in (0 : ℝ)..(2 * π), Real.exp M₀ = 2 * π * Real.exp M₀ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact ⟨hc_lo.trans_le <| intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (intervalIntegrable_const (c := Real.exp (-M₀))) (hc.intervalIntegrable 0 (2 * π))
        fun t ht ↦ Real.exp_le_exp.mpr (abs_le.mp (hbd t ht)).1,
      (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hc.intervalIntegrable 0 (2 * π)) (intervalIntegrable_const (c := Real.exp M₀))
        fun t ht ↦ Real.exp_le_exp.mpr (abs_le.mp (hbd t ht)).2).trans_eq hc_hi⟩
  have hK₁_cont : Continuous K₁ := continuous_selfConsistKernel F h γ 1 Γ n a _ _
  have hK₂_cont : Continuous K₂ := continuous_selfConsistKernel F h γ 1 Γ n a _ _
  have hZ_lo : ∀ (rc rs : ℕ → ℝ) (hrs : ∀ k ∈ Finset.Icc 1 n, |rc k| ≤ κ ∧ |rs k| ≤ κ),
      (2 * π) ^ 2 * Real.exp (-M₀) ≤
        ∫ φ in (0 : ℝ)..(2 * π), selfConsistKernel Γ (homogPotential F h γ 1 n a rc rs) φ := by
    intro rc rs hrs
    have hconst : (2 * π) ^ 2 * Real.exp (-M₀) =
        ∫ _ in (0 : ℝ)..(2 * π), 2 * π * Real.exp (-M₀) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    exact hconst.trans_le <| intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (intervalIntegrable_const (c := 2 * π * Real.exp (-M₀)))
      ((continuous_selfConsistKernel F h γ 1 Γ n a rc rs).intervalIntegrable 0 (2 * π))
      fun φ _ ↦ (hK_bound rc rs hrs φ).1
  have hZ₁_pos : 0 < Z₁ := lt_of_lt_of_le (by positivity) (hZ_lo r_c₁ r_s₁ hr₁)
  have hZ₂_pos : 0 < Z₂ := lt_of_lt_of_le (by positivity) (hZ_lo r_c₂ r_s₂ hr₂)
  have hZ_diff : |Z₁ - Z₂| ≤ 2 * π * (L_K * Γ⁻¹ * δ) := by
    rw [show Z₁ - Z₂ = ∫ φ in (0 : ℝ)..(2 * π), (K₁ φ - K₂ φ) from
      (intervalIntegral.integral_sub (hK₁_cont.intervalIntegrable 0 (2 * π))
        (hK₂_cont.intervalIntegrable 0 (2 * π))).symm]
    exact (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans <|
      (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        ((hK₁_cont.sub hK₂_cont).abs.intervalIntegrable 0 (2 * π))
        (intervalIntegrable_const (c := L_K * Γ⁻¹ * δ)) fun φ _ ↦ hK_diff φ).trans_eq
        (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
  have hinv_le : ∀ {Z : ℝ}, 0 < Z → (2 * π) ^ 2 * Real.exp (-M₀) ≤ Z →
      Z⁻¹ ≤ ((2 * π) ^ 2)⁻¹ * Real.exp M₀ := fun {Z} hZp hZl ↦ by
    rw [inv_le_iff_one_le_mul₀ hZp]
    have h1 : (1 : ℝ) = ((2 * π) ^ 2)⁻¹ * Real.exp M₀ * ((2 * π) ^ 2 * Real.exp (-M₀)) := by
      rw [Real.exp_neg]; field_simp [Real.two_pi_pos.ne']
    exact h1.trans_le (by gcongr)
  have hinv1 := hinv_le hZ₁_pos (hZ_lo r_c₁ r_s₁ hr₁)
  have hinv2 := hinv_le hZ₂_pos (hZ_lo r_c₂ r_s₂ hr₂)
  have h2pi_inv_le : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hpt : ∀ θ : ℝ, |Z₁⁻¹ * K₁ θ - Z₂⁻¹ * K₂ θ| ≤ (2 * π)⁻¹ * C₂ * Γ⁻¹ * δ := fun θ ↦ by
    rw [show Z₁⁻¹ * K₁ θ - Z₂⁻¹ * K₂ θ = Z₁⁻¹ * (K₁ θ - K₂ θ) + K₂ θ * (Z₁⁻¹ - Z₂⁻¹) by ring]
    have ht1 : |Z₁⁻¹ * (K₁ θ - K₂ θ)| ≤ (2 * π)⁻¹ * Real.exp M₀ * (L_K * Γ⁻¹ * δ) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hZ₁_pos)]
      have hsq : ((2 * π) ^ 2)⁻¹ ≤ (2 * π)⁻¹ :=
        inv_anti₀ Real.two_pi_pos (by nlinarith [Real.two_le_pi])
      exact (mul_le_mul hinv1 (hK_diff θ) (abs_nonneg _) (by positivity)).trans (by gcongr)
    have ht2 : |K₂ θ * (Z₁⁻¹ - Z₂⁻¹)| ≤ (2 * π)⁻¹ * Real.exp (3 * M₀) * (L_K * Γ⁻¹ * δ) := by
      have hK₂_pos : 0 < K₂ θ := lt_of_lt_of_le (by positivity) (hK_bound r_c₂ r_s₂ hr₂ θ).1
      rw [abs_mul, abs_of_pos hK₂_pos,
        show Z₁⁻¹ - Z₂⁻¹ = (Z₂ - Z₁) / (Z₁ * Z₂) by field_simp [hZ₁_pos.ne', hZ₂_pos.ne'],
        abs_div, abs_of_pos (mul_pos hZ₁_pos hZ₂_pos), abs_sub_comm]
      have h2pi_eq : (2 * π) * ((2 * π) ^ 2)⁻¹ * ((2 * π) ^ 2)⁻¹ * (2 * π) =
          (2 * π)⁻¹ * (2 * π)⁻¹ := by
        field_simp [Real.two_pi_pos.ne']
      calc K₂ θ * (|Z₁ - Z₂| / (Z₁ * Z₂)) = K₂ θ * Z₁⁻¹ * Z₂⁻¹ * |Z₁ - Z₂| := by ring
        _ ≤ (2 * π * Real.exp M₀) * (((2 * π) ^ 2)⁻¹ * Real.exp M₀) *
              (((2 * π) ^ 2)⁻¹ * Real.exp M₀) * (2 * π * (L_K * Γ⁻¹ * δ)) := by
            gcongr; exact (hK_bound r_c₂ r_s₂ hr₂ θ).2
        _ = ((2 * π) * ((2 * π) ^ 2)⁻¹ * ((2 * π) ^ 2)⁻¹ * (2 * π)) *
              (Real.exp M₀ * Real.exp M₀ * Real.exp M₀) * (L_K * Γ⁻¹ * δ) := by ring
        _ = (2 * π)⁻¹ * (2 * π)⁻¹ * Real.exp (3 * M₀) * (L_K * Γ⁻¹ * δ) := by
            have hexp3 : Real.exp M₀ * Real.exp M₀ * Real.exp M₀ = Real.exp (3 * M₀) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            rw [h2pi_eq, hexp3]
        _ ≤ (2 * π)⁻¹ * Real.exp (3 * M₀) * (L_K * Γ⁻¹ * δ) := by
            have hm : (2 * π)⁻¹ * (2 * π)⁻¹ ≤ (2 * π)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left h2pi_inv_le (inv_nonneg.mpr Real.two_pi_pos.le)
            rw [mul_one] at hm; gcongr
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp only [C₂]; ring))
  rw [norm_lp_one_eq_integral_abs]
  have hcoe₁ := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure (AddCircle (2 * π)))
    (momentSelfConsistFun F h γ Γ n a r_c₁ r_s₁)
  have hcoe₂ := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (volume : Measure (AddCircle (2 * π)))
    (momentSelfConsistFun F h γ Γ n a r_c₂ r_s₂)
  have hsub := Lp.coeFn_sub
    (ContinuousMap.toLp 1 (volume : Measure (AddCircle (2 * π))) ℝ
      (momentSelfConsistFun F h γ Γ n a r_c₁ r_s₁))
    (ContinuousMap.toLp 1 (volume : Measure (AddCircle (2 * π))) ℝ
      (momentSelfConsistFun F h γ Γ n a r_c₂ r_s₂))
  have hae : (fun θ : AddCircle (2 * π) ↦
      |(ContinuousMap.toLp 1 volume ℝ (momentSelfConsistFun F h γ Γ n a r_c₁ r_s₁) -
        ContinuousMap.toLp 1 volume ℝ (momentSelfConsistFun F h γ Γ n a r_c₂ r_s₂)) θ|) =ᵐ[volume]
      fun θ ↦ |momentSelfConsistFun F h γ Γ n a r_c₁ r_s₁ θ -
        momentSelfConsistFun F h γ Γ n a r_c₂ r_s₂ θ| := by
    filter_upwards [hsub, hcoe₁, hcoe₂] with θ hsubθ h1 h2
    rw [hsubθ, Pi.sub_apply, h1, h2]
  rw [integral_congr_ae hae, ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
  have hint_fn : Continuous (fun θ : ℝ ↦
      |momentSelfConsistFun F h γ Γ n a r_c₁ r_s₁ (θ : AddCircle (2 * π)) -
        momentSelfConsistFun F h γ Γ n a r_c₂ r_s₂ (θ : AddCircle (2 * π))|) := by
    simp_rw [momentSelfConsistFun_coe]
    exact ((hK₁_cont.const_mul Z₁⁻¹).sub (hK₂_cont.const_mul Z₂⁻¹)).abs
  refine (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (hint_fn.intervalIntegrable 0 (2 * π))
    (intervalIntegrable_const (c := (2 * π)⁻¹ * C₂ * Γ⁻¹ * δ)) fun θ _ ↦ by
      simpa only [momentSelfConsistFun_coe] using hpt θ).trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    ← mul_assoc (2 * π), ← mul_assoc (2 * π), ← mul_assoc (2 * π),
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Uniform `C₂ Γ⁻¹` Lipschitz bound for `spatialSelfConsistMap` on `SpatialProbDensity` for all
`Γ ≥ 1`. -/
theorem norm_spatialSelfConsistMap_sub_le (F h γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) {κ : ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK_int : ∀ x, Integrable (K x)) (hK_bound : ∀ x, ∫ x', |K x x'| ≤ κ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {Γ : ℝ}, 1 ≤ Γ →
      ∀ ρ ∈ SpatialProbDensity, ∀ ρ' ∈ SpatialProbDensity,
        ‖spatialSelfConsistMap F h γ Γ n a K hK_meas ρ -
            spatialSelfConsistMap F h γ Γ n a K hK_meas ρ'‖ ≤
          C₂ * Γ⁻¹ * ‖ρ - ρ'‖ := by
  have hκ : 0 ≤ κ := (integral_nonneg fun _ ↦ abs_nonneg _).trans (hK_bound 0)
  let Ma : ℝ := ∑ k ∈ Finset.Icc 1 n, |a k|
  let M₀ : ℝ := |F| * (2 * π) + 2 * |h| + 4 * |γ| * κ * Ma
  let L_K : ℝ := 8 * π * |γ| * κ * Ma * Real.exp M₀
  let C₂ : ℝ := (Real.exp M₀ + Real.exp (3 * M₀)) * L_K
  refine ⟨C₂, by positivity, fun {Γ} hΓ ρ hρ ρ' hρ' ↦ ?_⟩
  have hslice_lip : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖spatialSelfConsistSlice F h γ Γ n a K ρ x -
          spatialSelfConsistSlice F h γ Γ n a K ρ' x‖ ≤ C₂ * Γ⁻¹ * ‖ρ - ρ'‖ := fun x ↦ by
    have hfun_eq : ∀ (σ : SpatialLInfL1),
        spatialSelfConsistSlice F h γ Γ n a K σ x =
          ContinuousMap.toLp 1 volume ℝ (momentSelfConsistFun F h γ Γ n a
            (fun k ↦ convolvedCosMoment K (fun y θ ↦ σ y θ) k x)
            (fun k ↦ convolvedSinMoment K (fun y θ ↦ σ y θ) k x)) := fun σ ↦ by
      rw [spatialSelfConsistSlice_def]; congr 1
    rw [hfun_eq ρ, hfun_eq ρ']
    exact norm_momentSelfConsistLp_sub_le F h γ κ hκ n a hΓ _ _ _ _
      (fun k _ ↦ ⟨abs_convolvedCosMoment_le K hK_int hK_bound hρ k x,
        abs_convolvedSinMoment_le K hK_int hK_bound hρ k x⟩)
      (fun k _ ↦ ⟨abs_convolvedCosMoment_le K hK_int hK_bound hρ' k x,
        abs_convolvedSinMoment_le K hK_int hK_bound hρ' k x⟩)
      (norm_nonneg _)
      (fun k _ ↦ ⟨by simpa only [Real.norm_eq_abs] using
          norm_convolvedCosMoment_sub_le K hK_int hK_bound ρ ρ' k x,
        by simpa only [Real.norm_eq_abs] using
          norm_convolvedSinMoment_sub_le K hK_int hK_bound ρ ρ' k x⟩)
  have hae_bd : ∀ᵐ x,
      ‖(spatialSelfConsistMap F h γ Γ n a K hK_meas ρ -
          spatialSelfConsistMap F h γ Γ n a K hK_meas ρ') x‖ ≤ C₂ * Γ⁻¹ * ‖ρ - ρ'‖ := by
    filter_upwards [Lp.coeFn_sub (spatialSelfConsistMap F h γ Γ n a K hK_meas ρ)
      (spatialSelfConsistMap F h γ Γ n a K hK_meas ρ'),
      spatialSelfConsistMap_ae_eq F h γ Γ n a K hK_meas ρ,
      spatialSelfConsistMap_ae_eq F h γ Γ n a K hK_meas ρ'] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]; exact hslice_lip x
  have hΓ_pos : 0 < Γ := zero_lt_one.trans_le hΓ
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hae_bd)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Existence and uniqueness of the spatially dependent stationary state in `L^∞(ℝ²; L¹(𝕋))` for
sufficiently large diffusion `Γ` (Remark following `eq:self-consist-full`). -/
theorem existsUnique_spatialSelfConsistMap (F h γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) {κ : ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK_int : ∀ x, Integrable (K x)) (hK_bound : ∀ x, ∫ x', |K x x'| ≤ κ) :
    ∃ Γ₀ > 0, ∀ Γ > Γ₀, ∃! ρ : SpatialProbDensity,
      spatialSelfConsistMap F h γ Γ n a K hK_meas ρ.1 = ρ.1 := by
  obtain ⟨C₂, hC₂_nonneg, hLip⟩ :=
    norm_spatialSelfConsistMap_sub_le F h γ n a K hK_meas hK_int hK_bound
  refine ⟨max (1 : ℝ) (2 * C₂), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun Γ hΓ ↦ ?_⟩
  have hΓ_ge_one : 1 ≤ Γ := ((le_max_left _ _).trans_lt hΓ).le
  have hΓ_gt_twoC : 2 * C₂ < Γ := (le_max_right _ _).trans_lt hΓ
  have hΓ_pos : 0 < Γ := zero_lt_one.trans_le hΓ_ge_one
  let L : NNReal := ⟨C₂ * Γ⁻¹, by positivity⟩
  have hL_lt : L < 1 := by
    change C₂ * Γ⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_one hΓ_pos]
    linarith
  let Φ : SpatialProbDensity → SpatialProbDensity := fun ρ ↦
    ⟨spatialSelfConsistMap F h γ Γ n a K hK_meas ρ.1,
     spatialSelfConsistMap_mem_spatialProbDensity F h γ Γ n a K hK_meas ρ.1⟩
  have hΦ_contr : ContractingWith L Φ := by
    refine ⟨hL_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact hLip hΓ_ge_one x.1 x.2 y.1 y.2
  have hcomp : CompleteSpace SpatialProbDensity := isComplete_spatialProbDensity.completeSpace_coe
  let cUnif : C(AddCircle (2 * π), ℝ) := ContinuousMap.const _ uniformDensity
  let σ_unif : Lp ℝ 1 (volume : Measure (AddCircle (2 * π))) :=
    ContinuousMap.toLp 1 volume ℝ cUnif
  have hσ_mem : σ_unif ∈ ProbDensity := by
    rw [probDensity_mem_iff]
    have hcoe := ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ)
      (volume : Measure (AddCircle (2 * π))) cUnif
    refine ⟨hcoe.mono fun _ hθ ↦ ?_, ?_⟩
    · rw [hθ]; exact (inv_pos.mpr Real.two_pi_pos).le
    · rw [integral_congr_ae hcoe, ← AddCircle.intervalIntegral_preimage (2 * π) 0]
      simp [cUnif, uniformDensity_def]; field_simp [Real.pi_ne_zero]
  let ρ_unif : SpatialProbDensity :=
    ⟨(memLp_top_const σ_unif).toLp _,
     (memLp_top_const σ_unif).coeFn_toLp.mono fun _ hx ↦ by dsimp only at hx; rwa [hx]⟩
  have hne : Nonempty SpatialProbDensity := ⟨ρ_unif⟩
  refine ⟨hΦ_contr.fixedPoint Φ, congrArg Subtype.val hΦ_contr.fixedPoint_isFixedPt,
    fun y hy ↦ hΦ_contr.fixedPoint_unique (Subtype.ext hy)⟩

/-! ### Concrete intended-domain interaction kernels -/

/-- Disk interaction kernel `K_R(x, x') = 𝟙_{|x - x'| ≤ R}` on `ℝ² × ℝ²`. -/
def diskKernel (R : ℝ) (x x' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if dist x x' ≤ R then 1 else 0

theorem diskKernel_def (R : ℝ) (x x' : EuclideanSpace ℝ (Fin 2)) :
    diskKernel R x x' = if dist x x' ≤ R then 1 else 0 := rfl

theorem aestronglyMeasurable_diskKernel (R : ℝ) :
    AEStronglyMeasurable (Function.uncurry (diskKernel R)) (volume.prod volume) := by
  have hs : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      dist p.1 p.2 ≤ R} :=
    (isClosed_Iic.preimage (continuous_fst.dist continuous_snd)).measurableSet
  have heq : Function.uncurry (diskKernel R) =
      Set.indicator {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        dist p.1 p.2 ≤ R} (fun _ ↦ (1 : ℝ)) := by
    ext ⟨x, x'⟩
    simp only [Function.uncurry_apply_pair, diskKernel_def, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [heq]
  exact measurable_const.indicator hs |>.aestronglyMeasurable

theorem integrable_diskKernel (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (diskKernel R x) := by
  have heq : diskKernel R x = (Metric.closedBall x R).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x'; by_cases h : dist x x' ≤ R <;> simp [diskKernel_def, h, dist_comm]
  rw [heq, integrable_indicator_iff measurableSet_closedBall]
  by_cases hR : 0 ≤ R
  · refine integrableOn_const (by rw [EuclideanSpace.volume_closedBall_fin_two]; finiteness)
  · rw [Metric.closedBall_eq_empty.mpr (not_le.mp hR)]; exact integrableOn_empty

theorem integral_abs_diskKernel_le {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ x', |diskKernel R x x'| ≤ π * R ^ 2 := by
  have heq : (fun x' ↦ |diskKernel R x x'|) =
      (Metric.closedBall x R).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x'; by_cases h : dist x x' ≤ R <;> simp [diskKernel_def, h, dist_comm]
  rw [heq, integral_indicator measurableSet_closedBall, kappa_unnormalised_disk x hR]

theorem existsUnique_spatialSelfConsistMap_disk (F h γ R : ℝ) (hR : 0 ≤ R) (n : ℕ) (a : ℕ → ℝ) :
    ∃ Γ₀ > 0, ∀ Γ > Γ₀, ∃! ρ : SpatialProbDensity,
      spatialSelfConsistMap F h γ Γ n a (diskKernel R) (aestronglyMeasurable_diskKernel R) ρ.1 =
        ρ.1 :=
  existsUnique_spatialSelfConsistMap F h γ n a (diskKernel R)
    (aestronglyMeasurable_diskKernel R) (integrable_diskKernel R) (integral_abs_diskKernel_le hR)

/-- The unit square `[0, 1]² ⊂ ℝ²` for spatially confined bounded kernels. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1}

theorem unitSquare_def :
    unitSquare = {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

theorem measurableSet_unitSquare : MeasurableSet unitSquare := by
  have heq : unitSquare =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [unitSquare_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_true_left]
  rw [heq]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (PiLp.volume_preserving_ofLp (Fin 2)).measurable

theorem volume_unitSquare : (volume : Measure (EuclideanSpace ℝ (Fin 2))) unitSquare = 1 := by
  have heq : unitSquare =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [unitSquare_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_true_left]
  rw [heq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc]

theorem integrable_of_bounded_unitSquare
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_slice : ∀ x, AEStronglyMeasurable (K x) volume)
    {M : ℝ} (hK_bdd : ∀ x x', |K x x'| ≤ M)
    (hK_supp : ∀ x x', x' ∉ unitSquare → K x x' = 0)
    (x : EuclideanSpace ℝ (Fin 2)) : Integrable (K x) := by
  classical
  have hM_int : Integrable (unitSquare.indicator (fun _ ↦ M)) := by
    rw [integrable_indicator_iff measurableSet_unitSquare]
    exact integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  refine hM_int.mono (hK_slice x) (Eventually.of_forall fun x' ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Set.indicator_apply]
  split_ifs with hx'
  · exact (hK_bdd x x').trans (le_abs_self M)
  · simp [hK_supp x x' hx']

theorem integral_abs_le_of_bounded_unitSquare
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_slice : ∀ x, AEStronglyMeasurable (K x) volume)
    {M : ℝ} (hK_bdd : ∀ x x', |K x x'| ≤ M)
    (hK_supp : ∀ x x', x' ∉ unitSquare → K x x' = 0)
    (x : EuclideanSpace ℝ (Fin 2)) : ∫ x', |K x x'| ≤ M := by
  classical
  have hint := integrable_of_bounded_unitSquare K hK_slice hK_bdd hK_supp x
  have hM_int : Integrable (unitSquare.indicator (fun _ ↦ M)) := by
    rw [integrable_indicator_iff measurableSet_unitSquare]
    exact integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  calc ∫ x', |K x x'|
      ≤ ∫ x', unitSquare.indicator (fun _ ↦ M) x' := by
        refine integral_mono hint.abs hM_int fun x' ↦ ?_
        rw [Set.indicator_apply]; split_ifs with hx'
        · exact hK_bdd x x'
        · simp [hK_supp x x' hx']
    _ = M := by
        rw [integral_indicator measurableSet_unitSquare, setIntegral_const, smul_eq_mul,
          Measure.real_def, volume_unitSquare, ENNReal.toReal_one, one_mul]

theorem existsUnique_spatialSelfConsistMap_unitSquare (F h γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK_slice : ∀ x, AEStronglyMeasurable (K x) volume)
    {M : ℝ} (hK_bdd : ∀ x x', |K x x'| ≤ M)
    (hK_supp : ∀ x x', x' ∉ unitSquare → K x x' = 0) :
    ∃ Γ₀ > 0, ∀ Γ > Γ₀, ∃! ρ : SpatialProbDensity,
      spatialSelfConsistMap F h γ Γ n a K hK_meas ρ.1 = ρ.1 :=
  existsUnique_spatialSelfConsistMap F h γ n a K hK_meas
    (integrable_of_bounded_unitSquare K hK_slice hK_bdd hK_supp)
    (integral_abs_le_of_bounded_unitSquare K hK_slice hK_bdd hK_supp)

/-! ### Monochromatic disk interaction bridges and concrete non-vacuity witnesses -/

private theorem multichromaticInteraction_monochromatic_disk_sum (R : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    (∑ k ∈ Finset.Icc (1 : ℕ) 1, (k : ℝ) * (fun _ : ℕ ↦ (1 : ℝ)) k *
      ∫ x' : EuclideanSpace ℝ (Fin 2), ∫ θ' : AddCircle (2 * π),
        diskKernel R x x' * (circleSin k (θ - θ') * ρ x' θ')) =
      interactionNumerator R ρ x θ := by
  classical
  rw [Finset.Icc_self 1, Finset.sum_singleton, Nat.cast_one, Int.ofNat_one, one_mul, one_mul,
    interactionNumerator_def]
  have hinner : (fun x' : EuclideanSpace ℝ (Fin 2) ↦
      ∫ θ' : AddCircle (2 * π), diskKernel R x x' * (circleSin 1 (θ - θ') * ρ x' θ')) =
      (Metric.closedBall x R).indicator
        (fun y ↦ ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * ρ y θ') := by
    ext x'
    rw [diskKernel_def, Set.indicator_apply, Metric.mem_closedBall, dist_comm]
    split_ifs with h
    · simp only [one_mul]
    · simp only [zero_mul, integral_zero]
  rw [hinner, integral_indicator measurableSet_closedBall]

/-- For `n = 1`, `a = fun _ ↦ 1`, and `K = diskKernel R`, the unnormalised multichromatic
interaction reduces identically to `alignmentInteraction .unnormalised R`. -/
theorem multichromaticInteraction_unnormalised_monochromatic_disk (R : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    multichromaticInteraction .unnormalised R 1 (fun _ ↦ 1) (diskKernel R) ρ x θ =
      alignmentInteraction .unnormalised R ρ x θ := by
  rw [multichromaticInteraction_def, multichromaticInteraction_monochromatic_disk_sum,
    alignmentInteraction_def, normalisationFactor_def, inv_one, one_mul, div_one]

/-- For `n = 1`, `a = fun _ ↦ 1`, and `K = diskKernel R`, the fully normalised multichromatic
interaction reduces identically to `alignmentInteraction .full R`. -/
theorem multichromaticInteraction_full_monochromatic_disk (R : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    multichromaticInteraction .full R 1 (fun _ ↦ 1) (diskKernel R) ρ x θ =
      alignmentInteraction .full R ρ x θ := by
  rw [multichromaticInteraction_def, multichromaticInteraction_monochromatic_disk_sum,
    alignmentInteraction_def, div_eq_inv_mul]

/-- When `0 < R` and every `x'`-slice has unit angular mass, the fully normalised monochromatic
disk interaction equals `(π * R ^ 2)⁻¹` times the unnormalised interaction. -/
theorem multichromaticInteraction_full_monochromatic_disk_of_unit_mass {R : ℝ} (hR : 0 < R)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (hρ_mass : ∀ x', ∫ θ' : AddCircle (2 * π), ρ x' θ' = 1)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    multichromaticInteraction .full R 1 (fun _ ↦ 1) (diskKernel R) ρ x θ =
      (π * R ^ 2)⁻¹ * alignmentInteraction .unnormalised R ρ x θ := by
  rw [multichromaticInteraction_full_monochromatic_disk, alignmentInteraction_def,
    alignmentInteraction_def, normalisationFactor_def, normalisationFactor_def, div_one]
  simp only [hρ_mass, kappa_unnormalised_disk x hR.le, div_eq_inv_mul]

/-- Non-vacuity witness for `stationary_fp_v0_iff_self_consist_full` at `(R, F, h, γ, Γ, n) =
(1, 1, 0, 1, 1, 1)`, `a = fun _ ↦ 1`, `K = diskKernel 1`, and the uniform density `ρ₀ = 1 / (2π)`,
verifying all hypotheses and both sides of the stationary PDE / self-consistency equivalence. -/
theorem nonvacuity_stationary_fp_v0 :
    (∀ t x θ, fpOperator 0 1 0 1 1
        (multichromaticInteraction .unnormalised 1 1 (fun _ ↦ 1) (diskKernel 1))
        (fun _ _ _ ↦ uniformDensity) t x θ = 0) ∧
      (∀ x (θ : ℝ), (uniformDensity : ℝ) =
        (∫ φ in (0 : ℝ)..(2 * π),
          selfConsistKernel 1 (spatialPotential 1 0 1 1 (fun _ ↦ 1) (diskKernel 1)
            (fun _ _ ↦ uniformDensity) x) φ)⁻¹ *
          selfConsistKernel 1 (spatialPotential 1 0 1 1 (fun _ ↦ 1) (diskKernel 1)
            (fun _ _ ↦ uniformDensity) x) θ) := by
  let ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ := fun _ _ ↦ uniformDensity
  let g : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ uniformDensity
  have hρ_coe : ∀ x (θ : ℝ), ρ x (θ : AddCircle (2 * π)) = g x θ := fun _ _ ↦ rfl
  have hg_der : ∀ x θ, HasDerivAt (g x) ((0 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) x θ) θ :=
    fun _ θ ↦ hasDerivAt_const θ uniformDensity
  have hg'_der : ∀ x θ,
      HasDerivAt ((0 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) x θ) θ :=
    fun _ θ ↦ hasDerivAt_const θ 0
  have hρ_mass : ∀ x, ∫ θ : AddCircle (2 * π), ρ x θ = 1 := fun _ ↦ by
    rw [← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, uniformDensity_def,
      mul_inv_cancel₀ Real.two_pi_pos.ne']
  have hC : ∀ x, ∀ k ∈ Finset.Icc (1 : ℕ) 1,
      Integrable (fun x' ↦ diskKernel 1 x x' * cosMoment k (ρ x')) :=
    fun x k _ ↦ (integrable_diskKernel 1 x).mul_const (cosMoment k (fun _ ↦ uniformDensity))
  have hS : ∀ x, ∀ k ∈ Finset.Icc (1 : ℕ) 1,
      Integrable (fun x' ↦ diskKernel 1 x x' * sinMoment k (ρ x')) :=
    fun x k _ ↦ (integrable_diskKernel 1 x).mul_const (sinMoment k (fun _ ↦ uniformDensity))
  have hIff := stationary_fp_v0_iff_self_consist_full 1 1 0 1 zero_lt_one 1 (fun _ ↦ 1)
    (diskKernel 1) ρ g 0 0 hρ_coe hg_der hg'_der hρ_mass hC hS
  have hLHS : ∀ t x θ, fpOperator 0 1 0 1 1
      (multichromaticInteraction .unnormalised 1 1 (fun _ ↦ 1) (diskKernel 1))
      (fun _ _ _ ↦ uniformDensity) t x θ = 0 := fun t x θ ↦ by
    have hIop : multichromaticInteraction .unnormalised 1 1 (fun _ ↦ 1) (diskKernel 1) =
        alignmentInteraction .unnormalised 1 := by
      ext ρ' y φ
      exact multichromaticInteraction_unnormalised_monochromatic_disk 1 ρ' y φ
    rw [hIop]
    exact fpOperator_uniform_zero .unnormalised 1 0 1 1 1 t x θ
  exact ⟨hLHS, hIff.mp hLHS⟩

/-- Non-vacuity witness for `existsUnique_spatialSelfConsistMap_disk` at `(F, h, γ, R, n) =
(1, 1, 1, 1, 1)` and `a = fun _ ↦ 1`. -/
theorem nonvacuity_spatialSelfConsist_disk :
    ∃ Γ₀ > 0, ∀ Γ > Γ₀, ∃! ρ : SpatialProbDensity,
      spatialSelfConsistMap 1 1 1 Γ 1 (fun _ ↦ 1) (diskKernel 1)
        (aestronglyMeasurable_diskKernel 1) ρ.1 = ρ.1 :=
  existsUnique_spatialSelfConsistMap_disk 1 1 1 1 zero_le_one 1 (fun _ ↦ 1)

/-- Measurability of the unit-square indicator kernel `1_{[0, 1]² × [0, 1]²}` on `ℝ² × ℝ²`. -/
theorem aestronglyMeasurable_unitSquareIndicatorKernel :
    AEStronglyMeasurable
      (Function.uncurry fun x x' : EuclideanSpace ℝ (Fin 2) ↦
        if (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∧
            (0 ≤ x' 0 ∧ x' 0 ≤ 1 ∧ 0 ≤ x' 1 ∧ x' 1 ≤ 1) then
          (1 : ℝ)
        else 0)
      (volume.prod volume) := by
  classical
  have hs : MeasurableSet
      (unitSquare ×ˢ unitSquare :
        Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
    measurableSet_unitSquare.prod measurableSet_unitSquare
  have heq :
      (Function.uncurry fun x x' : EuclideanSpace ℝ (Fin 2) ↦
        if (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∧
            (0 ≤ x' 0 ∧ x' 0 ≤ 1 ∧ 0 ≤ x' 1 ∧ x' 1 ≤ 1) then
          (1 : ℝ)
        else 0) =
      (unitSquare ×ˢ unitSquare).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ⟨x, x'⟩
    have hmem : ∀ y : EuclideanSpace ℝ (Fin 2),
        y ∈ unitSquare ↔ (0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1) := fun y ↦ by
      simp only [unitSquare_def, Set.mem_ofPred_eq, Fin.forall_fin_two, Set.mem_Icc]
      tauto
    simp only [Function.uncurry_apply_pair, Set.indicator_apply, Set.mem_prod, hmem]
  rw [heq]
  exact (measurable_const.indicator hs).aestronglyMeasurable

/-- Non-vacuity witness for `existsUnique_spatialSelfConsistMap_unitSquare` on the bounded kernel
`K(x, x') = 𝟙_{x ∈ [0, 1]² ∧ x' ∈ [0, 1]²}` with `M = 1` and `(F, h, γ, n, a) =
(1, 1, 1, 1, fun _ ↦ 1)`. -/
theorem nonvacuity_spatialSelfConsist_unitSquare :
    let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x x' ↦
        if (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∧
            (0 ≤ x' 0 ∧ x' 0 ≤ 1 ∧ 0 ≤ x' 1 ∧ x' 1 ≤ 1) then
          1
        else 0
    ∃ Γ₀ > 0, ∀ Γ > Γ₀, ∃! ρ : SpatialProbDensity,
      spatialSelfConsistMap 1 1 1 Γ 1 (fun _ ↦ 1) K
        aestronglyMeasurable_unitSquareIndicatorKernel ρ.1 = ρ.1 := by
  classical
  intro K
  have hmem : ∀ y : EuclideanSpace ℝ (Fin 2),
      y ∈ unitSquare ↔ (0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1) := fun y ↦ by
    simp only [unitSquare_def, Set.mem_ofPred_eq, Fin.forall_fin_two, Set.mem_Icc]
    tauto
  have hK_slice : ∀ x, AEStronglyMeasurable (K x) volume := fun x ↦ by
    by_cases hx : x ∈ unitSquare
    · have heq : K x = unitSquare.indicator (fun _ ↦ (1 : ℝ)) := by
        ext x'; simp only [K, ← hmem, hx, true_and, Set.indicator_apply]
      rw [heq]
      exact (measurable_const.indicator measurableSet_unitSquare).aestronglyMeasurable
    · have heq : K x = fun _ ↦ (0 : ℝ) := by
        ext x'; simp only [K, ← hmem, hx, false_and, ↓reduceIte]
      rw [heq]
      exact aestronglyMeasurable_const
  have hK_bdd : ∀ x x', |K x x'| ≤ 1 := fun x x' ↦ by
    dsimp only [K]; split_ifs <;> norm_num
  have hK_supp : ∀ x x', x' ∉ unitSquare → K x x' = 0 := fun x x' hx' ↦ by
    dsimp only [K]; simp only [← hmem, hx', and_false, ↓reduceIte]
  exact existsUnique_spatialSelfConsistMap_unitSquare 1 1 1 1 (fun _ ↦ 1) K
    aestronglyMeasurable_unitSquareIndicatorKernel hK_slice hK_bdd hK_supp

end Papers.arxiv_2603_18185
