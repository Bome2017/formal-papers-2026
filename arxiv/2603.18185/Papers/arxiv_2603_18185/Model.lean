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
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2603_18185.CircleHarmonics

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tilted Kuramoto–Vicsek Model, Normalisations, and Homogeneous Self-Consistency

Formalization of Sections 2.1–2.3.1 of Bertoli, Goddard, and Pavliotis (`arXiv:2603.18185v1`):

* Section 2.1 (`subsec:particle`): particle-level position and orientation drifts
  (`posDrift`, `angleDrift`), co-rotating frame invariance at `h = 0`
  (`angleDrift_zero_h_add_const`), and the mean-field Fokker–Planck PDE (`fpOperator`).
* Section 2.2 (`subsec:normalisations`): the four normalisation variants
  (`AlignmentNormalisation`: fully normalised, unnormalised, partial in `θ`, partial in `x`)
  and stationarity of the uniform density `ρ₀ = 1 / (2π)` at `h = 0` (`fpOperator_uniform_zero`).
* Section 2.3.1 (`subsubsec:homog-reduction`): multichromatic interaction potential, factorisation
  of the spatially homogeneous interaction (`homogInteraction_factor`), disk-volume normalisation
  weights (`kappa_unnormalised_disk`, `kappa_full_homog`), ODE-to-integral equivalence
  (`stationary_fp_homog_iff_self_consist`, `fpOperator_homog_iff_self_consist`), and periodic
  representation `ℐ(θ)` (`periodic_calI`).

## Main declarations

* `Papers.«arxiv-2603.18185».AlignmentNormalisation`, `alignmentInteraction`: the four
  normalisations of the alignment interaction on `ℝ² × AddCircle (2π)`.
* `Papers.«arxiv-2603.18185».fpOperator_uniform_zero`: stationarity of `1 / (2π)` at `h = 0`.
* `Papers.«arxiv-2603.18185».calI`, `periodic_calI`: periodic representation (`rem:periodicity`).
* `Papers.«arxiv-2603.18185».stationary_fp_homog_iff_self_consist`: equivalence between the
  stationary Fokker–Planck ODE and the self-consistency integral equation (`eq:self-consist-homog`).
* `Papers.«arxiv-2603.18185».fpOperator_homog_iff_self_consist`: link from the full Fokker–Planck
  PDE operator to the self-consistency integral equation.

## Source correspondence

* `main_draft.tex` (lines 128–232), `arXiv:2603.18185v1`.

## Formalization notes

None for Sections 2.1–2.3.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosModel : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Section 2.1–2.2: Particle drifts, Fokker–Planck PDE, and four normalisations -/

/-- Spatial drift velocity of a particle with orientation `θ` and speed `v₀`:
`v₀ (cos θ, sin θ)` (`eq:sde-x`). -/
def posDrift (v₀ θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  v₀ • !₂[Real.cos θ, Real.sin θ]

theorem posDrift_def (v₀ θ : ℝ) : posDrift v₀ θ = v₀ • !₂[Real.cos θ, Real.sin θ] := rfl

/-- Angular drift of particle `i` in the `N`-particle tilted Kuramoto–Vicsek SDE
(`eq:sde-theta`). -/
def angleDrift (F h γ : ℝ) {N : ℕ} (Ω : Fin N → Finset (Fin N))
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  F - h * Real.sin (θ i) - γ * ∑ j ∈ Ω i, K (x i) (x j) * Real.sin (θ i - θ j)

theorem angleDrift_def (F h γ : ℝ) {N : ℕ} (Ω : Fin N → Finset (Fin N))
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) (i : Fin N) :
    angleDrift F h γ Ω K x θ i =
      F - h * Real.sin (θ i) - γ * ∑ j ∈ Ω i, K (x i) (x j) * Real.sin (θ i - θ j) := rfl

/-- When `h = 0`, passing to a co-rotating angular frame `θ_i ↦ θ_i + c` removes the tilt `F`
without changing the alignment sum (`sec:h0`, `prop:F-invariance` particle interpretation). -/
theorem angleDrift_zero_h_add_const (F γ c : ℝ) {N : ℕ} (Ω : Fin N → Finset (Fin N))
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ) (i : Fin N) :
    angleDrift F 0 γ Ω K x (fun j ↦ θ j + c) i = F + angleDrift 0 0 γ Ω K x θ i := by
  simp only [angleDrift_def, zero_mul, sub_zero, add_sub_add_right_eq_sub]
  ring

/-- The four interaction-kernel normalisation variants of Section 2.2
(`subsec:normalisations`, equations `eq:I-full-norm`–`eq:I-x-norm`). -/
inductive AlignmentNormalisation
  | full
  | unnormalised
  | partialTheta
  | partialX
  deriving DecidableEq, Repr

/-- Unnormalised alignment integral numerator on `ℝ² × AddCircle (2π)`:
`∫_{|x - x'| ≤ R} ∫_0^{2π} sin(θ - θ') ρ(x', θ') dθ' dx'`. -/
def interactionNumerator (R : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) : ℝ :=
  ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * ρ x' θ'

theorem interactionNumerator_def (R : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    interactionNumerator R ρ x θ =
      ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * ρ x' θ' :=
  rfl

/-- Normalisation factor `𝓝[ρ](x, θ)` corresponding to `AlignmentNormalisation`. -/
def normalisationFactor (norm : AlignmentNormalisation) (R : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) : ℝ :=
  match norm with
  | .full => ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), ρ x' θ'
  | .unnormalised => 1
  | .partialTheta => ∫ θ' : AddCircle (2 * π), ρ x θ'
  | .partialX => ∫ x' in Metric.closedBall x R, ρ x' θ

theorem normalisationFactor_def (norm : AlignmentNormalisation) (R : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    normalisationFactor norm R ρ x θ = match norm with
      | .full => ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), ρ x' θ'
      | .unnormalised => 1
      | .partialTheta => ∫ θ' : AddCircle (2 * π), ρ x θ'
      | .partialX => ∫ x' in Metric.closedBall x R, ρ x' θ := rfl

/-- Normalised alignment interaction operator `I[ρ](x, θ)` on `ℝ² × AddCircle (2π)`
(`eq:I-full-norm`–`eq:I-x-norm`). -/
def alignmentInteraction (norm : AlignmentNormalisation) (R : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) : ℝ :=
  interactionNumerator R ρ x θ / normalisationFactor norm R ρ x θ

theorem alignmentInteraction_def (norm : AlignmentNormalisation) (R : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    alignmentInteraction norm R ρ x θ =
      interactionNumerator R ρ x θ / normalisationFactor norm R ρ x θ := rfl

/-- Spatially and angularly uniform density `ρ₀ = 1 / (2π)`. -/
def uniformDensity : ℝ := (2 * π)⁻¹

theorem uniformDensity_def : uniformDensity = (2 * π)⁻¹ := rfl

/-- The interaction numerator vanishes identically on the uniform state `ρ₀ = 1 / (2π)`. -/
theorem interactionNumerator_uniform (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    interactionNumerator R (fun _ _ ↦ uniformDensity) x θ = 0 := by
  simp only [interactionNumerator_def, integral_mul_const, integral_circleSin_sub_left, zero_mul,
    integral_zero]

/-- On the uniform state `ρ₀ = 1 / (2π)`, the normalised interaction `I[ρ₀]` vanishes identically
for every normalisation variant (`sec:h0`). -/
@[simp]
theorem alignmentInteraction_uniform (norm : AlignmentNormalisation) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    alignmentInteraction norm R (fun _ _ ↦ uniformDensity) x θ = 0 := by
  rw [alignmentInteraction_def, interactionNumerator_uniform, zero_div]

/-- Mean-field nonlinear Fokker–Planck PDE residual (`eq:FP`) at `(t, x, θ)`:
`∂_t ρ + v₀ (cos θ, sin θ) · ∇_x ρ + ∂_θ ([F - h sin θ - γ I[ρ]] ρ) - Γ ∂_θ² ρ`. -/
def fpOperator (v₀ F h γ Γ : ℝ)
    (Iop : (EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ) →
      EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℝ :=
  let flux : ℝ → ℝ := fun φ ↦
    (F - h * Real.sin φ - γ * Iop (ρ t) x (φ : AddCircle (2 * π))) *
      ρ t x (φ : AddCircle (2 * π))
  let dρdθ : ℝ → ℝ := fun φ ↦ deriv (fun ψ : ℝ ↦ ρ t x (ψ : AddCircle (2 * π))) φ
  deriv (fun s ↦ ρ s x (θ : AddCircle (2 * π))) t
    + fderiv ℝ (fun y ↦ ρ t y (θ : AddCircle (2 * π))) x (posDrift v₀ θ)
    + deriv flux θ - Γ * deriv dρdθ θ

theorem fpOperator_def (v₀ F h γ Γ : ℝ)
    (Iop : (EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ) →
      EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    fpOperator v₀ F h γ Γ Iop ρ t x θ =
      deriv (fun s ↦ ρ s x (θ : AddCircle (2 * π))) t
        + fderiv ℝ (fun y ↦ ρ t y (θ : AddCircle (2 * π))) x (posDrift v₀ θ)
        + deriv (fun φ ↦
            (F - h * Real.sin φ - γ * Iop (ρ t) x (φ : AddCircle (2 * π))) *
              ρ t x (φ : AddCircle (2 * π))) θ
        - Γ * deriv (fun φ ↦ deriv (fun ψ : ℝ ↦ ρ t x (ψ : AddCircle (2 * π))) φ) θ := rfl

/-- In the absence of confinement (`h = 0`), the uniform density `ρ₀ = 1 / (2π)` is a stationary
solution of the nonlinear Fokker–Planck equation (`eq:FP`) for every normalisation variant and all
parameters `v₀, F, γ, Γ`. -/
theorem fpOperator_uniform_zero (norm : AlignmentNormalisation) (R v₀ F γ Γ : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    fpOperator v₀ F 0 γ Γ (alignmentInteraction norm R) (fun _ _ _ ↦ uniformDensity) t x θ =
      0 := by
  rw [fpOperator_def]
  simp [alignmentInteraction_uniform]

/-! ### Section 2.3.1: Multichromatic potential and homogeneous self-consistency -/

/-- Multichromatic alignment potential `D(θ) = -∑_{k=1}^n a_k cos(kθ)`
(`subsec:self-consistency`). -/
def multichromaticPotential (n : ℕ) (a : ℕ → ℝ) (θ : AddCircle (2 * π)) : ℝ :=
  -∑ k ∈ Finset.Icc 1 n, a k * circleCos k θ

theorem multichromaticPotential_def (n : ℕ) (a : ℕ → ℝ) (θ : AddCircle (2 * π)) :
    multichromaticPotential n a θ = -∑ k ∈ Finset.Icc 1 n, a k * circleCos k θ := rfl

/-- General multichromatic interaction operator `I[ρ](x, θ)` (`eq:multichromatic-I`). -/
def multichromaticInteraction (norm : AlignmentNormalisation) (R : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) : ℝ :=
  (normalisationFactor norm R ρ x θ)⁻¹ *
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * a k *
      ∫ x' : EuclideanSpace ℝ (Fin 2), ∫ θ' : AddCircle (2 * π),
        K x x' * (circleSin k (θ - θ') * ρ x' θ')

theorem multichromaticInteraction_def (norm : AlignmentNormalisation) (R : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    multichromaticInteraction norm R n a K ρ x θ =
      (normalisationFactor norm R ρ x θ)⁻¹ *
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * a k *
          ∫ x' : EuclideanSpace ℝ (Fin 2), ∫ θ' : AddCircle (2 * π),
            K x x' * (circleSin k (θ - θ') * ρ x' θ') := rfl

/-- Spatially homogeneous multichromatic interaction field (`eq:I-homog`):
`I[ρ](θ) = κ ∑_{k=1}^n k a_k [sin(kθ) r_{k,c} - cos(kθ) r_{k,s}]`. -/
def homogInteraction (κ : ℝ) (n : ℕ) (a : ℕ → ℝ) (ρ : AddCircle (2 * π) → ℝ)
    (θ : AddCircle (2 * π)) : ℝ :=
  κ * ∑ k ∈ Finset.Icc 1 n,
    (k : ℝ) * a k * (circleSin k θ * cosMoment k ρ - circleCos k θ * sinMoment k ρ)

theorem homogInteraction_def (κ : ℝ) (n : ℕ) (a : ℕ → ℝ) (ρ : AddCircle (2 * π) → ℝ)
    (θ : AddCircle (2 * π)) :
    homogInteraction κ n a ρ θ =
      κ * ∑ k ∈ Finset.Icc 1 n,
        (k : ℝ) * a k * (circleSin k θ * cosMoment k ρ - circleCos k θ * sinMoment k ρ) := rfl

/-- Volume of any closed disk `closedBall x R` in `ℝ²` (`R ≥ 0`): equals `π R²`, so the
unnormalised spatial weight satisfies `w(x) ≡ π R²`. -/
theorem kappa_unnormalised_disk (x : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R) :
    ∫ _ in Metric.closedBall x R, (1 : ℝ) = π * R ^ 2 := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
    EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul (pow_nonneg hR 2), ENNReal.toReal_ofReal (by positivity)]
  ring

/-- For a spatially homogeneous probability density (`∫ ρ = 1`), the fully normalised spatial weight
equals `κ = 1` on any ball of radius `R > 0`. -/
theorem kappa_full_homog (x : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (ρ : AddCircle (2 * π) → ℝ) (hρ_mass : ∫ θ : AddCircle (2 * π), ρ θ = 1) :
    (∫ _ in Metric.closedBall x R, (1 : ℝ)) /
      (∫ _ in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), ρ θ') = 1 := by
  simp only [hρ_mass, kappa_unnormalised_disk x hR.le]
  exact div_self (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hR.ne'))

/-- Factorisation of the spatially homogeneous multichromatic interaction integral into
`eq:I-homog`. -/
theorem homogInteraction_factor (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) (hK : ∫ x', K x x' = κ)
    (n : ℕ) (a : ℕ → ℝ) (ρ : AddCircle (2 * π) → ℝ) (hρ : Integrable ρ)
    (θ : AddCircle (2 * π)) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * a k *
      ∫ x', ∫ θ' : AddCircle (2 * π), K x x' * (circleSin k (θ - θ') * ρ θ')) =
      homogInteraction κ n a ρ θ := by
  rw [homogInteraction_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcos_le : ∀ θ' : AddCircle (2 * π), ‖circleCos k θ'‖ ≤ (1 : ℝ) := fun θ' ↦ by
    rw [Real.norm_eq_abs]; exact abs_circleCos_le_one k θ'
  have hsin_le : ∀ θ' : AddCircle (2 * π), ‖circleSin k θ'‖ ≤ (1 : ℝ) := fun θ' ↦ by
    rw [Real.norm_eq_abs]; exact abs_circleSin_le_one k θ'
  have hcos_int : Integrable (fun θ' : AddCircle (2 * π) ↦ circleCos k θ' * ρ θ') :=
    hρ.bdd_mul (circleCos k).continuous.aestronglyMeasurable (Eventually.of_forall hcos_le)
  have hsin_int : Integrable (fun θ' : AddCircle (2 * π) ↦ circleSin k θ' * ρ θ') :=
    hρ.bdd_mul (circleSin k).continuous.aestronglyMeasurable (Eventually.of_forall hsin_le)
  have hinner : ∫ θ' : AddCircle (2 * π), circleSin k (θ - θ') * ρ θ' =
      circleSin k θ * cosMoment k ρ - circleCos k θ * sinMoment k ρ := by
    have hcongr : (fun θ' : AddCircle (2 * π) ↦ circleSin k (θ - θ') * ρ θ') =
        fun θ' ↦ circleSin k θ * (circleCos k θ' * ρ θ') -
          circleCos k θ * (circleSin k θ' * ρ θ') := by
      ext θ'
      rw [circleSin_sub]
      ring
    rw [hcongr, integral_sub (hcos_int.const_mul _) (hsin_int.const_mul _),
      integral_const_mul, integral_const_mul, cosMoment_def, sinMoment_def]
  have hspatial : (∫ x', ∫ θ' : AddCircle (2 * π), K x x' * (circleSin k (θ - θ') * ρ θ')) =
      κ * (circleSin k θ * cosMoment k ρ - circleCos k θ * sinMoment k ρ) := by
    calc (∫ x', ∫ θ' : AddCircle (2 * π), K x x' * (circleSin k (θ - θ') * ρ θ'))
        = ∫ x', K x x' * ∫ θ' : AddCircle (2 * π), circleSin k (θ - θ') * ρ θ' := by
          refine integral_congr_ae (Eventually.of_forall fun x' ↦ integral_const_mul _ _)
      _ = (∫ x', K x x') * ∫ θ' : AddCircle (2 * π), circleSin k (θ - θ') * ρ θ' :=
          integral_mul_const _ _
      _ = κ * (circleSin k θ * cosMoment k ρ - circleCos k θ * sinMoment k ρ) := by
          rw [hK, hinner]
  rw [hspatial]
  ring

/-- Angular drift `b(θ) = F - h sin(θ) - γ κ ∑_{k=1}^n k a_k [sin(kθ) r_{k,c} - cos(kθ) r_{k,s}]`.
-/
def homogDrift (F h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (θ : ℝ) : ℝ :=
  F - h * Real.sin θ -
    γ * κ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * a k *
      (Real.sin (k * θ) * r_c k - Real.cos (k * θ) * r_s k)

theorem homogDrift_def (F h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (θ : ℝ) :
    homogDrift F h γ κ n a r_c r_s θ =
      F - h * Real.sin θ -
        γ * κ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * a k *
          (Real.sin (k * θ) * r_c k - Real.cos (k * θ) * r_s k) := rfl

/-- Derivative of `b(θ)`:
`b'(θ) = -h cos(θ) - γ κ ∑_{k=1}^n k² a_k [cos(kθ) r_{k,c} + sin(kθ) r_{k,s}]`. -/
def homogDriftDeriv (h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (θ : ℝ) : ℝ :=
  -h * Real.cos θ -
    γ * κ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * a k *
      (Real.cos (k * θ) * r_c k + Real.sin (k * θ) * r_s k)

theorem homogDriftDeriv_def (h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (θ : ℝ) :
    homogDriftDeriv h γ κ n a r_c r_s θ =
      -h * Real.cos θ -
        γ * κ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * a k *
          (Real.cos (k * θ) * r_c k + Real.sin (k * θ) * r_s k) := rfl

theorem hasDerivAt_homogDrift (F h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (homogDrift F h γ κ n a r_c r_s)
      (homogDriftDeriv h γ κ n a r_c r_s θ) θ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ F - h * Real.sin x) (-h * Real.cos θ) θ :=
    ((hasDerivAt_const θ F).sub ((Real.hasDerivAt_sin θ).const_mul h)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * a k *
        (Real.sin (k * x) * r_c k - Real.cos (k * x) * r_s k))
      (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * a k *
        (Real.cos (k * θ) * r_c k + Real.sin (k * θ) * r_s k)) θ := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (((hasDerivAt_sin_nat_mul k θ).mul_const (r_c k)).sub
      ((hasDerivAt_cos_nat_mul k θ).mul_const (r_s k))).const_mul
        ((k : ℝ) * a k) |>.congr_deriv (by ring)
  exact (h1.sub (h2.const_mul (γ * κ)))

/-- Angular potential
`U(θ) = -F θ - h cos(θ) - γ κ ∑_{k=1}^n a_k [r_{k,c} cos(kθ) + r_{k,s} sin(kθ)]`
(`eq:U-homog`). -/
def homogPotential (F h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (θ : ℝ) : ℝ :=
  -F * θ - h * Real.cos θ -
    γ * κ * ∑ k ∈ Finset.Icc 1 n, a k * (r_c k * Real.cos (k * θ) + r_s k * Real.sin (k * θ))

theorem homogPotential_def (F h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (θ : ℝ) :
    homogPotential F h γ κ n a r_c r_s θ =
      -F * θ - h * Real.cos θ -
        γ * κ * ∑ k ∈ Finset.Icc 1 n, a k * (r_c k * Real.cos (k * θ) + r_s k * Real.sin (k * θ)) :=
  rfl

/-- Periodic part of the angular potential: `U_per(θ) = U(θ) + F θ`. -/
def homogPotentialPer (h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (θ : ℝ) : ℝ :=
  -h * Real.cos θ -
    γ * κ * ∑ k ∈ Finset.Icc 1 n, a k * (r_c k * Real.cos (k * θ) + r_s k * Real.sin (k * θ))

theorem homogPotentialPer_def (h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (θ : ℝ) :
    homogPotentialPer h γ κ n a r_c r_s θ =
      -h * Real.cos θ -
        γ * κ * ∑ k ∈ Finset.Icc 1 n, a k * (r_c k * Real.cos (k * θ) + r_s k * Real.sin (k * θ)) :=
  rfl

theorem homogPotential_eq_neg_mul_add_per (F h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (r_c r_s : ℕ → ℝ) (θ : ℝ) :
    homogPotential F h γ κ n a r_c r_s θ =
      -F * θ + homogPotentialPer h γ κ n a r_c r_s θ := by
  simp only [homogPotential_def, homogPotentialPer_def]
  ring

theorem periodic_homogPotentialPer (h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) :
    Function.Periodic (homogPotentialPer h γ κ n a r_c r_s) (2 * π) := fun θ ↦ by
  simp only [homogPotentialPer_def, Real.cos_add_two_pi]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_add (k : ℝ), show (k : ℝ) * (2 * π) = ((k : ℤ) : ℝ) * (2 * π) from rfl,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem homogPotential_add_two_pi (F h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (θ : ℝ) :
    homogPotential F h γ κ n a r_c r_s (θ + 2 * π) =
      homogPotential F h γ κ n a r_c r_s θ - F * (2 * π) := by
  rw [homogPotential_eq_neg_mul_add_per, homogPotential_eq_neg_mul_add_per,
    periodic_homogPotentialPer h γ κ n a r_c r_s θ]
  ring

/-- Potential-drift identity `∂_θ U = -b`. -/
theorem hasDerivAt_homogPotential (F h γ κ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (homogPotential F h γ κ n a r_c r_s) (-homogDrift F h γ κ n a r_c r_s θ) θ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -F * x - h * Real.cos x) (-F + h * Real.sin θ) θ :=
    (((hasDerivAt_id' θ).const_mul (-F)).sub
      ((Real.hasDerivAt_cos θ).const_mul h)).congr_deriv (by ring)
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 n,
        a k * (r_c k * Real.cos (k * x) + r_s k * Real.sin (k * x)))
      (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * a k *
        (Real.cos (k * θ) * r_s k - Real.sin (k * θ) * r_c k)) θ := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (((hasDerivAt_cos_nat_mul k θ).const_mul (r_c k)).add
      ((hasDerivAt_sin_nat_mul k θ).const_mul (r_s k))).const_mul (a k) |>.congr_deriv (by ring)
  refine (hlin.sub (hsum.const_mul (γ * κ))).congr_deriv ?_
  simp only [homogDrift_def]
  have hneg : -(γ * κ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * a k *
        (Real.sin (k * θ) * r_c k - Real.cos (k * θ) * r_s k)) =
      γ * κ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * a k *
        (Real.cos (k * θ) * r_s k - Real.sin (k * θ) * r_c k) := by
    rw [← mul_neg (γ * κ), ← Finset.sum_neg_distrib]
    congr 2; ext k; ring
  linarith [hneg]

/-- Unnormalised stationary Fokker–Planck kernel
`K(θ) = exp(-Γ⁻¹ U(θ)) ∫_θ^{θ+2π} exp(Γ⁻¹ U(φ)) dφ` (`eq:self-consist-homog`). -/
def selfConsistKernel (Γ : ℝ) (U : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Real.exp (-Γ⁻¹ * U θ) * ∫ φ in θ..(θ + 2 * π), Real.exp (Γ⁻¹ * U φ)

theorem selfConsistKernel_def (Γ : ℝ) (U : ℝ → ℝ) (θ : ℝ) :
    selfConsistKernel Γ U θ =
      Real.exp (-Γ⁻¹ * U θ) * ∫ φ in θ..(θ + 2 * π), Real.exp (Γ⁻¹ * U φ) := rfl

/-- Periodic integral representation `ℐ(θ)` from Remark `rem:periodicity` (`eq:calI`):
`∫_0^{2π} exp(-Γ⁻¹ [Ft + h cos(t+θ) + γ κ ∑ a_k (r_{k,c} cos(k(t+θ)) + r_{k,s} sin(k(t+θ)))]) dt`.
-/
def calI (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * π), Real.exp (-Γ⁻¹ * (F * t +
    h * Real.cos (t + θ) +
    γ * κ * ∑ k ∈ Finset.Icc 1 n, a k * (r_c k * Real.cos (k * (t + θ)) +
      r_s k * Real.sin (k * (t + θ)))))

theorem calI_def (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (θ : ℝ) :
    calI F h γ κ Γ n a r_c r_s θ =
      ∫ t in (0 : ℝ)..(2 * π), Real.exp (-Γ⁻¹ * (F * t +
        h * Real.cos (t + θ) +
        γ * κ * ∑ k ∈ Finset.Icc 1 n, a k * (r_c k * Real.cos (k * (t + θ)) +
          r_s k * Real.sin (k * (t + θ))))) := rfl

/-- Periodicity of `ℐ(θ)` (`rem:periodicity`, `eq:calI`): `ℐ(θ + 2π) = ℐ(θ)`. -/
theorem periodic_calI (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) :
    Function.Periodic (calI F h γ κ Γ n a r_c r_s) (2 * π) := fun θ ↦ by
  simp only [calI_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show t + (θ + 2 * π) = (t + θ) + 2 * π by ring, Real.cos_add_two_pi]
  congr 4
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_add (k : ℝ), show (k : ℝ) * (2 * π) = ((k : ℤ) : ℝ) * (2 * π) from rfl,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Factorisation of the unnormalised self-consistency kernel via `ℐ(θ)`:
`K(θ) = exp(-Γ⁻¹ U_per(θ)) ℐ(θ)` (`rem:periodicity`). -/
theorem selfConsistKernel_eq_exp_mul_calI (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (r_c r_s : ℕ → ℝ) (θ : ℝ) :
    selfConsistKernel Γ (homogPotential F h γ κ n a r_c r_s) θ =
      Real.exp (-Γ⁻¹ * homogPotentialPer h γ κ n a r_c r_s θ) *
        calI F h γ κ Γ n a r_c r_s θ := by
  rw [selfConsistKernel_def, calI_def]
  have hsub : (∫ φ in θ..(θ + 2 * π), Real.exp (Γ⁻¹ * homogPotential F h γ κ n a r_c r_s φ)) =
      ∫ t in (0 : ℝ)..(2 * π),
        Real.exp (Γ⁻¹ * homogPotential F h γ κ n a r_c r_s (t + θ)) := by
    have h := intervalIntegral.integral_comp_add_right
      (fun φ ↦ Real.exp (Γ⁻¹ * homogPotential F h γ κ n a r_c r_s φ)) θ (a := 0) (b := 2 * π)
    simpa [zero_add, add_comm] using h.symm
  rw [hsub, ← intervalIntegral.integral_const_mul]
  have heq : (fun t : ℝ ↦ Real.exp (-Γ⁻¹ * homogPotential F h γ κ n a r_c r_s θ) *
        Real.exp (Γ⁻¹ * homogPotential F h γ κ n a r_c r_s (t + θ))) =
      (fun t : ℝ ↦ Real.exp (-Γ⁻¹ * homogPotentialPer h γ κ n a r_c r_s θ) *
        Real.exp (-Γ⁻¹ * (F * t + h * Real.cos (t + θ) +
          γ * κ * ∑ k ∈ Finset.Icc 1 n, a k * (r_c k * Real.cos (k * (t + θ)) +
            r_s k * Real.sin (k * (t + θ)))))) := by
    ext t
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; simp only [homogPotential_def, homogPotentialPer_def]; ring
  rw [heq, intervalIntegral.integral_const_mul]

/-- The unnormalised self-consistency kernel `K(θ)` is `2π`-periodic (`rem:periodicity`). -/
theorem periodic_selfConsistKernel (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (r_c r_s : ℕ → ℝ) :
    Function.Periodic (selfConsistKernel Γ (homogPotential F h γ κ n a r_c r_s)) (2 * π) :=
  fun θ ↦ by
  rw [selfConsistKernel_eq_exp_mul_calI, selfConsistKernel_eq_exp_mul_calI,
    periodic_homogPotentialPer h γ κ n a r_c r_s θ,
    periodic_calI F h γ κ Γ n a r_c r_s θ]

theorem selfConsistKernel_pos (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (r_c r_s : ℕ → ℝ) (θ : ℝ) :
    0 < selfConsistKernel Γ (homogPotential F h γ κ n a r_c r_s) θ := by
  rw [selfConsistKernel_def]
  refine mul_pos (Real.exp_pos _) ?_
  have hc : Continuous (fun φ ↦ Real.exp (Γ⁻¹ * homogPotential F h γ κ n a r_c r_s φ)) := by
    simp only [homogPotential_def]; fun_prop
  exact intervalIntegral.integral_pos (by linarith [Real.pi_pos]) hc.continuousOn
    (fun φ _ ↦ (Real.exp_pos _).le) ⟨θ, left_mem_Icc.mpr (by linarith [Real.pi_pos]),
      Real.exp_pos _⟩

theorem continuous_selfConsistKernel (F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (r_c r_s : ℕ → ℝ) :
    Continuous (selfConsistKernel Γ (homogPotential F h γ κ n a r_c r_s)) := by
  have heq : selfConsistKernel Γ (homogPotential F h γ κ n a r_c r_s) =
      fun θ ↦ Real.exp (-Γ⁻¹ * homogPotentialPer h γ κ n a r_c r_s θ) *
        calI F h γ κ Γ n a r_c r_s θ :=
    funext (selfConsistKernel_eq_exp_mul_calI F h γ κ Γ n a r_c r_s)
  rw [heq]
  have h1 : Continuous (fun θ ↦ Real.exp (-Γ⁻¹ * homogPotentialPer h γ κ n a r_c r_s θ)) := by
    simp only [homogPotentialPer_def]; fun_prop
  have hc2 : Continuous (Function.uncurry fun θ t : ℝ ↦ Real.exp (-Γ⁻¹ * (F * t +
      h * Real.cos (t + θ) +
      γ * κ * ∑ k ∈ Finset.Icc 1 n, a k * (r_c k * Real.cos (k * (t + θ)) +
        r_s k * Real.sin (k * (t + θ)))))) := by
    change Continuous (fun p : ℝ × ℝ ↦ Real.exp (-Γ⁻¹ * (F * p.2 +
      h * Real.cos (p.2 + p.1) +
      γ * κ * ∑ k ∈ Finset.Icc 1 n, a k * (r_c k * Real.cos (k * (p.2 + p.1)) +
        r_s k * Real.sin (k * (p.2 + p.1))))))
    fun_prop
  have h2 : Continuous (fun θ ↦ calI F h γ κ Γ n a r_c r_s θ) := by
    simp_rw [calI_def]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 0 (2 * π)
  exact h1.mul h2

/-- First derivative and constant probability current law for `K(θ)`:
`K'(θ) = Γ⁻¹ b(θ) K(θ) + (exp(-2π F / Γ) - 1)`. -/
theorem hasDerivAt_selfConsistKernel (F h γ κ Γ : ℝ) (n : ℕ)
    (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (selfConsistKernel Γ (homogPotential F h γ κ n a r_c r_s))
      (Γ⁻¹ * homogDrift F h γ κ n a r_c r_s θ *
        selfConsistKernel Γ (homogPotential F h γ κ n a r_c r_s) θ +
        (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1)) θ := by
  let U := homogPotential F h γ κ n a r_c r_s
  let b := homogDrift F h γ κ n a r_c r_s
  let g : ℝ → ℝ := fun φ ↦ Real.exp (Γ⁻¹ * U φ)
  have hg_cont : Continuous g := by simp only [g, U, homogPotential_def]; fun_prop
  have h1 : HasDerivAt (fun x ↦ Real.exp (-Γ⁻¹ * U x))
      (Γ⁻¹ * b θ * Real.exp (-Γ⁻¹ * U θ)) θ :=
    (((hasDerivAt_homogPotential F h γ κ n a r_c r_s θ).const_mul (-Γ⁻¹)).exp).congr_deriv
      (by ring)
  have hJ_eq : (fun x : ℝ ↦ ∫ φ in x..(x + 2 * π), g φ) =
      fun x : ℝ ↦ (∫ φ in (0 : ℝ)..(x + 2 * π), g φ) - ∫ φ in (0 : ℝ)..x, g φ := funext fun x ↦
    (intervalIntegral.integral_interval_sub_left
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hJ_der : HasDerivAt (fun x : ℝ ↦ ∫ φ in x..(x + 2 * π), g φ)
      (g (θ + 2 * π) - g θ) θ := by
    rw [hJ_eq]
    have ha := (intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 (θ + 2 * π))
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hg_cont.continuousAt).comp θ ((hasDerivAt_id' θ).add_const (2 * π))
    have hb := intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 θ)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hg_cont.continuousAt
    exact (ha.sub hb).congr_deriv (by ring)
  refine (h1.mul hJ_der).congr_deriv ?_
  have hexp_cancel : Real.exp (-Γ⁻¹ * U θ) * (g (θ + 2 * π) - g θ) =
      Real.exp (-Γ⁻¹ * F * (2 * π)) - 1 := by
    have hU2 : U (θ + 2 * π) = U θ - F * (2 * π) :=
      homogPotential_add_two_pi F h γ κ n a r_c r_s θ
    simp only [g, hU2, mul_sub, ← Real.exp_add]
    rw [← Real.exp_zero]
    congr 2 <;> ring
  rw [selfConsistKernel_def]
  linear_combination hexp_cancel

/-- Equivalence between the homogeneous stationary Fokker–Planck ODE
`0 = -∂_θ(b ρ) + Γ ∂_θ² ρ` and the self-consistency integral equation
`ρ(θ) = Z⁻¹ K(θ)` (`eq:self-consist-homog`) for `2π`-periodic `C²` probability densities. -/
theorem stationary_fp_homog_iff_self_consist (F h γ κ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) (n : ℕ)
    (a : ℕ → ℝ) (r_c r_s : ℕ → ℝ) (ρ ρ' ρ'' : ℝ → ℝ)
    (hρ_per : Function.Periodic ρ (2 * π))
    (hρ_der : ∀ θ, HasDerivAt ρ (ρ' θ) θ)
    (hρ'_der : ∀ θ, HasDerivAt ρ' (ρ'' θ) θ)
    (hρ_mass : ∫ θ in (0 : ℝ)..(2 * π), ρ θ = 1) :
    (∀ θ, -(homogDriftDeriv h γ κ n a r_c r_s θ * ρ θ +
        homogDrift F h γ κ n a r_c r_s θ * ρ' θ) + Γ * ρ'' θ = 0) ↔
      (∀ θ, ρ θ =
        (∫ φ in (0 : ℝ)..(2 * π),
          selfConsistKernel Γ (homogPotential F h γ κ n a r_c r_s) φ)⁻¹ *
          selfConsistKernel Γ (homogPotential F h γ κ n a r_c r_s) θ) := by
  let U := homogPotential F h γ κ n a r_c r_s
  let b := homogDrift F h γ κ n a r_c r_s
  let b' := homogDriftDeriv h γ κ n a r_c r_s
  let K := selfConsistKernel Γ U
  let Z : ℝ := ∫ φ in (0 : ℝ)..(2 * π), K φ
  have hK_der : ∀ θ, HasDerivAt K
      (Γ⁻¹ * b θ * K θ + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1)) θ :=
    hasDerivAt_selfConsistKernel F h γ κ Γ n a r_c r_s
  have hb_der : ∀ θ, HasDerivAt b (b' θ) θ := hasDerivAt_homogDrift F h γ κ n a r_c r_s
  constructor
  · intro hode
    let J : ℝ → ℝ := fun θ ↦ Γ * ρ' θ - b θ * ρ θ
    have hJ_der : ∀ θ, HasDerivAt J 0 θ := fun θ ↦
      (((hρ'_der θ).const_mul Γ).sub ((hb_der θ).mul (hρ_der θ))).congr_deriv
        (by linear_combination hode θ)
    obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : ℝ, ∀ θ, J θ = J₀ :=
      ⟨J 0, fun θ ↦ is_const_of_deriv_eq_zero (fun x ↦ (hJ_der x).differentiableAt)
        (fun x ↦ (hJ_der x).deriv) θ 0⟩
    let ψ : ℝ → ℝ := fun θ ↦ Real.exp (Γ⁻¹ * U θ) * ρ θ
    have hψ_der : ∀ θ, HasDerivAt ψ (Γ⁻¹ * J₀ * Real.exp (Γ⁻¹ * U θ)) θ := fun θ ↦ by
      have he : HasDerivAt (fun x ↦ Real.exp (Γ⁻¹ * U x))
          (-(Γ⁻¹ * b θ) * Real.exp (Γ⁻¹ * U θ)) θ :=
        (((hasDerivAt_homogPotential F h γ κ n a r_c r_s θ).const_mul Γ⁻¹).exp).congr_deriv
          (by ring)
      refine (he.mul (hρ_der θ)).congr_deriv ?_
      have hJeq : Γ * ρ' θ - b θ * ρ θ = J₀ := hJ₀ θ
      calc -(Γ⁻¹ * b θ) * Real.exp (Γ⁻¹ * U θ) * ρ θ + Real.exp (Γ⁻¹ * U θ) * ρ' θ
          = Γ⁻¹ * Real.exp (Γ⁻¹ * U θ) * (Γ * ρ' θ - b θ * ρ θ) := by
            field_simp [hΓ.ne']; ring
        _ = Γ⁻¹ * J₀ * Real.exp (Γ⁻¹ * U θ) := by rw [hJeq]; ring
    have hexp_cont : Continuous (fun φ ↦ Real.exp (Γ⁻¹ * U φ)) := by
      simp only [U, homogPotential_def]; fun_prop
    have hftc : ∀ θ, ψ (θ + 2 * π) - ψ θ =
        Γ⁻¹ * J₀ * ∫ φ in θ..(θ + 2 * π), Real.exp (Γ⁻¹ * U φ) := fun θ ↦ by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hψ_der x)
        ((hexp_cont.const_mul (Γ⁻¹ * J₀)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
    have hU2 : ∀ θ, U (θ + 2 * π) = U θ - F * (2 * π) :=
      homogPotential_add_two_pi F h γ κ n a r_c r_s
    obtain ⟨c, hρ_eq_cK⟩ : ∃ c : ℝ, ∀ θ, ρ θ = c * K θ := by
      by_cases hF : F = 0
      · have hJ₀_zero : J₀ = 0 := by
          have h0 := hftc 0
          have hψ_per : ψ (0 + 2 * π) = ψ 0 := by
            dsimp only [ψ]; rw [hU2 0, hF, zero_mul, sub_zero, hρ_per 0]
          rw [hψ_per, sub_self] at h0
          have hint_pos : 0 < ∫ φ in (0 : ℝ)..(0 + 2 * π), Real.exp (Γ⁻¹ * U φ) :=
            intervalIntegral.integral_pos (by linarith [Real.pi_pos]) hexp_cont.continuousOn
              (fun φ _ ↦ (Real.exp_pos _).le)
              ⟨0, left_mem_Icc.mpr (by linarith [Real.pi_pos]), Real.exp_pos _⟩
          rcases mul_eq_zero.mp h0.symm with hmul | hzero
          · exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hΓ.ne')
          · exact absurd hzero hint_pos.ne'
        have hψ_const : ∀ θ, ψ θ = ψ 0 := fun θ ↦
          is_const_of_deriv_eq_zero (fun x ↦ (hψ_der x).differentiableAt)
            (fun x ↦ by rw [(hψ_der x).deriv, hJ₀_zero, mul_zero, zero_mul]) θ 0
        have hI_const : ∀ θ, ∫ φ in θ..(θ + 2 * π), Real.exp (Γ⁻¹ * U φ) =
            ∫ φ in (0 : ℝ)..(2 * π), Real.exp (Γ⁻¹ * U φ) := fun θ ↦ by
          have hperU : Function.Periodic (fun φ ↦ Real.exp (Γ⁻¹ * U φ)) (2 * π) := fun φ ↦ by
            simp [hU2 φ, hF]
          simpa [add_comm] using hperU.intervalIntegral_add_eq θ 0
        let c := ψ 0 / ∫ φ in (0 : ℝ)..(2 * π), Real.exp (Γ⁻¹ * U φ)
        refine ⟨c, fun θ ↦ ?_⟩
        have hKeq : K θ = Real.exp (-Γ⁻¹ * U θ) *
            ∫ φ in (0 : ℝ)..(2 * π), Real.exp (Γ⁻¹ * U φ) := by
          dsimp only [K]; rw [selfConsistKernel_def, hI_const θ]
        have hint_ne : (∫ φ in (0 : ℝ)..(2 * π), Real.exp (Γ⁻¹ * U φ)) ≠ 0 :=
          (intervalIntegral.integral_pos (by linarith [Real.pi_pos]) hexp_cont.continuousOn
            (fun φ _ ↦ (Real.exp_pos _).le)
            ⟨0, left_mem_Icc.mpr (by linarith [Real.pi_pos]), Real.exp_pos _⟩).ne'
        calc ρ θ = Real.exp (-Γ⁻¹ * U θ) * ψ θ := by
              dsimp only [ψ]; rw [← mul_assoc, ← Real.exp_add]; simp
          _ = Real.exp (-Γ⁻¹ * U θ) * ψ 0 := by rw [hψ_const θ]
          _ = c * K θ := by
              rw [hKeq]; dsimp only [c]
              rw [show (ψ 0 / ∫ φ in (0 : ℝ)..(2 * π), Real.exp (Γ⁻¹ * U φ)) *
                  (Real.exp (-Γ⁻¹ * U θ) * ∫ φ in (0 : ℝ)..(2 * π), Real.exp (Γ⁻¹ * U φ)) =
                Real.exp (-Γ⁻¹ * U θ) *
                  (ψ 0 / (∫ φ in (0 : ℝ)..(2 * π), Real.exp (Γ⁻¹ * U φ)) *
                    ∫ φ in (0 : ℝ)..(2 * π), Real.exp (Γ⁻¹ * U φ)) by ring,
                div_mul_cancel₀ _ hint_ne]
      · have hexp_ne : Real.exp (-Γ⁻¹ * F * (2 * π)) - 1 ≠ 0 := by
          rw [sub_ne_zero, ne_eq, Real.exp_eq_one_iff]
          exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hΓ.ne')) hF)
            (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        let c := Γ⁻¹ * J₀ / (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1)
        refine ⟨c, fun θ ↦ ?_⟩
        have h := hftc θ
        have hsub : ψ (θ + 2 * π) - ψ θ =
            (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1) * Real.exp (Γ⁻¹ * U θ) * ρ θ := by
          dsimp only [ψ]
          have h1 : Real.exp (Γ⁻¹ * (U θ - F * (2 * π))) =
              Real.exp (-Γ⁻¹ * F * (2 * π)) * Real.exp (Γ⁻¹ * U θ) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hU2 θ, hρ_per θ, h1]; ring
        rw [hsub] at h
        have hmul := congrArg (fun t ↦ Real.exp (-Γ⁻¹ * U θ) * t) h
        have hcancel : Real.exp (-Γ⁻¹ * U θ) *
            ((Real.exp (-Γ⁻¹ * F * (2 * π)) - 1) * Real.exp (Γ⁻¹ * U θ) * ρ θ) =
            (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1) * ρ θ := by
          calc _ = (Real.exp (-Γ⁻¹ * U θ) * Real.exp (Γ⁻¹ * U θ)) *
                  ((Real.exp (-Γ⁻¹ * F * (2 * π)) - 1) * ρ θ) := by ring
            _ = (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1) * ρ θ := by
                rw [← Real.exp_add, show -Γ⁻¹ * U θ + Γ⁻¹ * U θ = 0 by ring, Real.exp_zero, one_mul]
        rw [hcancel] at hmul
        have hKdef : Real.exp (-Γ⁻¹ * U θ) *
            (Γ⁻¹ * J₀ * ∫ φ in θ..(θ + 2 * π), Real.exp (Γ⁻¹ * U φ)) =
            Γ⁻¹ * J₀ * K θ := by dsimp only [K]; rw [selfConsistKernel_def]; ring
        rw [hKdef] at hmul
        calc ρ θ = (Γ⁻¹ * J₀ * K θ) / (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1) :=
              eq_div_of_mul_eq hexp_ne (by linear_combination hmul)
          _ = c * K θ := by dsimp only [c]; ring
    have hc_eq : c = Z⁻¹ := by
      have hcon : ∫ θ in (0 : ℝ)..(2 * π), ρ θ = ∫ θ in (0 : ℝ)..(2 * π), c * K θ :=
        intervalIntegral.integral_congr fun θ _ ↦ hρ_eq_cK θ
      rw [hρ_mass, intervalIntegral.integral_const_mul] at hcon
      exact eq_inv_of_mul_eq_one_left hcon.symm
    intro θ; rw [← hc_eq, hρ_eq_cK θ]
  · intro hsol θ
    have hK_der2 : HasDerivAt (fun x ↦ Γ⁻¹ * b x * K x + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1))
        (Γ⁻¹ * (b' θ * K θ + b θ * (Γ⁻¹ * b θ * K θ + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1))))
        θ := ((((hb_der θ).const_mul Γ⁻¹).mul (hK_der θ)).add_const _).congr_deriv (by ring)
    have hρ_eq : ρ = fun x ↦ Z⁻¹ * K x := funext hsol
    have hρ'_eq : ∀ x, ρ' x = Z⁻¹ * (Γ⁻¹ * b x * K x + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1)) :=
      fun x ↦ (hρ_eq ▸ hρ_der x).unique ((hK_der x).const_mul Z⁻¹)
    have hρ''_eq : ρ'' θ = Z⁻¹ * (Γ⁻¹ * (b' θ * K θ + b θ *
          (Γ⁻¹ * b θ * K θ + (Real.exp (-Γ⁻¹ * F * (2 * π)) - 1)))) :=
      (hρ'_der θ).unique
        ((hK_der2.const_mul Z⁻¹).congr_of_eventuallyEq (Eventually.of_forall hρ'_eq))
    rw [hρ_eq, hρ'_eq θ, hρ''_eq]; field_simp [hΓ.ne']; ring

/-- On a spatially homogeneous periodic `C²` density `g : ℝ → ℝ`, the Fokker–Planck PDE operator
(`eq:FP`) coincides up to sign with the homogeneous stationary ODE in
`stationary_fp_homog_iff_self_consist`. -/
theorem fpOperator_homog_eq_neg_ode (v₀ F h γ κ Γ : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (Iop : (EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ) →
      EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (g g' g'' : ℝ → ℝ) (hg_der : ∀ θ, HasDerivAt g (g' θ) θ)
    (hg'_der : ∀ θ, HasDerivAt g' (g'' θ) θ) (ρbar : AddCircle (2 * π) → ℝ)
    (hρbar_coe : ∀ θ : ℝ, ρbar (θ : AddCircle (2 * π)) = g θ)
    (hIop : ∀ x (φ : AddCircle (2 * π)),
      Iop (fun _ θ' ↦ ρbar θ') x φ = homogInteraction κ n a ρbar φ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    fpOperator v₀ F h γ Γ Iop (fun _ _ θ' ↦ ρbar θ') t x θ =
      -(-(homogDriftDeriv h γ κ n a (fun k ↦ cosMoment k ρbar)
            (fun k ↦ sinMoment k ρbar) θ * g θ +
          homogDrift F h γ κ n a (fun k ↦ cosMoment k ρbar)
            (fun k ↦ sinMoment k ρbar) θ * g' θ) + Γ * g'' θ) := by
  let r_c : ℕ → ℝ := fun k ↦ cosMoment k ρbar
  let r_s : ℕ → ℝ := fun k ↦ sinMoment k ρbar
  let b := homogDrift F h γ κ n a r_c r_s
  let b' := homogDriftDeriv h γ κ n a r_c r_s
  have hI_coe : ∀ φ : ℝ, Iop (fun _ θ' ↦ ρbar θ') x (φ : AddCircle (2 * π)) =
      (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * a k *
        (Real.sin (k * φ) * r_c k - Real.cos (k * φ) * r_s k)) * κ := fun φ ↦ by
    rw [hIop x (φ : AddCircle (2 * π)), homogInteraction_def, mul_comm κ _]
    simp only [circleSin_coe, circleCos_coe, Int.cast_natCast, r_c, r_s]
  have hflux_eq : (fun φ : ℝ ↦
        (F - h * Real.sin φ - γ * Iop (fun _ θ' ↦ ρbar θ') x (φ : AddCircle (2 * π))) *
          ρbar (φ : AddCircle (2 * π))) = fun φ ↦ b φ * g φ := by
    ext φ; rw [hI_coe φ, hρbar_coe φ]; simp only [b, homogDrift_def]; congr 1; ring
  have hd_eq : (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ ρbar (ψ : AddCircle (2 * π))) φ) = g' := by
    ext φ; simp only [hρbar_coe]; exact (hg_der φ).deriv
  rw [fpOperator_def, deriv_const, zero_add, fderiv_const_apply, zero_apply, zero_add,
    hflux_eq, hd_eq]
  have hbg := ((hasDerivAt_homogDrift F h γ κ n a r_c r_s θ).mul (hg_der θ)).deriv
  change deriv (fun φ ↦ b φ * g φ) θ = b' θ * g θ + b θ * g' θ at hbg
  rw [hbg, (hg'_der θ).deriv]; dsimp only [b, b']; ring

/-- A spatially homogeneous periodic `C²` probability density solves the Fokker–Planck PDE
`fpOperator = 0` everywhere iff it satisfies the self-consistency equation `eq:self-consist-homog`.
-/
theorem fpOperator_homog_iff_self_consist (v₀ F h γ κ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) (n : ℕ)
    (a : ℕ → ℝ) (Iop : (EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ) →
      EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (g g' g'' : ℝ → ℝ) (hg_per : Function.Periodic g (2 * π))
    (hg_der : ∀ θ, HasDerivAt g (g' θ) θ) (hg'_der : ∀ θ, HasDerivAt g' (g'' θ) θ)
    (hg_mass : ∫ θ in (0 : ℝ)..(2 * π), g θ = 1) (ρbar : AddCircle (2 * π) → ℝ)
    (hρbar_coe : ∀ θ : ℝ, ρbar (θ : AddCircle (2 * π)) = g θ)
    (hIop : ∀ x (φ : AddCircle (2 * π)),
      Iop (fun _ θ' ↦ ρbar θ') x φ = homogInteraction κ n a ρbar φ) :
    (∀ t x θ, fpOperator v₀ F h γ Γ Iop (fun _ _ θ' ↦ ρbar θ') t x θ = 0) ↔
      (∀ θ, g θ = (∫ φ in (0 : ℝ)..(2 * π), selfConsistKernel Γ (homogPotential F h γ κ n a
            (fun k ↦ cosMoment k ρbar) (fun k ↦ sinMoment k ρbar)) φ)⁻¹ *
          selfConsistKernel Γ (homogPotential F h γ κ n a
            (fun k ↦ cosMoment k ρbar) (fun k ↦ sinMoment k ρbar)) θ) := by
  rw [← stationary_fp_homog_iff_self_consist F h γ κ hΓ n a
    (fun k ↦ cosMoment k ρbar) (fun k ↦ sinMoment k ρbar) g g' g'' hg_per hg_der hg'_der hg_mass]
  exact ⟨fun hfp θ ↦ neg_eq_zero.mp <| by
      simpa [fpOperator_homog_eq_neg_ode v₀ F h γ κ Γ n a Iop g g' g'' hg_der hg'_der
        ρbar hρbar_coe hIop 0 0 θ] using hfp 0 0 θ,
    fun hode t x θ ↦ by
      rw [fpOperator_homog_eq_neg_ode v₀ F h γ κ Γ n a Iop g g' g'' hg_der hg'_der
        ρbar hρbar_coe hIop t x θ, hode θ, neg_zero]⟩

end Papers.arxiv_2603_18185
