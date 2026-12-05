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

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2603_18185.CircleHarmonics
public import Papers.arxiv_2603_18185.HomogeneousBessel
public import Papers.arxiv_2603_18185.Model
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Multiplier
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# One-Dimensional Tilted Kuramoto–Vicsek Reference Case (`h = 0`)

Formalization of Section 3.4 (`subsec:numerics-h0`) of Bertoli, Goddard, and Pavliotis
(`arXiv:2603.18185v1`) under standard Lean axioms, treating the one-dimensional spatial
reduction on `ℝ × AddCircle (2 * π)` and `[0, 1]`-periodic spatial Fourier modes `k = 2π n`:

* 1D spatial drift `posDrift1D`, interaction numerator `interactionNumerator1D`, four
  `AlignmentNormalisation` denominators `normalisationFactor1D`, `alignmentInteraction1D`,
  1D Fokker–Planck PDE operator `fpOperator1D`, and stationarity of `uniformDensity` at `h = 0`
  (`fpOperator1D_uniform_zero`).
* Gâteaux linearisation around `ρ₀ = 1 / (2π)` (`linearisedAlignment1D`, `linearisedAlignment1D_C`,
  `hasDerivAt_alignmentInteraction1D_uniform`) matching `linearisedPrefactor1D` and
  `intervalBesselFactor1D`.
* 1D skew-Hermitian transport operator `transportOp1D` (`re_inner_transportOp1D_eq_zero`),
  linearised operator `homogRefOperator1D`, quadratic identity `re_inner_homogRefOperator1D`,
  `k = 0` / `v₀ = 0` spectra, and plane-wave decoupling `linearisedPDE1D_h0_planeWave`.
* Unconditional `k = 0` dominance (`eigenvalue_re_lt_max_zero1D_of_ne_zero`,
  `eigenvalue_re_lt_critical1D_of_ne_zero_unrestricted`,
  `eigenvalue_re_lt_intervalBessel1D_of_ne_zero`, `subcritical_stable1D_of_ne_zero`,
  `eigenvalue_re_lt1D_of_zero_speed`, `exists_unstable_eigenpair_homogRefOperator1D_iff`,
  `all_eigenpairs_stable_homogRefOperator1D_iff`, and periodic `[0, 1]` equivalents matching
  `criticalCoupling1D`), unrestricted 1D `eq:growth-rate` counterexample
  (`not_exists_eigenvalue_growthRate1D_pos_speed_unrestricted`, `counterexample_eq_growth_rate1D`),
  and exact Section 3.4 benchmark verifications (`Γ = 1`, `R = 0.2, 0.3`, `v₀ = 0.1`).

## Source correspondence

* `main_draft.tex` (lines 475–567), `arXiv:2603.18185v1`.

## Formalization notes

* As in `HomogeneousReference.lean`, `eq:growth-rate` fails as an exact eigenvalue identity when
  `v₀ > 0` and `k ≠ 0` (`not_exists_eigenvalue_growthRate1D_pos_speed_unrestricted`), while the
  unrestricted sharp quadratic bounds `Re μ < max 0 (A S_R^{1D}(k) - Γ)` (yielding
  `Re μ < A - Γ` for `Γ ≤ A` and `Re μ < 0` for `0 ≤ A ≤ Γ`) establish all four 1D critical
  thresholds (`2Γ`, `Γ / R`, `Γ / R`, `Γ / π`) and `k = 0` dominance unconditionally.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter TauCeti
open scoped Topology

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosOneDimRef : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Section 3.4a: 1D interaction, normalisations, and Fokker–Planck operator -/

/-- One-dimensional spatial drift velocity `v₀ cos θ` of a particle with orientation `θ`. -/
def posDrift1D (v₀ θ : ℝ) : ℝ := v₀ * Real.cos θ

theorem posDrift1D_def (v₀ θ : ℝ) : posDrift1D v₀ θ = v₀ * Real.cos θ := by rfl

theorem posDrift1D_eq_fst (v₀ θ : ℝ) : posDrift1D v₀ θ = posDrift v₀ θ 0 := by
  simp [posDrift1D_def, posDrift_def]

/-- One-dimensional unnormalised alignment integral numerator on `ℝ × AddCircle (2π)`:
`∫_{|x - x'| ≤ R} ∫_0^{2π} sin(θ - θ') ρ(x', θ') dθ' dx'`. -/
def interactionNumerator1D (R : ℝ)
    (ρ : ℝ → AddCircle (2 * π) → ℝ) (x : ℝ) (θ : AddCircle (2 * π)) : ℝ :=
  ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * ρ x' θ'

theorem interactionNumerator1D_def (R : ℝ)
    (ρ : ℝ → AddCircle (2 * π) → ℝ) (x : ℝ) (θ : AddCircle (2 * π)) :
    interactionNumerator1D R ρ x θ =
      ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * ρ x' θ' := by
  rfl

/-- One-dimensional normalisation factor `𝓝[ρ](x, θ)` across the four `AlignmentNormalisation`
variants. -/
def normalisationFactor1D (norm : AlignmentNormalisation) (R : ℝ)
    (ρ : ℝ → AddCircle (2 * π) → ℝ) (x : ℝ) (θ : AddCircle (2 * π)) : ℝ :=
  match norm with
  | .full => ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), ρ x' θ'
  | .unnormalised => 1
  | .partialTheta => ∫ θ' : AddCircle (2 * π), ρ x θ'
  | .partialX => ∫ x' in Metric.closedBall x R, ρ x' θ

theorem normalisationFactor1D_def (norm : AlignmentNormalisation) (R : ℝ)
    (ρ : ℝ → AddCircle (2 * π) → ℝ) (x : ℝ) (θ : AddCircle (2 * π)) :
    normalisationFactor1D norm R ρ x θ = match norm with
      | .full => ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), ρ x' θ'
      | .unnormalised => 1
      | .partialTheta => ∫ θ' : AddCircle (2 * π), ρ x θ'
      | .partialX => ∫ x' in Metric.closedBall x R, ρ x' θ := by rfl

/-- One-dimensional normalised alignment interaction `I[ρ](x, θ)` (`subsec:numerics-h0`). -/
def alignmentInteraction1D (norm : AlignmentNormalisation) (R : ℝ)
    (ρ : ℝ → AddCircle (2 * π) → ℝ) (x : ℝ) (θ : AddCircle (2 * π)) : ℝ :=
  interactionNumerator1D R ρ x θ / normalisationFactor1D norm R ρ x θ

theorem alignmentInteraction1D_def (norm : AlignmentNormalisation) (R : ℝ)
    (ρ : ℝ → AddCircle (2 * π) → ℝ) (x : ℝ) (θ : AddCircle (2 * π)) :
    alignmentInteraction1D norm R ρ x θ =
      interactionNumerator1D R ρ x θ / normalisationFactor1D norm R ρ x θ := by rfl

theorem interactionNumerator1D_uniform (R x : ℝ) (θ : AddCircle (2 * π)) :
    interactionNumerator1D R (fun _ _ ↦ uniformDensity) x θ = 0 := by
  simp only [interactionNumerator1D_def, integral_mul_const, integral_circleSin_sub_left, zero_mul,
    integral_zero]

@[simp]
theorem alignmentInteraction1D_uniform (norm : AlignmentNormalisation) (R x : ℝ)
    (θ : AddCircle (2 * π)) :
    alignmentInteraction1D norm R (fun _ _ ↦ uniformDensity) x θ = 0 := by
  rw [alignmentInteraction1D_def, interactionNumerator1D_uniform, zero_div]

@[simp]
theorem normalisationFactor1D_uniform (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R)
    (x : ℝ) (θ : AddCircle (2 * π)) :
    normalisationFactor1D norm R (fun _ _ ↦ uniformDensity) x θ =
      match norm with
      | .full => 2 * R
      | .unnormalised => 1
      | .partialTheta => 1
      | .partialX => R / π := by
  rw [normalisationFactor1D_def]
  cases norm
  · simp only [integral_uniformDensity_circle]; exact volume_closedBall_real x hR.le
  · rfl
  · exact integral_uniformDensity_circle
  · have hpx : ∫ _ in Metric.closedBall x R, uniformDensity =
        uniformDensity * ∫ _ in Metric.closedBall x R, (1 : ℝ) := by
      rw [← integral_const_mul]; simp
    rw [hpx, volume_closedBall_real x hR.le, uniformDensity_def]
    field_simp [Real.pi_ne_zero]

theorem normalisationFactor1D_uniform_pos (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R)
    (x : ℝ) (θ : AddCircle (2 * π)) :
    0 < normalisationFactor1D norm R (fun _ _ ↦ uniformDensity) x θ := by
  rw [normalisationFactor1D_uniform norm hR x θ]; cases norm <;> positivity

/-- One-dimensional nonlinear Fokker–Planck PDE residual at `(t, x, θ)`:
`∂_t ρ + v₀ cos θ ∂_x ρ + ∂_θ ([F - h sin θ - γ I[ρ]] ρ) - Γ ∂_θ² ρ`. -/
def fpOperator1D (v₀ F h γ Γ : ℝ)
    (Iop : (ℝ → AddCircle (2 * π) → ℝ) → ℝ → AddCircle (2 * π) → ℝ)
    (ρ : ℝ → ℝ → AddCircle (2 * π) → ℝ) (t x θ : ℝ) : ℝ :=
  let flux : ℝ → ℝ := fun φ ↦
    (F - h * Real.sin φ - γ * Iop (ρ t) x (φ : AddCircle (2 * π))) *
      ρ t x (φ : AddCircle (2 * π))
  let dρdθ : ℝ → ℝ := fun φ ↦ deriv (fun ψ : ℝ ↦ ρ t x (ψ : AddCircle (2 * π))) φ
  deriv (fun s ↦ ρ s x (θ : AddCircle (2 * π))) t
    + posDrift1D v₀ θ * deriv (fun y ↦ ρ t y (θ : AddCircle (2 * π))) x
    + deriv flux θ - Γ * deriv dρdθ θ

theorem fpOperator1D_def (v₀ F h γ Γ : ℝ)
    (Iop : (ℝ → AddCircle (2 * π) → ℝ) → ℝ → AddCircle (2 * π) → ℝ)
    (ρ : ℝ → ℝ → AddCircle (2 * π) → ℝ) (t x θ : ℝ) :
    fpOperator1D v₀ F h γ Γ Iop ρ t x θ =
      deriv (fun s ↦ ρ s x (θ : AddCircle (2 * π))) t
        + posDrift1D v₀ θ * deriv (fun y ↦ ρ t y (θ : AddCircle (2 * π))) x
        + deriv (fun φ ↦
            (F - h * Real.sin φ - γ * Iop (ρ t) x (φ : AddCircle (2 * π))) *
              ρ t x (φ : AddCircle (2 * π))) θ
        - Γ * deriv (fun φ ↦ deriv (fun ψ : ℝ ↦ ρ t x (ψ : AddCircle (2 * π))) φ) θ := by rfl

/-- At `h = 0`, `ρ₀ = 1 / (2π)` is stationary for `fpOperator1D` across all normalisations. -/
theorem fpOperator1D_uniform_zero (norm : AlignmentNormalisation) (R v₀ F γ Γ t x θ : ℝ) :
    fpOperator1D v₀ F 0 γ Γ (alignmentInteraction1D norm R) (fun _ _ _ ↦ uniformDensity) t x θ =
      0 := by
  rw [fpOperator1D_def]; simp [alignmentInteraction1D_uniform]

/-! ### Section 3.4b: 1D Gâteaux linearisation and plane-wave alignment -/

/-- One-dimensional linearised alignment operator `I_lin^{1D}[φ]` around `ρ₀ = 1 / (2π)`. -/
def linearisedAlignment1D (norm : AlignmentNormalisation) (R : ℝ)
    (φ : ℝ → AddCircle (2 * π) → ℝ) (x : ℝ) (θ : AddCircle (2 * π)) : ℝ :=
  interactionNumerator1D R φ x θ /
    normalisationFactor1D norm R (fun _ _ ↦ uniformDensity) x θ

theorem linearisedAlignment1D_def (norm : AlignmentNormalisation) (R : ℝ)
    (φ : ℝ → AddCircle (2 * π) → ℝ) (x : ℝ) (θ : AddCircle (2 * π)) :
    linearisedAlignment1D norm R φ x θ =
      interactionNumerator1D R φ x θ /
        normalisationFactor1D norm R (fun _ _ ↦ uniformDensity) x θ := by rfl

private theorem continuous_integral_circle_of_continuous1D
    {F : ℝ → AddCircle (2 * π) → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun a : ℝ ↦ ∫ θ' : AddCircle (2 * π), F a θ') := by
  rw [continuous_iff_continuousAt]; intro a₀
  obtain ⟨M, hM⟩ := (isCompact_closedBall a₀ 1 |>.prod isCompact_univ).exists_bound_of_continuousOn
    hF.continuousOn
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ M)
    (Eventually.of_forall fun a ↦
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.mono (Metric.closedBall_mem_nhds a₀ zero_lt_one) fun a ha ↦
      Eventually.of_forall fun θ' ↦ hM (a, θ') ⟨ha, Set.mem_univ _⟩)
    (integrable_const M)
    (Eventually.of_forall fun θ' ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)

/-- First-order Gâteaux derivative of `alignmentInteraction1D` around `uniformDensity` for all
four normalisation variants. -/
theorem hasDerivAt_alignmentInteraction1D_uniform (norm : AlignmentNormalisation) {R : ℝ}
    (hR : 0 < R) (φ : ℝ → AddCircle (2 * π) → ℝ)
    (hφ : Continuous (Function.uncurry φ)) (x : ℝ) (θ : AddCircle (2 * π)) :
    HasDerivAt (fun ε : ℝ ↦
        alignmentInteraction1D norm R (fun x' θ' ↦ uniformDensity + ε * φ x' θ') x θ)
      (linearisedAlignment1D norm R φ x θ) 0 := by
  have hinner_int (x' : ℝ) :
      Integrable (fun θ' : AddCircle (2 * π) ↦ circleSin 1 (θ - θ') * φ x' θ') :=
    ((((circleSin 1).continuous.comp (continuous_const.sub continuous_snd)).mul hφ).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hphi_int (x' : ℝ) : Integrable (fun θ' : AddCircle (2 * π) ↦ φ x' θ') :=
    (hφ.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hunif_int :
      Integrable (fun θ' : AddCircle (2 * π) ↦ circleSin 1 (θ - θ') * uniformDensity) :=
    (((circleSin 1).continuous.comp (continuous_const.sub continuous_id)).mul_const
      uniformDensity).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnum (ε : ℝ) :
      interactionNumerator1D R (fun x' θ' ↦ uniformDensity + ε * φ x' θ') x θ =
        ε * interactionNumerator1D R φ x θ := by
    rw [interactionNumerator1D_def, interactionNumerator1D_def]
    have hcongr : (fun x' : ℝ ↦
          ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * (uniformDensity + ε * φ x' θ')) =
        fun x' ↦ ε * ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * φ x' θ' := by
      ext x'
      have hmul : (fun θ' : AddCircle (2 * π) ↦
            circleSin 1 (θ - θ') * (uniformDensity + ε * φ x' θ')) =
          fun θ' ↦ circleSin 1 (θ - θ') * uniformDensity +
            ε * (circleSin 1 (θ - θ') * φ x' θ') := funext fun _ ↦ by ring
      rw [hmul, integral_add hunif_int ((hinner_int x').const_mul ε), integral_const_mul,
        integral_mul_const, integral_circleSin_sub_left 1 θ, zero_mul, zero_add]
    rw [hcongr, integral_const_mul]
  let d₀ : ℝ := normalisationFactor1D norm R (fun _ _ ↦ uniformDensity) x θ
  have hd₀_pos : 0 < d₀ := normalisationFactor1D_uniform_pos norm hR x θ
  let d₁ : ℝ := match norm with
    | .full => ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), φ x' θ'
    | .unnormalised => 0
    | .partialTheta => ∫ θ' : AddCircle (2 * π), φ x θ'
    | .partialX => ∫ x' in Metric.closedBall x R, φ x' θ
  have hden (ε : ℝ) :
      normalisationFactor1D norm R (fun x' θ' ↦ uniformDensity + ε * φ x' θ') x θ =
        d₀ + ε * d₁ := by
    rw [normalisationFactor1D_def]
    cases norm <;> dsimp only [d₀, d₁] <;> rw [normalisationFactor1D_def]
    · have hinner_eq : (fun x' : ℝ ↦ ∫ θ' : AddCircle (2 * π), uniformDensity + ε * φ x' θ') =
          fun x' ↦ (1 : ℝ) + ε * ∫ θ' : AddCircle (2 * π), φ x' θ' := by
        ext x'
        rw [integral_add (integrable_const _) ((hphi_int x').const_mul ε),
          integral_const_mul, integral_uniformDensity_circle]
      have hd₀_eq : (∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), uniformDensity) =
          ∫ _ in Metric.closedBall x R, (1 : ℝ) := by simp only [integral_uniformDensity_circle]
      rw [hd₀_eq, hinner_eq,
        integral_add (integrableOn_const (isCompact_closedBall x R).measure_lt_top.ne)
          (((continuous_integral_circle_of_continuous1D hφ).continuousOn.integrableOn_compact
            (isCompact_closedBall x R)).const_mul ε), integral_const_mul]
    · simp
    · rw [integral_add (integrable_const _) ((hphi_int x).const_mul ε), integral_const_mul]
    · have hphi_x_cont : Continuous (fun x' : ℝ ↦ φ x' θ) :=
        hφ.comp (continuous_id.prodMk continuous_const)
      rw [integral_add (integrableOn_const (isCompact_closedBall x R).measure_lt_top.ne)
        ((hphi_x_cont.continuousOn.integrableOn_compact (isCompact_closedBall x R)).const_mul ε),
        integral_const_mul]
  have heq : (fun ε : ℝ ↦
        alignmentInteraction1D norm R (fun x' θ' ↦ uniformDensity + ε * φ x' θ') x θ) =
      fun ε ↦ (ε * interactionNumerator1D R φ x θ) / (d₀ + ε * d₁) := by
    ext ε; rw [alignmentInteraction1D_def, hnum ε, hden ε]
  rw [heq, linearisedAlignment1D_def]
  have hd_num : HasDerivAt (fun ε : ℝ ↦ ε * interactionNumerator1D R φ x θ)
      (interactionNumerator1D R φ x θ) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (interactionNumerator1D R φ x θ)
  have hd_den : HasDerivAt (fun ε : ℝ ↦ d₀ + ε * d₁) d₁ 0 :=
    ((hasDerivAt_const (0 : ℝ) d₀).add ((hasDerivAt_id' (0 : ℝ)).mul_const d₁)).congr_deriv
      (by ring)
  refine (hd_num.div hd_den (by simpa using hd₀_pos.ne')).congr_deriv ?_
  dsimp only [d₀]; simp only [zero_mul, add_zero, sub_zero]; field_simp [hd₀_pos.ne']

/-- Complex-linear extension of `linearisedAlignment1D` to complex perturbations. -/
def linearisedAlignment1D_C (norm : AlignmentNormalisation) (R : ℝ)
    (φ : ℝ → AddCircle (2 * π) → ℂ) (x : ℝ) (θ : AddCircle (2 * π)) : ℂ :=
  (normalisationFactor1D norm R (fun _ _ ↦ uniformDensity) x θ : ℂ)⁻¹ *
    ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * φ x' θ'

theorem linearisedAlignment1D_C_def (norm : AlignmentNormalisation) (R : ℝ)
    (φ : ℝ → AddCircle (2 * π) → ℂ) (x : ℝ) (θ : AddCircle (2 * π)) :
    linearisedAlignment1D_C norm R φ x θ =
      (normalisationFactor1D norm R (fun _ _ ↦ uniformDensity) x θ : ℂ)⁻¹ *
        ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
          (circleSin 1 (θ - θ') : ℂ) * φ x' θ' := by rfl

theorem linearisedAlignment1D_C_ofReal (norm : AlignmentNormalisation) (R : ℝ)
    (φ : ℝ → AddCircle (2 * π) → ℝ) (x : ℝ) (θ : AddCircle (2 * π)) :
    linearisedAlignment1D_C norm R (fun x' θ' ↦ (φ x' θ' : ℂ)) x θ =
      (linearisedAlignment1D norm R φ x θ : ℂ) := by
  rw [linearisedAlignment1D_C_def, linearisedAlignment1D_def, interactionNumerator1D_def]
  have hcongr : (fun x' : ℝ ↦
        ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * (φ x' θ' : ℂ)) =
      fun x' ↦ ((∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * φ x' θ' : ℝ) : ℂ) := by
    ext x'
    have hmul : (fun θ' : AddCircle (2 * π) ↦ (circleSin 1 (θ - θ') : ℂ) * (φ x' θ' : ℂ)) =
        fun θ' ↦ ((circleSin 1 (θ - θ') * φ x' θ' : ℝ) : ℂ) := funext fun _ ↦ by push_cast; rfl
    rw [hmul, integral_complex_ofReal]
  rw [hcongr, integral_complex_ofReal, Complex.ofReal_div, div_eq_inv_mul]

theorem integral_closedBall_real_cexp_shift {R : ℝ} (hR : 0 < R) (k x : ℝ) :
    ∫ x' in Metric.closedBall x R, Complex.exp (Complex.I * ((k * x' : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) *
        ((2 * R * intervalBesselFactor1D R k : ℝ) : ℂ) := by
  have hmp := MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) x
  have hpre : (fun s : ℝ ↦ x + s) ⁻¹' Metric.closedBall x R = Metric.closedBall 0 R := by
    ext s; simp [Metric.mem_closedBall]
  have hshift : ∫ x' in Metric.closedBall x R, Complex.exp (Complex.I * ((k * x' : ℝ) : ℂ)) =
      ∫ s in Metric.closedBall (0 : ℝ) R, Complex.exp (Complex.I * ((k * (x + s) : ℝ) : ℂ)) := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x)
      (fun x' ↦ Complex.exp (Complex.I * ((k * x' : ℝ) : ℂ))) (Metric.closedBall x R)]
  have hfac : (fun s : ℝ ↦ Complex.exp (Complex.I * ((k * (x + s) : ℝ) : ℂ))) =
      fun s ↦ Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((k * s : ℝ) : ℂ)) := funext fun s ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hne : ((2 * R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hint0 : ∫ s in Metric.closedBall (0 : ℝ) R, Complex.exp (Complex.I * ((k * s : ℝ) : ℂ)) =
      ((2 * R : ℝ) : ℂ) * (intervalBesselFactor1D R k : ℂ) := by
    rw [← integral_closedBall_real_cexp hR k, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [hshift, hfac, integral_const_mul, hint0]; push_cast; ring

theorem linearisedAlignment1D_C_fourierMode (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R)
    (k : ℝ) (m : ℤ) (x : ℝ) (θ : AddCircle (2 * π)) :
    linearisedAlignment1D_C norm R
        (fun x' θ' ↦ Complex.exp (Complex.I * ((k * x' : ℝ) : ℂ)) * fourier (T := 2 * π) m θ')
        x θ =
      (if m = 1 then
        -Complex.I * π * ((2 * R /
            normalisationFactor1D norm R (fun _ _ ↦ uniformDensity) x θ : ℝ) : ℂ) *
          (intervalBesselFactor1D R k : ℂ) * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) *
          fourier (T := 2 * π) 1 θ
      else if m = -1 then
        Complex.I * π * ((2 * R /
            normalisationFactor1D norm R (fun _ _ ↦ uniformDensity) x θ : ℝ) : ℂ) *
          (intervalBesselFactor1D R k : ℂ) * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) *
          fourier (T := 2 * π) (-1) θ
      else 0) := by
  rw [linearisedAlignment1D_C_def]
  have hinner : (fun x' : ℝ ↦
        ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) *
          (Complex.exp (Complex.I * ((k * x' : ℝ) : ℂ)) * fourier (T := 2 * π) m θ')) =
      fun x' ↦ Complex.exp (Complex.I * ((k * x' : ℝ) : ℂ)) *
        ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * fourier (T := 2 * π) m θ' := by
    ext x'; rw [← integral_const_mul]; congr 1; ext θ'; ring
  rw [hinner, integral_mul_const, integral_closedBall_real_cexp_shift hR k x,
    integral_sin_sub_mul_fourier θ m]
  split_ifs <;> push_cast <;> ring

/-! ### Section 3.4c: 1D transport, reference operator `homogRefOperator1D`, and decoupling -/

/-- One-dimensional Fourier-space transport operator `T₁(v₀, k)` on `CircleSobolev s ℂ`:
`(T₁ φ)_m = -(i v₀ k / 2) (φ̂_{m-1} + φ̂_{m+1})`, representing `-i v₀ k cos θ`. -/
def transportOp1D (s v₀ k : ℝ) : CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  -(Complex.I * ((v₀ * k : ℝ) : ℂ) / 2) • (CircleSobolev.shift 1 + CircleSobolev.shift (-1))

theorem transportOp1D_def (s v₀ k : ℝ) :
    transportOp1D s v₀ k =
      -(Complex.I * ((v₀ * k : ℝ) : ℂ) / 2) •
        (CircleSobolev.shift 1 + CircleSobolev.shift (-1)) := by rfl

@[simp]
theorem coeff_transportOp1D (s v₀ k : ℝ) (φ : CircleSobolev s ℂ) (m : ℤ) :
    (transportOp1D s v₀ k φ).coeff m =
      -(Complex.I * ((v₀ * k : ℝ) : ℂ) / 2) * (φ.coeff (m - 1) + φ.coeff (m + 1)) := by
  rw [transportOp1D_def]; simp [sub_neg_eq_add]; ring

@[simp]
theorem transportOp1D_zero_speed (s k : ℝ) : transportOp1D s 0 k = 0 := by
  rw [transportOp1D_def]; simp

@[simp]
theorem transportOp1D_zero_k (s v₀ : ℝ) : transportOp1D s v₀ 0 = 0 := by
  rw [transportOp1D_def]; simp

theorem toContinuousMap_transportOp1D {s : ℝ} (hs : 1 / 2 < s) (v₀ k : ℝ)
    (φ : CircleSobolev s ℂ) (θ : AddCircle (2 * π)) :
    CircleSobolev.toContinuousMap (2 * π) hs (transportOp1D s v₀ k φ) θ =
      -Complex.I * ((v₀ * k : ℝ) : ℂ) * (circleCos 1 θ : ℂ) *
        CircleSobolev.toContinuousMap (2 * π) hs φ θ := by
  rw [transportOp1D_def]
  simp only [smul_apply, add_apply, map_smul, map_add, ContinuousMap.coe_smul,
    ContinuousMap.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    CircleSobolev.toContinuousMap_shift, fourier_two_pi_eq 1 θ, fourier_two_pi_eq (-1) θ]
  have hcos_neg : circleCos (-1) θ = circleCos 1 θ := by
    induction θ using QuotientAddGroup.induction_on with | H t => simp [circleCos_coe]
  have hsin_neg : circleSin (-1) θ = -circleSin 1 θ := by
    induction θ using QuotientAddGroup.induction_on with | H t => simp [circleSin_coe]
  rw [hcos_neg, hsin_neg, Complex.ofReal_neg]; ring

/-- Skew-Hermiticity of `transportOp1D` on `H⁰ = L²`: `Re ⟪ψ, T₁(v₀, k) ψ⟫ = 0`. -/
theorem re_inner_transportOp1D_eq_zero (v₀ k : ℝ) (ψ : CircleSobolev 0 ℂ) :
    (inner ℂ ψ (transportOp1D 0 v₀ k ψ)).re = 0 := by
  have htsum := CircleSobolev.inner_eq_tsum ψ (transportOp1D 0 v₀ k ψ)
  simp only [mul_zero, CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
    coeff_transportOp1D, RCLike.inner_apply'] at htsum
  have hℓ2 : Summable fun m : ℤ ↦ ‖ψ.coeff m‖ ^ 2 := by
    simpa only [mul_zero, CircleSobolev.weight_zero_left, one_mul] using
      (CircleSobolev.hasSum_norm_sq ψ).summable
  have hℓ2_shift : Summable fun m : ℤ ↦ ‖ψ.coeff (m - 1)‖ ^ 2 :=
    (Equiv.subRight (1 : ℤ)).summable_iff.2 hℓ2
  have hsum1 : Summable fun m : ℤ ↦ starRingEnd ℂ (ψ.coeff m) * ψ.coeff (m - 1) := by
    refine Summable.of_norm_bounded ((hℓ2.add hℓ2_shift).mul_left (1 / 2)) fun m ↦ ?_
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖ψ.coeff m‖ - ‖ψ.coeff (m - 1)‖)]
  have hconj := Complex.conjCLE.toContinuousLinearMap.hasSum hsum1.hasSum
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hconj
  have hsum2 : Summable fun m : ℤ ↦ starRingEnd ℂ (ψ.coeff m) * ψ.coeff (m + 1) := by
    refine ((Equiv.addRight (1 : ℤ)).summable_iff.2 hconj.summable).congr fun m ↦ ?_
    dsimp only [Function.comp_apply, Equiv.coe_addRight]
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, add_sub_cancel_right, mul_comm]
  have hreindex : ∑' m : ℤ, starRingEnd ℂ (ψ.coeff m) * ψ.coeff (m + 1) =
      starRingEnd ℂ (∑' m : ℤ, starRingEnd ℂ (ψ.coeff m) * ψ.coeff (m - 1)) := by
    rw [← hconj.tsum_eq, ← (Equiv.addRight (1 : ℤ)).tsum_eq
      (fun m ↦ starRingEnd ℂ (starRingEnd ℂ (ψ.coeff m) * ψ.coeff (m - 1)))]
    refine tsum_congr fun m ↦ ?_
    dsimp only [Equiv.coe_addRight]
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, add_sub_cancel_right, mul_comm]
  have hsplit : inner ℂ ψ (transportOp1D 0 v₀ k ψ) =
      -(Complex.I * ((v₀ * k : ℝ) : ℂ) / 2) *
        ((∑' m : ℤ, starRingEnd ℂ (ψ.coeff m) * ψ.coeff (m - 1)) +
          ∑' m : ℤ, starRingEnd ℂ (ψ.coeff m) * ψ.coeff (m + 1)) := by
    rw [htsum, ← hsum1.tsum_add hsum2, ← (hsum1.add hsum2).tsum_mul_left]
    exact tsum_congr fun m ↦ by ring
  rw [hsplit, hreindex]
  set S : ℂ := ∑' m : ℤ, starRingEnd ℂ (ψ.coeff m) * ψ.coeff (m - 1)
  have hreal : S + starRingEnd ℂ S = ((2 * S.re : ℝ) : ℂ) := by apply Complex.ext <;> simp; ring
  rw [hreal]; simp

/-- One-dimensional linearised reference operator `L₁(k) : H² → H⁰` at `h = 0` with wavenumber
`k : ℝ` and alignment prefactor `A = A(γ)`. -/
def homogRefOperator1D (v₀ F Γ A R k : ℝ) : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  (transportOp1D 0 v₀ k).comp (CircleSobolev.inclusion (by norm_num))
    + (Γ : ℂ) • ((CircleSobolev.derivative (2 * π) (show (0 : ℝ) + 1 ≤ 1 by norm_num)).comp
        (CircleSobolev.derivative (2 * π) (show (1 : ℝ) + 1 ≤ 2 by norm_num)))
    - (F : ℂ) • CircleSobolev.derivative (2 * π) (show (0 : ℝ) + 1 ≤ 2 by norm_num)
    + ((A * intervalBesselFactor1D R k : ℂ)) •
        ((CircleSobolev.single (s := (0 : ℝ)) 1).comp (CircleSobolev.coeffCLM 1) +
          (CircleSobolev.single (s := (0 : ℝ)) (-1)).comp (CircleSobolev.coeffCLM (-1)))

theorem homogRefOperator1D_def (v₀ F Γ A R k : ℝ) :
    homogRefOperator1D v₀ F Γ A R k =
      (transportOp1D 0 v₀ k).comp (CircleSobolev.inclusion (by norm_num))
        + (Γ : ℂ) • ((CircleSobolev.derivative (2 * π) (show (0 : ℝ) + 1 ≤ 1 by norm_num)).comp
            (CircleSobolev.derivative (2 * π) (show (1 : ℝ) + 1 ≤ 2 by norm_num)))
        - (F : ℂ) • CircleSobolev.derivative (2 * π) (show (0 : ℝ) + 1 ≤ 2 by norm_num)
        + ((A * intervalBesselFactor1D R k : ℂ)) •
            ((CircleSobolev.single (s := (0 : ℝ)) 1).comp (CircleSobolev.coeffCLM 1) +
              (CircleSobolev.single (s := (0 : ℝ)) (-1)).comp (CircleSobolev.coeffCLM (-1))) := by
  rfl

theorem coeff_homogRefOperator1D (v₀ F Γ A R k : ℝ) (φ : CircleSobolev 2 ℂ) (m : ℤ) :
    (homogRefOperator1D v₀ F Γ A R k φ).coeff m =
      -(Complex.I * ((v₀ * k : ℝ) : ℂ) / 2) * (φ.coeff (m - 1) + φ.coeff (m + 1)) +
        (if m = 1 ∨ m = -1 then (A * intervalBesselFactor1D R k : ℂ) else 0) * φ.coeff m -
        ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ)) * φ.coeff m := by
  rw [homogRefOperator1D_def]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    CircleSobolev.coeff_add, CircleSobolev.coeff_sub, CircleSobolev.coeff_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff_transportOp1D, CircleSobolev.coeff_inclusion,
    CircleSobolev.coeff_derivative, CircleSobolev.coeff_single, CircleSobolev.coeffCLM_apply]
  have hfac : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (m : ℂ) := by push_cast; field_simp [hpi]
  rw [hfac, show (Complex.I * (m : ℂ)) * ((Complex.I * (m : ℂ)) * φ.coeff m) =
      -((m : ℂ) ^ 2) * φ.coeff m by ring_nf; rw [Complex.I_sq]; ring]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp; ring
  · rcases eq_or_ne m (-1) with rfl | hmn1
    · simp [sub_neg_eq_add]; ring
    · simp [hm1, hmn1]; ring

private theorem summable_norm_sq_inclusion1D (φ : CircleSobolev 2 ℂ) :
    Summable fun m : ℤ ↦ ‖φ.coeff m‖ ^ 2 := by
  simpa only [mul_zero, CircleSobolev.weight_zero_left, one_mul, CircleSobolev.coeff_inclusion]
    using (CircleSobolev.hasSum_norm_sq
      (CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ)).summable

private theorem summable_int_sq_mul_norm_sq1D (φ : CircleSobolev 2 ℂ) :
    Summable fun m : ℤ ↦ (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2 := by
  refine (CircleSobolev.hasSum_norm_sq φ).summable.of_nonneg_of_le (fun _ ↦ by positivity)
    fun m ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsq : |(m : ℝ)| ^ 2 ≤ (1 + |(m : ℝ)|) ^ (2 * 2 : ℕ) :=
    (by nlinarith [abs_nonneg (m : ℝ)] : |(m : ℝ)| ^ 2 ≤ (1 + |(m : ℝ)|) ^ 2).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg (m : ℝ)]) (by norm_num))
  rw [sq_abs] at hsq; rw [CircleSobolev.weight_def]; convert hsq using 1; norm_cast

private def complZeroOneNegOneEquiv1D :
    {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1} ≃ {m : ℤ // m ∉ ({0, 1, -1} : Finset ℤ)} where
  toFun := fun ⟨m, hm⟩ ↦ ⟨m, by simp [hm.1, hm.2.1, hm.2.2]⟩
  invFun := fun ⟨m, hm⟩ ↦
    ⟨m, fun h ↦ hm (by simp [h]), fun h ↦ hm (by simp [h]), fun h ↦ hm (by simp [h])⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

/-- Exact real quadratic form identity for `homogRefOperator1D`:
`Re ⟪φ, L₁(k) φ⟫ = (A S_R^{1D}(k) - Γ)(|φ̂₁|² + |φ̂_{-1}|²) - ∑_{m ∉ {0, ±1}} Γ m² |φ̂_m|²`. -/
theorem re_inner_homogRefOperator1D (v₀ F Γ A R k : ℝ) (φ : CircleSobolev 2 ℂ) :
    (inner ℂ (CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ)
        (homogRefOperator1D v₀ F Γ A R k φ)).re =
      (A * intervalBesselFactor1D R k - Γ) * (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) -
        ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2 := by
  let ψ : CircleSobolev 0 ℂ := CircleSobolev.inclusion (by norm_num) φ
  let D : CircleSobolev 0 ℂ :=
    (Γ : ℂ) • ((CircleSobolev.derivative (2 * π) (show (0 : ℝ) + 1 ≤ 1 by norm_num)).comp
        (CircleSobolev.derivative (2 * π) (show (1 : ℝ) + 1 ≤ 2 by norm_num))) φ
      - (F : ℂ) • CircleSobolev.derivative (2 * π) (show (0 : ℝ) + 1 ≤ 2 by norm_num) φ
      + ((A * intervalBesselFactor1D R k : ℂ)) •
          (CircleSobolev.single (s := (0 : ℝ)) 1 (φ.coeff 1) +
            CircleSobolev.single (s := (0 : ℝ)) (-1) (φ.coeff (-1)))
  have hsplit : homogRefOperator1D v₀ F Γ A R k φ = transportOp1D 0 v₀ k ψ + D := by
    rw [homogRefOperator1D_def]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      CircleSobolev.coeffCLM_apply, ψ, D]
    abel
  rw [hsplit, inner_add_right, Complex.add_re, re_inner_transportOp1D_eq_zero, zero_add]
  have hcoeff_D (m : ℤ) :
      D.coeff m = ((if m = 1 ∨ m = -1 then (A * intervalBesselFactor1D R k : ℂ) else 0) -
          ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))) * φ.coeff m := by
    have hD := coeff_homogRefOperator1D v₀ F Γ A R k φ m
    rw [hsplit, CircleSobolev.coeff_add, Pi.add_apply, coeff_transportOp1D] at hD
    simp only [ψ, CircleSobolev.coeff_inclusion] at hD
    rw [add_sub_assoc] at hD; rw [eq_sub_of_add_eq' hD]; ring
  have htsum := CircleSobolev.inner_eq_tsum ψ D
  simp only [mul_zero, CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
    CircleSobolev.coeff_inclusion, hcoeff_D, RCLike.inner_apply', ψ] at htsum
  have hterm_re (m : ℤ) :
      (starRingEnd ℂ (φ.coeff m) * (((if m = 1 ∨ m = -1 then (A * intervalBesselFactor1D R k : ℂ)
          else 0) - ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))) *
          φ.coeff m)).re =
        ((if m = 1 ∨ m = -1 then A * intervalBesselFactor1D R k else 0) - Γ * (m : ℝ) ^ 2) *
          ‖φ.coeff m‖ ^ 2 := by
    have hmul : starRingEnd ℂ (φ.coeff m) * φ.coeff m = ((‖φ.coeff m‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre1 : starRingEnd ℂ (φ.coeff m) *
        (((if m = 1 ∨ m = -1 then (A * intervalBesselFactor1D R k : ℂ) else 0) -
            ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))) * φ.coeff m) =
        (((if m = 1 ∨ m = -1 then A * intervalBesselFactor1D R k else 0) -
            Γ * (m : ℝ) ^ 2 : ℝ) : ℂ) * ((‖φ.coeff m‖ ^ 2 : ℝ) : ℂ) -
          Complex.I * (((m : ℝ) * F * ‖φ.coeff m‖ ^ 2 : ℝ) : ℂ) := by
      rw [show starRingEnd ℂ (φ.coeff m) *
          (((if m = 1 ∨ m = -1 then (A * intervalBesselFactor1D R k : ℂ) else 0) -
              ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))) * φ.coeff m) =
          ((if m = 1 ∨ m = -1 then (A * intervalBesselFactor1D R k : ℂ) else 0) -
              ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))) *
            (starRingEnd ℂ (φ.coeff m) * φ.coeff m) by ring, hmul]
      split_ifs <;> push_cast <;> ring
    rw [hre1]; simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul]
  have hsum_c : Summable fun m : ℤ ↦
      starRingEnd ℂ (φ.coeff m) * (((if m = 1 ∨ m = -1 then (A * intervalBesselFactor1D R k : ℂ)
          else 0) - ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))) *
          φ.coeff m) := by
    have h2 : Summable fun m : ℤ ↦
        ((|A * intervalBesselFactor1D R k| + |F|) + (|Γ| + |F|) * (m : ℝ) ^ 2) *
          ‖φ.coeff m‖ ^ 2 := by
      have ha := (summable_norm_sq_inclusion1D φ).mul_left (|A * intervalBesselFactor1D R k| + |F|)
      have hb := (summable_int_sq_mul_norm_sq1D φ).mul_left (|Γ| + |F|)
      exact (ha.add hb).congr fun m ↦ by ring
    refine Summable.of_norm_bounded h2 fun m ↦ ?_
    rw [norm_mul, RCLike.norm_conj, norm_mul]
    have h1 : ‖if m = 1 ∨ m = -1 then (A * intervalBesselFactor1D R k : ℂ) else 0‖ ≤
        |A * intervalBesselFactor1D R k| := by
      split_ifs
      · rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
      · rw [norm_zero]; exact abs_nonneg _
    have h2' : ‖(Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ)‖ ≤
        |Γ| * (m : ℝ) ^ 2 + |F| * |(m : ℝ)| := by
      refine (norm_add_le _ _).trans (add_le_add (by simp [norm_pow, Real.norm_eq_abs]) ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
        Real.norm_eq_abs, mul_comm |F|]
    have hnorm := (norm_sub_le _ _).trans (add_le_add h1 h2')
    have hm_le : |(m : ℝ)| ≤ 1 + (m : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (|(m : ℝ)| - 1), sq_abs (m : ℝ)]
    have hle : (|A * intervalBesselFactor1D R k| + (|Γ| * (m : ℝ) ^ 2 + |F| * |(m : ℝ)|)) *
        ‖φ.coeff m‖ ^ 2 ≤ ((|A * intervalBesselFactor1D R k| + |F|) +
          (|Γ| + |F|) * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg F]) (sq_nonneg _)
    exact (show ‖φ.coeff m‖ * (‖_‖ * ‖φ.coeff m‖) = ‖_‖ * ‖φ.coeff m‖ ^ 2 by ring).trans_le
      ((mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)).trans hle)
  have hre_tsum := (Complex.reCLM.hasSum hsum_c.hasSum).tsum_eq
  dsimp only [Complex.reCLM_apply] at hre_tsum
  rw [htsum, ← hre_tsum]
  have hsum_r : Summable fun m : ℤ ↦
      ((if m = 1 ∨ m = -1 then A * intervalBesselFactor1D R k else 0) - Γ * (m : ℝ) ^ 2) *
        ‖φ.coeff m‖ ^ 2 :=
    (Complex.reCLM.hasSum hsum_c.hasSum).summable.congr fun m ↦ by
      simp only [Complex.reCLM_apply]; exact hterm_re m
  have hfin : ∑ m ∈ ({0, 1, -1} : Finset ℤ),
        ((if m = 1 ∨ m = -1 then A * intervalBesselFactor1D R k else 0) -
            Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 =
      (A * intervalBesselFactor1D R k - Γ) * (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) := by
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]
    norm_num; ring
  have hcompl :
      ∑' m : {m : ℤ // m ∉ ({0, 1, -1} : Finset ℤ)},
          ((if (m : ℤ) = 1 ∨ (m : ℤ) = -1 then A * intervalBesselFactor1D R k else 0) -
              Γ * ((m : ℤ) : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 =
        -(∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2) := by
    rw [← complZeroOneNegOneEquiv1D.tsum_eq, ← tsum_neg]
    exact tsum_congr fun ⟨m, _, hm1, hmn1⟩ ↦ by simp [complZeroOneNegOneEquiv1D, hm1, hmn1]
  calc ∑' m : ℤ, (starRingEnd ℂ (φ.coeff m) * (((if m = 1 ∨ m = -1 then
          (A * intervalBesselFactor1D R k : ℂ) else 0) -
          ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))) * φ.coeff m)).re
      = ∑' m : ℤ, ((if m = 1 ∨ m = -1 then A * intervalBesselFactor1D R k else 0) -
          Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 := tsum_congr hterm_re
    _ = (∑ m ∈ ({0, 1, -1} : Finset ℤ), _) +
          (∑' m : {m : ℤ // m ∉ ({0, 1, -1} : Finset ℤ)}, _) :=
        (hsum_r.sum_add_tsum_subtype_compl ({0, 1, -1} : Finset ℤ)).symm
    _ = _ := by rw [hfin, hcompl]; ring

/-- Diagonal spectrum of `homogRefOperator1D` at `k = 0`. -/
theorem homogRefOperator1D_zero_k_single (v₀ F Γ A R : ℝ) (m : ℤ) (c : ℂ) :
    homogRefOperator1D v₀ F Γ A R 0 (CircleSobolev.single m c) =
      ((if m = 1 ∨ m = -1 then A - Γ else -(Γ * (m : ℝ) ^ 2) : ℝ) -
          Complex.I * (m : ℂ) * (F : ℂ)) • CircleSobolev.single (s := (0 : ℝ)) m c := by
  ext n
  rw [coeff_homogRefOperator1D, CircleSobolev.coeff_smul, CircleSobolev.coeff_single,
    CircleSobolev.coeff_single, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne n m with rfl | hnm
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp; ring
    · rcases eq_or_ne n (-1) with rfl | hnn1
      · simp; ring
      · simp [hn1, hnn1]; ring
  · simp [Pi.single_apply, hnm]

/-- Diagonal spectrum of `homogRefOperator1D` at zero propulsion speed `v₀ = 0`. -/
theorem homogRefOperator1D_zero_speed_single (F Γ A R k : ℝ) (m : ℤ) (c : ℂ) :
    homogRefOperator1D 0 F Γ A R k (CircleSobolev.single m c) =
      ((if m = 1 ∨ m = -1 then A * intervalBesselFactor1D R k - Γ else -(Γ * (m : ℝ) ^ 2) : ℝ) -
          Complex.I * (m : ℂ) * (F : ℂ)) • CircleSobolev.single (s := (0 : ℝ)) m c := by
  ext n
  rw [coeff_homogRefOperator1D, CircleSobolev.coeff_smul, CircleSobolev.coeff_single,
    CircleSobolev.coeff_single, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne n m with rfl | hnm
  · simp only [Pi.single_eq_same, zero_mul, Complex.ofReal_zero, mul_zero, zero_div, neg_zero,
      zero_add]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp; ring
    · rcases eq_or_ne n (-1) with rfl | hnn1
      · simp; ring
      · simp [hn1, hnn1]; ring
  · simp [Pi.single_apply, hnm]

theorem re_inner_homogRefOperator1D_indep_F (v₀ F₁ F₂ Γ A R k : ℝ) (φ : CircleSobolev 2 ℂ) :
    (inner ℂ (CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ)
        (homogRefOperator1D v₀ F₁ Γ A R k φ)).re =
      (inner ℂ (CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ)
        (homogRefOperator1D v₀ F₂ Γ A R k φ)).re := by
  rw [re_inner_homogRefOperator1D, re_inner_homogRefOperator1D]

private theorem integral_volume_fourier_neg_mul_circle1D (f : C(AddCircle (2 * π), ℂ)) (m : ℤ) :
    (∫ θ' : AddCircle (2 * π), fourier (T := 2 * π) (-m) θ' * f θ') =
      (2 * π : ℂ) * fourierCoeff f m := by
  rw [← AddCircle.intervalIntegral_preimage (2 * π) 0, fourierCoeff_eq_intervalIntegral f m 0]
  simp only [zero_add, smul_eq_mul, Complex.real_smul, one_div]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

private theorem linearisedAlignment1D_C_planeWave (norm : AlignmentNormalisation) {R : ℝ}
    (hR : 0 < R) (k : ℝ) (u : C(AddCircle (2 * π), ℂ)) (x : ℝ) (θ : AddCircle (2 * π)) :
    linearisedAlignment1D_C norm R
        (fun x' θ' ↦ Complex.exp (Complex.I * ((k * x' : ℝ) : ℂ)) * u θ') x θ =
      Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) *
        ((2 * R * intervalBesselFactor1D R k /
          normalisationFactor1D norm R (fun _ _ ↦ uniformDensity) x 0 : ℝ) : ℂ) *
        (-Complex.I * π * fourierCoeff u 1 * fourier (T := 2 * π) 1 θ +
          Complex.I * π * fourierCoeff u (-1) * fourier (T := 2 * π) (-1) θ) := by
  rw [linearisedAlignment1D_C_def]
  have hinner : (fun x' : ℝ ↦
        ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) *
          (Complex.exp (Complex.I * ((k * x' : ℝ) : ℂ)) * u θ')) =
      fun x' ↦ Complex.exp (Complex.I * ((k * x' : ℝ) : ℂ)) *
        ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * u θ' := by
    ext x'; rw [← integral_const_mul]; congr 1; ext θ'; ring
  have hsub : ∀ θ' : AddCircle (2 * π),
      (circleSin 1 (θ - θ') : ℂ) * u θ' =
        (fourier (T := 2 * π) 1 θ / (2 * Complex.I)) * (fourier (T := 2 * π) (-1) θ' * u θ') -
          (fourier (T := 2 * π) (-1) θ / (2 * Complex.I)) *
            (fourier (T := 2 * π) 1 θ' * u θ') := fun θ' ↦ by
    rw [circleSin_one_eq_fourier (θ - θ')]
    have hf1 : ∀ n : ℤ, fourier (T := 2 * π) n (θ - θ') =
        fourier (T := 2 * π) n θ * fourier (T := 2 * π) (-n) θ' := fun n ↦ by
      induction θ using QuotientAddGroup.induction_on with | H x₀ =>
      induction θ' using QuotientAddGroup.induction_on with | H y₀ =>
      rw [← QuotientAddGroup.mk_sub, fourier_two_pi_coe_apply, fourier_two_pi_coe_apply,
        fourier_two_pi_coe_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hf1 1, hf1 (-1), neg_neg]; ring
  have hint (n m : ℤ) : Integrable (fun θ' : AddCircle (2 * π) ↦
      (fourier (T := 2 * π) n θ / (2 * Complex.I)) *
        (fourier (T := 2 * π) m θ' * u θ')) volume :=
    (((fourier m).continuous.mul u.continuous).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htheta : (∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * u θ') =
      -Complex.I * π * fourierCoeff u 1 * fourier (T := 2 * π) 1 θ +
        Complex.I * π * fourierCoeff u (-1) * fourier (T := 2 * π) (-1) θ := by
    simp_rw [hsub]
    rw [integral_sub (hint 1 (-1)) (hint (-1) 1), integral_const_mul, integral_const_mul,
      integral_volume_fourier_neg_mul_circle1D u 1,
      show (fourier (T := 2 * π) 1 : AddCircle (2 * π) → ℂ) = fourier (T := 2 * π) (-(-1)) by
        rw [neg_neg],
      integral_volume_fourier_neg_mul_circle1D u (-1)]
    field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
  rw [hinner, integral_mul_const, integral_closedBall_real_cexp_shift hR k x, htheta,
    normalisationFactor1D_uniform norm hR x θ, normalisationFactor1D_uniform norm hR x 0]
  push_cast; ring

private theorem neg_deriv_planeWave_posDrift1D_h0 (v₀ k : ℝ) (φ : CircleSobolev 1 ℂ)
    (x θ : ℝ) :
    -(posDrift1D v₀ θ : ℂ) * deriv (fun y : ℝ ↦
        Complex.exp (Complex.I * ((k * y : ℝ) : ℂ)) *
          CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) φ
            (θ : AddCircle (2 * π))) x =
      Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) *
        CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
          (transportOp1D 1 v₀ k φ) (θ : AddCircle (2 * π)) := by
  let c : ℂ :=
    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) φ (θ : AddCircle (2 * π))
  have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * ((k * y : ℝ) : ℂ)) (Complex.I * (k : ℂ)) x :=
    ((((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (k : ℂ)).const_mul
      Complex.I).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp only [Complex.ofRealCLM_apply]; push_cast; ring)).congr_deriv (by simp)
  rw [(hlin.cexp.mul_const c).deriv,
    toContinuousMap_transportOp1D (by norm_num : (1 : ℝ) / 2 < 1) v₀ k φ (θ : AddCircle (2 * π)),
    posDrift1D_def, circleCos_coe, Int.cast_one, one_mul]
  dsimp only [c]; push_cast; ring

/-- Physical-space 1D `h = 0` plane-wave PDE decoupling for all four `AlignmentNormalisation`
variants (`subsec:numerics-h0`). -/
theorem linearisedPDE1D_h0_planeWave (norm : AlignmentNormalisation) (v₀ F γ Γ : ℝ)
    {R : ℝ} (hR : 0 < R) (k : ℝ) (φ : CircleSobolev 3 ℂ) :
    let u : C(AddCircle (2 * π), ℂ) :=
      CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
    let η : ℝ → AddCircle (2 * π) → ℂ :=
      fun x' θ' ↦ Complex.exp (Complex.I * ((k * x' : ℝ) : ℂ)) * u θ'
    ∃ ψ : C(AddCircle (2 * π), ℂ),
      CircleSobolev.ofContinuousMap (2 * π) ψ =
        homogRefOperator1D v₀ F Γ (linearisedPrefactor1D norm R γ) R k
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ∧
      ∀ x θ : ℝ,
        -(posDrift1D v₀ θ : ℂ) * deriv (fun y ↦ η y (θ : AddCircle (2 * π))) x +
          (Γ : ℂ) * deriv (fun φ₀ : ℝ ↦
            deriv (fun ψ₀ : ℝ ↦ η x (ψ₀ : AddCircle (2 * π))) φ₀) θ +
          (γ * uniformDensity : ℂ) * deriv (fun φ₀ : ℝ ↦
            linearisedAlignment1D_C norm R η x (φ₀ : AddCircle (2 * π))) θ -
          (F : ℂ) * deriv (fun φ₀ : ℝ ↦ η x (φ₀ : AddCircle (2 * π))) θ =
          Complex.exp (Complex.I * ((k * x : ℝ) : ℂ)) * ψ (θ : AddCircle (2 * π)) := by
  dsimp only
  let A : ℝ := linearisedPrefactor1D norm R γ
  let φ₁ : CircleSobolev 1 ℂ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) φ
  let φ' : CircleSobolev 2 ℂ :=
    CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ
  let φ'' : CircleSobolev 1 ℂ :=
    CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) φ'
  let align₁ : CircleSobolev 1 ℂ :=
    CircleSobolev.single (s := (1 : ℝ)) 1 (φ.coeff 1) +
      CircleSobolev.single (s := (1 : ℝ)) (-1) (φ.coeff (-1))
  let ψ₁ : CircleSobolev 1 ℂ :=
    transportOp1D 1 v₀ k φ₁ + (Γ : ℂ) • φ'' -
      (F : ℂ) • CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 3) φ +
      ((A * intervalBesselFactor1D R k : ℂ)) • align₁
  let ψ : C(AddCircle (2 * π), ℂ) :=
    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) ψ₁
  refine ⟨ψ, ?_, fun x θ ↦ ?_⟩
  · rw [CircleSobolev.ofContinuousMap_toContinuousMap]
    refine CircleSobolev.coeff_injective (funext fun m ↦ ?_)
    rw [CircleSobolev.coeff_inclusion, coeff_homogRefOperator1D]
    simp only [ψ₁, align₁, φ₁, φ', φ'', CircleSobolev.coeff_add, CircleSobolev.coeff_sub,
      CircleSobolev.coeff_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      coeff_transportOp1D, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative,
      CircleSobolev.coeff_single]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfac : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (m : ℂ) := by push_cast; field_simp [hpi]
    rw [hfac, show (Complex.I * (m : ℂ)) * ((Complex.I * (m : ℂ)) * φ.coeff m) =
        -((m : ℂ) ^ 2) * φ.coeff m by ring_nf; rw [Complex.I_sq]; ring]
    rcases eq_or_ne m 1 with rfl | hm1
    · simp [A]; ring
    · rcases eq_or_ne m (-1) with rfl | hmn1
      · simp [A, sub_neg_eq_add]; ring
      · simp [hm1, hmn1]; ring
  · let u : C(AddCircle (2 * π), ℂ) :=
      CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
    let η : ℝ → AddCircle (2 * π) → ℂ :=
      fun x' θ' ↦ Complex.exp (Complex.I * ((k * x' : ℝ) : ℂ)) * u θ'
    let Eₓ : ℂ := Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))
    have hu1 : u = CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) φ₁ :=
      (CircleSobolev.toContinuousMap_inclusion (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
        (by norm_num : (1 : ℝ) ≤ 3) φ).symm
    have htr : -(posDrift1D v₀ θ : ℂ) * deriv (fun y ↦ η y (θ : AddCircle (2 * π))) x =
        Eₓ * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
          (transportOp1D 1 v₀ k φ₁) (θ : AddCircle (2 * π)) := by
      simpa only [η, hu1, Eₓ] using neg_deriv_planeWave_posDrift1D_h0 v₀ k φ₁ x θ
    have hu_der : ∀ φ₀ : ℝ, HasDerivAt (fun ψ₀ : ℝ ↦ u (ψ₀ : AddCircle (2 * π)))
        (CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) φ'
          (φ₀ : AddCircle (2 * π))) φ₀ :=
      CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π) (by norm_num : (1 : ℝ) / 2 < 2)
        (by norm_num : (2 : ℝ) + 1 ≤ 3) φ
    have hd1_fn : (fun φ₀ : ℝ ↦ deriv (fun ψ₀ : ℝ ↦ η x (ψ₀ : AddCircle (2 * π))) φ₀) =
        fun φ₀ : ℝ ↦ Eₓ * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) φ'
          (φ₀ : AddCircle (2 * π)) := funext fun φ₀ ↦ ((hu_der φ₀).const_mul Eₓ).deriv
    have hd1_at : deriv (fun φ₀ : ℝ ↦ η x (φ₀ : AddCircle (2 * π))) θ =
        Eₓ * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
          (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 3) φ)
          (θ : AddCircle (2 * π)) := by
      have hinc : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) φ' =
          CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 3) φ :=
        CircleSobolev.coeff_injective (funext fun m ↦ by simp [φ', CircleSobolev.coeff_derivative])
      have htc := CircleSobolev.toContinuousMap_inclusion (2 * π)
        (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) ≤ 2) φ'
      rw [hinc] at htc; rw [congrFun hd1_fn θ, htc]
    have hd2_at : deriv (fun φ₀ : ℝ ↦
        deriv (fun ψ₀ : ℝ ↦ η x (ψ₀ : AddCircle (2 * π))) φ₀) θ =
        Eₓ * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) φ''
          (θ : AddCircle (2 * π)) := by
      rw [hd1_fn]
      exact ((CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
        (by norm_num : (1 : ℝ) + 1 ≤ 2) φ' θ).const_mul Eₓ).deriv
    have hd_four (n : ℤ) :
        HasDerivAt (fun φ₀ : ℝ ↦ fourier (T := 2 * π) n (φ₀ : AddCircle (2 * π)))
          (Complex.I * (n : ℂ) * fourier (T := 2 * π) n (θ : AddCircle (2 * π))) θ := by
      refine (hasDerivAt_fourier (2 * π) n θ).congr_deriv ?_
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    let C₁ : ℂ := Eₓ * ((2 * R * intervalBesselFactor1D R k /
      normalisationFactor1D norm R (fun _ _ ↦ uniformDensity) x 0 : ℝ) : ℂ)
    have halign_der : HasDerivAt
        (fun φ₀ : ℝ ↦ linearisedAlignment1D_C norm R η x (φ₀ : AddCircle (2 * π)))
        (C₁ * π * (φ.coeff 1 * fourier (T := 2 * π) 1 (θ : AddCircle (2 * π)) +
          φ.coeff (-1) * fourier (T := 2 * π) (-1) (θ : AddCircle (2 * π)))) θ := by
      have hcongr : (fun φ₀ : ℝ ↦ linearisedAlignment1D_C norm R η x (φ₀ : AddCircle (2 * π))) =
          fun φ₀ : ℝ ↦ C₁ *
            (-Complex.I * π * φ.coeff 1 * fourier (T := 2 * π) 1 (φ₀ : AddCircle (2 * π)) +
              Complex.I * π * φ.coeff (-1) *
                fourier (T := 2 * π) (-1) (φ₀ : AddCircle (2 * π))) := by
        ext φ₀; rw [linearisedAlignment1D_C_planeWave norm hR k u x (φ₀ : AddCircle (2 * π))]
        simp only [u, CircleSobolev.fourierCoeff_toContinuousMap, C₁, Eₓ]
      rw [hcongr]
      have ht1 : HasDerivAt (fun φ₀ : ℝ ↦ -Complex.I * π * φ.coeff 1 *
            fourier (T := 2 * π) 1 (φ₀ : AddCircle (2 * π)))
          (π * φ.coeff 1 * fourier (T := 2 * π) 1 (θ : AddCircle (2 * π))) θ :=
        ((hd_four 1).const_mul _).congr_deriv (by
          have hI : -Complex.I * (Complex.I * ((1 : ℤ) : ℂ)) = 1 := by simp
          linear_combination (π * φ.coeff 1 * fourier (T := 2 * π) 1 (θ : AddCircle (2 * π))) * hI)
      have ht2 : HasDerivAt (fun φ₀ : ℝ ↦ Complex.I * π * φ.coeff (-1) *
            fourier (T := 2 * π) (-1) (φ₀ : AddCircle (2 * π)))
          (π * φ.coeff (-1) * fourier (T := 2 * π) (-1) (θ : AddCircle (2 * π))) θ :=
        ((hd_four (-1)).const_mul _).congr_deriv (by
          have hI : Complex.I * (Complex.I * ((-1 : ℤ) : ℂ)) = 1 := by simp
          linear_combination
            (π * φ.coeff (-1) * fourier (T := 2 * π) (-1) (θ : AddCircle (2 * π))) * hI)
      exact ((ht1.add ht2).const_mul C₁).congr_deriv (by ring)
    have hpref_eq : (γ * uniformDensity : ℂ) * (C₁ * π) =
        Eₓ * ((A * intervalBesselFactor1D R k : ℂ)) := by
      dsimp only [C₁, A]
      rw [normalisationFactor1D_uniform norm hR x 0, uniformDensity_def, linearisedPrefactor1D_def]
      cases norm <;> push_cast <;> field_simp [Real.pi_ne_zero, hR.ne']
    have halign_term : (γ * uniformDensity : ℂ) *
        deriv (fun φ₀ : ℝ ↦ linearisedAlignment1D_C norm R η x (φ₀ : AddCircle (2 * π))) θ =
        Eₓ * ((A * intervalBesselFactor1D R k : ℂ) *
          CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) align₁
            (θ : AddCircle (2 * π))) := by
      rw [halign_der.deriv]
      have halign_eval :
          CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) align₁
            (θ : AddCircle (2 * π)) =
          φ.coeff 1 * fourier (T := 2 * π) 1 (θ : AddCircle (2 * π)) +
            φ.coeff (-1) * fourier (T := 2 * π) (-1) (θ : AddCircle (2 * π)) := by
        simp only [align₁, map_add, CircleSobolev.toContinuousMap_single, ContinuousMap.add_apply,
          ContinuousMap.mul_apply, ContinuousMap.const_apply, smul_eq_mul]; ring
      rw [halign_eval]
      linear_combination
        (φ.coeff 1 * fourier (T := 2 * π) 1 (θ : AddCircle (2 * π)) +
          φ.coeff (-1) * fourier (T := 2 * π) (-1) (θ : AddCircle (2 * π))) * hpref_eq
    have hψ_eval : ψ (θ : AddCircle (2 * π)) =
        CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
          (transportOp1D 1 v₀ k φ₁) (θ : AddCircle (2 * π)) +
        (Γ : ℂ) * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) φ''
          (θ : AddCircle (2 * π)) -
        (F : ℂ) * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
          (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 3) φ)
          (θ : AddCircle (2 * π)) +
        (A * intervalBesselFactor1D R k : ℂ) *
          CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) align₁
            (θ : AddCircle (2 * π)) := by
      simp only [ψ, ψ₁, map_add, map_sub, map_smul, ContinuousMap.add_apply,
        ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [htr, hd2_at, halign_term, hd1_at, hψ_eval]; dsimp only [Eₓ]; ring

/-- Non-vacuity witness for `linearisedPDE1D_h0_planeWave` at the Section 3.4 parameters
`R = 1/5`, `v₀ = 1/10`, `Γ = 1`, `γ = 6`, `k = 2π`, `φ = CircleSobolev.single 1 1`. -/
theorem nonvacuity_linearisedPDE1D_h0 :
    let u : C(AddCircle (2 * π), ℂ) :=
      CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3)
        (CircleSobolev.single 1 1)
    let η : ℝ → AddCircle (2 * π) → ℂ :=
      fun x' θ' ↦ Complex.exp (Complex.I * ((2 * π * x' : ℝ) : ℂ)) * u θ'
    ∃ ψ : C(AddCircle (2 * π), ℂ),
      ψ ≠ 0 ∧
      CircleSobolev.ofContinuousMap (2 * π) ψ =
        homogRefOperator1D (1 / 10) 1 1 (linearisedPrefactor1D .unnormalised (1 / 5) 6)
          (1 / 5) (2 * π)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) (CircleSobolev.single 1 1)) ∧
      ∀ x θ : ℝ,
        -(posDrift1D (1 / 10) θ : ℂ) * deriv (fun y ↦ η y (θ : AddCircle (2 * π))) x +
          (1 : ℂ) * deriv (fun φ₀ : ℝ ↦
            deriv (fun ψ₀ : ℝ ↦ η x (ψ₀ : AddCircle (2 * π))) φ₀) θ +
          (6 * uniformDensity : ℂ) * deriv (fun φ₀ : ℝ ↦
            linearisedAlignment1D_C .unnormalised (1 / 5) η x (φ₀ : AddCircle (2 * π))) θ -
          (1 : ℂ) * deriv (fun φ₀ : ℝ ↦ η x (φ₀ : AddCircle (2 * π))) θ =
          Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) * ψ (θ : AddCircle (2 * π)) := by
  obtain ⟨ψ, hψ_eq, hψ_pde⟩ :=
    linearisedPDE1D_h0_planeWave .unnormalised (1 / 10) 1 6 1 (R := (1 / 5 : ℝ)) (by norm_num)
      (2 * π) (CircleSobolev.single 1 1)
  refine ⟨ψ, ?_, hψ_eq, hψ_pde⟩
  intro hzero
  have h0 : (CircleSobolev.ofContinuousMap (2 * π) ψ).coeff 2 = 0 := by
    rw [hzero, map_zero]; rfl
  rw [hψ_eq, coeff_homogRefOperator1D, CircleSobolev.coeff_inclusion,
    CircleSobolev.coeff_single] at h0
  simp only [show (2 : ℤ) - 1 = 1 by omega, show (2 : ℤ) + 1 = 3 by omega,
    Pi.single_eq_same] at h0
  have hp2 : (Pi.single (1 : ℤ) (1 : ℂ) : ℤ → ℂ) 2 = 0 := Pi.single_eq_of_ne (by decide) _
  have hp3 : (Pi.single (1 : ℤ) (1 : ℂ) : ℤ → ℂ) 3 = 0 := Pi.single_eq_of_ne (by decide) _
  rw [hp2, hp3] at h0
  have him := congrArg Complex.im h0
  simp only [Complex.mul_im, Complex.neg_im, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_im,
    mul_zero, add_zero, sub_zero] at him
  linarith [Real.pi_pos]

/-! ### Section 3.4d: 1D `k = 0` spectral dominance, `eq:growth-rate`, and benchmarks -/

private theorem tridiag_cascade_zero_1D {v₀ F Γ A R k : ℝ} (hv₀ : v₀ ≠ 0) (hk : k ≠ 0)
    {φ : CircleSobolev 2 ℂ} {μ : ℂ}
    (heig : homogRefOperator1D v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ)
    (htail : ∀ m : ℤ, 3 ≤ |m| → φ.coeff m = 0) : φ = 0 := by
  have hvk : -(Complex.I * ((v₀ * k : ℝ) : ℂ) / 2) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero hv₀ hk))) two_ne_zero)
  have hcoeff (m : ℤ) : (homogRefOperator1D v₀ F Γ A R k φ).coeff m = μ * φ.coeff m := by
    simpa [CircleSobolev.coeff_smul, CircleSobolev.coeff_inclusion] using
      congrArg (fun u : CircleSobolev 0 ℂ ↦ u.coeff m) heig
  have h2 : φ.coeff 2 = 0 := by
    have h3 := hcoeff 3; rw [coeff_homogRefOperator1D] at h3; norm_num at h3
    rw [htail 3 (by norm_num), htail 4 (by norm_num)] at h3
    have h3' : -(Complex.I * ((v₀ * k : ℝ) : ℂ) / 2) * φ.coeff 2 = 0 := by
      push_cast; linear_combination h3
    exact (mul_eq_zero.mp h3').resolve_left hvk
  have hm2 : φ.coeff (-2) = 0 := by
    have hm3 := hcoeff (-3); rw [coeff_homogRefOperator1D] at hm3; norm_num at hm3
    rw [htail (-3) (by norm_num), htail (-4) (by norm_num)] at hm3
    have hm3' : -(Complex.I * ((v₀ * k : ℝ) : ℂ) / 2) * φ.coeff (-2) = 0 := by
      push_cast; linear_combination hm3
    exact (mul_eq_zero.mp hm3').resolve_left hvk
  have h1 : φ.coeff 1 = 0 := by
    have h2' := hcoeff 2; rw [coeff_homogRefOperator1D] at h2'; norm_num at h2'
    rw [h2, htail 3 (by norm_num)] at h2'
    have h2'' : -(Complex.I * ((v₀ * k : ℝ) : ℂ) / 2) * φ.coeff 1 = 0 := by
      push_cast; linear_combination h2'
    exact (mul_eq_zero.mp h2'').resolve_left hvk
  have hm1 : φ.coeff (-1) = 0 := by
    have hm2' := hcoeff (-2); rw [coeff_homogRefOperator1D] at hm2'; norm_num at hm2'
    rw [hm2, htail (-3) (by norm_num)] at hm2'
    have hm2'' : -(Complex.I * ((v₀ * k : ℝ) : ℂ) / 2) * φ.coeff (-1) = 0 := by
      push_cast; linear_combination hm2'
    exact (mul_eq_zero.mp hm2'').resolve_left hvk
  have h0 : φ.coeff 0 = 0 := by
    have h1' := hcoeff 1; rw [coeff_homogRefOperator1D] at h1'; norm_num at h1'
    rw [h1, h2] at h1'
    have h1'' : -(Complex.I * ((v₀ * k : ℝ) : ℂ) / 2) * φ.coeff 0 = 0 := by
      push_cast; linear_combination h1'
    exact (mul_eq_zero.mp h1'').resolve_left hvk
  ext m
  rcases le_or_gt 3 |m| with hm | hm
  · exact htail m hm
  · rcases abs_lt.mp hm with ⟨_, _⟩
    have : m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem l2_norm_sq_split_1D (φ : CircleSobolev 2 ℂ) :
    ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ‖ ^ 2 =
      ‖φ.coeff 0‖ ^ 2 + (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) +
        ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, ‖φ.coeff m‖ ^ 2 := by
  let ψ : CircleSobolev 0 ℂ := CircleSobolev.inclusion (by norm_num) φ
  rw [(CircleSobolev.hasSum_norm_sq ψ).tsum_eq.symm]
  simp only [mul_zero, CircleSobolev.weight_zero_left, one_mul, CircleSobolev.coeff_inclusion, ψ]
  have hs := (summable_norm_sq_inclusion1D φ).sum_add_tsum_subtype_compl ({0, 1, -1} : Finset ℤ)
  have hfin : ∑ m ∈ ({0, 1, -1} : Finset ℤ), ‖φ.coeff m‖ ^ 2 =
      ‖φ.coeff 0‖ ^ 2 + (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) := by
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]
  rw [← hs, hfin, ← complZeroOneNegOneEquiv1D.tsum_eq]; rfl

private theorem summable_compl_term_1D (φ : CircleSobolev 2 ℂ) (M Γ : ℝ) :
    Summable fun m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1} ↦
      (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 :=
  (((summable_norm_sq_inclusion1D φ).subtype _).mul_left M |>.add
    (((summable_int_sq_mul_norm_sq1D φ).subtype _).mul_left Γ)).congr fun m ↦ by
    dsimp only [Function.comp_apply]; ring

private theorem quad_diff_identity_1D {v₀ F Γ A R k : ℝ}
    {φ : CircleSobolev 2 ℂ} {μ : ℂ}
    (heig : homogRefOperator1D v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ)
    (M : ℝ) :
    (M - μ.re) * ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ‖ ^ 2 =
      M * ‖φ.coeff 0‖ ^ 2 +
        (M - (A * intervalBesselFactor1D R k - Γ)) * (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) +
        ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 := by
  let ψ : CircleSobolev 0 ℂ := CircleSobolev.inclusion (by norm_num) φ
  have hinner_lhs : (inner ℂ ψ (homogRefOperator1D v₀ F Γ A R k φ)).re = μ.re * ‖ψ‖ ^ 2 := by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K]; simp [pow_two]
  have hquad := re_inner_homogRefOperator1D v₀ F Γ A R k φ
  rw [hinner_lhs] at hquad
  have h1 : Summable fun m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1} ↦ M * ‖φ.coeff m‖ ^ 2 :=
    ((summable_norm_sq_inclusion1D φ).subtype _).mul_left M
  have h2 : Summable fun m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1} ↦
      Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2 :=
    (((summable_int_sq_mul_norm_sq1D φ).mul_left Γ).subtype _).congr fun m ↦ by
      dsimp only [Function.comp_apply]; ring
  have htsum : M * (∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, ‖φ.coeff m‖ ^ 2) +
      ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2 =
      ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 := by
    rw [← tsum_mul_left, ← h1.tsum_add h2]; exact tsum_congr fun m ↦ by ring
  rw [sub_mul, hquad, l2_norm_sq_split_1D φ, mul_add, mul_add]
  linear_combination htsum

private theorem int_sq_ge_four_compl_1D (m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}) :
    (4 : ℝ) ≤ (m.1 : ℝ) ^ 2 := by
  have ⟨_, _, _⟩ := m.2
  have hm2 : (2 : ℤ) ≤ |m.1| := by by_contra! h; rcases abs_lt.mp h with ⟨_, _⟩; omega
  have : (2 : ℝ) ≤ |(m.1 : ℝ)| := by exact_mod_cast hm2
  nlinarith [sq_abs (m.1 : ℝ)]

private theorem tail_zero_of_tsum_compl_eq_zero {φ : CircleSobolev 2 ℂ} {M Γ : ℝ}
    (hΓ : 0 < Γ) (hM : -4 * Γ ≤ M)
    (hsum : ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1},
      (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 = 0) :
    ∀ m : ℤ, 3 ≤ |m| → φ.coeff m = 0 := fun m hm ↦ by
  have hm_mem : m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1 := ⟨by intro h; subst h; norm_num at hm,
    by intro h; subst h; norm_num at hm, by intro h; subst h; norm_num at hm⟩
  have hterm_nn (j : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}) :
      0 ≤ (M + Γ * (j : ℝ) ^ 2) * ‖φ.coeff j‖ ^ 2 := by
    have hsq4 := int_sq_ge_four_compl_1D j; exact mul_nonneg (by nlinarith) (sq_nonneg _)
  have hz : (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 = 0 :=
    le_antisymm (((summable_compl_term_1D φ M Γ).le_tsum ⟨m, hm_mem⟩ fun j _ ↦
      hterm_nn j).trans hsum.le) (hterm_nn ⟨m, hm_mem⟩)
  have hsq9 : (9 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm
    nlinarith [sq_abs (m : ℝ)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (by nlinarith)))

private theorem eigenvalue_re_le_max1D_of_mean_zero (F : ℝ) {Γ A R : ℝ} (hΓ : 0 < Γ)
    (k : ℝ) {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) (hmean : φ.coeff 0 = 0) {μ : ℂ}
    (heig : homogRefOperator1D 0 F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re ≤ max (A * intervalBesselFactor1D R k - Γ) (-4 * Γ) := by
  have hψ_pos : 0 < ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
      hφ (CircleSobolev.inclusion_injective (show (0 : ℝ) ≤ 2 by norm_num)
        (h.trans (map_zero _).symm)))
  let M : ℝ := max (A * intervalBesselFactor1D R k - Γ) (-4 * Γ)
  have hdiff := quad_diff_identity_1D heig M
  have h0_zero : M * ‖φ.coeff 0‖ ^ 2 = 0 := by simp [hmean]
  rw [h0_zero, zero_add] at hdiff
  have hM : -4 * Γ ≤ M := le_max_right _ _
  have htsum_nn : 0 ≤ ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1},
      (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 := tsum_nonneg fun m ↦ by
    have hsq4 := int_sq_ge_four_compl_1D m; exact mul_nonneg (by nlinarith) (sq_nonneg _)
  have h1_nn : 0 ≤ (M - (A * intervalBesselFactor1D R k - Γ)) *
      (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) (by positivity)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith) hψ_pos)

/-- Unrestricted 1D spectral bound for `v₀ ≠ 0`, `k ≠ 0` on `φ ∈ H²` (without assuming
`φ.coeff 0 = 0`): `μ.re < max 0 (A S_R^{1D}(k) - Γ)`. -/
theorem eigenvalue_re_lt_max_zero1D_of_ne_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (F : ℝ)
    {Γ A R : ℝ} (hΓ : 0 < Γ) {k : ℝ} (hk : k ≠ 0)
    {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) {μ : ℂ}
    (heig : homogRefOperator1D v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re < max 0 (A * intervalBesselFactor1D R k - Γ) := by
  have hψ_pos : 0 < ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
      hφ (CircleSobolev.inclusion_injective (show (0 : ℝ) ≤ 2 by norm_num)
        (h.trans (map_zero _).symm)))
  let M : ℝ := max 0 (A * intervalBesselFactor1D R k - Γ)
  have hdiff := quad_diff_identity_1D heig M
  have hM0 : 0 ≤ M := le_max_left _ _
  have hM : -4 * Γ ≤ M := by linarith
  have h0_nn : 0 ≤ M * ‖φ.coeff 0‖ ^ 2 := mul_nonneg hM0 (sq_nonneg _)
  have htsum_nn : 0 ≤ ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1},
      (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 := tsum_nonneg fun m ↦ by
    have hsq4 := int_sq_ge_four_compl_1D m; exact mul_nonneg (by nlinarith) (sq_nonneg _)
  have h1_nn : 0 ≤ (M - (A * intervalBesselFactor1D R k - Γ)) *
      (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr (le_max_right _ _)) (by positivity)
  have hle : μ.re ≤ M := sub_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith) hψ_pos)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [heq, sub_self, zero_mul] at hdiff
  exact hφ (tridiag_cascade_zero_1D hv₀ hk heig
    (tail_zero_of_tsum_compl_eq_zero hΓ hM (by linarith)))

/-- Unrestricted 1D `k = 0` dominance for `k ≠ 0`, `v₀ ≠ 0`, `Γ > 0`, `Γ ≤ A`, `R > 0`:
every nonzero eigenfunction (even without assuming `φ.coeff 0 = 0`) has `Re μ < A - Γ`. -/
theorem eigenvalue_re_lt_critical1D_of_ne_zero_unrestricted {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (F : ℝ)
    {Γ A R : ℝ} (hΓ : 0 < Γ) (hΓA : Γ ≤ A) (hR : 0 < R) {k : ℝ} (hk : k ≠ 0)
    {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) {μ : ℂ}
    (heig : homogRefOperator1D v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re < A - Γ := by
  have hlt := eigenvalue_re_lt_max_zero1D_of_ne_zero hv₀ F hΓ hk hφ heig
  have hS := intervalBesselFactor1D_lt_one hR hk
  exact hlt.trans_le (max_le (by linarith) (by nlinarith))

/-- Unrestricted strict dominance below `A S_R^{1D}(k) - Γ` whenever `0 ≤ A S_R^{1D}(k) - Γ`. -/
theorem eigenvalue_re_lt_intervalBessel1D_of_ne_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (F : ℝ)
    {Γ A R : ℝ} (hΓ : 0 < Γ) {k : ℝ} (hk : k ≠ 0)
    (hA_lower : 0 ≤ A * intervalBesselFactor1D R k - Γ)
    {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) {μ : ℂ}
    (heig : homogRefOperator1D v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re < A * intervalBesselFactor1D R k - Γ := by
  have hlt := eigenvalue_re_lt_max_zero1D_of_ne_zero hv₀ F hΓ hk hφ heig
  rwa [max_eq_right hA_lower] at hlt

/-- Subcritical stability of all `k ≠ 0` modes for `0 ≤ A ≤ Γ` and `v₀ ≠ 0` (even without
assuming `φ.coeff 0 = 0`). -/
theorem subcritical_stable1D_of_ne_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (F : ℝ)
    {Γ A R : ℝ} (hΓ : 0 < Γ) (hA0 : 0 ≤ A) (hAΓ : A ≤ Γ) (hR : 0 < R)
    {k : ℝ} (hk : k ≠ 0) {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) {μ : ℂ}
    (heig : homogRefOperator1D v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re < 0 := by
  let ψ : CircleSobolev 0 ℂ := CircleSobolev.inclusion (by norm_num) φ
  have hψ_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
    hφ (CircleSobolev.inclusion_injective (show (0 : ℝ) ≤ 2 by norm_num)
      (h.trans (map_zero _).symm)))
  have hinner_lhs : (inner ℂ ψ (homogRefOperator1D v₀ F Γ A R k φ)).re = μ.re * ‖ψ‖ ^ 2 := by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K]; simp [pow_two]
  have hquad := re_inner_homogRefOperator1D v₀ F Γ A R k φ
  rw [hinner_lhs] at hquad
  have hS := intervalBesselFactor1D_lt_one hR hk
  have hAS_neg : A * intervalBesselFactor1D R k - Γ < 0 := by
    rcases eq_or_lt_of_le hA0 with rfl | hA_pos
    · linarith
    · exact sub_neg.mpr ((mul_lt_of_lt_one_right hA_pos hS).trans_le hAΓ)
  have h1_np : (A * intervalBesselFactor1D R k - Γ) *
      (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hAS_neg.le (by positivity)
  have htsum_nn : 0 ≤ ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1},
      (0 + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 :=
    tsum_nonneg fun m ↦ mul_nonneg (by positivity) (sq_nonneg _)
  have htsum_eq : (∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1},
      Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2) =
      ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, (0 + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 :=
    tsum_congr fun m ↦ by ring
  refine lt_of_le_of_ne (nonpos_of_mul_nonpos_left (by linarith) hψ_pos) fun h0 ↦ ?_
  rw [h0, zero_mul, htsum_eq] at hquad
  exact hφ (tridiag_cascade_zero_1D hv₀ hk heig
    (tail_zero_of_tsum_compl_eq_zero hΓ (M := 0) (by linarith) (by linarith)))

/-- Zero-speed (`v₀ = 0`) 1D `k = 0` dominance: for `k ≠ 0`, `A > 0`, `Γ > 0`, `R > 0`, every
nonzero mean-zero eigenfunction has `Re μ < A - Γ`. -/
theorem eigenvalue_re_lt1D_of_zero_speed (F : ℝ) {Γ A R : ℝ} (hΓ : 0 < Γ) (hA : 0 < A)
    (hR : 0 < R) {k : ℝ} (hk : k ≠ 0) {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0)
    (hmean : φ.coeff 0 = 0) {μ : ℂ}
    (heig : homogRefOperator1D 0 F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re < A - Γ := by
  have hS := intervalBesselFactor1D_lt_one hR hk
  exact (eigenvalue_re_le_max1D_of_mean_zero F hΓ k hφ hmean heig).trans_lt
    (max_lt (by nlinarith) (by linarith))

/-- Unrestricted refutation of 1D `eq:growth-rate` for `v₀ > 0` and `k ≠ 0` whenever
`0 ≤ A S_R^{1D}(k) - Γ` (even without assuming `φ.coeff 0 = 0`). -/
theorem not_exists_eigenvalue_growthRate1D_pos_speed_unrestricted {v₀ : ℝ} (hv₀ : 0 < v₀) (F : ℝ)
    {Γ A R : ℝ} (hΓ : 0 < Γ) {k : ℝ} (hk : k ≠ 0)
    (hA_lower : 0 ≤ A * intervalBesselFactor1D R k - Γ) :
    ¬ ∃ (φ : CircleSobolev 2 ℂ) (μ : ℂ), φ ≠ 0 ∧
      homogRefOperator1D v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ ∧
      μ.re = A * intervalBesselFactor1D R k - Γ := by
  rintro ⟨φ, μ, hφ, heig, hre⟩
  have hlt := eigenvalue_re_lt_intervalBessel1D_of_ne_zero hv₀.ne' F hΓ hk hA_lower hφ heig
  linarith

/-- Concrete unrestricted 1D counterexample to `eq:growth-rate` at `v₀ = 0.1 > 0`, `F = 1`,
`Γ = 1`, `R = 0.2`, `γ = 8`, and periodic mode `k = 2π` (`n = 1 ≠ 0`). -/
theorem counterexample_eq_growth_rate1D :
    let A := linearisedPrefactor1D .unnormalised (1 / 5) 8
    ¬ ∃ (φ : CircleSobolev 2 ℂ) (μ : ℂ), φ ≠ 0 ∧
      homogRefOperator1D (1 / 10) 1 1 A (1 / 5) (2 * π) φ =
        μ • CircleSobolev.inclusion (by norm_num) φ ∧
      μ.re = A * intervalBesselFactor1D (1 / 5) (2 * π) - 1 := by
  have hA : linearisedPrefactor1D .unnormalised (1 / 5) 8 = 8 / 5 := by
    rw [linearisedPrefactor1D_def]; norm_num
  have hsin_lt : √3 / 2 < Real.sin (2 * π * (1 / 5)) := by
    rw [← Real.sin_pi_div_three]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsqrt3 : (63 / 40 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hpi_d2 := Real.pi_lt_d2
  have hS_pos : 0 < (2 * π * (1 / 5) : ℝ) := by positivity
  have hS_ge : (5 / 8 : ℝ) ≤ intervalBesselFactor1D (1 / 5) (2 * π) := by
    rw [intervalBesselFactor1D_of_ne_zero (1 / 5) Real.two_pi_pos.ne', le_div_iff₀ hS_pos]
    linarith
  have hbnd : 0 ≤ linearisedPrefactor1D .unnormalised (1 / 5) 8 *
      intervalBesselFactor1D (1 / 5) (2 * π) - 1 := by
    rw [hA]; linarith
  exact not_exists_eigenvalue_growthRate1D_pos_speed_unrestricted (by norm_num) 1 zero_lt_one
    Real.two_pi_pos.ne' hbnd

theorem exists_mode_of_eigenpair1D_zero_k (v₀ F Γ A R : ℝ)
    {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) {μ : ℂ}
    (heig : homogRefOperator1D v₀ F Γ A R 0 φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    ∃ m : ℤ, φ.coeff m ≠ 0 ∧
      μ = ((if m = 1 ∨ m = -1 then A - Γ else -(Γ * (m : ℝ) ^ 2) : ℝ) -
        Complex.I * (m : ℂ) * (F : ℂ)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, φ.coeff m ≠ 0 := by
    by_contra! h; exact hφ (CircleSobolev.ext (funext h))
  refine ⟨m, hm, ?_⟩
  have hcoeff := congrArg (fun u : CircleSobolev 0 ℂ ↦ u.coeff m) heig
  rw [coeff_homogRefOperator1D, CircleSobolev.coeff_smul, CircleSobolev.coeff_inclusion,
    Pi.smul_apply, smul_eq_mul, intervalBesselFactor1D_zero, Complex.ofReal_one, mul_one,
    mul_zero, Complex.ofReal_zero, mul_zero, zero_div, neg_zero, zero_mul, zero_add] at hcoeff
  refine (mul_right_cancel₀ hm ?_).symm
  rcases eq_or_ne m 1 with rfl | hm1
  · simp only [↓reduceIte, true_or, Int.cast_one, mul_one, Complex.ofReal_sub]
    rw [← hcoeff]; simp; ring
  · rcases eq_or_ne m (-1) with rfl | hmn1
    · simp only [hm1, ↓reduceIte, or_true, Int.cast_neg, Int.cast_one, Complex.ofReal_sub]
      rw [← hcoeff]; simp; ring
    · simp only [hm1, hmn1, ↓reduceIte, or_self, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_intCast]
      rw [← hcoeff]; simp [hm1, hmn1]; ring

private theorem eigenvalue_re_le_critical1D_of_zero_k (v₀ F : ℝ) {Γ A R : ℝ} (hΓ : 0 < Γ)
    (hA : 0 ≤ A) {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) (hmean : φ.coeff 0 = 0) {μ : ℂ}
    (heig : homogRefOperator1D v₀ F Γ A R 0 φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re ≤ A - Γ := by
  obtain ⟨m, hm, rfl⟩ := exists_mode_of_eigenpair1D_zero_k v₀ F Γ A R hφ heig
  have hm0 : m ≠ 0 := by rintro rfl; exact hm hmean
  rw [← Complex.ofReal_intCast m]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
  split_ifs with hm1
  · exact le_rfl
  · have hm_abs : (2 : ℤ) ≤ |m| := by by_contra! h; rcases abs_lt.mp h with ⟨_, _⟩; omega
    have hm_sq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm_abs
      nlinarith [sq_abs (m : ℝ)]
    nlinarith

/-- At `k = 0`, `(CircleSobolev.single 1 1, (A - Γ) - i F)` is a nonzero mean-zero eigenpair of
`homogRefOperator1D` attaining `Re μ = A - Γ`. -/
theorem exists_eigenpair1D_critical_zero_k (v₀ F Γ A R : ℝ) :
    ∃ (φ : CircleSobolev 2 ℂ) (μ : ℂ), φ ≠ 0 ∧ φ.coeff 0 = 0 ∧
      homogRefOperator1D v₀ F Γ A R 0 φ = μ • CircleSobolev.inclusion (by norm_num) φ ∧
      μ.re = A - Γ := by
  refine ⟨CircleSobolev.single 1 1, ((A - Γ : ℝ) : ℂ) - Complex.I * (F : ℂ), ?_, ?_, ?_, ?_⟩
  · intro h; have h1 := congrArg (fun u : CircleSobolev 2 ℂ ↦ u.coeff 1) h; simp at h1
  · simp
  · rw [homogRefOperator1D_zero_k_single, CircleSobolev.inclusion_single]; simp
  · simp

private theorem linearisedPrefactor1D_nonneg (norm : AlignmentNormalisation) (R : ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (hR : 0 ≤ R) : 0 ≤ linearisedPrefactor1D norm R γ := by
  rw [linearisedPrefactor1D_def]; cases norm <;> positivity

private theorem linearisedPrefactor1D_lt_iff (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R)
    (γ Γ : ℝ) : linearisedPrefactor1D norm R γ < Γ ↔ γ < criticalCoupling1D norm R Γ := by
  rw [linearisedPrefactor1D_def, criticalCoupling1D_def]
  cases norm
  · constructor <;> intro h <;> linarith
  · exact (lt_div_iff₀ hR).symm
  · exact (lt_div_iff₀ hR).symm
  · exact (lt_div_iff₀ Real.pi_pos).symm

private theorem eigenvalue_re_le_critical1D_all (v₀ F : ℝ) {Γ A R : ℝ} (hΓ : 0 < Γ) (hA : 0 ≤ A)
    (hR : 0 < R) (k : ℝ) (hvk : v₀ = 0 ∨ k = 0) {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0)
    (hmean : φ.coeff 0 = 0) {μ : ℂ}
    (heig : homogRefOperator1D v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re ≤ A - Γ := by
  rcases hvk with rfl | rfl
  · by_cases hk : k = 0
    · subst hk; exact eigenvalue_re_le_critical1D_of_zero_k 0 F hΓ hA hφ hmean heig
    · have hle := eigenvalue_re_le_max1D_of_mean_zero F hΓ k hφ hmean heig
      have hS := (intervalBesselFactor1D_lt_one hR hk).le
      exact hle.trans (max_le (by nlinarith) (by linarith))
  · exact eigenvalue_re_le_critical1D_of_zero_k v₀ F hΓ hA hφ hmean heig

/-- Complete 1D instability threshold across all wavenumbers `k : ℝ` and speeds `v₀ : ℝ`:
an unstable `H²` eigenpair exists iff `γ > criticalCoupling1D norm R Γ`. -/
theorem exists_unstable_eigenpair_homogRefOperator1D_iff (norm : AlignmentNormalisation)
    (v₀ F : ℝ) {Γ R : ℝ} (hΓ : 0 < Γ) (hR : 0 < R) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∃ (k : ℝ) (φ : CircleSobolev 2 ℂ) (μ : ℂ),
      φ ≠ 0 ∧
      homogRefOperator1D v₀ F Γ (linearisedPrefactor1D norm R γ) R k φ =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ ∧ 0 < μ.re) ↔
      criticalCoupling1D norm R Γ < γ := by
  have hA := linearisedPrefactor1D_nonneg norm R hγ hR.le
  refine ⟨fun ⟨k, φ, μ, hφ, heig, hμ⟩ ↦ (criticalCoupling1D_lt_iff norm hR γ Γ).mp ?_,
    fun hγc ↦ ?_⟩
  · by_contra! hAΓ
    by_cases hk : k = 0
    · subst hk
      obtain ⟨m, _, rfl⟩ := exists_mode_of_eigenpair1D_zero_k v₀ F Γ
        (linearisedPrefactor1D norm R γ) R hφ heig
      rw [← Complex.ofReal_intCast m] at hμ
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at hμ
      split_ifs at hμ
      · linarith
      · have hsq : 0 ≤ Γ * (m : ℝ) ^ 2 := mul_nonneg hΓ.le (sq_nonneg _)
        linarith
    · have hdiff := quad_diff_identity_1D heig 0
      have hψ_pos : 0 < ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
          hφ (CircleSobolev.inclusion_injective (show (0 : ℝ) ≤ 2 by norm_num)
            (h.trans (map_zero _).symm)))
      have hS := (intervalBesselFactor1D_lt_one hR hk).le
      have h1_nn : 0 ≤ (0 - (linearisedPrefactor1D norm R γ * intervalBesselFactor1D R k - Γ)) *
          (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) :=
        mul_nonneg (by nlinarith) (by positivity)
      have htsum_nn : 0 ≤ ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1},
          (0 + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 :=
        tsum_nonneg fun m ↦ mul_nonneg (by positivity) (sq_nonneg _)
      have hmul : 0 ≤ (0 - μ.re) *
          ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ‖ ^ 2 := by linarith
      have h0_le : 0 ≤ 0 - μ.re := nonneg_of_mul_nonneg_left hmul hψ_pos
      linarith
  · have hΓA := (criticalCoupling1D_lt_iff norm hR γ Γ).mpr hγc
    obtain ⟨φ, μ, hφ, _, heig, hμ⟩ :=
      exists_eigenpair1D_critical_zero_k v₀ F Γ (linearisedPrefactor1D norm R γ) R
    exact ⟨0, φ, μ, hφ, heig, by linarith⟩

/-- Complete 1D stability characterization across all wavenumbers `k : ℝ` and speeds `v₀ : ℝ`:
every nonzero `H²` eigenpair (mean-zero when `v₀ = 0` or `k = 0`) has `Re μ < 0` iff
`γ < criticalCoupling1D norm R Γ`. -/
theorem all_eigenpairs_stable_homogRefOperator1D_iff (norm : AlignmentNormalisation)
    (v₀ F : ℝ) {Γ R : ℝ} (hΓ : 0 < Γ) (hR : 0 < R) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ (k : ℝ) (φ : CircleSobolev 2 ℂ) (μ : ℂ),
      φ ≠ 0 → (v₀ = 0 ∨ k = 0 → φ.coeff 0 = 0) →
      homogRefOperator1D v₀ F Γ (linearisedPrefactor1D norm R γ) R k φ =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ → μ.re < 0) ↔
      γ < criticalCoupling1D norm R Γ := by
  have hA := linearisedPrefactor1D_nonneg norm R hγ hR.le
  refine ⟨fun hall ↦ (linearisedPrefactor1D_lt_iff norm hR γ Γ).mp ?_,
    fun hγc k φ μ hφ hmean heig ↦ ?_⟩
  · obtain ⟨φ, μ, hφ, hmean, heig, hμ⟩ :=
      exists_eigenpair1D_critical_zero_k v₀ F Γ (linearisedPrefactor1D norm R γ) R
    have hlt := hall 0 φ μ hφ (fun _ ↦ hmean) heig; linarith
  · have hAΓ := (linearisedPrefactor1D_lt_iff norm hR γ Γ).mpr hγc
    by_cases hvk : v₀ = 0 ∨ k = 0
    · have hle := eigenvalue_re_le_critical1D_all v₀ F hΓ hA hR k hvk hφ (hmean hvk) heig
      linarith
    · rw [not_or] at hvk
      exact subcritical_stable1D_of_ne_zero hvk.1 F hΓ hA hAΓ.le hR hvk.2 hφ heig

/-- Periodic `[0, 1]`-domain instability threshold across Fourier modes `k = 2π n` (`n : ℤ`). -/
theorem exists_unstable_eigenpair_homogRefOperator1D_periodic_iff (norm : AlignmentNormalisation)
    (v₀ F : ℝ) {Γ R : ℝ} (hΓ : 0 < Γ) (hR : 0 < R) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∃ (n : ℤ) (φ : CircleSobolev 2 ℂ) (μ : ℂ),
      φ ≠ 0 ∧
      homogRefOperator1D v₀ F Γ (linearisedPrefactor1D norm R γ) R (2 * π * n) φ =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ ∧ 0 < μ.re) ↔
      criticalCoupling1D norm R Γ < γ := by
  refine ⟨fun ⟨n, φ, μ, hφ, heig, hμ⟩ ↦
      (exists_unstable_eigenpair_homogRefOperator1D_iff norm v₀ F hΓ hR hγ).mp
        ⟨2 * π * n, φ, μ, hφ, heig, hμ⟩,
    fun hγc ↦ ?_⟩
  have hΓA := (criticalCoupling1D_lt_iff norm hR γ Γ).mpr hγc
  obtain ⟨φ, μ, hφ, _, heig, hμ⟩ :=
    exists_eigenpair1D_critical_zero_k v₀ F Γ (linearisedPrefactor1D norm R γ) R
  exact ⟨0, φ, μ, hφ, by simpa using heig, by linarith⟩

/-- Periodic `[0, 1]`-domain stability characterization over Fourier modes `k = 2π n` (`n : ℤ`).
-/
theorem all_eigenpairs_stable_homogRefOperator1D_periodic_iff (norm : AlignmentNormalisation)
    (v₀ F : ℝ) {Γ R : ℝ} (hΓ : 0 < Γ) (hR : 0 < R) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ (n : ℤ) (φ : CircleSobolev 2 ℂ) (μ : ℂ),
      φ ≠ 0 → (v₀ = 0 ∨ n = 0 → φ.coeff 0 = 0) →
      homogRefOperator1D v₀ F Γ (linearisedPrefactor1D norm R γ) R (2 * π * n) φ =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ → μ.re < 0) ↔
      γ < criticalCoupling1D norm R Γ := by
  refine ⟨fun hall ↦ (linearisedPrefactor1D_lt_iff norm hR γ Γ).mp ?_,
    fun hγc n φ μ hφ hmean heig ↦ ?_⟩
  · obtain ⟨φ, μ, hφ, hmean, heig, hμ⟩ :=
      exists_eigenpair1D_critical_zero_k v₀ F Γ (linearisedPrefactor1D norm R γ) R
    have hlt := hall 0 φ μ hφ (fun _ ↦ hmean) (by simpa using heig); linarith
  · refine (all_eigenpairs_stable_homogRefOperator1D_iff norm v₀ F hΓ hR hγ).mpr hγc (2 * π * n)
      φ μ hφ ?_ heig
    rintro (hv₀ | hk)
    · exact hmean (Or.inl hv₀)
    · have hn : n = 0 := by
        have hnr : (n : ℝ) = 0 := (mul_eq_zero.mp hk).resolve_left Real.two_pi_pos.ne'
        exact Int.cast_eq_zero.mp hnr
      exact hmean (Or.inr hn)

/-- Unit-mass initial perturbation `(cos θ sin(2π x) + 2) / (4π)` used in Section 3.4
(`subsec:numerics-h0`, line 485). -/
def initialPerturbation1D (x : ℝ) (θ : AddCircle (2 * π)) : ℝ :=
  (circleCos 1 θ * Real.sin (2 * π * x) + 2) / (4 * π)

theorem initialPerturbation1D_def (x : ℝ) (θ : AddCircle (2 * π)) :
    initialPerturbation1D x θ = (circleCos 1 θ * Real.sin (2 * π * x) + 2) / (4 * π) := by rfl

theorem initialPerturbation1D_pos (x : ℝ) (θ : AddCircle (2 * π)) :
    0 < initialPerturbation1D x θ := by
  rw [initialPerturbation1D_def]
  have ⟨hcos_lo, hcos_hi⟩ := abs_le.mp (abs_circleCos_le_one 1 θ)
  have hsin_lo := Real.neg_one_le_sin (2 * π * x)
  have hsin_hi := Real.sin_le_one (2 * π * x)
  have hbd : -1 ≤ circleCos 1 θ * Real.sin (2 * π * x) := by nlinarith
  exact div_pos (by linarith) (by positivity)

theorem integral_initialPerturbation1D :
    ∫ x in (0 : ℝ)..1, ∫ θ : AddCircle (2 * π), initialPerturbation1D x θ = 1 := by
  have hinner (x : ℝ) : ∫ θ : AddCircle (2 * π), initialPerturbation1D x θ = 1 := by
    have hfun : (fun θ : AddCircle (2 * π) ↦ initialPerturbation1D x θ) =
        fun θ ↦ (Real.sin (2 * π * x) / (4 * π)) * circleCos 1 θ + (2 / (4 * π) : ℝ) :=
      funext fun θ ↦ by rw [initialPerturbation1D_def]; ring
    have hint1 : Integrable (fun θ : AddCircle (2 * π) ↦
        (Real.sin (2 * π * x) / (4 * π)) * circleCos 1 θ) :=
      ((circleCos 1).continuous.const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hfun, integral_add hint1 (integrable_const _), integral_const_mul,
      integral_circleCos_int (by decide), mul_zero, zero_add]
    rw [← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [Real.pi_ne_zero]; norm_num
  simp_rw [hinner]; norm_num

/-- Exact Section 3.4 benchmark critical thresholds (`Γ = 1`) and subcritical/supercritical
parameter ordering for Figures 2–5 (`fig:unnormalised_pair`–`fig:x-norm`). -/
theorem benchmark1D_critical_values :
    criticalCoupling1D .full (1 / 5) 1 = 2 ∧
    criticalCoupling1D .unnormalised (1 / 5) 1 = 5 ∧
    criticalCoupling1D .partialTheta (3 / 10) 1 = 10 / 3 ∧
    criticalCoupling1D .partialX (1 / 5) 1 = 1 / π ∧
    (1 < criticalCoupling1D .full (1 / 5) 1 ∧
      criticalCoupling1D .full (1 / 5) 1 < 5 / 2) ∧
    (9 / 2 < criticalCoupling1D .unnormalised (1 / 5) 1 ∧
      criticalCoupling1D .unnormalised (1 / 5) 1 < 6) ∧
    (1 < criticalCoupling1D .partialTheta (3 / 10) 1 ∧
      criticalCoupling1D .partialTheta (3 / 10) 1 < 6) ∧
    (1 / 5 < criticalCoupling1D .partialX (1 / 5) 1 ∧
      criticalCoupling1D .partialX (1 / 5) 1 < 19 / 50) := by
  simp only [criticalCoupling1D_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨?_, ?_⟩⟩
  · rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
  · rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith [Real.pi_gt_three]

end Papers.arxiv_2603_18185
