module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.BallObservables

import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Giry Measurability of Unit-Ball Observables

Measurability of `ballParticleCount x` and `ballKineticEnergy x : PhaseConfig → ℝ≥0∞` via the
Giry monad (`Measure.measurable_lintegral`), separated from `BallObservables.lean` for minimal
compilation memory.

## Main declarations

* `Papers.«arxiv-2608.10612».measurable_ballParticleCount`: Giry measurability of
  `ballParticleCount x`.
* `Papers.«arxiv-2608.10612».measurable_ballKineticEnergy`: Giry measurability of
  `ballKineticEnergy x`.
-/

public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2608_10612

/-- Measurability of `ballParticleCount x : PhaseConfig → ℝ≥0∞`. -/
@[fun_prop]
theorem measurable_ballParticleCount (x : Space3) : Measurable (ballParticleCount x) := by
  let h : Space3 × Space3 → ℝ≥0∞ :=
    fun p ↦ (Metric.ball x 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1
  have hh : Measurable h := (measurable_const.indicator measurableSet_ball).comp measurable_fst
  have heq : ballParticleCount x =
      (fun μ : Measure (Space3 × Space3) ↦ ∫⁻ p, h p ∂μ) ∘ PointConfig.toMeasure :=
    funext fun ω ↦ by rw [ballParticleCount_def, Function.comp_apply, ω.lintegral_toMeasure hh]
  rw [heq]
  exact (Measure.measurable_lintegral hh).comp PointConfig.measurable_toMeasure

/-- Measurability of `ballKineticEnergy x : PhaseConfig → ℝ≥0∞`. -/
@[fun_prop]
theorem measurable_ballKineticEnergy (x : Space3) : Measurable (ballKineticEnergy x) := by
  let h : Space3 × Space3 → ℝ≥0∞ :=
    fun p ↦ (Metric.ball x 1).indicator (fun _ ↦ ENNReal.ofReal (‖p.2‖ ^ 2)) p.1
  have hh : Measurable h := by
    have hind : h = (Metric.ball x 1 ×ˢ univ).indicator
        (fun p : Space3 × Space3 ↦ ENNReal.ofReal (‖p.2‖ ^ 2)) := by
      ext p; by_cases hp : p.1 ∈ Metric.ball x 1 <;> simp [h, hp]
    rw [hind]
    exact (ENNReal.measurable_ofReal.comp
      ((continuous_norm.pow 2).measurable.comp measurable_snd)).indicator
      (measurableSet_ball.prod MeasurableSet.univ)
  have heq : ballKineticEnergy x =
      (fun μ : Measure (Space3 × Space3) ↦ (1 / 2 : ℝ≥0∞) * ∫⁻ p, h p ∂μ) ∘
        PointConfig.toMeasure :=
    funext fun ω ↦ by rw [ballKineticEnergy_def, Function.comp_apply, ω.lintegral_toMeasure hh]
  rw [heq]
  exact ((Measure.measurable_lintegral hh).const_mul (1 / 2 : ℝ≥0∞)).comp
    PointConfig.measurable_toMeasure

end Papers.arxiv_2608_10612
