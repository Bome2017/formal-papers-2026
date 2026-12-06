module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liang Hong, "The true detection probability versus the subjective detection probability of a
uniformly optimal search plan", arXiv:2601.00350 (v1), https://arxiv.org/abs/2601.00350.
Original paper copyright (c) 2026 Liang Hong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.Optimization.OptimalSearch.Asymptotics
public import PaperLib.Optimization.OptimalSearch.DiscreteExistence
public import PaperLib.Optimization.OptimalSearch.Existence
public import PaperLib.Optimization.OptimalSearch.WaterFilling
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Core Carriers, Existence and Water-Filling Specializations, Two-Cell and Planar Search Machinery

Foundational definitions and reusable analytical machinery for comparing the true (objective)
detection probability and mean detection time of a search plan against its subjective Bayesian
counterparts:

1. **True detection probability and mean detection times**: `trueDetectionProb`,
   `subjectiveMeanTime`, `trueMeanTime`, equality congruence, strict mean-time inequality from
   pointwise strict detection dominance on `(0, ∞)`, and Bochner integral representations.
2. **Discrete and continuous existence and water-filling optimality**: specializations of
   Arkin–Stone existence and Stone's water-filling plan `waterFillingPlan` to discrete cells `ℕ`
   under `Measure.count` and continuous regions in `EuclideanSpace ℝ (Fin n)` under `volume`.
3. **Two-cell discrete exponential search**: `twoCellFinset`, `twoCellSet`, `twoCellDensity`,
   `expSensor`, and complete piecewise closed-form formulas for two-cell exponential water-filling
   plans across both `1 / 2 ≤ p` and `p ≤ 1 / 2` regimes.
4. **Planar radial integration and bivariate Gaussian water-filling**: Euclidean plane `Plane`,
   coordinate norm-squared expansion, planar disk volumes, polar-coordinate radial-squared
   integration `integral_radial_sq_fin_two`, bivariate Gaussian density `planarGaussian`,
   truncated quadratic-cap allocations, and explicit water-filling plan and detection probabilities
   under a bivariate Gaussian prior.

## Main declarations

- `Papers.arxiv_2601_00350.trueDetectionProb`,
  `Papers.arxiv_2601_00350.subjectiveMeanTime`,
  `Papers.arxiv_2601_00350.trueMeanTime`,
  `Papers.arxiv_2601_00350.subjectiveMeanTime_eq_trueMeanTime_of_eq`,
  `Papers.arxiv_2601_00350.subjectiveMeanTime_le_trueMeanTime`,
  `Papers.arxiv_2601_00350.subjectiveMeanTime_lt_trueMeanTime`,
  `Papers.arxiv_2601_00350.subjectiveMeanTime_lt_trueMeanTime_iff`,
  `Papers.arxiv_2601_00350.trueMeanTime_le_trueMeanTime`,
  `Papers.arxiv_2601_00350.trueMeanTime_lt_trueMeanTime`,
  `Papers.arxiv_2601_00350.aemeasurable_restrict_Ici_of_isEffortSchedule`,
  `Papers.arxiv_2601_00350.toReal_subjectiveMeanTime_eq_integral`,
  `Papers.arxiv_2601_00350.toReal_trueMeanTime_eq_integral`.
- `Papers.arxiv_2601_00350.exists_uniformlyOptimalPlan_discrete`,
  `Papers.arxiv_2601_00350.exists_uniformlyOptimalPlan_continuous`,
  `Papers.arxiv_2601_00350.isUniformlyOptimalPlan_waterFillingPlan_discrete`,
  `Papers.arxiv_2601_00350.isUniformlyOptimalPlan_waterFillingPlan_continuous`,
  `Papers.arxiv_2601_00350.ae_eq_waterFillingPlan_of_isUniformlyOptimalPlan`,
  `Papers.arxiv_2601_00350.ae_forall_nat_eq_waterFillingPlan_of_isUniformlyOptimalPlan`,
  `Papers.arxiv_2601_00350.eq_waterFillingPlan_of_isUniformlyOptimalPlan_count`,
  `Papers.arxiv_2601_00350.isUniformlyOptimalPlan_zero_at_singleton_continuous`.
- `Papers.arxiv_2601_00350.twoCellFinset`,
  `Papers.arxiv_2601_00350.twoCellSet`,
  `Papers.arxiv_2601_00350.twoCellDensity`,
  `Papers.arxiv_2601_00350.expSensor`,
  `Papers.arxiv_2601_00350.waterFillingPlan_twoCell_of_half_le_of_le`,
  `Papers.arxiv_2601_00350.waterFillingPlan_twoCell_of_half_le_of_lt`,
  `Papers.arxiv_2601_00350.waterFillingPlan_twoCell_of_le_half_of_le`,
  `Papers.arxiv_2601_00350.waterFillingPlan_twoCell_of_le_half_of_lt`.
- `Papers.arxiv_2601_00350.Plane`,
  `Papers.arxiv_2601_00350.norm_sq_eq_coords`,
  `Papers.arxiv_2601_00350.volume_ball_fin_two`,
  `Papers.arxiv_2601_00350.volume_closedBall_fin_two`,
  `Papers.arxiv_2601_00350.integrable_radial_sq_fin_two`,
  `Papers.arxiv_2601_00350.integral_radial_sq_fin_two`,
  `Papers.arxiv_2601_00350.planarGaussian`,
  `Papers.arxiv_2601_00350.isTargetDensityOn_planarGaussian`,
  `Papers.arxiv_2601_00350.isAllocationOn_quadraticCap`,
  `Papers.arxiv_2601_00350.effortCost_quadraticCap`,
  `Papers.arxiv_2601_00350.waterFillingPlan_planarGaussian`,
  `Papers.arxiv_2601_00350.subjectiveDetectionProb_quadraticCap_planarGaussian`,
  `Papers.arxiv_2601_00350.trueDetectionProb_waterFillingPlan_planarGaussian`.

## Source correspondence

Source paper: Liang Hong, *The true detection probability versus the subjective detection
probability of a uniformly optimal search plan*, `arXiv:2601.00350v1`
(`TrueVsSubjective_optimalsearch_Arvix_v1.tex`):

- Section 2, Equations (2) and (3) (lines 189, 216): `trueDetectionProb`,
  `subjectiveMeanTime`, `trueMeanTime`, `subjectiveMeanTime_eq_trueMeanTime_of_eq`,
  `subjectiveMeanTime_le_trueMeanTime`, `subjectiveMeanTime_lt_trueMeanTime`,
  `subjectiveMeanTime_lt_trueMeanTime_iff`, `trueMeanTime_le_trueMeanTime`,
  `trueMeanTime_lt_trueMeanTime`, `aemeasurable_restrict_Ici_of_isEffortSchedule`.
- Section 2, Theorem 2.1 (lines 238–245):
  `exists_uniformlyOptimalPlan_discrete`, `exists_uniformlyOptimalPlan_continuous`.
- Section 2, Theorem 2.2 (lines 250–275):
  `isUniformlyOptimalPlan_waterFillingPlan_discrete`,
  `isUniformlyOptimalPlan_waterFillingPlan_continuous`.
- Discrete two-cell exponential setup: `twoCellFinset`, `twoCellSet`,
  `twoCellDensity`, `expSensor`, and `waterFillingPlan_twoCell_*`.
- Planar disk and bivariate Gaussian setup: `Plane`, `volume_ball_fin_two`,
  `integral_radial_sq_fin_two`, `planarGaussian`, `waterFillingPlan_planarGaussian`,
  `subjectiveDetectionProb_waterFillingPlan_planarGaussian`,
  `trueDetectionProb_waterFillingPlan_planarGaussian`.

## Formalization Notes

1. **Continuous measurability and dimension hypotheses (Section 2, Theorems 2.1(ii) and 2.2,
   lines 169, 243, 250–275)**: `exists_uniformlyOptimalPlan_continuous` makes explicit the ambient
   dimension positivity `0 < n` (stated in Section 2, line 169), possibility-region measurability
   `MeasurableSet s`, and `AEStronglyMeasurable (fun x ↦ d x y) (volume.restrict s)` for Lebesgue
   integration; `isUniformlyOptimalPlan_waterFillingPlan_continuous` likewise assumes product
   measurability `AEStronglyMeasurable (fun x ↦ d x y * π x) (volume.restrict s)`.
-/

public section

open Filter MeasureTheory Set Optimization.OptimalSearch
open scoped ENNReal Topology

namespace Papers.arxiv_2601_00350

/-! ### Section 2: True detection probability and mean detection times -/

section TrueDetectionAndMeanTime

/-- True (objective) probability of detection `d x₀ (f x₀)` under allocation `f` when the target
is located at `x₀`. -/
@[expose]
def trueDetectionProb {X : Type*} (d : X → ℝ → ℝ) (x₀ : X) (f : X → ℝ) : ℝ := d x₀ (f x₀)

/-- Definitional unfolding of `trueDetectionProb`. -/
theorem trueDetectionProb_def {X : Type*} (d : X → ℝ → ℝ) (x₀ : X) (f : X → ℝ) :
    trueDetectionProb d x₀ f = d x₀ (f x₀) := rfl

@[simp, grind =]
lemma trueDetectionProb_apply {X : Type*} (d : X → ℝ → ℝ) (x₀ : X) (f : X → ℝ) :
    trueDetectionProb d x₀ f = d x₀ (f x₀) := rfl

/-- Nonnegativity `0 ≤ trueDetectionProb d x₀ f` when `x₀ ∈ s` and `0 ≤ f x₀`. -/
theorem trueDetectionProb_nonneg {X : Type*} {s : Set X} {d : X → ℝ → ℝ} {x₀ : X} {f : X → ℝ}
    (hd : IsDetectionFunctionOn s d) (hx₀ : x₀ ∈ s) (hf : 0 ≤ f x₀) :
    0 ≤ trueDetectionProb d x₀ f := ((isDetectionFunctionOn_iff.mp hd).1 x₀ hx₀ (f x₀) hf).1

/-- Upper bound `trueDetectionProb d x₀ f ≤ 1` when `x₀ ∈ s` and `0 ≤ f x₀`. -/
theorem trueDetectionProb_le_one {X : Type*} {s : Set X} {d : X → ℝ → ℝ} {x₀ : X} {f : X → ℝ}
    (hd : IsDetectionFunctionOn s d) (hx₀ : x₀ ∈ s) (hf : 0 ≤ f x₀) :
    trueDetectionProb d x₀ f ≤ 1 := ((isDetectionFunctionOn_iff.mp hd).1 x₀ hx₀ (f x₀) hf).2

/-- Unit-interval membership `trueDetectionProb d x₀ f ∈ [0, 1]` when `x₀ ∈ s` and `0 ≤ f x₀`. -/
theorem trueDetectionProb_mem_Icc {X : Type*} {s : Set X} {d : X → ℝ → ℝ} {x₀ : X} {f : X → ℝ}
    (hd : IsDetectionFunctionOn s d) (hx₀ : x₀ ∈ s) (hf : 0 ≤ f x₀) :
    trueDetectionProb d x₀ f ∈ Icc (0 : ℝ) 1 :=
  ⟨trueDetectionProb_nonneg hd hx₀ hf, trueDetectionProb_le_one hd hx₀ hf⟩

/-- Vanishing of `trueDetectionProb` under zero allocation when `x₀ ∈ s`. -/
theorem trueDetectionProb_zero {X : Type*} {s : Set X} {d : X → ℝ → ℝ} {x₀ : X}
    (hd : IsDetectionFunctionOn s d) (hx₀ : x₀ ∈ s) : trueDetectionProb d x₀ 0 = 0 :=
  (isDetectionFunctionOn_iff.mp hd).2 x₀ hx₀

/-- Expected time to detection `∫⁻ t in [0, ∞), ENNReal.ofReal (1 - P[φ(·, t)])` under the
subjective detection probability. -/
@[expose]
noncomputable def subjectiveMeanTime {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X)
    (π : X → ℝ) (d : X → ℝ → ℝ) (φ : X → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (1 - subjectiveDetectionProb μ s π d (fun x ↦ φ x t))

/-- Definitional unfolding of `subjectiveMeanTime`. -/
theorem subjectiveMeanTime_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X)
    (π : X → ℝ) (d : X → ℝ → ℝ) (φ : X → ℝ → ℝ) :
    subjectiveMeanTime μ s π d φ =
      ∫⁻ t in Ici (0 : ℝ),
        ENNReal.ofReal (1 - subjectiveDetectionProb μ s π d (fun x ↦ φ x t)) := rfl

/-- Expected time to detection `∫⁻ t in [0, ∞), ENNReal.ofReal (1 - P#[φ(·, t)])` under the true
detection probability at true target location `x₀`. -/
@[expose]
noncomputable def trueMeanTime {X : Type*} (d : X → ℝ → ℝ) (x₀ : X) (φ : X → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (1 - trueDetectionProb d x₀ (fun x ↦ φ x t))

/-- Definitional unfolding of `trueMeanTime`. -/
theorem trueMeanTime_def {X : Type*} (d : X → ℝ → ℝ) (x₀ : X) (φ : X → ℝ → ℝ) :
    trueMeanTime d x₀ φ =
      ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (1 - trueDetectionProb d x₀ (fun x ↦ φ x t)) := rfl

/-- Equality of subjective and true mean detection times whenever subjective and true detection
probabilities agree at every `t ≥ 0`. -/
theorem subjectiveMeanTime_eq_trueMeanTime_of_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ} {x₀ : X} {φ : X → ℝ → ℝ}
    (heq : ∀ t ≥ 0,
      subjectiveDetectionProb μ s π d (fun x ↦ φ x t) = trueDetectionProb d x₀ (fun x ↦ φ x t)) :
    subjectiveMeanTime μ s π d φ = trueMeanTime d x₀ φ :=
  setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ by rw [heq t ht]

private lemma setLIntegral_ofReal_one_sub_le {P₁ P₂ : ℝ → ℝ} (hle : ∀ t > 0, P₂ t ≤ P₁ t) :
    ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (1 - P₁ t) ≤
      ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (1 - P₂ t) := by
  have h_ae_pos : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 < t := by
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 0} = 0 by simp)] with t ht0 ht_ge
    exact lt_of_le_of_ne ht_ge (Ne.symm ht0)
  exact lintegral_mono_ae
    (h_ae_pos.mono fun t ht ↦ ENNReal.ofReal_le_ofReal (by linarith [hle t ht]))

private lemma setLIntegral_ofReal_one_sub_lt {P₁ P₂ : ℝ → ℝ} (hle1 : ∀ t > 0, P₁ t ≤ 1)
    (hlt : ∀ t > 0, P₂ t < P₁ t) (hm₁ : AEMeasurable P₁ (volume.restrict (Ici (0 : ℝ))))
    (hm₂ : AEMeasurable P₂ (volume.restrict (Ici (0 : ℝ))))
    (hfin : ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (1 - P₂ t) ≠ ⊤) :
    ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (1 - P₁ t) <
      ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (1 - P₂ t) := by
  let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (1 - P₂ t)
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (1 - P₁ t)
  change ∫⁻ t in Ici (0 : ℝ), g t < ∫⁻ t in Ici (0 : ℝ), f t
  have hf_meas : AEMeasurable f (volume.restrict (Ici (0 : ℝ))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.sub hm₂)
  have hg_meas : AEMeasurable g (volume.restrict (Ici (0 : ℝ))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.sub hm₁)
  have h_ae_pos : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 < t := by
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 0} = 0 by simp)] with t ht0 ht_ge
    exact lt_of_le_of_ne ht_ge (Ne.symm ht0)
  have hle_ae : g ≤ᵐ[volume.restrict (Ici (0 : ℝ))] f :=
    h_ae_pos.mono fun t ht ↦ ENNReal.ofReal_le_ofReal (by linarith [hlt t ht])
  have hsub_eq := lintegral_sub' hg_meas (ne_top_of_le_ne_top hfin (lintegral_mono_ae hle_ae))
    hle_ae
  refine tsub_pos_iff_lt.mp (hsub_eq ▸ ?_)
  by_contra! hle0
  have hae0 := (lintegral_eq_zero_iff' (hf_meas.sub hg_meas)).mp (nonpos_iff_eq_zero.mp hle0)
  have hae_false : ∀ᵐ _ : ℝ ∂volume.restrict (Ici (0 : ℝ)), False := by
    filter_upwards [h_ae_pos, hae0] with t ht hfg0
    have hgt : g t < f t := (ENNReal.ofReal_lt_ofReal_iff
      (sub_pos.mpr ((hlt t ht).trans_le (hle1 t ht)))).mpr (by linarith [hlt t ht])
    exact (tsub_pos_iff_lt.mpr hgt).ne' hfg0
  have hvol0 : (volume.restrict (Ici (0 : ℝ))) univ = 0 := by simpa using ae_iff.mp hae_false
  rw [Measure.restrict_apply_univ, Real.volume_Ici] at hvol0
  exact ENNReal.top_ne_zero hvol0

/-- Strict inequality `subjectiveMeanTime μ s π d φ < trueMeanTime d x₀ φ` when the subjective
detection probability strictly exceeds the true detection probability at all `t > 0`, bounded above
by `1`, with measurable integrands on `[0, ∞)` and finite `trueMeanTime`. -/
theorem subjectiveMeanTime_lt_trueMeanTime {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ} {x₀ : X} {φ : X → ℝ → ℝ}
    (hsubj_le : ∀ t > 0, subjectiveDetectionProb μ s π d (fun x ↦ φ x t) ≤ 1)
    (hlt : ∀ t > 0,
      trueDetectionProb d x₀ (fun x ↦ φ x t) < subjectiveDetectionProb μ s π d (fun x ↦ φ x t))
    (hmeas_subj : AEMeasurable (fun t ↦ subjectiveDetectionProb μ s π d (fun x ↦ φ x t))
      (volume.restrict (Ici (0 : ℝ))))
    (hmeas_true : AEMeasurable (fun t ↦ trueDetectionProb d x₀ (fun x ↦ φ x t))
      (volume.restrict (Ici (0 : ℝ))))
    (hfin : trueMeanTime d x₀ φ ≠ ⊤) :
    subjectiveMeanTime μ s π d φ < trueMeanTime d x₀ φ :=
  setLIntegral_ofReal_one_sub_lt hsubj_le hlt hmeas_subj hmeas_true hfin

/-- Unconditional monotonicity `subjectiveMeanTime μ s π d φ ≤ trueMeanTime d x₀ φ` whenever the
true detection probability does not exceed the subjective detection probability for all `t > 0`. -/
theorem subjectiveMeanTime_le_trueMeanTime {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ} {x₀ : X} {φ : X → ℝ → ℝ}
    (hle : ∀ t > 0,
      trueDetectionProb d x₀ (fun x ↦ φ x t) ≤ subjectiveDetectionProb μ s π d (fun x ↦ φ x t)) :
    subjectiveMeanTime μ s π d φ ≤ trueMeanTime d x₀ φ :=
  setLIntegral_ofReal_one_sub_le hle

/-- Sharp characterization `subjectiveMeanTime μ s π d φ < trueMeanTime d x₀ φ ↔
subjectiveMeanTime μ s π d φ ≠ ⊤` when the subjective detection probability strictly exceeds the
true detection probability at all `t > 0`, bounded above by `1`, with measurable integrands on
`[0, ∞)`. -/
theorem subjectiveMeanTime_lt_trueMeanTime_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ} {x₀ : X} {φ : X → ℝ → ℝ}
    (hsubj_le : ∀ t > 0, subjectiveDetectionProb μ s π d (fun x ↦ φ x t) ≤ 1)
    (hlt : ∀ t > 0,
      trueDetectionProb d x₀ (fun x ↦ φ x t) < subjectiveDetectionProb μ s π d (fun x ↦ φ x t))
    (hmeas_subj : AEMeasurable (fun t ↦ subjectiveDetectionProb μ s π d (fun x ↦ φ x t))
      (volume.restrict (Ici (0 : ℝ))))
    (hmeas_true : AEMeasurable (fun t ↦ trueDetectionProb d x₀ (fun x ↦ φ x t))
      (volume.restrict (Ici (0 : ℝ)))) :
    subjectiveMeanTime μ s π d φ < trueMeanTime d x₀ φ ↔
      subjectiveMeanTime μ s π d φ ≠ ⊤ := by
  refine ⟨ne_top_of_lt, fun hfin_subj ↦ ?_⟩
  rcases eq_or_ne (trueMeanTime d x₀ φ) ⊤ with htop | hfin_true
  · exact htop ▸ lt_top_iff_ne_top.mpr hfin_subj
  · exact subjectiveMeanTime_lt_trueMeanTime hsubj_le hlt hmeas_subj hmeas_true hfin_true

/-- Monotonicity `trueMeanTime d x₀ φ₁ ≤ trueMeanTime d x₀ φ₂` whenever `φ₁` achieves at least the
true detection probability of `φ₂` at `x₀` for all `t > 0`. -/
theorem trueMeanTime_le_trueMeanTime {X : Type*} {d : X → ℝ → ℝ} {x₀ : X} {φ₁ φ₂ : X → ℝ → ℝ}
    (hle : ∀ t > 0,
      trueDetectionProb d x₀ (fun x ↦ φ₂ x t) ≤ trueDetectionProb d x₀ (fun x ↦ φ₁ x t)) :
    trueMeanTime d x₀ φ₁ ≤ trueMeanTime d x₀ φ₂ :=
  setLIntegral_ofReal_one_sub_le hle

/-- Strict inequality `trueMeanTime d x₀ φ₁ < trueMeanTime d x₀ φ₂` when `φ₁` strictly dominates
`φ₂` in true detection probability at `x₀` for all `t > 0`, bounded above by `1`, with measurable
integrands on `[0, ∞)` and `trueMeanTime d x₀ φ₂ ≠ ⊤`. -/
theorem trueMeanTime_lt_trueMeanTime {X : Type*} {d : X → ℝ → ℝ} {x₀ : X} {φ₁ φ₂ : X → ℝ → ℝ}
    (hle_one : ∀ t > 0, trueDetectionProb d x₀ (fun x ↦ φ₁ x t) ≤ 1)
    (hlt : ∀ t > 0,
      trueDetectionProb d x₀ (fun x ↦ φ₂ x t) < trueDetectionProb d x₀ (fun x ↦ φ₁ x t))
    (hmeas₁ : AEMeasurable (fun t ↦ trueDetectionProb d x₀ (fun x ↦ φ₁ x t))
      (volume.restrict (Ici (0 : ℝ))))
    (hmeas₂ : AEMeasurable (fun t ↦ trueDetectionProb d x₀ (fun x ↦ φ₂ x t))
      (volume.restrict (Ici (0 : ℝ))))
    (hfin : trueMeanTime d x₀ φ₂ ≠ ⊤) :
    trueMeanTime d x₀ φ₁ < trueMeanTime d x₀ φ₂ :=
  setLIntegral_ofReal_one_sub_lt hle_one hlt hmeas₁ hmeas₂ hfin

/-- Every cumulative effort schedule is `volume.restrict (Ici 0)`-a.e. measurable by monotonicity
on `[0, ∞)`. -/
theorem aemeasurable_restrict_Ici_of_isEffortSchedule {E : ℝ → ℝ} (hE : IsEffortSchedule E) :
    AEMeasurable E (volume.restrict (Ici (0 : ℝ))) := by
  have hm : Monotone (fun t : ℝ ↦ E (max t 0)) := fun _ _ hle ↦
    (isEffortSchedule_iff.mp hE).2.1 (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hle)
  exact hm.measurable.aemeasurable.congr
    ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ by dsimp only; rw [max_eq_left ht])

/-- Conversion of `subjectiveMeanTime` to a real Bochner integral under `IntegrableOn` and
pointwise upper bound `subjectiveDetectionProb ≤ 1` on `[0, ∞)`. -/
theorem toReal_subjectiveMeanTime_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ} {φ : X → ℝ → ℝ}
    (hle : ∀ t ≥ 0, subjectiveDetectionProb μ s π d (fun x ↦ φ x t) ≤ 1)
    (hint : IntegrableOn (fun t ↦ 1 - subjectiveDetectionProb μ s π d (fun x ↦ φ x t))
      (Ici (0 : ℝ)) volume) :
    (subjectiveMeanTime μ s π d φ).toReal =
      ∫ t in Ici (0 : ℝ), (1 - subjectiveDetectionProb μ s π d (fun x ↦ φ x t)) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))]
      fun t ↦ 1 - subjectiveDetectionProb μ s π d (fun x ↦ φ x t) :=
    (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ sub_nonneg.mpr (hle t ht)
  rw [subjectiveMeanTime_def, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- Conversion of `trueMeanTime` to a real Bochner integral under `IntegrableOn` and pointwise
upper bound `trueDetectionProb ≤ 1` on `[0, ∞)`. -/
theorem toReal_trueMeanTime_eq_integral {X : Type*} {d : X → ℝ → ℝ} {x₀ : X} {φ : X → ℝ → ℝ}
    (hle : ∀ t ≥ 0, trueDetectionProb d x₀ (fun x ↦ φ x t) ≤ 1)
    (hint : IntegrableOn (fun t ↦ 1 - trueDetectionProb d x₀ (fun x ↦ φ x t))
      (Ici (0 : ℝ)) volume) :
    (trueMeanTime d x₀ φ).toReal =
      ∫ t in Ici (0 : ℝ), (1 - trueDetectionProb d x₀ (fun x ↦ φ x t)) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))]
      fun t ↦ 1 - trueDetectionProb d x₀ (fun x ↦ φ x t) :=
    (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ sub_nonneg.mpr (hle t ht)
  rw [trueMeanTime_def, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

end TrueDetectionAndMeanTime

/-! ### Discrete and continuous specializations of existence and water-filling optimality -/

section WaterFillingSpecializations

/-- Discrete existence of a uniformly optimal search plan on `ℕ` under counting measure: for any
discrete possibility set `s : Set ℕ`, target density `π`, detection function `d` that is
continuous, concave, and nondecreasing on `[0, ∞)` at each `x ∈ s`, and cumulative effort schedule
`E`, there exists a uniformly optimal plan in `InPlanClass Measure.count s E`. -/
theorem exists_uniformlyOptimalPlan_discrete {s : Set ℕ} {π : ℕ → ℝ} {d : ℕ → ℝ → ℝ} {E : ℝ → ℝ}
    (hπ : IsTargetDensityOn Measure.count s π) (hd : IsDetectionFunctionOn s d)
    (hd_cont : ∀ x ∈ s, ContinuousOn (d x) (Ici 0))
    (hd_conc : ∀ x ∈ s, ConcaveOn ℝ (Ici 0) (d x))
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0)) (hE : IsEffortSchedule E) :
    ∃ φStar, IsUniformlyOptimalPlan Measure.count s π d E φStar :=
  exists_uniformlyOptimalPlan_count_of_isEffortSchedule hπ hd hd_cont hd_conc hd_mono hE

/-- Continuous existence of a uniformly optimal search plan on `EuclideanSpace ℝ (Fin n)` (`0 < n`)
under Lebesgue `volume`: for any measurable possibility region `s`, target density `π`, detection
function `d` that is nondecreasing and right-continuous on `[0, ∞)` at each `x ∈ s` and a.e.
strongly measurable in `x` on `volume.restrict s`, and cumulative effort schedule `E`, there exists
a uniformly optimal plan in `InPlanClass volume s E`. -/
theorem exists_uniformlyOptimalPlan_continuous {n : ℕ} (hn : 0 < n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {E : ℝ → ℝ}
    (hπ : IsTargetDensityOn volume s π) (hd : IsDetectionFunctionOn s d)
    (hd_mono : ∀ x ∈ s, MonotoneOn (d x) (Ici 0))
    (hd_rcont : ∀ x ∈ s, ∀ y ≥ 0, ContinuousWithinAt (d x) (Ici y) y)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y) (volume.restrict s))
    (hE : IsEffortSchedule E) :
    ∃ φStar, IsUniformlyOptimalPlan volume s π d E φStar :=
  exists_uniformlyOptimalPlan_euclidean_of_isEffortSchedule hn hs hπ hd hd_mono hd_rcont hd_meas hE

/-- Discrete water-filling uniform optimality on `ℕ` under counting measure: for any discrete
possibility set `s : Set ℕ`, target density `π`, regular detection function `d`, and cumulative
effort schedule `E`, Stone's water-filling plan `waterFillingPlan Measure.count s π d E` is
uniformly optimal in `InPlanClass Measure.count s E`. -/
theorem isUniformlyOptimalPlan_waterFillingPlan_discrete {s : Set ℕ} {π : ℕ → ℝ}
    {d : ℕ → ℝ → ℝ} {E : ℝ → ℝ} (hπ : IsTargetDensityOn Measure.count s π)
    (hd : IsRegularDetectionOn s d) (hE : IsEffortSchedule E) :
    IsUniformlyOptimalPlan Measure.count s π d E (waterFillingPlan Measure.count s π d E) :=
  isUniformlyOptimalPlan_waterFillingPlan hπ hd (aestronglyMeasurable_detection_mul_count s π d)
    (isEffortSchedule_iff.mp hE).1 (isEffortSchedule_iff.mp hE).2.1

/-- Continuous water-filling uniform optimality on `EuclideanSpace ℝ (Fin n)` under Lebesgue
volume: for any possibility region `s`, target density `π`, regular detection function `d` with
product measurability on `volume.restrict s`, and cumulative effort schedule `E`, Stone's
water-filling plan `waterFillingPlan volume s π d E` is uniformly optimal in
`InPlanClass volume s E`. -/
theorem isUniformlyOptimalPlan_waterFillingPlan_continuous {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {E : ℝ → ℝ}
    (hπ : IsTargetDensityOn volume s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (volume.restrict s))
    (hE : IsEffortSchedule E) :
    IsUniformlyOptimalPlan volume s π d E (waterFillingPlan volume s π d E) :=
  isUniformlyOptimalPlan_waterFillingPlan hπ hd hd_meas
    (isEffortSchedule_iff.mp hE).1 (isEffortSchedule_iff.mp hE).2.1

/-- Any uniformly optimal search plan for a target density `π`, regular detection function `d`, and
effort schedule `E` agrees `μ.restrict s`-almost everywhere with Stone's canonical
`waterFillingPlan` at every horizon `t ≥ 0`. -/
theorem ae_eq_waterFillingPlan_of_isUniformlyOptimalPlan {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ} {E : ℝ → ℝ} {φStar : X → ℝ → ℝ}
    (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    (hE : IsEffortSchedule E) (hφStar : IsUniformlyOptimalPlan μ s π d E φStar) :
    ∀ t ≥ 0,
      (fun x ↦ φStar x t) =ᵐ[μ.restrict s] fun x ↦ waterFillingPlan μ s π d E x t := by
  have hwf_in : InPlanClass μ s E (waterFillingPlan μ s π d E) :=
    inPlanClass_waterFillingPlan hπ hd hd_meas hE.1 hE.2.1
  intro t ht
  have hf : IsAllocationOn μ s (fun x ↦ φStar x t) := hφStar.1.1.1 t ht
  have hcost : effortCost μ s (fun x ↦ φStar x t) = E t := hφStar.1.2 t ht
  have hle₁ : subjectiveDetectionProb μ s π d (fun x ↦ φStar x t) ≤
      subjectiveDetectionProb μ s π d (fun x ↦ waterFillingPlan μ s π d E x t) :=
    subjectiveDetectionProb_le_waterFillingPlan hπ hd hd_meas (hE.1 t ht) hf hcost.le
  have hle₂ : subjectiveDetectionProb μ s π d (fun x ↦ waterFillingPlan μ s π d E x t) ≤
      subjectiveDetectionProb μ s π d (fun x ↦ φStar x t) :=
    hφStar.2 _ hwf_in t ht
  exact (subjectiveDetectionProb_eq_waterFillingPlan_iff hπ hd hd_meas (hE.1 t ht) hf
    hcost.le).mp (le_antisymm hle₁ hle₂)

/-- Along the countable sequence of nonnegative integer times `k : ℕ`, any uniformly optimal
search plan agrees with Stone's `waterFillingPlan` simultaneously for `μ.restrict s`-almost every
`x`. -/
theorem ae_forall_nat_eq_waterFillingPlan_of_isUniformlyOptimalPlan {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ} {E : ℝ → ℝ} {φStar : X → ℝ → ℝ}
    (hπ : IsTargetDensityOn μ s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (μ.restrict s))
    (hE : IsEffortSchedule E) (hφStar : IsUniformlyOptimalPlan μ s π d E φStar) :
    ∀ᵐ x ∂(μ.restrict s), ∀ k : ℕ, φStar x (k : ℝ) = waterFillingPlan μ s π d E x (k : ℝ) :=
  ae_all_iff.mpr fun k ↦
    ae_eq_waterFillingPlan_of_isUniformlyOptimalPlan hπ hd hd_meas hE hφStar (k : ℝ) k.cast_nonneg

/-- Pointwise uniqueness in the discrete case: on a countable space with measurable singletons
under `Measure.count`, every uniformly optimal search plan agrees with Stone's `waterFillingPlan`
at every `x ∈ s` and every `t ≥ 0`. -/
theorem eq_waterFillingPlan_of_isUniformlyOptimalPlan_count {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] {s : Set X} {π : X → ℝ} {d : X → ℝ → ℝ}
    {E : ℝ → ℝ} {φStar : X → ℝ → ℝ} (hπ : IsTargetDensityOn Measure.count s π)
    (hd : IsRegularDetectionOn s d) (hE : IsEffortSchedule E)
    (hφStar : IsUniformlyOptimalPlan Measure.count s π d E φStar) :
    ∀ x ∈ s, ∀ t ≥ 0, φStar x t = waterFillingPlan Measure.count s π d E x t := by
  intro x hx t ht
  have hae := ae_eq_waterFillingPlan_of_isUniformlyOptimalPlan hπ hd
    (aestronglyMeasurable_detection_mul_count s π d) hE hφStar t ht
  by_contra hne
  have hsub : ({x} : Set X) ⊆ {y | φStar y t ≠ waterFillingPlan Measure.count s π d E y t} :=
    fun y hy ↦ (mem_singleton_iff.mp hy) ▸ hne
  have hzero : (Measure.count.restrict s) {x} = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  rw [Measure.restrict_apply (measurableSet_singleton x), singleton_inter_of_mem hx,
    Measure.count_singleton] at hzero
  exact one_ne_zero hzero

/-- Modifying Stone's continuous `waterFillingPlan` to `0` on a single point `x₀` in positive
dimension `0 < n` preserves `IsUniformlyOptimalPlan` under Lebesgue `volume`, since `{x₀}` is
Lebesgue-null and `0` is monotone in `t`. -/
theorem isUniformlyOptimalPlan_zero_at_singleton_continuous {n : ℕ} (hn : 0 < n)
    {s : Set (EuclideanSpace ℝ (Fin n))} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {d : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {E : ℝ → ℝ}
    (hπ : IsTargetDensityOn volume s π) (hd : IsRegularDetectionOn s d)
    (hd_meas : ∀ y ≥ 0, AEStronglyMeasurable (fun x ↦ d x y * π x) (volume.restrict s))
    (hE : IsEffortSchedule E) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsUniformlyOptimalPlan volume s π d E
      (fun x t ↦ if x = x₀ then 0 else waterFillingPlan volume s π d E x t) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ ?_⟩⟩
    have := congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, hn⟩) h
    simp at this
  have hwf := isUniformlyOptimalPlan_waterFillingPlan_continuous hπ hd hd_meas hE
  let φ' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ if x = x₀ then 0 else waterFillingPlan volume s π d E x t
  have hnull : (volume.restrict s) {x₀} = 0 :=
    le_antisymm ((Measure.restrict_apply_le s {x₀}).trans_eq (measure_singleton x₀)) bot_le
  have hae : ∀ t : ℝ, (fun x ↦ φ' x t) =ᵐ[volume.restrict s]
      fun x ↦ waterFillingPlan volume s π d E x t := by
    intro t
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hnull)
    by_contra hne
    exact hx (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
  refine ⟨⟨⟨fun t ht ↦ ?_, fun x hx ↦ ?_⟩, fun t ht ↦ ?_⟩, fun φ hφ t ht ↦ ?_⟩
  · have halloc := hwf.1.1.1 t ht
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · by_cases hxx : x = x₀ <;> simp [hxx, halloc.1 x hx]
    · by_cases hxx : x = x₀ <;> simp [hxx, halloc.2.1 x hx]
    · exact halloc.2.2.congr (hae t).symm
  · by_cases hxx : x = x₀
    · simp only [hxx, ↓reduceIte]
      exact monotoneOn_const
    · simpa [hxx] using hwf.1.1.2 x hx
  · rw [effortCost_def, integral_congr_ae (hae t), ← effortCost_def]
    exact hwf.1.2 t ht
  · have hprob : subjectiveDetectionProb volume s π d (fun x ↦ φ' x t) =
        subjectiveDetectionProb volume s π d (fun x ↦ waterFillingPlan volume s π d E x t) := by
      rw [subjectiveDetectionProb_def, subjectiveDetectionProb_def]
      exact integral_congr_ae ((hae t).mono fun x hx ↦ by dsimp at hx ⊢; rw [hx])
    rw [hprob]
    exact hwf.2 φ hφ t ht

end WaterFillingSpecializations

/-! ### Two-cell discrete search infrastructure and exponential water-filling closed forms -/

section TwoCellDiscrete

/-- Finite two-cell set `{1, 2} : Finset ℕ`. -/
@[expose]
def twoCellFinset : Finset ℕ := {1, 2}

/-- Definitional unfolding of `twoCellFinset`. -/
theorem twoCellFinset_def : twoCellFinset = ({1, 2} : Finset ℕ) := rfl

/-- Two-cell discrete possibility area `{1, 2} ⊆ ℕ`. -/
abbrev twoCellSet : Set ℕ := (twoCellFinset : Set ℕ)

@[simp, grind =]
lemma mem_twoCellFinset_iff {x : ℕ} : x ∈ twoCellFinset ↔ x = 1 ∨ x = 2 := by simp [twoCellFinset]

lemma mem_twoCellSet_iff {x : ℕ} : x ∈ twoCellSet ↔ x = 1 ∨ x = 2 := by
  simp [twoCellSet, twoCellFinset]

/-- Evaluation of `effortCost` on `twoCellSet` as `f 1 + f 2`. -/
theorem effortCost_twoCellSet (f : ℕ → ℝ) : effortCost Measure.count twoCellSet f = f 1 + f 2 := by
  rw [effortCost_count_finset, twoCellFinset_def, Finset.sum_pair (by decide)]

/-- Evaluation of `subjectiveDetectionProb` on `twoCellSet` as
`d 1 (f 1) * π 1 + d 2 (f 2) * π 2`. -/
theorem subjectiveDetectionProb_twoCellSet (π : ℕ → ℝ) (d : ℕ → ℝ → ℝ) (f : ℕ → ℝ) :
    subjectiveDetectionProb Measure.count twoCellSet π d f = d 1 (f 1) * π 1 + d 2 (f 2) * π 2 := by
  rw [subjectiveDetectionProb_count_finset, twoCellFinset_def, Finset.sum_pair (by decide)]

/-- Evaluation of `totalInvMarginal` on `twoCellSet` as the two-cell sum of inverse marginal
returns. -/
theorem totalInvMarginal_twoCellSet (π : ℕ → ℝ) (d : ℕ → ℝ → ℝ) (lam : ℝ≥0∞) :
    totalInvMarginal Measure.count twoCellSet π d lam =
      invMarginalReturn twoCellSet π d 1 lam + invMarginalReturn twoCellSet π d 2 lam := by
  rw [totalInvMarginal_count_finset]
  nth_rw 1 [twoCellFinset_def]
  exact Finset.sum_pair (by decide)

/-- Two-cell probability mass function on `{1, 2}` assigning `p` to cell `1`, `1 - p` to cell `2`,
and `0` elsewhere. -/
@[expose]
def twoCellDensity (p : ℝ) (x : ℕ) : ℝ := if x = 1 then p else if x = 2 then 1 - p else 0

/-- Definitional unfolding of `twoCellDensity`. -/
theorem twoCellDensity_def (p : ℝ) (x : ℕ) :
    twoCellDensity p x = if x = 1 then p else if x = 2 then 1 - p else 0 := rfl

@[simp, grind =] lemma twoCellDensity_one (p : ℝ) : twoCellDensity p 1 = p := rfl
@[simp, grind =] lemma twoCellDensity_two (p : ℝ) : twoCellDensity p 2 = 1 - p := rfl

@[simp, grind =]
lemma twoCellDensity_of_ne {p : ℝ} {x : ℕ} (hx1 : x ≠ 1) (hx2 : x ≠ 2) : twoCellDensity p x = 0 :=
  by simp [twoCellDensity, hx1, hx2]

/-- `twoCellDensity p` is a valid target density on `twoCellSet` under `Measure.count` whenever
`p ∈ [0, 1]`. -/
theorem isTargetDensityOn_twoCellDensity {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsTargetDensityOn Measure.count twoCellSet (twoCellDensity p) := by
  rw [isTargetDensityOn_count_finset_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · rcases mem_twoCellFinset_iff.mp hx with rfl | rfl
    · simpa using hp.1
    · simp [sub_nonneg.mpr hp.2]
  · rw [mem_twoCellFinset_iff, not_or] at hx
    exact twoCellDensity_of_ne hx.1 hx.2
  · rw [twoCellFinset_def, Finset.sum_pair (by decide)]; simp

/-- Spatially homogeneous Koopman exponential sensor `(x, y) ↦ 1 - exp (-c * y)` with rate `c`. -/
@[expose]
noncomputable def expSensor {X : Type*} (c : ℝ) (_ : X) (y : ℝ) : ℝ := 1 - Real.exp (-c * y)

/-- Definitional unfolding of `expSensor`. -/
theorem expSensor_def {X : Type*} (c : ℝ) (x : X) (y : ℝ) :
    expSensor c x y = 1 - Real.exp (-c * y) := rfl

@[simp, grind =]
lemma expSensor_apply {X : Type*} (c : ℝ) (x : X) (y : ℝ) :
    expSensor c x y = 1 - Real.exp (-c * y) := rfl

/-- `expSensor c` is a Koopman–de Guenin regular detection function on any set `s` for `c > 0`. -/
theorem isRegularDetectionOn_expSensor {X : Type*} (s : Set X) {c : ℝ} (hc : 0 < c) :
    IsRegularDetectionOn s (expSensor c) := isRegularDetectionOn_one_sub_exp s hc

/-- `expSensor c` is spatially homogeneous on any set `s` with profile `y ↦ 1 - exp (-c * y)`. -/
theorem isHomogeneousDetectionOn_expSensor {X : Type*} (s : Set X) (c : ℝ) :
    IsHomogeneousDetectionOn s (expSensor c) (fun y ↦ 1 - Real.exp (-c * y)) :=
  isHomogeneousDetectionOn_iff.mpr fun _ _ _ _ ↦ rfl

/-- Marginal return of `expSensor c` on `s` at `x ∈ s` and `y ≥ 0`. -/
theorem marginalReturn_expSensor_of_mem {X : Type*} {s : Set X} (π : X → ℝ) (c : ℝ) {x : X}
    (hx : x ∈ s) {y : ℝ} (hy : 0 ≤ y) :
    marginalReturn s π (expSensor c) x y = π x * (c * Real.exp (-c * y)) := by
  have h := marginalReturn_one_sub_exp s π c x hy
  rwa [show (fun (_ : X) z ↦ 1 - Real.exp (-c * z)) = expSensor c from rfl,
    indicator_of_mem hx] at h

private lemma waterFillingPlan_twoCell_eq_of_invMarginalReturn {c p : ℝ} {E : ℝ → ℝ} {t : ℝ}
    {r y₁ y₂ : ℝ} (hc : 0 < c) (hp : p ∈ Ioo (0 : ℝ) 1) (hEt_pos : 0 < E t) (hr_pos : 0 < r)
    (hinv1 : invMarginalReturn twoCellSet (twoCellDensity p) (expSensor c) 1 (ENNReal.ofReal r) =
      y₁)
    (hinv2 : invMarginalReturn twoCellSet (twoCellDensity p) (expSensor c) 2 (ENNReal.ofReal r) =
      y₂)
    (hsum : y₁ + y₂ = E t) :
    waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 1 t = y₁ ∧
      waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 2 t = y₂ := by
  have hπ := isTargetDensityOn_twoCellDensity ⟨hp.1.le, hp.2.le⟩
  have hd := isRegularDetectionOn_expSensor twoCellSet hc
  have hd_meas := aestronglyMeasurable_detection_mul_count twoCellSet (twoCellDensity p)
    (expSensor c)
  have htot : totalInvMarginal Measure.count twoCellSet (twoCellDensity p) (expSensor c)
      (ENNReal.ofReal r) = E t := by rw [totalInvMarginal_twoCellSet, hinv1, hinv2, hsum]
  have hQinv := invTotalMarginal_eq_ofReal_of_totalInvMarginal_eq hπ hd hd_meas hEt_pos hr_pos htot
  rw [waterFillingPlan_def, waterFillingPlan_def, hQinv, hinv1, hinv2]
  exact ⟨rfl, rfl⟩

private lemma exp_neg_mul_ge_of_mul_le_log_div {c K a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlog : c * K ≤ Real.log (a / b)) : b / a ≤ Real.exp (-c * K) := by
  have hexp_le : Real.exp (c * K) ≤ a / b :=
    Real.exp_log (div_pos ha hb) ▸ Real.exp_le_exp.mpr hlog
  have hmul : b * Real.exp (c * K) ≤ a := by linarith [(le_div_iff₀ hb).mp hexp_le]
  rw [div_le_iff₀ ha]
  calc b = (b * Real.exp (c * K)) * Real.exp (-c * K) := by
        rw [mul_assoc, show -c * K = -(c * K) by ring, ← Real.exp_add]; simp
    _ ≤ a * Real.exp (-c * K) := mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = Real.exp (-c * K) * a := mul_comm _ _

/-- Two-cell exponential water-filling closed form in the low-budget regime: for `c > 0`,
`p ∈ (0, 1)`, and `0 ≤ E t ≤ log (p / (1 - p)) / c`, all effort `E t` is allocated to cell `1` and
`0` to cell `2` (noting that `0 ≤ log (p / (1 - p)) / c` holds whenever `1 / 2 ≤ p`). -/
theorem waterFillingPlan_twoCell_of_half_le_of_le {c p : ℝ} {E : ℝ → ℝ} {t : ℝ}
    (hc : 0 < c) (hp : p ∈ Ioo (0 : ℝ) 1) (hEt0 : 0 ≤ E t)
    (hEt_le : E t ≤ Real.log (p / (1 - p)) / c) :
    waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 1 t = E t ∧
      waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 2 t = 0 := by
  rcases hEt0.eq_or_lt with h0 | hEt_pos
  · simp [← h0]
  have hp_pos : 0 < p := hp.1
  let r : ℝ := p * (c * Real.exp (-c * E t))
  have hr_pos : 0 < r := by positivity
  have hinv1 : invMarginalReturn twoCellSet (twoCellDensity p) (expSensor c) 1
      (ENNReal.ofReal r) = E t := by
    refine invMarginalReturn_eq_of_marginalReturn_eq (isRegularDetectionOn_expSensor twoCellSet hc)
      (by simp) hEt0 hr_pos ?_
    rw [marginalReturn_expSensor_of_mem _ _ (by simp) hEt0, twoCellDensity_one]
  have hinv2 : invMarginalReturn twoCellSet (twoCellDensity p) (expSensor c) 2
      (ENNReal.ofReal r) = 0 := by
    refine invMarginalReturn_ofReal_eq_zero_of_le 2 hr_pos ?_
    rw [marginalReturn_expSensor_of_mem _ _ (by simp) le_rfl, twoCellDensity_two]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hexp := exp_neg_mul_ge_of_mul_le_log_div (c := c) (K := E t) hp_pos (sub_pos.mpr hp.2)
      (by linarith [(le_div_iff₀ hc).mp hEt_le])
    have hp_mul := mul_le_mul_of_nonneg_left hexp (mul_nonneg hp_pos.le hc.le)
    have hsimp : p * c * ((1 - p) / p) = (1 - p) * c := by field_simp [hp_pos.ne']
    dsimp [r]; linarith
  exact waterFillingPlan_twoCell_eq_of_invMarginalReturn hc hp hEt_pos hr_pos hinv1 hinv2
    (add_zero _)

/-- Two-cell exponential water-filling closed form in the active two-cell regime: whenever `c > 0`,
`p ∈ (0, 1)`, `0 ≤ E t`, and `|log (p / (1 - p))| / c ≤ E t`, the optimal plan allocates
`(E t + log (p / (1 - p)) / c) / 2` to cell `1` and `(E t - log (p / (1 - p)) / c) / 2` to cell `2`.
-/
theorem waterFillingPlan_twoCell_of_abs_le {c p : ℝ} {E : ℝ → ℝ} {t : ℝ}
    (hc : 0 < c) (hp : p ∈ Ioo (0 : ℝ) 1) (hEt0 : 0 ≤ E t)
    (hL : |Real.log (p / (1 - p))| / c ≤ E t) :
    waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 1 t =
        (E t + Real.log (p / (1 - p)) / c) / 2 ∧
      waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 2 t =
        (E t - Real.log (p / (1 - p)) / c) / 2 := by
  let L : ℝ := Real.log (p / (1 - p)) / c
  have habs_L : |L| ≤ E t := by dsimp [L]; rwa [abs_div, abs_of_pos hc]
  rcases hEt0.eq_or_lt with h0 | hEt_pos
  · have hL0 : L = 0 := abs_eq_zero.mp (le_antisymm (habs_L.trans_eq h0.symm) (abs_nonneg L))
    change waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 1 t =
        (E t + L) / 2 ∧
      waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 2 t =
        (E t - L) / 2
    simp [← h0, hL0]
  obtain ⟨hL_low, hL_high⟩ := abs_le.mp habs_L
  let y1 : ℝ := (E t + L) / 2
  let y2 : ℝ := (E t - L) / 2
  have hy1_nn : 0 ≤ y1 := by dsimp [y1]; linarith
  have hy2_nn : 0 ≤ y2 := by dsimp [y2]; linarith
  let r : ℝ := p * (c * Real.exp (-c * y1))
  have hr_pos : 0 < r := by have hp_pos := hp.1; positivity
  have hd := isRegularDetectionOn_expSensor twoCellSet hc
  have hinv1 : invMarginalReturn twoCellSet (twoCellDensity p) (expSensor c) 1
      (ENNReal.ofReal r) = y1 := by
    refine invMarginalReturn_eq_of_marginalReturn_eq hd (by simp) hy1_nn hr_pos ?_
    rw [marginalReturn_expSensor_of_mem _ _ (by simp) hy1_nn, twoCellDensity_one]
  have hinv2 : invMarginalReturn twoCellSet (twoCellDensity p) (expSensor c) 2
      (ENNReal.ofReal r) = y2 := by
    refine invMarginalReturn_eq_of_marginalReturn_eq hd (by simp) hy2_nn hr_pos ?_
    rw [marginalReturn_expSensor_of_mem _ _ (by simp) hy2_nn, twoCellDensity_two]
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
    have hcL : c * L = Real.log (p / (1 - p)) := by dsimp [L]; field_simp [hc.ne']
    have hexp_diff : Real.exp (-c * y2) = (p / (1 - p)) * Real.exp (-c * y1) := by
      rw [← Real.exp_log (div_pos hp.1 h1p_pos), ← Real.exp_add]
      congr 1; dsimp [y1, y2]; linarith [hcL]
    dsimp [r]; rw [hexp_diff]; field_simp [h1p_pos.ne']
  exact waterFillingPlan_twoCell_eq_of_invMarginalReturn hc hp hEt_pos hr_pos hinv1 hinv2 (by ring)

/-- Two-cell exponential water-filling closed form in the high-budget regime when `1 / 2 ≤ p` and
`log (p / (1 - p)) / c < E t`. -/
theorem waterFillingPlan_twoCell_of_half_le_of_lt {c p : ℝ} {E : ℝ → ℝ} {t : ℝ}
    (hc : 0 < c) (hp : p ∈ Ioo (0 : ℝ) 1) (hp_half : 1 / 2 ≤ p)
    (hEt_gt : Real.log (p / (1 - p)) / c < E t) :
    waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 1 t =
        (E t + Real.log (p / (1 - p)) / c) / 2 ∧
      waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 2 t =
        (E t - Real.log (p / (1 - p)) / c) / 2 := by
  have hlog_nn : 0 ≤ Real.log (p / (1 - p)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hp.2)).mpr (by linarith))
  refine waterFillingPlan_twoCell_of_abs_le hc hp ((div_nonneg hlog_nn hc.le).trans hEt_gt.le) ?_
  rw [abs_of_nonneg hlog_nn]; exact hEt_gt.le

/-- Symmetric two-cell exponential water-filling closed form in the low-budget regime when
`p ≤ 1 / 2`: for `c > 0`, `p ∈ (0, 1)`, and `0 ≤ E t ≤ log ((1 - p) / p) / c`, cell `1` receives
`0` effort and cell `2` receives `E t`. -/
theorem waterFillingPlan_twoCell_of_le_half_of_le {c p : ℝ} {E : ℝ → ℝ} {t : ℝ}
    (hc : 0 < c) (hp : p ∈ Ioo (0 : ℝ) 1) (hEt0 : 0 ≤ E t)
    (hEt_le : E t ≤ Real.log ((1 - p) / p) / c) :
    waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 1 t = 0 ∧
      waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 2 t = E t := by
  rcases hEt0.eq_or_lt with h0 | hEt_pos
  · simp [← h0]
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  let r : ℝ := (1 - p) * (c * Real.exp (-c * E t))
  have hr_pos : 0 < r := by positivity
  have hinv2 : invMarginalReturn twoCellSet (twoCellDensity p) (expSensor c) 2
      (ENNReal.ofReal r) = E t := by
    refine invMarginalReturn_eq_of_marginalReturn_eq (isRegularDetectionOn_expSensor twoCellSet hc)
      (by simp) hEt0 hr_pos ?_
    rw [marginalReturn_expSensor_of_mem _ _ (by simp) hEt0, twoCellDensity_two]
  have hinv1 : invMarginalReturn twoCellSet (twoCellDensity p) (expSensor c) 1
      (ENNReal.ofReal r) = 0 := by
    refine invMarginalReturn_ofReal_eq_zero_of_le 1 hr_pos ?_
    rw [marginalReturn_expSensor_of_mem _ _ (by simp) le_rfl, twoCellDensity_one]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hexp := exp_neg_mul_ge_of_mul_le_log_div (c := c) (K := E t) h1p_pos hp.1
      (by linarith [(le_div_iff₀ hc).mp hEt_le])
    have hp_mul := mul_le_mul_of_nonneg_left hexp (mul_nonneg h1p_pos.le hc.le)
    have hsimp : (1 - p) * c * (p / (1 - p)) = p * c := by field_simp [h1p_pos.ne']
    dsimp [r]; linarith
  exact waterFillingPlan_twoCell_eq_of_invMarginalReturn hc hp hEt_pos hr_pos hinv1 hinv2
    (zero_add _)

/-- Symmetric two-cell exponential water-filling closed form in the high-budget regime when
`p ≤ 1 / 2` and `log ((1 - p) / p) / c < E t`. -/
theorem waterFillingPlan_twoCell_of_le_half_of_lt {c p : ℝ} {E : ℝ → ℝ} {t : ℝ}
    (hc : 0 < c) (hp : p ∈ Ioo (0 : ℝ) 1) (hp_half : p ≤ 1 / 2)
    (hEt_gt : Real.log ((1 - p) / p) / c < E t) :
    waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 1 t =
        (E t - Real.log ((1 - p) / p) / c) / 2 ∧
      waterFillingPlan Measure.count twoCellSet (twoCellDensity p) (expSensor c) E 2 t =
        (E t + Real.log ((1 - p) / p) / c) / 2 := by
  have hlog_nn : 0 ≤ Real.log ((1 - p) / p) :=
    Real.log_nonneg ((one_le_div hp.1).mpr (by linarith))
  have hlog_inv : Real.log (p / (1 - p)) = -Real.log ((1 - p) / p) := by
    rw [← Real.log_inv, inv_div]
  obtain ⟨h1, h2⟩ := waterFillingPlan_twoCell_of_abs_le hc hp
    ((div_nonneg hlog_nn hc.le).trans hEt_gt.le)
    (by rw [hlog_inv, abs_neg, abs_of_nonneg hlog_nn]; exact hEt_gt.le)
  rw [hlog_inv, neg_div] at h1 h2
  exact ⟨by linarith, by linarith⟩

end TwoCellDiscrete

/-! ### Planar disk volumes, radial integration, and bivariate Gaussian water-filling -/

section PlanarRadialGaussian

/-- The Euclidean plane `ℝ²` equipped with its standard `L²` norm and Lebesgue volume. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Coordinate expansion `‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_eq_coords (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Lebesgue area `ENNReal.ofReal (π * r ^ 2)` of an open disk of radius `r ≥ 0` in `Plane`. -/
theorem volume_ball_fin_two {x₀ : Plane} {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x₀ r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

/-- Lebesgue area `ENNReal.ofReal (π * r ^ 2)` of a closed disk of radius `r ≥ 0` in `Plane`. -/
theorem volume_closedBall_fin_two {x₀ : Plane} {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x₀ r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

private lemma integrableOn_two_mul_comp_sq_Ioi_iff {g : ℝ → ℝ} :
    IntegrableOn (fun r : ℝ ↦ (2 * r) • g (r ^ 2)) (Ioi (0 : ℝ)) volume ↔
      IntegrableOn g (Ioi (0 : ℝ)) volume := by
  have himg : (fun r : ℝ ↦ r ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨r, hr, hru⟩ ↦ hru ▸ sq_pos_of_pos hr,
      fun hu ↦ ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩⟩
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * r) (Ioi (0 : ℝ)) r := fun r _ ↦ by
    simpa using ((hasDerivAt_pow 2 r).hasDerivWithinAt (s := Ioi (0 : ℝ)))
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioi (0 : ℝ)) :=
    fun r₁ hr₁ r₂ hr₂ heq ↦ (sq_eq_sq₀ (mem_Ioi.mp hr₁).le (mem_Ioi.mp hr₂).le).mp heq
  have hjac := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (measurableSet_Ioi (a := (0 : ℝ))) hderiv hinj g
  rw [himg] at hjac; rw [hjac]
  exact integrableOn_congr_fun (f := fun r : ℝ ↦ (2 * r) • g (r ^ 2))
    (g := fun r : ℝ ↦ |2 * r| • g (r ^ 2))
    (fun r hr ↦ by dsimp only; rw [abs_of_pos (by linarith [mem_Ioi.mp hr] : 0 < 2 * r)])
    (measurableSet_Ioi (a := (0 : ℝ)))

/-- Integrability of a radial-squared function `x ↦ g (‖x‖ ^ 2)` on `EuclideanSpace ℝ (Fin 2)`
whenever `g` is integrable on `(0, ∞)`. -/
theorem integrable_radial_sq_fin_two {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi (0 : ℝ)) volume) :
    Integrable (fun x : Plane ↦ g (‖x‖ ^ 2)) volume := by
  rw [integrable_fun_norm_addHaar (E := Plane) (f := fun r ↦ g (r ^ 2)) volume]
  have hdim : Module.finrank ℝ Plane - 1 = 1 := by simp [Plane]
  have hscale : IntegrableOn (fun r : ℝ ↦ (1 / 2 : ℝ) * ((2 * r) * g (r ^ 2)))
      (Ioi (0 : ℝ)) volume := (integrableOn_two_mul_comp_sq_Ioi_iff.mpr hg).const_mul (1 / 2)
  refine hscale.congr_fun (fun r _ ↦ ?_) (measurableSet_Ioi (a := (0 : ℝ)))
  rw [hdim, pow_one, smul_eq_mul]; ring

/-- Polar-coordinate radial-squared integration formula on `EuclideanSpace ℝ (Fin 2)`:
`∫ x : Plane, g (‖x‖ ^ 2) = π * ∫ u in (0, ∞), g u` for every `g : ℝ → ℝ`. -/
theorem integral_radial_sq_fin_two (g : ℝ → ℝ) :
    (∫ x : Plane, g (‖x‖ ^ 2)) = Real.pi * ∫ u in Ioi (0 : ℝ), g u := by
  rw [integral_fun_norm_addHaar (E := Plane) (f := fun r ↦ g (r ^ 2)) volume]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have hball : volume.real (Metric.ball (0 : Plane) 1) = Real.pi := by
    rw [Measure.real, volume_ball_fin_two zero_le_one, one_pow, mul_one,
      ENNReal.toReal_ofReal Real.pi_nonneg]
  have hsubst : (∫ u in Ioi (0 : ℝ), g u) = ∫ r in Ioi (0 : ℝ), (2 * r) * g (r ^ 2) := by
    rw [← integral_comp_rpow_Ioi_of_pos (g := g) zero_lt_two]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      have hr0 : 0 ≤ r := (mem_Ioi.mp hr).le
      norm_num [Real.rpow_one, Real.rpow_two, smul_eq_mul]
  have hpull : (∫ y in Ioi (0 : ℝ), y ^ (2 - 1) • g (y ^ 2)) =
      (1 / 2 : ℝ) * ∫ r in Ioi (0 : ℝ), (2 * r) * g (r ^ 2) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
      simp only [Nat.reduceSub, pow_one, smul_eq_mul]; ring
  rw [hdim, hball, hpull, hsubst]
  simp only [nsmul_eq_mul, smul_eq_mul]; ring

/-- Isotropic centered bivariate Gaussian density
`(1 / (2 * π * σ ^ 2)) * exp (- ‖x‖ ^ 2 / (2 * σ ^ 2))` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def planarGaussian (σ : ℝ) (x : Plane) : ℝ :=
  (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `planarGaussian`. -/
theorem planarGaussian_def (σ : ℝ) (x : Plane) :
    planarGaussian σ x = (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) := rfl

@[simp, grind =]
lemma planarGaussian_zero (σ : ℝ) : planarGaussian σ 0 = 1 / (2 * Real.pi * σ ^ 2) := by
  simp [planarGaussian]

/-- Strict positivity of `planarGaussian σ x` across `Plane` whenever `σ > 0`. -/
theorem planarGaussian_pos {σ : ℝ} (hσ : 0 < σ) (x : Plane) : 0 < planarGaussian σ x := by
  rw [planarGaussian_def]; positivity

/-- `planarGaussian σ` is a normalized target probability density on `Set.univ ⊆ Plane` for
`σ > 0`. -/
theorem isTargetDensityOn_planarGaussian {σ : ℝ} (hσ : 0 < σ) :
    IsTargetDensityOn volume univ (planarGaussian σ) := by
  let a : ℝ := -(1 / (2 * σ ^ 2))
  have ha_neg : a < 0 := neg_neg_of_pos (by positivity)
  let g : ℝ → ℝ := fun u ↦ (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (a * u)
  have hg_eq : planarGaussian σ = fun x : Plane ↦ g (‖x‖ ^ 2) := by
    ext x; dsimp [planarGaussian, g, a]; congr 2; ring
  refine ⟨fun x _ ↦ (planarGaussian_pos hσ x).le, fun _ hx ↦ (hx trivial).elim, ?_, ?_⟩
  · rw [integrableOn_univ, hg_eq]
    exact integrable_radial_sq_fin_two ((integrableOn_exp_mul_Ioi ha_neg 0).const_mul _)
  · rw [setIntegral_univ, hg_eq, integral_radial_sq_fin_two]
    dsimp [g]
    rw [integral_const_mul, integral_exp_mul_Ioi ha_neg 0, mul_zero, Real.exp_zero]
    dsimp [a]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hσ0 : σ ≠ 0 := hσ.ne'
    field_simp [hpi, hσ0]

/-- Truncated quadratic-cap profile `x ↦ max (A - B * ‖x‖ ^ 2) 0` on `Plane` is a valid search
allocation on `(volume, Set.univ)` whenever `0 < B`. -/
theorem isAllocationOn_quadraticCap (A : ℝ) {B : ℝ} (hB : 0 < B) :
    IsAllocationOn volume univ (fun x : Plane ↦ max (A - B * ‖x‖ ^ 2) 0) := by
  let g : ℝ → ℝ := fun u ↦ max (A - B * u) 0
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume := by
    have hcont : Continuous g := by fun_prop
    let S : Set ℝ := Ioo (0 : ℝ) (A / B + 1)
    have hsupp : IntegrableOn g S volume :=
      (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have heq : S.indicator g =ᶠ[ae (volume.restrict (Ioi (0 : ℝ)))] g := by
      refine (ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))).mono fun u hu ↦ ?_
      by_cases hu_lt : u < A / B + 1
      · exact indicator_of_mem (show u ∈ S from ⟨mem_Ioi.mp hu, hu_lt⟩) g
      · rw [indicator_of_notMem (show u ∉ S from fun h ↦ hu_lt h.2)]
        have hmul := mul_le_mul_of_nonneg_left (not_lt.mp hu_lt) hB.le
        have hAB : B * (A / B + 1) = A + B := by field_simp [hB.ne']
        exact (max_eq_right (by linarith)).symm
    exact (((integrable_indicator_iff measurableSet_Ioo).mpr hsupp).integrableOn).congr_fun_ae heq
  refine ⟨fun _ _ ↦ le_max_right _ _, fun _ hx ↦ (hx trivial).elim, ?_⟩
  rw [integrableOn_univ]; exact integrable_radial_sq_fin_two hg_int

/-- Exact total effort integral `effortCost volume univ (fun x ↦ max (A - B * ‖x‖ ^ 2) 0) =
π * A ^ 2 / (2 * B)` for `0 ≤ A` and `0 < B`. -/
theorem effortCost_quadraticCap {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    effortCost volume univ (fun x : Plane ↦ max (A - B * ‖x‖ ^ 2) 0) =
      Real.pi * A ^ 2 / (2 * B) := by
  let g : ℝ → ℝ := fun u ↦ max (A - B * u) 0
  rw [effortCost_def, setIntegral_univ,
    show (fun x : Plane ↦ max (A - B * ‖x‖ ^ 2) 0) = fun x : Plane ↦ g (‖x‖ ^ 2) from rfl,
    integral_radial_sq_fin_two]
  have hR_nn : 0 ≤ A / B := div_nonneg hA hB.le
  have hvanish : ∀ u ∈ Ioi (A / B), g u = 0 := fun u hu ↦
    max_eq_right (by linarith [(div_lt_iff₀ hB).mp (mem_Ioi.mp hu)])
  have hg_zero : IntegrableOn g (Ioi (A / B)) volume :=
    integrableOn_zero.congr_fun (fun u hu ↦ (hvanish u hu).symm) measurableSet_Ioi
  have hg_int_interval : IntervalIntegrable g volume 0 (A / B) :=
    (show Continuous g by fun_prop).intervalIntegrable 0 (A / B)
  rw [← intervalIntegral.integral_interval_add_Ioi' hg_int_interval hg_zero,
    setIntegral_eq_zero_of_forall_eq_zero hvanish, add_zero]
  have hcongr : (∫ u in (0 : ℝ)..(A / B), g u) = ∫ u in (0 : ℝ)..(A / B), (A - B * u) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
      rw [uIoc_of_le hR_nn] at hu
      exact max_eq_left (by linarith [(le_div_iff₀ hB).mp hu.2]))
  let F : ℝ → ℝ := fun u ↦ A * u - B * (u ^ 2 / 2)
  have hFTC : ∫ u in (0 : ℝ)..(A / B), (A - B * u) = F (A / B) - F 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ ?_)
      ((show Continuous (fun u : ℝ ↦ A - B * u) by fun_prop).intervalIntegrable _ _)
    have hd1 : HasDerivAt (fun x : ℝ ↦ A * x) A u := by simpa using (hasDerivAt_id u).const_mul A
    have hd2 : HasDerivAt (fun x : ℝ ↦ B * (x ^ 2 / 2)) (B * u) u := by
      convert ((hasDerivAt_pow 2 u).div_const 2).const_mul B using 1; ring
    exact hd1.sub hd2
  rw [hcongr, hFTC]; dsimp [F]; field_simp [hB.ne']; ring

/-- Closed-form water-filling plan under a bivariate Gaussian prior `planarGaussian σ` (`σ > 0`)
and unit-rate exponential sensor `expSensor 1`: at any time `t` with `0 ≤ E t`,
`waterFillingPlan volume univ (planarGaussian σ) (expSensor 1) E x t =
  max (√(E t / (π * σ ^ 2)) - ‖x‖ ^ 2 / (2 * σ ^ 2)) 0`. -/
theorem waterFillingPlan_planarGaussian {σ : ℝ} (hσ : 0 < σ) {E : ℝ → ℝ} {t : ℝ}
    (hEt : 0 ≤ E t) (x : Plane) :
    waterFillingPlan volume univ (planarGaussian σ) (expSensor 1) E x t =
      max (Real.sqrt (E t / (Real.pi * σ ^ 2)) - ‖x‖ ^ 2 / (2 * σ ^ 2)) 0 := by
  rcases hEt.eq_or_lt with h0 | hEt_pos
  · rw [waterFillingPlan_of_effort_zero _ _ _ _ x h0.symm, ← h0]
    simp only [zero_div, Real.sqrt_zero, zero_sub]
    exact (max_eq_right (neg_nonpos.mpr (by positivity))).symm
  have hπ := isTargetDensityOn_planarGaussian hσ
  have hd := isRegularDetectionOn_expSensor (univ : Set Plane) zero_lt_one
  have hd_meas := aestronglyMeasurable_detection_mul_of_homogeneous hπ
    (isHomogeneousDetectionOn_expSensor (univ : Set Plane) 1)
  let A : ℝ := Real.sqrt (E t / (Real.pi * σ ^ 2))
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  let r : ℝ := (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-A)
  have hr_pos : 0 < r := by positivity
  have hinv_all : ∀ z : Plane,
      invMarginalReturn univ (planarGaussian σ) (expSensor 1) z (ENNReal.ofReal r) =
        max (A - ‖z‖ ^ 2 / (2 * σ ^ 2)) 0 := fun z ↦ by
    by_cases hz : ‖z‖ ^ 2 / (2 * σ ^ 2) ≤ A
    · have hyz_nn : 0 ≤ A - ‖z‖ ^ 2 / (2 * σ ^ 2) := sub_nonneg.mpr hz
      rw [max_eq_left hyz_nn]
      refine invMarginalReturn_eq_of_marginalReturn_eq hd (mem_univ z) hyz_nn hr_pos ?_
      rw [marginalReturn_expSensor_of_mem _ _ (mem_univ z) hyz_nn, planarGaussian_def]
      dsimp [r]; simp only [one_mul, neg_one_mul]
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    · push Not at hz
      rw [max_eq_right (by linarith)]
      refine invMarginalReturn_ofReal_eq_zero_of_le z hr_pos ?_
      rw [marginalReturn_expSensor_of_mem _ _ (mem_univ z) le_rfl, planarGaussian_def]
      simp only [mul_zero, Real.exp_zero, mul_one]; dsimp [r]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [neg_div]; linarith
  have htot : totalInvMarginal volume univ (planarGaussian σ) (expSensor 1)
      (ENNReal.ofReal r) = E t := by
    have hfun : (fun z : Plane ↦
        invMarginalReturn univ (planarGaussian σ) (expSensor 1) z (ENNReal.ofReal r)) =
        fun z : Plane ↦ max (A - (1 / (2 * σ ^ 2)) * ‖z‖ ^ 2) 0 := by
      ext z; rw [hinv_all z]; ring_nf
    rw [totalInvMarginal_def, hfun, ← effortCost_def,
      effortCost_quadraticCap hA_pos.le (by positivity), Real.sq_sqrt (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hσ0 : σ ≠ 0 := hσ.ne'
    field_simp [hpi, hσ0]
  rw [waterFillingPlan_def,
    invTotalMarginal_eq_ofReal_of_totalInvMarginal_eq hπ hd hd_meas hEt_pos hr_pos htot,
    hinv_all x]

private lemma subjectiveDetectionProb_quadraticCap_decomp {σ A B : ℝ}
    (hσ : 0 < σ) (hA : 0 ≤ A) (hB : 0 < B) :
    subjectiveDetectionProb volume univ (planarGaussian σ) (expSensor 1)
        (fun x : Plane ↦ max (A - B * ‖x‖ ^ 2) 0) =
      1 - Real.pi *
        ((∫ u in (0 : ℝ)..(A / B),
            (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-A + (B - 1 / (2 * σ ^ 2)) * u)) +
          (1 / (2 * Real.pi * σ ^ 2)) *
            (Real.exp (-(1 / (2 * σ ^ 2)) * (A / B)) / (1 / (2 * σ ^ 2)))) := by
  let α : ℝ := 1 / (2 * σ ^ 2)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let f : Plane → ℝ := fun x ↦ max (A - B * ‖x‖ ^ 2) 0
  have hf_alloc : IsAllocationOn volume univ f := isAllocationOn_quadraticCap A hB
  have hπ := isTargetDensityOn_planarGaussian hσ
  have hint1 : Integrable (planarGaussian σ) volume := hπ.integrable MeasurableSet.univ
  have hint_prod : Integrable (fun x : Plane ↦ Real.exp (-f x) * planarGaussian σ x) volume := by
    refine hint1.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · have hf_meas : Measurable f := by fun_prop
      exact (hf_meas.neg.exp.mul (by unfold planarGaussian; fun_prop)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (planarGaussian_pos hσ x).le)]
      exact mul_le_of_le_one_left (planarGaussian_pos hσ x).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf_alloc.nonneg x)))
  have hdecomp : subjectiveDetectionProb volume univ (planarGaussian σ) (expSensor 1) f =
      1 - ∫ x : Plane, Real.exp (-f x) * planarGaussian σ x := by
    have hfun : (fun x : Plane ↦ expSensor 1 x (f x) * planarGaussian σ x) =
        fun x : Plane ↦ planarGaussian σ x - Real.exp (-f x) * planarGaussian σ x := by
      ext x; simp only [expSensor_apply, neg_one_mul]; ring
    have hnorm := (isTargetDensityOn_iff.mp hπ).2.2.2
    rw [setIntegral_univ] at hnorm
    rw [subjectiveDetectionProb_def, setIntegral_univ, hfun, integral_sub hint1 hint_prod, hnorm]
  let g : ℝ → ℝ := fun u ↦
    Real.exp (-max (A - B * u) 0) * ((1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-α * u))
  have hrad_eq : (fun x : Plane ↦ Real.exp (-f x) * planarGaussian σ x) =
      fun x : Plane ↦ g (‖x‖ ^ 2) := by ext x; dsimp [f, g, planarGaussian, α]; congr 3; ring
  rw [hdecomp, hrad_eq, integral_radial_sq_fin_two]
  let R : ℝ := A / B
  have hR_nn : 0 ≤ R := div_nonneg hA hB.le
  have hg_int_interval : IntervalIntegrable g volume 0 R :=
    (show Continuous g by fun_prop).intervalIntegrable 0 R
  have hg_tail_eq : ∀ u ∈ Ioi R,
      g u = (1 / (2 * Real.pi * σ ^ 2)) * Real.exp ((-α) * u) := fun u hu ↦ by
    dsimp [g]
    rw [max_eq_right (by linarith [(div_lt_iff₀ hB).mp (mem_Ioi.mp hu)]),
      neg_zero, Real.exp_zero, one_mul, neg_mul]
  have hg_tail_int : IntegrableOn g (Ioi R) volume := by
    have hbase : IntegrableOn (fun u : ℝ ↦ (1 / (2 * Real.pi * σ ^ 2)) * Real.exp ((-α) * u))
        (Ioi R) volume := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hα_pos) R).const_mul _
    exact hbase.congr_fun (fun u hu ↦ (hg_tail_eq u hu).symm) measurableSet_Ioi
  have htail_val : ∫ u in Ioi R, g u =
      (1 / (2 * Real.pi * σ ^ 2)) * (Real.exp (-α * R) / α) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hg_tail_eq, integral_const_mul,
      integral_exp_mul_Ioi (neg_neg_of_pos hα_pos) R]
    congr 1; ring
  have hhead_congr : (∫ u in (0 : ℝ)..R, g u) =
      ∫ u in (0 : ℝ)..R, (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-A + (B - α) * u) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
      rw [uIoc_of_le hR_nn] at hu; dsimp [g]
      rw [max_eq_left (by linarith [(le_div_iff₀ hB).mp hu.2]), mul_left_comm, ← Real.exp_add]
      congr 2; ring)
  rw [← intervalIntegral.integral_interval_add_Ioi' hg_int_interval hg_tail_int,
    hhead_congr, htail_val]

/-- Subjective detection probability of a general truncated quadratic-cap allocation
`x ↦ max (A - B * ‖x‖ ^ 2) 0` (`0 ≤ A`, `0 < B`, `B ≠ 1 / (2 * σ ^ 2)`) under `planarGaussian σ`
(`σ > 0`) and `expSensor 1`. -/
theorem subjectiveDetectionProb_quadraticCap_planarGaussian {σ A B : ℝ}
    (hσ : 0 < σ) (hA : 0 ≤ A) (hB : 0 < B) (hne : B ≠ 1 / (2 * σ ^ 2)) :
    subjectiveDetectionProb volume univ (planarGaussian σ) (expSensor 1)
        (fun x : Plane ↦ max (A - B * ‖x‖ ^ 2) 0) =
      1 - (2 * σ ^ 2 * B / (2 * σ ^ 2 * B - 1)) * Real.exp (-A / (2 * σ ^ 2 * B)) +
        (1 / (2 * σ ^ 2 * B - 1)) * Real.exp (-A) := by
  rw [subjectiveDetectionProb_quadraticCap_decomp hσ hA hB]
  let α : ℝ := 1 / (2 * σ ^ 2)
  have hBA_ne : B - α ≠ 0 := sub_ne_zero.mpr hne
  let G : ℝ → ℝ := fun u ↦
    (1 / (2 * Real.pi * σ ^ 2)) * (Real.exp (-A + (B - α) * u) / (B - α))
  have hhead_val : (∫ u in (0 : ℝ)..(A / B),
      (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-A + (B - α) * u)) = G (A / B) - G 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ ?_)
      ((show Continuous (fun u : ℝ ↦
        (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-A + (B - α) * u)) by fun_prop).intervalIntegrable
        _ _)
    have hlin : HasDerivAt (fun x : ℝ ↦ -A + (B - α) * x) (B - α) u := by
      simpa using ((hasDerivAt_id u).const_mul (B - α)).const_add (-A)
    convert (hlin.exp.div_const (B - α)).const_mul (1 / (2 * Real.pi * σ ^ 2)) using 1
    field_simp [hBA_ne]
  change 1 - Real.pi *
      ((∫ u in (0 : ℝ)..(A / B),
          (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-A + (B - α) * u)) +
        (1 / (2 * Real.pi * σ ^ 2)) * (Real.exp (-α * (A / B)) / α)) = _
  rw [hhead_val]; dsimp [G, α]
  have hexp1 : -A + (B - 1 / (2 * σ ^ 2)) * (A / B) = -A / (2 * σ ^ 2 * B) := by
    field_simp [hB.ne', hσ.ne']; ring
  have hexp2 : -(1 / (2 * σ ^ 2)) * (A / B) = -A / (2 * σ ^ 2 * B) := by
    field_simp [hB.ne', hσ.ne']
  rw [hexp1, hexp2, show -A + (B - 1 / (2 * σ ^ 2)) * 0 = -A by ring]
  have hsub_ne : 2 * σ ^ 2 * B - 1 ≠ 0 := by
    intro h0; apply hne
    have hσ2 : (2 * σ ^ 2 : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hσ2]; linarith
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  let E1 : ℝ := Real.exp (-A / (2 * σ ^ 2 * B))
  let E2 : ℝ := Real.exp (-A)
  change 1 - Real.pi *
      (((1 / (2 * Real.pi * σ ^ 2)) * (E1 / (B - 1 / (2 * σ ^ 2))) -
          (1 / (2 * Real.pi * σ ^ 2)) * (E2 / (B - 1 / (2 * σ ^ 2)))) +
        (1 / (2 * Real.pi * σ ^ 2)) * (E1 / (1 / (2 * σ ^ 2)))) =
    1 - (2 * σ ^ 2 * B / (2 * σ ^ 2 * B - 1)) * E1 + (1 / (2 * σ ^ 2 * B - 1)) * E2
  have hBdiv : ∀ X : ℝ, X / (B - 1 / (2 * σ ^ 2)) = (2 * σ ^ 2 * X) / (2 * σ ^ 2 * B - 1) := by
    intro X
    rw [show B - 1 / (2 * σ ^ 2) = (2 * σ ^ 2 * B - 1) / (2 * σ ^ 2) by field_simp [hσ0]]
    field_simp [hσ0, hsub_ne]
  rw [hBdiv E1, hBdiv E2]
  field_simp [hpi, hσ0, hsub_ne]; ring

/-- Subjective detection probability of Stone's water-filling plan under a bivariate Gaussian prior
`planarGaussian σ` (`σ > 0`) and `expSensor 1`: for `0 ≤ E t`,
`subjectiveDetectionProb volume univ (planarGaussian σ) (expSensor 1) (waterFillingPlan · t) =
  1 - (1 + √(E t / (π * σ ^ 2))) * exp (- √(E t / (π * σ ^ 2)))`. -/
theorem subjectiveDetectionProb_waterFillingPlan_planarGaussian {σ : ℝ} (hσ : 0 < σ)
    {E : ℝ → ℝ} {t : ℝ} (hEt : 0 ≤ E t) :
    subjectiveDetectionProb volume univ (planarGaussian σ) (expSensor 1)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian σ) (expSensor 1) E x t) =
      1 - (1 + Real.sqrt (E t / (Real.pi * σ ^ 2))) *
        Real.exp (-Real.sqrt (E t / (Real.pi * σ ^ 2))) := by
  let A : ℝ := Real.sqrt (E t / (Real.pi * σ ^ 2))
  let B : ℝ := 1 / (2 * σ ^ 2)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hf_eq : (fun x : Plane ↦
      waterFillingPlan volume univ (planarGaussian σ) (expSensor 1) E x t) =
      fun x : Plane ↦ max (A - B * ‖x‖ ^ 2) 0 := by
    ext x; rw [waterFillingPlan_planarGaussian hσ hEt x]; dsimp [A, B]; ring_nf
  rw [hf_eq, subjectiveDetectionProb_quadraticCap_decomp hσ (Real.sqrt_nonneg _) hB_pos]
  change 1 - Real.pi *
      ((∫ u in (0 : ℝ)..(A / B),
          (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-A + (B - B) * u)) +
        (1 / (2 * Real.pi * σ ^ 2)) * (Real.exp (-B * (A / B)) / B)) =
    1 - (1 + A) * Real.exp (-A)
  simp only [sub_self, zero_mul, add_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [show -B * (A / B) = -A by field_simp [hB_pos.ne']]
  dsimp [B]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp [hpi, hσ0]; ring

/-- True detection probability at the origin `0 : Plane` of Stone's water-filling plan under a
bivariate Gaussian prior `planarGaussian σ` (`σ > 0`) and `expSensor 1`: for `0 ≤ E t`,
`trueDetectionProb (expSensor 1) 0 (waterFillingPlan · t) = 1 - exp (- √(E t / (π * σ ^ 2)))`. -/
theorem trueDetectionProb_waterFillingPlan_planarGaussian {σ : ℝ} (hσ : 0 < σ)
    {E : ℝ → ℝ} {t : ℝ} (hEt : 0 ≤ E t) :
    trueDetectionProb (expSensor 1) (0 : Plane)
        (fun x ↦ waterFillingPlan volume univ (planarGaussian σ) (expSensor 1) E x t) =
      1 - Real.exp (-Real.sqrt (E t / (Real.pi * σ ^ 2))) := by
  rw [trueDetectionProb_apply, waterFillingPlan_planarGaussian hσ hEt 0]
  simp [Real.sqrt_nonneg]

end PlanarRadialGaussian

end Papers.arxiv_2601_00350
