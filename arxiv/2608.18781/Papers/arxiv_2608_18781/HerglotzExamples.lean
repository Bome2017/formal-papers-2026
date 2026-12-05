module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Kargar, "Characterizations of
   extremal hyperbolic rates via Herglotz measures and Koenigs linearization", arXiv:2608.18781,
   https://arxiv.org/abs/2608.18781. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2608_18781.DiskGeometry
public import Papers.arxiv_2608_18781.HerglotzCriterion

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm

/-!
# Herglotz Measure Examples and the Critical `p`-Threshold

Formalization of the explicit boundary-measure examples and the critical `p`-threshold remark
(`ex:uniform`, `ex:concentrated`, and the parametric family `ρ_p`) from Rahim Kargar,
*Characterizations of Extremal Hyperbolic Rates via Herglotz Measures and Koenigs Linearization*
(`arXiv:2608.18781`), proved under standard Lean axioms.

## Main declarations

- `uniformCircleMeasure`, `uniformCircleMeasure_compl_one`,
  `integral_log_inv_norm_sub_one_uniform`, `exists_extremal_of_uniformCircleMeasure`: normalized
  Lebesgue measure on `Circle \ {1}`, exact vanishing of its logarithmic moment, and realization
  of an extremal hyperbolic disk self-map.
- `concentratedCircleDensity`, `concentratedCircleMeasure`,
  `concentratedCircleMeasure_compl_one`, `concentratedCircleMeasure_two_compl_one`: the
  parametric family of finite boundary measures concentrated near `1` with density
  `(2 π)⁻¹ (|θ| log^p(1/|θ|))⁻¹` on `(-ε, ε) \ {0}` for `ε ∈ (0, 1)` and `p > 1`.
- `lintegral_log_inv_norm_sub_one_concentrated_two_eq_top`,
  `integrable_log_inv_norm_sub_one_concentrated_iff`,
  `exists_nonExtremal_of_concentratedCircleMeasure_two`,
  `exists_hyperbolicDiskMap_concentrated_threshold`: divergence of the logarithmic moment at
  `p = 2` and sharp critical threshold `p > 2` separating extremal and non-extremal hyperbolic
  rates.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace Papers.arxiv_2608_18781

/-! ### Section 1: Circle Parametrization and Chordal Distance Helpers -/

section CircleHelpers

private lemma measurable_circleExp : Measurable (Circle.exp : ℝ → Circle) :=
  Circle.exp.continuous.measurable

private lemma measurable_log_inv_norm_sub_one :
    Measurable fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - 1‖) :=
  Real.measurable_log.comp (measurable_const.div
    (((continuous_subtype_val : Continuous fun ζ : Circle ↦ (ζ : ℂ)).sub
      continuous_const).norm.measurable))

private lemma preimage_circleExp_singleton_one_inter :
    Circle.exp ⁻¹' ({1} : Set Circle) ∩ Ioo (-Real.pi) Real.pi = {0} := by
  ext θ
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ioo]
  constructor
  · rintro ⟨h1, hlo, hhi⟩
    have hcoe : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      simpa only [Circle.coe_exp, Circle.coe_one] using congrArg Subtype.val h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hcoe
    have hθ : θ = (n : ℝ) * (2 * Real.pi) := by
      have hI : (θ : ℂ) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
        mul_right_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination hn)
      exact_mod_cast hI
    have hpi : 0 < Real.pi := Real.pi_pos
    have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith
    have hn_lt : (n : ℝ) < 1 := by nlinarith
    have hn_zero : n = 0 := by
      have h1' : (-1 : ℤ) < n := by exact_mod_cast hn_gt
      have h2' : n < (1 : ℤ) := by exact_mod_cast hn_lt
      omega
    simp [hθ, hn_zero]
  · rintro rfl
    exact ⟨Circle.exp_zero, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩

private lemma restrict_compl_one_eq_self {σ : Measure Circle} (hσ : σ {1} = 0) :
    σ.restrict ({1} : Set Circle)ᶜ = σ :=
  Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simpa using hσ)

private lemma measure_compl_one_eq_univ {σ : Measure Circle} (hσ : σ {1} = 0) :
    σ ({1} : Set Circle)ᶜ = σ univ := by
  have hunion : ({1} : Set Circle)ᶜ ∪ {1} = univ := compl_union_self {1}
  rw [← hunion, measure_union disjoint_compl_left (measurableSet_singleton 1), hσ, add_zero]

/-- Even symmetry of the chordal distance `‖Circle.exp θ - 1‖` in the angle `θ`. -/
theorem norm_circleExp_neg_sub_one (θ : ℝ) :
    ‖(Circle.exp (-θ) : ℂ) - 1‖ = ‖(Circle.exp θ : ℂ) - 1‖ := by
  rw [Circle.exp_neg, Circle.coe_inv_eq_conj,
    show starRingEnd ℂ (Circle.exp θ : ℂ) - 1 = starRingEnd ℂ ((Circle.exp θ : ℂ) - 1) by
      simp [map_sub],
    Complex.norm_conj]

/-- Exact chordal distance formula `‖e^{iθ} - 1‖ = 2 sin(θ / 2)` for `θ ∈ [0, π]`. -/
theorem norm_circleExp_sub_one {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    ‖(Circle.exp θ : ℂ) - 1‖ = 2 * Real.sin (θ / 2) := by
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hsq : ‖(Circle.exp θ : ℂ) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, mul_one, Complex.one_im, sub_zero]
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg two_pos.le hsin_nn)).mp hsq

end CircleHelpers

/-! ### Section 2: Normalized Lebesgue Measure on the Unit Circle -/

section UniformCircleMeasure

/-- Normalized Lebesgue measure `dθ / (2 π)` on `Circle` pushed forward from `(-π, π)` via
`Circle.exp`. -/
noncomputable def uniformCircleMeasure : Measure Circle :=
  ((ENNReal.ofReal (2 * Real.pi)⁻¹) • volume.restrict (Ioo (-Real.pi) Real.pi)).map Circle.exp

/-- Defining formula for `uniformCircleMeasure`. -/
theorem uniformCircleMeasure_def :
    uniformCircleMeasure =
      ((ENNReal.ofReal (2 * Real.pi)⁻¹) • volume.restrict (Ioo (-Real.pi) Real.pi)).map
        Circle.exp := by
  rw [uniformCircleMeasure]

/-- `uniformCircleMeasure` assigns mass zero to `{1}`. -/
theorem uniformCircleMeasure_singleton_one : uniformCircleMeasure {1} = 0 := by
  rw [uniformCircleMeasure_def,
    Measure.map_apply measurable_circleExp (measurableSet_singleton 1), smul_apply,
    Measure.restrict_apply (measurable_circleExp (measurableSet_singleton 1)),
    preimage_circleExp_singleton_one_inter, Real.volume_singleton, smul_zero]

/-- `uniformCircleMeasure` is a probability measure on `Circle`. -/
theorem uniformCircleMeasure_univ : uniformCircleMeasure univ = 1 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [uniformCircleMeasure_def, Measure.map_apply measurable_circleExp MeasurableSet.univ,
    preimage_univ, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr h2pi.le),
    show Real.pi - -Real.pi = 2 * Real.pi by ring, inv_mul_cancel₀ h2pi.ne', ENNReal.ofReal_one]

/-- `uniformCircleMeasure` assigns total mass `1` to `Circle \ {1}`. -/
theorem uniformCircleMeasure_compl_one : uniformCircleMeasure ({1} : Set Circle)ᶜ = 1 := by
  rw [measure_compl_one_eq_univ uniformCircleMeasure_singleton_one, uniformCircleMeasure_univ]

/-- `uniformCircleMeasure` is a finite measure on `Circle`. -/
theorem isFiniteMeasure_uniformCircleMeasure : IsFiniteMeasure uniformCircleMeasure :=
  ⟨by rw [uniformCircleMeasure_univ]; exact ENNReal.one_lt_top⟩

private lemma intervalIntegrable_log_sin_half :
    IntervalIntegrable (fun θ : ℝ ↦ Real.log (Real.sin (θ / 2))) volume 0 Real.pi := by
  have h0 := (intervalIntegrable_log_sin (a := 0) (b := Real.pi / 2)).comp_mul_left
    (c := (2 : ℝ)⁻¹)
  simpa only [Function.comp_apply, zero_div, div_inv_eq_mul, zero_mul,
    show Real.pi / 2 * 2 = Real.pi by ring, inv_mul_eq_div] using h0

/-- Interval integrability of `θ ↦ log (2 sin(θ / 2))` on `[0, π]`. -/
theorem intervalIntegrable_log_two_mul_sin_half :
    IntervalIntegrable (fun θ : ℝ ↦ Real.log (2 * Real.sin (θ / 2))) volume 0 Real.pi := by
  have hsum : IntervalIntegrable (fun θ : ℝ ↦ Real.log 2 + Real.log (Real.sin (θ / 2)))
      volume 0 Real.pi :=
    intervalIntegrable_const.add intervalIntegrable_log_sin_half
  refine hsum.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
  rw [uIoc_of_le Real.pi_pos.le] at hθ
  have hpos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  rw [Real.log_mul two_ne_zero hpos.ne']

/-- Classical logarithmic sine integral `∫_0^π log(2 sin(θ / 2)) dθ = 0`. -/
theorem integral_log_two_mul_sin_half :
    ∫ θ in (0 : ℝ)..Real.pi, Real.log (2 * Real.sin (θ / 2)) = 0 := by
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi, Real.log (2 * Real.sin (θ / 2)) =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.log 2 + Real.log (Real.sin (θ / 2))) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with θ hθ
    rw [uIoc_of_le Real.pi_pos.le] at hθ
    have hpos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    rw [Real.log_mul two_ne_zero hpos.ne']
  have hsub : ∫ θ in (0 : ℝ)..Real.pi, Real.log (Real.sin (θ / 2)) =
      2 * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.log (Real.sin u) := by
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi)
      (f := fun u : ℝ ↦ Real.log (Real.sin u)) (c := (2 : ℝ)⁻¹) (by norm_num)
    simpa only [mul_zero, inv_mul_eq_div, inv_inv, smul_eq_mul] using hcomp
  rw [hcongr,
    intervalIntegral.integral_add intervalIntegrable_const intervalIntegrable_log_sin_half,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, hsub, integral_log_sin_zero_pi_div_two]
  ring

private lemma intervalIntegrable_log_inv_norm_circleExp_pos :
    IntervalIntegrable (fun θ : ℝ ↦ Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖)) volume 0 Real.pi := by
  refine intervalIntegrable_log_two_mul_sin_half.neg.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
  rw [uIoc_of_le Real.pi_pos.le] at hθ
  rw [Pi.neg_apply, norm_circleExp_sub_one ⟨hθ.1.le, hθ.2⟩, one_div, Real.log_inv]

private lemma intervalIntegrable_log_inv_norm_circleExp_neg :
    IntervalIntegrable (fun θ : ℝ ↦ Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖))
      volume (-Real.pi) 0 := by
  have h0 := intervalIntegrable_log_inv_norm_circleExp_pos.comp_mul_left (c := (-1 : ℝ))
  simp only [neg_one_mul, div_neg, div_one, neg_zero] at h0
  exact h0.symm.congr_ae (Filter.Eventually.of_forall fun θ ↦ by
    change Real.log (1 / ‖(Circle.exp (-θ) : ℂ) - 1‖) = Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖)
    rw [norm_circleExp_neg_sub_one])

/-- The logarithmic singularity `ζ ↦ log (1 / ‖ζ - 1‖)` is integrable against
`uniformCircleMeasure`. -/
theorem integrable_log_inv_norm_sub_one_uniform :
    Integrable (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - 1‖)) uniformCircleMeasure := by
  rw [uniformCircleMeasure_def, integrable_map_measure
    measurable_log_inv_norm_sub_one.aestronglyMeasurable measurable_circleExp.aemeasurable]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  change IntegrableOn (fun θ : ℝ ↦ Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖))
    (Ioo (-Real.pi) Real.pi) volume
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
  exact (intervalIntegrable_log_inv_norm_circleExp_neg.trans
    intervalIntegrable_log_inv_norm_circleExp_pos).1

/-- The logarithmic moment of `uniformCircleMeasure` over `Circle \ {1}` vanishes identically. -/
theorem integral_log_inv_norm_sub_one_uniform :
    ∫ ζ in ({1} : Set Circle)ᶜ, Real.log (1 / ‖(ζ : ℂ) - 1‖) ∂uniformCircleMeasure = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf_even : ∀ θ : ℝ,
      Real.log (1 / ‖(Circle.exp (-θ) : ℂ) - 1‖) = Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖) :=
    fun θ ↦ by rw [norm_circleExp_neg_sub_one]
  rw [restrict_compl_one_eq_self uniformCircleMeasure_singleton_one, uniformCircleMeasure_def,
    integral_map measurable_circleExp.aemeasurable
      measurable_log_inv_norm_sub_one.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -Real.pi ≤ Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals
      intervalIntegrable_log_inv_norm_circleExp_neg
      intervalIntegrable_log_inv_norm_circleExp_pos]
  have hsymm : ∫ θ in (-Real.pi)..0, Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun θ : ℝ ↦ Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖)) (a := -Real.pi) (b := 0)
    rw [neg_zero, neg_neg] at hcomp
    calc ∫ θ in (-Real.pi)..0, Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖)
        = ∫ θ in (-Real.pi)..0, Real.log (1 / ‖(Circle.exp (-θ) : ℂ) - 1‖) :=
          intervalIntegral.integral_congr fun θ _ ↦ (hf_even θ).symm
      _ = ∫ θ in (0 : ℝ)..Real.pi, Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖) := hcomp
  have hpos_val : ∫ θ in (0 : ℝ)..Real.pi, Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖) = 0 := by
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi, Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖) =
        ∫ θ in (0 : ℝ)..Real.pi, -Real.log (2 * Real.sin (θ / 2)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with θ hθ
      rw [uIoc_of_le hpi.le] at hθ
      rw [norm_circleExp_sub_one ⟨hθ.1.le, hθ.2⟩, one_div, Real.log_inv]
    rw [hcongr, intervalIntegral.integral_neg, integral_log_two_mul_sin_half, neg_zero]
  rw [hsymm, hpos_val, add_zero, mul_zero]

/-- Realization of an extremal hyperbolic disk self-map whose Herglotz boundary measure is
`uniformCircleMeasure`. -/
theorem exists_extremal_of_uniformCircleMeasure {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    ∃ g : ℂ → ℂ, Complex.IsHyperbolicDiskMap g 1 α ∧
      HasDiskHerglotzRep g 1 α b uniformCircleMeasure ∧
      Complex.HasExtremalHyperbolicRate g α := by
  have _ : IsFiniteMeasure uniformCircleMeasure := isFiniteMeasure_uniformCircleMeasure
  obtain ⟨g, hg, hrep⟩ := exists_isHyperbolicDiskMap_of_herglotzData hα b uniformCircleMeasure
    uniformCircleMeasure_singleton_one
  exact ⟨g, hg, hrep,
    (herglotz_criterion_of_rep hg hrep).mpr integrable_log_inv_norm_sub_one_uniform⟩

end UniformCircleMeasure

/-! ### Section 3: Concentrated Boundary Measures and the Critical `p`-Threshold -/

section ConcentratedCircleMeasure

/-- Parametric boundary density `(2 π)⁻¹ (|θ| log^p(1/|θ|))⁻¹` supported on `(-ε, ε) \ {0}`. -/
noncomputable def concentratedCircleDensity (ε p : ℝ) (θ : ℝ) : ℝ≥0∞ :=
  (Ioo (-ε) ε \ {0}).indicator
    (fun t ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * (|t| * Real.log (1 / |t|) ^ p)⁻¹)) θ

/-- Defining formula for `concentratedCircleDensity`. -/
theorem concentratedCircleDensity_def (ε p θ : ℝ) :
    concentratedCircleDensity ε p θ =
      (Ioo (-ε) ε \ {0}).indicator
        (fun t ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * (|t| * Real.log (1 / |t|) ^ p)⁻¹)) θ := by
  rw [concentratedCircleDensity]

/-- Boundary Borel measure on `Circle` obtained by pushing forward `concentratedCircleDensity ε p`
on `(-π, π)` along `Circle.exp`. -/
noncomputable def concentratedCircleMeasure (ε p : ℝ) : Measure Circle :=
  ((volume.restrict (Ioo (-Real.pi) Real.pi)).withDensity
    (concentratedCircleDensity ε p)).map Circle.exp

/-- Defining formula for `concentratedCircleMeasure`. -/
theorem concentratedCircleMeasure_def (ε p : ℝ) :
    concentratedCircleMeasure ε p =
      ((volume.restrict (Ioo (-Real.pi) Real.pi)).withDensity
        (concentratedCircleDensity ε p)).map Circle.exp := by
  rw [concentratedCircleMeasure]

private lemma measurable_concentratedCircleDensity (ε p : ℝ) :
    Measurable (concentratedCircleDensity ε p) := by
  rw [show concentratedCircleDensity ε p =
      (Ioo (-ε) ε \ {0}).indicator
        (fun t ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * (|t| * Real.log (1 / |t|) ^ p)⁻¹)) from
    funext (concentratedCircleDensity_def ε p)]
  refine Measurable.indicator ?_ (measurableSet_Ioo.diff (measurableSet_singleton 0))
  have hlog : Measurable fun t : ℝ ↦ Real.log (1 / |t|) :=
    Real.measurable_log.comp (measurable_const.div continuous_abs.measurable)
  exact ENNReal.measurable_ofReal.comp
    (measurable_const.mul ((continuous_abs.measurable.mul (hlog.pow_const p)).inv))

/-- On `(-ε, ε) \ {0}` with `ε ∈ (0, 1)`, the density `concentratedCircleDensity ε p` is strictly
positive. -/
theorem concentratedCircleDensity_pos_of_mem {ε p θ : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioo (-ε) ε \ {0}) :
    0 < concentratedCircleDensity ε p θ := by
  rw [concentratedCircleDensity_def, indicator_of_mem hθ]
  have habs_pos : 0 < |θ| := abs_pos.mpr hθ.2
  have habs_lt : |θ| < 1 := (abs_lt.mpr hθ.1).trans hε.2
  have hlog_pos : 0 < Real.log (1 / |θ|) :=
    Real.log_pos ((one_lt_div habs_pos).mpr habs_lt)
  have hval_pos : 0 < (2 * Real.pi)⁻¹ * (|θ| * Real.log (1 / |θ|) ^ p)⁻¹ := by
    have hrpow : 0 < Real.log (1 / |θ|) ^ p := Real.rpow_pos_of_pos hlog_pos p
    have h2pi : 0 < 2 * Real.pi := by positivity
    positivity
  exact ENNReal.ofReal_pos.mpr hval_pos

private lemma Ioo_neg_diff_zero_eq (ε : ℝ) :
    Ioo (-ε) ε \ {0} = Ioo (-ε) 0 ∪ Ioo 0 ε := by
  ext θ
  simp only [Set.mem_sdiff, mem_Ioo, mem_singleton_iff, mem_union]
  constructor
  · rintro ⟨⟨h1, h2⟩, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨h1, hlt⟩
    · exact Or.inr ⟨hgt, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨h1, by linarith⟩, h2.ne⟩
    · exact ⟨⟨by linarith, h2⟩, h1.ne'⟩

private lemma setLIntegral_Ioo_neg_eq_Ioo {ε : ℝ} {f : ℝ → ℝ≥0∞} (heven : ∀ θ, f (-θ) = f θ) :
    ∫⁻ θ in Ioo (-ε) 0, f θ = ∫⁻ θ in Ioo (0 : ℝ) ε, f θ := by
  have himg : (fun x : ℝ ↦ -x) '' Ioo (0 : ℝ) ε = Ioo (-ε) 0 := by
    ext θ
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hx0, hxε⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨-θ, ⟨by linarith, by linarith⟩, neg_neg θ⟩
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
  simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, heven]

private lemma image_exp_neg_Ioi {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (fun u : ℝ ↦ Real.exp (-u)) '' Ioi (Real.log (1 / ε)) = Ioo (0 : ℝ) ε := by
  ext θ
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Real.exp_pos (-u), ?_⟩
    calc Real.exp (-u) < Real.exp (-Real.log (1 / ε)) :=
          Real.exp_lt_exp.mpr (neg_lt_neg hu)
      _ = Real.exp (Real.log ε) := by rw [one_div, Real.log_inv, neg_neg]
      _ = ε := Real.exp_log hε.1
  · rintro ⟨hθ0, hθε⟩
    refine ⟨Real.log (1 / θ), ?_, ?_⟩
    · exact Real.log_lt_log (one_div_pos.mpr hε.1) (one_div_lt_one_div_of_lt hθ0 hθε)
    · rw [one_div, Real.log_inv, neg_neg, Real.exp_log hθ0]

private lemma lintegral_Ioo_inv_mul_log_rpow {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (q : ℝ) :
    ∫⁻ θ in Ioo (0 : ℝ) ε, ENNReal.ofReal ((θ * Real.log (1 / θ) ^ q)⁻¹) =
      ∫⁻ u in Ioi (Real.log (1 / ε)), ENNReal.ofReal (u ^ (-q)) := by
  have hlogε : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε.1).mpr hε.2)
  rw [← image_exp_neg_Ioi hε,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun u _ ↦ by
        simpa using ((hasDerivAt_neg u).exp).hasDerivWithinAt)
      (fun u _ v _ huv ↦ neg_injective (Real.exp_injective huv))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < u := hlogε.trans hu
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  rw [abs_neg, abs_of_pos hexp_pos, ← ENNReal.ofReal_mul hexp_pos.le,
    show 1 / Real.exp (-u) = Real.exp u by rw [one_div, Real.exp_neg, inv_inv],
    Real.log_exp, mul_inv, ← mul_assoc, mul_inv_cancel₀ hexp_pos.ne', one_mul,
    ← Real.rpow_neg hu_pos.le]

private lemma lintegral_Ioi_ofReal_rpow_of_gt_one {c q : ℝ} (hc : 0 < c) (hq : 1 < q) :
    ∫⁻ u in Ioi c, ENNReal.ofReal (u ^ (-q)) =
      ENNReal.ofReal (1 / ((q - 1) * c ^ (q - 1))) := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-q)) (Ioi c) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi c)] fun u : ℝ ↦ u ^ (-q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact Real.rpow_nonneg (hc.trans hu).le (-q)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_Ioi_rpow_of_lt (by linarith) hc]
  congr 1
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
  rw [show -q + 1 = -(q - 1) by ring, Real.rpow_neg hc.le, neg_div_neg_eq, inv_eq_one_div,
    div_div, mul_comm]

private lemma lintegral_Ioi_ofReal_rpow_eq_top_of_le_one {c q : ℝ} (hc : 0 < c) (hq : q ≤ 1) :
    ∫⁻ u in Ioi c, ENNReal.ofReal (u ^ (-q)) = ⊤ := by
  by_contra hne
  have hlt : ∫⁻ u in Ioi c, ENNReal.ofReal (u ^ (-q)) < ⊤ := lt_top_iff_ne_top.mpr hne
  have hfin : HasFiniteIntegral (fun u : ℝ ↦ u ^ (-q)) (volume.restrict (Ioi c)) := by
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ u in Ioi c, ‖u ^ (-q)‖ₑ = ∫⁻ u in Ioi c, ENNReal.ofReal (u ^ (-q)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      exact Real.eNorm_eq_ofReal (Real.rpow_nonneg (hc.trans hu).le (-q))
    rwa [hcongr]
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ (-q)) (volume.restrict (Ioi c)) :=
    (measurable_id.pow_const (-q)).aestronglyMeasurable
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-q)) (Ioi c) := ⟨hmeas, hfin⟩
  have hlt1 : -q < -1 := (integrableOn_Ioi_rpow_iff hc).mp hint
  linarith

/-- `concentratedCircleMeasure ε p` assigns mass zero to `{1}`. -/
theorem concentratedCircleMeasure_singleton_one (ε p : ℝ) :
    concentratedCircleMeasure ε p {1} = 0 := by
  rw [concentratedCircleMeasure_def,
    Measure.map_apply measurable_circleExp (measurableSet_singleton 1),
    withDensity_apply _ (measurable_circleExp (measurableSet_singleton 1)),
    Measure.restrict_restrict (measurable_circleExp (measurableSet_singleton 1)),
    preimage_circleExp_singleton_one_inter]
  exact setLIntegral_measure_zero _ _ Real.volume_singleton

private lemma setLIntegral_concentrated_eq {ε p : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    {G : Circle → ℝ≥0∞} (hG_meas : Measurable G)
    (hG_even : ∀ θ : ℝ, G (Circle.exp (-θ)) = G (Circle.exp θ)) :
    ∫⁻ ζ, G ζ ∂concentratedCircleMeasure ε p =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ θ in Ioo (0 : ℝ) ε,
          ENNReal.ofReal ((θ * Real.log (1 / θ) ^ p)⁻¹) * G (Circle.exp θ) := by
  have hε_lt_pi : ε < Real.pi := hε.2.trans (by linarith [Real.pi_gt_three])
  have hsub : Ioo (-ε) ε \ {0} ⊆ Ioo (-Real.pi) Real.pi := fun θ hθ ↦
    ⟨by linarith [hθ.1.1], by linarith [hθ.1.2]⟩
  rw [concentratedCircleMeasure_def,
    lintegral_map hG_meas measurable_circleExp,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_concentratedCircleDensity ε p)
      (show Measurable fun θ : ℝ ↦ G (Circle.exp θ) from hG_meas.comp measurable_circleExp)]
  have hind : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      concentratedCircleDensity ε p θ * G (Circle.exp θ) =
      ∫⁻ θ in Ioo (-ε) ε \ {0},
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * (|θ| * Real.log (1 / |θ|) ^ p)⁻¹) *
          G (Circle.exp θ) := by
    have h1 : ∀ θ : ℝ, concentratedCircleDensity ε p θ * G (Circle.exp θ) =
        (Ioo (-ε) ε \ {0}).indicator
          (fun t ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * (|t| * Real.log (1 / |t|) ^ p)⁻¹) *
            G (Circle.exp t)) θ := fun θ ↦ by
      rw [concentratedCircleDensity_def, indicator_mul_left]
    simp_rw [h1]
    rw [lintegral_indicator (measurableSet_Ioo.diff (measurableSet_singleton 0)),
      Measure.restrict_restrict (measurableSet_Ioo.diff (measurableSet_singleton 0)),
      inter_eq_left.mpr hsub]
  have hdisj : Disjoint (Ioo (-ε) 0) (Ioo 0 ε) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
  simp only [Pi.mul_apply]
  rw [hind, Ioo_neg_diff_zero_eq ε, lintegral_union measurableSet_Ioo hdisj,
    setLIntegral_Ioo_neg_eq_Ioo (fun θ ↦ by rw [abs_neg, hG_even]), ← two_mul]
  have hpull : ∫⁻ θ in Ioo (0 : ℝ) ε,
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * (|θ| * Real.log (1 / |θ|) ^ p)⁻¹) * G (Circle.exp θ) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Ioo (0 : ℝ) ε,
          ENNReal.ofReal ((θ * Real.log (1 / θ) ^ p)⁻¹) * G (Circle.exp θ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    rw [abs_of_pos hθ.1, ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [hpull, ← mul_assoc,
    show (2 : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi)⁻¹ = ENNReal.ofReal Real.pi⁻¹ by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        show 2 * (2 * Real.pi)⁻¹ = Real.pi⁻¹ by field_simp [Real.pi_pos.ne']]]

/-- Exact total mass of `concentratedCircleMeasure ε p` on `Circle`. -/
theorem concentratedCircleMeasure_univ {ε p : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    concentratedCircleMeasure ε p univ =
      ENNReal.ofReal (1 / (Real.pi * (p - 1) * Real.log (1 / ε) ^ (p - 1))) := by
  have hlogε : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε.1).mpr hε.2)
  have huniv : concentratedCircleMeasure ε p univ =
      ∫⁻ _ : Circle, (1 : ℝ≥0∞) ∂concentratedCircleMeasure ε p := by simp
  rw [huniv, setLIntegral_concentrated_eq hε measurable_const (fun _ ↦ rfl)]
  simp only [mul_one]
  rw [lintegral_Ioo_inv_mul_log_rpow hε p, lintegral_Ioi_ofReal_rpow_of_gt_one hlogε hp,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  congr 1
  field_simp [Real.pi_pos.ne']

/-- Exact total mass of `concentratedCircleMeasure ε p` on `Circle \ {1}`. -/
theorem concentratedCircleMeasure_compl_one {ε p : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    concentratedCircleMeasure ε p ({1} : Set Circle)ᶜ =
      ENNReal.ofReal (1 / (Real.pi * (p - 1) * Real.log (1 / ε) ^ (p - 1))) := by
  rw [measure_compl_one_eq_univ (concentratedCircleMeasure_singleton_one ε p),
    concentratedCircleMeasure_univ hε hp]

/-- For every `ε ∈ (0, 1)` and `p > 1`, `concentratedCircleMeasure ε p` is a finite measure. -/
theorem isFiniteMeasure_concentratedCircleMeasure {ε p : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hp : 1 < p) :
    IsFiniteMeasure (concentratedCircleMeasure ε p) :=
  ⟨by rw [concentratedCircleMeasure_univ hε hp]; exact ENNReal.ofReal_lt_top⟩

/-- Special case `p = 2`: total mass of `concentratedCircleMeasure ε 2` on `Circle \ {1}` is
`1 / (π log(1/ε))`. -/
theorem concentratedCircleMeasure_two_compl_one {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    concentratedCircleMeasure ε 2 ({1} : Set Circle)ᶜ =
      ENNReal.ofReal (1 / (Real.pi * Real.log (1 / ε))) := by
  rw [concentratedCircleMeasure_compl_one hε (by norm_num : (1 : ℝ) < 2)]
  norm_num

private lemma log_inv_norm_circleExp_bounds {ε θ : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioo (0 : ℝ) ε) :
    Real.log (1 / θ) ≤ Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖) ∧
      Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖) ≤ Real.log (1 / θ) + Real.log Real.pi := by
  have hθ_lt_pi : θ < Real.pi := hθ.2.trans (hε.2.trans (by linarith [Real.pi_gt_three]))
  have hnorm : ‖(Circle.exp θ : ℂ) - 1‖ = 2 * Real.sin (θ / 2) :=
    norm_circleExp_sub_one ⟨hθ.1.le, hθ_lt_pi.le⟩
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ_lt_pi, Real.pi_pos])
  have hnorm_pos : 0 < ‖(Circle.exp θ : ℂ) - 1‖ := by rw [hnorm]; positivity
  have hupper : ‖(Circle.exp θ : ℂ) - 1‖ ≤ θ := by
    rw [hnorm]; linarith [Real.sin_le (by linarith [hθ.1] : 0 ≤ θ / 2)]
  have hlower : θ / Real.pi ≤ ‖(Circle.exp θ : ℂ) - 1‖ := by
    rw [hnorm]
    have hmul := Real.mul_le_sin (by linarith [hθ.1] : 0 ≤ θ / 2) (by linarith)
    have h1 : 2 * (2 / Real.pi * (θ / 2)) = 2 * (θ / Real.pi) := by ring
    have h2 : θ / Real.pi ≤ 2 * (θ / Real.pi) := by
      have : 0 < θ / Real.pi := div_pos hθ.1 Real.pi_pos
      linarith
    linarith
  refine ⟨Real.log_le_log (one_div_pos.mpr hθ.1)
      (one_div_le_one_div_of_le hnorm_pos hupper), ?_⟩
  have hinv_le : 1 / ‖(Circle.exp θ : ℂ) - 1‖ ≤ Real.pi / θ := by
    rw [show Real.pi / θ = 1 / (θ / Real.pi) by rw [one_div_div]]
    exact one_div_le_one_div_of_le (div_pos hθ.1 Real.pi_pos) hlower
  calc Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖)
      ≤ Real.log (Real.pi / θ) := Real.log_le_log (one_div_pos.mpr hnorm_pos) hinv_le
    _ = Real.log (1 / θ) + Real.log Real.pi := by
        rw [show Real.pi / θ = (1 / θ) * Real.pi by ring,
          Real.log_mul (one_div_pos.mpr hθ.1).ne' Real.pi_pos.ne']

/-- For every `ε ∈ (0, 1)` and `p ≤ 2`, the Lebesgue integral of `log (1 / ‖ζ - 1‖)` over
`Circle \ {1}` against `concentratedCircleMeasure ε p` diverges to `⊤`. -/
theorem lintegral_log_inv_norm_sub_one_concentrated_eq_top_of_le_two {ε p : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hp : p ≤ 2) :
    ∫⁻ ζ in ({1} : Set Circle)ᶜ,
        ENNReal.ofReal (Real.log (1 / ‖(ζ : ℂ) - 1‖)) ∂concentratedCircleMeasure ε p = ⊤ := by
  have hlogε : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε.1).mpr hε.2)
  rw [restrict_compl_one_eq_self (concentratedCircleMeasure_singleton_one ε p),
    setLIntegral_concentrated_eq hε
      (G := fun ζ : Circle ↦ ENNReal.ofReal (Real.log (1 / ‖(ζ : ℂ) - 1‖)))
      (ENNReal.measurable_ofReal.comp measurable_log_inv_norm_sub_one)
      (fun θ ↦ by rw [norm_circleExp_neg_sub_one])]
  have hge : ENNReal.ofReal Real.pi⁻¹ *
      ∫⁻ θ in Ioo (0 : ℝ) ε, ENNReal.ofReal ((θ * Real.log (1 / θ) ^ (p - 1))⁻¹) ≤
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ θ in Ioo (0 : ℝ) ε,
          ENNReal.ofReal ((θ * Real.log (1 / θ) ^ p)⁻¹) *
            ENNReal.ofReal (Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖)) := by
    refine mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioo ?_) _
    filter_upwards with θ hθ
    have hlog_pos : 0 < Real.log (1 / θ) :=
      Real.log_pos ((one_lt_div hθ.1).mpr (hθ.2.trans hε.2))
    have hrp_pos : 0 < Real.log (1 / θ) ^ p := Real.rpow_pos_of_pos hlog_pos p
    have hfac : (θ * Real.log (1 / θ) ^ (p - 1))⁻¹ =
        (θ * Real.log (1 / θ) ^ p)⁻¹ * Real.log (1 / θ) := by
      rw [Real.rpow_sub_one hlog_pos.ne' p]
      field_simp [hθ.1.ne', hlog_pos.ne', hrp_pos.ne']
    rw [hfac, ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hθ.1.le hrp_pos.le))]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (log_inv_norm_circleExp_bounds hε hθ).1) _
  have htop : ENNReal.ofReal Real.pi⁻¹ *
      ∫⁻ θ in Ioo (0 : ℝ) ε, ENNReal.ofReal ((θ * Real.log (1 / θ) ^ (p - 1))⁻¹) = ⊤ := by
    rw [lintegral_Ioo_inv_mul_log_rpow hε (p - 1),
      lintegral_Ioi_ofReal_rpow_eq_top_of_le_one hlogε (by linarith),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne']
  exact top_unique (htop ▸ hge)

/-- Divergence of the logarithmic moment at the critical exponent `p = 2`. -/
theorem lintegral_log_inv_norm_sub_one_concentrated_two_eq_top {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ ζ in ({1} : Set Circle)ᶜ,
        ENNReal.ofReal (Real.log (1 / ‖(ζ : ℂ) - 1‖)) ∂concentratedCircleMeasure ε 2 = ⊤ :=
  lintegral_log_inv_norm_sub_one_concentrated_eq_top_of_le_two hε le_rfl

/-- Sharp `p`-threshold for logarithmic integrability against `concentratedCircleMeasure ε p`:
for `ε ∈ (0, 1)` and `p > 1`, `ζ ↦ log (1 / ‖ζ - 1‖)` is integrable if and only if `p > 2`. -/
theorem integrable_log_inv_norm_sub_one_concentrated_iff {ε p : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    Integrable (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - 1‖))
      (concentratedCircleMeasure ε p) ↔ 2 < p := by
  have hlogε : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε.1).mpr hε.2)
  constructor
  · intro hint
    by_contra hle
    push Not at hle
    have htop := lintegral_log_inv_norm_sub_one_concentrated_eq_top_of_le_two hε hle
    rw [restrict_compl_one_eq_self (concentratedCircleMeasure_singleton_one ε p)] at htop
    have hle_enorm :
        ∫⁻ ζ, ENNReal.ofReal (Real.log (1 / ‖(ζ : ℂ) - 1‖)) ∂concentratedCircleMeasure ε p ≤
          ∫⁻ ζ, ‖Real.log (1 / ‖(ζ : ℂ) - 1‖)‖ₑ ∂concentratedCircleMeasure ε p :=
      lintegral_ofReal_le_lintegral_eNorm _
    rw [htop, top_le_iff] at hle_enorm
    exact hint.2.ne hle_enorm
  · intro hp2
    refine ⟨measurable_log_inv_norm_sub_one.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      setLIntegral_concentrated_eq hε
        (G := fun ζ : Circle ↦ ‖Real.log (1 / ‖(ζ : ℂ) - 1‖)‖ₑ)
        measurable_log_inv_norm_sub_one.eNorm
        (fun θ ↦ by rw [norm_circleExp_neg_sub_one])]
    have hbound : ∫⁻ θ in Ioo (0 : ℝ) ε,
        ENNReal.ofReal ((θ * Real.log (1 / θ) ^ p)⁻¹) *
          ‖Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖)‖ₑ ≤
        (∫⁻ θ in Ioo (0 : ℝ) ε, ENNReal.ofReal ((θ * Real.log (1 / θ) ^ (p - 1))⁻¹)) +
          ENNReal.ofReal (Real.log Real.pi) *
            ∫⁻ θ in Ioo (0 : ℝ) ε, ENNReal.ofReal ((θ * Real.log (1 / θ) ^ p)⁻¹) := by
      have hmeas1 : Measurable fun θ : ℝ ↦
          ENNReal.ofReal ((θ * Real.log (1 / θ) ^ (p - 1))⁻¹) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_id.mul
            ((Real.measurable_log.comp (measurable_const.div measurable_id)).pow_const _)).inv)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hmeas1]
      refine setLIntegral_mono_ae' measurableSet_Ioo ?_
      filter_upwards with θ hθ
      have hlog_pos : 0 < Real.log (1 / θ) :=
        Real.log_pos ((one_lt_div hθ.1).mpr (hθ.2.trans hε.2))
      have hrp_pos : 0 < Real.log (1 / θ) ^ p := Real.rpow_pos_of_pos hlog_pos p
      have hrp1_pos : 0 < Real.log (1 / θ) ^ (p - 1) := Real.rpow_pos_of_pos hlog_pos (p - 1)
      have hinv_nn : 0 ≤ (θ * Real.log (1 / θ) ^ p)⁻¹ :=
        inv_nonneg.mpr (mul_nonneg hθ.1.le hrp_pos.le)
      have hinv1_nn : 0 ≤ (θ * Real.log (1 / θ) ^ (p - 1))⁻¹ :=
        inv_nonneg.mpr (mul_nonneg hθ.1.le hrp1_pos.le)
      have hlogpi_nn : 0 ≤ Real.log Real.pi :=
        Real.log_nonneg (by linarith [Real.pi_gt_three])
      have ⟨hlo, hhi⟩ := log_inv_norm_circleExp_bounds hε hθ
      have hfac : (θ * Real.log (1 / θ) ^ p)⁻¹ * Real.log (1 / θ) =
          (θ * Real.log (1 / θ) ^ (p - 1))⁻¹ := by
        rw [Real.rpow_sub_one hlog_pos.ne' p]
        field_simp [hθ.1.ne', hlog_pos.ne', hrp_pos.ne']
      rw [Real.eNorm_eq_ofReal (hlog_pos.le.trans hlo),
        ← ENNReal.ofReal_mul hinv_nn,
        ← ENNReal.ofReal_mul hlogpi_nn,
        ← ENNReal.ofReal_add hinv1_nn (mul_nonneg hlogpi_nn hinv_nn)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (θ * Real.log (1 / θ) ^ p)⁻¹ * Real.log (1 / ‖(Circle.exp θ : ℂ) - 1‖)
          ≤ (θ * Real.log (1 / θ) ^ p)⁻¹ * (Real.log (1 / θ) + Real.log Real.pi) :=
            mul_le_mul_of_nonneg_left hhi hinv_nn
        _ = (θ * Real.log (1 / θ) ^ (p - 1))⁻¹ +
              Real.log Real.pi * (θ * Real.log (1 / θ) ^ p)⁻¹ := by
            rw [mul_add, hfac, mul_comm (Real.log Real.pi)]
    have h1_lt : ∫⁻ θ in Ioo (0 : ℝ) ε,
        ENNReal.ofReal ((θ * Real.log (1 / θ) ^ (p - 1))⁻¹) < ⊤ := by
      rw [lintegral_Ioo_inv_mul_log_rpow hε (p - 1),
        lintegral_Ioi_ofReal_rpow_of_gt_one hlogε (by linarith)]
      exact ENNReal.ofReal_lt_top
    have h2_lt : ∫⁻ θ in Ioo (0 : ℝ) ε,
        ENNReal.ofReal ((θ * Real.log (1 / θ) ^ p)⁻¹) < ⊤ := by
      rw [lintegral_Ioo_inv_mul_log_rpow hε p,
        lintegral_Ioi_ofReal_rpow_of_gt_one hlogε hp]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt (mul_le_mul_right hbound _)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨h1_lt, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2_lt⟩))

/-- At the critical exponent `p = 2`, `ζ ↦ log (1 / ‖ζ - 1‖)` fails to be integrable against
`concentratedCircleMeasure ε 2`. -/
theorem not_integrable_log_inv_norm_sub_one_concentrated_two {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ¬ Integrable (fun ζ : Circle ↦ Real.log (1 / ‖(ζ : ℂ) - 1‖))
      (concentratedCircleMeasure ε 2) := by
  rw [integrable_log_inv_norm_sub_one_concentrated_iff hε (by norm_num : (1 : ℝ) < 2)]
  exact lt_irrefl 2

/-- Realization of the critical `p`-threshold family: for every `ε ∈ (0, 1)`, `p > 1`,
`α ∈ (0, 1)`, and `b ∈ ℝ`, there is a hyperbolic disk self-map with Herglotz boundary measure
`concentratedCircleMeasure ε p` whose hyperbolic rate is extremal if and only if `2 < p`. -/
theorem exists_hyperbolicDiskMap_concentrated_threshold {ε p α : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hp : 1 < p) (hα : α ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    ∃ g : ℂ → ℂ, Complex.IsHyperbolicDiskMap g 1 α ∧
      HasDiskHerglotzRep g 1 α b (concentratedCircleMeasure ε p) ∧
      (Complex.HasExtremalHyperbolicRate g α ↔ 2 < p) := by
  have _ : IsFiniteMeasure (concentratedCircleMeasure ε p) :=
    isFiniteMeasure_concentratedCircleMeasure hε hp
  obtain ⟨g, hg, hrep⟩ := exists_isHyperbolicDiskMap_of_herglotzData hα b
    (concentratedCircleMeasure ε p) (concentratedCircleMeasure_singleton_one ε p)
  exact ⟨g, hg, hrep,
    (herglotz_criterion_of_rep hg hrep).trans
      (integrable_log_inv_norm_sub_one_concentrated_iff hε hp)⟩

/-- Realization of a strictly non-extremal hyperbolic disk self-map at the critical exponent `p = 2`
with Herglotz boundary measure `concentratedCircleMeasure ε 2`. -/
theorem exists_nonExtremal_of_concentratedCircleMeasure_two {ε α : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hα : α ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    ∃ g : ℂ → ℂ, Complex.IsHyperbolicDiskMap g 1 α ∧
      HasDiskHerglotzRep g 1 α b (concentratedCircleMeasure ε 2) ∧
      HasNonExtremalHyperbolicRate g α := by
  obtain ⟨g, hg, hrep, hiff⟩ :=
    exists_hyperbolicDiskMap_concentrated_threshold hε (by norm_num : (1 : ℝ) < 2) hα b
  exact ⟨g, hg, hrep, hasNonExtremalHyperbolicRate_iff.mpr fun hext ↦
    lt_irrefl (2 : ℝ) (hiff.mp hext)⟩

end ConcentratedCircleMeasure

end Papers.arxiv_2608_18781
