module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miraj Samarakkody, "Formalizing the
   Classical Isoperimetric Inequality in the Two-Dimensional Case", arXiv:2603.14663,
   https://arxiv.org/abs/2603.14663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2603_14663.PlanarCurves
public import TauCeti.Topology.FilledHull

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Analysis.Fourier.AreaEnergy
import TauCeti.Analysis.Fourier.IsoperimetricTrace
import TauCeti.Analysis.Green.Examples.CurveArea.Jordan
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Classical Planar Isoperimetric Inequality and Enclosed Region Area

This module formalizes under standard Lean axioms the classical two-dimensional isoperimetric
inequality and its circle equality characterization from `arXiv:2603.14663` (Section 1.2) in terms
of the Lebesgue area of the bounded planar region enclosed by a simple closed curve in
`EuclideanSpace ℝ (Fin 2)` and its total variation perimeter, and bridges these geometric quantities
to `SimpleClosedC1Curve 2`, `perimeter`, `area`, and `circleCurve`.

## Main declarations

- `Papers.arxiv_2603_14663.enclosedRegion`, `Papers.arxiv_2603_14663.enclosedArea`:
  the bounded open planar region `TauCeti.filledHull C \ C` enclosed by a planar subset `C` and its
  two-dimensional Lebesgue measure, together with sphere disk/area evaluations
  `enclosedRegion_sphere` and `enclosedArea_sphere`.
- `Papers.arxiv_2603_14663.planar_isoperimetric_inequality`,
  `Papers.arxiv_2603_14663.planar_isoperimetric_eq_iff_circle`:
  the sharp rectifiable Jordan isoperimetric inequality `4π A ≤ L²` in `ℝ²` and characterization of
  equality by Euclidean circles of positive radius.
- `Papers.arxiv_2603_14663.boundedVariationOn_curve`,
  `Papers.arxiv_2603_14663.perimeter_eq_eVariationOn`,
  `Papers.arxiv_2603_14663.enclosedArea_range_eq_abs_area`:
  bridge identifying the integral `perimeter` and shoelace `|area|` of a simple closed `C¹` planar
  curve with its total variation and Lebesgue enclosed area.
- `Papers.arxiv_2603_14663.simpleClosedC1Curve_isoperimetric_inequality`,
  `Papers.arxiv_2603_14663.simpleClosedC1Curve_isoperimetric_eq_iff_circle`,
  `Papers.arxiv_2603_14663.enclosedArea_circleCurve`:
  the `C¹` simple closed curve formulation of the classical planar isoperimetric theorem and circle
  equality characterization, instantiated on `circleCurve`.

## Source correspondence

All source citations refer to `main.tex`:

- Section 1.2, Classical Isoperimetric Inequality and circle equality (`main.tex:150-159`):
  `enclosedRegion`, `enclosedArea`, `enclosedRegion_sphere`, `enclosedArea_sphere`,
  `planar_isoperimetric_inequality`, `planar_isoperimetric_eq_iff_circle`,
  `boundedVariationOn_curve`, `perimeter_eq_eVariationOn`, `enclosedArea_range_eq_abs_area`,
  `simpleClosedC1Curve_isoperimetric_inequality`, `simpleClosedC1Curve_isoperimetric_eq_iff_circle`,
  `enclosedArea_circleCurve`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14663

/-! ### Enclosed Planar Region and Lebesgue Area in `ℝ²` -/

/-- The planar region enclosed by a subset `C` of `ℝ²`, defined as the union of all bounded
connected components of the complement `Cᶜ`, namely `TauCeti.filledHull C \ C`. -/
@[expose]
def enclosedRegion (C : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.filledHull C \ C

/-- Definitional unfolding of `enclosedRegion`. -/
lemma enclosedRegion_def (C : Set (EuclideanSpace ℝ (Fin 2))) :
    enclosedRegion C = TauCeti.filledHull C \ C :=
  rfl

/-- The region enclosed by a Euclidean circle of nonnegative radius `r` in `ℝ²` is the open disk
`Metric.ball c r`. -/
@[simp, grind =]
lemma enclosedRegion_sphere (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    enclosedRegion (Metric.sphere c r) = Metric.ball c r := by
  rw [enclosedRegion_def, TauCeti.filledHull_sphere c hr, Metric.closedBall_sdiff_sphere]

/-- The two-dimensional Lebesgue area of the planar region enclosed by `C` in `ℝ²`. -/
@[expose]
noncomputable def enclosedArea (C : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  MeasureTheory.volume.real (enclosedRegion C)

/-- Definitional unfolding of `enclosedArea`. -/
lemma enclosedArea_def (C : Set (EuclideanSpace ℝ (Fin 2))) :
    enclosedArea C = MeasureTheory.volume.real (enclosedRegion C) :=
  rfl

/-- The enclosed Lebesgue area of any subset `C` of `ℝ²` is nonnegative. -/
lemma enclosedArea_nonneg (C : Set (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ enclosedArea C := by
  rw [enclosedArea_def]
  exact MeasureTheory.measureReal_nonneg

/-- The Lebesgue area enclosed by a Euclidean circle of nonnegative radius `r` in `ℝ²` is `π r²`. -/
lemma enclosedArea_sphere (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    enclosedArea (Metric.sphere c r) = Real.pi * r ^ 2 := by
  rw [enclosedArea_def, enclosedRegion_sphere c hr, MeasureTheory.measureReal_def,
    EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_nonneg]
  ring

/-! ### Isometric Volume-Preserving Transport Between `ℝ²` and `ℂ` -/

private noncomputable def euclidTwoEquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private lemma euclidTwoEquivComplex_re (v : EuclideanSpace ℝ (Fin 2)) :
    (euclidTwoEquivComplex v).re = v 0 := by
  change ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I).re = v 0
  simp

private lemma euclidTwoEquivComplex_im (v : EuclideanSpace ℝ (Fin 2)) :
    (euclidTwoEquivComplex v).im = v 1 := by
  change ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I).im = v 1
  simp

private lemma preimage_filledHull_image (C : Set (EuclideanSpace ℝ (Fin 2))) :
    euclidTwoEquivComplex ⁻¹' TauCeti.filledHull (euclidTwoEquivComplex '' C) =
      TauCeti.filledHull C := by
  ext x
  by_cases hx : x ∈ C
  · exact iff_of_true
      (TauCeti.subset_filledHull (Set.mem_image_of_mem _ hx))
      (TauCeti.subset_filledHull hx)
  · have hx' : x ∈ Cᶜ := hx
    have hcompl : (euclidTwoEquivComplex '' C)ᶜ = euclidTwoEquivComplex.toHomeomorph '' Cᶜ :=
      (Set.image_compl_eq euclidTwoEquivComplex.bijective).symm
    have hcomp :
        connectedComponentIn (euclidTwoEquivComplex '' C)ᶜ (euclidTwoEquivComplex x) =
          euclidTwoEquivComplex '' connectedComponentIn Cᶜ x := by
      rw [hcompl]
      exact (euclidTwoEquivComplex.toHomeomorph.image_connectedComponentIn hx').symm
    simp only [Set.mem_preimage, TauCeti.mem_filledHull_iff, hcomp]
    refine ⟨fun hb ↦ ?_, euclidTwoEquivComplex.lipschitzWith.isBounded_image⟩
    have hpre := euclidTwoEquivComplex.symm.lipschitzWith.isBounded_image hb
    rwa [← Set.image_comp, euclidTwoEquivComplex.symm_comp_self, Set.image_id] at hpre

private lemma preimage_filledHull_sdiff_image (C : Set (EuclideanSpace ℝ (Fin 2))) :
    euclidTwoEquivComplex ⁻¹'
        (TauCeti.filledHull (euclidTwoEquivComplex '' C) \ (euclidTwoEquivComplex '' C)) =
      enclosedRegion C := by
  rw [Set.preimage_sdiff, preimage_filledHull_image,
    Set.preimage_image_eq C euclidTwoEquivComplex.injective, enclosedRegion_def]

private lemma volume_real_filledHull_sdiff_image_eq_enclosedArea
    (C : Set (EuclideanSpace ℝ (Fin 2))) :
    MeasureTheory.volume.real
        (TauCeti.filledHull (euclidTwoEquivComplex '' C) \ (euclidTwoEquivComplex '' C)) =
      enclosedArea C := by
  let S : Set ℂ := TauCeti.filledHull (euclidTwoEquivComplex '' C) \ (euclidTwoEquivComplex '' C)
  have hmp : MeasureTheory.MeasurePreserving
      Complex.orthonormalBasisOneI.measurableEquiv.symm
      MeasureTheory.volume MeasureTheory.volume :=
    Complex.orthonormalBasisOneI.measurePreserving_measurableEquiv.symm
  have hvol : MeasureTheory.volume (euclidTwoEquivComplex ⁻¹' S) = MeasureTheory.volume S :=
    hmp.measure_preimage_equiv S
  rw [enclosedArea_def, ← preimage_filledHull_sdiff_image C,
    MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, hvol]

private lemma eVariationOn_euclidTwoEquivComplex_comp
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : Set ℝ) :
    eVariationOn (euclidTwoEquivComplex ∘ γ) s = eVariationOn γ s :=
  eVariationOn.comp_eq_of_edist_eq fun _ _ _ _ ↦ euclidTwoEquivComplex.isometry.edist_eq _ _

private lemma boundedVariationOn_euclidTwoEquivComplex_comp
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} (hγ : BoundedVariationOn γ s) :
    BoundedVariationOn (euclidTwoEquivComplex ∘ γ) s := by
  rwa [BoundedVariationOn, eVariationOn_euclidTwoEquivComplex_comp]

private lemma abs_rectifiableSignedArea_comp_eq_enclosedArea
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a < b)
    (hγ : BoundedVariationOn γ (Set.Icc a b)) (hcont : ContinuousOn γ (Set.Icc a b))
    (hclosed : γ a = γ b) (hinj : Set.InjOn γ (Set.Ico a b)) :
    |TauCeti.rectifiableSignedArea (euclidTwoEquivComplex ∘ γ) a b| =
      enclosedArea (γ '' Set.Icc a b) := by
  rw [(boundedVariationOn_euclidTwoEquivComplex_comp hγ).abs_rectifiableSignedArea_eq_volume_real
      hab (euclidTwoEquivComplex.continuous.comp_continuousOn hcont)
      (congr_arg euclidTwoEquivComplex hclosed) (euclidTwoEquivComplex.injective.comp_injOn hinj),
    Set.image_comp, volume_real_filledHull_sdiff_image_eq_enclosedArea]

/-! ### Classical Planar Isoperimetric Inequality and Circle Equality -/

/-- **Classical planar isoperimetric inequality**: for every continuous simple closed rectifiable
curve `γ` on `[a, b]` (`a < b`) in `ℝ²`, four times `π` times the Lebesgue area of the region
enclosed by the trace `γ '' [a, b]` is at most the squared total variation (perimeter) of `γ`. -/
theorem planar_isoperimetric_inequality {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a < b) (hγ : BoundedVariationOn γ (Set.Icc a b))
    (hcont : ContinuousOn γ (Set.Icc a b)) (hclosed : γ a = γ b)
    (hinj : Set.InjOn γ (Set.Ico a b)) :
    4 * Real.pi * enclosedArea (γ '' Set.Icc a b) ≤
      (eVariationOn γ (Set.Icc a b)).toReal ^ 2 := by
  rw [← abs_rectifiableSignedArea_comp_eq_enclosedArea hab hγ hcont hclosed hinj,
    ← eVariationOn_euclidTwoEquivComplex_comp γ (Set.Icc a b)]
  exact TauCeti.four_pi_mul_abs_rectifiableSignedArea_le
    (euclidTwoEquivComplex.continuous.comp_continuousOn hcont)
    (congr_arg euclidTwoEquivComplex hclosed)

/-- **Equality characterization in the classical planar isoperimetric inequality**: for a continuous
simple closed rectifiable curve `γ` on `[a, b]` (`a < b`) in `ℝ²`, its squared total variation
equals `4π` times the Lebesgue area of its enclosed region if and only if its trace `γ '' [a, b]`
is a Euclidean circle `Metric.sphere c r` of positive radius `r > 0`. -/
theorem planar_isoperimetric_eq_iff_circle {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a < b) (hγ : BoundedVariationOn γ (Set.Icc a b))
    (hcont : ContinuousOn γ (Set.Icc a b)) (hclosed : γ a = γ b)
    (hinj : Set.InjOn γ (Set.Ico a b)) :
    (eVariationOn γ (Set.Icc a b)).toReal ^ 2 =
        4 * Real.pi * enclosedArea (γ '' Set.Icc a b) ↔
      ∃ c : EuclideanSpace ℝ (Fin 2), ∃ r : ℝ, 0 < r ∧
        γ '' Set.Icc a b = Metric.sphere c r := by
  have hγC := boundedVariationOn_euclidTwoEquivComplex_comp hγ
  rw [← abs_rectifiableSignedArea_comp_eq_enclosedArea hab hγ hcont hclosed hinj,
    ← eVariationOn_euclidTwoEquivComplex_comp γ (Set.Icc a b),
    hγC.eVariationOn_toReal_sq_eq_four_pi_mul_abs_rectifiableSignedArea_iff_exists_image_eq_sphere
      (euclidTwoEquivComplex.continuous.comp_continuousOn hcont)
      (congr_arg euclidTwoEquivComplex hclosed)
      (euclidTwoEquivComplex.injective.comp_injOn hinj) hab]
  constructor
  · rintro ⟨z, r, hr, himg⟩
    refine ⟨euclidTwoEquivComplex.symm z, r, hr, ?_⟩
    have hsymm := congr_arg (Set.image euclidTwoEquivComplex.symm) himg
    rwa [Set.image_comp, ← Set.image_comp, euclidTwoEquivComplex.symm_comp_self, Set.image_id,
      euclidTwoEquivComplex.symm.image_sphere] at hsymm
  · rintro ⟨c, r, hr, himg⟩
    refine ⟨euclidTwoEquivComplex c, r, hr, ?_⟩
    rw [Set.image_comp, himg, euclidTwoEquivComplex.image_sphere]

/-! ### Bridge to `SimpleClosedC1Curve 2` -/

private lemma absolutelyContinuousOnInterval_curve (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve)) :
    AbsolutelyContinuousOnInterval γ.curve 0 γ.length :=
  γ.continuous.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    Set.countable_empty
    (fun t _ ↦ hasDerivAt_curve γ t)
    (hdc.intervalIntegrable 0 γ.length)

private lemma signedArea_euclidTwoEquivComplex_comp_curve (γ : SimpleClosedC1Curve 2) :
    TauCeti.signedArea (euclidTwoEquivComplex ∘ γ.curve) 0 γ.length = area γ 0 γ.length := by
  have hderiv : ∀ t : ℝ, HasDerivAt (euclidTwoEquivComplex ∘ γ.curve)
      (euclidTwoEquivComplex (deriv γ.curve t)) t :=
    fun t ↦ euclidTwoEquivComplex.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_curve γ t)
  rw [TauCeti.signedArea_eq_of_ae_hasDerivAt (Filter.Eventually.of_forall fun t _ ↦ hderiv t),
    area_def]
  simp only [Function.comp_apply, euclidTwoEquivComplex_re, euclidTwoEquivComplex_im]
  ring

/-- Every `SimpleClosedC1Curve 2` with continuous velocity has bounded variation on the period
interval `[0, length]`. -/
lemma boundedVariationOn_curve (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve)) :
    BoundedVariationOn γ.curve (Set.Icc 0 γ.length) := by
  simpa only [Set.uIcc_of_le γ.length_pos.le] using
    (absolutelyContinuousOnInterval_curve γ hdc).boundedVariationOn

/-- For a `SimpleClosedC1Curve 2` with continuous velocity, the speed-integral `perimeter γ` agrees
with the real total variation `(eVariationOn γ.curve (Set.Icc 0 γ.length)).toReal`. -/
lemma perimeter_eq_eVariationOn (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve)) :
    perimeter γ = (eVariationOn γ.curve (Set.Icc 0 γ.length)).toReal := by
  rw [perimeter_def, arcLength_def,
    (absolutelyContinuousOnInterval_curve γ hdc).integral_norm_deriv_eq_eVariationOn_toReal
      γ.length_pos.le,
    Set.uIcc_of_le γ.length_pos.le]

/-- For a `SimpleClosedC1Curve 2` with continuous velocity that is injective on `[0, length)` (so it
does not self-intersect at its basepoint either), the Lebesgue area enclosed by its trace equals the
absolute value of its shoelace signed area `|area γ 0 γ.length|`. -/
theorem enclosedArea_range_eq_abs_area (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve))
    (hinj : Set.InjOn γ.curve (Set.Ico 0 γ.length)) :
    enclosedArea (Set.range γ.curve) = |area γ 0 γ.length| := by
  have hAC : AbsolutelyContinuousOnInterval (euclidTwoEquivComplex ∘ γ.curve) 0 γ.length :=
    euclidTwoEquivComplex.lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_curve γ hdc)
  have habs := hAC.abs_signedArea_eq_volume_real γ.length_pos
    (congr_arg euclidTwoEquivComplex γ.closed) (euclidTwoEquivComplex.injective.comp_injOn hinj)
  rw [signedArea_euclidTwoEquivComplex_comp_curve γ, Set.uIcc_of_le γ.length_pos.le,
    Set.image_comp, ← range_curve_eq_image_Icc γ,
    volume_real_filledHull_sdiff_image_eq_enclosedArea] at habs
  exact habs.symm

/-- **Isoperimetric inequality for `SimpleClosedC1Curve 2`**: if `γ` has continuous velocity and is
injective on `[0, length)`, then `4π` times the Lebesgue area enclosed by `γ` is at most the square
of `perimeter γ`. -/
theorem simpleClosedC1Curve_isoperimetric_inequality (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve))
    (hinj : Set.InjOn γ.curve (Set.Ico 0 γ.length)) :
    4 * Real.pi * enclosedArea (Set.range γ.curve) ≤ perimeter γ ^ 2 := by
  rw [range_curve_eq_image_Icc γ, perimeter_eq_eVariationOn γ hdc]
  exact planar_isoperimetric_inequality γ.length_pos
    (boundedVariationOn_curve γ hdc) γ.continuous.continuousOn γ.closed hinj

/-- **Circle equality characterization for `SimpleClosedC1Curve 2`**: if `γ` has continuous velocity
and is injective on `[0, length)`, then `perimeter γ ^ 2 = 4π * enclosedArea (Set.range γ.curve)`
holds if and only if the trace `Set.range γ.curve` is a Euclidean circle of positive radius. -/
theorem simpleClosedC1Curve_isoperimetric_eq_iff_circle (γ : SimpleClosedC1Curve 2)
    (hdc : Continuous (deriv γ.curve))
    (hinj : Set.InjOn γ.curve (Set.Ico 0 γ.length)) :
    perimeter γ ^ 2 = 4 * Real.pi * enclosedArea (Set.range γ.curve) ↔
      ∃ c : EuclideanSpace ℝ (Fin 2), ∃ r : ℝ, 0 < r ∧
        Set.range γ.curve = Metric.sphere c r := by
  rw [range_curve_eq_image_Icc γ, perimeter_eq_eVariationOn γ hdc]
  exact planar_isoperimetric_eq_iff_circle γ.length_pos
    (boundedVariationOn_curve γ hdc) γ.continuous.continuousOn γ.closed hinj

/-- The Lebesgue area enclosed by the canonical circle curve `circleCurve c r hr` of positive radius
`r` is `π r²`. -/
lemma enclosedArea_circleCurve (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) :
    enclosedArea (Set.range (circleCurve c r hr).curve) = Real.pi * r ^ 2 := by
  rw [circleCurve_range c r hr, enclosedArea_sphere c hr.le]

end Papers.arxiv_2603_14663

end
