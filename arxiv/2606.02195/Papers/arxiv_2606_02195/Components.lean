module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Buchholz, Stephanie Riedmüller,
   Matthew Passage, Janina Zittel, "Benchmarking Realistic Synthetic Instances Against a
   Large-Scale District Heating Network: A Multi-Objective Optimization Study for Berlin",
   arXiv:2606.02195, https://arxiv.org/abs/2606.02195. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Synthetic Multi-Energy Component Generation and Series Contraction

Formalization of component generation and series converter contraction for synthetic district
heating network instances, built on `TauCeti.Probability.uniformMeasure` and Mathlib measure
theory and order intervals.

## Main declarations

- **Two-point characteristic curves**: `charCurveSource`, `charCurveTarget`,
  `charCurveSource_fst_lt_snd`, `oneToTwoTargetSeries`, `oneToTwoTargetSeries_nonneg`,
  `oneToTwoTargetSeries_fst_le_snd`, `twoPointLinear`, `twoPointLinear_left`,
  `twoPointLinear_right`, `twoPointLinear_monotone`, `twoPointLinear_monotoneOn`,
  `twoPointLinear_mem_Icc`, `oneToOneCharacteristicCurve`, `oneToOneCharacteristicCurve_left`,
  `oneToOneCharacteristicCurve_right`, `oneToOneCharacteristicCurve_monotone`,
  `oneToOneCharacteristicCurve_monotoneOn`, `oneToOneCharacteristicCurve_mem_Icc`.
- **Linear conversion ratios and series contraction**: `linearConversion`,
  `linearConversion_nonneg`, `linearConversion_monotone`, `composeConversion`,
  `composeConversion_linear`, `composeConversion_twoPointLinear`,
  `composeConversion_twoPointLinear_eq`, `composeConversion_twoPointLinear_matched`,
  `composeConversion_monotone`, `composeConversion_monotoneOn`, `composeConversion_nonneg`,
  `composeConversion_mapsTo_Icc`.
- **Fuel emission cost**: `emissionCost`, `emissionCost_nonneg`, `emissionCost_add`,
  `emissionCost_zero`, `emissionCost_monotone`.
- **Uniform parameter sampling laws**: `isProbabilityMeasure`, `ae_mem_Ioc`,
  `ae_pos_of_nonneg`, `ae_pos_charCurveDenominator`, `ae_pos_charCurvePair`,
  `ae_oneToOneCharacteristicCurve_wellFormed`.
- **Intended-domain benchmark witness**: `witness_charCurve_wellFormed`,
  `witness_uniformSampling_wellFormed`, `witness_seriesContraction_and_emission`.

## Source correspondence

- `main.tex` (`\label{comp gen}`, Generation of components):
  two-point characteristic curves for one-to-one and one-to-two converters, linear conversion
  ratios, fuel emission cost, and uniform sampling of technical parameters.
- `main.tex` (`\label{constrction}`, Construction of network
  topology): series converter contraction `ϑ ∘ φ`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_02195

open MeasureTheory ProbabilityTheory Set
open TauCeti.Probability (uniformMeasure isProbabilityMeasure_uniformMeasure
  ae_mem_Ioc_uniformMeasure)

/-! ### Two-point characteristic curves -/

section CharacteristicCurves

/-- Source series `[qMin / αMin, qMax / αMax]` for a two-point converter characteristic curve. -/
def charCurveSource (qMin qMax αMin αMax : ℝ) : ℝ × ℝ :=
  (qMin / αMin, qMax / αMax)

lemma charCurveSource_def (qMin qMax αMin αMax : ℝ) :
    charCurveSource qMin qMax αMin αMax = (qMin / αMin, qMax / αMax) := rfl

@[simp, grind =]
lemma charCurveSource_fst (qMin qMax αMin αMax : ℝ) :
    (charCurveSource qMin qMax αMin αMax).1 = qMin / αMin := rfl

@[simp, grind =]
lemma charCurveSource_snd (qMin qMax αMin αMax : ℝ) :
    (charCurveSource qMin qMax αMin αMax).2 = qMax / αMax := rfl

/-- Under positive scaling factors `0 < αMin` and `0 < αMax`, the cross-product condition
`qMin * αMax < qMax * αMin` guarantees a strictly increasing source interval
`qMin / αMin < qMax / αMax`. -/
theorem charCurveSource_fst_lt_snd {qMin qMax αMin αMax : ℝ}
    (hαMin : 0 < αMin) (hαMax : 0 < αMax) (hq : qMin * αMax < qMax * αMin) :
    (charCurveSource qMin qMax αMin αMax).1 < (charCurveSource qMin qMax αMin αMax).2 := by
  simpa only [charCurveSource_fst, charCurveSource_snd, div_lt_div_iff₀ hαMin hαMax] using hq

/-- Primary target series `[qMin, qMax]` for a two-point converter characteristic curve. -/
def charCurveTarget (qMin qMax : ℝ) : ℝ × ℝ :=
  (qMin, qMax)

lemma charCurveTarget_def (qMin qMax : ℝ) :
    charCurveTarget qMin qMax = (qMin, qMax) := rfl

@[simp, grind =]
lemma charCurveTarget_fst (qMin qMax : ℝ) :
    (charCurveTarget qMin qMax).1 = qMin := rfl

@[simp, grind =]
lemma charCurveTarget_snd (qMin qMax : ℝ) :
    (charCurveTarget qMin qMax).2 = qMax := rfl

/-- Secondary target series `[βMin * qMin, βMax * qMax]` for a one-to-two converter such as a
combined heat and power unit. -/
def oneToTwoTargetSeries (qMin qMax βMin βMax : ℝ) : ℝ × ℝ :=
  (βMin * qMin, βMax * qMax)

lemma oneToTwoTargetSeries_def (qMin qMax βMin βMax : ℝ) :
    oneToTwoTargetSeries qMin qMax βMin βMax = (βMin * qMin, βMax * qMax) := rfl

@[simp, grind =]
lemma oneToTwoTargetSeries_fst (qMin qMax βMin βMax : ℝ) :
    (oneToTwoTargetSeries qMin qMax βMin βMax).1 = βMin * qMin := rfl

@[simp, grind =]
lemma oneToTwoTargetSeries_snd (qMin qMax βMin βMax : ℝ) :
    (oneToTwoTargetSeries qMin qMax βMin βMax).2 = βMax * qMax := rfl

/-- Both endpoints of a one-to-two secondary target series are nonnegative whenever capacities and
scaling factors are nonnegative. -/
theorem oneToTwoTargetSeries_nonneg {qMin qMax βMin βMax : ℝ}
    (hqMin : 0 ≤ qMin) (hqMax : 0 ≤ qMax) (hβMin : 0 ≤ βMin) (hβMax : 0 ≤ βMax) :
    0 ≤ (oneToTwoTargetSeries qMin qMax βMin βMax).1 ∧
      0 ≤ (oneToTwoTargetSeries qMin qMax βMin βMax).2 :=
  ⟨mul_nonneg hβMin hqMin, mul_nonneg hβMax hqMax⟩

/-- The one-to-two secondary target series is nondecreasing when `0 ≤ qMin ≤ qMax` and
`0 ≤ βMin ≤ βMax`. -/
theorem oneToTwoTargetSeries_fst_le_snd {qMin qMax βMin βMax : ℝ}
    (hqMin : 0 ≤ qMin) (hq : qMin ≤ qMax) (hβMin : 0 ≤ βMin) (hβ : βMin ≤ βMax) :
    (oneToTwoTargetSeries qMin qMax βMin βMax).1 ≤
      (oneToTwoTargetSeries qMin qMax βMin βMax).2 :=
  mul_le_mul hβ hq hqMin (hβMin.trans hβ)

/-- Affine two-point interpolation passing through `(x₁, y₁)` and `(x₂, y₂)`. -/
def twoPointLinear (x₁ x₂ y₁ y₂ x : ℝ) : ℝ :=
  y₁ + ((y₂ - y₁) / (x₂ - x₁)) * (x - x₁)

lemma twoPointLinear_def (x₁ x₂ y₁ y₂ x : ℝ) :
    twoPointLinear x₁ x₂ y₁ y₂ x = y₁ + ((y₂ - y₁) / (x₂ - x₁)) * (x - x₁) := rfl

/-- Evaluating `twoPointLinear` at the left endpoint `x₁` (with `x₁ ≠ x₂` guarding the slope
denominator) returns `y₁`. -/
theorem twoPointLinear_left {x₁ x₂ y₁ y₂ : ℝ} :
    x₁ ≠ x₂ → twoPointLinear x₁ x₂ y₁ y₂ x₁ = y₁ := by
  intro _
  simp [twoPointLinear]

/-- Evaluating `twoPointLinear` at the right endpoint `x₂` (with `x₁ ≠ x₂` guarding the slope
denominator) returns `y₂`. -/
theorem twoPointLinear_right {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≠ x₂) :
    twoPointLinear x₁ x₂ y₁ y₂ x₂ = y₂ := by
  have hsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [twoPointLinear_def, div_mul_cancel₀ _ hsub]
  ring

/-- When `x₁ < x₂` and `y₁ ≤ y₂`, `twoPointLinear x₁ x₂ y₁ y₂` is globally monotone on `ℝ`. -/
theorem twoPointLinear_monotone {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ ≤ y₂) :
    Monotone (twoPointLinear x₁ x₂ y₁ y₂) := by
  intro a b hab
  have hslope : 0 ≤ (y₂ - y₁) / (x₂ - x₁) :=
    div_nonneg (sub_nonneg.mpr hy) (sub_pos.mpr hx).le
  simp only [twoPointLinear_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hab x₁) hslope) y₁

/-- When `x₁ < x₂` and `y₁ ≤ y₂`, `twoPointLinear x₁ x₂ y₁ y₂` is monotone on `Set.Icc x₁ x₂`. -/
theorem twoPointLinear_monotoneOn {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ ≤ y₂) :
    MonotoneOn (twoPointLinear x₁ x₂ y₁ y₂) (Icc x₁ x₂) :=
  (twoPointLinear_monotone hx hy).monotoneOn (Icc x₁ x₂)

/-- For `x₁ < x₂` and `y₁ ≤ y₂`, `twoPointLinear x₁ x₂ y₁ y₂` maps `Set.Icc x₁ x₂` into
`Set.Icc y₁ y₂`. -/
theorem twoPointLinear_mem_Icc {x₁ x₂ y₁ y₂ x : ℝ}
    (hx : x₁ < x₂) (hy : y₁ ≤ y₂) (hxIcc : x ∈ Icc x₁ x₂) :
    twoPointLinear x₁ x₂ y₁ y₂ x ∈ Icc y₁ y₂ := by
  have hmono := twoPointLinear_monotone hx hy
  refine ⟨?_, ?_⟩
  · calc
      y₁ = twoPointLinear x₁ x₂ y₁ y₂ x₁ := (twoPointLinear_left hx.ne).symm
      _ ≤ twoPointLinear x₁ x₂ y₁ y₂ x := hmono hxIcc.1
  · calc
      twoPointLinear x₁ x₂ y₁ y₂ x ≤ twoPointLinear x₁ x₂ y₁ y₂ x₂ := hmono hxIcc.2
      _ = y₂ := twoPointLinear_right hx.ne

/-- Characteristic curve of a one-to-one converter mapping input flow from
`[qMin / αMin, qMax / αMax]` to output flow in `[qMin, qMax]`. -/
def oneToOneCharacteristicCurve (qMin qMax αMin αMax : ℝ) : ℝ → ℝ :=
  twoPointLinear (qMin / αMin) (qMax / αMax) qMin qMax

lemma oneToOneCharacteristicCurve_def (qMin qMax αMin αMax : ℝ) :
    oneToOneCharacteristicCurve qMin qMax αMin αMax =
      twoPointLinear (qMin / αMin) (qMax / αMax) qMin qMax := rfl

lemma oneToOneCharacteristicCurve_apply (qMin qMax αMin αMax x : ℝ) :
    oneToOneCharacteristicCurve qMin qMax αMin αMax x =
      twoPointLinear (qMin / αMin) (qMax / αMax) qMin qMax x := rfl

/-- At the minimum input flow `qMin / αMin`, `oneToOneCharacteristicCurve` outputs `qMin`, under
explicit positivity and nondegeneracy guards. -/
theorem oneToOneCharacteristicCurve_left {qMin qMax αMin αMax : ℝ} :
    0 < αMin → 0 < αMax → qMin / αMin < qMax / αMax →
      oneToOneCharacteristicCurve qMin qMax αMin αMax (qMin / αMin) = qMin := by
  intro _ _ hx
  exact twoPointLinear_left hx.ne

/-- At the maximum input flow `qMax / αMax`, `oneToOneCharacteristicCurve` outputs `qMax`, under
explicit positivity and nondegeneracy guards. -/
theorem oneToOneCharacteristicCurve_right {qMin qMax αMin αMax : ℝ} :
    0 < αMin → 0 < αMax → qMin / αMin < qMax / αMax →
      oneToOneCharacteristicCurve qMin qMax αMin αMax (qMax / αMax) = qMax := by
  intro _ _ hx
  exact twoPointLinear_right hx.ne

/-- Under positive scaling factors, `qMin ≤ qMax`, and `qMin / αMin < qMax / αMax`, the
one-to-one characteristic curve is globally monotone on `ℝ`. -/
theorem oneToOneCharacteristicCurve_monotone {qMin qMax αMin αMax : ℝ} :
    0 < αMin → 0 < αMax → qMin ≤ qMax → qMin / αMin < qMax / αMax →
      Monotone (oneToOneCharacteristicCurve qMin qMax αMin αMax) := by
  intro _ _ hq hx
  exact twoPointLinear_monotone hx hq

/-- Under positive scaling factors, `qMin ≤ qMax`, and `qMin / αMin < qMax / αMax`, the
one-to-one characteristic curve is monotone on `[qMin / αMin, qMax / αMax]`. -/
theorem oneToOneCharacteristicCurve_monotoneOn {qMin qMax αMin αMax : ℝ} :
    0 < αMin → 0 < αMax → qMin ≤ qMax → qMin / αMin < qMax / αMax →
      MonotoneOn (oneToOneCharacteristicCurve qMin qMax αMin αMax)
        (Icc (qMin / αMin) (qMax / αMax)) := by
  intro _ _ hq hx
  exact twoPointLinear_monotoneOn hx hq

/-- Under positive scaling factors, `qMin ≤ qMax`, and `qMin / αMin < qMax / αMax`, any input
flow in `[qMin / αMin, qMax / αMax]` maps into `[qMin, qMax]`. -/
theorem oneToOneCharacteristicCurve_mem_Icc {qMin qMax αMin αMax x : ℝ} :
    0 < αMin → 0 < αMax → qMin ≤ qMax → qMin / αMin < qMax / αMax →
      x ∈ Icc (qMin / αMin) (qMax / αMax) →
      oneToOneCharacteristicCurve qMin qMax αMin αMax x ∈ Icc qMin qMax := by
  intro _ _ hq hx hxIcc
  exact twoPointLinear_mem_Icc hx hq hxIcc

end CharacteristicCurves

/-! ### Linear conversion ratios and series contraction -/

section SeriesContraction

/-- Linear conversion mapping `x ↦ ρ * x` with constant conversion ratio `ρ`. -/
def linearConversion (ρ x : ℝ) : ℝ :=
  ρ * x

lemma linearConversion_def (ρ x : ℝ) :
    linearConversion ρ x = ρ * x := rfl

@[simp, grind =]
lemma linearConversion_apply (ρ x : ℝ) :
    linearConversion ρ x = ρ * x := rfl

/-- Linear conversion preserves nonnegativity when the conversion ratio `ρ` is nonnegative. -/
theorem linearConversion_nonneg {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) :
    0 ≤ linearConversion ρ x :=
  mul_nonneg hρ hx

/-- Linear conversion is monotone when the conversion ratio `ρ` is nonnegative. -/
theorem linearConversion_monotone {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Monotone (linearConversion ρ) := by
  intro a b hab
  exact mul_le_mul_of_nonneg_left hab hρ

/-- Series contraction `θ ∘ φ` combining two converters connected in series. -/
def composeConversion (θ φ : ℝ → ℝ) : ℝ → ℝ :=
  θ ∘ φ

lemma composeConversion_def (θ φ : ℝ → ℝ) :
    composeConversion θ φ = θ ∘ φ := rfl

@[simp, grind =]
lemma composeConversion_apply (θ φ : ℝ → ℝ) (x : ℝ) :
    composeConversion θ φ x = θ (φ x) := rfl

/-- Series contraction of two linear conversions multiplies their conversion ratios. -/
theorem composeConversion_linear (ρ₁ ρ₂ : ℝ) :
    composeConversion (linearConversion ρ₂) (linearConversion ρ₁) =
      linearConversion (ρ₂ * ρ₁) := by
  ext x
  simp only [composeConversion_apply, linearConversion_apply, mul_assoc]

/-- Series contraction of two two-point affine characteristic curves is an affine map whose slope
equals the product of the two component slopes, with `x₁ ≠ x₂` and `u₁ ≠ u₂` guarding both slope
denominators. -/
theorem composeConversion_twoPointLinear {x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : ℝ} :
    x₁ ≠ x₂ → u₁ ≠ u₂ →
      composeConversion (twoPointLinear u₁ u₂ v₁ v₂) (twoPointLinear x₁ x₂ y₁ y₂) =
        fun x ↦ twoPointLinear u₁ u₂ v₁ v₂ y₁ +
          (((v₂ - v₁) / (u₂ - u₁)) * ((y₂ - y₁) / (x₂ - x₁))) * (x - x₁) := by
  intro _ _
  ext x
  simp only [composeConversion_apply, twoPointLinear_def]
  ring

/-- Series contraction of two two-point affine characteristic curves agrees with a single two-point
characteristic curve over `[x₁, x₂]` with mapped endpoints `ϑ y₁` and `ϑ y₂`. -/
theorem composeConversion_twoPointLinear_eq {x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : ℝ} (hx : x₁ ≠ x₂) :
    u₁ ≠ u₂ →
      composeConversion (twoPointLinear u₁ u₂ v₁ v₂) (twoPointLinear x₁ x₂ y₁ y₂) =
        twoPointLinear x₁ x₂
          (twoPointLinear u₁ u₂ v₁ v₂ y₁) (twoPointLinear u₁ u₂ v₁ v₂ y₂) := by
  intro _
  ext x
  have hxsub : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  simp only [composeConversion_apply, twoPointLinear_def]
  field_simp
  ring

/-- When the intermediate range `[y₁, y₂]` matches the second converter's source interval, series
contraction simplifies to the direct two-point curve from `[x₁, x₂]` to `[v₁, v₂]`. -/
theorem composeConversion_twoPointLinear_matched {x₁ x₂ y₁ y₂ v₁ v₂ : ℝ}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    composeConversion (twoPointLinear y₁ y₂ v₁ v₂) (twoPointLinear x₁ x₂ y₁ y₂) =
      twoPointLinear x₁ x₂ v₁ v₂ := by
  rw [composeConversion_twoPointLinear_eq hx hy, twoPointLinear_left hy, twoPointLinear_right hy]

/-- Series contraction preserves global monotonicity. -/
theorem composeConversion_monotone {θ φ : ℝ → ℝ} (hθ : Monotone θ) (hφ : Monotone φ) :
    Monotone (composeConversion θ φ) :=
  hθ.comp hφ

/-- Series contraction preserves monotonicity on a domain `s` mapped into `t`. -/
theorem composeConversion_monotoneOn {θ φ : ℝ → ℝ} {s t : Set ℝ}
    (hθ : MonotoneOn θ t) (hφ : MonotoneOn φ s) (hst : MapsTo φ s t) :
    MonotoneOn (composeConversion θ φ) s :=
  hθ.comp hφ hst

/-- Series contraction preserves nonnegativity of flows. -/
theorem composeConversion_nonneg {θ φ : ℝ → ℝ}
    (hθ : ∀ y, 0 ≤ y → 0 ≤ θ y) (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ composeConversion θ φ x :=
  hθ (φ x) (hφ x hx)

/-- Series contraction maps `Set.Icc a b` into `Set.Icc e f` whenever `φ` maps `Set.Icc a b`
into `Set.Icc c d` and `θ` maps `Set.Icc c d` into `Set.Icc e f`. -/
theorem composeConversion_mapsTo_Icc {θ φ : ℝ → ℝ} {a b c d e f : ℝ}
    (hφ : MapsTo φ (Icc a b) (Icc c d)) (hθ : MapsTo θ (Icc c d) (Icc e f)) :
    MapsTo (composeConversion θ φ) (Icc a b) (Icc e f) :=
  hθ.comp hφ

end SeriesContraction

/-! ### Fuel emission cost -/

section EmissionCost

/-- Emission cost `rf * xFuel * rc` induced by emission factor `rf`, certificate price `rc`, and
consumed fuel flow `xFuel`. -/
def emissionCost (rf rc xFuel : ℝ) : ℝ :=
  rf * xFuel * rc

lemma emissionCost_def (rf rc xFuel : ℝ) :
    emissionCost rf rc xFuel = rf * xFuel * rc := rfl

@[simp, grind =]
lemma emissionCost_apply (rf rc xFuel : ℝ) :
    emissionCost rf rc xFuel = rf * xFuel * rc := rfl

/-- Emission cost is nonnegative when the emission factor, certificate price, and fuel consumption
are nonnegative. -/
theorem emissionCost_nonneg {rf rc xFuel : ℝ}
    (hrf : 0 ≤ rf) (hrc : 0 ≤ rc) (hx : 0 ≤ xFuel) :
    0 ≤ emissionCost rf rc xFuel :=
  mul_nonneg (mul_nonneg hrf hx) hrc

/-- Emission cost is additive in consumed fuel flow `xFuel`. -/
theorem emissionCost_add (rf rc x₁ x₂ : ℝ) :
    emissionCost rf rc (x₁ + x₂) = emissionCost rf rc x₁ + emissionCost rf rc x₂ := by
  simp only [emissionCost_apply]
  ring

/-- Zero fuel consumption incurs zero emission cost. -/
theorem emissionCost_zero (rf rc : ℝ) :
    emissionCost rf rc 0 = 0 := by
  simp [emissionCost_apply]

/-- Emission cost is monotone in fuel consumption under nonnegative factor and price. -/
theorem emissionCost_monotone {rf rc : ℝ} (hrf : 0 ≤ rf) (hrc : 0 ≤ rc) :
    Monotone (emissionCost rf rc) := by
  intro x₁ x₂ hx
  simp only [emissionCost_apply]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hrf) hrc

end EmissionCost

/-! ### Uniform parameter sampling laws -/

section UniformSampling

/-- For any nondegenerate interval `a < b`, `TauCeti.Probability.uniformMeasure a b` is a
probability measure. -/
theorem isProbabilityMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformMeasure a b) :=
  isProbabilityMeasure_uniformMeasure hab

/-- A uniformly sampled parameter lies almost surely in `Set.Ioc a b`. -/
theorem ae_mem_Ioc {a b : ℝ} :
    ∀ᵐ x ∂(uniformMeasure a b), x ∈ Ioc a b :=
  ae_mem_Ioc_uniformMeasure

/-- On any nondegenerate interval `[a, b]` with `0 ≤ a < b`, a sample from
`TauCeti.Probability.uniformMeasure a b` is almost surely strictly positive. -/
theorem ae_pos_of_nonneg {a b : ℝ} (ha : 0 ≤ a) :
    a < b → ∀ᵐ x ∂(uniformMeasure a b), 0 < x := by
  intro _
  exact ae_mem_Ioc.mono fun _ hx ↦ lt_of_le_of_lt ha hx.1

/-- Under `0 ≤ αLo < αHi`, a scaling factor `α` drawn from
`TauCeti.Probability.uniformMeasure αLo αHi` is almost surely strictly positive, preventing
division by zero in `charCurveSource`. -/
theorem ae_pos_charCurveDenominator {αLo αHi : ℝ} (hLo : 0 ≤ αLo) (hLoHi : αLo < αHi) :
    ∀ᵐ α ∂(uniformMeasure αLo αHi), 0 < α :=
  ae_pos_of_nonneg hLo hLoHi

/-- For an independent pair `(αMin, αMax)` drawn from the product uniform law on `(αLo, αHi]`
with `0 ≤ αLo < αHi`, both scaling factors are almost surely strictly positive and belong to
`Set.Ioc αLo αHi`. -/
theorem ae_pos_charCurvePair {αLo αHi : ℝ} (hLo : 0 ≤ αLo) :
    αLo < αHi →
      ∀ᵐ p : ℝ × ℝ ∂((uniformMeasure αLo αHi).prod (uniformMeasure αLo αHi)),
        0 < p.1 ∧ 0 < p.2 ∧ p.1 ∈ Ioc αLo αHi ∧ p.2 ∈ Ioc αLo αHi := by
  intro _
  have hfst : ∀ᵐ p : ℝ × ℝ ∂((uniformMeasure αLo αHi).prod (uniformMeasure αLo αHi)),
      p.1 ∈ Ioc αLo αHi :=
    Measure.quasiMeasurePreserving_fst.ae ae_mem_Ioc
  have hsnd : ∀ᵐ p : ℝ × ℝ ∂((uniformMeasure αLo αHi).prod (uniformMeasure αLo αHi)),
      p.2 ∈ Ioc αLo αHi :=
    Measure.quasiMeasurePreserving_snd.ae ae_mem_Ioc
  filter_upwards [hfst, hsnd] with p hp1 hp2
  exact ⟨lt_of_le_of_lt hLo hp1.1, lt_of_le_of_lt hLo hp2.1, hp1, hp2⟩

/-- When `0 ≤ qMin`, `0 ≤ αLo < αHi`, and `qMin * αHi < qMax * αLo`, independent uniform
samples `(αMin, αMax)` almost surely produce a strictly ordered source interval
`qMin / αMin < qMax / αMax` and a monotone `oneToOneCharacteristicCurve`. -/
theorem ae_oneToOneCharacteristicCurve_wellFormed {qMin qMax αLo αHi : ℝ}
    (hqMin : 0 ≤ qMin) (hq : qMin ≤ qMax) (hLo : 0 ≤ αLo) (hLoHi : αLo < αHi)
    (hgap : qMin * αHi < qMax * αLo) :
    ∀ᵐ p : ℝ × ℝ ∂((uniformMeasure αLo αHi).prod (uniformMeasure αLo αHi)),
      0 < p.1 ∧ 0 < p.2 ∧ qMin / p.1 < qMax / p.2 ∧
        Monotone (oneToOneCharacteristicCurve qMin qMax p.1 p.2) := by
  filter_upwards [ae_pos_charCurvePair hLo hLoHi] with p ⟨hp1pos, hp2pos, hp1, hp2⟩
  have hqMaxPos : 0 < qMax := by
    by_contra hle
    push Not at hle
    have h1 : qMax * αLo ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hLo
    have h2 : 0 ≤ qMin * αHi := mul_nonneg hqMin (hLo.trans hLoHi.le)
    linarith
  have hcross : qMin * p.2 < qMax * p.1 := by
    calc
      qMin * p.2 ≤ qMin * αHi := mul_le_mul_of_nonneg_left hp2.2 hqMin
      _ < qMax * αLo := hgap
      _ < qMax * p.1 := mul_lt_mul_of_pos_left hp1.1 hqMaxPos
  have hsrc : qMin / p.1 < qMax / p.2 := (div_lt_div_iff₀ hp1pos hp2pos).mpr hcross
  exact ⟨hp1pos, hp2pos, hsrc, oneToOneCharacteristicCurve_monotone hp1pos hp2pos hq hsrc⟩

end UniformSampling

/-! ### Intended-domain non-degenerate witness -/

section Witness

/-- Concrete realistic component witness (`qMin = 10`, `qMax = 100`, `αMin = 0.85`,
`αMax = 0.95`) verifying nondegeneracy, endpoint values, monotonicity, and interval image. -/
theorem witness_charCurve_wellFormed :
    (charCurveSource 10 100 0.85 0.95).1 < (charCurveSource 10 100 0.85 0.95).2 ∧
      oneToOneCharacteristicCurve 10 100 0.85 0.95 (10 / 0.85) = 10 ∧
      oneToOneCharacteristicCurve 10 100 0.85 0.95 (100 / 0.95) = 100 ∧
      Monotone (oneToOneCharacteristicCurve 10 100 0.85 0.95) ∧
      oneToOneCharacteristicCurve 10 100 0.85 0.95 50 ∈ Icc (10 : ℝ) 100 := by
  have hα1 : (0 : ℝ) < 0.85 := by norm_num
  have hα2 : (0 : ℝ) < 0.95 := by norm_num
  have hq : (10 : ℝ) ≤ 100 := by norm_num
  have hcross : (10 : ℝ) * 0.95 < 100 * 0.85 := by norm_num
  have hsrc : (10 : ℝ) / 0.85 < 100 / 0.95 :=
    charCurveSource_fst_lt_snd hα1 hα2 hcross
  have hx50 : (50 : ℝ) ∈ Icc ((10 : ℝ) / 0.85) (100 / 0.95) := by
    constructor <;> norm_num
  refine ⟨hsrc, ?_, ?_, ?_, ?_⟩
  · exact oneToOneCharacteristicCurve_left hα1 hα2 hsrc
  · exact oneToOneCharacteristicCurve_right hα1 hα2 hsrc
  · exact oneToOneCharacteristicCurve_monotone hα1 hα2 hq hsrc
  · exact oneToOneCharacteristicCurve_mem_Icc hα1 hα2 hq hsrc hx50

/-- Concrete uniform sampling witness over `[0.85, 0.95]`: the sampling law is a probability
measure and almost surely produces strictly positive denominators and well-formed curves for
`qMin = 10`, `qMax = 100`. -/
theorem witness_uniformSampling_wellFormed :
    IsProbabilityMeasure (uniformMeasure (0.85 : ℝ) 0.95) ∧
      (∀ᵐ α ∂(uniformMeasure (0.85 : ℝ) 0.95), 0 < α) ∧
      (∀ᵐ p : ℝ × ℝ ∂((uniformMeasure (0.85 : ℝ) 0.95).prod (uniformMeasure 0.85 0.95)),
        0 < p.1 ∧ 0 < p.2 ∧ (10 : ℝ) / p.1 < 100 / p.2 ∧
          Monotone (oneToOneCharacteristicCurve 10 100 p.1 p.2)) := by
  have hLo : (0 : ℝ) ≤ 0.85 := by norm_num
  have hLoHi : (0.85 : ℝ) < 0.95 := by norm_num
  refine ⟨isProbabilityMeasure hLoHi, ae_pos_charCurveDenominator hLo hLoHi, ?_⟩
  exact ae_oneToOneCharacteristicCurve_wellFormed
    (by norm_num) (by norm_num) hLo hLoHi (by norm_num)

/-- Concrete series contraction and emission cost witness combining `oneToOneCharacteristicCurve`
at `(10, 100, 0.85, 0.95)` with a linear conversion ratio `0.92`, plus emission cost under
factor `0.202`, certificate price `65`, and fuel flow `50`. -/
theorem witness_seriesContraction_and_emission :
    composeConversion (linearConversion 0.92)
        (oneToOneCharacteristicCurve 10 100 0.85 0.95) (10 / 0.85) = 9.2 ∧
      Monotone (composeConversion (linearConversion 0.92)
        (oneToOneCharacteristicCurve 10 100 0.85 0.95)) ∧
      0 ≤ emissionCost 0.202 65 50 ∧
      emissionCost 0.202 65 (20 + 30) =
        emissionCost 0.202 65 20 + emissionCost 0.202 65 30 := by
  have hα1 : (0 : ℝ) < 0.85 := by norm_num
  have hα2 : (0 : ℝ) < 0.95 := by norm_num
  have hsrc : (10 : ℝ) / 0.85 < 100 / 0.95 := by norm_num
  have hmono1 : Monotone (oneToOneCharacteristicCurve 10 100 0.85 0.95) :=
    oneToOneCharacteristicCurve_monotone hα1 hα2 (by norm_num) hsrc
  have hmono2 : Monotone (linearConversion (0.92 : ℝ)) :=
    linearConversion_monotone (by norm_num)
  refine ⟨?_, composeConversion_monotone hmono2 hmono1, ?_, emissionCost_add 0.202 65 20 30⟩
  · rw [composeConversion_apply, oneToOneCharacteristicCurve_left hα1 hα2 hsrc,
      linearConversion_apply]
    norm_num
  · exact emissionCost_nonneg (by norm_num) (by norm_num) (by norm_num)

end Witness

end Papers.arxiv_2606_02195
