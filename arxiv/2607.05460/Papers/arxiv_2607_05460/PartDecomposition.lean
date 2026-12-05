module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Whitmeyer, "By Law, Every Zero-Mean
   Risk Is the Difference of Two Equally Distributed Risks", arXiv:2607.05460 (v1),
   https://arxiv.org/abs/2607.05460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Positive and Negative Part Decomposition of Zero-Mean Laws

Given a Borel probability measure $\mu$ on $\mathbb{R}$, we formalize the positive and reflected
negative part measures $\mu_+ = \mu|_{(0, \infty)}$ and
$\mu_- = (-\mathrm{id})_\#(\mu|_{(-\infty, 0)})$, the decomposition
$\mu = \mu(\{0\}) \delta_0 + \mu_+ + (-\mathrm{id})_\# \mu_-$, and the moment balance identity
$a = \int_0^\infty x \, \mu_+(dx) = \int_0^\infty y \, \mu_-(dy)$ when $\mu$ is integrable and
mean zero.

## Main declarations

- `Papers.«arxiv-2607.05460».posPartMeasure`: $\mu_+ = \mu|_{(0, \infty)}$.
- `Papers.«arxiv-2607.05460».negPartMeasure`: $\mu_- = (-\mathrm{id})_\#(\mu|_{(-\infty, 0)})$.
- `Papers.«arxiv-2607.05460».measure_eq_dirac_zero_add_posPart_add_map_neg_negPart`: measure
  decomposition $\mu = \mu(\{0\}) \delta_0 + \mu_+ + (-\mathrm{id})_\# \mu_-$.
- `Papers.«arxiv-2607.05460».posFirstMoment`: $a = \int x \, d\mu_+$.
- `Papers.«arxiv-2607.05460».posFirstMoment_eq_integral_negPartMeasure`: equality
  $\int x \, d\mu_+ = \int y \, d\mu_-$ for integrable mean-zero $\mu$.
- `Papers.«arxiv-2607.05460».eq_dirac_zero_of_posFirstMoment_eq_zero`: if $a = 0$ for an
  integrable mean-zero probability measure $\mu$, then $\mu = \delta_0$.

## Source correspondence

- `zeromeanrisks.tex`, lines 41–56 (`arXiv:2607.05460v1`):
  definitions of $p_0, \mu_+, \mu_-$, the equality $a = \int_0^\infty x\,\mu_+(dx) =
  \int_0^\infty y\,\mu_-(dy)$, and the decomposition $\mu = p_0\delta_0 + \mu_+ +
  (-\mathrm{id})_\#\mu_-$.
-/

public section

namespace Papers.arxiv_2607_05460

open MeasureTheory Set
open scoped ENNReal

/-- Positive-part restriction $\mu_+ = \mu|_{(0, \infty)}$ of a Borel measure $\mu$ on
$\mathbb{R}$. -/
noncomputable def posPartMeasure (μ : Measure ℝ) : Measure ℝ :=
  μ.restrict (Ioi 0)

theorem posPartMeasure_def (μ : Measure ℝ) : posPartMeasure μ = μ.restrict (Ioi 0) :=
  (rfl)

@[simp]
theorem posPartMeasure_apply (μ : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    posPartMeasure μ s = μ (s ∩ Ioi 0) := by
  rw [posPartMeasure_def, Measure.restrict_apply hs]

/-- Reflected negative-part measure $\mu_- = (-\mathrm{id})_\#(\mu|_{(-\infty, 0)})$, supported on
$(0, \infty)$. -/
noncomputable def negPartMeasure (μ : Measure ℝ) : Measure ℝ :=
  (μ.restrict (Iio 0)).map Neg.neg

theorem negPartMeasure_def (μ : Measure ℝ) :
    negPartMeasure μ = (μ.restrict (Iio 0)).map Neg.neg :=
  (rfl)

@[simp]
theorem negPartMeasure_apply (μ : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    negPartMeasure μ s = μ ((Neg.neg ⁻¹' s) ∩ Iio 0) := by
  rw [negPartMeasure_def, Measure.map_apply measurable_neg hs,
    Measure.restrict_apply (measurable_neg hs)]

instance instIsFiniteMeasure_posPartMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (posPartMeasure μ) := by
  rw [posPartMeasure_def]
  infer_instance

instance instIsFiniteMeasure_negPartMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (negPartMeasure μ) := by
  rw [negPartMeasure_def]
  exact Measure.isFiniteMeasure_map (μ.restrict (Iio 0)) Neg.neg

/-- Positive-part measure vanishes outside $(0, \infty)$. -/
theorem posPartMeasure_Iic_zero (μ : Measure ℝ) : posPartMeasure μ (Iic 0) = 0 := by
  rw [posPartMeasure_apply μ measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty]

/-- Reflected negative-part measure vanishes outside $(0, \infty)$. -/
theorem negPartMeasure_Iic_zero (μ : Measure ℝ) : negPartMeasure μ (Iic 0) = 0 := by
  rw [negPartMeasure_apply μ measurableSet_Iic]
  have h_empty : Neg.neg ⁻¹' Iic (0 : ℝ) ∩ Iio 0 = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_Iic, Left.neg_nonpos_iff, mem_Iio,
      mem_empty_iff_false, iff_false, not_and]
    intro hz1 hz2
    linarith
  rw [h_empty, measure_empty]

/-- Pushforward of $\mu_-$ under negation recovers $\mu|_{(-\infty, 0)}$. -/
theorem map_neg_negPartMeasure (μ : Measure ℝ) :
    (negPartMeasure μ).map Neg.neg = μ.restrict (Iio 0) := by
  rw [negPartMeasure_def, Measure.map_map measurable_neg measurable_neg]
  have hneg : (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id := by
    ext x
    simp
  rw [hneg, Measure.map_id]

/-- Decomposition $\mu = \mu(\{0\}) \delta_0 + \mu_+ + (-\mathrm{id})_\# \mu_-$ of any Borel measure
on $\mathbb{R}$ into its atom at $0$, positive part, and negative part. -/
theorem measure_eq_dirac_zero_add_posPart_add_map_neg_negPart (μ : Measure ℝ) :
    μ ({0} : Set ℝ) • Measure.dirac 0 + posPartMeasure μ + (negPartMeasure μ).map Neg.neg = μ := by
  rw [map_neg_negPartMeasure, posPartMeasure_def]
  ext s hs
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ hs, Measure.restrict_apply hs,
    smul_eq_mul]
  have h0 : μ ({0} : Set ℝ) * Set.indicator s 1 0 = μ (s ∩ {0}) := by
    by_cases h0s : (0 : ℝ) ∈ s
    · have hs0 : s ∩ ({0} : Set ℝ) = {0} := by
        ext z
        simp [h0s]
      rw [hs0]
      simp [h0s]
    · have hs0 : s ∩ ({0} : Set ℝ) = ∅ := by
        ext z
        simp [h0s]
      rw [hs0]
      simp [h0s]
  rw [h0]
  have hdisj1 : Disjoint (s ∩ ({0} : Set ℝ)) (s ∩ Ioi 0) :=
    Disjoint.mono inf_le_right inf_le_right (by simp [Set.disjoint_singleton_left])
  have hdisj2 : Disjoint ((s ∩ ({0} : Set ℝ)) ∪ (s ∩ Ioi 0)) (s ∩ Iio 0) := by
    rw [Set.disjoint_iff]
    rintro z ⟨hz1 | hz2, hz3⟩
    · simp only [mem_inter_iff, mem_singleton_iff, mem_Iio] at hz1 hz3
      linarith [hz1.2, hz3.2]
    · simp only [mem_inter_iff, mem_Ioi, mem_Iio] at hz2 hz3
      linarith [hz2.2, hz3.2]
  rw [← measure_union hdisj1 (hs.inter measurableSet_Ioi),
    ← measure_union hdisj2 (hs.inter measurableSet_Iio)]
  congr 1
  ext z
  simp only [mem_union, mem_inter_iff, mem_singleton_iff, mem_Ioi, mem_Iio]
  constructor
  · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
  · intro hz
    rcases lt_trichotomy z 0 with hlt | rfl | hgt
    · exact Or.inr ⟨hz, hlt⟩
    · exact Or.inl (Or.inl ⟨hz, rfl⟩)
    · exact Or.inl (Or.inr ⟨hz, hgt⟩)

/-- Common positive first moment $a = \int_{(0, \infty)} x \, \mu_+(dx)$. -/
noncomputable def posFirstMoment (μ : Measure ℝ) : ℝ :=
  ∫ x, x ∂posPartMeasure μ

theorem posFirstMoment_def (μ : Measure ℝ) : posFirstMoment μ = ∫ x, x ∂posPartMeasure μ :=
  (rfl)

/-- Integrability of the identity on $\mu_+$ follows from integrability on $\mu$. -/
theorem integrable_id_posPartMeasure {μ : Measure ℝ} (h_int : Integrable id μ) :
    Integrable id (posPartMeasure μ) := by
  rw [posPartMeasure_def]
  exact h_int.restrict

/-- Integrability of the identity on $\mu_-$ follows from integrability on $\mu$. -/
theorem integrable_id_negPartMeasure {μ : Measure ℝ} (h_int : Integrable id μ) :
    Integrable id (negPartMeasure μ) := by
  rw [negPartMeasure_def,
    integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable]
  exact h_int.restrict.neg

/-- Almost everywhere under $\mu_+$, points are strictly positive. -/
theorem ae_pos_posPartMeasure (μ : Measure ℝ) : ∀ᵐ x ∂posPartMeasure μ, 0 < x := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ 0 < x} = Iic 0 := by
    ext x
    simp
  rw [hsub]
  exact posPartMeasure_Iic_zero μ

/-- Almost everywhere under $\mu_-$, points are strictly positive. -/
theorem ae_pos_negPartMeasure (μ : Measure ℝ) : ∀ᵐ y ∂negPartMeasure μ, 0 < y := by
  rw [ae_iff]
  have hsub : {y : ℝ | ¬ 0 < y} = Iic 0 := by
    ext y
    simp
  rw [hsub]
  exact negPartMeasure_Iic_zero μ

/-- Integrating over $(0, \infty)$ against $\mu_+$ equals integrating over $\mathbb{R}$ against
$\mu_+$. -/
theorem setIntegral_Ioi_posPartMeasure (μ : Measure ℝ) (g : ℝ → ℝ) :
    ∫ x in Ioi 0, g x ∂posPartMeasure μ = ∫ x, g x ∂posPartMeasure μ := by
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_posPartMeasure μ] with x hx
  exact indicator_of_mem hx g

/-- Integrating over $(0, \infty)$ against $\mu_-$ equals integrating over $\mathbb{R}$ against
$\mu_-$. -/
theorem setIntegral_Ioi_negPartMeasure (μ : Measure ℝ) (g : ℝ → ℝ) :
    ∫ y in Ioi 0, g y ∂negPartMeasure μ = ∫ y, g y ∂negPartMeasure μ := by
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_negPartMeasure μ] with y hy
  exact indicator_of_mem hy g

/-- Nonnegativity $0 \le a$ of the positive first moment. -/
theorem posFirstMoment_nonneg (μ : Measure ℝ) : 0 ≤ posFirstMoment μ := by
  rw [posFirstMoment_def]
  exact integral_nonneg_of_ae ((ae_pos_posPartMeasure μ).mono fun _ hx ↦ hx.le)

/-- For an integrable mean-zero measure $\mu$, the positive and reflected negative first moments
coincide: $a = \int x \, \mu_+(dx) = \int y \, \mu_-(dy)$. -/
theorem posFirstMoment_eq_integral_negPartMeasure {μ : Measure ℝ} (h_int : Integrable id μ)
    (h_zero : ∫ z, z ∂μ = 0) :
    posFirstMoment μ = ∫ y, y ∂negPartMeasure μ := by
  rw [posFirstMoment_def, posPartMeasure_def, negPartMeasure_def]
  change (∫ x in Ioi (0 : ℝ), x ∂μ) = ∫ y : ℝ, id y ∂(μ.restrict (Iio 0)).map Neg.neg
  rw [integral_map measurable_neg.aemeasurable aestronglyMeasurable_id]
  have hdecomp :
      ∫ z, z ∂μ =
        (∫ z in ({0} : Set ℝ), z ∂μ) + (∫ z in Ioi 0, z ∂μ) + (∫ z in Iio 0, z ∂μ) := by
    have huniv : (univ : Set ℝ) = ({0} : Set ℝ) ∪ Ioi 0 ∪ Iio 0 := by
      ext z
      simp only [mem_univ, mem_union, mem_singleton_iff, mem_Ioi, mem_Iio, true_iff]
      rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · exact Or.inr hlt
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hgt)
    have hdisj1 : Disjoint ({0} : Set ℝ) (Ioi (0 : ℝ)) := by simp [Set.disjoint_singleton_left]
    have hdisj2 : Disjoint (({0} : Set ℝ) ∪ Ioi 0) (Iio (0 : ℝ)) := by
      rw [Set.disjoint_iff]
      rintro z ⟨rfl | hz1, hz2⟩ <;> simp only [mem_Ioi, mem_Iio] at * <;> linarith
    have h_int' : Integrable (fun z : ℝ ↦ z) μ := h_int
    rw [← setIntegral_univ, huniv,
      setIntegral_union hdisj2 measurableSet_Iio h_int'.integrableOn h_int'.integrableOn,
      setIntegral_union hdisj1 measurableSet_Ioi h_int'.integrableOn h_int'.integrableOn]
  have hzero_set : ∫ z in ({0} : Set ℝ), z ∂μ = 0 := by
    have h_ae : (fun z : ℝ ↦ z) =ᵐ[μ.restrict ({0} : Set ℝ)] fun _ ↦ (0 : ℝ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_singleton 0)]
      exact Filter.Eventually.of_forall fun z hz ↦ hz
    rw [integral_congr_ae h_ae, integral_const, smul_zero]
  have hneg_int : ∫ x in Iio (0 : ℝ), -x ∂μ = -(∫ x in Iio (0 : ℝ), x ∂μ) :=
    integral_neg (f := fun x : ℝ ↦ x)
  change (∫ x in Ioi (0 : ℝ), x ∂μ) = ∫ x in Iio (0 : ℝ), -x ∂μ
  linarith

/-- If an integrable mean-zero measure has $a = 0$, both $\mu_+$ and $\mu_-$ are the zero measure,
so $\mu$ is concentrated at $0$. -/
theorem posPartMeasure_eq_zero_of_posFirstMoment_eq_zero {μ : Measure ℝ} (h_int : Integrable id μ)
    (ha : posFirstMoment μ = 0) :
    posPartMeasure μ = 0 := by
  rw [posFirstMoment_def] at ha
  have h_ae_nonneg : 0 ≤ᵐ[posPartMeasure μ] (fun x : ℝ ↦ x) :=
    (ae_pos_posPartMeasure μ).mono fun _ hx ↦ hx.le
  have h_ae_zero : (fun x : ℝ ↦ x) =ᵐ[posPartMeasure μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae h_ae_nonneg (integrable_id_posPartMeasure h_int)).mp ha
  have huniv : posPartMeasure μ univ = 0 := by
    have h1 : posPartMeasure μ {x : ℝ | x ≠ 0} = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at h_ae_zero
      exact h_ae_zero
    have h2 : posPartMeasure μ ({0} : Set ℝ) = 0 :=
      measure_mono_null (singleton_subset_iff.mpr (le_refl (0 : ℝ))) (posPartMeasure_Iic_zero μ)
    have huniv_eq : (univ : Set ℝ) = {x : ℝ | x ≠ 0} ∪ {0} := by
      ext x
      by_cases hx : x = 0 <;> simp [hx]
    rw [huniv_eq]
    exact measure_union_null h1 h2
  exact Measure.measure_univ_eq_zero.mp huniv

/-- If an integrable mean-zero measure has $a = 0$, the reflected negative-part measure $\mu_-$
also vanishes. -/
theorem negPartMeasure_eq_zero_of_posFirstMoment_eq_zero {μ : Measure ℝ} (h_int : Integrable id μ)
    (h_zero : ∫ z, z ∂μ = 0) (ha : posFirstMoment μ = 0) :
    negPartMeasure μ = 0 := by
  have ha_neg : ∫ y, y ∂negPartMeasure μ = 0 := by
    rw [← posFirstMoment_eq_integral_negPartMeasure h_int h_zero]
    exact ha
  have h_ae_nonneg : 0 ≤ᵐ[negPartMeasure μ] (fun y : ℝ ↦ y) :=
    (ae_pos_negPartMeasure μ).mono fun _ hy ↦ hy.le
  have h_ae_zero : (fun y : ℝ ↦ y) =ᵐ[negPartMeasure μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae h_ae_nonneg (integrable_id_negPartMeasure h_int)).mp ha_neg
  have huniv : negPartMeasure μ univ = 0 := by
    have h1 : negPartMeasure μ {y : ℝ | y ≠ 0} = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at h_ae_zero
      exact h_ae_zero
    have h2 : negPartMeasure μ ({0} : Set ℝ) = 0 :=
      measure_mono_null (singleton_subset_iff.mpr (le_refl (0 : ℝ))) (negPartMeasure_Iic_zero μ)
    have huniv_eq : (univ : Set ℝ) = {y : ℝ | y ≠ 0} ∪ {0} := by
      ext y
      by_cases hy : y = 0 <;> simp [hy]
    rw [huniv_eq]
    exact measure_union_null h1 h2
  exact Measure.measure_univ_eq_zero.mp huniv

/-- If an integrable mean-zero probability measure has $a = 0$, then $\mu = \delta_0$. -/
theorem eq_dirac_zero_of_posFirstMoment_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_int : Integrable id μ) (h_zero : ∫ z, z ∂μ = 0) (ha : posFirstMoment μ = 0) :
    μ = Measure.dirac 0 := by
  have hpos := posPartMeasure_eq_zero_of_posFirstMoment_eq_zero h_int ha
  have hneg := negPartMeasure_eq_zero_of_posFirstMoment_eq_zero h_int h_zero ha
  have hdecomp := measure_eq_dirac_zero_add_posPart_add_map_neg_negPart μ
  rw [hpos, hneg, Measure.map_zero, add_zero, add_zero] at hdecomp
  have hp0 : μ ({0} : Set ℝ) = 1 := by
    have huniv := congr_arg (fun m : Measure ℝ ↦ m univ) hdecomp
    simpa [smul_apply] using huniv
  rw [← hdecomp, hp0, one_smul]

end Papers.arxiv_2607_05460
