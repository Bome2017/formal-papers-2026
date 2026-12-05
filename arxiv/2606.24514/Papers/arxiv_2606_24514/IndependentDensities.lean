module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Dahlqvist, Mohamed Hamza Bandukara,
   Niki Omidvari, "Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic
   Decomposition", arXiv:2606.24514 (v1), https://arxiv.org/abs/2606.24514v1, DOI:
   https://doi.org/10.1007/978-3-032-35298-9_5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2606_24514.Preliminaries

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Independent Random Variable Density Formulas

This module formalizes the four analytic binary density formulas in
Section 2 (`sections/cad.tex`, lines 12–19) of *Exact Evaluation of Probabilistic Programs with
Cylindrical Algebraic Decomposition* (`arXiv:2606.24514v1`) under standard Lean axioms, and proves
that integrating each 1D formula over `(-∞, t)` coincides with the 2D joint sublevel CDF integral
`jointSublevelCdf` for `prodDensity ![f, g]`.

## Main declarations

- `Papers.arxiv_2606_24514.indepAddPdf`, `Papers.arxiv_2606_24514.indepSubPdf`,
  `Papers.arxiv_2606_24514.indepMulPdf`, `Papers.arxiv_2606_24514.indepDivPdf`: analytic
  density formulas for `X₁ + X₂`, `X₁ - X₂`, `X₁ × X₂`, and `X₁ ÷ X₂`.
- `Papers.arxiv_2606_24514.integral_Iio_indepAddPdf_eq_jointSublevelCdf`,
  `Papers.arxiv_2606_24514.integral_Iio_indepSubPdf_eq_jointSublevelCdf`,
  `Papers.arxiv_2606_24514.integral_Iio_indepMulPdf_eq_jointSublevelCdf`,
  `Papers.arxiv_2606_24514.integral_Iio_indepDivPdf_eq_jointSublevelCdf`: exact sublevel-CDF
  identities connecting all four 1D formulas to the 2D product-density sublevel integral.

## Source correspondence

- Section 2 (`\label{sec:prelim}` in `sections/cad.tex`, lines 14–19):
  `indepAddPdf`, `indepSubPdf`, `indepMulPdf`, `indepDivPdf` and their sublevel-CDF proofs.

## Formalization Notes

None.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2606_24514

/-- Probability density function of the sum `X₁ + X₂` of two independent real random variables
with densities `f₁` and `f₂`: `f_{X₁ + X₂}(t) = ∫ x, f₁(x) f₂(t - x)`. -/
noncomputable def indepAddPdf (f₁ f₂ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, f₁ x * f₂ (t - x)

/-- Explicit definitional formula for `indepAddPdf`. -/
@[simp, grind =]
theorem indepAddPdf_def (f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    indepAddPdf f₁ f₂ t = ∫ x, f₁ x * f₂ (t - x) := by rfl

/-- Probability density function of the difference `X₁ - X₂` of two independent real random
variables with densities `f₁` and `f₂`: `f_{X₁ - X₂}(t) = ∫ x, f₁(x) f₂(x - t)`. -/
noncomputable def indepSubPdf (f₁ f₂ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, f₁ x * f₂ (x - t)

/-- Explicit definitional formula for `indepSubPdf`. -/
@[simp, grind =]
theorem indepSubPdf_def (f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    indepSubPdf f₁ f₂ t = ∫ x, f₁ x * f₂ (x - t) := by rfl

/-- Probability density function of the product `X₁ × X₂` of two independent real random variables
with densities `f₁` and `f₂`: `f_{X₁ × X₂}(t) = ∫ x, |x|⁻¹ f₁(x) f₂(t / x)`. -/
noncomputable def indepMulPdf (f₁ f₂ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, |x|⁻¹ * f₁ x * f₂ (t / x)

/-- Explicit definitional formula for `indepMulPdf`. -/
@[simp, grind =]
theorem indepMulPdf_def (f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    indepMulPdf f₁ f₂ t = ∫ x, |x|⁻¹ * f₁ x * f₂ (t / x) := by rfl

/-- Probability density function of the quotient `X₁ ÷ X₂` of two independent real random variables
with densities `f₁` and `f₂`: `f_{X₁ ÷ X₂}(t) = ∫ y, |y| f₁(t y) f₂(y)`. -/
noncomputable def indepDivPdf (f₁ f₂ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y, |y| * f₁ (t * y) * f₂ y

/-- Explicit definitional formula for `indepDivPdf`. -/
@[simp, grind =]
theorem indepDivPdf_def (f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    indepDivPdf f₁ f₂ t = ∫ y, |y| * f₁ (t * y) * f₂ y := by rfl

/-- Commutativity of independent sum density convolution: `f_{X₁ + X₂} = f_{X₂ + X₁}`. -/
theorem indepAddPdf_comm (f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    indepAddPdf f₁ f₂ t = indepAddPdf f₂ f₁ t := by
  simp only [indepAddPdf_def]
  have h := integral_sub_left_eq_self (fun x ↦ f₁ x * f₂ (t - x)) volume t
  simpa [sub_sub_cancel, mul_comm] using h.symm

/-- The independent difference density `indepSubPdf f₁ f₂` is the independent sum density of `f₁`
with the reflected density `y ↦ f₂ (-y)`. -/
theorem indepSubPdf_eq_indepAddPdf_neg (f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    indepSubPdf f₁ f₂ t = indepAddPdf f₁ (fun y ↦ f₂ (-y)) t := by
  simp only [indepSubPdf_def, indepAddPdf_def, neg_sub]

private lemma jointSublevelCdf_finTwo_eq_prod (op : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    jointSublevelCdf (fun x : Fin 2 → ℝ ↦ op (x 0) (x 1)) (prodDensity ![f, g]) t =
      ∫ p in {p : ℝ × ℝ | op p.1 p.2 ≤ t}, f p.1 * g p.2 ∂(volume.prod volume) := by
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ))
      (volume : Measure (Fin 2 → ℝ)) (volume.prod volume) :=
    measurePreserving_finTwoArrow (volume : Measure ℝ)
  have hfun : (fun x : Fin 2 → ℝ ↦ prodDensity ![f, g] x) =
      (fun p : ℝ × ℝ ↦ f p.1 * g p.2) ∘ MeasurableEquiv.finTwoArrow := by
    ext x
    simp [prodDensity_def, Fin.prod_univ_two]
  have hset : {x : Fin 2 → ℝ | op (x 0) (x 1) ≤ t} =
      MeasurableEquiv.finTwoArrow ⁻¹' {p : ℝ × ℝ | op p.1 p.2 ≤ t} := by
    ext x
    rfl
  rw [jointSublevelCdf_def, hset, hfun]
  exact hmp.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
    (fun p : ℝ × ℝ ↦ f p.1 * g p.2) {p : ℝ × ℝ | op p.1 p.2 ≤ t}

private lemma setOf_lt_ae_eq_le_of_eq_null {op : ℝ → ℝ → ℝ} {t : ℝ}
    (hnull : (volume.prod volume) {p : ℝ × ℝ | op p.1 p.2 = t} = 0) :
    {p : ℝ × ℝ | op p.1 p.2 < t} =ᵐ[volume.prod volume] {p : ℝ × ℝ | op p.1 p.2 ≤ t} := by
  have hle : {p : ℝ × ℝ | op p.1 p.2 ≤ t} =
      {p : ℝ × ℝ | op p.1 p.2 < t} ∪ {p : ℝ × ℝ | op p.1 p.2 = t} := by
    ext p
    simp only [mem_ofPred_eq, mem_union, le_iff_lt_or_eq]
  rw [hle]
  exact (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hnull)).symm

private lemma ae_ne_zero_volume : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

private lemma aestronglyMeasurable_comp_div {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g (p.2 / p.1)) (volume.prod volume) := by
  obtain ⟨N, hsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hg.ae_eq_mk)
  let M : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ p.2 / p.1) ⁻¹' N
  have hMmeas : MeasurableSet M := hNmeas.preimage (measurable_snd.div measurable_fst)
  have hMzero : (volume.prod volume) M = 0 := by
    rw [Measure.prod_apply hMmeas, lintegral_eq_zero_iff (measurable_measure_prodMk_left hMmeas)]
    filter_upwards [ae_ne_zero_volume] with x hx
    have hpre : Prod.mk x ⁻¹' M = (· * x⁻¹) ⁻¹' N := by ext u; simp [M, div_eq_mul_inv]
    rw [hpre, Real.volume_preimage_mul_right (inv_ne_zero hx), hNzero, mul_zero]; rfl
  have hae_eq : (fun p : ℝ × ℝ ↦ hg.mk g (p.2 / p.1)) =ᵐ[volume.prod volume]
      (fun p : ℝ × ℝ ↦ g (p.2 / p.1)) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun p hp ↦ hsub ?_) hMzero
    simpa [ne_comm] using hp
  exact (hg.stronglyMeasurable_mk.measurable.comp
    (measurable_snd.div measurable_fst)).aestronglyMeasurable.congr hae_eq

private lemma aestronglyMeasurable_comp_mul {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f (p.1 * p.2)) (volume.prod volume) := by
  obtain ⟨N, hsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk)
  let M : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' N
  have hMmeas : MeasurableSet M := hNmeas.preimage (measurable_fst.mul measurable_snd)
  have hMzero : (volume.prod volume) M = 0 := by
    rw [Measure.prod_apply_symm hMmeas,
      lintegral_eq_zero_iff (measurable_measure_prodMk_right hMmeas)]
    filter_upwards [ae_ne_zero_volume] with y hy
    have hpre : (Prod.mk · y) ⁻¹' M = (· * y) ⁻¹' N := rfl
    rw [hpre, Real.volume_preimage_mul_right hy, hNzero, mul_zero]; rfl
  have hae_eq : (fun p : ℝ × ℝ ↦ hf.mk f (p.1 * p.2)) =ᵐ[volume.prod volume]
      (fun p : ℝ × ℝ ↦ f (p.1 * p.2)) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun p hp ↦ hsub ?_) hMzero
    simpa [ne_comm] using hp
  exact (hf.stronglyMeasurable_mk.measurable.comp
    (measurable_fst.mul measurable_snd)).aestronglyMeasurable.congr hae_eq

/-- Sublevel-CDF identity for `indepAddPdf`: for integrable `f` and `g`, integrating
`indepAddPdf f g` over `(-∞, t)` equals `jointSublevelCdf (x₀ + x₁)` for `prodDensity ![f, g]`. -/
theorem integral_Iio_indepAddPdf_eq_jointSublevelCdf {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    ∫ u in Iio t, indepAddPdf f g u =
      jointSublevelCdf (fun x : Fin 2 → ℝ ↦ x 0 + x 1) (prodDensity ![f, g]) t := by
  rw [jointSublevelCdf_finTwo_eq_prod]
  have hprod : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (volume.prod volume) :=
    hf.mul_prod hg
  have hshear : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 - p.1))
      (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_sub volume volume
  let F : ℝ × ℝ → ℝ := fun p ↦ (Iio t).indicator (fun u ↦ f p.1 * g (u - p.1)) p.2
  have hF : Integrable F (volume.prod volume) :=
    (hshear.integrable_comp_of_integrable hprod).indicator
      (measurableSet_Iio.preimage measurable_snd)
  have hleft : (∫ u, ∫ x, F (x, u)) = ∫ u in Iio t, indepAddPdf f g u := by
    rw [← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Iio t <;> simp [F, hu, indepAddPdf_def]
  have hsymm : (∫ u, ∫ x, F (x, u)) = ∫ x, ∫ u, F (x, u) :=
    (integral_prod_symm F hF).symm.trans (integral_prod F hF)
  let G : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.1 + p.2 < t}.indicator (fun p ↦ f p.1 * g p.2)
  have hmeasG : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 < t} :=
    (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).measurableSet
  have hG : Integrable G (volume.prod volume) := hprod.indicator hmeasG
  have hmid : (∫ x, ∫ u, F (x, u)) = ∫ x, ∫ y, G (x, y) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hshift : (fun u ↦ F (x, u)) = fun u ↦ G (x, u - x) := by
      ext u
      by_cases hu : u < t <;> simp [F, G, hu]
    rw [hshift]
    exact integral_sub_right_eq_self (fun y ↦ G (x, y)) x
  have hnull : (volume.prod volume) {p : ℝ × ℝ | p.1 + p.2 = t} = 0 := by
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = t} :=
      (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet
    rw [Measure.prod_apply hmeas]
    have hfib (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = t} = {t - x} := by
      ext y; simp [eq_sub_iff_add_eq']
    simp [hfib]
  rw [← hleft, hsymm, hmid, ← integral_prod G hG, integral_indicator hmeasG]
  exact setIntegral_congr_set (setOf_lt_ae_eq_le_of_eq_null hnull)

/-- Sublevel-CDF identity for `indepSubPdf`: for integrable `f` and `g`, integrating
`indepSubPdf f g` over `(-∞, t)` equals `jointSublevelCdf (x₀ - x₁)` for `prodDensity ![f, g]`. -/
theorem integral_Iio_indepSubPdf_eq_jointSublevelCdf {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    ∫ u in Iio t, indepSubPdf f g u =
      jointSublevelCdf (fun x : Fin 2 → ℝ ↦ x 0 - x 1) (prodDensity ![f, g]) t := by
  have hgneg : Integrable (fun y ↦ g (-y)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hg
  simp only [indepSubPdf_eq_indepAddPdf_neg]
  rw [integral_Iio_indepAddPdf_eq_jointSublevelCdf hf hgneg t,
    jointSublevelCdf_finTwo_eq_prod, jointSublevelCdf_finTwo_eq_prod]
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hpre : e ⁻¹' {p : ℝ × ℝ | p.1 - p.2 ≤ t} = {p : ℝ × ℝ | p.1 + p.2 ≤ t} := by
    ext ⟨x, y⟩
    change x - (-y) ≤ t ↔ x + y ≤ t
    rw [sub_neg_eq_add]
  rw [← hpre]
  exact hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
    {p : ℝ × ℝ | p.1 - p.2 ≤ t}

/-- Sublevel-CDF identity for `indepMulPdf`: for integrable `f` and `g`, integrating
`indepMulPdf f g` over `(-∞, t)` equals `jointSublevelCdf (x₀ * x₁)` for `prodDensity ![f, g]`. -/
theorem integral_Iio_indepMulPdf_eq_jointSublevelCdf {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    ∫ u in Iio t, indepMulPdf f g u =
      jointSublevelCdf (fun x : Fin 2 → ℝ ↦ x 0 * x 1) (prodDensity ![f, g]) t := by
  rw [jointSublevelCdf_finTwo_eq_prod]
  let H : ℝ × ℝ → ℝ := fun p ↦ |p.1|⁻¹ * f p.1 * g (p.2 / p.1)
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |p.1|⁻¹ * f p.1) (volume.prod volume) :=
      ((continuous_abs.measurable.inv.comp measurable_fst).aestronglyMeasurable).mul
        (hf.aestronglyMeasurable.comp_fst)
    exact h1.mul (aestronglyMeasurable_comp_div hg.aestronglyMeasurable)
  have hH_int : Integrable H (volume.prod volume) := by
    rw [integrable_prod_iff hH_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_ne_zero_volume] with x hx
      exact ((integrable_comp_div_iff g hx).mpr hg).const_mul (|x|⁻¹ * f x)
    · have hnorm : (fun x : ℝ ↦ ∫ u, ‖H (x, u)‖) =ᵐ[volume]
          fun x : ℝ ↦ ‖f x‖ * ∫ y, ‖g y‖ := by
        filter_upwards [ae_ne_zero_volume] with x hx
        have habs : |x| ≠ 0 := abs_ne_zero.mpr hx
        simp only [H, norm_mul, norm_inv, Real.norm_eq_abs, abs_abs]
        rw [integral_const_mul, Measure.integral_comp_div (fun y ↦ |g y|) x, smul_eq_mul]
        field_simp [habs]
      exact (hf.norm.mul_const (∫ y, ‖g y‖)).congr hnorm.symm
  let F : ℝ × ℝ → ℝ := fun p ↦ (Iio t).indicator (fun u ↦ H (p.1, u)) p.2
  have hF : Integrable F (volume.prod volume) :=
    hH_int.indicator (measurableSet_Iio.preimage measurable_snd)
  have hleft : (∫ u, ∫ x, F (x, u)) = ∫ u in Iio t, indepMulPdf f g u := by
    rw [← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Iio t <;> simp [F, H, hu, indepMulPdf_def]
  have hsymm : (∫ u, ∫ x, F (x, u)) = ∫ x, ∫ u, F (x, u) :=
    (integral_prod_symm F hF).symm.trans (integral_prod F hF)
  let G : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.1 * p.2 < t}.indicator (fun p ↦ f p.1 * g p.2)
  have hmeasG : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 < t} :=
    (isOpen_lt (continuous_fst.mul continuous_snd) continuous_const).measurableSet
  have hG : Integrable G (volume.prod volume) := (hf.mul_prod hg).indicator hmeasG
  have hmid : (∫ x, ∫ u, F (x, u)) = ∫ x, ∫ y, G (x, y) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_volume] with x hx
    have habs : |x| ≠ 0 := abs_ne_zero.mpr hx
    have hind : (fun u ↦ F (x, u)) =
        fun u ↦ |x|⁻¹ * ({y : ℝ | x * y < t}.indicator (fun y ↦ f x * g y) (u / x)) := by
      ext u
      have hmul : x * (u / x) = u := mul_div_cancel₀ u hx
      by_cases hu : u < t <;> simp [F, H, hu, hmul, mul_assoc]
    rw [hind, integral_const_mul,
      Measure.integral_comp_div ({y : ℝ | x * y < t}.indicator (fun y ↦ f x * g y)) x,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ habs, one_mul]
    rfl
  have hnull : (volume.prod volume) {p : ℝ × ℝ | p.1 * p.2 = t} = 0 := by
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 = t} :=
      (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).measurableSet
    rw [Measure.prod_apply hmeas, lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas)]
    filter_upwards [ae_ne_zero_volume] with x hx
    have hfib : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 * p.2 = t} = {t / x} := by
      ext y; simp [eq_div_iff_mul_eq hx, mul_comm]
    rw [hfib, Real.volume_singleton]; rfl
  rw [← hleft, hsymm, hmid, ← integral_prod G hG, integral_indicator hmeasG]
  exact setIntegral_congr_set (setOf_lt_ae_eq_le_of_eq_null hnull)

/-- Sublevel-CDF identity for `indepDivPdf`: for integrable `f` and `g`, integrating
`indepDivPdf f g` over `(-∞, t)` equals `jointSublevelCdf (x₀ / x₁)` for `prodDensity ![f, g]`. -/
theorem integral_Iio_indepDivPdf_eq_jointSublevelCdf {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    ∫ u in Iio t, indepDivPdf f g u =
      jointSublevelCdf (fun x : Fin 2 → ℝ ↦ x 0 / x 1) (prodDensity ![f, g]) t := by
  rw [jointSublevelCdf_finTwo_eq_prod]
  let H : ℝ × ℝ → ℝ := fun p ↦ |p.2| * f (p.1 * p.2) * g p.2
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |p.2| * f (p.1 * p.2)) (volume.prod volume) :=
      ((continuous_abs.measurable.comp measurable_snd).aestronglyMeasurable).mul
        (aestronglyMeasurable_comp_mul hf.aestronglyMeasurable)
    exact h1.mul hg.aestronglyMeasurable.comp_snd
  have hH_int : Integrable H (volume.prod volume) := by
    rw [integrable_prod_iff' hH_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_ne_zero_volume] with y hy
      have h1 : Integrable (fun u ↦ (|y| * g y) * f (u * y)) :=
        ((integrable_comp_mul_right_iff f hy).mpr hf).const_mul (|y| * g y)
      simpa [H, mul_assoc, mul_left_comm, mul_comm] using h1
    · have hnorm : (fun y : ℝ ↦ ∫ u, ‖H (u, y)‖) =ᵐ[volume]
          fun y : ℝ ↦ ‖g y‖ * ∫ x, ‖f x‖ := by
        filter_upwards [ae_ne_zero_volume] with y hy
        have habs : |y| ≠ 0 := abs_ne_zero.mpr hy
        have hrew : (fun u ↦ ‖H (u, y)‖) = fun u ↦ (|y| * |g y|) * |f (u * y)| := by
          ext u
          simp only [H, norm_mul, Real.norm_eq_abs, abs_abs]
          ring
        rw [hrew, integral_const_mul, Measure.integral_comp_mul_right (fun x ↦ |f x|) y,
          smul_eq_mul, abs_inv]
        simp only [Real.norm_eq_abs]
        field_simp [habs]
      exact (hg.norm.mul_const (∫ x, ‖f x‖)).congr hnorm.symm
  let F : ℝ × ℝ → ℝ := fun p ↦ (Iio t).indicator (fun u ↦ H (u, p.2)) p.1
  have hF : Integrable F (volume.prod volume) :=
    hH_int.indicator (measurableSet_Iio.preimage measurable_fst)
  have hleft : (∫ u, ∫ y, F (u, y)) = ∫ u in Iio t, indepDivPdf f g u := by
    rw [← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Iio t <;> simp [F, H, hu, indepDivPdf_def]
  have hsymm : (∫ u, ∫ y, F (u, y)) = ∫ y, ∫ u, F (u, y) :=
    (integral_prod F hF).symm.trans (integral_prod_symm F hF)
  let G : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.1 / p.2 < t}.indicator (fun p ↦ f p.1 * g p.2)
  have hmeasG : MeasurableSet {p : ℝ × ℝ | p.1 / p.2 < t} :=
    measurableSet_Iio.preimage (measurable_fst.div measurable_snd)
  have hG : Integrable G (volume.prod volume) := (hf.mul_prod hg).indicator hmeasG
  have hmid : (∫ y, ∫ u, F (u, y)) = ∫ y, ∫ x, G (x, y) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_volume] with y hy
    have habs : |y| ≠ 0 := abs_ne_zero.mpr hy
    have hind : (fun u ↦ F (u, y)) =
        fun u ↦ |y| * ({x : ℝ | x / y < t}.indicator (fun x ↦ f x * g y) (u * y)) := by
      ext u
      have hdiv : u * y / y = u := mul_div_cancel_right₀ u hy
      by_cases hu : u < t <;> simp [F, H, hu, hdiv, mul_assoc]
    rw [hind, integral_const_mul,
      Measure.integral_comp_mul_right ({x : ℝ | x / y < t}.indicator (fun x ↦ f x * g y)) y,
      smul_eq_mul, abs_inv, ← mul_assoc, mul_inv_cancel₀ habs, one_mul]
    rfl
  have hnull : (volume.prod volume) {p : ℝ × ℝ | p.1 / p.2 = t} = 0 := by
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 / p.2 = t} :=
      (measurableSet_singleton t).preimage (measurable_fst.div measurable_snd)
    rw [Measure.prod_apply_symm hmeas,
      lintegral_eq_zero_iff (measurable_measure_prodMk_right hmeas)]
    filter_upwards [ae_ne_zero_volume] with y hy
    have hfib : (Prod.mk · y) ⁻¹' {p : ℝ × ℝ | p.1 / p.2 = t} = {t * y} := by
      ext x; simp [div_eq_iff hy]
    rw [hfib, Real.volume_singleton]; rfl
  rw [← hleft, hsymm, hmid, ← integral_prod_symm G hG, integral_indicator hmeasG]
  exact setIntegral_congr_set (setOf_lt_ae_eq_le_of_eq_null hnull)

end Papers.arxiv_2606_24514
