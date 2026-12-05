module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "The derived set of multiple
   star polylogarithms", arXiv:2609.03653, https://arxiv.org/abs/2609.03653. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03653.CubeIntegral
public import Papers.arxiv_2609_03653.StieltjesClass

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 3: Moment Densities, Hausdorff–Stieltjes Representation, and Boundary Values

Formalizes Section 3 of Jiangtao Li's *The derived set of multiple star polylogarithms*
(`arXiv:2609.03653`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Regularity (`ContinuousOn`), strict positivity, `IntegrableOn` on `(0, 1)`, and Tonelli moment
  identities (`\eqref{Mmoment}`, `\eqref{Cmoment}`) for `MOp`, `COp`, and `sigmaDensity k`.
* Proposition `momentdensity` (`\eqref{momentrepresentation}`, `\eqref{StieltjesH}`): moment
  identity `coeffA_eq_integral_sigmaDensity`, unit mass `integral_sigmaDensity_eq_one`, Borel
  probability measure `sigmaMeasure k` on `unitInterval`, `TauCeti.RepresentsHausdorffMoment`,
  `TauCeti.IsCompletelyMonotoneSeq (coeffA k)`, `finH_eq_unitStieltjesTransform`,
  `finH_eq_integral_sigmaDensity`, and `inStieltjesT_finH`.
* Corollary `boundaryvalues`: `StrictAnti (coeffA k)`, `Tendsto (coeffA k) atTop (𝓝 0)`, and
  convergence of `partialStarSum k z` to `finH k z` and the Stieltjes integral on `S¹ \ {1}`.

## Source correspondence

Corresponds to Section 3 (`\eqref{MCdef}`–`\eqref{Cmoment}`, `\eqref{sigmadef}`, Proposition
`momentdensity`, `\eqref{momentrepresentation}`–`\eqref{ArecC}`, Corollary `boundaryvalues`) of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped unitInterval BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_03653

/-! ### 1. Regularity, Positivity, Integrability, and Moment Identities for `MOp` and `COp` -/

section Operators

private lemma integrableOn_div_id_Ioo {u : ℝ → ℝ} (hu_int : IntegrableOn u (Ioo 0 1) volume)
    {a : ℝ} (ha0 : 0 < a) : IntegrableOn (fun v ↦ u v / v) (Ioo a 1) volume := by
  have hc : ContinuousOn (fun v : ℝ ↦ v⁻¹) (Ioo a 1) :=
    ContinuousOn.inv₀ continuousOn_id fun v hv ↦ (ha0.trans hv.1).ne'
  have hb : ∀ᵐ (v : ℝ) ∂(volume.restrict (Ioo a 1)), ‖v⁻¹‖ ≤ a⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (ha0.trans hv.1).le)]; exact inv_anti₀ ha0 hv.1.le
  exact ((hu_int.mono_set (Ioo_subset_Ioo_left ha0.le)).bdd_mul
    (hc.aestronglyMeasurable measurableSet_Ioo) hb).congr
    (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm)

private lemma integrableOn_div_one_sub_Ioc {u : ℝ → ℝ} (hu_int : IntegrableOn u (Ioo 0 1) volume)
    {b : ℝ} (hb1 : b < 1) : IntegrableOn (fun v ↦ u v / (1 - v)) (Ioc 0 b) volume := by
  have hsub : Ioc (0 : ℝ) b ⊆ Ioo 0 1 := fun _ hv ↦ ⟨hv.1, hv.2.trans_lt hb1⟩
  have hc : ContinuousOn (fun v : ℝ ↦ (1 - v)⁻¹) (Ioc 0 b) :=
    ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun v hv ↦
      sub_ne_zero.mpr (hv.2.trans_lt hb1).ne'
  have hb : ∀ᵐ (v : ℝ) ∂(volume.restrict (Ioc 0 b)), ‖(1 - v)⁻¹‖ ≤ (1 - b)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr (hv.2.trans_lt hb1)).le)]
    exact inv_anti₀ (sub_pos.mpr hb1) (sub_le_sub_left hv.2 1)
  exact ((hu_int.mono_set hsub).bdd_mul (hc.aestronglyMeasurable measurableSet_Ioc) hb).congr
    (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm)

/-- If `u` is integrable on `(0, 1)`, then `MOp u` is continuous on `(0, 1)`. -/
theorem MOp_continuousOn {u : ℝ → ℝ} (hu_int : IntegrableOn u (Ioo 0 1) volume) :
    ContinuousOn (MOp u) (Ioo 0 1) := by
  intro t₀ ht₀
  have ha1 : t₀ / 2 ≤ 1 := by linarith [ht₀.1, ht₀.2]
  have hint : IntervalIntegrable (fun v ↦ u v / v) volume (t₀ / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).mpr
      ((integrableOn_div_id_Ioo hu_int (half_pos ht₀.1)).congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hprim : ContinuousOn (fun t ↦ ∫ v in (t₀ / 2)..t, u v / v) (Icc (t₀ / 2) 1) := by
    simpa only [Set.uIcc_of_le ha1] using
      intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hcont : ContinuousAt (fun t ↦ (∫ v in (t₀ / 2)..1, u v / v) -
      ∫ v in (t₀ / 2)..t, u v / v) t₀ :=
    continuousAt_const.sub (hprim.continuousAt (Icc_mem_nhds (by linarith [ht₀.1]) ht₀.2))
  have hev : (fun t ↦ (∫ v in (t₀ / 2)..1, u v / v) - ∫ v in (t₀ / 2)..t, u v / v) =ᶠ[𝓝 t₀]
      MOp u := by
    refine Filter.eventually_of_mem
      ((isOpen_Ioo (a := t₀ / 2) (b := 1)).mem_nhds ⟨by linarith [ht₀.1], ht₀.2⟩) fun t ht ↦ ?_
    have hm : t ∈ Set.uIcc (t₀ / 2) 1 := by rw [Set.uIcc_of_le ha1]; exact ⟨ht.1.le, ht.2.le⟩
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc_left hm))
      (hint.mono_set (Set.uIcc_subset_uIcc_right hm))
    dsimp only; rw [MOp_def, ← intervalIntegral.integral_of_le ht.2.le]; linarith
  exact (hcont.congr hev).continuousWithinAt

/-- If `u` is integrable on `(0, 1)`, then `COp u` is continuous on `(0, 1)`. -/
theorem COp_continuousOn {u : ℝ → ℝ} (hu_int : IntegrableOn u (Ioo 0 1) volume) :
    ContinuousOn (COp u) (Ioo 0 1) := by
  intro t₀ ht₀
  have hb1 : (t₀ + 1) / 2 < 1 := by linarith [ht₀.2]
  have hb0 : (0 : ℝ) ≤ (t₀ + 1) / 2 := by linarith [ht₀.1]
  have hint : IntervalIntegrable (fun v ↦ u v / (1 - v)) volume 0 ((t₀ + 1) / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb0).mpr
      (integrableOn_div_one_sub_Ioc hu_int hb1)
  have hprim : ContinuousOn (fun t ↦ ∫ v in (0 : ℝ)..t, u v / (1 - v)) (Icc 0 ((t₀ + 1) / 2)) := by
    simpa only [Set.uIcc_of_le hb0] using
      intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hev : (fun t ↦ ∫ v in (0 : ℝ)..t, u v / (1 - v)) =ᶠ[𝓝 t₀] COp u :=
    Filter.eventually_of_mem
      ((isOpen_Ioo (a := (0 : ℝ)) (b := (t₀ + 1) / 2)).mem_nhds ⟨ht₀.1, by linarith [ht₀.2]⟩)
      fun t ht ↦ by dsimp only; rw [COp_def, intervalIntegral.integral_of_le ht.1.le]
  exact ((hprim.continuousAt
    (Icc_mem_nhds ht₀.1 (by linarith [ht₀.2]))).congr hev).continuousWithinAt

private lemma setIntegral_Ioo_pos_of_posOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_pos : ∀ t ∈ Ioo a b, 0 < f t) (hf_int : IntegrableOn f (Ioo a b) volume) :
    0 < ∫ t in Ioo a b, f t := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (hf_pos t ht).le) hf_int).mpr ?_
  exact lt_of_lt_of_le (by simp [hab]) (measure_mono (fun t ht ↦ ⟨(hf_pos t ht).ne', ht⟩ :
    Ioo a b ⊆ Function.support f ∩ Ioo a b))

/-- If `u` is strictly positive and integrable on `(0, 1)`, then `MOp u` is strictly positive on
`(0, 1)`. -/
theorem MOp_pos {u : ℝ → ℝ} (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t)
    (hu_int : IntegrableOn u (Ioo 0 1) volume) : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < MOp u t := fun t ht ↦ by
  rw [MOp_def, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_Ioo_pos_of_posOn ht.2
    (fun v hv ↦ div_pos (hu_pos v ⟨ht.1.trans hv.1, hv.2⟩) (ht.1.trans hv.1))
    (integrableOn_div_id_Ioo hu_int ht.1)

/-- If `u` is strictly positive and integrable on `(0, 1)`, then `COp u` is strictly positive on
`(0, 1)`. -/
theorem COp_pos {u : ℝ → ℝ} (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t)
    (hu_int : IntegrableOn u (Ioo 0 1) volume) : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < COp u t := fun t ht ↦ by
  rw [COp_def, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_Ioo_pos_of_posOn ht.1
    (fun v hv ↦ div_pos (hu_pos v ⟨hv.1, hv.2.trans ht.2⟩) (sub_pos.mpr (hv.2.trans ht.2)))
    ((integrableOn_div_one_sub_Ioc hu_int ht.2).mono_set Ioo_subset_Ioc_self)

private lemma integrableOn_pow_mul {f : ℝ → ℝ} (hf_int : IntegrableOn f (Ioo (0 : ℝ) 1) volume)
    (n : ℕ) : IntegrableOn (fun t ↦ t ^ n * f t) (Ioo (0 : ℝ) 1) volume := by
  have hb : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖t ^ n‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (pow_nonneg ht.1.le n)]; exact pow_le_one₀ ht.1.le ht.2.le
  exact hf_int.bdd_mul (continuous_pow n).aestronglyMeasurable hb

private lemma integral_Ioo_pow_eq {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∫ t in Ioo a b, t ^ n = (b ^ (n + 1) - a ^ (n + 1)) / (n + 1 : ℝ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, integral_pow]

private lemma setLIntegral_ofReal_const_mul {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    {c : ℝ} (hc : 0 ≤ c) (hf : IntegrableOn f s volume)
    (hf_nn : ∀ᵐ x ∂(volume.restrict s), 0 ≤ f x) :
    ∫⁻ x in s, ENNReal.ofReal (c * f x) = ENNReal.ofReal (c * ∫ x in s, f x) := by
  have hmul : ∫⁻ x in s, ENNReal.ofReal (c * f x) =
      ENNReal.ofReal c * ∫⁻ x in s, ENNReal.ofReal (f x) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun hs fun _ _ ↦ ENNReal.ofReal_mul hc
  rw [hmul, ← ofReal_integral_eq_lintegral_ofReal hf hf_nn, ← ENNReal.ofReal_mul hc]

private lemma lintegral_Ioo_pow_mul_const {a b c : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c)
    (n : ℕ) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ n * c) =
      ENNReal.ofReal (c * ((b ^ (n + 1) - a ^ (n + 1)) / (n + 1 : ℝ))) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ n) (Ioo a b) volume :=
    (continuous_pow n).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  simp_rw [mul_comm (_ ^ n) c]
  rw [setLIntegral_ofReal_const_mul measurableSet_Ioo hc hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ pow_nonneg (ha0.trans ht.1.le) n),
    integral_Ioo_pow_eq hab n]

private lemma lintegral_Ioo_indicator_Ioi {f : ℝ → ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x in Ioo (0 : ℝ) 1, (Ioi a).indicator f x = ∫⁻ x in Ioo a 1, f x := by
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    show Ioi a ∩ Ioo (0 : ℝ) 1 = Ioo a 1 from Set.ext fun x ↦
      ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ha.trans_lt h1, h2⟩⟩]

private lemma lintegral_Ioo_indicator_Iio {f : ℝ → ℝ≥0∞} {a : ℝ} (ha : a ≤ 1) :
    ∫⁻ x in Ioo (0 : ℝ) 1, (Iio a).indicator f x = ∫⁻ x in Ioo 0 a, f x := by
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    show Iio a ∩ Ioo (0 : ℝ) 1 = Ioo 0 a from Set.ext fun x ↦
      ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le ha⟩⟩]

private lemma lintegral_Ioo_prod_split {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {g : ℝ → ℝ} (hg : AEMeasurable g (volume.restrict (Ioo (0 : ℝ) 1))) (n : ℕ)
    {lhs rhs : ℝ → ℝ≥0∞}
    (hlhs : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (∫⁻ v in Ioo (0 : ℝ) 1, S.indicator (fun p ↦ ENNReal.ofReal (p.1 ^ n * g p.2)) (t, v)) =
        lhs t)
    (hrhs : ∀ᵐ (v : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (∫⁻ t in Ioo (0 : ℝ) 1, S.indicator (fun p ↦ ENNReal.ofReal (p.1 ^ n * g p.2)) (t, v)) =
        rhs v) :
    ∫⁻ t in Ioo (0 : ℝ) 1, lhs t = ∫⁻ v in Ioo (0 : ℝ) 1, rhs v := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  let F : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦ ENNReal.ofReal (p.1 ^ n * g p.2)
  have hg_snd : AEMeasurable (fun p : ℝ × ℝ ↦ g p.2) (μ.prod μ) :=
    hg.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
  have hF : AEMeasurable F (μ.prod μ) :=
    (((continuous_fst.pow n).measurable.aemeasurable.mul hg_snd).ennreal_ofReal).indicator hS
  exact (lintegral_congr_ae hlhs).symm.trans
    ((lintegral_prod F hF).symm.trans ((lintegral_prod_symm F hF).trans (lintegral_congr_ae hrhs)))

private lemma MOp_tonelli_lintegral {u : ℝ → ℝ} (hu_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ u t)
    (hu_int : IntegrableOn u (Ioo 0 1) volume) (n : ℕ) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ n * MOp u t) =
      ENNReal.ofReal ((n + 1 : ℝ)⁻¹ * ∫ v in Ioo 0 1, v ^ n * u v) := by
  have hg : AEMeasurable (fun v ↦ u v / v) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hu_int.aestronglyMeasurable.aemeasurable.div measurable_id.aemeasurable
  have hsplit := lintegral_Ioo_prod_split (isOpen_lt continuous_fst continuous_snd).measurableSet
    hg n (lhs := fun t ↦ ENNReal.ofReal (t ^ n * MOp u t))
    (rhs := fun v ↦ ENNReal.ofReal ((n + 1 : ℝ)⁻¹ * (v ^ n * u v))) ?_ ?_
  · rw [hsplit, setLIntegral_ofReal_const_mul measurableSet_Ioo (by positivity)
      (integrableOn_pow_mul hu_int n) (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦
        mul_nonneg (pow_nonneg hv.1.le n) (hu_nn v hv))]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [show (fun v ↦ ({p : ℝ × ℝ | p.1 < p.2}).indicator
          (fun p ↦ ENNReal.ofReal (p.1 ^ n * (u p.2 / p.2))) (t, v)) =
          (Ioi t).indicator (fun v ↦ ENNReal.ofReal (t ^ n * (u v / v)))
        from funext fun v ↦ by by_cases h : t < v <;> simp [h],
      lintegral_Ioo_indicator_Ioi ht.1.le,
      setLIntegral_ofReal_const_mul measurableSet_Ioo (pow_nonneg ht.1.le n)
        (integrableOn_div_id_Ioo hu_int ht.1)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦
          div_nonneg (hu_nn v ⟨ht.1.trans hv.1, hv.2⟩) (ht.1.trans hv.1).le),
      ← integral_Ioc_eq_integral_Ioo, ← MOp_def]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hval : u v / v * ((v ^ (n + 1) - 0 ^ (n + 1)) / (n + 1 : ℝ)) =
        (n + 1 : ℝ)⁻¹ * (v ^ n * u v) := by
      have hv0 : v ≠ 0 := hv.1.ne'
      rw [zero_pow (Nat.succ_ne_zero n), sub_zero, pow_succ']; field_simp [hv0]
    rw [show (fun t ↦ ({p : ℝ × ℝ | p.1 < p.2}).indicator
          (fun p ↦ ENNReal.ofReal (p.1 ^ n * (u p.2 / p.2))) (t, v)) =
          (Iio v).indicator (fun t ↦ ENNReal.ofReal (t ^ n * (u v / v)))
        from funext fun t ↦ by by_cases h : t < v <;> simp [h],
      lintegral_Ioo_indicator_Iio hv.2.le,
      lintegral_Ioo_pow_mul_const le_rfl hv.1.le (div_nonneg (hu_nn v hv) hv.1.le) n, hval]

private lemma COp_tonelli_lintegral {u : ℝ → ℝ} (hu_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ u t)
    (hu_int : IntegrableOn u (Ioo 0 1) volume) (n : ℕ) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ n * COp u t) =
      ENNReal.ofReal ((n + 1 : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (n + 1), ∫ v in Ioo 0 1, v ^ j * u v) := by
  have hg : AEMeasurable (fun v ↦ u v / (1 - v)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hu_int.aestronglyMeasurable.aemeasurable.div (measurable_const.sub measurable_id).aemeasurable
  have hsplit := lintegral_Ioo_prod_split (isOpen_lt continuous_snd continuous_fst).measurableSet
    hg n (lhs := fun t ↦ ENNReal.ofReal (t ^ n * COp u t))
    (rhs := fun v ↦ ENNReal.ofReal ((n + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), v ^ j * u v))
    ?_ ?_
  · rw [hsplit, setLIntegral_ofReal_const_mul measurableSet_Ioo (by positivity)
        (integrable_finsetSum _ fun j _ ↦ integrableOn_pow_mul hu_int j)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hv.1.le j) (hu_nn v hv)),
      integral_finsetSum _ fun j _ ↦ integrableOn_pow_mul hu_int j]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [show (fun v ↦ ({p : ℝ × ℝ | p.2 < p.1}).indicator
          (fun p ↦ ENNReal.ofReal (p.1 ^ n * (u p.2 / (1 - p.2)))) (t, v)) =
          (Iio t).indicator (fun v ↦ ENNReal.ofReal (t ^ n * (u v / (1 - v))))
        from funext fun v ↦ by by_cases h : v < t <;> simp [h],
      lintegral_Ioo_indicator_Iio ht.2.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      setLIntegral_ofReal_const_mul measurableSet_Ioc (pow_nonneg ht.1.le n)
        (integrableOn_div_one_sub_Ioc hu_int ht.2)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦
          div_nonneg (hu_nn v ⟨hv.1, hv.2.trans_lt ht.2⟩) (sub_pos.mpr (hv.2.trans_lt ht.2)).le),
      ← COp_def]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have h1v_pos : 0 < 1 - v := sub_pos.mpr hv.2
    have hgeom : (1 - v) * ∑ j ∈ Finset.range (n + 1), v ^ j = 1 - v ^ (n + 1) := by
      linarith [geom_sum_mul v (n + 1)]
    have hval : u v / (1 - v) * ((1 ^ (n + 1) - v ^ (n + 1)) / (n + 1 : ℝ)) =
        (n + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), v ^ j * u v := by
      rw [one_pow, ← hgeom, ← Finset.sum_mul]; field_simp [h1v_pos.ne']
    rw [show (fun t ↦ ({p : ℝ × ℝ | p.2 < p.1}).indicator
          (fun p ↦ ENNReal.ofReal (p.1 ^ n * (u p.2 / (1 - p.2)))) (t, v)) =
          (Ioi v).indicator (fun t ↦ ENNReal.ofReal (t ^ n * (u v / (1 - v))))
        from funext fun t ↦ by by_cases h : v < t <;> simp [h],
      lintegral_Ioo_indicator_Ioi hv.1.le,
      lintegral_Ioo_pow_mul_const hv.1.le hv.2.le (div_nonneg (hu_nn v hv) h1v_pos.le) n, hval]

private lemma integrableOn_of_lintegral_ofReal_lt_top {f : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)))
    (hnn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f t)
    (hfin : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (f t) < ⊤) : IntegrableOn f (Ioo 0 1) volume :=
  ⟨hmeas, by
    rw [HasFiniteIntegral, lintegral_congr_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.eNorm_of_nonneg (hnn t ht))]
    exact hfin⟩

private lemma integral_Ioo_eq_of_lintegral_ofReal {f : ℝ → ℝ} {rhs : ℝ}
    (hf_int : IntegrableOn f (Ioo (0 : ℝ) 1) volume) (hf_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f t)
    (hrhs_nn : 0 ≤ rhs) (hton : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (f t) = ENNReal.ofReal rhs) :
    ∫ t in Ioo (0 : ℝ) 1, f t = rhs := by
  have hnn_ae : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 ≤ f t :=
    ae_restrict_of_forall_mem measurableSet_Ioo hf_nn
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hnn_ae] at hton
  simpa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo hf_nn),
    ENNReal.toReal_ofReal hrhs_nn] using congrArg ENNReal.toReal hton

/-- If `u` is positive and integrable on `(0, 1)`, then `MOp u` is integrable on `(0, 1)`. -/
theorem MOp_integrableOn {u : ℝ → ℝ} (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t)
    (hu_int : IntegrableOn u (Ioo 0 1) volume) : IntegrableOn (MOp u) (Ioo 0 1) volume := by
  have hton := MOp_tonelli_lintegral (fun t ht ↦ (hu_pos t ht).le) hu_int 0
  simp only [pow_zero, one_mul] at hton
  exact integrableOn_of_lintegral_ofReal_lt_top
    ((MOp_continuousOn hu_int).aestronglyMeasurable measurableSet_Ioo)
    (fun t ht ↦ (MOp_pos hu_pos hu_int t ht).le) (hton ▸ ENNReal.ofReal_lt_top)

/-- If `u` is positive and integrable on `(0, 1)`, then `COp u` is integrable on `(0, 1)`. -/
theorem COp_integrableOn {u : ℝ → ℝ} (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t)
    (hu_int : IntegrableOn u (Ioo 0 1) volume) : IntegrableOn (COp u) (Ioo 0 1) volume := by
  have hton := COp_tonelli_lintegral (fun t ht ↦ (hu_pos t ht).le) hu_int 0
  simp only [pow_zero, one_mul] at hton
  exact integrableOn_of_lintegral_ofReal_lt_top
    ((COp_continuousOn hu_int).aestronglyMeasurable measurableSet_Ioo)
    (fun t ht ↦ (COp_pos hu_pos hu_int t ht).le) (hton ▸ ENNReal.ofReal_lt_top)

/-- Equation `\eqref{Mmoment}`: for positive integrable `u` on `(0, 1)` and `n : ℕ`,
`∫ t in Ioo 0 1, t ^ n * MOp u t = (n + 1 : ℝ)⁻¹ * ∫ t in Ioo 0 1, t ^ n * u t`. -/
theorem integral_pow_mul_MOp {u : ℝ → ℝ} (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t)
    (hu_int : IntegrableOn u (Ioo 0 1) volume) (n : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ n * MOp u t =
      (n + 1 : ℝ)⁻¹ * ∫ t in Ioo (0 : ℝ) 1, t ^ n * u t :=
  integral_Ioo_eq_of_lintegral_ofReal (integrableOn_pow_mul (MOp_integrableOn hu_pos hu_int) n)
    (fun t ht ↦ mul_nonneg (pow_nonneg ht.1.le n) (MOp_pos hu_pos hu_int t ht).le)
    (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (pow_nonneg ht.1.le n) (hu_pos t ht).le))
    (MOp_tonelli_lintegral (fun t ht ↦ (hu_pos t ht).le) hu_int n)

/-- Equation `\eqref{Cmoment}`: for positive integrable `u` on `(0, 1)` and `n : ℕ`,
the `n`-th moment of `COp u` averages the first `n + 1` moments of `u`. -/
theorem integral_pow_mul_COp {u : ℝ → ℝ} (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t)
    (hu_int : IntegrableOn u (Ioo 0 1) volume) (n : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ n * COp u t =
      (n + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), ∫ t in Ioo (0 : ℝ) 1, t ^ j * u t :=
  integral_Ioo_eq_of_lintegral_ofReal (integrableOn_pow_mul (COp_integrableOn hu_pos hu_int) n)
    (fun t ht ↦ mul_nonneg (pow_nonneg ht.1.le n) (COp_pos hu_pos hu_int t ht).le)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦
        mul_nonneg (pow_nonneg ht.1.le j) (hu_pos t ht).le))
    (COp_tonelli_lintegral (fun t ht ↦ (hu_pos t ht).le) hu_int n)

/-- `MOp` preserves the total integral on `(0, 1)` (`n = 0` in `\eqref{Mmoment}`). -/
theorem integral_MOp {u : ℝ → ℝ} (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t)
    (hu_int : IntegrableOn u (Ioo 0 1) volume) :
    ∫ t in Ioo (0 : ℝ) 1, MOp u t = ∫ t in Ioo (0 : ℝ) 1, u t := by
  simpa using integral_pow_mul_MOp hu_pos hu_int 0

/-- `COp` preserves the total integral on `(0, 1)` (`n = 0` in `\eqref{Cmoment}`). -/
theorem integral_COp {u : ℝ → ℝ} (hu_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t)
    (hu_int : IntegrableOn u (Ioo 0 1) volume) :
    ∫ t in Ioo (0 : ℝ) 1, COp u t = ∫ t in Ioo (0 : ℝ) 1, u t := by
  simpa using integral_pow_mul_COp hu_pos hu_int 0

end Operators

/-! ### 2. Regularity and Positivity of `sigmaDensity k` -/

section DensityRegularity

/-- At singleton index `[1]`, the representing density `sigmaDensity [1]` is identically `1`. -/
theorem sigmaDensity_singleton_one : sigmaDensity [1] = fun _ ↦ 1 := by
  rw [sigmaDensity_singleton]; rfl

/-- Incrementing the head exponent of `[p]` applies `MOp` to `sigmaDensity [p]`. -/
theorem sigmaDensity_singleton_add_one (p : ℕ+) :
    sigmaDensity [p + 1] = MOp (sigmaDensity [p]) := by
  rw [sigmaDensity_singleton, sigmaDensity_singleton]
  have hval : ((p + 1 : ℕ+) : ℕ) - 1 = ((p : ℕ) - 1) + 1 := by
    rw [PNat.add_coe, PNat.one_coe, Nat.add_sub_cancel, Nat.sub_add_cancel p.pos]
  rw [hval, Function.iterate_succ_apply']

/-- Prepending `1` to a nonempty index `k₂ :: ks` applies `COp` to `sigmaDensity (k₂ :: ks)`. -/
theorem sigmaDensity_one_cons_cons (k₂ : ℕ+) (ks : List ℕ+) :
    sigmaDensity (1 :: k₂ :: ks) = COp (sigmaDensity (k₂ :: ks)) := by
  rw [sigmaDensity_cons_cons]; rfl

/-- Incrementing the head exponent of `p :: k₂ :: ks` applies `MOp` to
`sigmaDensity (p :: k₂ :: ks)`. -/
theorem sigmaDensity_add_one_cons_cons (p k₂ : ℕ+) (ks : List ℕ+) :
    sigmaDensity ((p + 1) :: k₂ :: ks) = MOp (sigmaDensity (p :: k₂ :: ks)) := by
  rw [sigmaDensity_cons_cons, sigmaDensity_cons_cons]
  have hval : ((p + 1 : ℕ+) : ℕ) - 1 = ((p : ℕ) - 1) + 1 := by
    rw [PNat.add_coe, PNat.one_coe, Nat.add_sub_cancel, Nat.sub_add_cancel p.pos]
  rw [hval, Function.iterate_succ_apply']

private lemma iterate_MOp_props (m : ℕ) {u : ℝ → ℝ} (hu_c : ContinuousOn u (Ioo 0 1))
    (hu_p : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < u t) (hu_i : IntegrableOn u (Ioo 0 1) volume) :
    ContinuousOn (MOp^[m] u) (Ioo 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, 0 < MOp^[m] u t) ∧
      IntegrableOn (MOp^[m] u) (Ioo 0 1) volume := by
  induction m with
  | zero => exact ⟨hu_c, hu_p, hu_i⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨MOp_continuousOn ih.2.2, MOp_pos ih.2.1 ih.2.2, MOp_integrableOn ih.2.1 ih.2.2⟩

private lemma sigmaDensity_props : ∀ {k : List ℕ+}, k ≠ [] →
    ContinuousOn (sigmaDensity k) (Ioo 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, 0 < sigmaDensity k t) ∧
      IntegrableOn (sigmaDensity k) (Ioo 0 1) volume
  | [], hk => (hk rfl).elim
  | [k₁], _ => by
    rw [sigmaDensity_singleton]
    exact iterate_MOp_props _ continuousOn_const (fun _ _ ↦ zero_lt_one)
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  | k₁ :: k₂ :: ks, _ => by
    obtain ⟨_, hp, hi⟩ := sigmaDensity_props (k := k₂ :: ks) (List.cons_ne_nil k₂ ks)
    rw [sigmaDensity_cons_cons]
    exact iterate_MOp_props _ (COp_continuousOn hi) (COp_pos hp hi) (COp_integrableOn hp hi)

/-- For every nonempty finite index `k`, `sigmaDensity k` is strictly positive on `(0, 1)`. -/
theorem sigmaDensity_pos {k : List ℕ+} (hk : k ≠ []) :
    ∀ t ∈ Ioo (0 : ℝ) 1, 0 < sigmaDensity k t := (sigmaDensity_props hk).2.1

/-- For every nonempty finite index `k`, `sigmaDensity k` is continuous on `(0, 1)`. -/
theorem sigmaDensity_continuousOn {k : List ℕ+} (hk : k ≠ []) :
    ContinuousOn (sigmaDensity k) (Ioo 0 1) := (sigmaDensity_props hk).1

/-- For every nonempty finite index `k`, `sigmaDensity k` is integrable on `(0, 1)`. -/
theorem sigmaDensity_integrableOn {k : List ℕ+} (hk : k ≠ []) :
    IntegrableOn (sigmaDensity k) (Ioo 0 1) volume := (sigmaDensity_props hk).2.2

end DensityRegularity

/-!
### 3. Proposition `\ref{momentdensity}` (`\eqref{momentrepresentation}`, `\eqref{StieltjesH}`)
-/

section PropositionMomentDensity

/-- Equation `\eqref{momentrepresentation}`: for every nonempty finite index `k` and `n : ℕ`,
`coeffA k n = ∫ t in Ioo 0 1, t ^ n * sigmaDensity k t`. -/
theorem coeffA_eq_integral_sigmaDensity : ∀ {k : List ℕ+}, k ≠ [] → ∀ n : ℕ,
    coeffA k n = ∫ t in Ioo (0 : ℝ) 1, t ^ n * sigmaDensity k t
  | [], hk, _ => (hk rfl).elim
  | [k₁], hk, n => by
    clear hk
    induction k₁ using pnat_induction generalizing n with
    | h1 =>
      rw [sigmaDensity_singleton_one, coeffA_singleton_one]
      simp [integral_Ioo_pow_eq zero_le_one n]
    | hsucc p ih =>
      rw [sigmaDensity_singleton_add_one, coeffA_cons_add_one,
        integral_pow_mul_MOp (sigmaDensity_pos (List.cons_ne_nil p []))
          (sigmaDensity_integrableOn (List.cons_ne_nil p [])) n, ← ih n, one_div]
  | k₁ :: k₂ :: ks, hk, n => by
    clear hk
    have hrec := coeffA_eq_integral_sigmaDensity (List.cons_ne_nil k₂ ks)
    induction k₁ using pnat_induction generalizing n with
    | h1 =>
      rw [sigmaDensity_one_cons_cons, coeffA_one_cons (List.cons_ne_nil k₂ ks),
        integral_pow_mul_COp (sigmaDensity_pos (List.cons_ne_nil k₂ ks))
          (sigmaDensity_integrableOn (List.cons_ne_nil k₂ ks)) n, one_div]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ hrec j
    | hsucc p ih =>
      rw [sigmaDensity_add_one_cons_cons, coeffA_cons_add_one,
        integral_pow_mul_MOp (sigmaDensity_pos (List.cons_ne_nil p (k₂ :: ks)))
          (sigmaDensity_integrableOn (List.cons_ne_nil p (k₂ :: ks))) n, ← ih n, one_div]

/-- For every nonempty finite index `k`, `sigmaDensity k` has unit total mass on `(0, 1)`. -/
theorem integral_sigmaDensity_eq_one {k : List ℕ+} (hk : k ≠ []) :
    (∫ t in Ioo (0 : ℝ) 1, sigmaDensity k t) = 1 := by
  have h0 := coeffA_eq_integral_sigmaDensity hk 0
  simp only [pow_zero, one_mul, coeffA_zero hk] at h0; exact h0.symm

/-- The Borel probability measure on `unitInterval` with density `sigmaDensity k` for `k ≠ []`
(and `0` for `k = []`). -/
def sigmaMeasure (k : List ℕ+) : Measure unitInterval :=
  if hk : k ≠ [] then
    Classical.choose (exists_probMeasure_of_density_Ioo
      (fun t ht ↦ (sigmaDensity_pos hk t ht).le) (sigmaDensity_integrableOn hk)
      (integral_sigmaDensity_eq_one hk))
  else 0

/-- Definitional unfolding lemma for `sigmaMeasure`. -/
theorem sigmaMeasure_def (k : List ℕ+) :
    sigmaMeasure k =
      if hk : k ≠ [] then
        Classical.choose (exists_probMeasure_of_density_Ioo
          (fun t ht ↦ (sigmaDensity_pos hk t ht).le) (sigmaDensity_integrableOn hk)
          (integral_sigmaDensity_eq_one hk))
      else 0 := by rw [sigmaMeasure]

private lemma sigmaMeasure_spec {k : List ℕ+} (hk : k ≠ []) :
    IsProbabilityMeasure (sigmaMeasure k) ∧
      ∀ z ∈ slitOne, Complex.unitStieltjesTransform (sigmaMeasure k) z =
        ∫ t in Ioo (0 : ℝ) 1, (sigmaDensity k t : ℂ) / (1 - (t : ℂ) * z) := by
  have hspec := Classical.choose_spec (exists_probMeasure_of_density_Ioo
    (fun t ht ↦ (sigmaDensity_pos hk t ht).le) (sigmaDensity_integrableOn hk)
    (integral_sigmaDensity_eq_one hk))
  rwa [sigmaMeasure_def, dite_eq_left hk]

/-- For every nonempty finite index `k`, `sigmaMeasure k` is a probability measure on `[0, 1]`. -/
theorem isProbabilityMeasure_sigmaMeasure {k : List ℕ+} (hk : k ≠ []) :
    IsProbabilityMeasure (sigmaMeasure k) := (sigmaMeasure_spec hk).1

/-- On `slitOne`, `Complex.unitStieltjesTransform (sigmaMeasure k)` equals the Stieltjes integral
against `sigmaDensity k`. -/
theorem unitStieltjesTransform_sigmaMeasure {k : List ℕ+} (hk : k ≠ []) {z : ℂ}
    (hz : z ∈ slitOne) :
    Complex.unitStieltjesTransform (sigmaMeasure k) z =
      ∫ t in Ioo (0 : ℝ) 1, (sigmaDensity k t : ℂ) / (1 - (t : ℂ) * z) :=
  (sigmaMeasure_spec hk).2 z hz

private lemma integrable_mul_ofReal_mul_pow {g : ℝ → ℂ}
    (hg : Integrable g (volume.restrict (Ioo (0 : ℝ) 1))) {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    Integrable (fun t : ℝ ↦ g t * ((t : ℂ) * z) ^ n) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hpow_meas : AEStronglyMeasurable (fun t : ℝ ↦ ((t : ℂ) * z) ^ n)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ ((t : ℂ) * z) ^ n).aestronglyMeasurable
  have hpow_bound : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖((t : ℂ) * z) ^ n‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact pow_le_one₀ (mul_nonneg ht.1.le (norm_nonneg z))
      ((mul_le_of_le_one_left (norm_nonneg z) ht.2.le).trans hz)
  simpa [mul_comm] using hg.bdd_mul hpow_meas hpow_bound

private lemma integral_sigmaDensity_mul_pow {k : List ℕ+} (hk : k ≠ []) (z : ℂ) (n : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, (sigmaDensity k t : ℂ) * ((t : ℂ) * z) ^ n =
      (coeffA k n : ℂ) * z ^ n := by
  have heq : (fun t : ℝ ↦ (sigmaDensity k t : ℂ) * ((t : ℂ) * z) ^ n) =
      fun t : ℝ ↦ z ^ n * (((t ^ n * sigmaDensity k t : ℝ) : ℂ)) := by
    ext t; rw [mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  rw [heq, integral_const_mul, integral_complex_ofReal, ← coeffA_eq_integral_sigmaDensity hk n,
    mul_comm]

private lemma hasSum_integral_sigmaDensity_ball {k : List ℕ+} (hk : k ≠ []) {z : ℂ}
    (hz : z ∈ unitDiscU) :
    HasSum (fun n : ℕ ↦ (coeffA k n : ℂ) * z ^ n)
      (∫ t in Ioo (0 : ℝ) 1, (sigmaDensity k t : ℂ) / (1 - (t : ℂ) * z)) := by
  have hz_norm : ‖z‖ < 1 := mem_unitDiscU_iff.mp hz
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℕ → ℝ → ℂ := fun n t ↦ (sigmaDensity k t : ℂ) * ((t : ℂ) * z) ^ n
  have hF_int (n : ℕ) : Integrable (F n) μ :=
    integrable_mul_ofReal_mul_pow (sigmaDensity_integrableOn hk).ofReal hz_norm.le n
  have hF_sum : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg z) hz_norm)
    have hbound : ∫ t : ℝ, ‖F n t‖ ∂μ ≤ ∫ t : ℝ, sigmaDensity k t * ‖z‖ ^ n ∂μ := by
      refine integral_mono_ae (hF_int n).norm ((sigmaDensity_integrableOn hk).mul_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sigmaDensity_pos hk t ht).le,
        norm_pow, Real.norm_of_nonneg ht.1.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht.1.le (norm_nonneg z))
        (mul_le_of_le_one_left (norm_nonneg z) ht.2.le) n) (sigmaDensity_pos hk t ht).le
    refine hbound.trans_eq ?_
    rw [integral_mul_const, show (∫ t : ℝ, sigmaDensity k t ∂μ) = 1 from
      integral_sigmaDensity_eq_one hk, one_mul]
  have htsum : ∫ t : ℝ, ∑' n : ℕ, F n t ∂μ =
      ∫ t in Ioo (0 : ℝ) 1, (sigmaDensity k t : ℂ) / (1 - (t : ℂ) * z) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htz : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2.le).trans_lt hz_norm
    simp only [F, tsum_mul_left, (hasSum_geometric_of_norm_lt_one htz).tsum_eq, div_eq_mul_inv]
  simpa only [F, μ, integral_sigmaDensity_mul_pow hk z, htsum] using
    hasSum_integral_of_summable_integral_norm hF_int hF_sum

/-- On `slitOne`, `finH k` coincides with the Stieltjes transform of `sigmaMeasure k`. -/
theorem finH_eq_unitStieltjesTransform {k : List ℕ+} (hk : k ≠ []) :
    ∀ z ∈ slitOne, finH k z = Complex.unitStieltjesTransform (sigmaMeasure k) z := by
  have := isProbabilityMeasure_sigmaMeasure hk
  have hdiff : DifferentiableOn ℂ (Complex.unitStieltjesTransform (sigmaMeasure k)) slitOne := by
    rw [slitOne_def]; exact Complex.differentiableOn_unitStieltjesTransform (sigmaMeasure k)
  have hball : ∀ z ∈ unitDiscU,
      Complex.unitStieltjesTransform (sigmaMeasure k) z = ∑' n : ℕ, (coeffA k n : ℂ) * z ^ n :=
    fun z hz ↦ by
      rw [unitStieltjesTransform_sigmaMeasure hk
        (halfPlaneD_subset_slitOne (unitDiscU_subset_halfPlaneD hz))]
      exact (hasSum_integral_sigmaDensity_ball hk hz).tsum_eq.symm
  exact fun z hz ↦ (eqOn_finH_of_eqOn_unitDiscU hk hdiff hball hz).symm

/-- Equation `\eqref{StieltjesH}`: on `slitOne`, `finH k z` equals the Stieltjes density
integral `∫ t in Ioo 0 1, (sigmaDensity k t : ℂ) / (1 - (t : ℂ) * z)`. -/
theorem finH_eq_integral_sigmaDensity {k : List ℕ+} (hk : k ≠ []) :
    ∀ z ∈ slitOne,
      finH k z = ∫ t in Ioo (0 : ℝ) 1, (sigmaDensity k t : ℂ) / (1 - (t : ℂ) * z) := fun z hz ↦ by
  rw [finH_eq_unitStieltjesTransform hk z hz, unitStieltjesTransform_sigmaMeasure hk hz]

/-- For every nonempty finite index `k`, `finH k` belongs to the Hausdorff–Stieltjes class
`InStieltjesT`. -/
theorem inStieltjesT_finH {k : List ℕ+} (hk : k ≠ []) : InStieltjesT (finH k) := by
  have := isProbabilityMeasure_sigmaMeasure hk
  exact (inStieltjesT_unitStieltjesTransform (sigmaMeasure k)).congr
    (finH_eq_unitStieltjesTransform hk)

/-- The measure `sigmaMeasure k` on `unitInterval` represents `coeffA k` as its Hausdorff moment
sequence. -/
theorem representsHausdorffMoment_sigmaMeasure {k : List ℕ+} (hk : k ≠ []) :
    TauCeti.RepresentsHausdorffMoment (sigmaMeasure k) (coeffA k) := by
  have := isProbabilityMeasure_sigmaMeasure hk
  refine TauCeti.representsHausdorffMoment_iff.mpr ⟨inferInstance, fun n ↦ ?_⟩
  have hpow : HasFPowerSeriesOnBall (finH k)
      (FormalMultilinearSeries.ofScalars ℂ (fun m ↦ (coeffA k m : ℂ))) 0 1 := by
    refine ⟨?_, zero_lt_one, fun {y} hy ↦ ?_⟩
    · simpa using FormalMultilinearSeries.le_radius_of_bound _ 1 (r := 1) fun m ↦ by
        rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (coeffA_nonneg k m)]
        exact coeffA_le_one k m
    · rw [zero_add]
      refine (hasSum_finH_ball hk ?_).congr_fun fun m ↦ by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      rw [mem_unitDiscU_iff, ← ENNReal.ofReal_lt_one, ofReal_norm]
      simpa [Metric.mem_eball, edist_zero_right] using hy
  have h0 : (0 : ℂ) ∈ slitOne := mem_slitOne_iff.mpr (Or.inr (by norm_num))
  have hcoeff : iteratedDeriv n (finH k) 0 / (n.factorial : ℂ) = (coeffA k n : ℂ) :=
    congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
      ((analyticOnNhd_finH_slitOne k 0 h0).hasFPowerSeriesAt.eq_formalMultilinearSeries
        ⟨1, hpow⟩)) n
  have hev : finH k =ᶠ[𝓝 (0 : ℂ)] Complex.unitStieltjesTransform (sigmaMeasure k) :=
    Filter.eventually_of_mem (isOpen_slitOne.mem_nhds h0) (finH_eq_unitStieltjesTransform hk)
  exact Complex.ofReal_inj.mp (by
    rw [← Complex.iteratedDeriv_unitStieltjesTransform_zero_div_factorial (sigmaMeasure k) n,
      ← (hev.iteratedDeriv n).eq_of_nhds, hcoeff])

/-- For every nonempty finite index `k`, the sequence `coeffA k` is completely monotone. -/
theorem isCompletelyMonotoneSeq_coeffA {k : List ℕ+} (hk : k ≠ []) :
    TauCeti.IsCompletelyMonotoneSeq (coeffA k) :=
  (representsHausdorffMoment_sigmaMeasure hk).isCompletelyMonotoneSeq

end PropositionMomentDensity

/-! ### 4. Corollary `\ref{boundaryvalues}` -/

section CorollaryBoundaryValues

/-- For every nonempty finite index `k`, the sequence `n ↦ coeffA k n` is strictly decreasing. -/
theorem strictAnti_coeffA {k : List ℕ+} (hk : k ≠ []) : StrictAnti (coeffA k) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have h1 := integrableOn_pow_mul (sigmaDensity_integrableOn hk) n
  have h2 := integrableOn_pow_mul (sigmaDensity_integrableOn hk) (n + 1)
  have hdiff : coeffA k n - coeffA k (n + 1) =
      ∫ t in Ioo (0 : ℝ) 1, t ^ n * (1 - t) * sigmaDensity k t := by
    rw [coeffA_eq_integral_sigmaDensity hk n, coeffA_eq_integral_sigmaDensity hk (n + 1),
      ← integral_sub h1 h2]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
  have hdiff_pos : 0 < coeffA k n - coeffA k (n + 1) :=
    hdiff ▸ setIntegral_Ioo_pos_of_posOn zero_lt_one
      (fun t ht ↦ mul_pos (mul_pos (pow_pos ht.1 n) (sub_pos.mpr ht.2)) (sigmaDensity_pos hk t ht))
      ((h1.sub h2).congr_fun (fun t _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioo)
  linarith

/-- For every nonempty finite index `k`, `coeffA k n` converges to `0` as `n → ∞`. -/
theorem tendsto_coeffA_zero {k : List ℕ+} (hk : k ≠ []) : Tendsto (coeffA k) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hbound : ∀ n : ℕ, ∀ᵐ (t : ℝ) ∂μ, ‖t ^ n * sigmaDensity k t‖ ≤ sigmaDensity k t := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le n) (sigmaDensity_pos hk t ht).le)]
    exact mul_le_of_le_one_left (sigmaDensity_pos hk t ht).le (pow_le_one₀ ht.1.le ht.2.le)
  have hlim : ∀ᵐ (t : ℝ) ∂μ, Tendsto (fun n : ℕ ↦ t ^ n * sigmaDensity k t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).mul_const (sigmaDensity k t)
  have hdom := tendsto_integral_of_dominated_convergence (sigmaDensity k)
    (fun n ↦ (integrableOn_pow_mul (sigmaDensity_integrableOn hk) n).aestronglyMeasurable)
    (sigmaDensity_integrableOn hk) hbound hlim
  simp only [integral_zero] at hdom
  exact hdom.congr fun n ↦ (coeffA_eq_integral_sigmaDensity hk n).symm

/-- For every nonempty finite index `k` and `z ∈ unitCircleSet \ {1}`, the partial sums
`partialStarSum k z N` converge to `finH k z`. -/
theorem tendsto_partialStarSum_unitCircle {k : List ℕ+} (hk : k ≠ []) {z : ℂ}
    (hz : z ∈ unitCircleSet \ {1}) :
    Tendsto (partialStarSum k z) atTop (𝓝 (finH k z)) := by
  have hz_norm : ‖z‖ = 1 := mem_unitCircleSet_iff.mp hz.1
  have hz_slit : z ∈ slitOne :=
    halfPlaneD_subset_slitOne (unitCircleSet_sub_one_subset_halfPlaneD hz)
  obtain ⟨t₀, ht₀, ht₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (Continuous.norm (by fun_prop : Continuous fun t : ℝ ↦ 1 - (t : ℂ) * z)).continuousOn
  have hc_pos : 0 < ‖1 - (t₀ : ℂ) * z‖ := norm_pos_iff.mpr
    (by rw [mul_comm]; exact one_sub_mul_ne_zero_of_mem_slitOne hz_slit t₀ ht₀.1 ht₀.2)
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let g : ℝ → ℂ := fun t ↦ (sigmaDensity k t : ℂ) / (1 - (t : ℂ) * z)
  have hg_int : Integrable g μ := by
    have hinv_c : ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) * z)⁻¹) (Ioo 0 1) :=
      ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by
        rw [mul_comm]; exact one_sub_mul_ne_zero_of_mem_slitOne hz_slit t ht.1.le ht.2.le
    have hinv_b : ∀ᵐ (t : ℝ) ∂μ, ‖(1 - (t : ℂ) * z)⁻¹‖ ≤ ‖1 - (t₀ : ℂ) * z‖⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_inv]; exact inv_anti₀ hc_pos (ht₀_min (Ioo_subset_Icc_self ht))
    simpa [g, div_eq_mul_inv, mul_comm] using
      (sigmaDensity_integrableOn hk).ofReal.bdd_mul
        (hinv_c.aestronglyMeasurable measurableSet_Ioo) hinv_b
  have htz_norm {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ‖(t : ℂ) * z‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hz_norm, mul_one]
  have hterm_int (n : ℕ) :
      Integrable (fun t : ℝ ↦ (sigmaDensity k t : ℂ) * ((t : ℂ) * z) ^ n) μ :=
    integrable_mul_ofReal_mul_pow (sigmaDensity_integrableOn hk).ofReal hz_norm.le n
  have hdiff (N : ℕ) :
      finH k z - partialStarSum k z N = ∫ t : ℝ, g t * ((t : ℂ) * z) ^ N ∂μ := by
    rw [finH_eq_integral_sigmaDensity hk z hz_slit, partialStarSum_def]
    simp_rw [← integral_sigmaDensity_mul_pow hk z]
    rw [← integral_finsetSum _ fun n _ ↦ hterm_int n,
      ← integral_sub hg_int (integrable_finsetSum _ fun n _ ↦ hterm_int n)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htz_ne : (t : ℂ) * z ≠ 1 := fun h1 ↦ by
      have hnorm : ‖(t : ℂ) * z‖ = 1 := by rw [h1, norm_one]
      rw [htz_norm ht] at hnorm; linarith [ht.2]
    have hden_ne : 1 - (t : ℂ) * z ≠ 0 := sub_ne_zero.mpr htz_ne.symm
    rw [← Finset.mul_sum, geom_sum_eq htz_ne]; dsimp only [g]; field_simp [hden_ne]; ring
  have hbound : ∀ N : ℕ, ∀ᵐ (t : ℝ) ∂μ, ‖g t * ((t : ℂ) * z) ^ N‖ ≤ ‖g t‖ := fun N ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul, norm_pow, htz_norm ht]
    exact mul_le_of_le_one_right (norm_nonneg (g t)) (pow_le_one₀ ht.1.le ht.2.le)
  have hlim : ∀ᵐ (t : ℝ) ∂μ, Tendsto (fun N : ℕ ↦ g t * ((t : ℂ) * z) ^ N) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_pow : Tendsto (fun N : ℕ ↦ ((t : ℂ) * z) ^ N) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_pow, htz_norm ht]; exact tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2
    simpa only [mul_zero] using tendsto_const_nhds.mul ht_pow
  have hdom := tendsto_integral_of_dominated_convergence (fun t ↦ ‖g t‖)
    (fun N ↦ (integrable_mul_ofReal_mul_pow hg_int hz_norm.le N).aestronglyMeasurable)
    hg_int.norm hbound hlim
  simp only [integral_zero] at hdom
  rw [show partialStarSum k z = fun N ↦ finH k z - (finH k z - partialStarSum k z N) by ext; ring]
  simpa only [sub_zero] using tendsto_const_nhds.sub (hdom.congr fun N ↦ (hdiff N).symm)

/-- Boundary Stieltjes integral identity (`Corollary \ref{boundaryvalues}`): for every nonempty
finite index `k` and `z ∈ unitCircleSet \ {1}`, the partial sums `partialStarSum k z N`
converge to `∫ t in Ioo 0 1, (sigmaDensity k t : ℂ) / (1 - (t : ℂ) * z)`. -/
theorem tendsto_partialStarSum_unitCircle_integral {k : List ℕ+} (hk : k ≠ []) {z : ℂ}
    (hz : z ∈ unitCircleSet \ {1}) :
    Tendsto (partialStarSum k z) atTop
      (𝓝 (∫ t in Ioo (0 : ℝ) 1, (sigmaDensity k t : ℂ) / (1 - (t : ℂ) * z))) := by
  have hz_slit : z ∈ slitOne :=
    halfPlaneD_subset_slitOne (unitCircleSet_sub_one_subset_halfPlaneD hz)
  rw [← finH_eq_integral_sigmaDensity hk z hz_slit]
  exact tendsto_partialStarSum_unitCircle hk hz

end CorollaryBoundaryValues

end Papers.arxiv_2609_03653

end
