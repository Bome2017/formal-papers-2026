module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05430.PlanarStripFourierInversion

import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Singular Exponential Fourier Kernels, Dirichlet Limits, and Large-`|α|` Asymptotics

Establishes the exact symmetric-exponential Fourier integrals (`integral_cos_div_add_sq`), the
Fubini evaluation of `a³ sin(α δ) / (α (a² + α²))` (`integral_sin_mul_div_mul_add_sq`), the
Dirichlet partial-integral limits for `singularPlusKer` and `singularMinusKer`, and the exact
large-`|α|` asymptotic ratios (`L554–563`) for `ũ₀, ũ₁, ũ₂, ũ₃` in Section 4 of `arXiv:2605.05430`.

## Main declarations

* `integral_cos_div_add_sq`, `integral_sin_mul_div_mul_add_sq`.
* `singularPlusKer`, `singularMinusKer`, `tendsto_singularPlusKer_re_atTop`,
  `tendsto_singularMinusKer_re_atTop`.
* `tendsto_stripFourierU1_asymp_ratio_cocompact`, `tendsto_stripFourierU3_asymp_ratio_cocompact`,
  `tendsto_stripFourierU0_asymp_ratio_cocompact`, `tendsto_stripFourierU2_asymp_ratio_cocompact`.

## Source correspondence

Formalizes Section 4 (`L554–563`) and the singular exponential Fourier inversion kernels needed for
`\label{smville}` in `arXiv:2605.05430`:
* Large-`|α|` asymptotics (`L555`, `\label{asym3}` `L557`, `L559–560`):
  `tendsto_stripFourierU1_asymp_ratio_cocompact`, `tendsto_stripFourierU3_asymp_ratio_cocompact`,
  `tendsto_stripFourierU0_asymp_ratio_cocompact`, `tendsto_stripFourierU2_asymp_ratio_cocompact`.
* Singular exponential kernels for `j = 0, 2` jump inversion: `singularPlusKer`,
  `singularMinusKer`, `tendsto_singularPlusKer_re_atTop`, `tendsto_singularMinusKer_re_atTop`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Exact Exponential Fourier Integrals and Dirichlet Singular Limits -/

section ExponentialAndDirichletIntegrals

private noncomputable def symmExpMeasure (a : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) •
    (ProbabilityTheory.expMeasure a + (ProbabilityTheory.expMeasure a).map Neg.neg)

private lemma isProbabilityMeasure_expMeasure_neg {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure ((ProbabilityTheory.expMeasure a).map Neg.neg) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure a) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure ha
  exact ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

private lemma isProbabilityMeasure_symmExpMeasure {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (symmExpMeasure a) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure a) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure ha
  have : IsProbabilityMeasure ((ProbabilityTheory.expMeasure a).map Neg.neg) :=
    isProbabilityMeasure_expMeasure_neg ha
  constructor
  rw [symmExpMeasure, smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
    show (1 : ℝ≥0∞) + 1 = 2 by norm_num, one_div,
    ENNReal.inv_mul_cancel two_ne_zero (by simp)]

private lemma charFun_symmExpMeasure {a : ℝ} (ha : 0 < a) (t : ℝ) :
    charFun (symmExpMeasure a) t = ((a ^ 2 / (a ^ 2 + t ^ 2) : ℝ) : ℂ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure a) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure ha
  have : IsProbabilityMeasure ((ProbabilityTheory.expMeasure a).map Neg.neg) :=
    isProbabilityMeasure_expMeasure_neg ha
  have hcont : Continuous fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I) := by fun_prop
  have hbm : ∀ w : ℝ, ‖Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)‖ ≤ 1 := fun w ↦ by
    have hre : ((t : ℂ) * (w : ℂ) * Complex.I).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hint1 : Integrable (fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I))
      (ProbabilityTheory.expMeasure a) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall hbm)
  have hint2 : Integrable (fun w : ℝ ↦ Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I))
      ((ProbabilityTheory.expMeasure a).map Neg.neg) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall hbm)
  have hneg : charFun ((ProbabilityTheory.expMeasure a).map Neg.neg) t =
      (a : ℂ) / ((a : ℂ) + Complex.I * t) := by
    rw [charFun_apply_real, integral_map measurable_neg.aemeasurable hcont.aestronglyMeasurable]
    have hfun : (fun w : ℝ ↦ Complex.exp ((t : ℂ) * ((-w : ℝ) : ℂ) * Complex.I)) =
        fun w : ℝ ↦ Complex.exp (((-t : ℝ) : ℂ) * (w : ℂ) * Complex.I) := by
      ext w; congr 1; push_cast; ring
    rw [hfun, ← charFun_apply_real, TauCeti.Probability.charFun_expMeasure ha (-t)]
    congr 1; push_cast; ring
  rw [symmExpMeasure, charFun_apply_real, integral_smul_measure, integral_add_measure hint1 hint2,
    ← charFun_apply_real, ← charFun_apply_real, TauCeti.Probability.charFun_expMeasure ha t,
    hneg, Complex.real_smul]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  push_cast
  have hd1 : (a : ℂ) - Complex.I * t ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hd2 : (a : ℂ) + Complex.I * t ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hd3 : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show a ^ 2 + t ^ 2 ≠ 0 by positivity)
  field_simp [hd1, hd2, hd3]
  linear_combination 2 * (a : ℂ) ^ 2 * (t : ℂ) ^ 2 * Complex.I_sq

private lemma integrable_inv_add_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun α : ℝ ↦ (a ^ 2 + α ^ 2)⁻¹) volume := by
  have heq : (fun α : ℝ ↦ (a ^ 2 + α ^ 2)⁻¹) =
      fun α : ℝ ↦ a⁻¹ ^ 2 * (1 + (a⁻¹ * α) ^ 2)⁻¹ := by
    ext α; field_simp [ha.ne']
  rw [heq]
  exact (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')).const_mul (a⁻¹ ^ 2)

private lemma symmExpMeasure_eq_withDensity {a : ℝ} :
    symmExpMeasure a =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((a / 2) * Real.exp (-a * |x|))) := by
  have hm_exp : Measurable (ProbabilityTheory.exponentialPDF a) :=
    ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        (by fun_prop) measurable_const)
  have hmap_neg : (ProbabilityTheory.expMeasure a).map Neg.neg =
      volume.withDensity (fun x : ℝ ↦
        ENNReal.ofReal (if x ≤ 0 then a * Real.exp (a * x) else 0)) := by
    ext B hB
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
    rw [Measure.map_apply measurable_neg hB, TauCeti.Probability.expMeasure_eq_withDensity,
      withDensity_apply _ (measurable_neg hB), withDensity_apply _ hB,
      ← lintegral_indicator (measurable_neg hB), ← lintegral_indicator hB]
    have hcomp := (hmp.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (B.indicator fun x ↦ ENNReal.ofReal (if x ≤ 0 then a * Real.exp (a * x) else 0))).symm
    rw [hcomp]
    refine lintegral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    by_cases ht : t ∈ Neg.neg ⁻¹' B
    · have hmem : -t ∈ B := ht
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem hmem, ProbabilityTheory.exponentialPDF_eq]
      have hiff : 0 ≤ t ↔ -t ≤ 0 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      simp only [hiff, mul_neg]
    · have hmem : -t ∉ B := ht
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hmem]
  have hm_neg : Measurable (fun x : ℝ ↦
      ENNReal.ofReal (if x ≤ 0 then a * Real.exp (a * x) else 0)) :=
    ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_le measurable_id measurable_const)
        (by fun_prop) measurable_const)
  have hsum : ProbabilityTheory.expMeasure a + (ProbabilityTheory.expMeasure a).map Neg.neg =
      volume.withDensity (ProbabilityTheory.exponentialPDF a +
        fun x : ℝ ↦ ENNReal.ofReal (if x ≤ 0 then a * Real.exp (a * x) else 0)) := by
    rw [hmap_neg, TauCeti.Probability.expMeasure_eq_withDensity, ← withDensity_add_left hm_exp]
  rw [symmExpMeasure, hsum, ← withDensity_smul (1 / 2 : ℝ≥0∞) (hm_exp.add hm_neg)]
  ext B hB
  rw [withDensity_apply _ hB, withDensity_apply _ hB]
  refine lintegral_congr_ae ?_
  have hnull : ({0} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton 0)
  filter_upwards [ae_restrict_of_ae hnull] with x hx
  have hx0 : x ≠ 0 := by simpa using hx
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ProbabilityTheory.exponentialPDF_eq]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two]; simp
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · have hn1 : ¬ (0 ≤ x) := not_le.mpr hxneg
    have hl2 : x ≤ 0 := hxneg.le
    rw [ite_eq_right hn1, ite_eq_left hl2, ENNReal.ofReal_zero, zero_add, hhalf,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_neg hxneg]
    congr 1; ring
  · have hl1 : 0 ≤ x := hxpos.le
    have hn2 : ¬ (x ≤ 0) := not_le.mpr hxpos
    rw [ite_eq_left hl1, ite_eq_right hn2, ENNReal.ofReal_zero, add_zero, hhalf,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_pos hxpos]
    congr 1; ring

private lemma symmExpMeasure_charFunDensity_eq {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    (symmExpMeasure a).charFunDensity δ = (a / 2) * Real.exp (-a * |δ|) := by
  have : IsProbabilityMeasure (symmExpMeasure a) := isProbabilityMeasure_symmExpMeasure ha
  have hint_cf : Integrable (charFun (symmExpMeasure a)) volume := by
    have hfun : charFun (symmExpMeasure a) = fun t : ℝ ↦ ((a ^ 2 / (a ^ 2 + t ^ 2) : ℝ) : ℂ) :=
      funext (charFun_symmExpMeasure ha)
    rw [hfun]
    have hm : AEStronglyMeasurable (fun t : ℝ ↦ ((a ^ 2 / (a ^ 2 + t ^ 2) : ℝ) : ℂ)) volume :=
      (Continuous.comp Complex.continuous_ofReal
        (continuous_const.div (by fun_prop) fun t ↦ by positivity)).aestronglyMeasurable
    refine ((integrable_inv_add_sq ha).const_mul (a ^ 2)).mono hm (Eventually.of_forall fun t ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
  have heq_dens := Measure.eq_withDensity_charFunDensity hint_cf
  have hwd : volume.withDensity (fun x : ℝ ↦
        ENNReal.ofReal ((symmExpMeasure a).charFunDensity x)) =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((a / 2) * Real.exp (-a * |x|))) :=
    heq_dens.symm.trans symmExpMeasure_eq_withDensity
  have hrn := congrArg (fun μ : Measure ℝ ↦ μ.rnDeriv volume) hwd
  have hm1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((symmExpMeasure a).charFunDensity x)) :=
    ENNReal.measurable_ofReal.comp Measure.continuous_charFunDensity.measurable
  have hm2 : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((a / 2) * Real.exp (-a * |x|))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hae_enn : (fun x : ℝ ↦ ENNReal.ofReal ((symmExpMeasure a).charFunDensity x)) =ᵐ[volume]
      fun x : ℝ ↦ ENNReal.ofReal ((a / 2) * Real.exp (-a * |x|)) :=
    (Measure.rnDeriv_withDensity volume hm1).symm.trans
      (EventuallyEq.trans (EventuallyEq.of_eq hrn) (Measure.rnDeriv_withDensity volume hm2))
  have hae : (symmExpMeasure a).charFunDensity =ᵐ[volume]
      fun x : ℝ ↦ (a / 2) * Real.exp (-a * |x|) := by
    filter_upwards [hae_enn] with x hx
    have hnn1 : 0 ≤ (symmExpMeasure a).charFunDensity x := Measure.charFunDensity_nonneg x
    have hnn2 : 0 ≤ (a / 2) * Real.exp (-a * |x|) := by positivity
    simpa only [ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2] using hx
  have hcont2 : Continuous fun x : ℝ ↦ (a / 2) * Real.exp (-a * |x|) := by fun_prop
  exact congrFun (Measure.continuous_charFunDensity.ae_eq_iff_eq volume hcont2 |>.mp hae) δ

/-- Exact symmetric exponential Fourier integral (`\label{smville}` kernel):
`(2π)⁻¹ ∫_{-∞}^{∞} a² cos(α δ) / (a² + α²) dα = (a / 2) exp(-a |δ|)`. -/
theorem integral_cos_div_add_sq {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ α : ℝ, a ^ 2 * Real.cos (α * δ) / (a ^ 2 + α ^ 2) =
      (a / 2) * Real.exp (-a * |δ|) := by
  have hint : Integrable (fun α : ℝ ↦
      Complex.exp (-(α * ((-δ : ℝ) : ℂ) * Complex.I)) * charFun (symmExpMeasure a) α) volume := by
    have hm : AEStronglyMeasurable (fun α : ℝ ↦
        Complex.exp (-(α * ((-δ : ℝ) : ℂ) * Complex.I)) *
          charFun (symmExpMeasure a) α) volume := by
      have hfun : (fun α : ℝ ↦
          Complex.exp (-(α * ((-δ : ℝ) : ℂ) * Complex.I)) * charFun (symmExpMeasure a) α) =
          fun α : ℝ ↦ Complex.exp (-(α * ((-δ : ℝ) : ℂ) * Complex.I)) *
            ((a ^ 2 / (a ^ 2 + α ^ 2) : ℝ) : ℂ) := by
        ext α; rw [charFun_symmExpMeasure ha]
      rw [hfun]
      exact ((by fun_prop : Continuous fun α : ℝ ↦
          Complex.exp (-(α * ((-δ : ℝ) : ℂ) * Complex.I))).mul
        (Continuous.comp Complex.continuous_ofReal
          (continuous_const.div (by fun_prop) fun α ↦ by positivity))).aestronglyMeasurable
    refine ((integrable_inv_add_sq ha).const_mul (a ^ 2)).mono hm (Eventually.of_forall fun α ↦ ?_)
    have hre_e : (-(↑α * ((-δ : ℝ) : ℂ) * Complex.I)).re = 0 := by simp
    have hne : ‖Complex.exp (-(↑α * ((-δ : ℝ) : ℂ) * Complex.I))‖ = 1 := by
      rw [Complex.norm_exp, hre_e, Real.exp_zero]
    rw [norm_mul, hne, one_mul, charFun_symmExpMeasure ha, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_eq_mul_inv]
  have hid : (fun α : ℝ ↦
      (Complex.exp (-(α * ((-δ : ℝ) : ℂ) * Complex.I)) * charFun (symmExpMeasure a) α).re) =
      fun α : ℝ ↦ a ^ 2 * Real.cos (α * δ) / (a ^ 2 + α ^ 2) := by
    ext α
    rw [charFun_symmExpMeasure ha, show -(↑α * ((-δ : ℝ) : ℂ) * Complex.I) =
        ((α * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hcd := symmExpMeasure_charFunDensity_eq ha (-δ)
  rw [Measure.charFunDensity_def, abs_neg] at hcd
  have hre_int : (∫ α : ℝ, Complex.exp (-(↑α * ((-δ : ℝ) : ℂ) * Complex.I)) *
      charFun (symmExpMeasure a) α).re =
      ∫ α : ℝ, (Complex.exp (-(↑α * ((-δ : ℝ) : ℂ) * Complex.I)) *
        charFun (symmExpMeasure a) α).re := by
    change Complex.reCLM (∫ α : ℝ, _) = ∫ α : ℝ, Complex.reCLM _
    exact (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre_int, hid] at hcd
  exact hcd

private lemma integrable_a3_div_add_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun α : ℝ ↦ a ^ 3 / (a ^ 2 + α ^ 2)) volume := by
  simpa only [div_eq_mul_inv] using (integrable_inv_add_sq ha).const_mul (a ^ 3)

private lemma intervalIntegral_exp_abs_neg {a δ : ℝ} :
    ∫ t in (0 : ℝ)..δ, (a ^ 2 / 2) * Real.exp (-a * |t|) =
      if 0 < δ then (a / 2) * (1 - Real.exp (-a * δ))
      else if δ < 0 then -((a / 2) * (1 - Real.exp (a * δ)))
      else 0 := by
  split_ifs with hpos hneg
  · have hcongr : Set.EqOn (fun t : ℝ ↦ (a ^ 2 / 2) * Real.exp (-a * |t|))
        (fun t : ℝ ↦ (a ^ 2 / 2) * Real.exp (-a * t)) (Set.uIcc 0 δ) := by
      intro t ht
      rw [Set.uIcc_of_le hpos.le] at ht
      dsimp only; rw [abs_of_nonneg ht.1]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) δ,
        HasDerivAt (fun s : ℝ ↦ -(a / 2) * Real.exp (-a * s))
          ((a ^ 2 / 2) * Real.exp (-a * t)) t := by
      intro t _
      have hd : HasDerivAt (fun s : ℝ ↦ -a * s) (-a) t := by
        simpa using (hasDerivAt_id t).const_mul (-a)
      convert (hd.exp.const_mul (-(a / 2))) using 1; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ (a ^ 2 / 2) * Real.exp (-a * t)) volume 0 δ :=
      (by fun_prop : Continuous fun t : ℝ ↦ (a ^ 2 / 2) * Real.exp (-a * t)).intervalIntegrable 0 δ
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp; ring
  · have hcongr : Set.EqOn (fun t : ℝ ↦ (a ^ 2 / 2) * Real.exp (-a * |t|))
        (fun t : ℝ ↦ (a ^ 2 / 2) * Real.exp (a * t)) (Set.uIcc 0 δ) := by
      intro t ht
      rw [Set.uIcc_of_ge hneg.le] at ht
      dsimp only; rw [abs_of_nonpos ht.2]; congr 2; ring
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) δ,
        HasDerivAt (fun s : ℝ ↦ (a / 2) * Real.exp (a * s))
          ((a ^ 2 / 2) * Real.exp (a * t)) t := by
      intro t _
      have hd : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      convert (hd.exp.const_mul (a / 2)) using 1; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ (a ^ 2 / 2) * Real.exp (a * t)) volume 0 δ :=
      (by fun_prop : Continuous fun t : ℝ ↦ (a ^ 2 / 2) * Real.exp (a * t)).intervalIntegrable 0 δ
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp; ring
  · have hδ : δ = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    subst hδ; simp

/-- Fubini evaluation of `a³ sin(α δ) / (α (a² + α²))` on `ℝ` via `∫_0^δ a³ cos(α t)/(a²+α²) dt`. -/
theorem integral_sin_mul_div_mul_add_sq {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ α : ℝ, a ^ 3 * Real.sin (α * δ) / (α * (a ^ 2 + α ^ 2)) =
      if 0 < δ then (a / 2) * (1 - Real.exp (-a * δ))
      else if δ < 0 then -((a / 2) * (1 - Real.exp (a * δ)))
      else 0 := by
  let g : ℝ → ℝ → ℝ := fun t α ↦ a ^ 3 * Real.cos (α * t) / (a ^ 2 + α ^ 2)
  have hcont : Continuous (Function.uncurry g) := by
    refine Continuous.div (continuous_const.mul (Real.continuous_cos.comp
      (continuous_snd.mul continuous_fst))) (by fun_prop) fun p ↦ by positivity
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 δ)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hprod_int : Integrable (Function.uncurry g)
      ((volume.restrict (Set.uIoc 0 δ)).prod volume) := by
    have hb : Integrable (fun p : ℝ × ℝ ↦ a ^ 3 / (a ^ 2 + p.2 ^ 2))
        ((volume.restrict (Set.uIoc 0 δ)).prod volume) :=
      (integrable_a3_div_add_sq ha).comp_snd (volume.restrict (Set.uIoc 0 δ))
    refine hb.mono hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, g]
    rw [Real.norm_eq_abs, abs_div, abs_mul, Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos ha 3), abs_of_pos (by positivity : 0 < a ^ 2 + p.2 ^ 2)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)) (by positivity)
  have hswap := MeasureTheory.intervalIntegral_integral_swap hprod_int
  have hinner_α : (fun α : ℝ ↦ ∫ t in (0 : ℝ)..δ, g t α) =ᵐ[volume]
      fun α : ℝ ↦ a ^ 3 * Real.sin (α * δ) / (α * (a ^ 2 + α ^ 2)) := by
    have hnull : ({0} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [hnull] with α hα
    have hα0 : α ≠ 0 := by simpa using hα
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) δ,
        HasDerivAt (fun s : ℝ ↦ a ^ 3 * Real.sin (α * s) / (α * (a ^ 2 + α ^ 2)))
          (g t α) t := by
      intro t _
      have hd : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      convert (hd.sin.const_mul (a ^ 3)).div_const (α * (a ^ 2 + α ^ 2)) using 1
      dsimp only [g]; field_simp [hα0]
    have hint_g : IntervalIntegrable (fun t ↦ g t α) volume 0 δ :=
      (by fun_prop : Continuous fun t ↦ g t α).intervalIntegrable 0 δ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
    simp
  have hinner_t : (fun t : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ α : ℝ, g t α) =
      fun t : ℝ ↦ (a ^ 2 / 2) * Real.exp (-a * |t|) := by
    ext t
    have hpull : (fun α : ℝ ↦ g t α) =
        fun α : ℝ ↦ a * (a ^ 2 * Real.cos (α * t) / (a ^ 2 + α ^ 2)) := by
      ext α; dsimp only [g]; ring
    rw [hpull, integral_const_mul,
      show (2 * Real.pi)⁻¹ * (a * ∫ α : ℝ, a ^ 2 * Real.cos (α * t) / (a ^ 2 + α ^ 2)) =
        a * ((2 * Real.pi)⁻¹ * ∫ α : ℝ, a ^ 2 * Real.cos (α * t) / (a ^ 2 + α ^ 2)) by ring,
      integral_cos_div_add_sq ha t]
    ring
  calc (2 * Real.pi)⁻¹ * ∫ α : ℝ, a ^ 3 * Real.sin (α * δ) / (α * (a ^ 2 + α ^ 2))
      = (2 * Real.pi)⁻¹ * ∫ α : ℝ, ∫ t in (0 : ℝ)..δ, g t α := by
          rw [integral_congr_ae hinner_α]
    _ = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..δ, ∫ α : ℝ, g t α := by rw [← hswap]
    _ = ∫ t in (0 : ℝ)..δ, (2 * Real.pi)⁻¹ * ∫ α : ℝ, g t α := by
          rw [← intervalIntegral.integral_const_mul]
    _ = ∫ t in (0 : ℝ)..δ, (a ^ 2 / 2) * Real.exp (-a * |t|) := by rw [hinner_t]
    _ = if 0 < δ then (a / 2) * (1 - Real.exp (-a * δ))
        else if δ < 0 then -((a / 2) * (1 - Real.exp (a * δ)))
        else 0 := intervalIntegral_exp_abs_neg

private lemma integrable_cos_div_add_sq {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    Integrable (fun α : ℝ ↦ a ^ 2 * Real.cos (α * δ) / (a ^ 2 + α ^ 2)) volume := by
  have hm : AEStronglyMeasurable (fun α : ℝ ↦ a ^ 2 * Real.cos (α * δ) / (a ^ 2 + α ^ 2)) volume :=
    ((continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).div
      (by fun_prop) fun α ↦ by positivity).aestronglyMeasurable
  refine ((integrable_inv_add_sq ha).const_mul (a ^ 2)).mono hm (Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_mul, Real.norm_eq_abs,
    abs_of_pos (sq_pos_of_pos ha), abs_of_pos (by positivity : 0 < a ^ 2 + α ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ a ^ 2 * (a ^ 2 + α ^ 2)⁻¹), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (sq_nonneg a) (Real.abs_cos_le_one _)) (by positivity)

private lemma integrable_sin_mul_div_mul_add_sq {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    Integrable (fun α : ℝ ↦ a ^ 3 * Real.sin (α * δ) / (α * (a ^ 2 + α ^ 2))) volume := by
  have hm : AEStronglyMeasurable
      (fun α : ℝ ↦ a ^ 3 * Real.sin (α * δ) / (α * (a ^ 2 + α ^ 2))) volume :=
    (Measurable.div
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_id.mul continuous_const))).measurable
      (by fun_prop)).aestronglyMeasurable
  refine ((integrable_inv_add_sq ha).const_mul (a ^ 3 * |δ|)).mono hm
    (Eventually.of_forall fun α ↦ ?_)
  by_cases hα : α = 0
  · subst hα
    simp only [zero_mul, Real.sin_zero, mul_zero, div_zero, norm_zero]
    positivity
  · have hsin : |Real.sin (α * δ)| ≤ |α| * |δ| := by
      simpa only [abs_mul] using Real.abs_sin_le_abs (x := α * δ)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
      abs_of_pos (pow_pos ha 3), abs_of_pos (by positivity : 0 < a ^ 2 + α ^ 2),
      Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ a ^ 3 * |δ| * (a ^ 2 + α ^ 2)⁻¹)]
    calc a ^ 3 * |Real.sin (α * δ)| / (|α| * (a ^ 2 + α ^ 2))
        ≤ a ^ 3 * (|α| * |δ|) / (|α| * (a ^ 2 + α ^ 2)) := by gcongr
      _ = a ^ 3 * |δ| * (a ^ 2 + α ^ 2)⁻¹ := by
          field_simp [abs_ne_zero.mpr hα]

private lemma tendsto_dirichlet_sin_atTop (δ : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ α in -R..R, Real.sin (α * δ) / α) atTop
      (𝓝 (if 0 < δ then (1 / 2 : ℝ) else if δ < 0 then -(1 / 2 : ℝ) else 0)) := by
  split_ifs with hpos hneg
  · have heq : (fun α : ℝ ↦ Real.sin (α * δ) / α) = fun α : ℝ ↦ Real.sin (δ * α) / α := by
      ext α; rw [mul_comm]
    have hlim := (TauCeti.Contour.tendsto_integral_sin_mul_div_neg_self_atTop hpos).const_mul
      (2 * Real.pi)⁻¹
    rw [heq]
    convert hlim using 2
    field_simp [Real.pi_ne_zero]
  · have hpos' : 0 < -δ := neg_pos.mpr hneg
    have heq : (fun α : ℝ ↦ Real.sin (α * δ) / α) = fun α : ℝ ↦ -(Real.sin (-δ * α) / α) := by
      ext α; rw [show α * δ = -(-δ * α) by ring, Real.sin_neg, neg_div]
    have hlim := ((TauCeti.Contour.tendsto_integral_sin_mul_div_neg_self_atTop hpos').neg).const_mul
      (2 * Real.pi)⁻¹
    simp_rw [heq, intervalIntegral.integral_neg]
    convert hlim using 2
    field_simp [Real.pi_ne_zero]
  · have hδ : δ = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    subst hδ; simp

/-- Forward exponential Fourier kernel `(a / (a + i α)) exp(i α δ)` (`j = 0` jump). -/
@[expose] noncomputable def singularPlusKer (a δ α : ℝ) : ℂ :=
  ((a : ℂ) / ((a : ℂ) + Complex.I * α)) * Complex.exp (Complex.I * α * δ)

theorem singularPlusKer_def (a δ α : ℝ) :
    singularPlusKer a δ α =
      ((a : ℂ) / ((a : ℂ) + Complex.I * α)) * Complex.exp (Complex.I * α * δ) := rfl

/-- Backward exponential Fourier kernel `(a / (a - i α)) exp(i α δ)` (`j = 2` jump). -/
@[expose] noncomputable def singularMinusKer (a δ α : ℝ) : ℂ :=
  ((a : ℂ) / ((a : ℂ) - Complex.I * α)) * Complex.exp (Complex.I * α * δ)

theorem singularMinusKer_def (a δ α : ℝ) :
    singularMinusKer a δ α =
      ((a : ℂ) / ((a : ℂ) - Complex.I * α)) * Complex.exp (Complex.I * α * δ) := rfl

private lemma singularPlusKer_re_eq {a : ℝ} (ha : 0 < a) (δ : ℝ) {α : ℝ} (hα : α ≠ 0) :
    (singularPlusKer a δ α).re =
      a ^ 2 * Real.cos (α * δ) / (a ^ 2 + α ^ 2) +
        (a * (Real.sin (α * δ) / α) - a ^ 3 * Real.sin (α * δ) / (α * (a ^ 2 + α ^ 2))) := by
  have hc_ne : ((a : ℂ) + Complex.I * α) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hfac : (a : ℂ) / ((a : ℂ) + Complex.I * α) =
      (((a ^ 2 / (a ^ 2 + α ^ 2) : ℝ) : ℂ) -
        ((a * α / (a ^ 2 + α ^ 2) : ℝ) : ℂ) * Complex.I) := by
    rw [div_eq_iff hc_ne]
    push_cast
    have hden : (a : ℂ) ^ 2 + (α : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (show a ^ 2 + α ^ 2 ≠ 0 by positivity)
    field_simp [hden]
    linear_combination (a : ℂ) * (α : ℂ) ^ 2 * Complex.I_sq
  have hexp : Complex.exp (Complex.I * α * δ) =
      (Real.cos (α * δ) : ℂ) + (Real.sin (α * δ) : ℂ) * Complex.I := by
    rw [show Complex.I * (α : ℂ) * (δ : ℂ) = ((α * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [singularPlusKer, hfac, hexp]
  simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hden : a ^ 2 + α ^ 2 ≠ 0 := by positivity
  field_simp [hα, hden]; ring

private lemma singularMinusKer_re_eq {a : ℝ} (ha : 0 < a) (δ : ℝ) {α : ℝ} (hα : α ≠ 0) :
    (singularMinusKer a δ α).re =
      a ^ 2 * Real.cos (α * δ) / (a ^ 2 + α ^ 2) -
        (a * (Real.sin (α * δ) / α) - a ^ 3 * Real.sin (α * δ) / (α * (a ^ 2 + α ^ 2))) := by
  have hc_ne : ((a : ℂ) - Complex.I * α) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hfac : (a : ℂ) / ((a : ℂ) - Complex.I * α) =
      (((a ^ 2 / (a ^ 2 + α ^ 2) : ℝ) : ℂ) +
        ((a * α / (a ^ 2 + α ^ 2) : ℝ) : ℂ) * Complex.I) := by
    rw [div_eq_iff hc_ne]
    push_cast
    have hden : (a : ℂ) ^ 2 + (α : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (show a ^ 2 + α ^ 2 ≠ 0 by positivity)
    field_simp [hden]
    linear_combination (a : ℂ) * (α : ℂ) ^ 2 * Complex.I_sq
  have hexp : Complex.exp (Complex.I * α * δ) =
      (Real.cos (α * δ) : ℂ) + (Real.sin (α * δ) : ℂ) * Complex.I := by
    rw [show Complex.I * (α : ℂ) * (δ : ℂ) = ((α * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [singularMinusKer, hfac, hexp]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hden : a ^ 2 + α ^ 2 ≠ 0 := by positivity
  field_simp [hα, hden]; ring

private lemma intervalIntegral_sinc_mul_integrable (δ R : ℝ) :
    IntervalIntegrable (fun α : ℝ ↦ Real.sin (α * δ) / α) volume (-R) R := by
  let g : ℝ → ℝ := fun α ↦ Real.sinc (α * δ) * δ
  have hg : Continuous g := (Real.continuous_sinc.comp (continuous_id.mul continuous_const)).mul
    continuous_const
  have hae : g =ᵐ[volume] fun α : ℝ ↦ Real.sin (α * δ) / α := by
    have hnull : ({0} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [hnull] with α hα
    have hα0 : α ≠ 0 := by simpa using hα
    by_cases hδ : δ = 0
    · subst hδ; simp [g]
    · simp only [g, Real.sinc_of_ne_zero (mul_ne_zero hα0 hδ)]
      field_simp [hα0, hδ]
  exact (hg.intervalIntegrable (-R) R).congr_ae (ae_restrict_of_ae hae)

private lemma tendsto_singularSignedKer_re_atTop {a : ℝ} (ha : 0 < a) (δ s : ℝ) {f : ℝ → ℝ}
    (hf : ∀ α : ℝ, α ≠ 0 →
      f α = a ^ 2 * Real.cos (α * δ) / (a ^ 2 + α ^ 2) +
        s * (a * (Real.sin (α * δ) / α) -
          a ^ 3 * Real.sin (α * δ) / (α * (a ^ 2 + α ^ 2)))) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ α in -R..R, f α) atTop
      (𝓝 ((a / 2) * Real.exp (-a * |δ|) +
        s * (a * (if 0 < δ then (1 / 2 : ℝ) else if δ < 0 then -(1 / 2 : ℝ) else 0) -
          (if 0 < δ then (a / 2) * (1 - Real.exp (-a * δ))
            else if δ < 0 then -((a / 2) * (1 - Real.exp (a * δ))) else 0)))) := by
  have hint_cos := integrable_cos_div_add_sq ha δ
  have hint_sin := integrable_sin_mul_div_mul_add_sq ha δ
  have ht1 : Tendsto (fun R : ℝ ↦
      (2 * Real.pi)⁻¹ * ∫ α in -R..R, a ^ 2 * Real.cos (α * δ) / (a ^ 2 + α ^ 2)) atTop
      (𝓝 ((a / 2) * Real.exp (-a * |δ|))) := by
    rw [← integral_cos_div_add_sq ha δ]
    exact (intervalIntegral_tendsto_integral hint_cos tendsto_neg_atTop_atBot tendsto_id).const_mul
      (2 * Real.pi)⁻¹
  have ht2 : Tendsto (fun R : ℝ ↦
      (2 * Real.pi)⁻¹ * ∫ α in -R..R, a * (Real.sin (α * δ) / α)) atTop
      (𝓝 (a * (if 0 < δ then (1 / 2 : ℝ) else if δ < 0 then -(1 / 2 : ℝ) else 0))) := by
    have hlim := (tendsto_dirichlet_sin_atTop δ).const_mul a
    refine hlim.congr fun R ↦ ?_
    rw [intervalIntegral.integral_const_mul]; ring
  have ht3 : Tendsto (fun R : ℝ ↦
      (2 * Real.pi)⁻¹ * ∫ α in -R..R, a ^ 3 * Real.sin (α * δ) / (α * (a ^ 2 + α ^ 2))) atTop
      (𝓝 (if 0 < δ then (a / 2) * (1 - Real.exp (-a * δ))
        else if δ < 0 then -((a / 2) * (1 - Real.exp (a * δ))) else 0)) := by
    rw [← integral_sin_mul_div_mul_add_sq ha δ]
    exact (intervalIntegral_tendsto_integral hint_sin tendsto_neg_atTop_atBot tendsto_id).const_mul
      (2 * Real.pi)⁻¹
  have hsum := ht1.add ((ht2.sub ht3).const_mul s)
  refine hsum.congr fun R ↦ ?_
  have h1 : IntervalIntegrable (fun α ↦ a ^ 2 * Real.cos (α * δ) / (a ^ 2 + α ^ 2))
      volume (-R) R := hint_cos.intervalIntegrable
  have h2 : IntervalIntegrable (fun α ↦ a * (Real.sin (α * δ) / α)) volume (-R) R :=
    (intervalIntegral_sinc_mul_integrable δ R).const_mul a
  have h3 : IntervalIntegrable (fun α ↦ a ^ 3 * Real.sin (α * δ) / (α * (a ^ 2 + α ^ 2)))
      volume (-R) R := hint_sin.intervalIntegrable
  have hae : f =ᵐ[volume]
      fun α : ℝ ↦ a ^ 2 * Real.cos (α * δ) / (a ^ 2 + α ^ 2) +
        s * (a * (Real.sin (α * δ) / α) -
          a ^ 3 * Real.sin (α * δ) / (α * (a ^ 2 + α ^ 2))) := by
    have hnull : ({0} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [hnull] with α hα
    exact hf α (by simpa using hα)
  have hint_eq : ∫ α in -R..R, f α =
      (∫ α in -R..R, a ^ 2 * Real.cos (α * δ) / (a ^ 2 + α ^ 2)) +
        s * ((∫ α in -R..R, a * (Real.sin (α * δ) / α)) -
          (∫ α in -R..R, a ^ 3 * Real.sin (α * δ) / (α * (a ^ 2 + α ^ 2)))) := by
    rw [intervalIntegral.integral_congr_ae (hae.mono fun α h _ ↦ h),
      intervalIntegral.integral_add h1 ((h2.sub h3).const_mul s),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h2 h3]
  rw [hint_eq]; ring

/-- Dirichlet improper-integral limit for `(singularPlusKer a δ α).re` (`j = 0` jump). -/
theorem tendsto_singularPlusKer_re_atTop {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ α in -R..R, (singularPlusKer a δ α).re) atTop
      (𝓝 (if 0 < δ then a * Real.exp (-a * δ) else if δ < 0 then 0 else a / 2)) := by
  have hlim := tendsto_singularSignedKer_re_atTop ha δ 1
    (f := fun α ↦ (singularPlusKer a δ α).re)
    (fun α hα ↦ by rw [one_mul]; exact singularPlusKer_re_eq ha δ hα)
  have hval : (a / 2) * Real.exp (-a * |δ|) +
      1 * (a * (if 0 < δ then (1 / 2 : ℝ) else if δ < 0 then -(1 / 2 : ℝ) else 0) -
        (if 0 < δ then (a / 2) * (1 - Real.exp (-a * δ))
          else if δ < 0 then -((a / 2) * (1 - Real.exp (a * δ))) else 0)) =
      if 0 < δ then a * Real.exp (-a * δ) else if δ < 0 then 0 else a / 2 := by
    rcases lt_trichotomy δ 0 with hneg | rfl | hpos
    · have hn : ¬(0 < δ) := not_lt.mpr hneg.le
      simp only [hn, hneg, ↓reduceIte, abs_of_neg hneg]; ring
    · simp only [lt_irrefl, ↓reduceIte, abs_zero, mul_zero, Real.exp_zero]; ring
    · simp only [hpos, ↓reduceIte, abs_of_pos hpos]; ring
  exact hval ▸ hlim

/-- Dirichlet improper-integral limit for `(singularMinusKer a δ α).re` (`j = 2` jump). -/
theorem tendsto_singularMinusKer_re_atTop {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ α in -R..R, (singularMinusKer a δ α).re) atTop
      (𝓝 (if 0 < δ then 0 else if δ < 0 then a * Real.exp (a * δ) else a / 2)) := by
  have hlim := tendsto_singularSignedKer_re_atTop ha δ (-1)
    (f := fun α ↦ (singularMinusKer a δ α).re)
    (fun α hα ↦ by rw [neg_one_mul, ← sub_eq_add_neg]; exact singularMinusKer_re_eq ha δ hα)
  have hval : (a / 2) * Real.exp (-a * |δ|) +
      (-1) * (a * (if 0 < δ then (1 / 2 : ℝ) else if δ < 0 then -(1 / 2 : ℝ) else 0) -
        (if 0 < δ then (a / 2) * (1 - Real.exp (-a * δ))
          else if δ < 0 then -((a / 2) * (1 - Real.exp (a * δ))) else 0)) =
      if 0 < δ then 0 else if δ < 0 then a * Real.exp (a * δ) else a / 2 := by
    rcases lt_trichotomy δ 0 with hneg | rfl | hpos
    · have hn : ¬(0 < δ) := not_lt.mpr hneg.le
      simp only [hn, hneg, ↓reduceIte, abs_of_neg hneg]; ring
    · simp only [lt_irrefl, ↓reduceIte, abs_zero, mul_zero, Real.exp_zero]; ring
    · simp only [hpos, ↓reduceIte, abs_of_pos hpos]; ring
  exact hval ▸ hlim

end ExponentialAndDirichletIntegrals

/-! ### 2. Large-`|α|` Asymptotic Equivalences (`L554–563`) -/

section StripFourierLargeAlphaAsymptotics

private lemma tendsto_abs_cocompact_atTop :
    Tendsto (fun α : ℝ ↦ |α|) (cocompact ℝ) atTop :=
  (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun α ↦ Real.norm_eq_abs α

private lemma tendsto_stripFourierFreq_ratio_cocompact {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    Tendsto (fun α : ℝ ↦ stripFourierFreq c lam α / (|α| * c)) (cocompact ℝ) (𝓝 1) := by
  have hsq_atTop : Tendsto (fun α : ℝ ↦ α ^ 2 * c ^ 2) (cocompact ℝ) atTop := by
    have hnorm : Tendsto (fun α : ℝ ↦ |α| ^ 2) (cocompact ℝ) atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_abs_cocompact_atTop
    have heq : (fun α : ℝ ↦ |α| ^ 2 * c ^ 2) = fun α : ℝ ↦ α ^ 2 * c ^ 2 := by
      ext α; rw [sq_abs]
    rw [← heq]
    exact hnorm.atTop_mul_const (sq_pos_of_pos hc)
  have hinv : Tendsto (fun α : ℝ ↦ lam ^ 2 / (α ^ 2 * c ^ 2) + 1) (cocompact ℝ) (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop hsq_atTop).add tendsto_const_nhds
  have hsqrt : Tendsto (fun α : ℝ ↦ Real.sqrt (lam ^ 2 / (α ^ 2 * c ^ 2) + 1))
      (cocompact ℝ) (𝓝 1) := by
    have hcomp := (Real.continuous_sqrt.tendsto (0 + 1)).comp hinv
    rw [show Real.sqrt (0 + 1) = 1 by norm_num] at hcomp
    exact hcomp
  have hev : (fun α : ℝ ↦ stripFourierFreq c lam α / (|α| * c)) =ᶠ[cocompact ℝ]
      fun α : ℝ ↦ Real.sqrt (lam ^ 2 / (α ^ 2 * c ^ 2) + 1) := by
    have hne0 : ∀ᶠ α : ℝ in cocompact ℝ, α ≠ 0 := by
      filter_upwards [tendsto_abs_cocompact_atTop.eventually_gt_atTop 0] with α hα
      exact abs_pos.mp hα
    filter_upwards [hne0] with α hα
    have hpos : 0 < |α| * c := mul_pos (abs_pos.mpr hα) hc
    rw [stripFourierFreq_def, ← Real.sqrt_sq hpos.le, ← Real.sqrt_div (by positivity),
      mul_pow, sq_abs, add_div, div_self (by positivity)]
  exact hsqrt.congr' hev.symm

private lemma tendsto_stripFourierRate_cocompact {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) :
    Tendsto (fun α : ℝ ↦ stripFourierRate c lam α) (cocompact ℝ) (𝓝 (lam / c)) := by
  have hfr := tendsto_stripFourierFreq_ratio_cocompact hc hlam
  have hev : (fun α : ℝ ↦ stripFourierRate c lam α) =ᶠ[cocompact ℝ]
      fun α : ℝ ↦ (lam / c) / (stripFourierFreq c lam α / (|α| * c)) := by
    have hne0 : ∀ᶠ α : ℝ in cocompact ℝ, α ≠ 0 := by
      filter_upwards [tendsto_abs_cocompact_atTop.eventually_gt_atTop 0] with α hα
      exact abs_pos.mp hα
    filter_upwards [hne0] with α hα
    rw [stripFourierRate_def]
    field_simp [hc.ne', (abs_pos.mpr hα).ne', (stripFourierFreq_pos c α hlam).ne']
  rw [show lam / c = (lam / c) / 1 by ring]
  exact (tendsto_const_nhds.div hfr one_ne_zero).congr' hev.symm

private lemma tendsto_stripFourierDenom_ratio_cocompact {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) :
    Tendsto (fun α : ℝ ↦
        stripFourierDenom L c lam α / (4 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c)))
      (cocompact ℝ) (𝓝 1) := by
  have hfr := tendsto_stripFourierFreq_ratio_cocompact hc hlam
  have hr := tendsto_stripFourierRate_cocompact hc hlam
  have hAPlus : Tendsto (fun α : ℝ ↦ stripFourierCoeffPlus c lam α / (4 * α ^ 2 * c ^ 2))
      (cocompact ℝ) (𝓝 1) := by
    have hev : (fun α : ℝ ↦ stripFourierCoeffPlus c lam α / (4 * α ^ 2 * c ^ 2)) =ᶠ[cocompact ℝ]
        fun α : ℝ ↦ ((stripFourierFreq c lam α / (|α| * c) + 1) / 2) ^ 2 := by
      filter_upwards [tendsto_abs_cocompact_atTop.eventually_gt_atTop 0] with α hα
      rw [stripFourierCoeffPlus_def, ← sq_abs α]; field_simp [hα.ne', hc.ne']; ring
    have hlim : Tendsto (fun α : ℝ ↦ ((stripFourierFreq c lam α / (|α| * c) + 1) / 2) ^ 2)
        (cocompact ℝ) (𝓝 (((1 + 1 : ℝ) / 2) ^ 2)) :=
      (((hfr.add tendsto_const_nhds).div_const 2).pow 2)
    have h1 : (((1 + 1 : ℝ) / 2) ^ 2) = 1 := by norm_num
    exact h1 ▸ (hlim.congr' hev.symm)
  have hAMinus : Tendsto (fun α : ℝ ↦ stripFourierCoeffMinus c lam α / (4 * α ^ 2 * c ^ 2))
      (cocompact ℝ) (𝓝 0) := by
    have hev : (fun α : ℝ ↦ stripFourierCoeffMinus c lam α / (4 * α ^ 2 * c ^ 2)) =ᶠ[cocompact ℝ]
        fun α : ℝ ↦ ((stripFourierFreq c lam α / (|α| * c) - 1) / 2) ^ 2 := by
      filter_upwards [tendsto_abs_cocompact_atTop.eventually_gt_atTop 0] with α hα
      rw [stripFourierCoeffMinus_def, ← sq_abs α]; field_simp [hα.ne', hc.ne']; ring
    have hlim : Tendsto (fun α : ℝ ↦ ((stripFourierFreq c lam α / (|α| * c) - 1) / 2) ^ 2)
        (cocompact ℝ) (𝓝 (((1 - 1 : ℝ) / 2) ^ 2)) :=
      (((hfr.sub tendsto_const_nhds).div_const 2).pow 2)
    have h0 : (((1 - 1 : ℝ) / 2) ^ 2) = 0 := by norm_num
    exact h0 ▸ (hlim.congr' hev.symm)
  have he1 : Tendsto (fun α : ℝ ↦ Real.exp ((stripFourierRate c lam α - lam / c) * L))
      (cocompact ℝ) (𝓝 1) := by
    have h0 := (hr.sub (tendsto_const_nhds (x := lam / c))).mul_const L
    rw [sub_self, zero_mul] at h0
    have hcomp := (Real.continuous_exp.tendsto 0).comp h0
    rw [Real.exp_zero] at hcomp
    exact hcomp
  have he2 : Tendsto (fun α : ℝ ↦ Real.exp (-(stripFourierRate c lam α + lam / c) * L))
      (cocompact ℝ) (𝓝 (Real.exp (-(lam / c + lam / c) * L))) :=
    (Real.continuous_exp.tendsto _).comp
      ((hr.add (tendsto_const_nhds (x := lam / c))).neg.mul_const L)
  have hsub := (hAPlus.mul he1).sub (hAMinus.mul he2)
  have hev : (fun α : ℝ ↦
      stripFourierDenom L c lam α / (4 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c))) =ᶠ[cocompact ℝ]
      fun α : ℝ ↦
        (stripFourierCoeffPlus c lam α / (4 * α ^ 2 * c ^ 2)) *
            Real.exp ((stripFourierRate c lam α - lam / c) * L) -
          (stripFourierCoeffMinus c lam α / (4 * α ^ 2 * c ^ 2)) *
            Real.exp (-(stripFourierRate c lam α + lam / c) * L) := by
    filter_upwards [tendsto_abs_cocompact_atTop.eventually_gt_atTop 0] with α hα
    have hα0 : α ≠ 0 := abs_pos.mp hα
    have hexp_ne : Real.exp (lam * L / c) ≠ 0 := (Real.exp_pos _).ne'
    have h_e1 : Real.exp (stripFourierRate c lam α * L) / Real.exp (lam * L / c) =
        Real.exp ((stripFourierRate c lam α - lam / c) * L) := by
      rw [← Real.exp_sub]; congr 1; ring
    have h_e2 : Real.exp (-stripFourierRate c lam α * L) / Real.exp (lam * L / c) =
        Real.exp (-(stripFourierRate c lam α + lam / c) * L) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [stripFourierDenom_def, sub_div,
      show stripFourierCoeffPlus c lam α * Real.exp (stripFourierRate c lam α * L) /
          (4 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c)) =
        (stripFourierCoeffPlus c lam α / (4 * α ^ 2 * c ^ 2)) *
          (Real.exp (stripFourierRate c lam α * L) / Real.exp (lam * L / c)) by ring,
      show stripFourierCoeffMinus c lam α * Real.exp (-stripFourierRate c lam α * L) /
          (4 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c)) =
        (stripFourierCoeffMinus c lam α / (4 * α ^ 2 * c ^ 2)) *
          (Real.exp (-stripFourierRate c lam α * L) / Real.exp (lam * L / c)) by ring,
      h_e1, h_e2]
  simpa only [mul_one, zero_mul, sub_zero] using hsub.congr' hev.symm

/-- Large-`|α|` asymptotic equivalence (`L555`) for `ũ₁`: for `y ∈ [0, L)`,
`ũ₁(α, y; z) / (λ² sinh(λ(L-y)/c) e^{iαz} / (2 α² c² e^{λL/c})) → 1` as `|α| → ∞`. -/
theorem tendsto_stripFourierU1_asymp_ratio_cocompact {L c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {y : ℝ} (hy : y ∈ Set.Ico 0 L) (z : ℝ) :
    Tendsto (fun α : ℝ ↦
        stripFourierU1 L c lam α y z /
          (((lam ^ 2 * Real.sinh (lam * (L - y) / c) /
              (2 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * α * z)))
      (cocompact ℝ) (𝓝 1) := by
  have hL : 0 < L := hy.1.trans_lt hy.2
  have harg : 0 < lam * (L - y) / c := div_pos (mul_pos hlam (sub_pos.mpr hy.2)) hc
  have hsinh_pos : 0 < Real.sinh (lam * (L - y) / c) := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -(lam * (L - y) / c) < lam * (L - y) / c
      by linarith)]
  have hden := tendsto_stripFourierDenom_ratio_cocompact (L := L) hc hlam
  have hsh : Tendsto (fun α : ℝ ↦
      Real.sinh (stripFourierRate c lam α * (L - y)) / Real.sinh (lam * (L - y) / c))
      (cocompact ℝ) (𝓝 1) := by
    have hlim := ((Real.continuous_sinh.tendsto _).comp
      ((tendsto_stripFourierRate_cocompact hc hlam).mul_const (L - y))).div_const
      (Real.sinh (lam * (L - y) / c))
    rw [show lam / c * (L - y) = lam * (L - y) / c by ring, div_self hsinh_pos.ne'] at hlim
    exact hlim
  have hreal : Tendsto (fun α : ℝ ↦
      (Real.sinh (stripFourierRate c lam α * (L - y)) / Real.sinh (lam * (L - y) / c)) /
        (stripFourierDenom L c lam α / (4 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c))))
      (cocompact ℝ) (𝓝 1) := by
    have h1 : (1 : ℝ) / 1 = 1 := by norm_num
    exact h1 ▸ (hsh.div hden one_ne_zero)
  have hev : (fun α : ℝ ↦
      stripFourierU1 L c lam α y z /
        (((lam ^ 2 * Real.sinh (lam * (L - y) / c) /
            (2 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * α * z))) =ᶠ[cocompact ℝ]
      fun α : ℝ ↦
        (((Real.sinh (stripFourierRate c lam α * (L - y)) / Real.sinh (lam * (L - y) / c)) /
          (stripFourierDenom L c lam α / (4 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c))) : ℝ) :
          ℂ) := by
    filter_upwards [tendsto_abs_cocompact_atTop.eventually_gt_atTop 0] with α hα
    have hα0 : α ≠ 0 := abs_pos.mp hα
    rw [stripFourierU1_of_ne_zero hα0, mul_div_mul_right _ _ (Complex.exp_ne_zero _),
      ← Complex.ofReal_div]
    congr 1
    have hexp_ne : Real.exp (lam * L / c) ≠ 0 := (Real.exp_pos _).ne'
    have hD_ne : stripFourierDenom L c lam α ≠ 0 :=
      (stripFourierDenom_pos hL hc hlam hα0).ne'
    field_simp [hlam.ne', hsinh_pos.ne', hα0, hc.ne', hexp_ne, hD_ne]
    ring
  have h1c : ((1 : ℝ) : ℂ) = 1 := by norm_num
  exact h1c ▸ (((Complex.continuous_ofReal.tendsto 1).comp hreal).congr' hev.symm)

private lemma tendsto_stripFourierU3_mul_cexp_neg_cocompact {L c lam : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hlam : 0 < lam) {y : ℝ} (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Tendsto (fun α : ℝ ↦
        stripFourierU3 L c lam α y z * Complex.exp (-Complex.I * α * z))
      (cocompact ℝ) (𝓝 ((Real.exp (-(lam * y) / c) : ℝ) : ℂ)) := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have hconst : (fun α : ℝ ↦
        stripFourierU3 L c lam α 0 z * Complex.exp (-Complex.I * α * z)) =
        fun _ ↦ ((Real.exp (-(lam * 0) / c) : ℝ) : ℂ) := by
      ext α
      rw [stripFourierU3_lower_bc hL hc hlam α z, ← Complex.exp_add,
        show Complex.I * (α : ℂ) * (z : ℂ) + -Complex.I * (α : ℂ) * (z : ℂ) = 0 by ring,
        Complex.exp_zero, mul_zero, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one]
    rw [hconst]
    exact tendsto_const_nhds
  · have hsub := tendsto_stripFourierU3_sub_singular_cocompact hc hlam hy0 hy.2 z
    have hmul : Tendsto (fun α : ℝ ↦
        (stripFourierU3 L c lam α y z -
          Complex.exp (((-(lam * y) / c : ℝ) : ℂ) + Complex.I * α * z)) *
          Complex.exp (-Complex.I * α * z))
        (cocompact ℝ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun α : ℝ ↦ ‖stripFourierU3 L c lam α y z -
          Complex.exp (((-(lam * y) / c : ℝ) : ℂ) + Complex.I * α * z)‖)
          (cocompact ℝ) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hsub
      refine h0.congr fun α ↦ ?_
      have hre : (-Complex.I * (α : ℂ) * (z : ℂ)).re = 0 := by simp
      have hne : ‖Complex.exp (-Complex.I * α * z)‖ = 1 := by
        rw [Complex.norm_exp, hre, Real.exp_zero]
      rw [norm_mul, hne, mul_one]
    have hadd := hmul.add (tendsto_const_nhds (x := ((Real.exp (-(lam * y) / c) : ℝ) : ℂ)))
    rw [zero_add] at hadd
    refine hadd.congr fun α ↦ ?_
    rw [sub_mul, Complex.exp_add, ← Complex.ofReal_exp,
      mul_assoc ((Real.exp (-(lam * y) / c) : ℝ) : ℂ), ← Complex.exp_add,
      show Complex.I * (α : ℂ) * (z : ℂ) + -Complex.I * (α : ℂ) * (z : ℂ) = 0 by ring,
      Complex.exp_zero, mul_one, sub_add_cancel]

/-- Large-`|α|` asymptotic equivalence (`\label{asym3}`, `L557`) for `ũ₃`: for `y ∈ [0, L]`,
`ũ₃(α, y; z) / exp(-λ y / c + i α z) → 1` as `|α| → ∞`. -/
theorem tendsto_stripFourierU3_asymp_ratio_cocompact {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {y : ℝ} (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Tendsto (fun α : ℝ ↦
        stripFourierU3 L c lam α y z /
          Complex.exp (((-(lam * y) / c : ℝ) : ℂ) + Complex.I * α * z))
      (cocompact ℝ) (𝓝 1) := by
  have hexp_ne : ((Real.exp (-(lam * y) / c) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hdiv := (tendsto_stripFourierU3_mul_cexp_neg_cocompact hL hc hlam hy z).div_const
    ((Real.exp (-(lam * y) / c) : ℝ) : ℂ)
  rw [div_self hexp_ne] at hdiv
  refine hdiv.congr fun α ↦ ?_
  rw [Complex.exp_add, ← Complex.ofReal_exp, div_mul_eq_div_div_swap]
  congr 1
  rw [div_eq_mul_inv, ← Complex.exp_neg, show -(Complex.I * (α : ℂ) * (z : ℂ)) =
    -Complex.I * (α : ℂ) * (z : ℂ) by ring]

private lemma tendsto_stripFourierU1_add_U3_asymp_ratio_cocompact {L c lam : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hlam : 0 < lam) {y : ℝ} (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Tendsto (fun α : ℝ ↦
        (stripFourierU1 L c lam α y z + stripFourierU3 L c lam α y z) /
          (((lam ^ 2 * Real.sinh (lam * (L - y) / c) /
              (2 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c)) +
              Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
            Complex.exp (Complex.I * α * z)))
      (cocompact ℝ) (𝓝 1) := by
  have hu1_zero : Tendsto (fun α : ℝ ↦
      stripFourierU1 L c lam α y z * Complex.exp (-Complex.I * α * z))
      (cocompact ℝ) (𝓝 0) := by
    let M : ℝ := max (lam * L / c) (lam ^ 2 / (2 * c ^ 2))
    have hinv_zero : Tendsto (fun α : ℝ ↦ M * (1 + α ^ 2)⁻¹) (cocompact ℝ) (𝓝 0) := by
      have hsq : Tendsto (fun α : ℝ ↦ 1 + α ^ 2) (cocompact ℝ) atTop := by
        have hsq' : Tendsto (fun α : ℝ ↦ 1 + ‖α‖ ^ 2) (cocompact ℝ) atTop :=
          tendsto_const_nhds.add_atTop
            ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
        simpa only [Real.norm_eq_abs, sq_abs] using hsq'
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsq)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun α ↦ ?_) hinv_zero
    have hre : (-Complex.I * (α : ℂ) * (z : ℂ)).re = 0 := by simp
    have hne : ‖Complex.exp (-Complex.I * α * z)‖ = 1 := by
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [norm_mul, hne, mul_one]
    exact norm_stripFourierU1_le hL hc hlam hy z α
  have hnum : Tendsto (fun α : ℝ ↦
      (stripFourierU1 L c lam α y z + stripFourierU3 L c lam α y z) *
        Complex.exp (-Complex.I * α * z))
      (cocompact ℝ) (𝓝 ((Real.exp (-(lam * y) / c) : ℝ) : ℂ)) := by
    simpa only [add_mul, zero_add] using
      hu1_zero.add (tendsto_stripFourierU3_mul_cexp_neg_cocompact hL hc hlam hy z)
  have hden_real : Tendsto (fun α : ℝ ↦
      lam ^ 2 * Real.sinh (lam * (L - y) / c) /
        (2 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c)) +
      Real.exp (-(lam * y) / c))
      (cocompact ℝ) (𝓝 (Real.exp (-(lam * y) / c))) := by
    have hsq_atTop : Tendsto (fun α : ℝ ↦
        2 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c)) (cocompact ℝ) atTop := by
      have h1 : Tendsto (fun α : ℝ ↦ |α| ^ 2) (cocompact ℝ) atTop :=
        (tendsto_pow_atTop two_ne_zero).comp tendsto_abs_cocompact_atTop
      have hpos : 0 < 2 * c ^ 2 * Real.exp (lam * L / c) := by positivity
      have heq : (fun α : ℝ ↦ |α| ^ 2 * (2 * c ^ 2 * Real.exp (lam * L / c))) =
          fun α : ℝ ↦ 2 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c) := by
        ext α; rw [sq_abs]; ring
      rw [← heq]
      exact h1.atTop_mul_const hpos
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop hsq_atTop).add tendsto_const_nhds
  have hden_c : Tendsto (fun α : ℝ ↦
      ((lam ^ 2 * Real.sinh (lam * (L - y) / c) /
          (2 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c)) +
          Real.exp (-(lam * y) / c) : ℝ) : ℂ))
      (cocompact ℝ) (𝓝 ((Real.exp (-(lam * y) / c) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hden_real
  have hexp_ne : ((Real.exp (-(lam * y) / c) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hq := hnum.div hden_c hexp_ne
  rw [div_self hexp_ne] at hq
  refine hq.congr fun α ↦ ?_
  dsimp only [Pi.div_apply]
  rw [div_eq_mul_inv ((stripFourierU1 L c lam α y z + _) * _),
    div_eq_mul_inv (stripFourierU1 L c lam α y z + _), mul_inv_rev,
    ← Complex.exp_neg, show -(Complex.I * (α : ℂ) * (z : ℂ)) =
      -Complex.I * (α : ℂ) * (z : ℂ) by ring]
  ring

/-- Large-`|α|` asymptotic equivalence (`L559`) for `ũ₀`: for `y ∈ [0, L]`,
`ũ₀(α, y; z) / ((λ / (2(λ + i c α))) [λ² sinh(λ(L-y)/c) / (2α²c²e^{λL/c}) + e^{-λy/c}] e^{iαz}) → 1`
as `|α| → ∞`. -/
theorem tendsto_stripFourierU0_asymp_ratio_cocompact {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {y : ℝ} (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Tendsto (fun α : ℝ ↦
        stripFourierU0 L c lam α y z /
          ((lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α)) *
            (((lam ^ 2 * Real.sinh (lam * (L - y) / c) /
                (2 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c)) +
                Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
              Complex.exp (Complex.I * α * z))))
      (cocompact ℝ) (𝓝 1) := by
  refine (tendsto_stripFourierU1_add_U3_asymp_ratio_cocompact hL hc hlam hy z).congr fun α ↦ ?_
  have hd : (lam : ℂ) + Complex.I * c * α ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hfac : (lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α)) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne') (mul_ne_zero two_ne_zero hd)
  rw [stripFourierU0_def, mul_div_mul_left _ _ hfac]

/-- Large-`|α|` asymptotic equivalence (`L560`) for `ũ₂`: for `y ∈ [0, L]`,
`ũ₂(α, y; z) / ((λ / (2(λ - i c α))) [λ² sinh(λ(L-y)/c) / (2α²c²e^{λL/c}) + e^{-λy/c}] e^{iαz}) → 1`
as `|α| → ∞`. -/
theorem tendsto_stripFourierU2_asymp_ratio_cocompact {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {y : ℝ} (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Tendsto (fun α : ℝ ↦
        stripFourierU2 L c lam α y z /
          ((lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α)) *
            (((lam ^ 2 * Real.sinh (lam * (L - y) / c) /
                (2 * α ^ 2 * c ^ 2 * Real.exp (lam * L / c)) +
                Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
              Complex.exp (Complex.I * α * z))))
      (cocompact ℝ) (𝓝 1) := by
  refine (tendsto_stripFourierU1_add_U3_asymp_ratio_cocompact hL hc hlam hy z).congr fun α ↦ ?_
  have hd : (lam : ℂ) - Complex.I * c * α ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hfac : (lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α)) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne') (mul_ne_zero two_ne_zero hd)
  rw [stripFourierU2_def, mul_div_mul_left _ _ hfac]

end StripFourierLargeAlphaAsymptotics

end Papers.arxiv_2605_05430

end
