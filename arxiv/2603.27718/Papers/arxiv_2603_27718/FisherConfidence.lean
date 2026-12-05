module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27718.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Quantile

/-!
# Fisher Combination Statistics, Coverage, and Integration by Parts

This module formalizes Section 4.1 (`secFormulation`, `eqConfSet`, `eqIntParts`,
`inducedRepl20261115.tex`, lines 288–310) of H. S. Battey and N. Reid, *Induced replication and the
assessment of models* (`arXiv:2603.27718v3`), under standard Lean axioms:
* Null laws of `negLogScore`, `fisherStatistic`, and `fisherCompStatistic`.
* Exact `1 - α` coverage of the two-sided confidence set `fisherConfidenceSet` and exact level `α`
  of `fisherRejectionSet` (`eqConfSet`).
* Integration-by-parts expectation, second-moment, and variance formulas for `negLogScore` on
  `(0, 1]` (`eqIntParts`), together with the `uniformMeasure 0 1` benchmark evaluation.
-/

public section

namespace Papers.arxiv_2603_27718

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped ENNReal NNReal Topology

/-! ### Section 4.1: Fisher combination statistics, coverage, and integration by parts -/

/-- Measurability of `negLogScore`. -/
theorem measurable_negLogScore : Measurable negLogScore :=
  negLogScore_def ▸ Real.measurable_log.neg

private theorem map_negLogScore_uniformMeasure :
    (uniformMeasure 0 1).map negLogScore = expMeasure 1 := by
  have : IsProbabilityMeasure ((uniformMeasure 0 1).map negLogScore) :=
    (Measure.isProbabilityMeasure_map_iff measurable_negLogScore.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  apply Measure.eq_of_cdf; ext x
  rw [Measure.cdf_map _ _ measurable_negLogScore.aemeasurable, cdf_expMeasure_eq zero_lt_one,
    Measure.real, uniformMeasure_apply]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  by_cases hx : 0 ≤ x
  · have hset : negLogScore ⁻¹' Iic x ∩ Ioc 0 1 = Icc (Real.exp (-x)) 1 := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, negLogScore_apply, mem_Ioc, mem_Icc]
      refine ⟨fun ⟨hl, hu0, hu1⟩ ↦ ⟨(Real.le_log_iff_exp_le hu0).mp (by linarith), hu1⟩,
        fun ⟨heu, hu1⟩ ↦ ⟨by linarith [(Real.le_log_iff_exp_le
          (lt_of_lt_of_le (Real.exp_pos _) heu)).mpr heu],
          lt_of_lt_of_le (Real.exp_pos _) heu, hu1⟩⟩
    rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal
      (by linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]),
      ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
  · have hset : negLogScore ⁻¹' Iic x ∩ Ioc 0 1 = ∅ := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, negLogScore_apply, mem_Ioc,
        mem_empty_iff_false, iff_false, not_and]
      exact fun hl hu0 hu1 ↦ by linarith [Real.log_nonpos hu0.le hu1]
    rw [hset, measure_empty, ENNReal.toReal_zero, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]

private theorem map_one_sub_uniformMeasure :
    (uniformMeasure 0 1).map (fun u ↦ 1 - u) = uniformMeasure 0 1 := by
  have hm : Measurable fun u : ℝ ↦ 1 - u := measurable_const.sub measurable_id
  have : IsProbabilityMeasure ((uniformMeasure 0 1).map (fun u ↦ 1 - u)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf; ext x
  rw [Measure.cdf_map _ _ hm.aemeasurable, cdf_uniformMeasure zero_lt_one, Measure.real,
    uniformMeasure_apply]
  simp only [sub_zero, div_one, ENNReal.ofReal_one, inv_one, one_mul]
  by_cases hx0 : x ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hx0).elim]
    have hsub : ((fun u : ℝ ↦ 1 - u) ⁻¹' Iic x) ∩ Ioc 0 1 ⊆ {1} := fun u ⟨hu, _, hu1⟩ ↦ by
      simp only [mem_preimage, mem_Iic] at hu; exact mem_singleton_iff.mpr (by linarith)
    rw [le_antisymm ((measure_mono hsub).trans (by simp)) (by positivity), ENNReal.toReal_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx0 h).elim]; push Not at hx0
    by_cases hx1 : 1 ≤ x
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx1).elim, inter_eq_self_of_subset_right
        (fun u hu ↦ by simp only [mem_preimage, mem_Iic]; linarith [hu.1]),
        Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx1 h).elim]; push Not at hx1
      have hset : ((fun u : ℝ ↦ 1 - u) ⁻¹' Iic x) ∩ Ioc 0 1 = Icc (1 - x) 1 := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Icc]
        exact ⟨fun ⟨hu, _, hu1⟩ ↦ ⟨by linarith, hu1⟩,
          fun ⟨hu, hu1⟩ ↦ ⟨by linarith, by linarith, hu1⟩⟩
      rw [hset, Real.volume_Icc, show 1 - (1 - x) = x by ring, ENNReal.toReal_ofReal hx0.le]

/-- Applying `negLogScore` to a standard uniform random variable yields `expMeasure 1`. -/
theorem hasLaw_negLogScore_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    (hU : HasLaw U (uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ negLogScore (U ω)) (expMeasure 1) P :=
  (MeasurePreserving.hasLaw ⟨measurable_negLogScore, map_negLogScore_uniformMeasure⟩).fun_comp hU

/-- Twice `negLogScore` of a standard uniform random variable follows `chiSquaredMeasure 2`. -/
theorem hasLaw_two_mul_negLogScore_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ 2 * negLogScore (U ω)) (chiSquaredMeasure 2) P := by
  have hmap : (expMeasure 1).map (2 * ·) = chiSquaredMeasure 2 := by
    rw [expMeasure_map_const_mul zero_lt_two, chiSquaredMeasure_two]
  exact (MeasurePreserving.hasLaw ⟨measurable_const.mul measurable_id, hmap⟩).fun_comp
    (hasLaw_negLogScore_uniform hU)

/-- Reflecting a standard uniform random variable by `1 - ·` preserves `uniformMeasure 0 1`. -/
theorem hasLaw_one_sub_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    (hU : HasLaw U (uniformMeasure 0 1) P) : HasLaw (fun ω ↦ 1 - U ω) (uniformMeasure 0 1) P :=
  (MeasurePreserving.hasLaw
    ⟨measurable_const.sub measurable_id, map_one_sub_uniformMeasure⟩).fun_comp hU

/-- Expression of `fisherStatistic u` as the sum `∑ j, 2 * negLogScore (u j)`. -/
theorem fisherStatistic_eq_sum_two_mul_negLogScore {m : ℕ} (u : Fin m → ℝ) :
    fisherStatistic u = ∑ j, 2 * negLogScore (u j) := by
  rw [fisherStatistic_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [negLogScore_apply]; ring

/-- Independent standard uniform replicates give `fisherStatistic` law `χ²_{2m}`. -/
theorem hasLaw_fisherStatistic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {U : Fin m → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ fisherStatistic (fun j ↦ U j ω)) (chiSquaredMeasure (2 * m)) P := by
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared
    (hindep.comp (fun _ u ↦ 2 * negLogScore u)
      (fun _ ↦ measurable_const.mul measurable_negLogScore))
    (k := fun _ ↦ 2) (fun j ↦ hasLaw_two_mul_negLogScore_uniform (hlaw j))
  rw [show (∑ _ : Fin m, (2 : ℝ)) = 2 * (m : ℝ) by simp [mul_comm]] at hsum
  exact hsum.congr (Filter.Eventually.of_forall fun ω ↦
    fisherStatistic_eq_sum_two_mul_negLogScore (fun j ↦ U j ω))

/-- Independent standard uniform replicates give `fisherCompStatistic` law `χ²_{2m}`. -/
theorem hasLaw_fisherCompStatistic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {U : Fin m → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ fisherCompStatistic (fun j ↦ U j ω)) (chiSquaredMeasure (2 * m)) P :=
  (hasLaw_fisherStatistic (hindep.comp (fun _ (u : ℝ) ↦ 1 - u)
    (fun _ ↦ measurable_const.sub measurable_id))
    (fun j ↦ hasLaw_one_sub_uniform (hlaw j))).congr (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Exact `1 - α` coverage of `fisherConfidenceSet` for `m ≥ 1` independent uniform scores. -/
theorem measureReal_mem_fisherConfidenceSet {Ω Ψ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 1 ≤ m) {U : Ψ → Fin m → Ω → ℝ} {ψ_star : Ψ} {α : ℝ} (hα : α ∈ Ioo 0 1)
    (hindep : iIndepFun (U ψ_star) P) (hlaw : ∀ j, HasLaw (U ψ_star j) (uniformMeasure 0 1) P) :
    P.real {ω | ψ_star ∈ fisherConfidenceSet (fun ψ j ↦ U ψ j ω) α} = 1 - α := by
  have hk_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  let ν := chiSquaredMeasure ((2 * m : ℕ) : ℝ)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  have : NullSingletonClass ν := nullSingletonClass_chiSquaredMeasure hk_pos
  have hR : HasLaw (fun ω ↦ fisherStatistic (fun j ↦ U ψ_star j ω)) ν P := by
    simpa [ν, Nat.cast_mul] using hasLaw_fisherStatistic hindep hlaw
  have hW := (MeasurePreserving.hasLaw
    ⟨(monotone_cdf ν).measurable, Measure.cdf_map_eq_volume_restrict ν⟩).fun_comp hR
  have hset : {ω | ψ_star ∈ fisherConfidenceSet (fun ψ j ↦ U ψ j ω) α} =
      {ω | cdf ν (fisherStatistic (fun j ↦ U ψ_star j ω)) ∈ Ioo (α / 2) (1 - α / 2)} := by
    ext ω; simp only [mem_ofPred_eq, mem_fisherConfidenceSet_iff, fisherTwoSidedTail_apply,
      chiSqCdf_apply, mem_Ioo, lt_inf_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  rw [hset, hW.measureReal_eq (p := (· ∈ Ioo (α / 2) (1 - α / 2))) measurableSet_Ioo]
  change (volume.restrict (Icc (0 : ℝ) 1)).real (Ioo (α / 2) (1 - α / 2)) = 1 - α
  have hsub : Ioo (α / 2) (1 - α / 2) ⊆ Icc (0 : ℝ) 1 :=
    fun _ hw ↦ ⟨by linarith [hα.1, hw.1], by linarith [hα.1, hw.2]⟩
  rw [Measure.real, Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
    Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hα.2])]; ring

/-- Exact level `α` of `fisherRejectionSet` under `m ≥ 1` independent uniform replicates. -/
theorem measureReal_mem_fisherRejectionSet {Ω Ψ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 1 ≤ m) {U : Ψ → Fin m → Ω → ℝ} {ψ_star : Ψ} {α : ℝ} (hα : α ∈ Ioo 0 1)
    (hindep : iIndepFun (U ψ_star) P) (hlaw : ∀ j, HasLaw (U ψ_star j) (uniformMeasure 0 1) P) :
    P.real {ω | ψ_star ∈ fisherRejectionSet (fun ψ j ↦ U ψ j ω) α} = α := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hm_cdf : Measurable (chiSqCdf (2 * m)) := chiSqCdf_def _ ▸ (monotone_cdf _).measurable
  have hm_tail : Measurable (fisherTwoSidedTail m) :=
    fisherTwoSidedTail_def m ▸ hm_cdf.min (measurable_const.sub hm_cdf)
  have h_nm : NullMeasurableSet {ω | ψ_star ∈ fisherConfidenceSet (fun ψ j ↦ U ψ j ω) α} P := by
    rw [show {ω | ψ_star ∈ fisherConfidenceSet (fun ψ j ↦ U ψ j ω) α} =
        (fun ω ↦ fisherStatistic (fun j ↦ U ψ_star j ω)) ⁻¹'
          (fisherTwoSidedTail m ⁻¹' Ioi (α / 2)) by ext ω; simp]
    exact (hasLaw_fisherStatistic hindep hlaw).aemeasurable.nullMeasurable
      (hm_tail measurableSet_Ioi)
  have hcompl : {ω | ψ_star ∈ fisherRejectionSet (fun ψ j ↦ U ψ j ω) α} =
      {ω | ψ_star ∈ fisherConfidenceSet (fun ψ j ↦ U ψ j ω) α}ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_fisherRejectionSet_iff,
      mem_fisherConfidenceSet_iff, not_lt]
  rw [hcompl, probReal_compl_eq_one_sub₀ h_nm,
    measureReal_mem_fisherConfidenceSet hm hα hindep hlaw]; ring

private theorem integral_antideriv_eq_setIntegral_mul_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Ioc 0 1)ᶜ = 0) {F dF : ℝ → ℝ} (hintF : Integrable F μ)
    (hF_nn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ F x) (hF1 : F 1 = 0) (hdF_meas : Measurable dF)
    (hdF_cont : ∀ x ∈ Ioo (0 : ℝ) 1, ContinuousOn dF (Icc x 1))
    (hdF_nn : ∀ w ∈ Ioc (0 : ℝ) 1, 0 ≤ dF w)
    (hftc : ∀ x ∈ Ioo (0 : ℝ) 1, ∫ w in x..1, dF w = F x) :
    ∫ x, F x ∂μ = ∫ u in Ioo 0 1, dF u * cdf μ u := by
  have hres : μ.restrict (Ioc 0 1) = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  have hsub0 : Iic (0 : ℝ) ⊆ (Ioc 0 1)ᶜ := fun _ hx h ↦ not_lt_of_ge hx h.1
  have hIoc_cdf : ∀ u > 0, μ (Ioc 0 u) = ENNReal.ofReal (cdf μ u) := fun u hu ↦ by
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 u) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
    rw [cdf_eq_real, Measure.real, ← Iic_union_Ioc_eq_Iic hu.le,
      measure_union hdisj measurableSet_Ioc, measure_mono_null hsub0 hsupp, zero_add,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.1 ≤ p.2 then ENNReal.ofReal (dF p.2) else 0
  have hK : Measurable K := (hdF_meas.comp measurable_snd).ennreal_ofReal.ite
    (measurableSet_le measurable_fst measurable_snd) measurable_const
  have h_lhs : ∫⁻ x, ENNReal.ofReal (F x) ∂μ =
      ∫⁻ x in Ioc 0 1, ∫⁻ u in Ioo 0 1, K (x, u) ∂volume ∂μ := by
    nth_rw 1 [← hres]; refine setLIntegral_congr_fun (μ := μ) measurableSet_Ioc fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [hF1, ENNReal.ofReal_zero, setLIntegral_congr_fun measurableSet_Ioo
        (fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hu.2 h).elim), lintegral_zero]
    · have hsub : ∀ u ∈ Ioo (0 : ℝ) 1,
          K (x, u) = (Ico x 1).indicator (fun w ↦ ENNReal.ofReal (dF w)) u := fun u hu ↦ by
        simp only [K, indicator, mem_Ico]; by_cases hxu : x ≤ u <;> simp [hxu, hu.2]
      rw [setLIntegral_congr_fun measurableSet_Ioo hsub, lintegral_indicator measurableSet_Ico,
        Measure.restrict_restrict measurableSet_Ico,
        inter_eq_self_of_subset_left (Ico_subset_Ioo_left hx.1),
        Measure.restrict_congr_set Ico_ae_eq_Ioc]
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc x 1)] dF := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        exact hdF_nn w ⟨hx.1.trans hw.1, hw.2⟩
      rw [← ofReal_integral_eq_lintegral_ofReal
          ((hdF_cont x ⟨hx.1, hx1⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hnn,
        ← intervalIntegral.integral_of_le hx1.le, hftc x ⟨hx.1, hx1⟩]
  have h_rhs : ∫⁻ u in Ioo 0 1, ∫⁻ x in Ioc 0 1, K (x, u) ∂μ ∂volume =
      ∫⁻ u in Ioo 0 1, ENNReal.ofReal (dF u * cdf μ u) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [setLIntegral_congr_fun (μ := μ) measurableSet_Ioc
        (fun x _ ↦ by simp only [K, indicator, mem_Iic] : ∀ x ∈ Ioc (0 : ℝ) 1,
          K (x, u) = (Iic u).indicator (fun _ ↦ ENNReal.ofReal (dF u)) x),
      lintegral_indicator measurableSet_Iic, lintegral_const,
      Measure.restrict_restrict measurableSet_Iic, Measure.restrict_apply_univ,
      Iic_inter_Ioc_of_le hu.2.le, hIoc_cdf u hu.1,
      ← ENNReal.ofReal_mul (hdF_nn u ⟨hu.1, hu.2.le⟩)]
  have hnnF : 0 ≤ᵐ[μ] F := by filter_upwards [ae_iff.mpr hsupp] with x hx using hF_nn x hx
  have hnnR : 0 ≤ᵐ[volume.restrict (Ioo 0 1)] fun u ↦ dF u * cdf μ u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_nonneg (hdF_nn u ⟨hu.1, hu.2.le⟩) (cdf_nonneg μ u)
  rw [integral_eq_lintegral_of_nonneg_ae hnnR
      (hdF_meas.mul (monotone_cdf μ).measurable).aestronglyMeasurable,
    ← h_rhs, ← lintegral_lintegral_swap hK.aemeasurable, ← h_lhs,
    ← ofReal_integral_eq_lintegral_ofReal hintF hnnF,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnnF)]

/-- Integration-by-parts expectation formula for `negLogScore` on `(0, 1]`. -/
theorem integral_negLogScore_eq_setIntegral_cdf_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Ioc 0 1)ᶜ = 0) (hint : Integrable negLogScore μ) :
    ∫ u, negLogScore u ∂μ = ∫ u in Ioo 0 1, cdf μ u / u := by
  rw [integral_antideriv_eq_setIntegral_mul_cdf hsupp hint
    (fun x hx ↦ by rw [negLogScore_apply]; linarith [Real.log_nonpos hx.1.le hx.2])
    (by simp [negLogScore_apply]) measurable_inv
    (fun x hx ↦ continuousOn_inv₀.mono fun w hw ↦
      mem_compl_singleton_iff.mpr (lt_of_lt_of_le hx.1 hw.1).ne')
    (fun w hw ↦ inv_nonneg.mpr hw.1.le)
    (fun x hx ↦ by rw [integral_inv_of_pos hx.1 zero_lt_one, one_div, Real.log_inv,
      negLogScore_apply])]
  simp_rw [inv_mul_eq_div]

/-- Interval-integral form of the integration-by-parts expectation identity for `negLogScore`. -/
theorem integral_negLogScore_eq_intervalIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Ioc 0 1)ᶜ = 0) (hint : Integrable negLogScore μ) :
    ∫ u, negLogScore u ∂μ = ∫ u in (0 : ℝ)..1, cdf μ u / u := by
  rw [integral_negLogScore_eq_setIntegral_cdf_div hsupp hint,
    intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

/-- Integration-by-parts second-moment formula for `negLogScore` on `(0, 1]`. -/
theorem integral_sq_negLogScore_eq_setIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Ioc 0 1)ᶜ = 0) (hint : Integrable (fun u ↦ negLogScore u ^ 2) μ) :
    ∫ u, negLogScore u ^ 2 ∂μ = -2 * ∫ u in Ioo 0 1, Real.log u * cdf μ u / u := by
  have hdF_meas : Measurable (fun w : ℝ ↦ -2 * Real.log w / w) :=
    (measurable_const.mul Real.measurable_log).div measurable_id
  have hdF_cont : ∀ x ∈ Ioo (0 : ℝ) 1, ContinuousOn (fun w ↦ -2 * Real.log w / w) (Icc x 1) :=
    fun x hx ↦ ((continuousOn_const.mul (Real.continuousOn_log.mono fun w (hw : w ∈ Icc x 1) ↦
      mem_compl_singleton_iff.mpr (lt_of_lt_of_le hx.1 hw.1).ne')).div continuousOn_id
      fun w hw ↦ (lt_of_lt_of_le hx.1 hw.1).ne')
  rw [integral_antideriv_eq_setIntegral_mul_cdf hsupp hint (fun _ _ ↦ sq_nonneg _)
    (by simp [negLogScore_apply]) hdF_meas hdF_cont
    (fun w hw ↦ div_nonneg (by linarith [Real.log_nonpos hw.1.le hw.2]) hw.1.le)
    (fun x hx ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w ↦ -(Real.log w ^ 2))]
      · simp [negLogScore_apply]
      · intro w hw; rw [uIcc_of_le hx.2.le] at hw
        convert ((Real.hasDerivAt_log (lt_of_lt_of_le hx.1 hw.1).ne').pow 2).neg using 1; ring
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le).mpr
          ((hdF_cont x hx).integrableOn_Icc.mono_set Ioc_subset_Icc_self)),
    ← integral_const_mul]
  congr 1; ext u; ring

/-- Integration-by-parts variance formula for `negLogScore` under an `L²` law on `(0, 1]`. -/
theorem variance_negLogScore_eq_setIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Ioc 0 1)ᶜ = 0) (hmem : MemLp negLogScore 2 μ) :
    variance negLogScore μ =
      -2 * (∫ u in Ioo 0 1, Real.log u * cdf μ u / u) - (∫ u in Ioo 0 1, cdf μ u / u) ^ 2 := by
  rw [variance_eq_sub hmem]; change (∫ u, negLogScore u ^ 2 ∂μ) - (∫ u, negLogScore u ∂μ) ^ 2 = _
  rw [integral_sq_negLogScore_eq_setIntegral hsupp hmem.integrable_sq,
    integral_negLogScore_eq_setIntegral_cdf_div hsupp (hmem.integrable one_le_two)]

/-- Null benchmark evaluation of the integration-by-parts mean and variance integrals. -/
theorem uniformMeasure_intParts_benchmark :
    (∫ u in Ioo 0 1, cdf (uniformMeasure 0 1) u / u) = 1 ∧
      -2 * (∫ u in Ioo 0 1, Real.log u * cdf (uniformMeasure 0 1) u / u) -
          (∫ u in Ioo 0 1, cdf (uniformMeasure 0 1) u / u) ^ 2 = 1 := by
  have hsupp : (uniformMeasure 0 1) (Ioc 0 1)ᶜ = 0 := by
    rw [uniformMeasure_apply, compl_inter_self, measure_empty, mul_zero]
  have hlaw : HasLaw negLogScore (expMeasure 1) (uniformMeasure 0 1) :=
    hasLaw_negLogScore_uniform HasLaw.id
  have hmem := hlaw.memLp (memLp_id_expMeasure zero_lt_one)
  refine ⟨?_, ?_⟩
  · rw [← integral_negLogScore_eq_setIntegral_cdf_div hsupp (hmem.integrable one_le_two),
      hlaw.integral_eq, integral_id_expMeasure zero_lt_one, inv_one]
  · rw [← variance_negLogScore_eq_setIntegral hsupp hmem, hlaw.variance_eq,
      variance_id_expMeasure zero_lt_one]; norm_num

end Papers.arxiv_2603_27718
