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

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2603_27718.Defs
public import Papers.arxiv_2603_27718.FisherConfidence
import Mathlib.Probability.CentralLimitTheorem
import Papers.arxiv_2603_27718.GaussianWeakConvergence
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Power-Law Perturbation Family, Moments, Chernoff Bounds, and CLT Calibration

This module formalizes Section 4.2 (`secTwo`, `eqPara`, `eqMoments`, `eqMarkov`,
`eqStandardisation`, `inducedRepl20261115.tex`, lines 313–360) and Appendix B (`secMarkov`,
`inducedRepl20261115.tex`, lines 952–961) of H. S. Battey and N. Reid, *Induced replication and
the assessment of models* (`arXiv:2603.27718v3`), under standard Lean axioms:
* Normalization, `ϑ = 0` specialization, pointwise limit, and `expMeasure (1 - ϑ)` score law of
  `powerPerturbMeasure ϑ`.
* Moment formulas (`Γ(k + 1) / (1 - ϑ) ^ k`) and mean/variance comparisons against `χ²_{2m}`.
* MGF and Chernoff lower bounds (`eqMarkov`) with their three qualitative regimes (`ϑ = 0`,
  `ϑ j₀ → 1⁻`, and exponential decay) and asymptotic non-coverage of `fisherConfidenceSet`
  (`tendsto_measureReal_mem_fisherConfidenceSet_zero`).
* Aggregate score mean `fisherMeanSum`, root-sum-variance `fisherStdSum`, non-parametric
  Lindeberg–Feller and i.i.d. CLTs, uniform Pólya tail approximation
  (`tendsto_measureReal_fisherStatistic_ge_clt`), and CLT calibration (`eqStandardisation`).
-/

public section

namespace Papers.arxiv_2603_27718

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped ENNReal NNReal Topology

/-! ### Section 4.2 & Appendix B: Power-perturbation family, moments, and Chernoff bounds -/

private theorem measurable_powerPerturbPDFReal (ϑ : ℝ) : Measurable (powerPerturbPDFReal ϑ) :=
  powerPerturbPDFReal_def ϑ ▸
    (measurable_const.mul (measurable_id.pow_const (-ϑ))).ite measurableSet_Ioo measurable_const

private theorem powerPerturbPDFReal_nonneg {ϑ : ℝ} (hϑ : ϑ < 1) (u : ℝ) :
    0 ≤ powerPerturbPDFReal ϑ u := by
  rw [powerPerturbPDFReal_apply]; split_ifs with hu
  · exact mul_nonneg (by linarith) (Real.rpow_nonneg hu.1.le _)
  · exact le_rfl

/-- For every `ϑ < 1`, `(1 - ϑ) u ^ (-ϑ)` integrates to `1` over `(0, 1)`. -/
theorem setIntegral_powerPerturb_eq_one {ϑ : ℝ} (hϑ : ϑ < 1) :
    ∫ u in Ioo 0 1, (1 - ϑ) * u ^ (-ϑ) = 1 := by
  have h_pos : 0 < -ϑ + 1 := by linarith
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    Real.zero_rpow h_pos.ne']
  field_simp [h_pos.ne']; ring

/-- For every `ϑ < 1`, `powerPerturbMeasure ϑ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_powerPerturbMeasure {ϑ : ℝ} (hϑ : ϑ < 1) :
    IsProbabilityMeasure (powerPerturbMeasure ϑ) := by
  constructor
  rw [powerPerturbMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h_eq : ∫ u, powerPerturbPDFReal ϑ u = 1 := by
    rw [show powerPerturbPDFReal ϑ = (Ioo (0 : ℝ) 1).indicator (fun u ↦ (1 - ϑ) * u ^ (-ϑ)) by
        ext u; simp [powerPerturbPDFReal_apply, indicator],
      integral_indicator measurableSet_Ioo, setIntegral_powerPerturb_eq_one hϑ]
  have hint : Integrable (powerPerturbPDFReal ϑ) := by
    contrapose! h_eq; rw [integral_undef h_eq]; exact zero_ne_one
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (powerPerturbPDFReal_nonneg hϑ)), h_eq, ENNReal.ofReal_one]

/-- At `ϑ = 0`, `powerPerturbMeasure 0` coincides with `uniformMeasure 0 1`. -/
theorem powerPerturbMeasure_zero : powerPerturbMeasure 0 = uniformMeasure 0 1 := by
  rw [powerPerturbMeasure_def, uniformMeasure_eq_withDensity]; refine withDensity_congr_ae ?_
  filter_upwards [Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)] with u hu
  rw [uniformPDF_eq_ofReal_uniformPDFReal, powerPerturbPDFReal_apply]
  by_cases hmem : u ∈ Ioo (0 : ℝ) 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim, uniformPDFReal_of_mem (hu.mp hmem)]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hmem h).elim, uniformPDFReal_of_notMem (mt hu.mpr hmem)]

/-- Pointwise convergence of `powerPerturbPDFReal ϑ u` to `1` as `ϑ → 0` for `u ∈ (0, 1)`. -/
theorem tendsto_powerPerturbPDFReal_zero {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ϑ ↦ powerPerturbPDFReal ϑ u) (𝓝 0) (𝓝 1) := by
  rw [show (fun ϑ ↦ powerPerturbPDFReal ϑ u) = fun ϑ ↦ (1 - ϑ) * u ^ (-ϑ) by
    ext ϑ; rw [powerPerturbPDFReal_apply, ite_eq_left_iff.mpr fun h ↦ (h hu).elim]]
  have hc : Continuous fun ϑ : ℝ ↦ (1 - ϑ) * u ^ (-ϑ) :=
    (continuous_const.sub continuous_id).mul
      (continuous_const.rpow continuous_id.neg fun _ ↦ Or.inl hu.1.ne')
  simpa using hc.tendsto 0

private theorem powerPerturbMeasure_real_eq {ϑ : ℝ} (hϑ : ϑ < 1) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (powerPerturbMeasure ϑ).real s = ∫ u in s ∩ Ioo 0 1, (1 - ϑ) * u ^ (-ϑ) := by
  have : IsProbabilityMeasure (powerPerturbMeasure ϑ) :=
    isProbabilityMeasure_powerPerturbMeasure hϑ
  rw [show (powerPerturbMeasure ϑ).real s = ∫ u in s, (1 : ℝ) ∂powerPerturbMeasure ϑ by
      rw [setIntegral_const, smul_eq_mul, mul_one], ← integral_indicator hs,
    powerPerturbMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (measurable_powerPerturbPDFReal ϑ).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_indicator (hs.inter measurableSet_Ioo)]
  congr 1; ext u; rw [ENNReal.toReal_ofReal (powerPerturbPDFReal_nonneg hϑ u), smul_eq_mul,
    powerPerturbPDFReal_apply]
  by_cases hu : u ∈ s <;> by_cases hI : u ∈ Ioo (0 : ℝ) 1 <;> simp [indicator, hu, hI]

private theorem map_negLogScore_powerPerturbMeasure {ϑ : ℝ} (hϑ : ϑ < 1) :
    (powerPerturbMeasure ϑ).map negLogScore = expMeasure (1 - ϑ) := by
  have : IsProbabilityMeasure (powerPerturbMeasure ϑ) :=
    isProbabilityMeasure_powerPerturbMeasure hϑ
  have : IsProbabilityMeasure ((powerPerturbMeasure ϑ).map negLogScore) :=
    (Measure.isProbabilityMeasure_map_iff measurable_negLogScore.aemeasurable).mpr inferInstance
  have hr : 0 < 1 - ϑ := by linarith
  have : IsProbabilityMeasure (expMeasure (1 - ϑ)) := isProbabilityMeasure_expMeasure hr
  apply Measure.eq_of_cdf; ext q
  rw [Measure.cdf_map _ _ measurable_negLogScore.aemeasurable, cdf_expMeasure_eq hr,
    powerPerturbMeasure_real_eq hϑ (measurable_negLogScore measurableSet_Iic)]
  by_cases hq : 0 < q
  · have hexp : Real.exp (-q) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
    have hset : negLogScore ⁻¹' Iic q ∩ Ioo 0 1 = Ico (Real.exp (-q)) 1 := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, negLogScore_apply, mem_Ioo, mem_Ico]
      refine ⟨fun ⟨hl, hu0, hu1⟩ ↦ ⟨(Real.le_log_iff_exp_le hu0).mp (by linarith), hu1⟩,
        fun ⟨heu, hu1⟩ ↦ ⟨by linarith [(Real.le_log_iff_exp_le
          (lt_of_lt_of_le hexp.1 heu)).mpr heu], lt_of_lt_of_le hexp.1 heu, hu1⟩⟩
    rw [ite_eq_left_iff.mpr fun h ↦ (h hq.le).elim, hset,
      Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hexp.2.le,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < -ϑ)),
      Real.one_rpow, ← Real.exp_mul, show -ϑ + 1 = 1 - ϑ by ring]
    field_simp [hr.ne']
  · have hset : negLogScore ⁻¹' Iic q ∩ Ioo 0 1 = ∅ := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, negLogScore_apply, mem_Ioo,
        mem_empty_iff_false, iff_false, not_and]
      exact fun hl hu0 hu1 ↦ hq (by linarith [Real.log_neg hu0 hu1])
    rw [hset, setIntegral_empty]; split_ifs with hq0
    · rw [le_antisymm (le_of_not_gt hq) hq0, mul_zero, neg_zero, Real.exp_zero, sub_self]
    · rfl

/-- If `U` follows `powerPerturbMeasure ϑ` (`ϑ < 1`), `negLogScore ∘ U` has law `Exp(1 - ϑ)`. -/
theorem hasLaw_negLogScore_powerPerturb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ϑ : ℝ}
    (hϑ : ϑ < 1) {U : Ω → ℝ} (hU : HasLaw U (powerPerturbMeasure ϑ) P) :
    HasLaw (fun ω ↦ negLogScore (U ω)) (expMeasure (1 - ϑ)) P :=
  (MeasurePreserving.hasLaw
    ⟨measurable_negLogScore, map_negLogScore_powerPerturbMeasure hϑ⟩).fun_comp hU

private theorem hasLaw_two_mul_negLogScore_powerPerturb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ϑ : ℝ} (hϑ : ϑ < 1) {U : Ω → ℝ} (hU : HasLaw U (powerPerturbMeasure ϑ) P) :
    HasLaw (fun ω ↦ 2 * negLogScore (U ω)) (expMeasure ((1 - ϑ) / 2)) P :=
  (MeasurePreserving.hasLaw
    ⟨measurable_const.mul measurable_id, expMeasure_map_const_mul zero_lt_two⟩).fun_comp
    (hasLaw_negLogScore_powerPerturb hϑ hU)

private theorem fisherStatistic_fun_eq_sum {Ω : Type*} {m : ℕ} (U : Fin m → Ω → ℝ) :
    (fun ω ↦ fisherStatistic (fun j ↦ U j ω)) = ∑ j, fun ω ↦ 2 * negLogScore (U j ω) := by
  ext ω; simp only [Finset.sum_apply]
  exact fisherStatistic_eq_sum_two_mul_negLogScore (fun j ↦ U j ω)

/-- Integral formula for the `k`-th moment of `negLogScore` under `powerPerturbMeasure ϑ`. -/
theorem integral_pow_negLogScore_powerPerturb_eq_setIntegral {ϑ : ℝ} (hϑ : ϑ < 1) (k : ℕ) :
    ∫ u, negLogScore u ^ k ∂powerPerturbMeasure ϑ =
      (1 - ϑ) * ∫ u in Ioo 0 1, (-Real.log u) ^ k * u ^ (-ϑ) := by
  rw [powerPerturbMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_powerPerturbPDFReal ϑ).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hind : (fun u ↦ (ENNReal.ofReal (powerPerturbPDFReal ϑ u)).toReal • negLogScore u ^ k) =
      (Ioo (0 : ℝ) 1).indicator (fun u ↦ (1 - ϑ) * ((-Real.log u) ^ k * u ^ (-ϑ))) := by
    ext u; rw [ENNReal.toReal_ofReal (powerPerturbPDFReal_nonneg hϑ u), smul_eq_mul,
      powerPerturbPDFReal_apply, negLogScore_apply]
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp only [hu, ↓reduceIte, indicator_of_mem]; ring
    · simp [hu]
  rw [hind, integral_indicator measurableSet_Ioo, integral_const_mul]

/-- Closed-form `k`-th moment `Γ(k + 1) / (1 - ϑ) ^ k` under `powerPerturbMeasure ϑ`. -/
theorem integral_pow_negLogScore_powerPerturb_eq_gamma {ϑ : ℝ} (hϑ : ϑ < 1) (k : ℕ) :
    ∫ u, negLogScore u ^ k ∂powerPerturbMeasure ϑ = Real.Gamma ((k : ℝ) + 1) / (1 - ϑ) ^ k := by
  rw [show (∫ u, negLogScore u ^ k ∂powerPerturbMeasure ϑ) = ∫ q, q ^ k ∂expMeasure (1 - ϑ) from
      (hasLaw_negLogScore_powerPerturb hϑ HasLaw.id).integral_comp (f := fun q : ℝ ↦ q ^ k)
        (measurable_id.pow_const k).aestronglyMeasurable,
    integral_pow_expMeasure (by linarith) k, Real.Gamma_nat_eq_factorial]

/-- Expectation of `fisherStatistic` under `powerPerturbMeasure (ϑ j)` replicates. -/
theorem integral_fisherStatistic_powerPerturb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {ϑ : Fin m → ℝ} (hϑ : ∀ j, ϑ j ∈ Ioo 0 1) {U : Fin m → Ω → ℝ}
    (hlaw : ∀ j, HasLaw (U j) (powerPerturbMeasure (ϑ j)) P) :
    ∫ ω, fisherStatistic (fun j ↦ U j ω) ∂P = 2 * ∑ j, (1 - ϑ j)⁻¹ := by
  have hX (j : Fin m) := hasLaw_two_mul_negLogScore_powerPerturb (hϑ j).2 (hlaw j)
  have hint (j : Fin m) : Integrable (fun ω ↦ 2 * negLogScore (U j ω)) P := by
    have hr : 0 < (1 - ϑ j) / 2 := by linarith [(hϑ j).2]
    have : IsProbabilityMeasure (expMeasure ((1 - ϑ j) / 2)) := isProbabilityMeasure_expMeasure hr
    exact (hX j).integrable ((memLp_id_expMeasure hr).integrable one_le_two)
  rw [show (fun ω ↦ fisherStatistic (fun j ↦ U j ω)) = fun ω ↦ ∑ j, 2 * negLogScore (U j ω) from
      funext fun ω ↦ fisherStatistic_eq_sum_two_mul_negLogScore (fun j ↦ U j ω),
    integral_finsetSum Finset.univ fun j _ ↦ hint j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : 0 < 1 - ϑ j := by linarith [(hϑ j).2]
  rw [(hX j).integral_eq, integral_id_expMeasure (half_pos h1)]; field_simp [h1.ne']

/-- Variance of `fisherStatistic` under independent `powerPerturbMeasure (ϑ j)` replicates. -/
theorem variance_fisherStatistic_powerPerturb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {ϑ : Fin m → ℝ} (hϑ : ∀ j, ϑ j ∈ Ioo 0 1) {U : Fin m → Ω → ℝ}
    (hindep : iIndepFun U P) (hlaw : ∀ j, HasLaw (U j) (powerPerturbMeasure (ϑ j)) P) :
    variance (fun ω ↦ fisherStatistic (fun j ↦ U j ω)) P = 4 * ∑ j, ((1 - ϑ j) ^ 2)⁻¹ := by
  have hindep_X := hindep.comp (fun _ u ↦ 2 * negLogScore u)
    (fun _ ↦ measurable_const.mul measurable_negLogScore)
  have hX (j : Fin m) := hasLaw_two_mul_negLogScore_powerPerturb (hϑ j).2 (hlaw j)
  rw [fisherStatistic_fun_eq_sum U,
    IndepFun.variance_sum (fun j _ ↦ (hX j).memLp (memLp_id_expMeasure (by linarith [(hϑ j).2])))
      (fun _ _ _ _ hij ↦ hindep_X.indepFun hij), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : 0 < 1 - ϑ j := by linarith [(hϑ j).2]
  rw [(hX j).variance_eq, variance_id_expMeasure (half_pos h1)]; field_simp [h1.ne']; ring

/-- For `m ≥ 1` and `ϑ j ∈ (0, 1)`, the perturbed mean strictly exceeds the `χ²_{2m}` mean. -/
theorem null_lt_integral_fisherStatistic_powerPerturb {m : ℕ} (hm : 1 ≤ m) {ϑ : Fin m → ℝ}
    (hϑ : ∀ j, ϑ j ∈ Ioo 0 1) :
    ∫ x, x ∂chiSquaredMeasure (2 * m) < 2 * ∑ j, (1 - ϑ j)⁻¹ := by
  rw [integral_id_chiSquaredMeasure (by positivity)]
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hsum : ∑ _ : Fin m, (1 : ℝ) < ∑ j, (1 - ϑ j)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
      (one_lt_inv₀ (by linarith [(hϑ j).2])).mpr (by linarith [(hϑ j).1])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  linarith

/-- For `m ≥ 1` and `ϑ j ∈ (0, 1)`, perturbed variance strictly exceeds the `χ²_{2m}` variance. -/
theorem null_lt_variance_fisherStatistic_powerPerturb {m : ℕ} (hm : 1 ≤ m) {ϑ : Fin m → ℝ}
    (hϑ : ∀ j, ϑ j ∈ Ioo 0 1) :
    variance id (chiSquaredMeasure (2 * m)) < 4 * ∑ j, ((1 - ϑ j) ^ 2)⁻¹ := by
  rw [variance_id_chiSquaredMeasure (by positivity)]
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hsum : ∑ _ : Fin m, (1 : ℝ) < ∑ j, ((1 - ϑ j) ^ 2)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
      (one_lt_inv₀ (sq_pos_of_pos (by linarith [(hϑ j).2]))).mpr
        (by nlinarith [(hϑ j).1, (hϑ j).2])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  linarith

/-- Repaired MGF of `fisherStatistic` under independent `powerPerturbMeasure` replicates. -/
theorem mgf_fisherStatistic_powerPerturb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {ϑ : Fin m → ℝ} (hϑ : ∀ j, ϑ j ∈ Ioo 0 1) {U : Fin m → Ω → ℝ}
    (hindep : iIndepFun U P) (hlaw : ∀ j, HasLaw (U j) (powerPerturbMeasure (ϑ j)) P)
    {s : ℝ} (hs : ∀ j, 2 * s < 1 - ϑ j) :
    mgf (fun ω ↦ fisherStatistic (fun j ↦ U j ω)) P s =
      ∏ j, ((1 - ϑ j) / (1 - ϑ j - 2 * s)) := by
  let X : Fin m → Ω → ℝ := fun j ω ↦ 2 * negLogScore (U j ω)
  have hindep_X : iIndepFun X P := hindep.comp (fun _ u ↦ 2 * negLogScore u)
    (fun _ ↦ measurable_const.mul measurable_negLogScore)
  have hX (j : Fin m) : HasLaw (X j) (expMeasure ((1 - ϑ j) / 2)) P :=
    hasLaw_two_mul_negLogScore_powerPerturb (hϑ j).2 (hlaw j)
  rw [fisherStatistic_fun_eq_sum U, hindep_X.mgf_sum₀ (fun j ↦ (hX j).aemeasurable) Finset.univ]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← congr_fun (mgf_id_map (hX j).aemeasurable) s, (hX j).map_eq,
    mgf_id_expMeasure (by linarith [(hϑ j).2]) (by linarith [hs j])]
  have hden : 1 - ϑ j - 2 * s ≠ 0 := by linarith [hs j]
  field_simp [hden]

/-- Repaired MGF evaluated at `-t` (`t > 0`), with every factor strictly in `(0, 1)`. -/
theorem mgf_fisherStatistic_powerPerturb_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {ϑ : Fin m → ℝ} (hϑ : ∀ j, ϑ j ∈ Ioo 0 1) {U : Fin m → Ω → ℝ}
    (hindep : iIndepFun U P) (hlaw : ∀ j, HasLaw (U j) (powerPerturbMeasure (ϑ j)) P)
    {t : ℝ} (ht : 0 < t) :
    mgf (fun ω ↦ fisherStatistic (fun j ↦ U j ω)) P (-t) =
        ∏ j, ((1 - ϑ j) / (1 - ϑ j + 2 * t)) ∧
      ∀ j, (1 - ϑ j) / (1 - ϑ j + 2 * t) ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨?_, fun j ↦ ⟨div_pos (by linarith [(hϑ j).2]) (by linarith [(hϑ j).2]),
    (div_lt_one (by linarith [(hϑ j).2])).mpr (by linarith)⟩⟩
  rw [mgf_fisherStatistic_powerPerturb hϑ hindep hlaw (fun j ↦ by linarith [(hϑ j).2])]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring_nf

/-- Repaired single-`t` Chernoff lower bound on `P(R ≥ k_α)` for every `t > 0`. -/
theorem le_measureReal_fisherStatistic_ge_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {ϑ : Fin m → ℝ} (hϑ : ∀ j, ϑ j ∈ Ioo 0 1) {U : Fin m → Ω → ℝ}
    (hindep : iIndepFun U P) (hlaw : ∀ j, HasLaw (U j) (powerPerturbMeasure (ϑ j)) P)
    (k_α : ℝ) {t : ℝ} (ht : 0 < t) :
    1 - Real.exp (t * k_α) * ∏ j, ((1 - ϑ j) / (1 - ϑ j + 2 * t)) ≤
      P.real {ω | k_α ≤ fisherStatistic (fun j ↦ U j ω)} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let R : Ω → ℝ := fun ω ↦ fisherStatistic (fun j ↦ U j ω)
  obtain ⟨hmgf, hfac⟩ := mgf_fisherStatistic_powerPerturb_neg hϑ hindep hlaw ht
  have hchern := measure_le_le_exp_mul_mgf (μ := P) (X := R) k_α (by linarith : -t ≤ 0)
    (mgf_pos_iff.mp (hmgf ▸ Finset.prod_pos fun j _ ↦ (hfac j).1))
  rw [neg_neg, hmgf] at hchern
  have hR_meas : AEMeasurable R P := by
    rw [show R = ∑ j, fun ω ↦ 2 * negLogScore (U j ω) from fisherStatistic_fun_eq_sum U]
    exact Finset.aemeasurable_sum _ fun j _ ↦
      (measurable_const.mul measurable_negLogScore).comp_aemeasurable (hlaw j).aemeasurable
  have hnm : NullMeasurableSet {ω | k_α ≤ R ω} P := hR_meas.nullMeasurable measurableSet_Ici
  have hcompl : P.real {ω | R ω < k_α} = 1 - P.real {ω | k_α ≤ R ω} := by
    rw [show {ω | R ω < k_α} = {ω | k_α ≤ R ω}ᶜ by ext ω; simp [not_le]]
    exact probReal_compl_eq_one_sub₀ hnm
  have hmono : P.real {ω | R ω < k_α} ≤ P.real {ω | R ω ≤ k_α} :=
    measureReal_mono fun _ (hω : R _ < k_α) ↦ hω.le
  linarith

/-- Repaired infimum Chernoff lower bound on `P(R ≥ k_α)` and `BddBelow` over `t > 0`. -/
theorem sInf_le_measureReal_fisherStatistic_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {ϑ : Fin m → ℝ} (hϑ : ∀ j, ϑ j ∈ Ioo 0 1) {U : Fin m → Ω → ℝ}
    (hindep : iIndepFun U P) (hlaw : ∀ j, HasLaw (U j) (powerPerturbMeasure (ϑ j)) P) (k_α : ℝ) :
    BddBelow ((fun t ↦ Real.exp (t * k_α) * ∏ j, ((1 - ϑ j) / (1 - ϑ j + 2 * t))) '' Ioi 0) ∧
      1 - sInf ((fun t ↦ Real.exp (t * k_α) * ∏ j, ((1 - ϑ j) / (1 - ϑ j + 2 * t))) '' Ioi 0) ≤
        P.real {ω | k_α ≤ fisherStatistic (fun j ↦ U j ω)} := by
  let B : ℝ → ℝ := fun t ↦ Real.exp (t * k_α) * ∏ j, ((1 - ϑ j) / (1 - ϑ j + 2 * t))
  have hbdd : BddBelow (B '' Ioi 0) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩
    exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ ↦
      div_nonneg (by linarith [(hϑ j).2]) (by linarith [(hϑ j).2, ht.out]))⟩
  refine ⟨hbdd, ?_⟩
  have hle : 1 - P.real {ω | k_α ≤ fisherStatistic (fun j ↦ U j ω)} ≤ sInf (B '' Ioi 0) := by
    refine le_csInf (nonempty_Ioi.image B) ?_; rintro _ ⟨t, ht, rfl⟩
    linarith [le_measureReal_fisherStatistic_ge_of_pos hϑ hindep hlaw k_α ht]
  linarith

/-- At `ϑ = 0` with `2 m ≤ k_α`, the repaired Chernoff infimum over `t > 0` equals `1`. -/
theorem sInf_chernoffBound_null_eq_one {m : ℕ} {k_α : ℝ} (hk : 2 * (m : ℝ) ≤ k_α) :
    sInf ((fun t ↦ Real.exp (t * k_α) / (1 + 2 * t) ^ m) '' Ioi (0 : ℝ)) = 1 := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (t * k_α) / (1 + 2 * t) ^ m
  have hlb : ∀ t ∈ Ioi (0 : ℝ), 1 ≤ f t := fun t (ht : 0 < t) ↦ by
    rw [one_le_div (pow_pos (by linarith) m)]
    have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    refine (pow_le_pow_left₀ (by linarith) hexp m).trans ?_
    rw [← Real.exp_nat_mul, show (m : ℝ) * (2 * t) = t * (2 * m) by ring]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk ht.le)
  have hbdd : BddBelow (f '' Ioi 0) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact hlb t ht⟩
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (le_csInf (nonempty_Ioi.image f) (by rintro _ ⟨t, ht, rfl⟩; exact hlb t ht))
  have hc : ContinuousAt f 0 := ((continuous_id.mul continuous_const).rexp.continuousAt).div
    (((continuous_const.add (continuous_const.mul continuous_id)).pow m).continuousAt) (by simp)
  have htend : Tendsto f (𝓝[>] 0) (𝓝 1) := (show f 0 = 1 by simp [f]) ▸ hc.continuousWithinAt
  obtain ⟨t, ht_lt, ht_pos⟩ :=
    ((htend.eventually (gt_mem_nhds (by linarith : 1 < 1 + ε))).and self_mem_nhdsWithin).exists
  exact lt_of_le_of_lt (csInf_le hbdd ⟨t, ht_pos, rfl⟩) ht_lt

/-- For fixed `t > 0`, as coordinate `ϑ j₀ → 1⁻`, the repaired Chernoff product tends to `0`. -/
theorem tendsto_chernoffProd_nhdsLT_one {m : ℕ} (ϑ : Fin m → ℝ) (j₀ : Fin m) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun v ↦ ∏ j, ((1 - Function.update ϑ j₀ v j) /
      (1 - Function.update ϑ j₀ v j + 2 * t))) (𝓝[<] 1) (𝓝 0) := by
  let rest := ∏ j ∈ Finset.univ.erase j₀, ((1 - ϑ j) / (1 - ϑ j + 2 * t))
  rw [show (fun v ↦ ∏ j, ((1 - Function.update ϑ j₀ v j) /
        (1 - Function.update ϑ j₀ v j + 2 * t))) = fun v ↦ ((1 - v) / (1 - v + 2 * t)) * rest by
    ext v; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self]
    exact congr_arg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
  have hc : ContinuousAt (fun v : ℝ ↦ ((1 - v) / (1 - v + 2 * t)) * rest) 1 :=
    (((continuous_const.sub continuous_id).continuousAt.div
      ((continuous_const.sub continuous_id).add continuous_const).continuousAt
      (by dsimp; linarith)).mul continuousAt_const)
  exact (show ((1 - (1 : ℝ)) / (1 - 1 + 2 * t)) * rest = 0 by simp) ▸ hc.continuousWithinAt

/-- Exponential decay `ρ ^ m → 0` of the repaired Chernoff term for `c < (1 - ϑ₀)⁻¹`. -/
theorem exists_chernoff_exponential_decay {ϑ₀ c : ℝ} (hϑ₀ : ϑ₀ ∈ Ioo 0 1) (hc : c < (1 - ϑ₀)⁻¹) :
    ∃ t > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      (∀ m : ℕ, Real.exp (t * (2 * (m : ℝ) * c)) *
        (∏ _ : Fin m, ((1 - ϑ₀) / (1 - ϑ₀ + 2 * t))) = ρ ^ m) ∧
      Tendsto (fun m : ℕ ↦ ρ ^ m) atTop (𝓝 0) := by
  have h1 : 0 < 1 - ϑ₀ := by linarith [hϑ₀.2]
  let φ : ℝ → ℝ := fun t ↦ Real.exp (2 * c * t) - (1 + (2 * (1 - ϑ₀)⁻¹) * t)
  have hderiv : HasDerivAt φ (2 * c - 2 * (1 - ϑ₀)⁻¹) 0 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * c * t)) (2 * c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c)).exp
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + (2 * (1 - ϑ₀)⁻¹) * t) (2 * (1 - ϑ₀)⁻¹) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (1 - ϑ₀)⁻¹)).const_add 1
    exact hd1.sub hd2
  obtain ⟨t, ht_slope, ht_pos⟩ := ((hderiv.tendsto_slope_zero_right.eventually
    (gt_mem_nhds (by linarith : 2 * c - 2 * (1 - ϑ₀)⁻¹ < 0))).and self_mem_nhdsWithin).exists
  have ht_pos' : 0 < t := ht_pos
  simp only [φ, zero_add, mul_zero, Real.exp_zero, add_zero, sub_self, sub_zero,
    smul_eq_mul] at ht_slope
  have hφ_neg : Real.exp (2 * c * t) < (1 - ϑ₀ + 2 * t) / (1 - ϑ₀) := by
    have hlt : Real.exp (2 * c * t) - (1 + (2 * (1 - ϑ₀)⁻¹) * t) < 0 := by
      by_contra hge; push Not at hge; linarith [mul_nonneg (inv_nonneg.mpr ht_pos'.le) hge]
    linarith [show 1 + (2 * (1 - ϑ₀)⁻¹) * t = (1 - ϑ₀ + 2 * t) / (1 - ϑ₀) by field_simp [h1.ne']]
  let ρ := Real.exp (t * (2 * c)) * ((1 - ϑ₀) / (1 - ϑ₀ + 2 * t))
  have hden : 0 < 1 - ϑ₀ + 2 * t := by linarith
  have hρ_pos : 0 < ρ := mul_pos (Real.exp_pos _) (div_pos h1 hden)
  have hρ_lt : ρ < 1 := by
    have hmul := mul_lt_mul_of_pos_right hφ_neg (div_pos h1 hden)
    rw [show (1 - ϑ₀ + 2 * t) / (1 - ϑ₀) * ((1 - ϑ₀) / (1 - ϑ₀ + 2 * t)) = 1 by
      field_simp [h1.ne', hden.ne']] at hmul
    simpa [ρ, mul_comm, mul_left_comm] using hmul
  refine ⟨t, ht_pos', ρ, ⟨hρ_pos, hρ_lt⟩, fun m ↦ ?_,
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt⟩
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul]
  congr 2; ring

/-- Aggregate mean `μ_m = ∑ j, E[negLogScore (U j)]` of the negative-log replicate scores. -/
noncomputable def fisherMeanSum {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (U : Fin m → Ω → ℝ) (P : Measure Ω) : ℝ := ∑ j, ∫ ω, negLogScore (U j ω) ∂P
theorem fisherMeanSum_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} :
    fisherMeanSum (Ω := Ω) (m := m) = fun U P ↦ ∑ j, ∫ ω, negLogScore (U j ω) ∂P := by rfl
@[simp] theorem fisherMeanSum_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (U : Fin m → Ω → ℝ) (P : Measure Ω) :
    fisherMeanSum U P = ∑ j, ∫ ω, negLogScore (U j ω) ∂P := by rfl

/-- Aggregate root-sum-variance `τ_m = (∑ j, Var(negLogScore (U j))) ^ (1 / 2)`. -/
noncomputable def fisherStdSum {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (U : Fin m → Ω → ℝ) (P : Measure Ω) : ℝ := √(∑ j, variance (fun ω ↦ negLogScore (U j ω)) P)
theorem fisherStdSum_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} :
    fisherStdSum (Ω := Ω) (m := m) =
      fun U P ↦ √(∑ j, variance (fun ω ↦ negLogScore (U j ω)) P) := by rfl
@[simp] theorem fisherStdSum_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (U : Fin m → Ω → ℝ) (P : Measure Ω) :
    fisherStdSum U P = √(∑ j, variance (fun ω ↦ negLogScore (U j ω)) P) := by rfl

/-- Under standard uniform marginals, `fisherMeanSum U P = m`. -/
theorem fisherMeanSum_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {U : Fin m → Ω → ℝ} (hlaw : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P) :
    fisherMeanSum U P = m := by
  rw [fisherMeanSum_apply]
  simp_rw [fun j ↦ (hasLaw_negLogScore_uniform (hlaw j)).integral_eq.trans
    ((integral_id_expMeasure zero_lt_one).trans inv_one)]; simp

/-- Under standard uniform marginals, `fisherStdSum U P = √m`. -/
theorem fisherStdSum_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {U : Fin m → Ω → ℝ} (hlaw : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P) :
    fisherStdSum U P = √(m : ℝ) := by
  rw [fisherStdSum_apply]
  have hterm : ∀ j, variance (fun ω ↦ negLogScore (U j ω)) P = 1 := fun j ↦ by
    rw [(hasLaw_negLogScore_uniform (hlaw j)).variance_eq, variance_id_expMeasure zero_lt_one]
    norm_num
  simp_rw [hterm]; simp

/-- Under standard uniform marginals with `m ≥ 1`, `(2 m + 2 √m z_α - 2 μ_m) / (2 τ_m) = z_α`. -/
theorem clt_calibration_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (hm : 1 ≤ m) {U : Fin m → Ω → ℝ} (hlaw : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P) (z_α : ℝ) :
    (2 * (m : ℝ) + 2 * √(m : ℝ) * z_α - 2 * fisherMeanSum U P) /
      (2 * fisherStdSum U P) = z_α := by
  rw [fisherMeanSum_uniform hlaw, fisherStdSum_uniform hlaw]
  have hsqrt_ne : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsqrt_ne]; ring

/-- `1 - Φ((k_α - 2 μ_m) / (2 τ_m)) → 1` if and only if `(k_α - 2 μ_m) / (2 τ_m) → -∞`. -/
theorem tendsto_one_sub_cdf_gaussianReal_iff (k_α μ_m τ_m : ℕ → ℝ) (_hτ : ∀ m, 0 < τ_m m) :
    Tendsto (fun m ↦ 1 - cdf (gaussianReal 0 1) ((k_α m - 2 * μ_m m) / (2 * τ_m m)))
        atTop (𝓝 1) ↔
      Tendsto (fun m ↦ (k_α m - 2 * μ_m m) / (2 * τ_m m)) atTop atBot := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : Tendsto (fun m ↦ cdf (gaussianReal 0 1) ((k_α m - 2 * μ_m m) / (2 * τ_m m)))
        atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [tendsto_atBot]; intro B
    filter_upwards [h0.eventually (gt_mem_nhds (cdf_gaussianReal_pos 0 one_ne_zero B))] with m hm
    by_contra hlt; push Not at hlt
    exact not_le_of_gt hm (monotone_cdf (gaussianReal 0 1) hlt.le)
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_cdf_atBot (gaussianReal 0 1)).comp h)

/-- Non-parametric Lindeberg–Feller CLT for standardized negative-log replicate score sums
`τ_n⁻¹ (∑ R_{n,j} - μ_n)` across a triangular array `U`. -/
theorem tendstoInDistribution_fisherStatistic_clt {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {U : (n : ℕ) → ℕ → Ω n → ℝ}
    {m : ℕ → ℕ} {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hτ : ∀ n,
      0 < √(∑ j ∈ Finset.range (m n), variance (fun ω ↦ negLogScore (U n j ω)) (P n)))
    (hindep : ∀ n,
      iIndepFun ((Finset.range (m n)).restrict (fun j ω ↦ negLogScore (U n j ω))) (P n))
    (hL : IsLindebergArray (fun n j ω ↦
      (√(∑ i ∈ Finset.range (m n), variance (fun ω' ↦ negLogScore (U n i ω')) (P n)))⁻¹ *
        (negLogScore (U n j ω) - ∫ ω', negLogScore (U n j ω') ∂P n)) m P) :
    TendstoInDistribution (fun n ω ↦
      (√(∑ j ∈ Finset.range (m n), variance (fun ω' ↦ negLogScore (U n j ω')) (P n)))⁻¹ *
        (∑ j ∈ Finset.range (m n), negLogScore (U n j ω) -
          ∑ j ∈ Finset.range (m n), ∫ ω', negLogScore (U n j ω') ∂P n)) atTop Z P P' := by
  let τ (n : ℕ) : ℝ :=
    √(∑ j ∈ Finset.range (m n), variance (fun ω ↦ negLogScore (U n j ω)) (P n))
  let X (n j : ℕ) (ω : Ω n) : ℝ :=
    (τ n)⁻¹ * (negLogScore (U n j ω) - ∫ ω', negLogScore (U n j ω') ∂P n)
  have hmemR (n : ℕ) {j : ℕ} (hj : j < m n) :
      MemLp (fun ω ↦ negLogScore (U n j ω)) 2 (P n) := by
    have hrew : (fun ω ↦ negLogScore (U n j ω)) =
        fun ω ↦ τ n * X n j ω + ∫ ω', negLogScore (U n j ω') ∂P n := funext fun ω ↦ by
      dsimp only [X]; rw [mul_inv_cancel_left₀ (hτ n).ne', sub_add_cancel]
    rw [hrew]
    exact ((hL.memLp n hj).const_mul (τ n)).add (memLp_const _)
  have hmean (n : ℕ) {j : ℕ} (hj : j < m n) : ∫ ω, X n j ω ∂P n = 0 := by
    have hintR : Integrable (fun ω ↦ negLogScore (U n j ω)) (P n) :=
      (hmemR n hj).integrable one_le_two
    dsimp only [X]
    rw [integral_const_mul, integral_sub hintR (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
  have hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (m n), ∫ ω, X n j ω ^ 2 ∂P n)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    symm
    have hterm : ∀ j ∈ Finset.range (m n), ∫ ω, X n j ω ^ 2 ∂P n =
        (τ n)⁻¹ ^ 2 * variance (fun ω ↦ negLogScore (U n j ω)) (P n) := fun j hj ↦ by
      have hrew : (fun ω ↦ X n j ω ^ 2) = fun ω ↦
          (τ n)⁻¹ ^ 2 * (negLogScore (U n j ω) - ∫ ω', negLogScore (U n j ω') ∂P n) ^ 2 :=
        funext fun _ ↦ by dsimp only [X]; ring
      rw [hrew, integral_const_mul,
        ← variance_eq_integral (hmemR n (Finset.mem_range.mp hj)).aemeasurable]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsq : ∑ j ∈ Finset.range (m n), variance (fun ω ↦ negLogScore (U n j ω)) (P n) =
        τ n ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _)).symm
    rw [hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (hτ n).ne'), NNReal.coe_one]
  have hindepX (n : ℕ) : iIndepFun ((Finset.range (m n)).restrict (X n)) (P n) :=
    (hindep n).comp (fun j r ↦ (τ n)⁻¹ * (r - ∫ ω', negLogScore (U n j.1 ω') ∂P n))
      (fun _ ↦ by fun_prop)
  have hsum : (fun n ω ↦ (τ n)⁻¹ * (∑ j ∈ Finset.range (m n), negLogScore (U n j ω) -
        ∑ j ∈ Finset.range (m n), ∫ ω', negLogScore (U n j ω') ∂P n)) =
      fun n ω ↦ ∑ j ∈ Finset.range (m n), X n j ω := funext₂ fun n ω ↦ by
    dsimp only [X]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  change TendstoInDistribution (fun n ω ↦ (τ n)⁻¹ *
    (∑ j ∈ Finset.range (m n), negLogScore (U n j ω) -
      ∑ j ∈ Finset.range (m n), ∫ ω', negLogScore (U n j ω') ∂P n)) atTop Z P P'
  rw [hsum]
  exact hL.tendstoInDistribution_sum hindepX (fun n _ hj ↦ hmean n hj) hvar hZ

/-- Factor-2 `fisherStatistic` form of the Lindeberg–Feller CLT:
`(fisherStatistic U_n - 2 * fisherMeanSum U_n (P n)) / (2 * fisherStdSum U_n (P n))` converges
in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_fisherStatistic_div_two_clt {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {U : (n : ℕ) → ℕ → Ω n → ℝ}
    {m : ℕ → ℕ} {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hτ : ∀ n, 0 < fisherStdSum (fun j : Fin (m n) ↦ U n j) (P n))
    (hindep : ∀ n,
      iIndepFun ((Finset.range (m n)).restrict (fun j ω ↦ negLogScore (U n j ω))) (P n))
    (hL : IsLindebergArray (fun n j ω ↦
      (fisherStdSum (fun i : Fin (m n) ↦ U n i) (P n))⁻¹ *
        (negLogScore (U n j ω) - ∫ ω', negLogScore (U n j ω') ∂P n)) m P) :
    TendstoInDistribution (fun n ω ↦
      (fisherStatistic (fun j : Fin (m n) ↦ U n j ω) -
          2 * fisherMeanSum (fun j : Fin (m n) ↦ U n j) (P n)) /
        (2 * fisherStdSum (fun j : Fin (m n) ↦ U n j) (P n))) atTop Z P P' := by
  have hstd (n : ℕ) : fisherStdSum (fun j : Fin (m n) ↦ U n j) (P n) =
      √(∑ j ∈ Finset.range (m n), variance (fun ω ↦ negLogScore (U n j ω)) (P n)) := by
    rw [fisherStdSum_apply,
      Fin.sum_univ_eq_sum_range (fun j ↦ variance (fun ω ↦ negLogScore (U n j ω)) (P n))]
  have hmean (n : ℕ) : fisherMeanSum (fun j : Fin (m n) ↦ U n j) (P n) =
      ∑ j ∈ Finset.range (m n), ∫ ω', negLogScore (U n j ω') ∂P n := by
    rw [fisherMeanSum_apply,
      Fin.sum_univ_eq_sum_range (fun j ↦ ∫ ω', negLogScore (U n j ω') ∂P n)]
  have hstat (n : ℕ) (ω : Ω n) : fisherStatistic (fun j : Fin (m n) ↦ U n j ω) =
      2 * ∑ j ∈ Finset.range (m n), negLogScore (U n j ω) := by
    rw [fisherStatistic_eq_sum_two_mul_negLogScore,
      Fin.sum_univ_eq_sum_range (fun j ↦ 2 * negLogScore (U n j ω)), Finset.mul_sum]
  simp_rw [hstd] at hτ hL
  have hclt := tendstoInDistribution_fisherStatistic_clt hZ hτ hindep hL
  refine hclt.congr (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_) (Filter.Eventually.of_forall
    fun _ ↦ rfl)
  dsimp only
  rw [hstat n ω, hmean n, hstd n]
  have hne : √(∑ j ∈ Finset.range (m n), variance (fun ω ↦ negLogScore (U n j ω)) (P n)) ≠ 0 :=
    (hτ n).ne'
  field_simp [hne]

/-- Under i.i.d. replicates `U : ℕ → Ω → ℝ` with finite second moment and positive variance of
`negLogScore ∘ U 0`, the standardized score sum converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_fisherStatistic_iid {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {U : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') (hmem : MemLp (negLogScore ∘ U 0) 2 P)
    (hindep : iIndepFun U P) (hident : ∀ j, IdentDistrib (U j) (U 0) P P)
    (hvar : 0 < variance (negLogScore ∘ U 0) P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      (√((n : ℝ) * variance (negLogScore ∘ U 0) P))⁻¹ *
        (∑ j ∈ Finset.range n, negLogScore (U j ω) -
          (n : ℝ) * ∫ ω', negLogScore (U 0 ω') ∂P)) atTop Z (fun _ ↦ P) P' := by
  let R : ℕ → Ω → ℝ := fun j ↦ negLogScore ∘ U j
  let v : ℝ := variance (R 0) P
  have hY : HasLaw (fun ω ↦ √v * Z ω) (gaussianReal 0 Var[R 0; P].toNNReal) P' := by
    have hmul := gaussianReal_const_mul hZ (√v)
    have hv_eq : NNReal.mk (√v ^ 2) (sq_nonneg _) * 1 = Var[R 0; P].toNNReal := by
      ext; simp [v]
    simpa [mul_zero, hv_eq] using hmul
  have hindR : iIndepFun R P :=
    hindep.comp (fun _ ↦ negLogScore) (fun _ ↦ measurable_negLogScore)
  have hidR : ∀ j, IdentDistrib (R j) (R 0) P P :=
    fun j ↦ (hident j).comp measurable_negLogScore
  have hclt := (tendstoInDistribution_inv_sqrt_mul_sum_sub hY hmem hindR hidR).continuous_comp
    (g := fun x : ℝ ↦ (√v)⁻¹ * x) (by fun_prop)
  have hsqrtv : √v ≠ 0 := (Real.sqrt_pos.mpr hvar).ne'
  refine hclt.congr (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  · simp only [Function.comp_apply, R, v]
    rw [Real.sqrt_mul (Nat.cast_nonneg n), mul_inv, mul_left_comm, mul_assoc]
  · simp only [Function.comp_apply, inv_mul_cancel_left₀ hsqrtv]

/-- Factor-2 `fisherStatistic` form of the i.i.d. CLT. -/
theorem tendstoInDistribution_fisherStatistic_div_two_iid {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {U : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') (hmem : MemLp (negLogScore ∘ U 0) 2 P)
    (hindep : iIndepFun U P) (hident : ∀ j, IdentDistrib (U j) (U 0) P P)
    (hvar : 0 < variance (negLogScore ∘ U 0) P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      (fisherStatistic (fun j : Fin n ↦ U j ω) -
          2 * fisherMeanSum (fun j : Fin n ↦ U j) P) /
        (2 * fisherStdSum (fun j : Fin n ↦ U j) P)) atTop Z (fun _ ↦ P) P' := by
  have hidR : ∀ j, IdentDistrib (negLogScore ∘ U j) (negLogScore ∘ U 0) P P :=
    fun j ↦ (hident j).comp measurable_negLogScore
  have hclt := tendstoInDistribution_fisherStatistic_iid hZ hmem hindep hident hvar
  refine hclt.congr (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  have hmean : fisherMeanSum (fun j : Fin n ↦ U j) P =
      (n : ℝ) * ∫ ω', negLogScore (U 0 ω') ∂P := by
    rw [fisherMeanSum_apply]
    have hcongr : ∀ j : Fin n, ∫ ω', negLogScore (U j ω') ∂P = ∫ ω', negLogScore (U 0 ω') ∂P :=
      fun j ↦ (hidR j.1).integral_eq
    simp only [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hstd : fisherStdSum (fun j : Fin n ↦ U j) P =
      √((n : ℝ) * variance (negLogScore ∘ U 0) P) := by
    rw [fisherStdSum_apply]
    have hcongr : ∀ j : Fin n,
        variance (fun ω' ↦ negLogScore (U j ω')) P = variance (negLogScore ∘ U 0) P :=
      fun j ↦ (hidR j.1).variance_eq
    simp only [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hstat : fisherStatistic (fun j : Fin n ↦ U j ω) =
      2 * ∑ j ∈ Finset.range n, negLogScore (U j ω) := by
    rw [fisherStatistic_eq_sum_two_mul_negLogScore,
      Fin.sum_univ_eq_sum_range (fun j ↦ 2 * negLogScore (U j ω)), Finset.mul_sum]
  rw [hstat, hmean, hstd]
  by_cases hn : n = 0
  · subst hn; simp
  · have hden : √((n : ℝ) * variance (negLogScore ∘ U 0) P) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hvar)).ne'
    field_simp [hden]

private theorem eventually_one_sub_chiSqCdf_lt {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 1 - chiSqCdf (2 * m) (2 * (m : ℝ) * c) < ε := by
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε * (c - 1) ^ 2))
  refine eventually_atTop.mpr ⟨max 1 N, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left 1 N) hm
  have hmN : N ≤ m := le_trans (le_max_right 1 N) hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  let ν := chiSquaredMeasure ((2 * m : ℕ) : ℝ)
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  have hmem : MemLp (id : ℝ → ℝ) 2 ν := by
    change MemLp id 2 (chiSquaredMeasure ((2 * m : ℕ) : ℝ))
    rw [chiSquaredMeasure_eq_gammaMeasure hk_pos]
    exact memLp_id_gammaMeasure (half_pos hk_pos) (by norm_num)
  have hmean : ∫ x, x ∂ν = 2 * (m : ℝ) := by
    change ∫ x, x ∂chiSquaredMeasure ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ)
    rw [integral_id_chiSquaredMeasure hk_pos.le]; push_cast; rfl
  have hvar : variance (id : ℝ → ℝ) ν = 4 * (m : ℝ) := by
    change variance id (chiSquaredMeasure ((2 * m : ℕ) : ℝ)) = 4 * (m : ℝ)
    rw [variance_id_chiSquaredMeasure hk_pos.le]; push_cast; ring
  have hδ : 0 < 2 * (m : ℝ) * (c - 1) := by positivity
  have hcheb := meas_ge_le_variance_div_sq hmem hδ
  have hsub : Ioi (2 * (m : ℝ) * c) ⊆ {x : ℝ | 2 * (m : ℝ) * (c - 1) ≤ |x - ∫ y, y ∂ν|} :=
    fun x hx ↦ by
      simp only [mem_Ioi] at hx
      simp only [mem_ofPred_eq, hmean]
      have hge : 2 * (m : ℝ) * (c - 1) ≤ x - 2 * (m : ℝ) := by linarith
      exact hge.trans (le_abs_self _)
  have htail_eq : 1 - chiSqCdf (2 * m) (2 * (m : ℝ) * c) = ν.real (Ioi (2 * (m : ℝ) * c)) := by
    rw [chiSqCdf_apply, cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [htail_eq]
  have hle_enn : ν (Ioi (2 * (m : ℝ) * c)) ≤
      ENNReal.ofReal (variance (id : ℝ → ℝ) ν / (2 * (m : ℝ) * (c - 1)) ^ 2) :=
    (measure_mono hsub).trans hcheb
  have hle_real : ν.real (Ioi (2 * (m : ℝ) * c)) ≤
      (4 * (m : ℝ)) / (2 * (m : ℝ) * (c - 1)) ^ 2 := by
    rw [Measure.real, ← hvar]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
  have hsimp : (4 * (m : ℝ)) / (2 * (m : ℝ) * (c - 1)) ^ 2 = 1 / ((m : ℝ) * (c - 1) ^ 2) := by
    field_simp [hm_pos.ne', hc1.ne']; ring
  rw [hsimp] at hle_real
  have hlt : 1 / ((m : ℝ) * (c - 1) ^ 2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hm_gt : 1 / (ε * (c - 1) ^ 2) < (m : ℝ) :=
      hN.trans_le (Nat.cast_le.mpr hmN)
    rw [div_lt_iff₀ (by positivity)] at hm_gt
    linarith
  exact hle_real.trans_lt hlt

/-- Asymptotic non-coverage of `fisherConfidenceSet` under directional power-law departures
`ϑ m j ∈ [ϑ₀, 1)` (`ϑ₀ ∈ (0, 1)`): the coverage probability decays exponentially in `m` and
converges to `0`. -/
theorem tendsto_measureReal_mem_fisherConfidenceSet_zero {Ω : ℕ → Type*}
    {mΩ : ∀ m, MeasurableSpace (Ω m)} {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)] {Ψ : Type*} {ψ₀ : Ψ} {α ϑ₀ : ℝ}
    (hα : α ∈ Ioo 0 1) (hϑ₀ : ϑ₀ ∈ Ioo 0 1)
    {ϑ : (m : ℕ) → Fin m → ℝ} (hϑ : ∀ m j, ϑ m j ∈ Ico ϑ₀ 1)
    {U : (m : ℕ) → Ψ → Fin m → Ω m → ℝ}
    (hindep : ∀ m, iIndepFun (U m ψ₀) (P m))
    (hlaw : ∀ m j, HasLaw (U m ψ₀ j) (powerPerturbMeasure (ϑ m j)) (P m)) :
    (∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ᶠ m in atTop,
      (P m).real {ω | ψ₀ ∈ fisherConfidenceSet (fun ψ j ↦ U m ψ j ω) α} ≤ ρ ^ m) ∧
    Tendsto (fun m ↦ (P m).real {ω | ψ₀ ∈ fisherConfidenceSet (fun ψ j ↦ U m ψ j ω) α})
      atTop (𝓝 0) := by
  have h1 : 0 < 1 - ϑ₀ := by linarith [hϑ₀.2]
  have hinv_gt : 1 < (1 - ϑ₀)⁻¹ := (one_lt_inv₀ h1).mpr (by linarith [hϑ₀.1])
  let c : ℝ := (1 + (1 - ϑ₀)⁻¹) / 2
  have hc1 : 1 < c := by dsimp only [c]; linarith
  have hc2 : c < (1 - ϑ₀)⁻¹ := by dsimp only [c]; linarith
  obtain ⟨t, ht, ρ, hρ, hpow, htend_ρ⟩ := exists_chernoff_exponential_decay hϑ₀ hc2
  have hev : ∀ᶠ m in atTop,
      (P m).real {ω | ψ₀ ∈ fisherConfidenceSet (fun ψ j ↦ U m ψ j ω) α} ≤ ρ ^ m := by
    filter_upwards [eventually_one_sub_chiSqCdf_lt hc1 (half_pos hα.1)] with m hm
    let R : Ω m → ℝ := fun ω ↦ fisherStatistic (fun j ↦ U m ψ₀ j ω)
    have hsub : {ω | ψ₀ ∈ fisherConfidenceSet (fun ψ j ↦ U m ψ j ω) α} ⊆
        {ω | R ω < 2 * (m : ℝ) * c} := fun ω hω ↦ by
      rw [mem_ofPred_eq, mem_fisherConfidenceSet_iff, fisherTwoSidedTail_apply] at hω
      by_contra hge; simp only [mem_ofPred_eq, not_lt] at hge
      have hcdf_mono : chiSqCdf (2 * m) (2 * (m : ℝ) * c) ≤ chiSqCdf (2 * m) (R ω) := by
        rw [chiSqCdf_apply, chiSqCdf_apply]
        exact monotone_cdf (chiSquaredMeasure ((2 * m : ℕ) : ℝ)) hge
      have hmin : α / 2 < 1 - chiSqCdf (2 * m) (R ω) := hω.trans_le (min_le_right _ _)
      linarith
    have hR_meas : AEMeasurable R (P m) := by
      rw [show R = ∑ j, fun ω ↦ 2 * negLogScore (U m ψ₀ j ω) from
        fisherStatistic_fun_eq_sum (U m ψ₀)]
      exact Finset.aemeasurable_sum _ fun j _ ↦
        (measurable_const.mul measurable_negLogScore).comp_aemeasurable (hlaw m j).aemeasurable
    have hcompl : (P m).real {ω | R ω < 2 * (m : ℝ) * c} =
        1 - (P m).real {ω | 2 * (m : ℝ) * c ≤ R ω} := by
      rw [show {ω | R ω < 2 * (m : ℝ) * c} = {ω | 2 * (m : ℝ) * c ≤ R ω}ᶜ by ext ω; simp [not_le]]
      exact probReal_compl_eq_one_sub₀ (hR_meas.nullMeasurable measurableSet_Ici)
    have hϑ_ioo : ∀ j, ϑ m j ∈ Ioo 0 1 := fun j ↦ ⟨lt_of_lt_of_le hϑ₀.1 (hϑ m j).1, (hϑ m j).2⟩
    have hchern := le_measureReal_fisherStatistic_ge_of_pos hϑ_ioo (hindep m) (hlaw m)
      (2 * (m : ℝ) * c) ht
    have hprod_le : ∏ j : Fin m, ((1 - ϑ m j) / (1 - ϑ m j + 2 * t)) ≤
        ∏ _ : Fin m, ((1 - ϑ₀) / (1 - ϑ₀ + 2 * t)) := by
      have hterm : ∀ j : Fin m, 0 ≤ (1 - ϑ m j) / (1 - ϑ m j + 2 * t) ∧
          (1 - ϑ m j) / (1 - ϑ m j + 2 * t) ≤ (1 - ϑ₀) / (1 - ϑ₀ + 2 * t) := fun j ↦
        ⟨div_nonneg (by linarith [(hϑ m j).2]) (by linarith [(hϑ m j).2]),
          (div_le_div_iff₀ (by linarith [(hϑ m j).2]) (by linarith)).mpr
            (by nlinarith [(hϑ m j).1])⟩
      induction (Finset.univ : Finset (Fin m)) using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hterm a).2 ih
          (Finset.prod_nonneg fun j _ ↦ (hterm j).1) (le_trans (hterm a).1 (hterm a).2)
    calc (P m).real {ω | ψ₀ ∈ fisherConfidenceSet (fun ψ j ↦ U m ψ j ω) α}
        ≤ (P m).real {ω | R ω < 2 * (m : ℝ) * c} := measureReal_mono hsub
      _ = 1 - (P m).real {ω | 2 * (m : ℝ) * c ≤ R ω} := hcompl
      _ ≤ Real.exp (t * (2 * (m : ℝ) * c)) * ∏ j, ((1 - ϑ m j) / (1 - ϑ m j + 2 * t)) := by
          linarith
      _ ≤ Real.exp (t * (2 * (m : ℝ) * c)) * ∏ _ : Fin m, ((1 - ϑ₀) / (1 - ϑ₀ + 2 * t)) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = ρ ^ m := hpow m
  exact ⟨⟨ρ, hρ, hev⟩,
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev htend_ρ⟩

/-- Uniform Pólya CLT approximation for upper tail probabilities of `fisherStatistic`:
`⨆ x, |P_n(x ≤ R_n) - (1 - Φ((x - 2 μ_n) / (2 τ_n)))| → 0`. -/
theorem tendsto_measureReal_fisherStatistic_ge_clt {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {U : (n : ℕ) → ℕ → Ω n → ℝ} {m : ℕ → ℕ}
    (hτ : ∀ n, 0 < fisherStdSum (fun j : Fin (m n) ↦ U n j) (P n))
    (hindep : ∀ n,
      iIndepFun ((Finset.range (m n)).restrict (fun j ω ↦ negLogScore (U n j ω))) (P n))
    (hL : IsLindebergArray (fun n j ω ↦
      (fisherStdSum (fun i : Fin (m n) ↦ U n i) (P n))⁻¹ *
        (negLogScore (U n j ω) - ∫ ω', negLogScore (U n j ω') ∂P n)) m P) :
    Tendsto (fun n ↦ ⨆ x : ℝ,
      |(P n).real {ω | x ≤ fisherStatistic (fun j : Fin (m n) ↦ U n j ω)} -
        (1 - (gaussianReal 0 1).real
          (Iic ((x - 2 * fisherMeanSum (fun j : Fin (m n) ↦ U n j) (P n)) /
            (2 * fisherStdSum (fun j : Fin (m n) ↦ U n j) (P n)))))|)
      atTop (𝓝 0) := by
  let R (n : ℕ) (ω : Ω n) : ℝ := fisherStatistic (fun j : Fin (m n) ↦ U n j ω)
  let μ (n : ℕ) : ℝ := fisherMeanSum (fun j : Fin (m n) ↦ U n j) (P n)
  let τ (n : ℕ) : ℝ := fisherStdSum (fun j : Fin (m n) ↦ U n j) (P n)
  let W (n : ℕ) (ω : Ω n) : ℝ := (R n ω - 2 * μ n) / (2 * τ n)
  have hclt : TendstoInDistribution W atTop (id : ℝ → ℝ) P (gaussianReal 0 1) :=
    tendstoInDistribution_fisherStatistic_div_two_clt HasLaw.id hτ hindep hL
  have hpolya :=
    tendsto_sSup_abs_cdf_gaussianReal_sub_of_tendstoInDistribution one_ne_zero
      hclt.forall_aemeasurable (HasLaw.id (μ := gaussianReal 0 1)) hclt
  let D (n : ℕ) : ℝ :=
    sSup (range fun t : ℝ ↦ |(P n).real {ω | W n ω ≤ t} - cdf (gaussianReal 0 1) t|)
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcont_Φ : Continuous (cdf (gaussianReal 0 1)) :=
    Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  have hle_D : ∀ n (x : ℝ),
      |(P n).real {ω | x ≤ R n ω} - (1 - (gaussianReal 0 1).real (Iic ((x - 2 * μ n) /
        (2 * τ n))))| ≤ D n := fun n x ↦ by
    let y : ℝ := (x - 2 * μ n) / (2 * τ n)
    have hset : {ω | x ≤ R n ω} = {ω | y ≤ W n ω} := by
      ext ω; simp only [mem_ofPred_eq, y, W]
      have h2τ : 0 < 2 * τ n := mul_pos two_pos (hτ n)
      rw [div_le_div_iff_of_pos_right h2τ]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hcompl : (P n).real {ω | y ≤ W n ω} = 1 - (P n).real {ω | W n ω < y} := by
      rw [show {ω | y ≤ W n ω} = {ω | W n ω < y}ᶜ by ext ω; simp [not_lt]]
      exact probReal_compl_eq_one_sub₀
        ((hclt.forall_aemeasurable n).nullMeasurable measurableSet_Iio)
    rw [hset, hcompl, ← cdf_eq_real, show 1 - (P n).real {ω | W n ω < y} -
        (1 - cdf (gaussianReal 0 1) y) = -((P n).real {ω | W n ω < y} - cdf (gaussianReal 0 1) y)
      by ring, abs_neg]
    let t : ℕ → ℝ := fun k ↦ y - ((k : ℝ) + 1)⁻¹
    have ht_tend : Tendsto t atTop (𝓝 y) := by
      simpa using (tendsto_const_nhds (x := y)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    have ht_mono : Monotone fun k ↦ {ω | W n ω ≤ t k} := fun a b hab ω hω ↦ by
      change W n ω ≤ t a at hω; change W n ω ≤ t b
      refine hω.trans ?_; dsimp only [t]
      have hle : ((b : ℝ) + 1)⁻¹ ≤ ((a : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by gcongr)
      linarith
    have ht_union : ⋃ k : ℕ, {ω | W n ω ≤ t k} = {ω | W n ω < y} := by
      ext ω; simp only [mem_iUnion, mem_ofPred_eq, t]
      refine ⟨fun ⟨k, hk⟩ ↦ lt_of_le_of_lt hk (by linarith [inv_pos.mpr (by positivity :
        (0 : ℝ) < (k : ℝ) + 1)]), fun hlt ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (y - W n ω)⁻¹
      refine ⟨k, ?_⟩
      have hpos : 0 < y - W n ω := sub_pos.mpr hlt
      have hinv : ((k : ℝ) + 1)⁻¹ ≤ y - W n ω := by
        rw [inv_le_comm₀ (by positivity) hpos]; linarith
      linarith
    have hP_tend : Tendsto (fun k ↦ (P n).real {ω | W n ω ≤ t k}) atTop
        (𝓝 ((P n).real {ω | W n ω < y})) := by
      have h_enn : Tendsto (fun k ↦ P n {ω | W n ω ≤ t k}) atTop (𝓝 (P n {ω | W n ω < y})) := by
        rw [← ht_union]; exact tendsto_measure_iUnion_atTop ht_mono
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h_enn
    have hΦ_tend : Tendsto (fun k ↦ cdf (gaussianReal 0 1) (t k)) atTop
        (𝓝 (cdf (gaussianReal 0 1) y)) := (hcont_Φ.tendsto y).comp ht_tend
    have hbdd : BddAbove (range fun s : ℝ ↦
        |(P n).real {ω | W n ω ≤ s} - cdf (gaussianReal 0 1) s|) := ⟨2, by
      rintro _ ⟨s, rfl⟩
      have h1 : (P n).real {ω | W n ω ≤ s} ≤ 1 := measureReal_le_one
      have h2 : 0 ≤ (P n).real {ω | W n ω ≤ s} := measureReal_nonneg
      have h3 : cdf (gaussianReal 0 1) s ≤ 1 := cdf_le_one _ _
      have h4 : 0 ≤ cdf (gaussianReal 0 1) s := cdf_nonneg _ _
      rw [abs_le]; constructor <;> linarith⟩
    exact le_of_tendsto (hP_tend.sub hΦ_tend).abs (Eventually.of_forall fun k ↦
      le_csSup hbdd ⟨t k, rfl⟩)
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ciSup_le (hle_D n)) hpolya
  exact le_ciSup_of_le ⟨D n, by rintro _ ⟨x, rfl⟩; exact hle_D n x⟩ 0 (abs_nonneg _)

end Papers.arxiv_2603_27718
