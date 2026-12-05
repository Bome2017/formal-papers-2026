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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2603_27718.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2603_27718.WeibullLocalPower
import Papers.arxiv_2603_27718.WeibullPseudoTrue
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Additive Exponential Local Power and Asymptotics

Distributional, score-expectation, and local-power asymptotic results for `exampleTrueAdditive`
(Section 6.2, line 624; Appendix F.3–F.4, `secAdditivePower`, `secAdditiveDeriv`,
`inducedRepl20261115.tex`, lines 1170–1220) of Battey and Reid (`arXiv:2603.27718v3`), under
standard Lean axioms: `cdf_map_ratioStat_additiveExp`, `cdf_map_propExpReplicate_additiveExp`,
`additiveInducedPDF`, `map_propExpReplicate_additiveExp_eq_withDensity`,
`tendsto_additiveInducedPDF_nhdsGT_zero`, `tendsto_powerPerturbPDFReal_nhdsGT_zero`,
`not_ae_eq_additiveInducedPDF_powerPerturb`, `etaRatio`, `etaScoreMean`, `etaScoreMean_one`,
`integral_negLogScore_additiveExp`, `strictMonoOn_etaScoreMean`,
`one_lt_etaScoreMean_etaRatio_iff`, `additiveExpectedLogLik`, `additiveScoreAvg`,
`hasDerivAt_additiveExpectedLogLik`, `deriv_additiveExpectedLogLik_eq`,
`additiveScore_integral_null_eq`, `additiveExpectedLogLik_null_lt_one`,
`existsUnique_additiveExpectedLogLik_max`, `abs_additivePseudoTrue_sub_one_le`,
`isBigO_additivePseudoTrue_sub_one`, `exists_bound_additiveScoreAvg_sub`,
`isBigO_additiveScoreAvg_limit`, `tendsto_additiveNuisanceAvg_nhds_zero`,
`additiveFirstOrder_iff_eqSolveX`, `additiveFirstOrder_one_mem`, and
`additiveFirstOrder_eq_one_iff_of_one`.
-/

public section

namespace Papers.arxiv_2603_27718

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set
open scoped ENNReal NNReal Topology

/-! ### Additive exponential local power (`exampleTrueAdditive`) and Appendix F.3–F.4 -/

private theorem additiveExpPairMeasure_eq_weibull_one {γ Δ_star : ℝ} (hγ : 0 < γ)
    (hγΔ : 0 < γ + Δ_star) :
    additiveExpPairMeasure γ Δ_star = weibullPairMeasure 1 γ ((γ + Δ_star) / γ) := by
  rw [weibullPairMeasure_one_eq_propExpPairMeasure hγ (div_pos hγΔ hγ),
    additiveExpPairMeasure_def, propExpPairMeasure_def, mul_div_cancel₀ _ hγ.ne']

/-- Under `additiveExpPairMeasure γ Δ_star`, `ratioStat` has cumulative distribution function
`propExpRatioCDF ((γ + Δ_star) / γ)`, equal to `(γ + Δ_star) z / (γ + (γ + Δ_star) z)` on `(0, ∞)`
and reducing to `propExpRatioCDF 1` at `Δ_star = 0`. -/
theorem cdf_map_ratioStat_additiveExp {γ Δ_star : ℝ} (hγ : 0 < γ) (hγΔ : 0 < γ + Δ_star) :
    ⇑(cdf ((additiveExpPairMeasure γ Δ_star).map ratioStat)) =
      propExpRatioCDF ((γ + Δ_star) / γ) ∧
    (∀ z > 0, cdf ((additiveExpPairMeasure γ Δ_star).map ratioStat) z =
      (γ + Δ_star) * z / (γ + (γ + Δ_star) * z)) ∧
    ⇑(cdf ((additiveExpPairMeasure γ 0).map ratioStat)) = propExpRatioCDF 1 := by
  have hcdf : ⇑(cdf ((additiveExpPairMeasure γ Δ_star).map ratioStat)) =
      propExpRatioCDF ((γ + Δ_star) / γ) := by
    rw [additiveExpPairMeasure_eq_weibull_one hγ hγΔ,
      cdf_map_ratioStat_weibull zero_lt_one hγ (div_pos hγΔ hγ)]
    ext z; simp [weibullRatioCDF_apply, propExpRatioCDF_apply]
  have hcdf0 : ⇑(cdf ((additiveExpPairMeasure γ 0).map ratioStat)) = propExpRatioCDF 1 := by
    rw [additiveExpPairMeasure_eq_weibull_one hγ (by simpa using hγ), add_zero, div_self hγ.ne',
      cdf_map_ratioStat_weibull zero_lt_one hγ zero_lt_one]
    ext z; simp [weibullRatioCDF_apply, propExpRatioCDF_apply]
  refine ⟨hcdf, fun z hz ↦ ?_, hcdf0⟩
  rw [congr_fun hcdf z, propExpRatioCDF_apply, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
  field_simp [hγ.ne']

/-- Cumulative distribution function `(γ + Δ_star) u / (γ ψ₀ (1 - u) + (γ + Δ_star) u)` of
`propExpReplicate ψ₀` on `[0, 1]` under `additiveExpPairMeasure γ Δ_star`. -/
theorem cdf_map_propExpReplicate_additiveExp {γ Δ_star ψ₀ u : ℝ} (hγ : 0 < γ)
    (hγΔ : 0 < γ + Δ_star) (hψ₀ : 0 < ψ₀) (hu : u ∈ Icc 0 1) :
    cdf ((additiveExpPairMeasure γ Δ_star).map (propExpReplicate ψ₀)) u =
      (γ + Δ_star) * u / (γ * ψ₀ * (1 - u) + (γ + Δ_star) * u) := by
  rw [additiveExpPairMeasure_eq_weibull_one hγ hγΔ,
    cdf_map_propExpReplicate_weibull zero_lt_one hγ (div_pos hγΔ hγ) hψ₀, weibullInducedCDF_apply]
  rcases hu.1.eq_or_lt with rfl | hu0
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu0 h).elim]
    rcases hu.2.eq_or_lt with rfl | hu1
    · simp [hγΔ.ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu1 h).elim]
      simp only [Real.rpow_one]; field_simp [hγ.ne']

/-- Induced Lebesgue density `γ (γ + Δ_star) ψ₀ / (γ ψ₀ (1 - u) + (γ + Δ_star) u)²` on `(0, 1)` of
`propExpReplicate ψ₀` under `additiveExpPairMeasure γ Δ_star`. -/
noncomputable def additiveInducedPDF (γ Δ_star ψ₀ u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then
    γ * (γ + Δ_star) * ψ₀ / (γ * ψ₀ * (1 - u) + (γ + Δ_star) * u) ^ 2
  else 0

/-- Unapplied definitional equation for `additiveInducedPDF`. -/
theorem additiveInducedPDF_def (γ Δ_star ψ₀ : ℝ) :
    additiveInducedPDF γ Δ_star ψ₀ = fun u ↦
      if u ∈ Ioo (0 : ℝ) 1 then
        γ * (γ + Δ_star) * ψ₀ / (γ * ψ₀ * (1 - u) + (γ + Δ_star) * u) ^ 2
      else 0 := by rfl

/-- Pointwise definitional equation for `additiveInducedPDF`. -/
@[simp]
theorem additiveInducedPDF_apply (γ Δ_star ψ₀ u : ℝ) :
    additiveInducedPDF γ Δ_star ψ₀ u =
      if u ∈ Ioo (0 : ℝ) 1 then
        γ * (γ + Δ_star) * ψ₀ / (γ * ψ₀ * (1 - u) + (γ + Δ_star) * u) ^ 2
      else 0 := by rfl

private theorem linear_pos_Icc {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < a * (1 - u) + b * u := by
  have h1u : 0 ≤ 1 - u := by linarith [hu.2]
  rcases hu.1.eq_or_lt with rfl | hu0
  · simp [ha]
  · positivity

private theorem additiveDenom_pos {γ Δ_star ψ₀ u : ℝ} (hγ : 0 < γ) (hγΔ : 0 < γ + Δ_star)
    (hψ₀ : 0 < ψ₀) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < γ * ψ₀ * (1 - u) + (γ + Δ_star) * u :=
  linear_pos_Icc (mul_pos hγ hψ₀) hγΔ hu

private theorem setIntegral_Iic_eq_Ioo_of_compl {f : ℝ → ℝ}
    (hcompl : ∀ u, u ∉ Ioo (0 : ℝ) 1 → f u = 0) (b : ℝ) :
    ∫ u in Iic b, f u =
      if b ≤ 0 then 0 else if 1 ≤ b then ∫ u in Ioo 0 1, f u else ∫ u in Ioo 0 b, f u := by
  by_cases hb0 : b ≤ 0
  · rw [ite_eq_left hb0, setIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Iic
      fun u hu ↦ hcompl u fun h ↦ not_lt_of_ge (hu.trans hb0) h.1, integral_zero]
  · rw [ite_eq_right hb0]; push Not at hb0
    rw [← integral_indicator measurableSet_Iic]
    by_cases hb1 : 1 ≤ b
    · rw [ite_eq_left hb1, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · simp [hu, hu.2.le.trans hb1]
      · simp [hu, hcompl u hu]
    · rw [ite_eq_right hb1, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ b by
        rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton, Real.volume_singleton]]
        with u hne
      by_cases hu : u ∈ Ioo (0 : ℝ) b
      · simp [hu, hu.2.le]
      · simp only [indicator_of_notMem hu]; by_cases hle : u ≤ b
        · rw [indicator_of_mem hle, hcompl u fun h ↦ hu ⟨h.1, lt_of_le_of_ne hle hne⟩]
        · simp [hle]

/-- Under `additiveExpPairMeasure γ Δ_star`, `propExpReplicate ψ₀` has Lebesgue density
`additiveInducedPDF γ Δ_star ψ₀`. -/
theorem map_propExpReplicate_additiveExp_eq_withDensity {γ Δ_star ψ₀ : ℝ} (hγ : 0 < γ)
    (hγΔ : 0 < γ + Δ_star) (hψ₀ : 0 < ψ₀) :
    (additiveExpPairMeasure γ Δ_star).map (propExpReplicate ψ₀) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (additiveInducedPDF γ Δ_star ψ₀ u)) := by
  let F : ℝ → ℝ := fun w ↦ (γ + Δ_star) * w / (γ * ψ₀ * (1 - w) + (γ + Δ_star) * w)
  let f : ℝ → ℝ := fun w ↦ γ * (γ + Δ_star) * ψ₀ / (γ * ψ₀ * (1 - w) + (γ + Δ_star) * w) ^ 2
  have hderiv : ∀ w ∈ Icc (0 : ℝ) 1, HasDerivAt F (f w) w := fun w hw ↦ by
    have hd := (additiveDenom_pos hγ hγΔ hψ₀ hw).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ (γ + Δ_star) * x) (γ + Δ_star) w := by
      simpa using (hasDerivAt_id w).const_mul (γ + Δ_star)
    have h2 : HasDerivAt (fun x : ℝ ↦ γ * ψ₀ * (1 - x) + (γ + Δ_star) * x)
        (γ * ψ₀ * (-1) + (γ + Δ_star)) w := by
      simpa using (((hasDerivAt_id' w).const_sub (1 : ℝ)).const_mul (γ * ψ₀)).fun_add h1
    convert h1.div h2 hd using 1; dsimp only [f]; field_simp [hd]; ring
  have hf_cont : ContinuousOn f (Icc 0 1) := ContinuousOn.div continuousOn_const (by fun_prop)
    fun w hw ↦ pow_ne_zero 2 (additiveDenom_pos hγ hγΔ hψ₀ hw).ne'
  have hftc : ∀ b ∈ Icc (0 : ℝ) 1, ∫ w in Ioo 0 b, additiveInducedPDF γ Δ_star ψ₀ w = F b :=
    fun b hb ↦ by
      have heq : ∫ w in Ioo 0 b, additiveInducedPDF γ Δ_star ψ₀ w = ∫ w in (0 : ℝ)..b, f w := by
        rw [intervalIntegral.integral_of_le hb.1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioo fun w ⟨hw0, hwb⟩ ↦ by
          simp [additiveInducedPDF_apply, f, hw0, lt_of_lt_of_le hwb hb.2]
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (uIcc_of_le hb.1 ▸ fun w hw ↦
          (hderiv w ⟨hw.1, hw.2.trans hb.2⟩).continuousAt.continuousWithinAt)
        (fun w hw ↦ (hderiv w (by rw [min_eq_left hb.1, max_eq_right hb.1] at hw
                                  exact ⟨hw.1.le, hw.2.le.trans hb.2⟩)).hasDerivWithinAt)
        (uIcc_of_le hb.1 ▸ hf_cont.mono (Icc_subset_Icc le_rfl hb.2)).intervalIntegrable]
      simp [F]
  have hnn : ∀ u, 0 ≤ additiveInducedPDF γ Δ_star ψ₀ u := fun u ↦ by
    rw [additiveInducedPDF_apply]; split_ifs <;> positivity
  have hcompl : ∀ u, u ∉ Ioo (0 : ℝ) 1 → additiveInducedPDF γ Δ_star ψ₀ u = 0 :=
    fun u hu ↦ by simp [additiveInducedPDF_apply, hu]
  have hint : Integrable (additiveInducedPDF γ Δ_star ψ₀) :=
    ((hf_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun u hu ↦ by simp [additiveInducedPDF_apply, f, hu.1, hu.2])
      measurableSet_Ioo).integrable_of_ae_notMem_eq_zero (Eventually.of_forall hcompl)
  have _ : IsProbabilityMeasure
      (volume.withDensity (fun u ↦ ENNReal.ofReal (additiveInducedPDF γ Δ_star ψ₀ u))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, hftc 1 ⟨zero_le_one, le_rfl⟩]
    simp [F, hγΔ.ne']⟩
  have _ : IsProbabilityMeasure (additiveExpPairMeasure γ Δ_star) :=
    additiveExpPairMeasure_eq_weibull_one hγ hγΔ ▸
      isProbabilityMeasure_weibullPairMeasure zero_lt_one hγ (div_pos hγΔ hγ)
  have _ : IsProbabilityMeasure ((additiveExpPairMeasure γ Δ_star).map (propExpReplicate ψ₀)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_propExpReplicate ψ₀).aemeasurable).mpr
      inferInstance
  apply Measure.eq_of_cdf; ext b
  rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (Eventually.of_forall hnn),
    setIntegral_Iic_eq_Ioo_of_compl hcompl b, ← Measure.real, ← cdf_eq_real]
  by_cases hb0 : b ≤ 0
  · rw [ite_eq_left hb0, additiveExpPairMeasure_eq_weibull_one hγ hγΔ,
      cdf_map_propExpReplicate_weibull zero_lt_one hγ (div_pos hγΔ hγ) hψ₀,
      weibullInducedCDF_apply, ite_eq_left hb0, ENNReal.ofReal_zero, ENNReal.toReal_zero]
  · rw [ite_eq_right hb0]; push Not at hb0; by_cases hb1 : 1 ≤ b
    · rw [ite_eq_left hb1, additiveExpPairMeasure_eq_weibull_one hγ hγΔ,
        cdf_map_propExpReplicate_weibull zero_lt_one hγ (div_pos hγΔ hγ) hψ₀,
        weibullInducedCDF_apply, ite_eq_right (not_le.mpr hb0), ite_eq_left hb1,
        hftc 1 ⟨zero_le_one, le_rfl⟩]
      simp [F, hγΔ.ne']
    · have hb1' : b ≤ 1 := (not_le.mp hb1).le
      rw [ite_eq_right hb1, cdf_map_propExpReplicate_additiveExp hγ hγΔ hψ₀ ⟨hb0.le, hb1'⟩,
        hftc b ⟨hb0.le, hb1'⟩, ENNReal.toReal_ofReal (by
          dsimp only [F]; have := additiveDenom_pos hγ hγΔ hψ₀ ⟨hb0.le, hb1'⟩; positivity)]

/-- Finite boundary limit `(γ + Δ_star) / (γ * ψ₀)` of `additiveInducedPDF γ Δ_star ψ₀` at
`0⁺`. -/
theorem tendsto_additiveInducedPDF_nhdsGT_zero {γ Δ_star ψ₀ : ℝ} (hγ : 0 < γ)
    (hγΔ : 0 < γ + Δ_star) (hψ₀ : 0 < ψ₀) :
    Tendsto (additiveInducedPDF γ Δ_star ψ₀) (𝓝[>] 0) (𝓝 ((γ + Δ_star) / (γ * ψ₀))) := by
  have heq : additiveInducedPDF γ Δ_star ψ₀ =ᶠ[𝓝[>] 0]
      fun u ↦ γ * (γ + Δ_star) * ψ₀ / (γ * ψ₀ * (1 - u) + (γ + Δ_star) * u) ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    simp [additiveInducedPDF_apply, hu.1, hu.2]
  have hcont : ContinuousWithinAt
      (fun u : ℝ ↦ γ * (γ + Δ_star) * ψ₀ / (γ * ψ₀ * (1 - u) + (γ + Δ_star) * u) ^ 2)
      (Ico 0 1) 0 :=
    (ContinuousOn.div continuousOn_const (by fun_prop) (s := Ico (0 : ℝ) 1) fun u hu ↦
      pow_ne_zero 2 (additiveDenom_pos hγ hγΔ hψ₀ ⟨hu.1, hu.2.le⟩).ne')
      0 ⟨le_rfl, zero_lt_one⟩
  rw [tendsto_congr' heq]
  convert hcont.tendsto.mono_left (le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Ico_self)))
    using 2
  simp only [sub_zero, mul_one, mul_zero, add_zero]; field_simp [hγ.ne', hψ₀.ne']

/-- For every `ϑ ∈ (0, 1)`, `powerPerturbPDFReal ϑ` diverges to `+∞` as `u → 0⁺`. -/
theorem tendsto_powerPerturbPDFReal_nhdsGT_zero {ϑ : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (powerPerturbPDFReal ϑ) (𝓝[>] 0) atTop := by
  have heq : powerPerturbPDFReal ϑ =ᶠ[𝓝[>] 0] fun u ↦ (1 - ϑ) * u ^ (-ϑ) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    simp [powerPerturbPDFReal_apply, hu.1, hu.2]
  rw [tendsto_congr' heq]
  exact Tendsto.const_mul_atTop (by linarith [hϑ.2])
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hϑ.1))

/-- For any `0 < γ`, `0 < γ + Δ_star`, `0 < ψ₀`, and `ϑ ∈ (0, 1)`, `additiveInducedPDF` does not
agree with `powerPerturbPDFReal ϑ` even almost everywhere (nor in `{powerPerturbPDFReal ϑ |
ϑ ∈ Ioo 0 1}`), and the induced laws are distinct. -/
theorem not_ae_eq_additiveInducedPDF_powerPerturb {γ Δ_star ψ₀ : ℝ} (hγ : 0 < γ)
    (hγΔ : 0 < γ + Δ_star) (hψ₀ : 0 < ψ₀) :
    (∀ ϑ ∈ Ioo (0 : ℝ) 1, ¬ (additiveInducedPDF γ Δ_star ψ₀ =ᵐ[volume] powerPerturbPDFReal ϑ)) ∧
    additiveInducedPDF γ Δ_star ψ₀ ∉ powerPerturbPDFReal '' Ioo 0 1 ∧
    (∀ ϑ ∈ Ioo (0 : ℝ) 1,
      (additiveExpPairMeasure γ Δ_star).map (propExpReplicate ψ₀) ≠ powerPerturbMeasure ϑ) := by
  have hnot_ae : ∀ ϑ ∈ Ioo (0 : ℝ) 1,
      ¬ (additiveInducedPDF γ Δ_star ψ₀ =ᵐ[volume] powerPerturbPDFReal ϑ) := fun ϑ hϑ hae ↦ by
    let L := (γ + Δ_star) / (γ * ψ₀)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (((tendsto_order.mp (tendsto_additiveInducedPDF_nhdsGT_zero hγ hγΔ hψ₀)).2 (L + 1)
          (lt_add_one L)).and
        ((tendsto_atTop.mp (tendsto_powerPerturbPDFReal_nhdsGT_zero hϑ)) (L + 2))))
    have hnull : volume (Ioo (0 : ℝ) δ) = 0 := measure_mono_null (fun u ⟨hu0, huδ⟩ ↦ by
      have ⟨h1, h2⟩ := hball (by simpa [Real.dist_eq, abs_of_pos hu0] using huδ) hu0
      exact ne_of_lt (h1.trans ((add_lt_add_right (by norm_num : (1 : ℝ) < 2) L).trans_le h2)))
      (ae_iff.mp hae)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hnull
    exact absurd hnull (not_le_of_gt hδ_pos)
  refine ⟨hnot_ae, fun ⟨ϑ, hϑ, heq⟩ ↦ hnot_ae ϑ hϑ (Eventually.of_forall (congr_fun heq.symm)),
    fun ϑ hϑ hmeas_eq ↦ ?_⟩
  rw [map_propExpReplicate_additiveExp_eq_withDensity hγ hγΔ hψ₀,
    powerPerturbMeasure_def] at hmeas_eq
  have hm1 : Measurable (additiveInducedPDF γ Δ_star ψ₀) :=
    additiveInducedPDF_def γ Δ_star ψ₀ ▸ Measurable.ite measurableSet_Ioo (by fun_prop)
      measurable_const
  have hm2 : Measurable (powerPerturbPDFReal ϑ) := powerPerturbPDFReal_def ϑ ▸
    Measurable.ite measurableSet_Ioo (measurable_const.mul (measurable_id.pow_const (-ϑ)))
      measurable_const
  refine hnot_ae ϑ hϑ ?_
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hm1.ennreal_ofReal.aemeasurable
    hm2.ennreal_ofReal.aemeasurable).mp hmeas_eq] with u hu
  have h1 : 0 ≤ additiveInducedPDF γ Δ_star ψ₀ u := by
    rw [additiveInducedPDF_apply]; split_ifs <;> positivity
  have h2 : 0 ≤ powerPerturbPDFReal ϑ u := by
    rw [powerPerturbPDFReal_apply]; split_ifs with h
    · exact mul_nonneg (by linarith [hϑ.2]) (Real.rpow_pos_of_pos h.1 (-ϑ)).le
    · exact le_rfl
  simpa only [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2] using
    congr_arg ENNReal.toReal hu

/-- Effective rate ratio `(γ + Δ_star) / (γ * ψ₀)` governing the induced replicate distribution
under `additiveExpPairMeasure γ Δ_star`. -/
noncomputable def etaRatio (γ Δ_star ψ₀ : ℝ) : ℝ := (γ + Δ_star) / (γ * ψ₀)

/-- Unapplied definitional equation for `etaRatio`. -/
theorem etaRatio_def (γ Δ_star ψ₀ : ℝ) :
    etaRatio γ Δ_star ψ₀ = (γ + Δ_star) / (γ * ψ₀) := by rfl

/-- Pointwise definitional equation for `etaRatio`. -/
@[simp]
theorem etaRatio_apply (γ Δ_star ψ₀ : ℝ) :
    etaRatio γ Δ_star ψ₀ = (γ + Δ_star) / (γ * ψ₀) := by rfl

/-- Exact mean `η log η / (η - 1)` (continuously extended by `1` at `η = 1`) of `negLogScore`
under the additive exponential model. -/
noncomputable def etaScoreMean (η : ℝ) : ℝ :=
  if η = 1 then 1 else η * Real.log η / (η - 1)

/-- Unapplied definitional equation for `etaScoreMean`. -/
theorem etaScoreMean_def :
    etaScoreMean = fun η ↦ if η = 1 then 1 else η * Real.log η / (η - 1) := by rfl

/-- Pointwise definitional equation for `etaScoreMean`. -/
@[simp]
theorem etaScoreMean_apply (η : ℝ) :
    etaScoreMean η = if η = 1 then 1 else η * Real.log η / (η - 1) := by rfl

/-- Value of `etaScoreMean` at the null ratio `η = 1`. -/
theorem etaScoreMean_one : etaScoreMean 1 = 1 := by simp

private theorem etaScoreMean_eq_setIntegral {η : ℝ} (hη : 0 < η) :
    etaScoreMean η = ∫ u in Ioo (0 : ℝ) 1, η / (1 - u + η * u) := by
  by_cases h1 : η = 1
  · subst h1
    have hconst : EqOn (fun u : ℝ ↦ (1 : ℝ) / (1 - u + 1 * u)) (fun _ ↦ 1) (Ioo 0 1) :=
      fun _ _ ↦ by ring
    rw [etaScoreMean_one, setIntegral_congr_fun measurableSet_Ioo hconst]
    simp [Measure.real, Real.volume_Ioo]
  · rw [etaScoreMean_apply, ite_eq_right h1]
    have hsub : η - 1 ≠ 0 := sub_ne_zero.mpr h1
    let H : ℝ → ℝ := fun u ↦ (η / (η - 1)) * Real.log (1 - u + η * u)
    have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - u + η * u := fun u hu ↦ by
      simpa using linear_pos_Icc zero_lt_one hη hu
    have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt H (η / (1 - u + η * u)) u := fun u hu ↦ by
      have hlin := ((hasDerivAt_id u).const_sub (1 : ℝ)).fun_add ((hasDerivAt_id u).const_mul η)
      refine ((hlin.log (hpos u hu).ne').const_mul (η / (η - 1))).congr_deriv ?_
      dsimp only [id]; field_simp [hsub, (hpos u hu).ne']; ring
    have hint : IntervalIntegrable (fun u ↦ η / (1 - u + η * u)) volume 0 1 :=
      (uIcc_of_le (zero_le_one (α := ℝ)) ▸ (ContinuousOn.div continuousOn_const (by fun_prop)
        fun u hu ↦ (hpos u hu).ne')).intervalIntegrable
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (uIcc_of_le (zero_le_one (α := ℝ)) ▸ fun u hu ↦
          (hderiv u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hderiv u (by rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
                                  exact ⟨hu.1.le, hu.2.le⟩)).hasDerivWithinAt) hint]
    simp [H]; ring

/-- Exact expectation of `negLogScore (propExpReplicate ψ₀ y)` under
`additiveExpPairMeasure γ Δ_star` in terms of `etaScoreMean (etaRatio γ Δ_star ψ₀)`. -/
theorem integral_negLogScore_additiveExp {γ Δ_star ψ₀ : ℝ} (hγ : 0 < γ) (hγΔ : 0 < γ + Δ_star)
    (hψ₀ : 0 < ψ₀) :
    ∫ y, negLogScore (propExpReplicate ψ₀ y) ∂additiveExpPairMeasure γ Δ_star =
      etaScoreMean (etaRatio γ Δ_star ψ₀) ∧
    (γ + Δ_star ≠ γ * ψ₀ →
      ∫ y, negLogScore (propExpReplicate ψ₀ y) ∂additiveExpPairMeasure γ Δ_star =
        ((γ + Δ_star) / (γ + Δ_star - γ * ψ₀)) * Real.log ((γ + Δ_star) / (γ * ψ₀))) := by
  let η := etaRatio γ Δ_star ψ₀; have hη : 0 < η := div_pos hγΔ (mul_pos hγ hψ₀)
  have hmain : ∫ y, negLogScore (propExpReplicate ψ₀ y) ∂additiveExpPairMeasure γ Δ_star =
      etaScoreMean η := by
    rw [additiveExpPairMeasure_eq_weibull_one hγ hγΔ,
      (integral_negLogScore_weibull_eq zero_lt_one hγ (div_pos hγΔ hγ) hψ₀).1,
      etaScoreMean_eq_setIntegral hη]
    refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, hu1⟩ ↦ ?_
    rw [weibullInducedCDF_apply, ite_eq_right (not_le.mpr hu0), ite_eq_right (not_le.mpr hu1)]
    simp only [Real.rpow_one, η, etaRatio_apply]; have hu1' : 0 < 1 - u := by linarith
    field_simp [hγ.ne', hψ₀.ne', hu0.ne',
      ne_of_gt (by have := div_pos hγΔ hγ; positivity : 0 < ψ₀ * (1 - u) + (γ + Δ_star) / γ * u),
      ne_of_gt (by positivity : 0 < 1 - u + (γ + Δ_star) / (γ * ψ₀) * u)]
  refine ⟨hmain, fun hne ↦ ?_⟩
  have hη1 : η ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq (mul_pos hγ hψ₀).ne').mp h)
  rw [hmain, etaScoreMean_apply, ite_eq_right hη1]
  dsimp only [η]; rw [etaRatio_apply]; field_simp [hγ.ne', hψ₀.ne', sub_ne_zero.mpr hne]

/-- `etaScoreMean` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_etaScoreMean : StrictMonoOn etaScoreMean (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  rw [etaScoreMean_eq_setIntegral ha, etaScoreMean_eq_setIntegral hb, ← sub_pos]
  have hint : ∀ c : ℝ, 0 < c → IntegrableOn (fun u : ℝ ↦ c / (1 - u + c * u)) (Ioo 0 1) :=
    fun c hc ↦ (ContinuousOn.integrableOn_Icc (ContinuousOn.div continuousOn_const (by fun_prop)
      fun u hu ↦ ne_of_gt (by simpa using linear_pos_Icc zero_lt_one hc hu))).mono_set
      Ioo_subset_Icc_self
  rw [← integral_sub (hint b hb) (hint a ha)]
  let d : ℝ → ℝ := fun u ↦ b / (1 - u + b * u) - a / (1 - u + a * u)
  have hpos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < d u := fun u ⟨hu0, hu1⟩ ↦ by
    have hu1' : 0 < 1 - u := by linarith
    have hda : 0 < 1 - u + a * u := by positivity
    have hdb : 0 < 1 - u + b * u := by positivity
    dsimp only [d]; rw [div_sub_div _ _ hdb.ne' hda.ne']
    exact div_pos (by nlinarith) (by positivity)
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := d)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using (hpos u hu).le)
    ((hint b hb).sub (hint a ha))).mpr ?_
  rw [inter_eq_self_of_subset_right (s := Function.support d) fun u hu ↦ (hpos u hu).ne',
    Real.volume_Ioo]; norm_num

/-- Under `additiveExpPairMeasure γ Δ_star`, the negative-log score expectation exceeds `1` if and
only if `γ * (ψ₀ - 1) < Δ_star`. -/
theorem one_lt_etaScoreMean_etaRatio_iff {γ Δ_star ψ₀ : ℝ} (hγ : 0 < γ) (hγΔ : 0 < γ + Δ_star)
    (hψ₀ : 0 < ψ₀) :
    1 < etaScoreMean (etaRatio γ Δ_star ψ₀) ↔ γ * (ψ₀ - 1) < Δ_star := by
  have hη : etaRatio γ Δ_star ψ₀ ∈ Ioi (0 : ℝ) := div_pos hγΔ (mul_pos hγ hψ₀)
  nth_rw 1 [← etaScoreMean_one]
  rw [strictMonoOn_etaScoreMean.lt_iff_lt zero_lt_one hη, etaRatio_apply,
    one_lt_div (mul_pos hγ hψ₀)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Limiting average expected log-likelihood across `m` pairs under `additiveExpPairMeasure`. -/
noncomputable def additiveExpectedLogLik {m : ℕ} (γ : Fin m → ℝ) (Δ_star ψ : ℝ) : ℝ :=
  Real.log ψ - (2 / (m : ℝ)) * ∑ j, γ j * (γ j + Δ_star) *
    ∫ z in Ioi 0, Real.log (1 + ψ * z) / (γ j + (γ j + Δ_star) * z) ^ 2

/-- Unapplied definitional equation for `additiveExpectedLogLik`. -/
theorem additiveExpectedLogLik_def {m : ℕ} (γ : Fin m → ℝ) (Δ_star : ℝ) :
    additiveExpectedLogLik γ Δ_star = fun ψ ↦
      Real.log ψ - (2 / (m : ℝ)) * ∑ j, γ j * (γ j + Δ_star) *
        ∫ z in Ioi 0, Real.log (1 + ψ * z) / (γ j + (γ j + Δ_star) * z) ^ 2 := by rfl

/-- Pointwise definitional equation for `additiveExpectedLogLik`. -/
@[simp]
theorem additiveExpectedLogLik_apply {m : ℕ} (γ : Fin m → ℝ) (Δ_star ψ : ℝ) :
    additiveExpectedLogLik γ Δ_star ψ =
      Real.log ψ - (2 / (m : ℝ)) * ∑ j, γ j * (γ j + Δ_star) *
        ∫ z in Ioi 0, Real.log (1 + ψ * z) / (γ j + (γ j + Δ_star) * z) ^ 2 := by rfl

private theorem additiveExpectedLogLik_eq_sum_weibull {m : ℕ} (hm : 1 ≤ m) {γ : Fin m → ℝ}
    (Δ_star : ℝ) (hγ : ∀ j, 0 < γ j) (ψ : ℝ) :
    additiveExpectedLogLik γ Δ_star ψ =
      (m : ℝ)⁻¹ * ∑ j, weibullExpectedLogLik 1 ((γ j + Δ_star) / γ j) ψ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ j, weibullExpectedLogLik 1 ((γ j + Δ_star) / γ j) ψ =
      Real.log ψ - 2 * (γ j * (γ j + Δ_star) *
        ∫ z in Ioi 0, Real.log (1 + ψ * z) / (γ j + (γ j + Δ_star) * z) ^ 2) := fun j ↦ by
    rw [weibullExpectedLogLik_apply, ← integral_const_mul (r := γ j * (γ j + Δ_star))]
    congr 2; refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    rw [weibullRatioPDF_apply, ite_eq_left hz]
    simp only [sub_self, Real.rpow_zero, Real.rpow_one, mul_one]; field_simp [(hγ j).ne']
  rw [additiveExpectedLogLik_apply]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hm_ne]

/-- Score derivative of `additiveExpectedLogLik γ Δ_star` on `(0, ∞)`. -/
theorem hasDerivAt_additiveExpectedLogLik {m : ℕ} (hm : 1 ≤ m) {γ : Fin m → ℝ} {Δ_star ψ : ℝ}
    (hγ : ∀ j, 0 < γ j) (hγΔ : ∀ j, 0 < γ j + Δ_star) (hψ : 0 < ψ) :
    HasDerivAt (additiveExpectedLogLik γ Δ_star)
      (ψ⁻¹ - (2 / (m : ℝ)) * ∑ j, γ j * (γ j + Δ_star) *
        ∫ z in Ioi 0, z / ((1 + ψ * z) * (γ j + (γ j + Δ_star) * z) ^ 2)) ψ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show additiveExpectedLogLik γ Δ_star =
    fun w ↦ (m : ℝ)⁻¹ * ∑ j, weibullExpectedLogLik 1 ((γ j + Δ_star) / γ j) w from
      funext (additiveExpectedLogLik_eq_sum_weibull hm Δ_star hγ)]
  convert ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    hasDerivAt_weibullExpectedLogLik zero_lt_one (div_pos (hγΔ j) (hγ j)) hψ).const_mul
      (m : ℝ)⁻¹) using 1
  have hterm : ∀ j, 2 * ((γ j + Δ_star) / γ j) * 1 *
        (∫ z in Ioi 0, z ^ (1 : ℝ) / ((1 + (γ j + Δ_star) / γ j * z ^ (1 : ℝ)) ^ 2 *
          (1 + ψ * z))) =
      2 * (γ j * (γ j + Δ_star) *
        ∫ z in Ioi 0, z / ((1 + ψ * z) * (γ j + (γ j + Δ_star) * z) ^ 2)) := fun j ↦ by
    rw [mul_one, ← integral_const_mul (r := 2 * ((γ j + Δ_star) / γ j)),
      ← mul_assoc 2, ← integral_const_mul (r := 2 * (γ j * (γ j + Δ_star)))]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    simp only [Real.rpow_one]
    field_simp [(hγ j).ne', (add_pos zero_lt_one (mul_pos (div_pos (hγΔ j) (hγ j)) hz)).ne',
      (add_pos (hγ j) (mul_pos (hγΔ j) hz)).ne', (add_pos zero_lt_one (mul_pos hψ hz)).ne']
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hm_ne]

private theorem additiveScore_scale_eq {γ γΔ ψ₀ : ℝ} (hγ : 0 < γ) (hγΔ : 0 < γΔ) (hψ₀ : 0 < ψ₀)
    (hne : γΔ / γ ≠ ψ₀) :
    γ * γΔ * ∫ z in Ioi 0, z / ((1 + ψ₀ * z) * (γ + γΔ * z) ^ 2) =
      ((γΔ / γ) * Real.log ((γΔ / γ) / ψ₀) + ψ₀ - γΔ / γ) / (γΔ / γ - ψ₀) ^ 2 := by
  let ψ_s := γΔ / γ; have hψ_s : 0 < ψ_s := div_pos hγΔ hγ
  have hrew : γ * γΔ * ∫ z in Ioi 0, z / ((1 + ψ₀ * z) * (γ + γΔ * z) ^ 2) =
      (1 / 2 : ℝ) * (2 * ψ_s * ∫ z in Ioi 0, z / ((1 + ψ_s * z) ^ 2 * (1 + ψ₀ * z))) := by
    rw [show (1 / 2 : ℝ) * (2 * ψ_s * ∫ z in Ioi 0, z / ((1 + ψ_s * z) ^ 2 * (1 + ψ₀ * z))) =
        ∫ z in Ioi 0, ψ_s * (z / ((1 + ψ_s * z) ^ 2 * (1 + ψ₀ * z))) by
          rw [integral_const_mul]; ring, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    dsimp only [ψ_s]
    field_simp [hγ.ne', (add_pos zero_lt_one (mul_pos hψ₀ hz)).ne',
      (add_pos hγ (mul_pos hγΔ hz)).ne', (add_pos zero_lt_one (mul_pos hψ_s hz)).ne']
  rw [hrew, weibullScore_integral_one_eq hψ_s hψ₀ hne.symm]; ring

/-- Closed-form score integral at the null intersection `Δ_star = 0` (`ψ₀ ≠ 1`) and first-order
`O(Δ_star)` remainder around `Δ_star = 0`. -/
theorem additiveScore_integral_null_eq {γ ψ₀ : ℝ} (hγ : 0 < γ) (hψ₀ : 0 < ψ₀) (hne : ψ₀ ≠ 1) :
    γ ^ 2 * ∫ z in Ioi 0, z / ((1 + ψ₀ * z) * (γ + γ * z) ^ 2) =
      (ψ₀ - 1 - Real.log ψ₀) / (ψ₀ - 1) ^ 2 ∧
    (fun Δ_star : ℝ ↦
      γ * (γ + Δ_star) * (∫ z in Ioi 0, z / ((1 + ψ₀ * z) * (γ + (γ + Δ_star) * z) ^ 2)) -
        ((γ + Δ_star) / γ) * ((ψ₀ - 1 - Real.log ψ₀) / (ψ₀ - 1) ^ 2)) =O[𝓝 0] id := by
  have hnull : γ ^ 2 * ∫ z in Ioi 0, z / ((1 + ψ₀ * z) * (γ + γ * z) ^ 2) =
      (ψ₀ - 1 - Real.log ψ₀) / (ψ₀ - 1) ^ 2 := by
    have hs := additiveScore_scale_eq hγ hγ hψ₀ (by rw [div_self hγ.ne']; exact hne.symm)
    rw [div_self hγ.ne', one_div, Real.log_inv, show (1 - ψ₀) ^ 2 = (ψ₀ - 1) ^ 2 by ring] at hs
    rw [show γ ^ 2 = γ * γ by ring, hs]; ring
  refine ⟨hnull, ?_⟩
  let R : ℝ → ℝ := fun Δ ↦
    (((γ + Δ) / γ) * Real.log (((γ + Δ) / γ) / ψ₀) + ψ₀ - (γ + Δ) / γ) /
      ((γ + Δ) / γ - ψ₀) ^ 2 - ((γ + Δ) / γ) * ((ψ₀ - 1 - Real.log ψ₀) / (ψ₀ - 1) ^ 2)
  have hR0 : R 0 = 0 := by
    dsimp only [R]; rw [add_zero, div_self hγ.ne', one_div, Real.log_inv,
      show (1 - ψ₀) ^ 2 = (ψ₀ - 1) ^ 2 by ring]; ring
  have hδ : 0 < min (γ / 2) (γ * |1 - ψ₀| / 2) := lt_min (by positivity)
    (div_pos (mul_pos hγ (abs_pos.mpr (sub_ne_zero.mpr hne.symm))) zero_lt_two)
  have heq_loc : (fun Δ : ℝ ↦
      γ * (γ + Δ) * (∫ z in Ioi 0, z / ((1 + ψ₀ * z) * (γ + (γ + Δ) * z) ^ 2)) -
        ((γ + Δ) / γ) * ((ψ₀ - 1 - Real.log ψ₀) / (ψ₀ - 1) ^ 2)) =ᶠ[𝓝 0] R := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with Δ hΔ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hΔ
    have h1 := lt_of_lt_of_le hΔ (min_le_left _ _); have h2 := lt_of_lt_of_le hΔ (min_le_right _ _)
    have hγΔ : 0 < γ + Δ := by linarith [abs_lt.mp h1]
    have hne_s : (γ + Δ) / γ ≠ ψ₀ := fun h ↦ by
      have : Δ = γ * (ψ₀ - 1) := by field_simp [hγ.ne'] at h; linarith
      rw [this, abs_mul, abs_of_pos hγ, abs_sub_comm] at h2
      linarith [mul_pos hγ (abs_pos.mpr (sub_ne_zero.mpr hne.symm))]
    dsimp only [R]; rw [sub_left_inj]; exact additiveScore_scale_eq hγ hγΔ hψ₀ hne_s
  have hp : DifferentiableAt ℝ (fun Δ : ℝ ↦ (γ + Δ) / γ) 0 := by fun_prop
  have hdiff : DifferentiableAt ℝ R 0 := (((hp.mul ((hp.div_const ψ₀).log
      (by simp [hγ.ne', hψ₀.ne']))).add_const ψ₀ |>.sub hp).div ((hp.sub_const ψ₀).pow 2)
      (by dsimp only [Pi.pow_apply]; rw [add_zero, div_self hγ.ne']
          exact pow_ne_zero 2 (sub_ne_zero.mpr hne.symm))).sub
    (hp.mul_const _)
  have hbig : R =O[𝓝 0] fun Δ : ℝ ↦ Δ - 0 := by
    simpa only [hR0, sub_zero] using hdiff.hasDerivAt.isBigO_sub
  exact (hbig.congr' EventuallyEq.rfl (Eventually.of_forall fun Δ ↦ by simp)).congr'
    heq_loc.symm EventuallyEq.rfl

/-- At the null treatment intersection `Δ_star = 0`, `ψ = 1` is the strict global maximizer of
`additiveExpectedLogLik γ 0` on `(0, ∞)` and unique positive solution of its score equation. -/
theorem additiveExpectedLogLik_null_lt_one {m : ℕ} (hm : 1 ≤ m) {γ : Fin m → ℝ}
    (hγ : ∀ j, 0 < γ j) {ψ : ℝ} (hψ : 0 < ψ) :
    (ψ ≠ 1 → additiveExpectedLogLik γ 0 ψ < additiveExpectedLogLik γ 0 1) ∧
    (deriv (additiveExpectedLogLik γ 0) ψ = 0 ↔ ψ = 1) := by
  have heq : additiveExpectedLogLik γ 0 = weibullExpectedLogLik 1 1 := by
    ext w; rw [additiveExpectedLogLik_eq_sum_weibull hm 0 hγ w]
    simp_rw [add_zero, fun j ↦ div_self (hγ j).ne', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
  have hpt : weibullPseudoTrue 1 1 = 1 := by simp [weibullPseudoTrue_apply]
  rw [heq]; refine ⟨fun hne ↦ ?_, ?_⟩
  · simpa only [hpt] using weibullExpectedLogLik_lt_pseudoTrue zero_lt_one zero_lt_one hψ
      (by simpa only [hpt] using hne)
  · rw [(hasDerivAt_weibullExpectedLogLik zero_lt_one zero_lt_one hψ).deriv, sub_eq_zero,
      weibullScore_eq_iff_pseudoTrue zero_lt_one zero_lt_one hψ, hpt, eq_comm]

/-- Finite-sample average score integral across `m` pairs under `additiveExpPairMeasure`. -/
noncomputable def additiveScoreAvg {m : ℕ} (γ : Fin m → ℝ) (Δ_star ψ : ℝ) : ℝ :=
  (2 / (m : ℝ)) * ∑ j, γ j * (γ j + Δ_star) *
    ∫ z in Ioi 0, z / ((1 + ψ * z) * (γ j + (γ j + Δ_star) * z) ^ 2)

/-- Unapplied definitional equation for `additiveScoreAvg`. -/
theorem additiveScoreAvg_def {m : ℕ} (γ : Fin m → ℝ) (Δ_star : ℝ) :
    additiveScoreAvg γ Δ_star = fun ψ ↦ (2 / (m : ℝ)) * ∑ j, γ j * (γ j + Δ_star) *
      ∫ z in Ioi 0, z / ((1 + ψ * z) * (γ j + (γ j + Δ_star) * z) ^ 2) := by rfl

/-- Pointwise definitional equation for `additiveScoreAvg`. -/
@[simp]
theorem additiveScoreAvg_apply {m : ℕ} (γ : Fin m → ℝ) (Δ_star ψ : ℝ) :
    additiveScoreAvg γ Δ_star ψ = (2 / (m : ℝ)) * ∑ j, γ j * (γ j + Δ_star) *
      ∫ z in Ioi 0, z / ((1 + ψ * z) * (γ j + (γ j + Δ_star) * z) ^ 2) := by rfl

/-- Derivative of `additiveExpectedLogLik γ Δ_star` on `(0, ∞)` written in terms of
`additiveScoreAvg`. -/
theorem deriv_additiveExpectedLogLik_eq {m : ℕ} (hm : 1 ≤ m) {γ : Fin m → ℝ} {Δ_star ψ : ℝ}
    (hγ : ∀ j, 0 < γ j) (hγΔ : ∀ j, 0 < γ j + Δ_star) (hψ : 0 < ψ) :
    deriv (additiveExpectedLogLik γ Δ_star) ψ = ψ⁻¹ - additiveScoreAvg γ Δ_star ψ := by
  simpa only [additiveScoreAvg_apply] using (hasDerivAt_additiveExpectedLogLik hm hγ hγΔ hψ).deriv

/-- Uniform finite-`m` and `m → ∞` first-order expansion of the additive average score integral
around `Δ_star = 0`. -/
theorem exists_bound_additiveScoreAvg_sub {γ_seq : ℕ → ℝ} {c ψ₀ : ℝ} (hc : 0 < c)
    (hγ : ∀ j : ℕ, c ≤ γ_seq j) (hψ₀ : 0 < ψ₀) (hne : ψ₀ ≠ 1) :
    ∃ δ > 0, ∃ C ≥ 0,
      (∀ Δ_star, |Δ_star| < δ → ∀ m ≥ 1,
        |additiveScoreAvg (fun j : Fin m ↦ γ_seq j) Δ_star ψ₀ -
          ((ψ₀ - 1 - Real.log ψ₀) / (ψ₀ - 1) ^ 2) *
            ((2 / (m : ℝ)) * ∑ j : Fin m, (γ_seq j + Δ_star) / γ_seq j)| ≤ C * |Δ_star|) ∧
      (∀ Δ_star a S, |Δ_star| < δ →
        Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, (γ_seq j + Δ_star) / γ_seq j)
          atTop (𝓝 a) →
        Tendsto (fun m : ℕ ↦ additiveScoreAvg (fun j : Fin m ↦ γ_seq j) Δ_star ψ₀)
          atTop (𝓝 S) →
        |S - 2 * a * ((ψ₀ - 1 - Real.log ψ₀) / (ψ₀ - 1) ^ 2)| ≤ C * |Δ_star|) := by
  let L₀ : ℝ := (ψ₀ - 1 - Real.log ψ₀) / (ψ₀ - 1) ^ 2
  let δ₀ : ℝ := min (1 / 2) (|1 - ψ₀| / 2)
  have hδ₀ : 0 < δ₀ :=
    lt_min (by norm_num) (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) zero_lt_two)
  let num : ℝ → ℝ := fun u ↦ (1 + u) * Real.log ((1 + u) / ψ₀) + ψ₀ - (1 + u)
  let R : ℝ → ℝ := fun u ↦ num u / (1 + u - ψ₀) ^ 2
  let g : ℝ → ℝ := fun u ↦ R u - L₀ * (1 + u)
  let g' : ℝ → ℝ := fun u ↦
    (Real.log ((1 + u) / ψ₀) * (1 + u - ψ₀) ^ 2 - num u * (2 * (1 + u - ψ₀))) /
      ((1 + u - ψ₀) ^ 2) ^ 2 - L₀
  have hu_pos : ∀ u ∈ Icc (-δ₀) δ₀, 0 < 1 + u := fun u hu ↦ by
    linarith [hu.1, min_le_left (1 / 2 : ℝ) (|1 - ψ₀| / 2)]
  have hu_ne : ∀ u ∈ Icc (-δ₀) δ₀, 1 + u - ψ₀ ≠ 0 := fun u hu h0 ↦ by
    have habs : |u| ≤ |1 - ψ₀| / 2 := (abs_le.mpr hu).trans (min_le_right _ _)
    rw [show u = -(1 - ψ₀) by linarith, abs_neg] at habs
    linarith [abs_pos.mpr (sub_ne_zero.mpr hne.symm)]
  have hg_deriv : ∀ u ∈ Icc (-δ₀) δ₀, HasDerivAt g (g' u) u := fun u hu ↦ by
    have h1u : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := by simpa using (hasDerivAt_id u).const_add 1
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((1 + t) / ψ₀)) ((1 + u)⁻¹) u :=
      ((h1u.div_const ψ₀).log (div_pos (hu_pos u hu) hψ₀).ne').congr_deriv (by
        field_simp [(hu_pos u hu).ne', hψ₀.ne'])
    have hnum : HasDerivAt num (Real.log ((1 + u) / ψ₀)) u :=
      (((h1u.mul hlog).add_const ψ₀).sub h1u).congr_deriv (by
        field_simp [(hu_pos u hu).ne']; ring)
    have hden : HasDerivAt (fun t : ℝ ↦ (1 + t - ψ₀) ^ 2) (2 * (1 + u - ψ₀)) u := by
      convert ((h1u.sub_const ψ₀).pow 2) using 1; ring
    exact ((hnum.div hden (pow_ne_zero 2 (hu_ne u hu))).sub (h1u.const_mul L₀)).congr_deriv (by
      dsimp only [g']; ring)
  have hg'_cont : ContinuousOn g' (Icc (-δ₀) δ₀) := by
    have hlog_c : ContinuousOn (fun u : ℝ ↦ Real.log ((1 + u) / ψ₀)) (Icc (-δ₀) δ₀) :=
      ContinuousOn.log (by fun_prop) fun u hu ↦ (div_pos (hu_pos u hu) hψ₀).ne'
    have hnum_c : ContinuousOn num (Icc (-δ₀) δ₀) :=
      (((continuousOn_const.add continuousOn_id).mul hlog_c).add continuousOn_const).sub
        (continuousOn_const.add continuousOn_id)
    exact (ContinuousOn.div ((hlog_c.mul (by fun_prop)).sub (hnum_c.mul (by fun_prop)))
      (by fun_prop) fun u hu ↦ pow_ne_zero 2 (pow_ne_zero 2 (hu_ne u hu))).sub continuousOn_const
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  let K₀ : ℝ := max K 0; have hK₀_nn : 0 ≤ K₀ := le_max_right K 0
  have hg_lip : ∀ u ∈ Icc (-δ₀) δ₀, |g u| ≤ K₀ * |u| := fun u hu ↦ by
    have hg0 : g 0 = 0 := by
      dsimp only [g, R, num, L₀]
      rw [add_zero, one_mul, one_div, Real.log_inv, show (1 - ψ₀) ^ 2 = (ψ₀ - 1) ^ 2 by ring]
      ring
    simpa only [hg0, sub_zero, Real.norm_eq_abs] using
      (convex_Icc (-δ₀) δ₀).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt)
        (fun t ht ↦ (hK t ht).trans (le_max_left K 0)) ⟨neg_nonpos.mpr hδ₀.le, hδ₀.le⟩ hu
  have hfin : ∀ Δ_star, |Δ_star| < c * δ₀ → ∀ m ≥ 1,
      |additiveScoreAvg (fun j : Fin m ↦ γ_seq j) Δ_star ψ₀ -
        L₀ * ((2 / (m : ℝ)) * ∑ j : Fin m, (γ_seq j + Δ_star) / γ_seq j)| ≤
      (2 * K₀ / c) * |Δ_star| := fun Δ_star hΔ m hm ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ j : Fin m,
        |γ_seq j * (γ_seq j + Δ_star) *
            (∫ z in Ioi 0, z / ((1 + ψ₀ * z) * (γ_seq j + (γ_seq j + Δ_star) * z) ^ 2)) -
          L₀ * ((γ_seq j + Δ_star) / γ_seq j)| ≤ (K₀ / c) * |Δ_star| := fun j ↦ by
      have hγj : 0 < γ_seq j := lt_of_lt_of_le hc (hγ j.1)
      have hu_lt : |Δ_star / γ_seq j| < δ₀ := by
        rw [abs_div, abs_of_pos hγj, div_lt_iff₀ hγj]
        exact hΔ.trans_le (by nlinarith [hγ j.1, hδ₀])
      have hu_mem : Δ_star / γ_seq j ∈ Icc (-δ₀) δ₀ := abs_le.mp hu_lt.le
      have hγΔ : 0 < γ_seq j + Δ_star := by
        have h1 : 0 < 1 + Δ_star / γ_seq j := hu_pos _ hu_mem
        rw [show 1 + Δ_star / γ_seq j = (γ_seq j + Δ_star) / γ_seq j by
          field_simp [hγj.ne']] at h1
        exact (div_pos_iff_of_pos_right hγj).mp h1
      have hne_s : (γ_seq j + Δ_star) / γ_seq j ≠ ψ₀ := fun h ↦
        hu_ne _ hu_mem (by rw [show 1 + Δ_star / γ_seq j = (γ_seq j + Δ_star) / γ_seq j by
          field_simp [hγj.ne']]; exact sub_eq_zero.mpr h)
      rw [additiveScore_scale_eq hγj hγΔ hψ₀ hne_s, show (γ_seq j + Δ_star) / γ_seq j =
        1 + Δ_star / γ_seq j by field_simp [hγj.ne']]
      refine (hg_lip _ hu_mem).trans ?_
      rw [abs_div, abs_of_pos hγj, show (K₀ / c) * |Δ_star| = K₀ * (|Δ_star| / c) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (abs_nonneg Δ_star) hc (hγ j.1))
        hK₀_nn
    rw [show additiveScoreAvg (fun j : Fin m ↦ γ_seq j) Δ_star ψ₀ -
          L₀ * ((2 / (m : ℝ)) * ∑ j : Fin m, (γ_seq j + Δ_star) / γ_seq j) =
        (2 / (m : ℝ)) * ∑ j : Fin m, (γ_seq j * (γ_seq j + Δ_star) *
            (∫ z in Ioi 0, z / ((1 + ψ₀ * z) * (γ_seq j + (γ_seq j + Δ_star) * z) ^ 2)) -
          L₀ * ((γ_seq j + Δ_star) / γ_seq j)) by
        rw [additiveScoreAvg_apply, Finset.sum_sub_distrib, mul_sub, mul_left_comm L₀,
          ← Finset.mul_sum],
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / m)]
    calc (2 / (m : ℝ)) * |∑ j : Fin m, _|
        ≤ (2 / (m : ℝ)) * ∑ j : Fin m, |γ_seq j * (γ_seq j + Δ_star) *
            (∫ z in Ioi 0, z / ((1 + ψ₀ * z) * (γ_seq j + (γ_seq j + Δ_star) * z) ^ 2)) -
          L₀ * ((γ_seq j + Δ_star) / γ_seq j)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (2 / (m : ℝ)) * ∑ _j : Fin m, ((K₀ / c) * |Δ_star|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
      _ = (2 * K₀ / c) * |Δ_star| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  refine ⟨c * δ₀, mul_pos hc hδ₀, 2 * K₀ / c, by positivity, hfin, fun Δ_star a S hΔ ha hS ↦ ?_⟩
  have hlim_rhs : Tendsto (fun m : ℕ ↦
      L₀ * ((2 / (m : ℝ)) * ∑ j : Fin m, (γ_seq j + Δ_star) / γ_seq j)) atTop
      (𝓝 (2 * a * L₀)) := by
    rw [show (fun m : ℕ ↦ L₀ * ((2 / (m : ℝ)) * ∑ j : Fin m, (γ_seq j + Δ_star) / γ_seq j)) =
      fun m : ℕ ↦ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, (γ_seq j + Δ_star) / γ_seq j) * L₀ by ext; ring]
    exact (ha.const_mul 2).mul_const L₀
  exact le_of_tendsto (hS.sub hlim_rhs).abs (eventually_atTop.mpr ⟨1, hfin Δ_star hΔ⟩)

/-- Along limiting score values `S Δ` and nuisance averages `a Δ` near `Δ = 0`, the discrepancy
`S Δ - 2 * a Δ * ((ψ₀ - 1 - Real.log ψ₀) / (ψ₀ - 1) ^ 2)` is `O(Δ)` at `0`. -/
theorem isBigO_additiveScoreAvg_limit {γ_seq : ℕ → ℝ} {c ψ₀ : ℝ} {a S : ℝ → ℝ}
    (hc : 0 < c) (hγ : ∀ j : ℕ, c ≤ γ_seq j) (hψ₀ : 0 < ψ₀) (hne : ψ₀ ≠ 1)
    (ha : ∀ᶠ Δ_star in 𝓝 0,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, (γ_seq j + Δ_star) / γ_seq j)
        atTop (𝓝 (a Δ_star)))
    (hS : ∀ᶠ Δ_star in 𝓝 0,
      Tendsto (fun m : ℕ ↦ additiveScoreAvg (fun j : Fin m ↦ γ_seq j) Δ_star ψ₀)
        atTop (𝓝 (S Δ_star))) :
    (fun Δ_star ↦ S Δ_star - 2 * a Δ_star * ((ψ₀ - 1 - Real.log ψ₀) / (ψ₀ - 1) ^ 2)) =O[𝓝 0]
      id := by
  obtain ⟨δ, hδ, C, _, _, hlim⟩ := exists_bound_additiveScoreAvg_sub hc hγ hψ₀ hne
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ, ha, hS] with Δ hΔ haΔ hSΔ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hΔ
  simpa only [Real.norm_eq_abs, id_eq] using hlim Δ (a Δ) (S Δ) hΔ haΔ hSΔ

/-- Under `0 < c ≤ γ_seq j`, the limiting nuisance average `a Δ` of `(γ_j + Δ) / γ_j` converges
to `1` as `Δ → 0` with `a Δ - 1 = O(Δ)`. -/
theorem tendsto_additiveNuisanceAvg_nhds_zero {γ_seq : ℕ → ℝ} {c : ℝ} {a : ℝ → ℝ}
    (hc : 0 < c) (hγ : ∀ j : ℕ, c ≤ γ_seq j)
    (ha : ∀ᶠ Δ_star in 𝓝 0,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, (γ_seq j + Δ_star) / γ_seq j)
        atTop (𝓝 (a Δ_star))) :
    Tendsto a (𝓝 0) (𝓝 1) ∧ (fun Δ_star ↦ a Δ_star - 1) =O[𝓝 0] id := by
  have hbound : ∀ Δ_star,
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, (γ_seq j + Δ_star) / γ_seq j)
        atTop (𝓝 (a Δ_star)) → |a Δ_star - 1| ≤ c⁻¹ * |Δ_star| := fun Δ_star haΔ ↦ by
    refine le_of_tendsto (haΔ.sub_const 1).abs (eventually_atTop.mpr ⟨1, fun m (hm : 1 ≤ m) ↦ ?_⟩)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hdiff : (m : ℝ)⁻¹ * ∑ j : Fin m, (γ_seq j + Δ_star) / γ_seq j - 1 =
        Δ_star * ((m : ℝ)⁻¹ * ∑ j : Fin m, (γ_seq j)⁻¹) := by
      simp_rw [fun j : Fin m ↦ show (γ_seq j + Δ_star) / γ_seq j = 1 + Δ_star * (γ_seq j)⁻¹ by
        field_simp [(lt_of_lt_of_le hc (hγ j.1)).ne'], Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hm_pos.ne']; ring
    rw [hdiff, abs_mul, mul_comm |Δ_star|, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hm_pos.le)
      (Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (lt_of_lt_of_le hc (hγ j.1)).le))]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg Δ_star)
    calc (m : ℝ)⁻¹ * ∑ j : Fin m, (γ_seq j)⁻¹
        ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, c⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ inv_anti₀ hc (hγ j.1))
            (inv_nonneg.mpr hm_pos.le)
      _ = c⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  refine ⟨?_, Asymptotics.isBigO_iff.mpr ⟨c⁻¹, by
    filter_upwards [ha] with Δ hΔ
    simpa only [Real.norm_eq_abs, id_eq] using hbound Δ hΔ⟩⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos hε hc), ha] with Δ hΔ haΔ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hΔ
  calc dist (a Δ) 1 = |a Δ - 1| := Real.dist_eq _ _
    _ ≤ c⁻¹ * |Δ| := hbound Δ haΔ
    _ < c⁻¹ * (ε * c) := mul_lt_mul_of_pos_left hΔ (inv_pos.mpr hc)
    _ = ε := by field_simp [hc.ne']

/-- First-order limiting additive score equation rewritten in `x := ψ₀⁻¹` in the form
`(x - 1)² = 2 a x (log x + x⁻¹ - 1)` with `a` replacing `1 + ε`. -/
theorem additiveFirstOrder_iff_eqSolveX {ψ₀ a : ℝ} (hψ₀ : 0 < ψ₀) (hne : ψ₀ ≠ 1) :
    let x := ψ₀⁻¹
    ψ₀⁻¹ = 2 * a * ((ψ₀ - 1 - Real.log ψ₀) / (ψ₀ - 1) ^ 2) ↔
      (x - 1) ^ 2 = 2 * a * x * (Real.log x + x⁻¹ - 1) := by
  intro x; have hsub : ψ₀ - 1 ≠ 0 := sub_ne_zero.mpr hne; dsimp only [x]
  rw [Real.log_inv, inv_inv]
  constructor <;> intro h <;> field_simp [hψ₀.ne', hsub] at h ⊢ <;> linear_combination h

/-- For every limiting average `a`, `x = 1` solves `(x - 1)² = 2 a x (log x + x⁻¹ - 1)`. -/
theorem additiveFirstOrder_one_mem (a : ℝ) :
    ((1 : ℝ) - 1) ^ 2 = 2 * a * 1 * (Real.log 1 + (1 : ℝ)⁻¹ - 1) := by norm_num

/-- At the null limit `a = 1`, `x = 1` is the unique positive solution of
`(x - 1)² = 2 · 1 · x · (log x + x⁻¹ - 1)`. -/
theorem additiveFirstOrder_eq_one_iff_of_one {x : ℝ} (hx : 0 < x) :
    (x - 1) ^ 2 = 2 * 1 * x * (Real.log x + x⁻¹ - 1) ↔ x = 1 := by
  refine ⟨fun heq ↦ ?_, fun h1 ↦ h1 ▸ additiveFirstOrder_one_mem 1⟩
  let h : ℝ → ℝ := fun t ↦ 2 * t * Real.log t - t ^ 2 + 1
  have hderiv : ∀ t > 0, HasDerivAt h (2 * (Real.log t - (t - 1))) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ 2 * w) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    refine (((h1.mul (Real.hasDerivAt_log ht.ne')).sub ((hasDerivAt_id t).pow 2)).add_const
      (1 : ℝ)).congr_deriv ?_; dsimp only [id]; field_simp [ht.ne']; ring
  have hcont : ContinuousOn h (Ioi 0) := fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hx0 : h x = 0 := by
    dsimp only [h]; field_simp [hx.ne'] at heq ⊢; linear_combination -heq
  have h1 : h 1 = 0 := by simp [h]
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hanti : StrictAntiOn h (Ioc 0 1) :=
      strictAntiOn_of_deriv_neg (convex_Ioc 0 1) (hcont.mono Ioc_subset_Ioi_self) fun t ht ↦ by
        rw [interior_Ioc] at ht; rw [(hderiv t ht.1).deriv]
        have := Real.log_lt_sub_one_of_pos ht.1 ht.2.ne; linarith
    exact absurd (hx0.trans h1.symm) (hanti ⟨hx, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt).ne'
  · rfl
  · have hanti : StrictAntiOn h (Ici 1) :=
      strictAntiOn_of_deriv_neg (convex_Ici 1) (hcont.mono (Ici_subset_Ioi.mpr zero_lt_one))
        fun t ht ↦ by
          rw [interior_Ici] at ht; rw [(hderiv t (zero_lt_one.trans ht)).deriv]
          have := Real.log_lt_sub_one_of_pos (zero_lt_one.trans ht) ht.ne'; linarith
    exact absurd (hx0.trans h1.symm) (hanti self_mem_Ici hgt.le hgt).ne

private theorem additiveScoreAvg_mul_eq_sum {m : ℕ} (hm : 1 ≤ m) {γ : Fin m → ℝ} {Δ_star ψ : ℝ}
    (hγ : ∀ j, 0 < γ j) (hγΔ : ∀ j, 0 < γ j + Δ_star) (hψ : 0 < ψ) :
    ψ * additiveScoreAvg γ Δ_star ψ =
      (m : ℝ)⁻¹ * ∑ j : Fin m,
        (2 * ψ * ((γ j + Δ_star) / γ j) *
          ∫ z in Ioi 0, z / ((1 + ((γ j + Δ_star) / γ j) * z) ^ 2 * (1 + ψ * z))) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [additiveScoreAvg_apply]
  have hterm : ∀ j : Fin m,
      2 * ψ * ((γ j + Δ_star) / γ j) *
          (∫ z in Ioi 0, z / ((1 + ((γ j + Δ_star) / γ j) * z) ^ 2 * (1 + ψ * z))) =
        2 * ψ * (γ j * (γ j + Δ_star) *
          ∫ z in Ioi 0, z / ((1 + ψ * z) * (γ j + (γ j + Δ_star) * z) ^ 2)) := fun j ↦ by
    rw [← integral_const_mul (r := 2 * ψ * ((γ j + Δ_star) / γ j)),
      ← mul_assoc (2 * ψ), ← integral_const_mul (r := 2 * ψ * (γ j * (γ j + Δ_star)))]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    field_simp [(hγ j).ne', (add_pos zero_lt_one (mul_pos (div_pos (hγΔ j) (hγ j)) hz)).ne',
      (add_pos (hγ j) (mul_pos (hγΔ j) hz)).ne', (add_pos zero_lt_one (mul_pos hψ hz)).ne']
  simp_rw [hterm, ← Finset.mul_sum]
  field_simp [hm_ne]

private theorem integrableOn_unitWeibullScoreIntegrand {ψ_s ψ : ℝ} (hψ_s : 0 < ψ_s) (hψ : 0 < ψ) :
    IntegrableOn (fun z : ℝ ↦ z / ((1 + ψ_s * z) ^ 2 * (1 + ψ * z))) (Ioi 0) := by
  refine ((integrableOn_weibullRatioPDF_Ioi zero_lt_one hψ_s).1.const_mul (ψ * ψ_s)⁻¹).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  rw [Real.norm_of_nonneg (by positivity), weibullRatioPDF_apply, ite_eq_left hz]
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
  have hd1 : 0 < (1 + ψ_s * z) ^ 2 := by positivity
  have hd2 : 0 < 1 + ψ * z := by positivity
  rw [show (ψ * ψ_s)⁻¹ * (ψ_s / (1 + ψ_s * z) ^ 2) = 1 / (ψ * (1 + ψ_s * z) ^ 2) by
    field_simp [hψ.ne', hψ_s.ne', hd1.ne']]
  rw [div_le_div_iff₀ (mul_pos hd1 hd2) (mul_pos hψ hd1)]
  nlinarith

private theorem strictMonoOn_unitWeibullScore {ψ_s : ℝ} (hψ_s : 0 < ψ_s) :
    StrictMonoOn
      (fun ψ : ℝ ↦ 2 * ψ * ψ_s * ∫ z in Ioi 0, z / ((1 + ψ_s * z) ^ 2 * (1 + ψ * z))) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  dsimp only
  rw [← sub_pos, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrableOn_unitWeibullScoreIntegrand hψ_s hb).const_mul (2 * b * ψ_s))
      ((integrableOn_unitWeibullScoreIntegrand hψ_s ha).const_mul (2 * a * ψ_s))]
  let d : ℝ → ℝ := fun z ↦
    2 * b * ψ_s * (z / ((1 + ψ_s * z) ^ 2 * (1 + b * z))) -
      2 * a * ψ_s * (z / ((1 + ψ_s * z) ^ 2 * (1 + a * z)))
  have hpos : ∀ z ∈ Ioi (0 : ℝ), 0 < d z := fun z (hz : 0 < z) ↦ by
    have hd0 : 0 < (1 + ψ_s * z) ^ 2 := by positivity
    have hda : 0 < 1 + a * z := by positivity
    have hdb : 0 < 1 + b * z := by positivity
    have hrew : d z = 2 * ψ_s * (b - a) * z / ((1 + ψ_s * z) ^ 2 * (1 + a * z) * (1 + b * z)) := by
      dsimp only [d]; field_simp [hd0.ne', hda.ne', hdb.ne']; ring
    rw [hrew]; have : 0 < b - a := sub_pos.mpr hab; positivity
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := d)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using (hpos z hz).le)
    (((integrableOn_unitWeibullScoreIntegrand hψ_s hb).const_mul (2 * b * ψ_s)).sub
      ((integrableOn_unitWeibullScoreIntegrand hψ_s ha).const_mul (2 * a * ψ_s)))).mpr ?_
  rw [inter_eq_self_of_subset_right (s := Function.support d) fun z hz ↦ (hpos z hz).ne',
    Real.volume_Ioi]
  simp

private theorem continuousOn_unitWeibullScore {ψ_s : ℝ} (hψ_s : 0 < ψ_s) :
    ContinuousOn
      (fun ψ : ℝ ↦ 2 * ψ * ψ_s * ∫ z in Ioi 0, z / ((1 + ψ_s * z) ^ 2 * (1 + ψ * z))) (Ioi 0) := by
  intro ψ₀ (hψ₀ : 0 < ψ₀)
  have hc_pre : ContinuousWithinAt (fun ψ : ℝ ↦ 2 * ψ * ψ_s) (Ioi 0) ψ₀ :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousAt.continuousWithinAt
  refine hc_pre.mul ?_
  let F : ℝ → ℝ → ℝ := fun w z ↦ z / ((1 + ψ_s * z) ^ 2 * (1 + w * z))
  let F' : ℝ → ℝ → ℝ := fun w z ↦ -(z ^ 2 / ((1 + ψ_s * z) ^ 2 * (1 + w * z) ^ 2))
  have hs : Ioo (ψ₀ / 2) (2 * ψ₀) ∈ 𝓝 ψ₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hderiv : HasDerivAt (fun w ↦ ∫ z in Ioi 0, F w z) (∫ z in Ioi 0, F' ψ₀ z) ψ₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hs
      (Eventually.of_forall fun w ↦ Measurable.aestronglyMeasurable (by dsimp only [F]; fun_prop))
      (integrableOn_unitWeibullScoreIntegrand hψ_s hψ₀)
      (Measurable.aestronglyMeasurable (by dsimp only [F']; fun_prop)) ?_
      (((integrableOn_weibullRatioPDF_Ioi zero_lt_one hψ_s).1).const_mul
        ((2 / ψ₀) ^ 2 * ψ_s⁻¹)) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z) w ⟨hw1, _⟩
      have hw : 0 < w := lt_of_lt_of_le (by positivity) hw1.le
      rw [Real.norm_eq_abs, show |F' w z| = z ^ 2 / ((1 + ψ_s * z) ^ 2 * (1 + w * z) ^ 2) by
          dsimp only [F']; rw [abs_neg, abs_of_nonneg (by positivity)],
        weibullRatioPDF_apply, ite_eq_left hz]
      simp only [sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
      have hd1 : 0 < (1 + ψ_s * z) ^ 2 := by positivity
      have hd2 : 0 < (1 + w * z) ^ 2 := by positivity
      rw [show (2 / ψ₀) ^ 2 * ψ_s⁻¹ * (ψ_s / (1 + ψ_s * z) ^ 2) =
          (2 / ψ₀) ^ 2 / (1 + ψ_s * z) ^ 2 by field_simp [hψ_s.ne', hd1.ne']]
      rw [div_le_div_iff₀ (mul_pos hd1 hd2) hd1]
      have hzw : z ≤ (2 / ψ₀) * (1 + w * z) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hψ₀]; nlinarith
      have hzw2 : z ^ 2 ≤ ((2 / ψ₀) * (1 + w * z)) ^ 2 :=
        sq_le_sq' (by nlinarith) hzw
      rw [mul_pow] at hzw2
      nlinarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z) w ⟨hw1, _⟩
      have hw : 0 < w := lt_of_lt_of_le (by positivity) hw1.le
      have hlin : HasDerivAt (fun x : ℝ ↦ (1 + ψ_s * z) ^ 2 * (1 + x * z))
          ((1 + ψ_s * z) ^ 2 * z) w := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x * z) z w := by
          simpa using ((hasDerivAt_id w).mul_const z).const_add 1
        exact h1.const_mul ((1 + ψ_s * z) ^ 2)
      have hd : (1 + ψ_s * z) ^ 2 * (1 + w * z) ≠ 0 := ne_of_gt (by positivity)
      refine ((hasDerivAt_const w z).div hlin hd).congr_deriv ?_
      dsimp only [F']; field_simp [hd]; ring
  exact hderiv.continuousAt.continuousWithinAt

private theorem unitWeibullScore_le_one_of_le {ψ_s ψ : ℝ} (hψ_s : 0 < ψ_s) (hψ : 0 < ψ)
    (hle : ψ ≤ ψ_s) :
    2 * ψ * ψ_s * ∫ z in Ioi 0, z / ((1 + ψ_s * z) ^ 2 * (1 + ψ * z)) ≤ 1 := by
  have hrew : 2 * ψ * ψ_s * ∫ z in Ioi 0, z / ((1 + ψ_s * z) ^ 2 * (1 + ψ * z)) =
      2 * ψ * ψ_s * 1 *
        ∫ z in Ioi 0, z ^ (1 : ℝ) / ((1 + ψ_s * z ^ (1 : ℝ)) ^ 2 * (1 + ψ * z)) := by
    simp only [mul_one, Real.rpow_one]
  rw [hrew]
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq]
    have heq' := (weibullScore_eq_iff_pseudoTrue zero_lt_one hψ_s hψ_s).mpr
      (by simp [weibullPseudoTrue_apply])
    have hm := congrArg (ψ_s * ·) heq'
    rw [mul_inv_cancel₀ hψ_s.ne'] at hm
    linarith
  · have hneg := (weibullScore_mul_sub_one_pos_iff zero_lt_one hψ_s hψ).2.mpr
      (by simpa [weibullPseudoTrue_apply] using hlt)
    linarith

private theorem one_le_unitWeibullScore_of_le {ψ_s ψ : ℝ} (hψ_s : 0 < ψ_s) (hψ : 0 < ψ)
    (hle : ψ_s ≤ ψ) :
    1 ≤ 2 * ψ * ψ_s * ∫ z in Ioi 0, z / ((1 + ψ_s * z) ^ 2 * (1 + ψ * z)) := by
  have hrew : 2 * ψ * ψ_s * ∫ z in Ioi 0, z / ((1 + ψ_s * z) ^ 2 * (1 + ψ * z)) =
      2 * ψ * ψ_s * 1 *
        ∫ z in Ioi 0, z ^ (1 : ℝ) / ((1 + ψ_s * z ^ (1 : ℝ)) ^ 2 * (1 + ψ * z)) := by
    simp only [mul_one, Real.rpow_one]
  rw [hrew]
  rcases hle.eq_or_lt with heq | hlt
  · rw [← heq]
    have heq' := (weibullScore_eq_iff_pseudoTrue zero_lt_one hψ_s hψ_s).mpr
      (by simp [weibullPseudoTrue_apply])
    have hm := congrArg (ψ_s * ·) heq'
    rw [mul_inv_cancel₀ hψ_s.ne'] at hm
    linarith
  · have hpos := (weibullScore_mul_sub_one_pos_iff zero_lt_one hψ_s hψ).1.mpr
      (by simpa [weibullPseudoTrue_apply] using hlt)
    linarith

private theorem strictMonoOn_additiveScoreAvg_mul {m : ℕ} (hm : 1 ≤ m) {γ : Fin m → ℝ}
    {Δ_star : ℝ} (hγ : ∀ j, 0 < γ j) (hγΔ : ∀ j, 0 < γ j + Δ_star) :
    StrictMonoOn (fun ψ : ℝ ↦ ψ * additiveScoreAvg γ Δ_star ψ) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  dsimp only
  rw [additiveScoreAvg_mul_eq_sum hm hγ hγΔ ha, additiveScoreAvg_mul_eq_sum hm hγ hγΔ hb]
  exact mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
    strictMonoOn_unitWeibullScore (div_pos (hγΔ j) (hγ j)) ha hb hab) (inv_pos.mpr hm_pos)

/-- For every `m ≥ 1`, `γ_j > 0`, and `γ_j + Δ_star > 0`, `additiveExpectedLogLik γ Δ_star` admits
a unique global maximizer `ψ₀ ∈ (0, ∞)`, characterized by `ψ₀ * additiveScoreAvg γ Δ_star ψ₀ = 1`.
-/
theorem existsUnique_additiveExpectedLogLik_max {m : ℕ} (hm : 1 ≤ m) {γ : Fin m → ℝ} {Δ_star : ℝ}
    (hγ : ∀ j, 0 < γ j) (hγΔ : ∀ j, 0 < γ j + Δ_star) :
    (∃! ψ₀ : ℝ, 0 < ψ₀ ∧
      ∀ ψ > 0, additiveExpectedLogLik γ Δ_star ψ ≤ additiveExpectedLogLik γ Δ_star ψ₀) ∧
    ∀ ψ₀ > 0,
      (∀ ψ > 0, additiveExpectedLogLik γ Δ_star ψ ≤ additiveExpectedLogLik γ Δ_star ψ₀) ↔
        ψ₀ * additiveScoreAvg γ Δ_star ψ₀ = 1 := by
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let h : ℝ → ℝ := fun ψ ↦ ψ * additiveScoreAvg γ Δ_star ψ
  have hmono : StrictMonoOn h (Ioi 0) := strictMonoOn_additiveScoreAvg_mul hm hγ hγΔ
  have hcont_L : ContinuousOn (additiveExpectedLogLik γ Δ_star) (Ioi 0) :=
    fun w hw ↦ (hasDerivAt_additiveExpectedLogLik hm hγ hγΔ hw).continuousAt.continuousWithinAt
  have hcont_h : ContinuousOn h (Ioi 0) := by
    have hsum_cont : ContinuousOn (fun ψ : ℝ ↦ (m : ℝ)⁻¹ * ∑ j : Fin m,
        (2 * ψ * ((γ j + Δ_star) / γ j) *
          ∫ z in Ioi 0, z / ((1 + ((γ j + Δ_star) / γ j) * z) ^ 2 * (1 + ψ * z)))) (Ioi 0) := by
      refine continuousOn_const.mul ?_
      induction (Finset.univ : Finset (Fin m)) using Finset.induction with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (continuousOn_unitWeibullScore (div_pos (hγΔ a) (hγ a))).add ih
    exact hsum_cont.congr fun ψ hψ ↦ additiveScoreAvg_mul_eq_sum hm hγ hγΔ hψ
  have hiff : ∀ ψ₀ > 0,
      (∀ ψ > 0, additiveExpectedLogLik γ Δ_star ψ ≤ additiveExpectedLogLik γ Δ_star ψ₀) ↔
        h ψ₀ = 1 := by
    intro ψ₀ hψ₀
    constructor
    · intro hmax
      have hloc : IsLocalMax (additiveExpectedLogLik γ Δ_star) ψ₀ := by
        filter_upwards [Ioi_mem_nhds hψ₀] with ψ hψ using hmax ψ hψ
      have hd0 := hloc.hasDerivAt_eq_zero (hasDerivAt_additiveExpectedLogLik hm hγ hγΔ hψ₀)
      rw [← additiveScoreAvg_apply] at hd0
      have hm1 := congrArg (ψ₀ * ·) hd0
      rw [mul_sub, mul_inv_cancel₀ hψ₀.ne', mul_zero] at hm1
      dsimp only [h]; linarith
    · intro hroot ψ hψ
      rcases lt_trichotomy ψ ψ₀ with hlt | rfl | hgt
      · refine (strictMonoOn_of_deriv_pos (convex_Ioc 0 ψ₀) (hcont_L.mono Ioc_subset_Ioi_self)
          ?_ ⟨hψ, hlt.le⟩ ⟨hψ₀, le_rfl⟩ hlt).le
        rw [interior_Ioc]; intro x ⟨hx0, hx1⟩
        rw [deriv_additiveExpectedLogLik_eq hm hγ hγΔ hx0]
        have hlt_h : h x < h ψ₀ := hmono hx0 hψ₀ hx1
        have hlt1 : x * additiveScoreAvg γ Δ_star x < 1 := by
          dsimp only [h] at hlt_h hroot; linarith
        have hmul : x * (x⁻¹ - additiveScoreAvg γ Δ_star x) =
          1 - x * additiveScoreAvg γ Δ_star x := by
          rw [mul_sub, mul_inv_cancel₀ hx0.ne']
        nlinarith
      · exact le_rfl
      · refine (strictAntiOn_of_deriv_neg (convex_Ici ψ₀) (hcont_L.mono (Ici_subset_Ioi.mpr hψ₀))
          ?_ self_mem_Ici hgt.le hgt).le
        rw [interior_Ici]; intro x (hx1 : ψ₀ < x)
        have hx0 : 0 < x := hψ₀.trans hx1
        rw [deriv_additiveExpectedLogLik_eq hm hγ hγΔ hx0]
        have hgt_h : h ψ₀ < h x := hmono hψ₀ hx0 hx1
        have hgt1 : 1 < x * additiveScoreAvg γ Δ_star x := by
          dsimp only [h] at hgt_h hroot; linarith
        have hmul : x * (x⁻¹ - additiveScoreAvg γ Δ_star x) =
          1 - x * additiveScoreAvg γ Δ_star x := by
          rw [mul_sub, mul_inv_cancel₀ hx0.ne']
        nlinarith
  let ψ_s : Fin m → ℝ := fun j ↦ (γ j + Δ_star) / γ j
  let a : ℝ := Finset.univ.inf' Finset.univ_nonempty ψ_s
  let b : ℝ := Finset.univ.sup' Finset.univ_nonempty ψ_s
  have ha_pos : 0 < a := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
    div_pos (hγΔ j) (hγ j)
  have hab : a ≤ b := (Finset.inf'_le ψ_s (Finset.mem_univ ⟨0, hm⟩)).trans
    (Finset.le_sup' ψ_s (Finset.mem_univ ⟨0, hm⟩))
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have ha_le : h a ≤ 1 := by
    dsimp only [h]; rw [additiveScoreAvg_mul_eq_sum hm hγ hγΔ ha_pos]
    calc (m : ℝ)⁻¹ * ∑ j : Fin m, _
        ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            unitWeibullScore_le_one_of_le (div_pos (hγΔ j) (hγ j)) ha_pos
              (Finset.inf'_le ψ_s (Finset.mem_univ j))) (inv_nonneg.mpr hm_pos.le)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hm_pos.ne']
  have hb_ge : 1 ≤ h b := by
    dsimp only [h]; rw [additiveScoreAvg_mul_eq_sum hm hγ hγΔ hb_pos]
    calc (1 : ℝ) = (m : ℝ)⁻¹ * ∑ _j : Fin m, (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hm_pos.ne']
      _ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, _ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            one_le_unitWeibullScore_of_le (div_pos (hγΔ j) (hγ j)) hb_pos
              (Finset.le_sup' ψ_s (Finset.mem_univ j))) (inv_nonneg.mpr hm_pos.le)
  obtain ⟨ψ_star, hψ_Icc, hψ_eq⟩ :=
    intermediate_value_Icc hab (hcont_h.mono fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1) ⟨ha_le, hb_ge⟩
  have hψ_pos : 0 < ψ_star := lt_of_lt_of_le ha_pos hψ_Icc.1
  refine ⟨⟨ψ_star, ⟨hψ_pos, (hiff ψ_star hψ_pos).mpr hψ_eq⟩, fun ψ' ⟨hψ'_pos, hψ'_max⟩ ↦ ?_⟩,
    hiff⟩
  exact hmono.injOn hψ'_pos hψ_pos (((hiff ψ' hψ'_pos).mp hψ'_max).trans hψ_eq.symm)

/-- Uniform finite-`m` bound `|ψ₀ - 1| ≤ c⁻¹ * |Δ_star|` on the unique maximizer `ψ₀` of
`additiveExpectedLogLik γ Δ_star` whenever `0 < c ≤ γ j` for all `j` and `|Δ_star| < c`. -/
theorem abs_additivePseudoTrue_sub_one_le {m : ℕ} (hm : 1 ≤ m) {γ : Fin m → ℝ} {c Δ_star ψ₀ : ℝ}
    (hc : 0 < c) (hγ : ∀ j, c ≤ γ j) (hΔ : |Δ_star| < c) (hψ₀ : 0 < ψ₀)
    (hmax : ∀ ψ > 0, additiveExpectedLogLik γ Δ_star ψ ≤ additiveExpectedLogLik γ Δ_star ψ₀) :
    |ψ₀ - 1| ≤ c⁻¹ * |Δ_star| := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hγ_pos : ∀ j, 0 < γ j := fun j ↦ lt_of_lt_of_le hc (hγ j)
  have hγΔ_pos : ∀ j, 0 < γ j + Δ_star := fun j ↦ by linarith [(abs_lt.mp hΔ).1, hγ j]
  let a : ℝ := 1 - c⁻¹ * |Δ_star|
  let b : ℝ := 1 + c⁻¹ * |Δ_star|
  have ha_pos : 0 < a := by
    dsimp only [a]; rw [sub_pos, inv_mul_lt_iff₀ hc]; linarith
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hbounds : ∀ j : Fin m, a ≤ (γ j + Δ_star) / γ j ∧ (γ j + Δ_star) / γ j ≤ b := fun j ↦ by
    have hrew : (γ j + Δ_star) / γ j - 1 = Δ_star / γ j := by field_simp [(hγ_pos j).ne']; ring
    have habs : |(γ j + Δ_star) / γ j - 1| ≤ c⁻¹ * |Δ_star| := by
      rw [hrew, abs_div, abs_of_pos (hγ_pos j), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (hγ j)) (abs_nonneg Δ_star)
    have hpair := abs_le.mp habs
    exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hroot : ψ₀ * additiveScoreAvg γ Δ_star ψ₀ = 1 :=
    ((existsUnique_additiveExpectedLogLik_max hm hγ_pos hγΔ_pos).2 ψ₀ hψ₀).mp hmax
  have ha_le : a * additiveScoreAvg γ Δ_star a ≤ 1 := by
    rw [additiveScoreAvg_mul_eq_sum hm hγ_pos hγΔ_pos ha_pos]
    calc (m : ℝ)⁻¹ * ∑ j : Fin m, _
        ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            unitWeibullScore_le_one_of_le (div_pos (hγΔ_pos j) (hγ_pos j)) ha_pos
              (hbounds j).1) (inv_nonneg.mpr hm_pos.le)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hm_pos.ne']
  have hb_ge : 1 ≤ b * additiveScoreAvg γ Δ_star b := by
    rw [additiveScoreAvg_mul_eq_sum hm hγ_pos hγΔ_pos hb_pos]
    calc (1 : ℝ) = (m : ℝ)⁻¹ * ∑ _j : Fin m, (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hm_pos.ne']
      _ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, _ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            one_le_unitWeibullScore_of_le (div_pos (hγΔ_pos j) (hγ_pos j)) hb_pos
              (hbounds j).2) (inv_nonneg.mpr hm_pos.le)
  have hmono := strictMonoOn_additiveScoreAvg_mul hm hγ_pos hγΔ_pos
  have hle_a : a ≤ ψ₀ := by
    by_contra hlt; push Not at hlt
    have := hmono hψ₀ ha_pos hlt
    dsimp only at this; linarith
  have hle_b : ψ₀ ≤ b := by
    by_contra hlt; push Not at hlt
    have := hmono hb_pos hψ₀ hlt
    dsimp only at this; linarith
  exact abs_le.mpr ⟨by dsimp only [a] at hle_a; linarith, by dsimp only [b] at hle_b; linarith⟩

/-- Uniform local `O(|Δ_star|)` rate and convergence to `1` as `Δ_star → 0` for any limiting
pseudo-true maximizer `ψ_lim Δ_star` of `additiveExpectedLogLik` under `0 < c ≤ γ_seq j`. -/
theorem isBigO_additivePseudoTrue_sub_one {γ_seq : ℕ → ℝ} {c : ℝ} {ψ_lim : ℝ → ℝ}
    (hc : 0 < c) (hγ : ∀ j : ℕ, c ≤ γ_seq j)
    (hlim : ∀ᶠ Δ_star in 𝓝 0,
      ∃ ψ_m : ℕ → ℝ,
        (∀ m ≥ 1, 0 < ψ_m m ∧ ∀ ψ > 0,
          additiveExpectedLogLik (fun j : Fin m ↦ γ_seq j) Δ_star ψ ≤
            additiveExpectedLogLik (fun j : Fin m ↦ γ_seq j) Δ_star (ψ_m m)) ∧
        Tendsto ψ_m atTop (𝓝 (ψ_lim Δ_star))) :
    Tendsto ψ_lim (𝓝 0) (𝓝 1) ∧ (fun Δ_star ↦ ψ_lim Δ_star - 1) =O[𝓝 0] id := by
  have hev_bound : ∀ᶠ Δ_star in 𝓝 (0 : ℝ), |ψ_lim Δ_star - 1| ≤ c⁻¹ * |Δ_star| := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc, hlim] with Δ hΔ ⟨ψ_m, hmax_m, htend_m⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hΔ
    exact le_of_tendsto (htend_m.sub_const 1).abs (eventually_atTop.mpr ⟨1, fun m (hm : 1 ≤ m) ↦
      abs_additivePseudoTrue_sub_one_le hm hc (fun j ↦ hγ j.1) hΔ (hmax_m m hm).1 (hmax_m m hm).2⟩)
  refine ⟨?_, Asymptotics.isBigO_iff.mpr ⟨c⁻¹, ?_⟩⟩
  · rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos hε hc), hev_bound] with Δ hΔ hbd
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hΔ
    calc dist (ψ_lim Δ) 1 = |ψ_lim Δ - 1| := Real.dist_eq _ _
      _ ≤ c⁻¹ * |Δ| := hbd
      _ < c⁻¹ * (ε * c) := mul_lt_mul_of_pos_left hΔ (inv_pos.mpr hc)
      _ = ε := by field_simp [hc.ne']
  · filter_upwards [hev_bound] with Δ hbd
    simpa only [Real.norm_eq_abs, id_eq] using hbd

end Papers.arxiv_2603_27718
