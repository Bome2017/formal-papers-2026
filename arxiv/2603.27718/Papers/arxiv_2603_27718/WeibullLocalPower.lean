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
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2603_27718.FisherConfidence
import Papers.arxiv_2603_27718.PlugInAsymptotics
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.BetaPrime.Basic
import TauCeti.Probability.Distributions.BetaPrime.Gamma
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Proportional Weibull Local Power: Induced Laws and Score Expectation

Distributional and score-expectation results for `exampleTrueWeibull` (Section 6.2, `secPowerPairs`,
`eqWeibullRatioDist`, `eqMono`, `inducedRepl20261115.tex`, lines 597–620) and Appendix F.1–F.2
(`secWeibullDeriv`, `secWeibullEstPsi`, lines 1122–1168) of Battey and Reid (`arXiv:2603.27718v3`),
under standard Lean axioms. Key results:
`weibullPairMeasure_one_eq_propExpPairMeasure`, `map_rpow_weibullMeasure`, `hasLaw_rpow_weibull`,
`cdf_map_ratioStat_weibull`, `map_ratioStat_weibull_eq_withDensity`, `weibullInducedCDF`,
`cdf_map_propExpReplicate_weibull`, `weibullPairDensity`, `pairLaw_weibullPairDensity`,
`map_propExpReplicate_weibull_eq_uniform_iff`, `weibullPairDensity_mem_equivClass3_iff`,
`integral_negLogScore_weibull_eq`, `strictAntiOn_integral_negLogScore_weibull`, and
`existsUnique_integral_negLogScore_weibull_eq_one`.
-/

public section

namespace Papers.arxiv_2603_27718

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set
open scoped ENNReal NNReal Topology

/-! ### Proportional Weibull local power (`exampleTrueWeibull`) and Appendix F.1–F.2 -/

/-- At unit shape `ς = 1`, `weibullPairMeasure 1 γ ψ_star` coincides with the proportional
exponential pair law `propExpPairMeasure γ ψ_star`. -/
theorem weibullPairMeasure_one_eq_propExpPairMeasure {γ ψ_star : ℝ} (hγ : 0 < γ)
    (hψ : 0 < ψ_star) :
    weibullPairMeasure 1 γ ψ_star = propExpPairMeasure γ ψ_star := by
  rw [weibullPairMeasure_def, propExpPairMeasure_def]
  simp only [weibullRateScale_apply, inv_one]
  rw [Real.rpow_neg (mul_pos hγ hψ).le, Real.rpow_one, Real.rpow_neg hγ.le, Real.rpow_one,
    weibullMeasure_one_eq_expMeasure, weibullMeasure_one_eq_expMeasure, inv_inv, inv_inv]

/-- Positivity of `weibullRateScale ς r` for `0 < r`. -/
theorem weibullRateScale_pos {ς r : ℝ} (hr : 0 < r) : 0 < weibullRateScale ς r :=
  weibullRateScale_apply ς r ▸ Real.rpow_pos_of_pos hr _

/-- Identity `x ^ (ς - 1) * x = x ^ ς` for `0 < x`. -/
private theorem rpow_sub_one_mul {x ς : ℝ} (hx : 0 < x) : x ^ (ς - 1) * x = x ^ ς := by
  rw [Real.rpow_sub hx, Real.rpow_one, div_mul_cancel₀ _ hx.ne']

private theorem ae_rpow_le_Iic {μ : Measure ℝ} (hpos : ∀ᵐ x ∂μ, 0 < x) {p z : ℝ} (hp : 0 < p)
    (hz : 0 < z) : ({x : ℝ | x ^ p ≤ z} : Set ℝ) =ᵐ[μ] Iic (z ^ p⁻¹) := by
  filter_upwards [hpos] with x hx
  simp only [mem_Iic]
  exact ⟨fun h ↦ by simpa [← Real.rpow_mul hx.le, mul_inv_cancel₀ hp.ne'] using
      Real.rpow_le_rpow (Real.rpow_nonneg hx.le p) h (inv_nonneg.mpr hp.le),
    fun h ↦ by simpa [← Real.rpow_mul hz.le, inv_mul_cancel₀ hp.ne'] using
      Real.rpow_le_rpow hx.le h hp.le⟩

/-- Strict positivity of `a * (1 - u) + b * u` on `[0, 1]` for positive `a, b`. -/
private theorem linear_pos_Icc {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < a * (1 - u) + b * u := by
  have h1u : 0 ≤ 1 - u := by linarith [hu.2]
  rcases hu.1.eq_or_lt with rfl | hu0
  · simp [ha]
  · positivity

private theorem measure_real_rpow_le_nonpos {μ : Measure ℝ} (hpos : ∀ᵐ x ∂μ, 0 < x) {p z : ℝ}
    (hz : z ≤ 0) : μ.real {x : ℝ | x ^ p ≤ z} = 0 := by
  have hsub : {x : ℝ | x ^ p ≤ z} ⊆ (Ioi (0 : ℝ))ᶜ := fun x hx (hx0 : 0 < x) ↦
    not_lt_of_ge (hx.trans hz) (Real.rpow_pos_of_pos hx0 p)
  rw [Measure.real, measure_mono_null hsub (ae_iff.mp hpos), ENNReal.toReal_zero]

/-- Raising a `weibullMeasure ς (weibullRateScale ς r)` variate to the power `ς` yields
`expMeasure r`. -/
theorem map_rpow_weibullMeasure {ς r : ℝ} (hς : 0 < ς) (hr : 0 < r) :
    (weibullMeasure ς (weibullRateScale ς r)).map (fun y : ℝ ↦ y ^ ς) = expMeasure r := by
  let lam := weibullRateScale ς r; have hlam : 0 < lam := weibullRateScale_pos hr
  have := isProbabilityMeasure_weibullMeasure hς hlam; have := isProbabilityMeasure_expMeasure hr
  have hm : Measurable (fun y : ℝ ↦ y ^ ς) := measurable_id.pow_const ς
  have _ : IsProbabilityMeasure ((weibullMeasure ς lam).map (fun y : ℝ ↦ y ^ ς)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf; ext x; rw [Measure.cdf_map _ _ hm.aemeasurable, cdf_expMeasure_eq hr]
  change (weibullMeasure ς lam).real {y | y ^ ς ≤ x} = _
  by_cases hx : 0 < x
  · rw [ite_eq_left hx.le, Measure.real,
      measure_congr (ae_rpow_le_Iic (ae_pos_weibullMeasure ς lam) hς hx), ← Measure.real,
      ← cdf_eq_real, cdf_weibullMeasure_eq hς hlam,
      ite_eq_right (not_le.mpr (Real.rpow_pos_of_pos hx _))]
    congr 2; rw [neg_inj]
    have hdiv : x ^ ς⁻¹ / lam = (r * x) ^ ς⁻¹ := by
      simp only [lam, weibullRateScale_apply, div_eq_mul_inv, ← Real.rpow_neg hr.le, neg_neg,
        mul_comm r x, Real.mul_rpow hx.le hr.le]
    rw [hdiv, ← Real.rpow_mul (mul_pos hr hx).le, inv_mul_cancel₀ hς.ne', Real.rpow_one]
  · push Not at hx
    rw [measure_real_rpow_le_nonpos (ae_pos_weibullMeasure ς lam) hx]
    rcases hx.eq_or_lt with rfl | _ <;> simp [*]

/-- If `Y` has law `weibullMeasure ς (weibullRateScale ς r)` under `P`, then `Y ^ ς` has law
`expMeasure r` under `P`. -/
theorem hasLaw_rpow_weibull {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {ς r : ℝ} (hς : 0 < ς) (hr : 0 < r)
    (hY : HasLaw Y (weibullMeasure ς (weibullRateScale ς r)) P) :
    HasLaw (fun ω ↦ Y ω ^ ς) (expMeasure r) P :=
  (MeasurePreserving.hasLaw ⟨measurable_id.pow_const ς,
    map_rpow_weibullMeasure hς hr⟩).fun_comp hY

/-- For positive `ς`, `γ`, and `ψ`, `weibullPairMeasure ς γ ψ` is a probability measure. -/
theorem isProbabilityMeasure_weibullPairMeasure {ς γ ψ : ℝ} (hς : 0 < ς) (hγ : 0 < γ)
    (hψ : 0 < ψ) : IsProbabilityMeasure (weibullPairMeasure ς γ ψ) := by
  have : IsProbabilityMeasure (weibullMeasure ς (weibullRateScale ς (γ * ψ))) :=
    isProbabilityMeasure_weibullMeasure hς (weibullRateScale_pos (mul_pos hγ hψ))
  have : IsProbabilityMeasure (weibullMeasure ς (weibullRateScale ς γ)) :=
    isProbabilityMeasure_weibullMeasure hς (weibullRateScale_pos hγ)
  rw [weibullPairMeasure_def]; infer_instance

private theorem ae_pos_weibullMeasure_of_pos {ς lam : ℝ} (hς : 0 < ς) (hlam : 0 < lam) :
    ∀ᵐ x ∂weibullMeasure ς lam, 0 < x := by
  have := isProbabilityMeasure_weibullMeasure hς hlam
  have h0 := cdf_weibullMeasure_eq hς hlam 0
  rw [cdf_eq_real, ite_eq_left (le_refl (0 : ℝ)), Measure.real,
    ENNReal.toReal_eq_zero_iff] at h0
  have hIic : weibullMeasure ς lam (Iic 0) = 0 := h0.resolve_right (measure_ne_top _ _)
  rw [ae_iff]; simpa only [not_lt, ← Iic_def] using hIic

/-- Almost every pair under `weibullPairMeasure ς γ ψ` lies in `(0, ∞) × (0, ∞)`. -/
theorem ae_pos_weibullPairMeasure (ς γ ψ : ℝ) (hς : 0 < ς) (hγ : 0 < γ) (hψ : 0 < ψ) :
    ∀ᵐ y ∂weibullPairMeasure ς γ ψ, y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
  rw [weibullPairMeasure_def,
    Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
  filter_upwards [ae_pos_weibullMeasure_of_pos hς (weibullRateScale_pos (mul_pos hγ hψ))] with
    y₁ hy₁
  filter_upwards [ae_pos_weibullMeasure_of_pos hς (weibullRateScale_pos hγ)] with
    y₂ hy₂ using ⟨hy₁, hy₂⟩

private theorem cdf_map_ratioStat_propExp_local {γ ψ_star : ℝ} (hγ : 0 < γ) (hψ : 0 < ψ_star) :
    ⇑(cdf ((propExpPairMeasure γ ψ_star).map ratioStat)) = propExpRatioCDF ψ_star := by
  have := isProbabilityMeasure_expMeasure (mul_pos hγ hψ)
  have := isProbabilityMeasure_expMeasure hγ
  have := isProbabilityMeasure_betaPrimeMeasure zero_lt_one zero_lt_one
  have hcomp : ratioStat = (ψ_star⁻¹ * ·) ∘ (fun z : ℝ × ℝ ↦ z.1 / z.2) ∘
      Prod.map (ψ_star * ·) id := by
    ext y; simp only [ratioStat_apply, Function.comp_apply, Prod.map, id_eq]; field_simp [hψ.ne']
  have hscale : (propExpPairMeasure γ ψ_star).map (Prod.map (ψ_star * ·) id) =
      (gammaMeasure 1 γ).prod (gammaMeasure 1 γ) := by
    rw [propExpPairMeasure_def, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
      Measure.map_id, expMeasure_map_const_mul hψ, mul_div_cancel_right₀ γ hψ.ne']; rfl
  have hmap : (propExpPairMeasure γ ψ_star).map ratioStat =
      (betaPrimeMeasure 1 1).map (ψ_star⁻¹ * ·) := by
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), hscale,
      map_div_gammaMeasure zero_lt_one zero_lt_one hγ]
  ext z; rw [hmap, Measure.cdf_map _ (ψ_star⁻¹ * ·) (by fun_prop) z,
    show ((ψ_star⁻¹ * ·) ⁻¹' Iic z) = Iic (ψ_star * z) by
      ext x; simp only [mem_preimage, mem_Iic, inv_mul_eq_div, div_le_iff₀' hψ],
    ← cdf_eq_real, cdf_betaPrimeMeasure_eq zero_lt_one zero_lt_one (ψ_star * z),
    propExpRatioCDF_apply]
  by_cases hz : 0 < z
  · have hmem1 : ψ_star * z / (1 + ψ_star * z) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [mul_pos hψ hz])
    simp [hz, not_le.mpr (mul_pos hψ hz),
      regularizedIncompleteBeta_one_right zero_lt_one (by positivity) hmem1]
  · simp [hz, mul_nonpos_of_nonneg_of_nonpos hψ.le (not_lt.mp hz)]

/-- Under `weibullPairMeasure ς γ ψ_star`, the pairwise ratio `ratioStat` has nuisance-free
cumulative distribution function `weibullRatioCDF ς ψ_star`. -/
theorem cdf_map_ratioStat_weibull {ς γ ψ_star : ℝ} (hς : 0 < ς) (hγ : 0 < γ) (hψ : 0 < ψ_star) :
    ⇑(cdf ((weibullPairMeasure ς γ ψ_star).map ratioStat)) = weibullRatioCDF ς ψ_star := by
  have := isProbabilityMeasure_weibullPairMeasure hς hγ hψ
  have := isProbabilityMeasure_propExpPairMeasure hγ hψ
  have := isProbabilityMeasure_expMeasure (mul_pos hγ hψ)
  have := isProbabilityMeasure_expMeasure hγ
  have hm_pow : Measurable (fun y : ℝ ↦ y ^ ς) := measurable_id.pow_const ς
  have hm_inv : Measurable (fun w : ℝ ↦ w ^ ς⁻¹) := measurable_id.pow_const ς⁻¹
  have hm_rat : Measurable ratioStat := ratioStat_def ▸ measurable_fst.div measurable_snd
  have hprod : (weibullPairMeasure ς γ ψ_star).map (Prod.map (· ^ ς) (· ^ ς)) =
      propExpPairMeasure γ ψ_star := by
    rw [weibullPairMeasure_def, propExpPairMeasure_def, ← Measure.map_prod_map _ _ hm_pow hm_pow,
      map_rpow_weibullMeasure hς (mul_pos hγ hψ), map_rpow_weibullMeasure hς hγ]
  have hae_eq : ratioStat =ᵐ[weibullPairMeasure ς γ ψ_star]
      ((fun w : ℝ ↦ w ^ ς⁻¹) ∘ (ratioStat ∘ Prod.map (· ^ ς) (· ^ ς))) := by
    filter_upwards [ae_pos_weibullPairMeasure ς γ ψ_star hς hγ hψ] with y ⟨hy₁, hy₂⟩
    dsimp only [Function.comp_apply, Prod.map]; rw [ratioStat_apply, ratioStat_apply,
      ← Real.div_rpow hy₁.le hy₂.le, ← Real.rpow_mul (div_pos hy₁ hy₂).le,
      mul_inv_cancel₀ hς.ne', Real.rpow_one]
  have hmap : (weibullPairMeasure ς γ ψ_star).map ratioStat =
      ((propExpPairMeasure γ ψ_star).map ratioStat).map (fun w : ℝ ↦ w ^ ς⁻¹) := by
    rw [Measure.map_congr hae_eq, ← Measure.map_map hm_inv (hm_rat.comp (hm_pow.prodMap hm_pow)),
      ← Measure.map_map hm_rat (hm_pow.prodMap hm_pow), hprod]
  have _ : IsProbabilityMeasure ((propExpPairMeasure γ ψ_star).map ratioStat) :=
    (Measure.isProbabilityMeasure_map_iff hm_rat.aemeasurable).mpr inferInstance
  have hae_zpos : ∀ᵐ w ∂(propExpPairMeasure γ ψ_star).map ratioStat, 0 < w := by
    rw [ae_map_iff hm_rat.aemeasurable measurableSet_Ioi]
    change ∀ᵐ y ∂propExpPairMeasure γ ψ_star, y ∈ ratioStat ⁻¹' Ioi 0
    rw [propExpPairMeasure_def, Measure.ae_prod_mem_iff_ae_ae_mem (hm_rat measurableSet_Ioi)]
    filter_upwards [ae_pos_expMeasure (γ * ψ_star)] with y₁ hy₁
    filter_upwards [ae_pos_expMeasure γ] with y₂ hy₂ using by simpa using div_pos hy₁ hy₂
  ext z; rw [hmap, Measure.cdf_map _ _ hm_inv.aemeasurable, weibullRatioCDF_apply]
  change ((propExpPairMeasure γ ψ_star).map ratioStat).real {w | w ^ ς⁻¹ ≤ z} = _
  by_cases hz : 0 < z
  · rw [ite_eq_left hz, Measure.real,
      measure_congr (ae_rpow_le_Iic hae_zpos (inv_pos.mpr hς) hz), inv_inv, ← Measure.real,
      ← cdf_eq_real, cdf_map_ratioStat_propExp_local hγ hψ, propExpRatioCDF_apply,
      ite_eq_left (Real.rpow_pos_of_pos hz ς)]
  · rw [ite_eq_right hz]; exact measure_real_rpow_le_nonpos hae_zpos (not_lt.mp hz)

/-- Measurability of `weibullRatioPDF ς ψ`. -/
theorem measurable_weibullRatioPDF (ς ψ : ℝ) : Measurable (weibullRatioPDF ς ψ) :=
  weibullRatioPDF_def ς ψ ▸ Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const

/-- Strict positivity of `weibullRatioPDF ς ψ z` on `z > 0` for positive parameters. -/
theorem weibullRatioPDF_pos {ς ψ z : ℝ} (hς : 0 < ς) (hψ : 0 < ψ) (hz : 0 < z) :
    0 < weibullRatioPDF ς ψ z := by
  rw [weibullRatioPDF_apply, ite_eq_left hz]; have := Real.rpow_pos_of_pos hz (ς - 1); positivity

/-- Nonnegativity of `weibullRatioPDF ς ψ z` everywhere for positive parameters. -/
theorem weibullRatioPDF_nonneg {ς ψ : ℝ} (hς : 0 < ς) (hψ : 0 < ψ) (z : ℝ) :
    0 ≤ weibullRatioPDF ς ψ z := by
  by_cases hz : 0 < z
  · exact (weibullRatioPDF_pos hς hψ hz).le
  · simp [weibullRatioPDF_apply, hz]

private theorem hasDerivAt_weibullRatioCDF_pos {ς ψ z : ℝ} (hψ : 0 < ψ) (hz : 0 < z) :
    HasDerivAt (fun w ↦ ψ * w ^ ς / (1 + ψ * w ^ ς))
      (ψ * ς * z ^ (ς - 1) / (1 + ψ * z ^ ς) ^ 2) z := by
  have hw := (Real.hasDerivAt_rpow_const (p := ς) (Or.inl hz.ne')).const_mul ψ
  have hden : 1 + ψ * z ^ ς ≠ 0 := ne_of_gt (by positivity [Real.rpow_pos_of_pos hz ς])
  convert hw.div (hw.const_add 1) hden using 1; field_simp [hden]; ring

private theorem continuousOn_weibullRatioCDF_Ici {ς ψ : ℝ} (hς : 0 < ς) (hψ : 0 < ψ) :
    ContinuousOn (fun w : ℝ ↦ ψ * w ^ ς / (1 + ψ * w ^ ς)) (Ici 0) :=
  (continuousOn_const.mul ((continuous_id.rpow_const fun _ ↦ Or.inr hς.le).continuousOn)).div
    (continuousOn_const.add (continuousOn_const.mul
      ((continuous_id.rpow_const fun _ ↦ Or.inr hς.le).continuousOn)))
    fun w hw ↦ ne_of_gt (by have : 0 ≤ w ^ ς := Real.rpow_nonneg hw ς; positivity)

/-- Integrability and unit integral of `weibullRatioPDF ς ψ` on `(0, ∞)`. -/
theorem integrableOn_weibullRatioPDF_Ioi {ς ψ : ℝ} (hς : 0 < ς) (hψ : 0 < ψ) :
    IntegrableOn (weibullRatioPDF ς ψ) (Ioi 0) ∧ ∫ z in Ioi 0, weibullRatioPDF ς ψ z = 1 := by
  let g := fun w : ℝ ↦ ψ * w ^ ς / (1 + ψ * w ^ ς)
  let g' := fun w : ℝ ↦ ψ * ς * w ^ (ς - 1) / (1 + ψ * w ^ ς) ^ 2
  have hcont : ContinuousWithinAt g (Ici 0) 0 :=
    continuousOn_weibullRatioCDF_Ici hς hψ 0 self_mem_Ici
  have hderiv : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt g (g' z) z :=
    fun _ hz ↦ hasDerivAt_weibullRatioCDF_pos hψ hz
  have hnn : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ g' z := fun z hz ↦ by
    dsimp only [g']; have := Real.rpow_pos_of_pos hz (ς - 1); positivity
  have htend : Tendsto g atTop (𝓝 1) := by
    have hrew : g =ᶠ[atTop] fun w : ℝ ↦ 1 - (1 + ψ * w ^ ς)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
      have hden : 1 + ψ * w ^ ς ≠ 0 := ne_of_gt (by positivity [Real.rpow_pos_of_pos hw ς])
      dsimp only [g]; field_simp [hden]; ring
    rw [tendsto_congr' hrew]
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      (tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop hψ (tendsto_rpow_atTop hς))))
  have heq : EqOn g' (weibullRatioPDF ς ψ) (Ioi 0) :=
    fun z hz ↦ by simp [g', weibullRatioPDF_apply, hz.out]
  exact ⟨(integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn htend).congr_fun heq measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi heq.symm).trans (by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn htend]
      simp [g, Real.zero_rpow hς.ne'])⟩

private theorem setIntegral_Ioc_weibullRatioPDF {ς ψ b : ℝ} (hς : 0 < ς) (hψ : 0 < ψ)
    (hb : 0 < b) : ∫ z in Ioc 0 b, weibullRatioPDF ς ψ z = ψ * b ^ ς / (1 + ψ * b ^ ς) := by
  rw [show ∫ z in Ioc 0 b, weibullRatioPDF ς ψ z =
      ∫ z in (0 : ℝ)..b, (ψ * ς * z ^ (ς - 1) / (1 + ψ * z ^ ς) ^ 2) by
    rw [intervalIntegral.integral_of_le hb.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ by simp [weibullRatioPDF_apply, hz.1]]
  simpa [Real.zero_rpow hς.ne'] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le
    ((continuousOn_weibullRatioCDF_Ici hς hψ).mono Icc_subset_Ici_self)
    (fun _ hz ↦ hasDerivAt_weibullRatioCDF_pos hψ hz.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg
        ((continuousOn_weibullRatioCDF_Ici hς hψ).mono Icc_subset_Ici_self)
        (fun _ hz ↦ hasDerivAt_weibullRatioCDF_pos hψ hz.1)
        (fun z hz ↦ by have := Real.rpow_pos_of_pos hz.1 (ς - 1); positivity)))

/-- Under `weibullPairMeasure ς γ ψ_star`, `ratioStat` has Lebesgue density
`weibullRatioPDF ς ψ_star`. -/
theorem map_ratioStat_weibull_eq_withDensity {ς γ ψ_star : ℝ} (hς : 0 < ς) (hγ : 0 < γ)
    (hψ : 0 < ψ_star) :
    (weibullPairMeasure ς γ ψ_star).map ratioStat =
      volume.withDensity (fun z ↦ ENNReal.ofReal (weibullRatioPDF ς ψ_star z)) := by
  let ν := volume.withDensity (fun z ↦ ENNReal.ofReal (weibullRatioPDF ς ψ_star z))
  have hnn := weibullRatioPDF_nonneg hς hψ
  obtain ⟨hint_Ioi, hval_Ioi⟩ := integrableOn_weibullRatioPDF_Ioi hς hψ
  have hcompl0 : ∀ z, z ∉ Ioi (0 : ℝ) → weibullRatioPDF ς ψ_star z = 0 :=
    fun z hz ↦ by simp [weibullRatioPDF_apply, show ¬ 0 < z from hz]
  have hint : Integrable (weibullRatioPDF ς ψ_star) :=
    hint_Ioi.integrable_of_ae_notMem_eq_zero (Eventually.of_forall hcompl0)
  have _ : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl0, hval_Ioi, ENNReal.ofReal_one]⟩
  have _ := isProbabilityMeasure_weibullPairMeasure hς hγ hψ
  have hm_rat : Measurable ratioStat := ratioStat_def ▸ measurable_fst.div measurable_snd
  have _ : IsProbabilityMeasure ((weibullPairMeasure ς γ ψ_star).map ratioStat) :=
    (Measure.isProbabilityMeasure_map_iff hm_rat.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf; ext b
  rw [cdf_map_ratioStat_weibull hς hγ hψ, cdf_eq_real, Measure.real,
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (Eventually.of_forall hnn),
    weibullRatioCDF_apply]
  by_cases hb : 0 < b
  · rw [ite_eq_left hb, ← Iic_union_Ioc_eq_Iic hb.le,
      setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ≤ 0) (h2 : 0 < _ ∧ _) ↦
        not_lt_of_ge h1 h2.1) measurableSet_Ioc
        (integrableOn_zero.congr_fun (fun z hz ↦ (hcompl0 z (not_lt_of_ge hz)).symm)
          measurableSet_Iic) (hint_Ioi.mono_set Ioc_subset_Ioi_self),
      setIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Iic
        (fun z hz ↦ hcompl0 z (not_lt_of_ge hz)),
      integral_zero, zero_add, setIntegral_Ioc_weibullRatioPDF hς hψ hb,
      ENNReal.toReal_ofReal (by positivity [Real.rpow_pos_of_pos hb ς])]
  · rw [ite_eq_right hb, setIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Iic
        (fun z hz ↦ hcompl0 z (not_lt_of_ge (hz.trans (not_lt.mp hb)))),
      integral_zero, ENNReal.ofReal_zero, ENNReal.toReal_zero]

/-- Cumulative distribution function `ψ* u ^ ς / (ψ₀ ^ ς (1 - u) ^ ς + ψ* u ^ ς)` on `(0, 1)` of
`propExpReplicate ψ₀` under `weibullPairMeasure ς γ ψ_star`. -/
noncomputable def weibullInducedCDF (ς ψ_star ψ₀ u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 1
  else ψ_star * u ^ ς / (ψ₀ ^ ς * (1 - u) ^ ς + ψ_star * u ^ ς)

theorem weibullInducedCDF_def (ς ψ_star ψ₀ : ℝ) :
    weibullInducedCDF ς ψ_star ψ₀ = fun u ↦ if u ≤ 0 then 0 else if 1 ≤ u then 1
      else ψ_star * u ^ ς / (ψ₀ ^ ς * (1 - u) ^ ς + ψ_star * u ^ ς) := by rfl

@[simp]
theorem weibullInducedCDF_apply (ς ψ_star ψ₀ u : ℝ) :
    weibullInducedCDF ς ψ_star ψ₀ u = if u ≤ 0 then 0 else if 1 ≤ u then 1
      else ψ_star * u ^ ς / (ψ₀ ^ ς * (1 - u) ^ ς + ψ_star * u ^ ς) := by rfl

/-- Measurability of the induced replicate `propExpReplicate ψ₀`. -/
theorem measurable_propExpReplicate (ψ₀ : ℝ) : Measurable (propExpReplicate ψ₀) := by
  rw [show propExpReplicate ψ₀ = fun y : ℝ × ℝ ↦ y.1 * ψ₀ / (y.2 + y.1 * ψ₀) by ext y; simp]
  fun_prop

/-- Under `weibullPairMeasure ς γ ψ_star`, the replicate `propExpReplicate ψ₀` has cumulative
distribution function `weibullInducedCDF ς ψ_star ψ₀`, equal on `(0, 1)` to the ratio CDF at
`u / (ψ₀ * (1 - u))`. -/
theorem cdf_map_propExpReplicate_weibull {ς γ ψ_star ψ₀ : ℝ} (hς : 0 < ς) (hγ : 0 < γ)
    (hψ : 0 < ψ_star) (hψ₀ : 0 < ψ₀) :
    ⇑(cdf ((weibullPairMeasure ς γ ψ_star).map (propExpReplicate ψ₀))) =
      weibullInducedCDF ς ψ_star ψ₀ := by
  have := isProbabilityMeasure_weibullPairMeasure hς hγ hψ
  have hm := measurable_propExpReplicate ψ₀
  have hm_rat : Measurable ratioStat := ratioStat_def ▸ measurable_fst.div measurable_snd
  ext u; rw [Measure.cdf_map _ _ hm.aemeasurable, weibullInducedCDF_apply]
  change (weibullPairMeasure ς γ ψ_star).real {y | propExpReplicate ψ₀ y ≤ u} = _
  by_cases hu0 : u ≤ 0
  · have hsub : {y | propExpReplicate ψ₀ y ≤ u} ⊆ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))ᶜ :=
      fun y (hy : propExpReplicate ψ₀ y ≤ u) ⟨(hy₁ : 0 < y.1), (hy₂ : 0 < y.2)⟩ ↦ by
        rw [propExpReplicate_apply] at hy
        exact not_lt_of_ge (hy.trans hu0) (div_pos (mul_pos hy₁ hψ₀) (by positivity))
    rw [ite_eq_left hu0, Measure.real,
      measure_mono_null hsub (ae_iff.mp (ae_pos_weibullPairMeasure ς γ ψ_star hς hγ hψ)),
      ENNReal.toReal_zero]
  · rw [ite_eq_right hu0]; push Not at hu0
    by_cases hu1 : 1 ≤ u
    · have hae_univ : ({y | propExpReplicate ψ₀ y ≤ u} : Set (ℝ × ℝ)) =ᵐ[
          weibullPairMeasure ς γ ψ_star] univ := by
        filter_upwards [ae_pos_weibullPairMeasure ς γ ψ_star hς hγ hψ] with y
          ⟨(hy₁ : 0 < y.1), (hy₂ : 0 < y.2)⟩
        simp only [mem_univ, iff_true, propExpReplicate_apply]
        exact ((div_lt_one (by positivity)).mpr (by linarith)).le.trans hu1
      rw [ite_eq_left hu1, Measure.real, measure_congr hae_univ, ← Measure.real, probReal_univ]
    · rw [ite_eq_right hu1]; push Not at hu1
      let q := u / (ψ₀ * (1 - u)); have hq : 0 < q := div_pos hu0 (mul_pos hψ₀ (by linarith))
      have hae_set : ({y | propExpReplicate ψ₀ y ≤ u} : Set (ℝ × ℝ)) =ᵐ[
          weibullPairMeasure ς γ ψ_star] ratioStat ⁻¹' Iic q := by
        filter_upwards [ae_pos_weibullPairMeasure ς γ ψ_star hς hγ hψ] with y
          ⟨(hy₁ : 0 < y.1), (hy₂ : 0 < y.2)⟩
        simp only [mem_preimage, mem_Iic, propExpReplicate_apply, ratioStat_apply, q]
        rw [div_le_iff₀ (by positivity), div_le_iff₀ hy₂, div_mul_eq_mul_div,
          le_div_iff₀ (mul_pos hψ₀ (by linarith))]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
      rw [Measure.real, measure_congr hae_set, ← Measure.real,
        ← Measure.cdf_map _ _ hm_rat.aemeasurable, cdf_map_ratioStat_weibull hς hγ hψ,
        weibullRatioCDF_apply, ite_eq_left hq]
      dsimp only [q]
      rw [Real.div_rpow hu0.le (mul_pos hψ₀ (by linarith)).le,
        Real.mul_rpow hψ₀.le (by linarith : 0 ≤ 1 - u)]
      have hd : ψ₀ ^ ς * (1 - u) ^ ς ≠ 0 :=
        ne_of_gt (mul_pos (Real.rpow_pos_of_pos hψ₀ ς) (Real.rpow_pos_of_pos (by linarith) ς))
      field_simp [hd]

/-- Joint Lebesgue density of `weibullPairMeasure ς γ ψ`. -/
noncomputable def weibullPairDensity (ς γ ψ : ℝ) (y : ℝ × ℝ) : ℝ :=
  weibullPDFReal ς (weibullRateScale ς (γ * ψ)) y.1 *
    weibullPDFReal ς (weibullRateScale ς γ) y.2

theorem weibullPairDensity_def (ς γ ψ : ℝ) :
    weibullPairDensity ς γ ψ = fun y ↦
      weibullPDFReal ς (weibullRateScale ς (γ * ψ)) y.1 *
        weibullPDFReal ς (weibullRateScale ς γ) y.2 := by rfl

@[simp]
theorem weibullPairDensity_apply (ς γ ψ : ℝ) (y : ℝ × ℝ) :
    weibullPairDensity ς γ ψ y =
      weibullPDFReal ς (weibullRateScale ς (γ * ψ)) y.1 *
        weibullPDFReal ς (weibullRateScale ς γ) y.2 := by rfl

/-- The bivariate measure `pairLaw (weibullPairDensity ς γ ψ)` equals
`weibullPairMeasure ς γ ψ`. -/
theorem pairLaw_weibullPairDensity (ς γ ψ : ℝ) :
    pairLaw (weibullPairDensity ς γ ψ) = weibullPairMeasure ς γ ψ := by
  rw [weibullPairMeasure_def, TauCeti.Probability.weibullMeasure_def,
    TauCeti.Probability.weibullMeasure_def,
    prod_withDensity (measurable_weibullPDF _ _) (measurable_weibullPDF _ _),
    ← Measure.volume_eq_prod, pairLaw_def]
  refine withDensity_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
  rw [weibullPairDensity_apply, ENNReal.ofReal_mul (weibullPDFReal_nonneg _ _ _),
    weibullPDF_eq_ofReal, weibullPDF_eq_ofReal]

/-- Under `weibullPairMeasure ς γ ψ_star`, `propExpReplicate ψ₀` is uniformly distributed on
`(0, 1)` if and only if `ς = 1` and `ψ₀ = ψ_star`. -/
theorem map_propExpReplicate_weibull_eq_uniform_iff {ς γ ψ_star ψ₀ : ℝ} (hς : 0 < ς) (hγ : 0 < γ)
    (hψ : 0 < ψ_star) (hψ₀ : 0 < ψ₀) :
    (weibullPairMeasure ς γ ψ_star).map (propExpReplicate ψ₀) = uniformMeasure 0 1 ↔
      ς = 1 ∧ ψ₀ = ψ_star := by
  constructor
  · intro heq
    have hcdf : weibullInducedCDF ς ψ_star ψ₀ = ⇑(cdf (uniformMeasure 0 1)) := by
      rw [← cdf_map_propExpReplicate_weibull hς hγ hψ hψ₀, heq]
    have h12 := congr_fun hcdf (1 / 2)
    rw [weibullInducedCDF_apply, cdf_uniformMeasure zero_lt_one] at h12
    simp only [show ¬ ((1 : ℝ) / 2 ≤ 0) by norm_num, show ¬ (1 ≤ (1 : ℝ) / 2) by norm_num,
      ↓reduceIte, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero, div_one] at h12
    have hp2 : (0 : ℝ) < (1 / 2) ^ ς := Real.rpow_pos_of_pos (by norm_num) ς
    have hψ_pow : ψ₀ ^ ς = ψ_star := by
      rw [div_eq_iff (ne_of_gt (by positivity [Real.rpow_pos_of_pos hψ₀ ς]))] at h12; nlinarith
    have h13 := congr_fun hcdf (1 / 3)
    rw [weibullInducedCDF_apply, cdf_uniformMeasure zero_lt_one] at h13
    simp only [show ¬ ((1 : ℝ) / 3 ≤ 0) by norm_num, show ¬ (1 ≤ (1 : ℝ) / 3) by norm_num,
      ↓reduceIte, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, hψ_pow, sub_zero, div_one] at h13
    have hp3 : (0 : ℝ) < (1 / 3) ^ ς := Real.rpow_pos_of_pos (by norm_num) ς
    rw [show (2 / 3 : ℝ) ^ ς = 2 ^ ς * (1 / 3) ^ ς by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num] at h13
    have h2pow : (2 : ℝ) ^ ς = 2 := by
      have hd : ψ_star * (2 ^ ς * (1 / 3 : ℝ) ^ ς) + ψ_star * (1 / 3 : ℝ) ^ ς ≠ 0 :=
        ne_of_gt (by positivity [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ς])
      rw [div_eq_iff hd] at h13; have : ψ_star * (1 / 3) ^ ς > 0 := mul_pos hψ hp3; nlinarith
    have hς1 : ς = 1 := (Real.rpow_right_inj (x := 2) (by norm_num) (by norm_num)).mp
      (h2pow.trans (Real.rpow_one 2).symm)
    exact ⟨hς1, by simpa [hς1] using hψ_pow⟩
  · rintro ⟨rfl, rfl⟩
    have := isProbabilityMeasure_weibullPairMeasure zero_lt_one hγ hψ₀
    have _ : IsProbabilityMeasure ((weibullPairMeasure 1 γ ψ₀).map (propExpReplicate ψ₀)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_propExpReplicate ψ₀).aemeasurable).mpr
        inferInstance
    apply Measure.eq_of_cdf; ext u
    rw [cdf_map_propExpReplicate_weibull zero_lt_one hγ hψ₀ hψ₀, weibullInducedCDF_apply,
      cdf_uniformMeasure zero_lt_one]
    split_ifs <;> try rfl
    simp only [Real.rpow_one, sub_zero, div_one]; field_simp [hψ₀.ne']; ring

/-- A Weibull pair density belongs to the ratio equivalence class `equivClass3` of the
proportional exponential model if and only if `ς = 1` and `ψ₀ = ψ_star`. -/
theorem weibullPairDensity_mem_equivClass3_iff {ς γ ψ_star ψ₀ : ℝ} (hς : 0 < ς) (hγ : 0 < γ)
    (hψ : 0 < ψ_star) (hψ₀ : 0 < ψ₀) :
    weibullPairDensity ς γ ψ_star ∈
        equivClass3 (Ioi 0 ×ˢ Ioi 0) ratioStat propExpRatioCDF ψ₀ ↔
      ς = 1 ∧ ψ₀ = ψ_star := by
  have hsupp : IsSupportedJointDensity (Ioi 0 ×ˢ Ioi 0) (weibullPairDensity ς γ ψ_star) := by
    rw [isSupportedJointDensity_iff, isJointDensity_iff]
    refine ⟨⟨weibullPairDensity_def ς γ ψ_star ▸ ((measurable_weibullPDFReal _ _).comp
      measurable_fst).mul ((measurable_weibullPDFReal _ _).comp measurable_snd),
      fun y ↦ mul_nonneg (weibullPDFReal_nonneg _ _ _) (weibullPDFReal_nonneg _ _ _), ?_⟩,
      fun y hy ↦ ?_⟩
    · rw [weibullPairDensity_def, Measure.volume_eq_prod, integral_prod_mul,
        integral_weibullPDFReal hς (weibullRateScale_pos (mul_pos hγ hψ)),
        integral_weibullPDFReal hς (weibullRateScale_pos hγ), one_mul]
    · rw [weibullPairDensity_apply]
      rcases not_and_or.mp hy with hy₁ | hy₂
      · simp [weibullPDFReal_of_nonpos (not_lt.mp hy₁)]
      · simp [weibullPDFReal_of_nonpos (not_lt.mp hy₂)]
  rw [mem_equivClass3_iff, pairLaw_weibullPairDensity, cdf_map_ratioStat_weibull hς hγ hψ]
  refine ⟨fun ⟨_, hcdf⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨hsupp, by
    subst h1 h2; ext z; simp [weibullRatioCDF_apply, propExpRatioCDF_apply]⟩⟩
  have h1 := congr_fun hcdf 1
  simp only [weibullRatioCDF_apply, propExpRatioCDF_apply, zero_lt_one, ↓reduceIte,
    Real.one_rpow, mul_one] at h1
  have hψ_eq : ψ₀ = ψ_star := by rw [div_eq_div_iff (by positivity) (by positivity)] at h1; linarith
  subst hψ_eq
  have h2 := congr_fun hcdf 2
  simp only [weibullRatioCDF_apply, propExpRatioCDF_apply, zero_lt_two, ↓reduceIte] at h2
  have h2pow : (2 : ℝ) ^ ς = 2 := by
    have : (0 : ℝ) < (2 : ℝ) ^ ς := Real.rpow_pos_of_pos zero_lt_two ς
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2; nlinarith
  exact ⟨(Real.rpow_right_inj (x := 2) (by norm_num) (by norm_num)).mp
    (h2pow.trans (Real.rpow_one 2).symm), rfl⟩

private theorem norm_log_inv_mul_weibullRatioPDF_le {ς ψ_star a b z : ℝ} (hς : 0 < ς)
    (hψ : 0 < ψ_star) (ha : 0 < a) (hab : a ≤ b) (hz : 0 < z) :
    ‖Real.log (1 + (b * z)⁻¹) * weibullRatioPDF ς ψ_star z‖ ≤
      Real.log (1 + (a * z)⁻¹) * weibullRatioPDF ς ψ_star z := by
  have hb : 0 < b := lt_of_lt_of_le ha hab; have hpdf := weibullRatioPDF_nonneg hς hψ z
  have hnn : 0 ≤ Real.log (1 + (b * z)⁻¹) :=
    Real.log_nonneg (by linarith [inv_pos.mpr (mul_pos hb hz)])
  rw [Real.norm_of_nonneg (mul_nonneg hnn hpdf)]
  exact mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity)
    (by linarith [inv_anti₀ (mul_pos ha hz) (mul_le_mul_of_nonneg_right hab hz.le)])) hpdf

/-- Integrability on `(0, ∞)` of `z ↦ log (1 + (ψ₀ * z)⁻¹) * weibullRatioPDF ς ψ_star z`. -/
theorem integrableOn_log_inv_weibullRatioPDF {ς ψ_star ψ₀ : ℝ} (hς : 0 < ς)
    (hψ : 0 < ψ_star) (hψ₀ : 0 < ψ₀) :
    IntegrableOn (fun z ↦ Real.log (1 + (ψ₀ * z)⁻¹) * weibullRatioPDF ς ψ_star z) (Ioi 0) := by
  have hm_int : Measurable (fun z : ℝ ↦ Real.log (1 + (ψ₀ * z)⁻¹) * weibullRatioPDF ς ψ_star z) :=
    (Real.measurable_log.comp (measurable_const.add
      (measurable_id.const_mul ψ₀).inv)).mul (measurable_weibullRatioPDF ς ψ_star)
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one]
  refine IntegrableOn.union ?_ ?_
  · let C := ψ_star * ς * (2 / ς) * (1 + ψ₀⁻¹) ^ (ς / 2)
    have hmaj : IntegrableOn (fun z : ℝ ↦ C * z ^ (ς / 2 - 1)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul C
    refine hmaj.mono' hm_int.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z ⟨hz0, hz1⟩
    have hlog_nn : 0 ≤ Real.log (1 + (ψ₀ * z)⁻¹) :=
      Real.log_nonneg (by linarith [inv_pos.mpr (mul_pos hψ₀ hz0)])
    rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (weibullRatioPDF_nonneg hς hψ z)),
      weibullRatioPDF_apply, ite_eq_left hz0]
    have h1 : 1 + (ψ₀ * z)⁻¹ ≤ (1 + ψ₀⁻¹) * z⁻¹ := by
      have : 1 ≤ z⁻¹ := (one_le_inv₀ hz0).mpr hz1.le; rw [mul_inv]; nlinarith [inv_pos.mpr hψ₀]
    have hw_pos : 0 < ((1 + ψ₀⁻¹) * z⁻¹) ^ (ς / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hlog_le : Real.log (1 + (ψ₀ * z)⁻¹) ≤ (2 / ς) * (1 + ψ₀⁻¹) ^ (ς / 2) * z ^ (-ς / 2) := by
      have hle2 : Real.log (((1 + ψ₀⁻¹) * z⁻¹) ^ (ς / 2)) ≤ ((1 + ψ₀⁻¹) * z⁻¹) ^ (ς / 2) :=
        (Real.log_le_sub_one_of_pos hw_pos).trans (by linarith)
      rw [Real.log_rpow (by positivity), Real.mul_rpow (by positivity) (inv_nonneg.mpr hz0.le),
        Real.inv_rpow hz0.le, ← Real.rpow_neg hz0.le] at hle2
      have hle3 : Real.log ((1 + ψ₀⁻¹) * z⁻¹) ≤
          (2 / ς) * ((1 + ψ₀⁻¹) ^ (ς / 2) * z ^ (-(ς / 2))) := by
        rw [← div_le_iff₀' (show 0 < 2 / ς by positivity)]; convert hle2 using 1; field_simp
      exact (Real.log_le_log (by positivity) h1).trans (by ring_nf at hle3 ⊢; exact hle3)
    have hpdf_raw_nn : 0 ≤ ψ_star * ς * z ^ (ς - 1) / (1 + ψ_star * z ^ ς) ^ 2 := by
      have := Real.rpow_pos_of_pos hz0 (ς - 1); positivity
    have hpdf_le : ψ_star * ς * z ^ (ς - 1) / (1 + ψ_star * z ^ ς) ^ 2 ≤
        ψ_star * ς * z ^ (ς - 1) :=
      div_le_self (by positivity [Real.rpow_pos_of_pos hz0 (ς - 1)])
        (by have h0 : 0 ≤ ψ_star * z ^ ς := mul_nonneg hψ.le (Real.rpow_nonneg hz0.le ς); nlinarith)
    have hpow_pos : 0 < z ^ (-ς / 2) := Real.rpow_pos_of_pos hz0 (-ς / 2)
    calc Real.log (1 + (ψ₀ * z)⁻¹) * (ψ_star * ς * z ^ (ς - 1) / (1 + ψ_star * z ^ ς) ^ 2)
        ≤ ((2 / ς) * (1 + ψ₀⁻¹) ^ (ς / 2) * z ^ (-ς / 2)) * (ψ_star * ς * z ^ (ς - 1)) :=
          mul_le_mul hlog_le hpdf_le hpdf_raw_nn (by positivity)
      _ = C * (z ^ (-ς / 2) * z ^ (ς - 1)) := by dsimp only [C]; ring
      _ = C * z ^ (ς / 2 - 1) := by rw [← Real.rpow_add hz0]; congr 2; ring
  · refine ((integrableOn_weibullRatioPDF_Ioi hς hψ).1.mono_set
      (Ici_subset_Ioi.mpr zero_lt_one)).const_mul (Real.log (1 + ψ₀⁻¹)) |>.mono'
        hm_int.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with z (hz : 1 ≤ z)
    have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz
    have hpdf_nn := weibullRatioPDF_nonneg hς hψ z
    have hlog_nn : 0 ≤ Real.log (1 + (ψ₀ * z)⁻¹) :=
      Real.log_nonneg (by linarith [inv_pos.mpr (mul_pos hψ₀ hz0)])
    rw [Real.norm_of_nonneg (mul_nonneg hlog_nn hpdf_nn)]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity) (by
      linarith [inv_anti₀ (mul_pos hψ₀ zero_lt_one) (mul_le_mul_of_nonneg_left hz hψ₀.le),
        show (ψ₀ * 1)⁻¹ = ψ₀⁻¹ by rw [mul_one]])) hpdf_nn

/-- Expectation of `negLogScore (propExpReplicate ψ₀ y)` under `weibullPairMeasure ς γ ψ_star`
expressed via both the ratio density on `(0, ∞)` and the integration-by-parts CDF integral on
`(0, 1)`. -/
theorem integral_negLogScore_weibull_eq {ς γ ψ_star ψ₀ : ℝ} (hς : 0 < ς) (hγ : 0 < γ)
    (hψ : 0 < ψ_star) (hψ₀ : 0 < ψ₀) :
    ∫ y, negLogScore (propExpReplicate ψ₀ y) ∂weibullPairMeasure ς γ ψ_star =
      ∫ u in Ioo 0 1, weibullInducedCDF ς ψ_star ψ₀ u / u ∧
    ∫ y, negLogScore (propExpReplicate ψ₀ y) ∂weibullPairMeasure ς γ ψ_star =
      ∫ z in Ioi 0, Real.log (1 + (ψ₀ * z)⁻¹) * weibullRatioPDF ς ψ_star z := by
  have := isProbabilityMeasure_weibullPairMeasure hς hγ hψ
  have hm := measurable_propExpReplicate ψ₀
  have hm_rat : Measurable ratioStat := ratioStat_def ▸ measurable_fst.div measurable_snd
  let μU := (weibullPairMeasure ς γ ψ_star).map (propExpReplicate ψ₀)
  have _ : IsProbabilityMeasure μU :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hm_pdf := measurable_weibullRatioPDF ς ψ_star
  let gLog : ℝ → ℝ := fun z ↦ if 0 < z then Real.log (1 + (ψ₀ * z)⁻¹) else 0
  have hg_meas : Measurable gLog := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (Real.measurable_log.comp (measurable_const.add (measurable_id.const_mul ψ₀).inv))
    measurable_const
  have hae_comp : (fun y ↦ negLogScore (propExpReplicate ψ₀ y)) =ᵐ[weibullPairMeasure ς γ ψ_star]
      fun y ↦ gLog (ratioStat y) := by
    filter_upwards [ae_pos_weibullPairMeasure ς γ ψ_star hς hγ hψ] with y ⟨hy₁, hy₂⟩
    simp only [gLog, negLogScore_apply, propExpReplicate_apply, ratioStat_apply,
      ite_eq_left (div_pos hy₁ hy₂)]
    rw [show y.1 * ψ₀ / (y.2 + y.1 * ψ₀) = (1 + (ψ₀ * (y.1 / y.2))⁻¹)⁻¹ by
      field_simp [hy₁.ne', hy₂.ne', hψ₀.ne']; ring, Real.log_inv, neg_neg]
  have hcompl0 : ∀ z, z ∉ Ioi (0 : ℝ) → weibullRatioPDF ς ψ_star z = 0 :=
    fun z hz ↦ by simp [weibullRatioPDF_apply, show ¬ 0 < z from hz]
  have hint_wd : Integrable gLog
      (volume.withDensity (fun z ↦ ENNReal.ofReal (weibullRatioPDF ς ψ_star z))) := by
    rw [integrable_withDensity_iff hm_pdf.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine ((integrableOn_log_inv_weibullRatioPDF hς hψ hψ₀).integrable_of_ae_notMem_eq_zero
      (Eventually.of_forall fun z hz ↦ by rw [hcompl0 z hz, mul_zero])).congr
      (Eventually.of_forall fun z ↦ ?_)
    simp only [gLog, ENNReal.toReal_ofReal (weibullRatioPDF_nonneg hς hψ z)]
    by_cases hz : 0 < z
    · simp [hz, mul_comm]
    · rw [hcompl0 z hz, mul_zero]; simp [hz]
  have hint_pair : Integrable (fun y ↦ negLogScore (propExpReplicate ψ₀ y))
      (weibullPairMeasure ς γ ψ_star) :=
    Integrable.congr ((integrable_map_measure hg_meas.aestronglyMeasurable
      hm_rat.aemeasurable).mp (map_ratioStat_weibull_eq_withDensity hς hγ hψ ▸ hint_wd))
      hae_comp.symm
  have hpdf_eq : ∫ y, negLogScore (propExpReplicate ψ₀ y) ∂weibullPairMeasure ς γ ψ_star =
      ∫ z in Ioi 0, Real.log (1 + (ψ₀ * z)⁻¹) * weibullRatioPDF ς ψ_star z := by
    rw [integral_congr_ae hae_comp, ← integral_map hm_rat.aemeasurable hg_meas.aestronglyMeasurable,
      map_ratioStat_weibull_eq_withDensity hς hγ hψ,
      integral_withDensity_eq_integral_toReal_smul hm_pdf.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) gLog,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) (fun z hz ↦ by
        rw [ENNReal.toReal_ofReal (weibullRatioPDF_nonneg hς hψ z), hcompl0 z hz, zero_smul])]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [ENNReal.toReal_ofReal (weibullRatioPDF_nonneg hς hψ z), smul_eq_mul]
    simp only [gLog, ite_eq_left hz.out, mul_comm]
  have hsupp_U : μU (Ioc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply hm measurableSet_Ioc.compl]
    refine measure_mono_null (fun y (hy : y ∈ propExpReplicate ψ₀ ⁻¹' (Ioc 0 1)ᶜ) ↦ ?_)
      (ae_iff.mp (ae_pos_weibullPairMeasure ς γ ψ_star hς hγ hψ))
    rintro ⟨(hy₁ : 0 < y.1), (hy₂ : 0 < y.2)⟩; apply hy; rw [propExpReplicate_apply]
    exact ⟨by positivity, ((div_lt_one (by positivity)).mpr (by linarith)).le⟩
  have hm_negLog : Measurable negLogScore := negLogScore_def ▸ Real.measurable_log.neg
  have hibp : ∫ y, negLogScore (propExpReplicate ψ₀ y) ∂weibullPairMeasure ς γ ψ_star =
      ∫ u in Ioo 0 1, weibullInducedCDF ς ψ_star ψ₀ u / u := by
    rw [← integral_map hm.aemeasurable hm_negLog.aestronglyMeasurable,
      integral_negLogScore_eq_setIntegral_cdf_div hsupp_U
        ((integrable_map_measure hm_negLog.aestronglyMeasurable hm.aemeasurable).mpr hint_pair),
      cdf_map_propExpReplicate_weibull hς hγ hψ hψ₀]
  exact ⟨hibp, hpdf_eq⟩

/-- The expected score `ψ₀ ↦ ∫ y, negLogScore (propExpReplicate ψ₀ y)` under
`weibullPairMeasure ς γ ψ_star` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_integral_negLogScore_weibull {ς γ ψ_star : ℝ} (hς : 0 < ς) (hγ : 0 < γ)
    (hψ : 0 < ψ_star) :
    StrictAntiOn (fun ψ₀ ↦
      ∫ y, negLogScore (propExpReplicate ψ₀ y) ∂weibullPairMeasure ς γ ψ_star) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab; dsimp only
  rw [(integral_negLogScore_weibull_eq hς hγ hψ ha).2,
    (integral_negLogScore_weibull_eq hς hγ hψ hb).2, ← sub_pos,
    ← integral_sub (integrableOn_log_inv_weibullRatioPDF hς hψ ha)
      (integrableOn_log_inv_weibullRatioPDF hς hψ hb)]
  let d : ℝ → ℝ := fun z ↦
    Real.log (1 + (a * z)⁻¹) * weibullRatioPDF ς ψ_star z -
      Real.log (1 + (b * z)⁻¹) * weibullRatioPDF ς ψ_star z
  have hpos : ∀ z ∈ Ioi (0 : ℝ), 0 < d z := fun z (hz : 0 < z) ↦ by
    dsimp only [d]; rw [← sub_mul]
    exact mul_pos (sub_pos.mpr (Real.log_lt_log (by positivity)
      (by linarith [inv_strictAnti₀ (mul_pos ha hz) (mul_lt_mul_of_pos_right hab hz)])))
      (weibullRatioPDF_pos hς hψ hz)
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := d)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using (hpos z hz).le)
    ((integrableOn_log_inv_weibullRatioPDF hς hψ ha).sub
      (integrableOn_log_inv_weibullRatioPDF hς hψ hb))).mpr ?_
  rw [inter_eq_self_of_subset_right fun z hz ↦ (hpos z hz).ne', Real.volume_Ioi]
  exact ENNReal.coe_lt_top

/-- For any `0 < ς`, `0 < γ`, and `0 < ψ_star`, there exists a unique `ψ₀ > 0` at which
`∫ y, negLogScore (propExpReplicate ψ₀ y) ∂weibullPairMeasure ς γ ψ_star = 1`. -/
theorem existsUnique_integral_negLogScore_weibull_eq_one {ς γ ψ_star : ℝ} (hς : 0 < ς)
    (hγ : 0 < γ) (hψ : 0 < ψ_star) :
    ∃! ψ₀, 0 < ψ₀ ∧
      ∫ y, negLogScore (propExpReplicate ψ₀ y) ∂weibullPairMeasure ς γ ψ_star = 1 := by
  let M : ℝ → ℝ := fun ψ₀ ↦
    ∫ y, negLogScore (propExpReplicate ψ₀ y) ∂weibullPairMeasure ς γ ψ_star
  have hanti := strictAntiOn_integral_negLogScore_weibull hς hγ hψ
  have hm_pdf := measurable_weibullRatioPDF ς ψ_star
  have hcont : ContinuousOn M (Ioi 0) := by
    intro x (hx : 0 < x); let c := x / 2; have hc : 0 < c := by positivity
    have hcont_c : ContinuousOn (fun ψ₀ ↦
        ∫ z in Ioi 0, Real.log (1 + (ψ₀ * z)⁻¹) * weibullRatioPDF ς ψ_star z) (Ici c) := by
      refine MeasureTheory.continuousOn_of_dominated (fun ψ₀ _ ↦ ((Real.measurable_log.comp
        (measurable_const.add (measurable_id.const_mul ψ₀).inv)).mul hm_pdf).aestronglyMeasurable)
        (fun ψ₀ (hψ₀ : c ≤ ψ₀) ↦ ?_) (integrableOn_log_inv_weibullRatioPDF hς hψ hc) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
        exact norm_log_inv_mul_weibullRatioPDF_le hς hψ hc hψ₀ hz
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
        refine ContinuousOn.mul (ContinuousOn.log (continuousOn_const.add
          (ContinuousOn.inv₀ (continuousOn_id.mul continuousOn_const) fun ψ₀ (hψ₀ : c ≤ ψ₀) ↦
            (mul_pos (lt_of_lt_of_le hc hψ₀) hz).ne')) fun ψ₀ (hψ₀ : c ≤ ψ₀) ↦
          ne_of_gt (by have := lt_of_lt_of_le hc hψ₀; positivity)) continuousOn_const
    exact ((hcont_c.continuousAt (Ici_mem_nhds (by dsimp only [c]; linarith))).congr
      (by filter_upwards [Ioi_mem_nhds hx] with ψ₀ hψ₀
          exact (integral_negLogScore_weibull_eq hς hγ hψ hψ₀).2.symm)).continuousWithinAt
  let z₀ := ψ_star ^ (-ς⁻¹); have hz₀ : 0 < z₀ := Real.rpow_pos_of_pos hψ _
  let a₀ := (z₀ * Real.exp 3)⁻¹; have ha₀ : 0 < a₀ := by positivity
  have hMa₀ : 1 ≤ M a₀ := by
    change 1 ≤ ∫ y, negLogScore (propExpReplicate a₀ y) ∂weibullPairMeasure ς γ ψ_star
    rw [(integral_negLogScore_weibull_eq hς hγ hψ ha₀).2]
    have hhalf : ∫ z in Ioc 0 z₀, weibullRatioPDF ς ψ_star z = 1 / 2 := by
      rw [setIntegral_Ioc_weibullRatioPDF hς hψ hz₀, show ψ_star * z₀ ^ ς = 1 by
        simp only [z₀, ← Real.rpow_mul hψ.le, neg_mul, inv_mul_cancel₀ hς.ne',
          Real.rpow_neg_one, mul_inv_cancel₀ hψ.ne']]; norm_num
    have hsub_le : ∫ z in Ioc 0 z₀, Real.log (1 + Real.exp 3) * weibullRatioPDF ς ψ_star z ≤
        ∫ z in Ioi 0, Real.log (1 + (a₀ * z)⁻¹) * weibullRatioPDF ς ψ_star z := by
      refine (setIntegral_mono_on (((integrableOn_weibullRatioPDF_Ioi hς hψ).1.mono_set
        Ioc_subset_Ioi_self).const_mul _)
        ((integrableOn_log_inv_weibullRatioPDF hς hψ ha₀).mono_set Ioc_subset_Ioi_self)
        measurableSet_Ioc fun z ⟨hz1, hz2⟩ ↦ mul_le_mul_of_nonneg_right (Real.log_le_log
          (by positivity) (by
            have hinv : (a₀ * z₀)⁻¹ ≤ (a₀ * z)⁻¹ :=
              inv_anti₀ (mul_pos ha₀ hz1) (mul_le_mul_of_nonneg_left hz2 ha₀.le)
            have ha₀z₀ : (a₀ * z₀)⁻¹ = Real.exp 3 := by simp [a₀, hz₀.ne']
            linarith)) (weibullRatioPDF_nonneg hς hψ z)).trans
        (setIntegral_mono_set (integrableOn_log_inv_weibullRatioPDF hς hψ ha₀)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
              exact mul_nonneg (Real.log_nonneg (by linarith [inv_pos.mpr (mul_pos ha₀ hz)]))
                (weibullRatioPDF_nonneg hς hψ z))
          Ioc_subset_Ioi_self.eventuallySubset)
    rw [integral_const_mul, hhalf] at hsub_le
    have hlog3 : 3 < Real.log (1 + Real.exp 3) := by
      nth_rw 1 [← Real.log_exp 3]; exact Real.log_lt_log (Real.exp_pos 3) (by linarith)
    linarith
  have htend0 : Tendsto M atTop (𝓝 0) := by
    rw [tendsto_congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with ψ₀ hψ₀
                           exact (integral_negLogScore_weibull_eq hς hγ hψ hψ₀).2)]
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun ψ₀ z ↦ Real.log (1 + (ψ₀ * z)⁻¹) * weibullRatioPDF ς ψ_star z)
      (f := fun _ ↦ (0 : ℝ)) (fun z ↦ Real.log (1 + (1 * z)⁻¹) * weibullRatioPDF ς ψ_star z)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with ψ₀ _
          exact ((Real.measurable_log.comp (measurable_const.add
            (measurable_id.const_mul ψ₀).inv)).mul hm_pdf).aestronglyMeasurable)
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with ψ₀ (hψ₀ : 1 ≤ ψ₀)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
          exact norm_log_inv_mul_weibullRatioPDF_le hς hψ zero_lt_one hψ₀ hz)
      (integrableOn_log_inv_weibullRatioPDF hς hψ zero_lt_one)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
          have ht : Tendsto (fun ψ₀ : ℝ ↦ 1 + (ψ₀ * z)⁻¹) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
              (by simpa [mul_comm] using Tendsto.const_mul_atTop hz tendsto_id))
          have hmul : Tendsto (fun ψ₀ : ℝ ↦ Real.log (1 + (ψ₀ * z)⁻¹) *
              weibullRatioPDF ς ψ_star z) atTop (𝓝 (Real.log (1 + 0) * _)) :=
            ((Real.continuousAt_log (by norm_num)).tendsto.comp ht).mul_const _
          simpa only [add_zero, Real.log_one, zero_mul] using hmul)
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp ((tendsto_order.mp htend0).2 1 zero_lt_one)
  let b₀ := max (a₀ + 1) b₁; have hab₀ : a₀ ≤ b₀ := le_trans (by linarith) (le_max_left _ _)
  obtain ⟨ψ₀, hmem, hroot⟩ := intermediate_value_Icc' hab₀
    (hcont.mono ((Icc_subset_Ioi_iff hab₀).mpr ha₀)) ⟨(hb₁ b₀ (le_max_right _ _)).le, hMa₀⟩
  exact ⟨ψ₀, ⟨lt_of_lt_of_le ha₀ hmem.1, hroot⟩, fun ψ' ⟨hψ', hM'⟩ ↦
    hanti.injOn hψ' (lt_of_lt_of_le ha₀ hmem.1) (hM'.trans hroot.symm)⟩

end Papers.arxiv_2603_27718
