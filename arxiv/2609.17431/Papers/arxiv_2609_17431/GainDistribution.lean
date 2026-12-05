module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Ziheng Wang, Stijn Mast,
   Harald Haas, Iman Tavakkolnia, "Analytical Channel Modeling and Stability Aware Optimization
   of Optical Inter Satellite Links", arXiv:2609.17431 (v1), https://arxiv.org/abs/2609.17431.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2609_17431.ChannelModel
public import Papers.arxiv_2609_17431.LossDistributions

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf

/-!
# Composite Channel Gain Distribution and End-to-End Law

Formalizes Section III-C of Safi, Wang, Mast, Haas, and Tavakkolnia (`arXiv:2609.17431v1`),
proving integrability, CDF antiderivatives, total normalization, the exact product pushforward
law for independent `Beta(φ_tx, 1)` and `Beta(φ_rx, 1)` losses, the scaled `G_ch = G_peak * Z`
density `channelGainPDF`, and the end-to-end `HasLaw` theorem directly from Rayleigh jitter.

## Main declarations

- `integral_productLossPDF_Ioc`, `integrable_productLossPDF`, `integral_productLossPDF`:
  exact integral antiderivatives and unit normalization of `productLossPDF`.
- `prod_betaMeasure_map_mul_eq_withDensity`:
  identification of the law of `Z = L̃_tx * L̃_rx` as
  `volume.withDensity (ofReal ∘ productLossPDF)`.
- `integral_channelGainPDF`, `integrable_channelGainPDF`, `map_const_mul_productLossPDF`:
  normalization and scaling transformation `g = G_peak * z` yielding Eqs. (17) and (19).
- `hasLaw_instChannelGain`, `hasLaw_endToEndChannelGain`:
  rigorous end-to-end channel gain distribution under independent Rayleigh pointing jitter.

## Source correspondence

Corresponds to Section III-C (`III-stat`, Eqs. (14)--(19), `main-pdf`, `special-pdf`)
of `OISL_Model_revised.tex`.

## Formalization Notes

None in Section III.
-/

namespace Papers.arxiv_2609_17431

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

public section

noncomputable section

private lemma integral_asymProductLossPDF_Ioc {φ_tx φ_rx t : ℝ} (htx : 0 < φ_tx)
    (hrx : 0 < φ_rx) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∫ z in Ioc 0 t, asymProductLossPDF φ_tx φ_rx z) =
      (φ_tx * t ^ φ_rx - φ_rx * t ^ φ_tx) / (φ_tx - φ_rx) := by
  let F : ℝ → ℝ := fun z ↦ (φ_tx * z ^ φ_rx - φ_rx * z ^ φ_tx) / (φ_tx - φ_rx)
  have hF_deriv : ∀ z ∈ Ioo 0 t, HasDerivAt F (asymProductLossPDF φ_tx φ_rx z) z := by
    intro z hz
    have hz_pos : 0 < z := hz.1
    have hz_le : z ≤ 1 := hz.2.le.trans ht1
    have hrx_d : HasDerivAt (fun u ↦ u ^ φ_rx) (φ_rx * z ^ (φ_rx - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl hz_pos.ne')
    have htx_d : HasDerivAt (fun u ↦ u ^ φ_tx) (φ_tx * z ^ (φ_tx - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl hz_pos.ne')
    have hd : HasDerivAt F
        ((φ_tx * (φ_rx * z ^ (φ_rx - 1)) -
          φ_rx * (φ_tx * z ^ (φ_tx - 1))) / (φ_tx - φ_rx)) z :=
      ((hrx_d.const_mul φ_tx).sub (htx_d.const_mul φ_rx)).div_const (φ_tx - φ_rx)
    refine hd.congr_deriv ?_
    rw [asymProductLossPDF_def]
    simp only [hz_pos, hz_le, and_self, ↓reduceIte]
    ring
  have h_lim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ z ^ φ_rx) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const hrx.le).continuousWithinAt (s := Ioi 0) (x := 0)
      simpa [Real.zero_rpow hrx.ne'] using hc.tendsto
    have h2 : Tendsto (fun z : ℝ ↦ z ^ φ_tx) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const htx.le).continuousWithinAt (s := Ioi 0) (x := 0)
      simpa [Real.zero_rpow htx.ne'] using hc.tendsto
    have h3 : Tendsto F (𝓝[>] 0) (𝓝 ((φ_tx * 0 - φ_rx * 0) / (φ_tx - φ_rx))) :=
      (((tendsto_const_nhds.mul h1).sub (tendsto_const_nhds.mul h2)).div_const _)
    simpa using h3
  have h_limt : Tendsto F (𝓝[<] t) (𝓝 (F t)) := by
    have hc : ContinuousAt (fun z : ℝ ↦ z ^ φ_rx) t :=
      Real.continuousAt_rpow_const t φ_rx (Or.inl ht0.ne')
    have hd : ContinuousAt (fun z : ℝ ↦ z ^ φ_tx) t :=
      Real.continuousAt_rpow_const t φ_tx (Or.inl ht0.ne')
    exact (((continuousAt_const.mul hc).sub (continuousAt_const.mul hd)).div_const
      _).tendsto.mono_left nhdsWithin_le_nhds
  have hint_raw : IntervalIntegrable
      (fun z ↦ (φ_tx * φ_rx / (φ_tx - φ_rx)) * (z ^ (φ_rx - 1) - z ^ (φ_tx - 1))) volume 0 t :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).sub
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  have hint_pos : IntervalIntegrable (asymProductLossPDF φ_tx φ_rx) volume 0 t := by
    refine hint_raw.congr fun z hz ↦ ?_
    rw [uIoc_of_le ht0.le] at hz
    rw [asymProductLossPDF_def]
    simp only [hz.1, hz.2.trans ht1, and_self, ↓reduceIte]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht0 hF_deriv hint_pos
    h_lim0 h_limt
  rw [← intervalIntegral.integral_of_le ht0.le]
  simpa [F] using hftc

private lemma integral_symProductLossPDF_Ioc {φ t : ℝ} (hφ : 0 < φ) (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    (∫ z in Ioc 0 t, symProductLossPDF φ z) = t ^ φ * (1 - φ * Real.log t) := by
  let F : ℝ → ℝ := fun z ↦ z ^ φ * (1 - φ * Real.log z)
  have hF_deriv : ∀ z ∈ Ioo 0 t, HasDerivAt F (symProductLossPDF φ z) z := by
    intro z hz
    have hz_pos : 0 < z := hz.1
    have hz_le : z ≤ 1 := hz.2.le.trans ht1
    have hpow : HasDerivAt (fun u ↦ u ^ φ) (φ * z ^ (φ - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl hz_pos.ne')
    have hlog : HasDerivAt (fun u ↦ 1 - φ * Real.log u) (-(φ * z⁻¹)) z := by
      have h1 := ((Real.hasDerivAt_log hz_pos.ne').const_mul φ)
      exact ((hasDerivAt_const z (1 : ℝ)).fun_sub h1).congr_deriv (by ring)
    have hmul := hpow.mul hlog
    refine hmul.congr_deriv ?_
    rw [symProductLossPDF_def]
    simp only [hz_pos, hz_le, and_self, ↓reduceIte]
    have hz_mul : z ^ φ * z⁻¹ = z ^ (φ - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hz_pos]
      ring_nf
    calc φ * z ^ (φ - 1) * (1 - φ * Real.log z) + z ^ φ * -(φ * z⁻¹)
        = φ * z ^ (φ - 1) - φ ^ 2 * z ^ (φ - 1) * Real.log z - φ * (z ^ φ * z⁻¹) := by ring
      _ = -(φ ^ 2) * z ^ (φ - 1) * Real.log z := by rw [hz_mul]; ring
  have h_lim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun z : ℝ ↦ z ^ φ) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const hφ.le).continuousWithinAt (s := Ioi 0) (x := 0)
      simpa [Real.zero_rpow hφ.ne'] using hc.tendsto
    have hlogpow : Tendsto (fun z : ℝ ↦ φ * (Real.log z * z ^ φ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_nhdsGT_zero hφ).const_mul φ
    have heq : (fun z : ℝ ↦ z ^ φ - φ * (Real.log z * z ^ φ)) = F := by
      ext z; simp only [F]; ring
    rw [← heq]
    simpa using hpow.sub hlogpow
  have h_limt : Tendsto F (𝓝[<] t) (𝓝 (F t)) := by
    have hpow : ContinuousAt (fun z : ℝ ↦ z ^ φ) t :=
      Real.continuousAt_rpow_const t φ (Or.inl ht0.ne')
    have hlog : ContinuousAt (fun z : ℝ ↦ 1 - φ * Real.log z) t :=
      continuousAt_const.sub (continuousAt_const.mul (Real.continuousAt_log ht0.ne'))
    exact (hpow.mul hlog).tendsto.mono_left nhdsWithin_le_nhds
  let a : ℝ := φ / 2
  have ha : 0 < a := by positivity
  have hint_dom : IntervalIntegrable (fun z : ℝ ↦ (φ ^ 2 / a) * z ^ (φ / 2 - 1)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hint_dom_Ioc :
      IntegrableOn (fun z : ℝ ↦ (φ ^ 2 / a) * z ^ (φ / 2 - 1)) (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le).mp hint_dom
  have hint_Ioc : IntegrableOn (symProductLossPDF φ) (Ioc 0 t) volume := by
    refine hint_dom_Ioc.mono' (measurable_symProductLossPDF φ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hz_pos : 0 < z := hz.1
    have hz_le : z ≤ 1 := hz.2.trans ht1
    rw [symProductLossPDF_def]
    simp only [hz_pos, hz_le, and_self, ↓reduceIte]
    have hlog_le : -Real.log z ≤ a⁻¹ * z ^ (-a) := by
      have hpos_za : 0 < z ^ (-a) := Real.rpow_pos_of_pos hz_pos _
      have h1 : Real.log (z ^ (-a)) ≤ z ^ (-a) - 1 := Real.log_le_sub_one_of_pos hpos_za
      rw [Real.log_rpow hz_pos] at h1
      have h2 : a * (-Real.log z) ≤ z ^ (-a) := by linarith
      exact (le_div_iff₀' ha).mpr h2 |>.trans_eq (div_eq_inv_mul _ _)
    have hlog_nn : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hz_pos.le hz_le)
    have hnorm : ‖-(φ ^ 2) * z ^ (φ - 1) * Real.log z‖ =
        φ ^ 2 * z ^ (φ - 1) * (-Real.log z) := by
      rw [Real.norm_of_nonneg]
      · ring
      · have hr : 0 ≤ z ^ (φ - 1) := Real.rpow_nonneg hz_pos.le _
        calc (0 : ℝ) ≤ φ ^ 2 * z ^ (φ - 1) * (-Real.log z) :=
              mul_nonneg (mul_nonneg (sq_nonneg φ) hr) hlog_nn
          _ = -(φ ^ 2) * z ^ (φ - 1) * Real.log z := by ring
    rw [hnorm]
    have hrpow_eq : z ^ (φ - 1) * z ^ (-a) = z ^ (φ / 2 - 1) := by
      rw [← Real.rpow_add hz_pos]
      congr 1
      simp only [a]; ring
    calc φ ^ 2 * z ^ (φ - 1) * (-Real.log z)
        ≤ φ ^ 2 * z ^ (φ - 1) * (a⁻¹ * z ^ (-a)) :=
          mul_le_mul_of_nonneg_left hlog_le
            (mul_nonneg (sq_nonneg φ) (Real.rpow_nonneg hz_pos.le _))
      _ = (φ ^ 2 / a) * (z ^ (φ - 1) * z ^ (-a)) := by rw [div_eq_mul_inv]; ring
      _ = (φ ^ 2 / a) * z ^ (φ / 2 - 1) := by rw [hrpow_eq]
  have hint_pos : IntervalIntegrable (symProductLossPDF φ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le).mpr hint_Ioc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht0 hF_deriv hint_pos
    h_lim0 h_limt
  rw [← intervalIntegral.integral_of_le ht0.le]
  simpa [F] using hftc

theorem integral_productLossPDF_Ioc {φ_tx φ_rx t : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∫ z in Ioc 0 t, productLossPDF φ_tx φ_rx z) =
      if φ_tx = φ_rx then t ^ φ_tx * (1 - φ_tx * Real.log t)
      else (φ_tx * t ^ φ_rx - φ_rx * t ^ φ_tx) / (φ_tx - φ_rx) := by
  have heq : productLossPDF φ_tx φ_rx =
      if φ_tx = φ_rx then symProductLossPDF φ_tx else asymProductLossPDF φ_tx φ_rx := by
    ext z; rw [productLossPDF_def]; split_ifs <;> rfl
  rw [heq]
  split_ifs
  · exact integral_symProductLossPDF_Ioc htx ht0 ht1
  · exact integral_asymProductLossPDF_Ioc htx hrx ht0 ht1

theorem integrable_productLossPDF {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    Integrable (productLossPDF φ_tx φ_rx) := by
  have hIoc : IntegrableOn (productLossPDF φ_tx φ_rx) (Ioc 0 1) := by
    have heq : productLossPDF φ_tx φ_rx =
        if φ_tx = φ_rx then symProductLossPDF φ_tx else asymProductLossPDF φ_tx φ_rx := by
      ext z; rw [productLossPDF_def]; split_ifs <;> rfl
    rw [heq]
    split_ifs with h
    · let a : ℝ := φ_tx / 2
      have ha : 0 < a := by positivity
      have hd : IntervalIntegrable (fun z : ℝ ↦ (φ_tx ^ 2 / a) * z ^ (φ_tx / 2 - 1)) volume 0 1 :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hd).mono'
        (measurable_symProductLossPDF φ_tx).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      rw [symProductLossPDF_def]
      simp only [hz.1, hz.2, and_self, ↓reduceIte]
      have hlog_le : -Real.log z ≤ a⁻¹ * z ^ (-a) := by
        have hpos_za : 0 < z ^ (-a) := Real.rpow_pos_of_pos hz.1 _
        have h1 : Real.log (z ^ (-a)) ≤ z ^ (-a) - 1 := Real.log_le_sub_one_of_pos hpos_za
        rw [Real.log_rpow hz.1] at h1
        have h2 : a * (-Real.log z) ≤ z ^ (-a) := by linarith
        exact (le_div_iff₀' ha).mpr h2 |>.trans_eq (div_eq_inv_mul _ _)
      have hlog_nn : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hz.1.le hz.2)
      rw [Real.norm_of_nonneg]
      · have hrpow_eq : z ^ (φ_tx - 1) * z ^ (-a) = z ^ (φ_tx / 2 - 1) := by
          rw [← Real.rpow_add hz.1]; congr 1; simp only [a]; ring
        calc -(φ_tx ^ 2) * z ^ (φ_tx - 1) * Real.log z
            = φ_tx ^ 2 * z ^ (φ_tx - 1) * (-Real.log z) := by ring
          _ ≤ φ_tx ^ 2 * z ^ (φ_tx - 1) * (a⁻¹ * z ^ (-a)) := by
              gcongr; exact mul_nonneg (sq_nonneg φ_tx) (Real.rpow_nonneg hz.1.le _)
          _ = (φ_tx ^ 2 / a) * (z ^ (φ_tx - 1) * z ^ (-a)) := by rw [div_eq_mul_inv]; ring
          _ = (φ_tx ^ 2 / a) * z ^ (φ_tx / 2 - 1) := by rw [hrpow_eq]
      · have hr : 0 ≤ z ^ (φ_tx - 1) := Real.rpow_nonneg hz.1.le _
        calc (0 : ℝ) ≤ φ_tx ^ 2 * z ^ (φ_tx - 1) * (-Real.log z) :=
              mul_nonneg (mul_nonneg (sq_nonneg φ_tx) hr) hlog_nn
          _ = -(φ_tx ^ 2) * z ^ (φ_tx - 1) * Real.log z := by ring
    · have hint_raw : IntervalIntegrable
          (fun z ↦ (φ_tx * φ_rx / (φ_tx - φ_rx)) * (z ^ (φ_rx - 1) - z ^ (φ_tx - 1)))
          volume 0 1 :=
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).sub
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint_raw
      refine hint_raw.congr_fun (fun z hz ↦ ?_) measurableSet_Ioc
      rw [asymProductLossPDF_def]
      simp only [hz.1, hz.2, and_self, ↓reduceIte]
  rw [← integrableOn_univ, ← Set.union_compl_self (Ioc (0 : ℝ) 1)]
  refine hIoc.union ?_
  refine (integrableOn_zero (μ := volume) (s := (Ioc (0 : ℝ) 1)ᶜ)).congr_fun ?_
    measurableSet_Ioc.compl
  intro z hz
  rw [productLossPDF_def, symProductLossPDF_def, asymProductLossPDF_def]
  simp only [mem_compl_iff, mem_Ioc, not_and, not_le] at hz
  split_ifs with h1 h2 h3
  · exact absurd h2.2 (not_le.mpr (hz h2.1))
  · rfl
  · exact absurd h3.2 (not_le.mpr (hz h3.1))
  · rfl

theorem integral_productLossPDF {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    ∫ z : ℝ, productLossPDF φ_tx φ_rx z = 1 := by
  have hsplit : (∫ z in Ioc 0 1, productLossPDF φ_tx φ_rx z) +
      (∫ z in (Ioc 0 1)ᶜ, productLossPDF φ_tx φ_rx z) = ∫ z, productLossPDF φ_tx φ_rx z :=
    integral_add_compl measurableSet_Ioc (integrable_productLossPDF htx hrx)
  have hzero : ∫ z in (Ioc 0 1)ᶜ, productLossPDF φ_tx φ_rx z = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    simp only [mem_compl_iff, mem_Ioc, not_and, not_le] at hz
    rw [productLossPDF_def, symProductLossPDF_def, asymProductLossPDF_def]
    split_ifs with h1 h2 h3
    · exact absurd h2.2 (not_le.mpr (hz h2.1))
    · rfl
    · exact absurd h3.2 (not_le.mpr (hz h3.1))
    · rfl
  rw [← hsplit, hzero, add_zero, integral_productLossPDF_Ioc htx hrx one_pos le_rfl]
  split_ifs with h
  · simp
  · rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one]
    exact div_self (sub_ne_zero.mpr h)

/-- The distribution of the product `Z = L̃_tx * L̃_rx` of two independent `Beta(φ_tx, 1)` and
`Beta(φ_rx, 1)` variables has Lebesgue density `productLossPDF φ_tx φ_rx` (covering both
Eq. (16) and Eq. (18)). -/
theorem prod_betaMeasure_map_mul_eq_withDensity {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx)
    (hrx : 0 < φ_rx) :
    ((betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (productLossPDF φ_tx φ_rx z)) := by
  let μ : Measure ℝ :=
    ((betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)
  let ν : Measure ℝ := volume.withDensity (fun z ↦ ENNReal.ofReal (productLossPDF φ_tx φ_rx z))
  have _ : IsProbabilityMeasure (betaMeasure φ_tx 1) := isProbabilityMeasureBeta htx one_pos
  have _ : IsProbabilityMeasure (betaMeasure φ_rx 1) := isProbabilityMeasureBeta hrx one_pos
  have _ : IsProbabilityMeasure μ := by
    have hm : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 * p.2)
        ((betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1)) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 * p.2).aemeasurable
    exact (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have _ : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hl : (∫⁻ z, ENNReal.ofReal (productLossPDF φ_tx φ_rx z)) =
        ENNReal.ofReal (∫ z, productLossPDF φ_tx φ_rx z) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_productLossPDF htx hrx)
        (ae_of_all _ (productLossPDF_nonneg htx hrx))).symm
    rw [hl, integral_productLossPDF htx hrx, ENNReal.ofReal_one]
  rw [← Measure.cdf_eq_iff]
  ext t
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
  have hprod_null : ((betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1))
      {p : ℝ × ℝ | ¬ (p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1)} = 0 := by
    have hsub : {p : ℝ × ℝ | ¬ (p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1)} ⊆
        ((Ioo 0 1)ᶜ ×ˢ (univ : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ (Ioo 0 1)ᶜ) := by
      intro p hp
      by_cases h1 : p.1 ∈ Ioo 0 1
      · exact Or.inr ⟨trivial, fun h2 ↦ hp ⟨h1, h2⟩⟩
      · exact Or.inl ⟨h1, trivial⟩
    have h1 : (betaMeasure φ_tx 1) (Ioo 0 1)ᶜ = 0 :=
      ae_iff.mp (TauCeti.Probability.ae_mem_Ioo_betaMeasure φ_tx 1)
    have h2 : (betaMeasure φ_rx 1) (Ioo 0 1)ᶜ = 0 :=
      ae_iff.mp (TauCeti.Probability.ae_mem_Ioo_betaMeasure φ_rx 1)
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, h1, zero_mul]
    · rw [Measure.prod_prod, h2, mul_zero]
  have hmIic : MeasurableSet (Iic t) := measurableSet_Iic
  by_cases ht0 : t ≤ 0
  · have hμ0 : μ (Iic t) = 0 := by
      dsimp only [μ]
      rw [Measure.map_apply (by fun_prop) hmIic]
      have hsub : ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Iic t) ⊆
          {p : ℝ × ℝ | ¬ (p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1)} := by
        intro p hp hmem
        exact (not_le.mpr (lt_of_le_of_lt ht0 (mul_pos hmem.1.1 hmem.2.1))) hp
      exact measure_mono_null hsub hprod_null
    have hν0 : ν (Iic t) = 0 := by
      dsimp only [ν]
      rw [withDensity_apply _ hmIic]
      refine setLIntegral_eq_zero hmIic fun z hz ↦ ?_
      have hz0 : z ≤ 0 := le_trans hz ht0
      rw [productLossPDF_def, symProductLossPDF_def, asymProductLossPDF_def]
      split_ifs with h1 h2 h3
      · exact absurd h2.1 (not_lt.mpr hz0)
      · simp
      · exact absurd h3.1 (not_lt.mpr hz0)
      · simp
    rw [hμ0, hν0]
  · have ht_pos : 0 < t := lt_of_not_ge ht0
    by_cases ht1 : 1 ≤ t
    · have hμ_compl : μ (Iic t)ᶜ = 0 := by
        dsimp only [μ]
        rw [Measure.map_apply (by fun_prop) hmIic.compl]
        have hsub : ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' (Iic t)ᶜ) ⊆
            {p : ℝ × ℝ | ¬ (p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1)} := by
          intro p hp hmem
          exact hp (((mul_le_of_le_one_right hmem.1.1.le hmem.2.2.le).trans hmem.1.2.le).trans ht1)
        exact measure_mono_null hsub hprod_null
      have hμ1 : μ (Iic t) = 1 := by
        have hsum := measure_add_measure_compl hmIic (μ := μ)
        rwa [hμ_compl, add_zero, measure_univ] at hsum
      have hν_compl : ν (Iic t)ᶜ = 0 := by
        dsimp only [ν]
        rw [withDensity_apply _ hmIic.compl]
        refine setLIntegral_eq_zero hmIic.compl fun z hz ↦ ?_
        have hzt : 1 < z := lt_of_le_of_lt ht1 (not_le.mp hz)
        rw [productLossPDF_def, symProductLossPDF_def, asymProductLossPDF_def]
        split_ifs with h1 h2 h3
        · exact absurd (h2.2.trans_lt hzt) (lt_irrefl _)
        · simp
        · exact absurd (h3.2.trans_lt hzt) (lt_irrefl _)
        · simp
      have hν1 : ν (Iic t) = 1 := by
        have hsum := measure_add_measure_compl hmIic (μ := ν)
        rwa [hν_compl, add_zero, measure_univ] at hsum
      rw [hμ1, hν1]
    · have ht_lt : t < 1 := lt_of_not_ge ht1
      have hν_eq : (ν (Iic t)).toReal =
          if φ_tx = φ_rx then t ^ φ_tx * (1 - φ_tx * Real.log t)
          else (φ_tx * t ^ φ_rx - φ_rx * t ^ φ_tx) / (φ_tx - φ_rx) := by
        dsimp only [ν]
        rw [withDensity_apply _ hmIic]
        have hmIoc : MeasurableSet (Ioc 0 t) := measurableSet_Ioc
        have hIic : (∫⁻ z in Iic t, ENNReal.ofReal (productLossPDF φ_tx φ_rx z)) =
            ∫⁻ z in Ioc 0 t, ENNReal.ofReal (productLossPDF φ_tx φ_rx z) := by
          have hsub : Ioc 0 t ⊆ Iic t := fun z hz ↦ hz.2
          have hzero : (∫⁻ z in Iic t \ Ioc 0 t, ENNReal.ofReal (productLossPDF φ_tx φ_rx z)) =
              0 := by
            refine setLIntegral_eq_zero (hmIic.diff hmIoc) fun z hz ↦ ?_
            have hz0 : z ≤ 0 := by
              by_contra hgt
              exact hz.2 ⟨lt_of_not_ge hgt, hz.1⟩
            rw [productLossPDF_def, symProductLossPDF_def, asymProductLossPDF_def]
            split_ifs with h1 h2 h3
            · exact absurd h2.1 (not_lt.mpr hz0)
            · simp
            · exact absurd h3.1 (not_lt.mpr hz0)
            · simp
          have hu : Iic t = Ioc 0 t ∪ (Iic t \ Ioc 0 t) := (union_sdiff_cancel hsub).symm
          have hres : volume.restrict (Iic t) =
              volume.restrict (Ioc 0 t) + volume.restrict (Iic t \ Ioc 0 t) := by
            conv_lhs => rw [hu]
            exact Measure.restrict_union disjoint_sdiff_self_right (hmIic.diff hmIoc)
          rw [hres, lintegral_add_measure, hzero, add_zero]
        rw [hIic, ← ofReal_integral_eq_lintegral_ofReal
          (integrable_productLossPDF htx hrx).integrableOn
          (ae_of_all _ (productLossPDF_nonneg htx hrx)),
          ENNReal.toReal_ofReal (integral_nonneg (productLossPDF_nonneg htx hrx)),
          integral_productLossPDF_Ioc htx hrx ht_pos ht_lt.le]
      have hμ_eq : (μ (Iic t)).toReal =
          if φ_tx = φ_rx then t ^ φ_tx * (1 - φ_tx * Real.log t)
          else (φ_tx * t ^ φ_rx - φ_rx * t ^ φ_tx) / (φ_tx - φ_rx) := by
        dsimp only [μ]
        rw [Measure.map_apply (by fun_prop) hmIic]
        have hmset : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Iic t) :=
          hmIic.preimage (by fun_prop)
        rw [Measure.prod_apply hmset]
        have hker : ∀ᵐ x ∂(betaMeasure φ_tx 1),
            (betaMeasure φ_rx 1) (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Iic t)) =
              ENNReal.ofReal (if x ≤ t then 1 else (t / x) ^ φ_rx) := by
          filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure φ_tx 1] with x hx
          have hpre_x : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Iic t) = Iic (t / x) := by
            ext y
            simp only [mem_preimage, mem_Iic, le_div_iff₀' hx.1]
          rw [hpre_x, ← ENNReal.ofReal_toReal (measure_ne_top (betaMeasure φ_rx 1) _)]
          congr 1
          change (betaMeasure φ_rx 1).real (Iic (t / x)) = _
          rw [← cdf_eq_real]
          split_ifs with hxt
          · have hle1 : 1 ≤ t / x := (one_le_div hx.1).mpr hxt
            exact Measure.cdf_eq_one_of_ae_le (betaMeasure φ_rx 1)
              ((TauCeti.Probability.ae_mem_Ioo_betaMeasure φ_rx 1).mono fun y hy ↦
                hy.2.le.trans hle1)
          · have htx_lt : t / x < 1 := (div_lt_one hx.1).mpr (lt_of_not_ge hxt)
            have htx_pos : 0 < t / x := div_pos ht_pos hx.1
            exact TauCeti.Probability.cdf_betaMeasure_one_right hrx ⟨htx_pos.le, htx_lt.le⟩
        have hlint_congr : (∫⁻ x, (betaMeasure φ_rx 1)
              (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Iic t)) ∂betaMeasure φ_tx 1) =
            ∫⁻ x, ENNReal.ofReal (if x ≤ t then 1 else (t / x) ^ φ_rx) ∂betaMeasure φ_tx 1 :=
          lintegral_congr_ae hker
        rw [hlint_congr, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
        have hmeas_g : Measurable (fun x : ℝ ↦ if x ≤ t then (1 : ℝ) else (t / x) ^ φ_rx) :=
          Measurable.ite hmIic measurable_const (by fun_prop)
        have hlint_dens : (∫⁻ x, ENNReal.ofReal (if x ≤ t then 1 else (t / x) ^ φ_rx)
              ∂volume.withDensity (fun x ↦ ENNReal.ofReal (betaPDFReal φ_tx 1 x))) =
            ∫⁻ x, ENNReal.ofReal (betaPDFReal φ_tx 1 x *
              if x ≤ t then 1 else (t / x) ^ φ_rx) := by
          rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
          refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only [Pi.mul_apply]
          rw [← ENNReal.ofReal_mul (TauCeti.Probability.betaPDFReal_nonneg htx one_pos x)]
        rw [hlint_dens]
        have hint_prod : Integrable (fun x : ℝ ↦
            betaPDFReal φ_tx 1 x * if x ≤ t then 1 else (t / x) ^ φ_rx) := by
          have hint_b : Integrable (betaPDFReal φ_tx 1) := by
            have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (betaMeasure φ_tx 1) :=
              integrable_const 1
            rw [TauCeti.Probability.integrable_betaMeasure_iff htx one_pos] at hconst
            simpa [smul_eq_mul, mul_one] using hconst
          have hbound : ∀ x : ℝ, ‖betaPDFReal φ_tx 1 x *
              if x ≤ t then 1 else (t / x) ^ φ_rx‖ ≤ betaPDFReal φ_tx 1 x := by
            intro x
            by_cases hbx : 0 < x ∧ x < 1
            · split_ifs with hxt
              · have hbn : 0 ≤ betaPDFReal φ_tx 1 x :=
                  TauCeti.Probability.betaPDFReal_nonneg htx one_pos x
                rw [Real.norm_of_nonneg (mul_nonneg hbn zero_le_one), mul_one]
              · have hxt_gt : t < x := lt_of_not_ge hxt
                have hzx_le1 : t / x ≤ 1 := (div_le_one (lt_trans ht_pos hxt_gt)).mpr hxt_gt.le
                have hzx_nn : 0 ≤ t / x := (div_pos ht_pos (lt_trans ht_pos hxt_gt)).le
                have hpow_le : (t / x) ^ φ_rx ≤ 1 := Real.rpow_le_one hzx_nn hzx_le1 hrx.le
                have hbn : 0 ≤ betaPDFReal φ_tx 1 x :=
                  TauCeti.Probability.betaPDFReal_nonneg htx one_pos x
                rw [Real.norm_of_nonneg (mul_nonneg hbn (Real.rpow_nonneg hzx_nn _))]
                exact mul_le_of_le_one_right hbn hpow_le
            · have hb0 : betaPDFReal φ_tx 1 x = 0 := by
                have h := betaPDF_eq (α := φ_tx) (β := 1) x
                simp only [hbx, ↓reduceIte, ENNReal.ofReal_zero] at h
                change ENNReal.ofReal (betaPDFReal φ_tx 1 x) = 0 at h
                exact le_antisymm (ENNReal.ofReal_eq_zero.mp h)
                  (TauCeti.Probability.betaPDFReal_nonneg htx one_pos x)
              simp [hb0]
          refine hint_b.mono'
            ((measurable_betaPDFReal φ_tx 1).mul hmeas_g).aestronglyMeasurable
            (ae_of_all _ hbound)
        have hnn_prod : ∀ x : ℝ,
            0 ≤ betaPDFReal φ_tx 1 x * if x ≤ t then 1 else (t / x) ^ φ_rx := by
          intro x
          refine mul_nonneg (TauCeti.Probability.betaPDFReal_nonneg htx one_pos x) ?_
          split_ifs with hxt
          · exact zero_le_one
          · by_cases hx0 : 0 ≤ x
            · exact Real.rpow_nonneg (div_nonneg ht_pos.le hx0) _
            · exact absurd (lt_trans (lt_of_not_ge hx0) ht_pos) (fun h ↦ hxt h.le)
        have hl_to_int :=
          (ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ hnn_prod)).symm
        rw [hl_to_int, ENNReal.toReal_ofReal (integral_nonneg hnn_prod)]
        have hmIoo : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
        have hsplit01 : (∫ x, betaPDFReal φ_tx 1 x * if x ≤ t then 1 else (t / x) ^ φ_rx) =
            ∫ x in Ioo 0 1, betaPDFReal φ_tx 1 x * if x ≤ t then 1 else (t / x) ^ φ_rx := by
          have hadd := integral_add_compl hmIoo hint_prod
          have hzero : (∫ x in (Ioo 0 1)ᶜ,
              betaPDFReal φ_tx 1 x * if x ≤ t then 1 else (t / x) ^ φ_rx) = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
            have hb0 : betaPDFReal φ_tx 1 x = 0 := by
              have h := betaPDF_eq (α := φ_tx) (β := 1) x
              have hx' : ¬ (0 < x ∧ x < 1) := hx
              simp only [hx', ↓reduceIte, ENNReal.ofReal_zero] at h
              change ENNReal.ofReal (betaPDFReal φ_tx 1 x) = 0 at h
              exact le_antisymm (ENNReal.ofReal_eq_zero.mp h)
                (TauCeti.Probability.betaPDFReal_nonneg htx one_pos x)
            simp [hb0]
          rw [← hadd, hzero, add_zero]
        rw [hsplit01]
        let g : ℝ → ℝ := fun x ↦ φ_tx * x ^ (φ_tx - 1) * if x ≤ t then 1 else (t / x) ^ φ_rx
        have hcongr_Ioo : (∫ x in Ioo 0 1,
              betaPDFReal φ_tx 1 x * if x ≤ t then 1 else (t / x) ^ φ_rx) =
            ∫ x in Ioo 0 1, g x := by
          refine setIntegral_congr_fun hmIoo fun x hx ↦ ?_
          simp only [g, betaPDFReal_one_right_of_mem_Ioo htx hx]
        rw [hcongr_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one]
        have h_left_int : IntervalIntegrable g volume 0 t := by
          have hpow : IntervalIntegrable (fun x : ℝ ↦ φ_tx * x ^ (φ_tx - 1)) volume 0 t :=
            (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul φ_tx
          refine hpow.congr fun x hx ↦ ?_
          rw [uIoc_of_le ht_pos.le] at hx
          simp only [g, hx.2, ↓reduceIte, mul_one]
        have h_right_int : IntervalIntegrable g volume t 1 := by
          have hcont : ContinuousOn (fun x : ℝ ↦ φ_tx * t ^ φ_rx * x ^ (φ_tx - φ_rx - 1))
              (uIcc t 1) := by
            rw [uIcc_of_le ht_lt.le]
            intro x hx
            have hx0 : 0 < x := lt_of_lt_of_le ht_pos hx.1
            exact (ContinuousAt.mul continuousAt_const
              (Real.continuousAt_rpow_const x _ (Or.inl hx0.ne'))).continuousWithinAt
          refine hcont.intervalIntegrable.congr fun x hx ↦ ?_
          rw [uIoc_of_le ht_lt.le] at hx
          have hx0 : 0 < x := lt_trans ht_pos hx.1
          have hnot : ¬ x ≤ t := not_le.mpr hx.1
          simp only [g, hnot, ↓reduceIte]
          rw [Real.div_rpow ht_pos.le hx0.le]
          have hr : x ^ (φ_tx - 1) / x ^ φ_rx = x ^ (φ_tx - φ_rx - 1) := by
            rw [← Real.rpow_sub hx0]; congr 1; ring
          calc φ_tx * t ^ φ_rx * x ^ (φ_tx - φ_rx - 1)
              = φ_tx * t ^ φ_rx * (x ^ (φ_tx - 1) / x ^ φ_rx) := by rw [hr]
            _ = φ_tx * x ^ (φ_tx - 1) * (t ^ φ_rx / x ^ φ_rx) := by ring
        rw [← intervalIntegral.integral_add_adjacent_intervals h_left_int h_right_int]
        have hI1 : (∫ x in (0 : ℝ)..t, g x) = t ^ φ_tx := by
          have heq1 : (∫ x in (0 : ℝ)..t, g x) = ∫ x in (0 : ℝ)..t, φ_tx * x ^ (φ_tx - 1) := by
            refine intervalIntegral.integral_congr fun x hx ↦ ?_
            rw [uIcc_of_le ht_pos.le] at hx
            simp only [g, hx.2, ↓reduceIte, mul_one]
          rw [heq1, intervalIntegral.integral_const_mul,
            integral_rpow (r := φ_tx - 1) (Or.inl (by linarith))]
          have hexp : φ_tx - 1 + 1 = φ_tx := by ring
          rw [hexp, Real.zero_rpow htx.ne', sub_zero]
          field_simp [htx.ne']
        have hI2 : (∫ x in t..1, g x) =
            if φ_tx = φ_rx then -(φ_tx * t ^ φ_tx * Real.log t)
            else φ_tx * (t ^ φ_rx - t ^ φ_tx) / (φ_tx - φ_rx) := by
          have heq2 : (∫ x in t..1, g x) =
              ∫ x in t..1, φ_tx * t ^ φ_rx * x ^ (φ_tx - φ_rx - 1) := by
            refine intervalIntegral.integral_congr fun x hx ↦ ?_
            rw [uIcc_of_le ht_lt.le] at hx
            by_cases hxt : x ≤ t
            · have hx_eq : x = t := le_antisymm hxt hx.1
              subst hx_eq
              simp only [g, le_rfl, ↓reduceIte, mul_one]
              rw [mul_assoc, ← Real.rpow_add ht_pos]
              congr 2
              ring
            · have hx0 : 0 < x := lt_of_lt_of_le ht_pos hx.1
              simp only [g, hxt, ↓reduceIte]
              rw [Real.div_rpow ht_pos.le hx0.le]
              have hr : x ^ (φ_tx - 1) / x ^ φ_rx = x ^ (φ_tx - φ_rx - 1) := by
                rw [← Real.rpow_sub hx0]; congr 1; ring
              calc φ_tx * x ^ (φ_tx - 1) * (t ^ φ_rx / x ^ φ_rx)
                  = φ_tx * t ^ φ_rx * (x ^ (φ_tx - 1) / x ^ φ_rx) := by ring
                _ = φ_tx * t ^ φ_rx * x ^ (φ_tx - φ_rx - 1) := by rw [← hr]
          rw [heq2, intervalIntegral.integral_const_mul]
          split_ifs with heq
          · subst heq
            have hrinv : (fun x : ℝ ↦ x ^ (φ_tx - φ_tx - 1)) = fun x : ℝ ↦ x⁻¹ := by
              ext x; simp [Real.rpow_neg_one]
            rw [hrinv, integral_inv_of_pos ht_pos one_pos, one_div, Real.log_inv]
            ring
          · have hrne : φ_tx - φ_rx - 1 ≠ -1 := fun h ↦ heq (by linarith)
            have hnotmem : (0 : ℝ) ∉ uIcc t 1 := by
              rw [uIcc_of_le ht_lt.le]
              exact fun h ↦ absurd h.1 (not_le.mpr ht_pos)
            rw [integral_rpow (r := φ_tx - φ_rx - 1) (Or.inr ⟨hrne, hnotmem⟩)]
            have hexp : φ_tx - φ_rx - 1 + 1 = φ_tx - φ_rx := by ring
            rw [hexp, Real.one_rpow]
            have hmul : t ^ φ_rx * (1 - t ^ (φ_tx - φ_rx)) = t ^ φ_rx - t ^ φ_tx := by
              rw [mul_sub, mul_one, ← Real.rpow_add ht_pos]; congr 2; ring
            calc (φ_tx * t ^ φ_rx) * ((1 - t ^ (φ_tx - φ_rx)) / (φ_tx - φ_rx))
                = φ_tx * (t ^ φ_rx * (1 - t ^ (φ_tx - φ_rx))) / (φ_tx - φ_rx) := by ring
              _ = φ_tx * (t ^ φ_rx - t ^ φ_tx) / (φ_tx - φ_rx) := by rw [hmul]
        rw [hI1, hI2]
        split_ifs with heq
        · ring
        · have hsub : φ_tx - φ_rx ≠ 0 := sub_ne_zero.mpr heq
          field_simp [hsub]
          ring
      rw [hμ_eq, hν_eq]

/-- Total integral of the composite channel gain PDF `channelGainPDF G_peak φ_tx φ_rx` is `1`. -/
theorem integral_channelGainPDF {G_peak φ_tx φ_rx : ℝ} (hG : 0 < G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    ∫ g : ℝ, channelGainPDF G_peak φ_tx φ_rx g = 1 := by
  have heq : (fun g : ℝ ↦ channelGainPDF G_peak φ_tx φ_rx g) =
      fun g : ℝ ↦ (1 / G_peak) * productLossPDF φ_tx φ_rx (g / G_peak) := by
    ext g; rw [channelGainPDF_def]
  rw [heq, integral_const_mul, Measure.integral_comp_div _ G_peak,
    integral_productLossPDF htx hrx, abs_of_pos hG, smul_eq_mul]
  field_simp [hG.ne']

theorem integrable_channelGainPDF {G_peak φ_tx φ_rx : ℝ} (hG : 0 < G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    Integrable (channelGainPDF G_peak φ_tx φ_rx) := by
  have heq : channelGainPDF G_peak φ_tx φ_rx =
      fun g : ℝ ↦ (1 / G_peak) * productLossPDF φ_tx φ_rx (g / G_peak) := by
    ext g; rw [channelGainPDF_def]
  rw [heq]
  exact ((integrable_productLossPDF htx hrx).comp_div hG.ne').const_mul _

/-- Scaling the normalized loss density by `G_peak > 0` yields the composite channel gain
density `channelGainPDF G_peak φ_tx φ_rx` (Eq. (17) `main-pdf` and Eq. (19) `special-pdf`). -/
theorem map_const_mul_productLossPDF {G_peak φ_tx φ_rx : ℝ} (hG : 0 < G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    (volume.withDensity (fun z ↦ ENNReal.ofReal (productLossPDF φ_tx φ_rx z))).map
        (fun z : ℝ ↦ G_peak * z) =
      volume.withDensity (fun g ↦ ENNReal.ofReal (channelGainPDF G_peak φ_tx φ_rx g)) := by
  let μ : Measure ℝ :=
    (volume.withDensity (fun z ↦ ENNReal.ofReal (productLossPDF φ_tx φ_rx z))).map
      (fun z : ℝ ↦ G_peak * z)
  let ν : Measure ℝ :=
    volume.withDensity (fun g ↦ ENNReal.ofReal (channelGainPDF G_peak φ_tx φ_rx g))
  have _ : IsProbabilityMeasure
      (volume.withDensity (fun z ↦ ENNReal.ofReal (productLossPDF φ_tx φ_rx z))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_productLossPDF htx hrx)
        (ae_of_all _ (productLossPDF_nonneg htx hrx)),
      integral_productLossPDF htx hrx, ENNReal.ofReal_one]
  have _ : IsProbabilityMeasure μ := by
    have hm : AEMeasurable (fun z : ℝ ↦ G_peak * z)
        (volume.withDensity (fun z ↦ ENNReal.ofReal (productLossPDF φ_tx φ_rx z))) :=
      (by fun_prop : Measurable fun z : ℝ ↦ G_peak * z).aemeasurable
    exact (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have _ : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_channelGainPDF hG htx hrx)
        (ae_of_all _ (channelGainPDF_nonneg hG.le htx hrx)),
      integral_channelGainPDF hG htx hrx, ENNReal.ofReal_one]
  rw [← Measure.cdf_eq_iff]
  ext t
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
  have hμ_val : μ (Iic t) =
      (volume.withDensity (fun z ↦ ENNReal.ofReal (productLossPDF φ_tx φ_rx z)))
        (Iic (t / G_peak)) := by
    dsimp only [μ]
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext z
    simp only [mem_preimage, mem_Iic, le_div_iff₀' hG]
  have hν_val : ν (Iic t) =
      (volume.withDensity (fun z ↦ ENNReal.ofReal (productLossPDF φ_tx φ_rx z)))
        (Iic (t / G_peak)) := by
    dsimp only [ν]
    rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_channelGainPDF hG htx hrx).integrableOn
        (ae_of_all _ (channelGainPDF_nonneg hG.le htx hrx)),
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_productLossPDF htx hrx).integrableOn
        (ae_of_all _ (productLossPDF_nonneg htx hrx))]
    congr 1
    have hmap_int : (∫ g in Iic t, channelGainPDF G_peak φ_tx φ_rx g) =
        ∫ z in Iic (t / G_peak), productLossPDF φ_tx φ_rx z := by
      have hind1 : (∫ g in Iic t, channelGainPDF G_peak φ_tx φ_rx g) =
          (1 / G_peak) *
            ∫ g, (Iic (t / G_peak)).indicator (productLossPDF φ_tx φ_rx) (g / G_peak) := by
        rw [← integral_indicator measurableSet_Iic, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
        have hmem : g ∈ Iic t ↔ g / G_peak ∈ Iic (t / G_peak) := by
          simp only [mem_Iic]
          exact (div_le_div_iff_of_pos_right hG).symm
        by_cases hg : g ∈ Iic t
        · simp [indicator, hg, hmem.mp hg, channelGainPDF_def]
        · simp [indicator, hg, hmem.not.mp hg]
      have hm_div : MeasurableSet (Iic (t / G_peak)) := measurableSet_Iic
      rw [hind1, Measure.integral_comp_div _ G_peak, abs_of_pos hG, smul_eq_mul,
        integral_indicator hm_div]
      field_simp [hG.ne']
    rw [hmap_int]
  rw [hμ_val, hν_val]

/-- Law of the instantaneous channel gain `G_ch = G_peak * L_tx * L_rx` for independent
`Beta(φ_tx, 1)` and `Beta(φ_rx, 1)` normalized pointing losses (Eqs. (17) and (19)). -/
theorem hasLaw_instChannelGain {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {L_tx L_rx : Ω → ℝ} {G_peak φ_tx φ_rx : ℝ} (hG : 0 < G_peak) (htx : 0 < φ_tx)
    (hrx : 0 < φ_rx) (hind : IndepFun L_tx L_rx P) (hL_tx : HasLaw L_tx (betaMeasure φ_tx 1) P)
    (hL_rx : HasLaw L_rx (betaMeasure φ_rx 1) P) :
    HasLaw (fun ω ↦ instChannelGain G_peak (L_tx ω) (L_rx ω))
      (volume.withDensity (fun g ↦ ENNReal.ofReal (channelGainPDF G_peak φ_tx φ_rx g))) P := by
  have _ : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have _ : IsProbabilityMeasure (betaMeasure φ_tx 1) := isProbabilityMeasureBeta htx one_pos
    have hm : (P.map L_tx) univ = (betaMeasure φ_tx 1) univ := by rw [hL_tx.map_eq]
    rw [Measure.map_apply_of_aemeasurable hL_tx.aemeasurable MeasurableSet.univ,
      preimage_univ, measure_univ (μ := betaMeasure φ_tx 1)] at hm
    exact hm
  have hpair : HasLaw (fun ω ↦ (L_tx ω, L_rx ω))
      ((betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hL_tx hL_rx).mp hind
  have hZ : HasLaw (fun ω ↦ L_tx ω * L_rx ω)
      (volume.withDensity (fun z ↦ ENNReal.ofReal (productLossPDF φ_tx φ_rx z))) P := by
    have hm := (hasLaw_map
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 * p.2).aemeasurable).fun_comp hpair
    rwa [prod_betaMeasure_map_mul_eq_withDensity htx hrx] at hm
  have hGch := (hasLaw_map
    (by fun_prop : Measurable fun z : ℝ ↦ G_peak * z).aemeasurable).fun_comp hZ
  rw [map_const_mul_productLossPDF hG htx hrx] at hGch
  refine hGch.congr (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [instChannelGain_def, mul_assoc]

/-- End-to-end composite channel gain law directly from independent Rayleigh pointing errors
`Θ_tx ~ Rayleigh(σ_tx)` and `Θ_rx ~ Rayleigh(σ_rx)` through the Gaussian main-lobe model. -/
theorem hasLaw_endToEndChannelGain {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Θ_tx Θ_rx : Ω → ℝ} {G_peak θ_div θ_fov σ_tx σ_rx : ℝ} (hG : 0 < G_peak)
    (hdiv : 0 < θ_div) (hfov : 0 < θ_fov) (hstx : 0 < σ_tx) (hsrx : 0 < σ_rx)
    (hind : IndepFun Θ_tx Θ_rx P) (hΘ_tx : HasLaw Θ_tx (rayleighMeasure σ_tx) P)
    (hΘ_rx : HasLaw Θ_rx (rayleighMeasure σ_rx) P) :
    HasLaw
      (fun ω ↦ instChannelGain G_peak
        (gaussPointingLoss (txPointingGainParam θ_div) (Θ_tx ω))
        (gaussPointingLoss (rxPointingGainParam θ_fov) (Θ_rx ω)))
      (volume.withDensity (fun g ↦ ENNReal.ofReal
        (channelGainPDF G_peak (txStabilityParam θ_div σ_tx) (rxStabilityParam θ_fov σ_rx) g)))
      P := by
  have hL_tx := hasLaw_gaussPointingLoss hstx (txPointingGainParam_pos hdiv.ne') hΘ_tx
  have hL_rx := hasLaw_gaussPointingLoss hsrx (rxPointingGainParam_pos hfov.ne') hΘ_rx
  rw [stabilityParam_txPointingGainParam hdiv.ne'] at hL_tx
  rw [stabilityParam_rxPointingGainParam hfov.ne'] at hL_rx
  have hL_ind : IndepFun
      (fun ω ↦ gaussPointingLoss (txPointingGainParam θ_div) (Θ_tx ω))
      (fun ω ↦ gaussPointingLoss (rxPointingGainParam θ_fov) (Θ_rx ω)) P :=
    hind.comp (measurable_gaussPointingLoss _) (measurable_gaussPointingLoss _)
  exact hasLaw_instChannelGain hG (txStabilityParam_pos hdiv.ne' hstx)
    (rxStabilityParam_pos hfov.ne' hsrx) hL_ind hL_tx hL_rx

end

end

end Papers.arxiv_2609_17431
