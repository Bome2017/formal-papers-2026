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
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2609_17431.ChannelModel

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Sums

/-!
# Pointing-Loss Distributions, Mellin Transforms, and Convolution Formulas

Formalizes Sections III-A, III-B, and the product-convolution, Mellin-transform, Erlang-2,
and continuity derivations of Section III-C of Safi, Wang, Mast, Haas, and Tavakkolnia
(`arXiv:2609.17431v1`).

## Main declarations

- `gaussPointingLoss`, `txPointingGainParam`, `rxPointingGainParam`, `stabilityParam`,
  `txStabilityParam`, `rxStabilityParam`: Gaussian main-lobe loss approximation and terminal
  stability parameters.
- `lossPDFReal`, `hasLaw_logLoss_expMeasure`, `hasLaw_gaussPointingLoss`:
  exponential log-loss law and `Beta(φ, 1)` power-law distribution of normalized pointing loss.
- `asymProductLossPDF`, `symProductLossPDF`, `productLossPDF`, `asymChannelGainPDF`,
  `symChannelGainPDF`, `channelGainPDF`:
  normalized product loss PDF and composite channel gain PDF `f_{G_ch}`.
- `tendsto_asymProductLossPDF_sym`: continuity limit `φ_tx → φ_rx`.
- `hasMellin_lossPDF`, `hasMellin_asymProductLossPDF`:
  Mellin-transform factorization of the independent product of power-law losses.
- `integral_productConvolution_asym`, `integral_productConvolution_sym`:
  multiplicative convolution integrals for `f_Z(z)`.
- `symErlangPDF_eq`, `hasLaw_symLogLossSum_gammaMeasure`:
  Erlang-2 (`Gamma(2, φ)`) symmetric negative log-loss derivation.

## Source correspondence

Corresponds to Section III (`III-stat`, Eqs. (9)--(19), `approx_gain_eqs`, `eq:fLi`,
`stability_parameters`, `int-pdf`, `main-pdf`, `special-pdf`) of `OISL_Model_revised.tex`.

## Formalization Notes

None in Section III.
-/

namespace Papers.arxiv_2609_17431

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

public section

noncomputable section

/-! ### Gaussian Pointing-Loss Approximation and Stability Parameters -/

/-- Gaussian approximation of normalized pointing loss `L̃_i(θ_i) = exp (-G_{p,i} * θ_i^2)`
(Eq. (9) `approx_gain_eqs`). -/
def gaussPointingLoss (G_p θ : ℝ) : ℝ :=
  Real.exp (-G_p * θ ^ 2)

theorem gaussPointingLoss_def (G_p θ : ℝ) :
    gaussPointingLoss G_p θ = Real.exp (-G_p * θ ^ 2) := by rfl

@[simp]
theorem gaussPointingLoss_zero (G_p : ℝ) : gaussPointingLoss G_p 0 = 1 := by
  simp [gaussPointingLoss_def]

theorem gaussPointingLoss_pos (G_p θ : ℝ) : 0 < gaussPointingLoss G_p θ :=
  Real.exp_pos _

theorem gaussPointingLoss_le_one {G_p : ℝ} (hG : 0 ≤ G_p) (θ : ℝ) :
    gaussPointingLoss G_p θ ≤ 1 := by
  rw [gaussPointingLoss_def]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg θ])

theorem measurable_gaussPointingLoss (G_p : ℝ) : Measurable (gaussPointingLoss G_p) := by
  have heq : gaussPointingLoss G_p = fun θ : ℝ ↦ Real.exp (-G_p * θ ^ 2) := by
    ext θ; rw [gaussPointingLoss_def]
  rw [heq]
  fun_prop

/-- Degraded peak gain absorbs the deterministic boresight pointing loss factor
`gaussPointingLoss G_p μ_b` into `G_peak' = biasDegradedPeakGain G_peak G_p μ_b`. -/
theorem biasDegradedPeakGain_gaussPointingLoss (G_peak G_p μ_b θ L_rx : ℝ) :
    instChannelGain G_peak (gaussPointingLoss G_p μ_b * gaussPointingLoss G_p θ) L_rx =
      instChannelGain (biasDegradedPeakGain G_peak G_p μ_b) (gaussPointingLoss G_p θ) L_rx := by
  rw [gaussPointingLoss_def]
  exact biasDegradedPeakGain_instChannelGain G_peak G_p μ_b _ L_rx

/-- Transmitter pointing gain parameter `G_{p,tx} = 2 / θ_div ^ 2`. -/
def txPointingGainParam (θ_div : ℝ) : ℝ :=
  2 / θ_div ^ 2

theorem txPointingGainParam_def (θ_div : ℝ) :
    txPointingGainParam θ_div = 2 / θ_div ^ 2 := by rfl

theorem txPointingGainParam_pos {θ_div : ℝ} (hθ : θ_div ≠ 0) :
    0 < txPointingGainParam θ_div := by
  rw [txPointingGainParam_def]
  exact div_pos two_pos (sq_pos_iff.mpr hθ)

/-- Receiver pointing gain parameter `G_{p,rx} = 2 / θ_fov ^ 2`. -/
def rxPointingGainParam (θ_fov : ℝ) : ℝ :=
  2 / θ_fov ^ 2

theorem rxPointingGainParam_def (θ_fov : ℝ) :
    rxPointingGainParam θ_fov = 2 / θ_fov ^ 2 := by rfl

theorem rxPointingGainParam_pos {θ_fov : ℝ} (hθ : θ_fov ≠ 0) :
    0 < rxPointingGainParam θ_fov := by
  rw [rxPointingGainParam_def]
  exact div_pos two_pos (sq_pos_iff.mpr hθ)

/-- General dimensionless terminal stability parameter `φ = 1 / (2 * G_p * σ^2)`. -/
def stabilityParam (G_p σ : ℝ) : ℝ :=
  1 / (2 * G_p * σ ^ 2)

theorem stabilityParam_def (G_p σ : ℝ) :
    stabilityParam G_p σ = 1 / (2 * G_p * σ ^ 2) := by rfl

theorem stabilityParam_pos {G_p σ : ℝ} (hG : 0 < G_p) (hσ : 0 < σ) :
    0 < stabilityParam G_p σ := by
  rw [stabilityParam_def]
  positivity

/-- Transmitter dimensionless stability parameter `φ_tx = θ_div ^ 2 / (4 * σ_tx ^ 2)`
(Eq. (12) `stability_parameters`). -/
def txStabilityParam (θ_div σ_tx : ℝ) : ℝ :=
  θ_div ^ 2 / (4 * σ_tx ^ 2)

theorem txStabilityParam_def (θ_div σ_tx : ℝ) :
    txStabilityParam θ_div σ_tx = θ_div ^ 2 / (4 * σ_tx ^ 2) := by rfl

theorem txStabilityParam_pos {θ_div σ_tx : ℝ} (hθ : θ_div ≠ 0) (hσ : 0 < σ_tx) :
    0 < txStabilityParam θ_div σ_tx := by
  rw [txStabilityParam_def]
  exact div_pos (sq_pos_iff.mpr hθ) (by positivity)

/-- Receiver dimensionless stability parameter `φ_rx = θ_fov ^ 2 / (4 * σ_rx ^ 2)`
(Eq. (12) `stability_parameters`). -/
def rxStabilityParam (θ_fov σ_rx : ℝ) : ℝ :=
  θ_fov ^ 2 / (4 * σ_rx ^ 2)

theorem rxStabilityParam_def (θ_fov σ_rx : ℝ) :
    rxStabilityParam θ_fov σ_rx = θ_fov ^ 2 / (4 * σ_rx ^ 2) := by rfl

theorem rxStabilityParam_pos {θ_fov σ_rx : ℝ} (hθ : θ_fov ≠ 0) (hσ : 0 < σ_rx) :
    0 < rxStabilityParam θ_fov σ_rx := by
  rw [rxStabilityParam_def]
  exact div_pos (sq_pos_iff.mpr hθ) (by positivity)

theorem stabilityParam_txPointingGainParam {θ_div : ℝ} (hθ : θ_div ≠ 0) (σ_tx : ℝ) :
    stabilityParam (txPointingGainParam θ_div) σ_tx = txStabilityParam θ_div σ_tx := by
  rw [stabilityParam_def, txPointingGainParam_def, txStabilityParam_def]
  field_simp [hθ]
  ring

theorem stabilityParam_rxPointingGainParam {θ_fov : ℝ} (hθ : θ_fov ≠ 0) (σ_rx : ℝ) :
    stabilityParam (rxPointingGainParam θ_fov) σ_rx = rxStabilityParam θ_fov σ_rx := by
  rw [stabilityParam_def, rxPointingGainParam_def, rxStabilityParam_def]
  field_simp [hθ]
  ring

/-- Validity tail probability `P(Θ_tx > β * θ_div) = exp (-2 * β^2 * φ_tx)` (Eq. (49)). -/
theorem validityExceedanceProb_tx {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Θ : Ω → ℝ} {σ_tx β θ_div : ℝ} (hσ : 0 < σ_tx) (hβ : 0 ≤ β)
    (hdiv : 0 ≤ θ_div) (hΘ : HasLaw Θ (rayleighMeasure σ_tx) P) :
    P.real {ω | β * θ_div < Θ ω} =
      Real.exp (-2 * β ^ 2 * txStabilityParam θ_div σ_tx) := by
  rw [txStabilityParam_def]
  exact validityExceedanceProb hσ hβ hdiv hΘ

/-- Validity tail probability `P(Θ_rx > β * θ_fov) = exp (-2 * β^2 * φ_rx)` (Eq. (49)). -/
theorem validityExceedanceProb_rx {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Θ : Ω → ℝ} {σ_rx β θ_fov : ℝ} (hσ : 0 < σ_rx) (hβ : 0 ≤ β)
    (hfov : 0 ≤ θ_fov) (hΘ : HasLaw Θ (rayleighMeasure σ_rx) P) :
    P.real {ω | β * θ_fov < Θ ω} =
      Real.exp (-2 * β ^ 2 * rxStabilityParam θ_fov σ_rx) := by
  rw [rxStabilityParam_def]
  exact validityExceedanceProb hσ hβ hfov hΘ

/-! ### Single-Terminal Pointing-Loss Density and Beta(φ, 1) Law -/

/-- Power-law probability density function `f_{L̃}(l) = φ * l ^ (φ - 1)` on `(0, 1]`
(Eq. (10) `eq:fLi`). -/
def lossPDFReal (φ l : ℝ) : ℝ :=
  if 0 < φ ∧ 0 < l ∧ l ≤ 1 then φ * l ^ (φ - 1) else 0

theorem lossPDFReal_def (φ l : ℝ) :
    lossPDFReal φ l = if 0 < φ ∧ 0 < l ∧ l ≤ 1 then φ * l ^ (φ - 1) else 0 := by rfl

theorem lossPDFReal_of_pos_mem {φ l : ℝ} (hφ : 0 < φ) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    lossPDFReal φ l = φ * l ^ (φ - 1) := by
  simp [lossPDFReal_def, hφ, hl0, hl1]

theorem lossPDFReal_nonneg (φ l : ℝ) : 0 ≤ lossPDFReal φ l := by
  rw [lossPDFReal_def]
  split_ifs with h
  · exact mul_nonneg h.1.le (Real.rpow_nonneg h.2.1.le _)
  · exact le_rfl

/-- Exact algebraic match between `betaPDFReal φ 1 l` and `φ * l ^ (φ - 1)` on `(0, 1)`. -/
theorem betaPDFReal_one_right_of_mem_Ioo {φ l : ℝ} (hφ : 0 < φ) (hl : l ∈ Ioo 0 1) :
    betaPDFReal φ 1 l = φ * l ^ (φ - 1) := by
  have hb : betaPDF φ 1 l = ENNReal.ofReal (betaPDFReal φ 1 l) := rfl
  have h1 : betaPDF φ 1 l =
      ENNReal.ofReal ((1 / beta φ 1) * l ^ (φ - 1) * (1 - l) ^ ((1 : ℝ) - 1)) :=
    betaPDF_of_pos_lt_one hl.1 hl.2
  have hnn1 : 0 ≤ betaPDFReal φ 1 l :=
    TauCeti.Probability.betaPDFReal_nonneg hφ one_pos l
  have hnn2 : 0 ≤ (1 / beta φ 1) * l ^ (φ - 1) * (1 - l) ^ ((1 : ℝ) - 1) := by
    have hbp : 0 < beta φ 1 := beta_pos hφ one_pos
    have h1l : 0 ≤ 1 - l := sub_nonneg.mpr hl.2.le
    exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr hbp.le) (Real.rpow_nonneg hl.1.le _))
      (Real.rpow_nonneg h1l _)
  have heq : betaPDFReal φ 1 l =
      (1 / beta φ 1) * l ^ (φ - 1) * (1 - l) ^ ((1 : ℝ) - 1) := by
    rw [hb] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp h1
  rw [heq, beta_one_right hφ]
  simp

theorem lossPDFReal_eq_betaPDFReal_ae {φ : ℝ} (hφ : 0 < φ) :
    lossPDFReal φ =ᵐ[volume] betaPDFReal φ 1 := by
  have hcompl : ({1} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact measure_singleton 1
  filter_upwards [hcompl] with l hl1
  have hl_ne : l ≠ 1 := hl1
  by_cases hl_pos : 0 < l
  · by_cases hl_le : l ≤ 1
    · have hl_lt : l < 1 := lt_of_le_of_ne hl_le hl_ne
      rw [lossPDFReal_of_pos_mem hφ hl_pos hl_le,
        betaPDFReal_one_right_of_mem_Ioo hφ ⟨hl_pos, hl_lt⟩]
    · have hl_gt : 1 ≤ l := le_of_not_ge hl_le
      have h1 : lossPDFReal φ l = 0 := by simp [lossPDFReal_def, hl_le]
      have h2 : betaPDFReal φ 1 l = 0 := by
        have h := betaPDF_eq_zero_of_one_le (α := φ) (β := 1) hl_gt
        change ENNReal.ofReal (betaPDFReal φ 1 l) = 0 at h
        have hle := ENNReal.ofReal_eq_zero.mp h
        exact le_antisymm hle (TauCeti.Probability.betaPDFReal_nonneg hφ one_pos l)
      rw [h1, h2]
  · have hl_le0 : l ≤ 0 := le_of_not_gt hl_pos
    have h1 : lossPDFReal φ l = 0 := by simp [lossPDFReal_def, hl_pos]
    have h2 : betaPDFReal φ 1 l = 0 := by
      have h := betaPDF_eq_zero_of_nonpos (α := φ) (β := 1) hl_le0
      change ENNReal.ofReal (betaPDFReal φ 1 l) = 0 at h
      have hle := ENNReal.ofReal_eq_zero.mp h
      exact le_antisymm hle (TauCeti.Probability.betaPDFReal_nonneg hφ one_pos l)
    rw [h1, h2]

theorem withDensity_lossPDFReal_eq_betaMeasure {φ : ℝ} (hφ : 0 < φ) :
    volume.withDensity (fun l ↦ ENNReal.ofReal (lossPDFReal φ l)) = betaMeasure φ 1 := by
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [lossPDFReal_eq_betaPDFReal_ae hφ] with l hl
  rw [hl]

/-- Pushing an exponential distribution `Exp(r)` through `u ↦ exp (-u)` gives `Beta(r, 1)`
(formalizing the transformation in Eq. (10) and Section III-C.1). -/
theorem expMeasure_map_neg_exp {r : ℝ} (hr : 0 < r) :
    (expMeasure r).map (fun u : ℝ ↦ Real.exp (-u)) = betaMeasure r 1 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hm : AEMeasurable (fun u : ℝ ↦ Real.exp (-u)) (expMeasure r) :=
    (by fun_prop : Measurable fun u : ℝ ↦ Real.exp (-u)).aemeasurable
  have _ : IsProbabilityMeasure ((expMeasure r).map (fun u : ℝ ↦ Real.exp (-u))) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have _ : IsProbabilityMeasure (betaMeasure r 1) := isProbabilityMeasureBeta hr one_pos
  rw [← Measure.cdf_eq_iff]
  ext x
  rw [cdf_eq_real, cdf_eq_real, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Iic,
    measureReal_def]
  by_cases hx0 : x ≤ 0
  · have hpre : (fun u : ℝ ↦ Real.exp (-u)) ⁻¹' Iic x = ∅ := by
      ext u
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt hx0 (Real.exp_pos _)
    have hbeta0 : betaMeasure r 1 (Iic x) = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_)
        (ae_iff.mp (TauCeti.Probability.ae_mem_Ioo_betaMeasure r 1))
      intro hy_mem
      exact (not_lt.mpr (le_trans hy hx0)) hy_mem.1
    rw [hpre, measure_empty, hbeta0]
  · have hx_pos : 0 < x := lt_of_not_ge hx0
    by_cases hx1 : 1 ≤ x
    · have hexp_compl : (expMeasure r) ((fun u : ℝ ↦ Real.exp (-u)) ⁻¹' Iic x)ᶜ = 0 := by
        refine measure_mono_null (fun u hu ↦ ?_)
          (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure r))
        simp only [mem_compl_iff, mem_preimage, mem_Iic, not_le] at hu
        intro hu_pos
        have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_pos.le)
        exact absurd (le_trans hle1 hx1) (not_le.mpr hu)
      have hexp_one : (expMeasure r) ((fun u : ℝ ↦ Real.exp (-u)) ⁻¹' Iic x) = 1 := by
        have hmset : MeasurableSet ((fun u : ℝ ↦ Real.exp (-u)) ⁻¹' Iic x) :=
          measurableSet_Iic.preimage (by fun_prop)
        have hsum := measure_add_measure_compl hmset (μ := expMeasure r)
        rwa [hexp_compl, add_zero, measure_univ] at hsum
      have hbeta_compl : (betaMeasure r 1) (Iic x)ᶜ = 0 := by
        refine measure_mono_null (fun y hy ↦ ?_)
          (ae_iff.mp (TauCeti.Probability.ae_mem_Ioo_betaMeasure r 1))
        intro hy_mem
        exact absurd (le_trans hy_mem.2.le hx1) hy
      have hbeta_one : betaMeasure r 1 (Iic x) = 1 := by
        have hmset : MeasurableSet (Iic x) := measurableSet_Iic
        have hsum := measure_add_measure_compl hmset (μ := betaMeasure r 1)
        rwa [hbeta_compl, add_zero, measure_univ] at hsum
      rw [hexp_one, hbeta_one]
    · have hx_lt : x < 1 := lt_of_not_ge hx1
      have hpre : (fun u : ℝ ↦ Real.exp (-u)) ⁻¹' Iic x = Ici (-Real.log x) := by
        ext u
        simp only [mem_preimage, mem_Iic, mem_Ici]
        constructor
        · intro h
          have hlog : -u ≤ Real.log x := by
            rw [← Real.exp_log hx_pos] at h
            exact Real.exp_le_exp.mp h
          linarith
        · intro h
          have hlog : -u ≤ Real.log x := by linarith
          rw [← Real.exp_log hx_pos]
          exact Real.exp_le_exp.mpr hlog
      have hlog_pos : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx_pos.le hx_lt.le)
      have hexp_eq : ((expMeasure r) (Ici (-Real.log x))).toReal =
          ((expMeasure r) (Ioi (-Real.log x))).toReal := by
        have hIci : Ici (-Real.log x) = Ioi (-Real.log x) ∪ {-Real.log x} := by
          ext u
          simp [le_iff_lt_or_eq, or_comm, eq_comm]
        have hsing : (expMeasure r) {-Real.log x} = 0 := by
          rw [TauCeti.Probability.expMeasure_eq_withDensity,
            withDensity_apply _ (measurableSet_singleton _)]
          exact setLIntegral_measure_zero _ _ (measure_singleton _)
        have hdiff : (expMeasure r) (Ici (-Real.log x)) = (expMeasure r) (Ioi (-Real.log x)) := by
          rw [hIci, measure_union (disjoint_singleton_right.mpr self_notMem_Ioi)
            (measurableSet_singleton _), hsing, add_zero]
        rw [hdiff]
      have hmeas_Ioi : ((expMeasure r) (Ioi (-Real.log x))).toReal = x ^ r := by
        change (expMeasure r).real (Ioi (-Real.log x)) = x ^ r
        rw [TauCeti.Probability.measureReal_Ioi_expMeasure hr (-Real.log x)]
        simp only [hlog_pos, ↓reduceIte]
        have hneg : -(r * -Real.log x) = Real.log x * r := by ring
        rw [hneg, Real.rpow_def_of_pos hx_pos]
      have hbeta_eq : ((betaMeasure r 1) (Iic x)).toReal = x ^ r := by
        change (betaMeasure r 1).real (Iic x) = x ^ r
        rw [← cdf_eq_real, TauCeti.Probability.cdf_betaMeasure_one_right hr ⟨hx_pos.le, hx_lt.le⟩]
      rw [hpre, hexp_eq, hmeas_Ioi, hbeta_eq]

/-- Under Rayleigh radial pointing error `Θ ~ Rayleigh(σ)`, the exponential log-loss
`U = G_p * Θ^2 = -ln L̃` follows `Exp(φ)` where `φ = 1 / (2 * G_p * σ^2)`. -/
theorem hasLaw_logLoss_expMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Θ : Ω → ℝ} {σ G_p : ℝ} (hσ : 0 < σ) (hG : 0 < G_p)
    (hΘ : HasLaw Θ (rayleighMeasure σ) P) :
    HasLaw (fun ω ↦ G_p * Θ ω ^ 2) (expMeasure (stabilityParam G_p σ)) P := by
  have hsq : HasLaw (fun ω ↦ Θ ω ^ 2) (expMeasure ((2 * σ ^ 2)⁻¹)) P := by
    have h1 := (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aemeasurable).fun_comp hΘ
    rwa [rayleighMeasure_map_sq hσ] at h1
  have hmul := (hasLaw_map
    (by fun_prop : Measurable fun u : ℝ ↦ G_p * u).aemeasurable).fun_comp hsq
  rw [TauCeti.Probability.expMeasure_map_const_mul hG] at hmul
  have hrate : (2 * σ ^ 2)⁻¹ / G_p = stabilityParam G_p σ := by
    rw [stabilityParam_def]
    field_simp [hG.ne', hσ.ne']
  rwa [hrate] at hmul

/-- Under Rayleigh radial pointing error `Θ ~ Rayleigh(σ)`, the Gaussian normalized pointing
loss `L̃ = exp (-G_p * Θ^2)` follows `Beta(φ, 1)` where `φ = 1 / (2 * G_p * σ^2)` (Eq. (10)). -/
theorem hasLaw_gaussPointingLoss {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Θ : Ω → ℝ} {σ G_p : ℝ} (hσ : 0 < σ) (hG : 0 < G_p)
    (hΘ : HasLaw Θ (rayleighMeasure σ) P) :
    HasLaw (fun ω ↦ gaussPointingLoss G_p (Θ ω)) (betaMeasure (stabilityParam G_p σ) 1) P := by
  have hU := hasLaw_logLoss_expMeasure hσ hG hΘ
  have hφ : 0 < stabilityParam G_p σ := stabilityParam_pos hG hσ
  have hexp := (hasLaw_map
    (by fun_prop : Measurable fun u : ℝ ↦ Real.exp (-u)).aemeasurable).fun_comp hU
  rw [expMeasure_map_neg_exp hφ] at hexp
  refine hexp.congr (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [gaussPointingLoss_def]
  ring_nf

theorem hasPDF_gaussPointingLoss {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Θ : Ω → ℝ} {σ G_p : ℝ} (hσ : 0 < σ) (hG : 0 < G_p)
    (hΘ : HasLaw Θ (rayleighMeasure σ) P) :
    HasPDF (fun ω ↦ gaussPointingLoss G_p (Θ ω)) P volume := by
  have hlaw := hasLaw_gaussPointingLoss hσ hG hΘ
  have hlaw' : HasLaw (fun ω ↦ gaussPointingLoss G_p (Θ ω))
      (volume.withDensity (betaPDF (stabilityParam G_p σ) 1)) P := by
    rwa [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal] at hlaw
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_betaPDFReal (stabilityParam G_p σ) 1).ennreal_ofReal.aemeasurable hlaw'

/-! ### Composite Gain Product PDFs (Asymmetric and Symmetric) -/

/-- Closed-form PDF of the product `Z = L̃_tx * L̃_rx` in the asymmetric case `φ_tx ≠ φ_rx`
(Eq. (16) `int-pdf`). -/
def asymProductLossPDF (φ_tx φ_rx z : ℝ) : ℝ :=
  if 0 < z ∧ z ≤ 1 then
    (φ_tx * φ_rx / (φ_tx - φ_rx)) * (z ^ (φ_rx - 1) - z ^ (φ_tx - 1))
  else 0

theorem asymProductLossPDF_def (φ_tx φ_rx z : ℝ) :
    asymProductLossPDF φ_tx φ_rx z =
      if 0 < z ∧ z ≤ 1 then
        (φ_tx * φ_rx / (φ_tx - φ_rx)) * (z ^ (φ_rx - 1) - z ^ (φ_tx - 1))
      else 0 := by rfl

/-- Closed-form PDF of the product `Z = L̃_tx * L̃_rx` in the symmetric case `φ_tx = φ_rx = φ`
(Eq. (18)). -/
def symProductLossPDF (φ z : ℝ) : ℝ :=
  if 0 < z ∧ z ≤ 1 then -(φ ^ 2) * z ^ (φ - 1) * Real.log z else 0

theorem symProductLossPDF_def (φ z : ℝ) :
    symProductLossPDF φ z =
      if 0 < z ∧ z ≤ 1 then -(φ ^ 2) * z ^ (φ - 1) * Real.log z else 0 := by rfl

/-- Unified PDF of the normalized product `Z = L̃_tx * L̃_rx`. -/
def productLossPDF (φ_tx φ_rx z : ℝ) : ℝ :=
  if φ_tx = φ_rx then symProductLossPDF φ_tx z else asymProductLossPDF φ_tx φ_rx z

theorem productLossPDF_def (φ_tx φ_rx z : ℝ) :
    productLossPDF φ_tx φ_rx z =
      if φ_tx = φ_rx then symProductLossPDF φ_tx z else asymProductLossPDF φ_tx φ_rx z := by rfl

/-- Composite channel gain PDF `f_{G_ch}(g)` in the asymmetric regime `φ_tx ≠ φ_rx`
(Eq. (17) `main-pdf`). -/
def asymChannelGainPDF (G_peak φ_tx φ_rx g : ℝ) : ℝ :=
  (1 / G_peak) * asymProductLossPDF φ_tx φ_rx (g / G_peak)

theorem asymChannelGainPDF_def (G_peak φ_tx φ_rx g : ℝ) :
    asymChannelGainPDF G_peak φ_tx φ_rx g =
      (1 / G_peak) * asymProductLossPDF φ_tx φ_rx (g / G_peak) := by rfl

/-- Composite channel gain PDF `f_{G_ch}(g)` in the symmetric regime `φ_tx = φ_rx = φ`
(Eq. (19) `special-pdf`). -/
def symChannelGainPDF (G_peak φ g : ℝ) : ℝ :=
  (1 / G_peak) * symProductLossPDF φ (g / G_peak)

theorem symChannelGainPDF_def (G_peak φ g : ℝ) :
    symChannelGainPDF G_peak φ g = (1 / G_peak) * symProductLossPDF φ (g / G_peak) := by rfl

/-- Unified composite channel gain PDF `f_{G_ch}(g)`. -/
def channelGainPDF (G_peak φ_tx φ_rx g : ℝ) : ℝ :=
  (1 / G_peak) * productLossPDF φ_tx φ_rx (g / G_peak)

theorem channelGainPDF_def (G_peak φ_tx φ_rx g : ℝ) :
    channelGainPDF G_peak φ_tx φ_rx g =
      (1 / G_peak) * productLossPDF φ_tx φ_rx (g / G_peak) := by rfl

theorem asymProductLossPDF_nonneg {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx)
    (z : ℝ) : 0 ≤ asymProductLossPDF φ_tx φ_rx z := by
  rw [asymProductLossPDF_def]
  split_ifs with hz
  · rcases lt_trichotomy φ_tx φ_rx with hlt | heq | hgt
    · have hden : φ_tx - φ_rx ≤ 0 := (sub_neg.mpr hlt).le
      have hcoef : φ_tx * φ_rx / (φ_tx - φ_rx) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (mul_nonneg htx.le hrx.le) hden
      have hexp : φ_rx - 1 ≥ φ_tx - 1 := by linarith
      have hrpow : z ^ (φ_rx - 1) ≤ z ^ (φ_tx - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2 hexp
      exact mul_nonneg_of_nonpos_of_nonpos hcoef (sub_nonpos.mpr hrpow)
    · simp [heq]
    · have hden : 0 < φ_tx - φ_rx := sub_pos.mpr hgt
      have hcoef : 0 ≤ φ_tx * φ_rx / (φ_tx - φ_rx) :=
        div_nonneg (mul_nonneg htx.le hrx.le) hden.le
      have hexp : φ_rx - 1 ≤ φ_tx - 1 := by linarith
      have hrpow : z ^ (φ_tx - 1) ≤ z ^ (φ_rx - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2 hexp
      exact mul_nonneg hcoef (sub_nonneg.mpr hrpow)
  · exact le_rfl

theorem symProductLossPDF_nonneg (φ z : ℝ) :
    0 ≤ symProductLossPDF φ z := by
  rw [symProductLossPDF_def]
  split_ifs with hz
  · have hlog : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hz.1.le hz.2)
    have hrpow : 0 ≤ z ^ (φ - 1) := Real.rpow_nonneg hz.1.le _
    calc (0 : ℝ) ≤ φ ^ 2 * z ^ (φ - 1) * (-Real.log z) :=
          mul_nonneg (mul_nonneg (sq_nonneg φ) hrpow) hlog
      _ = -(φ ^ 2) * z ^ (φ - 1) * Real.log z := by ring
  · exact le_rfl

theorem productLossPDF_nonneg {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx) (z : ℝ) :
    0 ≤ productLossPDF φ_tx φ_rx z := by
  rw [productLossPDF_def]
  split_ifs
  · exact symProductLossPDF_nonneg φ_tx z
  · exact asymProductLossPDF_nonneg htx hrx z

theorem channelGainPDF_nonneg {G_peak φ_tx φ_rx : ℝ} (hG : 0 ≤ G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx) (g : ℝ) :
    0 ≤ channelGainPDF G_peak φ_tx φ_rx g :=
  mul_nonneg (one_div_nonneg.mpr hG) (productLossPDF_nonneg htx hrx _)

theorem asymProductLossPDF_comm (φ_tx φ_rx z : ℝ) :
    asymProductLossPDF φ_rx φ_tx z = asymProductLossPDF φ_tx φ_rx z := by
  rw [asymProductLossPDF_def, asymProductLossPDF_def]
  split_ifs with hz
  · by_cases h : φ_tx = φ_rx
    · subst h; simp
    · have hsub1 : φ_rx - φ_tx ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have hsub2 : φ_tx - φ_rx ≠ 0 := sub_ne_zero.mpr h
      field_simp [hsub1, hsub2]
      ring
  · rfl

theorem productLossPDF_comm (φ_tx φ_rx z : ℝ) :
    productLossPDF φ_rx φ_tx z = productLossPDF φ_tx φ_rx z := by
  rw [productLossPDF_def, productLossPDF_def]
  by_cases h : φ_tx = φ_rx
  · subst h; simp
  · have h' : φ_rx ≠ φ_tx := Ne.symm h
    simp [h, h', asymProductLossPDF_comm]

theorem measurable_asymProductLossPDF (φ_tx φ_rx : ℝ) :
    Measurable (asymProductLossPDF φ_tx φ_rx) := by
  refine Measurable.ite (measurableSet_Ioc) ?_ measurable_const
  fun_prop

theorem measurable_symProductLossPDF (φ : ℝ) :
    Measurable (symProductLossPDF φ) := by
  refine Measurable.ite (measurableSet_Ioc) ?_ measurable_const
  fun_prop

theorem measurable_productLossPDF (φ_tx φ_rx : ℝ) :
    Measurable (productLossPDF φ_tx φ_rx) := by
  have heq : productLossPDF φ_tx φ_rx =
      if φ_tx = φ_rx then symProductLossPDF φ_tx else asymProductLossPDF φ_tx φ_rx := by
    ext z; rw [productLossPDF_def]; split_ifs <;> rfl
  rw [heq]
  split_ifs
  · exact measurable_symProductLossPDF _
  · exact measurable_asymProductLossPDF _ _

theorem measurable_channelGainPDF (G_peak φ_tx φ_rx : ℝ) :
    Measurable (channelGainPDF G_peak φ_tx φ_rx) := by
  refine measurable_const.mul ((measurable_productLossPDF φ_tx φ_rx).comp ?_)
  fun_prop

/-- Continuity limit: as `φ_tx → φ` (`φ > 0`), the asymmetric product PDF converges pointwise
to the symmetric product PDF `symProductLossPDF φ z`. -/
theorem tendsto_asymProductLossPDF_sym {φ z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    Tendsto (fun φ_tx : ℝ ↦ asymProductLossPDF φ_tx φ z) (𝓝[≠] φ)
      (𝓝 (symProductLossPDF φ z)) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ z ^ x) (z ^ φ * Real.log z) φ := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (Real.log z * x))
        (Real.exp (Real.log z * φ) * Real.log z) φ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.log z * x) (Real.log z) φ := by
        simpa using (hasDerivAt_id φ).const_mul (Real.log z)
      simpa [mul_comm] using h1.exp
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
    · rw [Real.rpow_def_of_pos hz0]
    · rw [← Real.rpow_def_of_pos hz0]
  have hslope : Tendsto (fun φ_tx : ℝ ↦ (z ^ φ_tx - z ^ φ) / (φ_tx - φ))
      (𝓝[≠] φ) (𝓝 (z ^ φ * Real.log z)) := by
    have h0 := hderiv.tendsto_slope_zero
    have ht : Tendsto (fun φ_tx : ℝ ↦ φ_tx - φ) (𝓝[≠] φ) (𝓝[≠] 0) := by
      have hc : ContinuousAt (fun φ_tx : ℝ ↦ φ_tx - φ) φ :=
        continuousAt_id.sub continuousAt_const
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun _ h ↦ sub_ne_zero.mpr h)
      simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine (h0.comp ht).congr' (eventually_nhdsWithin_of_forall fun φ_tx _ ↦ ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  have hprod : Tendsto (fun φ_tx : ℝ ↦
      -(φ_tx * φ * z ^ (-1 : ℝ)) * ((z ^ φ_tx - z ^ φ) / (φ_tx - φ)))
      (𝓝[≠] φ) (𝓝 (-(φ * φ * z ^ (-1 : ℝ)) * (z ^ φ * Real.log z))) :=
    ((((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds).mul
      tendsto_const_nhds).neg).mul hslope
  have hlim : -(φ * φ * z ^ (-1 : ℝ)) * (z ^ φ * Real.log z) = symProductLossPDF φ z := by
    rw [symProductLossPDF_def]
    simp only [hz0, hz1, and_self, ↓reduceIte]
    have hrpow : z ^ (-1 : ℝ) * z ^ φ = z ^ (φ - 1) := by
      rw [← Real.rpow_add hz0]
      ring_nf
    calc -(φ * φ * z ^ (-1 : ℝ)) * (z ^ φ * Real.log z)
        = -(φ ^ 2) * (z ^ (-1 : ℝ) * z ^ φ) * Real.log z := by ring
      _ = -(φ ^ 2) * z ^ (φ - 1) * Real.log z := by rw [hrpow]
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with φ_tx hne
  have hne' : φ_tx ≠ φ := hne
  rw [asymProductLossPDF_def]
  simp only [hz0, hz1, and_self, ↓reduceIte]
  have hr1 : z ^ (φ - 1) = z ^ (-1 : ℝ) * z ^ φ := by
    rw [← Real.rpow_add hz0]; ring_nf
  have hr2 : z ^ (φ_tx - 1) = z ^ (-1 : ℝ) * z ^ φ_tx := by
    rw [← Real.rpow_add hz0]; ring_nf
  rw [hr1, hr2]
  have hsub : φ_tx - φ ≠ 0 := sub_ne_zero.mpr hne'
  field_simp [hsub]
  ring

/-! ### Mellin Transform Factorization (Section III-C) -/

/-- Mellin transform of the single-terminal power-law loss PDF `f_{L̃}(l) = φ * l ^ (φ - 1)`
for `l ∈ (0, 1]`: `M[f_{L̃}](s) = φ / (φ + s - 1)` whenever `1 - φ < Re(s)`. -/
theorem hasMellin_lossPDF {φ : ℝ} (hφ : 0 < φ) {s : ℂ} (hs : 1 - φ < s.re) :
    HasMellin (indicator (Ioc 0 1) (fun l : ℝ ↦ (lossPDFReal φ l : ℂ))) s
      ((φ : ℂ) / ((φ : ℂ) + s - 1)) := by
  have hre : 0 < s.re + ((φ : ℂ) - 1).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith
  have hm := hasMellin_cpow_Ioc ((φ : ℂ) - 1) hre
  have hc : HasMellin
      (fun l : ℝ ↦ (φ : ℂ) • indicator (Ioc 0 1) (fun t : ℝ ↦ (t : ℂ) ^ ((φ : ℂ) - 1)) l) s
      ((φ : ℂ) • (1 / (s + ((φ : ℂ) - 1)))) := by
    simpa [hm.2] using hasMellin_const_smul hm.1 (φ : ℂ)
  have heq : (fun l : ℝ ↦ (φ : ℂ) • indicator (Ioc 0 1) (fun t : ℝ ↦ (t : ℂ) ^ ((φ : ℂ) - 1)) l) =
      indicator (Ioc 0 1) (fun l : ℝ ↦ (lossPDFReal φ l : ℂ)) := by
    ext l
    by_cases hl : l ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem hl, indicator_of_mem hl, lossPDFReal_of_pos_mem hφ hl.1 hl.2]
      rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow hl.1.le]
      simp
    · simp [hl]
  have hrhs : (φ : ℂ) • (1 / (s + ((φ : ℂ) - 1))) = (φ : ℂ) / ((φ : ℂ) + s - 1) := by
    rw [smul_eq_mul]
    ring
  rwa [heq, hrhs] at hc

/-- Mellin transform factorization of the composite normalized channel loss PDF `f_Z` in the
asymmetric case: `M[f_Z](s) = (φ_tx * φ_rx) / ((φ_tx + s - 1) * (φ_rx + s - 1))`
for `1 - min φ_tx φ_rx < Re(s)`. -/
theorem hasMellin_asymProductLossPDF {φ_tx φ_rx : ℝ} (hne : φ_tx ≠ φ_rx) {s : ℂ}
    (htx : 1 - φ_tx < s.re) (hrx : 1 - φ_rx < s.re) :
    HasMellin (indicator (Ioc 0 1) (fun z : ℝ ↦ (asymProductLossPDF φ_tx φ_rx z : ℂ))) s
      (((φ_tx : ℂ) * (φ_rx : ℂ)) / (((φ_tx : ℂ) + s - 1) * ((φ_rx : ℂ) + s - 1))) := by
  have hre_rx : 0 < s.re + ((φ_rx : ℂ) - 1).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]; linarith
  have hre_tx : 0 < s.re + ((φ_tx : ℂ) - 1).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]; linarith
  have hm_rx := hasMellin_cpow_Ioc ((φ_rx : ℂ) - 1) hre_rx
  have hm_tx := hasMellin_cpow_Ioc ((φ_tx : ℂ) - 1) hre_tx
  have hsub := hasMellin_sub hm_rx.1 hm_tx.1
  have hc : HasMellin
      (fun z : ℝ ↦ ((φ_tx * φ_rx / (φ_tx - φ_rx) : ℝ) : ℂ) •
        (indicator (Ioc 0 1) (fun t : ℝ ↦ (t : ℂ) ^ ((φ_rx : ℂ) - 1)) z -
         indicator (Ioc 0 1) (fun t : ℝ ↦ (t : ℂ) ^ ((φ_tx : ℂ) - 1)) z)) s
      (((φ_tx * φ_rx / (φ_tx - φ_rx) : ℝ) : ℂ) •
        (mellin (indicator (Ioc 0 1) (fun t : ℝ ↦ (t : ℂ) ^ ((φ_rx : ℂ) - 1))) s -
         mellin (indicator (Ioc 0 1) (fun t : ℝ ↦ (t : ℂ) ^ ((φ_tx : ℂ) - 1))) s)) := by
    simpa [hsub.2] using hasMellin_const_smul hsub.1 ((φ_tx * φ_rx / (φ_tx - φ_rx) : ℝ) : ℂ)
  have heq :
      (fun z : ℝ ↦ ((φ_tx * φ_rx / (φ_tx - φ_rx) : ℝ) : ℂ) •
        (indicator (Ioc 0 1) (fun t : ℝ ↦ (t : ℂ) ^ ((φ_rx : ℂ) - 1)) z -
         indicator (Ioc 0 1) (fun t : ℝ ↦ (t : ℂ) ^ ((φ_tx : ℂ) - 1)) z)) =
      indicator (Ioc 0 1) (fun z : ℝ ↦ (asymProductLossPDF φ_tx φ_rx z : ℂ)) := by
    ext z
    by_cases hz : z ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hz, asymProductLossPDF_def]
      simp only [hz.1, hz.2, and_self, ↓reduceIte]
      rw [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_cpow hz.1.le, Complex.ofReal_cpow hz.1.le]
      simp
    · simp [hz]
  rw [heq, hm_rx.2, hm_tx.2] at hc
  have hnz_sub : ((φ_tx : ℂ) - (φ_rx : ℂ)) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hne
  have hnz1 : ((φ_tx : ℂ) + s - 1) ≠ 0 := by
    intro h
    have hre0 := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re]
      at hre0
    linarith
  have hnz2 : ((φ_rx : ℂ) + s - 1) ≠ 0 := by
    intro h
    have hre0 := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re]
      at hre0
    linarith
  have hsimp : ((φ_tx * φ_rx / (φ_tx - φ_rx) : ℝ) : ℂ) •
      (1 / (s + ((φ_rx : ℂ) - 1)) - 1 / (s + ((φ_tx : ℂ) - 1))) =
      ((φ_tx : ℂ) * (φ_rx : ℂ)) / (((φ_tx : ℂ) + s - 1) * ((φ_rx : ℂ) + s - 1)) := by
    rw [smul_eq_mul]
    push_cast
    have hr' : s + ((φ_rx : ℂ) - 1) = (φ_rx : ℂ) + s - 1 := by ring
    have ht' : s + ((φ_tx : ℂ) - 1) = (φ_tx : ℂ) + s - 1 := by ring
    rw [hr', ht']
    field_simp [hnz_sub, hnz1, hnz2]
    ring
  rwa [hsimp] at hc

/-! ### Multiplicative Convolution Integrals and Erlang-2 Derivation -/

/-- Exact product-convolution integral (Eq. (16) `int-pdf`) in the asymmetric case `φ_tx ≠ φ_rx`. -/
theorem integral_productConvolution_asym {φ_tx φ_rx z : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx)
    (hne : φ_tx ≠ φ_rx) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    (∫ x in z..1, lossPDFReal φ_tx x * lossPDFReal φ_rx (z / x) * (1 / x)) =
      asymProductLossPDF φ_tx φ_rx z := by
  have hcongr : EqOn (fun x : ℝ ↦ lossPDFReal φ_tx x * lossPDFReal φ_rx (z / x) * (1 / x))
      (fun x : ℝ ↦ (φ_tx * φ_rx * z ^ (φ_rx - 1)) * x ^ (φ_tx - φ_rx - 1)) (uIcc z 1) := by
    intro x hx
    rw [uIcc_of_le hz1] at hx
    have hx0 : 0 < x := lt_of_lt_of_le hz0 hx.1
    have hzx0 : 0 < z / x := div_pos hz0 hx0
    have hzx1 : z / x ≤ 1 := (div_le_one hx0).mpr hx.1
    dsimp only
    rw [lossPDFReal_of_pos_mem htx hx0 hx.2, lossPDFReal_of_pos_mem hrx hzx0 hzx1,
      Real.div_rpow hz0.le hx0.le]
    have hpow : x ^ (φ_tx - 1) * (z ^ (φ_rx - 1) / x ^ (φ_rx - 1)) * (1 / x) =
        z ^ (φ_rx - 1) * x ^ (φ_tx - φ_rx - 1) := by
      have hx_add : x ^ (φ_tx - 1) = x ^ (φ_tx - φ_rx - 1) * x ^ (φ_rx - 1) * x := by
        have h1 : x ^ (φ_tx - φ_rx - 1) * x ^ (φ_rx - 1) = x ^ (φ_tx - 2) := by
          rw [← Real.rpow_add hx0]; ring_nf
        rw [h1, ← Real.rpow_add_one hx0.ne']
        ring_nf
      rw [hx_add]
      have hxp : x ^ (φ_rx - 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
      field_simp [hx0.ne', hxp]
    calc (φ_tx * x ^ (φ_tx - 1)) * (φ_rx * (z ^ (φ_rx - 1) / x ^ (φ_rx - 1))) * (1 / x)
        = (φ_tx * φ_rx) * (x ^ (φ_tx - 1) * (z ^ (φ_rx - 1) / x ^ (φ_rx - 1)) * (1 / x)) := by
            ring
      _ = (φ_tx * φ_rx) * (z ^ (φ_rx - 1) * x ^ (φ_tx - φ_rx - 1)) := by rw [hpow]
      _ = (φ_tx * φ_rx * z ^ (φ_rx - 1)) * x ^ (φ_tx - φ_rx - 1) := by ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hrne : φ_tx - φ_rx - 1 ≠ -1 := fun h ↦ hne (by linarith)
  have hnotmem : (0 : ℝ) ∉ uIcc z 1 := by
    rw [uIcc_of_le hz1]
    exact fun h ↦ absurd h.1 (not_le.mpr hz0)
  rw [integral_rpow (Or.inr ⟨hrne, hnotmem⟩)]
  have hexp : φ_tx - φ_rx - 1 + 1 = φ_tx - φ_rx := by ring
  rw [hexp, Real.one_rpow, asymProductLossPDF_def]
  simp only [hz0, hz1, and_self, ↓reduceIte]
  have hmul : z ^ (φ_rx - 1) * (1 - z ^ (φ_tx - φ_rx)) = z ^ (φ_rx - 1) - z ^ (φ_tx - 1) := by
    rw [mul_sub, mul_one, ← Real.rpow_add hz0]
    congr 2
    ring
  calc (φ_tx * φ_rx * z ^ (φ_rx - 1)) * ((1 - z ^ (φ_tx - φ_rx)) / (φ_tx - φ_rx))
      = (φ_tx * φ_rx / (φ_tx - φ_rx)) * (z ^ (φ_rx - 1) * (1 - z ^ (φ_tx - φ_rx))) := by ring
    _ = (φ_tx * φ_rx / (φ_tx - φ_rx)) * (z ^ (φ_rx - 1) - z ^ (φ_tx - 1)) := by rw [hmul]

/-- Exact product-convolution integral (Eq. (18)) in the symmetric case `φ_tx = φ_rx = φ`. -/
theorem integral_productConvolution_sym {φ z : ℝ} (hφ : 0 < φ) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    (∫ x in z..1, lossPDFReal φ x * lossPDFReal φ (z / x) * (1 / x)) =
      symProductLossPDF φ z := by
  have hcongr : EqOn (fun x : ℝ ↦ lossPDFReal φ x * lossPDFReal φ (z / x) * (1 / x))
      (fun x : ℝ ↦ (φ ^ 2 * z ^ (φ - 1)) * x⁻¹) (uIcc z 1) := by
    intro x hx
    rw [uIcc_of_le hz1] at hx
    have hx0 : 0 < x := lt_of_lt_of_le hz0 hx.1
    have hzx0 : 0 < z / x := div_pos hz0 hx0
    have hzx1 : z / x ≤ 1 := (div_le_one hx0).mpr hx.1
    dsimp only
    rw [lossPDFReal_of_pos_mem hφ hx0 hx.2, lossPDFReal_of_pos_mem hφ hzx0 hzx1,
      Real.div_rpow hz0.le hx0.le]
    have hxp : x ^ (φ - 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    field_simp [hx0.ne', hxp]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hz0 one_pos, one_div, Real.log_inv, symProductLossPDF_def]
  simp only [hz0, hz1, and_self, ↓reduceIte]
  ring

/-- The symmetric Erlang-2 (`Gamma(2, φ)`) density formula `f_V(v) = φ^2 * v * exp (-φ * v)`
for `v ≥ 0` and `φ > 0` (Section III-C.1). -/
theorem symErlangPDF_eq {φ v : ℝ} (hv : 0 ≤ v) :
    gammaPDFReal 2 φ v = φ ^ 2 * v * Real.exp (-φ * v) := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hv, Real.Gamma_two]
  norm_num [Real.rpow_two, neg_mul]

/-- Under independent symmetric pointing losses `L_tx, L_rx ~ Beta(φ, 1)` (`φ > 0`),
the negative log-losses `U_tx = -ln L_tx` and `U_rx = -ln L_rx` sum to an Erlang-2
(`Gamma(2, φ)`) random variable `V = -ln(L_tx * L_rx)` (Section III-C.1). -/
theorem hasLaw_symLogLossSum_gammaMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {U_tx U_rx : Ω → ℝ} {φ : ℝ} (hφ : 0 < φ) (hind : IndepFun U_tx U_rx P)
    (htx : HasLaw U_tx (expMeasure φ) P) (hrx : HasLaw U_rx (expMeasure φ) P) :
    HasLaw (fun ω ↦ U_tx ω + U_rx ω) (gammaMeasure 2 φ) P := by
  have _ : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have hm : (P.map U_tx) univ = (expMeasure φ) univ := by rw [htx.map_eq]
    have _ : IsProbabilityMeasure (expMeasure φ) := isProbabilityMeasure_expMeasure hφ
    rw [Measure.map_apply_of_aemeasurable htx.aemeasurable MeasurableSet.univ,
      preimage_univ, measure_univ (μ := expMeasure φ)] at hm
    exact hm
  let U : Fin 2 → Ω → ℝ := ![U_tx, U_rx]
  have hind' : iIndepFun U P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S s hs
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS
      have hU : (⋂ i ∈ Finset.univ, U i ⁻¹' s i) = U_tx ⁻¹' s 0 ∩ U_rx ⁻¹' s 1 := by
        ext ω
        simp [U, Fin.forall_fin_two]
      rw [hU, Fin.prod_univ_two]
      exact hind.measure_inter_preimage_eq_mul (s 0) (s 1)
        (hs 0 (Finset.mem_univ 0)) (hs 1 (Finset.mem_univ 1))
    · have hS : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
    · have hS : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
    · have hS : S = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
  have hlaw : ∀ i : Fin 2, HasLaw (U i) (expMeasure φ) P := by
    intro i; fin_cases i <;> assumption
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_expMeasure hind' hφ hlaw
  simpa [U, Fin.sum_univ_two] using hsum

end

end

end Papers.arxiv_2609_17431
