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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2609_17431.ChannelModel
public import Papers.arxiv_2609_17431.GainDistribution
public import Papers.arxiv_2609_17431.LossDistributions

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Ergodic Capacity and High-SNR Spectral-Efficiency Penalty

Formalizes Section V-B of Safi, Wang, Mast, Haas, and Tavakkolnia (`arXiv:2609.17431v1`),
defining the instantaneous spectral efficiency `C = log₂(1 + γ G_ch ^ ξ)` (Eq. (30)), the exact
one-dimensional ergodic capacity integral `bar C(γ)` (Eq. (31)), and the closed-form high-SNR
capacity penalty `ΔC_jitter` (Eq. (32)). We prove integrability and expectation representations
from the end-to-end channel gain law, derive the expected logarithmic loss identities
`E[ln L̃_i] = -1 / φ_i`, and establish the high-SNR penalty convergence by dominated convergence.

## Main declarations

- `instSpectralEfficiency`, `exactErgodicCapacity`, `capacityPenalty`:
  instantaneous spectral efficiency (Eq. (30)), exact 1D ergodic capacity integral (Eq. (31)), and
  closed-form high-SNR capacity penalty (Eq. (32)).
- `integrableOn_instSpectralEfficiency_mul_channelGainPDF`, `exactErgodicCapacity_eq_expectation`,
  `endToEndErgodicCapacity_eq`: integrability on `(0, G_peak]` and `ℝ`, and expectation identity
  linking `exactErgodicCapacity` to `HasLaw` and Rayleigh pointing jitter.
- `integral_log_mul_lossPDFReal`, `expected_log_betaLoss`, `integral_log_productLossPDF`,
  `integral_log_div_peak_mul_channelGainPDF`: exact expected logarithmic loss and gain identities.
- `tendsto_exactErgodicCapacity_sub_peak`, `tendsto_exactErgodicCapacity_sub_logb_gamma`,
  `exists_ergodicCapacity_limit_ne_capacityPenalty`, `tendsto_capacityPenalty_zero`: high-SNR
  dominated-convergence penalty limit, normalization note counterexample, and saturation.

## Source correspondence

Corresponds to Section V-B (`subsec:capacity`, Eqs. (30)--(32), `capacity-1`,
`eq:exact_ergodic_capacity`, `eq:capacity_penalty`) and Section V-B.1 (`subsubsec:imdd_scope`) of
`OISL_Model_revised.tex`.

## Formalization Notes

Line 679 (`OISL_Model_revised.tex`, Section V-B) writes the high-SNR approximation
`C ≈ log₂(γ) + ξ log₂(G_ch)`, which omits the `G_peak = 1` normalization when comparing directly
against Eq. (32). The exact asymptotic limits are
`bar C(γ) - log₂(1 + γ G_peak^ξ) → ΔC_jitter` (`tendsto_exactErgodicCapacity_sub_peak`) and
`bar C(γ) - log₂(γ) → ξ log₂(G_peak) + ΔC_jitter` (`tendsto_exactErgodicCapacity_sub_logb_gamma`).
-/

namespace Papers.arxiv_2609_17431

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

public section

noncomputable section

/-! ### Instantaneous Spectral Efficiency and Exact Ergodic Capacity (Eqs. (30)--(31)) -/

/-- Instantaneous spectral efficiency `C = log₂(1 + γ * G_ch ^ ξ)` (Eq. (30) `capacity-1`),
where `γ` is the reference electrical SNR, `G_ch` is the channel gain, and `ξ` is the detection
coefficient (`ξ = 1` for coherent detection, `ξ = 2` for IM/DD proxy). -/
def instSpectralEfficiency (γ G_ch ξ : ℝ) : ℝ :=
  Real.logb 2 (1 + γ * G_ch ^ ξ)

theorem instSpectralEfficiency_def (γ G_ch ξ : ℝ) :
    instSpectralEfficiency γ G_ch ξ = Real.logb 2 (1 + γ * G_ch ^ ξ) := by rfl

/-- Exact finite-SNR ergodic capacity `bar C(γ)` as a 1D integral over the closed-form channel
gain density `channelGainPDF` on `(0, G_peak]` (Eq. (31) `eq:exact_ergodic_capacity`). -/
def exactErgodicCapacity (G_peak φ_tx φ_rx γ ξ : ℝ) : ℝ :=
  ∫ g in Ioc 0 G_peak, instSpectralEfficiency γ g ξ * channelGainPDF G_peak φ_tx φ_rx g

theorem exactErgodicCapacity_def (G_peak φ_tx φ_rx γ ξ : ℝ) :
    exactErgodicCapacity G_peak φ_tx φ_rx γ ξ =
      ∫ g in Ioc 0 G_peak, instSpectralEfficiency γ g ξ * channelGainPDF G_peak φ_tx φ_rx g := by
  rfl

/-- High-SNR ergodic capacity penalty `ΔC_jitter = -(ξ / ln 2) * (1 / φ_tx + 1 / φ_rx)`
(Eq. (32) `eq:capacity_penalty`). -/
def capacityPenalty (ξ φ_tx φ_rx : ℝ) : ℝ :=
  -(ξ / Real.log 2) * (1 / φ_tx + 1 / φ_rx)

theorem capacityPenalty_def (ξ φ_tx φ_rx : ℝ) :
    capacityPenalty ξ φ_tx φ_rx = -(ξ / Real.log 2) * (1 / φ_tx + 1 / φ_rx) := by rfl

theorem instSpectralEfficiency_nonneg {γ G_ch ξ : ℝ} (hγ : 0 ≤ γ) (hG : 0 ≤ G_ch) :
    0 ≤ instSpectralEfficiency γ G_ch ξ := by
  rw [instSpectralEfficiency_def]
  refine Real.logb_nonneg one_lt_two ?_
  have hpow : 0 ≤ γ * G_ch ^ ξ := mul_nonneg hγ (Real.rpow_nonneg hG ξ)
  linarith

theorem instSpectralEfficiency_mono_snr {γ₁ γ₂ G_ch ξ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂)
    (hG : 0 ≤ G_ch) : instSpectralEfficiency γ₁ G_ch ξ ≤ instSpectralEfficiency γ₂ G_ch ξ := by
  rw [instSpectralEfficiency_def, instSpectralEfficiency_def]
  have hpow : 0 ≤ G_ch ^ ξ := Real.rpow_nonneg hG ξ
  have hpos : 0 < 1 + γ₁ * G_ch ^ ξ := by nlinarith
  exact Real.logb_le_logb_of_le one_lt_two hpos (by nlinarith)

theorem instSpectralEfficiency_mono_gain {γ g₁ g₂ ξ : ℝ} (hγ : 0 ≤ γ) (hξ : 0 ≤ ξ)
    (hg₁ : 0 ≤ g₁) (hg : g₁ ≤ g₂) :
    instSpectralEfficiency γ g₁ ξ ≤ instSpectralEfficiency γ g₂ ξ := by
  rw [instSpectralEfficiency_def, instSpectralEfficiency_def]
  have hrpow : g₁ ^ ξ ≤ g₂ ^ ξ := Real.rpow_le_rpow hg₁ hg hξ
  have hpos : 0 < 1 + γ * g₁ ^ ξ := by
    have hnn : 0 ≤ γ * g₁ ^ ξ := mul_nonneg hγ (Real.rpow_nonneg hg₁ ξ)
    linarith
  exact Real.logb_le_logb_of_le one_lt_two hpos (by nlinarith)

theorem measurable_instSpectralEfficiency (γ ξ : ℝ) :
    Measurable (fun g : ℝ ↦ instSpectralEfficiency γ g ξ) := by
  have heq : (fun g : ℝ ↦ instSpectralEfficiency γ g ξ) =
      fun g : ℝ ↦ Real.log (1 + γ * g ^ ξ) / Real.log 2 := by
    ext g
    rw [instSpectralEfficiency_def, Real.logb]
  rw [heq]
  exact ((measurable_const.add (measurable_const.mul
    (measurable_id.pow_const ξ))).log).div_const _

private lemma lossPDFReal_eq_zero_of_notMem_Ioc {φ l : ℝ} (hl : l ∉ Ioc 0 1) :
    lossPDFReal φ l = 0 := by
  rw [lossPDFReal_def]
  split_ifs with h
  · exact absurd h.2 hl
  · rfl

private lemma measurable_lossPDFReal (φ : ℝ) : Measurable (lossPDFReal φ) := by
  by_cases hφ : 0 < φ
  · have heq : lossPDFReal φ = fun l : ℝ ↦ if l ∈ Ioc 0 1 then φ * l ^ (φ - 1) else 0 := by
      ext l
      rw [lossPDFReal_def]
      simp [hφ, mem_Ioc]
    rw [heq]
    exact Measurable.ite measurableSet_Ioc (by fun_prop) measurable_const
  · have heq : lossPDFReal φ = fun _ : ℝ ↦ 0 := by
      ext l
      rw [lossPDFReal_def]
      simp [hφ]
    rw [heq]
    exact measurable_const

private lemma productLossPDF_eq_zero_of_notMem_Ioc {φ_tx φ_rx z : ℝ} (hz : z ∉ Ioc 0 1) :
    productLossPDF φ_tx φ_rx z = 0 := by
  rw [productLossPDF_def]
  split_ifs
  · rw [symProductLossPDF_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hz
  · rw [asymProductLossPDF_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hz

private lemma channelGainPDF_eq_zero_of_notMem_Ioc {G_peak φ_tx φ_rx g : ℝ} (hG : 0 < G_peak)
    (hg : g ∉ Ioc 0 G_peak) : channelGainPDF G_peak φ_tx φ_rx g = 0 := by
  have hdiv : g / G_peak ∉ Ioc 0 1 := by
    intro h
    exact hg ⟨(div_pos_iff_of_pos_right hG).mp h.1, (div_le_one hG).mp h.2⟩
  rw [channelGainPDF_def, productLossPDF_eq_zero_of_notMem_Ioc hdiv, mul_zero]

theorem exactErgodicCapacity_eq_intervalIntegral {G_peak : ℝ} (hG : 0 ≤ G_peak)
    (φ_tx φ_rx γ ξ : ℝ) :
    exactErgodicCapacity G_peak φ_tx φ_rx γ ξ =
      ∫ g in (0 : ℝ)..G_peak,
        instSpectralEfficiency γ g ξ * channelGainPDF G_peak φ_tx φ_rx g := by
  rw [exactErgodicCapacity_def, intervalIntegral.integral_of_le hG]

theorem integrableOn_instSpectralEfficiency_mul_channelGainPDF {G_peak φ_tx φ_rx γ ξ : ℝ}
    (hG : 0 < G_peak) (htx : 0 < φ_tx) (hrx : 0 < φ_rx) (hγ : 0 ≤ γ) (hξ : 0 ≤ ξ) :
    IntegrableOn
      (fun g : ℝ ↦ instSpectralEfficiency γ g ξ * channelGainPDF G_peak φ_tx φ_rx g)
      (Ioc 0 G_peak) := by
  have hdom : IntegrableOn
      (fun g : ℝ ↦ Real.logb 2 (1 + γ * G_peak ^ ξ) * channelGainPDF G_peak φ_tx φ_rx g)
      (Ioc 0 G_peak) :=
    ((integrable_channelGainPDF hG htx hrx).const_mul _).integrableOn
  refine hdom.mono' ((measurable_instSpectralEfficiency γ ξ).mul
    (measurable_channelGainPDF G_peak φ_tx φ_rx)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with g hg
  have hnn_eff : 0 ≤ instSpectralEfficiency γ g ξ :=
    instSpectralEfficiency_nonneg hγ hg.1.le
  have hnn_pdf : 0 ≤ channelGainPDF G_peak φ_tx φ_rx g :=
    channelGainPDF_nonneg hG.le htx hrx g
  have hle_eff : instSpectralEfficiency γ g ξ ≤ Real.logb 2 (1 + γ * G_peak ^ ξ) :=
    instSpectralEfficiency_mono_gain hγ hξ hg.1.le hg.2
  rw [Real.norm_of_nonneg (mul_nonneg hnn_eff hnn_pdf)]
  exact mul_le_mul_of_nonneg_right hle_eff hnn_pdf

theorem integrable_instSpectralEfficiency_mul_channelGainPDF {G_peak φ_tx φ_rx γ ξ : ℝ}
    (hG : 0 < G_peak) (htx : 0 < φ_tx) (hrx : 0 < φ_rx) (hγ : 0 ≤ γ) (hξ : 0 ≤ ξ) :
    Integrable
      (fun g : ℝ ↦ instSpectralEfficiency γ g ξ * channelGainPDF G_peak φ_tx φ_rx g) := by
  rw [← integrableOn_univ, ← Set.union_compl_self (Ioc (0 : ℝ) G_peak)]
  refine (integrableOn_instSpectralEfficiency_mul_channelGainPDF hG htx hrx hγ hξ).union ?_
  refine (integrableOn_zero (μ := volume) (s := (Ioc (0 : ℝ) G_peak)ᶜ)).congr_fun ?_
    measurableSet_Ioc.compl
  intro g hg
  simp [channelGainPDF_eq_zero_of_notMem_Ioc hG hg]

theorem exactErgodicCapacity_eq_integral {G_peak : ℝ} (hG : 0 < G_peak) (φ_tx φ_rx γ ξ : ℝ) :
    exactErgodicCapacity G_peak φ_tx φ_rx γ ξ =
      ∫ g : ℝ, instSpectralEfficiency γ g ξ * channelGainPDF G_peak φ_tx φ_rx g := by
  rw [exactErgodicCapacity_def]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ ?_
  simp [channelGainPDF_eq_zero_of_notMem_Ioc hG hg]

theorem exactErgodicCapacity_nonneg {G_peak φ_tx φ_rx γ ξ : ℝ} (hG : 0 ≤ G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx) (hγ : 0 ≤ γ) :
    0 ≤ exactErgodicCapacity G_peak φ_tx φ_rx γ ξ := by
  rw [exactErgodicCapacity_def]
  refine setIntegral_nonneg measurableSet_Ioc fun g hg ↦ ?_
  exact mul_nonneg (instSpectralEfficiency_nonneg hγ hg.1.le)
    (channelGainPDF_nonneg hG htx hrx g)

theorem exactErgodicCapacity_mono_snr {G_peak φ_tx φ_rx γ₁ γ₂ ξ : ℝ} (hG : 0 < G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx) (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (hξ : 0 ≤ ξ) :
    exactErgodicCapacity G_peak φ_tx φ_rx γ₁ ξ ≤
      exactErgodicCapacity G_peak φ_tx φ_rx γ₂ ξ := by
  rw [exactErgodicCapacity_def, exactErgodicCapacity_def]
  refine setIntegral_mono_on
    (integrableOn_instSpectralEfficiency_mul_channelGainPDF hG htx hrx hγ₁ hξ)
    (integrableOn_instSpectralEfficiency_mul_channelGainPDF hG htx hrx (hγ₁.trans hγ) hξ)
    measurableSet_Ioc fun g hg ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (instSpectralEfficiency_mono_snr hγ₁ hγ hg.1.le)
    (channelGainPDF_nonneg hG.le htx hrx g)

private lemma setIntegral_channelGainPDF_Ioc {G_peak φ_tx φ_rx : ℝ} (hG : 0 < G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    ∫ g in Ioc 0 G_peak, channelGainPDF G_peak φ_tx φ_rx g = 1 := by
  rw [← integral_channelGainPDF hG htx hrx]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦
    channelGainPDF_eq_zero_of_notMem_Ioc hG hg

theorem exactErgodicCapacity_le_peak {G_peak φ_tx φ_rx γ ξ : ℝ} (hG : 0 < G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx) (hγ : 0 ≤ γ) (hξ : 0 ≤ ξ) :
    exactErgodicCapacity G_peak φ_tx φ_rx γ ξ ≤ Real.logb 2 (1 + γ * G_peak ^ ξ) := by
  rw [exactErgodicCapacity_def]
  have h1 : Real.logb 2 (1 + γ * G_peak ^ ξ) =
      ∫ g in Ioc 0 G_peak,
        Real.logb 2 (1 + γ * G_peak ^ ξ) * channelGainPDF G_peak φ_tx φ_rx g := by
    rw [integral_const_mul, setIntegral_channelGainPDF_Ioc hG htx hrx, mul_one]
  rw [h1]
  refine setIntegral_mono_on
    (integrableOn_instSpectralEfficiency_mul_channelGainPDF hG htx hrx hγ hξ)
    ((integrable_channelGainPDF hG htx hrx).const_mul _).integrableOn
    measurableSet_Ioc fun g hg ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (instSpectralEfficiency_mono_gain hγ hξ hg.1.le hg.2)
    (channelGainPDF_nonneg hG.le htx hrx g)

theorem integrable_instSpectralEfficiency_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G_ch : Ω → ℝ} {G_peak φ_tx φ_rx γ ξ : ℝ} (hG : 0 < G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx) (hγ : 0 ≤ γ) (hξ : 0 ≤ ξ)
    (hG_law : HasLaw G_ch
      (volume.withDensity (fun g ↦ ENNReal.ofReal (channelGainPDF G_peak φ_tx φ_rx g))) P) :
    Integrable (fun ω ↦ instSpectralEfficiency γ (G_ch ω) ξ) P := by
  refine hG_law.integrable_comp (f := fun g ↦ instSpectralEfficiency γ g ξ) ?_
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_channelGainPDF G_peak φ_tx φ_rx).aemeasurable
    (ae_of_all _ (channelGainPDF_nonneg hG.le htx hrx))]
  refine (integrable_instSpectralEfficiency_mul_channelGainPDF hG htx hrx hγ hξ).congr
    (ae_of_all _ fun g ↦ ?_)
  dsimp only [smul_eq_mul]
  ring

/-- Expectation representation of the exact 1D ergodic capacity (Eq. (31)): if `G_ch` has density
`channelGainPDF G_peak φ_tx φ_rx`, then `E[log₂(1 + γ G_ch ^ ξ)] = exactErgodicCapacity`. -/
theorem exactErgodicCapacity_eq_expectation {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {G_ch : Ω → ℝ} {G_peak φ_tx φ_rx : ℝ} (hG : 0 < G_peak) (htx : 0 < φ_tx) (hrx : 0 < φ_rx)
    (γ ξ : ℝ)
    (hG_law : HasLaw G_ch
      (volume.withDensity (fun g ↦ ENNReal.ofReal (channelGainPDF G_peak φ_tx φ_rx g))) P) :
    ∫ ω, instSpectralEfficiency γ (G_ch ω) ξ ∂P =
      exactErgodicCapacity G_peak φ_tx φ_rx γ ξ := by
  have hcomp :
      (∫ ω, instSpectralEfficiency γ (G_ch ω) ξ ∂P) =
        ∫ g, instSpectralEfficiency γ g ξ ∂
          (volume.withDensity (fun g ↦ ENNReal.ofReal (channelGainPDF G_peak φ_tx φ_rx g))) :=
    hG_law.integral_comp (measurable_instSpectralEfficiency γ ξ).aestronglyMeasurable
  rw [hcomp, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_channelGainPDF G_peak φ_tx φ_rx).aemeasurable
    (ae_of_all _ (channelGainPDF_nonneg hG.le htx hrx))]
  simp_rw [smul_eq_mul, mul_comm (channelGainPDF G_peak φ_tx φ_rx _)]
  exact (exactErgodicCapacity_eq_integral hG φ_tx φ_rx γ ξ).symm

/-- End-to-end ergodic capacity under independent Rayleigh pointing jitter `Θ_tx ~ Rayleigh(σ_tx)`
and `Θ_rx ~ Rayleigh(σ_rx)` and Gaussian main-lobe pointing losses. -/
theorem endToEndErgodicCapacity_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Θ_tx Θ_rx : Ω → ℝ} {G_peak θ_div θ_fov σ_tx σ_rx : ℝ} (hG : 0 < G_peak)
    (hdiv : 0 < θ_div) (hfov : 0 < θ_fov) (hstx : 0 < σ_tx) (hsrx : 0 < σ_rx)
    (γ ξ : ℝ) (hind : IndepFun Θ_tx Θ_rx P)
    (hΘ_tx : HasLaw Θ_tx (rayleighMeasure σ_tx) P)
    (hΘ_rx : HasLaw Θ_rx (rayleighMeasure σ_rx) P) :
    ∫ ω, instSpectralEfficiency γ (instChannelGain G_peak
      (gaussPointingLoss (txPointingGainParam θ_div) (Θ_tx ω))
      (gaussPointingLoss (rxPointingGainParam θ_fov) (Θ_rx ω))) ξ ∂P =
      exactErgodicCapacity G_peak
        (txStabilityParam θ_div σ_tx) (rxStabilityParam θ_fov σ_rx) γ ξ :=
  exactErgodicCapacity_eq_expectation hG
    (txStabilityParam_pos hdiv.ne' hstx) (rxStabilityParam_pos hfov.ne' hsrx) γ ξ
    (hasLaw_endToEndChannelGain hG hdiv hfov hstx hsrx hind hΘ_tx hΘ_rx)

/-! ### Expected Logarithmic Loss and Gain Identities (Eq. (32) Derivation) -/

theorem integrable_log_betaMeasure {φ : ℝ} (hφ : 0 < φ) :
    Integrable Real.log (betaMeasure φ 1) := by
  rw [← expMeasure_map_neg_exp hφ]
  have hm : AEMeasurable (fun u : ℝ ↦ Real.exp (-u)) (expMeasure φ) :=
    (by fun_prop : Measurable fun u : ℝ ↦ Real.exp (-u)).aemeasurable
  rw [integrable_map_measure Real.measurable_log.aestronglyMeasurable hm]
  have hneg : (Real.log ∘ fun u : ℝ ↦ Real.exp (-u)) = fun u : ℝ ↦ -u := by
    ext u
    exact Real.log_exp (-u)
  rw [hneg]
  exact (TauCeti.Probability.integrable_pow_expMeasure hφ 1).neg.congr
    (ae_of_all _ fun u ↦ by simp)

/-- Expected logarithmic loss under `Beta(φ, 1)`: `∫ l, ln l ∂Beta(φ, 1) = -(1 / φ)`. -/
theorem integral_log_betaMeasure {φ : ℝ} (hφ : 0 < φ) :
    ∫ l : ℝ, Real.log l ∂betaMeasure φ 1 = -(1 / φ) := by
  rw [← expMeasure_map_neg_exp hφ]
  have hm : AEMeasurable (fun u : ℝ ↦ Real.exp (-u)) (expMeasure φ) :=
    (by fun_prop : Measurable fun u : ℝ ↦ Real.exp (-u)).aemeasurable
  rw [integral_map hm Real.measurable_log.aestronglyMeasurable]
  have hcongr : (fun u : ℝ ↦ Real.log (Real.exp (-u))) = fun u ↦ -u := by
    ext u
    exact Real.log_exp (-u)
  rw [hcongr, integral_neg, TauCeti.Probability.integral_id_expMeasure hφ, one_div]

theorem integrable_log_mul_lossPDFReal {φ : ℝ} (hφ : 0 < φ) :
    Integrable (fun l : ℝ ↦ Real.log l * lossPDFReal φ l) := by
  have hint := integrable_log_betaMeasure hφ
  rw [← withDensity_lossPDFReal_eq_betaMeasure hφ,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_lossPDFReal φ).aemeasurable
      (ae_of_all _ (lossPDFReal_nonneg φ))] at hint
  exact hint.congr (ae_of_all _ fun l ↦ by dsimp only [smul_eq_mul]; ring)

theorem integral_log_mul_lossPDFReal_univ {φ : ℝ} (hφ : 0 < φ) :
    ∫ l : ℝ, Real.log l * lossPDFReal φ l = -(1 / φ) := by
  have h := integral_log_betaMeasure hφ
  rw [← withDensity_lossPDFReal_eq_betaMeasure hφ,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_lossPDFReal φ).aemeasurable
      (ae_of_all _ (lossPDFReal_nonneg φ))] at h
  have hcongr :
      (∫ l : ℝ, Real.log l * lossPDFReal φ l) = ∫ l : ℝ, lossPDFReal φ l • Real.log l := by
    refine integral_congr_ae (ae_of_all _ fun l ↦ ?_)
    dsimp only [smul_eq_mul]
    ring
  rw [hcongr, h]

theorem integral_log_mul_lossPDFReal_Ioc {φ : ℝ} (hφ : 0 < φ) :
    ∫ l in Ioc 0 1, Real.log l * lossPDFReal φ l = -(1 / φ) := by
  rw [← integral_log_mul_lossPDFReal_univ hφ]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun l hl ↦ ?_
  simp [lossPDFReal_eq_zero_of_notMem_Ioc hl]

/-- Expected logarithmic loss integral on `[0, 1]` (Eq. (32) derivation):
`∫ l in 0..1, ln l * lossPDFReal φ l = -(1 / φ)`. -/
theorem integral_log_mul_lossPDFReal {φ : ℝ} (hφ : 0 < φ) :
    ∫ l in (0 : ℝ)..1, Real.log l * lossPDFReal φ l = -(1 / φ) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact integral_log_mul_lossPDFReal_Ioc hφ

theorem integrable_log_betaLoss {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {L : Ω → ℝ} {φ : ℝ} (hφ : 0 < φ) (hL : HasLaw L (betaMeasure φ 1) P) :
    Integrable (fun ω ↦ Real.log (L ω)) P :=
  hL.integrable_comp (integrable_log_betaMeasure hφ)

/-- Expected logarithmic loss of a `Beta(φ, 1)` random variable `L`: `E[ln L] = -(1 / φ)`. -/
theorem expected_log_betaLoss {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {L : Ω → ℝ} {φ : ℝ} (hφ : 0 < φ) (hL : HasLaw L (betaMeasure φ 1) P) :
    ∫ ω, Real.log (L ω) ∂P = -(1 / φ) := by
  change ∫ ω, (Real.log ∘ L) ω ∂P = -(1 / φ)
  rw [hL.integral_comp Real.measurable_log.aestronglyMeasurable, integral_log_betaMeasure hφ]

private lemma ae_mem_Ioo_prod_betaMeasure {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    ∀ᵐ p : ℝ × ℝ ∂((betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1)),
      p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 := by
  let _ : IsProbabilityMeasure (betaMeasure φ_tx 1) := isProbabilityMeasureBeta htx one_pos
  let _ : IsProbabilityMeasure (betaMeasure φ_rx 1) := isProbabilityMeasureBeta hrx one_pos
  rw [ae_iff]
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

private lemma integrable_log_withDensity_productLossPDF {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx)
    (hrx : 0 < φ_rx) :
    Integrable Real.log
      (volume.withDensity (fun z ↦ ENNReal.ofReal (productLossPDF φ_tx φ_rx z))) := by
  let _ : IsProbabilityMeasure (betaMeasure φ_tx 1) := isProbabilityMeasureBeta htx one_pos
  let _ : IsProbabilityMeasure (betaMeasure φ_rx 1) := isProbabilityMeasureBeta hrx one_pos
  rw [← prod_betaMeasure_map_mul_eq_withDensity htx hrx]
  have hm : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 * p.2)
      ((betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1)) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 * p.2).aemeasurable
  rw [integrable_map_measure Real.measurable_log.aestronglyMeasurable hm]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ Real.log p.1)
      ((betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1)) :=
    (integrable_log_betaMeasure htx).comp_fst (betaMeasure φ_rx 1)
  have h2 : Integrable (fun p : ℝ × ℝ ↦ Real.log p.2)
      ((betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1)) :=
    (integrable_log_betaMeasure hrx).comp_snd (betaMeasure φ_tx 1)
  refine (h1.add h2).congr ?_
  filter_upwards [ae_mem_Ioo_prod_betaMeasure htx hrx] with p hp
  exact (Real.log_mul hp.1.1.ne' hp.2.1.ne').symm

private lemma integral_log_withDensity_productLossPDF {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx)
    (hrx : 0 < φ_rx) :
    ∫ z : ℝ, Real.log z ∂
      (volume.withDensity (fun z ↦ ENNReal.ofReal (productLossPDF φ_tx φ_rx z))) =
      -(1 / φ_tx + 1 / φ_rx) := by
  let _ : IsProbabilityMeasure (betaMeasure φ_tx 1) := isProbabilityMeasureBeta htx one_pos
  let _ : IsProbabilityMeasure (betaMeasure φ_rx 1) := isProbabilityMeasureBeta hrx one_pos
  rw [← prod_betaMeasure_map_mul_eq_withDensity htx hrx]
  have hm : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 * p.2)
      ((betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1)) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 * p.2).aemeasurable
  rw [integral_map hm Real.measurable_log.aestronglyMeasurable]
  have hcongr :
      (fun p : ℝ × ℝ ↦ Real.log (p.1 * p.2)) =ᵐ[(betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1)]
        fun p : ℝ × ℝ ↦ Real.log p.1 + Real.log p.2 := by
    filter_upwards [ae_mem_Ioo_prod_betaMeasure htx hrx] with p hp
    exact Real.log_mul hp.1.1.ne' hp.2.1.ne'
  have h1 : Integrable (fun p : ℝ × ℝ ↦ Real.log p.1)
      ((betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1)) :=
    (integrable_log_betaMeasure htx).comp_fst (betaMeasure φ_rx 1)
  have h2 : Integrable (fun p : ℝ × ℝ ↦ Real.log p.2)
      ((betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1)) :=
    (integrable_log_betaMeasure hrx).comp_snd (betaMeasure φ_tx 1)
  rw [integral_congr_ae hcongr, integral_add h1 h2]
  have hint1 : (∫ p : ℝ × ℝ, Real.log p.1 ∂((betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1))) =
      -(1 / φ_tx) := by
    rw [integral_prod _ h1]
    simp [integral_const, integral_log_betaMeasure htx]
  have hint2 : (∫ p : ℝ × ℝ, Real.log p.2 ∂((betaMeasure φ_tx 1).prod (betaMeasure φ_rx 1))) =
      -(1 / φ_rx) := by
    rw [integral_prod _ h2]
    simp [integral_const, integral_log_betaMeasure hrx]
  rw [hint1, hint2]
  ring

theorem integrable_log_productLossPDF {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    Integrable (fun z : ℝ ↦ Real.log z * productLossPDF φ_tx φ_rx z) := by
  have h := integrable_log_withDensity_productLossPDF htx hrx
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_productLossPDF φ_tx φ_rx).aemeasurable
    (ae_of_all _ (productLossPDF_nonneg htx hrx))] at h
  exact h.congr (ae_of_all _ fun z ↦ by dsimp only [smul_eq_mul]; ring)

theorem integral_log_productLossPDF_univ {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    ∫ z : ℝ, Real.log z * productLossPDF φ_tx φ_rx z = -(1 / φ_tx + 1 / φ_rx) := by
  have h := integral_log_withDensity_productLossPDF htx hrx
  rw [TauCeti.Probability.integral_withDensity_ofReal
    (measurable_productLossPDF φ_tx φ_rx).aemeasurable
    (ae_of_all _ (productLossPDF_nonneg htx hrx))] at h
  have hcongr :
      (∫ z : ℝ, Real.log z * productLossPDF φ_tx φ_rx z) =
        ∫ z : ℝ, productLossPDF φ_tx φ_rx z • Real.log z := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [smul_eq_mul]
    ring
  rw [hcongr, h]

/-- Expected logarithmic composite pointing loss on `(0, 1]`:
`∫ z in Ioc 0 1, ln z * productLossPDF φ_tx φ_rx z = -(1 / φ_tx + 1 / φ_rx)`. -/
theorem integral_log_productLossPDF {φ_tx φ_rx : ℝ} (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    ∫ z in Ioc 0 1, Real.log z * productLossPDF φ_tx φ_rx z = -(1 / φ_tx + 1 / φ_rx) := by
  rw [← integral_log_productLossPDF_univ htx hrx]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
  simp [productLossPDF_eq_zero_of_notMem_Ioc hz]

theorem integrable_log_div_peak_mul_channelGainPDF {G_peak φ_tx φ_rx : ℝ} (hG : 0 < G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    Integrable (fun g : ℝ ↦ Real.log (g / G_peak) * channelGainPDF G_peak φ_tx φ_rx g) := by
  have heq :
      (fun g : ℝ ↦ Real.log (g / G_peak) * channelGainPDF G_peak φ_tx φ_rx g) =
        fun g : ℝ ↦ (1 / G_peak) *
          ((fun z : ℝ ↦ Real.log z * productLossPDF φ_tx φ_rx z) (g / G_peak)) := by
    ext g
    rw [channelGainPDF_def]
    ring
  rw [heq]
  exact ((integrable_log_productLossPDF htx hrx).comp_div hG.ne').const_mul _

/-- Expected normalized logarithmic channel gain `E[ln(G_ch / G_peak)] = -(1 / φ_tx + 1 / φ_rx)`
integrated against `channelGainPDF G_peak φ_tx φ_rx` over `(0, G_peak]`. -/
theorem integral_log_div_peak_mul_channelGainPDF {G_peak φ_tx φ_rx : ℝ} (hG : 0 < G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    ∫ g in Ioc 0 G_peak, Real.log (g / G_peak) * channelGainPDF G_peak φ_tx φ_rx g =
      -(1 / φ_tx + 1 / φ_rx) := by
  have hfull :
      ∫ g : ℝ, Real.log (g / G_peak) * channelGainPDF G_peak φ_tx φ_rx g =
        -(1 / φ_tx + 1 / φ_rx) := by
    have heq :
        (fun g : ℝ ↦ Real.log (g / G_peak) * channelGainPDF G_peak φ_tx φ_rx g) =
          fun g : ℝ ↦ (1 / G_peak) *
            (Real.log (g / G_peak) * productLossPDF φ_tx φ_rx (g / G_peak)) := by
      ext g
      rw [channelGainPDF_def]
      ring
    rw [heq, integral_const_mul,
      Measure.integral_comp_div (fun z : ℝ ↦ Real.log z * productLossPDF φ_tx φ_rx z) G_peak,
      integral_log_productLossPDF_univ htx hrx, abs_of_pos hG, smul_eq_mul]
    field_simp [hG.ne']
  rw [← hfull]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg ↦ ?_
  simp [channelGainPDF_eq_zero_of_notMem_Ioc hG hg]

/-! ### High-SNR Spectral-Efficiency Penalty Limit and Corollaries (Eq. (32)) -/

/-- High-SNR capacity penalty limit (Eq. (32) `eq:capacity_penalty`): as reference SNR `γ → ∞`,
`bar C(γ) - log₂(1 + γ G_peak ^ ξ) → -(ξ / ln 2) * (1 / φ_tx + 1 / φ_rx)`. -/
theorem tendsto_exactErgodicCapacity_sub_peak {G_peak φ_tx φ_rx ξ : ℝ} (hG : 0 < G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx) (hξ : 0 ≤ ξ) :
    Tendsto
      (fun γ : ℝ ↦ exactErgodicCapacity G_peak φ_tx φ_rx γ ξ - Real.logb 2 (1 + γ * G_peak ^ ξ))
      atTop (𝓝 (capacityPenalty ξ φ_tx φ_rx)) := by
  let F : ℝ → ℝ → ℝ := fun γ g ↦
    Real.logb 2 ((1 + γ * g ^ ξ) / (1 + γ * G_peak ^ ξ)) * channelGainPDF G_peak φ_tx φ_rx g
  let f : ℝ → ℝ := fun g ↦
    (ξ / Real.log 2) * (Real.log (g / G_peak) * channelGainPDF G_peak φ_tx φ_rx g)
  let bound : ℝ → ℝ := fun g ↦
    (ξ / Real.log 2) * (-(Real.log (g / G_peak) * channelGainPDF G_peak φ_tx φ_rx g))
  have hF_meas : ∀ᶠ γ in atTop, AEStronglyMeasurable (F γ) (volume.restrict (Ioc 0 G_peak)) := by
    refine Eventually.of_forall fun γ ↦ ?_
    have hm : Measurable (F γ) := by
      refine (Measurable.div_const ?_ _).mul (measurable_channelGainPDF G_peak φ_tx φ_rx)
      exact (((measurable_const.add (measurable_const.mul (measurable_id.pow_const ξ))).div
        measurable_const).log)
    exact hm.aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Ioc 0 G_peak)) :=
    ((integrable_log_div_peak_mul_channelGainPDF hG htx hrx).neg.const_mul
      (ξ / Real.log 2)).integrableOn
  have h_bound : ∀ᶠ γ in atTop, ∀ᵐ g ∂(volume.restrict (Ioc 0 G_peak)), ‖F γ g‖ ≤ bound g := by
    refine eventually_ge_atTop (0 : ℝ) |>.mono fun γ hγ ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with g hg
    have hg_pos : 0 < g := hg.1
    have hg_le : g ≤ G_peak := hg.2
    have hrpow_le : g ^ ξ ≤ G_peak ^ ξ := Real.rpow_le_rpow hg_pos.le hg_le hξ
    have hG_pow : 0 < G_peak ^ ξ := Real.rpow_pos_of_pos hG ξ
    have hg_pow : 0 < g ^ ξ := Real.rpow_pos_of_pos hg_pos ξ
    have hden : 0 < 1 + γ * G_peak ^ ξ := by nlinarith
    have hnum : 0 < 1 + γ * g ^ ξ := by nlinarith
    have hratio_pos : 0 < (1 + γ * g ^ ξ) / (1 + γ * G_peak ^ ξ) := div_pos hnum hden
    have hratio_le : (1 + γ * g ^ ξ) / (1 + γ * G_peak ^ ξ) ≤ 1 :=
      (div_le_one hden).mpr (by nlinarith)
    have hrpow_div_le : (g / G_peak) ^ ξ ≤ (1 + γ * g ^ ξ) / (1 + γ * G_peak ^ ξ) := by
      rw [Real.div_rpow hg_pos.le hG.le, div_le_div_iff₀ hG_pow hden]
      nlinarith
    have hrpow_div_pos : 0 < (g / G_peak) ^ ξ := Real.rpow_pos_of_pos (div_pos hg_pos hG) ξ
    have hlog_le0 : Real.logb 2 ((1 + γ * g ^ ξ) / (1 + γ * G_peak ^ ξ)) ≤ 0 := by
      calc Real.logb 2 ((1 + γ * g ^ ξ) / (1 + γ * G_peak ^ ξ))
          ≤ Real.logb 2 1 := Real.logb_le_logb_of_le one_lt_two hratio_pos hratio_le
        _ = 0 := Real.logb_one
    have hlog_ge : (ξ / Real.log 2) * Real.log (g / G_peak) ≤
        Real.logb 2 ((1 + γ * g ^ ξ) / (1 + γ * G_peak ^ ξ)) := by
      have h1 := Real.logb_le_logb_of_le one_lt_two hrpow_div_pos hrpow_div_le
      rwa [Real.logb, Real.log_rpow (div_pos hg_pos hG), mul_div_right_comm] at h1
    have hpdf_nn : 0 ≤ channelGainPDF G_peak φ_tx φ_rx g :=
      channelGainPDF_nonneg hG.le htx hrx g
    have hF_nonpos : F γ g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlog_le0 hpdf_nn
    rw [Real.norm_of_nonpos hF_nonpos]
    dsimp only [F, bound]
    calc -(Real.logb 2 ((1 + γ * g ^ ξ) / (1 + γ * G_peak ^ ξ)) *
            channelGainPDF G_peak φ_tx φ_rx g)
        = (-Real.logb 2 ((1 + γ * g ^ ξ) / (1 + γ * G_peak ^ ξ))) *
            channelGainPDF G_peak φ_tx φ_rx g := by ring
      _ ≤ (-((ξ / Real.log 2) * Real.log (g / G_peak))) *
            channelGainPDF G_peak φ_tx φ_rx g :=
          mul_le_mul_of_nonneg_right (neg_le_neg hlog_ge) hpdf_nn
      _ = (ξ / Real.log 2) * (-(Real.log (g / G_peak) * channelGainPDF G_peak φ_tx φ_rx g)) := by
          ring
  have h_lim : ∀ᵐ g ∂(volume.restrict (Ioc 0 G_peak)),
      Tendsto (fun γ : ℝ ↦ F γ g) atTop (𝓝 (f g)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with g hg
    have hg_pos : 0 < g := hg.1
    have hG_pow : 0 < G_peak ^ ξ := Real.rpow_pos_of_pos hG ξ
    have hdiv_tend : Tendsto (fun γ : ℝ ↦ (1 + γ * g ^ ξ) / (1 + γ * G_peak ^ ξ))
        atTop (𝓝 ((g / G_peak) ^ ξ)) := by
      have hnum : Tendsto (fun γ : ℝ ↦ γ⁻¹ + g ^ ξ) atTop (𝓝 (0 + g ^ ξ)) :=
        tendsto_inv_atTop_zero.add tendsto_const_nhds
      have hden : Tendsto (fun γ : ℝ ↦ γ⁻¹ + G_peak ^ ξ) atTop (𝓝 (0 + G_peak ^ ξ)) :=
        tendsto_inv_atTop_zero.add tendsto_const_nhds
      have hq : Tendsto (fun γ : ℝ ↦ (γ⁻¹ + g ^ ξ) / (γ⁻¹ + G_peak ^ ξ))
          atTop (𝓝 ((0 + g ^ ξ) / (0 + G_peak ^ ξ))) :=
        hnum.div hden (by simpa using hG_pow.ne')
      have hlim_eq : (0 + g ^ ξ) / (0 + G_peak ^ ξ) = (g / G_peak) ^ ξ := by
        rw [zero_add, zero_add, Real.div_rpow hg_pos.le hG.le]
      rw [hlim_eq] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      field_simp [hγ.ne']
    have hlog_tend : Tendsto
        (fun γ : ℝ ↦ Real.logb 2 ((1 + γ * g ^ ξ) / (1 + γ * G_peak ^ ξ)))
        atTop (𝓝 ((ξ / Real.log 2) * Real.log (g / G_peak))) := by
      have ht := hdiv_tend.logb (b := 2) (Real.rpow_pos_of_pos (div_pos hg_pos hG) ξ).ne'
      rwa [Real.logb, Real.log_rpow (div_pos hg_pos hG), mul_div_right_comm] at ht
    simpa [F, f, mul_assoc] using hlog_tend.mul tendsto_const_nhds
  have hdct : Tendsto (fun γ : ℝ ↦ ∫ g in Ioc 0 G_peak, F γ g) atTop
      (𝓝 (∫ g in Ioc 0 G_peak, f g)) :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound hbound_int h_lim
  have hlim_val : ∫ g in Ioc 0 G_peak, f g = capacityPenalty ξ φ_tx φ_rx := by
    dsimp only [f]
    rw [integral_const_mul, integral_log_div_peak_mul_channelGainPDF hG htx hrx,
      capacityPenalty_def]
    ring
  rw [hlim_val] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with γ hγ
  have hpeak_int : Real.logb 2 (1 + γ * G_peak ^ ξ) =
      ∫ g in Ioc 0 G_peak,
        Real.logb 2 (1 + γ * G_peak ^ ξ) * channelGainPDF G_peak φ_tx φ_rx g := by
    rw [integral_const_mul, setIntegral_channelGainPDF_Ioc hG htx hrx, mul_one]
  rw [exactErgodicCapacity_def, hpeak_int,
    ← integral_sub
      (integrableOn_instSpectralEfficiency_mul_channelGainPDF hG htx hrx hγ hξ)
      ((integrable_channelGainPDF hG htx hrx).const_mul _).integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioc fun g hg ↦ ?_
  have hnum : 0 < 1 + γ * g ^ ξ := by
    have hnn : 0 ≤ γ * g ^ ξ := mul_nonneg hγ (Real.rpow_pos_of_pos hg.1 ξ).le
    linarith
  have hden : 0 < 1 + γ * G_peak ^ ξ := by
    have hnn : 0 ≤ γ * G_peak ^ ξ := mul_nonneg hγ (Real.rpow_pos_of_pos hG ξ).le
    linarith
  dsimp only [F]
  rw [instSpectralEfficiency_def, ← sub_mul, Real.logb_div hnum.ne' hden.ne']

/-- Exact high-SNR offset relative to `log₂(γ)` (making explicit the `G_peak = 1` normalization
implicit in Eq. (31)/line 679):
`bar C(γ) - log₂(γ) → ξ * log₂(G_peak) + capacityPenalty ξ φ_tx φ_rx`. -/
theorem tendsto_exactErgodicCapacity_sub_logb_gamma {G_peak φ_tx φ_rx ξ : ℝ} (hG : 0 < G_peak)
    (htx : 0 < φ_tx) (hrx : 0 < φ_rx) (hξ : 0 ≤ ξ) :
    Tendsto (fun γ : ℝ ↦ exactErgodicCapacity G_peak φ_tx φ_rx γ ξ - Real.logb 2 γ)
      atTop (𝓝 (ξ * Real.logb 2 G_peak + capacityPenalty ξ φ_tx φ_rx)) := by
  have h1 := tendsto_exactErgodicCapacity_sub_peak hG htx hrx hξ
  have hG_pow : 0 < G_peak ^ ξ := Real.rpow_pos_of_pos hG ξ
  have h2 : Tendsto (fun γ : ℝ ↦ Real.logb 2 (1 + γ * G_peak ^ ξ) - Real.logb 2 γ)
      atTop (𝓝 (ξ * Real.logb 2 G_peak)) := by
    have harg : Tendsto (fun γ : ℝ ↦ γ⁻¹ + G_peak ^ ξ) atTop (𝓝 (0 + G_peak ^ ξ)) :=
      tendsto_inv_atTop_zero.add tendsto_const_nhds
    rw [zero_add] at harg
    have hlog := harg.logb (b := 2) hG_pow.ne'
    rw [Real.logb_rpow_eq_mul_logb_of_pos hG] at hlog
    refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hpos : 0 < 1 + γ * G_peak ^ ξ := by nlinarith
    rw [← Real.logb_div hpos.ne' hγ.ne']
    congr 1
    field_simp [hγ.ne']
  have hsum := h2.add h1
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ _
  ring

theorem capacityPenalty_neg {ξ φ_tx φ_rx : ℝ} (hξ : 0 < ξ) (htx : 0 < φ_tx) (hrx : 0 < φ_rx) :
    capacityPenalty ξ φ_tx φ_rx < 0 := by
  rw [capacityPenalty_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : 0 < ξ / Real.log 2 := div_pos hξ hlog2
  have h2 : 0 < 1 / φ_tx + 1 / φ_rx := add_pos (one_div_pos.mpr htx) (one_div_pos.mpr hrx)
  nlinarith

theorem capacityPenalty_nonpos {ξ φ_tx φ_rx : ℝ} (hξ : 0 ≤ ξ) (htx : 0 < φ_tx)
    (hrx : 0 < φ_rx) : capacityPenalty ξ φ_tx φ_rx ≤ 0 := by
  rw [capacityPenalty_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : 0 ≤ ξ / Real.log 2 := div_nonneg hξ hlog2.le
  have h2 : 0 ≤ 1 / φ_tx + 1 / φ_rx :=
    add_nonneg (one_div_nonneg.mpr htx.le) (one_div_nonneg.mpr hrx.le)
  nlinarith

theorem capacityPenalty_comm (ξ φ_tx φ_rx : ℝ) :
    capacityPenalty ξ φ_rx φ_tx = capacityPenalty ξ φ_tx φ_rx := by
  rw [capacityPenalty_def, capacityPenalty_def, add_comm (1 / φ_rx)]

theorem capacityPenalty_coherent (φ_tx φ_rx : ℝ) :
    capacityPenalty 1 φ_tx φ_rx = -(1 / Real.log 2) * (1 / φ_tx + 1 / φ_rx) := by
  rw [capacityPenalty_def]

theorem capacityPenalty_imdd (φ_tx φ_rx : ℝ) :
    capacityPenalty 2 φ_tx φ_rx = -(2 / Real.log 2) * (1 / φ_tx + 1 / φ_rx) := by
  rw [capacityPenalty_def]

theorem capacityPenalty_eq_xi_mul_integral_logb {ξ φ_tx φ_rx : ℝ} (htx : 0 < φ_tx)
    (hrx : 0 < φ_rx) :
    capacityPenalty ξ φ_tx φ_rx =
      ξ * ∫ z in Ioc 0 1, Real.logb 2 z * productLossPDF φ_tx φ_rx z := by
  have heq : (fun z : ℝ ↦ Real.logb 2 z * productLossPDF φ_tx φ_rx z) =
      fun z : ℝ ↦ (1 / Real.log 2) * (Real.log z * productLossPDF φ_tx φ_rx z) := by
    ext z
    rw [Real.logb]
    ring
  rw [heq, integral_const_mul, integral_log_productLossPDF htx hrx, capacityPenalty_def]
  ring

/-- Saturation of the high-SNR capacity penalty: as `min φ_tx φ_rx → ∞`, `ΔC_jitter → 0`. -/
theorem tendsto_capacityPenalty_zero {ι : Type*} {l : Filter ι} {φ_tx φ_rx : ι → ℝ} (ξ : ℝ)
    (hmin : Tendsto (fun i ↦ min (φ_tx i) (φ_rx i)) l atTop) :
    Tendsto (fun i ↦ capacityPenalty ξ (φ_tx i) (φ_rx i)) l (𝓝 0) := by
  have htx : Tendsto φ_tx l atTop := tendsto_atTop_mono (fun i ↦ min_le_left _ _) hmin
  have hrx : Tendsto φ_rx l atTop := tendsto_atTop_mono (fun i ↦ min_le_right _ _) hmin
  have h1 : Tendsto (fun i ↦ 1 / φ_tx i) l (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp htx).congr fun i ↦ (one_div _).symm
  have h2 : Tendsto (fun i ↦ 1 / φ_rx i) l (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hrx).congr fun i ↦ (one_div _).symm
  have hsum : Tendsto (fun i ↦ -(ξ / Real.log 2) * (1 / φ_tx i + 1 / φ_rx i)) l
      (𝓝 (-(ξ / Real.log 2) * (0 + 0))) :=
    tendsto_const_nhds.mul (h1.add h2)
  simpa [capacityPenalty_def] using hsum

theorem tendsto_capacityPenalty_zero_prod (ξ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ capacityPenalty ξ p.1 p.2) (atTop ×ˢ atTop) (𝓝 0) := by
  refine tendsto_capacityPenalty_zero ξ ?_
  rw [tendsto_atTop]
  intro b
  exact ((eventually_ge_atTop b).prod_mk (eventually_ge_atTop b)).mono fun p hp ↦
    le_min hp.1 hp.2

theorem tendsto_capacityPenalty_zero_sym (ξ : ℝ) :
    Tendsto (fun φ : ℝ ↦ capacityPenalty ξ φ φ) atTop (𝓝 0) :=
  tendsto_capacityPenalty_zero ξ
    ((tendsto_id : Tendsto (fun φ : ℝ ↦ φ) atTop atTop).congr fun φ ↦ (min_self φ).symm)

/-- Explicit counterexample to the unnormalized line 679 high-SNR formula: for `G_peak = 1 / 2`
(`G_peak ≠ 1`), `exactErgodicCapacity G_peak φ_tx φ_rx γ ξ - log₂ γ` converges to a limit strictly
different from `capacityPenalty ξ φ_tx φ_rx`. -/
theorem exists_ergodicCapacity_limit_ne_capacityPenalty :
    ∃ G_peak φ_tx φ_rx ξ L : ℝ,
      0 < G_peak ∧ 0 < φ_tx ∧ 0 < φ_rx ∧ 0 ≤ ξ ∧
      Tendsto (fun γ : ℝ ↦ exactErgodicCapacity G_peak φ_tx φ_rx γ ξ - Real.logb 2 γ)
        atTop (𝓝 L) ∧ L ≠ capacityPenalty ξ φ_tx φ_rx := by
  refine ⟨1 / 2, 1, 1, 1, 1 * Real.logb 2 (1 / 2 : ℝ) + capacityPenalty 1 1 1,
    by norm_num, one_pos, one_pos, zero_le_one,
    tendsto_exactErgodicCapacity_sub_logb_gamma (by norm_num) one_pos one_pos zero_le_one, ?_⟩
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  rw [one_mul, hlog]
  linarith

end

end

end Papers.arxiv_2609_17431
