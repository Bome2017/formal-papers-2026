module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Ntontin, Symeon Chatzinotas,
   "A Tight Channel-Capacity Lower Bound for the Simultaneous Wireless Information and Power
   Transfer Integrated Receiver", arXiv:2604.18986 (v1), https://arxiv.org/abs/2604.18986v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18986.ChannelModel
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Gamma-Optimized SWIPT Channel-Capacity Lower Bound and Benchmarks (arXiv:2604.18986v1)

This module formalizes the mean-power-constrained Gamma input distribution (Eq. (11)), its
exact density formula, moments, and Eq. (6) feasibility, the Rayleigh/exponential and uniform
comparison input laws of the same mean $G_{\mathrm{LNA}} P_r$, the shape-optimized Gamma
channel-capacity lower bound, dominance of the Gamma bound over the Rayleigh bound, the
second-order diode baseline bound, and strict positivity of the Gamma mutual-information bound
on non-constant continuous-CDF Markov channels from Sections III–IV of *A Tight Channel-Capacity
Lower Bound for the Simultaneous Wireless Information and Power Transfer Integrated Receiver*
(`arXiv:2604.18986v1`, Ntontin & Chatzinotas, 2026).

## Main declarations

* `Papers.arxiv_2604_18986.swiptMeanPower`, `Papers.arxiv_2604_18986.swiptGammaRate`,
  `Papers.arxiv_2604_18986.swiptGammaInputLaw`, `Papers.arxiv_2604_18986.swiptGammaInputPDF`,
  `Papers.arxiv_2604_18986.swiptGammaInputPDF_of_nonneg`,
  `Papers.arxiv_2604_18986.swiptGammaInputPDF_of_pos`,
  `Papers.arxiv_2604_18986.swiptGammaInputLaw_eq_withDensity`,
  `Papers.arxiv_2604_18986.integral_id_swiptGammaInputLaw`,
  `Papers.arxiv_2604_18986.variance_id_swiptGammaInputLaw`,
  `Papers.arxiv_2604_18986.swiptGammaInputLaw_mem_powerInputSet`: Gamma power input law, Eq. (11)
  density identity, exact mean $G_{\mathrm{LNA}} P_r$, variance $(G_{\mathrm{LNA}} P_r)^2 / \alpha$,
  and admissibility in `swiptPowerInputSet`.
* `Papers.arxiv_2604_18986.swiptRayleighPowerLaw`,
  `Papers.arxiv_2604_18986.swiptRayleighPowerLaw_eq_gamma_one`,
  `Papers.arxiv_2604_18986.map_norm_sq_complexGaussian_eq_rayleighPowerLaw`,
  `Papers.arxiv_2604_18986.swiptRayleighPowerLaw_mem_powerInputSet`,
  `Papers.arxiv_2604_18986.swiptUniformPowerLaw`,
  `Papers.arxiv_2604_18986.swiptUniformPowerLaw_mem_powerInputSet`: Rayleigh squared-envelope
  exponential power law (identified with the $\alpha = 1$ Gamma law and circular complex Gaussian
  squared norm) and same-mean uniform power law on $(0, 2 G_{\mathrm{LNA}} P_r]$.
* `Papers.arxiv_2604_18986.constrainedCapacityBitsFor`,
  `Papers.arxiv_2604_18986.gammaCapacityLowerBoundBitsFor`,
  `Papers.arxiv_2604_18986.rayleighCapacityLowerBoundBitsFor`,
  `Papers.arxiv_2604_18986.uniformCapacityLowerBoundBitsFor`,
  `Papers.arxiv_2604_18986.swiptGammaCapacityLowerBoundBits`,
  `Papers.arxiv_2604_18986.swiptRayleighCapacityLowerBoundBits`,
  `Papers.arxiv_2604_18986.swiptUniformCapacityLowerBoundBits`,
  `Papers.arxiv_2604_18986.swiptSecondOrderCapacityBits`,
  `Papers.arxiv_2604_18986.swiptSecondOrderGammaLowerBoundBits`: kernel-parametric and
  SWIPT-specialized capacity and lower-bound functionals in bits per channel use.
* `Papers.arxiv_2604_18986.gammaCapacityLowerBoundBitsFor_le_capacity`,
  `Papers.arxiv_2604_18986.swiptGammaCapacityLowerBoundBits_le_capacity`,
  `Papers.arxiv_2604_18986.swiptGammaCapacityLowerBoundBits_le_ampCapacity`,
  `Papers.arxiv_2604_18986.rayleighCapacityLowerBoundBitsFor_le_gamma`,
  `Papers.arxiv_2604_18986.swiptRayleighCapacityLowerBoundBits_le_gamma`,
  `Papers.arxiv_2604_18986.swiptUniformCapacityLowerBoundBits_le_capacity`,
  `Papers.arxiv_2604_18986.channelMutualInfoBits_gamma_pos_of_cdf_ne`,
  `Papers.arxiv_2604_18986.gammaCapacityLowerBoundBitsFor_pos_of_cdf_ne`: capacity lower-bound
  inequalities, dominance over the Rayleigh bound, and strict positivity on non-constant channels.

## Source correspondence

* Compiled source `WPTCE_2026_Submission_without_ACK.tex`
  (`arXiv:2604.18986v1`), Section III (Eq. (11) and Gamma shape optimization, lines 422–429) and
  Section IV (Rayleigh, uniform, and 2nd-order comparison benchmarks, lines 486–494).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_18986

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Gamma power input distribution and density formula -/

/-- Mean LNA-amplified received RF power $G_{\mathrm{LNA}} P_r$. -/
noncomputable def swiptMeanPower (p : SwiptParams) : ℝ :=
  p.lnaGain * friisRxPower p

/-- Definitional unfolding of `swiptMeanPower`. -/
theorem swiptMeanPower_def (p : SwiptParams) :
    swiptMeanPower p = p.lnaGain * friisRxPower p := by
  rfl

/-- Positivity of `swiptMeanPower p` under `p.Pos`. -/
theorem swiptMeanPower_pos {p : SwiptParams} (hp : p.Pos) : 0 < swiptMeanPower p := by
  rw [swiptMeanPower_def]
  exact mul_pos hp.lnaGain (friisRxPower_pos hp)

/-- Rate parameter $\alpha / (G_{\mathrm{LNA}} P_r)$ of the Gamma power input law with shape
parameter $\alpha$. -/
noncomputable def swiptGammaRate (p : SwiptParams) (α : ℝ) : ℝ :=
  α / swiptMeanPower p

/-- Definitional unfolding of `swiptGammaRate`. -/
theorem swiptGammaRate_def (p : SwiptParams) (α : ℝ) :
    swiptGammaRate p α = α / swiptMeanPower p := by
  rfl

/-- Positivity of `swiptGammaRate p α` for `p.Pos` and positive shape `0 < α`. -/
theorem swiptGammaRate_pos {p : SwiptParams} (hp : p.Pos) {α : ℝ} (hα : 0 < α) :
    0 < swiptGammaRate p α := by
  rw [swiptGammaRate_def]
  exact div_pos hα (swiptMeanPower_pos hp)

/-- Gamma power input probability measure on $\mathbb{R}$ with shape $\alpha$ and rate
$\alpha / (G_{\mathrm{LNA}} P_r)$. -/
noncomputable def swiptGammaInputLaw (p : SwiptParams) (α : ℝ) : Measure ℝ :=
  gammaMeasure α (swiptGammaRate p α)

/-- Definitional unfolding of `swiptGammaInputLaw`. -/
theorem swiptGammaInputLaw_def (p : SwiptParams) (α : ℝ) :
    swiptGammaInputLaw p α = gammaMeasure α (swiptGammaRate p α) := by
  rfl

/-- Probability density function $p(u)$ of the Gamma power input law `swiptGammaInputLaw p α`. -/
noncomputable def swiptGammaInputPDF (p : SwiptParams) (α u : ℝ) : ℝ :=
  gammaPDFReal α (swiptGammaRate p α) u

/-- Definitional unfolding of `swiptGammaInputPDF`. -/
theorem swiptGammaInputPDF_def (p : SwiptParams) (α u : ℝ) :
    swiptGammaInputPDF p α u = gammaPDFReal α (swiptGammaRate p α) u := by
  rfl

/-- Measurability of `swiptGammaInputPDF p α`. -/
@[fun_prop]
theorem measurable_swiptGammaInputPDF (p : SwiptParams) (α : ℝ) :
    Measurable (swiptGammaInputPDF p α) := by
  have hfun : swiptGammaInputPDF p α = gammaPDFReal α (swiptGammaRate p α) :=
    funext (swiptGammaInputPDF_def p α)
  rw [hfun]
  exact measurable_gammaPDFReal α (swiptGammaRate p α)

/-- Nonnegativity of `swiptGammaInputPDF p α u` for `p.Pos` and `0 < α`. -/
theorem swiptGammaInputPDF_nonneg {p : SwiptParams} (hp : p.Pos) {α : ℝ} (hα : 0 < α) (u : ℝ) :
    0 ≤ swiptGammaInputPDF p α u := by
  rw [swiptGammaInputPDF_def]
  exact gammaPDFReal_nonneg hα (swiptGammaRate_pos hp hα) u

/-- Strict positivity of `swiptGammaInputPDF p α u` on `0 < u` for `p.Pos` and `0 < α`. -/
theorem swiptGammaInputPDF_pos {p : SwiptParams} (hp : p.Pos) {α u : ℝ} (hα : 0 < α)
    (hu : 0 < u) : 0 < swiptGammaInputPDF p α u := by
  rw [swiptGammaInputPDF_def]
  exact gammaPDFReal_pos hα (swiptGammaRate_pos hp hα) hu

/-- Exact closed-form Gamma input density on $u \ge 0$:
$$p(u) = \frac{\alpha^\alpha}{\Gamma(\alpha) (G_{\mathrm{LNA}} P_r)^\alpha} u^{\alpha - 1}
\exp\!\left(-\frac{\alpha}{G_{\mathrm{LNA}} P_r} u\right).$$ -/
theorem swiptGammaInputPDF_of_nonneg {p : SwiptParams} (hp : p.Pos) {α u : ℝ}
    (hα : 0 < α) (hu : 0 ≤ u) :
    swiptGammaInputPDF p α u =
      α ^ α / (Real.Gamma α * (p.lnaGain * friisRxPower p) ^ α) * u ^ (α - 1) *
        Real.exp (-(α / (p.lnaGain * friisRxPower p) * u)) := by
  have hm : 0 ≤ p.lnaGain * friisRxPower p := (swiptMeanPower_pos hp).le
  rw [swiptGammaInputPDF_def, TauCeti.Probability.gammaPDFReal_of_nonneg hu, swiptGammaRate_def,
    swiptMeanPower_def, Real.div_rpow hα.le hm, div_div, mul_comm ((p.lnaGain * friisRxPower p) ^ α)
      (Real.Gamma α)]

/-- Exact closed-form Gamma input density on strictly positive power $u > 0$. -/
theorem swiptGammaInputPDF_of_pos {p : SwiptParams} (hp : p.Pos) {α u : ℝ}
    (hα : 0 < α) (hu : 0 < u) :
    swiptGammaInputPDF p α u =
      α ^ α / (Real.Gamma α * (p.lnaGain * friisRxPower p) ^ α) * u ^ (α - 1) *
        Real.exp (-(α / (p.lnaGain * friisRxPower p) * u)) :=
  swiptGammaInputPDF_of_nonneg hp hα hu.le

/-- Representation of `swiptGammaInputLaw p α` as Lebesgue measure weighted by
`swiptGammaInputPDF p α`. -/
theorem swiptGammaInputLaw_eq_withDensity (p : SwiptParams) (α : ℝ) :
    swiptGammaInputLaw p α =
      volume.withDensity (fun u ↦ ENNReal.ofReal (swiptGammaInputPDF p α u)) := by
  rw [swiptGammaInputLaw_def, TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  rfl

/-- Representation of `swiptGammaInputLaw p α` via a density vanishing on `(-∞, 0]`, compatible
with `(0, ∞)` density-integral formulas. -/
theorem swiptGammaInputLaw_eq_withDensity_pos (p : SwiptParams) (α : ℝ) :
    swiptGammaInputLaw p α =
      volume.withDensity
        (fun u ↦ ENNReal.ofReal (if 0 < u then swiptGammaInputPDF p α u else 0)) := by
  rw [swiptGammaInputLaw_eq_withDensity]
  refine withDensity_congr_ae ?_
  have h0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    rw [ae_iff, show {u : ℝ | ¬ u ≠ 0} = {(0 : ℝ)} by ext u; simp]
    exact measure_singleton 0
  filter_upwards [h0] with u hu
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hneg.le), swiptGammaInputPDF_def]
    have hpdf : gammaPDFReal α (swiptGammaRate p α) u = 0 := by
      simp [gammaPDFReal, not_le.mpr hneg]
    rw [hpdf]
  · exact absurd rfl hu
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]

/-- Under `p.Pos` and `0 < α`, `swiptGammaInputLaw p α` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_swiptGammaInputLaw {p : SwiptParams} (hp : p.Pos) {α : ℝ}
    (hα : 0 < α) : IsProbabilityMeasure (swiptGammaInputLaw p α) := by
  rw [swiptGammaInputLaw_def]
  exact isProbabilityMeasure_gammaMeasure hα (swiptGammaRate_pos hp hα)

/-- Almost-everywhere strict positivity of draws from `swiptGammaInputLaw p α`. -/
theorem ae_pos_swiptGammaInputLaw (p : SwiptParams) (α : ℝ) :
    ∀ᵐ u ∂swiptGammaInputLaw p α, 0 < u := by
  rw [swiptGammaInputLaw_def]
  exact TauCeti.Probability.ae_pos_gammaMeasure α (swiptGammaRate p α)

/-- Exact first moment $\mathbb{E}[u] = G_{\mathrm{LNA}} P_r$ of `swiptGammaInputLaw p α` for every
shape parameter $\alpha > 0$. -/
theorem integral_id_swiptGammaInputLaw {p : SwiptParams} (hp : p.Pos) {α : ℝ} (hα : 0 < α) :
    ∫ u : ℝ, u ∂swiptGammaInputLaw p α = p.lnaGain * friisRxPower p := by
  have hm : swiptMeanPower p ≠ 0 := (swiptMeanPower_pos hp).ne'
  have hα0 : α ≠ 0 := hα.ne'
  rw [swiptGammaInputLaw_def,
    TauCeti.Probability.integral_id_gammaMeasure hα (swiptGammaRate_pos hp hα),
    swiptGammaRate_def]
  calc α / (α / swiptMeanPower p)
      = swiptMeanPower p := by field_simp
    _ = p.lnaGain * friisRxPower p := swiptMeanPower_def p

/-- Exact variance $\mathrm{Var}(u) = (G_{\mathrm{LNA}} P_r)^2 / \alpha$ of
`swiptGammaInputLaw p α` for $\alpha > 0$. -/
theorem variance_id_swiptGammaInputLaw {p : SwiptParams} (hp : p.Pos) {α : ℝ} (hα : 0 < α) :
    variance id (swiptGammaInputLaw p α) = (p.lnaGain * friisRxPower p) ^ 2 / α := by
  have hm : swiptMeanPower p ≠ 0 := (swiptMeanPower_pos hp).ne'
  have hα0 : α ≠ 0 := hα.ne'
  rw [swiptGammaInputLaw_def,
    TauCeti.Probability.variance_id_gammaMeasure hα (swiptGammaRate_pos hp hα),
    swiptGammaRate_def]
  calc α / (α / swiptMeanPower p) ^ 2
      = (swiptMeanPower p) ^ 2 / α := by field_simp
    _ = (p.lnaGain * friisRxPower p) ^ 2 / α := by rw [swiptMeanPower_def]

/-- Every Gamma power input law `swiptGammaInputLaw p α` with `0 < α` belongs to the mean-power
feasible set `swiptPowerInputSet p`. -/
theorem swiptGammaInputLaw_mem_powerInputSet {p : SwiptParams} (hp : p.Pos) {α : ℝ} (hα : 0 < α) :
    swiptGammaInputLaw p α ∈ swiptPowerInputSet p := by
  rw [mem_swiptPowerInputSet_iff]
  refine ⟨isProbabilityMeasure_swiptGammaInputLaw hp hα, ?_, ?_, ?_⟩
  · exact (ae_pos_swiptGammaInputLaw p α).mono fun _ hu ↦ hu.le
  · have _ : IsProbabilityMeasure (swiptGammaInputLaw p α) :=
      isProbabilityMeasure_swiptGammaInputLaw hp hα
    have hlp : MemLp id 2 (swiptGammaInputLaw p α) := by
      rw [swiptGammaInputLaw_def]
      exact TauCeti.Probability.memLp_id_gammaMeasure hα (swiptGammaRate_pos hp hα)
    exact hlp.integrable one_le_two
  · exact integral_id_swiptGammaInputLaw hp hα

/-! ### 2. Rayleigh and uniform comparison input laws of the same mean -/

/-- Exponential power input law `expMeasure (G_{\mathrm{LNA}} P_r)⁻¹` induced by a Rayleigh
amplitude envelope $\tilde{x}$ with second moment
$\mathbb{E}[\tilde{x}^2] = G_{\mathrm{LNA}} P_r$. -/
noncomputable def swiptRayleighPowerLaw (p : SwiptParams) : Measure ℝ :=
  expMeasure (swiptMeanPower p)⁻¹

/-- Definitional unfolding of `swiptRayleighPowerLaw`. -/
theorem swiptRayleighPowerLaw_def (p : SwiptParams) :
    swiptRayleighPowerLaw p = expMeasure (swiptMeanPower p)⁻¹ := by
  rfl

/-- The Rayleigh power input law coincides with the $\alpha = 1$ member of the Gamma input family
`swiptGammaInputLaw p 1`. -/
theorem swiptRayleighPowerLaw_eq_gamma_one (p : SwiptParams) :
    swiptRayleighPowerLaw p = swiptGammaInputLaw p 1 := by
  rw [swiptRayleighPowerLaw_def, swiptGammaInputLaw_def, swiptGammaRate_def, one_div]
  rfl

/-- Pushing a circularly symmetric complex Gaussian baseband signal
$\tilde{z} \sim \mathcal{CN}(0, G_{\mathrm{LNA}} P_r)$ forward by squared magnitude
$\tilde{z} \mapsto \|\tilde{z}\|^2$ yields `swiptRayleighPowerLaw p`. -/
theorem map_norm_sq_complexGaussian_eq_rayleighPowerLaw {p : SwiptParams} (hp : p.Pos) :
    (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (√(swiptMeanPower p) : ℂ) * z)).map
        (fun z : ℂ ↦ ‖z‖ ^ 2) =
      swiptRayleighPowerLaw p := by
  set c : ℝ := swiptMeanPower p
  have hc : 0 < c := swiptMeanPower_pos hp
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ (fun z : ℂ ↦ (√c : ℂ) * z) =
      (c * ·) ∘ (fun z : ℂ ↦ ‖z‖ ^ 2) := by
    funext z
    simp only [Function.comp_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg c), mul_pow, Real.sq_sqrt hc.le]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_norm_sq_stdComplexGaussianMeasure,
    TauCeti.Probability.expMeasure_map_const_mul hc, one_div, swiptRayleighPowerLaw_def]

/-- Rayleigh amplitude distribution on $[0, \infty)$ obtained as the norm of
$\tilde{z} \sim \mathcal{CN}(0, G_{\mathrm{LNA}} P_r)$. -/
noncomputable def swiptRayleighAmpLaw (p : SwiptParams) : Measure ℝ :=
  (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (√(swiptMeanPower p) : ℂ) * z)).map norm

/-- Definitional unfolding of `swiptRayleighAmpLaw`. -/
theorem swiptRayleighAmpLaw_def (p : SwiptParams) :
    swiptRayleighAmpLaw p =
      (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (√(swiptMeanPower p) : ℂ) * z)).map norm := by
  rfl

/-- Squaring a Rayleigh-distributed amplitude draw produces `swiptRayleighPowerLaw p`. -/
theorem map_sq_swiptRayleighAmpLaw {p : SwiptParams} (hp : p.Pos) :
    (swiptRayleighAmpLaw p).map (fun x : ℝ ↦ x ^ 2) = swiptRayleighPowerLaw p := by
  rw [swiptRayleighAmpLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  exact map_norm_sq_complexGaussian_eq_rayleighPowerLaw hp

/-- Admissibility of `swiptRayleighPowerLaw p` in the mean-power feasible set
`swiptPowerInputSet p`. -/
theorem swiptRayleighPowerLaw_mem_powerInputSet {p : SwiptParams} (hp : p.Pos) :
    swiptRayleighPowerLaw p ∈ swiptPowerInputSet p := by
  rw [swiptRayleighPowerLaw_eq_gamma_one]
  exact swiptGammaInputLaw_mem_powerInputSet hp zero_lt_one

/-- Admissibility of the Rayleigh amplitude law `swiptRayleighAmpLaw p` in
`swiptAmpInputSet p`. -/
theorem swiptRayleighAmpLaw_mem_ampInputSet {p : SwiptParams} (hp : p.Pos) :
    swiptRayleighAmpLaw p ∈ swiptAmpInputSet p := by
  have hpow := swiptRayleighPowerLaw_mem_powerInputSet hp
  rw [mem_swiptPowerInputSet_iff] at hpow
  rcases hpow with ⟨_, _, hint_pow, hmean_pow⟩
  have hmap := map_sq_swiptRayleighAmpLaw hp
  rw [mem_swiptAmpInputSet_iff]
  have hprob_z : IsProbabilityMeasure
      (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (√(swiptMeanPower p) : ℂ) * z)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hprob : IsProbabilityMeasure (swiptRayleighAmpLaw p) := by
    rw [swiptRayleighAmpLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine ⟨hprob, ?_, ?_, ?_⟩
  · rw [swiptRayleighAmpLaw_def, ae_map_iff (by fun_prop) measurableSet_Ici]
    exact ae_of_all _ norm_nonneg
  · have hint_id : Integrable id ((swiptRayleighAmpLaw p).map (fun x : ℝ ↦ x ^ 2)) :=
      hmap.symm ▸ hint_pow
    exact (integrable_map_measure measurable_id.aestronglyMeasurable (by fun_prop)).mp hint_id
  · calc ∫ x : ℝ, x ^ 2 ∂swiptRayleighAmpLaw p
        = ∫ u : ℝ, id u ∂((swiptRayleighAmpLaw p).map (fun x : ℝ ↦ x ^ 2)) := by
            rw [integral_map (by fun_prop) measurable_id.aestronglyMeasurable]
            rfl
      _ = ∫ u : ℝ, u ∂swiptRayleighPowerLaw p := by rw [hmap]; rfl
      _ = p.lnaGain * friisRxPower p := hmean_pow

/-- Uniform power input law on $(0, 2 G_{\mathrm{LNA}} P_r]$ having mean $G_{\mathrm{LNA}} P_r$. -/
noncomputable def swiptUniformPowerLaw (p : SwiptParams) : Measure ℝ :=
  TauCeti.Probability.uniformMeasure 0 (2 * swiptMeanPower p)

/-- Definitional unfolding of `swiptUniformPowerLaw`. -/
theorem swiptUniformPowerLaw_def (p : SwiptParams) :
    swiptUniformPowerLaw p = TauCeti.Probability.uniformMeasure 0 (2 * swiptMeanPower p) := by
  rfl

/-- Under `p.Pos`, `swiptUniformPowerLaw p` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_swiptUniformPowerLaw {p : SwiptParams} (hp : p.Pos) :
    IsProbabilityMeasure (swiptUniformPowerLaw p) := by
  rw [swiptUniformPowerLaw_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (mul_pos two_pos (swiptMeanPower_pos hp))

/-- Exact mean $\mathbb{E}[u] = G_{\mathrm{LNA}} P_r$ of `swiptUniformPowerLaw p`. -/
theorem integral_id_swiptUniformPowerLaw {p : SwiptParams} (hp : p.Pos) :
    ∫ u : ℝ, u ∂swiptUniformPowerLaw p = p.lnaGain * friisRxPower p := by
  have hb : 0 < 2 * swiptMeanPower p := mul_pos two_pos (swiptMeanPower_pos hp)
  rw [swiptUniformPowerLaw_def, TauCeti.Probability.integral_id_uniformMeasure hb,
    swiptMeanPower_def]
  ring

/-- Exact variance $\mathrm{Var}(u) = (G_{\mathrm{LNA}} P_r)^2 / 3$ of `swiptUniformPowerLaw p`. -/
theorem variance_id_swiptUniformPowerLaw {p : SwiptParams} (hp : p.Pos) :
    variance id (swiptUniformPowerLaw p) = (p.lnaGain * friisRxPower p) ^ 2 / 3 := by
  have hb : 0 < 2 * swiptMeanPower p := mul_pos two_pos (swiptMeanPower_pos hp)
  rw [swiptUniformPowerLaw_def, TauCeti.Probability.variance_id_uniformMeasure hb,
    swiptMeanPower_def]
  ring

/-- Admissibility of the same-mean uniform distribution `swiptUniformPowerLaw p` in
`swiptPowerInputSet p`. -/
theorem swiptUniformPowerLaw_mem_powerInputSet {p : SwiptParams} (hp : p.Pos) :
    swiptUniformPowerLaw p ∈ swiptPowerInputSet p := by
  rw [mem_swiptPowerInputSet_iff]
  refine ⟨isProbabilityMeasure_swiptUniformPowerLaw hp, ?_, ?_,
    integral_id_swiptUniformPowerLaw hp⟩
  · rw [swiptUniformPowerLaw_def]
    exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hu ↦ hu.1.le
  · rw [swiptUniformPowerLaw_def]
    exact TauCeti.Probability.integrable_uniformMeasure continuous_id.integrableOn_Ioc

/-! ### 3. Gamma-optimized channel-capacity lower bound and benchmark comparisons -/

/-- Mean-power-constrained channel capacity (in bits) for an arbitrary power-domain transition
kernel `κ : Kernel ℝ ℝ`. -/
noncomputable def constrainedCapacityBitsFor (p : SwiptParams) (κ : Kernel ℝ ℝ) : ℝ≥0∞ :=
  ⨆ (ν : Measure ℝ) (_ : ν ∈ swiptPowerInputSet p), channelMutualInfoBits ν κ

/-- Definitional unfolding of `constrainedCapacityBitsFor`. -/
theorem constrainedCapacityBitsFor_def (p : SwiptParams) (κ : Kernel ℝ ℝ) :
    constrainedCapacityBitsFor p κ =
      ⨆ (ν : Measure ℝ) (_ : ν ∈ swiptPowerInputSet p), channelMutualInfoBits ν κ := by
  rfl

/-- Shape-optimized Gamma channel-capacity lower bound (in bits) for an arbitrary transition kernel
`κ : Kernel ℝ ℝ`:
$\sup_{\alpha > 0} I_{\mathrm{bits}}(\mathrm{Gamma}(\alpha, \beta_\alpha), \kappa)$. -/
noncomputable def gammaCapacityLowerBoundBitsFor (p : SwiptParams) (κ : Kernel ℝ ℝ) : ℝ≥0∞ :=
  ⨆ (α : ℝ) (_ : 0 < α), channelMutualInfoBits (swiptGammaInputLaw p α) κ

/-- Definitional unfolding of `gammaCapacityLowerBoundBitsFor`. -/
theorem gammaCapacityLowerBoundBitsFor_def (p : SwiptParams) (κ : Kernel ℝ ℝ) :
    gammaCapacityLowerBoundBitsFor p κ =
      ⨆ (α : ℝ) (_ : 0 < α), channelMutualInfoBits (swiptGammaInputLaw p α) κ := by
  rfl

/-- Rayleigh-input mutual-information lower bound (in bits) for a transition kernel `κ`. -/
noncomputable def rayleighCapacityLowerBoundBitsFor (p : SwiptParams) (κ : Kernel ℝ ℝ) : ℝ≥0∞ :=
  channelMutualInfoBits (swiptRayleighPowerLaw p) κ

/-- Definitional unfolding of `rayleighCapacityLowerBoundBitsFor`. -/
theorem rayleighCapacityLowerBoundBitsFor_def (p : SwiptParams) (κ : Kernel ℝ ℝ) :
    rayleighCapacityLowerBoundBitsFor p κ =
      channelMutualInfoBits (swiptRayleighPowerLaw p) κ := by
  rfl

/-- Same-mean uniform-input mutual-information lower bound (in bits) for a transition kernel `κ`. -/
noncomputable def uniformCapacityLowerBoundBitsFor (p : SwiptParams) (κ : Kernel ℝ ℝ) : ℝ≥0∞ :=
  channelMutualInfoBits (swiptUniformPowerLaw p) κ

/-- Definitional unfolding of `uniformCapacityLowerBoundBitsFor`. -/
theorem uniformCapacityLowerBoundBitsFor_def (p : SwiptParams) (κ : Kernel ℝ ℝ) :
    uniformCapacityLowerBoundBitsFor p κ =
      channelMutualInfoBits (swiptUniformPowerLaw p) κ := by
  rfl

/-- Shape-optimized Gamma channel-capacity lower bound (in bits) for the 4th-order SWIPT integrated
receiver channel `swiptPowerKernel p`. -/
noncomputable def swiptGammaCapacityLowerBoundBits (p : SwiptParams) : ℝ≥0∞ :=
  gammaCapacityLowerBoundBitsFor p (swiptPowerKernel p)

/-- Definitional unfolding of `swiptGammaCapacityLowerBoundBits`. -/
theorem swiptGammaCapacityLowerBoundBits_def (p : SwiptParams) :
    swiptGammaCapacityLowerBoundBits p =
      gammaCapacityLowerBoundBitsFor p (swiptPowerKernel p) := by
  rfl

/-- Rayleigh-input channel-capacity lower bound (in bits) for `swiptPowerKernel p`. -/
noncomputable def swiptRayleighCapacityLowerBoundBits (p : SwiptParams) : ℝ≥0∞ :=
  rayleighCapacityLowerBoundBitsFor p (swiptPowerKernel p)

/-- Definitional unfolding of `swiptRayleighCapacityLowerBoundBits`. -/
theorem swiptRayleighCapacityLowerBoundBits_def (p : SwiptParams) :
    swiptRayleighCapacityLowerBoundBits p =
      rayleighCapacityLowerBoundBitsFor p (swiptPowerKernel p) := by
  rfl

/-- Same-mean uniform-input channel-capacity lower bound (in bits) for `swiptPowerKernel p`. -/
noncomputable def swiptUniformCapacityLowerBoundBits (p : SwiptParams) : ℝ≥0∞ :=
  uniformCapacityLowerBoundBitsFor p (swiptPowerKernel p)

/-- Definitional unfolding of `swiptUniformCapacityLowerBoundBits`. -/
theorem swiptUniformCapacityLowerBoundBits_def (p : SwiptParams) :
    swiptUniformCapacityLowerBoundBits p =
      uniformCapacityLowerBoundBitsFor p (swiptPowerKernel p) := by
  rfl

/-- Mean-power-constrained channel capacity (in bits) of the simplified 2nd-order diode baseline
channel `swiptSecondOrderPowerKernel p`. -/
noncomputable def swiptSecondOrderCapacityBits (p : SwiptParams) : ℝ≥0∞ :=
  constrainedCapacityBitsFor p (swiptSecondOrderPowerKernel p)

/-- Definitional unfolding of `swiptSecondOrderCapacityBits`. -/
theorem swiptSecondOrderCapacityBits_def (p : SwiptParams) :
    swiptSecondOrderCapacityBits p =
      constrainedCapacityBitsFor p (swiptSecondOrderPowerKernel p) := by
  rfl

/-- Gamma-optimized lower bound (in bits) for the simplified 2nd-order diode baseline channel
`swiptSecondOrderPowerKernel p`. -/
noncomputable def swiptSecondOrderGammaLowerBoundBits (p : SwiptParams) : ℝ≥0∞ :=
  gammaCapacityLowerBoundBitsFor p (swiptSecondOrderPowerKernel p)

/-- Definitional unfolding of `swiptSecondOrderGammaLowerBoundBits`. -/
theorem swiptSecondOrderGammaLowerBoundBits_def (p : SwiptParams) :
    swiptSecondOrderGammaLowerBoundBits p =
      gammaCapacityLowerBoundBitsFor p (swiptSecondOrderPowerKernel p) := by
  rfl

/-- `swiptChannelCapacityBits p` agrees with `constrainedCapacityBitsFor p (swiptPowerKernel p)`. -/
theorem swiptChannelCapacityBits_eq_constrained (p : SwiptParams) :
    swiptChannelCapacityBits p = constrainedCapacityBitsFor p (swiptPowerKernel p) := by
  rw [swiptChannelCapacityBits_def, constrainedCapacityBitsFor_def]

/-- For every shape `0 < α`, the mutual information achieved by `swiptGammaInputLaw p α` is bounded
above by `gammaCapacityLowerBoundBitsFor p κ`. -/
theorem channelMutualInfoBits_gamma_le_gammaLowerBound {α : ℝ} (hα : 0 < α) (p : SwiptParams)
    (κ : Kernel ℝ ℝ) :
    channelMutualInfoBits (swiptGammaInputLaw p α) κ ≤ gammaCapacityLowerBoundBitsFor p κ := by
  rw [gammaCapacityLowerBoundBitsFor_def]
  exact le_iSup₂ (f := fun α (_ : 0 < α) ↦ channelMutualInfoBits (swiptGammaInputLaw p α) κ) α hα

/-- Kernel-parametric Gamma capacity lower bound: for any transition kernel `κ : Kernel ℝ ℝ`,
optimizing mutual information over Gamma laws of mean $G_{\mathrm{LNA}} P_r$ lower-bounds the
mean-power-constrained capacity `constrainedCapacityBitsFor p κ`. -/
theorem gammaCapacityLowerBoundBitsFor_le_capacity {p : SwiptParams} (hp : p.Pos)
    (κ : Kernel ℝ ℝ) :
    gammaCapacityLowerBoundBitsFor p κ ≤ constrainedCapacityBitsFor p κ := by
  rw [gammaCapacityLowerBoundBitsFor_def, constrainedCapacityBitsFor_def]
  refine iSup₂_le fun α hα ↦ ?_
  exact le_iSup₂ (f := fun ν (_ : ν ∈ swiptPowerInputSet p) ↦ channelMutualInfoBits ν κ)
    (swiptGammaInputLaw p α) (swiptGammaInputLaw_mem_powerInputSet hp hα)

/-- Optimizing over Gamma shape $\alpha > 0$ dominates the Rayleigh power bound for every channel
kernel `κ`, since the Rayleigh power law is the $\alpha = 1$ Gamma law. -/
theorem rayleighCapacityLowerBoundBitsFor_le_gamma (p : SwiptParams) (κ : Kernel ℝ ℝ) :
    rayleighCapacityLowerBoundBitsFor p κ ≤ gammaCapacityLowerBoundBitsFor p κ := by
  rw [rayleighCapacityLowerBoundBitsFor_def, swiptRayleighPowerLaw_eq_gamma_one]
  exact channelMutualInfoBits_gamma_le_gammaLowerBound zero_lt_one p κ

/-- The Rayleigh power mutual-information bound is a valid lower bound on
`constrainedCapacityBitsFor p κ`. -/
theorem rayleighCapacityLowerBoundBitsFor_le_capacity {p : SwiptParams} (hp : p.Pos)
    (κ : Kernel ℝ ℝ) :
    rayleighCapacityLowerBoundBitsFor p κ ≤ constrainedCapacityBitsFor p κ :=
  (rayleighCapacityLowerBoundBitsFor_le_gamma p κ).trans
    (gammaCapacityLowerBoundBitsFor_le_capacity hp κ)

/-- The same-mean uniform power mutual-information bound is a valid lower bound on
`constrainedCapacityBitsFor p κ`. -/
theorem uniformCapacityLowerBoundBitsFor_le_capacity {p : SwiptParams} (hp : p.Pos)
    (κ : Kernel ℝ ℝ) :
    uniformCapacityLowerBoundBitsFor p κ ≤ constrainedCapacityBitsFor p κ := by
  rw [uniformCapacityLowerBoundBitsFor_def, constrainedCapacityBitsFor_def]
  exact le_iSup₂ (f := fun ν (_ : ν ∈ swiptPowerInputSet p) ↦ channelMutualInfoBits ν κ)
    (swiptUniformPowerLaw p) (swiptUniformPowerLaw_mem_powerInputSet hp)

/-- **Main SWIPT Gamma Capacity Lower Bound**: under `p.Pos`, the shape-optimized Gamma bound
`swiptGammaCapacityLowerBoundBits p` lower-bounds the exact 4th-order SWIPT channel capacity
`swiptChannelCapacityBits p`. -/
theorem swiptGammaCapacityLowerBoundBits_le_capacity {p : SwiptParams} (hp : p.Pos) :
    swiptGammaCapacityLowerBoundBits p ≤ swiptChannelCapacityBits p := by
  rw [swiptGammaCapacityLowerBoundBits_def, swiptChannelCapacityBits_eq_constrained]
  exact gammaCapacityLowerBoundBitsFor_le_capacity hp (swiptPowerKernel p)

/-- Under `p.Pos`, `swiptGammaCapacityLowerBoundBits p` lower-bounds the amplitude-domain SWIPT
channel capacity `swiptAmpCapacityBits p`. -/
theorem swiptGammaCapacityLowerBoundBits_le_ampCapacity {p : SwiptParams} (hp : p.Pos) :
    swiptGammaCapacityLowerBoundBits p ≤ swiptAmpCapacityBits p := by
  rw [swiptAmpCapacityBits_eq_power]
  exact swiptGammaCapacityLowerBoundBits_le_capacity hp

/-- Dominance of the shape-optimized SWIPT Gamma lower bound over the Rayleigh lower bound. -/
theorem swiptRayleighCapacityLowerBoundBits_le_gamma (p : SwiptParams) :
    swiptRayleighCapacityLowerBoundBits p ≤ swiptGammaCapacityLowerBoundBits p := by
  rw [swiptRayleighCapacityLowerBoundBits_def, swiptGammaCapacityLowerBoundBits_def]
  exact rayleighCapacityLowerBoundBitsFor_le_gamma p (swiptPowerKernel p)

/-- Equivalence between the amplitude-channel mutual information of `swiptRayleighAmpLaw p` and
`swiptRayleighCapacityLowerBoundBits p`. -/
theorem channelMutualInfoBits_rayleighAmpLaw_eq {p : SwiptParams} (hp : p.Pos) :
    channelMutualInfoBits (swiptRayleighAmpLaw p) (swiptAmpKernel p) =
      swiptRayleighCapacityLowerBoundBits p := by
  have hmem := swiptRayleighAmpLaw_mem_ampInputSet hp
  have hprob : IsProbabilityMeasure (swiptRayleighAmpLaw p) :=
    (mem_swiptAmpInputSet_iff p _ |>.mp hmem).1
  have hnn : ∀ᵐ x ∂swiptRayleighAmpLaw p, 0 ≤ x :=
    (mem_swiptAmpInputSet_iff p _ |>.mp hmem).2.1
  rw [swiptRayleighCapacityLowerBoundBits_def, rayleighCapacityLowerBoundBitsFor_def,
    channelMutualInfoBits_def, channelMutualInfoBits_def,
    channelMutualInfo_amp_eq_power p (swiptRayleighAmpLaw p) hnn, map_sq_swiptRayleighAmpLaw hp]

/-- The Rayleigh-input bound lower-bounds `swiptChannelCapacityBits p` under `p.Pos`. -/
theorem swiptRayleighCapacityLowerBoundBits_le_capacity {p : SwiptParams} (hp : p.Pos) :
    swiptRayleighCapacityLowerBoundBits p ≤ swiptChannelCapacityBits p :=
  (swiptRayleighCapacityLowerBoundBits_le_gamma p).trans
    (swiptGammaCapacityLowerBoundBits_le_capacity hp)

/-- The same-mean uniform-input bound lower-bounds `swiptChannelCapacityBits p` under `p.Pos`. -/
theorem swiptUniformCapacityLowerBoundBits_le_capacity {p : SwiptParams} (hp : p.Pos) :
    swiptUniformCapacityLowerBoundBits p ≤ swiptChannelCapacityBits p := by
  rw [swiptUniformCapacityLowerBoundBits_def, swiptChannelCapacityBits_eq_constrained]
  exact uniformCapacityLowerBoundBitsFor_le_capacity hp (swiptPowerKernel p)

/-- The Gamma-optimized lower bound for the 2nd-order diode baseline lower-bounds the 2nd-order
channel capacity `swiptSecondOrderCapacityBits p`. -/
theorem swiptSecondOrderGammaLowerBoundBits_le_secondOrderCapacity {p : SwiptParams} (hp : p.Pos) :
    swiptSecondOrderGammaLowerBoundBits p ≤ swiptSecondOrderCapacityBits p := by
  rw [swiptSecondOrderGammaLowerBoundBits_def, swiptSecondOrderCapacityBits_def]
  exact gammaCapacityLowerBoundBitsFor_le_capacity hp (swiptSecondOrderPowerKernel p)

/-! ### 4. Strict positivity on non-constant continuous-CDF channels -/

private lemma gammaMeasure_Ioo_ne_zero {α r a b : ℝ} (hα : 0 < α) (hr : 0 < r)
    (ha : 0 < a) (hab : a < b) :
    gammaMeasure α r (Set.Ioo a b) ≠ 0 := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ measurableSet_Ioo]
  intro hzero
  have hae : ∀ᵐ u ∂volume.restrict (Set.Ioo a b),
      ENNReal.ofReal (gammaPDFReal α r u) = 0 :=
    (lintegral_eq_zero_iff (measurable_gammaPDFReal α r).ennreal_ofReal).mp hzero
  have hmem : ∀ᵐ u ∂volume.restrict (Set.Ioo a b), u ∈ Set.Ioo a b :=
    ae_restrict_mem measurableSet_Ioo
  have hfalse : ∀ᵐ _ : ℝ ∂volume.restrict (Set.Ioo a b), False := by
    filter_upwards [hae, hmem] with u hu0 huab
    have hpos : 0 < ENNReal.ofReal (gammaPDFReal α r u) :=
      ENNReal.ofReal_pos.mpr (gammaPDFReal_pos hα hr (ha.trans huab.1))
    exact hpos.ne' hu0
  have hvol_zero : volume (Set.Ioo a b) = 0 := by
    have h1 : (volume.restrict (Set.Ioo a b)) Set.univ = 0 := by
      simpa using (ae_iff.mp hfalse)
    simpa [Measure.restrict_apply_univ] using h1
  rw [Real.volume_Ioo] at hvol_zero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol_zero

/-- Strict positivity of the Gamma mutual information (in bits) on any Markov channel `κ` whose
conditional CDF at some threshold `y` is continuous on `(0, ∞)` and takes distinct values at two
positive input powers `u₁, u₂ > 0`. -/
theorem channelMutualInfoBits_gamma_pos_of_cdf_ne {p : SwiptParams} (hp : p.Pos)
    {α : ℝ} (hα : 0 < α) {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    {y u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hcont : ContinuousOn (fun u ↦ cdf (κ u) y) (Set.Ioi 0))
    (hne : cdf (κ u₁) y ≠ cdf (κ u₂) y) :
    0 < channelMutualInfoBits (swiptGammaInputLaw p α) κ := by
  let μ : Measure ℝ := swiptGammaInputLaw p α
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_swiptGammaInputLaw hp hα
  rw [channelMutualInfoBits_def, ENNReal.div_pos_iff]
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  intro hmi_zero
  have hae : ∀ᵐ u ∂μ, κ u = κ ∘ₘ μ :=
    (channelMutualInfo_eq_zero_iff_ae_eq (μ := μ) (κ := κ)).mp hmi_zero
  let c : ℝ := cdf (κ ∘ₘ μ) y
  have hex : ∃ u₀ > 0, cdf (κ u₀) y ≠ c := by
    by_cases h1 : cdf (κ u₁) y = c
    · exact ⟨u₂, hu₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · exact ⟨u₁, hu₁, h1⟩
  rcases hex with ⟨u₀, hu₀, hfu₀⟩
  have hca : ContinuousAt (fun u ↦ cdf (κ u) y) u₀ :=
    (hcont u₀ hu₀).continuousAt (isOpen_Ioi.mem_nhds hu₀)
  have hnhds : {u : ℝ | cdf (κ u) y ≠ c} ∈ 𝓝 u₀ :=
    hca.preimage_mem_nhds (isOpen_ne.mem_nhds hfu₀)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ, hball⟩
  let a : ℝ := max (u₀ / 2) (u₀ - δ)
  let b : ℝ := u₀ + δ
  have ha_pos : 0 < a := lt_max_of_lt_left (half_pos hu₀)
  have hab : a < b := max_lt (by linarith) (by linarith)
  have hsub : Set.Ioo a b ⊆ {u : ℝ | κ u ≠ κ ∘ₘ μ} := by
    intro u hu
    have hmem_ball : u ∈ Metric.ball u₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (u₀ / 2) (u₀ - δ), hu.1], by linarith [hu.2]⟩
    have hcdf_ne : cdf (κ u) y ≠ c := hball hmem_ball
    intro hker_eq
    exact hcdf_ne (congrArg (fun ν ↦ cdf ν y) hker_eq)
  have hnull : μ (Set.Ioo a b) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  exact gammaMeasure_Ioo_ne_zero hα (swiptGammaRate_pos hp hα) ha_pos hab hnull

/-- Under the hypotheses of `channelMutualInfoBits_gamma_pos_of_cdf_ne`, the shape-optimized Gamma
lower bound `gammaCapacityLowerBoundBitsFor p κ` is strictly positive. -/
theorem gammaCapacityLowerBoundBitsFor_pos_of_cdf_ne {p : SwiptParams} (hp : p.Pos)
    {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    {y u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hcont : ContinuousOn (fun u ↦ cdf (κ u) y) (Set.Ioi 0))
    (hne : cdf (κ u₁) y ≠ cdf (κ u₂) y) :
    0 < gammaCapacityLowerBoundBitsFor p κ :=
  (channelMutualInfoBits_gamma_pos_of_cdf_ne hp zero_lt_one hu₁ hu₂ hcont hne).trans_le
    (channelMutualInfoBits_gamma_le_gammaLowerBound zero_lt_one p κ)

/-- Under the hypotheses of `channelMutualInfoBits_gamma_pos_of_cdf_ne`, the constrained capacity
`constrainedCapacityBitsFor p κ` is strictly positive. -/
theorem constrainedCapacityBitsFor_pos_of_cdf_ne {p : SwiptParams} (hp : p.Pos)
    {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    {y u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hcont : ContinuousOn (fun u ↦ cdf (κ u) y) (Set.Ioi 0))
    (hne : cdf (κ u₁) y ≠ cdf (κ u₂) y) :
    0 < constrainedCapacityBitsFor p κ :=
  (gammaCapacityLowerBoundBitsFor_pos_of_cdf_ne hp hu₁ hu₂ hcont hne).trans_le
    (gammaCapacityLowerBoundBitsFor_le_capacity hp κ)

end Papers.arxiv_2604_18986
