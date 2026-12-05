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

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.Prod
public import Papers.arxiv_2604_18986.SystemModel

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Density

/-!
# SWIPT Nonlinear Channel Model, Capacity Equivalence, and Mutual Information (arXiv:2604.18986v1)

This module formalizes the physical noise laws, Markov transition kernels, amplitude-to-power
data-processing capacity equivalence (Eq. (6)), and continuous density mutual-information integral
representation (Eq. (7)) of Sections II–III of *A Tight Channel-Capacity Lower Bound for the
Simultaneous Wireless Information and Power Transfer Integrated Receiver* (`arXiv:2604.18986v1`,
Ntontin & Chatzinotas, 2026).

## Main declarations

* `Papers.arxiv_2604_18986.antennaThermalNoiseLaw`,
  `Papers.arxiv_2604_18986.thermalNoiseLaw`, `Papers.arxiv_2604_18986.rectifierNoiseLaw`,
  `Papers.arxiv_2604_18986.swiptNoiseLaw`,
  `Papers.arxiv_2604_18986.thermalNoiseLaw_eq_map_antenna`,
  `Papers.arxiv_2604_18986.integral_norm_sq_antennaThermalNoiseLaw`,
  `Papers.arxiv_2604_18986.integral_norm_sq_thermalNoiseLaw`,
  `Papers.arxiv_2604_18986.map_re_im_thermalNoiseLaw`: antenna thermal noise
  $n_{\mathrm{th}} \sim \mathcal{CN}(0, P_{\mathrm{th}})$, LNA-amplified noise
  $\tilde{n}_{\mathrm{th}} = \sqrt{G_{\mathrm{LNA}}}\, n_{\mathrm{th}}$, rectifier additive noise
  $n_{\mathrm{rec}} \sim \mathcal{N}(0, P_{\mathrm{rec}})$, and joint product noise law.
* `Papers.arxiv_2604_18986.swiptAmpKernel`, `Papers.arxiv_2604_18986.swiptPowerKernel`,
  `Papers.arxiv_2604_18986.swiptSecondOrderPowerKernel`,
  `Papers.arxiv_2604_18986.swiptPowerKernel_sq_eq_ampKernel`,
  `Papers.arxiv_2604_18986.swiptPowerKernel_eq_map_conv`: physical Markov channel kernels in
  amplitude $\tilde{x}$ and power $u = \tilde{x}^2$, plus additive Gaussian convolution structure.
* `Papers.arxiv_2604_18986.swiptAmpInputSet`, `Papers.arxiv_2604_18986.swiptPowerInputSet`,
  `Papers.arxiv_2604_18986.channelMutualInfoBits`,
  `Papers.arxiv_2604_18986.swiptAmpCapacityBits`,
  `Papers.arxiv_2604_18986.swiptChannelCapacityBits`,
  `Papers.arxiv_2604_18986.channelMutualInfo_amp_eq_power`,
  `Papers.arxiv_2604_18986.swiptAmpCapacityBits_eq_power`,
  `Papers.arxiv_2604_18986.swiptPowerInputSet_nonempty`: Eq. (6) invariance under
  $u = \tilde{x}^2$ for $\tilde{x} \ge 0$ and mean-power-constrained capacity equivalence.
* `Papers.arxiv_2604_18986.comp_withDensity_eq_withDensity`,
  `Papers.arxiv_2604_18986.toReal_channelMutualInfo_eq_doubleIntegral`,
  `Papers.arxiv_2604_18986.toReal_channelMutualInfoBits_eq_doubleIntegral`: Eq. (7) density
  integral representation of channel mutual information in nats and bits.

## Source correspondence

* Compiled source `WPTCE_2026_Submission_without_ACK.tex`
  (`arXiv:2604.18986v1`), Section II (noise distributions) and Section III (Eqs. (6)–(7)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_18986

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Thermal and rectifier noise measures -/

/-- Antenna thermal noise law $n_{\mathrm{th}} \sim \mathcal{CN}(0, P_{\mathrm{th}})$ obtained
by scaling `stdComplexGaussianMeasure` by $\sqrt{P_{\mathrm{th}}}$. -/
noncomputable def antennaThermalNoiseLaw (p : SwiptParams) : Measure ℂ :=
  stdComplexGaussianMeasure.map (fun z : ℂ ↦ (√(thermalNoisePower p) : ℂ) * z)

/-- Definitional unfolding of `antennaThermalNoiseLaw`. -/
theorem antennaThermalNoiseLaw_def (p : SwiptParams) :
    antennaThermalNoiseLaw p =
      stdComplexGaussianMeasure.map (fun z : ℂ ↦ (√(thermalNoisePower p) : ℂ) * z) := by
  rfl

/-- `antennaThermalNoiseLaw p` is a Borel probability measure on `ℂ`. -/
instance instIsProbabilityMeasureAntennaThermalNoiseLaw (p : SwiptParams) :
    IsProbabilityMeasure (antennaThermalNoiseLaw p) := by
  rw [antennaThermalNoiseLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- LNA-amplified thermal noise law
$\tilde{n}_{\mathrm{th}} \sim \mathcal{CN}(0, G_{\mathrm{LNA}} P_{\mathrm{th}})$. -/
noncomputable def thermalNoiseLaw (p : SwiptParams) : Measure ℂ :=
  stdComplexGaussianMeasure.map
    (fun z : ℂ ↦ (√(p.lnaGain * thermalNoisePower p) : ℂ) * z)

/-- Definitional unfolding of `thermalNoiseLaw`. -/
theorem thermalNoiseLaw_def (p : SwiptParams) :
    thermalNoiseLaw p =
      stdComplexGaussianMeasure.map
        (fun z : ℂ ↦ (√(p.lnaGain * thermalNoisePower p) : ℂ) * z) := by
  rfl

/-- `thermalNoiseLaw p` is a Borel probability measure on `ℂ`. -/
instance instIsProbabilityMeasureThermalNoiseLaw (p : SwiptParams) :
    IsProbabilityMeasure (thermalNoiseLaw p) := by
  rw [thermalNoiseLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Rectifier additive real Gaussian noise law
$n_{\mathrm{rec}} \sim \mathcal{N}(0, P_{\mathrm{rec}})$. -/
noncomputable def rectifierNoiseLaw (p : SwiptParams) : Measure ℝ :=
  gaussianReal 0 p.recNoiseVar.toNNReal

/-- Definitional unfolding of `rectifierNoiseLaw`. -/
theorem rectifierNoiseLaw_def (p : SwiptParams) :
    rectifierNoiseLaw p = gaussianReal 0 p.recNoiseVar.toNNReal := by
  rfl

/-- `rectifierNoiseLaw p` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureRectifierNoiseLaw (p : SwiptParams) :
    IsProbabilityMeasure (rectifierNoiseLaw p) := by
  rw [rectifierNoiseLaw_def]
  infer_instance

/-- Joint noise law of independent $(\tilde{n}_{\mathrm{th}}, n_{\mathrm{rec}})$ on `ℂ × ℝ`. -/
noncomputable def swiptNoiseLaw (p : SwiptParams) : Measure (ℂ × ℝ) :=
  (thermalNoiseLaw p).prod (rectifierNoiseLaw p)

/-- Definitional unfolding of `swiptNoiseLaw`. -/
theorem swiptNoiseLaw_def (p : SwiptParams) :
    swiptNoiseLaw p = (thermalNoiseLaw p).prod (rectifierNoiseLaw p) := by
  rfl

/-- `swiptNoiseLaw p` is a Borel probability measure on `ℂ × ℝ`. -/
instance instIsProbabilityMeasureSwiptNoiseLaw (p : SwiptParams) :
    IsProbabilityMeasure (swiptNoiseLaw p) := by
  rw [swiptNoiseLaw_def]
  infer_instance

/-- LNA amplification identity
$\tilde{n}_{\mathrm{th}} = \sqrt{G_{\mathrm{LNA}}}\, n_{\mathrm{th}}$ at the level of
probability laws. -/
theorem thermalNoiseLaw_eq_map_antenna {p : SwiptParams} (hg : 0 ≤ p.lnaGain)
    (_hth : 0 ≤ thermalNoisePower p) :
    thermalNoiseLaw p = (antennaThermalNoiseLaw p).map (fun z : ℂ ↦ (√p.lnaGain : ℂ) * z) := by
  rw [thermalNoiseLaw_def, antennaThermalNoiseLaw_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply, ← mul_assoc, ← Complex.ofReal_mul, Real.sqrt_mul hg]

private lemma integral_norm_sq_scaledStdComplexGaussian {c : ℝ} (hc : 0 ≤ c) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂(stdComplexGaussianMeasure.map (fun z : ℂ ↦ (√c : ℂ) * z)) = c := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  have hfn : (fun z : ℂ ↦ ‖(√c : ℂ) * z‖ ^ 2) = fun z : ℂ ↦ c * ‖z‖ ^ 2 := by
    funext z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c), mul_pow,
      Real.sq_sqrt hc]
  rw [hfn, integral_const_mul, integral_norm_sq_stdComplexGaussianMeasure, mul_one]

/-- Expected antenna thermal noise power $\mathbb{E}[|n_{\mathrm{th}}|^2] = P_{\mathrm{th}}$. -/
theorem integral_norm_sq_antennaThermalNoiseLaw {p : SwiptParams} (hp : p.Pos) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂antennaThermalNoiseLaw p = thermalNoisePower p := by
  rw [antennaThermalNoiseLaw_def]
  exact integral_norm_sq_scaledStdComplexGaussian (thermalNoisePower_pos hp).le

/-- Expected LNA-amplified thermal noise power
$\mathbb{E}[|\tilde{n}_{\mathrm{th}}|^2] = G_{\mathrm{LNA}} P_{\mathrm{th}}$. -/
theorem integral_norm_sq_thermalNoiseLaw {p : SwiptParams} (hp : p.Pos) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂thermalNoiseLaw p = p.lnaGain * thermalNoisePower p := by
  rw [thermalNoiseLaw_def]
  exact integral_norm_sq_scaledStdComplexGaussian
    (mul_nonneg hp.lnaGain.le (thermalNoisePower_pos hp).le)

/-- Real and imaginary parts of `thermalNoiseLaw p` are independent real Gaussians with mean `0`
and variance `(p.lnaGain * thermalNoisePower p / 2).toNNReal`. -/
theorem map_re_im_thermalNoiseLaw (p : SwiptParams) :
    (thermalNoiseLaw p).map (fun z : ℂ ↦ (z.re, z.im)) =
      (gaussianReal 0 ((p.lnaGain * thermalNoisePower p / 2).toNNReal)).prod
        (gaussianReal 0 ((p.lnaGain * thermalNoisePower p / 2).toNNReal)) := by
  set c : ℝ := √(p.lnaGain * thermalNoisePower p)
  have hcomp : (fun z : ℂ ↦ (z.re, z.im)) ∘ (fun z : ℂ ↦ (c : ℂ) * z) =
      Prod.map (c * ·) (c * ·) ∘ (fun z : ℂ ↦ (z.re, z.im)) := by
    funext z
    simp [Function.comp_apply, Complex.mul_re, Complex.mul_im]
  rw [thermalNoiseLaw_def]
  change (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (c : ℂ) * z)).map
      (fun z : ℂ ↦ (z.re, z.im)) = _
  rw [Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop), map_re_im_stdComplexGaussianMeasure,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, mul_zero]
  have hvar : NNReal.mk (c ^ 2) (sq_nonneg c) * (2⁻¹ : ℝ≥0) =
      (p.lnaGain * thermalNoisePower p / 2).toNNReal := by
    apply NNReal.coe_injective
    push_cast
    rw [Real.coe_toNNReal']
    by_cases h : 0 ≤ p.lnaGain * thermalNoisePower p
    · rw [max_eq_left (div_nonneg h zero_le_two), Real.sq_sqrt h, div_eq_mul_inv]
    · have hle : p.lnaGain * thermalNoisePower p ≤ 0 := le_of_not_ge h
      rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hle zero_le_two)]
      dsimp [c]
      rw [Real.sqrt_eq_zero_of_nonpos hle]
      norm_num
  rw [hvar]

/-! ### 2. Physical Markov channel kernels -/

/-- Fourth-order SWIPT rectifier Markov kernel in the received baseband amplitude $\tilde{x}$:
maps $\tilde{x} \in \mathbb{R}$ to the law of
$k_2 |\tilde{x} + \tilde{n}_{\mathrm{th}}|^2 + k_4 |\tilde{x} + \tilde{n}_{\mathrm{th}}|^4 +
n_{\mathrm{rec}}$. -/
noncomputable def swiptAmpKernel (p : SwiptParams) : Kernel ℝ ℝ :=
  ((Kernel.id : Kernel ℝ ℝ) ×ₖ Kernel.const ℝ (swiptNoiseLaw p)).map
    (fun z : ℝ × ℂ × ℝ ↦ rectifierBaseband4 p (z.1 : ℂ) z.2.1 z.2.2)

/-- Definitional unfolding of `swiptAmpKernel`. -/
theorem swiptAmpKernel_def (p : SwiptParams) :
    swiptAmpKernel p =
      ((Kernel.id : Kernel ℝ ℝ) ×ₖ Kernel.const ℝ (swiptNoiseLaw p)).map
        (fun z : ℝ × ℂ × ℝ ↦ rectifierBaseband4 p (z.1 : ℂ) z.2.1 z.2.2) := by
  rfl

private lemma measurable_rectifierBaseband4_amp (p : SwiptParams) :
    Measurable (fun z : ℝ × ℂ × ℝ ↦ rectifierBaseband4 p (z.1 : ℂ) z.2.1 z.2.2) := by
  simp_rw [rectifierBaseband4_def]
  fun_prop

/-- `swiptAmpKernel p` is a Markov kernel. -/
instance instIsMarkovKernelSwiptAmpKernel (p : SwiptParams) :
    IsMarkovKernel (swiptAmpKernel p) := by
  rw [swiptAmpKernel_def]
  have _ : IsMarkovKernel ((Kernel.id : Kernel ℝ ℝ) ×ₖ Kernel.const ℝ (swiptNoiseLaw p)) :=
    Kernel.IsMarkovKernel.prod Kernel.id (Kernel.const ℝ (swiptNoiseLaw p))
  exact Kernel.IsMarkovKernel.map _ (measurable_rectifierBaseband4_amp p)

/-- Pointwise evaluation of `swiptAmpKernel p` at amplitude `x : ℝ`. -/
@[simp]
theorem swiptAmpKernel_apply (p : SwiptParams) (x : ℝ) :
    swiptAmpKernel p x =
      (swiptNoiseLaw p).map (fun ω : ℂ × ℝ ↦ rectifierBaseband4 p (x : ℂ) ω.1 ω.2) := by
  rw [swiptAmpKernel_def, Kernel.map_apply _ (measurable_rectifierBaseband4_amp p),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_rectifierBaseband4_amp p) (by fun_prop)]
  rfl

/-- Fourth-order SWIPT rectifier Markov kernel in the received power variable $u = \tilde{x}^2$
(realized at amplitude $\sqrt{u}$). -/
noncomputable def swiptPowerKernel (p : SwiptParams) : Kernel ℝ ℝ :=
  ((Kernel.id : Kernel ℝ ℝ) ×ₖ Kernel.const ℝ (swiptNoiseLaw p)).map
    (fun z : ℝ × ℂ × ℝ ↦ rectifierBaseband4 p (√z.1 : ℂ) z.2.1 z.2.2)

/-- Definitional unfolding of `swiptPowerKernel`. -/
theorem swiptPowerKernel_def (p : SwiptParams) :
    swiptPowerKernel p =
      ((Kernel.id : Kernel ℝ ℝ) ×ₖ Kernel.const ℝ (swiptNoiseLaw p)).map
        (fun z : ℝ × ℂ × ℝ ↦ rectifierBaseband4 p (√z.1 : ℂ) z.2.1 z.2.2) := by
  rfl

private lemma measurable_rectifierBaseband4_power (p : SwiptParams) :
    Measurable (fun z : ℝ × ℂ × ℝ ↦ rectifierBaseband4 p (√z.1 : ℂ) z.2.1 z.2.2) := by
  simp_rw [rectifierBaseband4_def]
  fun_prop

/-- `swiptPowerKernel p` is a Markov kernel. -/
instance instIsMarkovKernelSwiptPowerKernel (p : SwiptParams) :
    IsMarkovKernel (swiptPowerKernel p) := by
  rw [swiptPowerKernel_def]
  have _ : IsMarkovKernel ((Kernel.id : Kernel ℝ ℝ) ×ₖ Kernel.const ℝ (swiptNoiseLaw p)) :=
    Kernel.IsMarkovKernel.prod Kernel.id (Kernel.const ℝ (swiptNoiseLaw p))
  exact Kernel.IsMarkovKernel.map _ (measurable_rectifierBaseband4_power p)

/-- Pointwise evaluation of `swiptPowerKernel p` at power `u : ℝ`. -/
@[simp]
theorem swiptPowerKernel_apply (p : SwiptParams) (u : ℝ) :
    swiptPowerKernel p u =
      (swiptNoiseLaw p).map (fun ω : ℂ × ℝ ↦ rectifierBaseband4 p (√u : ℂ) ω.1 ω.2) := by
  rw [swiptPowerKernel_def, Kernel.map_apply _ (measurable_rectifierBaseband4_power p),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_rectifierBaseband4_power p) (by fun_prop)]
  rfl

/-- Second-order baseline SWIPT rectifier Markov kernel in the received power variable $u$:
maps $u$ to the law of $k_2 |\sqrt{u} + \tilde{n}_{\mathrm{th}}|^2 + n_{\mathrm{rec}}$. -/
noncomputable def swiptSecondOrderPowerKernel (p : SwiptParams) : Kernel ℝ ℝ :=
  ((Kernel.id : Kernel ℝ ℝ) ×ₖ Kernel.const ℝ (swiptNoiseLaw p)).map
    (fun z : ℝ × ℂ × ℝ ↦ rectifierBaseband2 p (√z.1 : ℂ) z.2.1 z.2.2)

/-- Definitional unfolding of `swiptSecondOrderPowerKernel`. -/
theorem swiptSecondOrderPowerKernel_def (p : SwiptParams) :
    swiptSecondOrderPowerKernel p =
      ((Kernel.id : Kernel ℝ ℝ) ×ₖ Kernel.const ℝ (swiptNoiseLaw p)).map
        (fun z : ℝ × ℂ × ℝ ↦ rectifierBaseband2 p (√z.1 : ℂ) z.2.1 z.2.2) := by
  rfl

private lemma measurable_rectifierBaseband2_power (p : SwiptParams) :
    Measurable (fun z : ℝ × ℂ × ℝ ↦ rectifierBaseband2 p (√z.1 : ℂ) z.2.1 z.2.2) := by
  simp_rw [rectifierBaseband2_def]
  fun_prop

/-- `swiptSecondOrderPowerKernel p` is a Markov kernel. -/
instance instIsMarkovKernelSwiptSecondOrderPowerKernel (p : SwiptParams) :
    IsMarkovKernel (swiptSecondOrderPowerKernel p) := by
  rw [swiptSecondOrderPowerKernel_def]
  have _ : IsMarkovKernel ((Kernel.id : Kernel ℝ ℝ) ×ₖ Kernel.const ℝ (swiptNoiseLaw p)) :=
    Kernel.IsMarkovKernel.prod Kernel.id (Kernel.const ℝ (swiptNoiseLaw p))
  exact Kernel.IsMarkovKernel.map _ (measurable_rectifierBaseband2_power p)

/-- Pointwise evaluation of `swiptSecondOrderPowerKernel p` at power `u : ℝ`. -/
@[simp]
theorem swiptSecondOrderPowerKernel_apply (p : SwiptParams) (u : ℝ) :
    swiptSecondOrderPowerKernel p u =
      (swiptNoiseLaw p).map (fun ω : ℂ × ℝ ↦ rectifierBaseband2 p (√u : ℂ) ω.1 ω.2) := by
  rw [swiptSecondOrderPowerKernel_def, Kernel.map_apply _ (measurable_rectifierBaseband2_power p),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_rectifierBaseband2_power p) (by fun_prop)]
  rfl

/-- For nonnegative amplitude `0 ≤ x`, evaluating `swiptPowerKernel p` at `x ^ 2` agrees with
`swiptAmpKernel p x`. -/
theorem swiptPowerKernel_sq_eq_ampKernel (p : SwiptParams) {x : ℝ} (hx : 0 ≤ x) :
    swiptPowerKernel p (x ^ 2) = swiptAmpKernel p x := by
  rw [swiptPowerKernel_apply, swiptAmpKernel_apply, Real.sqrt_sq hx]

/-- Convolution decomposition of `swiptPowerKernel p u` into the nonlinear thermal-noise
signal law and the additive rectifier Gaussian noise `rectifierNoiseLaw p`. -/
theorem swiptPowerKernel_eq_map_conv (p : SwiptParams) (u : ℝ) :
    swiptPowerKernel p u =
      ((thermalNoiseLaw p).map
          (fun z ↦ k2 p * ‖(√u : ℂ) + z‖ ^ 2 + k4 p * ‖(√u : ℂ) + z‖ ^ 4)) ∗
        rectifierNoiseLaw p := by
  let f : ℂ → ℝ := fun z ↦ k2 p * ‖(√u : ℂ) + z‖ ^ 2 + k4 p * ‖(√u : ℂ) + z‖ ^ 4
  have hf : Measurable f := by fun_prop
  rw [swiptPowerKernel_apply, swiptNoiseLaw_def]
  change ((thermalNoiseLaw p).prod (rectifierNoiseLaw p)).map
      (fun ω : ℂ × ℝ ↦ rectifierBaseband4 p (√u : ℂ) ω.1 ω.2) =
    Measure.map (fun q : ℝ × ℝ ↦ q.1 + q.2)
      (((thermalNoiseLaw p).map f).prod (rectifierNoiseLaw p))
  rw [← Measure.map_id (μ := rectifierNoiseLaw p),
    Measure.map_prod_map (thermalNoiseLaw p) (rectifierNoiseLaw p) hf measurable_id,
    Measure.map_id, Measure.map_map (by fun_prop) (hf.prodMap measurable_id)]
  congr 1
  funext ω
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, rectifierBaseband4_def, f]

/-! ### 3. Data-processing equivalence and channel capacity -/

/-- Feasible amplitude input laws for the SWIPT integrated receiver channel: probability measures
on $\mathbb{R}$ supported on $[0, \infty)$ with finite second moment
$\mathbb{E}[\tilde{x}^2] = G_{\mathrm{LNA}} P_r$. -/
def swiptAmpInputSet (p : SwiptParams) : Set (Measure ℝ) :=
  {μ | IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧
    Integrable (fun x : ℝ ↦ x ^ 2) μ ∧ ∫ x : ℝ, x ^ 2 ∂μ = p.lnaGain * friisRxPower p}

/-- Definitional unfolding of `swiptAmpInputSet`. -/
theorem swiptAmpInputSet_def (p : SwiptParams) :
    swiptAmpInputSet p =
      {μ | IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧
        Integrable (fun x : ℝ ↦ x ^ 2) μ ∧ ∫ x : ℝ, x ^ 2 ∂μ = p.lnaGain * friisRxPower p} := by
  rfl

/-- Membership characterization for `swiptAmpInputSet p`. -/
@[simp]
theorem mem_swiptAmpInputSet_iff (p : SwiptParams) (μ : Measure ℝ) :
    μ ∈ swiptAmpInputSet p ↔
      IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧
        Integrable (fun x : ℝ ↦ x ^ 2) μ ∧ ∫ x : ℝ, x ^ 2 ∂μ = p.lnaGain * friisRxPower p := by
  rfl

/-- Feasible power input laws for the SWIPT integrated receiver channel: probability measures on
$\mathbb{R}$ supported on $[0, \infty)$ with finite mean
$\mathbb{E}[u] = G_{\mathrm{LNA}} P_r$. -/
def swiptPowerInputSet (p : SwiptParams) : Set (Measure ℝ) :=
  {ν | IsProbabilityMeasure ν ∧ (∀ᵐ u ∂ν, 0 ≤ u) ∧
    Integrable id ν ∧ ∫ u : ℝ, u ∂ν = p.lnaGain * friisRxPower p}

/-- Definitional unfolding of `swiptPowerInputSet`. -/
theorem swiptPowerInputSet_def (p : SwiptParams) :
    swiptPowerInputSet p =
      {ν | IsProbabilityMeasure ν ∧ (∀ᵐ u ∂ν, 0 ≤ u) ∧
        Integrable id ν ∧ ∫ u : ℝ, u ∂ν = p.lnaGain * friisRxPower p} := by
  rfl

/-- Membership characterization for `swiptPowerInputSet p`. -/
@[simp]
theorem mem_swiptPowerInputSet_iff (p : SwiptParams) (ν : Measure ℝ) :
    ν ∈ swiptPowerInputSet p ↔
      IsProbabilityMeasure ν ∧ (∀ᵐ u ∂ν, 0 ≤ u) ∧
        Integrable id ν ∧ ∫ u : ℝ, u ∂ν = p.lnaGain * friisRxPower p := by
  rfl

/-- Channel mutual information $I(\mu, \kappa)$ measured in bits per channel use:
$I_{\mathrm{bits}}(\mu, \kappa) = I(\mu, \kappa) / \ln 2$. -/
noncomputable def channelMutualInfoBits {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (κ : Kernel α β) : ℝ≥0∞ :=
  channelMutualInfo μ κ / ENNReal.ofReal (Real.log 2)

/-- Definitional unfolding of `channelMutualInfoBits`. -/
theorem channelMutualInfoBits_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (κ : Kernel α β) :
    channelMutualInfoBits μ κ = channelMutualInfo μ κ / ENNReal.ofReal (Real.log 2) := by
  rfl

/-- Channel capacity (in bits) maximized over admissible nonnegative amplitude distributions
`swiptAmpInputSet p`. -/
noncomputable def swiptAmpCapacityBits (p : SwiptParams) : ℝ≥0∞ :=
  ⨆ (μ : Measure ℝ) (_ : μ ∈ swiptAmpInputSet p), channelMutualInfoBits μ (swiptAmpKernel p)

/-- Definitional unfolding of `swiptAmpCapacityBits`. -/
theorem swiptAmpCapacityBits_def (p : SwiptParams) :
    swiptAmpCapacityBits p =
      ⨆ (μ : Measure ℝ) (_ : μ ∈ swiptAmpInputSet p),
        channelMutualInfoBits μ (swiptAmpKernel p) := by
  rfl

/-- Channel capacity (in bits) maximized over admissible nonnegative power distributions
`swiptPowerInputSet p`. -/
noncomputable def swiptChannelCapacityBits (p : SwiptParams) : ℝ≥0∞ :=
  ⨆ (ν : Measure ℝ) (_ : ν ∈ swiptPowerInputSet p), channelMutualInfoBits ν (swiptPowerKernel p)

/-- Definitional unfolding of `swiptChannelCapacityBits`. -/
theorem swiptChannelCapacityBits_def (p : SwiptParams) :
    swiptChannelCapacityBits p =
      ⨆ (ν : Measure ℝ) (_ : ν ∈ swiptPowerInputSet p),
        channelMutualInfoBits ν (swiptPowerKernel p) := by
  rfl

private lemma map_prodMap_sq_compProd (p : SwiptParams) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    (μ ⊗ₘ swiptAmpKernel p).map (Prod.map (· ^ 2) id) =
      μ.map (fun x : ℝ ↦ x ^ 2) ⊗ₘ swiptPowerKernel p := by
  have _ : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x ^ 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have hm_sq : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
  rw [Measure.map_apply (by fun_prop) (hs.prod ht),
    show Prod.map (fun x : ℝ ↦ x ^ 2) id ⁻¹' (s ×ˢ t) = ((· ^ 2) ⁻¹' s) ×ˢ t from rfl,
    Measure.compProd_apply_prod (hm_sq hs) ht,
    Measure.compProd_apply_prod hs ht, ← lintegral_indicator (hm_sq hs),
    ← lintegral_indicator hs,
    lintegral_map (Measurable.indicator (Kernel.measurable_coe (swiptPowerKernel p) ht) hs)
      hm_sq]
  classical
  refine lintegral_congr_ae ?_
  filter_upwards [hμ] with x hx
  rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage]
  split_ifs with hxs
  · exact (swiptPowerKernel_sq_eq_ampKernel p hx ▸ rfl :
      swiptAmpKernel p x t = swiptPowerKernel p (x ^ 2) t)
  · rfl

private lemma map_prodMap_sqrt_compProd (p : SwiptParams) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    (μ.map (fun x : ℝ ↦ x ^ 2) ⊗ₘ swiptPowerKernel p).map (Prod.map Real.sqrt id) =
      μ ⊗ₘ swiptAmpKernel p := by
  have _ : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x ^ 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply (by fun_prop) (hs.prod ht),
    show Prod.map Real.sqrt id ⁻¹' (s ×ˢ t) = (Real.sqrt ⁻¹' s) ×ˢ t from rfl,
    Measure.compProd_apply_prod (Real.continuous_sqrt.measurable hs) ht,
    Measure.compProd_apply_prod hs ht, ← lintegral_indicator (Real.continuous_sqrt.measurable hs),
    ← lintegral_indicator hs,
    lintegral_map
      (Measurable.indicator (Kernel.measurable_coe (swiptPowerKernel p) ht)
        (Real.continuous_sqrt.measurable hs))
      (by fun_prop)]
  classical
  refine lintegral_congr_ae ?_
  filter_upwards [hμ] with x hx
  rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, Real.sqrt_sq hx]
  split_ifs with hxs
  · rw [swiptPowerKernel_sq_eq_ampKernel p hx]
  · rfl

/-- Mutual-information invariance under the amplitude-to-power map $u = \tilde{x}^2$ for any
probability law supported on $\tilde{x} \ge 0$. -/
theorem channelMutualInfo_amp_eq_power (p : SwiptParams) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    channelMutualInfo μ (swiptAmpKernel p) =
      channelMutualInfo (μ.map (fun x : ℝ ↦ x ^ 2)) (swiptPowerKernel p) := by
  have _ : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ x ^ 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [channelMutualInfo_def, channelMutualInfo_def]
  refine le_antisymm ?_ ?_
  · calc mutualInfo (μ ⊗ₘ swiptAmpKernel p)
        = mutualInfo ((μ.map (fun x : ℝ ↦ x ^ 2) ⊗ₘ swiptPowerKernel p).map
            (Prod.map Real.sqrt id)) := by rw [map_prodMap_sqrt_compProd p μ hμ]
      _ ≤ mutualInfo (μ.map (fun x : ℝ ↦ x ^ 2) ⊗ₘ swiptPowerKernel p) :=
            mutualInfo_map_prodMap_le _ Real.continuous_sqrt.measurable measurable_id
  · calc mutualInfo (μ.map (fun x : ℝ ↦ x ^ 2) ⊗ₘ swiptPowerKernel p)
        = mutualInfo ((μ ⊗ₘ swiptAmpKernel p).map (Prod.map (· ^ 2) id)) := by
            rw [map_prodMap_sq_compProd p μ hμ]
      _ ≤ mutualInfo (μ ⊗ₘ swiptAmpKernel p) :=
            mutualInfo_map_prodMap_le _ (by fun_prop) measurable_id

/-- Pushing an admissible amplitude law forward by $x \mapsto x^2$ yields an admissible power law
in `swiptPowerInputSet p`. -/
theorem mem_swiptPowerInputSet_map_sq {p : SwiptParams} {μ : Measure ℝ}
    (hμ : μ ∈ swiptAmpInputSet p) :
    μ.map (fun x : ℝ ↦ x ^ 2) ∈ swiptPowerInputSet p := by
  rw [mem_swiptAmpInputSet_iff] at hμ
  rcases hμ with ⟨hprob, _, hint, hmean⟩
  rw [mem_swiptPowerInputSet_iff]
  refine ⟨(Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance, ?_, ?_, ?_⟩
  · rw [ae_map_iff (by fun_prop) measurableSet_Ici]
    exact ae_of_all _ fun x ↦ sq_nonneg x
  · exact (integrable_map_measure (measurable_id.aestronglyMeasurable) (by fun_prop)).mpr hint
  · change ∫ u : ℝ, id u ∂(μ.map (fun x : ℝ ↦ x ^ 2)) = p.lnaGain * friisRxPower p
    rw [integral_map (by fun_prop) measurable_id.aestronglyMeasurable]
    exact hmean

/-- Pushing an admissible power law forward by $u \mapsto \sqrt{u}$ yields an admissible amplitude
law in `swiptAmpInputSet p`. -/
theorem mem_swiptAmpInputSet_map_sqrt {p : SwiptParams} {ν : Measure ℝ}
    (hν : ν ∈ swiptPowerInputSet p) :
    ν.map Real.sqrt ∈ swiptAmpInputSet p := by
  rw [mem_swiptPowerInputSet_iff] at hν
  rcases hν with ⟨hprob, hnonneg, hint, hmean⟩
  rw [mem_swiptAmpInputSet_iff]
  have hsq : Integrable (fun u : ℝ ↦ (√u) ^ 2) ν := by
    refine hint.congr ?_
    filter_upwards [hnonneg] with u hu
    exact (Real.sq_sqrt hu).symm
  refine ⟨(Measure.isProbabilityMeasure_map_iff
    Real.continuous_sqrt.measurable.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [ae_map_iff Real.continuous_sqrt.measurable.aemeasurable measurableSet_Ici]
    exact ae_of_all _ fun u ↦ Real.sqrt_nonneg u
  · exact (integrable_map_measure (by fun_prop)
      Real.continuous_sqrt.measurable.aemeasurable).mpr hsq
  · rw [integral_map Real.continuous_sqrt.measurable.aemeasurable (by fun_prop)]
    calc ∫ u : ℝ, (√u) ^ 2 ∂ν
        = ∫ u : ℝ, id u ∂ν := by
            refine integral_congr_ae ?_
            filter_upwards [hnonneg] with u hu
            exact Real.sq_sqrt hu
      _ = p.lnaGain * friisRxPower p := hmean

/-- Channel capacity of the 4th-order SWIPT integrated receiver over nonnegative amplitude laws
equals the capacity over nonnegative power laws with mean $G_{\mathrm{LNA}} P_r$. -/
theorem swiptAmpCapacityBits_eq_power (p : SwiptParams) :
    swiptAmpCapacityBits p = swiptChannelCapacityBits p := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun μ hμ ↦ ?_
    have hprob : IsProbabilityMeasure μ := (mem_swiptAmpInputSet_iff p μ |>.mp hμ).1
    have hnn : ∀ᵐ x ∂μ, 0 ≤ x := (mem_swiptAmpInputSet_iff p μ |>.mp hμ).2.1
    rw [channelMutualInfoBits_def, channelMutualInfo_amp_eq_power p μ hnn,
      ← channelMutualInfoBits_def]
    exact le_iSup₂ (f := fun ν (_ : ν ∈ swiptPowerInputSet p) ↦
      channelMutualInfoBits ν (swiptPowerKernel p))
      (μ.map (fun x : ℝ ↦ x ^ 2)) (mem_swiptPowerInputSet_map_sq hμ)
  · refine iSup₂_le fun ν hν ↦ ?_
    have hprob : IsProbabilityMeasure ν := (mem_swiptPowerInputSet_iff p ν |>.mp hν).1
    have hnn : ∀ᵐ u ∂ν, 0 ≤ u := (mem_swiptPowerInputSet_iff p ν |>.mp hν).2.1
    have hμ_mem : ν.map Real.sqrt ∈ swiptAmpInputSet p := mem_swiptAmpInputSet_map_sqrt hν
    have hμ_prob : IsProbabilityMeasure (ν.map Real.sqrt) :=
      (mem_swiptAmpInputSet_iff p _ |>.mp hμ_mem).1
    have hμ_nn : ∀ᵐ x ∂(ν.map Real.sqrt), 0 ≤ x :=
      (mem_swiptAmpInputSet_iff p _ |>.mp hμ_mem).2.1
    have hmap_back : (ν.map Real.sqrt).map (fun x : ℝ ↦ x ^ 2) = ν := by
      rw [Measure.map_map (by fun_prop) Real.continuous_sqrt.measurable]
      calc ν.map (fun u : ℝ ↦ (√u) ^ 2)
          = ν.map id := by
              refine Measure.map_congr ?_
              filter_upwards [hnn] with u hu
              exact Real.sq_sqrt hu
        _ = ν := Measure.map_id
    have hmi : channelMutualInfoBits ν (swiptPowerKernel p) =
        channelMutualInfoBits (ν.map Real.sqrt) (swiptAmpKernel p) := by
      rw [channelMutualInfoBits_def, channelMutualInfoBits_def]
      nth_rw 1 [← hmap_back]
      rw [← channelMutualInfo_amp_eq_power p (ν.map Real.sqrt) hμ_nn]
    rw [hmi]
    exact le_iSup₂ (f := fun μ (_ : μ ∈ swiptAmpInputSet p) ↦
      channelMutualInfoBits μ (swiptAmpKernel p)) (ν.map Real.sqrt) hμ_mem

/-- Under `p.Pos`, the power-domain feasible set `swiptPowerInputSet p` is nonempty (witnessed by
the Dirac point mass at `p.lnaGain * friisRxPower p`). -/
theorem swiptPowerInputSet_nonempty {p : SwiptParams} (hp : p.Pos) :
    (swiptPowerInputSet p).Nonempty := by
  refine ⟨Measure.dirac (p.lnaGain * friisRxPower p), ?_⟩
  rw [mem_swiptPowerInputSet_iff]
  refine ⟨inferInstance, ?_, integrable_dirac eNorm_lt_top, ?_⟩
  · simp [mul_nonneg hp.lnaGain.le (friisRxPower_pos hp).le]
  · simp

/-- Under `p.Pos`, the amplitude-domain feasible set `swiptAmpInputSet p` is nonempty. -/
theorem swiptAmpInputSet_nonempty {p : SwiptParams} (hp : p.Pos) :
    (swiptAmpInputSet p).Nonempty := by
  obtain ⟨ν, hν⟩ := swiptPowerInputSet_nonempty hp
  exact ⟨ν.map Real.sqrt, mem_swiptAmpInputSet_map_sqrt hν⟩

/-! ### 4. Density integral formula for mutual information -/

/-- Marginal output density identification for a channel kernel `κ` with densities `q u` and an
input law `μ` with density `pU` supported on `Set.Ioi 0`. -/
theorem comp_withDensity_eq_withDensity
    {μ : Measure ℝ} {κ : Kernel ℝ ℝ} {pU : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hpU_meas : Measurable pU) (hpU_nonneg : ∀ u, 0 ≤ pU u)
    (hpU_nonpos : ∀ u ≤ 0, pU u = 0)
    (hμ : μ = volume.withDensity (fun u ↦ ENNReal.ofReal (pU u)))
    (hq_meas : Measurable (Function.uncurry q)) (hq_nonneg : ∀ u > 0, ∀ y, 0 ≤ q u y)
    (hκ : ∀ u > 0, κ u = volume.withDensity (fun y ↦ ENNReal.ofReal (q u y)))
    (hqOut_int : ∀ y, IntegrableOn (fun u ↦ q u y * pU u) (Set.Ioi 0)) :
    κ ∘ₘ μ =
      volume.withDensity (fun y ↦ ENNReal.ofReal (∫ u in Set.Ioi 0, q u y * pU u)) := by
  have hμ_pos : ∀ᵐ u ∂μ, 0 < u := by
    rw [ae_iff, hμ, show {a : ℝ | ¬0 < a} = (Set.Ioi (0 : ℝ))ᶜ from rfl,
      withDensity_apply _ (MeasurableSet.compl measurableSet_Ioi)]
    refine setLIntegral_eq_zero (MeasurableSet.compl measurableSet_Ioi) fun u hu ↦ ?_
    simp [hpU_nonpos u (not_lt.mp hu)]
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, withDensity_apply' _ s]
  have hker_eq : (fun u ↦ κ u s) =ᵐ[μ] fun u ↦ ∫⁻ y in s, ENNReal.ofReal (q u y) := by
    filter_upwards [hμ_pos] with u hu
    rw [hκ u hu, withDensity_apply _ hs]
  rw [lintegral_congr_ae hker_eq, hμ,
    lintegral_withDensity_eq_lintegral_mul volume hpU_meas.ennreal_ofReal
      (by fun_prop : Measurable fun u ↦ ∫⁻ y in s, ENNReal.ofReal (q u y))]
  simp only [Pi.mul_apply]
  have hmul : (fun u ↦ (ENNReal.ofReal (pU u)) * ∫⁻ y in s, ENNReal.ofReal (q u y)) =
      fun u ↦ ∫⁻ y in s, ENNReal.ofReal (pU u) * ENNReal.ofReal (q u y) := by
    funext u
    rw [← lintegral_const_mul _ (by fun_prop)]
  rw [hmul, lintegral_lintegral_swap (by fun_prop)]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  have hzero : ∫⁻ u in (Set.Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (pU u) * ENNReal.ofReal (q u y) = 0 :=
    setLIntegral_eq_zero measurableSet_Ioi.compl fun u hu ↦ by
      simp [hpU_nonpos u (not_lt.mp hu)]
  rw [← setLIntegral_univ, ← union_compl_self (Set.Ioi (0 : ℝ)),
    lintegral_union measurableSet_Ioi.compl disjoint_compl_right, hzero, add_zero]
  have hcongr : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (pU u) * ENNReal.ofReal (q u y) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (q u y * pU u) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [← ENNReal.ofReal_mul (hpU_nonneg u), mul_comm (pU u)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hqOut_int y)]
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
    mul_nonneg (hq_nonneg u hu y) (hpU_nonneg u)

/-- Channel mutual information of a continuous channel with positive transition densities `q u`
and input density `pU` supported on `(0, ∞)` equals the iterated density integral in nats. -/
theorem toReal_channelMutualInfo_eq_doubleIntegral
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    {pU : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {qOut : ℝ → ℝ}
    (hpU_meas : Measurable pU) (hpU_nonneg : ∀ u, 0 ≤ pU u)
    (hpU_nonpos : ∀ u ≤ 0, pU u = 0)
    (hμ : μ = volume.withDensity (fun u ↦ ENNReal.ofReal (pU u)))
    (hq_meas : ∀ u > 0, Measurable (q u)) (hq_nonneg : ∀ u > 0, ∀ y, 0 ≤ q u y)
    (hκ : ∀ u > 0, κ u = volume.withDensity (fun y ↦ ENNReal.ofReal (q u y)))
    (hqOut_meas : Measurable qOut) (hqOut_pos : ∀ y, 0 < qOut y)
    (hκμ : κ ∘ₘ μ = volume.withDensity (fun y ↦ ENNReal.ofReal (qOut y)))
    (hint_y : ∀ u > 0, Integrable (fun y ↦ q u y * Real.log (q u y / qOut y)))
    (hint_u : Integrable (fun u ↦ ∫ y, q u y * Real.log (q u y / qOut y)) μ) :
    (channelMutualInfo μ κ).toReal =
      ∫ u in Set.Ioi 0, ∫ y, q u y * pU u * Real.log (q u y / qOut y) := by
  let D : ℝ → ℝ := fun u ↦ densityKLDiv volume (q u) qOut
  have hμ_pos : ∀ᵐ u ∂μ, 0 < u := by
    rw [ae_iff, hμ, show {a : ℝ | ¬0 < a} = (Set.Ioi (0 : ℝ))ᶜ from rfl,
      withDensity_apply _ (MeasurableSet.compl measurableSet_Ioi)]
    refine setLIntegral_eq_zero (MeasurableSet.compl measurableSet_Ioi) fun u hu ↦ ?_
    simp [hpU_nonpos u (not_lt.mp hu)]
  have hqOut_prob : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (qOut y)) :=
    hκμ ▸ inferInstance
  have hkl_ae : (fun u ↦ klDiv (κ u) (κ ∘ₘ μ)) =ᵐ[μ] fun u ↦ ENNReal.ofReal (D u) := by
    filter_upwards [hμ_pos] with u hu
    have hqu_prob : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (q u y)) :=
      (hκ u hu) ▸ inferInstance
    have hfin : klDiv (κ u) (κ ∘ₘ μ) ≠ ∞ := by
      rw [hκ u hu, hκμ]
      exact klDiv_withDensity_ne_top (hq_meas u hu) hqOut_meas (hq_nonneg u hu) hqOut_pos
        (hint_y u hu)
    have htoReal : (klDiv (κ u) (κ ∘ₘ μ)).toReal = D u := by
      rw [hκ u hu, hκμ]
      exact toReal_klDiv_withDensity_eq_densityKLDiv (hq_meas u hu) hqOut_meas
        (hq_nonneg u hu) hqOut_pos (hint_y u hu)
    rw [← ENNReal.ofReal_toReal hfin, htoReal]
  have hD_nn : 0 ≤ᵐ[μ] D := by
    filter_upwards [hμ_pos] with u hu
    have hqu_prob : IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (q u y)) :=
      (hκ u hu) ▸ inferInstance
    dsimp only [Pi.zero_apply, D]
    exact densityKLDiv_nonneg (hq_meas u hu) hqOut_meas (hq_nonneg u hu) hqOut_pos (hint_y u hu)
  have hint_D : Integrable D μ := by
    simpa only [D, densityKLDiv_def] using hint_u
  have hmi_eq : channelMutualInfo μ κ = ENNReal.ofReal (∫ u, D u ∂μ) := by
    rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_congr_ae hkl_ae,
      ← ofReal_integral_eq_lintegral_ofReal hint_D hD_nn]
  rw [hmi_eq, ENNReal.toReal_ofReal (integral_nonneg_of_ae hD_nn), hμ,
    TauCeti.Probability.integral_withDensity_ofReal hpU_meas.aemeasurable
      (ae_of_all _ hpU_nonneg)]
  simp_rw [smul_eq_mul, D, densityKLDiv_def]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi 0)
    fun u hu ↦ by simp [hpU_nonpos u (not_lt.mp hu)]]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  ring

/-- Channel mutual information (in bits) of a continuous channel with positive transition
densities `q u` and input density `pU` supported on `(0, ∞)` equals
$\int_0^\infty \int_{-\infty}^\infty q(y \mid u) p(u)
\log_2 \frac{q(y \mid u)}{q_{\mathrm{out}}(y)}\,dy\,du$. -/
theorem toReal_channelMutualInfoBits_eq_doubleIntegral
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    {pU : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {qOut : ℝ → ℝ}
    (hpU_meas : Measurable pU) (hpU_nonneg : ∀ u, 0 ≤ pU u)
    (hpU_nonpos : ∀ u ≤ 0, pU u = 0)
    (hμ : μ = volume.withDensity (fun u ↦ ENNReal.ofReal (pU u)))
    (hq_meas : ∀ u > 0, Measurable (q u)) (hq_nonneg : ∀ u > 0, ∀ y, 0 ≤ q u y)
    (hκ : ∀ u > 0, κ u = volume.withDensity (fun y ↦ ENNReal.ofReal (q u y)))
    (hqOut_meas : Measurable qOut) (hqOut_pos : ∀ y, 0 < qOut y)
    (hκμ : κ ∘ₘ μ = volume.withDensity (fun y ↦ ENNReal.ofReal (qOut y)))
    (hint_y : ∀ u > 0, Integrable (fun y ↦ q u y * Real.log (q u y / qOut y)))
    (hint_u : Integrable (fun u ↦ ∫ y, q u y * Real.log (q u y / qOut y)) μ) :
    (channelMutualInfoBits μ κ).toReal =
      ∫ u in Set.Ioi 0, ∫ y, q u y * pU u * Real.logb 2 (q u y / qOut y) := by
  rw [channelMutualInfoBits_def, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le,
    toReal_channelMutualInfo_eq_doubleIntegral hpU_meas hpU_nonneg hpU_nonpos hμ hq_meas
      hq_nonneg hκ hqOut_meas hqOut_pos hκμ hint_y hint_u,
    ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [mul_div_assoc, Real.log_div_log]

end Papers.arxiv_2604_18986
