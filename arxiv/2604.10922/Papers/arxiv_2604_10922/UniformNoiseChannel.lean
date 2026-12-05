module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Milanian, Alex Dytso, Martina
   Cardone, "$\alpha$-Mutual Information for the Gaussian Noise Channel", arXiv:2604.10922 (v3),
   https://arxiv.org/abs/2604.10922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10922.ChannelRepresentations

import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.MeanInequalities
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Uniform Noise Channel $\alpha$-Mutual Information and Gaussian Comparison (`arXiv:2604.10922v3`)

Lebesgue density and closed-ball output marginal of the additive uniform noise channel
$\mathsf{Y}_\varepsilon = \mathsf{X} + \varepsilon \mathsf{U}$, closed-form representations of its
Sibson $\alpha$-mutual information $I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon)$, and two-sided
exponential comparison bounds between Gaussian and uniform noise channels for Milanian, Dytso, and
Cardone, *"$\alpha$-Mutual Information for the Gaussian Noise Channel"* (`arXiv:2604.10922v3`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_10922.measurable_measure_closedBallInf`,
  `Papers.arxiv_2604_10922.uniformNoiseKernel_eq_withDensity`,
  `Papers.arxiv_2604_10922.uniformNoiseKernel_comp_eq_withDensity`,
  `Papers.arxiv_2604_10922.uniformNoiseKernel_comp_null_ball_eq_zero`,
  `Papers.arxiv_2604_10922.ae_closedBallInf_pos_uniformNoiseKernel_comp`:
  Lebesgue density of `uniformNoiseKernel ε`, output marginal density
  $\varepsilon^{-1} P_{\mathsf{X}}(\mathcal{B}_\infty(y, \varepsilon / 2))$, and almost-everywhere
  positivity of $P_{\mathsf{X}}(\mathcal{B}_\infty(\mathsf{Y}_\varepsilon, \varepsilon / 2))$.
- `Papers.arxiv_2604_10922.uniformAlphaMI_ereal_eq_first`,
  `Papers.arxiv_2604_10922.ereal_exp_div_mul_uniformAlphaMI`,
  `Papers.arxiv_2604_10922.uniformAlphaMI_ereal_eq_second`,
  `Papers.arxiv_2604_10922.uniformAlphaMI_lt_top_of_lt_one`,
  `Papers.arxiv_2604_10922.uniformAlphaMI_lt_top_iff_lintegral_ne_top`,
  `Papers.arxiv_2604_10922.uniformAlphaMI_toReal_eq_first`,
  `Papers.arxiv_2604_10922.uniformAlphaMI_toReal_eq_second`,
  `Papers.arxiv_2604_10922.exp_div_mul_uniformAlphaMI`:
  closed-ball Lebesgue integral and output-expectation formulas for
  $I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon)$.
- `Papers.arxiv_2604_10922.gaussIntProb`,
  `Papers.arxiv_2604_10922.gaussFracPDF`,
  `Papers.arxiv_2604_10922.le_gaussFracPDF`,
  `Papers.arxiv_2604_10922.gaussFracPDF_le`,
  `Papers.arxiv_2604_10922.awgnUniformLowerConst`,
  `Papers.arxiv_2604_10922.awgnUniformUpperConst`,
  `Papers.arxiv_2604_10922.exp_div_mul_awgnAlphaMI_bounds_uniformAlphaMI`,
  `Papers.arxiv_2604_10922.awgnAlphaMI_lt_top_iff_uniformAlphaMI_lt_top`,
  `Papers.arxiv_2604_10922.real_exp_div_mul_awgnAlphaMI_bounds_uniformAlphaMI`:
  integer-fractional decomposition $\mathsf{Z} = \mathsf{T} + \mathsf{W}$ of standard Gaussian
  noise, explicit positive $\alpha$-dependent constants $c_\alpha, C_\alpha > 0$, and two-sided
  comparison between $I_\alpha(\mathsf{X}; \mathsf{X} + \varepsilon \mathsf{Z})$ and
  $I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon)$.

## Source correspondence

- `\label{eq:pY_ball}` (`ArXiv_Revision_v2.tex:1461-1465`):
  `uniformNoiseKernel_eq_withDensity`, `uniformNoiseKernel_comp_eq_withDensity`,
  `uniformNoiseKernel_comp_null_ball_eq_zero`, `ae_closedBallInf_pos_uniformNoiseKernel_comp`.
- `\label{lemma:UniformMIProb}`, `\label{eq:ExpIAlpha2}`
  (`ArXiv_Revision_v2.tex:388-400`, `1437-1468`):
  `uniformAlphaMI_ereal_eq_first`, `ereal_exp_div_mul_uniformAlphaMI`,
  `uniformAlphaMI_ereal_eq_second`, `uniformAlphaMI_lt_top_of_lt_one`,
  `uniformAlphaMI_lt_top_iff_lintegral_ne_top`, `uniformAlphaMI_toReal_eq_first`,
  `uniformAlphaMI_toReal_eq_second`, `exp_div_mul_uniformAlphaMI`.
- `\label{lemma:RelationAlphaMIGaussianUniform}`, `\label{eq:RelationAlphaMIGaussianUniform}`
  (`ArXiv_Revision_v2.tex:408-416`, `1470-1632`):
  `gaussIntProb`, `gaussFracPDF`, `le_gaussFracPDF`, `gaussFracPDF_le`,
  `awgnUniformLowerConst`, `awgnUniformLowerConst_pos`, `awgnUniformUpperConst`,
  `awgnUniformUpperConst_pos`, `exp_div_mul_awgnAlphaMI_bounds_uniformAlphaMI`,
  `awgnAlphaMI_lt_top_iff_uniformAlphaMI_lt_top`,
  `real_exp_div_mul_awgnAlphaMI_bounds_uniformAlphaMI`.

## Source notes

The main comparison statement (`\label{lemma:RelationAlphaMIGaussianUniform}`,
`ArXiv_Revision_v2.tex:408-416`) holds verbatim with positive $\alpha$-dependent constants
`awgnUniformLowerConst α` and `awgnUniformUpperConst α`. In the intermediate display
`\label{eq:ft_compare_uniform}` (`ArXiv_Revision_v2.tex:1536-1538`), the uniform factor
$e^{\pm 1/2}$ from Wu and Verdú (eq. (264)) is included (`le_gaussFracPDF`, `gaussFracPDF_le`),
since at $t = 0$ and $w = 1/2$ one has $f_0(1/2) = \phi(1/2) / \int_{-1/2}^{1/2} \phi(z)\,dz < 1
= e^{-|0|}$ (`gaussFracPDF_zero_half_lt_one`).
-/

public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Uniform Noise Kernel Density and Closed-Ball Output Marginal -/

private lemma measurableSet_uncurry_closedBallInf (r : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.1 ∈ closedBallInf p.2 r} := by
  have heq : {p : ℝ × ℝ | p.1 ∈ closedBallInf p.2 r} =
      (fun p : ℝ × ℝ ↦ |p.1 - p.2|) ⁻¹' Set.Iic r := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, mem_closedBallInf_iff_abs_le]
  rw [heq]
  exact (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable measurableSet_Iic

private lemma measurable_uncurry_uniformKernelPDF (ε : ℝ) :
    Measurable
      (Function.uncurry fun x y : ℝ ↦ ε⁻¹ * (closedBallInf y (ε / 2)).indicator (1 : ℝ → ℝ) x) := by
  have heq : (Function.uncurry fun x y : ℝ ↦
        ε⁻¹ * (closedBallInf y (ε / 2)).indicator (1 : ℝ → ℝ) x) =
      fun p : ℝ × ℝ ↦
        ε⁻¹ * {q : ℝ × ℝ | q.1 ∈ closedBallInf q.2 (ε / 2)}.indicator (1 : ℝ × ℝ → ℝ) p := by
    ext ⟨x, y⟩
    by_cases h : x ∈ closedBallInf y (ε / 2)
    · have hp : (x, y) ∈ {q : ℝ × ℝ | q.1 ∈ closedBallInf q.2 (ε / 2)} := h
      rw [Function.uncurry_apply_pair, Set.indicator_of_mem h, Set.indicator_of_mem hp]
      rfl
    · have hp : (x, y) ∉ {q : ℝ × ℝ | q.1 ∈ closedBallInf q.2 (ε / 2)} := h
      rw [Function.uncurry_apply_pair, Set.indicator_of_notMem h, Set.indicator_of_notMem hp]
  rw [heq]
  exact measurable_const.mul
    ((measurable_const : Measurable (1 : ℝ × ℝ → ℝ)).indicator
      (measurableSet_uncurry_closedBallInf (ε / 2)))

/-- For any `SFinite` measure `P` on `ℝ` and radius `r`, the closed-ball mass function
`y ↦ P (closedBallInf y r)` is Borel measurable. -/
theorem measurable_measure_closedBallInf (P : Measure ℝ) [SFinite P] (r : ℝ) :
    Measurable fun y : ℝ ↦ P (closedBallInf y r) := by
  have hm : Measurable fun p : ℝ × ℝ ↦
      {q : ℝ × ℝ | q.1 ∈ closedBallInf q.2 r}.indicator (1 : ℝ × ℝ → ℝ≥0∞) p :=
    (measurable_const : Measurable (1 : ℝ × ℝ → ℝ≥0∞)).indicator
      (measurableSet_uncurry_closedBallInf r)
  have heq : (fun y : ℝ ↦ P (closedBallInf y r)) =
      fun y : ℝ ↦ ∫⁻ x,
        {q : ℝ × ℝ | q.1 ∈ closedBallInf q.2 r}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) ∂P := by
    ext y
    have hpt : (fun x : ℝ ↦
          {q : ℝ × ℝ | q.1 ∈ closedBallInf q.2 r}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) =
        (closedBallInf y r).indicator (1 : ℝ → ℝ≥0∞) := by
      ext x
      by_cases h : x ∈ closedBallInf y r
      · have hp : (x, y) ∈ {q : ℝ × ℝ | q.1 ∈ closedBallInf q.2 r} := h
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem h]; rfl
      · have hp : (x, y) ∉ {q : ℝ × ℝ | q.1 ∈ closedBallInf q.2 r} := h
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem h]
    rw [hpt, lintegral_indicator_one (measurableSet_closedBallInf y r)]
  rw [heq]
  exact hm.lintegral_prod_left'

/-- For every $\varepsilon > 0$ and $x \in \mathbb{R}$, `uniformNoiseKernel ε x` has Lebesgue
density $y \mapsto \varepsilon^{-1} \mathbf{1}_{\mathcal{B}_\infty(y, \varepsilon / 2)}(x)$. -/
theorem uniformNoiseKernel_eq_withDensity {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    uniformNoiseKernel ε x =
      volume.withDensity
        (fun y ↦ ENNReal.ofReal (ε⁻¹ * (closedBallInf y (ε / 2)).indicator 1 x)) := by
  ext s hs
  rw [uniformNoiseKernel_of_pos hε, TauCeti.Probability.uniformMeasure_apply,
    show (x + ε / 2) - (x - ε / 2) = ε by ring, ← ENNReal.ofReal_inv_of_pos hε,
    withDensity_apply _ hs, ← Measure.restrict_apply hs,
    Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_apply hs]
  have hpt : (fun y : ℝ ↦ ENNReal.ofReal (ε⁻¹ * (closedBallInf y (ε / 2)).indicator 1 x)) =
      (Set.Icc (x - ε / 2) (x + ε / 2)).indicator (fun _ ↦ ENNReal.ofReal ε⁻¹) := by
    ext y
    by_cases hy : y ∈ Set.Icc (x - ε / 2) (x + ε / 2)
    · have hx : x ∈ closedBallInf y (ε / 2) := closedBallInf_symm.mpr hy
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Pi.one_apply, mul_one]
    · have hx : x ∉ closedBallInf y (ε / 2) := fun h ↦ hy (closedBallInf_symm.mp h)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, mul_zero, ENNReal.ofReal_zero]
  rw [hpt, lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.inter_comm]

/-- For every `SFinite` input measure `P` on `ℝ` and $\varepsilon > 0$, the uniform-noise output
marginal `(uniformNoiseKernel ε) ∘ₘ P` has Lebesgue density
$y \mapsto \varepsilon^{-1} P(\mathcal{B}_\infty(y, \varepsilon / 2))$. -/
theorem uniformNoiseKernel_comp_eq_withDensity (P : Measure ℝ) [SFinite P] {ε : ℝ}
    (hε : 0 < ε) :
    (uniformNoiseKernel ε) ∘ₘ P =
      volume.withDensity (fun y ↦ ENNReal.ofReal ε⁻¹ * P (closedBallInf y (ε / 2))) := by
  ext s hs
  rw [Measure.bind_apply hs (uniformNoiseKernel ε).aemeasurable, withDensity_apply _ hs]
  have h1 : ∀ x : ℝ, uniformNoiseKernel ε x s =
      ∫⁻ y in s, ENNReal.ofReal (ε⁻¹ * (closedBallInf y (ε / 2)).indicator 1 x) ∂volume :=
    fun x ↦ by rw [uniformNoiseKernel_eq_withDensity hε x, withDensity_apply _ hs]
  simp_rw [h1]
  have hm_unc : Measurable (Function.uncurry fun x y : ℝ ↦
      ENNReal.ofReal (ε⁻¹ * (closedBallInf y (ε / 2)).indicator (1 : ℝ → ℝ) x)) :=
    ENNReal.measurable_ofReal.comp (measurable_uncurry_uniformKernelPDF ε)
  rw [lintegral_lintegral_swap hm_unc.aemeasurable]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  have hpt : (fun x : ℝ ↦ ENNReal.ofReal (ε⁻¹ * (closedBallInf y (ε / 2)).indicator 1 x)) =
      (closedBallInf y (ε / 2)).indicator (fun _ ↦ ENNReal.ofReal ε⁻¹) := by
    ext x
    by_cases hx : x ∈ closedBallInf y (ε / 2)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, ENNReal.ofReal_zero]
  rw [hpt, lintegral_indicator_const (measurableSet_closedBallInf y (ε / 2))]

/-- Under the output marginal `(uniformNoiseKernel ε) ∘ₘ P` ($\varepsilon > 0$), the set of outputs
$y$ with $P(\mathcal{B}_\infty(y, \varepsilon / 2)) = 0$ has measure zero. -/
theorem uniformNoiseKernel_comp_null_ball_eq_zero (P : Measure ℝ) [SFinite P] {ε : ℝ}
    (hε : 0 < ε) :
    ((uniformNoiseKernel ε) ∘ₘ P) {y : ℝ | P (closedBallInf y (ε / 2)) = 0} = 0 := by
  have hs : MeasurableSet {y : ℝ | P (closedBallInf y (ε / 2)) = 0} :=
    measurableSet_eq_fun (measurable_measure_closedBallInf P (ε / 2)) measurable_const
  have hm : Measurable fun y : ℝ ↦ ENNReal.ofReal ε⁻¹ * P (closedBallInf y (ε / 2)) :=
    measurable_const.mul (measurable_measure_closedBallInf P (ε / 2))
  rw [uniformNoiseKernel_comp_eq_withDensity P hε, withDensity_apply _ hs,
    setLIntegral_eq_zero_iff hs hm]
  refine Eventually.of_forall fun y (hy : P (closedBallInf y (ε / 2)) = 0) ↦ by
    rw [hy, mul_zero]

/-- Almost every output $y$ under `(uniformNoiseKernel ε) ∘ₘ P` ($\varepsilon > 0$) satisfies
$0 < P(\mathcal{B}_\infty(y, \varepsilon / 2))$. -/
theorem ae_closedBallInf_pos_uniformNoiseKernel_comp (P : Measure ℝ) [SFinite P] {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᵐ y ∂((uniformNoiseKernel ε) ∘ₘ P), 0 < P (closedBallInf y (ε / 2)) := by
  rw [ae_iff]
  simpa [pos_iff_ne_zero] using uniformNoiseKernel_comp_null_ball_eq_zero P hε

private lemma lintegral_measure_closedBallInf_half (P : Measure ℝ) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ y, P (closedBallInf y (ε / 2)) ∂volume = ENNReal.ofReal ε := by
  have huniv : ((uniformNoiseKernel ε) ∘ₘ P) Set.univ = 1 := measure_univ
  rw [uniformNoiseKernel_comp_eq_withDensity P hε, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_const_mul _ (measurable_measure_closedBallInf P (ε / 2))]
    at huniv
  have h1 := congrArg (fun z : ℝ≥0∞ ↦ ENNReal.ofReal ε * z) huniv
  rw [← mul_assoc, ← ENNReal.ofReal_mul hε.le, mul_inv_cancel₀ hε.ne', ENNReal.ofReal_one,
    one_mul, mul_one] at h1
  exact h1

/-! ### Closed-Form Representations of Uniform-Noise $\alpha$-Mutual Information -/

private lemma lintegral_uniformKernelPDF_rpow (P : Measure ℝ) {α : ℝ} (hα0 : 0 < α) (ε y : ℝ) :
    (∫⁻ x, ENNReal.ofReal (ε⁻¹ * (closedBallInf y (ε / 2)).indicator 1 x) ^ α ∂P) ^ (1 / α) =
      ENNReal.ofReal ε⁻¹ * P (closedBallInf y (ε / 2)) ^ (1 / α) := by
  have hpt : (fun x : ℝ ↦ ENNReal.ofReal (ε⁻¹ * (closedBallInf y (ε / 2)).indicator 1 x) ^ α) =
      (closedBallInf y (ε / 2)).indicator (fun _ ↦ ENNReal.ofReal ε⁻¹ ^ α) := by
    ext x
    by_cases hx : x ∈ closedBallInf y (ε / 2)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos hα0]
  rw [hpt, lintegral_indicator_const (measurableSet_closedBallInf y (ε / 2)),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hα0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hα0.ne', ENNReal.rpow_one]

/-- Positivity of $\int_{\mathbb{R}} P(\mathcal{B}_\infty(y, \varepsilon / 2))^{1/\alpha}\,dy > 0$
for every probability measure `P` and $\alpha > 0$, $\varepsilon > 0$. -/
theorem lintegral_closedBallInf_rpow_pos (P : Measure ℝ) [IsProbabilityMeasure P] {α ε : ℝ}
    (hα0 : 0 < α) (hε : 0 < ε) :
    0 < ∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume := by
  have hpos := sibson_partition_pos P (uniformNoiseKernel ε)
    (measurable_uncurry_uniformKernelPDF ε) (uniformNoiseKernel_eq_withDensity hε) hα0
  simp_rw [lintegral_uniformKernelPDF_rpow P hα0 ε] at hpos
  rw [lintegral_const_mul _ ((measurable_measure_closedBallInf P (ε / 2)).pow_const (1 / α))]
    at hpos
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  rw [h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Exponential Sibson identity
$\exp\left(\frac{\alpha - 1}{\alpha} I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon)\right) =
\varepsilon^{-1} \int_{\mathbb{R}} P_{\mathsf{X}}(\mathcal{B}_\infty(y, \varepsilon / 2))^{1/\alpha}
\,dy$ in `ℝ≥0∞` for all $\alpha \in (0, 1) \cup (1, \infty)$ and $\varepsilon > 0$. -/
theorem ereal_exp_div_mul_uniformAlphaMI (P : Measure ℝ) [IsProbabilityMeasure P] {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    EReal.exp ((((α - 1) / α : ℝ) : EReal) * (uniformAlphaMI α P ε : EReal)) =
      ENNReal.ofReal ε⁻¹ * ∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume := by
  rw [uniformAlphaMI_def, ereal_exp_div_mul_sibsonMutualInfo_ofReal_of_withDensity P
    (uniformNoiseKernel ε) (measurable_uncurry_uniformKernelPDF ε)
    (uniformNoiseKernel_eq_withDensity hε) hα0 hα1]
  simp_rw [lintegral_uniformKernelPDF_rpow P hα0 ε]
  exact lintegral_const_mul _ ((measurable_measure_closedBallInf P (ε / 2)).pow_const (1 / α))

/-- First closed-form representation of `uniformAlphaMI` in `EReal` for
$\alpha \in (0, 1) \cup (1, \infty)$ and $\varepsilon > 0$:
$I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon) = -\frac{\alpha}{\alpha - 1}\log\varepsilon +
\frac{\alpha}{\alpha - 1}\log\int_{\mathbb{R}} P_{\mathsf{X}}(\mathcal{B}_\infty(y,
\varepsilon / 2))^{1/\alpha}\,dy$. -/
theorem uniformAlphaMI_ereal_eq_first (P : Measure ℝ) [IsProbabilityMeasure P] {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    (uniformAlphaMI α P ε : EReal) =
      (-((α / (α - 1)) * Real.log ε) : ℝ) +
        ((α / (α - 1) : ℝ) : EReal) *
          ENNReal.log (∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume) := by
  let J : ℝ≥0∞ := ∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume
  have hJ0 : 0 < J := lintegral_closedBallInf_rpow_pos P hα0 hε
  have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε
  have hpart : ∫⁻ y,
      (∫⁻ x, ENNReal.ofReal (ε⁻¹ * (closedBallInf y (ε / 2)).indicator 1 x) ^ α ∂P) ^
        (1 / α) ∂volume = ENNReal.ofReal ε⁻¹ * J := by
    simp_rw [lintegral_uniformKernelPDF_rpow P hα0 ε]
    exact lintegral_const_mul _ ((measurable_measure_closedBallInf P (ε / 2)).pow_const (1 / α))
  rw [uniformAlphaMI_def, sibsonMutualInfo_ofReal_ereal_eq_of_withDensity P (uniformNoiseKernel ε)
    (measurable_uncurry_uniformKernelPDF ε) (uniformNoiseKernel_eq_withDensity hε) hα0 hα1,
    hpart, ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos hinv_pos, Real.log_inv]
  by_cases hJtop : J = ∞
  · have hgt : 1 < α := by
      by_contra hle
      have hlt : α < 1 := lt_of_le_of_ne (not_lt.mp hle) hα1
      have hZle1 : ENNReal.ofReal ε⁻¹ * J ≤ 1 := by
        rw [← hpart]
        exact sibson_partition_le_one_of_lt_one P (uniformNoiseKernel ε)
          (measurable_uncurry_uniformKernelPDF ε) (uniformNoiseKernel_eq_withDensity hε) hα0 hlt
      rw [hJtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hinv_pos).ne'] at hZle1
      exact not_le_of_gt ENNReal.one_lt_top hZle1
    have hpos : 0 < α / (α - 1) := div_pos hα0 (sub_pos.mpr hgt)
    change (((α / (α - 1)) : ℝ) : EReal) * ((-Real.log ε : ℝ) + ENNReal.log J) =
      (-((α / (α - 1)) * Real.log ε) : ℝ) + (((α / (α - 1)) : ℝ) : EReal) * ENNReal.log J
    rw [hJtop, ENNReal.log_top, EReal.coe_add_top, EReal.coe_mul_top_of_pos hpos,
      EReal.coe_add_top]
  · rw [ENNReal.log_pos_real hJ0.ne' hJtop]
    norm_cast
    ring

private lemma lintegral_inv_ball_rpow_uniformNoiseKernel_comp (P : Measure ℝ)
    [IsProbabilityMeasure P] {α ε : ℝ} (hα0 : 0 < α) (hε : 0 < ε) :
    ∫⁻ y, (P (closedBallInf y (ε / 2)))⁻¹ ^ ((α - 1) / α) ∂((uniformNoiseKernel ε) ∘ₘ P) =
      ENNReal.ofReal ε⁻¹ * ∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume := by
  have hmB : Measurable fun y : ℝ ↦ P (closedBallInf y (ε / 2)) :=
    measurable_measure_closedBallInf P (ε / 2)
  have hmF : Measurable fun y : ℝ ↦ ENNReal.ofReal ε⁻¹ * P (closedBallInf y (ε / 2)) :=
    measurable_const.mul hmB
  have hmG : Measurable fun y : ℝ ↦ (P (closedBallInf y (ε / 2)))⁻¹ ^ ((α - 1) / α) := by
    simpa using (measurable_inv.comp hmB).pow_const ((α - 1) / α)
  rw [uniformNoiseKernel_comp_eq_withDensity P hε,
    lintegral_withDensity_eq_lintegral_mul₀ hmF.aemeasurable hmG.aemeasurable,
    ← lintegral_const_mul _ (hmB.pow_const (1 / α))]
  refine lintegral_congr fun y ↦ ?_
  rw [Pi.mul_apply, mul_assoc]
  congr 1
  set B : ℝ≥0∞ := P (closedBallInf y (ε / 2))
  have hBtop : B ≠ ∞ := ((measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans_lt
    ENNReal.one_lt_top |>.ne
  by_cases hB0 : B = 0
  · rw [hB0, zero_mul, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hα0)]
  · rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg]
    conv_lhs => lhs; rw [← ENNReal.rpow_one B]
    rw [← ENNReal.rpow_add _ _ hB0 hBtop]
    congr 1
    field_simp [hα0.ne']
    ring

/-- Second closed-form representation of `uniformAlphaMI` in `EReal` for
$\alpha \in (0, 1) \cup (1, \infty)$ and $\varepsilon > 0$:
$I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon) = \frac{\alpha}{\alpha - 1}\log
\mathbb{E}\left[P_{\mathsf{X}}(\mathcal{B}_\infty(\mathsf{Y}_\varepsilon,
\varepsilon / 2))^{-(\alpha - 1)/\alpha}\right]$. -/
theorem uniformAlphaMI_ereal_eq_second (P : Measure ℝ) [IsProbabilityMeasure P] {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    (uniformAlphaMI α P ε : EReal) =
      ((α / (α - 1) : ℝ) : EReal) *
        ENNReal.log (∫⁻ y, (P (closedBallInf y (ε / 2)))⁻¹ ^ ((α - 1) / α)
          ∂((uniformNoiseKernel ε) ∘ₘ P)) := by
  rw [lintegral_inv_ball_rpow_uniformNoiseKernel_comp P hα0 hε, uniformAlphaMI_def,
    sibsonMutualInfo_ofReal_ereal_eq_of_withDensity P (uniformNoiseKernel ε)
      (measurable_uncurry_uniformKernelPDF ε) (uniformNoiseKernel_eq_withDensity hε) hα0 hα1]
  simp_rw [lintegral_uniformKernelPDF_rpow P hα0 ε]
  rw [lintegral_const_mul _ ((measurable_measure_closedBallInf P (ε / 2)).pow_const (1 / α))]

/-- For subcritical orders $0 < \alpha < 1$ and $\varepsilon > 0$, the closed-ball power integral
satisfies $\int_{\mathbb{R}} P(\mathcal{B}_\infty(y, \varepsilon / 2))^{1/\alpha}\,dy \le
\varepsilon < \infty$. -/
theorem lintegral_closedBallInf_rpow_le_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P]
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume ≤ ENNReal.ofReal ε := by
  rw [← lintegral_measure_closedBallInf_half P hε]
  refine lintegral_mono fun y ↦ ?_
  have hle1 : P (closedBallInf y (ε / 2)) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have h1le : 1 ≤ 1 / α := (one_lt_one_div hα0 hα1).le
  simpa using ENNReal.rpow_le_rpow_of_exponent_ge hle1 h1le

/-- For subcritical orders $0 < \alpha < 1$ and $\varepsilon > 0$,
`uniformAlphaMI α P ε < ∞` holds unconditionally for every input probability measure `P`. -/
theorem uniformAlphaMI_lt_top_of_lt_one (P : Measure ℝ) [IsProbabilityMeasure P] {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    uniformAlphaMI α P ε < ∞ := by
  have hJ0 := lintegral_closedBallInf_rpow_pos P hα0 hε
  have hJtop : (∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume) ≠ ∞ :=
    ((lintegral_closedBallInf_rpow_le_of_lt_one P hα0 hα1 hε).trans_lt ENNReal.ofReal_lt_top).ne
  have hE := uniformAlphaMI_ereal_eq_first P hα0 hα1.ne hε
  rw [ENNReal.log_pos_real hJ0.ne' hJtop] at hE
  rw [lt_top_iff_ne_top]
  intro htop
  rw [htop] at hE
  exact EReal.coe_ne_top _ (by exact_mod_cast hE.symm)

/-- For every $\alpha \in (0, 1) \cup (1, \infty)$ and $\varepsilon > 0$, `uniformAlphaMI α P ε` is
finite if and only if $\int_{\mathbb{R}} P(\mathcal{B}_\infty(y, \varepsilon / 2))^{1/\alpha}\,dy
\ne \infty$. -/
theorem uniformAlphaMI_lt_top_iff_lintegral_ne_top (P : Measure ℝ) [IsProbabilityMeasure P]
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    uniformAlphaMI α P ε < ∞ ↔
      (∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume) ≠ ∞ := by
  have hJ0 := lintegral_closedBallInf_rpow_pos P hα0 hε
  have hE := uniformAlphaMI_ereal_eq_first P hα0 hα1 hε
  constructor
  · intro hlt hJtop
    rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
    · exact ((lintegral_closedBallInf_rpow_le_of_lt_one P hα0 hlt1 hε).trans_lt
        ENNReal.ofReal_lt_top).ne hJtop
    · have hpos : 0 < α / (α - 1) := div_pos hα0 (sub_pos.mpr hgt1)
      rw [hJtop, ENNReal.log_top, EReal.coe_mul_top_of_pos hpos, EReal.coe_add_top] at hE
      exact hlt.ne (EReal.coe_ennreal_eq_top_iff.mp hE)
  · intro hJtop
    rw [ENNReal.log_pos_real hJ0.ne' hJtop] at hE
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop] at hE
    exact EReal.coe_ne_top _ (by exact_mod_cast hE.symm)

/-- Finite real version of the first closed-form representation of `uniformAlphaMI` when
$\int_{\mathbb{R}} P(\mathcal{B}_\infty(y, \varepsilon / 2))^{1/\alpha}\,dy \ne \infty$. -/
theorem uniformAlphaMI_toReal_eq_first (P : Measure ℝ) [IsProbabilityMeasure P] {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε)
    (hfin : (∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume) ≠ ∞) :
    (uniformAlphaMI α P ε).toReal =
      -((α / (α - 1)) * Real.log ε) +
        (α / (α - 1)) * Real.log (∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume).toReal := by
  have hlt := (uniformAlphaMI_lt_top_iff_lintegral_ne_top P hα0 hα1 hε).mpr hfin
  have hJ0 := lintegral_closedBallInf_rpow_pos P hα0 hε
  have hE := uniformAlphaMI_ereal_eq_first P hα0 hα1 hε
  rw [ENNReal.log_pos_real hJ0.ne' hfin, ← ENNReal.ofReal_toReal hlt.ne,
    EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg] at hE
  exact_mod_cast hE

/-- Finite real version of the second closed-form representation of `uniformAlphaMI` when
$\int_{\mathbb{R}} P(\mathcal{B}_\infty(y, \varepsilon / 2))^{1/\alpha}\,dy \ne \infty$. -/
theorem uniformAlphaMI_toReal_eq_second (P : Measure ℝ) [IsProbabilityMeasure P] {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε)
    (hfin : (∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume) ≠ ∞) :
    (uniformAlphaMI α P ε).toReal =
      (α / (α - 1)) *
        Real.log (∫⁻ y, (P (closedBallInf y (ε / 2)))⁻¹ ^ ((α - 1) / α)
          ∂((uniformNoiseKernel ε) ∘ₘ P)).toReal := by
  have hlt := (uniformAlphaMI_lt_top_iff_lintegral_ne_top P hα0 hα1 hε).mpr hfin
  have hJ0 := lintegral_closedBallInf_rpow_pos P hα0 hε
  have hinv_pos : 0 < ENNReal.ofReal ε⁻¹ := ENNReal.ofReal_pos.mpr (inv_pos.mpr hε)
  have hK0 : 0 < ∫⁻ y, (P (closedBallInf y (ε / 2)))⁻¹ ^ ((α - 1) / α)
      ∂((uniformNoiseKernel ε) ∘ₘ P) := by
    rw [lintegral_inv_ball_rpow_uniformNoiseKernel_comp P hα0 hε]
    exact ENNReal.mul_pos hinv_pos.ne' hJ0.ne'
  have hKfin : (∫⁻ y, (P (closedBallInf y (ε / 2)))⁻¹ ^ ((α - 1) / α)
      ∂((uniformNoiseKernel ε) ∘ₘ P)) ≠ ∞ := by
    rw [lintegral_inv_ball_rpow_uniformNoiseKernel_comp P hα0 hε]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hE := uniformAlphaMI_ereal_eq_second P hα0 hα1 hε
  rw [ENNReal.log_pos_real hK0.ne' hKfin, ← ENNReal.ofReal_toReal hlt.ne,
    EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg] at hE
  exact_mod_cast hE

/-- Real exponential identity for `uniformAlphaMI` when
$\int_{\mathbb{R}} P(\mathcal{B}_\infty(y, \varepsilon / 2))^{1/\alpha}\,dy \ne \infty$. -/
theorem exp_div_mul_uniformAlphaMI (P : Measure ℝ) [IsProbabilityMeasure P] {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε)
    (hfin : (∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume) ≠ ∞) :
    Real.exp (((α - 1) / α) * (uniformAlphaMI α P ε).toReal) =
      ε⁻¹ * (∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume).toReal := by
  have hlt := (uniformAlphaMI_lt_top_iff_lintegral_ne_top P hα0 hα1 hε).mpr hfin
  have hE := ereal_exp_div_mul_uniformAlphaMI P hα0 hα1 hε
  rw [← ENNReal.ofReal_toReal hlt.ne, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, EReal.exp_coe] at hE
  have htr := congrArg ENNReal.toReal hE
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_pos.mpr hε).le] at htr

/-! ### Integer-Fractional Gaussian Decomposition and Gaussian–Uniform Comparison -/

/-- Unit-bin standard normal probability mass
$p_t = \int_{t - 1/2}^{t + 1/2} \phi(z)\,dz$ for $t \in \mathbb{Z}$. -/
def gaussIntProb (t : ℤ) : ℝ :=
  ∫ z in Set.Icc ((t : ℝ) - 1 / 2) ((t : ℝ) + 1 / 2), gaussianPDFReal 0 1 z

theorem gaussIntProb_def (t : ℤ) :
    gaussIntProb t = ∫ z in Set.Icc ((t : ℝ) - 1 / 2) ((t : ℝ) + 1 / 2), gaussianPDFReal 0 1 z := by
  rfl

/-- Conditional density $f_t(w) = \frac{\phi(t + w)\mathbf{1}_{|w| \le 1/2}}{p_t}$ of the
fractional part $\mathsf{W} \in [-1/2, 1/2]$ given $\mathsf{T} = t$. -/
def gaussFracPDF (t : ℤ) (w : ℝ) : ℝ :=
  ({v : ℝ | |v| ≤ 1 / 2}.indicator (fun v ↦ gaussianPDFReal 0 1 ((t : ℝ) + v)) w) /
    gaussIntProb t

theorem gaussFracPDF_def (t : ℤ) (w : ℝ) :
    gaussFracPDF t w =
      ({v : ℝ | |v| ≤ 1 / 2}.indicator (fun v ↦ gaussianPDFReal 0 1 ((t : ℝ) + v)) w) /
        gaussIntProb t := by
  rfl

private lemma integrableOn_const_Icc (a b c : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc a b) volume :=
  integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

private lemma setIntegral_const_unit_Icc (a c : ℝ) :
    ∫ _z in Set.Icc (a - 1 / 2) (a + 1 / 2), c = c := by
  rw [setIntegral_const, Measure.real, Real.volume_Icc,
    show (a + 1 / 2) - (a - 1 / 2) = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]

private lemma measurable_gaussFracPDF (t : ℤ) : Measurable (gaussFracPDF t) := by
  have hfun : gaussFracPDF t = fun w : ℝ ↦
      ({v : ℝ | |v| ≤ 1 / 2}.indicator (fun v ↦ gaussianPDFReal 0 1 ((t : ℝ) + v)) w) /
        gaussIntProb t := by
    ext w; exact gaussFracPDF_def t w
  rw [hfun]
  have hm1 : Measurable fun v : ℝ ↦ gaussianPDFReal 0 1 ((t : ℝ) + v) :=
    (measurable_gaussianPDFReal 0 1).comp (measurable_const.add measurable_id)
  exact (hm1.indicator (continuous_abs.measurable measurableSet_Iic)).div_const _

/-- For every $t \in \mathbb{Z}$, `0 < gaussIntProb t`. -/
theorem gaussIntProb_pos (t : ℤ) : 0 < gaussIntProb t := by
  rw [gaussIntProb_def]
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((|(t : ℝ)| + 1 / 2) ^ 2 / 2))
  have hc : 0 < c := by positivity
  have hle := setIntegral_mono_on
    (integrableOn_const_Icc ((t : ℝ) - 1 / 2) ((t : ℝ) + 1 / 2) c)
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc fun z hz ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hzt : |z - (t : ℝ)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have habs : |z| ≤ |(t : ℝ)| + 1 / 2 := by
        calc |z| = |(z - (t : ℝ)) + (t : ℝ)| := by ring_nf
          _ ≤ |z - (t : ℝ)| + |(t : ℝ)| := abs_add_le _ _
          _ ≤ |(t : ℝ)| + 1 / 2 := by linarith
      have hsq : z ^ 2 ≤ (|(t : ℝ)| + 1 / 2) ^ 2 := by
        rw [← sq_abs z]
        exact pow_le_pow_left₀ (abs_nonneg z) habs 2
      linarith
  rw [setIntegral_const_unit_Icc (t : ℝ) c] at hle
  exact hc.trans_le hle

private lemma gaussIntProb_le_of_ne_zero {t : ℤ} (ht : t ≠ 0) :
    gaussIntProb t ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((|(t : ℝ)| - 1 / 2) ^ 2 / 2)) := by
  rw [gaussIntProb_def]
  let B : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((|(t : ℝ)| - 1 / 2) ^ 2 / 2))
  have h1le : (1 : ℝ) ≤ |(t : ℝ)| := by
    have hcast : (1 : ℝ) ≤ ((|t| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs ht
    rwa [Int.cast_abs] at hcast
  have hle := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (integrableOn_const_Icc ((t : ℝ) - 1 / 2) ((t : ℝ) + 1 / 2) B) measurableSet_Icc fun z hz ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hzt : |(t : ℝ) - z| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
      have habs : |(t : ℝ)| - 1 / 2 ≤ |z| := by
        have htri : |(t : ℝ)| ≤ |(t : ℝ) - z| + |z| := by
          calc |(t : ℝ)| = |((t : ℝ) - z) + z| := by ring_nf
            _ ≤ |(t : ℝ) - z| + |z| := abs_add_le _ _
        linarith
      have hsq : (|(t : ℝ)| - 1 / 2) ^ 2 ≤ z ^ 2 := by
        rw [← sq_abs z]
        exact pow_le_pow_left₀ (by linarith) habs 2
      linarith
  rwa [setIntegral_const_unit_Icc (t : ℝ) B] at hle

/-- The integer-bin probabilities `gaussIntProb` sum to `1` over `ℤ`. -/
theorem hasSum_gaussIntProb : HasSum gaussIntProb 1 := by
  let S : ℤ → Set ℝ := fun t ↦ Set.Ico ((t : ℝ) - 1 / 2) ((t : ℝ) + 1 / 2)
  have hmeas : ∀ t : ℤ, MeasurableSet (S t) := fun _ ↦ measurableSet_Ico
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦ by
    dsimp [Function.onFun]
    rw [Set.disjoint_iff]
    rintro z ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith
    · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith
  have hunion : (⋃ t : ℤ, S t) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_Ico]
    exact ⟨⌊z + 1 / 2⌋, by linarith [Int.floor_le (z + 1 / 2)],
      by linarith [Int.lt_floor_add_one (z + 1 / 2)]⟩
  have htsum_meas : ∑' t : ℤ, (gaussianReal 0 1) (S t) = 1 := by
    rw [← measure_iUnion hdisj hmeas, hunion, measure_univ]
  have hterm : ∀ t : ℤ, (gaussianReal 0 1) (S t) = ENNReal.ofReal (gaussIntProb t) := fun t ↦ by
    have hae : S t =ᵐ[volume] Set.Icc ((t : ℝ) - 1 / 2) ((t : ℝ) + 1 / 2) := Ico_ae_eq_Icc
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hmeas t),
      Measure.restrict_congr_set hae, gaussIntProb_def,
      ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
        (ae_of_all _ fun z ↦ gaussianPDFReal_nonneg 0 1 z)]
    rfl
  simp_rw [hterm] at htsum_meas
  have hsum_nn : Summable fun t : ℤ ↦ Real.toNNReal (gaussIntProb t) := by
    refine ENNReal.tsum_coe_ne_top_iff_summable.mp ?_
    have heq : (fun t : ℤ ↦ ((Real.toNNReal (gaussIntProb t) : ℝ≥0) : ℝ≥0∞)) =
        fun t : ℤ ↦ ENNReal.ofReal (gaussIntProb t) := by ext t; rfl
    rw [heq, htsum_meas]
    exact ENNReal.one_ne_top
  have hsum_real : Summable gaussIntProb :=
    (NNReal.summable_coe.mpr hsum_nn).congr fun t ↦ Real.coe_toNNReal _ (gaussIntProb_pos t).le
  have h1 := ENNReal.ofReal_tsum_of_nonneg (fun t ↦ (gaussIntProb_pos t).le) hsum_real
  rw [htsum_meas] at h1
  have htsum_eq : ∑' t : ℤ, gaussIntProb t = 1 := by
    have htr := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_one, ENNReal.toReal_ofReal (tsum_nonneg fun t ↦ (gaussIntProb_pos t).le)]
      at htr
  exact htsum_eq ▸ hsum_real.hasSum

private lemma summable_gaussIntProb_rpow_mul_exp {β : ℝ} (hβ : 0 < β) (γ : ℝ) :
    Summable fun t : ℤ ↦ gaussIntProb t ^ β * Real.exp (γ * |(t : ℝ)|) := by
  let f : ℤ → ℝ := fun t ↦ gaussIntProb t ^ β * Real.exp (γ * |(t : ℝ)|)
  have hf_nn : ∀ t : ℤ, 0 ≤ f t := fun t ↦
    mul_nonneg (Real.rpow_nonneg (gaussIntProb_pos t).le β) (Real.exp_pos _).le
  have hnat_sum : Summable fun n : ℕ ↦
      (Real.sqrt (2 * Real.pi))⁻¹ ^ β *
        Real.exp (-(β * (((n : ℝ) + 1 - 1 / 2) ^ 2 / 2)) + γ * ((n : ℝ) + 1)) := by
    let M : ℕ := Nat.ceil (max 1 (8 * (|γ| + 1) / β))
    suffices hshift : Summable fun n : ℕ ↦
        (Real.sqrt (2 * Real.pi))⁻¹ ^ β *
          Real.exp (-(β * ((((n + M : ℕ) : ℝ) + 1 - 1 / 2) ^ 2 / 2)) +
            γ * (((n + M : ℕ) : ℝ) + 1)) by
      exact (summable_nat_add_iff M).mp hshift
    have hgeom : Summable fun n : ℕ ↦
        ((Real.sqrt (2 * Real.pi))⁻¹ ^ β * Real.exp (-1)) * (Real.exp (-1)) ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
    have hM_ge : 8 * (|γ| + 1) / β ≤ (M : ℝ) := (le_max_right 1 _).trans (Nat.le_ceil _)
    let u : ℝ := ((n + M : ℕ) : ℝ) + 1
    have hu1 : 1 ≤ u := by
      dsimp [u]; linarith [(Nat.cast_nonneg (n + M) : (0 : ℝ) ≤ ((n + M : ℕ) : ℝ))]
    have huM : (M : ℝ) ≤ u := by dsimp [u]; push_cast; linarith
    have hsq : u ^ 2 / 4 ≤ (u - 1 / 2) ^ 2 := by
      have h1 : (u / 2) ^ 2 ≤ (u - 1 / 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith : u / 2 ≤ u - 1 / 2) 2
      linarith
    have hquad : (|γ| + 1) * u ≤ β * ((u - 1 / 2) ^ 2 / 2) := by
      have h1 : 8 * (|γ| + 1) ≤ (M : ℝ) * β := (div_le_iff₀ hβ).mp hM_ge
      have h2 : (M : ℝ) * β ≤ u * β := mul_le_mul_of_nonneg_right huM hβ.le
      have h3 : 8 * (|γ| + 1) * u ≤ (u * β) * u :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith)
      have h4 : β * (u ^ 2 / 4) ≤ β * (u - 1 / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hβ.le
      linarith [show (u * β) * u = β * u ^ 2 by ring]
    have hsu : γ * u ≤ |γ| * u := mul_le_mul_of_nonneg_right (le_abs_self γ) (by linarith)
    have hexp_pow : Real.exp (-u) = Real.exp (-1) * (Real.exp (-1)) ^ n *
        Real.exp (-(M : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp [u]; push_cast; ring
    have hM_le1 : Real.exp (-(M : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg M))
    calc (Real.sqrt (2 * Real.pi))⁻¹ ^ β * Real.exp (-(β * ((u - 1 / 2) ^ 2 / 2)) + γ * u)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ β * Real.exp (-u) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ ^ β * Real.exp (-1)) * (Real.exp (-1)) ^ n *
            Real.exp (-(M : ℝ)) := by rw [hexp_pow]; ring
      _ ≤ ((Real.sqrt (2 * Real.pi))⁻¹ ^ β * Real.exp (-1)) * (Real.exp (-1)) ^ n * 1 :=
          mul_le_mul_of_nonneg_left hM_le1 (by positivity)
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ ^ β * Real.exp (-1)) * (Real.exp (-1)) ^ n := mul_one _
  have hbound_k : ∀ (k : ℤ) (n : ℕ), k ≠ 0 → |(k : ℝ)| = (n : ℝ) + 1 →
      f k ≤ (Real.sqrt (2 * Real.pi))⁻¹ ^ β *
        Real.exp (-(β * (((n : ℝ) + 1 - 1 / 2) ^ 2 / 2)) + γ * ((n : ℝ) + 1)) := by
    intro k n hne habs
    dsimp [f]
    have hle := gaussIntProb_le_of_ne_zero hne
    rw [habs] at hle ⊢
    calc gaussIntProb k ^ β * Real.exp (γ * ((n : ℝ) + 1))
        ≤ ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((((n : ℝ) + 1 - 1 / 2) ^ 2) / 2))) ^ β *
            Real.exp (γ * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (gaussIntProb_pos k).le hle hβ.le) (Real.exp_pos _).le
      _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ β *
            Real.exp (-(β * (((n : ℝ) + 1 - 1 / 2) ^ 2 / 2)) + γ * ((n : ℝ) + 1)) := by
          rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul, mul_assoc,
            ← Real.exp_add]
          congr 3; ring
  have hpos_nat : Summable fun n : ℕ ↦ f (n : ℤ) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ hf_nn _) (fun n ↦ hbound_k _ n (by omega) ?_) hnat_sum
    push_cast; exact abs_of_pos (by positivity)
  have hneg_nat : Summable fun n : ℕ ↦ f (-(n + 1 : ℕ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ hf_nn _) (fun n ↦ hbound_k _ n (by omega) ?_) hnat_sum
    push_cast; rw [abs_neg, abs_of_pos (by positivity)]
  exact Summable.of_nat_of_neg_add_one hpos_nat hneg_nat

private lemma abs_quad_diff_div_two_le {t : ℤ} {w z : ℝ} (hw : |w| ≤ 1 / 2)
    (hz : z ∈ Set.Icc ((t : ℝ) - 1 / 2) ((t : ℝ) + 1 / 2)) :
    |(z ^ 2 - ((t : ℝ) + w) ^ 2) / 2| ≤ |(t : ℝ)| + 1 / 2 := by
  have hw' := abs_le.mp hw
  have hdiff : |z - ((t : ℝ) + w)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hz.1, hw'.2], by linarith [hz.2, hw'.1]⟩
  have havg : |(z + ((t : ℝ) + w)) / 2| ≤ |(t : ℝ)| + 1 / 2 := by
    have hsub : |(z + ((t : ℝ) + w)) / 2 - (t : ℝ)| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [hz.1, hw'.1], by linarith [hz.2, hw'.2]⟩
    calc |(z + ((t : ℝ) + w)) / 2|
        = |((z + ((t : ℝ) + w)) / 2 - (t : ℝ)) + (t : ℝ)| := by ring_nf
      _ ≤ |(z + ((t : ℝ) + w)) / 2 - (t : ℝ)| + |(t : ℝ)| := abs_add_le _ _
      _ ≤ |(t : ℝ)| + 1 / 2 := by linarith
  rw [show (z ^ 2 - ((t : ℝ) + w) ^ 2) / 2 =
      (z - ((t : ℝ) + w)) * ((z + ((t : ℝ) + w)) / 2) by ring, abs_mul]
  calc |z - ((t : ℝ) + w)| * |(z + ((t : ℝ) + w)) / 2|
      ≤ 1 * (|(t : ℝ)| + 1 / 2) := mul_le_mul hdiff havg (abs_nonneg _) zero_le_one
    _ = |(t : ℝ)| + 1 / 2 := one_mul _

/-- Pointwise lower bound $e^{-(|t| + 1/2)} \mathbf{1}_{|w| \le 1/2} \le f_t(w)$ for the
fractional-part conditional density `gaussFracPDF`. -/
theorem le_gaussFracPDF (t : ℤ) (w : ℝ) :
    Real.exp (-(|(t : ℝ)| + 1 / 2)) * {v : ℝ | |v| ≤ 1 / 2}.indicator 1 w ≤ gaussFracPDF t w := by
  rw [gaussFracPDF_def]
  by_cases hw : |w| ≤ 1 / 2
  · have hmem : w ∈ {v : ℝ | |v| ≤ 1 / 2} := hw
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
      le_div_iff₀ (gaussIntProb_pos t), gaussIntProb_def]
    have hle := setIntegral_mono_on
      ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul (Real.exp (-(|(t : ℝ)| + 1 / 2))))
      (integrableOn_const_Icc ((t : ℝ) - 1 / 2) ((t : ℝ) + 1 / 2)
        (gaussianPDFReal 0 1 ((t : ℝ) + w)))
      measurableSet_Icc fun z hz ↦ by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one,
          TauCeti.Probability.gaussianPDFReal_zero_one, ← mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith [(abs_le.mp (abs_quad_diff_div_two_le hw hz)).1]
    rwa [integral_const_mul, setIntegral_const_unit_Icc (t : ℝ)] at hle
  · have hnot : w ∉ {v : ℝ | |v| ≤ 1 / 2} := hw
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot, mul_zero, zero_div]

/-- Pointwise upper bound $f_t(w) \le e^{|t| + 1/2} \mathbf{1}_{|w| \le 1/2}$ for the
fractional-part conditional density `gaussFracPDF`. -/
theorem gaussFracPDF_le (t : ℤ) (w : ℝ) :
    gaussFracPDF t w ≤ Real.exp (|(t : ℝ)| + 1 / 2) * {v : ℝ | |v| ≤ 1 / 2}.indicator 1 w := by
  rw [gaussFracPDF_def]
  by_cases hw : |w| ≤ 1 / 2
  · have hmem : w ∈ {v : ℝ | |v| ≤ 1 / 2} := hw
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
      div_le_iff₀ (gaussIntProb_pos t), gaussIntProb_def]
    have hle := setIntegral_mono_on
      (integrableOn_const_Icc ((t : ℝ) - 1 / 2) ((t : ℝ) + 1 / 2)
        (gaussianPDFReal 0 1 ((t : ℝ) + w)))
      ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul (Real.exp (|(t : ℝ)| + 1 / 2)))
      measurableSet_Icc fun z hz ↦ by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one,
          TauCeti.Probability.gaussianPDFReal_zero_one, ← mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith [(abs_le.mp (abs_quad_diff_div_two_le hw hz)).2]
    rwa [integral_const_mul, setIntegral_const_unit_Icc (t : ℝ)] at hle
  · have hnot : w ∉ {v : ℝ | |v| ≤ 1 / 2} := hw
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot, mul_zero, zero_div]

/-- At $t = 0$ and $w = 1/2$, $f_0(1/2) < 1$, confirming that the $e^{-1/2}$ factor in
`le_gaussFracPDF` cannot be omitted at $t = 0$. -/
theorem gaussFracPDF_zero_half_lt_one : gaussFracPDF 0 (1 / 2) < 1 := by
  rw [gaussFracPDF_def]
  have hmem : (1 / 2 : ℝ) ∈ {v : ℝ | |v| ≤ 1 / 2} := by norm_num
  rw [Set.indicator_of_mem hmem, Int.cast_zero, zero_add, div_lt_one (gaussIntProb_pos 0),
    gaussIntProb_def, Int.cast_zero, zero_sub, zero_add]
  let δ : ℝ := gaussianPDFReal 0 1 (1 / 4) - gaussianPDFReal 0 1 (1 / 2)
  have hδ : 0 < δ := by
    dsimp [δ]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one, sub_pos]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) (by positivity)
  let g : ℝ → ℝ := fun z ↦
    gaussianPDFReal 0 1 (1 / 2) + (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ δ) z
  have hint_ind : IntegrableOn
      ((Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ : ℝ ↦ δ))
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume :=
    ((integrableOn_const_Icc (-(1 / 4 : ℝ)) (1 / 4) δ).integrable_indicator
      measurableSet_Icc).integrableOn
  have hint_g : IntegrableOn g (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume :=
    (integrableOn_const_Icc (-(1 / 2 : ℝ)) (1 / 2) (gaussianPDFReal 0 1 (1 / 2))).add hint_ind
  have hle := setIntegral_mono_on hint_g
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc fun z hz ↦ by
      dsimp [g, δ]
      by_cases hz4 : z ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)
      · rw [Set.indicator_of_mem hz4, add_sub_cancel,
          TauCeti.Probability.gaussianPDFReal_zero_one,
          TauCeti.Probability.gaussianPDFReal_zero_one]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsq : z ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [hz4.1, hz4.2]
        linarith
      · rw [Set.indicator_of_notMem hz4, add_zero,
          TauCeti.Probability.gaussianPDFReal_zero_one,
          TauCeti.Probability.gaussianPDFReal_zero_one]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsq : z ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hz.1, hz.2]
        linarith
  have hint_eq : ∫ z in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), g z =
      gaussianPDFReal 0 1 (1 / 2) + δ / 2 := by
    dsimp [g]
    have hinter : Set.Icc (-(1 / 4 : ℝ)) (1 / 4) ∩ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) =
        Set.Icc (-(1 / 4 : ℝ)) (1 / 4) :=
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc (by norm_num) (by norm_num))
    rw [integral_add (integrableOn_const_Icc _ _ _) hint_ind,
      setIntegral_const, Measure.real, Real.volume_Icc,
      show (1 / 2 : ℝ) - -(1 / 2) = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul,
      integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc, hinter,
      setIntegral_const, Measure.real, Real.volume_Icc,
      show (1 / 4 : ℝ) - -(1 / 4) = 1 / 2 by ring,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    ring
  linarith

/-- Explicit positive constant $c_\alpha = p_0 e^{-1/2} > 0$ in the lower bound comparing Gaussian
and uniform $\alpha$-mutual information. -/
def awgnUniformLowerConst : ℝ → ℝ :=
  Function.const ℝ (gaussIntProb 0 * Real.exp (-(1 / 2 : ℝ)))

theorem awgnUniformLowerConst_def (α : ℝ) :
    awgnUniformLowerConst α = gaussIntProb 0 * Real.exp (-(1 / 2 : ℝ)) := by
  rfl

/-- `awgnUniformLowerConst α` is strictly positive for every $\alpha \in \mathbb{R}$. -/
theorem awgnUniformLowerConst_pos (α : ℝ) : 0 < awgnUniformLowerConst α := by
  rw [awgnUniformLowerConst_def]
  exact mul_pos (gaussIntProb_pos 0) (Real.exp_pos _)

/-- Explicit positive $\alpha$-dependent constant $C_\alpha > 0$ in the upper bound comparing
Gaussian and uniform $\alpha$-mutual information. -/
def awgnUniformUpperConst (α : ℝ) : ℝ :=
  if α ≤ 0 then 1
  else if α < 1 then
    (∑' t : ℤ, gaussIntProb t ^ α) ^ (1 / α - 1) *
      Real.exp (1 / 2) * ∑' t : ℤ, gaussIntProb t ^ α * Real.exp |(t : ℝ)|
  else
    Real.exp (1 / 2) * ∑' t : ℤ, gaussIntProb t * Real.exp |(t : ℝ)|

theorem awgnUniformUpperConst_def (α : ℝ) :
    awgnUniformUpperConst α =
      if α ≤ 0 then 1
      else if α < 1 then
        (∑' t : ℤ, gaussIntProb t ^ α) ^ (1 / α - 1) *
          Real.exp (1 / 2) * ∑' t : ℤ, gaussIntProb t ^ α * Real.exp |(t : ℝ)|
      else
        Real.exp (1 / 2) * ∑' t : ℤ, gaussIntProb t * Real.exp |(t : ℝ)| := by
  rfl

/-- `awgnUniformUpperConst α` is strictly positive for every $\alpha \in \mathbb{R}$. -/
theorem awgnUniformUpperConst_pos (α : ℝ) : 0 < awgnUniformUpperConst α := by
  rw [awgnUniformUpperConst_def]
  split_ifs with hle0 hlt1
  · exact one_pos
  · have hα0 : 0 < α := not_le.mp hle0
    have hs1 : Summable fun t : ℤ ↦ gaussIntProb t ^ α := by
      simpa using summable_gaussIntProb_rpow_mul_exp hα0 0
    have hs2 : Summable fun t : ℤ ↦ gaussIntProb t ^ α * Real.exp |(t : ℝ)| := by
      simpa using summable_gaussIntProb_rpow_mul_exp hα0 1
    have hp1 : 0 < ∑' t : ℤ, gaussIntProb t ^ α :=
      hs1.tsum_pos (fun t ↦ Real.rpow_nonneg (gaussIntProb_pos t).le α) 0
        (Real.rpow_pos_of_pos (gaussIntProb_pos 0) α)
    have hp2 : 0 < ∑' t : ℤ, gaussIntProb t ^ α * Real.exp |(t : ℝ)| :=
      hs2.tsum_pos (fun t ↦ mul_nonneg (Real.rpow_nonneg (gaussIntProb_pos t).le α)
        (Real.exp_pos _).le) 0
        (mul_pos (Real.rpow_pos_of_pos (gaussIntProb_pos 0) α) (Real.exp_pos _))
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hp1 _) (Real.exp_pos _)) hp2
  · have hs : Summable fun t : ℤ ↦ gaussIntProb t * Real.exp |(t : ℝ)| := by
      simpa using summable_gaussIntProb_rpow_mul_exp one_pos 1
    have hp : 0 < ∑' t : ℤ, gaussIntProb t * Real.exp |(t : ℝ)| :=
      hs.tsum_pos (fun t ↦ mul_nonneg (gaussIntProb_pos t).le (Real.exp_pos _).le) 0
        (mul_pos (gaussIntProb_pos 0) (Real.exp_pos _))
    exact mul_pos (Real.exp_pos _) hp

private lemma ennreal_rpow_add_le_add_rpow (a b : ℝ≥0∞) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (a + b) ^ α ≤ a ^ α + b ^ α := by
  by_cases htop : a + b = ∞
  · rcases ENNReal.add_eq_top.mp htop with rfl | rfl <;>
      simp [ENNReal.top_rpow_of_pos hα0]
  · by_cases h0 : a + b = 0
    · rcases add_eq_zero.mp h0 with ⟨rfl, rfl⟩
      simp [ENNReal.zero_rpow_of_pos hα0]
    · have ha1 : a / (a + b) ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
      have hb1 : b / (a + b) ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
      have hdiv_a : a / (a + b) ≤ (a / (a + b)) ^ α := by
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge ha1 hα1
      have hdiv_b : b / (a + b) ≤ (b / (a + b)) ^ α := by
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge hb1 hα1
      have h1 : 1 ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := by
        calc (1 : ℝ≥0∞) = (a + b) / (a + b) := (ENNReal.div_self h0 htop).symm
          _ = a / (a + b) + b / (a + b) := ENNReal.add_div
          _ ≤ (a / (a + b)) ^ α + (b / (a + b)) ^ α := add_le_add hdiv_a hdiv_b
      calc (a + b) ^ α = (a + b) ^ α * 1 := (mul_one _).symm
        _ ≤ (a + b) ^ α * ((a / (a + b)) ^ α + (b / (a + b)) ^ α) := mul_le_mul_right h1 _
        _ = (a + b) ^ α * (a / (a + b)) ^ α + (a + b) ^ α * (b / (a + b)) ^ α := mul_add _ _ _
        _ = a ^ α + b ^ α := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hα0.le,
              div_eq_mul_inv, div_eq_mul_inv, mul_left_comm (a + b) a,
              mul_left_comm (a + b) b, ENNReal.mul_inv_cancel h0 htop, mul_one, mul_one]

private lemma ennreal_tsum_rpow_le_tsum_rpow {ι : Type*} (b : ι → ℝ≥0∞) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    (∑' i, b i) ^ α ≤ ∑' i, b i ^ α := by
  have hfinset : ∀ s : Finset ι, (∑ i ∈ s, b i) ^ α ≤ ∑ i ∈ s, b i ^ α := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hα0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ennreal_rpow_add_le_add_rpow _ _ hα0 hα1).trans (add_le_add le_rfl ih)
  have hsup : ∑' i, b i ≤ (∑' i, b i ^ α) ^ (1 / α) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    calc ∑ i ∈ s, b i = ((∑ i ∈ s, b i) ^ α) ^ (1 / α) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one]
      _ ≤ (∑ i ∈ s, b i ^ α) ^ (1 / α) :=
          ENNReal.rpow_le_rpow (hfinset s) (one_div_nonneg.mpr hα0.le)
      _ ≤ (∑' i, b i ^ α) ^ (1 / α) :=
          ENNReal.rpow_le_rpow (sum_le_tsum s) (one_div_nonneg.mpr hα0.le)
  calc (∑' i, b i) ^ α ≤ ((∑' i, b i ^ α) ^ (1 / α)) ^ α := ENNReal.rpow_le_rpow hsup hα0.le
    _ = ∑' i, b i ^ α := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hα0.ne', ENNReal.rpow_one]

private lemma lintegral_Lp_tsum_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : ℤ → Ω → ℝ≥0∞) (hg : ∀ t, Measurable (g t)) {α : ℝ} (hα1 : 1 ≤ α) :
    (∫⁻ x, (∑' t : ℤ, g t x) ^ α ∂μ) ^ (1 / α) ≤
      ∑' t : ℤ, (∫⁻ x, g t x ^ α ∂μ) ^ (1 / α) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  let e : ℕ ≃ ℤ := (Denumerable.eqv ℤ).symm
  let s : ℕ → Finset ℤ := fun n ↦ (Finset.range n).map e.toEmbedding
  have hfinset : ∀ u : Finset ℤ,
      (∫⁻ x, (∑ t ∈ u, g t x) ^ α ∂μ) ^ (1 / α) ≤ ∑ t ∈ u, (∫⁻ x, g t x ^ α ∂μ) ^ (1 / α) := by
    intro u
    classical
    induction u using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, ENNReal.zero_rpow_of_pos hα0, lintegral_zero,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hα0), le_rfl]
    | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hm_u : Measurable fun x ↦ ∑ t ∈ u, g t x := Finset.measurable_sum u fun t _ ↦ hg t
      exact (ENNReal.lintegral_Lp_add_le (hg a).aemeasurable hm_u.aemeasurable hα1).trans
        (add_le_add le_rfl ih)
  let F : ℕ → Ω → ℝ≥0∞ := fun n x ↦ (∑ t ∈ s n, g t x) ^ α
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦
    (Finset.measurable_sum (s n) fun t _ ↦ hg t).pow_const α
  have hF_mono : Monotone F := fun m n hmn x ↦
    ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.map_subset_map.mpr (Finset.range_mono hmn))) hα0.le
  have hsup_eq : ∀ x, (⨆ n, F n x) = (∑' t : ℤ, g t x) ^ α := fun x ↦ by
    have hsum_eq : (⨆ n, ∑ t ∈ s n, g t x) = ∑' t : ℤ, g t x := by
      refine le_antisymm (iSup_le fun n ↦ sum_le_tsum (s n)) ?_
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun u ↦ ?_
      classical
      let N : ℕ := (u.image e.symm).sup id + 1
      have hu_sub : u ⊆ s N := by
        intro t ht
        rw [Finset.mem_map]
        refine ⟨e.symm t, Finset.mem_range.mpr ?_, e.apply_symm_apply t⟩
        have hle : e.symm t ≤ (u.image e.symm).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem e.symm ht)
        omega
      exact (Finset.sum_le_sum_of_subset hu_sub).trans (le_iSup (fun n ↦ ∑ t ∈ s n, g t x) N)
    rw [← hsum_eq]
    refine le_antisymm (iSup_le fun n ↦ ENNReal.rpow_le_rpow
      (le_iSup (fun m ↦ ∑ t ∈ s m, g t x) n) hα0.le) ?_
    have htend : Tendsto (fun n ↦ ∑ t ∈ s n, g t x) atTop (𝓝 (⨆ m, ∑ t ∈ s m, g t x)) :=
      tendsto_atTop_ciSup (fun m n hmn ↦ Finset.sum_le_sum_of_subset
        (Finset.map_subset_map.mpr (Finset.range_mono hmn))) ⟨⊤, fun _ _ ↦ le_top⟩
    have htend_pow : Tendsto (fun n ↦ F n x) atTop (𝓝 ((⨆ m, ∑ t ∈ s m, g t x) ^ α)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp htend
    have htend_sup : Tendsto (fun n ↦ F n x) atTop (𝓝 (⨆ n, F n x)) :=
      tendsto_atTop_ciSup (fun m n hmn ↦ hF_mono hmn x) ⟨⊤, fun _ _ ↦ le_top⟩
    exact (tendsto_nhds_unique htend_pow htend_sup).le
  let R : ℝ≥0∞ := ∑' t : ℤ, (∫⁻ x, g t x ^ α ∂μ) ^ (1 / α)
  have hle_R : ∫⁻ x, (∑' t : ℤ, g t x) ^ α ∂μ ≤ R ^ α := by
    simp_rw [← hsup_eq]
    rw [lintegral_iSup hF_meas hF_mono]
    refine iSup_le fun n ↦ ?_
    have hn : (∫⁻ x, F n x ∂μ) ^ (1 / α) ≤ R := (hfinset (s n)).trans (sum_le_tsum (s n))
    calc ∫⁻ x, F n x ∂μ = ((∫⁻ x, F n x ∂μ) ^ (1 / α)) ^ α := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hα0.ne', ENNReal.rpow_one]
      _ ≤ R ^ α := ENNReal.rpow_le_rpow hn hα0.le
  calc (∫⁻ x, (∑' t : ℤ, g t x) ^ α ∂μ) ^ (1 / α)
      ≤ (R ^ α) ^ (1 / α) := ENNReal.rpow_le_rpow hle_R (one_div_nonneg.mpr hα0.le)
    _ = R := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one]

private lemma discrete_jensen_rpow_inv_alpha (w a : ℤ → ℝ≥0∞) (hw : ∑' t : ℤ, w t = 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∑' t : ℤ, w t * a t) ^ (1 / α) ≤ ∑' t : ℤ, w t * a t ^ (1 / α) := by
  have hpq : (1 / α).HolderConjugate (1 / (1 - α)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨one_lt_one_div hα0 hα1, ?_⟩
    field_simp [hα0.ne', (sub_pos.mpr hα1).ne']; ring
  have hsplit : ∀ t : ℤ, w t * a t = (w t ^ α * a t) * w t ^ (1 - α) := fun t ↦ by
    by_cases hw0 : w t = 0
    · rw [hw0, zero_mul, ENNReal.zero_rpow_of_pos hα0, zero_mul, zero_mul]
    · have hwtop : w t ≠ ∞ := by
        intro htop
        have hle : w t ≤ ∑' i : ℤ, w i := le_tsum w t
        rw [htop, hw] at hle
        exact not_le_of_gt ENNReal.one_lt_top hle
      calc w t * a t = (w t ^ (α + (1 - α))) * a t := by
            rw [add_sub_cancel, ENNReal.rpow_one]
        _ = (w t ^ α * w t ^ (1 - α)) * a t := by
            rw [ENNReal.rpow_add _ _ hw0 hwtop]
        _ = (w t ^ α * a t) * w t ^ (1 - α) := by ring
  have hhold := ENNReal.inner_le_Lp_mul_Lq_tsum
    (fun t : ℤ ↦ w t ^ α * a t) (fun t : ℤ ↦ w t ^ (1 - α)) hpq
  simp_rw [← hsplit] at hhold
  have h1 : ∀ t : ℤ, (w t ^ α * a t) ^ (1 / α) = w t * a t ^ (1 / α) := fun t ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hα0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hα0.ne', ENNReal.rpow_one]
  have h2 : ∀ t : ℤ, (w t ^ (1 - α)) ^ (1 / (1 - α)) = w t := fun t ↦ by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (sub_pos.mpr hα1).ne', ENNReal.rpow_one]
  simp_rw [h1, h2, one_div_one_div] at hhold
  rw [hw, ENNReal.one_rpow, mul_one] at hhold
  calc (∑' t : ℤ, w t * a t) ^ (1 / α)
      ≤ ((∑' t : ℤ, w t * a t ^ (1 / α)) ^ α) ^ (1 / α) :=
        ENNReal.rpow_le_rpow hhold (one_div_nonneg.mpr hα0.le)
    _ = ∑' t : ℤ, w t * a t ^ (1 / α) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one]

private lemma lintegral_awgn_inv_sq_eq (P : Measure ℝ) [IsProbabilityMeasure P] {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    EReal.exp ((((α - 1) / α : ℝ) : EReal) * (awgnAlphaMI α P (ε ^ 2)⁻¹ : EReal)) =
      ENNReal.ofReal ε⁻¹ *
        ∫⁻ y, (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 ((y - x) / ε)) ^ α ∂P) ^
          (1 / α) ∂volume := by
  have hsnr : 0 < (ε ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hε)
  have hsqrt : Real.sqrt (ε ^ 2)⁻¹ = ε⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_sq hε.le]
  have hm : Measurable fun y : ℝ ↦
      (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 ((y - x) / ε)) ^ α ∂P) ^ (1 / α) := by
    have hm2 : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal 0 1 ((p.1 - p.2) / ε)) ^ α := by
      have hc : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2) / ε :=
        (continuous_fst.sub continuous_snd).div_const ε
      exact (ENNReal.measurable_ofReal.comp
        ((measurable_gaussianPDFReal 0 1).comp hc.measurable)).pow_const α
    exact hm2.lintegral_prod_right'.pow_const (1 / α)
  rw [ereal_exp_div_mul_awgnAlphaMI P hα0 hα1 hsnr, ← lintegral_const_mul _ hm]
  refine lintegral_congr fun y ↦ ?_
  have hpt : ∀ x : ℝ,
      ENNReal.ofReal ((Real.sqrt (ε ^ 2)⁻¹ *
        gaussianPDFReal 0 1 (Real.sqrt (ε ^ 2)⁻¹ * (y - x))) ^ α) =
        ENNReal.ofReal ε⁻¹ ^ α *
          ENNReal.ofReal (gaussianPDFReal 0 1 ((y - x) / ε)) ^ α := fun x ↦ by
    rw [hsqrt, show ε⁻¹ * (y - x) = (y - x) / ε by ring,
      Real.mul_rpow (inv_pos.mpr hε).le (gaussianPDFReal_nonneg 0 1 _),
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hε),
      ENNReal.ofReal_rpow_of_nonneg (gaussianPDFReal_nonneg 0 1 _) hα0.le]
  simp_rw [hpt]
  have hmx : Measurable fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 ((y - x) / ε)) ^ α := by
    have hc : Continuous fun x : ℝ ↦ (y - x) / ε := (continuous_const.sub continuous_id).div_const ε
    exact (ENNReal.measurable_ofReal.comp
      ((measurable_gaussianPDFReal 0 1).comp hc.measurable)).pow_const α
  rw [lintegral_const_mul _ hmx, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hα0.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hα0.ne', ENNReal.rpow_one]

private lemma lintegral_const_rpow_indicator_closedBallInf (P : Measure ℝ) {α : ℝ} (hα0 : 0 < α)
    (c y r : ℝ) :
    (∫⁻ x, ENNReal.ofReal c ^ α * (closedBallInf y r).indicator (1 : ℝ → ℝ≥0∞) x ∂P) ^ (1 / α) =
      ENNReal.ofReal c * P (closedBallInf y r) ^ (1 / α) := by
  have hpt : (fun x : ℝ ↦ ENNReal.ofReal c ^ α * (closedBallInf y r).indicator (1 : ℝ → ℝ≥0∞) x) =
      (closedBallInf y r).indicator (fun _ ↦ ENNReal.ofReal c ^ α) := by
    ext x
    by_cases hx : x ∈ closedBallInf y r
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  rw [hpt, lintegral_indicator_const (measurableSet_closedBallInf y r),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hα0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hα0.ne', ENNReal.rpow_one]

private lemma lintegral_gaussFracPDF_shifted_le (P : Measure ℝ) [SFinite P] {α ε : ℝ}
    (hα0 : 0 < α) (hε : 0 < ε) (t : ℤ) :
    ∫⁻ y, (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^
        (1 / α) ∂volume ≤
      ENNReal.ofReal (Real.exp (|(t : ℝ)| + 1 / 2)) *
        ∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume := by
  let G : ℝ → ℝ≥0∞ := fun u ↦
    (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((u - x) / ε)) ^ α ∂P) ^ (1 / α)
  have hshift : ∀ y : ℝ,
      (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^ (1 / α) =
        G (y - ε * (t : ℝ)) := fun y ↦ by
    dsimp [G]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    have heq : (y - x) / ε - (t : ℝ) = (y - ε * (t : ℝ) - x) / ε := by
      field_simp [hε.ne']; ring
    rw [heq]
  simp_rw [hshift]
  rw [lintegral_sub_right_eq_self G (ε * (t : ℝ)),
    ← lintegral_const_mul _ ((measurable_measure_closedBallInf P (ε / 2)).pow_const (1 / α))]
  refine lintegral_mono fun y ↦ ?_
  dsimp [G]
  have hpt : ∀ x : ℝ,
      ENNReal.ofReal (gaussFracPDF t ((y - x) / ε)) ^ α ≤
        ENNReal.ofReal (Real.exp (|(t : ℝ)| + 1 / 2)) ^ α *
          (closedBallInf y (ε / 2)).indicator (1 : ℝ → ℝ≥0∞) x := fun x ↦ by
    have hrpow := ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (gaussFracPDF_le t ((y - x) / ε))) hα0.le
    refine hrpow.trans ?_
    by_cases hx : x ∈ closedBallInf y (ε / 2)
    · have hw : |(y - x) / ε| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hε, div_le_iff₀ hε, abs_sub_comm]
        linarith [mem_closedBallInf_iff_abs_le.mp hx]
      have hmem : (y - x) / ε ∈ {v : ℝ | |v| ≤ 1 / 2} := hw
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx, Pi.one_apply, Pi.one_apply, mul_one,
        mul_one]
    · have hw : ¬ |(y - x) / ε| ≤ 1 / 2 := fun h ↦ hx (by
        rw [mem_closedBallInf_iff_abs_le]
        rw [abs_div, abs_of_pos hε, div_le_iff₀ hε, abs_sub_comm] at h
        linarith)
      have hnot : (y - x) / ε ∉ {v : ℝ | |v| ≤ 1 / 2} := hw
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx, mul_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos hα0, mul_zero]
  calc (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε)) ^ α ∂P) ^ (1 / α)
      ≤ (∫⁻ x, ENNReal.ofReal (Real.exp (|(t : ℝ)| + 1 / 2)) ^ α *
          (closedBallInf y (ε / 2)).indicator (1 : ℝ → ℝ≥0∞) x ∂P) ^ (1 / α) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (one_div_nonneg.mpr hα0.le)
    _ = ENNReal.ofReal (Real.exp (|(t : ℝ)| + 1 / 2)) *
          P (closedBallInf y (ε / 2)) ^ (1 / α) :=
        lintegral_const_rpow_indicator_closedBallInf P hα0 _ y (ε / 2)

/-- Two-sided exponential comparison between Gaussian $\alpha$-mutual information
$I_\alpha(\mathsf{X}; \mathsf{X} + \varepsilon \mathsf{Z})$ (`awgnAlphaMI α P (ε ^ 2)⁻¹`) and
uniform-noise $\alpha$-mutual information $I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon)$
(`uniformAlphaMI α P ε`) for all $\alpha \in (0, 1) \cup (1, \infty)$ and $\varepsilon > 0$. -/
theorem exp_div_mul_awgnAlphaMI_bounds_uniformAlphaMI (P : Measure ℝ) [IsProbabilityMeasure P]
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    ENNReal.ofReal (awgnUniformLowerConst α) *
        EReal.exp ((((α - 1) / α : ℝ) : EReal) * (uniformAlphaMI α P ε : EReal)) ≤
      EReal.exp ((((α - 1) / α : ℝ) : EReal) * (awgnAlphaMI α P (ε ^ 2)⁻¹ : EReal)) ∧
    EReal.exp ((((α - 1) / α : ℝ) : EReal) * (awgnAlphaMI α P (ε ^ 2)⁻¹ : EReal)) ≤
      ENNReal.ofReal (awgnUniformUpperConst α) *
        EReal.exp ((((α - 1) / α : ℝ) : EReal) * (uniformAlphaMI α P ε : EReal)) := by
  rw [ereal_exp_div_mul_uniformAlphaMI P hα0 hα1 hε, lintegral_awgn_inv_sq_eq P hα0 hα1 hε]
  let B : ℝ≥0∞ := ∫⁻ y, P (closedBallInf y (ε / 2)) ^ (1 / α) ∂volume
  have hm_x_pow : ∀ (t : ℤ) (y : ℝ), Measurable fun x : ℝ ↦
      ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α := fun t y ↦ by
    have hc : Continuous fun x : ℝ ↦ (y - x) / ε - (t : ℝ) :=
      ((continuous_const.sub continuous_id).div_const ε).sub continuous_const
    exact (ENNReal.measurable_ofReal.comp
      ((measurable_gaussFracPDF t).comp hc.measurable)).pow_const α
  have hm_frac : ∀ (t : ℤ) (y : ℝ), Measurable fun x : ℝ ↦
      ENNReal.ofReal (gaussIntProb t) *
        ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) := fun t y ↦ by
    have hc : Continuous fun x : ℝ ↦ (y - x) / ε - (t : ℝ) :=
      ((continuous_const.sub continuous_id).div_const ε).sub continuous_const
    exact measurable_const.mul
      (ENNReal.measurable_ofReal.comp ((measurable_gaussFracPDF t).comp hc.measurable))
  have hm_y : ∀ t : ℤ, Measurable fun y : ℝ ↦
      (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^ (1 / α) :=
    fun t ↦ by
      have hc : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2) / ε - (t : ℝ) :=
        ((continuous_fst.sub continuous_snd).div_const ε).sub continuous_const
      exact ((ENNReal.measurable_ofReal.comp
        ((measurable_gaussFracPDF t).comp hc.measurable)).pow_const
        α).lintegral_prod_right'.pow_const (1 / α)
  have hmix_le : ∀ u : ℝ, ENNReal.ofReal (gaussianPDFReal 0 1 u) ≤
      ∑' t : ℤ, ENNReal.ofReal (gaussIntProb t) *
        ENNReal.ofReal (gaussFracPDF t (u - (t : ℝ))) := fun u ↦ by
    let t₀ : ℤ := ⌊u + 1 / 2⌋
    have hw : |u - (t₀ : ℝ)| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [Int.floor_le (u + 1 / 2)],
        by linarith [Int.lt_floor_add_one (u + 1 / 2)]⟩
    have hmem : u - (t₀ : ℝ) ∈ {v : ℝ | |v| ≤ 1 / 2} := hw
    have heq : gaussIntProb t₀ * gaussFracPDF t₀ (u - (t₀ : ℝ)) = gaussianPDFReal 0 1 u := by
      rw [gaussFracPDF_def, Set.indicator_of_mem hmem,
        mul_div_cancel₀ _ (gaussIntProb_pos t₀).ne', add_sub_cancel]
    calc ENNReal.ofReal (gaussianPDFReal 0 1 u)
        = ENNReal.ofReal (gaussIntProb t₀) * ENNReal.ofReal (gaussFracPDF t₀ (u - (t₀ : ℝ))) := by
          rw [← ENNReal.ofReal_mul (gaussIntProb_pos t₀).le, heq]
      _ ≤ ∑' t : ℤ, ENNReal.ofReal (gaussIntProb t) *
            ENNReal.ofReal (gaussFracPDF t (u - (t : ℝ))) :=
          le_tsum (fun t : ℤ ↦ ENNReal.ofReal (gaussIntProb t) *
            ENNReal.ofReal (gaussFracPDF t (u - (t : ℝ)))) t₀
  constructor
  · rw [← mul_assoc, mul_comm (ENNReal.ofReal (awgnUniformLowerConst α)), mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul _ ((measurable_measure_closedBallInf P (ε / 2)).pow_const (1 / α))]
    refine lintegral_mono fun y ↦ ?_
    have hpt : ∀ x : ℝ,
        ENNReal.ofReal (awgnUniformLowerConst α) ^ α *
          (closedBallInf y (ε / 2)).indicator (1 : ℝ → ℝ≥0∞) x ≤
          ENNReal.ofReal (gaussianPDFReal 0 1 ((y - x) / ε)) ^ α := fun x ↦ by
      by_cases hx : x ∈ closedBallInf y (ε / 2)
      · have hw : |(y - x) / ε| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hε, div_le_iff₀ hε, abs_sub_comm]
          linarith [mem_closedBallInf_iff_abs_le.mp hx]
        have hmem : (y - x) / ε ∈ {v : ℝ | |v| ≤ 1 / 2} := hw
        have hlow := le_gaussFracPDF 0 ((y - x) / ε)
        rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, Int.cast_zero, abs_zero, zero_add,
          gaussFracPDF_def, Set.indicator_of_mem hmem, Int.cast_zero, zero_add,
          le_div_iff₀ (gaussIntProb_pos 0), mul_comm] at hlow
        rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, awgnUniformLowerConst_def]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hlow) hα0.le
      · rw [Set.indicator_of_notMem hx, mul_zero]; exact zero_le
    calc ENNReal.ofReal (awgnUniformLowerConst α) * P (closedBallInf y (ε / 2)) ^ (1 / α)
        = (∫⁻ x, ENNReal.ofReal (awgnUniformLowerConst α) ^ α *
            (closedBallInf y (ε / 2)).indicator (1 : ℝ → ℝ≥0∞) x ∂P) ^ (1 / α) :=
          (lintegral_const_rpow_indicator_closedBallInf P hα0 _ y (ε / 2)).symm
      _ ≤ (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 ((y - x) / ε)) ^ α ∂P) ^ (1 / α) :=
          ENNReal.rpow_le_rpow (lintegral_mono hpt) (one_div_nonneg.mpr hα0.le)
  · rw [← mul_assoc, mul_comm (ENNReal.ofReal (awgnUniformUpperConst α)), mul_assoc]
    refine mul_le_mul_right ?_ _
    rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
    · let CT : ℝ := ∑' t : ℤ, gaussIntProb t ^ α
      have hs1 : Summable fun t : ℤ ↦ gaussIntProb t ^ α := by
        simpa using summable_gaussIntProb_rpow_mul_exp hα0 0
      have hs2 : Summable fun t : ℤ ↦ gaussIntProb t ^ α * Real.exp |(t : ℝ)| := by
        simpa using summable_gaussIntProb_rpow_mul_exp hα0 1
      have hCT_pos : 0 < CT :=
        hs1.tsum_pos (fun t ↦ Real.rpow_nonneg (gaussIntProb_pos t).le α) 0
          (Real.rpow_pos_of_pos (gaussIntProb_pos 0) α)
      let ptilde : ℤ → ℝ := fun t ↦ gaussIntProb t ^ α / CT
      have hptilde_nn : ∀ t, 0 ≤ ptilde t := fun t ↦
        div_nonneg (Real.rpow_nonneg (gaussIntProb_pos t).le α) hCT_pos.le
      have hptilde_sum : ∑' t : ℤ, ENNReal.ofReal (ptilde t) = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hptilde_nn (hs1.div_const CT)]
        dsimp [ptilde]
        rw [tsum_div_const, div_self hCT_pos.ne', ENNReal.ofReal_one]
      have hpt_y : ∀ y : ℝ,
          (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 ((y - x) / ε)) ^ α ∂P) ^ (1 / α) ≤
            ∑' t : ℤ, (ENNReal.ofReal (CT ^ (1 / α)) * ENNReal.ofReal (ptilde t)) *
              (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^
                (1 / α) := fun y ↦ by
        have h1 : ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 ((y - x) / ε)) ^ α ∂P ≤
            ENNReal.ofReal CT *
              ∑' t : ℤ, ENNReal.ofReal (ptilde t) *
                ∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P := by
          calc ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 ((y - x) / ε)) ^ α ∂P
              ≤ ∫⁻ x, (∑' t : ℤ, ENNReal.ofReal (gaussIntProb t) *
                  ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ)))) ^ α ∂P :=
                lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hmix_le _) hα0.le
            _ ≤ ∫⁻ x, ∑' t : ℤ, (ENNReal.ofReal (gaussIntProb t) *
                  ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ)))) ^ α ∂P :=
                lintegral_mono fun x ↦ ennreal_tsum_rpow_le_tsum_rpow _ hα0 hlt1.le
            _ = ∑' t : ℤ, ∫⁻ x, (ENNReal.ofReal (gaussIntProb t) *
                  ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ)))) ^ α ∂P :=
                lintegral_tsum fun t ↦ ((hm_frac t y).pow_const α).aemeasurable
            _ = ENNReal.ofReal CT *
                  ∑' t : ℤ, ENNReal.ofReal (ptilde t) *
                    ∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P := by
                rw [← ENNReal.tsum_mul_left]
                refine tsum_congr fun t ↦ ?_
                simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le]
                rw [lintegral_const_mul _ (hm_x_pow t y), ← mul_assoc,
                  ENNReal.ofReal_rpow_of_pos (gaussIntProb_pos t),
                  ← ENNReal.ofReal_mul hCT_pos.le]
                congr 2
                dsimp [ptilde]
                exact (mul_div_cancel₀ _ hCT_pos.ne').symm
        calc (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 ((y - x) / ε)) ^ α ∂P) ^ (1 / α)
            ≤ (ENNReal.ofReal CT *
                ∑' t : ℤ, ENNReal.ofReal (ptilde t) *
                  ∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^
                (1 / α) := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hα0.le)
          _ = ENNReal.ofReal (CT ^ (1 / α)) *
                (∑' t : ℤ, ENNReal.ofReal (ptilde t) *
                  ∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^
                (1 / α) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hα0.le),
                ENNReal.ofReal_rpow_of_pos hCT_pos]
          _ ≤ ENNReal.ofReal (CT ^ (1 / α)) *
                ∑' t : ℤ, ENNReal.ofReal (ptilde t) *
                  (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^
                  (1 / α) :=
              mul_le_mul_right (discrete_jensen_rpow_inv_alpha _ _ hptilde_sum hα0 hlt1) _
          _ = ∑' t : ℤ, (ENNReal.ofReal (CT ^ (1 / α)) * ENNReal.ofReal (ptilde t)) *
                (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^
                  (1 / α) := by
              rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ ↦ (mul_assoc _ _ _).symm
      have hconst_eq : ∑' t : ℤ, (ENNReal.ofReal (CT ^ (1 / α)) * ENNReal.ofReal (ptilde t)) *
          ENNReal.ofReal (Real.exp (|(t : ℝ)| + 1 / 2)) =
          ENNReal.ofReal (awgnUniformUpperConst α) := by
        have hs_pt : Summable fun t : ℤ ↦
            (CT ^ (1 / α) * ptilde t) * Real.exp (|(t : ℝ)| + 1 / 2) := by
          have heq : (fun t : ℤ ↦ (CT ^ (1 / α) * ptilde t) * Real.exp (|(t : ℝ)| + 1 / 2)) =
              fun t : ℤ ↦ (CT ^ (1 / α) * Real.exp (1 / 2) / CT) *
                (gaussIntProb t ^ α * Real.exp |(t : ℝ)|) := by
            ext t; dsimp [ptilde]; rw [Real.exp_add]; ring
          rw [heq]; exact hs2.mul_left _
        have hterm : (fun t : ℤ ↦ (ENNReal.ofReal (CT ^ (1 / α)) * ENNReal.ofReal (ptilde t)) *
              ENNReal.ofReal (Real.exp (|(t : ℝ)| + 1 / 2))) =
            fun t : ℤ ↦ ENNReal.ofReal ((CT ^ (1 / α) * ptilde t) *
              Real.exp (|(t : ℝ)| + 1 / 2)) := by
          ext t
          rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hCT_pos _).le,
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_pos_of_pos hCT_pos _).le (hptilde_nn t))]
        rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
          (fun t ↦ mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hCT_pos _).le (hptilde_nn t))
            (Real.exp_pos _).le) hs_pt]
        congr 1
        simp only [awgnUniformUpperConst_def, not_le.mpr hα0, ↓reduceIte, hlt1]
        have heq : (fun t : ℤ ↦ (CT ^ (1 / α) * ptilde t) * Real.exp (|(t : ℝ)| + 1 / 2)) =
            fun t : ℤ ↦ (CT ^ (1 / α) * CT⁻¹ * Real.exp (1 / 2)) *
              (gaussIntProb t ^ α * Real.exp |(t : ℝ)|) := by
          ext t; dsimp [ptilde]; rw [Real.exp_add]; ring
        rw [heq, tsum_mul_left, ← Real.rpow_neg_one, ← Real.rpow_add hCT_pos, sub_eq_add_neg]
      calc ∫⁻ y, (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 ((y - x) / ε)) ^ α ∂P) ^
              (1 / α) ∂volume
          ≤ ∫⁻ y, ∑' t : ℤ, (ENNReal.ofReal (CT ^ (1 / α)) * ENNReal.ofReal (ptilde t)) *
              (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^
                (1 / α) ∂volume := lintegral_mono hpt_y
        _ = ∑' t : ℤ, (ENNReal.ofReal (CT ^ (1 / α)) * ENNReal.ofReal (ptilde t)) *
              ∫⁻ y, (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^
                (1 / α) ∂volume := by
            rw [lintegral_tsum (f := fun t y ↦
              (ENNReal.ofReal (CT ^ (1 / α)) * ENNReal.ofReal (ptilde t)) *
                (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^ (1 / α))
              fun t ↦ (measurable_const.mul (hm_y t)).aemeasurable]
            exact tsum_congr fun t ↦ lintegral_const_mul _ (hm_y t)
        _ ≤ ∑' t : ℤ, (ENNReal.ofReal (CT ^ (1 / α)) * ENNReal.ofReal (ptilde t)) *
              (ENNReal.ofReal (Real.exp (|(t : ℝ)| + 1 / 2)) * B) :=
            tsum_le_tsum fun t ↦
              mul_le_mul_right (lintegral_gaussFracPDF_shifted_le P hα0 hε t) _
        _ = (∑' t : ℤ, (ENNReal.ofReal (CT ^ (1 / α)) * ENNReal.ofReal (ptilde t)) *
              ENNReal.ofReal (Real.exp (|(t : ℝ)| + 1 / 2))) * B := by
            simp_rw [← mul_assoc]; rw [← ENNReal.tsum_mul_right]
        _ = ENNReal.ofReal (awgnUniformUpperConst α) * B := by rw [hconst_eq]
    · have hs : Summable fun t : ℤ ↦ gaussIntProb t * Real.exp |(t : ℝ)| := by
        simpa using summable_gaussIntProb_rpow_mul_exp one_pos 1
      have hpt_y : ∀ y : ℝ,
          (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 ((y - x) / ε)) ^ α ∂P) ^ (1 / α) ≤
            ∑' t : ℤ, ENNReal.ofReal (gaussIntProb t) *
              (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^
                (1 / α) := fun y ↦ by
        calc (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 ((y - x) / ε)) ^ α ∂P) ^ (1 / α)
            ≤ (∫⁻ x, (∑' t : ℤ, ENNReal.ofReal (gaussIntProb t) *
                ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ)))) ^ α ∂P) ^ (1 / α) :=
              ENNReal.rpow_le_rpow
                (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hmix_le _) hα0.le)
                (one_div_nonneg.mpr hα0.le)
          _ ≤ ∑' t : ℤ, (∫⁻ x, (ENNReal.ofReal (gaussIntProb t) *
                ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ)))) ^ α ∂P) ^ (1 / α) :=
              lintegral_Lp_tsum_le P _ (fun t ↦ hm_frac t y) hgt1.le
          _ = ∑' t : ℤ, ENNReal.ofReal (gaussIntProb t) *
                (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^
                  (1 / α) := by
              refine tsum_congr fun t ↦ ?_
              simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le]
              rw [lintegral_const_mul _ (hm_x_pow t y),
                ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hα0.le), ← ENNReal.rpow_mul,
                mul_one_div_cancel hα0.ne', ENNReal.rpow_one]
      have hconst_eq : ∑' t : ℤ, ENNReal.ofReal (gaussIntProb t) *
          ENNReal.ofReal (Real.exp (|(t : ℝ)| + 1 / 2)) =
          ENNReal.ofReal (awgnUniformUpperConst α) := by
        have hs_p : Summable fun t : ℤ ↦ gaussIntProb t * Real.exp (|(t : ℝ)| + 1 / 2) := by
          have heq : (fun t : ℤ ↦ gaussIntProb t * Real.exp (|(t : ℝ)| + 1 / 2)) =
              fun t : ℤ ↦ Real.exp (1 / 2) * (gaussIntProb t * Real.exp |(t : ℝ)|) := by
            ext t; rw [Real.exp_add]; ring
          rw [heq]; exact hs.mul_left _
        have hterm : (fun t : ℤ ↦ ENNReal.ofReal (gaussIntProb t) *
              ENNReal.ofReal (Real.exp (|(t : ℝ)| + 1 / 2))) =
            fun t : ℤ ↦ ENNReal.ofReal (gaussIntProb t * Real.exp (|(t : ℝ)| + 1 / 2)) := by
          ext t; exact (ENNReal.ofReal_mul (gaussIntProb_pos t).le).symm
        rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
          (fun t ↦ mul_nonneg (gaussIntProb_pos t).le (Real.exp_pos _).le) hs_p]
        congr 1
        simp only [awgnUniformUpperConst_def, not_le.mpr hα0, ↓reduceIte, not_lt.mpr hgt1.le]
        have heq : (fun t : ℤ ↦ gaussIntProb t * Real.exp (|(t : ℝ)| + 1 / 2)) =
            fun t : ℤ ↦ Real.exp (1 / 2) * (gaussIntProb t * Real.exp |(t : ℝ)|) := by
          ext t; rw [Real.exp_add]; ring
        rw [heq, tsum_mul_left]
      calc ∫⁻ y, (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 ((y - x) / ε)) ^ α ∂P) ^
              (1 / α) ∂volume
          ≤ ∫⁻ y, ∑' t : ℤ, ENNReal.ofReal (gaussIntProb t) *
              (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^
                (1 / α) ∂volume := lintegral_mono hpt_y
        _ = ∑' t : ℤ, ENNReal.ofReal (gaussIntProb t) *
              ∫⁻ y, (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^
                (1 / α) ∂volume := by
            rw [lintegral_tsum (f := fun t y ↦
              ENNReal.ofReal (gaussIntProb t) *
                (∫⁻ x, ENNReal.ofReal (gaussFracPDF t ((y - x) / ε - (t : ℝ))) ^ α ∂P) ^ (1 / α))
              fun t ↦ (measurable_const.mul (hm_y t)).aemeasurable]
            exact tsum_congr fun t ↦ lintegral_const_mul _ (hm_y t)
        _ ≤ ∑' t : ℤ, ENNReal.ofReal (gaussIntProb t) *
              (ENNReal.ofReal (Real.exp (|(t : ℝ)| + 1 / 2)) * B) :=
            tsum_le_tsum fun t ↦
              mul_le_mul_right (lintegral_gaussFracPDF_shifted_le P hα0 hε t) _
        _ = (∑' t : ℤ, ENNReal.ofReal (gaussIntProb t) *
              ENNReal.ofReal (Real.exp (|(t : ℝ)| + 1 / 2))) * B := by
            simp_rw [← mul_assoc]; rw [← ENNReal.tsum_mul_right]
        _ = ENNReal.ofReal (awgnUniformUpperConst α) * B := by rw [hconst_eq]

/-- For every $\alpha \in (0, 1) \cup (1, \infty)$ and $\varepsilon > 0$,
`awgnAlphaMI α P (ε ^ 2)⁻¹` is finite if and only if `uniformAlphaMI α P ε` is finite. -/
theorem awgnAlphaMI_lt_top_iff_uniformAlphaMI_lt_top (P : Measure ℝ) [IsProbabilityMeasure P]
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    awgnAlphaMI α P (ε ^ 2)⁻¹ < ∞ ↔ uniformAlphaMI α P ε < ∞ := by
  have hsnr : 0 < (ε ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hε)
  rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
  · exact ⟨fun _ ↦ uniformAlphaMI_lt_top_of_lt_one P hα0 hlt1 hε,
      fun _ ↦ awgnAlphaMI_lt_top_of_hasTiltedOutputPDF P hα0 hα1 hsnr
        (hasTiltedOutputPDF_of_lt_one P hα0 hlt1 hsnr)⟩
  · obtain ⟨hlo, hup⟩ := exp_div_mul_awgnAlphaMI_bounds_uniformAlphaMI P hα0 hα1 hε
    have hdiv_pos : 0 < (α - 1) / α := div_pos (sub_pos.mpr hgt1) hα0
    have hc0 : ENNReal.ofReal (awgnUniformLowerConst α) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (awgnUniformLowerConst_pos α)).ne'
    constructor
    · intro hfin_g
      by_contra htop_u
      rw [not_lt, top_le_iff] at htop_u
      rw [htop_u, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hdiv_pos, EReal.exp_top,
        ENNReal.mul_top hc0, top_le_iff] at hlo
      rw [← ENNReal.ofReal_toReal hfin_g.ne, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, EReal.exp_coe] at hlo
      exact ENNReal.ofReal_ne_top hlo
    · intro hfin_u
      by_contra htop_g
      rw [not_lt, top_le_iff] at htop_g
      rw [htop_g, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hdiv_pos, EReal.exp_top,
        top_le_iff] at hup
      rw [← ENNReal.ofReal_toReal hfin_u.ne, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul, EReal.exp_coe] at hup
      exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hup

/-- Finite real `Real.exp` comparison between `awgnAlphaMI α P (ε ^ 2)⁻¹` and
`uniformAlphaMI α P ε` whenever `awgnAlphaMI α P (ε ^ 2)⁻¹ < ∞`. -/
theorem real_exp_div_mul_awgnAlphaMI_bounds_uniformAlphaMI (P : Measure ℝ)
    [IsProbabilityMeasure P] {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hε : 0 < ε)
    (hfin : awgnAlphaMI α P (ε ^ 2)⁻¹ < ∞) :
    awgnUniformLowerConst α *
        Real.exp (((α - 1) / α) * (uniformAlphaMI α P ε).toReal) ≤
      Real.exp (((α - 1) / α) * (awgnAlphaMI α P (ε ^ 2)⁻¹).toReal) ∧
    Real.exp (((α - 1) / α) * (awgnAlphaMI α P (ε ^ 2)⁻¹).toReal) ≤
      awgnUniformUpperConst α *
        Real.exp (((α - 1) / α) * (uniformAlphaMI α P ε).toReal) := by
  have hfin_u : uniformAlphaMI α P ε < ∞ :=
    (awgnAlphaMI_lt_top_iff_uniformAlphaMI_lt_top P hα0 hα1 hε).mp hfin
  obtain ⟨hlo, hup⟩ := exp_div_mul_awgnAlphaMI_bounds_uniformAlphaMI P hα0 hα1 hε
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_toReal hfin_u.ne,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg, max_eq_left ENNReal.toReal_nonneg,
    ← EReal.coe_mul, ← EReal.coe_mul, EReal.exp_coe, EReal.exp_coe,
    ← ENNReal.ofReal_mul (awgnUniformLowerConst_pos α).le] at hlo
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_toReal hfin_u.ne,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg, max_eq_left ENNReal.toReal_nonneg,
    ← EReal.coe_mul, ← EReal.coe_mul, EReal.exp_coe, EReal.exp_coe,
    ← ENNReal.ofReal_mul (awgnUniformUpperConst_pos α).le] at hup
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hlo,
    (ENNReal.ofReal_le_ofReal_iff
      (mul_pos (awgnUniformUpperConst_pos α) (Real.exp_pos _)).le).mp hup⟩

end

end Papers.arxiv_2604_10922
