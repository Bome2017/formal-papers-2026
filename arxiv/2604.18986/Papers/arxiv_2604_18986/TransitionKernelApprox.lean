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
public import Papers.arxiv_2604_18986.NoncentralChiSqLemma
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Proposition 1 Transition Kernel Approximation and Appendix Derivation (arXiv:2604.18986v1)

This module formalizes Section III, **Proposition 1** (Eqs. (8)–(10)) and the **Appendix: Proof of
Proposition 1** (Eqs. (12)–(17)) of *A Tight Channel-Capacity Lower Bound for the Simultaneous
Wireless Information and Power Transfer Integrated Receiver* (`arXiv:2604.18986v1`, Ntontin &
Chatzinotas, 2026), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_18986.propOneA2`, `Papers.arxiv_2604_18986.propOneA4`,
  `Papers.arxiv_2604_18986.propOneMuU`, `Papers.arxiv_2604_18986.propOneVarU`,
  `Papers.arxiv_2604_18986.rectifierPoly_eq_normalized`: Proposition 1 normalized rectifier
  coefficients $a_2, a_4$ and Stage-1 moment parameters $\mu_u, \sigma_u^2$ (Eq. (10)).
* `Papers.arxiv_2604_18986.map_scaledNormSq_thermalNoiseLaw`,
  `Papers.arxiv_2604_18986.map_normSq_thermalNoiseLaw`,
  `Papers.arxiv_2604_18986.integral_stageOneNoncentrality_eq`,
  `Papers.arxiv_2604_18986.noncentralChiSquaredPDFReal_two_eq_besselI_zero`: Stage-1 exact
  $\chi'^2_2$ law of
  $\frac{2}{G_{\mathrm{LNA}} P_{\mathrm{th}}} |\sqrt{u} + \tilde{n}_{\mathrm{th}}|^2$,
  mean SNR identity (Eq. (12)), and exact modified-Bessel $I_0$ density formula.
* `Papers.arxiv_2604_18986.propOneNoncentrality`, `Papers.arxiv_2604_18986.propOneMeanZ`,
  `Papers.arxiv_2604_18986.propOneVarZ`, `Papers.arxiv_2604_18986.propOneVarY`,
  `Papers.arxiv_2604_18986.map_quad_gaussianReal_eq_affine_noncentralChiSqOne`,
  `Papers.arxiv_2604_18986.integral_quad_gaussianReal_eq_propOneMeanZ`,
  `Papers.arxiv_2604_18986.variance_quad_gaussianReal_eq_propOneVarZ`: Stage-2 completing the
  square (Eq. (13)), repaired noncentrality
  $s_u = \frac{(2 a_4 \mu_u + a_2)^2}{4 a_4^2 \sigma_u^2}$ (repaired Eqs. (9) and (14)), and
  exact Gaussian-quadratic mean and variance matching.
* `Papers.arxiv_2604_18986.one_div_four_add_lt_propOneNoncentrality`,
  `Papers.arxiv_2604_18986.propOneNoncentrality_ge_linear`,
  `Papers.arxiv_2604_18986.tendsto_propOneNoncentrality_atTop`,
  `Papers.arxiv_2604_18986.integral_propOneNoncentrality_bounds`: linear growth of $s_u$ and
  expected noncentrality scaling $\mathbb{E}[s_u]$ with $P_r / P_{\mathrm{th}}$ (Eq. (15)).
* `Papers.arxiv_2604_18986.propOnePrintedS`, `Papers.arxiv_2604_18986.propOnePrintedMeanY`,
  `Papers.arxiv_2604_18986.propOnePrintedVarY`,
  `Papers.arxiv_2604_18986.propOnePrintedS_ne_noncentrality_tableOne`,
  `Papers.arxiv_2604_18986.propOnePrintedMeanY_ne_exact_tableOne`,
  `Papers.arxiv_2604_18986.propOnePrintedVarY_ne_exact_tableOne`: counterexamples on Table I
  parameters refuting the omitted square on $a_4$ in the printed denominator $4 a_4 \sigma_u^2$.
* `Papers.arxiv_2604_18986.propOneZLaw`, `Papers.arxiv_2604_18986.propOneTransitionLaw`,
  `Papers.arxiv_2604_18986.propOneKernel`, `Papers.arxiv_2604_18986.propOneTransitionPDFReal`,
  `Papers.arxiv_2604_18986.propOneZLaw_conv_rectifierNoiseLaw`,
  `Papers.arxiv_2604_18986.propOneTransitionPDFReal_eq_formula`,
  `Papers.arxiv_2604_18986.propOneKernel_eq_withDensity`,
  `Papers.arxiv_2604_18986.tendsto_ks_quad_gaussian_propOneZLaw`: Stage-3 Gaussian convolution
  (Eqs. (16)–(17)), Proposition 1 Markov transition kernel and density (Eq. (8)), and Stage-2
  Kolmogorov–Smirnov asymptotic normality as $u \to \infty$.

## Source correspondence

* Compiled source `WPTCE_2026_Submission_without_ACK.tex`
  (`arXiv:2604.18986v1`), Section III, Proposition 1 (lines 397–420, Eqs. (8)–(10)) and Appendix
  (lines 496–523, Eqs. (12)–(17)).

## Formalization Notes

* In Eqs. (9) and (14) (lines 405–406 and 508 of `WPTCE_2026_Submission_without_ACK.tex`), the
  noncentrality denominator is printed as $4 a_4 \sigma_u^2$ instead of $4 a_4^2 \sigma_u^2$.
  Completing the square on $a_2 W + a_4 W^2$ for $W \sim \mathcal{N}(\mu_u, \sigma_u^2)$ yields
  $U_1 = \frac{W + a_2 / (2 a_4)}{\sigma_u} \sim
  \mathcal{N}\!\left(\frac{2 a_4 \mu_u + a_2}{2 a_4 \sigma_u}, 1\right)$
  whose squared mean is $s_u = \frac{(2 a_4 \mu_u + a_2)^2}{4 a_4^2 \sigma_u^2}$; the printed
  denominator is dimensionally inconsistent and fails to match $\mathbb{E}[a_2 W + a_4 W^2]$ and
  $\mathrm{Var}(a_2 W + a_4 W^2)$ whenever $a_4 \neq 1$, as refuted on Table I parameters by
  `propOnePrintedS_ne_noncentrality_tableOne`, `propOnePrintedMeanY_ne_exact_tableOne`, and
  `propOnePrintedVarY_ne_exact_tableOne`.
* In the Appendix prose (lines 502–504), $h = |\sqrt{u} + \tilde{n}_{\mathrm{th}}|^2$ is described
  as having mean $\mu_u$ and variance $\sigma_u^2$, whereas $\mu_u$ and $\sigma_u^2$ in Eq. (10)
  are the mean and variance of the normalized variable
  $W = \frac{2}{G_{\mathrm{LNA}} P_{\mathrm{th}}} h$ for which $k_2 h + k_4 h^2 = a_2 W + a_4 W^2$
  (`rectifierPoly_eq_normalized`); and in Eq. (17) (line 520), the exponent writes
  $(z - \mu_{z_u})^2$ in place of $(y_{\mathrm{DC}} - \mu_{z_u})^2$.
-/

public section

namespace Papers.arxiv_2604_18986

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal

/-! ### 1. Normalized coefficients and Stage-1 noncentral chi-squared law -/

/-- Normalized second-order coefficient
$a_2 = k_2 G_{\mathrm{LNA}} P_{\mathrm{th}} / 2$. -/
noncomputable def propOneA2 (p : SwiptParams) : ℝ :=
  k2 p * p.lnaGain * thermalNoisePower p / 2

/-- Definitional unfolding of `propOneA2`. -/
theorem propOneA2_def (p : SwiptParams) :
    propOneA2 p = k2 p * p.lnaGain * thermalNoisePower p / 2 := by
  rfl

/-- Normalized fourth-order coefficient
$a_4 = k_4 (G_{\mathrm{LNA}} P_{\mathrm{th}} / 2)^2$. -/
noncomputable def propOneA4 (p : SwiptParams) : ℝ :=
  k4 p * (p.lnaGain * thermalNoisePower p / 2) ^ 2

/-- Definitional unfolding of `propOneA4`. -/
theorem propOneA4_def (p : SwiptParams) :
    propOneA4 p = k4 p * (p.lnaGain * thermalNoisePower p / 2) ^ 2 := by
  rfl

/-- Stage-1 normalized mean parameter
$\mu_u = 2 + \frac{2}{G_{\mathrm{LNA}} P_{\mathrm{th}}} u$. -/
noncomputable def propOneMuU (p : SwiptParams) (u : ℝ) : ℝ :=
  2 + 2 / (p.lnaGain * thermalNoisePower p) * u

/-- Definitional unfolding of `propOneMuU`. -/
theorem propOneMuU_def (p : SwiptParams) (u : ℝ) :
    propOneMuU p u = 2 + 2 / (p.lnaGain * thermalNoisePower p) * u := by
  rfl

/-- Stage-1 normalized variance parameter
$\sigma_u^2 = 2 \left(2 + 2 \frac{2}{G_{\mathrm{LNA}} P_{\mathrm{th}}} u\right)$. -/
noncomputable def propOneVarU (p : SwiptParams) (u : ℝ) : ℝ :=
  2 * (2 + 2 * (2 / (p.lnaGain * thermalNoisePower p) * u))

/-- Definitional unfolding of `propOneVarU`. -/
theorem propOneVarU_def (p : SwiptParams) (u : ℝ) :
    propOneVarU p u = 2 * (2 + 2 * (2 / (p.lnaGain * thermalNoisePower p) * u)) := by
  rfl

/-- Positivity of `propOneA2 p` under `p.Pos`. -/
theorem propOneA2_pos {p : SwiptParams} (hp : p.Pos) : 0 < propOneA2 p := by
  rw [propOneA2_def]
  have hk2 := k2_pos hp
  have hg := hp.lnaGain
  have hth := thermalNoisePower_pos hp
  positivity

/-- Positivity of `propOneA4 p` under `p.Pos`. -/
theorem propOneA4_pos {p : SwiptParams} (hp : p.Pos) : 0 < propOneA4 p := by
  rw [propOneA4_def]
  have hk4 := k4_pos hp
  have hg := hp.lnaGain
  have hth := thermalNoisePower_pos hp
  positivity

/-- Positivity of `propOneMuU p u` for `0 ≤ u` under `p.Pos`. -/
theorem propOneMuU_pos {p : SwiptParams} (hp : p.Pos) {u : ℝ} (hu : 0 ≤ u) :
    0 < propOneMuU p u := by
  rw [propOneMuU_def]
  have hg := hp.lnaGain
  have hth := thermalNoisePower_pos hp
  positivity

/-- Positivity of `propOneVarU p u` for `0 ≤ u` under `p.Pos`. -/
theorem propOneVarU_pos {p : SwiptParams} (hp : p.Pos) {u : ℝ} (hu : 0 ≤ u) :
    0 < propOneVarU p u := by
  rw [propOneVarU_def]
  have hg := hp.lnaGain
  have hth := thermalNoisePower_pos hp
  positivity

/-- Normalization identity bridging $h = |\sqrt{u} + \tilde{n}_{\mathrm{th}}|^2$ and
$W = \frac{2}{G_{\mathrm{LNA}} P_{\mathrm{th}}} h$: for all $h \in \mathbb{R}$,
$k_2 h + k_4 h^2 = a_2 W + a_4 W^2$. -/
theorem rectifierPoly_eq_normalized {p : SwiptParams} (hp : p.Pos) (h : ℝ) :
    k2 p * h + k4 p * h ^ 2 =
      propOneA2 p * (2 / (p.lnaGain * thermalNoisePower p) * h) +
        propOneA4 p * (2 / (p.lnaGain * thermalNoisePower p) * h) ^ 2 := by
  rw [propOneA2_def, propOneA4_def]
  have hg : p.lnaGain ≠ 0 := hp.lnaGain.ne'
  have hth : thermalNoisePower p ≠ 0 := (thermalNoisePower_pos hp).ne'
  field_simp [hg, hth]

private lemma map_add_sq_prod_gaussianReal_one (m₀ : ℝ) :
    ((gaussianReal m₀ 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) =
      noncentralChiSquaredMeasure 2 (‖m₀‖₊ ^ 2) := by
  let μ : Fin 2 → Measure ℝ := fun i ↦ gaussianReal (![m₀, 0] i) 1
  have hpi : (Measure.pi μ).map MeasurableEquiv.finTwoArrow =
      (gaussianReal m₀ 1).prod (gaussianReal 0 1) := by
    have hvec : ![gaussianReal m₀ 1, gaussianReal 0 1] = μ := by
      ext i
      fin_cases i <;> rfl
    rw [← hvec]
    exact (measurePreserving_finTwoArrow_vec (gaussianReal m₀ 1) (gaussianReal 0 1)).map_eq
  rw [← hpi, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  have hfn : ((fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) ∘ MeasurableEquiv.finTwoArrow) =
      fun x : Fin 2 → ℝ ↦ ∑ i : Fin 2, x i ^ 2 := by
    funext x
    simp [Fin.sum_univ_two]
  rw [hfn, map_sum_sq_pi_gaussianReal_noncentral (fun i : Fin 2 ↦ ![m₀, 0] i)]
  simp [Fin.sum_univ_two]

/-- **Stage 1 Exact Law**: For fixed power $u \ge 0$ under `p.Pos`, the scaled squared envelope
$\frac{2}{G_{\mathrm{LNA}} P_{\mathrm{th}}} |\sqrt{u} + \tilde{n}_{\mathrm{th}}|^2$ under
$\tilde{n}_{\mathrm{th}} \sim \mathcal{CN}(0, G_{\mathrm{LNA}} P_{\mathrm{th}})$ has exact
noncentral chi-squared distribution with $2$ degrees of freedom and noncentrality
$\frac{2}{G_{\mathrm{LNA}} P_{\mathrm{th}}} u$. -/
theorem map_scaledNormSq_thermalNoiseLaw {p : SwiptParams} (hp : p.Pos) {u : ℝ} (hu : 0 ≤ u) :
    (thermalNoiseLaw p).map
        (fun z : ℂ ↦ 2 / (p.lnaGain * thermalNoisePower p) * ‖(√u : ℂ) + z‖ ^ 2) =
      noncentralChiSquaredMeasure 2 ((2 / (p.lnaGain * thermalNoisePower p) * u).toNNReal) := by
  have hgth_pos : 0 < p.lnaGain * thermalNoisePower p :=
    mul_pos hp.lnaGain (thermalNoisePower_pos hp)
  set v₀ : ℝ := p.lnaGain * thermalNoisePower p / 2
  have hv₀_pos : 0 < v₀ := div_pos hgth_pos zero_lt_two
  set σ₀ : ℝ := √v₀
  have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos.mpr hv₀_pos
  have hσ₀_sq : σ₀ ^ 2 = v₀ := Real.sq_sqrt hv₀_pos.le
  have hscale : 2 / (p.lnaGain * thermalNoisePower p) = σ₀⁻¹ ^ 2 := by
    rw [inv_pow, hσ₀_sq]
    dsimp [v₀]
    field_simp [hgth_pos.ne']
  have hdecomp :
      (fun z : ℂ ↦ 2 / (p.lnaGain * thermalNoisePower p) * ‖(√u : ℂ) + z‖ ^ 2) =
        (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) ∘
          Prod.map (fun x : ℝ ↦ σ₀⁻¹ * √u + σ₀⁻¹ * x) (fun y : ℝ ↦ σ₀⁻¹ * y) ∘
          (fun z : ℂ ↦ (z.re, z.im)) := by
    funext z
    simp only [Function.comp_apply, Prod.map_apply, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add, hscale]
    ring
  rw [hdecomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), map_re_im_thermalNoiseLaw,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  have hvar_one : NNReal.mk (σ₀⁻¹ ^ 2) (sq_nonneg _) * v₀.toNNReal = 1 := by
    apply NNReal.coe_injective
    push_cast
    rw [Real.coe_toNNReal _ hv₀_pos.le, inv_pow, hσ₀_sq, inv_mul_cancel₀ hv₀_pos.ne']
  have hmap_im :
      (gaussianReal 0 v₀.toNNReal).map (fun y : ℝ ↦ σ₀⁻¹ * y) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul, mul_zero, hvar_one]
  have hmap_re :
      (gaussianReal 0 v₀.toNNReal).map (fun x : ℝ ↦ σ₀⁻¹ * √u + σ₀⁻¹ * x) =
        gaussianReal (σ₀⁻¹ * √u) 1 := by
    have hcomp : (fun x : ℝ ↦ σ₀⁻¹ * √u + σ₀⁻¹ * x) =
        (fun x : ℝ ↦ σ₀⁻¹ * √u + x) ∘ (fun x : ℝ ↦ σ₀⁻¹ * x) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap_im,
      gaussianReal_map_const_add, zero_add]
  rw [hmap_re, hmap_im, map_add_sq_prod_gaussianReal_one]
  congr 1
  apply NNReal.coe_injective
  rw [NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hu, ← hscale,
    Real.coe_toNNReal _ (mul_nonneg (div_nonneg zero_le_two hgth_pos.le) hu)]

/-- Unnormalized Stage-1 law: $|\sqrt{u} + \tilde{n}_{\mathrm{th}}|^2$ is the pushforward of
$\chi'^2_2\!\left(\frac{2}{G_{\mathrm{LNA}} P_{\mathrm{th}}} u\right)$ under scaling by
$G_{\mathrm{LNA}} P_{\mathrm{th}} / 2$. -/
theorem map_normSq_thermalNoiseLaw {p : SwiptParams} (hp : p.Pos) {u : ℝ} (hu : 0 ≤ u) :
    (thermalNoiseLaw p).map (fun z : ℂ ↦ ‖(√u : ℂ) + z‖ ^ 2) =
      (noncentralChiSquaredMeasure 2
          ((2 / (p.lnaGain * thermalNoisePower p) * u).toNNReal)).map
        (fun w : ℝ ↦ p.lnaGain * thermalNoisePower p / 2 * w) := by
  rw [← map_scaledNormSq_thermalNoiseLaw hp hu, Measure.map_map (by fun_prop) (by fun_prop)]
  have hg : p.lnaGain ≠ 0 := hp.lnaGain.ne'
  have hth : thermalNoisePower p ≠ 0 := (thermalNoisePower_pos hp).ne'
  congr 1
  funext z
  simp only [Function.comp_apply]
  field_simp [hg, hth]

/-- Exact mean of the Stage-1 $\chi'^2_2$ law equals `propOneMuU p u`. -/
theorem integral_stageOneChiSq_eq_propOneMuU {p : SwiptParams} (hp : p.Pos) {u : ℝ}
    (hu : 0 ≤ u) :
    ∫ w : ℝ, w ∂noncentralChiSquaredMeasure 2
        ((2 / (p.lnaGain * thermalNoisePower p) * u).toNNReal) =
      propOneMuU p u := by
  have hgth_pos : 0 < p.lnaGain * thermalNoisePower p :=
    mul_pos hp.lnaGain (thermalNoisePower_pos hp)
  rw [lemmaOne_mean_two, propOneMuU_def,
    Real.coe_toNNReal _ (mul_nonneg (div_nonneg zero_le_two hgth_pos.le) hu)]

/-- Exact variance of the Stage-1 $\chi'^2_2$ law equals `propOneVarU p u`. -/
theorem variance_stageOneChiSq_eq_propOneVarU {p : SwiptParams} (hp : p.Pos) {u : ℝ}
    (hu : 0 ≤ u) :
    variance id (noncentralChiSquaredMeasure 2
        ((2 / (p.lnaGain * thermalNoisePower p) * u).toNNReal)) =
      propOneVarU p u := by
  have hgth_pos : 0 < p.lnaGain * thermalNoisePower p :=
    mul_pos hp.lnaGain (thermalNoisePower_pos hp)
  rw [lemmaOne_variance_two, propOneVarU_def,
    Real.coe_toNNReal _ (mul_nonneg (div_nonneg zero_le_two hgth_pos.le) hu)]

/-- For every admissible power input law $\nu \in \mathrm{swiptPowerInputSet}(p)$,
the expected Stage-1 noncentrality parameter satisfies
$\mathbb{E}\!\left[\frac{2}{G_{\mathrm{LNA}} P_{\mathrm{th}}} u\right] =
2 \frac{P_r}{P_{\mathrm{th}}}$. -/
theorem integral_stageOneNoncentrality_eq {p : SwiptParams} (hp : p.Pos) {ν : Measure ℝ}
    (hν : ν ∈ swiptPowerInputSet p) :
    ∫ u : ℝ, 2 / (p.lnaGain * thermalNoisePower p) * u ∂ν =
      2 * (friisRxPower p / thermalNoisePower p) := by
  have hmean : ∫ u : ℝ, u ∂ν = p.lnaGain * friisRxPower p :=
    (mem_swiptPowerInputSet_iff p ν |>.mp hν).2.2.2
  rw [integral_const_mul, hmean]
  have hg : p.lnaGain ≠ 0 := hp.lnaGain.ne'
  have hth : thermalNoisePower p ≠ 0 := (thermalNoisePower_pos hp).ne'
  field_simp [hg, hth]

/-- Exact modified-Bessel $I_0$ density of the Stage-1 $\chi'^2_2$ law for $u > 0$ and $w > 0$. -/
theorem noncentralChiSquaredPDFReal_two_eq_besselI_zero {p : SwiptParams} (hp : p.Pos)
    {u w : ℝ} (hu : 0 < u) (hw : 0 < w) :
    noncentralChiSquaredPDFReal 2 ((2 / (p.lnaGain * thermalNoisePower p) * u).toNNReal) w =
      (1 / 2 : ℝ) * Real.exp (-(w + 2 / (p.lnaGain * thermalNoisePower p) * u) / 2) *
        Real.besselI 0 √(2 / (p.lnaGain * thermalNoisePower p) * u * w) := by
  have hgth_pos : 0 < p.lnaGain * thermalNoisePower p :=
    mul_pos hp.lnaGain (thermalNoisePower_pos hp)
  have hl_pos : 0 < 2 / (p.lnaGain * thermalNoisePower p) * u := by positivity
  have hl_nn : 0 < (2 / (p.lnaGain * thermalNoisePower p) * u).toNNReal :=
    Real.toNNReal_pos.mpr hl_pos
  rw [noncentralChiSquaredPDFReal_eq_besselI zero_le_two hl_nn hw,
    Real.coe_toNNReal _ hl_pos.le]
  have hexp0 : (2 : ℝ) / 4 - 1 / 2 = 0 := by norm_num
  have hnu0 : (2 : ℝ) / 2 - 1 = 0 := by norm_num
  rw [hexp0, hnu0, Real.rpow_zero, mul_one]

/-! ### 2. Stage-2 completing the square, repaired $s_u$, SNR scaling, and errata disproofs -/

/-- Repaired Stage-2 noncentrality parameter
$s_u = \frac{(2 a_4 \mu_u + a_2)^2}{4 a_4^2 \sigma_u^2}$. -/
noncomputable def propOneNoncentrality (p : SwiptParams) (u : ℝ) : ℝ :=
  (2 * propOneA4 p * propOneMuU p u + propOneA2 p) ^ 2 /
    (4 * propOneA4 p ^ 2 * propOneVarU p u)

/-- Definitional unfolding of `propOneNoncentrality`. -/
theorem propOneNoncentrality_def (p : SwiptParams) (u : ℝ) :
    propOneNoncentrality p u =
      (2 * propOneA4 p * propOneMuU p u + propOneA2 p) ^ 2 /
        (4 * propOneA4 p ^ 2 * propOneVarU p u) := by
  rfl

/-- Stage-2 mean
$\mu_{z_u} = \mu_{y_{\mathrm{DC}}} = a_4 \sigma_u^2 (1 + s_u) - \frac{a_2^2}{4 a_4}$. -/
noncomputable def propOneMeanZ (p : SwiptParams) (u : ℝ) : ℝ :=
  propOneA4 p * propOneVarU p u * (1 + propOneNoncentrality p u) -
    propOneA2 p ^ 2 / (4 * propOneA4 p)

/-- Definitional unfolding of `propOneMeanZ`. -/
theorem propOneMeanZ_def (p : SwiptParams) (u : ℝ) :
    propOneMeanZ p u =
      propOneA4 p * propOneVarU p u * (1 + propOneNoncentrality p u) -
        propOneA2 p ^ 2 / (4 * propOneA4 p) := by
  rfl

/-- Stage-2 pre-rectifier-noise variance
$\sigma_{z_u}^2 = 2 (a_4 \sigma_u^2)^2 (1 + 2 s_u)$. -/
noncomputable def propOneVarZ (p : SwiptParams) (u : ℝ) : ℝ :=
  2 * (propOneA4 p * propOneVarU p u) ^ 2 * (1 + 2 * propOneNoncentrality p u)

/-- Definitional unfolding of `propOneVarZ`. -/
theorem propOneVarZ_def (p : SwiptParams) (u : ℝ) :
    propOneVarZ p u =
      2 * (propOneA4 p * propOneVarU p u) ^ 2 * (1 + 2 * propOneNoncentrality p u) := by
  rfl

/-- Total Gaussian-approximation output variance
$\sigma_{y_{\mathrm{DC}}}^2 = \sigma_{z_u}^2 + P_{\mathrm{rec}}$. -/
noncomputable def propOneVarY (p : SwiptParams) (u : ℝ) : ℝ :=
  propOneVarZ p u + p.recNoiseVar

/-- Definitional unfolding of `propOneVarY`. -/
theorem propOneVarY_def (p : SwiptParams) (u : ℝ) :
    propOneVarY p u = propOneVarZ p u + p.recNoiseVar := by
  rfl

/-- Positivity of `propOneNoncentrality p u` for `0 ≤ u` under `p.Pos`. -/
theorem propOneNoncentrality_pos {p : SwiptParams} (hp : p.Pos) {u : ℝ} (hu : 0 ≤ u) :
    0 < propOneNoncentrality p u := by
  rw [propOneNoncentrality_def]
  have ha2 := propOneA2_pos hp
  have ha4 := propOneA4_pos hp
  have hmu := propOneMuU_pos hp hu
  have hvar := propOneVarU_pos hp hu
  positivity

/-- Closed polynomial identity for `propOneMeanZ`:
$\mu_{z_u} = a_2 \mu_u + a_4 (\mu_u^2 + \sigma_u^2)$. -/
theorem propOneMeanZ_eq_poly {p : SwiptParams} (hp : p.Pos) {u : ℝ} (hu : 0 ≤ u) :
    propOneMeanZ p u =
      propOneA2 p * propOneMuU p u +
        propOneA4 p * (propOneMuU p u ^ 2 + propOneVarU p u) := by
  rw [propOneMeanZ_def, propOneNoncentrality_def]
  have ha4 : propOneA4 p ≠ 0 := (propOneA4_pos hp).ne'
  have hvar : propOneVarU p u ≠ 0 := (propOneVarU_pos hp hu).ne'
  field_simp [ha4, hvar]
  ring

/-- Closed polynomial identity for `propOneVarZ`:
$\sigma_{z_u}^2 = 2 a_4^2 \sigma_u^4 + \sigma_u^2 (2 a_4 \mu_u + a_2)^2$. -/
theorem propOneVarZ_eq_poly {p : SwiptParams} (hp : p.Pos) {u : ℝ} (hu : 0 ≤ u) :
    propOneVarZ p u =
      2 * propOneA4 p ^ 2 * propOneVarU p u ^ 2 +
        propOneVarU p u * (2 * propOneA4 p * propOneMuU p u + propOneA2 p) ^ 2 := by
  rw [propOneVarZ_def, propOneNoncentrality_def]
  have ha4 : propOneA4 p ≠ 0 := (propOneA4_pos hp).ne'
  have hvar : propOneVarU p u ≠ 0 := (propOneVarU_pos hp hu).ne'
  field_simp [ha4, hvar]
  ring

/-- Positivity of `propOneMeanZ p u` for `0 ≤ u` under `p.Pos`. -/
theorem propOneMeanZ_pos {p : SwiptParams} (hp : p.Pos) {u : ℝ} (hu : 0 ≤ u) :
    0 < propOneMeanZ p u := by
  rw [propOneMeanZ_eq_poly hp hu]
  have ha2 := propOneA2_pos hp
  have ha4 := propOneA4_pos hp
  have hmu := propOneMuU_pos hp hu
  have hvar := propOneVarU_pos hp hu
  positivity

/-- Positivity of `propOneVarZ p u` for `0 ≤ u` under `p.Pos`. -/
theorem propOneVarZ_pos {p : SwiptParams} (hp : p.Pos) {u : ℝ} (hu : 0 ≤ u) :
    0 < propOneVarZ p u := by
  rw [propOneVarZ_def]
  have ha4 := propOneA4_pos hp
  have hvar := propOneVarU_pos hp hu
  have hs := propOneNoncentrality_pos hp hu
  positivity

/-- Positivity of `propOneVarY p u` for `0 ≤ u` under `p.Pos`. -/
theorem propOneVarY_pos {p : SwiptParams} (hp : p.Pos) {u : ℝ} (hu : 0 ≤ u) :
    0 < propOneVarY p u := by
  rw [propOneVarY_def]
  have hvz := propOneVarZ_pos hp hu
  have hrec := hp.recNoiseVar
  positivity

/-- Completing the square on $a_2 w + a_4 w^2$:
$a_2 w + a_4 w^2 = a_4 \sigma_u^2 \left(\frac{w + a_2 / (2 a_4)}{\sigma_u}\right)^2 -
\frac{a_2^2}{4 a_4}$. -/
theorem propOneQuad_eq_completeSquare {p : SwiptParams} (hp : p.Pos) {u : ℝ} (hu : 0 ≤ u)
    (w : ℝ) :
    propOneA2 p * w + propOneA4 p * w ^ 2 =
      propOneA4 p * propOneVarU p u *
          ((w + propOneA2 p / (2 * propOneA4 p)) / √(propOneVarU p u)) ^ 2 -
        propOneA2 p ^ 2 / (4 * propOneA4 p) := by
  have ha4 : propOneA4 p ≠ 0 := (propOneA4_pos hp).ne'
  have hvar_pos : 0 < propOneVarU p u := propOneVarU_pos hp hu
  rw [div_pow, Real.sq_sqrt hvar_pos.le]
  field_simp [ha4, hvar_pos.ne']
  ring

/-- **Stage-2 Exact Quadratic-Gaussian Law**: Under
$W \sim \mathcal{N}(\mu_u, \sigma_u^2)$ with $u \ge 0$ and `p.Pos`, the quadratic image
$a_2 W + a_4 W^2$ has the exact law of $a_4 \sigma_u^2 X - \frac{a_2^2}{4 a_4}$ where
$X \sim \chi'^2_1(s_u)$ with repaired noncentrality `propOneNoncentrality p u`. -/
theorem map_quad_gaussianReal_eq_affine_noncentralChiSqOne {p : SwiptParams} (hp : p.Pos)
    {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal (propOneMuU p u) (propOneVarU p u).toNNReal).map
        (fun w : ℝ ↦ propOneA2 p * w + propOneA4 p * w ^ 2) =
      (noncentralChiSquaredMeasure 1 (propOneNoncentrality p u).toNNReal).map
        (fun x : ℝ ↦
          propOneA4 p * propOneVarU p u * x - propOneA2 p ^ 2 / (4 * propOneA4 p)) := by
  set a₂ : ℝ := propOneA2 p
  set a₄ : ℝ := propOneA4 p
  set μ : ℝ := propOneMuU p u
  set v : ℝ := propOneVarU p u
  have ha₄_pos : 0 < a₄ := propOneA4_pos hp
  have hv_pos : 0 < v := propOneVarU_pos hp hu
  set σ : ℝ := √v
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv_pos.le
  have hcomp :
      (fun w : ℝ ↦ a₂ * w + a₄ * w ^ 2) =
        (fun x : ℝ ↦ a₄ * v * x - a₂ ^ 2 / (4 * a₄)) ∘
          (fun z : ℝ ↦ z ^ 2) ∘
          (fun z : ℝ ↦ z / σ) ∘
          (fun w : ℝ ↦ w + a₂ / (2 * a₄)) := by
    funext w
    simp only [Function.comp_apply]
    exact propOneQuad_eq_completeSquare hp hu w
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_add_const, gaussianReal_map_div_const]
  have hvar_one : v.toNNReal / NNReal.mk (σ ^ 2) (sq_nonneg _) = 1 := by
    apply NNReal.coe_injective
    push_cast
    rw [Real.coe_toNNReal _ hv_pos.le, hσ_sq, div_self hv_pos.ne']
  rw [hvar_one, gaussianReal_map_sq_noncentral]
  congr 2
  apply NNReal.coe_injective
  rw [NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs,
    Real.coe_toNNReal _ (propOneNoncentrality_pos hp hu).le, propOneNoncentrality_def,
    div_pow, hσ_sq]
  have ha4_ne : propOneA4 p ≠ 0 := (propOneA4_pos hp).ne'
  have hv_ne : propOneVarU p u ≠ 0 := (propOneVarU_pos hp hu).ne'
  dsimp [a₂, a₄, μ, v]
  field_simp [ha4_ne, hv_ne]
  ring

/-- Exact expectation match: under $W \sim \mathcal{N}(\mu_u, \sigma_u^2)$ (`u ≥ 0`, `p.Pos`),
$\mathbb{E}[a_2 W + a_4 W^2] = \mathrm{propOneMeanZ}\ p\ u$. -/
theorem integral_quad_gaussianReal_eq_propOneMeanZ {p : SwiptParams} (hp : p.Pos)
    {u : ℝ} (hu : 0 ≤ u) :
    ∫ w : ℝ, (propOneA2 p * w + propOneA4 p * w ^ 2)
        ∂gaussianReal (propOneMuU p u) (propOneVarU p u).toNNReal =
      propOneMeanZ p u := by
  let s : ℝ≥0 := (propOneNoncentrality p u).toNNReal
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure 1 s) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one s
  have hlaw := map_quad_gaussianReal_eq_affine_noncentralChiSqOne hp hu
  have hint_id : Integrable (fun x : ℝ ↦ x) (noncentralChiSquaredMeasure 1 s) :=
    integrable_id_noncentralChiSquaredMeasure 1 s
  have hmap_lhs :
      ∫ y : ℝ, y ∂((gaussianReal (propOneMuU p u) (propOneVarU p u).toNNReal).map
          (fun w : ℝ ↦ propOneA2 p * w + propOneA4 p * w ^ 2)) =
        ∫ w : ℝ, (propOneA2 p * w + propOneA4 p * w ^ 2)
          ∂gaussianReal (propOneMuU p u) (propOneVarU p u).toNNReal :=
    integral_map (by fun_prop) (by fun_prop)
  rw [← hmap_lhs, hlaw, integral_map (by fun_prop) (by fun_prop),
    integral_sub (hint_id.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, lemmaOne_mean_one, propOneMeanZ_def]
  simp only [s, Real.coe_toNNReal _ (propOneNoncentrality_pos hp hu).le]

/-- Exact variance match: under $W \sim \mathcal{N}(\mu_u, \sigma_u^2)$ (`u ≥ 0`, `p.Pos`),
$\mathrm{Var}(a_2 W + a_4 W^2) = \mathrm{propOneVarZ}\ p\ u$. -/
theorem variance_quad_gaussianReal_eq_propOneVarZ {p : SwiptParams} (hp : p.Pos)
    {u : ℝ} (hu : 0 ≤ u) :
    variance (fun w : ℝ ↦ propOneA2 p * w + propOneA4 p * w ^ 2)
        (gaussianReal (propOneMuU p u) (propOneVarU p u).toNNReal) =
      propOneVarZ p u := by
  let s : ℝ≥0 := (propOneNoncentrality p u).toNNReal
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure 1 s) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one s
  have hlaw := map_quad_gaussianReal_eq_affine_noncentralChiSqOne hp hu
  rw [← variance_id_map (by fun_prop), hlaw, variance_id_map (by fun_prop),
    variance_sub_const (by fun_prop), variance_const_mul]
  change (propOneA4 p * propOneVarU p u) ^ 2 * variance id (noncentralChiSquaredMeasure 1 s) =
    propOneVarZ p u
  rw [lemmaOne_variance_one, propOneVarZ_def]
  simp only [s, Real.coe_toNNReal _ (propOneNoncentrality_pos hp hu).le]
  ring

/-- Partial-fraction decomposition of `propOneNoncentrality p u` showing affine growth in $u$ plus
a bounded rational remainder. -/
theorem propOneNoncentrality_eq_decomp {p : SwiptParams} (hp : p.Pos) {u : ℝ} (hu : 0 ≤ u) :
    propOneNoncentrality p u =
      1 / 4 + u / (2 * p.lnaGain * thermalNoisePower p) +
        (2 * propOneA4 p + propOneA2 p) / (4 * propOneA4 p) +
        (2 * propOneA4 p + propOneA2 p) ^ 2 /
          (16 * propOneA4 p ^ 2 * (1 + 2 / (p.lnaGain * thermalNoisePower p) * u)) := by
  rw [propOneNoncentrality_def, propOneMuU_def, propOneVarU_def]
  have ha4 : propOneA4 p ≠ 0 := (propOneA4_pos hp).ne'
  have hg : p.lnaGain ≠ 0 := hp.lnaGain.ne'
  have hth : thermalNoisePower p ≠ 0 := (thermalNoisePower_pos hp).ne'
  have hden1 : 1 + 2 / (p.lnaGain * thermalNoisePower p) * u ≠ 0 := by
    have hg0 := hp.lnaGain
    have hth0 := thermalNoisePower_pos hp
    positivity
  have hden2 : p.lnaGain * thermalNoisePower p + 2 * u ≠ 0 := by
    have hg0 := hp.lnaGain
    have hth0 := thermalNoisePower_pos hp
    positivity
  have hden3 : p.lnaGain * thermalNoisePower p + u * 2 ≠ 0 := by
    have hg0 := hp.lnaGain
    have hth0 := thermalNoisePower_pos hp
    positivity
  field_simp [ha4, hg, hth, hden1, hden2, hden3]
  ring

/-- Strict affine lower bound on `propOneNoncentrality p u` for all $u \ge 0$ under `p.Pos`:
$\frac{1}{4} + \frac{u}{2 G_{\mathrm{LNA}} P_{\mathrm{th}}} < s_u(u)$. -/
theorem one_div_four_add_lt_propOneNoncentrality {p : SwiptParams} (hp : p.Pos)
    {u : ℝ} (hu : 0 ≤ u) :
    1 / 4 + u / (2 * p.lnaGain * thermalNoisePower p) < propOneNoncentrality p u := by
  rw [propOneNoncentrality_eq_decomp hp hu]
  have ha2 := propOneA2_pos hp
  have ha4 := propOneA4_pos hp
  have hg := hp.lnaGain
  have hth := thermalNoisePower_pos hp
  have hrem1 : 0 < (2 * propOneA4 p + propOneA2 p) / (4 * propOneA4 p) := by positivity
  have hrem2 : 0 < (2 * propOneA4 p + propOneA2 p) ^ 2 /
      (16 * propOneA4 p ^ 2 * (1 + 2 / (p.lnaGain * thermalNoisePower p) * u)) := by
    positivity
  linarith

/-- Linear lower bound on `propOneNoncentrality p u` for $u \ge 0$ under `p.Pos`:
$\frac{u}{2 G_{\mathrm{LNA}} P_{\mathrm{th}}} \le s_u(u)$. -/
theorem propOneNoncentrality_ge_linear {p : SwiptParams} (hp : p.Pos) {u : ℝ} (hu : 0 ≤ u) :
    u / (2 * p.lnaGain * thermalNoisePower p) ≤ propOneNoncentrality p u := by
  linarith [one_div_four_add_lt_propOneNoncentrality hp hu]

/-- Upper affine bound on `propOneNoncentrality p u` for $u \ge 0$ under `p.Pos`:
$s_u(u) \le s_u(0) + \frac{u}{2 G_{\mathrm{LNA}} P_{\mathrm{th}}}$. -/
theorem propOneNoncentrality_le_atZero_add_linear {p : SwiptParams} (hp : p.Pos)
    {u : ℝ} (hu : 0 ≤ u) :
    propOneNoncentrality p u ≤
      propOneNoncentrality p 0 + u / (2 * p.lnaGain * thermalNoisePower p) := by
  rw [propOneNoncentrality_eq_decomp hp hu, propOneNoncentrality_eq_decomp hp le_rfl]
  simp only [zero_div, mul_zero, add_zero, mul_one]
  have ha2 := propOneA2_pos hp
  have ha4 := propOneA4_pos hp
  have hg := hp.lnaGain
  have hth := thermalNoisePower_pos hp
  have hden_ge : 16 * propOneA4 p ^ 2 ≤
      16 * propOneA4 p ^ 2 * (1 + 2 / (p.lnaGain * thermalNoisePower p) * u) := by
    have h1 : 1 ≤ 1 + 2 / (p.lnaGain * thermalNoisePower p) * u := by
      linarith [show 0 ≤ 2 / (p.lnaGain * thermalNoisePower p) * u by positivity]
    nlinarith [sq_nonneg (propOneA4 p)]
  have hfrac_le :
      (2 * propOneA4 p + propOneA2 p) ^ 2 /
          (16 * propOneA4 p ^ 2 * (1 + 2 / (p.lnaGain * thermalNoisePower p) * u)) ≤
        (2 * propOneA4 p + propOneA2 p) ^ 2 / (16 * propOneA4 p ^ 2) := by
    gcongr
  linarith

/-- As $u \to \infty$, the Stage-2 noncentrality parameter `propOneNoncentrality p u` diverges to
$+\infty$. -/
theorem tendsto_propOneNoncentrality_atTop {p : SwiptParams} (hp : p.Pos) :
    Tendsto (propOneNoncentrality p) atTop atTop := by
  have hden_pos : 0 < 2 * p.lnaGain * thermalNoisePower p := by
    have hg := hp.lnaGain
    have hth := thermalNoisePower_pos hp
    positivity
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const hden_pos)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  exact propOneNoncentrality_ge_linear hp hu

/-- Every admissible power input law $\nu \in \mathrm{swiptPowerInputSet}(p)$ makes
`propOneNoncentrality p` integrable. -/
theorem integrable_propOneNoncentrality {p : SwiptParams} (hp : p.Pos) {ν : Measure ℝ}
    (hν : ν ∈ swiptPowerInputSet p) :
    Integrable (propOneNoncentrality p) ν := by
  rcases mem_swiptPowerInputSet_iff p ν |>.mp hν with ⟨hprob, hnn, hint, _⟩
  have hint_u : Integrable (fun u : ℝ ↦ u) ν := hint
  have hmeas : Measurable (propOneNoncentrality p) := by
    change Measurable (fun u : ℝ ↦ propOneNoncentrality p u)
    simp_rw [propOneNoncentrality_def, propOneMuU_def, propOneVarU_def]
    fun_prop
  have hdom : Integrable
      (fun u : ℝ ↦ propOneNoncentrality p 0 + u / (2 * p.lnaGain * thermalNoisePower p)) ν :=
    (integrable_const (propOneNoncentrality p 0)).add (hint_u.div_const _)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [hnn] with u hu
  rw [Real.norm_of_nonneg (propOneNoncentrality_pos hp hu).le]
  exact propOneNoncentrality_le_atZero_add_linear hp hu

/-- For every admissible power input law $\nu \in \mathrm{swiptPowerInputSet}(p)$,
the expected Stage-2 noncentrality satisfies the linear SNR sandwich
$\frac{1}{4} + \frac{P_r}{2 P_{\mathrm{th}}} < \mathbb{E}[s_u] \le s_u(0) +
\frac{P_r}{2 P_{\mathrm{th}}}$. -/
theorem integral_propOneNoncentrality_bounds {p : SwiptParams} (hp : p.Pos) {ν : Measure ℝ}
    (hν : ν ∈ swiptPowerInputSet p) :
    1 / 4 + friisRxPower p / (2 * thermalNoisePower p) <
        ∫ u : ℝ, propOneNoncentrality p u ∂ν ∧
      ∫ u : ℝ, propOneNoncentrality p u ∂ν ≤
        propOneNoncentrality p 0 + friisRxPower p / (2 * thermalNoisePower p) := by
  have hint_s : Integrable (propOneNoncentrality p) ν := integrable_propOneNoncentrality hp hν
  rcases mem_swiptPowerInputSet_iff p ν |>.mp hν with ⟨hprob, hnn, hint, hmean⟩
  have hint_u : Integrable (fun u : ℝ ↦ u) ν := hint
  have hg : p.lnaGain ≠ 0 := hp.lnaGain.ne'
  have hth : thermalNoisePower p ≠ 0 := (thermalNoisePower_pos hp).ne'
  have hlin_int :
      ∫ u : ℝ, u / (2 * p.lnaGain * thermalNoisePower p) ∂ν =
        friisRxPower p / (2 * thermalNoisePower p) := by
    rw [integral_div, hmean]
    field_simp [hg, hth]
  constructor
  · have hge : (fun u : ℝ ↦ 3 / 4 + u / (2 * p.lnaGain * thermalNoisePower p)) ≤ᵐ[ν]
        propOneNoncentrality p := by
      filter_upwards [hnn] with u hu
      rw [propOneNoncentrality_eq_decomp hp hu]
      have ha2 := propOneA2_pos hp
      have ha4 := propOneA4_pos hp
      have hg0 := hp.lnaGain
      have hth0 := thermalNoisePower_pos hp
      have hrem1 : 1 / 2 < (2 * propOneA4 p + propOneA2 p) / (4 * propOneA4 p) := by
        rw [add_div, show 2 * propOneA4 p / (4 * propOneA4 p) = (1 / 2 : ℝ) from by
          field_simp [ha4.ne']; norm_num]
        linarith [show 0 < propOneA2 p / (4 * propOneA4 p) by positivity]
      have hrem2 : 0 < (2 * propOneA4 p + propOneA2 p) ^ 2 /
          (16 * propOneA4 p ^ 2 * (1 + 2 / (p.lnaGain * thermalNoisePower p) * u)) := by
        positivity
      linarith
    have hint_lo :
        Integrable (fun u : ℝ ↦ 3 / 4 + u / (2 * p.lnaGain * thermalNoisePower p)) ν :=
      (integrable_const (3 / 4 : ℝ)).add (hint_u.div_const _)
    have hle := integral_mono_ae hint_lo hint_s hge
    rw [integral_add (integrable_const _) (hint_u.div_const _), integral_const, probReal_univ,
      one_smul, hlin_int] at hle
    linarith
  · have hle_ae : propOneNoncentrality p ≤ᵐ[ν]
        fun u : ℝ ↦ propOneNoncentrality p 0 + u / (2 * p.lnaGain * thermalNoisePower p) := by
      filter_upwards [hnn] with u hu
      exact propOneNoncentrality_le_atZero_add_linear hp hu
    have hint_hi : Integrable
        (fun u : ℝ ↦ propOneNoncentrality p 0 + u / (2 * p.lnaGain * thermalNoisePower p)) ν :=
      (integrable_const _).add (hint_u.div_const _)
    have hle := integral_mono_ae hint_s hint_hi hle_ae
    rwa [integral_add (integrable_const _) (hint_u.div_const _), integral_const, probReal_univ,
      one_smul, hlin_int] at hle

/-- Unsquared-denominator noncentrality expression
$\frac{(2 a_4 \mu_u + a_2)^2}{4 a_4 \sigma_u^2}$ omitting the square on $a_4$. -/
noncomputable def propOnePrintedS (p : SwiptParams) (u : ℝ) : ℝ :=
  (2 * propOneA4 p * propOneMuU p u + propOneA2 p) ^ 2 /
    (4 * propOneA4 p * propOneVarU p u)

/-- Definitional unfolding of `propOnePrintedS`. -/
theorem propOnePrintedS_def (p : SwiptParams) (u : ℝ) :
    propOnePrintedS p u =
      (2 * propOneA4 p * propOneMuU p u + propOneA2 p) ^ 2 /
        (4 * propOneA4 p * propOneVarU p u) := by
  rfl

/-- Mean expression evaluated with the unsquared-denominator ratio `propOnePrintedS`. -/
noncomputable def propOnePrintedMeanY (p : SwiptParams) (u : ℝ) : ℝ :=
  propOneA4 p * propOneVarU p u * (1 + propOnePrintedS p u) -
    propOneA2 p ^ 2 / (4 * propOneA4 p)

/-- Definitional unfolding of `propOnePrintedMeanY`. -/
theorem propOnePrintedMeanY_def (p : SwiptParams) (u : ℝ) :
    propOnePrintedMeanY p u =
      propOneA4 p * propOneVarU p u * (1 + propOnePrintedS p u) -
        propOneA2 p ^ 2 / (4 * propOneA4 p) := by
  rfl

/-- Variance expression evaluated with the unsquared-denominator ratio `propOnePrintedS`. -/
noncomputable def propOnePrintedVarY (p : SwiptParams) (u : ℝ) : ℝ :=
  2 * (propOneA4 p * propOneVarU p u) ^ 2 * (1 + 2 * propOnePrintedS p u) + p.recNoiseVar

/-- Definitional unfolding of `propOnePrintedVarY`. -/
theorem propOnePrintedVarY_def (p : SwiptParams) (u : ℝ) :
    propOnePrintedVarY p u =
      2 * (propOneA4 p * propOneVarU p u) ^ 2 * (1 + 2 * propOnePrintedS p u) +
        p.recNoiseVar := by
  rfl

/-- Under `p.Pos` and $u \ge 0$, `propOnePrintedS p u` equals `propOneNoncentrality p u` if and
only if $a_4 = 1$. -/
theorem propOnePrintedS_eq_noncentrality_iff {p : SwiptParams} (hp : p.Pos)
    {u : ℝ} (hu : 0 ≤ u) :
    propOnePrintedS p u = propOneNoncentrality p u ↔ propOneA4 p = 1 := by
  have hrel : propOnePrintedS p u = propOneNoncentrality p u * propOneA4 p := by
    rw [propOnePrintedS_def, propOneNoncentrality_def]
    have ha4 : propOneA4 p ≠ 0 := (propOneA4_pos hp).ne'
    have hvar : propOneVarU p u ≠ 0 := (propOneVarU_pos hp hu).ne'
    field_simp [ha4, hvar]
  rw [hrel]
  have hs_ne : propOneNoncentrality p u ≠ 0 := (propOneNoncentrality_pos hp hu).ne'
  constructor
  · intro h
    exact mul_left_cancel₀ hs_ne (h.trans (mul_one _).symm)
  · intro ha4
    rw [ha4, mul_one]

private lemma propOneA4_tableOne_ne_one : propOneA4 (tableOneParams 50 100) ≠ 1 := by
  rw [propOneA4_def, k4_eq, thermalNoisePower_def, tableOneParams_def]
  norm_num

/-- On `tableOneParams 50 100` at $u = 1$, `propOnePrintedS` does not equal the true noncentrality
`propOneNoncentrality`. -/
theorem propOnePrintedS_ne_noncentrality_tableOne :
    propOnePrintedS (tableOneParams 50 100) 1 ≠
      propOneNoncentrality (tableOneParams 50 100) 1 := by
  have hp : (tableOneParams 50 100).Pos := tableOneParams_pos (by norm_num) (by norm_num)
  rw [ne_eq, propOnePrintedS_eq_noncentrality_iff hp zero_le_one]
  exact propOneA4_tableOne_ne_one

/-- On `tableOneParams 50 100` at $u = 1$, `propOnePrintedMeanY` does not equal the exact
expectation $\mathbb{E}_{W \sim \mathcal{N}(\mu_u, \sigma_u^2)}[a_2 W + a_4 W^2]$. -/
theorem propOnePrintedMeanY_ne_exact_tableOne :
    propOnePrintedMeanY (tableOneParams 50 100) 1 ≠
      ∫ w : ℝ,
        (propOneA2 (tableOneParams 50 100) * w + propOneA4 (tableOneParams 50 100) * w ^ 2)
        ∂gaussianReal (propOneMuU (tableOneParams 50 100) 1)
          (propOneVarU (tableOneParams 50 100) 1).toNNReal := by
  have hp : (tableOneParams 50 100).Pos := tableOneParams_pos (by norm_num) (by norm_num)
  rw [integral_quad_gaussianReal_eq_propOneMeanZ hp zero_le_one, propOnePrintedMeanY_def,
    propOneMeanZ_def]
  intro heq
  have hmul :
      propOneA4 (tableOneParams 50 100) * propOneVarU (tableOneParams 50 100) 1 *
          (1 + propOnePrintedS (tableOneParams 50 100) 1) =
        propOneA4 (tableOneParams 50 100) * propOneVarU (tableOneParams 50 100) 1 *
          (1 + propOneNoncentrality (tableOneParams 50 100) 1) := by
    linarith
  have hc_ne :
      propOneA4 (tableOneParams 50 100) * propOneVarU (tableOneParams 50 100) 1 ≠ 0 :=
    (mul_pos (propOneA4_pos hp) (propOneVarU_pos hp zero_le_one)).ne'
  have hs_eq :
      propOnePrintedS (tableOneParams 50 100) 1 =
        propOneNoncentrality (tableOneParams 50 100) 1 := by
    linarith [mul_left_cancel₀ hc_ne hmul]
  exact propOnePrintedS_ne_noncentrality_tableOne hs_eq

/-- On `tableOneParams 50 100` at $u = 1$, `propOnePrintedVarY` does not equal the exact Stage-2
output variance $\mathrm{Var}_{W \sim \mathcal{N}(\mu_u, \sigma_u^2)}(a_2 W + a_4 W^2) +
P_{\mathrm{rec}}$. -/
theorem propOnePrintedVarY_ne_exact_tableOne :
    propOnePrintedVarY (tableOneParams 50 100) 1 ≠
      variance
          (fun w : ℝ ↦
            propOneA2 (tableOneParams 50 100) * w +
              propOneA4 (tableOneParams 50 100) * w ^ 2)
          (gaussianReal (propOneMuU (tableOneParams 50 100) 1)
            (propOneVarU (tableOneParams 50 100) 1).toNNReal) +
        (tableOneParams 50 100).recNoiseVar := by
  have hp : (tableOneParams 50 100).Pos := tableOneParams_pos (by norm_num) (by norm_num)
  rw [variance_quad_gaussianReal_eq_propOneVarZ hp zero_le_one, propOnePrintedVarY_def,
    propOneVarZ_def]
  intro heq
  have hc_pos :
      0 < 2 * (propOneA4 (tableOneParams 50 100) *
        propOneVarU (tableOneParams 50 100) 1) ^ 2 := by
    have ha4 := propOneA4_pos hp
    have hvar := propOneVarU_pos hp zero_le_one
    positivity
  have hmul :
      2 * (propOneA4 (tableOneParams 50 100) * propOneVarU (tableOneParams 50 100) 1) ^ 2 *
          (1 + 2 * propOnePrintedS (tableOneParams 50 100) 1) =
        2 * (propOneA4 (tableOneParams 50 100) * propOneVarU (tableOneParams 50 100) 1) ^ 2 *
          (1 + 2 * propOneNoncentrality (tableOneParams 50 100) 1) := by
    linarith
  have hs_eq :
      propOnePrintedS (tableOneParams 50 100) 1 =
        propOneNoncentrality (tableOneParams 50 100) 1 := by
    linarith [mul_left_cancel₀ hc_pos.ne' hmul]
  exact propOnePrintedS_ne_noncentrality_tableOne hs_eq

/-! ### 3. Stage-3 Gaussian convolution, Gaussian Markov kernel, and KS convergence -/

/-- Approximate Gaussian law $\mathcal{N}(\mu_{z_u}, \sigma_{z_u}^2)$ of the pre-rectifier-noise
variable $z$. -/
noncomputable def propOneZLaw (p : SwiptParams) (u : ℝ) : Measure ℝ :=
  gaussianReal (propOneMeanZ p u) (propOneVarZ p u).toNNReal

/-- Definitional unfolding of `propOneZLaw`. -/
theorem propOneZLaw_def (p : SwiptParams) (u : ℝ) :
    propOneZLaw p u = gaussianReal (propOneMeanZ p u) (propOneVarZ p u).toNNReal := by
  rfl

/-- `propOneZLaw p u` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasurePropOneZLaw (p : SwiptParams) (u : ℝ) :
    IsProbabilityMeasure (propOneZLaw p u) := by
  rw [propOneZLaw_def]
  infer_instance

/-- Density representation of `propOneZLaw p u` for $u \ge 0$ under `p.Pos`. -/
theorem propOneZLaw_eq_withDensity {p : SwiptParams} (hp : p.Pos) {u : ℝ} (hu : 0 ≤ u) :
    propOneZLaw p u =
      volume.withDensity
        (fun z : ℝ ↦
          ENNReal.ofReal
            (1 / √(2 * Real.pi * propOneVarZ p u) *
              Real.exp (-(z - propOneMeanZ p u) ^ 2 / (2 * propOneVarZ p u)))) := by
  have hv_pos : 0 < propOneVarZ p u := propOneVarZ_pos hp hu
  have hv_ne : (propOneVarZ p u).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  rw [propOneZLaw_def, gaussianReal_of_var_ne_zero _ hv_ne]
  congr 1
  funext z
  rw [gaussianPDF_def, gaussianPDFReal_def, Real.coe_toNNReal _ hv_pos.le, one_div]

/-- Gaussian transition law $\mathcal{N}(\mu_{y_{\mathrm{DC}}}, \sigma_{y_{\mathrm{DC}}}^2)$
at input power $u$. -/
noncomputable def propOneTransitionLaw (p : SwiptParams) (u : ℝ) : Measure ℝ :=
  gaussianReal (propOneMeanZ p u) (propOneVarY p u).toNNReal

/-- Definitional unfolding of `propOneTransitionLaw`. -/
theorem propOneTransitionLaw_def (p : SwiptParams) (u : ℝ) :
    propOneTransitionLaw p u = gaussianReal (propOneMeanZ p u) (propOneVarY p u).toNNReal := by
  rfl

/-- `propOneTransitionLaw p u` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasurePropOneTransitionLaw (p : SwiptParams) (u : ℝ) :
    IsProbabilityMeasure (propOneTransitionLaw p u) := by
  rw [propOneTransitionLaw_def]
  infer_instance

/-- Convolving the Stage-2 Gaussian law `propOneZLaw p u` with the independent rectifier Gaussian
noise `rectifierNoiseLaw p` yields `propOneTransitionLaw p u`. -/
theorem propOneZLaw_conv_rectifierNoiseLaw {p : SwiptParams} (hp : p.Pos)
    {u : ℝ} (hu : 0 ≤ u) :
    propOneZLaw p u ∗ rectifierNoiseLaw p = propOneTransitionLaw p u := by
  rw [propOneZLaw_def, rectifierNoiseLaw_def, propOneTransitionLaw_def,
    gaussianReal_conv_gaussianReal, add_zero, propOneVarY_def,
    Real.toNNReal_add (propOneVarZ_pos hp hu).le hp.recNoiseVar.le]

/-- Measurability of the clamped Gaussian transition map. -/
theorem measurable_propOneTransitionLaw_max (p : SwiptParams) :
    Measurable (fun u : ℝ ↦ propOneTransitionLaw p (max u 0)) := by
  change Measurable
    (gaussianReal.uncurry ∘
      fun u : ℝ ↦ (propOneMeanZ p (max u 0), (propOneVarY p (max u 0)).toNNReal))
  refine measurable_gaussianReal.comp (Measurable.prodMk ?_ ?_)
  · simp_rw [propOneMeanZ_def, propOneNoncentrality_def, propOneMuU_def, propOneVarU_def]
    fun_prop
  · refine continuous_real_toNNReal.measurable.comp ?_
    simp_rw [propOneVarY_def, propOneVarZ_def, propOneNoncentrality_def, propOneMuU_def,
      propOneVarU_def]
    fun_prop

/-- Gaussian-approximation Markov transition kernel on $\mathbb{R}$, evaluating to
`propOneTransitionLaw p u` for all physical powers $u \ge 0$ (and clamped continuously via
`max u 0` for $u < 0$). -/
noncomputable def propOneKernel (p : SwiptParams) : Kernel ℝ ℝ where
  toFun u := propOneTransitionLaw p (max u 0)
  measurable' := measurable_propOneTransitionLaw_max p

/-- Definitional unfolding of `propOneKernel`. -/
theorem propOneKernel_def (p : SwiptParams) :
    propOneKernel p =
      ⟨fun u : ℝ ↦ propOneTransitionLaw p (max u 0),
        measurable_propOneTransitionLaw_max p⟩ := by
  rfl

/-- Pointwise evaluation of `propOneKernel p` at `u : ℝ`. -/
@[simp]
theorem propOneKernel_apply (p : SwiptParams) (u : ℝ) :
    propOneKernel p u = propOneTransitionLaw p (max u 0) := by
  rfl

/-- On the physical nonnegative power domain $u \ge 0$, `propOneKernel p u` equals
`propOneTransitionLaw p u`. -/
theorem propOneKernel_apply_of_nonneg (p : SwiptParams) {u : ℝ} (hu : 0 ≤ u) :
    propOneKernel p u = propOneTransitionLaw p u := by
  rw [propOneKernel_apply, max_eq_left hu]

/-- `propOneKernel p` is a Markov kernel. -/
instance instIsMarkovKernelPropOneKernel (p : SwiptParams) :
    IsMarkovKernel (propOneKernel p) :=
  ⟨fun u ↦ by rw [propOneKernel_apply]; infer_instance⟩

/-- Gaussian-approximation transition probability density function $p(y_{\mathrm{DC}} \mid u)$,
clamped via `max u 0` outside $[0, \infty)$. -/
noncomputable def propOneTransitionPDFReal (p : SwiptParams) (u y : ℝ) : ℝ :=
  gaussianPDFReal (propOneMeanZ p (max u 0)) (propOneVarY p (max u 0)).toNNReal y

/-- Definitional unfolding of `propOneTransitionPDFReal`. -/
theorem propOneTransitionPDFReal_def (p : SwiptParams) (u y : ℝ) :
    propOneTransitionPDFReal p u y =
      gaussianPDFReal (propOneMeanZ p (max u 0)) (propOneVarY p (max u 0)).toNNReal y := by
  rfl

/-- For $u \ge 0$, `propOneTransitionPDFReal p u y` evaluates directly at `propOneMeanZ p u` and
`propOneVarY p u`. -/
theorem propOneTransitionPDFReal_of_nonneg (p : SwiptParams) {u : ℝ} (hu : 0 ≤ u) (y : ℝ) :
    propOneTransitionPDFReal p u y =
      gaussianPDFReal (propOneMeanZ p u) (propOneVarY p u).toNNReal y := by
  rw [propOneTransitionPDFReal_def, max_eq_left hu]

/-- Closed-form Gaussian transition density expression for $u \ge 0$ under `p.Pos`. -/
theorem propOneTransitionPDFReal_eq_formula {p : SwiptParams} (hp : p.Pos)
    {u : ℝ} (hu : 0 ≤ u) (y : ℝ) :
    propOneTransitionPDFReal p u y =
      1 / √(2 * Real.pi * propOneVarY p u) *
        Real.exp (-(y - propOneMeanZ p u) ^ 2 / (2 * propOneVarY p u)) := by
  have hv_pos : 0 < propOneVarY p u := propOneVarY_pos hp hu
  rw [propOneTransitionPDFReal_of_nonneg p hu, gaussianPDFReal_def,
    Real.coe_toNNReal _ hv_pos.le, one_div]

/-- Under `p.Pos`, `propOneTransitionPDFReal p u y` is strictly positive for all $u, y \in
\mathbb{R}$. -/
theorem propOneTransitionPDFReal_pos {p : SwiptParams} (hp : p.Pos) (u y : ℝ) :
    0 < propOneTransitionPDFReal p u y := by
  rw [propOneTransitionPDFReal_def]
  have hv_pos : 0 < propOneVarY p (max u 0) := propOneVarY_pos hp (le_max_right u 0)
  exact gaussianPDFReal_pos _ _ y (Real.toNNReal_pos.mpr hv_pos).ne'

/-- Uniform upper bound on `propOneTransitionPDFReal p u y` by the rectifier-noise peak
$1 / \sqrt{2\pi P_{\mathrm{rec}}}$. -/
theorem propOneTransitionPDFReal_le {p : SwiptParams} (hp : p.Pos) (u y : ℝ) :
    propOneTransitionPDFReal p u y ≤ 1 / √(2 * Real.pi * p.recNoiseVar) := by
  have hv_pos : 0 < propOneVarY p (max u 0) := propOneVarY_pos hp (le_max_right u 0)
  rw [propOneTransitionPDFReal_def, gaussianPDFReal_def, Real.coe_toNNReal _ hv_pos.le, one_div]
  have hexp_le :
      Real.exp (-(y - propOneMeanZ p (max u 0)) ^ 2 / (2 * propOneVarY p (max u 0))) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hv_ge : p.recNoiseVar ≤ propOneVarY p (max u 0) := by
    rw [propOneVarY_def]
    linarith [(propOneVarZ_pos hp (le_max_right u 0)).le]
  have hsqrt_le : √(2 * Real.pi * p.recNoiseVar) ≤ √(2 * Real.pi * propOneVarY p (max u 0)) :=
    Real.sqrt_le_sqrt (by gcongr)
  have hsqrt_pos : 0 < √(2 * Real.pi * p.recNoiseVar) := by
    have hrec := hp.recNoiseVar
    have hpi := Real.pi_pos
    positivity
  calc (√(2 * Real.pi * propOneVarY p (max u 0)))⁻¹ *
          Real.exp (-(y - propOneMeanZ p (max u 0)) ^ 2 / (2 * propOneVarY p (max u 0)))
      ≤ (√(2 * Real.pi * propOneVarY p (max u 0)))⁻¹ * 1 := by gcongr
    _ = (√(2 * Real.pi * propOneVarY p (max u 0)))⁻¹ := mul_one _
    _ ≤ (√(2 * Real.pi * p.recNoiseVar))⁻¹ := inv_anti₀ hsqrt_pos hsqrt_le

/-- Joint Borel measurability of `propOneTransitionPDFReal p`. -/
theorem measurable_uncurry_propOneTransitionPDFReal (p : SwiptParams) :
    Measurable (Function.uncurry (propOneTransitionPDFReal p)) := by
  change Measurable
    ((fun q : ℝ × ℝ≥0 × ℝ ↦ gaussianPDFReal q.1 q.2.1 q.2.2) ∘
      fun w : ℝ × ℝ ↦
        (propOneMeanZ p (max w.1 0), (propOneVarY p (max w.1 0)).toNNReal, w.2))
  refine (by fun_prop : Measurable fun q : ℝ × ℝ≥0 × ℝ ↦ gaussianPDFReal q.1 q.2.1 q.2.2).comp
    (Measurable.prodMk ?_ (Measurable.prodMk ?_ measurable_snd))
  · simp_rw [propOneMeanZ_def, propOneNoncentrality_def, propOneMuU_def, propOneVarU_def]
    fun_prop
  · refine continuous_real_toNNReal.measurable.comp ?_
    simp_rw [propOneVarY_def, propOneVarZ_def, propOneNoncentrality_def, propOneMuU_def,
      propOneVarU_def]
    fun_prop

/-- Measurability of `propOneTransitionPDFReal p u` in $y$. -/
theorem measurable_propOneTransitionPDFReal (p : SwiptParams) (u : ℝ) :
    Measurable (propOneTransitionPDFReal p u) := by
  rw [funext (propOneTransitionPDFReal_def p u)]
  exact measurable_gaussianPDFReal _ _

/-- Under `p.Pos`, `propOneKernel p u` has Lebesgue density `propOneTransitionPDFReal p u` for all
$u \in \mathbb{R}$. -/
theorem propOneKernel_eq_withDensity {p : SwiptParams} (hp : p.Pos) (u : ℝ) :
    propOneKernel p u =
      volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal (propOneTransitionPDFReal p u y)) := by
  have hv_pos : 0 < propOneVarY p (max u 0) := propOneVarY_pos hp (le_max_right u 0)
  have hv_ne : (propOneVarY p (max u 0)).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  rw [propOneKernel_apply, propOneTransitionLaw_def, gaussianReal_of_var_ne_zero _ hv_ne,
    gaussianPDF_def]
  rfl

/-- Marginal output density
$p(y_{\mathrm{DC}}) = \int_0^\infty p(y_{\mathrm{DC}} \mid u) p(u)\,du$ under `propOneKernel p`
for any probability density `pU` supported on $(0, \infty)$. -/
theorem propOneKernel_comp_withDensity {p : SwiptParams} (hp : p.Pos)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {pU : ℝ → ℝ}
    (hpU_meas : Measurable pU) (hpU_nonneg : ∀ u, 0 ≤ pU u)
    (hpU_nonpos : ∀ u ≤ 0, pU u = 0)
    (hμ : μ = volume.withDensity (fun u : ℝ ↦ ENNReal.ofReal (pU u))) :
    propOneKernel p ∘ₘ μ =
      volume.withDensity
        (fun y : ℝ ↦
          ENNReal.ofReal (∫ u in Set.Ioi 0, propOneTransitionPDFReal p u y * pU u)) := by
  have hpU_int : Integrable pU volume := by
    refine ⟨hpU_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hpU_nonneg),
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hμ]
    exact measure_lt_top μ Set.univ
  refine comp_withDensity_eq_withDensity hpU_meas hpU_nonneg hpU_nonpos hμ
    (measurable_uncurry_propOneTransitionPDFReal p)
    (fun u _ y ↦ (propOneTransitionPDFReal_pos hp u y).le)
    (fun u _ ↦ propOneKernel_eq_withDensity hp u) fun y ↦ ?_
  refine (hpU_int.const_mul (1 / √(2 * Real.pi * p.recNoiseVar))).integrableOn.mono'
    ((measurable_uncurry_propOneTransitionPDFReal p).comp
      (measurable_id.prodMk measurable_const) |>.mul hpU_meas).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_
  rw [Real.norm_of_nonneg
    (mul_nonneg (propOneTransitionPDFReal_pos hp u y).le (hpU_nonneg u))]
  exact mul_le_mul_of_nonneg_right (propOneTransitionPDFReal_le hp u y) (hpU_nonneg u)

private lemma continuous_propOneMeanZ_max {p : SwiptParams} (hp : p.Pos) :
    Continuous (fun u : ℝ ↦ propOneMeanZ p (max u 0)) := by
  have hfn : (fun u : ℝ ↦ propOneMeanZ p (max u 0)) =
      fun u : ℝ ↦
        propOneA2 p * propOneMuU p (max u 0) +
          propOneA4 p * (propOneMuU p (max u 0) ^ 2 + propOneVarU p (max u 0)) :=
    funext fun u ↦ propOneMeanZ_eq_poly hp (le_max_right u 0)
  rw [hfn]
  simp_rw [propOneMuU_def, propOneVarU_def]
  fun_prop

private lemma continuous_propOneVarY_max {p : SwiptParams} (hp : p.Pos) :
    Continuous (fun u : ℝ ↦ propOneVarY p (max u 0)) := by
  have hfn : (fun u : ℝ ↦ propOneVarY p (max u 0)) =
      fun u : ℝ ↦
        2 * propOneA4 p ^ 2 * propOneVarU p (max u 0) ^ 2 +
          propOneVarU p (max u 0) *
            (2 * propOneA4 p * propOneMuU p (max u 0) + propOneA2 p) ^ 2 +
          p.recNoiseVar := by
    funext u
    rw [propOneVarY_def, propOneVarZ_eq_poly hp (le_max_right u 0)]
  rw [hfn]
  simp_rw [propOneMuU_def, propOneVarU_def]
  fun_prop

/-- Weak continuity of `propOneKernel p` in `ProbabilityMeasure ℝ` under `p.Pos`. -/
theorem continuous_propOneKernel_probabilityMeasure {p : SwiptParams} (hp : p.Pos) :
    Continuous (fun u : ℝ ↦ (propOneKernel p u).toProbabilityMeasure) :=
  (continuous_propOneMeanZ_max hp).gaussianReal
    (continuous_real_toNNReal.comp (continuous_propOneVarY_max hp))

/-- Continuity of `u ↦ cdf (propOneKernel p u) y` on `ℝ` for every threshold `y : ℝ` under
`p.Pos`. -/
theorem continuous_cdf_propOneKernel {p : SwiptParams} (hp : p.Pos) (y : ℝ) :
    Continuous (fun u : ℝ ↦ cdf (propOneKernel p u) y) := by
  have hfn : (fun u : ℝ ↦ cdf (propOneKernel p u) y) =
      fun u : ℝ ↦
        cdf (gaussianReal 0 1)
          ((y - propOneMeanZ p (max u 0)) / √(propOneVarY p (max u 0))) := by
    funext u
    have hv_pos : 0 < propOneVarY p (max u 0) := propOneVarY_pos hp (le_max_right u 0)
    have hv_ne : (propOneVarY p (max u 0)).toNNReal ≠ 0 :=
      (Real.toNNReal_pos.mpr hv_pos).ne'
    rw [propOneKernel_apply, propOneTransitionLaw_def,
      cdf_gaussianReal_eq_cdf_zero_one _ hv_ne y, Real.coe_toNNReal _ hv_pos.le]
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).continuousAt
  rw [hfn]
  refine hcdf_cont.comp (Continuous.div (continuous_const.sub (continuous_propOneMeanZ_max hp))
    (Real.continuous_sqrt.comp (continuous_propOneVarY_max hp)) fun u ↦ ?_)
  exact (Real.sqrt_pos.mpr (propOneVarY_pos hp (le_max_right u 0))).ne'

/-- Strict input sensitivity of `propOneKernel p`: under `p.Pos`, the CDFs at $u = 1$ and $u = 2$
differ at threshold $y = \mathrm{propOneMeanZ}\ p\ 1$. -/
theorem cdf_propOneKernel_one_ne_two {p : SwiptParams} (hp : p.Pos) :
    cdf (propOneKernel p 1) (propOneMeanZ p 1) ≠
      cdf (propOneKernel p 2) (propOneMeanZ p 1) := by
  have hv1_ne : (propOneVarY p 1).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (propOneVarY_pos hp zero_le_one)).ne'
  have hv2_ne : (propOneVarY p 2).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (propOneVarY_pos hp zero_le_two)).ne'
  rw [propOneKernel_apply_of_nonneg p zero_le_one, propOneKernel_apply_of_nonneg p zero_le_two,
    propOneTransitionLaw_def, propOneTransitionLaw_def, cdf_gaussianReal_self _ hv1_ne]
  have hmu_lt : propOneMuU p 1 < propOneMuU p 2 := by
    rw [propOneMuU_def, propOneMuU_def]
    have hg := hp.lnaGain
    have hth := thermalNoisePower_pos hp
    have hc : 0 < 2 / (p.lnaGain * thermalNoisePower p) := by positivity
    linarith
  have hvar_lt : propOneVarU p 1 < propOneVarU p 2 := by
    rw [propOneVarU_def, propOneVarU_def]
    have hg := hp.lnaGain
    have hth := thermalNoisePower_pos hp
    have hc : 0 < 2 / (p.lnaGain * thermalNoisePower p) := by positivity
    linarith
  have hm_lt : propOneMeanZ p 1 < propOneMeanZ p 2 := by
    rw [propOneMeanZ_eq_poly hp zero_le_one, propOneMeanZ_eq_poly hp zero_le_two]
    have ha2 := propOneA2_pos hp
    have ha4 := propOneA4_pos hp
    have hmu1 := propOneMuU_pos hp zero_le_one
    have hsq_lt : propOneMuU p 1 ^ 2 < propOneMuU p 2 ^ 2 :=
      sq_lt_sq' (by linarith) hmu_lt
    nlinarith
  have hcdf_lt :
      cdf (gaussianReal (propOneMeanZ p 2) (propOneVarY p 2).toNNReal) (propOneMeanZ p 1) <
        cdf (gaussianReal (propOneMeanZ p 2) (propOneVarY p 2).toNNReal) (propOneMeanZ p 2) :=
    strictMono_cdf_gaussianReal _ hv2_ne hm_lt
  rw [cdf_gaussianReal_self _ hv2_ne] at hcdf_lt
  exact hcdf_lt.ne'

private lemma kolmogorovSmirnovDist_map_affine_pos (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 < c) (d : ℝ) :
    kolmogorovSmirnovDist (μ.map (fun x : ℝ ↦ c * x - d))
        (ν.map (fun x : ℝ ↦ c * x - d)) =
      kolmogorovSmirnovDist μ ν := by
  let φ : ℝ → ℝ := fun x : ℝ ↦ c * x - d
  have hφ_meas : Measurable φ := by fun_prop
  have _ : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (ν.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).2 inferInstance
  have hcdf (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (y : ℝ) :
      cdf (ρ.map φ) y = cdf ρ ((y + d) / c) := by
    have _ : IsProbabilityMeasure (ρ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).2 inferInstance
    rw [Measure.cdf_map _ _ hφ_meas.aemeasurable, cdf_eq_real]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, φ]
    exact sub_le_iff_le_add.trans ⟨fun h ↦ (le_div_iff₀' hc).mpr h,
      fun h ↦ (le_div_iff₀' hc).mp h⟩
  rw [kolmogorovSmirnovDist_def, kolmogorovSmirnovDist_def]
  congr 1
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(y + d) / c, by rw [hcdf μ y, hcdf ν y]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨c * x - d, ?_⟩
    have hx : (c * x - d + d) / c = x := by
      rw [sub_add_cancel, mul_div_cancel_left₀ _ hc.ne']
    rw [hcdf μ (c * x - d), hcdf ν (c * x - d), hx]

/-- **Stage-2 Asymptotic Normality**: As $u \to \infty$ under `p.Pos`, the Kolmogorov–Smirnov
distance between the exact Stage-2 quadratic-Gaussian law of $a_2 W + a_4 W^2$
($W \sim \mathcal{N}(\mu_u, \sigma_u^2)$) and `propOneZLaw p u` converges to $0$. -/
theorem tendsto_ks_quad_gaussian_propOneZLaw {p : SwiptParams} (hp : p.Pos) :
    Tendsto
      (fun u : ℝ ↦
        kolmogorovSmirnovDist
          ((gaussianReal (propOneMuU p u) (propOneVarU p u).toNNReal).map
            (fun w : ℝ ↦ propOneA2 p * w + propOneA4 p * w ^ 2))
          (propOneZLaw p u))
      atTop (𝓝 0) := by
  have htoNNReal : Tendsto Real.toNNReal atTop atTop :=
    tendsto_atTop.mpr fun b ↦
      (eventually_ge_atTop (b : ℝ)).mono fun x hx ↦
        NNReal.coe_le_coe.mp (by rwa [Real.coe_toNNReal x (le_trans b.coe_nonneg hx)])
  have hs_top : Tendsto (fun u : ℝ ↦ (propOneNoncentrality p u).toNNReal) atTop atTop :=
    htoNNReal.comp (tendsto_propOneNoncentrality_atTop hp)
  refine (lemmaOne_kolmogorovSmirnov_one_tendsto_zero.comp hs_top).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  dsimp only [Function.comp_apply]
  set s : ℝ≥0 := (propOneNoncentrality p u).toNNReal
  have hs_coe : (s : ℝ) = propOneNoncentrality p u :=
    Real.coe_toNNReal _ (propOneNoncentrality_pos hp hu).le
  set c : ℝ := propOneA4 p * propOneVarU p u
  have hc_pos : 0 < c := mul_pos (propOneA4_pos hp) (propOneVarU_pos hp hu)
  set d : ℝ := propOneA2 p ^ 2 / (4 * propOneA4 p)
  have hzlaw :
      propOneZLaw p u =
        (gaussianReal (1 + (s : ℝ)) (2 * (1 + 2 * s))).map (fun x : ℝ ↦ c * x - d) := by
    have hcomp : (fun x : ℝ ↦ c * x - d) = (fun y : ℝ ↦ y - d) ∘ (fun x : ℝ ↦ c * x) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_sub_const, propOneZLaw_def]
    congr 1
    · rw [propOneMeanZ_def, hs_coe]
    · apply NNReal.coe_injective
      push_cast
      rw [Real.coe_toNNReal _ (propOneVarZ_pos hp hu).le, propOneVarZ_def, hs_coe]
      dsimp [c]
      ring
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure 1 s) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one s
  rw [map_quad_gaussianReal_eq_affine_noncentralChiSqOne hp hu, hzlaw,
    kolmogorovSmirnovDist_map_affine_pos _ _ hc_pos d]

end Papers.arxiv_2604_18986
