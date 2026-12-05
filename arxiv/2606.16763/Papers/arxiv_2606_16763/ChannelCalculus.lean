module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziniu Liu, Aiping Li, "Cross-Silo
   De-Anonymization Under Local Differential Privacy: Threat Model, Phase Transition, and
   Coordination Necessity", arXiv:2606.16763 (v1), https://arxiv.org/abs/2606.16763v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16763.Defs
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Binary Randomized-Response Channel Calculus and Rate Comparisons

Formalizes Section 6.2 Lemma 2 and Appendix F of Ziniu Liu and Aiping Li, *Cross-Silo
De-Anonymization Under Local
Differential Privacy: Threat Model, Phase Transition, and Coordination Necessity*
(`arXiv:2606.16763v1`).

## Main declarations

- `Papers.arxiv_2606_16763.one_sub_two_mul_rrFlipProb_eq_tanh`,
  `Papers.arxiv_2606_16763.rrCmin_eq_mul_tanh`,
  `Papers.arxiv_2606_16763.toReal_klDiv_rrChannel`,
  `Papers.arxiv_2606_16763.toReal_mutualInfo_rrChannel`,
  `Papers.arxiv_2606_16763.bhattacharyyaCoeff_rrChannel`,
  `Papers.arxiv_2606_16763.rrBhattacharyyaCoeff_eq_inv_cosh`,
  `Papers.arxiv_2606_16763.rrBhattacharyyaCoeff_eq_exp_neg`:
  exact identities connecting `rrCmin`, `rrSingleSiloMI`, `rrBhattacharyyaCoeff`,
  `rrBhattacharyyaDist`, and `rrCml` to the measure-theoretic KL divergence, mutual information,
  and Bhattacharyya coefficient of `rrChannel ε`.
- `Papers.arxiv_2606_16763.hasDerivAt_rrCmin`,
  `Papers.arxiv_2606_16763.hasDerivAt_rrSingleSiloMI`,
  `Papers.arxiv_2606_16763.four_mul_rrSingleSiloMI_lt_rrCmin`,
  `Papers.arxiv_2606_16763.four_mul_rrSingleSiloMI_le_rrCmin`,
  `Papers.arxiv_2606_16763.log_two_mul_rrSingleSiloMI_le_rrCmin`,
  `Papers.arxiv_2606_16763.tendsto_rrCmin_div_rrSingleSiloMI_nhdsNE_zero`,
  `Papers.arxiv_2606_16763.tendsto_rrCmin_div_rrSingleSiloMI_sub_four_div_sq_nhdsNE_zero`,
  `Papers.arxiv_2606_16763.tendsto_rrCmin_div_rrSingleSiloMI_atTop`,
  `Papers.arxiv_2606_16763.not_exists_rrCmin_le_const_mul_rrSingleSiloMI`:
  Lemma 2 and Appendix F Taylor asymptotics.
- `Papers.arxiv_2606_16763.hasDerivAt_rrCml`,
  `Papers.arxiv_2606_16763.half_rrSingleSiloMI_lt_rrCml`,
  `Papers.arxiv_2606_16763.half_rrSingleSiloMI_le_rrCml`,
  `Papers.arxiv_2606_16763.kStarML_le_two_mul_kStar`,
  `Papers.arxiv_2606_16763.tendsto_rrSingleSiloMI_div_rrCml_nhdsNE_zero`:
  Lemma 3.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_16763

/-! ### Binary Randomized-Response Channel Identities -/

section ChannelIdentities

private lemma exp_eq_sq_exp_half (ε : ℝ) :
    Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) := by
  rw [← Real.exp_add, add_halves]

/-- For the binary randomized-response flip probability $q(\varepsilon) = 1 / (1 + e^\varepsilon)$,
$1 - 2 q(\varepsilon) = \tanh(\varepsilon / 2)$ (`\label{lem:cmin-i1}`, line 593;
`\label{app:calculations}`, line 1500). -/
theorem one_sub_two_mul_rrFlipProb_eq_tanh (ε : ℝ) :
    1 - 2 * rrFlipProb ε = Real.tanh (ε / 2) := by
  rw [rrFlipProb_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    exp_eq_sq_exp_half ε, Real.exp_neg]
  have hu : 0 < Real.exp (ε / 2) := Real.exp_pos (ε / 2)
  have h1 : 0 < 1 + Real.exp (ε / 2) * Real.exp (ε / 2) := by positivity
  have h2 : 0 < (Real.exp (ε / 2) + (Real.exp (ε / 2))⁻¹) / 2 := by positivity
  field_simp [hu.ne', h1.ne', h2.ne']
  ring

/-- Closed-form hyperbolic tangent representation of the KL capacity:
$C_{\min}(\varepsilon) = \varepsilon \tanh(\varepsilon / 2)$ (`\label{lem:cmin-i1}`, line 593). -/
theorem rrCmin_eq_mul_tanh (ε : ℝ) :
    rrCmin ε = ε * Real.tanh (ε / 2) := by
  rw [rrCmin_def, one_sub_two_mul_rrFlipProb_eq_tanh, mul_comm]

/-- Product identity $q(\varepsilon)(1 - q(\varepsilon)) = \frac{1}{4 \cosh^2(\varepsilon / 2)}$
(`\label{lem:cmin-i1}`, line 607). -/
theorem rrFlipProb_mul_one_sub_rrFlipProb (ε : ℝ) :
    rrFlipProb ε * (1 - rrFlipProb ε) = 1 / (4 * Real.cosh (ε / 2) ^ 2) := by
  rw [← rrKeepProb_def, rrFlipProb_def, rrKeepProb_eq_exp_div, Real.cosh_eq,
    exp_eq_sq_exp_half ε, Real.exp_neg]
  have hu : 0 < Real.exp (ε / 2) := Real.exp_pos (ε / 2)
  have h1 : 0 < 1 + Real.exp (ε / 2) * Real.exp (ε / 2) := by positivity
  have h2 : 0 < Real.exp (ε / 2) + (Real.exp (ε / 2))⁻¹ := by positivity
  field_simp [hu.ne', h1.ne', h2.ne']
  ring

/-- Product identity $q(\varepsilon) p(\varepsilon) = \frac{1}{4 \cosh^2(\varepsilon / 2)}$. -/
theorem rrFlipProb_mul_rrKeepProb (ε : ℝ) :
    rrFlipProb ε * rrKeepProb ε = 1 / (4 * Real.cosh (ε / 2) ^ 2) := by
  rw [rrKeepProb_def, rrFlipProb_mul_one_sub_rrFlipProb]

/-- Log-odds identity $\frac{1 - q(\varepsilon)}{q(\varepsilon)} = e^\varepsilon$
(`\label{lem:cmin-i1}`, line 603; `\label{app:calculations}`, line 1498). -/
theorem one_sub_rrFlipProb_div_rrFlipProb (ε : ℝ) :
    (1 - rrFlipProb ε) / rrFlipProb ε = Real.exp ε := by
  rw [← rrKeepProb_def, rrKeepProb_eq_exp_div, rrFlipProb_def]
  have h1 : 0 < 1 + Real.exp ε := by positivity
  field_simp [h1.ne']

/-- Log-ratio identity $\ln(1 - q(\varepsilon)) - \ln q(\varepsilon) = \varepsilon$
(`\label{lem:cmin-i1}`, line 603). -/
theorem log_one_sub_rrFlipProb_sub_log_rrFlipProb (ε : ℝ) :
    Real.log (1 - rrFlipProb ε) - Real.log (rrFlipProb ε) = ε := by
  have hq : 0 < rrFlipProb ε := rrFlipProb_pos ε
  have hp : 0 < 1 - rrFlipProb ε := by
    rw [← rrKeepProb_def]
    exact rrKeepProb_pos ε
  rw [← Real.log_div hp.ne' hq.ne', one_sub_rrFlipProb_div_rrFlipProb, Real.log_exp]

/-- Symmetry $q(-\varepsilon) = 1 - q(\varepsilon)$. -/
theorem rrFlipProb_neg (ε : ℝ) : rrFlipProb (-ε) = 1 - rrFlipProb ε := by
  simp only [rrFlipProb_def, Real.exp_neg]
  have h1 : 0 < 1 + Real.exp ε := by positivity
  have h2 : 0 < 1 + (Real.exp ε)⁻¹ := by positivity
  have h3 : 0 < Real.exp ε := Real.exp_pos ε
  field_simp [h1.ne', h2.ne', h3.ne']
  ring

/-- Even symmetry $I_1(-\varepsilon) = I_1(\varepsilon)$ of single-silo mutual information. -/
theorem rrSingleSiloMI_neg (ε : ℝ) : rrSingleSiloMI (-ε) = rrSingleSiloMI ε := by
  rw [rrSingleSiloMI_def, rrSingleSiloMI_def, rrFlipProb_neg, Real.binEntropy_one_sub]

/-- Even symmetry $C_{\min}(-\varepsilon) = C_{\min}(\varepsilon)$ of the KL capacity. -/
theorem rrCmin_neg (ε : ℝ) : rrCmin (-ε) = rrCmin ε := by
  rw [rrCmin_eq_mul_tanh, rrCmin_eq_mul_tanh, neg_div, Real.tanh_neg, mul_neg, neg_mul, neg_neg]

/-- The binary randomized-response channel `rrChannel ε` coincides with the binary symmetric
channel `binarySymmetricChannel (rrFlipProb ε)`. -/
theorem rrChannel_eq_binarySymmetricChannel (ε : ℝ) :
    rrChannel ε =
      binarySymmetricChannel (rrFlipProb ε) (rrFlipProb_nonneg ε) (rrFlipProb_le_one ε) := by
  ext x y
  rw [rrChannel_def, symChannel_apply, binarySymmetricChannel_apply]
  split_ifs <;> simp

/-- Real transition probability of `rrChannel ε`:
$(\mathrm{RR}_\varepsilon(x)(y)).\mathrm{toReal} = 1 - q(\varepsilon)$ if $y = x$ and
$q(\varepsilon)$ if $y \neq x$. -/
theorem toReal_rrChannel_apply (ε : ℝ) (x y : Bool) :
    (rrChannel ε x y).toReal = if y = x then 1 - rrFlipProb ε else rrFlipProb ε := by
  rw [rrChannel_eq_binarySymmetricChannel, toReal_binarySymmetricChannel_apply]

/-- For uniform input `PMF.uniformFintype Bool`, the base-$2$ channel mutual information of
`rrChannel ε` multiplied by $\ln 2$ equals `rrSingleSiloMI ε`
(`\label{lem:cmin-i1}`, line 577; `\label{app:calculations}`, line 1483). -/
theorem channelMutualInfo_rrChannel_mul_log_two (ε : ℝ) :
    channelMutualInfo (PMF.uniformFintype Bool) (rrChannel ε) * Real.log 2 =
      rrSingleSiloMI ε := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [rrChannel_eq_binarySymmetricChannel,
    channelMutualInfo_uniformFintype_binarySymmetricChannel,
    Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
    sub_mul, one_mul, div_mul_cancel₀ _ hlog2, rrSingleSiloMI_def]

/-- For uniform input `PMF.uniformFintype Bool`, the measure-theoretic mutual information
`(mutualInfo (channelJointPMF (PMF.uniformFintype Bool) (rrChannel ε)).toMeasure).toReal`
(in nats) equals `rrSingleSiloMI ε = Real.log 2 - Real.binEntropy (rrFlipProb ε)`
(`\label{lem:cmin-i1}`, line 577; `\label{app:calculations}`, line 1483). -/
theorem toReal_mutualInfo_rrChannel (ε : ℝ) :
    (mutualInfo (channelJointPMF (PMF.uniformFintype Bool) (rrChannel ε)).toMeasure).toReal =
      rrSingleSiloMI ε := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hbridge := toReal_mutualInfo_channelJointPMF (PMF.uniformFintype Bool) (rrChannel ε)
  rw [div_eq_iff hlog2] at hbridge
  rw [hbridge, channelMutualInfo_rrChannel_mul_log_two]

/-- For any `ε : ℝ`, `0 ≤ rrCmin ε`. -/
theorem rrCmin_nonneg (ε : ℝ) : 0 ≤ rrCmin ε := by
  rw [rrCmin_eq_mul_tanh, Real.tanh_eq_sinh_div_cosh]
  rcases le_or_gt 0 ε with hε | hε
  · have hsinh : 0 ≤ Real.sinh (ε / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
    positivity
  · have hsinh : Real.sinh (ε / 2) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
    have hdiv : Real.sinh (ε / 2) / Real.cosh (ε / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hsinh (Real.cosh_pos _).le
    exact mul_nonneg_of_nonpos_of_nonpos hε.le hdiv

/-- For every input $b \in \mathrm{Bool}$, the KL divergence between $\mathrm{RR}_\varepsilon(b)$
and $\mathrm{RR}_\varepsilon(\neg b)$ equals `ENNReal.ofReal (rrCmin ε)`
(`\label{lem:cmin-i1}`, line 576; `\label{app:calculations}`, line 1497). -/
theorem klDiv_rrChannel_not (ε : ℝ) (b : Bool) :
    klDiv (rrChannel ε b).toMeasure (rrChannel ε (!b)).toMeasure =
      ENNReal.ofReal (rrCmin ε) := by
  have hq : 0 < rrFlipProb ε := rrFlipProb_pos ε
  have hp : 0 < 1 - rrFlipProb ε := by
    rw [← rrKeepProb_def]
    exact rrKeepProb_pos ε
  have hne : ∀ y : Bool, (rrChannel ε (!b)).toMeasure {y} ≠ 0 := fun y ↦ by
    rw [(rrChannel ε (!b)).toMeasure_apply_singleton y (measurableSet_singleton y),
      rrChannel_eq_binarySymmetricChannel, binarySymmetricChannel_apply]
    split_ifs <;> positivity
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]
  congr 1
  have huniv1 : ((rrChannel ε (!b)).toMeasure).real Set.univ = 1 := probReal_univ
  have huniv2 : ((rrChannel ε b).toMeasure).real Set.univ = 1 := probReal_univ
  rw [huniv1, huniv2, add_sub_cancel_right]
  have hreal : ∀ (x y : Bool), ((rrChannel ε x).toMeasure).real {y} =
      if y = x then 1 - rrFlipProb ε else rrFlipProb ε := fun x y ↦ by
    rw [Measure.real, (rrChannel ε x).toMeasure_apply_singleton y (measurableSet_singleton y),
      toReal_rrChannel_apply]
  simp_rw [hreal]
  cases b <;>
  · simp only [Fintype.sum_bool, Bool.not_false, Bool.not_true, reduceCtorEq, ↓reduceIte]
    rw [Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne']
    have hlog := log_one_sub_rrFlipProb_sub_log_rrFlipProb ε
    have hlog' : Real.log (rrFlipProb ε) - Real.log (1 - rrFlipProb ε) = -ε := by linarith
    rw [rrCmin_def, hlog, hlog']
    ring

/-- Real-valued KL divergence between $\mathrm{RR}_\varepsilon(b)$ and
$\mathrm{RR}_\varepsilon(\neg b)$ equals `rrCmin ε`. -/
theorem toReal_klDiv_rrChannel_not (ε : ℝ) (b : Bool) :
    (klDiv (rrChannel ε b).toMeasure (rrChannel ε (!b)).toMeasure).toReal = rrCmin ε := by
  rw [klDiv_rrChannel_not, ENNReal.toReal_ofReal (rrCmin_nonneg ε)]

/-- Real-valued KL divergence between $\mathrm{RR}_\varepsilon(\mathrm{false})$ and
$\mathrm{RR}_\varepsilon(\mathrm{true})$ equals `rrCmin ε` (`\label{lem:cmin-i1}`, line 576). -/
theorem toReal_klDiv_rrChannel_false_true (ε : ℝ) :
    (klDiv (rrChannel ε false).toMeasure (rrChannel ε true).toMeasure).toReal = rrCmin ε :=
  toReal_klDiv_rrChannel_not ε false

/-- Real-valued KL divergence between $\mathrm{RR}_\varepsilon(\mathrm{true})$ and
$\mathrm{RR}_\varepsilon(\mathrm{false})$ equals `rrCmin ε`. -/
theorem toReal_klDiv_rrChannel_true_false (ε : ℝ) :
    (klDiv (rrChannel ε true).toMeasure (rrChannel ε false).toMeasure).toReal = rrCmin ε :=
  toReal_klDiv_rrChannel_not ε true

/-- Both off-diagonal KL divergences of $\mathrm{RR}_\varepsilon$ equal
`rrCmin ε = (1 - 2 * rrFlipProb ε) * ε` (`\label{lem:cmin-i1}`, line 576;
`\label{app:calculations}`, lines 1497--1498). -/
theorem toReal_klDiv_rrChannel (ε : ℝ) :
    (klDiv (rrChannel ε false).toMeasure (rrChannel ε true).toMeasure).toReal = rrCmin ε ∧
      (klDiv (rrChannel ε true).toMeasure (rrChannel ε false).toMeasure).toReal = rrCmin ε :=
  ⟨toReal_klDiv_rrChannel_false_true ε, toReal_klDiv_rrChannel_true_false ε⟩

/-- For any distinct inputs $x \neq x' \in \mathrm{Bool}$, the Bhattacharyya coefficient of
`rrChannel ε` equals `rrBhattacharyyaCoeff ε` (`\label{app:calculations}`, line 1510). -/
theorem bhattacharyyaCoeff_rrChannel_ne (ε : ℝ) {x x' : Bool} (hxx' : x ≠ x') :
    bhattacharyyaCoeff (rrChannel ε) x x' = rrBhattacharyyaCoeff ε := by
  rw [rrChannel_def, rrBhattacharyyaCoeff_def,
    bhattacharyyaCoeff_symChannel_two_ne (by decide) (by decide) (rrFlipProb ε)
      (rrFlipProb_nonneg ε) (rrFlipProb_le_one ε) hxx']

/-- Off-diagonal Bhattacharyya coefficients of `rrChannel ε` equal `rrBhattacharyyaCoeff ε`. -/
theorem bhattacharyyaCoeff_rrChannel (ε : ℝ) :
    bhattacharyyaCoeff (rrChannel ε) false true = rrBhattacharyyaCoeff ε ∧
      bhattacharyyaCoeff (rrChannel ε) true false = rrBhattacharyyaCoeff ε :=
  ⟨bhattacharyyaCoeff_rrChannel_ne ε Bool.false_ne_true,
    bhattacharyyaCoeff_rrChannel_ne ε Bool.false_ne_true.symm⟩

/-- Hyperbolic secant formula for the Bhattacharyya coefficient:
$\beta(\varepsilon) = 2\sqrt{q(\varepsilon)(1 - q(\varepsilon))} = (\cosh(\varepsilon / 2))^{-1}$
(`\label{app:calculations}`, lines 1510--1513). -/
theorem rrBhattacharyyaCoeff_eq_inv_cosh (ε : ℝ) :
    rrBhattacharyyaCoeff ε = (Real.cosh (ε / 2))⁻¹ := by
  have hcosh : 0 < Real.cosh (ε / 2) := Real.cosh_pos (ε / 2)
  rw [rrBhattacharyyaCoeff_def, rrFlipProb_mul_one_sub_rrFlipProb,
    show 1 / (4 * Real.cosh (ε / 2) ^ 2) = ((2 * Real.cosh (ε / 2))⁻¹) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  field_simp [hcosh.ne']

/-- Exponential formula relating the Bhattacharyya coefficient $\beta(\varepsilon)$ and distance
$B(\varepsilon) = \ln \cosh(\varepsilon / 2)$: $\beta(\varepsilon) = e^{-B(\varepsilon)}$
(`\label{app:calculations}`, line 1510). -/
theorem rrBhattacharyyaCoeff_eq_exp_neg (ε : ℝ) :
    rrBhattacharyyaCoeff ε = Real.exp (-rrBhattacharyyaDist ε) := by
  rw [rrBhattacharyyaCoeff_eq_inv_cosh, rrBhattacharyyaDist_def, Real.exp_neg,
    Real.exp_log (Real.cosh_pos (ε / 2))]

/-- Nonnegativity of `rrSingleSiloMI ε` for all `ε : ℝ`. -/
theorem rrSingleSiloMI_nonneg (ε : ℝ) : 0 ≤ rrSingleSiloMI ε := by
  rw [rrSingleSiloMI_def, sub_nonneg]
  exact Real.binEntropy_le_log_two

/-- Strict positivity of single-silo mutual information $I_1(\varepsilon) > 0$ for
$\varepsilon > 0$. -/
theorem rrSingleSiloMI_pos {ε : ℝ} (hε : 0 < ε) : 0 < rrSingleSiloMI ε := by
  rw [rrSingleSiloMI_def, sub_pos, Real.binEntropy_lt_log_two]
  have hlt := rrFlipProb_lt_half hε
  linarith

/-- For any $\varepsilon \neq 0$, $0 < I_1(\varepsilon)$. -/
theorem rrSingleSiloMI_pos_of_ne_zero {ε : ℝ} (hε : ε ≠ 0) : 0 < rrSingleSiloMI ε := by
  rcases lt_or_gt_of_ne hε with hlt | hgt
  · rw [← rrSingleSiloMI_neg]
    exact rrSingleSiloMI_pos (neg_pos.mpr hlt)
  · exact rrSingleSiloMI_pos hgt

/-- Upper bound $I_1(\varepsilon) < \ln 2$ for all $\varepsilon \in \mathbb{R}$. -/
theorem rrSingleSiloMI_lt_log_two (ε : ℝ) : rrSingleSiloMI ε < Real.log 2 := by
  rw [rrSingleSiloMI_def, sub_lt_self_iff]
  exact Real.binEntropy_pos (rrFlipProb_pos ε) (rrFlipProb_lt_one ε)

/-- Strict positivity of $C_{\min}(\varepsilon) > 0$ for $\varepsilon > 0$. -/
theorem rrCmin_pos {ε : ℝ} (hε : 0 < ε) : 0 < rrCmin ε := by
  rw [rrCmin_def]
  have hlt := rrFlipProb_lt_half hε
  exact mul_pos (by linarith) hε

/-- Nonnegativity of the Bhattacharyya distance $B(\varepsilon) \ge 0$ for all $\varepsilon$. -/
theorem rrBhattacharyyaDist_nonneg (ε : ℝ) : 0 ≤ rrBhattacharyyaDist ε := by
  rw [rrBhattacharyyaDist_def]
  exact Real.log_nonneg (Real.one_le_cosh (ε / 2))

/-- Strict positivity of the Bhattacharyya distance $B(\varepsilon) > 0$ for $\varepsilon > 0$. -/
theorem rrBhattacharyyaDist_pos {ε : ℝ} (hε : 0 < ε) : 0 < rrBhattacharyyaDist ε := by
  rw [rrBhattacharyyaDist_def]
  exact Real.log_pos (Real.one_lt_cosh.mpr (by linarith))

/-- Strict positivity of the Bhattacharyya coefficient $\beta(\varepsilon) > 0$. -/
theorem rrBhattacharyyaCoeff_pos (ε : ℝ) : 0 < rrBhattacharyyaCoeff ε := by
  rw [rrBhattacharyyaCoeff_eq_inv_cosh]
  exact inv_pos.mpr (Real.cosh_pos (ε / 2))

/-- The Bhattacharyya coefficient satisfies $\beta(\varepsilon) \le 1$ for all $\varepsilon$. -/
theorem rrBhattacharyyaCoeff_le_one (ε : ℝ) : rrBhattacharyyaCoeff ε ≤ 1 := by
  rw [rrBhattacharyyaCoeff_eq_inv_cosh]
  exact inv_le_one_of_one_le₀ (Real.one_le_cosh (ε / 2))

/-- Strict upper bound $\beta(\varepsilon) < 1$ for $\varepsilon > 0$. -/
theorem rrBhattacharyyaCoeff_lt_one {ε : ℝ} (hε : 0 < ε) : rrBhattacharyyaCoeff ε < 1 := by
  rw [rrBhattacharyyaCoeff_eq_inv_cosh]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr (by linarith))

/-- Closed-form logarithmic representation of the ML rate:
$C_{\mathrm{ML}}(\varepsilon) =
\ln 2 + \ln \cosh(\varepsilon / 2) - \ln(\cosh(\varepsilon / 2) + 1)$
(`\label{lem:cml-i1}`, line 1543). -/
theorem rrCml_eq_log_two_add_log_cosh_sub (ε : ℝ) :
    rrCml ε =
      Real.log 2 + Real.log (Real.cosh (ε / 2)) - Real.log (Real.cosh (ε / 2) + 1) := by
  have hcosh : 0 < Real.cosh (ε / 2) := Real.cosh_pos (ε / 2)
  have hcosh1 : 0 < Real.cosh (ε / 2) + 1 := by positivity
  rw [rrCml_def, ← rrBhattacharyyaCoeff_eq_exp_neg, rrBhattacharyyaCoeff_eq_inv_cosh,
    show (1 + (Real.cosh (ε / 2))⁻¹) / 2 = (Real.cosh (ε / 2) + 1) / (2 * Real.cosh (ε / 2)) by
      field_simp [hcosh.ne']]
  rw [Real.log_div hcosh1.ne' (by positivity), Real.log_mul (by norm_num) hcosh.ne']
  ring

/-- Nonnegativity of $C_{\mathrm{ML}}(\varepsilon) \ge 0$ for all $\varepsilon \in \mathbb{R}$. -/
theorem rrCml_nonneg (ε : ℝ) : 0 ≤ rrCml ε := by
  rw [rrCml_def, ← rrBhattacharyyaCoeff_eq_exp_neg, neg_nonneg]
  have hpos : 0 < (1 + rrBhattacharyyaCoeff ε) / 2 := by
    linarith [rrBhattacharyyaCoeff_pos ε]
  have hle : (1 + rrBhattacharyyaCoeff ε) / 2 ≤ 1 := by
    linarith [rrBhattacharyyaCoeff_le_one ε]
  exact Real.log_nonpos hpos.le hle

/-- Strict positivity of $C_{\mathrm{ML}}(\varepsilon) > 0$ for $\varepsilon > 0$. -/
theorem rrCml_pos {ε : ℝ} (hε : 0 < ε) : 0 < rrCml ε := by
  rw [rrCml_def, ← rrBhattacharyyaCoeff_eq_exp_neg, neg_pos]
  have hpos : 0 < (1 + rrBhattacharyyaCoeff ε) / 2 := by
    linarith [rrBhattacharyyaCoeff_pos ε]
  have hlt : (1 + rrBhattacharyyaCoeff ε) / 2 < 1 := by
    linarith [rrBhattacharyyaCoeff_lt_one hε]
  exact Real.log_neg hpos hlt

end ChannelIdentities

/-! ### Derivatives and Global Rate Comparisons (Lemma 2(i) and Lemma 3) -/

section DerivativesAndGlobalBounds

private lemma hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hfn : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfn]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  refine hd.congr_deriv ?_
  have hsq := Real.cosh_sq_sub_sinh_sq x
  congr 1
  linarith

/-- Derivative of the flip probability:
$\frac{dq}{d\varepsilon} = -q(\varepsilon) p(\varepsilon) = -\frac{1}{4 \cosh^2(\varepsilon / 2)}$
(`\label{lem:cmin-i1}`, line 603). -/
theorem hasDerivAt_rrFlipProb (ε : ℝ) :
    HasDerivAt rrFlipProb (-1 / (4 * Real.cosh (ε / 2) ^ 2)) ε := by
  have hfn : rrFlipProb = fun x ↦ (1 + Real.exp x)⁻¹ := by
    ext x
    rw [rrFlipProb_def, one_div]
  rw [hfn]
  have h1 : 0 < 1 + Real.exp ε := by positivity
  have hd : HasDerivAt (fun x ↦ (1 + Real.exp x)⁻¹)
      (-(0 + Real.exp ε) / (1 + Real.exp ε) ^ 2) ε :=
    ((hasDerivAt_const ε (1 : ℝ)).add (Real.hasDerivAt_exp ε)).inv h1.ne'
  refine hd.congr_deriv ?_
  have hprod := rrFlipProb_mul_rrKeepProb ε
  rw [rrFlipProb_def, rrKeepProb_eq_exp_div] at hprod
  have h2 : -(0 + Real.exp ε) / (1 + Real.exp ε) ^ 2 =
      -(1 / (1 + Real.exp ε) * (Real.exp ε / (1 + Real.exp ε))) := by
    field_simp [h1.ne']
    ring
  rw [h2, hprod]
  ring

/-- Derivative of the KL capacity $C_{\min}(\varepsilon)$:
$\frac{d C_{\min}}{d\varepsilon} = \tanh(\varepsilon / 2) +
\frac{\varepsilon / 2}{\cosh^2(\varepsilon / 2)}$ (`\label{lem:cmin-i1}`, line 605). -/
theorem hasDerivAt_rrCmin (ε : ℝ) :
    HasDerivAt rrCmin (Real.tanh (ε / 2) + (ε / 2) / Real.cosh (ε / 2) ^ 2) ε := by
  have hfn : rrCmin = fun x ↦ x * Real.tanh (x / 2) := funext rrCmin_eq_mul_tanh
  rw [hfn]
  have hcomp := (hasDerivAt_tanh (ε / 2)).comp ε ((hasDerivAt_id ε).div_const 2)
  refine ((hasDerivAt_id ε).mul hcomp).congr_deriv ?_
  dsimp only [Function.comp_apply, id_eq]
  ring

/-- Derivative of the single-silo mutual information $I_1(\varepsilon)$:
$\frac{d I_1}{d\varepsilon} = \frac{\varepsilon / 2}{2 \cosh^2(\varepsilon / 2)}$
(`\label{lem:cmin-i1}`, line 607). -/
theorem hasDerivAt_rrSingleSiloMI (ε : ℝ) :
    HasDerivAt rrSingleSiloMI ((ε / 2) / (2 * Real.cosh (ε / 2) ^ 2)) ε := by
  have hfn : rrSingleSiloMI = fun x ↦ Real.log 2 - Real.binEntropy (rrFlipProb x) :=
    funext rrSingleSiloMI_def
  rw [hfn]
  have hbin := Real.hasDerivAt_binEntropy (rrFlipProb_pos ε).ne' (rrFlipProb_lt_one ε).ne
  have hcomp := hbin.comp ε (hasDerivAt_rrFlipProb ε)
  refine ((hasDerivAt_const ε (Real.log 2)).sub hcomp).congr_deriv ?_
  rw [log_one_sub_rrFlipProb_sub_log_rrFlipProb]
  ring

/-- Derivative of $g(\varepsilon) = C_{\min}(\varepsilon) - 4 I_1(\varepsilon)$:
$g'(\varepsilon) = \frac{\sinh(\varepsilon / 2) \cosh(\varepsilon / 2) - \varepsilon / 2}
{\cosh^2(\varepsilon / 2)}$ (`\label{lem:cmin-i1}`, lines 611--613). -/
theorem hasDerivAt_rrCmin_sub_four_mul_rrSingleSiloMI (ε : ℝ) :
    HasDerivAt (fun x ↦ rrCmin x - 4 * rrSingleSiloMI x)
      ((Real.sinh (ε / 2) * Real.cosh (ε / 2) - ε / 2) / Real.cosh (ε / 2) ^ 2) ε := by
  have hcosh : 0 < Real.cosh (ε / 2) := Real.cosh_pos (ε / 2)
  have hd := (hasDerivAt_rrCmin ε).sub ((hasDerivAt_rrSingleSiloMI ε).const_mul 4)
  refine hd.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh.ne']
  ring

/-- **Lemma 2(i) (`\label{lem:cmin-i1}`, strict inequality, line 620)**:
For all $\varepsilon > 0$, $4 I_1(\varepsilon) < C_{\min}(\varepsilon)$. -/
theorem four_mul_rrSingleSiloMI_lt_rrCmin {ε : ℝ} (hε : 0 < ε) :
    4 * rrSingleSiloMI ε < rrCmin ε := by
  let g : ℝ → ℝ := fun x ↦ rrCmin x - 4 * rrSingleSiloMI x
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ g x :=
    fun x ↦ (hasDerivAt_rrCmin_sub_four_mul_rrSingleSiloMI x).differentiableAt
  have hcont : ContinuousOn g (Ici 0) := (Differentiable.continuous hdiff).continuousOn
  have hmono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hasDerivAt_rrCmin_sub_four_mul_rrSingleSiloMI x).deriv]
    have ht : 0 < x / 2 := by linarith
    have hsinh : x / 2 < Real.sinh (x / 2) := Real.self_lt_sinh_iff.mpr ht
    have hcosh : 1 < Real.cosh (x / 2) := Real.one_lt_cosh.mpr ht.ne'
    have hnum : 0 < Real.sinh (x / 2) * Real.cosh (x / 2) - x / 2 := by
      nlinarith
    exact div_pos hnum (sq_pos_of_pos (Real.cosh_pos _))
  have h0 : g 0 < g ε := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hε.le hε
  dsimp only [g] at h0
  rw [rrCmin_zero, rrSingleSiloMI_zero, mul_zero, sub_zero, sub_pos] at h0
  exact h0

/-- **Lemma 2(i) (`\label{lem:cmin-i1}`, global lower bound, line 580)**:
For all $\varepsilon \in \mathbb{R}$, $4 I_1(\varepsilon) \le C_{\min}(\varepsilon)$. -/
theorem four_mul_rrSingleSiloMI_le_rrCmin (ε : ℝ) :
    4 * rrSingleSiloMI ε ≤ rrCmin ε := by
  rcases lt_trichotomy 0 ε with hpos | rfl | hneg
  · exact (four_mul_rrSingleSiloMI_lt_rrCmin hpos).le
  · simp
  · rw [← rrSingleSiloMI_neg, ← rrCmin_neg]
    exact (four_mul_rrSingleSiloMI_lt_rrCmin (neg_pos.mpr hneg)).le

/-- **Lemma 2 weaker corollary (`\label{lem:cmin-i1}`, line 587)**:
For all $\varepsilon \in \mathbb{R}$, $\ln 2 \cdot I_1(\varepsilon) \le C_{\min}(\varepsilon)$. -/
theorem log_two_mul_rrSingleSiloMI_le_rrCmin (ε : ℝ) :
    Real.log 2 * rrSingleSiloMI ε ≤ rrCmin ε := by
  have hlog2 : Real.log 2 ≤ 4 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    Real.log 2 * rrSingleSiloMI ε ≤ 4 * rrSingleSiloMI ε :=
      mul_le_mul_of_nonneg_right hlog2 (rrSingleSiloMI_nonneg ε)
    _ ≤ rrCmin ε := four_mul_rrSingleSiloMI_le_rrCmin ε

/-- Derivative of the Bhattacharyya distance $B(\varepsilon) = \ln \cosh(\varepsilon / 2)$:
$\frac{dB}{d\varepsilon} = \frac{\sinh(\varepsilon / 2)}{2 \cosh(\varepsilon / 2)}$. -/
theorem hasDerivAt_rrBhattacharyyaDist (ε : ℝ) :
    HasDerivAt rrBhattacharyyaDist (Real.sinh (ε / 2) / (2 * Real.cosh (ε / 2))) ε := by
  have hfn : rrBhattacharyyaDist = fun x ↦ Real.log (Real.cosh (x / 2)) :=
    funext rrBhattacharyyaDist_def
  rw [hfn]
  have hd := (((hasDerivAt_id ε).div_const 2).cosh).log (Real.cosh_pos (ε / 2)).ne'
  refine hd.congr_deriv ?_
  simp only [id_eq]
  ring

/-- Derivative of the ML exponential rate $C_{\mathrm{ML}}(\varepsilon)$:
$\frac{d C_{\mathrm{ML}}}{d\varepsilon} =
\frac{\sinh(\varepsilon / 2)}{2 \cosh(\varepsilon / 2) (\cosh(\varepsilon / 2) + 1)}$
(`\label{lem:cml-i1}`, lines 1545--1546). -/
theorem hasDerivAt_rrCml (ε : ℝ) :
    HasDerivAt rrCml
      (Real.sinh (ε / 2) / (2 * Real.cosh (ε / 2) * (Real.cosh (ε / 2) + 1))) ε := by
  have hfn : rrCml = fun x ↦
      Real.log 2 + Real.log (Real.cosh (x / 2)) - Real.log (Real.cosh (x / 2) + 1) :=
    funext rrCml_eq_log_two_add_log_cosh_sub
  rw [hfn]
  have hcosh : 0 < Real.cosh (ε / 2) := Real.cosh_pos (ε / 2)
  have hcosh1 : 0 < Real.cosh (ε / 2) + 1 := by positivity
  have hd1 := (((hasDerivAt_id ε).div_const 2).cosh).log hcosh.ne'
  have hd2 := ((((hasDerivAt_id ε).div_const 2).cosh).add (hasDerivAt_const ε (1 : ℝ))).log
    hcosh1.ne'
  refine (((hasDerivAt_const ε (Real.log 2)).add hd1).sub hd2).congr_deriv ?_
  dsimp only [id_eq, Pi.add_apply]
  field_simp [hcosh.ne', hcosh1.ne']
  ring

/-- Derivative of $h(\varepsilon) = 2 C_{\mathrm{ML}}(\varepsilon) - I_1(\varepsilon)$:
$h'(\varepsilon) = \frac{2 \sinh(\varepsilon / 2) \cosh(\varepsilon / 2) -
(\varepsilon / 2)(\cosh(\varepsilon / 2) + 1)}
{2 \cosh^2(\varepsilon / 2) (\cosh(\varepsilon / 2) + 1)}$
(`\label{lem:cml-i1}`, lines 1550--1560). -/
theorem hasDerivAt_two_mul_rrCml_sub_rrSingleSiloMI (ε : ℝ) :
    HasDerivAt (fun x ↦ 2 * rrCml x - rrSingleSiloMI x)
      ((2 * Real.sinh (ε / 2) * Real.cosh (ε / 2) - (ε / 2) * (Real.cosh (ε / 2) + 1)) /
        (2 * Real.cosh (ε / 2) ^ 2 * (Real.cosh (ε / 2) + 1))) ε := by
  have hcosh : 0 < Real.cosh (ε / 2) := Real.cosh_pos (ε / 2)
  have hcosh1 : 0 < Real.cosh (ε / 2) + 1 := by positivity
  have hd := ((hasDerivAt_rrCml ε).const_mul 2).sub (hasDerivAt_rrSingleSiloMI ε)
  refine hd.congr_deriv ?_
  field_simp [hcosh.ne', hcosh1.ne']

/-- **Lemma 3 (`\label{lem:cml-i1}`, strict inequality, line 1572)**:
For all $\varepsilon > 0$, $I_1(\varepsilon) / 2 < C_{\mathrm{ML}}(\varepsilon)$. -/
theorem half_rrSingleSiloMI_lt_rrCml {ε : ℝ} (hε : 0 < ε) :
    rrSingleSiloMI ε / 2 < rrCml ε := by
  let h : ℝ → ℝ := fun x ↦ 2 * rrCml x - rrSingleSiloMI x
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ h x :=
    fun x ↦ (hasDerivAt_two_mul_rrCml_sub_rrSingleSiloMI x).differentiableAt
  have hcont : ContinuousOn h (Ici 0) := (Differentiable.continuous hdiff).continuousOn
  have hmono : StrictMonoOn h (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hasDerivAt_two_mul_rrCml_sub_rrSingleSiloMI x).deriv]
    have ht : 0 < x / 2 := by linarith
    have hsinh : x / 2 < Real.sinh (x / 2) := Real.self_lt_sinh_iff.mpr ht
    have hcosh : 1 < Real.cosh (x / 2) := Real.one_lt_cosh.mpr ht.ne'
    have hnum : 0 < 2 * Real.sinh (x / 2) * Real.cosh (x / 2) -
        (x / 2) * (Real.cosh (x / 2) + 1) := by
      nlinarith
    have hden : 0 < 2 * Real.cosh (x / 2) ^ 2 * (Real.cosh (x / 2) + 1) := by positivity
    exact div_pos hnum hden
  have h0 : h 0 < h ε := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hε.le hε
  dsimp only [h] at h0
  rw [rrCml_zero, rrSingleSiloMI_zero, mul_zero, sub_zero] at h0
  linarith

/-- **Lemma 3 (`\label{lem:cml-i1}`, line 1530)**:
For all $\varepsilon > 0$, $I_1(\varepsilon) / 2 \le C_{\mathrm{ML}}(\varepsilon)$. -/
theorem half_rrSingleSiloMI_le_rrCml {ε : ℝ} (hε : 0 < ε) :
    rrSingleSiloMI ε / 2 ≤ rrCml ε :=
  (half_rrSingleSiloMI_lt_rrCml hε).le

/-- **Lemma 3 threshold consequence (`\label{lem:cml-i1}`, line 1533)**:
For all $n \ge 1$ and $\varepsilon > 0$,
$k_{\mathrm{ML}}^*(n, \varepsilon) \le 2 k^*(n, I_1(\varepsilon))$. -/
theorem kStarML_le_two_mul_kStar {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) :
    kStarML n ε ≤ 2 * kStar n (rrSingleSiloMI ε) := by
  rw [kStarML_def, kStar_def,
    show 2 * (Real.log (n : ℝ) / rrSingleSiloMI ε) =
      Real.log (n : ℝ) / (rrSingleSiloMI ε / 2) by ring]
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hI : 0 < rrSingleSiloMI ε / 2 := half_pos (rrSingleSiloMI_pos hε)
  exact div_le_div_of_nonneg_left hlog hI (half_rrSingleSiloMI_le_rrCml hε)

end DerivativesAndGlobalBounds

/-! ### Small-$\varepsilon$ Taylor Asymptotics and Large-$\varepsilon$ Unboundedness -/

section AsymptoticsAndUnboundedness

private lemma tendsto_sinh_div_nhdsNE_zero :
    Tendsto (fun x : ℝ ↦ Real.sinh x / x) (𝓝[≠] 0) (𝓝 1) :=
  (hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_sinh 0)).congr
    fun _ ↦ by simp [slope_def_field]

private lemma tendsto_half_nhdsNE_zero :
    Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ))
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    simp [hε]

private lemma tendsto_sinh_half_div_nhdsNE_zero :
    Tendsto (fun ε : ℝ ↦ Real.sinh (ε / 2) / (ε / 2)) (𝓝[≠] 0) (𝓝 1) :=
  tendsto_sinh_div_nhdsNE_zero.comp tendsto_half_nhdsNE_zero

private lemma tendsto_cosh_half_nhdsNE_zero :
    Tendsto (fun ε : ℝ ↦ Real.cosh (ε / 2)) (𝓝[≠] 0) (𝓝 1) :=
  tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa using (by fun_prop : Continuous fun ε : ℝ ↦ Real.cosh (ε / 2)).tendsto 0)

/-- Small-$\varepsilon$ leading-order limit $\lim_{\varepsilon \to 0} C_{\min}(\varepsilon) /
\varepsilon^2 = 1 / 2$ (`\label{lem:cmin-i1}`, line 623; `\label{app:calculations}`,
lines 1500, 1522). -/
theorem tendsto_rrCmin_div_sq_nhdsNE_zero :
    Tendsto (fun ε ↦ rrCmin ε / ε ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hlim : Tendsto
      (fun ε : ℝ ↦ (1 / 2) * (Real.sinh (ε / 2) / (ε / 2)) * (Real.cosh (ε / 2))⁻¹)
      (𝓝[≠] 0) (𝓝 ((1 / 2) * 1 * 1⁻¹)) :=
    (tendsto_const_nhds.mul tendsto_sinh_half_div_nhdsNE_zero).mul
      (tendsto_cosh_half_nhdsNE_zero.inv₀ one_ne_zero)
  rw [show (1 / 2 : ℝ) * 1 * 1⁻¹ = 1 / 2 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  rw [rrCmin_eq_mul_tanh, Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh (ε / 2) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hε, hcosh]

private lemma tendsto_sinh_sub_mul_cosh_div_cube_nhdsNE_zero :
    Tendsto (fun t : ℝ ↦ (Real.sinh t - t * Real.cosh t) / t ^ 3) (𝓝[≠] 0) (𝓝 (-1 / 3)) := by
  have hdf : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ Real.sinh x - x * Real.cosh x) (-t * Real.sinh t) t := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hd := (Real.hasDerivAt_sinh t).sub
      ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t))
    refine hd.congr_deriv ?_
    simp only [id_eq]
    ring
  have hdg : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simpa using (hasDerivAt_pow 3 t)
  have hg' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 3 * t ^ 2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ht)
  have hfa : Tendsto (fun x : ℝ ↦ Real.sinh x - x * Real.cosh x) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using
        (by fun_prop : Continuous fun x : ℝ ↦ Real.sinh x - x * Real.cosh x).tendsto 0)
  have hga : Tendsto (fun x : ℝ ↦ x ^ 3) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    convert (continuous_pow 3).tendsto (0 : ℝ)
    norm_num
  have hdiv : Tendsto (fun t : ℝ ↦ (-t * Real.sinh t) / (3 * t ^ 2))
      (𝓝[≠] 0) (𝓝 (-1 / 3)) := by
    have h1 : Tendsto (fun t : ℝ ↦ (-1 / 3) * (Real.sinh t / t))
        (𝓝[≠] 0) (𝓝 ((-1 / 3) * 1)) :=
      tendsto_const_nhds.mul tendsto_sinh_div_nhdsNE_zero
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    field_simp [ht]
  exact HasDerivAt.lhopital_zero_nhdsNE hdf hdg hg' hfa hga hdiv

/-- Fourth-order Taylor limit for $C_{\min}(\varepsilon)$:
$\lim_{\varepsilon \to 0} \frac{C_{\min}(\varepsilon) - \varepsilon^2 / 2}{\varepsilon^4} =
-\frac{1}{24}$ (`\label{lem:cmin-i1}`, line 623). -/
theorem tendsto_rrCmin_sub_half_sq_div_pow_four_nhdsNE_zero :
    Tendsto (fun ε ↦ (rrCmin ε - ε ^ 2 / 2) / ε ^ 4) (𝓝[≠] 0) (𝓝 (-1 / 24)) := by
  have hcomp : Tendsto
      (fun ε : ℝ ↦ (Real.sinh (ε / 2) - (ε / 2) * Real.cosh (ε / 2)) / (ε / 2) ^ 3)
      (𝓝[≠] 0) (𝓝 (-1 / 3)) :=
    tendsto_sinh_sub_mul_cosh_div_cube_nhdsNE_zero.comp tendsto_half_nhdsNE_zero
  have hlim : Tendsto
      (fun ε : ℝ ↦ (1 / 8) * (Real.cosh (ε / 2))⁻¹ *
        ((Real.sinh (ε / 2) - (ε / 2) * Real.cosh (ε / 2)) / (ε / 2) ^ 3))
      (𝓝[≠] 0) (𝓝 ((1 / 8) * 1⁻¹ * (-1 / 3))) :=
    (tendsto_const_nhds.mul (tendsto_cosh_half_nhdsNE_zero.inv₀ one_ne_zero)).mul hcomp
  rw [show (1 / 8 : ℝ) * 1⁻¹ * (-1 / 3) = -1 / 24 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  rw [rrCmin_eq_mul_tanh, Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh (ε / 2) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hε, hcosh]
  ring

private lemma tendsto_div_sq_nhdsNE_zero_of_hasDerivAt {f f' : ℝ → ℝ} {c : ℝ}
    (hf0 : f 0 = 0) (hdf : ∀ ε, HasDerivAt f (f' ε) ε)
    (hdiv : Tendsto (fun ε ↦ f' ε / (2 * ε)) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun ε ↦ f ε / ε ^ 2) (𝓝[≠] 0) (𝓝 c) := by
  refine HasDerivAt.lhopital_zero_nhdsNE (Filter.Eventually.of_forall hdf)
    (Filter.Eventually.of_forall fun ε ↦ by simpa using hasDerivAt_pow 2 ε) ?_
    (tendsto_nhdsWithin_of_tendsto_nhds (by simpa [hf0] using (hdf 0).continuousAt.tendsto))
    (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_pow 2).tendsto (0 : ℝ))) hdiv
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  exact mul_ne_zero two_ne_zero hε

/-- Small-$\varepsilon$ leading-order limit $\lim_{\varepsilon \to 0} I_1(\varepsilon) /
\varepsilon^2 = 1 / 8$ (`\label{lem:cmin-i1}`, line 624; `\label{app:calculations}`,
lines 1489, 1522). -/
theorem tendsto_rrSingleSiloMI_div_sq_nhdsNE_zero :
    Tendsto (fun ε ↦ rrSingleSiloMI ε / ε ^ 2) (𝓝[≠] 0) (𝓝 (1 / 8)) := by
  refine tendsto_div_sq_nhdsNE_zero_of_hasDerivAt rrSingleSiloMI_zero hasDerivAt_rrSingleSiloMI ?_
  have h1 : Tendsto (fun ε : ℝ ↦ (1 / 8) * (Real.cosh (ε / 2) ^ 2)⁻¹)
      (𝓝[≠] 0) (𝓝 ((1 / 8) * (1 ^ 2)⁻¹)) :=
    tendsto_const_nhds.mul ((tendsto_cosh_half_nhdsNE_zero.pow 2).inv₀ (by norm_num))
  rw [show (1 / 8 : ℝ) * (1 ^ 2)⁻¹ = 1 / 8 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  field_simp [hε]
  ring

/-- Fourth-order Taylor limit for $I_1(\varepsilon)$:
$\lim_{\varepsilon \to 0} \frac{I_1(\varepsilon) - \varepsilon^2 / 8}{\varepsilon^4} =
-\frac{1}{64}$ (`\label{lem:cmin-i1}`, line 624). -/
theorem tendsto_rrSingleSiloMI_sub_div_pow_four_nhdsNE_zero :
    Tendsto (fun ε ↦ (rrSingleSiloMI ε - ε ^ 2 / 8) / ε ^ 4) (𝓝[≠] 0) (𝓝 (-1 / 64)) := by
  have hdf : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun x ↦ rrSingleSiloMI x - x ^ 2 / 8)
        (-ε * Real.sinh (ε / 2) ^ 2 / (4 * Real.cosh (ε / 2) ^ 2)) ε := by
    refine Filter.Eventually.of_forall fun ε ↦ ?_
    have hd := (hasDerivAt_rrSingleSiloMI ε).sub ((hasDerivAt_pow 2 ε).div_const 8)
    refine hd.congr_deriv ?_
    have hcosh : Real.cosh (ε / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hsq := Real.cosh_sq_sub_sinh_sq (ε / 2)
    field_simp [hcosh]
    norm_num
    linear_combination -32 * ε * hsq
  have hdg : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * ε ^ 3) ε :=
    Filter.Eventually.of_forall fun ε ↦ by simpa using hasDerivAt_pow 4 ε
  have hg' : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), 4 * ε ^ 3 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hε)
  have hfa : Tendsto (fun x ↦ rrSingleSiloMI x - x ^ 2 / 8) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : ContinuousAt (fun x ↦ rrSingleSiloMI x - x ^ 2 / 8) 0 :=
      (hasDerivAt_rrSingleSiloMI 0).continuousAt.sub
        (((continuous_pow 2).div_const 8).continuousAt)
    simpa using hc.tendsto
  have hga : Tendsto (fun x : ℝ ↦ x ^ 4) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_pow 4).tendsto (0 : ℝ))
  have hdiv : Tendsto
      (fun ε : ℝ ↦ (-ε * Real.sinh (ε / 2) ^ 2 / (4 * Real.cosh (ε / 2) ^ 2)) / (4 * ε ^ 3))
      (𝓝[≠] 0) (𝓝 (-1 / 64)) := by
    have h1 : Tendsto
        (fun ε : ℝ ↦ (-1 / 64) * (Real.cosh (ε / 2) ^ 2)⁻¹ *
          (Real.sinh (ε / 2) / (ε / 2)) ^ 2)
        (𝓝[≠] 0) (𝓝 ((-1 / 64) * (1 ^ 2)⁻¹ * 1 ^ 2)) :=
      (tendsto_const_nhds.mul ((tendsto_cosh_half_nhdsNE_zero.pow 2).inv₀ (by norm_num))).mul
        (tendsto_sinh_half_div_nhdsNE_zero.pow 2)
    rw [show (-1 / 64 : ℝ) * (1 ^ 2)⁻¹ * 1 ^ 2 = -1 / 64 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    field_simp [hε]
    ring
  exact HasDerivAt.lhopital_zero_nhdsNE hdf hdg hg' hfa hga hdiv

/-- Small-$\varepsilon$ leading-order limit for the Bhattacharyya distance:
$\lim_{\varepsilon \to 0} B(\varepsilon) / \varepsilon^2 = 1 / 8$
(`\label{app:calculations}`, lines 1516, 1523). -/
theorem tendsto_rrBhattacharyyaDist_div_sq_nhdsNE_zero :
    Tendsto (fun ε ↦ rrBhattacharyyaDist ε / ε ^ 2) (𝓝[≠] 0) (𝓝 (1 / 8)) := by
  refine tendsto_div_sq_nhdsNE_zero_of_hasDerivAt rrBhattacharyyaDist_zero
    hasDerivAt_rrBhattacharyyaDist ?_
  have h1 : Tendsto
      (fun ε : ℝ ↦ (1 / 8) * (Real.cosh (ε / 2))⁻¹ * (Real.sinh (ε / 2) / (ε / 2)))
      (𝓝[≠] 0) (𝓝 ((1 / 8) * 1⁻¹ * 1)) :=
    (tendsto_const_nhds.mul (tendsto_cosh_half_nhdsNE_zero.inv₀ one_ne_zero)).mul
      tendsto_sinh_half_div_nhdsNE_zero
  rw [show (1 / 8 : ℝ) * 1⁻¹ * 1 = 1 / 8 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  field_simp [hε]
  ring

/-- Small-$\varepsilon$ leading-order limit for the ML rate $C_{\mathrm{ML}}(\varepsilon)$:
$\lim_{\varepsilon \to 0} C_{\mathrm{ML}}(\varepsilon) / \varepsilon^2 = 1 / 16$
(`\label{app:calculations}`, lines 1518, 1524). -/
theorem tendsto_rrCml_div_sq_nhdsNE_zero :
    Tendsto (fun ε ↦ rrCml ε / ε ^ 2) (𝓝[≠] 0) (𝓝 (1 / 16)) := by
  refine tendsto_div_sq_nhdsNE_zero_of_hasDerivAt rrCml_zero hasDerivAt_rrCml ?_
  have h1 : Tendsto
      (fun ε : ℝ ↦ (1 / 8) * (Real.cosh (ε / 2) * (Real.cosh (ε / 2) + 1))⁻¹ *
        (Real.sinh (ε / 2) / (ε / 2)))
      (𝓝[≠] 0) (𝓝 ((1 / 8) * (1 * (1 + 1))⁻¹ * 1)) :=
    (tendsto_const_nhds.mul
      ((tendsto_cosh_half_nhdsNE_zero.mul
        (tendsto_cosh_half_nhdsNE_zero.add tendsto_const_nhds)).inv₀ (by norm_num))).mul
      tendsto_sinh_half_div_nhdsNE_zero
  rw [show (1 / 8 : ℝ) * (1 * (1 + 1))⁻¹ * 1 = 1 / 16 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  field_simp [hε]
  ring

/-- **Lemma 2(i) limit (`\label{lem:cmin-i1}`, line 581; `\label{app:calculations}`,
line 1506)**:
$\lim_{\varepsilon \to 0} C_{\min}(\varepsilon) / I_1(\varepsilon) = 4$. -/
theorem tendsto_rrCmin_div_rrSingleSiloMI_nhdsNE_zero :
    Tendsto (fun ε ↦ rrCmin ε / rrSingleSiloMI ε) (𝓝[≠] 0) (𝓝 4) := by
  have hlim : Tendsto
      (fun ε : ℝ ↦ (rrCmin ε / ε ^ 2) / (rrSingleSiloMI ε / ε ^ 2))
      (𝓝[≠] 0) (𝓝 ((1 / 2) / (1 / 8))) :=
    tendsto_rrCmin_div_sq_nhdsNE_zero.div tendsto_rrSingleSiloMI_div_sq_nhdsNE_zero (by norm_num)
  rw [show (1 / 2 : ℝ) / (1 / 8) = 4 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hε) _ _

/-- Right-hand limit $\lim_{\varepsilon \to 0^+} C_{\min}(\varepsilon) / I_1(\varepsilon) = 4$. -/
theorem tendsto_rrCmin_div_rrSingleSiloMI_nhdsGT_zero :
    Tendsto (fun ε ↦ rrCmin ε / rrSingleSiloMI ε) (𝓝[>] 0) (𝓝 4) :=
  tendsto_rrCmin_div_rrSingleSiloMI_nhdsNE_zero.mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

/-- Small-$\varepsilon$ ratio limit $\lim_{\varepsilon \to 0} I_1(\varepsilon) /
C_{\mathrm{ML}}(\varepsilon) = 2$ (`\label{rem:constant}`, line 722; `\label{app:calculations}`,
lines 1522--1524). -/
theorem tendsto_rrSingleSiloMI_div_rrCml_nhdsNE_zero :
    Tendsto (fun ε ↦ rrSingleSiloMI ε / rrCml ε) (𝓝[≠] 0) (𝓝 2) := by
  have hlim : Tendsto
      (fun ε : ℝ ↦ (rrSingleSiloMI ε / ε ^ 2) / (rrCml ε / ε ^ 2))
      (𝓝[≠] 0) (𝓝 ((1 / 8) / (1 / 16))) :=
    tendsto_rrSingleSiloMI_div_sq_nhdsNE_zero.div tendsto_rrCml_div_sq_nhdsNE_zero (by norm_num)
  rw [show (1 / 8 : ℝ) / (1 / 16) = 2 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hε) _ _

/-- **Lemma 2(ii) (`\label{lem:cmin-i1}`, lines 583, 622--625)**:
Small-$\varepsilon$ quadratic asymptotic expansion
$C_{\min}(\varepsilon) / I_1(\varepsilon) = 4 + \varepsilon^2 / 6 + o(\varepsilon^2)$, expressed
as $\lim_{\varepsilon \to 0} \frac{C_{\min}(\varepsilon) / I_1(\varepsilon) - 4}{\varepsilon^2} =
\frac{1}{6}$. -/
theorem tendsto_rrCmin_div_rrSingleSiloMI_sub_four_div_sq_nhdsNE_zero :
    Tendsto (fun ε ↦ (rrCmin ε / rrSingleSiloMI ε - 4) / ε ^ 2) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
  have hnum : Tendsto
      (fun ε : ℝ ↦ (rrCmin ε - ε ^ 2 / 2) / ε ^ 4 -
        4 * ((rrSingleSiloMI ε - ε ^ 2 / 8) / ε ^ 4))
      (𝓝[≠] 0) (𝓝 (-1 / 24 - 4 * (-1 / 64))) :=
    tendsto_rrCmin_sub_half_sq_div_pow_four_nhdsNE_zero.sub
      (tendsto_const_nhds.mul tendsto_rrSingleSiloMI_sub_div_pow_four_nhdsNE_zero)
  have hlim : Tendsto
      (fun ε : ℝ ↦ ((rrCmin ε - ε ^ 2 / 2) / ε ^ 4 -
        4 * ((rrSingleSiloMI ε - ε ^ 2 / 8) / ε ^ 4)) / (rrSingleSiloMI ε / ε ^ 2))
      (𝓝[≠] 0) (𝓝 ((-1 / 24 - 4 * (-1 / 64)) / (1 / 8))) :=
    hnum.div tendsto_rrSingleSiloMI_div_sq_nhdsNE_zero (by norm_num)
  rw [show (-1 / 24 - 4 * (-1 / 64 : ℝ)) / (1 / 8) = 1 / 6 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  have hI : rrSingleSiloMI ε ≠ 0 := (rrSingleSiloMI_pos_of_ne_zero hε).ne'
  field_simp [hε, hI]
  ring

/-- **Lemma 2(iii) divergence (`\label{lem:cmin-i1}`, lines 628--629)**:
As $\varepsilon \to \infty$, $C_{\min}(\varepsilon) / I_1(\varepsilon) \to \infty$. -/
theorem tendsto_rrCmin_div_rrSingleSiloMI_atTop :
    Tendsto (fun ε ↦ rrCmin ε / rrSingleSiloMI ε) atTop atTop := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlin : Tendsto (fun ε : ℝ ↦ (1 / (2 * Real.log 2)) * ε) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with ε hε
  have hε_pos : 0 < ε := by linarith
  have hexp : 3 ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
  have hq : rrFlipProb ε ≤ 1 / 4 := by
    rw [rrFlipProb_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcmin : ε / 2 ≤ rrCmin ε := by
    rw [rrCmin_def]
    nlinarith
  have hI_pos : 0 < rrSingleSiloMI ε := rrSingleSiloMI_pos hε_pos
  have hI_lt : rrSingleSiloMI ε ≤ Real.log 2 := (rrSingleSiloMI_lt_log_two ε).le
  calc
    (1 / (2 * Real.log 2)) * ε = (ε / 2) / Real.log 2 := by ring
    _ ≤ (ε / 2) / rrSingleSiloMI ε :=
      div_le_div_of_nonneg_left (by positivity) hI_pos hI_lt
    _ ≤ rrCmin ε / rrSingleSiloMI ε :=
      div_le_div_of_nonneg_right hcmin hI_pos.le

/-- **Lemma 2(iii) (`\label{lem:cmin-i1}`, lines 584--585)**:
There is no finite constant $c_2 \in \mathbb{R}$ such that $C_{\min}(\varepsilon) \le c_2
I_1(\varepsilon)$ holds for all $\varepsilon > 0$. -/
theorem not_exists_rrCmin_le_const_mul_rrSingleSiloMI :
    ¬ ∃ c₂ : ℝ, ∀ ε > 0, rrCmin ε ≤ c₂ * rrSingleSiloMI ε := by
  rintro ⟨c₂, hc₂⟩
  have hev := (tendsto_rrCmin_div_rrSingleSiloMI_atTop.eventually_gt_atTop (max c₂ 1)).and
    (eventually_gt_atTop (0 : ℝ))
  rcases hev.exists with ⟨ε, hgt, hε⟩
  have hI : 0 < rrSingleSiloMI ε := rrSingleSiloMI_pos hε
  have hle : rrCmin ε / rrSingleSiloMI ε ≤ c₂ := (div_le_iff₀ hI).mpr (hc₂ ε hε)
  linarith [le_max_left c₂ 1]

end AsymptoticsAndUnboundedness

end Papers.arxiv_2606_16763
