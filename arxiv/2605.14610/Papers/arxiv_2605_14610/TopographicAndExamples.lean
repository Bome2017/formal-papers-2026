module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Zabolotnii, "Parametrically Adaptive
   Transition Polynomial: a Signed-Parity Continuous-alpha Extension of Kunchenko Stochastic
   Polynomials", arXiv:2605.14610 (v5), https://arxiv.org/abs/2605.14610v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Papers.arxiv_2605_14610.DegeneracyAndSolver
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Topographic Classification $(\varkappa, k)$ and $\mathrm{Uniform}(-1, 1)$ Realization

Formalization of the Novitsky–Zograf topographic classification plane $(\varkappa, k)$ (§2.5,
§6.7), the abstract Stein-identity optimality corollary, and an explicit $\mathrm{Uniform}(-1, 1)$
(`TauCeti.Probability.uniformMeasure (-1) 1`) probability-space realization proving joint
satisfiability of the positive-definiteness and efficiency theorems as well as the second-order
limit $\lim_{\alpha \to 1/2} g_2(\alpha) = 1/2 \neq 1$ (`arXiv:2605.14610v5`).

## Main declarations

- `Papers.arxiv_2605_14610.entropicError`,
  `Papers.arxiv_2605_14610.entropyCoeff`,
  `Papers.arxiv_2605_14610.shannonDiffEntropy_translate`,
  `Papers.arxiv_2605_14610.entropyCoeff_translate`,
  `Papers.arxiv_2605_14610.shannonDiffEntropy_neg`,
  `Papers.arxiv_2605_14610.entropyCoeff_dilateDensity`,
  `Papers.arxiv_2605_14610.entropyCoeff_affine`,
  `Papers.arxiv_2605_14610.entropyCoeff_le_gaussian`,
  `Papers.arxiv_2605_14610.entropyCoeff_eq_gaussian_iff`,
  `Papers.arxiv_2605_14610.entropyCoeff_isotropicGaussianPDF`,
  `Papers.arxiv_2605_14610.entropyCoeff_ge_of_bounded_density`.
- `Papers.arxiv_2605_14610.contrexcess`,
  `Papers.arxiv_2605_14610.contrexcess_eq_variance_div_sqrt_fourthMoment`,
  `Papers.arxiv_2605_14610.fourthMoment_ge_sq_secondMoment`,
  `Papers.arxiv_2605_14610.excessKurtosis_ge_neg_two`,
  `Papers.arxiv_2605_14610.contrexcess_pos_and_le_one`,
  `Papers.arxiv_2605_14610.contrexcess_eq_one_iff`,
  `Papers.arxiv_2605_14610.contrexcess_canonical_values`.
- `Papers.arxiv_2605_14610.g2ClosedForm_eq_one_of_stein`.
- `Papers.arxiv_2605_14610.uniformUnitMeasure_integrable_rpow_abs`,
  `Papers.arxiv_2605_14610.uniformUnitMeasure_integral_rpow_abs`,
  `Papers.arxiv_2605_14610.uniformUnitMeasure_symm`,
  `Papers.arxiv_2605_14610.uniformUnitMeasure_centered`,
  `Papers.arxiv_2605_14610.uniformUnitMeasure_patpCorrelantMatrix_posDef_of_gt_neg_half`,
  `Papers.arxiv_2605_14610.uniformUnitMeasure_patpCorrelantMatrix_posDef`,
  `Papers.arxiv_2605_14610.uniformUnitMeasure_patp6_posDef_at_nonpos_exponents`,
  `Papers.arxiv_2605_14610.uniformUnitMeasure_g2ClosedForm_one`,
  `Papers.arxiv_2605_14610.uniformUnitMeasure_hasDerivAt_expectation_one`,
  `Papers.arxiv_2605_14610.uniformUnitMeasure_hasDerivAt_expectation_zero`,
  `Papers.arxiv_2605_14610.uniformUnitMeasure_tendsto_g2ClosedForm_half`.

## Source correspondence

- `sec2_background.tex`:
  - `\label{eq:shannon-entropy}`, `\label{eq:entropy-coeff}`:
    `entropicError`, `entropyCoeff`, `entropyCoeff_pos`, `shannonDiffEntropy_translate`,
    `entropyCoeff_translate`, `shannonDiffEntropy_neg`, `entropyCoeff_dilateDensity`,
    `entropyCoeff_affine`, `entropyCoeff_le_gaussian`, `entropyCoeff_eq_gaussian_iff`,
    `entropyCoeff_isotropicGaussianPDF`, `entropyCoeff_ge_of_bounded_density`.
  - `\label{eq:contrexcess}` (`\S\ref{sec:bg:entropy}`): `contrexcess`,
    `contrexcess_eq_variance_div_sqrt_fourthMoment`, `fourthMoment_ge_sq_secondMoment`,
    `excessKurtosis_ge_neg_two`, `contrexcess_pos_and_le_one`, `contrexcess_eq_one_iff`,
    `contrexcess_canonical_values`.
- `sec4_efficiency.tex`:
  - `\S\ref{sec:eff:s2}`, `\S\ref{sec:eff:heavy}`, `\S\ref{sec:eff:unimodal}`:
    `g2ClosedForm_eq_one_of_stein`, `uniformUnitMeasure_hasDerivAt_expectation_one`,
    `uniformUnitMeasure_hasDerivAt_expectation_zero`,
    `uniformUnitMeasure_tendsto_g2ClosedForm_half`.
- `sec6_illustrations.tex`:
  - `\S\ref{sec:ill:canonical}`, `\S\ref{sec:ill:topographic}`:
    `uniformUnitMeasure_patpCorrelantMatrix_posDef`, `uniformUnitMeasure_g2ClosedForm_one`.

## Formalization notes

- In `sec4_efficiency.tex` (§4.3, lines 274 and 348), the manuscript claims
  $\lim_{\alpha \to 1/2} g_2(\alpha) = 1$. Theorem `uniformUnitMeasure_tendsto_g2ClosedForm_half`
  provides a compiling counterexample on the $\mathrm{Uniform}(-1, 1)$ distribution, proving
  $\lim_{\alpha \to 1/2} g_2(\alpha) = 1/2 \neq 1$. See `Papers/arxiv_2605_14610/README.md`
  (## Formalization Notes).
-/

@[expose] public section

namespace Papers.arxiv_2605_14610

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### Entropic error value and entropy coefficient -/

/-- Novitsky–Zograf entropic error value $\Delta_{\mathrm{e}}(f) = \frac{1}{2} e^{H(f)}$ of a
one-dimensional density $f : \mathbb{R} \to \mathbb{R}$, where $H(f)$ is Shannon differential
entropy (`InformationTheory.shannonDiffEntropy`). -/
noncomputable def entropicError (f : ℝ → ℝ) : ℝ :=
  (1 / 2) * Real.exp (shannonDiffEntropy f)

/-- Definitional unfolding of `entropicError`. -/
theorem entropicError_def (f : ℝ → ℝ) :
    entropicError f = (1 / 2) * Real.exp (shannonDiffEntropy f) := rfl

/-- Strict positivity of the entropic error value $\Delta_{\mathrm{e}}(f) > 0$. -/
theorem entropicError_pos (f : ℝ → ℝ) : 0 < entropicError f := by
  rw [entropicError_def]
  positivity

/-- Dimensionless entropy coefficient $k(f, \sigma) = \frac{\Delta_{\mathrm{e}}(f)}{\sigma}
= \frac{e^{H(f)}}{2\sigma}$ of a density $f$ with standard deviation $\sigma > 0$. -/
noncomputable def entropyCoeff (f : ℝ → ℝ) (σ : ℝ) : ℝ :=
  entropicError f / σ

/-- Definitional unfolding of `entropyCoeff`. -/
theorem entropyCoeff_def (f : ℝ → ℝ) (σ : ℝ) :
    entropyCoeff f σ = entropicError f / σ := rfl

/-- Strict positivity of $k(f, \sigma)$ whenever $\sigma > 0$. -/
theorem entropyCoeff_pos (f : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) : 0 < entropyCoeff f σ :=
  div_pos (entropicError_pos f) hσ

/-- Scale invariance of the entropy coefficient: dilating a random variable by $c > 0$
(which maps its density $f$ to `dilateDensity c⁻¹ f` and scales $\sigma$ to $c\,\sigma$)
leaves $k$ invariant. -/
theorem entropyCoeff_dilateDensity {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : IsProbabilityDensity f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume) (σ : ℝ) :
    entropyCoeff (dilateDensity c⁻¹ f) (c * σ) = entropyCoeff f σ := by
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
  rw [entropyCoeff_def, entropyCoeff_def, entropicError_def, entropicError_def,
    shannonDiffEntropy_dilateDensity hc_inv hf hlog]
  simp only [Module.finrank_self, Nat.cast_one, one_mul, Real.log_inv, sub_neg_eq_add]
  rw [Real.exp_add, Real.exp_log hc]
  field_simp [hc.ne']

/-- Translation invariance of Shannon differential entropy on $\mathbb{R}$:
$H(f(\cdot - b)) = H(f)$. -/
theorem shannonDiffEntropy_translate (b : ℝ) (f : ℝ → ℝ) :
    shannonDiffEntropy (fun x ↦ f (x - b)) = shannonDiffEntropy f := by
  rw [shannonDiffEntropy_def, shannonDiffEntropy_def,
    MeasureTheory.integral_sub_right_eq_self (fun x ↦ f x * Real.log (f x)) b]

/-- Shift invariance of the entropy coefficient: $k(f(\cdot - b), \sigma) = k(f, \sigma)$. -/
theorem entropyCoeff_translate (b : ℝ) (f : ℝ → ℝ) (σ : ℝ) :
    entropyCoeff (fun x ↦ f (x - b)) σ = entropyCoeff f σ := by
  rw [entropyCoeff_def, entropyCoeff_def, entropicError_def, entropicError_def,
    shannonDiffEntropy_translate]

/-- Reflection invariance of Shannon differential entropy on $\mathbb{R}$:
$H(f(-\cdot)) = H(f)$. -/
theorem shannonDiffEntropy_neg (f : ℝ → ℝ) :
    shannonDiffEntropy (fun x ↦ f (-x)) = shannonDiffEntropy f := by
  rw [shannonDiffEntropy_def, shannonDiffEntropy_def,
    MeasureTheory.integral_neg_eq_self (fun x ↦ f x * Real.log (f x)) volume]

/-- Full affine (scale-and-shift) invariance of the entropy coefficient (`sec2_background.tex`,
lines 441–444): for every $c \neq 0$ and $b \in \mathbb{R}$,
$k(c\xi + b) = k(\xi)$. -/
theorem entropyCoeff_affine {c : ℝ} (hc : c ≠ 0) (b : ℝ) {f : ℝ → ℝ}
    (hf : IsProbabilityDensity f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume) (σ : ℝ) :
    entropyCoeff (fun x ↦ |c|⁻¹ * f ((x - b) / c)) (|c| * σ) = entropyCoeff f σ := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have ha : 0 < -c := neg_pos.mpr hc_neg
    let g : ℝ → ℝ := fun y ↦ f (-y)
    have hg : IsProbabilityDensity g :=
      ⟨fun y ↦ hf.nonneg (-y), hf.integrable.comp_neg,
        (MeasureTheory.integral_neg_eq_self f volume).trans hf.integral_eq_one⟩
    have hg_log : Integrable (fun y ↦ g y * Real.log (g y)) volume := hlog.comp_neg
    have heq : (fun x : ℝ ↦ |c|⁻¹ * f ((x - b) / c)) =
        fun x : ℝ ↦ dilateDensity (-c)⁻¹ g (x - b) := by
      ext x
      rw [dilateDensity_of_pos (inv_pos.mpr ha), Module.finrank_self, pow_one,
        abs_of_neg hc_neg, smul_eq_mul]
      congr 1
      dsimp only [g]
      congr 1
      field_simp [hc]
    rw [heq, entropyCoeff_translate, abs_of_neg hc_neg,
      entropyCoeff_dilateDensity ha hg hg_log,
      entropyCoeff_def, entropyCoeff_def, entropicError_def, entropicError_def,
      shannonDiffEntropy_neg]
  · have heq : (fun x : ℝ ↦ |c|⁻¹ * f ((x - b) / c)) =
        fun x : ℝ ↦ dilateDensity c⁻¹ f (x - b) := by
      ext x
      rw [dilateDensity_of_pos (inv_pos.mpr hc_pos), Module.finrank_self, pow_one,
        abs_of_pos hc_pos, smul_eq_mul, div_eq_inv_mul]
    rw [heq, entropyCoeff_translate, abs_of_pos hc_pos,
      entropyCoeff_dilateDensity hc_pos hf hlog]

private lemma memLp_id_two_withDensity_of_hasFiniteSecondMoment {f : ℝ → ℝ}
    (hf : HasFiniteSecondMoment f) :
    MemLp id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  change eLpNorm id 2 (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) < ⊤
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    aestronglyMeasurable_id]
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_withDensity_eq_lintegral_mul₀
    hf.isProbabilityDensity.integrable.aemeasurable.ennreal_ofReal (by fun_prop)]
  have hfin : (∫⁻ x : ℝ, ‖‖x‖ ^ 2 * f x‖ₑ ∂volume) < ⊤ :=
    hf.integrable_norm_sq_mul.hasFiniteIntegral
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x ↦ ?_)) hfin
  have hfx_nn : 0 ≤ f x := hf.isProbabilityDensity.nonneg x
  have hnorm_sq : ‖‖x‖ ^ 2 * f x‖ₑ = ENNReal.ofReal (f x * ‖x‖ ^ 2) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hfx_nn), mul_comm]
  have hrpow : (‖id x‖ₑ) ^ (2 : ℝ) = ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [id_eq, Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (norm_nonneg x)]
  dsimp only [Pi.mul_apply]
  rw [hrpow, ← ENNReal.ofReal_mul hfx_nn, hnorm_sq]

private lemma variance_id_withDensity_pos {f : ℝ → ℝ} (hf : HasFiniteSecondMoment f) :
    0 < ProbabilityTheory.variance id (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  let P : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have : IsProbabilityMeasure P := hf.isProbabilityDensity.isProbabilityMeasure_withDensity
  have h2 : MemLp id 2 P := memLp_id_two_withDensity_of_hasFiniteSecondMoment hf
  rcases (variance_nonneg id P).eq_or_lt with hvar0 | hvar_pos
  · have hdirac := InformationTheory.eq_dirac_of_variance_id_eq_zero h2 hvar0.symm
    have hm_zero : P {∫ x, x ∂P} = 0 :=
      withDensity_absolutelyContinuous _ _ Real.volume_singleton
    have hm_one : P {∫ x, x ∂P} = 1 := by
      rw [hdirac]
      simp
    exact False.elim (one_ne_zero (hm_one.symm.trans hm_zero))
  · exact hvar_pos

private lemma diffEntropy_withDensity_eq_coe_shannonDiffEntropy {f : ℝ → ℝ}
    (hf : IsProbabilityDensity f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    diffEntropy (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ((shannonDiffEntropy f : ℝ) : EReal) := by
  let P : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hac : P ≪ volume := withDensity_absolutelyContinuous _ _
  have hrn : P.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    Measure.rnDeriv_withDensity₀ volume hf.integrable.aemeasurable.ennreal_ofReal
  have hae : (fun x ↦ (P.rnDeriv volume x).toReal * Real.log (P.rnDeriv volume x).toReal) =ᵐ[volume]
      fun x ↦ f x * Real.log (f x) := by
    filter_upwards [hrn] with x hx
    change P.rnDeriv volume x = ENNReal.ofReal (f x) at hx
    rw [hx, ENNReal.toReal_ofReal (hf.nonneg x)]
  have hi : Integrable (fun x ↦ (P.rnDeriv volume x).toReal * Real.log (P.rnDeriv volume x).toReal)
      volume := hlog.congr hae.symm
  rw [diffEntropy_def, relDiffEntropy_of_integrable hac hi, integral_congr_ae hae,
    ← shannonDiffEntropy_def]

private lemma exp_half_log_two_pi_exp_mul (v₀ : ℝ) (hv₀ : 0 < v₀) :
    Real.exp (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v₀)) =
      Real.sqrt (2 * Real.pi * Real.exp 1) * Real.sqrt v₀ := by
  rw [mul_comm (2⁻¹ : ℝ), Real.exp_mul, Real.exp_log (by positivity), ← one_div,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity)]

/-- Gaussian maximum-entropy upper bound on the entropy coefficient: for every one-dimensional
probability density $f$ with finite second moment and integrable $f \ln f$, letting
$\sigma(f) = \sqrt{\mathrm{Var}[f]} > 0$ be its standard deviation,
$$k(f, \sigma(f)) \le \frac{\sqrt{2\pi e}}{2}.$$ -/
theorem entropyCoeff_le_gaussian {f : ℝ → ℝ}
    (hf : HasFiniteSecondMoment f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    entropyCoeff f
        (Real.sqrt (ProbabilityTheory.variance id
          (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))) ≤
      Real.sqrt (2 * Real.pi * Real.exp 1) / 2 := by
  let P : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have : IsProbabilityMeasure P := hf.isProbabilityDensity.isProbabilityMeasure_withDensity
  have h2 : MemLp id 2 P := memLp_id_two_withDensity_of_hasFiniteSecondMoment hf
  have hv₀ : 0 < ProbabilityTheory.variance id P := variance_id_withDensity_pos hf
  have hσ_pos : 0 < Real.sqrt (ProbabilityTheory.variance id P) := Real.sqrt_pos.mpr hv₀
  have hdiff := diffEntropy_le_of_variance_le h2 hv₀ le_rfl
  rw [diffEntropy_withDensity_eq_coe_shannonDiffEntropy hf.isProbabilityDensity hlog,
    EReal.coe_le_coe_iff] at hdiff
  have hexp := Real.exp_le_exp.mpr hdiff
  rw [exp_half_log_two_pi_exp_mul _ hv₀] at hexp
  rw [entropyCoeff_def, entropicError_def, div_le_div_iff₀ hσ_pos (by norm_num)]
  calc
    1 / 2 * Real.exp (shannonDiffEntropy f) * 2 = Real.exp (shannonDiffEntropy f) := by ring
    _ ≤ Real.sqrt (2 * Real.pi * Real.exp 1) * Real.sqrt (ProbabilityTheory.variance id P) := hexp

/-- Gaussian equality characterization for the entropy coefficient: for every one-dimensional
probability density $f$ with finite second moment and integrable $f \ln f$,
$k(f, \sqrt{\mathrm{Var}[f]}) = \sqrt{2\pi e}/2$ if and only if the induced probability
measure equals the Gaussian law with the same mean and variance. -/
theorem entropyCoeff_eq_gaussian_iff {f : ℝ → ℝ}
    (hf : HasFiniteSecondMoment f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    entropyCoeff f
        (Real.sqrt (ProbabilityTheory.variance id
          (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))) =
      Real.sqrt (2 * Real.pi * Real.exp 1) / 2 ↔
      volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
        ProbabilityTheory.gaussianReal
          (∫ x, x ∂volume.withDensity fun x ↦ ENNReal.ofReal (f x))
          (ProbabilityTheory.variance id
            (volume.withDensity fun x ↦ ENNReal.ofReal (f x))).toNNReal := by
  let P : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have : IsProbabilityMeasure P := hf.isProbabilityDensity.isProbabilityMeasure_withDensity
  have h2 : MemLp id 2 P := memLp_id_two_withDensity_of_hasFiniteSecondMoment hf
  have hv₀ : 0 < ProbabilityTheory.variance id P := variance_id_withDensity_pos hf
  have hσ_pos : 0 < Real.sqrt (ProbabilityTheory.variance id P) := Real.sqrt_pos.mpr hv₀
  have hiff := diffEntropy_eq_iff_gaussianReal h2 hv₀ le_rfl
  rw [diffEntropy_withDensity_eq_coe_shannonDiffEntropy hf.isProbabilityDensity hlog,
    EReal.coe_eq_coe_iff, ← Real.exp_eq_exp, exp_half_log_two_pi_exp_mul _ hv₀] at hiff
  refine Iff.trans ?_ hiff
  rw [entropyCoeff_def, entropicError_def, div_eq_div_iff hσ_pos.ne' (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Exact Gaussian equality for the entropy coefficient: for every variance $v > 0$,
$$k(\mathcal{N}(0, v), \sqrt{v}) = \frac{\sqrt{2\pi e}}{2}.$$ -/
theorem entropyCoeff_isotropicGaussianPDF {v : ℝ} (hv : 0 < v) :
    entropyCoeff (isotropicGaussianPDF v) (Real.sqrt v) =
      Real.sqrt (2 * Real.pi * Real.exp 1) / 2 := by
  rw [entropyCoeff_def, entropicError_def, shannonDiffEntropy_isotropicGaussianPDF (E := ℝ) hv]
  simp only [Module.finrank_self, Nat.cast_one]
  rw [mul_comm (1 / 2 : ℝ) (Real.log _), Real.exp_mul, Real.exp_log (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity)]
  have hsq : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  field_simp [hsq]

/-- Lower bound on the entropy coefficient for any probability density $f$ bounded above by
$M > 0$:
$$\frac{1}{2\sigma M} \le k(f, \sigma).$$ -/
theorem entropyCoeff_ge_of_bounded_density {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ) (hbound : ∀ x, f x ≤ M) :
    1 / (2 * σ * M) ≤ entropyCoeff f σ := by
  have hle : (fun x ↦ -(Real.log M * f x)) ≤ fun x ↦ -(f x * Real.log (f x)) := by
    intro x
    rw [neg_le_neg_iff, mul_comm (Real.log M) (f x)]
    rcases (hf.nonneg x).eq_or_lt with hfx0 | hfx_pos
    · simp [← hfx0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hfx_pos (hbound x)) hfx_pos.le
  have hM_int : Integrable (fun x ↦ -(Real.log M * f x)) volume :=
    (hf.integrable.const_mul (Real.log M)).neg
  have hint : -Real.log M ≤ shannonDiffEntropy f := by
    have hm : ∫ x, -(Real.log M * f x) ≤ ∫ x, -(f x * Real.log (f x)) :=
      integral_mono hM_int hlog.neg hle
    rw [integral_neg, integral_neg, integral_const_mul, hf.integral_eq_one, mul_one] at hm
    rwa [shannonDiffEntropy_def]
  have hexp : M⁻¹ ≤ Real.exp (shannonDiffEntropy f) := by
    calc
      M⁻¹ = Real.exp (-Real.log M) := by rw [Real.exp_neg, Real.exp_log hM]
      _ ≤ Real.exp (shannonDiffEntropy f) := Real.exp_le_exp.mpr hint
  rw [entropyCoeff_def, entropicError_def, div_le_div_iff₀ (by positivity) hσ]
  calc
    1 * σ = M⁻¹ * M * σ := by field_simp [hM.ne']
    _ ≤ Real.exp (shannonDiffEntropy f) * M * σ := by gcongr
    _ = 1 / 2 * Real.exp (shannonDiffEntropy f) * (2 * σ * M) := by ring

/-! ### Contrexcess $\varkappa$ -/

/-- Contrexcess $\varkappa = 1 / \sqrt{\gamma_4 + 3}$. -/
noncomputable def contrexcess (γ₄ : ℝ) : ℝ :=
  1 / Real.sqrt (γ₄ + 3)

/-- Definitional unfolding of `contrexcess`. -/
theorem contrexcess_def (γ₄ : ℝ) :
    contrexcess γ₄ = 1 / Real.sqrt (γ₄ + 3) := rfl

/-- Moment-ratio representation of contrexcess: when $c_2 > 0$, $m_4 > 0$, and
$c_4 = m_4 - 3 c_2^2$,
$$\varkappa = \frac{1}{\sqrt{\gamma_4 + 3}} = \frac{c_2}{\sqrt{m_4}}.$$ -/
theorem contrexcess_eq_variance_div_sqrt_fourthMoment {c₂ m₄ : ℝ} (hc₂ : 0 < c₂) (hm₄ : 0 < m₄) :
    contrexcess (excessKurtosis c₂ (m₄ - 3 * c₂ ^ 2)) = c₂ / Real.sqrt m₄ := by
  rw [contrexcess_def, excessKurtosis_def]
  have hsum : (m₄ - 3 * c₂ ^ 2) / c₂ ^ 2 + 3 = m₄ / c₂ ^ 2 := by
    field_simp [hc₂.ne']
    ring
  rw [hsum, Real.sqrt_div hm₄.le, Real.sqrt_sq hc₂.le]
  field_simp [hc₂.ne', (Real.sqrt_pos.mpr hm₄).ne']

/-- Fourth-moment lower bound $m_4 \ge m_2^2$ for any square-integrable squared residual on a
probability space, proved from $\mathbb{E}[(X^2 - m_2)^2] \ge 0$. -/
theorem fourthMoment_ge_sq_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h4 : MemLp (fun ω ↦ X ω ^ 2) 2 μ) :
    (∫ ω, X ω ^ 2 ∂μ) ^ 2 ≤ ∫ ω, X ω ^ 4 ∂μ := by
  set m₂ : ℝ := ∫ ω, X ω ^ 2 ∂μ
  have hm₂_int : Integrable (fun ω ↦ X ω ^ 2) μ := h4.integrable one_le_two
  have hm₄_int : Integrable (fun ω ↦ X ω ^ 4) μ := by
    have hsq := h4.integrable_sq
    refine hsq.congr (ae_of_all _ fun ω ↦ ?_)
    ring
  have hnonneg : 0 ≤ ∫ ω, (X ω ^ 2 - m₂) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ ω : Ω, (X ω ^ 2 - m₂) ^ 2 = X ω ^ 4 - 2 * m₂ * X ω ^ 2 + m₂ ^ 2 := fun ω ↦ by
    ring
  simp_rw [hexp] at hnonneg
  have h1 : Integrable (fun ω ↦ X ω ^ 4 - 2 * m₂ * X ω ^ 2) μ :=
    hm₄_int.sub (hm₂_int.const_mul (2 * m₂))
  rw [integral_add h1 (integrable_const _), integral_sub hm₄_int (hm₂_int.const_mul (2 * m₂)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnonneg
  dsimp only [m₂] at hnonneg ⊢
  linarith

/-- Lower bound $\gamma_4 \ge -2$ on excess kurtosis whenever $c_2 > 0$ and $m_4 \ge c_2^2$. -/
theorem excessKurtosis_ge_neg_two {c₂ m₄ : ℝ} (hc₂ : 0 < c₂) (hm₄ : c₂ ^ 2 ≤ m₄) :
    -2 ≤ excessKurtosis c₂ (m₄ - 3 * c₂ ^ 2) := by
  rw [excessKurtosis_def, le_div_iff₀ (sq_pos_of_pos hc₂)]
  linarith

/-- Range bounds $0 < \varkappa \le 1$ on contrexcess for every $\gamma_4 \ge -2$. -/
theorem contrexcess_pos_and_le_one {γ₄ : ℝ} (hγ : -2 ≤ γ₄) :
    0 < contrexcess γ₄ ∧ contrexcess γ₄ ≤ 1 := by
  have hpos : 0 < γ₄ + 3 := by linarith
  have hge1 : 1 ≤ Real.sqrt (γ₄ + 3) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [contrexcess_def]
  refine ⟨one_div_pos.mpr (Real.sqrt_pos.mpr hpos), ?_⟩
  rw [div_le_one (Real.sqrt_pos.mpr hpos)]
  exact hge1

/-- Boundary characterization $\varkappa = 1 \iff \gamma_4 = -2$ for $\gamma_4 \ge -2$. -/
theorem contrexcess_eq_one_iff {γ₄ : ℝ} (hγ : -2 ≤ γ₄) :
    contrexcess γ₄ = 1 ↔ γ₄ = -2 := by
  have hpos : 0 < γ₄ + 3 := by linarith
  rw [contrexcess_def, one_div, inv_eq_one]
  constructor
  · intro h
    have hsq : (Real.sqrt (γ₄ + 3)) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h
    rw [Real.sq_sqrt hpos.le, one_pow] at hsq
    linarith
  · rintro rfl
    norm_num

/-- Exact contrexcess values for the canonical Gaussian ($\gamma_4 = 0$), Laplace
($\gamma_4 = 3$), and Uniform ($\gamma_4 = -6/5$) distributions:
$\varkappa_{\mathrm{Gauss}} = 1/\sqrt{3}$, $\varkappa_{\mathrm{Lap}} = 1/\sqrt{6}$, and
$\varkappa_{\mathrm{Unif}} = \sqrt{5}/3$. -/
theorem contrexcess_canonical_values :
    contrexcess 0 = 1 / Real.sqrt 3 ∧
      contrexcess 3 = 1 / Real.sqrt 6 ∧
      contrexcess (-6 / 5) = Real.sqrt 5 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [contrexcess_def, zero_add]
  · rw [contrexcess_def]
    norm_num
  · rw [contrexcess_def]
    have hsum : (-6 / 5 + 3 : ℝ) = 3 ^ 2 / 5 := by norm_num
    rw [hsum, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num), one_div_div]

/-! ### Abstract Stein-identity optimality corollary -/

/-- Gaussian Stein-identity optimality: for any centered distribution satisfying the Gaussian
fractional integration-by-parts relation $\nu_{p+1} = p\,c_2\,\nu_{p-1}$ with
$\Delta_2(\alpha) > 0$, $g_2(\alpha) = 1$ identically (no variance reduction over OLS). -/
theorem g2ClosedForm_eq_one_of_stein {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω) (α : ℝ)
    (hΔ : 0 < patp2Body X μ α)
    (hstein : fracAbsMoment X (patpExponent 2 α + 1) μ =
      patpExponent 2 α * fracAbsMoment X 2 μ * fracAbsMoment X (patpExponent 2 α - 1) μ) :
    g2ClosedForm X μ α = 1 :=
  (g2ClosedForm_eq_one_iff X μ α hΔ).mpr hstein

/-! ### Concrete $\mathrm{Uniform}(-1, 1)$ probability space and $\alpha \to 1/2$ limit -/

/-- Integrability of $|x|^q$ against `TauCeti.Probability.uniformMeasure (-1) 1` for every
$q > -1$. -/
theorem uniformUnitMeasure_integrable_rpow_abs {q : ℝ} (hq : -1 < q) :
    Integrable (fun x : ℝ ↦ |x| ^ q) (TauCeti.Probability.uniformMeasure (-1) 1) := by
  have hpos_ii : IntervalIntegrable (fun x : ℝ ↦ x ^ q) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hq
  have hpos_int : IntegrableOn (fun x : ℝ ↦ x ^ q) (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hpos_ii
  have hIoc : IntegrableOn (fun x : ℝ ↦ |x| ^ q) (Ioc (-1 : ℝ) 1) volume := by
    have hneg_int : IntegrableOn (fun x : ℝ ↦ (-x) ^ q) (Ioc (-1 : ℝ) 0) volume := by
      have hcomp := hpos_int.comp_neg
      have hpre : (-Ioc (0 : ℝ) 1) = Ico (-1 : ℝ) 0 := by
        ext x; simp
      rw [hpre] at hcomp
      exact hcomp.congr_set_ae Ico_ae_eq_Ioc.symm
    have hunion : Ioc (-1 : ℝ) 1 = Ioc (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1 :=
      (Ioc_union_Ioc_eq_Ioc (by norm_num) zero_le_one).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · exact hneg_int.congr_fun (fun x hx ↦ by rw [abs_of_nonpos hx.2]) measurableSet_Ioc
    · exact hpos_int.congr_fun (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioc
  exact TauCeti.Probability.integrable_uniformMeasure hIoc

/-- Closed-form fractional absolute moments $\nu_q = \frac{1}{q + 1}$ ($q > -1$) for
`TauCeti.Probability.uniformMeasure (-1) 1`. -/
theorem uniformUnitMeasure_integral_rpow_abs {q : ℝ} (hq : -1 < q) :
    fracAbsMoment id q (TauCeti.Probability.uniformMeasure (-1) 1) = 1 / (q + 1) := by
  have hq1 : q + 1 ≠ 0 := by linarith
  have hpos_ii : IntervalIntegrable (fun x : ℝ ↦ x ^ q) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hq
  have hpos_int : IntegrableOn (fun x : ℝ ↦ x ^ q) (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hpos_ii
  have hIoc_int : IntegrableOn (fun x : ℝ ↦ |x| ^ q) (Ioc (-1 : ℝ) 1) volume := by
    have hneg_int : IntegrableOn (fun x : ℝ ↦ (-x) ^ q) (Ioc (-1 : ℝ) 0) volume := by
      have hcomp := hpos_int.comp_neg
      have hpre : (-Ioc (0 : ℝ) 1) = Ico (-1 : ℝ) 0 := by
        ext x; simp
      rw [hpre] at hcomp
      exact hcomp.congr_set_ae Ico_ae_eq_Ioc.symm
    have hunion : Ioc (-1 : ℝ) 1 = Ioc (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1 :=
      (Ioc_union_Ioc_eq_Ioc (by norm_num) zero_le_one).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · exact hneg_int.congr_fun (fun x hx ↦ by rw [abs_of_nonpos hx.2]) measurableSet_Ioc
    · exact hpos_int.congr_fun (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioc
  have hIoc_val : ∫ x in Ioc (-1 : ℝ) 1, |x| ^ q ∂volume = 2 / (q + 1) := by
    have hunion : Ioc (-1 : ℝ) 1 = Ioc (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1 :=
      (Ioc_union_Ioc_eq_Ioc (by norm_num) zero_le_one).symm
    have hdisj : Disjoint (Ioc (-1 : ℝ) 0) (Ioc (0 : ℝ) 1) :=
      Set.Ioc_disjoint_Ioc_of_le (le_refl (0 : ℝ))
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hIoc_int.mono_set (Ioc_subset_Ioc_right zero_le_one))
      (hIoc_int.mono_set (Ioc_subset_Ioc_left (by norm_num)))]
    have hright : ∫ x in Ioc (0 : ℝ) 1, |x| ^ q ∂volume = 1 / (q + 1) := by
      have hcongr : ∫ x in Ioc (0 : ℝ) 1, |x| ^ q ∂volume = ∫ x in Ioc (0 : ℝ) 1, x ^ q ∂volume :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [abs_of_pos hx.1]
      rw [hcongr, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl hq), Real.zero_rpow hq1, one_rpow, sub_zero]
    have hleft : ∫ x in Ioc (-1 : ℝ) 0, |x| ^ q ∂volume = 1 / (q + 1) := by
      have hcongr : ∫ x in Ioc (-1 : ℝ) 0, |x| ^ q ∂volume =
          ∫ x in Ioc (-1 : ℝ) 0, (-x) ^ q ∂volume :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [abs_of_nonpos hx.2]
      rw [hcongr, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
        intervalIntegral.integral_comp_neg (fun x : ℝ ↦ x ^ q), neg_zero, neg_neg,
        integral_rpow (Or.inl hq), Real.zero_rpow hq1, one_rpow, sub_zero]
    rw [hleft, hright]
    ring
  rw [fracAbsMoment_def,
    TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp only [id_eq, smul_eq_mul]
  rw [hIoc_val]
  field_simp [hq1]
  ring

/-- Symmetry of `TauCeti.Probability.uniformMeasure (-1) 1` under negation. -/
theorem uniformUnitMeasure_symm :
    IdentDistrib id (-id)
      (TauCeti.Probability.uniformMeasure (-1) 1)
      (TauCeti.Probability.uniformMeasure (-1) 1) := by
  refine ⟨aemeasurable_id, aemeasurable_id.neg, Measure.ext fun s hs ↦ ?_⟩
  have hneg_eq : (-id : ℝ → ℝ) = Neg.neg := rfl
  rw [Measure.map_id, hneg_eq, Measure.map_apply measurable_neg hs,
    TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
  congr 1
  have hneg_vol : volume.map (Neg.neg : ℝ → ℝ) = volume := Measure.map_neg_eq_self volume
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' (s ∩ Ioc (-1 : ℝ) 1) =
      (Neg.neg : ℝ → ℝ) ⁻¹' s ∩ Ico (-1 : ℝ) 1 := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_Ioc, mem_Ico]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have hae : ((Neg.neg : ℝ → ℝ) ⁻¹' s ∩ Ico (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume]
      ((Neg.neg : ℝ → ℝ) ⁻¹' s ∩ Ioc (-1 : ℝ) 1 : Set ℝ) :=
    Filter.EventuallyEqSet.rfl.inter Ico_ae_eq_Ioc
  calc
    volume (s ∩ Ioc (-1 : ℝ) 1)
        = (volume.map (Neg.neg : ℝ → ℝ)) (s ∩ Ioc (-1 : ℝ) 1) := by rw [hneg_vol]
    _ = volume ((Neg.neg : ℝ → ℝ) ⁻¹' (s ∩ Ioc (-1 : ℝ) 1)) :=
          Measure.map_apply measurable_neg (hs.inter measurableSet_Ioc)
    _ = volume ((Neg.neg : ℝ → ℝ) ⁻¹' s ∩ Ico (-1 : ℝ) 1) := by rw [hpre]
    _ = volume ((Neg.neg : ℝ → ℝ) ⁻¹' s ∩ Ioc (-1 : ℝ) 1) := measure_congr hae

/-- Centering $\mathbb{E}[\xi] = 0$ for `TauCeti.Probability.uniformMeasure (-1) 1`. -/
theorem uniformUnitMeasure_centered :
    ∫ x, x ∂TauCeti.Probability.uniformMeasure (-1) 1 = 0 := by
  rw [TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (-1 : ℝ) < 1)]
  norm_num

/-- Positive definiteness of $\mathbf{F}_S(\alpha)$ on
`TauCeti.Probability.uniformMeasure (-1) 1` for any $(S, \alpha)$ with $\alpha \ge 0$,
$\alpha \neq 1/2$, and $p_i(\alpha) > -1/2$ for all $1 \le i \le S$ (the exact
$L_2(\mathrm{Uniform}(-1, 1))$ threshold, including zero and negative exponents in $(-1/2, 0]$). -/
theorem uniformUnitMeasure_patpCorrelantMatrix_posDef_of_gt_neg_half {S : ℕ}
    {α : ℝ} (hα0 : 0 ≤ α) (hαhalf : α ≠ 1 / 2)
    (hp : ∀ i : Fin S, -1 / 2 < patpExponent (i.1 + 1) α) :
    (correlantMatrix (fun i : Fin S ↦ patpBasis (i.1 + 1) α) id
      (TauCeti.Probability.uniformMeasure (-1) 1)).PosDef := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have hmom : ∀ i j : Fin S,
      Integrable (fun x : ℝ ↦
        |x| ^ (patpExponent (i.1 + 1) α + patpExponent (j.1 + 1) α))
        (TauCeti.Probability.uniformMeasure (-1) 1) := by
    intro i j
    exact uniformUnitMeasure_integrable_rpow_abs (by linarith [hp i, hp j])
  refine patpCorrelantMatrix_posDef aemeasurable_id uniformUnitMeasure_centered
    (by norm_num : (-1 : ℝ) < 1) ?_ hα0 hαhalf
    (memLp_patpBasis_of_integrable_rpow_add aemeasurable_id hmom)
  intro x hx
  rw [Measure.map_id, Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
  have hopen : IsOpen (V ∩ Ioo (-1 : ℝ) 1) := hV_open.inter isOpen_Ioo
  have hvol : 0 < volume (V ∩ Ioo (-1 : ℝ) 1) := hopen.measure_pos volume ⟨x, hxV, hx⟩
  have hsub_ioc : V ∩ Ioo (-1 : ℝ) 1 ⊆ U ∩ Ioc (-1 : ℝ) 1 :=
    fun y hy ↦ ⟨hVU hy.1, Ioo_subset_Ioc_self hy.2⟩
  have hmeas_pos : 0 < volume (U ∩ Ioc (-1 : ℝ) 1) := lt_of_lt_of_le hvol (measure_mono hsub_ioc)
  rw [TauCeti.Probability.uniformMeasure_apply]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by simp)) hmeas_pos.ne'

/-- Joint satisfiability of positive definiteness of the PATP centered correlant matrix
$\mathbf{F}_S(\alpha)$ for every degree $S \le 9$ and every non-degenerate
$\alpha \ge 0$ with $\alpha \neq 1/2$ on `TauCeti.Probability.uniformMeasure (-1) 1` (covering
$S = 6, 7, 8, 9$ where $p_i(\alpha) \le 0$ occurs). -/
theorem uniformUnitMeasure_patpCorrelantMatrix_posDef {S : ℕ} (hS : S ≤ 9)
    {α : ℝ} (hα0 : 0 ≤ α) (hαhalf : α ≠ 1 / 2) :
    (correlantMatrix (fun i : Fin S ↦ patpBasis (i.1 + 1) α) id
      (TauCeti.Probability.uniformMeasure (-1) 1)).PosDef :=
  uniformUnitMeasure_patpCorrelantMatrix_posDef_of_gt_neg_half hα0 hαhalf fun i ↦
    patpExponent_gt_neg_half_of_le_nine (by omega) (by omega) α

/-- Concrete $S = 6$ non-positive-exponent witnesses on centered
`TauCeti.Probability.uniformMeasure (-1) 1`: both at $\alpha = 1/5$ ($p_6(1/5) = 0$) and at
$\alpha = 3/20$ ($p_6(3/20) = -1/48 < 0$), $\mathbf{F}_6(\alpha)$ is positive definite (contrasting
with the uncentered $\mathrm{Uniform}(1, 2)$ degeneracy at $\alpha = 1/5$). -/
theorem uniformUnitMeasure_patp6_posDef_at_nonpos_exponents :
    (correlantMatrix (fun i : Fin 6 ↦ patpBasis (i.1 + 1) (1 / 5))
        id (TauCeti.Probability.uniformMeasure (-1) 1)).PosDef ∧
      (correlantMatrix (fun i : Fin 6 ↦ patpBasis (i.1 + 1) (3 / 20))
        id (TauCeti.Probability.uniformMeasure (-1) 1)).PosDef :=
  ⟨uniformUnitMeasure_patpCorrelantMatrix_posDef (by omega) (by norm_num) (by norm_num),
    uniformUnitMeasure_patpCorrelantMatrix_posDef (by omega) (by norm_num) (by norm_num)⟩

/-- Exact evaluation at $\alpha = 1$ on `TauCeti.Probability.uniformMeasure (-1) 1`:
$\Delta_2(1) = 1/240 > 0$ and $g_2(1) = 3/8 < 1$, confirming joint satisfiability of the
closed-form efficiency theorem. -/
theorem uniformUnitMeasure_g2ClosedForm_one :
    patp2Body id (TauCeti.Probability.uniformMeasure (-1) 1) 1 = 1 / 240 ∧
      g2ClosedForm id (TauCeti.Probability.uniformMeasure (-1) 1) 1 = 3 / 8 := by
  have hp1 : patpExponent 2 1 = 2 := patpExponent_one (by norm_num)
  have hc₂ : fracAbsMoment id 2 (TauCeti.Probability.uniformMeasure (-1) 1) = 1 / 3 := by
    rw [uniformUnitMeasure_integral_rpow_abs (q := 2) (by norm_num)]; norm_num
  have hν₁ : fracAbsMoment id 1 (TauCeti.Probability.uniformMeasure (-1) 1) = 1 / 2 := by
    rw [uniformUnitMeasure_integral_rpow_abs (q := 1) (by norm_num)]; norm_num
  have hν₃ : fracAbsMoment id 3 (TauCeti.Probability.uniformMeasure (-1) 1) = 1 / 4 := by
    rw [uniformUnitMeasure_integral_rpow_abs (q := 3) (by norm_num)]; norm_num
  have hν₄ : fracAbsMoment id 4 (TauCeti.Probability.uniformMeasure (-1) 1) = 1 / 5 := by
    rw [uniformUnitMeasure_integral_rpow_abs (q := 4) (by norm_num)]; norm_num
  have hσ₂ : fracSignedMoment id 2 (TauCeti.Probability.uniformMeasure (-1) 1) = 0 :=
    fracSignedMoment_eq_zero_of_symm uniformUnitMeasure_symm 2
  refine ⟨?_, ?_⟩
  · rw [patp2Body_def]
    dsimp only
    rw [hp1]
    norm_num [hc₂, hν₃, hν₄, hσ₂]
  · rw [g2ClosedForm_one_symm id (TauCeti.Probability.uniformMeasure (-1) 1) hσ₂,
      hc₂, hν₁, hν₃, hν₄]
    norm_num

/-- Joint non-vacuity witness for differentiation under the expectation
(`hasDerivAt_expectation_patpBasisTwo_of_one_lt`) on `TauCeti.Probability.uniformMeasure (-1) 1`
at $\alpha = 1$ ($p_2(1) = 2 > 1$) and $\theta_0 = 0$, giving
$\partial_\theta \mathbb{E}[\varphi_2(X - \theta; 1)]\big|_{\theta=0} = -2\nu_1 = -1$. -/
theorem uniformUnitMeasure_hasDerivAt_expectation_one :
    HasDerivAt
      (fun θ ↦ ∫ x, patpBasis 2 1 (x - θ) ∂TauCeti.Probability.uniformMeasure (-1) 1)
      (-1) 0 := by
  let μ := TauCeti.Probability.uniformMeasure (-1) 1
  have hp1 : patpExponent 2 1 = 2 := patpExponent_one (by norm_num)
  have hgt : 1 < patpExponent 2 1 := by linarith
  have hs : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds (by norm_num)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have hbound_int : Integrable (fun _ : ℝ ↦ (4 : ℝ)) μ := integrable_const 4
  have hae_mem : ∀ᵐ x ∂μ, x ∈ Ioc (-1 : ℝ) 1 := by
    rw [ae_iff]
    change μ (Ioc (-1 : ℝ) 1)ᶜ = 0
    rw [TauCeti.Probability.uniformMeasure_apply, compl_inter_self, measure_empty, mul_zero]
  have hdom : ∀ᵐ x ∂μ, ∀ θ ∈ Ioo (-1 : ℝ) 1,
      patpExponent 2 1 * |x - θ| ^ (patpExponent 2 1 - 1) ≤ (4 : ℝ) := by
    filter_upwards [hae_mem] with x hx θ hθ
    have hxt : |x - θ| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hθ.2], by linarith [hx.2, hθ.1]⟩
    rw [hp1, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    linarith
  have hint₀ : Integrable (fun x ↦ patpBasis 2 1 (x - 0)) μ := by
    refine (uniformUnitMeasure_integrable_rpow_abs (q := 2) (by norm_num)).mono'
      ((measurable_patpBasis 2 1).comp (measurable_id.sub_const 0)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [sub_zero, patpBasis_one (by norm_num), fracPowerOdd_def, Nat.cast_ofNat,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    refine mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx, abs_neg, abs_one]
    · simp
    · rw [Real.sign_of_pos hx, abs_one]
  have hderiv := hasDerivAt_expectation_patpBasisTwo_of_one_lt
    id μ aemeasurable_id hgt 0 hs hbound_int hdom hint₀
  refine hderiv.congr_deriv ?_
  have hsub0 : (fun ω : ℝ ↦ id ω - 0) = id := by ext x; simp
  rw [hp1, hsub0, show (2 : ℝ) - 1 = 1 by norm_num,
    uniformUnitMeasure_integral_rpow_abs (q := 1) (by norm_num)]
  norm_num

/-- Joint non-vacuity witness for fractal-regime differentiation under the expectation
(`hasDerivAt_expectation_patpBasisTwo`) on `TauCeti.Probability.uniformMeasure (-1) 1`
at $\alpha = 0$ ($p_2(0) = 1/2 < 1$) and $\theta_0 = 0$, giving
$\partial_\theta \mathbb{E}[\varphi_2(X - \theta; 0)]\big|_{\theta=0}
  = -\frac{1}{2}\nu_{-1/2} = -1$. -/
theorem uniformUnitMeasure_hasDerivAt_expectation_zero :
    HasDerivAt
      (fun θ ↦ ∫ x, patpBasis 2 0 (x - θ) ∂TauCeti.Probability.uniformMeasure (-1) 1)
      (-1) 0 := by
  let μ := TauCeti.Probability.uniformMeasure (-1) 1
  have hp0 : patpExponent 2 0 = 1 / 2 := by
    rw [patpExponent_zero (by omega)]
    norm_num
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have hdom :
      (Measure.map id μ).restrict (Icc ((0 : ℝ) - 1) (0 + 1)) ≤
        ENNReal.ofReal (1 / 2) • volume.restrict (Icc ((0 : ℝ) - 1) (0 + 1)) := by
    rw [Measure.map_id, Measure.le_iff']
    intro s
    dsimp only [μ]
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc,
      TauCeti.Probability.uniformMeasure_apply]
    have htwo : ENNReal.ofReal ((1 : ℝ) - -1) = ENNReal.ofReal 2 := by norm_num
    have hinv : (ENNReal.ofReal ((1 : ℝ) - -1))⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [htwo, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [hinv]
    exact mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) (by positivity)
  have hint₀ : Integrable (fun x ↦ patpBasis 2 0 (x - 0)) μ := by
    refine (uniformUnitMeasure_integrable_rpow_abs (q := 1 / 2) (by norm_num)).mono'
      ((measurable_patpBasis 2 0).comp (measurable_id.sub_const 0)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [sub_zero, patpBasis_def]
    split_ifs with h
    · omega
    rw [hp0, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    refine mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx, abs_neg, abs_one]
    · simp
    · rw [Real.sign_of_pos hx, abs_one]
  have hνm : Integrable (fun x ↦ |x - 0| ^ (patpExponent 2 0 - 1)) μ := by
    have hsub : (fun x : ℝ ↦ |x - 0| ^ (patpExponent 2 0 - 1)) =
        fun x ↦ |x| ^ (-1 / 2 : ℝ) := by
      ext x
      rw [sub_zero, hp0]
      norm_num
    rw [hsub]
    exact uniformUnitMeasure_integrable_rpow_abs (q := -1 / 2) (by norm_num)
  have hderiv := hasDerivAt_expectation_patpBasisTwo
    id μ aemeasurable_id 0 0 (ε := 1) (M := 1 / 2)
    (by norm_num) (by norm_num) hdom hint₀ hνm
  refine hderiv.congr_deriv ?_
  have hsub0 : (fun ω : ℝ ↦ id ω - 0) = id := by ext x; simp
  rw [hp0, hsub0, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
    uniformUnitMeasure_integral_rpow_abs (q := -1 / 2) (by norm_num)]
  norm_num

private lemma hasDerivAt_inv_affine {c d t : ℝ} (hden : c * t + d ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ 1 / (c * s + d)) (-c / (c * t + d) ^ 2) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s + d) c t := by
    simpa using ((hasDerivAt_id' t).const_mul c).add_const d
  have hinv := hlin.inv hden
  simp only [one_div]
  refine hinv.congr_deriv ?_
  ring

private lemma hasDerivAt_neg_c_div_affine_sq {c d t : ℝ} (hden : c * t + d ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ -c / (c * s + d) ^ 2) (2 * c ^ 2 / (c * t + d) ^ 3) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s + d) c t := by
    simpa using ((hasDerivAt_id' t).const_mul c).add_const d
  have hsq : HasDerivAt (fun s : ℝ ↦ (c * s + d) ^ 2) (2 * (c * t + d) * c) t := by
    have h := (hasDerivAt_pow 2 (c * t + d)).comp t hlin
    refine h.congr_deriv ?_
    ring
  have hsq_ne : (c * t + d) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have hinv := (hsq.inv hsq_ne).const_mul (-c)
  have heq : (fun s : ℝ ↦ -c / (c * s + d) ^ 2) = fun s ↦ -c * ((c * s + d) ^ 2)⁻¹ := by
    ext s; rw [div_eq_mul_inv]
  rw [heq]
  refine hinv.congr_deriv ?_
  field_simp [hden]

/-- Exact second-order limit on `TauCeti.Probability.uniformMeasure (-1) 1`:
$\lim_{\alpha \to 1/2,\, \alpha \ne 1/2} g_2(\alpha) = 1/2 \neq 1$, demonstrating that the
second-order L'Hôpital limit need not equal $1$ when $R_1 \neq 0$. -/
theorem uniformUnitMeasure_tendsto_g2ClosedForm_half :
    Tendsto (g2ClosedForm id (TauCeti.Probability.uniformMeasure (-1) 1))
      (𝓝[≠] (1 / 2)) (𝓝 (1 / 2)) := by
  have hc₂ : fracAbsMoment id 2 (TauCeti.Probability.uniformMeasure (-1) 1) = 1 / 3 := by
    rw [uniformUnitMeasure_integral_rpow_abs (q := 2) (by norm_num)]; norm_num
  have hνm1 : fracAbsMoment id (1 - 1) (TauCeti.Probability.uniformMeasure (-1) 1) = 1 := by
    rw [uniformUnitMeasure_integral_rpow_abs (q := 1 - 1) (by norm_num)]; norm_num
  have hνp1 :
      fracAbsMoment id (1 + 1) (TauCeti.Probability.uniformMeasure (-1) 1) =
        fracAbsMoment id 2 (TauCeti.Probability.uniformMeasure (-1) 1) := by
    norm_num
  have hν2p1 :
      fracAbsMoment id (2 * 1) (TauCeti.Probability.uniformMeasure (-1) 1) =
        fracAbsMoment id 2 (TauCeti.Probability.uniformMeasure (-1) 1) := by
    norm_num
  have hσp1 : fracSignedMoment id 1 (TauCeti.Probability.uniformMeasure (-1) 1) = 0 :=
    fracSignedMoment_eq_zero_of_symm uniformUnitMeasure_symm 1
  have hνm : ∀ᶠ t in 𝓝 (1 : ℝ),
      HasDerivAt (fun q ↦ fracAbsMoment id (q - 1) (TauCeti.Probability.uniformMeasure (-1) 1))
        (-1 / (1 * t + 0) ^ 2) t := by
    filter_upwards [eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    have hev : (fun q ↦ fracAbsMoment id (q -
      1) (TauCeti.Probability.uniformMeasure (-1) 1)) =ᶠ[𝓝 t]
        fun q ↦ 1 / (1 * q + 0) := by
      filter_upwards [eventually_gt_nhds (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) ht)] with q hq
      rw [uniformUnitMeasure_integral_rpow_abs (by linarith)]
      ring
    exact (hasDerivAt_inv_affine (c := 1) (d := 0) (by linarith)).congr_of_eventuallyEq hev
  have hνp : ∀ᶠ t in 𝓝 (1 : ℝ),
      HasDerivAt (fun q ↦ fracAbsMoment id (q + 1) (TauCeti.Probability.uniformMeasure (-1) 1))
        (-1 / (1 * t + 2) ^ 2) t := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    have hev : (fun q ↦ fracAbsMoment id (q +
      1) (TauCeti.Probability.uniformMeasure (-1) 1)) =ᶠ[𝓝 t]
        fun q ↦ 1 / (1 * q + 2) := by
      filter_upwards [eventually_gt_nhds (by linarith : (-1 : ℝ) < t)] with q hq
      rw [uniformUnitMeasure_integral_rpow_abs (by linarith)]
      ring
    exact (hasDerivAt_inv_affine (c := 1) (d := 2) (by linarith)).congr_of_eventuallyEq hev
  have hν2p : ∀ᶠ t in 𝓝 (1 : ℝ),
      HasDerivAt (fun q ↦ fracAbsMoment id (2 * q) (TauCeti.Probability.uniformMeasure (-1) 1))
        (-2 / (2 * t + 1) ^ 2) t := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    have hev : (fun q ↦ fracAbsMoment id (2 * q)
      (TauCeti.Probability.uniformMeasure (-1) 1)) =ᶠ[𝓝 t]
        fun q ↦ 1 / (2 * q + 1) := by
      filter_upwards [eventually_gt_nhds (by linarith : (-1 / 2 : ℝ) < t)] with q hq
      rw [uniformUnitMeasure_integral_rpow_abs (by linarith)]
    exact (hasDerivAt_inv_affine (c := 2) (d := 1) (by linarith)).congr_of_eventuallyEq hev
  have hσp : ∀ᶠ t in 𝓝 (1 : ℝ),
      HasDerivAt (fun q ↦ fracSignedMoment id q (TauCeti.Probability.uniformMeasure (-1) 1))
        0 t := by
    filter_upwards with t
    have heq : (fun q ↦ fracSignedMoment id q (TauCeti.Probability.uniformMeasure (-1) 1)) =
        fun _ ↦ (0 : ℝ) :=
      funext fun q ↦ fracSignedMoment_eq_zero_of_symm uniformUnitMeasure_symm q
    rw [heq]
    exact hasDerivAt_const t 0
  have hlim := tendsto_g2ClosedForm_nhdsWithin_half id (TauCeti.Probability.uniformMeasure (-1) 1)
    (νm' := fun t ↦ -1 / (1 * t + 0) ^ 2)
    (νp' := fun t ↦ -1 / (1 * t + 2) ^ 2)
    (ν2p' := fun t ↦ -2 / (2 * t + 1) ^ 2)
    (σp' := fun _ ↦ 0)
    (νm'' := 2 * 1 ^ 2 / (1 * 1 + 0) ^ 3)
    (νp'' := 2 * 1 ^ 2 / (1 * 1 + 2) ^ 3)
    (ν2p'' := 2 * 2 ^ 2 / (2 * 1 + 1) ^ 3)
    (σp'' := 0)
    hνm1 hνp1 hν2p1 hσp1
    (by norm_num)
    hνm (hasDerivAt_neg_c_div_affine_sq (c := 1) (d := 0) (by norm_num))
    hνp (hasDerivAt_neg_c_div_affine_sq (c := 1) (d := 2) (by norm_num))
    hν2p (hasDerivAt_neg_c_div_affine_sq (c := 2) (d := 1) (by norm_num))
    hσp (hasDerivAt_const 1 0)
    (by norm_num [hc₂])
  dsimp only at hlim
  rw [hc₂] at hlim
  norm_num at hlim
  exact hlim

end Papers.arxiv_2605_14610
