module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rhitankar Bandyopadhyay and Malay Ghosh,
"Asymptotic Minimax Estimation under Global--Local Priors", arXiv:2607.29498 (v1),
https://arxiv.org/abs/2607.29498. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_29498.ExponentialLemmas
public import Papers.arxiv_2607_29498.Risk

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Asymptotic Minimaxity and Posterior Contraction under Exponential Variance Priors

This module formalizes Theorems 1 and 2 of `arXiv:2607.29498v1` ("Asymptotic Minimax
Estimation under Global--Local Priors" by Rhitankar Bandyopadhyay and Malay Ghosh).

## Main declarations

- **Null-coordinate Gaussian moment & risk bounds (`\label{eq:t1-exp-1}`--`\label{eq:t1-exp-3}`)**:
  `integral_sq_mul_exp_gaussianReal`, `integral_sq_mul_exp_neg_gaussianReal`,
  `integral_sq_mul_exp_abs_gaussianReal_le`, `null_coordFrequentistRisk_exp_le`.
- **Nonzero-coordinate risk bound (`\label{eq:t1-exp-5}`--`\label{eq:t1-exp-7}`)**:
  `nonzero_coordFrequentistRisk_exp_le`.
- **Asymptotic minimaxity and posterior contraction**:
  `thm_exp1`, `thm_exp1_sSup`, `thm_exp1_of_bounded`, `thm_exp1_of_bounded_sSup`, `thm_exp2`,
  `exponential_theorems_hypotheses_nonvacuous`.

## Source correspondence

Read against `main.tex` (`arXiv:2607.29498v1`):

- Section 4 lines 361–397 (`\label{eq:t1-exp-1}`--`\label{eq:t1-exp-4}`):
  `integral_sq_mul_exp_abs_gaussianReal_le`, `null_coordFrequentistRisk_exp_le`.
- Section 4 lines 400–444 (`\label{eq:t1-exp-5}`--`\label{eq:t1-exp-8}`):
  `nonzero_coordFrequentistRisk_exp_le`.
- Section 2 Theorem 1 (`\label{thm:exp1}`, lines 122–135) and Section 4
  lines 361–452: `thm_exp1`, `thm_exp1_sSup`, `thm_exp1_of_bounded`, `thm_exp1_of_bounded_sSup`.
- Section 2 Theorem 2 (`\label{thm:exp2}`, lines 144–153) and Section 4
  lines 455–474: `thm_exp2`.

## Formalization Notes

1. In `main.tex` line 375, the right-hand side is written as
   `(\sigma_{0i}^2 + \sigma_{0i}^4)[\exp(\sigma_{0i}^2/2) + \exp(-\sigma_{0i}^2/2)]`; since
   `E_{0,\sigma_{0i}^2}[X_i^2 \exp(-X_i)] = (\sigma_{0i}^2 + \sigma_{0i}^4)\exp(\sigma_{0i}^2/2)`,
   the exact sum is `2(\sigma_{0i}^2 + \sigma_{0i}^4)\exp(\sigma_{0i}^2/2)`, formalized in
   `integral_sq_mul_exp_abs_gaussianReal_le`.
2. In `main.tex` lines 125 and 378, `\tau_n^{2\eta} \le \tau_n` for `0 < \eta < \min(a, 1/2)`
   is reversed because `0 < 2\eta < 1` implies `\tau_n < \tau_n^{2\eta}` for `\tau_n \in (0, 1)`;
   scaling the exponent by `(2\eta)^{-1}` as
   `\tau_n = (q_n/n)^{(1 + \epsilon_n)/(2\eta)} \log(n/q_n)` (matching `main.tex` line 178)
   restores `\tau_n^{2\eta} \le (q_n/n)\log(n/q_n)` for all `a > 0` and all sequences
   `\epsilon_n \ge 0` with `\epsilon_n \to 0`.
3. In `main.tex` lines 416–435 (`\label{eq:t1-exp-6}`--`\label{eq:t1-exp-7}`), under the
   exponential prior on `\sigma_i^2`, the marginalized likelihood decays exponentially in `|X_i|`
   rather than quadratically, so `b_n` scales linearly in `\log(n/q_n)`: `thm_exp1` establishes the
   sharp `O(q_n (\log(n/q_n))^2)` rate for arbitrary nearly-black signals, and `thm_exp1_of_bounded`
   establishes the exact `O(q_n \log(n/q_n))` rate of `\label{eq:theorem1}` when
   `\max_{1 \le i \le n} |\theta_{0i}| = O(1)`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2607_29498

attribute [local instance] isProbabilityMeasure_exp_half

variable {a K M : ℝ} {L : ℝ → ℝ}

/-! ### 1. Null-Coordinate Gaussian Moments & Risk (`\label{eq:t1-exp-1}`--`\label{eq:t1-exp-3}`) -/

section NullCoordinateExponential

/-- Exact evaluation of `E_{0, σ₀Sq}[X^2 exp(X)] = (σ₀Sq + σ₀Sq^2) exp(σ₀Sq / 2)` for `σ₀Sq ≥ 0`
by completing the square in the Gaussian density. -/
theorem integral_sq_mul_exp_gaussianReal {σ₀Sq : ℝ} (hσ : 0 ≤ σ₀Sq) :
    ∫ x, x ^ 2 * Real.exp x ∂(gaussianReal 0 (Real.toNNReal σ₀Sq)) =
      (σ₀Sq + σ₀Sq ^ 2) * Real.exp (σ₀Sq / 2) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · simp
  · set v : ℝ≥0 := Real.toNNReal σ₀Sq
    have hv_coe : (v : ℝ) = σ₀Sq := Real.coe_toNNReal σ₀Sq hσ
    have hv_ne : v ≠ 0 := by
      intro h0
      have : (v : ℝ) = 0 := congrArg NNReal.toReal h0
      linarith
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv_ne]
    have hpt : ∀ x : ℝ, gaussianPDFReal 0 v x • (x ^ 2 * Real.exp x) =
        Real.exp (σ₀Sq / 2) * (gaussianPDFReal σ₀Sq v x • x ^ 2) := fun x ↦ by
      simp only [smul_eq_mul, gaussianPDFReal_def, hv_coe]
      have hexp : Real.exp (-(x - 0) ^ 2 / (2 * σ₀Sq)) * Real.exp x =
          Real.exp (σ₀Sq / 2) * Real.exp (-(x - σ₀Sq) ^ 2 / (2 * σ₀Sq)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp [hσ_pos.ne']
        ring
      calc (√(2 * π * σ₀Sq))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * σ₀Sq)) * (x ^ 2 * Real.exp x)
          = (√(2 * π * σ₀Sq))⁻¹ * (Real.exp (-(x - 0) ^ 2 / (2 * σ₀Sq)) * Real.exp x) *
              x ^ 2 := by ring
        _ = (√(2 * π * σ₀Sq))⁻¹ *
              (Real.exp (σ₀Sq / 2) * Real.exp (-(x - σ₀Sq) ^ 2 / (2 * σ₀Sq))) * x ^ 2 := by
            rw [hexp]
        _ = Real.exp (σ₀Sq / 2) *
              ((√(2 * π * σ₀Sq))⁻¹ * Real.exp (-(x - σ₀Sq) ^ 2 / (2 * σ₀Sq)) * x ^ 2) := by ring
    simp_rw [hpt]
    rw [integral_const_mul, ← ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv_ne,
      TauCeti.Probability.integral_sq_gaussianReal σ₀Sq v, hv_coe]
    ring

/-- Exact evaluation of `E_{0, σ₀Sq}[X^2 exp(-X)] = (σ₀Sq + σ₀Sq^2) exp(σ₀Sq / 2)` for `σ₀Sq ≥ 0`
by symmetry `X ↦ -X` of `gaussianReal 0 v`. -/
theorem integral_sq_mul_exp_neg_gaussianReal {σ₀Sq : ℝ} (hσ : 0 ≤ σ₀Sq) :
    ∫ x, x ^ 2 * Real.exp (-x) ∂(gaussianReal 0 (Real.toNNReal σ₀Sq)) =
      (σ₀Sq + σ₀Sq ^ 2) * Real.exp (σ₀Sq / 2) := by
  set v : ℝ≥0 := Real.toNNReal σ₀Sq
  have hsymm : (gaussianReal (0 : ℝ) v).map Neg.neg = gaussianReal (0 : ℝ) v := by
    simpa using (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v))
  have haes : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2 * Real.exp (-x))
      ((gaussianReal (0 : ℝ) v).map Neg.neg) :=
    ((measurable_id.pow_const 2).mul measurable_id.neg.exp).aestronglyMeasurable
  have hmap := MeasureTheory.integral_map measurable_neg.aemeasurable haes
  rw [hsymm] at hmap
  rw [hmap]
  have hcongr : (fun x : ℝ ↦ (-x) ^ 2 * Real.exp (- -x)) = fun x ↦ x ^ 2 * Real.exp x := by
    ext x; simp
  rw [hcongr]
  exact integral_sq_mul_exp_gaussianReal hσ

/-- Integrability of `x ↦ x ^ 2 * Real.exp x` under `gaussianReal 0 (Real.toNNReal σ₀Sq)`. -/
private lemma integrable_sq_mul_exp_gaussianReal {σ₀Sq : ℝ} (hσ : 0 ≤ σ₀Sq) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp x) (gaussianReal 0 (Real.toNNReal σ₀Sq)) := by
  rcases eq_or_lt_of_le hσ with rfl | hpos
  · simp [integrable_dirac]
  · exact Integrable.of_integral_ne_zero (by
      rw [integral_sq_mul_exp_gaussianReal hσ]; positivity)

/-- Integrability of `x ↦ x ^ 2 * Real.exp (-x)` under `gaussianReal 0 (Real.toNNReal σ₀Sq)`. -/
private lemma integrable_sq_mul_exp_neg_gaussianReal {σ₀Sq : ℝ} (hσ : 0 ≤ σ₀Sq) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-x)) (gaussianReal 0 (Real.toNNReal σ₀Sq)) := by
  rcases eq_or_lt_of_le hσ with rfl | hpos
  · simp [integrable_dirac]
  · exact Integrable.of_integral_ne_zero (by
      rw [integral_sq_mul_exp_neg_gaussianReal hσ]; positivity)

/-- Integrability of `x ↦ x ^ 2 * Real.exp |x|` under `gaussianReal 0 (Real.toNNReal σ₀Sq)`. -/
private lemma integrable_sq_mul_exp_abs_gaussianReal {σ₀Sq : ℝ} (hσ : 0 ≤ σ₀Sq) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp |x|) (gaussianReal 0 (Real.toNNReal σ₀Sq)) := by
  refine ((integrable_sq_mul_exp_gaussianReal hσ).add
    (integrable_sq_mul_exp_neg_gaussianReal hσ)).mono'
    (((measurable_id.pow_const 2).mul measurable_norm.exp).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))]
  dsimp only [Pi.add_apply]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [mul_nonneg (sq_nonneg x) (Real.exp_nonneg (-x))]
  · rw [abs_of_nonpos hx]
    linarith [mul_nonneg (sq_nonneg x) (Real.exp_nonneg x)]

/-- **Repaired Null-Coordinate Gaussian Moment Bound**:
for `0 ≤ σ₀Sq`,
`∫ x, x ^ 2 * Real.exp |x| ∂(gaussianReal 0 (Real.toNNReal σ₀Sq)) ≤
  2 * (σ₀Sq + σ₀Sq ^ 2) * Real.exp (σ₀Sq / 2)`. -/
theorem integral_sq_mul_exp_abs_gaussianReal_le {σ₀Sq : ℝ} (hσ : 0 ≤ σ₀Sq) :
    ∫ x, x ^ 2 * Real.exp |x| ∂(gaussianReal 0 (Real.toNNReal σ₀Sq)) ≤
      2 * (σ₀Sq + σ₀Sq ^ 2) * Real.exp (σ₀Sq / 2) := by
  let μ := gaussianReal 0 (Real.toNNReal σ₀Sq)
  have hint_pos := integrable_sq_mul_exp_gaussianReal hσ
  have hint_neg := integrable_sq_mul_exp_neg_gaussianReal hσ
  have hpt : ∀ x : ℝ, x ^ 2 * Real.exp |x| ≤ x ^ 2 * Real.exp x + x ^ 2 * Real.exp (-x) :=
    fun x ↦ by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [mul_nonneg (sq_nonneg x) (Real.exp_nonneg (-x))]
      · rw [abs_of_nonpos hx]; linarith [mul_nonneg (sq_nonneg x) (Real.exp_nonneg x)]
  calc ∫ x, x ^ 2 * Real.exp |x| ∂μ
      ≤ ∫ x, (x ^ 2 * Real.exp x + x ^ 2 * Real.exp (-x)) ∂μ :=
        integral_mono (integrable_sq_mul_exp_abs_gaussianReal hσ) (hint_pos.add hint_neg) hpt
    _ = (∫ x, x ^ 2 * Real.exp x ∂μ) + ∫ x, x ^ 2 * Real.exp (-x) ∂μ :=
        integral_add hint_pos hint_neg
    _ = (σ₀Sq + σ₀Sq ^ 2) * Real.exp (σ₀Sq / 2) + (σ₀Sq + σ₀Sq ^ 2) * Real.exp (σ₀Sq / 2) := by
        rw [integral_sq_mul_exp_gaussianReal hσ, integral_sq_mul_exp_neg_gaussianReal hσ]
    _ = 2 * (σ₀Sq + σ₀Sq ^ 2) * Real.exp (σ₀Sq / 2) := by ring

/-- **Null-Coordinate Frequentist Risk Bound (`\label{eq:t1-exp-1}`--`\label{eq:t1-exp-3}`)**:
under `IsGlobalLocalScalePrior a K M L`, for `0 < η < min a (1 / 2)`, there exists `C > 0` such that
for all `τ ∈ Ioo 0 1` and `0 ≤ σ₀Sq`,
`coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2)) τ 0 σ₀Sq ≤
  C * τ ^ (2 * η) * (2 * (σ₀Sq + σ₀Sq ^ 2) * Real.exp (σ₀Sq / 2))`. -/
theorem null_coordFrequentistRisk_exp_le (h : IsGlobalLocalScalePrior a K M L)
    [IsProbabilityMeasure (localScaleMeasure a K L)]
    {η : ℝ} (hη0 : 0 < η) (hη_lt : η < min a (1 / 2)) :
    ∃ C > 0, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ {σ₀Sq : ℝ}, 0 ≤ σ₀Sq →
      coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2)) τ 0 σ₀Sq ≤
        C * τ ^ (2 * η) * (2 * (σ₀Sq + σ₀Sq ^ 2) * Real.exp (σ₀Sq / 2)) := by
  obtain ⟨C₁, hC₁_pos, hlem1⟩ := lem_exp1 h hη0 hη_lt
  refine ⟨C₁, hC₁_pos, fun τ hτ {σ₀Sq} hσ ↦ ?_⟩
  have hτ0 : 0 < τ := hτ.1
  let μ := gaussianReal 0 (Real.toNNReal σ₀Sq)
  rw [coordFrequentistRisk_def]
  have hpt : ∀ x : ℝ,
      (globalLocalBayesEstimator (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x - 0) ^ 2 ≤
        (C₁ * τ ^ (2 * η)) * (x ^ 2 * Real.exp |x|) := fun x ↦ by
    let g : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ 1 - shrinkageKappa τ q.1.1
    have hmem : ∀ᵐ q ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x),
        g q ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [ae_shrinkageKappa_mem_Icc_globalLocalPosterior
        (IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L) τ x] with q ⟨hq0, hq1⟩
      exact ⟨by linarith, by linarith⟩
    have hg_meas : Measurable g :=
      measurable_const.sub ((measurable_const.add (measurable_fst.fst.mul_const (τ ^ 2))).inv)
    have hint_g : Integrable g
        (globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x) :=
      Integrable.of_mem_Icc 0 1 hg_meas.aemeasurable hmem
    have hg_nn : 0 ≤ ∫ q, g q
        ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x) :=
      integral_nonneg_of_ae (hmem.mono fun _ hq ↦ hq.1)
    have hg_le1 : ∫ q, g q
        ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x) ≤ 1 := by
      calc ∫ q, g q ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x)
          ≤ ∫ _, (1 : ℝ)
              ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x) :=
            integral_mono_of_nonneg (hmem.mono fun _ hq ↦ hq.1) (integrable_const 1)
              (hmem.mono fun _ hq ↦ hq.2)
        _ = 1 := by simp
    have hest := globalLocalBayesEstimator_eq_mul_shrinkage
      (πLam := localScaleMeasure a K L) (πSig := expMeasure (1 / 2))
      (IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L)
      (ae_pos_expMeasure (1 / 2)) hτ0 x
    rw [sub_zero, hest, mul_pow]
    calc (∫ q, g q ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x)) ^ 2 *
          x ^ 2
        ≤ (∫ q, g q ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x)) *
            x ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg x)
      _ ≤ (C₁ * τ ^ (2 * η) * Real.exp |x|) * x ^ 2 :=
          mul_le_mul_of_nonneg_right (hlem1 τ hτ x) (sq_nonneg x)
      _ = (C₁ * τ ^ (2 * η)) * (x ^ 2 * Real.exp |x|) := by ring
  calc ∫ x, (globalLocalBayesEstimator (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x - 0) ^ 2
        ∂μ
      ≤ ∫ x, (C₁ * τ ^ (2 * η)) * (x ^ 2 * Real.exp |x|) ∂μ :=
        integral_mono (integrable_bayesEstimator_sub_sq
          (πLam := localScaleMeasure a K L) (πSig := expMeasure (1 / 2))
          (IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L)
          (ae_pos_expMeasure (1 / 2)) hτ0 0 σ₀Sq)
          ((integrable_sq_mul_exp_abs_gaussianReal hσ).const_mul _) hpt
    _ = (C₁ * τ ^ (2 * η)) * ∫ x, x ^ 2 * Real.exp |x| ∂μ := integral_const_mul _ _
    _ ≤ (C₁ * τ ^ (2 * η)) * (2 * (σ₀Sq + σ₀Sq ^ 2) * Real.exp (σ₀Sq / 2)) :=
        mul_le_mul_of_nonneg_left (integral_sq_mul_exp_abs_gaussianReal_le hσ)
          (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hτ0.le _))

end NullCoordinateExponential

/-! ### 2. Nonzero-Coordinate Risk Bound (`\label{eq:t1-exp-5}`--`\label{eq:t1-exp-7}`) -/

section NonzeroCoordinateExponential

/-- Elementary exponential decay inequality (`main.tex` line 418): for `s > 0` and
`2 / s ≤ b ≤ y`, `y ^ 2 * Real.exp (-s * y) ≤ b ^ 2 * Real.exp (-s * b)`. -/
private lemma sq_mul_exp_neg_le_of_ge {s b y : ℝ} (hs : 0 < s) (hb : 2 / s ≤ b) (hy : b ≤ y) :
    y ^ 2 * Real.exp (-s * y) ≤ b ^ 2 * Real.exp (-s * b) := by
  have hb_pos : 0 < b := lt_of_lt_of_le (div_pos two_pos hs) hb
  have hd_nn : 0 ≤ y - b := sub_nonneg.mpr hy
  have h1 : 1 + s * (y - b) / 2 ≤ Real.exp (s * (y - b) / 2) := by
    linarith [Real.add_one_le_exp (s * (y - b) / 2)]
  have h2 : (1 + s * (y - b) / 2) ^ 2 ≤ Real.exp (s * (y - b)) := by
    calc (1 + s * (y - b) / 2) ^ 2 ≤ (Real.exp (s * (y - b) / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (2 * (s * (y - b) / 2)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp (s * (y - b)) := by congr 1; ring
  have hbs : 1 ≤ b * s / 2 := by
    rw [div_le_iff₀ hs] at hb; linarith
  have hy_le : y ≤ b * (1 + s * (y - b) / 2) := by
    have : y - b ≤ (b * s / 2) * (y - b) := le_mul_of_one_le_left hd_nn hbs
    linarith [show b * (1 + s * (y - b) / 2) = b + (b * s / 2) * (y - b) by ring]
  have hy_sq : y ^ 2 ≤ b ^ 2 * Real.exp (s * (y - b)) := by
    calc y ^ 2 ≤ (b * (1 + s * (y - b) / 2)) ^ 2 :=
          pow_le_pow_left₀ (hb_pos.le.trans hy) hy_le 2
      _ = b ^ 2 * (1 + s * (y - b) / 2) ^ 2 := by ring
      _ ≤ b ^ 2 * Real.exp (s * (y - b)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg b)
  calc y ^ 2 * Real.exp (-s * y)
      = (y ^ 2 * Real.exp (-s * (y - b))) * Real.exp (-s * b) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ ((b ^ 2 * Real.exp (s * (y - b))) * Real.exp (-s * (y - b))) * Real.exp (-s * b) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hy_sq (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = b ^ 2 * Real.exp (-s * b) := by
        rw [mul_assoc (b ^ 2), ← Real.exp_add]; simp

/-- **Nonzero-Coordinate Frequentist Risk Bound (`\label{eq:t1-exp-5}`--`\label{eq:t1-exp-7}`)**:
under `IsGlobalLocalScalePrior a K M L`, for `0 < u < 1` and `0 < δ < 1`, setting
`s := u ^ (1 / 2 : ℝ) * (1 - δ ^ (1 / 2 : ℝ))`, there exist `C₂ > 0` and `C₃ > 0` such that for
every `τ ∈ Ioo 0 1`, `b ≥ 2 / s`, `θ₀ : ℝ`, and `0 < σ₀Sq ≤ σMaxSq`,
`coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2)) τ θ₀ σ₀Sq ≤
  σMaxSq + (b ^ 2 + C₃ + C₂ * τ ^ (-2 * a) * b ^ 2 * Real.exp (-s * b)) +
    2 * √σMaxSq * √(b ^ 2 + C₃ + C₂ * τ ^ (-2 * a) * b ^ 2 * Real.exp (-s * b))`. -/
theorem nonzero_coordFrequentistRisk_exp_le (h : IsGlobalLocalScalePrior a K M L)
    [IsProbabilityMeasure (localScaleMeasure a K L)]
    {u δ σMaxSq : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let s := u ^ (1 / 2 : ℝ) * (1 - δ ^ (1 / 2 : ℝ))
    ∃ C₂ > 0, ∃ C₃ > 0, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ {b : ℝ}, 2 / s ≤ b →
      ∀ (θ₀ : ℝ) {σ₀Sq : ℝ}, 0 < σ₀Sq → σ₀Sq ≤ σMaxSq →
        coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2)) τ θ₀ σ₀Sq ≤
          σMaxSq + (b ^ 2 + C₃ + C₂ * τ ^ (-2 * a) * b ^ 2 * Real.exp (-s * b)) +
            2 * √σMaxSq * √(b ^ 2 + C₃ + C₂ * τ ^ (-2 * a) * b ^ 2 * Real.exp (-s * b)) := by
  intro s
  have hs_pos : 0 < s := by
    have hδ_lt1 : δ ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hδ0.le hδ1 (by norm_num)
    exact mul_pos (Real.rpow_pos_of_pos hu0 _) (sub_pos.mpr hδ_lt1)
  obtain ⟨C₂, hC₂_pos, hlem2⟩ := lem_exp2 h hu0 hu1 hδ0 hδ1
  obtain ⟨C₃, hC₃_pos, hlem3⟩ := lem_exp3 h hu0 hu1
  refine ⟨C₂, hC₂_pos, C₃, hC₃_pos, fun τ hτ {b} hb θ₀ {σ₀Sq} hσ0 hσ_le ↦ ?_⟩
  have hτ0 : 0 < τ := hτ.1
  have hb_pos : 0 < b := lt_of_lt_of_le (div_pos two_pos hs_pos) hb
  let B_tot : ℝ := b ^ 2 + C₃ + C₂ * τ ^ (-2 * a) * b ^ 2 * Real.exp (-s * b)
  have hB_nn : 0 ≤ B_tot := by
    have h1 : 0 ≤ τ ^ (-2 * a) := Real.rpow_nonneg hτ0.le _
    positivity
  let μ := gaussianReal θ₀ (Real.toNNReal σ₀Sq)
  let κbar : ℝ → ℝ := fun x ↦ ∫ q, shrinkageKappa τ q.1.1
    ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x)
  have hκ_meas : Measurable κbar := by
    have hm_in : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ shrinkageKappa τ q.1.1) :=
      (measurable_const.add (measurable_fst.fst.mul_const (τ ^ 2))).inv
    exact ((Measurable.stronglyMeasurable hm_in).integral_kernel
      (κ := globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ)).measurable
  have hκ_split : ∀ x : ℝ, κbar x ≤
      C₂ * τ ^ (-2 * a) * Real.exp (-s * |x|) +
        (∫ q, (if shrinkageKappa τ q.1.1 ≤ u then shrinkageKappa τ q.1.1 else 0)
          ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x)) := fun x ↦ by
    let ν := globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x
    let f1 : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
      if u < shrinkageKappa τ q.1.1 then shrinkageKappa τ q.1.1 else 0
    let f2 : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
      if shrinkageKappa τ q.1.1 ≤ u then shrinkageKappa τ q.1.1 else 0
    have hκ_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ shrinkageKappa τ q.1.1) :=
      (measurable_const.add (measurable_fst.fst.mul_const (τ ^ 2))).inv
    have hmem := ae_shrinkageKappa_mem_Icc_globalLocalPosterior
      (πSig := expMeasure (1 / 2)) (IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L) τ x
    have hf1_int : Integrable f1 ν := by
      refine Integrable.of_mem_Icc 0 1
        (Measurable.ite (measurableSet_lt measurable_const hκ_m) hκ_m measurable_const).aemeasurable
        ?_
      filter_upwards [hmem] with q hq
      dsimp only [f1]; split_ifs
      · exact hq
      · exact ⟨le_rfl, zero_le_one⟩
    have hf2_int : Integrable f2 ν := by
      refine Integrable.of_mem_Icc 0 1
        (Measurable.ite (measurableSet_le hκ_m measurable_const) hκ_m measurable_const).aemeasurable
        ?_
      filter_upwards [hmem] with q hq
      dsimp only [f2]; split_ifs
      · exact hq
      · exact ⟨le_rfl, zero_le_one⟩
    have hsum : (fun q : (ℝ × ℝ) × ℝ ↦ shrinkageKappa τ q.1.1) = fun q ↦ f1 q + f2 q := by
      ext q; dsimp only [f1, f2]; split_ifs with h1 h2
      · linarith
      · ring
      · ring
      · linarith
    have hlem2' : ∫ q, f1 q ∂ν ≤ C₂ * τ ^ (-2 * a) * Real.exp (-s * |x|) := by
      have h0 := hlem2 τ hτ x
      have heq : -u ^ (1 / 2 : ℝ) * (1 - δ ^ (1 / 2 : ℝ)) * |x| = -s * |x| := by
        dsimp only [s]; ring
      rwa [heq] at h0
    change ∫ q, shrinkageKappa τ q.1.1 ∂ν ≤ _
    rw [hsum, integral_add hf1_int hf2_int]
    exact add_le_add hlem2' le_rfl
  have hpt_le : ∀ x : ℝ, κbar x * x ^ 2 ≤ B_tot := fun x ↦ by
    have hκ_bounds : 0 ≤ κbar x ∧ κbar x ≤ 1 := by
      let ν := globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x
      have hκ_m : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ shrinkageKappa τ q.1.1) :=
        (measurable_const.add (measurable_fst.fst.mul_const (τ ^ 2))).inv
      have hmem := ae_shrinkageKappa_mem_Icc_globalLocalPosterior
        (πSig := expMeasure (1 / 2)) (IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L) τ x
      have hint_k : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ shrinkageKappa τ q.1.1) ν :=
        Integrable.of_mem_Icc 0 1 hκ_m.aemeasurable hmem
      refine ⟨integral_nonneg_of_ae (hmem.mono fun _ hq ↦ hq.1), ?_⟩
      calc ∫ q, shrinkageKappa τ q.1.1 ∂ν
          ≤ ∫ _, (1 : ℝ) ∂ν :=
            integral_mono_of_nonneg (hmem.mono fun _ hq ↦ hq.1) (integrable_const 1)
              (hmem.mono fun _ hq ↦ hq.2)
        _ = 1 := by simp
    by_cases hx_le : |x| ≤ b
    · have hx2 : x ^ 2 ≤ b ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx_le 2
      have htail_nn : 0 ≤ C₃ + C₂ * τ ^ (-2 * a) * b ^ 2 * Real.exp (-s * b) := by
        have h1 : 0 ≤ τ ^ (-2 * a) := Real.rpow_nonneg hτ0.le _; positivity
      calc κbar x * x ^ 2 ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right hκ_bounds.2 (sq_nonneg x)
        _ = x ^ 2 := one_mul _
        _ ≤ b ^ 2 := hx2
        _ ≤ B_tot := by dsimp only [B_tot]; linarith
    · rw [not_le] at hx_le
      have hx_ne : x ≠ 0 := abs_pos.mp (hb_pos.trans hx_le)
      have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx_ne
      have h3 := mul_le_mul_of_nonneg_right (hlem3 τ hτ x hx_ne) (sq_nonneg x)
      rw [div_mul_cancel₀ _ hx2_ne] at h3
      have h2 := sq_mul_exp_neg_le_of_ge hs_pos hb hx_le.le
      rw [sq_abs] at h2
      have htail2 : (C₂ * τ ^ (-2 * a) * Real.exp (-s * |x|)) * x ^ 2 ≤
          C₂ * τ ^ (-2 * a) * b ^ 2 * Real.exp (-s * b) := by
        calc (C₂ * τ ^ (-2 * a) * Real.exp (-s * |x|)) * x ^ 2
            = (C₂ * τ ^ (-2 * a)) * (x ^ 2 * Real.exp (-s * |x|)) := by ring
          _ ≤ (C₂ * τ ^ (-2 * a)) * (b ^ 2 * Real.exp (-s * b)) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₂_pos.le (Real.rpow_nonneg hτ0.le _))
          _ = C₂ * τ ^ (-2 * a) * b ^ 2 * Real.exp (-s * b) := by ring
      calc κbar x * x ^ 2
          ≤ (C₂ * τ ^ (-2 * a) * Real.exp (-s * |x|) +
              ∫ q, (if shrinkageKappa τ q.1.1 ≤ u then shrinkageKappa τ q.1.1 else 0)
                ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x)) *
              x ^ 2 := mul_le_mul_of_nonneg_right (hκ_split x) (sq_nonneg x)
        _ = (C₂ * τ ^ (-2 * a) * Real.exp (-s * |x|)) * x ^ 2 +
              (∫ q, (if shrinkageKappa τ q.1.1 ≤ u then shrinkageKappa τ q.1.1 else 0)
                ∂(globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x)) *
                x ^ 2 := by ring
        _ ≤ C₂ * τ ^ (-2 * a) * b ^ 2 * Real.exp (-s * b) + C₃ := add_le_add htail2 h3
        _ ≤ B_tot := by dsimp only [B_tot]; linarith [sq_nonneg b]
  have hint_κx : Integrable (fun x ↦ κbar x * x ^ 2) μ := by
    refine (integrable_const B_tot).mono'
      ((hκ_meas.mul (measurable_id.pow_const 2)).aestronglyMeasurable) ?_
    filter_upwards with x
    have hκ_nn : 0 ≤ κbar x := by
      let ν := globalLocalPosterior (localScaleMeasure a K L) (expMeasure (1 / 2)) τ x
      have hmem := ae_shrinkageKappa_mem_Icc_globalLocalPosterior
        (πSig := expMeasure (1 / 2)) (IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L) τ x
      exact integral_nonneg_of_ae (hmem.mono fun _ hq ↦ hq.1)
    rw [Real.norm_of_nonneg (mul_nonneg hκ_nn (sq_nonneg x))]
    exact hpt_le x
  have hint_le : ∫ x, κbar x * x ^ 2 ∂μ ≤ B_tot := by
    calc ∫ x, κbar x * x ^ 2 ∂μ ≤ ∫ _, B_tot ∂μ :=
          integral_mono hint_κx (integrable_const B_tot) hpt_le
      _ = B_tot := by simp
  have hrisk := coordFrequentistRisk_le_sqrt_bound
    (πLam := localScaleMeasure a K L) (πSig := expMeasure (1 / 2))
    (IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L)
    (ae_pos_expMeasure (1 / 2)) hτ0 θ₀ hσ0.le
  change coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2)) τ θ₀ σ₀Sq ≤
    σ₀Sq + (∫ x, κbar x * x ^ 2 ∂μ) + 2 * √σ₀Sq * √(∫ x, κbar x * x ^ 2 ∂μ) at hrisk
  have hsqrt_σ : √σ₀Sq ≤ √σMaxSq := Real.sqrt_le_sqrt hσ_le
  have hsqrt_B : √(∫ x, κbar x * x ^ 2 ∂μ) ≤ √B_tot := Real.sqrt_le_sqrt hint_le
  nlinarith [Real.sqrt_nonneg σ₀Sq, Real.sqrt_nonneg σMaxSq,
    Real.sqrt_nonneg (∫ x, κbar x * x ^ 2 ∂μ), Real.sqrt_nonneg B_tot]

end NonzeroCoordinateExponential

/-! ### 3. Asymptotic Minimaxity & Posterior Contraction -/

section ExponentialMainTheorems

/-- Elementary bound `r ^ p * Real.log (r⁻¹) ≤ p⁻¹` for `0 < r < 1` and `0 < p`. -/
private lemma rpow_mul_log_inv_le {r p : ℝ} (hr0 : 0 < r) (hp : 0 < p) :
    r ^ p * Real.log r⁻¹ ≤ p⁻¹ := by
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr0 p
  have hlog : Real.log r⁻¹ = p⁻¹ * Real.log ((r ^ p)⁻¹) := by
    rw [Real.log_inv, Real.log_inv, Real.log_rpow hr0]
    field_simp [hp.ne']
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hrp_pos)
  rw [hlog]
  calc r ^ p * (p⁻¹ * Real.log (r ^ p)⁻¹)
      ≤ r ^ p * (p⁻¹ * ((r ^ p)⁻¹ - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hp.le)) hrp_pos.le
    _ = p⁻¹ * (r ^ p * (r ^ p)⁻¹) - r ^ p * p⁻¹ := by ring
    _ = p⁻¹ - r ^ p * p⁻¹ := by rw [mul_inv_cancel₀ hrp_pos.ne', mul_one]
    _ ≤ p⁻¹ := by linarith [mul_nonneg hrp_pos.le (inv_nonneg.mpr hp.le)]

/-- Eventual properties of `τ n = (q n / n) ^ ((1 / (2 * η)) * (1 + ε n)) * Real.log (n / q n)`
under `0 < η < min a (1 / 2)`, `q n / n → 0`, `ε n ≥ 0`, and `ε n → 0`. -/
private lemma eventually_tau_exp_bounds {a η : ℝ} (ha : 0 < a) (hη0 : 0 < η)
    (hη : η < min a (1 / 2))
    {q ε : ℕ → ℝ} (hq_bounds : ∀ᶠ n in atTop, 0 < q n ∧ q n < n)
    (hq_tendsto : Tendsto (fun n ↦ q n / n) atTop (𝓝 0))
    (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hε_tendsto : Tendsto ε atTop (𝓝 0)) :
    let τ : ℕ → ℝ := fun n ↦ (q n / n) ^ ((1 / (2 * η)) * (1 + ε n)) * Real.log (n / q n)
    ∀ᶠ n in atTop,
      τ n ∈ Ioo (0 : ℝ) 1 ∧
      (τ n) ^ (2 * η) ≤ (q n / n) * Real.log (n / q n) ∧
      2 ≤ Real.log (n / q n) ∧
      (τ n) ^ (-2 * a) ≤ (q n / n) ^ (-a / η - 1 / 2) := by
  intro τ
  have hη_half : 2 * η < 1 := by
    have := lt_of_lt_of_le hη (min_le_right a (1 / 2)); linarith
  let p : ℝ := 1 / (2 * η)
  have hp_gt1 : 1 < p := by
    dsimp only [p]; rw [one_lt_div (by positivity)]; exact hη_half
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt1
  let α₁ : ℝ := (p - 1) / 2
  let α₂ : ℝ := (p + 1) / 2
  have hα₁_pos : 0 < α₁ := by dsimp only [α₁]; linarith
  have hα₂_pos : 0 < α₂ := by dsimp only [α₂]; linarith
  have hε_upper : ∀ᶠ n in atTop, ε n ≤ η / (2 * a) :=
    (hε_tendsto.eventually (Metric.ball_mem_nhds (0 : ℝ)
      (show (0 : ℝ) < η / (2 * a) by positivity))).mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero] at hn; linarith [(abs_le.mp hn.le).2]
  have hr_small : ∀ᶠ n in atTop, q n / n ≤ Real.exp (-2) :=
    (hq_tendsto.eventually (Metric.ball_mem_nhds (0 : ℝ) (Real.exp_pos (-2)))).mono fun n hn ↦ by
      rw [Real.dist_eq, sub_zero] at hn; exact (abs_le.mp hn.le).2
  have hr_pow_small : ∀ᶠ n in atTop, (q n / n) ^ α₁ < α₂ := by
    have ht1 : Tendsto (fun n ↦ (q n / n) ^ α₁) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ (q n / n) ^ α₁) atTop (𝓝 ((0 : ℝ) ^ α₁)) :=
        hq_tendsto.rpow_const (Or.inr hα₁_pos.le)
      rwa [Real.zero_rpow hα₁_pos.ne'] at h0
    refine (ht1.eventually (Metric.ball_mem_nhds (0 : ℝ) hα₂_pos)).mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero] at hn; exact (abs_lt.mp hn).2
  filter_upwards [hq_bounds, hε_nn, hε_upper, hr_small, hr_pow_small] with
    n ⟨hq0, hqn⟩ hε0 hε_hi hr_exp hr_α₁
  have hn_pos : (0 : ℝ) < n := hq0.trans hqn
  set r : ℝ := q n / n
  have hr0 : 0 < r := div_pos hq0 hn_pos
  have hr1 : r < 1 := (div_lt_one hn_pos).mpr hqn
  have hinv_eq : (n : ℝ) / q n = r⁻¹ := (inv_div (q n) n).symm
  have hlog_ge2 : 2 ≤ Real.log (n / q n) := by
    rw [hinv_eq, Real.log_inv]
    have h1 := (Real.log_le_log hr0 hr_exp).trans (by rw [Real.log_exp])
    linarith
  have hlog_ge1 : 1 ≤ Real.log (n / q n) := by linarith
  have hlog_pos : 0 < Real.log (n / q n) := zero_lt_one.trans_le hlog_ge1
  have hτ_pos : 0 < τ n := mul_pos (Real.rpow_pos_of_pos hr0 _) hlog_pos
  have hτ_lt1 : τ n < 1 := by
    have hsplit : τ n = r ^ (α₁ + p * ε n) * (r ^ α₂ * Real.log r⁻¹) := by
      dsimp only [τ, p, α₁, α₂]
      rw [← hinv_eq, ← mul_assoc, ← Real.rpow_add hr0]
      congr 2; ring
    have hr_pow1 : r ^ (α₁ + p * ε n) ≤ r ^ α₁ := by
      rw [Real.rpow_add hr0]
      calc r ^ α₁ * r ^ (p * ε n) ≤ r ^ α₁ * 1 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_one hr0.le hr1.le (mul_nonneg hp_pos.le hε0))
              (Real.rpow_nonneg hr0.le _)
        _ = r ^ α₁ := mul_one _
    have hr_log_le : r ^ α₂ * Real.log r⁻¹ ≤ α₂⁻¹ :=
      rpow_mul_log_inv_le hr0 hα₂_pos
    rw [hsplit]
    calc r ^ (α₁ + p * ε n) * (r ^ α₂ * Real.log r⁻¹)
        ≤ r ^ α₁ * α₂⁻¹ :=
          mul_le_mul hr_pow1 hr_log_le
            (mul_nonneg (Real.rpow_nonneg hr0.le _) (by rw [← hinv_eq]; exact hlog_pos.le))
            (Real.rpow_nonneg hr0.le _)
      _ < α₂ * α₂⁻¹ := mul_lt_mul_of_pos_right hr_α₁ (inv_pos.mpr hα₂_pos)
      _ = 1 := mul_inv_cancel₀ hα₂_pos.ne'
  have hτ_null : (τ n) ^ (2 * η) ≤ r * Real.log (n / q n) := by
    dsimp only [τ]
    rw [Real.mul_rpow (Real.rpow_nonneg hr0.le _) hlog_pos.le, ← Real.rpow_mul hr0.le]
    have hpow_le : r ^ ((1 / (2 * η)) * (1 + ε n) * (2 * η)) ≤ r := by
      have hexp_eq : (1 / (2 * η)) * (1 + ε n) * (2 * η) = 1 + ε n := by
        field_simp [hη0.ne']
      rw [hexp_eq]
      calc r ^ (1 + ε n) ≤ r ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith)
        _ = r := Real.rpow_one r
    have hlog_pow : (Real.log (n / q n)) ^ (2 * η) ≤ Real.log (n / q n) := by
      calc (Real.log (n / q n)) ^ (2 * η) ≤ (Real.log (n / q n)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog_ge1 hη_half.le
        _ = Real.log (n / q n) := Real.rpow_one _
    exact mul_le_mul hpow_le hlog_pow (Real.rpow_nonneg hlog_pos.le _) hr0.le
  have hτ_neg2a : (τ n) ^ (-2 * a) ≤ r ^ (-a / η - 1 / 2) := by
    have hτ_ge : r ^ (1 / (2 * η) + 1 / (4 * a)) ≤ τ n := by
      dsimp only [τ]
      have hexp_le : (1 / (2 * η)) * (1 + ε n) ≤ 1 / (2 * η) + 1 / (4 * a) := by
        have hmul := mul_le_mul_of_nonneg_left hε_hi (by positivity : 0 ≤ 1 / (2 * η))
        have hcancel : (1 / (2 * η)) * (η / (2 * a)) = 1 / (4 * a) := by
          field_simp [ha.ne', hη0.ne']; norm_num
        linarith
      calc r ^ (1 / (2 * η) + 1 / (4 * a)) = r ^ (1 / (2 * η) + 1 / (4 * a)) * 1 := (mul_one _).symm
        _ ≤ r ^ ((1 / (2 * η)) * (1 + ε n)) * Real.log (n / q n) :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le hexp_le)
              hlog_ge1 zero_le_one (Real.rpow_nonneg hr0.le _)
    have hneg_exp : -2 * a ≤ 0 := by linarith
    calc (τ n) ^ (-2 * a) ≤ (r ^ (1 / (2 * η) + 1 / (4 * a))) ^ (-2 * a) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr0 _) hτ_ge hneg_exp
      _ = r ^ ((1 / (2 * η) + 1 / (4 * a)) * (-2 * a)) := (Real.rpow_mul hr0.le _ _).symm
      _ = r ^ (-a / η - 1 / 2) := by
          congr 1; field_simp [ha.ne', hη0.ne']; ring
  exact ⟨⟨hτ_pos, hτ_lt1⟩, hτ_null, hlog_ge2, hτ_neg2a⟩

/-- **Theorem 1 of `arXiv:2607.29498v1` (`\label{thm:exp1}`, Unbounded Nearly-Black Signals)**:
under `IsGlobalLocalScalePrior a K M L`, `0 < η < min a (1 / 2)`, `q_n = o(n)`, `0 < q_n < n`,
`0 < σ₀Sq n i ≤ σMaxSq`, and `ε_n ≥ 0` with `ε_n → 0`, setting
`τ_n = (q_n / n) ^ ((1 / (2 * η)) * (1 + ε_n)) * log(n / q_n)`, the minimax squared-error risk
over all `θ₀ ∈ L₀(q_n)` is `O(q_n (log(n / q_n))^2)`. -/
theorem thm_exp1 (h : IsGlobalLocalScalePrior a K M L)
    [IsProbabilityMeasure (localScaleMeasure a K L)]
    {η : ℝ} (hη0 : 0 < η) (hη : η < min a (1 / 2))
    {q ε : ℕ → ℝ} (hq_bounds : ∀ᶠ n in atTop, 0 < q n ∧ q n < n)
    (hq_tendsto : Tendsto (fun n ↦ q n / n) atTop (𝓝 0))
    {σ₀Sq : (n : ℕ) → Fin n → ℝ} (hσ_bound : ∃ σMaxSq > 0, ∀ n i, 0 < σ₀Sq n i ∧ σ₀Sq n i ≤ σMaxSq)
    (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hε_tendsto : Tendsto ε atTop (𝓝 0)) :
    let τ : ℕ → ℝ := fun n ↦ (q n / n) ^ ((1 / (2 * η)) * (1 + ε n)) * Real.log (n / q n)
    ∃ C > 0, ∀ᶠ n in atTop, ∀ θ₀ ∈ nearlyBlackSet n (q n),
      totalFrequentistRisk n (localScaleMeasure a K L) (expMeasure (1 / 2)) (τ n) θ₀ (σ₀Sq n) /
        (q n * (Real.log (n / q n)) ^ 2) ≤ C := by
  intro τ
  have ha_pos : 0 < a := h.a_pos
  obtain ⟨σMaxSq, hσMax, hσ_all⟩ := hσ_bound
  have hτ_ev := eventually_tau_exp_bounds ha_pos hη0 hη hq_bounds hq_tendsto hε_nn hε_tendsto
  obtain ⟨C₁, hC₁_pos, hnull_bd⟩ := null_coordFrequentistRisk_exp_le h hη0 hη
  let u : ℝ := 1 / 2
  let δ : ℝ := 1 / 4
  let s : ℝ := u ^ (1 / 2 : ℝ) * (1 - δ ^ (1 / 2 : ℝ))
  have hs_pos : 0 < s := by
    have hδ_lt1 : δ ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (sub_pos.mpr hδ_lt1)
  obtain ⟨C₂, hC₂_pos, C₃, hC₃_pos, hnz_bd⟩ :=
    nonzero_coordFrequentistRisk_exp_le h (σMaxSq := σMaxSq)
      (by norm_num : (0 : ℝ) < u) (by norm_num : u < 1)
      (by norm_num : (0 : ℝ) < δ) (by norm_num : δ < 1)
  let k_b : ℝ := (a / η + 1) / s
  have hkb_pos : 0 < k_b := div_pos (by positivity) hs_pos
  obtain ⟨C_null, hC_null_pos, hC_null_eq⟩ :
      ∃ C_null > 0, C_null = C₁ * (2 * (σMaxSq + σMaxSq ^ 2) * Real.exp (σMaxSq / 2)) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_nz_arg, hC_nz_arg_pos, hC_nz_arg_eq⟩ :
      ∃ C_nz_arg > 0, C_nz_arg = k_b ^ 2 + C₃ + C₂ * k_b ^ 2 * 16 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_nz, hC_nz_pos, hC_nz_eq⟩ :
      ∃ C_nz > 0, C_nz = σMaxSq + C_nz_arg + 2 * √σMaxSq * √C_nz_arg :=
    ⟨_, by positivity, rfl⟩
  let C : ℝ := C_null + C_nz
  have hC_pos : 0 < C := add_pos hC_null_pos hC_nz_pos
  have hlog_ge_thresh : ∀ᶠ n in atTop, 2 / s ≤ k_b * Real.log (n / q n) := by
    filter_upwards [hq_bounds, hτ_ev] with n ⟨hq0, hqn⟩ ⟨_, _, hlog_ge2, _⟩
    dsimp only [k_b]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hs_pos hs_pos]
    have h2le : 2 ≤ (a / η + 1) * Real.log (n / q n) := by
      have : 0 < a / η := by positivity
      nlinarith
    nlinarith [hs_pos]
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hq_bounds, hτ_ev, hlog_ge_thresh] with
    n ⟨hq0, hqn⟩ ⟨hτ_mem, hτ_null, hlog_ge2, hτ_neg2a⟩ hb_ge θ₀ hθ₀
  have hlog_ge1 : 1 ≤ Real.log (n / q n) := by linarith
  have hτ_mem' : τ n ∈ Ioo (0 : ℝ) 1 := hτ_mem
  have hτ_null' : (τ n) ^ (2 * η) ≤ (q n / n) * Real.log (n / q n) := hτ_null
  have hτ_neg2a' : (τ n) ^ (-2 * a) ≤ (q n / n) ^ (-a / η - 1 / 2) := hτ_neg2a
  have hn_pos : (0 : ℝ) < n := hq0.trans hqn
  have hlog_pos : 0 < Real.log (n / q n) := zero_lt_one.trans_le hlog_ge1
  have hdenom_pos : 0 < q n * (Real.log (n / q n)) ^ 2 := mul_pos hq0 (sq_pos_of_pos hlog_pos)
  let r : ℝ := q n / n
  have hr0 : 0 < r := div_pos hq0 hn_pos
  have hinv_eq : (n : ℝ) / q n = r⁻¹ := (inv_div (q n) n).symm
  let b : ℝ := k_b * Real.log (n / q n)
  have hexp_b : Real.exp (-s * b) = r ^ (a / η + 1) := by
    have hsb : -s * b = Real.log r⁻¹ * -(a / η + 1) := by
      dsimp only [b, k_b]; rw [hinv_eq]; field_simp [hs_pos.ne']
    rw [hsb, Real.exp_mul, Real.exp_log (inv_pos.mpr hr0), Real.inv_rpow hr0.le,
      ← Real.rpow_neg hr0.le, neg_neg]
  have hr_log_sq : r ^ (1 / 2 : ℝ) * (Real.log (n / q n)) ^ 2 ≤ 16 := by
    have h1 := rpow_mul_log_inv_le hr0 (by norm_num : (0 : ℝ) < 1 / 4)
    rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at h1
    rw [hinv_eq]
    have h2 : 0 ≤ r ^ (1 / 4 : ℝ) * Real.log r⁻¹ :=
      mul_nonneg (Real.rpow_nonneg hr0.le _) (by rw [← hinv_eq]; exact hlog_pos.le)
    have h3 : (r ^ (1 / 4 : ℝ) * Real.log r⁻¹) ^ 2 ≤ 16 := by nlinarith
    calc r ^ (1 / 2 : ℝ) * (Real.log r⁻¹) ^ 2
        = (r ^ (1 / 4 : ℝ) * Real.log r⁻¹) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (r ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hr0.le]
          congr 2; norm_num
      _ ≤ 16 := h3
  have hB_le : (b ^ 2 + C₃ + C₂ * (τ n) ^ (-2 * a) * b ^ 2 * Real.exp (-s * b)) ≤
      C_nz_arg * (Real.log (n / q n)) ^ 2 := by
    have hlog_sq_ge1 : 1 ≤ (Real.log (n / q n)) ^ 2 := one_le_pow₀ hlog_ge1
    have h1 : b ^ 2 = k_b ^ 2 * (Real.log (n / q n)) ^ 2 := by dsimp only [b]; ring
    have h2 : C₃ ≤ C₃ * (Real.log (n / q n)) ^ 2 :=
      le_mul_of_one_le_right hC₃_pos.le hlog_sq_ge1
    have h3 : C₂ * (τ n) ^ (-2 * a) * b ^ 2 * Real.exp (-s * b) ≤
        (C₂ * k_b ^ 2 * 16) * (Real.log (n / q n)) ^ 2 := by
      have htau_prod : (τ n) ^ (-2 * a) * Real.exp (-s * b) ≤ r ^ (1 / 2 : ℝ) := by
        rw [hexp_b]
        calc (τ n) ^ (-2 * a) * r ^ (a / η + 1)
            ≤ r ^ (-a / η - 1 / 2) * r ^ (a / η + 1) :=
              mul_le_mul_of_nonneg_right hτ_neg2a' (Real.rpow_nonneg hr0.le _)
          _ = r ^ ((-a / η - 1 / 2) + (a / η + 1)) := (Real.rpow_add hr0 _ _).symm
          _ = r ^ (1 / 2 : ℝ) := by congr 1; ring
      calc C₂ * (τ n) ^ (-2 * a) * b ^ 2 * Real.exp (-s * b)
          = (C₂ * k_b ^ 2) * ((τ n) ^ (-2 * a) * Real.exp (-s * b)) *
              (Real.log (n / q n)) ^ 2 := by dsimp only [b]; ring
        _ ≤ (C₂ * k_b ^ 2) * r ^ (1 / 2 : ℝ) * (Real.log (n / q n)) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htau_prod (by positivity)) (sq_nonneg _)
        _ = (C₂ * k_b ^ 2) * (r ^ (1 / 2 : ℝ) * (Real.log (n / q n)) ^ 2) := by ring
        _ ≤ (C₂ * k_b ^ 2) * 16 :=
            mul_le_mul_of_nonneg_left hr_log_sq (by positivity)
        _ ≤ ((C₂ * k_b ^ 2) * 16) * (Real.log (n / q n)) ^ 2 :=
            le_mul_of_one_le_right (show 0 ≤ (C₂ * k_b ^ 2) * 16 by positivity) hlog_sq_ge1
        _ = (C₂ * k_b ^ 2 * 16) * (Real.log (n / q n)) ^ 2 := by ring
    rw [hC_nz_arg_eq]; linarith
  have hnz_risk_le : ∀ i : Fin n, θ₀ i ≠ 0 →
      coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2)) (τ n) (θ₀ i)
        (σ₀Sq n i) ≤ C_nz * (Real.log (n / q n)) ^ 2 := fun i _ ↦ by
    obtain ⟨hσ0, hσ_le⟩ := hσ_all n i
    have h1 := hnz_bd (τ n) hτ_mem' hb_ge (θ₀ i) hσ0 hσ_le
    have hlog_sq_ge1 : 1 ≤ (Real.log (n / q n)) ^ 2 := one_le_pow₀ hlog_ge1
    have hσ_term : σMaxSq ≤ σMaxSq * (Real.log (n / q n)) ^ 2 :=
      le_mul_of_one_le_right hσMax.le hlog_sq_ge1
    have hsqrt_term : 2 * √σMaxSq *
        √(b ^ 2 + C₃ + C₂ * (τ n) ^ (-2 * a) * b ^ 2 * Real.exp (-s * b)) ≤
        (2 * √σMaxSq * √C_nz_arg) * (Real.log (n / q n)) ^ 2 := by
      have hsq : √(b ^ 2 + C₃ + C₂ * (τ n) ^ (-2 * a) * b ^ 2 * Real.exp (-s * b)) ≤
          √C_nz_arg * Real.log (n / q n) := by
        calc √(b ^ 2 + C₃ + C₂ * (τ n) ^ (-2 * a) * b ^ 2 * Real.exp (-s * b))
            ≤ √(C_nz_arg * (Real.log (n / q n)) ^ 2) := Real.sqrt_le_sqrt hB_le
          _ = √C_nz_arg * Real.log (n / q n) := by
              rw [Real.sqrt_mul hC_nz_arg_pos.le, Real.sqrt_sq hlog_pos.le]
      have hlog_le_sq : Real.log (n / q n) ≤ (Real.log (n / q n)) ^ 2 := by
        calc Real.log (n / q n) = Real.log (n / q n) * 1 := (mul_one _).symm
          _ ≤ Real.log (n / q n) * Real.log (n / q n) :=
              mul_le_mul_of_nonneg_left hlog_ge1 hlog_pos.le
          _ = (Real.log (n / q n)) ^ 2 := (sq _).symm
      calc 2 * √σMaxSq * √(b ^ 2 + C₃ + C₂ * (τ n) ^ (-2 * a) * b ^ 2 * Real.exp (-s * b))
          ≤ 2 * √σMaxSq * (√C_nz_arg * Real.log (n / q n)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 * √σMaxSq * √C_nz_arg) * Real.log (n / q n) := by ring
        _ ≤ (2 * √σMaxSq * √C_nz_arg) * (Real.log (n / q n)) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
    dsimp only [b, s] at hB_le hsqrt_term
    rw [hC_nz_eq]
    calc coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2)) (τ n) (θ₀ i)
          (σ₀Sq n i)
        ≤ σMaxSq +
            ((k_b * Real.log (n / q n)) ^ 2 + C₃ +
              C₂ * (τ n) ^ (-2 * a) * (k_b * Real.log (n / q n)) ^ 2 *
                Real.exp (-(u ^ (1 / 2 : ℝ) * (1 - δ ^ (1 / 2 : ℝ))) *
                  (k_b * Real.log (n / q n)))) +
            2 * √σMaxSq *
              √((k_b * Real.log (n / q n)) ^ 2 + C₃ +
                C₂ * (τ n) ^ (-2 * a) * (k_b * Real.log (n / q n)) ^ 2 *
                  Real.exp (-(u ^ (1 / 2 : ℝ) * (1 - δ ^ (1 / 2 : ℝ))) *
                    (k_b * Real.log (n / q n)))) := h1
      _ ≤ σMaxSq * (Real.log (n / q n)) ^ 2 + C_nz_arg * (Real.log (n / q n)) ^ 2 +
            (2 * √σMaxSq * √C_nz_arg) * (Real.log (n / q n)) ^ 2 := by linarith
      _ = (σMaxSq + C_nz_arg + 2 * √σMaxSq * √C_nz_arg) * (Real.log (n / q n)) ^ 2 := by ring
  have hnull_risk_le : ∀ i : Fin n, θ₀ i = 0 →
      coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2)) (τ n) (θ₀ i)
        (σ₀Sq n i) ≤ C_null * (τ n) ^ (2 * η) := fun i hi ↦ by
    obtain ⟨hσ0, hσ_le⟩ := hσ_all n i
    rw [hi]
    have h1 := hnull_bd (τ n) hτ_mem' hσ0.le
    have hmom : 2 * (σ₀Sq n i + σ₀Sq n i ^ 2) * Real.exp (σ₀Sq n i / 2) ≤
        2 * (σMaxSq + σMaxSq ^ 2) * Real.exp (σMaxSq / 2) := by
      have hsq_le : σ₀Sq n i ^ 2 ≤ σMaxSq ^ 2 := pow_le_pow_left₀ hσ0.le hσ_le 2
      refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_nonneg _) (by positivity)
    calc coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2)) (τ n) 0 (σ₀Sq n i)
        ≤ C₁ * (τ n) ^ (2 * η) * (2 * (σ₀Sq n i + σ₀Sq n i ^ 2) * Real.exp (σ₀Sq n i / 2)) := h1
      _ ≤ C₁ * (τ n) ^ (2 * η) * (2 * (σMaxSq + σMaxSq ^ 2) * Real.exp (σMaxSq / 2)) :=
          mul_le_mul_of_nonneg_left hmom (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hτ_mem'.1.le _))
      _ = C_null * (τ n) ^ (2 * η) := by rw [hC_null_eq]; ring
  let S0 := Finset.univ.filter fun i : Fin n ↦ θ₀ i = 0
  let S1 := Finset.univ.filter fun i : Fin n ↦ θ₀ i ≠ 0
  have hsplit_sum : totalFrequentistRisk n (localScaleMeasure a K L) (expMeasure (1 / 2))
      (τ n) θ₀ (σ₀Sq n) =
      (∑ i ∈ S0, coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
        (τ n) (θ₀ i) (σ₀Sq n i)) +
      (∑ i ∈ S1, coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
        (τ n) (θ₀ i) (σ₀Sq n i)) := by
    rw [totalFrequentistRisk_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ θ₀ i = 0)]
  have hS0_card : (S0.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hS1_card : (S1.card : ℝ) ≤ q n := mem_nearlyBlackSet_iff.mp hθ₀
  have hsum0 : (∑ i ∈ S0, coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
      (τ n) (θ₀ i) (σ₀Sq n i)) ≤ C_null * (q n * (Real.log (n / q n)) ^ 2) := by
    calc (∑ i ∈ S0, coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
          (τ n) (θ₀ i) (σ₀Sq n i))
        ≤ ∑ _i ∈ S0, C_null * (τ n) ^ (2 * η) :=
          Finset.sum_le_sum fun i hi ↦ hnull_risk_le i (Finset.mem_filter.mp hi).2
      _ = (S0.card : ℝ) * (C_null * (τ n) ^ (2 * η)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * (C_null * (r * Real.log (n / q n))) :=
          mul_le_mul hS0_card
            (mul_le_mul_of_nonneg_left hτ_null' (by positivity))
            (by positivity) hn_pos.le
      _ = (C_null * q n) * Real.log (n / q n) := by
          dsimp only [r]; field_simp [hn_pos.ne']
      _ ≤ (C_null * q n) * (Real.log (n / q n)) ^ 2 := by
          have hlog_le_sq : Real.log (n / q n) ≤ (Real.log (n / q n)) ^ 2 := by
            calc Real.log (n / q n) = Real.log (n / q n) * 1 := (mul_one _).symm
              _ ≤ Real.log (n / q n) * Real.log (n / q n) :=
                  mul_le_mul_of_nonneg_left hlog_ge1 hlog_pos.le
              _ = (Real.log (n / q n)) ^ 2 := (sq _).symm
          exact mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
      _ = C_null * (q n * (Real.log (n / q n)) ^ 2) := by ring
  have hsum1 : (∑ i ∈ S1, coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
      (τ n) (θ₀ i) (σ₀Sq n i)) ≤ C_nz * (q n * (Real.log (n / q n)) ^ 2) := by
    calc (∑ i ∈ S1, coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
          (τ n) (θ₀ i) (σ₀Sq n i))
        ≤ ∑ _i ∈ S1, C_nz * (Real.log (n / q n)) ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ hnz_risk_le i (Finset.mem_filter.mp hi).2
      _ = (S1.card : ℝ) * (C_nz * (Real.log (n / q n)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q n * (C_nz * (Real.log (n / q n)) ^ 2) :=
          mul_le_mul_of_nonneg_right hS1_card (by positivity)
      _ = C_nz * (q n * (Real.log (n / q n)) ^ 2) := by ring
  rw [div_le_iff₀ hdenom_pos, hsplit_sum]
  dsimp only [C]; linarith

/-- **Supremum Form of Theorem 1**:
the supremum over `θ₀ ∈ nearlyBlackSet n (q n)` of the normalized risk
`totalFrequentistRisk ... / (q n * (Real.log (n / q n)) ^ 2)` is eventually bounded by `C > 0`. -/
theorem thm_exp1_sSup (h : IsGlobalLocalScalePrior a K M L)
    [IsProbabilityMeasure (localScaleMeasure a K L)]
    {η : ℝ} (hη0 : 0 < η) (hη : η < min a (1 / 2))
    {q ε : ℕ → ℝ} (hq_bounds : ∀ᶠ n in atTop, 0 < q n ∧ q n < n)
    (hq_tendsto : Tendsto (fun n ↦ q n / n) atTop (𝓝 0))
    {σ₀Sq : (n : ℕ) → Fin n → ℝ} (hσ_bound : ∃ σMaxSq > 0, ∀ n i, 0 < σ₀Sq n i ∧ σ₀Sq n i ≤ σMaxSq)
    (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hε_tendsto : Tendsto ε atTop (𝓝 0)) :
    let τ : ℕ → ℝ := fun n ↦ (q n / n) ^ ((1 / (2 * η)) * (1 + ε n)) * Real.log (n / q n)
    ∃ C > 0, ∀ᶠ n in atTop,
      sSup {r : ℝ | ∃ θ₀ ∈ nearlyBlackSet n (q n),
        r = totalFrequentistRisk n (localScaleMeasure a K L) (expMeasure (1 / 2))
          (τ n) θ₀ (σ₀Sq n) / (q n * (Real.log (n / q n)) ^ 2)} ≤ C := by
  intro τ
  obtain ⟨C, hC_pos, hev⟩ := thm_exp1 h hη0 hη hq_bounds hq_tendsto hσ_bound hε_nn hε_tendsto
  refine ⟨C, hC_pos, hev.mono fun n hn ↦ Real.sSup_le ?_ hC_pos.le⟩
  rintro r ⟨θ₀, hθ₀, rfl⟩
  exact hn θ₀ hθ₀

/-- **Theorem 1 under Bounded Signal Amplitude**:
when `∀ i, |θ₀ i| ≤ θMax`, the minimax squared-error risk achieves the exact rate
`O(q_n log(n / q_n))`. -/
theorem thm_exp1_of_bounded (h : IsGlobalLocalScalePrior a K M L)
    [IsProbabilityMeasure (localScaleMeasure a K L)]
    {η : ℝ} (hη0 : 0 < η) (hη : η < min a (1 / 2))
    {q ε : ℕ → ℝ} (hq_bounds : ∀ᶠ n in atTop, 0 < q n ∧ q n < n)
    (hq_tendsto : Tendsto (fun n ↦ q n / n) atTop (𝓝 0))
    {σ₀Sq : (n : ℕ) → Fin n → ℝ} (hσ_bound : ∃ σMaxSq > 0, ∀ n i, 0 < σ₀Sq n i ∧ σ₀Sq n i ≤ σMaxSq)
    (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hε_tendsto : Tendsto ε atTop (𝓝 0))
    {θMax : ℝ} (hθMax : 0 < θMax) :
    let τ : ℕ → ℝ := fun n ↦ (q n / n) ^ ((1 / (2 * η)) * (1 + ε n)) * Real.log (n / q n)
    ∃ C > 0, ∀ᶠ n in atTop, ∀ θ₀ ∈ nearlyBlackSet n (q n), (∀ i, |θ₀ i| ≤ θMax) →
      totalFrequentistRisk n (localScaleMeasure a K L) (expMeasure (1 / 2)) (τ n) θ₀ (σ₀Sq n) /
        (q n * Real.log (n / q n)) ≤ C := by
  intro τ
  have ha_pos : 0 < a := h.a_pos
  obtain ⟨σMaxSq, hσMax, hσ_all⟩ := hσ_bound
  have hτ_ev := eventually_tau_exp_bounds ha_pos hη0 hη hq_bounds hq_tendsto hε_nn hε_tendsto
  obtain ⟨C₁, hC₁_pos, hnull_bd⟩ := null_coordFrequentistRisk_exp_le h hη0 hη
  obtain ⟨C_null, hC_null_pos, hC_null_eq⟩ :
      ∃ C_null > 0, C_null = C₁ * (2 * (σMaxSq + σMaxSq ^ 2) * Real.exp (σMaxSq / 2)) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_nz, hC_nz_pos, hC_nz_eq⟩ :
      ∃ C_nz > 0, C_nz = 4 * σMaxSq + 2 * θMax ^ 2 :=
    ⟨_, by positivity, rfl⟩
  let C : ℝ := C_null + C_nz
  have hC_pos : 0 < C := add_pos hC_null_pos hC_nz_pos
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hq_bounds, hτ_ev] with n ⟨hq0, hqn⟩ ⟨hτ_mem, hτ_null, hlog_ge2, _⟩ θ₀ hθ₀ hθ_bd
  have hlog_ge1 : 1 ≤ Real.log (n / q n) := by linarith
  have hτ_mem' : τ n ∈ Ioo (0 : ℝ) 1 := hτ_mem
  have hτ_null' : (τ n) ^ (2 * η) ≤ (q n / n) * Real.log (n / q n) := hτ_null
  have hn_pos : (0 : ℝ) < n := hq0.trans hqn
  have hlog_pos : 0 < Real.log (n / q n) := zero_lt_one.trans_le hlog_ge1
  have hdenom_pos : 0 < q n * Real.log (n / q n) := mul_pos hq0 hlog_pos
  let r : ℝ := q n / n
  let S0 := Finset.univ.filter fun i : Fin n ↦ θ₀ i = 0
  let S1 := Finset.univ.filter fun i : Fin n ↦ θ₀ i ≠ 0
  have hsplit_sum : totalFrequentistRisk n (localScaleMeasure a K L) (expMeasure (1 / 2))
      (τ n) θ₀ (σ₀Sq n) =
      (∑ i ∈ S0, coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
        (τ n) (θ₀ i) (σ₀Sq n i)) +
      (∑ i ∈ S1, coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
        (τ n) (θ₀ i) (σ₀Sq n i)) := by
    rw [totalFrequentistRisk_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ θ₀ i = 0)]
  have hS0_card : (S0.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hS1_card : (S1.card : ℝ) ≤ q n := mem_nearlyBlackSet_iff.mp hθ₀
  have hsum0 : (∑ i ∈ S0, coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
      (τ n) (θ₀ i) (σ₀Sq n i)) ≤ C_null * (q n * Real.log (n / q n)) := by
    calc (∑ i ∈ S0, coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
          (τ n) (θ₀ i) (σ₀Sq n i))
        ≤ ∑ _i ∈ S0, C_null * (τ n) ^ (2 * η) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨hσ0, hσ_le⟩ := hσ_all n i
          rw [(Finset.mem_filter.mp hi).2]
          have hmom : 2 * (σ₀Sq n i + σ₀Sq n i ^ 2) * Real.exp (σ₀Sq n i / 2) ≤
              2 * (σMaxSq + σMaxSq ^ 2) * Real.exp (σMaxSq / 2) := by
            have hsq_le : σ₀Sq n i ^ 2 ≤ σMaxSq ^ 2 := pow_le_pow_left₀ hσ0.le hσ_le 2
            refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
              (Real.exp_nonneg _) (by positivity)
          calc coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
                (τ n) 0 (σ₀Sq n i)
              ≤ C₁ * (τ n) ^ (2 * η) *
                  (2 * (σ₀Sq n i + σ₀Sq n i ^ 2) * Real.exp (σ₀Sq n i / 2)) :=
                hnull_bd (τ n) hτ_mem' hσ0.le
            _ ≤ C₁ * (τ n) ^ (2 * η) * (2 * (σMaxSq + σMaxSq ^ 2) * Real.exp (σMaxSq / 2)) :=
                mul_le_mul_of_nonneg_left hmom
                  (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hτ_mem'.1.le _))
            _ = C_null * (τ n) ^ (2 * η) := by rw [hC_null_eq]; ring
      _ = (S0.card : ℝ) * (C_null * (τ n) ^ (2 * η)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * (C_null * (r * Real.log (n / q n))) :=
          mul_le_mul hS0_card
            (mul_le_mul_of_nonneg_left hτ_null' (by positivity))
            (by positivity) hn_pos.le
      _ = C_null * (q n * Real.log (n / q n)) := by
          dsimp only [r]; field_simp [hn_pos.ne']
  have hsum1 : (∑ i ∈ S1, coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
      (τ n) (θ₀ i) (σ₀Sq n i)) ≤ C_nz * (q n * Real.log (n / q n)) := by
    calc (∑ i ∈ S1, coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
          (τ n) (θ₀ i) (σ₀Sq n i))
        ≤ ∑ _i ∈ S1, C_nz := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          obtain ⟨hσ0, hσ_le⟩ := hσ_all n i
          have hθ_sq : (θ₀ i) ^ 2 ≤ θMax ^ 2 := by
            rw [← sq_abs (θ₀ i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hθ_bd i) 2
          calc coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
                (τ n) (θ₀ i) (σ₀Sq n i)
              ≤ 4 * σ₀Sq n i + 2 * (θ₀ i) ^ 2 :=
                coordFrequentistRisk_le_four_mul_add_two_mul
                  (πLam := localScaleMeasure a K L) (πSig := expMeasure (1 / 2))
                  (IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L)
                  (ae_pos_expMeasure (1 / 2)) hτ_mem'.1 (θ₀ i) hσ0.le
            _ ≤ C_nz := by rw [hC_nz_eq]; linarith
      _ = (S1.card : ℝ) * C_nz := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q n * C_nz := mul_le_mul_of_nonneg_right hS1_card (by positivity)
      _ = (C_nz * q n) * 1 := by ring
      _ ≤ (C_nz * q n) * Real.log (n / q n) :=
          mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
      _ = C_nz * (q n * Real.log (n / q n)) := by ring
  rw [div_le_iff₀ hdenom_pos, hsplit_sum]
  dsimp only [C]; linarith

/-- **Supremum Form of Theorem 1 under Bounded Signal Amplitude**:
the supremum over bounded `θ₀ ∈ nearlyBlackSet n (q n)` of
`totalFrequentistRisk ... / (q n * Real.log (n / q n))` is eventually bounded by `C > 0`. -/
theorem thm_exp1_of_bounded_sSup (h : IsGlobalLocalScalePrior a K M L)
    [IsProbabilityMeasure (localScaleMeasure a K L)]
    {η : ℝ} (hη0 : 0 < η) (hη : η < min a (1 / 2))
    {q ε : ℕ → ℝ} (hq_bounds : ∀ᶠ n in atTop, 0 < q n ∧ q n < n)
    (hq_tendsto : Tendsto (fun n ↦ q n / n) atTop (𝓝 0))
    {σ₀Sq : (n : ℕ) → Fin n → ℝ} (hσ_bound : ∃ σMaxSq > 0, ∀ n i, 0 < σ₀Sq n i ∧ σ₀Sq n i ≤ σMaxSq)
    (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hε_tendsto : Tendsto ε atTop (𝓝 0))
    {θMax : ℝ} (hθMax : 0 < θMax) :
    let τ : ℕ → ℝ := fun n ↦ (q n / n) ^ ((1 / (2 * η)) * (1 + ε n)) * Real.log (n / q n)
    ∃ C > 0, ∀ᶠ n in atTop,
      sSup {r : ℝ | ∃ θ₀ ∈ nearlyBlackSet n (q n), (∀ i, |θ₀ i| ≤ θMax) ∧
        r = totalFrequentistRisk n (localScaleMeasure a K L) (expMeasure (1 / 2))
          (τ n) θ₀ (σ₀Sq n) / (q n * Real.log (n / q n))} ≤ C := by
  intro τ
  obtain ⟨C, hC_pos, hev⟩ :=
    thm_exp1_of_bounded h hη0 hη hq_bounds hq_tendsto hσ_bound hε_nn hε_tendsto hθMax
  refine ⟨C, hC_pos, hev.mono fun n hn ↦ Real.sSup_le ?_ hC_pos.le⟩
  rintro r ⟨θ₀, hθ₀, hθ_bd, rfl⟩
  exact hn θ₀ hθ₀ hθ_bd

/-- **Theorem 2 of `arXiv:2607.29498v1`**:
under the assumptions of Theorem 1 with bounded signal amplitude `max_i |θ_{0i}| ≤ θMax` and
`M_seq n → +∞`, the supremum over `θ₀ ∈ L₀(q_n)` of the sum of tail probabilities
`∑ i, P_{0i}[(θ̂_i - θ_{0i})^2 > M_seq n * q_n * log(n / q_n)]` converges to `0` as `n → ∞`. -/
theorem thm_exp2 (h : IsGlobalLocalScalePrior a K M L)
    [IsProbabilityMeasure (localScaleMeasure a K L)]
    {η : ℝ} (hη0 : 0 < η) (hη : η < min a (1 / 2))
    {q ε M_seq : ℕ → ℝ} (hq_bounds : ∀ᶠ n in atTop, 0 < q n ∧ q n < n)
    (hq_tendsto : Tendsto (fun n ↦ q n / n) atTop (𝓝 0))
    {σ₀Sq : (n : ℕ) → Fin n → ℝ} (hσ_bound : ∃ σMaxSq > 0, ∀ n i, 0 < σ₀Sq n i ∧ σ₀Sq n i ≤ σMaxSq)
    (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hε_tendsto : Tendsto ε atTop (𝓝 0))
    {θMax : ℝ} (hθMax : 0 < θMax)
    (hM_tendsto : Tendsto M_seq atTop atTop) :
    let τ : ℕ → ℝ := fun n ↦ (q n / n) ^ ((1 / (2 * η)) * (1 + ε n)) * Real.log (n / q n)
    Tendsto (fun n ↦
      sSup {p : ℝ | ∃ θ₀ ∈ nearlyBlackSet n (q n), (∀ i, |θ₀ i| ≤ θMax) ∧
        p = ∑ i : Fin n,
          (gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq n i))).real
            {x | M_seq n * q n * Real.log (n / q n) <
              (globalLocalBayesEstimator (localScaleMeasure a K L) (expMeasure (1 / 2))
                (τ n) x - θ₀ i) ^ 2}})
      atTop (𝓝 0) := by
  intro τ
  have ha_pos : 0 < a := h.a_pos
  obtain ⟨C, hC_pos, hthm1⟩ :=
    thm_exp1_of_bounded h hη0 hη hq_bounds hq_tendsto hσ_bound hε_nn hε_tendsto hθMax
  have hτ_ev := eventually_tau_exp_bounds ha_pos hη0 hη hq_bounds hq_tendsto hε_nn hε_tendsto
  have hM_pos : ∀ᶠ n in atTop, 1 ≤ M_seq n :=
    (tendsto_atTop.mp hM_tendsto) 1
  have h_upper : ∀ᶠ n in atTop,
      sSup {p : ℝ | ∃ θ₀ ∈ nearlyBlackSet n (q n), (∀ i, |θ₀ i| ≤ θMax) ∧
        p = ∑ i : Fin n,
          (gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq n i))).real
            {x | M_seq n * q n * Real.log (n / q n) <
              (globalLocalBayesEstimator (localScaleMeasure a K L) (expMeasure (1 / 2))
                (τ n) x - θ₀ i) ^ 2}} ≤ C / M_seq n := by
    filter_upwards [hq_bounds, hτ_ev, hthm1, hM_pos] with
      n ⟨hq0, hqn⟩ ⟨hτ_mem, _, hlog_ge2, _⟩ hrisk_bd hMn
    have hlog_ge1 : 1 ≤ Real.log (n / q n) := by linarith
    have hτ_mem' : τ n ∈ Ioo (0 : ℝ) 1 := hτ_mem
    have hlog_pos : 0 < Real.log (n / q n) := zero_lt_one.trans_le hlog_ge1
    have hMn_pos : 0 < M_seq n := zero_lt_one.trans_le hMn
    let thresh : ℝ := M_seq n * q n * Real.log (n / q n)
    have hthresh_pos : 0 < thresh := mul_pos (mul_pos hMn_pos hq0) hlog_pos
    refine Real.sSup_le ?_ (div_nonneg hC_pos.le hMn_pos.le)
    rintro p ⟨θ₀, hθ₀, hθ_bd, rfl⟩
    have hmarkov : ∀ i : Fin n,
        (gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq n i))).real
          {x | thresh <
            (globalLocalBayesEstimator (localScaleMeasure a K L) (expMeasure (1 / 2))
              (τ n) x - θ₀ i) ^ 2} ≤
          coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
            (τ n) (θ₀ i) (σ₀Sq n i) / thresh := fun i ↦ by
      let μ := gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq n i))
      let f : ℝ → ℝ := fun x ↦
        (globalLocalBayesEstimator (localScaleMeasure a K L) (expMeasure (1 / 2))
          (τ n) x - θ₀ i) ^ 2
      have hsub : {x | thresh < f x} ⊆ {x | thresh ≤ f x} := fun x (hx : thresh < f x) ↦ le_of_lt hx
      have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        (integrable_bayesEstimator_sub_sq
          (πLam := localScaleMeasure a K L) (πSig := expMeasure (1 / 2))
          (IsGlobalLocalScalePrior.ae_pos_localScaleMeasure a K L)
          (ae_pos_expMeasure (1 / 2)) hτ_mem'.1 (θ₀ i) (σ₀Sq n i)) thresh
      rw [le_div_iff₀ hthresh_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hthresh_pos.le).trans hm
    calc ∑ i : Fin n,
          (gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq n i))).real
            {x | thresh <
              (globalLocalBayesEstimator (localScaleMeasure a K L) (expMeasure (1 / 2))
                (τ n) x - θ₀ i) ^ 2}
        ≤ ∑ i : Fin n, coordFrequentistRisk (localScaleMeasure a K L) (expMeasure (1 / 2))
            (τ n) (θ₀ i) (σ₀Sq n i) / thresh := Finset.sum_le_sum fun i _ ↦ hmarkov i
      _ = totalFrequentistRisk n (localScaleMeasure a K L) (expMeasure (1 / 2))
            (τ n) θ₀ (σ₀Sq n) / thresh := by
          rw [totalFrequentistRisk_def, Finset.sum_div]
      _ = (totalFrequentistRisk n (localScaleMeasure a K L) (expMeasure (1 / 2))
            (τ n) θ₀ (σ₀Sq n) / (q n * Real.log (n / q n))) / M_seq n := by
          dsimp only [thresh]; rw [div_div]; congr 1; ring
      _ ≤ C / M_seq n := div_le_div_of_nonneg_right (hrisk_bd θ₀ hθ₀ hθ_bd) hMn_pos.le
  have h_lower : ∀ᶠ n in atTop,
      0 ≤ sSup {p : ℝ | ∃ θ₀ ∈ nearlyBlackSet n (q n), (∀ i, |θ₀ i| ≤ θMax) ∧
        p = ∑ i : Fin n,
          (gaussianReal (θ₀ i) (Real.toNNReal (σ₀Sq n i))).real
            {x | M_seq n * q n * Real.log (n / q n) <
              (globalLocalBayesEstimator (localScaleMeasure a K L) (expMeasure (1 / 2))
                (τ n) x - θ₀ i) ^ 2}} := by
    filter_upwards with n
    refine Real.sSup_nonneg ?_
    rintro p ⟨θ₀, _, _, rfl⟩
    exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hlim_zero : Tendsto (fun n ↦ C / M_seq n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hM_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero h_lower h_upper

/-- Joint non-vacuity witness for `thm_exp1`, `thm_exp1_of_bounded`, and `thm_exp2`: the
horseshoe prior (`a = 1 / 2`, `K = π⁻¹`, `M = 1`, `L = horseshoeSlowlyVarying`) with
`η = 1 / 8`, `q n = 1`, `ε n = 0`, `σ₀Sq n i = 1`, `θMax = 1`, and `M_seq n = n + 1` satisfies
all standing hypotheses simultaneously. -/
theorem exponential_theorems_hypotheses_nonvacuous :
    let a : ℝ := 1 / 2
    let K : ℝ := Real.pi⁻¹
    let M : ℝ := 1
    let L : ℝ → ℝ := horseshoeSlowlyVarying
    let η : ℝ := 1 / 8
    let q : ℕ → ℝ := fun _ ↦ 1
    let ε : ℕ → ℝ := fun _ ↦ 0
    let σ₀Sq : (n : ℕ) → Fin n → ℝ := fun _ _ ↦ 1
    let θMax : ℝ := 1
    let M_seq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    IsGlobalLocalScalePrior a K M L ∧
    IsProbabilityMeasure (localScaleMeasure a K L) ∧
    0 < η ∧ η < min a (1 / 2) ∧
    (∀ᶠ n in atTop, 0 < q n ∧ q n < n) ∧
    Tendsto (fun n ↦ q n / n) atTop (𝓝 0) ∧
    (∃ σMaxSq > 0, ∀ n i, 0 < σ₀Sq n i ∧ σ₀Sq n i ≤ σMaxSq) ∧
    (∀ᶠ n in atTop, 0 ≤ ε n) ∧
    Tendsto ε atTop (𝓝 0) ∧
    0 < θMax ∧
    Tendsto M_seq atTop atTop := by
  refine ⟨isGlobalLocalScalePrior_horseshoe,
    isGlobalLocalScalePrior_horseshoe.isProbabilityMeasure_localScaleMeasure,
    by norm_num, by norm_num, ?_, ?_,
    ⟨1, zero_lt_one, fun _ _ ↦ ⟨zero_lt_one, le_rfl⟩⟩,
    Eventually.of_forall fun _ ↦ le_rfl, tendsto_const_nhds, zero_lt_one, ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact ⟨zero_lt_one, by exact_mod_cast hn⟩
  · exact tendsto_one_div_atTop_nhds_zero_nat
  · exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

end ExponentialMainTheorems

end Papers.arxiv_2607_29498
