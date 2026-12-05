module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Lei, Mohammad Jalali, Chin Wa Lau,
   Farzan Farnia, "On the Fragility of AI-Based Channel Decoders under Small Channel
   Perturbations", arXiv:2602.01582 (v1), https://arxiv.org/abs/2602.01582. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Dimension-Free Smoothness via Gaussian Smoothing

This module formalizes the randomized Gaussian smoothing of bounded decoder loss functions,
first- and second-order Stein identities for isotropic multivariate Gaussian perturbations, the
exact univariate standard normal expectation `\mathbb{E}[|Z^2 - 1|] = \sqrt{8/(\pi e)} < 1`,
and the resulting dimension-free Lipschitz gradient bound for the smoothed loss, all proved in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_01582.gaussianSmoothedLoss` — isotropic Gaussian-smoothed decoder loss
  `\tilde g(u) = \mathbb{E}_{V \sim \mathcal{N}(0, \nu^2 I_n)}[\ell(f(u + V), x^\star)]`.
* `Papers.arxiv_2602_01582.smoothedAdvLoss` — smoothed sample-wise adversarial loss
  `g(y, \delta) = \tilde g(y + \delta)`.
* `Papers.arxiv_2602_01582.smoothedAdvLoss_eq_integral` — explicit expectation form of
  `g(y, \delta)`.
* `Papers.arxiv_2602_01582.gaussianSmoothedLoss_mem_Icc` and
  `Papers.arxiv_2602_01582.smoothedAdvLoss_mem_Icc` — preservation of `[0, C]` loss bounds under
  Gaussian smoothing.
* `Papers.arxiv_2602_01582.differentiable_gaussianSmoothedLoss` and
  `Papers.arxiv_2602_01582.differentiable_gradient_gaussianSmoothedLoss` — first- and
  second-order Fréchet differentiability of `\tilde g`.
* `Papers.arxiv_2602_01582.stein_first_order_gradient` and
  `Papers.arxiv_2602_01582.stein_first_order_inner` — first-order Stein gradient identity.
* `Papers.arxiv_2602_01582.stein_second_order_inner` — second-order Stein Hessian quadratic form
  identity.
* `Papers.arxiv_2602_01582.integral_abs_sq_sub_one_gaussianReal` and
  `Papers.arxiv_2602_01582.integral_abs_sq_sub_one_gaussianReal_lt_one` — exact closed form
  `\mathbb{E}[|Z^2 - 1|] = \sqrt{8 / (\pi e)} < 1` for `Z \sim \mathcal{N}(0, 1)`.
* `Papers.arxiv_2602_01582.prop_smoothness`, `Papers.arxiv_2602_01582.prop_smoothness_nonneg`,
  `Papers.arxiv_2602_01582.prop_smoothness_explicit`, and
  `Papers.arxiv_2602_01582.smoothedAdvLoss_smooth` — dimension-free Lipschitz gradient smoothness
  of `\tilde g` and `g(y, \cdot)`.

## Source correspondence

* `main.tex`, Section 4, eq. (5) (,
  line 224): `gaussianSmoothedLoss`, `smoothedAdvLoss`, `smoothedAdvLoss_eq_integral`.
* `main.tex`, Section 4, Proposition 4.1:
  `prop_smoothness`, `prop_smoothness_nonneg`, `prop_smoothness_explicit`,
  `prop_smoothness_le_div_sq`, `smoothedAdvLoss_smooth`.
* `main.tex`, Appendix A.1:
  `stein_first_order_gradient`, `stein_first_order_inner`, `stein_second_order_inner`,
  `integral_abs_sq_sub_one_gaussianReal`, `integral_abs_sq_sub_one_gaussianReal_lt_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2602_01582

/-! ### Section 4: Gaussian-Smoothed Loss and Boundedness -/

/-- The Gaussian-smoothed decoder loss `\tilde g(u)` under isotropic Gaussian channel
perturbations `V \sim \mathcal{N}(0, \nu^2 I_n)`. -/
@[expose] def gaussianSmoothedLoss {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (ν : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ v, ℓ (f (u + v)) xStar
    ∂(ProbabilityTheory.multivariateGaussian 0 ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))

/-- Definitional unfolding of `gaussianSmoothedLoss` as a function of `u`. -/
theorem gaussianSmoothedLoss_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    gaussianSmoothedLoss f ℓ xStar ν = fun u ↦
      ∫ v, ℓ (f (u + v)) xStar
        ∂(ProbabilityTheory.multivariateGaussian 0 ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
  rfl

/-- Evaluation of `gaussianSmoothedLoss` at a vector `u`. -/
@[simp, grind =]
theorem gaussianSmoothedLoss_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (ν : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    gaussianSmoothedLoss f ℓ xStar ν u =
      ∫ v, ℓ (f (u + v)) xStar
        ∂(ProbabilityTheory.multivariateGaussian 0 ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
  rfl

/-- The smoothed sample-wise adversarial loss `g(y, \delta) = \tilde g(y + \delta)`. -/
@[expose] def smoothedAdvLoss {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (ν : ℝ)
    (y δ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gaussianSmoothedLoss f ℓ xStar ν (y + δ)

/-- Definitional unfolding of `smoothedAdvLoss`. -/
theorem smoothedAdvLoss_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    smoothedAdvLoss f ℓ xStar ν = fun y δ ↦ gaussianSmoothedLoss f ℓ xStar ν (y + δ) :=
  rfl

/-- Evaluation of `smoothedAdvLoss` at `(y, \delta)`. -/
@[simp, grind =]
theorem smoothedAdvLoss_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (ν : ℝ) (y δ : EuclideanSpace ℝ (Fin n)) :
    smoothedAdvLoss f ℓ xStar ν y δ = gaussianSmoothedLoss f ℓ xStar ν (y + δ) :=
  rfl

/-- Explicit expectation formula `g(y, \delta) = \mathbb{E}_V[\ell(f(y + V + \delta), x^\star)]`
for the smoothed sample-wise adversarial loss. -/
theorem smoothedAdvLoss_eq_integral {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (ν : ℝ) (y δ : EuclideanSpace ℝ (Fin n)) :
    smoothedAdvLoss f ℓ xStar ν y δ =
      ∫ v, ℓ (f (y + v + δ)) xStar
        ∂(ProbabilityTheory.multivariateGaussian 0 ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  simp only [smoothedAdvLoss_apply, gaussianSmoothedLoss_apply]
  congr 1 with v
  rw [add_right_comm]

/-- If the decoder loss takes values in `[0, C]`, so does `gaussianSmoothedLoss`. -/
theorem gaussianSmoothedLoss_mem_Icc {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gaussianSmoothedLoss f ℓ xStar ν u ∧ gaussianSmoothedLoss f ℓ xStar ν u ≤ C := by
  let μ := ProbabilityTheory.multivariateGaussian 0 ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hint : Integrable (fun v ↦ ℓ (f (u + v)) xStar) μ := by
    refine Integrable.of_bound (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      C (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hb (u + v)).1, hC], (hb (u + v)).2⟩
  refine ⟨integral_nonneg fun v ↦ (hb (u + v)).1, ?_⟩
  calc
    ∫ v, ℓ (f (u + v)) xStar ∂μ ≤ ∫ _ : EuclideanSpace ℝ (Fin n), C ∂μ :=
      integral_mono hint (integrable_const C) fun v ↦ (hb (u + v)).2
    _ = C := by simp [μ]

/-- If the decoder loss takes values in `[0, C]`, so does `smoothedAdvLoss`. -/
theorem smoothedAdvLoss_mem_Icc {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (y δ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ smoothedAdvLoss f ℓ xStar ν y δ ∧ smoothedAdvLoss f ℓ xStar ν y δ ≤ C :=
  gaussianSmoothedLoss_mem_Icc hC hm hb (y + δ)

/-! ### Private Density, Kernel, and Differentiation Helpers -/

private def isoCov (n : ℕ) (σSq : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  σSq • (1 : Matrix (Fin n) (Fin n) ℝ)

private lemma isoCov_posDef {n : ℕ} {σSq : ℝ} (hσ : 0 < σSq) : (isoCov n σSq).PosDef :=
  (Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hσ

private lemma isoCov_inv {n : ℕ} {σSq : ℝ} (hσ : 0 < σSq) :
    (isoCov n σSq)⁻¹ = σSq⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  apply Matrix.inv_eq_right_inv
  simp [isoCov, smul_smul, inv_mul_cancel₀ hσ.ne']

private lemma isoCov_det_pos {n : ℕ} {σSq : ℝ} (hσ : 0 < σSq) : 0 < (isoCov n σSq).det :=
  (isoCov_posDef hσ).det_pos

private def normConst (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)

private lemma normConst_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : 0 < S.det) :
    0 < normConst n S := by
  unfold normConst
  positivity

private lemma multivariateGaussianPDFReal_isoCov {n : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (m x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal m (isoCov n σSq) x =
      normConst n (isoCov n σSq) * Real.exp (-‖x - m‖ ^ 2 / (2 * σSq)) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, normConst]
  dsimp only
  congr 2
  rw [isoCov_inv hσ]
  have hlin : (σSq⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin (x - m) =
      σSq⁻¹ • (x - m) := by
    simp
  rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

private lemma integral_multivariateGaussian_isoCov_eq_shifted {n : ℕ} {ν : ℝ} (hν : 0 < ν)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → E) :
    ∫ v, g (u + v) ∂(ProbabilityTheory.multivariateGaussian 0 (isoCov n (ν ^ 2))) =
      ∫ w, (normConst n (isoCov n (ν ^ 2)) *
        Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2))) • g w := by
  have hS : (isoCov n (ν ^ 2)).PosDef := isoCov_posDef (sq_pos_of_pos hν)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 (isoCov n (ν ^ 2)))
      (Filter.Eventually.of_forall fun _ ↦
        TauCeti.Probability.multivariateGaussianPDF_lt_top 0 (isoCov n (ν ^ 2)) _)]
  have htrans := integral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (fun w ↦ (normConst n (isoCov n (ν ^ 2)) * Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2))) • g w) u
  rw [← htrans]
  congr 1
  funext v
  rw [TauCeti.Probability.toReal_multivariateGaussianPDF,
    multivariateGaussianPDFReal_isoCov (sq_pos_of_pos hν)]
  simp only [sub_zero, add_sub_cancel_left]

private lemma first_order_integral_eq {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) {ν : ℝ} (hν : 0 < ν)
    (u : EuclideanSpace ℝ (Fin n)) :
    (∫ w : EuclideanSpace ℝ (Fin n),
      (normConst n (isoCov n (ν ^ 2)) * ℓ (f w) xStar *
        Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 2)⁻¹) • (w - u)) =
    (ν ^ 2)⁻¹ • ∫ v, ℓ (f (u + v)) xStar • v
      ∂(ProbabilityTheory.multivariateGaussian 0 ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  have hrew : (∫ v, ℓ (f (u + v)) xStar • v
      ∂(ProbabilityTheory.multivariateGaussian 0 ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))) =
      ∫ v, (fun w ↦ ℓ (f w) xStar • (w - u)) (u + v)
        ∂(ProbabilityTheory.multivariateGaussian 0 (isoCov n (ν ^ 2))) := by
    congr 1
    funext v
    simp [add_sub_cancel_left]
  rw [hrew, integral_multivariateGaussian_isoCov_eq_shifted hν u
    (fun w ↦ ℓ (f w) xStar • (w - u)), ← integral_smul]
  congr 1
  funext w
  simp only [smul_smul]
  congr 1
  ring

private lemma gaussianSmoothedLoss_eq_integral_volume {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) {ν : ℝ} (hν : 0 < ν)
    (u : EuclideanSpace ℝ (Fin n)) :
    gaussianSmoothedLoss f ℓ xStar ν u =
      ∫ w : EuclideanSpace ℝ (Fin n),
        normConst n (isoCov n (ν ^ 2)) * ℓ (f w) xStar *
          Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) := by
  rw [gaussianSmoothedLoss_apply]
  change ∫ v, ℓ (f (u + v)) xStar
    ∂(ProbabilityTheory.multivariateGaussian 0 (isoCov n (ν ^ 2))) = _
  rw [integral_multivariateGaussian_isoCov_eq_shifted hν u (fun w ↦ ℓ (f w) xStar)]
  congr 1
  funext w
  rw [smul_eq_mul]
  ring

private lemma integrable_weighted_of_integrable_gaussian {n : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (u₀ : EuclideanSpace ℝ (Fin n)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin n) → E}
    (hg : Integrable g (ProbabilityTheory.multivariateGaussian u₀ (isoCov n σSq))) :
    Integrable (fun w ↦
      TauCeti.Probability.multivariateGaussianPDFReal u₀ (isoCov n σSq) w • g w) volume := by
  have hS : (isoCov n σSq).PosDef := isoCov_posDef hσ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS u₀,
    integrable_withDensity_iff_integrable_smul₀'
      (TauCeti.Probability.measurable_multivariateGaussianPDF u₀ (isoCov n σSq)).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦
        TauCeti.Probability.multivariateGaussianPDF_lt_top u₀ (isoCov n σSq) _)] at hg
  refine hg.congr (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [TauCeti.Probability.toReal_multivariateGaussianPDF]

private lemma integrable_quad_mul_gaussianPDFReal {n : ℕ} {ν : ℝ} (hν : 0 < ν)
    (u₀ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖w - u₀‖ ^ 2) *
        TauCeti.Probability.multivariateGaussianPDFReal u₀ (isoCov n (2 * ν ^ 2)) w) volume := by
  let μ₂ := ProbabilityTheory.multivariateGaussian u₀ (isoCov n (2 * ν ^ 2))
  have hmem : MemLp (fun w : EuclideanSpace ℝ (Fin n) ↦ w - u₀) 2 μ₂ :=
    (IsGaussian.memLp_two_id (μ := μ₂)).sub (memLp_const u₀)
  have hsq : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w - u₀‖ ^ 2) μ₂ :=
    hmem.integrable_norm_pow two_ne_zero
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ 1 + ‖w - u₀‖ ^ 2) μ₂ :=
    (integrable_const (1 : ℝ)).add hsq
  refine (integrable_weighted_of_integrable_gaussian (by positivity) u₀ hint).congr
    (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [smul_eq_mul, mul_comm]

private lemma exp_neg_norm_sq_sub_le_ball {n : ℕ} {ν : ℝ} (hν : 0 < ν)
    {u₀ u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Metric.ball u₀ 1)
    (w : EuclideanSpace ℝ (Fin n)) :
    Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) ≤
      Real.exp (1 / (2 * ν ^ 2)) * Real.exp (-‖w - u₀‖ ^ 2 / (4 * ν ^ 2)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hdist : ‖u - u₀‖ ≤ 1 := (Metric.mem_ball.mp hu).le
  have htri : ‖w - u₀‖ ≤ ‖w - u‖ + 1 := by
    calc
      ‖w - u₀‖ = ‖(w - u) + (u - u₀)‖ := by congr 1; abel
      _ ≤ ‖w - u‖ + ‖u - u₀‖ := norm_add_le _ _
      _ ≤ ‖w - u‖ + 1 := by gcongr
  have hsq1 : ‖w - u₀‖ ^ 2 ≤ (‖w - u‖ + 1) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq : ‖w - u₀‖ ^ 2 ≤ 2 * ‖w - u‖ ^ 2 + 2 := by
    nlinarith [sq_nonneg (‖w - u‖ - 1), hsq1]
  have hrew1 : -‖w - u‖ ^ 2 / (2 * ν ^ 2) = (-2 * ‖w - u‖ ^ 2) / (4 * ν ^ 2) := by
    field_simp [hν.ne']
    ring
  have hrew2 : 1 / (2 * ν ^ 2) + -‖w - u₀‖ ^ 2 / (4 * ν ^ 2) =
      (2 - ‖w - u₀‖ ^ 2) / (4 * ν ^ 2) := by
    field_simp [hν.ne']
    ring
  rw [hrew1, hrew2]
  exact div_le_div_of_nonneg_right (by linarith [hsq]) (by positivity)

private lemma norm_sub_le_quad {n : ℕ} {u₀ u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.ball u₀ 1) (w : EuclideanSpace ℝ (Fin n)) :
    ‖w - u‖ ≤ 2 * (1 + ‖w - u₀‖ ^ 2) := by
  have hdist : ‖u₀ - u‖ ≤ 1 := by
    rw [norm_sub_rev]
    exact (Metric.mem_ball.mp hu).le
  have htri : ‖w - u‖ ≤ ‖w - u₀‖ + 1 := by
    calc
      ‖w - u‖ = ‖(w - u₀) + (u₀ - u)‖ := by congr 1; abel
      _ ≤ ‖w - u₀‖ + ‖u₀ - u‖ := norm_add_le _ _
      _ ≤ ‖w - u₀‖ + 1 := by gcongr
  nlinarith [sq_nonneg (‖w - u₀‖ - 1)]

private lemma norm_sub_sq_le_quad {n : ℕ} {u₀ u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.ball u₀ 1) (w : EuclideanSpace ℝ (Fin n)) :
    ‖w - u‖ ^ 2 ≤ 2 * (1 + ‖w - u₀‖ ^ 2) := by
  have hdist : ‖u₀ - u‖ ≤ 1 := by
    rw [norm_sub_rev]
    exact (Metric.mem_ball.mp hu).le
  have htri : ‖w - u‖ ≤ ‖w - u₀‖ + 1 := by
    calc
      ‖w - u‖ = ‖(w - u₀) + (u₀ - u)‖ := by congr 1; abel
      _ ≤ ‖w - u₀‖ + ‖u₀ - u‖ := norm_add_le _ _
      _ ≤ ‖w - u₀‖ + 1 := by gcongr
  have hsq1 : ‖w - u‖ ^ 2 ≤ (‖w - u₀‖ + 1) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖w - u₀‖ - 1), hsq1]

private lemma hasFDerivAt_const_sub_id {n : ℕ} (w u : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ w - x)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) u := by
  rw [hasFDerivAt_iff_tendsto]
  have hzero : ∀ x' : EuclideanSpace ℝ (Fin n),
      ‖x' - u‖⁻¹ * ‖(w - x') - (w - u) - (-ContinuousLinearMap.id ℝ _) (x' - u)‖ = 0 := by
    intro x'
    have h : (w - x') - (w - u) - (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (x' - u) =
        0 := by
      simp only [neg_apply, ContinuousLinearMap.id_apply]
      abel
    rw [h, norm_zero, mul_zero]
  simp_rw [hzero]
  exact tendsto_const_nhds

private lemma hasFDerivAt_const_add_id {n : ℕ} (y δ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun d : EuclideanSpace ℝ (Fin n) ↦ y + d)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) δ := by
  rw [hasFDerivAt_iff_tendsto]
  have hzero : ∀ d' : EuclideanSpace ℝ (Fin n),
      ‖d' - δ‖⁻¹ *
        ‖(y + d') - (y + δ) - (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (d' - δ)‖ =
      0 := by
    intro d'
    have h : (y + d') - (y + δ) - (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (d' - δ) =
        0 := by
      simp only [ContinuousLinearMap.id_apply]
      abel
    rw [h, norm_zero, mul_zero]
  simp_rw [hzero]
  exact tendsto_const_nhds

private lemma hasFDerivAt_exp_neg_norm_sq_sub {n : ℕ} {ν : ℝ} (hν : 0 < ν)
    (w u : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖w - x‖ ^ 2 / (2 * ν ^ 2)))
      ((Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 2)⁻¹) • innerSL ℝ (w - u)) u := by
  let hsub := (((hasFDerivAt_const (𝕜 := ℝ) w u).sub (hasFDerivAt_id (𝕜 := ℝ) u)).congr_fderiv
    (zero_sub _)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  let hnorm := hsub.norm_sq
  have hquot : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ -‖w - x‖ ^ 2 / (2 * ν ^ 2))
      ((ν ^ 2)⁻¹ • innerSL ℝ (w - u)) u := by
    convert hnorm.const_mul (-(2 * ν ^ 2)⁻¹) using 1
    · funext x
      dsimp only [Pi.sub_apply, id_eq]
      ring
    · ext a
      simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_neg_right, smul_eq_mul,
        Pi.sub_apply, id_eq]
      field_simp [hν.ne']
      ring
  convert hquot.exp using 1
  ext a
  simp [mul_assoc]

private lemma hasFDerivAt_first_integrand_vec {n : ℕ} {ν : ℝ} (hν : 0 < ν)
    (w u : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (Real.exp (-‖w - x‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 2)⁻¹) • (w - x))
      ((Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 4)⁻¹) •
        ((innerSL ℝ (w - u)).smulRight (w - u) -
          ν ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) u := by
  have h1 := (hasFDerivAt_exp_neg_norm_sq_sub hν w u).mul_const (ν ^ 2)⁻¹
  have h2 := hasFDerivAt_const_sub_id w u
  refine (h1.smul h2).congr_fderiv (ContinuousLinearMap.ext fun b ↦ ?_)
  have hs1 : Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 2)⁻¹ =
      (Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 4)⁻¹) * ν ^ 2 := by
    field_simp [hν.ne']
  have hs2 :
      (ν ^ 2)⁻¹ * (Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 4)⁻¹ * ν ^ 2) * ⟪w - u, b⟫ =
        (Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 4)⁻¹) * ⟪w - u, b⟫ := by
    field_simp [hν.ne']
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sub_apply, smul_eq_mul, smul_smul]
  rw [hs1, hs2]
  module

/-! ### Appendix A.1: Differentiability and Stein Identities -/

/- The Gaussian-smoothed loss `\tilde g` has a Bochner-integral first-order Fréchet derivative
at every point `u₀` when `\nu > 0` and `\ell(f(\cdot), x^\star)` is measurable and bounded in
`[0, C]`. -/
private lemma hasFDerivAt_gaussianSmoothedLoss {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (u₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (gaussianSmoothedLoss f ℓ xStar ν)
      (∫ w : EuclideanSpace ℝ (Fin n),
        (normConst n (isoCov n (ν ^ 2)) * ℓ (f w) xStar *
          Real.exp (-‖w - u₀‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 2)⁻¹) • innerSL ℝ (w - u₀)) u₀ ∧
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
      (normConst n (isoCov n (ν ^ 2)) * ℓ (f w) xStar *
        Real.exp (-‖w - u₀‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 2)⁻¹) • innerSL ℝ (w - u₀)) volume := by
  let c₁ := normConst n (isoCov n (ν ^ 2))
  let S₂ := isoCov n (2 * ν ^ 2)
  let c₂ := normConst n S₂
  have hc₁ : 0 < c₁ := normConst_pos (isoCov_det_pos (sq_pos_of_pos hν))
  have hc₂ : 0 < c₂ := normConst_pos (isoCov_det_pos (by positivity))
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u w ↦ c₁ * ℓ (f w) xStar * Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2))
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun u w ↦ (c₁ * ℓ (f w) xStar * Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 2)⁻¹) •
      innerSL ℝ (w - u)
  let K : ℝ := 2 * (c₁ * C * (ν ^ 2)⁻¹ * Real.exp (1 / (2 * ν ^ 2)) * c₂⁻¹)
  let bound : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w ↦ K * ((1 + ‖w - u₀‖ ^ 2) * TauCeti.Probability.multivariateGaussianPDFReal u₀ S₂ w)
  have hF_meas : ∀ u, AEStronglyMeasurable (F u) volume := fun u ↦
    ((measurable_const.mul hm).mul (by fun_prop : Continuous fun w ↦
      Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2))).measurable).aestronglyMeasurable
  have hF_int : Integrable (F u₀) volume := by
    have hint_μ : Integrable (fun w ↦ ℓ (f w) xStar)
        (ProbabilityTheory.multivariateGaussian u₀ (isoCov n (ν ^ 2))) := by
      refine Integrable.of_bound hm.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hb w).1, hC], (hb w).2⟩
    refine (integrable_weighted_of_integrable_gaussian (sq_pos_of_pos hν) u₀ hint_μ).congr
      (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [F, c₁]
    rw [multivariateGaussianPDFReal_isoCov (sq_pos_of_pos hν), smul_eq_mul]
    ring
  have hF'_meas : AEStronglyMeasurable (F' u₀) volume := by
    have hs : AEStronglyMeasurable (fun w ↦
        c₁ * ℓ (f w) xStar * Real.exp (-‖w - u₀‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 2)⁻¹) volume :=
      (((measurable_const.mul hm).mul (by fun_prop : Continuous fun w ↦
        Real.exp (-‖w - u₀‖ ^ 2 / (2 * ν ^ 2))).measurable).mul
        measurable_const).aestronglyMeasurable
    have hg : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ (w - u₀)) :=
      (innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)
    exact hs.smul hg.aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_quad_mul_gaussianPDFReal hν u₀).const_mul K
  have h_bound : ∀ᵐ w ∂volume, ∀ u ∈ Metric.ball u₀ 1, ‖F' u w‖ ≤ bound w := by
    refine Filter.Eventually.of_forall fun w u hu ↦ ?_
    have hexp := exp_neg_norm_sq_sub_le_ball hν hu w
    have hnorm := norm_sub_le_quad hu w
    have hpdf : Real.exp (-‖w - u₀‖ ^ 2 / (4 * ν ^ 2)) =
        c₂⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal u₀ S₂ w := by
      rw [multivariateGaussianPDFReal_isoCov (by positivity)]
      have h4 : 2 * (2 * ν ^ 2) = 4 * ν ^ 2 := by ring
      rw [h4, ← mul_assoc, inv_mul_cancel₀ hc₂.ne', one_mul]
    have hcoeff : 0 ≤ c₁ * ℓ (f w) xStar * Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 2)⁻¹ :=
      by positivity [hc₁.le, (hb w).1]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff, _root_.innerSL_apply_norm]
    calc
      (c₁ * ℓ (f w) xStar * Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 2)⁻¹) * ‖w - u‖
          ≤ (c₁ * C * (Real.exp (1 / (2 * ν ^ 2)) *
              Real.exp (-‖w - u₀‖ ^ 2 / (4 * ν ^ 2))) * (ν ^ 2)⁻¹) *
              (2 * (1 + ‖w - u₀‖ ^ 2)) := by
            gcongr
            exact (hb w).2
      _ = bound w := by
            rw [hpdf]
            dsimp only [bound, K]
            ring
  have h_diff : ∀ᵐ w ∂volume, ∀ u ∈ Metric.ball u₀ 1, HasFDerivAt (F · w) (F' u w) u := by
    refine Filter.Eventually.of_forall fun w u _ ↦ ?_
    have hd := (hasFDerivAt_exp_neg_norm_sq_sub hν w u).const_mul (c₁ * ℓ (f w) xStar)
    convert hd using 1
    ext a
    simp [F', mul_assoc]
  have hF'_int : Integrable (F' u₀) volume :=
    hbound_int.mono' hF'_meas
      (h_bound.mono fun w hw ↦ hw u₀ (Metric.mem_ball_self zero_lt_one))
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds u₀ zero_lt_one) (Filter.Eventually.of_forall hF_meas) hF_int
    hF'_meas h_bound hbound_int h_diff
  have heq : gaussianSmoothedLoss f ℓ xStar ν = fun u ↦ ∫ w, F u w :=
    funext fun u ↦ gaussianSmoothedLoss_eq_integral_volume f ℓ xStar hν u
  rw [heq]
  exact ⟨hderiv, hF'_int⟩

/-- The Gaussian-smoothed loss `\tilde g` is everywhere Fréchet differentiable for `\nu > 0`
when `\ell(f(\cdot), x^\star)` is measurable and bounded in `[0, C]`. -/
theorem differentiable_gaussianSmoothedLoss {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C) :
    Differentiable ℝ (gaussianSmoothedLoss f ℓ xStar ν) :=
  fun u ↦ (hasFDerivAt_gaussianSmoothedLoss hν hC hm hb u).1.differentiableAt

/-- For any fixed `y`, the smoothed adversarial loss `\delta \mapsto g(y, \delta)` is everywhere
Fréchet differentiable. -/
theorem differentiable_smoothedAdvLoss {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (y : EuclideanSpace ℝ (Fin n)) :
    Differentiable ℝ (fun δ ↦ smoothedAdvLoss f ℓ xStar ν y δ) := by
  have hshift : Differentiable ℝ (fun δ : EuclideanSpace ℝ (Fin n) ↦ y + δ) :=
    (differentiable_const y).add differentiable_id
  exact (differentiable_gaussianSmoothedLoss hν hC hm hb).comp hshift

/-- First-order Stein identity (vector form):
`\nabla \tilde g(u) = \nu^{-2} \mathbb{E}_V[\ell(f(u + V), x^\star) V]`. -/
theorem stein_first_order_gradient {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (u : EuclideanSpace ℝ (Fin n)) :
    gradient (gaussianSmoothedLoss f ℓ xStar ν) u =
      (ν ^ 2)⁻¹ • ∫ v, ℓ (f (u + v)) xStar • v
        ∂(ProbabilityTheory.multivariateGaussian 0 ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  let c₁ := normConst n (isoCov n (ν ^ 2))
  let F₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ (c₁ * ℓ (f w) xStar * Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 2)⁻¹) • (w - u)
  have hint_μ : Integrable (fun w ↦ ((ν ^ 2)⁻¹ * ℓ (f w) xStar) • (w - u))
      (ProbabilityTheory.multivariateGaussian u (isoCov n (ν ^ 2))) := by
    let μ := ProbabilityTheory.multivariateGaussian u (isoCov n (ν ^ 2))
    have hmem : MemLp (fun w : EuclideanSpace ℝ (Fin n) ↦ w - u) 1 μ :=
      ((IsGaussian.memLp_two_id (μ := μ)).sub (memLp_const u)).mono_exponent one_le_two
    have hint_sub : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ w - u) μ :=
      memLp_one_iff_integrable.mp hmem
    have hsm : AEStronglyMeasurable (fun w ↦ ((ν ^ 2)⁻¹ * ℓ (f w) xStar) • (w - u)) μ :=
      (measurable_const.mul hm).aestronglyMeasurable.smul hint_sub.aestronglyMeasurable
    refine hint_sub.norm.const_mul ((ν ^ 2)⁻¹ * C) |>.mono' hsm
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity [(hb w).1])]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb w).2 (by positivity))
      (norm_nonneg _)
  have hF₁_int : Integrable F₁ volume := by
    refine (integrable_weighted_of_integrable_gaussian (sq_pos_of_pos hν) u hint_μ).congr
      (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [F₁, c₁]
    rw [multivariateGaussianPDFReal_isoCov (sq_pos_of_pos hν), smul_smul]
    congr 1
    ring
  obtain ⟨hderiv, hF'_int⟩ := hasFDerivAt_gaussianSmoothedLoss hν hC hm hb u
  have hgrad : gradient (gaussianSmoothedLoss f ℓ xStar ν) u = ∫ w, F₁ w := by
    have hdual : HasGradientAt (gaussianSmoothedLoss f ℓ xStar ν) (∫ w, F₁ w) u := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hderiv using 1
      ext a
      rw [ContinuousLinearMap.integral_apply hF'_int a, InnerProductSpace.toDual_apply_apply,
        real_inner_comm a _, ← integral_inner hF₁_int a]
      congr 1
      funext w
      simp only [F₁, inner_smul_right, smul_apply, smul_eq_mul, innerSL_apply_apply]
      rw [real_inner_comm (w - u) a]
    exact hdual.gradient
  rw [hgrad]
  exact first_order_integral_eq f ℓ xStar hν u

/-- First-order Stein identity (inner-product form):
`\langle \nabla \tilde g(u), a \rangle =
\nu^{-2} \mathbb{E}_V[\ell(f(u + V), x^\star) \langle V, a \rangle]`. -/
theorem stein_first_order_inner {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (u a : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient (gaussianSmoothedLoss f ℓ xStar ν) u, a⟫ =
      (ν ^ 2)⁻¹ * ∫ v, ℓ (f (u + v)) xStar * ⟪v, a⟫
        ∂(ProbabilityTheory.multivariateGaussian 0 ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  let μ := ProbabilityTheory.multivariateGaussian 0 (isoCov n (ν ^ 2))
  have hint : Integrable (fun v ↦ ℓ (f (u + v)) xStar • v) μ := by
    have hmem : MemLp (fun v : EuclideanSpace ℝ (Fin n) ↦ v) 1 μ :=
      (IsGaussian.memLp_two_id (μ := μ)).mono_exponent one_le_two
    have hint_id : Integrable (fun v : EuclideanSpace ℝ (Fin n) ↦ v) μ :=
      memLp_one_iff_integrable.mp hmem
    have hsm : AEStronglyMeasurable (fun v ↦ ℓ (f (u + v)) xStar • v) μ :=
      (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable.smul
        hint_id.aestronglyMeasurable
    refine hint_id.norm.const_mul C |>.mono' hsm (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb (u + v)).1]
    exact mul_le_mul_of_nonneg_right (hb (u + v)).2 (norm_nonneg _)
  rw [stein_first_order_gradient hν hC hm hb u, real_inner_smul_left]
  change (ν ^ 2)⁻¹ * ⟪∫ v, ℓ (f (u + v)) xStar • v ∂μ, a⟫ =
    (ν ^ 2)⁻¹ * ∫ v, ℓ (f (u + v)) xStar * ⟪v, a⟫ ∂μ
  rw [real_inner_comm a _, ← integral_inner hint a]
  congr 2
  funext v
  rw [real_inner_smul_right, real_inner_comm a v]

/- Helper establishing Fréchet differentiability of `gradient \tilde g` together with the
Bochner-integral formula for its derivative. -/
private lemma hasFDerivAt_gradient_gaussianSmoothedLoss {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (u₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (gradient (gaussianSmoothedLoss f ℓ xStar ν))
      (∫ w : EuclideanSpace ℝ (Fin n),
        (normConst n (isoCov n (ν ^ 2)) * ℓ (f w) xStar *
          Real.exp (-‖w - u₀‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 4)⁻¹) •
          ((innerSL ℝ (w - u₀)).smulRight (w - u₀) -
            ν ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) u₀ ∧
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
      (normConst n (isoCov n (ν ^ 2)) * ℓ (f w) xStar *
        Real.exp (-‖w - u₀‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 4)⁻¹) •
        ((innerSL ℝ (w - u₀)).smulRight (w - u₀) -
          ν ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) volume := by
  let c₁ := normConst n (isoCov n (ν ^ 2))
  let S₂ := isoCov n (2 * ν ^ 2)
  let c₂ := normConst n S₂
  have hc₁ : 0 < c₁ := normConst_pos (isoCov_det_pos (sq_pos_of_pos hν))
  have hc₂ : 0 < c₂ := normConst_pos (isoCov_det_pos (by positivity))
  let F₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun u w ↦ (c₁ * ℓ (f w) xStar * Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 2)⁻¹) • (w - u)
  let F₁' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun u w ↦ (c₁ * ℓ (f w) xStar * Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 4)⁻¹) •
      ((innerSL ℝ (w - u)).smulRight (w - u) -
        ν ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
  let K : ℝ := (2 + ν ^ 2) * (c₁ * C * (ν ^ 4)⁻¹ * Real.exp (1 / (2 * ν ^ 2)) * c₂⁻¹)
  let bound : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w ↦ K * ((1 + ‖w - u₀‖ ^ 2) * TauCeti.Probability.multivariateGaussianPDFReal u₀ S₂ w)
  have hF₁_meas : ∀ u, AEStronglyMeasurable (F₁ u) volume := fun u ↦ by
    have hs : AEStronglyMeasurable (fun w ↦
        c₁ * ℓ (f w) xStar * Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 2)⁻¹) volume :=
      (((measurable_const.mul hm).mul (by fun_prop : Continuous fun w ↦
        Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2))).measurable).mul
        measurable_const).aestronglyMeasurable
    have hdiff_c : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ w - u) :=
      continuous_id.sub continuous_const
    exact hs.smul hdiff_c.aestronglyMeasurable
  have hF₁_int : Integrable (F₁ u₀) volume := by
    let μ := ProbabilityTheory.multivariateGaussian u₀ (isoCov n (ν ^ 2))
    have hint_μ : Integrable (fun w ↦ ((ν ^ 2)⁻¹ * ℓ (f w) xStar) • (w - u₀)) μ := by
      have hmem : MemLp (fun w : EuclideanSpace ℝ (Fin n) ↦ w - u₀) 1 μ :=
        ((IsGaussian.memLp_two_id (μ := μ)).sub (memLp_const u₀)).mono_exponent one_le_two
      have hint_sub : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ w - u₀) μ :=
        memLp_one_iff_integrable.mp hmem
      have hsm : AEStronglyMeasurable (fun w ↦ ((ν ^ 2)⁻¹ * ℓ (f w) xStar) • (w - u₀)) μ :=
        (measurable_const.mul hm).aestronglyMeasurable.smul hint_sub.aestronglyMeasurable
      refine hint_sub.norm.const_mul ((ν ^ 2)⁻¹ * C) |>.mono' hsm
        (Filter.Eventually.of_forall fun w ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity [(hb w).1])]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb w).2 (by positivity))
        (norm_nonneg _)
    refine (integrable_weighted_of_integrable_gaussian (sq_pos_of_pos hν) u₀ hint_μ).congr
      (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [F₁, c₁]
    rw [multivariateGaussianPDFReal_isoCov (sq_pos_of_pos hν), smul_smul]
    congr 1
    ring
  have hF₁'_meas : AEStronglyMeasurable (F₁' u₀) volume := by
    have hs : AEStronglyMeasurable (fun w ↦
        c₁ * ℓ (f w) xStar * Real.exp (-‖w - u₀‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 4)⁻¹) volume :=
      (((measurable_const.mul hm).mul (by fun_prop : Continuous fun w ↦
        Real.exp (-‖w - u₀‖ ^ 2 / (2 * ν ^ 2))).measurable).mul
        measurable_const).aestronglyMeasurable
    have hsmul : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ (innerSL ℝ z).smulRight z) :=
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).isBoundedBilinearMap.continuous.comp
        ((innerSL ℝ).continuous.prodMk continuous_id)
    have hg : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦
        (innerSL ℝ (w - u₀)).smulRight (w - u₀) -
          ν ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) :=
      (hsmul.comp (continuous_id.sub continuous_const)).sub continuous_const
    exact hs.smul hg.aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_quad_mul_gaussianPDFReal hν u₀).const_mul K
  have h_bound : ∀ᵐ w ∂volume, ∀ u ∈ Metric.ball u₀ 1, ‖F₁' u w‖ ≤ bound w := by
    refine Filter.Eventually.of_forall fun w u hu ↦ ?_
    have hexp := exp_neg_norm_sq_sub_le_ball hν hu w
    have hsq := norm_sub_sq_le_quad hu w
    have hpdf : Real.exp (-‖w - u₀‖ ^ 2 / (4 * ν ^ 2)) =
        c₂⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal u₀ S₂ w := by
      rw [multivariateGaussianPDFReal_isoCov (by positivity)]
      have h4 : 2 * (2 * ν ^ 2) = 4 * ν ^ 2 := by ring
      rw [h4, ← mul_assoc, inv_mul_cancel₀ hc₂.ne', one_mul]
    have hcoeff : 0 ≤ c₁ * ℓ (f w) xStar * Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 4)⁻¹ :=
      by positivity [hc₁.le, (hb w).1]
    have hop : ‖(innerSL ℝ (w - u)).smulRight (w - u) -
        ν ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤
        ‖w - u‖ ^ 2 + ν ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        smul_apply, ContinuousLinearMap.id_apply]
      calc
        ‖⟪w - u, b⟫ • (w - u) - ν ^ 2 • b‖
            ≤ ‖⟪w - u, b⟫ • (w - u)‖ + ‖ν ^ 2 • b‖ := norm_sub_le _ _
        _ = |⟪w - u, b⟫| * ‖w - u‖ + ν ^ 2 * ‖b‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (sq_pos_of_pos hν)]
        _ ≤ (‖w - u‖ * ‖b‖) * ‖w - u‖ + ν ^ 2 * ‖b‖ := by
            gcongr
            exact abs_real_inner_le_norm (w - u) b
        _ = (‖w - u‖ ^ 2 + ν ^ 2) * ‖b‖ := by ring
    have hquad_comb : ‖w - u‖ ^ 2 + ν ^ 2 ≤ (2 + ν ^ 2) * (1 + ‖w - u₀‖ ^ 2) := by
      nlinarith [norm_nonneg (w - u₀)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
    calc
      (c₁ * ℓ (f w) xStar * Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 4)⁻¹) *
          ‖(innerSL ℝ (w - u)).smulRight (w - u) -
            ν ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖
          ≤ (c₁ * C * (Real.exp (1 / (2 * ν ^ 2)) *
              Real.exp (-‖w - u₀‖ ^ 2 / (4 * ν ^ 2))) * (ν ^ 4)⁻¹) *
              ((2 + ν ^ 2) * (1 + ‖w - u₀‖ ^ 2)) := by
            gcongr
            · exact (hb w).2
            · exact hop.trans hquad_comb
      _ = bound w := by
            rw [hpdf]
            dsimp only [bound, K]
            ring
  have h_diff : ∀ᵐ w ∂volume, ∀ u ∈ Metric.ball u₀ 1, HasFDerivAt (F₁ · w) (F₁' u w) u := by
    refine Filter.Eventually.of_forall fun w u _ ↦ ?_
    have hd := (hasFDerivAt_first_integrand_vec hν w u).const_smul (c₁ * ℓ (f w) xStar)
    convert hd using 1
    · funext x
      dsimp only [F₁, Pi.smul_apply]
      rw [smul_smul]
      congr 1
      ring
    · refine ContinuousLinearMap.ext fun b ↦ ?_
      dsimp only [F₁']
      rw [smul_apply, smul_apply, smul_apply, smul_smul]
      congr 1
      ring
  have hF₁'_int : Integrable (F₁' u₀) volume :=
    hbound_int.mono' hF₁'_meas
      (h_bound.mono fun w hw ↦ hw u₀ (Metric.mem_ball_self zero_lt_one))
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds u₀ zero_lt_one) (Filter.Eventually.of_forall hF₁_meas) hF₁_int
    hF₁'_meas h_bound hbound_int h_diff
  have hgrad_eq : gradient (gaussianSmoothedLoss f ℓ xStar ν) = fun u ↦ ∫ w, F₁ u w := by
    funext u
    rw [stein_first_order_gradient hν hC hm hb u, ← first_order_integral_eq f ℓ xStar hν u]
  rw [hgrad_eq]
  exact ⟨hderiv, hF₁'_int⟩

/-- The gradient `\nabla \tilde g` of the Gaussian-smoothed loss is everywhere Fréchet
differentiable for `\nu > 0`. -/
theorem differentiable_gradient_gaussianSmoothedLoss {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C) :
    Differentiable ℝ (gradient (gaussianSmoothedLoss f ℓ xStar ν)) :=
  fun u ↦ (hasFDerivAt_gradient_gaussianSmoothedLoss hν hC hm hb u).1.differentiableAt

/-- Second-order Stein identity (Hessian quadratic form):
`\langle a, \nabla^2 \tilde g(u) b \rangle = \nu^{-4} \mathbb{E}_V[\ell(f(u + V), x^\star)`
`(\langle a, V \rangle \langle b, V \rangle - \nu^2 \langle a, b \rangle)]`. -/
theorem stein_second_order_inner {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (u a b : EuclideanSpace ℝ (Fin n)) :
    ⟪a, fderiv ℝ (gradient (gaussianSmoothedLoss f ℓ xStar ν)) u b⟫ =
      (ν ^ 4)⁻¹ * ∫ v, ℓ (f (u + v)) xStar * (⟪a, v⟫ * ⟪b, v⟫ - ν ^ 2 * ⟪a, b⟫)
        ∂(ProbabilityTheory.multivariateGaussian 0 ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  let c₁ := normConst n (isoCov n (ν ^ 2))
  let F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ (c₁ * ℓ (f w) xStar * Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 4)⁻¹) •
      (⟪w - u, b⟫ • (w - u) - ν ^ 2 • b)
  have hint_μ : Integrable (fun w ↦
      ((ν ^ 4)⁻¹ * ℓ (f w) xStar) • (⟪w - u, b⟫ • (w - u) - ν ^ 2 • b))
      (ProbabilityTheory.multivariateGaussian u (isoCov n (ν ^ 2))) := by
    let μ := ProbabilityTheory.multivariateGaussian u (isoCov n (ν ^ 2))
    have hmem2 : MemLp (fun w : EuclideanSpace ℝ (Fin n) ↦ w - u) 2 μ :=
      (IsGaussian.memLp_two_id (μ := μ)).sub (memLp_const u)
    have hsq : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w - u‖ ^ 2) μ :=
      hmem2.integrable_norm_pow two_ne_zero
    have hint_dom : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
        ((ν ^ 4)⁻¹ * C) * (‖w - u‖ ^ 2 * ‖b‖ + ν ^ 2 * ‖b‖)) μ :=
      ((hsq.mul_const ‖b‖).add (integrable_const (ν ^ 2 * ‖b‖))).const_mul ((ν ^ 4)⁻¹ * C)
    have hsm : AEStronglyMeasurable (fun w ↦
        ((ν ^ 4)⁻¹ * ℓ (f w) xStar) • (⟪w - u, b⟫ • (w - u) - ν ^ 2 • b)) μ := by
      have hc : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦
          ⟪w - u, b⟫ • (w - u) - ν ^ 2 • b) := by
        fun_prop
      exact (measurable_const.mul hm).aestronglyMeasurable.smul hc.aestronglyMeasurable
    refine hint_dom.mono' hsm (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity [(hb w).1])]
    have hvec : ‖⟪w - u, b⟫ • (w - u) - ν ^ 2 • b‖ ≤ ‖w - u‖ ^ 2 * ‖b‖ + ν ^ 2 * ‖b‖ := by
      calc
        ‖⟪w - u, b⟫ • (w - u) - ν ^ 2 • b‖
            ≤ ‖⟪w - u, b⟫ • (w - u)‖ + ‖ν ^ 2 • b‖ := norm_sub_le _ _
        _ = |⟪w - u, b⟫| * ‖w - u‖ + ν ^ 2 * ‖b‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (sq_pos_of_pos hν)]
        _ ≤ (‖w - u‖ * ‖b‖) * ‖w - u‖ + ν ^ 2 * ‖b‖ := by
            gcongr
            exact abs_real_inner_le_norm (w - u) b
        _ = ‖w - u‖ ^ 2 * ‖b‖ + ν ^ 2 * ‖b‖ := by ring
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb w).2 (by positivity)) hvec (norm_nonneg _)
      (by positivity)
  have hF₂_int : Integrable F₂ volume := by
    refine (integrable_weighted_of_integrable_gaussian (sq_pos_of_pos hν) u hint_μ).congr
      (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [F₂, c₁]
    rw [multivariateGaussianPDFReal_isoCov (sq_pos_of_pos hν), smul_smul]
    congr 1
    ring
  obtain ⟨hderiv, hF₁'_int⟩ := hasFDerivAt_gradient_gaussianSmoothedLoss hν hC hm hb u
  have hF₂_eq : (fun w ↦
      ((c₁ * ℓ (f w) xStar * Real.exp (-‖w - u‖ ^ 2 / (2 * ν ^ 2)) * (ν ^ 4)⁻¹) •
        ((innerSL ℝ (w - u)).smulRight (w - u) -
          ν ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) b) = F₂ := by
    funext w
    dsimp only [F₂]
    rfl
  rw [hderiv.fderiv, ContinuousLinearMap.integral_apply hF₁'_int b, hF₂_eq,
    ← integral_inner hF₂_int a]
  have hrew : (∫ v, ℓ (f (u + v)) xStar * (⟪a, v⟫ * ⟪b, v⟫ - ν ^ 2 * ⟪a, b⟫)
      ∂(ProbabilityTheory.multivariateGaussian 0 ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))) =
      ∫ v, (fun w ↦ ℓ (f w) xStar * (⟪a, w - u⟫ * ⟪b, w - u⟫ - ν ^ 2 * ⟪a, b⟫)) (u + v)
        ∂(ProbabilityTheory.multivariateGaussian 0 (isoCov n (ν ^ 2))) := by
    congr 1
    funext v
    simp [add_sub_cancel_left]
  rw [hrew, integral_multivariateGaussian_isoCov_eq_shifted hν u
    (fun w ↦ ℓ (f w) xStar * (⟪a, w - u⟫ * ⟪b, w - u⟫ - ν ^ 2 * ⟪a, b⟫)),
    ← integral_const_mul]
  congr 1
  funext w
  simp only [F₂, c₁, smul_eq_mul, inner_smul_right, inner_sub_right, inner_sub_left]
  rw [real_inner_comm w b, real_inner_comm u b]
  ring

/-! ### Exact 1D Standard Normal Expectation `𝔼[|Z² - 1|] = √(8 / (π e)) < 1` -/

/-- Exact closed-form evaluation
`\mathbb{E}_{Z \sim \mathcal{N}(0, 1)}[|Z^2 - 1|] = \sqrt{8 / (\pi e)}`. -/
theorem integral_abs_sq_sub_one_gaussianReal :
    ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1) =
      Real.sqrt (8 / (Real.pi * Real.exp 1)) := by
  let γ := ProbabilityTheory.gaussianReal 0 1
  have hsq_int : Integrable (fun z : ℝ ↦ z ^ 2) γ := by
    simpa using (memLp_id_gaussianReal' (μ := 0) (v := 1) 2
      ENNReal.ofNat_ne_top).integrable_norm_pow two_ne_zero
  have hsub_int : Integrable (fun z : ℝ ↦ z ^ 2 - 1) γ :=
    hsq_int.sub (integrable_const (1 : ℝ))
  have habs_int : Integrable (fun z : ℝ ↦ |z ^ 2 - 1|) γ := hsub_int.abs
  have hzero : ∫ z : ℝ, (z ^ 2 - 1) ∂γ = 0 := by
    rw [integral_sub hsq_int (integrable_const (1 : ℝ)),
      TauCeti.Probability.integral_sq_gaussianReal 0 1]
    simp [γ]
  have hpoint : ∀ z : ℝ, |z ^ 2 - 1| - (z ^ 2 - 1) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun t : ℝ ↦ 2 * (1 - t ^ 2)) z := by
    intro z
    by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hz]
      obtain ⟨hz1, hz2⟩ := Set.mem_Icc.mp hz
      have hle : z ^ 2 - 1 ≤ 0 := by nlinarith
      rw [abs_of_nonpos hle]
      ring
    · rw [Set.indicator_of_notMem hz]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
      have hge : 0 ≤ z ^ 2 - 1 := by
        rcases hz with hlt | hgt <;> nlinarith
      rw [abs_of_nonneg hge, sub_self]
  have hstep1 : ∫ z : ℝ, |z ^ 2 - 1| ∂γ =
      ∫ z : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun t : ℝ ↦ 2 * (1 - t ^ 2)) z ∂γ := by
    have hdiff : ∫ z : ℝ, (|z ^ 2 - 1| - (z ^ 2 - 1)) ∂γ = ∫ z : ℝ, |z ^ 2 - 1| ∂γ := by
      rw [integral_sub habs_int hsub_int, hzero, sub_zero]
    rw [← hdiff]
    exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
  have hftc : ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) * Real.exp (-z ^ 2 / 2) = 2 * Real.exp (-1 / 2) := by
    have hderiv : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t ^ 2 / 2))
          ((1 - z ^ 2) * Real.exp (-z ^ 2 / 2)) z := by
      intro z _
      have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-z) z := by
        convert ((hasDerivAt_pow 2 z).neg.div_const 2) using 1
        ring
      have h2 := (hasDerivAt_id z).mul h1.exp
      exact h2.congr_deriv (by simp only [id_eq, one_mul]; ring)
    have hint : IntervalIntegrable (fun z : ℝ ↦ (1 - z ^ 2) * Real.exp (-z ^ 2 / 2))
        volume (-1) 1 :=
      (by fun_prop : Continuous fun z : ℝ ↦ (1 - z ^ 2) * Real.exp (-z ^ 2 / 2)).intervalIntegrable
        (-1) 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
    ring
  have hval : ∫ z : ℝ, |z ^ 2 - 1| ∂γ = 4 * Real.exp (-1 / 2) / Real.sqrt (2 * Real.pi) := by
    rw [hstep1]
    dsimp only [γ]
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hcongr : ∫ z : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 z •
        (Set.Icc (-1 : ℝ) 1).indicator (fun t : ℝ ↦ 2 * (1 - t ^ 2)) z =
        ∫ z : ℝ, (Set.Icc (-1 : ℝ) 1).indicator
          (fun t : ℝ ↦ (2 / Real.sqrt (2 * Real.pi)) *
            ((1 - t ^ 2) * Real.exp (-t ^ 2 / 2))) z := by
      congr 1 with z
      by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, smul_eq_mul,
          ProbabilityTheory.gaussianPDFReal_def]
        simp only [sub_zero, NNReal.coe_one, mul_one]
        ring
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, smul_zero]
    rw [hcongr, integral_indicator measurableSet_Icc,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul, hftc]
    ring
  rw [hval]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hlhs_nonneg : 0 ≤ 4 * Real.exp (-1 / 2) / Real.sqrt (2 * Real.pi) := by positivity
  have hrhs_nonneg : 0 ≤ 8 / (Real.pi * Real.exp 1) := by positivity
  symm
  rw [Real.sqrt_eq_iff_eq_sq hrhs_nonneg hlhs_nonneg, div_pow, Real.sq_sqrt (by positivity),
    mul_pow, ← Real.exp_nat_mul]
  have hexp : Real.exp ((2 : ℕ) * (-1 / 2 : ℝ)) = (Real.exp 1)⁻¹ := by
    have : (2 : ℕ) * (-1 / 2 : ℝ) = -1 := by norm_num
    rw [this, Real.exp_neg]
  rw [hexp]
  field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne']
  norm_num

/-- Strict upper bound `\mathbb{E}_{Z \sim \mathcal{N}(0, 1)}[|Z^2 - 1|] < 1`. -/
theorem integral_abs_sq_sub_one_gaussianReal_lt_one :
    ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1) < 1 := by
  rw [integral_abs_sq_sub_one_gaussianReal, Real.sqrt_lt' one_pos, one_pow,
    div_lt_one (by positivity)]
  nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9]

/-! ### Section 4, Proposition 4.1: Dimension-Free Smoothness via Gaussian Smoothing -/

private lemma fderiv_gradient_isSymmetric {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (u : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (gradient (gaussianSmoothedLoss f ℓ xStar ν)) u).IsSymmetric := by
  intro a b
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm b _,
    stein_second_order_inner hν hC hm hb u b a,
    stein_second_order_inner hν hC hm hb u a b]
  congr 2
  funext v
  rw [real_inner_comm b a, mul_comm ⟪b, v⟫ ⟪a, v⟫]

private lemma fderiv_gradient_opNorm_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (gradient (gaussianSmoothedLoss f ℓ xStar ν)) u‖ ≤
      (C / ν ^ 2) * ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1) := by
  let T := fderiv ℝ (gradient (gaussianSmoothedLoss f ℓ xStar ν)) u
  let β₀ := (C / ν ^ 2) * ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1)
  have hβ₀ : 0 ≤ β₀ :=
    mul_nonneg (div_nonneg hC (sq_nonneg ν)) (integral_nonneg fun z ↦ abs_nonneg _)
  have hunit : ∀ a : EuclideanSpace ℝ (Fin n), ‖a‖ = 1 → |⟪T a, a⟫| ≤ β₀ := by
    intro a ha
    have hS : (isoCov n (ν ^ 2)).PosDef := isoCov_posDef (sq_pos_of_pos hν)
    let μ := ProbabilityTheory.multivariateGaussian 0 (isoCov n (ν ^ 2))
    let vNN : ℝ≥0 := ⟨ν ^ 2, sq_nonneg ν⟩
    have hmap1 : μ.map (fun v ↦ ⟪a, v⟫) = ProbabilityTheory.gaussianReal 0 vNN := by
      have hm1 := TauCeti.Probability.map_inner_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin n)) a hS.posSemidef
      have hlin : (isoCov n (ν ^ 2)).toEuclideanLin a = ν ^ 2 • a := by simp [isoCov]
      have hquad : (⟪a, (isoCov n (ν ^ 2)).toEuclideanLin a⟫).toNNReal = vNN := by
        rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq, ha]
        norm_num
        exact Real.toNNReal_of_nonneg (sq_nonneg ν)
      simpa only [inner_zero_right, hquad] using hm1
    have hmap2 : (ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ ↦ ν * z) =
        ProbabilityTheory.gaussianReal 0 vNN := by
      have hm2 := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 ν
      have hnn : NNReal.mk (ν ^ 2) (sq_nonneg ν) * 1 = vNN := by
        rw [mul_one]
        rfl
      simpa only [zero_add, mul_zero, hnn] using hm2
    have habs_int_z :
        Integrable (fun z : ℝ ↦ |z ^ 2 - 1|) (ProbabilityTheory.gaussianReal 0 1) := by
      have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
        simpa using (memLp_id_gaussianReal' (μ := 0) (v := 1) 2
          ENNReal.ofNat_ne_top).integrable_norm_pow two_ne_zero
      exact (hsq.sub (integrable_const (1 : ℝ))).abs
    have habs_int_w : Integrable (fun w : ℝ ↦ |w ^ 2 - ν ^ 2|)
        (ProbabilityTheory.gaussianReal 0 vNN) := by
      rw [← hmap2]
      refine (integrable_map_measure (by fun_prop) (by fun_prop)).mpr ?_
      refine (habs_int_z.const_mul (ν ^ 2)).congr (Filter.Eventually.of_forall fun z ↦ ?_)
      have hrew : (ν * z) ^ 2 - ν ^ 2 = ν ^ 2 * (z ^ 2 - 1) := by ring
      rw [Function.comp_apply, hrew, abs_mul, abs_of_pos (sq_pos_of_pos hν)]
    have habs_int_v : Integrable (fun v ↦ |⟪a, v⟫ ^ 2 - ν ^ 2|) μ := by
      refine (integrable_map_measure (μ := μ) (f := fun v ↦ ⟪a, v⟫)
        (g := fun w : ℝ ↦ |w ^ 2 - ν ^ 2|) (by fun_prop) (by fun_prop)).mp ?_
      rwa [hmap1]
    have h1d : ∫ v, |⟪a, v⟫ ^ 2 - ν ^ 2| ∂μ =
        ν ^ 2 * ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1) := by
      have h1 : ∫ v, |⟪a, v⟫ ^ 2 - ν ^ 2| ∂μ =
          ∫ w : ℝ, |w ^ 2 - ν ^ 2| ∂(ProbabilityTheory.gaussianReal 0 vNN) := by
        rw [← hmap1, integral_map (by fun_prop) (by fun_prop)]
      have h2 : ∫ w : ℝ, |w ^ 2 - ν ^ 2| ∂(ProbabilityTheory.gaussianReal 0 vNN) =
          ∫ z : ℝ, |(ν * z) ^ 2 - ν ^ 2| ∂(ProbabilityTheory.gaussianReal 0 1) := by
        rw [← hmap2, integral_map (by fun_prop) (by fun_prop)]
      rw [h1, h2, ← integral_const_mul]
      congr 1 with z
      have hrew : (ν * z) ^ 2 - ν ^ 2 = ν ^ 2 * (z ^ 2 - 1) := by ring
      rw [hrew, abs_mul, abs_of_pos (sq_pos_of_pos hν)]
    have hinner : ⟪T a, a⟫ =
        (ν ^ 4)⁻¹ * ∫ v, ℓ (f (u + v)) xStar * (⟪a, v⟫ ^ 2 - ν ^ 2) ∂μ := by
      rw [real_inner_comm, stein_second_order_inner hν hC hm hb u a a]
      congr 2
      funext v
      rw [real_inner_self_eq_norm_sq, ha]
      ring
    have hint_prod : Integrable (fun v ↦ ℓ (f (u + v)) xStar * (⟪a, v⟫ ^ 2 - ν ^ 2)) μ := by
      have hm_v : AEStronglyMeasurable
          (fun v ↦ ℓ (f (u + v)) xStar * (⟪a, v⟫ ^ 2 - ν ^ 2)) μ :=
        ((hm.comp (measurable_const.add measurable_id)).mul (by fun_prop)).aestronglyMeasurable
      refine (habs_int_v.const_mul C).mono' hm_v (Filter.Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb (u + v)).1]
      exact mul_le_mul_of_nonneg_right (hb (u + v)).2 (abs_nonneg _)
    rw [hinner, abs_mul, abs_of_pos (by positivity)]
    calc
      (ν ^ 4)⁻¹ * |∫ v, ℓ (f (u + v)) xStar * (⟪a, v⟫ ^ 2 - ν ^ 2) ∂μ|
          ≤ (ν ^ 4)⁻¹ * ∫ v, |ℓ (f (u + v)) xStar * (⟪a, v⟫ ^ 2 - ν ^ 2)| ∂μ := by
            gcongr
            exact abs_integral_le_integral_abs
      _ ≤ (ν ^ 4)⁻¹ * ∫ v, C * |⟪a, v⟫ ^ 2 - ν ^ 2| ∂μ :=
            mul_le_mul_of_nonneg_left
              (integral_mono hint_prod.abs (habs_int_v.const_mul C) fun v ↦ by
                rw [abs_mul, abs_of_nonneg (hb (u + v)).1]
                exact mul_le_mul_of_nonneg_right (hb (u + v)).2 (abs_nonneg _))
              (by positivity)
      _ = (ν ^ 4)⁻¹ * (C * (ν ^ 2 *
            ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1))) := by
            rw [integral_const_mul, h1d]
      _ = β₀ := by
            dsimp only [β₀]
            field_simp [hν.ne']
  change ‖T‖ ≤ β₀
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T
    (fderiv_gradient_isSymmetric hν hC hm hb u)]
  refine ciSup_le fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx, hβ₀]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let a : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
    have ha : ‖a‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
    have hray : |T.rayleighQuotient x| = |⟪T a, a⟫| := by
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        RCLike.re_to_real]
      have hinner_a : ⟪T a, a⟫ = ⟪T x, x⟫ / ‖x‖ ^ 2 := by
        simp only [a, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        field_simp [hx_pos.ne']
      rw [hinner_a]
    rw [hray]
    exact hunit a ha

/-- Dimension-free smoothness of the Gaussian-smoothed loss (nonnegative-bound form): for
`\nu > 0` and `0 \le \ell(f(u), x^\star) \le C` with `C \ge 0`, the Gaussian-smoothed loss
`\tilde g` is differentiable and has a Lipschitz-continuous gradient with a dimension-free
constant `\beta \le (C / \nu^2) \mathbb{E}[|Z^2 - 1|] \le C / \nu^2`. -/
theorem prop_smoothness_nonneg {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C) :
    Differentiable ℝ (gaussianSmoothedLoss f ℓ xStar ν) ∧
      ∃ β : ℝ, 0 ≤ β ∧
        β ≤ (C / ν ^ 2) * ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1) ∧
        β ≤ C / ν ^ 2 ∧
        ∀ u u' : EuclideanSpace ℝ (Fin n),
          ‖gradient (gaussianSmoothedLoss f ℓ xStar ν) u -
            gradient (gaussianSmoothedLoss f ℓ xStar ν) u'‖ ≤ β * ‖u - u'‖ := by
  let β := (C / ν ^ 2) * ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1)
  have hβ_nonneg : 0 ≤ β :=
    mul_nonneg (div_nonneg hC (sq_nonneg ν)) (integral_nonneg fun z ↦ abs_nonneg _)
  have hβ_le : β ≤ C / ν ^ 2 := by
    have hlt := integral_abs_sq_sub_one_gaussianReal_lt_one
    calc
      (C / ν ^ 2) * ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1)
          ≤ (C / ν ^ 2) * 1 := mul_le_mul_of_nonneg_left hlt.le (div_nonneg hC (sq_nonneg ν))
      _ = C / ν ^ 2 := mul_one _
  have hdiff_grad := differentiable_gradient_gaussianSmoothedLoss hν hC hm hb
  refine ⟨differentiable_gaussianSmoothedLoss hν hC hm hb, β, hβ_nonneg, le_rfl, hβ_le, ?_⟩
  intro u u'
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hdiff_grad x) (fun x _ ↦ fderiv_gradient_opNorm_le hν hC hm hb x)
    (Set.mem_univ u') (Set.mem_univ u)
  simpa only [norm_sub_rev] using hmvt

/-- Dimension-free smoothness via Gaussian smoothing: for `\nu > 0` and
`0 \le \ell(f(u), x^\star) \le C` with `C > 0`, the Gaussian-smoothed loss `\tilde g` is
differentiable and has a Lipschitz-continuous gradient with a dimension-free constant
`\beta \le (C / \nu^2) \mathbb{E}[|Z^2 - 1|] < C / \nu^2`. -/
theorem prop_smoothness {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 < C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C) :
    Differentiable ℝ (gaussianSmoothedLoss f ℓ xStar ν) ∧
      ∃ β : ℝ, 0 ≤ β ∧
        β ≤ (C / ν ^ 2) * ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1) ∧
        β < C / ν ^ 2 ∧
        ∀ u u' : EuclideanSpace ℝ (Fin n),
          ‖gradient (gaussianSmoothedLoss f ℓ xStar ν) u -
            gradient (gaussianSmoothedLoss f ℓ xStar ν) u'‖ ≤ β * ‖u - u'‖ := by
  obtain ⟨hdiff, β, hβ0, hβ1, _, hlip⟩ := prop_smoothness_nonneg hν hC.le hm hb
  have hlt : β < C / ν ^ 2 := by
    calc
      β ≤ (C / ν ^ 2) * ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1) := hβ1
      _ < (C / ν ^ 2) * 1 := mul_lt_mul_of_pos_left integral_abs_sq_sub_one_gaussianReal_lt_one
          (div_pos hC (sq_pos_of_pos hν))
      _ = C / ν ^ 2 := mul_one _
  exact ⟨hdiff, β, hβ0, hβ1, hlt, hlip⟩

/-- Explicit-constant form of dimension-free smoothness with
`\beta = (C / \nu^2) \mathbb{E}_{Z \sim \mathcal{N}(0, 1)}[|Z^2 - 1|]`. -/
theorem prop_smoothness_explicit {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (u u' : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (gaussianSmoothedLoss f ℓ xStar ν) u -
      gradient (gaussianSmoothedLoss f ℓ xStar ν) u'‖ ≤
      ((C / ν ^ 2) * ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1)) *
        ‖u - u'‖ := by
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ differentiable_gradient_gaussianSmoothedLoss hν hC hm hb x)
    (fun x _ ↦ fderiv_gradient_opNorm_le hν hC hm hb x)
    (Set.mem_univ u') (Set.mem_univ u)
  simpa only [norm_sub_rev] using hmvt

/-- Direct `(C / \nu^2)` Lipschitz gradient bound for `\tilde g`. -/
theorem prop_smoothness_le_div_sq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (u u' : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (gaussianSmoothedLoss f ℓ xStar ν) u -
      gradient (gaussianSmoothedLoss f ℓ xStar ν) u'‖ ≤
      (C / ν ^ 2) * ‖u - u'‖ := by
  obtain ⟨_, β, _, _, hβ_le, hlip⟩ := prop_smoothness_nonneg hν hC hm hb
  exact (hlip u u').trans (mul_le_mul_of_nonneg_right hβ_le (norm_nonneg _))

private lemma gradient_smoothedAdvLoss {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (y δ : EuclideanSpace ℝ (Fin n)) :
    gradient (fun d ↦ smoothedAdvLoss f ℓ xStar ν y d) δ =
      gradient (gaussianSmoothedLoss f ℓ xStar ν) (y + δ) := by
  have hg := (differentiable_gaussianSmoothedLoss hν hC hm hb (y + δ)).hasGradientAt
  have hs := hasFDerivAt_const_add_id y δ
  have hcomp : HasGradientAt (fun d ↦ smoothedAdvLoss f ℓ xStar ν y d)
      (gradient (gaussianSmoothedLoss f ℓ xStar ν) (y + δ)) δ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hg.hasFDerivAt.comp δ hs).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact hcomp.gradient

/-- Dimension-free smoothness of the smoothed sample-wise adversarial objective
`\delta \mapsto g(y, \delta)` for any fixed received vector `y \in \mathbb{R}^n`. -/
theorem smoothedAdvLoss_smooth {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 < C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (y : EuclideanSpace ℝ (Fin n)) :
    Differentiable ℝ (fun δ ↦ smoothedAdvLoss f ℓ xStar ν y δ) ∧
      ∃ β : ℝ, 0 ≤ β ∧
        β ≤ (C / ν ^ 2) * ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1) ∧
        β < C / ν ^ 2 ∧
        ∀ δ δ' : EuclideanSpace ℝ (Fin n),
          ‖gradient (fun d ↦ smoothedAdvLoss f ℓ xStar ν y d) δ -
            gradient (fun d ↦ smoothedAdvLoss f ℓ xStar ν y d) δ'‖ ≤ β * ‖δ - δ'‖ := by
  obtain ⟨_, β, hβ0, hβ1, hβ2, hlip⟩ := prop_smoothness hν hC hm hb
  refine ⟨differentiable_smoothedAdvLoss hν hC.le hm hb y, β, hβ0, hβ1, hβ2, fun δ δ' ↦ ?_⟩
  rw [gradient_smoothedAdvLoss hν hC.le hm hb y δ, gradient_smoothedAdvLoss hν hC.le hm hb y δ']
  simpa only [add_sub_add_left_eq_sub] using hlip (y + δ) (y + δ')

/-- Explicit-constant form of smoothness for `\delta \mapsto g(y, \delta)`. -/
theorem smoothedAdvLoss_smooth_explicit {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ν C : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hm : Measurable (fun u ↦ ℓ (f u) xStar))
    (hb : ∀ u, 0 ≤ ℓ (f u) xStar ∧ ℓ (f u) xStar ≤ C)
    (y δ δ' : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (fun d ↦ smoothedAdvLoss f ℓ xStar ν y d) δ -
      gradient (fun d ↦ smoothedAdvLoss f ℓ xStar ν y d) δ'‖ ≤
      ((C / ν ^ 2) * ∫ z : ℝ, |z ^ 2 - 1| ∂(ProbabilityTheory.gaussianReal 0 1)) *
        ‖δ - δ'‖ := by
  rw [gradient_smoothedAdvLoss hν hC hm hb y δ, gradient_smoothedAdvLoss hν hC hm hb y δ']
  simpa only [add_sub_add_left_eq_sub] using prop_smoothness_explicit hν hC hm hb (y + δ) (y + δ')

end Papers.arxiv_2602_01582
