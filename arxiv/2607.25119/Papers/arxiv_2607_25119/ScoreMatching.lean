module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshed Gal, Eldad Haber, Uri Ascher,
   "Score-Based Stabilization for Time-Dependent Problems", arXiv:2607.25119 (v1),
   https://arxiv.org/abs/2607.25119v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2607_25119.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Isotropic Gaussian Conditional Score, Tweedie Identity, and Denoising Score Matching

Probabilistic score-matching foundations for `arXiv:2607.25119v1` under standard Lean axioms.
This module formalizes the isotropic Gaussian perturbation kernel on `EuclideanSpace ℝ (Fin d)`,
its closed-form conditional score `∇_{x̃} log p(x̃ | x) = -(σ²)⁻¹ • (x̃ - x)`, Tweedie's
posterior-mean identity `𝔼[x | x̂] = x̂ + σ² • ∇_{x̂} log p_σ(x̂)` for arbitrary nonzero finite
measures with integrable first moment, the posterior-expectation representation of the smoothed
score, the exact equivalence between the conditional-score denoising score matching (DSM)
objective weighted by `λ(σ) = σ²` and the explicit variance-rescaled training objective, and the
conditional-score `L²` orthogonality decomposition showing that `∇_{x̂} log p_σ(x̂)` is the unique
global minimizer of the conditional-score risk.

## Main declarations

* `Papers.arxiv_2607_25119.gaussianCondDensity`,
  `Papers.arxiv_2607_25119.hasFDerivAt_gaussianCondDensity`,
  `Papers.arxiv_2607_25119.logDensityScore_gaussianCondDensity`,
  `Papers.arxiv_2607_25119.logDensityScore_gaussianCondDensity_add`:
  isotropic Gaussian transition density and exact conditional score formulas.
* `Papers.arxiv_2607_25119.smoothedDensity`, `Papers.arxiv_2607_25119.posteriorMean`,
  `Papers.arxiv_2607_25119.smoothedDensity_pos`,
  `Papers.arxiv_2607_25119.posteriorMean_eq_add_smul_score`,
  `Papers.arxiv_2607_25119.posteriorMean_eq_varianceScoreUpdate`,
  `Papers.arxiv_2607_25119.posteriorExpectedCondScore_eq_smoothedScore`:
  marginal smoothed density, Tweedie's posterior-mean identity, and posterior conditional-score
  representation of the smoothed score on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2607_25119.dsmIntegrand_eq_explicit`, `Papers.arxiv_2607_25119.dsmLoss`,
  `Papers.arxiv_2607_25119.dsmExplicitLoss`,
  `Papers.arxiv_2607_25119.integrable_dsmIntegrand_iff`,
  `Papers.arxiv_2607_25119.dsmLoss_eq_dsmExplicitLoss`:
  pointwise, integrability, and integrated equivalence of the implicit and explicit DSM objectives.
* `Papers.arxiv_2607_25119.dsmCondRisk`,
  `Papers.arxiv_2607_25119.dsmCondRisk_eq_add_norm_sub_smoothedScore_sq`,
  `Papers.arxiv_2607_25119.dsmCondRisk_smoothedScore_le`,
  `Papers.arxiv_2607_25119.dsmCondRisk_eq_min_iff`:
  conditional-score `L²` Pythagorean decomposition and unique global optimality of the
  noise-smoothed score `∇_{x̂} log p_σ(x̂)`.

## Source correspondence

Read against `main.tex` (`arXiv:2607.25119v1`):

* `\label{eq:noise_model}`, `\label{eq:score_update}`:
  `gaussianCondDensity`, `smoothedDensity`, `posteriorMean`, `posteriorMean_eq_add_smul_score`,
  `posteriorMean_eq_varianceScoreUpdate`.
* `\label{eq:dsm_loss}`, `\label{eq:dsm_loss_explicit}`:
  `logDensityScore_gaussianCondDensity`, `logDensityScore_gaussianCondDensity_add`,
  `posteriorExpectedCondScore_eq_smoothedScore`, `dsmIntegrand_eq_explicit`, `dsmLoss`,
  `dsmExplicitLoss`, `integrable_dsmIntegrand_iff`, `dsmLoss_eq_dsmExplicitLoss`, `dsmCondRisk`,
  `dsmCondRisk_eq_add_norm_sub_smoothedScore_sq`, `dsmCondRisk_smoothedScore_le`,
  `dsmCondRisk_eq_min_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_25119

open Filter MeasureTheory Metric Set Topology
open scoped Gradient RealInnerProductSpace

section GaussianTweedieAndDSM

/-- Isotropic Gaussian conditional density `(2 π σ²)^(-d/2) exp(-‖x̃ - x‖² / (2 σ²))` on
`EuclideanSpace ℝ (Fin d)` for perturbations `x̃ = x + ε` with `ε ~ N(0, σ² I)`. -/
def gaussianCondDensity (d : ℕ) (σ : ℝ) (x x_tilde : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖x_tilde - x‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional formula for `gaussianCondDensity`. -/
theorem gaussianCondDensity_def (d : ℕ) (σ : ℝ) (x x_tilde : EuclideanSpace ℝ (Fin d)) :
    gaussianCondDensity d σ x x_tilde =
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x_tilde - x‖ ^ 2 / (2 * σ ^ 2)) := by rfl

/-- Strict positivity of `gaussianCondDensity` for `σ ≠ 0`. -/
theorem gaussianCondDensity_pos (d : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (x x_tilde : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianCondDensity d σ x x_tilde := by
  have hbase : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  exact mul_pos (Real.rpow_pos_of_pos hbase _) (Real.exp_pos _)

/-- Uniform upper bound `gaussianCondDensity d σ x x_tilde ≤ (2 π σ²)^(-d/2)` for `σ ≠ 0`. -/
theorem gaussianCondDensity_le_normConst (d : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (x x_tilde : EuclideanSpace ℝ (Fin d)) :
    gaussianCondDensity d σ x x_tilde ≤ (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by
  have hbase : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hexp : Real.exp (-‖x_tilde - x‖ ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  calc
    gaussianCondDensity d σ x x_tilde
      ≤ (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hbase.le _)
    _ = (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := mul_one _

private lemma hasFDerivAt_gaussianExponent (d : ℕ) (σ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ -‖z - x‖ ^ 2 / (2 * σ ^ 2))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (-(σ ^ 2)⁻¹ • (y - x))) y := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
    (hasFDerivAt_id y).sub_const x
  have hnsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z - x‖ ^ 2)
      (2 • (innerSL ℝ (y - x)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) y :=
    hsub.norm_sq
  have hscaled := hnsq.const_mul (-(2 * σ ^ 2)⁻¹)
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ -(2 * σ ^ 2)⁻¹ * ‖z - x‖ ^ 2) =
      fun z ↦ -‖z - x‖ ^ 2 / (2 * σ ^ 2) := by
    ext z
    ring
  rw [hfun] at hscaled
  refine hscaled.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.comp_id, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  by_cases h0 : σ = 0
  · simp [h0]
  · field_simp [h0]

/-- Fréchet derivative of `gaussianCondDensity d σ x` with respect to the perturbed state. -/
theorem hasFDerivAt_gaussianCondDensity (d : ℕ) (σ : ℝ)
    (x x_tilde : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gaussianCondDensity d σ x)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((-(σ ^ 2)⁻¹ * gaussianCondDensity d σ x x_tilde) • (x_tilde - x))) x_tilde := by
  let c : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  have hexp : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖z - x‖ ^ 2 / (2 * σ ^ 2)))
      (Real.exp (-‖x_tilde - x‖ ^ 2 / (2 * σ ^ 2)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (-(σ ^ 2)⁻¹ • (x_tilde - x))) x_tilde :=
    (hasFDerivAt_gaussianExponent d σ x x_tilde).exp
  have hmul : HasFDerivAt (gaussianCondDensity d σ x)
      (c • (Real.exp (-‖x_tilde - x‖ ^ 2 / (2 * σ ^ 2)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (-(σ ^ 2)⁻¹ • (x_tilde - x)))) x_tilde := hexp.const_mul c
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gaussianCondDensity_def, smul_apply, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul, c]
  ring

/-- Analytical conditional score `∇_{x̃} log p(x̃ | x) = -(σ²)⁻¹ • (x̃ - x)` of the isotropic
Gaussian perturbation kernel. -/
theorem logDensityScore_gaussianCondDensity (d : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (x x_tilde : EuclideanSpace ℝ (Fin d)) :
    logDensityScore (gaussianCondDensity d σ x) x_tilde = -(σ ^ 2)⁻¹ • (x_tilde - x) := by
  have hpos : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hlog_eq : (fun z ↦ Real.log (gaussianCondDensity d σ x z)) =
      fun z ↦ Real.log ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)) +
        (-‖z - x‖ ^ 2 / (2 * σ ^ 2)) := by
    ext z
    rw [gaussianCondDensity_def, Real.log_mul (Real.rpow_pos_of_pos hpos _).ne'
      (Real.exp_ne_zero _), Real.log_exp]
  rw [logDensityScore_apply, hlog_eq]
  have hf := (hasFDerivAt_gaussianExponent d σ x x_tilde).const_add
    (Real.log ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)))
  exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient

/-- Perturbation-form conditional score `∇_{x̃} log p(x + ε | x) = -(σ²)⁻¹ • ε`. -/
theorem logDensityScore_gaussianCondDensity_add (d : ℕ) {σ : ℝ} (hσ : σ ≠ 0)
    (x ε : EuclideanSpace ℝ (Fin d)) :
    logDensityScore (gaussianCondDensity d σ x) (x + ε) = -(σ ^ 2)⁻¹ • ε := by
  rw [logDensityScore_gaussianCondDensity d hσ x (x + ε), add_sub_cancel_left]

/-- Marginal noise-smoothed density `p_σ(x̂) = ∫ p_σ(x̂ | x) dμ(x)` induced by a state distribution
`μ` and isotropic Gaussian noise of standard deviation `σ`. -/
def smoothedDensity {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x_hat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, gaussianCondDensity d σ x x_hat ∂μ

/-- Definitional formula for `smoothedDensity`. -/
theorem smoothedDensity_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x_hat : EuclideanSpace ℝ (Fin d)) :
    smoothedDensity μ σ x_hat = ∫ x, gaussianCondDensity d σ x x_hat ∂μ := by rfl

/-- Posterior mean `𝔼[x | x̂] = p_σ(x̂)⁻¹ • ∫ p_σ(x̂ | x) • x dμ(x)` of the clean admissible state
`x` given Gaussian-perturbed state `x̂`. -/
def posteriorMean {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x_hat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (smoothedDensity μ σ x_hat)⁻¹ • ∫ x, gaussianCondDensity d σ x x_hat • x ∂μ

/-- Definitional formula for `posteriorMean`. -/
theorem posteriorMean_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x_hat : EuclideanSpace ℝ (Fin d)) :
    posteriorMean μ σ x_hat =
      (smoothedDensity μ σ x_hat)⁻¹ • ∫ x, gaussianCondDensity d σ x x_hat • x ∂μ := by rfl

private lemma continuous_gaussianCondDensity_fst (d : ℕ) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ gaussianCondDensity d σ x y) := by
  unfold gaussianCondDensity
  fun_prop

private lemma integrable_gaussianCondDensity {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {σ : ℝ} (hσ : σ ≠ 0)
    (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ gaussianCondDensity d σ x y) μ := by
  refine Integrable.of_bound (continuous_gaussianCondDensity_fst d σ y).aestronglyMeasurable
    ((2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianCondDensity_pos d hσ x y).le]
  exact gaussianCondDensity_le_normConst d hσ x y

private lemma integrable_gaussianCondDensity_smul_sub {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (h1 : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    {σ : ℝ} (hσ : σ ≠ 0) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ gaussianCondDensity d σ x y • (y - x)) μ := by
  let M : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  have hmeas : AEStronglyMeasurable (fun x ↦ gaussianCondDensity d σ x y • (y - x)) μ :=
    (continuous_gaussianCondDensity_fst d σ y).aestronglyMeasurable.smul
      (aestronglyMeasurable_const.sub aestronglyMeasurable_id)
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ M * (‖y‖ + ‖x‖)) μ :=
    ((integrable_const ‖y‖).add h1.norm).const_mul M
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (gaussianCondDensity_pos d hσ x y).le]
  calc
    gaussianCondDensity d σ x y * ‖y - x‖
      ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_right (gaussianCondDensity_le_normConst d hσ x y)
          (norm_nonneg _)
    _ ≤ M * (‖y‖ + ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le y x)
          (Real.rpow_nonneg (by positivity) _)

private lemma integrable_gaussianCondDensity_smul_self {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h1 : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    {σ : ℝ} (hσ : σ ≠ 0) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ gaussianCondDensity d σ x y • x) μ := by
  let M : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  have hmeas : AEStronglyMeasurable (fun x ↦ gaussianCondDensity d σ x y • x) μ :=
    (continuous_gaussianCondDensity_fst d σ y).aestronglyMeasurable.smul aestronglyMeasurable_id
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ M * ‖x‖) μ :=
    h1.norm.const_mul M
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (gaussianCondDensity_pos d hσ x y).le]
  exact mul_le_mul_of_nonneg_right (gaussianCondDensity_le_normConst d hσ x y) (norm_nonneg _)

/-- Strict positivity of `smoothedDensity μ σ x_hat` for any nonzero finite measure `μ` and
`σ ≠ 0`. -/
theorem smoothedDensity_pos {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [NeZero μ] {σ : ℝ} (hσ : σ ≠ 0) (x_hat : EuclideanSpace ℝ (Fin d)) :
    0 < smoothedDensity μ σ x_hat := by
  rw [smoothedDensity_def, integral_pos_iff_support_of_nonneg
    (fun x ↦ (gaussianCondDensity_pos d hσ x x_hat).le)
    (integrable_gaussianCondDensity μ hσ x_hat)]
  have hsupp : Function.support (fun x ↦ gaussianCondDensity d σ x x_hat) = Set.univ := by
    ext x
    simp [(gaussianCondDensity_pos d hσ x x_hat).ne']
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne μ)

/-- **Tweedie's posterior-mean formula** on `EuclideanSpace ℝ (Fin d)`: for any nonzero finite
measure `μ` with integrable first moment and noise scale `σ ≠ 0`,
`𝔼[x | x̂] = x̂ + σ² • s(x̂)` where `s(x̂) = ∇_{x̂} log p_σ(x̂)`. -/
theorem posteriorMean_eq_add_smul_score {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [NeZero μ]
    (h1 : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    {σ : ℝ} (hσ : σ ≠ 0) (x_hat : EuclideanSpace ℝ (Fin d)) :
    posteriorMean μ σ x_hat =
      x_hat + (σ ^ 2) • logDensityScore (smoothedDensity μ σ) x_hat := by
  let E := EuclideanSpace ℝ (Fin d)
  let M : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  let F : E → E → ℝ := fun y x ↦ gaussianCondDensity d σ x y
  let F' : E → E → E →L[ℝ] ℝ := fun y x ↦
    InnerProductSpace.toDual ℝ E ((-(σ ^ 2)⁻¹ * gaussianCondDensity d σ x y) • (y - x))
  let bound : E → ℝ := fun x ↦ (σ ^ 2)⁻¹ * M * (‖x_hat‖ + 1 + ‖x‖)
  have hM_nonneg : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hball : Metric.ball x_hat 1 ∈ 𝓝 x_hat := Metric.ball_mem_nhds x_hat zero_lt_one
  have hF_meas : ∀ᶠ y in 𝓝 x_hat, AEStronglyMeasurable (F y) μ :=
    Filter.Eventually.of_forall fun y ↦
      (continuous_gaussianCondDensity_fst d σ y).aestronglyMeasurable
  have hF_int : Integrable (F x_hat) μ := integrable_gaussianCondDensity μ hσ x_hat
  have hF'_meas : AEStronglyMeasurable (F' x_hat) μ := by
    have hcont : Continuous (F' x_hat) :=
      (InnerProductSpace.toDual ℝ E).continuous.comp
        ((continuous_const.mul (continuous_gaussianCondDensity_fst d σ x_hat)).smul
          (continuous_const.sub continuous_id))
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ y ∈ Metric.ball x_hat 1, ‖F' y x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x y hy ↦ ?_
    change ‖InnerProductSpace.toDual ℝ E
      ((-(σ ^ 2)⁻¹ * gaussianCondDensity d σ x y) • (y - x))‖ ≤ bound x
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hσ)),
      abs_of_pos (gaussianCondDensity_pos d hσ x y)]
    have hy_norm : ‖y - x‖ ≤ ‖x_hat‖ + 1 + ‖x‖ := by
      have hyb : ‖y - x_hat‖ < 1 := by simpa [dist_eq_norm] using hy
      calc
        ‖y - x‖ = ‖(y - x_hat) + (x_hat - x)‖ := by abel_nf
        _ ≤ ‖y - x_hat‖ + ‖x_hat - x‖ := norm_add_le _ _
        _ ≤ 1 + (‖x_hat‖ + ‖x‖) := add_le_add hyb.le (norm_sub_le _ _)
        _ = ‖x_hat‖ + 1 + ‖x‖ := by ring
    calc
      (σ ^ 2)⁻¹ * gaussianCondDensity d σ x y * ‖y - x‖
        ≤ (σ ^ 2)⁻¹ * M * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (gaussianCondDensity_le_normConst d hσ x y) (by positivity))
            (norm_nonneg _)
      _ ≤ (σ ^ 2)⁻¹ * M * (‖x_hat‖ + 1 + ‖x‖) :=
          mul_le_mul_of_nonneg_left hy_norm (mul_nonneg (by positivity) hM_nonneg)
  have h_bound_int : Integrable bound μ :=
    ((integrable_const (‖x_hat‖ + 1)).add h1.norm).const_mul ((σ ^ 2)⁻¹ * M)
  have h_diff : ∀ᵐ x ∂μ, ∀ y ∈ Metric.ball x_hat 1, HasFDerivAt (F · x) (F' y x) y :=
    Filter.Eventually.of_forall fun x y _ ↦ hasFDerivAt_gaussianCondDensity d σ x y
  have hderiv_int := hasFDerivAt_integral_of_dominated_of_fderiv_le hball hF_meas hF_int
    hF'_meas h_bound h_bound_int h_diff
  let gVec : E := -(σ ^ 2)⁻¹ • ∫ x, gaussianCondDensity d σ x x_hat • (x_hat - x) ∂μ
  have hint_eq : (∫ x, F' x_hat x ∂μ) = InnerProductSpace.toDual ℝ E gVec := by
    let L : E →L[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
    have hint_vec : Integrable
        (fun x ↦ (-(σ ^ 2)⁻¹ * gaussianCondDensity d σ x x_hat) • (x_hat - x)) μ := by
      have hrewrite : (fun x ↦ (-(σ ^ 2)⁻¹ * gaussianCondDensity d σ x x_hat) • (x_hat - x)) =
          fun x ↦ (-(σ ^ 2)⁻¹) • (gaussianCondDensity d σ x x_hat • (x_hat - x)) := by
        funext x
        rw [mul_smul]
      rw [hrewrite]
      exact (integrable_gaussianCondDensity_smul_sub h1 hσ x_hat).smul (-(σ ^ 2)⁻¹)
    have hcomm : (∫ x, L ((-(σ ^ 2)⁻¹ * gaussianCondDensity d σ x x_hat) • (x_hat - x)) ∂μ) =
        L (∫ x, (-(σ ^ 2)⁻¹ * gaussianCondDensity d σ x x_hat) • (x_hat - x) ∂μ) :=
      L.integral_comp_comm hint_vec
    change (∫ x, L ((-(σ ^ 2)⁻¹ * gaussianCondDensity d σ x x_hat) • (x_hat - x)) ∂μ) = L gVec
    rw [hcomm]
    congr 1
    have hpull : (∫ x, (-(σ ^ 2)⁻¹ * gaussianCondDensity d σ x x_hat) • (x_hat - x) ∂μ) =
        (-(σ ^ 2)⁻¹) • ∫ x, gaussianCondDensity d σ x x_hat • (x_hat - x) ∂μ := by
      rw [← integral_smul]
      congr 1
      funext x
      rw [mul_smul]
    exact hpull
  rw [hint_eq] at hderiv_int
  have hp_pos : 0 < smoothedDensity μ σ x_hat := smoothedDensity_pos μ hσ x_hat
  have hgrad_p : ∇ (smoothedDensity μ σ) x_hat = gVec :=
    (hasGradientAt_iff_hasFDerivAt.mpr hderiv_int).gradient
  have hp_diff : DifferentiableAt ℝ (smoothedDensity μ σ) x_hat := hderiv_int.differentiableAt
  rw [logDensityScore_eq_inv_smul_gradient hp_diff hp_pos.ne', hgrad_p]
  have hsplit : (∫ x, gaussianCondDensity d σ x x_hat • (x_hat - x) ∂μ) =
      (smoothedDensity μ σ x_hat) • x_hat - ∫ x, gaussianCondDensity d σ x x_hat • x ∂μ := by
    have h1_term : Integrable (fun x ↦ gaussianCondDensity d σ x x_hat • x_hat) μ :=
      hF_int.smul_const x_hat
    have h2_term : Integrable (fun x ↦ gaussianCondDensity d σ x x_hat • x) μ :=
      integrable_gaussianCondDensity_smul_self h1 hσ x_hat
    have hfun : (fun x ↦ gaussianCondDensity d σ x x_hat • (x_hat - x)) =
        fun x ↦ gaussianCondDensity d σ x x_hat • x_hat -
          gaussianCondDensity d σ x x_hat • x := by
      funext x
      rw [smul_sub]
    rw [hfun, integral_sub h1_term h2_term, integral_smul_const, smoothedDensity_def]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hp_ne : smoothedDensity μ σ x_hat ≠ 0 := hp_pos.ne'
  rw [posteriorMean_def]
  simp only [gVec, hsplit]
  rw [smul_sub, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
  have hc1 : σ ^ 2 * (smoothedDensity μ σ x_hat)⁻¹ * (-(σ ^ 2)⁻¹ * smoothedDensity μ σ x_hat) =
      -1 := by field_simp [hσ2, hp_ne]
  have hc2 : σ ^ 2 * (smoothedDensity μ σ x_hat)⁻¹ * -(σ ^ 2)⁻¹ =
      -(smoothedDensity μ σ x_hat)⁻¹ := by field_simp [hσ2, hp_ne]
  rw [hc1, hc2, neg_one_smul, neg_smul, sub_neg_eq_add, add_neg_cancel_left]

/-- Tweedie's posterior-mean identity written directly in terms of the single-step variance-scaled
score stabilization layer `varianceScoreUpdate`. -/
theorem posteriorMean_eq_varianceScoreUpdate {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [NeZero μ]
    (h1 : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    {σ : ℝ} (hσ : σ ≠ 0) (x_hat : EuclideanSpace ℝ (Fin d)) :
    posteriorMean μ σ x_hat =
      varianceScoreUpdate (logDensityScore (smoothedDensity μ σ)) σ x_hat := by
  rw [posteriorMean_eq_add_smul_score μ h1 hσ x_hat, varianceScoreUpdate_apply]

/-- Posterior-expectation representation of the noise-smoothed score:
`(p_σ(x̂))⁻¹ • ∫ p_σ(x̂ | x) • ∇_{x̂} log p_σ(x̂ | x) dμ(x) = ∇_{x̂} log p_σ(x̂)`. -/
theorem posteriorExpectedCondScore_eq_smoothedScore {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [NeZero μ]
    (h1 : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ)
    {σ : ℝ} (hσ : σ ≠ 0) (x_hat : EuclideanSpace ℝ (Fin d)) :
    (smoothedDensity μ σ x_hat)⁻¹ •
        (∫ x, gaussianCondDensity d σ x x_hat •
          logDensityScore (gaussianCondDensity d σ x) x_hat ∂μ) =
      logDensityScore (smoothedDensity μ σ) x_hat := by
  have htweedie := posteriorMean_eq_add_smul_score μ h1 hσ x_hat
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hp_ne : smoothedDensity μ σ x_hat ≠ 0 := (smoothedDensity_pos μ hσ x_hat).ne'
  have hfun :
      (fun x ↦ gaussianCondDensity d σ x x_hat •
        logDensityScore (gaussianCondDensity d σ x) x_hat) =
      fun x ↦ (-(σ ^ 2)⁻¹) • (gaussianCondDensity d σ x x_hat • (x_hat - x)) := by
    funext x
    rw [logDensityScore_gaussianCondDensity d hσ x x_hat, smul_comm]
  rw [hfun, integral_smul]
  have hsplit : (∫ x, gaussianCondDensity d σ x x_hat • (x_hat - x) ∂μ) =
      (smoothedDensity μ σ x_hat) • x_hat - ∫ x, gaussianCondDensity d σ x x_hat • x ∂μ := by
    have h1_term : Integrable (fun x ↦ gaussianCondDensity d σ x x_hat • x_hat) μ :=
      (integrable_gaussianCondDensity μ hσ x_hat).smul_const x_hat
    have h2_term : Integrable (fun x ↦ gaussianCondDensity d σ x x_hat • x) μ :=
      integrable_gaussianCondDensity_smul_self h1 hσ x_hat
    have hsub : (fun x ↦ gaussianCondDensity d σ x x_hat • (x_hat - x)) =
        fun x ↦ gaussianCondDensity d σ x x_hat • x_hat -
          gaussianCondDensity d σ x x_hat • x := by
      funext x
      rw [smul_sub]
    rw [hsub, integral_sub h1_term h2_term, integral_smul_const, smoothedDensity_def]
  rw [hsplit, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
  have hc1 : (smoothedDensity μ σ x_hat)⁻¹ * -(σ ^ 2)⁻¹ * smoothedDensity μ σ x_hat =
      -(σ ^ 2)⁻¹ := by field_simp [hσ2, hp_ne]
  have hc2 : (smoothedDensity μ σ x_hat)⁻¹ * -(σ ^ 2)⁻¹ =
      -(σ ^ 2)⁻¹ * (smoothedDensity μ σ x_hat)⁻¹ := by ring
  rw [hc1, hc2, mul_smul, ← posteriorMean_def, htweedie]
  rw [neg_smul, neg_smul, sub_neg_eq_add, smul_add, smul_smul, inv_mul_cancel₀ hσ2, one_smul,
    neg_add_cancel_left]

/-- Pointwise algebraic identity equating the conditional-score denoising integrand (weighted by
`λ(σ) = σ²`) with the explicit variance-rescaled residual norm `‖σ • s_θ(x + ε, σ) + σ⁻¹ • ε‖²`. -/
theorem dsmIntegrand_eq_explicit {d : ℕ}
    (s_theta : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : σ ≠ 0) (x ε : EuclideanSpace ℝ (Fin d)) :
    σ ^ 2 * ‖s_theta (x + ε) σ - logDensityScore (gaussianCondDensity d σ x) (x + ε)‖ ^ 2 =
      ‖σ • s_theta (x + ε) σ + σ⁻¹ • ε‖ ^ 2 := by
  rw [logDensityScore_gaussianCondDensity_add d hσ x ε, neg_smul, sub_neg_eq_add]
  have hvec : σ • (s_theta (x + ε) σ + (σ ^ 2)⁻¹ • ε) = σ • s_theta (x + ε) σ + σ⁻¹ • ε := by
    rw [smul_add, smul_smul]
    congr 2
    field_simp [hσ]
  calc
    σ ^ 2 * ‖s_theta (x + ε) σ + (σ ^ 2)⁻¹ • ε‖ ^ 2
      = (‖σ‖ * ‖s_theta (x + ε) σ + (σ ^ 2)⁻¹ • ε‖) ^ 2 := by
          rw [mul_pow, Real.norm_eq_abs, sq_abs]
    _ = ‖σ • (s_theta (x + ε) σ + (σ ^ 2)⁻¹ • ε)‖ ^ 2 := by rw [← norm_smul]
    _ = ‖σ • s_theta (x + ε) σ + σ⁻¹ • ε‖ ^ 2 := by rw [hvec]

/-- Equivalence of `ν`-integrability between the conditional-score DSM integrand and the explicit
variance-rescaled DSM integrand whenever `σ ≠ 0` almost everywhere under `ν`. -/
theorem integrable_dsmIntegrand_iff {d : ℕ}
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (s_theta : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (hσ_ae : ∀ᵐ p ∂ν, p.1 ≠ 0) :
    Integrable
        (fun p ↦ p.1 ^ 2 *
          ‖s_theta (p.2.1 + p.2.2) p.1 -
            logDensityScore (gaussianCondDensity d p.1 p.2.1) (p.2.1 + p.2.2)‖ ^ 2) ν ↔
      Integrable (fun p ↦ ‖p.1 • s_theta (p.2.1 + p.2.2) p.1 + p.1⁻¹ • p.2.2‖ ^ 2) ν :=
  integrable_congr (hσ_ae.mono fun p hp ↦ dsmIntegrand_eq_explicit s_theta hp p.2.1 p.2.2)

/-- Denoising Score Matching (DSM) objective `𝔼[σ² ‖s_θ(x + ε, σ) - ∇ log p_σ(x + ε | x)‖²]`
integrated over a joint training measure `ν` on `(σ, x, ε)`. -/
def dsmLoss {d : ℕ}
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (s_theta : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ p, p.1 ^ 2 *
    ‖s_theta (p.2.1 + p.2.2) p.1 -
      logDensityScore (gaussianCondDensity d p.1 p.2.1) (p.2.1 + p.2.2)‖ ^ 2 ∂ν

/-- Definitional formula for `dsmLoss`. -/
theorem dsmLoss_def {d : ℕ}
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (s_theta : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    dsmLoss ν s_theta =
      ∫ p, p.1 ^ 2 *
        ‖s_theta (p.2.1 + p.2.2) p.1 -
          logDensityScore (gaussianCondDensity d p.1 p.2.1) (p.2.1 + p.2.2)‖ ^ 2 ∂ν := by rfl

/-- Explicit variance-rescaled DSM training objective `𝔼[‖σ • s_θ(x + ε, σ) + σ⁻¹ • ε‖²]`. -/
def dsmExplicitLoss {d : ℕ}
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (s_theta : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ p, ‖p.1 • s_theta (p.2.1 + p.2.2) p.1 + p.1⁻¹ • p.2.2‖ ^ 2 ∂ν

/-- Definitional formula for `dsmExplicitLoss`. -/
theorem dsmExplicitLoss_def {d : ℕ}
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (s_theta : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    dsmExplicitLoss ν s_theta =
      ∫ p, ‖p.1 • s_theta (p.2.1 + p.2.2) p.1 + p.1⁻¹ • p.2.2‖ ^ 2 ∂ν := by rfl

/-- Exact equality `dsmLoss ν s_theta = dsmExplicitLoss ν s_theta` whenever `σ ≠ 0` almost
everywhere under the joint training measure `ν` (with simultaneous `ν`-integrability given by
`integrable_dsmIntegrand_iff`). -/
theorem dsmLoss_eq_dsmExplicitLoss {d : ℕ}
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (s_theta : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (hσ_ae : ∀ᵐ p ∂ν, p.1 ≠ 0) :
    dsmLoss ν s_theta = dsmExplicitLoss ν s_theta := by
  rw [dsmLoss_def, dsmExplicitLoss_def]
  exact integral_congr_ae (hσ_ae.mono fun p hp ↦ dsmIntegrand_eq_explicit s_theta hp p.2.1 p.2.2)

/-- Conditional-score squared-error risk at perturbed state `x̂` for a candidate score vector `v`:
`∫ p_σ(x̂ | x) * ‖v - ∇_{x̂} log p_σ(x̂ | x)‖² dμ(x)`. -/
def dsmCondRisk {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x_hat v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, gaussianCondDensity d σ x x_hat *
    ‖v - logDensityScore (gaussianCondDensity d σ x) x_hat‖ ^ 2 ∂μ

/-- Definitional formula for `dsmCondRisk`. -/
theorem dsmCondRisk_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x_hat v : EuclideanSpace ℝ (Fin d)) :
    dsmCondRisk μ σ x_hat v =
      ∫ x, gaussianCondDensity d σ x x_hat *
        ‖v - logDensityScore (gaussianCondDensity d σ x) x_hat‖ ^ 2 ∂μ := by rfl

private lemma integrable_id_of_integrable_norm_sq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ) :
    Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ := by
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ 2) μ :=
    (integrable_const (1 : ℝ)).add h2
  refine hdom.mono' aestronglyMeasurable_id (Filter.Eventually.of_forall fun x ↦ ?_)
  change ‖x‖ ≤ 1 + ‖x‖ ^ 2
  rw [← sub_nonneg]
  calc
    (0 : ℝ) ≤ (‖x‖ - 1) ^ 2 + ‖x‖ := add_nonneg (sq_nonneg _) (norm_nonneg x)
    _ = 1 + ‖x‖ ^ 2 - ‖x‖ := by ring

private lemma integrable_dsmCondRisk_integrand {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ)
    {σ : ℝ} (hσ : σ ≠ 0) (x_hat v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ gaussianCondDensity d σ x x_hat *
      ‖v - logDensityScore (gaussianCondDensity d σ x) x_hat‖ ^ 2) μ := by
  let E := EuclideanSpace ℝ (Fin d)
  let M : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  let c : ℝ := (σ ^ 2)⁻¹
  let w : E := v + c • x_hat
  have hvec : ∀ x : E,
      v - logDensityScore (gaussianCondDensity d σ x) x_hat = w - c • x := by
    intro x
    rw [logDensityScore_gaussianCondDensity d hσ x x_hat, neg_smul, sub_neg_eq_add,
      smul_sub, ← add_sub_assoc]
  have hfun : (fun x ↦ gaussianCondDensity d σ x x_hat *
        ‖v - logDensityScore (gaussianCondDensity d σ x) x_hat‖ ^ 2) =
      fun x ↦ gaussianCondDensity d σ x x_hat * ‖w - c • x‖ ^ 2 := by
    funext x
    rw [hvec x]
  rw [hfun]
  have hcont : Continuous (fun x : E ↦ gaussianCondDensity d σ x x_hat * ‖w - c • x‖ ^ 2) := by
    have hw : Continuous (fun x : E ↦ w - c • x) := by fun_prop
    exact (continuous_gaussianCondDensity_fst d σ x_hat).mul ((hw.norm).pow 2)
  have hdom : Integrable (fun x : E ↦ M * (2 * ‖w‖ ^ 2 + 2 * c ^ 2 * ‖x‖ ^ 2)) μ :=
    ((integrable_const (2 * ‖w‖ ^ 2)).add (h2.const_mul (2 * c ^ 2))).const_mul M
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hp_nn : 0 ≤ gaussianCondDensity d σ x x_hat := (gaussianCondDensity_pos d hσ x x_hat).le
  rw [Real.norm_of_nonneg (mul_nonneg hp_nn (sq_nonneg _))]
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (sq_nonneg σ)
  have htri : ‖w - c • x‖ ≤ ‖w‖ + c * ‖x‖ := by
    calc
      ‖w - c • x‖ ≤ ‖w‖ + ‖c • x‖ := norm_sub_le w (c • x)
      _ = ‖w‖ + c * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hc_nn]
  have hsq1 : ‖w - c • x‖ ^ 2 ≤ (‖w‖ + c * ‖x‖) ^ 2 := by
    rw [← sub_nonneg]
    calc
      (0 : ℝ) ≤ (‖w‖ + c * ‖x‖ - ‖w - c • x‖) * (‖w‖ + c * ‖x‖ + ‖w - c • x‖) :=
        mul_nonneg (sub_nonneg.mpr htri)
          (add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hc_nn (norm_nonneg _)))
            (norm_nonneg _))
      _ = (‖w‖ + c * ‖x‖) ^ 2 - ‖w - c • x‖ ^ 2 := by ring
  have hsq2 : (‖w‖ + c * ‖x‖) ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * c ^ 2 * ‖x‖ ^ 2 := by
    rw [← sub_nonneg]
    calc
      (0 : ℝ) ≤ (‖w‖ - c * ‖x‖) ^ 2 := sq_nonneg _
      _ = 2 * ‖w‖ ^ 2 + 2 * c ^ 2 * ‖x‖ ^ 2 - (‖w‖ + c * ‖x‖) ^ 2 := by ring
  have hM_nn : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  calc
    gaussianCondDensity d σ x x_hat * ‖w - c • x‖ ^ 2
      ≤ M * ‖w - c • x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (gaussianCondDensity_le_normConst d hσ x x_hat) (sq_nonneg _)
    _ ≤ M * (2 * ‖w‖ ^ 2 + 2 * c ^ 2 * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hsq1.trans hsq2) hM_nn

/-- **Conditional-score `L²` orthogonality (Pythagorean decomposition)**: for any nonzero finite
measure `μ` with integrable second moment and noise scale `σ ≠ 0`, the conditional-score risk
decomposes into its value at the noise-smoothed score `∇_{x̂} log p_σ(x̂)` plus
`p_σ(x̂) * ‖v - ∇_{x̂} log p_σ(x̂)‖²`. -/
theorem dsmCondRisk_eq_add_norm_sub_smoothedScore_sq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [NeZero μ]
    (h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ)
    {σ : ℝ} (hσ : σ ≠ 0) (x_hat v : EuclideanSpace ℝ (Fin d)) :
    dsmCondRisk μ σ x_hat v =
      dsmCondRisk μ σ x_hat (logDensityScore (smoothedDensity μ σ) x_hat) +
        smoothedDensity μ σ x_hat *
          ‖v - logDensityScore (smoothedDensity μ σ) x_hat‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let p : E → ℝ := fun x ↦ gaussianCondDensity d σ x x_hat
  let g : E → E := fun x ↦ logDensityScore (gaussianCondDensity d σ x) x_hat
  let s_star : E := logDensityScore (smoothedDensity μ σ) x_hat
  let u : E := v - s_star
  have h1 : Integrable (id : E → E) μ := integrable_id_of_integrable_norm_sq h2
  have hp_int : Integrable p μ := integrable_gaussianCondDensity μ hσ x_hat
  have hpg_int : Integrable (fun x ↦ p x • g x) μ := by
    have hfun : (fun x ↦ p x • g x) =
        fun x ↦ (-(σ ^ 2)⁻¹) • (gaussianCondDensity d σ x x_hat • (x_hat - x)) := by
      funext x
      change gaussianCondDensity d σ x x_hat •
          logDensityScore (gaussianCondDensity d σ x) x_hat =
        (-(σ ^ 2)⁻¹) • (gaussianCondDensity d σ x x_hat • (x_hat - x))
      rw [logDensityScore_gaussianCondDensity d hσ x x_hat, smul_comm]
    rw [hfun]
    exact (integrable_gaussianCondDensity_smul_sub h1 hσ x_hat).smul (-(σ ^ 2)⁻¹)
  have hint_diff : Integrable (fun x ↦ p x • (s_star - g x)) μ := by
    have hsub : (fun x ↦ p x • (s_star - g x)) = fun x ↦ p x • s_star - p x • g x := by
      funext x
      rw [smul_sub]
    rw [hsub]
    exact (hp_int.smul_const s_star).sub hpg_int
  have hint_opt : Integrable (fun x ↦ p x * ‖s_star - g x‖ ^ 2) μ :=
    integrable_dsmCondRisk_integrand h2 hσ x_hat s_star
  have hint_u : Integrable (fun x ↦ p x * ‖u‖ ^ 2) μ := hp_int.mul_const (‖u‖ ^ 2)
  have hint_opt_u : Integrable (fun x ↦ p x * ‖s_star - g x‖ ^ 2 + p x * ‖u‖ ^ 2) μ :=
    hint_opt.add hint_u
  have hint_cross : Integrable (fun x ↦ 2 * innerSL ℝ u (p x • (s_star - g x))) μ :=
    ((innerSL ℝ u).integrable_comp hint_diff).const_mul 2
  have hint_diff_zero : (∫ x, p x • (s_star - g x) ∂μ) = 0 := by
    have hsub : (fun x ↦ p x • (s_star - g x)) = fun x ↦ p x • s_star - p x • g x := by
      funext x
      rw [smul_sub]
    have hpost := posteriorExpectedCondScore_eq_smoothedScore μ h1 hσ x_hat
    have hp_ne : smoothedDensity μ σ x_hat ≠ 0 := (smoothedDensity_pos μ hσ x_hat).ne'
    have hpg_eq : (∫ x, p x • g x ∂μ) = smoothedDensity μ σ x_hat • s_star := by
      calc
        (∫ x, p x • g x ∂μ)
          = smoothedDensity μ σ x_hat •
              ((smoothedDensity μ σ x_hat)⁻¹ • ∫ x, p x • g x ∂μ) := by
            rw [smul_inv_smul₀ hp_ne]
        _ = smoothedDensity μ σ x_hat • s_star := by rw [hpost]
    rw [hsub, integral_sub (hp_int.smul_const s_star) hpg_int, integral_smul_const,
      ← smoothedDensity_def, hpg_eq, sub_self]
  have hcross_zero : (∫ x, 2 * innerSL ℝ u (p x • (s_star - g x)) ∂μ) = 0 := by
    rw [integral_const_mul, (innerSL ℝ u).integral_comp_comm hint_diff, hint_diff_zero,
      map_zero, mul_zero]
  have hnorm_expand : ∀ x : E,
      p x * ‖v - g x‖ ^ 2 =
        (p x * ‖s_star - g x‖ ^ 2 + p x * ‖u‖ ^ 2) +
          2 * innerSL ℝ u (p x • (s_star - g x)) := by
    intro x
    have hv : v - g x = u + (s_star - g x) := (sub_add_sub_cancel v s_star (g x)).symm
    have hsq : ‖u + (s_star - g x)‖ ^ 2 =
        ‖u‖ ^ 2 + 2 * ⟪u, s_star - g x⟫ + ‖s_star - g x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm (s_star - g x) u]
      ring
    rw [hv, hsq, innerSL_apply_apply, real_inner_smul_right]
    ring
  rw [dsmCondRisk_def, dsmCondRisk_def]
  have hcongr : (fun x ↦ p x * ‖v - g x‖ ^ 2) =
      fun x ↦ (p x * ‖s_star - g x‖ ^ 2 + p x * ‖u‖ ^ 2) +
        2 * innerSL ℝ u (p x • (s_star - g x)) := funext hnorm_expand
  change (∫ x, p x * ‖v - g x‖ ^ 2 ∂μ) =
    (∫ x, p x * ‖s_star - g x‖ ^ 2 ∂μ) + smoothedDensity μ σ x_hat * ‖u‖ ^ 2
  rw [hcongr, integral_add hint_opt_u hint_cross, hcross_zero, add_zero,
    integral_add hint_opt hint_u, integral_mul_const, ← smoothedDensity_def]

/-- The noise-smoothed score `∇_{x̂} log p_σ(x̂)` globally minimizes `dsmCondRisk μ σ x_hat` over
all candidate score vectors `v : EuclideanSpace ℝ (Fin d)`. -/
theorem dsmCondRisk_smoothedScore_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [NeZero μ]
    (h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ)
    {σ : ℝ} (hσ : σ ≠ 0) (x_hat v : EuclideanSpace ℝ (Fin d)) :
    dsmCondRisk μ σ x_hat (logDensityScore (smoothedDensity μ σ) x_hat) ≤
      dsmCondRisk μ σ x_hat v := by
  rw [dsmCondRisk_eq_add_norm_sub_smoothedScore_sq μ h2 hσ x_hat v]
  exact le_add_of_nonneg_right
    (mul_nonneg (smoothedDensity_pos μ hσ x_hat).le (sq_nonneg _))

/-- Unique global minimizer characterization for conditional-score denoising score matching:
`dsmCondRisk μ σ x_hat v` attains its minimum `dsmCondRisk μ σ x_hat (∇_{x̂} log p_σ(x̂))` if and
only if `v = ∇_{x̂} log p_σ(x̂)`. -/
theorem dsmCondRisk_eq_min_iff {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [NeZero μ]
    (h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ)
    {σ : ℝ} (hσ : σ ≠ 0) (x_hat v : EuclideanSpace ℝ (Fin d)) :
    dsmCondRisk μ σ x_hat v =
        dsmCondRisk μ σ x_hat (logDensityScore (smoothedDensity μ σ) x_hat) ↔
      v = logDensityScore (smoothedDensity μ σ) x_hat := by
  constructor
  · intro h
    rw [dsmCondRisk_eq_add_norm_sub_smoothedScore_sq μ h2 hσ x_hat v] at h
    have hmul : smoothedDensity μ σ x_hat *
        ‖v - logDensityScore (smoothedDensity μ σ) x_hat‖ ^ 2 = 0 := by
      have hsub := congrArg
        (· - dsmCondRisk μ σ x_hat (logDensityScore (smoothedDensity μ σ) x_hat)) h
      simpa [add_sub_cancel_left] using hsub
    have hp_ne : smoothedDensity μ σ x_hat ≠ 0 := (smoothedDensity_pos μ hσ x_hat).ne'
    have hsq : ‖v - logDensityScore (smoothedDensity μ σ) x_hat‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hp_ne
    rw [sq] at hsq
    have hnorm : ‖v - logDensityScore (smoothedDensity μ σ) x_hat‖ = 0 :=
      (mul_eq_zero.mp hsq).elim id id
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    rfl

end GaussianTweedieAndDSM

end Papers.arxiv_2607_25119
