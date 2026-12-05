module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin You, Zhenli Xu, Wei Cai, "Multiscale
   Fourier Neural Operator for Inverse Wave Scattering in Highly Oscillatory Media",
   arXiv:2606.08448, https://arxiv.org/abs/2606.08448v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Elucidated Diffusion Prior, Multi-Step Samplers, and Karras Noise Schedules

Formalization under standard Lean axioms of the plug-and-play Elucidated Diffusion Model (EDM)
prior, Karras preconditioning scalings, Gaussian Tweedie--Wiener score and minimum mean-square
error (MMSE) identities, multi-step Euler and second-order Heun ODE samplers, exact telescoping
contraction onto affine and Hilbert-subspace manifolds, and the adaptive Karras annealing schedule.

## Main declarations

- `Papers.arxiv_2606_08448.edmDenoiser`, `Papers.arxiv_2606_08448.karrasSkipScale`,
  `Papers.arxiv_2606_08448.karrasOutScale`, `Papers.arxiv_2606_08448.karrasInScale`,
  `Papers.arxiv_2606_08448.edmDenoiser_karras_zero`,
  `Papers.arxiv_2606_08448.karrasInScale_sq_mul_var`,
  `Papers.arxiv_2606_08448.karrasSkipScale_outScale_var_eq`:
  EDM preconditioned denoiser parameterization, Karras scaling functions, exact zero-noise skip
  identity, and unit-variance input and effective-target normalization identities.
- `Papers.arxiv_2606_08448.edmNoisySample`, `Papers.arxiv_2606_08448.edmPointwiseLoss`,
  `Papers.arxiv_2606_08448.edmExpectedLoss`, `Papers.arxiv_2606_08448.edmUpdateDir`,
  `Papers.arxiv_2606_08448.wienerDenoiser`, `Papers.arxiv_2606_08448.gaussianMarginalScore`,
  `Papers.arxiv_2606_08448.edmUpdateDir_wienerDenoiser`,
  `Papers.arxiv_2606_08448.hasDerivAt_log_gaussianPDFReal_marginal`,
  `Papers.arxiv_2606_08448.wienerDenoiser_mmse_le`,
  `Papers.arxiv_2606_08448.wienerDenoiser_mmse_eq_iff`,
  `Papers.arxiv_2606_08448.wienerDenoiser_euclidean_mmse_le`:
  weighted denoising training objective, score-approximating update direction, exact marginal
  log-density derivative, proportionality `d(z, σ) = -σ ∇_z log p_σ(z)`, and unique linear MMSE
  optimality of the Bayes--Wiener denoiser under `ProbabilityTheory.gaussianReal`.
- `Papers.arxiv_2606_08448.IsEDMNoiseSchedule`, `Papers.arxiv_2606_08448.edmEulerStep`,
  `Papers.arxiv_2606_08448.edmHeunStep`, `Papers.arxiv_2606_08448.edmHeunStep_eq_heunStep`,
  `Papers.arxiv_2606_08448.edmSampler`, `Papers.arxiv_2606_08448.edmHeunSampler`,
  `Papers.arxiv_2606_08448.IsIdempotentRayProj`,
  `Papers.arxiv_2606_08448.isIdempotentRayProj_starProjection`,
  `Papers.arxiv_2606_08448.edmSampler_rayProj_sub_proj`,
  `Papers.arxiv_2606_08448.norm_edmSampler_rayProj_sub_proj_lt`:
  multi-step Euler and Heun samplers, agreement with `heunStep`, and exact telescoping contraction
  of off-manifold residuals by `σ_0 / σ_S ∈ (0, 1)` while preserving clean manifold components.
- `Papers.arxiv_2606_08448.normalizedIterTau`, `Papers.arxiv_2606_08448.adaptiveSigmaMax`,
  `Papers.arxiv_2606_08448.literalKarrasSigma`, `Papers.arxiv_2606_08448.repairedKarrasSigma`,
  `Papers.arxiv_2606_08448.not_isEDMNoiseSchedule_literalKarrasSigma`,
  `Papers.arxiv_2606_08448.norm_edmSampler_literalKarrasSigma_amplifies`,
  `Papers.arxiv_2606_08448.benchmark_literalKarrasSigma_amplifies`,
  `Papers.arxiv_2606_08448.isEDMNoiseSchedule_repairedKarrasSigma`,
  `Papers.arxiv_2606_08448.repairedKarrasSigma_gap_strictMono`,
  `Papers.arxiv_2606_08448.forwardEdmSampler_eq_edmSampler_of_rev`,
  `forwardEdmSampler_literalKarrasSigma_eq_edmSampler_repairedKarrasSigma`:
  adaptive maximum-noise annealing, index-orientation analysis of the Karras schedule, repaired
  reverse-indexed schedule, low-noise step concentration for `ρ > 1`, and exact equivalence with
  forward-indexed sampling.

## Source correspondence

- Section 3.3 (`main.tex`, lines 540--598):
  - Eqs. (23)--(24) (lines 545--557): `edmDenoiser`, `karrasSkipScale`, `karrasOutScale`,
    `karrasInScale`, `edmDenoiser_karras_zero`, `karrasInScale_sq_mul_var`,
    `karrasSkipScale_outScale_var_eq`.
  - Eqs. (25)--(26) (lines 560--573): `edmNoisySample`, `edmPointwiseLoss`, `edmExpectedLoss`,
    `edmExpectedLoss_nonneg`, `edmExpectedLoss_prod`.
  - Eq. (27) and score relation (lines 576--580): `edmUpdateDir`, `wienerDenoiser`,
    `gaussianMarginalScore`, `hasDerivAt_log_gaussianPDFReal_marginal`,
    `edmUpdateDir_wienerDenoiser`, `wienerDenoiser_mmse_le`, `wienerDenoiser_mmse_eq_iff`.
  - Eqs. (28)--(30), optional Heun step, and manifold projection discussion (lines 581--598,
    1175--1188): `IsEDMNoiseSchedule`, `edmEulerStep`, `edmHeunStep`, `edmHeunStep_eq_heunStep`,
    `edmSampler`, `edmHeunSampler`, `IsIdempotentRayProj`, `edmSampler_rayProj_sub_proj`,
    `norm_edmSampler_rayProj_sub_proj_lt`, `edmSampler_starProjection_eq`.
- Section 4.2 (`main.tex`, lines 758--790):
  - Adaptive maximum-noise annealing (lines 761--770): `normalizedIterTau`, `adaptiveSigmaMax`,
    `adaptiveSigmaMax_strictAnti`, `adaptiveSigmaMax_mem_Ico`, `adaptiveSigmaMax_last`.
  - Karras noise schedule and low-noise step concentration (lines 759--760, 772--790):
    `literalKarrasSigma`, `repairedKarrasSigma`, `isEDMNoiseSchedule_repairedKarrasSigma`,
    `repairedKarrasSigma_gap_strictMono`, `forwardEdmSampler`.

## Formalization Notes

- Section 4.2 (`main.tex`, lines 759--760 and 772--787, `arXiv:2606.08448v1`): Eq. (28) (line 583),
  Eq. (29) (line 587), and Section 4.2 (lines 759--760) adopt reverse index orientation with
  `σ_S = σ_max^now > σ_{S-1} > ... > σ_0 = σ_min` and reverse update
  `z_s = z_{s+1} + (σ_s - σ_{s+1}) d(z_{s+1}, σ_{s+1})` from `s = S - 1` down to `s = 0`. However,
  the unnumbered Karras formula on lines 773--787 writes `t_s = s / S` with
  `σ_s = ((σ_max^now)^(1/ρ) + t_s (σ_min^(1/ρ) - (σ_max^now)^(1/ρ)))^ρ` (following the forward
  indexing of Karras et al., 2022), which evaluates to `σ_0 = σ_max^now` and `σ_S = σ_min` and
  decreases with `s` (`not_isEDMNoiseSchedule_literalKarrasSigma`). Substituting that
  forward-indexed sequence directly into the reverse-indexed update Eq. (29) marches upward in
  noise and multiplies off-manifold residuals by `σ_max^now / σ_min > 1`
  (`norm_edmSampler_literalKarrasSigma_amplifies`, at least `5` across all `i < 1000` for the
  Section 4.2 parameters in `benchmark_literalKarrasSigma_amplifies`). Reversing the schedule index
  via `t_s ↦ 1 - t_s` (`repairedKarrasSigma`) or equivalently stepping forward `s = 0, ..., S - 1`
  (`forwardEdmSampler_literalKarrasSigma_eq_edmSampler_repairedKarrasSigma`) restores exact
  consistency with Eq. (28), Eq. (29), and lines 759--760 and 789.
-/

@[expose] public section

open scoped NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_08448

/-! ### EDM Preconditioned Denoiser and Karras Scaling Identities -/

section Preconditioning
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Preconditioned EDM denoiser combining a skip connection `cSkip σ • z` with a scaled network
residual `cOut σ • F (cIn σ • z) σ` on a real normed space `E`. -/
def edmDenoiser (cSkip cOut cIn : ℝ → ℝ) (F : E → ℝ → E) (z : E) (σ : ℝ) : E :=
  cSkip σ • z + cOut σ • F (cIn σ • z) σ

/-- Function-level unfolding of `edmDenoiser`. -/
lemma edmDenoiser_def (cSkip cOut cIn : ℝ → ℝ) (F : E → ℝ → E) :
    edmDenoiser cSkip cOut cIn F = fun z σ ↦ cSkip σ • z + cOut σ • F (cIn σ • z) σ := rfl

/-- Pointwise evaluation of `edmDenoiser`. -/
@[simp, grind =]
lemma edmDenoiser_apply (cSkip cOut cIn : ℝ → ℝ) (F : E → ℝ → E) (z : E) (σ : ℝ) :
    edmDenoiser cSkip cOut cIn F z σ = cSkip σ • z + cOut σ • F (cIn σ • z) σ := rfl

/-- Standard Karras skip-connection scaling `σ_data ^ 2 / (σ ^ 2 + σ_data ^ 2)`. -/
noncomputable def karrasSkipScale (σ_data σ : ℝ) : ℝ :=
  σ_data ^ 2 / (σ ^ 2 + σ_data ^ 2)

/-- Function-level unfolding of `karrasSkipScale`. -/
lemma karrasSkipScale_def (σ_data : ℝ) :
    karrasSkipScale σ_data = fun σ ↦ σ_data ^ 2 / (σ ^ 2 + σ_data ^ 2) := rfl

/-- Pointwise evaluation of `karrasSkipScale`. -/
@[simp, grind =]
lemma karrasSkipScale_apply (σ_data σ : ℝ) :
    karrasSkipScale σ_data σ = σ_data ^ 2 / (σ ^ 2 + σ_data ^ 2) := rfl

/-- Standard Karras output scaling `σ * σ_data / √(σ ^ 2 + σ_data ^ 2)`. -/
noncomputable def karrasOutScale (σ_data σ : ℝ) : ℝ :=
  σ * σ_data / Real.sqrt (σ ^ 2 + σ_data ^ 2)

/-- Function-level unfolding of `karrasOutScale`. -/
lemma karrasOutScale_def (σ_data : ℝ) :
    karrasOutScale σ_data = fun σ ↦ σ * σ_data / Real.sqrt (σ ^ 2 + σ_data ^ 2) := rfl

/-- Pointwise evaluation of `karrasOutScale`. -/
@[simp, grind =]
lemma karrasOutScale_apply (σ_data σ : ℝ) :
    karrasOutScale σ_data σ = σ * σ_data / Real.sqrt (σ ^ 2 + σ_data ^ 2) := rfl

/-- Standard Karras input scaling `(√(σ ^ 2 + σ_data ^ 2))⁻¹`. -/
noncomputable def karrasInScale (σ_data σ : ℝ) : ℝ :=
  (Real.sqrt (σ ^ 2 + σ_data ^ 2))⁻¹

/-- Function-level unfolding of `karrasInScale`. -/
lemma karrasInScale_def (σ_data : ℝ) :
    karrasInScale σ_data = fun σ ↦ (Real.sqrt (σ ^ 2 + σ_data ^ 2))⁻¹ := rfl

/-- Pointwise evaluation of `karrasInScale`. -/
@[simp, grind =]
lemma karrasInScale_apply (σ_data σ : ℝ) :
    karrasInScale σ_data σ = (Real.sqrt (σ ^ 2 + σ_data ^ 2))⁻¹ := rfl

/-- At zero noise `σ = 0` with `σ_data ≠ 0`, the Karras skip scaling equals `1`. -/
theorem karrasSkipScale_zero {σ_data : ℝ} (hσ : σ_data ≠ 0) :
    karrasSkipScale σ_data 0 = 1 := by
  have hsq : σ_data ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  simp [hsq]

/-- At zero noise `σ = 0`, the Karras output scaling vanishes identically. -/
theorem karrasOutScale_zero (σ_data : ℝ) : karrasOutScale σ_data 0 = 0 := by
  simp

/-- At zero noise `σ = 0` with `0 < σ_data`, the Karras input scaling equals `σ_data⁻¹`. -/
theorem karrasInScale_zero {σ_data : ℝ} (hσ : 0 < σ_data) :
    karrasInScale σ_data 0 = σ_data⁻¹ := by
  simp [Real.sqrt_sq hσ.le]

/-- Exact zero-noise skip identity: for `σ_data ≠ 0`, the Karras-preconditioned EDM denoiser
reduces identically to `z` at `σ = 0` for every backbone `F`. -/
theorem edmDenoiser_karras_zero {σ_data : ℝ} (hσ : σ_data ≠ 0) (F : E → ℝ → E) (z : E) :
    edmDenoiser (karrasSkipScale σ_data) (karrasOutScale σ_data) (karrasInScale σ_data) F z 0 =
      z := by
  rw [edmDenoiser_apply, karrasSkipScale_zero hσ, karrasOutScale_zero, one_smul, zero_smul,
    add_zero]

/-- Unit-variance input normalization of `karrasInScale`: when `σ_data ≠ 0`, scaling a noisy signal
of total variance `σ_data ^ 2 + σ ^ 2` by `karrasInScale σ_data σ` yields unit variance. -/
theorem karrasInScale_sq_mul_var {σ_data : ℝ} (hσ : σ_data ≠ 0) (σ : ℝ) :
    (karrasInScale σ_data σ) ^ 2 * (σ_data ^ 2 + σ ^ 2) = 1 := by
  have hpos : 0 < σ ^ 2 + σ_data ^ 2 := by
    have hsq : 0 < σ_data ^ 2 := sq_pos_of_ne_zero hσ
    positivity
  rw [karrasInScale_apply, inv_pow, Real.sq_sqrt hpos.le, add_comm (σ_data ^ 2) (σ ^ 2),
    inv_mul_cancel₀ hpos.ne']

/-- Effective target variance preservation of Karras preconditioning: when `σ_data ≠ 0`, the sum of
the skip-scaled variance and squared output scale equals `σ_data ^ 2` for every noise level `σ`. -/
theorem karrasSkipScale_outScale_var_eq {σ_data : ℝ} (hσ : σ_data ≠ 0) (σ : ℝ) :
    (karrasSkipScale σ_data σ) ^ 2 * (σ_data ^ 2 + σ ^ 2) + (karrasOutScale σ_data σ) ^ 2 =
      σ_data ^ 2 := by
  have hpos : 0 < σ ^ 2 + σ_data ^ 2 := by
    have hsq : 0 < σ_data ^ 2 := sq_pos_of_ne_zero hσ
    positivity
  rw [karrasSkipScale_apply, karrasOutScale_apply, div_pow, div_pow, Real.sq_sqrt hpos.le]
  have hne : σ ^ 2 + σ_data ^ 2 ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

end Preconditioning

/-! ### Noise Perturbation, Denoising Training Loss, and Score Direction -/

section TrainingAndDirection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Additive noise perturbation `z₀ + σ • ε` corrupting clean signal `z₀` at noise level `σ`. -/
def edmNoisySample (z₀ ε : E) (σ : ℝ) : E :=
  z₀ + σ • ε

/-- Function-level unfolding of `edmNoisySample`. -/
lemma edmNoisySample_def (z₀ ε : E) :
    edmNoisySample z₀ ε = fun σ ↦ z₀ + σ • ε := rfl

/-- Pointwise evaluation of `edmNoisySample`. -/
@[simp, grind =]
lemma edmNoisySample_apply (z₀ ε : E) (σ : ℝ) :
    edmNoisySample z₀ ε σ = z₀ + σ • ε := rfl

/-- At zero noise `σ = 0`, `edmNoisySample` leaves the clean signal `z₀` unchanged. -/
theorem edmNoisySample_zero (z₀ ε : E) : edmNoisySample z₀ ε 0 = z₀ := by
  simp

/-- Pointwise weighted squared denoising error `w σ * ‖D (z₀ + σ • ε) σ - z₀‖ ^ 2`. -/
noncomputable def edmPointwiseLoss (w : ℝ → ℝ) (D : E → ℝ → E) (z₀ ε : E) (σ : ℝ) : ℝ :=
  w σ * ‖D (edmNoisySample z₀ ε σ) σ - z₀‖ ^ 2

/-- Function-level unfolding of `edmPointwiseLoss`. -/
lemma edmPointwiseLoss_def (w : ℝ → ℝ) (D : E → ℝ → E) :
    edmPointwiseLoss w D = fun z₀ ε σ ↦ w σ * ‖D (edmNoisySample z₀ ε σ) σ - z₀‖ ^ 2 := rfl

/-- Pointwise evaluation of `edmPointwiseLoss`. -/
@[simp, grind =]
lemma edmPointwiseLoss_apply (w : ℝ → ℝ) (D : E → ℝ → E) (z₀ ε : E) (σ : ℝ) :
    edmPointwiseLoss w D z₀ ε σ = w σ * ‖D (edmNoisySample z₀ ε σ) σ - z₀‖ ^ 2 := rfl

/-- Pointwise nonnegativity of `edmPointwiseLoss` whenever `0 ≤ w σ`. -/
theorem edmPointwiseLoss_nonneg {w : ℝ → ℝ} (D : E → ℝ → E) (z₀ ε : E) {σ : ℝ} (hw : 0 ≤ w σ) :
    0 ≤ edmPointwiseLoss w D z₀ ε σ := by
  rw [edmPointwiseLoss_apply]
  positivity

/-- Expected weighted EDM denoising objective over a joint measure `μ` on `(z₀, ε, σ) ∈ E × E × ℝ`.
-/
noncomputable def edmExpectedLoss [MeasurableSpace E] (μ : Measure (E × E × ℝ)) (w : ℝ → ℝ)
    (D : E → ℝ → E) : ℝ :=
  ∫ p, edmPointwiseLoss w D p.1 p.2.1 p.2.2 ∂μ

/-- Function-level unfolding of `edmExpectedLoss`. -/
lemma edmExpectedLoss_def [MeasurableSpace E] (μ : Measure (E × E × ℝ)) (w : ℝ → ℝ) :
    edmExpectedLoss μ w = fun D ↦ ∫ p, edmPointwiseLoss w D p.1 p.2.1 p.2.2 ∂μ := rfl

/-- Evaluation of `edmExpectedLoss`. -/
@[simp, grind =]
lemma edmExpectedLoss_apply [MeasurableSpace E] (μ : Measure (E × E × ℝ)) (w : ℝ → ℝ)
    (D : E → ℝ → E) :
    edmExpectedLoss μ w D = ∫ p, edmPointwiseLoss w D p.1 p.2.1 p.2.2 ∂μ := rfl

/-- Nonnegativity of the expected EDM training loss whenever the weight function satisfies
`∀ σ, 0 ≤ w σ`. -/
theorem edmExpectedLoss_nonneg [MeasurableSpace E] (μ : Measure (E × E × ℝ)) {w : ℝ → ℝ}
    (hw : ∀ σ, 0 ≤ w σ) (D : E → ℝ → E) :
    0 ≤ edmExpectedLoss μ w D :=
  integral_nonneg fun p ↦ edmPointwiseLoss_nonneg D p.1 p.2.1 (hw p.2.2)

/-- Fubini factorization of `edmExpectedLoss` over an independent product distribution
`μ_z.prod (μ_ε.prod μ_σ)` on `E × (E × ℝ)`. -/
theorem edmExpectedLoss_prod [MeasurableSpace E] (μ_z μ_ε : Measure E) (μ_σ : Measure ℝ)
    [SFinite μ_z] [SFinite μ_ε] [SFinite μ_σ] (w : ℝ → ℝ) (D : E → ℝ → E)
    (hint : Integrable (fun p : E × E × ℝ ↦ edmPointwiseLoss w D p.1 p.2.1 p.2.2)
      (μ_z.prod (μ_ε.prod μ_σ))) :
    edmExpectedLoss (μ_z.prod (μ_ε.prod μ_σ)) w D =
      ∫ z₀, (∫ ε, (∫ σ, edmPointwiseLoss w D z₀ ε σ ∂μ_σ) ∂μ_ε) ∂μ_z := by
  rw [edmExpectedLoss_apply, integral_prod _ hint]
  refine integral_congr_ae (hint.prod_right_ae.mono fun z₀ hz₀ ↦ ?_)
  exact integral_prod _ hz₀

/-- Score-approximating EDM ODE drift direction `σ⁻¹ • (z - D z σ)`. -/
noncomputable def edmUpdateDir (D : E → ℝ → E) (z : E) (σ : ℝ) : E :=
  σ⁻¹ • (z - D z σ)

/-- Function-level unfolding of `edmUpdateDir`. -/
lemma edmUpdateDir_def (D : E → ℝ → E) :
    edmUpdateDir D = fun z σ ↦ σ⁻¹ • (z - D z σ) := rfl

/-- Pointwise evaluation of `edmUpdateDir`. -/
@[simp, grind =]
lemma edmUpdateDir_apply (D : E → ℝ → E) (z : E) (σ : ℝ) :
    edmUpdateDir D z σ = σ⁻¹ • (z - D z σ) := rfl

end TrainingAndDirection

/-! ### Exact Gaussian Tweedie–Wiener MMSE Denoiser and Marginal Score Identity -/

section TweedieWiener
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact Bayes--Wiener linear denoiser `(τ ^ 2 / (τ ^ 2 + σ ^ 2)) • z` for an isotropic Gaussian
prior of standard deviation `τ` corrupted at noise level `σ`. -/
noncomputable def wienerDenoiser (τ : ℝ) (z : E) (σ : ℝ) : E :=
  (τ ^ 2 / (τ ^ 2 + σ ^ 2)) • z

/-- Function-level unfolding of `wienerDenoiser`. -/
lemma wienerDenoiser_def (τ : ℝ) :
    wienerDenoiser (E := E) τ = fun z σ ↦ (τ ^ 2 / (τ ^ 2 + σ ^ 2)) • z := rfl

/-- Pointwise evaluation of `wienerDenoiser`. -/
@[simp, grind =]
lemma wienerDenoiser_apply (τ : ℝ) (z : E) (σ : ℝ) :
    wienerDenoiser τ z σ = (τ ^ 2 / (τ ^ 2 + σ ^ 2)) • z := rfl

/-- Marginal Gaussian log-density score `-((τ ^ 2 + σ ^ 2)⁻¹) • z` at total variance
`τ ^ 2 + σ ^ 2`. -/
noncomputable def gaussianMarginalScore (τ : ℝ) (z : E) (σ : ℝ) : E :=
  -((τ ^ 2 + σ ^ 2)⁻¹) • z

/-- Function-level unfolding of `gaussianMarginalScore`. -/
lemma gaussianMarginalScore_def (τ : ℝ) :
    gaussianMarginalScore (E := E) τ = fun z σ ↦ -((τ ^ 2 + σ ^ 2)⁻¹) • z := rfl

/-- Pointwise evaluation of `gaussianMarginalScore`. -/
@[simp, grind =]
lemma gaussianMarginalScore_apply (τ : ℝ) (z : E) (σ : ℝ) :
    gaussianMarginalScore τ z σ = -((τ ^ 2 + σ ^ 2)⁻¹) • z := rfl

/-- Exact proportionality between the EDM update direction of `wienerDenoiser τ` and the marginal
Gaussian score: `d(z, σ) = (-σ) • ∇_z log p_σ(z)`. -/
theorem edmUpdateDir_wienerDenoiser (τ : ℝ) (z : E) (σ : ℝ) :
    edmUpdateDir (wienerDenoiser τ) z σ = -σ • gaussianMarginalScore τ z σ := by
  by_cases hσ : σ = 0
  · simp [hσ]
  · have hpos : 0 < τ ^ 2 + σ ^ 2 := by
      have hsq : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
      positivity
    rw [edmUpdateDir_apply, wienerDenoiser_apply, gaussianMarginalScore_apply]
    have hsub : z - (τ ^ 2 / (τ ^ 2 + σ ^ 2)) • z = (1 - τ ^ 2 / (τ ^ 2 + σ ^ 2)) • z := by
      rw [sub_smul, one_smul]
    rw [hsub]
    simp only [neg_smul, smul_neg, smul_smul, neg_mul, neg_neg]
    congr 1
    have hne : τ ^ 2 + σ ^ 2 ≠ 0 := hpos.ne'
    field_simp [hσ, hne]
    ring

/-- Convolution of a centered Gaussian prior `gaussianReal 0 ⟨τ^2, _⟩` with scaled unit Gaussian
noise `(gaussianReal 0 1).map (σ * ·)` yields the marginal law `gaussianReal 0 ⟨τ^2 + σ^2, _⟩`. -/
theorem gaussianNoisyMarginal_eq (τ σ : ℝ) :
    (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) ∗ ((gaussianReal 0 1).map (σ * ·)) =
      gaussianReal 0 ⟨τ ^ 2 + σ ^ 2, by positivity⟩ := by
  let vτ : ℝ≥0 := ⟨τ ^ 2, sq_nonneg τ⟩
  let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hmap : (gaussianReal 0 1).map (σ * ·) = gaussianReal 0 vσ := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
  change (gaussianReal 0 vτ) ∗ ((gaussianReal 0 1).map (σ * ·)) =
    gaussianReal 0 ⟨τ ^ 2 + σ ^ 2, by positivity⟩
  rw [hmap, gaussianReal_conv_gaussianReal, add_zero]
  congr 1

/-- Exact score identity on `ℝ`: when `τ ^ 2 + σ ^ 2 ≠ 0`, `gaussianMarginalScore τ z σ` is the
derivative of the marginal log-density `x ↦ log (gaussianPDFReal 0 ⟨τ^2 + σ^2, _⟩ x)` at `z`. -/
theorem hasDerivAt_log_gaussianPDFReal_marginal {τ σ : ℝ} (hv : τ ^ 2 + σ ^ 2 ≠ 0) (z : ℝ) :
    HasDerivAt (fun x ↦ Real.log (gaussianPDFReal 0 ⟨τ ^ 2 + σ ^ 2, by positivity⟩ x))
      (gaussianMarginalScore τ z σ) z := by
  let v : ℝ≥0 := ⟨τ ^ 2 + σ ^ 2, by positivity⟩
  have hv0 : v ≠ 0 := by
    intro h
    exact hv (congrArg NNReal.toReal h)
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne v.2 hv.symm
    positivity
  have hlog_eq : (fun x : ℝ ↦ Real.log (gaussianPDFReal 0 v x)) =
      fun x : ℝ ↦ Real.log ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) + -(x ^ 2) / (2 * (v : ℝ)) := by
    ext x
    rw [gaussianPDFReal, sub_zero, Real.log_mul hc_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
  change HasDerivAt (fun x ↦ Real.log (gaussianPDFReal 0 v x)) (gaussianMarginalScore τ z σ) z
  rw [hlog_eq]
  have hquad : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / (2 * (v : ℝ)))
      (-(2 * z) / (2 * (v : ℝ))) z := by
    simpa using (((hasDerivAt_pow 2 z).neg).div_const (2 * (v : ℝ)))
  have hsum := (hasDerivAt_const z (Real.log ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹))).add hquad
  convert hsum using 1
  rw [gaussianMarginalScore_apply, smul_eq_mul, zero_add]
  change -((v : ℝ)⁻¹) * z = -(2 * z) / (2 * (v : ℝ))
  field_simp [hv]

/-- Evaluation of `deriv` of the marginal Gaussian log-density on `ℝ`. -/
theorem deriv_log_gaussianPDFReal_marginal {τ σ : ℝ} (hv : τ ^ 2 + σ ^ 2 ≠ 0) (z : ℝ) :
    deriv (fun x ↦ Real.log (gaussianPDFReal 0 ⟨τ ^ 2 + σ ^ 2, by positivity⟩ x)) z =
      gaussianMarginalScore τ z σ :=
  (hasDerivAt_log_gaussianPDFReal_marginal hv z).deriv

private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

private lemma integrable_sq_gaussianReal_zero (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq

private lemma integrable_id_gaussianReal_zero (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl

/-- Closed-form expected squared denoising error on `ℝ` for any linear estimator `z ↦ c * z` under
prior `z₀ ~ N(0, τ^2)` and independent additive noise `σ * ε` with `ε ~ N(0, 1)`. -/
theorem gaussianLinearDenoisingMSE_eq (τ σ c : ℝ) :
    (∫ z₀ : ℝ, (∫ ε : ℝ, (c * (z₀ + σ * ε) - z₀) ^ 2 ∂gaussianReal 0 1)
      ∂gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) = (c - 1) ^ 2 * τ ^ 2 + c ^ 2 * σ ^ 2 := by
  have h_inner : ∀ z₀ : ℝ,
      (∫ ε : ℝ, (c * (z₀ + σ * ε) - z₀) ^ 2 ∂gaussianReal 0 1) =
        (c - 1) ^ 2 * z₀ ^ 2 + c ^ 2 * σ ^ 2 := by
    intro z₀
    have hexp : (fun ε : ℝ ↦ (c * (z₀ + σ * ε) - z₀) ^ 2) =
        fun ε : ℝ ↦ ((c - 1) ^ 2 * z₀ ^ 2 + 2 * (c - 1) * z₀ * c * σ * ε) +
          (c ^ 2 * σ ^ 2) * ε ^ 2 := by
      ext ε; ring
    have hi1 : Integrable (fun _ : ℝ ↦ (c - 1) ^ 2 * z₀ ^ 2) (gaussianReal 0 1) :=
      integrable_const _
    have hi2 : Integrable (fun ε : ℝ ↦ 2 * (c - 1) * z₀ * c * σ * ε) (gaussianReal 0 1) :=
      (integrable_id_gaussianReal_zero 1).const_mul _
    have hi12 : Integrable (fun ε : ℝ ↦ (c - 1) ^ 2 * z₀ ^ 2 + 2 * (c - 1) * z₀ * c * σ * ε)
        (gaussianReal 0 1) := hi1.add hi2
    have hi3 : Integrable (fun ε : ℝ ↦ (c ^ 2 * σ ^ 2) * ε ^ 2) (gaussianReal 0 1) :=
      (integrable_sq_gaussianReal_zero 1).const_mul _
    rw [hexp, integral_add hi12 hi3, integral_add hi1 hi2, integral_const,
      integral_const_mul, integral_id_gaussianReal, integral_const_mul,
      integral_sq_gaussianReal_zero]
    simp
  simp_rw [h_inner]
  let vτ : ℝ≥0 := ⟨τ ^ 2, sq_nonneg τ⟩
  have hz1 : Integrable (fun z₀ : ℝ ↦ (c - 1) ^ 2 * z₀ ^ 2) (gaussianReal 0 vτ) :=
    (integrable_sq_gaussianReal_zero vτ).const_mul _
  have hz2 : Integrable (fun _ : ℝ ↦ c ^ 2 * σ ^ 2) (gaussianReal 0 vτ) :=
    integrable_const _
  change (∫ z₀ : ℝ, (c - 1) ^ 2 * z₀ ^ 2 + c ^ 2 * σ ^ 2 ∂gaussianReal 0 vτ) =
    (c - 1) ^ 2 * τ ^ 2 + c ^ 2 * σ ^ 2
  rw [integral_add hz1 hz2, integral_const_mul, integral_sq_gaussianReal_zero, integral_const,
    probReal_univ, one_smul]
  change (c - 1) ^ 2 * τ ^ 2 + c ^ 2 * σ ^ 2 = (c - 1) ^ 2 * τ ^ 2 + c ^ 2 * σ ^ 2
  rfl

/-- Completion-of-squares decomposition of the Gaussian linear denoising MSE around the optimal
Bayes--Wiener gain `τ ^ 2 / (τ ^ 2 + σ ^ 2)`. -/
theorem gaussianLinearDenoisingMSE_decomp {τ σ : ℝ} (hv : τ ^ 2 + σ ^ 2 ≠ 0) (c : ℝ) :
    (∫ z₀ : ℝ, (∫ ε : ℝ, (c * (z₀ + σ * ε) - z₀) ^ 2 ∂gaussianReal 0 1)
      ∂gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) =
      τ ^ 2 * σ ^ 2 / (τ ^ 2 + σ ^ 2) +
        (τ ^ 2 + σ ^ 2) * (c - τ ^ 2 / (τ ^ 2 + σ ^ 2)) ^ 2 := by
  rw [gaussianLinearDenoisingMSE_eq]
  field_simp [hv]
  ring

/-- The Bayes--Wiener denoiser attains exact minimum mean-square error
`τ ^ 2 * σ ^ 2 / (τ ^ 2 + σ ^ 2)` on `ℝ`. -/
theorem wienerDenoiser_mmse_eq {τ σ : ℝ} (hv : τ ^ 2 + σ ^ 2 ≠ 0) :
    (∫ z₀ : ℝ, (∫ ε : ℝ, (wienerDenoiser τ (z₀ + σ * ε) σ - z₀) ^ 2 ∂gaussianReal 0 1)
      ∂gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) = τ ^ 2 * σ ^ 2 / (τ ^ 2 + σ ^ 2) := by
  simp only [wienerDenoiser_apply, smul_eq_mul]
  rw [gaussianLinearDenoisingMSE_decomp hv]
  simp

/-- Global MMSE optimality of the Bayes--Wiener denoiser among all linear estimators `z ↦ c * z`
under `gaussianReal`. -/
theorem wienerDenoiser_mmse_le {τ σ : ℝ} (hv : τ ^ 2 + σ ^ 2 ≠ 0) (c : ℝ) :
    τ ^ 2 * σ ^ 2 / (τ ^ 2 + σ ^ 2) ≤
      ∫ z₀ : ℝ, (∫ ε : ℝ, (c * (z₀ + σ * ε) - z₀) ^ 2 ∂gaussianReal 0 1)
        ∂gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩ := by
  rw [gaussianLinearDenoisingMSE_decomp hv]
  have hnonneg : 0 ≤ (τ ^ 2 + σ ^ 2) * (c - τ ^ 2 / (τ ^ 2 + σ ^ 2)) ^ 2 := by positivity
  linarith

/-- Unique linear MMSE optimality: when `0 < τ ^ 2 + σ ^ 2`, a linear estimator `z ↦ c * z` attains
the minimum denoising MSE `τ ^ 2 * σ ^ 2 / (τ ^ 2 + σ ^ 2)` if and only if
`c = τ ^ 2 / (τ ^ 2 + σ ^ 2)`. -/
theorem wienerDenoiser_mmse_eq_iff {τ σ : ℝ} (hv : 0 < τ ^ 2 + σ ^ 2) (c : ℝ) :
    (∫ z₀ : ℝ, (∫ ε : ℝ, (c * (z₀ + σ * ε) - z₀) ^ 2 ∂gaussianReal 0 1)
      ∂gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) = τ ^ 2 * σ ^ 2 / (τ ^ 2 + σ ^ 2) ↔
      c = τ ^ 2 / (τ ^ 2 + σ ^ 2) := by
  rw [gaussianLinearDenoisingMSE_decomp hv.ne']
  constructor
  · intro h
    have hmul : (τ ^ 2 + σ ^ 2) * (c - τ ^ 2 / (τ ^ 2 + σ ^ 2)) ^ 2 = 0 := by linarith
    have hsq : (c - τ ^ 2 / (τ ^ 2 + σ ^ 2)) ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hv.ne'
    linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl
    simp

/-- Multivariate Euclidean MMSE optimality: for any finite index set `ι` and coordinatewise linear
gains `c : ι → ℝ`, the expected squared `EuclideanSpace ℝ ι` error summed across coordinates is
minimized by `wienerDenoiser τ` with total MMSE `(Fintype.card ι) * (τ^2 * σ^2 / (τ^2 + σ^2))`. -/
theorem wienerDenoiser_euclidean_mmse_le {ι : Type*} [Fintype ι] {τ σ : ℝ}
    (hv : τ ^ 2 + σ ^ 2 ≠ 0) (c : ι → ℝ) :
    (Fintype.card ι : ℝ) * (τ ^ 2 * σ ^ 2 / (τ ^ 2 + σ ^ 2)) ≤
      ∑ j : ι, ∫ z₀ : ℝ, (∫ ε : ℝ, (c j * (z₀ + σ * ε) - z₀) ^ 2 ∂gaussianReal 0 1)
        ∂gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩ := by
  calc
    (Fintype.card ι : ℝ) * (τ ^ 2 * σ ^ 2 / (τ ^ 2 + σ ^ 2))
      = ∑ _j : ι, (τ ^ 2 * σ ^ 2 / (τ ^ 2 + σ ^ 2)) := by simp
    _ ≤ ∑ j : ι, ∫ z₀ : ℝ, (∫ ε : ℝ, (c j * (z₀ + σ * ε) - z₀) ^ 2 ∂gaussianReal 0 1)
          ∂gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩ :=
      Finset.sum_le_sum fun j _ ↦ wienerDenoiser_mmse_le hv (c j)

end TweedieWiener

/-! ### Reverse-Indexed EDM Noise Schedules, Euler and Heun Samplers -/

section Samplers

/-- Reverse-indexed positive EDM noise schedule `0 < σ_0 < σ_1 < ... < σ_S`, so stepping backwards
from `s = S` down to `s = 0` traverses strictly decreasing noise levels `σ_S > ... > σ_0 > 0`. -/
def IsEDMNoiseSchedule (S : ℕ) (σ_sched : ℕ → ℝ) : Prop :=
  0 < σ_sched 0 ∧ ∀ s < S, σ_sched s < σ_sched (s + 1)

/-- Unfolding of `IsEDMNoiseSchedule`. -/
lemma isEDMNoiseSchedule_def (S : ℕ) (σ_sched : ℕ → ℝ) :
    IsEDMNoiseSchedule S σ_sched = (0 < σ_sched 0 ∧ ∀ s < S, σ_sched s < σ_sched (s + 1)) := rfl

/-- Characterization of `IsEDMNoiseSchedule`. -/
@[simp, grind =]
lemma isEDMNoiseSchedule_iff (S : ℕ) (σ_sched : ℕ → ℝ) :
    IsEDMNoiseSchedule S σ_sched ↔ 0 < σ_sched 0 ∧ ∀ s < S, σ_sched s < σ_sched (s + 1) :=
  Iff.rfl

/-- Strict monotonicity of `σ_sched` across `0 ≤ s₁ < s₂ ≤ S` under `IsEDMNoiseSchedule`. -/
theorem IsEDMNoiseSchedule.lt_of_lt {S : ℕ} {σ_sched : ℕ → ℝ} (h : IsEDMNoiseSchedule S σ_sched)
    {s₁ s₂ : ℕ} (hlt : s₁ < s₂) (hle : s₂ ≤ S) :
    σ_sched s₁ < σ_sched s₂ := by
  induction s₂ with
  | zero => exact absurd hlt (Nat.not_lt_zero s₁)
  | succ k ih =>
    have hkS : k < S := Nat.lt_of_succ_le hle
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hk
    · exact h.2 s₁ hkS
    · exact (ih hk hkS.le).trans (h.2 k hkS)

/-- Non-strict monotonicity of `σ_sched` across `0 ≤ s₁ ≤ s₂ ≤ S` under `IsEDMNoiseSchedule`. -/
theorem IsEDMNoiseSchedule.le_of_le {S : ℕ} {σ_sched : ℕ → ℝ} (h : IsEDMNoiseSchedule S σ_sched)
    {s₁ s₂ : ℕ} (hle₁ : s₁ ≤ s₂) (hle₂ : s₂ ≤ S) :
    σ_sched s₁ ≤ σ_sched s₂ := by
  rcases eq_or_lt_of_le hle₁ with rfl | hlt
  · exact le_rfl
  · exact (h.lt_of_lt hlt hle₂).le

/-- Strict positivity `0 < σ_sched s` for all `s ≤ S` under `IsEDMNoiseSchedule`. -/
theorem IsEDMNoiseSchedule.pos {S : ℕ} {σ_sched : ℕ → ℝ} (h : IsEDMNoiseSchedule S σ_sched)
    {s : ℕ} (hs : s ≤ S) :
    0 < σ_sched s :=
  h.1.trans_le (h.le_of_le (Nat.zero_le s) hs)

/-- Every schedule point `σ_sched s` (`s ≤ S`) is nonzero under `IsEDMNoiseSchedule`. -/
theorem IsEDMNoiseSchedule.ne_zero {S : ℕ} {σ_sched : ℕ → ℝ} (h : IsEDMNoiseSchedule S σ_sched)
    {s : ℕ} (hs : s ≤ S) :
    σ_sched s ≠ 0 :=
  (h.pos hs).ne'

/-- Under `IsEDMNoiseSchedule S σ_sched` with `1 ≤ S`, the endpoint contraction ratio
`σ_sched 0 / σ_sched S` lies strictly in `(0, 1)`. -/
theorem IsEDMNoiseSchedule.ratio_mem_Ioo {S : ℕ} {σ_sched : ℕ → ℝ}
    (h : IsEDMNoiseSchedule S σ_sched) (hS : 1 ≤ S) :
    σ_sched 0 / σ_sched S ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 : 0 < σ_sched 0 := h.1
  have hlt : σ_sched 0 < σ_sched S := h.lt_of_lt hS le_rfl
  have hS_pos : 0 < σ_sched S := h0.trans hlt
  exact ⟨div_pos h0 hS_pos, (div_lt_one hS_pos).mpr hlt⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single explicit Euler EDM step from noise level `σ_curr` to `σ_next`:
`z + (σ_next - σ_curr) • edmUpdateDir D z σ_curr`. -/
noncomputable def edmEulerStep (D : E → ℝ → E) (σ_next σ_curr : ℝ) (z : E) : E :=
  z + (σ_next - σ_curr) • edmUpdateDir D z σ_curr

/-- Function-level unfolding of `edmEulerStep`. -/
lemma edmEulerStep_def (D : E → ℝ → E) (σ_next σ_curr : ℝ) :
    edmEulerStep D σ_next σ_curr = fun z ↦ z + (σ_next - σ_curr) • edmUpdateDir D z σ_curr := rfl

/-- Pointwise evaluation of `edmEulerStep`. -/
@[simp, grind =]
lemma edmEulerStep_apply (D : E → ℝ → E) (σ_next σ_curr : ℝ) (z : E) :
    edmEulerStep D σ_next σ_curr z = z + (σ_next - σ_curr) • edmUpdateDir D z σ_curr := rfl

/-- Stepping directly to zero noise `σ_next = 0` from any `σ_curr ≠ 0` recovers the one-step
denoiser output `D z σ_curr`. -/
theorem edmEulerStep_zero_next (D : E → ℝ → E) {σ_curr : ℝ} (hσ : σ_curr ≠ 0) (z : E) :
    edmEulerStep D 0 σ_curr z = D z σ_curr := by
  rw [edmEulerStep_apply, edmUpdateDir_apply, zero_sub, smul_smul, neg_mul, mul_inv_cancel₀ hσ,
    neg_one_smul, neg_sub]
  abel

/-- Optional second-order Heun predictor-corrector EDM step from `σ_curr` to `σ_next`, falling back
to the Euler predictor at the terminal boundary `σ_next = 0` where `σ_next⁻¹` is undefined. -/
noncomputable def edmHeunStep (D : E → ℝ → E) (σ_next σ_curr : ℝ) (z : E) : E :=
  let d₁ := edmUpdateDir D z σ_curr
  let z_pred := z + (σ_next - σ_curr) • d₁
  if σ_next = 0 then z_pred
  else z + ((σ_next - σ_curr) / 2) • (d₁ + edmUpdateDir D z_pred σ_next)

/-- Function-level unfolding of `edmHeunStep`. -/
lemma edmHeunStep_def (D : E → ℝ → E) (σ_next σ_curr : ℝ) :
    edmHeunStep D σ_next σ_curr = fun z ↦
      let d₁ := edmUpdateDir D z σ_curr
      let z_pred := z + (σ_next - σ_curr) • d₁
      if σ_next = 0 then z_pred
      else z + ((σ_next - σ_curr) / 2) • (d₁ + edmUpdateDir D z_pred σ_next) := rfl

/-- Pointwise evaluation of `edmHeunStep`. -/
@[simp, grind =]
lemma edmHeunStep_apply (D : E → ℝ → E) (σ_next σ_curr : ℝ) (z : E) :
    edmHeunStep D σ_next σ_curr z =
      let d₁ := edmUpdateDir D z σ_curr
      let z_pred := z + (σ_next - σ_curr) • d₁
      if σ_next = 0 then z_pred
      else z + ((σ_next - σ_curr) / 2) • (d₁ + edmUpdateDir D z_pred σ_next) := rfl

/-- When `σ_next ≠ 0` and the EDM drift `edmUpdateDir D` agrees with an autonomous vector field
`V : E → E` at `σ_curr` and `σ_next`, `edmHeunStep` coincides with `heunStep V (σ_next - σ_curr)`
and `heunTableau.explicitStep V (σ_next - σ_curr)`. -/
theorem edmHeunStep_eq_heunStep {D : E → ℝ → E} {V : E → E} {σ_next σ_curr : ℝ}
    (hnext : σ_next ≠ 0) (hcurrV : ∀ x, edmUpdateDir D x σ_curr = V x)
    (hnextV : ∀ x, edmUpdateDir D x σ_next = V x) (z : E) :
    edmHeunStep D σ_next σ_curr z = heunStep V (σ_next - σ_curr) z := by
  rw [edmHeunStep_apply, ite_eq_right hnext, hcurrV, hnextV, heunStep_apply]

/-- Specialization of `edmHeunStep_eq_heunStep` to `D z σ = z - σ • V z` (`σ_curr ≠ 0`,
`σ_next ≠ 0`), connecting `edmHeunStep` directly to `heunStep` and `heunTableau.explicitStep`. -/
theorem edmHeunStep_autonomous_eq_heunStep (V : E → E) {σ_next σ_curr : ℝ} (hnext : σ_next ≠ 0)
    (hcurr : σ_curr ≠ 0) (z : E) :
    edmHeunStep (fun x σ ↦ x - σ • V x) σ_next σ_curr z =
      heunTableau.explicitStep V (σ_next - σ_curr) z := by
  rw [heunTableau_explicitStep_eq_heunStep]
  refine edmHeunStep_eq_heunStep hnext (fun x ↦ ?_) (fun x ↦ ?_) z
  · rw [edmUpdateDir_apply, sub_sub_self, smul_smul, inv_mul_cancel₀ hcurr, one_smul]
  · rw [edmUpdateDir_apply, sub_sub_self, smul_smul, inv_mul_cancel₀ hnext, one_smul]

/-- Tail-recursive multi-step Euler rollout stepping from `σ_sched k` down to `σ_sched 0`. -/
noncomputable def edmSamplerAux (D : E → ℝ → E) (σ_sched : ℕ → ℝ) : ℕ → E → E
  | 0, z => z
  | k + 1, z => edmSamplerAux D σ_sched k (edmEulerStep D (σ_sched k) (σ_sched (k + 1)) z)

/-- Base step `k = 0` of `edmSamplerAux`. -/
@[simp, grind =]
lemma edmSamplerAux_zero (D : E → ℝ → E) (σ_sched : ℕ → ℝ) (z : E) :
    edmSamplerAux D σ_sched 0 z = z := rfl

/-- Recursive step `k + 1` of `edmSamplerAux`. -/
@[simp, grind =]
lemma edmSamplerAux_succ (D : E → ℝ → E) (σ_sched : ℕ → ℝ) (k : ℕ) (z : E) :
    edmSamplerAux D σ_sched (k + 1) z =
      edmSamplerAux D σ_sched k (edmEulerStep D (σ_sched k) (σ_sched (k + 1)) z) := rfl

/-- Multi-step reverse-indexed EDM Euler prior operator mapping an initial sample `z` at noise
level `σ_sched S` down to `σ_sched 0` across `S` steps `s = S - 1, ..., 0`. -/
noncomputable def edmSampler (D : E → ℝ → E) (σ_sched : ℕ → ℝ) (S : ℕ) (z : E) : E :=
  edmSamplerAux D σ_sched S z

/-- Function-level unfolding of `edmSampler`. -/
lemma edmSampler_def (D : E → ℝ → E) (σ_sched : ℕ → ℝ) (S : ℕ) :
    edmSampler D σ_sched S = edmSamplerAux D σ_sched S := rfl

/-- Base case `S = 0` of `edmSampler`. -/
@[simp, grind =]
lemma edmSampler_zero (D : E → ℝ → E) (σ_sched : ℕ → ℝ) (z : E) :
    edmSampler D σ_sched 0 z = z := rfl

/-- Step recursion `S = k + 1` of `edmSampler`. -/
@[simp, grind =]
lemma edmSampler_succ (D : E → ℝ → E) (σ_sched : ℕ → ℝ) (k : ℕ) (z : E) :
    edmSampler D σ_sched (k + 1) z =
      edmSampler D σ_sched k (edmEulerStep D (σ_sched k) (σ_sched (k + 1)) z) := rfl

/-- Tail-recursive multi-step Heun rollout stepping from `σ_sched k` down to `σ_sched 0`. -/
noncomputable def edmHeunSamplerAux (D : E → ℝ → E) (σ_sched : ℕ → ℝ) : ℕ → E → E
  | 0, z => z
  | k + 1, z => edmHeunSamplerAux D σ_sched k (edmHeunStep D (σ_sched k) (σ_sched (k + 1)) z)

/-- Base step `k = 0` of `edmHeunSamplerAux`. -/
@[simp, grind =]
lemma edmHeunSamplerAux_zero (D : E → ℝ → E) (σ_sched : ℕ → ℝ) (z : E) :
    edmHeunSamplerAux D σ_sched 0 z = z := rfl

/-- Recursive step `k + 1` of `edmHeunSamplerAux`. -/
@[simp, grind =]
lemma edmHeunSamplerAux_succ (D : E → ℝ → E) (σ_sched : ℕ → ℝ) (k : ℕ) (z : E) :
    edmHeunSamplerAux D σ_sched (k + 1) z =
      edmHeunSamplerAux D σ_sched k (edmHeunStep D (σ_sched k) (σ_sched (k + 1)) z) := rfl

/-- Multi-step reverse-indexed second-order Heun EDM prior operator. -/
noncomputable def edmHeunSampler (D : E → ℝ → E) (σ_sched : ℕ → ℝ) (S : ℕ) (z : E) : E :=
  edmHeunSamplerAux D σ_sched S z

/-- Function-level unfolding of `edmHeunSampler`. -/
lemma edmHeunSampler_def (D : E → ℝ → E) (σ_sched : ℕ → ℝ) (S : ℕ) :
    edmHeunSampler D σ_sched S = edmHeunSamplerAux D σ_sched S := rfl

/-- Base case `S = 0` of `edmHeunSampler`. -/
@[simp, grind =]
lemma edmHeunSampler_zero (D : E → ℝ → E) (σ_sched : ℕ → ℝ) (z : E) :
    edmHeunSampler D σ_sched 0 z = z := rfl

/-- Step recursion `S = k + 1` of `edmHeunSampler`. -/
@[simp, grind =]
lemma edmHeunSampler_succ (D : E → ℝ → E) (σ_sched : ℕ → ℝ) (k : ℕ) (z : E) :
    edmHeunSampler D σ_sched (k + 1) z =
      edmHeunSampler D σ_sched k (edmHeunStep D (σ_sched k) (σ_sched (k + 1)) z) := rfl

end Samplers

/-! ### Exact Telescoping Contraction on Affine and Subspace Manifold Projectors -/

section ManifoldContraction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate for an idempotent ray-invariant manifold projector `P : E → E`: every point along the
residual ray `t ↦ P z + t • (z - P z)` projects to the same clean footpoint `P z`. -/
def IsIdempotentRayProj (P : E → E) : Prop :=
  ∀ z : E, ∀ t : ℝ, P (P z + t • (z - P z)) = P z

/-- Unfolding of `IsIdempotentRayProj`. -/
lemma isIdempotentRayProj_def (P : E → E) :
    IsIdempotentRayProj P = (∀ z : E, ∀ t : ℝ, P (P z + t • (z - P z)) = P z) := rfl

/-- Characterization of `IsIdempotentRayProj`. -/
@[grind =]
lemma isIdempotentRayProj_iff (P : E → E) :
    IsIdempotentRayProj P ↔ ∀ z : E, ∀ t : ℝ, P (P z + t • (z - P z)) = P z := Iff.rfl

/-- Every ray-invariant projector is idempotent (`P (P z) = P z`). -/
theorem IsIdempotentRayProj.idem {P : E → E} (hP : IsIdempotentRayProj P) (z : E) :
    P (P z) = P z := by
  simpa using hP z 0

/-- Constant projection onto a single clean target `z_star` satisfies `IsIdempotentRayProj`. -/
theorem isIdempotentRayProj_const (z_star : E) : IsIdempotentRayProj (fun _ : E ↦ z_star) :=
  fun _ _ ↦ rfl

/-- Any idempotent linear map `L : E →ₗ[ℝ] E` satisfies `IsIdempotentRayProj`. -/
theorem isIdempotentRayProj_of_linear_idem (L : E →ₗ[ℝ] E) (hL : ∀ z, L (L z) = L z) :
    IsIdempotentRayProj L := by
  intro z t
  rw [map_add, map_smul, map_sub, hL z, sub_self, smul_zero, add_zero]

/-- Orthogonal projection `K.starProjection` onto any subspace `K` admitting an orthogonal
projection in a real inner-product space satisfies `IsIdempotentRayProj`. -/
theorem isIdempotentRayProj_starProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Submodule ℝ H) [K.HasOrthogonalProjection] :
    IsIdempotentRayProj (K.starProjection : H → H) :=
  isIdempotentRayProj_of_linear_idem K.starProjection.toLinearMap fun z ↦
    K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem z)

/-- Orthogonal projection `z ↦ z₀ + K.starProjection (z - z₀)` onto a translated affine subspace
`z₀ +ᵥ K` in a real inner-product space satisfies `IsIdempotentRayProj`. -/
theorem isIdempotentRayProj_affineStarProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (z₀ : H) (K : Submodule ℝ H) [K.HasOrthogonalProjection] :
    IsIdempotentRayProj (fun z : H ↦ z₀ + K.starProjection (z - z₀)) := by
  intro z t
  have hidem : K.starProjection (K.starProjection (z - z₀)) = K.starProjection (z - z₀) :=
    K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem (z - z₀))
  have hsub : z₀ + K.starProjection (z - z₀) +
      t • (z - (z₀ + K.starProjection (z - z₀))) - z₀ =
      K.starProjection (z - z₀) + t • ((z - z₀) - K.starProjection (z - z₀)) := by
    rw [sub_add_eq_sub_sub, add_assoc, add_sub_cancel_left]
  have hproj : K.starProjection
      (K.starProjection (z - z₀) + t • ((z - z₀) - K.starProjection (z - z₀))) =
      K.starProjection (z - z₀) := by
    rw [map_add, map_smul, map_sub K.starProjection (z - z₀), hidem, sub_self, smul_zero, add_zero]
  dsimp only
  rw [hsub, hproj]

/-- Exact single-step Euler formula for a noise-independent denoiser `D z _ = P z`: when
`σ_curr ≠ 0`, `edmEulerStep` rescales the off-manifold residual `z - P z` by `σ_next / σ_curr`. -/
theorem edmEulerStep_rayProj_eq (P : E → E) (σ_next : ℝ) {σ_curr : ℝ} (hcurr : σ_curr ≠ 0)
    (z : E) :
    edmEulerStep (fun x _ ↦ P x) σ_next σ_curr z =
      P z + (σ_next / σ_curr) • (z - P z) := by
  rw [edmEulerStep_apply, edmUpdateDir_apply, smul_smul]
  have hdecomp : z + ((σ_next - σ_curr) * σ_curr⁻¹) • (z - P z) =
      P z + (1 + (σ_next - σ_curr) * σ_curr⁻¹) • (z - P z) := by
    rw [add_smul, one_smul]
    abel
  rw [hdecomp]
  congr 2
  field_simp [hcurr]
  ring

/-- Footpoint invariance: `P` maps `edmEulerStep (fun x _ ↦ P x) σ_next σ_curr z` back to `P z`. -/
theorem proj_edmEulerStep_rayProj {P : E → E} (hP : IsIdempotentRayProj P)
    (σ_next σ_curr : ℝ) (z : E) :
    P (edmEulerStep (fun x _ ↦ P x) σ_next σ_curr z) = P z := by
  by_cases hcurr : σ_curr = 0
  · have hz : edmEulerStep (fun x _ ↦ P x) σ_next 0 z = P z + (1 : ℝ) • (z - P z) := by
      simp
    rw [hcurr, hz]
    exact hP z 1
  · rw [edmEulerStep_rayProj_eq P σ_next hcurr z]
    exact hP z (σ_next / σ_curr)

/-- On any ray-invariant manifold projector `P`, the predictor and corrector slopes are identical,
so `edmHeunStep` coincides identically with `edmEulerStep` whenever `σ_curr ≠ 0`. -/
theorem edmHeunStep_rayProj_eq_eulerStep {P : E → E} (hP : IsIdempotentRayProj P)
    (σ_next : ℝ) {σ_curr : ℝ} (hcurr : σ_curr ≠ 0) (z : E) :
    edmHeunStep (fun x _ ↦ P x) σ_next σ_curr z =
      edmEulerStep (fun x _ ↦ P x) σ_next σ_curr z := by
  rw [edmHeunStep_apply]
  dsimp only
  split_ifs with hnext
  · rfl
  · have hpred : z + (σ_next - σ_curr) • edmUpdateDir (fun x _ ↦ P x) z σ_curr =
        edmEulerStep (fun x _ ↦ P x) σ_next σ_curr z := rfl
    rw [hpred]
    have hslope : edmUpdateDir (fun x _ ↦ P x) (edmEulerStep (fun x _ ↦ P x) σ_next σ_curr z)
        σ_next = edmUpdateDir (fun x _ ↦ P x) z σ_curr := by
      rw [edmUpdateDir_apply, proj_edmEulerStep_rayProj hP, edmEulerStep_rayProj_eq P σ_next hcurr,
        add_sub_cancel_left, smul_smul, edmUpdateDir_apply]
      congr 1
      field_simp [hcurr, hnext]
    rw [hslope, edmEulerStep_apply, ← two_smul ℝ (edmUpdateDir (fun x _ ↦ P x) z σ_curr),
      smul_smul]
    congr 2
    ring

/-- Multi-step Heun and Euler EDM samplers agree identically on any ray-invariant projector `P`
whenever all schedule entries `s ≤ S` are nonzero. -/
theorem edmHeunSampler_rayProj_eq_edmSampler {P : E → E} (hP : IsIdempotentRayProj P)
    {σ_sched : ℕ → ℝ} {S : ℕ} (hσ : ∀ s ≤ S, σ_sched s ≠ 0) (z : E) :
    edmHeunSampler (fun x _ ↦ P x) σ_sched S z =
      edmSampler (fun x _ ↦ P x) σ_sched S z := by
  induction S generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [edmHeunSampler_succ, edmSampler_succ,
      edmHeunStep_rayProj_eq_eulerStep hP (σ_sched k) (hσ (k + 1) le_rfl) z]
    exact ih (fun s hs ↦ hσ s (Nat.le_succ_of_le hs)) _

/-- Multi-step footpoint invariance: `P (edmSampler (fun x _ ↦ P x) σ_sched S z) = P z` for every
step count `S` and schedule `σ_sched`. -/
theorem proj_edmSampler_rayProj {P : E → E} (hP : IsIdempotentRayProj P) (σ_sched : ℕ → ℝ)
    (S : ℕ) (z : E) :
    P (edmSampler (fun x _ ↦ P x) σ_sched S z) = P z := by
  induction S generalizing z with
  | zero => simp
  | succ k ih =>
    rw [edmSampler_succ, ih, proj_edmEulerStep_rayProj hP]

/-- Exact multi-step telescoping residual formula: when `∀ s ≤ S, σ_sched s ≠ 0`, `S` steps of
`edmSampler (fun x _ ↦ P x)` rescale the off-manifold residual `z - P z` by the telescoping product
`σ_sched 0 / σ_sched S`. -/
theorem edmSampler_rayProj_sub_proj {P : E → E} (hP : IsIdempotentRayProj P)
    {σ_sched : ℕ → ℝ} {S : ℕ} (hσ : ∀ s ≤ S, σ_sched s ≠ 0) (z : E) :
    edmSampler (fun x _ ↦ P x) σ_sched S z - P z =
      (σ_sched 0 / σ_sched S) • (z - P z) := by
  induction S generalizing z with
  | zero =>
    rw [edmSampler_zero, div_self (hσ 0 le_rfl), one_smul]
  | succ k ih =>
    let z' := edmEulerStep (fun x _ ↦ P x) (σ_sched k) (σ_sched (k + 1)) z
    have hPz' : P z' = P z := proj_edmEulerStep_rayProj hP (σ_sched k) (σ_sched (k + 1)) z
    have hz'_sub : z' - P z' = (σ_sched k / σ_sched (k + 1)) • (z - P z) := by
      rw [hPz']
      dsimp only [z']
      rw [edmEulerStep_rayProj_eq P (σ_sched k) (hσ (k + 1) le_rfl) z, add_sub_cancel_left]
    rw [edmSampler_succ, ← hPz', ih (fun s hs ↦ hσ s (Nat.le_succ_of_le hs)) z', hz'_sub,
      hPz', smul_smul]
    congr 1
    have hk_ne : σ_sched k ≠ 0 := hσ k (Nat.le_succ k)
    field_simp [hk_ne, hσ (k + 1) le_rfl]

/-- Closed-form decomposition of the multi-step EDM output into clean footpoint `P z` plus damped
residual `(σ_sched 0 / σ_sched S) • (z - P z)`. -/
theorem edmSampler_rayProj_eq {P : E → E} (hP : IsIdempotentRayProj P)
    {σ_sched : ℕ → ℝ} {S : ℕ} (hσ : ∀ s ≤ S, σ_sched s ≠ 0) (z : E) :
    edmSampler (fun x _ ↦ P x) σ_sched S z =
      P z + (σ_sched 0 / σ_sched S) • (z - P z) :=
  eq_add_of_sub_eq' (edmSampler_rayProj_sub_proj hP hσ z)

/-- Exact residual norm scaling `‖edmSampler ... z - P z‖ = |σ_sched 0 / σ_sched S| * ‖z - P z‖`.
-/
theorem norm_edmSampler_rayProj_sub_proj {P : E → E} (hP : IsIdempotentRayProj P)
    {σ_sched : ℕ → ℝ} {S : ℕ} (hσ : ∀ s ≤ S, σ_sched s ≠ 0) (z : E) :
    ‖edmSampler (fun x _ ↦ P x) σ_sched S z - P z‖ =
      |σ_sched 0 / σ_sched S| * ‖z - P z‖ := by
  rw [edmSampler_rayProj_sub_proj hP hσ z, norm_smul, Real.norm_eq_abs]

/-- Every clean manifold point `z` (`P z = z`) is an exact fixed point of `edmSampler`. -/
theorem edmSampler_fixed_of_clean (P : E → E) (σ_sched : ℕ → ℝ) (S : ℕ) {z : E} (hz : P z = z) :
    edmSampler (fun x _ ↦ P x) σ_sched S z = z := by
  induction S with
  | zero => rfl
  | succ k ih =>
    have hstep : edmEulerStep (fun x _ ↦ P x) (σ_sched k) (σ_sched (k + 1)) z = z := by
      rw [edmEulerStep_apply, edmUpdateDir_apply, hz, sub_self, smul_zero, smul_zero, add_zero]
    rw [edmSampler_succ, hstep, ih]

/-- Strict off-manifold artifact contraction: under `IsEDMNoiseSchedule S σ_sched` with `1 ≤ S`,
`edmSampler (fun x _ ↦ P x)` strictly contracts the off-manifold residual norm whenever `z ≠ P z`.
-/
theorem norm_edmSampler_rayProj_sub_proj_lt {P : E → E} (hP : IsIdempotentRayProj P)
    {σ_sched : ℕ → ℝ} {S : ℕ} (hsched : IsEDMNoiseSchedule S σ_sched) (hS : 1 ≤ S) {z : E}
    (hz : z ≠ P z) :
    ‖edmSampler (fun x _ ↦ P x) σ_sched S z - P z‖ < ‖z - P z‖ := by
  have hrat := hsched.ratio_mem_Ioo hS
  have hnorm_pos : 0 < ‖z - P z‖ := norm_sub_pos_iff.mpr hz
  rw [norm_edmSampler_rayProj_sub_proj hP (fun s hs ↦ hsched.ne_zero hs) z,
    abs_of_pos hrat.1]
  exact mul_lt_of_lt_one_left hnorm_pos hrat.2

/-- Hilbert-subspace structure-vs-artifact separation: for an admissible subspace `K` with
orthogonal projection `K.starProjection`, `edmSampler` preserves the in-subspace signal
`K.starProjection z` identically while damping the orthogonal artifact `Kᗮ.starProjection z` by
`σ_sched 0 / σ_sched S`. -/
theorem edmSampler_starProjection_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Submodule ℝ H) [K.HasOrthogonalProjection] {σ_sched : ℕ → ℝ} {S : ℕ}
    (hσ : ∀ s ≤ S, σ_sched s ≠ 0) (z : H) :
    edmSampler (fun x _ ↦ K.starProjection x) σ_sched S z =
      K.starProjection z + (σ_sched 0 / σ_sched S) • Kᗮ.starProjection z := by
  rw [K.starProjection_orthogonal_val z]
  exact edmSampler_rayProj_eq (isIdempotentRayProj_starProjection K) hσ z

end ManifoldContraction

/-! ### Adaptive Maximum-Noise Annealing and Karras Schedule Analysis -/

section KarrasSchedules

/-- Normalized inversion iteration coordinate `τ_i = (i + 1) / I`. -/
noncomputable def normalizedIterTau (I i : ℕ) : ℝ :=
  ((i : ℝ) + 1) / (I : ℝ)

/-- Function-level unfolding of `normalizedIterTau`. -/
lemma normalizedIterTau_def (I : ℕ) :
    normalizedIterTau I = fun i : ℕ ↦ ((i : ℝ) + 1) / (I : ℝ) := rfl

/-- Pointwise evaluation of `normalizedIterTau`. -/
@[simp, grind =]
lemma normalizedIterTau_apply (I i : ℕ) :
    normalizedIterTau I i = ((i : ℝ) + 1) / (I : ℝ) := rfl

/-- Linearly annealed maximum noise level `(1 - τ_i) * σ_init + τ_i * σ_final` at iteration `i`. -/
noncomputable def adaptiveSigmaMax (σ_init σ_final : ℝ) (I i : ℕ) : ℝ :=
  (1 - normalizedIterTau I i) * σ_init + normalizedIterTau I i * σ_final

/-- Function-level unfolding of `adaptiveSigmaMax`. -/
lemma adaptiveSigmaMax_def (σ_init σ_final : ℝ) (I : ℕ) :
    adaptiveSigmaMax σ_init σ_final I =
      fun i : ℕ ↦ (1 - normalizedIterTau I i) * σ_init + normalizedIterTau I i * σ_final := rfl

/-- Pointwise evaluation of `adaptiveSigmaMax`. -/
@[simp, grind =]
lemma adaptiveSigmaMax_apply (σ_init σ_final : ℝ) (I i : ℕ) :
    adaptiveSigmaMax σ_init σ_final I i =
      (1 - normalizedIterTau I i) * σ_init + normalizedIterTau I i * σ_final := rfl

/-- For `0 < I` and `σ_final < σ_init`, `adaptiveSigmaMax σ_init σ_final I` is strictly decreasing
in the iteration index `i`. -/
theorem adaptiveSigmaMax_strictAnti {σ_init σ_final : ℝ} {I : ℕ} (hI : 0 < I)
    (hσ : σ_final < σ_init) {i₁ i₂ : ℕ} (hi : i₁ < i₂) :
    adaptiveSigmaMax σ_init σ_final I i₂ < adaptiveSigmaMax σ_init σ_final I i₁ := by
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI
  have htau : normalizedIterTau I i₁ < normalizedIterTau I i₂ := by
    rw [normalizedIterTau_apply, normalizedIterTau_apply]
    exact div_lt_div_of_pos_right (by exact_mod_cast Nat.add_lt_add_right hi 1) hI_pos
  have hdiff : adaptiveSigmaMax σ_init σ_final I i₁ - adaptiveSigmaMax σ_init σ_final I i₂ =
      (normalizedIterTau I i₂ - normalizedIterTau I i₁) * (σ_init - σ_final) := by
    rw [adaptiveSigmaMax_apply, adaptiveSigmaMax_apply]
    ring
  have hpos : 0 < (normalizedIterTau I i₂ - normalizedIterTau I i₁) * (σ_init - σ_final) :=
    mul_pos (sub_pos.mpr htau) (sub_pos.mpr hσ)
  linarith

/-- For every iteration `i < I` (`σ_final < σ_init`), `adaptiveSigmaMax` lies in `[σ_final, σ_init)`
with strict upper bound `< σ_init`. -/
theorem adaptiveSigmaMax_mem_Ico {σ_init σ_final : ℝ} {I i : ℕ} (hσ : σ_final < σ_init)
    (hi : i < I) :
    adaptiveSigmaMax σ_init σ_final I i ∈ Set.Ico σ_final σ_init := by
  have hI : 0 < I := Nat.zero_lt_of_lt hi
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI
  have htau_pos : 0 < normalizedIterTau I i := by
    rw [normalizedIterTau_apply]
    positivity
  have htau_le : normalizedIterTau I i ≤ 1 := by
    rw [normalizedIterTau_apply, div_le_one hI_pos]
    exact_mod_cast Nat.succ_le_of_lt hi
  refine ⟨?_, ?_⟩
  · have hsub : adaptiveSigmaMax σ_init σ_final I i - σ_final =
        (1 - normalizedIterTau I i) * (σ_init - σ_final) := by
      rw [adaptiveSigmaMax_apply]
      ring
    have hnonneg : 0 ≤ (1 - normalizedIterTau I i) * (σ_init - σ_final) :=
      mul_nonneg (sub_nonneg.mpr htau_le) (sub_pos.mpr hσ).le
    linarith
  · have hsub : σ_init - adaptiveSigmaMax σ_init σ_final I i =
        normalizedIterTau I i * (σ_init - σ_final) := by
      rw [adaptiveSigmaMax_apply]
      ring
    have hpos : 0 < normalizedIterTau I i * (σ_init - σ_final) :=
      mul_pos htau_pos (sub_pos.mpr hσ)
    linarith

/-- At the final iteration `i = I - 1` (`0 < I`), `adaptiveSigmaMax` equals `σ_final`. -/
theorem adaptiveSigmaMax_last (σ_init σ_final : ℝ) {I : ℕ} (hI : 0 < I) :
    adaptiveSigmaMax σ_init σ_final I (I - 1) = σ_final := by
  have hI_ne : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.ne'
  have hcast : ((I - 1 : ℕ) : ℝ) + 1 = (I : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hI
  rw [adaptiveSigmaMax_apply, normalizedIterTau_apply, hcast, div_self hI_ne]
  ring

/-- Verbatim forward-indexed Karras formula
`(σ_max_now ^ (1 / ρ) + (s / S) * (σ_min ^ (1 / ρ) - σ_max_now ^ (1 / ρ))) ^ ρ`. -/
noncomputable def literalKarrasSigma (σ_max_now σ_min ρ : ℝ) (S s : ℕ) : ℝ :=
  (σ_max_now ^ (1 / ρ) + ((s : ℝ) / (S : ℝ)) * (σ_min ^ (1 / ρ) - σ_max_now ^ (1 / ρ))) ^ ρ

/-- Function-level unfolding of `literalKarrasSigma`. -/
lemma literalKarrasSigma_def (σ_max_now σ_min ρ : ℝ) (S : ℕ) :
    literalKarrasSigma σ_max_now σ_min ρ S = fun s : ℕ ↦
      (σ_max_now ^ (1 / ρ) +
        ((s : ℝ) / (S : ℝ)) * (σ_min ^ (1 / ρ) - σ_max_now ^ (1 / ρ))) ^ ρ :=
  rfl

/-- Pointwise evaluation of `literalKarrasSigma`. -/
@[simp, grind =]
lemma literalKarrasSigma_apply (σ_max_now σ_min ρ : ℝ) (S s : ℕ) :
    literalKarrasSigma σ_max_now σ_min ρ S s =
      (σ_max_now ^ (1 / ρ) +
        ((s : ℝ) / (S : ℝ)) * (σ_min ^ (1 / ρ) - σ_max_now ^ (1 / ρ))) ^ ρ :=
  rfl

/-- Repaired reverse-indexed Karras noise schedule
`(σ_min ^ (1 / ρ) + (s / S) * (σ_max_now ^ (1 / ρ) - σ_min ^ (1 / ρ))) ^ ρ` matching
`σ_0 = σ_min < ... < σ_S = σ_max_now`. -/
noncomputable def repairedKarrasSigma (σ_max_now σ_min ρ : ℝ) (S s : ℕ) : ℝ :=
  (σ_min ^ (1 / ρ) + ((s : ℝ) / (S : ℝ)) * (σ_max_now ^ (1 / ρ) - σ_min ^ (1 / ρ))) ^ ρ

/-- Function-level unfolding of `repairedKarrasSigma`. -/
lemma repairedKarrasSigma_def (σ_max_now σ_min ρ : ℝ) (S : ℕ) :
    repairedKarrasSigma σ_max_now σ_min ρ S = fun s : ℕ ↦
      (σ_min ^ (1 / ρ) +
        ((s : ℝ) / (S : ℝ)) * (σ_max_now ^ (1 / ρ) - σ_min ^ (1 / ρ))) ^ ρ :=
  rfl

/-- Pointwise evaluation of `repairedKarrasSigma`. -/
@[simp, grind =]
lemma repairedKarrasSigma_apply (σ_max_now σ_min ρ : ℝ) (S s : ℕ) :
    repairedKarrasSigma σ_max_now σ_min ρ S s =
      (σ_min ^ (1 / ρ) +
        ((s : ℝ) / (S : ℝ)) * (σ_max_now ^ (1 / ρ) - σ_min ^ (1 / ρ))) ^ ρ :=
  rfl

/-- Index-reversal identity (`s ↦ S - s`): for `0 < S` and `s ≤ S`, `repairedKarrasSigma` at step
`s` equals `literalKarrasSigma` at step `S - s`. -/
theorem repairedKarrasSigma_eq_literalKarrasSigma_sub (σ_max_now σ_min ρ : ℝ) {S s : ℕ}
    (hS : 0 < S) (hs : s ≤ S) :
    repairedKarrasSigma σ_max_now σ_min ρ S s =
      literalKarrasSigma σ_max_now σ_min ρ S (S - s) := by
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  rw [repairedKarrasSigma_apply, literalKarrasSigma_apply, Nat.cast_sub hs]
  congr 1
  field_simp [hS_ne]
  ring

/-- Dual index-reversal identity: for `0 < S` and `s ≤ S`, `literalKarrasSigma` at step `s` equals
`repairedKarrasSigma` at step `S - s`. -/
theorem literalKarrasSigma_eq_repairedKarrasSigma_sub (σ_max_now σ_min ρ : ℝ) {S s : ℕ}
    (hS : 0 < S) (hs : s ≤ S) :
    literalKarrasSigma σ_max_now σ_min ρ S s =
      repairedKarrasSigma σ_max_now σ_min ρ S (S - s) := by
  have hsub : S - (S - s) = s := Nat.sub_sub_self hs
  conv_lhs => rw [← hsub]
  rw [repairedKarrasSigma_eq_literalKarrasSigma_sub σ_max_now σ_min ρ hS (Nat.sub_le S s), hsub]

/-! ### Disproof of Verbatim Index Orientation and Residual Amplification -/

/-- At `s = 0`, `literalKarrasSigma` evaluates to `σ_max_now` rather than `σ_min`. -/
theorem literalKarrasSigma_zero {σ_max_now : ℝ} (σ_min : ℝ) {ρ : ℝ} (S : ℕ) (hρ : 0 < ρ)
    (hmax : 0 ≤ σ_max_now) :
    literalKarrasSigma σ_max_now σ_min ρ S 0 = σ_max_now := by
  rw [literalKarrasSigma_apply]
  simp [one_div, Real.rpow_inv_rpow hmax hρ.ne']

/-- At `s = S` (`0 < S`), `literalKarrasSigma` evaluates to `σ_min` rather than `σ_max_now`. -/
theorem literalKarrasSigma_last (σ_max_now : ℝ) {σ_min ρ : ℝ} {S : ℕ} (hS : 0 < S) (hρ : 0 < ρ)
    (hmin : 0 ≤ σ_min) :
    literalKarrasSigma σ_max_now σ_min ρ S S = σ_min := by
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  rw [literalKarrasSigma_apply, div_self hS_ne, one_mul, add_sub_cancel, one_div,
    Real.rpow_inv_rpow hmin hρ.ne']

/-- Endpoint inversion of `literalKarrasSigma` whenever `0 < S`, `0 < ρ`, `0 < σ_min`, and
`σ_min < σ_max_now`: `σ_0 = σ_max_now ≠ σ_min` and `σ_S = σ_min ≠ σ_max_now`. -/
theorem literalKarrasSigma_endpoints_inverted {σ_max_now σ_min ρ : ℝ} {S : ℕ} (hS : 0 < S)
    (hρ : 0 < ρ) (hmin : 0 < σ_min) (hlt : σ_min < σ_max_now) :
    literalKarrasSigma σ_max_now σ_min ρ S 0 = σ_max_now ∧
      literalKarrasSigma σ_max_now σ_min ρ S 0 ≠ σ_min ∧
      literalKarrasSigma σ_max_now σ_min ρ S S = σ_min ∧
      literalKarrasSigma σ_max_now σ_min ρ S S ≠ σ_max_now := by
  have hmax : 0 ≤ σ_max_now := (hmin.trans hlt).le
  have h0 := literalKarrasSigma_zero σ_min S hρ hmax
  have hlast := literalKarrasSigma_last σ_max_now hS hρ hmin.le
  refine ⟨h0, ?_, hlast, ?_⟩
  · rw [h0]
    exact hlt.ne'
  · rw [hlast]
    exact hlt.ne

private lemma literalKarrasBase_pos {σ_max_now σ_min ρ : ℝ} {S s : ℕ} (hS : 0 < S)
    (hmin : 0 < σ_min) (hlt : σ_min < σ_max_now) (hs : s ≤ S) :
    0 < σ_max_now ^ (1 / ρ) + ((s : ℝ) / (S : ℝ)) * (σ_min ^ (1 / ρ) - σ_max_now ^ (1 / ρ)) := by
  have hmax : 0 < σ_max_now := hmin.trans hlt
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have ht0 : 0 ≤ (s : ℝ) / (S : ℝ) := by positivity
  have ht1 : (s : ℝ) / (S : ℝ) ≤ 1 := (div_le_one hS_pos).mpr (Nat.cast_le.mpr hs)
  have hconv : σ_max_now ^ (1 / ρ) +
      ((s : ℝ) / (S : ℝ)) * (σ_min ^ (1 / ρ) - σ_max_now ^ (1 / ρ)) =
      (1 - (s : ℝ) / (S : ℝ)) * σ_max_now ^ (1 / ρ) +
        ((s : ℝ) / (S : ℝ)) * σ_min ^ (1 / ρ) := by ring
  rw [hconv]
  have ha : 0 < σ_max_now ^ (1 / ρ) := Real.rpow_pos_of_pos hmax _
  have hb : 0 < σ_min ^ (1 / ρ) := Real.rpow_pos_of_pos hmin _
  rcases eq_or_lt_of_le ht1 with h_eq | h_lt
  · rw [h_eq]
    linarith
  · have h1 : 0 < (1 - (s : ℝ) / (S : ℝ)) * σ_max_now ^ (1 / ρ) :=
      mul_pos (sub_pos.mpr h_lt) ha
    have h2 : 0 ≤ ((s : ℝ) / (S : ℝ)) * σ_min ^ (1 / ρ) := mul_nonneg ht0 hb.le
    linarith

/-- Strict positivity of `literalKarrasSigma` across all `s ≤ S` when `0 < σ_min < σ_max_now`. -/
theorem literalKarrasSigma_pos {σ_max_now σ_min ρ : ℝ} {S s : ℕ} (hS : 0 < S)
    (hmin : 0 < σ_min) (hlt : σ_min < σ_max_now) (hs : s ≤ S) :
    0 < literalKarrasSigma σ_max_now σ_min ρ S s :=
  Real.rpow_pos_of_pos (literalKarrasBase_pos hS hmin hlt hs) ρ

/-- Across `s < S`, `literalKarrasSigma` strictly decreases (`σ_{s+1} < σ_s`), opposite to the
increasing index convention `σ_s < σ_{s+1}` required by `IsEDMNoiseSchedule`. -/
theorem literalKarrasSigma_strictAnti_step {σ_max_now σ_min ρ : ℝ} {S s : ℕ} (hS : 0 < S)
    (hρ : 0 < ρ) (hmin : 0 < σ_min) (hlt : σ_min < σ_max_now) (hs : s < S) :
    literalKarrasSigma σ_max_now σ_min ρ S (s + 1) <
      literalKarrasSigma σ_max_now σ_min ρ S s := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hpow_lt : σ_min ^ (1 / ρ) < σ_max_now ^ (1 / ρ) :=
    Real.rpow_lt_rpow hmin.le hlt (one_div_pos.mpr hρ)
  have ht_lt : (s : ℝ) / (S : ℝ) < ((s + 1 : ℕ) : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self s) hS_pos
  have hbase_pos : 0 < σ_max_now ^ (1 / ρ) +
      (((s + 1 : ℕ) : ℝ) / (S : ℝ)) * (σ_min ^ (1 / ρ) - σ_max_now ^ (1 / ρ)) :=
    literalKarrasBase_pos hS hmin hlt (Nat.succ_le_of_lt hs)
  have hbase_lt : σ_max_now ^ (1 / ρ) +
      (((s + 1 : ℕ) : ℝ) / (S : ℝ)) * (σ_min ^ (1 / ρ) - σ_max_now ^ (1 / ρ)) <
      σ_max_now ^ (1 / ρ) +
        ((s : ℝ) / (S : ℝ)) * (σ_min ^ (1 / ρ) - σ_max_now ^ (1 / ρ)) := by
    have hmul : (((s + 1 : ℕ) : ℝ) / (S : ℝ)) * (σ_min ^ (1 / ρ) - σ_max_now ^ (1 / ρ)) <
        ((s : ℝ) / (S : ℝ)) * (σ_min ^ (1 / ρ) - σ_max_now ^ (1 / ρ)) :=
      mul_lt_mul_of_neg_right ht_lt (sub_neg.mpr hpow_lt)
    linarith
  exact Real.rpow_lt_rpow hbase_pos.le hbase_lt hρ

/-- General disproof: for any `0 < S`, `0 < ρ`, and `0 < σ_min < σ_max_now`, `literalKarrasSigma`
fails `IsEDMNoiseSchedule S`. -/
theorem not_isEDMNoiseSchedule_literalKarrasSigma {σ_max_now σ_min ρ : ℝ} {S : ℕ} (hS : 0 < S)
    (hρ : 0 < ρ) (hmin : 0 < σ_min) (hlt : σ_min < σ_max_now) :
    ¬ IsEDMNoiseSchedule S (literalKarrasSigma σ_max_now σ_min ρ S) := by
  intro hsched
  have hup := hsched.2 0 hS
  have hdown := literalKarrasSigma_strictAnti_step hS hρ hmin hlt hS
  exact lt_asymm hup hdown

/-- Substituting `literalKarrasSigma` directly into the reverse-indexed sampler `edmSampler`
multiplies off-manifold residual norms by `σ_max_now / σ_min > 1`, strictly amplifying every
nonzero artifact `z ≠ P z`. -/
theorem norm_edmSampler_literalKarrasSigma_amplifies {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : E → E} (hP : IsIdempotentRayProj P) {σ_max_now σ_min ρ : ℝ} {S : ℕ}
    (hS : 0 < S) (hρ : 0 < ρ) (hmin : 0 < σ_min) (hlt : σ_min < σ_max_now) {z : E}
    (hz : z ≠ P z) :
    ‖edmSampler (fun x _ ↦ P x) (literalKarrasSigma σ_max_now σ_min ρ S) S z - P z‖ =
        (σ_max_now / σ_min) * ‖z - P z‖ ∧
      ‖z - P z‖ <
        ‖edmSampler (fun x _ ↦ P x) (literalKarrasSigma σ_max_now σ_min ρ S) S z - P z‖ := by
  have hmax_pos : 0 < σ_max_now := hmin.trans hlt
  have hne : ∀ s ≤ S, literalKarrasSigma σ_max_now σ_min ρ S s ≠ 0 :=
    fun s hs ↦ (literalKarrasSigma_pos hS hmin hlt hs).ne'
  have hnorm := norm_edmSampler_rayProj_sub_proj hP hne z
  rw [literalKarrasSigma_zero σ_min S hρ hmax_pos.le,
    literalKarrasSigma_last σ_max_now hS hρ hmin.le,
    abs_of_pos (div_pos hmax_pos hmin)] at hnorm
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  exact lt_mul_of_one_lt_left (norm_sub_pos_iff.mpr hz) ((one_lt_div hmin).mpr hlt)

/-- Concrete benchmark counterexample under all experimental parameters (`I = 1000`, `S = 4`,
`ρ = 7`, `σ_min = 2 / 1000`, `σ_init = 3 / 10`, `σ_final = 1 / 100`): at every iteration
`i < 1000`, `literalKarrasSigma` violates `IsEDMNoiseSchedule` and amplifies every off-manifold
residual norm in `edmSampler` by at least a factor of `5`. -/
theorem benchmark_literalKarrasSigma_amplifies {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → E} (hP : IsIdempotentRayProj P) {i : ℕ} (hi : i < 1000) (z : E) :
    let σ_max_now := adaptiveSigmaMax (3 / 10) (1 / 100) 1000 i
    2 / 1000 < σ_max_now ∧
      ¬ IsEDMNoiseSchedule 4 (literalKarrasSigma σ_max_now (2 / 1000) 7 4) ∧
      5 ≤ σ_max_now / (2 / 1000) ∧
      5 * ‖z - P z‖ ≤
        ‖edmSampler (fun x _ ↦ P x) (literalKarrasSigma σ_max_now (2 / 1000) 7 4) 4 z - P z‖ := by
  intro σ_max_now
  have hmem := adaptiveSigmaMax_mem_Ico (σ_init := 3 / 10) (σ_final := 1 / 100) (by norm_num) hi
  have hge : (1 / 100 : ℝ) ≤ σ_max_now := hmem.1
  have hlt : (2 / 1000 : ℝ) < σ_max_now := by linarith
  have hS : 0 < 4 := by decide
  have hρ : (0 : ℝ) < 7 := by norm_num
  have hmin : (0 : ℝ) < 2 / 1000 := by norm_num
  have hnot := not_isEDMNoiseSchedule_literalKarrasSigma (S := 4) hS hρ hmin hlt
  have hrat : (5 : ℝ) ≤ σ_max_now / (2 / 1000) := by linarith
  have hne : ∀ s ≤ 4, literalKarrasSigma σ_max_now (2 / 1000) 7 4 s ≠ 0 :=
    fun s hs ↦ (literalKarrasSigma_pos hS hmin hlt hs).ne'
  have hnorm := norm_edmSampler_rayProj_sub_proj hP hne z
  rw [literalKarrasSigma_zero (2 / 1000) 4 hρ (hmin.trans hlt).le,
    literalKarrasSigma_last σ_max_now hS hρ hmin.le,
    abs_of_pos (div_pos (hmin.trans hlt) hmin)] at hnorm
  refine ⟨hlt, hnot, hrat, ?_⟩
  rw [hnorm]
  exact mul_le_mul_of_nonneg_right hrat (norm_nonneg (z - P z))

/-- Non-vacuous concrete Hilbert-space witness on `EuclideanSpace ℝ (Fin 2)` with orthogonal
projection onto the horizontal axis: at iteration `i = 0`, `edmSampler` with `literalKarrasSigma`
amplifies a unit off-subspace artifact to norm `≥ 5`. -/
theorem exists_hilbert_benchmark_amplification_witness :
    ∃ (K : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (_ : K.HasOrthogonalProjection)
      (z : EuclideanSpace ℝ (Fin 2)),
      ‖z - K.starProjection z‖ = 1 ∧
      5 ≤ ‖edmSampler (fun x _ ↦ K.starProjection x)
        (literalKarrasSigma (adaptiveSigmaMax (3 / 10) (1 / 100) 1000 0) (2 / 1000) 7 4) 4 z -
        K.starProjection z‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  have hK_orth : K.HasOrthogonalProjection := inferInstance
  have he₁_orth : e₁ ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hproj_zero : K.starProjection e₁ = 0 :=
    K.eq_starProjection_of_mem_orthogonal K.zero_mem (by simpa using he₁_orth)
  have hnorm_e₁ : ‖e₁ - K.starProjection e₁‖ = 1 := by
    rw [hproj_zero, sub_zero]
    simp [e₁]
  refine ⟨K, hK_orth, e₁, hnorm_e₁, ?_⟩
  have hbench := benchmark_literalKarrasSigma_amplifies (isIdempotentRayProj_starProjection K)
    (by decide : 0 < 1000) e₁
  have hle := hbench.2.2.2
  rwa [hnorm_e₁, mul_one] at hle

/-! ### Repaired Karras Schedule Properties and Forward-Sampler Equivalence -/

/-- At `s = 0`, `repairedKarrasSigma` equals `σ_min`. -/
theorem repairedKarrasSigma_zero (σ_max_now : ℝ) {σ_min ρ : ℝ} (S : ℕ) (hρ : 0 < ρ)
    (hmin : 0 ≤ σ_min) :
    repairedKarrasSigma σ_max_now σ_min ρ S 0 = σ_min := by
  rw [repairedKarrasSigma_apply]
  simp [one_div, Real.rpow_inv_rpow hmin hρ.ne']

/-- At `s = S` (`0 < S`), `repairedKarrasSigma` equals `σ_max_now`. -/
theorem repairedKarrasSigma_last {σ_max_now : ℝ} (σ_min : ℝ) {ρ : ℝ} {S : ℕ} (hS : 0 < S)
    (hρ : 0 < ρ) (hmax : 0 ≤ σ_max_now) :
    repairedKarrasSigma σ_max_now σ_min ρ S S = σ_max_now := by
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  rw [repairedKarrasSigma_apply, div_self hS_ne, one_mul, add_sub_cancel, one_div,
    Real.rpow_inv_rpow hmax hρ.ne']

private lemma repairedKarrasBase_pos {σ_max_now σ_min ρ : ℝ} {S : ℕ} (hS : 0 < S)
    (hρ : 0 < ρ) (hmin : 0 < σ_min) (hlt : σ_min < σ_max_now) (s : ℕ) :
    0 < σ_min ^ (1 / ρ) + ((s : ℝ) / (S : ℝ)) * (σ_max_now ^ (1 / ρ) - σ_min ^ (1 / ρ)) := by
  have ha : 0 < σ_min ^ (1 / ρ) := Real.rpow_pos_of_pos hmin _
  have hdiff : 0 < σ_max_now ^ (1 / ρ) - σ_min ^ (1 / ρ) :=
    sub_pos.mpr (Real.rpow_lt_rpow hmin.le hlt (one_div_pos.mpr hρ))
  have hs_nonneg : 0 ≤ (s : ℝ) / (S : ℝ) := by
    have : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    positivity
  linarith [mul_nonneg hs_nonneg hdiff.le]

/-- For `0 < S`, `0 < ρ`, and `0 < σ_min < σ_max_now`, `repairedKarrasSigma` forms a valid positive
strictly increasing-in-`s` (hence decreasing reverse-time) `IsEDMNoiseSchedule`. -/
theorem isEDMNoiseSchedule_repairedKarrasSigma {σ_max_now σ_min ρ : ℝ} {S : ℕ} (hS : 0 < S)
    (hρ : 0 < ρ) (hmin : 0 < σ_min) (hlt : σ_min < σ_max_now) :
    IsEDMNoiseSchedule S (repairedKarrasSigma σ_max_now σ_min ρ S) := by
  refine ⟨?_, fun s _ ↦ ?_⟩
  · rwa [repairedKarrasSigma_zero σ_max_now S hρ hmin.le]
  · have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hdiff : 0 < σ_max_now ^ (1 / ρ) - σ_min ^ (1 / ρ) :=
      sub_pos.mpr (Real.rpow_lt_rpow hmin.le hlt (one_div_pos.mpr hρ))
    have ht_lt : (s : ℝ) / (S : ℝ) < ((s + 1 : ℕ) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self s) hS_pos
    have hbase_pos := repairedKarrasBase_pos hS hρ hmin hlt s
    have hbase_lt : σ_min ^ (1 / ρ) +
        ((s : ℝ) / (S : ℝ)) * (σ_max_now ^ (1 / ρ) - σ_min ^ (1 / ρ)) <
        σ_min ^ (1 / ρ) +
          (((s + 1 : ℕ) : ℝ) / (S : ℝ)) * (σ_max_now ^ (1 / ρ) - σ_min ^ (1 / ρ)) := by
      linarith [mul_lt_mul_of_pos_right ht_lt hdiff]
    exact Real.rpow_lt_rpow hbase_pos.le hbase_lt hρ

/-- Low-noise step concentration for `1 < ρ`: consecutive noise gaps
`σ_{s+1} - σ_s` of `repairedKarrasSigma` strictly grow with `s` via strict convexity of `u ↦ u ^ ρ`
on `[0, ∞)`, allocating finer sampling resolution to the low-noise region near `s = 0`. -/
theorem repairedKarrasSigma_gap_strictMono {σ_max_now σ_min ρ : ℝ} {S : ℕ} (hS : 0 < S)
    (hρ : 1 < ρ) (hmin : 0 < σ_min) (hlt : σ_min < σ_max_now) :
    StrictMono (fun s : ℕ ↦
      repairedKarrasSigma σ_max_now σ_min ρ S (s + 1) -
        repairedKarrasSigma σ_max_now σ_min ρ S s) := by
  refine strictMono_nat_of_lt_succ fun s ↦ ?_
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  let u : ℕ → ℝ := fun k ↦
    σ_min ^ (1 / ρ) + ((k : ℝ) / (S : ℝ)) * (σ_max_now ^ (1 / ρ) - σ_min ^ (1 / ρ))
  have hu0 : u s ∈ Set.Ici (0 : ℝ) := (repairedKarrasBase_pos hS hρ_pos hmin hlt s).le
  have hu2 : u (s + 2) ∈ Set.Ici (0 : ℝ) :=
    (repairedKarrasBase_pos hS hρ_pos hmin hlt (s + 2)).le
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hdiff_pos : 0 < σ_max_now ^ (1 / ρ) - σ_min ^ (1 / ρ) :=
    sub_pos.mpr (Real.rpow_lt_rpow hmin.le hlt (one_div_pos.mpr hρ_pos))
  have hu_ne : u s ≠ u (s + 2) := by
    have ht : (s : ℝ) / (S : ℝ) < ((s + 2 : ℕ) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_add_of_pos_right (by decide : 0 < 2)) hS_pos
    have hlt_u : u s < u (s + 2) := by
      dsimp [u]
      linarith [mul_lt_mul_of_pos_right ht hdiff_pos]
    exact hlt_u.ne
  have hmid : (1 / 2 : ℝ) • u s + (1 / 2 : ℝ) • u (s + 2) = u (s + 1) := by
    dsimp [u]
    push_cast
    field_simp [hS_pos.ne']
    ring
  have hconv := (strictConvexOn_rpow hρ).2 hu0 hu2 hu_ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [hmid] at hconv
  simp only [smul_eq_mul] at hconv
  change u (s + 1) ^ ρ - u s ^ ρ < u (s + 2) ^ ρ - u (s + 1) ^ ρ
  linarith

/-- Adjacent step-gap inequality `σ_{s+1} - σ_s < σ_{s+2} - σ_{s+1}` of `repairedKarrasSigma`
when `1 < ρ`. -/
theorem repairedKarrasSigma_gap_lt_succ {σ_max_now σ_min ρ : ℝ} {S : ℕ} (hS : 0 < S)
    (hρ : 1 < ρ) (hmin : 0 < σ_min) (hlt : σ_min < σ_max_now) (s : ℕ) :
    repairedKarrasSigma σ_max_now σ_min ρ S (s + 1) -
        repairedKarrasSigma σ_max_now σ_min ρ S s <
      repairedKarrasSigma σ_max_now σ_min ρ S (s + 2) -
        repairedKarrasSigma σ_max_now σ_min ρ S (s + 1) :=
  repairedKarrasSigma_gap_strictMono hS hρ hmin hlt (Nat.lt_succ_self s)

/-- When `2 ≤ S` and `1 < ρ`, the finest low-noise step `σ_1 - σ_min` of `repairedKarrasSigma` is
strictly smaller than the coarsest high-noise step `σ_max_now - σ_{S-1}`. -/
theorem repairedKarrasSigma_first_gap_lt_last_gap {σ_max_now σ_min ρ : ℝ} {S : ℕ} (hS : 2 ≤ S)
    (hρ : 1 < ρ) (hmin : 0 < σ_min) (hlt : σ_min < σ_max_now) :
    repairedKarrasSigma σ_max_now σ_min ρ S 1 - σ_min <
      σ_max_now - repairedKarrasSigma σ_max_now σ_min ρ S (S - 1) := by
  have hS_pos : 0 < S := Nat.zero_lt_of_lt hS
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hlt_idx : 0 < S - 1 := Nat.sub_pos_of_lt hS
  have hmono := repairedKarrasSigma_gap_strictMono hS_pos hρ hmin hlt hlt_idx
  dsimp only at hmono
  rwa [repairedKarrasSigma_zero σ_max_now S hρ_pos hmin.le, Nat.sub_add_cancel hS_pos,
    repairedKarrasSigma_last σ_min hS_pos hρ_pos (hmin.trans hlt).le] at hmono

/-- Forward-indexed multi-step Euler EDM sampler stepping across `s = 0, 1, ..., S - 1` via
`z ↦ edmEulerStep D (τ_sched (s + 1)) (τ_sched s) z`. -/
noncomputable def forwardEdmSampler {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E → ℝ → E) (τ_sched : ℕ → ℝ) : ℕ → E → E
  | 0, z => z
  | k + 1, z =>
    edmEulerStep D (τ_sched (k + 1)) (τ_sched k) (forwardEdmSampler D τ_sched k z)

/-- Base step `k = 0` of `forwardEdmSampler`. -/
@[simp, grind =]
lemma forwardEdmSampler_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E → ℝ → E) (τ_sched : ℕ → ℝ) (z : E) :
    forwardEdmSampler D τ_sched 0 z = z := rfl

/-- Recursive step `k + 1` of `forwardEdmSampler`. -/
@[simp, grind =]
lemma forwardEdmSampler_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E → ℝ → E) (τ_sched : ℕ → ℝ) (k : ℕ) (z : E) :
    forwardEdmSampler D τ_sched (k + 1) z =
      edmEulerStep D (τ_sched (k + 1)) (τ_sched k) (forwardEdmSampler D τ_sched k z) := rfl

private lemma forwardEdmSampler_succ_eq_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E → ℝ → E) (τ_sched : ℕ → ℝ) (k : ℕ) (z : E) :
    forwardEdmSampler D τ_sched (k + 1) z =
      forwardEdmSampler D (fun s ↦ τ_sched (s + 1)) k
        (edmEulerStep D (τ_sched 1) (τ_sched 0) z) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [forwardEdmSampler_succ, ih, forwardEdmSampler_succ]

/-- General index-reversal duality between `forwardEdmSampler` and `edmSampler`: whenever
`∀ s ≤ S, τ_sched s = σ_sched (S - s)`, forward sampling along `τ_sched` produces the exact same
state as reverse sampling along `σ_sched`. -/
theorem forwardEdmSampler_eq_edmSampler_of_rev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E → ℝ → E) {τ_sched σ_sched : ℕ → ℝ} {S : ℕ}
    (hrev : ∀ s ≤ S, τ_sched s = σ_sched (S - s)) (z : E) :
    forwardEdmSampler D τ_sched S z = edmSampler D σ_sched S z := by
  induction S generalizing τ_sched z with
  | zero => rfl
  | succ k ih =>
    rw [forwardEdmSampler_succ_eq_shift, edmSampler_succ]
    have h0 : τ_sched 0 = σ_sched (k + 1) := by simpa using hrev 0 (Nat.zero_le (k + 1))
    have h1 : τ_sched 1 = σ_sched k := by simpa using hrev 1 (Nat.succ_le_succ (Nat.zero_le k))
    rw [h0, h1]
    refine ih (fun s hs ↦ ?_) _
    simpa [Nat.succ_sub_succ_eq_sub] using hrev (s + 1) (Nat.succ_le_succ hs)

/-- Exact equivalence between forward-indexed EDM sampling along `literalKarrasSigma` and
reverse-indexed EDM sampling along `repairedKarrasSigma` for every denoiser `D` and `0 < S`. -/
theorem forwardEdmSampler_literalKarrasSigma_eq_edmSampler_repairedKarrasSigma
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : E → ℝ → E)
    (σ_max_now σ_min ρ : ℝ) {S : ℕ} (hS : 0 < S) (z : E) :
    forwardEdmSampler D (literalKarrasSigma σ_max_now σ_min ρ S) S z =
      edmSampler D (repairedKarrasSigma σ_max_now σ_min ρ S) S z :=
  forwardEdmSampler_eq_edmSampler_of_rev D
    (fun _ hs ↦ literalKarrasSigma_eq_repairedKarrasSigma_sub σ_max_now σ_min ρ hS hs) z

end KarrasSchedules

end Papers.arxiv_2606_08448
