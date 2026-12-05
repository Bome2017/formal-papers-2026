module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wenwen Zhou, Xiaodong Feng, Ling Guo, and Hao Wu, "Latent representation learning based model
correction and uncertainty quantification for PDEs", arXiv:2603.24948 (v1),
https://arxiv.org/abs/2603.24948v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_24948/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2603_24948.ConfidenceEncoder
public import Papers.arxiv_2603_24948.IntegralOperatorDecoder
public import Papers.arxiv_2603_24948.PINNCorrection

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.StrongLaw

/-!
# Uncertainty Quantification and Monte Carlo Propagation for LVM-GP Model Correction

Formalization of Monte Carlo uncertainty propagation, predictive mean and variance estimators,
epistemic–aleatoric variance decomposition, zero-noise epistemic reduction, shared-latent covariance
coupling, almost-sure consistency via the Strong Law of Large Numbers, and relative $L^2$ error
evaluation from Zhou, Feng, Guo, and Wu (`arXiv:2603.24948`).

## Main declarations

* **Predictive generative sampling and variance decomposition** (lines 422–429, 435–446):
  - `Papers.arxiv_2603_24948.predictiveSolSample`, `Papers.arxiv_2603_24948.predictiveSolRV`:
    generative solution sample `μ_u(x, ω) + σ_u(x) * ε` and random-variable view.
  - `Papers.arxiv_2603_24948.hasLaw_predictiveSolSample_eq_noisyObservationLaw`: conditional
    Gaussian law `N(μ_u(x, ω), σ_u(x)^2)` matching `noisyObservationLaw`.
  - `Papers.arxiv_2603_24948.integral_predictiveSolRV`,
    `Papers.arxiv_2603_24948.variance_predictiveSolRV_eq_epistemic_add_aleatoric`: exact
    predictive expectation `𝔼[u(x)] = 𝔼[μ_u(x, ·)]` and epistemic + aleatoric decomposition
    `Var[u(x)] = Var[μ_u(x, ·)] + σ_u(x)^2`.
  - `Papers.arxiv_2603_24948.predictiveSolRV_zero_noise`,
    `Papers.arxiv_2603_24948.variance_predictiveSolRV_zero_noise`: zero-noise epistemic reduction
    when `σ_u(x) = 0`.
* **Shared-latent coherent uncertainty coupling** (lines 275–298):
  - `Papers.arxiv_2603_24948.cov_predictiveSolRV_correction`: decoder noise `ε_u` leaves the
    shared-latent covariance `cov[u(x), s(x)] = cov[μ_u(x), s(x)]` invariant.
  - `Papers.arxiv_2603_24948.variance_correctedForcingRV`,
    `Papers.arxiv_2603_24948.variance_latentCorrectedForcing`,
    `Papers.arxiv_2603_24948.variance_correctedForcingRV_of_indep`,
    `Papers.arxiv_2603_24948.variance_sum_lt_of_neg_cov`: exact variance of the corrected forcing
    mean `𝒩_tilde[μ_u] + s`, vanishing cross-covariance for uncoupled perturbations, and strict
    variance reduction under negative shared-latent covariance.
  - `Papers.arxiv_2603_24948.dualDecoderSolMean`,
    `Papers.arxiv_2603_24948.dualDecoderCorrection`,
    `Papers.arxiv_2603_24948.variance_dualDecoder_predictiveSol`,
    `Papers.arxiv_2603_24948.cov_dualDecoder_predictiveSol_correction`: coupling of
    `ConfidenceEncoder` and `DualOperatorDecoders` into the predictive UQ framework.
* **Empirical Monte Carlo estimators and Strong Law consistency** (lines 430–434):
  - `Papers.arxiv_2603_24948.empiricalMean`, `Papers.arxiv_2603_24948.empiricalVar`: Monte Carlo
    sample mean and plug-in `1/N` sample variance estimators.
  - `Papers.arxiv_2603_24948.empiricalVar_nonneg`,
    `Papers.arxiv_2603_24948.empiricalVar_eq_zero_iff`,
    `Papers.arxiv_2603_24948.empiricalVar_eq_mean_sq_sub_sq_mean`: algebraic properties.
  - `Papers.arxiv_2603_24948.integral_empiricalMean_eq`,
    `Papers.arxiv_2603_24948.variance_empiricalMean_eq`,
    `Papers.arxiv_2603_24948.integral_empiricalVar_eq`,
    `Papers.arxiv_2603_24948.tendsto_integral_empiricalVar_eq`: exact unbiasedness of
    `empiricalMean`, `O(1/N)` variance decay, and exact `((N - 1)/N) * v` bias converging to `v`.
  - `Papers.arxiv_2603_24948.tendsto_empiricalMean_ae`,
    `Papers.arxiv_2603_24948.tendsto_empiricalVar_ae`,
    `Papers.arxiv_2603_24948.tendsto_empiricalMean_predictiveSol_ae`,
    `Papers.arxiv_2603_24948.tendsto_empiricalVar_predictiveSol_ae`: almost-sure convergence via
    the Strong Law of Large Numbers.
* **Relative $L^2$ error metric** (Tables 1, 2, 3, A.1):
  - `Papers.arxiv_2603_24948.relativeL2ErrorOn`,
    `Papers.arxiv_2603_24948.relativeL2ErrorOn_nonneg`,
    `Papers.arxiv_2603_24948.relativeL2ErrorOn_self`,
    `Papers.arxiv_2603_24948.relativeL2ErrorOn_scale_invariant`,
    `Papers.arxiv_2603_24948.relativeL2ErrorOn_eq_zero_iff`,
    `Papers.arxiv_2603_24948.relativeL2ErrorOn_sq_mul_ref`.
* **Concrete non-degenerate witness**:
  - `Papers.arxiv_2603_24948.exampleLatentNoiseMeasure`,
    `Papers.arxiv_2603_24948.witnessEncoder`, `Papers.arxiv_2603_24948.witnessDualDecoders`,
    and explicit evaluations of decomposed variance, negative covariance forcing reduction, and
    relative $L^2$ error on `unitInterval1D`.

## Source correspondence

* `LVM_GP_CM_modified_version.tex`:
  - Eq. `\label{eq:pred_u}` and `\label{eq:lvm-gp condition distribution u}` (lines 241–259).
  - Eq. `\label{eq:corrected force term}` and `\label{eq:correct_f}` (lines 275–298).
  - Monte Carlo predictive propagation, `\widehat{\mathbb{E}}[g]`, `\widehat{\mathrm{Var}}[g]`,
    aleatoric vs. epistemic decomposition (lines 422–436).
  - Zero-noise reduction (lines 438–446).
  - Relative $L^2$ error metric (Tables 1, 2, 3, A.1; lines 533, 631, 920, 1060).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2603_24948

/-! ### 1. Predictive Generative Sampling Model and Variance Decomposition -/

section PredictiveSampling

variable {d : ℕ} {Ω_prob : Type*}

/-- Predictive solution sample `μ_u(x, ω) + σ_u(x) * ε` generated by combining the decoded
solution mean `μ_u(x, ω)` with decoder noise realization `ε` scaled by `σ_u(x)`. -/
def predictiveSolSample (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ω : Ω_prob) (ε : ℝ) : ℝ :=
  μ_u x ω + σ_u x * ε

/-- Definitional unfolding of `predictiveSolSample`. -/
theorem predictiveSolSample_def (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ω : Ω_prob) (ε : ℝ) :
    predictiveSolSample μ_u σ_u x ω ε = μ_u x ω + σ_u x * ε :=
  rfl

/-- Evaluating `predictiveSolSample` at zero decoder noise `ε = 0` yields `μ_u(x, ω)`. -/
@[simp]
theorem predictiveSolSample_zero_eps (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_prob) :
    predictiveSolSample μ_u σ_u x ω 0 = μ_u x ω := by
  rw [predictiveSolSample_def, mul_zero, add_zero]

/-- Predictive solution random variable `ω ↦ μ_u(x, ω) + σ_u(x) * ε_u(ω)` combining latent
uncertainty in `μ_u` with independent decoder noise `ε_u`. -/
def predictiveSolRV (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_prob) : ℝ :=
  μ_u x ω + σ_u x * ε_u ω

/-- Definitional unfolding of `predictiveSolRV`. -/
theorem predictiveSolRV_def (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_prob) :
    predictiveSolRV μ_u σ_u ε_u x ω = μ_u x ω + σ_u x * ε_u ω :=
  rfl

/-- `predictiveSolRV` evaluates `predictiveSolSample` at the decoder noise realization `ε_u ω`. -/
theorem predictiveSolRV_eq_sample (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_prob) :
    predictiveSolRV μ_u σ_u ε_u x ω = predictiveSolSample μ_u σ_u x ω (ε_u ω) :=
  rfl

/-- Zero-noise reduction: when `σ_u(x) = 0`, the predictive sample reduces pointwise to the
decoded solution mean `μ_u(x, ω)`. -/
theorem predictiveSolRV_zero_noise (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_prob) (hσ : σ_u x = 0) :
    predictiveSolRV μ_u σ_u ε_u x ω = μ_u x ω := by
  rw [predictiveSolRV_def, hσ, zero_mul, add_zero]

section MeasureProperties

variable [MeasurableSpace Ω_prob] {P : Measure Ω_prob}

/-- Zero-noise variance reduction: when `σ_u(x) = 0`, the predictive variance equals the purely
epistemic variance `Var[μ_u(x, ·); P]`. -/
theorem variance_predictiveSolRV_zero_noise (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hσ : σ_u x = 0) :
    Var[predictiveSolRV μ_u σ_u ε_u x; P] = Var[μ_u x; P] := by
  have h_eq : predictiveSolRV μ_u σ_u ε_u x = μ_u x := by
    ext ω
    exact predictiveSolRV_zero_noise μ_u σ_u ε_u x ω hσ
  rw [h_eq]

/-- Conditioned on a fixed latent state `ω`, `predictiveSolSample μ_u σ_u x ω (ε_u ω')` with
`ε_u ~ N(0, 1)` follows the conditional Gaussian distribution `N(μ_u(x, ω), σ_u(x)^2)`,
matching `noisyObservationLaw`. -/
theorem hasLaw_predictiveSolSample_eq_noisyObservationLaw
    (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_prob)
    (hε : HasLaw ε_u (gaussianReal 0 1) P) :
    HasLaw (fun ω' ↦ predictiveSolSample μ_u σ_u x ω (ε_u ω'))
      (noisyObservationLaw (fun y ↦ μ_u y ω) x
        (Real.toNNReal ((σ_u x) ^ 2))) P := by
  have hmul := gaussianReal_const_mul hε (σ_u x)
  have hadd := gaussianReal_const_add hmul (μ_u x ω)
  have hv : Real.toNNReal ((σ_u x) ^ 2) = NNReal.mk ((σ_u x) ^ 2) (sq_nonneg _) := by
    ext
    simp [Real.coe_toNNReal', max_eq_left (sq_nonneg _)]
  rw [noisyObservationLaw_def, hv]
  simpa [predictiveSolSample_def] using hadd

/-- Square-integrability of `predictiveSolRV` whenever `μ_u x` and `ε_u` lie in `L²(P)`. -/
theorem memLp_predictiveSolRV (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hμ : MemLp (μ_u x) 2 P) (hε : MemLp ε_u 2 P) :
    MemLp (predictiveSolRV μ_u σ_u ε_u x) 2 P := by
  have h_eq : predictiveSolRV μ_u σ_u ε_u x = fun ω ↦ μ_u x ω + σ_u x * ε_u ω := rfl
  rw [h_eq]
  exact hμ.add (hε.const_mul (σ_u x))

/-- Exact predictive mean when the decoder noise `ε_u` has mean zero. -/
theorem integral_predictiveSolRV_of_integral_eq_zero
    (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hμ : Integrable (μ_u x) P) (hε_int : Integrable ε_u P)
    (hε_mean : ∫ ω, ε_u ω ∂P = 0) :
    ∫ ω, predictiveSolRV μ_u σ_u ε_u x ω ∂P = ∫ ω, μ_u x ω ∂P := by
  simp_rw [predictiveSolRV_def]
  rw [integral_add hμ (hε_int.const_mul (σ_u x)), integral_const_mul, hε_mean, mul_zero, add_zero]

/-- Exact predictive expectation: for standard normal decoder noise `ε_u ~ N(0, 1)` and
integrable `μ_u x` (in particular for `μ_u x ∈ L²(P)`), the predictive expectation equals the
latent expectation of `μ_u x`. -/
theorem integral_predictiveSolRV (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hμ : Integrable (μ_u x) P) (hε : HasLaw ε_u (gaussianReal 0 1) P) :
    ∫ ω, predictiveSolRV μ_u σ_u ε_u x ω ∂P = ∫ ω, μ_u x ω ∂P := by
  have hε_int : Integrable ε_u P :=
    hε.integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hε_mean : ∫ ω, ε_u ω ∂P = 0 := by
    rw [hε.integral_eq, integral_id_gaussianReal]
  exact integral_predictiveSolRV_of_integral_eq_zero μ_u σ_u ε_u x hμ hε_int hε_mean

/-- General epistemic + aleatoric variance decomposition for independent decoder noise `ε_u` in
`L²(P)`: `Var[u(x)] = Var[μ_u(x)] + σ_u(x)^2 * Var[ε_u]`. -/
theorem variance_predictiveSolRV_of_indep (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hμ : MemLp (μ_u x) 2 P) (hε : MemLp ε_u 2 P)
    (hIndep : IndepFun (μ_u x) ε_u P) :
    Var[predictiveSolRV μ_u σ_u ε_u x; P] =
      Var[μ_u x; P] + (σ_u x) ^ 2 * Var[ε_u; P] := by
  have hσ_mem : MemLp (fun ω ↦ σ_u x * ε_u ω) 2 P := hε.const_mul (σ_u x)
  have hσ_indep : IndepFun (μ_u x) (fun ω ↦ σ_u x * ε_u ω) P :=
    hIndep.comp measurable_id (measurable_const_mul (σ_u x))
  have h_eq : predictiveSolRV μ_u σ_u ε_u x = fun ω ↦ μ_u x ω + σ_u x * ε_u ω := rfl
  rw [h_eq, hσ_indep.variance_fun_add hμ hσ_mem, variance_const_mul]

/-- **Epistemic + Aleatoric Variance Decomposition**: when `μ_u x ∈ L²(P)`, `ε_u ~ N(0, 1)`, and
`μ_u x` is independent of `ε_u`, the total predictive variance decomposes orthogonally into the
latent-driven epistemic variance `Var[μ_u(x, ·); P]` and the aleatoric variance `σ_u(x)^2`. -/
theorem variance_predictiveSolRV_eq_epistemic_add_aleatoric
    (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hμ : MemLp (μ_u x) 2 P) (hε : HasLaw ε_u (gaussianReal 0 1) P)
    (hIndep : IndepFun (μ_u x) ε_u P) :
    Var[predictiveSolRV μ_u σ_u ε_u x; P] = Var[μ_u x; P] + (σ_u x) ^ 2 := by
  have hε_mem : MemLp ε_u 2 P := hε.memLp (memLp_id_gaussianReal 2)
  have hε_var : Var[ε_u; P] = 1 := by
    rw [hε.variance_eq, variance_id_gaussianReal]
    norm_num
  rw [variance_predictiveSolRV_of_indep μ_u σ_u ε_u x hμ hε_mem hIndep, hε_var, mul_one]

end MeasureProperties

end PredictiveSampling

/-! ### 2. Shared-Latent Coherent Uncertainty Coupling -/

section SharedLatentCoupling

variable {d M : ℕ} {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob}

/-- General covariance invariance under independent decoder noise: if `ε_u ∈ L²(P)` is independent
of the pair `(μ_u(x), s(x))`, then `cov[u(x), s(x)] = cov[μ_u(x), s(x)]`. -/
theorem cov_predictiveSolRV_correction_of_indep [IsFiniteMeasure P]
    (μ_u s : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hμ : MemLp (μ_u x) 2 P) (hs : MemLp (s x) 2 P) (hε : MemLp ε_u 2 P)
    (hIndep : IndepFun (fun ω ↦ (μ_u x ω, s x ω)) ε_u P) :
    cov[predictiveSolRV μ_u σ_u ε_u x, s x; P] = cov[μ_u x, s x; P] := by
  have hσ_mem : MemLp (fun ω ↦ σ_u x * ε_u ω) 2 P := hε.const_mul (σ_u x)
  have h_indep_s_eps : IndepFun (s x) (fun ω ↦ σ_u x * ε_u ω) P :=
    hIndep.comp measurable_snd (measurable_const_mul (σ_u x))
  have h_cov_zero : cov[fun ω ↦ σ_u x * ε_u ω, s x; P] = 0 :=
    h_indep_s_eps.symm.covariance_eq_zero hσ_mem hs
  have h_eq : predictiveSolRV μ_u σ_u ε_u x = μ_u x + fun ω ↦ σ_u x * ε_u ω := rfl
  rw [h_eq, covariance_add_left hμ hσ_mem hs, h_cov_zero, add_zero]

/-- **Shared-latent covariance preservation**: when `ε_u ~ N(0, 1)` is independent of the shared
latent pair `(μ_u(x), s(x))`, the aleatoric decoder noise `ε_u` does not corrupt the shared-latent
epistemic covariance between the predicted solution `u(x)` and the correction `s(x)`. -/
theorem cov_predictiveSolRV_correction
    (μ_u s : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hμ : MemLp (μ_u x) 2 P) (hs : MemLp (s x) 2 P)
    (hε : HasLaw ε_u (gaussianReal 0 1) P)
    (hIndep : IndepFun (fun ω ↦ (μ_u x ω, s x ω)) ε_u P) :
    cov[predictiveSolRV μ_u σ_u ε_u x, s x; P] = cov[μ_u x, s x; P] := by
  have hProb : IsProbabilityMeasure P := hε.isProbabilityMeasure
  exact cov_predictiveSolRV_correction_of_indep μ_u s σ_u ε_u x hμ hs
    (hε.memLp (memLp_id_gaussianReal 2)) hIndep

/-- **Exact epistemic variance of the corrected forcing mean**: for `N_u(ω) = 𝒩_tilde[μ_u(·, ω)](x)`
and `s(x, ω)` in `L²(P)`,
`Var[N_u + s(x)] = Var[N_u] + Var[s(x)] + 2 * cov[N_u, s(x)]`. -/
theorem variance_correctedForcingRV [IsFiniteMeasure P]
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ_u s : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hN : MemLp (fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x) 2 P)
    (hs : MemLp (s x) 2 P) :
    Var[fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x + s x ω; P] =
      Var[fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x; P] + Var[s x; P] +
        2 * cov[fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x, s x; P] := by
  rw [variance_fun_add hN hs]
  ring

/-- Epistemic variance of `latentCorrectedForcing` combining the misspecified differential operator
`𝒩_tilde` and the latent-conditioned correction `S_ψ(z₁)`. -/
theorem variance_latentCorrectedForcing [IsFiniteMeasure P]
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ_u : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (S_ψ : (EuclideanSpace ℝ (Fin d) → Ω_prob → EuclideanSpace ℝ (Fin M)) →
      EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (z₁ : EuclideanSpace ℝ (Fin d) → Ω_prob → EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin d))
    (hN : MemLp (fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x) 2 P)
    (hS : MemLp (fun ω ↦ S_ψ z₁ x ω) 2 P) :
    Var[fun ω ↦ latentCorrectedForcing 𝒩_tilde μ_u S_ψ z₁ x ω; P] =
      Var[fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x; P] + Var[fun ω ↦ S_ψ z₁ x ω; P] +
        2 * cov[fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x, fun ω ↦ S_ψ z₁ x ω; P] := by
  simp_rw [latentCorrectedForcing_def]
  exact variance_correctedForcingRV 𝒩_tilde μ_u (fun y ω ↦ S_ψ z₁ y ω) x hN hS

/-- Uncoupled correction contrast: when `𝒩_tilde[μ_u(·, ω)](x)` and `s(x, ω)` are independent,
their cross-covariance vanishes and the forcing variance reduces to the additive sum
`Var[N_u] + Var[s(x)]`. -/
theorem variance_correctedForcingRV_of_indep
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ_u s : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hN : MemLp (fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x) 2 P)
    (hs : MemLp (s x) 2 P)
    (hIndep : IndepFun (fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x) (s x) P) :
    Var[fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x + s x ω; P] =
      Var[fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x; P] + Var[s x; P] :=
  hIndep.variance_fun_add hN hs

/-- Strict variance reduction under negative covariance: whenever `cov[N_u, s_x; P] < 0`,
`Var[N_u + s_x; P] < Var[N_u; P] + Var[s_x; P]`. -/
theorem variance_sum_lt_of_neg_cov [IsFiniteMeasure P] {N_u s_x : Ω_prob → ℝ}
    (hN : MemLp N_u 2 P) (hs : MemLp s_x 2 P)
    (hcov : cov[N_u, s_x; P] < 0) :
    Var[fun ω ↦ N_u ω + s_x ω; P] < Var[N_u; P] + Var[s_x; P] := by
  rw [variance_fun_add hN hs]
  linarith

/-- Strict forcing-variance reduction when the shared-latent correction negatively covaries with
the misspecified operator output `𝒩_tilde[μ_u(·, ω)](x)`. -/
theorem variance_correctedForcingRV_lt_of_neg_cov [IsFiniteMeasure P]
    (𝒩_tilde : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ_u s : EuclideanSpace ℝ (Fin d) → Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hN : MemLp (fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x) 2 P)
    (hs : MemLp (s x) 2 P)
    (hcov : cov[fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x, s x; P] < 0) :
    Var[fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x + s x ω; P] <
      Var[fun ω ↦ 𝒩_tilde (fun y ↦ μ_u y ω) x; P] + Var[s x; P] :=
  variance_sum_lt_of_neg_cov hN hs hcov

end SharedLatentCoupling

/-! ### 3. Dual-Decoder Coupling with `ConfidenceEncoder` and `DualOperatorDecoders` -/

section DualDecoderCoupling

variable {d M : ℕ} {Ω_prob : Type*}

/-- Solution mean field `μ_u(x, ω)` generated by evaluating the solution branch of
`DualOperatorDecoders` on the shared latent field encoded by `ConfidenceEncoder`. -/
def dualDecoderSolMean (E : ConfidenceEncoder d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_prob → EuclideanSpace ℝ (Fin M))
    (D : DualOperatorDecoders d M) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_prob) : ℝ :=
  (D.solDecoder.eval Ω (fun y ↦ E.encode z₀ y ω) x) 0

/-- Definitional unfolding of `dualDecoderSolMean`. -/
theorem dualDecoderSolMean_def (E : ConfidenceEncoder d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_prob → EuclideanSpace ℝ (Fin M))
    (D : DualOperatorDecoders d M) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_prob) :
    dualDecoderSolMean E z₀ D Ω x ω = (D.solDecoder.eval Ω (fun y ↦ E.encode z₀ y ω) x) 0 :=
  rfl

/-- Correction field `s(x, ω)` generated by evaluating the correction branch of
`DualOperatorDecoders` on the shared latent field encoded by `ConfidenceEncoder`. -/
def dualDecoderCorrection (E : ConfidenceEncoder d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_prob → EuclideanSpace ℝ (Fin M))
    (D : DualOperatorDecoders d M) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_prob) : ℝ :=
  (D.corrDecoder.eval Ω (fun y ↦ E.encode z₀ y ω) x) 0

/-- Definitional unfolding of `dualDecoderCorrection`. -/
theorem dualDecoderCorrection_def (E : ConfidenceEncoder d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_prob → EuclideanSpace ℝ (Fin M))
    (D : DualOperatorDecoders d M) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (ω : Ω_prob) :
    dualDecoderCorrection E z₀ D Ω x ω = (D.corrDecoder.eval Ω (fun y ↦ E.encode z₀ y ω) x) 0 :=
  rfl

section DualDecoderMeasures

variable [MeasurableSpace Ω_prob] {P : Measure Ω_prob}

/-- Epistemic + aleatoric variance decomposition for the dual-decoder predictive solution driven by
a `ConfidenceEncoder` and `DualOperatorDecoders`. -/
theorem variance_dualDecoder_predictiveSol (E : ConfidenceEncoder d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_prob → EuclideanSpace ℝ (Fin M))
    (D : DualOperatorDecoders d M) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hμ : MemLp (dualDecoderSolMean E z₀ D Ω x) 2 P)
    (hε : HasLaw ε_u (gaussianReal 0 1) P)
    (hIndep : IndepFun (dualDecoderSolMean E z₀ D Ω x) ε_u P) :
    Var[predictiveSolRV (dualDecoderSolMean E z₀ D Ω) σ_u ε_u x; P] =
      Var[dualDecoderSolMean E z₀ D Ω x; P] + (σ_u x) ^ 2 :=
  variance_predictiveSolRV_eq_epistemic_add_aleatoric
    (dualDecoderSolMean E z₀ D Ω) σ_u ε_u x hμ hε hIndep

/-- Shared-latent covariance invariance for the dual-decoder predictive solution and correction. -/
theorem cov_dualDecoder_predictiveSol_correction (E : ConfidenceEncoder d M)
    (z₀ : EuclideanSpace ℝ (Fin d) → Ω_prob → EuclideanSpace ℝ (Fin M))
    (D : DualOperatorDecoders d M) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (ε_u : Ω_prob → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hμ : MemLp (dualDecoderSolMean E z₀ D Ω x) 2 P)
    (hs : MemLp (dualDecoderCorrection E z₀ D Ω x) 2 P)
    (hε : HasLaw ε_u (gaussianReal 0 1) P)
    (hIndep : IndepFun
      (fun ω ↦ (dualDecoderSolMean E z₀ D Ω x ω, dualDecoderCorrection E z₀ D Ω x ω)) ε_u P) :
    cov[predictiveSolRV (dualDecoderSolMean E z₀ D Ω) σ_u ε_u x,
      dualDecoderCorrection E z₀ D Ω x; P] =
      cov[dualDecoderSolMean E z₀ D Ω x, dualDecoderCorrection E z₀ D Ω x; P] :=
  cov_predictiveSolRV_correction (dualDecoderSolMean E z₀ D Ω)
    (dualDecoderCorrection E z₀ D Ω) σ_u ε_u x hμ hs hε hIndep

end DualDecoderMeasures

end DualDecoderCoupling

/-! ### 4. Empirical Monte Carlo Mean and Variance Estimators -/

section EmpiricalEstimators

/-- Empirical Monte Carlo mean estimator `\widehat{\mathbb{E}}[g](x) = (1/N) ∑_{j=1}^N g^(j)`
over `N` sample realizations. -/
def empiricalMean (N : ℕ) (gSamples : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N, gSamples j

/-- Definitional unfolding of `empiricalMean`. -/
theorem empiricalMean_def (N : ℕ) (gSamples : Fin N → ℝ) :
    empiricalMean N gSamples = (1 / (N : ℝ)) * ∑ j : Fin N, gSamples j :=
  rfl

/-- The empirical mean over `0` samples is `0` by Lean's division convention. -/
@[simp]
theorem empiricalMean_zero (gSamples : Fin 0 → ℝ) :
    empiricalMean 0 gSamples = 0 := by
  simp [empiricalMean_def]

/-- Empirical mean of a constant sample vector equals that constant when `0 < N`. -/
theorem empiricalMean_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    empiricalMean N (fun _ ↦ c) = c := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [empiricalMean_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div,
    inv_mul_cancel_left₀ hN_ne]

/-- Linearity of `empiricalMean` under pointwise addition of sample vectors. -/
theorem empiricalMean_add (N : ℕ) (f g : Fin N → ℝ) :
    empiricalMean N (fun j ↦ f j + g j) = empiricalMean N f + empiricalMean N g := by
  simp_rw [empiricalMean_def, Finset.sum_add_distrib, mul_add]

/-- Homogeneity of `empiricalMean` under scalar multiplication. -/
theorem empiricalMean_const_mul (N : ℕ) (c : ℝ) (f : Fin N → ℝ) :
    empiricalMean N (fun j ↦ c * f j) = c * empiricalMean N f := by
  simp_rw [empiricalMean_def, ← Finset.mul_sum]
  ring

/-- Empirical Monte Carlo plug-in variance estimator
`\widehat{\mathrm{Var}}[g](x) = (1/N) ∑_{j=1}^N (g^(j) - \widehat{\mathbb{E}}[g])^2`. -/
def empiricalVar (N : ℕ) (gSamples : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N, (gSamples j - empiricalMean N gSamples) ^ 2

/-- Definitional unfolding of `empiricalVar`. -/
theorem empiricalVar_def (N : ℕ) (gSamples : Fin N → ℝ) :
    empiricalVar N gSamples =
      (1 / (N : ℝ)) * ∑ j : Fin N, (gSamples j - empiricalMean N gSamples) ^ 2 :=
  rfl

/-- The empirical variance over `0` samples is `0` by Lean's division convention. -/
@[simp]
theorem empiricalVar_zero (gSamples : Fin 0 → ℝ) :
    empiricalVar 0 gSamples = 0 := by
  simp [empiricalVar_def]

/-- The empirical variance of a constant sample vector vanishes for every `N`. -/
@[simp]
theorem empiricalVar_const (N : ℕ) (c : ℝ) :
    empiricalVar N (fun _ ↦ c) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact empiricalVar_zero _
  · simp [empiricalVar_def, empiricalMean_const hN c]

/-- The empirical variance estimator is always nonnegative. -/
theorem empiricalVar_nonneg (N : ℕ) (gSamples : Fin N → ℝ) :
    0 ≤ empiricalVar N gSamples :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `0 < N`, the empirical variance vanishes if and only if all sample values coincide. -/
theorem empiricalVar_eq_zero_iff {N : ℕ} (hN : 0 < N) (gSamples : Fin N → ℝ) :
    empiricalVar N gSamples = 0 ↔ ∀ j k : Fin N, gSamples j = gSamples k := by
  have hinv_ne : (1 / (N : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  constructor
  · intro hzero
    rw [empiricalVar_def, mul_eq_zero, or_iff_right hinv_ne,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hzero
    have hmean : ∀ j : Fin N, gSamples j = empiricalMean N gSamples := fun j ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero j (Finset.mem_univ j)))
    intro j k
    exact (hmean j).trans (hmean k).symm
  · intro hall
    let j₀ : Fin N := ⟨0, hN⟩
    have hconst : gSamples = fun _ ↦ gSamples j₀ := funext fun j ↦ hall j j₀
    rw [hconst, empiricalVar_const]

/-- **Second-moment algebraic identity**: for `0 < N`, the empirical variance equals the sample
mean of squares minus the square of the sample mean. -/
theorem empiricalVar_eq_mean_sq_sub_sq_mean {N : ℕ} (hN : 0 < N) (gSamples : Fin N → ℝ) :
    empiricalVar N gSamples =
      ((1 / (N : ℝ)) * ∑ j : Fin N, (gSamples j) ^ 2) - (empiricalMean N gSamples) ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set m : ℝ := empiricalMean N gSamples
  have hsum_eq : ∑ j : Fin N, gSamples j = (N : ℝ) * m := by
    rw [show m = (1 / (N : ℝ)) * ∑ j : Fin N, gSamples j from rfl, one_div,
      mul_inv_cancel_left₀ hN_ne]
  have hexpand : ∑ j : Fin N, (gSamples j - m) ^ 2 =
      (∑ j : Fin N, (gSamples j) ^ 2) - 2 * m * (∑ j : Fin N, gSamples j) +
        (N : ℝ) * m ^ 2 := by
    calc ∑ j : Fin N, (gSamples j - m) ^ 2
        = ∑ j : Fin N, ((gSamples j) ^ 2 - 2 * m * gSamples j + m ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = (∑ j : Fin N, ((gSamples j) ^ 2 - 2 * m * gSamples j)) +
            ∑ _j : Fin N, m ^ 2 := Finset.sum_add_distrib
      _ = ((∑ j : Fin N, (gSamples j) ^ 2) - ∑ j : Fin N, 2 * m * gSamples j) +
            (N : ℝ) * m ^ 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = (∑ j : Fin N, (gSamples j) ^ 2) - 2 * m * (∑ j : Fin N, gSamples j) +
            (N : ℝ) * m ^ 2 := by
          rw [← Finset.mul_sum]
  rw [empiricalVar_def, hexpand, hsum_eq]
  field_simp [hN_ne]
  ring

/-- Quadratic homogeneity of `empiricalVar` under scalar multiplication. -/
theorem empiricalVar_const_mul (N : ℕ) (c : ℝ) (gSamples : Fin N → ℝ) :
    empiricalVar N (fun j ↦ c * gSamples j) = c ^ 2 * empiricalVar N gSamples := by
  rw [empiricalVar_def, empiricalMean_const_mul, empiricalVar_def]
  have hsum : ∑ j : Fin N, (c * gSamples j - c * empiricalMean N gSamples) ^ 2 =
      c ^ 2 * ∑ j : Fin N, (gSamples j - empiricalMean N gSamples) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Shift invariance of `empiricalVar` under adding a constant when `0 < N`. -/
theorem empiricalVar_add_const {N : ℕ} (hN : 0 < N) (c : ℝ) (gSamples : Fin N → ℝ) :
    empiricalVar N (fun j ↦ gSamples j + c) = empiricalVar N gSamples := by
  rw [empiricalVar_def, empiricalMean_add, empiricalMean_const hN, empiricalVar_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end EmpiricalEstimators

/-! ### 5. Exact Moments and Strong Law Consistency of Monte Carlo UQ -/

section MonteCarloConsistency

variable {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob}

/-- **Exact unbiasedness of `empiricalMean`**: for `0 < N` integrable samples with common mean `μ`,
the expectation of the empirical mean estimator equals `μ`. -/
theorem integral_empiricalMean_eq {N : ℕ} (hN : 0 < N) (X : Fin N → Ω_prob → ℝ) (μ : ℝ)
    (hInt : ∀ j : Fin N, Integrable (X j) P)
    (hMean : ∀ j : Fin N, ∫ ω, X j ω ∂P = μ) :
    ∫ ω, empiricalMean N (fun j ↦ X j ω) ∂P = μ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [empiricalMean_def]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hInt j]
  simp_rw [hMean, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div,
    inv_mul_cancel_left₀ hN_ne]

/-- **Exact $L^2$ error of `empiricalMean`**: for `0 < N` pairwise independent `L²(P)` samples
with common variance `v`, `Var[\widehat{\mathbb{E}}[X]; P] = v / N`. -/
theorem variance_empiricalMean_eq {N : ℕ} (hN : 0 < N) (X : Fin N → Ω_prob → ℝ) (v : ℝ)
    (hMem : ∀ j : Fin N, MemLp (X j) 2 P)
    (hIndep : Pairwise fun j k ↦ IndepFun (X j) (X k) P)
    (hVar : ∀ j : Fin N, Var[X j; P] = v) :
    Var[fun ω ↦ empiricalMean N (fun j ↦ X j ω); P] = v / N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_eq : (fun ω ↦ empiricalMean N (fun j ↦ X j ω)) =
      fun ω ↦ (1 / (N : ℝ)) * (∑ j : Fin N, X j) ω := by
    ext ω
    simp [empiricalMean_def]
  rw [h_eq, variance_const_mul,
    IndepFun.variance_sum (fun j _ ↦ hMem j) (fun j _ k _ hjk ↦ hIndep hjk)]
  simp_rw [hVar, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

/-- As `N → ∞`, the variance of the Monte Carlo sample mean decays to `0` at rate `v / N`. -/
theorem tendsto_variance_empiricalMean_zero (X : ℕ → Ω_prob → ℝ) (v : ℝ)
    (hMem : ∀ i : ℕ, MemLp (X i) 2 P)
    (hIndep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hVar : ∀ i : ℕ, Var[X i; P] = v) :
    Tendsto (fun N : ℕ ↦ Var[fun ω ↦ empiricalMean N (fun j : Fin N ↦ X j ω); P])
      atTop (nhds 0) := by
  have h_ev : ∀ᶠ N : ℕ in atTop,
      Var[fun ω ↦ empiricalMean N (fun j : Fin N ↦ X j ω); P] = v / (N : ℝ) := by
    refine eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩
    exact variance_empiricalMean_eq hN (fun j : Fin N ↦ X j) v
      (fun j ↦ hMem j) (fun j k hjk ↦ hIndep (Fin.val_ne_of_ne hjk)) (fun j ↦ hVar j)
  have h_lim : Tendsto (fun N : ℕ ↦ v / (N : ℝ)) atTop (nhds 0) := by
    have h_inv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h_inv
  exact h_lim.congr' (h_ev.mono fun _ h ↦ h.symm)

/-- **Exact finite-sample expectation of `empiricalVar`**: for `0 < N` pairwise independent
`L²(P)` samples with common mean `μ` and common variance `v`, the `1/N` plug-in sample variance
has exact expectation `((N - 1) / N) * v`. -/
theorem integral_empiricalVar_eq [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    (X : Fin N → Ω_prob → ℝ) (μ v : ℝ)
    (hMem : ∀ j : Fin N, MemLp (X j) 2 P)
    (hIndep : Pairwise fun j k ↦ IndepFun (X j) (X k) P)
    (hMean : ∀ j : Fin N, ∫ ω, X j ω ∂P = μ)
    (hVar : ∀ j : Fin N, Var[X j; P] = v) :
    ∫ ω, empiricalVar N (fun j ↦ X j ω) ∂P = ((N - 1 : ℝ) / N) * v := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set Xbar : Ω_prob → ℝ := fun ω ↦ empiricalMean N (fun j ↦ X j ω)
  have hXbar_mem : MemLp Xbar 2 P := by
    have h_eq : Xbar = fun ω ↦ (1 / (N : ℝ)) * (∑ j : Fin N, X j) ω := by
      ext ω
      simp [Xbar, empiricalMean_def]
    rw [h_eq]
    exact (memLp_finsetSum' Finset.univ fun j _ ↦ hMem j).const_mul (1 / (N : ℝ))
  have h_pt : (fun ω ↦ empiricalVar N (fun j ↦ X j ω)) =
      fun ω ↦ ((1 / (N : ℝ)) * ∑ j : Fin N, (X j ω) ^ 2) - (Xbar ω) ^ 2 := by
    ext ω
    exact empiricalVar_eq_mean_sq_sub_sq_mean hN (fun j ↦ X j ω)
  have hInt_sq : Integrable (fun ω ↦ (1 / (N : ℝ)) * ∑ j : Fin N, (X j ω) ^ 2) P :=
    (integrable_finsetSum _ fun j _ ↦ (hMem j).integrable_sq).const_mul (1 / (N : ℝ))
  have h_int_j : ∀ j : Fin N, ∫ ω, (X j ω) ^ 2 ∂P = v + μ ^ 2 := fun j ↦ by
    have hsub := variance_eq_sub (hMem j)
    change Var[X j; P] = (∫ ω, (X j ω) ^ 2 ∂P) - (∫ ω, X j ω ∂P) ^ 2 at hsub
    rw [hVar j, hMean j] at hsub
    linarith
  have h_int_bar : ∫ ω, (Xbar ω) ^ 2 ∂P = v / N + μ ^ 2 := by
    have hsub := variance_eq_sub hXbar_mem
    change Var[Xbar; P] = (∫ ω, (Xbar ω) ^ 2 ∂P) - (∫ ω, Xbar ω ∂P) ^ 2 at hsub
    have hbar_mean : ∫ ω, Xbar ω ∂P = μ :=
      integral_empiricalMean_eq hN X μ (fun j ↦ (hMem j).integrable one_le_two) hMean
    have hbar_var : Var[Xbar; P] = v / N :=
      variance_empiricalMean_eq hN X v hMem hIndep hVar
    rw [hbar_var, hbar_mean] at hsub
    linarith
  rw [h_pt, integral_sub hInt_sq hXbar_mem.integrable_sq, integral_const_mul,
    integral_finsetSum _ fun j _ ↦ (hMem j).integrable_sq]
  simp_rw [h_int_j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [h_int_bar]
  field_simp [hN_ne]
  ring

/-- Asymptotic unbiasedness of the `1/N` empirical variance estimator as `N → ∞`:
`𝔼[\widehat{\mathrm{Var}}_N[X]] → v`. -/
theorem tendsto_integral_empiricalVar_eq [IsProbabilityMeasure P]
    (X : ℕ → Ω_prob → ℝ) (μ v : ℝ)
    (hMem : ∀ i : ℕ, MemLp (X i) 2 P)
    (hIndep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hMean : ∀ i : ℕ, ∫ ω, X i ω ∂P = μ)
    (hVar : ∀ i : ℕ, Var[X i; P] = v) :
    Tendsto (fun N : ℕ ↦ ∫ ω, empiricalVar N (fun j : Fin N ↦ X j ω) ∂P) atTop (nhds v) := by
  have h_ev : ∀ᶠ N : ℕ in atTop,
      ∫ ω, empiricalVar N (fun j : Fin N ↦ X j ω) ∂P = (1 - (N : ℝ)⁻¹) * v := by
    refine eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    rw [integral_empiricalVar_eq hN (fun j : Fin N ↦ X j) μ v (fun j ↦ hMem j)
      (fun j k hjk ↦ hIndep (Fin.val_ne_of_ne hjk)) (fun j ↦ hMean j) (fun j ↦ hVar j)]
    field_simp [hN_ne]
  have h_lim : Tendsto (fun N : ℕ ↦ (1 - (N : ℝ)⁻¹) * v) atTop (nhds v) := by
    have h_inv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h_one : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    have h_v : Tendsto (fun _ : ℕ ↦ v) atTop (nhds v) := tendsto_const_nhds
    simpa using (h_one.sub h_inv).mul h_v
  exact h_lim.congr' (h_ev.mono fun _ h ↦ h.symm)

/-- **Strong Law of Large Numbers for `empiricalMean`**: for pairwise independent, identically
distributed integrable random variables `X`, `\widehat{\mathbb{E}}_N[X]` converges almost surely
to `𝔼[X₀]` as `N → ∞`. -/
theorem tendsto_empiricalMean_ae (X : ℕ → Ω_prob → ℝ)
    (hInt : Integrable (X 0) P)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ empiricalMean N (fun j : Fin N ↦ X j ω))
      atTop (nhds (∫ ω', X 0 ω' ∂P)) := by
  have h_slln := strong_law_ae_real X hInt hindep hident
  filter_upwards [h_slln] with ω hω
  refine hω.congr fun N ↦ ?_
  rw [empiricalMean_def, Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) N, one_div_mul_eq_div]

/-- **Strong Law of Large Numbers for `empiricalVar`**: for pairwise independent, identically
distributed random variables `X` in `L²(P)`, `\widehat{\mathrm{Var}}_N[X]` converges almost surely
to `Var[X₀; P]` as `N → ∞`. -/
theorem tendsto_empiricalVar_ae [IsProbabilityMeasure P] (X : ℕ → Ω_prob → ℝ)
    (hMem : MemLp (X 0) 2 P)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ empiricalVar N (fun j : Fin N ↦ X j ω))
      atTop (nhds (Var[X 0; P])) := by
  let Y : ℕ → Ω_prob → ℝ := fun i ω ↦ (X i ω) ^ 2
  have h_sq_meas : Measurable (fun t : ℝ ↦ t ^ 2) := measurable_id.pow_const 2
  have hInt : Integrable (X 0) P := hMem.integrable one_le_two
  have hInt_sq : Integrable (Y 0) P := hMem.integrable_sq
  have hindep_sq : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P :=
    fun i j hij ↦ (hindep hij).comp h_sq_meas h_sq_meas
  have hident_sq : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) P P :=
    fun i ↦ (hident i).comp h_sq_meas
  have h_ae_mean := strong_law_ae_real X hInt hindep hident
  have h_ae_sq := strong_law_ae_real Y hInt_sq hindep_sq hident_sq
  filter_upwards [h_ae_mean, h_ae_sq] with ω hω₁ hω₂
  have h_sub : Tendsto (fun N : ℕ ↦
      ((∑ i ∈ Finset.range N, Y i ω) / (N : ℝ)) -
        ((∑ i ∈ Finset.range N, X i ω) / (N : ℝ)) ^ 2)
      atTop (nhds ((∫ ω', Y 0 ω' ∂P) - (∫ ω', X 0 ω' ∂P) ^ 2)) :=
    hω₂.sub (hω₁.pow 2)
  have h_var_eq : (∫ ω', Y 0 ω' ∂P) - (∫ ω', X 0 ω' ∂P) ^ 2 = Var[X 0; P] := by
    simpa [Y] using (variance_eq_sub hMem).symm
  rw [h_var_eq] at h_sub
  refine h_sub.congr' ?_
  filter_upwards [eventually_atTop.2 ⟨1, fun N hN ↦ hN⟩] with N hN
  rw [empiricalVar_eq_mean_sq_sub_sq_mean hN, empiricalMean_def,
    Fin.sum_univ_eq_sum_range (fun i ↦ (X i ω) ^ 2) N,
    Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) N, one_div_mul_eq_div, one_div_mul_eq_div]

/-- Almost-sure convergence of the empirical predictive mean `\widehat{\mathbb{E}}[u](x)` for
i.i.d. Monte Carlo draws `u^(j)(x) = μ_u^(j)(x) + σ_u(x) * ε_u^(j)` to the exact predictive mean
`𝔼[μ_u^(0)(x)]`. -/
theorem tendsto_empiricalMean_predictiveSol_ae {d : ℕ}
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (μ_seq ε_seq : ℕ → Ω_prob → ℝ)
    (hMem : MemLp (μ_seq 0) 2 P)
    (hε : HasLaw (ε_seq 0) (gaussianReal 0 1) P)
    (hPairIndep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (μ_seq i ω, ε_seq i ω)) (fun ω ↦ (μ_seq j ω, ε_seq j ω)) P)
    (hPairIdent : ∀ i : ℕ,
      IdentDistrib (fun ω ↦ (μ_seq i ω, ε_seq i ω)) (fun ω ↦ (μ_seq 0 ω, ε_seq 0 ω)) P P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ empiricalMean N (fun j : Fin N ↦ μ_seq j ω + σ_u x * ε_seq j ω))
      atTop (nhds (∫ ω', μ_seq 0 ω' ∂P)) := by
  let U : ℕ → Ω_prob → ℝ := fun i ω ↦ μ_seq i ω + σ_u x * ε_seq i ω
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 + σ_u x * p.2
  have hf : Measurable f := measurable_fst.add (measurable_const_mul (σ_u x) |>.comp measurable_snd)
  have hProb : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hε_int : Integrable (ε_seq 0) P :=
    hε.integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hU_int : Integrable (U 0) P := (hMem.integrable one_le_two).add (hε_int.const_mul (σ_u x))
  have hU_indep : Pairwise fun i j ↦ IndepFun (U i) (U j) P :=
    fun i j hij ↦ (hPairIndep hij).comp hf hf
  have hU_ident : ∀ i : ℕ, IdentDistrib (U i) (U 0) P P :=
    fun i ↦ (hPairIdent i).comp hf
  have h_ae := tendsto_empiricalMean_ae U hU_int hU_indep hU_ident
  have hU_mean : ∫ ω', U 0 ω' ∂P = ∫ ω', μ_seq 0 ω' ∂P := by
    have hε_mean : ∫ ω', ε_seq 0 ω' ∂P = 0 := by rw [hε.integral_eq, integral_id_gaussianReal]
    simp_rw [U]
    rw [integral_add (hMem.integrable one_le_two) (hε_int.const_mul (σ_u x)),
      integral_const_mul, hε_mean, mul_zero, add_zero]
  simpa only [hU_mean] using h_ae

/-- Almost-sure convergence of the empirical predictive variance `\widehat{\mathrm{Var}}[u](x)` for
i.i.d. Monte Carlo draws `u^(j)(x) = μ_u^(j)(x) + σ_u(x) * ε_u^(j)` to the exact epistemic +
aleatoric decomposition `Var[μ_u^(0)(x)] + σ_u(x)^2`. -/
theorem tendsto_empiricalVar_predictiveSol_ae {d : ℕ}
    (σ_u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (μ_seq ε_seq : ℕ → Ω_prob → ℝ)
    (hMem : MemLp (μ_seq 0) 2 P)
    (hε : HasLaw (ε_seq 0) (gaussianReal 0 1) P)
    (hIndep0 : IndepFun (μ_seq 0) (ε_seq 0) P)
    (hPairIndep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (μ_seq i ω, ε_seq i ω)) (fun ω ↦ (μ_seq j ω, ε_seq j ω)) P)
    (hPairIdent : ∀ i : ℕ,
      IdentDistrib (fun ω ↦ (μ_seq i ω, ε_seq i ω)) (fun ω ↦ (μ_seq 0 ω, ε_seq 0 ω)) P P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ empiricalVar N (fun j : Fin N ↦ μ_seq j ω + σ_u x * ε_seq j ω))
      atTop (nhds (Var[μ_seq 0; P] + (σ_u x) ^ 2)) := by
  let U : ℕ → Ω_prob → ℝ := fun i ω ↦ μ_seq i ω + σ_u x * ε_seq i ω
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 + σ_u x * p.2
  have hf : Measurable f := measurable_fst.add (measurable_const_mul (σ_u x) |>.comp measurable_snd)
  have hProb : IsProbabilityMeasure P := hε.isProbabilityMeasure
  have hε_mem : MemLp (ε_seq 0) 2 P := hε.memLp (memLp_id_gaussianReal 2)
  have hU_mem : MemLp (U 0) 2 P := hMem.add (hε_mem.const_mul (σ_u x))
  have hU_indep : Pairwise fun i j ↦ IndepFun (U i) (U j) P :=
    fun i j hij ↦ (hPairIndep hij).comp hf hf
  have hU_ident : ∀ i : ℕ, IdentDistrib (U i) (U 0) P P :=
    fun i ↦ (hPairIdent i).comp hf
  have h_ae := tendsto_empiricalVar_ae U hU_mem hU_indep hU_ident
  have hU_var : Var[U 0; P] = Var[μ_seq 0; P] + (σ_u x) ^ 2 := by
    have hε_var : Var[ε_seq 0; P] = 1 := by
      rw [hε.variance_eq, variance_id_gaussianReal]
      norm_num
    have hσ_indep : IndepFun (μ_seq 0) (fun ω ↦ σ_u x * ε_seq 0 ω) P :=
      hIndep0.comp measurable_id (measurable_const_mul (σ_u x))
    rw [show U 0 = fun ω ↦ μ_seq 0 ω + σ_u x * ε_seq 0 ω from rfl,
      hσ_indep.variance_fun_add hMem (hε_mem.const_mul (σ_u x)), variance_const_mul, hε_var,
      mul_one]
  simpa only [hU_var] using h_ae

end MonteCarloConsistency

/-! ### 6. Relative $L^2$ Error Metric -/

section RelativeL2Error

variable {d : ℕ}

/-- Relative $L^2(\Omega)$ error metric
`‖uPred - uRef‖_{L^2(Ω)} / ‖uRef‖_{L^2(Ω)}` used across the paper's benchmark tables. -/
noncomputable def relativeL2ErrorOn (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (uRef uPred : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (∫ x in Ω, (uPred x - uRef x) ^ 2) / Real.sqrt (∫ x in Ω, (uRef x) ^ 2)

/-- Definitional unfolding of `relativeL2ErrorOn`. -/
theorem relativeL2ErrorOn_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (uRef uPred : EuclideanSpace ℝ (Fin d) → ℝ) :
    relativeL2ErrorOn Ω uRef uPred =
      Real.sqrt (∫ x in Ω, (uPred x - uRef x) ^ 2) / Real.sqrt (∫ x in Ω, (uRef x) ^ 2) :=
  rfl

/-- The relative $L^2$ error is always nonnegative. -/
theorem relativeL2ErrorOn_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (uRef uPred : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ relativeL2ErrorOn Ω uRef uPred :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Exact agreement `uPred = uRef` yields zero relative $L^2$ error. -/
@[simp]
theorem relativeL2ErrorOn_self (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (uRef : EuclideanSpace ℝ (Fin d) → ℝ) :
    relativeL2ErrorOn Ω uRef uRef = 0 := by
  simp [relativeL2ErrorOn_def]

/-- Scale invariance of the relative $L^2$ error under nonzero constant rescaling `c ≠ 0`. -/
theorem relativeL2ErrorOn_scale_invariant (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (uRef uPred : EuclideanSpace ℝ (Fin d) → ℝ) {c : ℝ} (hc : c ≠ 0) :
    relativeL2ErrorOn Ω (fun x ↦ c * uRef x) (fun x ↦ c * uPred x) =
      relativeL2ErrorOn Ω uRef uPred := by
  have hnum_eq : ∫ x in Ω, (c * uPred x - c * uRef x) ^ 2 =
      c ^ 2 * ∫ x in Ω, (uPred x - uRef x) ^ 2 := by
    have hpt : (fun x ↦ (c * uPred x - c * uRef x) ^ 2) =
        fun x ↦ c ^ 2 * (uPred x - uRef x) ^ 2 := by
      ext x
      ring
    rw [hpt, integral_const_mul]
  have hden_eq : ∫ x in Ω, (c * uRef x) ^ 2 = c ^ 2 * ∫ x in Ω, (uRef x) ^ 2 := by
    have hpt : (fun x ↦ (c * uRef x) ^ 2) = fun x ↦ c ^ 2 * (uRef x) ^ 2 := by
      ext x
      ring
    rw [hpt, integral_const_mul]
  rw [relativeL2ErrorOn_def, relativeL2ErrorOn_def, hnum_eq, hden_eq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- When `0 < ∫ x in Ω, (uRef x)^2` and `(uPred - uRef)^2` is integrable on `Ω`, the relative $L^2$
error vanishes if and only if `uPred` agrees with `uRef` almost everywhere on `Ω`. -/
theorem relativeL2ErrorOn_eq_zero_iff (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (uRef uPred : EuclideanSpace ℝ (Fin d) → ℝ)
    (hRef : 0 < ∫ x in Ω, (uRef x) ^ 2)
    (hDiff : IntegrableOn (fun x ↦ (uPred x - uRef x) ^ 2) Ω volume) :
    relativeL2ErrorOn Ω uRef uPred = 0 ↔ ∀ᵐ x ∂(volume.restrict Ω), uPred x = uRef x := by
  have hden_pos : 0 < Real.sqrt (∫ x in Ω, (uRef x) ^ 2) := Real.sqrt_pos.mpr hRef
  have hnum_nonneg : 0 ≤ ∫ x in Ω, (uPred x - uRef x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [relativeL2ErrorOn_def, div_eq_zero_iff, or_iff_left hden_pos.ne',
    Real.sqrt_eq_zero hnum_nonneg,
    integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hDiff]
  refine ⟨fun h ↦ h.mono fun x hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx),
    fun h ↦ h.mono fun x hx ↦ by simp [hx]⟩

/-- Squared relative $L^2$ error scaled by the reference $L^2$ energy recovers the squared $L^2$
prediction error whenever `0 < ∫ x in Ω, (uRef x)^2`. -/
theorem relativeL2ErrorOn_sq_mul_ref (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (uRef uPred : EuclideanSpace ℝ (Fin d) → ℝ)
    (hRef : 0 < ∫ x in Ω, (uRef x) ^ 2) :
    (relativeL2ErrorOn Ω uRef uPred) ^ 2 * (∫ x in Ω, (uRef x) ^ 2) =
      ∫ x in Ω, (uPred x - uRef x) ^ 2 := by
  have hnum_nonneg : 0 ≤ ∫ x in Ω, (uPred x - uRef x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [relativeL2ErrorOn_def, div_pow, Real.sq_sqrt hnum_nonneg, Real.sq_sqrt hRef.le,
    div_mul_cancel₀ _ hRef.ne']

end RelativeL2Error

/-! ### 7. Concrete Non-Degenerate Witness -/

section Witness

/-- Product probability measure on `ℝ × ℝ` modeling independent standard normal latent randomness
`ω_E ~ N(0, 1)` and decoder aleatoric noise `ε_u ~ N(0, 1)`. -/
def exampleLatentNoiseMeasure : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- The product measure `exampleLatentNoiseMeasure` is a probability measure. -/
instance instIsProbabilityMeasureExampleLatentNoiseMeasure :
    IsProbabilityMeasure exampleLatentNoiseMeasure := by
  rw [exampleLatentNoiseMeasure]
  infer_instance

/-- Concrete 1D confidence-aware encoder with confidence `(1/2, 1/4)` and feature `(1, -1)`. -/
def witnessEncoder : ConfidenceEncoder 1 2 where
  confidence := fun _ ↦ WithLp.toLp 2 ![1 / 2, 1 / 4]
  feature := fun _ ↦ WithLp.toLp 2 ![1, -1]
  confidence_mem_Icc := fun _ i ↦ by
    fin_cases i <;> norm_num

private theorem witnessEncoder_confidence (x : EuclideanSpace ℝ (Fin 1)) :
    witnessEncoder.confidence x = WithLp.toLp 2 ![1 / 2, 1 / 4] :=
  rfl

private theorem witnessEncoder_feature (x : EuclideanSpace ℝ (Fin 1)) :
    witnessEncoder.feature x = WithLp.toLp 2 ![1, -1] :=
  rfl

/-- Concrete prior latent field `(x, (ω_E, ε_u)) ↦ (ω_E, 0)` driven by `ω_E`. -/
def witnessLatentPrior (_ : EuclideanSpace ℝ (Fin 1)) (ω : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ω.1, 0]

private theorem witnessLatentPrior_apply_zero (x : EuclideanSpace ℝ (Fin 1)) (ω : ℝ × ℝ) :
    witnessLatentPrior x ω 0 = ω.1 :=
  rfl

/-- Concrete shared-latent dual decoders on `d = 1, M = 2`: `solDecoder` outputs `2 * z₁_0`
and `corrDecoder` outputs `-z₁_0` so that the correction anti-correlates with the solution. -/
def witnessDualDecoders : DualOperatorDecoders 1 2 where
  solDecoder :=
    { hiddenWidth := 2
      hidden := .nil
      output :=
        { weightMatrix := Matrix.of ![![2, 0]]
          bias := 0 } }
  corrDecoder :=
    { hiddenWidth := 2
      hidden := .nil
      output :=
        { weightMatrix := Matrix.of ![![-1, 0]]
          bias := 0 } }

private theorem witness_solMean_eq (x : EuclideanSpace ℝ (Fin 1)) (ω : ℝ × ℝ) :
    dualDecoderSolMean witnessEncoder witnessLatentPrior witnessDualDecoders unitInterval1D x ω =
      1 + ω.1 := by
  rw [dualDecoderSolMean_def, IntegralOperatorDecoder.eval_def]
  simp only [witnessDualDecoders, IntegralHiddenStack.eval_nil, AffineOutputLayer.apply_coord,
    add_zero, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, ConfidenceEncoder.encode_apply,
    witnessEncoder_confidence, witnessEncoder_feature, witnessLatentPrior_apply_zero]
  ring

private theorem witness_correction_eq (x : EuclideanSpace ℝ (Fin 1)) (ω : ℝ × ℝ) :
    dualDecoderCorrection witnessEncoder witnessLatentPrior witnessDualDecoders
        unitInterval1D x ω =
      -(1 + ω.1) / 2 := by
  rw [dualDecoderCorrection_def, IntegralOperatorDecoder.eval_def]
  simp only [witnessDualDecoders, IntegralHiddenStack.eval_nil, AffineOutputLayer.apply_coord,
    add_zero, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, ConfidenceEncoder.encode_apply,
    witnessEncoder_confidence, witnessEncoder_feature, witnessLatentPrior_apply_zero]
  ring

private theorem hasLaw_fst_example :
    HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) exampleLatentNoiseMeasure := by
  rw [exampleLatentNoiseMeasure]
  exact measurePreserving_fst.hasLaw

private theorem hasLaw_snd_example :
    HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) exampleLatentNoiseMeasure := by
  rw [exampleLatentNoiseMeasure]
  exact measurePreserving_snd.hasLaw

private theorem indepFun_fst_snd_example :
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) exampleLatentNoiseMeasure := by
  rw [exampleLatentNoiseMeasure]
  exact indepFun_prod measurable_id measurable_id

/-- Concrete predictive variance decomposition on `witnessDualDecoders` with nonzero aleatoric
standard deviation `σ_u(x) = 3/5`: total variance equals epistemic variance `1` plus aleatoric
variance `(3/5)^2`. -/
theorem witness_predictive_variance (x : EuclideanSpace ℝ (Fin 1)) :
    Var[predictiveSolRV
        (dualDecoderSolMean witnessEncoder witnessLatentPrior witnessDualDecoders unitInterval1D)
        (fun _ ↦ (3 : ℝ) / 5) Prod.snd x; exampleLatentNoiseMeasure] =
      1 + ((3 : ℝ) / 5) ^ 2 := by
  have hsol_eq :
      dualDecoderSolMean witnessEncoder witnessLatentPrior witnessDualDecoders unitInterval1D x =
        fun ω ↦ 1 + ω.1 :=
    funext (witness_solMean_eq x)
  have hfst_mem : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 exampleLatentNoiseMeasure :=
    hasLaw_fst_example.memLp (memLp_id_gaussianReal 2)
  have hsol_mem :
      MemLp (dualDecoderSolMean witnessEncoder witnessLatentPrior witnessDualDecoders
        unitInterval1D x) 2 exampleLatentNoiseMeasure := by
    rw [hsol_eq]
    exact (memLp_const 1).add hfst_mem
  have h_indep :
      IndepFun (dualDecoderSolMean witnessEncoder witnessLatentPrior witnessDualDecoders
        unitInterval1D x) Prod.snd exampleLatentNoiseMeasure := by
    rw [hsol_eq]
    exact indepFun_fst_snd_example.comp (measurable_const.add measurable_id) measurable_id
  have hvar_sol :
      Var[dualDecoderSolMean witnessEncoder witnessLatentPrior witnessDualDecoders
        unitInterval1D x; exampleLatentNoiseMeasure] = 1 := by
    rw [hsol_eq, variance_const_add hfst_mem.aestronglyMeasurable 1,
      hasLaw_fst_example.variance_eq, variance_id_gaussianReal]
    norm_num
  rw [variance_dualDecoder_predictiveSol witnessEncoder witnessLatentPrior witnessDualDecoders
    unitInterval1D (fun _ ↦ (3 : ℝ) / 5) Prod.snd x hsol_mem hasLaw_snd_example h_indep,
    hvar_sol]

/-- Concrete shared-latent covariance preservation and strict forcing variance reduction under
negative covariance (`cov = -1/2 < 0`). -/
theorem witness_neg_cov_forcing_reduction (x : EuclideanSpace ℝ (Fin 1)) :
    cov[predictiveSolRV
        (dualDecoderSolMean witnessEncoder witnessLatentPrior witnessDualDecoders unitInterval1D)
        (fun _ ↦ (3 : ℝ) / 5) Prod.snd x,
        dualDecoderCorrection witnessEncoder witnessLatentPrior witnessDualDecoders
          unitInterval1D x; exampleLatentNoiseMeasure] = -(1 / 2 : ℝ) ∧
      Var[fun ω ↦ latentCorrectedForcing (fun u y ↦ u y)
          (dualDecoderSolMean witnessEncoder witnessLatentPrior witnessDualDecoders unitInterval1D)
          (fun _ y ω ↦ dualDecoderCorrection witnessEncoder witnessLatentPrior witnessDualDecoders
            unitInterval1D y ω)
          (fun y ω ↦ witnessEncoder.encode witnessLatentPrior y ω) x ω;
          exampleLatentNoiseMeasure] <
        Var[dualDecoderSolMean witnessEncoder witnessLatentPrior witnessDualDecoders
          unitInterval1D x; exampleLatentNoiseMeasure] +
          Var[dualDecoderCorrection witnessEncoder witnessLatentPrior witnessDualDecoders
            unitInterval1D x; exampleLatentNoiseMeasure] := by
  have hsol_eq :
      dualDecoderSolMean witnessEncoder witnessLatentPrior witnessDualDecoders unitInterval1D x =
        fun ω ↦ 1 + ω.1 :=
    funext (witness_solMean_eq x)
  have hcorr_eq :
      dualDecoderCorrection witnessEncoder witnessLatentPrior witnessDualDecoders
          unitInterval1D x =
        fun ω ↦ -(1 + ω.1) / 2 :=
    funext (witness_correction_eq x)
  have hfst_mem : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 exampleLatentNoiseMeasure :=
    hasLaw_fst_example.memLp (memLp_id_gaussianReal 2)
  have hsol_mem :
      MemLp (dualDecoderSolMean witnessEncoder witnessLatentPrior witnessDualDecoders
        unitInterval1D x) 2 exampleLatentNoiseMeasure := by
    rw [hsol_eq]
    exact (memLp_const 1).add hfst_mem
  have hcorr_mem :
      MemLp (dualDecoderCorrection witnessEncoder witnessLatentPrior witnessDualDecoders
        unitInterval1D x) 2 exampleLatentNoiseMeasure := by
    have hcorr_mul :
        dualDecoderCorrection witnessEncoder witnessLatentPrior witnessDualDecoders
            unitInterval1D x =
          fun ω : ℝ × ℝ ↦ (-(1 / 2 : ℝ)) * (1 + ω.1) := by
      rw [hcorr_eq]
      ext ω
      ring
    rw [hcorr_mul]
    exact ((memLp_const 1).add hfst_mem).const_mul (-(1 / 2 : ℝ))
  have h_indep_pair :
      IndepFun
        (fun ω ↦ (dualDecoderSolMean witnessEncoder witnessLatentPrior witnessDualDecoders
          unitInterval1D x ω,
          dualDecoderCorrection witnessEncoder witnessLatentPrior witnessDualDecoders
            unitInterval1D x ω))
        Prod.snd exampleLatentNoiseMeasure := by
    have h_pair_eq :
        (fun ω ↦ (dualDecoderSolMean witnessEncoder witnessLatentPrior witnessDualDecoders
          unitInterval1D x ω,
          dualDecoderCorrection witnessEncoder witnessLatentPrior witnessDualDecoders
            unitInterval1D x ω)) =
          (fun t : ℝ ↦ (1 + t, -(1 + t) / 2)) ∘ Prod.fst := by
      ext ω <;> simp [hsol_eq, hcorr_eq]
    rw [h_pair_eq]
    have hmeas : Measurable (fun t : ℝ ↦ (1 + t, -(1 + t) / 2)) :=
      (measurable_const.add measurable_id).prodMk
        (((measurable_const.add measurable_id).neg).div_const 2)
    exact indepFun_fst_snd_example.comp hmeas measurable_id
  have hcov_val :
      cov[dualDecoderSolMean witnessEncoder witnessLatentPrior witnessDualDecoders
        unitInterval1D x,
        dualDecoderCorrection witnessEncoder witnessLatentPrior witnessDualDecoders
          unitInterval1D x; exampleLatentNoiseMeasure] = -(1 / 2 : ℝ) := by
    have hcorr_rew :
        (fun ω : ℝ × ℝ ↦ -(1 + ω.1) / 2) = fun ω : ℝ × ℝ ↦ (-(1 / 2 : ℝ)) * (1 + ω.1) := by
      ext ω
      ring
    rw [hsol_eq, hcorr_eq, hcorr_rew, covariance_const_mul_right,
      covariance_self (X := fun ω : ℝ × ℝ ↦ 1 + ω.1)
        ((memLp_const 1).add hfst_mem).aemeasurable,
      variance_const_add (X := Prod.fst) hfst_mem.aestronglyMeasurable 1,
      hasLaw_fst_example.variance_eq, variance_id_gaussianReal]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [cov_dualDecoder_predictiveSol_correction witnessEncoder witnessLatentPrior
      witnessDualDecoders unitInterval1D (fun _ ↦ (3 : ℝ) / 5) Prod.snd x
      hsol_mem hcorr_mem hasLaw_snd_example h_indep_pair, hcov_val]
  · simp_rw [latentCorrectedForcing_def]
    exact variance_sum_lt_of_neg_cov hsol_mem hcorr_mem (by linarith [hcov_val])

/-- Concrete relative $L^2$ error evaluation on `unitInterval1D` comparing constant reference
`uRef = 1` and constant prediction `uPred = 2`. -/
theorem witness_relativeL2ErrorOn_unitInterval1D :
    relativeL2ErrorOn unitInterval1D (fun _ ↦ 1) (fun _ ↦ 2) = 1 ∧
      0 < ∫ _x in unitInterval1D, (1 : ℝ) ^ 2 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ (Fin 1 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)
  have hpre : unitInterval1D = e ⁻¹' (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_unitInterval1D, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_one]
    rfl
  have hmeas_pi :
      NullMeasurableSet (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) volume :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
  have hvol : volume unitInterval1D = 1 := by
    rw [hpre, hmp.measure_preimage hmeas_pi, MeasureTheory.volume_pi_pi, Fin.prod_univ_one,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hint_one : ∫ _x in unitInterval1D, (1 : ℝ) ^ 2 = 1 := by
    simp [integral_const, Measure.real_def, hvol]
  refine ⟨?_, ?_⟩
  · rw [relativeL2ErrorOn_def]
    have hnum_fn :
        (fun _x : EuclideanSpace ℝ (Fin 1) ↦ ((2 : ℝ) - 1) ^ 2) =
          fun _x ↦ (1 : ℝ) ^ 2 := by
      ext
      norm_num
    rw [hnum_fn, hint_one, Real.sqrt_one, div_one]
  · rw [hint_one]
    exact zero_lt_one

end Witness

end Papers.arxiv_2603_24948
