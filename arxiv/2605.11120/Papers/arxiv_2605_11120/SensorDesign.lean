module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raktim Bhattacharya, "Sensor Design for
   Accuracy-Bounded Estimation via Maximum-Entropy Likelihood Synthesis", arXiv:2605.11120 (v1),
   https://arxiv.org/abs/2605.11120. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_11120.Framework
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Likelihood Parameterization and Sensor Design

This module formalizes parametric likelihood distillation, desired posterior performance
specifications, the two-layer sensor design architecture, recursive particle-filtering
integration, and design diagnostics under standard Lean axioms.

Given particle maximum-entropy weights $w_k^{\mathrm{opt}}$ and target likelihood
$L_{k,i}^\star = w_{k,i}^{\mathrm{opt}} / w_{k,i}^-$, parametric distillation fits Gaussian
mixtures, exponential families, or $R$-sensor Gaussian kernel suites (parameterized
unconstrainedly via softmax weights and log-bandwidths) by scale-invariant log-domain weighted
least squares. Zero fitting loss recovers $L_k^\star$ up to positive scaling and reproduces
$w_k^{\mathrm{opt}}$ under Bayesian updating; on injective particle supports, placing $R = N$
kernels at the particle locations drives both the scale-invariant fitting error to $0$ and the
realized weights to the ideal update as $h \to 0^+$.

Specializing the desired posterior to $\delta_{\hat{x}_k}$ identifies the $2$-Wasserstein
distance with the root-mean-square error $\sqrt{\sum_i w_{k,i}^+ \mathrm{dist}(x_{k,i},
\hat{x}_k)^2}$. Embedding the two-layer architecture into recursive state estimation yields
deterministic multi-start candidate selection, realizability gap diagnostics $\Delta_k =
\mathcal{D}(\pi_k^{+,\mathrm{real}}, \pi_k^\star) - \varepsilon_k$, and effective sample size
bounds $1 \le \mathrm{ESS}(w) \le N$ governing resampling.

## Main declarations

- Parametric likelihoods: `SensorSuiteParams`, `IsValidSensorParams`, `softmaxWeights`,
  `expBandwidths`, `sensorParamsOfUnconstrained`, `sensorMixtureLikelihood`, `mogLikelihood`,
  `expFamilyLikelihood`.
- Distillation and scale-invariant fitting: `normalizedWeights`, `rawDistillationLoss`,
  `logResidual`, `weightedMeanResidual`, `scaleInvariantFittingLoss`, `sensorDesignObjective`,
  `scaleInvariantFittingLoss_eq_zero_iff`, `particleSupportSensorSuite`,
  `tendsto_scaleInvariantFittingLoss_particleSupportSensorSuite`.
- Desired posterior specification: `wassersteinEDist_finiteProbMeasure_dirac_right`,
  `wassersteinEDist_two_finiteProbMeasure_dirac`,
  `wassersteinEDist_two_finiteProbMeasure_dirac_norm`.
- Two-layer architecture, ESS, Algorithms 1 & 2, and diagnostics: `realizabilityGap`,
  `realizabilityGap_le_of_triangle`, `effectiveSampleSize`, `one_le_effectiveSampleSize`,
  `effectiveSampleSize_le_card`, `realizedWeights`, `needsResampling`, `selectBestCandidate`,
  `Layer2FitResult`, `layer2SensorFit`, `TwoLayerStepResult`, `twoLayerSensorStep`,
  `RecursiveFilterState`, `recursiveSensorStep`, `exists_nondegenerate_sensorDesign_witness`.

## Source correspondence

- `main_v2.tex` (`arXiv:2605.11120v1`, Section 5
  `\label{sec:sensor_design}`):
  - Section 5.1 (`\label{sec:parameterization}`), Eqs. `\eqref{eq:mog_likelihood}`,
    `\eqref{eq:distillation}`: `mogLikelihood`, `expFamilyLikelihood`, `normalizedWeights`,
    `rawDistillationLoss`.
  - Section 5.2 (`\label{sec:desired_posterior}`), Eq. `\eqref{eq:rms_bound}`:
    `wassersteinEDist_two_finiteProbMeasure_dirac`,
    `wassersteinEDist_two_finiteProbMeasure_dirac_norm`.
  - Section 5.3 (`\label{sec:two_layer}`), Eq. `\eqref{eq:realizability_gap}`:
    `realizabilityGap`, `realizabilityGap_nonpos_iff`, `realizabilityGap_le_of_triangle`.
  - Section 5.4 (`\label{sec:placement}`), Eqs. `\eqref{eq:sensor_mixture}`,
    `\eqref{eq:sensor_design}`, `\eqref{eq:realizable_update}`, Algorithm 1 (`\label{alg:layer2}`),
    and Algorithm 2 (`\label{alg:sensor_design}`): `SensorSuiteParams`, `IsValidSensorParams`,
    `softmaxWeights`, `expBandwidths`, `sensorParamsOfUnconstrained`, `sensorMixtureLikelihood`,
    `logResidual`, `weightedMeanResidual`, `scaleInvariantFittingLoss`, `sensorDesignObjective`,
    `scaleInvariantFittingLoss_const_mul_right`, `rawDistillationLoss_scale_eq`,
    `scaleInvariantFittingLoss_eq_zero_iff`,
    `particleBayesUpdate_eq_of_scaleInvariantFittingLoss_eq_zero`,
    `tendsto_scaleInvariantFittingLoss_particleSupportSensorSuite`, `realizedWeights`,
    `selectBestCandidate`, `layer2SensorFit`, `twoLayerSensorStep`, `recursiveSensorStep`.
  - Section 5.5 (`\label{sec:diagnostics}`): `realizabilityGap`, `effectiveSampleSize`,
    `one_le_effectiveSampleSize`, `effectiveSampleSize_le_card`,
    `effectiveSampleSize_eq_card_iff`, `effectiveSampleSize_eq_one_iff`, `needsResampling_iff`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_11120

private lemma exists_pos_of_isWeightVec {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : MeasureTheory.IsWeightVec w) : ∃ i : ι, 0 < w i := by
  by_contra h
  push Not at h
  have hzero : ∀ i : ι, w i = 0 := fun i ↦ le_antisymm (h i) (hw.nonneg i)
  have hsum : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
  linarith [hw.sum_eq_one]

/-! ### 1. Parametric likelihood families and unconstrained reparameterization -/

section ParametricLikelihoods

/-- Parameters `θ = (s, α, h)` of an `R`-sensor Gaussian kernel mixture likelihood on `E`. -/
@[ext]
structure SensorSuiteParams (E : Type*) (R : ℕ) where
  /-- Sensor center positions `s_{k,r} ∈ E`. -/
  positions : Fin R → E
  /-- Sensor mixing weights `α_{k,r}`. -/
  weights : Fin R → ℝ
  /-- Sensor Gaussian kernel bandwidths `h_{k,r}`. -/
  bandwidths : Fin R → ℝ

section SensorSuite

variable {E : Type*} {R : ℕ}

/-- Validity predicate for `R`-sensor suite parameters: `θ.weights` is a probability weight
vector and all bandwidths `θ.bandwidths r` are strictly positive. -/
def IsValidSensorParams (θ : SensorSuiteParams E R) : Prop :=
  MeasureTheory.IsWeightVec θ.weights ∧ ∀ r, 0 < θ.bandwidths r

theorem isValidSensorParams_def (θ : SensorSuiteParams E R) :
    IsValidSensorParams θ = (MeasureTheory.IsWeightVec θ.weights ∧ ∀ r, 0 < θ.bandwidths r) :=
  rfl

@[simp, grind =]
theorem isValidSensorParams_iff (θ : SensorSuiteParams E R) :
    IsValidSensorParams θ ↔ MeasureTheory.IsWeightVec θ.weights ∧ ∀ r, 0 < θ.bandwidths r :=
  Iff.rfl

theorem IsValidSensorParams.isWeightVec {θ : SensorSuiteParams E R}
    (hθ : IsValidSensorParams θ) : MeasureTheory.IsWeightVec θ.weights := hθ.1

theorem IsValidSensorParams.bandwidth_pos {θ : SensorSuiteParams E R}
    (hθ : IsValidSensorParams θ) (r : Fin R) : 0 < θ.bandwidths r := hθ.2 r

theorem IsValidSensorParams.nonempty {θ : SensorSuiteParams E R}
    (hθ : IsValidSensorParams θ) : Nonempty (Fin R) := hθ.1.nonempty

/-- Softmax transformation `r ↦ exp (ℓ r) / ∑ r', exp (ℓ r')` mapping unconstrained logits
`ℓ : Fin R → ℝ` onto strictly positive simplex weights. -/
def softmaxWeights (ℓ : Fin R → ℝ) (r : Fin R) : ℝ :=
  Real.exp (ℓ r) / ∑ r', Real.exp (ℓ r')

theorem softmaxWeights_def (ℓ : Fin R → ℝ) :
    softmaxWeights ℓ = fun r ↦ Real.exp (ℓ r) / ∑ r', Real.exp (ℓ r') := rfl

@[simp, grind =]
theorem softmaxWeights_apply (ℓ : Fin R → ℝ) (r : Fin R) :
    softmaxWeights ℓ r = Real.exp (ℓ r) / ∑ r', Real.exp (ℓ r') := rfl

theorem softmaxWeights_pos (ℓ : Fin R → ℝ) (r : Fin R) : 0 < softmaxWeights ℓ r := by
  rw [softmaxWeights_apply]
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun r' _ ↦ Real.exp_pos _) ⟨r, Finset.mem_univ r⟩)

theorem isWeightVec_softmaxWeights (hR : 0 < R) (ℓ : Fin R → ℝ) :
    MeasureTheory.IsWeightVec (softmaxWeights ℓ) := by
  have hsum : 0 < ∑ r' : Fin R, Real.exp (ℓ r') :=
    Finset.sum_pos (fun r' _ ↦ Real.exp_pos _) ⟨⟨0, hR⟩, Finset.mem_univ _⟩
  refine ⟨fun r ↦ (softmaxWeights_pos ℓ r).le, ?_⟩
  simp only [softmaxWeights_apply, ← Finset.sum_div]
  exact div_self hsum.ne'

/-- Exponential transformation `r ↦ exp (η r)` mapping unconstrained log-bandwidths to
strictly positive bandwidths. -/
def expBandwidths (η : Fin R → ℝ) (r : Fin R) : ℝ := Real.exp (η r)

theorem expBandwidths_def (η : Fin R → ℝ) :
    expBandwidths η = fun r ↦ Real.exp (η r) := rfl

@[simp, grind =]
theorem expBandwidths_apply (η : Fin R → ℝ) (r : Fin R) :
    expBandwidths η r = Real.exp (η r) := rfl

theorem expBandwidths_pos (η : Fin R → ℝ) (r : Fin R) : 0 < expBandwidths η r := Real.exp_pos _

/-- Unconstrained parameterization `(s, ℓ, η) ↦ ⟨s, softmaxWeights ℓ, expBandwidths η⟩`. -/
def sensorParamsOfUnconstrained (s : Fin R → E) (ℓ η : Fin R → ℝ) : SensorSuiteParams E R where
  positions := s
  weights := softmaxWeights ℓ
  bandwidths := expBandwidths η

theorem sensorParamsOfUnconstrained_def (s : Fin R → E) (ℓ η : Fin R → ℝ) :
    sensorParamsOfUnconstrained s ℓ η = ⟨s, softmaxWeights ℓ, expBandwidths η⟩ := rfl

@[simp, grind =]
theorem positions_sensorParamsOfUnconstrained (s : Fin R → E) (ℓ η : Fin R → ℝ) :
    (sensorParamsOfUnconstrained s ℓ η).positions = s := rfl

@[simp, grind =]
theorem weights_sensorParamsOfUnconstrained (s : Fin R → E) (ℓ η : Fin R → ℝ) :
    (sensorParamsOfUnconstrained s ℓ η).weights = softmaxWeights ℓ := rfl

@[simp, grind =]
theorem bandwidths_sensorParamsOfUnconstrained (s : Fin R → E) (ℓ η : Fin R → ℝ) :
    (sensorParamsOfUnconstrained s ℓ η).bandwidths = expBandwidths η := rfl

theorem isValidSensorParams_sensorParamsOfUnconstrained (hR : 0 < R) (s : Fin R → E)
    (ℓ η : Fin R → ℝ) : IsValidSensorParams (sensorParamsOfUnconstrained s ℓ η) :=
  ⟨isWeightVec_softmaxWeights hR ℓ, expBandwidths_pos η⟩

/-- Every sensor suite with strictly positive weights summing to `1` and strictly positive
bandwidths is recovered by `sensorParamsOfUnconstrained` via coordinatewise logarithms. -/
theorem sensorParamsOfUnconstrained_log_eq (θ : SensorSuiteParams E R)
    (hw_pos : ∀ r, 0 < θ.weights r) (hw_sum : ∑ r, θ.weights r = 1)
    (hb_pos : ∀ r, 0 < θ.bandwidths r) :
    sensorParamsOfUnconstrained θ.positions (fun r ↦ Real.log (θ.weights r))
      (fun r ↦ Real.log (θ.bandwidths r)) = θ := by
  ext r
  · rfl
  · simp [softmaxWeights_apply, Real.exp_log (hw_pos _), hw_sum]
  · simp [expBandwidths_apply, Real.exp_log (hb_pos _)]

/-- Gaussian kernel mixture likelihood `L(x; θ) = ∑ r, α_r * exp (-‖x - s_r‖ ^ 2 / (2 h_r ^ 2))`. -/
def sensorMixtureLikelihood [Norm E] [Sub E] (θ : SensorSuiteParams E R) (x : E) : ℝ :=
  ∑ r, θ.weights r * Real.exp (-‖x - θ.positions r‖ ^ 2 / (2 * θ.bandwidths r ^ 2))

theorem sensorMixtureLikelihood_def [Norm E] [Sub E] (θ : SensorSuiteParams E R) :
    sensorMixtureLikelihood θ =
      fun x ↦ ∑ r, θ.weights r * Real.exp (-‖x - θ.positions r‖ ^ 2 / (2 * θ.bandwidths r ^ 2)) :=
  rfl

@[simp, grind =]
theorem sensorMixtureLikelihood_apply [Norm E] [Sub E] (θ : SensorSuiteParams E R) (x : E) :
    sensorMixtureLikelihood θ x =
      ∑ r, θ.weights r * Real.exp (-‖x - θ.positions r‖ ^ 2 / (2 * θ.bandwidths r ^ 2)) :=
  rfl

theorem sensorMixtureLikelihood_nonneg [Norm E] [Sub E] {θ : SensorSuiteParams E R}
    (hw : ∀ r, 0 ≤ θ.weights r) (x : E) : 0 ≤ sensorMixtureLikelihood θ x :=
  Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw r) (Real.exp_pos _).le

theorem sensorMixtureLikelihood_pos [Norm E] [Sub E] {θ : SensorSuiteParams E R}
    (hθ : IsValidSensorParams θ) (x : E) : 0 < sensorMixtureLikelihood θ x := by
  obtain ⟨r₀, hr₀⟩ := exists_pos_of_isWeightVec hθ.1
  rw [sensorMixtureLikelihood_apply]
  exact Finset.sum_pos' (fun r _ ↦ mul_nonneg (hθ.1.nonneg r) (Real.exp_pos _).le)
    ⟨r₀, Finset.mem_univ r₀, mul_pos hr₀ (Real.exp_pos _)⟩

theorem continuous_sensorMixtureLikelihood [SeminormedAddCommGroup E]
    (θ : SensorSuiteParams E R) (_h_bw : ∀ r, 0 < θ.bandwidths r) :
    Continuous (sensorMixtureLikelihood θ) := by
  rw [sensorMixtureLikelihood_def]
  refine continuous_finsetSum Finset.univ fun r _ ↦ Continuous.mul continuous_const ?_
  refine Real.continuous_exp.comp (Continuous.div_const ?_ _)
  exact ((continuous_id.sub continuous_const).norm.pow 2).neg

end SensorSuite

/-- Mixture-of-Gaussians parametric likelihood `L(x; θ) = ∑ m, α_m * 𝓝(x; μ_m, cov_m)` on
`EuclideanSpace ℝ (Fin d)`. -/
def mogLikelihood {d M : ℕ} (α : Fin M → ℝ) (μ : Fin M → EuclideanSpace ℝ (Fin d))
    (cov : Fin M → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ m, α m * TauCeti.Probability.multivariateGaussianPDFReal (μ m) (cov m) x

theorem mogLikelihood_def {d M : ℕ} (α : Fin M → ℝ) (μ : Fin M → EuclideanSpace ℝ (Fin d))
    (cov : Fin M → Matrix (Fin d) (Fin d) ℝ) :
    mogLikelihood α μ cov =
      fun x ↦ ∑ m, α m * TauCeti.Probability.multivariateGaussianPDFReal (μ m) (cov m) x :=
  rfl

@[simp, grind =]
theorem mogLikelihood_apply {d M : ℕ} (α : Fin M → ℝ) (μ : Fin M → EuclideanSpace ℝ (Fin d))
    (cov : Fin M → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mogLikelihood α μ cov x =
      ∑ m, α m * TauCeti.Probability.multivariateGaussianPDFReal (μ m) (cov m) x :=
  rfl

theorem mogLikelihood_nonneg {d M : ℕ} {α : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m)
    (μ : Fin M → EuclideanSpace ℝ (Fin d)) (cov : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ mogLikelihood α μ cov x :=
  Finset.sum_nonneg fun m _ ↦
    mul_nonneg (hα m) (TauCeti.Probability.multivariateGaussianPDFReal_nonneg (μ m) (cov m) x)

theorem mogLikelihood_pos {d M : ℕ} {α : Fin M → ℝ} (hα : MeasureTheory.IsWeightVec α)
    (μ : Fin M → EuclideanSpace ℝ (Fin d)) {cov : Fin M → Matrix (Fin d) (Fin d) ℝ}
    (hcov : ∀ m, (cov m).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    0 < mogLikelihood α μ cov x := by
  obtain ⟨m₀, hm₀⟩ := exists_pos_of_isWeightVec hα
  rw [mogLikelihood_apply]
  exact Finset.sum_pos'
    (fun m _ ↦ mul_nonneg (hα.nonneg m)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg (μ m) (cov m) x))
    ⟨m₀, Finset.mem_univ m₀,
      mul_pos hm₀ (TauCeti.Probability.multivariateGaussianPDFReal_pos (hcov m₀).det_pos (μ m₀) x)⟩

theorem continuous_mogLikelihood {d M : ℕ} (α : Fin M → ℝ)
    (μ : Fin M → EuclideanSpace ℝ (Fin d)) (cov : Fin M → Matrix (Fin d) (Fin d) ℝ) :
    Continuous (mogLikelihood α μ cov) := by
  rw [mogLikelihood_def]
  refine continuous_finsetSum Finset.univ fun m _ ↦ Continuous.mul continuous_const ?_
  have hpdf : TauCeti.Probability.multivariateGaussianPDFReal (μ m) (cov m) =
      fun x ↦ (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
        (cov m).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-inner ℝ (x - μ m) ((cov m)⁻¹.toEuclideanLin (x - μ m)) / 2) := by
    ext x; rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  rw [hpdf]
  refine Continuous.mul continuous_const (Real.continuous_exp.comp (Continuous.div_const ?_ 2))
  have hsub : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x - μ m) :=
    continuous_id.sub continuous_const
  exact (hsub.inner ((cov m)⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp hsub)).neg

theorem mogLikelihood_eq_multivariateGaussianMixturePDFReal {d M : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin M)) (μ : Fin M → EuclideanSpace ℝ (Fin d))
    {cov : Fin M → Matrix (Fin d) (Fin d) ℝ} (hcov : ∀ m, 0 < p.weights m → (cov m).PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    mogLikelihood (fun m ↦ (p.weights m : ℝ)) μ cov x =
      TauCeti.Probability.multivariateGaussianMixturePDFReal p μ cov x := by
  rw [mogLikelihood_apply,
    TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef hcov x]

/-- Exponential-family parametric likelihood `L(x; η) = exp ⟪η, φ x⟫`. -/
def expFamilyLikelihood {X : Type*} {d : ℕ} (φ : X → EuclideanSpace ℝ (Fin d))
    (η : EuclideanSpace ℝ (Fin d)) (x : X) : ℝ :=
  Real.exp (inner ℝ η (φ x))

theorem expFamilyLikelihood_def {X : Type*} {d : ℕ} (φ : X → EuclideanSpace ℝ (Fin d))
    (η : EuclideanSpace ℝ (Fin d)) :
    expFamilyLikelihood φ η = fun x ↦ Real.exp (inner ℝ η (φ x)) := rfl

@[simp, grind =]
theorem expFamilyLikelihood_apply {X : Type*} {d : ℕ} (φ : X → EuclideanSpace ℝ (Fin d))
    (η : EuclideanSpace ℝ (Fin d)) (x : X) :
    expFamilyLikelihood φ η x = Real.exp (inner ℝ η (φ x)) := rfl

theorem expFamilyLikelihood_pos {X : Type*} {d : ℕ} (φ : X → EuclideanSpace ℝ (Fin d))
    (η : EuclideanSpace ℝ (Fin d)) (x : X) :
    0 < expFamilyLikelihood φ η x := Real.exp_pos _

/-- The symmetric quadratic exponential-tilt likelihood `x ↦ exp (-lam * ‖x - x_star‖ ^ 2)` is a
`d = 1` special case of `expFamilyLikelihood`. -/
theorem expFamilyLikelihood_sq_norm_eq {E : Type*} [Norm E] [Sub E]
    (x_star : E) (lam : ℝ) (x : E) :
    expFamilyLikelihood (fun z : E ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ‖z - x_star‖ ^ 2))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ -lam)) x =
      Real.exp (-lam * ‖x - x_star‖ ^ 2) := by
  rw [expFamilyLikelihood_apply, PiLp.inner_apply]; simp [mul_comm]

end ParametricLikelihoods

/-! ### 2. Log-domain distillation, scale-invariant fitting, and universal approximation -/

section DistillationAndFitting

variable {N : ℕ}

/-- Normalized particle weights `w_bar i = w i / ∑ ℓ, w ℓ`. -/
def normalizedWeights (w : Fin N → ℝ) (i : Fin N) : ℝ := w i / ∑ ℓ, w ℓ

theorem normalizedWeights_def (w : Fin N → ℝ) :
    normalizedWeights w = fun i ↦ w i / ∑ ℓ, w ℓ := rfl

@[simp, grind =]
theorem normalizedWeights_apply (w : Fin N → ℝ) (i : Fin N) :
    normalizedWeights w i = w i / ∑ ℓ, w ℓ := rfl

theorem normalizedWeights_eq_self {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) :
    normalizedWeights w = w := by
  ext i; simp [normalizedWeights_apply, hw.sum_eq_one]

theorem isWeightVec_normalizedWeights {w : Fin N → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ ℓ, w ℓ) :
    MeasureTheory.IsWeightVec (normalizedWeights w) := by
  refine ⟨fun i ↦ div_nonneg (hw_nonneg i) hw_pos.le, ?_⟩
  simp only [normalizedWeights_apply, ← Finset.sum_div]
  exact div_self hw_pos.ne'

theorem normalizedWeights_pos {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (i : Fin N) :
    0 < normalizedWeights w i := by
  rw [normalizedWeights_apply]
  exact div_pos (hw i) (Finset.sum_pos (fun ℓ _ ↦ hw ℓ) ⟨i, Finset.mem_univ i⟩)

/-- Raw log-domain weighted least-squares distillation objective. -/
def rawDistillationLoss (w_bar L_star L_param : Fin N → ℝ) : ℝ :=
  ∑ i, w_bar i * (Real.log (L_star i) - Real.log (L_param i)) ^ 2

theorem rawDistillationLoss_def (w_bar L_star L_param : Fin N → ℝ) :
    rawDistillationLoss w_bar L_star L_param =
      ∑ i, w_bar i * (Real.log (L_star i) - Real.log (L_param i)) ^ 2 := rfl

theorem rawDistillationLoss_nonneg {w_bar : Fin N → ℝ} (hw : ∀ i, 0 ≤ w_bar i)
    (L_star L_param : Fin N → ℝ) : 0 ≤ rawDistillationLoss w_bar L_star L_param :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Log-domain residual `r_i = log (L_star i) - log (L_param i)`. -/
def logResidual (L_star L_param : Fin N → ℝ) (i : Fin N) : ℝ :=
  Real.log (L_star i) - Real.log (L_param i)

theorem logResidual_def (L_star L_param : Fin N → ℝ) :
    logResidual L_star L_param = fun i ↦ Real.log (L_star i) - Real.log (L_param i) := rfl

@[simp, grind =]
theorem logResidual_apply (L_star L_param : Fin N → ℝ) (i : Fin N) :
    logResidual L_star L_param i = Real.log (L_star i) - Real.log (L_param i) := rfl

/-- Weighted mean log-domain residual `c_bar = ∑ i, w_bar i * r_i`. -/
def weightedMeanResidual (w_bar L_star L_param : Fin N → ℝ) : ℝ :=
  ∑ i, w_bar i * logResidual L_star L_param i

theorem weightedMeanResidual_def (w_bar L_star L_param : Fin N → ℝ) :
    weightedMeanResidual w_bar L_star L_param =
      ∑ i, w_bar i * logResidual L_star L_param i := rfl

/-- Scale-invariant log-domain fitting loss `∑ i, w_bar i * (r_i - c_bar) ^ 2`. -/
def scaleInvariantFittingLoss (w_bar L_star L_param : Fin N → ℝ) : ℝ :=
  ∑ i, w_bar i * (logResidual L_star L_param i - weightedMeanResidual w_bar L_star L_param) ^ 2

theorem scaleInvariantFittingLoss_def (w_bar L_star L_param : Fin N → ℝ) :
    scaleInvariantFittingLoss w_bar L_star L_param =
      ∑ i, w_bar i *
        (logResidual L_star L_param i - weightedMeanResidual w_bar L_star L_param) ^ 2 := rfl

theorem scaleInvariantFittingLoss_nonneg {w_bar : Fin N → ℝ} (hw : ∀ i, 0 ≤ w_bar i)
    (L_star L_param : Fin N → ℝ) : 0 ≤ scaleInvariantFittingLoss w_bar L_star L_param :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Full sensor design objective combining `scaleInvariantFittingLoss` with an operational
regularization cost `reg θ`. -/
def sensorDesignObjective {E : Type*} [Norm E] [Sub E] {R : ℕ}
    (x : Fin N → E) (w_bar L_star : Fin N → ℝ) (reg : SensorSuiteParams E R → ℝ)
    (θ : SensorSuiteParams E R) : ℝ :=
  scaleInvariantFittingLoss w_bar L_star (fun i ↦ sensorMixtureLikelihood θ (x i)) + reg θ

theorem sensorDesignObjective_def {E : Type*} [Norm E] [Sub E] {R : ℕ}
    (x : Fin N → E) (w_bar L_star : Fin N → ℝ) (reg : SensorSuiteParams E R → ℝ) :
    sensorDesignObjective x w_bar L_star reg =
      fun θ ↦ scaleInvariantFittingLoss w_bar L_star (fun i ↦ sensorMixtureLikelihood θ (x i)) +
        reg θ := rfl

@[simp, grind =]
theorem sensorDesignObjective_apply {E : Type*} [Norm E] [Sub E] {R : ℕ}
    (x : Fin N → E) (w_bar L_star : Fin N → ℝ) (reg : SensorSuiteParams E R → ℝ)
    (θ : SensorSuiteParams E R) :
    sensorDesignObjective x w_bar L_star reg θ =
      scaleInvariantFittingLoss w_bar L_star (fun i ↦ sensorMixtureLikelihood θ (x i)) +
        reg θ := rfl

theorem scaleInvariantFittingLoss_const_mul_right (w_bar L_star L_param : Fin N → ℝ)
    {c : ℝ} (hc : 0 < c) (hw : ∑ i, w_bar i = 1)
    (_hL_star : ∀ i, 0 < L_star i) (hL_param : ∀ i, 0 < L_param i) :
    scaleInvariantFittingLoss w_bar L_star (fun i ↦ c * L_param i) =
      scaleInvariantFittingLoss w_bar L_star L_param := by
  have hres : ∀ i : Fin N,
      logResidual L_star (fun j ↦ c * L_param j) i = logResidual L_star L_param i - Real.log c := by
    intro i; simp only [logResidual_apply, Real.log_mul hc.ne' (hL_param i).ne']; ring
  have hmean :
      weightedMeanResidual w_bar L_star (fun j ↦ c * L_param j) =
        weightedMeanResidual w_bar L_star L_param - Real.log c := by
    simp only [weightedMeanResidual_def, hres, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hw, one_mul]
  rw [scaleInvariantFittingLoss_def, scaleInvariantFittingLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hres i, hmean]; ring_nf

theorem scaleInvariantFittingLoss_const_mul_left (w_bar L_star L_param : Fin N → ℝ)
    {c : ℝ} (hc : 0 < c) (hw : ∑ i, w_bar i = 1)
    (hL_star : ∀ i, 0 < L_star i) (hL_param : ∀ i, 0 < L_param i) :
    scaleInvariantFittingLoss w_bar (fun i ↦ c * L_star i) L_param =
      scaleInvariantFittingLoss w_bar L_star L_param := by
  have hswap :
      scaleInvariantFittingLoss w_bar (fun i ↦ c * L_star i) L_param =
        scaleInvariantFittingLoss w_bar L_star (fun i ↦ c⁻¹ * L_param i) := by
    have hlog : ∀ i : Fin N,
        logResidual (fun j ↦ c * L_star j) L_param i =
          logResidual L_star (fun j ↦ c⁻¹ * L_param j) i := fun i ↦ by
      simp only [logResidual_apply, Real.log_mul hc.ne' (hL_star i).ne',
        Real.log_mul (inv_pos.mpr hc).ne' (hL_param i).ne', Real.log_inv]
      ring
    simp only [scaleInvariantFittingLoss_def, weightedMeanResidual_def, hlog]
  rw [hswap]
  exact scaleInvariantFittingLoss_const_mul_right w_bar L_star L_param (inv_pos.mpr hc) hw
    hL_star hL_param

/-- **Exact variance decomposition of log-shift distillation:** `rawDistillationLoss` at
`i ↦ exp c * L_param i` splits into `scaleInvariantFittingLoss` plus
`(weightedMeanResidual w_bar L_star L_param - c) ^ 2`. -/
theorem rawDistillationLoss_scale_eq (w_bar L_star L_param : Fin N → ℝ) (c : ℝ)
    (hw : ∑ i, w_bar i = 1) (_hL_star : ∀ i, 0 < L_star i) (hL_param : ∀ i, 0 < L_param i) :
    rawDistillationLoss w_bar L_star (fun i ↦ Real.exp c * L_param i) =
      scaleInvariantFittingLoss w_bar L_star L_param +
        (weightedMeanResidual w_bar L_star L_param - c) ^ 2 := by
  set c_bar := weightedMeanResidual w_bar L_star L_param
  have h_center : ∑ i, w_bar i * (logResidual L_star L_param i - c_bar) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    rw [← weightedMeanResidual_def]; ring
  have hterm : ∀ i : Fin N,
      w_bar i * (Real.log (L_star i) - Real.log (Real.exp c * L_param i)) ^ 2 =
        w_bar i * (logResidual L_star L_param i - c_bar) ^ 2 +
          2 * (c_bar - c) * (w_bar i * (logResidual L_star L_param i - c_bar)) +
          w_bar i * (c_bar - c) ^ 2 := by
    intro i
    rw [Real.log_mul (Real.exp_pos c).ne' (hL_param i).ne', Real.log_exp, logResidual_apply]
    ring
  rw [rawDistillationLoss_def, scaleInvariantFittingLoss_def]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    h_center, hw, mul_zero, add_zero, one_mul]
  rfl

theorem rawDistillationLoss_neg_scale_eq (w_bar L_star L_param : Fin N → ℝ) (c : ℝ)
    (hw : ∑ i, w_bar i = 1) (hL_star : ∀ i, 0 < L_star i) (hL_param : ∀ i, 0 < L_param i) :
    rawDistillationLoss w_bar L_star (fun i ↦ Real.exp (-c) * L_param i) =
      scaleInvariantFittingLoss w_bar L_star L_param +
        (weightedMeanResidual w_bar L_star L_param + c) ^ 2 := by
  simpa using rawDistillationLoss_scale_eq w_bar L_star L_param (-c) hw hL_star hL_param

theorem scaleInvariantFittingLoss_le_rawDistillationLoss
    (w_bar L_star L_param : Fin N → ℝ) (hw : ∑ i, w_bar i = 1)
    (hL_star : ∀ i, 0 < L_star i) (hL_param : ∀ i, 0 < L_param i) :
    scaleInvariantFittingLoss w_bar L_star L_param ≤
      rawDistillationLoss w_bar L_star L_param := by
  have h := rawDistillationLoss_scale_eq w_bar L_star L_param 0 hw hL_star hL_param
  simp only [Real.exp_zero, one_mul, sub_zero] at h
  linarith [sq_nonneg (weightedMeanResidual w_bar L_star L_param)]

/-- Under strictly positive normalized weights and positive likelihoods,
`scaleInvariantFittingLoss` vanishes iff `L_param` is a positive scalar multiple of `L_star`. -/
theorem scaleInvariantFittingLoss_eq_zero_iff {w_bar L_star L_param : Fin N → ℝ}
    (hw_pos : ∀ i, 0 < w_bar i) (hw_sum : ∑ i, w_bar i = 1)
    (hL_star : ∀ i, 0 < L_star i) (hL_param : ∀ i, 0 < L_param i) :
    scaleInvariantFittingLoss w_bar L_star L_param = 0 ↔
      ∃ c > 0, L_param = fun i ↦ c * L_star i := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rw [scaleInvariantFittingLoss_def,
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hw_pos i).le (sq_nonneg _))] at h0
    set c_bar := weightedMeanResidual w_bar L_star L_param
    refine ⟨Real.exp (-c_bar), Real.exp_pos _, funext fun i ↦ ?_⟩
    have hi := h0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hwi | hsq
    · exact absurd hwi (hw_pos i).ne'
    · have hdiff : logResidual L_star L_param i - c_bar = 0 := sq_eq_zero_iff.mp hsq
      rw [logResidual_apply] at hdiff
      have hlog : Real.log (L_param i) = -c_bar + Real.log (L_star i) := by linarith
      calc
        L_param i = Real.exp (Real.log (L_param i)) := (Real.exp_log (hL_param i)).symm
        _ = Real.exp (-c_bar + Real.log (L_star i)) := by rw [hlog]
        _ = Real.exp (-c_bar) * Real.exp (Real.log (L_star i)) := Real.exp_add _ _
        _ = Real.exp (-c_bar) * L_star i := by rw [Real.exp_log (hL_star i)]
  · rintro ⟨c, hc, rfl⟩
    rw [scaleInvariantFittingLoss_const_mul_right w_bar L_star L_star hc hw_sum hL_star hL_star,
      scaleInvariantFittingLoss_def]
    have hres : ∀ i : Fin N, logResidual L_star L_star i = 0 := fun i ↦ by
      simp [logResidual_apply]
    have hmean : weightedMeanResidual w_bar L_star L_star = 0 := by
      simp_rw [weightedMeanResidual_def, hres]; simp
    simp_rw [hres, hmean]; simp

theorem particleBayesUpdate_congr_of_scaleInvariantFittingLoss_eq_zero
    {w_prior w_bar L_star L_param : Fin N → ℝ}
    (hw_bar_pos : ∀ i, 0 < w_bar i) (hw_bar_sum : ∑ i, w_bar i = 1)
    (hL_star : ∀ i, 0 < L_star i) (hL_param : ∀ i, 0 < L_param i)
    (h_loss : scaleInvariantFittingLoss w_bar L_star L_param = 0) :
    particleBayesUpdate w_prior L_param = particleBayesUpdate w_prior L_star := by
  obtain ⟨c, hc, rfl⟩ :=
    (scaleInvariantFittingLoss_eq_zero_iff hw_bar_pos hw_bar_sum hL_star hL_param).mp h_loss
  exact particleBayesUpdate_const_mul w_prior L_star hc

/-- **Exact optimal weight recovery at zero fitting loss:** vanishing scale-invariant fitting
error against `particleLikelihood w_prior w_opt` recovers `w_opt` under `particleBayesUpdate`. -/
theorem particleBayesUpdate_eq_of_scaleInvariantFittingLoss_eq_zero
    {w_prior w_opt w_bar L_param : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (hw_opt : MeasureTheory.IsWeightVec w_opt)
    (hw_prior_pos : ∀ i, 0 < w_prior i) (hw_opt_pos : ∀ i, 0 < w_opt i)
    (hw_bar_pos : ∀ i, 0 < w_bar i) (hw_bar_sum : ∑ i, w_bar i = 1)
    (hL_param : ∀ i, 0 < L_param i)
    (h_loss : scaleInvariantFittingLoss w_bar (particleLikelihood w_prior w_opt) L_param = 0) :
    particleBayesUpdate w_prior L_param = w_opt := by
  have hL_star : ∀ i, 0 < particleLikelihood w_prior w_opt i := fun i ↦ by
    rw [particleLikelihood_apply]
    exact div_pos (hw_opt_pos i) (hw_prior_pos i)
  have hac : ∀ i, w_prior i = 0 → w_opt i = 0 := fun i hi ↦ absurd hi (hw_prior_pos i).ne'
  rw [particleBayesUpdate_congr_of_scaleInvariantFittingLoss_eq_zero
      hw_bar_pos hw_bar_sum hL_star hL_param h_loss,
    particleBayesUpdate_particleLikelihood hw_prior hw_opt hac]

/-- Canonical `N`-sensor Gaussian mixture suite placed at particle locations `x : Fin N → E`
with normalized weights `normalizedWeights L_star` and uniform bandwidth `h`. -/
def particleSupportSensorSuite {E : Type*} (x : Fin N → E) (L_star : Fin N → ℝ)
    (h : ℝ) : SensorSuiteParams E N where
  positions := x
  weights := normalizedWeights L_star
  bandwidths := fun _ ↦ h

theorem particleSupportSensorSuite_def {E : Type*} (x : Fin N → E) (L_star : Fin N → ℝ)
    (h : ℝ) :
    particleSupportSensorSuite x L_star h = ⟨x, normalizedWeights L_star, fun _ ↦ h⟩ := rfl

@[simp, grind =]
theorem positions_particleSupportSensorSuite {E : Type*} (x : Fin N → E)
    (L_star : Fin N → ℝ) (h : ℝ) : (particleSupportSensorSuite x L_star h).positions = x := rfl

@[simp, grind =]
theorem weights_particleSupportSensorSuite {E : Type*} (x : Fin N → E)
    (L_star : Fin N → ℝ) (h : ℝ) :
    (particleSupportSensorSuite x L_star h).weights = normalizedWeights L_star := rfl

@[simp, grind =]
theorem bandwidths_particleSupportSensorSuite {E : Type*} (x : Fin N → E)
    (L_star : Fin N → ℝ) (h : ℝ) :
    (particleSupportSensorSuite x L_star h).bandwidths = fun _ ↦ h := rfl

theorem isValidSensorParams_particleSupportSensorSuite {E : Type*} (hN : 0 < N)
    (x : Fin N → E) {L_star : Fin N → ℝ} (hL_star : ∀ i, 0 < L_star i)
    {h : ℝ} (hh : 0 < h) :
    IsValidSensorParams (particleSupportSensorSuite x L_star h) := by
  have hsum : 0 < ∑ ℓ : Fin N, L_star ℓ :=
    Finset.sum_pos (fun ℓ _ ↦ hL_star ℓ) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  exact ⟨isWeightVec_normalizedWeights (fun i ↦ (hL_star i).le) hsum, fun _ ↦ hh⟩

private lemma tendsto_exp_neg_const_div_two_mul_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun h : ℝ ↦ Real.exp (-c / (2 * h ^ 2))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h_sq :
      Tendsto (fun h : ℝ ↦ h ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun h : ℝ ↦ h ^ 2) := continuous_pow 2
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact sq_pos_of_pos hh
  have h_inv : Tendsto (fun h : ℝ ↦ (h ^ 2)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    h_sq.inv_tendsto_nhdsGT_zero
  have h_arg : Tendsto (fun h : ℝ ↦ -(c / 2) * (h ^ 2)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith) h_inv
  have h_eq : (fun h : ℝ ↦ Real.exp (-c / (2 * h ^ 2))) =
      fun h : ℝ ↦ Real.exp (-(c / 2) * (h ^ 2)⁻¹) := by ext h; congr 1; ring
  rw [h_eq]
  exact Real.tendsto_exp_atBot.comp h_arg

theorem tendsto_sensorMixtureLikelihood_particleSupportSensorSuite {E : Type*}
    [NormedAddCommGroup E] {x : Fin N → E} (hinj : Function.Injective x)
    (L_star : Fin N → ℝ) (i : Fin N) :
    Tendsto (fun h : ℝ ↦ sensorMixtureLikelihood (particleSupportSensorSuite x L_star h) (x i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (normalizedWeights L_star i)) := by
  have hsplit : ∀ h : ℝ,
      sensorMixtureLikelihood (particleSupportSensorSuite x L_star h) (x i) =
        normalizedWeights L_star i +
          ∑ r ∈ Finset.univ.erase i,
            normalizedWeights L_star r * Real.exp (-‖x i - x r‖ ^ 2 / (2 * h ^ 2)) := by
    intro h
    rw [sensorMixtureLikelihood_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp [particleSupportSensorSuite]
  simp_rw [hsplit]
  have hoff : Tendsto (fun h : ℝ ↦
      ∑ r ∈ Finset.univ.erase i,
        normalizedWeights L_star r * Real.exp (-‖x i - x r‖ ^ 2 / (2 * h ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hzero : (0 : ℝ) = ∑ _r ∈ Finset.univ.erase i, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum (Finset.univ.erase i) fun r hr ↦ ?_
    have hne : r ≠ i := (Finset.mem_erase.mp hr).1
    have hdist_pos : 0 < ‖x i - x r‖ ^ 2 :=
      sq_pos_of_pos (norm_sub_pos_iff.mpr (hinj.ne hne.symm))
    simpa using (tendsto_exp_neg_const_div_two_mul_sq hdist_pos).const_mul
      (normalizedWeights L_star r)
  simpa using (tendsto_const_nhds (x := normalizedWeights L_star i)).add hoff

/-- **Universal particle-support approximation (fitting loss):** for injective `x : Fin N → E`
and `L_star > 0`, `scaleInvariantFittingLoss` for `particleSupportSensorSuite x L_star h`
converges to `0` as `h → 0⁺`. -/
theorem tendsto_scaleInvariantFittingLoss_particleSupportSensorSuite {E : Type*}
    [NormedAddCommGroup E] {x : Fin N → E} (hinj : Function.Injective x)
    (w_bar : Fin N → ℝ) (hw_bar : ∑ i, w_bar i = 1)
    {L_star : Fin N → ℝ} (hL_star : ∀ i, 0 < L_star i) :
    Tendsto (fun h : ℝ ↦
      scaleInvariantFittingLoss w_bar L_star
        (fun i ↦ sensorMixtureLikelihood (particleSupportSensorSuite x L_star h) (x i)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨i₀, -⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw_bar]; exact one_ne_zero)
  set S := ∑ ℓ : Fin N, L_star ℓ
  have hS_pos : 0 < S := Finset.sum_pos (fun ℓ _ ↦ hL_star ℓ) ⟨i₀, Finset.mem_univ i₀⟩
  let L_h : ℝ → Fin N → ℝ :=
    fun h i ↦ sensorMixtureLikelihood (particleSupportSensorSuite x L_star h) (x i)
  have hlog : ∀ i : Fin N,
      Tendsto (fun h : ℝ ↦ Real.log (L_h h i))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (normalizedWeights L_star i))) := fun i ↦
    (Real.continuousAt_log (normalizedWeights_pos hL_star i).ne').tendsto.comp
      (tendsto_sensorMixtureLikelihood_particleSupportSensorSuite hinj L_star i)
  have hres_lim : ∀ i : Fin N,
      Tendsto (fun h : ℝ ↦ logResidual L_star (L_h h) i)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log S)) := fun i ↦ by
    have hval : Real.log (L_star i) - Real.log (normalizedWeights L_star i) = Real.log S := by
      rw [normalizedWeights_apply, Real.log_div (hL_star i).ne' hS_pos.ne']
      ring
    rw [← hval]
    exact tendsto_const_nhds.sub (hlog i)
  have hmean_lim :
      Tendsto (fun h : ℝ ↦ weightedMeanResidual w_bar L_star (L_h h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log S)) := by
    have hval : ∑ i : Fin N, w_bar i * Real.log S = Real.log S := by
      rw [← Finset.sum_mul, hw_bar, one_mul]
    rw [← hval]
    exact tendsto_finsetSum Finset.univ fun i _ ↦ (hres_lim i).const_mul (w_bar i)
  have hlim :
      Tendsto (fun h : ℝ ↦ scaleInvariantFittingLoss w_bar L_star (L_h h))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ i : Fin N, w_bar i * (Real.log S - Real.log S) ^ 2)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ (((hres_lim i).sub hmean_lim).pow 2).const_mul (w_bar i)
  convert hlim using 2
  simp

/-- **Universal particle-support approximation (realized weights):** the realized Bayesian
update weights of `particleSupportSensorSuite` converge to `particleBayesUpdate w_prior L_star`
as `h → 0⁺`. -/
theorem tendsto_particleBayesUpdate_particleSupportSensorSuite {E : Type*}
    [NormedAddCommGroup E] {x : Fin N → E} (hinj : Function.Injective x)
    {w_prior L_star : Fin N → ℝ} (hw_prior : MeasureTheory.IsWeightVec w_prior)
    (hL_star : ∀ i, 0 < L_star i) :
    Tendsto (fun h : ℝ ↦
      particleBayesUpdate w_prior
        (fun i ↦ sensorMixtureLikelihood (particleSupportSensorSuite x L_star h) (x i)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (particleBayesUpdate w_prior L_star)) := by
  obtain ⟨i₀⟩ := hw_prior.nonempty
  set S := ∑ ℓ : Fin N, L_star ℓ
  have hS_pos : 0 < S := Finset.sum_pos (fun ℓ _ ↦ hL_star ℓ) ⟨i₀, Finset.mem_univ i₀⟩
  have h_eq :
      particleBayesUpdate w_prior L_star =
        particleBayesUpdate w_prior (normalizedWeights L_star) := by
    have h_mul : normalizedWeights L_star = fun i ↦ S⁻¹ * L_star i := by
      ext i; rw [normalizedWeights_apply, div_eq_inv_mul]
    rw [h_mul, particleBayesUpdate_const_mul w_prior L_star (inv_pos.mpr hS_pos)]
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_isWeightVec hw_prior
  have hdenom_pos : 0 < ∑ j : Fin N, w_prior j * normalizedWeights L_star j :=
    Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (hw_prior.nonneg j) (normalizedWeights_pos hL_star j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (normalizedWeights_pos hL_star j₀)⟩
  rw [h_eq, tendsto_pi_nhds]
  intro i
  simp only [particleBayesUpdate_apply]
  refine Tendsto.div
    ((tendsto_sensorMixtureLikelihood_particleSupportSensorSuite hinj L_star i).const_mul
      (w_prior i))
    (tendsto_finsetSum Finset.univ fun j _ ↦
      (tendsto_sensorMixtureLikelihood_particleSupportSensorSuite hinj L_star j).const_mul
        (w_prior j))
    hdenom_pos.ne'

theorem tendsto_particleBayesUpdate_particleSupportSensorSuite_opt {E : Type*}
    [NormedAddCommGroup E] {x : Fin N → E} (hinj : Function.Injective x)
    {w_prior w_opt : Fin N → ℝ} (hw_prior : MeasureTheory.IsWeightVec w_prior)
    (hw_opt : MeasureTheory.IsWeightVec w_opt)
    (hw_prior_pos : ∀ i, 0 < w_prior i) (hw_opt_pos : ∀ i, 0 < w_opt i) :
    Tendsto (fun h : ℝ ↦
      particleBayesUpdate w_prior
        (fun i ↦ sensorMixtureLikelihood
          (particleSupportSensorSuite x (particleLikelihood w_prior w_opt) h) (x i)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds w_opt) := by
  have hL_star : ∀ i, 0 < particleLikelihood w_prior w_opt i := fun i ↦ by
    rw [particleLikelihood_apply]
    exact div_pos (hw_opt_pos i) (hw_prior_pos i)
  have hac : ∀ i, w_prior i = 0 → w_opt i = 0 := fun i hi ↦ absurd hi (hw_prior_pos i).ne'
  simpa only [particleBayesUpdate_particleLikelihood hw_prior hw_opt hac] using
    tendsto_particleBayesUpdate_particleSupportSensorSuite hinj hw_prior hL_star

end DistillationAndFitting

/-! ### 3. Desired posterior performance specification -/

section DesiredPosteriorSpec

section PseudoMetric

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] {N : ℕ}

/-- Unique-coupling identity for a finite probability measure against a Dirac target on any
pseudometric Borel space. -/
theorem wassersteinEDist_finiteProbMeasure_dirac_right (x : Fin N → E) {w : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (p : ℝ≥0∞) (x_hat : E) :
    TauCeti.wassersteinEDist p (MeasureTheory.finiteProbMeasure x w) (Measure.dirac x_hat) =
      MeasureTheory.eLpNorm (fun z : E ↦ edist z x_hat) p
        (MeasureTheory.finiteProbMeasure x w) := by
  let μ := MeasureTheory.finiteProbMeasure x w
  have := MeasureTheory.isProbabilityMeasure_finiteProbMeasure x hw
  let g : E → E × E := fun z ↦ (z, x_hat)
  have hg : Measurable g := measurable_id.prodMk measurable_const
  have hsec : Measurable (fun z : E ↦ edist z x_hat) := measurable_edist_left
  have hf₂_meas : Measurable (fun z : E × E ↦ edist z.1 x_hat) := hsec.comp measurable_fst
  have hmap_norm :
      MeasureTheory.eLpNorm (fun z : E × E ↦ edist z.1 z.2) p (μ.map g) =
        MeasureTheory.eLpNorm (fun z : E ↦ edist z x_hat) p μ := by
    let S : Set (E × E) := (fun z : E × E ↦ edist z.2 x_hat) ⁻¹' {0}ᶜ
    have hS_meas : MeasurableSet S :=
      (measurable_edist_left.comp measurable_snd) (measurableSet_singleton 0).compl
    have hS_null : (μ.map g) S = 0 := by
      rw [Measure.map_apply hg hS_meas]
      have hpre : g ⁻¹' S = ∅ := by ext y; simp [S, g]
      rw [hpre, measure_empty]
    have hae : (fun z : E × E ↦ edist z.1 z.2) =ᵐ[μ.map g] (fun z : E × E ↦ edist z.1 x_hat) := by
      refine ae_iff.2 (measure_mono_null (fun z hz ↦ ?_) hS_null)
      simp only [Set.mem_ofPred_eq, S, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff] at hz ⊢
      exact fun h0 ↦ hz (le_antisymm
        ((edist_triangle _ x_hat _).trans_eq (by rw [edist_comm x_hat z.2, h0, add_zero]))
        ((edist_triangle _ z.2 _).trans_eq (by rw [h0, add_zero])))
    rw [eLpNorm_congr_ae hae, eLpNorm_map_measure hf₂_meas.aestronglyMeasurable hg.aemeasurable]
    rfl
  have hmap_swap : (μ.map (Prod.mk x_hat)).map Prod.swap = μ.map g := by
    rw [Measure.map_map measurable_swap measurable_prodMk_left]; rfl
  have hcoup_g : TauCeti.IsCoupling (μ.map g) μ (Measure.dirac x_hat) := by
    have hsw := (TauCeti.isCoupling_map_prodMk x_hat μ).swap
    rwa [hmap_swap] at hsw
  refine le_antisymm ?_ (TauCeti.le_wassersteinEDist fun π hπ ↦ ?_)
  · exact hmap_norm ▸ TauCeti.wassersteinEDist_le hcoup_g p
  · have hπ_eq : π = μ.map g := by
      have hswap := congr_arg (Measure.map Prod.swap) hπ.swap.eq_map_prodMk
      rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq,
        Measure.map_id] at hswap
      exact hswap.trans hmap_swap
    rw [hπ_eq, hmap_norm]

/-- **Dirac target RMS Wasserstein identity:** for `IsWeightVec w`,
`(TauCeti.wassersteinEDist 2 (MeasureTheory.finiteProbMeasure x w) (Measure.dirac x_hat)).toReal`
equals `Real.sqrt (∑ i, w i * dist (x i) x_hat ^ 2)`. -/
theorem wassersteinEDist_two_finiteProbMeasure_dirac (x : Fin N → E) {w : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (x_hat : E) :
    (TauCeti.wassersteinEDist 2 (MeasureTheory.finiteProbMeasure x w)
      (Measure.dirac x_hat)).toReal =
      Real.sqrt (∑ i, w i * dist (x i) x_hat ^ 2) := by
  have hsec : Measurable (fun z : E ↦ edist z x_hat) := measurable_edist_left
  rw [wassersteinEDist_finiteProbMeasure_dirac_right x hw 2 x_hat,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hsec.aestronglyMeasurable]
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat]
  rw [MeasureTheory.lintegral_finiteProbMeasure_of_measurable x w (hsec.pow_const 2)]
  have hsum :
      (∑ i : Fin N, ENNReal.ofReal (w i) * edist (x i) x_hat ^ (2 : ℝ)) =
        ENNReal.ofReal (∑ i : Fin N, w i * dist (x i) x_hat ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hw.nonneg i) (sq_nonneg _))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [edist_dist, ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg 2,
      ← ENNReal.ofReal_mul (hw.nonneg i)]
  have hS_nonneg : 0 ≤ ∑ i : Fin N, w i * dist (x i) x_hat ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.nonneg i) (sq_nonneg _)
  rw [hsum, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hS_nonneg, Real.sqrt_eq_rpow]

theorem wassersteinEDist_two_finiteProbMeasure_dirac_le_iff (x : Fin N → E) {w : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (x_hat : E) (ε : ℝ) :
    (TauCeti.wassersteinEDist 2 (MeasureTheory.finiteProbMeasure x w)
      (Measure.dirac x_hat)).toReal ≤ ε ↔
      Real.sqrt (∑ i, w i * dist (x i) x_hat ^ 2) ≤ ε := by
  rw [wassersteinEDist_two_finiteProbMeasure_dirac x hw x_hat]

end PseudoMetric

theorem wassersteinEDist_two_finiteProbMeasure_dirac_norm {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {N : ℕ} (x : Fin N → E) {w : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (x_hat : E) :
    (TauCeti.wassersteinEDist 2 (MeasureTheory.finiteProbMeasure x w)
      (Measure.dirac x_hat)).toReal =
      Real.sqrt (∑ i, w i * ‖x i - x_hat‖ ^ 2) := by
  rw [wassersteinEDist_two_finiteProbMeasure_dirac x hw x_hat]
  simp only [dist_eq_norm]

end DesiredPosteriorSpec

/-! ### 4. Two-layer architecture, ESS bounds, Algorithms 1 & 2, and diagnostics -/

section TwoLayerArchitecture

section GapAndESS

variable {X : Type*} [MeasurableSpace X] {N : ℕ}

/-- Realizability gap `Δ_k = D(π_real, π_star) - ε` measuring excess discrepancy over `ε`. -/
def realizabilityGap (D : Measure X → Measure X → ℝ) (π_real π_star : Measure X) (ε : ℝ) : ℝ :=
  D π_real π_star - ε

theorem realizabilityGap_def (D : Measure X → Measure X → ℝ)
    (π_real π_star : Measure X) (ε : ℝ) :
    realizabilityGap D π_real π_star ε = D π_real π_star - ε := rfl

@[simp, grind =]
theorem realizabilityGap_apply (D : Measure X → Measure X → ℝ)
    (π_real π_star : Measure X) (ε : ℝ) :
    realizabilityGap D π_real π_star ε = D π_real π_star - ε := rfl

theorem realizabilityGap_nonpos_iff (D : Measure X → Measure X → ℝ)
    (π_real π_star : Measure X) (ε : ℝ) :
    realizabilityGap D π_real π_star ε ≤ 0 ↔ D π_real π_star ≤ ε := sub_nonpos

theorem realizabilityGap_pos_iff (D : Measure X → Measure X → ℝ)
    (π_real π_star : Measure X) (ε : ℝ) :
    0 < realizabilityGap D π_real π_star ε ↔ ε < D π_real π_star := sub_pos

theorem realizabilityGap_le_of_triangle {D : Measure X → Measure X → ℝ}
    {π_real π_opt π_star : Measure X} {ε : ℝ}
    (htri : ∀ μ ν ρ, D μ ρ ≤ D μ ν + D ν ρ) (hopt : D π_opt π_star ≤ ε) :
    realizabilityGap D π_real π_star ε ≤ D π_real π_opt := by
  rw [realizabilityGap_apply]
  linarith [htri π_real π_opt π_star]

theorem realizability_discrepancy_le_of_triangle {D : Measure X → Measure X → ℝ}
    {π_real π_opt π_star : Measure X} {ε : ℝ}
    (htri : ∀ μ ν ρ, D μ ρ ≤ D μ ν + D ν ρ) (hopt : D π_opt π_star ≤ ε) :
    D π_real π_star ≤ ε + D π_real π_opt := by
  rw [add_comm, ← sub_le_iff_le_add, ← realizabilityGap_apply]
  exact realizabilityGap_le_of_triangle (π_real := π_real) htri hopt

/-- Effective sample size `ESS(w) = (∑ i, w i ^ 2)⁻¹` of a particle weight vector. -/
def effectiveSampleSize (w : Fin N → ℝ) : ℝ := (∑ i, w i ^ 2)⁻¹

theorem effectiveSampleSize_def (w : Fin N → ℝ) :
    effectiveSampleSize w = (∑ i, w i ^ 2)⁻¹ := rfl

@[simp, grind =]
theorem effectiveSampleSize_apply (w : Fin N → ℝ) :
    effectiveSampleSize w = (∑ i, w i ^ 2)⁻¹ := rfl

theorem effectiveSampleSize_nonneg (w : Fin N → ℝ) : 0 ≤ effectiveSampleSize w := by
  rw [effectiveSampleSize_apply]
  exact inv_nonneg.2 (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i))

private lemma sum_sq_sub_inv_card_eq (hN : 0 < N) {w : Fin N → ℝ} (hsum : ∑ i, w i = 1) :
    ∑ i : Fin N, (w i - (N : ℝ)⁻¹) ^ 2 = (∑ i : Fin N, w i ^ 2) - (N : ℝ)⁻¹ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hexpand : ∀ i : Fin N,
      (w i - (N : ℝ)⁻¹) ^ 2 = w i ^ 2 - 2 * (N : ℝ)⁻¹ * w i + ((N : ℝ)⁻¹) ^ 2 := fun i ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]; ring

private lemma sum_sq_pos_of_isWeightVec {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) :
    0 < ∑ i : Fin N, w i ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_isWeightVec hw
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (w i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos hi₀⟩

theorem effectiveSampleSize_pos {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) :
    0 < effectiveSampleSize w := by
  rw [effectiveSampleSize_apply]
  exact inv_pos.mpr (sum_sq_pos_of_isWeightVec hw)

/-- **Lower bound on effective sample size:** `1 ≤ effectiveSampleSize w` for any weight vector. -/
theorem one_le_effectiveSampleSize {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) :
    1 ≤ effectiveSampleSize w := by
  have hpos := sum_sq_pos_of_isWeightVec hw
  have hle : ∑ i : Fin N, w i ^ 2 ≤ 1 := by
    calc
      ∑ i : Fin N, w i ^ 2 ≤ ∑ i : Fin N, w i :=
        Finset.sum_le_sum fun i _ ↦ by nlinarith [hw.nonneg i, hw.le_one i]
      _ = 1 := hw.sum_eq_one
  rw [effectiveSampleSize_apply]
  exact (one_le_inv₀ hpos).mpr hle

/-- **Upper bound on effective sample size:** `effectiveSampleSize w ≤ (N : ℝ)` for any weight
vector `w : Fin N → ℝ`. -/
theorem effectiveSampleSize_le_card {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) :
    effectiveSampleSize w ≤ (N : ℝ) := by
  obtain ⟨⟨i₀, hi₀⟩⟩ := hw.nonempty
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hi₀
  have hid := sum_sq_sub_inv_card_eq hN hw.sum_eq_one
  have hnonneg : 0 ≤ ∑ i : Fin N, (w i - (N : ℝ)⁻¹) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hinv_le : (N : ℝ)⁻¹ ≤ ∑ i : Fin N, w i ^ 2 := by linarith
  have hinv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  rw [effectiveSampleSize_apply]
  simpa using inv_anti₀ hinv_pos hinv_le

/-- Effective sample size equals `N` iff all weights are uniform `(N : ℝ)⁻¹`. -/
theorem effectiveSampleSize_eq_card_iff (hN : 0 < N) {w : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) :
    effectiveSampleSize w = (N : ℝ) ↔ ∀ i, w i = (N : ℝ)⁻¹ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hid := sum_sq_sub_inv_card_eq hN hw.sum_eq_one
  rw [effectiveSampleSize_apply]
  refine ⟨fun heq ↦ ?_, fun hunif ↦ ?_⟩
  · have hsum_sq : ∑ i : Fin N, w i ^ 2 = (N : ℝ)⁻¹ := by
      have hinv := congr_arg Inv.inv heq; simpa using hinv
    have hzero : ∑ i : Fin N, (w i - (N : ℝ)⁻¹) ^ 2 = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hzero
    intro i; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))
  · have hsum_sq : ∑ i : Fin N, w i ^ 2 = (N : ℝ)⁻¹ := by
      simp_rw [hunif]; simp [Finset.sum_const, nsmul_eq_mul, sq, hN_ne]
    rw [hsum_sq, inv_inv]

/-- Effective sample size equals `1` iff the weights concentrate on a single particle. -/
theorem effectiveSampleSize_eq_one_iff {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) :
    effectiveSampleSize w = 1 ↔ ∃ i₀ : Fin N, ∀ i : Fin N, w i = if i = i₀ then 1 else 0 := by
  rw [effectiveSampleSize_apply]
  refine ⟨fun heq ↦ ?_, fun ⟨i₀, hi₀⟩ ↦ ?_⟩
  · have hsum_sq : ∑ i : Fin N, w i ^ 2 = 1 := by
      have hinv := congr_arg Inv.inv heq; simpa using hinv
    have hzero : ∑ i : Fin N, (w i - w i ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hw.sum_eq_one, hsum_sq, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ by nlinarith [hw.nonneg i, hw.le_one i])).mp hzero
    have h01 : ∀ i : Fin N, w i = 0 ∨ w i = 1 := fun i ↦ by
      have hi : w i * (1 - w i) = 0 := by linarith [hall i (Finset.mem_univ i)]
      rcases mul_eq_zero.mp hi with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    obtain ⟨i₀, hi₀_pos⟩ := exists_pos_of_isWeightVec hw
    have hi₀ : w i₀ = 1 := (h01 i₀).resolve_left hi₀_pos.ne'
    refine ⟨i₀, fun i ↦ ?_⟩
    split_ifs with heqi
    · rw [heqi, hi₀]
    · have hpair : w i₀ + w i ≤ ∑ j : Fin N, w j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hle := Finset.single_le_sum (f := w) (fun j _ ↦ hw.nonneg j)
          (Finset.mem_erase.mpr ⟨heqi, Finset.mem_univ i⟩)
        linarith
      rw [hi₀, hw.sum_eq_one] at hpair
      exact le_antisymm (by linarith) (hw.nonneg i)
  · have hsum_sq : ∑ i : Fin N, w i ^ 2 = 1 := by simp_rw [hi₀]; simp
    rw [hsum_sq, inv_one]

/-- Resampling trigger predicate testing `effectiveSampleSize w_plus < N_thresh`. -/
def needsResampling (w_plus : Fin N → ℝ) (N_thresh : ℝ) : Bool :=
  decide (effectiveSampleSize w_plus < N_thresh)

theorem needsResampling_def (w_plus : Fin N → ℝ) (N_thresh : ℝ) :
    needsResampling w_plus N_thresh = decide (effectiveSampleSize w_plus < N_thresh) := rfl

@[simp, grind =]
theorem needsResampling_iff (w_plus : Fin N → ℝ) (N_thresh : ℝ) :
    needsResampling w_plus N_thresh = true ↔ effectiveSampleSize w_plus < N_thresh :=
  iff_of_eq decide_eq_true_eq

end GapAndESS

/-- Realized particle weight vector `w_i^+ ∝ w_prior i * L_k(x_i; θ)`. -/
def realizedWeights {E : Type*} [Norm E] [Sub E] {N R : ℕ}
    (x : Fin N → E) (w_prior : Fin N → ℝ) (θ : SensorSuiteParams E R) : Fin N → ℝ :=
  particleBayesUpdate w_prior (fun i ↦ sensorMixtureLikelihood θ (x i))

theorem realizedWeights_def {E : Type*} [Norm E] [Sub E] {N R : ℕ}
    (x : Fin N → E) (w_prior : Fin N → ℝ) (θ : SensorSuiteParams E R) :
    realizedWeights x w_prior θ =
      particleBayesUpdate w_prior (fun i ↦ sensorMixtureLikelihood θ (x i)) := rfl

@[simp, grind =]
theorem realizedWeights_apply {E : Type*} [Norm E] [Sub E] {N R : ℕ}
    (x : Fin N → E) (w_prior : Fin N → ℝ) (θ : SensorSuiteParams E R) (i : Fin N) :
    realizedWeights x w_prior θ i =
      particleBayesUpdate w_prior (fun j ↦ sensorMixtureLikelihood θ (x j)) i := rfl

theorem isWeightVec_realizedWeights {E : Type*} [Norm E] [Sub E] {N R : ℕ}
    (x : Fin N → E) {w_prior : Fin N → ℝ} (hw_prior : MeasureTheory.IsWeightVec w_prior)
    {θ : SensorSuiteParams E R} (hθ : IsValidSensorParams θ) :
    MeasureTheory.IsWeightVec (realizedWeights x w_prior θ) := by
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_isWeightVec hw_prior
  have hpos : 0 < ∑ j : Fin N, w_prior j * sensorMixtureLikelihood θ (x j) :=
    Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (hw_prior.nonneg j)
        (sensorMixtureLikelihood_nonneg hθ.1.nonneg (x j)))
      ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (sensorMixtureLikelihood_pos hθ (x j₀))⟩
  exact isWeightVec_particleBayesUpdate hw_prior
    (fun i ↦ sensorMixtureLikelihood_nonneg hθ.1.nonneg (x i)) hpos

theorem realizedWeights_eq_opt_of_zero_loss {E : Type*} [Norm E] [Sub E] {N R : ℕ}
    (x : Fin N → E) {w_prior w_opt w_bar : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (hw_opt : MeasureTheory.IsWeightVec w_opt)
    (hw_prior_pos : ∀ i, 0 < w_prior i) (hw_opt_pos : ∀ i, 0 < w_opt i)
    (hw_bar_pos : ∀ i, 0 < w_bar i) (hw_bar_sum : ∑ i, w_bar i = 1)
    {θ : SensorSuiteParams E R} (hθ : IsValidSensorParams θ)
    (h_loss : scaleInvariantFittingLoss w_bar (particleLikelihood w_prior w_opt)
      (fun i ↦ sensorMixtureLikelihood θ (x i)) = 0) :
    realizedWeights x w_prior θ = w_opt :=
  particleBayesUpdate_eq_of_scaleInvariantFittingLoss_eq_zero hw_prior hw_opt
    hw_prior_pos hw_opt_pos hw_bar_pos hw_bar_sum
    (fun i ↦ sensorMixtureLikelihood_pos hθ (x i)) h_loss

/-- Deterministic multi-start candidate selector minimizing `obj` over `candidates`. -/
def selectBestCandidate {E : Type*} {R T : ℕ} (hT : 0 < T)
    (obj : SensorSuiteParams E R → ℝ) (candidates : Fin T → SensorSuiteParams E R) :
    SensorSuiteParams E R :=
  (List.finRange T).foldl
    (fun best t ↦ if obj (candidates t) < obj best then candidates t else best)
    (candidates ⟨0, hT⟩)

theorem selectBestCandidate_def {E : Type*} {R T : ℕ} (hT : 0 < T)
    (obj : SensorSuiteParams E R → ℝ) (candidates : Fin T → SensorSuiteParams E R) :
    selectBestCandidate hT obj candidates =
      (List.finRange T).foldl
        (fun best t ↦ if obj (candidates t) < obj best then candidates t else best)
        (candidates ⟨0, hT⟩) := rfl

private lemma foldl_select_props {E : Type*} {R T : ℕ}
    (obj : SensorSuiteParams E R → ℝ) (candidates : Fin T → SensorSuiteParams E R) :
    ∀ (L : List (Fin T)) (acc : SensorSuiteParams E R),
      ((L.foldl (fun best t ↦ if obj (candidates t) < obj best then candidates t else best) acc =
          acc) ∨
        ∃ t ∈ L,
          L.foldl (fun best t ↦ if obj (candidates t) < obj best then candidates t else best) acc =
            candidates t) ∧
      obj (L.foldl (fun best t ↦ if obj (candidates t) < obj best then candidates t else best)
        acc) ≤ obj acc ∧
      ∀ t ∈ L,
        obj (L.foldl (fun best t ↦ if obj (candidates t) < obj best then candidates t else best)
          acc) ≤ obj (candidates t)
  | [], acc => ⟨Or.inl rfl, le_rfl, fun _ h ↦ by simp at h⟩
  | t :: ts, acc => by
      let step :=
        fun best (u : Fin T) ↦ if obj (candidates u) < obj best then candidates u else best
      have hstep_le_acc : obj (step acc t) ≤ obj acc := by
        dsimp [step]; split_ifs with hlt <;> [exact hlt.le; exact le_rfl]
      have hstep_le_t : obj (step acc t) ≤ obj (candidates t) := by
        dsimp [step]; split_ifs with hlt <;> [exact le_rfl; exact not_lt.mp hlt]
      obtain ⟨hmem_ih, hacc_ih, hall_ih⟩ := foldl_select_props obj candidates ts (step acc t)
      refine ⟨?_, hacc_ih.trans hstep_le_acc, fun u hu ↦ ?_⟩
      · rcases hmem_ih with heq | ⟨u, hu, heq⟩
        · by_cases hlt : obj (candidates t) < obj acc
          · have hst : step acc t = candidates t := by dsimp [step]; split_ifs; rfl
            exact Or.inr ⟨t, List.mem_cons_self, heq.trans hst⟩
          · have hst : step acc t = acc := by dsimp [step]; split_ifs; rfl
            exact Or.inl (heq.trans hst)
        · exact Or.inr ⟨u, List.mem_cons_of_mem t hu, heq⟩
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact hacc_ih.trans hstep_le_t
        · exact hall_ih u hu'

theorem selectBestCandidate_mem {E : Type*} {R T : ℕ} (hT : 0 < T)
    (obj : SensorSuiteParams E R → ℝ) (candidates : Fin T → SensorSuiteParams E R) :
    ∃ t : Fin T, selectBestCandidate hT obj candidates = candidates t := by
  obtain ⟨hmem, _, _⟩ := foldl_select_props obj candidates (List.finRange T) (candidates ⟨0, hT⟩)
  rcases hmem with heq | ⟨t, _, heq⟩
  · exact ⟨⟨0, hT⟩, heq⟩
  · exact ⟨t, heq⟩

theorem obj_selectBestCandidate_le {E : Type*} {R T : ℕ} (hT : 0 < T)
    (obj : SensorSuiteParams E R → ℝ) (candidates : Fin T → SensorSuiteParams E R) (t : Fin T) :
    obj (selectBestCandidate hT obj candidates) ≤ obj (candidates t) := by
  obtain ⟨_, _, hall⟩ := foldl_select_props obj candidates (List.finRange T) (candidates ⟨0, hT⟩)
  exact hall t (List.mem_finRange t)

theorem isValidSensorParams_selectBestCandidate {E : Type*} {R T : ℕ} (hT : 0 < T)
    (obj : SensorSuiteParams E R → ℝ) {candidates : Fin T → SensorSuiteParams E R}
    (hvalid : ∀ t, IsValidSensorParams (candidates t)) :
    IsValidSensorParams (selectBestCandidate hT obj candidates) := by
  obtain ⟨t, ht⟩ := selectBestCandidate_mem hT obj candidates
  rw [ht]; exact hvalid t

/-- Output record of the inner sensor-fitting optimization (`layer2SensorFit`). -/
@[ext]
structure Layer2FitResult (E : Type*) (N R : ℕ) where
  /-- Selected optimal sensor suite parameters `θ_k^\star`. -/
  θ_star : SensorSuiteParams E R
  /-- Realized posterior particle weights `w_{k,i}^+`. -/
  w_plus : Fin N → ℝ
  /-- Scale-invariant log-domain fitting error `J^\star`. -/
  fittingError : ℝ
  /-- Realized discrepancy `\mathcal{D}(\pi_k^{+,\mathrm{real}}, \pi_k^\star)`. -/
  realizedDistance : ℝ

/-- Output record of a single two-layer estimation and sensor-design step (`twoLayerSensorStep`). -/
@[ext]
structure TwoLayerStepResult (E : Type*) (N R : ℕ) where
  /-- Selected optimal sensor suite parameters `θ_k^\star`. -/
  θ_star : SensorSuiteParams E R
  /-- Realized posterior particle weights `w_{k,i}^+`. -/
  w_plus : Fin N → ℝ
  /-- Scale-invariant log-domain fitting error `J^\star`. -/
  fittingError : ℝ
  /-- Information cost `D_{\mathrm{KL}}(w_k^{\mathrm{opt}} \| w_k^-)`. -/
  klInjection : ℝ
  /-- Realizability gap `\Delta_k = \mathcal{D}(\pi_k^{+,\mathrm{real}}, \pi_k^\star) -
  \varepsilon_k`. -/
  realizabilityGap : ℝ
  /-- Whether `\mathrm{ESS}(w_k^+) < N_{\mathrm{thresh}}` triggers resampling. -/
  needsResampling : Bool

/-- State of the recursive predict-update-resample particle filter (`recursiveSensorStep`). -/
@[ext]
structure RecursiveFilterState (E : Type*) (N R : ℕ) where
  /-- Current particle ensemble locations `{x_{k,i}}_{i=1}^N`. -/
  particles : Fin N → E
  /-- Current normalized particle weights `{w_{k,i}}_{i=1}^N`. -/
  weights : Fin N → ℝ
  /-- Active sensor suite configuration `θ_k`. -/
  sensorConfig : SensorSuiteParams E R

section AlgorithmOperators

variable {E : Type*} [Norm E] [Sub E] [MeasurableSpace E] {N R T : ℕ}

/-- Deterministic inner sensor-fitting operator selecting the best candidate suite and computing
the realized particle weights and posterior discrepancy. -/
def layer2SensorFit (hT : 0 < T) (x : Fin N → E) (w_prior w_opt : Fin N → ℝ)
    (reg : SensorSuiteParams E R → ℝ) (candidates : Fin T → SensorSuiteParams E R)
    (D : Measure E → Measure E → ℝ) (π_star : Measure E) : Layer2FitResult E N R :=
  let obj :=
    sensorDesignObjective x (normalizedWeights w_opt) (particleLikelihood w_prior w_opt) reg
  let θ_star := selectBestCandidate hT obj candidates
  let w_plus := realizedWeights x w_prior θ_star
  { θ_star := θ_star, w_plus := w_plus, fittingError := obj θ_star,
    realizedDistance := D (MeasureTheory.finiteProbMeasure x w_plus) π_star }

/-- Deterministic per-step two-layer estimation and sensor-design operator. -/
def twoLayerSensorStep (hT : 0 < T) (x : Fin N → E) (w_prior w_opt : Fin N → ℝ)
    (π_star : Measure E) (ε : ℝ) (D : Measure E → Measure E → ℝ)
    (reg : SensorSuiteParams E R → ℝ) (candidates : Fin T → SensorSuiteParams E R)
    (N_thresh : ℝ) : TwoLayerStepResult E N R :=
  let fit := layer2SensorFit hT x w_prior w_opt reg candidates D π_star
  { θ_star := fit.θ_star, w_plus := fit.w_plus, fittingError := fit.fittingError,
    klInjection := particleKL w_opt w_prior,
    realizabilityGap := realizabilityGap D (MeasureTheory.finiteProbMeasure x fit.w_plus) π_star ε,
    needsResampling := needsResampling fit.w_plus N_thresh }

/-- Deterministic recursive state-estimation step: propagates particles, executes
`twoLayerSensorStep` with reconfiguration penalty `relocCost`, and resamples particles to uniform
weights `(N : ℝ)⁻¹` via `ancestor` whenever `needsResampling` holds. -/
def recursiveSensorStep (hT : 0 < T) (state : RecursiveFilterState E N R)
    (propagate : (Fin N → E) → (Fin N → E)) (w_opt : Fin N → ℝ)
    (π_star : Measure E) (ε : ℝ) (D : Measure E → Measure E → ℝ)
    (relocCost : SensorSuiteParams E R → SensorSuiteParams E R → ℝ)
    (candidates : Fin T → SensorSuiteParams E R) (N_thresh : ℝ)
    (ancestor : (Fin N → ℝ) → (Fin N → Fin N)) :
    RecursiveFilterState E N R × TwoLayerStepResult E N R :=
  let x_pred := propagate state.particles
  let step := twoLayerSensorStep hT x_pred state.weights w_opt π_star ε D
    (fun θ ↦ relocCost θ state.sensorConfig) candidates N_thresh
  ({ particles := if step.needsResampling then (fun i ↦ x_pred (ancestor step.w_plus i))
       else x_pred,
     weights := if step.needsResampling then (fun _ ↦ (N : ℝ)⁻¹) else step.w_plus,
     sensorConfig := step.θ_star }, step)

section Layer2Lemmas

variable (hT : 0 < T) (x : Fin N → E) (w_prior w_opt : Fin N → ℝ)
  (reg : SensorSuiteParams E R → ℝ) (candidates : Fin T → SensorSuiteParams E R)
  (D : Measure E → Measure E → ℝ) (π_star : Measure E)

theorem layer2SensorFit_def :
    layer2SensorFit hT x w_prior w_opt reg candidates D π_star =
      let obj :=
        sensorDesignObjective x (normalizedWeights w_opt) (particleLikelihood w_prior w_opt) reg
      let θ_star := selectBestCandidate hT obj candidates
      let w_plus := realizedWeights x w_prior θ_star
      { θ_star := θ_star, w_plus := w_plus, fittingError := obj θ_star,
        realizedDistance := D (MeasureTheory.finiteProbMeasure x w_plus) π_star } := rfl

@[simp, grind =]
theorem θ_star_layer2SensorFit :
    (layer2SensorFit hT x w_prior w_opt reg candidates D π_star).θ_star =
      selectBestCandidate hT
        (sensorDesignObjective x (normalizedWeights w_opt) (particleLikelihood w_prior w_opt) reg)
        candidates := rfl

@[simp, grind =]
theorem w_plus_layer2SensorFit :
    (layer2SensorFit hT x w_prior w_opt reg candidates D π_star).w_plus =
      realizedWeights x w_prior
        (layer2SensorFit hT x w_prior w_opt reg candidates D π_star).θ_star := rfl

@[simp, grind =]
theorem fittingError_layer2SensorFit :
    (layer2SensorFit hT x w_prior w_opt reg candidates D π_star).fittingError =
      sensorDesignObjective x (normalizedWeights w_opt) (particleLikelihood w_prior w_opt) reg
        (layer2SensorFit hT x w_prior w_opt reg candidates D π_star).θ_star := rfl

theorem isValidSensorParams_θ_star_layer2SensorFit
    (hvalid : ∀ t, IsValidSensorParams (candidates t)) :
    IsValidSensorParams (layer2SensorFit hT x w_prior w_opt reg candidates D π_star).θ_star :=
  isValidSensorParams_selectBestCandidate hT _ hvalid

theorem isWeightVec_w_plus_layer2SensorFit (hw_prior : MeasureTheory.IsWeightVec w_prior)
    (hvalid : ∀ t, IsValidSensorParams (candidates t)) :
    MeasureTheory.IsWeightVec
      (layer2SensorFit hT x w_prior w_opt reg candidates D π_star).w_plus :=
  isWeightVec_realizedWeights x hw_prior
    (isValidSensorParams_θ_star_layer2SensorFit hT x w_prior w_opt reg candidates D π_star hvalid)

end Layer2Lemmas

section TwoLayerLemmas

variable (hT : 0 < T) (x : Fin N → E) (w_prior w_opt : Fin N → ℝ)
  (π_star : Measure E) (ε : ℝ) (D : Measure E → Measure E → ℝ)
  (reg : SensorSuiteParams E R → ℝ) (candidates : Fin T → SensorSuiteParams E R)
  (N_thresh : ℝ)

theorem twoLayerSensorStep_def :
    twoLayerSensorStep hT x w_prior w_opt π_star ε D reg candidates N_thresh =
      let fit := layer2SensorFit hT x w_prior w_opt reg candidates D π_star
      { θ_star := fit.θ_star, w_plus := fit.w_plus, fittingError := fit.fittingError,
        klInjection := particleKL w_opt w_prior,
        realizabilityGap :=
          realizabilityGap D (MeasureTheory.finiteProbMeasure x fit.w_plus) π_star ε,
        needsResampling := needsResampling fit.w_plus N_thresh } := rfl

@[simp, grind =]
theorem θ_star_twoLayerSensorStep :
    (twoLayerSensorStep hT x w_prior w_opt π_star ε D reg candidates N_thresh).θ_star =
      (layer2SensorFit hT x w_prior w_opt reg candidates D π_star).θ_star := rfl

@[simp, grind =]
theorem w_plus_twoLayerSensorStep :
    (twoLayerSensorStep hT x w_prior w_opt π_star ε D reg candidates N_thresh).w_plus =
      (layer2SensorFit hT x w_prior w_opt reg candidates D π_star).w_plus := rfl

@[simp, grind =]
theorem fittingError_twoLayerSensorStep :
    (twoLayerSensorStep hT x w_prior w_opt π_star ε D reg candidates N_thresh).fittingError =
      (layer2SensorFit hT x w_prior w_opt reg candidates D π_star).fittingError := rfl

@[simp, grind =]
theorem klInjection_twoLayerSensorStep :
    (twoLayerSensorStep hT x w_prior w_opt π_star ε D reg candidates N_thresh).klInjection =
      particleKL w_opt w_prior := rfl

@[simp, grind =]
theorem realizabilityGap_twoLayerSensorStep :
    (twoLayerSensorStep hT x w_prior w_opt π_star ε D reg candidates N_thresh).realizabilityGap =
      realizabilityGap D
        (MeasureTheory.finiteProbMeasure x
          (twoLayerSensorStep hT x w_prior w_opt π_star ε D reg candidates N_thresh).w_plus)
        π_star ε := rfl

@[simp, grind =]
theorem needsResampling_twoLayerSensorStep :
    (twoLayerSensorStep hT x w_prior w_opt π_star ε D reg candidates N_thresh).needsResampling =
      needsResampling
        (twoLayerSensorStep hT x w_prior w_opt π_star ε D reg candidates N_thresh).w_plus
        N_thresh := rfl

theorem isWeightVec_w_plus_twoLayerSensorStep (hw_prior : MeasureTheory.IsWeightVec w_prior)
    (hvalid : ∀ t, IsValidSensorParams (candidates t)) :
    MeasureTheory.IsWeightVec
      (twoLayerSensorStep hT x w_prior w_opt π_star ε D reg candidates N_thresh).w_plus :=
  isWeightVec_w_plus_layer2SensorFit hT x w_prior w_opt reg candidates D π_star hw_prior hvalid

theorem needsResampling_twoLayerSensorStep_iff :
    (twoLayerSensorStep hT x w_prior w_opt π_star ε D reg candidates N_thresh).needsResampling =
      true ↔
      effectiveSampleSize
        (twoLayerSensorStep hT x w_prior w_opt π_star ε D reg candidates N_thresh).w_plus <
        N_thresh := needsResampling_iff _ _

theorem realizabilityGap_twoLayerSensorStep_nonpos_of_zero_error
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (hw_opt : MeasureTheory.IsWeightVec w_opt)
    (hw_prior_pos : ∀ i, 0 < w_prior i) (hw_opt_pos : ∀ i, 0 < w_opt i)
    (hvalid : ∀ t, IsValidSensorParams (candidates t))
    (h_err : (twoLayerSensorStep hT x w_prior w_opt π_star ε D (fun _ ↦ 0) candidates
      N_thresh).fittingError = 0)
    (h_budget : D (MeasureTheory.finiteProbMeasure x w_opt) π_star ≤ ε) :
    (twoLayerSensorStep hT x w_prior w_opt π_star ε D (fun _ ↦ 0) candidates
      N_thresh).realizabilityGap ≤ 0 := by
  let step := twoLayerSensorStep hT x w_prior w_opt π_star ε D (fun _ ↦ 0) candidates N_thresh
  have hθ_valid : IsValidSensorParams step.θ_star :=
    isValidSensorParams_θ_star_layer2SensorFit hT x w_prior w_opt (fun _ ↦ 0) candidates D π_star
      hvalid
  have hloss :
      scaleInvariantFittingLoss (normalizedWeights w_opt) (particleLikelihood w_prior w_opt)
        (fun i ↦ sensorMixtureLikelihood step.θ_star (x i)) = 0 := by
    simpa [step, fittingError_twoLayerSensorStep, fittingError_layer2SensorFit,
      sensorDesignObjective_apply] using h_err
  have hsum_pos : 0 < ∑ i : Fin N, w_opt i :=
    Finset.sum_pos (fun i _ ↦ hw_opt_pos i) ⟨hw_prior.nonempty.some, Finset.mem_univ _⟩
  have hw_eq : step.w_plus = w_opt :=
    realizedWeights_eq_opt_of_zero_loss x hw_prior hw_opt hw_prior_pos hw_opt_pos
      (normalizedWeights_pos hw_opt_pos)
      (isWeightVec_normalizedWeights (fun i ↦ (hw_opt_pos i).le) hsum_pos).sum_eq_one
      hθ_valid hloss
  change realizabilityGap D (MeasureTheory.finiteProbMeasure x step.w_plus) π_star ε ≤ 0
  rw [hw_eq, realizabilityGap_nonpos_iff]
  exact h_budget

end TwoLayerLemmas

section RecursiveLemmas

variable (hT : 0 < T) (state : RecursiveFilterState E N R)
  (propagate : (Fin N → E) → (Fin N → E)) (w_opt : Fin N → ℝ)
  (π_star : Measure E) (ε : ℝ) (D : Measure E → Measure E → ℝ)
  (relocCost : SensorSuiteParams E R → SensorSuiteParams E R → ℝ)
  (candidates : Fin T → SensorSuiteParams E R) (N_thresh : ℝ)
  (ancestor : (Fin N → ℝ) → (Fin N → Fin N))

theorem recursiveSensorStep_def :
    recursiveSensorStep hT state propagate w_opt π_star ε D relocCost candidates N_thresh
      ancestor =
      let x_pred := propagate state.particles
      let step := twoLayerSensorStep hT x_pred state.weights w_opt π_star ε D
        (fun θ ↦ relocCost θ state.sensorConfig) candidates N_thresh
      ({ particles := if step.needsResampling then (fun i ↦ x_pred (ancestor step.w_plus i))
           else x_pred,
         weights := if step.needsResampling then (fun _ ↦ (N : ℝ)⁻¹) else step.w_plus,
         sensorConfig := step.θ_star }, step) := rfl

theorem isWeightVec_weights_recursiveSensorStep
    (hw_state : MeasureTheory.IsWeightVec state.weights)
    (hvalid : ∀ t, IsValidSensorParams (candidates t)) :
    MeasureTheory.IsWeightVec
      (recursiveSensorStep hT state propagate w_opt π_star ε D relocCost candidates N_thresh
        ancestor).1.weights := by
  have := hw_state.nonempty
  rw [recursiveSensorStep_def]; dsimp only
  split_ifs
  · simpa only [Fintype.card_fin] using MeasureTheory.isWeightVec_uniform (ι := Fin N)
  · exact isWeightVec_w_plus_twoLayerSensorStep hT _ state.weights w_opt π_star ε D _ candidates
      N_thresh hw_state hvalid

theorem isValidSensorParams_sensorConfig_recursiveSensorStep
    (hvalid : ∀ t, IsValidSensorParams (candidates t)) :
    IsValidSensorParams
      (recursiveSensorStep hT state propagate w_opt π_star ε D relocCost candidates N_thresh
        ancestor).1.sensorConfig :=
  isValidSensorParams_θ_star_layer2SensorFit hT _ _ _ _ candidates D π_star hvalid

theorem effectiveSampleSize_weights_recursiveSensorStep_of_resample (hN : 0 < N)
    (hres : (recursiveSensorStep hT state propagate w_opt π_star ε D relocCost candidates N_thresh
      ancestor).2.needsResampling = true) :
    effectiveSampleSize
      (recursiveSensorStep hT state propagate w_opt π_star ε D relocCost candidates N_thresh
        ancestor).1.weights = (N : ℝ) := by
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hunif : MeasureTheory.IsWeightVec (fun _ : Fin N ↦ (N : ℝ)⁻¹) := by
    simpa only [Fintype.card_fin] using MeasureTheory.isWeightVec_uniform (ι := Fin N)
  rw [recursiveSensorStep_def] at hres ⊢; dsimp only at hres ⊢
  split_ifs
  exact (effectiveSampleSize_eq_card_iff hN hunif).2 (fun _ ↦ rfl)

end RecursiveLemmas

end AlgorithmOperators

end TwoLayerArchitecture

/-! ### 5. Non-degenerate benchmark witness -/

section BenchmarkWitness

/-- Non-degenerate `2`-particle, `2`-sensor witness verifying joint consistency of valid sensor
parameters, strict ESS bounds `1 < ESS(w_opt) < 2`, positive KL injection, and asymptotic
convergence of `particleSupportSensorSuite` to zero fitting loss and `w_opt`. -/
theorem exists_nondegenerate_sensorDesign_witness :
    ∃ (x : Fin 2 → ℝ) (w_prior w_opt : Fin 2 → ℝ),
      Function.Injective x ∧
      MeasureTheory.IsWeightVec w_prior ∧
      MeasureTheory.IsWeightVec w_opt ∧
      1 < effectiveSampleSize w_opt ∧
      effectiveSampleSize w_opt < 2 ∧
      0 < particleKL w_opt w_prior ∧
      (∀ h : ℝ, 0 < h →
        IsValidSensorParams (particleSupportSensorSuite x (particleLikelihood w_prior w_opt) h)) ∧
      Tendsto (fun h : ℝ ↦
        scaleInvariantFittingLoss (normalizedWeights w_opt) (particleLikelihood w_prior w_opt)
          (fun i ↦ sensorMixtureLikelihood
            (particleSupportSensorSuite x (particleLikelihood w_prior w_opt) h) (x i)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Tendsto (fun h : ℝ ↦
        particleBayesUpdate w_prior
          (fun i ↦ sensorMixtureLikelihood
            (particleSupportSensorSuite x (particleLikelihood w_prior w_opt) h) (x i)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds w_opt) := by
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  let w_prior : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let w_opt : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 4 else 3 / 4
  have hinj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢ <;> norm_num at hij
  have hw_prior_pos : ∀ i : Fin 2, 0 < w_prior i := fun _ ↦ by norm_num [w_prior]
  have hw_opt_pos : ∀ i : Fin 2, 0 < w_opt i := fun i ↦ by fin_cases i <;> norm_num [w_opt]
  have hw_prior : MeasureTheory.IsWeightVec w_prior :=
    ⟨fun i ↦ (hw_prior_pos i).le, by simp [w_prior]⟩
  have hw_opt : MeasureTheory.IsWeightVec w_opt :=
    ⟨fun i ↦ (hw_opt_pos i).le, by simp [w_opt]; norm_num⟩
  have hL_pos : ∀ i : Fin 2, 0 < particleLikelihood w_prior w_opt i := fun i ↦ by
    rw [particleLikelihood_apply]; exact div_pos (hw_opt_pos i) (hw_prior_pos i)
  have hess : effectiveSampleSize w_opt = 8 / 5 := by
    rw [effectiveSampleSize_apply, Fin.sum_univ_two]; norm_num [w_opt]
  have hkl : 0 < particleKL w_opt w_prior := by
    have hac : ∀ i : Fin 2, w_prior i = 0 → w_opt i = 0 := fun i hi ↦ absurd hi (hw_prior_pos i).ne'
    have hne : w_opt ≠ w_prior := fun heq ↦ by
      have h0 := congr_fun heq 0; norm_num [w_opt, w_prior] at h0
    exact lt_of_le_of_ne (particleKL_nonneg hw_opt hw_prior hac)
      (fun h0 ↦ hne ((particleKL_eq_zero_iff hw_opt hw_prior hac).mp h0.symm))
  exact ⟨x, w_prior, w_opt, hinj, hw_prior, hw_opt, by rw [hess]; norm_num, by rw [hess]; norm_num,
    hkl, fun h hh ↦ isValidSensorParams_particleSupportSensorSuite (by norm_num) x hL_pos hh,
    tendsto_scaleInvariantFittingLoss_particleSupportSensorSuite hinj (normalizedWeights w_opt)
      (by rw [normalizedWeights_eq_self hw_opt]; exact hw_opt.sum_eq_one) hL_pos,
    tendsto_particleBayesUpdate_particleSupportSensorSuite_opt hinj hw_prior hw_opt
      hw_prior_pos hw_opt_pos⟩

end BenchmarkWitness

end Papers.arxiv_2605_11120
