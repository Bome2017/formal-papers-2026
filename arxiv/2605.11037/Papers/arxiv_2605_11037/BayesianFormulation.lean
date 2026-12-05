module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Xing, Mengru Wu, Yi Zhang, Guanghui
   Zhang, Jun Gao, Weibing Zhao, Xuhui Zhang, Jinke Ren, Shuguang Cui, "Annotation-Free Indoor
   Radio Mapping via Physics-Informed Trajectory Inference", arXiv:2605.11037 (v1),
   https://arxiv.org/abs/2605.11037. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11037.SpatialContinuity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# CSI-Based Power, MUSIC Direction, and Spatially Regularized Bayesian Objective

This module formalizes Sections III-B and III-C of `arXiv:2605.11037v1`, including the effective
received signal strength (RSS) (Equation (6)), the log-distance path-loss model and Gaussian RSS
log-likelihood (Equation (7)) bridged to `ProbabilityTheory.gaussianPDFReal`, the sample spatial
covariance matrix `V_{t,q}` with its Hermitian / positive-semidefinite properties and spectral
MUSIC noise subspace `U_{t,q}` (Equation (8)), angle wrapping via `Real.Angle.toReal` and
wrapped Gaussian angular likelihood (Equation (9)), the local emission log-likelihood
(Equation (10)), the PADP pairwise energy (Equation (11)), and the spatially regularized Bayesian
trajectory objective with `WithBot ℝ` feasibility guard (Equation (12)).

## Main declarations

- `Papers.«arxiv-2605.11037».effectiveRSS`: effective received signal strength
  `r_{t,q} = 10 log_{10}(‖H_{t,q}‖^2 + ε_H)` (`eq:rss`).
- `Papers.«arxiv-2605.11037».rssPathLossMean` / `rssLogLikelihood`: log-distance path-loss
  prediction and Gaussian log-likelihood (`eq:rss_likelihood`), bridged via
  `rssLogLikelihood_eq_log_gaussianPDFReal`.
- `Papers.«arxiv-2605.11037».sampleSpatialCovariance`: sample spatial covariance matrix
  `V_{t,q} = (1 / N_sub) H_{t,q} H_{t,q}^H` with `sampleSpatialCovariance_isHermitian` and
  `sampleSpatialCovariance_posSemidef`.
- `Papers.«arxiv-2605.11037».musicNoiseSubspace` / `musicDenominator` / `musicSpectrum` /
  `musicAngleEstimate`: spectral MUSIC noise subspace from the ordered eigendecomposition of
  `V_{t,q}`, `WithTop ℝ` pseudo-spectrum (`⊤` at exact signal nulls), noiseless rank-1 exact-null
  and peak-recovery theorems, and finite-grid `arg max` (`eq:music_general`).
- `Papers.«arxiv-2605.11037».wrapAngle` / `geometricBearing` / `angleLogLikelihood`: `Real.Angle`
  wrapping onto `(-π, π]`, 2D geometric bearing `ϕ(x_t, o_q)`, and wrapped Gaussian angular
  log-likelihood (`eq:angle_likelihood`).
- `Papers.«arxiv-2605.11037».emissionScore` / `padpPairwiseEnergy` / `regularizedObjective` /
  `regularizedObjectiveWithBot`: Equations (10)–(12) and their `WithBot ℝ` feasibility-guarded
  extensions.

## Source correspondence

- Section III-B (`main.tex:420-494`):
  - Equation (6) (`eq:rss`, lines 423-433) -> `effectiveRSS`, `effectiveRSS_ge_base`,
    `effectiveRSS_mono`.
  - Equation (7) (`eq:rss_likelihood`, lines 435-451) -> `logDistanceFeature`, `rssPathLossMean`,
    `rssLogLikelihood`, `rssLogLikelihood_eq_log_gaussianPDFReal`, `rssLogLikelihood_le_at_mean`.
  - Spatial covariance & Equation (8) (`eq:music_general`, lines 453-472) ->
    `sampleSpatialCovariance`, `sampleSpatialCovariance_isHermitian`,
    `sampleSpatialCovariance_posSemidef`, `musicNoiseSubspace`,
    `musicNoiseSubspace_conjTranspose_mul_self`, `musicDenominator`,
    `musicDenominator_noiseSubspace_noiseless_rankOne_eq_zero`, `musicSpectrum`,
    `musicSpectrum_of_eq_zero`, `musicSpectrum_of_pos`, `musicSpectrum_eq_top_iff`,
    `musicSpectrum_le_musicSpectrum_iff`, `musicAngleEstimate`, `musicAngleEstimate_mem`,
    `le_musicSpectrum_musicAngleEstimate`, `musicDenominator_musicAngleEstimate_le`,
    `musicDenominator_musicAngleEstimate_noiseless_rankOne_eq_zero`,
    `musicSpectrum_musicAngleEstimate_noiseless_rankOne_eq_top`,
    `musicAngleEstimate_noiseless_ula_nonvacuous`.
  - Equation (9) (`eq:angle_likelihood`, lines 474-494) -> `wrapAngle`, `wrapAngle_mem_Ioc`,
    `wrapAngle_add_int_mul_two_pi`, `wrapAngle_eq_self_of_mem_Ioc`, `wrapAngle_zero`,
    `geometricBearing`, `geometricBearing_mem_Ioc`, `azimuthDirection_geometricBearing`,
    `angleLogKernel`, `angleLogLikelihood`, `angleLogLikelihood_eq_log_gaussianPDFReal`.
- Section III-C (`main.tex:496-576`):
  - Equation (10) (`eq:emission_score`, lines 498-510) -> `emissionScore`.
  - Equation (11) (`eq:padp_pairwise_energy`, lines 512-541) -> `padpPairwiseEnergy`,
    `padpPairwiseEnergy_ge_at_surrogate`, `padpPairwiseEnergy_at_surrogate`.
  - Equation (12) (`eq:P0_revised`, lines 550-572) -> `regularizedObjective`,
    `unregularizedObjective`, `regularizedObjective_zero_eta`, `regularizedObjectiveWithBot`,
    `unregularizedObjectiveWithBot`, `regularizedObjectiveWithBot_zero_eta`.
-/

public section

namespace Papers.arxiv_2605_11037

open Complex Matrix
open scoped Real NNReal InnerProductSpace ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### Section III-B: Effective RSS and Log-Distance Path-Loss Likelihood -/

/-- Effective received signal strength (RSS) `r_{t,q} = 10 log_{10}(‖H_{t,q}‖^2 + ε_H)` from
Equation (6) (`eq:rss`, `main.tex:424-433`), using Mathlib's matrix Frobenius norm `‖H‖`. -/
@[expose] noncomputable def effectiveRSS {N_ant N_sub : ℕ} (εH : ℝ)
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) : ℝ :=
  10 * Real.logb 10 (‖H‖ ^ 2 + εH)

lemma effectiveRSS_def {N_ant N_sub : ℕ} (εH : ℝ)
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    effectiveRSS εH H = 10 * Real.logb 10 (‖H‖ ^ 2 + εH) :=
  rfl

/-- The argument `‖H‖^2 + ε_H` of the effective RSS logarithm is strictly positive whenever
`ε_H > 0`. -/
theorem effectiveRSS_arg_pos {N_ant N_sub : ℕ} {εH : ℝ} (hε : 0 < εH)
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    0 < ‖H‖ ^ 2 + εH :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) hε

/-- The effective RSS is bounded below by the noise-floor baseline `10 log_{10}(ε_H)` for
`ε_H > 0`. -/
theorem effectiveRSS_ge_base {N_ant N_sub : ℕ} {εH : ℝ} (hε : 0 < εH)
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    10 * Real.logb 10 εH ≤ effectiveRSS εH H := by
  rw [effectiveRSS_def]
  have hle : εH ≤ ‖H‖ ^ 2 + εH := le_add_of_nonneg_left (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) hε hle) (by norm_num)

/-- Effective received signal strength (RSS) is monotone non-decreasing with respect to the CSI
Frobenius norm `‖H‖` whenever `ε_H > 0`. -/
theorem effectiveRSS_mono {N_ant N_sub : ℕ} {εH : ℝ} (hε : 0 < εH)
    {H₁ H₂ : Matrix (Fin N_ant) (Fin N_sub) ℂ} (hle : ‖H₁‖ ≤ ‖H₂‖) :
    effectiveRSS εH H₁ ≤ effectiveRSS εH H₂ := by
  rw [effectiveRSS_def, effectiveRSS_def]
  have hsq : ‖H₁‖ ^ 2 + εH ≤ ‖H₂‖ ^ 2 + εH := by
    have hmul : ‖H₁‖ * ‖H₁‖ ≤ ‖H₂‖ * ‖H₂‖ :=
      mul_le_mul hle hle (norm_nonneg _) (norm_nonneg _)
    linarith
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (effectiveRSS_arg_pos hε H₁) hsq) (by norm_num)

/-- Log-distance regressor `u_{t,q} = log_{10}(‖x_t - o_q‖_2 + d_0)` with reference distance
offset `d_0 > 0` avoiding the zero-distance singularity (`main.tex:444-451, 606`). -/
@[expose] noncomputable def logDistanceFeature (x oq : EuclideanSpace ℝ (Fin 2)) (d0 : ℝ) : ℝ :=
  Real.logb 10 (‖x - oq‖ + d0)

lemma logDistanceFeature_def (x oq : EuclideanSpace ℝ (Fin 2)) (d0 : ℝ) :
    logDistanceFeature x oq d0 = Real.logb 10 (‖x - oq‖ + d0) :=
  rfl

/-- Since `d_0 > 0`, the shifted distance `‖x - o_q‖_2 + d_0` is strictly positive for all
candidate positions `x`, including `x = o_q`. -/
theorem logDistanceFeature_arg_pos (x oq : EuclideanSpace ℝ (Fin 2)) {d0 : ℝ} (hd0 : 0 < d0) :
    0 < ‖x - oq‖ + d0 :=
  add_pos_of_nonneg_of_pos (norm_nonneg _) hd0

/-- Mean predicted RSS `β_q - α_q log_{10}(‖x_t - o_q‖_2 + d_0)` under the log-distance path-loss
model of Equation (7) (`eq:rss_likelihood`, `main.tex:436-451`). -/
@[expose] noncomputable def rssPathLossMean (βq αq d0 : ℝ)
    (x oq : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  βq - αq * logDistanceFeature x oq d0

lemma rssPathLossMean_def (βq αq d0 : ℝ) (x oq : EuclideanSpace ℝ (Fin 2)) :
    rssPathLossMean βq αq d0 x oq = βq - αq * logDistanceFeature x oq d0 :=
  rfl

/-- Gaussian RSS log-likelihood
`log p(r_{t,q} | x_t) = -(r_{t,q} - (β_q - α_q log_{10}(‖x_t - o_q‖_2 + d_0)))^2 / (2 σ_{s,q}^2)
- (1/2) log(2π σ_{s,q}^2)` from Equation (7) (`eq:rss_likelihood`, `main.tex:436-451`). -/
@[expose] noncomputable def rssLogLikelihood (rtq βq αq σsqSq d0 : ℝ)
    (x oq : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(rtq - rssPathLossMean βq αq d0 x oq) ^ 2 / (2 * σsqSq) -
    (1 / 2 : ℝ) * Real.log (2 * Real.pi * σsqSq)

lemma rssLogLikelihood_def (rtq βq αq σsqSq d0 : ℝ)
    (x oq : EuclideanSpace ℝ (Fin 2)) :
    rssLogLikelihood rtq βq αq σsqSq d0 x oq =
      -(rtq - rssPathLossMean βq αq d0 x oq) ^ 2 / (2 * σsqSq) -
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * σsqSq) :=
  rfl

/-- For `σ_{s,q}^2 > 0`, `rssLogLikelihood` equals the logarithm of Mathlib's canonical Gaussian
probability density `ProbabilityTheory.gaussianPDFReal` with mean
`rssPathLossMean β_q α_q d_0 x_t o_q` and variance `Real.toNNReal σ_{s,q}^2`. -/
theorem rssLogLikelihood_eq_log_gaussianPDFReal (rtq βq αq : ℝ) {σsqSq : ℝ} (hσ : 0 < σsqSq)
    (d0 : ℝ) (x oq : EuclideanSpace ℝ (Fin 2)) :
    rssLogLikelihood rtq βq αq σsqSq d0 x oq =
      Real.log (ProbabilityTheory.gaussianPDFReal (rssPathLossMean βq αq d0 x oq)
        (Real.toNNReal σsqSq) rtq) := by
  rw [ProbabilityTheory.gaussianPDFReal_def, Real.coe_toNNReal σsqSq hσ.le]
  have hpi : 0 < 2 * Real.pi * σsqSq := by positivity
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * σsqSq) := Real.sqrt_pos.mpr hpi
  rw [Real.log_mul (inv_ne_zero hsqrt.ne') (Real.exp_pos _).ne', Real.log_inv,
    Real.log_sqrt hpi.le, Real.log_exp, rssLogLikelihood_def]
  ring

/-- For fixed variance `σ_{s,q}^2 > 0`, the RSS log-likelihood is maximized when the observed RSS
`r_{t,q}` matches the log-distance path-loss mean `rssPathLossMean β_q α_q d_0 x_t o_q`. -/
theorem rssLogLikelihood_le_at_mean (rtq βq αq : ℝ) {σsqSq : ℝ} (hσ : 0 < σsqSq) (d0 : ℝ)
    (x oq : EuclideanSpace ℝ (Fin 2)) :
    rssLogLikelihood rtq βq αq σsqSq d0 x oq ≤
      rssLogLikelihood (rssPathLossMean βq αq d0 x oq) βq αq σsqSq d0 x oq := by
  rw [rssLogLikelihood_def, rssLogLikelihood_def]
  have hnonpos : -(rtq - rssPathLossMean βq αq d0 x oq) ^ 2 / (2 * σsqSq) ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div, zero_sub]
  linarith

/-! ### Sample Spatial Covariance Matrix and MUSIC Direction Estimation -/

/-- Sample spatial covariance matrix `V_{t,q} = (1 / N_sub) H_{t,q} H_{t,q}^H` in
`ℂ^{N_ant × N_ant}` from Section III-B (`main.tex:453-457`). -/
@[expose] noncomputable def sampleSpatialCovariance {N_ant N_sub : ℕ}
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) : Matrix (Fin N_ant) (Fin N_ant) ℂ :=
  ((1 / (N_sub : ℝ) : ℝ) : ℂ) • (H * Hᴴ)

lemma sampleSpatialCovariance_def {N_ant N_sub : ℕ}
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    sampleSpatialCovariance H = ((1 / (N_sub : ℝ) : ℝ) : ℂ) • (H * Hᴴ) :=
  rfl

@[simp]
lemma sampleSpatialCovariance_apply {N_ant N_sub : ℕ}
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) (i j : Fin N_ant) :
    sampleSpatialCovariance H i j = ((1 / (N_sub : ℝ) : ℝ) : ℂ) * (H * Hᴴ) i j :=
  rfl

/-- The sample spatial covariance matrix `V_{t,q}` satisfies `V_{t,q}^H = V_{t,q}`. -/
theorem sampleSpatialCovariance_conjTranspose {N_ant N_sub : ℕ}
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    (sampleSpatialCovariance H)ᴴ = sampleSpatialCovariance H := by
  ext i j
  simp [sampleSpatialCovariance, Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]

/-- The sample spatial covariance matrix `V_{t,q}` is Hermitian. -/
theorem sampleSpatialCovariance_isHermitian {N_ant N_sub : ℕ}
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    (sampleSpatialCovariance H).IsHermitian :=
  sampleSpatialCovariance_conjTranspose H

/-- The sample spatial covariance matrix `V_{t,q}` is positive semidefinite in Mathlib's
`Matrix.PosSemidef` sense. -/
theorem sampleSpatialCovariance_posSemidef {N_ant N_sub : ℕ}
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    (sampleSpatialCovariance H).PosSemidef := by
  have hreal : sampleSpatialCovariance H = (1 / (N_sub : ℝ)) • (H * Hᴴ) := by
    ext i j
    simp [sampleSpatialCovariance_apply, Complex.real_smul]
  rw [hreal]
  exact (Matrix.posSemidef_self_mul_conjTranspose H).smul (by positivity)

private lemma sum_quad_swap {N_ant N_sub : ℕ}
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) (v : Fin N_ant → ℂ) :
    (∑ i : Fin N_ant, ∑ j : Fin N_ant,
        star (v i) * (∑ m : Fin N_sub, H i m * star (H j m)) * v j) =
      ∑ m : Fin N_sub,
        (∑ i : Fin N_ant, star (v i) * H i m) *
          star (∑ j : Fin N_ant, star (v j) * H j m) := by
  have hlhs :
      (∑ i : Fin N_ant, ∑ j : Fin N_ant,
          star (v i) * (∑ m : Fin N_sub, H i m * star (H j m)) * v j) =
        ∑ i : Fin N_ant, ∑ j : Fin N_ant, ∑ m : Fin N_sub,
          star (v i) * (H i m * star (H j m)) * v j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hrhs :
      (∑ m : Fin N_sub,
          (∑ i : Fin N_ant, star (v i) * H i m) *
            star (∑ j : Fin N_ant, star (v j) * H j m)) =
        ∑ m : Fin N_sub, ∑ i : Fin N_ant, ∑ j : Fin N_ant,
          (star (v i) * H i m) * (v j * star (H j m)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [hlhs, hrhs, Finset.sum_congr rfl (fun i _ ↦ Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring

/-- For any array weight vector `v ∈ ℂ^{N_ant}`, the Hermitian quadratic form
`v^H V_{t,q} v` equals the average subcarrier beam power
`(1 / N_sub) ∑_{m} ‖∑_n star(v_n) H_{n,m}‖^2`. -/
theorem sampleSpatialCovariance_quadForm_eq {N_ant N_sub : ℕ}
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) (v : Fin N_ant → ℂ) :
    (∑ i : Fin N_ant, ∑ j : Fin N_ant,
        star (v i) * sampleSpatialCovariance H i j * v j).re =
      (1 / (N_sub : ℝ)) *
        ∑ m : Fin N_sub, ‖∑ i : Fin N_ant, star (v i) * H i m‖ ^ 2 := by
  have hpull :
      (∑ i : Fin N_ant, ∑ j : Fin N_ant,
          star (v i) * sampleSpatialCovariance H i j * v j) =
        ((1 / (N_sub : ℝ) : ℝ) : ℂ) *
          (∑ i : Fin N_ant, ∑ j : Fin N_ant,
            star (v i) * (∑ m : Fin N_sub, H i m * star (H j m)) * v j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [sampleSpatialCovariance_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    ring
  rw [hpull, sum_quad_swap, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- The Hermitian quadratic form `v^H V_{t,q} v` coincides with the double sum used in
`sampleSpatialCovariance_quadForm_eq`. -/
theorem sampleSpatialCovariance_dotProduct_mulVec_eq {N_ant N_sub : ℕ}
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) (v : Fin N_ant → ℂ) :
    (star v ⬝ᵥ sampleSpatialCovariance H *ᵥ v).re =
      (1 / (N_sub : ℝ)) *
        ∑ m : Fin N_sub, ‖∑ i : Fin N_ant, star (v i) * H i m‖ ^ 2 := by
  rw [← sampleSpatialCovariance_quadForm_eq]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The sample spatial covariance matrix `V_{t,q}` has non-negative quadratic form: for every
`v ∈ ℂ^{N_ant}`, `0 ≤ Re(v^H V_{t,q} v)`. -/
theorem sampleSpatialCovariance_quadForm_nonneg {N_ant N_sub : ℕ}
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) (v : Fin N_ant → ℂ) :
    0 ≤ (∑ i : Fin N_ant, ∑ j : Fin N_ant,
        star (v i) * sampleSpatialCovariance H i j * v j).re := by
  rw [sampleSpatialCovariance_quadForm_eq]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Estimated MUSIC noise-subspace matrix `U_{t,q} ∈ ℂ^{N_ant × (N_ant - K_sig)}` obtained from
the ordered eigendecomposition of `V_{t,q} = sampleSpatialCovariance H` by retaining the
`N_ant - K_sig` smallest-eigenvalue orthonormal eigenvectors (`main.tex:458`). -/
@[expose] noncomputable def musicNoiseSubspace {N_ant N_sub : ℕ}
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) (K_sig : ℕ) :
    Matrix (Fin N_ant) (Fin (N_ant - K_sig)) ℂ :=
  let hV := sampleSpatialCovariance_isHermitian H
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N_ant)))
  Matrix.of fun n (k : Fin (N_ant - K_sig)) ↦
    hV.eigenvectorBasis (e ⟨K_sig + k.1, by simp [Fintype.card_fin]; omega⟩) n

lemma musicNoiseSubspace_apply {N_ant N_sub : ℕ}
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) (K_sig : ℕ)
    (n : Fin N_ant) (k : Fin (N_ant - K_sig)) :
    musicNoiseSubspace H K_sig n k =
      (sampleSpatialCovariance_isHermitian H).eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N_ant)))
          ⟨K_sig + k.1, by simp [Fintype.card_fin]; omega⟩) n :=
  rfl

/-- The spectral MUSIC noise-subspace matrix `U_{t,q} = musicNoiseSubspace H K_sig` has
orthonormal columns: `U_{t,q}^H U_{t,q} = I`. -/
theorem musicNoiseSubspace_conjTranspose_mul_self {N_ant N_sub : ℕ}
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) (K_sig : ℕ) :
    (musicNoiseSubspace H K_sig)ᴴ * musicNoiseSubspace H K_sig = 1 := by
  let hV := sampleSpatialCovariance_isHermitian H
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N_ant)))
  ext k₁ k₂
  rw [Matrix.mul_apply]
  have hinner :
      (∑ n : Fin N_ant, (musicNoiseSubspace H K_sig)ᴴ k₁ n * musicNoiseSubspace H K_sig n k₂) =
        ⟪hV.eigenvectorBasis (e ⟨K_sig + k₁.1, by simp [Fintype.card_fin]; omega⟩),
          hV.eigenvectorBasis (e ⟨K_sig + k₂.1, by simp [Fintype.card_fin]; omega⟩)⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, musicNoiseSubspace_apply, Pi.star_apply, e]
    ring
  rw [hinner, orthonormal_iff_ite.mp hV.eigenvectorBasis.orthonormal]
  have hiff :
      (e ⟨K_sig + k₁.1, by simp [Fintype.card_fin]; omega⟩ =
        e ⟨K_sig + k₂.1, by simp [Fintype.card_fin]; omega⟩) ↔ (k₁ = k₂) := by
    constructor
    · intro h
      have hfin := e.injective h
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hfin))
    · intro h
      subst h
      rfl
  by_cases h : k₁ = k₂
  · simp [Matrix.one_apply, h]
  · simp [h, (mt hiff.mp h)]

/-- Each column `k` of `musicNoiseSubspace H K_sig` is an eigenvector of `V_{t,q}` with
non-negative eigenvalue bounded above by every earlier sorted eigenvalue. -/
theorem musicNoiseSubspace_col_mulVec {N_ant N_sub : ℕ}
    (H : Matrix (Fin N_ant) (Fin N_sub) ℂ) (K_sig : ℕ) (k : Fin (N_ant - K_sig)) :
    sampleSpatialCovariance H *ᵥ (fun n ↦ musicNoiseSubspace H K_sig n k) =
      ((sampleSpatialCovariance_isHermitian H).eigenvalues₀
          ⟨K_sig + k.1, by simp [Fintype.card_fin]; omega⟩ : ℝ) •
        (fun n ↦ musicNoiseSubspace H K_sig n k) := by
  let hV := sampleSpatialCovariance_isHermitian H
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N_ant)))
  have hcol : (fun n ↦ musicNoiseSubspace H K_sig n k) =
      ⇑(hV.eigenvectorBasis (e ⟨K_sig + k.1, by simp [Fintype.card_fin]; omega⟩)) := rfl
  rw [hcol, hV.mulVec_eigenvectorBasis]
  have heig : hV.eigenvalues (e ⟨K_sig + k.1, by simp [Fintype.card_fin]; omega⟩) =
      hV.eigenvalues₀ ⟨K_sig + k.1, by simp [Fintype.card_fin]; omega⟩ :=
    hV.eigenvalues_apply_equivOfCardEq ⟨K_sig + k.1, by simp [Fintype.card_fin]; omega⟩
  rw [heig]

/-- MUSIC noise-subspace projection quadratic form
`a_q(ϑ)^H U_{t,q} U_{t,q}^H a_q(ϑ)` appearing in the denominator of Equation (8)
(`eq:music_general`, `main.tex:460-471`), where `U_{t,q} ∈ ℂ^{N_ant × K_noise}` spans the
estimated noise subspace. -/
@[expose] noncomputable def musicDenominator {N_ant K_noise : ℕ}
    (U : Matrix (Fin N_ant) (Fin K_noise) ℂ) (a : Fin N_ant → ℂ) : ℝ :=
  (∑ i : Fin N_ant, ∑ j : Fin N_ant,
    star (a i) * (U * Uᴴ) i j * a j).re

lemma musicDenominator_def {N_ant K_noise : ℕ}
    (U : Matrix (Fin N_ant) (Fin K_noise) ℂ) (a : Fin N_ant → ℂ) :
    musicDenominator U a =
      (∑ i : Fin N_ant, ∑ j : Fin N_ant, star (a i) * (U * Uᴴ) i j * a j).re :=
  rfl

/-- `musicDenominator U a` equals `Re(star a ⬝ᵥ (U * Uᴴ) *ᵥ a)`. -/
theorem musicDenominator_eq_dotProduct {N_ant K_noise : ℕ}
    (U : Matrix (Fin N_ant) (Fin K_noise) ℂ) (a : Fin N_ant → ℂ) :
    musicDenominator U a = (star a ⬝ᵥ (U * Uᴴ) *ᵥ a).re := by
  rw [musicDenominator_def]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The MUSIC denominator `a^H U U^H a` equals the squared Euclidean norm `∑_k ‖(U^H a)_k‖^2` of
the projection of the steering vector `a` onto the noise subspace `U`. -/
theorem musicDenominator_eq_sum_norm_sq {N_ant K_noise : ℕ}
    (U : Matrix (Fin N_ant) (Fin K_noise) ℂ) (a : Fin N_ant → ℂ) :
    musicDenominator U a =
      ∑ k : Fin K_noise, ‖∑ i : Fin N_ant, star (a i) * U i k‖ ^ 2 := by
  rw [musicDenominator_def]
  have hswap := sum_quad_swap U a
  have hmat :
      (∑ i : Fin N_ant, ∑ j : Fin N_ant,
          star (a i) * (U * Uᴴ) i j * a j) =
        ∑ k : Fin K_noise,
          (∑ i : Fin N_ant, star (a i) * U i k) *
            star (∑ j : Fin N_ant, star (a j) * U j k) := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hswap
  rw [hmat, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- The MUSIC noise-subspace denominator `a_q(ϑ)^H U_{t,q} U_{t,q}^H a_q(ϑ)` is non-negative for
all steering vectors `a_q(ϑ)`. -/
theorem musicDenominator_nonneg {N_ant K_noise : ℕ}
    (U : Matrix (Fin N_ant) (Fin K_noise) ℂ) (a : Fin N_ant → ℂ) :
    0 ≤ musicDenominator U a := by
  rw [musicDenominator_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact noiseless MUSIC subspace-orthogonality theorem: for a rank-1 noiseless single-path
channel matrix `H_{n,m} = a_n c_m` with `c ≠ 0` and `N_sub ≥ 1`, the true steering vector `a` is
exactly orthogonal to the spectral noise subspace `musicNoiseSubspace H 1`, yielding
`musicDenominator (musicNoiseSubspace H 1) a = 0`. -/
theorem musicDenominator_noiseSubspace_noiseless_rankOne_eq_zero {N_ant N_sub : ℕ}
    (hN_sub : 1 ≤ N_sub) (a : Fin N_ant → ℂ) (c : Fin N_sub → ℂ)
    (hc : ∃ m : Fin N_sub, c m ≠ 0) :
    musicDenominator (musicNoiseSubspace (Matrix.vecMulVec a c) 1) a = 0 := by
  set H : Matrix (Fin N_ant) (Fin N_sub) ℂ := Matrix.vecMulVec a c
  have hH_adj : Hᴴ = Matrix.vecMulVec (star c) (star a) := by
    ext i j
    simp [H, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hrank : (sampleSpatialCovariance H).rank ≤ 1 := by
    rw [sampleSpatialCovariance_def, ← Matrix.smul_mul, hH_adj]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_vecMulVec_le (star c) (star a))
  have hpos : (sampleSpatialCovariance H).PosSemidef := sampleSpatialCovariance_posSemidef H
  rw [musicDenominator_eq_sum_norm_sq]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  let uk : Fin N_ant → ℂ := fun n ↦ musicNoiseSubspace H 1 n k
  let idx : Fin (Fintype.card (Fin N_ant)) :=
    ⟨1 + k.1, by simp [Fintype.card_fin]; omega⟩
  have heig_zero : (sampleSpatialCovariance_isHermitian H).eigenvalues₀ idx = 0 :=
    hpos.eigenvalues₀_eq_zero_of_rank_le hrank idx (Nat.le_add_right 1 k.1)
  have hmulVec_zero : sampleSpatialCovariance H *ᵥ uk = 0 := by
    rw [musicNoiseSubspace_col_mulVec H 1 k]
    change ((sampleSpatialCovariance_isHermitian H).eigenvalues₀ idx : ℝ) • uk = 0
    rw [heig_zero, zero_smul]
  have hquad_zero :
      (∑ i : Fin N_ant, ∑ j : Fin N_ant,
        star (uk i) * sampleSpatialCovariance H i j * uk j).re = 0 := by
    have hdot : (star uk ⬝ᵥ sampleSpatialCovariance H *ᵥ uk).re = 0 := by
      rw [hmulVec_zero, dotProduct_zero, Complex.zero_re]
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hdot
  rw [sampleSpatialCovariance_quadForm_eq H uk] at hquad_zero
  have hinv_pos : (0 : ℝ) < 1 / (N_sub : ℝ) := by
    have hsub_pos : (0 : ℝ) < (N_sub : ℝ) := Nat.cast_pos.mpr hN_sub
    positivity
  have hsum_zero : ∑ m : Fin N_sub, ‖∑ i : Fin N_ant, star (uk i) * H i m‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hquad_zero).resolve_left hinv_pos.ne'
  obtain ⟨m₀, hm₀⟩ := hc
  have hm₀_sq : ‖∑ i : Fin N_ant, star (uk i) * H i m₀‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero m₀
      (Finset.mem_univ m₀)
  have hm₀_inner : ∑ i : Fin N_ant, star (uk i) * (a i * c m₀) = 0 := by
    simpa [H, Matrix.vecMulVec_apply] using norm_eq_zero.mp (sq_eq_zero_iff.mp hm₀_sq)
  have hfac : c m₀ * ∑ i : Fin N_ant, star (uk i) * a i = 0 := by
    rw [← hm₀_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hinner_zero : ∑ i : Fin N_ant, star (uk i) * a i = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hm₀
  have hconj_zero : ∑ i : Fin N_ant, star (a i) * uk i = 0 := by
    have hstar : star (∑ i : Fin N_ant, star (uk i) * a i) = (0 : ℂ) := by
      rw [hinner_zero, star_zero]
    simpa [star_sum, star_mul, mul_comm] using hstar
  rw [hconj_zero, norm_zero, zero_pow two_ne_zero]

/-- Extended-real MUSIC pseudo-spectrum objective `1 / (a_q(ϑ)^H U_{t,q} U_{t,q}^H a_q(ϑ))` in
`WithTop ℝ` (`⊤` at exact nulls `a_q(ϑ)^H U_{t,q} U_{t,q}^H a_q(ϑ) = 0`), maximized over the angular
search region `𝒮_q` in Equation (8) (`eq:music_general`, `main.tex:460-471`). Using `WithTop ℝ`
avoids Lean's `1 / 0 = 0` totalization inversion at exact signal peaks. -/
@[expose] noncomputable def musicSpectrum {N_ant K_noise : ℕ}
    (U : Matrix (Fin N_ant) (Fin K_noise) ℂ) (a : Fin N_ant → ℂ) : WithTop ℝ :=
  by
    classical
    exact if musicDenominator U a = 0 then ⊤
      else ((1 / musicDenominator U a : ℝ) : WithTop ℝ)

lemma musicSpectrum_def {N_ant K_noise : ℕ}
    (U : Matrix (Fin N_ant) (Fin K_noise) ℂ) (a : Fin N_ant → ℂ) :
    musicSpectrum U a =
      (by
        classical
        exact if musicDenominator U a = 0 then ⊤
          else ((1 / musicDenominator U a : ℝ) : WithTop ℝ)) :=
  rfl

theorem musicSpectrum_of_eq_zero {N_ant K_noise : ℕ}
    {U : Matrix (Fin N_ant) (Fin K_noise) ℂ} {a : Fin N_ant → ℂ}
    (h0 : musicDenominator U a = 0) :
    musicSpectrum U a = ⊤ := by
  classical
  rw [musicSpectrum_def]
  simp only [h0, ↓reduceIte]

theorem musicSpectrum_of_pos {N_ant K_noise : ℕ}
    {U : Matrix (Fin N_ant) (Fin K_noise) ℂ} {a : Fin N_ant → ℂ}
    (hpos : 0 < musicDenominator U a) :
    musicSpectrum U a = ((1 / musicDenominator U a : ℝ) : WithTop ℝ) := by
  classical
  rw [musicSpectrum_def]
  simp only [hpos.ne', ↓reduceIte]

@[simp]
theorem musicSpectrum_eq_top_iff {N_ant K_noise : ℕ}
    (U : Matrix (Fin N_ant) (Fin K_noise) ℂ) (a : Fin N_ant → ℂ) :
    musicSpectrum U a = ⊤ ↔ musicDenominator U a = 0 := by
  classical
  rw [musicSpectrum_def]
  split_ifs with h0
  · simp [h0]
  · simp [h0]

/-- Maximizing `musicSpectrum` in `WithTop ℝ` over any steering candidates `a₁, a₂` is
unconditionally equivalent to minimizing the noise-subspace projection energy `musicDenominator`
(including at exact signal nulls `musicDenominator = 0`). -/
theorem musicSpectrum_le_musicSpectrum_iff {N_ant K_noise : ℕ}
    (U : Matrix (Fin N_ant) (Fin K_noise) ℂ) (a₁ a₂ : Fin N_ant → ℂ) :
    musicSpectrum U a₁ ≤ musicSpectrum U a₂ ↔
      musicDenominator U a₂ ≤ musicDenominator U a₁ := by
  have hd₁ := musicDenominator_nonneg U a₁
  have hd₂ := musicDenominator_nonneg U a₂
  by_cases h₁ : musicDenominator U a₁ = 0 <;> by_cases h₂ : musicDenominator U a₂ = 0
  · simp [musicSpectrum_of_eq_zero h₁, musicSpectrum_of_eq_zero h₂, h₁, h₂]
  · have h₂_pos : 0 < musicDenominator U a₂ := lt_of_le_of_ne hd₂ (Ne.symm h₂)
    rw [musicSpectrum_of_eq_zero h₁, musicSpectrum_of_pos h₂_pos, h₁]
    simp [not_le.mpr h₂_pos]
  · have h₁_pos : 0 < musicDenominator U a₁ := lt_of_le_of_ne hd₁ (Ne.symm h₁)
    rw [musicSpectrum_of_pos h₁_pos, musicSpectrum_of_eq_zero h₂, h₂]
    simp [hd₁]
  · have h₁_pos : 0 < musicDenominator U a₁ := lt_of_le_of_ne hd₁ (Ne.symm h₁)
    have h₂_pos : 0 < musicDenominator U a₂ := lt_of_le_of_ne hd₂ (Ne.symm h₂)
    rw [musicSpectrum_of_pos h₁_pos, musicSpectrum_of_pos h₂_pos, WithTop.coe_le_coe]
    exact one_div_le_one_div h₁_pos h₂_pos

/-- Finite-grid MUSIC `arg max` estimate
`ϑ̂_{t,q} = argmax_{ϑ ∈ 𝒮_q} musicSpectrum U (a ϑ)` from Equation (8) (`eq:music_general`,
`main.tex:460-471`) over any non-empty finite candidate grid `𝒮_q`. -/
@[expose] noncomputable def musicAngleEstimate {Θ : Type*} {N_ant K_noise : ℕ}
    (U : Matrix (Fin N_ant) (Fin K_noise) ℂ) (a : Θ → Fin N_ant → ℂ)
    (Sq : Finset Θ) (hSq : Sq.Nonempty) : Θ :=
  (Sq.exists_max_image (fun ϑ ↦ musicSpectrum U (a ϑ)) hSq).choose

/-- The MUSIC `arg max` estimate lies in the angular search set `𝒮_q`. -/
theorem musicAngleEstimate_mem {Θ : Type*} {N_ant K_noise : ℕ}
    (U : Matrix (Fin N_ant) (Fin K_noise) ℂ) (a : Θ → Fin N_ant → ℂ)
    (Sq : Finset Θ) (hSq : Sq.Nonempty) :
    musicAngleEstimate U a Sq hSq ∈ Sq :=
  (Sq.exists_max_image (fun ϑ ↦ musicSpectrum U (a ϑ)) hSq).choose_spec.1

/-- Global optimality of `musicAngleEstimate` for Equation (8) in `WithTop ℝ` over `𝒮_q`. -/
theorem le_musicSpectrum_musicAngleEstimate {Θ : Type*} {N_ant K_noise : ℕ}
    (U : Matrix (Fin N_ant) (Fin K_noise) ℂ) (a : Θ → Fin N_ant → ℂ)
    (Sq : Finset Θ) (hSq : Sq.Nonempty) {ϑ : Θ} (hϑ : ϑ ∈ Sq) :
    musicSpectrum U (a ϑ) ≤ musicSpectrum U (a (musicAngleEstimate U a Sq hSq)) :=
  (Sq.exists_max_image (fun ϑ ↦ musicSpectrum U (a ϑ)) hSq).choose_spec.2 ϑ hϑ

/-- The MUSIC `arg max` estimate unconditionally minimizes the noise-subspace projection energy
`musicDenominator U (a ϑ)` over all candidates `ϑ ∈ 𝒮_q`, including exact signal nulls. -/
theorem musicDenominator_musicAngleEstimate_le {Θ : Type*} {N_ant K_noise : ℕ}
    (U : Matrix (Fin N_ant) (Fin K_noise) ℂ) (a : Θ → Fin N_ant → ℂ)
    (Sq : Finset Θ) (hSq : Sq.Nonempty) {ϑ : Θ} (hϑ : ϑ ∈ Sq) :
    musicDenominator U (a (musicAngleEstimate U a Sq hSq)) ≤ musicDenominator U (a ϑ) :=
  (musicSpectrum_le_musicSpectrum_iff U (a ϑ) (a (musicAngleEstimate U a Sq hSq))).mp
    (le_musicSpectrum_musicAngleEstimate U a Sq hSq hϑ)

/-- Exact noiseless rank-1 MUSIC peak recovery: whenever the true steering vector `a ϑ₀` lies in
the search grid `𝒮_q` and `H = vecMulVec (a ϑ₀) c` (`1 ≤ N_sub`, `c ≠ 0`), `musicAngleEstimate`
attains `musicDenominator = 0` and `musicSpectrum = ⊤`. -/
theorem musicDenominator_musicAngleEstimate_noiseless_rankOne_eq_zero
    {Θ : Type*} {N_ant N_sub : ℕ} (hN_sub : 1 ≤ N_sub)
    (a : Θ → Fin N_ant → ℂ) (Sq : Finset Θ) (hSq : Sq.Nonempty)
    {ϑ₀ : Θ} (hϑ₀ : ϑ₀ ∈ Sq) (c : Fin N_sub → ℂ) (hc : ∃ m : Fin N_sub, c m ≠ 0) :
    musicDenominator (musicNoiseSubspace (Matrix.vecMulVec (a ϑ₀) c) 1)
        (a (musicAngleEstimate (musicNoiseSubspace (Matrix.vecMulVec (a ϑ₀) c) 1) a Sq hSq)) =
      0 := by
  set U := musicNoiseSubspace (Matrix.vecMulVec (a ϑ₀) c) 1
  refine le_antisymm ?_ (musicDenominator_nonneg U _)
  calc
    musicDenominator U (a (musicAngleEstimate U a Sq hSq)) ≤ musicDenominator U (a ϑ₀) :=
      musicDenominator_musicAngleEstimate_le U a Sq hSq hϑ₀
    _ = 0 := musicDenominator_noiseSubspace_noiseless_rankOne_eq_zero hN_sub (a ϑ₀) c hc

theorem musicSpectrum_musicAngleEstimate_noiseless_rankOne_eq_top
    {Θ : Type*} {N_ant N_sub : ℕ} (hN_sub : 1 ≤ N_sub)
    (a : Θ → Fin N_ant → ℂ) (Sq : Finset Θ) (hSq : Sq.Nonempty)
    {ϑ₀ : Θ} (hϑ₀ : ϑ₀ ∈ Sq) (c : Fin N_sub → ℂ) (hc : ∃ m : Fin N_sub, c m ≠ 0) :
    musicSpectrum (musicNoiseSubspace (Matrix.vecMulVec (a ϑ₀) c) 1)
        (a (musicAngleEstimate (musicNoiseSubspace (Matrix.vecMulVec (a ϑ₀) c) 1) a Sq hSq)) =
      ⊤ :=
  (musicSpectrum_eq_top_iff _ _).mpr
    (musicDenominator_musicAngleEstimate_noiseless_rankOne_eq_zero hN_sub a Sq hSq hϑ₀ c hc)

/-- Intended-domain ULA non-vacuity check for Equation (8): on a 2-element half-wavelength ULA
and single-path noiseless channel at broadside `θ = 0`, `musicAngleEstimate` over `{0, π / 6}`
recovers `0` (not the spurious candidate `π / 6`) with `musicSpectrum = ⊤`. -/
theorem musicAngleEstimate_noiseless_ula_nonvacuous :
    let a : ℝ → Fin 2 → ℂ := fun θ ↦ ulaSteeringVector 1 (1 / 2) θ
    let H : Matrix (Fin 2) (Fin 1) ℂ := Matrix.vecMulVec (a 0) ![1]
    let U := musicNoiseSubspace H 1
    let Sq : Finset ℝ := ({0, Real.pi / 6} : Finset ℝ)
    let hSq : Sq.Nonempty := ⟨0, by simp [Sq]⟩
    musicAngleEstimate U a Sq hSq = 0 ∧
      musicDenominator U (a (musicAngleEstimate U a Sq hSq)) = 0 ∧
      musicSpectrum U (a (musicAngleEstimate U a Sq hSq)) = ⊤ := by
  intro a H U Sq hSq
  have hmem := musicAngleEstimate_mem U a Sq hSq
  have hden0 : musicDenominator U (a (musicAngleEstimate U a Sq hSq)) = 0 :=
    musicDenominator_musicAngleEstimate_noiseless_rankOne_eq_zero (le_refl 1) a Sq hSq
      (by simp [Sq]) ![1] ⟨0, by simp⟩
  have htop : musicSpectrum U (a (musicAngleEstimate U a Sq hSq)) = ⊤ :=
    (musicSpectrum_eq_top_iff _ _).mpr hden0
  have hne : musicAngleEstimate U a Sq hSq ≠ Real.pi / 6 := by
    intro heq
    have hden_sp : musicDenominator U (a (Real.pi / 6)) = 0 := heq ▸ hden0
    let u0 : Fin 2 → ℂ := fun n ↦ U n 0
    have hnorm_u0 : ‖u0 0‖ ^ 2 + ‖u0 1‖ ^ 2 = 1 := by
      have hunit := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ (M 0 0).re)
        (musicNoiseSubspace_conjTranspose_mul_self H 1)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.one_re, Complex.re_sum] at hunit
      rw [Fin.sum_univ_two] at hunit
      have h0 : (star (U 0 0) * U 0 0).re = ‖u0 0‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      have h1 : (star (U 1 0) * U 1 0).re = ‖u0 1‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      linarith
    have ha0 : a 0 = ![1, 1] := by
      ext n
      fin_cases n <;> simp [a, ulaSteeringVector_apply]
    have ha1 : a (Real.pi / 6) = ![1, -Complex.I] := by
      ext n
      fin_cases n
      · simp [a, ulaSteeringVector_apply]
      · change Complex.exp (↑(-(2 * Real.pi / 1) * ((1 : ℕ) : ℝ) * (1 / 2) *
            Real.sin (Real.pi / 6)) * Complex.I) = -Complex.I
        rw [Real.sin_pi_div_six]
        have harg :
            (↑(-(2 * Real.pi / 1) * ((1 : ℕ) : ℝ) * (1 / 2) * (1 / 2)) * Complex.I : ℂ) =
              -(↑Real.pi / 2 * Complex.I) := by
          push_cast
          ring
        rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    have hrank : (sampleSpatialCovariance H).rank ≤ 1 := by
      have hH_adj : Hᴴ = Matrix.vecMulVec (star ![1]) (star (a 0)) := by
        ext i j
        simp [H, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
      rw [sampleSpatialCovariance_def, ← Matrix.smul_mul, hH_adj]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_vecMulVec_le _ _)
    have heig_zero :
        (sampleSpatialCovariance_isHermitian H).eigenvalues₀ ⟨1 + 0, by simp⟩ = 0 :=
      (sampleSpatialCovariance_posSemidef H).eigenvalues₀_eq_zero_of_rank_le hrank
        ⟨1 + 0, by simp⟩ (Nat.le_add_right 1 0)
    have hmul : sampleSpatialCovariance H *ᵥ u0 = 0 := by
      rw [musicNoiseSubspace_col_mulVec H 1 0]
      change ((sampleSpatialCovariance_isHermitian H).eigenvalues₀ ⟨1 + 0, by simp⟩ : ℝ) • u0 = 0
      rw [heig_zero, zero_smul]
    have hrow0 : u0 0 + u0 1 = 0 := by
      have h0 := congrFun hmul 0
      simp only [H, ha0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sampleSpatialCovariance_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_one, mul_one, one_mul, Nat.cast_one, div_one, Complex.ofReal_one, Pi.zero_apply] at h0
      exact h0
    have hu1 : u0 1 = -u0 0 := eq_neg_of_add_eq_zero_right hrow0
    have hproj_zero : ∑ i : Fin 2, star (a (Real.pi / 6) i) * u0 i = 0 := by
      have hsum :
          ∑ k : Fin (2 - 1), ‖∑ i : Fin 2, star (a (Real.pi / 6) i) * U i k‖ ^ 2 = 0 := by
        simpa [musicDenominator_eq_sum_norm_sq] using hden_sp
      have hle :
          ‖∑ i : Fin 2, star (a (Real.pi / 6) i) * U i 0‖ ^ 2 ≤
            ∑ k : Fin (2 - 1), ‖∑ i : Fin 2, star (a (Real.pi / 6) i) * U i k‖ ^ 2 :=
        Finset.single_le_sum (fun (_ : Fin (2 - 1)) _ ↦ sq_nonneg _) (Finset.mem_univ 0)
      have h0 : ‖∑ i : Fin 2, star (a (Real.pi / 6) i) * U i 0‖ ^ 2 = 0 :=
        le_antisymm (hsum ▸ hle) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    rw [Fin.sum_univ_two, ha1] at hproj_zero
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_one, one_mul, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg, hu1] at hproj_zero
    have hfactor : u0 0 * (1 - Complex.I) = 0 := by
      calc
        u0 0 * (1 - Complex.I) = u0 0 + Complex.I * (-u0 0) := by ring
        _ = 0 := hproj_zero
    have hnz : (1 - Complex.I : ℂ) ≠ 0 := by
      intro hz
      have him := congrArg Complex.im hz
      simp at him
    have hu0_0 : u0 0 = 0 := (mul_eq_zero.mp hfactor).resolve_right hnz
    have hu0_1 : u0 1 = 0 := by simp [hu1, hu0_0]
    simp [hu0_0, hu0_1] at hnorm_u0
  rcases by simpa [Sq] using hmem with heq | heq
  · exact ⟨heq, hden0, htop⟩
  · exact absurd heq hne

/-! ### Angle Wrapping Operator and Wrapped Gaussian Angular Likelihood -/

/-- Angle wrapping operator `wrap(δ) ∈ (-π, π]` from Equation (9) (`eq:angle_likelihood`,
`main.tex:476-493`), backed by Mathlib's canonical quotient representative `(δ : Real.Angle).toReal`
in `ℝ / 2πℤ`. -/
@[expose] noncomputable def wrapAngle (δ : ℝ) : ℝ :=
  (δ : Real.Angle).toReal

lemma wrapAngle_def (δ : ℝ) : wrapAngle δ = (δ : Real.Angle).toReal :=
  rfl

/-- The wrapped angle `wrap(δ)` always lies in the half-open interval `(-π, π]`. -/
theorem wrapAngle_mem_Ioc (δ : ℝ) :
    wrapAngle δ ∈ Set.Ioc (-Real.pi) Real.pi :=
  Real.Angle.toReal_mem_Ioc (δ : Real.Angle)

/-- The magnitude of any wrapped angle is bounded by `π`, so `wrap(δ)^2 ≤ π^2`. -/
theorem abs_wrapAngle_le_pi (δ : ℝ) : |wrapAngle δ| ≤ Real.pi :=
  Real.Angle.abs_toReal_le_pi (δ : Real.Angle)

theorem wrapAngle_sq_le_pi_sq (δ : ℝ) : wrapAngle δ ^ 2 ≤ Real.pi ^ 2 := by
  have habs := abs_wrapAngle_le_pi δ
  have hmul : |wrapAngle δ| * |wrapAngle δ| ≤ Real.pi * Real.pi :=
    mul_le_mul habs habs (abs_nonneg _) (le_of_lt Real.pi_pos)
  nlinarith [sq_abs (wrapAngle δ)]

/-- The wrapping operator is `2π`-periodic: `wrap(δ + 2π k) = wrap(δ)` for every integer `k ∈ ℤ`. -/
theorem wrapAngle_add_int_mul_two_pi (δ : ℝ) (k : ℤ) :
    wrapAngle (δ + (k : ℝ) * (2 * Real.pi)) = wrapAngle δ := by
  rw [wrapAngle_def, wrapAngle_def]
  have hangle : ((δ + (k : ℝ) * (2 * Real.pi) : ℝ) : Real.Angle) = (δ : Real.Angle) := by
    rw [Real.Angle.coe_add, Real.Angle.intCast_mul_eq_zsmul, Real.Angle.coe_two_pi, zsmul_zero,
      add_zero]
  rw [hangle]

/-- On `(-π, π]`, the angle wrapping operator `wrap` acts as the identity. -/
theorem wrapAngle_eq_self_of_mem_Ioc {δ : ℝ} (hδ : δ ∈ Set.Ioc (-Real.pi) Real.pi) :
    wrapAngle δ = δ :=
  Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hδ

@[simp]
theorem wrapAngle_zero : wrapAngle 0 = 0 := by
  rw [wrapAngle_def, Real.Angle.coe_zero, Real.Angle.toReal_zero]

/-- Geometric bearing angle `ϕ(x_t, o_q) ∈ (-π, π]` from AP `q` at `o_q ∈ ℝ^2` to candidate
position `x_t ∈ ℝ^2` (`main.tex:493`). -/
@[expose] noncomputable def geometricBearing (x oq : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg (↑(x 0 - oq 0) + ↑(x 1 - oq 1) * Complex.I)

lemma geometricBearing_def (x oq : EuclideanSpace ℝ (Fin 2)) :
    geometricBearing x oq = Complex.arg (↑(x 0 - oq 0) + ↑(x 1 - oq 1) * Complex.I) :=
  rfl

/-- The geometric bearing `ϕ(x_t, o_q)` always lies in `(-π, π]`. -/
theorem geometricBearing_mem_Ioc (x oq : EuclideanSpace ℝ (Fin 2)) :
    geometricBearing x oq ∈ Set.Ioc (-Real.pi) Real.pi :=
  Complex.arg_mem_Ioc _

/-- Whenever `x ≠ o_q`, the displacement vector `x - o_q ∈ ℝ^2` equals
`‖x - o_q‖ • azimuthDirection (geometricBearing x o_q)`. -/
theorem azimuthDirection_geometricBearing {x oq : EuclideanSpace ℝ (Fin 2)} (hne : x ≠ oq) :
    x - oq = ‖x - oq‖ • azimuthDirection (geometricBearing x oq) := by
  set z : ℂ := ↑(x 0 - oq 0) + ↑(x 1 - oq 1) * Complex.I
  have hnorm_z : ‖z‖ = ‖x - oq‖ := by
    rw [Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hpos_x : 0 < ‖x - oq‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hnorm_z ▸ hpos_x.ne')
  have hcos : Real.cos (geometricBearing x oq) = (x 0 - oq 0) / ‖x - oq‖ := by
    rw [geometricBearing_def, Complex.cos_arg hz_ne, hnorm_z]
    simp [z]
  have hsin : Real.sin (geometricBearing x oq) = (x 1 - oq 1) / ‖x - oq‖ := by
    rw [geometricBearing_def, Complex.sin_arg, hnorm_z]
    simp
  ext i
  rcases i with ⟨_ | _ | k, hk⟩
  · change x 0 - oq 0 = ‖x - oq‖ * Real.cos (geometricBearing x oq)
    rw [hcos, mul_div_cancel₀ _ hpos_x.ne']
  · change x 1 - oq 1 = ‖x - oq‖ * Real.sin (geometricBearing x oq)
    rw [hsin, mul_div_cancel₀ _ hpos_x.ne']
  · omega

/-- Unnormalized log-kernel `-wrap^2(θ̂_{t,q} - ϕ(x_t, o_q)) / (2 σ_θ^2)` of the angular
likelihood from Equation (9) (`eq:angle_likelihood`, `main.tex:476-493`). -/
@[expose] noncomputable def angleLogKernel (θhat : ℝ) (x oq : EuclideanSpace ℝ (Fin 2))
    (σθSq : ℝ) : ℝ :=
  -wrapAngle (θhat - geometricBearing x oq) ^ 2 / (2 * σθSq)

lemma angleLogKernel_def (θhat : ℝ) (x oq : EuclideanSpace ℝ (Fin 2)) (σθSq : ℝ) :
    angleLogKernel θhat x oq σθSq =
      -wrapAngle (θhat - geometricBearing x oq) ^ 2 / (2 * σθSq) :=
  rfl

/-- Wrapped Gaussian angular log-likelihood
`log p(θ̂_{t,q} | x_t) = -wrap^2(θ̂_{t,q} - ϕ(x_t, o_q)) / (2 σ_θ^2) - (1/2) log(2π σ_θ^2)`
corresponding to the proportional density in Equation (9) (`eq:angle_likelihood`,
`main.tex:476-493`) together with the variance normalization used in Equation (15). -/
@[expose] noncomputable def angleLogLikelihood (θhat : ℝ) (x oq : EuclideanSpace ℝ (Fin 2))
    (σθSq : ℝ) : ℝ :=
  angleLogKernel θhat x oq σθSq - (1 / 2 : ℝ) * Real.log (2 * Real.pi * σθSq)

lemma angleLogLikelihood_def (θhat : ℝ) (x oq : EuclideanSpace ℝ (Fin 2)) (σθSq : ℝ) :
    angleLogLikelihood θhat x oq σθSq =
      angleLogKernel θhat x oq σθSq - (1 / 2 : ℝ) * Real.log (2 * Real.pi * σθSq) :=
  rfl

/-- For `σ_θ^2 > 0`, `angleLogLikelihood` equals the logarithm of Mathlib's Gaussian density
`ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal σ_θ^2) (wrapAngle (θ̂_{t,q} - ϕ(x_t, o_q)))`.
-/
theorem angleLogLikelihood_eq_log_gaussianPDFReal (θhat : ℝ) (x oq : EuclideanSpace ℝ (Fin 2))
    {σθSq : ℝ} (hσ : 0 < σθSq) :
    angleLogLikelihood θhat x oq σθSq =
      Real.log (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal σθSq)
        (wrapAngle (θhat - geometricBearing x oq))) := by
  rw [ProbabilityTheory.gaussianPDFReal_def, Real.coe_toNNReal σθSq hσ.le]
  have hpi : 0 < 2 * Real.pi * σθSq := by positivity
  have hsqrt : 0 < Real.sqrt (2 * Real.pi * σθSq) := Real.sqrt_pos.mpr hpi
  rw [Real.log_mul (inv_ne_zero hsqrt.ne') (Real.exp_pos _).ne', Real.log_inv,
    Real.log_sqrt hpi.le, Real.log_exp, angleLogLikelihood_def, angleLogKernel_def]
  simp only [sub_zero]
  ring

/-- For `σ_θ^2 > 0`, the angular log-kernel is non-positive and attains its maximum value `0`
when the estimated bearing matches the geometric bearing modulo `2π`. -/
theorem angleLogKernel_nonpos (θhat : ℝ) (x oq : EuclideanSpace ℝ (Fin 2))
    {σθSq : ℝ} (hσ : 0 < σθSq) :
    angleLogKernel θhat x oq σθSq ≤ 0 := by
  rw [angleLogKernel_def, neg_div]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))

@[simp]
theorem angleLogKernel_at_geometricBearing (x oq : EuclideanSpace ℝ (Fin 2)) (σθSq : ℝ) :
    angleLogKernel (geometricBearing x oq) x oq σθSq = 0 := by
  simp [angleLogKernel_def]

/-! ### Section III-C: Spatially Regularized Bayesian Trajectory Objective -/

/-- Local unary emission log-likelihood `ℓ_t(x_t) = ∑_{q=1}^Q [log p(r_{t,q} | x_t) +
log p(θ̂_{t,q} | x_t)]` from Equation (10) (`eq:emission_score`, `main.tex:500-509`). -/
@[expose] noncomputable def emissionScore {Q : ℕ} (o : Fin Q → EuclideanSpace ℝ (Fin 2)) (d0 : ℝ)
    (Θ : PropagationParams Q) (rt : Fin Q → ℝ) (θhat_t : Fin Q → ℝ)
    (xt : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ q : Fin Q,
    (rssLogLikelihood (rt q) (Θ.β q) (Θ.α q) (Θ.σsSq q) d0 xt (o q) +
      angleLogLikelihood (θhat_t q) xt (o q) Θ.σθSq)

lemma emissionScore_def {Q : ℕ} (o : Fin Q → EuclideanSpace ℝ (Fin 2)) (d0 : ℝ)
    (Θ : PropagationParams Q) (rt : Fin Q → ℝ) (θhat_t : Fin Q → ℝ)
    (xt : EuclideanSpace ℝ (Fin 2)) :
    emissionScore o d0 Θ rt θhat_t xt =
      ∑ q : Fin Q,
        (rssLogLikelihood (rt q) (Θ.β q) (Θ.α q) (Θ.σsSq q) d0 xt (o q) +
          angleLogLikelihood (θhat_t q) xt (o q) Θ.σθSq) :=
  rfl

/-- PADP pairwise continuity energy `ψ_{t,q}(x_{t-1}, x_t)` for AP `q` from Equation (11)
(`eq:padp_pairwise_energy`, `main.tex:514-540`):
`ψ_{t,q}(x_{t-1}, x_t) = (g_{t,t-1,q} - γ_{1,q} d_t)^2 / (2 (γ_{2,q} d_t + σ_{0,q}^2)) +
(1/2) log(γ_{2,q} d_t + σ_{0,q}^2)`, where `d_t = ‖x_t - x_{t-1}‖_2`. -/
@[expose] noncomputable def padpPairwiseEnergy (g γ1q γ2q σ0qSq : ℝ)
    (xPrev xCurr : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let dt := ‖xCurr - xPrev‖
  let var := padpSurrogateVariance γ2q dt σ0qSq
  (g - γ1q * dt) ^ 2 / (2 * var) + (1 / 2 : ℝ) * Real.log var

lemma padpPairwiseEnergy_def (g γ1q γ2q σ0qSq : ℝ)
    (xPrev xCurr : EuclideanSpace ℝ (Fin 2)) :
    padpPairwiseEnergy g γ1q γ2q σ0qSq xPrev xCurr =
      (g - γ1q * ‖xCurr - xPrev‖) ^ 2 /
          (2 * padpSurrogateVariance γ2q ‖xCurr - xPrev‖ σ0qSq) +
        (1 / 2 : ℝ) * Real.log (padpSurrogateVariance γ2q ‖xCurr - xPrev‖ σ0qSq) :=
  rfl

/-- For `γ_{2,q} > 0` and `σ_{0,q}^2 > 0`, the PADP pairwise energy is bounded below by its
log-variance normalization floor `(1/2) log(γ_{2,q} ‖x_t - x_{t-1}‖_2 + σ_{0,q}^2)`, and attains
this minimum when the observed PADP distance `g_{t,t-1,q}` matches the surrogate prediction
`γ_{1,q} ‖x_t - x_{t-1}‖_2`. -/
theorem padpPairwiseEnergy_ge_at_surrogate (g γ1q : ℝ) {γ2q σ0qSq : ℝ}
    (hγ2 : 0 < γ2q) (hσ0 : 0 < σ0qSq) (xPrev xCurr : EuclideanSpace ℝ (Fin 2)) :
    padpPairwiseEnergy (γ1q * ‖xCurr - xPrev‖) γ1q γ2q σ0qSq xPrev xCurr ≤
      padpPairwiseEnergy g γ1q γ2q σ0qSq xPrev xCurr := by
  rw [padpPairwiseEnergy_def, padpPairwiseEnergy_def]
  have hvar : 0 < padpSurrogateVariance γ2q ‖xCurr - xPrev‖ σ0qSq :=
    padpSurrogateVariance_pos hγ2 (norm_nonneg _) hσ0
  have hnonneg :
      0 ≤ (g - γ1q * ‖xCurr - xPrev‖) ^ 2 /
        (2 * padpSurrogateVariance γ2q ‖xCurr - xPrev‖ σ0qSq) :=
    div_nonneg (sq_nonneg _) (by positivity)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add]
  linarith

@[simp]
theorem padpPairwiseEnergy_at_surrogate (γ1q γ2q σ0qSq : ℝ)
    (xPrev xCurr : EuclideanSpace ℝ (Fin 2)) :
    padpPairwiseEnergy (γ1q * ‖xCurr - xPrev‖) γ1q γ2q σ0qSq xPrev xCurr =
      (1 / 2 : ℝ) * Real.log (γ2q * ‖xCurr - xPrev‖ + σ0qSq) := by
  simp [padpPairwiseEnergy_def]

/-- Spatially regularized Bayesian trajectory inference objective `𝒥(𝒳_T, Θ_p)` from Equation (12)
(`eq:P0_revised`, `main.tex:551-571`) over a trajectory `x : Fin (m + 1) → Fin N` of length
`T = m + 1` on the spatial graph nodes `p : Fin N → ℝ^2`:
`𝒥(𝒳_T, Θ_p) = ∑_{t=1}^T ℓ_t(x_t) + ∑_{t=2}^T log ℙ(x_t | x_{t-1}) -
η ∑_{t=2}^T ∑_{q=1}^Q ψ_{t,q}(x_{t-1}, x_t)` (evaluated along feasible trajectories; see
`regularizedObjectiveWithBot` for the `-∞` guard on infeasible transitions). -/
@[expose] noncomputable def regularizedObjective {N Q m : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm σm d0 η : ℝ) (σ0Sq : Fin Q → ℝ)
    (Θ : PropagationParams Q)
    (r : Fin (m + 1) → Fin Q → ℝ)
    (θhat : Fin (m + 1) → Fin Q → ℝ)
    (g : Fin m → Fin Q → ℝ)
    (x : Fin (m + 1) → Fin N) : ℝ :=
  (∑ t : Fin (m + 1), emissionScore o d0 Θ (r t) (θhat t) (p (x t))) +
    (∑ t : Fin m,
      Real.log (transitionProb p walkableRegion Dm σm (x t.castSucc) (x t.succ))) -
    η * ∑ t : Fin m, ∑ q : Fin Q,
      padpPairwiseEnergy (g t q) (Θ.γ1 q) (Θ.γ2 q) (σ0Sq q)
        (p (x t.castSucc)) (p (x t.succ))

lemma regularizedObjective_def {N Q m : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm σm d0 η : ℝ) (σ0Sq : Fin Q → ℝ)
    (Θ : PropagationParams Q)
    (r : Fin (m + 1) → Fin Q → ℝ)
    (θhat : Fin (m + 1) → Fin Q → ℝ)
    (g : Fin m → Fin Q → ℝ)
    (x : Fin (m + 1) → Fin N) :
    regularizedObjective p o walkableRegion Dm σm d0 η σ0Sq Θ r θhat g x =
      (∑ t : Fin (m + 1), emissionScore o d0 Θ (r t) (θhat t) (p (x t))) +
        (∑ t : Fin m,
          Real.log (transitionProb p walkableRegion Dm σm (x t.castSucc) (x t.succ))) -
        η * ∑ t : Fin m, ∑ q : Fin Q,
          padpPairwiseEnergy (g t q) (Θ.γ1 q) (Θ.γ2 q) (σ0Sq q)
            (p (x t.castSucc)) (p (x t.succ)) :=
  rfl

/-- Unregularized trajectory objective (`η = 0`) used for coarse trajectory initialization in
Equation (13) (`main.tex:586-599`). -/
@[expose] noncomputable def unregularizedObjective {N Q m : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm σm d0 : ℝ)
    (Θ : PropagationParams Q)
    (r : Fin (m + 1) → Fin Q → ℝ)
    (θhat : Fin (m + 1) → Fin Q → ℝ)
    (x : Fin (m + 1) → Fin N) : ℝ :=
  (∑ t : Fin (m + 1), emissionScore o d0 Θ (r t) (θhat t) (p (x t))) +
    ∑ t : Fin m,
      Real.log (transitionProb p walkableRegion Dm σm (x t.castSucc) (x t.succ))

lemma unregularizedObjective_def {N Q m : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm σm d0 : ℝ)
    (Θ : PropagationParams Q)
    (r : Fin (m + 1) → Fin Q → ℝ)
    (θhat : Fin (m + 1) → Fin Q → ℝ)
    (x : Fin (m + 1) → Fin N) :
    unregularizedObjective p o walkableRegion Dm σm d0 Θ r θhat x =
      (∑ t : Fin (m + 1), emissionScore o d0 Θ (r t) (θhat t) (p (x t))) +
        ∑ t : Fin m,
          Real.log (transitionProb p walkableRegion Dm σm (x t.castSucc) (x t.succ)) :=
  rfl

/-- At `η = 0`, the spatially regularized Bayesian objective `regularizedObjective` reduces
identically to the unregularized initialization objective `unregularizedObjective` of
Equation (13) (`main.tex:586-599`). -/
@[simp]
theorem regularizedObjective_zero_eta {N Q m : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm σm d0 : ℝ) (σ0Sq : Fin Q → ℝ)
    (Θ : PropagationParams Q)
    (r : Fin (m + 1) → Fin Q → ℝ)
    (θhat : Fin (m + 1) → Fin Q → ℝ)
    (g : Fin m → Fin Q → ℝ)
    (x : Fin (m + 1) → Fin N) :
    regularizedObjective p o walkableRegion Dm σm d0 0 σ0Sq Θ r θhat g x =
      unregularizedObjective p o walkableRegion Dm σm d0 Θ r θhat x := by
  simp [regularizedObjective_def, unregularizedObjective_def]

/-- Feasibility-guarded `WithBot ℝ` extension of `regularizedObjective` (Equation (12)), returning
`⊥` (`-∞`) whenever any transition `(x_{t}, x_{t+1}) ∉ ℰ` has `P_{x_t, x_{t+1}} = 0`, preventing
Mathlib's `Real.log 0 = 0` totalization from favoring infeasible jumps. -/
@[expose] noncomputable def regularizedObjectiveWithBot {N Q m : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm σm d0 η : ℝ) (σ0Sq : Fin Q → ℝ)
    (Θ : PropagationParams Q)
    (r : Fin (m + 1) → Fin Q → ℝ)
    (θhat : Fin (m + 1) → Fin Q → ℝ)
    (g : Fin m → Fin Q → ℝ)
    (x : Fin (m + 1) → Fin N) : WithBot ℝ :=
  by
    classical
    exact if IsFeasibleTrajectory p walkableRegion Dm x then
      (regularizedObjective p o walkableRegion Dm σm d0 η σ0Sq Θ r θhat g x : ℝ)
    else ⊥

lemma regularizedObjectiveWithBot_def {N Q m : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm σm d0 η : ℝ) (σ0Sq : Fin Q → ℝ)
    (Θ : PropagationParams Q)
    (r : Fin (m + 1) → Fin Q → ℝ)
    (θhat : Fin (m + 1) → Fin Q → ℝ)
    (g : Fin m → Fin Q → ℝ)
    (x : Fin (m + 1) → Fin N) :
    regularizedObjectiveWithBot p o walkableRegion Dm σm d0 η σ0Sq Θ r θhat g x =
      (by
        classical
        exact if IsFeasibleTrajectory p walkableRegion Dm x then
          (regularizedObjective p o walkableRegion Dm σm d0 η σ0Sq Θ r θhat g x : ℝ)
        else ⊥) :=
  rfl

theorem regularizedObjectiveWithBot_of_feasible {N Q m : ℕ}
    {p : Fin N → EuclideanSpace ℝ (Fin 2)}
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    {walkableRegion : Set (EuclideanSpace ℝ (Fin 2))}
    {Dm : ℝ} (σm d0 η : ℝ) (σ0Sq : Fin Q → ℝ)
    (Θ : PropagationParams Q)
    (r : Fin (m + 1) → Fin Q → ℝ)
    (θhat : Fin (m + 1) → Fin Q → ℝ)
    (g : Fin m → Fin Q → ℝ)
    {x : Fin (m + 1) → Fin N} (hx : IsFeasibleTrajectory p walkableRegion Dm x) :
    regularizedObjectiveWithBot p o walkableRegion Dm σm d0 η σ0Sq Θ r θhat g x =
      (regularizedObjective p o walkableRegion Dm σm d0 η σ0Sq Θ r θhat g x : ℝ) := by
  classical
  rw [regularizedObjectiveWithBot_def]
  simp only [hx, ↓reduceIte]

theorem regularizedObjectiveWithBot_of_not_feasible {N Q m : ℕ}
    {p : Fin N → EuclideanSpace ℝ (Fin 2)}
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    {walkableRegion : Set (EuclideanSpace ℝ (Fin 2))}
    {Dm : ℝ} (σm d0 η : ℝ) (σ0Sq : Fin Q → ℝ)
    (Θ : PropagationParams Q)
    (r : Fin (m + 1) → Fin Q → ℝ)
    (θhat : Fin (m + 1) → Fin Q → ℝ)
    (g : Fin m → Fin Q → ℝ)
    {x : Fin (m + 1) → Fin N} (hx : ¬ IsFeasibleTrajectory p walkableRegion Dm x) :
    regularizedObjectiveWithBot p o walkableRegion Dm σm d0 η σ0Sq Θ r θhat g x = ⊥ := by
  classical
  rw [regularizedObjectiveWithBot_def]
  simp only [hx, ↓reduceIte]

/-- Feasibility-guarded `WithBot ℝ` extension of the unregularized initialization objective
(Equation (13)). -/
@[expose] noncomputable def unregularizedObjectiveWithBot {N Q m : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm σm d0 : ℝ)
    (Θ : PropagationParams Q)
    (r : Fin (m + 1) → Fin Q → ℝ)
    (θhat : Fin (m + 1) → Fin Q → ℝ)
    (x : Fin (m + 1) → Fin N) : WithBot ℝ :=
  by
    classical
    exact if IsFeasibleTrajectory p walkableRegion Dm x then
      (unregularizedObjective p o walkableRegion Dm σm d0 Θ r θhat x : ℝ)
    else ⊥

theorem unregularizedObjectiveWithBot_of_feasible {N Q m : ℕ}
    {p : Fin N → EuclideanSpace ℝ (Fin 2)}
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    {walkableRegion : Set (EuclideanSpace ℝ (Fin 2))}
    {Dm : ℝ} (σm d0 : ℝ)
    (Θ : PropagationParams Q)
    (r : Fin (m + 1) → Fin Q → ℝ)
    (θhat : Fin (m + 1) → Fin Q → ℝ)
    {x : Fin (m + 1) → Fin N} (hx : IsFeasibleTrajectory p walkableRegion Dm x) :
    unregularizedObjectiveWithBot p o walkableRegion Dm σm d0 Θ r θhat x =
      (unregularizedObjective p o walkableRegion Dm σm d0 Θ r θhat x : ℝ) := by
  classical
  unfold unregularizedObjectiveWithBot
  simp only [hx, ↓reduceIte]

theorem unregularizedObjectiveWithBot_of_not_feasible {N Q m : ℕ}
    {p : Fin N → EuclideanSpace ℝ (Fin 2)}
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    {walkableRegion : Set (EuclideanSpace ℝ (Fin 2))}
    {Dm : ℝ} (σm d0 : ℝ)
    (Θ : PropagationParams Q)
    (r : Fin (m + 1) → Fin Q → ℝ)
    (θhat : Fin (m + 1) → Fin Q → ℝ)
    {x : Fin (m + 1) → Fin N} (hx : ¬ IsFeasibleTrajectory p walkableRegion Dm x) :
    unregularizedObjectiveWithBot p o walkableRegion Dm σm d0 Θ r θhat x = ⊥ := by
  classical
  unfold unregularizedObjectiveWithBot
  simp only [hx, ↓reduceIte]

@[simp]
theorem regularizedObjectiveWithBot_zero_eta {N Q m : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm σm d0 : ℝ) (σ0Sq : Fin Q → ℝ)
    (Θ : PropagationParams Q)
    (r : Fin (m + 1) → Fin Q → ℝ)
    (θhat : Fin (m + 1) → Fin Q → ℝ)
    (g : Fin m → Fin Q → ℝ)
    (x : Fin (m + 1) → Fin N) :
    regularizedObjectiveWithBot p o walkableRegion Dm σm d0 0 σ0Sq Θ r θhat g x =
      unregularizedObjectiveWithBot p o walkableRegion Dm σm d0 Θ r θhat x := by
  classical
  by_cases hx : IsFeasibleTrajectory p walkableRegion Dm x
  · rw [regularizedObjectiveWithBot_of_feasible o σm d0 0 σ0Sq Θ r θhat g hx,
      unregularizedObjectiveWithBot_of_feasible o σm d0 Θ r θhat hx,
      regularizedObjective_zero_eta]
  · rw [regularizedObjectiveWithBot_of_not_feasible o σm d0 0 σ0Sq Θ r θhat g hx,
      unregularizedObjectiveWithBot_of_not_feasible o σm d0 Θ r θhat hx]

end Papers.arxiv_2605_11037
