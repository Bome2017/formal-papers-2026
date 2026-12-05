module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan T. R. Rosenman, Kristen B. Hunter,
   "Adaptive Experimental Design Using Shrinkage Estimators", arXiv:2602.07404 (v2),
   https://arxiv.org/abs/2602.07404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2602_07404.Domination
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Statistics.Estimation.JamesStein.QuadraticRatioMoments
import PaperLib.Statistics.Estimation.JamesStein.SteinRisk
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Bock Null-Signal Risk and Bao–Kan Univariate Integral Representations

Formalizes the exact null-signal risk identity `eq:bockApproxRisk` (Appendix F `sec:proofBockRisk`
of Lemma 5) for Bock's shrinkage estimator at zero signal `τ = 0` and its strict monotonicity in the
effective dimension `tildeP S`, together with the Bao–Kan univariate integral representations
(`eq:integrals1`) of Section 5.1 for general signal vector `τ` under any positive definite
covariance matrix `S`.

## Main declarations

* `Papers.«arxiv-2602.07404».bockNullRiskFactor`: null-signal risk multiplier
  `1 - 2 (p - 2) / K + (p - 2)^2 / (K (K - 2))`.
* `Papers.«arxiv-2602.07404».map_inner_inv_multivariateGaussian_zero`,
  `Papers.«arxiv-2602.07404».integral_inv_inner_inv_zero`,
  `Papers.«arxiv-2602.07404».integral_norm_sq_div_inner_inv_sq_zero`,
  `Papers.«arxiv-2602.07404».gaussianRisk_bockEstimator_zero`: chi-squared law of
  `⟪x, S⁻¹ x⟫`, exact null-signal moments, and `eq:bockApproxRisk`.
* `Papers.«arxiv-2602.07404».hasDerivAt_bockNullRiskFactor`,
  `Papers.«arxiv-2602.07404».bockNullRiskFactor_strictAntiOn`,
  `Papers.«arxiv-2602.07404».gaussianRisk_bockEstimator_zero_strictAnti_tildeP`: derivative and
  strict monotonicity in `tildeP S` on `(-∞, K]`.
* `Papers.«arxiv-2602.07404».bockRatioIntegrand`, `Papers.«arxiv-2602.07404».bockInvQuadIntegrand`,
  `Papers.«arxiv-2602.07404».bockRatioIntegral1`, `Papers.«arxiv-2602.07404».bockInvQuadIntegral`,
  `Papers.«arxiv-2602.07404».integrableOn_t_pow_one_add_rpow`,
  `Papers.«arxiv-2602.07404».integrableOn_bockInvQuadIntegrand`,
  `Papers.«arxiv-2602.07404».integrableOn_bockRatioIntegrand`: Bao–Kan univariate integrands,
  improper integrals on `(0, ∞)`, and `IntegrableOn` bounds.
* `Papers.«arxiv-2602.07404».integral_inv_inner_inv_eq_integral_Ioi`,
  `Papers.«arxiv-2602.07404».integral_norm_sq_div_inner_inv_sq_eq_integral_Ioi`,
  `Papers.«arxiv-2602.07404».gaussianRisk_bockEstimator_eq_integral_Ioi`: univariate integral
  representations (`eq:integrals1`) for arbitrary `τ` and positive definite `S`.

## Source correspondence

Corresponds to `arXiv:2602.07404v2` (`revision_v2.tex`):
* Appendix F (`sec:proofBockRisk`, `eq:bockApproxRisk`, `revision_v2.tex:1351–1375`).
* Section 5.1 (`sec:effRisk`, `eq:integrals1`, `revision_v2.tex:848–855`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07404

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Whitening Helpers for Positive Definite Covariances -/

section WhiteningHelpers

private lemma toEuclideanLin_mul_apply {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) :
    (1 : Matrix (Fin K) (Fin K) ℝ).toEuclideanLin x = x := by
  ext i; simp

private lemma continuous_toEuclideanLin {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    Continuous A.toEuclideanLin :=
  A.toEuclideanLin.toContinuousLinearMap.continuous

private lemma inner_toEuclideanLin_self_eq {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    ‖A.toEuclideanLin x‖ ^ 2 = ⟪x, (Aᵀ * A).toEuclideanLin x⟫ := by
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply]

private lemma cfc_sqrt_isHermitian {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} :
    (CFC.sqrt S).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian

private lemma cfc_sqrt_det_ne_zero {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).det ≠ 0 := by
  have hdet : (CFC.sqrt S).det = √S.det := by simpa using hS.posSemidef.det_sqrt
  rw [hdet]; exact (Real.sqrt_pos.mpr hS.det_pos).ne'

private lemma map_cfc_sqrt_multivariateGaussian_one {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosDef) (η : EuclideanSpace ℝ (Fin K)) :
    (multivariateGaussian η 1).map (CFC.sqrt S).toEuclideanLin =
      multivariateGaussian ((CFC.sqrt S).toEuclideanLin η) S := by
  have hRRt : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := hS.posSemidef.sqrt_mul_transpose_sqrt
  simpa [hRRt] using
    TauCeti.Probability.map_affine_multivariateGaussian η Matrix.PosSemidef.one (CFC.sqrt S) 0

private lemma cfc_sqrt_apply_inv {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef)
    (τ : EuclideanSpace ℝ (Fin K)) :
    (CFC.sqrt S).toEuclideanLin ((CFC.sqrt S)⁻¹.toEuclideanLin τ) = τ := by
  simpa [Matrix.toEuclideanCLM_apply] using
    Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (cfc_sqrt_det_ne_zero hS) τ

private lemma norm_sq_cfc_sqrt_apply {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef)
    (w : EuclideanSpace ℝ (Fin K)) :
    ‖(CFC.sqrt S).toEuclideanLin w‖ ^ 2 = ⟪w, S.toEuclideanLin w⟫ := by
  rw [inner_toEuclideanLin_self_eq, cfc_sqrt_isHermitian.isSymm.eq,
    CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]

private lemma inner_inv_cfc_sqrt_apply {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef)
    (w : EuclideanSpace ℝ (Fin K)) :
    ⟪(CFC.sqrt S).toEuclideanLin w, S⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin w)⟫ =
      ‖w‖ ^ 2 := by
  let R : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt S
  have hR_det : IsUnit R.det := isUnit_iff_ne_zero.mpr (cfc_sqrt_det_ne_zero hS)
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hSinv : S⁻¹ = R⁻¹ * R⁻¹ := by rw [← hRR, Matrix.mul_inv_rev]
  have hprod : Rᵀ * S⁻¹ * R = 1 := by
    rw [cfc_sqrt_isHermitian.isSymm.eq, hSinv]
    calc R * (R⁻¹ * R⁻¹) * R
        = (R * R⁻¹) * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [Matrix.mul_nonsing_inv _ hR_det, Matrix.nonsing_inv_mul _ hR_det]
      _ = 1 := Matrix.one_mul 1
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply,
    ← toEuclideanLin_mul_apply, hprod, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]

private lemma norm_sq_cfc_sqrt_inv_apply {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef)
    (τ : EuclideanSpace ℝ (Fin K)) :
    ‖(CFC.sqrt S)⁻¹.toEuclideanLin τ‖ ^ 2 = snr S τ :=
  (ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS τ).symm

private lemma inner_cfc_sqrt_inv_apply_self {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosDef) (τ : EuclideanSpace ℝ (Fin K)) :
    ⟪(CFC.sqrt S)⁻¹.toEuclideanLin τ, S.toEuclideanLin ((CFC.sqrt S)⁻¹.toEuclideanLin τ)⟫ =
      ‖τ‖ ^ 2 := by
  rw [← norm_sq_cfc_sqrt_apply hS ((CFC.sqrt S)⁻¹.toEuclideanLin τ), cfc_sqrt_apply_inv hS τ]

private lemma map_cfc_sqrt_multivariateGaussian_zero {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosDef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) 1).map (CFC.sqrt S).toEuclideanLin =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) S := by
  simpa only [map_zero] using
    map_cfc_sqrt_multivariateGaussian_one hS (0 : EuclideanSpace ℝ (Fin K))

private lemma aestronglyMeasurable_norm_sq_div_inner_inv_sq {K : ℕ}
    (S : Matrix (Fin K) (Fin K) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin K))) :
    AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖ ^ 2 / ⟪x, S⁻¹.toEuclideanLin x⟫ ^ 2) μ :=
  (((continuous_norm.pow 2).measurable).div
    (((continuous_id.inner (continuous_toEuclideanLin S⁻¹)).measurable).pow_const
      2)).aestronglyMeasurable

end WhiteningHelpers

/-! ### 2. Lemma 5: Null-Signal Risk of Bock's Estimator and Monotonicity -/

section BockNullRisk

/-- Null-signal risk factor `1 - 2 (p - 2) / K + (p - 2) ^ 2 / (K * (K - 2))` in Lemma 5
(`eq:bockApproxRisk`). -/
def bockNullRiskFactor (K : ℕ) (p : ℝ) : ℝ :=
  1 - 2 * (p - 2) / (K : ℝ) + (p - 2) ^ 2 / ((K : ℝ) * ((K : ℝ) - 2))

/-- Unfolding identity for `bockNullRiskFactor`. -/
theorem bockNullRiskFactor_def (K : ℕ) (p : ℝ) :
    bockNullRiskFactor K p =
      1 - 2 * (p - 2) / (K : ℝ) + (p - 2) ^ 2 / ((K : ℝ) * ((K : ℝ) - 2)) := by
  rfl

/-- Under `multivariateGaussian 0 S` with positive definite `S`, the Mahalanobis quadratic form
`⟪x, S⁻¹ x⟫` follows the chi-squared distribution with `K` degrees of freedom. -/
theorem map_inner_inv_multivariateGaussian_zero {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosDef) :
    (multivariateGaussian 0 S).map
        (fun x : EuclideanSpace ℝ (Fin K) ↦ ⟪x, S⁻¹.toEuclideanLin x⟫) =
      TauCeti.Probability.chiSquaredMeasure K := by
  have hcontSinv : Continuous S⁻¹.toEuclideanLin := continuous_toEuclideanLin S⁻¹
  rw [← map_cfc_sqrt_multivariateGaussian_zero hS,
    Measure.map_map (by fun_prop) (continuous_toEuclideanLin (CFC.sqrt S)).measurable]
  have hcomp :
      (fun w : EuclideanSpace ℝ (Fin K) ↦
          ⟪(CFC.sqrt S).toEuclideanLin w, S⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin w)⟫) =
        fun w : EuclideanSpace ℝ (Fin K) ↦ ‖w‖ ^ 2 :=
    funext (inner_inv_cfc_sqrt_apply hS)
  change (multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) 1).map
      (fun w ↦
        ⟪(CFC.sqrt S).toEuclideanLin w, S⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin w)⟫) = _
  rw [hcomp, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hnorm :
      (fun w : EuclideanSpace ℝ (Fin K) ↦ ‖w‖ ^ 2) ∘ (WithLp.toLp 2 : (Fin K → ℝ) → _) =
        fun z : Fin K → ℝ ↦ ∑ i : Fin K, z i ^ 2 :=
    funext fun z ↦ EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 z)
  rw [hnorm]
  simpa [PiLp.zero_apply] using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin K) 1

/-- Exact inverse Mahalanobis moment `E[(⟪x, S⁻¹ x⟫)⁻¹] = (K - 2)⁻¹` at `τ = 0` for `2 < K`. -/
theorem integral_inv_inner_inv_zero {K : ℕ} (hK : 2 < K) {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ (Fin K), (⟪x, S⁻¹.toEuclideanLin x⟫)⁻¹
        ∂(multivariateGaussian 0 S) =
      ((K : ℝ) - 2)⁻¹ := by
  have hcontSinv : Continuous S⁻¹.toEuclideanLin := continuous_toEuclideanLin S⁻¹
  rw [← map_cfc_sqrt_multivariateGaussian_zero hS,
    integral_map (continuous_toEuclideanLin (CFC.sqrt S)).measurable.aemeasurable (by fun_prop)]
  simp_rw [inner_inv_cfc_sqrt_apply hS]
  simpa using PaperLib.ProbabilityTheory.integral_inv_norm_sq_multivariateGaussian_zero
    (ι := Fin K) (by simp; omega)

/-- Exact null-signal quadratic ratio moment `E[‖x‖ ^ 2 / ⟪x, S⁻¹ x⟫ ^ 2] = Tr(S) / (K (K - 2))`
for `2 < K`. -/
theorem integral_norm_sq_div_inner_inv_sq_zero {K : ℕ} (hK : 2 < K) {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ (Fin K), ‖x‖ ^ 2 / ⟪x, S⁻¹.toEuclideanLin x⟫ ^ 2
        ∂(multivariateGaussian 0 S) =
      S.trace / ((K : ℝ) * ((K : ℝ) - 2)) := by
  rw [← map_cfc_sqrt_multivariateGaussian_zero hS,
    integral_map (continuous_toEuclideanLin (CFC.sqrt S)).measurable.aemeasurable
      (aestronglyMeasurable_norm_sq_div_inner_inv_sq S _)]
  have hintegrand (w : EuclideanSpace ℝ (Fin K)) :
      ‖(CFC.sqrt S).toEuclideanLin w‖ ^ 2 /
          ⟪(CFC.sqrt S).toEuclideanLin w, S⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin w)⟫ ^ 2 =
        ⟪w, S.toEuclideanLin w⟫ / ‖w‖ ^ 4 := by
    rw [norm_sq_cfc_sqrt_apply hS w, inner_inv_cfc_sqrt_apply hS w]
    ring
  simp_rw [hintegrand]
  simpa using
    PaperLib.ProbabilityTheory.integral_inner_div_norm_pow_four_multivariateGaussian_zero_one
      (ι := Fin K) (by simp; omega) S

/-- **Lemma 5 (`eq:bockApproxRisk`)**: for `2 < K` and positive definite `S`, the null-signal risk
of Bock's estimator at `τ = 0` equals `S.trace * bockNullRiskFactor K (tildeP S)`. -/
theorem gaussianRisk_bockEstimator_zero {K : ℕ} (hK : 2 < K) {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosDef) :
    gaussianRisk S (bockEstimator S) 0 = S.trace * bockNullRiskFactor K (tildeP S) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK2 : (K : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  rw [gaussianRisk_bockEstimator (by omega : 3 ≤ K) hS 0,
    integral_norm_sq_div_inner_inv_sq_zero hK hS, integral_inv_inner_inv_zero hK hS,
    bockNullRiskFactor_def]
  field_simp [hK0, hK2]
  ring

/-- Derivative of `bockNullRiskFactor K` for `2 < K`:
`(d/dp) bockNullRiskFactor K p = 2 * (p - K) / (K * (K - 2))`. -/
theorem hasDerivAt_bockNullRiskFactor {K : ℕ} (hK : 2 < K) (p : ℝ) :
    HasDerivAt (bockNullRiskFactor K) (2 * (p - (K : ℝ)) / ((K : ℝ) * ((K : ℝ) - 2))) p := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK2 : (K : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hfun : bockNullRiskFactor K = fun x : ℝ ↦
      1 - (2 / (K : ℝ)) * (x - 2) + (1 / ((K : ℝ) * ((K : ℝ) - 2))) * (x - 2) ^ 2 := by
    funext x
    rw [bockNullRiskFactor_def]
    ring
  rw [hfun]
  have hx : HasDerivAt (fun x : ℝ ↦ x - 2) 1 p := (hasDerivAt_id p).sub_const 2
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - (2 / (K : ℝ)) * (x - 2)) (-(2 / (K : ℝ))) p := by
    simpa using (hx.const_mul (2 / (K : ℝ))).const_sub 1
  have hsq : HasDerivAt (fun x : ℝ ↦ (1 / ((K : ℝ) * ((K : ℝ) - 2))) * (x - 2) ^ 2)
      ((1 / ((K : ℝ) * ((K : ℝ) - 2))) * (2 * (p - 2) ^ 1 * 1)) p :=
    (hx.pow 2).const_mul (1 / ((K : ℝ) * ((K : ℝ) - 2)))
  convert hlin.add hsq using 1
  field_simp [hK0, hK2]
  ring

/-- For `2 < K`, `bockNullRiskFactor K` is strictly decreasing on `(-∞, K]`. -/
theorem bockNullRiskFactor_strictAntiOn {K : ℕ} (hK : 2 < K) :
    StrictAntiOn (bockNullRiskFactor K) (Set.Iic (K : ℝ)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (0 : ℝ) < (K : ℝ) - 2 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  refine strictAntiOn_of_deriv_neg (convex_Iic (K : ℝ))
    (fun x _ ↦ (hasDerivAt_bockNullRiskFactor hK x).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Iic] at hx
  rw [(hasDerivAt_bockNullRiskFactor hK x).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (sub_neg.mpr (Set.mem_Iio.mp hx)))
    (mul_pos hKpos hK2)

/-- Under fixed trace `S₁.trace = S₂.trace` and `2 < K`, the null-signal risk of Bock's estimator
strictly decreases as `tildeP S` increases. -/
theorem gaussianRisk_bockEstimator_zero_strictAnti_tildeP {K : ℕ} (hK : 2 < K)
    {S₁ S₂ : Matrix (Fin K) (Fin K) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (htr : S₁.trace = S₂.trace) (hlt : tildeP S₁ < tildeP S₂) :
    gaussianRisk S₂ (bockEstimator S₂) 0 < gaussianRisk S₁ (bockEstimator S₁) 0 := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp (by omega)
  rw [gaussianRisk_bockEstimator_zero hK hS₁, gaussianRisk_bockEstimator_zero hK hS₂, ← htr]
  exact mul_lt_mul_of_pos_left
    (bockNullRiskFactor_strictAntiOn hK (tildeP_le_card hS₁.posSemidef)
      (tildeP_le_card hS₂.posSemidef) hlt)
    hS₁.trace_pos

end BockNullRisk

/-! ### 3. Section 5.1 Univariate Integral Representations -/

section UnivariateIntegrals

/-- Univariate integrand appearing in the Bao–Kan expectation
`E[‖x‖ ^ 2 / ⟪x, S⁻¹ x⟫ ^ 2]` (`eq:integrals1`). -/
def bockRatioIntegrand (K : ℕ) (trS normTauSq kappa t : ℝ) : ℝ :=
  (1 + 2 * t) ^ (-(K : ℝ) / 2) * Real.exp (-kappa * (t / (1 + 2 * t))) *
    (trS / (1 + 2 * t) + normTauSq / (1 + 2 * t) ^ 2) * t

/-- Unfolding identity for `bockRatioIntegrand`. -/
theorem bockRatioIntegrand_def (K : ℕ) (trS normTauSq kappa t : ℝ) :
    bockRatioIntegrand K trS normTauSq kappa t =
      (1 + 2 * t) ^ (-(K : ℝ) / 2) * Real.exp (-kappa * (t / (1 + 2 * t))) *
        (trS / (1 + 2 * t) + normTauSq / (1 + 2 * t) ^ 2) * t := by
  rfl

/-- Univariate integrand appearing in the Bao–Kan inverse quadratic expectation
`E[(⟪x, S⁻¹ x⟫)⁻¹]` (`eq:integrals1`). -/
def bockInvQuadIntegrand (K : ℕ) (kappa t : ℝ) : ℝ :=
  (1 + 2 * t) ^ (-(K : ℝ) / 2) * Real.exp (-kappa * (t / (1 + 2 * t)))

/-- Unfolding identity for `bockInvQuadIntegrand`. -/
theorem bockInvQuadIntegrand_def (K : ℕ) (kappa t : ℝ) :
    bockInvQuadIntegrand K kappa t =
      (1 + 2 * t) ^ (-(K : ℝ) / 2) * Real.exp (-kappa * (t / (1 + 2 * t))) := by
  rfl

/-- Univariate integral representation of `E[‖x‖ ^ 2 / ⟪x, S⁻¹ x⟫ ^ 2]` on `(0, ∞)`
(`eq:integrals1`). -/
def bockRatioIntegral1 (K : ℕ) (trS normTauSq kappa : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), bockRatioIntegrand K trS normTauSq kappa t

/-- Unfolding identity for `bockRatioIntegral1`. -/
theorem bockRatioIntegral1_def (K : ℕ) (trS normTauSq kappa : ℝ) :
    bockRatioIntegral1 K trS normTauSq kappa =
      ∫ t in Set.Ioi (0 : ℝ), bockRatioIntegrand K trS normTauSq kappa t := by
  rfl

/-- Univariate integral representation of `E[(⟪x, S⁻¹ x⟫)⁻¹]` on `(0, ∞)` (`eq:integrals1`). -/
def bockInvQuadIntegral (K : ℕ) (kappa : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), bockInvQuadIntegrand K kappa t

/-- Unfolding identity for `bockInvQuadIntegral`. -/
theorem bockInvQuadIntegral_def (K : ℕ) (kappa : ℝ) :
    bockInvQuadIntegral K kappa = ∫ t in Set.Ioi (0 : ℝ), bockInvQuadIntegrand K kappa t := by
  rfl

/-- Integrability of `t ^ n * (1 + 2 * t) ^ (-q)` on `(0, ∞)` whenever `(n : ℝ) + 1 < q`. -/
theorem integrableOn_t_pow_one_add_rpow (n : ℕ) {q : ℝ} (hq : (n : ℝ) + 1 < q) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * (1 + 2 * t) ^ (-q)) (Set.Ioi 0) := by
  let c : ℝ := (n : ℝ) - q
  have hc : c < -1 := by dsimp [c]; linarith
  have hshift : IntegrableOn (fun t : ℝ ↦ (t + 1 / 2) ^ c) (Set.Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt hc (by norm_num : -(1 / 2 : ℝ) < 0)
  have hdom : IntegrableOn (fun t : ℝ ↦ (2⁻¹ : ℝ) ^ n * (2 ^ c * (t + 1 / 2) ^ c))
      (Set.Ioi 0) :=
    (hshift.const_mul (2 ^ c)).const_mul ((2⁻¹ : ℝ) ^ n)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ n * (1 + 2 * t) ^ (-q)) (Set.Ioi 0) :=
    fun t ht ↦ by
      have h12t : (1 + 2 * t) ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
      exact ((continuous_pow n).continuousAt.mul
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow
          continuousAt_const (Or.inl h12t))).continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := Set.mem_Ioi.mp ht
  have h12t : 0 < 1 + 2 * t := by linarith
  have hnn : 0 ≤ t ^ n * (1 + 2 * t) ^ (-q) :=
    mul_nonneg (pow_nonneg ht0.le n) (Real.rpow_nonneg h12t.le _)
  have hle_lin : t ≤ 2⁻¹ * (1 + 2 * t) := by linarith
  have hle_pow : t ^ n ≤ (2⁻¹ : ℝ) ^ n * (1 + 2 * t) ^ n := by
    simpa [mul_pow] using pow_le_pow_left₀ ht0.le hle_lin n
  have hpow_merge : (1 + 2 * t) ^ n * (1 + 2 * t) ^ (-q) = (1 + 2 * t) ^ c := by
    rw [← Real.rpow_natCast (1 + 2 * t) n, ← Real.rpow_add h12t]
    rfl
  have hscale : (1 + 2 * t) ^ c = 2 ^ c * (t + 1 / 2) ^ c := by
    rw [show 1 + 2 * t = 2 * (t + 1 / 2) by ring, Real.mul_rpow zero_le_two (by linarith)]
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, ← hscale, ← hpow_merge, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle_pow (Real.rpow_nonneg h12t.le _)

/-- Integrability of `bockInvQuadIntegrand K kappa` on `(0, ∞)` for `2 < K` and `0 ≤ kappa`. -/
theorem integrableOn_bockInvQuadIntegrand {K : ℕ} (hK : 2 < K) {kappa : ℝ} (hkappa : 0 ≤ kappa) :
    IntegrableOn (bockInvQuadIntegrand K kappa) (Set.Ioi (0 : ℝ)) := by
  have hq : (0 : ℕ) + 1 < (K : ℝ) / 2 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ 0 * (1 + 2 * t) ^ (-((K : ℝ) / 2))) (Set.Ioi 0) :=
    integrableOn_t_pow_one_add_rpow 0 hq
  have hcont : ContinuousOn (fun t ↦ bockInvQuadIntegrand K kappa t) (Set.Ioi 0) := by
    simp_rw [bockInvQuadIntegrand_def]
    intro t ht
    have h12t : 1 + 2 * t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hc12 : ContinuousAt (fun s : ℝ ↦ 1 + 2 * s) t :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    exact ((hc12.rpow continuousAt_const (Or.inl h12t)).mul
      (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (continuousAt_id.div hc12 h12t)))).continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := Set.mem_Ioi.mp ht
  have h12t : 0 < 1 + 2 * t := by linarith
  have hexp_le : Real.exp (-kappa * (t / (1 + 2 * t))) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hkappa) (div_nonneg ht0.le h12t.le))
  rw [bockInvQuadIntegrand_def, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h12t.le _) (Real.exp_pos _).le)]
  simpa [pow_zero, one_mul, neg_div] using
    mul_le_of_le_one_right (Real.rpow_nonneg h12t.le _) hexp_le

/-- Integrability of `bockRatioIntegrand K trS normTauSq kappa` on `(0, ∞)` for `2 < K` and
`0 ≤ kappa`. -/
theorem integrableOn_bockRatioIntegrand {K : ℕ} (hK : 2 < K) (trS normTauSq : ℝ) {kappa : ℝ}
    (hkappa : 0 ≤ kappa) :
    IntegrableOn (bockRatioIntegrand K trS normTauSq kappa) (Set.Ioi (0 : ℝ)) := by
  have hq : ((1 : ℕ) : ℝ) + 1 < (K : ℝ) / 2 + 1 := by
    have : (2 : ℝ) < K := by exact_mod_cast hK
    linarith
  have hdom :
      IntegrableOn
        (fun t : ℝ ↦ (|trS| + |normTauSq|) * (t ^ 1 * (1 + 2 * t) ^ (-((K : ℝ) / 2 + 1))))
        (Set.Ioi 0) :=
    (integrableOn_t_pow_one_add_rpow 1 hq).const_mul (|trS| + |normTauSq|)
  have hcont :
      ContinuousOn (fun t ↦ bockRatioIntegrand K trS normTauSq kappa t) (Set.Ioi 0) := by
    simp_rw [bockRatioIntegrand_def]
    intro t ht
    have h12t : 1 + 2 * t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hc12 : ContinuousAt (fun s : ℝ ↦ 1 + 2 * s) t :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have hpow : ContinuousAt (fun s : ℝ ↦ (1 + 2 * s) ^ (-(K : ℝ) / 2)) t :=
      hc12.rpow continuousAt_const (Or.inl h12t)
    have hexp : ContinuousAt (fun s : ℝ ↦ Real.exp (-kappa * (s / (1 + 2 * s)))) t :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (continuousAt_id.div hc12 h12t))
    have hrat : ContinuousAt (fun s : ℝ ↦ trS / (1 + 2 * s) + normTauSq / (1 + 2 * s) ^ 2) t :=
      (continuousAt_const.div hc12 h12t).add
        (continuousAt_const.div (hc12.pow 2) (pow_ne_zero 2 h12t))
    exact (((hpow.mul hexp).mul hrat).mul continuousAt_id).continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := Set.mem_Ioi.mp ht
  have h12t : 1 ≤ 1 + 2 * t := by linarith
  have h12t_pos : 0 < 1 + 2 * t := by linarith
  have hexp_le : Real.exp (-kappa * (t / (1 + 2 * t))) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hkappa) (div_nonneg ht0.le h12t_pos.le))
  have hfrac : |trS / (1 + 2 * t) + normTauSq / (1 + 2 * t) ^ 2| ≤
      (|trS| + |normTauSq|) * (1 + 2 * t)⁻¹ := by
    have hsq : 1 + 2 * t ≤ (1 + 2 * t) ^ 2 := by nlinarith
    have hinv2 : ((1 + 2 * t) ^ 2)⁻¹ ≤ (1 + 2 * t)⁻¹ := inv_anti₀ h12t_pos hsq
    calc |trS / (1 + 2 * t) + normTauSq / (1 + 2 * t) ^ 2|
        ≤ |trS / (1 + 2 * t)| + |normTauSq / (1 + 2 * t) ^ 2| := abs_add_le _ _
      _ = |trS| * (1 + 2 * t)⁻¹ + |normTauSq| * ((1 + 2 * t) ^ 2)⁻¹ := by
          rw [abs_div, abs_div, abs_of_pos h12t_pos, abs_of_pos (sq_pos_of_pos h12t_pos),
            div_eq_mul_inv, div_eq_mul_inv]
      _ ≤ |trS| * (1 + 2 * t)⁻¹ + |normTauSq| * (1 + 2 * t)⁻¹ := by gcongr
      _ = (|trS| + |normTauSq|) * (1 + 2 * t)⁻¹ := by ring
  have hrpow : (1 + 2 * t) ^ (-(K : ℝ) / 2) * (1 + 2 * t)⁻¹ =
      (1 + 2 * t) ^ (-((K : ℝ) / 2 + 1)) := by
    rw [← Real.rpow_neg_one (1 + 2 * t), ← Real.rpow_add h12t_pos]
    congr 1; ring
  rw [bockRatioIntegrand_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg h12t_pos.le _), abs_of_pos (Real.exp_pos _),
    abs_of_pos ht0]
  calc (1 + 2 * t) ^ (-(K : ℝ) / 2) * Real.exp (-kappa * (t / (1 + 2 * t))) *
          |trS / (1 + 2 * t) + normTauSq / (1 + 2 * t) ^ 2| * t
      ≤ (1 + 2 * t) ^ (-(K : ℝ) / 2) * 1 * ((|trS| + |normTauSq|) * (1 + 2 * t)⁻¹) * t := by
        gcongr
    _ = (|trS| + |normTauSq|) * (t ^ 1 * ((1 + 2 * t) ^ (-(K : ℝ) / 2) * (1 + 2 * t)⁻¹)) := by
        ring
    _ = (|trS| + |normTauSq|) * (t ^ 1 * (1 + 2 * t) ^ (-((K : ℝ) / 2 + 1))) := by rw [hrpow]

/-- **Section 5.1 (`eq:integrals1`)**: Bao–Kan univariate integral representation of
`E[(⟪x, S⁻¹ x⟫)⁻¹]` under `multivariateGaussian τ S` for `2 < K` and positive definite `S`. -/
theorem integral_inv_inner_inv_eq_integral_Ioi {K : ℕ} (hK : 2 < K)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (τ : EuclideanSpace ℝ (Fin K)) :
    ∫ x : EuclideanSpace ℝ (Fin K), (⟪x, S⁻¹.toEuclideanLin x⟫)⁻¹
        ∂(multivariateGaussian τ S) =
      bockInvQuadIntegral K (snr S τ) := by
  let R : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt S
  let η : EuclideanSpace ℝ (Fin K) := R⁻¹.toEuclideanLin τ
  have hcontSinv : Continuous S⁻¹.toEuclideanLin := continuous_toEuclideanLin S⁻¹
  have hmap : (multivariateGaussian η 1).map R.toEuclideanLin = multivariateGaussian τ S := by
    rw [map_cfc_sqrt_multivariateGaussian_one hS η, cfc_sqrt_apply_inv hS τ]
  rw [← hmap, integral_map (continuous_toEuclideanLin R).measurable.aemeasurable (by fun_prop)]
  dsimp only [R]
  simp_rw [inner_inv_cfc_sqrt_apply hS]
  rw [PaperLib.ProbabilityTheory.integral_inv_norm_sq_eq_integral_Ioi_multivariateGaussian_one
    (ι := Fin K) (by simp; omega) η, bockInvQuadIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [bockInvQuadIntegrand_def, Fintype.card_fin, norm_sq_cfc_sqrt_inv_apply hS τ]

/-- **Section 5.1 (`eq:integrals1`)**: Bao–Kan univariate integral representation of
`E[‖x‖ ^ 2 / ⟪x, S⁻¹ x⟫ ^ 2]` under `multivariateGaussian τ S` for `2 < K` and positive definite
`S`. -/
theorem integral_norm_sq_div_inner_inv_sq_eq_integral_Ioi {K : ℕ} (hK : 2 < K)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (τ : EuclideanSpace ℝ (Fin K)) :
    ∫ x : EuclideanSpace ℝ (Fin K), ‖x‖ ^ 2 / ⟪x, S⁻¹.toEuclideanLin x⟫ ^ 2
        ∂(multivariateGaussian τ S) =
      bockRatioIntegral1 K S.trace (‖τ‖ ^ 2) (snr S τ) := by
  let R : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt S
  let η : EuclideanSpace ℝ (Fin K) := R⁻¹.toEuclideanLin τ
  have hmap : (multivariateGaussian η 1).map R.toEuclideanLin = multivariateGaussian τ S := by
    rw [map_cfc_sqrt_multivariateGaussian_one hS η, cfc_sqrt_apply_inv hS τ]
  rw [← hmap, integral_map (continuous_toEuclideanLin R).measurable.aemeasurable
    (aestronglyMeasurable_norm_sq_div_inner_inv_sq S _)]
  have hintegrand (w : EuclideanSpace ℝ (Fin K)) :
      ‖R.toEuclideanLin w‖ ^ 2 / ⟪R.toEuclideanLin w, S⁻¹.toEuclideanLin (R.toEuclideanLin w)⟫ ^ 2 =
        ⟪w, S.toEuclideanLin w⟫ / ‖w‖ ^ 4 := by
    rw [norm_sq_cfc_sqrt_apply hS w, inner_inv_cfc_sqrt_apply hS w]
    ring
  simp_rw [hintegrand]
  open PaperLib.ProbabilityTheory in
  rw [integral_inner_div_norm_pow_four_eq_integral_Ioi_multivariateGaussian_one
    (ι := Fin K) (by simp; omega) η S, bockRatioIntegral1_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [bockRatioIntegrand_def, Fintype.card_fin, norm_sq_cfc_sqrt_inv_apply hS τ,
    inner_cfc_sqrt_inv_apply_self hS τ]

/-- **Section 5.1**: Univariate integral formula for `gaussianRisk S (bockEstimator S) τ` for
`2 < K` and positive definite `S`. -/
theorem gaussianRisk_bockEstimator_eq_integral_Ioi {K : ℕ} (hK : 2 < K)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (τ : EuclideanSpace ℝ (Fin K)) :
    gaussianRisk S (bockEstimator S) τ =
      S.trace + (tildeP S ^ 2 - 4) * bockRatioIntegral1 K S.trace (‖τ‖ ^ 2) (snr S τ) -
        2 * (tildeP S - 2) * S.trace * bockInvQuadIntegral K (snr S τ) := by
  rw [gaussianRisk_bockEstimator (by omega : 3 ≤ K) hS τ,
    integral_norm_sq_div_inner_inv_sq_eq_integral_Ioi hK hS τ,
    integral_inv_inner_inv_eq_integral_Ioi hK hS τ]

end UnivariateIntegrals

end Papers.arxiv_2602_07404

end
