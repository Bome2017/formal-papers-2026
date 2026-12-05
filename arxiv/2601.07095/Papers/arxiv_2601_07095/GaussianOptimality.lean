module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Takumi Takahashi,
   "Score-Based VAMP with Fisher-Information-Based Onsager Correction", arXiv:2601.07095 (v1),
   https://arxiv.org/abs/2601.07095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Statistics.Bayesian.TiltedChannel
public import Papers.arxiv_2601_07095.Defs
public import TauCeti.Probability.Distributions.Gaussian.LowDimension

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Constructions.EuclideanSpace
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Scalar and Vector Gaussian Channel Optimality of Score-Based VAMP (`arXiv:2601.07095v1`)

Formalizes Section IV of Tadashi Wadayama and Takumi Takahashi, *"Score-Based VAMP with
Fisher-Information-Based Onsager Correction"* (`arXiv:2601.07095v1`,
`main.tex`, lines 924–1062) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Source correspondence

- Theorem 1 (, lines 939–950) & Section IV-B3 (lines 1007–1018):
  `scalarScVampFixedPoint`, `scVampStep_scalarScVampFixedPoint`,
  `scVampStep_scalarChannel_fixedPoint_iff`, `scVampTrajectory_scalarChannel_eq_fixedPoint`,
  `scVampStep_trueScalarChannel_fixedPoint_iff`, `scVampTrajectory_trueScalarChannel_eq_fixedPoint`,
  `mutualInfoRV_scalar_awgn`, `toReal_mutualInfoRV_scalar_awgn`,
  `scalar_gaussian_channel_scVamp_optimality`,
  `scalar_gaussian_channel_scVamp_trajectory_optimality`,
  `scalar_gaussian_channel_trueScore_fixedPoint_optimality`,
  `exists_scalar_gaussian_channel_scVamp_optimality`.
- Section IV-B1 (`\eqref{eq:linear_score}`, `\eqref{eq:linear_div}`, lines 955–984 & 1026–1036):
  `scalarChannelScoreA`, `scalarChannelFisherA`, `trueScalarScoreA`, `trueScalarFisherA`,
  `integral_gaussKernel_mul_gaussKernel`, `scoreFn_gaussKernel_likelihood`,
  `scoreFn_gaussKernel_likelihood_coord`, `densityFisherInfo_gaussKernel`,
  `toReal_locationFisherInfo_likelihood`, `onsagerCoeff_scalarChannelA`,
  `sisoUpdate_scalarChannelA_vOut`, `sisoUpdate_scalarChannelA_xOut`.
- Section IV-B2 (lines 985–1006 & 1038): `scalarChannelScoreB`, `scalarChannelFisherB`,
  `trueScalarScoreB`, `trueScalarFisherB`, `gaussianReal_conv_prior`,
  `map_realToEuclideanFin1_conv_prior`, `scoreFn_isotropicGaussianPDF`,
  `scoreFn_isotropicGaussianPDF_coord`, `densityFisherInfo_prior`,
  `toReal_locationFisherInfo_prior`, `onsagerCoeff_scalarChannelB`,
  `sisoUpdate_scalarChannelB_vOut`, `sisoUpdate_scalarChannelB_xOut`.
- Section IV-B4 (lines 1020–1048): `scalarScVampFixedPoint_posteriorMean`,
  `lmmseEstimator_scalar_channel`, `tiltedPosteriorMean_scalar_channel`,
  `gaussianCondMean_scalar_channel`, `scalarScVampFixedPoint_posteriorMean_consistency`.
- Remark 1 (lines 1049–1060): `hasLaw_vector_linear_gaussian_joint`, `gramEigenvalues_nonneg`,
  `toReal_mutualInfoRV_vector_linear_gaussian_det`,
  `toReal_mutualInfoRV_vector_linear_gaussian_sum_eigenvalues`,
  `vector_linear_gaussian_eigenmode_scVamp_optimality`,
  `exists_vector_linear_gaussian_mutualInfoRV`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Pointwise Convolution Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2601_07095
local notation:max "Evec" n:arg => EuclideanSpace ℝ (Fin n)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)

/-! ### 1. Analytical Scalar Gaussian Channel Modules (Likelihood and Prior) -/
section ScalarModules
private lemma map_single_gaussianReal_eq (v : ℝ) :
    (gaussianReal 0 v.toNNReal).map (EuclideanSpace.single (0 : Fin 1)) =
      multivariateGaussian 0 (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have h := (EuclideanSpace.multivariateGaussian_eq_map_single
    (0 : E₁) (v • (1 : Matrix (Fin 1) (Fin 1) ℝ))).symm
  rwa [show (0 : E₁) default = 0 by simp, show (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)) default default
    = v by simp, show (default : Fin 1) = 0 from rfl] at h
/-- Analytical conditional score `(sigma2 + vInA)⁻¹ • (y - xIn)` of Module A on `ℝ¹`. -/
noncomputable def scalarChannelScoreA (sigma2 : ℝ) (y xIn : E₁) (vInA : ℝ) : E₁ :=
  (sigma2 + vInA)⁻¹ • (y - xIn)
theorem scalarChannelScoreA_def (sigma2 : ℝ) (y xIn : E₁) (vInA : ℝ) :
    scalarChannelScoreA sigma2 y xIn vInA = (sigma2 + vInA)⁻¹ • (y - xIn) := by rfl
@[simp, grind =] theorem scalarChannelScoreA_apply (sigma2 : ℝ) (y xIn : E₁) (vInA : ℝ) :
    scalarChannelScoreA sigma2 y xIn vInA = (sigma2 + vInA)⁻¹ • (y - xIn) := by rfl
/-- Analytical conditional Fisher information `(sigma2 + vInA)⁻¹` of Module A. -/
noncomputable def scalarChannelFisherA (sigma2 vInA : ℝ) : ℝ := (sigma2 + vInA)⁻¹
theorem scalarChannelFisherA_def (sigma2 vInA : ℝ) :
    scalarChannelFisherA sigma2 vInA = (sigma2 + vInA)⁻¹ := by rfl
@[simp, grind =] theorem scalarChannelFisherA_apply (sigma2 vInA : ℝ) :
    scalarChannelFisherA sigma2 vInA = (sigma2 + vInA)⁻¹ := by rfl
/-- Analytical marginal score `-(P + vInB)⁻¹ • xIn` of Module B under prior variance `P`. -/
noncomputable def scalarChannelScoreB (P : ℝ) (xIn : E₁) (vInB : ℝ) : E₁ := -(P + vInB)⁻¹ • xIn
theorem scalarChannelScoreB_def (P : ℝ) (xIn : E₁) (vInB : ℝ) :
    scalarChannelScoreB P xIn vInB = -(P + vInB)⁻¹ • xIn := by rfl
@[simp, grind =] theorem scalarChannelScoreB_apply (P : ℝ) (xIn : E₁) (vInB : ℝ) :
    scalarChannelScoreB P xIn vInB = -(P + vInB)⁻¹ • xIn := by rfl
/-- Analytical marginal Fisher information `(P + vInB)⁻¹` of Module B under prior variance `P`. -/
noncomputable def scalarChannelFisherB (P vInB : ℝ) : ℝ := (P + vInB)⁻¹
theorem scalarChannelFisherB_def (P vInB : ℝ) :
    scalarChannelFisherB P vInB = (P + vInB)⁻¹ := by rfl
@[simp, grind =] theorem scalarChannelFisherB_apply (P vInB : ℝ) :
    scalarChannelFisherB P vInB = (P + vInB)⁻¹ := by rfl
/-- Density-driven conditional score `scoreFn (fun u ↦ gaussKernel 1 (sigma2 + vInA) u y) xIn`. -/
noncomputable def trueScalarScoreA (sigma2 : ℝ) (y xIn : E₁) (vInA : ℝ) : E₁ :=
  scoreFn (fun u ↦ gaussKernel 1 (sigma2 + vInA) u y) xIn
theorem trueScalarScoreA_def (sigma2 : ℝ) (y xIn : E₁) (vInA : ℝ) : trueScalarScoreA sigma2 y xIn
    vInA = scoreFn (fun u ↦ gaussKernel 1 (sigma2 + vInA) u y) xIn := by rfl
@[simp, grind =] theorem trueScalarScoreA_apply (sigma2 : ℝ) (y xIn : E₁) (vInA : ℝ) :
    trueScalarScoreA sigma2 y xIn vInA =
      scoreFn (fun u ↦ gaussKernel 1 (sigma2 + vInA) u y) xIn := by rfl
/-- Density-driven Fisher information `densityFisherInfo (gaussKernel 1 (sigma2 + vInA) · 0)`. -/
noncomputable def trueScalarFisherA (sigma2 vInA : ℝ) : ℝ :=
  densityFisherInfo (fun u : E₁ ↦ gaussKernel 1 (sigma2 + vInA) u 0)
theorem trueScalarFisherA_def (sigma2 vInA : ℝ) : trueScalarFisherA sigma2 vInA =
    densityFisherInfo (fun u : E₁ ↦ gaussKernel 1 (sigma2 + vInA) u 0) := by rfl
@[simp, grind =] theorem trueScalarFisherA_apply (sigma2 vInA : ℝ) : trueScalarFisherA sigma2 vInA =
    densityFisherInfo (fun u : E₁ ↦ gaussKernel 1 (sigma2 + vInA) u 0) := by rfl
/-- Density-driven marginal score `scoreFn (isotropicGaussianPDF (P + vInB)) xIn` of Module B. -/
noncomputable def trueScalarScoreB (P : ℝ) (xIn : E₁) (vInB : ℝ) : E₁ :=
  scoreFn (isotropicGaussianPDF (P + vInB)) xIn
theorem trueScalarScoreB_def (P : ℝ) (xIn : E₁) (vInB : ℝ) :
    trueScalarScoreB P xIn vInB = scoreFn (isotropicGaussianPDF (P + vInB)) xIn := by rfl
@[simp, grind =] theorem trueScalarScoreB_apply (P : ℝ) (xIn : E₁) (vInB : ℝ) :
    trueScalarScoreB P xIn vInB = scoreFn (isotropicGaussianPDF (P + vInB)) xIn := by rfl
/-- Density-driven marginal Fisher information of Module B (`isotropicGaussianPDF (P + vInB)`). -/
noncomputable def trueScalarFisherB (P vInB : ℝ) : ℝ :=
  densityFisherInfo (isotropicGaussianPDF (P + vInB) : E₁ → ℝ)
theorem trueScalarFisherB_def (P vInB : ℝ) : trueScalarFisherB P vInB =
    densityFisherInfo (isotropicGaussianPDF (P + vInB) : E₁ → ℝ) := by rfl
@[simp, grind =] theorem trueScalarFisherB_apply (P vInB : ℝ) : trueScalarFisherB P vInB =
    densityFisherInfo (isotropicGaussianPDF (P + vInB) : E₁ → ℝ) := by rfl
/-- Chapman–Kolmogorov marginal likelihood integral for isotropic Gaussian transition kernels. -/
theorem integral_gaussKernel_mul_gaussKernel {N : ℕ} {sigma2 vInA : ℝ} (hsigma2 : 0 < sigma2)
    (hvInA : 0 < vInA) (xIn y : Evec N) :
    (∫ x : Evec N, gaussKernel N vInA xIn x * gaussKernel N sigma2 y x) =
      gaussKernel N (sigma2 + vInA) xIn y := by
  have hpt (x : Evec N) : gaussKernel N vInA xIn x * gaussKernel N sigma2 y x =
      TauCeti.heatKernel (vInA / 2) (xIn - x) *
        TauCeti.heatKernel (sigma2 / 2) ((xIn - y) - (xIn - x)) := by
    rw [gaussKernel_apply, gaussKernel_apply, isotropicGaussianPDF_of_pos hvInA,
      isotropicGaussianPDF_of_pos hsigma2, show y - x = -((xIn - y) - (xIn - x)) by abel,
      TauCeti.heatKernel_neg]
  simp_rw [hpt]; rw [integral_sub_left_eq_self (fun u : Evec N ↦
    TauCeti.heatKernel (vInA / 2) u * TauCeti.heatKernel (sigma2 / 2) ((xIn - y) - u)) volume xIn]
  have hconv := congrFun (TauCeti.heatKernel_convolution_heatKernel (E := Evec N) (half_pos hvInA)
    (half_pos hsigma2)) (xIn - y)
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hconv
  rw [hconv, gaussKernel_apply, isotropicGaussianPDF_of_pos (add_pos hsigma2 hvInA),
    show vInA / 2 + sigma2 / 2 = (sigma2 + vInA) / 2 by ring]
/-- Analytical conditional score of `u ↦ gaussKernel 1 (sigma2 + vInA) u y`. -/
theorem scoreFn_gaussKernel_likelihood {sigma2 vInA : ℝ} (hsigma2 : 0 < sigma2) (hvInA : 0 < vInA)
    (xIn y : E₁) : scoreFn (fun u ↦ gaussKernel 1 (sigma2 + vInA) u y) xIn =
      scalarChannelScoreA sigma2 y xIn vInA := by
  rw [scoreFn_gaussKernel (add_pos hsigma2 hvInA), scalarChannelScoreA_apply, neg_smul,
    ← smul_neg, neg_sub]
/-- Coordinate evaluation of the smoothed Gaussian likelihood score (`scalarLikelihoodScore`). -/
theorem scoreFn_gaussKernel_likelihood_coord {sigma2 vInA : ℝ} (hsigma2 : 0 < sigma2)
    (hvInA : 0 < vInA) (xIn y : E₁) : scoreFn (fun u ↦ gaussKernel 1 (sigma2 + vInA) u y) xIn 0 =
      scalarLikelihoodScore sigma2 vInA (xIn 0) (y 0) := by
  rw [scoreFn_gaussKernel_likelihood hsigma2 hvInA, scalarChannelScoreA_apply,
    scalarLikelihoodScore_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, inv_mul_eq_div]
/-- Analytical marginal score of `isotropicGaussianPDF (P + vInB)` on `ℝ¹`. -/
theorem scoreFn_isotropicGaussianPDF {P vInB : ℝ} (hP : 0 < P) (hvInB : 0 < vInB) (xIn : E₁) :
    scoreFn (isotropicGaussianPDF (P + vInB)) xIn = scalarChannelScoreB P xIn vInB := by
  rw [show (isotropicGaussianPDF (P + vInB) : E₁ → ℝ) = fun u ↦ gaussKernel 1 (P + vInB) u 0 from
    funext fun u ↦ by rw [gaussKernel_apply, sub_zero],
    scoreFn_gaussKernel (add_pos hP hvInB), sub_zero, scalarChannelScoreB_apply]
/-- Euclidean Fisher information of `u ↦ gaussKernel 1 (sigma2 + vInA) u y`. -/
theorem densityFisherInfo_gaussKernel {sigma2 vInA : ℝ} (hsigma2 : 0 < sigma2) (hvInA : 0 < vInA)
    (y : E₁) : densityFisherInfo (fun u : E₁ ↦ gaussKernel 1 (sigma2 + vInA) u y) =
      scalarChannelFisherA sigma2 vInA := by
  have hsum : 0 < sigma2 + vInA := add_pos hsigma2 hvInA
  have hpt (u : E₁) : ‖scoreFn (fun w ↦ gaussKernel 1 (sigma2 + vInA) w y) u‖ ^ 2 *
      gaussKernel 1 (sigma2 + vInA) u y = ‖scoreFn (isotropicGaussianPDF (sigma2 + vInA))
        (u - y)‖ ^ 2 * isotropicGaussianPDF (sigma2 + vInA) (u - y) := by
    rw [scoreFn_gaussKernel hsum u y, scoreFn_isotropicGaussianPDF hsigma2 hvInA (u - y),
      scalarChannelScoreB_apply, gaussKernel_apply]
  rw [densityFisherInfo_eq_integral_norm_scoreFn_sq, integral_congr_ae (.of_forall hpt),
    integral_sub_right_eq_self (fun z : E₁ ↦ ‖scoreFn (isotropicGaussianPDF (sigma2 + vInA)) z‖ ^ 2
      * isotropicGaussianPDF (sigma2 + vInA) z), ← densityFisherInfo_eq_integral_norm_scoreFn_sq,
    fisherInfo_isotropicGaussianPDF hsum, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_one,
    one_div, scalarChannelFisherA_apply]
/-- Stein location Fisher information of `gaussianReal y0 (sigma2 + vInA).toNNReal`. -/
theorem toReal_locationFisherInfo_likelihood {sigma2 vInA : ℝ} (hsigma2 : 0 < sigma2)
    (hvInA : 0 < vInA) (y0 : ℝ) : (locationFisherInfo (gaussianReal y0
      (sigma2 + vInA).toNNReal)).toReal = (sigma2 + vInA)⁻¹ := by
  rw [locationFisherInfo_gaussianReal, ENNReal.toReal_inv, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (add_pos hsigma2 hvInA).le]
/-- Closed-form Onsager coefficient `sigma2 / (sigma2 + vInA)` of Module A. -/
theorem onsagerCoeff_scalarChannelA {sigma2 vInA : ℝ} (hsigma2 : 0 < sigma2) (hvInA : 0 < vInA) :
    onsagerCoeff 1 vInA (scalarChannelFisherA sigma2 vInA) = sigma2 / (sigma2 + vInA) := by
  rw [onsagerCoeff_apply, scalarChannelFisherA_apply, Nat.cast_one, div_one]
  field_simp [(add_pos hsigma2 hvInA).ne']; ring
/-- Module A's extrinsic output variance equals `sigma2`, independent of `xIn` and `vInA > 0`. -/
theorem sisoUpdate_scalarChannelA_vOut {sigma2 vInA : ℝ} (hsigma2 : 0 < sigma2) (hvInA : 0 < vInA)
    (xIn y : E₁) : (sisoUpdateFromScore xIn vInA (scalarChannelScoreA sigma2 y xIn vInA)
      (scalarChannelFisherA sigma2 vInA)).vOut = sigma2 := by
  rw [sisoUpdateFromScore_vOut, onsagerCoeff_scalarChannelA hsigma2 hvInA, sisoExtrinsicVar_apply]
  field_simp [(add_pos hsigma2 hvInA).ne', hvInA.ne']; ring
/-- Module A's extrinsic output mean equals `y`, independent of `xIn` and `vInA > 0`. -/
theorem sisoUpdate_scalarChannelA_xOut {sigma2 vInA : ℝ} (hsigma2 : 0 < sigma2) (hvInA : 0 < vInA)
    (xIn y : E₁) : (sisoUpdateFromScore xIn vInA (scalarChannelScoreA sigma2 y xIn vInA)
      (scalarChannelFisherA sigma2 vInA)).xOut = y := by
  rw [sisoUpdateFromScore_xOut, onsagerCoeff_scalarChannelA hsigma2 hvInA,
    sisoExtrinsicMean_apply, sisoPosteriorMean_apply, scalarChannelScoreA_apply]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  field_simp [(add_pos hsigma2 hvInA).ne', hvInA.ne']; ring
/-- Convolution `gaussianReal 0 P ∗ gaussianReal 0 vInB = gaussianReal 0 (P + vInB)`. -/
theorem gaussianReal_conv_prior {P vInB : ℝ} (hP : 0 < P) (hvInB : 0 < vInB) :
    gaussianReal 0 P.toNNReal ∗ gaussianReal 0 vInB.toNNReal =
      gaussianReal 0 (P + vInB).toNNReal := by
  rw [gaussianReal_conv_gaussianReal, add_zero, Real.toNNReal_add hP.le hvInB.le]
/-- Pushing `gaussianReal 0 P.toNNReal ∗ gaussianReal 0 vInB.toNNReal` along `realToEuclideanFin1`
yields `isotropicGaussianPDF (P + vInB)`-weighted Lebesgue measure. -/
theorem map_realToEuclideanFin1_conv_prior {P vInB : ℝ} (hP : 0 < P) (hvInB : 0 < vInB) :
    (gaussianReal 0 P.toNNReal ∗ gaussianReal 0 vInB.toNNReal).map realToEuclideanFin1 =
      volume.withDensity (fun u : E₁ ↦ ENNReal.ofReal (isotropicGaussianPDF (P + vInB) u)) := by
  have hsum : 0 < P + vInB := add_pos hP hvInB
  have hv0 : (P + vInB).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hsum).ne'
  have hvol : (volume : Measure ℝ).map realToEuclideanFin1 = volume :=
    realToEuclideanFin1.measurePreserving.map_eq
  have htr : ((volume : Measure ℝ).withDensity (gaussianPDF 0 (P + vInB).toNNReal)).map
      realToEuclideanFin1 = volume.withDensity
        (fun u : E₁ ↦ gaussianPDF 0 (P + vInB).toNNReal (realToEuclideanFin1.symm u)) := by
    simpa [hvol] using realToEuclideanFin1.toMeasurableEquiv.map_withDensity volume
      (gaussianPDF 0 (P + vInB).toNNReal)
  rw [gaussianReal_conv_prior hP hvInB, gaussianReal_of_var_ne_zero 0 hv0, htr]
  refine withDensity_congr_ae (.of_forall fun u ↦ ?_); dsimp only
  have hsq : (realToEuclideanFin1.symm u) ^ 2 = ‖u‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs, realToEuclideanFin1.symm.norm_map]
  rw [gaussianPDF_def, isotropicGaussianPDF_apply hsum, finrank_euclideanSpace, Fintype.card_fin,
    Nat.cast_one]; dsimp only; rw [gaussianPDFReal_def]; dsimp only
  rw [sub_zero, hsq, Real.coe_toNNReal _ hsum.le, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (by positivity), show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring]
/-- Coordinate evaluation of Module B's Gaussian-prior score (`scalarGaussianPriorScore`). -/
theorem scoreFn_isotropicGaussianPDF_coord {P vInB : ℝ} (hP : 0 < P) (hvInB : 0 < vInB)
    (xIn : E₁) : scoreFn (isotropicGaussianPDF (P + vInB)) xIn 0 =
      scalarGaussianPriorScore P vInB (xIn 0) := by
  rw [scoreFn_isotropicGaussianPDF hP hvInB, scalarChannelScoreB_apply,
    scalarGaussianPriorScore_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- Euclidean Fisher information of Module B's marginal Gaussian density equals `(P + vInB)⁻¹`. -/
theorem densityFisherInfo_prior {P vInB : ℝ} (hP : 0 < P) (hvInB : 0 < vInB) :
    densityFisherInfo (isotropicGaussianPDF (P + vInB) : E₁ → ℝ) = scalarChannelFisherB P vInB := by
  rw [fisherInfo_isotropicGaussianPDF (add_pos hP hvInB), finrank_euclideanSpace,
    Fintype.card_fin, Nat.cast_one, one_div, scalarChannelFisherB_apply]
/-- Stein location Fisher information of `gaussianReal 0 (P + vInB).toNNReal`. -/
theorem toReal_locationFisherInfo_prior {P vInB : ℝ} (hP : 0 < P) (hvInB : 0 < vInB) :
    (locationFisherInfo (gaussianReal 0 (P + vInB).toNNReal)).toReal = (P + vInB)⁻¹ := by
  rw [locationFisherInfo_gaussianReal, ENNReal.toReal_inv, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (add_pos hP hvInB).le]
/-- Closed-form Onsager coefficient `P / (P + vInB)` of Module B. -/
theorem onsagerCoeff_scalarChannelB {P vInB : ℝ} (hP : 0 < P) (hvInB : 0 < vInB) :
    onsagerCoeff 1 vInB (scalarChannelFisherB P vInB) = P / (P + vInB) := by
  rw [onsagerCoeff_apply, scalarChannelFisherB_apply, Nat.cast_one, div_one]
  field_simp [(add_pos hP hvInB).ne']; ring
/-- Module B's extrinsic output variance equals `P`, independent of `xIn` and `vInB > 0`. -/
theorem sisoUpdate_scalarChannelB_vOut {P vInB : ℝ} (hP : 0 < P) (hvInB : 0 < vInB) (xIn : E₁) :
    (sisoUpdateFromScore xIn vInB (scalarChannelScoreB P xIn vInB)
      (scalarChannelFisherB P vInB)).vOut = P := by
  rw [sisoUpdateFromScore_vOut, onsagerCoeff_scalarChannelB hP hvInB, sisoExtrinsicVar_apply]
  field_simp [(add_pos hP hvInB).ne', hvInB.ne']; ring
/-- Module B's extrinsic output mean vanishes (`xOut = 0`) under the zero-mean Gaussian prior. -/
theorem sisoUpdate_scalarChannelB_xOut {P vInB : ℝ} (hP : 0 < P) (hvInB : 0 < vInB) (xIn : E₁) :
    (sisoUpdateFromScore xIn vInB (scalarChannelScoreB P xIn vInB)
      (scalarChannelFisherB P vInB)).xOut = 0 := by
  rw [sisoUpdateFromScore_xOut, onsagerCoeff_scalarChannelB hP hvInB,
    sisoExtrinsicMean_apply, sisoPosteriorMean_apply, scalarChannelScoreB_apply]
  ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul]
  field_simp [(add_pos hP hvInB).ne', hvInB.ne']; ring
end ScalarModules
/-! ### 2. SC-VAMP Fixed Point and One-Step Global Trajectory Convergence -/
section FixedPointAndTrajectory
/-- Exact SC-VAMP fixed point `(xOutA = y, vOutA = sigma2, xOutB = 0, vOutB = P)`. -/
def scalarScVampFixedPoint (P sigma2 : ℝ) (y : E₁) : ScVampIterate 1 :=
  { xOutA := y, vOutA := sigma2, xOutB := 0, vOutB := P }
theorem scalarScVampFixedPoint_def (P sigma2 : ℝ) (y : E₁) : scalarScVampFixedPoint P sigma2 y =
    { xOutA := y, vOutA := sigma2, xOutB := 0, vOutB := P } := by rfl
@[simp, grind =] theorem scalarScVampFixedPoint_xOutA (P sigma2 : ℝ) (y : E₁) :
    (scalarScVampFixedPoint P sigma2 y).xOutA = y := by rfl
@[simp, grind =] theorem scalarScVampFixedPoint_vOutA (P sigma2 : ℝ) (y : E₁) :
    (scalarScVampFixedPoint P sigma2 y).vOutA = sigma2 := by rfl
@[simp, grind =] theorem scalarScVampFixedPoint_xOutB (P sigma2 : ℝ) (y : E₁) :
    (scalarScVampFixedPoint P sigma2 y).xOutB = 0 := by rfl
@[simp, grind =] theorem scalarScVampFixedPoint_vOutB (P sigma2 : ℝ) (y : E₁) :
    (scalarScVampFixedPoint P sigma2 y).vOutB = P := by rfl
private lemma scVampStep_scalarChannel_eq_fixedPoint {P sigma2 : ℝ} (hP : 0 < P)
    (hsigma2 : 0 < sigma2) (y : E₁) {st : ScVampIterate 1} (hvB : 0 < st.vOutB) :
    scVampStep (scalarChannelScoreA sigma2 y) (scalarChannelFisherA sigma2)
      (scalarChannelScoreB P) (scalarChannelFisherB P) st = scalarScVampFixedPoint P sigma2 y := by
  have hxA := sisoUpdate_scalarChannelA_xOut hsigma2 hvB st.xOutB y
  have hvA := sisoUpdate_scalarChannelA_vOut hsigma2 hvB st.xOutB y
  ext : 1 <;> simp only [scVampStep_xOutA, scVampStep_vOutA, scVampStep_xOutB, scVampStep_vOutB,
    hxA, hvA, scalarScVampFixedPoint_xOutA, scalarScVampFixedPoint_vOutA,
    scalarScVampFixedPoint_xOutB, scalarScVampFixedPoint_vOutB,
    sisoUpdate_scalarChannelB_xOut hP hsigma2 y, sisoUpdate_scalarChannelB_vOut hP hsigma2 y]
/-- `scalarScVampFixedPoint P sigma2 y` is an exact fixed point of `scVampStep`. -/
theorem scVampStep_scalarScVampFixedPoint {P sigma2 : ℝ} (hP : 0 < P) (hsigma2 : 0 < sigma2)
    (y : E₁) : scVampStep (scalarChannelScoreA sigma2 y) (scalarChannelFisherA sigma2)
      (scalarChannelScoreB P) (scalarChannelFisherB P) (scalarScVampFixedPoint P sigma2 y) =
      scalarScVampFixedPoint P sigma2 y := scVampStep_scalarChannel_eq_fixedPoint hP hsigma2 y hP
/-- Uniqueness of the positive-variance SC-VAMP fixed point (`0 < st.vOutB`). -/
theorem eq_scalarScVampFixedPoint_of_scVampStep_eq {P sigma2 : ℝ} (hP : 0 < P)
    (hsigma2 : 0 < sigma2) (y : E₁) {st : ScVampIterate 1} (hvB : 0 < st.vOutB)
    (hfix : scVampStep (scalarChannelScoreA sigma2 y) (scalarChannelFisherA sigma2)
      (scalarChannelScoreB P) (scalarChannelFisherB P) st = st) :
    st = scalarScVampFixedPoint P sigma2 y := by
  rw [← hfix, scVampStep_scalarChannel_eq_fixedPoint hP hsigma2 y hvB]
/-- Exact characterization of the positive-variance SC-VAMP fixed point. -/
theorem scVampStep_scalarChannel_fixedPoint_iff {P sigma2 : ℝ} (hP : 0 < P) (hsigma2 : 0 < sigma2)
    (y : E₁) (st : ScVampIterate 1) :
    (0 < st.vOutA ∧ 0 < st.vOutB ∧ scVampStep (scalarChannelScoreA sigma2 y)
      (scalarChannelFisherA sigma2) (scalarChannelScoreB P) (scalarChannelFisherB P) st = st) ↔
      st = scalarScVampFixedPoint P sigma2 y := by
  refine ⟨fun ⟨_, hvB, hfix⟩ ↦ eq_scalarScVampFixedPoint_of_scVampStep_eq hP hsigma2 y hvB hfix, ?_⟩
  rintro rfl; exact ⟨hsigma2, hP, scVampStep_scalarScVampFixedPoint hP hsigma2 y⟩
/-- Global one-step convergence of `scVampTrajectory` for any `0 < vInit` and `t ≥ 1`. -/
theorem scVampTrajectory_scalarChannel_eq_fixedPoint {P sigma2 vInit : ℝ} (hP : 0 < P)
    (hsigma2 : 0 < sigma2) (hvInit : 0 < vInit) (y : E₁) {t : ℕ} (ht : 1 ≤ t) :
    scVampTrajectory (scalarChannelScoreA sigma2 y) (scalarChannelFisherA sigma2)
      (scalarChannelScoreB P) (scalarChannelFisherB P) vInit t =
      scalarScVampFixedPoint P sigma2 y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; induction k with
  | zero => rw [Nat.add_zero, scVampTrajectory_succ, scVampTrajectory_zero]
            exact scVampStep_scalarChannel_eq_fixedPoint hP hsigma2 y (by simpa using hvInit)
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, scVampTrajectory_succ, ih (Nat.le_add_right 1 m)]
    exact scVampStep_scalarScVampFixedPoint hP hsigma2 y
private lemma scVampStep_trueScalarChannel_eq_fixedPoint {P sigma2 : ℝ} (hP : 0 < P)
    (hsigma2 : 0 < sigma2) (y : E₁) {st : ScVampIterate 1} (hvB : 0 < st.vOutB) :
    scVampStep (trueScalarScoreA sigma2 y) (trueScalarFisherA sigma2)
      (trueScalarScoreB P) (trueScalarFisherB P) st = scalarScVampFixedPoint P sigma2 y := by
  have hsA := scoreFn_gaussKernel_likelihood hsigma2 hvB st.xOutB y
  have hfA := densityFisherInfo_gaussKernel hsigma2 hvB 0
  have hxA := sisoUpdate_scalarChannelA_xOut hsigma2 hvB st.xOutB y
  have hvA := sisoUpdate_scalarChannelA_vOut hsigma2 hvB st.xOutB y
  have hsB := scoreFn_isotropicGaussianPDF hP hsigma2 y
  have hfB := densityFisherInfo_prior hP hsigma2
  ext : 1 <;> simp only [scVampStep_xOutA, scVampStep_vOutA, scVampStep_xOutB, scVampStep_vOutB,
    trueScalarScoreA_apply, trueScalarFisherA_apply, hsA, hfA, hxA, hvA,
    scalarScVampFixedPoint_xOutA, scalarScVampFixedPoint_vOutA, scalarScVampFixedPoint_xOutB,
    scalarScVampFixedPoint_vOutB, trueScalarScoreB_apply, trueScalarFisherB_apply, hsB, hfB,
    sisoUpdate_scalarChannelB_xOut hP hsigma2 y, sisoUpdate_scalarChannelB_vOut hP hsigma2 y]
/-- Density-driven positive-variance fixed-point characterization via `scoreFn` and
`densityFisherInfo`. -/
theorem scVampStep_trueScalarChannel_fixedPoint_iff {P sigma2 : ℝ} (hP : 0 < P)
    (hsigma2 : 0 < sigma2) (y : E₁) (st : ScVampIterate 1) :
    (0 < st.vOutA ∧ 0 < st.vOutB ∧ scVampStep (trueScalarScoreA sigma2 y)
      (trueScalarFisherA sigma2) (trueScalarScoreB P) (trueScalarFisherB P) st = st) ↔
      st = scalarScVampFixedPoint P sigma2 y := by
  refine ⟨fun ⟨_, hvB, hfix⟩ ↦ by
    rw [← hfix, scVampStep_trueScalarChannel_eq_fixedPoint hP hsigma2 y hvB], ?_⟩
  rintro rfl; exact ⟨hsigma2, hP, scVampStep_trueScalarChannel_eq_fixedPoint hP hsigma2 y hP⟩
/-- One-step global convergence of `scVampTrajectory` under `trueScalarScoreA`/`trueScalarFisherA`
and `trueScalarScoreB`/`trueScalarFisherB` (`0 < vInit`, `1 ≤ t`). -/
theorem scVampTrajectory_trueScalarChannel_eq_fixedPoint {P sigma2 vInit : ℝ} (hP : 0 < P)
    (hsigma2 : 0 < sigma2) (hvInit : 0 < vInit) (y : E₁) {t : ℕ} (ht : 1 ≤ t) :
    scVampTrajectory (trueScalarScoreA sigma2 y) (trueScalarFisherA sigma2)
      (trueScalarScoreB P) (trueScalarFisherB P) vInit t = scalarScVampFixedPoint P sigma2 y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; induction k with
  | zero => rw [Nat.add_zero, scVampTrajectory_succ, scVampTrajectory_zero]
            exact scVampStep_trueScalarChannel_eq_fixedPoint hP hsigma2 y (by simpa using hvInit)
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, scVampTrajectory_succ, ih (Nat.le_add_right 1 m)]
    exact scVampStep_trueScalarChannel_eq_fixedPoint hP hsigma2 y hP
end FixedPointAndTrajectory

/-! ### 3. Block-Gaussian Mutual Information Infrastructure and Scalar AWGN Optimality -/
section GaussianMutualInformation
private lemma klDiv_map_measurableEquiv_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν :=
  le_antisymm (klDiv_map_le μ ν e.measurable) (by
    simpa [MeasurableEquiv.map_symm_map] using klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable)
private lemma dotProduct_fromBlocks_diag {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S₁ : Matrix ι ι ℝ) (S₂ : Matrix κ κ ℝ) (x : ι ⊕ κ → ℝ) :
    star x ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ x) = star (x ∘ Sum.inl) ⬝ᵥ (S₁ *ᵥ (x ∘ Sum.inl)) +
      star (x ∘ Sum.inr) ⬝ᵥ (S₂ *ᵥ (x ∘ Sum.inr)) := by
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks]
private lemma posDef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosDef := by
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.fromBlocks hS₁.isHermitian (by simp) hS₂.isHermitian) fun x hx ↦ ?_
  rw [dotProduct_fromBlocks_diag]; by_cases h1 : x ∘ Sum.inl = 0
  · exact add_pos_of_nonneg_of_pos (hS₁.posSemidef.dotProduct_mulVec_nonneg _)
      (hS₂.dotProduct_mulVec_pos fun h2 ↦
        hx (by ext (i | j); exacts [congrFun h1 i, congrFun h2 j]))
  · exact add_pos_of_pos_of_nonneg (hS₁.dotProduct_mulVec_pos h1)
      (hS₂.posSemidef.dotProduct_mulVec_nonneg _)
private lemma hasLaw_comp_multivariateGaussian_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (f : κ → ι) :
    HasLaw (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun k ↦ x (f k))
      (multivariateGaussian 0 (B.submatrix f f)) (multivariateGaussian 0 B) := by
  refine ⟨by fun_prop, ?_⟩; have hm := map_comp_multivariateGaussian (0 : EuclideanSpace ℝ ι) hB f
  rwa [show (WithLp.toLp 2 fun k : κ ↦ (0 : EuclideanSpace ℝ ι) (f k)) = 0 by ext; simp] at hm
private lemma map_sumEquivProd_symm_prod_multivariateGaussian {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)).map
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).symm =
      multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂) := by
  set B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks S₁ 0 0 S₂
  have hB : B.PosSemidef := (posDef_fromBlocks_diag hS₁ hS₂).posSemidef
  have hind : IndepFun (fun w ↦ (EuclideanSpace.sumEquivProd w).1)
      (fun w ↦ (EuclideanSpace.sumEquivProd w).2) (multivariateGaussian 0 B) :=
    (indepFun_sumEquivProd_multivariateGaussian_iff 0 hB).mpr (by ext; simp [B])
  have h1 : HasLaw (fun w ↦ (EuclideanSpace.sumEquivProd w).1)
      (multivariateGaussian 0 S₁) (multivariateGaussian 0 B) := by
    have hm := hasLaw_comp_multivariateGaussian_zero hB Sum.inl
    rw [show B.submatrix Sum.inl Sum.inl = S₁ by ext; simp [B]] at hm
    exact hm.congr (.of_forall fun _ ↦ by ext; rfl)
  have h2 : HasLaw (fun w ↦ (EuclideanSpace.sumEquivProd w).2)
      (multivariateGaussian 0 S₂) (multivariateGaussian 0 B) := by
    have hm := hasLaw_comp_multivariateGaussian_zero hB Sum.inr
    rw [show B.submatrix Sum.inr Sum.inr = S₂ by ext; simp [B]] at hm
    exact hm.congr (.of_forall fun _ ↦ by ext; rfl)
  have hprod : (multivariateGaussian 0 B).map (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι)
      (κ := κ)) = (multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂) := by
    simpa only [show (fun w ↦ ((EuclideanSpace.sumEquivProd w).1,
      (EuclideanSpace.sumEquivProd w).2)) = EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)
      from funext fun _ ↦ rfl] using (hind.hasLaw_prod h1 h2).map_eq
  rw [← hprod, Measure.map_map (by fun_prop) (by fun_prop), show ((EuclideanSpace.sumEquivProd
    (𝕜 := ℝ) (ι := ι) (κ := κ)).symm ∘ EuclideanSpace.sumEquivProd) = id from
    funext EuclideanSpace.sumEquivProd.symm_apply_apply, Measure.map_id]
section WithProbSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- Joint multivariate Gaussian law on `EuclideanSpace ℝ (Fin N ⊕ Fin M)` of `(X, A X + Z)`. -/
theorem hasLaw_vector_linear_gaussian_joint {M N : ℕ} {P sigma2 : ℝ} (hP : 0 < P)
    (hsigma2 : 0 < sigma2) (A : Matrix (Fin M) (Fin N) ℝ) {X : Ω → Evec N} {Z : Ω → Evec M}
    (hXZ : IndepFun X Z μ) (hX : HasLaw X (multivariateGaussian 0 (P • 1)) μ)
    (hZ : HasLaw Z (multivariateGaussian 0 (sigma2 • 1)) μ) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (X ω, A.toEuclideanLin (X ω) + Z ω))
      (multivariateGaussian 0
        (Matrix.fromBlocks (P • 1) (P • Aᵀ) (P • A) (P • (A * Aᵀ) + sigma2 • 1))) μ := by
  set S₀ : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℝ := Matrix.fromBlocks (P • 1) 0 0 (sigma2 • 1)
  set L : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℝ := Matrix.fromBlocks 1 0 A 1
  have hS₀ : S₀.PosSemidef :=
    (posDef_fromBlocks_diag (Matrix.PosDef.one.smul hP) (Matrix.PosDef.one.smul hsigma2)).posSemidef
  let φ := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin N) (κ := Fin M)).symm
  have hpair := hXZ.hasLaw_prod hX hZ
  have hW : HasLaw (fun ω ↦ φ (X ω, Z ω)) (multivariateGaussian 0 S₀) μ :=
    ⟨(by fun_prop : Measurable φ).comp_aemeasurable hpair.aemeasurable, by
      change (μ.map (φ ∘ fun ω ↦ (X ω, Z ω))) = _
      rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hpair.aemeasurable, hpair.map_eq]
      exact map_sumEquivProd_symm_prod_multivariateGaussian (Matrix.PosDef.one.smul hP)
        (Matrix.PosDef.one.smul hsigma2)⟩
  have hL_apply (x : Evec N) (z : Evec M) : L.toEuclideanLin (φ (x, z)) =
      φ (x, A.toEuclideanLin x + z) := by
    ext (i | j)
    · have hl := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) L (φ (x, z))) (Sum.inl i)
      simp only [Matrix.toLin'_apply] at hl
      change (L.toEuclideanLin (φ (x, z))).ofLp (Sum.inl i) = _
      rw [hl]; simp [L, φ, EuclideanSpace.sumEquivProd, Matrix.fromBlocks_mulVec]
    · have hl := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) L (φ (x, z))) (Sum.inr j)
      have ha := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) A x) j
      simp only [Matrix.toLin'_apply] at hl ha
      change (L.toEuclideanLin (φ (x, z))).ofLp (Sum.inr j) = (A.toEuclideanLin x).ofLp j + z.ofLp j
      rw [hl, ha]; simp [L, φ, EuclideanSpace.sumEquivProd, Matrix.fromBlocks_mulVec]; rfl
  have hcomp := (⟨by fun_prop, by simpa using map_affine_multivariateGaussian 0 hS₀ L 0⟩ :
    HasLaw (fun w ↦ L.toEuclideanLin w + 0) (multivariateGaussian 0 (L * S₀ * Lᵀ))
      (multivariateGaussian 0 S₀)).comp hW
  rw [show L * S₀ * Lᵀ = Matrix.fromBlocks (P • 1) (P • Aᵀ) (P • A) (P • (A * Aᵀ) + sigma2 • 1) by
    simp [L, S₀, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.mul_smul,
      Matrix.smul_mul]] at hcomp
  exact hcomp.congr (.of_forall fun _ ↦ by simp only [Function.comp_apply, add_zero, hL_apply, φ])
private lemma mutualInfoRV_vector_linear_gaussian_aux {M N : ℕ} {P sigma2 : ℝ} (hP : 0 < P)
    (hsigma2 : 0 < sigma2) (A : Matrix (Fin M) (Fin N) ℝ) {X : Ω → Evec N} {Z : Ω → Evec M}
    (hXZ : IndepFun X Z μ) (hX : HasLaw X (multivariateGaussian 0 (P • 1)) μ)
    (hZ : HasLaw Z (multivariateGaussian 0 (sigma2 • 1)) μ) :
    mutualInfoRV X (fun ω ↦ A.toEuclideanLin (X ω) + Z ω) μ =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (P / sigma2) • (Aᵀ * A)).det) := by
  set Y : Ω → Evec M := fun ω ↦ A.toEuclideanLin (X ω) + Z ω
  set SY : Matrix (Fin M) (Fin M) ℝ := P • (A * Aᵀ) + sigma2 • 1
  set S_joint := Matrix.fromBlocks (P • (1 : Matrix (Fin N) (Fin N) ℝ)) (P • Aᵀ) (P • A) SY
  set S_prod := Matrix.fromBlocks (P • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 SY
  have hP1 : (P • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := Matrix.PosDef.one.smul hP
  have hs1 : (sigma2 • (1 : Matrix (Fin M) (Fin M) ℝ)).PosDef := Matrix.PosDef.one.smul hsigma2
  have hAAT : (P • (A * Aᵀ)).PosSemidef := by
    have h1 : (A * Aᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (h1.isHermitian.smul hP.le.isSelfAdjoint)
      fun x ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
                 exact mul_nonneg hP.le (h1.dotProduct_mulVec_nonneg x)
  have hSY : SY.PosDef := hs1.posSemidef_add hAAT
  have hS_prod : S_prod.PosDef := posDef_fromBlocks_diag hP1 hSY
  set S₀ : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℝ := Matrix.fromBlocks (P • 1) 0 0 (sigma2 • 1)
  set L : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℝ := Matrix.fromBlocks 1 0 A 1
  have hL_vec : Function.Injective L.vecMul := fun u v huv ↦ by
    change u ᵥ* L = v ᵥ* L at huv
    have hinv : L * Matrix.fromBlocks 1 0 (-A) 1 = 1 := by simp [L, Matrix.fromBlocks_multiply]
    calc u = (u ᵥ* L) ᵥ* Matrix.fromBlocks 1 0 (-A) 1 := by
          rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
      _ = v := by rw [huv, Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  have hLS₀ : L * S₀ * Lᴴ = S_joint := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; simp [L, S₀, S_joint, SY,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.mul_smul, Matrix.smul_mul]
  have hS_joint : S_joint.PosDef :=
    hLS₀ ▸ (posDef_fromBlocks_diag hP1 hs1).mul_mul_conjTranspose_same hL_vec
  have hJointLaw := hasLaw_vector_linear_gaussian_joint hP hsigma2 A hXZ hX hZ
  have hYLaw : HasLaw Y (multivariateGaussian 0 SY) μ := by
    have hproj := hasLaw_comp_multivariateGaussian_zero hS_joint.posSemidef Sum.inr
    rw [show S_joint.submatrix Sum.inr Sum.inr = SY by ext; simp [S_joint]] at hproj
    exact (hproj.comp hJointLaw).congr (.of_forall fun _ ↦ by ext; rfl)
  let e := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin N)
    (κ := Fin M)).symm.toHomeomorph.toMeasurableEquiv
  have hmap_joint : (μ.map fun ω ↦ (X ω, Y ω)).map e = multivariateGaussian 0 S_joint :=
    (AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (hX.aemeasurable.prodMk hYLaw.aemeasurable)).trans hJointLaw.map_eq
  have hmap_prod : ((μ.map fun ω ↦ (X ω, Y ω)).fst.prod (μ.map fun ω ↦ (X ω, Y ω)).snd).map e =
      multivariateGaussian 0 S_prod := by
    rw [Measure.fst_map_prodMk₀ hX.aemeasurable hYLaw.aemeasurable,
      Measure.snd_map_prodMk₀ hX.aemeasurable hYLaw.aemeasurable, hX.map_eq, hYLaw.map_eq]
    exact map_sumEquivProd_symm_prod_multivariateGaussian hP1 hSY
  rw [mutualInfoRV_def, mutualInfo_def, ← klDiv_map_measurableEquiv_eq _ _ e, hmap_joint, hmap_prod,
    klDiv_multivariateGaussian_same_mean 0 hS_joint hS_prod]
  have hP1_inv : (P • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * (P • 1) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP1.det_pos.ne')
  have hSY_inv : SY⁻¹ * SY = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSY.det_pos.ne')
  have hS_prod_inv : S_prod⁻¹ = Matrix.fromBlocks (P • 1)⁻¹ 0 0 SY⁻¹ := Matrix.inv_eq_right_inv
    (by simp [S_prod, Matrix.fromBlocks_multiply,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP1.det_pos.ne'),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSY.det_pos.ne')])
  have htrace : (S_prod⁻¹ * S_joint).trace = (Fintype.card (Fin N ⊕ Fin M) : ℝ) := by
    rw [hS_prod_inv]; simp [S_joint, Matrix.fromBlocks_multiply, Matrix.trace,
      Fintype.sum_sum_type, hP1_inv, hSY_inv, Fintype.card_sum]
  have hdet_joint : S_joint.det = P ^ N * sigma2 ^ M := by
    rw [← hLS₀, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, show L.det = 1 by simp [L], one_mul, mul_one]; simp [S₀]
  have hSY_eq : SY = sigma2 • (1 + ((P / sigma2) • A) * Aᵀ) := by
    ext i j; simp only [SY, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.smul_mul,
      smul_eq_mul]; field_simp [hsigma2.ne']; ring
  have hdet_prod : S_prod.det = (P ^ N * sigma2 ^ M) * (1 + (P / sigma2) • (Aᵀ * A)).det := by
    simp only [S_prod, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one, hSY_eq, Matrix.det_one_add_mul_comm, Matrix.mul_smul]; ring
  rw [htrace, hdet_prod, hdet_joint,
    mul_div_cancel_left₀ _ (mul_pos (pow_pos hP N) (pow_pos hsigma2 M)).ne']; congr 1; ring
/-- Mutual information `I(X; X + Z)` in `ℝ≥0∞` for a scalar AWGN channel (`0 < P`, `0 < v`). -/
theorem mutualInfoRV_scalar_awgn {P v : ℝ} (hP : 0 < P) (hv : 0 < v) {X Z : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 P.toNNReal) μ) (hZ : HasLaw Z (gaussianReal 0 v.toNNReal) μ)
    (hXZ : IndepFun X Z μ) :
    mutualInfoRV X (X + Z) μ = ENNReal.ofReal (2⁻¹ * Real.log (1 + P / v)) := by
  let s0 : ℝ → E₁ := EuclideanSpace.single (0 : Fin 1); let p0 : E₁ → ℝ := fun u ↦ u 0
  have hs0 : Measurable s0 := EuclideanSpace.measurable_single (0 : Fin 1)
  have hX1 : HasLaw (s0 ∘ X) (multivariateGaussian 0 (P • (1 : Matrix (Fin 1) (Fin 1) ℝ))) μ :=
    ⟨hs0.comp_aemeasurable hX.aemeasurable, (AEMeasurable.map_map_of_aemeasurable hs0.aemeasurable
      hX.aemeasurable).symm.trans (hX.map_eq ▸ map_single_gaussianReal_eq P)⟩
  have hZ1 : HasLaw (s0 ∘ Z) (multivariateGaussian 0 (v • (1 : Matrix (Fin 1) (Fin 1) ℝ))) μ :=
    ⟨hs0.comp_aemeasurable hZ.aemeasurable, (AEMeasurable.map_map_of_aemeasurable hs0.aemeasurable
      hZ.aemeasurable).symm.trans (hZ.map_eq ▸ map_single_gaussianReal_eq v)⟩
  have hsum_eq : (fun ω ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (s0 (X ω)) + s0 (Z ω)) =
      s0 ∘ (X + Z) := by funext ω; ext i; rw [Fin.eq_zero i]; simp [s0]
  have hYZ_ae : AEMeasurable (X + Z) μ := hX.aemeasurable.add hZ.aemeasurable
  have hmi_eq : mutualInfoRV X (X + Z) μ = mutualInfoRV (s0 ∘ X) (s0 ∘ (X + Z)) μ := by
    refine le_antisymm ?_ (mutualInfoRV_comp_le hX.aemeasurable hYZ_ae hs0 hs0)
    have hcomp := mutualInfoRV_comp_le (hs0.comp_aemeasurable hX.aemeasurable)
      (hs0.comp_aemeasurable hYZ_ae) (by fun_prop : Measurable p0) (by fun_prop : Measurable p0)
    rwa [show p0 ∘ (s0 ∘ X) = X from funext fun _ ↦ by simp [p0, s0],
      show p0 ∘ (s0 ∘ (X + Z)) = X + Z from funext fun _ ↦ by simp [p0, s0]] at hcomp
  have hvec := mutualInfoRV_vector_linear_gaussian_aux hP hv
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (hXZ.comp hs0 hs0) hX1 hZ1
  dsimp only [Function.comp_apply] at hvec
  have hdet1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) +
      (P / v) • ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ))).det =
      1 + P / v := by rw [Matrix.det_unique]; simp
  rw [hmi_eq, ← hsum_eq, hvec, hdet1]
/-- Real-valued mutual information `(I(X; X + Z)).toReal = (1/2) * log (1 + P / v)` (`0 < P, v`). -/
theorem toReal_mutualInfoRV_scalar_awgn {P v : ℝ} (hP : 0 < P) (hv : 0 < v) {X Z : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 P.toNNReal) μ) (hZ : HasLaw Z (gaussianReal 0 v.toNNReal) μ)
    (hXZ : IndepFun X Z μ) :
    (mutualInfoRV X (X + Z) μ).toReal = 2⁻¹ * Real.log (1 + P / v) := by
  rw [mutualInfoRV_scalar_awgn hP hv hX hZ hXZ, ENNReal.toReal_ofReal
    (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [div_pos hP hv])))]
/-- Optimality of SC-VAMP in scalar Gaussian channels: at `scalarScVampFixedPoint P sigma2 y`, the
effective mutual information equals `I(X; X + Z) = (1/2) * log (1 + P / sigma2)`. -/
theorem scalar_gaussian_channel_scVamp_optimality {P sigma2 : ℝ} (hP : 0 < P) (hsigma2 : 0 < sigma2)
    (y : E₁) {X Z Z_eff : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 P.toNNReal) μ)
    (hZ : HasLaw Z (gaussianReal 0 sigma2.toNNReal) μ) (hXZ : IndepFun X Z μ)
    (hZ_eff : HasLaw Z_eff (gaussianReal 0 (scalarScVampFixedPoint P sigma2 y).vOutA.toNNReal) μ)
    (hXZ_eff : IndepFun X Z_eff μ) :
    (mutualInfoRV X (X + Z_eff) μ).toReal = (mutualInfoRV X (X + Z) μ).toReal ∧
      (mutualInfoRV X (X + Z) μ).toReal = 2⁻¹ * Real.log (1 + P / sigma2) := by
  rw [scalarScVampFixedPoint_vOutA] at hZ_eff
  have htrue := toReal_mutualInfoRV_scalar_awgn hP hsigma2 hX hZ hXZ
  exact ⟨(toReal_mutualInfoRV_scalar_awgn hP hsigma2 hX hZ_eff hXZ_eff).trans htrue.symm, htrue⟩
/-- Trajectory optimality of SC-VAMP in scalar Gaussian channels for any `0 < vInit` and `t ≥ 1`. -/
theorem scalar_gaussian_channel_scVamp_trajectory_optimality {P sigma2 vInit : ℝ} (hP : 0 < P)
    (hsigma2 : 0 < sigma2) (hvInit : 0 < vInit) (y : E₁) {t : ℕ} (ht : 1 ≤ t) {X Z Z_eff : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 P.toNNReal) μ)
    (hZ : HasLaw Z (gaussianReal 0 sigma2.toNNReal) μ) (hXZ : IndepFun X Z μ)
    (hZ_eff : HasLaw Z_eff (gaussianReal 0 (scVampTrajectory (scalarChannelScoreA sigma2 y)
      (scalarChannelFisherA sigma2) (scalarChannelScoreB P) (scalarChannelFisherB P)
      vInit t).vOutA.toNNReal) μ) (hXZ_eff : IndepFun X Z_eff μ) :
    (mutualInfoRV X (X + Z_eff) μ).toReal = (mutualInfoRV X (X + Z) μ).toReal ∧
      (mutualInfoRV X (X + Z) μ).toReal = 2⁻¹ * Real.log (1 + P / sigma2) := by
  rw [scVampTrajectory_scalarChannel_eq_fixedPoint hP hsigma2 hvInit y ht] at hZ_eff
  exact scalar_gaussian_channel_scVamp_optimality hP hsigma2 y hX hZ hXZ hZ_eff hXZ_eff
end WithProbSpace
/-- Product-Gaussian realization on `ℝ × ℝ × ℝ` jointly satisfying all density-driven fixed-point
and scalar SC-VAMP optimality hypotheses with strictly positive mutual information. -/
theorem exists_scalar_gaussian_channel_scVamp_optimality {P sigma2 : ℝ} (hP : 0 < P)
    (hsigma2 : 0 < sigma2) (y : E₁) :
    let μ : Measure (ℝ × ℝ × ℝ) := (gaussianReal 0 P.toNNReal).prod
      ((gaussianReal 0 sigma2.toNNReal).prod (gaussianReal 0 sigma2.toNNReal))
    let st : ScVampIterate 1 := scVampTrajectory (trueScalarScoreA sigma2 y)
      (trueScalarFisherA sigma2) (trueScalarScoreB P) (trueScalarFisherB P) 1 1
    let X : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.1; let Z : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.1
    let Z_eff : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.2
    IsProbabilityMeasure μ ∧ 0 < st.vOutB ∧
      scVampStep (trueScalarScoreA sigma2 y) (trueScalarFisherA sigma2)
        (trueScalarScoreB P) (trueScalarFisherB P) st = st ∧
      HasLaw X (gaussianReal 0 P.toNNReal) μ ∧
      HasLaw Z (gaussianReal 0 sigma2.toNNReal) μ ∧ IndepFun X Z μ ∧
      HasLaw Z_eff (gaussianReal 0 st.vOutA.toNNReal) μ ∧ IndepFun X Z_eff μ ∧
      (mutualInfoRV X (X + Z_eff) μ).toReal = (mutualInfoRV X (X + Z) μ).toReal ∧
      (mutualInfoRV X (X + Z) μ).toReal = 2⁻¹ * Real.log (1 + P / sigma2) ∧
      0 < (mutualInfoRV X (X + Z_eff) μ).toReal := by
  intro μ st X Z Z_eff
  have hst : st = scalarScVampFixedPoint P sigma2 y :=
    scVampTrajectory_trueScalarChannel_eq_fixedPoint hP hsigma2 zero_lt_one y le_rfl
  have hX : HasLaw X (gaussianReal 0 P.toNNReal) μ :=
    ⟨measurable_fst.aemeasurable, by simp [μ, X, Measure.map_fst_prod]⟩
  have hsnd : HasLaw Prod.snd
      ((gaussianReal 0 sigma2.toNNReal).prod (gaussianReal 0 sigma2.toNNReal)) μ :=
    ⟨measurable_snd.aemeasurable, by simp [μ, Measure.map_snd_prod]⟩
  have hfst2 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 sigma2.toNNReal)
      ((gaussianReal 0 sigma2.toNNReal).prod (gaussianReal 0 sigma2.toNNReal)) :=
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have hsnd2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ)
      (gaussianReal 0 (scalarScVampFixedPoint P sigma2 y).vOutA.toNNReal)
      ((gaussianReal 0 sigma2.toNNReal).prod (gaussianReal 0 sigma2.toNNReal)) :=
    ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have hZ : HasLaw Z (gaussianReal 0 sigma2.toNNReal) μ := hfst2.comp hsnd
  have hZ_fp : HasLaw Z_eff (gaussianReal 0 (scalarScVampFixedPoint P sigma2 y).vOutA.toNNReal) μ :=
    hsnd2.comp hsnd
  have hind : IndepFun Prod.fst Prod.snd μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]; simp [μ, Measure.map_fst_prod, Measure.map_snd_prod]
  have hXZ : IndepFun X Z μ := hind.comp measurable_id measurable_fst
  have hXZ_eff : IndepFun X Z_eff μ := hind.comp measurable_id measurable_snd
  obtain ⟨heq, hval⟩ :=
    scalar_gaussian_channel_scVamp_optimality hP hsigma2 y hX hZ hXZ hZ_fp hXZ_eff
  refine ⟨inferInstance, by simp [hst, hP],
    hst ▸ scVampStep_trueScalarChannel_eq_fixedPoint hP hsigma2 y hP,
    hX, hZ, hXZ, hst ▸ hZ_fp, hXZ_eff, heq, hval, ?_⟩
  rw [heq, hval]; exact mul_pos (by norm_num) (Real.log_pos (by linarith [div_pos hP hsigma2]))
end GaussianMutualInformation
/-! ### 4. Consistency of the SC-VAMP Point Estimator and Fixed-Point Optimality -/
section EstimatorConsistency
/-- At `scalarScVampFixedPoint`, Module B's posterior mean equals `(P / (P + sigma2)) • y`. -/
theorem scalarScVampFixedPoint_posteriorMean {P sigma2 : ℝ} (hP : 0 < P) (hsigma2 : 0 < sigma2)
    (y : E₁) : let st := scalarScVampFixedPoint P sigma2 y
    sisoPosteriorMean st.xOutA st.vOutA (scalarChannelScoreB P st.xOutA st.vOutA) =
      (P / (P + sigma2)) • y := by
  dsimp only; rw [scalarScVampFixedPoint_xOutA, scalarScVampFixedPoint_vOutA,
    sisoPosteriorMean_apply, scalarChannelScoreB_apply]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [(add_pos hP hsigma2).ne']; ring
/-- The Wiener / LMMSE estimator `lmmseEstimator 1 P sigma2 0 y` equals `(P / (P + sigma2)) • y`. -/
theorem lmmseEstimator_scalar_channel {P sigma2 : ℝ} (hP : 0 < P) (hsigma2 : 0 < sigma2) (y : E₁) :
    lmmseEstimator (1 : Matrix (Fin 1) (Fin 1) ℝ) P sigma2 0 y = (P / (P + sigma2)) • y := by
  have hprec_ne : P⁻¹ + sigma2⁻¹ ≠ 0 := (add_pos (inv_pos.mpr hP) (inv_pos.mpr hsigma2)).ne'
  have hcov : lmmsePosteriorCov (1 : Matrix (Fin 1) (Fin 1) ℝ) P sigma2 =
      (P⁻¹ + sigma2⁻¹)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [lmmsePosteriorCov_apply, lmmsePrecision_apply, Matrix.transpose_one, Matrix.mul_one,
      ← add_smul]; exact Matrix.inv_eq_right_inv
      (by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [inv_mul_cancel₀ hprec_ne])
  rw [lmmseEstimator_apply, hcov, smul_zero, zero_add, Matrix.transpose_one,
    show ((P⁻¹ + sigma2⁻¹)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin
      (sigma2⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin y) =
      ((P⁻¹ + sigma2⁻¹)⁻¹ * sigma2⁻¹) • y by simp [smul_smul, mul_comm]]
  congr 1; field_simp [hP.ne', hsigma2.ne', (add_pos hP hsigma2).ne', hprec_ne]; ring
/-- Scalar tilted posterior mean `tiltedPosteriorMean` equals `(P / (P + sigma2)) * y 0`. -/
theorem tiltedPosteriorMean_scalar_channel {P sigma2 : ℝ} (hP : 0 < P) (hsigma2 : 0 < sigma2)
    (y : E₁) : tiltedPosteriorMean (gaussianReal 0 P.toNNReal) sigma2⁻¹ (y 0 / sigma2) =
      (P / (P + sigma2)) * y 0 := by
  have ht : 0 < 1 + (P.toNNReal : ℝ) * sigma2⁻¹ := by rw [Real.coe_toNNReal _ hP.le]; positivity
  rw [tiltedPosteriorMean_gaussianReal P.toNNReal ht (y 0 / sigma2), Real.coe_toNNReal _ hP.le]
  field_simp [hsigma2.ne', (add_pos hP hsigma2).ne']; ring
/-- Bivariate Gaussian conditional mean `gaussianCondMean` equals `(P / (P + sigma2)) • y`. -/
theorem gaussianCondMean_scalar_channel {P sigma2 : ℝ} (hP : 0 < P) (hsigma2 : 0 < sigma2)
    (y : E₁) : (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)).gaussianCondMean
      (Matrix.fromBlocks (P • 1) (P • 1) (P • 1) ((P + sigma2) • 1)) y =
      (P / (P + sigma2)) • y := by
  set S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (P • 1) (P • 1) (P • 1) ((P + sigma2) • 1)
  have hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosSemidef :=
    (Matrix.PosDef.one.smul (add_pos hP hsigma2)).posSemidef
  ext i; rw [Fin.eq_zero i, PiLp.smul_apply, smul_eq_mul]
  exact (EuclideanSpace.gaussianCondMean_apply_of_unique
    (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) hS₂₂ y 0).trans (by simp [S])
/-- First-moment consistency of SC-VAMP with `lmmseEstimator`, `gaussianCondMean`, and
`tiltedPosteriorMean`. -/
theorem scalarScVampFixedPoint_posteriorMean_consistency {P sigma2 : ℝ} (hP : 0 < P)
    (hsigma2 : 0 < sigma2) (y : E₁) :
    let st := scalarScVampFixedPoint P sigma2 y
    let xHat := sisoPosteriorMean st.xOutA st.vOutA (scalarChannelScoreB P st.xOutA st.vOutA)
    xHat = lmmseEstimator (1 : Matrix (Fin 1) (Fin 1) ℝ) P sigma2 0 y ∧
      xHat = (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)).gaussianCondMean
        (Matrix.fromBlocks (P • 1) (P • 1) (P • 1) ((P + sigma2) • 1)) y ∧
      xHat 0 = tiltedPosteriorMean (gaussianReal 0 P.toNNReal) sigma2⁻¹ (y 0 / sigma2) ∧
      xHat 0 = (P / (P + sigma2)) * y 0 := by
  intro st xHat
  have hx : xHat = (P / (P + sigma2)) • y := scalarScVampFixedPoint_posteriorMean hP hsigma2 y
  have hx0 : xHat 0 = (P / (P + sigma2)) * y 0 := by rw [hx, PiLp.smul_apply, smul_eq_mul]
  exact ⟨hx.trans (lmmseEstimator_scalar_channel hP hsigma2 y).symm,
    hx.trans (gaussianCondMean_scalar_channel hP hsigma2 y).symm,
    hx0.trans (tiltedPosteriorMean_scalar_channel hP hsigma2 y).symm, hx0⟩
/-- Fixed-point-driven scalar Gaussian channel optimality (Theorem 1 & Section IV-B4): any
positive-variance `scVampStep` fixed point `st` driven by `trueScalarScoreA`/`trueScalarFisherA` and
`trueScalarScoreB`/`trueScalarFisherB` achieves the exact AWGN mutual information
`(1/2) * log (1 + P / sigma2)` and recovers the Wiener / LMMSE posterior mean. -/
theorem scalar_gaussian_channel_trueScore_fixedPoint_optimality {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P sigma2 : ℝ} (hP : 0 < P) (hsigma2 : 0 < sigma2)
    (y : E₁) {st : ScVampIterate 1} (hvB : 0 < st.vOutB)
    (hfix : scVampStep (trueScalarScoreA sigma2 y) (trueScalarFisherA sigma2)
      (trueScalarScoreB P) (trueScalarFisherB P) st = st)
    {X Z Z_eff : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 P.toNNReal) μ)
    (hZ : HasLaw Z (gaussianReal 0 sigma2.toNNReal) μ) (hXZ : IndepFun X Z μ)
    (hZ_eff : HasLaw Z_eff (gaussianReal 0 st.vOutA.toNNReal) μ) (hXZ_eff : IndepFun X Z_eff μ) :
    (mutualInfoRV X (X + Z_eff) μ).toReal = (mutualInfoRV X (X + Z) μ).toReal ∧
      (mutualInfoRV X (X + Z) μ).toReal = 2⁻¹ * Real.log (1 + P / sigma2) ∧
      sisoPosteriorMean st.xOutA st.vOutA (trueScalarScoreB P st.xOutA st.vOutA) =
        lmmseEstimator (1 : Matrix (Fin 1) (Fin 1) ℝ) P sigma2 0 y ∧
      sisoPosteriorMean st.xOutA st.vOutA (trueScalarScoreB P st.xOutA st.vOutA) =
        (P / (P + sigma2)) • y := by
  have hst : st = scalarScVampFixedPoint P sigma2 y := by
    rw [← hfix, scVampStep_trueScalarChannel_eq_fixedPoint hP hsigma2 y hvB]
  subst hst; obtain ⟨hmi_eq, hmi_val⟩ :=
    scalar_gaussian_channel_scVamp_optimality hP hsigma2 y hX hZ hXZ hZ_eff hXZ_eff
  have hpost : sisoPosteriorMean (scalarScVampFixedPoint P sigma2 y).xOutA
      (scalarScVampFixedPoint P sigma2 y).vOutA (trueScalarScoreB P (scalarScVampFixedPoint P
        sigma2 y).xOutA (scalarScVampFixedPoint P sigma2 y).vOutA) = (P / (P + sigma2)) • y := by
    rw [scalarScVampFixedPoint_xOutA, scalarScVampFixedPoint_vOutA, trueScalarScoreB_apply,
      scoreFn_isotropicGaussianPDF hP hsigma2 y]
    exact scalarScVampFixedPoint_posteriorMean hP hsigma2 y
  exact ⟨hmi_eq, hmi_val, hpost.trans (lmmseEstimator_scalar_channel hP hsigma2 y).symm, hpost⟩
end EstimatorConsistency
/-! ### 5. Vector Linear Gaussian Models and Parallel Scalar Eigenmode Decoupling -/
section VectorLinearGaussian
/-- Every eigenvalue of the Gram matrix `Aᵀ * A` is nonnegative. -/
theorem gramEigenvalues_nonneg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (i : Fin N) :
    0 ≤ (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i :=
  Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i
private lemma det_one_add_smul_gram_eq_prod {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (c : ℝ) :
    (1 + c • (Aᵀ * A)).det =
      ∏ i : Fin N, (1 + (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i * c) := by
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  let Φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin N) (Fin N) ℝ) hH.eigenvectorUnitary
  have hAA : Aᵀ * A = Φ (Matrix.diagonal hH.eigenvalues) := by
    conv_lhs => rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hH.spectral_theorem]
    exact congrArg Φ (by ext i j; simp)
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) + c • (Aᵀ * A) =
      Φ (Matrix.diagonal fun i ↦ 1 + hH.eigenvalues i * c) := by
    rw [hAA, ← map_smul, ← map_one Φ, ← map_add]
    exact congrArg Φ (by ext i j; by_cases hij : i = j <;> simp [hij, mul_comm])
  have hU : ((hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
      star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)).det = 1 := by
    rw [← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one]
  rw [Matrix.det_mul] at hU; rw [h1, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal]; linear_combination (∏ i : Fin N, (1 + hH.eigenvalues i * c)) * hU
section WithVectorProbSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- Log-determinant mutual information for the vector linear Gaussian model `Y = A X + Z`. -/
theorem toReal_mutualInfoRV_vector_linear_gaussian_det {M N : ℕ} {P sigma2 : ℝ} (hP : 0 < P)
    (hsigma2 : 0 < sigma2) (A : Matrix (Fin M) (Fin N) ℝ) {X : Ω → Evec N} {Z : Ω → Evec M}
    (hXZ : IndepFun X Z μ) (hX : HasLaw X (multivariateGaussian 0 (P • 1)) μ)
    (hZ : HasLaw Z (multivariateGaussian 0 (sigma2 • 1)) μ) :
    (mutualInfoRV X (fun ω ↦ A.toEuclideanLin (X ω) + Z ω) μ).toReal =
      2⁻¹ * Real.log (1 + (P / sigma2) • (Aᵀ * A)).det := by
  have hlog_nn : 0 ≤ Real.log (1 + (P / sigma2) • (Aᵀ * A)).det := by
    rw [det_one_add_smul_gram_eq_prod, Real.log_prod fun i _ ↦ by
      linarith [mul_nonneg (gramEigenvalues_nonneg A i) (div_pos hP hsigma2).le]]
    exact Finset.sum_nonneg fun i _ ↦ Real.log_nonneg
      (by linarith [mul_nonneg (gramEigenvalues_nonneg A i) (div_pos hP hsigma2).le])
  rw [mutualInfoRV_vector_linear_gaussian_aux hP hsigma2 A hXZ hX hZ,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hlog_nn)]
/-- Spectral decomposition `(I(X; A X + Z)).toReal = (1/2) * ∑ i, log (1 + λ_i * P / sigma2)`. -/
theorem toReal_mutualInfoRV_vector_linear_gaussian_sum_eigenvalues {M N : ℕ} {P sigma2 : ℝ}
    (hP : 0 < P) (hsigma2 : 0 < sigma2) (A : Matrix (Fin M) (Fin N) ℝ)
    {X : Ω → Evec N} {Z : Ω → Evec M} (hXZ : IndepFun X Z μ)
    (hX : HasLaw X (multivariateGaussian 0 (P • 1)) μ)
    (hZ : HasLaw Z (multivariateGaussian 0 (sigma2 • 1)) μ) :
    (mutualInfoRV X (fun ω ↦ A.toEuclideanLin (X ω) + Z ω) μ).toReal = 2⁻¹ * ∑ i : Fin N,
      Real.log (1 + (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i * P / sigma2) := by
  rw [toReal_mutualInfoRV_vector_linear_gaussian_det hP hsigma2 A hXZ hX hZ,
    det_one_add_smul_gram_eq_prod A (P / sigma2), Real.log_prod fun i _ ↦ by
      linarith [mul_nonneg (gramEigenvalues_nonneg A i) (div_pos hP hsigma2).le]]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_assoc]
/-- Parallel scalar eigenmode consistency: for each `λ_i > 0`, the `i`-th spectral summand equals
the SC-VAMP fixed-point mutual information of a scalar channel with signal power `λ_i * P`. -/
theorem vector_linear_gaussian_eigenmode_scVamp_optimality {M N : ℕ} {P sigma2 : ℝ} (hP : 0 < P)
    (hsigma2 : 0 < sigma2) (A : Matrix (Fin M) (Fin N) ℝ) (i : Fin N)
    (hlam : 0 < (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)
    (y : E₁) {X_i Z_i Z_eff_i : Ω → ℝ}
    (hX_i : HasLaw X_i (gaussianReal 0
      (((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i * P).toNNReal)) μ)
    (hZ_i : HasLaw Z_i (gaussianReal 0 sigma2.toNNReal) μ) (hXZ_i : IndepFun X_i Z_i μ)
    (hZ_eff_i : HasLaw Z_eff_i (gaussianReal 0 (scalarScVampFixedPoint
      ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i * P)
      sigma2 y).vOutA.toNNReal) μ) (hXZ_eff_i : IndepFun X_i Z_eff_i μ) :
    (mutualInfoRV X_i (X_i + Z_eff_i) μ).toReal = 2⁻¹ * Real.log
      (1 + (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i * P / sigma2) := by
  obtain ⟨heq, hval⟩ := scalar_gaussian_channel_scVamp_optimality
    (mul_pos hlam hP) hsigma2 y hX_i hZ_i hXZ_i hZ_eff_i hXZ_eff_i
  exact heq.trans hval
end WithVectorProbSpace
/-- Product-Gaussian realization on `EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)`
satisfying all hypotheses of the vector linear Gaussian mutual information theorem. -/
theorem exists_vector_linear_gaussian_mutualInfoRV {M N : ℕ} {P sigma2 : ℝ} (hP : 0 < P)
    (hsigma2 : 0 < sigma2) (A : Matrix (Fin M) (Fin N) ℝ) :
    let μ : Measure (Evec N × Evec M) :=
      (multivariateGaussian 0 (P • 1)).prod (multivariateGaussian 0 (sigma2 • 1))
    let X := Prod.fst (α := Evec N) (β := Evec M); let Z := Prod.snd (α := Evec N) (β := Evec M)
    IsProbabilityMeasure μ ∧ IndepFun X Z μ ∧ HasLaw X (multivariateGaussian 0 (P • 1)) μ ∧
      HasLaw Z (multivariateGaussian 0 (sigma2 • 1)) μ ∧
      (mutualInfoRV X (fun ω ↦ A.toEuclideanLin (X ω) + Z ω) μ).toReal = 2⁻¹ * ∑ i : Fin N,
        Real.log
          (1 + (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i * P / sigma2) := by
  intro μ X Z
  have hX : HasLaw X (multivariateGaussian 0 (P • 1)) μ :=
    ⟨measurable_fst.aemeasurable, by simp [μ, X, Measure.map_fst_prod]⟩
  have hZ : HasLaw Z (multivariateGaussian 0 (sigma2 • 1)) μ :=
    ⟨measurable_snd.aemeasurable, by simp [μ, Z, Measure.map_snd_prod]⟩
  have hXZ : IndepFun X Z μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]; simp [μ, Measure.map_fst_prod, Measure.map_snd_prod]
  exact ⟨inferInstance, hXZ, hX, hZ,
    toReal_mutualInfoRV_vector_linear_gaussian_sum_eigenvalues hP hsigma2 A hXZ hX hZ⟩
end VectorLinearGaussian

end Papers.arxiv_2601_07095
