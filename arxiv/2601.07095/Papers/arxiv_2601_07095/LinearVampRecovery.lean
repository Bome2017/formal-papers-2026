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

public import PaperLib.Statistics.Bayesian.RidgePrecision
public import Papers.arxiv_2601_07095.SisoDerivation
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Recovery of Bayes-Optimal VAMP for Linear Observations (`arXiv:2601.07095v1`)

Formalization of Section III-D (,
`main.tex` lines 803–863) of Tadashi Wadayama and Takumi Takahashi,
*"Score-Based VAMP with Fisher-Information-Based Onsager Correction"* (`arXiv:2601.07095v1`).

## Source correspondence

- Lines 803–822 (`\eqref{eq:lmmse_def}`): `lmmsePrecision_eq_ridgePrecision`,
  `posDef_lmmsePrecision`, `posDef_lmmsePosteriorCov`, `linearGaussianLikelihood`,
  `gaussKernel_mul_linearGaussianLikelihood_eq`, `condPosteriorMeasure_volume_linearGaussian_eq`,
  `condSmoothedPosteriorMean_volume_linearGaussian_eq`,
  `condSmoothedPosteriorMean_gaussian_linearGaussian_eq`.
- Lines 823–863 (`\eqref{eq:alpha_standard}`): `lmmseCondScore`,
  `sisoPosteriorMean_lmmseCondScore`, `scoreFn_condSmoothedJointDensity_volume_linearGaussian`,
  `vampOnsagerCoeff`, `vampOnsagerCoeff_eq_trace_lmmsePosteriorCov`,
  `hasFDerivAt_lmmseEstimator`, `vecDiv_lmmseEstimator_eq_trace_gain`, `vecDiv_lmmseCondScore`,
  `onsagerCoeff_lmmseCondScore_eq_vampOnsagerCoeff`,
  `integral_onsagerCoeff_lmmseCondScore_eq_vampOnsagerCoeff`, `sisoPosteriorVar_vampOnsagerCoeff`,
  `sisoUpdateFromScore_lmmseCondScore`, `witness_linearVampRecovery`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2601_07095

/-! ### 1. LMMSE Precision, Posterior Covariance, and Linear Gain Properties -/
section LmmseMatrixProperties

/-- `lmmsePrecision A vIn sigmaW2` equals `ridgePrecision` at `Real.sqrt sigmaW2⁻¹ • A`. -/
theorem lmmsePrecision_eq_ridgePrecision {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (vIn : ℝ) {sigmaW2 : ℝ} (hσ : 0 ≤ sigmaW2) :
    lmmsePrecision A vIn sigmaW2 =
      ProbabilityTheory.ridgePrecision (Real.sqrt sigmaW2⁻¹ • A) (fun _ ↦ vIn⁻¹) := by
  have hgram : (Real.sqrt sigmaW2⁻¹ • A)ᵀ * (Real.sqrt sigmaW2⁻¹ • A) = sigmaW2⁻¹ • (Aᵀ * A) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt (inv_nonneg.mpr hσ)]
  have hdiag : Matrix.diagonal (fun _ : Fin N ↦ vIn⁻¹) =
      vIn⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [lmmsePrecision_apply, ProbabilityTheory.ridgePrecision_def, hgram, hdiag, add_comm]

/-- Positive definiteness of `lmmsePrecision A vIn sigmaW2` for `0 < vIn`, `0 < sigmaW2`. -/
theorem posDef_lmmsePrecision {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {vIn sigmaW2 : ℝ}
    (hv : 0 < vIn) (hσ : 0 < sigmaW2) : (lmmsePrecision A vIn sigmaW2).PosDef := by
  rw [lmmsePrecision_eq_ridgePrecision A vIn hσ.le]
  exact ProbabilityTheory.posDef_ridgePrecision _ fun _ ↦ inv_pos.mpr hv

/-- Strict positivity of `(lmmsePrecision A vIn sigmaW2).det` for `0 < vIn`, `0 < sigmaW2`. -/
theorem det_lmmsePrecision_pos {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {vIn sigmaW2 : ℝ}
    (hv : 0 < vIn) (hσ : 0 < sigmaW2) : 0 < (lmmsePrecision A vIn sigmaW2).det :=
  (posDef_lmmsePrecision A hv hσ).det_pos

/-- Positive definiteness of `lmmsePosteriorCov A vIn sigmaW2` for `0 < vIn`, `0 < sigmaW2`. -/
theorem posDef_lmmsePosteriorCov {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {vIn sigmaW2 : ℝ}
    (hv : 0 < vIn) (hσ : 0 < sigmaW2) : (lmmsePosteriorCov A vIn sigmaW2).PosDef := by
  rw [lmmsePosteriorCov_apply]; exact (posDef_lmmsePrecision A hv hσ).inv

/-- Strict positivity of `(lmmsePosteriorCov A vIn sigmaW2).det` for `0 < vIn`, `0 < sigmaW2`. -/
theorem det_lmmsePosteriorCov_pos {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {vIn sigmaW2 : ℝ}
    (hv : 0 < vIn) (hσ : 0 < sigmaW2) : 0 < (lmmsePosteriorCov A vIn sigmaW2).det :=
  (posDef_lmmsePosteriorCov A hv hσ).det_pos

private lemma isSymm_lmmsePrecision {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (vIn sigmaW2 : ℝ) : (lmmsePrecision A vIn sigmaW2).IsSymm := by
  rw [lmmsePrecision_apply]
  have hgram : (Aᵀ * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact (Matrix.isSymm_one.smul vIn⁻¹).add (hgram.smul sigmaW2⁻¹)

/-- Symmetry of `lmmsePosteriorCov A vIn sigmaW2`. -/
theorem isSymm_lmmsePosteriorCov {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (vIn sigmaW2 : ℝ) : (lmmsePosteriorCov A vIn sigmaW2).IsSymm := by
  rw [lmmsePosteriorCov_apply]; exact (isSymm_lmmsePrecision A vIn sigmaW2).inv

/-- Right inverse identity `lmmsePrecision * lmmsePosteriorCov = 1`. -/
theorem lmmsePrecision_mul_lmmsePosteriorCov {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {vIn sigmaW2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaW2) :
    lmmsePrecision A vIn sigmaW2 * lmmsePosteriorCov A vIn sigmaW2 = 1 := by
  rw [lmmsePosteriorCov_apply]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_lmmsePrecision_pos A hv hσ).ne')

/-- Left inverse identity `lmmsePosteriorCov * lmmsePrecision = 1`. -/
theorem lmmsePosteriorCov_mul_lmmsePrecision {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {vIn sigmaW2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaW2) :
    lmmsePosteriorCov A vIn sigmaW2 * lmmsePrecision A vIn sigmaW2 = 1 := by
  rw [lmmsePosteriorCov_apply]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_lmmsePrecision_pos A hv hσ).ne')

private lemma inv_lmmsePosteriorCov_eq_lmmsePrecision {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {vIn sigmaW2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaW2) :
    (lmmsePosteriorCov A vIn sigmaW2)⁻¹ = lmmsePrecision A vIn sigmaW2 :=
  Matrix.inv_eq_right_inv (lmmsePosteriorCov_mul_lmmsePrecision A hv hσ)

/-- Applying `lmmsePrecision` to `lmmseEstimator` recovers `vIn⁻¹ • xIn + sigmaW2⁻¹ • Aᵀ y`. -/
theorem lmmsePrecision_toEuclideanLin_lmmseEstimator {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {vIn sigmaW2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaW2)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    (lmmsePrecision A vIn sigmaW2).toEuclideanLin (lmmseEstimator A vIn sigmaW2 xIn y) =
      vIn⁻¹ • xIn + sigmaW2⁻¹ • Aᵀ.toEuclideanLin y := by
  rw [lmmseEstimator_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    lmmsePrecision_mul_lmmsePosteriorCov A hv hσ]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

/-- Affine decomposition $\hat{\bm{x}}_{\mathrm{LMMSE}} = \bm{K}\bm{x}_{\mathrm{in}} +
\bm{\Sigma}_{\mathrm{post}}(\sigma_w^{-2}\bm{A}^\top\bm{y})$. -/
theorem lmmseEstimator_eq_gain_add_offset {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (vIn sigmaW2 : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    lmmseEstimator A vIn sigmaW2 xIn y =
      (lmmseGainMatrix A vIn sigmaW2).toEuclideanLin xIn +
        (lmmsePosteriorCov A vIn sigmaW2).toEuclideanLin (sigmaW2⁻¹ • Aᵀ.toEuclideanLin y) := by
  rw [lmmseEstimator_apply, map_add, map_smul, lmmseGainMatrix_apply]
  congr 1; rw [map_smul, LinearMap.smul_apply]

end LmmseMatrixProperties

/-! ### 2. Linear Gaussian Likelihood, Posterior Measure, and LMMSE Mean -/
section LinearGaussianPosterior

/-- Gaussian likelihood $p(\bm{y} \mid \bm{x}) = \mathcal{N}(\bm{y}; \bm{A}\bm{x},
\sigma_w^2 \bm{I}_M)$ of the linear model $\bm{y} = \bm{A}\bm{x} + \bm{n}$. -/
noncomputable def linearGaussianLikelihood {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (sigmaW2 : ℝ) (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  gaussKernel M sigmaW2 y (A.toEuclideanLin x)

theorem linearGaussianLikelihood_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (sigmaW2 : ℝ)
    (y : EuclideanSpace ℝ (Fin M)) : linearGaussianLikelihood A sigmaW2 y =
      fun x ↦ gaussKernel M sigmaW2 y (A.toEuclideanLin x) := by rfl

@[simp, grind =]
theorem linearGaussianLikelihood_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (sigmaW2 : ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    linearGaussianLikelihood A sigmaW2 y x = gaussKernel M sigmaW2 y (A.toEuclideanLin x) := by rfl

private lemma continuous_linearGaussianLikelihood {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (sigmaW2 : ℝ) (y : EuclideanSpace ℝ (Fin M)) :
    Continuous (linearGaussianLikelihood A sigmaW2 y) := by
  simp only [linearGaussianLikelihood_def, gaussKernel_def]
  exact (contDiff_isotropicGaussianPDF sigmaW2 (k := 0)).continuous.comp
    (continuous_const.sub (LinearMap.continuous_of_finiteDimensional A.toEuclideanLin))

private lemma inner_toEuclideanLin_symm {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsSymm)
    (u v : EuclideanSpace ℝ (Fin N)) : ⟪u, S.toEuclideanLin v⟫ = ⟪v, S.toEuclideanLin u⟫ := by
  have hadj : S.toEuclideanLin.adjoint = S.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hS.eq]
  rw [← LinearMap.adjoint_inner_left, hadj, real_inner_comm]

private lemma inner_transpose_toEuclideanLin {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    ⟪x, Aᵀ.toEuclideanLin y⟫ = ⟪y, A.toEuclideanLin x⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, real_inner_comm]

private lemma inner_lmmsePrecision_self {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (vIn sigmaW2 : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪x, (lmmsePrecision A vIn sigmaW2).toEuclideanLin x⟫ =
      vIn⁻¹ * ‖x‖ ^ 2 + sigmaW2⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 := by
  have hone : (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin x = x := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hgram : ⟪x, (Aᵀ * A).toEuclideanLin x⟫ = ‖A.toEuclideanLin x‖ ^ 2 := by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin A (1 : Matrix (Fin M) (Fin M) ℝ) x
    simp only [Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] at h
    rw [← real_inner_self_eq_norm_sq]; exact h.symm
  rw [lmmsePrecision_apply, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, inner_add_right, inner_smul_right, inner_smul_right, hone,
    real_inner_self_eq_norm_sq, hgram]

private noncomputable def linearGaussianMarginalConst {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (vIn sigmaW2 : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) : ℝ :=
  let μ := lmmseEstimator A vIn sigmaW2 xIn y
  let S := lmmsePosteriorCov A vIn sigmaW2
  let P := lmmsePrecision A vIn sigmaW2
  let pre := (2 * Real.pi * vIn) ^ (-(N : ℝ) / 2) * (2 * Real.pi * sigmaW2) ^ (-(M : ℝ) / 2) /
    ((2 * Real.pi) ^ (-(N : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
  pre * Real.exp (-(vIn⁻¹ * ‖xIn‖ ^ 2 + sigmaW2⁻¹ * ‖y‖ ^ 2 - ⟪μ, P.toEuclideanLin μ⟫) / 2)

private lemma linearGaussianMarginalConst_pos {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {vIn sigmaW2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaW2)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    0 < linearGaussianMarginalConst A vIn sigmaW2 xIn y := by
  have hdet := det_lmmsePosteriorCov_pos A hv hσ
  dsimp only [linearGaussianMarginalConst]; positivity

private lemma gaussKernel_mul_linearGaussianLikelihood_eq_const {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) {vIn sigmaW2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaW2)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) :
    gaussKernel N vIn xIn x * linearGaussianLikelihood A sigmaW2 y x =
      linearGaussianMarginalConst A vIn sigmaW2 xIn y *
        multivariateGaussianPDFReal (lmmseEstimator A vIn sigmaW2 xIn y)
          (lmmsePosteriorCov A vIn sigmaW2) x := by
  let μ := lmmseEstimator A vIn sigmaW2 xIn y
  let S := lmmsePosteriorCov A vIn sigmaW2
  let P := lmmsePrecision A vIn sigmaW2
  have hdet : 0 < S.det := det_lmmsePosteriorCov_pos A hv hσ
  have hquad_rhs : ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ =
      ⟪x, P.toEuclideanLin x⟫ - 2 * ⟪x, P.toEuclideanLin μ⟫ + ⟪μ, P.toEuclideanLin μ⟫ := by
    rw [inv_lmmsePosteriorCov_eq_lmmsePrecision A hv hσ, map_sub, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_toEuclideanLin_symm (isSymm_lmmsePrecision A vIn sigmaW2) μ x]; ring
  have hquad_lhs : vIn⁻¹ * ‖xIn - x‖ ^ 2 + sigmaW2⁻¹ * ‖y - A.toEuclideanLin x‖ ^ 2 =
      (vIn⁻¹ * ‖xIn‖ ^ 2 + sigmaW2⁻¹ * ‖y‖ ^ 2 - ⟪μ, P.toEuclideanLin μ⟫) +
        ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ := by
    have hlin : ⟪x, P.toEuclideanLin μ⟫ =
        vIn⁻¹ * ⟪x, xIn⟫ + sigmaW2⁻¹ * ⟪x, Aᵀ.toEuclideanLin y⟫ := by
      rw [lmmsePrecision_toEuclideanLin_lmmseEstimator A hv hσ xIn y, inner_add_right,
        inner_smul_right, inner_smul_right]
    rw [norm_sub_sq_real xIn x, norm_sub_sq_real y (A.toEuclideanLin x), real_inner_comm x xIn,
      ← inner_transpose_toEuclideanLin A x y, hquad_rhs, hlin]
    dsimp only [P]; rw [inner_lmmsePrecision_self A vIn sigmaW2 x]; ring
  have hexp_eq : Real.exp (-‖xIn - x‖ ^ 2 / (2 * vIn)) *
        Real.exp (-‖y - A.toEuclideanLin x‖ ^ 2 / (2 * sigmaW2)) =
      Real.exp (-(vIn⁻¹ * ‖xIn‖ ^ 2 + sigmaW2⁻¹ * ‖y‖ ^ 2 - ⟪μ, P.toEuclideanLin μ⟫) / 2) *
        Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [show -‖xIn - x‖ ^ 2 / (2 * vIn) + -‖y - A.toEuclideanLin x‖ ^ 2 / (2 * sigmaW2) =
        -(vIn⁻¹ * ‖xIn - x‖ ^ 2 + sigmaW2⁻¹ * ‖y - A.toEuclideanLin x‖ ^ 2) / 2 by
      field_simp [hv.ne', hσ.ne']; ring, hquad_lhs]
    ring
  have hden : (2 * Real.pi) ^ (-(N : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) ≠ 0 := by positivity
  rw [linearGaussianLikelihood_apply, gaussKernel_of_pos hv, gaussKernel_of_pos hσ,
    multivariateGaussianPDFReal_def, Fintype.card_fin]
  dsimp only [linearGaussianMarginalConst]
  rw [mul_mul_mul_comm, hexp_eq]
  dsimp only [μ, S, P] at hden ⊢; field_simp [hden]; rw [div_self (by positivity)]

/-- **Completion-of-square density factorization**: `gaussKernel N vIn xIn x *
linearGaussianLikelihood A sigmaW2 y x` equals a positive constant times
`multivariateGaussianPDFReal (lmmseEstimator ...) (lmmsePosteriorCov ...) x`. -/
theorem gaussKernel_mul_linearGaussianLikelihood_eq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {vIn sigmaW2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaW2)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin N),
      gaussKernel N vIn xIn x * linearGaussianLikelihood A sigmaW2 y x =
        C * multivariateGaussianPDFReal
          (lmmseEstimator A vIn sigmaW2 xIn y) (lmmsePosteriorCov A vIn sigmaW2) x :=
  ⟨linearGaussianMarginalConst A vIn sigmaW2 xIn y, linearGaussianMarginalConst_pos A hv hσ xIn y,
    fun x ↦ gaussKernel_mul_linearGaussianLikelihood_eq_const A hv hσ xIn y x⟩

private lemma integral_multivariateGaussianPDFReal_eq_one {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ (Fin N)) :
    ∫ x, multivariateGaussianPDFReal m S x = 1 := by
  have h1 : ∫ _ : EuclideanSpace ℝ (Fin N), (1 : ℝ) ∂(multivariateGaussian m S) = 1 := by simp
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m, multivariateGaussianPDF_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_multivariateGaussianPDFReal m S).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S))] at h1
  simpa only [smul_eq_mul, mul_one] using h1

private lemma condSmoothedJointDensity_volume_linearGaussian_eq {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) {vIn sigmaW2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaW2)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    condSmoothedJointDensity volume (linearGaussianLikelihood A sigmaW2 y) vIn xIn =
      linearGaussianMarginalConst A vIn sigmaW2 xIn y := by
  rw [condSmoothedJointDensity_apply]
  simp_rw [gaussKernel_mul_linearGaussianLikelihood_eq_const A hv hσ xIn y]
  rw [integral_const_mul,
    integral_multivariateGaussianPDFReal_eq_one (posDef_lmmsePosteriorCov A hv hσ), mul_one]

/-- Strict positivity of the Lebesgue-prior smoothed joint density for `0 < vIn`, `0 < sigmaW2`. -/
theorem condSmoothedJointDensity_volume_linearGaussian_pos {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) {vIn sigmaW2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaW2)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    0 < condSmoothedJointDensity volume (linearGaussianLikelihood A sigmaW2 y) vIn xIn := by
  rw [condSmoothedJointDensity_volume_linearGaussian_eq A hv hσ xIn y]
  exact linearGaussianMarginalConst_pos A hv hσ xIn y

/-- Conditional Bayesian posterior measure under flat Lebesgue prior and linear Gaussian
likelihood equals `multivariateGaussian (lmmseEstimator ...) (lmmsePosteriorCov ...)`. -/
theorem condPosteriorMeasure_volume_linearGaussian_eq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {vIn sigmaW2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaW2)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    condPosteriorMeasure volume (linearGaussianLikelihood A sigmaW2 y) vIn xIn =
      multivariateGaussian
        (lmmseEstimator A vIn sigmaW2 xIn y) (lmmsePosteriorCov A vIn sigmaW2) := by
  have hC := linearGaussianMarginalConst_pos A hv hσ xIn y
  let C := linearGaussianMarginalConst A vIn sigmaW2 xIn y
  let μ := lmmseEstimator A vIn sigmaW2 xIn y
  let S := lmmsePosteriorCov A vIn sigmaW2
  rw [condPosteriorMeasure_apply, condSmoothedJointDensity_volume_linearGaussian_eq A hv hσ xIn y]
  simp_rw [gaussKernel_mul_linearGaussianLikelihood_eq_const A hv hσ xIn y,
    ENNReal.ofReal_mul hC.le]
  rw [show (fun x ↦ ENNReal.ofReal C * ENNReal.ofReal (multivariateGaussianPDFReal μ S x)) =
      ENNReal.ofReal C • fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal μ S x) from rfl,
    withDensity_smul (ENNReal.ofReal C) (measurable_multivariateGaussianPDFReal μ S).ennreal_ofReal,
    smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le), inv_mul_cancel₀ hC.ne',
    ENNReal.ofReal_one, one_smul, ← multivariateGaussianPDF_def,
    ← TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_lmmsePosteriorCov A hv hσ)]

/-- **Equation `\eqref{eq:lmmse_def}` (Lebesgue prior)**: `condSmoothedPosteriorMean` under
`linearGaussianLikelihood A sigmaW2 y` equals `lmmseEstimator A vIn sigmaW2 xIn y`. -/
theorem condSmoothedPosteriorMean_volume_linearGaussian_eq {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) {vIn sigmaW2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaW2)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    condSmoothedPosteriorMean volume (linearGaussianLikelihood A sigmaW2 y) vIn xIn =
      lmmseEstimator A vIn sigmaW2 xIn y := by
  have hmeas := (continuous_linearGaussianLikelihood A sigmaW2 y).measurable
  have hnn : ∀ x, 0 ≤ linearGaussianLikelihood A sigmaW2 y x :=
    fun x ↦ gaussKernel_nonneg sigmaW2 y (A.toEuclideanLin x)
  rw [← integral_id_condPosteriorMeasure volume hmeas hnn vIn xIn,
    condPosteriorMeasure_volume_linearGaussian_eq A hv hσ xIn y, integral_id_multivariateGaussian]

private lemma integral_multivariateGaussian_zero_smul_one {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v0 : ℝ} (hv0 : 0 < v0)
    (f : EuclideanSpace ℝ (Fin N) → F) :
    ∫ x, f x ∂(multivariateGaussian 0 (v0 • 1)) = ∫ x, gaussKernel N v0 0 x • f x := by
  let S0 : Matrix (Fin N) (Fin N) ℝ := v0 • 1
  have hS_inv : S0⁻¹ = v0⁻¹ • 1 := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hv0.ne', one_smul,
      Matrix.one_mul]
  have hdet : S0.det = v0 ^ N := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hrpow : (v0 ^ N) ^ (-(1 : ℝ) / 2) = v0 ^ (-(N : ℝ) / 2) := by
    rw [← Real.rpow_natCast v0 N, ← Real.rpow_mul hv0.le]; congr 1; ring
  have hpdf : ∀ x, multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin N)) S0 x =
      gaussKernel N v0 0 x := fun x ↦ by
    rw [multivariateGaussianPDFReal_def]; dsimp only
    rw [Fintype.card_fin, hdet, hrpow, ← Real.mul_rpow (by positivity) hv0.le, hS_inv, sub_zero,
      map_smul, LinearMap.smul_apply, show (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin x = x by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_one],
      inner_smul_right, real_inner_self_eq_norm_sq, gaussKernel_of_pos hv0, zero_sub, norm_neg]
    congr 2; ring
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity
      (Matrix.PosDef.one.smul hv0 : S0.PosDef) 0,
    multivariateGaussianPDF_def, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin N)) S0).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg 0 S0))]
  simp_rw [hpdf]

/-- **Equation `\eqref{eq:lmmse_def}` (proper Gaussian prior)**: for `X ∼ N(0, v0 I_N)` with
`0 < v0`, `condSmoothedPosteriorMean` equals `lmmseEstimator` at `(v0⁻¹ + vIn⁻¹)⁻¹` and
`((v0⁻¹ + vIn⁻¹)⁻¹ * vIn⁻¹) • xIn`. -/
theorem condSmoothedPosteriorMean_gaussian_linearGaussian_eq {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) {v0 vIn sigmaW2 : ℝ} (hv0 : 0 < v0) (hv : 0 < vIn)
    (hσ : 0 < sigmaW2) (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    condSmoothedPosteriorMean (multivariateGaussian 0 (v0 • 1))
        (linearGaussianLikelihood A sigmaW2 y) vIn xIn =
      lmmseEstimator A ((v0⁻¹ + vIn⁻¹)⁻¹) sigmaW2 (((v0⁻¹ + vIn⁻¹)⁻¹ * vIn⁻¹) • xIn) y := by
  let vEff := (v0⁻¹ + vIn⁻¹)⁻¹
  let xEff := (vEff * vIn⁻¹) • xIn
  have hvEff : 0 < vEff := inv_pos.mpr (add_pos (inv_pos.mpr hv0) (inv_pos.mpr hv))
  let c := gaussKernel N (vIn + v0) xIn 0
  have hc : 0 < c := gaussKernel_pos (add_pos hv hv0) xIn 0
  have hker (x : EuclideanSpace ℝ (Fin N)) : gaussKernel N v0 0 x *
      (gaussKernel N vIn xIn x * linearGaussianLikelihood A sigmaW2 y x) =
      c * (gaussKernel N vEff xEff x * linearGaussianLikelihood A sigmaW2 y x) := by
    have h := gaussKernel_mul_gaussKernel_eq hv hv0 xIn 0 x; dsimp only at h
    have hv_eq : (vIn⁻¹ + v0⁻¹)⁻¹ = vEff := by simp [vEff, add_comm]
    have hx_eq : vEff • (vIn⁻¹ • xIn + v0⁻¹ • (0 : EuclideanSpace ℝ (Fin N))) = xEff := by
      simp [xEff, smul_smul]
    rw [hv_eq] at h; rw [hx_eq] at h
    rw [← mul_assoc, mul_comm (gaussKernel N v0 0 x), h, mul_assoc]
  have hden : condSmoothedJointDensity (multivariateGaussian 0 (v0 • 1))
      (linearGaussianLikelihood A sigmaW2 y) vIn xIn =
      c * condSmoothedJointDensity volume (linearGaussianLikelihood A sigmaW2 y) vEff xEff := by
    rw [condSmoothedJointDensity_apply, integral_multivariateGaussian_zero_smul_one hv0]
    simp_rw [smul_eq_mul, hker, integral_const_mul, ← condSmoothedJointDensity_apply]
  have hnum : ∫ x, (gaussKernel N vIn xIn x * linearGaussianLikelihood A sigmaW2 y x) • x
        ∂(multivariateGaussian 0 (v0 • 1)) =
      c • ∫ x, (gaussKernel N vEff xEff x * linearGaussianLikelihood A sigmaW2 y x) • x := by
    rw [integral_multivariateGaussian_zero_smul_one hv0]
    simp_rw [smul_smul, hker, ← smul_smul, integral_smul]
  rw [condSmoothedPosteriorMean_apply, hden, hnum, mul_inv, smul_smul, mul_right_comm c⁻¹ _ c,
    inv_mul_cancel₀ hc.ne', one_mul, ← condSmoothedPosteriorMean_apply,
    condSmoothedPosteriorMean_volume_linearGaussian_eq A hvEff hσ xEff y]

end LinearGaussianPosterior

/-! ### 3. Backward Tweedie Score, Jacobian Trace, and Onsager Equivalence -/
section BackwardTweedieAndOnsager

/-- Backward Tweedie conditional score $s(\bm{x}_{\mathrm{in}} \mid \bm{y}) =
v_{\mathrm{in}}^{-1} (\hat{\bm{x}}_{\mathrm{LMMSE}} - \bm{x}_{\mathrm{in}})$. -/
noncomputable def lmmseCondScore {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin N) :=
  vIn⁻¹ • (lmmseEstimator A vIn sigmaW2 xIn y - xIn)

theorem lmmseCondScore_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) : lmmseCondScore A vIn
      sigmaW2 xIn y = vIn⁻¹ • (lmmseEstimator A vIn sigmaW2 xIn y - xIn) := by rfl

@[simp, grind =]
theorem lmmseCondScore_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) : lmmseCondScore A vIn
      sigmaW2 xIn y = vIn⁻¹ • (lmmseEstimator A vIn sigmaW2 xIn y - xIn) := by rfl

/-- Backward Tweedie recovery: `sisoPosteriorMean` at `lmmseCondScore` gives `lmmseEstimator`. -/
theorem sisoPosteriorMean_lmmseCondScore {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {vIn : ℝ}
    (hv : vIn ≠ 0) (sigmaW2 : ℝ) (xIn : EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin M)) :
    sisoPosteriorMean xIn vIn (lmmseCondScore A vIn sigmaW2 xIn y) =
      lmmseEstimator A vIn sigmaW2 xIn y := by
  rw [sisoPosteriorMean_apply, lmmseCondScore_apply, smul_smul, mul_inv_cancel₀ hv, one_smul,
    add_sub_cancel]

/-- Exact score identity: $\nabla_{\bm{x}_{\mathrm{in}}} \log p(\bm{x}_{\mathrm{in}}, \bm{y}) =
s_{\mathrm{LMMSE}}(\bm{x}_{\mathrm{in}} \mid \bm{y})$. -/
theorem scoreFn_condSmoothedJointDensity_volume_linearGaussian {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) {vIn sigmaW2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaW2)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    scoreFn (condSmoothedJointDensity volume (linearGaussianLikelihood A sigmaW2 y) vIn) xIn =
      lmmseCondScore A vIn sigmaW2 xIn y := by
  let S := lmmsePosteriorCov A vIn sigmaW2
  let S_clm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) S
  let g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun u ↦ vIn⁻¹ • u + sigmaW2⁻¹ • Aᵀ.toEuclideanLin y
  have hg_est : ∀ u, lmmseEstimator A vIn sigmaW2 u y = S_clm (g u) := fun u ↦ by
    rw [lmmseEstimator_apply, Matrix.toEuclideanCLM_apply]
  let pre := (2 * Real.pi * vIn) ^ (-(N : ℝ) / 2) * (2 * Real.pi * sigmaW2) ^ (-(M : ℝ) / 2) /
    ((2 * Real.pi) ^ (-(N : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
  have hdet : 0 < S.det := det_lmmsePosteriorCov_pos A hv hσ
  have hpre : 0 < pre := by positivity
  have hg_fd : HasFDerivAt g (vIn⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) xIn :=
    ((hasFDerivAt_id xIn).const_smul vIn⁻¹).add_const _
  have hSg_fd : HasFDerivAt (fun u ↦ S_clm (g u))
      (S_clm.comp (vIn⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) xIn :=
    S_clm.hasFDerivAt.comp xIn hg_fd
  have hinner_fd : HasFDerivAt (fun u ↦ ⟪S_clm (g u), g u⟫)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        ((2 * vIn⁻¹) • lmmseEstimator A vIn sigmaW2 xIn y)) xIn := by
    refine (hSg_fd.inner ℝ hg_fd).congr_fderiv ?_; ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, smul_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    rw [← hg_est xIn, inner_smul_right, real_inner_comm (g xIn) (S_clm (vIn⁻¹ • w)),
      Matrix.toEuclideanCLM_apply,
      inner_toEuclideanLin_symm (isSymm_lmmsePosteriorCov A vIn sigmaW2) (g xIn) (vIn⁻¹ • w),
      inner_smul_left, ← Matrix.toEuclideanCLM_apply, ← hg_est xIn,
      real_inner_comm w (lmmseEstimator A vIn sigmaW2 xIn y), starRingEnd_apply, star_trivial]
    ring
  have hnorm_fd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ vIn⁻¹ * ‖u‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) ((2 * vIn⁻¹) • xIn)) xIn := by
    refine ((hasFDerivAt_id xIn).norm_sq.const_mul vIn⁻¹).congr_fderiv ?_; ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq, smul_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]; ring
  have hquad_fd : HasFDerivAt (fun u ↦ Real.log (linearGaussianMarginalConst A vIn sigmaW2 u y))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        (lmmseCondScore A vIn sigmaW2 xIn y)) xIn := by
    rw [show (fun u ↦ Real.log (linearGaussianMarginalConst A vIn sigmaW2 u y)) = fun u ↦
        Real.log pre + (2 : ℝ)⁻¹ * (-(vIn⁻¹ * ‖u‖ ^ 2 + sigmaW2⁻¹ * ‖y‖ ^ 2 -
          ⟪S_clm (g u), g u⟫)) from funext fun u ↦ by
      dsimp only [linearGaussianMarginalConst]
      rw [lmmsePrecision_toEuclideanLin_lmmseEstimator A hv hσ u y, hg_est u,
        Real.log_mul hpre.ne' (Real.exp_pos _).ne', Real.log_exp]; dsimp only [g]; ring]
    refine ((((hnorm_fd.add_const (sigmaW2⁻¹ * ‖y‖ ^ 2)).sub hinner_fd).neg.const_mul
      (2 : ℝ)⁻¹).const_add (Real.log pre)).congr_fderiv ?_; ext w
    simp only [smul_apply, neg_apply, sub_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      inner_smul_left, starRingEnd_apply, star_trivial, lmmseCondScore_apply, inner_sub_left]; ring
  simp_rw [scoreFn_apply, condSmoothedJointDensity_volume_linearGaussian_eq A hv hσ _ y]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hquad_fd).gradient

/-- Standard Bayes-optimal VAMP Onsager coefficient
$\alpha_{\mathrm{VAMP}} = \frac{1}{N}\mathrm{Tr}(\bm{K})$. -/
noncomputable def vampOnsagerCoeff {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (vIn sigmaW2 : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * (lmmseGainMatrix A vIn sigmaW2).trace

theorem vampOnsagerCoeff_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ) :
    vampOnsagerCoeff A vIn sigmaW2 = (N : ℝ)⁻¹ * (lmmseGainMatrix A vIn sigmaW2).trace := by rfl

@[simp, grind =]
theorem vampOnsagerCoeff_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ) :
    vampOnsagerCoeff A vIn sigmaW2 = (N : ℝ)⁻¹ * (lmmseGainMatrix A vIn sigmaW2).trace := by rfl

/-- **Equation `\eqref{eq:alpha_standard}`**: $\alpha_{\mathrm{VAMP}} =
\frac{1}{N v_{\mathrm{in}}}\mathrm{Tr}(\bm{\Sigma}_{\mathrm{post}})$. -/
theorem vampOnsagerCoeff_eq_trace_lmmsePosteriorCov {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (vIn sigmaW2 : ℝ) :
    vampOnsagerCoeff A vIn sigmaW2 =
      ((N : ℝ) * vIn)⁻¹ * (lmmsePosteriorCov A vIn sigmaW2).trace := by
  rw [vampOnsagerCoeff_apply, lmmseGainMatrix_apply, Matrix.trace_smul, smul_eq_mul,
    mul_inv_rev]; ring

/-- Fréchet derivative of `u ↦ lmmseEstimator A vIn sigmaW2 u y` equals `toEuclideanCLM K`. -/
theorem hasFDerivAt_lmmseEstimator {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (vIn sigmaW2 : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    HasFDerivAt (fun u ↦ lmmseEstimator A vIn sigmaW2 u y)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (lmmseGainMatrix A vIn sigmaW2)) xIn := by
  rw [show (fun u ↦ lmmseEstimator A vIn sigmaW2 u y) = fun u ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (lmmseGainMatrix A vIn sigmaW2) u +
        (lmmsePosteriorCov A vIn sigmaW2).toEuclideanLin (sigmaW2⁻¹ • Aᵀ.toEuclideanLin y) from
    funext fun u ↦ by rw [lmmseEstimator_eq_gain_add_offset, Matrix.toEuclideanCLM_apply]]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (lmmseGainMatrix A vIn sigmaW2)).hasFDerivAt.add_const _

/-- Divergence of `lmmseEstimator` equals $\mathrm{Tr}(\bm{K})$. -/
theorem vecDiv_lmmseEstimator_eq_trace_gain {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (vIn sigmaW2 : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    vecDiv (fun u ↦ lmmseEstimator A vIn sigmaW2 u y) xIn =
      (lmmseGainMatrix A vIn sigmaW2).trace := by
  rw [vecDiv_eq_sum, (hasFDerivAt_lmmseEstimator A vIn sigmaW2 xIn y).fderiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (lmmseGainMatrix A vIn sigmaW2))
    (EuclideanSpace.single i 1)).ofLp i = lmmseGainMatrix A vIn sigmaW2 i i
  rw [Matrix.toEuclideanCLM_apply_apply]; simp [EuclideanSpace.single, PiLp.single_apply]

/-- Divergence of `lmmseCondScore`:
$\nabla_{\bm{x}_{\mathrm{in}}} \cdot s_{\mathrm{LMMSE}}(\bm{x}_{\mathrm{in}} \mid \bm{y}) =
v_{\mathrm{in}}^{-1} (\mathrm{Tr}(\bm{K}) - N)$. -/
theorem vecDiv_lmmseCondScore {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (vIn sigmaW2 : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    vecDiv (fun u ↦ lmmseCondScore A vIn sigmaW2 u y) xIn =
      vIn⁻¹ * ((lmmseGainMatrix A vIn sigmaW2).trace - (N : ℝ)) := by
  have hfd : HasFDerivAt (fun u ↦ lmmseCondScore A vIn sigmaW2 u y)
      (vIn⁻¹ • (Matrix.toEuclideanCLM (𝕜 := ℝ) (lmmseGainMatrix A vIn sigmaW2) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) xIn := by
    simp_rw [lmmseCondScore_def]
    exact ((hasFDerivAt_lmmseEstimator A vIn sigmaW2 xIn y).sub (hasFDerivAt_id xIn)).const_smul
      vIn⁻¹
  have hK := vecDiv_lmmseEstimator_eq_trace_gain A vIn sigmaW2 xIn y
  rw [vecDiv_apply, (hasFDerivAt_lmmseEstimator A vIn sigmaW2 xIn y).fderiv] at hK
  rw [vecDiv_apply, hfd.fderiv]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
      (vIn⁻¹ • ((Matrix.toEuclideanCLM (𝕜 := ℝ) (lmmseGainMatrix A vIn sigmaW2)).toLinearMap -
        LinearMap.id)) = _
  rw [map_smul, map_sub, hK, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul]

/-- Pointwise Onsager equivalence $\alpha_{\mathrm{score}} = \alpha_{\mathrm{VAMP}}$ for `N > 0`,
`vIn ≠ 0`. -/
theorem onsagerCoeff_lmmseCondScore_eq_vampOnsagerCoeff {M N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin M) (Fin N) ℝ) {vIn : ℝ} (hv : vIn ≠ 0) (sigmaW2 : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    onsagerCoeff N vIn (-vecDiv (fun u ↦ lmmseCondScore A vIn sigmaW2 u y) xIn) =
      vampOnsagerCoeff A vIn sigmaW2 := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [onsagerCoeff_apply, vecDiv_lmmseCondScore A vIn sigmaW2 xIn y, vampOnsagerCoeff_apply]
  field_simp [hN_ne, hv]; ring

/-- Expectation-level Onsager equivalence $\alpha_{\mathrm{score}} = \alpha_{\mathrm{VAMP}}$
over any probability measure `μXin` on `EuclideanSpace ℝ (Fin N)`. -/
theorem integral_onsagerCoeff_lmmseCondScore_eq_vampOnsagerCoeff {M N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin M) (Fin N) ℝ) {vIn : ℝ} (hv : vIn ≠ 0) (sigmaW2 : ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (μXin : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure μXin] :
    onsagerCoeff N vIn (-∫ xIn, vecDiv (fun u ↦ lmmseCondScore A vIn sigmaW2 u y) xIn ∂μXin) =
      vampOnsagerCoeff A vIn sigmaW2 := by
  have hconst : (fun xIn ↦ vecDiv (fun u ↦ lmmseCondScore A vIn sigmaW2 u y) xIn) =
      fun _ ↦ vIn⁻¹ * ((lmmseGainMatrix A vIn sigmaW2).trace - (N : ℝ)) :=
    funext fun xIn ↦ vecDiv_lmmseCondScore A vIn sigmaW2 xIn y
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [hconst, integral_const, smul_eq_mul, probReal_univ, one_mul, onsagerCoeff_apply,
    vampOnsagerCoeff_apply]
  field_simp [hN_ne, hv]; ring

/-- Posterior variance consistency: `sisoPosteriorVar vIn (vampOnsagerCoeff A vIn sigmaW2)`
equals $\frac{1}{N}\mathrm{Tr}(\bm{\Sigma}_{\mathrm{post}})$ for `vIn ≠ 0`. -/
theorem sisoPosteriorVar_vampOnsagerCoeff {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {vIn : ℝ}
    (hv : vIn ≠ 0) (sigmaW2 : ℝ) :
    sisoPosteriorVar vIn (vampOnsagerCoeff A vIn sigmaW2) =
      (N : ℝ)⁻¹ * (lmmsePosteriorCov A vIn sigmaW2).trace := by
  rw [sisoPosteriorVar_apply, vampOnsagerCoeff_eq_trace_lmmsePosteriorCov, mul_inv_rev,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hv, one_mul]

/-- Full recovery of Bayes-optimal linear VAMP from the score-based SISO update driven by
`lmmseCondScore` and `J = -∫ vecDiv lmmseCondScore ∂μXin`. -/
theorem sisoUpdateFromScore_lmmseCondScore {M N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin M) (Fin N) ℝ) {vIn : ℝ} (hv : vIn ≠ 0) (sigmaW2 : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M))
    (μXin : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μXin] :
    let J := -∫ w, vecDiv (fun u ↦ lmmseCondScore A vIn sigmaW2 u y) w ∂μXin
    sisoPosteriorMean xIn vIn (lmmseCondScore A vIn sigmaW2 xIn y) =
        lmmseEstimator A vIn sigmaW2 xIn y ∧
      sisoPosteriorVar vIn (onsagerCoeff N vIn J) =
        (N : ℝ)⁻¹ * (lmmsePosteriorCov A vIn sigmaW2).trace ∧
      (sisoUpdateFromScore xIn vIn (lmmseCondScore A vIn sigmaW2 xIn y) J).xOut =
        sisoExtrinsicMean (lmmseEstimator A vIn sigmaW2 xIn y) xIn
          (vampOnsagerCoeff A vIn sigmaW2) ∧
      (sisoUpdateFromScore xIn vIn (lmmseCondScore A vIn sigmaW2 xIn y) J).vOut =
        sisoExtrinsicVar vIn (vampOnsagerCoeff A vIn sigmaW2) := by
  intro J
  have hα := integral_onsagerCoeff_lmmseCondScore_eq_vampOnsagerCoeff hN A hv sigmaW2 y μXin
  have hx := sisoPosteriorMean_lmmseCondScore A hv sigmaW2 xIn y
  refine ⟨hx, ?_, ?_, ?_⟩
  · rw [hα]; exact sisoPosteriorVar_vampOnsagerCoeff A hv sigmaW2
  · rw [sisoUpdateFromScore_xOut, hx, hα]
  · rw [sisoUpdateFromScore_vOut, hα]

/-- Concrete non-vacuity witness on `N = 2, M = 1` (`A = [1, 1]`, `vIn = 1`, `sigmaW2 = 1`,
`xIn = (1, 0)`, `y = (2)`, `μXin = stdGaussian`) verifying `vampOnsagerCoeff = 2 / 3`. -/
theorem witness_linearVampRecovery :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let xIn : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    let μXin : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let J := -∫ w, vecDiv (fun u ↦ lmmseCondScore A 1 1 u y) w ∂μXin
    (lmmsePrecision A 1 1).PosDef ∧ (lmmsePosteriorCov A 1 1).PosDef ∧
      0 < condSmoothedJointDensity volume (linearGaussianLikelihood A 1 y) 1 xIn ∧
      condSmoothedPosteriorMean volume (linearGaussianLikelihood A 1 y) 1 xIn =
        lmmseEstimator A 1 1 xIn y ∧
      scoreFn (condSmoothedJointDensity volume (linearGaussianLikelihood A 1 y) 1) xIn =
        lmmseCondScore A 1 1 xIn y ∧
      onsagerCoeff 2 1 J = vampOnsagerCoeff A 1 1 ∧ vampOnsagerCoeff A 1 1 = 2 / 3 ∧
      sisoPosteriorVar 1 (onsagerCoeff 2 1 J) = (2 : ℝ)⁻¹ * (lmmsePosteriorCov A 1 1).trace := by
  intro A xIn y μXin J
  have hcov : lmmsePosteriorCov A 1 1 = Matrix.of ![![2 / 3, -1 / 3], ![-1 / 3, 2 / 3]] := by
    rw [lmmsePosteriorCov_apply]; refine Matrix.inv_eq_right_inv ?_; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, lmmsePrecision_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hvamp : vampOnsagerCoeff A 1 1 = 2 / 3 := by
    rw [vampOnsagerCoeff_eq_trace_lmmsePosteriorCov, hcov, Matrix.trace]
    simp [Fin.sum_univ_two]; norm_num
  have hup := sisoUpdateFromScore_lmmseCondScore (by norm_num : 0 < 2) A one_ne_zero 1 xIn y μXin
  refine ⟨posDef_lmmsePrecision A one_pos one_pos, posDef_lmmsePosteriorCov A one_pos one_pos,
    condSmoothedJointDensity_volume_linearGaussian_pos A one_pos one_pos xIn y,
    condSmoothedPosteriorMean_volume_linearGaussian_eq A one_pos one_pos xIn y,
    scoreFn_condSmoothedJointDensity_volume_linearGaussian A one_pos one_pos xIn y,
    integral_onsagerCoeff_lmmseCondScore_eq_vampOnsagerCoeff (by norm_num : 0 < 2) A one_ne_zero
      1 y μXin,
    hvamp, hup.2.1⟩

end BackwardTweedieAndOnsager

end Papers.arxiv_2601_07095
