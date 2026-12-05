module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsu Kokuvi Angélo Passah, Rodrigo C. de
   Lamare, Arsenia Chorti, "Channel Chart Location Privacy Based on Geo-Indistinguishability",
   arXiv:2606.03571 (v1), https://arxiv.org/abs/2606.03571v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import PaperLib.Statistics.Whitening.Procedures
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2606_03571.ChannelCharting
public import Papers.arxiv_2606_03571.ChartCovariance
public import Papers.arxiv_2606_03571.PlanarLaplace
public import Papers.arxiv_2606_03571.PrivacyDefinitions
public import Papers.arxiv_2606_03571.UtilityMetrics
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Mahalanobis Norm Planar Laplace (MNPL) Mechanism and Pipeline Utility Bounds

Formalization of Section IV.B and utility/system-pipeline bridges of Passah, de Lamare, and
Chorti, *Channel Chart Location Privacy Based on Geo-Indistinguishability* (`arXiv:2606.03571v1`),
proved under standard Lean axioms:

1. **Mahalanobis distance properties on `EuclideanSpace ℝ ι`**: the whitened Euclidean norm formula
   $d_M(S, m, x) = \|S^{-1/2}(x - m)\|_2$, equivalence with `Matrix.posDefInvSqrt`, and the
   triangle inequality (`mahalanobisDist_triangle`).
2. **MNPL mechanism density and measure on $\mathbb{R}^2$**: `mnplPDFReal`, `mnplPDF`,
   `mnplNoisePDFReal`, and `mnplMeasure` using canonical `ProbabilityTheory.mahalanobisDist`, with
   symmetry, nonnegativity, strict positivity, measurability, and exact reduction to
   `planarLaplacePDFReal` and `planarLaplaceMeasure` at $S = I$ (including
   `mnplPerturbationCov 1 1 up uo`).
3. **Sampling transformation (Proposition 1)**: change-of-variables Jacobian
   density identity (`mnplPDFReal_eq_planarLaplacePDFReal_mul_abs_det`,
   `mnplNoisePDFReal_eq_planarLaplacePDFReal_mul_abs_det`) and equivalence of `mnplMeasure` with
   pushing planar Laplace noise `planarLaplaceMeasure ε 0` forward along
   $w \mapsto z + S^{1/2} w$ (`mnplMeasure_eq_map_planarLaplace`, `mnplMeasure_eq_map_polar`),
   yielding `lintegral_mnplPDF_eq_one` and `isProbabilityMeasure_mnplMeasure`.
4. **Privacy guarantee (Theorem 1)**: `mnpl_satisfiesCLI`,
   `mnpl_perturbationCov_satisfiesCLI`, `mnpl_isApproxIndistinguishable`, protection-radius
   $\ell = \varepsilon r$ privacy (`mnpl_ell_privacy_within_radius`,
   `mnpl_ell_privacy_of_budget`), and Gaussian DP mechanism variance covariance bridge
   (`gaussianDP_multivariateGaussian_cov_eval`).
5. **System and utility bridges**: normalized beamspace CSI feature extraction with
   `Matrix.dftMatrix`, expected quality loss evaluations and upper bounds for PL and MNPL
   (`expectedQualityLoss_planarLaplace`, `expectedQualityLoss_mnpl_le`,
   `expectedQualityLoss_mnpl_perturbationCov_le`,
   `expectedQualityLoss_mnpl_perturbationCov_lt_planarLaplace`), second-moment upper bound
   (`integral_norm_sq_sub_mnplMeasure_le`), distributional RQE positivity and Markov upper bounds
   (`probRangeQueryError_planarLaplace_pos`, `probRangeQueryError_planarLaplace_le`,
   `probRangeQueryError_planarLaplace_le_sq`, `probRangeQueryError_mnpl_le`,
   `probRangeQueryError_mnpl_perturbationCov_le`), and a concrete end-to-end witness instantiating
   the CSI extractor, $K$-NN directional covariance, MNPL mechanism, nonzero `ChartEncoder5Layer`,
   and utility metrics.

## Main declarations

- `mahalanobisDist_eq_norm_inv_cfcSqrt`, `mahalanobisDist_eq_norm_posDefInvSqrt`,
  `mahalanobisDist_triangle`
- `mnplPDFReal`, `mnplPDF`, `mnplNoisePDFReal`, `mnplMeasure`, `mnplPDFReal_symm`,
  `mnplNoisePDFReal_eq_mnplPDFReal_zero`
- `mnplPDFReal_one_eq_planarLaplacePDFReal`, `mnplMeasure_one_eq_planarLaplaceMeasure`,
  `mnplPDFReal_perturbationCov`, `mnplMeasure_perturbationCov_one_one`
- `mnplPDFReal_eq_planarLaplacePDFReal_mul_abs_det`,
  `mnplNoisePDFReal_eq_planarLaplacePDFReal_mul_abs_det`, `mnplNoiseMeasure_eq_map_planarLaplace`,
  `mnplMeasure_eq_map_planarLaplace`, `mnplMeasure_eq_map_polar`
- `lintegral_mnplPDF_eq_one`, `isProbabilityMeasure_mnplMeasure`, `mnpl_satisfiesCLI`,
  `mnpl_perturbationCov_satisfiesCLI`, `mnpl_ell_privacy_within_radius`,
  `mnpl_ell_privacy_of_budget`
- `expectedQualityLoss_planarLaplace`, `expectedQualityLoss_mnpl_le`,
  `expectedQualityLoss_mnpl_perturbationCov_le`,
  `expectedQualityLoss_mnpl_perturbationCov_lt_planarLaplace`,
  `integral_norm_sq_sub_mnplMeasure_le`, `probRangeQueryError_planarLaplace_pos`,
  `probRangeQueryError_planarLaplace_le`, `probRangeQueryError_planarLaplace_le_sq`,
  `probRangeQueryError_mnpl_le`, `probRangeQueryError_mnpl_perturbationCov_le`,
  `gaussianDP_multivariateGaussian_cov_eval`, `exists_cc_mnpl_pipeline_witness`

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.03571v1`):

- Section II.B (Eq. (8), Gaussian DP variance baseline):
  `gaussianDP_multivariateGaussian_cov_eval`.
- Section IV.B.1 (Eq. (16), Mahalanobis norm): `mahalanobisDist_eq_norm_inv_cfcSqrt`,
  `mahalanobisDist_eq_norm_posDefInvSqrt`, `mahalanobisDist_triangle`.
- Section IV.B.2 (Eq. (17), MNPL PDF & PL reduction): `mnplPDFReal`,
  `mnplPDF`, `mnplMeasure`, `mnplPDFReal_symm`, `mnplPDFReal_one_eq_planarLaplacePDFReal`,
  `mnplMeasure_one_eq_planarLaplaceMeasure`, `mnplPDFReal_perturbationCov`,
  `mnplMeasure_perturbationCov_one_one`.
- Section IV.B.4 (Theorem 1, Eqs. (19)–(25)): `mnpl_satisfiesCLI`,
  `mnpl_perturbationCov_satisfiesCLI`, `mnpl_isApproxIndistinguishable`,
  `mnpl_ell_privacy_within_radius`, `mnpl_ell_privacy_of_budget`.
- Section IV.B.5 (Proposition 1, Eq. (26) `\label{eq_v}`, Eqs. (27)–(29)):
  `mnplNoisePDFReal`, `mnplNoisePDFReal_eq_mnplPDFReal_zero`,
  `mnplPDFReal_eq_planarLaplacePDFReal_mul_abs_det`,
  `mnplNoisePDFReal_eq_planarLaplacePDFReal_mul_abs_det`, `mnplNoiseMeasure_eq_map_planarLaplace`,
  `mnplMeasure_eq_map_planarLaplace`, `mnplMeasure_eq_map_polar`, `lintegral_mnplPDF_eq_one`,
  `isProbabilityMeasure_mnplMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03571

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal MatrixOrder Real RealInnerProductSpace

/-! ### 1. Mahalanobis Distance Metric Properties and Whitening Representation -/

section MahalanobisProperties

/-- Whitened norm representation of the Mahalanobis distance on `EuclideanSpace ℝ ι`:
$d_M(S, m, x) = \|S^{-1/2}(x - m)\|_2$ for any positive definite $S$. -/
theorem mahalanobisDist_eq_norm_inv_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m x : EuclideanSpace ℝ ι) :
    ProbabilityTheory.mahalanobisDist S m x =
      ‖((CFC.sqrt S)⁻¹).toEuclideanLin (x - m)‖ := by
  rw [ProbabilityTheory.mahalanobisDist_def,
    ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS (x - m),
    Real.sqrt_sq (norm_nonneg _)]

/-- Whitened norm representation in terms of `Matrix.posDefInvSqrt`:
$d_M(S, m, x) = \|\mathrm{posDefInvSqrt}(S)(x - m)\|_2$ for any positive definite $S$. -/
theorem mahalanobisDist_eq_norm_posDefInvSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m x : EuclideanSpace ℝ ι) :
    ProbabilityTheory.mahalanobisDist S m x =
      ‖(Matrix.posDefInvSqrt S).toEuclideanLin (x - m)‖ := by
  rw [mahalanobisDist_eq_norm_inv_cfcSqrt hS, Matrix.posDefInvSqrt_def]
  have hcov : Matrix.covSqrt S = CFC.sqrt S := by
    rw [Matrix.covSqrt_def]
  rw [hcov]

/-- Triangle inequality for `ProbabilityTheory.mahalanobisDist` when $S$ is positive definite:
$d_M(S, z_1, z_3) \le d_M(S, z_1, z_2) + d_M(S, z_2, z_3)$. -/
theorem mahalanobisDist_triangle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (z₁ z₂ z₃ : EuclideanSpace ℝ ι) :
    ProbabilityTheory.mahalanobisDist S z₁ z₃ ≤
      ProbabilityTheory.mahalanobisDist S z₁ z₂ +
        ProbabilityTheory.mahalanobisDist S z₂ z₃ := by
  rw [mahalanobisDist_eq_norm_inv_cfcSqrt hS z₁ z₃,
    mahalanobisDist_eq_norm_inv_cfcSqrt hS z₁ z₂,
    mahalanobisDist_eq_norm_inv_cfcSqrt hS z₂ z₃]
  have hsub : z₃ - z₁ = (z₂ - z₁) + (z₃ - z₂) := by abel
  have hadd :
      ((CFC.sqrt S)⁻¹).toEuclideanLin ((z₂ - z₁) + (z₃ - z₂)) =
        ((CFC.sqrt S)⁻¹).toEuclideanLin (z₂ - z₁) +
          ((CFC.sqrt S)⁻¹).toEuclideanLin (z₃ - z₂) :=
    map_add _ _ _
  rw [hsub, hadd]
  exact norm_add_le (((CFC.sqrt S)⁻¹).toEuclideanLin (z₂ - z₁))
    (((CFC.sqrt S)⁻¹).toEuclideanLin (z₃ - z₂))

private lemma det_cfcSqrt_eq_sqrt_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).det = √(S.det) := by
  simpa using Matrix.PosSemidef.det_sqrt hS.posSemidef

private lemma det_cfcSqrt_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    0 < (CFC.sqrt S).det := by
  rw [det_cfcSqrt_eq_sqrt_det hS]
  exact Real.sqrt_pos.mpr hS.det_pos

private lemma det_inv_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ((CFC.sqrt S)⁻¹).det = (√(S.det))⁻¹ := by
  rw [Matrix.det_nonsing_inv, det_cfcSqrt_eq_sqrt_det hS]
  simp

private lemma measurable_add_cfcSqrt_toEuclideanLin (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun w ↦ z + (CFC.sqrt S).toEuclideanLin w) := by
  have hlin : Continuous ((CFC.sqrt S).toEuclideanLin :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    (CFC.sqrt S).toEuclideanLin.continuous_of_finiteDimensional
  exact (continuous_const.add hlin).measurable

end MahalanobisProperties

/-! ### 2. MNPL Probability Density Function and Output Measure -/

section MNPLDefinition

/-- Real-valued probability density function of the Mahalanobis norm planar Laplace (MNPL)
mechanism on $\mathbb{R}^2$ centered at $z$ with covariance matrix $S$ and privacy budget
$\varepsilon$:
$p_\varepsilon(z)(z') = \frac{\varepsilon^2}{2\pi\sqrt{\det(S)}} e^{-\varepsilon d_M(S, z, z')}$. -/
noncomputable def mnplPDFReal (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z z' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (ε ^ 2 / (2 * Real.pi * √(S.det))) *
    Real.exp (-ε * ProbabilityTheory.mahalanobisDist S z z')

/-- Definitional unfolding of `mnplPDFReal`. -/
theorem mnplPDFReal_def (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z z' : EuclideanSpace ℝ (Fin 2)) :
    mnplPDFReal ε S z z' =
      (ε ^ 2 / (2 * Real.pi * √(S.det))) *
        Real.exp (-ε * ProbabilityTheory.mahalanobisDist S z z') := by
  rfl

/-- Evaluation formula for `mnplPDFReal` in simp-normal form. -/
@[simp, grind =]
theorem mnplPDFReal_apply (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z z' : EuclideanSpace ℝ (Fin 2)) :
    mnplPDFReal ε S z z' =
      (ε ^ 2 / (2 * Real.pi * √(S.det))) *
        Real.exp (-ε * ProbabilityTheory.mahalanobisDist S z z') := by
  rfl

/-- Symmetry of the real-valued MNPL density:
$p_\varepsilon(S, z)(z') = p_\varepsilon(S, z')(z)$ for all $z, z' \in \mathbb{R}^2$. -/
theorem mnplPDFReal_symm (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z z' : EuclideanSpace ℝ (Fin 2)) :
    mnplPDFReal ε S z z' = mnplPDFReal ε S z' z := by
  rw [mnplPDFReal_def, mnplPDFReal_def, ProbabilityTheory.mahalanobisDist_symm]

/-- Zero-centered MNPL additive noise density
$p_V(\mathbf{v}) = \frac{\varepsilon^2}{2\pi \sqrt{\det(\mathbf{\Sigma})}}
e^{-\varepsilon d_M(\mathbf{v}, \mathbf{0})}$
from Proposition 1 (Eq. (26)). -/
noncomputable def mnplNoisePDFReal (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (ε ^ 2 / (2 * Real.pi * √(S.det))) *
    Real.exp (-ε * ProbabilityTheory.mahalanobisDist S v 0)

/-- Definitional unfolding of `mnplNoisePDFReal`. -/
theorem mnplNoisePDFReal_def (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    mnplNoisePDFReal ε S v =
      (ε ^ 2 / (2 * Real.pi * √(S.det))) *
        Real.exp (-ε * ProbabilityTheory.mahalanobisDist S v 0) := by
  rfl

/-- Evaluation formula for `mnplNoisePDFReal` in simp-normal form. -/
@[simp, grind =]
theorem mnplNoisePDFReal_apply (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    mnplNoisePDFReal ε S v =
      (ε ^ 2 / (2 * Real.pi * √(S.det))) *
        Real.exp (-ε * ProbabilityTheory.mahalanobisDist S v 0) := by
  rfl

/-- Equivalence between the zero-centered noise density `mnplNoisePDFReal ε S v` and the
shifted MNPL location density `mnplPDFReal ε S 0 v`. -/
theorem mnplNoisePDFReal_eq_mnplPDFReal_zero (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    mnplNoisePDFReal ε S v = mnplPDFReal ε S 0 v := by
  rw [mnplNoisePDFReal_def, mnplPDFReal_def, ProbabilityTheory.mahalanobisDist_symm]

/-- Extended nonnegative probability density function of the MNPL mechanism on $\mathbb{R}^2$
centered at $z$ with covariance matrix $S$ and privacy budget $\varepsilon$. -/
noncomputable def mnplPDF (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z z' : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ENNReal.ofReal (mnplPDFReal ε S z z')

/-- Definitional unfolding of `mnplPDF`. -/
theorem mnplPDF_def (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z z' : EuclideanSpace ℝ (Fin 2)) :
    mnplPDF ε S z z' = ENNReal.ofReal (mnplPDFReal ε S z z') := by
  rfl

/-- Evaluation formula for `mnplPDF` in simp-normal form. -/
@[simp, grind =]
theorem mnplPDF_apply (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z z' : EuclideanSpace ℝ (Fin 2)) :
    mnplPDF ε S z z' = ENNReal.ofReal (mnplPDFReal ε S z z') := by
  rfl

/-- Output probability measure of the MNPL mechanism on $\mathbb{R}^2$ centered at $z$ with
covariance matrix $S$ and privacy budget $\varepsilon$. -/
noncomputable def mnplMeasure (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.withDensity (mnplPDF ε S z)

/-- Definitional unfolding of `mnplMeasure`. -/
theorem mnplMeasure_def (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    mnplMeasure ε S z = volume.withDensity (mnplPDF ε S z) := by
  rfl

/-- Evaluation of `mnplMeasure` on any set as a set Lebesgue integral. -/
@[simp, grind =]
theorem mnplMeasure_apply (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (s : Set (EuclideanSpace ℝ (Fin 2))) :
    mnplMeasure ε S z s = ∫⁻ z' in s, mnplPDF ε S z z' := by
  rw [mnplMeasure_def, withDensity_apply']

/-- The real-valued MNPL density is everywhere nonnegative. -/
theorem mnplPDFReal_nonneg (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z z' : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ mnplPDFReal ε S z z' := by
  rw [mnplPDFReal_def]
  positivity

/-- The real-valued MNPL density is strictly positive whenever $\varepsilon > 0$ and $S$ is
positive definite. -/
theorem mnplPDFReal_pos {ε : ℝ} (hε : 0 < ε) {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (z z' : EuclideanSpace ℝ (Fin 2)) :
    0 < mnplPDFReal ε S z z' := by
  have hdet : 0 < √(S.det) := Real.sqrt_pos.mpr hS.det_pos
  rw [mnplPDFReal_def]
  positivity

/-- Measurability of the real-valued MNPL density `mnplPDFReal ε S z`. -/
@[fun_prop]
theorem measurable_mnplPDFReal (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Measurable (mnplPDFReal ε S z) := by
  change Measurable fun z' ↦
    (ε ^ 2 / (2 * Real.pi * √(S.det))) *
      Real.exp (-ε * √⟪z' - z, S⁻¹.toEuclideanLin (z' - z)⟫)
  have hcont : Continuous fun z' : EuclideanSpace ℝ (Fin 2) ↦
      (ε ^ 2 / (2 * Real.pi * √(S.det))) *
        Real.exp (-ε * √⟪z' - z, S⁻¹.toEuclideanLin (z' - z)⟫) := by
    have hlin : Continuous (S⁻¹.toEuclideanLin :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      S⁻¹.toEuclideanLin.continuous_of_finiteDimensional
    have hsub : Continuous fun z' : EuclideanSpace ℝ (Fin 2) ↦ z' - z :=
      continuous_id.sub continuous_const
    have hquad : Continuous fun z' : EuclideanSpace ℝ (Fin 2) ↦
        ⟪z' - z, S⁻¹.toEuclideanLin (z' - z)⟫ :=
      hsub.inner (hlin.comp hsub)
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hquad.sqrt))
  exact hcont.measurable

/-- Measurability of the `ℝ≥0∞`-valued MNPL density `mnplPDF ε S z`. -/
@[fun_prop]
theorem measurable_mnplPDF (ε : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Measurable (mnplPDF ε S z) :=
  (measurable_mnplPDFReal ε S z).ennreal_ofReal

/-- For $S = I$, the MNPL density reduces to the isotropic planar Laplace density
`planarLaplacePDFReal ε z z'`. -/
theorem mnplPDFReal_one_eq_planarLaplacePDFReal (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2)) :
    mnplPDFReal ε 1 z z' = planarLaplacePDFReal ε z z' := by
  rw [mnplPDFReal_def, planarLaplacePDFReal_def, Matrix.det_one, Real.sqrt_one, mul_one,
    ProbabilityTheory.mahalanobisDist_one]

/-- For $S = I$, the extended nonnegative MNPL density equals `planarLaplacePDF ε z z'`. -/
theorem mnplPDF_one_eq_planarLaplacePDF (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2)) :
    mnplPDF ε 1 z z' = planarLaplacePDF ε z z' := by
  rw [mnplPDF_def, planarLaplacePDF_def, mnplPDFReal_one_eq_planarLaplacePDFReal]

/-- For $S = I$, the MNPL output measure reduces identically to `planarLaplaceMeasure ε z`. -/
@[simp, grind =]
theorem mnplMeasure_one_eq_planarLaplaceMeasure (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    mnplMeasure ε 1 z = planarLaplaceMeasure ε z := by
  rw [mnplMeasure_def, planarLaplaceMeasure_def]
  refine congrArg volume.withDensity (funext fun z' ↦ ?_)
  exact mnplPDF_one_eq_planarLaplacePDF ε z z'

/-- For orthonormal directions $(u_p, u_o)$ and $\sigma_p = \sigma_o = 1$, the MNPL density with
covariance `mnplPerturbationCov 1 1 up uo` reduces identically to `planarLaplacePDFReal`. -/
theorem mnplPDFReal_perturbationCov (ε : ℝ) {up uo : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖up‖ = 1) (ho : ‖uo‖ = 1) (hpo : ⟪up, uo⟫ = 0)
    (z z' : EuclideanSpace ℝ (Fin 2)) :
    mnplPDFReal ε (mnplPerturbationCov 1 1 up uo) z z' = planarLaplacePDFReal ε z z' := by
  rw [mnplPerturbationCov_one_one hp ho hpo, mnplPDFReal_one_eq_planarLaplacePDFReal]

/-- For orthonormal directions $(u_p, u_o)$ and $\sigma_p = \sigma_o = 1$, the MNPL output
measure with covariance `mnplPerturbationCov 1 1 up uo` reduces to `planarLaplaceMeasure`. -/
theorem mnplMeasure_perturbationCov_one_one (ε : ℝ) {up uo : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖up‖ = 1) (ho : ‖uo‖ = 1) (hpo : ⟪up, uo⟫ = 0)
    (z : EuclideanSpace ℝ (Fin 2)) :
    mnplMeasure ε (mnplPerturbationCov 1 1 up uo) z = planarLaplaceMeasure ε z := by
  rw [mnplPerturbationCov_one_one hp ho hpo, mnplMeasure_one_eq_planarLaplaceMeasure]

end MNPLDefinition

/-! ### 3. Sampling by Whitened Linear Pushforward, Normalization, and CLI Theorem -/

section SamplingAndCLI

/-- **Proposition 1 (change-of-variables Jacobian density identity)**: for any $\varepsilon \in
\mathbb{R}$, positive definite $S$, and $z, z' \in \mathbb{R}^2$,
$p_\varepsilon(S, z)(z') = f_\varepsilon(0)(S^{-1/2}(z' - z)) \, |\det(S^{-1/2})|$. -/
theorem mnplPDFReal_eq_planarLaplacePDFReal_mul_abs_det (ε : ℝ)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (z z' : EuclideanSpace ℝ (Fin 2)) :
    mnplPDFReal ε S z z' =
      planarLaplacePDFReal ε 0 (((CFC.sqrt S)⁻¹).toEuclideanLin (z' - z)) *
        |((CFC.sqrt S)⁻¹).det| := by
  have hdet_pos : 0 < √(S.det) := Real.sqrt_pos.mpr hS.det_pos
  rw [mnplPDFReal_def, planarLaplacePDFReal_def, sub_zero, det_inv_cfcSqrt hS,
    abs_of_pos (inv_pos.mpr hdet_pos), mahalanobisDist_eq_norm_inv_cfcSqrt hS z z']
  ring

/-- **Proposition 1 (Eq. (28), MNPL noise density via Jacobian change of variables)**:
$p_V(\mathbf{v}) = p_W(\mathbf{\Sigma}^{-1/2} \mathbf{v}) \, |\det(\mathbf{\Sigma}^{-1/2})|$. -/
theorem mnplNoisePDFReal_eq_planarLaplacePDFReal_mul_abs_det (ε : ℝ)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin 2)) :
    mnplNoisePDFReal ε S v =
      planarLaplacePDFReal ε 0 (((CFC.sqrt S)⁻¹).toEuclideanLin v) *
        |((CFC.sqrt S)⁻¹).det| := by
  rw [mnplNoisePDFReal_eq_mnplPDFReal_zero,
    mnplPDFReal_eq_planarLaplacePDFReal_mul_abs_det ε hS 0 v, sub_zero]

/-- For any $\varepsilon \in \mathbb{R}$, positive definite covariance $S$, and chart point
$z \in \mathbb{R}^2$, sampling $w$ from the centered planar Laplace measure and setting
$\tilde{z} = z + S^{1/2} w$ has exact distribution `mnplMeasure ε S z`. -/
theorem mnplMeasure_eq_map_planarLaplace (ε : ℝ)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin 2)) :
    (planarLaplaceMeasure ε 0).map (fun w ↦ z + (CFC.sqrt S).toEuclideanLin w) =
      mnplMeasure ε S z := by
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne'
  have hA_fun : (fun w ↦ z + (CFC.sqrt S).toEuclideanLin w) = fun w ↦ z + A w := by
    ext w i
    simp [A]
  have hdetA :
      (LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) =
        √(S.det) := by
    change LinearMap.det ((CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne' :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = √(S.det)
    rw [Matrix.det_toEuclideanCLE, det_cfcSqrt_eq_sqrt_det hS]
  have hsymm : ∀ y, A.symm (y - z) = ((CFC.sqrt S)⁻¹).toEuclideanLin (y - z) := fun y ↦
    Matrix.toEuclideanCLE_symm_apply _ _ (y - z)
  rw [hA_fun, planarLaplaceMeasure_def,
    MeasureTheory.Measure.map_affine_withDensity volume A z (planarLaplacePDF ε 0),
    mnplMeasure_def]
  refine congrArg volume.withDensity (funext fun y ↦ ?_)
  have hdet_pos : 0 < √(S.det) := Real.sqrt_pos.mpr hS.det_pos
  have hinv_abs :
      |(LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))⁻¹| =
        (√(S.det))⁻¹ := by
    rw [hdetA, abs_of_pos (inv_pos.mpr hdet_pos)]
  rw [hinv_abs, hsymm y, planarLaplacePDF_def, ← ENNReal.ofReal_mul (inv_nonneg.mpr hdet_pos.le),
    mnplPDF_def, mnplPDFReal_def, planarLaplacePDFReal_def, sub_zero,
    mahalanobisDist_eq_norm_inv_cfcSqrt hS z y]
  congr 1
  ring

/-- Zero-centered MNPL noise law equals the linear pushforward of centered isotropic planar
Laplace noise `planarLaplaceMeasure ε 0` along $w \mapsto S^{1/2} w$. -/
theorem mnplNoiseMeasure_eq_map_planarLaplace (ε : ℝ)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    (planarLaplaceMeasure ε 0).map (fun w ↦ (CFC.sqrt S).toEuclideanLin w) =
      mnplMeasure ε S 0 := by
  simpa only [zero_add] using mnplMeasure_eq_map_planarLaplace ε hS 0

/-- Polar-coordinate sampling of MNPL noise: for $\varepsilon > 0$ and positive definite $S$,
sampling $(r, \rho) \sim \mathrm{Gamma}(2, \varepsilon) \otimes \mathrm{Uniform}(0, 2\pi)$
and setting $\tilde{z} = z + S^{1/2} (r \cos \rho, r \sin \rho)$ produces exact distribution
`mnplMeasure ε S z`. -/
theorem mnplMeasure_eq_map_polar {ε : ℝ} (hε : 0 < ε)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin 2)) :
    ((gammaMeasure 2 ε).prod (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))).map
        (fun p ↦ z + (CFC.sqrt S).toEuclideanLin (polarToChart 0 p)) =
      mnplMeasure ε S z := by
  have hcomp :
      (fun p ↦ z + (CFC.sqrt S).toEuclideanLin (polarToChart 0 p)) =
        (fun w ↦ z + (CFC.sqrt S).toEuclideanLin w) ∘ polarToChart 0 := rfl
  rw [hcomp, ← Measure.map_map (measurable_add_cfcSqrt_toEuclideanLin S z)
      (measurable_polarToChart 0),
    planarLaplaceMeasure_eq_map_polar hε 0, mnplMeasure_eq_map_planarLaplace ε hS z]

/-- Normalization of the MNPL probability density function: for $\varepsilon > 0$, positive definite
$S$, and $z \in \mathbb{R}^2$, $\int p_\varepsilon(S, z)(z') \, dz' = 1$. -/
theorem lintegral_mnplPDF_eq_one {ε : ℝ} (hε : 0 < ε)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ z', mnplPDF ε S z z' = 1 := by
  have h_univ : mnplMeasure ε S z Set.univ = 1 := by
    rw [← mnplMeasure_eq_map_planarLaplace ε hS z,
      Measure.map_apply (measurable_add_cfcSqrt_toEuclideanLin S z) MeasurableSet.univ,
      Set.preimage_univ]
    have hprob := isProbabilityMeasure_planarLaplaceMeasure hε (0 : EuclideanSpace ℝ (Fin 2))
    exact measure_univ
  rwa [mnplMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h_univ

/-- For $\varepsilon > 0$, positive definite $S$, and any $z \in \mathbb{R}^2$,
`mnplMeasure ε S z` is a probability measure. -/
theorem isProbabilityMeasure_mnplMeasure {ε : ℝ} (hε : 0 < ε)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (mnplMeasure ε S z) :=
  ⟨by rw [mnplMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_mnplPDF_eq_one hε hS z]⟩

/-- For any privacy budget $\varepsilon > 0$ and symmetric positive definite matrix $S$, the MNPL
mechanism `mnplMeasure ε S` satisfies $\varepsilon$-chart location indistinguishability with
respect to `ProbabilityTheory.mahalanobisDist S`. -/
theorem mnpl_satisfiesCLI {ε : ℝ} (hε : 0 < ε)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    SatisfiesCLI (ProbabilityTheory.mahalanobisDist S) (mnplMeasure ε S) ε := by
  refine satisfiesCLI_of_density_le
    (fun z ↦ mnplMeasure_def ε S z)
    (fun z ↦ isProbabilityMeasure_mnplMeasure hε hS z)
    (fun z z' w ↦ ?_)
  rw [mnplPDFReal_def, mnplPDFReal_def]
  have hdet_pos : 0 < √(S.det) := Real.sqrt_pos.mpr hS.det_pos
  have htri : ProbabilityTheory.mahalanobisDist S z' w ≤
      ProbabilityTheory.mahalanobisDist S z z' + ProbabilityTheory.mahalanobisDist S z w := by
    calc ProbabilityTheory.mahalanobisDist S z' w
        ≤ ProbabilityTheory.mahalanobisDist S z' z + ProbabilityTheory.mahalanobisDist S z w :=
          mahalanobisDist_triangle hS z' z w
      _ = ProbabilityTheory.mahalanobisDist S z z' + ProbabilityTheory.mahalanobisDist S z w := by
          rw [ProbabilityTheory.mahalanobisDist_symm]
  have hexp : Real.exp (-ε * ProbabilityTheory.mahalanobisDist S z w) ≤
      Real.exp (ε * ProbabilityTheory.mahalanobisDist S z z') *
        Real.exp (-ε * ProbabilityTheory.mahalanobisDist S z' w) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc (ε ^ 2 / (2 * Real.pi * √(S.det))) *
        Real.exp (-ε * ProbabilityTheory.mahalanobisDist S z w)
      ≤ (ε ^ 2 / (2 * Real.pi * √(S.det))) *
          (Real.exp (ε * ProbabilityTheory.mahalanobisDist S z z') *
            Real.exp (-ε * ProbabilityTheory.mahalanobisDist S z' w)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.exp (ε * ProbabilityTheory.mahalanobisDist S z z') *
          ((ε ^ 2 / (2 * Real.pi * √(S.det))) *
            Real.exp (-ε * ProbabilityTheory.mahalanobisDist S z' w)) := by
        ring

/-- Pairwise pure approximate indistinguishability of `mnplMeasure`: for every $\varepsilon > 0$,
positive definite $S$, and $z, z' \in \mathbb{R}^2$, `mnplMeasure ε S z` and `mnplMeasure ε S z'`
are $(\varepsilon d_M(S, z, z'), 0)$-indistinguishable. -/
theorem mnpl_isApproxIndistinguishable {ε : ℝ} (hε : 0 < ε)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (z z' : EuclideanSpace ℝ (Fin 2)) :
    InformationTheory.IsApproxIndistinguishable
      (ε * ProbabilityTheory.mahalanobisDist S z z') 0
      (mnplMeasure ε S z) (mnplMeasure ε S z') :=
  ((satisfiesCLI_iff_isApproxIndistinguishable
    (fun a b ↦ ProbabilityTheory.mahalanobisDist_symm S a b)
    (mnplMeasure ε S) ε).mp (mnpl_satisfiesCLI hε hS)).2 z z'

/-- **Theorem 1 specialized to the 2D perturbation covariance matrix**: for $\varepsilon > 0$,
nonzero directional scales $\sigma_p, \sigma_o \ne 0$, and orthonormal directions $(u_p, u_o)$,
the MNPL mechanism with covariance `mnplPerturbationCov σp σo up uo` satisfies
$\varepsilon$-CLI with respect to its Mahalanobis distance. -/
theorem mnpl_perturbationCov_satisfiesCLI {ε σp σo : ℝ} (hε : 0 < ε)
    (hσp : σp ≠ 0) (hσo : σo ≠ 0) {up uo : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖up‖ = 1) (ho : ‖uo‖ = 1) (hpo : ⟪up, uo⟫ = 0) :
    SatisfiesCLI
      (ProbabilityTheory.mahalanobisDist (mnplPerturbationCov σp σo up uo))
      (mnplMeasure ε (mnplPerturbationCov σp σo up uo)) ε :=
  mnpl_satisfiesCLI hε (mnplPerturbationCov_posDef hσp hσo hp ho hpo)

/-- Within Mahalanobis protection radius $r$ ($d_M(S, z, z') \le r$), the MNPL mechanism with
budget $\varepsilon > 0$ satisfies $\ell$-privacy with privacy loss $\ell = \varepsilon r$. -/
theorem mnpl_ell_privacy_within_radius {ε r : ℝ} (hε : 0 < ε)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {z z' : EuclideanSpace ℝ (Fin 2)} (hr : ProbabilityTheory.mahalanobisDist S z z' ≤ r)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) :
    (mnplMeasure ε S z).real A ≤ Real.exp (ε * r) * (mnplMeasure ε S z').real A :=
  (mnpl_satisfiesCLI hε hS).ell_privacy_within_radius hε.le hr hA

/-- Calibrating the MNPL privacy budget as $\varepsilon = \ell / r$ achieves $\ell$-privacy
within Mahalanobis protection radius $r > 0$ when $\ell > 0$. -/
theorem mnpl_ell_privacy_of_budget {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {z z' : EuclideanSpace ℝ (Fin 2)} (hdist : ProbabilityTheory.mahalanobisDist S z z' ≤ r)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) :
    (mnplMeasure (ℓ / r) S z).real A ≤ Real.exp ℓ * (mnplMeasure (ℓ / r) S z').real A :=
  (mnpl_satisfiesCLI (div_pos hℓ hr) hS).ell_privacy_of_budget hℓ.le hr hdist hA

/-- Second-moment identity for the Gaussian DP baseline: adding isotropic multivariate Gaussian
noise of variance $\sigma_{\mathrm{dp}}^2 = \mathrm{gaussianDPVariance}\ \Delta\ \varepsilon\
\delta$ on $\mathbb{R}^D$ has coordinate covariance $\sigma_{\mathrm{dp}}^2 I$. -/
theorem gaussianDP_multivariateGaussian_cov_eval {D : ℕ} {Δ ε δ : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (z : EuclideanSpace ℝ (Fin D)) (i j : Fin D) :
    cov[fun x ↦ x i, fun x ↦ x j;
        ProbabilityTheory.multivariateGaussian z
          (gaussianDPVariance Δ ε δ • (1 : Matrix (Fin D) (Fin D) ℝ))] =
      (gaussianDPVariance Δ ε δ • (1 : Matrix (Fin D) (Fin D) ℝ)) i j :=
  ProbabilityTheory.covariance_eval_multivariateGaussian
    (Matrix.PosSemidef.one.smul (gaussianDPVariance_pos hΔ hε hδ0 hδ1).le) i j

end SamplingAndCLI

/-! ### 4. System Pipeline, Utility Bounds, and End-to-End Instantiation -/

section SystemAndUtilityBridges

/-- The canonical unitary beamspace DFT transform `Matrix.dftMatrix N` preserves scaled CSI
second-moment Frobenius energy and yields a valid `extractCSIFeatures` pipeline for any
$N > 0$. -/
theorem norm_sq_extractCSIFeatures_dft {N : ℕ} [NeZero N] {γ : ℝ}
    {h : EuclideanSpace ℂ (Fin N)} (hγ : 0 < γ) (hh : h ≠ 0) :
    ‖extractCSIFeatures N γ (Matrix.dftMatrix N) h‖ ^ 2 = ((N : ℝ) / ‖h‖) ^ (2 / γ) :=
  norm_sq_extractCSIFeatures (Matrix.dftMatrix_mem_unitaryGroup N) hγ hh

/-- Exact distributional expected quality loss of the planar Laplace mechanism on $\mathbb{R}^2$
under any probability prior measure:
$\mathrm{QL}(\mathrm{PL}_\varepsilon, \pi) = \frac{2}{\varepsilon}$. -/
theorem expectedQualityLoss_planarLaplace {ε : ℝ} (hε : 0 < ε)
    (prior : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure prior] :
    expectedQualityLoss (planarLaplaceMeasure ε) prior = 2 / ε :=
  expectedQualityLoss_const_distortion (planarLaplaceMeasure ε) prior
    (integral_norm_sub_planarLaplaceMeasure hε)

private lemma norm_sub_mnplMap_le (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z w : EuclideanSpace ℝ (Fin 2)) :
    ‖(z + (CFC.sqrt S).toEuclideanLin w) - z‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ * ‖w - 0‖ := by
  rw [add_sub_cancel_left, sub_zero, ← Matrix.toEuclideanCLM_apply]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).le_opNorm w

/-- Integrability of the Euclidean perturbation norm $\|z' - z\|_2$ under the MNPL measure
when $\varepsilon > 0$ and $S$ is positive definite. -/
theorem integrable_norm_sub_mnplMeasure {ε : ℝ} (hε : 0 < ε)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun z' ↦ ‖z' - z‖) (mnplMeasure ε S z) := by
  rw [← mnplMeasure_eq_map_planarLaplace ε hS z,
    integrable_map_measure (by fun_prop) (measurable_add_cfcSqrt_toEuclideanLin S z).aemeasurable]
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hint_pl := integrable_norm_sub_planarLaplaceMeasure hε (0 : EuclideanSpace ℝ (Fin 2))
  refine (hint_pl.const_mul ‖A‖).mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using norm_sub_mnplMap_le S z w

/-- Conditional expected Euclidean distortion of MNPL centered at $z$:
$\int \|z' - z\|_2 \, d\mathrm{MNPL}_\varepsilon(S, z)(z') \le
\|(S^{1/2})_{\mathrm{op}}\| \cdot \frac{2}{\varepsilon}$. -/
theorem integral_norm_sub_mnplMeasure_le {ε : ℝ} (hε : 0 < ε)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin 2)) :
    ∫ z', ‖z' - z‖ ∂(mnplMeasure ε S z) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ * (2 / ε) := by
  rw [← mnplMeasure_eq_map_planarLaplace ε hS z,
    integral_map (measurable_add_cfcSqrt_toEuclideanLin S z).aemeasurable (by fun_prop)]
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hint_pl := integrable_norm_sub_planarLaplaceMeasure hε (0 : EuclideanSpace ℝ (Fin 2))
  have h_eq := integral_norm_sub_planarLaplaceMeasure hε (0 : EuclideanSpace ℝ (Fin 2))
  have hint_lhs :
      Integrable (fun w ↦ ‖(z + (CFC.sqrt S).toEuclideanLin w) - z‖) (planarLaplaceMeasure ε 0) :=
    (hint_pl.const_mul ‖A‖).mono' (by fun_prop) (ae_of_all _ fun w ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using norm_sub_mnplMap_le S z w)
  calc ∫ w, ‖(z + (CFC.sqrt S).toEuclideanLin w) - z‖ ∂(planarLaplaceMeasure ε 0)
      ≤ ∫ w, ‖A‖ * ‖w - 0‖ ∂(planarLaplaceMeasure ε 0) :=
        integral_mono hint_lhs (hint_pl.const_mul ‖A‖) (fun w ↦ norm_sub_mnplMap_le S z w)
    _ = ‖A‖ * (2 / ε) := by rw [integral_const_mul, h_eq]

/-- Expected quality loss upper bound for the MNPL mechanism under any probability prior:
$\mathrm{QL}(\mathrm{MNPL}_\varepsilon(S), \pi) \le
\|(S^{1/2})_{\mathrm{op}}\| \cdot \frac{2}{\varepsilon}$. -/
theorem expectedQualityLoss_mnpl_le {ε : ℝ} (hε : 0 < ε)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (prior : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure prior] :
    expectedQualityLoss (mnplMeasure ε S) prior ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ * (2 / ε) :=
  expectedQualityLoss_le_of_pointwise (mnplMeasure ε S) prior
    (integrable_norm_sub_mnplMeasure hε hS)
    (integral_norm_sub_mnplMeasure_le hε hS)

/-- Expected quality loss upper bound for the 2D MNPL mechanism with directional perturbation
covariance $S = \sigma_p^2 u_p u_p^\top + \sigma_o^2 u_o u_o^\top$ for orthonormal $(u_p, u_o)$
and $\sigma_p, \sigma_o > 0$:
$\mathrm{QL}(\mathrm{MNPL}_\varepsilon(S), \pi) \le \max(\sigma_p, \sigma_o) \cdot
\frac{2}{\varepsilon}$. -/
theorem expectedQualityLoss_mnpl_perturbationCov_le {ε σp σo : ℝ} (hε : 0 < ε)
    (hσp : 0 < σp) (hσo : 0 < σo) {up uo : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖up‖ = 1) (ho : ‖uo‖ = 1) (hpo : ⟪up, uo⟫ = 0)
    (prior : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure prior] :
    expectedQualityLoss (mnplMeasure ε (mnplPerturbationCov σp σo up uo)) prior ≤
      max σp σo * (2 / ε) := by
  have hS := mnplPerturbationCov_posDef hσp.ne' hσo.ne' hp ho hpo
  have hle := expectedQualityLoss_mnpl_le hε hS prior
  rwa [opNorm_cfcSqrt_mnplPerturbationCov hσp.le hσo.le hp ho hpo] at hle

/-- Strict quality-loss improvement of MNPL over planar Laplace when directional scales satisfy
$0 < \sigma_p, \sigma_o < 1$ and $(u_p, u_o)$ are orthonormal:
$\mathrm{QL}(\mathrm{MNPL}_\varepsilon(S), \pi) < \mathrm{QL}(\mathrm{PL}_\varepsilon, \pi)$. -/
theorem expectedQualityLoss_mnpl_perturbationCov_lt_planarLaplace {ε σp σo : ℝ} (hε : 0 < ε)
    (hσp : 0 < σp) (hσo : 0 < σo) (hσp1 : σp < 1) (hσo1 : σo < 1)
    {up uo : EuclideanSpace ℝ (Fin 2)} (hp : ‖up‖ = 1) (ho : ‖uo‖ = 1) (hpo : ⟪up, uo⟫ = 0)
    (prior : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure prior] :
    expectedQualityLoss (mnplMeasure ε (mnplPerturbationCov σp σo up uo)) prior <
      expectedQualityLoss (planarLaplaceMeasure ε) prior := by
  rw [expectedQualityLoss_planarLaplace hε prior]
  have hle := expectedQualityLoss_mnpl_perturbationCov_le hε hσp hσo hp ho hpo prior
  have h2ε : 0 < 2 / ε := div_pos (by norm_num) hε
  have hlt : max σp σo * (2 / ε) < 2 / ε := by
    calc max σp σo * (2 / ε)
        < 1 * (2 / ε) := mul_lt_mul_of_pos_right (max_lt hσp1 hσo1) h2ε
      _ = 2 / ε := one_mul _
  exact lt_of_le_of_lt hle hlt

/-- Integrability of the squared Euclidean perturbation distance $z' \mapsto \|z' - z\|_2^2$ under
the MNPL measure for $\varepsilon > 0$ and positive definite $S$. -/
theorem integrable_norm_sq_sub_mnplMeasure {ε : ℝ} (hε : 0 < ε)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun z' ↦ ‖z' - z‖ ^ 2) (mnplMeasure ε S z) := by
  rw [← mnplMeasure_eq_map_planarLaplace ε hS z,
    integrable_map_measure (by fun_prop) (measurable_add_cfcSqrt_toEuclideanLin S z).aemeasurable]
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hint_pl := integrable_norm_sq_sub_planarLaplaceMeasure hε (0 : EuclideanSpace ℝ (Fin 2))
  refine (hint_pl.const_mul (‖A‖ ^ 2)).mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  have h1 := norm_sub_mnplMap_le S z w
  have hsq : ‖(z + (CFC.sqrt S).toEuclideanLin w) - z‖ ^ 2 ≤ (‖A‖ * ‖w - 0‖) ^ 2 := by
    nlinarith [norm_nonneg ((z + (CFC.sqrt S).toEuclideanLin w) - z), norm_nonneg A, norm_nonneg w]
  have hnonneg : (0 : ℝ) ≤ ‖(z + (CFC.sqrt S).toEuclideanLin w) - z‖ ^ 2 := sq_nonneg _
  change ‖‖(z + (CFC.sqrt S).toEuclideanLin w) - z‖ ^ 2‖ ≤ ‖A‖ ^ 2 * ‖w - 0‖ ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, ← mul_pow]
  exact hsq

/-- Upper bound on the expected squared Euclidean perturbation distance of MNPL:
$\int \|z' - z\|_2^2 \, d\mathrm{MNPL}_\varepsilon(S, z)(z') \le
\|(S^{1/2})_{\mathrm{op}}\|^2 \cdot \frac{6}{\varepsilon^2}$. -/
theorem integral_norm_sq_sub_mnplMeasure_le {ε : ℝ} (hε : 0 < ε)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin 2)) :
    ∫ z', ‖z' - z‖ ^ 2 ∂(mnplMeasure ε S z) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ ^ 2 * (6 / ε ^ 2) := by
  rw [← mnplMeasure_eq_map_planarLaplace ε hS z,
    integral_map (measurable_add_cfcSqrt_toEuclideanLin S z).aemeasurable (by fun_prop)]
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hint_pl := integrable_norm_sq_sub_planarLaplaceMeasure hε (0 : EuclideanSpace ℝ (Fin 2))
  have h_eq := integral_norm_sq_sub_planarLaplaceMeasure hε (0 : EuclideanSpace ℝ (Fin 2))
  have hle : ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖(z + (CFC.sqrt S).toEuclideanLin w) - z‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖w - 0‖ ^ 2 := fun w ↦ by
    have h1 := norm_sub_mnplMap_le S z w
    nlinarith [norm_nonneg ((z + (CFC.sqrt S).toEuclideanLin w) - z), norm_nonneg A, norm_nonneg w]
  have hint_lhs :
      Integrable (fun w ↦ ‖(z + (CFC.sqrt S).toEuclideanLin w) - z‖ ^ 2)
        (planarLaplaceMeasure ε 0) :=
    (hint_pl.const_mul (‖A‖ ^ 2)).mono' (by fun_prop) (ae_of_all _ fun w ↦ by
      have hw := hle w
      have hnonneg : (0 : ℝ) ≤ ‖(z + (CFC.sqrt S).toEuclideanLin w) - z‖ ^ 2 := sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hw)
  calc ∫ w, ‖(z + (CFC.sqrt S).toEuclideanLin w) - z‖ ^ 2 ∂(planarLaplaceMeasure ε 0)
      ≤ ∫ w, ‖A‖ ^ 2 * ‖w - 0‖ ^ 2 ∂(planarLaplaceMeasure ε 0) :=
        integral_mono hint_lhs (hint_pl.const_mul (‖A‖ ^ 2)) hle
    _ = ‖A‖ ^ 2 * (6 / ε ^ 2) := by rw [integral_const_mul, h_eq]

/-- Non-vanishing distributional range query error of the planar Laplace mechanism at every
query radius $r \in \mathbb{R}$ when $\varepsilon > 0$. -/
theorem probRangeQueryError_planarLaplace_pos {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    0 < probRangeQueryError (planarLaplaceMeasure ε) z r := by
  rw [probRangeQueryError_def]
  have hprob := isProbabilityMeasure_planarLaplaceMeasure hε z
  let s : Set (EuclideanSpace ℝ (Fin 2)) := {z' | r < ‖z' - z‖}
  have hs_meas : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop)
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨?_, ?_⟩
  · rw [planarLaplaceMeasure_apply]
    let z₀ : EuclideanSpace ℝ (Fin 2) := z + WithLp.toLp 2 ![max r 0 + 1, 0]
    have hz₀_dist : r < ‖z₀ - z‖ := by
      have hnorm : ‖z₀ - z‖ = max r 0 + 1 := by
        rw [add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact Real.sqrt_sq (by positivity)
      linarith [le_max_left r 0]
    have hs_open : IsOpen s := isOpen_lt continuous_const (by fun_prop)
    have hs_nonempty : s.Nonempty := ⟨z₀, hz₀_dist⟩
    have hvol_pos : 0 < volume s := hs_open.measure_pos volume hs_nonempty
    rw [pos_iff_ne_zero]
    intro hzero
    rw [setLIntegral_eq_zero_iff hs_meas (measurable_planarLaplacePDF ε z)] at hzero
    have hae : ∀ᵐ x ∂(volume.restrict s), False := by
      rw [ae_restrict_iff' hs_meas]
      filter_upwards [hzero] with x hx_zero hx_mem
      have hx0 := hx_zero hx_mem
      rw [planarLaplacePDF_def] at hx0
      exact (ENNReal.ofReal_pos.mpr (planarLaplacePDFReal_pos hε z x)).ne' hx0
    have hrestrict_zero : volume.restrict s Set.univ = 0 :=
      Measure.measure_univ_eq_zero.mpr (by simpa using hae)
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hrestrict_zero
    exact hvol_pos.ne' hrestrict_zero
  · change planarLaplaceMeasure ε z s < ⊤
    exact lt_top_iff_ne_top.mpr (measure_ne_top (planarLaplaceMeasure ε z) s)

/-- Markov first-moment upper bound on distributional range query error of the planar Laplace
mechanism for $\varepsilon > 0$ and query radius $r > 0$:
$\mathrm{RQE}(\mathrm{PL}_\varepsilon, z, r) \le \frac{2}{\varepsilon r}$. -/
theorem probRangeQueryError_planarLaplace_le {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    probRangeQueryError (planarLaplaceMeasure ε) z r ≤ (2 / ε) / r := by
  have hprob := isProbabilityMeasure_planarLaplaceMeasure hε z
  calc probRangeQueryError (planarLaplaceMeasure ε) z r
      ≤ (∫ z', ‖z' - z‖ ∂(planarLaplaceMeasure ε z)) / r :=
        probRangeQueryError_le_div_of_integrable (planarLaplaceMeasure ε) z hr
          (integrable_norm_sub_planarLaplaceMeasure hε z)
    _ = (2 / ε) / r := by rw [integral_norm_sub_planarLaplaceMeasure hε z]

/-- Markov second-moment upper bound on distributional range query error of the planar Laplace
mechanism for $\varepsilon > 0$ and query radius $r > 0$:
$\mathrm{RQE}(\mathrm{PL}_\varepsilon, z, r) \le \frac{6}{\varepsilon^2 r^2}$. -/
theorem probRangeQueryError_planarLaplace_le_sq {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    probRangeQueryError (planarLaplaceMeasure ε) z r ≤ (6 / ε ^ 2) / r ^ 2 := by
  have hprob := isProbabilityMeasure_planarLaplaceMeasure hε z
  calc probRangeQueryError (planarLaplaceMeasure ε) z r
      ≤ (∫ z', ‖z' - z‖ ^ 2 ∂(planarLaplaceMeasure ε z)) / r ^ 2 :=
        probRangeQueryError_le_sq_div_of_integrable (planarLaplaceMeasure ε) z hr
          (integrable_norm_sq_sub_planarLaplaceMeasure hε z)
    _ = (6 / ε ^ 2) / r ^ 2 := by rw [integral_norm_sq_sub_planarLaplaceMeasure hε z]

/-- Markov first-moment upper bound on distributional range query error of the MNPL mechanism for
$\varepsilon > 0$, positive definite $S$, and query radius $r > 0$:
$\mathrm{RQE}(\mathrm{MNPL}_\varepsilon(S), z, r) \le
\|(S^{1/2})_{\mathrm{op}}\| \frac{2}{\varepsilon r}$. -/
theorem probRangeQueryError_mnpl_le {ε : ℝ} (hε : 0 < ε)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (z : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    probRangeQueryError (mnplMeasure ε S) z r ≤
      (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ * (2 / ε)) / r := by
  have hprob := isProbabilityMeasure_mnplMeasure hε hS z
  calc probRangeQueryError (mnplMeasure ε S) z r
      ≤ (∫ z', ‖z' - z‖ ∂(mnplMeasure ε S z)) / r :=
        probRangeQueryError_le_div_of_integrable (mnplMeasure ε S) z hr
          (integrable_norm_sub_mnplMeasure hε hS z)
    _ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ * (2 / ε)) / r :=
        div_le_div_of_nonneg_right (integral_norm_sub_mnplMeasure_le hε hS z) hr.le

/-- Markov first-moment upper bound on distributional range query error of the 2D MNPL mechanism
with directional perturbation covariance $S = \sigma_p^2 u_p u_p^\top + \sigma_o^2 u_o u_o^\top$
for orthonormal $(u_p, u_o)$ and $\sigma_p, \sigma_o > 0$:
$\mathrm{RQE}(\mathrm{MNPL}_\varepsilon(S), z, r) \le \max(\sigma_p, \sigma_o)
\frac{2}{\varepsilon r}$. -/
theorem probRangeQueryError_mnpl_perturbationCov_le {ε σp σo : ℝ} (hε : 0 < ε)
    (hσp : 0 < σp) (hσo : 0 < σo) {up uo : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖up‖ = 1) (ho : ‖uo‖ = 1) (hpo : ⟪up, uo⟫ = 0)
    (z : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    probRangeQueryError (mnplMeasure ε (mnplPerturbationCov σp σo up uo)) z r ≤
      (max σp σo * (2 / ε)) / r := by
  have hS := mnplPerturbationCov_posDef hσp.ne' hσo.ne' hp ho hpo
  have hle := probRangeQueryError_mnpl_le hε hS z hr
  rwa [opNorm_cfcSqrt_mnplPerturbationCov hσp.le hσo.le hp ho hpo] at hle

private lemma relu_e0_dense {n m : ℕ} [NeZero n] [NeZero m]
    (v : EuclideanSpace ℝ (Fin m)) (hv : 0 ≤ v 0)
    (W : Matrix (Fin n) (Fin m) ℝ)
    (hW : W = Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then (1 : ℝ) else 0) :
    ∀ r : Fin n, reluVec (denseLayer W 0 v) r = if r = 0 then v 0 else 0 := by
  intro r
  subst hW
  simp only [reluVec_apply, denseLayer_apply, PiLp.zero_apply, add_zero, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  by_cases hr : r = 0
  · subst hr
    have h0_mem : (0 : Fin m) ∈ Finset.univ := Finset.mem_univ _
    have hsum :
        (∑ c : Fin m, (if (0 : Fin n) = 0 ∧ c = 0 then (1 : ℝ) else 0) * v.ofLp c) =
          v 0 := by
      rw [Finset.sum_eq_single (0 : Fin m)]
      · simp
      · intro c _ hc
        simp [hc]
      · intro h
        exact absurd h0_mem h
    rw [hsum, max_eq_right hv]
    rfl
  · have hsum : (∑ c : Fin m, (if r = 0 ∧ c = 0 then (1 : ℝ) else 0) * v.ofLp c) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by simp [hr]
    rw [hsum, max_self, eq_comm, ite_eq_right_iff]
    intro h
    exact absurd h hr

/-- End-to-end constructive non-vacuity instantiation of the complete Channel Charting + CLI +
MNPL + Utility framework: constructs a 4-user CSI point cloud across $N = 2$ antennas with the
unitary DFT beamspace feature extractor `extractCSIFeatures`, an explicit non-constant 5-layer
encoder `ChartEncoder5Layer` yielding distinct chart locations `z 0 ≠ z 1` and non-zero local
covariance `localNeighborCov`, orthogonal eigenbasis perturbation covariance
`S = mnplPerturbationCov 0.01 0.05 up uo` with $\sigma_p < \sigma_o$, verifies $S.\mathrm{PosDef}$
and `det S = 0.01^2 * 0.05^2`, certifies `SatisfiesCLI (mahalanobisDist S) (mnplMeasure 2 S) 2`,
confirms finite expected quality loss, and checks `[0, 1]` bounds of `trustworthiness`. -/
theorem exists_cc_mnpl_pipeline_witness :
    ∃ (hCSI : Fin 4 → EuclideanSpace ℂ (Fin 2))
      (enc : ChartEncoder5Layer 4 2)
      (Q S : Matrix (Fin 2) (Fin 2) ℝ)
      (up uo : EuclideanSpace ℝ (Fin 2)),
      let f := fun i ↦ extractCSIFeatures 2 1 (Matrix.dftMatrix 2) (hCSI i)
      let z := fun i ↦ enc.eval (f i)
      z 0 ≠ z 1 ∧
      localNeighborCov f z 0 2 ≠ 0 ∧
      Matrix.IsSortedEigenDecomp (localNeighborCov f z 0 2)
        (Classical.choose (localNeighborCov_exists_isSortedEigenDecomp f z 0 2)) Q ∧
      up = principalEigenDir Q ∧
      uo = orthogonalEigenDir Q ∧
      S = mnplPerturbationCov (1 / 100) (5 / 100) up uo ∧
      S.PosDef ∧
      S.det = (1 / 100 : ℝ) ^ 2 * (5 / 100 : ℝ) ^ 2 ∧
      SatisfiesCLI (ProbabilityTheory.mahalanobisDist S) (mnplMeasure 2 S) 2 ∧
      expectedQualityLoss (mnplMeasure 2 S) (Measure.dirac 0) ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ * 1 ∧
      (0 ≤ trustworthiness 4 1 (neighborRank (fun a b ↦ dist (f a) (f b)))
          (fun i ↦ kNearestNeighbors (fun a b ↦ dist (z a) (z b)) i 1) ∧
        trustworthiness 4 1 (neighborRank (fun a b ↦ dist (f a) (f b)))
          (fun i ↦ kNearestNeighbors (fun a b ↦ dist (z a) (z b)) i 1) ≤ 1) := by
  let hCSI : Fin 4 → EuclideanSpace ℂ (Fin 2) := fun i ↦
    WithLp.toLp 2 ![((i : ℝ) + 1 : ℂ), (0 : ℂ)]
  let w1 : Matrix (Fin 256) (Fin 4) ℝ := Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
  let w2 : Matrix (Fin 128) (Fin 256) ℝ := Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
  let w3 : Matrix (Fin 64) (Fin 128) ℝ := Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
  let w4 : Matrix (Fin 32) (Fin 64) ℝ := Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
  let w5 : Matrix (Fin 2) (Fin 32) ℝ := Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
  let enc : ChartEncoder5Layer 4 2 := ⟨w1, 0, w2, 0, w3, 0, w4, 0, w5, 0⟩
  let f : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦
    extractCSIFeatures 2 1 (Matrix.dftMatrix 2) (hCSI i)
  let z : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ enc.eval (f i)
  have hf_zero_pos : ∀ i : Fin 4, 0 ≤ f i 0 := fun i ↦ extractCSIFeatures_nonneg _ _ _ _ _
  have hz_eval : ∀ i : Fin 4, z i = WithLp.toLp 2 ![f i 0, 0] := by
    intro i
    have hl1 : reluVec (denseLayer w1 0 (f i)) 0 = f i 0 := by
      simpa only [↓reduceIte] using relu_e0_dense (f i) (hf_zero_pos i) w1 rfl 0
    have h0_l1 : 0 ≤ reluVec (denseLayer w1 0 (f i)) 0 := by
      rw [hl1]
      exact hf_zero_pos i
    have hl2 : reluVec (denseLayer w2 0 (reluVec (denseLayer w1 0 (f i)))) 0 = f i 0 := by
      have h := relu_e0_dense (reluVec (denseLayer w1 0 (f i))) h0_l1 w2 rfl 0
      simpa only [↓reduceIte, hl1] using h
    have h0_l2 : 0 ≤ reluVec (denseLayer w2 0 (reluVec (denseLayer w1 0 (f i)))) 0 := by
      rw [hl2]
      exact hf_zero_pos i
    have hl3 :
        reluVec (denseLayer w3 0
          (reluVec (denseLayer w2 0 (reluVec (denseLayer w1 0 (f i)))))) 0 = f i 0 := by
      have h := relu_e0_dense
        (reluVec (denseLayer w2 0 (reluVec (denseLayer w1 0 (f i))))) h0_l2 w3 rfl 0
      simpa only [↓reduceIte, hl2] using h
    have h0_l3 :
        0 ≤ reluVec (denseLayer w3 0
          (reluVec (denseLayer w2 0 (reluVec (denseLayer w1 0 (f i)))))) 0 := by
      rw [hl3]
      exact hf_zero_pos i
    have hl4 :
        reluVec (denseLayer w4 0
          (reluVec (denseLayer w3 0
            (reluVec (denseLayer w2 0 (reluVec (denseLayer w1 0 (f i)))))))) 0 = f i 0 := by
      have h := relu_e0_dense
        (reluVec (denseLayer w3 0
          (reluVec (denseLayer w2 0 (reluVec (denseLayer w1 0 (f i))))))) h0_l3 w4 rfl 0
      simpa only [↓reduceIte, hl3] using h
    ext k
    fin_cases k
    · change enc.eval (f i) 0 = f i 0
      simp only [ChartEncoder5Layer.eval_apply, enc, PiLp.zero_apply, add_zero, Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, w5, Matrix.of_apply]
      rw [Finset.sum_eq_single (0 : Fin 32)]
      · simp only [and_self, ↓reduceIte, one_mul]
        exact hl4
      · intro c _ hc
        simp [hc]
      · simp
    · change enc.eval (f i) 1 = 0
      simp only [ChartEncoder5Layer.eval_apply, enc, PiLp.zero_apply, add_zero, Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, w5, Matrix.of_apply]
      exact Finset.sum_eq_zero fun c _ ↦ by simp
  have hf_val : ∀ i : Fin 4, f i = WithLp.toLp 2 (fun _ ↦ ((i : ℝ) + 1)⁻¹) := by
    intro i
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hnorm_h : ‖hCSI i‖ = (i : ℝ) + 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : ‖hCSI i 0‖ = (i : ℝ) + 1 := by
        have hcast : hCSI i 0 = (((i : ℝ) + 1 : ℝ) : ℂ) := by
          simp [hCSI]
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg hi_pos.le]
      have h1 : ‖hCSI i 1‖ = 0 := by
        simp [hCSI]
      rw [h0, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hi_pos.le]
    have hexp_half : (2 * (1 : ℝ))⁻¹ = (1 / 2 : ℝ) := by norm_num
    have hcoeff :
        csiScalingFactor 2 1 (hCSI i) * ((i : ℝ) + 1) =
          Real.sqrt 2 * (Real.sqrt ((i : ℝ) + 1))⁻¹ := by
      rw [csiScalingFactor_apply, hnorm_h, hexp_half, ← Real.sqrt_eq_rpow]
      have hpow : ((i : ℝ) + 1) ^ (1 + (1 / 2 : ℝ)) =
          ((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1) := by
        rw [Real.rpow_add hi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hpow]
      have hsq2_eq : √((2 : ℕ) : ℝ) = √2 := by norm_num
      rw [hsq2_eq]
      field_simp [hi_pos.ne']
    have hsc0 : scaleCSI 2 1 (hCSI i) 0 =
        ((Real.sqrt 2 * (Real.sqrt ((i : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by
      rw [scaleCSI_def, PiLp.smul_apply, smul_eq_mul, ← hcoeff]
      push_cast
      rfl
    have hsc1 : scaleCSI 2 1 (hCSI i) 1 = 0 := by
      rw [scaleCSI_def, PiLp.smul_apply, smul_eq_mul]
      simp [hCSI]
    have hT0 : ∀ a : Fin 2,
        ((Matrix.dftMatrix 2).toEuclideanLin (scaleCSI 2 1 (hCSI i))) a =
          (((Real.sqrt ((i : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by
      intro a
      rw [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        hsc0, hsc1, mul_zero, add_zero, Matrix.dftMatrix_apply]
      have hzero :
          (-2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((0 : Fin 2) : ℂ) / ((2 : ℕ) : ℂ)) = 0 := by
        simp
      rw [hzero, Complex.exp_zero, mul_one]
      have hsq2 : (Real.sqrt (2 : ℕ) : ℂ) ≠ 0 := by
        have hpos : (0 : ℝ) < Real.sqrt (2 : ℕ) := Real.sqrt_pos.mpr (by norm_num)
        exact Complex.ofReal_ne_zero.mpr hpos.ne'
      have hnorm2 : ((Real.sqrt (2 : ℕ) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by norm_num
      push_cast
      rw [← hnorm2]
      field_simp [hsq2]
    ext k
    change extractCSIFeatures 2 1 (Matrix.dftMatrix 2) (hCSI i) k = ((i : ℝ) + 1)⁻¹
    rw [extractCSIFeatures_def, PiLp.toLp_apply,
      beamspaceMatrix_csiSecondMoment_eq (Matrix.dftMatrix 2) (scaleCSI 2 1 (hCSI i)),
      hT0 _, hT0 _]
    have hsq_nonneg : 0 ≤ (Real.sqrt ((i : ℝ) + 1))⁻¹ := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg hsq_nonneg, ← mul_inv,
      Real.mul_self_sqrt hi_pos.le]
  have hz0 : ∀ i : Fin 4, z i 0 = ((i : ℝ) + 1)⁻¹ := fun i ↦ by
    rw [hz_eval i, PiLp.toLp_apply]
    simp [hf_val i]
  have hz_ne : z 0 ≠ z 1 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [hz0 0, hz0 1] at h0
    norm_num at h0
  have hcov_ne : localNeighborCov f z 0 2 ≠ 0 := by
    let nbrs := kNearestNeighbors (fun a b ↦ dist (f a) (f b)) (0 : Fin 4) 2
    have hcard : nbrs.card = 2 :=
      kNearestNeighbors_pointCloud_card f (0 : Fin 4) (K := 2) (by norm_num)
    obtain ⟨j₁, hj₁, j₂, hj₂, hj_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < nbrs.card)
    refine localNeighborCov_ne_zero_of_ne f z 0 2 hj₁ hj₂ fun hzeq ↦ ?_
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzeq
    rw [hz0 j₁, hz0 j₂] at h0
    have hinv_eq : ((j₁ : ℝ) + 1) = ((j₂ : ℝ) + 1) := inv_injective h0
    exact hj_ne (Fin.ext (by exact_mod_cast (add_right_cancel hinv_eq : (j₁ : ℝ) = (j₂ : ℝ))))
  have hex := localNeighborCov_exists_isSortedEigenDecomp f z 0 2
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Classical.choose (Classical.choose_spec hex)
  have hQ_eig : Matrix.IsSortedEigenDecomp (localNeighborCov f z 0 2)
      (Classical.choose hex) Q := Classical.choose_spec (Classical.choose_spec hex)
  let up := principalEigenDir Q
  let uo := orthogonalEigenDir Q
  have hon := principal_orthogonal_orthonormal hQ_eig.1
  let S := mnplPerturbationCov (1 / 100) (5 / 100) up uo
  have hS : S.PosDef :=
    mnplPerturbationCov_posDef (by norm_num) (by norm_num) hon.1 hon.2.1 hon.2.2
  have hdet : S.det = (1 / 100 : ℝ) ^ 2 * (5 / 100 : ℝ) ^ 2 :=
    det_mnplPerturbationCov (1 / 100) (5 / 100) hon.1 hon.2.1 hon.2.2
  have hcli := mnpl_satisfiesCLI (ε := 2) (by norm_num) hS
  have hql := expectedQualityLoss_mnpl_le (ε := 2) (by norm_num) hS
    (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)))
  have htw := trustworthiness_pointCloud_mem_Icc (U := 4) (K := 1) (by norm_num) (by norm_num) f z
  refine ⟨hCSI, enc, Q, S, up, uo, hz_ne, hcov_ne, hQ_eig, rfl, rfl, rfl, hS, hdet, hcli, ?_, htw⟩
  simpa using hql

end SystemAndUtilityBridges

end Papers.arxiv_2606_03571
