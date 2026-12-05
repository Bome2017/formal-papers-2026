module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, Alessandro Della Pia,
Lucia Russo, and Constantinos Siettos, "RANDSMAPs: Random-Feature/multi-Scale Neural Decoders
with Mass Preservation", arXiv:2601.14794 (v1), https://arxiv.org/abs/2601.14794. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Fourier.RandomFourierKernel
public import PaperLib.Analysis.PositiveDefinite.GaussianRbfMatrix
public import Papers.arxiv_2601_14794.ClassicalDecoders

import PaperLib.Analysis.Matrix.CompactSVD

/-!
# Random-Feature and Multi-Scale Neural Decoders: RFF Kernels and Multi-Scale Measures

Formalizes the Bochner Gaussian Random Fourier Features (Section 4.1b) and Multi-Scale Random
Fourier Features (Section 4.2) of Dimitrios G. Patsatzis, Alessandro Della Pia, Lucia Russo, and
Constantinos Siettos, *RANDSMAPs: Random-Feature/multi-Scale Neural Decoders with Mass
Preservation* (`arXiv:2601.14794v1`), all placed in `namespace Papers.arxiv_2601_14794` and
recalled from `PaperLib.Analysis.PositiveDefinite.GaussianRbfMatrix` and
`PaperLib.Analysis.Fourier.RandomFourierKernel`.

## Main declarations

- `Papers.arxiv_2601_14794.rffFeature`, `Papers.arxiv_2601_14794.rffFeatureMatrix`,
  `Papers.arxiv_2601_14794.rffCrossKernelMatrix`, `Papers.arxiv_2601_14794.rffKernelMatrix`,
  `Papers.arxiv_2601_14794.gaussianRbfKernelMatrix`,
  `Papers.arxiv_2601_14794.isotropicGaussianKernelMatrix`,
  `Papers.arxiv_2601_14794.isotropicGaussianCrossKernelMatrix`.
- `Papers.arxiv_2601_14794.integral_rffKernelMatrix_eq_gaussianRbf`,
  `Papers.arxiv_2601_14794.integral_rffKernelMatrix_eq_isotropic`,
  `Papers.arxiv_2601_14794.integral_rffCrossKernelMatrix_eq_isotropic`,
  `Papers.arxiv_2601_14794.posSemidef_gaussianRbfKernelMatrix`,
  `Papers.arxiv_2601_14794.posDef_gaussianRbfKernelMatrix`,
  `Papers.arxiv_2601_14794.posDef_isotropicGaussianKernelMatrix`.
- `Papers.arxiv_2601_14794.integral_l2_opNorm_rffKernelMatrix_sub_gaussianRbf_le`,
  `Papers.arxiv_2601_14794.integral_l2_opNorm_rffKernelMatrix_sub_isotropic_le`,
  `Papers.arxiv_2601_14794.tendsto_integral_l2_opNorm_rffKernelMatrix_sub_gaussianRbf`,
  `Papers.arxiv_2601_14794.tendsto_integral_l2_opNorm_rffKernelMatrix_sub_isotropic`.
- `Papers.arxiv_2601_14794.multiGaussianKernelMatrix`,
  `Papers.arxiv_2601_14794.multiGaussianKernelMatrix_add_const`,
  `Papers.arxiv_2601_14794.continuous_multiGaussianKernelMatrix`,
  `Papers.arxiv_2601_14794.posSemidef_multiGaussianKernelMatrix`,
  `Papers.arxiv_2601_14794.posDef_multiGaussianKernelMatrix`,
  `Papers.arxiv_2601_14794.multiScaleMarginalPDF`,
  `Papers.arxiv_2601_14794.multiScaleHierMeasure`,
  `Papers.arxiv_2601_14794.multiScaleHierMeasure_eq_withDensity`,
  `Papers.arxiv_2601_14794.integral_multiScaleMarginalPDF_eq_one`,
  `Papers.arxiv_2601_14794.integral_rffKernelMatrix_multiScale_eq`,
  `Papers.arxiv_2601_14794.multiScaleSampleKernelMatrix`,
  `Papers.arxiv_2601_14794.multiScaleExpectedKernelMatrix`,
  `Papers.arxiv_2601_14794.integral_l2_opNorm_multiScale_sub_le`,
  `Papers.arxiv_2601_14794.exists_multiScaleSampleKernelMatrix_pi_witness`.

## Source correspondence

- Section 4.1b (`template.tex`, lines 428–561):
  `\label{eq:fourierrand}`–`\label{eq:RBF_kernel}`, `\label{eq:Tropp-Bernstein1}`.
- Section 4.2 (`template.tex`, lines 562–698):
  `\label{eq:conditionalprobab}`–`\label{eq:boundmultikernel}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_14794

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ## Section 1: Random Fourier Features and Gaussian RBF Kernels -/

section RffKernels

/-- Normalized cosine random Fourier feature `ϕ(y; (w, b)) = √(2 / P) * cos (⟪w, y⟫ + b)`. -/
abbrev rffFeature {d : ℕ} (P : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Matrix.cosRffFeature P w b y

/-- Definitional formula for `Papers.arxiv_2601_14794.rffFeature`. -/
theorem rffFeature_def {d : ℕ} (P : ℕ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    rffFeature P w b y = Real.sqrt (2 / (P : ℝ)) * Real.cos (⟪w, y⟫_ℝ + b) :=
  Matrix.cosRffFeature_def P w b y

/-- Bias-free random Fourier feature matrix `Φ_{ik} = rffFeature P (w k) (b k) (y i)`. -/
abbrev rffFeatureMatrix {d n P : ℕ} (w : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin P) ℝ :=
  Matrix.cosRffFeatureMatrix w b y

/-- Definitional formula for `Papers.arxiv_2601_14794.rffFeatureMatrix`. -/
theorem rffFeatureMatrix_def {d n P : ℕ} (w : Fin P → EuclideanSpace ℝ (Fin d)) (b : Fin P → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    rffFeatureMatrix w b y = Matrix.of fun i k ↦ rffFeature P (w k) (b k) (y i) :=
  Matrix.cosRffFeatureMatrix_def w b y

/-- Entrywise formula for `Papers.arxiv_2601_14794.rffFeatureMatrix`. -/
@[grind =] theorem rffFeatureMatrix_apply {d n P : ℕ} (w : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (k : Fin P) :
    rffFeatureMatrix w b y i k = rffFeature P (w k) (b k) (y i) :=
  Matrix.cosRffFeatureMatrix_apply w b y i k

/-- RFF-induced empirical cross-kernel matrix `K^* = Φ^* * Φ_Sᵀ`. -/
abbrev rffCrossKernelMatrix {d n L : ℕ} (P : ℕ) (w : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin L) (Fin n) ℝ :=
  Matrix.cosRffCrossKernelMatrix P w b yStar y

/-- Definitional formula for `Papers.arxiv_2601_14794.rffCrossKernelMatrix`. -/
theorem rffCrossKernelMatrix_def {d n L : ℕ} (P : ℕ) (w : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    rffCrossKernelMatrix P w b yStar y = rffFeatureMatrix w b yStar * (rffFeatureMatrix w b y)ᵀ :=
  Matrix.cosRffCrossKernelMatrix_def P w b yStar y

/-- Entrywise formula for `Papers.arxiv_2601_14794.rffCrossKernelMatrix`. -/
theorem rffCrossKernelMatrix_apply {d n L : ℕ} (P : ℕ) (w : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin L) (j : Fin n) :
    rffCrossKernelMatrix P w b yStar y i j =
      (P : ℝ)⁻¹ * ∑ k : Fin P,
        2 * Real.cos (⟪w k, yStar i⟫_ℝ + b k) * Real.cos (⟪w k, y j⟫_ℝ + b k) :=
  Matrix.cosRffCrossKernelMatrix_apply P w b yStar y i j

/-- RFF-induced empirical Gram kernel matrix `K_S = Φ_S * Φ_Sᵀ`. -/
abbrev rffKernelMatrix {d n : ℕ} (P : ℕ) (w : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.cosRffKernelMatrix P w b y

/-- Definitional formula for `Papers.arxiv_2601_14794.rffKernelMatrix`. -/
theorem rffKernelMatrix_def {d n : ℕ} (P : ℕ) (w : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    rffKernelMatrix P w b y = rffFeatureMatrix w b y * (rffFeatureMatrix w b y)ᵀ :=
  Matrix.cosRffKernelMatrix_def P w b y

/-- Entrywise formula for `Papers.arxiv_2601_14794.rffKernelMatrix`. -/
theorem rffKernelMatrix_apply {d n : ℕ} (P : ℕ) (w : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    rffKernelMatrix P w b y i j =
      (P : ℝ)⁻¹ * ∑ k : Fin P,
        2 * Real.cos (⟪w k, y i⟫_ℝ + b k) * Real.cos (⟪w k, y j⟫_ℝ + b k) :=
  Matrix.cosRffKernelMatrix_apply P w b y i j

/-- `rffKernelMatrix P w b y` is symmetric. -/
theorem isSymm_rffKernelMatrix {d n : ℕ} (P : ℕ) (w : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (rffKernelMatrix P w b y).IsSymm :=
  Matrix.isSymm_cosRffKernelMatrix P w b y

/-- `rffKernelMatrix P w b y` is positive semidefinite. -/
theorem posSemidef_rffKernelMatrix {d n : ℕ} (P : ℕ) (w : Fin P → EuclideanSpace ℝ (Fin d))
    (b : Fin P → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (rffKernelMatrix P w b y).PosSemidef :=
  Matrix.posSemidef_cosRffKernelMatrix P w b y

/-- Anisotropic Gaussian RBF kernel matrix
`K_bar_{ij} = exp (-(1/2) * (y_i - y_j) ⬝ᵥ Sw *ᵥ (y_i - y_j))`. -/
abbrev gaussianRbfKernelMatrix {d n : ℕ} (Sw : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.gaussianRbfMatrix Sw y

/-- Definitional formula for `Papers.arxiv_2601_14794.gaussianRbfKernelMatrix`. -/
theorem gaussianRbfKernelMatrix_def {d n : ℕ} (Sw : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    gaussianRbfKernelMatrix Sw y =
      Matrix.of fun i j ↦ Real.exp (-(1 / 2 : ℝ) * ((y i - y j) ⬝ᵥ Sw *ᵥ (y i - y j))) :=
  Matrix.gaussianRbfMatrix_def Sw y

/-- Entrywise formula for `Papers.arxiv_2601_14794.gaussianRbfKernelMatrix`. -/
@[grind =] theorem gaussianRbfKernelMatrix_apply {d n : ℕ}
    (Sw : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    gaussianRbfKernelMatrix Sw y i j =
      Real.exp (-(1 / 2 : ℝ) * ((y i - y j) ⬝ᵥ Sw *ᵥ (y i - y j))) :=
  Matrix.gaussianRbfMatrix_apply Sw y i j

/-- `gaussianRbfKernelMatrix Sw y` is symmetric for any precision matrix `Sw`. -/
theorem isSymm_gaussianRbfKernelMatrix {d n : ℕ} (Sw : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (gaussianRbfKernelMatrix Sw y).IsSymm :=
  Matrix.isSymm_gaussianRbfMatrix Sw y

/-- Isotropic Gaussian RBF kernel matrix `exp (-(1/2) * σ_w^2 * ‖y_i - y_j‖^2)`. -/
abbrev isotropicGaussianKernelMatrix {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.isotropicGaussianMatrix σ_w y

/-- Definitional formula for `Papers.arxiv_2601_14794.isotropicGaussianKernelMatrix`. -/
theorem isotropicGaussianKernelMatrix_def {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianKernelMatrix σ_w y =
      Matrix.of fun i j ↦ Real.exp (-(1 / 2 : ℝ) * σ_w ^ 2 * ‖y i - y j‖ ^ 2) :=
  Matrix.isotropicGaussianMatrix_def σ_w y

/-- Entrywise formula for `Papers.arxiv_2601_14794.isotropicGaussianKernelMatrix`. -/
@[grind =] theorem isotropicGaussianKernelMatrix_apply {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    isotropicGaussianKernelMatrix σ_w y i j =
      Real.exp (-(1 / 2 : ℝ) * σ_w ^ 2 * ‖y i - y j‖ ^ 2) :=
  Matrix.isotropicGaussianMatrix_apply σ_w y i j

/-- `gaussianRbfKernelMatrix (σ_w ^ 2 • 1) y = isotropicGaussianKernelMatrix σ_w y`. -/
theorem gaussianRbfKernelMatrix_smul_one {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    gaussianRbfKernelMatrix (σ_w ^ 2 • 1) y = isotropicGaussianKernelMatrix σ_w y :=
  Matrix.gaussianRbfMatrix_smul_one σ_w y

/-- Matches `isotropicGaussianKernelMatrix σ_w y` to `gaussianKernelMatrix y (√2 / σ_w)`. -/
theorem isotropicGaussianKernelMatrix_eq_gaussianKernelMatrix {d n : ℕ} {σ_w : ℝ} (hσ : 0 < σ_w)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianKernelMatrix σ_w y = gaussianKernelMatrix y (Real.sqrt 2 / σ_w) := by
  ext i j; simp only [isotropicGaussianKernelMatrix_apply, gaussianKernelMatrix_apply]
  congr 1; rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp [hσ.ne']

/-- Isotropic Gaussian cross-kernel matrix `exp (-(1/2) * σ_w^2 * ‖yStar_i - y_j‖^2)`. -/
abbrev isotropicGaussianCrossKernelMatrix {d L n : ℕ} (σ_w : ℝ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin L) (Fin n) ℝ :=
  Matrix.isotropicGaussianCrossMatrix σ_w yStar y

/-- Definitional formula for `Papers.arxiv_2601_14794.isotropicGaussianCrossKernelMatrix`. -/
theorem isotropicGaussianCrossKernelMatrix_def {d L n : ℕ} (σ_w : ℝ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianCrossKernelMatrix σ_w yStar y =
      Matrix.of fun i j ↦ Real.exp (-(1 / 2 : ℝ) * σ_w ^ 2 * ‖yStar i - y j‖ ^ 2) :=
  Matrix.isotropicGaussianCrossMatrix_def σ_w yStar y

/-- Entrywise formula for `Papers.arxiv_2601_14794.isotropicGaussianCrossKernelMatrix`. -/
@[grind =] theorem isotropicGaussianCrossKernelMatrix_apply {d L n : ℕ} (σ_w : ℝ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin L) (j : Fin n) :
    isotropicGaussianCrossKernelMatrix σ_w yStar y i j =
      Real.exp (-(1 / 2 : ℝ) * σ_w ^ 2 * ‖yStar i - y j‖ ^ 2) :=
  Matrix.isotropicGaussianCrossMatrix_apply σ_w yStar y i j

/-- Matches `isotropicGaussianCrossKernelMatrix σ_w yStar y` to
`gaussianCrossKernelMatrix yStar y (√2 / σ_w)`. -/
theorem isotropicGaussianCrossKernelMatrix_eq_gaussianCrossKernelMatrix {d L n : ℕ} {σ_w : ℝ}
    (hσ : 0 < σ_w) (yStar : Fin L → EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianCrossKernelMatrix σ_w yStar y =
      gaussianCrossKernelMatrix yStar y (Real.sqrt 2 / σ_w) := by
  ext i j; simp only [isotropicGaussianCrossKernelMatrix_apply, gaussianCrossKernelMatrix_apply]
  congr 1; rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp [hσ.ne']

end RffKernels

/-! ## Section 2: Bochner Unbiasedness, Strict Positive Definiteness, and Matrix Bernstein -/

section BochnerExpectation

/-- **Expected RFF kernel (`\eqref{eq:expectedcosines}`, entrywise):** for `0 < P`,
`Sw.PosSemidef`, and feature draws `(w ω k, b ω k)` with marginal law `N(0, Sw) × U[0, 2π)`, the
expected `(i, j)` entry of `rffKernelMatrix` equals `gaussianRbfKernelMatrix Sw y i j`. -/
theorem integral_rffKernelMatrix_eq_gaussianRbf_apply {d n P : ℕ} (hP : 0 < P)
    {Sw : Matrix (Fin d) (Fin d) ℝ} (hSw : Sw.PosSemidef)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin P → ℝ}
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, b ω k))
      ((multivariateGaussian 0 Sw).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    ∫ ω, rffKernelMatrix P (w ω) (b ω) y i j ∂μ = gaussianRbfKernelMatrix Sw y i j :=
  Matrix.integral_cosRffKernelMatrix_eq_gaussianRbf_apply hP hSw h_law y i j

section L2OpIntegrals
open scoped Matrix.Norms.L2Operator

/-- Spectral-norm Frobenius bound for real rectangular matrices. -/
lemma l2_opNorm_le_sqrt_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) := by
  rw [l2_opNorm_def]
  exact Matrix.l2_opNorm_le_sqrt_sum_sq_entries A

/-- Integrability of `rffCrossKernelMatrix` under any probability measure for which feature pairs
are almost everywhere measurable. -/
lemma integrable_rffCrossKernelMatrix {d n L P : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin P → ℝ}
    (hw_meas : ∀ k, AEMeasurable (fun ω ↦ (w ω k, b ω k)) μ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ rffCrossKernelMatrix P (w ω) (b ω) yStar y) μ :=
  Matrix.integrable_cosRffCrossKernelMatrix hw_meas yStar y

/-- **Expected RFF kernel (`\eqref{eq:expectedcosines}`, matrix form):** for `0 < P`,
`Sw.PosSemidef`, and feature draws with marginal law `N(0, Sw) × U[0, 2π)`,
`∫ ω, rffKernelMatrix P (w ω) (b ω) y ∂μ = gaussianRbfKernelMatrix Sw y`. -/
theorem integral_rffKernelMatrix_eq_gaussianRbf {d n P : ℕ} (hP : 0 < P)
    {Sw : Matrix (Fin d) (Fin d) ℝ} (hSw : Sw.PosSemidef)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin P → ℝ}
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, b ω k))
      ((multivariateGaussian 0 Sw).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, rffKernelMatrix P (w ω) (b ω) y ∂μ = gaussianRbfKernelMatrix Sw y :=
  Matrix.integral_cosRffKernelMatrix_eq_gaussianRbf hP hSw h_law y

/-- **Expected isotropic RFF kernel (`\eqref{eq:RBF_kernel}`):** for `0 < P` and feature draws
with marginal law `N(0, σ_w^2 • 1) × U[0, 2π)`, `∫ ω, rffKernelMatrix P (w ω) (b ω) y ∂μ` equals
`isotropicGaussianKernelMatrix σ_w y`. -/
theorem integral_rffKernelMatrix_eq_isotropic {d n P : ℕ} (hP : 0 < P) (σ_w : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin P → ℝ}
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, b ω k))
      ((multivariateGaussian 0 (σ_w ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, rffKernelMatrix P (w ω) (b ω) y ∂μ = isotropicGaussianKernelMatrix σ_w y :=
  Matrix.integral_cosRffKernelMatrix_eq_isotropic hP σ_w h_law y

/-- **Expected isotropic RFF cross-kernel:** for `0 < P` and feature draws with marginal law
`N(0, σ_w^2 • 1) × U[0, 2π)`, `∫ ω, rffCrossKernelMatrix P (w ω) (b ω) yStar y ∂μ` equals
`isotropicGaussianCrossKernelMatrix σ_w yStar y`. -/
theorem integral_rffCrossKernelMatrix_eq_isotropic {d n L P : ℕ} (hP : 0 < P) (σ_w : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin P → ℝ}
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, b ω k))
      ((multivariateGaussian 0 (σ_w ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (yStar : Fin L → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, rffCrossKernelMatrix P (w ω) (b ω) yStar y ∂μ =
      isotropicGaussianCrossKernelMatrix σ_w yStar y :=
  Matrix.integral_cosRffCrossKernelMatrix_eq_isotropic hP σ_w h_law yStar y

end L2OpIntegrals

end BochnerExpectation

section StrictPosDefGaussian

/-- Whenever `Sw.PosSemidef`, `gaussianRbfKernelMatrix Sw y` is positive semidefinite. -/
theorem posSemidef_gaussianRbfKernelMatrix {d n : ℕ} {Sw : Matrix (Fin d) (Fin d) ℝ}
    (hSw : Sw.PosSemidef) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (gaussianRbfKernelMatrix Sw y).PosSemidef :=
  Matrix.posSemidef_gaussianRbfMatrix hSw y

/-- Whenever `Sw.PosDef` and `Function.Injective y`, `gaussianRbfKernelMatrix Sw y` is `PosDef`. -/
theorem posDef_gaussianRbfKernelMatrix {d n : ℕ} {Sw : Matrix (Fin d) (Fin d) ℝ}
    (hSw : Sw.PosDef) {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : Function.Injective y) :
    (gaussianRbfKernelMatrix Sw y).PosDef :=
  Matrix.posDef_gaussianRbfMatrix hSw hy

/-- `isotropicGaussianKernelMatrix σ_w y` is positive semidefinite for all `σ_w : ℝ`. -/
theorem posSemidef_isotropicGaussianKernelMatrix {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (isotropicGaussianKernelMatrix σ_w y).PosSemidef :=
  Matrix.posSemidef_isotropicGaussianMatrix σ_w y

/-- **Strict positive definiteness of Gaussian RBF kernel matrices (`\eqref{eq:RBF_kernel}`):**
whenever `σ_w ≠ 0` and `Function.Injective y`, `isotropicGaussianKernelMatrix σ_w y` is `PosDef`.
-/
theorem posDef_isotropicGaussianKernelMatrix {d n : ℕ} {σ_w : ℝ} (hσ : σ_w ≠ 0)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : Function.Injective y) :
    (isotropicGaussianKernelMatrix σ_w y).PosDef :=
  Matrix.posDef_isotropicGaussianMatrix hσ hy

end StrictPosDefGaussian

section MatrixBernsteinRFF
open scoped Matrix.Norms.L2Operator MatrixOrder

/-- **Tropp's Matrix Bernstein spectral-norm expectation bound (`\eqref{eq:Tropp-Bernstein1}`,
anisotropic):** for `0 < P`, `0 < n`, `Sw.PosSemidef`, and i.i.d. `(w_k, b_k)` with law
`N(0, Sw) × U[0, 2π)`,
`∫ ω, ‖rffKernelMatrix P (w ω) (b ω) y - gaussianRbfKernelMatrix Sw y‖ ∂μ ≤`
`2 * √(n * ‖gaussianRbfKernelMatrix Sw y‖ * log (2 * n) / P) + 4 * n * log (2 * n) / (3 * P)`. -/
theorem integral_l2_opNorm_rffKernelMatrix_sub_gaussianRbf_le {d n P : ℕ} (hP : 0 < P)
    (hn : 0 < n) {Sw : Matrix (Fin d) (Fin d) ℝ} (hSw : Sw.PosSemidef)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin P → ℝ}
    (h_ind : iIndepFun (fun k ω ↦ (w ω k, b ω k)) μ)
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, b ω k))
      ((multivariateGaussian 0 Sw).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖rffKernelMatrix P (w ω) (b ω) y - gaussianRbfKernelMatrix Sw y‖ ∂μ ≤
      2 * Real.sqrt (n * ‖gaussianRbfKernelMatrix Sw y‖ * Real.log (2 * n) / P) +
        4 * n * Real.log (2 * n) / (3 * P) :=
  Matrix.integral_l2_opNorm_cosRffKernelMatrix_sub_gaussianRbf_le hP hn hSw h_ind h_law y

/-- **Tropp's Matrix Bernstein spectral-norm expectation bound (`\eqref{eq:Tropp-Bernstein1}`):**
for `0 < P`, `0 < n`, `y : Fin n → EuclideanSpace ℝ (Fin d)`, and i.i.d. `(w_k, b_k)` with law
`N(0, σ_w^2 I_d) × U[0, 2π)`,
`∫ ω, ‖rffKernelMatrix P (w ω) (b ω) y - isotropicGaussianKernelMatrix σ_w y‖ ∂μ ≤`
`2 * √(n * ‖isotropicGaussianKernelMatrix σ_w y‖ * log (2 * n) / P) +`
`4 * n * log (2 * n) / (3 * P)`. -/
theorem integral_l2_opNorm_rffKernelMatrix_sub_isotropic_le {d n P : ℕ} (hP : 0 < P)
    (hn : 0 < n) (σ_w : ℝ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin P → ℝ}
    (h_ind : iIndepFun (fun k ω ↦ (w ω k, b ω k)) μ)
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, b ω k))
      ((multivariateGaussian 0 (σ_w ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖rffKernelMatrix P (w ω) (b ω) y - isotropicGaussianKernelMatrix σ_w y‖ ∂μ ≤
      2 * Real.sqrt (n * ‖isotropicGaussianKernelMatrix σ_w y‖ * Real.log (2 * n) / P) +
        4 * n * Real.log (2 * n) / (3 * P) :=
  Matrix.integral_l2_opNorm_cosRffKernelMatrix_sub_isotropic_le hP hn σ_w h_ind h_law y

/-- **Asymptotic vanishing of expected spectral kernel error (anisotropic):** as `P → ∞`,
`∫ ω, ‖rffKernelMatrix P (w P ω) (b P ω) y - gaussianRbfKernelMatrix Sw y‖ ∂(μ P) → 0`. -/
theorem tendsto_integral_l2_opNorm_rffKernelMatrix_sub_gaussianRbf {d n : ℕ}
    {Sw : Matrix (Fin d) (Fin d) ℝ} (hSw : Sw.PosSemidef)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) {Ω : ℕ → Type*}
    [∀ P, MeasurableSpace (Ω P)] {μ : ∀ P, Measure (Ω P)} [∀ P, IsProbabilityMeasure (μ P)]
    {w : ∀ P, Ω P → Fin P → EuclideanSpace ℝ (Fin d)} {b : ∀ P, Ω P → Fin P → ℝ}
    (h_ind : ∀ P, iIndepFun (fun k ω ↦ (w P ω k, b P ω k)) (μ P))
    (h_law : ∀ P (k : Fin P), HasLaw (fun ω ↦ (w P ω k, b P ω k))
      ((multivariateGaussian 0 Sw).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) (μ P)) :
    Tendsto (fun P ↦
      ∫ ω, ‖rffKernelMatrix P (w P ω) (b P ω) y - gaussianRbfKernelMatrix Sw y‖ ∂(μ P))
      atTop (𝓝 0) :=
  Matrix.tendsto_integral_l2_opNorm_cosRffKernelMatrix_sub_gaussianRbf hSw y h_ind h_law

/-- **Asymptotic vanishing of expected spectral kernel error:** as `P → ∞`,
`∫ ω, ‖rffKernelMatrix P (w P ω) (b P ω) y - isotropicGaussianKernelMatrix σ_w y‖ ∂(μ P) → 0`. -/
theorem tendsto_integral_l2_opNorm_rffKernelMatrix_sub_isotropic {d n : ℕ} (σ_w : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) {Ω : ℕ → Type*}
    [∀ P, MeasurableSpace (Ω P)] {μ : ∀ P, Measure (Ω P)} [∀ P, IsProbabilityMeasure (μ P)]
    {w : ∀ P, Ω P → Fin P → EuclideanSpace ℝ (Fin d)} {b : ∀ P, Ω P → Fin P → ℝ}
    (h_ind : ∀ P, iIndepFun (fun k ω ↦ (w P ω k, b P ω k)) (μ P))
    (h_law : ∀ P (k : Fin P), HasLaw (fun ω ↦ (w P ω k, b P ω k))
      ((multivariateGaussian 0 (σ_w ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) (μ P)) :
    Tendsto (fun P ↦
      ∫ ω, ‖rffKernelMatrix P (w P ω) (b P ω) y - isotropicGaussianKernelMatrix σ_w y‖ ∂(μ P))
      atTop (𝓝 0) :=
  Matrix.tendsto_integral_l2_opNorm_cosRffKernelMatrix_sub_isotropic σ_w y h_ind h_law

end MatrixBernsteinRFF

/-! ## Section 3: Multi-Scale Random Fourier Features (Section 4.2) -/

section MultiScaleRFF

/-- Continuous multi-Gaussian mixture kernel matrix
`(b - a)⁻¹ * ∫ σ in a..b, exp (-(1/2) * σ^2 * ‖y_i - y_j‖^2)`. -/
abbrev multiGaussianKernelMatrix {d n : ℕ} (a b : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.multiGaussianMatrix a b y

/-- Definitional formula for `Papers.arxiv_2601_14794.multiGaussianKernelMatrix`. -/
theorem multiGaussianKernelMatrix_def {d n : ℕ} (a b : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    multiGaussianKernelMatrix a b y = Matrix.of fun i j ↦
      (b - a)⁻¹ * ∫ σ in a..b, Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ‖y i - y j‖ ^ 2) :=
  Matrix.multiGaussianMatrix_def a b y

/-- Entrywise formula for `Papers.arxiv_2601_14794.multiGaussianKernelMatrix`. -/
@[grind =] theorem multiGaussianKernelMatrix_apply {d n : ℕ} (a b : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    multiGaussianKernelMatrix a b y i j =
      (b - a)⁻¹ * ∫ σ in a..b, Real.exp (-(1 / 2 : ℝ) * σ ^ 2 * ‖y i - y j‖ ^ 2) :=
  Matrix.multiGaussianMatrix_apply a b y i j

/-- `multiGaussianKernelMatrix a b y` is symmetric. -/
theorem isSymm_multiGaussianKernelMatrix {d n : ℕ} (a b : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : (multiGaussianKernelMatrix a b y).IsSymm :=
  Matrix.isSymm_multiGaussianMatrix a b y

/-- `multiGaussianKernelMatrix a b` is shift-invariant (`y ↦ fun i ↦ y i + c`). -/
theorem multiGaussianKernelMatrix_add_const {d n : ℕ} (a b : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    multiGaussianKernelMatrix a b (fun i ↦ y i + c) = multiGaussianKernelMatrix a b y :=
  Matrix.multiGaussianMatrix_add_const a b y c

/-- `multiGaussianKernelMatrix a b` depends continuously on the configuration `y`. -/
theorem continuous_multiGaussianKernelMatrix {d n : ℕ} (a b : ℝ) :
    Continuous (multiGaussianKernelMatrix a b :
      (Fin n → EuclideanSpace ℝ (Fin d)) → Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.continuous_multiGaussianMatrix a b

/-- **Positive semidefiniteness of the multi-Gaussian kernel matrix:**
`multiGaussianKernelMatrix a b y` is positive semidefinite for all `a b : ℝ` and `y`. -/
theorem posSemidef_multiGaussianKernelMatrix {d n : ℕ} (a b : ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : (multiGaussianKernelMatrix a b y).PosSemidef := by
  wlog hab : a ≤ b generalizing a b
  · have hswap : multiGaussianKernelMatrix a b y = multiGaussianKernelMatrix b a y := by
      ext i j; simp only [multiGaussianKernelMatrix_apply]
      rw [intervalIntegral.integral_symm, ← neg_sub a b, inv_neg, neg_mul_neg]
    rw [hswap]; exact this b a (le_of_not_ge hab)
  exact Matrix.posSemidef_multiGaussianMatrix hab y

/-- **Strict positive definiteness of the multi-Gaussian kernel matrix (`template.tex` L598):**
whenever `a < b` and `Function.Injective y`, `multiGaussianKernelMatrix a b y` is `PosDef`. -/
theorem posDef_multiGaussianKernelMatrix {d n : ℕ} {a b : ℝ} (hab : a < b)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hy : Function.Injective y) :
    (multiGaussianKernelMatrix a b y).PosDef :=
  Matrix.posDef_multiGaussianMatrix hab hy

/-- Real-valued marginal spectral density `p(w)` obtained by mixing `N(0, σ^2 I_d)` over
`σ ~ U[a, b)`. -/
abbrev multiScaleMarginalPDF (d : ℕ) (a b : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Matrix.multiScaleGaussianPDF d a b w

/-- Definitional formula for `Papers.arxiv_2601_14794.multiScaleMarginalPDF`. -/
theorem multiScaleMarginalPDF_def (d : ℕ) (a b : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    multiScaleMarginalPDF d a b w = (2 * Real.pi) ^ (-(d : ℝ) / 2) / (b - a) *
      ∫ σ in a..b, σ ^ (-(d : ℝ)) * Real.exp (-‖w‖ ^ 2 / (2 * σ ^ 2)) :=
  Matrix.multiScaleGaussianPDF_def d a b w

/-- Whenever `0 < a` and `a ≤ b`, `multiScaleMarginalPDF d a b w ≥ 0`. -/
theorem multiScaleMarginalPDF_nonneg (d : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ multiScaleMarginalPDF d a b w :=
  Matrix.multiScaleGaussianPDF_nonneg d ha hab w

/-- Whenever `0 < a` and `a ≤ b`, `multiScaleMarginalPDF d a b` is continuous. -/
theorem continuous_multiScaleMarginalPDF (d : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Continuous (multiScaleMarginalPDF d a b) :=
  Matrix.continuous_multiScaleGaussianPDF d ha hab

/-- Hierarchical multi-scale frequency measure on `EuclideanSpace ℝ (Fin d)`: sample
`σ ~ U[a, b)` and then `w ∣ σ ~ N(0, σ^2 I_d)`. -/
abbrev multiScaleHierMeasure (d : ℕ) (a b : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Matrix.multiScaleGaussianMeasure d a b

/-- Definitional formula for `Papers.arxiv_2601_14794.multiScaleHierMeasure`. -/
theorem multiScaleHierMeasure_def (d : ℕ) (a b : ℝ) :
    multiScaleHierMeasure d a b = (TauCeti.Probability.uniformMeasure a b).bind fun σ ↦
      ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1) :=
  Matrix.multiScaleGaussianMeasure_def d a b

/-- Whenever `a < b`, `multiScaleHierMeasure d a b` is a probability measure. -/
theorem isProbabilityMeasure_multiScaleHierMeasure (d : ℕ) {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (multiScaleHierMeasure d a b) :=
  Matrix.isProbabilityMeasure_multiScaleGaussianMeasure d hab

/-- **Marginal hierarchical density (`\eqref{eq:marginal}`):** for `0 < a < b`,
`multiScaleHierMeasure d a b` has Lebesgue density `ENNReal.ofReal ∘ multiScaleMarginalPDF d a b`.
-/
theorem multiScaleHierMeasure_eq_withDensity (d : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    multiScaleHierMeasure d a b =
      volume.withDensity (fun w ↦ ENNReal.ofReal (multiScaleMarginalPDF d a b w)) :=
  Matrix.multiScaleGaussianMeasure_eq_withDensity d ha hab

/-- **Marginal density normalization (`\eqref{eq:marginal}`):** for `0 < a < b`,
`∫ w, multiScaleMarginalPDF d a b w = 1`. -/
theorem integral_multiScaleMarginalPDF_eq_one (d : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ w : EuclideanSpace ℝ (Fin d), multiScaleMarginalPDF d a b w = 1 :=
  Matrix.integral_multiScaleGaussianPDF_eq_one d ha hab

/-- **Multi-scale unbiasedness (`\eqref{eq:mixedgaussians}`, `\eqref{eq:mixtures2}`,
entrywise).** -/
theorem integral_rffKernelMatrix_multiScale_eq_apply {d n P : ℕ} (hP : 0 < P)
    {a b : ℝ} (hab : a < b)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {bPhase : Ω → Fin P → ℝ}
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, bPhase ω k))
      ((multiScaleHierMeasure d a b).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    ∫ ω, rffKernelMatrix P (w ω) (bPhase ω) y i j ∂μ =
      multiGaussianKernelMatrix a b y i j :=
  Matrix.integral_cosRffKernelMatrix_multiScale_eq_apply hP hab h_law y i j

/-- **Multi-scale unbiasedness (`\eqref{eq:mixedgaussians}`, `\eqref{eq:mixtures2}`,
matrix form).** -/
theorem integral_rffKernelMatrix_multiScale_eq {d n P : ℕ} (hP : 0 < P) {a b : ℝ} (hab : a < b)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin P → EuclideanSpace ℝ (Fin d)} {bPhase : Ω → Fin P → ℝ}
    (h_law : ∀ k : Fin P, HasLaw (fun ω ↦ (w ω k, bPhase ω k))
      ((multiScaleHierMeasure d a b).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (open scoped Matrix.Norms.L2Operator in
      ∫ ω, rffKernelMatrix P (w ω) (bPhase ω) y ∂μ) = multiGaussianKernelMatrix a b y :=
  Matrix.integral_cosRffKernelMatrix_multiScale_eq hP hab h_law y

/-- Bochner integral representation of `multiGaussianKernelMatrix` against `multiScaleMarginalPDF`.
-/
theorem integral_cos_mul_multiScaleMarginalPDF {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    ∫ w : EuclideanSpace ℝ (Fin d), Real.cos ⟪w, y i - y j⟫_ℝ * multiScaleMarginalPDF d a b w =
      multiGaussianKernelMatrix a b y i j :=
  Matrix.integral_cos_mul_multiScaleGaussianPDF ha hab y i j

/-- Multi-scale Monte-Carlo kernel matrix `K_{Σ_w,Q} = (1 / Q) * ∑ q, K_{σ_q}`. -/
abbrev multiScaleSampleKernelMatrix {d n : ℕ} (Q L : ℕ)
    (w : Fin Q → Fin L → EuclideanSpace ℝ (Fin d)) (b : Fin Q → Fin L → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.multiScaleCosRffKernelMatrix Q L w b y

/-- Definitional formula for `Papers.arxiv_2601_14794.multiScaleSampleKernelMatrix`. -/
theorem multiScaleSampleKernelMatrix_def {d n : ℕ} (Q L : ℕ)
    (w : Fin Q → Fin L → EuclideanSpace ℝ (Fin d)) (b : Fin Q → Fin L → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    multiScaleSampleKernelMatrix Q L w b y =
      (Q : ℝ)⁻¹ • ∑ q : Fin Q, rffKernelMatrix L (w q) (b q) y :=
  Matrix.multiScaleCosRffKernelMatrix_def Q L w b y

/-- Entrywise double-sum formula (`\eqref{eq:double-sum}`). -/
theorem multiScaleSampleKernelMatrix_apply {d n : ℕ} (Q L : ℕ)
    (w : Fin Q → Fin L → EuclideanSpace ℝ (Fin d)) (b : Fin Q → Fin L → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    multiScaleSampleKernelMatrix Q L w b y i j =
      (Q : ℝ)⁻¹ * ∑ q : Fin Q, (L : ℝ)⁻¹ * ∑ l : Fin L,
        2 * Real.cos (⟪w q l, y i⟫_ℝ + b q l) * Real.cos (⟪w q l, y j⟫_ℝ + b q l) :=
  Matrix.multiScaleCosRffKernelMatrix_apply Q L w b y i j

/-- Expected multi-scale finite-Q kernel matrix `K_bar_{Σ_w,Q} = (1 / Q) * ∑ q, K_bar_{σ_q}`. -/
abbrev multiScaleExpectedKernelMatrix {d n Q : ℕ} (σ : Fin Q → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.multiScaleExpectedGaussianMatrix σ y

/-- Definitional formula for `Papers.arxiv_2601_14794.multiScaleExpectedKernelMatrix`. -/
theorem multiScaleExpectedKernelMatrix_def {d n Q : ℕ} (σ : Fin Q → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    multiScaleExpectedKernelMatrix σ y =
      (Q : ℝ)⁻¹ • ∑ q : Fin Q, isotropicGaussianKernelMatrix (σ q) y :=
  Matrix.multiScaleExpectedGaussianMatrix_def σ y

/-- Entrywise formula for `Papers.arxiv_2601_14794.multiScaleExpectedKernelMatrix`. -/
theorem multiScaleExpectedKernelMatrix_apply {d n Q : ℕ} (σ : Fin Q → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    multiScaleExpectedKernelMatrix σ y i j =
      (Q : ℝ)⁻¹ * ∑ q : Fin Q, Real.exp (-(1 / 2 : ℝ) * σ q ^ 2 * ‖y i - y j‖ ^ 2) :=
  Matrix.multiScaleExpectedGaussianMatrix_apply σ y i j

section MultiScaleBound
open scoped Matrix.Norms.L2Operator

/-- **Multi-scale Matrix Bernstein spectral-norm bound (`\eqref{eq:boundmultikernel}`):**
for `0 < Q`, `0 < L`, `P = Q * L`, `0 < n`, `∀ q, ‖isotropicGaussianKernelMatrix (σ q) y‖ ≤ c`,
and per-scale i.i.d. draws `(w q l, b q l) ~ N(0, (σ q)^2 I_d) × U[0, 2π)`, the expected
spectral error is bounded by
`2 * √(n * c * Q * log (2 * n) / P) + 4 * n * Q * log (2 * n) / (3 * P)`. -/
theorem integral_l2_opNorm_multiScale_sub_le {d n Q L P : ℕ} (hQ : 0 < Q) (hL : 0 < L)
    (hP : P = Q * L) (hn : 0 < n) {c : ℝ} (σ : Fin Q → ℝ)
    (y : Fin n → EuclideanSpace ℝ (Fin d))
    (hc : ∀ q : Fin Q, ‖isotropicGaussianKernelMatrix (σ q) y‖ ≤ c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin Q → Fin L → EuclideanSpace ℝ (Fin d)} {b : Ω → Fin Q → Fin L → ℝ}
    (h_ind : ∀ q : Fin Q, iIndepFun (fun l ω ↦ (w ω q l, b ω q l)) μ)
    (h_law : ∀ (q : Fin Q) (l : Fin L), HasLaw (fun ω ↦ (w ω q l, b ω q l))
      ((multivariateGaussian 0 ((σ q) ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) μ) :
    ∫ ω, ‖multiScaleSampleKernelMatrix Q L (w ω) (b ω) y -
        multiScaleExpectedKernelMatrix σ y‖ ∂μ ≤
      2 * Real.sqrt (n * c * Q * Real.log (2 * n) / P) +
        4 * n * Q * Real.log (2 * n) / (3 * P) :=
  Matrix.integral_l2_opNorm_multiScaleCosRff_sub_le hQ hL hP hn σ y hc h_ind h_law

/-- **Canonical `Measure.pi` instantiation witness for `\eqref{eq:boundmultikernel}`.** -/
theorem exists_multiScaleSampleKernelMatrix_pi_witness {d n Q L : ℕ} (hQ : 0 < Q) (hL : 0 < L)
    (hn : 0 < n) (σ : Fin Q → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    let ν : Fin Q → Measure (EuclideanSpace ℝ (Fin d) × ℝ) := fun q ↦
      (multivariateGaussian 0 ((σ q) ^ 2 • 1)).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))
    let Ω := Fin Q × Fin L → EuclideanSpace ℝ (Fin d) × ℝ
    let μ : Measure Ω := Measure.pi fun p ↦ ν p.1
    let w : Ω → Fin Q → Fin L → EuclideanSpace ℝ (Fin d) := fun ω q l ↦ (ω (q, l)).1
    let b : Ω → Fin Q → Fin L → ℝ := fun ω q l ↦ (ω (q, l)).2
    IsProbabilityMeasure μ ∧
      (∀ q : Fin Q, ‖isotropicGaussianKernelMatrix (σ q) y‖ ≤ (n : ℝ)) ∧
      ∫ ω, ‖multiScaleSampleKernelMatrix Q L (w ω) (b ω) y -
          multiScaleExpectedKernelMatrix σ y‖ ∂μ ≤
        2 * Real.sqrt (n * (n : ℝ) * Q * Real.log (2 * n) / (Q * L)) +
          4 * n * Q * Real.log (2 * n) / (3 * (Q * L)) :=
  Matrix.exists_multiScaleCosRff_pi_witness hQ hL hn σ y

end MultiScaleBound

end MultiScaleRFF

end Papers.arxiv_2601_14794
