module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henock Mwanza Lubukayi, Mechack Kabanga
   Ntolo, "Locally calibrated and mesh-free inference for spatial point distributions:
   closed-form null, contamination law, and detectability threshold", arXiv:2609.16497 (v1),
   https://arxiv.org/abs/2609.16497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions for Locally Calibrated Spatial Point Inference

This module defines the local Gaussian moment field, normalized covariance spectrum,
chi-squared truncation factor, bounded inter-scale contrast, second-order bias correction,
scale-equivariant candidate grid, and finite-sample leave-one-out estimators of
Lubukayi and Ntolo (`arXiv:2609.16497v1`, Sections 2–6).

## Main declarations

- `gaussianKernel`, `normGaussianKernel`, `truncatedGaussianKernel`: unnormalized, normalized,
  and `τ`-truncated isotropic Gaussian kernels on `EuclideanSpace ℝ (Fin d)`.
- `smoothedIntensity`, `localMean`, `localCov`, `localTrace`: kernel-smoothed intensity `L(x, σ)`,
  locally weighted mean `μ_σ(x)`, covariance matrix `Σ_σ(x)`, and total local variance `V_σ(x)`.
- `normalizedSpectrum`, `normalizedSpectrumInc`, `truncFactor`: dimensionless covariance
  eigenvalues `s_i(x, σ) = λ_i(Σ_σ(x)) / σ^2` and chi-squared truncation factor `C_d(τ)`.
- `interScaleContrast`, `csrNullContrast`: Fisher-`z`-type contrast `M(x; σ_S, σ_L)` and closed-form
  complete spatial randomness (CSR) null level `M_0 = tanh(log(σ_L / σ_S))`.
- `effectiveSampleSize`, `biasCorrection`, `correctedLogRatio`, `correctedContrast`: second-order
  delta-method bias correction `b_σ` and corrected contrast `M_corr`.
- `minKernelMass`, `candidateGrid`: small-sample reliability floor `max 15 (d + 2)` and 16-point
  geometric scale grid `S = r_ref * 2 ^ (-3 + 0.4 * j)`.
- `empWeight`, `empKernelMass`, `empMeanShift`, `empSecondMoment`, `empCov`, `looCov`,
  `dimCountAboveHalf`, `stableLocalDim`: finite-sample and leave-one-out estimators of
  Definition 6.5.

## Source correspondence

- Section 2 (`main.tex:84-164`): `gaussianKernel`, `normGaussianKernel`, `truncatedGaussianKernel`,
  `smoothedIntensity`, `localMean`, `localCov`, `localTrace`, `normalizedSpectrum`, `truncFactor`.
- Section 3 (`main.tex:168-191`): `interScaleContrast`, `csrNullContrast`.
- Section 4 (`main.tex:211-265`): `effectiveSampleSize`, `biasCorrection`, `correctedLogRatio`,
  `correctedContrast`.
- Section 5 (`main.tex:270-333`): `minKernelMass`, `candidateGrid`.
- Section 6, Definition 6.5 (`main.tex:417-434`): `empWeight`, `empKernelMass`, `empMeanShift`,
  `empSecondMoment`, `empCov`, `looCov`, `dimCountAboveHalf`, `stableLocalDim`.

## Formalization Notes

None in the definitions covered here.
-/

public section

noncomputable section

open Finset MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2609_16497

/-! ### 1. Gaussian Kernels and Local Moment Field (Section 2) -/

section MomentFieldDefs

variable {d : ℕ}

/-- Unnormalized isotropic Gaussian kernel `K_σ(u) = exp(-‖u‖^2 / (2 * σ^2))` on
`EuclideanSpace ℝ (Fin d)`. -/
def gaussianKernel (σ : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `gaussianKernel`. -/
lemma gaussianKernel_def (σ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ u = Real.exp (-‖u‖ ^ 2 / (2 * σ ^ 2)) := by
  unfold gaussianKernel; rfl

@[simp]
lemma gaussianKernel_zero (σ : ℝ) : gaussianKernel σ (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [gaussianKernel_def]

lemma gaussianKernel_pos (σ : ℝ) (u : EuclideanSpace ℝ (Fin d)) : 0 < gaussianKernel σ u := by
  rw [gaussianKernel_def]
  exact Real.exp_pos _

lemma gaussianKernel_le_one (σ : ℝ) (u : EuclideanSpace ℝ (Fin d)) : gaussianKernel σ u ≤ 1 := by
  rw [gaussianKernel_def, Real.exp_le_one_iff]
  have hnum : -‖u‖ ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
  have hden : 0 ≤ 2 * σ ^ 2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg hnum hden

@[simp]
lemma gaussianKernel_neg (σ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel σ (-u) = gaussianKernel σ u := by
  simp [gaussianKernel_def]

/-- Normalized `d`-dimensional isotropic Gaussian kernel
`(2 * π * σ^2)^(-d / 2) * exp(-‖u‖^2 / (2 * σ^2))`. -/
def normGaussianKernel (d : ℕ) (σ : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * gaussianKernel σ u

/-- Definitional unfolding of `normGaussianKernel`. -/
lemma normGaussianKernel_def (d : ℕ) (σ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    normGaussianKernel d σ u = (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * gaussianKernel σ u := by
  unfold normGaussianKernel; rfl

lemma normGaussianKernel_pos {σ : ℝ} (hσ : 0 < σ) (u : EuclideanSpace ℝ (Fin d)) :
    0 < normGaussianKernel d σ u := by
  rw [normGaussianKernel_def]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (gaussianKernel_pos σ u)

/-- `τ`-truncated isotropic Gaussian kernel `K_σ(u) * 1_{‖u‖ ≤ τ * σ}`. -/
def truncatedGaussianKernel (σ τ : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖u‖ ≤ τ * σ then gaussianKernel σ u else 0

/-- Definitional unfolding of `truncatedGaussianKernel`. -/
lemma truncatedGaussianKernel_def (σ τ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    truncatedGaussianKernel σ τ u = if ‖u‖ ≤ τ * σ then gaussianKernel σ u else 0 := by
  unfold truncatedGaussianKernel; rfl

lemma truncatedGaussianKernel_nonneg (σ τ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ truncatedGaussianKernel σ τ u := by
  rw [truncatedGaussianKernel_def]
  split_ifs
  · exact (gaussianKernel_pos σ u).le
  · exact le_rfl

lemma truncatedGaussianKernel_le_one (σ τ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    truncatedGaussianKernel σ τ u ≤ 1 := by
  rw [truncatedGaussianKernel_def]
  split_ifs
  · exact gaussianKernel_le_one σ u
  · exact zero_le_one

/-- Kernel-smoothed intensity `L_K(λ, x) = ∫ y, K(x - y) ∂λ(y)`. -/
def smoothedIntensity (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, K (x - y) ∂lam

/-- Definitional unfolding of `smoothedIntensity`. -/
lemma smoothedIntensity_def (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    smoothedIntensity K lam x = ∫ y, K (x - y) ∂lam := by
  unfold smoothedIntensity; rfl

/-- Locally weighted mean `μ_K(λ, x) = (L_K(λ, x))⁻¹ • ∫ y, K(x - y) • y ∂λ(y)`. -/
def localMean (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (smoothedIntensity K lam x)⁻¹ • ∫ y, K (x - y) • y ∂lam

/-- Definitional unfolding of `localMean`. -/
lemma localMean_def (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    localMean K lam x = (smoothedIntensity K lam x)⁻¹ • ∫ y, K (x - y) • y ∂lam := by
  unfold localMean; rfl

/-- Locally weighted covariance matrix
`(Σ_K(λ, x))_{ij} = (L_K(λ, x))⁻¹ * ∫ y, K(x - y) * (y_i - μ_i) * (y_j - μ_j) ∂λ(y)`. -/
def localCov (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  let μ := localMean K lam x
  Matrix.of fun i j ↦
    (smoothedIntensity K lam x)⁻¹ * ∫ y, K (x - y) * (y i - μ i) * (y j - μ j) ∂lam

/-- Definitional unfolding of `localCov`. -/
lemma localCov_def (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    localCov K lam x =
      let μ := localMean K lam x
      Matrix.of fun i j ↦
        (smoothedIntensity K lam x)⁻¹ * ∫ y, K (x - y) * (y i - μ i) * (y j - μ j) ∂lam := by
  unfold localCov; rfl

@[simp]
lemma localCov_apply (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    localCov K lam x i j =
      (smoothedIntensity K lam x)⁻¹ *
        ∫ y, K (x - y) * (y i - localMean K lam x i) * (y j - localMean K lam x j) ∂lam := by
  unfold localCov; rfl

/-- Total local variance `V_K(λ, x) = tr(Σ_K(λ, x))`. -/
def localTrace (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Matrix.trace (localCov K lam x)

/-- Definitional unfolding of `localTrace`. -/
lemma localTrace_def (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    localTrace K lam x = Matrix.trace (localCov K lam x) := by
  unfold localTrace; rfl

end MomentFieldDefs

/-! ### 2. Normalized Spectrum and Chi-Squared Truncation Factor (Section 2.2) -/

section SpectrumDefs

/-- Dimensionless normalized covariance eigenvalue `s_i(x, σ) = λ_i(Σ_σ(x)) / σ^2`. -/
def normalizedSpectrum {d : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.IsHermitian) (σ : ℝ) (i : Fin d) : ℝ :=
  hSigma.eigenvalues i / σ ^ 2

/-- Definitional unfolding of `normalizedSpectrum`. -/
lemma normalizedSpectrum_def {d : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.IsHermitian) (σ : ℝ) (i : Fin d) :
    normalizedSpectrum hSigma σ i = hSigma.eigenvalues i / σ ^ 2 := by
  unfold normalizedSpectrum; rfl

/-- Ascendingly ordered dimensionless normalized covariance eigenvalue
`s_{(k)}(x, σ) = λ_{(k)}(Σ_σ(x)) / σ^2`. -/
def normalizedSpectrumInc {d : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.IsHermitian) (σ : ℝ) (k : Fin (Fintype.card (Fin d))) : ℝ :=
  hSigma.eigenvaluesInc k / σ ^ 2

/-- Definitional unfolding of `normalizedSpectrumInc`. -/
lemma normalizedSpectrumInc_def {d : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.IsHermitian) (σ : ℝ) (k : Fin (Fintype.card (Fin d))) :
    normalizedSpectrumInc hSigma σ k = hSigma.eigenvaluesInc k / σ ^ 2 := by
  unfold normalizedSpectrumInc; rfl

/-- Chi-squared truncation correction factor
`C_d(τ) = P(χ^2_{d+2} ≤ τ^2) / P(χ^2_d ≤ τ^2)` (Equation (3)). -/
def truncFactor (d : ℕ) (τ : ℝ) : ℝ :=
  (TauCeti.Probability.chiSquaredMeasure (d + 2 : ℝ)).real (Set.Iic (τ ^ 2)) /
    (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).real (Set.Iic (τ ^ 2))

/-- Definitional unfolding of `truncFactor`. -/
lemma truncFactor_def (d : ℕ) (τ : ℝ) :
    truncFactor d τ =
      (TauCeti.Probability.chiSquaredMeasure (d + 2 : ℝ)).real (Set.Iic (τ ^ 2)) /
        (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).real (Set.Iic (τ ^ 2)) := by
  unfold truncFactor; rfl

/-- Truncation-corrected normalized covariance eigenvalue `s_i(x, σ) / C_d(τ)`
(Section 2.2, `main.tex:163`). -/
def correctedNormalizedSpectrum {d : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.IsHermitian) (σ τ : ℝ) (i : Fin d) : ℝ :=
  normalizedSpectrum hSigma σ i / truncFactor d τ

/-- Definitional unfolding of `correctedNormalizedSpectrum`. -/
lemma correctedNormalizedSpectrum_def {d : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.IsHermitian) (σ τ : ℝ) (i : Fin d) :
    correctedNormalizedSpectrum hSigma σ τ i =
      normalizedSpectrum hSigma σ i / truncFactor d τ := by
  unfold correctedNormalizedSpectrum; rfl

/-- Truncation-corrected ascendingly ordered normalized covariance eigenvalue
`s_{(k)}(x, σ) / C_d(τ)` (Section 2.2, `main.tex:163`; Appendix B, `main.tex:736-740`). -/
def correctedNormalizedSpectrumInc {d : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.IsHermitian) (σ τ : ℝ) (k : Fin (Fintype.card (Fin d))) : ℝ :=
  normalizedSpectrumInc hSigma σ k / truncFactor d τ

/-- Definitional unfolding of `correctedNormalizedSpectrumInc`. -/
lemma correctedNormalizedSpectrumInc_def {d : ℕ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.IsHermitian) (σ τ : ℝ) (k : Fin (Fintype.card (Fin d))) :
    correctedNormalizedSpectrumInc hSigma σ τ k =
      normalizedSpectrumInc hSigma σ k / truncFactor d τ := by
  unfold correctedNormalizedSpectrumInc; rfl

end SpectrumDefs

/-! ### 3. Bounded Inter-Scale Contrast and Bias Correction (Sections 3–4) -/

section ContrastDefs

/-- Bounded inter-scale contrast `M(x; σ_S, σ_L) = tanh((1/2) * log(V_L / V_S))` (Equation (4)). -/
def interScaleContrast (V_S V_L : ℝ) : ℝ :=
  Real.tanh ((1 / 2) * Real.log (V_L / V_S))

/-- Definitional unfolding of `interScaleContrast`. -/
lemma interScaleContrast_def (V_S V_L : ℝ) :
    interScaleContrast V_S V_L = Real.tanh ((1 / 2) * Real.log (V_L / V_S)) := by
  unfold interScaleContrast; rfl

/-- Exact CSR null level `M_0 = tanh(log(σ_L / σ_S))` (Equation (5)). -/
def csrNullContrast (σ_S σ_L : ℝ) : ℝ :=
  Real.tanh (Real.log (σ_L / σ_S))

/-- Definitional unfolding of `csrNullContrast`. -/
lemma csrNullContrast_def (σ_S σ_L : ℝ) :
    csrNullContrast σ_S σ_L = Real.tanh (Real.log (σ_L / σ_S)) := by
  unfold csrNullContrast; rfl

/-- Effective kernel sample size `N_eff = (∑_{j ∈ s} w_j)^2 / (∑_{j ∈ s} w_j^2)` (Equation (6)). -/
def effectiveSampleSize {ι : Type*} (s : Finset ι) (w : ι → ℝ) : ℝ :=
  (∑ j ∈ s, w j) ^ 2 / (∑ j ∈ s, w j ^ 2)

/-- Definitional unfolding of `effectiveSampleSize`. -/
lemma effectiveSampleSize_def {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    effectiveSampleSize s w = (∑ j ∈ s, w j) ^ 2 / (∑ j ∈ s, w j ^ 2) := by
  unfold effectiveSampleSize; rfl

/-- Second-order delta-method log-variance bias `b_σ = ((d + 2) / (8 * d)) * N_eff⁻¹`
(Equation (7)). -/
def biasCorrection (d : ℕ) (nEff : ℝ) : ℝ :=
  ((d : ℝ) + 2) / (8 * (d : ℝ)) * (1 / nEff)

/-- Definitional unfolding of `biasCorrection`. -/
lemma biasCorrection_def (d : ℕ) (nEff : ℝ) :
    biasCorrection d nEff = ((d : ℝ) + 2) / (8 * (d : ℝ)) * (1 / nEff) := by
  unfold biasCorrection; rfl

/-- Second-order bias-corrected log-variance ratio `Z_corr` (Equation (8)). -/
def correctedLogRatio (V_S V_L b_S b_L : ℝ) : ℝ :=
  (1 / 2) * Real.log (V_L / V_S) + (1 / 2) * (b_L - b_S)

/-- Definitional unfolding of `correctedLogRatio`. -/
lemma correctedLogRatio_def (V_S V_L b_S b_L : ℝ) :
    correctedLogRatio V_S V_L b_S b_L =
      (1 / 2) * Real.log (V_L / V_S) + (1 / 2) * (b_L - b_S) := by
  unfold correctedLogRatio; rfl

/-- Second-order bias-corrected inter-scale contrast `M_corr = tanh Z_corr` (Equation (9)). -/
def correctedContrast (V_S V_L b_S b_L : ℝ) : ℝ :=
  Real.tanh (correctedLogRatio V_S V_L b_S b_L)

/-- Definitional unfolding of `correctedContrast`. -/
lemma correctedContrast_def (V_S V_L b_S b_L : ℝ) :
    correctedContrast V_S V_L b_S b_L = Real.tanh (correctedLogRatio V_S V_L b_S b_L) := by
  unfold correctedContrast; rfl

end ContrastDefs

/-! ### 4. Scale-Equivariant Grid and Finite-Sample Estimators (Sections 5–6) -/

section EstimatorDefs

/-- Small-sample reliability floor `m_min = max 15 (d + 2)` (Section 5.2). -/
def minKernelMass (d : ℕ) : ℕ :=
  max 15 (d + 2)

/-- Definitional unfolding of `minKernelMass`. -/
lemma minKernelMass_def (d : ℕ) : minKernelMass d = max 15 (d + 2) := by
  unfold minKernelMass; rfl

/-- Scale-equivariant 16-point geometric candidate grid
`S_j = r_ref * 2 ^ (-3 + 0.4 * j)` for `j : Fin 16` (Section 5.1). -/
def candidateGrid (r_ref : ℝ) (j : Fin 16) : ℝ :=
  r_ref * (2 : ℝ) ^ (-(3 : ℝ) + (2 / 5 : ℝ) * (j : ℝ))

/-- Definitional unfolding of `candidateGrid`. -/
lemma candidateGrid_def (r_ref : ℝ) (j : Fin 16) :
    candidateGrid r_ref j = r_ref * (2 : ℝ) ^ (-(3 : ℝ) + (2 / 5 : ℝ) * (j : ℝ)) := by
  unfold candidateGrid; rfl

/-- Truncated Gaussian weight `w_j = exp(-‖X_j - x‖^2 / (2 * σ^2)) * 1_{‖X_j - x‖ ≤ τ * σ}`
(Appendix B). -/
def empWeight {d : ℕ} (σ τ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  truncatedGaussianKernel σ τ (y - x)

/-- Definitional unfolding of `empWeight`. -/
lemma empWeight_def {d : ℕ} (σ τ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    empWeight σ τ x y = truncatedGaussianKernel σ τ (y - x) := by
  unfold empWeight; rfl

/-- Empirical truncated kernel mass `W = ∑ j ∈ s, w_j` at query point `x` and scale `σ`. -/
def empKernelMass {d : ℕ} {ι : Type*} (s : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (σ τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j ∈ s, empWeight σ τ x (X j)

/-- Definitional unfolding of `empKernelMass`. -/
lemma empKernelMass_def {d : ℕ} {ι : Type*} (s : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (σ τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    empKernelMass s X σ τ x = ∑ j ∈ s, empWeight σ τ x (X j) := by
  unfold empKernelMass; rfl

/-- Empirical weighted displacement vector `b = ∑ j ∈ s, w_j • (X_j - x)` (Appendix B). -/
def empMeanShift {d : ℕ} {ι : Type*} (s : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (σ τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ s, empWeight σ τ x (X j) • (X j - x)

/-- Definitional unfolding of `empMeanShift`. -/
lemma empMeanShift_def {d : ℕ} {ι : Type*} (s : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (σ τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    empMeanShift s X σ τ x = ∑ j ∈ s, empWeight σ τ x (X j) • (X j - x) := by
  unfold empMeanShift; rfl

/-- Empirical uncentered second-moment matrix `Q = ∑ j ∈ s, w_j * (X_j - x) (X_j - x)^T`
(Appendix B). -/
def empSecondMoment {d : ℕ} {ι : Type*} (s : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (σ τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a c ↦
    ∑ j ∈ s, empWeight σ τ x (X j) * (X j a - x a) * (X j c - x c)

/-- Definitional unfolding of `empSecondMoment`. -/
lemma empSecondMoment_def {d : ℕ} {ι : Type*} (s : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (σ τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    empSecondMoment s X σ τ x =
      Matrix.of fun a c ↦
        ∑ j ∈ s, empWeight σ τ x (X j) * (X j a - x a) * (X j c - x c) := by
  unfold empSecondMoment; rfl

@[simp]
lemma empSecondMoment_apply {d : ℕ} {ι : Type*} (s : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (σ τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a c : Fin d) :
    empSecondMoment s X σ τ x a c =
      ∑ j ∈ s, empWeight σ τ x (X j) * (X j a - x a) * (X j c - x c) := by
  unfold empSecondMoment; rfl

/-- Empirical covariance matrix `Σ̂ = Q / W - (b b^T) / W^2` (Appendix B). -/
def empCov {d : ℕ} {ι : Type*} (s : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (σ τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  let W := empKernelMass s X σ τ x
  let b := empMeanShift s X σ τ x
  let Q := empSecondMoment s X σ τ x
  W⁻¹ • Q - (W ^ 2)⁻¹ • Matrix.of fun a c ↦ b a * b c

/-- Definitional unfolding of `empCov`. -/
lemma empCov_def {d : ℕ} {ι : Type*} (s : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (σ τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    empCov s X σ τ x =
      let W := empKernelMass s X σ τ x
      let b := empMeanShift s X σ τ x
      let Q := empSecondMoment s X σ τ x
      W⁻¹ • Q - (W ^ 2)⁻¹ • Matrix.of fun a c ↦ b a * b c := by
  unfold empCov; rfl

/-- Leave-one-out covariance at sample index `i` (Definition 6.5). -/
def looCov {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin d)) (σ τ : ℝ) (i : ι) : Matrix (Fin d) (Fin d) ℝ :=
  empCov (s.erase i) X σ τ (X i)

/-- Definitional unfolding of `looCov`. -/
lemma looCov_def {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin d)) (σ τ : ℝ) (i : ι) :
    looCov s X σ τ i = empCov (s.erase i) X σ τ (X i) := by
  unfold looCov; rfl

/-- Leave-one-out truncated kernel mass at sample index `i` (Definition 6.5(1)). -/
def looKernelMass {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin d)) (σ τ : ℝ) (i : ι) : ℝ :=
  empKernelMass (s.erase i) X σ τ (X i)

/-- Definitional unfolding of `looKernelMass`. -/
lemma looKernelMass_def {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin d)) (σ τ : ℝ) (i : ι) :
    looKernelMass s X σ τ i = empKernelMass (s.erase i) X σ τ (X i) := by
  unfold looKernelMass; rfl

/-- Leave-one-out total local variance `V_σ` at sample index `i` (Definition 6.5(1)). -/
def looTrace {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin d)) (σ τ : ℝ) (i : ι) : ℝ :=
  Matrix.trace (looCov s X σ τ i)

/-- Definitional unfolding of `looTrace`. -/
lemma looTrace_def {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin d)) (σ τ : ℝ) (i : ι) :
    looTrace s X σ τ i = Matrix.trace (looCov s X σ τ i) := by
  unfold looTrace; rfl

/-- Count of normalized eigenvalues strictly exceeding `1 / 2`:
`m(σ) = #{i | s_i(σ) > 1 / 2}` (Corollary 6.4 and Definition 6.5). -/
def dimCountAboveHalf {d : ℕ} (s : Fin d → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ (1 / 2 : ℝ) < s i).card

/-- Definitional unfolding of `dimCountAboveHalf`. -/
lemma dimCountAboveHalf_def {d : ℕ} (s : Fin d → ℝ) :
    dimCountAboveHalf s = (Finset.univ.filter fun i : Fin d ↦ (1 / 2 : ℝ) < s i).card := by
  unfold dimCountAboveHalf; rfl

/-- Predicate asserting that index `s` is the start of a consecutive valid pair of scales
`(s, s + 1)` with identical dimension counts `mHat`. -/
def IsStableScalePair {S : ℕ} (valid : Fin S → Prop) (mHat : Fin S → ℕ) (s : ℕ) : Prop :=
  ∃ hs : s + 1 < S,
    valid ⟨s, Nat.lt_of_succ_lt hs⟩ ∧ valid ⟨s + 1, hs⟩ ∧
      mHat ⟨s, Nat.lt_of_succ_lt hs⟩ = mHat ⟨s + 1, hs⟩

/-- Definitional unfolding of `IsStableScalePair`. -/
lemma isStableScalePair_def {S : ℕ} (valid : Fin S → Prop) (mHat : Fin S → ℕ) (s : ℕ) :
    IsStableScalePair valid mHat s ↔
      ∃ hs : s + 1 < S,
        valid ⟨s, Nat.lt_of_succ_lt hs⟩ ∧ valid ⟨s + 1, hs⟩ ∧
          mHat ⟨s, Nat.lt_of_succ_lt hs⟩ = mHat ⟨s + 1, hs⟩ := by
  unfold IsStableScalePair; rfl

/-- Scale-resolved local dimension estimator: reports `m_hat(σ_s)` at the smallest index `s`
with `s + 1 < S` such that `valid s`, `valid (s + 1)`, and `m_hat(σ_s) = m_hat(σ_{s+1})`,
defaulting to `0` if no consecutive stable valid pair exists (Definition 6.5(2)). -/
def stableLocalDim {S : ℕ} (valid : Fin S → Prop) (mHat : Fin S → ℕ) : ℕ :=
  by
    classical
    exact if h : ∃ s : ℕ, IsStableScalePair valid mHat s then
      let s₀ := Nat.find h
      have hs₀ : s₀ < S :=
        Nat.lt_of_succ_lt ((isStableScalePair_def valid mHat s₀).mp (Nat.find_spec h)).choose
      mHat ⟨s₀, hs₀⟩
    else
      0

/-- Definitional unfolding of `stableLocalDim`. -/
lemma stableLocalDim_def {S : ℕ} (valid : Fin S → Prop) (mHat : Fin S → ℕ) :
    stableLocalDim valid mHat =
      by
        classical
        exact if h : ∃ s : ℕ, IsStableScalePair valid mHat s then
          let s₀ := Nat.find h
          have hs₀ : s₀ < S :=
            Nat.lt_of_succ_lt ((isStableScalePair_def valid mHat s₀).mp (Nat.find_spec h)).choose
          mHat ⟨s₀, hs₀⟩
        else
          0 := by
  unfold stableLocalDim; rfl

end EstimatorDefs

end Papers.arxiv_2609_16497
