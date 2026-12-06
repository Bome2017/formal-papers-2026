module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Mekhontsev, "The aspect ratio of the
   Twin Dragon is 1/φ", arXiv:2604.05010, https://arxiv.org/abs/2604.05010
   (DOI: https://doi.org/10.5281/zenodo.19440753). Original paper copyright (c) 2026 Dmitry
   Mekhontsev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2604_05010.Defs
public import TauCeti.Probability.Moments.Covariance
import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Planar Covariance Matrices, Aspect Ratios, Digit Statistics, and Centering Conjugacy

This module develops second-order covariance shape invariants of Borel measures on $\mathbb{C}$,
digit statistics, and centering shift conjugacy for equal-contraction IFSs:
1. **Covariance matrices, aspect ratio, and rectangle benchmark**:
   `Papers.arxiv_2604_05010.complexCovMatrix`, `Papers.arxiv_2604_05010.covMaxEigenval`,
   `Papers.arxiv_2604_05010.covMinEigenval`, `Papers.arxiv_2604_05010.measureAspectRatio`, and
   `Papers.arxiv_2604_05010.uniformRectMeasure`.
2. **Digit statistics, anisotropy benchmarks, Cramer solvability, and centering**:
   `Papers.arxiv_2604_05010.digitMean`, `Papers.arxiv_2604_05010.centerDigits`,
   `Papers.arxiv_2604_05010.digitVariance`, `Papers.arxiv_2604_05010.algebraicVariance`,
   `Papers.arxiv_2604_05010.digitAnisotropy`, `Papers.arxiv_2604_05010.presRotAvg`,
   `Papers.arxiv_2604_05010.revRotAvg`, `Papers.arxiv_2604_05010.regularPolygonDigit`,
   `Papers.arxiv_2604_05010.conjLinear_eq_iff`, and
   `Papers.arxiv_2604_05010.ifsCenteringShift`.

## Main declarations

- `Papers.arxiv_2604_05010.complexCovMatrix`, `Papers.arxiv_2604_05010.covMaxEigenval`,
  `Papers.arxiv_2604_05010.covMinEigenval`, `Papers.arxiv_2604_05010.measureAspectRatio`,
  `Papers.arxiv_2604_05010.centeredRect`, `Papers.arxiv_2604_05010.uniformRectMeasure`:
  covariance matrix, eigenvalues, aspect ratio, and centered rectangle benchmark.
- `Papers.arxiv_2604_05010.digitMean`, `Papers.arxiv_2604_05010.centerDigits`,
  `Papers.arxiv_2604_05010.digitVariance`, `Papers.arxiv_2604_05010.algebraicVariance`,
  `Papers.arxiv_2604_05010.digitAnisotropy`, `Papers.arxiv_2604_05010.presRotAvg`,
  `Papers.arxiv_2604_05010.revRotAvg`, `Papers.arxiv_2604_05010.regularPolygonDigit`,
  `Papers.arxiv_2604_05010.shiftDigits`, `Papers.arxiv_2604_05010.ifsCenteringShift`: digit
  statistics, anisotropy benchmarks, and centering conjugation.

## Source correspondence

- Introduction: `Papers.arxiv_2604_05010.complexCovMatrix`,
  `Papers.arxiv_2604_05010.covMaxEigenval`, `Papers.arxiv_2604_05010.covMinEigenval`,
  `Papers.arxiv_2604_05010.measureAspectRatio`, `Papers.arxiv_2604_05010.centeredRect`,
  `Papers.arxiv_2604_05010.uniformRectMeasure`,
  `Papers.arxiv_2604_05010.measureAspectRatio_uniformRectMeasure`,
  `Papers.arxiv_2604_05010.measureAspectRatio_uniformRectMeasure_self`
- `sec:family`: `Papers.arxiv_2604_05010.digitMean`,
  `Papers.arxiv_2604_05010.centerDigits`, `Papers.arxiv_2604_05010.digitVariance`,
  `Papers.arxiv_2604_05010.algebraicVariance`, `Papers.arxiv_2604_05010.digitAnisotropy`,
  `Papers.arxiv_2604_05010.presRotAvg`, `Papers.arxiv_2604_05010.revRotAvg`,
  `Papers.arxiv_2604_05010.digitAnisotropy_eq_one_of_collinear`,
  `Papers.arxiv_2604_05010.digitAnisotropy_regularPolygonDigit`
- `rem:centering`: `Papers.arxiv_2604_05010.shiftDigits`,
  `Papers.arxiv_2604_05010.conj_sub_simIFS_add`,
  `Papers.arxiv_2604_05010.ifsCenteringShift`,
  `Papers.arxiv_2604_05010.existsUnique_shiftDigits_sum_eq_zero`,
  `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure_shiftDigits`,
  `Papers.arxiv_2604_05010.measureAspectRatio_ifsSelfSimilarMeasure_shiftDigits`,
  `Papers.arxiv_2604_05010.shiftDigits_ifsCenteringShift_eq_centerDigits`,
  `Papers.arxiv_2604_05010.shiftDigits_ifsCenteringShift_eq_centerDigits_of_false`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_05010

section CovarianceAndAspectRatio

open MeasureTheory ProbabilityTheory Matrix
open scoped Real

/-- The $2 \times 2$ real covariance matrix of a Borel measure $\mu$ on $\mathbb{C}$ under
`Complex.orthonormalBasisOneI.repr` ($z \mapsto (z.\mathrm{re}, z.\mathrm{im})$). -/
@[expose]
noncomputable def complexCovMatrix (μ : Measure ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.covMatrix (μ.map Complex.orthonormalBasisOneI.repr)

/-- Definitional unfolding of `Papers.arxiv_2604_05010.complexCovMatrix`. -/
lemma complexCovMatrix_def (μ : Measure ℂ) :
    complexCovMatrix μ = TauCeti.covMatrix (μ.map Complex.orthonormalBasisOneI.repr) := rfl

private lemma covariance_map_orthonormalBasisOneI (μ : Measure ℂ) (i j : Fin 2) :
    complexCovMatrix μ i j =
      cov[fun z : ℂ ↦ (Complex.orthonormalBasisOneI.repr z) i,
        fun z : ℂ ↦ (Complex.orthonormalBasisOneI.repr z) j; μ] := by
  have hemb :
      MeasurableEmbedding (Complex.orthonormalBasisOneI.repr : ℂ → EuclideanSpace ℝ (Fin 2)) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding
  rw [complexCovMatrix_def, TauCeti.covMatrix_apply, covariance, covariance, hemb.integral_map]
  congr 1 with z; rw [hemb.integral_map, hemb.integral_map]

/-- $(0, 0)$ entry $\mathrm{Cov}(\mathrm{Re}, \mathrm{Re})$ of
`Papers.arxiv_2604_05010.complexCovMatrix`. -/
@[simp, grind =] theorem complexCovMatrix_zero_zero (μ : Measure ℂ) :
    complexCovMatrix μ 0 0 = cov[Complex.re, Complex.re; μ] :=
  covariance_map_orthonormalBasisOneI μ 0 0
/-- $(0, 1)$ entry $\mathrm{Cov}(\mathrm{Re}, \mathrm{Im})$ of
`Papers.arxiv_2604_05010.complexCovMatrix`. -/
@[simp, grind =] theorem complexCovMatrix_zero_one (μ : Measure ℂ) :
    complexCovMatrix μ 0 1 = cov[Complex.re, Complex.im; μ] :=
  covariance_map_orthonormalBasisOneI μ 0 1
/-- $(1, 0)$ entry $\mathrm{Cov}(\mathrm{Re}, \mathrm{Im})$ of
`Papers.arxiv_2604_05010.complexCovMatrix`. -/
@[simp, grind =] theorem complexCovMatrix_one_zero (μ : Measure ℂ) :
    complexCovMatrix μ 1 0 = cov[Complex.re, Complex.im; μ] :=
  (covariance_map_orthonormalBasisOneI μ 1 0).trans (covariance_comm _ _)
/-- $(1, 1)$ entry $\mathrm{Cov}(\mathrm{Im}, \mathrm{Im})$ of
`Papers.arxiv_2604_05010.complexCovMatrix`. -/
@[simp, grind =] theorem complexCovMatrix_one_one (μ : Measure ℂ) :
    complexCovMatrix μ 1 1 = cov[Complex.im, Complex.im; μ] :=
  covariance_map_orthonormalBasisOneI μ 1 1

/-- `Papers.arxiv_2604_05010.complexCovMatrix μ` is symmetric (`IsSymm`). -/
theorem isSymm_complexCovMatrix (μ : Measure ℂ) : (complexCovMatrix μ).IsSymm :=
  Matrix.IsSymm.ext_iff.mpr fun i j ↦ TauCeti.covMatrix_apply_comm _ j i

/-- `Papers.arxiv_2604_05010.complexCovMatrix μ` is Hermitian (`IsHermitian`). -/
theorem isHermitian_complexCovMatrix (μ : Measure ℂ) : (complexCovMatrix μ).IsHermitian :=
  TauCeti.isHermitian_covMatrix _

/-- For a finite measure $\mu$ on $\mathbb{C}$ with finite second moment (`MemLp id 2 μ`),
`Papers.arxiv_2604_05010.complexCovMatrix μ` is positive semidefinite. -/
theorem posSemidef_complexCovMatrix (μ : Measure ℂ) [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) :
    (complexCovMatrix μ).PosSemidef := by
  let e := Complex.orthonormalBasisOneI.repr
  have _ : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  exact TauCeti.posSemidef_covMatrix (μ.map e) <|
    (memLp_map_measure_iff aestronglyMeasurable_id e.continuous.aemeasurable).mpr
      (e.toContinuousLinearMap.comp_memLp' hμ)

/-- The larger sorted eigenvalue $\lambda_{\max}$ of `Papers.arxiv_2604_05010.complexCovMatrix μ`.
-/
@[expose]
noncomputable def covMaxEigenval (μ : Measure ℂ) : ℝ :=
  (isHermitian_complexCovMatrix μ).eigenvalues₀ ⟨0, by simp⟩
/-- The smaller sorted eigenvalue $\lambda_{\min}$ of `Papers.arxiv_2604_05010.complexCovMatrix
μ`. -/
@[expose]
noncomputable def covMinEigenval (μ : Measure ℂ) : ℝ :=
  (isHermitian_complexCovMatrix μ).eigenvalues₀ ⟨1, by simp⟩
/-- Definitional unfolding of `Papers.arxiv_2604_05010.covMaxEigenval`. -/
lemma covMaxEigenval_def (μ : Measure ℂ) :
    covMaxEigenval μ = (isHermitian_complexCovMatrix μ).eigenvalues₀ ⟨0, by simp⟩ := rfl
/-- Definitional unfolding of `Papers.arxiv_2604_05010.covMinEigenval`. -/
lemma covMinEigenval_def (μ : Measure ℂ) :
    covMinEigenval μ = (isHermitian_complexCovMatrix μ).eigenvalues₀ ⟨1, by simp⟩ := rfl

/-- Ordering of sorted covariance eigenvalues: $\lambda_{\min}(\mu) \le \lambda_{\max}(\mu)$. -/
theorem covMinEigenval_le_covMaxEigenval (μ : Measure ℂ) :
    covMinEigenval μ ≤ covMaxEigenval μ :=
  (isHermitian_complexCovMatrix μ).eigenvalues₀_antitone (by simp : (⟨0, _⟩ : Fin _) ≤ ⟨1, _⟩)

/-- Nonnegativity of $\lambda_{\min}(\mu)$ for a finite measure with finite second moment. -/
theorem covMinEigenval_nonneg (μ : Measure ℂ) [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) :
    0 ≤ covMinEigenval μ := by
  have hpsd := posSemidef_complexCovMatrix μ hμ
  let σ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  have heq : covMinEigenval μ =
      (isHermitian_complexCovMatrix μ).eigenvalues (σ ⟨1, by simp⟩) := by
    simp [covMinEigenval_def, Matrix.IsHermitian.eigenvalues, σ]
  rw [heq]; exact hpsd.eigenvalues_nonneg _

/-- Nonnegativity of $\lambda_{\max}(\mu)$ for a finite measure with finite second moment. -/
theorem covMaxEigenval_nonneg (μ : Measure ℂ) [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) :
    0 ≤ covMaxEigenval μ :=
  (covMinEigenval_nonneg μ hμ).trans (covMinEigenval_le_covMaxEigenval μ)

/-- Trace identity $\lambda_{\min}(\mu) + \lambda_{\max}(\mu) = \mathrm{tr}(M)$. -/
theorem covMinEigenval_add_covMaxEigenval (μ : Measure ℂ) :
    covMinEigenval μ + covMaxEigenval μ = (complexCovMatrix μ).trace := by
  rw [(isHermitian_complexCovMatrix μ).trace_eq_sum_eigenvalues]
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm
  let e₂ := finCongr (Fintype.card_fin 2).symm
  have hsum : ∑ i : Fin 2, (isHermitian_complexCovMatrix μ).eigenvalues i =
      ∑ k : Fin 2, (isHermitian_complexCovMatrix μ).eigenvalues₀ (e₂ k) :=
    (Fintype.sum_equiv e _ _ fun _ ↦ rfl).trans ((Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl).symm)
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [hsum, Fin.sum_univ_two, show e₂ 0 = ⟨0, by simp⟩ from Fin.ext rfl,
    show e₂ 1 = ⟨1, by simp⟩ from Fin.ext rfl, ← covMaxEigenval_def, ← covMinEigenval_def, add_comm]

/-- Determinant identity $\lambda_{\min}(\mu)\,\lambda_{\max}(\mu) = \det(M)$. -/
theorem covMinEigenval_mul_covMaxEigenval (μ : Measure ℂ) :
    covMinEigenval μ * covMaxEigenval μ = (complexCovMatrix μ).det := by
  rw [(isHermitian_complexCovMatrix μ).det_eq_prod_eigenvalues]
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm
  let e₂ := finCongr (Fintype.card_fin 2).symm
  have hprod : ∏ i : Fin 2, (isHermitian_complexCovMatrix μ).eigenvalues i =
      ∏ k : Fin 2, (isHermitian_complexCovMatrix μ).eigenvalues₀ (e₂ k) :=
    (Fintype.prod_equiv e _ _ fun _ ↦ rfl).trans ((Fintype.prod_equiv e₂ _ _ fun _ ↦ rfl).symm)
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [hprod, Fin.prod_univ_two, show e₂ 0 = ⟨0, by simp⟩ from Fin.ext rfl,
    show e₂ 1 = ⟨1, by simp⟩ from Fin.ext rfl, ← covMaxEigenval_def, ← covMinEigenval_def, mul_comm]

private lemma covEigenval_sub_eq_sqrt (μ : Measure ℂ) :
    covMaxEigenval μ - covMinEigenval μ =
      √((complexCovMatrix μ 0 0 - complexCovMatrix μ 1 1) ^ 2 +
        4 * (complexCovMatrix μ 0 1) ^ 2) := by
  have htr := covMinEigenval_add_covMaxEigenval μ; rw [Matrix.trace_fin_two] at htr
  have hdet := covMinEigenval_mul_covMaxEigenval μ
  rw [Matrix.det_fin_two, complexCovMatrix_one_zero, ← complexCovMatrix_zero_one] at hdet
  have hsq : (covMaxEigenval μ - covMinEigenval μ) ^ 2 =
      (complexCovMatrix μ 0 0 - complexCovMatrix μ 1 1) ^ 2 +
        4 * (complexCovMatrix μ 0 1) ^ 2 := by
    linear_combination (covMinEigenval μ + covMaxEigenval μ + complexCovMatrix μ 0 0 +
      complexCovMatrix μ 1 1) * htr - 4 * hdet
  rw [← hsq, Real.sqrt_sq (sub_nonneg.mpr (covMinEigenval_le_covMaxEigenval μ))]

/-- Closed-form radical expression for `Papers.arxiv_2604_05010.covMaxEigenval μ`. -/
theorem covMaxEigenval_eq (μ : Measure ℂ) :
    covMaxEigenval μ = (complexCovMatrix μ 0 0 + complexCovMatrix μ 1 1 +
      √((complexCovMatrix μ 0 0 - complexCovMatrix μ 1 1) ^ 2 +
        4 * (complexCovMatrix μ 0 1) ^ 2)) / 2 := by
  have htr := covMinEigenval_add_covMaxEigenval μ; rw [Matrix.trace_fin_two] at htr
  linarith [covEigenval_sub_eq_sqrt μ]

/-- Closed-form radical expression for `Papers.arxiv_2604_05010.covMinEigenval μ`. -/
theorem covMinEigenval_eq (μ : Measure ℂ) :
    covMinEigenval μ = (complexCovMatrix μ 0 0 + complexCovMatrix μ 1 1 -
      √((complexCovMatrix μ 0 0 - complexCovMatrix μ 1 1) ^ 2 +
        4 * (complexCovMatrix μ 0 1) ^ 2)) / 2 := by
  have htr := covMinEigenval_add_covMaxEigenval μ; rw [Matrix.trace_fin_two] at htr
  linarith [covEigenval_sub_eq_sqrt μ]

/-- The geometric aspect ratio $\mathrm{AR}(\mu) = \sqrt{\lambda_{\min}(\mu)/\lambda_{\max}(\mu)}$
of a Borel measure $\mu$ on $\mathbb{C}$. -/
@[expose]
noncomputable def measureAspectRatio (μ : Measure ℂ) : ℝ :=
  √(covMinEigenval μ / covMaxEigenval μ)
/-- Definitional unfolding of `Papers.arxiv_2604_05010.measureAspectRatio`. -/
lemma measureAspectRatio_def (μ : Measure ℂ) :
    measureAspectRatio μ = √(covMinEigenval μ / covMaxEigenval μ) := rfl
/-- `Papers.arxiv_2604_05010.measureAspectRatio μ` is always nonnegative. -/
lemma measureAspectRatio_nonneg (μ : Measure ℂ) : 0 ≤ measureAspectRatio μ := Real.sqrt_nonneg _

/-- For a finite measure with finite second moment, `Papers.arxiv_2604_05010.measureAspectRatio μ
≤ 1`. -/
theorem measureAspectRatio_le_one (μ : Measure ℂ) [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) :
    measureAspectRatio μ ≤ 1 :=
  Real.sqrt_le_one.mpr (div_le_one_of_le₀ (covMinEigenval_le_covMaxEigenval μ)
    (covMaxEigenval_nonneg μ hμ))

/-- For a finite measure with finite second moment,
$(\mathrm{AR}(\mu))^2 = \lambda_{\min}(\mu) / \lambda_{\max}(\mu)$. -/
theorem sq_measureAspectRatio (μ : Measure ℂ) [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) :
    (measureAspectRatio μ) ^ 2 = covMinEigenval μ / covMaxEigenval μ :=
  Real.sq_sqrt (div_nonneg (covMinEigenval_nonneg μ hμ) (covMaxEigenval_nonneg μ hμ))

/-- Translation invariance of `Papers.arxiv_2604_05010.complexCovMatrix` for a probability measure
$\mu$ on
$\mathbb{C}$ with finite first moment (`Integrable id μ`). -/
theorem complexCovMatrix_map_sub (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (c : ℂ) :
    complexCovMatrix (μ.map (fun z : ℂ ↦ z - c)) = complexCovMatrix μ := by
  have hemb : MeasurableEmbedding (fun z : ℂ ↦ z - c) :=
    (Homeomorph.subRight c).measurableEmbedding
  have hre := Complex.reCLM.integrable_comp hμ
  have him := Complex.imCLM.integrable_comp hμ
  have hcov : ∀ X Y : ℂ → ℝ,
      cov[X, Y; μ.map (fun z ↦ z - c)] = cov[fun z ↦ X (z - c), fun z ↦ Y (z - c); μ] :=
    fun X Y ↦ by simp only [covariance, hemb.integral_map]
  have h00 :
      cov[Complex.re, Complex.re; μ.map (fun z ↦ z - c)] = cov[Complex.re, Complex.re; μ] := by
    rw [hcov]; simpa [sub_eq_add_neg] using
      (covariance_add_const_left hre (-c.re)).trans (covariance_add_const_right hre (-c.re))
  have h01 :
      cov[Complex.re, Complex.im; μ.map (fun z ↦ z - c)] = cov[Complex.re, Complex.im; μ] := by
    rw [hcov]; simpa [sub_eq_add_neg] using
      (covariance_add_const_left hre (-c.re)).trans (covariance_add_const_right him (-c.im))
  have h11 :
      cov[Complex.im, Complex.im; μ.map (fun z ↦ z - c)] = cov[Complex.im, Complex.im; μ] := by
    rw [hcov]; simpa [sub_eq_add_neg] using
      (covariance_add_const_left him (-c.im)).trans (covariance_add_const_right him (-c.im))
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h11]

/-- Translation invariance of `Papers.arxiv_2604_05010.measureAspectRatio` for a probability
measure $\mu$ on
$\mathbb{C}$ with finite first moment. -/
theorem measureAspectRatio_map_sub (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (c : ℂ) :
    measureAspectRatio (μ.map (fun z : ℂ ↦ z - c)) = measureAspectRatio μ := by
  simp only [measureAspectRatio_def, covMinEigenval_eq, covMaxEigenval_eq,
    complexCovMatrix_map_sub μ hμ c]

/-- The axis-aligned centered rectangle $[-p/2, p/2] \times_{\mathbb{C}} [-q/2, q/2] \subseteq
\mathbb{C}$. -/
@[expose]
noncomputable def centeredRect (p q : ℝ) : Set ℂ :=
  Set.Icc (-p / 2) (p / 2) ×ℂ Set.Icc (-q / 2) (q / 2)
/-- Definitional unfolding of `Papers.arxiv_2604_05010.centeredRect`. -/
lemma centeredRect_def (p q : ℝ) :
    centeredRect p q = Set.Icc (-p / 2) (p / 2) ×ℂ Set.Icc (-q / 2) (q / 2) := rfl

/-- The normalized uniform Lebesgue measure on `Papers.arxiv_2604_05010.centeredRect p q`. -/
@[expose]
noncomputable def uniformRectMeasure (p q : ℝ) : Measure ℂ :=
  (volume (centeredRect p q))⁻¹ • volume.restrict (centeredRect p q)
/-- Definitional unfolding of `Papers.arxiv_2604_05010.uniformRectMeasure`. -/
lemma uniformRectMeasure_def (p q : ℝ) :
    uniformRectMeasure p q = (volume (centeredRect p q))⁻¹ • volume.restrict (centeredRect p q) :=
  rfl
private lemma centeredRect_eq_preimage (p q : ℝ) :
    centeredRect p q = Complex.measurableEquivRealProd ⁻¹'
      (Set.Icc (-p / 2) (p / 2) ×ˢ Set.Icc (-q / 2) (q / 2)) := rfl

private lemma volume_centeredRect {p : ℝ} (hp : 0 ≤ p) (q : ℝ) :
    volume (centeredRect p q) = ENNReal.ofReal (p * q) := by
  rw [centeredRect_eq_preimage,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    show p / 2 - -p / 2 = p by ring, show q / 2 - -q / 2 = q by ring, ENNReal.ofReal_mul hp]

/-- When $p > 0$ and $q > 0$, `Papers.arxiv_2604_05010.uniformRectMeasure p q` is a probability
measure. -/
theorem isProbabilityMeasure_uniformRectMeasure {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IsProbabilityMeasure (uniformRectMeasure p q) := by
  refine ⟨?_⟩
  rw [uniformRectMeasure_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    volume_centeredRect hp.le q]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (mul_pos hp hq)).ne' ENNReal.ofReal_ne_top

/-- When $p > 0$ and $q > 0$, `Papers.arxiv_2604_05010.uniformRectMeasure p q` has finite second
moment. -/
theorem memLp_id_uniformRectMeasure {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    MemLp id 2 (uniformRectMeasure p q) := by
  have _ := isProbabilityMeasure_uniformRectMeasure hp hq
  have hclosed : IsClosed (centeredRect p q) := isClosed_Icc.reProdIm isClosed_Icc
  have hcomp : IsCompact (centeredRect p q) :=
    Metric.isCompact_of_isClosed_isBounded hclosed
      ((Metric.isBounded_Icc _ _).reProdIm (Metric.isBounded_Icc _ _))
  obtain ⟨C, hC⟩ := (hcomp.image continuous_norm).bddAbove
  have hae : ∀ᵐ z ∂uniformRectMeasure p q, z ∈ centeredRect p q := by
    rw [ae_iff]; change uniformRectMeasure p q (centeredRect p q)ᶜ = 0
    rw [uniformRectMeasure_def, smul_apply, Measure.restrict_apply hclosed.measurableSet.compl,
      Set.compl_inter_self, measure_empty, smul_zero]
  exact MemLp.of_bound aestronglyMeasurable_id C (hae.mono fun z hz ↦ hC ⟨z, hz, rfl⟩)

private lemma setIntegral_Icc_const_half {L : ℝ} (hL : 0 < L) :
    ∫ _ in Set.Icc (-L / 2) (L / 2), (1 : ℝ) = L := by
  rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, mul_one]
  ring

private lemma setIntegral_Icc_id_half {L : ℝ} (hL : 0 < L) :
    ∫ x in Set.Icc (-L / 2) (L / 2), x = 0 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2), integral_id]
  ring

private lemma setIntegral_Icc_sq_half {L : ℝ} (hL : 0 < L) :
    ∫ x in Set.Icc (-L / 2) (L / 2), x ^ 2 = L * (L ^ 2 / 12) := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2), integral_pow]
  ring

private lemma integral_uniformRectMeasure_mul {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (f g : ℝ → ℝ) :
    ∫ z, f z.re * g z.im ∂uniformRectMeasure p q =
      (p * q)⁻¹ * (∫ x in Set.Icc (-p / 2) (p / 2), f x) *
        ∫ y in Set.Icc (-q / 2) (q / 2), g y := by
  let R := Set.Icc (-p / 2) (p / 2) ×ˢ Set.Icc (-q / 2) (q / 2)
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  rw [uniformRectMeasure_def, integral_smul_measure, volume_centeredRect hp.le q,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (mul_pos hp hq).le, smul_eq_mul, mul_assoc]
  congr 1
  have hmap_rest :
      (volume.restrict (centeredRect p q)).map Complex.measurableEquivRealProd =
        (volume : Measure (ℝ × ℝ)).restrict R := by
    ext A hA
    rw [Measure.map_apply Complex.measurableEquivRealProd.measurable hA,
      Measure.restrict_apply (Complex.measurableEquivRealProd.measurable hA),
      centeredRect_eq_preimage, ← Set.preimage_inter,
      Complex.volume_preserving_equiv_real_prod.measure_preimage (hA.inter hR).nullMeasurableSet,
      Measure.restrict_apply hA]
  have heq :
      ∫ z, f (Complex.measurableEquivRealProd z).1 * g (Complex.measurableEquivRealProd z).2
          ∂volume.restrict (centeredRect p q) =
        ∫ w in R, f w.1 * g w.2 := by
    rw [← hmap_rest, Complex.measurableEquivRealProd.measurableEmbedding.integral_map]
  simpa only [Complex.measurableEquivRealProd_apply] using heq.trans <| by
    rw [Measure.volume_eq_prod, setIntegral_prod_mul]

/-- Covariance matrix of the uniform measure on `Papers.arxiv_2604_05010.centeredRect p q` ($p, q
> 0$):
$\mathrm{diag}(p^2/12, q^2/12)$. -/
theorem complexCovMatrix_uniformRectMeasure {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    complexCovMatrix (uniformRectMeasure p q) =
      Matrix.of ![![p ^ 2 / 12, 0], ![0, q ^ 2 / 12]] := by
  have _ := isProbabilityMeasure_uniformRectMeasure hp hq
  have hmem := memLp_id_uniformRectMeasure hp hq
  have hre_lp : MemLp Complex.re 2 (uniformRectMeasure p q) := Complex.reCLM.comp_memLp' hmem
  have him_lp : MemLp Complex.im 2 (uniformRectMeasure p q) := Complex.imCLM.comp_memLp' hmem
  have hmean_re : ∫ z, z.re ∂uniformRectMeasure p q = 0 := by
    simpa [setIntegral_Icc_id_half hp] using
      integral_uniformRectMeasure_mul hp hq (fun x ↦ x) (fun _ ↦ 1)
  have hmean_im : ∫ z, z.im ∂uniformRectMeasure p q = 0 := by
    simpa [setIntegral_Icc_id_half hq] using
      integral_uniformRectMeasure_mul hp hq (fun _ ↦ 1) (fun y ↦ y)
  have hp0 := hp.ne'; have hq0 := hq.ne'
  have hvar_re : cov[Complex.re, Complex.re; uniformRectMeasure p q] = p ^ 2 / 12 := by
    rw [covariance_eq_sub hre_lp hre_lp, hmean_re, mul_zero, sub_zero,
      show (∫ x, (Complex.re * Complex.re) x ∂uniformRectMeasure p q) =
        ∫ z, (z.re ^ 2) * (1 : ℝ) ∂uniformRectMeasure p q by
        congr 1 with z; dsimp [Pi.mul_apply]; ring,
      integral_uniformRectMeasure_mul hp hq (fun x ↦ x ^ 2) (fun _ ↦ 1),
      setIntegral_Icc_sq_half hp, setIntegral_Icc_const_half hq]
    field_simp
  have hvar_im : cov[Complex.im, Complex.im; uniformRectMeasure p q] = q ^ 2 / 12 := by
    rw [covariance_eq_sub him_lp him_lp, hmean_im, mul_zero, sub_zero,
      show (∫ x, (Complex.im * Complex.im) x ∂uniformRectMeasure p q) =
        ∫ z, (1 : ℝ) * (z.im ^ 2) ∂uniformRectMeasure p q by
        congr 1 with z; dsimp [Pi.mul_apply]; ring,
      integral_uniformRectMeasure_mul hp hq (fun _ ↦ 1) (fun y ↦ y ^ 2),
      setIntegral_Icc_const_half hp, setIntegral_Icc_sq_half hq]
    field_simp
  have hcov_re_im : cov[Complex.re, Complex.im; uniformRectMeasure p q] = 0 := by
    rw [covariance_eq_sub hre_lp him_lp, hmean_re, zero_mul, sub_zero,
      show (∫ x, (Complex.re * Complex.im) x ∂uniformRectMeasure p q) =
        ∫ z, z.re * z.im ∂uniformRectMeasure p q from rfl,
      integral_uniformRectMeasure_mul hp hq (fun x ↦ x) (fun y ↦ y)]
    simp [setIntegral_Icc_id_half hp]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hvar_re, hvar_im, hcov_re_im]

/-- Smaller covariance eigenvalue $p^2/12$ of `Papers.arxiv_2604_05010.uniformRectMeasure p q` ($0
< p \le q$). -/
theorem covMinEigenval_uniformRectMeasure {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    covMinEigenval (uniformRectMeasure p q) = p ^ 2 / 12 := by
  have hq : 0 < q := hp.trans_le hpq
  have hpq2 : p ^ 2 / 12 ≤ q ^ 2 / 12 := by nlinarith
  rw [covMinEigenval_eq, complexCovMatrix_uniformRectMeasure hp hq]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (p ^ 2 / 12 - q ^ 2 / 12) ^ 2 + 4 * (0 : ℝ) ^ 2 = (q ^ 2 / 12 - p ^ 2 / 12) ^ 2 by
      ring, Real.sqrt_sq (by linarith)]
  ring

/-- Larger covariance eigenvalue $q^2/12$ of `Papers.arxiv_2604_05010.uniformRectMeasure p q` ($0
< p \le q$). -/
theorem covMaxEigenval_uniformRectMeasure {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    covMaxEigenval (uniformRectMeasure p q) = q ^ 2 / 12 := by
  have hq : 0 < q := hp.trans_le hpq
  have hpq2 : p ^ 2 / 12 ≤ q ^ 2 / 12 := by nlinarith
  rw [covMaxEigenval_eq, complexCovMatrix_uniformRectMeasure hp hq]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (p ^ 2 / 12 - q ^ 2 / 12) ^ 2 + 4 * (0 : ℝ) ^ 2 = (q ^ 2 / 12 - p ^ 2 / 12) ^ 2 by
      ring, Real.sqrt_sq (by linarith)]
  ring

/-- Benchmark: the geometric aspect ratio of the uniform measure on a $p \times q$ rectangle
($0 < p \le q$) equals $p / q$. -/
theorem measureAspectRatio_uniformRectMeasure {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    measureAspectRatio (uniformRectMeasure p q) = p / q := by
  have hq : 0 < q := hp.trans_le hpq
  rw [measureAspectRatio_def, covMinEigenval_uniformRectMeasure hp hpq,
    covMaxEigenval_uniformRectMeasure hp hpq,
    show (p ^ 2 / 12) / (q ^ 2 / 12) = (p / q) ^ 2 by field_simp,
    Real.sqrt_sq (div_nonneg hp.le hq.le)]

/-- Benchmark: the geometric aspect ratio of the uniform measure on a $p \times p$ square ($p > 0$)
equals $1$. -/
theorem measureAspectRatio_uniformRectMeasure_self {p : ℝ} (hp : 0 < p) :
    measureAspectRatio (uniformRectMeasure p p) = 1 := by
  rw [measureAspectRatio_uniformRectMeasure hp le_rfl, div_self hp.ne']

end CovarianceAndAspectRatio

section DigitStatisticsAndCentering

open MeasureTheory ProbabilityTheory
open scoped Real

variable {ι : Type*}

/-- Arithmetic mean $\bar{d} = |\iota|^{-1} \sum_{k \in \iota} d_k$ of a finite digit family. -/
@[expose]
noncomputable def digitMean [Fintype ι] (d : ι → ℂ) : ℂ :=
  (∑ k : ι, d k) / (Fintype.card ι : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2604_05010.digitMean`. -/
lemma digitMean_def [Fintype ι] (d : ι → ℂ) :
    digitMean d = (∑ k : ι, d k) / (Fintype.card ι : ℂ) := rfl

/-- Centered digits $k \mapsto d_k - \bar{d}$ obtained by subtracting
`Papers.arxiv_2604_05010.digitMean`. -/
@[expose]
noncomputable def centerDigits [Fintype ι] (d : ι → ℂ) : ι → ℂ := fun k ↦ d k - digitMean d
/-- Definitional unfolding of `Papers.arxiv_2604_05010.centerDigits`. -/
lemma centerDigits_def [Fintype ι] (d : ι → ℂ) : centerDigits d = fun k ↦ d k - digitMean d := rfl
/-- Pointwise evaluation of `Papers.arxiv_2604_05010.centerDigits`. -/
@[simp, grind =] lemma centerDigits_apply [Fintype ι] (d : ι → ℂ) (k : ι) :
    centerDigits d k = d k - digitMean d := rfl

/-- Centered digits sum to zero when $\iota$ is nonempty. -/
theorem sum_centerDigits_eq_zero [Fintype ι] [Nonempty ι] (d : ι → ℂ) :
    ∑ k : ι, centerDigits d k = 0 := by
  simp only [centerDigits_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, digitMean_def]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]

/-- Digit variance $\sigma^2 = |\iota|^{-1} \sum_{k \in \iota} \|t_k\|^2$. -/
@[expose]
noncomputable def digitVariance [Fintype ι] (t : ι → ℂ) : ℝ :=
  (∑ k : ι, ‖t k‖ ^ 2) / (Fintype.card ι : ℝ)
/-- Definitional unfolding of `Papers.arxiv_2604_05010.digitVariance`. -/
lemma digitVariance_def [Fintype ι] (t : ι → ℂ) :
    digitVariance t = (∑ k : ι, ‖t k‖ ^ 2) / (Fintype.card ι : ℝ) := rfl
/-- `Papers.arxiv_2604_05010.digitVariance t` is nonnegative. -/
lemma digitVariance_nonneg [Fintype ι] (t : ι → ℂ) : 0 ≤ digitVariance t :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Over a nonempty finite index type, `0 < digitVariance t` iff some digit $t_k$ is nonzero. -/
theorem digitVariance_pos_iff [Fintype ι] [Nonempty ι] {t : ι → ℂ} :
    0 < digitVariance t ↔ ∃ k : ι, t k ≠ 0 := by
  rw [digitVariance_def, div_pos_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)]
  refine ⟨fun hpos ↦ ?_, fun ⟨k₀, hk₀⟩ ↦
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, by positivity⟩⟩
  by_contra! hall; simp [hall] at hpos

/-- Algebraic variance $\tau = |\iota|^{-1} \sum_{k \in \iota} t_k^2 \in \mathbb{C}$. -/
@[expose]
noncomputable def algebraicVariance [Fintype ι] (t : ι → ℂ) : ℂ :=
  (∑ k : ι, (t k) ^ 2) / (Fintype.card ι : ℂ)
/-- Definitional unfolding of `Papers.arxiv_2604_05010.algebraicVariance`. -/
lemma algebraicVariance_def [Fintype ι] (t : ι → ℂ) :
    algebraicVariance t = (∑ k : ι, (t k) ^ 2) / (Fintype.card ι : ℂ) := rfl

/-- Triangle-inequality bound $\|\tau\| \le \sigma^2$. -/
theorem norm_algebraicVariance_le_digitVariance [Fintype ι] (t : ι → ℂ) :
    ‖algebraicVariance t‖ ≤ digitVariance t := by
  rw [algebraicVariance_def, digitVariance_def, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ norm_pow (t k) 2))
    (Nat.cast_nonneg _)

/-- Digit anisotropy $\kappa = \|\tau\| / \sigma^2 \in [0, 1]$. -/
@[expose]
noncomputable def digitAnisotropy [Fintype ι] (t : ι → ℂ) : ℝ :=
  ‖algebraicVariance t‖ / digitVariance t
/-- Definitional unfolding of `Papers.arxiv_2604_05010.digitAnisotropy`. -/
lemma digitAnisotropy_def [Fintype ι] (t : ι → ℂ) :
    digitAnisotropy t = ‖algebraicVariance t‖ / digitVariance t := rfl

/-- Unnormalized ratio expression $\kappa = \|\sum_k t_k^2\| / \sum_k \|t_k\|^2$. -/
theorem digitAnisotropy_eq_div_sum [Fintype ι] [Nonempty ι] (t : ι → ℂ) :
    digitAnisotropy t = (‖∑ k : ι, (t k) ^ 2‖) / ∑ k : ι, ‖t k‖ ^ 2 := by
  rw [digitAnisotropy_def, algebraicVariance_def, digitVariance_def, norm_div,
    Complex.norm_natCast, div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Nonnegativity of `Papers.arxiv_2604_05010.digitAnisotropy`. -/
lemma digitAnisotropy_nonneg [Fintype ι] (t : ι → ℂ) : 0 ≤ digitAnisotropy t :=
  div_nonneg (norm_nonneg _) (digitVariance_nonneg t)
/-- Upper bound `Papers.arxiv_2604_05010.digitAnisotropy t ≤ 1`. -/
lemma digitAnisotropy_le_one [Fintype ι] (t : ι → ℂ) : digitAnisotropy t ≤ 1 :=
  div_le_one_of_le₀ (norm_algebraicVariance_le_digitVariance t) (digitVariance_nonneg t)
/-- `Papers.arxiv_2604_05010.digitAnisotropy t` lies in $[0, 1]$. -/
theorem digitAnisotropy_mem_Icc [Fintype ι] (t : ι → ℂ) :
    digitAnisotropy t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨digitAnisotropy_nonneg t, digitAnisotropy_le_one t⟩

/-- Collinear digits $t_k = c\, r_k$ ($c \in S^1$, $r_k \in \mathbb{R}$, not all zero) satisfy
`Papers.arxiv_2604_05010.digitAnisotropy = 1`. -/
theorem digitAnisotropy_eq_one_of_collinear [Fintype ι] [Nonempty ι] {c : ℂ} (hc : ‖c‖ = 1)
    {r : ι → ℝ} (hr : ∃ k : ι, r k ≠ 0) :
    digitAnisotropy (fun k : ι ↦ c * (r k : ℂ)) = 1 := by
  rw [digitAnisotropy_eq_div_sum]
  rcases hr with ⟨k₀, hk₀⟩
  have hsum_pos : 0 < ∑ k : ι, r k ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
  have hnum : (∑ k : ι, (c * (r k : ℂ)) ^ 2) = c ^ 2 * ((∑ k : ι, r k ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.ofReal_pow]; ring
  have hden : (∑ k : ι, ‖c * (r k : ℂ)‖ ^ 2) = ∑ k : ι, r k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [norm_mul, hc, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnum, hden, norm_mul, norm_pow, hc, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hsum_pos, div_self hsum_pos.ne']

/-- The $k$-th vertex $\exp(2\pi i k / N)$ of a regular $N$-gon on the unit circle. -/
@[expose]
noncomputable def regularPolygonDigit (N : ℕ) (k : Fin N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
/-- Definitional unfolding of `Papers.arxiv_2604_05010.regularPolygonDigit`. -/
lemma regularPolygonDigit_def (N : ℕ) (k : Fin N) :
    regularPolygonDigit N k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := rfl

private lemma exp_two_pi_mul_div_ne_one (N m : ℕ) (hm0 : 0 < m) (hmN : m < N) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) ≠ 1 := by
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpiI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmul : (m : ℂ) = (n : ℂ) * (N : ℂ) := by
    apply mul_left_cancel₀ hpiI
    calc 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
        = (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (N : ℂ)) * (N : ℂ) :=
          (div_mul_cancel₀ _ hN0).symm
      _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := by rw [hn]
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (N : ℂ)) := by ring
  have hint : (m : ℤ) = n * (N : ℤ) := by exact_mod_cast hmul
  rcases le_or_gt n 0 with hn0 | hn1
  · have : (m : ℤ) ≤ 0 := by nlinarith
    omega
  · have : (N : ℤ) ≤ m := by nlinarith
    omega

private lemma sum_exp_two_pi_mul_div (N m : ℕ) (hm0 : 0 < m) (hmN : m < N) :
    ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (N : ℂ)) = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hζ_ne : ζ ≠ 1 := exp_two_pi_mul_div_ne_one N m hm0 hmN
  have hpow : ∀ k : ℕ, ζ ^ k =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (N : ℂ)) :=
    fun k ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring
  have hζN : ζ ^ N = 1 := by
    rw [hpow N, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      mul_comm (2 * (Real.pi : ℂ) * Complex.I), Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
      one_pow]
  have hgeom := geom_sum_mul ζ N; rw [hζN, sub_self] at hgeom
  have hsum0 : ∑ k ∈ Finset.range N, ζ ^ k = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) N] at hsum0
  exact (Finset.sum_congr rfl fun k _ ↦ (hpow k.1).symm).trans hsum0

/-- Vertices of a regular $N$-gon ($N \ge 3$) sum to zero. -/
theorem sum_regularPolygonDigit {N : ℕ} (hN : 3 ≤ N) :
    ∑ k : Fin N, regularPolygonDigit N k = 0 := by
  simpa [regularPolygonDigit_def] using sum_exp_two_pi_mul_div N 1 (by omega) (by omega)

/-- Vertices of a regular $N$-gon ($N \ge 3$) have vanishing algebraic variance $\tau = 0$. -/
theorem algebraicVariance_regularPolygonDigit {N : ℕ} (hN : 3 ≤ N) :
    algebraicVariance (regularPolygonDigit N) = 0 := by
  rw [algebraicVariance_def]
  have hsq : ∑ k : Fin N, (regularPolygonDigit N k) ^ 2 = 0 := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
      (sum_exp_two_pi_mul_div N 2 (by omega) (by omega))
    rw [regularPolygonDigit_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq, zero_div]

/-- Vertices of a regular $N$-gon ($N \ge 3$) satisfy `Papers.arxiv_2604_05010.digitAnisotropy =
0`. -/
theorem digitAnisotropy_regularPolygonDigit {N : ℕ} (hN : 3 ≤ N) :
    digitAnisotropy (regularPolygonDigit N) = 0 := by
  rw [digitAnisotropy_def, algebraicVariance_regularPolygonDigit hN, norm_zero, zero_div]

/-- Average squared rotation $u = |\iota|^{-1} \sum_{k \in I} s_k^2$ over orientation-preserving
branches. -/
@[expose]
noncomputable def presRotAvg [Fintype ι] (s : ι → ℂ) (pres : ι → Bool) : ℂ :=
  (∑ k : ι, if pres k then (s k) ^ 2 else 0) / (Fintype.card ι : ℂ)
/-- Definitional unfolding of `Papers.arxiv_2604_05010.presRotAvg`. -/
lemma presRotAvg_def [Fintype ι] (s : ι → ℂ) (pres : ι → Bool) :
    presRotAvg s pres = (∑ k : ι, if pres k then (s k) ^ 2 else 0) / (Fintype.card ι : ℂ) := rfl

/-- Average squared rotation $v = |\iota|^{-1} \sum_{k \in J} s_k^2$ over orientation-reversing
branches. -/
@[expose]
noncomputable def revRotAvg [Fintype ι] (s : ι → ℂ) (pres : ι → Bool) : ℂ :=
  (∑ k : ι, if pres k then 0 else (s k) ^ 2) / (Fintype.card ι : ℂ)
/-- Definitional unfolding of `Papers.arxiv_2604_05010.revRotAvg`. -/
lemma revRotAvg_def [Fintype ι] (s : ι → ℂ) (pres : ι → Bool) :
    revRotAvg s pres = (∑ k : ι, if pres k then 0 else (s k) ^ 2) / (Fintype.card ι : ℂ) := rfl

/-- Average linear rotation $u' = |\iota|^{-1} \sum_{k \in I} s_k$ over orientation-preserving
branches. -/
@[expose]
noncomputable def presLinRotAvg [Fintype ι] (s : ι → ℂ) (pres : ι → Bool) : ℂ :=
  (∑ k : ι, if pres k then s k else 0) / (Fintype.card ι : ℂ)
/-- Definitional unfolding of `Papers.arxiv_2604_05010.presLinRotAvg`. -/
lemma presLinRotAvg_def [Fintype ι] (s : ι → ℂ) (pres : ι → Bool) :
    presLinRotAvg s pres = (∑ k : ι, if pres k then s k else 0) / (Fintype.card ι : ℂ) := rfl

/-- Average linear rotation $v' = |\iota|^{-1} \sum_{k \in J} s_k$ over orientation-reversing
branches. -/
@[expose]
noncomputable def revLinRotAvg [Fintype ι] (s : ι → ℂ) (pres : ι → Bool) : ℂ :=
  (∑ k : ι, if pres k then 0 else s k) / (Fintype.card ι : ℂ)
/-- Definitional unfolding of `Papers.arxiv_2604_05010.revLinRotAvg`. -/
lemma revLinRotAvg_def [Fintype ι] (s : ι → ℂ) (pres : ι → Bool) :
    revLinRotAvg s pres = (∑ k : ι, if pres k then 0 else s k) / (Fintype.card ι : ℂ) := rfl

private lemma norm_splitAvg_le_one [Fintype ι] [Nonempty ι] {f : ι → ℂ} (hf : ∀ k, ‖f k‖ = 1)
    (pres : ι → Bool) :
    ‖(∑ k : ι, if pres k then f k else 0) / (Fintype.card ι : ℂ)‖ +
      ‖(∑ k : ι, if pres k then 0 else f k) / (Fintype.card ι : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_div, Complex.norm_natCast, ← add_div,
    div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  calc ‖∑ k : ι, if pres k then f k else 0‖ + ‖∑ k : ι, if pres k then 0 else f k‖
      ≤ (∑ k : ι, ‖if pres k then f k else 0‖) + ∑ k : ι, ‖if pres k then 0 else f k‖ :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ = ∑ k : ι, (‖if pres k then f k else 0‖ + ‖if pres k then 0 else f k‖) :=
        (Finset.sum_add_distrib).symm
    _ = ∑ _ : ι, (1 : ℝ) := Finset.sum_congr rfl fun k _ ↦ by cases pres k <;> simp [hf k]
    _ = Fintype.card ι := by simp

/-- Joint norm bound $\|u\| + \|v\| \le 1$ when $\|s_k\| = 1$ for all $k$. -/
theorem norm_presRotAvg_add_norm_revRotAvg_le_one [Fintype ι] [Nonempty ι] {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (pres : ι → Bool) :
    ‖presRotAvg s pres‖ + ‖revRotAvg s pres‖ ≤ 1 :=
  norm_splitAvg_le_one (fun k ↦ by rw [norm_pow, hs k, one_pow]) pres

/-- Joint norm bound $\|u'\| + \|v'\| \le 1$ when $\|s_k\| = 1$ for all $k$. -/
theorem norm_presLinRotAvg_add_norm_revLinRotAvg_le_one [Fintype ι] [Nonempty ι] {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (pres : ι → Bool) :
    ‖presLinRotAvg s pres‖ + ‖revLinRotAvg s pres‖ ≤ 1 :=
  norm_splitAvg_le_one hs pres

/-- Positivity of the Cramer determinant $\|1 - \alpha\|^2 - \|\beta\|^2 > 0$ whenever
$\|\alpha\| + \|\beta\| < 1$. -/
theorem sub_norm_sq_pos_of_norm_add_lt_one {α β : ℂ} (h : ‖α‖ + ‖β‖ < 1) :
    0 < ‖1 - α‖ ^ 2 - ‖β‖ ^ 2 := by
  have hlt : ‖β‖ < ‖1 - α‖ := by
    have htri : (1 : ℝ) - ‖α‖ ≤ ‖(1 : ℂ) - α‖ := by simpa using norm_sub_norm_le (1 : ℂ) α
    linarith
  exact sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg β]) hlt)

/-- Unique Cramer solution of the $\mathbb{R}$-linear complex equation
$(1 - \alpha) z - \beta \bar{z} = w$ under $\|\alpha\| + \|\beta\| < 1$. -/
theorem conjLinear_eq_iff {α β z w : ℂ} (h : ‖α‖ + ‖β‖ < 1) :
    (1 - α) * z - β * starRingEnd ℂ z = w ↔
      z = ((1 - starRingEnd ℂ α) * w + β * starRingEnd ℂ w) /
        ((‖1 - α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ) := by
  set Δ : ℝ := ‖1 - α‖ ^ 2 - ‖β‖ ^ 2
  have hΔ_pos : 0 < Δ := sub_norm_sq_pos_of_norm_add_lt_one h
  have hΔ_ne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
  have hΔ_eq : (1 - starRingEnd ℂ α) * (1 - α) - β * starRingEnd ℂ β = (Δ : ℂ) := by
    rw [show (1 : ℂ) - starRingEnd ℂ α = starRingEnd ℂ (1 - α) by simp,
      mul_comm (starRingEnd ℂ (1 - α)), Complex.mul_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sub]
  constructor
  · intro heq
    have hconj : (1 - starRingEnd ℂ α) * starRingEnd ℂ z - starRingEnd ℂ β * z = starRingEnd ℂ w :=
      by simpa using congrArg (starRingEnd ℂ) heq
    have hcomb : (Δ : ℂ) * z = (1 - starRingEnd ℂ α) * w + β * starRingEnd ℂ w := by
      linear_combination (1 - starRingEnd ℂ α) * heq + β * hconj - z * hΔ_eq
    exact eq_div_of_mul_eq hΔ_ne (by rw [mul_comm, hcomb])
  · rintro rfl
    rw [show starRingEnd ℂ (((1 - starRingEnd ℂ α) * w + β * starRingEnd ℂ w) / (Δ : ℂ)) =
      ((1 - α) * starRingEnd ℂ w + starRingEnd ℂ β * w) / (Δ : ℂ) by simp [Complex.conj_ofReal]]
    apply mul_right_cancel₀ hΔ_ne
    calc ((1 - α) * (((1 - starRingEnd ℂ α) * w + β * starRingEnd ℂ w) / (Δ : ℂ)) -
            β * (((1 - α) * starRingEnd ℂ w + starRingEnd ℂ β * w) / (Δ : ℂ))) * (Δ : ℂ)
        = (1 - α) * (((1 - starRingEnd ℂ α) * w + β * starRingEnd ℂ w) / (Δ : ℂ) * (Δ : ℂ)) -
            β * (((1 - α) * starRingEnd ℂ w + starRingEnd ℂ β * w) / (Δ : ℂ) * (Δ : ℂ)) := by ring
      _ = w * (Δ : ℂ) := by
          rw [div_mul_cancel₀ _ hΔ_ne, div_mul_cancel₀ _ hΔ_ne, ← hΔ_eq]; ring

/-- Shifted digit translations $\tilde{t}_k = s_k c + t_k - c/a$ (orientation-preserving) or
$\tilde{t}_k = s_k \bar{c} + t_k - c/a$ (orientation-reversing) under conjugation by
$z \mapsto z - c$. -/
@[expose]
noncomputable def shiftDigits (a : ℂ) (s t : ι → ℂ) (pres : ι → Bool) (c : ℂ) (k : ι) : ℂ :=
  (if pres k then s k * c else s k * starRingEnd ℂ c) + t k - c / a
/-- Definitional unfolding of `Papers.arxiv_2604_05010.shiftDigits`. -/
lemma shiftDigits_def (a : ℂ) (s t : ι → ℂ) (pres : ι → Bool) (c : ℂ) (k : ι) :
    shiftDigits a s t pres c k =
      (if pres k then s k * c else s k * starRingEnd ℂ c) + t k - c / a := rfl

/-- Conjugating `Papers.arxiv_2604_05010.simIFS a s t pres k` by $z \mapsto z - c$ replaces $t$ by
`Papers.arxiv_2604_05010.shiftDigits a s t pres c`. -/
theorem conj_sub_simIFS_add {a : ℂ} (ha₀ : a ≠ 0) (s t : ι → ℂ) (pres : ι → Bool) (c : ℂ)
    (k : ι) (z : ℂ) :
    simIFS a s t pres k (z + c) - c = simIFS a s (shiftDigits a s t pres c) pres k z := by
  have hc : c * a * a⁻¹ = c := mul_inv_cancel_right₀ ha₀ c
  cases hpk : pres k <;> simp only [simIFS_apply, simBranch_true, simBranch_false, shiftDigits_def,
      hpk, Bool.false_eq_true, ↓reduceIte, map_add, div_eq_mul_inv] <;> linear_combination hc

/-- The unique centering shift $c \in \mathbb{C}$ solving $\sum_{k \in \iota} \tilde{t}_k = 0$. -/
@[expose]
noncomputable def ifsCenteringShift [Fintype ι] (a : ℂ) (s t : ι → ℂ) (pres : ι → Bool) : ℂ :=
  ((1 - starRingEnd ℂ (a * presLinRotAvg s pres)) * (a * digitMean t) +
    (a * revLinRotAvg s pres) * starRingEnd ℂ (a * digitMean t)) /
    ((‖1 - a * presLinRotAvg s pres‖ ^ 2 - ‖a * revLinRotAvg s pres‖ ^ 2 : ℝ) : ℂ)
/-- Definitional unfolding of `Papers.arxiv_2604_05010.ifsCenteringShift`. -/
lemma ifsCenteringShift_def [Fintype ι] (a : ℂ) (s t : ι → ℂ) (pres : ι → Bool) :
    ifsCenteringShift a s t pres =
      ((1 - starRingEnd ℂ (a * presLinRotAvg s pres)) * (a * digitMean t) +
        (a * revLinRotAvg s pres) * starRingEnd ℂ (a * digitMean t)) /
        ((‖1 - a * presLinRotAvg s pres‖ ^ 2 - ‖a * revLinRotAvg s pres‖ ^ 2 : ℝ) : ℂ) := rfl

private lemma sum_shiftDigits_eq_zero_iff [Fintype ι] [Nonempty ι] {a : ℂ} (ha₀ : a ≠ 0)
    (s t : ι → ℂ) (pres : ι → Bool) (c : ℂ) :
    (∑ k : ι, shiftDigits a s t pres c k = 0) ↔
      (1 - a * presLinRotAvg s pres) * c - (a * revLinRotAvg s pres) * starRingEnd ℂ c =
        a * digitMean t := by
  have hN : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsplit : ∀ k : ι, (if pres k then s k * c else s k * starRingEnd ℂ c) =
      (if pres k then s k else 0) * c + (if pres k then 0 else s k) * starRingEnd ℂ c :=
    fun k ↦ by cases pres k <;> simp
  have havg : (∑ k : ι, shiftDigits a s t pres c k) / (Fintype.card ι : ℂ) =
      presLinRotAvg s pres * c + revLinRotAvg s pres * starRingEnd ℂ c + digitMean t - c / a := by
    simp only [shiftDigits_def, hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, presLinRotAvg_def,
      revLinRotAvg_def, digitMean_def]; field_simp
  rw [← div_eq_zero_iff.trans (or_iff_left hN), havg, sub_eq_zero]
  refine ⟨fun h_eq ↦ ?_, fun hlin ↦ ?_⟩
  · have h_mul := congrArg (a * ·) h_eq; rw [mul_div_cancel₀ c ha₀] at h_mul
    linear_combination -h_mul
  · apply mul_left_cancel₀ ha₀; rw [mul_div_cancel₀ c ha₀]; linear_combination -hlin

private lemma norm_mul_linRotAvg_lt_one [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (pres : ι → Bool) :
    ‖a * presLinRotAvg s pres‖ + ‖a * revLinRotAvg s pres‖ < 1 := by
  rw [norm_mul, norm_mul, ← mul_add]
  exact (mul_le_of_le_one_right (norm_nonneg a)
    (norm_presLinRotAvg_add_norm_revLinRotAvg_le_one hs pres)).trans_lt ha

/-- `Papers.arxiv_2604_05010.ifsCenteringShift` centers the shifted digits:
$\sum_{k \in \iota} \tilde{t}_k = 0$. -/
theorem sum_shiftDigits_ifsCenteringShift [Fintype ι] [Nonempty ι] {a : ℂ} (ha₀ : 0 < ‖a‖)
    (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    ∑ k : ι, shiftDigits a s t pres (ifsCenteringShift a s t pres) k = 0 := by
  rw [sum_shiftDigits_eq_zero_iff (norm_pos_iff.mp ha₀),
    conjLinear_eq_iff (norm_mul_linRotAvg_lt_one ha hs pres), ifsCenteringShift_def]

/-- Existence and uniqueness of the centering shift $c \in \mathbb{C}$ making
$\sum_{k \in \iota} \tilde{t}_k = 0$. -/
theorem existsUnique_shiftDigits_sum_eq_zero [Fintype ι] [Nonempty ι] {a : ℂ} (ha₀ : 0 < ‖a‖)
    (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    ∃! c : ℂ, ∑ k : ι, shiftDigits a s t pres c k = 0 := by
  refine ⟨ifsCenteringShift a s t pres, sum_shiftDigits_ifsCenteringShift ha₀ ha hs t pres,
    fun c hc ↦ ?_⟩
  dsimp only at hc
  rwa [sum_shiftDigits_eq_zero_iff (norm_pos_iff.mp ha₀),
    conjLinear_eq_iff (norm_mul_linRotAvg_lt_one ha hs pres), ← ifsCenteringShift_def] at hc

/-- Uniqueness characterization for `Papers.arxiv_2604_05010.ifsCenteringShift`. -/
theorem eq_ifsCenteringShift_of_sum_eq_zero [Fintype ι] [Nonempty ι] {a : ℂ} (ha₀ : 0 < ‖a‖)
    (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} {pres : ι → Bool} {c : ℂ}
    (hc : ∑ k : ι, shiftDigits a s t pres c k = 0) :
    c = ifsCenteringShift a s t pres :=
  (existsUnique_shiftDigits_sum_eq_zero ha₀ ha hs t pres).unique hc
    (sum_shiftDigits_ifsCenteringShift ha₀ ha hs t pres)

/-- Pushforward equivariance of `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure` under digit
shifting by $c$:
$\mu_{\tilde{t}} = (\cdot - c)_* \mu_t$. -/
theorem ifsSelfSimilarMeasure_shiftDigits [Fintype ι] [Nonempty ι] {a : ℂ} (ha₀ : 0 < ‖a‖)
    (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) (c : ℂ) :
    ifsSelfSimilarMeasure ha hs (shiftDigits a s t pres c) pres =
      (ifsSelfSimilarMeasure ha hs t pres).map (fun z : ℂ ↦ z - c) := by
  symm
  let μ := ifsSelfSimilarMeasure ha hs t pres
  have htr_meas : Measurable (fun z : ℂ ↦ z - c) := (continuous_id.sub continuous_const).measurable
  have _ : IsProbabilityMeasure (μ.map (fun z : ℂ ↦ z - c)) :=
    (Measure.isProbabilityMeasure_map_iff htr_meas.aemeasurable).mpr inferInstance
  refine eq_ifsSelfSimilarMeasure_of_eq_sum_map ha hs ?_
  ext A hA
  have hstep := congrArg (fun m : Measure ℂ ↦ m ((fun z : ℂ ↦ z - c) ⁻¹' A))
    (ifsSelfSimilarMeasure_eq_sum_map ha hs t pres)
  rw [Measure.map_apply htr_meas hA, hstep, Dynamics.finset_sum_measure_apply,
    Dynamics.finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfk : Measurable (simIFS a s t pres k) := (continuous_simIFS a s t pres k).measurable
  have hfk' : Measurable (simIFS a s (shiftDigits a s t pres c) pres k) :=
    (continuous_simIFS a s (shiftDigits a s t pres c) pres k).measurable
  simp only [smul_apply, smul_eq_mul]
  rw [Measure.map_apply hfk (htr_meas hA), Measure.map_apply hfk' hA,
    Measure.map_apply htr_meas (hfk' hA)]
  congr 2
  ext z
  simp only [Set.mem_preimage]
  have hconj := conj_sub_simIFS_add (norm_pos_iff.mp ha₀) s t pres c k (z - c)
  rw [sub_add_cancel] at hconj
  rw [hconj]

/-- Invariance of `Papers.arxiv_2604_05010.complexCovMatrix` under centering/shifting digits. -/
theorem complexCovMatrix_ifsSelfSimilarMeasure_shiftDigits [Fintype ι] [Nonempty ι] {a : ℂ}
    (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ)
    (pres : ι → Bool) (c : ℂ) :
    complexCovMatrix (ifsSelfSimilarMeasure ha hs (shiftDigits a s t pres c) pres) =
      complexCovMatrix (ifsSelfSimilarMeasure ha hs t pres) := by
  rw [ifsSelfSimilarMeasure_shiftDigits ha₀ ha hs t pres c]
  exact complexCovMatrix_map_sub _
    (integrable_of_continuous_ifsSelfSimilarMeasure ha hs t pres continuous_id) c

/-- Invariance of `Papers.arxiv_2604_05010.measureAspectRatio` under centering/shifting digits. -/
theorem measureAspectRatio_ifsSelfSimilarMeasure_shiftDigits [Fintype ι] [Nonempty ι] {a : ℂ}
    (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ)
    (pres : ι → Bool) (c : ℂ) :
    measureAspectRatio (ifsSelfSimilarMeasure ha hs (shiftDigits a s t pres c) pres) =
      measureAspectRatio (ifsSelfSimilarMeasure ha hs t pres) := by
  rw [ifsSelfSimilarMeasure_shiftDigits ha₀ ha hs t pres c]
  exact measureAspectRatio_map_sub _
    (integrable_of_continuous_ifsSelfSimilarMeasure ha hs t pres continuous_id) c

/-- When all rotations coincide ($s_k = s_0$) and all maps preserve orientation, centering by
`Papers.arxiv_2604_05010.ifsCenteringShift` simplifies to
`Papers.arxiv_2604_05010.centerDigits`. -/
theorem shiftDigits_ifsCenteringShift_eq_centerDigits [Fintype ι] [Nonempty ι] {a : ℂ}
    (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) {s₀ : ℂ}
    (hs₀ : ∀ k, s k = s₀) (t : ι → ℂ) {pres : ι → Bool} (hpres : ∀ k, pres k = true) :
    shiftDigits a s t pres (ifsCenteringShift a s t pres) = centerDigits t := by
  have hsum := sum_shiftDigits_ifsCenteringShift ha₀ ha hs t pres
  set c := ifsCenteringShift a s t pres
  have hshift : ∀ k : ι, shiftDigits a s t pres c k = t k + (s₀ * c - c / a) := fun k ↦ by
    rw [shiftDigits_def, hpres k, hs₀ k]
    change s₀ * c + t k - c / a = t k + (s₀ * c - c / a)
    ring
  simp_rw [hshift] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hN : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : s₀ * c - c / a = -digitMean t := by
    apply mul_left_cancel₀ hN; rw [digitMean_def, mul_neg, mul_div_cancel₀ _ hN]
    linear_combination hsum
  ext k; rw [hshift k, hconst, centerDigits_apply, sub_eq_add_neg]

/-- When all rotations coincide ($s_k = s_0$) and all maps reverse orientation, centering by
`Papers.arxiv_2604_05010.ifsCenteringShift` likewise simplifies to
`Papers.arxiv_2604_05010.centerDigits`. -/
theorem shiftDigits_ifsCenteringShift_eq_centerDigits_of_false [Fintype ι] [Nonempty ι] {a : ℂ}
    (ha₀ : 0 < ‖a‖) (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) {s₀ : ℂ}
    (hs₀ : ∀ k, s k = s₀) (t : ι → ℂ) {pres : ι → Bool} (hpres : ∀ k, pres k = false) :
    shiftDigits a s t pres (ifsCenteringShift a s t pres) = centerDigits t := by
  have hsum := sum_shiftDigits_ifsCenteringShift ha₀ ha hs t pres
  set c := ifsCenteringShift a s t pres
  have hshift : ∀ k : ι,
      shiftDigits a s t pres c k = t k + (s₀ * starRingEnd ℂ c - c / a) := fun k ↦ by
    rw [shiftDigits_def, hpres k, hs₀ k]
    change s₀ * starRingEnd ℂ c + t k - c / a = t k + (s₀ * starRingEnd ℂ c - c / a)
    ring
  simp_rw [hshift] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hN : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : s₀ * starRingEnd ℂ c - c / a = -digitMean t := by
    apply mul_left_cancel₀ hN; rw [digitMean_def, mul_neg, mul_div_cancel₀ _ hN]
    linear_combination hsum
  ext k; rw [hshift k, hconst, centerDigits_apply, sub_eq_add_neg]

end DigitStatisticsAndCentering

end Papers.arxiv_2604_05010

