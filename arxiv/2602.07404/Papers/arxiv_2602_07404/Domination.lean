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

public import Papers.arxiv_2602_07404.QuadraticRatioSURE

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Exact Finite-Sample Risks and Minimax Dominance for Candidate Shrinkers

Derives the exact finite-sample Gaussian risk identities for Bock (`eq:riskStatement` /
`eq:bockRisk`), SURE-Min (`eq:riskStatementSteinMin`), and Dimmery (Appendix C)
estimators, and proves minimax risk domination over `diffInMeans` (Bock's domination condition,
Lemma 2 for SURE-Min, Lemma 3 for Dimmery on general `PosDef` covariance with `3 ≤ K` and
unconditionally on `trialCovMatrix` with `0 < V 0`, plus the `K = 2` counterexample for general
`S`).

## Main declarations

* `Papers.«arxiv-2602.07404».integrable_inv_inner_of_posDef`,
  `Papers.«arxiv-2602.07404».integrable_inv_inner_sq_norm_sq_of_posDef`: integrability of inverse
  quadratic forms under `multivariateGaussian τ S`.
* `Papers.«arxiv-2602.07404».integrable_sq_norm_bockEstimator_sub`,
  `Papers.«arxiv-2602.07404».gaussianRisk_bockEstimator`: exact risk of Bock's estimator.
* `Papers.«arxiv-2602.07404».integrable_sq_norm_sureMinEstimator_sub`,
  `Papers.«arxiv-2602.07404».gaussianRisk_sureMinEstimator`: exact risk of SURE-Min.
* `Papers.«arxiv-2602.07404».integrable_sq_norm_dimmeryEstimator_sub`,
  `Papers.«arxiv-2602.07404».gaussianRisk_dimmeryEstimator`: exact risk of Dimmery's estimator.
* `Papers.«arxiv-2602.07404».bockEstimator_dominates`,
  `Papers.«arxiv-2602.07404».sureMinEstimator_dominates`,
  `Papers.«arxiv-2602.07404».dimmeryEstimator_dominates`,
  `Papers.«arxiv-2602.07404».dimmeryEstimator_dominates_trialCovMatrix`,
  `Papers.«arxiv-2602.07404».dimmery_domination_counterexample_card_two`: dominance theorems and
  `K = 2` sharpness counterexample.

## Source correspondence

Corresponds to `arXiv:2602.07404v2` (`revision_v2.tex`):
* Candidate shrinkers & dominance (`revision_v2.tex:290–337`, `eq:riskStatement`
  `revision_v2.tex:836–842`, `eq:bockRisk` `1353–1359`, `eq:riskStatementSteinMin`
  `1458–1470`, Dimmery finite-sample risk / Appendix C `1245–1248`, Lemma 2 / Appendix B
  `1225–1239`, Lemma 3 / Appendix C `1242–1267`).

## Formalization notes

See `Papers/arxiv-2602.07404/README.md` (`## Formalization Notes`) for the `3 ≤ K` hypothesis
on general `S` in Lemma 3 (`revision_v2.tex:326–331`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07404

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

section RiskAndDominance

private lemma toEuclideanLin_mul_apply {K : ℕ} (A B : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) :
    (1 : Matrix (Fin K) (Fin K) ℝ).toEuclideanLin x = x := by ext i; simp

private lemma toEuclideanLin_smul_apply {K : ℕ} (c : ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  ext i; simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_single {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (j i : Fin K) :
    A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) i = A i j := by
  simp [Matrix.toLpLin_apply]

private lemma inner_single_toEuclideanLin {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (a b : Fin K) :
    ⟪EuclideanSpace.single a (1 : ℝ), A.toEuclideanLin (EuclideanSpace.single b (1 : ℝ))⟫ =
      A a b := by
  simp [EuclideanSpace.inner_single_left, toEuclideanLin_single]

private lemma continuous_toEuclideanLin {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    Continuous A.toEuclideanLin :=
  A.toEuclideanLin.toContinuousLinearMap.continuous

private lemma inner_toEuclideanLin_self_eq {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    ‖A.toEuclideanLin x‖ ^ 2 = ⟪x, (Aᵀ * A).toEuclideanLin x⟫ := by
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply]

private lemma exists_pos_mul_norm_sq_le_inner_of_posDef {K : ℕ} (hK : 0 < K)
    {M : Matrix (Fin K) (Fin K) ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin K), c * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫ := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues
  refine ⟨c, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM.eigenvalues_pos i,
    fun x ↦ ?_⟩
  let b := hM.isHermitian.eigenvectorBasis
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin K, ⟪b i, x⟫ ^ 2 := (b.sum_sq_inner_right x).symm
  have hinner :
      ⟪x, M.toEuclideanLin x⟫ = ∑ i : Fin K, hM.isHermitian.eigenvalues i * ⟪b i, x⟫ ^ 2 := by
    conv_lhs => rw [(b.sum_repr' x).symm]
    rw [hM.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hinner, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le hM.isHermitian.eigenvalues (Finset.mem_univ i))
      (sq_nonneg _)

private lemma cfc_sqrt_det_ne_zero {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).det ≠ 0 := by
  have hdet : (CFC.sqrt S).det = √S.det := by simpa using hS.posSemidef.det_sqrt
  rw [hdet]; exact (Real.sqrt_pos.mpr hS.det_pos).ne'

private lemma abs_inner_toEuclideanLin_le {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    |⟪x, A.toEuclideanLin x⟫| ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ ^ 2 := by
  calc |⟪x, A.toEuclideanLin x⟫|
      ≤ ‖x‖ * ‖A.toEuclideanLin x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (A.toEuclideanLin.toContinuousLinearMap.le_opNorm x)
          (norm_nonneg _)
    _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ ^ 2 := by ring

/-- Integrability of `(⟪x, M x⟫)⁻¹` under `multivariateGaussian τ S` for `3 ≤ K` and positive
definite `S`, `M`. -/
theorem integrable_inv_inner_of_posDef {K : ℕ} (hK : 3 ≤ K)
    {S M : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (hM : M.PosDef)
    (τ : EuclideanSpace ℝ (Fin K)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ (⟪x, M.toEuclideanLin x⟫)⁻¹)
      (multivariateGaussian τ S) := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_mul_norm_sq_le_inner_of_posDef (by omega : 0 < K) hM
  have hcontM : Continuous M.toEuclideanLin := continuous_toEuclideanLin M
  refine ((integrable_inv_norm_sq_multivariateGaussian_of_posDef hK hS τ).const_mul c⁻¹).mono'
    (by fun_prop) ?_
  filter_upwards [ae_ne_zero_multivariateGaussian_of_posDef (by omega : 1 ≤ K) hS τ] with x hx
  have hx2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith [hlow x, mul_pos hc hx2]))]
  calc (⟪x, M.toEuclideanLin x⟫)⁻¹ ≤ (c * ‖x‖ ^ 2)⁻¹ := inv_anti₀ (mul_pos hc hx2) (hlow x)
    _ = c⁻¹ * (‖x‖ ^ 2)⁻¹ := mul_inv c _

/-- Integrability of `‖x‖ ^ 2 / ⟪x, M x⟫ ^ 2` under `multivariateGaussian τ S` for `3 ≤ K` and
positive definite `S`, `M`. -/
theorem integrable_inv_inner_sq_norm_sq_of_posDef {K : ℕ} (hK : 3 ≤ K)
    {S M : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (hM : M.PosDef)
    (τ : EuclideanSpace ℝ (Fin K)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖ ^ 2 / ⟪x, M.toEuclideanLin x⟫ ^ 2)
      (multivariateGaussian τ S) := by
  obtain ⟨cM, hcM, hlow⟩ := exists_pos_mul_norm_sq_le_inner_of_posDef (by omega : 0 < K) hM
  have hcontM : Continuous M.toEuclideanLin := continuous_toEuclideanLin M
  have hmeas : Measurable
      (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖ ^ 2 / ⟪x, M.toEuclideanLin x⟫ ^ 2) :=
    (continuous_norm.pow 2).measurable.div (((continuous_id.inner hcontM).measurable).pow_const 2)
  refine ((integrable_inv_norm_sq_multivariateGaussian_of_posDef hK hS τ).const_mul
    (cM ^ 2)⁻¹).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_multivariateGaussian_of_posDef (by omega : 1 ≤ K) hS τ] with x hx
  have hx2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  have hden : cM * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫ := hlow x
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  calc ‖x‖ ^ 2 / ⟪x, M.toEuclideanLin x⟫ ^ 2
      ≤ ‖x‖ ^ 2 / (cM * ‖x‖ ^ 2) ^ 2 := by gcongr
    _ = (cM ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ := by field_simp [hcM.ne', (norm_pos_iff.mpr hx).ne']

private lemma integrable_inner_div_norm_pow_four {K : ℕ} (hK : 3 ≤ K)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (A : Matrix (Fin K) (Fin K) ℝ)
    (τ : EuclideanSpace ℝ (Fin K)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ ⟪x, A.toEuclideanLin x⟫ / ‖x‖ ^ 4)
      (multivariateGaussian τ S) := by
  let CA : ℝ := ‖A.toEuclideanLin.toContinuousLinearMap‖
  have hcontA : Continuous A.toEuclideanLin := continuous_toEuclideanLin A
  have hmeas : Measurable
      (fun x : EuclideanSpace ℝ (Fin K) ↦ ⟪x, A.toEuclideanLin x⟫ / ‖x‖ ^ 4) :=
    (continuous_id.inner hcontA).measurable.div (continuous_norm.pow 4).measurable
  refine ((integrable_inv_norm_sq_multivariateGaussian_of_posDef hK hS τ).const_mul CA).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_multivariateGaussian_of_posDef (by omega : 1 ≤ K) hS τ] with x hx
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
  calc |⟪x, A.toEuclideanLin x⟫| / ‖x‖ ^ 4
      ≤ (CA * ‖x‖ ^ 2) / ‖x‖ ^ 4 := div_le_div_of_nonneg_right
        (abs_inner_toEuclideanLin_le A x) (pow_nonneg (norm_nonneg _) 4)
    _ = CA * (‖x‖ ^ 2)⁻¹ := by field_simp [(norm_pos_iff.mpr hx).ne']

private lemma bockEstimator_eq_ratio {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) :
    bockEstimator S = fun x ↦ x - (⟪x, S⁻¹.toEuclideanLin x⟫)⁻¹ •
      ((tildeP S - 2) • (1 : Matrix (Fin K) (Fin K) ℝ)).toEuclideanLin x := by
  funext x
  rw [bockEstimator_eq_sub, toEuclideanLin_smul_apply, toEuclideanLin_one_apply, smul_smul,
    div_eq_inv_mul]

/-- Integrability of `‖bockEstimator S x - τ‖ ^ 2` for `3 ≤ K` and positive definite `S`. -/
theorem integrable_sq_norm_bockEstimator_sub {K : ℕ} (hK : 3 ≤ K)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (τ : EuclideanSpace ℝ (Fin K)) :
    Integrable (fun x ↦ ‖bockEstimator S x - τ‖ ^ 2) (multivariateGaussian τ S) := by
  rw [bockEstimator_eq_ratio]
  exact (sure_quadratic_ratio hK hS hS.inv ((tildeP S - 2) • 1) τ).1

/-- **Exact finite-sample risk of Bock's estimator** (`eq:riskStatement` / `eq:bockRisk`) for
`3 ≤ K`. -/
theorem gaussianRisk_bockEstimator {K : ℕ} (hK : 3 ≤ K)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (τ : EuclideanSpace ℝ (Fin K)) :
    gaussianRisk S (bockEstimator S) τ =
      S.trace +
        (tildeP S ^ 2 - 4) *
          ∫ x, ‖x‖ ^ 2 / ⟪x, S⁻¹.toEuclideanLin x⟫ ^ 2 ∂(multivariateGaussian τ S) -
        2 * (tildeP S - 2) * S.trace *
          ∫ x, (⟪x, S⁻¹.toEuclideanLin x⟫)⁻¹ ∂(multivariateGaussian τ S) := by
  let c : ℝ := tildeP S - 2
  have hsure := (sure_quadratic_ratio hK hS hS.inv (c • 1) τ).2
  rw [← bockEstimator_eq_ratio] at hsure
  rw [hsure]
  have h1_int := integrable_inv_inner_sq_norm_sq_of_posDef hK hS hS.inv τ
  have h2_int := integrable_inv_inner_of_posDef hK hS hS.inv τ
  have hsimpl (x : EuclideanSpace ℝ (Fin K)) :
      ‖(c • (1 : Matrix (Fin K) (Fin K) ℝ)).toEuclideanLin x‖ ^ 2 /
          ⟪x, S⁻¹.toEuclideanLin x⟫ ^ 2 -
        2 * (S * (c • (1 : Matrix (Fin K) (Fin K) ℝ))).trace / ⟪x, S⁻¹.toEuclideanLin x⟫ +
        4 * ⟪x, (S⁻¹ * S * (c • (1 : Matrix (Fin K) (Fin K) ℝ))).toEuclideanLin x⟫ /
          ⟪x, S⁻¹.toEuclideanLin x⟫ ^ 2 =
      (tildeP S ^ 2 - 4) * (‖x‖ ^ 2 / ⟪x, S⁻¹.toEuclideanLin x⟫ ^ 2) -
        2 * (tildeP S - 2) * S.trace * (⟪x, S⁻¹.toEuclideanLin x⟫)⁻¹ := by
    have hnorm :
        ‖(c • (1 : Matrix (Fin K) (Fin K) ℝ)).toEuclideanLin x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
      rw [toEuclideanLin_smul_apply, toEuclideanLin_one_apply, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
    have htr : (S * (c • (1 : Matrix (Fin K) (Fin K) ℝ))).trace = c * S.trace := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have hinv_mul :
        (S⁻¹ * S * (c • (1 : Matrix (Fin K) (Fin K) ℝ))).toEuclideanLin x = c • x := by
      rw [Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hS.det_pos.ne'), Matrix.one_mul,
        toEuclideanLin_smul_apply, toEuclideanLin_one_apply]
    rw [hnorm, htr, hinv_mul, real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_mul_inv]
    dsimp [c]; ring
  simp_rw [hsimpl]
  rw [integral_sub (h1_int.const_mul (tildeP S ^ 2 - 4))
    (h2_int.const_mul (2 * (tildeP S - 2) * S.trace)),
    integral_const_mul, integral_const_mul]
  ring

private lemma sureMinEstimator_eq_ratio {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) :
    sureMinEstimator S = fun x ↦ x -
      (⟪x, (1 : Matrix (Fin K) (Fin K) ℝ).toEuclideanLin x⟫)⁻¹ •
        (S.trace • (1 : Matrix (Fin K) (Fin K) ℝ)).toEuclideanLin x := by
  funext x
  rw [sureMinEstimator_eq_sub, toEuclideanLin_one_apply, toEuclideanLin_smul_apply,
    toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, smul_smul, div_eq_inv_mul]

/-- Integrability of `‖sureMinEstimator S x - τ‖ ^ 2` for `3 ≤ K` and positive definite `S`. -/
theorem integrable_sq_norm_sureMinEstimator_sub {K : ℕ} (hK : 3 ≤ K)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (τ : EuclideanSpace ℝ (Fin K)) :
    Integrable (fun x ↦ ‖sureMinEstimator S x - τ‖ ^ 2) (multivariateGaussian τ S) := by
  rw [sureMinEstimator_eq_ratio]
  exact (sure_quadratic_ratio hK hS Matrix.PosDef.one (S.trace • 1) τ).1

/-- **Exact finite-sample risk of the SURE-Min estimator** (`eq:riskStatementSteinMin`) for
`3 ≤ K`. -/
theorem gaussianRisk_sureMinEstimator {K : ℕ} (hK : 3 ≤ K)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (τ : EuclideanSpace ℝ (Fin K)) :
    gaussianRisk S (sureMinEstimator S) τ =
      S.trace +
        4 * S.trace * ∫ x, ⟪x, S.toEuclideanLin x⟫ / ‖x‖ ^ 4 ∂(multivariateGaussian τ S) -
        S.trace ^ 2 * ∫ x, (‖x‖ ^ 2)⁻¹ ∂(multivariateGaussian τ S) := by
  let γ : Measure (EuclideanSpace ℝ (Fin K)) := multivariateGaussian τ S
  have hsure := (sure_quadratic_ratio hK hS Matrix.PosDef.one (S.trace • 1) τ).2
  rw [← sureMinEstimator_eq_ratio] at hsure
  rw [hsure]
  have h1_int := integrable_inner_div_norm_pow_four hK hS S τ
  have h2_int := integrable_inv_norm_sq_multivariateGaussian_of_posDef hK hS τ
  have hsimpl :
      (fun x ↦
        ‖(S.trace • (1 : Matrix (Fin K) (Fin K) ℝ)).toEuclideanLin x‖ ^ 2 /
            ⟪x, (1 : Matrix (Fin K) (Fin K) ℝ).toEuclideanLin x⟫ ^ 2 -
          2 * (S * (S.trace • (1 : Matrix (Fin K) (Fin K) ℝ))).trace /
            ⟪x, (1 : Matrix (Fin K) (Fin K) ℝ).toEuclideanLin x⟫ +
          4 * ⟪x, (1 * S * (S.trace • (1 : Matrix (Fin K) (Fin K) ℝ))).toEuclideanLin x⟫ /
            ⟪x, (1 : Matrix (Fin K) (Fin K) ℝ).toEuclideanLin x⟫ ^ 2) =ᵐ[γ]
      fun x ↦ 4 * S.trace * (⟪x, S.toEuclideanLin x⟫ / ‖x‖ ^ 4) - S.trace ^ 2 * (‖x‖ ^ 2)⁻¹ := by
    filter_upwards [ae_ne_zero_multivariateGaussian_of_posDef (by omega : 1 ≤ K) hS τ] with x hx
    have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    rw [toEuclideanLin_smul_apply, toEuclideanLin_one_apply, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, ← sq,
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, toEuclideanLin_smul_apply,
      real_inner_self_eq_norm_sq, real_inner_smul_right, show (‖x‖ ^ 2) ^ 2 = ‖x‖ ^ 4 by ring]
    field_simp [hx2]; ring
  rw [integral_congr_ae hsimpl,
    integral_sub (h1_int.const_mul (4 * S.trace)) (h2_int.const_mul (S.trace ^ 2)),
    integral_const_mul, integral_const_mul]
  ring

private lemma dimmeryEstimator_eq_ratio {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) :
    dimmeryEstimator S = fun x ↦ x -
      (⟪x, (1 : Matrix (Fin K) (Fin K) ℝ).toEuclideanLin x⟫)⁻¹ •
        (((K : ℝ) - 2) • Matrix.diagonal S.diag).toEuclideanLin x := by
  funext x
  rw [dimmeryEstimator_eq_sub, toEuclideanLin_one_apply, toEuclideanLin_smul_apply,
    real_inner_self_eq_norm_sq, smul_smul, div_eq_inv_mul]

/-- Integrability of `‖dimmeryEstimator S x - τ‖ ^ 2` for `3 ≤ K` and positive definite `S`. -/
theorem integrable_sq_norm_dimmeryEstimator_sub {K : ℕ} (hK : 3 ≤ K)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (τ : EuclideanSpace ℝ (Fin K)) :
    Integrable (fun x ↦ ‖dimmeryEstimator S x - τ‖ ^ 2) (multivariateGaussian τ S) := by
  rw [dimmeryEstimator_eq_ratio]
  exact (sure_quadratic_ratio hK hS Matrix.PosDef.one
    (((K : ℝ) - 2) • Matrix.diagonal S.diag) τ).1

private lemma diagonal_diag_toEuclideanLin_apply {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    (Matrix.diagonal S.diag).toEuclideanLin x k = S k k * x k := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Matrix.diag_apply]

private lemma trace_diagonal_diag_sq {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) :
    (Matrix.diagonal S.diag ^ 2).trace = ∑ k : Fin K, (S k k) ^ 2 := by
  rw [sq]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun k _ ↦ by simp [sq]

private lemma trace_mul_diagonal_diag {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) :
    (S * Matrix.diagonal S.diag).trace = (Matrix.diagonal S.diag ^ 2).trace := by
  rw [trace_diagonal_diag_sq]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.diag_apply, sq]

/-- **Exact finite-sample risk of Dimmery's estimator** (Appendix C, `revision_v2.tex:1245–1248`)
for `3 ≤ K`. -/
theorem gaussianRisk_dimmeryEstimator {K : ℕ} (hK : 3 ≤ K)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (τ : EuclideanSpace ℝ (Fin K)) :
    gaussianRisk S (dimmeryEstimator S) τ =
      S.trace +
        ∫ x, (((K : ℝ) - 2) ^ 2 / ‖x‖ ^ 4 *
            ⟪x, (Matrix.diagonal S.diag ^ 2).toEuclideanLin x⟫ +
          4 * ((K : ℝ) - 2) / ‖x‖ ^ 4 * ⟪x, (S * Matrix.diagonal S.diag).toEuclideanLin x⟫ -
          2 * ((K : ℝ) - 2) * (Matrix.diagonal S.diag ^ 2).trace / ‖x‖ ^ 2)
          ∂(multivariateGaussian τ S) := by
  let c : ℝ := (K : ℝ) - 2
  have hsure := (sure_quadratic_ratio hK hS Matrix.PosDef.one (c • Matrix.diagonal S.diag) τ).2
  rw [← dimmeryEstimator_eq_ratio] at hsure
  rw [hsure]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [toEuclideanLin_smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_toEuclideanLin_self_eq, Matrix.diagonal_transpose, ← sq, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, trace_mul_diagonal_diag, Matrix.one_mul, Matrix.mul_smul,
    toEuclideanLin_smul_apply, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq,
    real_inner_smul_right, show (‖x‖ ^ 2) ^ 2 = ‖x‖ ^ 4 by ring]
  dsimp [c]; ring

private lemma norm_sq_le_lambdaMax_mul_inner_inv {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin K)) :
    ‖x‖ ^ 2 ≤ S.lambdaMax * ⟪x, S⁻¹.toEuclideanLin x⟫ := by
  let R : Matrix (Fin K) (Fin K) ℝ := CFC.sqrt S
  let θ : EuclideanSpace ℝ (Fin K) := R⁻¹.toEuclideanLin x
  have hR_theta : R.toEuclideanLin θ = x := by
    simpa [θ, Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (cfc_sqrt_det_ne_zero hS) x
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hnx : ‖x‖ ^ 2 = ⟪θ, S.toEuclideanLin θ⟫ := by
    rw [← hR_theta, inner_toEuclideanLin_self_eq, hR_herm.isSymm.eq, hRR]
  have hnt : ‖θ‖ ^ 2 = ⟪x, S⁻¹.toEuclideanLin x⟫ := by
    have hconj : R⁻¹ᵀ * R⁻¹ = S⁻¹ := by rw [hR_herm.inv.isSymm.eq, ← Matrix.mul_inv_rev, hRR]
    rw [show θ = R⁻¹.toEuclideanLin x from rfl, inner_toEuclideanLin_self_eq, hconj]
  rw [hnx, ← hnt]
  exact inner_toEuclideanLin_le_lambdaMax_mul_norm_sq hS.isHermitian θ

private lemma integral_inv_inner_pos_of_posDef {K : ℕ} (hK : 3 ≤ K)
    {S M : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) (hM : M.PosDef)
    (τ : EuclideanSpace ℝ (Fin K)) :
    0 < ∫ x, (⟪x, M.toEuclideanLin x⟫)⁻¹ ∂(multivariateGaussian τ S) := by
  let γ : Measure (EuclideanSpace ℝ (Fin K)) := multivariateGaussian τ S
  obtain ⟨cM, hcM, hlow⟩ := exists_pos_mul_norm_sq_le_inner_of_posDef (by omega : 0 < K) hM
  have hnn (x : EuclideanSpace ℝ (Fin K)) : 0 ≤ (⟪x, M.toEuclideanLin x⟫)⁻¹ :=
    inv_nonneg.mpr (by linarith [hlow x, mul_nonneg hcM.le (sq_nonneg ‖x‖)])
  rw [integral_pos_iff_support_of_nonneg hnn (integrable_inv_inner_of_posDef hK hS hM τ)]
  have hsupp :
      Function.support (fun x : EuclideanSpace ℝ (Fin K) ↦ (⟪x, M.toEuclideanLin x⟫)⁻¹) =ᵐ[γ]
        Set.univ := by
    filter_upwards [ae_ne_zero_multivariateGaussian_of_posDef (by omega : 1 ≤ K) hS τ] with x hx
    have hpos : 0 < ⟪x, M.toEuclideanLin x⟫ :=
      lt_of_lt_of_le (mul_pos hcM (pow_pos (norm_pos_iff.mpr hx) 2)) (hlow x)
    simp [hpos.ne']
  rw [measure_congr hsupp, measure_univ]; exact zero_lt_one

private lemma pos_card_of_lambdaMax_lt_trace {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosDef) {c : ℝ} (hdom : c * S.lambdaMax < S.trace) : 0 < K := by
  by_contra h
  have hKeq : K = 0 := Nat.eq_zero_of_not_pos h
  subst hKeq
  have htr : S.trace = 0 := by simp [Matrix.trace]
  have hlam0 : S.lambdaMax = 0 :=
    le_antisymm (htr ▸ lambdaMax_le_trace hS.posSemidef) hS.posSemidef.lambdaMax_nonneg
  rw [htr, hlam0, mul_zero] at hdom
  exact lt_irrefl 0 hdom

/-- **Bock's Minimax Domination**: if `S` is positive definite and `2 * S.lambdaMax < S.trace`,
then `bockEstimator S` strictly dominates `id` in Gaussian risk across all `τ`. -/
theorem bockEstimator_dominates {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef)
    (hdom : 2 * S.lambdaMax < S.trace) :
    Dominates S (bockEstimator S) id := by
  have hK0 : 0 < K := pos_card_of_lambdaMax_lt_trace hS hdom
  have hlam : 0 < S.lambdaMax := lambdaMax_pos hS hK0
  have hK3 : 3 ≤ K := by
    have htr := trace_le_card_mul_lambdaMax hS.isHermitian
    have : 2 < K := by exact_mod_cast (by nlinarith : (2 : ℝ) < K)
    omega
  have htp2 : 2 < tildeP S := by rw [tildeP_def, lt_div_iff₀ hlam]; exact hdom
  rw [dominates_iff]; intro τ
  refine ⟨integrable_sq_norm_bockEstimator_sub hK3 hS τ,
    integrable_sq_norm_sub_multivariateGaussian τ, ?_⟩
  let γ : Measure (EuclideanSpace ℝ (Fin K)) := multivariateGaussian τ S
  have hratio_le : ∫ x, ‖x‖ ^ 2 / ⟪x, S⁻¹.toEuclideanLin x⟫ ^ 2 ∂γ ≤
      S.lambdaMax * ∫ x, (⟪x, S⁻¹.toEuclideanLin x⟫)⁻¹ ∂γ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_inv_inner_sq_norm_sq_of_posDef hK3 hS hS.inv τ)
      ((integrable_inv_inner_of_posDef hK3 hS hS.inv τ).const_mul S.lambdaMax) ?_
    filter_upwards [ae_ne_zero_multivariateGaussian_of_posDef (by omega : 1 ≤ K) hS τ] with x hx
    obtain ⟨cS, hcS, hlow⟩ := exists_pos_mul_norm_sq_le_inner_of_posDef hK0 hS.inv
    have hq : 0 < ⟪x, S⁻¹.toEuclideanLin x⟫ :=
      lt_of_lt_of_le (mul_pos hcS (pow_pos (norm_pos_iff.mpr hx) 2)) (hlow x)
    rw [div_le_iff₀ (pow_pos hq 2)]
    calc ‖x‖ ^ 2 ≤ S.lambdaMax * ⟪x, S⁻¹.toEuclideanLin x⟫ :=
          norm_sq_le_lambdaMax_mul_inner_inv hS x
      _ = S.lambdaMax * (⟪x, S⁻¹.toEuclideanLin x⟫)⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫ ^ 2 := by
          field_simp [hq.ne']
  have htr_tp : S.trace = tildeP S * S.lambdaMax := by rw [tildeP_def, div_mul_cancel₀ _ hlam.ne']
  have hIpos := integral_inv_inner_pos_of_posDef hK3 hS hS.inv τ
  have hcoeff : -S.lambdaMax * (tildeP S - 2) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hlam) (pow_pos (by linarith) 2)
  rw [gaussianRisk_bockEstimator hK3 hS τ, gaussianRisk_id hS.posSemidef τ]
  have h1 := mul_le_mul_of_nonneg_left hratio_le (by nlinarith : 0 ≤ tildeP S ^ 2 - 4)
  have halg : (tildeP S ^ 2 - 4) * (S.lambdaMax * ∫ x, (⟪x, S⁻¹.toEuclideanLin x⟫)⁻¹ ∂γ) -
      2 * (tildeP S - 2) * S.trace * ∫ x, (⟪x, S⁻¹.toEuclideanLin x⟫)⁻¹ ∂γ =
    (-S.lambdaMax * (tildeP S - 2) ^ 2) * ∫ x, (⟪x, S⁻¹.toEuclideanLin x⟫)⁻¹ ∂γ := by
    rw [htr_tp]; ring
  nlinarith [mul_neg_of_neg_of_pos hcoeff hIpos]

/-- **Lemma 2 (SURE-Min Domination, Appendix B)**: if `S` is positive definite and
`4 * S.lambdaMax < S.trace`, then `sureMinEstimator S` strictly dominates `id`. -/
theorem sureMinEstimator_dominates {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef)
    (hdom : 4 * S.lambdaMax < S.trace) :
    Dominates S (sureMinEstimator S) id := by
  have hK0 : 0 < K := pos_card_of_lambdaMax_lt_trace hS hdom
  have hlam : 0 < S.lambdaMax := lambdaMax_pos hS hK0
  have hK3 : 3 ≤ K := by
    have htr := trace_le_card_mul_lambdaMax hS.isHermitian
    have : 4 < K := by exact_mod_cast (by nlinarith : (4 : ℝ) < K)
    omega
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK0
  rw [dominates_iff]; intro τ
  refine ⟨integrable_sq_norm_sureMinEstimator_sub hK3 hS τ,
    integrable_sq_norm_sub_multivariateGaussian τ, ?_⟩
  let γ : Measure (EuclideanSpace ℝ (Fin K)) := multivariateGaussian τ S
  have hratio_le : ∫ x, ⟪x, S.toEuclideanLin x⟫ / ‖x‖ ^ 4 ∂γ ≤
      S.lambdaMax * ∫ x, (‖x‖ ^ 2)⁻¹ ∂γ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_inner_div_norm_pow_four hK3 hS S τ)
      ((integrable_inv_norm_sq_multivariateGaussian_of_posDef hK3 hS τ).const_mul S.lambdaMax)
      ?_
    filter_upwards [ae_ne_zero_multivariateGaussian_of_posDef (by omega : 1 ≤ K) hS τ] with x hx
    calc ⟪x, S.toEuclideanLin x⟫ / ‖x‖ ^ 4
        ≤ (S.lambdaMax * ‖x‖ ^ 2) / ‖x‖ ^ 4 := div_le_div_of_nonneg_right
          (inner_toEuclideanLin_le_lambdaMax_mul_norm_sq hS.isHermitian x)
          (pow_nonneg (norm_nonneg _) 4)
      _ = S.lambdaMax * (‖x‖ ^ 2)⁻¹ := by field_simp [(norm_pos_iff.mpr hx).ne']
  have hIpos : 0 < ∫ x : EuclideanSpace ℝ (Fin K), (‖x‖ ^ 2)⁻¹ ∂γ := by
    simpa [toEuclideanLin_one_apply, real_inner_self_eq_norm_sq] using
      integral_inv_inner_pos_of_posDef hK3 hS Matrix.PosDef.one τ
  rw [gaussianRisk_sureMinEstimator hK3 hS τ, gaussianRisk_id hS.posSemidef τ]
  have h1 := mul_le_mul_of_nonneg_left hratio_le (by linarith [hS.trace_pos] : 0 ≤ 4 * S.trace)
  have hneg : S.trace * (4 * S.lambdaMax - S.trace) < 0 :=
    mul_neg_of_pos_of_neg hS.trace_pos (by linarith)
  nlinarith [mul_neg_of_neg_of_pos hneg hIpos]

private lemma measure_ball_pos_of_posDef {K : ℕ} {S : Matrix (Fin K) (Fin K) ℝ}
    (hS : S.PosDef) (τ x : EuclideanSpace ℝ (Fin K)) {r : ℝ} (hr : 0 < r) :
    0 < (multivariateGaussian τ S) (Metric.ball x r) := by
  have hrange : LinearMap.range (Matrix.toEuclideanLin S) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro y; refine ⟨S⁻¹.toEuclideanLin y, ?_⟩
    simpa [Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hS.det_pos.ne' y
  have hsupp : (multivariateGaussian τ S).support = Set.univ := by
    rw [TauCeti.Probability.support_multivariateGaussian hS.posSemidef τ, hrange]; ext z; simp
  have hx : x ∈ (multivariateGaussian τ S).support := by rw [hsupp]; exact Set.mem_univ x
  rw [MeasureTheory.Measure.support_eq_forall_isOpen] at hx
  exact hx (Metric.ball x r) (Metric.mem_ball_self hr) Metric.isOpen_ball

/-- **Lemma 3 (Dimmery Domination, `eq:domCondition`, Appendix C)**: for `3 ≤ K` and positive
definite `S`, the condition `(1 / 2) * σ_max² * ((K - 2) * σ_max² + 4 * λ_max) ≤ ∑ k, S_{kk}²`
implies strict Gaussian risk domination of `dimmeryEstimator S` over `id`. -/
theorem dimmeryEstimator_dominates {K : ℕ} (hK : 3 ≤ K)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef)
    (hdom :
      (1 / 2 : ℝ) *
        (Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega : 0 < K)))
          fun k ↦ S k k) *
        (((K : ℝ) - 2) *
          (Finset.univ.sup'
            (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega : 0 < K)))
            fun k ↦ S k k) + 4 * S.lambdaMax) ≤ ∑ k : Fin K, (S k k) ^ 2) :
    Dominates S (dimmeryEstimator S) id := by
  have hK0 : 0 < K := by omega
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK0
  let smax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ S k k
  have hs_le (k : Fin K) : S k k ≤ smax := Finset.le_sup' (fun j ↦ S j j) (Finset.mem_univ k)
  have hs_pos (k : Fin K) : 0 < S k k := hS.diag_pos
  have hsmax_pos : 0 < smax := lt_of_lt_of_le (hs_pos ⟨0, hK0⟩) (hs_le ⟨0, hK0⟩)
  have hnum_le : ((K : ℝ) - 2) * smax ^ 2 + 4 * S.lambdaMax * smax -
      2 * (Matrix.diagonal S.diag ^ 2).trace ≤ 0 := by rw [trace_diagonal_diag_sq]; linarith
  let I : EuclideanSpace ℝ (Fin K) → ℝ := fun x ↦
    ((K : ℝ) - 2) ^ 2 / ‖x‖ ^ 4 * ⟪x, (Matrix.diagonal S.diag ^ 2).toEuclideanLin x⟫ +
      4 * ((K : ℝ) - 2) / ‖x‖ ^ 4 * ⟪x, (S * Matrix.diagonal S.diag).toEuclideanLin x⟫ -
      2 * ((K : ℝ) - 2) * (Matrix.diagonal S.diag ^ 2).trace / ‖x‖ ^ 2
  have hK2 : (0 : ℝ) < (K : ℝ) - 2 := by
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hI_nonpos {x : EuclideanSpace ℝ (Fin K)} (hx : x ≠ 0) : I x ≤ 0 := by
    have hSd_norm : ‖(Matrix.diagonal S.diag).toEuclideanLin x‖ ≤ smax * ‖x‖ := by
      have hsq : ‖(Matrix.diagonal S.diag).toEuclideanLin x‖ ^ 2 ≤ (smax * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow,
          EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [diagonal_diag_toEuclideanLin_apply, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hs_pos k).le (hs_le k) 2) (sq_nonneg _)
      nlinarith [norm_nonneg ((Matrix.diagonal S.diag).toEuclideanLin x),
        mul_nonneg hsmax_pos.le (norm_nonneg x)]
    have hq1 : ⟪x, (Matrix.diagonal S.diag ^ 2).toEuclideanLin x⟫ ≤ smax ^ 2 * ‖x‖ ^ 2 := by
      have hnorm : ‖(Matrix.diagonal S.diag).toEuclideanLin x‖ ^ 2 =
          ⟪x, (Matrix.diagonal S.diag ^ 2).toEuclideanLin x⟫ := by
        rw [inner_toEuclideanLin_self_eq, Matrix.diagonal_transpose, ← sq]
      rw [← hnorm]; nlinarith [norm_nonneg ((Matrix.diagonal S.diag).toEuclideanLin x)]
    have hq2 : ⟪x, (S * Matrix.diagonal S.diag).toEuclideanLin x⟫ ≤
        S.lambdaMax * smax * ‖x‖ ^ 2 := by
      calc ⟪x, (S * Matrix.diagonal S.diag).toEuclideanLin x⟫
          = ⟪x, S.toEuclideanLin ((Matrix.diagonal S.diag).toEuclideanLin x)⟫ := by
            rw [toEuclideanLin_mul_apply]
        _ ≤ ‖x‖ * ‖S.toEuclideanLin ((Matrix.diagonal S.diag).toEuclideanLin x)‖ :=
            le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
        _ ≤ ‖x‖ * (S.lambdaMax * ‖(Matrix.diagonal S.diag).toEuclideanLin x‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_lambdaMax_mul_norm hS.posSemidef _)
              (norm_nonneg _)
        _ ≤ ‖x‖ * (S.lambdaMax * (smax * ‖x‖)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSd_norm hS.posSemidef.lambdaMax_nonneg) (norm_nonneg _)
        _ = S.lambdaMax * smax * ‖x‖ ^ 2 := by ring
    have hnum_x :
        ((K : ℝ) - 2) ^ 2 * ⟪x, (Matrix.diagonal S.diag ^ 2).toEuclideanLin x⟫ +
          4 * ((K : ℝ) - 2) * ⟪x, (S * Matrix.diagonal S.diag).toEuclideanLin x⟫ -
          2 * ((K : ℝ) - 2) * (Matrix.diagonal S.diag ^ 2).trace * ‖x‖ ^ 2 ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_left hq1 (sq_nonneg ((K : ℝ) - 2))
      have h2 := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ 4 * ((K : ℝ) - 2))
      have h3 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK2.le (sq_nonneg ‖x‖)) hnum_le
      linarith
    have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    rw [show I x = (((K : ℝ) - 2) ^ 2 * ⟪x, (Matrix.diagonal S.diag ^ 2).toEuclideanLin x⟫ +
        4 * ((K : ℝ) - 2) * ⟪x, (S * Matrix.diagonal S.diag).toEuclideanLin x⟫ -
        2 * ((K : ℝ) - 2) * (Matrix.diagonal S.diag ^ 2).trace * ‖x‖ ^ 2) / ‖x‖ ^ 4 from by
      dsimp [I]; rw [show ‖x‖ ^ 4 = ‖x‖ ^ 2 * ‖x‖ ^ 2 by ring]; field_simp [hx2]]
    exact div_nonpos_of_nonpos_of_nonneg hnum_x (pow_nonneg (norm_nonneg x) 4)
  have hexists_neg : ∃ k : Fin K, I (EuclideanSpace.single k 1) < 0 := by
    have hsum_val : ∑ k : Fin K, I (EuclideanSpace.single k 1) =
        -((K : ℝ) - 2) ^ 2 * ∑ k : Fin K, (S k k) ^ 2 := by
      have hterm (k : Fin K) : I (EuclideanSpace.single k 1) =
          ((K : ℝ) - 2) * (((K : ℝ) + 2) * (S k k) ^ 2 -
            2 * (Matrix.diagonal S.diag ^ 2).trace) := by
        have h1 : ⟪EuclideanSpace.single k (1 : ℝ),
            (Matrix.diagonal S.diag ^ 2).toEuclideanLin (EuclideanSpace.single k 1)⟫ =
            (S k k) ^ 2 := by
          rw [inner_single_toEuclideanLin, sq, Matrix.mul_apply]
          simp [Matrix.diagonal_apply, Matrix.diag_apply, sq]
        have h2 : ⟪EuclideanSpace.single k (1 : ℝ),
            (S * Matrix.diagonal S.diag).toEuclideanLin (EuclideanSpace.single k 1)⟫ =
            (S k k) ^ 2 := by
          rw [inner_single_toEuclideanLin, Matrix.mul_apply]
          simp [Matrix.diagonal_apply, Matrix.diag_apply, sq]
        dsimp [I]; rw [h1, h2, PiLp.norm_single]; norm_num; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, trace_diagonal_diag_sq,
        Fintype.card_fin]
      ring
    have hsum_neg : ∑ k : Fin K, I (EuclideanSpace.single k 1) < 0 := by
      have hsq_sum : 0 < ∑ k : Fin K, (S k k) ^ 2 :=
        Finset.sum_pos (fun k _ ↦ pow_pos (hs_pos k) 2) Finset.univ_nonempty
      rw [hsum_val]; nlinarith [pow_pos hK2 2]
    by_contra h; push Not at h
    linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ h k]
  obtain ⟨k₀, hk₀⟩ := hexists_neg
  let x₀ : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single k₀ 1
  have hI_cont : ContinuousAt I x₀ := by
    have hx₀_norm : ‖x₀‖ ≠ 0 := by simp [x₀, PiLp.norm_single]
    have hcont1 := continuous_toEuclideanLin (Matrix.diagonal S.diag ^ 2)
    have hcont2 := continuous_toEuclideanLin (S * Matrix.diagonal S.diag)
    dsimp [I]; fun_prop (disch := simp [hx₀_norm])
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hI_cont (-I x₀ / 2) (by linarith)
  rw [dominates_iff]; intro τ
  refine ⟨integrable_sq_norm_dimmeryEstimator_sub hK hS τ,
    integrable_sq_norm_sub_multivariateGaussian τ, ?_⟩
  let γ : Measure (EuclideanSpace ℝ (Fin K)) := multivariateGaussian τ S
  have hI_int : Integrable I γ := by
    rw [show I = fun x ↦
        ((K : ℝ) - 2) ^ 2 * (⟪x, (Matrix.diagonal S.diag ^ 2).toEuclideanLin x⟫ / ‖x‖ ^ 4) +
          4 * ((K : ℝ) - 2) * (⟪x, (S * Matrix.diagonal S.diag).toEuclideanLin x⟫ / ‖x‖ ^ 4) -
          2 * ((K : ℝ) - 2) * (Matrix.diagonal S.diag ^ 2).trace * (‖x‖ ^ 2)⁻¹
      from funext fun x ↦ by dsimp [I]; ring]
    exact (((integrable_inner_div_norm_pow_four hK hS (Matrix.diagonal S.diag ^ 2) τ).const_mul
        (((K : ℝ) - 2) ^ 2)).add
      ((integrable_inner_div_norm_pow_four hK hS (S * Matrix.diagonal S.diag) τ).const_mul
        (4 * ((K : ℝ) - 2)))).sub
      ((integrable_inv_norm_sq_multivariateGaussian_of_posDef hK hS τ).const_mul
        (2 * ((K : ℝ) - 2) * (Matrix.diagonal S.diag ^ 2).trace))
  have hnegI_nn : ∀ᵐ x ∂γ, 0 ≤ -I x := by
    filter_upwards [ae_ne_zero_multivariateGaussian_of_posDef (by omega : 1 ≤ K) hS τ] with x hx
    linarith [hI_nonpos hx]
  have hnegI_pos : 0 < ∫ x, -I x ∂γ := by
    let B := Metric.ball x₀ r
    have hB_pos : 0 < γ B := measure_ball_pos_of_posDef hS τ x₀ hr
    have hB_real : 0 < (γ B).toReal := ENNReal.toReal_pos hB_pos.ne' (measure_ne_top γ B)
    have hmono : ∫ x in B, (-I x₀ / 2) ∂γ ≤ ∫ x in B, -I x ∂γ :=
      setIntegral_mono_on (integrableOn_const (C := -I x₀ / 2) (hs := measure_ne_top γ B))
        hI_int.neg.integrableOn Metric.isOpen_ball.measurableSet fun x hx ↦ by
        have hd := hball hx; rw [Real.dist_eq, abs_lt] at hd; linarith
    have hset := setIntegral_le_integral hI_int.neg hnegI_nn (s := B)
    change ∫ x in B, -I x ∂γ ≤ ∫ x, -I x ∂γ at hset
    have hconst : ∫ x in B, (-I x₀ / 2) ∂γ = (-I x₀ / 2) * (γ B).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    linarith [mul_pos (by linarith : 0 < -I x₀ / 2) hB_real]
  rw [gaussianRisk_dimmeryEstimator hK hS τ, gaussianRisk_id hS.posSemidef τ]
  have hint_neg : ∫ x, I x ∂γ < 0 := by have := integral_neg I (μ := γ); linarith
  linarith

private lemma smax_lt_lambdaMax_trialCovMatrix_two {V n : Fin 3 → ℝ} (hV0 : 0 < V 0)
    (hVpos : ∀ k : Fin 2, 0 < V k.succ) (hn : ∀ k : Fin 3, 0 < n k) :
    Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦ trialCovMatrix V n k k) <
      (trialCovMatrix V n).lambdaMax := by
  have hS : (trialCovMatrix V n).PosDef := posDef_trialCovMatrix hV0.le hVpos hn
  let smax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin 2 ↦ trialCovMatrix V n k k
  obtain ⟨k₀, _, hk₀⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin 2)) (fun k ↦ trialCovMatrix V n k k)
  have hk₀' : smax = trialCovMatrix V n k₀ k₀ := hk₀
  let k₁ : Fin 2 := 1 - k₀
  have hne : k₀ ≠ k₁ := by fin_cases k₀ <;> decide
  let off : ℝ := V 0 / n 0
  have hoff : 0 < off := div_pos hV0 (hn 0)
  have hs_pos (k : Fin 2) : 0 < trialCovMatrix V n k k := hS.diag_pos
  have hsmax_pos : 0 < smax := by rw [hk₀']; exact hs_pos k₀
  let t : ℝ := off / (smax + 1)
  have ht : 0 < t := div_pos hoff (by linarith)
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single k₀ 1 + t • EuclideanSpace.single k₁ 1
  have hv_norm : ‖v‖ ^ 2 = 1 + t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases k₀ <;> simp [v, k₁]; ring
  have hv_quad :
      ⟪v, (trialCovMatrix V n).toEuclideanLin v⟫ =
        smax + 2 * t * off + t ^ 2 * trialCovMatrix V n k₁ k₁ := by
    have h00 := inner_single_toEuclideanLin (trialCovMatrix V n) k₀ k₀
    have h11 := inner_single_toEuclideanLin (trialCovMatrix V n) k₁ k₁
    have h01 : ⟪EuclideanSpace.single k₀ (1 : ℝ),
        (trialCovMatrix V n).toEuclideanLin (EuclideanSpace.single k₁ 1)⟫ = off := by
      rw [inner_single_toEuclideanLin, trialCovMatrix_offDiag V n hne]
    have h10 : ⟪EuclideanSpace.single k₁ (1 : ℝ),
        (trialCovMatrix V n).toEuclideanLin (EuclideanSpace.single k₀ 1)⟫ = off := by
      rw [inner_single_toEuclideanLin, trialCovMatrix_offDiag V n hne.symm]
    simp only [v, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, h00, h11, h01, h10, ← hk₀']
    ring
  have hgap : smax * ‖v‖ ^ 2 < ⟪v, (trialCovMatrix V n).toEuclideanLin v⟫ := by
    rw [hv_norm, hv_quad]
    have hle_diff : smax - trialCovMatrix V n k₁ k₁ < smax + 1 := by linarith [hs_pos k₁]
    have ht_bound : t * (smax - trialCovMatrix V n k₁ k₁) < 2 * off := by
      calc t * (smax - trialCovMatrix V n k₁ k₁)
          < t * (smax + 1) := mul_lt_mul_of_pos_left hle_diff ht
        _ = off := div_mul_cancel₀ _ (by linarith)
        _ < 2 * off := by linarith
    nlinarith
  have hray := inner_toEuclideanLin_le_lambdaMax_mul_norm_sq hS.isHermitian v
  nlinarith [show 0 < ‖v‖ ^ 2 by rw [hv_norm]; positivity]

/-- **Lemma 3 specialized to `trialCovMatrix`**: for `1 ≤ K` and `0 < V 0`, `eq:domCondition`
already prevents `K = 1` and `K = 2` (since `max_k σ_k² < (trialCovMatrix V n).lambdaMax` at
`K = 2`), forcing `3 ≤ K` and strict domination of `dimmeryEstimator (trialCovMatrix V n)` over
`id`. -/
theorem dimmeryEstimator_dominates_trialCovMatrix {K : ℕ} (hK : 1 ≤ K)
    {V n : Fin (K + 1) → ℝ} (hV0 : 0 < V 0) (hVpos : ∀ k : Fin K, 0 < V k.succ)
    (hn : ∀ k : Fin (K + 1), 0 < n k)
    (hdom :
      (1 / 2 : ℝ) *
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
          fun k ↦ trialCovMatrix V n k k) *
        (((K : ℝ) - 2) *
          (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
            fun k ↦ trialCovMatrix V n k k) +
          4 * (trialCovMatrix V n).lambdaMax) ≤ ∑ k : Fin K, (trialCovMatrix V n k k) ^ 2) :
    Dominates (trialCovMatrix V n) (dimmeryEstimator (trialCovMatrix V n)) id := by
  have hS : (trialCovMatrix V n).PosDef := posDef_trialCovMatrix hV0.le hVpos hn
  have hK3 : 3 ≤ K := by
    by_contra hlt
    have hK12 : K = 1 ∨ K = 2 := by omega
    rcases hK12 with rfl | rfl
    · have hs_pos : 0 < trialCovMatrix V n 0 0 := hS.diag_pos
      have hsmax_eq :
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
            (fun k ↦ trialCovMatrix V n k k) = trialCovMatrix V n 0 0 := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun k _ ↦ by rw [Fin.eq_zero k]
        · exact Finset.le_sup' (fun k ↦ trialCovMatrix V n k k) (Finset.mem_univ 0)
      have hlam : trialCovMatrix V n 0 0 ≤ (trialCovMatrix V n).lambdaMax :=
        diag_le_lambdaMax hS.isHermitian 0
      simp only [hsmax_eq, Nat.cast_one, Fin.sum_univ_one] at hdom
      nlinarith
    · let smax : ℝ :=
        Finset.univ.sup' Finset.univ_nonempty fun k : Fin 2 ↦ trialCovMatrix V n k k
      have hs_pos (k : Fin 2) : 0 < trialCovMatrix V n k k := hS.diag_pos
      have hsmax_pos : 0 < smax := lt_of_lt_of_le (hs_pos 0)
        (Finset.le_sup' (fun k ↦ trialCovMatrix V n k k) (Finset.mem_univ 0))
      have hsum_le : ∑ k : Fin 2, (trialCovMatrix V n k k) ^ 2 ≤ 2 * smax ^ 2 := by
        have h0 := pow_le_pow_left₀ (hs_pos 0).le
          (Finset.le_sup' (fun k ↦ trialCovMatrix V n k k) (Finset.mem_univ 0)) 2
        have h1 := pow_le_pow_left₀ (hs_pos 1).le
          (Finset.le_sup' (fun k ↦ trialCovMatrix V n k k) (Finset.mem_univ 1)) 2
        rw [Fin.sum_univ_two]; linarith
      have hsmax_eq :
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
            (fun k ↦ trialCovMatrix V n k k) = smax := rfl
      simp only [hsmax_eq, Nat.cast_ofNat, sub_self, zero_mul, zero_add] at hdom
      have hlam_lt := smax_lt_lambdaMax_trialCovMatrix_two hV0 hVpos hn
      nlinarith
  exact dimmeryEstimator_dominates hK3 hS hdom

/-- **Counterexample at `K = 2` for general `S`**: at `S = 1 : Matrix (Fin 2) (Fin 2) ℝ`, `S` is
positive definite and satisfies `eq:domCondition`, yet `dimmeryEstimator 1 = id` and does not
strictly dominate `id`. -/
theorem dimmery_domination_counterexample_card_two :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    S.PosDef ∧
      (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun k ↦ S k k) *
        (((2 : ℝ) - 2) * (Finset.univ.sup' Finset.univ_nonempty fun k ↦ S k k) +
          4 * S.lambdaMax) ≤ ∑ k : Fin 2, (S k k) ^ 2 ∧
      dimmeryEstimator S = id ∧
      ¬ Dominates S (dimmeryEstimator S) id := by
  intro S
  have hS : S.PosDef := Matrix.PosDef.one
  have hsmax : (Finset.univ.sup' Finset.univ_nonempty fun k ↦ S k k) = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun k _ ↦ by simp [S]
    · simp [S]
  have hlam : S.lambdaMax = 1 := by
    apply le_antisymm
    · refine lambdaMax_le_of_forall_inner_le hS.isHermitian (by omega) fun x ↦ ?_; simp [S]
    · simp [S]
  have hid : dimmeryEstimator S = id := by funext x; ext k; simp [dimmeryEstimator_apply]
  refine ⟨hS, ?_, hid, fun hdom ↦ ?_⟩
  · rw [hsmax, hlam]; simp [S]; norm_num
  · have hlt := hdom.gaussianRisk_lt 0; rw [hid] at hlt; exact lt_irrefl _ hlt

end RiskAndDominance

end Papers.arxiv_2602_07404

end
