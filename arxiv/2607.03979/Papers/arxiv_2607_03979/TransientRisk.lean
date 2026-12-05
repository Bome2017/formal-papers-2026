module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "What R₀ Deletes:
Eigenvectors, Non-Normality, and the Social Content of the Basic Reproduction Number",
arXiv:2607.03979 (v1), https://arxiv.org/abs/2607.03979. Original paper copyright (c) 2026
Fabio Sanchez, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/
public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2607_03979.Defs

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Non-Normality, Transient Amplification, and Normalized Departure from Normality

Single-generation worst-case amplification, reactivity, radiality versus normality, the two-group
transient-surge caricature, and the Frobenius-normalized departure from normality for structured
next-generation operators, formalizing Sections 5 and 6 and Table 1 of Fabio Sanchez, *What $R_0$
Deletes: Eigenvectors, Non-Normality, and the Social Content of the Basic Reproduction Number*
(`arXiv:2607.03979v1`).

## Main declarations

* Largest singular value and reactivity: `maxSingularValue`,
  `maxSingularValue_eq_singularValues_zero`, `sq_maxSingularValue_eq_eigenvalues₀`,
  `vecNorm_mulVec_le_maxSingularValue_mul`, `exists_unit_vecNorm_mulVec_eq_maxSingularValue`,
  `isGreatest_vecNorm_mulVec_unit`, `reactivityGap`, `reactivityRatio`,
  `basicReproductionNumber_le_maxSingularValue`,
  `maxSingularValue_eq_basicReproductionNumber_of_isStarNormal`.
* Radiality versus normality: `radialNonNormalMatrix`, `subcriticalRadialNonNormalMatrix`,
  `not_isStarNormal_radialNonNormalMatrix`, `not_isStarNormal_subcriticalRadialNonNormalMatrix`,
  `maxSingularValue_eq_basicReproductionNumber_iff_isStarNormal_of_card_le_two`,
  `maxSingularValue_eq_basicReproductionNumber_iff_of_isIrreducible`,
  `burdenVec_eq_sourceVec_of_maxSingularValue_eq`,
  `operatorConditionNumber_eq_one_of_maxSingularValue_eq`,
  `maxSingularValue_susceptibilityNextGen_eq_iff_isStarNormal`.
* Two-group transient-surge caricature: `transientCaricature`,
  `basicReproductionNumber_transientCaricature`, `tendsto_pow_transientCaricature`,
  `eigConditionNumber_transientCaricature`, `lt_eigConditionNumber_transientCaricature`,
  `lt_maxSingularValue_transientCaricature`, `lt_reactivityRatio_transientCaricature`,
  `sum_transientCaricature_gen_zero`, `sum_transientCaricature_gen_one`,
  `sum_transientCaricature_gen_two`, `sum_transientCaricature_gen_three`.
* Normalized departure from normality: `normalizedNormalityDeparture`,
  `normalizedNormalityDeparture_eq_frobenius`, `normalizedNormalityDeparture_nonneg`,
  `normalizedNormalityDeparture_le_one`, `normalizedNormalityDeparture_smul`,
  `normalizedNormalityDeparture_eq_zero_iff_isStarNormal`.

## Source correspondence

* Section 5 (`\label{sec:transient}`), Eq. (7) and Table 1 (`\label{tab:defs}`):
  `maxSingularValue`, `reactivityGap`, `reactivityRatio`,
  `basicReproductionNumber_le_maxSingularValue`,
  `maxSingularValue_eq_basicReproductionNumber_of_isStarNormal`.
* Section 5 (`\label{sec:transient}`), caricature: `transientCaricature` and its trajectory APIs.
* Section 6 (`\label{sec:empirical}`) and Table 1 (`\label{tab:defs}`):
  `normalizedNormalityDeparture` and its Frobenius, range, scale-invariance, and normality APIs.

## Formalization notes

* Section 5 (`\label{sec:transient}`): $\sigma_{\max}(K) = \|K\|_2 \ge \rho(K)$ holds for all `K`
  and normality implies equality (`maxSingularValue_eq_basicReproductionNumber_of_isStarNormal`),
  but the converse fails for $|n| \ge 3$ even on strictly positive irreducible matrices
  (`radialNonNormalMatrix`, `subcriticalRadialNonNormalMatrix`). Equivalence holds for $|n| \le 2$
  (`maxSingularValue_eq_basicReproductionNumber_iff_isStarNormal_of_card_le_two`) and for all
  symmetric-contact operators (`maxSingularValue_susceptibilityNextGen_eq_iff_isStarNormal`), while
  irreducible $K$ satisfy `maxSingularValue_eq_basicReproductionNumber_iff_of_isIrreducible`.
-/

public section
open Filter Polynomial
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2607_03979.EpidemicEigenstructure

/-! ### 1. Largest singular value $\sigma_{\max}(K) = \|K\|_2$, reactivity, and spectral bound -/
section MaxSingularValueAndReactivity
variable {n : Type*} [Fintype n]

/-- Largest singular value $\sigma_{\max}(K) = \|K\|_2$ of a real square matrix `K`, defined as the
operator norm of `K` acting on `EuclideanSpace ℝ n`. -/
noncomputable def maxSingularValue (K : Matrix n n ℝ) : ℝ :=
  ‖((WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap ∘ₗ
      K.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap).toContinuousLinearMap‖
theorem maxSingularValue_def (K : Matrix n n ℝ) :
    maxSingularValue K =
      ‖((WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap ∘ₗ
          K.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap).toContinuousLinearMap‖ := by
  rfl
open scoped Matrix.Norms.L2Operator in
theorem maxSingularValue_eq_l2_opNorm [DecidableEq n] (K : Matrix n n ℝ) :
    maxSingularValue K = ‖K‖ := by rfl
/-- `maxSingularValue K` equals the operator norm of `Matrix.toEuclideanCLM (𝕜 := ℝ) K`. -/
theorem maxSingularValue_eq_norm_toEuclideanCLM [DecidableEq n] (K : Matrix n n ℝ) :
    maxSingularValue K = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) K‖ := by rfl
/-- The largest singular value of any real square matrix is nonnegative. -/
@[simp, grind .] theorem maxSingularValue_nonneg (K : Matrix n n ℝ) : 0 ≤ maxSingularValue K := by
  rw [maxSingularValue_def]; exact norm_nonneg _
/-- The largest singular value of the zero matrix is `0`. -/
@[simp, grind =] theorem maxSingularValue_zero : maxSingularValue (0 : Matrix n n ℝ) = 0 := by
  classical rw [maxSingularValue_eq_norm_toEuclideanCLM, map_zero, norm_zero]
/-- Homogeneous scaling `maxSingularValue (c • K) = |c| * maxSingularValue K`. -/
theorem maxSingularValue_smul (c : ℝ) (K : Matrix n n ℝ) :
    maxSingularValue (c • K) = |c| * maxSingularValue K := by
  classical
  rw [maxSingularValue_eq_norm_toEuclideanCLM, maxSingularValue_eq_norm_toEuclideanCLM, map_smul,
    norm_smul, Real.norm_eq_abs]
open scoped Matrix.Norms.L2Operator in
/-- Transpose invariance `maxSingularValue Kᵀ = maxSingularValue K`. -/
@[simp, grind =] theorem maxSingularValue_transpose (K : Matrix n n ℝ) :
    maxSingularValue Kᵀ = maxSingularValue K := by
  classical
  rw [maxSingularValue_eq_l2_opNorm, maxSingularValue_eq_l2_opNorm,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
/-- Identification of `maxSingularValue K` with `(Matrix.toEuclideanLin K).singularValues 0`. -/
theorem maxSingularValue_eq_singularValues_zero [DecidableEq n] (K : Matrix n n ℝ) :
    maxSingularValue K = (Matrix.toEuclideanLin K).singularValues 0 :=
  (Matrix.toEuclideanLin K).norm_toContinuousLinearMap_eq_singularValues_zero
open scoped Matrix.Norms.L2Operator in
/-- On a nonempty finite index type, `maxSingularValue K ^ 2` equals the largest eigenvalue of the
Gram matrix $K^{\top} K$. -/
theorem sq_maxSingularValue_eq_eigenvalues₀ [Nonempty n] [DecidableEq n] (K : Matrix n n ℝ) :
    maxSingularValue K ^ 2 =
      (Matrix.isHermitian_conjTranspose_mul_self K).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self K
/-- Single-generation amplification bound `vecNorm (K *ᵥ x) ≤ maxSingularValue K * vecNorm x`. -/
theorem vecNorm_mulVec_le_maxSingularValue_mul (K : Matrix n n ℝ) (x : n → ℝ) :
    vecNorm (K *ᵥ x) ≤ maxSingularValue K * vecNorm x := by
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    ((WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap ∘ₗ
      K.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap).toContinuousLinearMap
  have hTx : T (WithLp.toLp 2 x) = WithLp.toLp 2 (K *ᵥ x) := rfl
  rw [vecNorm_def, vecNorm_def, maxSingularValue_def, ← hTx]; exact T.le_opNorm (WithLp.toLp 2 x)
/-- Upper bound criterion for `maxSingularValue K` from pointwise Euclidean amplification. -/
theorem maxSingularValue_le_of_forall_vecNorm_mulVec_le {K : Matrix n n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : n → ℝ, vecNorm (K *ᵥ x) ≤ C * vecNorm x) : maxSingularValue K ≤ C := by
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    ((WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap ∘ₗ
      K.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap).toContinuousLinearMap
  rw [maxSingularValue_def]; refine T.opNorm_le_bound hC fun u ↦ ?_
  have hu := h u.ofLp; rwa [vecNorm_def, vecNorm_def] at hu
open scoped Matrix.Norms.L2Operator in
/-- On a nonempty finite type, some unit vector attains `vecNorm (K *ᵥ x) = maxSingularValue K`. -/
theorem exists_unit_vecNorm_mulVec_eq_maxSingularValue [Nonempty n] (K : Matrix n n ℝ) :
    ∃ x : n → ℝ, vecNorm x = 1 ∧ vecNorm (K *ᵥ x) = maxSingularValue K := by
  classical
  obtain ⟨v, hv_norm, _, hKv⟩ := K.exists_unit_eigenvector_conjTranspose_mul_self
  exact ⟨v.ofLp, by rw [vecNorm_def]; exact hv_norm,
    by rw [vecNorm_def, maxSingularValue_eq_l2_opNorm]; exact hKv⟩
/-- Variational characterization of `maxSingularValue K` as the greatest single-generation Euclidean
amplification over unit initial introductions. -/
theorem isGreatest_vecNorm_mulVec_unit [Nonempty n] (K : Matrix n n ℝ) :
    IsGreatest {r : ℝ | ∃ x : n → ℝ, vecNorm x = 1 ∧ vecNorm (K *ᵥ x) = r}
      (maxSingularValue K) := by
  refine ⟨exists_unit_vecNorm_mulVec_eq_maxSingularValue K, ?_⟩
  rintro _ ⟨x, hx1, rfl⟩
  simpa only [hx1, mul_one] using vecNorm_mulVec_le_maxSingularValue_mul K x

/-- Reactivity gap $\sigma_{\max}(K) - R_0 = \|K\|_2 - \rho(K)$ of a next-generation matrix `K`. -/
noncomputable def reactivityGap (K : Matrix n n ℝ) : ℝ :=
  maxSingularValue K - basicReproductionNumber K
theorem reactivityGap_def (K : Matrix n n ℝ) :
    reactivityGap K = maxSingularValue K - basicReproductionNumber K := by rfl
/-- Reactivity ratio $\sigma_{\max}(K) / R_0 = \|K\|_2 / \rho(K)$ of a next-generation matrix `K`.
-/
noncomputable def reactivityRatio (K : Matrix n n ℝ) : ℝ :=
  maxSingularValue K / basicReproductionNumber K
theorem reactivityRatio_def (K : Matrix n n ℝ) :
    reactivityRatio K = maxSingularValue K / basicReproductionNumber K := by rfl

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_map_ofReal [DecidableEq n] (K : Matrix n n ℝ) :
    ‖K.map Complex.ofReal‖ = maxSingularValue K := by
  let Kℂ : Matrix n n ℂ := K.map Complex.ofReal
  refine le_antisymm ?_ ?_
  · rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (maxSingularValue_nonneg K) fun z ↦ ?_
    let x : n → ℝ := fun j ↦ (z.ofLp j).re; let y : n → ℝ := fun j ↦ (z.ofLp j).im
    have hz_sq : ‖z‖ ^ 2 = vecNorm x ^ 2 + vecNorm y ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, vecNorm_sq, vecNorm_sq, dotProduct, dotProduct,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hKz_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Kℂ z‖ ^ 2 =
        vecNorm (K *ᵥ x) ^ 2 + vecNorm (K *ᵥ y) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, vecNorm_sq, vecNorm_sq, dotProduct, dotProduct,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : ((Matrix.toEuclideanCLM (𝕜 := ℂ) Kℂ z).ofLp i).re = (K *ᵥ x) i := by
        simp [Kℂ, x, Matrix.mulVec, dotProduct, Complex.re_sum]
      have him : ((Matrix.toEuclideanCLM (𝕜 := ℂ) Kℂ z).ofLp i).im = (K *ᵥ y) i := by
        simp [Kℂ, y, Matrix.mulVec, dotProduct, Complex.im_sum]
      rw [show ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) Kℂ z) i‖ ^ 2 =
        Complex.normSq ((Matrix.toEuclideanCLM (𝕜 := ℂ) Kℂ z).ofLp i) from
          (Complex.normSq_eq_norm_sq _).symm, Complex.normSq_apply, hre, him]
    have hx := pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_mulVec_le_maxSingularValue_mul K x) 2
    have hy := pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_mulVec_le_maxSingularValue_mul K y) 2
    rw [mul_pow] at hx hy
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (maxSingularValue_nonneg K) (norm_nonneg _))).mp ?_
    rw [hKz_sq, mul_pow, hz_sq]; linarith
  · rw [maxSingularValue_eq_norm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Kℂ) fun v ↦ ?_
    let vℂ : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j ↦ (v.ofLp j : ℂ))
    have hv_norm : ‖vℂ‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [vℂ]
    have hKv_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) K v‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Kℂ vℂ‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) K v).ofLp i‖ ^ 2 =
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) Kℂ vℂ).ofLp i‖ ^ 2
        rw [show (Matrix.toEuclideanCLM (𝕜 := ℂ) Kℂ vℂ).ofLp i =
          (((Matrix.toEuclideanCLM (𝕜 := ℝ) K v).ofLp i : ℝ) : ℂ) by
            simp [Kℂ, vℂ, Matrix.mulVec, dotProduct], Complex.norm_real]
    rw [hKv_norm, ← hv_norm, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ) Kℂ).le_opNorm vℂ

private lemma mem_spectrum_iff_eval_charpoly_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (z : ℂ) : z ∈ spectrum ℂ A ↔ eval z A.charpoly = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.eval_charpoly]
  rfl

private lemma norm_le_basicReproductionNumber_of_mem_spectrum [DecidableEq n] {K : Matrix n n ℝ}
    {z : ℂ} (hz : z ∈ spectrum ℂ (K.map Complex.ofReal)) : ‖z‖ ≤ basicReproductionNumber K := by
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (K.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (w : ℂ) (_ : w ∈ spectrum ℂ _) ↦ (‖w‖₊ : ℝ≥0∞)) z hz
  rw [spectralRadius_eq_ofReal_basicReproductionNumber, ENNReal.coe_nnreal_eq, coe_nnNorm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (basicReproductionNumber_nonneg K)).mp hle

private lemma isStarNormal_map_ofReal_iff (K : Matrix n n ℝ) :
    IsStarNormal (K.map Complex.ofReal) ↔ IsStarNormal K := by
  let Kℂ : Matrix n n ℂ := K.map Complex.ofReal
  have hstar : star Kℂ = (star K).map Complex.ofReal := by
    ext i j; simp [Kℂ, Matrix.star_eq_conjTranspose]
  have hmul (A B : Matrix n n ℝ) :
      A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  rw [isStarNormal_iff, isStarNormal_iff, commute_iff_eq, commute_iff_eq, hstar, hmul, hmul]
  exact ⟨fun h ↦ by ext i j; exact Complex.ofReal_injective (congrFun (congrFun h i) j),
    fun h ↦ by rw [h]⟩

open scoped Matrix.Norms.L2Operator in
/-- Worst-case single-generation amplification dominates the basic reproduction number:
$\rho(K) \le \sigma_{\max}(K)$ for every real square matrix `K`. -/
theorem basicReproductionNumber_le_maxSingularValue (K : Matrix n n ℝ) :
    basicReproductionNumber K ≤ maxSingularValue K := by
  classical
  have hsrad : spectralRadius ℂ (K.map Complex.ofReal) ≤ ENNReal.ofReal (maxSingularValue K) := by
    rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun z hz ↦ ?_
    rw [spectrum.mem_iff] at hz
    have hdet : (algebraMap ℂ (Matrix n n ℂ) z - K.map Complex.ofReal).det = 0 := by
      rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have heig : K.map Complex.ofReal *ᵥ v = z • v := (sub_eq_zero.mp <| by
      simpa [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec] using hv_ker).symm
    let u : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)
    have hKu : Matrix.toEuclideanCLM (𝕜 := ℂ) (K.map Complex.ofReal) u = z • u :=
      congrArg (WithLp.toLp 2) heig
    have hnorm_le : ‖z‖ * ‖u‖ ≤ maxSingularValue K * ‖u‖ := by
      rw [← norm_smul, ← hKu, ← l2_opNorm_map_ofReal K, ← Matrix.l2_opNorm_toEuclideanCLM]
      exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (K.map Complex.ofReal)).le_opNorm u
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right hnorm_le hu_pos)
  rw [spectralRadius_eq_ofReal_basicReproductionNumber] at hsrad
  exact (ENNReal.ofReal_le_ofReal_iff (maxSingularValue_nonneg K)).mp hsrad
/-- The reactivity gap $\sigma_{\max}(K) - R_0$ is nonnegative for every real square matrix `K`. -/
@[simp, grind .] theorem reactivityGap_nonneg (K : Matrix n n ℝ) : 0 ≤ reactivityGap K := by
  rw [reactivityGap_def]; exact sub_nonneg.mpr (basicReproductionNumber_le_maxSingularValue K)
/-- Whenever `0 < basicReproductionNumber K`, `1 ≤ reactivityRatio K`. -/
theorem one_le_reactivityRatio {K : Matrix n n ℝ} (hK : 0 < basicReproductionNumber K) :
    1 ≤ reactivityRatio K := by
  rw [reactivityRatio_def, one_le_div hK]; exact basicReproductionNumber_le_maxSingularValue K

open scoped Matrix.Norms.L2Operator in
/-- Every normal real square matrix satisfies $\sigma_{\max}(K) = \rho(K)$. -/
theorem maxSingularValue_eq_basicReproductionNumber_of_isStarNormal {K : Matrix n n ℝ}
    (hK : IsStarNormal K) : maxSingularValue K = basicReproductionNumber K := by
  classical
  refine le_antisymm ?_ (basicReproductionNumber_le_maxSingularValue K)
  let Kℂ : Matrix n n ℂ := K.map Complex.ofReal
  obtain ⟨U, hU, d, hd⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star Kℂ).mp
      ((isStarNormal_map_ofReal_iff K).mpr hK)
  let Uu : unitary (Matrix n n ℂ) := ⟨U, hU⟩
  let Uu' : unitary (Matrix n n ℂ) := ⟨star U, Unitary.star_mem hU⟩
  have hnorm_eq : ‖Kℂ‖ = ‖d‖ := by
    rw [hd, show U * Matrix.diagonal d * star U =
      (Uu : Matrix n n ℂ) * Matrix.diagonal d * (Uu' : Matrix n n ℂ) from rfl,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  rw [← l2_opNorm_map_ofReal, hnorm_eq]
  refine (pi_norm_le_iff_of_nonneg (basicReproductionNumber_nonneg K)).mpr fun i ↦ ?_
  have hchar : Kℂ.charpoly = ∏ j : n, (X - C (d j)) := by
    rw [hd, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
      Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.mul_one, Matrix.charpoly_diagonal]
  have heval : eval (d i) Kℂ.charpoly = 0 := by
    rw [hchar, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  exact norm_le_basicReproductionNumber_of_mem_spectrum
    ((mem_spectrum_iff_eval_charpoly_eq_zero Kℂ (d i)).mpr heval)
/-- For any normal real square matrix `K`, `reactivityGap K = 0`. -/
theorem reactivityGap_eq_zero_of_isStarNormal {K : Matrix n n ℝ} (hK : IsStarNormal K) :
    reactivityGap K = 0 := by
  rw [reactivityGap_def, maxSingularValue_eq_basicReproductionNumber_of_isStarNormal hK, sub_self]
/-- For any normal real square matrix `K` with `0 < basicReproductionNumber K`,
`reactivityRatio K = 1`. -/
theorem reactivityRatio_eq_one_of_isStarNormal {K : Matrix n n ℝ} (hK : IsStarNormal K)
    (hρ : 0 < basicReproductionNumber K) : reactivityRatio K = 1 := by
  rw [reactivityRatio_def, maxSingularValue_eq_basicReproductionNumber_of_isStarNormal hK,
    div_self hρ.ne']

end MaxSingularValueAndReactivity

/-! ### 2. Radiality versus normality: $3 \times 3$ counterexample and exact characterizations -/

section RadialityVsNormality

private lemma isIrreducible_of_pos_entries {n : Type*} {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 < A i j) : A.IsIrreducible :=
  ⟨fun i j ↦ (hA i j).le, fun i j ↦
    ⟨@Quiver.Path.cons n A.toQuiver i i j (@Quiver.Path.nil n A.toQuiver i) (PLift.up (hA i j)),
      Nat.one_pos⟩⟩

section CounterexampleFin3

/-- Strictly positive integer `Fin 3` matrix satisfying $\sigma_{\max}(K) = \rho(K) = 45$ while
failing normality ($K^{\top} K \ne K K^{\top}$). -/
def radialNonNormalMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![22, 16, 14], ![19, 22, 8], ![8, 14, 1]]
theorem radialNonNormalMatrix_def :
    radialNonNormalMatrix = Matrix.of ![![22, 16, 14], ![19, 22, 8], ![8, 14, 1]] := by rfl
/-- Subcritical strictly positive `Fin 3` matrix $\frac{1}{90} K$ satisfying
$\sigma_{\max} = R_0 = 1 / 2 < 1$ while failing normality. -/
noncomputable def subcriticalRadialNonNormalMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 90 : ℝ) • radialNonNormalMatrix
theorem subcriticalRadialNonNormalMatrix_def :
    subcriticalRadialNonNormalMatrix = (1 / 90 : ℝ) • radialNonNormalMatrix := by rfl
/-- Every entry of `radialNonNormalMatrix` is strictly positive. -/
theorem radialNonNormalMatrix_pos (i j : Fin 3) : 0 < radialNonNormalMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [radialNonNormalMatrix]
/-- `radialNonNormalMatrix` is irreducible. -/
theorem isIrreducible_radialNonNormalMatrix : radialNonNormalMatrix.IsIrreducible :=
  isIrreducible_of_pos_entries radialNonNormalMatrix_pos
/-- Every entry of `subcriticalRadialNonNormalMatrix` is strictly positive. -/
theorem subcriticalRadialNonNormalMatrix_pos (i j : Fin 3) :
    0 < subcriticalRadialNonNormalMatrix i j := by
  rw [subcriticalRadialNonNormalMatrix_def, Matrix.smul_apply, smul_eq_mul]
  exact mul_pos (by norm_num) (radialNonNormalMatrix_pos i j)
/-- `subcriticalRadialNonNormalMatrix` is irreducible. -/
theorem isIrreducible_subcriticalRadialNonNormalMatrix :
    subcriticalRadialNonNormalMatrix.IsIrreducible :=
  isIrreducible_of_pos_entries subcriticalRadialNonNormalMatrix_pos
/-- `basicReproductionNumber radialNonNormalMatrix = 45`. -/
theorem basicReproductionNumber_radialNonNormalMatrix :
    basicReproductionNumber radialNonNormalMatrix = 45 :=
  basicReproductionNumber_eq_of_isIrreducible_mulVec isIrreducible_radialNonNormalMatrix
    (by norm_num) (u := ![2, 2, 1]) (fun i ↦ by fin_cases i <;> norm_num) <| by
      ext i; fin_cases i <;>
        norm_num [radialNonNormalMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
/-- `maxSingularValue radialNonNormalMatrix = 45`. -/
theorem maxSingularValue_radialNonNormalMatrix :
    maxSingularValue radialNonNormalMatrix = 45 := by
  refine le_antisymm (maxSingularValue_le_of_forall_vecNorm_mulVec_le (by norm_num) fun x ↦ ?_) ?_
  · refine (sq_le_sq₀ (vecNorm_nonneg _) (mul_nonneg (by norm_num) (vecNorm_nonneg _))).mp ?_
    have hK_sq : vecNorm (radialNonNormalMatrix *ᵥ x) ^ 2 =
        (22 * x 0 + 16 * x 1 + 14 * x 2) ^ 2 + (19 * x 0 + 22 * x 1 + 8 * x 2) ^ 2 +
          (8 * x 0 + 14 * x 1 + x 2) ^ 2 := by
      rw [vecNorm_sq, dotProduct, Fin.sum_univ_three]
      simp [radialNonNormalMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hx_sq : (45 * vecNorm x) ^ 2 = 2025 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      rw [mul_pow, vecNorm_sq, dotProduct, Fin.sum_univ_three]; ring
    have hid : 2025 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
        ((22 * x 0 + 16 * x 1 + 14 * x 2) ^ 2 + (19 * x 0 + 22 * x 1 + 8 * x 2) ^ 2 +
          (8 * x 0 + 14 * x 1 + x 2) ^ 2) =
        225 * (2 * x 0 - x 1 - 2 * x 2) ^ 2 + 216 * (x 0 - 2 * x 1 + 2 * x 2) ^ 2 := by ring
    rw [hK_sq, hx_sq]
    linarith [sq_nonneg (2 * x 0 - x 1 - 2 * x 2), sq_nonneg (x 0 - 2 * x 1 + 2 * x 2)]
  · rw [← basicReproductionNumber_radialNonNormalMatrix]
    exact basicReproductionNumber_le_maxSingularValue radialNonNormalMatrix
/-- `radialNonNormalMatrix` is radial: `maxSingularValue = basicReproductionNumber`. -/
theorem maxSingularValue_eq_basicReproductionNumber_radialNonNormalMatrix :
    maxSingularValue radialNonNormalMatrix = basicReproductionNumber radialNonNormalMatrix := by
  rw [maxSingularValue_radialNonNormalMatrix, basicReproductionNumber_radialNonNormalMatrix]
/-- `reactivityGap radialNonNormalMatrix = 0`. -/
theorem reactivityGap_radialNonNormalMatrix : reactivityGap radialNonNormalMatrix = 0 := by
  rw [reactivityGap_def, maxSingularValue_eq_basicReproductionNumber_radialNonNormalMatrix,
    sub_self]
/-- `radialNonNormalMatrix` is not normal (`Kᵀ * K ≠ K * Kᵀ`). -/
theorem not_isStarNormal_radialNonNormalMatrix : ¬ IsStarNormal radialNonNormalMatrix := by
  intro hnorm
  have hcomm : radialNonNormalMatrixᵀ * radialNonNormalMatrix =
      radialNonNormalMatrix * radialNonNormalMatrixᵀ := by
    simpa [Matrix.star_eq_conjTranspose] using hnorm.star_comm_self.eq
  have h00 := congrFun (congrFun hcomm 0) 0
  norm_num [radialNonNormalMatrix, Matrix.mul_apply, Fin.sum_univ_three] at h00
/-- `basicReproductionNumber subcriticalRadialNonNormalMatrix = 1 / 2`. -/
theorem basicReproductionNumber_subcriticalRadialNonNormalMatrix :
    basicReproductionNumber subcriticalRadialNonNormalMatrix = 1 / 2 := by
  rw [subcriticalRadialNonNormalMatrix_def, basicReproductionNumber_smul_of_nonneg (by norm_num),
    basicReproductionNumber_radialNonNormalMatrix]
  norm_num
/-- `subcriticalRadialNonNormalMatrix` is subcritical (`R_0 < 1`). -/
theorem basicReproductionNumber_subcriticalRadialNonNormalMatrix_lt_one :
    basicReproductionNumber subcriticalRadialNonNormalMatrix < 1 := by
  rw [basicReproductionNumber_subcriticalRadialNonNormalMatrix]; norm_num
/-- `maxSingularValue subcriticalRadialNonNormalMatrix = 1 / 2`. -/
theorem maxSingularValue_subcriticalRadialNonNormalMatrix :
    maxSingularValue subcriticalRadialNonNormalMatrix = 1 / 2 := by
  rw [subcriticalRadialNonNormalMatrix_def, maxSingularValue_smul,
    maxSingularValue_radialNonNormalMatrix]
  norm_num
/-- `subcriticalRadialNonNormalMatrix` satisfies `maxSingularValue = basicReproductionNumber`. -/
theorem maxSingularValue_eq_basicReproductionNumber_subcriticalRadialNonNormalMatrix :
    maxSingularValue subcriticalRadialNonNormalMatrix =
      basicReproductionNumber subcriticalRadialNonNormalMatrix := by
  rw [maxSingularValue_subcriticalRadialNonNormalMatrix,
    basicReproductionNumber_subcriticalRadialNonNormalMatrix]
/-- `reactivityGap subcriticalRadialNonNormalMatrix = 0`. -/
theorem reactivityGap_subcriticalRadialNonNormalMatrix :
    reactivityGap subcriticalRadialNonNormalMatrix = 0 := by
  rw [reactivityGap_def,
    maxSingularValue_eq_basicReproductionNumber_subcriticalRadialNonNormalMatrix, sub_self]
/-- `reactivityRatio subcriticalRadialNonNormalMatrix = 1`. -/
theorem reactivityRatio_subcriticalRadialNonNormalMatrix :
    reactivityRatio subcriticalRadialNonNormalMatrix = 1 := by
  rw [reactivityRatio_def, maxSingularValue_subcriticalRadialNonNormalMatrix,
    basicReproductionNumber_subcriticalRadialNonNormalMatrix]
  norm_num
/-- `subcriticalRadialNonNormalMatrix` is not normal. -/
theorem not_isStarNormal_subcriticalRadialNonNormalMatrix :
    ¬ IsStarNormal subcriticalRadialNonNormalMatrix := by
  intro hnorm; apply not_isStarNormal_radialNonNormalMatrix
  have hcomm : subcriticalRadialNonNormalMatrixᵀ * subcriticalRadialNonNormalMatrix =
      subcriticalRadialNonNormalMatrix * subcriticalRadialNonNormalMatrixᵀ := by
    simpa [Matrix.star_eq_conjTranspose] using hnorm.star_comm_self.eq
  have hscale : radialNonNormalMatrix = (90 : ℝ) • subcriticalRadialNonNormalMatrix := by
    rw [subcriticalRadialNonNormalMatrix_def, smul_smul]; norm_num
  rw [isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, hscale, Matrix.transpose_smul, smul_mul_assoc,
    mul_smul_comm, smul_mul_assoc, mul_smul_comm, hcomm]

end CounterexampleFin3

section RepairedCharacterizations

private lemma spectralRadius_of_isUpperTriangular_fin_two {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : T.IsUpperTriangular) :
    spectralRadius ℂ T = ENNReal.ofReal (max ‖T 0 0‖ ‖T 1 1‖) := by
  have hchar : T.charpoly = (X - C (T 0 0)) * (X - C (T 1 1)) := by
    rw [Matrix.charpoly_of_isUpperTriangular T hT, Fin.prod_univ_two]
  have hspec (z : ℂ) : z ∈ spectrum ℂ T ↔ z = T 0 0 ∨ z = T 1 1 := by
    rw [mem_spectrum_iff_eval_charpoly_eq_zero, hchar, eval_mul, eval_sub, eval_X, eval_C,
      eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
  · rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
    rcases (hspec z).mp hz with rfl | rfl
    · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · rw [max_def]; split_ifs with hle
    · refine le_iSup₂_of_le (T 1 1) ((hspec _).mpr (Or.inr rfl)) ?_
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
    · refine le_iSup₂_of_le (T 0 0) ((hspec _).mpr (Or.inl rfl)) ?_
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm]

open scoped Matrix.Norms.L2Operator in
private lemma sum_col_norm_sq_le_l2_opNorm_sq {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (j : m) : ∑ k : m, ‖M k j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  let ej : EuclideanSpace ℂ m := WithLp.toLp 2 (Pi.single j 1)
  have hej_sq : ‖ej‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
    · simp [ej]
    · intro k _ hkj; simp [ej, Pi.single_eq_of_ne hkj]
    · simp
  have hej : ‖ej‖ = 1 := (sq_eq_one_iff.mp hej_sq).resolve_right (by linarith [norm_nonneg ej])
  have hMej : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M ej‖ ^ 2 = ∑ k : m, ‖M k j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (Matrix.toEuclideanCLM (𝕜 := ℂ) M ej).ofLp k = M k j := by
      simp only [ej, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [Pi.single_eq_of_ne hxj]) (by simp),
        Pi.single_eq_same, mul_one]
    change ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M ej).ofLp k‖ ^ 2 = ‖M k j‖ ^ 2; rw [hk]
  have hle := (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm ej
  rw [Matrix.l2_opNorm_toEuclideanCLM, hej, mul_one] at hle
  rw [← hMej]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2

open scoped Matrix.Norms.L2Operator in
/-- In dimension at most `2`, $\sigma_{\max}(K) = \rho(K)$ if and only if `K` is normal. -/
theorem maxSingularValue_eq_basicReproductionNumber_iff_isStarNormal_of_card_le_two
    {n : Type*} [Fintype n] (hn : Fintype.card n ≤ 2) (K : Matrix n n ℝ) :
    maxSingularValue K = basicReproductionNumber K ↔ IsStarNormal K := by
  refine ⟨fun heq ↦ ?_, maxSingularValue_eq_basicReproductionNumber_of_isStarNormal⟩
  classical
  rw [← isStarNormal_map_ofReal_iff, ← Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal]
  let Kℂ : Matrix n n ℂ := K.map Complex.ofReal
  by_cases hd1 : Fintype.card n ≤ 1
  · let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
    obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular (Matrix.reindex e e Kℂ)
    rw [← Matrix.normalityDepartureSq_reindex e Kℂ,
      Matrix.normalityDepartureSq_eq_sum_strictUpper hU hT]
    exact Finset.sum_eq_zero fun p hp ↦ by have hlt := (Finset.mem_filter.mp hp).2; omega
  · let e : n ≃ Fin 2 := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.reindex e e Kℂ
    obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
    rw [← Matrix.normalityDepartureSq_reindex e Kℂ,
      Matrix.normalityDepartureSq_eq_sum_strictUpper hU hT]
    set T : Matrix (Fin 2) (Fin 2) ℂ := star U * A * U
    let V : Matrix n n ℂ := U.submatrix e e
    have hV : V ∈ Matrix.unitaryGroup n ℂ := Matrix.submatrix_equiv_mem_unitary.mpr hU
    let Vu : unitary (Matrix n n ℂ) := ⟨V, hV⟩
    let Vu' : unitary (Matrix n n ℂ) := ⟨star V, Unitary.star_mem hV⟩
    let M : Matrix n n ℂ := star V * Kℂ * V
    have hM_norm : ‖M‖ = basicReproductionNumber K := by
      calc ‖M‖ = ‖(Vu' : Matrix n n ℂ) * Kℂ * (Vu : Matrix n n ℂ)‖ := rfl
        _ = ‖Kℂ‖ := by rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
        _ = maxSingularValue K := l2_opNorm_map_ofReal K
        _ = basicReproductionNumber K := heq
    have hTM (r s : Fin 2) : T r s = M (e.symm r) (e.symm s) := by
      simp only [T, M, V, A, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.star_apply]
      rw [← e.sum_comp]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← e.sum_comp]; simp [e.apply_symm_apply, e.symm_apply_apply]
    have hT_char : T.charpoly = Kℂ.charpoly := by
      rw [show T.charpoly = A.charpoly by
        rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.mul_star_self_of_mem hU,
          Matrix.one_mul], Matrix.charpoly_reindex]
    have hsrad_T : spectralRadius ℂ T = ENNReal.ofReal (basicReproductionNumber K) := by
      rw [← spectralRadius_eq_ofReal_basicReproductionNumber K, spectralRadius_eq_of_unital,
        spectralRadius_eq_of_unital]
      refine le_antisymm (iSup₂_le fun z hz ↦ le_iSup₂_of_le z ?_ le_rfl)
        (iSup₂_le fun z hz ↦ le_iSup₂_of_le z ?_ le_rfl)
      · rwa [mem_spectrum_iff_eval_charpoly_eq_zero, ← hT_char,
          ← mem_spectrum_iff_eval_charpoly_eq_zero]
      · rwa [mem_spectrum_iff_eval_charpoly_eq_zero, hT_char,
          ← mem_spectrum_iff_eval_charpoly_eq_zero]
    rw [spectralRadius_of_isUpperTriangular_fin_two hT] at hsrad_T
    have hmax : max ‖T 0 0‖ ‖T 1 1‖ = basicReproductionNumber K := by
      have htr := congrArg ENNReal.toReal hsrad_T
      rwa [ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (basicReproductionNumber_nonneg K)] at htr
    have hcol1 : ‖T 0 1‖ ^ 2 + ‖T 1 1‖ ^ 2 ≤ basicReproductionNumber K ^ 2 := by
      rw [show ‖T 0 1‖ ^ 2 + ‖T 1 1‖ ^ 2 = ∑ k : n, ‖M k (e.symm 1)‖ ^ 2 by
        rw [← e.symm.sum_comp, Fin.sum_univ_two, hTM, hTM], ← hM_norm]
      exact sum_col_norm_sq_le_l2_opNorm_sq M (e.symm 1)
    have hrow0 : ‖T 0 0‖ ^ 2 + ‖T 0 1‖ ^ 2 ≤ basicReproductionNumber K ^ 2 := by
      rw [show ‖T 0 0‖ ^ 2 + ‖T 0 1‖ ^ 2 = ∑ k : n, ‖Mᴴ k (e.symm 0)‖ ^ 2 by
        rw [← e.symm.sum_comp, Fin.sum_univ_two, hTM, hTM]; simp [Matrix.conjTranspose_apply],
        ← hM_norm, ← Matrix.l2_opNorm_conjTranspose M]
      exact sum_col_norm_sq_le_l2_opNorm_sq Mᴴ (e.symm 0)
    have hT01_sq : ‖T 0 1‖ ^ 2 = 0 := by
      rcases max_choice ‖T 0 0‖ ‖T 1 1‖ with h0 | h1
      · rw [h0] at hmax; rw [← hmax] at hrow0; linarith [sq_nonneg ‖T 0 1‖]
      · rw [h1] at hmax; rw [← hmax] at hcol1; linarith [sq_nonneg ‖T 0 1‖]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> first | exact hT01_sq | exact absurd hlt (by decide)

/-- For any irreducible real matrix `K` on a nonempty finite type,
$\sigma_{\max}(K) = R_0$ holds if and only if the burden vector is also a right eigenvector of
$K^{\top}$ for $R_0$ and `K` is bounded by $R_0$ on the subspace orthogonal to `burdenVec K`. -/
theorem maxSingularValue_eq_basicReproductionNumber_iff_of_isIrreducible
    {n : Type*} [Fintype n] [Nonempty n] {K : Matrix n n ℝ} (hK : K.IsIrreducible) :
    maxSingularValue K = basicReproductionNumber K ↔
      Kᵀ *ᵥ burdenVec K = basicReproductionNumber K • burdenVec K ∧
        ∀ y : n → ℝ, burdenVec K ⬝ᵥ y = 0 →
          vecNorm (K *ᵥ y) ≤ basicReproductionNumber K * vecNorm y := by
  set ρ := basicReproductionNumber K; set v := burdenVec K
  have hρ_pos : 0 < ρ := basicReproductionNumber_pos_of_isIrreducible hK
  have hv_dot : v ⬝ᵥ v = 1 := burdenVec_dotProduct_self hK
  have hv_norm : vecNorm v = 1 := vecNorm_burdenVec hK
  have hKv : K *ᵥ v = ρ • v := mulVec_burdenVec hK
  constructor
  · intro hσ
    refine ⟨?_, fun y _ ↦ hσ ▸ vecNorm_mulVec_le_maxSingularValue_mul K y⟩
    have hKTv_sq : (Kᵀ *ᵥ v) ⬝ᵥ (Kᵀ *ᵥ v) ≤ ρ ^ 2 := by
      have hle := vecNorm_mulVec_le_maxSingularValue_mul Kᵀ v
      rw [maxSingularValue_transpose, hσ, hv_norm, mul_one] at hle
      rw [← vecNorm_sq]; exact pow_le_pow_left₀ (vecNorm_nonneg _) hle 2
    have hpair : (Kᵀ *ᵥ v) ⬝ᵥ v = ρ := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hKv,
        smul_dotProduct, smul_eq_mul, hv_dot, mul_one]
    have hdiff_sq : vecNorm (Kᵀ *ᵥ v - ρ • v) ^ 2 ≤ 0 := by
      rw [vecNorm_sq]
      have hexp : (Kᵀ *ᵥ v - ρ • v) ⬝ᵥ (Kᵀ *ᵥ v - ρ • v) =
          (Kᵀ *ᵥ v) ⬝ᵥ (Kᵀ *ᵥ v) - 2 * ρ * ((Kᵀ *ᵥ v) ⬝ᵥ v) + ρ ^ 2 * (v ⬝ᵥ v) := by
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm v (Kᵀ *ᵥ v)]; ring
      rw [hexp, hpair, hv_dot]; linarith
    exact sub_eq_zero.mp
      (vecNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _))))
  · rintro ⟨hKTv, horth⟩
    refine le_antisymm ?_ (basicReproductionNumber_le_maxSingularValue K)
    refine maxSingularValue_le_of_forall_vecNorm_mulVec_le hρ_pos.le fun x ↦ ?_
    let α : ℝ := v ⬝ᵥ x; let y : n → ℝ := x - α • v
    have hvy : v ⬝ᵥ y = 0 := by
      simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]; ring
    have hx_split : x = α • v + y := by simp [y]
    have hx_sq : vecNorm x ^ 2 = α ^ 2 + vecNorm y ^ 2 := by
      rw [vecNorm_sq, vecNorm_sq, hx_split]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv_dot, hvy, dotProduct_comm y v]; ring
    have hvKy : v ⬝ᵥ (K *ᵥ y) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hKTv, smul_dotProduct, smul_eq_mul,
        hvy, mul_zero]
    have hKx_sq : vecNorm (K *ᵥ x) ^ 2 = (α * ρ) ^ 2 + vecNorm (K *ᵥ y) ^ 2 := by
      rw [vecNorm_sq, vecNorm_sq, hx_split, Matrix.mulVec_add, Matrix.mulVec_smul, hKv, smul_smul]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv_dot, hvKy, dotProduct_comm (K *ᵥ y) v]; ring
    have hKy_sq : vecNorm (K *ᵥ y) ^ 2 ≤ ρ ^ 2 * vecNorm y ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (vecNorm_nonneg _) (horth y hvy) 2
    refine (sq_le_sq₀ (vecNorm_nonneg _) (mul_nonneg hρ_pos.le (vecNorm_nonneg _))).mp ?_
    rw [hKx_sq, mul_pow, mul_pow, hx_sq]; linarith
/-- For irreducible `K` on a nonempty finite type, $\sigma_{\max}(K) = R_0$ forces exact source–
burden alignment `burdenVec K = sourceVec K`. -/
theorem burdenVec_eq_sourceVec_of_maxSingularValue_eq {n : Type*} [Fintype n] [Nonempty n]
    {K : Matrix n n ℝ} (hK : K.IsIrreducible)
    (h : maxSingularValue K = basicReproductionNumber K) :
    burdenVec K = sourceVec K := by
  have hKTv := ((maxSingularValue_eq_basicReproductionNumber_iff_of_isIrreducible hK).mp h).1
  have hv_ne : burdenVec K ≠ 0 := vecNorm_pos_iff.mp (by rw [vecNorm_burdenVec hK]; exact one_pos)
  obtain ⟨c, hc_pos, hcv⟩ := exists_pos_smul_sourceVec hK (fun i ↦ (burdenVec_pos hK i).le) hv_ne
    (by rwa [← Matrix.mulVec_transpose])
  have hnorm := congrArg vecNorm hcv
  rw [vecNorm_burdenVec hK, vecNorm_smul, vecNorm_sourceVec hK, mul_one,
    abs_of_pos hc_pos] at hnorm
  rw [hcv, ← hnorm, one_smul]
/-- For irreducible `K` on a nonempty finite type, $\sigma_{\max}(K) = R_0$ implies
`operatorConditionNumber K = 1`. -/
theorem operatorConditionNumber_eq_one_of_maxSingularValue_eq {n : Type*} [Fintype n] [Nonempty n]
    {K : Matrix n n ℝ} (hK : K.IsIrreducible)
    (h : maxSingularValue K = basicReproductionNumber K) :
    operatorConditionNumber K = 1 := by
  rw [operatorConditionNumber_eq_inv_dotProduct hK,
    ← burdenVec_eq_sourceVec_of_maxSingularValue_eq hK h, burdenVec_dotProduct_self hK, inv_one]
/-- For irreducible `K` on a nonempty finite type, $\sigma_{\max}(K) = R_0$ implies
`operatorAngle K = 0`. -/
theorem operatorAngle_eq_zero_of_maxSingularValue_eq {n : Type*} [Fintype n] [Nonempty n]
    {K : Matrix n n ℝ} (hK : K.IsIrreducible)
    (h : maxSingularValue K = basicReproductionNumber K) :
    operatorAngle K = 0 := by
  rw [operatorAngle_def, sourceBurdenAngle_eq_zero_iff (sourceVec_dotProduct_burdenVec_pos hK).ne',
    ← operatorConditionNumber_def]
  exact operatorConditionNumber_eq_one_of_maxSingularValue_eq hK h

/-- For symmetric irreducible contact structure `C` and strictly positive susceptibility profile `q`
on a nonempty finite type, $\sigma_{\max}(Q C) = \rho(Q C)$ holds if and only if $Q C$ is normal
(equivalently, susceptibility is uniform across groups). -/
theorem maxSingularValue_susceptibilityNextGen_eq_iff_isStarNormal
    {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n] {C : Matrix n n ℝ} (hCsymm : C.IsSymm)
    (hCirred : C.IsIrreducible) {q : n → ℝ} (hq : ∀ i, 0 < q i) :
    maxSingularValue (susceptibilityNextGen q C) =
        basicReproductionNumber (susceptibilityNextGen q C) ↔
      IsStarNormal (susceptibilityNextGen q C) := by
  refine ⟨fun hσ ↦ ?_, maxSingularValue_eq_basicReproductionNumber_of_isStarNormal⟩
  set K := susceptibilityNextGen q C
  have hK : K.IsIrreducible := isIrreducible_susceptibilityNextGen hq hCirred
  set ρ := basicReproductionNumber K; set v := burdenVec K
  have hKv : K *ᵥ v = ρ • v := mulVec_burdenVec hK
  have hKTv : Kᵀ *ᵥ v = ρ • v :=
    ((maxSingularValue_eq_basicReproductionNumber_iff_of_isIrreducible hK).mp hσ).1
  let s : n → ℝ := fun i ↦ √(q i)
  have hs_pos : ∀ i, 0 < s i := fun i ↦ Real.sqrt_pos.mpr (hq i)
  let S : Matrix n n ℝ := nextGenMatrix s C s
  have hSirred : S.IsIrreducible := isIrreducible_nextGenMatrix hs_pos hs_pos hCirred
  let φ₁ : n → ℝ := fun i ↦ v i / s i
  let φ₂ : n → ℝ := fun i ↦ s i * v i
  have hφ₁_pos : ∀ i, 0 < φ₁ i := fun i ↦ div_pos (burdenVec_pos hK i) (hs_pos i)
  have hφ₂_pos : ∀ i, 0 < φ₂ i := fun i ↦ mul_pos (hs_pos i) (burdenVec_pos hK i)
  have hCv : ∀ i, (C *ᵥ v) i = ρ * v i / q i := fun i ↦ by
    have hi := congrFun hKv i
    have hsum : (K *ᵥ v) i = q i * (C *ᵥ v) i := by
      simp only [K, Matrix.mulVec, dotProduct, susceptibilityNextGen_apply, mul_assoc,
        ← Finset.mul_sum]
    rw [hsum, Pi.smul_apply, smul_eq_mul] at hi
    exact eq_div_of_mul_eq (hq i).ne' (by linarith)
  have hCqv : ∀ i, (C *ᵥ (fun j ↦ q j * v j)) i = ρ * v i := fun i ↦ by
    have hi := congrFun hKTv i
    have hsum : (Kᵀ *ᵥ v) i = (C *ᵥ (fun j ↦ q j * v j)) i := by
      simp only [K, Matrix.mulVec, dotProduct, Matrix.transpose_apply, susceptibilityNextGen_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hCsymm.apply j i]; ring
    rwa [hsum, Pi.smul_apply, smul_eq_mul] at hi
  have hSφ₁ : S *ᵥ φ₁ = ρ • φ₁ := by
    ext i
    have hsum : (S *ᵥ φ₁) i = s i * (C *ᵥ v) i := by
      simp only [S, φ₁, Matrix.mulVec, dotProduct, nextGenMatrix_apply]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by have hsj := (hs_pos j).ne'; field_simp
    rw [hsum, hCv i, Pi.smul_apply, smul_eq_mul]; dsimp only [φ₁]
    have hqi : q i = s i ^ 2 := (Real.sq_sqrt (hq i).le).symm
    have hsi := (hs_pos i).ne'; rw [hqi]; field_simp
  have hSφ₂ : S *ᵥ φ₂ = ρ • φ₂ := by
    ext i
    have hsum : (S *ᵥ φ₂) i = s i * (C *ᵥ (fun j ↦ q j * v j)) i := by
      simp only [S, φ₂, Matrix.mulVec, dotProduct, nextGenMatrix_apply]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hqj : s j * s j = q j := Real.mul_self_sqrt (hq j).le
      calc s i * C i j * s j * (s j * v j) = s i * (C i j * ((s j * s j) * v j)) := by ring
        _ = s i * (C i j * (q j * v j)) := by rw [hqj]
    rw [hsum, hCqv i, Pi.smul_apply, smul_eq_mul]; dsimp only [φ₂]; ring
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_pos_smul_burdenVec hSirred (fun i ↦ (hφ₁_pos i).le)
    (fun h0 ↦ (hφ₁_pos (Classical.arbitrary n)).ne' (congrFun h0 _)) hSφ₁
  obtain ⟨c₂, _, hc₂⟩ := exists_pos_smul_burdenVec hSirred (fun i ↦ (hφ₂_pos i).le)
    (fun h0 ↦ (hφ₂_pos (Classical.arbitrary n)).ne' (congrFun h0 _)) hSφ₂
  have hqi_eq : ∀ i, q i = c₂ / c₁ := fun i ↦ by
    have hi₁ : v i / s i = c₁ * burdenVec S i := congrFun hc₁ i
    have hi₂ : s i * v i = c₂ * burdenVec S i := congrFun hc₂ i
    have hbS_ne : burdenVec S i ≠ 0 := (burdenVec_pos hSirred i).ne'
    have hrel : s i * s i * (c₁ * burdenVec S i) = c₂ * burdenVec S i := by
      calc s i * s i * (c₁ * burdenVec S i) = s i * (s i * (v i / s i)) := by rw [← hi₁]; ring
        _ = s i * v i := by rw [mul_div_cancel₀ _ (hs_pos i).ne']
        _ = c₂ * burdenVec S i := hi₂
    rw [← Real.mul_self_sqrt (hq i).le]
    exact eq_div_of_mul_eq hc₁_pos.ne' (mul_right_cancel₀ hbS_ne (by linarith))
  exact (isStarNormal_susceptibilityNextGen_iff_forall_eq hCsymm hCirred hq).mpr
    fun i j ↦ (hqi_eq i).trans (hqi_eq j).symm

end RepairedCharacterizations
end RadialityVsNormality

/-! ### 3. Two-group transient-amplification caricature -/

section TransientCaricature

/-- Two-group transient-amplification caricature
$K = \begin{pmatrix} 3/10 & 2 \\ 0 & 3/5 \end{pmatrix}$. -/
noncomputable def transientCaricature : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 10, 2], ![0, 3 / 5]]
theorem transientCaricature_def :
    transientCaricature = Matrix.of ![![3 / 10, 2], ![0, 3 / 5]] := by rfl
/-- `transientCaricature` has basic reproduction number $R_0 = 3 / 5$. -/
theorem basicReproductionNumber_transientCaricature :
    basicReproductionNumber transientCaricature = 3 / 5 := by
  let T : Matrix (Fin 2) (Fin 2) ℂ := transientCaricature.map Complex.ofReal
  have hT : T.IsUpperTriangular := fun i j hji ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd hji (lt_irrefl _)
    · exact absurd hji (by decide)
    · simp [T, transientCaricature]
    · exact absurd hji (lt_irrefl _)
  have hsrad := spectralRadius_of_isUpperTriangular_fin_two hT
  rw [spectralRadius_eq_ofReal_basicReproductionNumber] at hsrad
  have h00 : ‖T 0 0‖ = 3 / 10 := by
    simp only [T, transientCaricature, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero]
    norm_num
  have h11 : ‖T 1 1‖ = 3 / 5 := by
    simp only [T, transientCaricature, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_one]
    norm_num
  rw [h00, h11, show max (3 / 10 : ℝ) (3 / 5) = 3 / 5 by norm_num] at hsrad
  have htr := congrArg ENNReal.toReal hsrad
  rwa [ENNReal.toReal_ofReal (basicReproductionNumber_nonneg _),
    ENNReal.toReal_ofReal (by norm_num)] at htr
/-- `transientCaricature` is subcritical (`basicReproductionNumber transientCaricature < 1`). -/
theorem basicReproductionNumber_transientCaricature_lt_one :
    basicReproductionNumber transientCaricature < 1 := by
  rw [basicReproductionNumber_transientCaricature]; norm_num
/-- Asymptotic extinction `(transientCaricature ^ k) i j → 0` as `k → ∞` for every group pair
`(i, j)`. -/
theorem tendsto_pow_transientCaricature (i j : Fin 2) :
    Tendsto (fun k : ℕ ↦ (transientCaricature ^ k) i j) atTop (𝓝 0) := by
  have hlt : Matrix.perronRoot transientCaricature < 1 := by
    rw [← basicReproductionNumber_def]; exact basicReproductionNumber_transientCaricature_lt_one
  obtain ⟨C, _, ρ, hρ, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hlt
  have hlim : Tendsto (fun k : ℕ ↦ C * ρ ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul C
  refine squeeze_zero_norm' (Eventually.of_forall fun k ↦ ?_) hlim
  rw [Real.norm_eq_abs]; exact hbound k i j
/-- Right Perron eigenvector equation `transientCaricature *ᵥ ![20, 3] = (3 / 5) • ![20, 3]`. -/
theorem mulVec_transientCaricature_rightEigvec :
    transientCaricature *ᵥ ![20, 3] = basicReproductionNumber transientCaricature • ![20, 3] := by
  rw [basicReproductionNumber_transientCaricature]
  ext i; fin_cases i <;>
    norm_num [transientCaricature, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Left Perron eigenvector equation `![0, 1] ᵥ* transientCaricature = (3 / 5) • ![0, 1]`. -/
theorem vecMul_transientCaricature_leftEigvec :
    (![0, 1] : Fin 2 → ℝ) ᵥ* transientCaricature =
      basicReproductionNumber transientCaricature • ![0, 1] := by
  rw [basicReproductionNumber_transientCaricature]
  ext j; fin_cases j <;>
    norm_num [transientCaricature, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
/-- Exact leading-mode condition number `eigConditionNumber ![20, 3] ![0, 1] = √409 / 3`. -/
theorem eigConditionNumber_transientCaricature :
    eigConditionNumber (![20, 3] : Fin 2 → ℝ) ![0, 1] = √409 / 3 := by
  rw [eigConditionNumber_def, vecNorm_eq_sqrt_dotProduct, vecNorm_eq_sqrt_dotProduct]
  norm_num [dotProduct, Fin.sum_univ_two]
/-- Lower bound `67 / 10 < eigConditionNumber ![20, 3] ![0, 1]` on the eigenvector misalignment of
`transientCaricature`. -/
theorem lt_eigConditionNumber_transientCaricature :
    67 / 10 < eigConditionNumber (![20, 3] : Fin 2 → ℝ) ![0, 1] := by
  rw [eigConditionNumber_transientCaricature]
  have hsqrt : (201 / 10 : ℝ) < √409 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith
/-- Explosive single-generation amplification `21 / 10 < maxSingularValue transientCaricature`. -/
theorem lt_maxSingularValue_transientCaricature :
    21 / 10 < maxSingularValue transientCaricature := by
  let x : Fin 2 → ℝ := ![1, 7]
  have hx_sq : vecNorm x ^ 2 = 50 := by
    rw [vecNorm_sq]; norm_num [x, dotProduct, Fin.sum_univ_two]
  have hKx_sq : vecNorm (transientCaricature *ᵥ x) ^ 2 = 22213 / 100 := by
    rw [vecNorm_sq]
    norm_num [transientCaricature, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hle := pow_le_pow_left₀ (vecNorm_nonneg _)
    (vecNorm_mulVec_le_maxSingularValue_mul transientCaricature x) 2
  rw [hKx_sq, mul_pow, hx_sq] at hle
  exact (sq_lt_sq₀ (by norm_num) (maxSingularValue_nonneg transientCaricature)).mp (by linarith)
/-- Upper bound `maxSingularValue transientCaricature < 211 / 100`. -/
theorem maxSingularValue_transientCaricature_lt :
    maxSingularValue transientCaricature < 211 / 100 := by
  have hle : maxSingularValue transientCaricature ≤ √(89 / 20) := by
    refine maxSingularValue_le_of_forall_vecNorm_mulVec_le (Real.sqrt_nonneg _) fun x ↦ ?_
    refine (sq_le_sq₀ (vecNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _))).mp ?_
    have hK_sq : vecNorm (transientCaricature *ᵥ x) ^ 2 =
        ((3 / 10) * x 0 + 2 * x 1) ^ 2 + ((3 / 5) * x 1) ^ 2 := by
      rw [vecNorm_sq, dotProduct, Fin.sum_univ_two]
      simp [transientCaricature, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hx_sq : (√(89 / 20) * vecNorm x) ^ 2 = (89 / 20) * (x 0 ^ 2 + x 1 ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), vecNorm_sq, dotProduct, Fin.sum_univ_two]; ring
    have hid : (89 / 20) * (x 0 ^ 2 + x 1 ^ 2) -
        (((3 / 10) * x 0 + 2 * x 1) ^ 2 + ((3 / 5) * x 1) ^ 2) =
        (1 / 100) * (20 * x 0 - 3 * x 1) ^ 2 + (9 / 25) * x 0 ^ 2 := by ring
    rw [hK_sq, hx_sq]; linarith [sq_nonneg (20 * x 0 - 3 * x 1), sq_nonneg (x 0)]
  exact hle.trans_lt ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
/-- The reactivity ratio of `transientCaricature` exceeds `7 / 2 = 3.5`. -/
theorem lt_reactivityRatio_transientCaricature :
    7 / 2 < reactivityRatio transientCaricature := by
  rw [reactivityRatio_def, basicReproductionNumber_transientCaricature]
  have h := lt_maxSingularValue_transientCaricature; linarith
/-- Initial total infections `∑ i, (![0, 1] : Fin 2 → ℝ) i = 1` for a single introduction into
group `1`. -/
theorem sum_transientCaricature_gen_zero :
    ∑ i : Fin 2, (![0, 1] : Fin 2 → ℝ) i = 1 := by norm_num [Fin.sum_univ_two]
/-- Generation-1 total infections `∑ i, (transientCaricature *ᵥ ![0, 1]) i = 13 / 5 = 2.6`. -/
theorem sum_transientCaricature_gen_one :
    ∑ i : Fin 2, (transientCaricature *ᵥ ![0, 1]) i = 13 / 5 := by
  norm_num [transientCaricature, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Generation-2 total infections `∑ i, ((transientCaricature ^ 2) *ᵥ ![0, 1]) i = 54 / 25 = 2.16`.
-/
theorem sum_transientCaricature_gen_two :
    ∑ i : Fin 2, ((transientCaricature ^ 2) *ᵥ ![0, 1]) i = 54 / 25 := by
  rw [sq, ← Matrix.mulVec_mulVec]
  norm_num [transientCaricature, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Generation-3 total infections
`∑ i, ((transientCaricature ^ 3) *ᵥ ![0, 1]) i = 369 / 250 = 1.476`. -/
theorem sum_transientCaricature_gen_three :
    ∑ i : Fin 2, ((transientCaricature ^ 3) *ᵥ ![0, 1]) i = 369 / 250 := by
  rw [pow_succ, sq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  norm_num [transientCaricature, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end TransientCaricature

/-! ### 4. Frobenius-normalized departure from normality -/

section NormalizedNormalityDeparture

section GeneralMatrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Frobenius-normalized departure from normality
$\nu(K) = \sqrt{\Delta_{\mathrm{F}}^2(K)} / \sqrt{\sum_{i, j} K_{i j}^2}$ of a real square matrix
`K`. -/
noncomputable def normalizedNormalityDeparture (K : Matrix n n ℝ) : ℝ :=
  √((K.map Complex.ofReal).normalityDepartureSq) / √(∑ i : n, ∑ j : n, (K i j) ^ 2)
theorem normalizedNormalityDeparture_def (K : Matrix n n ℝ) :
    normalizedNormalityDeparture K =
      √((K.map Complex.ofReal).normalityDepartureSq) / √(∑ i : n, ∑ j : n, (K i j) ^ 2) := by
  rfl

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_eq_sqrt_sum_sq (K : Matrix n n ℝ) :
    ‖K‖ = √(∑ i : n, ∑ j : n, (K i j) ^ 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm identity
$\nu(K) = \|K\|_{\mathrm{F}}^{-1} \sqrt{\|K\|_{\mathrm{F}}^2 - \sum_{\lambda} |\lambda|^2}$. -/
theorem normalizedNormalityDeparture_eq_frobenius (K : Matrix n n ℝ) :
    normalizedNormalityDeparture K =
      ‖K‖⁻¹ *
        √(‖K‖ ^ 2 - ((K.map Complex.ofReal).charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum) := by
  have hK_sq : ‖K‖ ^ 2 = ∑ i : n, ∑ j : n, (K i j) ^ 2 := by
    rw [frobenius_norm_eq_sqrt_sum_sq]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hmap_sq : ‖K.map Complex.ofReal‖ ^ 2 = ‖K‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, hK_sq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.map_apply, Complex.normSq_ofReal, sq]
  rw [normalizedNormalityDeparture_def, ← frobenius_norm_eq_sqrt_sum_sq,
    Matrix.normalityDepartureSq_eq_frobenius_norm_sq_sub, hmap_sq, div_eq_inv_mul]
/-- The normalized departure from normality of the zero matrix is `0`. -/
@[simp, grind =] theorem normalizedNormalityDeparture_zero :
    normalizedNormalityDeparture (0 : Matrix n n ℝ) = 0 := by
  have h0 : (0 : Matrix n n ℝ).map Complex.ofReal = 0 := by ext; simp
  rw [normalizedNormalityDeparture_def, h0, Matrix.normalityDepartureSq_zero, Real.sqrt_zero,
    zero_div]
/-- `normalizedNormalityDeparture K` is nonnegative for every real square matrix `K`. -/
@[simp, grind .] theorem normalizedNormalityDeparture_nonneg (K : Matrix n n ℝ) :
    0 ≤ normalizedNormalityDeparture K := by
  rw [normalizedNormalityDeparture_def]; exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
/-- `normalizedNormalityDeparture K ≤ 1` for every real square matrix `K`. -/
theorem normalizedNormalityDeparture_le_one (K : Matrix n n ℝ) :
    normalizedNormalityDeparture K ≤ 1 := by
  rw [normalizedNormalityDeparture_def]
  refine div_le_one_of_le₀ (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  rw [Matrix.normalityDepartureSq_def]
  have hsum_eq : (∑ i : n, ∑ j : n, ‖(K.map Complex.ofReal) i j‖ ^ 2) =
      ∑ i : n, ∑ j : n, (K i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp
  have hroots_nn :
      0 ≤ ((K.map Complex.ofReal).charpoly.roots.map (fun z : ℂ ↦ ‖z‖ ^ 2)).sum :=
    Multiset.sum_nonneg fun r hr ↦ by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hr; exact sq_nonneg _
  linarith

/-- Scale invariance `normalizedNormalityDeparture (c • K) = normalizedNormalityDeparture K` for
nonzero `c : ℝ`. -/
theorem normalizedNormalityDeparture_smul {c : ℝ} (hc : c ≠ 0) (K : Matrix n n ℝ) :
    normalizedNormalityDeparture (c • K) = normalizedNormalityDeparture K := by
  let Kℂ : Matrix n n ℂ := K.map Complex.ofReal
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := Matrix.reindex e e Kℂ
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  have hmap_smul : (c • K).map Complex.ofReal = (c : ℂ) • Kℂ := by ext i j; simp [Kℂ]
  have hre_smul : Matrix.reindex e e ((c : ℂ) • Kℂ) = (c : ℂ) • A := by ext i j; simp [A]
  have hconj_smul : star U * ((c : ℂ) • A) * U = (c : ℂ) • (star U * A * U) := by
    rw [mul_smul_comm, smul_mul_assoc]
  have hT_smul : (star U * ((c : ℂ) • A) * U).IsUpperTriangular := by
    rw [hconj_smul]; exact fun i j hji ↦ by simp [hT hji]
  have hdep_smul : ((c • K).map Complex.ofReal).normalityDepartureSq =
      c ^ 2 * Kℂ.normalityDepartureSq := by
    rw [hmap_smul, ← Matrix.normalityDepartureSq_reindex e ((c : ℂ) • Kℂ), hre_smul,
      Matrix.normalityDepartureSq_eq_sum_strictUpper hU hT_smul,
      ← Matrix.normalityDepartureSq_reindex e Kℂ,
      Matrix.normalityDepartureSq_eq_sum_strictUpper hU hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hconj_smul, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hsum_smul : (∑ i : n, ∑ j : n, ((c • K) i j) ^ 2) =
      c ^ 2 * ∑ i : n, ∑ j : n, (K i j) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_pow]
  rw [normalizedNormalityDeparture_def, normalizedNormalityDeparture_def, hdep_smul, hsum_smul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]
/-- For any nonzero real square matrix `K`, `normalizedNormalityDeparture K = 0` if and only if
`K` is normal. -/
theorem normalizedNormalityDeparture_eq_zero_iff_isStarNormal {K : Matrix n n ℝ} (hK : K ≠ 0) :
    normalizedNormalityDeparture K = 0 ↔ IsStarNormal K := by
  have hex : ∃ i j : n, K i j ≠ 0 := by by_contra hall; push Not at hall; exact hK (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have hsum_pos : 0 < ∑ i : n, ∑ j : n, (K i j) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hij₀)
      ((Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)).trans
        (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
          (Finset.mem_univ i₀)))
  rw [normalizedNormalityDeparture_def, div_eq_zero_iff,
    or_iff_left (Real.sqrt_pos.mpr hsum_pos).ne',
    Real.sqrt_eq_zero (Matrix.normalityDepartureSq_nonneg _),
    Matrix.normalityDepartureSq_eq_zero_iff_isStarNormal, isStarNormal_map_ofReal_iff]
/-- For any nonzero real square matrix `K`, `0 < normalizedNormalityDeparture K` if and only if
`K` is not normal. -/
theorem normalizedNormalityDeparture_pos_iff_not_isStarNormal {K : Matrix n n ℝ} (hK : K ≠ 0) :
    0 < normalizedNormalityDeparture K ↔ ¬ IsStarNormal K :=
  (normalizedNormalityDeparture_nonneg K).lt_iff_ne'.trans
    (not_congr (normalizedNormalityDeparture_eq_zero_iff_isStarNormal hK))
end GeneralMatrix

/-- `transientCaricature` has strictly positive normalized departure from normality. -/
theorem normalizedNormalityDeparture_transientCaricature_pos :
    0 < normalizedNormalityDeparture transientCaricature := by
  have hne : transientCaricature ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1; norm_num [transientCaricature] at h01
  rw [normalizedNormalityDeparture_pos_iff_not_isStarNormal hne]; intro hnorm
  have hgt := lt_maxSingularValue_transientCaricature
  rw [maxSingularValue_eq_basicReproductionNumber_of_isStarNormal hnorm,
    basicReproductionNumber_transientCaricature] at hgt
  norm_num at hgt
/-- `radialNonNormalMatrix` has strictly positive normalized departure from normality even though
its reactivity gap is `0`. -/
theorem normalizedNormalityDeparture_radialNonNormalMatrix_pos :
    0 < normalizedNormalityDeparture radialNonNormalMatrix :=
  (normalizedNormalityDeparture_pos_iff_not_isStarNormal fun h0 ↦
    (radialNonNormalMatrix_pos 0 0).ne' (congrFun (congrFun h0 0) 0)).mpr
    not_isStarNormal_radialNonNormalMatrix
end NormalizedNormalityDeparture
end Papers.arxiv_2607_03979.EpidemicEigenstructure
