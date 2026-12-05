module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Vallarino,
   "Identification and Inference in Nonlinear Dynamic Network Models",
   arXiv:2604.04961 (v1), https://arxiv.org/abs/2604.04961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2604_04961.Asymptotics
public import Papers.arxiv_2604_04961.Identification
public import TauCeti.Analysis.Matrix.QuadraticBounds
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Topology.Instances.Matrix

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nonlinear Network Dynamics: Minimum-Distance / GMM Estimation and Asymptotic Normality

This module formalizes Section 5 of Diego Vallarino,
*"Identification and Inference in Nonlinear Dynamic Network Models"* (`arXiv:2604.04961v1`,
`main.tex`), covering:

1. **Minimum-distance / GMM consistency (Theorem 5.1)**: quadratic identification lower bounds
   for `popGmmObjective`, uniform modulus bounds for `gmmObjective - popGmmObjective` on bounded
   sets, high-level consistency from sample-moment convergence (`gmm_consistency_of_moment_conv`),
   and DGP-derived consistency in probability on compact parameter spaces
   (`thm_5_1_gmm_consistency`, `thm_5_1_gmm_consistency_isMinOn`,
   `thm_5_1_gmm_consistency_tendstoInMeasure`).
2. **GMM sandwich asymptotic normality (Theorem 5.2)**: exact first-order stationarity at local
   minima, invertibility of the Kronecker Jacobian `gmmJacobian D_f Γ₀ = -((Γ₀ᵀ D_fᵀ) ⊗ₖ I_n)`,
   positive definiteness of `Gᵀ W G`, high-level normality from a sample-moment CLT
   (`gmm_asymptotic_normality_of_sampleMoment_clt`), and DGP-derived asymptotic normality of
   `√T vec(Â - A₀)` (`thm_5_2_gmm_asymptotic_normality`) with sandwich covariance
   `(Gᵀ W G)⁻¹ Gᵀ W S W G (Gᵀ W G)⁻¹` where `S = Γ₀ ⊗ₖ Ω`.

## Main declarations

- **GMM consistency (Section 5.1--5.3)**:
  `Papers.«arxiv-2604.04961».exists_pos_bounds_weightedVecNormSq`,
  `Papers.«arxiv-2604.04961».exists_pos_popGmmObjective_ge`,
  `Papers.«arxiv-2604.04961».abs_gmmObjective_sub_popGmmObjective_le`,
  `Papers.«arxiv-2604.04961».gmm_consistency_of_moment_conv`,
  `Papers.«arxiv-2604.04961».gmm_consistency_isMinOn_of_moment_conv`,
  `Papers.«arxiv-2604.04961».gmm_consistency_tendstoInMeasure_of_moment_conv`,
  `Papers.«arxiv-2604.04961».thm_5_1_gmm_consistency`,
  `Papers.«arxiv-2604.04961».thm_5_1_gmm_consistency_isMinOn`,
  `Papers.«arxiv-2604.04961».thm_5_1_gmm_consistency_tendstoInMeasure`.
- **GMM asymptotic normality (Section 5.4)**:
  `Papers.«arxiv-2604.04961».gmm_first_order_stationarity_of_local_min`,
  `Papers.«arxiv-2604.04961».isUnit_gmmJacobian`,
  `Papers.«arxiv-2604.04961».posDef_gmmGram`,
  `Papers.«arxiv-2604.04961».posSemidef_gmmSandwichCov`,
  `Papers.«arxiv-2604.04961».gmm_asymptotic_normality_of_sampleMoment_clt`,
  `Papers.«arxiv-2604.04961».thm_5_2_gmm_asymptotic_normality`.

## Source correspondence

- Section 5 (`\label{eq:5.estimator}`, `\label{eq:5.consistency}`, `\label{eq:5.gt}`,
  `\label{eq:5.G}`, `\label{eq:5.S}`, `\label{eq:5.normal}`, `\label{eq:5.V}`):
  `exists_pos_popGmmObjective_ge`, `abs_gmmObjective_sub_popGmmObjective_le`,
  `gmm_consistency_of_moment_conv`, `gmm_consistency_isMinOn_of_moment_conv`,
  `gmm_consistency_tendstoInMeasure_of_moment_conv`, `thm_5_1_gmm_consistency`,
  `thm_5_1_gmm_consistency_isMinOn`, `thm_5_1_gmm_consistency_tendstoInMeasure`,
  `gmm_first_order_stationarity_of_local_min`, `isUnit_gmmJacobian`, `posDef_gmmGram`,
  `posSemidef_gmmSandwichCov`, `gmm_asymptotic_normality_of_sampleMoment_clt`,
  `thm_5_2_gmm_asymptotic_normality`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker MatrixOrder Matrix.Norms.Frobenius NNReal InnerProductSpace
  Topology

namespace Papers.arxiv_2604_04961

/-! ### Section 5.1--5.3: GMM Objective Bounds and Consistency (Theorem 5.1) -/

section GmmConsistency

private lemma weightedVecNormSq_eq_toQuadraticForm' {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix (n × n) (n × n) ℝ) (X : Matrix n n ℝ) :
    weightedVecNormSq W X = W.toQuadraticForm' (WithLp.toLp 2 X.vec) := by
  rw [weightedVecNormSq_def, Matrix.toQuadraticForm'_apply]

private lemma norm_toLp_vec {n : Type*} [Fintype n] (X : Matrix n n ℝ) :
    ‖WithLp.toLp 2 X.vec‖ = ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- For a positive definite weighting matrix `W : Matrix (n × n) (n × n) ℝ`, the weighted
squared vectorization norm `weightedVecNormSq W X` is uniformly equivalent to the squared
Frobenius norm `‖X‖ ^ 2`. -/
theorem exists_pos_bounds_weightedVecNormSq {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix (n × n) (n × n) ℝ} (hW : W.PosDef) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      ∀ X : Matrix n n ℝ,
        c_lo * ‖X‖ ^ 2 ≤ weightedVecNormSq W X ∧
          weightedVecNormSq W X ≤ c_hi * ‖X‖ ^ 2 := by
  obtain ⟨c_lo, c_hi, hlo, hhi, hbound⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (fun _ : Unit ↦ W) continuous_const (fun _ ↦ hW)
  refine ⟨c_lo, c_hi, hlo, hhi, fun X ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbound () (WithLp.toLp 2 X.vec)
  rw [norm_toLp_vec, ← weightedVecNormSq_eq_toQuadraticForm'] at h1 h2
  exact ⟨h1, h2⟩

private lemma popMoment_eq_neg_mul {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ)
    (D_f Γ₀ A₀ A : Matrix n n ℝ) :
    popMoment δ D_f Γ₀ (effectiveOperator δ D_f A₀ * Γ₀) A = -((A - A₀) * D_f * Γ₀) := by
  have h0 : sampleMoment δ D_f Γ₀ (effectiveOperator δ D_f A₀ * Γ₀) A₀ = 0 := by
    rw [sampleMoment_def, sub_self]
  have hsub := sampleMoment_sub δ D_f Γ₀ (effectiveOperator δ D_f A₀ * Γ₀) A A₀
  rw [h0, sub_zero] at hsub
  simpa only [popMoment_def, sampleMoment_def] using hsub

/-- **Strong GMM identification inequality**: when `D_f` and `Γ₀` are invertible, `W` is
positive definite, and `Γ₁ = [(1 - δ) I + A₀ D_f] Γ₀`, the population objective satisfies
`c₀ * ‖A - A₀‖_F² ≤ popGmmObjective δ D_f Γ₀ Γ₁ W A` for a strictly positive constant `c₀ > 0`. -/
theorem exists_pos_popGmmObjective_ge {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) {D_f Γ₀ : Matrix n n ℝ} (hDf : IsUnit D_f) (hΓ₀ : IsUnit Γ₀)
    {W : Matrix (n × n) (n × n) ℝ} (hW : W.PosDef)
    (Γ₁ A₀ : Matrix n n ℝ) (hΓ₁ : Γ₁ = effectiveOperator δ D_f A₀ * Γ₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ A : Matrix n n ℝ, c₀ * ‖A - A₀‖ ^ 2 ≤ popGmmObjective δ D_f Γ₀ Γ₁ W A := by
  obtain ⟨c_lo, _, hc_lo, _, hW_bound⟩ := exists_pos_bounds_weightedVecNormSq hW
  let U : Matrix n n ℝ := D_f * Γ₀
  have hU : IsUnit U := hDf.mul hΓ₀
  have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  let K : ℝ := max ‖U⁻¹‖ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨c_lo / K ^ 2, by positivity, fun A ↦ ?_⟩
  have hfactor : A - A₀ = ((A - A₀) * U) * U⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU_det, Matrix.mul_one]
  have hnorm_le : ‖A - A₀‖ ≤ K * ‖popMoment δ D_f Γ₀ Γ₁ A‖ := by
    calc
      ‖A - A₀‖ = ‖((A - A₀) * U) * U⁻¹‖ := by nth_rw 1 [hfactor]
      _ ≤ ‖(A - A₀) * U‖ * ‖U⁻¹‖ := Matrix.frobenius_norm_mul _ _
      _ = ‖-((A - A₀) * D_f * Γ₀)‖ * ‖U⁻¹‖ := by
            rw [norm_neg, Matrix.mul_assoc]
      _ = ‖popMoment δ D_f Γ₀ Γ₁ A‖ * ‖U⁻¹‖ := by
            rw [hΓ₁, popMoment_eq_neg_mul]
      _ ≤ ‖popMoment δ D_f Γ₀ Γ₁ A‖ * K :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
      _ = K * ‖popMoment δ D_f Γ₀ Γ₁ A‖ := mul_comm _ _
  have hsq : ‖A - A₀‖ ^ 2 ≤ K ^ 2 * ‖popMoment δ D_f Γ₀ Γ₁ A‖ ^ 2 := by
    calc
      ‖A - A₀‖ ^ 2 ≤ (K * ‖popMoment δ D_f Γ₀ Γ₁ A‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = K ^ 2 * ‖popMoment δ D_f Γ₀ Γ₁ A‖ ^ 2 := mul_pow _ _ _
  calc
    (c_lo / K ^ 2) * ‖A - A₀‖ ^ 2
        ≤ (c_lo / K ^ 2) * (K ^ 2 * ‖popMoment δ D_f Γ₀ Γ₁ A‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = c_lo * ‖popMoment δ D_f Γ₀ Γ₁ A‖ ^ 2 := by field_simp [hK_pos.ne']
    _ ≤ weightedVecNormSq W (popMoment δ D_f Γ₀ Γ₁ A) := (hW_bound _).1
    _ = popGmmObjective δ D_f Γ₀ Γ₁ W A := (popGmmObjective_def _ _ _ _ _ _).symm

private lemma weightedVecNormSq_eq_inner {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix (n × n) (n × n) ℝ) (X : Matrix n n ℝ) :
    weightedVecNormSq W X = ⟪WithLp.toLp 2 X.vec, W.toEuclideanLin (WithLp.toLp 2 X.vec)⟫_ℝ := by
  rw [weightedVecNormSq_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private lemma abs_weightedVecNormSq_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix (n × n) (n × n) ℝ) (X Y : Matrix n n ℝ) :
    |weightedVecNormSq W X - weightedVecNormSq W Y| ≤ ‖W‖ * ‖X - Y‖ * (‖X‖ + ‖Y‖) := by
  let x : EuclideanSpace ℝ (n × n) := WithLp.toLp 2 X.vec
  let y : EuclideanSpace ℝ (n × n) := WithLp.toLp 2 Y.vec
  let T : EuclideanSpace ℝ (n × n) →ₗ[ℝ] EuclideanSpace ℝ (n × n) := W.toEuclideanLin
  have hdecomp : weightedVecNormSq W X - weightedVecNormSq W Y =
      ⟪x - y, T x⟫_ℝ + ⟪y, T (x - y)⟫_ℝ := by
    rw [weightedVecNormSq_eq_inner W X, weightedVecNormSq_eq_inner W Y,
      inner_sub_left, map_sub, inner_sub_right]
    dsimp only [x, y, T]
    ring
  have hx_norm : ‖x‖ = ‖X‖ := norm_toLp_vec X
  have hy_norm : ‖y‖ = ‖Y‖ := norm_toLp_vec Y
  have hxy_norm : ‖x - y‖ = ‖X - Y‖ := by
    have hxy : x - y = WithLp.toLp 2 (X - Y).vec := rfl
    rw [hxy, norm_toLp_vec]
  rw [hdecomp]
  calc
    |⟪x - y, T x⟫_ℝ + ⟪y, T (x - y)⟫_ℝ|
        ≤ |⟪x - y, T x⟫_ℝ| + |⟪y, T (x - y)⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖x - y‖ * ‖T x‖ + ‖y‖ * ‖T (x - y)‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖x - y‖ * (‖W‖ * ‖x‖) + ‖y‖ * (‖W‖ * ‖x - y‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_frobenius_mul W x)
              (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_frobenius_mul W (x - y))
              (norm_nonneg _))
    _ = ‖W‖ * ‖X - Y‖ * (‖X‖ + ‖Y‖) := by
          rw [hx_norm, hy_norm, hxy_norm]
          ring

private lemma weightedVecNormSq_diff_bound {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix (n × n) (n × n) ℝ) (X Y : Matrix n n ℝ) {K₁ K₂ d : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) (hd : 0 ≤ d)
    (hXY : ‖X - Y‖ ≤ K₁ * d) (hY : ‖Y‖ ≤ K₂) :
    |weightedVecNormSq W X - weightedVecNormSq W Y| ≤
      (‖W‖ * K₁ * (K₁ + 2 * K₂) + 1) * (d + d ^ 2) := by
  have hX : ‖X‖ ≤ K₁ * d + K₂ := by
    have htri : ‖X‖ ≤ ‖X - Y‖ + ‖Y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (X - Y) Y
    linarith
  have hW_nn : 0 ≤ ‖W‖ := norm_nonneg W
  have h1 : |weightedVecNormSq W X - weightedVecNormSq W Y| ≤
      ‖W‖ * (K₁ * d) * (K₁ * d + 2 * K₂) := by
    refine (abs_weightedVecNormSq_sub_le W X Y).trans ?_
    have hmul1 : ‖W‖ * ‖X - Y‖ ≤ ‖W‖ * (K₁ * d) := mul_le_mul_of_nonneg_left hXY hW_nn
    exact mul_le_mul hmul1 (by linarith) (add_nonneg (norm_nonneg X) (norm_nonneg Y))
      (mul_nonneg hW_nn (mul_nonneg hK₁.le hd))
  have hc1 : ‖W‖ * K₁ ^ 2 ≤ ‖W‖ * K₁ * (K₁ + 2 * K₂) + 1 := by
    have : 0 ≤ ‖W‖ * K₁ * (2 * K₂) := by positivity
    nlinarith [sq K₁]
  have hc2 : ‖W‖ * K₁ * (2 * K₂) ≤ ‖W‖ * K₁ * (K₁ + 2 * K₂) + 1 := by
    have : 0 ≤ ‖W‖ * K₁ ^ 2 := by positivity
    nlinarith [sq K₁]
  calc
    |weightedVecNormSq W X - weightedVecNormSq W Y|
        ≤ ‖W‖ * (K₁ * d) * (K₁ * d + 2 * K₂) := h1
    _ = ‖W‖ * K₁ ^ 2 * d ^ 2 + (‖W‖ * K₁ * (2 * K₂)) * d := by ring
    _ ≤ (‖W‖ * K₁ * (K₁ + 2 * K₂) + 1) * d ^ 2 +
          (‖W‖ * K₁ * (K₁ + 2 * K₂) + 1) * d :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 (sq_nonneg d))
            (mul_le_mul_of_nonneg_right hc2 hd)
    _ = (‖W‖ * K₁ * (K₁ + 2 * K₂) + 1) * (d + d ^ 2) := by ring

/-- **Uniform deterministic modulus of convergence** for the sample GMM objective on bounded
matrix sets `{A | ‖A‖_F ≤ R}`: the discrepancy `|gmmObjective ... A - popGmmObjective ... A|`
is bounded uniformly in `A` by a linear-quadratic function of `‖Γ̂₀ - Γ₀‖_F + ‖Γ̂₁ - Γ₁‖_F`. -/
theorem abs_gmmObjective_sub_popGmmObjective_le {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f Γ₀ Γ₁ : Matrix n n ℝ) (W : Matrix (n × n) (n × n) ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ Γ₀_hat Γ₁_hat A : Matrix n n ℝ, ‖A‖ ≤ R →
      |gmmObjective δ D_f Γ₀_hat Γ₁_hat W A - popGmmObjective δ D_f Γ₀ Γ₁ W A| ≤
        C * (‖Γ₀_hat - Γ₀‖ + ‖Γ₁_hat - Γ₁‖ + (‖Γ₀_hat - Γ₀‖ + ‖Γ₁_hat - Γ₁‖) ^ 2) := by
  let K_B : ℝ := |1 - δ| * ‖(1 : Matrix n n ℝ)‖ + R * ‖D_f‖
  have hKB_nonneg : 0 ≤ K_B := by positivity
  let K₁ : ℝ := max K_B 1
  have hK₁_ge1 : 1 ≤ K₁ := le_max_right _ _
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁_ge1
  have hK₁_geKB : K_B ≤ K₁ := le_max_left _ _
  let K₂ : ℝ := ‖Γ₁‖ + K_B * ‖Γ₀‖
  have hK₂_nonneg : 0 ≤ K₂ := by positivity
  refine ⟨‖W‖ * K₁ * (K₁ + 2 * K₂) + 1, by positivity, fun Γ₀_hat Γ₁_hat A hA ↦ ?_⟩
  have hB_norm : ‖effectiveOperator δ D_f A‖ ≤ K_B := by
    rw [effectiveOperator_def]
    calc
      ‖(1 - δ) • (1 : Matrix n n ℝ) + A * D_f‖
          ≤ ‖(1 - δ) • (1 : Matrix n n ℝ)‖ + ‖A * D_f‖ := norm_add_le _ _
      _ ≤ |1 - δ| * ‖(1 : Matrix n n ℝ)‖ + ‖A‖ * ‖D_f‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add_right (Matrix.frobenius_norm_mul A D_f) _
      _ ≤ |1 - δ| * ‖(1 : Matrix n n ℝ)‖ + R * ‖D_f‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_right hA (norm_nonneg D_f)) _
  have hXY_diff : sampleMoment δ D_f Γ₀_hat Γ₁_hat A - popMoment δ D_f Γ₀ Γ₁ A =
      (Γ₁_hat - Γ₁) - effectiveOperator δ D_f A * (Γ₀_hat - Γ₀) := by
    rw [sampleMoment_def, popMoment_def, Matrix.mul_sub]
    abel
  have hd_nonneg : 0 ≤ ‖Γ₀_hat - Γ₀‖ + ‖Γ₁_hat - Γ₁‖ := by positivity
  have hXY_norm : ‖sampleMoment δ D_f Γ₀_hat Γ₁_hat A - popMoment δ D_f Γ₀ Γ₁ A‖ ≤
      K₁ * (‖Γ₀_hat - Γ₀‖ + ‖Γ₁_hat - Γ₁‖) := by
    rw [hXY_diff]
    calc
      ‖(Γ₁_hat - Γ₁) - effectiveOperator δ D_f A * (Γ₀_hat - Γ₀)‖
          ≤ ‖Γ₁_hat - Γ₁‖ + ‖effectiveOperator δ D_f A * (Γ₀_hat - Γ₀)‖ := norm_sub_le _ _
      _ ≤ ‖Γ₁_hat - Γ₁‖ + ‖effectiveOperator δ D_f A‖ * ‖Γ₀_hat - Γ₀‖ :=
            add_le_add_right (Matrix.frobenius_norm_mul _ _) _
      _ ≤ 1 * ‖Γ₁_hat - Γ₁‖ + K_B * ‖Γ₀_hat - Γ₀‖ := by
            rw [one_mul]
            exact add_le_add_right
              (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg _)) _
      _ ≤ K₁ * ‖Γ₁_hat - Γ₁‖ + K₁ * ‖Γ₀_hat - Γ₀‖ :=
            add_le_add
              (mul_le_mul_of_nonneg_right hK₁_ge1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hK₁_geKB (norm_nonneg _))
      _ = K₁ * (‖Γ₀_hat - Γ₀‖ + ‖Γ₁_hat - Γ₁‖) := by ring
  have hY_norm : ‖popMoment δ D_f Γ₀ Γ₁ A‖ ≤ K₂ := by
    rw [popMoment_def]
    calc
      ‖Γ₁ - effectiveOperator δ D_f A * Γ₀‖
          ≤ ‖Γ₁‖ + ‖effectiveOperator δ D_f A * Γ₀‖ := norm_sub_le _ _
      _ ≤ ‖Γ₁‖ + ‖effectiveOperator δ D_f A‖ * ‖Γ₀‖ :=
            add_le_add_right (Matrix.frobenius_norm_mul _ _) _
      _ ≤ ‖Γ₁‖ + K_B * ‖Γ₀‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg Γ₀)) _
  rw [gmmObjective_def, popGmmObjective_def]
  exact weightedVecNormSq_diff_bound W _ _ hK₁_pos hK₂_nonneg hd_nonneg hXY_norm hY_norm

/-- **Consistency of the minimum-distance / GMM estimator from sample-moment convergence**:
Suppose the parameter space `𝒜` is compact with `A₀ ∈ 𝒜`, `D_f` and `Γ₀` are invertible, `W` is
positive definite, and `Γ₁ = [(1 - δ) I + A₀ D_f] Γ₀`. If `(Γ̂₀, Γ̂₁) → (Γ₀, Γ₁)` in probability
and `Â ∈ 𝒜` minimizes `‖M̂(A)‖_W²` up to an asymptotically negligible tolerance `r_T → 0` in
probability, then `Â → A₀` in probability. -/
theorem gmm_consistency_of_moment_conv {ι n : Type*} [Fintype n] [DecidableEq n]
    {l : Filter ι} {Ω : ι → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : (T : ι) → Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    (δ : ℝ) {D_f Γ₀ : Matrix n n ℝ} (hDf : IsUnit D_f) (hΓ₀ : IsUnit Γ₀)
    {W : Matrix (n × n) (n × n) ℝ} (hW : W.PosDef)
    (Γ₁ A₀ : Matrix n n ℝ) (hΓ₁ : Γ₁ = effectiveOperator δ D_f A₀ * Γ₀)
    {𝒜 : Set (Matrix n n ℝ)} (h𝒜 : IsCompact 𝒜) (hA₀ : A₀ ∈ 𝒜)
    (A_hat Γ₀_hat Γ₁_hat : (T : ι) → Ω T → Matrix n n ℝ) (r : (T : ι) → Ω T → ℝ)
    (hmem : ∀ T ω, A_hat T ω ∈ 𝒜)
    (hmin : ∀ T ω,
      gmmObjective δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) W (A_hat T ω) ≤
        gmmObjective δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) W A₀ + r T ω)
    (hΓ₀_conv : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ ‖Γ₀_hat T ω - Γ₀‖}) l (𝓝 0))
    (hΓ₁_conv : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ ‖Γ₁_hat T ω - Γ₁‖}) l (𝓝 0))
    (hr_conv : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ |r T ω|}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun T ↦ (P T).real {ω | ε ≤ ‖A_hat T ω - A₀‖}) l (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := h𝒜.isBounded.exists_norm_le
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hR_bound : ∀ A ∈ 𝒜, ‖A‖ ≤ R := fun A hA ↦ (hR₀ A hA).trans (le_max_left _ _)
  obtain ⟨c₀, hc₀_pos, hident⟩ := exists_pos_popGmmObjective_ge δ hDf hΓ₀ hW Γ₁ A₀ hΓ₁
  obtain ⟨C, hC_pos, hmod⟩ := abs_gmmObjective_sub_popGmmObjective_le δ D_f Γ₀ Γ₁ W hR_nonneg
  have hpop0 : popGmmObjective δ D_f Γ₀ Γ₁ W A₀ = 0 := by
    rw [popGmmObjective_def, hΓ₁, popMoment_eq_neg_mul, sub_self, Matrix.zero_mul,
      Matrix.zero_mul, neg_zero, weightedVecNormSq_def, Matrix.vec_zero, zero_dotProduct]
  intro ε hε
  let η : ℝ := min (1 / 2) (c₀ * ε ^ 2 / (16 * C))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_bound : η ≤ c₀ * ε ^ 2 / (16 * C) := min_le_right _ _
  let η' : ℝ := c₀ * ε ^ 2 / 4
  have hη'_pos : 0 < η' := by positivity
  have hsub : ∀ T, {ω | ε ≤ ‖A_hat T ω - A₀‖} ⊆
      {ω | η ≤ ‖Γ₀_hat T ω - Γ₀‖} ∪ {ω | η ≤ ‖Γ₁_hat T ω - Γ₁‖} ∪
        {ω | η' ≤ |r T ω|} := by
    intro T ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    obtain ⟨⟨h0, h1⟩, hr⟩ := hlt
    let d : ℝ := ‖Γ₀_hat T ω - Γ₀‖ + ‖Γ₁_hat T ω - Γ₁‖
    have hd_nonneg : 0 ≤ d := by positivity
    have hd_lt : d < 2 * η := by linarith
    have hd_le1 : d ≤ 1 := by linarith
    have hd_sq : d ^ 2 ≤ d := by nlinarith
    have hgap1 := hmod (Γ₀_hat T ω) (Γ₁_hat T ω) (A_hat T ω) (hR_bound _ (hmem T ω))
    have hgap0 := hmod (Γ₀_hat T ω) (Γ₁_hat T ω) A₀ (hR_bound A₀ hA₀)
    have h1_ub : popGmmObjective δ D_f Γ₀ Γ₁ W (A_hat T ω) -
        gmmObjective δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) W (A_hat T ω) ≤ C * (d + d ^ 2) := by
      rw [← neg_sub]
      exact (neg_le_abs _).trans hgap1
    have h0_ub : gmmObjective δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) W A₀ -
        popGmmObjective δ D_f Γ₀ Γ₁ W A₀ ≤ C * (d + d ^ 2) :=
      (le_abs_self _).trans hgap0
    have hobj_le : popGmmObjective δ D_f Γ₀ Γ₁ W (A_hat T ω) ≤
        2 * C * (d + d ^ 2) + |r T ω| := by
      have hm := hmin T ω
      have hr_le : r T ω ≤ |r T ω| := le_abs_self _
      linarith
    have h2C_lt : 2 * C * (d + d ^ 2) < c₀ * ε ^ 2 / 2 := by
      have h16 : η * (16 * C) ≤ c₀ * ε ^ 2 :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * C)).mp hη_bound
      calc
        2 * C * (d + d ^ 2) ≤ 2 * C * (2 * d) := by nlinarith
        _ = 4 * C * d := by ring
        _ < 4 * C * (2 * η) := by nlinarith
        _ = (η * (16 * C)) / 2 := by ring
        _ ≤ c₀ * ε ^ 2 / 2 := by linarith
    have hlow : c₀ * ε ^ 2 ≤ popGmmObjective δ D_f Γ₀ Γ₁ W (A_hat T ω) := by
      calc
        c₀ * ε ^ 2 ≤ c₀ * ‖A_hat T ω - A₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hω 2) hc₀_pos.le
        _ ≤ popGmmObjective δ D_f Γ₀ Γ₁ W (A_hat T ω) := hident (A_hat T ω)
    dsimp only [η'] at hr
    have hce_pos : 0 < c₀ * ε ^ 2 := by positivity
    linarith
  have hsum_zero : Tendsto (fun T ↦
      ((P T).real {ω | η ≤ ‖Γ₀_hat T ω - Γ₀‖} + (P T).real {ω | η ≤ ‖Γ₁_hat T ω - Γ₁‖}) +
        (P T).real {ω | η' ≤ |r T ω|}) l (𝓝 0) := by
    simpa only [add_zero] using ((hΓ₀_conv η hη_pos).add (hΓ₁_conv η hη_pos)).add
      (hr_conv η' hη'_pos)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum_zero
  calc
    (P T).real {ω | ε ≤ ‖A_hat T ω - A₀‖}
        ≤ (P T).real ({ω | η ≤ ‖Γ₀_hat T ω - Γ₀‖} ∪ {ω | η ≤ ‖Γ₁_hat T ω - Γ₁‖} ∪
            {ω | η' ≤ |r T ω|}) := measureReal_mono (hsub T)
    _ ≤ (P T).real ({ω | η ≤ ‖Γ₀_hat T ω - Γ₀‖} ∪ {ω | η ≤ ‖Γ₁_hat T ω - Γ₁‖}) +
          (P T).real {ω | η' ≤ |r T ω|} := measureReal_union_le _ _
    _ ≤ ((P T).real {ω | η ≤ ‖Γ₀_hat T ω - Γ₀‖} + (P T).real {ω | η ≤ ‖Γ₁_hat T ω - Γ₁‖}) +
          (P T).real {ω | η' ≤ |r T ω|} :=
          add_le_add_left (measureReal_union_le _ _) _

/-- Exact-minimizer (`IsMinOn`) consistency of the minimum-distance / GMM estimator from
sample-moment convergence. -/
theorem gmm_consistency_isMinOn_of_moment_conv {ι n : Type*} [Fintype n] [DecidableEq n]
    {l : Filter ι} {Ω : ι → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : (T : ι) → Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    (δ : ℝ) {D_f Γ₀ : Matrix n n ℝ} (hDf : IsUnit D_f) (hΓ₀ : IsUnit Γ₀)
    {W : Matrix (n × n) (n × n) ℝ} (hW : W.PosDef)
    (Γ₁ A₀ : Matrix n n ℝ) (hΓ₁ : Γ₁ = effectiveOperator δ D_f A₀ * Γ₀)
    {𝒜 : Set (Matrix n n ℝ)} (h𝒜 : IsCompact 𝒜) (hA₀ : A₀ ∈ 𝒜)
    (A_hat Γ₀_hat Γ₁_hat : (T : ι) → Ω T → Matrix n n ℝ)
    (hmem : ∀ T ω, A_hat T ω ∈ 𝒜)
    (hmin : ∀ T ω, IsMinOn (gmmObjective δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) W) 𝒜 (A_hat T ω))
    (hΓ₀_conv : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ ‖Γ₀_hat T ω - Γ₀‖}) l (𝓝 0))
    (hΓ₁_conv : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ ‖Γ₁_hat T ω - Γ₁‖}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun T ↦ (P T).real {ω | ε ≤ ‖A_hat T ω - A₀‖}) l (𝓝 0) :=
  gmm_consistency_of_moment_conv δ hDf hΓ₀ hW Γ₁ A₀ hΓ₁ h𝒜 hA₀ A_hat Γ₀_hat Γ₁_hat (fun _ _ ↦ 0)
    hmem (fun T ω ↦ (hmin T ω hA₀).trans (le_add_of_nonneg_right le_rfl)) hΓ₀_conv hΓ₁_conv
    fun η hη ↦ by simpa [not_le.mpr hη] using tendsto_const_nhds

/-- Fixed-probability-space `TendstoInMeasure` consistency of the GMM estimator from
sample-moment convergence. -/
theorem gmm_consistency_tendstoInMeasure_of_moment_conv {ι n Ω : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι}
    (δ : ℝ) {D_f Γ₀ : Matrix n n ℝ} (hDf : IsUnit D_f) (hΓ₀ : IsUnit Γ₀)
    {W : Matrix (n × n) (n × n) ℝ} (hW : W.PosDef)
    (Γ₁ A₀ : Matrix n n ℝ) (hΓ₁ : Γ₁ = effectiveOperator δ D_f A₀ * Γ₀)
    {𝒜 : Set (Matrix n n ℝ)} (h𝒜 : IsCompact 𝒜) (hA₀ : A₀ ∈ 𝒜)
    (A_hat Γ₀_hat Γ₁_hat : ι → Ω → Matrix n n ℝ)
    (hmem : ∀ T ω, A_hat T ω ∈ 𝒜)
    (hmin : ∀ T ω, IsMinOn (gmmObjective δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) W) 𝒜 (A_hat T ω))
    (hΓ₀_conv : TendstoInMeasure P Γ₀_hat l (fun _ ↦ Γ₀))
    (hΓ₁_conv : TendstoInMeasure P Γ₁_hat l (fun _ ↦ Γ₁)) :
    TendstoInMeasure P A_hat l (fun _ ↦ A₀) := by
  rw [tendstoInMeasure_iff_dist] at hΓ₀_conv hΓ₁_conv ⊢
  intro ε hε
  have hreal : Tendsto (fun T ↦ P.real {ω | ε ≤ ‖A_hat T ω - A₀‖}) l (𝓝 0) :=
    gmm_consistency_isMinOn_of_moment_conv (P := fun _ ↦ P) δ hDf hΓ₀ hW Γ₁ A₀ hΓ₁ h𝒜 hA₀
      A_hat Γ₀_hat Γ₁_hat hmem hmin
      (fun η hη ↦ by
        have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hΓ₀_conv η hη)
        simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real, dist_eq_norm] using h0)
      (fun η hη ↦ by
        have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hΓ₁_conv η hη)
        simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real, dist_eq_norm] using h0)
      ε hε
  have hconv : Tendsto (fun T ↦ ENNReal.ofReal (P.real {ω | ε ≤ ‖A_hat T ω - A₀‖})) l (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  refine hconv.congr fun T ↦ ?_
  rw [MeasureTheory.ofReal_measureReal]
  congr 1

/-- **Consistency of the minimum-distance / GMM estimator under the dynamic network DGP**:
Suppose `{z_t}` follows `z_{t+1} = [(1 - δ) I + A₀ D_f] z_t + ε_t` and is stationary and ergodic
with square-integrable coordinates, `ε_0` has mean zero and is independent of `ℱ_0`, `D_f` and
`Γ₀ = E[z_0 z_0ᵀ]` are invertible, `W` is positive definite, and `𝒜` is compact with `A₀ ∈ 𝒜`.
If `Â_T ∈ 𝒜` minimizes `‖M̂_T(A)‖_W²` up to an asymptotically negligible tolerance `r_T → 0` in
probability, then `Â_T → A₀` in probability. -/
theorem thm_5_1_gmm_consistency {n Ω₀ : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    (δ : ℝ) {D_f A₀ : Matrix n n ℝ} (hDf : IsUnit D_f)
    {z ε : ℕ → Ω₀ → n → ℝ} {ℱ : Filtration ℕ ‹MeasurableSpace Ω₀›}
    (hΓ₀ : IsUnit (Matrix.of fun i j ↦ ∫ ω, z 0 ω i * z 0 ω j ∂P))
    {W : Matrix (n × n) (n × n) ℝ} (hW : W.PosDef)
    {𝒜 : Set (Matrix n n ℝ)} (h𝒜 : IsCompact 𝒜) (hA₀ : A₀ ∈ 𝒜)
    (A_hat : ℕ → Ω₀ → Matrix n n ℝ) (r : ℕ → Ω₀ → ℝ)
    (hz_dgp : ∀ t ω, z (t + 1) ω = effectiveOperator δ D_f A₀ *ᵥ z t ω + ε t ω)
    (hz_erg : IsErgodicProcess z P)
    (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P)
    (hε_memLp0 : ∀ i, MemLp (fun ω ↦ ε 0 ω i) 2 P)
    (hε_indep0 : Indep (ℱ 0) (MeasurableSpace.comap (ε 0) inferInstance) P)
    (hz0_meas : StronglyMeasurable[ℱ 0] (z 0))
    (hε0_mean : ∀ i, ∫ ω, ε 0 ω i ∂P = 0)
    (hmem : ∀ T ω, A_hat T ω ∈ 𝒜)
    (hmin : ∀ T ω,
      gmmObjective δ D_f (sampleCov (fun t ↦ z t ω) T) (sampleLagCov (fun t ↦ z t ω) T)
        W (A_hat T ω) ≤
      gmmObjective δ D_f (sampleCov (fun t ↦ z t ω) T) (sampleLagCov (fun t ↦ z t ω) T)
        W A₀ + r T ω)
    (hr_conv : ∀ η > 0, Tendsto (fun T ↦ P.real {ω | η ≤ |r T ω|}) atTop (𝓝 0)) :
    ∀ η > 0, Tendsto (fun T ↦ P.real {ω | η ≤ ‖A_hat T ω - A₀‖}) atTop (𝓝 0) := by
  have hΓ₁ : (Matrix.of fun i j ↦ ∫ ω, z 1 ω i * z 0 ω j ∂P) =
      effectiveOperator δ D_f A₀ * (Matrix.of fun i j ↦ ∫ ω, z 0 ω i * z 0 ω j ∂P) :=
    sub_eq_zero.mp
      (popMoment_eq_zero_of_dgp hz_dgp hz_memLp hε_memLp0 hε_indep0 hz0_meas hε0_mean)
  exact gmm_consistency_of_moment_conv (P := fun _ ↦ P) δ hDf hΓ₀ hW _ A₀ hΓ₁ h𝒜 hA₀
    A_hat (fun T ω ↦ sampleCov (fun t ↦ z t ω) T) (fun T ω ↦ sampleLagCov (fun t ↦ z t ω) T)
    r hmem hmin
    (tendsto_measureReal_sampleCov_of_ergodic hz_erg hz_memLp)
    (tendsto_measureReal_sampleLagCov_of_ergodic hz_erg hz_memLp)
    hr_conv

/-- Exact-minimizer (`IsMinOn`) consistency of the minimum-distance / GMM estimator under the
dynamic network DGP. -/
theorem thm_5_1_gmm_consistency_isMinOn {n Ω₀ : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    (δ : ℝ) {D_f A₀ : Matrix n n ℝ} (hDf : IsUnit D_f)
    {z ε : ℕ → Ω₀ → n → ℝ} {ℱ : Filtration ℕ ‹MeasurableSpace Ω₀›}
    (hΓ₀ : IsUnit (Matrix.of fun i j ↦ ∫ ω, z 0 ω i * z 0 ω j ∂P))
    {W : Matrix (n × n) (n × n) ℝ} (hW : W.PosDef)
    {𝒜 : Set (Matrix n n ℝ)} (h𝒜 : IsCompact 𝒜) (hA₀ : A₀ ∈ 𝒜)
    (A_hat : ℕ → Ω₀ → Matrix n n ℝ)
    (hz_dgp : ∀ t ω, z (t + 1) ω = effectiveOperator δ D_f A₀ *ᵥ z t ω + ε t ω)
    (hz_erg : IsErgodicProcess z P)
    (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P)
    (hε_memLp0 : ∀ i, MemLp (fun ω ↦ ε 0 ω i) 2 P)
    (hε_indep0 : Indep (ℱ 0) (MeasurableSpace.comap (ε 0) inferInstance) P)
    (hz0_meas : StronglyMeasurable[ℱ 0] (z 0))
    (hε0_mean : ∀ i, ∫ ω, ε 0 ω i ∂P = 0)
    (hmem : ∀ T ω, A_hat T ω ∈ 𝒜)
    (hmin : ∀ T ω, IsMinOn
      (gmmObjective δ D_f (sampleCov (fun t ↦ z t ω) T) (sampleLagCov (fun t ↦ z t ω) T) W)
      𝒜 (A_hat T ω)) :
    ∀ η > 0, Tendsto (fun T ↦ P.real {ω | η ≤ ‖A_hat T ω - A₀‖}) atTop (𝓝 0) := by
  have hΓ₁ : (Matrix.of fun i j ↦ ∫ ω, z 1 ω i * z 0 ω j ∂P) =
      effectiveOperator δ D_f A₀ * (Matrix.of fun i j ↦ ∫ ω, z 0 ω i * z 0 ω j ∂P) :=
    sub_eq_zero.mp
      (popMoment_eq_zero_of_dgp hz_dgp hz_memLp hε_memLp0 hε_indep0 hz0_meas hε0_mean)
  exact gmm_consistency_isMinOn_of_moment_conv (P := fun _ ↦ P) δ hDf hΓ₀ hW _ A₀ hΓ₁ h𝒜 hA₀
    A_hat (fun T ω ↦ sampleCov (fun t ↦ z t ω) T) (fun T ω ↦ sampleLagCov (fun t ↦ z t ω) T)
    hmem hmin
    (tendsto_measureReal_sampleCov_of_ergodic hz_erg hz_memLp)
    (tendsto_measureReal_sampleLagCov_of_ergodic hz_erg hz_memLp)

/-- `TendstoInMeasure` consistency of the exact minimum-distance / GMM estimator under the
dynamic network DGP. -/
theorem thm_5_1_gmm_consistency_tendstoInMeasure {n Ω₀ : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    (δ : ℝ) {D_f A₀ : Matrix n n ℝ} (hDf : IsUnit D_f)
    {z ε : ℕ → Ω₀ → n → ℝ} {ℱ : Filtration ℕ ‹MeasurableSpace Ω₀›}
    (hΓ₀ : IsUnit (Matrix.of fun i j ↦ ∫ ω, z 0 ω i * z 0 ω j ∂P))
    {W : Matrix (n × n) (n × n) ℝ} (hW : W.PosDef)
    {𝒜 : Set (Matrix n n ℝ)} (h𝒜 : IsCompact 𝒜) (hA₀ : A₀ ∈ 𝒜)
    (A_hat : ℕ → Ω₀ → Matrix n n ℝ)
    (hz_dgp : ∀ t ω, z (t + 1) ω = effectiveOperator δ D_f A₀ *ᵥ z t ω + ε t ω)
    (hz_erg : IsErgodicProcess z P)
    (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P)
    (hε_memLp0 : ∀ i, MemLp (fun ω ↦ ε 0 ω i) 2 P)
    (hε_indep0 : Indep (ℱ 0) (MeasurableSpace.comap (ε 0) inferInstance) P)
    (hz0_meas : StronglyMeasurable[ℱ 0] (z 0))
    (hε0_mean : ∀ i, ∫ ω, ε 0 ω i ∂P = 0)
    (hmem : ∀ T ω, A_hat T ω ∈ 𝒜)
    (hmin : ∀ T ω, IsMinOn
      (gmmObjective δ D_f (sampleCov (fun t ↦ z t ω) T) (sampleLagCov (fun t ↦ z t ω) T) W)
      𝒜 (A_hat T ω)) :
    TendstoInMeasure P A_hat atTop (fun _ ↦ A₀) := by
  rw [tendstoInMeasure_iff_dist]
  intro η hη
  have hreal : Tendsto (fun T ↦ P.real {ω | η ≤ ‖A_hat T ω - A₀‖}) atTop (𝓝 0) :=
    thm_5_1_gmm_consistency_isMinOn δ hDf hΓ₀ hW h𝒜 hA₀ A_hat hz_dgp hz_erg hz_memLp
      hε_memLp0 hε_indep0 hz0_meas hε0_mean hmem hmin η hη
  have hconv : Tendsto (fun T ↦ ENNReal.ofReal (P.real {ω | η ≤ ‖A_hat T ω - A₀‖}))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  refine hconv.congr fun T ↦ ?_
  rw [MeasureTheory.ofReal_measureReal]
  congr 1

end GmmConsistency

/-! ### Section 5.4: First-Order Stationarity and Asymptotic Normality (Theorem 5.2) -/

section GmmAsymptoticNormality

/-- **First-order optimality equation for GMM**: at any local minimum `A_hat` of
`gmmObjective δ D_f Γ₀_hat Γ₁_hat W` (with symmetric `W`), the gradient vanishes:
`Ĝᵀ W vec(M̂(A_hat)) = 0`. -/
theorem gmm_first_order_stationarity_of_local_min {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f Γ₀_hat Γ₁_hat : Matrix n n ℝ)
    {W : Matrix (n × n) (n × n) ℝ} (hW : W.IsSymm)
    (A_hat : Matrix n n ℝ)
    (hlocal : ∀ᶠ A in 𝓝 A_hat,
      gmmObjective δ D_f Γ₀_hat Γ₁_hat W A_hat ≤ gmmObjective δ D_f Γ₀_hat Γ₁_hat W A) :
    ((gmmJacobian D_f Γ₀_hat)ᵀ * W) *ᵥ (sampleMoment δ D_f Γ₀_hat Γ₁_hat A_hat).vec = 0 := by
  let G : Matrix (n × n) (n × n) ℝ := gmmJacobian D_f Γ₀_hat
  let m₀ : n × n → ℝ := (sampleMoment δ D_f Γ₀_hat Γ₁_hat A_hat).vec
  suffices hzero : ∀ H : Matrix n n ℝ, H.vec ⬝ᵥ ((Gᵀ * W) *ᵥ m₀) = 0 by
    ext p
    have hp := hzero (Matrix.single p.2 p.1 1)
    rw [Matrix.vec_single, single_dotProduct, one_mul] at hp
    exact hp
  intro H
  have hline : Tendsto (fun t : ℝ ↦ A_hat + t • H) (𝓝 0) (𝓝 A_hat) := by
    have hc : Continuous (fun t : ℝ ↦ A_hat + t • H) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using hc.tendsto 0
  have hev : ∀ᶠ t : ℝ in 𝓝 0,
      gmmObjective δ D_f Γ₀_hat Γ₁_hat W A_hat ≤
        gmmObjective δ D_f Γ₀_hat Γ₁_hat W (A_hat + t • H) :=
    hline.eventually hlocal
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let c : ℝ := H.vec ⬝ᵥ ((Gᵀ * W) *ᵥ m₀)
  let q : ℝ := (G *ᵥ H.vec) ⬝ᵥ (W *ᵥ (G *ᵥ H.vec))
  have hquad : ∀ t : ℝ,
      gmmObjective δ D_f Γ₀_hat Γ₁_hat W (A_hat + t • H) -
        gmmObjective δ D_f Γ₀_hat Γ₁_hat W A_hat = 2 * t * c + t ^ 2 * q := by
    intro t
    have hsub := sampleMoment_vec_sub δ D_f Γ₀_hat Γ₁_hat (A_hat + t • H) A_hat
    have hdiff : (A_hat + t • H - A_hat).vec = t • H.vec := by
      rw [add_sub_cancel_left, Matrix.vec_smul]
    rw [hdiff, Matrix.mulVec_smul] at hsub
    have hm_t : (sampleMoment δ D_f Γ₀_hat Γ₁_hat (A_hat + t • H)).vec =
        m₀ + t • (G *ᵥ H.vec) := by
      dsimp only [m₀, G]
      rw [← hsub, add_sub_cancel]
    have hsym_cross : (G *ᵥ H.vec) ⬝ᵥ (W *ᵥ m₀) = m₀ ⬝ᵥ (W *ᵥ (G *ᵥ H.vec)) := by
      rw [Matrix.dotProduct_mulVec]
      nth_rw 1 [← hW.eq]
      rw [Matrix.vecMul_transpose, dotProduct_comm]
    have hm₀_c : m₀ ⬝ᵥ (W *ᵥ (G *ᵥ H.vec)) = c := by
      dsimp only [c]
      calc
        m₀ ⬝ᵥ (W *ᵥ (G *ᵥ H.vec))
            = (G *ᵥ H.vec) ⬝ᵥ (W *ᵥ m₀) := hsym_cross.symm
        _ = (H.vec ᵥ* Gᵀ) ⬝ᵥ (W *ᵥ m₀) := by rw [← Matrix.vecMul_transpose]
        _ = H.vec ⬝ᵥ (Gᵀ *ᵥ (W *ᵥ m₀)) :=
              (Matrix.dotProduct_mulVec H.vec Gᵀ (W *ᵥ m₀)).symm
        _ = H.vec ⬝ᵥ ((Gᵀ * W) *ᵥ m₀) := by rw [Matrix.mulVec_mulVec]
    rw [gmmObjective_def, gmmObjective_def, weightedVecNormSq_def, weightedVecNormSq_def, hm_t]
    simp only [dotProduct_add, Matrix.mulVec_add, add_dotProduct, dotProduct_smul,
      Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
    rw [hsym_cross, hm₀_c]
    dsimp only [q]
    ring
  have hpos_t : ∀ t : ℝ, |t| < r → 0 ≤ 2 * t * c + t ^ 2 * q := by
    intro t ht
    rw [← hquad t, sub_nonneg]
    exact hr (by simpa only [Real.dist_eq, sub_zero] using ht)
  by_contra hc_ne
  rcases lt_trichotomy c 0 with hc_neg | hc0 | hc_pos
  · let t : ℝ := min (r / 2) ((-c) / (|q| + 1))
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos (neg_pos.mpr hc_neg) (by positivity))
    have ht_lt_r : |t| < r := by
      rw [abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := hpos_t t ht_lt_r
    have ht_le : t ≤ (-c) / (|q| + 1) := min_le_right _ _
    have hq_le : t * q ≤ -c := by
      calc
        t * q ≤ t * |q| := mul_le_mul_of_nonneg_left (le_abs_self q) ht_pos.le
        _ ≤ t * (|q| + 1) := by linarith
        _ ≤ (-c) := (le_div_iff₀ (by positivity : (0 : ℝ) < |q| + 1)).mp ht_le
    nlinarith
  · exact hc_ne hc0
  · let t : ℝ := -(min (r / 2) (c / (|q| + 1)))
    have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min (by positivity) (div_pos hc_pos (by positivity)))
    have ht_lt_r : |t| < r := by
      dsimp only [t]
      rw [abs_neg, abs_of_pos (lt_min (by positivity) (div_pos hc_pos (by positivity)))]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := hpos_t t ht_lt_r
    have ht_le : (-t) ≤ c / (|q| + 1) := by
      dsimp only [t]
      rw [neg_neg]
      exact min_le_right _ _
    have hq_le : (-t) * q ≤ c := by
      calc
        (-t) * q ≤ (-t) * |q| :=
            mul_le_mul_of_nonneg_left (le_abs_self q) (neg_nonneg.mpr ht_neg.le)
        _ ≤ (-t) * (|q| + 1) := by linarith
        _ ≤ c := (le_div_iff₀ (by positivity : (0 : ℝ) < |q| + 1)).mp ht_le
    nlinarith

/-- When `D_f` and `Γ₀` are invertible, the GMM Jacobian `G = -((Γ₀ᵀ D_fᵀ) ⊗ₖ I_n)` is
invertible (`IsUnit`). -/
theorem isUnit_gmmJacobian {n : Type*} [Fintype n] [DecidableEq n]
    {D_f Γ₀ : Matrix n n ℝ} (hDf : IsUnit D_f) (hΓ₀ : IsUnit Γ₀) :
    IsUnit (gmmJacobian D_f Γ₀) := by
  have hΓ₀T : IsUnit Γ₀ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det Γ₀).mp hΓ₀
  have hDfT : IsUnit D_fᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det D_f).mp hDf
  let M : Matrix n n ℝ := Γ₀ᵀ * D_fᵀ
  have hM : IsUnit M := hΓ₀T.mul hDfT
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  let G : Matrix (n × n) (n × n) ℝ := gmmJacobian D_f Γ₀
  let Ginv : Matrix (n × n) (n × n) ℝ := -(M⁻¹ ⊗ₖ (1 : Matrix n n ℝ))
  have hkron_mul : ∀ (A B C D : Matrix n n ℝ), (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) :=
    fun A B C D ↦ (Matrix.mul_kronecker_mul A C B D).symm
  have hmul1 : G * Ginv = 1 := by
    dsimp only [G, Ginv]
    rw [gmmJacobian_def, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    change (M ⊗ₖ (1 : Matrix n n ℝ)) * (M⁻¹ ⊗ₖ 1) = 1
    rw [hkron_mul, Matrix.mul_nonsing_inv _ hM_det, Matrix.mul_one, Matrix.one_kronecker_one]
  have hmul2 : Ginv * G = 1 := by
    dsimp only [G, Ginv]
    rw [gmmJacobian_def, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    change (M⁻¹ ⊗ₖ (1 : Matrix n n ℝ)) * (M ⊗ₖ 1) = 1
    rw [hkron_mul, Matrix.nonsing_inv_mul _ hM_det, Matrix.mul_one, Matrix.one_kronecker_one]
  exact ⟨⟨G, Ginv, hmul1, hmul2⟩, rfl⟩

/-- When `G` is invertible and `W` is positive definite, `Gᵀ W G` is positive definite. -/
theorem posDef_gmmGram {m : Type*} [Fintype m] [DecidableEq m]
    {G W : Matrix m m ℝ} (hG : IsUnit G) (hW : W.PosDef) :
    (Gᵀ * W * G).PosDef := by
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hsymm : (Gᵀ * W * G).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hWT : Wᵀ = W := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.isHermitian.eq
    rw [hWT]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hGx_ne : G *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    calc
      x = (G⁻¹ * G) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hG_det, Matrix.one_mulVec]
      _ = G⁻¹ *ᵥ (G *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hquad : x ⬝ᵥ ((Gᵀ * W * G) *ᵥ x) = (G *ᵥ x) ⬝ᵥ (W *ᵥ (G *ᵥ x)) := by
    calc
      x ⬝ᵥ ((Gᵀ * W * G) *ᵥ x)
          = x ⬝ᵥ (Gᵀ *ᵥ (W *ᵥ (G *ᵥ x))) := by
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (x ᵥ* Gᵀ) ⬝ᵥ (W *ᵥ (G *ᵥ x)) := Matrix.dotProduct_mulVec x Gᵀ (W *ᵥ (G *ᵥ x))
      _ = (G *ᵥ x) ⬝ᵥ (W *ᵥ (G *ᵥ x)) := by rw [Matrix.vecMul_transpose]
  have hpos := hW.dotProduct_mulVec_pos hGx_ne
  rwa [star_trivial, ← hquad] at hpos

/-- When `W` is symmetric and `S` is positive semidefinite, the GMM sandwich covariance matrix
`(Gᵀ W G)⁻¹ Gᵀ W S W G (Gᵀ W G)⁻¹` is positive semidefinite. -/
theorem posSemidef_gmmSandwichCov {m : Type*} [Fintype m] [DecidableEq m]
    (G : Matrix m m ℝ) {W S : Matrix m m ℝ} (hW : W.IsSymm) (hS : S.PosSemidef) :
    ((Gᵀ * W * G)⁻¹ * Gᵀ * W * S * W * G * (Gᵀ * W * G)⁻¹).PosSemidef := by
  let H : Matrix m m ℝ := Gᵀ * W * G
  have hHT : Hᵀ = H := by
    dsimp only [H]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hW.eq, Matrix.mul_assoc]
  let L : Matrix m m ℝ := H⁻¹ * Gᵀ * W
  have hLT : Lᵀ = W * G * H⁻¹ := by
    dsimp only [L]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hW.eq, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hHT, Matrix.mul_assoc]
  have hsand : (Gᵀ * W * G)⁻¹ * Gᵀ * W * S * W * G * (Gᵀ * W * G)⁻¹ = L * S * Lᵀ := by
    rw [hLT]
    simp only [L, H, Matrix.mul_assoc]
  rw [hsand]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same L

private lemma exists_gmm_continuous_retract {m : Type*} [Fintype m] [DecidableEq m]
    (G W : Matrix m m ℝ) (hH_pos : (Gᵀ * W * G).PosDef) :
    ∃ (r : ℝ) (Ψ : (m → m → ℝ) → Matrix m m ℝ),
      0 < r ∧ Continuous Ψ ∧ Ψ (Matrix.of.symm G) = -((Gᵀ * W * G)⁻¹ * Gᵀ * W) ∧
      ∀ M : Matrix m m ℝ, dist (Matrix.of.symm M) (Matrix.of.symm G) ≤ r →
        (Mᵀ * W * M).det ≠ 0 ∧ Ψ (Matrix.of.symm M) = -((Mᵀ * W * M)⁻¹ * Mᵀ * W) := by
  let X₀ : m → m → ℝ := Matrix.of.symm G
  have hof_X₀ : Matrix.of X₀ = G := Matrix.of.apply_symm_apply G
  have hof_cont : Continuous (Matrix.of : (m → m → ℝ) → Matrix m m ℝ) :=
    continuous_matrix fun i j ↦ continuous_apply_apply i j
  have hH_det : ((Matrix.of X₀)ᵀ * W * Matrix.of X₀).det ≠ 0 := by
    rw [hof_X₀]
    exact hH_pos.det_pos.ne'
  have hdet_cont : Continuous (fun X : m → m → ℝ ↦ ((Matrix.of X)ᵀ * W * Matrix.of X).det) :=
    ((hof_cont.matrix_transpose.mul continuous_const).mul hof_cont).matrix_det
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hdet_cont.continuousAt
    |((Matrix.of X₀)ᵀ * W * Matrix.of X₀).det| (abs_pos.mpr hH_det)
  let r : ℝ := r₁ / 2
  have hr_pos : 0 < r := half_pos hr₁_pos
  have hdet_ball : ∀ X : m → m → ℝ, dist X X₀ ≤ r →
      ((Matrix.of X)ᵀ * W * Matrix.of X).det ≠ 0 := by
    intro X hX h0
    have hlt := hr₁ (lt_of_le_of_lt hX (half_lt_self hr₁_pos))
    simp only [h0, dist_zero_left, Real.norm_eq_abs] at hlt
    exact lt_irrefl _ hlt
  let retract : (m → m → ℝ) → (m → m → ℝ) :=
    fun X ↦ X₀ + min 1 (r / max ‖X - X₀‖ r) • (X - X₀)
  have hscalar_cont : Continuous (fun X : m → m → ℝ ↦ min 1 (r / max ‖X - X₀‖ r)) :=
    continuous_const.min
      (continuous_const.div ((continuous_id.sub continuous_const).norm.max continuous_const)
        fun X ↦ (lt_of_lt_of_le hr_pos (le_max_right _ _)).ne')
  have hretract_cont : Continuous retract :=
    continuous_const.add (hscalar_cont.smul (continuous_id.sub continuous_const))
  have hretract_ball : ∀ X, dist (retract X) X₀ ≤ r := by
    intro X
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (le_min zero_le_one (by positivity))]
    by_cases hX : ‖X - X₀‖ ≤ r
    · exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans hX
    · push Not at hX
      have hmax : max ‖X - X₀‖ r = ‖X - X₀‖ := max_eq_left hX.le
      calc
        min 1 (r / max ‖X - X₀‖ r) * ‖X - X₀‖
            ≤ (r / max ‖X - X₀‖ r) * ‖X - X₀‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ = (r / ‖X - X₀‖) * ‖X - X₀‖ := by rw [hmax]
        _ = r := div_mul_cancel₀ r (lt_trans hr_pos hX).ne'
  have hretract_eq : ∀ X, dist X X₀ ≤ r → retract X = X := by
    intro X hX
    have hmax : max ‖X - X₀‖ r = r := max_eq_right (dist_eq_norm X X₀ ▸ hX)
    simp [retract, hmax, div_self hr_pos.ne']
  have hof_retract_cont : Continuous (fun X ↦ Matrix.of (retract X)) :=
    hof_cont.comp hretract_cont
  have hinv_retract_cont : Continuous
      (fun X ↦ ((Matrix.of (retract X))ᵀ * W * Matrix.of (retract X))⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro X
    have h1 : ContinuousAt (fun N : Matrix m m ℝ ↦ (Nᵀ * W * N)⁻¹) (Matrix.of (retract X)) :=
      ContinuousAt.matrix_inv (by fun_prop) (hdet_ball (retract X) (hretract_ball X))
    exact ContinuousAt.comp (g := fun N : Matrix m m ℝ ↦ (Nᵀ * W * N)⁻¹)
      (f := fun Y : m → m → ℝ ↦ Matrix.of (retract Y)) h1 hof_retract_cont.continuousAt
  let Ψ : (m → m → ℝ) → Matrix m m ℝ :=
    fun X ↦ -(((Matrix.of (retract X))ᵀ * W * Matrix.of (retract X))⁻¹ *
      (Matrix.of (retract X))ᵀ * W)
  have hΨ_cont : Continuous Ψ :=
    ((hinv_retract_cont.mul hof_retract_cont.matrix_transpose).mul continuous_const).neg
  have hΨ_G : Ψ (Matrix.of.symm G) = -((Gᵀ * W * G)⁻¹ * Gᵀ * W) := by
    have hG_eq : retract X₀ = X₀ := hretract_eq X₀ (by simp [hr_pos.le])
    dsimp only [Ψ]
    change -(((Matrix.of (retract X₀))ᵀ * W * Matrix.of (retract X₀))⁻¹ *
      (Matrix.of (retract X₀))ᵀ * W) = _
    rw [hG_eq, hof_X₀]
  refine ⟨r, Ψ, hr_pos, hΨ_cont, hΨ_G, fun M hM ↦ ?_⟩
  have hM_retract : retract (Matrix.of.symm M) = Matrix.of.symm M := hretract_eq _ hM
  refine ⟨?_, ?_⟩
  · have h := hdet_ball (Matrix.of.symm M) hM
    rw [Matrix.of.apply_symm_apply] at h
    exact h
  · dsimp only [Ψ]
    rw [hM_retract, Matrix.of.apply_symm_apply]

private lemma frobenius_norm_kronecker {n : Type*} [Fintype n]
    (X Y : Matrix n n ℝ) : ‖X ⊗ₖ Y‖ = ‖X‖ * ‖Y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Matrix.frobenius_norm_sq_eq_sum_sq,
    Matrix.frobenius_norm_sq_eq_sum_sq, Matrix.frobenius_norm_sq_eq_sum_sq]
  simp_rw [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, mul_pow]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Finset.mul_sum]

private lemma dist_pi_of_symm_le_frobenius {m : Type*} [Fintype m]
    (X Y : Matrix m m ℝ) :
    dist (Matrix.of.symm X) (Matrix.of.symm Y) ≤ ‖X - Y‖ := by
  rw [dist_pi_le_iff (norm_nonneg (X - Y))]
  intro i
  rw [dist_pi_le_iff (norm_nonneg (X - Y))]
  intro j
  rw [Real.dist_eq]
  change |X i j - Y i j| ≤ ‖X - Y‖
  rw [← Matrix.sub_apply]
  refine le_of_sq_le_sq ?_ (norm_nonneg (X - Y))
  rw [Matrix.frobenius_norm_sq_eq_sum_sq]
  have h1 : |(X - Y) i j| ^ 2 ≤ ∑ j' : m, |(X - Y) i j'| ^ 2 :=
    Finset.single_le_sum (f := fun j' ↦ |(X - Y) i j'| ^ 2)
      (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j' : m, |(X - Y) i j'| ^ 2 ≤ ∑ i' : m, ∑ j' : m, |(X - Y) i' j'| ^ 2 :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j' : m, |(X - Y) i' j'| ^ 2)
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg _) (Finset.mem_univ i)
  simpa only [sq_abs] using h1.trans h2

private lemma gmmJacobian_tendsto_measure {ι n : Type*} [Fintype n] [DecidableEq n]
    {l : Filter ι} {Ω : ι → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : (T : ι) → Measure (Ω T)} [∀ T, IsFiniteMeasure (P T)]
    (D_f Γ₀ : Matrix n n ℝ) (Γ₀_hat : (T : ι) → Ω T → Matrix n n ℝ)
    (hΓ₀_conv : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ ‖Γ₀_hat T ω - Γ₀‖}) l (𝓝 0)) :
    ∀ η > 0, Tendsto (fun T ↦ (P T).real
      {ω | η ≤ dist (Matrix.of.symm (gmmJacobian D_f (Γ₀_hat T ω)))
        (Matrix.of.symm (gmmJacobian D_f Γ₀))}) l (𝓝 0) := by
  intro η hη
  let C_G : ℝ := ‖D_fᵀ‖ * ‖(1 : Matrix n n ℝ)‖ + 1
  have hCG_pos : 0 < C_G := by positivity
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono ?_)
    (hΓ₀_conv (η / C_G) (div_pos hη hCG_pos))
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsub_kron : ∀ (X Y Z : Matrix n n ℝ), (X - Y) ⊗ₖ Z = X ⊗ₖ Z - Y ⊗ₖ Z := by
    intro X Y Z
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.kroneckerMap_apply, sub_mul]
  have hmul_le : ‖(Γ₀ - Γ₀_hat T ω)ᵀ * D_fᵀ‖ ≤ ‖(Γ₀ - Γ₀_hat T ω)ᵀ‖ * ‖D_fᵀ‖ :=
    Matrix.frobenius_norm_mul (Γ₀ - Γ₀_hat T ω)ᵀ D_fᵀ
  have hnorm_le : ‖gmmJacobian D_f (Γ₀_hat T ω) - gmmJacobian D_f Γ₀‖ ≤
      C_G * ‖Γ₀_hat T ω - Γ₀‖ := by
    rw [gmmJacobian_def, gmmJacobian_def, neg_sub_neg, ← hsub_kron,
      ← Matrix.sub_mul, ← Matrix.transpose_sub, frobenius_norm_kronecker]
    have h1 : ‖(Γ₀ - Γ₀_hat T ω)ᵀ * D_fᵀ‖ * ‖(1 : Matrix n n ℝ)‖ ≤
        (‖(Γ₀ - Γ₀_hat T ω)ᵀ‖ * ‖D_fᵀ‖) * ‖(1 : Matrix n n ℝ)‖ :=
      mul_le_mul_of_nonneg_right hmul_le (norm_nonneg (1 : Matrix n n ℝ))
    have h2 : (‖(Γ₀ - Γ₀_hat T ω)ᵀ‖ * ‖D_fᵀ‖) * ‖(1 : Matrix n n ℝ)‖ =
        (‖D_fᵀ‖ * ‖(1 : Matrix n n ℝ)‖) * ‖Γ₀_hat T ω - Γ₀‖ := by
      rw [Matrix.frobenius_norm_transpose, norm_sub_rev]
      ring
    have h3 : (‖D_fᵀ‖ * ‖(1 : Matrix n n ℝ)‖) * ‖Γ₀_hat T ω - Γ₀‖ ≤
        C_G * ‖Γ₀_hat T ω - Γ₀‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg (Γ₀_hat T ω - Γ₀))
    exact h1.trans (h2.trans_le h3)
  have hdist_le : dist (Matrix.of.symm (gmmJacobian D_f (Γ₀_hat T ω)))
      (Matrix.of.symm (gmmJacobian D_f Γ₀)) ≤ C_G * ‖Γ₀_hat T ω - Γ₀‖ :=
    (dist_pi_of_symm_le_frobenius _ _).trans hnorm_le
  by_contra! hlt
  have hmul : C_G * ‖Γ₀_hat T ω - Γ₀‖ < η :=
    (mul_lt_mul_of_pos_left hlt hCG_pos).trans_eq (mul_div_cancel₀ η hCG_pos.ne')
  linarith

/-- **GMM sandwich asymptotic normality from a sample-moment CLT**:
Suppose `D_f` and `Γ₀` are invertible, `W` is positive definite, `S` is positive semidefinite,
and `G = gmmJacobian D_f Γ₀`. If `Γ̂₀ → Γ₀` in probability, `Â` satisfies the first-order
stationarity condition `(Ĝᵀ W) vec(M̂(Â)) = 0` with probability approaching `1`, and the normalized
sample moment `√T vec(M̂(A₀))` converges in distribution to `N(0, S)`, then
`√T vec(Â - A₀)` converges in distribution to `N(0, (Gᵀ W G)⁻¹ Gᵀ W S W G (Gᵀ W G)⁻¹)`. -/
theorem gmm_asymptotic_normality_of_sampleMoment_clt {ι n Ω' : Type*} [Fintype n] [DecidableEq n]
    {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : (T : ι) → Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (δ : ℝ) {D_f Γ₀ : Matrix n n ℝ} (hDf : IsUnit D_f) (hΓ₀ : IsUnit Γ₀)
    {W S : Matrix (n × n) (n × n) ℝ} (hW : W.PosDef) (hS : S.PosSemidef)
    (A₀ : Matrix n n ℝ) (scale : ι → ℝ)
    (A_hat Γ₀_hat Γ₁_hat : (T : ι) → Ω T → Matrix n n ℝ)
    (Z : Ω' → EuclideanSpace ℝ (n × n))
    (hA_meas : ∀ T, AEMeasurable (A_hat T) (P T))
    (hΓ₀_meas : ∀ T, AEMeasurable (Γ₀_hat T) (P T))
    (hΓ₀_conv : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ ‖Γ₀_hat T ω - Γ₀‖}) l (𝓝 0))
    (hfoc : Tendsto (fun T ↦ (P T).real {ω |
      ((gmmJacobian D_f (Γ₀_hat T ω))ᵀ * W) *ᵥ
        (sampleMoment δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) (A_hat T ω)).vec ≠ 0}) l (𝓝 0))
    (hCLT : TendstoInDistribution
      (fun T ω ↦ WithLp.toLp 2 (scale T • (sampleMoment δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) A₀).vec))
      l Z P Q)
    (hZ : HasLaw Z (multivariateGaussian 0 S) Q) :
    let G := gmmJacobian D_f Γ₀
    let V := (Gᵀ * W * G)⁻¹ * Gᵀ * W * S * W * G * (Gᵀ * W * G)⁻¹
    ∃ Z_lim : Ω' → EuclideanSpace ℝ (n × n),
      TendstoInDistribution (fun T ω ↦ WithLp.toLp 2 (scale T • (A_hat T ω - A₀).vec))
        l Z_lim P Q ∧
      HasLaw Z_lim (multivariateGaussian 0 V) Q := by
  dsimp only
  let G : Matrix (n × n) (n × n) ℝ := gmmJacobian D_f Γ₀
  let L : Matrix (n × n) (n × n) ℝ := -((Gᵀ * W * G)⁻¹ * Gᵀ * W)
  have hW_symm : W.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hW.isHermitian.eq
  have hG_unit : IsUnit G := isUnit_gmmJacobian hDf hΓ₀
  have hH_pos : (Gᵀ * W * G).PosDef := posDef_gmmGram hG_unit hW
  obtain ⟨r, Ψ, hr_pos, hΨ_cont, hΨ_G, hΨ_ball⟩ := exists_gmm_continuous_retract G W hH_pos
  let g_map : EuclideanSpace ℝ (n × n) × ((n × n) → (n × n) → ℝ) → EuclideanSpace ℝ (n × n) :=
    fun p ↦ (Ψ p.2).toEuclideanLin p.1
  have hg_cont : Continuous g_map := by
    change Continuous (fun p : EuclideanSpace ℝ (n × n) × ((n × n) → (n × n) → ℝ) ↦
      (EuclideanSpace.equiv (n × n) ℝ).symm
        ((Ψ p.2) *ᵥ (EuclideanSpace.equiv (n × n) ℝ p.1)))
    refine (EuclideanSpace.equiv (n × n) ℝ).symm.continuous.comp ?_
    exact (hΨ_cont.comp continuous_snd).matrix_mulVec
      ((EuclideanSpace.equiv (n × n) ℝ).continuous.comp continuous_fst)
  have hGhat_meas : ∀ T, AEMeasurable
      (fun ω ↦ Matrix.of.symm (gmmJacobian D_f (Γ₀_hat T ω))) (P T) := by
    intro T
    have hc : Continuous (fun Γ : Matrix n n ℝ ↦
        Matrix.of.symm (gmmJacobian D_f Γ)) := by
      refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
      change Continuous (fun Γ : Matrix n n ℝ ↦ gmmJacobian D_f Γ p q)
      simp_rw [gmmJacobian_def]
      refine Continuous.neg ?_
      simp only [Matrix.kroneckerMap_apply]
      exact (Continuous.matrix_elem (continuous_id.matrix_transpose.mul continuous_const)
        p.1 q.1).mul continuous_const
    exact hc.measurable.comp_aemeasurable (hΓ₀_meas T)
  have hGhat_conv : ∀ η > 0, Tendsto (fun T ↦ (P T).real
      {ω | η ≤ dist (Matrix.of.symm (gmmJacobian D_f (Γ₀_hat T ω)))
        (Matrix.of.symm G)}) l (𝓝 0) :=
    gmmJacobian_tendsto_measure D_f Γ₀ Γ₀_hat hΓ₀_conv
  have hslutsky : TendstoInDistribution
      (fun T ω ↦ g_map (WithLp.toLp 2 (scale T •
        (sampleMoment δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) A₀).vec),
        Matrix.of.symm (gmmJacobian D_f (Γ₀_hat T ω))))
      l (fun ω' ↦ L.toEuclideanLin (Z ω')) P Q := by
    have h := hCLT.continuous_comp_prodMk_of_tendsto_measure_dist_ge hg_cont hGhat_meas hGhat_conv
    have hG_eq : ∀ ω', g_map (Z ω', Matrix.of.symm G) = L.toEuclideanLin (Z ω') := by
      intro ω'
      dsimp only [g_map]
      rw [hΨ_G]
    simpa only [hG_eq] using h
  have hY_meas : ∀ T, AEMeasurable
      (fun ω ↦ WithLp.toLp 2 (scale T • (A_hat T ω - A₀).vec)) (P T) := by
    intro T
    have hvec_cont : Continuous (fun A : Matrix n n ℝ ↦ (A - A₀).vec) :=
      continuous_pi fun p : n × n ↦
        (continuous_apply_apply p.2 p.1).comp (continuous_id.sub continuous_const)
    have hc : Continuous (fun A : Matrix n n ℝ ↦
        (EuclideanSpace.equiv (n × n) ℝ).symm (scale T • (A - A₀).vec)) :=
      (EuclideanSpace.equiv (n × n) ℝ).symm.continuous.comp
        ((continuous_const (y := scale T)).smul hvec_cont)
    exact hc.measurable.comp_aemeasurable (hA_meas T)
  have hpert : TendstoInDistribution
      (fun T ω ↦ WithLp.toLp 2 (scale T • (A_hat T ω - A₀).vec))
      l (fun ω' ↦ L.toEuclideanLin (Z ω')) P Q := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hslutsky hY_meas fun ε hε ↦ ?_
    have hsum : Tendsto (fun T ↦
        (P T).real {ω | r ≤ dist (Matrix.of.symm (gmmJacobian D_f (Γ₀_hat T ω)))
          (Matrix.of.symm G)} +
          (P T).real {ω | ((gmmJacobian D_f (Γ₀_hat T ω))ᵀ * W) *ᵥ
            (sampleMoment δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) (A_hat T ω)).vec ≠ 0}) l (𝓝 0) := by
      simpa only [add_zero] using (hGhat_conv r hr_pos).add hfoc
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hsum
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hok
    obtain ⟨hball, hfoc_eq⟩ := hok
    let Gh : Matrix (n × n) (n × n) ℝ := gmmJacobian D_f (Γ₀_hat T ω)
    obtain ⟨hGh_det, hΨ_Gh⟩ := hΨ_ball Gh hball.le
    have hGh_unit : IsUnit (Ghᵀ * W * Gh) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hGh_det)
    have hGh_det_unit : IsUnit (Ghᵀ * W * Gh).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hGh_unit
    have hsub := sampleMoment_vec_sub δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) (A_hat T ω) A₀
    have hm_eq : (sampleMoment δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) (A_hat T ω)).vec =
        (sampleMoment δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) A₀).vec + Gh *ᵥ (A_hat T ω - A₀).vec := by
      dsimp only [Gh]
      rw [← hsub, add_sub_cancel]
    have hnormal : (Ghᵀ * W * Gh) *ᵥ (A_hat T ω - A₀).vec =
        -(Ghᵀ * W) *ᵥ (sampleMoment δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) A₀).vec := by
      have h0 : (Ghᵀ * W) *ᵥ
          (sampleMoment δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) (A_hat T ω)).vec = 0 := hfoc_eq
      rw [hm_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec] at h0
      rw [Matrix.neg_mulVec]
      exact eq_neg_of_add_eq_zero_right h0
    have hsol : (A_hat T ω - A₀).vec =
        -((Ghᵀ * W * Gh)⁻¹ * Ghᵀ * W) *ᵥ
          (sampleMoment δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) A₀).vec := by
      calc
        (A_hat T ω - A₀).vec
            = ((Ghᵀ * W * Gh)⁻¹ * (Ghᵀ * W * Gh)) *ᵥ (A_hat T ω - A₀).vec := by
              rw [Matrix.nonsing_inv_mul _ hGh_det_unit, Matrix.one_mulVec]
        _ = (Ghᵀ * W * Gh)⁻¹ *ᵥ ((Ghᵀ * W * Gh) *ᵥ (A_hat T ω - A₀).vec) := by
              rw [Matrix.mulVec_mulVec]
        _ = (Ghᵀ * W * Gh)⁻¹ *ᵥ (-(Ghᵀ * W) *ᵥ
              (sampleMoment δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) A₀).vec) := by
              rw [hnormal]
        _ = -((Ghᵀ * W * Gh)⁻¹ * Ghᵀ * W) *ᵥ
              (sampleMoment δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) A₀).vec := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_neg, ← Matrix.mul_assoc]
    have heq_vec : WithLp.toLp 2 (scale T • (A_hat T ω - A₀).vec) =
        g_map (WithLp.toLp 2 (scale T •
          (sampleMoment δ D_f (Γ₀_hat T ω) (Γ₁_hat T ω) A₀).vec), Matrix.of.symm Gh) := by
      ext p
      dsimp only [g_map]
      rw [hΨ_Gh]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        hsol, Matrix.mulVec_smul]
    rw [heq_vec, dist_self] at hω
    exact not_le_of_gt hε hω
  refine ⟨fun ω' ↦ L.toEuclideanLin (Z ω'), hpert, ?_⟩
  have hlaw_affine : HasLaw (fun ω' ↦ L.toEuclideanLin (Z ω') + 0)
      (multivariateGaussian (L.toEuclideanLin 0 + 0) (L * S * Lᵀ)) Q := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (n × n)) hS L 0
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (n × n) ↦ L.toEuclideanLin x + 0) :=
      by fun_prop
    exact (HasLaw.mk hmeas.aemeasurable hmap).fun_comp hZ
  have hL0 : L.toEuclideanLin 0 + 0 = 0 := by simp
  have hLSL : L * S * Lᵀ = (Gᵀ * W * G)⁻¹ * Gᵀ * W * S * W * G * (Gᵀ * W * G)⁻¹ := by
    have hHT : (Gᵀ * W * G)ᵀ = Gᵀ * W * G := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hW_symm.eq, Matrix.mul_assoc]
    have hLT : Lᵀ = -(W * G * (Gᵀ * W * G)⁻¹) := by
      dsimp only [L]
      rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul, hW_symm.eq,
        Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hHT]
      simp only [Matrix.mul_assoc]
    rw [hLT]
    dsimp only [L]
    rw [Matrix.mul_neg, neg_mul, neg_mul, neg_neg]
    simp only [Matrix.mul_assoc]
  simpa only [add_zero, hL0, hLSL] using hlaw_affine

private lemma aemeasurable_sampleCov {n Ω₀ : Type*} [Finite n] [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {z : ℕ → Ω₀ → n → ℝ} (hz : ∀ t, AEMeasurable (z t) P) (T : ℕ) :
    AEMeasurable (fun ω ↦ sampleCov (fun t ↦ z t ω) T) P := by
  refine aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ ?_
  have hfun : (fun ω ↦ sampleCov (fun t ↦ z t ω) T i j) =
      fun ω ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, z t.val ω i * z t.val ω j := funext fun ω ↦ by
    rw [sampleCov_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    simp only [Matrix.vecMulVec_apply]
  rw [hfun]
  exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun t _ ↦
    ((measurable_pi_apply i).comp_aemeasurable (hz t.val)).mul
      ((measurable_pi_apply j).comp_aemeasurable (hz t.val)))

private lemma indepFun_of_measurable_of_indep {Ω₀ E F : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace E] [MeasurableSpace F] {P : Measure Ω₀}
    {m₁ m₂ : MeasurableSpace Ω₀} (hind : Indep m₁ m₂ P)
    {X : Ω₀ → E} {Y : Ω₀ → F} (hX : Measurable[m₁] X) (hY : Measurable[m₂] Y) : X ⟂ᵢ[P] Y := by
  rw [Indep_iff] at hind
  rw [IndepFun_iff]
  exact fun t1 t2 ht1 ht2 ↦
    hind t1 t2 (measurable_iff_comap_le.mp hX _ ht1) (measurable_iff_comap_le.mp hY _ ht2)

private lemma memLp_eps_mul_z {n Ω₀ : Type*} {m : MeasurableSpace Ω₀}
    {mΩ₀ : MeasurableSpace Ω₀} {P : Measure Ω₀}
    {z_t eps_t : Ω₀ → n → ℝ}
    (hind : Indep m (MeasurableSpace.comap eps_t inferInstance) P)
    (hz_sm : StronglyMeasurable[m] z_t) (hz_mem : ∀ i, MemLp (fun ω ↦ z_t ω i) 2 P)
    (hε_mem : ∀ j, MemLp (fun ω ↦ eps_t ω j) 2 P) (i j : n) :
    MemLp (fun ω ↦ eps_t ω j * z_t ω i) 2 P := by
  have hind_ij : (fun ω ↦ z_t ω i) ⟂ᵢ[P] (fun ω ↦ eps_t ω j) :=
    indepFun_of_measurable_of_indep hind
      ((continuous_apply i).comp_stronglyMeasurable hz_sm).measurable
      ((measurable_pi_apply j).comp (comap_measurable eps_t))
  have hsq_int : Integrable (fun ω ↦ (eps_t ω j * z_t ω i) ^ 2) P :=
    (funext fun ω ↦ by ring : (fun ω ↦ (eps_t ω j * z_t ω i) ^ 2) =
      fun ω ↦ (z_t ω i) ^ 2 * (eps_t ω j) ^ 2) ▸
      (hind_ij.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
        (hz_mem i).integrable_sq (hε_mem j).integrable_sq
  exact (memLp_two_iff_integrable_sq
    ((hε_mem j).aestronglyMeasurable.mul (hz_mem i).aestronglyMeasurable)).mpr hsq_int

private lemma posSemidef_kronecker_cov_of_dgp {n Ω₀ : Type*} [Finite n]
    {m mΩ₀ : MeasurableSpace Ω₀} {P : Measure Ω₀}
    {z0 eps0 : Ω₀ → n → ℝ} {Ω : Matrix n n ℝ}
    (hind : Indep m (MeasurableSpace.comap eps0 inferInstance) P)
    (hz0_sm : StronglyMeasurable[m] z0)
    (hz0_memLp : ∀ i, MemLp (fun ω ↦ z0 ω i) 2 P)
    (hε0_memLp : ∀ i, MemLp (fun ω ↦ eps0 ω i) 2 P)
    (hε0_cov : ∀ i j, ∫ ω, eps0 ω i * eps0 ω j ∂P = Ω i j) :
    ((Matrix.of fun i j ↦ ∫ ω, z0 ω i * z0 ω j ∂P) ⊗ₖ Ω).PosSemidef := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  let Γ₀ : Matrix n n ℝ := Matrix.of fun i j ↦ ∫ ω, z0 ω i * z0 ω j ∂P
  let S : Matrix (n × n) (n × n) ℝ := Γ₀ ⊗ₖ Ω
  let X : n × n → Ω₀ → ℝ := fun a ω ↦ eps0 ω a.2 * z0 ω a.1
  have hX_memLp (a : n × n) : MemLp (X a) 2 P :=
    memLp_eps_mul_z hind hz0_sm hz0_memLp hε0_memLp a.1 a.2
  have hS_entry (a b : n × n) : S a b = ∫ ω, X a ω * X b ω ∂P := by
    let f : Ω₀ → ℝ := fun ω ↦ z0 ω a.1 * z0 ω b.1
    let g : Ω₀ → ℝ := fun ω ↦ eps0 ω a.2 * eps0 ω b.2
    have hf_meas : Measurable[m] f :=
      ((continuous_apply a.1).comp_stronglyMeasurable hz0_sm).measurable.mul
        ((continuous_apply b.1).comp_stronglyMeasurable hz0_sm).measurable
    have hg_meas : Measurable[MeasurableSpace.comap eps0 inferInstance] g :=
      ((measurable_pi_apply a.2).comp (comap_measurable eps0)).mul
        ((measurable_pi_apply b.2).comp (comap_measurable eps0))
    have hfg_ind : f ⟂ᵢ[P] g := indepFun_of_measurable_of_indep hind hf_meas hg_meas
    have hf_int : Integrable f P := (hz0_memLp a.1).integrable_mul (hz0_memLp b.1)
    have hg_int : Integrable g P := (hε0_memLp a.2).integrable_mul (hε0_memLp b.2)
    have hprod : (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) = ∫ ω, X a ω * X b ω ∂P := by
      rw [← hfg_ind.integral_mul_eq_mul_integral hf_int.aestronglyMeasurable
        hg_int.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        simp only [Pi.mul_apply, f, g, X]; ring)
    have hcov_ab : (∫ ω, g ω ∂P) = Ω a.2 b.2 := hε0_cov a.2 b.2
    have hf_eq : (∫ ω, f ω ∂P) = ∫ ω, z0 ω a.1 * z0 ω b.1 ∂P := rfl
    calc
      S a b = (∫ ω, z0 ω a.1 * z0 ω b.1 ∂P) * Ω a.2 b.2 := by
        simp [S, Γ₀, Matrix.kroneckerMap_apply]
      _ = (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) := by rw [hf_eq, hcov_ab]
      _ = ∫ ω, X a ω * X b ω ∂P := hprod
  have hHerm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    rw [Matrix.transpose_apply, hS_entry b a, hS_entry a b]
    exact integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  rw [star_trivial, dotProduct]
  have hterm (a b : n × n) : v a * (S a b * v b) = ∫ ω, (v a * X a ω) * (v b * X b ω) ∂P := by
    rw [hS_entry a b, ← mul_assoc, mul_right_comm, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  have hint (a b : n × n) : Integrable (fun ω ↦ (v a * X a ω) * (v b * X b ω)) P :=
    ((hX_memLp a).const_mul (v a)).integrable_mul ((hX_memLp b).const_mul (v b))
  have hinner (a : n × n) : (∑ b : n × n, ∫ ω, (v a * X a ω) * (v b * X b ω) ∂P) =
      ∫ ω, ∑ b : n × n, (v a * X a ω) * (v b * X b ω) ∂P :=
    (integral_finsetSum _ fun b _ ↦ hint a b).symm
  have hquad : (∑ a : n × n, v a * (S *ᵥ v) a) =
      ∫ ω, (∑ a : n × n, v a * X a ω) ^ 2 ∂P := by
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, hterm, hinner]
    rw [← integral_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦ hint a b]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [sq, Fintype.sum_mul_sum]
  rw [hquad]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- **GMM sandwich asymptotic normality under the dynamic network DGP**:
Suppose `{z_t}` follows `z_{t+1} = [(1 - δ) I + A₀ D_f] z_t + ε_t` and is stationary and ergodic
with square-integrable coordinates, `{ε_t}` is an adapted martingale-difference innovation sequence
with covariance `Ω`, `D_f` and `Γ₀ = E[z_0 z_0ᵀ]` are invertible, `W` is positive definite, and
`Â_T` satisfies the first-order stationarity condition `(Ĝ_Tᵀ W) vec(M̂_T(Â_T)) = 0` with
probability approaching `1`. Then `√T vec(Â_T - A₀)` converges in distribution to
`N(0, (Gᵀ W G)⁻¹ Gᵀ W (Γ₀ ⊗ₖ Ω) W G (Gᵀ W G)⁻¹)`. -/
theorem thm_5_2_gmm_asymptotic_normality {n Ω₀ Ω' : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (δ : ℝ) {D_f A₀ Ω : Matrix n n ℝ} (hDf : IsUnit D_f)
    {z ε : ℕ → Ω₀ → n → ℝ} {ℱ : Filtration ℕ ‹MeasurableSpace Ω₀›}
    (hΓ₀ : IsUnit (Matrix.of fun i j ↦ ∫ ω, z 0 ω i * z 0 ω j ∂P))
    {W : Matrix (n × n) (n × n) ℝ} (hW : W.PosDef)
    (A_hat : ℕ → Ω₀ → Matrix n n ℝ)
    (Z : Ω' → EuclideanSpace ℝ (n × n))
    (hz_dgp : ∀ t ω, z (t + 1) ω = effectiveOperator δ D_f A₀ *ᵥ z t ω + ε t ω)
    (hz_erg : IsErgodicProcess z P)
    (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P)
    (hz_meas : ∀ t, StronglyMeasurable[ℱ t] (z t))
    (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε t))
    (hε_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (ε t) inferInstance) P)
    (hε_mean : ∀ t i, ∫ ω, ε t ω i ∂P = 0)
    (hε_memLp : ∀ t i, MemLp (fun ω ↦ ε t ω i) 2 P)
    (hε_cov : ∀ t i j, ∫ ω, ε t ω i * ε t ω j ∂P = Ω i j)
    (hA_meas : ∀ T, AEMeasurable (A_hat T) P)
    (hfoc : Tendsto (fun T ↦ P.real {ω |
      ((gmmJacobian D_f (sampleCov (fun t ↦ z t ω) T))ᵀ * W) *ᵥ
        (sampleMoment δ D_f (sampleCov (fun t ↦ z t ω) T)
          (sampleLagCov (fun t ↦ z t ω) T) (A_hat T ω)).vec ≠ 0}) atTop (𝓝 0))
    (hZ : HasLaw Z
      (multivariateGaussian 0 ((Matrix.of fun i j ↦ ∫ ω, z 0 ω i * z 0 ω j ∂P) ⊗ₖ Ω)) Q) :
    let Γ₀ := Matrix.of fun i j ↦ ∫ ω, z 0 ω i * z 0 ω j ∂P
    let G := gmmJacobian D_f Γ₀
    let S := Γ₀ ⊗ₖ Ω
    let V := (Gᵀ * W * G)⁻¹ * Gᵀ * W * S * W * G * (Gᵀ * W * G)⁻¹
    ∃ Z_lim : Ω' → EuclideanSpace ℝ (n × n),
      TendstoInDistribution (fun (T : ℕ) ω ↦ WithLp.toLp 2 (√(T : ℝ) • (A_hat T ω - A₀).vec))
        atTop Z_lim (fun _ ↦ P) Q ∧
      HasLaw Z_lim (multivariateGaussian 0 V) Q := by
  have hS : ((Matrix.of fun i j ↦ ∫ ω, z 0 ω i * z 0 ω j ∂P) ⊗ₖ Ω).PosSemidef :=
    posSemidef_kronecker_cov_of_dgp (hε_indep 0) (hz_meas 0) hz_memLp (hε_memLp 0) (hε_cov 0)
  have hCLT := tendstoInDistribution_sqrt_sampleMoment_of_dgp hz_dgp hz_erg hz_memLp
    hz_meas hε_meas hε_indep hε_mean hε_memLp hε_cov hZ
  exact gmm_asymptotic_normality_of_sampleMoment_clt (l := atTop) (P := fun _ ↦ P)
    δ hDf hΓ₀ hW hS A₀ (fun T : ℕ ↦ √(T : ℝ)) A_hat
    (fun T ω ↦ sampleCov (fun t ↦ z t ω) T) (fun T ω ↦ sampleLagCov (fun t ↦ z t ω) T)
    Z hA_meas (aemeasurable_sampleCov hz_erg.aemeasurable)
    (tendsto_measureReal_sampleCov_of_ergodic hz_erg hz_memLp) hfoc hCLT hZ

end GmmAsymptoticNormality

end Papers.arxiv_2604_04961
