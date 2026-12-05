module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Ye, Xue-Xin Wei, "A Flow Matching
   Framework for Neural Representational Dissimilarity", arXiv:2609.31544 (v1),
   https://arxiv.org/abs/2609.31544v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31544.AffineDecomposition
public import Papers.arxiv_2609_31544.Defs

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Affine Flow-Matching Metric Correspondences: Mahalanobis and Gaussian Jeffreys

This module formalizes shared centered affine Mahalanobis distance recovery, condition-specific
centered affine Gaussian Jeffreys divergence recovery, and a joint 2D non-Gaussian bimodal
neural-response witness from Zeyuan Ye and Xue-Xin Wei, *A Flow Matching Framework for Neural
Representational Dissimilarity* (`arXiv:2609.31544v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_31544.posDef_pooledCov_of_isUnit_affinePathCov`,
  `Papers.arxiv_2609_31544.fmLoss_centeredAffineVel_shared_sub`,
  `Papers.arxiv_2609_31544.fmLoss_centeredAffineVel_shared_le_iff`,
  `Papers.arxiv_2609_31544.centeredAffineEndpointLaw_mahalanobis`,
  `Papers.arxiv_2609_31544.flowJeffreysReal_mahalanobis`: shared centered affine optimality,
  uniqueness, Gaussian endpoint law, and squared Mahalanobis distance.
- `Papers.arxiv_2609_31544.condFmLoss_centeredAffineVel_sub`,
  `Papers.arxiv_2609_31544.fmLoss_centeredAffineVel_cond_le_iff`,
  `Papers.arxiv_2609_31544.centeredAffineEndpointLaw_gaussianJeffreys`,
  `Papers.arxiv_2609_31544.flowJeffreysReal_gaussianJeffreys`,
  `Papers.arxiv_2609_31544.flowJeffreysReal_gaussianJeffreys_same_cov`: condition-specific
  centered affine optimality, uniqueness, Gaussian endpoint law, and Gaussian Jeffreys divergence.
- `Papers.arxiv_2609_31544.exists_nonGaussian_bimodal_family_satisfying_all_hypotheses`:
  concrete non-Gaussian bimodal family simultaneously satisfying all correspondence hypotheses.

## Source correspondence

- `representational_flow_matching_arxiv.tex`:
  - Appendix A:
    `\label{prop:app-fm-mahalanobis}`, `\label{prop:app-fm-gaussian-jeffreys}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_31544

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability InformationTheory
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

/-! ### 2. Shared Centered Affine Flows Recover Squared Mahalanobis Distance -/

section MahalanobisCorrespondence

variable {C ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive definiteness of `pooledCov π p` when the pooled path covariance is invertible at
$t = 1$. -/
theorem posDef_pooledCov_of_isUnit_affinePathCov [Finite C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] {π : Measure C} [IsFiniteMeasure π]
    {p : C → Measure (EuclideanSpace ℝ ι)} [∀ c, IsProbabilityMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c)) {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    (hbarS : ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β (pooledCov π p) t)) :
    (pooledCov π p).PosDef := by
  rcases isInterpSchedule_iff.mp hsched with ⟨_, _, _, hα1, _, hβ1⟩
  have hpsd := posSemidef_pooledCov π p hp fun _ _ ↦ Integrable.of_finite
  have h1 := posDef_affinePathCov_of_isUnit α β hpsd (hbarS 1 (right_mem_Icc.mpr zero_le_one))
  rw [affinePathCov_apply, hα1, hβ1] at h1
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, one_pow,
    one_smul, zero_add] using h1

/-- Exact population excess-risk decomposition for shared centered affine flows relative to
`(optAffineLin α β (pooledCov π p), fun c ↦ ∫ x, x ∂p c)`. -/
theorem fmLoss_centeredAffineVel_shared_sub [Finite C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] {π : Measure C} [IsProbabilityMeasure π]
    {p : C → Measure (EuclideanSpace ℝ ι)} [∀ c, IsProbabilityMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c)) {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    (hbarS : ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β (pooledCov π p) t))
    {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) (b : C → EuclideanSpace ℝ ι) :
    fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β A (b c)) -
      fmLoss π (stdGaussianSource ι) p α β
        (fun c ↦ centeredAffineVel β (optAffineLin α β (pooledCov π p)) (∫ x, x ∂p c)) =
      (∫ t in (0 : ℝ)..1,
        ((A t - optAffineLin α β (pooledCov π p) t) * affinePathCov α β (pooledCov π p) t *
          (A t - optAffineLin α β (pooledCov π p) t)ᵀ).trace) +
        ∫ c, ⟪b c - ∫ x, x ∂p c,
          (affineMeanGram β A).toEuclideanLin (b c - ∫ x, x ∂p c)⟫ ∂π := by
  classical
  cases nonempty_fintype C
  set Sp := pooledCov π p
  set A_star := optAffineLin α β Sp
  have hA_star : ContinuousOn A_star (Icc 0 1) := continuousOn_optAffineLin hsched Sp hbarS
  have hpsd : Sp.PosSemidef := posSemidef_pooledCov π p hp fun _ _ ↦ Integrable.of_finite
  have hsum_π : ∑ c : C, π.real {c} = 1 := by
    have h1 : ∫ _ : C, (1 : ℝ) ∂π = ∑ c : C, π.real {c} := by
      rw [integral_fintype Integrable.of_finite]; simp
    simp [← h1]
  have hpool_sum : ∑ c : C, π.real {c} • TauCeti.covMatrix (p c) = Sp := (pooledCov_eq_sum π p).symm
  have hpool_quad : ∀ B : ℝ → Matrix ι ι ℝ, ContinuousOn B (Icc 0 1) →
      (∑ c : C, π.real {c} * ∫ t in (0 : ℝ)..1,
        ((B t * affinePathCov α β (TauCeti.covMatrix (p c)) t * (B t)ᵀ -
            B t * (affinePathCrossCov α β (TauCeti.covMatrix (p c)) t)ᵀ -
            affinePathCrossCov α β (TauCeti.covMatrix (p c)) t * (B t)ᵀ).trace +
          (deriv α t ^ 2 • (1 : Matrix ι ι ℝ) +
            deriv β t ^ 2 • TauCeti.covMatrix (p c)).trace)) =
        ∫ t in (0 : ℝ)..1,
          ((B t * affinePathCov α β Sp t * (B t)ᵀ - B t * (affinePathCrossCov α β Sp t)ᵀ -
              affinePathCrossCov α β Sp t * (B t)ᵀ).trace +
            (deriv α t ^ 2 • (1 : Matrix ι ι ℝ) + deriv β t ^ 2 • Sp).trace) := fun B hB ↦ by
    have hint_c : ∀ c : C, IntervalIntegrable (fun t ↦
        π.real {c} * ((B t * affinePathCov α β (TauCeti.covMatrix (p c)) t * (B t)ᵀ -
          B t * (affinePathCrossCov α β (TauCeti.covMatrix (p c)) t)ᵀ -
          affinePathCrossCov α β (TauCeti.covMatrix (p c)) t * (B t)ᵀ).trace +
          (deriv α t ^ 2 • (1 : Matrix ι ι ℝ) +
            deriv β t ^ 2 • TauCeti.covMatrix (p c)).trace)) volume 0 1 := fun c ↦
      (continuousOn_const.mul ((continuousOn_quad_trace hsched (TauCeti.covMatrix (p c)) hB).fun_add
        (continuousOn_deriv_trace hsched (TauCeti.covMatrix (p c))))).intervalIntegrable_of_Icc
        zero_le_one
    simp_rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun c _ ↦ (hint_c c).1]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hS_sum : (∑ c : C, π.real {c} • affinePathCov α β (TauCeti.covMatrix (p c)) t) =
        affinePathCov α β Sp t := by
      simp_rw [affinePathCov_apply, smul_add, Finset.sum_add_distrib, smul_comm (π.real _),
        ← Finset.smul_sum, ← Finset.sum_smul, hsum_π, one_smul, hpool_sum]
    have hR_sum : (∑ c : C, π.real {c} • affinePathCrossCov α β (TauCeti.covMatrix (p c)) t) =
        affinePathCrossCov α β Sp t := by
      simp_rw [affinePathCrossCov_apply, smul_add, Finset.sum_add_distrib, smul_comm (π.real _),
        ← Finset.smul_sum, ← Finset.sum_smul, hsum_π, one_smul, hpool_sum]
    have hD_sum : (∑ c : C, π.real {c} • (deriv α t ^ 2 • (1 : Matrix ι ι ℝ) +
        deriv β t ^ 2 • TauCeti.covMatrix (p c))) =
        deriv α t ^ 2 • (1 : Matrix ι ι ℝ) + deriv β t ^ 2 • Sp := by
      simp_rw [smul_add, Finset.sum_add_distrib, smul_comm (π.real _), ← Finset.smul_sum,
        ← Finset.sum_smul, hsum_π, one_smul, hpool_sum]
    dsimp only
    rw [← hS_sum, ← hR_sum, ← hD_sum]
    simp only [Matrix.trace_sum, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.transpose_sum, Matrix.transpose_smul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [fmLoss_eq_sum, fmLoss_eq_sum, integral_fintype Integrable.of_finite]
  simp_rw [condFmLoss_centeredAffineVel (hp _) hsched hA,
    condFmLoss_centeredAffineVel (hp _) hsched hA_star, sub_self, map_zero, inner_zero_right,
    add_zero, mul_add, Finset.sum_add_distrib, smul_eq_mul]
  have hconst_int := (continuousOn_deriv_trace hsched Sp).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  rw [hpool_quad A hA, hpool_quad A_star hA_star,
    intervalIntegral.integral_add
      ((continuousOn_quad_trace hsched Sp hA).intervalIntegrable_of_Icc zero_le_one) hconst_int,
    intervalIntegral.integral_add
      ((continuousOn_quad_trace hsched Sp hA_star).intervalIntegrable_of_Icc zero_le_one)
      hconst_int]
  linarith [excess_trace_integral hsched hpsd hbarS hA]

/-- Global optimality and uniqueness of `(optAffineLin α β (pooledCov π p), fun c ↦ ∫ x, x ∂p c)`
for the shared centered affine velocity class. -/
theorem fmLoss_centeredAffineVel_shared_le_iff [Finite C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] {π : Measure C} [IsProbabilityMeasure π]
    (hπ : ∀ c : C, 0 < π.real {c}) {p : C → Measure (EuclideanSpace ℝ ι)}
    [∀ c, IsProbabilityMeasure (p c)] (hp : ∀ c, MemLp id 2 (p c)) {α β : ℝ → ℝ}
    (hsched : IsInterpSchedule α β)
    (hbarS : ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β (pooledCov π p) t))
    (hG : (affineMeanGram β (optAffineLin α β (pooledCov π p))).PosDef)
    {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) (b : C → EuclideanSpace ℝ ι) :
    (∀ (A' : ℝ → Matrix ι ι ℝ), ContinuousOn A' (Icc 0 1) → ∀ b' : C → EuclideanSpace ℝ ι,
      fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β A (b c)) ≤
        fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β A' (b' c))) ↔
      EqOn A (optAffineLin α β (pooledCov π p)) (Icc 0 1) ∧ b = fun c ↦ ∫ x, x ∂p c := by
  classical
  cases nonempty_fintype C
  set Sp := pooledCov π p
  set A_star := optAffineLin α β Sp
  set b_star : C → EuclideanSpace ℝ ι := fun c ↦ ∫ x, x ∂p c
  have hA_star : ContinuousOn A_star (Icc 0 1) := continuousOn_optAffineLin hsched Sp hbarS
  have hpsd : Sp.PosSemidef := posSemidef_pooledCov π p hp fun _ _ ↦ Integrable.of_finite
  have hmin_star : ∀ (A' : ℝ → Matrix ι ι ℝ), ContinuousOn A' (Icc 0 1) →
      ∀ b' : C → EuclideanSpace ℝ ι,
        fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β A_star (b_star c)) ≤
          fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β A' (b' c)) :=
    fun A' hA' b' ↦ by
      have h1 := intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun t _ ↦
        trace_mul_posSemidef_mul_transpose_nonneg (A' t - A_star t)
          (posSemidef_affinePathCov α β hpsd t)
      have h2 : 0 ≤ ∫ c, ⟪b' c - b_star c,
          (affineMeanGram β A').toEuclideanLin (b' c - b_star c)⟫ ∂π :=
        integral_nonneg fun c ↦
          inner_affineMeanGram_nonneg hsched.contDiff_right hA' (b' c - b_star c)
      linarith [fmLoss_centeredAffineVel_shared_sub hp hsched hbarS hA' b']
  constructor
  · intro hmin
    have hle := hmin A_star hA_star b_star
    have hsub := fmLoss_centeredAffineVel_shared_sub hp hsched hbarS hA b
    have h1_nn := intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun t _ ↦
      trace_mul_posSemidef_mul_transpose_nonneg (A t - A_star t)
        (posSemidef_affinePathCov α β hpsd t)
    have hgram_nn := fun c ↦ inner_affineMeanGram_nonneg hsched.contDiff_right hA (b c - b_star c)
    have h2_nn : 0 ≤ ∫ c, ⟪b c - b_star c,
        (affineMeanGram β A).toEuclideanLin (b c - b_star c)⟫ ∂π := integral_nonneg hgram_nn
    have hA_eq := eqOn_optAffineLin_of_excess_le_zero hsched hpsd hbarS hA (by linarith)
    have hGA_eq := affineMeanGram_congr_Icc β hA_eq
    have h2_zero : (∑ c : C, π.real {c} *
        ⟪b c - b_star c, (affineMeanGram β A_star).toEuclideanLin (b c - b_star c)⟫) = 0 := by
      have h0 : ∫ c, ⟪b c - b_star c,
          (affineMeanGram β A).toEuclideanLin (b c - b_star c)⟫ ∂π = 0 := by linarith
      rw [hGA_eq, integral_fintype Integrable.of_finite] at h0; simpa [smul_eq_mul] using h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
      mul_nonneg (hπ c).le (hGA_eq ▸ hgram_nn c)).mp h2_zero
    refine ⟨hA_eq, funext fun c ↦ sub_eq_zero.mp (eq_zero_of_inner_posDef_le_zero hG ?_)⟩
    exact ((mul_eq_zero.mp (hall c (Finset.mem_univ c))).resolve_left (hπ c).ne').le
  · rintro ⟨hA_eq, rfl⟩ A' hA' b'
    have htr0 : (∫ t in (0 : ℝ)..1,
        ((A t - A_star t) * affinePathCov α β Sp t * (A t - A_star t)ᵀ).trace) = 0 :=
      (intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; simp [hA_eq ht]).trans intervalIntegral.integral_zero
    have hb0 : (∫ c, ⟪b_star c - b_star c,
        (affineMeanGram β A).toEuclideanLin (b_star c - b_star c)⟫ ∂π) = 0 := by simp
    linarith [fmLoss_centeredAffineVel_shared_sub hp hsched hbarS hA b_star, hmin_star A' hA' b']

/-- Every population-optimal shared centered affine flow has $b_c = \mu_c$ and induces endpoint
distribution $q_c = \mathcal{N}(\mu_c, \Sigma_{\mathrm{pool}})$. -/
theorem centeredAffineEndpointLaw_mahalanobis [Finite C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] {π : Measure C} [IsProbabilityMeasure π]
    (hπ : ∀ c : C, 0 < π.real {c}) {p : C → Measure (EuclideanSpace ℝ ι)}
    [∀ c, IsProbabilityMeasure (p c)] (hp : ∀ c, MemLp id 2 (p c)) {α β : ℝ → ℝ}
    (hsched : IsInterpSchedule α β)
    (hbarS : ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β (pooledCov π p) t))
    (hG : (affineMeanGram β (optAffineLin α β (pooledCov π p))).PosDef)
    {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) {b : C → EuclideanSpace ℝ ι}
    (hopt : ∀ (A' : ℝ → Matrix ι ι ℝ), ContinuousOn A' (Icc 0 1) → ∀ b' : C → EuclideanSpace ℝ ι,
      fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β A (b c)) ≤
        fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β A' (b' c))) (c : C) :
    centeredAffineEndpointLaw β A (b c) = multivariateGaussian (∫ x, x ∂p c) (pooledCov π p) := by
  rcases (fmLoss_centeredAffineVel_shared_le_iff hπ hp hsched hbarS hG hA b).mp hopt with
    ⟨hA_eq, rfl⟩
  exact centeredAffineEndpointLaw_optAffineLin hsched (isHermitian_pooledCov π p) hbarS hA_eq _

/-- Every population-optimal shared centered affine flow recovers the squared Mahalanobis
representational distance $(\mu_a - \mu_b)^\top \Sigma_{\mathrm{pool}}^{-1} (\mu_a - \mu_b)$. -/
theorem flowJeffreysReal_mahalanobis [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {π : Measure C} [IsProbabilityMeasure π] (hπ : ∀ c : C, 0 < π.real {c})
    {p : C → Measure (EuclideanSpace ℝ ι)} [∀ c, IsProbabilityMeasure (p c)]
    (hp : ∀ c, MemLp id 2 (p c)) {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    (hbarS : ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β (pooledCov π p) t))
    (hG : (affineMeanGram β (optAffineLin α β (pooledCov π p))).PosDef)
    {A : ℝ → Matrix ι ι ℝ} (hA : ContinuousOn A (Icc 0 1)) {b : C → EuclideanSpace ℝ ι}
    (hopt : ∀ (A' : ℝ → Matrix ι ι ℝ), ContinuousOn A' (Icc 0 1) → ∀ b' : C → EuclideanSpace ℝ ι,
      fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β A (b c)) ≤
        fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β A' (b' c))) (a d : C) :
    flowJeffreysReal (fun c ↦ centeredAffineEndpointLaw β A (b c)) a d =
      ⟪∫ x, x ∂p a - ∫ x, x ∂p d,
        (pooledCov π p)⁻¹.toEuclideanLin (∫ x, x ∂p a - ∫ x, x ∂p d)⟫ := by
  have hfun : (fun c ↦ centeredAffineEndpointLaw β A (b c)) =
      fun c ↦ multivariateGaussian (∫ x, x ∂p c) (pooledCov π p) :=
    funext (centeredAffineEndpointLaw_mahalanobis hπ hp hsched hbarS hG hA hopt)
  rw [hfun]
  exact flowJeffreysReal_same_cov _ (posDef_pooledCov_of_isUnit_affinePathCov hp hsched hbarS) a d

end MahalanobisCorrespondence

/-! ### 3. Condition-Specific Centered Affine Flows Recover Gaussian Jeffreys Divergence -/

section GaussianJeffreysCorrespondence

variable {C ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact single-condition excess-risk decomposition for `centeredAffineVel` relative to
`(optAffineLin α β (TauCeti.covMatrix p_c), ∫ x, x ∂p_c)`. -/
theorem condFmLoss_centeredAffineVel_sub {p_c : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure p_c] (hp : MemLp id 2 p_c) {α β : ℝ → ℝ}
    (hsched : IsInterpSchedule α β)
    (hSc : ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β (TauCeti.covMatrix p_c) t))
    {A_c : ℝ → Matrix ι ι ℝ} (hA_c : ContinuousOn A_c (Icc 0 1)) (b_c : EuclideanSpace ℝ ι) :
    condFmLoss (stdGaussianSource ι) p_c α β (centeredAffineVel β A_c b_c) -
      condFmLoss (stdGaussianSource ι) p_c α β
        (centeredAffineVel β (optAffineLin α β (TauCeti.covMatrix p_c)) (∫ x, x ∂p_c)) =
      (∫ t in (0 : ℝ)..1,
        ((A_c t - optAffineLin α β (TauCeti.covMatrix p_c) t) *
          affinePathCov α β (TauCeti.covMatrix p_c) t *
          (A_c t - optAffineLin α β (TauCeti.covMatrix p_c) t)ᵀ).trace) +
        ⟪b_c - ∫ x, x ∂p_c, (affineMeanGram β A_c).toEuclideanLin (b_c - ∫ x, x ∂p_c)⟫ := by
  set Sc := TauCeti.covMatrix p_c
  set A_star := optAffineLin α β Sc
  have hA_star : ContinuousOn A_star (Icc 0 1) := continuousOn_optAffineLin hsched Sc hSc
  have hconst_int := (continuousOn_deriv_trace hsched Sc).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  rw [condFmLoss_centeredAffineVel hp hsched hA_c b_c,
    condFmLoss_centeredAffineVel hp hsched hA_star (∫ x, x ∂p_c)]
  simp only [sub_self, map_zero, inner_zero_right, add_zero]
  rw [intervalIntegral.integral_add
      ((continuousOn_quad_trace hsched Sc hA_c).intervalIntegrable_of_Icc zero_le_one) hconst_int,
    intervalIntegral.integral_add
      ((continuousOn_quad_trace hsched Sc hA_star).intervalIntegrable_of_Icc zero_le_one)
      hconst_int]
  linarith [excess_trace_integral hsched (TauCeti.posSemidef_covMatrix p_c hp) hSc hA_c]

/-- Global optimality and conditionwise uniqueness of
`(fun c ↦ optAffineLin α β (TauCeti.covMatrix (p c)), fun c ↦ ∫ x, x ∂p c)` for the
condition-specific centered affine velocity class. -/
theorem fmLoss_centeredAffineVel_cond_le_iff [Finite C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] {π : Measure C} [IsFiniteMeasure π]
    (hπ : ∀ c : C, 0 < π.real {c}) {p : C → Measure (EuclideanSpace ℝ ι)}
    [∀ c, IsProbabilityMeasure (p c)] (hp : ∀ c, MemLp id 2 (p c)) {α β : ℝ → ℝ}
    (hsched : IsInterpSchedule α β)
    (hS : ∀ c, ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β (TauCeti.covMatrix (p c)) t))
    (hG : ∀ c, (affineMeanGram β (optAffineLin α β (TauCeti.covMatrix (p c)))).PosDef)
    {A : C → ℝ → Matrix ι ι ℝ} (hA : ∀ c, ContinuousOn (A c) (Icc 0 1))
    (b : C → EuclideanSpace ℝ ι) :
    (∀ (A' : C → ℝ → Matrix ι ι ℝ), (∀ c, ContinuousOn (A' c) (Icc 0 1)) →
      ∀ b' : C → EuclideanSpace ℝ ι,
        fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β (A c) (b c)) ≤
          fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β (A' c) (b' c))) ↔
      (∀ c, EqOn (A c) (optAffineLin α β (TauCeti.covMatrix (p c))) (Icc 0 1)) ∧
        b = fun c ↦ ∫ x, x ∂p c := by
  let S_set : C → Set ((ℝ → Matrix ι ι ℝ) × EuclideanSpace ℝ ι) :=
    fun _ ↦ {q | ContinuousOn q.1 (Icc 0 1)}
  let vel : ∀ _ : C, ((ℝ → Matrix ι ι ℝ) × EuclideanSpace ℝ ι) →
      ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun _ q ↦ centeredAffineVel β q.1 q.2
  have hsep := fmLoss_le_iff_forall_cond hπ (S := S_set) vel (ρ₀ := stdGaussianSource ι) (p := p)
    (α := α) (β := β) (θ₀ := fun c ↦ (A c, b c)) hA
  have hlhs : (∀ (A' : C → ℝ → Matrix ι ι ℝ), (∀ c, ContinuousOn (A' c) (Icc 0 1)) →
      ∀ b' : C → EuclideanSpace ℝ ι,
        fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β (A c) (b c)) ≤
          fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β (A' c) (b' c))) ↔
      (∀ θ : ∀ c, (ℝ → Matrix ι ι ℝ) × EuclideanSpace ℝ ι, (∀ c, θ c ∈ S_set c) →
        fmLoss π (stdGaussianSource ι) p α β (fun c ↦ vel c (A c, b c)) ≤
          fmLoss π (stdGaussianSource ι) p α β (fun c ↦ vel c (θ c))) :=
    ⟨fun h θ hθ ↦ h (fun c ↦ (θ c).1) hθ (fun c ↦ (θ c).2),
      fun h A' hA' b' ↦ h (fun c ↦ (A' c, b' c)) hA'⟩
  rw [hlhs, hsep]
  have hcond_iff : ∀ c : C,
      (∀ η ∈ S_set c, condFmLoss (stdGaussianSource ι) (p c) α β (vel c (A c, b c)) ≤
        condFmLoss (stdGaussianSource ι) (p c) α β (vel c η)) ↔
      EqOn (A c) (optAffineLin α β (TauCeti.covMatrix (p c))) (Icc 0 1) ∧
        b c = ∫ x, x ∂p c := fun c ↦ by
    set Sc := TauCeti.covMatrix (p c)
    set A_star := optAffineLin α β Sc
    set μ_c := ∫ x, x ∂p c
    have hpsd : Sc.PosSemidef := TauCeti.posSemidef_covMatrix (p c) (hp c)
    have hmin_star : ∀ η ∈ S_set c,
        condFmLoss (stdGaussianSource ι) (p c) α β (centeredAffineVel β A_star μ_c) ≤
          condFmLoss (stdGaussianSource ι) (p c) α β (centeredAffineVel β η.1 η.2) := by
      rintro ⟨A', b'⟩ (hA' : ContinuousOn A' (Icc 0 1))
      have h1 := intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun t _ ↦
        trace_mul_posSemidef_mul_transpose_nonneg (A' t - A_star t)
          (posSemidef_affinePathCov α β hpsd t)
      linarith [condFmLoss_centeredAffineVel_sub (hp c) hsched (hS c) hA' b',
        inner_affineMeanGram_nonneg hsched.contDiff_right hA' (b' - μ_c)]
    constructor
    · intro hmin
      have hle := hmin (A_star, μ_c) (continuousOn_optAffineLin hsched Sc (hS c))
      have hsub := condFmLoss_centeredAffineVel_sub (hp c) hsched (hS c) (hA c) (b c)
      have h1_nn := intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun t _ ↦
        trace_mul_posSemidef_mul_transpose_nonneg (A c t - A_star t)
          (posSemidef_affinePathCov α β hpsd t)
      have h2_nn := inner_affineMeanGram_nonneg hsched.contDiff_right (hA c) (b c - μ_c)
      have hA_eq := eqOn_optAffineLin_of_excess_le_zero hsched hpsd (hS c) (hA c) (by linarith)
      refine ⟨hA_eq, sub_eq_zero.mp (eq_zero_of_inner_posDef_le_zero (hG c) ?_)⟩
      rw [← affineMeanGram_congr_Icc β hA_eq]; linarith
    · rintro ⟨hA_eq, hbc⟩ η hη
      have htr0 : (∫ t in (0 : ℝ)..1,
          ((A c t - A_star t) * affinePathCov α β Sc t * (A c t - A_star t)ᵀ).trace) = 0 :=
        (intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht; simp [hA_eq ht]).trans intervalIntegral.integral_zero
      have hb0 : ⟪b c - μ_c, (affineMeanGram β (A c)).toEuclideanLin (b c - μ_c)⟫ = 0 := by
        simp [hbc]
      linarith [condFmLoss_centeredAffineVel_sub (hp c) hsched (hS c) (hA c) (b c), hmin_star η hη]
  simp_rw [hcond_iff, forall_and, funext_iff]

/-- Every population-optimal condition-specific centered affine flow has $b_c = \mu_c$ and induces
endpoint distribution $q_c = \mathcal{N}(\mu_c, \Sigma_c)$. -/
theorem centeredAffineEndpointLaw_gaussianJeffreys [Finite C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] {π : Measure C} [IsFiniteMeasure π]
    (hπ : ∀ c : C, 0 < π.real {c}) {p : C → Measure (EuclideanSpace ℝ ι)}
    [∀ c, IsProbabilityMeasure (p c)] (hp : ∀ c, MemLp id 2 (p c)) {α β : ℝ → ℝ}
    (hsched : IsInterpSchedule α β)
    (hS : ∀ c, ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β (TauCeti.covMatrix (p c)) t))
    (hG : ∀ c, (affineMeanGram β (optAffineLin α β (TauCeti.covMatrix (p c)))).PosDef)
    {A : C → ℝ → Matrix ι ι ℝ} (hA : ∀ c, ContinuousOn (A c) (Icc 0 1))
    {b : C → EuclideanSpace ℝ ι}
    (hopt : ∀ (A' : C → ℝ → Matrix ι ι ℝ), (∀ c, ContinuousOn (A' c) (Icc 0 1)) →
      ∀ b' : C → EuclideanSpace ℝ ι,
        fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β (A c) (b c)) ≤
          fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β (A' c) (b' c)))
    (c : C) :
    centeredAffineEndpointLaw β (A c) (b c) =
      multivariateGaussian (∫ x, x ∂p c) (TauCeti.covMatrix (p c)) := by
  rcases (fmLoss_centeredAffineVel_cond_le_iff hπ hp hsched hS hG hA b).mp hopt with ⟨hA_eq, rfl⟩
  exact centeredAffineEndpointLaw_optAffineLin hsched (TauCeti.isHermitian_covMatrix (p c))
    (hS c) (hA_eq c) _

/-- Every population-optimal condition-specific centered affine flow recovers the closed-form
Gaussian Jeffreys divergence between $\mathcal{N}(\mu_a, \Sigma_a)$ and
$\mathcal{N}(\mu_d, \Sigma_d)$. -/
theorem flowJeffreysReal_gaussianJeffreys [Finite C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] {π : Measure C} [IsFiniteMeasure π]
    (hπ : ∀ c : C, 0 < π.real {c}) {p : C → Measure (EuclideanSpace ℝ ι)}
    [∀ c, IsProbabilityMeasure (p c)] (hp : ∀ c, MemLp id 2 (p c))
    (hcov : ∀ c, (TauCeti.covMatrix (p c)).PosDef) {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    (hS : ∀ c, ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β (TauCeti.covMatrix (p c)) t))
    (hG : ∀ c, (affineMeanGram β (optAffineLin α β (TauCeti.covMatrix (p c)))).PosDef)
    {A : C → ℝ → Matrix ι ι ℝ} (hA : ∀ c, ContinuousOn (A c) (Icc 0 1))
    {b : C → EuclideanSpace ℝ ι}
    (hopt : ∀ (A' : C → ℝ → Matrix ι ι ℝ), (∀ c, ContinuousOn (A' c) (Icc 0 1)) →
      ∀ b' : C → EuclideanSpace ℝ ι,
        fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β (A c) (b c)) ≤
          fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β (A' c) (b' c)))
    (a d : C) :
    flowJeffreysReal (fun c ↦ centeredAffineEndpointLaw β (A c) (b c)) a d =
      2⁻¹ * (((TauCeti.covMatrix (p d))⁻¹ * TauCeti.covMatrix (p a)).trace +
        ((TauCeti.covMatrix (p a))⁻¹ * TauCeti.covMatrix (p d)).trace -
        2 * (Fintype.card ι : ℝ) +
        ⟪∫ x, x ∂p a - ∫ x, x ∂p d,
          ((TauCeti.covMatrix (p a))⁻¹ + (TauCeti.covMatrix (p d))⁻¹).toEuclideanLin
            (∫ x, x ∂p a - ∫ x, x ∂p d)⟫) := by
  have hfun : (fun c ↦ centeredAffineEndpointLaw β (A c) (b c)) =
      fun c ↦ multivariateGaussian (∫ x, x ∂p c) (TauCeti.covMatrix (p c)) :=
    funext (centeredAffineEndpointLaw_gaussianJeffreys hπ hp hsched hS hG hA hopt)
  have hneg : ∫ x, x ∂p d - ∫ x, x ∂p a = -(∫ x, x ∂p a - ∫ x, x ∂p d) := by abel
  rw [hfun, flowJeffreysReal_def, toReal_jeffreysDiv_multivariateGaussian _ _ (hcov a) (hcov d),
    hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Equal-covariance specialization $\Sigma_a = \Sigma_d = \Sigma$ of the condition-specific
Gaussian Jeffreys flow distance. -/
theorem flowJeffreysReal_gaussianJeffreys_same_cov [Finite C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] {π : Measure C} [IsFiniteMeasure π]
    (hπ : ∀ c : C, 0 < π.real {c}) {p : C → Measure (EuclideanSpace ℝ ι)}
    [∀ c, IsProbabilityMeasure (p c)] (hp : ∀ c, MemLp id 2 (p c))
    (hcov : ∀ c, (TauCeti.covMatrix (p c)).PosDef) {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    (hS : ∀ c, ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β (TauCeti.covMatrix (p c)) t))
    (hG : ∀ c, (affineMeanGram β (optAffineLin α β (TauCeti.covMatrix (p c)))).PosDef)
    {A : C → ℝ → Matrix ι ι ℝ} (hA : ∀ c, ContinuousOn (A c) (Icc 0 1))
    {b : C → EuclideanSpace ℝ ι}
    (hopt : ∀ (A' : C → ℝ → Matrix ι ι ℝ), (∀ c, ContinuousOn (A' c) (Icc 0 1)) →
      ∀ b' : C → EuclideanSpace ℝ ι,
        fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β (A c) (b c)) ≤
          fmLoss π (stdGaussianSource ι) p α β (fun c ↦ centeredAffineVel β (A' c) (b' c)))
    {a d : C} (had : TauCeti.covMatrix (p a) = TauCeti.covMatrix (p d)) :
    flowJeffreysReal (fun c ↦ centeredAffineEndpointLaw β (A c) (b c)) a d =
      ⟪∫ x, x ∂p a - ∫ x, x ∂p d,
        (TauCeti.covMatrix (p a))⁻¹.toEuclideanLin (∫ x, x ∂p a - ∫ x, x ∂p d)⟫ := by
  have hunit : IsUnit (TauCeti.covMatrix (p a)).det :=
    isUnit_iff_ne_zero.mpr (hcov a).det_pos.ne'
  rw [flowJeffreysReal_gaussianJeffreys hπ hp hcov hsched hS hG hA hopt a d, ← had,
    Matrix.nonsing_inv_mul _ hunit, Matrix.trace_one, map_add, LinearMap.add_apply,
    inner_add_right]
  ring

end GaussianJeffreysCorrespondence

/-! ### 4. Joint Non-Vacuity Witness: Shifted Bimodal Mixture on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

/-- Joint intended-domain witness: there exist a probability prior $\pi$ on `Bool`, a linear
interpolation schedule $(\alpha_t, \beta_t)$, and genuinely non-Gaussian bimodal response laws
$p_c$ on `EuclideanSpace ℝ (Fin 2)` with distinct centered nonzero means and positive definite
covariances simultaneously satisfying all hypotheses of the Euclidean, cosine, correlation,
Mahalanobis, and Gaussian Jeffreys flow-matching correspondences. -/
theorem exists_nonGaussian_bimodal_family_satisfying_all_hypotheses :
    ∃ (π : Measure Bool) (p : Bool → Measure (EuclideanSpace ℝ (Fin 2))) (α β : ℝ → ℝ),
      IsProbabilityMeasure π ∧
      (∀ c : Bool, 0 < π.real {c}) ∧
      (∀ c : Bool, IsProbabilityMeasure (p c)) ∧
      (∀ c : Bool, MemLp id 2 (p c)) ∧
      (∀ c : Bool, p c ≠ multivariateGaussian (∫ x, x ∂p c) (TauCeti.covMatrix (p c))) ∧
      ∫ x, x ∂p false ≠ ∫ x, x ∂p true ∧
      IsInterpSchedule α β ∧
      0 < scheduleEnergy β ∧
      (∀ c : Bool, ∫ x, x ∂p c ≠ 0) ∧
      (∀ c : Bool, (centeringMatrix (Fin 2)).toEuclideanLin (∫ x, x ∂p c) ≠ 0) ∧
      (∀ c : Bool, (TauCeti.covMatrix (p c)).PosDef) ∧
      (pooledCov π p).PosDef ∧
      (∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β (pooledCov π p) t)) ∧
      (∀ c : Bool, ∀ t ∈ Icc 0 1, IsUnit (affinePathCov α β (TauCeti.covMatrix (p c)) t)) ∧
      (affineMeanGram β (optAffineLin α β (pooledCov π p))).PosDef ∧
      (∀ c : Bool, (affineMeanGram β (optAffineLin α β (TauCeti.covMatrix (p c)))).PosDef) := by
  let π : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1
  let m : Bool → EuclideanSpace ℝ (Fin 2) := fun c ↦ if c then v₀ else -v₀
  let p : Bool → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun c ↦ bivariateGaussianMixture.map (fun x ↦ x + m c)
  let α : ℝ → ℝ := fun t ↦ 1 - t
  let β : ℝ → ℝ := fun t ↦ t
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, ← add_smul, hhalf, one_smul]⟩
  have hπ_pos : ∀ c : Bool, 0 < π.real {c} := fun c ↦ by
    cases c <;> simp [π, measureReal_def]
  have hp_prob : ∀ c : Bool, IsProbabilityMeasure (p c) := fun c ↦
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hp_Lp : ∀ c : Bool, MemLp id 2 (p c) := fun c ↦ by
    rw [memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
    exact memLp_id_bivariateGaussianMixture.add (memLp_const (m c))
  have hm_eq : ∀ c : Bool, ∫ x, x ∂p c = m c := fun c ↦ by
    dsimp only [p]
    have hid : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) bivariateGaussianMixture :=
      memLp_id_bivariateGaussianMixture.integrable one_le_two
    rw [integral_map (by fun_prop) (by fun_prop), integral_add hid (integrable_const (m c)),
      integral_id_bivariateGaussianMixture, integral_const, probReal_univ, one_smul, zero_add]
  have hcov_eq : ∀ c : Bool, TauCeti.covMatrix (p c) = S₀ := fun c ↦ by
    ext i j
    have hcoord : ∀ k : Fin 2,
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) bivariateGaussianMixture := fun k ↦ by
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        (memLp_id_bivariateGaussianMixture.continuousLinearMap_comp (𝕜 := ℝ)
          (EuclideanSpace.proj k)).integrable one_le_two
    dsimp only [p]
    rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
    change cov[fun x : EuclideanSpace ℝ (Fin 2) ↦ x i + m c i,
      fun x : EuclideanSpace ℝ (Fin 2) ↦ x j + m c j; bivariateGaussianMixture] = S₀ i j
    rw [covariance_add_const_left (hcoord i), covariance_add_const_right (hcoord j),
      ← TauCeti.covMatrix_apply, covMatrix_bivariateGaussianMixture]
  have hS₀_pos : S₀.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hpool_eq : pooledCov π p = S₀ := by
    rw [pooledCov_eq_sum π p]; simp_rw [hcov_eq, ← Finset.sum_smul]
    have hsum : ∑ c : Bool, π.real {c} = 1 := by simp [π, measureReal_def]; norm_num
    rw [hsum, one_smul]
  have hpath_unit : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (affinePathCov α β S₀ t) := fun t _ ↦
    (posDef_affinePathCov_of_ne_zero hS₀_pos (by
      by_contra h; push Not at h; simp only [α, β] at h; linarith)).isUnit
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0; simp [v₀] at h0
  have hm_ne : ∀ c : Bool, m c ≠ 0 := fun c ↦ by cases c; exacts [neg_ne_zero.mpr hv₀_ne, hv₀_ne]
  have hm_cent : ∀ c : Bool, IsCenteredVec (m c) := fun c ↦ by
    cases c <;> exact isCenteredVec_iff.mpr (by simp [m, v₀, Fin.sum_univ_two])
  have hnonGauss : ∀ c : Bool, p c ≠ multivariateGaussian (m c) S₀ := fun c heq ↦ by
    have hmap := congr_arg (Measure.map fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y + (-m c)) heq
    have hlhs : (p c).map (fun y ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y + (-m c)) =
        bivariateGaussianMixture := by
      dsimp only [p]; rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have hcomp : ((fun y : EuclideanSpace ℝ (Fin 2) ↦
          (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y + (-m c)) ∘ fun x ↦ x + m c) = id := by
        funext x; simp
      rw [hcomp, Measure.map_id]
    have hrhs : (multivariateGaussian (m c) S₀).map
        (fun y ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y + (-m c)) =
        multivariateGaussian 0 S₀ := by
      rw [map_affine_multivariateGaussian (m c) hS₀_pos.posSemidef 1 (-m c)]; simp
    rw [hlhs, hrhs] at hmap
    exact bivariateGaussianMixture_ne_multivariateGaussian hmap
  have hsched : IsInterpSchedule α β := isInterpSchedule_linear
  have hdβ0 : deriv β 0 ≠ 0 := by simp [β]
  have hgram : (affineMeanGram β (optAffineLin α β S₀)).PosDef :=
    posDef_affineMeanGram_of_deriv_zero_ne_zero contDiff_id rfl hdβ0
      (continuousOn_optAffineLin hsched S₀ hpath_unit)
  refine ⟨π, p, α, β, hπ_prob, hπ_pos, hp_prob, hp_Lp, ?_, ?_, hsched, hsched.scheduleEnergy_pos,
    ?_, ?_, ?_, hpool_eq ▸ hS₀_pos, hpool_eq ▸ hpath_unit, ?_, hpool_eq ▸ hgram, ?_⟩
  · intro c; rw [hm_eq, hcov_eq]; exact hnonGauss c
  · rw [hm_eq, hm_eq]; intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0; simp [m, v₀] at h0; norm_num at h0
  · intro c; rw [hm_eq]; exact hm_ne c
  · intro c; rw [hm_eq, centeringMatrix_toEuclideanLin_eq_self_iff.mpr (hm_cent c)]; exact hm_ne c
  · intro c; rw [hcov_eq]; exact hS₀_pos
  · intro c; rw [hcov_eq]; exact hpath_unit
  · intro c; rw [hcov_eq]; exact hgram

end NonVacuityWitness

end Papers.arxiv_2609_31544
