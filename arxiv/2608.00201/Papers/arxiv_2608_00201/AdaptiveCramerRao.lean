module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Lee, Xiaoou Li, "On the
   Asymptotics of Item Selection in Multidimensional Computerized Adaptive Testing",
   arXiv:2608.00201, https://arxiv.org/abs/2608.00201. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2608_00201.AdaptiveLikelihood

import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# KKT Optimal Mixture Bound, Adaptive Cramér–Rao Inequality, and Cosine-Squared Prior

Building on `Papers.«arxiv-2608.00201».AdaptiveLikelihood`, this module establishes:

1. **KKT Optimal Mixture Trace Inequality**:
   - `kkt_optimalInfoMatrix_trace_le` proves that at the unique optimal mixture matrix `M_star`,
     `tr(W_δ² M_star⁻¹ I_a(θ_star) M_star⁻¹) ≤ weightedAOptCriterion δ M_star⁻¹` for every `a`.
   - `trace_expectedCumInfo_le_mul_optVal` deduces
     `tr(W_δ² M_star⁻¹ E_{θ_star}[Λ_T(θ_star)] M_star⁻¹) ≤ T * weightedAOptCriterion δ M_star⁻¹`.
2. **Adaptive Finite-Sample Cramér–Rao and First-Order Unbiased Lower Bounds**:
   - `euclideanCLMMatrix`, `m2plWMSE_eq_integral_inner_weightSqDiag`.
   - `wmse_ge_weightedAOpt_cramerRao` proves the exact finite-sample matrix Cramér–Rao bound
     `tr(W_δ² D (E_{θ_star}[Λ_T(θ_star)])⁻¹ Dᵀ) + ‖m(θ_star) - θ_star‖_{W_δ}² ≤ WMSE_δ(θ_hat)`
     via `InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral`.
   - `weightedAOpt_inv_expectedCumInfo_ge_optVal` proves the simplex mixture bound
     `T⁻¹ * m2plSimplexOptVal α b δ θ ≤ Φ_{1, δ}((E_θ[Λ_T(θ)])⁻¹)`.
   - `sq_trace_deriv_le_wmse_mul_trace_expectedCumInfo` and `liminf_wmse_ge_of_firstOrderUnbiased`
     establish the repaired asymptotic lower bound
     `m2plSimplexOptVal α b δ θ_star ≤ liminf_{r→∞} T_r · WMSE_δ(θ_hat_r)` whenever
     `fderiv ℝ m_r θ_star → id`.
3. **Smooth Compactly Supported Cosine-Squared Prior**:
   - `m2plCosinePrior1D`, `m2plCosinePrior1DDeriv`, `m2plCosinePrior1DMeasure`,
     `m2plCosinePriorDens`, `m2plCosinePrior`, and `m2plCosinePriorScore1D`, together with exact
     normalization, compact ball support, prior Fisher information `4 / ε²`, and one-dimensional
     integration by parts.

## Main declarations

- `Papers.«arxiv-2608.00201».kkt_optimalInfoMatrix_trace_le`,
  `Papers.«arxiv-2608.00201».trace_expectedCumInfo_le_mul_optVal`.
- `Papers.«arxiv-2608.00201».euclideanCLMMatrix`,
  `Papers.«arxiv-2608.00201».m2plWMSE_eq_integral_inner_weightSqDiag`,
  `Papers.«arxiv-2608.00201».wmse_ge_weightedAOpt_cramerRao`,
  `Papers.«arxiv-2608.00201».weightedAOpt_inv_expectedCumInfo_ge_optVal`,
  `Papers.«arxiv-2608.00201».sq_trace_deriv_le_wmse_mul_trace_expectedCumInfo`,
  `Papers.«arxiv-2608.00201».liminf_wmse_ge_of_firstOrderUnbiased`.
- `Papers.«arxiv-2608.00201».m2plCosinePrior1D`, `Papers.«arxiv-2608.00201».m2plCosinePrior1DDeriv`,
  `Papers.«arxiv-2608.00201».m2plCosinePrior1DMeasure`,
  `Papers.«arxiv-2608.00201».m2plCosinePriorDens`,
  `Papers.«arxiv-2608.00201».m2plCosinePrior`, `Papers.«arxiv-2608.00201».m2plCosinePriorScore1D`,
  `Papers.«arxiv-2608.00201».ae_mem_closedBall_m2plCosinePrior`.

## Source correspondence

- `main.tex` (`arXiv:2608.00201v1`):
  - `\label{thm:optimality}`(2), `\label{eq:lowerbound}`, `\label{rem:unbiased}`
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2608_00201

open ProbabilityTheory

/-! ### 1. KKT Optimal Mixture Trace Inequality -/

section KKTOptimalTrace

/-- **KKT trace inequality at the optimal mixture matrix `M_star`**:
at any minimizer `M_star` of `A ↦ weightedAOptCriterion δ A⁻¹` over
`{A ∈ convexHull ℝ (Set.range (fun a ↦ m2plItemInfo α b a θ)) | A.PosDef}`, every item
type `a : Fin M` satisfies
`tr(W_δ² * (M_star⁻¹ * I_a(θ) * M_star⁻¹)) ≤ weightedAOptCriterion δ M_star⁻¹`. -/
theorem kkt_optimalInfoMatrix_trace_le {M d_I d_N : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    {M_star : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hM_mem : M_star ∈ convexHull ℝ (Set.range (fun a : Fin M ↦ m2plItemInfo α b a θ)))
    (hM_pd : M_star.PosDef)
    (hM_min : IsMinOn (fun A ↦ weightedAOptCriterion δ A⁻¹)
      {A ∈ convexHull ℝ (Set.range (fun a : Fin M ↦ m2plItemInfo α b a θ)) | A.PosDef} M_star)
    (a : Fin M) :
    (weightSqDiag d_I d_N δ * (M_star⁻¹ * m2plItemInfo α b a θ * M_star⁻¹)).trace ≤
      weightedAOptCriterion δ M_star⁻¹ := by
  let ι := Fin d_I ⊕ Fin d_N
  let I_a : Matrix ι ι ℝ := m2plItemInfo α b a θ
  let B : ℝ → Matrix ι ι ℝ := fun t ↦ (1 - t) • M_star + t • I_a
  have hB_pd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (B t).PosDef := fun t ht ↦
    (hM_pd.smul (sub_pos.mpr ht.2)).add_posSemidef ((m2plItemInfo_posSemidef α b a θ).smul ht.1.le)
  have hB_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      B t ∈ convexHull ℝ (Set.range (fun c : Fin M ↦ m2plItemInfo α b c θ)) := fun t ht ↦
    (convex_convexHull ℝ _) hM_mem (subset_convexHull ℝ _ ⟨a, rfl⟩)
      (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have hdiff_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ (weightedAOptCriterion δ (B t)⁻¹ - weightedAOptCriterion δ M_star⁻¹) / t :=
    fun t ht ↦ div_nonneg (sub_nonneg.mpr (hM_min ⟨hB_mem t ht, hB_pd t ht⟩)) ht.1.le
  have hB_deriv : HasDerivAt B (I_a - M_star) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • M_star) ((-1 : ℝ) • M_star) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub 1).smul_const M_star
    have h2 : HasDerivAt (fun t : ℝ ↦ t • I_a) ((1 : ℝ) • I_a) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const I_a
    exact (h1.fun_add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hB0 : B 0 = M_star := by simp [B]
  let _ : Invertible M_star := hM_pd.isUnit.invertible
  have hB_cont : Continuous B :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hinv_contAt : ContinuousAt (fun t : ℝ ↦ (B t)⁻¹) 0 := by
    have hdet0 : (B 0).det ≠ 0 := by rw [hB0]; exact hM_pd.det_pos.ne'
    have hinv_at : ContinuousAt (fun X : Matrix ι ι ℝ ↦ X⁻¹) (B 0) :=
      continuousAt_matrix_inv (B 0)
        (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet0)
    exact hinv_at.comp hB_cont.continuousAt
  have hB_inv_deriv :
      HasDerivAt (fun t : ℝ ↦ (B t)⁻¹) (-(M_star⁻¹ * (I_a - M_star) * M_star⁻¹)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope_B : Tendsto (fun t : ℝ ↦ t⁻¹ • (B t - B 0)) (𝓝[≠] 0) (𝓝 (I_a - M_star)) :=
      (hasDerivAt_iff_tendsto_slope.mp hB_deriv).congr fun t ↦ by simp [slope_def_module]
    have hprod_lim : Tendsto (fun t : ℝ ↦ -((B t)⁻¹ * (t⁻¹ • (B t - B 0)) * M_star⁻¹))
        (𝓝[≠] 0) (𝓝 (-(M_star⁻¹ * (I_a - M_star) * M_star⁻¹))) := by
      have h1 : Tendsto (fun t : ℝ ↦ (B t)⁻¹) (𝓝[≠] 0) (𝓝 M_star⁻¹) := by
        have h2 : ContinuousAt (fun t : ℝ ↦ (B t)⁻¹) 0 := hinv_contAt
        rw [ContinuousAt, hB0] at h2; exact h2.mono_left nhdsWithin_le_nhds
      exact ((h1.mul hslope_B).mul tendsto_const_nhds).neg
    refine hprod_lim.congr' ?_
    have hopen_det : {t : ℝ | (B t).det ≠ 0} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_ne.preimage (continuous_id.matrix_det.comp hB_cont)).mem_nhds <| by
        change (B 0).det ≠ 0; rw [hB0]; exact hM_pd.det_pos.ne'
    filter_upwards [nhdsWithin_le_nhds hopen_det, self_mem_nhdsWithin] with t ht_det _
    have hBt_unit : IsUnit (B t).det := isUnit_iff_ne_zero.mpr ht_det
    have hid : (B t)⁻¹ - M_star⁻¹ = -((B t)⁻¹ * (B t - M_star) * M_star⁻¹) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hBt_unit, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one, neg_sub]
    simp only [slope_def_module, sub_zero, hB0, hid, Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  have htr_deriv : HasDerivAt (fun t : ℝ ↦ (weightSqDiag d_I d_N δ * (B t)⁻¹).trace)
      ((weightSqDiag d_I d_N δ * (-(M_star⁻¹ * (I_a - M_star) * M_star⁻¹))).trace) 0 :=
    (weightedAOptAmbientDerivCLM d_I d_N δ).hasFDerivAt.comp_hasDerivAt 0 hB_inv_deriv
  have htr_val : (weightSqDiag d_I d_N δ * (-(M_star⁻¹ * (I_a - M_star) * M_star⁻¹))).trace =
      weightedAOptCriterion δ M_star⁻¹ -
        (weightSqDiag d_I d_N δ * (M_star⁻¹ * I_a * M_star⁻¹)).trace := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.inv_mul_of_invertible, Matrix.one_mul, neg_sub,
      Matrix.mul_sub, Matrix.trace_sub, weightedAOptCriterion_eq_trace_mul δ hM_pd.inv.posSemidef]
  have hlim_right : Tendsto
      (fun t : ℝ ↦ (weightedAOptCriterion δ (B t)⁻¹ - weightedAOptCriterion δ M_star⁻¹) / t)
      (𝓝[>] 0)
      (𝓝 (weightedAOptCriterion δ M_star⁻¹ -
        (weightSqDiag d_I d_N δ * (M_star⁻¹ * I_a * M_star⁻¹)).trace)) := by
    have h1 := ((hasDerivAt_iff_tendsto_slope.mp htr_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from fun _ ht ↦ ht.ne')))
    rw [htr_val] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [slope_def_field, sub_zero, hB0,
      weightedAOptCriterion_eq_trace_mul δ (hB_pd t ht).inv.posSemidef,
      weightedAOptCriterion_eq_trace_mul δ hM_pd.inv.posSemidef]
  have hge0 : 0 ≤ weightedAOptCriterion δ M_star⁻¹ -
      (weightSqDiag d_I d_N δ * (M_star⁻¹ * I_a * M_star⁻¹)).trace :=
    ge_of_tendsto hlim_right (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      fun t ht ↦ hdiff_nonneg t ht)
  linarith

/-- Expected cumulative Fisher information trace bound at `M_star`: for any adaptive rule `rule`
and horizon `T`,
`tr(W_δ² * (M_star⁻¹ * E_θ[Λ_T(θ)] * M_star⁻¹)) ≤ T * weightedAOptCriterion δ M_star⁻¹`. -/
theorem trace_expectedCumInfo_le_mul_optVal {M d_I d_N : ℕ}
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    {M_star : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ}
    (hM_mem : M_star ∈ convexHull ℝ (Set.range (fun a : Fin M ↦ m2plItemInfo α b a θ)))
    (hM_pd : M_star.PosDef)
    (hM_min : IsMinOn (fun A ↦ weightedAOptCriterion δ A⁻¹)
      {A ∈ convexHull ℝ (Set.range (fun a : Fin M ↦ m2plItemInfo α b a θ)) | A.PosDef} M_star)
    (rule : (k : ℕ) → (Fin k → Bool) → Fin M) (T : ℕ) :
    (weightSqDiag d_I d_N δ * (M_star⁻¹ *
      (∫ y, m2plAdaptiveCumInfo α b rule T θ y ∂(m2plAdaptiveLaw α b rule T θ)) *
      M_star⁻¹)).trace ≤ (T : ℝ) * weightedAOptCriterion δ M_star⁻¹ := by
  have hkkt := kkt_optimalInfoMatrix_trace_le α b δ θ hM_mem hM_pd hM_min
  rw [integral_m2plAdaptiveLaw]
  simp only [m2plAdaptiveCumInfo_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  calc ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y *
        ∑ s : Fin T, (weightSqDiag d_I d_N δ *
          (M_star⁻¹ * m2plItemInfo α b (adaptiveItem rule s y) θ * M_star⁻¹)).trace
      ≤ ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y *
          ∑ _s : Fin T, weightedAOptCriterion δ M_star⁻¹ :=
        Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hkkt _)
            (m2plAdaptiveProb_nonneg α b rule T θ y)
    _ = (T : ℝ) * weightedAOptCriterion δ M_star⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.sum_mul, sum_m2plAdaptiveProb_eq_one, one_mul]

end KKTOptimalTrace

/-! ### 2. Adaptive Cramér–Rao Bound and First-Order Unbiased Asymptotics -/

section AdaptiveCramerRao

/-- Coordinate linear representation matrix of a continuous linear operator on
`EuclideanSpace ℝ ι`. -/
def euclideanCLMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' ((EuclideanSpace.equiv ι ℝ).toLinearEquiv.conj D.toLinearMap)

theorem euclideanCLMMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    euclideanCLMMatrix D =
      LinearMap.toMatrix' ((EuclideanSpace.equiv ι ℝ).toLinearEquiv.conj D.toLinearMap) := rfl

@[simp, grind =]
theorem euclideanCLMMatrix_id {ι : Type*} [Fintype ι] [DecidableEq ι] :
    euclideanCLMMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) = 1 := by
  ext i j
  simp [euclideanCLMMatrix_def, LinearMap.toMatrix'_apply, LinearEquiv.conj_apply,
    Matrix.one_apply, Pi.single_apply]

theorem euclideanCLMMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) :
    euclideanCLMMatrix D *ᵥ v.ofLp = (D v).ofLp := by
  rw [euclideanCLMMatrix_def, LinearMap.toMatrix'_mulVec]; rfl

theorem continuous_euclideanCLMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (euclideanCLMMatrix (ι := ι)) := by
  refine continuous_matrix fun i j ↦ ?_
  have heq : (fun D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι ↦ euclideanCLMMatrix D i j) =
      fun D ↦ (D (WithLp.toLp 2 (Pi.single j (1 : ℝ)))) i := by
    ext D; simp [euclideanCLMMatrix_def, LinearMap.toMatrix'_apply, LinearEquiv.conj_apply]
  rw [heq]
  exact (PiLp.continuous_apply 2 _ i).comp
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι)
      (WithLp.toLp 2 (Pi.single j (1 : ℝ))) :
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℝ ι).continuous)

/-- On any finite trajectory space `Fin T → Bool`, `WMSE_δ(θ_hat)` equals the expectation of the
weighted quadratic form `⟪θ_hat y - θ_star, W_δ² (θ_hat y - θ_star)⟫_ℝ`. -/
theorem m2plWMSE_eq_integral_inner_weightSqDiag {T d_I d_N : ℕ} {P : Measure (Fin T → Bool)}
    [IsProbabilityMeasure P] (δ : ℝ)
    (θ_hat : (Fin T → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    m2plWMSE P δ θ_hat θ_star =
      ∫ y, ⟪θ_hat y - θ_star,
        (weightSqDiag d_I d_N δ).toEuclideanLin (θ_hat y - θ_star)⟫_ℝ ∂P := by
  rw [m2plWMSE_def, m2plMSEI_def, m2plMSEN_def, ← integral_const_mul,
    ← integral_add Integrable.of_finite (Integrable.of_finite.const_mul δ)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  exact norm_sq_add_smul_parts_eq_inner_weightSqDiag δ (θ_hat y - θ_star)

private lemma inner_weightSqDiag_eq_sum {d_I d_N : ℕ} (δ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    ⟪v, (weightSqDiag d_I d_N δ).toEuclideanLin v⟫_ℝ =
      ∑ i : Fin d_I ⊕ Fin d_N, (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ δ) i) * (v i) ^ 2 := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  simp only [weightSqDiag_def, Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma m2plWMSE_bias_variance_decomp {T d_I d_N : ℕ}
    {P : Measure (Fin T → Bool)} [IsProbabilityMeasure P] (δ : ℝ)
    (θ_hat : (Fin T → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    let m : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) := ∫ y, θ_hat y ∂P
    m2plWMSE P δ θ_hat θ_star =
      (∑ i : Fin d_I ⊕ Fin d_N,
        (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ δ) i) * ∫ y, (θ_hat y i - m i) ^ 2 ∂P) +
      ⟪m - θ_star, (weightSqDiag d_I d_N δ).toEuclideanLin (m - θ_star)⟫_ℝ := by
  intro m
  have hm_coord : ∀ i, m i = ∫ y, θ_hat y i ∂P := fun i ↦ by
    have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i)
      (Integrable.of_finite : Integrable θ_hat P)
    simpa [m] using h.symm
  have hcoord : ∀ i, ∫ y, (θ_hat y i - θ_star i) ^ 2 ∂P =
      (∫ y, (θ_hat y i - m i) ^ 2 ∂P) + (m i - θ_star i) ^ 2 := fun i ↦ by
    have hexp : (fun y ↦ (θ_hat y i - θ_star i) ^ 2) =
        fun y ↦ ((θ_hat y i - m i) ^ 2 + 2 * (m i - θ_star i) * (θ_hat y i - m i)) +
          (m i - θ_star i) ^ 2 := by ext y; ring
    have hzero : ∫ y, (θ_hat y i - m i) ∂P = 0 := by
      rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
        one_smul, hm_coord i, sub_self]
    rw [hexp, integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, hzero, mul_zero,
      add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [m2plWMSE_eq_integral_inner_weightSqDiag]
  simp_rw [inner_weightSqDiag_eq_sum, PiLp.sub_apply]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_const_mul, hcoord, mul_add, Finset.sum_add_distrib]

/-- **Adaptive Finite-Sample Cramér–Rao Bound (`wmse_ge_weightedAOpt_cramerRao`)**:
Under `m2plAdaptiveLaw α b rule T θ_star`, for any estimator `θ_hat` on `Fin T → Bool`, if
`E_{θ_star}[Λ_T(θ_star)]` is positive definite and `0 ≤ δ`, then with `m(θ) = E_θ[θ_hat]` and
`D = euclideanCLMMatrix (fderiv ℝ m θ_star)`,
`tr(W_δ² * (D * (E_{θ_star}[Λ_T(θ_star)])⁻¹ * Dᵀ)) + ‖m(θ_star) - θ_star‖_{W_δ}² ≤ WMSE_δ`. -/
theorem wmse_ge_weightedAOpt_cramerRao {J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ)
    (rule : (k : ℕ) → (Fin k → Bool) → J) (T : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (θ_hat : (Fin T → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (hpd : (∫ y, m2plAdaptiveCumInfo α b rule T θ_star y
      ∂(m2plAdaptiveLaw α b rule T θ_star)).PosDef) :
    let μ := m2plAdaptiveLaw α b rule T θ_star
    let m : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) :=
      fun θ ↦ ∫ y, θ_hat y ∂(m2plAdaptiveLaw α b rule T θ)
    let D := euclideanCLMMatrix (fderiv ℝ m θ_star)
    let J_mat := ∫ y, m2plAdaptiveCumInfo α b rule T θ_star y ∂μ
    (weightSqDiag d_I d_N δ * (D * J_mat⁻¹ * Dᵀ)).trace +
      ⟪m θ_star - θ_star, (weightSqDiag d_I d_N δ).toEuclideanLin (m θ_star - θ_star)⟫_ℝ ≤
      m2plWMSE μ δ θ_hat θ_star := by
  intro μ m D J_mat
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_m2plAdaptiveLaw α b rule T θ_star
  let ι := Fin d_I ⊕ Fin d_N
  let S_op : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ :=
    ∑ i : ι, (ContinuousLinearMap.proj (R := ℝ) i).smulRight
      ((MemLp.of_discrete (p := 2) (μ := μ)
        (f := fun y ↦ m2plAdaptiveScore α b rule T θ_star y i)).toLp _)
  have hS_ae : ∀ v : ι → ℝ, ∀ᵐ y ∂μ,
      (S_op v) y = ⟪m2plAdaptiveScore α b rule T θ_star y, WithLp.toLp 2 v⟫_ℝ := fun v ↦ by
    have hbasis : ∀ i : ι, ∀ᵐ y ∂μ,
        (((MemLp.of_discrete (p := 2) (μ := μ)
          (f := fun y ↦ m2plAdaptiveScore α b rule T θ_star y i)).toLp _) : _ → ℝ) y =
          m2plAdaptiveScore α b rule T θ_star y i :=
      fun i ↦ (MemLp.of_discrete (p := 2) (μ := μ)
        (f := fun y ↦ m2plAdaptiveScore α b rule T θ_star y i)).coeFn_toLp
    have hsum_ae : ∀ s : Finset ι, ∀ᵐ y ∂μ,
        (∑ i ∈ s, v i • (MemLp.of_discrete (p := 2) (μ := μ)
          (f := fun y ↦ m2plAdaptiveScore α b rule T θ_star y i)).toLp _) y =
          ∑ i ∈ s, v i * m2plAdaptiveScore α b rule T θ_star y i := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with y hy; simp
      | insert a s ha ih =>
        set ga := (MemLp.of_discrete (p := 2) (μ := μ)
          (f := fun y ↦ m2plAdaptiveScore α b rule T θ_star y a)).toLp _
        set gs := ∑ i ∈ s, v i • (MemLp.of_discrete (p := 2) (μ := μ)
          (f := fun y ↦ m2plAdaptiveScore α b rule T θ_star y i)).toLp _
        filter_upwards [Lp.coeFn_add (v a • ga) gs, Lp.coeFn_smul (v a) ga, hbasis a, ih]
          with y hadd hsmul hga hs
        simp only [Finset.sum_insert ha]
        change (v a • ga + gs) y = _
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hga, hs]
    have hSop_eq : S_op v = ∑ i : ι, v i • (MemLp.of_discrete (p := 2) (μ := μ)
        (f := fun y ↦ m2plAdaptiveScore α b rule T θ_star y i)).toLp _ := by simp [S_op]
    rw [hSop_eq]
    filter_upwards [hsum_ae Finset.univ] with y hy
    rw [hy, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hfisher_eq : InformationTheory.fisherMatrix S_op = J_mat := by
    have hcov_id : J_mat = ∫ y, Matrix.vecMulVec (m2plAdaptiveScore α b rule T θ_star y).ofLp
        (m2plAdaptiveScore α b rule T θ_star y).ofLp ∂μ :=
      (integral_vecMulVec_m2plAdaptiveScore_eq α b rule T θ_star).symm
    rw [hcov_id]
    ext i j
    rw [InformationTheory.fisherMatrix_apply_eq_integral]
    have hint_ij : (∫ y, Matrix.vecMulVec (m2plAdaptiveScore α b rule T θ_star y).ofLp
        (m2plAdaptiveScore α b rule T θ_star y).ofLp ∂μ) i j =
        ∫ y, m2plAdaptiveScore α b rule T θ_star y i *
          m2plAdaptiveScore α b rule T θ_star y j ∂μ := by
      rw [integral_m2plAdaptiveLaw, integral_m2plAdaptiveLaw]
      simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [hint_ij]
    refine integral_congr_ae ?_
    filter_upwards [hS_ae (Pi.single i 1), hS_ae (Pi.single j 1)] with y hyi hyj
    rw [hyi, hyj]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hfisher_pd : (InformationTheory.fisherMatrix S_op).PosDef := hfisher_eq ▸ hpd
  let T_coord : (Fin T → Bool) → (ι → ℝ) := fun y i ↦ θ_hat y i
  have hm_coord : ∀ a : ι, ∫ y, T_coord y a ∂μ = (m θ_star) a := fun a ↦ by
    have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj a)
      (Integrable.of_finite : Integrable θ_hat μ)
    simpa [T_coord, m] using h
  have hcov : ∀ v w : ι → ℝ,
      w ⬝ᵥ (D *ᵥ v) = ∫ y, (w ⬝ᵥ (T_coord y - fun a ↦ ∫ u, T_coord u a ∂μ)) * (S_op v) y ∂μ := by
    intro v w
    let vL : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    let wL : EuclideanSpace ℝ ι := WithLp.toLp 2 w
    have hlhs : w ⬝ᵥ (D *ᵥ v) = ⟪wL, fderiv ℝ m θ_star vL⟫_ℝ := by
      have hmul := euclideanCLMMatrix_mulVec (fderiv ℝ m θ_star) vL
      change w ⬝ᵥ (D *ᵥ vL.ofLp) = _
      rw [hmul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hlhs, mean_m2plAdaptiveEstimator_fderiv_apply α b rule T θ_star θ_hat vL]
    have h_inner_int := (innerSL ℝ wL).integral_comp_comm
      (Integrable.of_finite : Integrable (fun y ↦ ⟪m2plAdaptiveScore α b rule T θ_star y, vL⟫_ℝ •
        (θ_hat y - m θ_star)) μ)
    have hcomm : ⟪wL, ∫ y, ⟪m2plAdaptiveScore α b rule T θ_star y, vL⟫_ℝ •
          (θ_hat y - m θ_star) ∂μ⟫_ℝ =
        ∫ y, ⟪wL, ⟪m2plAdaptiveScore α b rule T θ_star y, vL⟫_ℝ •
          (θ_hat y - m θ_star)⟫_ℝ ∂μ := h_inner_int.symm
    rw [hcomm]
    refine integral_congr_ae ?_
    filter_upwards [hS_ae v] with y hy
    simp only [real_inner_smul_right, hy]
    have hdot : ⟪wL, θ_hat y - m θ_star⟫_ℝ = w ⬝ᵥ (T_coord y - fun a ↦ ∫ u, T_coord u a ∂μ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [wL, T_coord, hm_coord a]
    rw [hdot, mul_comm]
  have hcr := InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral hfisher_pd
    (T := T_coord) (fun _ ↦ MemLp.of_discrete) hcov
  rw [hfisher_eq] at hcr
  have hcoord_le : ∀ i : ι,
      (D * J_mat⁻¹ * Dᵀ) i i ≤ ∫ y, (θ_hat y i - m θ_star i) ^ 2 ∂μ := fun i ↦ by
    have hi := hcr (Pi.single i 1)
    have hl : (Pi.single i (1 : ℝ)) ⬝ᵥ ((D * J_mat⁻¹ * Dᵀ) *ᵥ Pi.single i 1) =
        (D * J_mat⁻¹ * Dᵀ) i i := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hr : ∫ y, (Pi.single i (1 : ℝ) ⬝ᵥ (T_coord y - fun a ↦ ∫ u, T_coord u a ∂μ)) ^ 2 ∂μ =
        ∫ y, (θ_hat y i - m θ_star i) ^ 2 ∂μ :=
      integral_congr_ae (ae_of_all _ fun y ↦ by simp [T_coord, hm_coord i])
    linarith
  rw [m2plWMSE_bias_variance_decomp δ θ_hat θ_star]
  have htr : (weightSqDiag d_I d_N δ * (D * J_mat⁻¹ * Dᵀ)).trace =
      ∑ i : ι, (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ δ) i) * (D * J_mat⁻¹ * Dᵀ) i i := by
    rw [weightSqDiag_def, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diagonal_mul]
  rw [htr]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord_le i) ?_) le_rfl
  cases i <;> simp [hδ0]

/-- Expected cumulative Fisher information expressed as `T` times a simplex mixture of item Fisher
information matrices. -/
theorem expected_m2plAdaptiveCumInfo_mem_smul_convexHull {M : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (α : Fin M → EuclideanSpace ℝ ι) (b : Fin M → ℝ)
    (rule : (k : ℕ) → (Fin k → Bool) → Fin M) {T : ℕ} (hT : 0 < T)
    (θ : EuclideanSpace ℝ ι) :
    ((T : ℝ)⁻¹ • ∫ y, m2plAdaptiveCumInfo α b rule T θ y ∂(m2plAdaptiveLaw α b rule T θ)) ∈
      convexHull ℝ (Set.range (fun a : Fin M ↦ m2plItemInfo α b a θ)) := by
  let π : Fin M → ℝ := fun a ↦ (T : ℝ)⁻¹ *
    ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ y *
      ∑ s : Fin T, if adaptiveItem rule s y = a then (1 : ℝ) else 0
  have hπ0 : ∀ a, 0 ≤ π a := fun a ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg (m2plAdaptiveProb_nonneg α b rule T θ y)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
  have hπ1 : ∑ a : Fin M, π a = 1 := by
    simp_rw [π, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ y : Fin T → Bool,
        ∑ a : Fin M, m2plAdaptiveProb α b rule T θ y *
          (∑ s : Fin T, if adaptiveItem rule s y = a then (1 : ℝ) else 0) =
        m2plAdaptiveProb α b rule T θ y * (T : ℝ) := fun y ↦ by
      rw [← Finset.mul_sum, Finset.sum_comm]; simp [Finset.sum_ite_eq]
    simp_rw [hinner, ← Finset.sum_mul, sum_m2plAdaptiveProb_eq_one, one_mul]
    exact inv_mul_cancel₀ (Nat.cast_pos.mpr hT).ne'
  have heq : (T : ℝ)⁻¹ • ∫ y, m2plAdaptiveCumInfo α b rule T θ y ∂(m2plAdaptiveLaw α b rule T θ) =
      ∑ a : Fin M, π a • m2plItemInfo α b a θ := by
    rw [integral_m2plAdaptiveLaw, Finset.smul_sum]
    simp_rw [m2plAdaptiveCumInfo_def, smul_smul]
    have hitem : ∀ y : Fin T → Bool,
        ∑ s : Fin T, m2plItemInfo α b (adaptiveItem rule s y) θ =
          ∑ a : Fin M, (∑ s : Fin T, if adaptiveItem rule s y = a then (1 : ℝ) else 0) •
            m2plItemInfo α b a θ := fun y ↦ by
      simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [ite_smul, Finset.sum_ite_eq]
    simp_rw [hitem, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [π, smul_smul, Finset.mul_sum, mul_assoc, ← Finset.sum_smul]
  rw [heq]
  exact (convex_convexHull ℝ _).sum_mem (fun a _ ↦ hπ0 a) hπ1
    fun a _ ↦ subset_convexHull ℝ _ ⟨a, rfl⟩

/-- Mixture lower bound: whenever `E_θ[Λ_T(θ)]` is positive definite (`0 < T`),
`T⁻¹ * m2plSimplexOptVal α b δ θ ≤ weightedAOptCriterion δ (E_θ[Λ_T(θ)])⁻¹`. -/
theorem weightedAOpt_inv_expectedCumInfo_ge_optVal {M d_I d_N : ℕ} [Nonempty (Fin d_I ⊕ Fin d_N)]
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    (rule : (k : ℕ) → (Fin k → Bool) → Fin M) {T : ℕ} (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (hspan : (∑ a : Fin M, m2plItemInfo α b a θ).PosDef)
    (hpd : (∫ y, m2plAdaptiveCumInfo α b rule T θ y
      ∂(m2plAdaptiveLaw α b rule T θ)).PosDef) :
    (T : ℝ)⁻¹ * m2plSimplexOptVal α b δ θ ≤
      weightedAOptCriterion δ
        (∫ y, m2plAdaptiveCumInfo α b rule T θ y ∂(m2plAdaptiveLaw α b rule T θ))⁻¹ := by
  set J_mat := ∫ y, m2plAdaptiveCumInfo α b rule T θ y ∂(m2plAdaptiveLaw α b rule T θ)
  set A := (T : ℝ)⁻¹ • J_mat
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hA_pd : A.PosDef := hpd.smul (inv_pos.mpr hT_pos)
  have hopt_le := m2plSimplexOptVal_le_of_posDef hδ0 hδ1 hspan
    (expected_m2plAdaptiveCumInfo_mem_smul_convexHull α b rule hT θ) hA_pd
  have hinv_A : J_mat⁻¹ = (T : ℝ)⁻¹ • A⁻¹ := by
    let _ : Invertible J_mat := hpd.isUnit.invertible
    let _ : Invertible A := hA_pd.isUnit.invertible
    refine Matrix.inv_eq_right_inv ?_
    have hJA : J_mat = (T : ℝ) • A := by simp [A, smul_smul, mul_inv_cancel₀ hT_pos.ne']
    conv_lhs => lhs; rw [hJA]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hT_pos.ne', one_smul,
      Matrix.mul_inv_of_invertible]
  rw [hinv_A,
    weightedAOptCriterion_eq_trace_mul δ (hA_pd.inv.posSemidef.smul (inv_nonneg.mpr hT_pos.le)),
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    ← weightedAOptCriterion_eq_trace_mul δ hA_pd.inv.posSemidef]
  exact mul_le_mul_of_nonneg_left hopt_le (inv_nonneg.mpr hT_pos.le)

/-- **Cauchy–Schwarz + KKT trace lower bound** (valid even when `E_θ[Λ_T(θ)]` is singular):
for any positive-definite reference matrix `M_star` and any estimator `θ_hat` on `Fin T → Bool`,
`(tr(W_δ² * D * M_star⁻¹))² ≤ WMSE_δ(θ_hat) * tr(W_δ² * M_star⁻¹ * E_θ[Λ_T(θ)] * M_star⁻¹)`. -/
theorem sq_trace_deriv_le_wmse_mul_trace_expectedCumInfo {J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ)
    (rule : (k : ℕ) → (Fin k → Bool) → J) (T : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    {M_star : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ} (hM_pd : M_star.PosDef)
    (θ_hat : (Fin T → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    let μ := m2plAdaptiveLaw α b rule T θ_star
    let m : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) :=
      fun θ ↦ ∫ y, θ_hat y ∂(m2plAdaptiveLaw α b rule T θ)
    let D := euclideanCLMMatrix (fderiv ℝ m θ_star)
    let J_mat := ∫ y, m2plAdaptiveCumInfo α b rule T θ_star y ∂μ
    ((weightSqDiag d_I d_N δ * D * M_star⁻¹).trace) ^ 2 ≤
      m2plWMSE μ δ θ_hat θ_star *
        (weightSqDiag d_I d_N δ * (M_star⁻¹ * J_mat * M_star⁻¹)).trace := by
  intro μ m D J_mat
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_m2plAdaptiveLaw α b rule T θ_star
  let ι := Fin d_I ⊕ Fin d_N
  let W : Matrix ι ι ℝ := weightDiag d_I d_N δ
  let W2 : Matrix ι ι ℝ := weightSqDiag d_I d_N δ
  have hW_mul : W * W = W2 := weightDiag_mul_weightDiag hδ0
  have hW_symm : Wᵀ = W := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (weightDiag_isHermitian d_I d_N δ).eq
  have hMinv_symm : (M_star⁻¹)ᵀ = M_star⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM_pd.inv.isHermitian.eq
  let X : (Fin T → Bool) → EuclideanSpace ℝ ι :=
    fun y ↦ W.toEuclideanLin (θ_hat y - θ_star)
  let Z : (Fin T → Bool) → EuclideanSpace ℝ ι :=
    fun y ↦ (W * M_star⁻¹).toEuclideanLin (m2plAdaptiveScore α b rule T θ_star y)
  have hX_sq : ∫ y, ‖X y‖ ^ 2 ∂μ = m2plWMSE μ δ θ_hat θ_star := by
    rw [m2plWMSE_eq_integral_inner_weightSqDiag]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hsym : W.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (weightDiag_isHermitian d_I d_N δ)
    change ‖W.toEuclideanLin (θ_hat y - θ_star)‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq,
      hsym (θ_hat y - θ_star) (W.toEuclideanLin (θ_hat y - θ_star))]
    have hcomp : W.toEuclideanLin (W.toEuclideanLin (θ_hat y - θ_star)) =
        W2.toEuclideanLin (θ_hat y - θ_star) := by
      ext i
      change (W *ᵥ (W *ᵥ (θ_hat y - θ_star).ofLp)) i = (W2 *ᵥ (θ_hat y - θ_star).ofLp) i
      rw [Matrix.mulVec_mulVec, hW_mul]
    rw [hcomp]
  have hZ_sq : ∫ y, ‖Z y‖ ^ 2 ∂μ = (W2 * (M_star⁻¹ * J_mat * M_star⁻¹)).trace := by
    have hpt : ∀ y, ‖Z y‖ ^ 2 = (W2 * (M_star⁻¹ *
        Matrix.vecMulVec (m2plAdaptiveScore α b rule T θ_star y).ofLp
          (m2plAdaptiveScore α b rule T θ_star y).ofLp * M_star⁻¹)).trace := fun y ↦ by
      set s := (m2plAdaptiveScore α b rule T θ_star y).ofLp
      have hZ_of : (Z y).ofLp = (W * M_star⁻¹) *ᵥ s := rfl
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        hZ_of, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
        hMinv_symm, hW_symm, dotProduct_comm, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_assoc M_star⁻¹ W W, hW_mul]
      calc s ⬝ᵥ ((M_star⁻¹ * W2 * M_star⁻¹) *ᵥ s)
          = ((M_star⁻¹ * W2 * M_star⁻¹) * Matrix.vecMulVec s s).trace := by
            rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
        _ = (W2 * (M_star⁻¹ * Matrix.vecMulVec s s * M_star⁻¹)).trace := by
            rw [show M_star⁻¹ * W2 * M_star⁻¹ * Matrix.vecMulVec s s =
                M_star⁻¹ * (W2 * (M_star⁻¹ * Matrix.vecMulVec s s)) by simp [Matrix.mul_assoc],
              Matrix.trace_mul_comm]
            simp [Matrix.mul_assoc]
    rw [integral_m2plAdaptiveLaw]
    simp_rw [smul_eq_mul, hpt]
    have hsum_eq : ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ_star y •
        Matrix.vecMulVec (m2plAdaptiveScore α b rule T θ_star y).ofLp
          (m2plAdaptiveScore α b rule T θ_star y).ofLp = J_mat := by
      rw [← integral_m2plAdaptiveLaw, integral_vecMulVec_m2plAdaptiveScore_eq]
    rw [← hsum_eq]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have hcross : ∫ y, ⟪X y, Z y⟫_ℝ ∂μ = (W2 * D * M_star⁻¹).trace := by
    have hpt : ∀ y, ⟪X y, Z y⟫_ℝ =
        ∑ i : ι, (W *ᵥ (θ_hat y - θ_star).ofLp) i *
          ((W * M_star⁻¹) *ᵥ (m2plAdaptiveScore α b rule T θ_star y).ofLp) i := fun y ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]; rfl
    simp_rw [hpt]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hterm : ∀ i : ι,
        ∫ y, (W *ᵥ (θ_hat y - θ_star).ofLp) i *
          ((W * M_star⁻¹) *ᵥ (m2plAdaptiveScore α b rule T θ_star y).ofLp) i ∂μ =
        (W2 * D * M_star⁻¹) i i := fun i ↦ by
      let u_i : EuclideanSpace ℝ ι := WithLp.toLp 2 (W *ᵥ Pi.single i 1)
      let v_i : EuclideanSpace ℝ ι := WithLp.toLp 2 (M_star⁻¹ *ᵥ (W *ᵥ Pi.single i 1))
      have hscore_i : ∀ y, ((W * M_star⁻¹) *ᵥ (m2plAdaptiveScore α b rule T θ_star y).ofLp) i =
          ⟪m2plAdaptiveScore α b rule T θ_star y, v_i⟫_ℝ := fun y ↦ by
        have h1 : ((W * M_star⁻¹) *ᵥ (m2plAdaptiveScore α b rule T θ_star y).ofLp) i =
            Pi.single i (1 : ℝ) ⬝ᵥ
              ((W * M_star⁻¹) *ᵥ (m2plAdaptiveScore α b rule T θ_star y).ofLp) := by
          simp [dotProduct, Pi.single_apply]
        rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
          hMinv_symm, hW_symm, ← Matrix.mulVec_mulVec,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      have hhat_i : ∀ y, (W *ᵥ (θ_hat y - θ_star).ofLp) i = ⟪u_i, θ_hat y - θ_star⟫_ℝ := fun y ↦ by
        have h1 : (W *ᵥ (θ_hat y - θ_star).ofLp) i =
            Pi.single i (1 : ℝ) ⬝ᵥ (W *ᵥ (θ_hat y - θ_star).ofLp) := by
          simp [dotProduct, Pi.single_apply]
        rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW_symm,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      simp_rw [hscore_i, hhat_i]
      have hshift0 : ∫ y, ⟪u_i, m θ_star - θ_star⟫_ℝ *
          ⟪m2plAdaptiveScore α b rule T θ_star y, v_i⟫_ℝ ∂μ = 0 := by
        rw [integral_const_mul]
        have hsc := (innerSL ℝ v_i).integral_comp_comm
          (Integrable.of_finite : Integrable (m2plAdaptiveScore α b rule T θ_star) μ)
        have hsc0 : ∫ y, ⟪m2plAdaptiveScore α b rule T θ_star y, v_i⟫_ℝ ∂μ = 0 := by
          have : (fun y ↦ ⟪m2plAdaptiveScore α b rule T θ_star y, v_i⟫_ℝ) =
              fun y ↦ ⟪v_i, m2plAdaptiveScore α b rule T θ_star y⟫_ℝ :=
            funext fun y ↦ real_inner_comm _ _
          rw [this]
          have h1 : ∫ y, ⟪v_i, m2plAdaptiveScore α b rule T θ_star y⟫_ℝ ∂μ =
              ⟪v_i, ∫ y, m2plAdaptiveScore α b rule T θ_star y ∂μ⟫_ℝ := hsc
          rw [h1, integral_m2plAdaptiveScore_eq_zero, inner_zero_right]
        rw [hsc0, mul_zero]
      have hsplit : (fun y ↦ ⟪u_i, θ_hat y - θ_star⟫_ℝ *
            ⟪m2plAdaptiveScore α b rule T θ_star y, v_i⟫_ℝ) =
          fun y ↦ ⟪u_i, θ_hat y - m θ_star⟫_ℝ * ⟪m2plAdaptiveScore α b rule T θ_star y, v_i⟫_ℝ +
            ⟪u_i, m θ_star - θ_star⟫_ℝ * ⟪m2plAdaptiveScore α b rule T θ_star y, v_i⟫_ℝ := by
        ext y
        have hsub : θ_hat y - θ_star = (θ_hat y - m θ_star) + (m θ_star - θ_star) := by abel
        rw [hsub, inner_add_right, add_mul]
      rw [hsplit, integral_add Integrable.of_finite Integrable.of_finite, hshift0, add_zero]
      have hcomm := (innerSL ℝ u_i).integral_comp_comm
        (Integrable.of_finite : Integrable (fun y ↦
          ⟪m2plAdaptiveScore α b rule T θ_star y, v_i⟫_ℝ • (θ_hat y - m θ_star)) μ)
      have hder := mean_m2plAdaptiveEstimator_fderiv_apply α b rule T θ_star θ_hat v_i
      have heq_int : ∫ y, ⟪u_i, θ_hat y - m θ_star⟫_ℝ *
            ⟪m2plAdaptiveScore α b rule T θ_star y, v_i⟫_ℝ ∂μ =
          ⟪u_i, fderiv ℝ m θ_star v_i⟫_ℝ := by
        rw [hder]
        have h1 : ⟪u_i, ∫ y, ⟪m2plAdaptiveScore α b rule T θ_star y, v_i⟫_ℝ •
              (θ_hat y - m θ_star) ∂μ⟫_ℝ =
            ∫ y, ⟪u_i, ⟪m2plAdaptiveScore α b rule T θ_star y, v_i⟫_ℝ •
              (θ_hat y - m θ_star)⟫_ℝ ∂μ := hcomm.symm
        rw [h1]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [real_inner_smul_right, mul_comm]
      rw [heq_int, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        ← euclideanCLMMatrix_mulVec (fderiv ℝ m θ_star) v_i]
      have hquad : (D *ᵥ (M_star⁻¹ *ᵥ (W *ᵥ Pi.single i 1))) ⬝ᵥ (W *ᵥ Pi.single i 1) =
          (W * D * M_star⁻¹ * W) i i := by
        calc (D *ᵥ (M_star⁻¹ *ᵥ (W *ᵥ Pi.single i (1 : ℝ)))) ⬝ᵥ (W *ᵥ Pi.single i 1)
            = (W *ᵥ Pi.single i 1) ⬝ᵥ (D *ᵥ (M_star⁻¹ *ᵥ (W *ᵥ Pi.single i 1))) :=
              dotProduct_comm _ _
          _ = Pi.single i 1 ⬝ᵥ (W *ᵥ (D *ᵥ (M_star⁻¹ *ᵥ (W *ᵥ Pi.single i 1)))) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW_symm,
                dotProduct_comm]
          _ = Pi.single i 1 ⬝ᵥ ((W * D * M_star⁻¹ * W) *ᵥ Pi.single i 1) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (W * D * M_star⁻¹ * W) i i := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hdiag_eq : (W * D * M_star⁻¹ * W) i i = (W2 * D * M_star⁻¹) i i := by
        have h1 : (W * (D * M_star⁻¹) * W) i i =
            (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ Real.sqrt δ) i) *
              (D * M_star⁻¹) i i * (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ Real.sqrt δ) i) := by
          simp [W, weightDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
        have h2 : (W2 * (D * M_star⁻¹)) i i =
            (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ δ) i) * (D * M_star⁻¹) i i := by
          simp [W2, weightSqDiag_def, Matrix.diagonal_mul]
        rw [Matrix.mul_assoc W D M_star⁻¹, Matrix.mul_assoc W2 D M_star⁻¹, h1, h2]
        cases i
        · simp
        · simp only [Sum.elim_inr]
          calc Real.sqrt δ * (D * M_star⁻¹) _ _ * Real.sqrt δ
              = (Real.sqrt δ * Real.sqrt δ) * (D * M_star⁻¹) _ _ := by ring
            _ = δ * (D * M_star⁻¹) _ _ := by rw [Real.mul_self_sqrt hδ0]
      exact hquad.trans hdiag_eq
    simp_rw [hterm]; rfl
  rw [← hcross, ← hX_sq, ← hZ_sq, integral_m2plAdaptiveLaw, integral_m2plAdaptiveLaw,
    integral_m2plAdaptiveLaw]
  simp_rw [smul_eq_mul]
  have hcs1 : (∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ_star y * ⟪X y, Z y⟫_ℝ) ^ 2 ≤
      (∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ_star y * (‖X y‖ * ‖Z y‖)) ^ 2 := by
    have habs : |∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ_star y * ⟪X y, Z y⟫_ℝ| ≤
        ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ_star y * (‖X y‖ * ‖Z y‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (m2plAdaptiveProb_nonneg α b rule T θ_star y)]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (X y) (Z y))
        (m2plAdaptiveProb_nonneg α b rule T θ_star y)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T → Bool))
    (fun y ↦ Real.sqrt (m2plAdaptiveProb α b rule T θ_star y) * ‖X y‖)
    (fun y ↦ Real.sqrt (m2plAdaptiveProb α b rule T θ_star y) * ‖Z y‖)
  have hL : (∑ y : Fin T → Bool,
        (Real.sqrt (m2plAdaptiveProb α b rule T θ_star y) * ‖X y‖) *
          (Real.sqrt (m2plAdaptiveProb α b rule T θ_star y) * ‖Z y‖)) =
      ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ_star y * (‖X y‖ * ‖Z y‖) :=
    Finset.sum_congr rfl fun y _ ↦ by
      have hp := m2plAdaptiveProb_nonneg α b rule T θ_star y
      calc (Real.sqrt (m2plAdaptiveProb α b rule T θ_star y) * ‖X y‖) *
            (Real.sqrt (m2plAdaptiveProb α b rule T θ_star y) * ‖Z y‖)
          = (Real.sqrt (m2plAdaptiveProb α b rule T θ_star y) *
              Real.sqrt (m2plAdaptiveProb α b rule T θ_star y)) * (‖X y‖ * ‖Z y‖) := by ring
        _ = m2plAdaptiveProb α b rule T θ_star y * (‖X y‖ * ‖Z y‖) := by
            rw [Real.mul_self_sqrt hp]
  have hR1 : (∑ y : Fin T → Bool, (Real.sqrt (m2plAdaptiveProb α b rule T θ_star y) * ‖X y‖) ^ 2) =
      ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ_star y * ‖X y‖ ^ 2 :=
    Finset.sum_congr rfl fun y _ ↦ by
      rw [mul_pow, Real.sq_sqrt (m2plAdaptiveProb_nonneg α b rule T θ_star y)]
  have hR2 : (∑ y : Fin T → Bool, (Real.sqrt (m2plAdaptiveProb α b rule T θ_star y) * ‖Z y‖) ^ 2) =
      ∑ y : Fin T → Bool, m2plAdaptiveProb α b rule T θ_star y * ‖Z y‖ ^ 2 :=
    Finset.sum_congr rfl fun y _ ↦ by
      rw [mul_pow, Real.sq_sqrt (m2plAdaptiveProb_nonneg α b rule T θ_star y)]
  rw [hL, hR1, hR2] at hcs2
  exact hcs1.trans hcs2

/-- **Repaired Asymptotic Lower Bound for First-Order Unbiased Estimators
(`liminf_wmse_ge_of_firstOrderUnbiased`)**:
If `T_r → ∞` and `(rule_r, θ_hat_r)` satisfies `fderiv ℝ (fun θ ↦ E_θ[θ_hat_r]) θ_star → id`,
then under Assumption 4 (`span (range α) = ⊤`) and `0 < δ ≤ 1`,
`m2plSimplexOptVal α b δ θ_star ≤ liminf_{r → ∞} (T_r * WMSE_δ(θ_hat_r))`
(with no positive-definiteness restriction on `E[Λ_{T_r}]`). -/
theorem liminf_wmse_ge_of_firstOrderUnbiased {M d_I d_N : ℕ} (hdI : 0 < d_I)
    (α : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : Fin M → ℝ)
    (hspan : Submodule.span ℝ (Set.range α) = ⊤)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    {T : ℕ → ℕ} (hT_lim : Tendsto T atTop atTop)
    (rule : (r : ℕ) → (k : ℕ) → (Fin k → Bool) → Fin M)
    (θ_hat : (r : ℕ) → (Fin (T r) → Bool) → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))
    (hderiv : Tendsto (fun r ↦ fderiv ℝ
      (fun θ ↦ ∫ y, θ_hat r y ∂(m2plAdaptiveLaw α b (rule r) (T r) θ)) θ_star)
      atTop (𝓝 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)))))
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun r ↦ (T r : ℝ) *
      m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ_star) δ (θ_hat r) θ_star)) :
    m2plSimplexOptVal α b δ θ_star ≤
      liminf (fun r ↦ (T r : ℝ) *
        m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ_star) δ (θ_hat r) θ_star) atTop := by
  have _ : Nonempty (Fin d_I ⊕ Fin d_N) := ⟨Sum.inl ⟨0, hdI⟩⟩
  have hsum_pd := sum_m2plItemInfo_posDef_of_span α b hspan θ_star
  obtain ⟨M_star, ⟨hM_mem, hM_pd, hM_min, hM_val, _⟩, _⟩ :=
    m2plSimplexOptVal_isLeast_and_eq_optimal α b hδ0 hδ1 θ_star hsum_pd
  set V_opt := m2plSimplexOptVal α b δ θ_star
  have hV_pos : 0 < V_opt := m2plSimplexOptVal_pos α b hδ0 hδ1 θ_star hsum_pd
  let D : ℕ → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ := fun r ↦
    euclideanCLMMatrix (fderiv ℝ
      (fun θ ↦ ∫ y, θ_hat r y ∂(m2plAdaptiveLaw α b (rule r) (T r) θ)) θ_star)
  let trSeq : ℕ → ℝ := fun r ↦ (weightSqDiag d_I d_N δ * D r * M_star⁻¹).trace
  have hD_lim : Tendsto D atTop (𝓝 1) := by
    simpa only [Function.comp_def, euclideanCLMMatrix_id] using
      continuous_euclideanCLMMatrix.continuousAt.tendsto.comp hderiv
  have htr_lim : Tendsto trSeq atTop (𝓝 V_opt) := by
    have hcont : Continuous (fun X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ ↦
        (weightSqDiag d_I d_N δ * X * M_star⁻¹).trace) := by
      unfold Matrix.trace; fun_prop
    have hval1 : (weightSqDiag d_I d_N δ * (1 : Matrix _ _ ℝ) * M_star⁻¹).trace = V_opt := by
      rw [Matrix.mul_one, ← weightedAOptCriterion_eq_trace_mul δ hM_pd.inv.posSemidef, hM_val]
    have h1 := hcont.continuousAt.tendsto.comp hD_lim
    simpa only [Function.comp_def, trSeq, hval1] using h1
  have hlow_lim : Tendsto (fun r ↦ (trSeq r) ^ 2 / V_opt) atTop (𝓝 V_opt) := by
    have h1 : Tendsto (fun r ↦ (trSeq r) ^ 2 / V_opt) atTop (𝓝 (V_opt ^ 2 / V_opt)) :=
      (htr_lim.pow 2).div_const V_opt
    have h2 : V_opt ^ 2 / V_opt = V_opt := by field_simp [hV_pos.ne']
    rwa [h2] at h1
  have hev_le : ∀ᶠ r in atTop,
      (trSeq r) ^ 2 / V_opt ≤ (T r : ℝ) *
        m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ_star) δ (θ_hat r) θ_star := by
    filter_upwards [hT_lim.eventually_ge_atTop 1] with r hr_T
    have hcs := sq_trace_deriv_le_wmse_mul_trace_expectedCumInfo α b (rule r) (T r) θ_star
      hδ0.le hM_pd (θ_hat r)
    have hkkt := trace_expectedCumInfo_le_mul_optVal α b δ θ_star hM_mem hM_pd hM_min
      (rule r) (T r)
    rw [hM_val] at hkkt
    have hwmse_nn : 0 ≤ m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ_star) δ (θ_hat r) θ_star :=
      m2plWMSE_nonneg _ hδ0.le _ _
    have hmul : (trSeq r) ^ 2 ≤
        m2plWMSE (m2plAdaptiveLaw α b (rule r) (T r) θ_star) δ (θ_hat r) θ_star *
          ((T r : ℝ) * V_opt) :=
      hcs.trans (mul_le_mul_of_nonneg_left hkkt hwmse_nn)
    rw [div_le_iff₀ hV_pos]
    linarith
  exact (le_of_eq hlow_lim.liminf_eq.symm).trans
    (liminf_le_liminf hev_le hlow_lim.isBoundedUnder_ge hcobdd)

end AdaptiveCramerRao

/-! ### 3. Smooth Compactly Supported Cosine-Squared Prior -/

section CosineSquaredPrior

/-- One-dimensional smooth compactly supported cosine-squared density on `[-ε π / 2, ε π / 2]`:
`ρ_ε(x) = (2 / (ε * π)) * cos(x / ε)²` for `|x| ≤ ε π / 2`, and `0` otherwise. -/
def m2plCosinePrior1D (ε x : ℝ) : ℝ :=
  if |x| ≤ ε * Real.pi / 2 then (2 / (ε * Real.pi)) * Real.cos (x / ε) ^ 2 else 0

theorem m2plCosinePrior1D_def (ε x : ℝ) :
    m2plCosinePrior1D ε x =
      if |x| ≤ ε * Real.pi / 2 then (2 / (ε * Real.pi)) * Real.cos (x / ε) ^ 2 else 0 := rfl

theorem m2plCosinePrior1D_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 ≤ m2plCosinePrior1D ε x := by
  rw [m2plCosinePrior1D_def]
  split_ifs
  · exact mul_nonneg (div_nonneg (by norm_num) (mul_nonneg hε.le Real.pi_pos.le)) (sq_nonneg _)
  · exact le_rfl

/-- Derivative of `m2plCosinePrior1D ε`: equals
`-(4 / (ε² π)) * cos(x / ε) * sin(x / ε)` on `[-ε π / 2, ε π / 2]` and `0` outside. -/
def m2plCosinePrior1DDeriv (ε x : ℝ) : ℝ :=
  if |x| ≤ ε * Real.pi / 2 then
    -(4 / (ε ^ 2 * Real.pi)) * Real.cos (x / ε) * Real.sin (x / ε)
  else 0

theorem m2plCosinePrior1DDeriv_def (ε x : ℝ) :
    m2plCosinePrior1DDeriv ε x =
      if |x| ≤ ε * Real.pi / 2 then
        -(4 / (ε ^ 2 * Real.pi)) * Real.cos (x / ε) * Real.sin (x / ε)
      else 0 := rfl

theorem m2plCosinePrior1D_eq_zero_at_boundary {ε : ℝ} (hε : 0 < ε) :
    m2plCosinePrior1D ε (-(ε * Real.pi / 2)) = 0 ∧
      m2plCosinePrior1D ε (ε * Real.pi / 2) = 0 := by
  have hpi : 0 < ε * Real.pi / 2 := by positivity
  have h1 : (ε * Real.pi / 2) / ε = Real.pi / 2 := by field_simp [hε.ne']
  have h2 : (-(ε * Real.pi / 2)) / ε = -(Real.pi / 2) := by field_simp [hε.ne']
  constructor
  · rw [m2plCosinePrior1D_def, abs_neg, abs_of_pos hpi, ite_eq_left_iff.mpr (by simp), h2,
      Real.cos_neg, Real.cos_pi_div_two]; ring
  · rw [m2plCosinePrior1D_def, abs_of_pos hpi, ite_eq_left_iff.mpr (by simp), h1,
      Real.cos_pi_div_two]; ring

theorem hasDerivAt_m2plCosinePrior1D {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (m2plCosinePrior1D ε) (m2plCosinePrior1DDeriv ε x) x := by
  set L : ℝ := ε * Real.pi / 2
  have hL : 0 < L := by positivity
  have hcos_deriv : ∀ t : ℝ, HasDerivAt
      (fun u ↦ (2 / (ε * Real.pi)) * Real.cos (u / ε) ^ 2)
      (-(4 / (ε ^ 2 * Real.pi)) * Real.cos (t / ε) * Real.sin (t / ε)) t := fun t ↦ by
    have hdiv : HasDerivAt (fun u : ℝ ↦ u / ε) (1 / ε) t := (hasDerivAt_id t).div_const ε
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (u / ε)) (-Real.sin (t / ε) * (1 / ε)) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos (t / ε)).comp t hdiv
    have hsq : HasDerivAt (fun u : ℝ ↦ Real.cos (u / ε) ^ 2)
        (2 * Real.cos (t / ε) * (-Real.sin (t / ε) * (1 / ε))) t := by
      have hmul := hcos.fun_mul hcos
      simpa only [sq] using hmul.congr_deriv (by ring)
    refine (hsq.const_mul (2 / (ε * Real.pi))).congr_deriv ?_
    field_simp [hε.ne', Real.pi_pos.ne']; ring
  by_cases hlt : |x| < L
  · have hmem : {u : ℝ | |u| < L} ∈ 𝓝 x :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    have hev : m2plCosinePrior1D ε =ᶠ[𝓝 x] fun u ↦ (2 / (ε * Real.pi)) * Real.cos (u / ε) ^ 2 := by
      filter_upwards [hmem] with u hu
      rw [m2plCosinePrior1D_def, ite_eq_left_iff.mpr (fun h ↦ absurd hu.le h)]
    have hd : m2plCosinePrior1DDeriv ε x =
        -(4 / (ε ^ 2 * Real.pi)) * Real.cos (x / ε) * Real.sin (x / ε) := by
      rw [m2plCosinePrior1DDeriv_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h)]
    rw [hd]
    exact (hcos_deriv x).congr_of_eventuallyEq hev
  · by_cases hgt : L < |x|
    · have hmem : {u : ℝ | L < |u|} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
      have hev : m2plCosinePrior1D ε =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hmem] with u hu
        rw [m2plCosinePrior1D_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hu))]
      have hd : m2plCosinePrior1DDeriv ε x = 0 := by
        rw [m2plCosinePrior1DDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt))]
      rw [hd]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · have habs : |x| = L := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hcos0 : Real.cos (x / ε) = 0 := by
        rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
        · rw [show L / ε = Real.pi / 2 by simp only [L]; field_simp [hε.ne'],
            Real.cos_pi_div_two]
        · rw [show (-L) / ε = -(Real.pi / 2) by simp only [L]; field_simp [hε.ne'],
            Real.cos_neg, Real.cos_pi_div_two]
      have hd0 : m2plCosinePrior1DDeriv ε x = 0 := by
        rw [m2plCosinePrior1DDeriv_def, habs, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hcos0]
        ring
      have hval0 : m2plCosinePrior1D ε x = 0 := by
        rw [m2plCosinePrior1D_def, habs, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hcos0]; ring
      rw [hd0, hasDerivAt_iff_isLittleO]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      have hcos_lip : ∀ u : ℝ, |Real.cos (u / ε)| ≤ |u - x| / ε := fun u ↦ by
        have hlip := Real.abs_cos_sub_cos_le (u / ε) (x / ε)
        rw [hcos0, sub_zero] at hlip
        have heq : u / ε - x / ε = (u - x) / ε := by ring
        rw [heq, abs_div, abs_of_pos hε] at hlip
        exact hlip
      have hδ_pos : 0 < c * (ε ^ 3 * Real.pi) / 2 := by positivity
      filter_upwards [Metric.ball_mem_nhds x hδ_pos] with u hu
      have hux : |u - x| < c * (ε ^ 3 * Real.pi) / 2 := by simpa [Real.dist_eq] using hu
      rw [hval0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        m2plCosinePrior1D_def]
      split_ifs
      · rw [abs_of_nonneg (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg hε.le Real.pi_pos.le))
          (sq_nonneg _))]
        have hsq : Real.cos (u / ε) ^ 2 ≤ (|u - x| / ε) ^ 2 := by
          rw [← sq_abs (Real.cos (u / ε))]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcos_lip u) 2
        calc (2 / (ε * Real.pi)) * Real.cos (u / ε) ^ 2
            ≤ (2 / (ε * Real.pi)) * (|u - x| / ε) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (2 / (ε ^ 3 * Real.pi) * |u - x|) * |u - x| := by
              field_simp [hε.ne', Real.pi_pos.ne']
          _ ≤ c * |u - x| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have h1 : 2 / (ε ^ 3 * Real.pi) * |u - x| ≤
                  2 / (ε ^ 3 * Real.pi) * (c * (ε ^ 3 * Real.pi) / 2) :=
                mul_le_mul_of_nonneg_left hux.le (by positivity)
              have h2 : 2 / (ε ^ 3 * Real.pi) * (c * (ε ^ 3 * Real.pi) / 2) = c := by
                field_simp [hε.ne', Real.pi_pos.ne']
              linarith
      · rw [abs_zero]; exact mul_nonneg hc.le (abs_nonneg _)

theorem continuous_m2plCosinePrior1D {ε : ℝ} (hε : 0 < ε) : Continuous (m2plCosinePrior1D ε) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_m2plCosinePrior1D hε x).continuousAt

theorem continuous_m2plCosinePrior1DDeriv {ε : ℝ} (hε : 0 < ε) :
    Continuous (m2plCosinePrior1DDeriv ε) := by
  set L : ℝ := ε * Real.pi / 2
  rw [continuous_iff_continuousAt]; intro x
  by_cases hlt : |x| < L
  · have hmem : {u : ℝ | |u| < L} ∈ 𝓝 x :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    have hev : m2plCosinePrior1DDeriv ε =ᶠ[𝓝 x]
        fun u ↦ -(4 / (ε ^ 2 * Real.pi)) * Real.cos (u / ε) * Real.sin (u / ε) := by
      filter_upwards [hmem] with u hu
      rw [m2plCosinePrior1DDeriv_def, ite_eq_left_iff.mpr (fun h ↦ absurd hu.le h)]
    have hc : Continuous (fun u : ℝ ↦
        -(4 / (ε ^ 2 * Real.pi)) * Real.cos (u / ε) * Real.sin (u / ε)) := by fun_prop
    exact hc.continuousAt.congr hev.symm
  · by_cases hgt : L < |x|
    · have hmem : {u : ℝ | L < |u|} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
      have hev : m2plCosinePrior1DDeriv ε =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hmem] with u hu
        rw [m2plCosinePrior1DDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hu))]
      exact continuousAt_const.congr hev.symm
    · have habs : |x| = L := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hcos0 : Real.cos (x / ε) = 0 := by
        rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
        · rw [show L / ε = Real.pi / 2 by simp only [L]; field_simp [hε.ne'],
            Real.cos_pi_div_two]
        · rw [show (-L) / ε = -(Real.pi / 2) by simp only [L]; field_simp [hε.ne'],
            Real.cos_neg, Real.cos_pi_div_two]
      have hd0 : m2plCosinePrior1DDeriv ε x = 0 := by
        rw [m2plCosinePrior1DDeriv_def, habs, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hcos0]
        ring
      rw [ContinuousAt, hd0, Metric.tendsto_nhds]; intro r hr
      have hbase_cont : Continuous (fun u : ℝ ↦
          -(4 / (ε ^ 2 * Real.pi)) * Real.cos (u / ε) * Real.sin (u / ε)) := by fun_prop
      have hbase0 : -(4 / (ε ^ 2 * Real.pi)) * Real.cos (x / ε) * Real.sin (x / ε) = 0 := by
        rw [hcos0]; ring
      have hcat : Tendsto (fun u : ℝ ↦
          -(4 / (ε ^ 2 * Real.pi)) * Real.cos (u / ε) * Real.sin (u / ε)) (𝓝 x) (𝓝 0) := by
        simpa only [hbase0] using hbase_cont.continuousAt (x := x) |>.tendsto
      filter_upwards [Metric.tendsto_nhds.mp hcat r hr] with u hu
      rw [Real.dist_eq, sub_zero] at hu ⊢
      rw [m2plCosinePrior1DDeriv_def]
      split_ifs
      · exact hu
      · simpa using hr

theorem integral_m2plCosinePrior1D_Icc {ε : ℝ} (hε : 0 < ε) :
    ∫ x in -(ε * Real.pi / 2)..(ε * Real.pi / 2), m2plCosinePrior1D ε x = 1 := by
  set L : ℝ := ε * Real.pi / 2
  have hL : 0 < L := by positivity
  let F : ℝ → ℝ := fun x ↦ (1 / (ε * Real.pi)) * (x + (ε / 2) * Real.sin (2 * x / ε))
  have hF_deriv : ∀ x ∈ Set.uIcc (-L) L, HasDerivAt F (m2plCosinePrior1D ε x) x := fun x hx ↦ by
    rw [Set.uIcc_of_le (by linarith : -L ≤ L)] at hx
    have habs : |x| ≤ L := abs_le.mpr hx
    rw [m2plCosinePrior1D_def, ite_eq_left_iff.mpr (fun h ↦ absurd habs h)]
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (2 * u / ε))
        (Real.cos (2 * x / ε) * (2 / ε)) x := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u / ε) (2 / ε) x := by
        simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul 2).div_const ε
      exact (Real.hasDerivAt_sin (2 * x / ε)).comp x hlin
    have hsum : HasDerivAt F ((1 / (ε * Real.pi)) * (1 + (ε / 2) * (Real.cos (2 * x / ε) *
        (2 / ε)))) x :=
      ((hasDerivAt_id x).fun_add (hsin.const_mul (ε / 2))).const_mul (1 / (ε * Real.pi))
    refine hsum.congr_deriv ?_
    have hcos2 : Real.cos (2 * x / ε) = 2 * Real.cos (x / ε) ^ 2 - 1 := by
      rw [show 2 * x / ε = 2 * (x / ε) by ring, Real.cos_two_mul]
    rw [hcos2]; field_simp [hε.ne', Real.pi_pos.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    ((continuous_m2plCosinePrior1D hε).intervalIntegrable _ _)]
  have h2L : 2 * L / ε = Real.pi := by simp only [L]; field_simp [hε.ne']
  have h2nL : 2 * (-L) / ε = -Real.pi := by simp only [L]; field_simp [hε.ne']
  simp only [F, h2L, h2nL, Real.sin_neg, Real.sin_pi, mul_zero, add_zero, neg_zero]
  simp only [L]; field_simp [hε.ne', Real.pi_pos.ne']; ring

theorem integral_m2plCosinePrior1D_fisher {ε : ℝ} (hε : 0 < ε) :
    ∫ x in -(ε * Real.pi / 2)..(ε * Real.pi / 2),
      (8 / (ε ^ 3 * Real.pi)) * Real.sin (x / ε) ^ 2 = 4 / ε ^ 2 := by
  set L : ℝ := ε * Real.pi / 2
  let G : ℝ → ℝ := fun x ↦ (4 / (ε ^ 3 * Real.pi)) * (x - (ε / 2) * Real.sin (2 * x / ε))
  have hG_deriv : ∀ x ∈ Set.uIcc (-L) L,
      HasDerivAt G ((8 / (ε ^ 3 * Real.pi)) * Real.sin (x / ε) ^ 2) x := fun x _ ↦ by
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (2 * u / ε))
        (Real.cos (2 * x / ε) * (2 / ε)) x := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u / ε) (2 / ε) x := by
        simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul 2).div_const ε
      exact (Real.hasDerivAt_sin (2 * x / ε)).comp x hlin
    have hsub : HasDerivAt G ((4 / (ε ^ 3 * Real.pi)) * (1 - (ε / 2) * (Real.cos (2 * x / ε) *
        (2 / ε)))) x :=
      ((hasDerivAt_id x).fun_sub (hsin.const_mul (ε / 2))).const_mul (4 / (ε ^ 3 * Real.pi))
    refine hsub.congr_deriv ?_
    have hcos2 : Real.cos (2 * x / ε) = 1 - 2 * Real.sin (x / ε) ^ 2 := by
      rw [show 2 * x / ε = 2 * (x / ε) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (x / ε)]
    rw [hcos2]; field_simp [hε.ne', Real.pi_pos.ne']; ring
  have hcont : Continuous (fun x : ℝ ↦ (8 / (ε ^ 3 * Real.pi)) * Real.sin (x / ε) ^ 2) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont.intervalIntegrable _ _)]
  have h2L : 2 * L / ε = Real.pi := by simp only [L]; field_simp [hε.ne']
  have h2nL : 2 * (-L) / ε = -Real.pi := by simp only [L]; field_simp [hε.ne']
  simp only [G, h2L, h2nL, Real.sin_neg, Real.sin_pi, mul_zero, sub_zero, neg_zero]
  simp only [L]; field_simp [hε.ne', Real.pi_pos.ne']; ring

/-- One-dimensional integration by parts against `m2plCosinePrior1D ε`: for any `C¹` function
`f : ℝ → ℝ`, `∫_{-L}^L f'(x) ρ_ε(x) dx = -∫_{-L}^L f(x) ρ_ε'(x) dx` where `L = ε π / 2`. -/
theorem integral_deriv_mul_m2plCosinePrior1D {ε : ℝ} (hε : 0 < ε)
    {f f' : ℝ → ℝ} (hf : ∀ x ∈ Set.uIcc (-(ε * Real.pi / 2)) (ε * Real.pi / 2),
      HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.uIcc (-(ε * Real.pi / 2)) (ε * Real.pi / 2))) :
    ∫ x in -(ε * Real.pi / 2)..(ε * Real.pi / 2), f' x * m2plCosinePrior1D ε x =
      -∫ x in -(ε * Real.pi / 2)..(ε * Real.pi / 2), f x * m2plCosinePrior1DDeriv ε x := by
  set L : ℝ := ε * Real.pi / 2
  have hprod : ∀ x ∈ Set.uIcc (-L) L,
      HasDerivAt (fun u ↦ f u * m2plCosinePrior1D ε u)
        (f' x * m2plCosinePrior1D ε x + f x * m2plCosinePrior1DDeriv ε x) x :=
    fun x hx ↦ (hf x hx).fun_mul (hasDerivAt_m2plCosinePrior1D hε x)
  have hf_cont : ContinuousOn f (Set.uIcc (-L) L) := fun x hx ↦
    (hf x hx).continuousAt.continuousWithinAt
  have hi1 : IntervalIntegrable (fun x ↦ f' x * m2plCosinePrior1D ε x) volume (-L) L :=
    (hf'_cont.mul (continuous_m2plCosinePrior1D hε).continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x ↦ f x * m2plCosinePrior1DDeriv ε x) volume (-L) L :=
    (hf_cont.mul (continuous_m2plCosinePrior1DDeriv hε).continuousOn).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi1.add hi2)
  rw [(m2plCosinePrior1D_eq_zero_at_boundary hε).1, (m2plCosinePrior1D_eq_zero_at_boundary hε).2,
    mul_zero, mul_zero, sub_self, intervalIntegral.integral_add hi1 hi2] at hftc
  linarith

/-- Product cosine-squared prior density centered at `θ_star` with scale `ε > 0` on
`EuclideanSpace ℝ ι`: `λ(θ) = ∏ i, m2plCosinePrior1D ε (θ i - θ_star i)`. -/
def m2plCosinePriorDens {ι : Type*} [Fintype ι] (θ_star : EuclideanSpace ℝ ι) (ε : ℝ)
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i : ι, m2plCosinePrior1D ε (θ i - θ_star i)

theorem m2plCosinePriorDens_def {ι : Type*} [Fintype ι] (θ_star : EuclideanSpace ℝ ι) (ε : ℝ)
    (θ : EuclideanSpace ℝ ι) :
    m2plCosinePriorDens θ_star ε θ = ∏ i : ι, m2plCosinePrior1D ε (θ i - θ_star i) := rfl

theorem m2plCosinePriorDens_nonneg {ι : Type*} [Fintype ι] (θ_star : EuclideanSpace ℝ ι)
    {ε : ℝ} (hε : 0 < ε) (θ : EuclideanSpace ℝ ι) : 0 ≤ m2plCosinePriorDens θ_star ε θ :=
  Finset.prod_nonneg fun _ _ ↦ m2plCosinePrior1D_nonneg hε _

theorem continuous_m2plCosinePriorDens {ι : Type*} [Fintype ι] (θ_star : EuclideanSpace ℝ ι)
    {ε : ℝ} (hε : 0 < ε) : Continuous (m2plCosinePriorDens θ_star ε) := by
  classical
  have hprod : ∀ s : Finset ι, Continuous (fun θ : EuclideanSpace ℝ ι ↦
      ∏ i ∈ s, m2plCosinePrior1D ε (θ i - θ_star i)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact ((continuous_m2plCosinePrior1D hε).comp
        ((PiLp.continuous_apply 2 _ a).sub continuous_const)).mul ih
  exact hprod Finset.univ

/-- One-dimensional cosine-squared prior measure centered at `c : ℝ` with scale `ε > 0`. -/
def m2plCosinePrior1DMeasure (c ε : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (m2plCosinePrior1D ε (x - c))

theorem m2plCosinePrior1DMeasure_def (c ε : ℝ) :
    m2plCosinePrior1DMeasure c ε =
      volume.withDensity fun x ↦ ENNReal.ofReal (m2plCosinePrior1D ε (x - c)) := rfl

theorem isProbabilityMeasure_m2plCosinePrior1DMeasure (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (m2plCosinePrior1DMeasure c ε) := by
  set L : ℝ := ε * Real.pi / 2
  have hL : 0 < L := by positivity
  have hsupp : ∀ x : ℝ, x ∉ Set.Ioc (c - L) (c + L) →
      m2plCosinePrior1D ε (x - c) = 0 := fun x hx ↦ by
    by_cases heq : x = c - L
    · rw [heq, show c - L - c = -L by ring]; exact (m2plCosinePrior1D_eq_zero_at_boundary hε).1
    · have hgt : L < |x - c| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with hle | hgt'
        · have hlt : x < c - L := lt_of_le_of_ne hle heq
          rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [m2plCosinePrior1D_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt))]
  have hcont : Continuous (fun x : ℝ ↦ m2plCosinePrior1D ε (x - c)) :=
    (continuous_m2plCosinePrior1D hε).comp (continuous_id.sub continuous_const)
  have hint_Ioc : IntegrableOn (fun x : ℝ ↦ m2plCosinePrior1D ε (x - c)) (Set.Ioc (c - L) (c + L))
      volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
  have heq : (fun x : ℝ ↦ m2plCosinePrior1D ε (x - c)) =
      (Set.Ioc (c - L) (c + L)).indicator (fun x : ℝ ↦ m2plCosinePrior1D ε (x - c)) := by
    ext x; by_cases hx : x ∈ Set.Ioc (c - L) (c + L) <;> simp [hx, hsupp x]
  have hint : Integrable (fun x : ℝ ↦ m2plCosinePrior1D ε (x - c)) volume := by
    rw [heq]; exact (integrable_indicator_iff measurableSet_Ioc).mpr hint_Ioc
  have hval : ∫ x : ℝ, m2plCosinePrior1D ε (x - c) = 1 := by
    rw [heq, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : c - L ≤ c + L),
      intervalIntegral.integral_comp_sub_right (fun u ↦ m2plCosinePrior1D ε u) c]
    simpa [sub_sub_cancel_left, add_sub_cancel_left] using integral_m2plCosinePrior1D_Icc hε
  refine ⟨?_⟩
  rw [m2plCosinePrior1DMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ m2plCosinePrior1D_nonneg hε (x - c)),
    hval, ENNReal.ofReal_one]

/-- Multivariate smooth compactly supported cosine-squared prior probability measure on
`EuclideanSpace ℝ ι` centered at `θ_star` with coordinate half-width `ε * π / 2`. -/
def m2plCosinePrior {ι : Type*} [Fintype ι] (θ_star : EuclideanSpace ℝ ι) (ε : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  (Measure.pi fun i : ι ↦ m2plCosinePrior1DMeasure (θ_star i) ε).map (WithLp.toLp 2)

theorem m2plCosinePrior_def {ι : Type*} [Fintype ι] (θ_star : EuclideanSpace ℝ ι) (ε : ℝ) :
    m2plCosinePrior θ_star ε =
      (Measure.pi fun i : ι ↦ m2plCosinePrior1DMeasure (θ_star i) ε).map (WithLp.toLp 2) := rfl

theorem isProbabilityMeasure_m2plCosinePrior {ι : Type*} [Fintype ι]
    (θ_star : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (m2plCosinePrior θ_star ε) := by
  have _ : ∀ i : ι, IsProbabilityMeasure (m2plCosinePrior1DMeasure (θ_star i) ε) :=
    fun i ↦ isProbabilityMeasure_m2plCosinePrior1DMeasure (θ_star i) hε
  refine ⟨?_⟩
  rw [m2plCosinePrior_def, Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem m2plCosinePrior1D_ae_mem_Icc (c : ℝ) (ε : ℝ) :
    ∀ᵐ x ∂(m2plCosinePrior1DMeasure c ε), |x - c| ≤ ε * Real.pi / 2 := by
  set L : ℝ := ε * Real.pi / 2
  have hmeas_set : MeasurableSet {a : ℝ | ¬ |a - c| ≤ L} :=
    ((isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet).compl
  rw [ae_iff, m2plCosinePrior1DMeasure_def, withDensity_apply _ hmeas_set]
  refine setLIntegral_eq_zero hmeas_set fun x hx ↦ ?_
  have hgt : L < |x - c| := not_le.mp hx
  rw [m2plCosinePrior1D_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)),
    ENNReal.ofReal_zero]; rfl

theorem ae_mem_closedBall_m2plCosinePrior {ι : Type*} [Fintype ι]
    (θ_star : EuclideanSpace ℝ ι) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ θ ∂(m2plCosinePrior θ_star ε),
      θ ∈ Metric.closedBall θ_star (Real.sqrt (Fintype.card ι : ℝ) * (ε * Real.pi / 2)) := by
  have _ : ∀ i : ι, IsProbabilityMeasure (m2plCosinePrior1DMeasure (θ_star i) ε) :=
    fun i ↦ isProbabilityMeasure_m2plCosinePrior1DMeasure (θ_star i) hε
  let S : Set (ι → ℝ) := Set.univ.pi fun i ↦ {x : ℝ | |x - θ_star i| ≤ ε * Real.pi / 2}
  have hpi_S : (Measure.pi fun i : ι ↦ m2plCosinePrior1DMeasure (θ_star i) ε) S = 1 := by
    rw [Measure.pi_pi]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hcomp : m2plCosinePrior1DMeasure (θ_star i) ε
        ({x : ℝ | |x - θ_star i| ≤ ε * Real.pi / 2}ᶜ) = 0 :=
      ae_iff.mp (m2plCosinePrior1D_ae_mem_Icc (θ_star i) ε)
    exact (prob_compl_eq_zero_iff (μ := m2plCosinePrior1DMeasure (θ_star i) ε)
      ((isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet)).mp hcomp
  have hS_sub : S ⊆ (WithLp.toLp 2) ⁻¹'
      Metric.closedBall θ_star (Real.sqrt (Fintype.card ι : ℝ) * (ε * Real.pi / 2)) := by
    intro x hx
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    have hR_nn : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * (ε * Real.pi / 2) := by positivity
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hR_nn]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : ι, ((WithLp.toLp 2 x - θ_star) i) ^ 2
        = ∑ i : ι, |x i - θ_star i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]
      _ ≤ ∑ _i : ι, (ε * Real.pi / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (hx i (Set.mem_univ i)) 2
      _ = (Fintype.card ι : ℝ) * (ε * Real.pi / 2) ^ 2 := by simp
  have hmeas_ball : MeasurableSet
      (Metric.closedBall θ_star (Real.sqrt (Fintype.card ι : ℝ) * (ε * Real.pi / 2))) :=
    Metric.isClosed_closedBall.measurableSet
  have _ := isProbabilityMeasure_m2plCosinePrior θ_star hε
  have h_eq1 : (m2plCosinePrior θ_star ε)
      (Metric.closedBall θ_star (Real.sqrt (Fintype.card ι : ℝ) * (ε * Real.pi / 2))) = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [m2plCosinePrior_def, Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
      hmeas_ball, ← hpi_S]
    exact measure_mono hS_sub
  exact ae_iff.mpr ((prob_compl_eq_zero_iff hmeas_ball).mpr h_eq1)

/-- Coordinate score of the 1D cosine-squared prior: `-2 / ε * tan((x - c) / ε)` for
`|x - c| < ε π / 2` and `0` otherwise. -/
def m2plCosinePriorScore1D (c ε x : ℝ) : ℝ :=
  if |x - c| < ε * Real.pi / 2 then -(2 / ε) * Real.tan ((x - c) / ε) else 0

theorem m2plCosinePriorScore1D_def (c ε x : ℝ) :
    m2plCosinePriorScore1D c ε x =
      if |x - c| < ε * Real.pi / 2 then -(2 / ε) * Real.tan ((x - c) / ε) else 0 := rfl

theorem measurable_m2plCosinePriorScore1D (c ε : ℝ) :
    Measurable (m2plCosinePriorScore1D c ε) := by
  have htan : Measurable (fun x : ℝ ↦ Real.tan ((x - c) / ε)) := by
    have heq : (fun x : ℝ ↦ Real.tan ((x - c) / ε)) =
        fun x ↦ Real.sin ((x - c) / ε) / Real.cos ((x - c) / ε) :=
      funext fun x ↦ Real.tan_eq_sin_div_cos _
    rw [heq]
    exact (Real.measurable_sin.comp ((measurable_id.sub_const c).div_const ε)).div
      (Real.measurable_cos.comp ((measurable_id.sub_const c).div_const ε))
  refine Measurable.ite ?_ (measurable_const.mul htan) measurable_const
  exact (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

theorem m2plCosinePriorScore1D_mul_dens {c ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    m2plCosinePriorScore1D c ε x * m2plCosinePrior1D ε (x - c) =
      m2plCosinePrior1DDeriv ε (x - c) := by
  set L : ℝ := ε * Real.pi / 2
  by_cases hlt : |x - c| < L
  · rw [m2plCosinePriorScore1D_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      m2plCosinePrior1D_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h),
      m2plCosinePrior1DDeriv_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h)]
    have hcos_pos : 0 < Real.cos ((x - c) / ε) := by
      refine Real.cos_pos_of_mem_Ioo (abs_lt.mp ?_)
      rw [abs_div, abs_of_pos hε, div_lt_iff₀ hε]
      simpa [L, mul_div_assoc, mul_comm] using hlt
    rw [Real.tan_eq_sin_div_cos]; field_simp [hε.ne', Real.pi_pos.ne', hcos_pos.ne']; ring
  · rw [m2plCosinePriorScore1D_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), zero_mul]
    by_cases hgt : L < |x - c|
    · rw [m2plCosinePrior1DDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt))]
    · have habs : |x - c| = L := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hcos0 : Real.cos ((x - c) / ε) = 0 := by
        rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
        · rw [h1, show L / ε = Real.pi / 2 by simp only [L]; field_simp [hε.ne'],
            Real.cos_pi_div_two]
        · rw [h1, show (-L) / ε = -(Real.pi / 2) by simp only [L]; field_simp [hε.ne'],
            Real.cos_neg, Real.cos_pi_div_two]
      rw [m2plCosinePrior1DDeriv_def, habs, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hcos0]
      ring

theorem m2plCosinePriorScore1D_sq_mul_dens {c ε : ℝ} (hε : 0 < ε) (x : ℝ)
    (hx : |x - c| < ε * Real.pi / 2) :
    m2plCosinePriorScore1D c ε x ^ 2 * m2plCosinePrior1D ε (x - c) =
      (8 / (ε ^ 3 * Real.pi)) * Real.sin ((x - c) / ε) ^ 2 := by
  rw [m2plCosinePriorScore1D_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
    m2plCosinePrior1D_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx.le h)]
  have hcos_pos : 0 < Real.cos ((x - c) / ε) := by
    refine Real.cos_pos_of_mem_Ioo (abs_lt.mp ?_)
    rw [abs_div, abs_of_pos hε, div_lt_iff₀ hε]
    simpa [mul_div_assoc, mul_comm] using hx
  rw [Real.tan_eq_sin_div_cos]; field_simp [hε.ne', Real.pi_pos.ne', hcos_pos.ne']; ring

private lemma m2plCosinePrior1DDeriv_eq_zero_of_notMem_Ioc {c ε : ℝ} (hε : 0 < ε) {x : ℝ}
    (hx : x ∉ Set.Ioc (c - ε * Real.pi / 2) (c + ε * Real.pi / 2)) :
    m2plCosinePrior1DDeriv ε (x - c) = 0 := by
  set L : ℝ := ε * Real.pi / 2
  have hL : 0 < L := by positivity
  by_cases heq : x = c - L
  · have hcos0 : Real.cos ((x - c) / ε) = 0 := by
      rw [heq, show c - L - c = -L by ring, show (-L) / ε = -(Real.pi / 2) by
        simp only [L]; field_simp [hε.ne'], Real.cos_neg, Real.cos_pi_div_two]
    rw [m2plCosinePrior1DDeriv_def]; split_ifs <;> simp [hcos0]
  · have hgt : L < |x - c| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hle | hgt'
      · have hlt : x < c - L := lt_of_le_of_ne hle heq
        rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [m2plCosinePrior1DDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt))]

private lemma integral_Ioc_shift_eq_interval {c L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hsupp : ∀ x, x ∉ Set.Ioc (c - L) (c + L) → h x = 0) :
    ∫ x : ℝ, h x = ∫ u in (-L)..L, h (c + u) := by
  have heq : h = (Set.Ioc (c - L) (c + L)).indicator h := by
    ext x; by_cases hx : x ∈ Set.Ioc (c - L) (c + L) <;> simp [hx, hsupp x]
  conv_lhs => rw [heq]
  rw [integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : c - L ≤ c + L)]
  have hshift := intervalIntegral.integral_comp_add_left h c (a := -L) (b := L)
  have heq_sub : c + -L = c - L := by ring
  simpa only [heq_sub] using hshift.symm

private lemma integral_m2plCosinePrior1DMeasure_eq_lebesgue {c ε : ℝ} (hε : 0 < ε) (g : ℝ → ℝ) :
    ∫ x, g x ∂(m2plCosinePrior1DMeasure c ε) =
      ∫ x : ℝ, g x * m2plCosinePrior1D ε (x - c) := by
  have hmeas_d : Measurable (fun x : ℝ ↦ ENNReal.ofReal (m2plCosinePrior1D ε (x - c))) :=
    ((continuous_m2plCosinePrior1D hε).comp
      (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  rw [m2plCosinePrior1DMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas_d
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (m2plCosinePrior1D_nonneg hε _), smul_eq_mul,
    mul_comm (m2plCosinePrior1D _ _)]

theorem integral_m2plCosinePrior1DMeasure_eq_interval {c ε : ℝ} (hε : 0 < ε) (g : ℝ → ℝ) :
    ∫ x, g x ∂(m2plCosinePrior1DMeasure c ε) =
      ∫ u in -(ε * Real.pi / 2)..(ε * Real.pi / 2), g (c + u) * m2plCosinePrior1D ε u := by
  set L : ℝ := ε * Real.pi / 2
  have hL : 0 < L := by positivity
  rw [integral_m2plCosinePrior1DMeasure_eq_lebesgue hε]
  have hsupp : ∀ x : ℝ, x ∉ Set.Ioc (c - L) (c + L) →
      g x * m2plCosinePrior1D ε (x - c) = 0 := fun x hx ↦ by
    by_cases heq : x = c - L
    · rw [heq, show c - L - c = -L by ring, (m2plCosinePrior1D_eq_zero_at_boundary hε).1, mul_zero]
    · have hgt : L < |x - c| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with hle | hgt'
        · have hlt : x < c - L := lt_of_le_of_ne hle heq
          rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [m2plCosinePrior1D_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)), mul_zero]
  simpa only [add_sub_cancel_left] using integral_Ioc_shift_eq_interval hL hsupp

theorem integral_m2plCosinePriorScore1D_sq {c ε : ℝ} (hε : 0 < ε) :
    ∫ x, m2plCosinePriorScore1D c ε x ^ 2 ∂(m2plCosinePrior1DMeasure c ε) = 4 / ε ^ 2 := by
  set L : ℝ := ε * Real.pi / 2
  have hL : 0 < L := by positivity
  rw [integral_m2plCosinePrior1DMeasure_eq_lebesgue hε]
  have hae_ne : ∀ᵐ x ∂volume, x ≠ c - L ∧ x ≠ c + L := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬ (x ≠ c - L ∧ x ≠ c + L)} = {c - L, c + L} := by ext x; simp; tauto
    rw [hset]; exact Set.Finite.measure_zero (Set.toFinite _) volume
  have hae : (fun x : ℝ ↦ m2plCosinePriorScore1D c ε x ^ 2 * m2plCosinePrior1D ε (x - c)) =ᵐ[volume]
      (Set.Ioc (c - L) (c + L)).indicator
        (fun x : ℝ ↦ (8 / (ε ^ 3 * Real.pi)) * Real.sin ((x - c) / ε) ^ 2) := by
    filter_upwards [hae_ne] with x ⟨h1, h2⟩
    by_cases hx : x ∈ Set.Ioc (c - L) (c + L)
    · have hlt : |x - c| < L := abs_lt.mpr
        ⟨by linarith [hx.1], lt_of_le_of_ne (by linarith [hx.2]) (fun h ↦ h2 (by linarith))⟩
      rw [Set.indicator_of_mem hx, m2plCosinePriorScore1D_sq_mul_dens hε x hlt]
    · rw [Set.indicator_of_notMem hx]
      have hgt : L < |x - c| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with hle | hgt'
        · have hlt : x < c - L := lt_of_le_of_ne hle h1
          rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [m2plCosinePrior1D_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)), mul_zero]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : c - L ≤ c + L)]
  have hshift := intervalIntegral.integral_comp_add_left
    (fun x ↦ (8 / (ε ^ 3 * Real.pi)) * Real.sin ((x - c) / ε) ^ 2) c (a := -L) (b := L)
  have heq : (∫ x in (c - L)..(c + L), (8 / (ε ^ 3 * Real.pi)) * Real.sin ((x - c) / ε) ^ 2) =
      ∫ u in (-L)..L, (8 / (ε ^ 3 * Real.pi)) * Real.sin (u / ε) ^ 2 := by
    simpa only [show c + -L = c - L by ring, add_sub_cancel_left] using hshift.symm
  rw [heq]; exact integral_m2plCosinePrior1D_fisher hε

theorem integral_m2plCosinePriorScore1D_eq_zero {c ε : ℝ} (hε : 0 < ε) :
    ∫ x, m2plCosinePriorScore1D c ε x ∂(m2plCosinePrior1DMeasure c ε) = 0 := by
  set L : ℝ := ε * Real.pi / 2
  rw [integral_m2plCosinePrior1DMeasure_eq_lebesgue hε]
  simp_rw [m2plCosinePriorScore1D_mul_dens hε]
  rw [integral_Ioc_shift_eq_interval (by positivity : 0 < L)
    (fun x hx ↦ m2plCosinePrior1DDeriv_eq_zero_of_notMem_Ioc hε hx)]
  simp_rw [add_sub_cancel_left]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_m2plCosinePrior1D hε u)
    ((continuous_m2plCosinePrior1DDeriv hε).intervalIntegrable _ _),
    (m2plCosinePrior1D_eq_zero_at_boundary hε).1, (m2plCosinePrior1D_eq_zero_at_boundary hε).2,
    sub_self]

theorem integrable_m2plCosinePriorScore1D_sq {c ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x ↦ m2plCosinePriorScore1D c ε x ^ 2) (m2plCosinePrior1DMeasure c ε) := by
  set L : ℝ := ε * Real.pi / 2
  have hmeas_d : Measurable (fun x : ℝ ↦ ENNReal.ofReal (m2plCosinePrior1D ε (x - c))) :=
    ((continuous_m2plCosinePrior1D hε).comp
      (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  rw [m2plCosinePrior1DMeasure_def, integrable_withDensity_iff_integrable_smul' hmeas_d
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (m2plCosinePrior1D_nonneg hε _), smul_eq_mul,
    mul_comm (m2plCosinePrior1D _ _)]
  have hbd : ∀ x : ℝ, ‖m2plCosinePriorScore1D c ε x ^ 2 * m2plCosinePrior1D ε (x - c)‖ ≤
      (Set.Icc (c - L) (c + L)).indicator (fun _ ↦ 8 / (ε ^ 3 * Real.pi)) x := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (m2plCosinePrior1D_nonneg hε _))]
    by_cases hlt : |x - c| < L
    · have hmem : x ∈ Set.Icc (c - L) (c + L) := by
        have h := abs_lt.mp hlt; exact ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem hmem, m2plCosinePriorScore1D_sq_mul_dens hε x hlt]
      have hsin1 : Real.sin ((x - c) / ε) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
      simpa using mul_le_mul_of_nonneg_left hsin1 (by positivity : (0 : ℝ) ≤ 8 / (ε ^ 3 * Real.pi))
    · rw [m2plCosinePriorScore1D_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
        zero_pow two_ne_zero, zero_mul]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  have hint_ind : Integrable ((Set.Icc (c - L) (c + L)).indicator
      (fun _ : ℝ ↦ 8 / (ε ^ 3 * Real.pi))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  exact hint_ind.mono'
    (((measurable_m2plCosinePriorScore1D c ε).pow_const 2).mul
      ((continuous_m2plCosinePrior1D hε).comp (continuous_id.sub continuous_const)).measurable
      |>.aestronglyMeasurable)
    (ae_of_all _ hbd)

theorem integrable_m2plCosinePriorScore1D {c ε : ℝ} (hε : 0 < ε) :
    Integrable (m2plCosinePriorScore1D c ε) (m2plCosinePrior1DMeasure c ε) := by
  have _ := isProbabilityMeasure_m2plCosinePrior1DMeasure c hε
  exact ((integrable_const (1 : ℝ)).add (integrable_m2plCosinePriorScore1D_sq (c := c) hε)).mono'
    (measurable_m2plCosinePriorScore1D c ε).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      change |m2plCosinePriorScore1D c ε x| ≤ 1 + m2plCosinePriorScore1D c ε x ^ 2
      nlinarith [sq_nonneg (|m2plCosinePriorScore1D c ε x| - 1),
        sq_abs (m2plCosinePriorScore1D c ε x)])

theorem integral_f_mul_m2plCosinePriorScore1D {c ε : ℝ} (hε : 0 < ε)
    {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf'_cont : Continuous f') :
    ∫ x, f x * m2plCosinePriorScore1D c ε x ∂(m2plCosinePrior1DMeasure c ε) =
      -∫ x, f' x ∂(m2plCosinePrior1DMeasure c ε) := by
  set L : ℝ := ε * Real.pi / 2
  rw [integral_m2plCosinePrior1DMeasure_eq_interval hε f',
    integral_m2plCosinePrior1DMeasure_eq_lebesgue hε]
  simp_rw [mul_assoc, m2plCosinePriorScore1D_mul_dens hε]
  rw [integral_Ioc_shift_eq_interval (by positivity : 0 < L) (fun x hx ↦ by
    rw [m2plCosinePrior1DDeriv_eq_zero_of_notMem_Ioc hε hx, mul_zero])]
  simp_rw [add_sub_cancel_left]
  have hibp := integral_deriv_mul_m2plCosinePrior1D hε
    (f := fun u ↦ f (c + u)) (f' := fun u ↦ f' (c + u))
    (fun u _ ↦ by
      have h := (hf (c + u)).comp u ((hasDerivAt_id u).const_add c)
      simpa only [Function.comp_def, mul_one] using h)
    (hf'_cont.comp (continuous_const.add continuous_id)).continuousOn
  linarith

end CosineSquaredPrior

end Papers.arxiv_2608_00201
