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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_31544.AffineDecomposition
public import Papers.arxiv_2609_31544.AffineFlow
public import Papers.arxiv_2609_31544.Defs
public import Papers.arxiv_2609_31544.GaussianFisher

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Linear Fisher Information Correspondence for Averaged Affine Flows

This module formalizes the common-covariance multivariate Gaussian Jeffreys divergence formula,
local shared-covariance linear Fisher asymptotic, coefficient-averaged affine flows, Grönwall
covariance stability, linear Fisher information correspondence, smoothness and averaging bridge for
`optAffineLin`, and a 2D stimulus-dependent non-vacuity witness from Zeyuan Ye and Xue-Xin Wei,
*A Flow Matching Framework for Neural Representational Dissimilarity* (`arXiv:2609.31544v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_31544.toReal_jeffreysDiv_multivariateGaussian_same_cov`,
  `Papers.arxiv_2609_31544.sharedCov_jeffreys_sub_linearFisherInfo_isBigO`,
  `Papers.arxiv_2609_31544.tendsto_sharedCov_jeffreys_div_sq_linearFisherInfo`: common-covariance
  Gaussian Jeffreys formula and local shared-covariance linear Fisher expansion.
- `Papers.arxiv_2609_31544.avgAffineCoeff`,
  `Papers.arxiv_2609_31544.eq_affineFlowMap_of_centeredAffineVel`,
  `Papers.arxiv_2609_31544.map_affineFlowMap_centeredAffine_stdGaussianSource`,
  `Papers.arxiv_2609_31544.avgAffine_endpointLaws`,
  `Papers.arxiv_2609_31544.affineCov_avgAffineCoeff_sub_isBigO`,
  `Papers.arxiv_2609_31544.avgAffine_jeffreys_sub_linearFisherInfo_isBigO`,
  `Papers.arxiv_2609_31544.tendsto_avgAffine_jeffreys_div_sq_linearFisherInfo`: averaged linear
  coefficient flows, endpoint Gaussian laws, Grönwall covariance stability, and linear Fisher
  information correspondence.
- `Papers.arxiv_2609_31544.optAffineLin_jeffreys_sub_linearFisherInfo_isBigO`,
  `Papers.arxiv_2609_31544.tendsto_optAffineLin_jeffreys_div_sq_linearFisherInfo`,
  `Papers.arxiv_2609_31544.optAffineLin_jeffreys_sub_linearFisherInfo_isBigO_of_ne_zero`,
  `Papers.arxiv_2609_31544.exists_linearFisher_optAffineLin_fin_two`: specialization to the
  optimal local centered affine drift `optAffineLin` and 2D non-vacuity witness.

## Source correspondence

- `representational_flow_matching_arxiv.tex`:
  - Appendix A: `\label{prop:app-fm-linear-fisher}`, `\label{eq:linear-fisher-covariance-error}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_31544

open Asymptotics Filter InformationTheory MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Matrix RealInnerProductSpace Topology

private def matOpCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → ι → ℝ) →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  { toFun := fun M ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Matrix.of M)
    map_add' := fun A B ↦
      map_add (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) (Matrix.of A) (Matrix.of B)
    map_smul' := fun c A ↦
      map_smul (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) c (Matrix.of A)
    cont := Matrix.continuous_toEuclideanCLM.comp continuous_id.matrixOf }

private def matToOp (ι : Type*) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M

private lemma matToOp_add {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    matToOp ι (A + B) = matToOp ι A + matToOp ι B :=
  map_add (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) A B

private lemma matToOp_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    matToOp ι (A - B) = matToOp ι A - matToOp ι B :=
  map_sub (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) A B

private lemma matToOp_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    matToOp ι (A * B) = matToOp ι A * matToOp ι B :=
  map_mul (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) A B

private lemma norm_matToOp_le_of_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {B : ℝ} (hB : 0 ≤ B) (hM : ∀ i j, |M i j| ≤ B) :
    ‖matToOp ι M‖ ≤ ‖matOpCLM ι‖ * B :=
  ((matOpCLM ι).le_opNorm (fun i j ↦ M i j)).trans <| mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hB).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hB).mpr fun j ↦ by
      simpa [Real.norm_eq_abs] using hM i j) (norm_nonneg (matOpCLM ι))


/-! ### 4. Common-Covariance Jeffreys Formula and Shared-Covariance Linear Fisher -/

section SharedCovarianceFisher

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact Jeffreys divergence between two nondegenerate multivariate Gaussians sharing a common
positive-definite covariance matrix $S$:
$D_{\mathrm{J}}(\mathcal{N}(m_1, S), \mathcal{N}(m_2, S)) =
(m_2 - m_1)^\top S^{-1} (m_2 - m_1)$. -/
theorem toReal_jeffreysDiv_multivariateGaussian_same_cov (m₁ m₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (jeffreysDiv (multivariateGaussian m₁ S) (multivariateGaussian m₂ S)).toReal =
      ⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫ := by
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [toReal_jeffreysDiv_multivariateGaussian m₁ m₂ hS hS, hinv, Matrix.trace_one,
    ← Matrix.toEuclideanCLM_apply, map_add, add_apply,
    Matrix.toEuclideanCLM_apply, inner_add_right]
  ring

/-- Local shared-covariance linear Fisher asymptotic: if $\mu$ is $C^2$ on an open neighborhood $U$
of $\theta$, $S_\theta$ is positive definite, and $\bar S_h = S_\theta + O(h)$ is eventually
positive definite as $h \to 0$, then
$D_{\mathrm{J}}(\mathcal{N}(\mu_\theta, \bar S_h), \mathcal{N}(\mu_{\theta+h}, \bar S_h)) =
J_{\mathrm{lin}}(\theta)\,h^2 + O(h^3)$. -/
theorem sharedCov_jeffreys_sub_linearFisherInfo_isBigO {U : Set ℝ} (hU : IsOpen U) {θ : ℝ}
    (hθ : θ ∈ U) {μ : ℝ → EuclideanSpace ℝ ι} (hμ : ContDiffOn ℝ 2 μ U)
    {S barS : ℝ → Matrix ι ι ℝ} (hS_pos : (S θ).PosDef)
    (hbarS_pos : ∀ᶠ h in 𝓝 (0 : ℝ), (barS h).PosDef)
    (hbarS_diff : ∀ i j, (fun h : ℝ ↦ barS h i j - S θ i j) =O[𝓝 0] id) :
    (fun h : ℝ ↦
      (jeffreysDiv (multivariateGaussian (μ θ) (barS h))
        (multivariateGaussian (μ (θ + h)) (barS h))).toReal -
        linearFisherInfo μ S θ * h ^ 2) =O[𝓝 0] fun h ↦ h ^ 3 := by
  let δμ : ℝ → EuclideanSpace ℝ ι := fun h ↦ μ (θ + h) - μ θ
  let dμ : ℝ → EuclideanSpace ℝ ι := fun h ↦ h • deriv μ θ
  have hδμ_O : δμ =O[𝓝 (0 : ℝ)] id := isBigO_sub_of_contDiffOn_two hU hθ hμ
  have hdμ_O : dμ =O[𝓝 (0 : ℝ)] id := IsBigO.of_bound ‖deriv μ θ‖
    (.of_forall fun h ↦ by simp [dμ, norm_smul, Real.norm_eq_abs, mul_comm])
  have hrem_μ : (fun h ↦ δμ h - dμ h) =O[𝓝 0] fun h ↦ h ^ 2 :=
    ((isBigO_sub_sub_fderiv_of_contDiffOn_two hU hθ hμ).congr_left fun h ↦ by
      simp [δμ, dμ, fderiv_eq_smul_deriv]).trans
      (IsBigO.of_bound 1 (.of_forall fun h ↦ by simp))
  have hbarS_op_diff : (fun h ↦ matToOp ι (barS h - S θ)) =O[𝓝 0] id :=
    isBigO_toEuclideanCLM_of_entries hbarS_diff
  have hbarS_tendsto : Tendsto barS (𝓝 0) (𝓝 (S θ)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simpa using ((hbarS_diff i j).trans_tendsto tendsto_id).add
        (tendsto_const_nhds (x := S θ i j))
  have hinv_diff_O := isBigO_inv_sub_inv hS_pos hbarS_pos hbarS_op_diff hbarS_tendsto
  have hquad := isBigO_inner_quadratic_perturbation hS_pos hδμ_O hdμ_O hrem_μ hinv_diff_O
  refine hquad.congr' (hbarS_pos.mono fun h hh ↦ ?_) (.of_forall fun h ↦ by simp [id])
  dsimp only
  rw [toReal_jeffreysDiv_multivariateGaussian_same_cov (μ θ) (μ (θ + h)) hh, linearFisherInfo_def]
  congr 1; simp only [dμ, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring

/-- Limit form of the local shared-covariance linear Fisher asymptotic:
$\lim_{h \to 0} D_{\mathrm{J}}(\mathcal{N}(\mu_\theta, \bar S_h),
\mathcal{N}(\mu_{\theta+h}, \bar S_h)) / h^2 = J_{\mathrm{lin}}(\theta)$. -/
theorem tendsto_sharedCov_jeffreys_div_sq_linearFisherInfo {U : Set ℝ} (hU : IsOpen U) {θ : ℝ}
    (hθ : θ ∈ U) {μ : ℝ → EuclideanSpace ℝ ι} (hμ : ContDiffOn ℝ 2 μ U)
    {S barS : ℝ → Matrix ι ι ℝ} (hS_pos : (S θ).PosDef)
    (hbarS_pos : ∀ᶠ h in 𝓝 (0 : ℝ), (barS h).PosDef)
    (hbarS_diff : ∀ i j, (fun h : ℝ ↦ barS h i j - S θ i j) =O[𝓝 0] id) :
    Tendsto (fun h : ℝ ↦
      (jeffreysDiv (multivariateGaussian (μ θ) (barS h))
        (multivariateGaussian (μ (θ + h)) (barS h))).toReal / h ^ 2)
      (𝓝[≠] 0) (𝓝 (linearFisherInfo μ S θ)) :=
  tendsto_div_sq_of_sub_mul_sq_isBigO
    (sharedCov_jeffreys_sub_linearFisherInfo_isBigO hU hθ hμ hS_pos hbarS_pos hbarS_diff)

end SharedCovarianceFisher

/-! ### 5. Proposition A.8: Averaged Affine Coefficients and Linear Fisher Information -/

section LinearFisherCorrespondence

/-- Averaged linear affine-flow coefficient matrix
$\bar A_{\theta, h, t} = \frac{1}{2}(A_{\theta, t} + A_{\theta + h, t})$. -/
def avgAffineCoeff {ι : Type*} (A : ℝ → ℝ → Matrix ι ι ℝ) (θ h t : ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ)⁻¹ • (A θ t + A (θ + h) t)

lemma avgAffineCoeff_def {ι : Type*} (A : ℝ → ℝ → Matrix ι ι ℝ) (θ h : ℝ) :
    avgAffineCoeff A θ h = fun t ↦ (2 : ℝ)⁻¹ • (A θ t + A (θ + h) t) := by rfl

@[simp, grind =]
theorem avgAffineCoeff_apply {ι : Type*} (A : ℝ → ℝ → Matrix ι ι ℝ) (θ h t : ℝ) :
    avgAffineCoeff A θ h t = (2 : ℝ)⁻¹ • (A θ t + A (θ + h) t) := by rfl

private lemma continuousOn_slice_matrix {ι : Type*} {U : Set ℝ} {A : ℝ → ℝ → Matrix ι ι ℝ}
    (hA_cont : ∀ i j, ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2 i j) (U ×ˢ Icc 0 1))
    {ξ : ℝ} (hξ : ξ ∈ U) : ContinuousOn (A ξ) (Icc 0 1) :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    (hA_cont i j).comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨hξ, ht⟩

private lemma continuousOn_avgAffineCoeff {ι : Type*} {A : ℝ → ℝ → Matrix ι ι ℝ} {θ h : ℝ}
    (hAθ : ContinuousOn (A θ) (Icc 0 1)) (hAθh : ContinuousOn (A (θ + h)) (Icc 0 1)) :
    ContinuousOn (avgAffineCoeff A θ h) (Icc 0 1) :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    continuousOn_const.mul ((continuousOn_pi.mp (continuousOn_pi.mp hAθ i) j).add
      (continuousOn_pi.mp (continuousOn_pi.mp hAθh i) j))

private lemma continuousOn_transpose {ι : Type*} {C : ℝ → Matrix ι ι ℝ} {s : Set ℝ}
    (hC : ContinuousOn C s) : ContinuousOn (fun t ↦ (C t)ᵀ) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    continuousOn_pi.mp (continuousOn_pi.mp hC j) i

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any ODE trajectory solving the centered affine velocity field
$v(x, t) = \dot\beta_t b + B_t(x - \beta_t b)$ on $[0, 1]$ coincides with `affineFlowMap` for the
corresponding linear-plus-drift generator. -/
theorem eq_affineFlowMap_of_centeredAffineVel {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    {B : ℝ → Matrix ι ι ℝ} (hB : ContinuousOn B (Icc 0 1)) (b : EuclideanSpace ℝ ι)
    {X : ℝ → EuclideanSpace ℝ ι}
    (hX : ∀ t ∈ Icc 0 1, HasDerivWithinAt X (centeredAffineVel β B b t (X t)) (Icc 0 1) t) :
    ∀ t ∈ Icc 0 1,
      X t = affineFlowMap B (fun s ↦ deriv β s • b - β s • (B s).toEuclideanLin b) t (X 0) := by
  have hr : ContinuousOn (fun s ↦ deriv β s • b - β s • (B s).toEuclideanLin b) (Icc 0 1) := by
    have hB_op : ContinuousOn (fun s ↦ (B s).toEuclideanLin b) (Icc 0 1) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) b).continuous.comp
        Matrix.continuous_toEuclideanCLM).comp_continuousOn hB
    exact (((hβ.continuous_deriv le_rfl).continuousOn).smul continuousOn_const).sub
      (hβ.continuous.continuousOn.smul hB_op)
  refine eq_affineFlowMap_of_hasDerivWithinAt hB hr (fun t ht ↦ ?_)
  simpa only [← centeredAffineVel_eq_affineVel] using hX t ht

/-- Pushing forward the standard Gaussian source $\rho_0 = \mathcal{N}(0, I)$ along the time-one
flow map of `centeredAffineVel β B b` yields $\mathcal{N}(b, \Sigma_B(1))$ whenever
$(\alpha, \beta)$ is an interpolation schedule and `B` is continuous on $[0, 1]$. -/
theorem map_affineFlowMap_centeredAffine_stdGaussianSource {α β : ℝ → ℝ}
    (hsched : IsInterpSchedule α β) {B : ℝ → Matrix ι ι ℝ} (hB : ContinuousOn B (Icc 0 1))
    (b : EuclideanSpace ℝ ι) :
    (stdGaussianSource ι).map
        (affineFlowMap B (fun t ↦ deriv β t • b - β t • (B t).toEuclideanLin b) 1) =
      multivariateGaussian b (affineCov B 1 1) := by
  rcases isInterpSchedule_iff.mp hsched with ⟨_, hβ, _, _, hβ0, hβ1⟩
  let r : ℝ → EuclideanSpace ℝ ι := fun t ↦ deriv β t • b - β t • (B t).toEuclideanLin b
  have hr : ContinuousOn r (Icc 0 1) := by
    have hB_op : ContinuousOn (fun t ↦ (B t).toEuclideanLin b) (Icc 0 1) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) b).continuous.comp
        Matrix.continuous_toEuclideanCLM).comp_continuousOn hB
    exact (((hβ.continuous_deriv le_rfl).continuousOn).smul continuousOn_const).sub
      (hβ.continuous.continuousOn.smul hB_op)
  have hm : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ β s • b) ((B t).toEuclideanLin (β t • b) + r t) (Icc 0 1) t := by
    intro t _
    have hβ_diff : HasDerivAt β (deriv β t) t := (hβ.differentiable one_ne_zero t).hasDerivAt
    refine (hβ_diff.smul_const b).hasDerivWithinAt.congr_deriv ?_
    simp only [r, map_smul]; abel
  have hmean := eq_affineMean_of_hasDerivWithinAt hB hr (m₀ := 0) (by simp [hβ0]) hm 1
    (right_mem_Icc.mpr zero_le_one)
  have hshift : affineShift B r 1 = b := by
    simpa [affineMean_zero_source, hβ1] using hmean.symm
  rw [map_affineFlowMap_stdGaussianSource, hshift, affineCov_one_source]

/-- Endpoint Gaussian laws for the averaged-coefficient centered affine flows starting from
$\rho_0 = \mathcal{N}(0, I)$. -/
theorem avgAffine_endpointLaws {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {A : ℝ → ℝ → Matrix ι ι ℝ} {θ h : ℝ}
    (hAθ : ContinuousOn (A θ) (Icc 0 1)) (hAθh : ContinuousOn (A (θ + h)) (Icc 0 1))
    (μ : ℝ → EuclideanSpace ℝ ι) :
    (stdGaussianSource ι).map (affineFlowMap (avgAffineCoeff A θ h)
      (fun t ↦ deriv β t • μ θ - β t • (avgAffineCoeff A θ h t).toEuclideanLin (μ θ)) 1) =
      multivariateGaussian (μ θ) (affineCov (avgAffineCoeff A θ h) 1 1) ∧
    (stdGaussianSource ι).map (affineFlowMap (avgAffineCoeff A θ h)
      (fun t ↦ deriv β t • μ (θ + h) -
        β t • (avgAffineCoeff A θ h t).toEuclideanLin (μ (θ + h))) 1) =
      multivariateGaussian (μ (θ + h)) (affineCov (avgAffineCoeff A θ h) 1 1) :=
  ⟨map_affineFlowMap_centeredAffine_stdGaussianSource hsched
      (continuousOn_avgAffineCoeff hAθ hAθh) (μ θ),
    map_affineFlowMap_centeredAffine_stdGaussianSource hsched
      (continuousOn_avgAffineCoeff hAθ hAθh) (μ (θ + h))⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma exists_entry_bound_on_compact [Finite ι] {Kset : Set (ℝ × ℝ)} (hK : IsCompact Kset)
    {F : ℝ × ℝ → Matrix ι ι ℝ} (hF : ∀ i j, ContinuousOn (fun p ↦ F p i j) Kset) :
    ∃ B ≥ 0, ∀ p ∈ Kset, ∀ i j, |F p i j| ≤ B := by
  have := Fintype.ofFinite ι
  have hex : ∀ i j : ι, ∃ M ≥ 0, ∀ p ∈ Kset, |F p i j| ≤ M := fun i j ↦ by
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hF i j)
    refine ⟨max M₀ 0, le_max_right _ _, fun p hp ↦ ?_⟩
    simpa [Real.norm_eq_abs] using (hM₀ p hp).trans (le_max_left M₀ 0)
  choose M hM_nn hM using hex
  refine ⟨∑ i : ι, ∑ j : ι, M i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM_nn i j, fun p hp i j ↦ ?_⟩
  exact (hM i j p hp).trans <|
    (Finset.single_le_sum (fun j' _ ↦ hM_nn i j') (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hM_nn i' j')
        (Finset.mem_univ i))

private lemma continuous_matToOp_affineCov {C : ℝ → Matrix ι ι ℝ} (hC : ContinuousOn C (Icc 0 1)) :
    Continuous (fun t ↦ matToOp ι (affineCov C 1 t)) := by
  have hfun : (fun t ↦ matToOp ι (affineCov C 1 t)) = fun t ↦
      matToOp ι (affinePropagator C t) * matToOp ι (affinePropagator C t)ᵀ := by
    funext t; rw [affineCov_one_source, matToOp_mul]
  rw [hfun]
  exact (Matrix.continuous_toEuclideanCLM.comp (continuous_affinePropagator hC)).mul
    (Matrix.continuous_toEuclideanCLM.comp (continuous_affinePropagator hC).matrix_transpose)

private lemma hasDerivAt_matToOp_affineCov {C : ℝ → Matrix ι ι ℝ} (hC : ContinuousOn C (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ matToOp ι (affineCov C 1 s))
      (matToOp ι (C t) * matToOp ι (affineCov C 1 t) +
        matToOp ι (affineCov C 1 t) * matToOp ι (C t)ᵀ) t := by
  have hent : HasDerivAt (fun s i j ↦ affineCov C 1 s i j)
      (fun i j ↦ (C t * affineCov C 1 t + affineCov C 1 t * (C t)ᵀ) i j) t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
      hasDerivAt_affineCov_of_mem_Icc hC 1 ht i j
  refine ((matOpCLM ι).hasFDerivAt.comp_hasDerivAt t hent).congr_deriv ?_
  change matToOp ι (C t * affineCov C 1 t + affineCov C 1 t * (C t)ᵀ) = _
  rw [matToOp_add, matToOp_mul, matToOp_mul]

/-- Covariance stability along the averaged affine flow via Grönwall's inequality:
$\bar \Sigma_{\theta, h} - \Sigma_\theta = O(h)$ as $h \to 0$. -/
theorem affineCov_avgAffineCoeff_sub_isBigO {U : Set ℝ} (hU : IsOpen U) {θ : ℝ} (hθ : θ ∈ U)
    {A : ℝ → ℝ → Matrix ι ι ℝ}
    (hA_cont : ∀ i j, ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2 i j) (U ×ˢ Icc 0 1))
    (hA_diff : ∀ ξ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, DifferentiableAt ℝ (fun u ↦ A u t i j) ξ)
    (hA_deriv_cont : ∀ i j,
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ A u p.2 i j) p.1) (U ×ˢ Icc 0 1)) :
    ∀ i j, (fun h : ℝ ↦
      affineCov (avgAffineCoeff A θ h) 1 1 i j - affineCov (A θ) 1 1 i j) =O[𝓝 0] id := by
  obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU θ hθ
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hball_U : Metric.closedBall θ δ ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hrU
  let Kset : Set (ℝ × ℝ) := Metric.closedBall θ δ ×ˢ Icc (0 : ℝ) 1
  have hK_compact : IsCompact Kset := (isCompact_closedBall θ δ).prod isCompact_Icc
  have hK_U : Kset ⊆ U ×ˢ Icc (0 : ℝ) 1 := prod_mono hball_U Subset.rfl
  obtain ⟨B_A, hB_A_nn, hA_bound⟩ := exists_entry_bound_on_compact hK_compact
    (F := fun p ↦ A p.1 p.2) fun i j ↦ (hA_cont i j).mono hK_U
  obtain ⟨B_dA, hB_dA_nn, hdA_bound⟩ := exists_entry_bound_on_compact hK_compact
    (F := fun p ↦ Matrix.of fun i j ↦ deriv (fun u ↦ A u p.2 i j) p.1)
    fun i j ↦ (hA_deriv_cont i j).mono hK_U
  have hAθ_cont : ContinuousOn (A θ) (Icc 0 1) := continuousOn_slice_matrix hA_cont hθ
  let Q₀ : ℝ → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    fun t ↦ matToOp ι (affineCov (A θ) 1 t)
  obtain ⟨B_Q₀, hB_Q₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_matToOp_affineCov hAθ_cont).continuousOn.norm
  let B_Q : ℝ := max B_Q₀ 0
  have hB_Q_nn : 0 ≤ B_Q := le_max_right _ _
  let K : ℝ := 2 * (‖matOpCLM ι‖ * B_A)
  have hK_nn : 0 ≤ K := mul_nonneg two_pos.le (mul_nonneg (norm_nonneg (matOpCLM ι)) hB_A_nn)
  let C_cov : ℝ := 2 * B_Q * (‖matOpCLM ι‖ * (2⁻¹ * B_dA)) * Real.exp K
  have hbound : ∀ h : ℝ, |h| ≤ δ →
      ‖matToOp ι (affineCov (avgAffineCoeff A θ h) 1 1 - affineCov (A θ) 1 1)‖ ≤ C_cov * |h| := by
    intro h hh
    have hθh_ball : θ + h ∈ Metric.closedBall θ δ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hh
    have hθ_ball : θ ∈ Metric.closedBall θ δ := Metric.mem_closedBall_self hδ_pos.le
    have hAθh_cont : ContinuousOn (A (θ + h)) (Icc 0 1) :=
      continuousOn_slice_matrix hA_cont (hball_U hθh_ball)
    let B : ℝ → Matrix ι ι ℝ := avgAffineCoeff A θ h
    have hB_cont : ContinuousOn B (Icc 0 1) := continuousOn_avgAffineCoeff hAθ_cont hAθh_cont
    let Q₁ : ℝ → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
      fun t ↦ matToOp ι (affineCov B 1 t)
    let E : ℝ → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := fun t ↦ Q₁ t - Q₀ t
    let E' : ℝ → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := fun t ↦
      matToOp ι (B t) * E t + E t * matToOp ι (B t)ᵀ +
        matToOp ι (B t - A θ t) * Q₀ t + Q₀ t * matToOp ι (B t - A θ t)ᵀ
    have hE_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt E (E' t) t := fun t ht ↦ by
      refine ((hasDerivAt_matToOp_affineCov hB_cont ht).sub
        (hasDerivAt_matToOp_affineCov hAθ_cont ht)).congr_deriv ?_
      have hsub1 : matToOp ι (B t - A θ t) = matToOp ι (B t) - matToOp ι (A θ t) :=
        matToOp_sub _ _
      have hsub2 : matToOp ι (B t - A θ t)ᵀ = matToOp ι (B t)ᵀ - matToOp ι (A θ t)ᵀ := by
        rw [Matrix.transpose_sub, matToOp_sub]
      change matToOp ι (B t) * Q₁ t + Q₁ t * matToOp ι (B t)ᵀ -
          (matToOp ι (A θ t) * Q₀ t + Q₀ t * matToOp ι (A θ t)ᵀ) = E' t
      simp only [E', E, hsub1, hsub2, sub_mul, mul_sub]; abel
    have hE_cont : ContinuousOn E (Icc 0 1) :=
      ((continuous_matToOp_affineCov hB_cont).sub
        (continuous_matToOp_affineCov hAθ_cont)).continuousOn
    have hE'_cont : ContinuousOn E' (Icc 0 1) := by
      have h1 := Matrix.continuous_toEuclideanCLM.comp_continuousOn hB_cont
      have h2 := Matrix.continuous_toEuclideanCLM.comp_continuousOn (continuousOn_transpose hB_cont)
      have h3 := Matrix.continuous_toEuclideanCLM.comp_continuousOn (hB_cont.sub hAθ_cont)
      have h4 := Matrix.continuous_toEuclideanCLM.comp_continuousOn
        (continuousOn_transpose (hB_cont.sub hAθ_cont))
      have hQ₀c : ContinuousOn Q₀ (Icc 0 1) := (continuous_matToOp_affineCov hAθ_cont).continuousOn
      exact (((h1.mul hE_cont).add (hE_cont.mul h2)).add (h3.mul hQ₀c)).add (hQ₀c.mul h4)
    let c : ℝ := 2 * B_Q * (‖matOpCLM ι‖ * (2⁻¹ * B_dA * |h|))
    have hc_nn : 0 ≤ c := by positivity
    have hE'_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖E' t‖ ≤ K * ‖E t‖ + c := fun t ht ↦ by
      have hBent : ∀ i j, |B t i j| ≤ B_A := fun i j ↦ by
        simp only [B, avgAffineCoeff_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        rw [abs_mul, abs_of_nonneg (by positivity)]
        linarith [abs_add_le (A θ t i j) (A (θ + h) t i j),
          hA_bound (θ, t) ⟨hθ_ball, ht⟩ i j, hA_bound (θ + h, t) ⟨hθh_ball, ht⟩ i j]
      have hDent : ∀ i j, |B t i j - A θ t i j| ≤ 2⁻¹ * B_dA * |h| := fun i j ↦ by
        have hmvt : |A (θ + h) t i j - A θ t i j| ≤ B_dA * |h| := by
          have hmv := (convex_closedBall θ δ).norm_image_sub_le_of_norm_deriv_le
            (fun ξ hξ ↦ hA_diff ξ (hball_U hξ) t ht i j)
            (fun ξ hξ ↦ by simpa [Real.norm_eq_abs] using hdA_bound (ξ, t) ⟨hξ, ht⟩ i j)
            hθ_ball hθh_ball
          simpa [Real.norm_eq_abs, add_sub_cancel_left] using hmv
        have hstep : B t i j - A θ t i j = 2⁻¹ * (A (θ + h) t i j - A θ t i j) := by
          simp only [B, avgAffineCoeff_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
          ring
        rw [hstep, abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hmvt (by positivity)).trans_eq (by ring)
      have hB1 : ‖matToOp ι (B t)‖ ≤ ‖matOpCLM ι‖ * B_A :=
        norm_matToOp_le_of_entry_le hB_A_nn hBent
      have hB2 : ‖matToOp ι (B t)ᵀ‖ ≤ ‖matOpCLM ι‖ * B_A :=
        norm_matToOp_le_of_entry_le hB_A_nn fun i j ↦ hBent j i
      have hD1 : ‖matToOp ι (B t - A θ t)‖ ≤ ‖matOpCLM ι‖ * (2⁻¹ * B_dA * |h|) :=
        norm_matToOp_le_of_entry_le (by positivity) hDent
      have hD2 : ‖matToOp ι (B t - A θ t)ᵀ‖ ≤ ‖matOpCLM ι‖ * (2⁻¹ * B_dA * |h|) :=
        norm_matToOp_le_of_entry_le (by positivity) fun i j ↦ hDent j i
      have hQ : ‖Q₀ t‖ ≤ B_Q := by
        simpa only [Real.norm_eq_abs, abs_norm] using (hB_Q₀ t ht).trans (le_max_left B_Q₀ 0)
      have hnorm4 : ‖E' t‖ ≤ ‖matToOp ι (B t)‖ * ‖E t‖ + ‖E t‖ * ‖matToOp ι (B t)ᵀ‖ +
          ‖matToOp ι (B t - A θ t)‖ * ‖Q₀ t‖ + ‖Q₀ t‖ * ‖matToOp ι (B t - A θ t)ᵀ‖ :=
        (norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <| add_le_add
          ((norm_add_le _ _).trans <| add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          (norm_mul_le _ _)) (norm_mul_le _ _)
      linarith [hnorm4, mul_le_mul_of_nonneg_right hB1 (norm_nonneg (E t)),
        mul_le_mul_of_nonneg_left hB2 (norm_nonneg (E t)),
        mul_le_mul hD1 hQ (norm_nonneg _) (by positivity),
        mul_le_mul hQ hD2 (norm_nonneg _) hB_Q_nn,
        show K * ‖E t‖ + c = (‖matOpCLM ι‖ * B_A) * ‖E t‖ + ‖E t‖ * (‖matOpCLM ι‖ * B_A) +
          (‖matOpCLM ι‖ * (2⁻¹ * B_dA * |h|)) * B_Q +
          B_Q * (‖matOpCLM ι‖ * (2⁻¹ * B_dA * |h|)) by simp only [K, c]; ring]
    have hgron_hyp : ∀ t ∈ Icc (0 : ℝ) 1, ‖E t‖ ≤ c + K * ∫ s in (0 : ℝ)..t, ‖E s‖ := by
      intro t ht
      have hsub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
      have hu : uIcc 0 t ⊆ Icc 0 1 := by rwa [uIcc_of_le ht.1]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hE_deriv s (hu hs)) ((hE'_cont.mono hsub).intervalIntegrable_of_Icc ht.1)
      have hE0 : E 0 = 0 := by simp [E, Q₁, Q₀]
      rw [hE0, sub_zero] at hftc
      have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
        ((hE'_cont.norm.mono hsub).intervalIntegrable_of_Icc ht.1)
        (((hE_cont.norm.mono hsub).const_mul K |>.add
          continuousOn_const).intervalIntegrable_of_Icc (μ := volume) ht.1)
        fun s hs ↦ hE'_bound s (hsub hs)
      have hsplit : ∫ s in (0 : ℝ)..t, (K * ‖E s‖ + c) =
          K * (∫ s in (0 : ℝ)..t, ‖E s‖) + t * c := by
        rw [intervalIntegral.integral_add
          ((hE_cont.norm.mono hsub).const_mul K |>.intervalIntegrable_of_Icc (μ := volume) ht.1)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp [smul_eq_mul]
      change ∫ s in (0 : ℝ)..t, ‖E' s‖ ≤ ∫ s in (0 : ℝ)..t, (K * ‖E s‖ + c) at hmono
      rw [hsplit] at hmono
      linarith [hftc ▸ intervalIntegral.norm_integral_le_integral_norm ht.1, hmono,
        show t * c ≤ c by nlinarith [ht.1, ht.2, hc_nn]]
    have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hE_cont.norm hK_nn hgron_hyp 1
      (right_mem_Icc.mpr zero_le_one)
    rw [show matToOp ι (affineCov B 1 1 - affineCov (A θ) 1 1) = E 1 from matToOp_sub _ _]
    exact hgron.trans_eq (by simp only [c, C_cov, sub_zero, mul_one]; ring)
  intro i j
  refine IsBigO.of_bound C_cov (Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh ↦ ?_⟩)
  have hle : |h| ≤ δ := by simpa [dist_zero_right, Real.norm_eq_abs] using hh.le
  simpa [Real.norm_eq_abs] using (abs_entry_le_norm_toEuclideanCLM _ i j).trans (hbound h hle)

/-- **Linear Fisher Information Correspondence**: for averaged-coefficient centered affine flows
$\widetilde v_\theta^{(h)}$ and $\widetilde v_{\theta+h}^{(h)}$ generated from $\rho_0 =
\mathcal{N}(0, I)$, the endpoint Jeffreys divergence satisfies
$D_{\mathrm{J}}(\widetilde q_\theta^{(h)}, \widetilde q_{\theta+h}^{(h)}) =
J_{\mathrm{lin}}(\theta)\,h^2 + O(h^3)$ as $h \to 0$. -/
theorem avgAffine_jeffreys_sub_linearFisherInfo_isBigO {α β : ℝ → ℝ}
    (hsched : IsInterpSchedule α β) {U : Set ℝ} (hU : IsOpen U) {θ : ℝ} (hθ : θ ∈ U)
    {μ : ℝ → EuclideanSpace ℝ ι} (hμ : ContDiffOn ℝ 2 μ U) {A : ℝ → ℝ → Matrix ι ι ℝ}
    (hA_cont : ∀ i j, ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2 i j) (U ×ˢ Icc 0 1))
    (hA_diff : ∀ ξ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, DifferentiableAt ℝ (fun u ↦ A u t i j) ξ)
    (hA_deriv_cont : ∀ i j,
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ A u p.2 i j) p.1) (U ×ˢ Icc 0 1)) :
    (fun h : ℝ ↦
      (jeffreysDiv
        ((stdGaussianSource ι).map (affineFlowMap (avgAffineCoeff A θ h)
          (fun t ↦ deriv β t • μ θ - β t • (avgAffineCoeff A θ h t).toEuclideanLin (μ θ)) 1))
        ((stdGaussianSource ι).map (affineFlowMap (avgAffineCoeff A θ h)
          (fun t ↦ deriv β t • μ (θ + h) -
            β t • (avgAffineCoeff A θ h t).toEuclideanLin (μ (θ + h))) 1))).toReal -
        linearFisherInfo μ (fun ξ ↦ affineCov (A ξ) 1 1) θ * h ^ 2) =O[𝓝 0] fun h ↦ h ^ 3 := by
  have hAθ_cont : ContinuousOn (A θ) (Icc 0 1) := continuousOn_slice_matrix hA_cont hθ
  have hS_pos : (affineCov (A θ) 1 1).PosDef := posDef_affineCov hAθ_cont Matrix.PosDef.one 1
  have hmem : ∀ᶠ h in 𝓝 (0 : ℝ), θ + h ∈ U :=
    (continuous_const_add θ).continuousAt.eventually_mem (by simpa using hU.mem_nhds hθ)
  have hbarS_pos : ∀ᶠ h in 𝓝 (0 : ℝ), (affineCov (avgAffineCoeff A θ h) 1 1).PosDef :=
    hmem.mono fun h hh ↦ posDef_affineCov
      (continuousOn_avgAffineCoeff hAθ_cont (continuousOn_slice_matrix hA_cont hh))
      Matrix.PosDef.one 1
  have hshared := sharedCov_jeffreys_sub_linearFisherInfo_isBigO (S := fun ξ ↦ affineCov (A ξ) 1 1)
    hU hθ hμ hS_pos hbarS_pos
    (affineCov_avgAffineCoeff_sub_isBigO hU hθ hA_cont hA_diff hA_deriv_cont)
  refine hshared.congr' (hmem.mono fun h hh ↦ ?_) (.of_forall fun _ ↦ rfl)
  obtain ⟨hq1, hq2⟩ :=
    avgAffine_endpointLaws hsched hAθ_cont (continuousOn_slice_matrix hA_cont hh) μ
  dsimp only; rw [hq1, hq2]

/-- Limit form of the linear Fisher information correspondence for averaged-coefficient affine
flows:
$\lim_{h \to 0} D_{\mathrm{J}}(\widetilde q_\theta^{(h)}, \widetilde q_{\theta+h}^{(h)}) / h^2 =
J_{\mathrm{lin}}(\theta)$. -/
theorem tendsto_avgAffine_jeffreys_div_sq_linearFisherInfo {α β : ℝ → ℝ}
    (hsched : IsInterpSchedule α β) {U : Set ℝ} (hU : IsOpen U) {θ : ℝ} (hθ : θ ∈ U)
    {μ : ℝ → EuclideanSpace ℝ ι} (hμ : ContDiffOn ℝ 2 μ U) {A : ℝ → ℝ → Matrix ι ι ℝ}
    (hA_cont : ∀ i j, ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2 i j) (U ×ˢ Icc 0 1))
    (hA_diff : ∀ ξ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, DifferentiableAt ℝ (fun u ↦ A u t i j) ξ)
    (hA_deriv_cont : ∀ i j,
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ A u p.2 i j) p.1) (U ×ˢ Icc 0 1)) :
    Tendsto (fun h : ℝ ↦
      (jeffreysDiv
        ((stdGaussianSource ι).map (affineFlowMap (avgAffineCoeff A θ h)
          (fun t ↦ deriv β t • μ θ - β t • (avgAffineCoeff A θ h t).toEuclideanLin (μ θ)) 1))
        ((stdGaussianSource ι).map (affineFlowMap (avgAffineCoeff A θ h)
          (fun t ↦ deriv β t • μ (θ + h) -
            β t • (avgAffineCoeff A θ h t).toEuclideanLin (μ (θ + h))) 1))).toReal / h ^ 2)
      (𝓝[≠] 0) (𝓝 (linearFisherInfo μ (fun ξ ↦ affineCov (A ξ) 1 1) θ)) :=
  tendsto_div_sq_of_sub_mul_sq_isBigO
    (avgAffine_jeffreys_sub_linearFisherInfo_isBigO hsched hU hθ hμ hA_cont hA_diff hA_deriv_cont)

end LinearFisherCorrespondence

/-! ### 6. Specialization to `optAffineLin` and 2D Non-Vacuity Witness -/

section OptAffineLinFisherBridge

private def JointC1Fst (U : Set ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn f (U ×ˢ Icc 0 1) ∧
    (∀ ξ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun u ↦ f (u, t)) ξ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ f (u, p.2)) p.1) (U ×ˢ Icc 0 1)

private lemma jointC1Fst_const (U : Set ℝ) (c : ℝ) : JointC1Fst U (fun _ ↦ c) :=
  ⟨continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const c, by
    simpa only [deriv_const] using continuousOn_const⟩

private lemma jointC1Fst_snd (U : Set ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    JointC1Fst U (fun p ↦ g p.2) :=
  ⟨hg.comp continuousOn_snd fun _ hp ↦ hp.2, fun _ _ t _ ↦ differentiableAt_const (g t),
    by simpa only [deriv_const] using continuousOn_const⟩

private lemma jointC1Fst_fst {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g U) :
    JointC1Fst U (fun p ↦ g p.1) := by
  have hd_cont : ContinuousOn (deriv g) U :=
    (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen hU le_rfl)).congr fun x _ ↦ by
        simp [ContinuousLinearMap.apply, fderiv_eq_smul_deriv])
  exact ⟨hg.continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1,
    fun ξ hξ _ _ ↦ (hg.differentiableOn one_ne_zero ξ hξ).differentiableAt (hU.mem_nhds hξ),
    hd_cont.comp continuousOn_fst fun _ hp ↦ hp.1⟩

private lemma jointC1Fst_add {U : Set ℝ} {f g : ℝ × ℝ → ℝ} (hf : JointC1Fst U f)
    (hg : JointC1Fst U g) : JointC1Fst U (fun p ↦ f p + g p) :=
  ⟨hf.1.add hg.1, fun ξ hξ t ht ↦ (hf.2.1 ξ hξ t ht).add (hg.2.1 ξ hξ t ht),
    (hf.2.2.add hg.2.2).congr fun p hp ↦
      ((hf.2.1 p.1 hp.1 p.2 hp.2).hasDerivAt.add
        (hg.2.1 p.1 hp.1 p.2 hp.2).hasDerivAt).deriv⟩

private lemma jointC1Fst_mul {U : Set ℝ} {f g : ℝ × ℝ → ℝ} (hf : JointC1Fst U f)
    (hg : JointC1Fst U g) : JointC1Fst U (fun p ↦ f p * g p) :=
  ⟨hf.1.mul hg.1, fun ξ hξ t ht ↦ (hf.2.1 ξ hξ t ht).mul (hg.2.1 ξ hξ t ht),
    ((hf.2.2.mul hg.1).add (hf.1.mul hg.2.2)).congr fun p hp ↦
      ((hf.2.1 p.1 hp.1 p.2 hp.2).hasDerivAt.mul
        (hg.2.1 p.1 hp.1 p.2 hp.2).hasDerivAt).deriv⟩

private lemma jointC1Fst_sum {U : Set ℝ} {κ : Type*} (s : Finset κ) {F : κ → ℝ × ℝ → ℝ}
    (hF : ∀ k ∈ s, JointC1Fst U (F k)) : JointC1Fst U (fun p ↦ ∑ k ∈ s, F k p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jointC1Fst_const U 0
  | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact jointC1Fst_add (hF a (Finset.mem_insert_self a s))
        (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

private lemma jointC1Fst_prod {U : Set ℝ} {κ : Type*} (s : Finset κ) {F : κ → ℝ × ℝ → ℝ}
    (hF : ∀ k ∈ s, JointC1Fst U (F k)) : JointC1Fst U (fun p ↦ ∏ k ∈ s, F k p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jointC1Fst_const U 1
  | @insert a s has ih =>
      simp_rw [Finset.prod_insert has]
      exact jointC1Fst_mul (hF a (Finset.mem_insert_self a s))
        (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

private lemma jointC1Fst_inv {U : Set ℝ} {f : ℝ × ℝ → ℝ} (hf : JointC1Fst U f)
    (hne : ∀ p ∈ U ×ˢ Icc (0 : ℝ) 1, f p ≠ 0) : JointC1Fst U (fun p ↦ (f p)⁻¹) :=
  ⟨hf.1.inv₀ hne, fun ξ hξ t ht ↦ (hf.2.1 ξ hξ t ht).inv (hne (ξ, t) ⟨hξ, ht⟩),
    (hf.2.2.neg.div (hf.1.pow 2) fun p hp ↦ pow_ne_zero 2 (hne p hp)).congr fun p hp ↦
      ((hf.2.1 p.1 hp.1 p.2 hp.2).hasDerivAt.inv (hne p hp)).deriv⟩

private lemma jointC1Fst_det {U : Set ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ × ℝ → Matrix ι ι ℝ} (hM : ∀ i j, JointC1Fst U (fun p ↦ M p i j)) :
    JointC1Fst U (fun p ↦ (M p).det) := by
  have heq : (fun p ↦ (M p).det) =
      fun p ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ k : ι, M p (σ k) k := by
    funext p; rw [Matrix.det_apply']
  rw [heq]
  exact jointC1Fst_sum Finset.univ fun σ _ ↦
    jointC1Fst_mul (jointC1Fst_const U _) (jointC1Fst_prod Finset.univ fun k _ ↦ hM (σ k) k)

private lemma jointC1Fst_matrix_inv {U : Set ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ × ℝ → Matrix ι ι ℝ} (hM : ∀ i j, JointC1Fst U (fun p ↦ M p i j))
    (hunit : ∀ p ∈ U ×ˢ Icc (0 : ℝ) 1, IsUnit (M p)) (i j : ι) :
    JointC1Fst U (fun p ↦ (M p)⁻¹ i j) := by
  have hdet_ne : ∀ p ∈ U ×ˢ Icc (0 : ℝ) 1, (M p).det ≠ 0 := fun p hp ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp (hunit p hp)).ne_zero
  have hadj : JointC1Fst U (fun p ↦ (M p).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    refine jointC1Fst_det fun k l ↦ ?_
    by_cases hk : k = j
    · subst hk
      simpa only [Matrix.updateRow_self] using jointC1Fst_const U ((Pi.single i (1 : ℝ) : ι → ℝ) l)
    · simpa only [Matrix.updateRow_apply, hk, ↓reduceIte] using hM k l
  have hinv_eq : (fun p ↦ (M p)⁻¹ i j) = fun p ↦ (M p).det⁻¹ * (M p).adjugate i j := by
    funext p; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact jointC1Fst_mul (jointC1Fst_inv (jointC1Fst_det hM) hdet_ne) hadj

private lemma jointC1Fst_optAffineLin {α β : ℝ → ℝ} (hsched : IsInterpSchedule α β)
    {U : Set ℝ} (hU : IsOpen U) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ℝ → Matrix ι ι ℝ} (hS_cd : ∀ i j, ContDiffOn ℝ 1 (fun ξ ↦ S ξ i j) U)
    (hunit : ∀ ξ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (affinePathCov α β (S ξ) t)) (i j : ι) :
    JointC1Fst U (fun p ↦ optAffineLin α β (S p.1) p.2 i j) := by
  have hcov : ∀ a b, JointC1Fst U (fun p ↦ affinePathCov α β (S p.1) p.2 a b) := fun a b ↦ by
    simp_rw [affinePathCov_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact jointC1Fst_add
      (jointC1Fst_mul (jointC1Fst_snd U (hsched.continuous_left.pow 2).continuousOn)
        (jointC1Fst_const U ((1 : Matrix ι ι ℝ) a b)))
      (jointC1Fst_mul (jointC1Fst_snd U (hsched.continuous_right.pow 2).continuousOn)
        (jointC1Fst_fst hU (hS_cd a b)))
  have hcross : ∀ a b, JointC1Fst U (fun p ↦ affinePathCrossCov α β (S p.1) p.2 a b) :=
      fun a b ↦ by
    simp_rw [affinePathCrossCov_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact jointC1Fst_add
      (jointC1Fst_mul (jointC1Fst_snd U
        (hsched.continuous_left.mul hsched.continuous_deriv_left).continuousOn)
        (jointC1Fst_const U ((1 : Matrix ι ι ℝ) a b)))
      (jointC1Fst_mul (jointC1Fst_snd U
        (hsched.continuous_right.mul hsched.continuous_deriv_right).continuousOn)
        (jointC1Fst_fst hU (hS_cd a b)))
  have hinv := jointC1Fst_matrix_inv hcov fun p hp ↦ hunit p.1 hp.1 p.2 hp.2
  simp_rw [optAffineLin_apply, Matrix.mul_apply]
  exact jointC1Fst_sum Finset.univ fun k _ ↦ jointC1Fst_mul (hcross i k) (hinv k j)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Linear Fisher Information Correspondence (Proposition A.8 for optimal local affine drifts)**:
under the setup of Proposition A.7 with $C^2$ mean $\mu_\xi$, positive-definite $C^2$ covariance
$S_\xi$ whose path covariance `affinePathCov α β (S ξ) t` is invertible on $[0, 1]$, and
coefficient-averaged drift $\bar A_{\theta, h, t} = \frac{1}{2}(A_{\theta, t}^\star +
A_{\theta+h, t}^\star)$ where $A_{\xi, t}^\star = \mathrm{optAffineLin}(\alpha, \beta, S_\xi)(t)$,
the endpoint Jeffreys divergence satisfies
$D_{\mathrm{J}}(\widetilde q_\theta^{(h)}, \widetilde q_{\theta+h}^{(h)}) =
J_{\mathrm{lin}}(\theta)\,h^2 + O(h^3)$ as $h \to 0$. -/
theorem optAffineLin_jeffreys_sub_linearFisherInfo_isBigO {α β : ℝ → ℝ}
    (hsched : IsInterpSchedule α β) {U : Set ℝ} (hU : IsOpen U) {θ : ℝ} (hθ : θ ∈ U)
    {μ : ℝ → EuclideanSpace ℝ ι} (hμ : ContDiffOn ℝ 2 μ U) {S : ℝ → Matrix ι ι ℝ}
    (hS_cd : ∀ i j, ContDiffOn ℝ 2 (fun ξ ↦ S ξ i j) U)
    (hS_pos : ∀ ξ ∈ U, (S ξ).PosDef)
    (hunit : ∀ ξ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (affinePathCov α β (S ξ) t)) :
    (fun h : ℝ ↦
      (jeffreysDiv
        ((stdGaussianSource ι).map
          (affineFlowMap (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h)
            (fun t ↦ deriv β t • μ θ - β t •
              (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h t).toEuclideanLin (μ θ)) 1))
        ((stdGaussianSource ι).map
          (affineFlowMap (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h)
            (fun t ↦ deriv β t • μ (θ + h) - β t •
              (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h t).toEuclideanLin (μ (θ + h)))
            1))).toReal -
        linearFisherInfo μ S θ * h ^ 2) =O[𝓝 0] fun h ↦ h ^ 3 := by
  rcases isInterpSchedule_iff.mp hsched with ⟨_, _, _, hα1, _, hβ1⟩
  have hj := fun i j ↦ jointC1Fst_optAffineLin hsched hU
    (fun a b ↦ (hS_cd a b).of_le one_le_two) hunit i j
  have hbase := avgAffine_jeffreys_sub_linearFisherInfo_isBigO hsched hU hθ hμ
    (A := fun ξ ↦ optAffineLin α β (S ξ)) (fun i j ↦ (hj i j).1) (fun ξ hξ t ht i j ↦
      (hj i j).2.1 ξ hξ t ht) (fun i j ↦ (hj i j).2.2)
  have hcov : affineCov (optAffineLin α β (S θ)) 1 1 = S θ := by
    rw [affineCov_optAffineLin_one hsched (hS_pos θ hθ).isHermitian (hunit θ hθ)
      (right_mem_Icc.mpr zero_le_one), affinePathCov_apply, hα1, hβ1]
    simp
  simpa only [linearFisherInfo_def, hcov] using hbase

/-- Limit form of Proposition A.8 for averaged `optAffineLin` drifts:
$\lim_{h \to 0} D_{\mathrm{J}}(\widetilde q_\theta^{(h)}, \widetilde q_{\theta+h}^{(h)}) / h^2 =
J_{\mathrm{lin}}(\theta)$. -/
theorem tendsto_optAffineLin_jeffreys_div_sq_linearFisherInfo {α β : ℝ → ℝ}
    (hsched : IsInterpSchedule α β) {U : Set ℝ} (hU : IsOpen U) {θ : ℝ} (hθ : θ ∈ U)
    {μ : ℝ → EuclideanSpace ℝ ι} (hμ : ContDiffOn ℝ 2 μ U) {S : ℝ → Matrix ι ι ℝ}
    (hS_cd : ∀ i j, ContDiffOn ℝ 2 (fun ξ ↦ S ξ i j) U)
    (hS_pos : ∀ ξ ∈ U, (S ξ).PosDef)
    (hunit : ∀ ξ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (affinePathCov α β (S ξ) t)) :
    Tendsto (fun h : ℝ ↦
      (jeffreysDiv
        ((stdGaussianSource ι).map
          (affineFlowMap (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h)
            (fun t ↦ deriv β t • μ θ - β t •
              (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h t).toEuclideanLin (μ θ)) 1))
        ((stdGaussianSource ι).map
          (affineFlowMap (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h)
            (fun t ↦ deriv β t • μ (θ + h) - β t •
              (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h t).toEuclideanLin (μ (θ + h)))
            1))).toReal / h ^ 2)
      (𝓝[≠] 0) (𝓝 (linearFisherInfo μ S θ)) :=
  tendsto_div_sq_of_sub_mul_sq_isBigO
    (optAffineLin_jeffreys_sub_linearFisherInfo_isBigO hsched hU hθ hμ hS_cd hS_pos hunit)

/-- Convenience specialization of `optAffineLin_jeffreys_sub_linearFisherInfo_isBigO` deriving path
invertibility from non-vanishing schedule condition $\forall t \in [0, 1], \alpha_t \neq 0 \lor
\beta_t \neq 0$. -/
theorem optAffineLin_jeffreys_sub_linearFisherInfo_isBigO_of_ne_zero {α β : ℝ → ℝ}
    (hsched : IsInterpSchedule α β) (hne : ∀ t ∈ Icc (0 : ℝ) 1, α t ≠ 0 ∨ β t ≠ 0)
    {U : Set ℝ} (hU : IsOpen U) {θ : ℝ} (hθ : θ ∈ U) {μ : ℝ → EuclideanSpace ℝ ι}
    (hμ : ContDiffOn ℝ 2 μ U) {S : ℝ → Matrix ι ι ℝ}
    (hS_cd : ∀ i j, ContDiffOn ℝ 2 (fun ξ ↦ S ξ i j) U) (hS_pos : ∀ ξ ∈ U, (S ξ).PosDef) :
    (fun h : ℝ ↦
      (jeffreysDiv
        ((stdGaussianSource ι).map
          (affineFlowMap (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h)
            (fun t ↦ deriv β t • μ θ - β t •
              (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h t).toEuclideanLin (μ θ)) 1))
        ((stdGaussianSource ι).map
          (affineFlowMap (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h)
            (fun t ↦ deriv β t • μ (θ + h) - β t •
              (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h t).toEuclideanLin (μ (θ + h)))
            1))).toReal -
        linearFisherInfo μ S θ * h ^ 2) =O[𝓝 0] fun h ↦ h ^ 3 :=
  optAffineLin_jeffreys_sub_linearFisherInfo_isBigO hsched hU hθ hμ hS_cd hS_pos
    fun ξ hξ t ht ↦ (posDef_affinePathCov_of_ne_zero (hS_pos ξ hξ) (hne t ht)).isUnit

/-- Joint 2D non-vacuity witness for Proposition A.7 and Proposition A.8 (`optAffineLin` averaging):
exhibits an open neighborhood $U = (-1, 1)$, linear interpolation schedule, smooth mean curve
$\mu(\xi) = (\xi, \xi^2)$, and stimulus-varying positive-definite covariance $S(\xi) =
\mathrm{diag}(2 + \xi, 1 + \xi^2)$ satisfying all hypotheses jointly, with
$J_{\mathrm{lin}}(0) = \frac{1}{2} < \frac{5}{8} = J_{\mathrm{Gauss}}(0)$. -/
theorem exists_linearFisher_optAffineLin_fin_two :
    ∃ (U : Set ℝ) (θ : ℝ) (α β : ℝ → ℝ) (μ : ℝ → EuclideanSpace ℝ (Fin 2))
      (S : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      IsOpen U ∧ θ ∈ U ∧ IsInterpSchedule α β ∧ ContDiffOn ℝ 2 μ U ∧
      (∀ i j, ContDiffOn ℝ 2 (fun ξ ↦ S ξ i j) U) ∧
      (∀ ξ ∈ U, (S ξ).PosDef) ∧
      (∀ ξ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (affinePathCov α β (S ξ) t)) ∧
      linearFisherInfo μ S θ = 2⁻¹ ∧
      gaussianFisherInfo μ S θ = 5 / 8 ∧
      ((fun h : ℝ ↦
        (jeffreysDiv
          ((stdGaussianSource (Fin 2)).map
            (affineFlowMap (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h)
              (fun t ↦ deriv β t • μ θ - β t •
                (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h t).toEuclideanLin (μ θ))
              1))
          ((stdGaussianSource (Fin 2)).map
            (affineFlowMap (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h)
              (fun t ↦ deriv β t • μ (θ + h) - β t •
                (avgAffineCoeff (fun ξ ↦ optAffineLin α β (S ξ)) θ h t).toEuclideanLin (μ (θ + h)))
              1))).toReal -
          linearFisherInfo μ S θ * h ^ 2) =O[𝓝 0] fun h ↦ h ^ 3) := by
  let U : Set ℝ := Ioo (-1 : ℝ) 1
  let α : ℝ → ℝ := fun t ↦ 1 - t
  let β : ℝ → ℝ := fun t ↦ t
  let μ : ℝ → EuclideanSpace ℝ (Fin 2) := fun ξ ↦
    ξ • EuclideanSpace.single (0 : Fin 2) 1 + (ξ ^ 2) • EuclideanSpace.single (1 : Fin 2) 1
  let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ξ ↦ Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 2 + ξ else 1 + ξ ^ 2
  have hθ : (0 : ℝ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hμ : ContDiff ℝ 2 μ :=
    (contDiff_id.smul contDiff_const).add ((contDiff_id.pow 2).smul contDiff_const)
  have hS_cd : ∀ i j : Fin 2, ContDiff ℝ 2 (fun ξ ↦ S ξ i j) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [S, Matrix.diagonal_apply] <;> norm_num <;>
      fun_prop
  have hS_pos : ∀ ξ ∈ U, (S ξ).PosDef := fun ξ hξ ↦ Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i
    · dsimp; linarith [hξ.1]
    · dsimp; nlinarith [sq_nonneg ξ]
  have hunit : ∀ ξ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (affinePathCov α β (S ξ) t) :=
    fun ξ hξ t _ ↦ (posDef_affinePathCov_of_ne_zero (hS_pos ξ hξ) (by
      by_contra h; push Not at h; simp only [α, β] at h; linarith)).isUnit
  have hdμ : deriv μ 0 = EuclideanSpace.single (0 : Fin 2) 1 := by
    have h1 : HasDerivAt (fun ξ : ℝ ↦ ξ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h2 : HasDerivAt (fun ξ : ℝ ↦ (ξ ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (0 : EuclideanSpace ℝ (Fin 2)) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hadd : HasDerivAt μ (EuclideanSpace.single (0 : Fin 2) 1) 0 := by
      simpa only [add_zero] using h1.fun_add h2
    exact hadd.deriv
  have hS0 : S 0 = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS0_inv : (S 0)⁻¹ = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (2⁻¹ : ℝ) else 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hS0, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hdS0 : matrixDeriv S 0 = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0 := by
    ext i j; fin_cases i <;> fin_cases j
    · have h : HasDerivAt (fun ξ : ℝ ↦ S ξ 0 0) 1 0 := by
        simpa [S] using (hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
      simpa [matrixDeriv_apply] using h.deriv
    · simp [matrixDeriv_apply, S]
    · simp [matrixDeriv_apply, S]
    · have h : HasDerivAt (fun ξ : ℝ ↦ S ξ 1 1) 0 0 := by
        simpa [S] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_pow 2 (0 : ℝ))
      simpa [matrixDeriv_apply] using h.deriv
  have hlin : linearFisherInfo μ S 0 = 2⁻¹ := by
    rw [linearFisherInfo_def, hdμ, hS0_inv]
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, PiLp.single_apply]
  have hgauss : gaussianFisherInfo μ S 0 = 5 / 8 := by
    rw [gaussianFisherInfo_def, ← linearFisherInfo_def, hlin, hS0_inv, hdS0]
    simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    norm_num
  refine ⟨U, 0, α, β, μ, S, isOpen_Ioo, hθ, isInterpSchedule_linear, hμ.contDiffOn,
    fun i j ↦ (hS_cd i j).contDiffOn, hS_pos, hunit, hlin, hgauss,
    optAffineLin_jeffreys_sub_linearFisherInfo_isBigO isInterpSchedule_linear isOpen_Ioo hθ
      hμ.contDiffOn (fun i j ↦ (hS_cd i j).contDiffOn) hS_pos hunit⟩

end OptAffineLinFisherBridge

end Papers.arxiv_2609_31544
