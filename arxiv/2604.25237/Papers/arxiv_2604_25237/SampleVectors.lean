module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Shulman, "Generalized Local
   Polynomial Regression with Decomposed Context-Aware Kernels", arXiv:2604.25237 (v1),
   https://arxiv.org/abs/2604.25237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2604_25237.PopulationTarget
public import Papers.arxiv_2604_25237.ScaledBasis
public import Papers.arxiv_2604_25237.KernelAsymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Generalized Context-Aware LPR: Sample Score and Taylor Remainder Vectors

This module formalizes the sample-indexed score vector `sampleScoreVec` (`T_n^ξ`) and Taylor
remainder vector `sampleTaylorVec` (`T_n^R`) and establishes their `L²(P)` membership, mean,
covariance, and variance asymptotics under standard Lean axioms for `arXiv:2604.25237v1`.

## Main declarations

- `Papers.arxiv_2604_25237.sampleScoreVec`, `Papers.arxiv_2604_25237.sampleTaylorVec`:
  sample-indexed score vector `T_n^ξ` and Taylor remainder vector `T_n^R`.
- `Papers.arxiv_2604_25237.eventually_integrable_sampleScoreVec_of_localL1`,
  `Papers.arxiv_2604_25237.eventually_expect_sampleScoreVec_eq_zero_of_localL1`,
  `Papers.arxiv_2604_25237.eventually_memLp_sampleScoreVec`,
  `Papers.arxiv_2604_25237.eventually_expect_sampleScoreVec_eq_zero`,
  `Papers.arxiv_2604_25237.tendsto_cov_sampleScoreVec`,
  `Papers.arxiv_2604_25237.isLittleO_cov_sampleScoreVec`:
  sharp local-`L¹` and `L²` integrability, zero expectation, and `(n |det H_n|)⁻¹` covariance
  asymptotics of `T_n^ξ`.
- `Papers.arxiv_2604_25237.eventually_memLp_sampleTaylorVec`,
  `Papers.arxiv_2604_25237.isBigO_expect_sampleTaylorVec`,
  `Papers.arxiv_2604_25237.isBigO_expect_sq_sampleTaylorVec`,
  `Papers.arxiv_2604_25237.isLittleO_var_sampleTaylorVec`:
  `O(‖H_n‖^{p+1})` expectation bound, `O(‖H_n‖^{2(p+1)})` second-moment bound, and
  `o((n |det H_n|)⁻¹)` variance decay of `T_n^R`.

## Source correspondence

- Section 5.2 Proposition 1 (`gclpr.tex:425-455`) and Appendix A.3
  (`gclpr.tex:913-950`)
- Section 5.2 Proposition 2 (`gclpr.tex:459-480`) and Appendix A.4
  (`gclpr.tex:952-1023`)

-/

public section

namespace Papers.arxiv_2604_25237

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped BigOperators Matrix NNReal ENNReal

/-! ### Canonical definitions and public API -/

/-- Sample-indexed scaled score vector `T_n^ξ(x★)` built from context-weighted residuals
`ξ_i = Y_i - m_W(Z_i; x★)`. -/
noncomputable def sampleScoreVec {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ)
    (xStar : 𝒳) (n : ℕ) (ω : Ω) : MultiIndex d p → ℝ :=
  𝒟.scaledVec p (H n) xStar (fun i : Fin n ↦ X i ω)
    (fun i : Fin n ↦ Y i ω - 𝒟.smoothedMean κ xStar (𝒟.chart (X i ω)))

lemma sampleScoreVec_def {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ)
    (xStar : 𝒳) (n : ℕ) (ω : Ω) :
    sampleScoreVec p 𝒟 κ H X Y xStar n ω =
      𝒟.scaledVec p (H n) xStar (fun i : Fin n ↦ X i ω)
        (fun i : Fin n ↦ Y i ω - 𝒟.smoothedMean κ xStar (𝒟.chart (X i ω))) := by rfl

@[simp]
lemma sampleScoreVec_apply {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ)
    (xStar : 𝒳) (n : ℕ) (ω : Ω) (α : MultiIndex d p) :
    sampleScoreVec p 𝒟 κ H X Y xStar n ω α =
      ((n : ℝ) * |(H n).det|)⁻¹ *
        ∑ i : Fin n,
          𝒟.baseKernel (applyMatrix (H n)⁻¹ (𝒟.chart (X i ω) - 𝒟.chart xStar)) *
            𝒟.contextWeight xStar (X i ω) *
            monomialBasis d p (applyMatrix (H n)⁻¹ (𝒟.chart (X i ω) - 𝒟.chart xStar)) α *
            (Y i ω - 𝒟.smoothedMean κ xStar (𝒟.chart (X i ω))) := by
  rw [sampleScoreVec_def, DecomposedKernel.scaledVec_apply]

/-- Sample-indexed scaled Taylor remainder vector `T_n^R(x★)` built from the degree-`p` Taylor
approximation error of `m_W(·; x★)` at `z = ψ_0(x★)`. -/
noncomputable def sampleTaylorVec {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (X : ℕ → Ω → 𝒳)
    (xStar : 𝒳) (n : ℕ) (ω : Ω) : MultiIndex d p → ℝ :=
  𝒟.scaledVec p (H n) xStar (fun i : Fin n ↦ X i ω)
    (fun i : Fin n ↦
      𝒟.smoothedMean κ xStar (𝒟.chart (X i ω)) -
        localPoly (𝒟.chart xStar) (𝒟.chart (X i ω))
          (taylorPolyCoeff d p (𝒟.smoothedMean κ xStar) (𝒟.chart xStar)))

lemma sampleTaylorVec_def {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (X : ℕ → Ω → 𝒳)
    (xStar : 𝒳) (n : ℕ) (ω : Ω) :
    sampleTaylorVec p 𝒟 κ H X xStar n ω =
      𝒟.scaledVec p (H n) xStar (fun i : Fin n ↦ X i ω)
        (fun i : Fin n ↦
          𝒟.smoothedMean κ xStar (𝒟.chart (X i ω)) -
            localPoly (𝒟.chart xStar) (𝒟.chart (X i ω))
              (taylorPolyCoeff d p (𝒟.smoothedMean κ xStar) (𝒟.chart xStar))) := by rfl

@[simp]
lemma sampleTaylorVec_apply {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (X : ℕ → Ω → 𝒳)
    (xStar : 𝒳) (n : ℕ) (ω : Ω) (α : MultiIndex d p) :
    sampleTaylorVec p 𝒟 κ H X xStar n ω α =
      ((n : ℝ) * |(H n).det|)⁻¹ *
        ∑ i : Fin n,
          𝒟.baseKernel (applyMatrix (H n)⁻¹ (𝒟.chart (X i ω) - 𝒟.chart xStar)) *
            𝒟.contextWeight xStar (X i ω) *
            monomialBasis d p (applyMatrix (H n)⁻¹ (𝒟.chart (X i ω) - 𝒟.chart xStar)) α *
            (𝒟.smoothedMean κ xStar (𝒟.chart (X i ω)) -
              localPoly (𝒟.chart xStar) (𝒟.chart (X i ω))
                (taylorPolyCoeff d p (𝒟.smoothedMean κ xStar) (𝒟.chart xStar))) := by
  rw [sampleTaylorVec_def, DecomposedKernel.scaledVec_apply]

/-! ### Private analytical and probabilistic helpers -/

private lemma continuous_monomialBasis {d p : ℕ} (α : MultiIndex d p) :
    Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦ monomialBasis d p t α) := by
  simp_rw [monomialBasis_apply]
  exact continuous_finsetProd Finset.univ fun j _ ↦ ((EuclideanSpace.proj j).continuous).pow _

private lemma measurable_applyMatrix_sub {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℝ) :
    Measurable fun u : EuclideanSpace ℝ (Fin d) ↦ applyMatrix H⁻¹ (u - z) := by
  have h1 : Continuous (applyMatrix H⁻¹) := by
    simpa only [applyMatrix_def] using (Matrix.toEuclideanLin H⁻¹).continuous_of_finiteDimensional
  exact (h1.comp (continuous_id.sub continuous_const)).measurable

private lemma measurable_localPoly_const {d p : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (β : MultiIndex d p → ℝ) : Measurable (fun u ↦ localPoly z u β) := by
  have hCont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ localPoly z u β) := by
    simp only [localPoly_def, dotProduct, monomialBasis_def]; fun_prop
  exact hCont.measurable

private lemma measurable_residualMoment {𝒳 : Type*} [MeasurableSpace 𝒳]
    {d J : ℕ} {𝒞 Η : Fin J → Type*} (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)) [IsSFiniteKernel κ]
    {xStar : 𝒳} (hW : Measurable (𝒟.contextWeight xStar)) :
    Measurable (𝒟.residualMoment κ xStar) := by
  let F : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ := fun u xy ↦
    (𝒟.contextWeight xStar xy.1) ^ 2 * (xy.2 - 𝒟.smoothedMean κ xStar u) ^ 2
  have hF : Measurable (Function.uncurry F) :=
    ((hW.comp (measurable_fst.comp measurable_snd)).pow_const 2).mul
      (((measurable_snd.comp measurable_snd).sub
        ((𝒟.measurable_smoothedMean κ hW).comp measurable_fst)).pow_const 2)
  have hInt := (hF.stronglyMeasurable.integral_kernel_prod_right (κ := κ)).measurable
  rwa [show (fun x ↦ ∫ y, F x y ∂κ x) = 𝒟.residualMoment κ xStar from by
    ext x; rw [DecomposedKernel.residualMoment_apply]] at hInt

private noncomputable def applyMatrixHomeo {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsUnit H.det) : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun := applyMatrix H
  invFun := applyMatrix H⁻¹
  left_inv := applyMatrix_inv_cancel_left hH
  right_inv := applyMatrix_inv_cancel_right hH
  continuous_toFun := by
    simpa only [applyMatrix_def] using (Matrix.toEuclideanLin H).continuous_of_finiteDimensional
  continuous_invFun := by
    simpa only [applyMatrix_def] using (Matrix.toEuclideanLin H⁻¹).continuous_of_finiteDimensional

private lemma map_applyMatrix_vol {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsUnit H.det) :
    Measure.map (applyMatrix H) volume =
      ENNReal.ofReal |H.det|⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hDet : LinearMap.det (Matrix.toEuclideanLin H) = H.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hDetNe : LinearMap.det (Matrix.toEuclideanLin H) ≠ 0 := by rw [hDet]; exact hH.ne_zero
  have hMap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hDetNe
  rwa [← applyMatrix_def H, hDet, abs_inv] at hMap

private lemma integrable_rescaled_compose' {d : ℕ} {Ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΨ : Integrable Ψ volume) {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsUnit H.det)
    (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u ↦ Ψ (applyMatrix H⁻¹ (u - z))) volume := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    { toFun := fun t ↦ z + applyMatrix H t
      invFun := fun u ↦ applyMatrix H⁻¹ (u - z)
      left_inv := fun t ↦ by simp [applyMatrix_inv_cancel_left hH]
      right_inv := fun u ↦ by simp [applyMatrix_inv_cancel_right hH]
      continuous_toFun := continuous_const.add (applyMatrixHomeo hH).continuous
      continuous_invFun :=
        (applyMatrixHomeo hH).symm.continuous.comp (continuous_id.sub continuous_const) }
  have hMapVol : Measure.map e volume =
      ENNReal.ofReal |H.det|⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hMeasMat : Measurable (applyMatrix H) := (applyMatrixHomeo hH).continuous.measurable
    have hMeasAdd : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ z + v) := measurable_const_add z
    have he : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        (fun v ↦ z + v) ∘ applyMatrix H := rfl
    rw [he, ← Measure.map_map hMeasAdd hMeasMat, map_applyMatrix_vol hH,
      Measure.map_smul _ hMeasAdd.aemeasurable, map_add_left_eq_self]
  have hComp : (fun u ↦ Ψ (applyMatrix H⁻¹ (u - z))) ∘ e.toMeasurableEquiv = Ψ := by
    ext t; exact congrArg Ψ (e.left_inv t)
  have hMapInt : Integrable (fun u ↦ Ψ (applyMatrix H⁻¹ (u - z))) (Measure.map e volume) := by
    change Integrable (fun u ↦ Ψ (applyMatrix H⁻¹ (u - z)))
      (Measure.map e.toMeasurableEquiv volume)
    rw [integrable_map_equiv, hComp]; exact hΨ
  rw [hMapVol] at hMapInt
  have hPos : (0 : ℝ≥0∞) < ENNReal.ofReal |H.det|⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr hH.ne_zero))
  have hSmul := hMapInt.smul_measure (ENNReal.inv_ne_top.mpr hPos.ne')
  rwa [← smul_assoc, smul_eq_mul, ENNReal.inv_mul_cancel hPos.ne' ENNReal.ofReal_ne_top,
    one_smul] at hSmul

private lemma eventually_rescaled_support_subset' {d : ℕ}
    {H : ℕ → Matrix (Fin d) (Fin d) ℝ} (z : EuclideanSpace ℝ (Fin d)) {R r : ℝ}
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hH_det : ∀ n, IsUnit (H n).det)
    (hH_norm : Tendsto (fun n ↦ bandwidthOpNorm (H n)) atTop (𝓝 0))
    (hSupp : ∀ t, R < ‖t‖ → Ψ t = 0) (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ u, u ∉ Metric.closedBall z r → Ψ (applyMatrix (H n)⁻¹ (u - z)) = 0 := by
  have hR1 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine (hH_norm.eventually (gt_mem_nhds (div_pos hr hR1))).mono fun n hn u hu ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hu
  set t := applyMatrix (H n)⁻¹ (u - z)
  refine hSupp t ?_
  by_contra! ht
  have h1 : ‖u - z‖ = ‖applyMatrix (H n) t‖ := by
    simp only [t, applyMatrix_inv_cancel_right (hH_det n)]
  have h2 := (norm_applyMatrix_le (H n) t).trans
    (mul_le_mul_of_nonneg_left (ht.trans (le_max_left R 1)) (bandwidthOpNorm_nonneg (H n)))
  have h3 : bandwidthOpNorm (H n) * max R 1 < r := by
    simpa [div_mul_cancel₀ r hR1.ne'] using mul_lt_mul_of_pos_right hn hR1
  linarith

private lemma exists_local_fZ_bound' {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {d p J : ℕ} {𝒞 Η : Fin J → Type*} {P : Measure Ω}
    {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ}
    {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)}
    {fZ : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : 𝒳}
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar) :
    ∃ r > 0, ∃ B ≥ 0, ∃ U, IsOpen U ∧ 𝒟.chart xStar ∈ U ∧ ContinuousOn fZ U ∧
      (∀ u ∈ U, Integrable (fun xy ↦ xy.2 * 𝒟.contextWeight xStar xy.1) (κ u)) ∧
      ContDiffOn ℝ ((p + 1 : ℕ) : WithTop ℕ∞) (𝒟.smoothedMean κ xStar) U ∧
      Metric.closedBall (𝒟.chart xStar) r ⊆ U ∧
      ∀ u ∈ Metric.closedBall (𝒟.chart xStar) r, fZ u ≤ B := by
  rcases hData.exists_local_smooth with ⟨U, hU_open, hzU, hfZ_cont, hIntU, hSmooth⟩
  rcases Metric.isOpen_iff.mp hU_open (𝒟.chart xStar) hzU with ⟨δ, hδ, hBall⟩
  have hSub := (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hBall
  rcases (isCompact_closedBall (𝒟.chart xStar) (δ / 2)).bddAbove_image
      (hfZ_cont.mono hSub) with ⟨C, hC⟩
  exact ⟨δ / 2, half_pos hδ, max C 0, le_max_right C 0, U, hU_open, hzU, hfZ_cont,
    hIntU, hSmooth, hSub, fun u hu ↦ (hC ⟨u, hu, rfl⟩).trans (le_max_left C 0)⟩

private lemma eventually_integrable_rescaled_dep
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {d p J : ℕ} {𝒞 Η : Fin J → Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ}
    {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)}
    [IsMarkovKernel κ] {fZ : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : 𝒳}
    {H : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hSupp : HasCompactSupport 𝒟.baseKernel)
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hΨ_meas : Measurable Ψ)
    (hΨ_int : Integrable Ψ volume) (hΨ_vanish : ∀ t, 𝒟.baseKernel t = 0 → Ψ t = 0)
    {g : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    {r Bf Bg : ℝ} (hr : 0 < r) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hfZ_bdd : ∀ u ∈ Metric.closedBall (𝒟.chart xStar) r, fZ u ≤ Bf)
    (hg_int : ∀ u ∈ Metric.closedBall (𝒟.chart xStar) r, Integrable (g u) (κ u))
    (hg_bdd : ∀ u ∈ Metric.closedBall (𝒟.chart xStar) r, ∫ xy, |g u xy| ∂(κ u) ≤ Bg) :
    ∀ᶠ n in atTop, Integrable (fun ω ↦
      Ψ (applyMatrix (H n)⁻¹ (𝒟.chart (X₀ ω) - 𝒟.chart xStar)) *
        g (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω)) P := by
  rcases exists_norm_bound_of_hasCompactSupport hSupp with ⟨R, _, hZero⟩
  have hEvSupp := eventually_rescaled_support_subset' (𝒟.chart xStar) Ψ hK.isUnit_det_H
    hK.tendsto_opNorm_zero (fun t ht ↦ hΨ_vanish t (hZero t ht)) hr
  let μZ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.withDensity fun u ↦ ENNReal.ofReal (fZ u)
  have hProbZ : IsProbabilityMeasure μZ :=
    (hData.hasLaw_Z.isProbabilityMeasure_iff).mp inferInstance
  have hLawProd := hData.hasLaw_Z.prodMk_of_hasCondDistrib hData.hasCondDistrib
  refine hEvSupp.mono fun n hSupp_u ↦ ?_
  let Φ : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ := fun u xy ↦
    Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) * g u xy
  have hMeasProd : Measurable (Function.uncurry Φ) :=
    (hΨ_meas.comp ((measurable_applyMatrix_sub (𝒟.chart xStar) (H n)).comp measurable_fst)).mul
      hg_meas
  have hIntProd : Integrable (Function.uncurry Φ) (μZ ⊗ₘ κ) := by
    rw [Measure.integrable_compProd_iff hMeasProd.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun u ↦ ?_, ?_⟩
    · by_cases hu : u ∈ Metric.closedBall (𝒟.chart xStar) r
      · dsimp only [Function.uncurry, Φ]; exact (hg_int u hu).const_mul _
      · have hZeroFn : (fun xy : 𝒳 × ℝ ↦ Function.uncurry Φ (u, xy)) = 0 := by
          ext xy; simp [Φ, hSupp_u u hu]
        exact hZeroFn ▸ integrable_zero _ _ _
    · have hμZ : μZ = volume.withDensity fun u ↦ ((Real.toNNReal (fZ u) : ℝ≥0) : ℝ≥0∞) := rfl
      rw [hμZ, integrable_withDensity_iff_integrable_coe_smul hData.measurable_fZ.real_toNNReal]
      have hBddVol := (integrable_rescaled_compose' hΨ_int.abs (hK.isUnit_det_H n)
        (𝒟.chart xStar)).const_mul (Bf * Bg)
      refine hBddVol.mono ?_ (Eventually.of_forall fun u ↦ ?_)
      · refine (hData.measurable_fZ.real_toNNReal.coe_nnreal_real.smul ?_).aestronglyMeasurable
        exact (hMeasProd.stronglyMeasurable.norm.integral_kernel_prod_right).measurable
      · rw [smul_eq_mul, Real.coe_toNNReal (fZ u) (hData.fZ_nonneg u), Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hData.fZ_nonneg u), abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg hBf hBg) (abs_nonneg _))]
        by_cases hu : u ∈ Metric.closedBall (𝒟.chart xStar) r
        · have hInner : ∫ xy, ‖Function.uncurry Φ (u, xy)‖ ∂(κ u) ≤
              Bg * |Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar))| := by
            have hEqNorm : (fun xy : 𝒳 × ℝ ↦ ‖Function.uncurry Φ (u, xy)‖) =
                fun xy ↦ |Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar))| * |g u xy| := by
              ext xy; simp [Φ, Real.norm_eq_abs]
            rw [hEqNorm, integral_const_mul, mul_comm Bg]
            exact mul_le_mul_of_nonneg_left (hg_bdd u hu) (abs_nonneg _)
          calc
            fZ u * ∫ xy, ‖Function.uncurry Φ (u, xy)‖ ∂(κ u) ≤ Bf * (Bg * _) :=
              mul_le_mul (hfZ_bdd u hu) hInner (integral_nonneg fun _ ↦ norm_nonneg _) hBf
            _ = Bf * Bg * _ := by ring
        · have hZeroInt : ∫ xy, ‖Function.uncurry Φ (u, xy)‖ ∂(κ u) = 0 := by
            dsimp only [Function.uncurry, Φ]; simp [hSupp_u u hu]
          rw [hZeroInt, mul_zero]; exact mul_nonneg (mul_nonneg hBf hBg) (abs_nonneg _)
  exact hLawProd.integrable_comp hIntProd

private lemma integrable_monomial_baseKernel {d p : ℕ}
    {K₀ : EuclideanSpace ℝ (Fin d) → ℝ} {H : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsEuclideanKernelRegular p K₀ H) (hSupp : HasCompactSupport K₀)
    (α : MultiIndex d p) :
    Integrable (fun t ↦ monomialBasis d p t α * K₀ t) volume ∧
      Integrable (fun t ↦ (monomialBasis d p t α * K₀ t) ^ 2) volume := by
  have h1 := (hK.integrable_norm_pow_mul hSupp α.degree).1
  have h2 := (hK.integrable_norm_pow_mul hSupp (2 * α.degree)).2
  have hM1 : Measurable (fun t ↦ monomialBasis d p t α * K₀ t) :=
    (continuous_monomialBasis α).measurable.mul hK.measurable_K₀
  have hM2 : Measurable (fun t ↦ (monomialBasis d p t α * K₀ t) ^ 2) := hM1.pow_const 2
  refine ⟨h1.mono hM1.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_),
    h2.mono hM2.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)⟩
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg_K₀ t),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg t) _) (hK.nonneg_K₀ t))]
    exact mul_le_mul_of_nonneg_right (abs_monomialBasis_le t α) (hK.nonneg_K₀ t)
  · rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg t) _) (sq_nonneg _)), mul_pow]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) (abs_monomialBasis_le t α) 2
    rw [sq_abs, ← pow_mul, mul_comm α.degree 2] at hpow
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

private lemma covariance_iid_sample_sum {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {d p J : ℕ} {𝒞 Η : Fin J → Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ}
    {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)}
    {fZ : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : 𝒳}
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    {φ₁ φ₂ : 𝒳 × ℝ → ℝ} (hφ₁_meas : Measurable φ₁) (hφ₂_meas : Measurable φ₂)
    (hφ₁_mem : MemLp (fun ω ↦ φ₁ (X₀ ω, Y₀ ω)) 2 P)
    (hφ₂_mem : MemLp (fun ω ↦ φ₂ (X₀ ω, Y₀ ω)) 2 P)
    (n : ℕ) (c : ℝ) :
    cov[fun ω ↦ c * ∑ i : Fin n, φ₁ (X i ω, Y i ω),
        fun ω ↦ c * ∑ j : Fin n, φ₂ (X j ω, Y j ω); P] =
      c ^ 2 * (n : ℝ) * cov[fun ω ↦ φ₁ (X₀ ω, Y₀ ω), fun ω ↦ φ₂ (X₀ ω, Y₀ ω); P] := by
  let U : Fin n → Ω → ℝ := fun i ω ↦ φ₁ (X i ω, Y i ω)
  let V : Fin n → Ω → ℝ := fun j ω ↦ φ₂ (X j ω, Y j ω)
  have hMemU : ∀ i : Fin n, MemLp (U i) 2 P := fun i ↦ by
    have hm : Measurable (U i) :=
      hφ₁_meas.comp ((hData.measurable_X i).prodMk (hData.measurable_Y i))
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    exact (((hData.iid_ident i).comp (hφ₁_meas.pow_const 2)).integrable_iff).mpr
      ((memLp_two_iff_integrable_sq hφ₁_mem.aestronglyMeasurable).mp hφ₁_mem)
  have hMemV : ∀ j : Fin n, MemLp (V j) 2 P := fun j ↦ by
    have hm : Measurable (V j) :=
      hφ₂_meas.comp ((hData.measurable_X j).prodMk (hData.measurable_Y j))
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    exact (((hData.iid_ident j).comp (hφ₂_meas.pow_const 2)).integrable_iff).mpr
      ((memLp_two_iff_integrable_sq hφ₂_mem.aestronglyMeasurable).mp hφ₂_mem)
  have hCovZero : ∀ i j : Fin n, i ≠ j → cov[U i, V j; P] = 0 := fun i j hij ↦
    ((hData.iid_indep.indepFun (Fin.val_ne_of_ne hij)).comp hφ₁_meas hφ₂_meas).covariance_eq_zero
      (hMemU i) (hMemV j)
  have hCovEq : ∀ i : Fin n,
      cov[U i, V i; P] = cov[fun ω ↦ φ₁ (X₀ ω, Y₀ ω), fun ω ↦ φ₂ (X₀ ω, Y₀ ω); P] := fun i ↦ by
    rw [covariance_eq_sub (hMemU i) (hMemV i), covariance_eq_sub hφ₁_mem hφ₂_mem]
    have h1 : ∫ ω, U i ω ∂P = ∫ ω, φ₁ (X₀ ω, Y₀ ω) ∂P :=
      ((hData.iid_ident i).comp hφ₁_meas).integral_eq
    have h2 : ∫ ω, V i ω ∂P = ∫ ω, φ₂ (X₀ ω, Y₀ ω) ∂P :=
      ((hData.iid_ident i).comp hφ₂_meas).integral_eq
    have h12 : ∫ ω, U i ω * V i ω ∂P = ∫ ω, φ₁ (X₀ ω, Y₀ ω) * φ₂ (X₀ ω, Y₀ ω) ∂P :=
      ((hData.iid_ident i).comp (hφ₁_meas.mul hφ₂_meas)).integral_eq
    simp_rw [Pi.mul_apply, h12, h1, h2]
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_left hMemU (memLp_finsetSum Finset.univ fun j _ ↦ hMemV j)]
  have hInner : ∀ i : Fin n, cov[U i, fun ω ↦ ∑ j : Fin n, V j ω; P] =
      cov[fun ω ↦ φ₁ (X₀ ω, Y₀ ω), fun ω ↦ φ₂ (X₀ ω, Y₀ ω); P] := fun i ↦ by
    rw [covariance_fun_sum_right hMemV (hMemU i),
      Finset.sum_eq_single i (fun j _ hji ↦ hCovZero i j hji.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      hCovEq i]
  simp_rw [hInner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma isLittleO_sub_inv_mul_of_tendsto_mul {α : Type*} {l : Filter α}
    {f g : α → ℝ} {L : ℝ} (hg_top : Tendsto g l atTop)
    (hLim : Tendsto (fun n ↦ g n * f n) l (𝓝 L)) :
    (fun n ↦ f n - (g n)⁻¹ * L) =o[l] (fun n ↦ (g n)⁻¹) := by
  have hEq : ∀ᶠ n in l, (f n - (g n)⁻¹ * L) / (g n)⁻¹ = g n * f n - L :=
    (hg_top.eventually_gt_atTop 0).mono fun n hn ↦ by field_simp [hn.ne']
  rw [Asymptotics.isLittleO_iff_tendsto' ((hg_top.eventually_gt_atTop 0).mono fun n hn h0 ↦
    absurd (inv_eq_zero.mp h0) hn.ne')]
  refine Tendsto.congr' (hEq.mono fun n hn ↦ hn.symm) ?_
  simpa using hLim.sub (tendsto_const_nhds (x := L))

/-! ### Score vector `sampleScoreVec` moments and covariance -/

private noncomputable def scoreTerm {𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)) (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : 𝒳) (α : MultiIndex d p) (xy : 𝒳 × ℝ) : ℝ :=
  𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart xy.1 - 𝒟.chart xStar)) *
    𝒟.contextWeight xStar xy.1 *
    monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart xy.1 - 𝒟.chart xStar)) α *
    (xy.2 - 𝒟.smoothedMean κ xStar (𝒟.chart xy.1))

private lemma measurable_scoreTerm {𝒳 : Type*} [MeasurableSpace 𝒳] {d p J : ℕ}
    {𝒞 Η : Fin J → Type*} {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η}
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)) {xStar : 𝒳}
    (hChart : Measurable 𝒟.chart) (hK₀ : Measurable 𝒟.baseKernel)
    (hW : Measurable (𝒟.contextWeight xStar)) (Hn : Matrix (Fin d) (Fin d) ℝ)
    (α : MultiIndex d p) :
    Measurable (scoreTerm p 𝒟 κ Hn xStar α) := by
  have hLin : Measurable (fun xy : 𝒳 × ℝ ↦ applyMatrix Hn⁻¹ (𝒟.chart xy.1 - 𝒟.chart xStar)) :=
    (measurable_applyMatrix_sub (𝒟.chart xStar) Hn).comp (hChart.comp measurable_fst)
  exact (((hK₀.comp hLin).mul (hW.comp measurable_fst)).mul
    ((continuous_monomialBasis α).measurable.comp hLin)).mul
    (measurable_snd.sub ((𝒟.measurable_smoothedMean κ hW).comp (hChart.comp measurable_fst)))

section ScoreVectorAsymptotics

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {d p J : ℕ}
  {𝒞 Η : Fin J → Type*} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ}
  {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)}
  [IsMarkovKernel κ] {fZ : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : 𝒳}
  {H : ℕ → Matrix (Fin d) (Fin d) ℝ}

omit [IsProbabilityMeasure P] in
private lemma integrable_contextWeight_of_ctx
    (hCtx : IsContextKernelRegularAt 𝒟 κ xStar) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun xy : 𝒳 × ℝ ↦ 𝒟.contextWeight xStar xy.1) (κ u) := by
  rcases hCtx.exists_weight_bound with ⟨Wbar, _, hW_bdd⟩
  exact (integrable_const Wbar).mono'
    (hCtx.measurable_weight.comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun xy ↦ by
      rw [Real.norm_of_nonneg (hW_bdd xStar xy.1).1]; exact (hW_bdd xStar xy.1).2)

omit [IsProbabilityMeasure P] in
lemma IsResidualMomentRegularAt.exists_local_abs_bound
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hRes : IsResidualMomentRegularAt 𝒟 κ xStar) :
    ∃ U₁ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U₁ ∧ 𝒟.chart xStar ∈ U₁ ∧
      ∃ B₁ ≥ 0, ∀ u ∈ U₁,
        ∫ xy : 𝒳 × ℝ, |(xy.2 - 𝒟.smoothedMean κ xStar u) *
          𝒟.contextWeight xStar xy.1| ∂(κ u) ≤ B₁ := by
  rcases hData.exists_local_smooth with ⟨U₀, hU₀_open, hzU₀, _, hIntU, _⟩
  rcases hRes.exists_local_bound with ⟨U₂, hU₂_open, hzU₂, hResInt, Bν, hBν, hResBdd⟩
  refine ⟨U₀ ∩ U₂, hU₀_open.inter hU₂_open, ⟨hzU₀, hzU₂⟩, (Bν + 1) / 2, by positivity, ?_⟩
  intro u ⟨hu₀, hu₂⟩
  have hW_int : Integrable (fun xy : 𝒳 × ℝ ↦ 𝒟.contextWeight xStar xy.1) (κ u) :=
    integrable_contextWeight_of_ctx hCtx u
  have hg₁_int : Integrable
      (fun xy : 𝒳 × ℝ ↦ (xy.2 - 𝒟.smoothedMean κ xStar u) * 𝒟.contextWeight xStar xy.1)
      (κ u) := by
    have hEq : (fun xy : 𝒳 × ℝ ↦
        (xy.2 - 𝒟.smoothedMean κ xStar u) * 𝒟.contextWeight xStar xy.1) =
        fun xy : 𝒳 × ℝ ↦
          xy.2 * 𝒟.contextWeight xStar xy.1 -
            𝒟.smoothedMean κ xStar u * 𝒟.contextWeight xStar xy.1 := by ext xy; ring
    rw [hEq]; exact (hIntU u hu₀).sub (hW_int.const_mul _)
  have hDom : Integrable (fun xy : 𝒳 × ℝ ↦
      ((𝒟.contextWeight xStar xy.1) ^ 2 * (xy.2 - 𝒟.smoothedMean κ xStar u) ^ 2 + 1) / 2)
      (κ u) := ((hResInt u hu₂).add (integrable_const 1)).div_const 2
  have hLe := integral_mono hg₁_int.abs hDom fun xy ↦ by
    have hsq : 0 ≤ (|(xy.2 - 𝒟.smoothedMean κ xStar u) * 𝒟.contextWeight xStar xy.1| - 1) ^ 2 :=
      sq_nonneg _
    rw [sub_sq, sq_abs] at hsq
    have hring : ((xy.2 - 𝒟.smoothedMean κ xStar u) * 𝒟.contextWeight xStar xy.1) ^ 2 =
        (𝒟.contextWeight xStar xy.1) ^ 2 * (xy.2 - 𝒟.smoothedMean κ xStar u) ^ 2 := by ring
    linarith
  rw [integral_div, integral_add (hResInt u hu₂) (integrable_const 1),
    ← DecomposedKernel.residualMoment_apply, integral_const, probReal_univ, one_smul] at hLe
  linarith [hResBdd u hu₂]

private lemma eventually_integrable_scoreTerm_of_localL1
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel)
    (hLocal : ∃ U₁ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U₁ ∧ 𝒟.chart xStar ∈ U₁ ∧
      ∃ B₁ ≥ 0, ∀ u ∈ U₁,
        ∫ xy : 𝒳 × ℝ, |(xy.2 - 𝒟.smoothedMean κ xStar u) *
          𝒟.contextWeight xStar xy.1| ∂(κ u) ≤ B₁)
    (α : MultiIndex d p) :
    ∀ᶠ n in atTop, Integrable (fun ω ↦ scoreTerm p 𝒟 κ (H n) xStar α (X₀ ω, Y₀ ω)) P := by
  rcases exists_local_fZ_bound' hData with
    ⟨r₁, hr₁, B₁, hB₁, U, hU_open, hzU, _, hIntU, _, hSub₁, hfZ_bdd⟩
  rcases hLocal with ⟨U₁, hU₁_open, hzU₁, Bν, hBν, hAbsBdd⟩
  rcases Metric.isOpen_iff.mp hU₁_open (𝒟.chart xStar) hzU₁ with ⟨r₂, hr₂, hBall₂⟩
  let r : ℝ := min r₁ (r₂ / 2)
  have hr : 0 < r := lt_min hr₁ (half_pos hr₂)
  have hr_sub₁ : Metric.closedBall (𝒟.chart xStar) r ⊆ U :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hSub₁
  have hr_sub₂ : Metric.closedBall (𝒟.chart xStar) r ⊆ U₁ :=
    (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans
      ((Metric.closedBall_subset_ball (half_lt_self hr₂)).trans hBall₂)
  let Ψ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ monomialBasis d p t α * 𝒟.baseKernel t
  have hΨ₁_meas : Measurable Ψ₁ :=
    (continuous_monomialBasis α).measurable.mul hK.measurable_K₀
  let g₁ : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ := fun u xy ↦
    (xy.2 - 𝒟.smoothedMean κ xStar u) * 𝒟.contextWeight xStar xy.1
  have hg₁_meas : Measurable (Function.uncurry g₁) :=
    ((measurable_snd.comp measurable_snd).sub
      ((𝒟.measurable_smoothedMean κ hCtx.measurable_weight).comp measurable_fst)).mul
      (hCtx.measurable_weight.comp (measurable_fst.comp measurable_snd))
  have hg₁_int : ∀ u ∈ Metric.closedBall (𝒟.chart xStar) r, Integrable (g₁ u) (κ u) := by
    intro u hu
    have hW_int : Integrable (fun xy : 𝒳 × ℝ ↦ 𝒟.contextWeight xStar xy.1) (κ u) :=
      integrable_contextWeight_of_ctx hCtx u
    have hEq : g₁ u = fun xy : 𝒳 × ℝ ↦
        xy.2 * 𝒟.contextWeight xStar xy.1 -
          𝒟.smoothedMean κ xStar u * 𝒟.contextWeight xStar xy.1 := by ext xy; ring
    rw [hEq]; exact (hIntU u (hr_sub₁ hu)).sub (hW_int.const_mul _)
  have hEv1 := eventually_integrable_rescaled_dep hData hK hSupp hΨ₁_meas
    (integrable_monomial_baseKernel hK hSupp α).1
    (fun t ht ↦ by simp only [Ψ₁, ht, mul_zero]) hg₁_meas hr hB₁ hBν
    (fun u hu ↦ hfZ_bdd u (Metric.closedBall_subset_closedBall (min_le_left _ _) hu))
    hg₁_int (fun u hu ↦ hAbsBdd u (hr_sub₂ hu))
  refine hEv1.mono fun n h1 ↦ ?_
  have hEq1 : (fun ω ↦ scoreTerm p 𝒟 κ (H n) xStar α (X₀ ω, Y₀ ω)) =
      fun ω ↦ Ψ₁ (applyMatrix (H n)⁻¹ (𝒟.chart (X₀ ω) - 𝒟.chart xStar)) *
        g₁ (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω) := by
    ext ω; simp only [scoreTerm, Ψ₁, g₁]; ring
  exact hEq1 ▸ h1

private lemma eventually_memLp_scoreTerm
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (α : MultiIndex d p) :
    ∀ᶠ n in atTop,
      Integrable (fun ω ↦ scoreTerm p 𝒟 κ (H n) xStar α (X₀ ω, Y₀ ω)) P ∧
      MemLp (fun ω ↦ scoreTerm p 𝒟 κ (H n) xStar α (X₀ ω, Y₀ ω)) 2 P := by
  have hEv1 := eventually_integrable_scoreTerm_of_localL1 hData hK hCtx hSupp
    (hRes.exists_local_abs_bound hData hCtx) α
  rcases exists_local_fZ_bound' hData with
    ⟨r₁, hr₁, B₁, hB₁, U, hU_open, hzU, _, _, _, hSub₁, hfZ_bdd⟩
  rcases hRes.exists_local_bound with ⟨U₁, hU₁_open, hzU₁, hResInt, Bν, hBν, hResBdd⟩
  rcases Metric.isOpen_iff.mp hU₁_open (𝒟.chart xStar) hzU₁ with ⟨r₂, hr₂, hBall₂⟩
  let r : ℝ := min r₁ (r₂ / 2)
  have hr : 0 < r := lt_min hr₁ (half_pos hr₂)
  have hr_sub₂ : Metric.closedBall (𝒟.chart xStar) r ⊆ U₁ :=
    (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans
      ((Metric.closedBall_subset_ball (half_lt_self hr₂)).trans hBall₂)
  let Ψ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ monomialBasis d p t α * 𝒟.baseKernel t
  have hΨ₁_meas : Measurable Ψ₁ :=
    (continuous_monomialBasis α).measurable.mul hK.measurable_K₀
  let Ψ₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ (monomialBasis d p t α * 𝒟.baseKernel t) ^ 2
  have hΨ₂_meas : Measurable Ψ₂ := hΨ₁_meas.pow_const 2
  let g₂ : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ := fun u xy ↦
    (𝒟.contextWeight xStar xy.1) ^ 2 * (xy.2 - 𝒟.smoothedMean κ xStar u) ^ 2
  have hg₂_meas : Measurable (Function.uncurry g₂) :=
    ((hCtx.measurable_weight.comp (measurable_fst.comp measurable_snd)).pow_const 2).mul
      (((measurable_snd.comp measurable_snd).sub
        ((𝒟.measurable_smoothedMean κ hCtx.measurable_weight).comp measurable_fst)).pow_const 2)
  have hEv2 := eventually_integrable_rescaled_dep hData hK hSupp hΨ₂_meas
    (integrable_monomial_baseKernel hK hSupp α).2
    (fun t ht ↦ by simp only [Ψ₂, ht, mul_zero, zero_pow two_ne_zero])
    hg₂_meas hr hB₁ hBν
    (fun u hu ↦ hfZ_bdd u (Metric.closedBall_subset_closedBall (min_le_left _ _) hu))
    (fun u hu ↦ hResInt u (hr_sub₂ hu))
    (fun u hu ↦ by
      have hEq : (fun xy ↦ |g₂ u xy|) = g₂ u := by
        ext xy; exact abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      rw [hEq, ← DecomposedKernel.residualMoment_apply]
      exact hResBdd u (hr_sub₂ hu))
  refine (hEv1.and hEv2).mono fun n ⟨h1, h2⟩ ↦ ?_
  have hMeasT : Measurable fun ω ↦ scoreTerm p 𝒟 κ (H n) xStar α (X₀ ω, Y₀ ω) :=
    (measurable_scoreTerm κ hData.measurable_chart hK.measurable_K₀ hCtx.measurable_weight
      (H n) α).comp (hData.measurable_X₀.prodMk hData.measurable_Y₀)
  refine ⟨h1, ?_⟩
  rw [memLp_two_iff_integrable_sq hMeasT.aestronglyMeasurable]
  exact h2.congr (Eventually.of_forall fun ω ↦ by simp only [scoreTerm, Ψ₂, g₂]; ring)

/-- For all sufficiently large `n`, every coordinate of `sampleScoreVec` is `L¹(P)`-integrable
under local `L¹` residual boundedness alone (without second moments or continuity of `ν`). -/
theorem eventually_integrable_sampleScoreVec_of_localL1
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel)
    (hLocal : ∃ U₁ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U₁ ∧ 𝒟.chart xStar ∈ U₁ ∧
      ∃ B₁ ≥ 0, ∀ u ∈ U₁,
        ∫ xy : 𝒳 × ℝ, |(xy.2 - 𝒟.smoothedMean κ xStar u) *
          𝒟.contextWeight xStar xy.1| ∂(κ u) ≤ B₁) :
    ∀ᶠ n in atTop, ∀ α, Integrable (fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω α) P := by
  rw [eventually_all]
  intro α
  refine (eventually_integrable_scoreTerm_of_localL1 hData hK hCtx hSupp hLocal α).mono
    fun n hInt₀ ↦ ?_
  have hφ_meas := measurable_scoreTerm κ hData.measurable_chart hK.measurable_K₀
    hCtx.measurable_weight (H n) α
  have hTerm : ∀ i : Fin n,
      Integrable (fun ω ↦ scoreTerm p 𝒟 κ (H n) xStar α (X i ω, Y i ω)) P := fun i ↦
    ((hData.iid_ident i).comp hφ_meas).integrable_iff.mpr hInt₀
  have hEq : (fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω α) =
      fun ω ↦ ((n : ℝ) * |(H n).det|)⁻¹ *
        ∑ i : Fin n, scoreTerm p 𝒟 κ (H n) xStar α (X i ω, Y i ω) := by
    ext ω; simp only [sampleScoreVec_apply, scoreTerm]
  rw [hEq]
  exact (integrable_finsetSum Finset.univ fun i _ ↦ hTerm i).const_mul _

/-- For all sufficiently large `n`, every coordinate of `sampleScoreVec` belongs to `L²(P)`. -/
theorem eventually_memLp_sampleScoreVec
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar) :
    ∀ᶠ n in atTop, ∀ α, MemLp (fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω α) 2 P := by
  rw [eventually_all]
  intro α
  refine (eventually_memLp_scoreTerm hData hK hCtx hSupp hRes α).mono fun n ⟨_, hMem₀⟩ ↦ ?_
  have hφ_meas := measurable_scoreTerm κ hData.measurable_chart hK.measurable_K₀
    hCtx.measurable_weight (H n) α
  have hTerm : ∀ i : Fin n,
      MemLp (fun ω ↦ scoreTerm p 𝒟 κ (H n) xStar α (X i ω, Y i ω)) 2 P := fun i ↦ by
    have hm : Measurable fun ω ↦ scoreTerm p 𝒟 κ (H n) xStar α (X i ω, Y i ω) :=
      hφ_meas.comp ((hData.measurable_X i).prodMk (hData.measurable_Y i))
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    exact (((hData.iid_ident i).comp (hφ_meas.pow_const 2)).integrable_iff).mpr
      ((memLp_two_iff_integrable_sq hMem₀.aestronglyMeasurable).mp hMem₀)
  have hEq : (fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω α) =
      fun ω ↦ ((n : ℝ) * |(H n).det|)⁻¹ *
        ∑ i : Fin n, scoreTerm p 𝒟 κ (H n) xStar α (X i ω, Y i ω) := by
    ext ω; simp only [sampleScoreVec_apply, scoreTerm]
  rw [hEq]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hTerm i).const_mul _

/-- For all sufficiently large `n`, `𝔼[T_n^ξ(x★)] = 0` under local `L¹` residual boundedness
alone (without second moments or continuity of `ν`). -/
theorem eventually_expect_sampleScoreVec_eq_zero_of_localL1
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel)
    (hLocal : ∃ U₁ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U₁ ∧ 𝒟.chart xStar ∈ U₁ ∧
      ∃ B₁ ≥ 0, ∀ u ∈ U₁,
        ∫ xy : 𝒳 × ℝ, |(xy.2 - 𝒟.smoothedMean κ xStar u) *
          𝒟.contextWeight xStar xy.1| ∂(κ u) ≤ B₁) :
    ∀ᶠ n in atTop, ∀ α, ∫ ω, sampleScoreVec p 𝒟 κ H X Y xStar n ω α ∂P = 0 := by
  rw [eventually_all]
  intro α
  rcases exists_local_fZ_bound' hData with ⟨r, hr, _, _, _, _, _, _, hIntU, _, hSubU, _⟩
  rcases exists_norm_bound_of_hasCompactSupport hSupp with ⟨R, _, hZero⟩
  rcases hCtx.exists_weight_bound with ⟨Wbar, _, hW_bdd⟩
  let Ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ monomialBasis d p t α * 𝒟.baseKernel t
  have hEvSupp := eventually_rescaled_support_subset' (R := R) (𝒟.chart xStar) Ψ hK.isUnit_det_H
    hK.tendsto_opNorm_zero (fun t ht ↦ by simp only [Ψ, hZero t ht, mul_zero]) hr
  have hEvInt := eventually_integrable_scoreTerm_of_localL1 hData hK hCtx hSupp hLocal α
  refine ((hEvSupp.and hEvInt).and (eventually_ge_atTop 1)).mono
    fun n ⟨⟨hSupp_u, hInt₀⟩, hn1⟩ ↦ ?_
  let Φ : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ := fun u xy ↦
    Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) *
      ((xy.2 - 𝒟.smoothedMean κ xStar u) * 𝒟.contextWeight xStar xy.1)
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    ((continuous_monomialBasis α).measurable.mul hK.measurable_K₀ |>.comp
      ((measurable_applyMatrix_sub (𝒟.chart xStar) (H n)).comp measurable_fst)).mul
      (((measurable_snd.comp measurable_snd).sub
        ((𝒟.measurable_smoothedMean κ hCtx.measurable_weight).comp measurable_fst)).mul
        (hCtx.measurable_weight.comp (measurable_fst.comp measurable_snd)))
  have hInt₀' : Integrable (fun ω ↦ Φ (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω)) P :=
    hInt₀.congr (Eventually.of_forall fun ω ↦ by simp only [scoreTerm, Φ, Ψ]; ring)
  have hSample := fun i : Fin n ↦ hData.integral_sample_eq hΦ_meas hInt₀' i
  have hPerm : ∀ ω, sampleScoreVec p 𝒟 κ H X Y xStar n ω α =
      ((n : ℝ) * |(H n).det|)⁻¹ * ∑ i : Fin n, Φ (𝒟.chart (X i ω)) (X i ω, Y i ω) := fun ω ↦ by
    simp only [sampleScoreVec_apply, Φ, Ψ]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hPerm]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hSample i).2.1]
  have hInnerZero : ∀ u, ∫ xy, Φ u xy ∂(κ u) = 0 := fun u ↦ by
    by_cases hu : u ∈ Metric.closedBall (𝒟.chart xStar) r
    · have hEq : (fun xy : 𝒳 × ℝ ↦ Φ u xy) = fun xy ↦
          Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) *
            ((xy.2 - 𝒟.smoothedMean κ xStar u) * 𝒟.contextWeight xStar xy.1) := rfl
      rw [hEq, integral_const_mul]
      have hW_int : Integrable (fun xy : 𝒳 × ℝ ↦ 𝒟.contextWeight xStar xy.1) (κ u) :=
        integrable_contextWeight_of_ctx hCtx u
      rw [𝒟.condWeightedResidual_integral_eq_zero_of_nonneg κ
        (fun x' ↦ (hW_bdd xStar x').1) hW_int (hIntU u (hSubU hu)), mul_zero]
    · simp [Φ, hSupp_u u hu]
  simp_rw [fun i ↦ (hSample i).2.2, hInnerZero, zero_mul, integral_zero,
    Finset.sum_const_zero, mul_zero]

/-- For all sufficiently large `n`, `𝔼[T_n^ξ(x★)] = 0` identically. -/
theorem eventually_expect_sampleScoreVec_eq_zero
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar) :
    ∀ᶠ n in atTop, ∀ α, ∫ ω, sampleScoreVec p 𝒟 κ H X Y xStar n ω α ∂P = 0 :=
  eventually_expect_sampleScoreVec_eq_zero_of_localL1 hData hK hCtx hSupp
    (hRes.exists_local_abs_bound hData hCtx)

/-- Asymptotic covariance limit of `sampleScoreVec`:
`(n |det H_n|) cov(T_n^ξ(α), T_n^ξ(γ)) → f_Z(z) ν_{x★}(z) Ω_0(α, γ)`. -/
theorem tendsto_cov_sampleScoreVec
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (α γ : MultiIndex d p) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * |(H n).det| *
        cov[fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω α,
          fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω γ; P])
      atTop (𝓝 (fZ (𝒟.chart xStar) * 𝒟.residualMoment κ xStar (𝒟.chart xStar) *
        kernelSqMomentMatrix d p 𝒟.baseKernel α γ)) := by
  rcases exists_local_fZ_bound' hData with
    ⟨r₁, hr₁, B₁, hB₁, U, hU_open, hzU, hfZ_cont, _, _, hSub₁, hfZ_bdd⟩
  rcases hRes.exists_local_bound with ⟨U₁, hU₁_open, hzU₁, hResInt, Bν, hBν, hResBdd⟩
  rcases Metric.isOpen_iff.mp hU₁_open (𝒟.chart xStar) hzU₁ with ⟨r₂, hr₂, hBall₂⟩
  rcases exists_norm_bound_of_hasCompactSupport hSupp with ⟨R, _, hZero⟩
  let r : ℝ := min r₁ (r₂ / 2)
  have hr : 0 < r := lt_min hr₁ (half_pos hr₂)
  have hr_sub₂ : Metric.closedBall (𝒟.chart xStar) r ⊆ U₁ :=
    (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans
      ((Metric.closedBall_subset_ball (half_lt_self hr₂)).trans hBall₂)
  let Ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦
    monomialBasis d p t α * monomialBasis d p t γ * (𝒟.baseKernel t) ^ 2
  have hΨ_meas : Measurable Ψ :=
    (((continuous_monomialBasis α).measurable.mul
      (continuous_monomialBasis γ).measurable).mul (hK.measurable_K₀.pow_const 2))
  let g₂ : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ := fun u xy ↦
    (𝒟.contextWeight xStar xy.1) ^ 2 * (xy.2 - 𝒟.smoothedMean κ xStar u) ^ 2
  have hg₂_meas : Measurable (Function.uncurry g₂) :=
    ((hCtx.measurable_weight.comp (measurable_fst.comp measurable_snd)).pow_const 2).mul
      (((measurable_snd.comp measurable_snd).sub
        ((𝒟.measurable_smoothedMean κ hCtx.measurable_weight).comp measurable_fst)).pow_const 2)
  have hEvCross := eventually_integrable_rescaled_dep hData hK hSupp hΨ_meas (hK.integrable_Ω₀ α γ)
    (fun t ht ↦ by simp only [Ψ, ht, zero_pow two_ne_zero, mul_zero])
    hg₂_meas hr hB₁ hBν
    (fun u hu ↦ hfZ_bdd u (Metric.closedBall_subset_closedBall (min_le_left _ _) hu))
    (fun u hu ↦ hResInt u (hr_sub₂ hu))
    (fun u hu ↦ by
      have hEq : (fun xy ↦ |g₂ u xy|) = g₂ u := by
        ext xy; exact abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      rw [hEq, ← DecomposedKernel.residualMoment_apply]
      exact hResBdd u (hr_sub₂ hu))
  have hEv1 := eventually_memLp_scoreTerm hData hK hCtx hSupp hRes α
  have hEv2 := eventually_memLp_scoreTerm hData hK hCtx hSupp hRes γ
  have hEvZero := eventually_expect_sampleScoreVec_eq_zero hData hK hCtx hSupp hRes
  have hEvEq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * |(H n).det| *
          cov[fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω α,
            fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω γ; P] =
        ∫ u, |(H n).det|⁻¹ * Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) *
          (fZ u * 𝒟.residualMoment κ xStar u) := by
    refine (((hEvCross.and hEv1).and hEv2).and (hEvZero.and (eventually_ge_atTop 1))).mono
      fun n ⟨⟨⟨hIntCross, _, hMem₁⟩, _, hMem₂⟩, hZeroE, hn1⟩ ↦ ?_
    have hφ₁_meas := measurable_scoreTerm κ hData.measurable_chart hK.measurable_K₀
      hCtx.measurable_weight (H n) α
    have hφ₂_meas := measurable_scoreTerm κ hData.measurable_chart hK.measurable_K₀
      hCtx.measurable_weight (H n) γ
    have hEqS₁ : (fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω α) =
        fun ω ↦ ((n : ℝ) * |(H n).det|)⁻¹ *
          ∑ i : Fin n, scoreTerm p 𝒟 κ (H n) xStar α (X i ω, Y i ω) := by
      ext ω; simp only [sampleScoreVec_apply, scoreTerm]
    have hEqS₂ : (fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω γ) =
        fun ω ↦ ((n : ℝ) * |(H n).det|)⁻¹ *
          ∑ i : Fin n, scoreTerm p 𝒟 κ (H n) xStar γ (X i ω, Y i ω) := by
      ext ω; simp only [sampleScoreVec_apply, scoreTerm]
    rw [hEqS₁, hEqS₂, covariance_iid_sample_sum hData hφ₁_meas hφ₂_meas hMem₁ hMem₂ n
      (((n : ℝ) * |(H n).det|)⁻¹)]
    have hMeanZero₁ : ∫ ω, scoreTerm p 𝒟 κ (H n) xStar α (X₀ ω, Y₀ ω) ∂P = 0 := by
      have hSum := hZeroE α
      rw [hEqS₁, integral_const_mul] at hSum
      have hInt : ∀ i : Fin n,
          Integrable (fun ω ↦ scoreTerm p 𝒟 κ (H n) xStar α (X i ω, Y i ω)) P := fun i ↦
        (((hData.iid_ident i).comp hφ₁_meas).integrable_iff).mpr (hMem₁.integrable one_le_two)
      rw [integral_finsetSum Finset.univ fun i _ ↦ hInt i] at hSum
      have hEach : ∀ i : Fin n,
          ∫ ω, scoreTerm p 𝒟 κ (H n) xStar α (X i ω, Y i ω) ∂P =
            ∫ ω, scoreTerm p 𝒟 κ (H n) xStar α (X₀ ω, Y₀ ω) ∂P :=
        fun i ↦ ((hData.iid_ident i).comp hφ₁_meas).integral_eq
      simp_rw [hEach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hDet_ne : |(H n).det| ≠ 0 := abs_ne_zero.mpr (hK.isUnit_det_H n).ne_zero
      have hCoeff : (((n : ℝ) * |(H n).det|)⁻¹ * (n : ℝ)) ≠ 0 :=
        mul_ne_zero (inv_ne_zero (mul_ne_zero hn_ne hDet_ne)) hn_ne
      exact (mul_eq_zero.mp (by linear_combination hSum)).resolve_left hCoeff
    rw [covariance_eq_sub hMem₁ hMem₂, hMeanZero₁, zero_mul, sub_zero]
    let Φ : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ := fun u xy ↦
      Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) * g₂ u xy
    have hΦ_meas : Measurable (Function.uncurry Φ) :=
      (hΨ_meas.comp ((measurable_applyMatrix_sub (𝒟.chart xStar) (H n)).comp measurable_fst)).mul
        hg₂_meas
    have hProdEq :
        (fun ω ↦ (scoreTerm p 𝒟 κ (H n) xStar α * scoreTerm p 𝒟 κ (H n) xStar γ)
          (X₀ ω, Y₀ ω)) =
        fun ω ↦ Φ (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω) := by
      ext ω; simp only [Pi.mul_apply, scoreTerm, Φ, Ψ, g₂]; ring
    have hIntProd : Integrable (fun ω ↦ Φ (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω)) P := hIntCross
    change (n : ℝ) * |(H n).det| *
        ((((n : ℝ) * |(H n).det|)⁻¹) ^ 2 * (n : ℝ) *
          ∫ ω, (scoreTerm p 𝒟 κ (H n) xStar α * scoreTerm p 𝒟 κ (H n) xStar γ)
            (X₀ ω, Y₀ ω) ∂P) = _
    have hId : ∫ ω, Φ (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω) ∂P =
        ∫ ω, Φ (𝒟.chart (X 0 ω)) (X 0 ω, Y 0 ω) ∂P :=
      ((hData.integral_sample_eq hΦ_meas hIntProd 0).1.comp hΦ_meas).integral_eq.symm
    rw [hProdEq, hId, (hData.integral_sample_eq hΦ_meas hIntProd 0).2.2]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hDet_ne : |(H n).det| ≠ 0 := abs_ne_zero.mpr (hK.isUnit_det_H n).ne_zero
    have hScale : (n : ℝ) * |(H n).det| * ((((n : ℝ) * |(H n).det|)⁻¹) ^ 2 * (n : ℝ)) =
        |(H n).det|⁻¹ := by field_simp [hn_ne, hDet_ne]
    rw [← mul_assoc, hScale, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [show ∫ xy, Φ u xy ∂(κ u) =
        Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) * 𝒟.residualMoment κ xStar u by
      simp only [Φ, g₂, DecomposedKernel.residualMoment_apply, integral_const_mul]]
    ring
  refine Tendsto.congr' (hEvEq.mono fun n hn ↦ hn.symm) ?_
  have hCont_g : ContinuousAt (fun u ↦ fZ u * 𝒟.residualMoment κ xStar u) (𝒟.chart xStar) :=
    (hfZ_cont.continuousAt (hU_open.mem_nhds hzU)).mul hRes.continuousAt_z
  have hMeas_g : AEStronglyMeasurable (fun u ↦ fZ u * 𝒟.residualMoment κ xStar u) volume :=
    (hData.measurable_fZ.mul
      (measurable_residualMoment 𝒟 κ hCtx.measurable_weight)).aestronglyMeasurable
  have hBdd_g : ∀ u ∈ Metric.ball (𝒟.chart xStar) r,
      |fZ u * 𝒟.residualMoment κ xStar u| ≤ B₁ * Bν := fun u hu ↦ by
    have hu' := Metric.ball_subset_closedBall hu
    have hν_nn : 0 ≤ 𝒟.residualMoment κ xStar u := by
      rw [DecomposedKernel.residualMoment_apply]
      exact integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [abs_mul, abs_of_nonneg (hData.fZ_nonneg u), abs_of_nonneg hν_nn]
    exact mul_le_mul (hfZ_bdd u (Metric.closedBall_subset_closedBall (min_le_left _ _) hu'))
      (hResBdd u (hr_sub₂ hu')) hν_nn hB₁
  simpa only [kernelSqMomentMatrix_apply] using
    tendsto_integral_rescaled_of_continuousAt (Ψ := Ψ) (R := R) (hK.integrable_Ω₀ α γ)
      (fun t ht ↦ by simp only [Ψ, hZero t ht, zero_pow two_ne_zero, mul_zero])
      hK.isUnit_det_H hK.tendsto_opNorm_zero hMeas_g Metric.isOpen_ball
      (Metric.mem_ball_self hr) hBdd_g hCont_g

/-- Little-`o((n |det H_n|)⁻¹)` covariance remainder for `sampleScoreVec`. -/
theorem isLittleO_cov_sampleScoreVec
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (α γ : MultiIndex d p) :
    (fun n : ℕ ↦ cov[fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω α,
        fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω γ; P] -
      ((n : ℝ) * |(H n).det|)⁻¹ *
        (fZ (𝒟.chart xStar) * 𝒟.residualMoment κ xStar (𝒟.chart xStar) *
          kernelSqMomentMatrix d p 𝒟.baseKernel α γ)) =o[atTop]
      (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹) :=
  isLittleO_sub_inv_mul_of_tendsto_mul hK.tendsto_nh_top
    (tendsto_cov_sampleScoreVec hData hK hCtx hSupp hRes α γ)

end ScoreVectorAsymptotics

/-! ### Taylor remainder vector `sampleTaylorVec` bounds -/

private noncomputable def taylorRemFn {𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)) (xStar : 𝒳)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  𝒟.smoothedMean κ xStar u -
    localPoly (𝒟.chart xStar) u
      (taylorPolyCoeff d p (𝒟.smoothedMean κ xStar) (𝒟.chart xStar))

private lemma measurable_taylorRemFn {𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)) (xStar : 𝒳)
    (hW : Measurable (𝒟.contextWeight xStar)) :
    Measurable (taylorRemFn p 𝒟 κ xStar) :=
  (𝒟.measurable_smoothedMean κ hW).sub (measurable_localPoly_const _ _)

private noncomputable def taylorTerm {𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)) (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : 𝒳) (α : MultiIndex d p) (x : 𝒳) : ℝ :=
  𝒟.baseKernel (applyMatrix H⁻¹ (𝒟.chart x - 𝒟.chart xStar)) *
    𝒟.contextWeight xStar x *
    monomialBasis d p (applyMatrix H⁻¹ (𝒟.chart x - 𝒟.chart xStar)) α *
    taylorRemFn p 𝒟 κ xStar (𝒟.chart x)

private lemma measurable_taylorTerm {𝒳 : Type*} [MeasurableSpace 𝒳] {d p J : ℕ}
    {𝒞 Η : Fin J → Type*} {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η}
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)) {xStar : 𝒳}
    (hChart : Measurable 𝒟.chart) (hK₀ : Measurable 𝒟.baseKernel)
    (hW : Measurable (𝒟.contextWeight xStar)) (Hn : Matrix (Fin d) (Fin d) ℝ)
    (α : MultiIndex d p) :
    Measurable (taylorTerm p 𝒟 κ Hn xStar α) := by
  have hLin := (measurable_applyMatrix_sub (𝒟.chart xStar) Hn).comp hChart
  exact (((hK₀.comp hLin).mul hW).mul
    ((continuous_monomialBasis α).measurable.comp hLin)).mul
    ((measurable_taylorRemFn p 𝒟 κ xStar hW).comp hChart)

section TaylorVectorAsymptotics

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {d p J : ℕ}
  {𝒞 Η : Fin J → Type*} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ}
  {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)}
  [IsMarkovKernel κ] {fZ : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : 𝒳}
  {H : ℕ → Matrix (Fin d) (Fin d) ℝ}

private lemma eventually_memLp_taylorTerm
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (α : MultiIndex d p) :
    ∀ᶠ n in atTop,
      Integrable (fun ω ↦ taylorTerm p 𝒟 κ (H n) xStar α (X₀ ω)) P ∧
      MemLp (fun ω ↦ taylorTerm p 𝒟 κ (H n) xStar α (X₀ ω)) 2 P := by
  rcases exists_local_fZ_bound' hData with
    ⟨r₁, hr₁, B₁, hB₁, U, hU_open, hzU, _, _, hSmooth, _, hfZ_bdd⟩
  rcases exists_taylorPolyCoeff_bound hU_open hzU hSmooth with ⟨δ, CT, hδ, hCT, _, hTayBdd⟩
  rcases hCtx.exists_weight_bound with ⟨Wbar, hWbar, hW_bdd⟩
  let r : ℝ := min r₁ δ
  have hr : 0 < r := lt_min hr₁ hδ
  have hRemBdd : ∀ u ∈ Metric.closedBall (𝒟.chart xStar) r,
      |taylorRemFn p 𝒟 κ xStar u| ≤ CT * r ^ (p + 1) := fun u hu ↦ by
    have hnorm : ‖u - 𝒟.chart xStar‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    exact (hTayBdd u (Metric.closedBall_subset_closedBall (min_le_right _ _) hu)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm _) hCT)
  let MR : ℝ := CT * r ^ (p + 1)
  have hMR : 0 ≤ MR := mul_nonneg hCT (pow_nonneg hr.le _)
  let Ψ₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ monomialBasis d p t α * 𝒟.baseKernel t
  have hΨ₁_meas : Measurable Ψ₁ :=
    (continuous_monomialBasis α).measurable.mul hK.measurable_K₀
  let g₁ : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ := fun u xy ↦
    taylorRemFn p 𝒟 κ xStar u * 𝒟.contextWeight xStar xy.1
  have hg₁_meas : Measurable (Function.uncurry g₁) :=
    ((measurable_taylorRemFn p 𝒟 κ xStar hCtx.measurable_weight).comp measurable_fst).mul
      (hCtx.measurable_weight.comp (measurable_fst.comp measurable_snd))
  have hEv1 := eventually_integrable_rescaled_dep hData hK hSupp hΨ₁_meas
    (integrable_monomial_baseKernel hK hSupp α).1
    (fun t ht ↦ by simp only [Ψ₁, ht, mul_zero]) hg₁_meas hr hB₁ (mul_nonneg hMR hWbar)
    (fun u hu ↦ hfZ_bdd u (Metric.closedBall_subset_closedBall (min_le_left _ _) hu))
    (fun u _ ↦ (integrable_const (|taylorRemFn p 𝒟 κ xStar u| * Wbar)).mono'
      ((hCtx.measurable_weight.comp measurable_fst).const_mul _).aestronglyMeasurable
      (Eventually.of_forall fun xy ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_bdd xStar xy.1).1]
        exact mul_le_mul_of_nonneg_left (hW_bdd xStar xy.1).2 (abs_nonneg _)))
    (fun u hu ↦ by
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (integrable_const (μ := κ u) (MR * Wbar)) (Eventually.of_forall fun xy ↦ ?_)).trans_eq
        (by simp [probReal_univ])
      dsimp only [g₁]
      rw [abs_mul, abs_of_nonneg (hW_bdd xStar xy.1).1]
      exact mul_le_mul (hRemBdd u hu) (hW_bdd xStar xy.1).2 (hW_bdd xStar xy.1).1 hMR)
  let Ψ₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ (monomialBasis d p t α * 𝒟.baseKernel t) ^ 2
  have hΨ₂_meas : Measurable Ψ₂ := hΨ₁_meas.pow_const 2
  let g₂ : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ := fun u xy ↦
    (taylorRemFn p 𝒟 κ xStar u) ^ 2 * (𝒟.contextWeight xStar xy.1) ^ 2
  have hg₂_meas : Measurable (Function.uncurry g₂) :=
    (((measurable_taylorRemFn p 𝒟 κ xStar hCtx.measurable_weight).pow_const 2).comp
      measurable_fst).mul
      ((hCtx.measurable_weight.comp (measurable_fst.comp measurable_snd)).pow_const 2)
  have hEv2 := eventually_integrable_rescaled_dep hData hK hSupp hΨ₂_meas
    (integrable_monomial_baseKernel hK hSupp α).2
    (fun t ht ↦ by simp only [Ψ₂, ht, mul_zero, zero_pow two_ne_zero])
    hg₂_meas hr hB₁ (mul_nonneg (sq_nonneg MR) (sq_nonneg Wbar))
    (fun u hu ↦ hfZ_bdd u (Metric.closedBall_subset_closedBall (min_le_left _ _) hu))
    (fun u _ ↦ (integrable_const ((taylorRemFn p 𝒟 κ xStar u) ^ 2 * Wbar ^ 2)).mono'
      (((hCtx.measurable_weight.comp measurable_fst).pow_const 2).const_mul _).aestronglyMeasurable
      (Eventually.of_forall fun xy ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hW_bdd xStar xy.1).1 (hW_bdd xStar xy.1).2 2) (sq_nonneg _)))
    (fun u hu ↦ by
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (integrable_const (μ := κ u) (MR ^ 2 * Wbar ^ 2))
        (Eventually.of_forall fun xy ↦ ?_)).trans_eq (by simp [probReal_univ])
      dsimp only [g₂]
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hR2 : (taylorRemFn p 𝒟 κ xStar u) ^ 2 ≤ MR ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hRemBdd u hu) 2
      exact mul_le_mul hR2 (pow_le_pow_left₀ (hW_bdd xStar xy.1).1 (hW_bdd xStar xy.1).2 2)
        (sq_nonneg _) (sq_nonneg MR))
  refine (hEv1.and hEv2).mono fun n ⟨h1, h2⟩ ↦ ?_
  have hEq1 : (fun ω ↦ taylorTerm p 𝒟 κ (H n) xStar α (X₀ ω)) =
      fun ω ↦ Ψ₁ (applyMatrix (H n)⁻¹ (𝒟.chart (X₀ ω) - 𝒟.chart xStar)) *
        g₁ (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω) := by
    ext ω; simp only [taylorTerm, Ψ₁, g₁]; ring
  have hMeasT : Measurable fun ω ↦ taylorTerm p 𝒟 κ (H n) xStar α (X₀ ω) :=
    (measurable_taylorTerm κ hData.measurable_chart hK.measurable_K₀ hCtx.measurable_weight
      (H n) α).comp hData.measurable_X₀
  refine ⟨hEq1 ▸ h1, ?_⟩
  rw [memLp_two_iff_integrable_sq hMeasT.aestronglyMeasurable]
  exact h2.congr (Eventually.of_forall fun ω ↦ by simp only [taylorTerm, Ψ₂, g₂]; ring)

/-- For all sufficiently large `n`, every coordinate of `sampleTaylorVec` belongs to `L²(P)`. -/
theorem eventually_memLp_sampleTaylorVec
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) :
    ∀ᶠ n in atTop, ∀ α, MemLp (fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α) 2 P := by
  rw [eventually_all]
  intro α
  refine (eventually_memLp_taylorTerm hData hK hCtx hSupp α).mono fun n ⟨_, hMem₀⟩ ↦ ?_
  have hφ_meas := measurable_taylorTerm κ hData.measurable_chart hK.measurable_K₀
    hCtx.measurable_weight (H n) α
  have hTerm : ∀ i : Fin n,
      MemLp (fun ω ↦ taylorTerm p 𝒟 κ (H n) xStar α (X i ω)) 2 P := fun i ↦ by
    have hm : Measurable fun ω ↦ taylorTerm p 𝒟 κ (H n) xStar α (X i ω) :=
      hφ_meas.comp (hData.measurable_X i)
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    have hId : IdentDistrib (fun ω ↦ X i ω) (fun ω ↦ X₀ ω) P P :=
      (hData.iid_ident i).comp measurable_fst
    exact ((hId.comp (hφ_meas.pow_const 2)).integrable_iff).mpr
      ((memLp_two_iff_integrable_sq hMem₀.aestronglyMeasurable).mp hMem₀)
  have hEq : (fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α) =
      fun ω ↦ ((n : ℝ) * |(H n).det|)⁻¹ *
        ∑ i : Fin n, taylorTerm p 𝒟 κ (H n) xStar α (X i ω) := by
    ext ω; simp only [sampleTaylorVec_apply, taylorTerm, taylorRemFn]
  rw [hEq]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hTerm i).const_mul _

/-- Expectation bias bound `𝔼[T_n^R(α)] = O(‖H_n‖^{p+1})`. -/
theorem isBigO_expect_sampleTaylorVec
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (α : MultiIndex d p) :
    (fun n ↦ ∫ ω, sampleTaylorVec p 𝒟 κ H X xStar n ω α ∂P) =O[atTop]
      (fun n ↦ (bandwidthOpNorm (H n)) ^ (p + 1)) := by
  rcases exists_local_fZ_bound' hData with
    ⟨r₁, hr₁, B₁, hB₁, U, hU_open, hzU, _, _, hSmooth, _, hfZ_bdd⟩
  rcases exists_taylorPolyCoeff_bound hU_open hzU hSmooth with ⟨δ, CT, hδ, hCT, _, hTayBdd⟩
  rcases exists_norm_bound_of_hasCompactSupport hSupp with ⟨R, _, hZero⟩
  rcases hCtx.exists_weight_bound with ⟨Wbar, hWbar, hW_bdd⟩
  let r : ℝ := min r₁ δ
  have hr : 0 < r := lt_min hr₁ hδ
  let Ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ monomialBasis d p t α * 𝒟.baseKernel t
  have hΨ_pow : Integrable (fun t ↦ ‖t‖ ^ (p + 1) * |Ψ t|) volume := by
    have hM : Measurable fun t : EuclideanSpace ℝ (Fin d) ↦ ‖t‖ ^ (p + 1) * |Ψ t| :=
      (continuous_norm.pow _).measurable.mul
        (continuous_abs.measurable.comp
          ((continuous_monomialBasis α).measurable.mul hK.measurable_K₀))
    refine (hK.integrable_norm_pow_mul hSupp (p + 1 + α.degree)).1.mono
      hM.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg t) _) (abs_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg t) _) (hK.nonneg_K₀ t))]
    dsimp only [Ψ]
    rw [abs_mul, abs_of_nonneg (hK.nonneg_K₀ t), pow_add ‖t‖ (p + 1) α.degree, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (abs_monomialBasis_le t α) (hK.nonneg_K₀ t))
      (pow_nonneg (norm_nonneg t) _)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    taylorRemFn p 𝒟 κ xStar u * 𝒟.effectiveDensity κ fZ xStar u
  have hg_bdd : ∀ u ∈ Metric.ball (𝒟.chart xStar) r,
      |g u| ≤ (CT * (B₁ * Wbar)) * ‖u - 𝒟.chart xStar‖ ^ (p + 1) := fun u hu ↦ by
    have hu' := Metric.ball_subset_closedBall hu
    have hγ_nn : 0 ≤ 𝒟.condWeight κ xStar u := by
      rw [DecomposedKernel.condWeight_apply]; exact integral_nonneg fun xy ↦ (hW_bdd xStar xy.1).1
    have hγ_le : 𝒟.condWeight κ xStar u ≤ Wbar := by
      rw [DecomposedKernel.condWeight_apply]
      exact (integral_mono_of_nonneg (Eventually.of_forall fun xy : 𝒳 × ℝ ↦ (hW_bdd xStar xy.1).1)
        (integrable_const (μ := κ u) Wbar)
        (Eventually.of_forall fun xy : 𝒳 × ℝ ↦ (hW_bdd xStar xy.1).2)).trans_eq
        (by simp [probReal_univ])
    have hq_le : |𝒟.effectiveDensity κ fZ xStar u| ≤ B₁ * Wbar := by
      rw [DecomposedKernel.effectiveDensity_apply, abs_mul, abs_of_nonneg (hData.fZ_nonneg u),
        abs_of_nonneg hγ_nn]
      exact mul_le_mul (hfZ_bdd u (Metric.closedBall_subset_closedBall (min_le_left _ _) hu'))
        hγ_le hγ_nn hB₁
    rw [show g u = taylorRemFn p 𝒟 κ xStar u * 𝒟.effectiveDensity κ fZ xStar u from rfl, abs_mul]
    have hRem := hTayBdd u (Metric.closedBall_subset_closedBall (min_le_right _ _) hu')
    calc
      |taylorRemFn p 𝒟 κ xStar u| * |𝒟.effectiveDensity κ fZ xStar u|
        ≤ (CT * ‖u - 𝒟.chart xStar‖ ^ (p + 1)) * (B₁ * Wbar) :=
          mul_le_mul hRem hq_le (abs_nonneg _) (mul_nonneg hCT (pow_nonneg (norm_nonneg _) _))
      _ = CT * (B₁ * Wbar) * ‖u - 𝒟.chart xStar‖ ^ (p + 1) := by ring
  have hEvRes := eventually_abs_integral_rescaled_le_of_norm_pow_bound (R := R) hΨ_pow
    (fun t ht ↦ by simp only [Ψ, hZero t ht, mul_zero])
    hK.isUnit_det_H hK.tendsto_opNorm_zero Metric.isOpen_ball (Metric.mem_ball_self hr)
    (mul_nonneg hCT (mul_nonneg hB₁ hWbar)) hg_bdd
  have hEvMem := eventually_memLp_taylorTerm hData hK hCtx hSupp α
  rw [isBigO_iff]
  refine ⟨CT * (B₁ * Wbar) * ∫ t, ‖t‖ ^ (p + 1) * |Ψ t|,
    ((hEvRes.and hEvMem).and (eventually_ge_atTop 1)).mono fun n ⟨⟨hRes, hInt₀, _⟩, hn1⟩ ↦ ?_⟩
  let Φ : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ := fun u xy ↦
    Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) *
      (taylorRemFn p 𝒟 κ xStar u * 𝒟.contextWeight xStar xy.1)
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    ((continuous_monomialBasis α).measurable.mul hK.measurable_K₀ |>.comp
      ((measurable_applyMatrix_sub (𝒟.chart xStar) (H n)).comp measurable_fst)).mul
      (((measurable_taylorRemFn p 𝒟 κ xStar hCtx.measurable_weight).comp measurable_fst).mul
        (hCtx.measurable_weight.comp (measurable_fst.comp measurable_snd)))
  have hInt₀' : Integrable (fun ω ↦ Φ (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω)) P :=
    hInt₀.congr (Eventually.of_forall fun ω ↦ by simp only [taylorTerm, Φ, Ψ]; ring)
  have hSample := fun i : Fin n ↦ hData.integral_sample_eq hΦ_meas hInt₀' i
  have hPerm : ∀ ω, sampleTaylorVec p 𝒟 κ H X xStar n ω α =
      ((n : ℝ) * |(H n).det|)⁻¹ * ∑ i : Fin n, Φ (𝒟.chart (X i ω)) (X i ω, Y i ω) := fun ω ↦ by
    simp only [sampleTaylorVec_apply, Φ, Ψ, taylorRemFn]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hIntEq : ∫ ω, sampleTaylorVec p 𝒟 κ H X xStar n ω α ∂P =
      ∫ u, |(H n).det|⁻¹ * Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) * g u := by
    simp_rw [hPerm]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hSample i).2.1]
    simp_rw [fun i ↦ (hSample i).2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hScale : ((n : ℝ) * |(H n).det|)⁻¹ * (n : ℝ) = |(H n).det|⁻¹ := by
      rw [mul_inv, mul_comm ((n : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hn_ne, mul_one]
    rw [← mul_assoc, hScale, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [show ∫ xy, Φ u xy ∂(κ u) =
        Ψ (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) *
          (taylorRemFn p 𝒟 κ xStar u * 𝒟.condWeight κ xStar u) by
      simp only [Φ, DecomposedKernel.condWeight_apply, integral_const_mul],
      show g u = taylorRemFn p 𝒟 κ xStar u * 𝒟.effectiveDensity κ fZ xStar u from rfl,
      DecomposedKernel.effectiveDensity_apply]
    ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (bandwidthOpNorm_nonneg (H n)) _), hIntEq]
  exact hRes.trans_eq (by ring)

private lemma eventually_var_sampleTaylorVec_le
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (α : MultiIndex d p) :
    ∃ C ≥ 0, ∀ᶠ n in atTop,
      Var[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α; P] ≤
        C * ((n : ℝ) * |(H n).det|)⁻¹ * (bandwidthOpNorm (H n)) ^ (2 * (p + 1)) := by
  rcases exists_local_fZ_bound' hData with
    ⟨r₁, hr₁, B₁, hB₁, U, hU_open, hzU, _, _, hSmooth, _, hfZ_bdd⟩
  rcases exists_taylorPolyCoeff_bound hU_open hzU hSmooth with ⟨δ, CT, hδ, hCT, _, hTayBdd⟩
  rcases exists_norm_bound_of_hasCompactSupport hSupp with ⟨R, _, hZero⟩
  rcases hCtx.exists_weight_bound with ⟨Wbar, hWbar, hW_bdd⟩
  let r : ℝ := min r₁ δ
  have hr : 0 < r := lt_min hr₁ hδ
  let Ψsq : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ (monomialBasis d p t α * 𝒟.baseKernel t) ^ 2
  have hΨsq_meas : Measurable Ψsq :=
    ((continuous_monomialBasis α).measurable.mul hK.measurable_K₀).pow_const 2
  have hΨ_pow : Integrable (fun t ↦ ‖t‖ ^ (2 * (p + 1)) * |Ψsq t|) volume := by
    have hM : Measurable fun t : EuclideanSpace ℝ (Fin d) ↦ ‖t‖ ^ (2 * (p + 1)) * |Ψsq t| :=
      (continuous_norm.pow _).measurable.mul (continuous_abs.measurable.comp hΨsq_meas)
    refine (hK.integrable_norm_pow_mul hSupp (2 * (p + 1) + 2 * α.degree)).2.mono
      hM.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg t) _) (abs_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg t) _) (sq_nonneg _))]
    dsimp only [Ψsq]
    rw [abs_of_nonneg (sq_nonneg _), mul_pow, pow_add ‖t‖ (2 * (p + 1)) (2 * α.degree), mul_assoc]
    have h1 : (monomialBasis d p t α) ^ 2 ≤ ‖t‖ ^ (2 * α.degree) := by
      rw [← sq_abs, mul_comm 2 α.degree, pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_monomialBasis_le t α) 2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
      (pow_nonneg (norm_nonneg t) _)
  let gsq : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    (taylorRemFn p 𝒟 κ xStar u) ^ 2 * (fZ u * Wbar ^ 2)
  have hgsq_bdd : ∀ u ∈ Metric.ball (𝒟.chart xStar) r,
      |gsq u| ≤ (CT ^ 2 * (B₁ * Wbar ^ 2)) * ‖u - 𝒟.chart xStar‖ ^ (2 * (p + 1)) := fun u hu ↦ by
    have hu' := Metric.ball_subset_closedBall hu
    have hfZ_le := hfZ_bdd u (Metric.closedBall_subset_closedBall (min_le_left _ _) hu')
    have hRem := hTayBdd u (Metric.closedBall_subset_closedBall (min_le_right _ _) hu')
    have hRemSq :
        (taylorRemFn p 𝒟 κ xStar u) ^ 2 ≤ CT ^ 2 * ‖u - 𝒟.chart xStar‖ ^ (2 * (p + 1)) := by
      rw [← sq_abs, mul_comm 2 (p + 1), pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hRem 2
    rw [show gsq u = (taylorRemFn p 𝒟 κ xStar u) ^ 2 * (fZ u * Wbar ^ 2) from rfl,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (hData.fZ_nonneg u) (sq_nonneg Wbar)))]
    calc
      (taylorRemFn p 𝒟 κ xStar u) ^ 2 * (fZ u * Wbar ^ 2)
        ≤ (CT ^ 2 * ‖u - 𝒟.chart xStar‖ ^ (2 * (p + 1))) * (B₁ * Wbar ^ 2) :=
          mul_le_mul hRemSq (mul_le_mul_of_nonneg_right hfZ_le (sq_nonneg Wbar))
            (mul_nonneg (hData.fZ_nonneg u) (sq_nonneg Wbar))
            (mul_nonneg (sq_nonneg CT) (pow_nonneg (norm_nonneg _) _))
      _ = CT ^ 2 * (B₁ * Wbar ^ 2) * ‖u - 𝒟.chart xStar‖ ^ (2 * (p + 1)) := by ring
  let C : ℝ := CT ^ 2 * (B₁ * Wbar ^ 2) * ∫ t, ‖t‖ ^ (2 * (p + 1)) * |Ψsq t|
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (sq_nonneg CT) (mul_nonneg hB₁ (sq_nonneg Wbar)))
    (integral_nonneg fun _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (abs_nonneg _))
  have hEvRes := eventually_abs_integral_rescaled_le_of_norm_pow_bound (R := R) hΨ_pow
    (fun t ht ↦ by simp only [Ψsq, hZero t ht, mul_zero, zero_pow two_ne_zero])
    hK.isUnit_det_H hK.tendsto_opNorm_zero Metric.isOpen_ball (Metric.mem_ball_self hr)
    (mul_nonneg (sq_nonneg CT) (mul_nonneg hB₁ (sq_nonneg Wbar))) hgsq_bdd
  have hEvSupp := eventually_rescaled_support_subset' (R := R) (𝒟.chart xStar) Ψsq
    hK.isUnit_det_H hK.tendsto_opNorm_zero
    (fun t ht ↦ by simp only [Ψsq, hZero t ht, mul_zero, zero_pow two_ne_zero]) hr
  have hEvMem := eventually_memLp_taylorTerm hData hK hCtx hSupp α
  refine ⟨C, hC, (((hEvRes.and hEvSupp).and hEvMem).and (eventually_ge_atTop 1)).mono
    fun n ⟨⟨⟨hRes, hSupp_u⟩, _, hMem₀⟩, hn1⟩ ↦ ?_⟩
  let φ : 𝒳 × ℝ → ℝ := fun xy ↦ taylorTerm p 𝒟 κ (H n) xStar α xy.1
  have hφ_meas : Measurable φ := (measurable_taylorTerm κ hData.measurable_chart hK.measurable_K₀
    hCtx.measurable_weight (H n) α).comp (measurable_fst (α := 𝒳) (β := ℝ))
  have hMemφ : MemLp (fun ω ↦ φ (X₀ ω, Y₀ ω)) 2 P := hMem₀
  have hEqT : (fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α) =
      fun ω ↦ ((n : ℝ) * |(H n).det|)⁻¹ * ∑ i : Fin n, φ (X i ω, Y i ω) := by
    ext ω; simp only [sampleTaylorVec_apply, φ, taylorTerm, taylorRemFn]
  have hMeasT : Measurable (fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α) := by
    rw [hEqT]
    exact (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun (i : Fin n) _ ↦
      hφ_meas.comp ((hData.measurable_X i).prodMk (hData.measurable_Y i))).const_mul _
  rw [← covariance_self hMeasT.aemeasurable, hEqT,
    covariance_iid_sample_sum hData hφ_meas hφ_meas hMemφ hMemφ n (((n : ℝ) * |(H n).det|)⁻¹),
    covariance_self hMemφ.aestronglyMeasurable.aemeasurable]
  have hVarLe : Var[fun ω ↦ φ (X₀ ω, Y₀ ω); P] ≤ ∫ ω, (φ (X₀ ω, Y₀ ω)) ^ 2 ∂P :=
    variance_le_expectation_sq hMemφ.aestronglyMeasurable
  let Φsq : EuclideanSpace ℝ (Fin d) → 𝒳 × ℝ → ℝ := fun u xy ↦
    Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) *
      ((taylorRemFn p 𝒟 κ xStar u) ^ 2 * (𝒟.contextWeight xStar xy.1) ^ 2)
  have hΦsq_meas : Measurable (Function.uncurry Φsq) :=
    (hΨsq_meas.comp ((measurable_applyMatrix_sub (𝒟.chart xStar) (H n)).comp measurable_fst)).mul
      ((((measurable_taylorRemFn p 𝒟 κ xStar hCtx.measurable_weight).pow_const 2).comp
        measurable_fst).mul
        ((hCtx.measurable_weight.comp (measurable_fst.comp measurable_snd)).pow_const 2))
  have hSqInt := (memLp_two_iff_integrable_sq hMemφ.aestronglyMeasurable).mp hMemφ
  have hIntEq : (fun ω ↦ (φ (X₀ ω, Y₀ ω)) ^ 2) =
      fun ω ↦ Φsq (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω) := by
    ext ω; simp only [φ, taylorTerm, Φsq, Ψsq]; ring
  have hIntP : Integrable (fun ω ↦ Φsq (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω)) P := hIntEq ▸ hSqInt
  have hDis : ∫ ω, Φsq (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω) ∂P =
      ∫ u, (∫ xy, Φsq u xy ∂(κ u)) * fZ u :=
    Eq.trans
      (show ∫ ω, Φsq (𝒟.chart (X₀ ω)) (X₀ ω, Y₀ ω) ∂P =
          ∫ ω, Φsq (𝒟.chart (X 0 ω)) (X 0 ω, Y 0 ω) ∂P from
        ((hData.integral_sample_eq hΦsq_meas hIntP 0).1.comp hΦsq_meas).integral_eq.symm)
      (hData.integral_sample_eq hΦsq_meas hIntP 0).2.2
  have hDetPos : 0 < |(H n).det| := abs_pos.mpr (hK.isUnit_det_H n).ne_zero
  have hResLe : |(H n).det|⁻¹ * ∫ ω, (φ (X₀ ω, Y₀ ω)) ^ 2 ∂P ≤
      C * (bandwidthOpNorm (H n)) ^ (2 * (p + 1)) := by
    rw [hIntEq, hDis, ← integral_const_mul]
    have hMR : 0 ≤ CT * r ^ (p + 1) := mul_nonneg hCT (pow_nonneg hr.le _)
    have hIntR : Integrable (fun u ↦
        |(H n).det|⁻¹ * Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) * gsq u) volume := by
      let M : ℝ := |(H n).det|⁻¹ * ((CT * r ^ (p + 1)) ^ 2 * B₁ * Wbar ^ 2)
      have hBase := (integrable_rescaled_compose' (integrable_monomial_baseKernel hK hSupp α).2
        (hK.isUnit_det_H n) (𝒟.chart xStar)).const_mul M
      have hMeasR : Measurable fun u ↦
          |(H n).det|⁻¹ * Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) * gsq u :=
        ((hΨsq_meas.comp (measurable_applyMatrix_sub (𝒟.chart xStar) (H n))).const_mul _).mul
          (((measurable_taylorRemFn p 𝒟 κ xStar hCtx.measurable_weight).pow_const 2).mul
            (hData.measurable_fZ.mul measurable_const))
      refine hBase.mono hMeasR.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
      have hΨ_nn : 0 ≤ Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) := sq_nonneg _
      have hg_nn : 0 ≤ gsq u :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (hData.fZ_nonneg u) (sq_nonneg Wbar))
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hDetPos.le) hΨ_nn) hg_nn),
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hDetPos.le)
          (mul_nonneg (mul_nonneg (sq_nonneg _) hB₁) (sq_nonneg Wbar))) hΨ_nn)]
      by_cases hu : u ∈ Metric.closedBall (𝒟.chart xStar) r
      · have hnorm : ‖u - 𝒟.chart xStar‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        have hRem := (hTayBdd u (Metric.closedBall_subset_closedBall (min_le_right _ _) hu)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm _) hCT)
        have hRem2 : (taylorRemFn p 𝒟 κ xStar u) ^ 2 ≤ (CT * r ^ (p + 1)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hRem 2
        have hfZ_le := hfZ_bdd u (Metric.closedBall_subset_closedBall (min_le_left _ _) hu)
        have hg_le : gsq u ≤ (CT * r ^ (p + 1)) ^ 2 * B₁ * Wbar ^ 2 := by
          dsimp only [gsq]
          calc
            (taylorRemFn p 𝒟 κ xStar u) ^ 2 * (fZ u * Wbar ^ 2)
              ≤ (CT * r ^ (p + 1)) ^ 2 * (B₁ * Wbar ^ 2) :=
                mul_le_mul hRem2 (mul_le_mul_of_nonneg_right hfZ_le (sq_nonneg Wbar))
                  (mul_nonneg (hData.fZ_nonneg u) (sq_nonneg Wbar)) (sq_nonneg _)
            _ = (CT * r ^ (p + 1)) ^ 2 * B₁ * Wbar ^ 2 := by ring
        calc
          |(H n).det|⁻¹ * Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) * gsq u
            ≤ |(H n).det|⁻¹ * Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) *
                ((CT * r ^ (p + 1)) ^ 2 * B₁ * Wbar ^ 2) :=
              mul_le_mul_of_nonneg_left hg_le (mul_nonneg (inv_nonneg.mpr hDetPos.le) hΨ_nn)
          _ = M * Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) := by dsimp [M]; ring
      · simp [hSupp_u u hu]
    have hMono : ∫ u, |(H n).det|⁻¹ * ((∫ xy, Φsq u xy ∂(κ u)) * fZ u) ≤
        ∫ u, |(H n).det|⁻¹ * Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) * gsq u := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun u ↦ mul_nonneg (inv_nonneg.mpr
        (abs_nonneg _)) (mul_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (hData.fZ_nonneg u))) hIntR
        (Eventually.of_forall fun u ↦ ?_)
      have hInner : ∫ xy, Φsq u xy ∂(κ u) ≤
          Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) *
            ((taylorRemFn p 𝒟 κ xStar u) ^ 2 * Wbar ^ 2) := by
        refine (integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
          (integrable_const (μ := κ u)
            (Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) *
              ((taylorRemFn p 𝒟 κ xStar u) ^ 2 * Wbar ^ 2)))
          (Eventually.of_forall fun xy ↦ ?_)).trans_eq (by simp [probReal_univ])
        dsimp only [Φsq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hW_bdd xStar xy.1).1 (hW_bdd xStar xy.1).2 2) (sq_nonneg _))
          (sq_nonneg _)
      calc
        |(H n).det|⁻¹ * ((∫ xy, Φsq u xy ∂(κ u)) * fZ u)
          ≤ |(H n).det|⁻¹ * ((Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) *
              ((taylorRemFn p 𝒟 κ xStar u) ^ 2 * Wbar ^ 2)) * fZ u) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hInner (hData.fZ_nonneg u))
              (inv_nonneg.mpr hDetPos.le)
        _ = |(H n).det|⁻¹ * Ψsq (applyMatrix (H n)⁻¹ (u - 𝒟.chart xStar)) * gsq u := by
            dsimp [gsq]; ring
    refine hMono.trans ((le_abs_self _).trans ?_)
    exact hRes.trans_eq (by dsimp [C]; ring)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    (((n : ℝ) * |(H n).det|)⁻¹) ^ 2 * (n : ℝ) * Var[fun ω ↦ φ (X₀ ω, Y₀ ω); P]
      ≤ (((n : ℝ) * |(H n).det|)⁻¹) ^ 2 * (n : ℝ) * ∫ ω, (φ (X₀ ω, Y₀ ω)) ^ 2 ∂P :=
        mul_le_mul_of_nonneg_left hVarLe (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    _ = ((n : ℝ) * |(H n).det|)⁻¹ * (|(H n).det|⁻¹ * ∫ ω, (φ (X₀ ω, Y₀ ω)) ^ 2 ∂P) := by
        field_simp [hn_ne, hDetPos.ne']
    _ ≤ ((n : ℝ) * |(H n).det|)⁻¹ * (C * (bandwidthOpNorm (H n)) ^ (2 * (p + 1))) :=
        mul_le_mul_of_nonneg_left hResLe (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
          hDetPos.le))
    _ = C * ((n : ℝ) * |(H n).det|)⁻¹ * (bandwidthOpNorm (H n)) ^ (2 * (p + 1)) := by ring

/-- Second-moment bound `𝔼[(T_n^R(α))^2] = O(‖H_n‖^{2(p+1)})`. -/
theorem isBigO_expect_sq_sampleTaylorVec
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (α : MultiIndex d p) :
    (fun n ↦ ∫ ω, (sampleTaylorVec p 𝒟 κ H X xStar n ω α) ^ 2 ∂P) =O[atTop]
      (fun n ↦ (bandwidthOpNorm (H n)) ^ (2 * (p + 1))) := by
  rcases eventually_var_sampleTaylorVec_le hData hK hCtx hSupp α with ⟨C₁, hC₁, hVar⟩
  have hExp : (fun n ↦ ∫ ω, sampleTaylorVec p 𝒟 κ H X xStar n ω α ∂P) =O[atTop]
      (fun n ↦ (bandwidthOpNorm (H n)) ^ (p + 1)) :=
    isBigO_expect_sampleTaylorVec hData hK hCtx hSupp α
  rw [isBigO_iff] at hExp ⊢
  rcases hExp with ⟨C₂, hExpBdd⟩
  have hNhGe : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) * |(H n).det| :=
    hK.tendsto_nh_top.eventually_ge_atTop 1
  have hMemAll := eventually_memLp_sampleTaylorVec hData hK hCtx hSupp
  refine ⟨C₁ + C₂ ^ 2, ((hVar.and hExpBdd).and (hNhGe.and hMemAll)).mono
    fun n ⟨⟨hV, hE⟩, hN, hMem⟩ ↦ ?_⟩
  have hMemα := hMem α
  have hVarEq := variance_eq_sub hMemα
  change Var[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α; P] =
      (∫ ω, (sampleTaylorVec p 𝒟 κ H X xStar n ω α) ^ 2 ∂P) -
      (∫ ω, sampleTaylorVec p 𝒟 κ H X xStar n ω α ∂P) ^ 2 at hVarEq
  have hInvLe : ((n : ℝ) * |(H n).det|)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hN
  have hV' : Var[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α; P] ≤
      C₁ * (bandwidthOpNorm (H n)) ^ (2 * (p + 1)) := by
    calc
      Var[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α; P]
        ≤ C₁ * ((n : ℝ) * |(H n).det|)⁻¹ * (bandwidthOpNorm (H n)) ^ (2 * (p + 1)) := hV
      _ ≤ C₁ * 1 * (bandwidthOpNorm (H n)) ^ (2 * (p + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInvLe hC₁)
            (pow_nonneg (bandwidthOpNorm_nonneg (H n)) _)
      _ = C₁ * (bandwidthOpNorm (H n)) ^ (2 * (p + 1)) := by ring
  have hE2 : (∫ ω, sampleTaylorVec p 𝒟 κ H X xStar n ω α ∂P) ^ 2 ≤
      C₂ ^ 2 * (bandwidthOpNorm (H n)) ^ (2 * (p + 1)) := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (bandwidthOpNorm_nonneg (H n)) _)] at hE
    rw [← sq_abs, mul_comm 2 (p + 1), pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  have hSqNn : 0 ≤ ∫ ω, (sampleTaylorVec p 𝒟 κ H X xStar n ω α) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg hSqNn, Real.norm_of_nonneg (pow_nonneg (bandwidthOpNorm_nonneg (H n)) _)]
  linarith

/-- Variance decay `Var(T_n^R(α)) = o((n |det H_n|)⁻¹)`. -/
theorem isLittleO_var_sampleTaylorVec
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (α : MultiIndex d p) :
    (fun n ↦ Var[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α; P]) =o[atTop]
      (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹) := by
  rcases eventually_var_sampleTaylorVec_le hData hK hCtx hSupp α with ⟨C, hC, hVar⟩
  have hPowZero : Tendsto (fun n ↦ C * (bandwidthOpNorm (H n)) ^ (2 * (p + 1))) atTop (𝓝 0) := by
    simpa [mul_zero] using (hK.tendsto_opNorm_zero.pow (2 * (p + 1))).const_mul C
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hVar, hK.tendsto_nh_top.eventually_gt_atTop 0,
    hPowZero.eventually (gt_mem_nhds hε)] with n hV hNhPos hEps
  have hInvPos : 0 ≤ ((n : ℝ) * |(H n).det|)⁻¹ := inv_nonneg.mpr hNhPos.le
  rw [Real.norm_of_nonneg (variance_nonneg _ _), Real.norm_of_nonneg hInvPos]
  calc
    Var[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α; P]
      ≤ (C * (bandwidthOpNorm (H n)) ^ (2 * (p + 1))) * ((n : ℝ) * |(H n).det|)⁻¹ := by
        linarith
    _ ≤ ε * ((n : ℝ) * |(H n).det|)⁻¹ :=
        mul_le_mul_of_nonneg_right hEps.le hInvPos

end TaylorVectorAsymptotics

end Papers.arxiv_2604_25237
