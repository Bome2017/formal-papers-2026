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

public import Papers.arxiv_2604_25237.BiasAndVariance
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Generalized Context-Aware LPR: Consistency and Classical/RSKLPR Specializations

This module formalizes Corollary 1 (`\label{cor:mw_consistency}`) in both its `L²` MSE/consistency
form for the linearized estimator `L_n(x★)` and its `O_P`/convergence-in-probability form for the
unmodified empirical estimator `m̂_n(x★)`, together with the Section 2.1 classical LPR and
Section 2.2 RSKLPR specializations under standard Lean axioms for `arXiv:2604.25237v1`.

## Main declarations

- `Papers.«arxiv-2604.25237».mse_linearizedEstimator_eq_var_add_bias_sq`,
  `Papers.«arxiv-2604.25237».exists_mse_linearizedEstimator_add_isBigO`,
  `Papers.«arxiv-2604.25237».isBigO_mse_linearizedEstimator`,
  `Papers.«arxiv-2604.25237».tendsto_mse_linearizedEstimator`,
  `Papers.«arxiv-2604.25237».tendsto_eLpNorm_linearizedEstimator`,
  `Papers.«arxiv-2604.25237».tendstoInMeasure_linearizedEstimator`:
  MSE decomposition, `O(‖H_n‖^{2(p+1)}) + O((n |det H_n|)⁻¹)` rate, and `L²`/in-probability
  consistency for `linearizedEstimator`.
- `Papers.«arxiv-2604.25237».boundedInProb_sampleEstimator_sub_div_rate`,
  `Papers.«arxiv-2604.25237».tendstoInMeasure_sampleEstimator`,
  `Papers.«arxiv-2604.25237».tendstoInMeasure_sampleEstimator_of_exactSelection`:
  `O_P(‖H_n‖^{p+1} + (n |det H_n|)^{-1/2})` rate and consistency in probability for unmodified
  `sampleEstimator`, and specialization under exact context selection.
- `Papers.«arxiv-2604.25237».standardLprKernel_effectivePopLoss_eq`,
  `Papers.«arxiv-2604.25237».standardLpr_localLinear_bias_var`:
  Section 2.1 specialization of the population loss, `O(‖H_n‖^2)` bias, and
  `O((n |det H_n|)⁻¹)` variance for classical context-free local linear regression (`p = 1`).
- `Papers.«arxiv-2604.25237».rsklprTarget_isUniqueMin`:
  Section 2.2 unique optimality of `rsklprTarget` for the squared-density population loss.

## Source correspondence

- Section 2.1 (`gclpr.tex:102-112`, `\label{eq:lpr_pop}`)
- Section 2.2 (`gclpr.tex:137-143`, `\label{eq:rsk_pop}`)
- Section 5.2 Corollary 1 (`gclpr.tex:490-507`, `\label{cor:mw_consistency}`)

## Formalization notes

See `README.md#formalization-notes`: because the unmodified estimator `sampleEstimator` need not
have finite unconditional moments, the `L²` MSE rate and `L²` convergence are proved for
`linearizedEstimator`, while `sampleEstimator` satisfies the matching `O_P` rate and convergence
in probability via Slutsky coupling.
-/

public section

namespace Papers.arxiv_2604_25237

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped BigOperators Matrix NNReal ENNReal

/-! ### Private analytic helpers -/

private lemma abs_le_sq_add_one_div_two' (v : ℝ) : |v| ≤ (v ^ 2 + 1) / 2 := by
  have h : 0 ≤ (|v| - 1) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_abs] at h
  linarith

private lemma isBigO_add_of_nonneg_parts {α : Type*} {l : Filter α}
    {f b₁ b₂ g₁ g₂ : α → ℝ} (hEq : f =ᶠ[l] fun n ↦ b₁ n + b₂ n)
    (hg₁ : ∀ n, 0 ≤ g₁ n) (hg₂ : ∀ n, 0 ≤ g₂ n)
    (hb₁ : b₁ =O[l] g₁) (hb₂ : b₂ =O[l] g₂) :
    f =O[l] (fun n ↦ g₁ n + g₂ n) := by
  have h1 : g₁ =O[l] (fun n ↦ g₁ n + g₂ n) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (hg₁ n),
      Real.norm_of_nonneg (add_nonneg (hg₁ n) (hg₂ n))]
    exact le_add_of_nonneg_right (hg₂ n)
  have h2 : g₂ =O[l] (fun n ↦ g₁ n + g₂ n) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (hg₂ n),
      Real.norm_of_nonneg (add_nonneg (hg₁ n) (hg₂ n))]
    exact le_add_of_nonneg_left (hg₁ n)
  exact ((hb₁.trans h1).add (hb₂.trans h2)).congr' hEq.symm EventuallyEq.rfl

private lemma tendsto_rate_zero {d : ℕ} (p : ℕ) {K₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : ℕ → Matrix (Fin d) (Fin d) ℝ} (hK : IsEuclideanKernelRegular p K₀ H) :
    Tendsto (fun n ↦ (bandwidthOpNorm (H n)) ^ (p + 1) +
        ((n : ℝ) * |(H n).det|) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ (bandwidthOpNorm (H n)) ^ (p + 1)) atTop (𝓝 0) := by
    simpa [zero_pow (Nat.succ_ne_zero p)] using hK.tendsto_opNorm_zero.pow (p + 1)
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hK.tendsto_nh_top
  simpa using h1.add h2

private lemma isProbabilityMeasure_fst_of_compProd' {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)} [IsMarkovKernel κ]
    {κX : Kernel (EuclideanSpace ℝ (Fin d)) 𝒳} {κY : Kernel 𝒳 ℝ}
    [IsSFiniteKernel κX] [IsMarkovKernel κY]
    (hκ : κ = κX ⊗ₖ (κY.comap Prod.snd measurable_snd)) (u : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (κX u) := by
  refine ⟨?_⟩
  have h1 : (κ u) Set.univ = 1 := measure_univ
  have hκu : κ u = (κX ⊗ₖ (κY.comap Prod.snd measurable_snd)) u := congrArg (· u) hκ
  rw [hκu, Kernel.compProd_apply MeasurableSet.univ κX _ u] at h1
  simpa [lintegral_one] using h1

/-! ### Corollary 1: Consistency for the context-smoothed target -/

section CorollaryOne

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {d p J : ℕ}
  {𝒞 Η : Fin J → Type*} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ}
  {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)}
  [IsMarkovKernel κ] {fZ : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : 𝒳}
  {H : ℕ → Matrix (Fin d) (Fin d) ℝ}

/-- MSE bias-variance decomposition for `linearizedEstimator` around `m_W(z; x★)`
(Section 5.2 Corollary 1, `\label{cor:mw_consistency}`). -/
theorem mse_linearizedEstimator_eq_var_add_bias_sq
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar) :
    ∀ᶠ n in atTop,
      ∫ ω, (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω -
          𝒟.smoothedMean κ xStar (𝒟.chart xStar)) ^ 2 ∂P =
        Var[linearizedEstimator p 𝒟 κ fZ H X Y xStar n; P] +
          ((∫ ω, linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω ∂P) -
            𝒟.smoothedMean κ xStar (𝒟.chart xStar)) ^ 2 := by
  refine (eventually_memLp_linearizedEstimator hData hK hCtx hSupp hRes).mono fun n hMem ↦ ?_
  let L := linearizedEstimator p 𝒟 κ fZ H X Y xStar n
  let mW := 𝒟.smoothedMean κ xStar (𝒟.chart xStar)
  have hL1 : Integrable L P := hMem.integrable one_le_two
  have hL2 : Integrable (fun ω ↦ L ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hMem.aestronglyMeasurable).mp hMem
  have hExpand : (fun ω ↦ (L ω - mW) ^ 2) =
      fun ω ↦ (L ω ^ 2 - 2 * mW * L ω) + mW ^ 2 := by
    ext ω; ring
  have hSub : Integrable (fun ω ↦ L ω ^ 2 - 2 * mW * L ω) P :=
    hL2.sub (hL1.const_mul (2 * mW))
  have hVar : Var[L; P] = (∫ ω, L ω ^ 2 ∂P) - (∫ ω, L ω ∂P) ^ 2 := variance_eq_sub hMem
  change ∫ ω, (L ω - mW) ^ 2 ∂P = Var[L; P] + ((∫ ω, L ω ∂P) - mW) ^ 2
  rw [hExpand, integral_add hSub (integrable_const _),
    integral_sub hL2 (hL1.const_mul (2 * mW)), integral_const_mul, integral_const, probReal_univ,
    one_smul, hVar]
  ring

/-- Additive MSE decomposition `𝔼[(L_n(x★) - m_W)^2] = O(‖H_n‖^{2(p+1)}) + O((n |det H_n|)⁻¹)`
with explicit polynomial-bias and variance summands
(Section 5.2 Corollary 1, `\label{cor:mw_consistency}`). -/
theorem exists_mse_linearizedEstimator_add_isBigO
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    ∃ b₁ b₂ : ℕ → ℝ,
      (∀ᶠ n in atTop,
        ∫ ω, (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω -
            𝒟.smoothedMean κ xStar (𝒟.chart xStar)) ^ 2 ∂P = b₁ n + b₂ n) ∧
      b₁ =O[atTop] (fun n ↦ (bandwidthOpNorm (H n)) ^ (2 * (p + 1))) ∧
      b₂ =O[atTop] (fun n ↦ ((n : ℝ) * |(H n).det|)⁻¹) := by
  let b₁ : ℕ → ℝ := fun n ↦
    ((∫ ω, linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω ∂P) -
      𝒟.smoothedMean κ xStar (𝒟.chart xStar)) ^ 2
  let b₂ : ℕ → ℝ := fun n ↦ Var[linearizedEstimator p 𝒟 κ fZ H X Y xStar n; P]
  refine ⟨b₁, b₂, ?_, ?_, ?_⟩
  · exact (mse_linearizedEstimator_eq_var_add_bias_sq hData hK hCtx hSupp hRes).mono
      fun n hn ↦ by simpa only [b₁, b₂, add_comm] using hn
  · have hBias := (isBigO_bias_linearizedEstimator hData hK hCtx hSupp hRes).pow 2
    simpa only [b₁, ← pow_mul, mul_comm (p + 1) 2] using hBias
  · have hVar := (isLittleO_var_linearizedEstimator hData hK hCtx hSupp hRes hPos).isBigO
    have hLead : (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹ *
          asympVarianceCoeff p 𝒟 κ fZ xStar) =O[atTop]
        (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹) := by
      simpa only [mul_comm] using
        (isBigO_refl (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹) atTop).const_mul_left
          (asympVarianceCoeff p 𝒟 κ fZ xStar)
    exact (hVar.add hLead).congr' (Eventually.of_forall fun n ↦ by dsimp only [b₂]; ring)
      EventuallyEq.rfl

/-- Combined MSE rate `𝔼[(L_n(x★) - m_W(z; x★))^2] = O(‖H_n‖^{2(p+1)} + (n |det H_n|)⁻¹)`
(Section 5.2 Corollary 1, `\label{cor:mw_consistency}`). -/
theorem isBigO_mse_linearizedEstimator
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    (fun n ↦ ∫ ω, (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω -
        𝒟.smoothedMean κ xStar (𝒟.chart xStar)) ^ 2 ∂P) =O[atTop]
      (fun n ↦ (bandwidthOpNorm (H n)) ^ (2 * (p + 1)) + ((n : ℝ) * |(H n).det|)⁻¹) := by
  rcases exists_mse_linearizedEstimator_add_isBigO hData hK hCtx hSupp hRes hPos with
    ⟨b₁, b₂, hEq, hb₁, hb₂⟩
  exact isBigO_add_of_nonneg_parts hEq
    (fun n ↦ pow_nonneg (bandwidthOpNorm_nonneg (H n)) _)
    (fun n ↦ inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _))) hb₁ hb₂

/-- Mean-squared error convergence `𝔼[(L_n(x★) - m_W(z; x★))^2] → 0`
(Section 5.2 Corollary 1, `\label{cor:mw_consistency}`). -/
theorem tendsto_mse_linearizedEstimator
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    Tendsto (fun n ↦ ∫ ω, (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω -
        𝒟.smoothedMean κ xStar (𝒟.chart xStar)) ^ 2 ∂P) atTop (𝓝 0) := by
  have hPow : Tendsto (fun n ↦ (bandwidthOpNorm (H n)) ^ (2 * (p + 1))) atTop (𝓝 0) := by
    simpa [zero_pow (by omega : 2 * (p + 1) ≠ 0)] using
      hK.tendsto_opNorm_zero.pow (2 * (p + 1))
  have hInv : Tendsto (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hK.tendsto_nh_top
  exact (isBigO_mse_linearizedEstimator hData hK hCtx hSupp hRes hPos).trans_tendsto
    (by simpa using hPow.add hInv)

/-- `L²(P)` norm consistency `‖L_n(x★) - m_W(z; x★)‖_{L²(P)} → 0`
(Section 5.2 Corollary 1, `\label{cor:mw_consistency}`). -/
theorem tendsto_eLpNorm_linearizedEstimator
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω -
        𝒟.smoothedMean κ xStar (𝒟.chart xStar)) 2 P) atTop (𝓝 0) := by
  let mW := 𝒟.smoothedMean κ xStar (𝒟.chart xStar)
  have hEv : ∀ᶠ n in atTop,
      eLpNorm (fun ω ↦ linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) 2 P =
        ENNReal.ofReal ((∫ ω, (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) ^ 2 ∂P) ^
          (2 : ℝ)⁻¹) := by
    refine (eventually_memLp_linearizedEstimator hData hK hCtx hSupp hRes).mono fun n hMem ↦ ?_
    have hDiffMem : MemLp (fun ω ↦ linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) 2 P :=
      hMem.sub (memLp_const mW)
    have hLp := hDiffMem.eLpNorm_eq_integral_rpow_norm two_ne_zero (by norm_num)
    simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs] using hLp
  have hMse := tendsto_mse_linearizedEstimator hData hK hCtx hSupp hRes hPos
  have hSqrt : Tendsto (fun n ↦ (∫ ω, (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) ^ 2 ∂P) ^
      (2 : ℝ)⁻¹) atTop (𝓝 0) := by
    rw [← Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
    exact hMse.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹))
  have hOfReal : Tendsto (fun n ↦ ENNReal.ofReal
      ((∫ ω, (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) ^ 2 ∂P) ^ (2 : ℝ)⁻¹))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal hSqrt
  exact hOfReal.congr' (hEv.mono fun _ h ↦ h.symm)

/-- Convergence in probability `L_n(x★) →^P m_W(z; x★)`
(Section 5.2 Corollary 1, `\label{cor:mw_consistency}`). -/
theorem tendstoInMeasure_linearizedEstimator
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    TendstoInMeasure P (linearizedEstimator p 𝒟 κ fZ H X Y xStar) atTop
      (fun _ ↦ 𝒟.smoothedMean κ xStar (𝒟.chart xStar)) :=
  tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (tendsto_eLpNorm_linearizedEstimator hData hK hCtx hSupp hRes hPos)

/-- Stochastic boundedness `m̂_n(x★) - m_W(z; x★) = O_P(‖H_n‖^{p+1} + (n |det H_n|)^{-1/2})`
for the unmodified empirical GC-LPR estimator
(Section 5.2 Corollary 1, `\label{cor:mw_consistency}`). -/
theorem boundedInProb_sampleEstimator_sub_div_rate
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    ∀ δ > 0, ∃ C > 0, ∀ᶠ n in atTop,
      P {ω | C < |(sampleEstimator p 𝒟 H X Y xStar n ω -
          𝒟.smoothedMean κ xStar (𝒟.chart xStar)) /
        ((bandwidthOpNorm (H n)) ^ (p + 1) + ((n : ℝ) * |(H n).det|) ^ (-(1 / 2 : ℝ)))|} ≤
        ENNReal.ofReal δ := by
  intro δ hδ
  let mW := 𝒟.smoothedMean κ xStar (𝒟.chart xStar)
  let rate : ℕ → ℝ := fun n ↦
    (bandwidthOpNorm (H n)) ^ (p + 1) + ((n : ℝ) * |(H n).det|) ^ (-(1 / 2 : ℝ))
  rcases (isBigO_mse_linearizedEstimator hData hK hCtx hSupp hRes hPos).bound with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  let C₁ : ℝ := Real.sqrt (4 * M / δ) + 1
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₁_sq : 4 * M / δ < C₁ ^ 2 := by
    have hSqrt : Real.sqrt (4 * M / δ) < C₁ := by dsimp [C₁]; linarith
    have hSq := pow_lt_pow_left₀ hSqrt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hM_pos.le) hδ.le)] at hSq
  have hMarkovBound : (2 * M) / C₁ ^ 2 ≤ δ / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hC₁_pos)]
    have h1 : 4 * M < δ * C₁ ^ 2 := (div_lt_iff₀' hδ).mp hC₁_sq
    linarith
  refine ⟨2 * C₁, mul_pos two_pos hC₁_pos, ?_⟩
  have hSlutsky := (tendstoInMeasure_iff_dist.mp
    (tendstoInMeasure_sampleEstimator_sub_linearizedEstimator_div_rate
      hData hK hCtx hSupp hPos hRes)) C₁ hC₁_pos
  have hSlutskyEv : ∀ᶠ n in atTop,
      P {ω | C₁ ≤ dist ((sampleEstimator p 𝒟 H X Y xStar n ω -
        linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω) / rate n) 0} ≤
        ENNReal.ofReal (δ / 2) :=
    (ENNReal.tendsto_nhds_zero.mp hSlutsky) (ENNReal.ofReal (δ / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hδ))
  have hMemL := eventually_memLp_linearizedEstimator hData hK hCtx hSupp hRes
  filter_upwards [hM₀, hMemL, hSlutskyEv, hK.tendsto_nh_top.eventually_gt_atTop 0] with
    n hnM hMem hSlut LePos
  have hRate1 : ((n : ℝ) * |(H n).det|) ^ (-(1 / 2 : ℝ)) ≤ rate n :=
    le_add_of_nonneg_left (pow_nonneg (bandwidthOpNorm_nonneg (H n)) _)
  have hRate2 : (bandwidthOpNorm (H n)) ^ (p + 1) ≤ rate n :=
    le_add_of_nonneg_right (Real.rpow_nonneg LePos.le _)
  have hRatePos : 0 < rate n := lt_of_lt_of_le (Real.rpow_pos_of_pos LePos _) hRate1
  have hInvSq : ((n : ℝ) * |(H n).det|)⁻¹ ≤ (rate n) ^ 2 := by
    have hSq : (((n : ℝ) * |(H n).det|) ^ (-(1 / 2 : ℝ))) ^ 2 =
        ((n : ℝ) * |(H n).det|)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul LePos.le]
      norm_num [Real.rpow_neg_one]
    rw [← hSq]
    exact pow_le_pow_left₀ (Real.rpow_nonneg LePos.le _) hRate1 2
  have hPowSq : (bandwidthOpNorm (H n)) ^ (2 * (p + 1)) ≤ (rate n) ^ 2 := by
    rw [mul_comm 2 (p + 1), pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (bandwidthOpNorm_nonneg (H n)) _) hRate2 2
  have hMseRate : ∫ ω, ((linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n) ^ 2 ∂P ≤
      2 * M := by
    have hMseNn : 0 ≤ ∫ ω, (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hSumNn : 0 ≤ (bandwidthOpNorm (H n)) ^ (2 * (p + 1)) + ((n : ℝ) * |(H n).det|)⁻¹ :=
      add_nonneg (pow_nonneg (bandwidthOpNorm_nonneg (H n)) _) (inv_nonneg.mpr LePos.le)
    rw [Real.norm_of_nonneg hMseNn, Real.norm_of_nonneg hSumNn] at hnM
    have hLe : ∫ ω, (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) ^ 2 ∂P ≤
        M * (2 * (rate n) ^ 2) := by
      calc
        ∫ ω, (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) ^ 2 ∂P
          ≤ M₀ * ((bandwidthOpNorm (H n)) ^ (2 * (p + 1)) + ((n : ℝ) * |(H n).det|)⁻¹) := hnM
        _ ≤ M * ((bandwidthOpNorm (H n)) ^ (2 * (p + 1)) + ((n : ℝ) * |(H n).det|)⁻¹) :=
            mul_le_mul_of_nonneg_right (le_max_left M₀ 1) hSumNn
        _ ≤ M * ((rate n) ^ 2 + (rate n) ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hPowSq hInvSq) hM_pos.le
        _ = M * (2 * (rate n) ^ 2) := by ring
    have hDivEq : (fun ω ↦ ((linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n) ^ 2) =
        fun ω ↦ (rate n)⁻¹ ^ 2 * (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) ^ 2 := by
      ext ω; ring
    rw [hDivEq, integral_const_mul]
    calc
      (rate n)⁻¹ ^ 2 * ∫ ω, (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) ^ 2 ∂P
        ≤ (rate n)⁻¹ ^ 2 * (M * (2 * (rate n) ^ 2)) := mul_le_mul_of_nonneg_left hLe (sq_nonneg _)
      _ = 2 * M := by field_simp [hRatePos.ne']
  have hDiffMem : MemLp (fun ω ↦ (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n)
      2 P := by
    have hEq : (fun ω ↦ (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n) =
        fun ω ↦ (rate n)⁻¹ * (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) := by
      ext ω; ring
    rw [hEq]
    exact (hMem.sub (memLp_const mW)).const_mul (rate n)⁻¹
  have hDiffSqInt : Integrable
      (fun ω ↦ ((linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n) ^ 2) P :=
    (memLp_two_iff_integrable_sq hDiffMem.aestronglyMeasurable).mp hDiffMem
  have hLinBound :
      P {ω | C₁ ≤ |(linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n|} ≤
        ENNReal.ofReal (δ / 2) := by
    have hSubSet : {ω | C₁ ≤ |(linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n|} ⊆
        {ω | C₁ ^ 2 ≤ ((linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n) ^ 2} := by
      intro ω hω
      change C₁ ^ 2 ≤ ((linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n) ^ 2
      rw [← sq_abs ((linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n)]
      exact pow_le_pow_left₀ hC₁_pos.le hω 2
    have hMarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ sq_nonneg _) hDiffSqInt (C₁ ^ 2)
    have hLeReal : P.real {ω | C₁ ^ 2 ≤
        ((linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n) ^ 2} ≤ δ / 2 := by
      calc
        P.real {ω | C₁ ^ 2 ≤ ((linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n) ^ 2}
          ≤ (∫ ω, ((linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n) ^ 2 ∂P) /
              C₁ ^ 2 := (le_div_iff₀' (sq_pos_of_pos hC₁_pos)).mpr hMarkov
        _ ≤ (2 * M) / C₁ ^ 2 := div_le_div_of_nonneg_right hMseRate (sq_nonneg _)
        _ ≤ δ / 2 := hMarkovBound
    refine (measure_mono hSubSet).trans ?_
    rw [← ofReal_measureReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hLeReal
  have hSubUnion : {ω | 2 * C₁ < |(sampleEstimator p 𝒟 H X Y xStar n ω - mW) / rate n|} ⊆
      {ω | C₁ ≤ dist ((sampleEstimator p 𝒟 H X Y xStar n ω -
          linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω) / rate n) 0} ∪
        {ω | C₁ ≤ |(linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n|} := by
    intro ω hω
    by_contra hNot
    rw [Set.mem_union, not_or] at hNot
    have h1' : ¬ C₁ ≤ dist ((sampleEstimator p 𝒟 H X Y xStar n ω -
        linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω) / rate n) 0 := hNot.1
    have h2' : ¬ C₁ ≤ |(linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n| := hNot.2
    have h1 : |(sampleEstimator p 𝒟 H X Y xStar n ω -
        linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω) / rate n| < C₁ := by
      rw [dist_zero_right, Real.norm_eq_abs] at h1'
      exact not_le.mp h1'
    have h2 : |(linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n| < C₁ :=
      not_le.mp h2'
    have hTri : |(sampleEstimator p 𝒟 H X Y xStar n ω - mW) / rate n| ≤
        |(sampleEstimator p 𝒟 H X Y xStar n ω -
            linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω) / rate n| +
          |(linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n| := by
      have hEq : (sampleEstimator p 𝒟 H X Y xStar n ω - mW) / rate n =
          (sampleEstimator p 𝒟 H X Y xStar n ω -
              linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω) / rate n +
            (linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n := by
        ring
      rw [hEq]
      exact abs_add_le _ _
    have hlt : 2 * C₁ < 2 * C₁ := lt_of_lt_of_le hω (hTri.trans (by linarith))
    exact lt_irrefl _ hlt
  calc
    P {ω | 2 * C₁ < |(sampleEstimator p 𝒟 H X Y xStar n ω - mW) / rate n|}
      ≤ P ({ω | C₁ ≤ dist ((sampleEstimator p 𝒟 H X Y xStar n ω -
            linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω) / rate n) 0} ∪
          {ω | C₁ ≤ |(linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n|}) :=
        measure_mono hSubUnion
    _ ≤ P {ω | C₁ ≤ dist ((sampleEstimator p 𝒟 H X Y xStar n ω -
            linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω) / rate n) 0} +
          P {ω | C₁ ≤ |(linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω - mW) / rate n|} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hSlut hLinBound
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

/-- Convergence in probability `m̂_n(x★) →^P m_W(z; x★)` for the unmodified empirical GC-LPR
estimator (Section 5.2 Corollary 1, `\label{cor:mw_consistency}`). -/
theorem tendstoInMeasure_sampleEstimator
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    TendstoInMeasure P (sampleEstimator p 𝒟 H X Y xStar) atTop
      (fun _ ↦ 𝒟.smoothedMean κ xStar (𝒟.chart xStar)) := by
  let mW := 𝒟.smoothedMean κ xStar (𝒟.chart xStar)
  let rate : ℕ → ℝ := fun n ↦
    (bandwidthOpNorm (H n)) ^ (p + 1) + ((n : ℝ) * |(H n).det|) ^ (-(1 / 2 : ℝ))
  have hRateZero : Tendsto rate atTop (𝓝 0) := tendsto_rate_zero p hK
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  rcases ENNReal.lt_iff_exists_real_btwn.mp hτ with ⟨r₀, _, hr₀_lt⟩
  have hr₀_pos : 0 < r₀ := by
    by_contra! hle
    have : ENNReal.ofReal r₀ = 0 := ENNReal.ofReal_eq_zero.mpr hle
    exact lt_irrefl (0 : ℝ≥0∞) (this ▸ hr₀_lt.1)
  rcases boundedInProb_sampleEstimator_sub_div_rate hData hK hCtx hSupp hRes hPos r₀ hr₀_pos with
    ⟨C, hC_pos, hBddEv⟩
  have hRateSmall : ∀ᶠ n in atTop, rate n < ε / C :=
    hRateZero.eventually (gt_mem_nhds (div_pos hε hC_pos))
  filter_upwards [hBddEv, hRateSmall, hK.tendsto_nh_top.eventually_gt_atTop 0] with
    n hBdd hSmall hNhPos
  have hRatePos : 0 < rate n :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hNhPos _)
      (le_add_of_nonneg_left (pow_nonneg (bandwidthOpNorm_nonneg (H n)) _))
  have hSub : {ω | ε ≤ dist (sampleEstimator p 𝒟 H X Y xStar n ω) mW} ⊆
      {ω | C < |(sampleEstimator p 𝒟 H X Y xStar n ω - mW) / rate n|} := by
    intro ω hω
    change ε ≤ dist (sampleEstimator p 𝒟 H X Y xStar n ω) mW at hω
    rw [Real.dist_eq] at hω
    have hC_lt : C < ε / rate n := by
      have h1 : C * rate n < ε := by
        calc
          C * rate n < C * (ε / C) := mul_lt_mul_of_pos_left hSmall hC_pos
          _ = ε := mul_div_cancel₀ ε hC_pos.ne'
      exact (lt_div_iff₀ hRatePos).mpr h1
    have hDiv : ε / rate n ≤ |(sampleEstimator p 𝒟 H X Y xStar n ω - mW) / rate n| := by
      rw [abs_div, abs_of_pos hRatePos]
      exact div_le_div_of_nonneg_right hω hRatePos.le
    exact hC_lt.trans_le hDiv
  exact (measure_mono hSub).trans (hBdd.trans hr₀_lt.2.le)

/-- Under an observation regression model with exact context selection, `sampleEstimator`
converges in probability directly to `m_{ψ_C(x★)}(z)`
(Section 5.2 Corollary 1, `gclpr.tex:449-451, 490-507`). -/
theorem tendstoInMeasure_sampleEstimator_of_exactSelection
    {𝒞₀ : Type*} {ψC : 𝒳 → 𝒞₀} {mCond : 𝒞₀ → EuclideanSpace ℝ (Fin d) → ℝ}
    {σSq : EuclideanSpace ℝ (Fin d) → 𝒞₀ → ℝ}
    {κX : Kernel (EuclideanSpace ℝ (Fin d)) 𝒳} {κY : Kernel 𝒳 ℝ}
    [IsSFiniteKernel κX] [IsMarkovKernel κY]
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar)
    (hModel : IsObservationRegressionModel 𝒟 ψC mCond σSq κX κY)
    (hκ : κ = κX ⊗ₖ (κY.comap Prod.snd measurable_snd))
    (hExact : ∀ x', 𝒟.contextWeight xStar x' ≠ 0 →
      mCond (ψC x') (𝒟.chart xStar) = mCond (ψC xStar) (𝒟.chart xStar)) :
    TendstoInMeasure P (sampleEstimator p 𝒟 H X Y xStar) atTop
      (fun _ ↦ mCond (ψC xStar) (𝒟.chart xStar)) := by
  have : IsProbabilityMeasure (κX (𝒟.chart xStar)) :=
    isProbabilityMeasure_fst_of_compProd' hκ (𝒟.chart xStar)
  rcases hCtx.exists_weight_bound with ⟨Wbar, _, hW_bdd⟩
  rcases hData.exists_local_smooth with ⟨U, _, hzU, _, hIntU, _⟩
  have hIntW : Integrable (𝒟.contextWeight xStar) (κX (𝒟.chart xStar)) :=
    (integrable_const Wbar).mono' hCtx.measurable_weight.aestronglyMeasurable
      (Eventually.of_forall fun x' ↦ by
        rw [Real.norm_of_nonneg (hW_bdd xStar x').1]; exact (hW_bdd xStar x').2)
  have hmW : 𝒟.smoothedMean κ xStar (𝒟.chart xStar) = mCond (ψC xStar) (𝒟.chart xStar) :=
    𝒟.smoothedMean_eq_mCond_of_exactSelection κ hModel hκ hExact
      ((isContextWeightPositiveAt_iff_pos 𝒟 κ xStar).mp hPos) hCtx.measurable_weight
      hIntW (hIntU (𝒟.chart xStar) hzU)
  simpa only [hmW] using tendstoInMeasure_sampleEstimator hData hK hCtx hSupp hRes hPos

end CorollaryOne

/-! ### Section 2.1 & 2.2 faithful specializations -/

section ClassicalAndRsklprSpecializations

section StandardLprSpecialization

universe u₁ u₂

/-- For `standardLprKernel`, the conditional context weight `γ_z(u)` equals `1` identically. -/
lemma standardLprKernel_condWeight {d : ℕ} (K₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsMarkovKernel κ] (z u : EuclideanSpace ℝ (Fin d)) :
    (standardLprKernel.{u₁, u₂} d K₀).condWeight κ z u = 1 := by
  rw [DecomposedKernel.condWeight_apply]
  simp

/-- For `standardLprKernel`, `m_W(u; z)` reduces to the ordinary conditional expectation
`𝔼[Y | Z = u]`. -/
lemma standardLprKernel_smoothedMean {d : ℕ} (K₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsMarkovKernel κ] (z u : EuclideanSpace ℝ (Fin d)) :
    (standardLprKernel.{u₁, u₂} d K₀).smoothedMean κ z u = ∫ xy, xy.2 ∂(κ u) := by
  rw [DecomposedKernel.smoothedMean_apply, standardLprKernel_condWeight.{u₁, u₂}, div_one,
    DecomposedKernel.condWeightedResponse_apply]
  simp

/-- Classical LPR population reduction: for `𝒟 = standardLprKernel d K₀` and any Markov kernel
`κ`, `γ_z(u) = 1` and `𝒟.effectivePopLoss` equals the standard LPR population objective
`\int (m(u) - g_z(u; β))^2 K_{0,H}(u - z) f_Z(u) du` (Section 2.1, `\label{eq:lpr_pop}`). -/
theorem standardLprKernel_effectivePopLoss_eq {d p : ℕ}
    (K₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsMarkovKernel κ] (H : Matrix (Fin d) (Fin d) ℝ)
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (β : MultiIndex d p → ℝ) :
    (∀ u, (standardLprKernel.{u₁, u₂} d K₀).condWeight κ z u = 1) ∧
      (standardLprKernel.{u₁, u₂} d K₀).effectivePopLoss κ p H fZ z β =
        ∫ u, ((standardLprKernel.{u₁, u₂} d K₀).smoothedMean κ z u - localPoly z u β) ^ 2 *
          rescaledKernel K₀ H (u - z) * fZ u := by
  refine ⟨fun u ↦ standardLprKernel_condWeight.{u₁, u₂} K₀ κ z u, ?_⟩
  rw [DecomposedKernel.effectivePopLoss_apply]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp

private lemma standardLprKernel_isContextKernelRegularAt {d : ℕ}
    (K₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsMarkovKernel κ] (z : EuclideanSpace ℝ (Fin d)) :
    IsContextKernelRegularAt (standardLprKernel.{u₁, u₂} d K₀) κ z where
  symm_factor j := Fin.elim0 j
  nonneg_factor j := Fin.elim0 j
  exists_upper_bound := ⟨Fin.elim0, fun j ↦ Fin.elim0 j⟩
  measurable_weight := by
    have hEq : (standardLprKernel.{u₁, u₂} d K₀).contextWeight z = fun _ ↦ 1 := by
      ext u; exact standardLprKernel_contextWeight.{u₁, u₂} d K₀ z u
    rw [hEq]; exact measurable_const
  locally_lipschitz := ⟨0, le_rfl, 1, zero_lt_one, fun u _ ↦ by simp⟩

private lemma standardLprKernel_isContextWeightPositiveAt {d : ℕ}
    (K₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsMarkovKernel κ] (z : EuclideanSpace ℝ (Fin d)) :
    IsContextWeightPositiveAt (standardLprKernel.{u₁, u₂} d K₀) κ z := by
  rw [isContextWeightPositiveAt_iff_pos, standardLprKernel_condWeight.{u₁, u₂}]
  exact zero_lt_one

/-- Classical local linear (`p = 1`) specialization of GC-LPR: under `𝒟 = standardLprKernel d K₀`,
the linearized estimator recovers bias `O(‖H_n‖^2)`, exact asymptotic variance expansion, and
variance rate `O((n |det H_n|)⁻¹)` (Section 2.1). -/
theorem standardLpr_localLinear_bias_var {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Y : ℕ → Ω → ℝ}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {Y₀ : Ω → ℝ}
    {K₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) × ℝ)} [IsMarkovKernel κ]
    {fZ : EuclideanSpace ℝ (Fin d) → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    {H : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hData : IsDesignSmoothAt (p := 1) P X Y X₀ Y₀ (standardLprKernel.{u₁, u₂} d K₀) κ fZ z)
    (hK : IsEuclideanKernelRegular 1 K₀ H) (hSupp : HasCompactSupport K₀)
    (hRes : IsResidualMomentRegularAt (standardLprKernel.{u₁, u₂} d K₀) κ z) :
    ((fun n ↦ (∫ ω, linearizedEstimator 1 (standardLprKernel.{u₁, u₂} d K₀) κ fZ H X Y z n ω ∂P) -
        ∫ xy, xy.2 ∂(κ z)) =O[atTop] (fun n ↦ (bandwidthOpNorm (H n)) ^ 2)) ∧
      ((fun n : ℕ ↦ Var[linearizedEstimator 1 (standardLprKernel.{u₁, u₂} d K₀) κ fZ H X Y z n; P] -
          ((n : ℝ) * |(H n).det|)⁻¹ *
            asympVarianceCoeff 1 (standardLprKernel.{u₁, u₂} d K₀) κ fZ z) =o[atTop]
        (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹)) ∧
      ((fun n : ℕ ↦
          Var[linearizedEstimator 1 (standardLprKernel.{u₁, u₂} d K₀) κ fZ H X Y z n; P]) =O[atTop]
        (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹)) := by
  have hCtx := standardLprKernel_isContextKernelRegularAt.{u₁, u₂} K₀ κ z
  have hPos := standardLprKernel_isContextWeightPositiveAt.{u₁, u₂} K₀ κ z
  have hK' : IsEuclideanKernelRegular 1 (standardLprKernel.{u₁, u₂} d K₀).baseKernel H :=
    (standardLprKernel_baseKernel.{u₁, u₂} d K₀).symm ▸ hK
  have hSupp' : HasCompactSupport (standardLprKernel.{u₁, u₂} d K₀).baseKernel :=
    (standardLprKernel_baseKernel.{u₁, u₂} d K₀).symm ▸ hSupp
  have hBias : (fun n ↦
      (∫ ω, linearizedEstimator 1 (standardLprKernel.{u₁, u₂} d K₀) κ fZ H X Y z n ω ∂P) -
        ∫ xy, xy.2 ∂(κ z)) =O[atTop] (fun n ↦ (bandwidthOpNorm (H n)) ^ 2) := by
    have hB := isBigO_bias_linearizedEstimator hData hK' hCtx hSupp' hRes
    simpa only [standardLprKernel_chart.{u₁, u₂}, id_eq,
      standardLprKernel_smoothedMean.{u₁, u₂}] using hB
  have hVarExp := isLittleO_var_linearizedEstimator hData hK' hCtx hSupp' hRes hPos
  have hLead : (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹ *
        asympVarianceCoeff 1 (standardLprKernel.{u₁, u₂} d K₀) κ fZ z) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹) := by
    simpa only [mul_comm] using
      (isBigO_refl (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹) atTop).const_mul_left
        (asympVarianceCoeff 1 (standardLprKernel.{u₁, u₂} d K₀) κ fZ z)
  have hVarO : (fun n : ℕ ↦
      Var[linearizedEstimator 1 (standardLprKernel.{u₁, u₂} d K₀) κ fZ H X Y z n; P]) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹) :=
    (hVarExp.isBigO.add hLead).congr' (Eventually.of_forall fun n ↦ by ring) EventuallyEq.rfl
  exact ⟨hBias, hVarExp, hVarO⟩

end StandardLprSpecialization

/-- RSKLPR population optimality: when `0 < ∫ v, (f v)^2` and both `(f v)^2` and `v^2 (f v)^2`
are Lebesgue integrable, `rsklprTarget f` is the unique global minimizer of
`α ↦ ∫ v, (v - α)^2 (f v)^2` (Section 2.2). -/
theorem rsklprTarget_isUniqueMin {f : ℝ → ℝ}
    (hPos : 0 < ∫ v, (f v) ^ 2)
    (hInt2 : Integrable (fun v ↦ v ^ 2 * (f v) ^ 2) volume)
    (hInt0 : Integrable (fun v ↦ (f v) ^ 2) volume) :
    (∀ α : ℝ, (∫ v, (v - rsklprTarget f) ^ 2 * (f v) ^ 2) ≤
        ∫ v, (v - α) ^ 2 * (f v) ^ 2) ∧
      (∀ α : ℝ,
        (∫ v, (v - α) ^ 2 * (f v) ^ 2) = (∫ v, (v - rsklprTarget f) ^ 2 * (f v) ^ 2) ↔
          α = rsklprTarget f) := by
  have hInt1 : Integrable (fun v ↦ v * (f v) ^ 2) volume := by
    refine ((hInt2.add hInt0).div_const 2).mono'
      (measurable_id.aestronglyMeasurable.mul hInt0.aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (f v))]
    calc
      |v| * (f v) ^ 2 ≤ ((v ^ 2 + 1) / 2) * (f v) ^ 2 :=
        mul_le_mul_of_nonneg_right (abs_le_sq_add_one_div_two' v) (sq_nonneg (f v))
      _ = (v ^ 2 * (f v) ^ 2 + (f v) ^ 2) / 2 := by ring
  set μ := rsklprTarget f
  have hOrth : ∫ v, (v - μ) * (f v) ^ 2 = 0 := by
    have hEq : (fun v ↦ (v - μ) * (f v) ^ 2) = fun v ↦ v * (f v) ^ 2 - μ * (f v) ^ 2 := by
      ext v; ring
    rw [hEq, integral_sub hInt1 (hInt0.const_mul μ), integral_const_mul,
      show μ = (∫ v, v * (f v) ^ 2) / (∫ v, (f v) ^ 2) from rsklprTarget_def f,
      div_mul_cancel₀ _ hPos.ne', sub_self]
  have hIntMuSq : Integrable (fun v ↦ (v - μ) ^ 2 * (f v) ^ 2) volume := by
    have hEq : (fun v ↦ (v - μ) ^ 2 * (f v) ^ 2) =
        fun v ↦ (v ^ 2 * (f v) ^ 2 - 2 * μ * (v * (f v) ^ 2)) + μ ^ 2 * (f v) ^ 2 := by
      ext v; ring
    exact hEq ▸ (hInt2.sub (hInt1.const_mul (2 * μ))).add (hInt0.const_mul (μ ^ 2))
  have hIntCross : Integrable (fun v ↦ (v - μ) * (f v) ^ 2) volume := by
    have hEq : (fun v ↦ (v - μ) * (f v) ^ 2) = fun v ↦ v * (f v) ^ 2 - μ * (f v) ^ 2 := by
      ext v; ring
    exact hEq ▸ hInt1.sub (hInt0.const_mul μ)
  have hDecomp : ∀ α : ℝ,
      ∫ v, (v - α) ^ 2 * (f v) ^ 2 =
        (∫ v, (v - μ) ^ 2 * (f v) ^ 2) + (∫ v, (f v) ^ 2) * (α - μ) ^ 2 := fun α ↦ by
    have hExpand : (fun v ↦ (v - α) ^ 2 * (f v) ^ 2) =
        fun v ↦ ((v - μ) ^ 2 * (f v) ^ 2 + 2 * (μ - α) * ((v - μ) * (f v) ^ 2)) +
          (α - μ) ^ 2 * (f v) ^ 2 := by
      ext v; ring
    have hC : Integrable (fun v ↦ 2 * (μ - α) * ((v - μ) * (f v) ^ 2)) volume :=
      hIntCross.const_mul (2 * (μ - α))
    have hSum : Integrable
        (fun v ↦ (v - μ) ^ 2 * (f v) ^ 2 + 2 * (μ - α) * ((v - μ) * (f v) ^ 2)) volume :=
      hIntMuSq.add hC
    rw [hExpand, integral_add hSum (hInt0.const_mul _),
      integral_add hIntMuSq hC, integral_const_mul, integral_const_mul, hOrth, mul_zero, add_zero,
      mul_comm ((α - μ) ^ 2)]
  refine ⟨fun α ↦ ?_, fun α ↦ ?_⟩
  · rw [hDecomp α]
    exact le_add_of_nonneg_right (mul_nonneg hPos.le (sq_nonneg _))
  · rw [hDecomp α]
    refine ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq, sub_self, sq, mul_zero, mul_zero, add_zero]⟩
    have hProd : (∫ v, (f v) ^ 2) * (α - μ) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hProd with hI | hsq
    · exact absurd hI hPos.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

end ClassicalAndRsklprSpecializations

end Papers.arxiv_2604_25237
