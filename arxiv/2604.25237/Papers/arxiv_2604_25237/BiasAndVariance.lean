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
public import Papers.arxiv_2604_25237.SampleVectors
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.Matrix

/-!
# Generalized Context-Aware LPR: Asymptotic Bias, Variance, and Slutsky Linearization

This module formalizes the asymptotic bias, asymptotic variance, and Slutsky linearization
coupling for the GC-LPR estimator under standard Lean axioms for `arXiv:2604.25237v1`.

## Main declarations

- `Papers.arxiv_2604_25237.sampleEstimator`, `Papers.arxiv_2604_25237.linearizedEstimator`,
  `Papers.arxiv_2604_25237.asympVarianceCoeff`:
  empirical GC-LPR estimator `m̂_n(x★)`, linearized estimator `L_n(x★)`, and asymptotic variance
  constant.
- `Papers.arxiv_2604_25237.eventually_memLp_linearizedEstimator`,
  `Papers.arxiv_2604_25237.eventually_integrable_linearizedEstimator_of_localL1`,
  `Papers.arxiv_2604_25237.isBigO_bias_linearizedEstimator_of_localL1`,
  `Papers.arxiv_2604_25237.isBigO_bias_linearizedEstimator`,
  `Papers.arxiv_2604_25237.bias_linearizedEstimator_decomp`,
  `Papers.arxiv_2604_25237.isBigO_bias_linearizedEstimator_of_exactSelection_of_localL1`,
  `Papers.arxiv_2604_25237.isBigO_bias_linearizedEstimator_of_exactSelection`:
  bias decomposition and `O(‖H_n‖^{p+1})` polynomial bias rate for `L_n(x★)` (in both sharp
  local-`L¹` and Assumption 5 forms).
- `Papers.arxiv_2604_25237.tendsto_scaled_var_linearizedEstimator`,
  `Papers.arxiv_2604_25237.isLittleO_var_linearizedEstimator`,
  `Papers.arxiv_2604_25237.asympVarianceCoeff_eq_of_observationModel`,
  `Papers.arxiv_2604_25237.isLittleO_var_linearizedEstimator_of_observationModel`:
  asymptotic variance expansion for `L_n(x★)` and its observation-model specialization.
- `Papers.arxiv_2604_25237.sampleEstimator_sub_linearizedEstimator_eq`,
  `Papers.arxiv_2604_25237.tendstoInMeasure_sampleEstimator_sub_linearizedEstimator_div_rate`:
  exact algebraic coupling and Slutsky convergence `m̂_n(x★) - L_n(x★) = o_P(rate_n)`.

## Source correspondence

- Section 5.2 Proposition 1 (`gclpr.tex:425-455`) and Appendix A.3
  (`gclpr.tex:913-950`)
- Section 5.2 Proposition 2 (`gclpr.tex:459-480`) and Appendix A.4
  (`gclpr.tex:952-1023`)

## Formalization notes

See `README.md#formalization-notes`: the unmodified estimator `sampleEstimator` need not have finite
unconditional moments (`Counterexample 1`), so moment statements are formulated for
`linearizedEstimator` and coupled to `sampleEstimator` via
`o_P(‖H_n‖^{p+1} + (n |det H_n|)^{-1/2})` convergence.
-/

public section

namespace Papers.arxiv_2604_25237

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped BigOperators Matrix Matrix.Norms.Elementwise NNReal ENNReal

/-! ### Canonical estimator, linearized estimator, and asymptotic variance constant -/

/-- Sample-indexed empirical GC-LPR intercept estimator `m̂_n(x★)`. -/
noncomputable def sampleEstimator {Ω 𝒳 : Type*} {d J : ℕ} {𝒞 Η : Fin J → Type*}
    (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ)
    (xStar : 𝒳) (n : ℕ) (ω : Ω) : ℝ :=
  𝒟.estimator p (H n) xStar (fun i : Fin n ↦ X i ω) (fun i : Fin n ↦ Y i ω)

lemma sampleEstimator_def {Ω 𝒳 : Type*} {d J : ℕ} {𝒞 Η : Fin J → Type*}
    (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ)
    (xStar : 𝒳) (n : ℕ) :
    sampleEstimator p 𝒟 H X Y xStar n = fun ω ↦
      𝒟.estimator p (H n) xStar (fun i : Fin n ↦ X i ω) (fun i : Fin n ↦ Y i ω) := by rfl

@[simp]
lemma sampleEstimator_apply {Ω 𝒳 : Type*} {d J : ℕ} {𝒞 Η : Fin J → Type*}
    (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ)
    (xStar : 𝒳) (n : ℕ) (ω : Ω) :
    sampleEstimator p 𝒟 H X Y xStar n ω =
      𝒟.estimator p (H n) xStar (fun i : Fin n ↦ X i ω) (fun i : Fin n ↦ Y i ω) := by rfl

/-- Linearized GC-LPR estimator `L_n(x★) = m_W(z; x★) + e_1ᵀ (q_0 M_0)⁻¹ (T_n^ξ + T_n^R)`. -/
noncomputable def linearizedEstimator {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ) (xStar : 𝒳) (n : ℕ) (ω : Ω) : ℝ :=
  𝒟.smoothedMean κ xStar (𝒟.chart xStar) +
    dotProduct (interceptVec d p)
      ((𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) •
          kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec
        (sampleScoreVec p 𝒟 κ H X Y xStar n ω + sampleTaylorVec p 𝒟 κ H X xStar n ω))

lemma linearizedEstimator_def {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ) (xStar : 𝒳) (n : ℕ) :
    linearizedEstimator p 𝒟 κ fZ H X Y xStar n = fun ω ↦
      𝒟.smoothedMean κ xStar (𝒟.chart xStar) +
        dotProduct (interceptVec d p)
          ((𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) •
              kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec
            (sampleScoreVec p 𝒟 κ H X Y xStar n ω +
              sampleTaylorVec p 𝒟 κ H X xStar n ω)) := by rfl

@[simp]
lemma linearizedEstimator_apply {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ) (xStar : 𝒳) (n : ℕ) (ω : Ω) :
    linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω =
      𝒟.smoothedMean κ xStar (𝒟.chart xStar) +
        dotProduct (interceptVec d p)
          ((𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) •
              kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec
            (sampleScoreVec p 𝒟 κ H X Y xStar n ω +
              sampleTaylorVec p 𝒟 κ H X xStar n ω)) := by rfl

/-- Leading asymptotic variance constant
`(f_Z(z))⁻¹ e_1ᵀ M_0⁻¹ Ω_0 M_0⁻¹ e_1 Φ(x★)`. -/
noncomputable def asympVarianceCoeff {𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : 𝒳) : ℝ :=
  (fZ (𝒟.chart xStar))⁻¹ *
    dotProduct (interceptVec d p)
      ((kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec
        ((kernelSqMomentMatrix d p 𝒟.baseKernel).mulVec
          ((kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec (interceptVec d p)))) *
    𝒟.residualFactor κ xStar

lemma asympVarianceCoeff_def {𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ) :
    asympVarianceCoeff p 𝒟 κ fZ = fun xStar ↦
      (fZ (𝒟.chart xStar))⁻¹ *
        dotProduct (interceptVec d p)
          ((kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec
            ((kernelSqMomentMatrix d p 𝒟.baseKernel).mulVec
              ((kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec (interceptVec d p)))) *
        𝒟.residualFactor κ xStar := by rfl

@[simp]
lemma asympVarianceCoeff_apply {𝒳 : Type*} [MeasurableSpace 𝒳] {d J : ℕ}
    {𝒞 Η : Fin J → Type*} (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : 𝒳) :
    asympVarianceCoeff p 𝒟 κ fZ xStar =
      (fZ (𝒟.chart xStar))⁻¹ *
        dotProduct (interceptVec d p)
          ((kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec
            ((kernelSqMomentMatrix d p 𝒟.baseKernel).mulVec
              ((kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec (interceptVec d p)))) *
        𝒟.residualFactor κ xStar := by rfl

/-! ### Private algebraic and probabilistic helpers -/

private lemma sq_covariance_le_variance_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    cov[U, V; P] ^ 2 ≤ Var[U; P] * Var[V; P] := by
  have hQuad : ∀ t : ℝ, 0 ≤ t ^ 2 * Var[U; P] + 2 * t * cov[U, V; P] + Var[V; P] := fun t ↦ by
    have hAdd := variance_fun_add (hU.const_mul t) hV
    rw [variance_const_mul, covariance_const_mul_left] at hAdd
    linarith [variance_nonneg (fun ω ↦ t * U ω + V ω) P]
  by_cases hVarU : Var[U; P] = 0
  · have hCov0 : cov[U, V; P] = 0 := by
      by_contra hne
      have h1 := hQuad (-(Var[V; P] + 1) / (2 * cov[U, V; P]))
      rw [hVarU, mul_zero, zero_add] at h1
      have h2 : 2 * (-(Var[V; P] + 1) / (2 * cov[U, V; P])) * cov[U, V; P] =
          -(Var[V; P] + 1) := by field_simp [hne]
      linarith
    rw [hCov0, zero_pow two_ne_zero]
    exact mul_nonneg (variance_nonneg U P) (variance_nonneg V P)
  · have hPos : 0 < Var[U; P] := lt_of_le_of_ne (variance_nonneg U P) (Ne.symm hVarU)
    have h1 := hQuad (-cov[U, V; P] / Var[U; P])
    have h2 : (-cov[U, V; P] / Var[U; P]) ^ 2 * Var[U; P] +
        2 * (-cov[U, V; P] / Var[U; P]) * cov[U, V; P] + Var[V; P] =
        (Var[U; P] * Var[V; P] - cov[U, V; P] ^ 2) / Var[U; P] := by
      field_simp [hPos.ne']; ring
    rw [h2, div_nonneg_iff] at h1
    rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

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

private lemma smul_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : c ≠ 0) {A : Matrix ι ι ℝ} (hA : IsUnit A.det) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv A hA]

private lemma inv_matrix_continuousAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.det ≠ 0) :
    ContinuousAt (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) L := by
  have hEq : (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) = fun A ↦ (A.det)⁻¹ • A.adjugate := by
    ext A i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hEq]
  exact ((continuous_id.matrix_det.continuousAt).inv₀ hL).smul
    (continuous_id.matrix_adjugate.continuousAt)

private lemma isProbabilityMeasure_fst_of_compProd {𝒳 : Type*} [MeasurableSpace 𝒳] {d : ℕ}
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

private lemma linearizedEstimator_eq_sum {Ω 𝒳 : Type*} [MeasurableSpace 𝒳] {d p J : ℕ}
    {𝒞 Η : Fin J → Type*} (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ) (xStar : 𝒳) (n : ℕ) (ω : Ω) :
    let w : MultiIndex d p → ℝ :=
      ((𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) •
          kernelMomentMatrix d p 𝒟.baseKernel)⁻¹)ᵀ.mulVec (interceptVec d p)
    linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω =
      𝒟.smoothedMean κ xStar (𝒟.chart xStar) +
        (∑ α : MultiIndex d p, w α * sampleScoreVec p 𝒟 κ H X Y xStar n ω α) +
        (∑ α : MultiIndex d p, w α * sampleTaylorVec p 𝒟 κ H X xStar n ω α) := by
  intro w
  simp only [linearizedEstimator_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  change 𝒟.smoothedMean κ xStar (𝒟.chart xStar) +
      w ⬝ᵥ (sampleScoreVec p 𝒟 κ H X Y xStar n ω + sampleTaylorVec p 𝒟 κ H X xStar n ω) = _
  rw [dotProduct_add, dotProduct, dotProduct, add_assoc]

/-! ### Proposition 1 (repaired): Linearized estimator `L²` membership and bias rate -/

section PropositionOne

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {d p J : ℕ}
  {𝒞 Η : Fin J → Type*} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ}
  {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)}
  [IsMarkovKernel κ] {fZ : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : 𝒳}
  {H : ℕ → Matrix (Fin d) (Fin d) ℝ}

/-- For all sufficiently large `n`, `linearizedEstimator` belongs to `L²(P)`. -/
theorem eventually_memLp_linearizedEstimator
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    ∀ᶠ n in atTop, MemLp (linearizedEstimator p 𝒟 κ fZ H X Y xStar n) 2 P := by
  have _ := hPos
  have hScore := eventually_memLp_sampleScoreVec hData hK hCtx hSupp hRes
  have hTay := eventually_memLp_sampleTaylorVec hData hK hCtx hSupp
  refine (hScore.and hTay).mono fun n ⟨hS, hT⟩ ↦ ?_
  let w : MultiIndex d p → ℝ :=
    ((𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) •
        kernelMomentMatrix d p 𝒟.baseKernel)⁻¹)ᵀ.mulVec (interceptVec d p)
  have hEq : linearizedEstimator p 𝒟 κ fZ H X Y xStar n = fun ω ↦
      𝒟.smoothedMean κ xStar (𝒟.chart xStar) +
        (∑ α : MultiIndex d p, w α * sampleScoreVec p 𝒟 κ H X Y xStar n ω α) +
        (∑ α : MultiIndex d p, w α * sampleTaylorVec p 𝒟 κ H X xStar n ω α) := by
    ext ω; exact linearizedEstimator_eq_sum 𝒟 κ fZ H X Y xStar n ω
  rw [hEq]
  refine ((memLp_const _).add (memLp_finsetSum Finset.univ fun α _ ↦ (hS α).const_mul (w α))).add
    (memLp_finsetSum Finset.univ fun α _ ↦ (hT α).const_mul (w α))

/-- For all sufficiently large `n`, `linearizedEstimator` is `L¹(P)`-integrable under local `L¹`
residual boundedness alone (without second moments or continuity of `ν_{x★}`). -/
theorem eventually_integrable_linearizedEstimator_of_localL1
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel)
    (hLocal : ∃ U₁ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U₁ ∧ 𝒟.chart xStar ∈ U₁ ∧
      ∃ B₁ ≥ 0, ∀ u ∈ U₁,
        ∫ xy : 𝒳 × ℝ, |(xy.2 - 𝒟.smoothedMean κ xStar u) *
          𝒟.contextWeight xStar xy.1| ∂(κ u) ≤ B₁)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    ∀ᶠ n in atTop, Integrable (linearizedEstimator p 𝒟 κ fZ H X Y xStar n) P := by
  have _ := hPos
  have hScore := eventually_integrable_sampleScoreVec_of_localL1 hData hK hCtx hSupp hLocal
  have hTay := eventually_memLp_sampleTaylorVec hData hK hCtx hSupp
  refine (hScore.and hTay).mono fun n ⟨hS, hT⟩ ↦ ?_
  let w : MultiIndex d p → ℝ :=
    ((𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) •
        kernelMomentMatrix d p 𝒟.baseKernel)⁻¹)ᵀ.mulVec (interceptVec d p)
  have hEq : linearizedEstimator p 𝒟 κ fZ H X Y xStar n = fun ω ↦
      𝒟.smoothedMean κ xStar (𝒟.chart xStar) +
        (∑ α : MultiIndex d p, w α * sampleScoreVec p 𝒟 κ H X Y xStar n ω α) +
        (∑ α : MultiIndex d p, w α * sampleTaylorVec p 𝒟 κ H X xStar n ω α) := by
    ext ω; exact linearizedEstimator_eq_sum 𝒟 κ fZ H X Y xStar n ω
  rw [hEq]
  refine ((integrable_const _).add
    (integrable_finsetSum Finset.univ fun α _ ↦ (hS α).const_mul (w α))).add
    (integrable_finsetSum Finset.univ fun α _ ↦ ((hT α).integrable one_le_two).const_mul (w α))

/-- Sharp local-`L¹` polynomial bias rate `𝔼[L_n(x★)] - m_W(z; x★) = O(‖H_n‖^{p+1})`
(Section 5.2 Proposition 1, `gclpr.tex:438-441`): requires only local `L¹` boundedness of the
weighted residual near `z = ψ_0(x★)`, without second moments or continuity of `ν_{x★}`. -/
theorem isBigO_bias_linearizedEstimator_of_localL1
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel)
    (hLocal : ∃ U₁ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U₁ ∧ 𝒟.chart xStar ∈ U₁ ∧
      ∃ B₁ ≥ 0, ∀ u ∈ U₁,
        ∫ xy : 𝒳 × ℝ, |(xy.2 - 𝒟.smoothedMean κ xStar u) *
          𝒟.contextWeight xStar xy.1| ∂(κ u) ≤ B₁)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    (fun n ↦ (∫ ω, linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω ∂P) -
        𝒟.smoothedMean κ xStar (𝒟.chart xStar)) =O[atTop]
      (fun n ↦ (bandwidthOpNorm (H n)) ^ (p + 1)) := by
  have _ := hPos
  let w : MultiIndex d p → ℝ :=
    ((𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) •
        kernelMomentMatrix d p 𝒟.baseKernel)⁻¹)ᵀ.mulVec (interceptVec d p)
  have hScore := eventually_integrable_sampleScoreVec_of_localL1 hData hK hCtx hSupp hLocal
  have hScoreZero := eventually_expect_sampleScoreVec_eq_zero_of_localL1 hData hK hCtx hSupp hLocal
  have hTay := eventually_memLp_sampleTaylorVec hData hK hCtx hSupp
  have hEvEq : ∀ᶠ n in atTop,
      (∫ ω, linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω ∂P) -
          𝒟.smoothedMean κ xStar (𝒟.chart xStar) =
        ∑ α : MultiIndex d p, w α * ∫ ω, sampleTaylorVec p 𝒟 κ H X xStar n ω α ∂P := by
    refine ((hScore.and hScoreZero).and hTay).mono fun n ⟨⟨hS, hZ⟩, hT⟩ ↦ ?_
    have hIntS : ∀ α : MultiIndex d p,
        Integrable (fun ω ↦ w α * sampleScoreVec p 𝒟 κ H X Y xStar n ω α) P := fun α ↦
      (hS α).const_mul (w α)
    have hIntT : ∀ α : MultiIndex d p,
        Integrable (fun ω ↦ w α * sampleTaylorVec p 𝒟 κ H X xStar n ω α) P := fun α ↦
      ((hT α).integrable one_le_two).const_mul (w α)
    have hSumS : Integrable
        (fun ω ↦ ∑ α : MultiIndex d p, w α * sampleScoreVec p 𝒟 κ H X Y xStar n ω α) P :=
      integrable_finsetSum Finset.univ fun α _ ↦ hIntS α
    have hSumT : Integrable
        (fun ω ↦ ∑ α : MultiIndex d p, w α * sampleTaylorVec p 𝒟 κ H X xStar n ω α) P :=
      integrable_finsetSum Finset.univ fun α _ ↦ hIntT α
    let fnS : Ω → ℝ := fun ω ↦ ∑ α : MultiIndex d p, w α * sampleScoreVec p 𝒟 κ H X Y xStar n ω α
    let fnT : Ω → ℝ := fun ω ↦ ∑ α : MultiIndex d p, w α * sampleTaylorVec p 𝒟 κ H X xStar n ω α
    have hEqFn : linearizedEstimator p 𝒟 κ fZ H X Y xStar n =
        fun ω ↦ (𝒟.smoothedMean κ xStar (𝒟.chart xStar) + fnS ω) + fnT ω := by
      ext ω; exact linearizedEstimator_eq_sum 𝒟 κ fZ H X Y xStar n ω
    have hIntCS : Integrable (fun ω ↦ 𝒟.smoothedMean κ xStar (𝒟.chart xStar) + fnS ω) P :=
      (integrable_const _).add hSumS
    rw [hEqFn]
    dsimp only
    rw [integral_add hIntCS hSumT, integral_add (integrable_const _) hSumS,
      integral_const, probReal_univ, one_smul]
    change (𝒟.smoothedMean κ xStar (𝒟.chart xStar) + ∫ ω, fnS ω ∂P + ∫ ω, fnT ω ∂P) -
        𝒟.smoothedMean κ xStar (𝒟.chart xStar) = _
    rw [show ∫ ω, fnS ω ∂P =
          ∑ α : MultiIndex d p, ∫ ω, w α * sampleScoreVec p 𝒟 κ H X Y xStar n ω α ∂P from
        integral_finsetSum Finset.univ fun α _ ↦ hIntS α,
      show ∫ ω, fnT ω ∂P =
          ∑ α : MultiIndex d p, ∫ ω, w α * sampleTaylorVec p 𝒟 κ H X xStar n ω α ∂P from
        integral_finsetSum Finset.univ fun α _ ↦ hIntT α]
    simp_rw [integral_const_mul, hZ, mul_zero, Finset.sum_const_zero, add_zero, add_sub_cancel_left]
  have hFin : (∑ α : MultiIndex d p,
        fun n ↦ w α * ∫ ω, sampleTaylorVec p 𝒟 κ H X xStar n ω α ∂P) =
      fun n ↦ ∑ α : MultiIndex d p, w α * ∫ ω, sampleTaylorVec p 𝒟 κ H X xStar n ω α ∂P := by
    ext n; simp only [Finset.sum_apply]
  have hSumBigO : (fun n ↦ ∑ α : MultiIndex d p,
        w α * ∫ ω, sampleTaylorVec p 𝒟 κ H X xStar n ω α ∂P) =O[atTop]
      (fun n ↦ (bandwidthOpNorm (H n)) ^ (p + 1)) := by
    rw [← hFin]
    exact IsBigO.sum fun α _ ↦
      (isBigO_expect_sampleTaylorVec hData hK hCtx hSupp α).const_mul_left (w α)
  exact hSumBigO.congr' (hEvEq.mono fun n hn ↦ hn.symm) EventuallyEq.rfl

/-- Polynomial bias rate `𝔼[L_n(x★)] - m_W(z; x★) = O(‖H_n‖^{p+1})`
(Section 5.2 Proposition 1, `gclpr.tex:438-441`). -/
theorem isBigO_bias_linearizedEstimator
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    (fun n ↦ (∫ ω, linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω ∂P) -
        𝒟.smoothedMean κ xStar (𝒟.chart xStar)) =O[atTop]
      (fun n ↦ (bandwidthOpNorm (H n)) ^ (p + 1)) :=
  isBigO_bias_linearizedEstimator_of_localL1 hData hK hCtx hSupp
    (hRes.exists_local_abs_bound hData hCtx) hPos

omit [IsProbabilityMeasure P] in
/-- Algebraic bias decomposition separating `Z`-smoothing polynomial bias from context-smoothing
bias (`gclpr.tex:432-448`). -/
theorem bias_linearizedEstimator_decomp (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ) (xStar : 𝒳) (mCStar : ℝ) (n : ℕ) :
    (∫ ω, linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω ∂P) - mCStar =
      ((∫ ω, linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω ∂P) -
          𝒟.smoothedMean κ xStar (𝒟.chart xStar)) +
        (𝒟.smoothedMean κ xStar (𝒟.chart xStar) - mCStar) := by
  ring

/-- Sharp local-`L¹` exact-selection specialization of Proposition 1 (`gclpr.tex:449-451`). -/
theorem isBigO_bias_linearizedEstimator_of_exactSelection_of_localL1
    {𝒞₀ : Type*} {ψC : 𝒳 → 𝒞₀} {mCond : 𝒞₀ → EuclideanSpace ℝ (Fin d) → ℝ}
    {σSq : EuclideanSpace ℝ (Fin d) → 𝒞₀ → ℝ}
    {κX : Kernel (EuclideanSpace ℝ (Fin d)) 𝒳} {κY : Kernel 𝒳 ℝ}
    [IsSFiniteKernel κX] [IsMarkovKernel κY]
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel)
    (hLocal : ∃ U₁ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U₁ ∧ 𝒟.chart xStar ∈ U₁ ∧
      ∃ B₁ ≥ 0, ∀ u ∈ U₁,
        ∫ xy : 𝒳 × ℝ, |(xy.2 - 𝒟.smoothedMean κ xStar u) *
          𝒟.contextWeight xStar xy.1| ∂(κ u) ≤ B₁)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar)
    (hModel : IsObservationRegressionModel 𝒟 ψC mCond σSq κX κY)
    (hκ : κ = κX ⊗ₖ (κY.comap Prod.snd measurable_snd))
    (hExact : ∀ x', 𝒟.contextWeight xStar x' ≠ 0 →
      mCond (ψC x') (𝒟.chart xStar) = mCond (ψC xStar) (𝒟.chart xStar)) :
    (fun n ↦ (∫ ω, linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω ∂P) -
        mCond (ψC xStar) (𝒟.chart xStar)) =O[atTop]
      (fun n ↦ (bandwidthOpNorm (H n)) ^ (p + 1)) := by
  have : IsProbabilityMeasure (κX (𝒟.chart xStar)) :=
    isProbabilityMeasure_fst_of_compProd hκ (𝒟.chart xStar)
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
  simpa only [hmW] using isBigO_bias_linearizedEstimator_of_localL1 hData hK hCtx hSupp hLocal hPos

/-- Under an observation regression model with exact context selection, the context-smoothing
gap vanishes and `𝔼[L_n(x★)] - m_{ψ_C(x★)}(z) = O(‖H_n‖^{p+1})` (`gclpr.tex:449-451`). -/
theorem isBigO_bias_linearizedEstimator_of_exactSelection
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
    (fun n ↦ (∫ ω, linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω ∂P) -
        mCond (ψC xStar) (𝒟.chart xStar)) =O[atTop]
      (fun n ↦ (bandwidthOpNorm (H n)) ^ (p + 1)) :=
  isBigO_bias_linearizedEstimator_of_exactSelection_of_localL1 hData hK hCtx hSupp
    (hRes.exists_local_abs_bound hData hCtx) hPos hModel hκ hExact

end PropositionOne

/-! ### Proposition 2 (repaired): Asymptotic variance of `linearizedEstimator` -/

section PropositionTwo

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {d p J : ℕ}
  {𝒞 Η : Fin J → Type*} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ}
  {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)}
  [IsMarkovKernel κ] {fZ : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : 𝒳}
  {H : ℕ → Matrix (Fin d) (Fin d) ℝ}

/-- Scaled variance convergence `(n |det H_n|) Var(L_n(x★)) → asympVarianceCoeff`. -/
theorem tendsto_scaled_var_linearizedEstimator
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * |(H n).det| *
        Var[linearizedEstimator p 𝒟 κ fZ H X Y xStar n; P])
      atTop (𝓝 (asympVarianceCoeff p 𝒟 κ fZ xStar)) := by
  let q₀ : ℝ := 𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar)
  let M₀ : Matrix (MultiIndex d p) (MultiIndex d p) ℝ := kernelMomentMatrix d p 𝒟.baseKernel
  let w : MultiIndex d p → ℝ := ((q₀ • M₀)⁻¹)ᵀ.mulVec (interceptVec d p)
  let Sn : ℕ → Ω → ℝ := fun n ω ↦ ∑ α : MultiIndex d p, w α * sampleScoreVec p 𝒟 κ H X Y xStar n ω α
  let Rn : ℕ → Ω → ℝ := fun n ω ↦ ∑ α : MultiIndex d p, w α * sampleTaylorVec p 𝒟 κ H X xStar n ω α
  have hScore := eventually_memLp_sampleScoreVec hData hK hCtx hSupp hRes
  have hTay := eventually_memLp_sampleTaylorVec hData hK hCtx hSupp
  have hMemSn : ∀ᶠ n in atTop, MemLp (Sn n) 2 P :=
    hScore.mono fun n hS ↦ memLp_finsetSum Finset.univ fun α _ ↦ (hS α).const_mul (w α)
  have hMemRn : ∀ᶠ n in atTop, MemLp (Rn n) 2 P :=
    hTay.mono fun n hT ↦ memLp_finsetSum Finset.univ fun α _ ↦ (hT α).const_mul (w α)
  have hVarDecomp : ∀ᶠ n in atTop,
      Var[linearizedEstimator p 𝒟 κ fZ H X Y xStar n; P] =
        Var[Sn n; P] + 2 * cov[Sn n, Rn n; P] + Var[Rn n; P] := by
    refine (hMemSn.and hMemRn).mono fun n ⟨hS, hR⟩ ↦ ?_
    have hEq : linearizedEstimator p 𝒟 κ fZ H X Y xStar n = fun ω ↦
        𝒟.smoothedMean κ xStar (𝒟.chart xStar) + (Sn n ω + Rn n ω) := by
      ext ω
      simpa only [add_assoc, Sn, Rn] using linearizedEstimator_eq_sum 𝒟 κ fZ H X Y xStar n ω
    have hSR_meas : AEStronglyMeasurable (fun ω ↦ Sn n ω + Rn n ω) P :=
      (hS.add hR).aestronglyMeasurable
    rw [hEq, variance_const_add hSR_meas _, variance_fun_add hS hR]
  have hSnLim : Tendsto (fun n : ℕ ↦ (n : ℝ) * |(H n).det| * Var[Sn n; P]) atTop
      (𝓝 (asympVarianceCoeff p 𝒟 κ fZ xStar)) := by
    have hVarSn : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) * |(H n).det| * Var[Sn n; P] =
          ∑ α : MultiIndex d p, ∑ γ : MultiIndex d p, w α * w γ *
            ((n : ℝ) * |(H n).det| *
              cov[fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω α,
                fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω γ; P]) := by
      refine (hMemSn.and hScore).mono fun n ⟨hMn, hS⟩ ↦ ?_
      rw [← covariance_self hMn.aestronglyMeasurable.aemeasurable]
      have hCov : cov[Sn n, Sn n; P] =
          ∑ α : MultiIndex d p, ∑ γ : MultiIndex d p, w α * w γ *
            cov[fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω α,
              fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω γ; P] := by
        rw [covariance_fun_sum_left (fun α ↦ (hS α).const_mul (w α)) hMn]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [covariance_fun_sum_right (fun γ ↦ (hS γ).const_mul (w γ)) ((hS α).const_mul (w α))]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [covariance_const_mul_left, covariance_const_mul_right]; ring
      rw [hCov, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ by ring
    have hLimSum : Tendsto (fun n : ℕ ↦ ∑ α : MultiIndex d p, ∑ γ : MultiIndex d p,
          w α * w γ * ((n : ℝ) * |(H n).det| *
            cov[fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω α,
              fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω γ; P]))
        atTop (𝓝 (∑ α : MultiIndex d p, ∑ γ : MultiIndex d p,
          w α * w γ * (fZ (𝒟.chart xStar) * 𝒟.residualMoment κ xStar (𝒟.chart xStar) *
            kernelSqMomentMatrix d p 𝒟.baseKernel α γ))) :=
      tendsto_finsetSum Finset.univ fun α _ ↦
        tendsto_finsetSum Finset.univ fun γ _ ↦
          (tendsto_cov_sampleScoreVec hData hK hCtx hSupp hRes α γ).const_mul (w α * w γ)
    have hγPos : 0 < 𝒟.condWeight κ xStar (𝒟.chart xStar) :=
      (isContextWeightPositiveAt_iff_pos 𝒟 κ xStar).mp hPos
    have hqPos : 0 < q₀ := by
      rw [show q₀ = 𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) from rfl,
        DecomposedKernel.effectiveDensity_apply]
      exact mul_pos hData.fZ_pos hγPos
    have hM₀Symm : M₀⁻¹.IsSymm := by
      simpa only [Matrix.IsSymm, Matrix.transpose_nonsing_inv] using
        congrArg Inv.inv (kernelMomentMatrix_isSymm d p 𝒟.baseKernel)
    have hwEq : w = q₀⁻¹ • (M₀⁻¹.mulVec (interceptVec d p)) := by
      have hqMSymm : (q₀ • M₀)ᵀ = q₀ • M₀ := by
        rw [Matrix.transpose_smul, (kernelMomentMatrix_isSymm d p 𝒟.baseKernel).eq]
      dsimp only [w]
      rw [Matrix.transpose_nonsing_inv, hqMSymm, smul_matrix_inv hqPos.ne' hK.isUnit_det_M₀,
        Matrix.smul_mulVec]
    have hLimitEq : (∑ α : MultiIndex d p, ∑ γ : MultiIndex d p, w α * w γ *
          (fZ (𝒟.chart xStar) * 𝒟.residualMoment κ xStar (𝒟.chart xStar) *
            kernelSqMomentMatrix d p 𝒟.baseKernel α γ)) =
        asympVarianceCoeff p 𝒟 κ fZ xStar := by
      let u := M₀⁻¹.mulVec (interceptVec d p)
      have hQuad : (∑ α : MultiIndex d p, ∑ γ : MultiIndex d p, w α * w γ *
            (fZ (𝒟.chart xStar) * 𝒟.residualMoment κ xStar (𝒟.chart xStar) *
              kernelSqMomentMatrix d p 𝒟.baseKernel α γ)) =
          (fZ (𝒟.chart xStar) * 𝒟.residualMoment κ xStar (𝒟.chart xStar) * q₀⁻¹ ^ 2) *
            (u ⬝ᵥ (kernelSqMomentMatrix d p 𝒟.baseKernel).mulVec u) := by
        rw [hwEq]
        simp_rw [Pi.smul_apply, smul_eq_mul]
        have hSum : (∑ α : MultiIndex d p, ∑ γ : MultiIndex d p, (q₀⁻¹ * u α) * (q₀⁻¹ * u γ) *
              (fZ (𝒟.chart xStar) * 𝒟.residualMoment κ xStar (𝒟.chart xStar) *
                kernelSqMomentMatrix d p 𝒟.baseKernel α γ)) =
            (fZ (𝒟.chart xStar) * 𝒟.residualMoment κ xStar (𝒟.chart xStar) * q₀⁻¹ ^ 2) *
              ∑ α : MultiIndex d p, u α * ∑ γ : MultiIndex d p,
                kernelSqMomentMatrix d p 𝒟.baseKernel α γ * u γ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ by ring
        rw [hSum]
        rfl
      have hScalar : fZ (𝒟.chart xStar) * 𝒟.residualMoment κ xStar (𝒟.chart xStar) * q₀⁻¹ ^ 2 =
          (fZ (𝒟.chart xStar))⁻¹ * 𝒟.residualFactor κ xStar := by
        have hqDef : q₀ = fZ (𝒟.chart xStar) * 𝒟.condWeight κ xStar (𝒟.chart xStar) := by
          rw [show q₀ = 𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) from rfl,
            DecomposedKernel.effectiveDensity_apply]
        rw [DecomposedKernel.residualFactor_apply, hqDef]
        have hfZ_ne : fZ (𝒟.chart xStar) ≠ 0 := hData.fZ_pos.ne'
        have hγ_ne : 𝒟.condWeight κ xStar (𝒟.chart xStar) ≠ 0 := hγPos.ne'
        field_simp [hfZ_ne, hγ_ne]
      have hVec : u ⬝ᵥ (kernelSqMomentMatrix d p 𝒟.baseKernel).mulVec u =
          interceptVec d p ⬝ᵥ
            (M₀⁻¹.mulVec ((kernelSqMomentMatrix d p 𝒟.baseKernel).mulVec u)) := by
        change (M₀⁻¹.mulVec (interceptVec d p)) ⬝ᵥ
            (kernelSqMomentMatrix d p 𝒟.baseKernel).mulVec u = _
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM₀Symm.eq,
          dotProduct_comm]
      rw [hQuad, hScalar, hVec, asympVarianceCoeff_apply]
      change (fZ (𝒟.chart xStar))⁻¹ * 𝒟.residualFactor κ xStar *
          (interceptVec d p ⬝ᵥ M₀⁻¹.mulVec ((kernelSqMomentMatrix d p 𝒟.baseKernel).mulVec u)) =
        (fZ (𝒟.chart xStar))⁻¹ *
          (interceptVec d p ⬝ᵥ M₀⁻¹.mulVec ((kernelSqMomentMatrix d p 𝒟.baseKernel).mulVec u)) *
          𝒟.residualFactor κ xStar
      ring
    exact (hLimitEq ▸ hLimSum).congr' (hVarSn.mono fun n hn ↦ hn.symm)
  have hRnLim : Tendsto (fun n : ℕ ↦ (n : ℝ) * |(H n).det| * Var[Rn n; P]) atTop (𝓝 0) := by
    have hVarRn : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) * |(H n).det| * Var[Rn n; P] =
          ∑ α : MultiIndex d p, ∑ γ : MultiIndex d p, w α * w γ *
            ((n : ℝ) * |(H n).det| *
              cov[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α,
                fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω γ; P]) := by
      refine (hMemRn.and hTay).mono fun n ⟨hMn, hT⟩ ↦ ?_
      rw [← covariance_self hMn.aestronglyMeasurable.aemeasurable]
      have hCov : cov[Rn n, Rn n; P] =
          ∑ α : MultiIndex d p, ∑ γ : MultiIndex d p, w α * w γ *
            cov[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α,
              fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω γ; P] := by
        rw [covariance_fun_sum_left (fun α ↦ (hT α).const_mul (w α)) hMn]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [covariance_fun_sum_right (fun γ ↦ (hT γ).const_mul (w γ)) ((hT α).const_mul (w α))]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [covariance_const_mul_left, covariance_const_mul_right]; ring
      rw [hCov, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ by ring
    have hVarEntry : ∀ α : MultiIndex d p,
        Tendsto (fun n : ℕ ↦ (n : ℝ) * |(H n).det| *
          Var[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α; P]) atTop (𝓝 0) := fun α ↦ by
      have hEq : ∀ᶠ n : ℕ in atTop,
          (n : ℝ) * |(H n).det| * Var[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α; P] =
            Var[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α; P] /
              ((n : ℝ) * |(H n).det|)⁻¹ :=
        (hK.tendsto_nh_top.eventually_gt_atTop 0).mono fun n hn ↦ by field_simp [hn.ne']
      exact ((isLittleO_var_sampleTaylorVec hData hK hCtx hSupp α).tendsto_div_nhds_zero).congr'
        (hEq.mono fun n hn ↦ hn.symm)
    have hCovEntry : ∀ α γ : MultiIndex d p,
        Tendsto (fun n : ℕ ↦ (n : ℝ) * |(H n).det| *
          cov[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α,
            fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω γ; P]) atTop (𝓝 0) := fun α γ ↦ by
      have hSqLim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * |(H n).det| *
          cov[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α,
            fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω γ; P]) ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (hTay.mono fun n hT ↦ ?_)
          (by simpa only [mul_zero] using (hVarEntry α).mul (hVarEntry γ))
        have hCS := sq_covariance_le_variance_mul (hT α) (hT γ)
        let Cα := cov[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α,
          fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω γ; P]
        let Vα := Var[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α; P]
        let Vγ := Var[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω γ; P]
        change ((n : ℝ) * |(H n).det| * Cα) ^ 2 ≤
          ((n : ℝ) * |(H n).det| * Vα) * ((n : ℝ) * |(H n).det| * Vγ)
        calc
          ((n : ℝ) * |(H n).det| * Cα) ^ 2
            = ((n : ℝ) * |(H n).det|) ^ 2 * Cα ^ 2 := by ring
          _ ≤ ((n : ℝ) * |(H n).det|) ^ 2 * (Vα * Vγ) :=
              mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
          _ = ((n : ℝ) * |(H n).det| * Vα) * ((n : ℝ) * |(H n).det| * Vγ) := by ring
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hAbs : Tendsto (fun n : ℕ ↦ ‖(n : ℝ) * |(H n).det| *
          cov[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α,
            fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω γ; P]‖ ^ 2) atTop (𝓝 0) := by
        simpa only [Real.norm_eq_abs, sq_abs] using hSqLim
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hAbs.sqrt
    have hSumZero : Tendsto (fun n : ℕ ↦ ∑ α : MultiIndex d p, ∑ γ : MultiIndex d p,
          w α * w γ * ((n : ℝ) * |(H n).det| *
            cov[fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω α,
              fun ω ↦ sampleTaylorVec p 𝒟 κ H X xStar n ω γ; P])) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _α : MultiIndex d p, ∑ _γ : MultiIndex d p, (0 : ℝ) by simp]
      refine tendsto_finsetSum Finset.univ fun α _ ↦
        tendsto_finsetSum Finset.univ fun γ _ ↦ ?_
      simpa [mul_zero] using (hCovEntry α γ).const_mul (w α * w γ)
    exact hSumZero.congr' (hVarRn.mono fun n hn ↦ hn.symm)
  have hCrossLim : Tendsto (fun n : ℕ ↦ (n : ℝ) * |(H n).det| * cov[Sn n, Rn n; P]) atTop
      (𝓝 0) := by
    have hSqLim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * |(H n).det| * cov[Sn n, Rn n; P]) ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((hMemSn.and hMemRn).mono fun n ⟨hS, hR⟩ ↦ ?_)
        (by simpa [mul_zero] using hSnLim.mul hRnLim)
      have hCS := sq_covariance_le_variance_mul hS hR
      calc
        ((n : ℝ) * |(H n).det| * cov[Sn n, Rn n; P]) ^ 2
          = ((n : ℝ) * |(H n).det|) ^ 2 * cov[Sn n, Rn n; P] ^ 2 := by ring
        _ ≤ ((n : ℝ) * |(H n).det|) ^ 2 * (Var[Sn n; P] * Var[Rn n; P]) :=
            mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
        _ = ((n : ℝ) * |(H n).det| * Var[Sn n; P]) * ((n : ℝ) * |(H n).det| * Var[Rn n; P]) := by
            ring
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hAbs : Tendsto (fun n : ℕ ↦ ‖(n : ℝ) * |(H n).det| * cov[Sn n, Rn n; P]‖ ^ 2)
        atTop (𝓝 0) := by simpa only [Real.norm_eq_abs, sq_abs] using hSqLim
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hAbs.sqrt
  have hTotal : Tendsto (fun n : ℕ ↦ (n : ℝ) * |(H n).det| * Var[Sn n; P] +
        2 * ((n : ℝ) * |(H n).det| * cov[Sn n, Rn n; P]) +
        (n : ℝ) * |(H n).det| * Var[Rn n; P])
      atTop (𝓝 (asympVarianceCoeff p 𝒟 κ fZ xStar)) := by
    simpa [mul_zero, add_zero] using (hSnLim.add (hCrossLim.const_mul 2)).add hRnLim
  refine hTotal.congr' (hVarDecomp.mono fun n hn ↦ ?_)
  dsimp only; rw [hn]; ring

/-- Asymptotic variance expansion
`Var(L_n(x★)) = (n |det H_n|)⁻¹ asympVarianceCoeff + o((n |det H_n|)⁻¹)`
(Section 5.2 Proposition 2, `gclpr.tex:462-473`). -/
theorem isLittleO_var_linearizedEstimator
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar) :
    (fun n : ℕ ↦ Var[linearizedEstimator p 𝒟 κ fZ H X Y xStar n; P] -
        ((n : ℝ) * |(H n).det|)⁻¹ * asympVarianceCoeff p 𝒟 κ fZ xStar) =o[atTop]
      (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹) :=
  isLittleO_sub_inv_mul_of_tendsto_mul hK.tendsto_nh_top
    (tendsto_scaled_var_linearizedEstimator hData hK hCtx hSupp hRes hPos)

/-- Observation-model formula for `asympVarianceCoeff` (`gclpr.tex:474-478`). -/
theorem asympVarianceCoeff_eq_of_observationModel
    {𝒞₀ : Type*} {ψC : 𝒳 → 𝒞₀} {mCond : 𝒞₀ → EuclideanSpace ℝ (Fin d) → ℝ}
    {σSq : EuclideanSpace ℝ (Fin d) → 𝒞₀ → ℝ}
    {κX : Kernel (EuclideanSpace ℝ (Fin d)) 𝒳} {κY : Kernel 𝒳 ℝ}
    [IsSFiniteKernel κX] [IsMarkovKernel κY]
    (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η) (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : 𝒳)
    (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (hModel : IsObservationRegressionModel 𝒟 ψC mCond σSq κX κY)
    (hκ : κ = κX ⊗ₖ (κY.comap Prod.snd measurable_snd)) :
    asympVarianceCoeff p 𝒟 κ fZ xStar =
      (fZ (𝒟.chart xStar))⁻¹ *
        dotProduct (interceptVec d p)
          ((kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec
            ((kernelSqMomentMatrix d p 𝒟.baseKernel).mulVec
              ((kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec (interceptVec d p)))) *
        ((∫ x', (𝒟.contextWeight xStar x') ^ 2 *
            (σSq (𝒟.chart xStar) (ψC x') + (mCond (ψC x') (𝒟.chart xStar) -
              𝒟.smoothedMean κ xStar (𝒟.chart xStar)) ^ 2) ∂(κX (𝒟.chart xStar))) /
          (𝒟.condWeight κ xStar (𝒟.chart xStar)) ^ 2) := by
  rcases hRes.exists_local_bound with ⟨_, _, hzU₁, hResInt, _⟩
  rw [asympVarianceCoeff_apply,
    𝒟.residualFactor_eq_of_observationModel κ hModel hκ xStar (hResInt (𝒟.chart xStar) hzU₁)]

/-- Observation-model variance expansion (`gclpr.tex:474-478`). -/
theorem isLittleO_var_linearizedEstimator_of_observationModel
    {𝒞₀ : Type*} {ψC : 𝒳 → 𝒞₀} {mCond : 𝒞₀ → EuclideanSpace ℝ (Fin d) → ℝ}
    {σSq : EuclideanSpace ℝ (Fin d) → 𝒞₀ → ℝ}
    {κX : Kernel (EuclideanSpace ℝ (Fin d)) 𝒳} {κY : Kernel 𝒳 ℝ}
    [IsSFiniteKernel κX] [IsMarkovKernel κY]
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hRes : IsResidualMomentRegularAt 𝒟 κ xStar)
    (hPos : IsContextWeightPositiveAt 𝒟 κ xStar)
    (hModel : IsObservationRegressionModel 𝒟 ψC mCond σSq κX κY)
    (hκ : κ = κX ⊗ₖ (κY.comap Prod.snd measurable_snd)) :
    (fun n : ℕ ↦ Var[linearizedEstimator p 𝒟 κ fZ H X Y xStar n; P] -
        ((n : ℝ) * |(H n).det|)⁻¹ *
          ((fZ (𝒟.chart xStar))⁻¹ *
            dotProduct (interceptVec d p)
              ((kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec
                ((kernelSqMomentMatrix d p 𝒟.baseKernel).mulVec
                  ((kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec (interceptVec d p)))) *
            ((∫ x', (𝒟.contextWeight xStar x') ^ 2 *
                (σSq (𝒟.chart xStar) (ψC x') + (mCond (ψC x') (𝒟.chart xStar) -
                  𝒟.smoothedMean κ xStar (𝒟.chart xStar)) ^ 2) ∂(κX (𝒟.chart xStar))) /
              (𝒟.condWeight κ xStar (𝒟.chart xStar)) ^ 2))) =o[atTop]
      (fun n : ℕ ↦ ((n : ℝ) * |(H n).det|)⁻¹) := by
  rw [← asympVarianceCoeff_eq_of_observationModel 𝒟 κ fZ xStar hRes hModel hκ]
  exact isLittleO_var_linearizedEstimator hData hK hCtx hSupp hRes hPos

end PropositionTwo

/-! ### Exact algebraic coupling and Slutsky convergence to `linearizedEstimator` -/

section SlutskyCoupling

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] {d p J : ℕ}
  {𝒞 Η : Fin J → Type*} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → 𝒳} {Y : ℕ → Ω → ℝ} {X₀ : Ω → 𝒳} {Y₀ : Ω → ℝ}
  {𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ)}
  [IsMarkovKernel κ] {fZ : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : 𝒳}
  {H : ℕ → Matrix (Fin d) (Fin d) ℝ}

omit [MeasurableSpace Ω] in
/-- Exact algebraic difference between the unmodified empirical estimator `m̂_n(x★)` and the
linearized estimator `L_n(x★)` on the nonsingular event `IsUnit (det S_n)`. -/
theorem sampleEstimator_sub_linearizedEstimator_eq
    (p : ℕ) (𝒟 : DecomposedKernel 𝒳 d J 𝒞 Η)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (𝒳 × ℝ))
    (fZ : EuclideanSpace ℝ (Fin d) → ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → ℝ) (xStar : 𝒳) (n : ℕ) (ω : Ω)
    (hEven : ∀ t, 𝒟.baseKernel (-t) = 𝒟.baseKernel t)
    (hn : 0 < n) (hH : IsUnit (H n).det)
    (hS : IsUnit (sampleScaledMomentMatrix p 𝒟 H X xStar n ω).det) :
    sampleEstimator p 𝒟 H X Y xStar n ω - linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω =
      dotProduct (interceptVec d p)
        (((sampleScaledMomentMatrix p 𝒟 H X xStar n ω)⁻¹ -
            (𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) •
              kernelMomentMatrix d p 𝒟.baseKernel)⁻¹).mulVec
          (sampleScoreVec p 𝒟 κ H X Y xStar n ω + sampleTaylorVec p 𝒟 κ H X xStar n ω)) := by
  let βT := taylorPolyCoeff d p (𝒟.smoothedMean κ xStar) (𝒟.chart xStar)
  let R : Fin n → ℝ := fun i ↦ 𝒟.smoothedMean κ xStar (𝒟.chart (X i ω)) -
    localPoly (𝒟.chart xStar) (𝒟.chart (X i ω)) βT
  let ξ : Fin n → ℝ := fun i ↦ Y i ω - 𝒟.smoothedMean κ xStar (𝒟.chart (X i ω))
  have hEst := 𝒟.estimator_sub_eq_scaled_error (p := p) (n := n) (H := H n) (x := xStar)
    (X := fun i : Fin n ↦ X i ω) (fun i : Fin n ↦ Y i ω) βT R ξ
    (fun i ↦ by dsimp only [R, ξ]; ring) hEven hn hH
    (by simpa only [sampleScaledMomentMatrix_def] using hS)
  dsimp only [βT] at hEst
  rw [taylorPolyCoeff_zero] at hEst
  have hR : 𝒟.scaledVec p (H n) xStar (fun i : Fin n ↦ X i ω) R =
      sampleTaylorVec p 𝒟 κ H X xStar n ω :=
    (sampleTaylorVec_def p 𝒟 κ H X xStar n ω).symm
  have hξ : 𝒟.scaledVec p (H n) xStar (fun i : Fin n ↦ X i ω) ξ =
      sampleScoreVec p 𝒟 κ H X Y xStar n ω :=
    (sampleScoreVec_def p 𝒟 κ H X Y xStar n ω).symm
  rw [hR, hξ, ← sampleScaledMomentMatrix_def] at hEst
  rw [sampleEstimator_apply, linearizedEstimator_apply]
  have hDiff : 𝒟.estimator p (H n) xStar (fun i : Fin n ↦ X i ω) (fun i : Fin n ↦ Y i ω) -
      (𝒟.smoothedMean κ xStar (𝒟.chart xStar) + dotProduct (interceptVec d p)
        ((𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) •
            kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec
          (sampleScoreVec p 𝒟 κ H X Y xStar n ω + sampleTaylorVec p 𝒟 κ H X xStar n ω))) =
      (𝒟.estimator p (H n) xStar (fun i : Fin n ↦ X i ω) (fun i : Fin n ↦ Y i ω) -
        𝒟.smoothedMean κ xStar (𝒟.chart xStar)) -
      dotProduct (interceptVec d p)
        ((𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) •
            kernelMomentMatrix d p 𝒟.baseKernel)⁻¹.mulVec
          (sampleScoreVec p 𝒟 κ H X Y xStar n ω + sampleTaylorVec p 𝒟 κ H X xStar n ω)) := by
    ring
  rw [hDiff, hEst, add_comm (sampleTaylorVec p 𝒟 κ H X xStar n ω),
    ← dotProduct_sub, ← Matrix.sub_mulVec]

/-- Slutsky convergence `(m̂_n(x★) - L_n(x★)) / (‖H_n‖^{p+1} + (n |det H_n|)^{-1/2}) → 0`
in probability. -/
theorem tendstoInMeasure_sampleEstimator_sub_linearizedEstimator_div_rate
    (hData : IsDesignSmoothAt (p := p) P X Y X₀ Y₀ 𝒟 κ fZ xStar)
    (hK : IsEuclideanKernelRegular p 𝒟.baseKernel H) (hCtx : IsContextKernelRegularAt 𝒟 κ xStar)
    (hSupp : HasCompactSupport 𝒟.baseKernel) (hPos : IsContextWeightPositiveAt 𝒟 κ xStar)
    (hRes : IsResidualMomentRegularAt 𝒟 κ xStar) :
    TendstoInMeasure P
      (fun n ω ↦ (sampleEstimator p 𝒟 H X Y xStar n ω -
          linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω) /
        ((bandwidthOpNorm (H n)) ^ (p + 1) + ((n : ℝ) * |(H n).det|) ^ (-(1 / 2 : ℝ))))
      atTop 0 := by
  let rate : ℕ → ℝ := fun n ↦
    (bandwidthOpNorm (H n)) ^ (p + 1) + ((n : ℝ) * |(H n).det|) ^ (-(1 / 2 : ℝ))
  let L : Matrix (MultiIndex d p) (MultiIndex d p) ℝ :=
    𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) • kernelMomentMatrix d p 𝒟.baseKernel
  have hγPos : 0 < 𝒟.condWeight κ xStar (𝒟.chart xStar) :=
    (isContextWeightPositiveAt_iff_pos 𝒟 κ xStar).mp hPos
  have hqPos : 0 < 𝒟.effectiveDensity κ fZ xStar (𝒟.chart xStar) := by
    rw [DecomposedKernel.effectiveDensity_apply]; exact mul_pos hData.fZ_pos hγPos
  have hDetNe : L.det ≠ 0 := by
    dsimp only [L]; rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hqPos.ne') hK.isUnit_det_M₀.ne_zero
  have hSetOpen : IsOpen {A : Matrix (MultiIndex d p) (MultiIndex d p) ℝ | IsUnit A.det} := by
    have hEq : {A : Matrix (MultiIndex d p) (MultiIndex d p) ℝ | IsUnit A.det} =
        (fun A : Matrix (MultiIndex d p) (MultiIndex d p) ℝ ↦ A.det) ⁻¹' {y | y ≠ 0} := by
      ext A; exact isUnit_iff_ne_zero
    rw [hEq]; exact isOpen_ne.preimage continuous_id.matrix_det
  rcases Metric.isOpen_iff.mp hSetOpen L (isUnit_iff_ne_zero.mpr hDetNe) with ⟨δ₀, hδ₀, hBall₀⟩
  have hScoreMem := eventually_memLp_sampleScoreVec hData hK hCtx hSupp hRes
  have hScoreZero := eventually_expect_sampleScoreVec_eq_zero hData hK hCtx hSupp hRes
  have hTayMem := eventually_memLp_sampleTaylorVec hData hK hCtx hSupp
  have hScoreSqCoord : ∀ α : MultiIndex d p, ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      ∫ ω, (sampleScoreVec p 𝒟 κ H X Y xStar n ω α) ^ 2 ∂P ≤
        C * ((n : ℝ) * |(H n).det|)⁻¹ := fun α ↦ by
    let limVal := fZ (𝒟.chart xStar) * 𝒟.residualMoment κ xStar (𝒟.chart xStar) *
      kernelSqMomentMatrix d p 𝒟.baseKernel α α
    refine ⟨max limVal 0 + 1, by positivity, ?_⟩
    have hCov := (tendsto_cov_sampleScoreVec hData hK hCtx hSupp hRes α α).eventually
      (gt_mem_nhds (by linarith [le_max_left limVal 0] : limVal < max limVal 0 + 1))
    filter_upwards [hScoreMem, hScoreZero, hK.tendsto_nh_top.eventually_gt_atTop 0, hCov]
      with n hSM hSZ hNhPos hCovLt
    have hVarEq : ∫ ω, (sampleScoreVec p 𝒟 κ H X Y xStar n ω α) ^ 2 ∂P =
        Var[fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω α; P] := by
      have hv := variance_eq_sub (hSM α)
      change Var[fun ω ↦ sampleScoreVec p 𝒟 κ H X Y xStar n ω α; P] =
          (∫ ω, (sampleScoreVec p 𝒟 κ H X Y xStar n ω α) ^ 2 ∂P) -
          (∫ ω, sampleScoreVec p 𝒟 κ H X Y xStar n ω α ∂P) ^ 2 at hv
      rw [hv, hSZ α, zero_pow two_ne_zero, sub_zero]
    rw [hVarEq, ← covariance_self (hSM α).aestronglyMeasurable.aemeasurable,
      le_mul_inv_iff₀ hNhPos]
    linarith [hCovLt]
  have hTaySqCoord : ∀ α : MultiIndex d p, ∃ C ≥ 0, ∀ᶠ n : ℕ in atTop,
      ∫ ω, (sampleTaylorVec p 𝒟 κ H X xStar n ω α) ^ 2 ∂P ≤
        C * (bandwidthOpNorm (H n)) ^ (2 * (p + 1)) := fun α ↦ by
    rcases (isBigO_expect_sq_sampleTaylorVec hData hK hCtx hSupp α).bound with ⟨C, hB⟩
    refine ⟨max C 0, le_max_right C 0, hB.mono fun n hn ↦ ?_⟩
    have hnn : 0 ≤ ∫ ω, (sampleTaylorVec p 𝒟 κ H X xStar n ω α) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (pow_nonneg (bandwidthOpNorm_nonneg (H n)) _)]
      at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (pow_nonneg (bandwidthOpNorm_nonneg (H n)) _))
  choose Cs hCs_nn hCs_ev using hScoreSqCoord
  choose Ct hCt_nn hCt_ev using hTaySqCoord
  let CV : ℝ := 2 * (∑ α : MultiIndex d p, Cs α + ∑ α : MultiIndex d p, Ct α)
  have hCV_nn : 0 ≤ CV := mul_nonneg two_pos.le
    (add_nonneg (Finset.sum_nonneg fun α _ ↦ hCs_nn α) (Finset.sum_nonneg fun α _ ↦ hCt_nn α))
  have hRateSq : ∀ᶠ n : ℕ in atTop, ∀ α : MultiIndex d p,
      ∫ ω, ((sampleScoreVec p 𝒟 κ H X Y xStar n ω α +
          sampleTaylorVec p 𝒟 κ H X xStar n ω α) / rate n) ^ 2 ∂P ≤ CV := by
    have hAllScore : ∀ᶠ n : ℕ in atTop, ∀ α : MultiIndex d p,
        ∫ ω, (sampleScoreVec p 𝒟 κ H X Y xStar n ω α) ^ 2 ∂P ≤
          Cs α * ((n : ℝ) * |(H n).det|)⁻¹ := eventually_all.mpr hCs_ev
    have hAllTay : ∀ᶠ n : ℕ in atTop, ∀ α : MultiIndex d p,
        ∫ ω, (sampleTaylorVec p 𝒟 κ H X xStar n ω α) ^ 2 ∂P ≤
          Ct α * (bandwidthOpNorm (H n)) ^ (2 * (p + 1)) := eventually_all.mpr hCt_ev
    filter_upwards [hScoreMem, hTayMem, hAllScore, hAllTay,
      hK.tendsto_nh_top.eventually_gt_atTop 0] with n hSM hTM hSL hTL hNhPos α
    have hRate1 : ((n : ℝ) * |(H n).det|) ^ (-(1 / 2 : ℝ)) ≤ rate n := by
      dsimp only [rate]
      exact le_add_of_nonneg_left (pow_nonneg (bandwidthOpNorm_nonneg (H n)) _)
    have hRate2 : (bandwidthOpNorm (H n)) ^ (p + 1) ≤ rate n := by
      dsimp only [rate]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hNhPos.le _)
    have hRatePos : 0 < rate n :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hNhPos _) hRate1
    have hInvSq : ((n : ℝ) * |(H n).det|)⁻¹ ≤ (rate n) ^ 2 := by
      have hSq1 : (((n : ℝ) * |(H n).det|) ^ (-(1 / 2 : ℝ))) ^ 2 =
          ((n : ℝ) * |(H n).det|)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNhPos.le]
        norm_num [Real.rpow_neg_one]
      rw [← hSq1]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hNhPos.le _) hRate1 2
    have hPowSq : (bandwidthOpNorm (H n)) ^ (2 * (p + 1)) ≤ (rate n) ^ 2 := by
      rw [mul_comm 2 (p + 1), pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (bandwidthOpNorm_nonneg (H n)) _) hRate2 2
    have hS2 := (memLp_two_iff_integrable_sq (hSM α).aestronglyMeasurable).mp (hSM α)
    have hT2 := (memLp_two_iff_integrable_sq (hTM α).aestronglyMeasurable).mp (hTM α)
    have hSumSq : ∫ ω, (sampleScoreVec p 𝒟 κ H X Y xStar n ω α +
          sampleTaylorVec p 𝒟 κ H X xStar n ω α) ^ 2 ∂P ≤
        2 * (∫ ω, (sampleScoreVec p 𝒟 κ H X Y xStar n ω α) ^ 2 ∂P +
          ∫ ω, (sampleTaylorVec p 𝒟 κ H X xStar n ω α) ^ 2 ∂P) := by
      rw [← integral_add hS2 hT2, ← integral_const_mul]
      refine integral_mono ((hSM α).add (hTM α) |>.integrable_sq)
        ((hS2.add hT2).const_mul 2) fun ω ↦ ?_
      dsimp only [Pi.mul_apply, Pi.add_apply]
      nlinarith [sq_nonneg (sampleScoreVec p 𝒟 κ H X Y xStar n ω α -
        sampleTaylorVec p 𝒟 κ H X xStar n ω α)]
    have hBddSum : ∫ ω, (sampleScoreVec p 𝒟 κ H X Y xStar n ω α +
          sampleTaylorVec p 𝒟 κ H X xStar n ω α) ^ 2 ∂P ≤
        CV * (rate n) ^ 2 := by
      have hCsLe : Cs α ≤ ∑ β : MultiIndex d p, Cs β :=
        Finset.single_le_sum (fun β _ ↦ hCs_nn β) (Finset.mem_univ α)
      have hCtLe : Ct α ≤ ∑ β : MultiIndex d p, Ct β :=
        Finset.single_le_sum (fun β _ ↦ hCt_nn β) (Finset.mem_univ α)
      calc
        ∫ ω, (sampleScoreVec p 𝒟 κ H X Y xStar n ω α +
              sampleTaylorVec p 𝒟 κ H X xStar n ω α) ^ 2 ∂P
          ≤ 2 * (∫ ω, (sampleScoreVec p 𝒟 κ H X Y xStar n ω α) ^ 2 ∂P +
              ∫ ω, (sampleTaylorVec p 𝒟 κ H X xStar n ω α) ^ 2 ∂P) := hSumSq
        _ ≤ 2 * (Cs α * ((n : ℝ) * |(H n).det|)⁻¹ +
              Ct α * (bandwidthOpNorm (H n)) ^ (2 * (p + 1))) :=
            mul_le_mul_of_nonneg_left (add_le_add (hSL α) (hTL α)) two_pos.le
        _ ≤ 2 * (Cs α * (rate n) ^ 2 + Ct α * (rate n) ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left hInvSq (hCs_nn α))
              (mul_le_mul_of_nonneg_left hPowSq (hCt_nn α))) two_pos.le
        _ = 2 * (Cs α + Ct α) * (rate n) ^ 2 := by ring
        _ ≤ CV * (rate n) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            dsimp only [CV]; linarith
    have hDivEq : (fun ω ↦ ((sampleScoreVec p 𝒟 κ H X Y xStar n ω α +
          sampleTaylorVec p 𝒟 κ H X xStar n ω α) / rate n) ^ 2) =
        fun ω ↦ (rate n)⁻¹ ^ 2 * (sampleScoreVec p 𝒟 κ H X Y xStar n ω α +
          sampleTaylorVec p 𝒟 κ H X xStar n ω α) ^ 2 := by
      ext ω; ring
    rw [hDivEq, integral_const_mul]
    calc
      (rate n)⁻¹ ^ 2 * ∫ ω, (sampleScoreVec p 𝒟 κ H X Y xStar n ω α +
          sampleTaylorVec p 𝒟 κ H X xStar n ω α) ^ 2 ∂P
        ≤ (rate n)⁻¹ ^ 2 * (CV * (rate n) ^ 2) :=
          mul_le_mul_of_nonneg_left hBddSum (sq_nonneg _)
      _ = CV := by field_simp [hRatePos.ne']
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  rcases ENNReal.lt_iff_exists_real_btwn.mp hτ with ⟨r₀, _, hr₀_lt⟩
  have hr₀_pos : 0 < r₀ := by
    by_contra! hle
    have : ENNReal.ofReal r₀ = 0 := ENNReal.ofReal_eq_zero.mpr hle
    exact lt_irrefl (0 : ℝ≥0∞) (this ▸ hr₀_lt.1)
  let M_e₁ : ℝ := ∑ α : MultiIndex d p, |interceptVec d p α|
  let N_idx : ℝ := (Fintype.card (MultiIndex d p) : ℝ)
  let K_abs : ℝ := M_e₁ * N_idx * ((CV + 1) / 2) + 1
  have hK_pos : 0 < K_abs := by
    have h1 : 0 ≤ M_e₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h2 : 0 ≤ (CV + 1) / 2 := by positivity
    positivity
  let η : ℝ := (ε * (r₀ / 2)) / K_abs
  have hη : 0 < η := div_pos (mul_pos hε (half_pos hr₀_pos)) hK_pos
  rcases Metric.continuousAt_iff.mp (inv_matrix_continuousAt hDetNe) η hη with ⟨δ, hδ, hInvCont⟩
  let δ' : ℝ := min δ₀ δ
  have hδ' : 0 < δ' := lt_min hδ₀ hδ
  have hProbMat := (tendstoInMeasure_iff_dist.mp
    (tendstoInMeasure_sampleScaledMomentMatrix hData hK hCtx hSupp)) δ' hδ'
  have hMatEv : ∀ᶠ n : ℕ in atTop,
      P {ω | δ' ≤ dist (sampleScaledMomentMatrix p 𝒟 H X xStar n ω) L} ≤
        ENNReal.ofReal (r₀ / 2) :=
    (ENNReal.tendsto_nhds_zero.mp hProbMat) (ENNReal.ofReal (r₀ / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hr₀_pos))
  filter_upwards [hScoreMem, hTayMem, hRateSq, hMatEv, eventually_ge_atTop 1,
    hK.tendsto_nh_top.eventually_gt_atTop 0] with n hSM hTM hRSq hMatLe hn1 hNhPos
  have hRatePos : 0 < rate n :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hNhPos _)
      (le_add_of_nonneg_left (pow_nonneg (bandwidthOpNorm_nonneg (H n)) _))
  let Svec : Ω → ℝ := fun ω ↦ ∑ γ : MultiIndex d p,
    |(sampleScoreVec p 𝒟 κ H X Y xStar n ω γ + sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n|
  have hSubSet : {ω | ε ≤ dist ((sampleEstimator p 𝒟 H X Y xStar n ω -
        linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω) / rate n) 0} ⊆
      {ω | δ' ≤ dist (sampleScaledMomentMatrix p 𝒟 H X xStar n ω) L} ∪
        {ω | ε ≤ η * M_e₁ * Svec ω} := by
    intro ω hω
    by_cases hDist : δ' ≤ dist (sampleScaledMomentMatrix p 𝒟 H X xStar n ω) L
    · exact Or.inl hDist
    · right
      rw [not_le] at hDist
      have hUnit : IsUnit (sampleScaledMomentMatrix p 𝒟 H X xStar n ω).det :=
        hBall₀ (Metric.mem_ball.mpr (lt_of_lt_of_le hDist (min_le_left _ _)))
      have hInvDist : dist (sampleScaledMomentMatrix p 𝒟 H X xStar n ω)⁻¹ L⁻¹ < η :=
        hInvCont (lt_of_lt_of_le hDist (min_le_right _ _))
      have hEntry : ∀ α γ : MultiIndex d p,
          |((sampleScaledMomentMatrix p 𝒟 H X xStar n ω)⁻¹ - L⁻¹) α γ| < η := by
        simpa [dist_eq_norm, Matrix.norm_lt_iff hη, Real.norm_eq_abs] using hInvDist
      have hAlg := sampleEstimator_sub_linearizedEstimator_eq p 𝒟 κ fZ H X Y xStar n ω
        hK.even_K₀ hn1 (hK.isUnit_det_H n) hUnit
      have hErrEq : (sampleEstimator p 𝒟 H X Y xStar n ω -
            linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω) / rate n =
          ∑ α : MultiIndex d p, interceptVec d p α *
            ∑ γ : MultiIndex d p, ((sampleScaledMomentMatrix p 𝒟 H X xStar n ω)⁻¹ - L⁻¹) α γ *
              ((sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
                sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n) := by
        rw [hAlg, dotProduct, Finset.sum_div]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        change (interceptVec d p α * (((sampleScaledMomentMatrix p 𝒟 H X xStar n ω)⁻¹ - L⁻¹) α γ *
            (sampleScoreVec p 𝒟 κ H X Y xStar n ω γ + sampleTaylorVec p 𝒟 κ H X xStar n ω γ))) /
            rate n = _
        ring
      have hAbsLe : |((sampleEstimator p 𝒟 H X Y xStar n ω -
            linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω) / rate n)| ≤
          η * M_e₁ * Svec ω := by
        rw [hErrEq]
        calc
          |∑ α : MultiIndex d p, interceptVec d p α *
              ∑ γ : MultiIndex d p,
                ((sampleScaledMomentMatrix p 𝒟 H X xStar n ω)⁻¹ - L⁻¹) α γ *
                  ((sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
                    sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n)|
            ≤ ∑ α : MultiIndex d p, |interceptVec d p α| *
                |∑ γ : MultiIndex d p,
                  ((sampleScaledMomentMatrix p 𝒟 H X xStar n ω)⁻¹ - L⁻¹) α γ *
                    ((sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
                      sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n)| := by
                refine (Finset.abs_sum_le_sum_abs (fun α : MultiIndex d p ↦
                  interceptVec d p α * ∑ γ : MultiIndex d p,
                    ((sampleScaledMomentMatrix p 𝒟 H X xStar n ω)⁻¹ - L⁻¹) α γ *
                      ((sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
                        sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n))
                  Finset.univ).trans_eq ?_
                exact Finset.sum_congr rfl fun α _ ↦ abs_mul _ _
          _ ≤ ∑ α : MultiIndex d p, |interceptVec d p α| * (η * Svec ω) := by
                refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                calc
                  |∑ γ : MultiIndex d p,
                      ((sampleScaledMomentMatrix p 𝒟 H X xStar n ω)⁻¹ - L⁻¹) α γ *
                        ((sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
                          sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n)|
                    ≤ ∑ γ : MultiIndex d p,
                        |((sampleScaledMomentMatrix p 𝒟 H X xStar n ω)⁻¹ - L⁻¹) α γ| *
                        |(sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
                          sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n| := by
                        refine (Finset.abs_sum_le_sum_abs (fun γ : MultiIndex d p ↦
                          ((sampleScaledMomentMatrix p 𝒟 H X xStar n ω)⁻¹ - L⁻¹) α γ *
                            ((sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
                              sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n))
                          Finset.univ).trans_eq ?_
                        exact Finset.sum_congr rfl fun γ _ ↦ abs_mul _ _
                  _ ≤ ∑ γ : MultiIndex d p, η *
                        |(sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
                          sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n| :=
                        Finset.sum_le_sum fun γ _ ↦
                          mul_le_mul_of_nonneg_right (hEntry α γ).le (abs_nonneg _)
                  _ = η * Svec ω := by rw [← Finset.mul_sum]
          _ = η * M_e₁ * Svec ω := by rw [← Finset.sum_mul]; dsimp only [M_e₁]; ring
      rw [Set.mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs] at hω
      exact hω.trans hAbsLe
  have hMemCoord : ∀ γ : MultiIndex d p,
      MemLp (fun ω ↦ (sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
        sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n) 2 P := fun γ ↦ by
    have hEq : (fun ω ↦ (sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
        sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n) =
        fun ω ↦ (rate n)⁻¹ * (sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
          sampleTaylorVec p 𝒟 κ H X xStar n ω γ) := by
      ext ω; ring
    rw [hEq]
    exact ((hSM γ).add (hTM γ)).const_mul (rate n)⁻¹
  have hSvecInt : Integrable Svec P :=
    integrable_finsetSum Finset.univ fun γ _ ↦ ((hMemCoord γ).integrable one_le_two).abs
  have hSvecMean : ∫ ω, Svec ω ∂P ≤ N_idx * ((CV + 1) / 2) := by
    rw [integral_finsetSum Finset.univ fun γ _ ↦ ((hMemCoord γ).integrable one_le_two).abs]
    have hEach : ∀ γ : MultiIndex d p,
        ∫ ω, |(sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
          sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n| ∂P ≤ (CV + 1) / 2 := fun γ ↦ by
      have hMemγ := hMemCoord γ
      have hSq := (memLp_two_iff_integrable_sq hMemγ.aestronglyMeasurable).mp hMemγ
      have hDom : Integrable (fun ω ↦ (((sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
          sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n) ^ 2 + 1) / 2) P :=
        (hSq.add (integrable_const (1 : ℝ))).div_const 2
      have hMono := integral_mono (hMemγ.integrable one_le_two).abs hDom fun ω ↦ by
        nlinarith [sq_abs ((sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
          sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n),
          sq_nonneg (|(sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
            sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n| - 1)]
      rw [integral_div, integral_add hSq (integrable_const 1), integral_const,
        probReal_univ, one_smul] at hMono
      linarith [hRSq γ]
    calc
      ∑ γ : MultiIndex d p, ∫ ω, |(sampleScoreVec p 𝒟 κ H X Y xStar n ω γ +
          sampleTaylorVec p 𝒟 κ H X xStar n ω γ) / rate n| ∂P
        ≤ ∑ _γ : MultiIndex d p, (CV + 1) / 2 := Finset.sum_le_sum fun γ _ ↦ hEach γ
      _ = N_idx * ((CV + 1) / 2) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_idx]
  have hMarkov : P {ω | ε ≤ η * M_e₁ * Svec ω} ≤ ENNReal.ofReal (r₀ / 2) := by
    have hIntScaled : Integrable (fun ω ↦ η * M_e₁ * Svec ω) P := hSvecInt.const_mul (η * M_e₁)
    have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦
      mul_nonneg (mul_nonneg hη.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hIntScaled ε
    rw [← ofReal_measureReal (measure_ne_top P _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_le_mul_iff_right₀ hε]
    calc
      ε * P.real {ω | ε ≤ η * M_e₁ * Svec ω}
        ≤ ∫ ω, η * M_e₁ * Svec ω ∂P := hM
      _ = η * M_e₁ * ∫ ω, Svec ω ∂P := integral_const_mul _ _
      _ ≤ η * M_e₁ * (N_idx * ((CV + 1) / 2)) :=
          mul_le_mul_of_nonneg_left hSvecMean (mul_nonneg hη.le (Finset.sum_nonneg fun _ _ ↦
            abs_nonneg _))
      _ = η * (M_e₁ * (N_idx * ((CV + 1) / 2))) := by ring
      _ ≤ η * K_abs := mul_le_mul_of_nonneg_left (by dsimp only [K_abs]; linarith) hη.le
      _ = ε * (r₀ / 2) := by dsimp only [η]; field_simp [hK_pos.ne']
  calc
    P {ω | ε ≤ dist ((sampleEstimator p 𝒟 H X Y xStar n ω -
          linearizedEstimator p 𝒟 κ fZ H X Y xStar n ω) / rate n) 0}
      ≤ P ({ω | δ' ≤ dist (sampleScaledMomentMatrix p 𝒟 H X xStar n ω) L} ∪
          {ω | ε ≤ η * M_e₁ * Svec ω}) := measure_mono hSubSet
    _ ≤ P {ω | δ' ≤ dist (sampleScaledMomentMatrix p 𝒟 H X xStar n ω) L} +
          P {ω | ε ≤ η * M_e₁ * Svec ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (r₀ / 2) + ENNReal.ofReal (r₀ / 2) := add_le_add hMatLe hMarkov
    _ = ENNReal.ofReal r₀ := by
        rw [← ENNReal.ofReal_add (half_pos hr₀_pos).le (half_pos hr₀_pos).le, add_halves]
    _ ≤ τ := hr₀_lt.2.le

end SlutskyCoupling

end Papers.arxiv_2604_25237
