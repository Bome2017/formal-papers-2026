module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjie Dong, "Notes on Uniform Policy Score
   Bounds and Lipschitz Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and
   Softmax Policies", arXiv:2610.15690 (v1), https://arxiv.org/abs/2610.15690v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15690.Boltzmann
public import Papers.arxiv_2610_15690.TruncatedGaussian
public import Papers.arxiv_2610_15690.ProductCauchy
public import Papers.arxiv_2610_15690.Softmax

/-!
# Boltzmann Score Derivatives, Lipschitz Regularity, Sharpness, and Policy Comparison

This module formalizes the second half of Section 4 (lines 440–513), the Boltzmann-to-softmax
specialization remark in Section 5 (lines 524–526), and the Section 6 comparison summary
(Table 1, lines 609–668) of Yanjie Dong, *"Notes on Uniform Policy Score Bounds and Lipschitz
Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and Softmax Policies"*
(`arXiv:2610.15690v1`).

## Main declarations

- **Mean-feature derivative, score derivative, dual covariance identity, and score regularity**:
  `boltzmannFeatureCovDir` (`_def`, `_apply`, `_add`, `_smul`),
  `boltzmannFeatureCovCLM` (`_def`, `_apply`),
  `hasFDerivAt_boltzmannExpectFeature`, `fderiv_boltzmannExpectFeature_apply`,
  `hasFDerivAt_boltzmannScoreFormula`, `fderiv_boltzmannScoreFormula_apply`,
  `frobeniusInner_boltzmannFeatureCovDir`, `frobeniusInner_fderiv_boltzmannScoreFormula`,
  `boltzmann_scalar_variance_le`, `abs_frobeniusInner_fderiv_boltzmannScore_le`,
  `nuclearNorm_fderiv_boltzmannScoreFormula_le`, `nuclearNorm_boltzmannScore_sub_le`,
  `nuclearNorm_policyScore_boltzmann_sub_le`, `hasScoreLipschitz_boltzmann`,
  `satisfiesScoreRegularity_boltzmann`, `boltzmann_score_regularity`.
- **Two-action scalar sharpness witness, infinite-mass non-normalizability, and rank factor**:
  `boltzmannSharpnessFeature` (`_def`, `_zero`, `_one`),
  `measurable_boltzmannSharpnessFeature`, `boltzmannSharpness_nuclearNorm_le`,
  `measureReal_count_fin_two_univ`, `measureReal_count_fin_two_univ_pos`,
  `boltzmannExpectFeature_sharpness_zero`, `boltzmannFeatureCovDir_sharpness_zero`,
  `fderiv_boltzmannScoreFormula_sharpness_apply`,
  `nuclearNorm_fderiv_boltzmannScoreFormula_sharpness`,
  `lintegral_boltzmannKernel_eq_top_of_measure_univ_eq_top`,
  `not_integrable_boltzmannKernel_of_measure_univ_eq_top`,
  `boltzmann_nuclearNorm_le_sqrt_rank_mul_frobenius`.
- **Boltzmann-to-softmax specialization and Section 6 comparison table**:
  `softmaxBoltzmannFeature` (`_def`, `_nuclearNorm_eq`, `_nuclearNorm_le`),
  `boltzmannDensity_count_softmaxBoltzmannFeature`,
  `softmaxRadius_le_boltzmannRadius`, `softmaxLipschitzConst_le_boltzmannLipschitzConst`,
  `four_policy_score_regularity_comparison`.

## Source correspondence

- Section 4 (`\section{Boltzmann policies with bounded matrix features}`, lines 440–513):
  - Mean-feature and score directional derivatives (`\label{eq:boltzmann-mean-derivative}`,
    Equations (27)–(28)):
    `boltzmannFeatureCovDir`, `hasFDerivAt_boltzmannExpectFeature`,
    `fderiv_boltzmannExpectFeature_apply`, `hasFDerivAt_boltzmannScoreFormula`,
    `fderiv_boltzmannScoreFormula_apply`.
  - Dual covariance pairing (`\label{eq:boltzmann-dual-cov}`, Equation (29)):
    `frobeniusInner_fderiv_boltzmannScoreFormula`.
  - Variance, Cauchy–Schwarz, and nuclear–spectral duality derivative bound
    (`\label{eq:dual-norm}`, Equation (30), lines 464–491):
    `boltzmann_scalar_variance_le`, `abs_frobeniusInner_fderiv_boltzmannScore_le`,
    `nuclearNorm_fderiv_boltzmannScoreFormula_le`, `nuclearNorm_boltzmannScore_sub_le`,
    `nuclearNorm_policyScore_boltzmann_sub_le`, `satisfiesScoreRegularity_boltzmann`,
    `boltzmann_score_regularity`.
  - Two-action scalar sharpness witness at `W = 0` (lines 493–496):
    `boltzmannSharpnessFeature`, `fderiv_boltzmannScoreFormula_sharpness_apply`,
    `nuclearNorm_fderiv_boltzmannScoreFormula_sharpness`.
  - Infinite-mass carrier non-normalizability (lines 499–502):
    `lintegral_boltzmannKernel_eq_top_of_measure_univ_eq_top`,
    `not_integrable_boltzmannKernel_of_measure_univ_eq_top`.
  - Frobenius-to-nuclear rank factor conversion (lines 508–512):
    `boltzmann_nuclearNorm_le_sqrt_rank_mul_frobenius`.
- Section 5 Boltzmann specialization remark (lines 524–526):
  `softmaxBoltzmannFeature`, `boltzmannDensity_count_softmaxBoltzmannFeature`,
  `softmaxRadius_le_boltzmannRadius`, `softmaxLipschitzConst_le_boltzmannLipschitzConst`.
- Section 6 (`\section{Comparison and use of the assumptions}`, Table 1, lines 609–668):
  `four_policy_score_regularity_comparison`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Metric
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace ENNReal Topology

namespace Papers.arxiv_2610_15690

/-! ### 1. Mean-Feature Derivative, Score Derivative, Dual Covariance, and Score Regularity -/

section CovarianceAndLipschitz

variable {S_state A ι κ : Type*}

/-- Directional feature covariance matrix
`\mathbb{E}_W[(F(s, A) - \mathbb{E}_W[F(s, A)])
\langle U, F(s, A) - \mathbb{E}_W[F(s, A)] \rangle_{\mathrm{F}}]`
of the Boltzmann policy at `(W, s)` in direction `U : Matrix ι κ ℝ`. -/
noncomputable def boltzmannFeatureCovDir [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) (U : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ∫ a, boltzmannDensity ν τ F W s a *
    ((F s a - boltzmannExpectFeature ν τ F W s) i j *
      frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s)) ∂(ν s)

/-- Definitional expansion of `boltzmannFeatureCovDir`. -/
theorem boltzmannFeatureCovDir_def [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) (U : Matrix ι κ ℝ) :
    boltzmannFeatureCovDir ν τ F W s U =
      Matrix.of fun i j ↦ ∫ a, boltzmannDensity ν τ F W s a *
        ((F s a - boltzmannExpectFeature ν τ F W s) i j *
          frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s)) ∂(ν s) := rfl

/-- Entrywise evaluation of `boltzmannFeatureCovDir`. -/
@[simp, grind =] theorem boltzmannFeatureCovDir_apply [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) (U : Matrix ι κ ℝ) (i : ι) (j : κ) :
    boltzmannFeatureCovDir ν τ F W s U i j =
      ∫ a, boltzmannDensity ν τ F W s a *
        ((F s a - boltzmannExpectFeature ν τ F W s) i j *
          frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s)) ∂(ν s) := rfl

private lemma measurable_centered_feature_apply [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) (hF_meas : Measurable (F s)) (i : ι) (j : κ) :
    Measurable fun a ↦ (F s a - boltzmannExpectFeature ν τ F W s) i j :=
  (measurable_feature_apply hF_meas i j).sub measurable_const

private lemma measurable_frobeniusInner_centered_feature [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) {F : S_state → A → Matrix ι κ ℝ}
    (W U : Matrix ι κ ℝ) (s : S_state) (hF_meas : Measurable (F s)) :
    Measurable fun a ↦ frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s) := by
  simp_rw [frobeniusInner_sub_right]
  exact (measurable_frobeniusInner_feature U hF_meas).sub measurable_const

private lemma nuclearNorm_centered_feature_le [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) (τ : ℝ) {B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) :
    (F s a - boltzmannExpectFeature ν τ F W s).nuclearNorm ≤
      B + (boltzmannExpectFeature ν τ F W s).nuclearNorm := by
  calc
    (F s a - boltzmannExpectFeature ν τ F W s).nuclearNorm
        ≤ (F s a).nuclearNorm + (-boltzmannExpectFeature ν τ F W s).nuclearNorm := by
          rw [sub_eq_add_neg]; exact Matrix.nuclearNorm_add_le _ _
    _ ≤ B + (boltzmannExpectFeature ν τ F W s).nuclearNorm := by
          rw [Matrix.nuclearNorm_neg]; exact add_le_add (hF_bdd a) le_rfl

private lemma abs_centered_feature_apply_le [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) (τ : ℝ) {B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) (a : A)
    (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) (i : ι) (j : κ) :
    |(F s a - boltzmannExpectFeature ν τ F W s) i j| ≤
      B + (boltzmannExpectFeature ν τ F W s).nuclearNorm :=
  (abs_apply_le_nuclearNorm _ i j).trans (nuclearNorm_centered_feature_le ν τ W s a hF_bdd)

private lemma abs_frobeniusInner_centered_feature_le [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) (τ : ℝ) {B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W U : Matrix ι κ ℝ) (s : S_state) (a : A) (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) :
    |frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s)| ≤
      ‖U‖ * (B + (boltzmannExpectFeature ν τ F W s).nuclearNorm) :=
  (abs_frobeniusInner_le_opNorm_mul_nuclearNorm U _).trans
    (mul_le_mul_of_nonneg_left (nuclearNorm_centered_feature_le ν τ W s a hF_bdd) (norm_nonneg U))

/-- Integrability of the covariance integrand
`a ↦ boltzmannDensity ν τ F W s a * ((F s a - E) i j * frobeniusInner U (F s a - E))`. -/
theorem integrable_boltzmannFeatureCovDir_integrand [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W U : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B)
    (i : ι) (j : κ) :
    Integrable (fun a ↦ boltzmannDensity ν τ F W s a *
      ((F s a - boltzmannExpectFeature ν τ F W s) i j *
        frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s))) (ν s) := by
  let R_E := max B 0 + (boltzmannExpectFeature ν τ F W s).nuclearNorm
  have hRE : 0 ≤ R_E := add_nonneg (le_max_right B 0) (Matrix.nuclearNorm_nonneg _)
  have hF_bdd' (a : A) : (F s a).nuclearNorm ≤ max B 0 := (hF_bdd a).trans (le_max_left B 0)
  refine integrable_boltzmannDensity_mul ν W s hτ hF_meas hF_bdd
    ((measurable_centered_feature_apply ν τ W s hF_meas i j).mul
      (measurable_frobeniusInner_centered_feature ν τ W U s hF_meas))
    (C := R_E * (‖U‖ * R_E)) fun a ↦ ?_
  rw [abs_mul]
  exact mul_le_mul (abs_centered_feature_apply_le ν τ W s a hF_bdd' i j)
    (abs_frobeniusInner_centered_feature_le ν τ W U s a hF_bdd') (abs_nonneg _) hRE

/-- Additivity of `boltzmannFeatureCovDir` in the direction matrix `U`. -/
theorem boltzmannFeatureCovDir_add [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B)
    (U₁ U₂ : Matrix ι κ ℝ) :
    boltzmannFeatureCovDir ν τ F W s (U₁ + U₂) =
      boltzmannFeatureCovDir ν τ F W s U₁ + boltzmannFeatureCovDir ν τ F W s U₂ := by
  ext i j
  simp only [boltzmannFeatureCovDir_apply, Matrix.add_apply, frobeniusInner_add_left]
  rw [← integral_add
    (integrable_boltzmannFeatureCovDir_integrand ν W U₁ s hτ hF_meas hF_bdd i j)
    (integrable_boltzmannFeatureCovDir_integrand ν W U₂ s hτ hF_meas hF_bdd i j)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by ring)

/-- Scalar linearity of `boltzmannFeatureCovDir` in the direction matrix `U`. -/
theorem boltzmannFeatureCovDir_smul [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) (F : S_state → A → Matrix ι κ ℝ)
    (W : Matrix ι κ ℝ) (s : S_state) (c : ℝ) (U : Matrix ι κ ℝ) :
    boltzmannFeatureCovDir ν τ F W s (c • U) = c • boltzmannFeatureCovDir ν τ F W s U := by
  ext i j
  simp only [boltzmannFeatureCovDir_apply, Matrix.smul_apply, smul_eq_mul,
    frobeniusInner_smul_left, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by ring)

/-- The directional feature covariance operator `U ↦ boltzmannFeatureCovDir ν τ F W s U` packaged
as a continuous linear map `Matrix ι κ ℝ →L[ℝ] Matrix ι κ ℝ`. -/
noncomputable def boltzmannFeatureCovCLM [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    Matrix ι κ ℝ →L[ℝ] Matrix ι κ ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := boltzmannFeatureCovDir ν τ F W s
      map_add' := boltzmannFeatureCovDir_add ν W s hτ hF_meas hF_bdd
      map_smul' := boltzmannFeatureCovDir_smul ν τ F W s }

/-- Definitional expansion of `boltzmannFeatureCovCLM`. -/
theorem boltzmannFeatureCovCLM_def [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    boltzmannFeatureCovCLM ν W s hτ hF_meas hF_bdd =
      LinearMap.toContinuousLinearMap
        { toFun := boltzmannFeatureCovDir ν τ F W s
          map_add' := boltzmannFeatureCovDir_add ν W s hτ hF_meas hF_bdd
          map_smul' := boltzmannFeatureCovDir_smul ν τ F W s } := rfl

/-- Evaluation of `boltzmannFeatureCovCLM` at a direction matrix `U`. -/
@[simp, grind =] theorem boltzmannFeatureCovCLM_apply [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B)
    (U : Matrix ι κ ℝ) :
    boltzmannFeatureCovCLM ν W s hτ hF_meas hF_bdd U = boltzmannFeatureCovDir ν τ F W s U := rfl

private lemma integral_density_mul_centered_mul [MeasurableSpace A]
    {μ : Measure A} {p f g : A → ℝ} {Ef Eg : ℝ}
    (hp_int : Integrable p μ)
    (hf_int : Integrable (fun a ↦ p a * f a) μ)
    (hg_int : Integrable (fun a ↦ p a * g a) μ)
    (hfg_int : Integrable (fun a ↦ p a * (f a * g a)) μ)
    (hp1 : ∫ a, p a ∂μ = 1)
    (hEf : ∫ a, p a * f a ∂μ = Ef)
    (hEg : ∫ a, p a * g a ∂μ = Eg) :
    ∫ a, p a * ((f a - Ef) * (g a - Eg)) ∂μ = (∫ a, p a * (f a * g a) ∂μ) - Ef * Eg := by
  have h1 : Integrable (fun a ↦ p a * (f a * g a) - Eg * (p a * f a)) μ :=
    hfg_int.sub (hf_int.const_mul Eg)
  have h2 : Integrable (fun a ↦ (Ef * Eg) * p a - Ef * (p a * g a)) μ :=
    (hp_int.const_mul (Ef * Eg)).sub (hg_int.const_mul Ef)
  have heq : (fun a ↦ p a * ((f a - Ef) * (g a - Eg))) =
      fun a ↦ (p a * (f a * g a) - Eg * (p a * f a)) +
        ((Ef * Eg) * p a - Ef * (p a * g a)) := by ext a; ring
  rw [heq, integral_add h1 h2,
    integral_sub hfg_int (hf_int.const_mul Eg),
    integral_sub (hp_int.const_mul (Ef * Eg)) (hg_int.const_mul Ef),
    integral_const_mul, integral_const_mul, integral_const_mul, hp1, hEf, hEg]
  ring

private lemma hasFDerivAt_matrix_of_entries [Finite ι] [Finite κ]
    {Φ : Matrix ι κ ℝ → Matrix ι κ ℝ} {L : Matrix ι κ ℝ →L[ℝ] Matrix ι κ ℝ}
    {L_entry : ι → κ → (Matrix ι κ ℝ →L[ℝ] ℝ)} {W : Matrix ι κ ℝ}
    (h_entry : ∀ i j, HasFDerivAt (fun W' ↦ Φ W' i j) (L_entry i j) W)
    (h_apply : ∀ U i j, L U i j = L_entry i j U) :
    HasFDerivAt Φ L W := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  classical
  have hsum : HasFDerivAt
      (fun W' ↦ ∑ i : ι, ∑ j : κ, Φ W' i j • Matrix.single i j (1 : ℝ))
      (∑ i : ι, ∑ j : κ, (L_entry i j).smulRight (Matrix.single i j (1 : ℝ))) W :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      (h_entry i j).smul_const (Matrix.single i j (1 : ℝ))
  have hΦ : (fun W' ↦ ∑ i : ι, ∑ j : κ, Φ W' i j • Matrix.single i j (1 : ℝ)) = Φ := by
    ext W' i j; exact congrFun (congrFun (matrix_eq_sum_single (Φ W')).symm i) j
  have hL : (∑ i : ι, ∑ j : κ, (L_entry i j).smulRight (Matrix.single i j (1 : ℝ))) = L := by
    ext U i j
    have hU := congrFun (congrFun (matrix_eq_sum_single (L U)).symm i) j
    rw [← hU]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by rw [h_apply U i' j']
  rwa [hΦ, hL] at hsum

/-- **Mean-feature directional derivative identity**:
`D_W \mathbb{E}_W[F(s, A)][U]
= \tau^{-1} \mathbb{E}_W[(F(s, A) - \mathbb{E}_W[F(s, A)])
\langle U, F(s, A) - \mathbb{E}_W[F(s, A)] \rangle_{\mathrm{F}}]`. -/
theorem hasFDerivAt_boltzmannExpectFeature [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    HasFDerivAt (fun W' ↦ boltzmannExpectFeature ν τ F W' s)
      (τ⁻¹ • boltzmannFeatureCovCLM ν W s hτ hF_meas hF_bdd) W := by
  have hB : 0 ≤ B := nonneg_bound_of_measureReal_univ_pos hν_pos hF_bdd
  let Z := boltzmannNormalizer ν τ F W s
  have hZ : boltzmannNormalizer ν τ F W s ≠ 0 :=
    boltzmannNormalizer_ne_zero ν W s hν_pos hτ hF_meas hF_bdd
  let E := boltzmannExpectFeature ν τ F W s
  let G_N (i : ι) (j : κ) : Matrix ι κ ℝ :=
    Matrix.of fun k l ↦ ∫ a, ((boltzmannKernel τ F W s a * F s a i j) / τ) * F s a k l ∂(ν s)
  let G_Z : Matrix ι κ ℝ := (Z / τ) • E
  let L_entry (i : ι) (j : κ) : Matrix ι κ ℝ →L[ℝ] ℝ :=
    (Z ^ 2)⁻¹ • (Z • frobeniusInnerCLM (G_N i j) -
      (∫ a, boltzmannKernel τ F W s a * F s a i j ∂(ν s)) • frobeniusInnerCLM G_Z)
  refine hasFDerivAt_matrix_of_entries (L_entry := L_entry) (fun i j ↦ ?_) (fun U i j ↦ ?_)
  · have hN : HasFDerivAt (fun W' ↦ ∫ a, boltzmannKernel τ F W' s a * F s a i j ∂(ν s))
        (frobeniusInnerCLM (G_N i j)) W :=
      hasFrobeniusGradAt_integral_boltzmannKernel_mul ν W s hτ hF_meas hF_bdd
        (measurable_feature_apply hF_meas i j)
        (fun a ↦ (abs_apply_le_nuclearNorm (F s a) i j).trans (hF_bdd a))
    have hD : HasFDerivAt (fun W' ↦ boltzmannNormalizer ν τ F W' s)
        (frobeniusInnerCLM G_Z) W :=
      hasFDerivAt_boltzmannNormalizer ν W s hν_pos hτ hF_meas hF_bdd
    have hD_inv := (hasDerivAt_inv hZ).comp_hasFDerivAt W hD
    have hmul := hN.mul hD_inv
    have hfn : ((fun W' ↦ ∫ a, boltzmannKernel τ F W' s a * F s a i j ∂(ν s)) *
        ((fun y : ℝ ↦ y⁻¹) ∘ fun W' ↦ boltzmannNormalizer ν τ F W' s)) =
        fun W' ↦ boltzmannExpectFeature ν τ F W' s i j := by
      ext W'
      simp only [Pi.mul_apply, Function.comp_apply, boltzmannExpectFeature_apply,
        boltzmannDensity_def, ← div_eq_mul_inv, ← integral_div]
      exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by ring)
    rw [hfn] at hmul
    refine hmul.congr_fderiv ?_
    ext U
    simp only [Z, L_entry, add_apply, sub_apply, smul_apply, frobeniusInnerCLM_apply,
      smul_eq_mul, Function.comp_apply]
    field_simp [hZ]
    ring
  · simp only [smul_apply, boltzmannFeatureCovCLM_apply, boltzmannFeatureCovDir_apply,
      Matrix.smul_apply, smul_eq_mul, L_entry, sub_apply, frobeniusInnerCLM_apply]
    have hGN_int (k : ι) (l : κ) :
        Integrable (fun a ↦ ((boltzmannKernel τ F W s a * F s a i j) / τ) * F s a k l) (ν s) := by
      have heq : (fun a ↦ ((boltzmannKernel τ F W s a * F s a i j) / τ) * F s a k l) =
          fun a ↦ (boltzmannKernel τ F W s a * (F s a i j * F s a k l)) / τ := by ext a; ring
      rw [heq]
      refine (integrable_boltzmannKernel_mul ν W s hτ hF_meas hF_bdd
        ((measurable_feature_apply hF_meas i j).mul (measurable_feature_apply hF_meas k l))
        (C := B * B) fun a ↦ ?_).div_const τ
      change |F s a i j * F s a k l| ≤ B * B
      rw [abs_mul]
      exact mul_le_mul ((abs_apply_le_nuclearNorm (F s a) i j).trans (hF_bdd a))
        ((abs_apply_le_nuclearNorm (F s a) k l).trans (hF_bdd a)) (abs_nonneg _) hB
    have hGN_eq : frobeniusInner (G_N i j) U =
        (Z / τ) * ∫ a, boltzmannDensity ν τ F W s a *
          (F s a i j * frobeniusInner U (F s a)) ∂(ν s) := by
      rw [frobeniusInner_comm, frobeniusInner_matrix_integral U hGN_int, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
      change ((boltzmannKernel τ F W s a * F s a i j) / τ) * frobeniusInner U (F s a) =
        (boltzmannNormalizer ν τ F W s / τ) *
          (boltzmannDensity ν τ F W s a * (F s a i j * frobeniusInner U (F s a)))
      rw [boltzmannDensity_def]
      field_simp [hZ, hτ.ne']
    have hGZ_eq : frobeniusInner G_Z U = (Z / τ) * frobeniusInner U E := by
      dsimp [G_Z]; rw [frobeniusInner_smul_left, frobeniusInner_comm]
    have hN_eq : ∫ a, boltzmannKernel τ F W s a * F s a i j ∂(ν s) = Z * E i j := by
      have hE : E i j = (∫ a, boltzmannKernel τ F W s a * F s a i j ∂(ν s)) / Z := by
        simp only [E, Z, boltzmannExpectFeature_apply, boltzmannDensity_def,
          div_mul_eq_mul_div, integral_div]
      rw [hE, mul_div_cancel₀ _ hZ]
    have hfg_int : Integrable (fun a ↦ boltzmannDensity ν τ F W s a *
        (F s a i j * frobeniusInner U (F s a))) (ν s) := by
      refine integrable_boltzmannDensity_mul ν W s hτ hF_meas hF_bdd
        ((measurable_feature_apply hF_meas i j).mul
          (measurable_frobeniusInner_feature U hF_meas))
        (C := B * (‖U‖ * B)) fun a ↦ ?_
      rw [abs_mul]
      exact mul_le_mul ((abs_apply_le_nuclearNorm (F s a) i j).trans (hF_bdd a))
        (abs_frobeniusInner_feature_le U (hF_bdd a)) (abs_nonneg _) hB
    have hcov := integral_density_mul_centered_mul
      (integrable_boltzmannDensity ν W s hτ hF_meas hF_bdd)
      (integrable_boltzmannDensity_mul_feature_apply ν W s hτ hF_meas hF_bdd i j)
      (integrable_boltzmannDensity_mul_frobeniusInner ν W U s hτ hF_meas hF_bdd)
      hfg_int
      (integral_boltzmannDensity_eq_one ν W s hν_pos hτ hF_meas hF_bdd)
      (boltzmannExpectFeature_apply ν τ F W s i j).symm
      (frobeniusInner_boltzmannExpectFeature ν W U s hτ hF_meas hF_bdd).symm
    have hcov' : ∫ a, boltzmannDensity ν τ F W s a *
        ((F s a - E) i j * frobeniusInner U (F s a - E)) ∂(ν s) =
        (∫ a, boltzmannDensity ν τ F W s a *
          (F s a i j * frobeniusInner U (F s a)) ∂(ν s)) - E i j * frobeniusInner U E := by
      refine (integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)).trans hcov
      simp only [E, Matrix.sub_apply, frobeniusInner_sub_right]
    change τ⁻¹ * ∫ a, boltzmannDensity ν τ F W s a *
      ((F s a - E) i j * frobeniusInner U (F s a - E)) ∂(ν s) =
      (Z ^ 2)⁻¹ * (Z * frobeniusInner (G_N i j) U -
        (∫ a, boltzmannKernel τ F W s a * F s a i j ∂(ν s)) * frobeniusInner G_Z U)
    rw [hcov', hGN_eq, hGZ_eq, hN_eq]
    dsimp [Z]
    field_simp [hZ, hτ.ne']

/-- Evaluation of `fderiv ℝ (fun W' ↦ boltzmannExpectFeature ν τ F W' s) W` at direction `U`. -/
theorem fderiv_boltzmannExpectFeature_apply [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W U : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    fderiv ℝ (fun W' ↦ boltzmannExpectFeature ν τ F W' s) W U =
      τ⁻¹ • boltzmannFeatureCovDir ν τ F W s U := by
  rw [(hasFDerivAt_boltzmannExpectFeature ν W s hν_pos hτ hF_meas hF_bdd).fderiv,
    smul_apply, boltzmannFeatureCovCLM_apply]

/-- **Boltzmann score directional derivative identity**:
`D_W S_W(s, a)[U]
= -\tau^{-2} \mathbb{E}_W[(F(s, A) - \mathbb{E}_W[F(s, A)])
\langle U, F(s, A) - \mathbb{E}_W[F(s, A)] \rangle_{\mathrm{F}}]`. -/
theorem hasFDerivAt_boltzmannScoreFormula [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) :
    HasFDerivAt (fun W' ↦ boltzmannScoreFormula ν τ F W' s a)
      (-(τ ^ 2)⁻¹ • boltzmannFeatureCovCLM ν W s hτ hF_meas hF_bdd) W := by
  have hE := hasFDerivAt_boltzmannExpectFeature ν W s hν_pos hτ hF_meas hF_bdd
  have hsub : HasFDerivAt (fun W' ↦ F s a - boltzmannExpectFeature ν τ F W' s)
      (-(τ⁻¹ • boltzmannFeatureCovCLM ν W s hτ hF_meas hF_bdd)) W := hE.const_sub (F s a)
  have hsmul := hsub.const_smul τ⁻¹
  have hclm : τ⁻¹ • -(τ⁻¹ • boltzmannFeatureCovCLM ν W s hτ hF_meas hF_bdd) =
      -(τ ^ 2)⁻¹ • boltzmannFeatureCovCLM ν W s hτ hF_meas hF_bdd := by
    ext U i j
    simp only [smul_apply, neg_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rwa [hclm] at hsmul

/-- Evaluation of `fderiv ℝ (fun W' ↦ boltzmannScoreFormula ν τ F W' s a) W` at direction `U`. -/
theorem fderiv_boltzmannScoreFormula_apply [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W U : Matrix ι κ ℝ) (s : S_state) (a : A) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) :
    fderiv ℝ (fun W' ↦ boltzmannScoreFormula ν τ F W' s a) W U =
      -(τ ^ 2)⁻¹ • boltzmannFeatureCovDir ν τ F W s U := by
  rw [(hasFDerivAt_boltzmannScoreFormula ν W s a hν_pos hτ hF_meas hF_bdd).fderiv,
    smul_apply, boltzmannFeatureCovCLM_apply]

/-- Pairing `V` with `boltzmannFeatureCovDir ν τ F W s U` produces the scalar feature covariance
`\mathrm{Cov}_W(\langle V, F(s, A) \rangle_{\mathrm{F}},
\langle U, F(s, A) \rangle_{\mathrm{F}})`. -/
theorem frobeniusInner_boltzmannFeatureCovDir [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W V U : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    frobeniusInner V (boltzmannFeatureCovDir ν τ F W s U) =
      ∫ a, boltzmannDensity ν τ F W s a *
        (frobeniusInner V (F s a - boltzmannExpectFeature ν τ F W s) *
          frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s)) ∂(ν s) := by
  have hint (i : ι) (j : κ) :
      Integrable (fun a ↦ (boltzmannDensity ν τ F W s a *
        frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s)) *
          (F s a - boltzmannExpectFeature ν τ F W s) i j) (ν s) := by
    have heq : (fun a ↦ (boltzmannDensity ν τ F W s a *
        frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s)) *
          (F s a - boltzmannExpectFeature ν τ F W s) i j) =
        fun a ↦ boltzmannDensity ν τ F W s a *
          ((F s a - boltzmannExpectFeature ν τ F W s) i j *
            frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s)) := by ext a; ring
    rw [heq]
    exact integrable_boltzmannFeatureCovDir_integrand ν W U s hτ hF_meas hF_bdd i j
  have h1 := frobeniusInner_matrix_integral
    (w := fun a ↦ boltzmannDensity ν τ F W s a *
      frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s))
    (M := fun a ↦ F s a - boltzmannExpectFeature ν τ F W s) V hint
  refine (congrArg (frobeniusInner V) ?_).trans (h1.trans ?_)
  · ext i j
    simp only [boltzmannFeatureCovDir_apply, Matrix.of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by ring)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by ring)

/-- **Dual covariance identity for the Boltzmann score derivative**:
`\langle V, D_W S_W(s, a)[U] \rangle_{\mathrm{F}}
= -\tau^{-2} \mathrm{Cov}_W(\langle V, F(s, A) \rangle_{\mathrm{F}},
\langle U, F(s, A) \rangle_{\mathrm{F}})`. -/
theorem frobeniusInner_fderiv_boltzmannScoreFormula [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W V U : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    frobeniusInner V (-(τ ^ 2)⁻¹ • boltzmannFeatureCovDir ν τ F W s U) =
      -(τ ^ 2)⁻¹ * ∫ a, boltzmannDensity ν τ F W s a *
        (frobeniusInner V (F s a - boltzmannExpectFeature ν τ F W s) *
          frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s)) ∂(ν s) := by
  rw [frobeniusInner_smul_right,
    frobeniusInner_boltzmannFeatureCovDir ν W V U s hτ hF_meas hF_bdd]

/-- Integrability of the scalar covariance product
`a ↦ boltzmannDensity ν τ F W s a * (frobeniusInner V (F s a - E) * frobeniusInner U (F s a - E))`.
-/
theorem integrable_boltzmann_cov_frobeniusInner [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W V U : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    Integrable (fun a ↦ boltzmannDensity ν τ F W s a *
      (frobeniusInner V (F s a - boltzmannExpectFeature ν τ F W s) *
        frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s))) (ν s) := by
  let R_E := max B 0 + (boltzmannExpectFeature ν τ F W s).nuclearNorm
  have hRE : 0 ≤ R_E := add_nonneg (le_max_right B 0) (Matrix.nuclearNorm_nonneg _)
  have hF_bdd' (a : A) : (F s a).nuclearNorm ≤ max B 0 := (hF_bdd a).trans (le_max_left B 0)
  refine integrable_boltzmannDensity_mul ν W s hτ hF_meas hF_bdd
    ((measurable_frobeniusInner_centered_feature ν τ W V s hF_meas).mul
      (measurable_frobeniusInner_centered_feature ν τ W U s hF_meas))
    (C := (‖V‖ * R_E) * (‖U‖ * R_E)) fun a ↦ ?_
  rw [abs_mul]
  exact mul_le_mul (abs_frobeniusInner_centered_feature_le ν τ W V s a hF_bdd')
    (abs_frobeniusInner_centered_feature_le ν τ W U s a hF_bdd')
    (abs_nonneg _) (mul_nonneg (norm_nonneg V) hRE)

/-- **Popoviciu scalar variance bound for the feature pairing `\langle U, F(s, A) \rangle`**:
since `\langle U, F(s, a) \rangle_{\mathrm{F}} \in [-B \lVert U \rVert_{\mathrm{op}},
B \lVert U \rVert_{\mathrm{op}}]`, its variance under the Boltzmann policy satisfies
`\mathrm{Var}_W(\langle U, F(s, A) \rangle_{\mathrm{F}}) \le B^2 \lVert U \rVert_{\mathrm{op}}^2`.
-/
theorem boltzmann_scalar_variance_le [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W U : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    ∫ a, boltzmannDensity ν τ F W s a *
      (frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s)) ^ 2 ∂(ν s) ≤
      B ^ 2 * ‖U‖ ^ 2 := by
  have hB : 0 ≤ B := nonneg_bound_of_measureReal_univ_pos hν_pos hF_bdd
  let p : A → ℝ := boltzmannDensity ν τ F W s
  let Y : A → ℝ := fun a ↦ frobeniusInner U (F s a)
  let m : ℝ := frobeniusInner U (boltzmannExpectFeature ν τ F W s)
  let β : ℝ := B * ‖U‖
  let α : ℝ := -(B * ‖U‖)
  have hp_int : Integrable p (ν s) := integrable_boltzmannDensity ν W s hτ hF_meas hF_bdd
  have hY_int : Integrable (fun a ↦ p a * Y a) (ν s) :=
    integrable_boltzmannDensity_mul_frobeniusInner ν W U s hτ hF_meas hF_bdd
  have hY2_int : Integrable (fun a ↦ p a * (Y a * Y a)) (ν s) := by
    refine integrable_boltzmannDensity_mul ν W s hτ hF_meas hF_bdd
      ((measurable_frobeniusInner_feature U hF_meas).mul
        (measurable_frobeniusInner_feature U hF_meas))
      (C := (‖U‖ * B) * (‖U‖ * B)) fun a ↦ ?_
    rw [abs_mul]
    exact mul_le_mul (abs_frobeniusInner_feature_le U (hF_bdd a))
      (abs_frobeniusInner_feature_le U (hF_bdd a)) (abs_nonneg _)
      (mul_nonneg (norm_nonneg U) hB)
  have hp1 : ∫ a, p a ∂(ν s) = 1 :=
    integral_boltzmannDensity_eq_one ν W s hν_pos hτ hF_meas hF_bdd
  have hm : ∫ a, p a * Y a ∂(ν s) = m :=
    (frobeniusInner_boltzmannExpectFeature ν W U s hτ hF_meas hF_bdd).symm
  have hvar_eq : ∫ a, p a * (frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s)) ^ 2 ∂(ν s)
      = (∫ a, p a * (Y a * Y a) ∂(ν s)) - m ^ 2 := by
    rw [sq m]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)).trans
      (integral_density_mul_centered_mul hp_int hY_int hY_int hY2_int hp1 hm hm)
    dsimp [p, Y, m]
    rw [frobeniusInner_sub_right, sq]
  have hbd_nn : 0 ≤ ∫ a, p a * ((β - Y a) * (Y a - α)) ∂(ν s) := by
    refine integral_nonneg fun a ↦ mul_nonneg (boltzmannDensity_nonneg ν τ F W s a) ?_
    have hYa : |Y a| ≤ B * ‖U‖ := by
      rw [mul_comm]; exact abs_frobeniusInner_feature_le U (hF_bdd a)
    exact mul_nonneg (sub_nonneg.mpr (abs_le.mp hYa).2) (sub_nonneg.mpr (abs_le.mp hYa).1)
  have hbd_eq : ∫ a, p a * ((β - Y a) * (Y a - α)) ∂(ν s) =
      (β - m) * (m - α) - ((∫ a, p a * (Y a * Y a) ∂(ν s)) - m ^ 2) := by
    have h1 : Integrable (fun a ↦ (α + β) * (p a * Y a) - p a * (Y a * Y a)) (ν s) :=
      (hY_int.const_mul (α + β)).sub hY2_int
    have h2 : Integrable (fun a ↦ (α * β) * p a) (ν s) := hp_int.const_mul (α * β)
    have heq : (fun a ↦ p a * ((β - Y a) * (Y a - α))) =
        fun a ↦ ((α + β) * (p a * Y a) - p a * (Y a * Y a)) - (α * β) * p a := by
      ext a; ring
    rw [heq, integral_sub h1 h2, integral_sub (hY_int.const_mul (α + β)) hY2_int,
      integral_const_mul, integral_const_mul, hp1, hm]
    ring
  have hle1 : ∫ a, p a * (frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s)) ^ 2 ∂(ν s)
      ≤ (β - m) * (m - α) := by linarith
  have hle2 := sub_mul_sub_le_sq_div_four α β m
  have hwidth : (β - α) ^ 2 / 4 = B ^ 2 * ‖U‖ ^ 2 := by dsimp [α, β]; ring
  exact hle1.trans (hle2.trans_eq hwidth)

private lemma sq_le_mul_of_quadratic_nonneg {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  by_cases hc0 : c = 0
  · have hb : b = 0 := by
      by_contra hne
      have hbad := h (-(a + 1) / (2 * b))
      rw [hc0, mul_zero, add_zero] at hbad
      have hsimpl : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hne]
      linarith
    simp [hc0, hb]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hmul := mul_nonneg hc_pos.le (h (-b / c))
    have hident : c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) = a * c - b ^ 2 := by
      field_simp [hc0]; ring
    linarith

/-- **Cauchy–Schwarz covariance bound on the Boltzmann score derivative**:
`|\langle V, D_W S_W(s, a)[U] \rangle_{\mathrm{F}}|
\le (B^2 / \tau^2) \lVert V \rVert_{\mathrm{op}} \lVert U \rVert_{\mathrm{op}}`. -/
theorem abs_frobeniusInner_fderiv_boltzmannScore_le [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W V U : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    |frobeniusInner V (-(τ ^ 2)⁻¹ • boltzmannFeatureCovDir ν τ F W s U)| ≤
      boltzmannLipschitzConst B τ * ‖V‖ * ‖U‖ := by
  let p : A → ℝ := boltzmannDensity ν τ F W s
  let f : A → ℝ := fun a ↦ frobeniusInner V (F s a - boltzmannExpectFeature ν τ F W s)
  let g : A → ℝ := fun a ↦ frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s)
  have hf2_int : Integrable (fun a ↦ p a * f a ^ 2) (ν s) := by
    simpa only [sq] using integrable_boltzmann_cov_frobeniusInner ν W V V s hτ hF_meas hF_bdd
  have hg2_int : Integrable (fun a ↦ p a * g a ^ 2) (ν s) := by
    simpa only [sq] using integrable_boltzmann_cov_frobeniusInner ν W U U s hτ hF_meas hF_bdd
  have hfg_int : Integrable (fun a ↦ p a * (f a * g a)) (ν s) :=
    integrable_boltzmann_cov_frobeniusInner ν W V U s hτ hF_meas hF_bdd
  have hg2_nn : 0 ≤ ∫ a, p a * g a ^ 2 ∂(ν s) :=
    integral_nonneg fun a ↦ mul_nonneg (boltzmannDensity_nonneg ν τ F W s a) (sq_nonneg _)
  have hquad (t : ℝ) :
      0 ≤ (∫ a, p a * f a ^ 2 ∂(ν s)) + 2 * t * (∫ a, p a * (f a * g a) ∂(ν s)) +
        t ^ 2 * (∫ a, p a * g a ^ 2 ∂(ν s)) := by
    have h1 : Integrable (fun a ↦ p a * f a ^ 2 + (2 * t) * (p a * (f a * g a))) (ν s) :=
      hf2_int.add (hfg_int.const_mul (2 * t))
    have h2 : Integrable (fun a ↦ (t ^ 2) * (p a * g a ^ 2)) (ν s) := hg2_int.const_mul (t ^ 2)
    have hint : ∫ a, p a * (f a + t * g a) ^ 2 ∂(ν s) =
        (∫ a, p a * f a ^ 2 ∂(ν s)) + 2 * t * (∫ a, p a * (f a * g a) ∂(ν s)) +
          t ^ 2 * (∫ a, p a * g a ^ 2 ∂(ν s)) := by
      have heq : (fun a ↦ p a * (f a + t * g a) ^ 2) =
          fun a ↦ (p a * f a ^ 2 + (2 * t) * (p a * (f a * g a))) +
            (t ^ 2) * (p a * g a ^ 2) := by ext a; ring
      rw [heq, integral_add h1 h2, integral_add hf2_int (hfg_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    rw [← hint]
    exact integral_nonneg fun a ↦ mul_nonneg (boltzmannDensity_nonneg ν τ F W s a) (sq_nonneg _)
  have hcs := sq_le_mul_of_quadratic_nonneg hg2_nn hquad
  have hbound_sq : (∫ a, p a * (f a * g a) ∂(ν s)) ^ 2 ≤ (B ^ 2 * ‖V‖ * ‖U‖) ^ 2 := by
    calc
      (∫ a, p a * (f a * g a) ∂(ν s)) ^ 2
          ≤ (∫ a, p a * f a ^ 2 ∂(ν s)) * (∫ a, p a * g a ^ 2 ∂(ν s)) := hcs
      _ ≤ (B ^ 2 * ‖V‖ ^ 2) * (B ^ 2 * ‖U‖ ^ 2) :=
          mul_le_mul (boltzmann_scalar_variance_le ν W V s hν_pos hτ hF_meas hF_bdd)
            (boltzmann_scalar_variance_le ν W U s hν_pos hτ hF_meas hF_bdd)
            hg2_nn (mul_nonneg (sq_nonneg B) (sq_nonneg ‖V‖))
      _ = (B ^ 2 * ‖V‖ * ‖U‖) ^ 2 := by ring
  have hcov_abs : |∫ a, p a * (f a * g a) ∂(ν s)| ≤ B ^ 2 * ‖V‖ * ‖U‖ :=
    abs_le.mpr (abs_le_of_sq_le_sq' hbound_sq
      (mul_nonneg (mul_nonneg (sq_nonneg B) (norm_nonneg V)) (norm_nonneg U)))
  rw [frobeniusInner_fderiv_boltzmannScoreFormula ν W V U s hτ hF_meas hF_bdd,
    abs_mul, abs_neg, abs_inv, abs_sq, boltzmannLipschitzConst_def]
  calc
    (τ ^ 2)⁻¹ * |∫ a, p a * (f a * g a) ∂(ν s)|
        ≤ (τ ^ 2)⁻¹ * (B ^ 2 * ‖V‖ * ‖U‖) :=
          mul_le_mul_of_nonneg_left hcov_abs (inv_nonneg.mpr (sq_nonneg τ))
    _ = B ^ 2 / τ ^ 2 * ‖V‖ * ‖U‖ := by ring

/-- **Nuclear-to-operator bound on the Boltzmann score Fréchet derivative**:
`\lVert D_W S_W(s, a)[U] \rVert_* \le (B^2 / \tau^2) \lVert U \rVert_{\mathrm{op}}`. -/
theorem nuclearNorm_fderiv_boltzmannScoreFormula_le [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W U : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    (-(τ ^ 2)⁻¹ • boltzmannFeatureCovDir ν τ F W s U).nuclearNorm ≤
      boltzmannLipschitzConst B τ * ‖U‖ := by
  refine nuclearNorm_le_of_forall_abs_frobeniusInner_le
    (mul_nonneg (boltzmannLipschitzConst_nonneg B τ) (norm_nonneg U)) fun V ↦ ?_
  rw [mul_right_comm]
  exact abs_frobeniusInner_fderiv_boltzmannScore_le ν W V U s hν_pos hτ hF_meas hF_bdd

/-- **Global nuclear-to-operator Lipschitz continuity of `boltzmannScoreFormula`**:
`\lVert S_W(s, a) - S_{W'}(s, a) \rVert_*
\le (B^2 / \tau^2) \lVert W - W' \rVert_{\mathrm{op}}`. -/
theorem nuclearNorm_boltzmannScore_sub_le [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W W' : Matrix ι κ ℝ) (s : S_state) (a : A) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) :
    (boltzmannScoreFormula ν τ F W s a - boltzmannScoreFormula ν τ F W' s a).nuclearNorm ≤
      boltzmannLipschitzConst B τ * ‖W - W'‖ :=
  nuclearNorm_sub_le_of_hasFDerivAt_le (boltzmannLipschitzConst_nonneg B τ)
    (fun Z ↦ hasFDerivAt_boltzmannScoreFormula ν Z s a hν_pos hτ hF_meas hF_bdd)
    (fun Z U ↦ nuclearNorm_fderiv_boltzmannScoreFormula_le ν Z U s hν_pos hτ hF_meas hF_bdd)
    W W'

/-- **Global nuclear-to-operator Lipschitz continuity of `policyScore (boltzmannDensity ν τ F)`**:
`\lVert \nabla_W \log \pi_W(a \mid s) - \nabla_{W'} \log \pi_{W'}(a \mid s) \rVert_*
\le (B^2 / \tau^2) \lVert W - W' \rVert_{\mathrm{op}}`. -/
theorem nuclearNorm_policyScore_boltzmann_sub_le [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W W' : Matrix ι κ ℝ) (s : S_state) (a : A) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) :
    (policyScore (boltzmannDensity ν τ F) W s a -
        policyScore (boltzmannDensity ν τ F) W' s a).nuclearNorm ≤
      boltzmannLipschitzConst B τ * ‖W - W'‖ := by
  rw [policyScore_boltzmannDensity ν W s a hν_pos hτ hF_meas hF_bdd,
    policyScore_boltzmannDensity ν W' s a hν_pos hτ hF_meas hF_bdd]
  exact nuclearNorm_boltzmannScore_sub_le ν W W' s a hν_pos hτ hF_meas hF_bdd

/-- Global score Lipschitz continuity `HasScoreLipschitz` for
`policyScore (boltzmannDensity ν τ F)` over `Set.univ` with Lipschitz constant
`boltzmannLipschitzConst B τ = B ^ 2 / τ ^ 2`. -/
theorem hasScoreLipschitz_boltzmann [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    [∀ s, IsFiniteMeasure (ν s)]
    (hν_pos : ∀ s, 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : ∀ s, Measurable (F s)) (hF_bdd : ∀ s a, (F s a).nuclearNorm ≤ B) :
    HasScoreLipschitz (policyScore (boltzmannDensity ν τ F)) Set.univ
      (boltzmannLipschitzConst B τ) :=
  fun W W' s a _ ↦
    nuclearNorm_policyScore_boltzmann_sub_le ν W W' s a (hν_pos s) hτ (hF_meas s) (hF_bdd s)

/-- **Combined score regularity (`SatisfiesScoreRegularity`) for Boltzmann policies with bounded
matrix features**: uniform score bound `R_\pi = 2 B / \tau` and global nuclear-to-operator score
Lipschitz constant `L_\pi = B^2 / \tau^2`. -/
theorem satisfiesScoreRegularity_boltzmann [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    [∀ s, IsFiniteMeasure (ν s)]
    (hν_pos : ∀ s, 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : ∀ s, Measurable (F s)) (hF_bdd : ∀ s a, (F s a).nuclearNorm ≤ B) :
    SatisfiesScoreRegularity (policyScore (boltzmannDensity ν τ F)) Set.univ
      (boltzmannRadius B τ) (boltzmannLipschitzConst B τ) :=
  ⟨hasUniformScoreBound_boltzmann ν hν_pos hτ hF_meas hF_bdd,
    hasScoreLipschitz_boltzmann ν hν_pos hτ hF_meas hF_bdd⟩

/-- **Full statement of linear Boltzmann preference regularity**:
normalizability for every parameter matrix `W`, closed-form score identity
`\nabla_W \log \pi_W(a \mid s) = (F(s, a) - \mathbb{E}_W[F(s, A)]) / \tau`, and both regularity
requirements with `R_\pi = 2 B / \tau` and `L_\pi = B^2 / \tau^2`. -/
theorem boltzmann_score_regularity [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    [∀ s, IsFiniteMeasure (ν s)]
    (hν_pos : ∀ s, 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : ∀ s, Measurable (F s)) (hF_bdd : ∀ s a, (F s a).nuclearNorm ≤ B) :
    (∀ W s, 0 < boltzmannNormalizer ν τ F W s ∧
      ∫ a, boltzmannDensity ν τ F W s a ∂(ν s) = 1) ∧
    (∀ W s a, policyScore (boltzmannDensity ν τ F) W s a =
      boltzmannScoreFormula ν τ F W s a) ∧
    SatisfiesScoreRegularity (policyScore (boltzmannDensity ν τ F)) Set.univ
      (boltzmannRadius B τ) (boltzmannLipschitzConst B τ) :=
  ⟨fun W s ↦
      ⟨boltzmannNormalizer_pos ν W s (hν_pos s) hτ (hF_meas s) (hF_bdd s),
        integral_boltzmannDensity_eq_one ν W s (hν_pos s) hτ (hF_meas s) (hF_bdd s)⟩,
    fun W s a ↦ policyScore_boltzmannDensity ν W s a (hν_pos s) hτ (hF_meas s) (hF_bdd s),
    satisfiesScoreRegularity_boltzmann ν hν_pos hτ hF_meas hF_bdd⟩

end CovarianceAndLipschitz

/-! ### 2. Two-Action Scalar Sharpness Witness, Infinite-Mass Non-Normalizability, and Rank Bound -/

section SharpnessAndNonNormalizability

variable {S_state A ι κ : Type*}

/-- Two-action `1 × 1` scalar feature map `F(s, 0) = +B` and `F(s, 1) = -B` on `Fin 2` witnessing
sharpness of the Boltzmann score Lipschitz constant `L_\pi = B^2 / \tau^2` at `W = 0`. -/
def boltzmannSharpnessFeature (B : ℝ) (_ : S_state) (a : Fin 2) : Matrix (Fin 1) (Fin 1) ℝ :=
  if a = 0 then Matrix.of (fun _ _ ↦ B) else Matrix.of (fun _ _ ↦ -B)

/-- Definitional expansion of `boltzmannSharpnessFeature`. -/
theorem boltzmannSharpnessFeature_def (B : ℝ) (s : S_state) (a : Fin 2) :
    boltzmannSharpnessFeature B s a =
      if a = 0 then Matrix.of (fun _ _ ↦ B) else Matrix.of (fun _ _ ↦ -B) := rfl

/-- Evaluation of `boltzmannSharpnessFeature` at action `0 : Fin 2`. -/
@[simp, grind =] theorem boltzmannSharpnessFeature_zero (B : ℝ) (s : S_state) :
    boltzmannSharpnessFeature B s 0 = Matrix.of (fun _ _ ↦ B) := rfl

/-- Evaluation of `boltzmannSharpnessFeature` at action `1 : Fin 2`. -/
@[simp, grind =] theorem boltzmannSharpnessFeature_one (B : ℝ) (s : S_state) :
    boltzmannSharpnessFeature B s 1 = Matrix.of (fun _ _ ↦ -B) := rfl

/-- Measurability of `boltzmannSharpnessFeature B s` on `Fin 2`. -/
theorem measurable_boltzmannSharpnessFeature (B : ℝ) (s : S_state) :
    Measurable (boltzmannSharpnessFeature B s) := measurable_of_finite _

/-- Nuclear norm of `boltzmannSharpnessFeature B s a` equals `B` (and in particular is `≤ B`) for
`0 ≤ B`. -/
theorem boltzmannSharpness_nuclearNorm_le {B : ℝ} (hB : 0 ≤ B) (s : S_state) (a : Fin 2) :
    (boltzmannSharpnessFeature B s a).nuclearNorm ≤ B := by
  rw [nuclearNorm_fin_one_eq_abs]; fin_cases a <;> simp [abs_of_nonneg hB]

/-- Under counting measure on `Fin 2`, `(Measure.count : Measure (Fin 2)).real Set.univ = 2`. -/
theorem measureReal_count_fin_two_univ :
    (Measure.count : Measure (Fin 2)).real Set.univ = 2 := by
  simp [measureReal_def, Measure.count_univ, ENat.card_eq_coe_fintype_card]

/-- Strict positivity of `(Measure.count : Measure (Fin 2)).real Set.univ`. -/
theorem measureReal_count_fin_two_univ_pos :
    0 < (Measure.count : Measure (Fin 2)).real Set.univ := by
  rw [measureReal_count_fin_two_univ]; norm_num

/-- At `W = 0`, the expected feature matrix of `boltzmannSharpnessFeature B` under counting measure
on `Fin 2` vanishes: `\mathbb{E}_0[F(s, A)] = 0`. -/
theorem boltzmannExpectFeature_sharpness_zero (B τ : ℝ) (s : S_state) :
    boltzmannExpectFeature (fun _ : S_state ↦ (Measure.count : Measure (Fin 2)))
      τ (boltzmannSharpnessFeature B) 0 s = 0 := by
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j, boltzmannExpectFeature_apply, Matrix.zero_apply,
    integral_fintype (Integrable.of_finite), Fin.sum_univ_two]
  simp [measureReal_def]

/-- At `W = 0`, the directional feature covariance of `boltzmannSharpnessFeature B` in unit
direction `U = 1` (`Matrix.of fun _ _ ↦ 1`) has entry `(0, 0)` equal to `B ^ 2`. -/
theorem boltzmannFeatureCovDir_sharpness_zero (B τ : ℝ) (s : S_state) :
    boltzmannFeatureCovDir (fun _ : S_state ↦ (Measure.count : Measure (Fin 2)))
      τ (boltzmannSharpnessFeature B) 0 s (Matrix.of fun _ _ ↦ 1) 0 0 = B ^ 2 := by
  rw [boltzmannFeatureCovDir_apply, boltzmannExpectFeature_sharpness_zero]
  simp only [sub_zero]
  rw [integral_fintype (Integrable.of_finite), Fin.sum_univ_two]
  simp [frobeniusInner_apply, measureReal_def]
  ring

/-- **Two-action scalar sharpness of the Boltzmann score derivative**:
at `W = 0`, the `(0, 0)` entry of the directional derivative of `boltzmannScoreFormula` in unit
direction `U = 1` equals `-(B^2 / \tau^2)`. -/
theorem fderiv_boltzmannScoreFormula_sharpness_apply {B τ : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ)
    (s : S_state) (a : Fin 2) :
    fderiv ℝ (fun W' ↦ boltzmannScoreFormula
      (fun _ : S_state ↦ (Measure.count : Measure (Fin 2)))
      τ (boltzmannSharpnessFeature B) W' s a) 0 (Matrix.of fun _ _ ↦ 1) 0 0 =
      -(B ^ 2 / τ ^ 2) := by
  rw [fderiv_boltzmannScoreFormula_apply (fun _ : S_state ↦ (Measure.count : Measure (Fin 2)))
    0 (Matrix.of fun _ _ ↦ 1) s a measureReal_count_fin_two_univ_pos hτ
    (measurable_boltzmannSharpnessFeature B s) (boltzmannSharpness_nuclearNorm_le hB s),
    Matrix.smul_apply, smul_eq_mul, boltzmannFeatureCovDir_sharpness_zero]
  ring

/-- **Sharpness of `boltzmannLipschitzConst B τ = B^2 / \tau^2`**:
at `W = 0`, the nuclear norm of the directional derivative of `boltzmannScoreFormula` in the unit
spectral-norm direction `U = 1` equals `boltzmannLipschitzConst B τ`. -/
theorem nuclearNorm_fderiv_boltzmannScoreFormula_sharpness {B τ : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ)
    (s : S_state) (a : Fin 2) :
    (fderiv ℝ (fun W' ↦ boltzmannScoreFormula
      (fun _ : S_state ↦ (Measure.count : Measure (Fin 2)))
      τ (boltzmannSharpnessFeature B) W' s a) 0 (Matrix.of fun _ _ ↦ 1)).nuclearNorm =
      boltzmannLipschitzConst B τ := by
  rw [nuclearNorm_fin_one_eq_abs, fderiv_boltzmannScoreFormula_sharpness_apply hB hτ s a,
    abs_neg, boltzmannLipschitzConst_def,
    abs_of_nonneg (div_nonneg (sq_nonneg B) (sq_nonneg τ))]

/-- **Infinite-mass carrier non-normalizability (Lebesgue lower-integral divergence)**:
if `(ν s) Set.univ = ⊤`, `0 < τ`, and `∀ a, (F s a).nuclearNorm ≤ B`, then for every parameter
matrix `W : Matrix ι κ ℝ`, the lower Lebesgue integral of `boltzmannKernel τ F W s` over `(A, ν s)`
is `⊤`. -/
theorem lintegral_boltzmannKernel_eq_top_of_measure_univ_eq_top [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state)
    (hν_top : (ν s) Set.univ = ⊤) (hτ : 0 < τ) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    ∫⁻ a, ENNReal.ofReal (boltzmannKernel τ F W s a) ∂(ν s) = ⊤ := by
  rw [← top_le_iff]
  have hconst_ne : ENNReal.ofReal (Real.exp (-(‖W‖ * B / τ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  calc
    (⊤ : ℝ≥0∞)
        = ENNReal.ofReal (Real.exp (-(‖W‖ * B / τ))) * (ν s) Set.univ := by
          rw [hν_top, ENNReal.mul_top hconst_ne]
    _ = ∫⁻ _ : A, ENNReal.ofReal (Real.exp (-(‖W‖ * B / τ))) ∂(ν s) :=
          (lintegral_const _).symm
    _ ≤ ∫⁻ a, ENNReal.ofReal (boltzmannKernel τ F W s a) ∂(ν s) :=
          lintegral_mono fun a ↦
            ENNReal.ofReal_le_ofReal (exp_neg_le_boltzmannKernel W hτ (hF_bdd a))

/-- **Infinite-mass carrier non-integrability**:
if `(ν s) Set.univ = ⊤`, `0 < τ`, and `∀ a, (F s a).nuclearNorm ≤ B`, then `boltzmannKernel τ F W s`
is not Bochner integrable with respect to `ν s` for any parameter matrix `W`. -/
theorem not_integrable_boltzmannKernel_of_measure_univ_eq_top [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state)
    (hν_top : (ν s) Set.univ = ⊤) (hτ : 0 < τ) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    ¬ Integrable (boltzmannKernel τ F W s) (ν s) := by
  intro hint
  have hlt : ∫⁻ a, ENNReal.ofReal (boltzmannKernel τ F W s a) ∂(ν s) < ⊤ := by
    refine (lintegral_mono fun a ↦ ?_).trans_lt hint.2
    rw [← Real.eNorm_eq_ofReal (boltzmannKernel_nonneg τ F W s a)]
  rw [lintegral_boltzmannKernel_eq_top_of_measure_univ_eq_top ν W s hν_top hτ hF_bdd] at hlt
  exact lt_irrefl ⊤ hlt

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius-to-nuclear rank factor conversion bound**:
`\lVert M \rVert_* \le \sqrt{\mathrm{rank}(M)} \lVert M \rVert_{\mathrm{F}}`. -/
theorem boltzmann_nuclearNorm_le_sqrt_rank_mul_frobenius
    [Fintype ι] [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℝ) :
    M.nuclearNorm ≤ Real.sqrt (M.rank : ℝ) * ‖M‖ :=
  Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius M

end SharpnessAndNonNormalizability

/-! ### 3. Boltzmann-to-Softmax Specialization and Section 6 Comparison Table -/

section ComparisonAndSpecialization

variable {S_state A α ι κ : Type*}

/-- The rank-one Boltzmann matrix feature `F(s, i) = e_i \phi(s)^\top` realizing the finite-action
linear-logit softmax policy as a Boltzmann policy with counting measure (Section 5, lines 524–526).
-/
noncomputable def softmaxBoltzmannFeature [DecidableEq α]
    (φ : S_state → EuclideanSpace ℝ κ) (s : S_state) (i : α) : Matrix α κ ℝ :=
  rankOneMatrix (EuclideanSpace.single i (1 : ℝ)) (φ s)

/-- Definitional expansion of `softmaxBoltzmannFeature`. -/
theorem softmaxBoltzmannFeature_def [DecidableEq α]
    (φ : S_state → EuclideanSpace ℝ κ) (s : S_state) (i : α) :
    softmaxBoltzmannFeature φ s i =
      rankOneMatrix (EuclideanSpace.single i (1 : ℝ)) (φ s) := rfl

/-- The nuclear norm of `softmaxBoltzmannFeature φ s i` equals the Euclidean norm `‖φ s‖`. -/
@[simp, grind =] theorem softmaxBoltzmannFeature_nuclearNorm_eq
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (φ : S_state → EuclideanSpace ℝ κ) (s : S_state) (i : α) :
    (softmaxBoltzmannFeature φ s i).nuclearNorm = ‖φ s‖ := by
  have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp
    nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]
  rw [softmaxBoltzmannFeature_def, nuclearNorm_rankOneMatrix, hnorm, one_mul]

/-- If `∀ s, ‖φ s‖ ≤ B`, then `softmaxBoltzmannFeature φ s i` has nuclear norm at most `B`. -/
theorem softmaxBoltzmannFeature_nuclearNorm_le
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    {φ : S_state → EuclideanSpace ℝ κ} {B : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) (s : S_state) (i : α) :
    (softmaxBoltzmannFeature φ s i).nuclearNorm ≤ B := by
  rw [softmaxBoltzmannFeature_nuclearNorm_eq]; exact hφ s

/-- **Softmax is the finite-action counting-measure specialization of the Boltzmann policy**
(Section 5, lines 524–526): with carrier `Measure.count` and `F(s, i) = e_i \phi(s)^\top`,
`boltzmannDensity` coincides identically with `softmaxProb`. -/
theorem boltzmannDensity_count_softmaxBoltzmannFeature
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (i : α) :
    boltzmannDensity (fun _ : S_state ↦ (Measure.count : Measure α))
      τ (softmaxBoltzmannFeature φ) W s i = softmaxProb τ φ W s i := by
  have hinner (j : α) :
      frobeniusInner W (softmaxBoltzmannFeature φ s j) = (W.toEuclideanLin (φ s)) j := by
    rw [softmaxBoltzmannFeature_def, frobeniusInner_rankOneMatrix_right,
      EuclideanSpace.inner_single_left]
    simp
  rw [boltzmannDensity_def, softmaxProb_def, softmaxNormalizer_def,
    boltzmannNormalizer_def, integral_fintype (Integrable.of_finite)]
  simp only [boltzmannKernel_def, hinner, measureReal_def, Measure.count_singleton,
    ENNReal.toReal_one, one_smul]

/-- The dedicated softmax score bound `R_\pi = \sqrt{2} B / \tau` is strictly sharper than (and in
particular bounded above by) the general Boltzmann score bound `2 B / \tau` for `0 ≤ B` and
`0 < τ`. -/
theorem softmaxRadius_le_boltzmannRadius {B τ : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ) :
    softmaxRadius B τ ≤ boltzmannRadius B τ := by
  rw [softmaxRadius_def, boltzmannRadius_def]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB) hτ.le
  have h2 : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
  exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq zero_le_two)

/-- The dedicated softmax score Lipschitz constant `L_\pi = B^2 / (2 \tau^2)` is half the general
Boltzmann score Lipschitz constant `B^2 / \tau^2`. -/
theorem softmaxLipschitzConst_le_boltzmannLipschitzConst (B τ : ℝ) :
    softmaxLipschitzConst B τ ≤ boltzmannLipschitzConst B τ := by
  rw [softmaxLipschitzConst_def, boltzmannLipschitzConst_def]
  have hnn : 0 ≤ B ^ 2 / τ ^ 2 := div_nonneg (sq_nonneg B) (sq_nonneg τ)
  linarith [show B ^ 2 / (2 * τ ^ 2) = (B ^ 2 / τ ^ 2) / 2 by ring]

/-- **Section 6 Table 1 Comparison Summary**:
all four parameterized policy classes analyzed in the paper —
1. **Truncated Gaussian** (`\mu_W(s) = W \phi(s)`, `\lVert \phi(s) \rVert_2 \le B`, fixed
   `\Sigma \succ 0`, bounded measurable support `\mathcal{A}` of diameter `\le D`) with
   `R_\pi = B D \lVert \Sigma^{-1} \rVert_{\mathrm{op}}` and
   `L_\pi = \frac{1}{4} B^2 D^2 \lVert \Sigma^{-1} \rVert_{\mathrm{op}}^2`,
2. **Product Cauchy** (`\mu_W(s) = W \phi(s)`, `\lVert \phi(s) \rVert_2 \le B`, fixed scales
   `\gamma_i > 0`) with `R_\pi = B (\sum_i \gamma_i^{-2})^{1/2}` and
   `L_\pi = 2 B^2 / \min_i \gamma_i^2`,
3. **Boltzmann** (linear preference `\langle W, F(s, a) \rangle_{\mathrm{F}}`,
   `\lVert F(s, a) \rVert_* \le B`, temperature `\tau > 0`, finite positive carrier mass
   `0 < \nu_s(\mathcal{A}) < \infty`) with `R_\pi = 2 B / \tau` and `L_\pi = B^2 / \tau^2`, and
4. **Finite-action Softmax** (`K` linear logits `W \phi(s)`, `\lVert \phi(s) \rVert_2 \le B`,
   temperature `\tau > 0`) with `R_\pi = \sqrt{2} B / \tau` and `L_\pi = B^2 / (2 \tau^2)` —
uniformly satisfy both score regularity requirements (`SatisfiesScoreRegularity`) over the full
unconstrained matrix parameter space without restricting `W` to a compact set. -/
theorem four_policy_score_regularity_comparison
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace A] [Fintype α] [Nonempty α] [DecidableEq α]
    {A_gauss : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A_gauss)
    (hA_meas : MeasurableSet A_gauss) (hA_pos : 0 < volume A_gauss)
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) {B D : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B)
    (hD : ∀ x ∈ A_gauss, ∀ y ∈ A_gauss, ‖x - y‖ ≤ D)
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    (ν : S_state → Measure A) {τ B_boltz : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    [∀ s, IsFiniteMeasure (ν s)] (hν_pos : ∀ s, 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : ∀ s, Measurable (F s)) (hF_bdd : ∀ s a, (F s a).nuclearNorm ≤ B_boltz) :
    SatisfiesScoreRegularity (policyScore (truncGaussPolicyDensity A_gauss S φ)) A_gauss
      (truncGaussRadius B D S) (truncGaussLipschitzConst B D S) ∧
    SatisfiesScoreRegularity (policyScore (productCauchyDensity γ φ)) Set.univ
      (productCauchyRadius B γ) (productCauchyLipschitzConst B γ) ∧
    SatisfiesScoreRegularity (policyScore (boltzmannDensity ν τ F)) Set.univ
      (boltzmannRadius B_boltz τ) (boltzmannLipschitzConst B_boltz τ) ∧
    SatisfiesScoreRegularity (policyScore (softmaxProb τ φ)) (Set.univ : Set α)
      (softmaxRadius B τ) (softmaxLipschitzConst B τ) :=
  ⟨satisfiesScoreRegularity_truncGauss hA_bdd hA_meas hA_pos hS φ hφ hD,
    satisfiesScoreRegularity_productCauchy hγ hφ,
    satisfiesScoreRegularity_boltzmann ν hν_pos hτ hF_meas hF_bdd,
    satisfiesScoreRegularity_softmax hτ φ hφ⟩

end ComparisonAndSpecialization

end Papers.arxiv_2610_15690
