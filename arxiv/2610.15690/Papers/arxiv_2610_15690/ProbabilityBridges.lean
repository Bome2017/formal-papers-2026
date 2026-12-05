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

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.Distributions.MultivariateCauchy
public import PaperLib.Probability.Distributions.SelectionNormal.Moments
public import Papers.arxiv_2610_15690.TruncatedGaussian
public import Papers.arxiv_2610_15690.ProductCauchy
public import Papers.arxiv_2610_15690.Softmax
public import Papers.arxiv_2610_15690.BoltzmannLipschitz
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Canonical Probability, Measure, and Derivative Bridges

This module bridges the policy density, moment, variance, covariance, score-derivative, and
sharpness constructions of `arXiv:2610.15690v1` to Mathlib's canonical measure-theoretic and
differential-calculus APIs:

1. **Truncated Gaussian measure and moment bridges** (Section 2, Eqs. (3)–(4), (13), line 256,
   and scalar specialization): identification of `truncGaussMeasure` with
   `ProbabilityTheory.truncatedGaussianMeasure`, Bochner-integral representations of
   `truncGaussMean` and `truncGaussCov`, identification of directional variance and covariance
   entries with `ProbabilityTheory.variance` (`Var[·; ·]`) and `ProbabilityTheory.covariance`
   (`cov[·, ·; ·]`), `scalarTruncGaussVar_eq_variance`, and the scalar score identity
   `policyScore_scalar_truncGauss_eq_scalarTruncGaussMean` in terms of `scalarTruncGaussMean`.
2. **Product Cauchy normalization, measure, non-integrability, elliptical distinction, and
   `policyScore` derivative** (Section 3, Eq. (17), Proposition 2, line 302, and lines 370–375):
   `m`-dimensional density normalization `integral_productCauchyDensity_eq_one`, probability measure
   `productCauchyMeasure` (`isProbabilityMeasure_productCauchyMeasure`), non-integrability of the
   scalar Cauchy mean `not_integrable_id_cauchyMeasure` and of every coordinate projection under
   `productCauchyMeasure` (`not_integrable_coord_productCauchyMeasure`), non-factorization
   separation from the elliptical multivariate Cauchy density at `0`
   (`productCauchyDensity_fin_two_zero_ne_multivariateCauchyPDFReal`) and for arbitrary positive
   definite diagonal scale matrices (`not_exists_prod_eq_multivariateCauchyPDFReal_diagonal`,
   `multivariateCauchyPDFReal_diagonal_ne_productCauchyDensity`), and parameter-space Fréchet
   differentiability `hasFDerivAt_policyScore_productCauchy`.
3. **Boltzmann measure bridges, `policyScore` derivative, Lipschitz sharpness, and column/scalar
   specializations** (Section 4, Proposition 3, Eq. (29), and lines 493–508): integral
   expectation, `ProbabilityTheory.variance` and `ProbabilityTheory.covariance` identifications
   on `boltzmannMeasure`, Fréchet derivative of `policyScore (boltzmannDensity ν τ F)`,
   two-action scalar sharpness on `policyScore`, strict Lipschitz non-reducibility
   `not_hasScoreLipschitz_boltzmannSharpness_of_lt` for any `L < B^2 / τ^2`, and the column-vector
   (`κ = Fin 1`) and scalar (`ι = Fin 1, κ = Fin 1`) specializations.
4. **Softmax `Finset.softmax` bridge, scaled-logit Jacobian, `policyScore` derivative, and
   binary-logit regularity** (Section 5, Proposition 4, and lines 555–604): identification of
   `softmaxProb` with `Finset.univ.softmax`, Fréchet derivative of the probability vector with
   respect to scaled logits (`hasFDerivAt_softmaxProbVec_logits`), parameter-space Fréchet
   derivative `hasFDerivAt_policyScore_softmax`, uniform binary realization at `W = 0`, and
   `binaryLogitPolicy_score_regularity` directly on `euclideanGrad (Real.log ∘ binaryLogitPolicy)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Metric
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace
  ENNReal Topology

namespace Papers.arxiv_2610_15690

/-! ### 1. Truncated Gaussian Measure, Expectation, Variance, and Covariance Bridges -/

section TruncatedGaussianBridges

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integral_truncGaussMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Set (EuclideanSpace ℝ ι)} (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → E) :
    ∫ x, g x ∂(truncGaussMeasure A S μ) = ∫ x, truncGaussDensity A S μ x • g x := by
  rw [truncGaussMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_truncGaussDensity hA_meas S μ).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (truncGaussDensity_nonneg A S μ x)]

/-- Bridge between `truncGaussMeasure` and Mathlib/PaperLib's
`ProbabilityTheory.truncatedGaussianMeasure`. -/
theorem truncGaussMeasure_eq_truncatedGaussianMeasure
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef) (μ : EuclideanSpace ℝ ι) :
    truncGaussMeasure A S μ = ProbabilityTheory.truncatedGaussianMeasure μ S A := by
  rw [truncGaussMeasure_eq_cond_multivariateGaussian hA_bdd hA_meas hA_pos hS μ,
    ProbabilityTheory.truncatedGaussianMeasure_def]

/-- Bochner-integral representation of `truncGaussMean` with respect to `truncGaussMeasure`. -/
theorem truncGaussMean_eq_integral_truncGaussMeasure
    {A : Set (EuclideanSpace ℝ ι)} (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    truncGaussMean A S μ = ∫ x, x ∂(truncGaussMeasure A S μ) := by
  rw [truncGaussMean_def, integral_truncGaussMeasure_eq hA_meas S μ (fun x ↦ x)]

/-- Bochner-integral representation of `truncGaussCov` entries with respect to
`truncGaussMeasure`. -/
theorem truncGaussCov_eq_integral_truncGaussMeasure
    {A : Set (EuclideanSpace ℝ ι)} (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) (i j : ι) :
    truncGaussCov A S μ i j =
      ∫ x, (x - truncGaussMean A S μ) i * (x - truncGaussMean A S μ) j
        ∂(truncGaussMeasure A S μ) := by
  rw [truncGaussCov_apply,
    integral_truncGaussMeasure_eq hA_meas S μ
      (fun x ↦ (x - truncGaussMean A S μ) i * (x - truncGaussMean A S μ) j)]
  simp_rw [smul_eq_mul]

/-- Directional quadratic form `⟪v, C(μ) v⟫` equals `ProbabilityTheory.variance` of
`x ↦ ⟪v, x⟫` under `truncGaussMeasure A S μ`. -/
theorem inner_truncGaussCov_self_eq_variance
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ v : EuclideanSpace ℝ ι) :
    ⟪v, (truncGaussCov A S μ).toEuclideanLin v⟫_ℝ =
      Var[fun x ↦ ⟪v, x⟫_ℝ; truncGaussMeasure A S μ] := by
  rw [inner_truncGaussCov_self hA_bdd hA_meas S μ v,
    ProbabilityTheory.variance_eq_integral (by fun_prop)]
  have hmean : ∫ x, ⟪v, x⟫_ℝ ∂(truncGaussMeasure A S μ) = ⟪v, truncGaussMean A S μ⟫_ℝ := by
    rw [integral_truncGaussMeasure_eq hA_meas S μ (fun x ↦ ⟪v, x⟫_ℝ)]
    simp_rw [smul_eq_mul]
    exact (inner_truncGaussMean hA_bdd hA_meas S μ v).symm
  rw [hmean,
    integral_truncGaussMeasure_eq hA_meas S μ
      (fun x ↦ (⟪v, x⟫_ℝ - ⟪v, truncGaussMean A S μ⟫_ℝ) ^ 2)]
  rfl

/-- Covariance matrix entries `truncGaussCov A S μ i j` equal `ProbabilityTheory.covariance` of
the coordinate projections under `truncGaussMeasure A S μ`. -/
theorem truncGaussCov_eq_covariance
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (S : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) (i j : ι) :
    truncGaussCov A S μ i j =
      cov[fun x ↦ x i, fun x ↦ x j; truncGaussMeasure A S μ] := by
  rw [truncGaussCov_eq_integral_truncGaussMeasure hA_meas S μ i j, ProbabilityTheory.covariance]
  have hcoord (k : ι) : ∫ x, x k ∂(truncGaussMeasure A S μ) = truncGaussMean A S μ k := by
    rw [integral_truncGaussMeasure_eq hA_meas S μ (fun x ↦ x k)]
    simp_rw [smul_eq_mul]
    exact (truncGaussMean_apply hA_bdd hA_meas S μ k).symm
  rw [hcoord i, hcoord j]
  rfl

/-- Scalar interval variance `scalarTruncGaussVar ℓ u σ μ` equals `ProbabilityTheory.variance` of
the `0`-th coordinate under `truncGaussMeasure`. -/
theorem scalarTruncGaussVar_eq_variance (ℓ u σ μ : ℝ) :
    scalarTruncGaussVar ℓ u σ μ =
      Var[fun x ↦ x 0; truncGaussMeasure (scalarIntervalSupport ℓ u) (scalarVarMatrix σ)
        (EuclideanSpace.single 0 μ)] := by
  rw [scalarTruncGaussVar_def,
    truncGaussCov_eq_covariance (isBounded_scalarIntervalSupport ℓ u)
      (measurableSet_scalarIntervalSupport ℓ u) (scalarVarMatrix σ)
      (EuclideanSpace.single 0 μ) 0 0,
    ProbabilityTheory.covariance_self (by fun_prop)]

/-- **Scalar truncated Gaussian policy score identity** (Section 2, line 256):
for `ℓ < u`, `σ ≠ 0`, and `a ∈ [ℓ, u]`,
`rowVec (policyScore ... W s a) = ((a 0 - scalarTruncGaussMean ℓ u σ ⟪rowVec W, φ s⟫_ℝ) / σ ^ 2)`
`• φ s`. -/
theorem policyScore_scalar_truncGauss_eq_scalarTruncGaussMean {S_state κ : Type*}
    [Fintype κ] [DecidableEq κ] {ℓ u σ : ℝ} (hℓu : ℓ < u) (hσ : σ ≠ 0)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix (Fin 1) κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ (Fin 1)} (ha : a ∈ scalarIntervalSupport ℓ u) :
    rowVec (policyScore
        (truncGaussPolicyDensity (scalarIntervalSupport ℓ u) (scalarVarMatrix σ) φ) W s a) =
      ((a 0 - scalarTruncGaussMean ℓ u σ ⟪rowVec W, φ s⟫_ℝ) / σ ^ 2) • φ s := by
  have hμ : truncGaussLinearMean φ W s = EuclideanSpace.single 0 ⟪rowVec W, φ s⟫_ℝ := by
    ext i
    rw [Fin.eq_zero i, truncGaussLinearMean_scalar_zero]
    simp
  rw [rowVec_policyScore_scalar_truncGauss hℓu hσ φ W s ha, hμ, scalarTruncGaussMean_def]

end TruncatedGaussianBridges

/-! ### 2. Product Cauchy `m`-Dimensional Normalization and `policyScore` Derivative -/

section ProductCauchyBridges

variable {S_state ι κ : Type*}

/-- For positive coordinate scales `∀ i, 0 < γ i`, the `m`-dimensional product Cauchy policy
density integrates to `1` over `EuclideanSpace ℝ ι`. -/
theorem integral_productCauchyDensity_eq_one [Fintype ι] [Fintype κ] [DecidableEq κ]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) :
    (∫ a : EuclideanSpace ℝ ι, productCauchyDensity γ φ W s a) = 1 := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp ι
  rw [← hmp.integral_comp' (g := productCauchyDensity γ φ W s)]
  have hfn : (fun x : ι → ℝ ↦ productCauchyDensity γ φ W s (MeasurableEquiv.toLp 2 (ι → ℝ) x)) =
      fun x : ι → ℝ ↦ ∏ i : ι, cauchyFactor (γ i) (W.toEuclideanLin (φ s) i) (x i) := by
    ext x; rfl
  rw [hfn, volume_pi, MeasureTheory.integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_one fun i _ ↦ integral_cauchyFactor_eq_one (hγ i) (W.toEuclideanLin (φ s) i)

/-- The `m`-dimensional independent product Cauchy policy probability measure
`volume.withDensity (fun a ↦ ENNReal.ofReal (productCauchyDensity γ φ W s a))`. -/
noncomputable def productCauchyMeasure [Fintype ι] [Fintype κ] [DecidableEq κ]
    (γ : ι → ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) : Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity (fun a ↦ ENNReal.ofReal (productCauchyDensity γ φ W s a))

/-- Definitional expansion of `productCauchyMeasure`. -/
theorem productCauchyMeasure_def [Fintype ι] [Fintype κ] [DecidableEq κ]
    (γ : ι → ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) :
    productCauchyMeasure γ φ W s =
      volume.withDensity (fun a ↦ ENNReal.ofReal (productCauchyDensity γ φ W s a)) := by rfl

private lemma integrable_productCauchyDensity [Fintype ι] [Fintype κ] [DecidableEq κ]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) :
    Integrable (productCauchyDensity γ φ W s) volume := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp ι
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
  have hfn : (productCauchyDensity γ φ W s ∘ MeasurableEquiv.toLp 2 (ι → ℝ)) =
      fun x : ι → ℝ ↦ ∏ i : ι, cauchyFactor (γ i) (W.toEuclideanLin (φ s) i) (x i) := by
    ext x; rfl
  rw [hfn, volume_pi]
  refine MeasureTheory.Integrable.fintype_prod fun i ↦ ?_
  have heq : cauchyFactor (γ i) (W.toEuclideanLin (φ s) i) =
      ProbabilityTheory.cauchyPDFReal (W.toEuclideanLin (φ s) i) ⟨γ i, (hγ i).le⟩ :=
    funext fun a_i ↦ cauchyFactor_eq_cauchyPDFReal (hγ i) _ a_i
  rw [heq]
  exact ProbabilityTheory.integrable_cauchyPDFReal _

/-- For positive coordinate scales `∀ i, 0 < γ i`, `productCauchyMeasure γ φ W s` is a probability
measure on `EuclideanSpace ℝ ι`. -/
theorem isProbabilityMeasure_productCauchyMeasure [Fintype ι] [Fintype κ] [DecidableEq κ]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) :
    IsProbabilityMeasure (productCauchyMeasure γ φ W s) := by
  refine ⟨?_⟩
  rw [productCauchyMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_productCauchyDensity hγ φ W s)
      (Filter.Eventually.of_forall (productCauchyDensity_nonneg hγ φ W s)),
    integral_productCauchyDensity_eq_one hγ φ W s, ENNReal.ofReal_one]

/-- **Non-existence of a finite mean for a Cauchy variable** (Section 3, line 302):
for `0 < γ`, the identity function `x ↦ x` is not integrable with respect to
`cauchyMeasure μ ⟨γ, hγ.le⟩`. -/
theorem not_integrable_id_cauchyMeasure {γ : ℝ} (hγ : 0 < γ) (μ : ℝ) :
    ¬ Integrable (fun x : ℝ ↦ x) (cauchyMeasure μ ⟨γ, hγ.le⟩) := by
  intro hint
  let γ' : NNReal := ⟨γ, hγ.le⟩
  have hγ' : γ' ≠ 0 := fun h ↦ hγ.ne' (congrArg NNReal.toReal h)
  have hγ_coe : (γ' : ℝ) = γ := rfl
  have _ : IsProbabilityMeasure (cauchyMeasure μ ⟨γ, hγ.le⟩) :=
    ProbabilityTheory.instIsProbabilityMeasure_cauchyMeasure μ ⟨γ, hγ.le⟩
  have hsub : Integrable (fun x : ℝ ↦ x - μ) (cauchyMeasure μ γ') :=
    hint.sub (integrable_const μ)
  rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero μ hγ',
    integrable_withDensity_iff (ProbabilityTheory.measurable_cauchyPDF μ γ')
      (Filter.Eventually.of_forall fun x ↦ by
        rw [ProbabilityTheory.cauchyPDF_def]
        exact ENNReal.ofReal_lt_top)] at hsub
  have hshift : Integrable (fun y : ℝ ↦
      (μ + y - μ) * (ProbabilityTheory.cauchyPDF μ γ' (μ + y)).toReal) volume :=
    (measurePreserving_add_left volume μ).integrable_comp_of_integrable hsub
  have hinv : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Set.Ioi γ) volume := by
    have hc : 0 < 2 * Real.pi / γ := by positivity
    refine Integrable.mono' (hshift.const_mul (2 * Real.pi / γ)).integrableOn
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : γ < y)
    have hy0 : 0 < y := hγ.trans hy
    have hpdf_nn : 0 ≤ ProbabilityTheory.cauchyPDFReal μ γ' (μ + y) := by
      rw [ProbabilityTheory.cauchyPDFReal_def]
      positivity
    have hsimp : μ + y - μ = y := by ring
    rw [ProbabilityTheory.cauchyPDF_def, ENNReal.toReal_ofReal hpdf_nn,
      ProbabilityTheory.cauchyPDFReal_def, hsimp, hγ_coe,
      Real.norm_of_nonneg (inv_pos.mpr hy0).le]
    have hden_pos : 0 < y ^ 2 + γ ^ 2 := by positivity
    have hden_le : y ^ 2 + γ ^ 2 ≤ 2 * y ^ 2 := by nlinarith
    have hinv_le : (2 * y ^ 2)⁻¹ ≤ (y ^ 2 + γ ^ 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) hden_pos).mpr hden_le
    calc
      y⁻¹ = (2 * Real.pi / γ) * (y * (Real.pi⁻¹ * γ * (2 * y ^ 2)⁻¹)) := by
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hγ.ne', hy0.ne', hpi_ne]
      _ ≤ (2 * Real.pi / γ) * (y * (Real.pi⁻¹ * γ * (y ^ 2 + γ ^ 2)⁻¹)) := by
        gcongr
  exact not_integrableOn_Ioi_inv hinv

/-- **Non-integrability of every coordinate under `productCauchyMeasure`** (Section 3, line 302):
for positive scales `∀ j, 0 < γ j`, each coordinate projection `a ↦ a i` fails to be integrable
under `productCauchyMeasure γ φ W s`. -/
theorem not_integrable_coord_productCauchyMeasure [Fintype ι] [Fintype κ] [DecidableEq κ]
    {γ : ι → ℝ} (hγ : ∀ j, 0 < γ j) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (i : ι) :
    ¬ Integrable (fun a : EuclideanSpace ℝ ι ↦ a i) (productCauchyMeasure γ φ W s) := by
  let γ' : ι → NNReal := fun j ↦ ⟨γ j, (hγ j).le⟩
  let μ : ι → Measure ℝ := fun j ↦ cauchyMeasure (W.toEuclideanLin (φ s) j) (γ' j)
  have hγ_ne (j : ι) : γ' j ≠ 0 := fun h ↦ (hγ j).ne' (congrArg NNReal.toReal h)
  have hprob (j : ι) : IsProbabilityMeasure (μ j) :=
    ProbabilityTheory.instIsProbabilityMeasure_cauchyMeasure _ (γ' j)
  have hμ_eq : μ = fun j ↦ volume.withDensity
      (ProbabilityTheory.cauchyPDF (W.toEuclideanLin (φ s) j) (γ' j)) :=
    funext fun j ↦ ProbabilityTheory.cauchyMeasure_of_scale_ne_zero _ (hγ_ne j)
  have hsf (j : ι) : SigmaFinite ((volume : Measure ℝ).withDensity
      (ProbabilityTheory.cauchyPDF (W.toEuclideanLin (φ s) j) (γ' j))) := by
    rw [← ProbabilityTheory.cauchyMeasure_of_scale_ne_zero _ (hγ_ne j)]
    have _ := hprob j
    infer_instance
  let e : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι := MeasurableEquiv.toLp 2 (ι → ℝ)
  have hpi : Measure.pi μ = (volume : Measure (ι → ℝ)).withDensity (fun x ↦
      ENNReal.ofReal (productCauchyDensity γ φ W s (e x))) := by
    rw [hμ_eq, @TauCeti.pi_withDensity _ _ _ _ (fun _ : ι ↦ (volume : Measure ℝ)) _
      (fun j ↦ ProbabilityTheory.cauchyPDF (W.toEuclideanLin (φ s) j) (γ' j))
      (fun j ↦ ProbabilityTheory.measurable_cauchyPDF _ _) hsf, ← volume_pi]
    congr 1
    ext x
    rw [productCauchyDensity_def,
      ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ cauchyFactor_nonneg (hγ j) _ _)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ProbabilityTheory.cauchyPDF_def, cauchyFactor_eq_cauchyPDFReal (hγ j)]
    rfl
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp ι
  have hmap : (Measure.pi μ).map e = productCauchyMeasure γ φ W s := by
    rw [hpi, e.map_withDensity, hmp.map_eq, productCauchyMeasure_def]
    simp
  intro hint
  have he_mp : MeasurePreserving e (Measure.pi μ) (productCauchyMeasure γ φ W s) :=
    ⟨e.measurable, hmap⟩
  have hcoord : Integrable (Function.eval i) (Measure.pi μ) :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hint
  have _ := hprob
  have hid : Integrable (fun x : ℝ ↦ x) (μ i) :=
    ((measurePreserving_eval μ i).integrable_comp
      measurable_id.aestronglyMeasurable).mp hcoord
  exact not_integrable_id_cauchyMeasure (hγ i) (W.toEuclideanLin (φ s) i) hid

/-- **Non-factorization of the elliptical multivariate Cauchy density** (Section 3, lines 370–375):
for `m = 2`, even with diagonal (identity) shape matrix `1 : Matrix (Fin 2) (Fin 2) ℝ` and location
`0`, the independent product Cauchy density at `0` equals `(π^2)⁻¹`, whereas the elliptical
multivariate Cauchy density `ProbabilityTheory.multivariateCauchyPDFReal 0 1 0` equals `(2 π)⁻¹`;
hence the two densities are distinct. -/
theorem productCauchyDensity_fin_two_zero_ne_multivariateCauchyPDFReal
    [Fintype κ] [DecidableEq κ] (φ : S_state → EuclideanSpace ℝ κ) (s : S_state) :
    productCauchyDensity (fun _ : Fin 2 ↦ (1 : ℝ)) φ (0 : Matrix (Fin 2) κ ℝ) s 0 ≠
      ProbabilityTheory.multivariateCauchyPDFReal
        (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  have hprod :
      productCauchyDensity (fun _ : Fin 2 ↦ (1 : ℝ)) φ (0 : Matrix (Fin 2) κ ℝ) s 0 =
        (Real.pi ^ 2)⁻¹ := by
    rw [productCauchyDensity_def, Fin.prod_univ_two]
    simp [cauchyFactor_def, sq]
  have hellip :
      ProbabilityTheory.multivariateCauchyPDFReal
        (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
        (2 * Real.pi)⁻¹ := by
    rw [ProbabilityTheory.multivariateCauchyPDFReal_of_posDef 0 Matrix.PosDef.one 0]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.det_one, Real.sqrt_one, sub_self,
      map_zero, inner_zero_left, add_zero, Real.one_rpow, mul_one]
    have hgamma : Real.Gamma (((2 : ℝ) + 1) / 2) = Real.sqrt Real.pi / 2 := by
      have h32 : (((2 : ℝ) + 1) / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hpi_pow : Real.pi ^ (((2 : ℝ) + 1) / 2) = Real.pi * Real.sqrt Real.pi := by
      have h32 : (((2 : ℝ) + 1) / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
      rw [h32, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hgamma, hpi_pow]
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hsqrt_ne, hpi_ne]
  rw [hprod, hellip]
  intro h
  have hinv := inv_inj.mp h
  have hpi_gt : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [Real.pi_pos]

/-- **Non-factorization of diagonal 2D elliptical multivariate Cauchy densities** (Section 3,
lines 370–375): for any location `μ` and any positive diagonal entries `d : Fin 2 → ℝ`,
`multivariateCauchyPDFReal μ (Matrix.diagonal d)` never factors as a coordinate product
`x ↦ ∏ i, f i (x i)`. -/
theorem not_exists_prod_eq_multivariateCauchyPDFReal_diagonal
    (μ : EuclideanSpace ℝ (Fin 2)) {d : Fin 2 → ℝ} (hd : ∀ i, 0 < d i) (f : Fin 2 → ℝ → ℝ) :
    ProbabilityTheory.multivariateCauchyPDFReal μ (Matrix.diagonal d) ≠
      fun x ↦ ∏ i : Fin 2, f i (x i) := by
  intro h
  let P := ProbabilityTheory.multivariateCauchyPDFReal μ (Matrix.diagonal d)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let a₀₀ : EuclideanSpace ℝ (Fin 2) := μ
  let a₁₀ : EuclideanSpace ℝ (Fin 2) := μ + e₀
  let a₀₁ : EuclideanSpace ℝ (Fin 2) := μ + e₁
  let a₁₁ : EuclideanSpace ℝ (Fin 2) := μ + e₀ + e₁
  have hfact : P a₀₀ * P a₁₁ = P a₁₀ * P a₀₁ := by
    have h00 := congrFun h a₀₀
    have h10 := congrFun h a₁₀
    have h01 := congrFun h a₀₁
    have h11 := congrFun h a₁₁
    dsimp only [P]
    rw [h00, h10, h01, h11, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
      Fin.prod_univ_two]
    have ha00_0 : a₀₀ 0 = μ 0 := rfl
    have ha00_1 : a₀₀ 1 = μ 1 := rfl
    have ha10_0 : a₁₀ 0 = μ 0 + 1 := by simp [a₁₀, e₀]
    have ha10_1 : a₁₀ 1 = μ 1 := by simp [a₁₀, e₀]
    have ha01_0 : a₀₁ 0 = μ 0 := by simp [a₀₁, e₁]
    have ha01_1 : a₀₁ 1 = μ 1 + 1 := by simp [a₀₁, e₁]
    have ha11_0 : a₁₁ 0 = μ 0 + 1 := by simp [a₁₁, e₀, e₁]
    have ha11_1 : a₁₁ 1 = μ 1 + 1 := by simp [a₁₁, e₀, e₁]
    rw [ha00_0, ha00_1, ha10_0, ha10_1, ha01_0, ha01_1, ha11_0, ha11_1]
    ring
  have hD : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
  let C : ℝ := Real.Gamma (((2 : ℝ) + 1) / 2) /
      (Real.pi ^ (((2 : ℝ) + 1) / 2) * √(Matrix.diagonal d).det)
  let exp : ℝ := -(((2 : ℝ) + 1) / 2)
  have hC_pos : 0 < C := by
    have hdet : 0 < (Matrix.diagonal d).det := hD.det_pos
    have hgamma : 0 < Real.Gamma (((2 : ℝ) + 1) / 2) := by positivity
    positivity
  have hinv_diag : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(hd i).ne']
    · simp [hij]
  have hquad (v : EuclideanSpace ℝ (Fin 2)) :
      ⟪v, (Matrix.diagonal d)⁻¹.toEuclideanLin v⟫_ℝ =
        (d 0)⁻¹ * v 0 ^ 2 + (d 1)⁻¹ * v 1 ^ 2 := by
    rw [hinv_diag]
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hP_eval (x : EuclideanSpace ℝ (Fin 2)) :
      P x = C * (1 + ((d 0)⁻¹ * (x - μ) 0 ^ 2 + (d 1)⁻¹ * (x - μ) 1 ^ 2)) ^ exp := by
    dsimp only [P]
    rw [ProbabilityTheory.multivariateCauchyPDFReal_of_posDef μ hD x, Fintype.card_fin,
      Nat.cast_ofNat, hquad (x - μ)]
  have hP00 : P a₀₀ = C := by
    rw [hP_eval a₀₀]
    simp [a₀₀, Real.one_rpow]
  have hP10 : P a₁₀ = C * (1 + (d 0)⁻¹) ^ exp := by
    rw [hP_eval a₁₀]
    have hsub : a₁₀ - μ = e₀ := add_sub_cancel_left μ e₀
    rw [hsub]
    simp [e₀]
  have hP01 : P a₀₁ = C * (1 + (d 1)⁻¹) ^ exp := by
    rw [hP_eval a₀₁]
    have hsub : a₀₁ - μ = e₁ := add_sub_cancel_left μ e₁
    rw [hsub]
    simp [e₁]
  have hP11 : P a₁₁ = C * (1 + (d 0)⁻¹ + (d 1)⁻¹) ^ exp := by
    rw [hP_eval a₁₁]
    have hsub : a₁₁ - μ = e₀ + e₁ := by dsimp [a₁₁]; abel
    rw [hsub]
    simp [e₀, e₁, add_assoc]
  have h0_nn : 0 ≤ 1 + (d 0)⁻¹ := by positivity [hd 0]
  have h1_nn : 0 ≤ 1 + (d 1)⁻¹ := by positivity [hd 1]
  have hbase_pos : 0 < 1 + (d 0)⁻¹ + (d 1)⁻¹ := by positivity [hd 0, hd 1]
  have hbase_lt : 1 + (d 0)⁻¹ + (d 1)⁻¹ < (1 + (d 0)⁻¹) * (1 + (d 1)⁻¹) := by
    have hprod_pos : 0 < (d 0)⁻¹ * (d 1)⁻¹ := by positivity [hd 0, hd 1]
    linarith
  have hexp_neg : exp < 0 := by norm_num [exp]
  have hrpow_lt :
      ((1 + (d 0)⁻¹) * (1 + (d 1)⁻¹)) ^ exp < (1 + (d 0)⁻¹ + (d 1)⁻¹) ^ exp :=
    Real.rpow_lt_rpow_of_neg hbase_pos hbase_lt hexp_neg
  have hstrict : P a₁₀ * P a₀₁ < P a₀₀ * P a₁₁ := by
    rw [hP10, hP01, hP00, hP11]
    calc
      C * (1 + (d 0)⁻¹) ^ exp * (C * (1 + (d 1)⁻¹) ^ exp) =
          C ^ 2 * ((1 + (d 0)⁻¹) * (1 + (d 1)⁻¹)) ^ exp := by
        rw [Real.mul_rpow h0_nn h1_nn]; ring
      _ < C ^ 2 * (1 + (d 0)⁻¹ + (d 1)⁻¹) ^ exp := by
        gcongr
      _ = C * (C * (1 + (d 0)⁻¹ + (d 1)⁻¹) ^ exp) := by ring
  linarith

/-- **Separation between diagonal 2D elliptical multivariate Cauchy densities and
`productCauchyDensity`** (Section 3, lines 370–375): for any location `μ` and positive diagonal
entries `d : Fin 2 → ℝ`, `multivariateCauchyPDFReal μ (Matrix.diagonal d)` is distinct from
`productCauchyDensity γ φ W s`. -/
theorem multivariateCauchyPDFReal_diagonal_ne_productCauchyDensity [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ (Fin 2)) {d : Fin 2 → ℝ} (hd : ∀ i, 0 < d i)
    (γ : Fin 2 → ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix (Fin 2) κ ℝ) (s : S_state) :
    ProbabilityTheory.multivariateCauchyPDFReal μ (Matrix.diagonal d) ≠
      productCauchyDensity γ φ W s :=
  not_exists_prod_eq_multivariateCauchyPDFReal_diagonal μ hd
    (fun i x_i ↦ cauchyFactor (γ i) (W.toEuclideanLin (φ s) i) x_i)

/-- Parameter-space Fréchet derivative of `W' ↦ policyScore (productCauchyDensity γ φ) W' s a`. -/
theorem hasFDerivAt_policyScore_productCauchy [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ)
    (s : S_state) (a : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun W' ↦ policyScore (productCauchyDensity γ φ) W' s a)
      (productCauchyScoreFDerivCLM γ φ W s a) W := by
  have heq : (fun W' ↦ policyScore (productCauchyDensity γ φ) W' s a) =
      fun W' ↦ productCauchyScoreFormula γ φ W' s a :=
    funext fun W' ↦ policyScore_productCauchyDensity hγ φ W' s a
  rw [heq]
  exact hasFDerivAt_productCauchyScoreFormula hγ φ W s a

end ProductCauchyBridges

/-! ### 3. Boltzmann Measure Bridges, `policyScore` Derivative, Sharpness, and Specializations -/

section BoltzmannBridges

variable {S_state A ι κ : Type*}

private lemma integral_boltzmannMeasure_eq [MeasurableSpace A] [Fintype ι] [Fintype κ]
    (ν : S_state → Measure A) (τ : ℝ) {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) (hF_meas : Measurable (F s)) (g : A → ℝ) :
    ∫ a, g a ∂(boltzmannMeasure ν τ F W s) =
      ∫ a, boltzmannDensity ν τ F W s a * g a ∂(ν s) := by
  rw [boltzmannMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_boltzmannDensity ν τ F W s hF_meas).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (boltzmannDensity_nonneg ν τ F W s a), smul_eq_mul]

/-- Entrywise identification of `boltzmannExpectFeature` with the Bochner integral against
`boltzmannMeasure`. -/
theorem boltzmannExpectFeature_eq_integral_boltzmannMeasure [MeasurableSpace A]
    [Fintype ι] [Fintype κ] (ν : S_state → Measure A) (τ : ℝ)
    {F : S_state → A → Matrix ι κ ℝ} (W : Matrix ι κ ℝ) (s : S_state)
    (hF_meas : Measurable (F s)) (i : ι) (j : κ) :
    boltzmannExpectFeature ν τ F W s i j =
      ∫ a, F s a i j ∂(boltzmannMeasure ν τ F W s) := by
  rw [boltzmannExpectFeature_apply, integral_boltzmannMeasure_eq ν τ W s hF_meas]

/-- Identification of the Boltzmann scalar feature variance integral with
`ProbabilityTheory.variance` on `boltzmannMeasure`. -/
theorem boltzmann_scalar_variance_eq_variance [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W U : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    ∫ a, boltzmannDensity ν τ F W s a *
        (frobeniusInner U (F s a - boltzmannExpectFeature ν τ F W s)) ^ 2 ∂(ν s) =
      Var[fun a ↦ frobeniusInner U (F s a); boltzmannMeasure ν τ F W s] := by
  rw [ProbabilityTheory.variance_eq_integral
    (measurable_frobeniusInner_feature U hF_meas).aemeasurable]
  have hmean :
      ∫ a, frobeniusInner U (F s a) ∂(boltzmannMeasure ν τ F W s) =
        frobeniusInner U (boltzmannExpectFeature ν τ F W s) := by
    rw [integral_boltzmannMeasure_eq ν τ W s hF_meas,
      ← frobeniusInner_boltzmannExpectFeature ν W U s hτ hF_meas hF_bdd]
  rw [hmean,
    integral_boltzmannMeasure_eq ν τ W s hF_meas
      (fun a ↦ (frobeniusInner U (F s a) -
        frobeniusInner U (boltzmannExpectFeature ν τ F W s)) ^ 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [frobeniusInner_sub_right]

/-- Dual covariance pairing identity (Eq. 29) expressed directly via
`ProbabilityTheory.covariance` on `boltzmannMeasure`. -/
theorem frobeniusInner_fderiv_boltzmannScoreFormula_eq_covariance [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W V U : Matrix ι κ ℝ) (s : S_state) [IsFiniteMeasure (ν s)]
    (hτ : 0 < τ) (hF_meas : Measurable (F s)) (hF_bdd : ∀ a, (F s a).nuclearNorm ≤ B) :
    frobeniusInner V (-(τ ^ 2)⁻¹ • boltzmannFeatureCovDir ν τ F W s U) =
      -(τ ^ 2)⁻¹ *
        cov[fun a ↦ frobeniusInner V (F s a), fun a ↦ frobeniusInner U (F s a);
          boltzmannMeasure ν τ F W s] := by
  rw [frobeniusInner_fderiv_boltzmannScoreFormula ν W V U s hτ hF_meas hF_bdd,
    ProbabilityTheory.covariance]
  have hmean (M : Matrix ι κ ℝ) :
      ∫ a, frobeniusInner M (F s a) ∂(boltzmannMeasure ν τ F W s) =
        frobeniusInner M (boltzmannExpectFeature ν τ F W s) := by
    rw [integral_boltzmannMeasure_eq ν τ W s hF_meas,
      ← frobeniusInner_boltzmannExpectFeature ν W M s hτ hF_meas hF_bdd]
  rw [hmean V, hmean U,
    integral_boltzmannMeasure_eq ν τ W s hF_meas
      (fun a ↦ (frobeniusInner V (F s a) - frobeniusInner V (boltzmannExpectFeature ν τ F W s)) *
        (frobeniusInner U (F s a) - frobeniusInner U (boltzmannExpectFeature ν τ F W s)))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [frobeniusInner_sub_right, frobeniusInner_sub_right]

/-- Parameter-space Fréchet derivative of `W' ↦ policyScore (boltzmannDensity ν τ F) W' s a`. -/
theorem hasFDerivAt_policyScore_boltzmann [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W : Matrix ι κ ℝ) (s : S_state) (a : A) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) :
    HasFDerivAt (fun W' ↦ policyScore (boltzmannDensity ν τ F) W' s a)
      (-(τ ^ 2)⁻¹ • boltzmannFeatureCovCLM ν W s hτ hF_meas hF_bdd) W := by
  have heq : (fun W' ↦ policyScore (boltzmannDensity ν τ F) W' s a) =
      fun W' ↦ boltzmannScoreFormula ν τ F W' s a :=
    funext fun W' ↦ policyScore_boltzmannDensity ν W' s a hν_pos hτ hF_meas hF_bdd
  rw [heq]
  exact hasFDerivAt_boltzmannScoreFormula ν W s a hν_pos hτ hF_meas hF_bdd

/-- Directional Fréchet derivative of `W' ↦ policyScore (boltzmannDensity ν τ F) W' s a` in
direction `U`. -/
theorem fderiv_policyScore_boltzmann_apply [MeasurableSpace A]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι κ ℝ}
    (W U : Matrix ι κ ℝ) (s : S_state) (a : A) [IsFiniteMeasure (ν s)]
    (hν_pos : 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : Measurable (F s)) (hF_bdd : ∀ x, (F s x).nuclearNorm ≤ B) :
    fderiv ℝ (fun W' ↦ policyScore (boltzmannDensity ν τ F) W' s a) W U =
      -(τ ^ 2)⁻¹ • boltzmannFeatureCovDir ν τ F W s U := by
  rw [(hasFDerivAt_policyScore_boltzmann ν W s a hν_pos hτ hF_meas hF_bdd).fderiv,
    smul_apply, boltzmannFeatureCovCLM_apply]

/-- Two-action scalar sharpness of the `policyScore` derivative at `W = 0`:
the `(0, 0)` entry in unit direction `1` equals `-(B ^ 2 / τ ^ 2)`. -/
theorem fderiv_policyScore_boltzmannSharpness_apply {B τ : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ)
    (s : S_state) (a : Fin 2) :
    fderiv ℝ (fun W' ↦ policyScore
      (boltzmannDensity (fun _ : S_state ↦ (Measure.count : Measure (Fin 2))) τ
        (boltzmannSharpnessFeature B)) W' s a) 0 (Matrix.of fun _ _ ↦ 1) 0 0 =
      -(B ^ 2 / τ ^ 2) := by
  have heq :
      (fun W' ↦ policyScore
        (boltzmannDensity (fun _ : S_state ↦ (Measure.count : Measure (Fin 2))) τ
          (boltzmannSharpnessFeature B)) W' s a) =
        fun W' ↦ boltzmannScoreFormula
          (fun _ : S_state ↦ (Measure.count : Measure (Fin 2)))
          τ (boltzmannSharpnessFeature B) W' s a :=
    funext fun W' ↦ policyScore_boltzmannDensity
      (fun _ : S_state ↦ (Measure.count : Measure (Fin 2))) W' s a
      measureReal_count_fin_two_univ_pos hτ
      (measurable_boltzmannSharpnessFeature B s) (boltzmannSharpness_nuclearNorm_le hB s)
  rw [heq]
  exact fderiv_boltzmannScoreFormula_sharpness_apply hB hτ s a

/-- Exact nuclear-norm sharpness of `fderiv` on `policyScore` at `W = 0`:
`‖D_W S_0(s, a)[1]‖_* = boltzmannLipschitzConst B τ`. -/
theorem nuclearNorm_fderiv_policyScore_boltzmannSharpness {B τ : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ)
    (s : S_state) (a : Fin 2) :
    (fderiv ℝ (fun W' ↦ policyScore
      (boltzmannDensity (fun _ : S_state ↦ (Measure.count : Measure (Fin 2))) τ
        (boltzmannSharpnessFeature B)) W' s a) 0 (Matrix.of fun _ _ ↦ 1)).nuclearNorm =
      boltzmannLipschitzConst B τ := by
  rw [nuclearNorm_fin_one_eq_abs, fderiv_policyScore_boltzmannSharpness_apply hB hτ s a,
    abs_neg, boltzmannLipschitzConst_def,
    abs_of_nonneg (div_nonneg (sq_nonneg B) (sq_nonneg τ))]

/-- **Sharpness of the Boltzmann Lipschitz constant `B^2 / τ^2`**: for any `0 < B`, `0 < τ`, and
any `L < boltzmannLipschitzConst B τ`, the two-action scalar Boltzmann policy fails
`HasScoreLipschitz` with constant `L` over `Set.univ`. -/
theorem not_hasScoreLipschitz_boltzmannSharpness_of_lt [Nonempty S_state]
    {B τ L : ℝ} (hB : 0 < B) (hτ : 0 < τ) (hL : L < boltzmannLipschitzConst B τ) :
    ¬ HasScoreLipschitz
      (policyScore (boltzmannDensity (fun _ : S_state ↦ (Measure.count : Measure (Fin 2))) τ
        (boltzmannSharpnessFeature B)))
      Set.univ L := by
  intro hLip
  obtain ⟨s⟩ := ‹Nonempty S_state›
  let ν : S_state → Measure (Fin 2) := fun _ ↦ Measure.count
  let S := policyScore (boltzmannDensity ν τ (boltzmannSharpnessFeature B))
  let U : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hS_fderiv := hasFDerivAt_policyScore_boltzmann ν (0 : Matrix (Fin 1) (Fin 1) ℝ)
    s (0 : Fin 2) measureReal_count_fin_two_univ_pos hτ
    (measurable_boltzmannSharpnessFeature B s) (boltzmannSharpness_nuclearNorm_le hB.le s)
  have h_ray : HasDerivAt (fun t : ℝ ↦ t • U) U 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const U
  have hS_fderiv0 : HasFDerivAt (fun W' ↦ S W' s 0)
      (-(τ ^ 2)⁻¹ • boltzmannFeatureCovCLM ν 0 s hτ
        (measurable_boltzmannSharpnessFeature B s) (boltzmannSharpness_nuclearNorm_le hB.le s))
      ((0 : ℝ) • U) := by
    simpa only [zero_smul] using hS_fderiv
  have hline : HasDerivAt (fun t : ℝ ↦ S (t • U) s 0)
      (fderiv ℝ (fun W' ↦ S W' s 0) 0 U) 0 := by
    have h1 := hS_fderiv0.comp_hasDerivAt (0 : ℝ) h_ray
    rw [← hS_fderiv.fderiv] at h1
    exact h1
  let eval00 : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M 0 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hg : HasDerivAt (fun t : ℝ ↦ S (t • U) s 0 0 0) (-(B ^ 2 / τ ^ 2)) 0 := by
    have hcomp := eval00.hasFDerivAt.comp_hasDerivAt 0 hline
    have hval : eval00 (fderiv ℝ (fun W' ↦ S W' s 0) 0 U) = -(B ^ 2 / τ ^ 2) :=
      fderiv_policyScore_boltzmannSharpness_apply hB.le hτ s 0
    rwa [hval] at hcomp
  have htend : Tendsto (fun t : ℝ ↦ |t⁻¹ * (S (t • U) s 0 0 0 - S 0 s 0 0 0)|)
      (𝓝[>] (0 : ℝ)) (𝓝 (boltzmannLipschitzConst B τ)) := by
    have hnorm := (continuous_abs.tendsto (-(B ^ 2 / τ ^ 2))).comp hg.tendsto_slope_zero_right
    have habs_val : |-(B ^ 2 / τ ^ 2)| = boltzmannLipschitzConst B τ := by
      rw [abs_neg, boltzmannLipschitzConst_def,
        abs_of_nonneg (div_nonneg (sq_nonneg B) (sq_nonneg τ))]
    rw [habs_val] at hnorm
    refine hnorm.congr fun t ↦ ?_
    simp [smul_eq_mul]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      |t⁻¹ * (S (t • U) s 0 0 0 - S 0 s 0 0 0)| ≤ L := by
    refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_
    have hstep := hLip (t • U) 0 s (0 : Fin 2) (Set.mem_univ (0 : Fin 2))
    have hnorm_U : ‖t • U - 0‖ = t := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg ht.le, l2_opNorm_fin_one_eq_abs]
      simp [U]
    have hnuc : (S (t • U) s 0 - S 0 s 0).nuclearNorm = |S (t • U) s 0 0 0 - S 0 s 0 0 0| :=
      nuclearNorm_fin_one_eq_abs (S (t • U) s 0 - S 0 s 0)
    rw [hnuc, hnorm_U] at hstep
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht)]
    calc
      t⁻¹ * |S (t • U) s 0 0 0 - S 0 s 0 0 0| ≤ t⁻¹ * (L * t) :=
        mul_le_mul_of_nonneg_left hstep (inv_pos.mpr ht).le
      _ = L := by field_simp [ht.ne']
  exact not_le_of_gt hL (le_of_tendsto htend hev)

/-- **Column-vector specialization (`κ = Fin 1`) of Boltzmann score regularity**:
when `W` and `F(s, a)` are column vectors (`Matrix ι (Fin 1) ℝ`) with `‖colVec (F s a)‖ ≤ B`,
both `SatisfiesScoreRegularity` and the Euclidean `colVec` score and Lipschitz bounds hold with
`R_\pi = 2 B / \tau` and `L_\pi = B^2 / \tau^2`. -/
theorem satisfiesScoreRegularity_boltzmann_col [MeasurableSpace A]
    [Fintype ι] [DecidableEq ι]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix ι (Fin 1) ℝ}
    [∀ s, IsFiniteMeasure (ν s)]
    (hν_pos : ∀ s, 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : ∀ s, Measurable (F s)) (hF_bdd : ∀ s a, ‖colVec (F s a)‖ ≤ B) :
    SatisfiesScoreRegularity (policyScore (boltzmannDensity ν τ F)) Set.univ
        (2 * B / τ) (B ^ 2 / τ ^ 2) ∧
      (∀ (W : Matrix ι (Fin 1) ℝ) (s : S_state) (a : A),
        ‖colVec (policyScore (boltzmannDensity ν τ F) W s a)‖ ≤ 2 * B / τ) ∧
      (∀ (W W' : Matrix ι (Fin 1) ℝ) (s : S_state) (a : A),
        ‖colVec (policyScore (boltzmannDensity ν τ F) W s a -
          policyScore (boltzmannDensity ν τ F) W' s a)‖ ≤
          (B ^ 2 / τ ^ 2) * ‖colVec (W - W')‖) := by
  have hF_nuc : ∀ s a, (F s a).nuclearNorm ≤ B := fun s a ↦ by
    rw [nuclearNorm_col_eq_norm]; exact hF_bdd s a
  have hreg := satisfiesScoreRegularity_boltzmann ν hν_pos hτ hF_meas hF_nuc
  refine ⟨hreg, ?_, ?_⟩
  · intro W s a
    rw [← nuclearNorm_col_eq_norm]
    exact hreg.1 W s a (Set.mem_univ a)
  · intro W W' s a
    rw [← nuclearNorm_col_eq_norm, ← l2_opNorm_col_eq_norm]
    exact hreg.2 W W' s a (Set.mem_univ a)

/-- **Scalar specialization (`ι = Fin 1, κ = Fin 1`) of Boltzmann score regularity**:
when `W` and `F(s, a)` are `1 × 1` scalars with `|F s a 0 0| ≤ B`, both
`SatisfiesScoreRegularity` and the scalar absolute-value score and Lipschitz bounds hold with
`R_\pi = 2 B / \tau` and `L_\pi = B^2 / \tau^2`. -/
theorem satisfiesScoreRegularity_boltzmann_scalar [MeasurableSpace A]
    (ν : S_state → Measure A) {τ B : ℝ} {F : S_state → A → Matrix (Fin 1) (Fin 1) ℝ}
    [∀ s, IsFiniteMeasure (ν s)]
    (hν_pos : ∀ s, 0 < (ν s).real Set.univ) (hτ : 0 < τ)
    (hF_meas : ∀ s, Measurable (F s)) (hF_bdd : ∀ s a, |F s a 0 0| ≤ B) :
    SatisfiesScoreRegularity (policyScore (boltzmannDensity ν τ F)) Set.univ
        (2 * B / τ) (B ^ 2 / τ ^ 2) ∧
      (∀ (W : Matrix (Fin 1) (Fin 1) ℝ) (s : S_state) (a : A),
        |(policyScore (boltzmannDensity ν τ F) W s a) 0 0| ≤ 2 * B / τ) ∧
      (∀ (W W' : Matrix (Fin 1) (Fin 1) ℝ) (s : S_state) (a : A),
        |(policyScore (boltzmannDensity ν τ F) W s a -
          policyScore (boltzmannDensity ν τ F) W' s a) 0 0| ≤
          (B ^ 2 / τ ^ 2) * |(W - W') 0 0|) := by
  have hF_nuc : ∀ s a, (F s a).nuclearNorm ≤ B := fun s a ↦ by
    rw [nuclearNorm_fin_one_eq_abs]; exact hF_bdd s a
  have hreg := satisfiesScoreRegularity_boltzmann ν hν_pos hτ hF_meas hF_nuc
  refine ⟨hreg, ?_, ?_⟩
  · intro W s a
    rw [← nuclearNorm_fin_one_eq_abs]
    exact hreg.1 W s a (Set.mem_univ a)
  · intro W W' s a
    rw [← nuclearNorm_fin_one_eq_abs, ← l2_opNorm_fin_one_eq_abs]
    exact hreg.2 W W' s a (Set.mem_univ a)

end BoltzmannBridges

/-! ### 4. Softmax `Finset.softmax` Bridge, Jacobian, `policyScore` Derivative,
  and Binary Regularity -/

section SoftmaxBridges

variable {S_state α κ : Type*}

/-- Bridge between `softmaxProb` and `Finset.univ.softmax` evaluated on the scaled logits
`j ↦ W.toEuclideanLin (φ s) j / τ`. -/
theorem softmaxProb_eq_finset_softmax [Fintype α] [Fintype κ] [DecidableEq κ]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix α κ ℝ) (s : S_state) (i : α) :
    softmaxProb τ φ W s i =
      Finset.univ.softmax (fun j ↦ W.toEuclideanLin (φ s) j / τ) i := rfl

/-- **Fréchet derivative of the softmax probability vector with respect to scaled logits**:
for `z : EuclideanSpace ℝ α` on a nonempty finite action type `α`, the map
`z' ↦ WithLp.toLp 2 (Finset.univ.softmax (fun j ↦ z' j))` has Fréchet derivative
`Matrix.toEuclideanCLM (softmaxJacobian (Finset.univ.softmax (fun j ↦ z j)))` at `z`. -/
theorem hasFDerivAt_softmaxProbVec_logits [Fintype α] [DecidableEq α] [Nonempty α]
    (z : EuclideanSpace ℝ α) :
    HasFDerivAt
      (fun z' : EuclideanSpace ℝ α ↦ WithLp.toLp 2 (Finset.univ.softmax (fun j ↦ z' j)))
      (Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ)
        (softmaxJacobian (Finset.univ.softmax (fun j ↦ z j)))) z := by
  let Z : ℝ := ∑ j : α, Real.exp (z j)
  have hZ : Z ≠ 0 := (Finset.sum_exp_pos Finset.univ_nonempty (fun j ↦ z j)).ne'
  let projCLM : α → (EuclideanSpace ℝ α →L[ℝ] ℝ) := fun j ↦ EuclideanSpace.proj (𝕜 := ℝ) j
  have hexp (j : α) :=
    (Real.hasDerivAt_exp (z j)).comp_hasFDerivAt z (projCLM j).hasFDerivAt
  have hZ_deriv := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hexp j
  have hZ_inv := (hasDerivAt_inv hZ).comp_hasFDerivAt z hZ_deriv
  have hcoord (i : α) := (hexp i).mul hZ_inv
  have hpi := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : α ↦ ℝ)).symm.hasFDerivAt.comp z
    (hasFDerivAt_pi.mpr hcoord)
  refine hpi.congr_fderiv ?_
  ext h i
  change _ = (softmaxJacobian (Finset.univ.softmax (fun j ↦ z j))).toEuclideanLin h i
  rw [softmaxJacobian_toEuclideanLin_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, projCLM, EuclideanSpace.coe_proj, smul_eq_mul,
    Function.comp_apply, Finset.softmax_apply, div_eq_mul_inv]
  have hsum : ∑ x : α, Real.exp (z.ofLp x) * Z⁻¹ * h.ofLp x =
      Z⁻¹ * ∑ x : α, Real.exp (z.ofLp x) * h.ofLp x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  change Real.exp (z.ofLp i) * (-(Z ^ 2)⁻¹ * ∑ x : α, Real.exp (z.ofLp x) * h.ofLp x) +
      Z⁻¹ * (Real.exp (z.ofLp i) * h.ofLp i) =
    Real.exp (z.ofLp i) * Z⁻¹ * h.ofLp i -
      Real.exp (z.ofLp i) * Z⁻¹ * ∑ x : α, Real.exp (z.ofLp x) * Z⁻¹ * h.ofLp x
  rw [hsum, ← inv_pow]
  ring

/-- Parameter-space Fréchet derivative of `W' ↦ policyScore (softmaxProb τ φ) W' s a`. -/
theorem hasFDerivAt_policyScore_softmax [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype κ] [DecidableEq κ] (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix α κ ℝ) (s : S_state) (a : α) :
    HasFDerivAt (fun W' ↦ policyScore (softmaxProb τ φ) W' s a)
      (softmaxScoreFDerivCLM τ φ W s) W := by
  have heq : (fun W' ↦ policyScore (softmaxProb τ φ) W' s a) =
      fun W' ↦ softmaxScoreFormula τ φ W' s a :=
    funext fun W' ↦ policyScore_softmaxProb τ φ W' s a
  rw [heq]
  exact hasFDerivAt_softmaxScoreFormula τ φ W s a

/-- At `W = 0` on `Fin 2`, `softmaxProb` realizes the uniform binary distribution
`uniformBinaryProb = (1/2, 1/2)`. -/
theorem softmaxProb_zero_fin_two [Fintype κ] [DecidableEq κ]
    (τ : ℝ) (φ : S_state → EuclideanSpace ℝ κ) (s : S_state) :
    softmaxProb (α := Fin 2) τ φ 0 s = uniformBinaryProb := by
  ext i
  fin_cases i <;> simp [softmaxProb_def, softmaxNormalizer_def, uniformBinaryProb_apply]

/-- **Complete Euclidean gradient regularity for the single free binary logit policy**:
combines
`euclideanGrad (fun w' ↦ Real.log (binaryLogitPolicy τ φ w' s y)) w = binaryLogitScore τ φ w s y`
with the Euclidean norm bound `B / τ` and global Lipschitz bound `B^2 / (4 τ^2)` directly on
`euclideanGrad (fun w' ↦ Real.log (binaryLogitPolicy τ φ w' s y))`. -/
theorem binaryLogitPolicy_score_regularity [Fintype κ] [DecidableEq κ]
    {τ B : ℝ} (hτ : 0 < τ) (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B) :
    (∀ (w : EuclideanSpace ℝ κ) (s : S_state) (y : Fin 2),
      euclideanGrad (fun w' : EuclideanSpace ℝ κ ↦ Real.log (binaryLogitPolicy τ φ w' s y)) w =
        binaryLogitScore τ φ w s y) ∧
    (∀ (w : EuclideanSpace ℝ κ) (s : S_state) (y : Fin 2),
      ‖euclideanGrad
        (fun w' : EuclideanSpace ℝ κ ↦ Real.log (binaryLogitPolicy τ φ w' s y)) w‖ ≤ B / τ) ∧
    (∀ (w w' : EuclideanSpace ℝ κ) (s : S_state) (y : Fin 2),
      ‖euclideanGrad (fun z ↦ Real.log (binaryLogitPolicy τ φ z s y)) w -
        euclideanGrad (fun z ↦ Real.log (binaryLogitPolicy τ φ z s y)) w'‖ ≤
        (B ^ 2 / (4 * τ ^ 2)) * ‖w - w'‖) := by
  refine ⟨fun w s y ↦ euclideanGrad_log_binaryLogitPolicy τ φ w s y, ?_, ?_⟩
  · intro w s y
    rw [euclideanGrad_log_binaryLogitPolicy]
    exact norm_binaryLogitScore_le hτ φ hφ w s y
  · intro w w' s y
    rw [euclideanGrad_log_binaryLogitPolicy, euclideanGrad_log_binaryLogitPolicy]
    exact norm_binaryLogitScore_sub_le τ φ hφ w w' s y

end SoftmaxBridges

end Papers.arxiv_2610_15690
