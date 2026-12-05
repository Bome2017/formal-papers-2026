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

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Gaussian.Density
public import Papers.arxiv_2610_15690.Regularity
public import Papers.arxiv_2610_15690.TruncatedGaussianMoments

/-!
# Truncated Gaussian Policies with a Linear Mean

This module formalizes Section 2 of Yanjie Dong, *"Notes on Uniform Policy Score Bounds and
Lipschitz Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and Softmax Policies"*
(`arXiv:2610.15690v1`), establishing the closed-form Frobenius score formula, the parameter-space
Fréchet derivative of the score, uniform nuclear-norm boundedness, global nuclear-to-operator
score Lipschitz continuity, and the one-dimensional interval specialization for truncated Gaussian
policies with a linear mean $\mu_W(s) = W\phi(s)$.

## Main declarations

- **Linear-mean policy density, conditional Gaussian law bridge, and score formula**:
  `truncGaussLinearMean` (`_def`, `_apply`, `hasFDerivAt_truncGaussLinearMean`),
  `truncGaussPolicyDensity` (`_def`, `_of_mem`, `_of_notMem`, `_nonneg`, `_pos_of_mem`,
  `_ne_zero_of_mem`, `integral_truncGaussPolicyDensity_eq_one`),
  `truncGaussMeasure_eq_cond_multivariateGaussian`, `truncGaussScoreFormula` (`_def`, `_apply`),
  `hasEuclideanGradAt_log_truncGaussDensity`, `hasFrobeniusGradAt_log_truncGaussPolicyDensity`,
  `policyScore_truncGaussPolicyDensity`.
- **Score Fréchet derivative and nuclear-norm bound**:
  `rankOneLeftCLM` (`_def`, `_apply`), `truncGaussScoreDerivCLM` (`_def`, `_apply`,
  `_apply_toEuclideanLin`), `truncGaussScoreDeriv_eq_matrix_mul`,
  `hasFDerivAt_truncGaussScoreFormula`, `fderiv_truncGaussScoreFormula`,
  `fderiv_truncGaussScoreFormula_apply`, `hasFDerivAt_policyScore_truncGauss`,
  `fderiv_policyScore_truncGauss_apply`, `nuclearNorm_truncGaussScoreDerivCLM_le`,
  `nuclearNorm_truncGaussScoreDerivCLM_le_diam`, `nuclearNorm_fderiv_truncGaussScoreFormula_le`,
  `nuclearNorm_fderiv_truncGaussScoreFormula_le_diam`,
  `nuclearNorm_fderiv_policyScore_truncGauss_le`,
  `nuclearNorm_fderiv_policyScore_truncGauss_le_diam`.
- **Uniform score bound and global score Lipschitz continuity**:
  `truncGaussRadius` (`_def`, `_nonneg`), `truncGaussLipschitzConst` (`_def`, `_nonneg`),
  `nuclearNorm_truncGaussScore_le`, `nuclearNorm_truncGaussScore_le_diam`,
  `nuclearNorm_policyScore_truncGauss_le`, `nuclearNorm_policyScore_truncGauss_le_diam`,
  `hasUniformScoreBound_truncGauss`, `hasUniformScoreBound_truncGauss_diam`,
  `nuclearNorm_truncGaussScore_sub_le`, `nuclearNorm_truncGaussScore_sub_le_diam`,
  `nuclearNorm_policyScore_truncGauss_sub_le`, `nuclearNorm_policyScore_truncGauss_sub_le_diam`,
  `hasScoreLipschitz_truncGauss`, `hasScoreLipschitz_truncGauss_diam`,
  `satisfiesScoreRegularity_truncGauss`, `satisfiesScoreRegularity_truncGauss_diam`,
  `truncGauss_score_regularity`, `truncGauss_score_regularity_diam`.
- **Scalar interval specialization**:
  `scalarIntervalSupport`, `scalarVarMatrix`, `isBounded_scalarIntervalSupport`,
  `measurableSet_scalarIntervalSupport`, `volume_scalarIntervalSupport`,
  `volume_scalarIntervalSupport_pos`, `diam_scalarIntervalSupport`, `posDef_scalarVarMatrix`,
  `inv_scalarVarMatrix`, `l2_opNorm_inv_scalarVarMatrix`, `policyScore_scalar_truncGauss`,
  `rowVec_policyScore_scalar_truncGauss`, `scalarTruncGaussMean`, `scalarTruncGaussVar`,
  `hasDerivAt_scalarTruncGaussMean`, `deriv_scalarTruncGaussMean`, `truncGaussRadius_scalar`,
  `truncGaussLipschitzConst_scalar`, `satisfiesScoreRegularity_scalar_truncGauss`,
  `satisfiesScoreRegularity_scalar_unitInterval_truncGauss`,
  `norm_rowVec_policyScore_scalar_unitInterval_le`,
  `norm_rowVec_policyScore_scalar_unitInterval_sub_le`.

## Source correspondence

- `truncated_gaussian_score_lipschitz_note.tex`, Section 2:
  - Equation `(3)` (`\label{eq:density}`, lines 71–86): `truncGaussLinearMean`,
    `truncGaussPolicyDensity`, `truncGaussMeasure_eq_cond_multivariateGaussian`.
  - Proposition 1 (`\label{prop:score}`, lines 104–124):
    - Equation `(5)`: `truncGaussScoreFormula`,
      `hasFrobeniusGradAt_log_truncGaussPolicyDensity`, `policyScore_truncGaussPolicyDensity`.
    - Equation `(6)`: `truncGaussRadius`,
      `nuclearNorm_truncGaussScore_le`, `nuclearNorm_policyScore_truncGauss_le`,
      `hasUniformScoreBound_truncGauss`.
    - Equation `(7)`: `truncGaussLipschitzConst`,
      `nuclearNorm_truncGaussScore_sub_le`, `nuclearNorm_policyScore_truncGauss_sub_le`,
      `hasScoreLipschitz_truncGauss`.
    - Combined statement of Proposition 1: `satisfiesScoreRegularity_truncGauss`,
      `satisfiesScoreRegularity_truncGauss_diam`, `truncGauss_score_regularity`,
      `truncGauss_score_regularity_diam`.
  - Proof of Proposition 1 (lines 126–249):
    - Equation `(11)` (`\label{eq:score-derivative}`, lines 164–168): `truncGaussScoreDerivCLM`,
      `truncGaussScoreDeriv_eq_matrix_mul`, `hasFDerivAt_truncGaussScoreFormula`,
      `fderiv_truncGaussScoreFormula_apply`, `hasFDerivAt_policyScore_truncGauss`,
      `fderiv_policyScore_truncGauss_apply`.
    - Equation `(15)` (`\label{eq:derivative-bound}`, lines 225–235):
      `nuclearNorm_truncGaussScoreDerivCLM_le`, `nuclearNorm_fderiv_truncGaussScoreFormula_le`,
      `nuclearNorm_fderiv_policyScore_truncGauss_le`.
  - Scalar specialization (`\label{eq:scalar-constants}`, lines 251–275):
    - Scalar score and mean-derivative formulas (lines 255–260):
      `policyScore_scalar_truncGauss`, `rowVec_policyScore_scalar_truncGauss`,
      `hasDerivAt_scalarTruncGaussMean`, `deriv_scalarTruncGaussMean`.
    - Equation `(16)` (`\label{eq:scalar-constants}`, lines 263–267):
      `truncGaussRadius_scalar`, `truncGaussLipschitzConst_scalar`,
      `satisfiesScoreRegularity_scalar_truncGauss`.
    - Unit interval $[-1, 1]$ and $B \le 1$ specialization (lines 269–275):
      `satisfiesScoreRegularity_scalar_unitInterval_truncGauss`,
      `norm_rowVec_policyScore_scalar_unitInterval_le`,
      `norm_rowVec_policyScore_scalar_unitInterval_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Metric Set Matrix
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace Topology ENNReal

namespace Papers.arxiv_2610_15690

/-! ### 1. Linear-Mean Policy Density, Conditional Gaussian Law Bridge, and Score Formula -/

section PolicyDensityAndScore

variable {S_state ι κ : Type*}

/-- The linear mean map $\mu_W(s) := W\phi(s)$ sending a parameter matrix `W : Matrix ι κ ℝ` and
state `s : S_state` to the Euclidean vector `W.toEuclideanLin (φ s) : EuclideanSpace ℝ ι`. -/
noncomputable def truncGaussLinearMean [Fintype κ] [DecidableEq κ]
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state) : EuclideanSpace ℝ ι :=
  W.toEuclideanLin (φ s)

/-- Definitional expansion of `truncGaussLinearMean`. -/
theorem truncGaussLinearMean_def [Fintype κ] [DecidableEq κ]
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state) :
    truncGaussLinearMean φ W s = W.toEuclideanLin (φ s) := rfl

/-- Coordinate evaluation of `truncGaussLinearMean`. -/
@[simp, grind =] theorem truncGaussLinearMean_apply [Fintype κ] [DecidableEq κ]
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state) (i : ι) :
    truncGaussLinearMean φ W s i = (W *ᵥ (φ s).ofLp) i := rfl

/-- The parameter map `W' ↦ truncGaussLinearMean φ W' s` has Fréchet derivative
`toEuclideanLinApplyCLM (φ s)` at every `W : Matrix ι κ ℝ`. -/
theorem hasFDerivAt_truncGaussLinearMean [Fintype ι] [Fintype κ] [DecidableEq κ]
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state) :
    HasFDerivAt (fun W' : Matrix ι κ ℝ ↦ truncGaussLinearMean φ W' s)
      (toEuclideanLinApplyCLM (φ s)) W :=
  hasFDerivAt_toEuclideanLin_apply (φ s) W

/-- The linear-mean truncated Gaussian policy density $\pi_W(a \mid s) := \pi_{\mu_W(s)}(a)$. -/
noncomputable def truncGaussPolicyDensity [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) : ℝ :=
  truncGaussDensity A S (truncGaussLinearMean φ W s) a

/-- Definitional expansion of `truncGaussPolicyDensity`. -/
theorem truncGaussPolicyDensity_def [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) :
    truncGaussPolicyDensity A S φ W s a =
      truncGaussDensity A S (truncGaussLinearMean φ W s) a := rfl

/-- For `a ∈ A`, `truncGaussPolicyDensity` equals the unnormalized Gaussian kernel divided by the
normalizer at `truncGaussLinearMean φ W s`. -/
@[simp, grind =] theorem truncGaussPolicyDensity_of_mem [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (S : Matrix ι ι ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ A) :
    truncGaussPolicyDensity A S φ W s a =
      truncGaussKernel S (truncGaussLinearMean φ W s) a /
        truncGaussNormalizer A S (truncGaussLinearMean φ W s) :=
  truncGaussDensity_of_mem S (truncGaussLinearMean φ W s) ha

/-- For `a ∉ A`, `truncGaussPolicyDensity` vanishes. -/
@[simp, grind =] theorem truncGaussPolicyDensity_of_notMem [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (S : Matrix ι ι ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ ι} (ha : a ∉ A) :
    truncGaussPolicyDensity A S φ W s a = 0 :=
  truncGaussDensity_of_notMem S (truncGaussLinearMean φ W s) ha

/-- The linear-mean truncated Gaussian policy density is everywhere nonnegative. -/
theorem truncGaussPolicyDensity_nonneg [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) :
    0 ≤ truncGaussPolicyDensity A S φ W s a :=
  truncGaussDensity_nonneg A S (truncGaussLinearMean φ W s) a

/-- For `a ∈ A` on a bounded support set `A` of positive measure, `truncGaussPolicyDensity` is
strictly positive. -/
theorem truncGaussPolicyDensity_pos_of_mem [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_pos : 0 < volume A)
    (S : Matrix ι ι ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ A) :
    0 < truncGaussPolicyDensity A S φ W s a :=
  truncGaussDensity_pos_of_mem hA_bdd hA_pos S (truncGaussLinearMean φ W s) ha

/-- For `a ∈ A` on a bounded support set `A` of positive measure, `truncGaussPolicyDensity` is
nonzero. -/
theorem truncGaussPolicyDensity_ne_zero_of_mem [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_pos : 0 < volume A) (S : Matrix ι ι ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) {a : EuclideanSpace ℝ ι} (ha : a ∈ A) :
    truncGaussPolicyDensity A S φ W s a ≠ 0 :=
  truncGaussDensity_ne_zero_of_mem hA_bdd hA_pos S (truncGaussLinearMean φ W s) ha

/-- For every state `s` and parameter `W`, `a ↦ truncGaussPolicyDensity A S φ W s a` integrates to
`1` over the full action space. -/
theorem integral_truncGaussPolicyDensity_eq_one [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) (S : Matrix ι ι ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state) :
    ∫ a, truncGaussPolicyDensity A S φ W s a = 1 :=
  integral_truncGaussDensity_eq_one hA_bdd hA_meas hA_pos S (truncGaussLinearMean φ W s)

/-- **Bridge to the conditioned multivariate Gaussian distribution**: for any bounded measurable
support set `A` of positive Lebesgue measure and any positive definite covariance matrix `S`,
`truncGaussMeasure A S μ` coincides with `ProbabilityTheory.multivariateGaussian μ S` conditioned
on `A` via `ProbabilityTheory.cond`. -/
theorem truncGaussMeasure_eq_cond_multivariateGaussian [Fintype ι] [DecidableEq ι]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef) (μ : EuclideanSpace ℝ ι) :
    truncGaussMeasure A S μ =
      ProbabilityTheory.cond (ProbabilityTheory.multivariateGaussian μ S) A := by
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hdet : 0 < S.det := hS.det_pos
  have hc_pos : 0 < c := by positivity
  have hpdf_eq (x : EuclideanSpace ℝ ι) :
      TauCeti.Probability.multivariateGaussianPDF μ S x =
        ENNReal.ofReal c * ENNReal.ofReal (truncGaussKernel S μ x) := by
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only; rw [← ENNReal.ofReal_mul hc_pos.le]; congr 2; rw [truncGaussKernel_def]; ring_nf
  have h_meas_apply {E : Set (EuclideanSpace ℝ ι)} (hE : MeasurableSet E) :
      (ProbabilityTheory.multivariateGaussian μ S) E =
        ENNReal.ofReal c * ∫⁻ x in E, ENNReal.ofReal (truncGaussKernel S μ x) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ, withDensity_apply _ hE]
    simp_rw [hpdf_eq]
    exact lintegral_const_mul _ (measurable_truncGaussKernel S μ).ennreal_ofReal
  have hZ_lintegral :
      ∫⁻ x in A, ENNReal.ofReal (truncGaussKernel S μ x) =
        ENNReal.ofReal (truncGaussNormalizer A S μ) := by
    rw [truncGaussNormalizer_def,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_truncGaussKernel hA_bdd S μ)
        (Eventually.of_forall (truncGaussKernel_nonneg S μ))]
  ext E hE
  rw [truncGaussMeasure_def, withDensity_apply _ hE, ProbabilityTheory.cond,
    smul_apply, smul_eq_mul, Measure.restrict_apply hE,
    h_meas_apply hA_meas, h_meas_apply (hE.inter hA_meas), hZ_lintegral]
  have hd_eq : ∀ x, ENNReal.ofReal (truncGaussDensity A S μ x) =
      (ENNReal.ofReal (truncGaussNormalizer A S μ))⁻¹ *
        A.indicator (fun y ↦ ENNReal.ofReal (truncGaussKernel S μ y)) x := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [truncGaussDensity_of_mem S μ hx, indicator_of_mem hx, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr (truncGaussNormalizer_nonneg A S μ)),
        ENNReal.ofReal_inv_of_pos (truncGaussNormalizer_pos hA_bdd hA_pos S μ)]
    · simp [hx]
  simp_rw [hd_eq]
  rw [lintegral_const_mul _
    ((measurable_truncGaussKernel S μ).ennreal_ofReal.indicator hA_meas),
    lintegral_indicator hA_meas, Measure.restrict_restrict hA_meas, Set.inter_comm A E]
  have hc_ne_zero : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_ne_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.mul_inv (Or.inl hc_ne_zero) (Or.inl hc_ne_top),
    mul_comm (ENNReal.ofReal c)⁻¹, mul_assoc,
    ← mul_assoc (ENNReal.ofReal c)⁻¹, ENNReal.inv_mul_cancel hc_ne_zero hc_ne_top, one_mul]

/-- The closed-form truncated Gaussian policy score matrix
$\Sigma^{-1}\bigl(a - m(\mu_W(s))\bigr)\phi(s)^\top \in \mathbb{R}^{m \times d}$. -/
noncomputable def truncGaussScoreFormula [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) : Matrix ι κ ℝ :=
  rankOneMatrix (S⁻¹.toEuclideanLin (a - truncGaussMean A S (truncGaussLinearMean φ W s))) (φ s)

/-- Definitional expansion of `truncGaussScoreFormula`. -/
theorem truncGaussScoreFormula_def [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) :
    truncGaussScoreFormula A S φ W s a =
      rankOneMatrix
        (S⁻¹.toEuclideanLin (a - truncGaussMean A S (truncGaussLinearMean φ W s))) (φ s) := rfl

/-- Entrywise evaluation of `truncGaussScoreFormula`. -/
@[simp, grind =] theorem truncGaussScoreFormula_apply [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state)
    (a : EuclideanSpace ℝ ι) (i : ι) (j : κ) :
    truncGaussScoreFormula A S φ W s a i j =
      S⁻¹.toEuclideanLin (a - truncGaussMean A S (truncGaussLinearMean φ W s)) i * φ s j := rfl

/-- For `a ∈ A`, the mean-parameter log-density `μ' ↦ Real.log (truncGaussDensity A S μ' a)` has
Euclidean gradient `S⁻¹.toEuclideanLin (a - truncGaussMean A S μ)` at `μ`. -/
theorem hasEuclideanGradAt_log_truncGaussDensity [Fintype ι] [DecidableEq ι]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ A) (μ : EuclideanSpace ℝ ι) :
    HasEuclideanGradAt (fun μ' ↦ Real.log (truncGaussDensity A S μ' a))
      (S⁻¹.toEuclideanLin (a - truncGaussMean A S μ)) μ :=
  hasFDerivAt_log_truncGaussDensity hA_bdd hA_meas hA_pos hS ha μ

/-- For `a ∈ A`, the parameter-space log-density
`W' ↦ Real.log (truncGaussPolicyDensity A S φ W' s a)` has Frobenius matrix gradient
`truncGaussScoreFormula A S φ W s a` at `W`. -/
theorem hasFrobeniusGradAt_log_truncGaussPolicyDensity [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ A) :
    HasFrobeniusGradAt (fun W' ↦ Real.log (truncGaussPolicyDensity A S φ W' s a))
      (truncGaussScoreFormula A S φ W s a) W :=
  HasEuclideanGradAt.comp_toEuclideanLin (φ s) W
    (hasEuclideanGradAt_log_truncGaussDensity hA_bdd hA_meas hA_pos hS ha
      (truncGaussLinearMean φ W s))

/-- **Closed-form policy score identity for the linear-mean truncated Gaussian policy**:
for every `W`, state `s`, and supported action `a ∈ A`,
$S_W(s, a) = \Sigma^{-1}\bigl(a - m(\mu_W(s))\bigr)\phi(s)^\top$. -/
theorem policyScore_truncGaussPolicyDensity [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ A) :
    policyScore (truncGaussPolicyDensity A S φ) W s a =
      truncGaussScoreFormula A S φ W s a :=
  (hasFrobeniusGradAt_log_truncGaussPolicyDensity hA_bdd hA_meas hA_pos hS φ W s ha).policyScore_eq

end PolicyDensityAndScore

/-! ### 2. Score Fréchet Derivative Identity and Nuclear-Norm Derivative Bound -/

section ScoreDerivative

variable {S_state ι κ : Type*}

/-- The continuous linear map `u ↦ rankOneMatrix u v = u v^\top` sending a vector
`u : EuclideanSpace ℝ ι` to its rank-one outer product with `v : EuclideanSpace ℝ κ`. -/
noncomputable def rankOneLeftCLM [Fintype ι]
    (v : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι →L[ℝ] Matrix ι κ ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ rankOneMatrix u v
      map_add' := fun u₁ u₂ ↦ rankOneMatrix_add_left u₁ u₂ v
      map_smul' := fun c u ↦ by simp [rankOneMatrix_smul_left] }

/-- Definitional expansion of `rankOneLeftCLM`. -/
theorem rankOneLeftCLM_def [Fintype ι] (v : EuclideanSpace ℝ κ) :
    rankOneLeftCLM (ι := ι) v =
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ rankOneMatrix u v
          map_add' := fun u₁ u₂ ↦ rankOneMatrix_add_left u₁ u₂ v
          map_smul' := fun c u ↦ by simp [rankOneMatrix_smul_left] } := rfl

/-- Evaluation of `rankOneLeftCLM v` at `u`. -/
@[simp, grind =] theorem rankOneLeftCLM_apply [Fintype ι]
    (v : EuclideanSpace ℝ κ) (u : EuclideanSpace ℝ ι) :
    rankOneLeftCLM v u = rankOneMatrix u v := rfl

/-- The parameter-space Fréchet derivative operator `D_W S_W(s, a)` of the truncated Gaussian
policy score at `W`, sending a perturbation matrix `U : Matrix ι κ ℝ` to
$-\Sigma^{-1} C(\mu_W(s)) \Sigma^{-1} U \phi(s)\phi(s)^\top$. -/
noncomputable def truncGaussScoreDerivCLM [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) : Matrix ι κ ℝ →L[ℝ] Matrix ι κ ℝ :=
  (rankOneLeftCLM (φ s)).comp
    ((-Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (S⁻¹ * truncGaussCov A S (truncGaussLinearMean φ W s) * S⁻¹)).comp
      (toEuclideanLinApplyCLM (φ s)))

/-- Definitional expansion of `truncGaussScoreDerivCLM`. -/
theorem truncGaussScoreDerivCLM_def [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) :
    truncGaussScoreDerivCLM A S φ W s =
      (rankOneLeftCLM (φ s)).comp
        ((-Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
            (S⁻¹ * truncGaussCov A S (truncGaussLinearMean φ W s) * S⁻¹)).comp
          (toEuclideanLinApplyCLM (φ s))) := rfl

/-- Evaluation of `truncGaussScoreDerivCLM` as a rank-one outer product matrix. -/
@[simp, grind =] theorem truncGaussScoreDerivCLM_apply [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state) (U : Matrix ι κ ℝ) :
    truncGaussScoreDerivCLM A S φ W s U =
      -rankOneMatrix
        ((S⁻¹ * truncGaussCov A S (truncGaussLinearMean φ W s) * S⁻¹).toEuclideanLin
          (U.toEuclideanLin (φ s)))
        (φ s) := by
  simp only [truncGaussScoreDerivCLM, ContinuousLinearMap.comp_apply, neg_apply,
    rankOneLeftCLM_apply, toEuclideanLinApplyCLM_apply, rankOneMatrix_neg_left]; rfl

/-- Evaluation of `truncGaussScoreDerivCLM` factored through sequential `.toEuclideanLin`
applications. -/
theorem truncGaussScoreDerivCLM_apply_toEuclideanLin [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state) (U : Matrix ι κ ℝ) :
    truncGaussScoreDerivCLM A S φ W s U =
      -rankOneMatrix
        (S⁻¹.toEuclideanLin
          ((truncGaussCov A S (truncGaussLinearMean φ W s)).toEuclideanLin
            (S⁻¹.toEuclideanLin (U.toEuclideanLin (φ s)))))
        (φ s) := by
  rw [truncGaussScoreDerivCLM_apply]
  change -rankOneMatrix
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
        (S⁻¹ * truncGaussCov A S (truncGaussLinearMean φ W s) * S⁻¹)
        (U.toEuclideanLin (φ s))) (φ s) = _
  rw [map_mul, map_mul]; rfl

/-- **Matrix-multiplication representation of the score Fréchet derivative**:
$D_W S_W(s, a)[U] = -\Sigma^{-1} C(\mu_W(s)) \Sigma^{-1} U \phi(s)\phi(s)^\top$. -/
theorem truncGaussScoreDeriv_eq_matrix_mul [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Set (EuclideanSpace ℝ ι)) (S : Matrix ι ι ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (U : Matrix ι κ ℝ) :
    truncGaussScoreDerivCLM A S φ W s U =
      -(S⁻¹ * truncGaussCov A S (truncGaussLinearMean φ W s) * S⁻¹ * U *
        Matrix.vecMulVec (φ s).ofLp (φ s).ofLp) := by
  rw [truncGaussScoreDerivCLM_apply]; congr 1; ext i j; rw [rankOneMatrix_apply]
  change ((S⁻¹ * truncGaussCov A S (truncGaussLinearMean φ W s) * S⁻¹) *ᵥ
      (U *ᵥ (φ s).ofLp)) i * (φ s).ofLp j =
    (S⁻¹ * truncGaussCov A S (truncGaussLinearMean φ W s) * S⁻¹ * U *
      Matrix.vecMulVec (φ s).ofLp (φ s).ofLp) i j
  rw [Matrix.mulVec_mulVec, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.vecMulVec_apply, mul_assoc]

/-- Parameter-space Fréchet derivative of `W' ↦ truncGaussScoreFormula A S φ W' s a` at `W`. -/
theorem hasFDerivAt_truncGaussScoreFormula [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun W' ↦ truncGaussScoreFormula A S φ W' s a)
      (truncGaussScoreDerivCLM A S φ W s) W := by
  have h1 := hasFDerivAt_inv_sub_truncGaussMean hA_bdd hA_meas hA_pos hS a
    (truncGaussLinearMean φ W s)
  exact (rankOneLeftCLM (φ s)).hasFDerivAt.comp W
    (h1.comp W (hasFDerivAt_truncGaussLinearMean φ W s))

/-- The `fderiv` of `W' ↦ truncGaussScoreFormula A S φ W' s a` at `W` equals
`truncGaussScoreDerivCLM A S φ W s`. -/
theorem fderiv_truncGaussScoreFormula [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun W' ↦ truncGaussScoreFormula A S φ W' s a) W =
      truncGaussScoreDerivCLM A S φ W s :=
  (hasFDerivAt_truncGaussScoreFormula hA_bdd hA_meas hA_pos hS φ W s a).fderiv

/-- Directional evaluation of the Fréchet derivative of `truncGaussScoreFormula` in direction `U`
in matrix-product form. -/
theorem fderiv_truncGaussScoreFormula_apply [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ) :
    fderiv ℝ (fun W' ↦ truncGaussScoreFormula A S φ W' s a) W U =
      -(S⁻¹ * truncGaussCov A S (truncGaussLinearMean φ W s) * S⁻¹ * U *
        Matrix.vecMulVec (φ s).ofLp (φ s).ofLp) := by
  rw [fderiv_truncGaussScoreFormula hA_bdd hA_meas hA_pos hS φ W s a,
    truncGaussScoreDeriv_eq_matrix_mul]

/-- For `a ∈ A`, the policy score `W' ↦ policyScore (truncGaussPolicyDensity A S φ) W' s a` has
Fréchet derivative `truncGaussScoreDerivCLM A S φ W s` at `W`. -/
theorem hasFDerivAt_policyScore_truncGauss [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) {a : EuclideanSpace ℝ ι} (ha : a ∈ A) :
    HasFDerivAt (fun W' ↦ policyScore (truncGaussPolicyDensity A S φ) W' s a)
      (truncGaussScoreDerivCLM A S φ W s) W := by
  have heq : (fun W' ↦ policyScore (truncGaussPolicyDensity A S φ) W' s a) =
      fun W' ↦ truncGaussScoreFormula A S φ W' s a :=
    funext fun W' ↦ policyScore_truncGaussPolicyDensity hA_bdd hA_meas hA_pos hS φ W' s ha
  rw [heq]; exact hasFDerivAt_truncGaussScoreFormula hA_bdd hA_meas hA_pos hS φ W s a

/-- Directional derivative formula for `policyScore (truncGaussPolicyDensity A S φ)` when `a ∈ A`:
$D_W S_W(s, a)[U] = -\Sigma^{-1} C(\mu_W(s)) \Sigma^{-1} U \phi(s)\phi(s)^\top$. -/
theorem fderiv_policyScore_truncGauss_apply [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) {a : EuclideanSpace ℝ ι} (ha : a ∈ A) (U : Matrix ι κ ℝ) :
    fderiv ℝ (fun W' ↦ policyScore (truncGaussPolicyDensity A S φ) W' s a) W U =
      -(S⁻¹ * truncGaussCov A S (truncGaussLinearMean φ W s) * S⁻¹ * U *
        Matrix.vecMulVec (φ s).ofLp (φ s).ofLp) := by
  rw [(hasFDerivAt_policyScore_truncGauss hA_bdd hA_meas hA_pos hS φ W s ha).fderiv,
    truncGaussScoreDeriv_eq_matrix_mul]

private theorem norm_toEuclideanLin_le [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M).le_opNorm v

/-- **Nuclear-norm bound on the score Fréchet derivative operator**:
if `A` has pairwise Euclidean diameter at most `D` and `‖φ s‖ ≤ B`, then for every perturbation
`U : Matrix ι κ ℝ`,
$\lVert D_W S_W(s, a)[U] \rVert_* \le \frac{B^2 D^2}{4}\lVert \Sigma^{-1}\rVert_{\mathrm{op}}^2
\lVert U \rVert_{\mathrm{op}}$. -/
theorem nuclearNorm_truncGaussScoreDerivCLM_le [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) (S : Matrix ι ι ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state) {B D : ℝ} (hφ : ‖φ s‖ ≤ B)
    (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) (U : Matrix ι κ ℝ) :
    (truncGaussScoreDerivCLM A S φ W s U).nuclearNorm ≤
      (B ^ 2 * D ^ 2 / 4) * ‖S⁻¹‖ ^ 2 * ‖U‖ := by
  rw [truncGaussScoreDerivCLM_apply_toEuclideanLin, Matrix.nuclearNorm_neg,
    nuclearNorm_rankOneMatrix]
  let μ := truncGaussLinearMean φ W s
  let v₁ := U.toEuclideanLin (φ s)
  let v₂ := S⁻¹.toEuclideanLin v₁
  let v₃ := (truncGaussCov A S μ).toEuclideanLin v₂
  have hv₁ : ‖v₁‖ ≤ ‖U‖ * ‖φ s‖ := norm_toEuclideanLin_le U (φ s)
  have hv₂ : ‖v₂‖ ≤ ‖S⁻¹‖ * ‖v₁‖ := norm_toEuclideanLin_le S⁻¹ v₁
  have hv₃ : ‖v₃‖ ≤ (D ^ 2 / 4) * ‖v₂‖ :=
    norm_truncGaussCov_toEuclideanLin_le hA_bdd hA_meas hA_pos S μ hD v₂
  have hv₄ : ‖S⁻¹.toEuclideanLin v₃‖ ≤ ‖S⁻¹‖ * ‖v₃‖ := norm_toEuclideanLin_le S⁻¹ v₃
  have hφ_sq : ‖φ s‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg (φ s)) hφ 2
  have hchain : ‖S⁻¹.toEuclideanLin v₃‖ ≤ ‖S⁻¹‖ * ((D ^ 2 / 4) * (‖S⁻¹‖ * (‖U‖ * ‖φ s‖))) := by
    refine hv₄.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg S⁻¹))
    refine hv₃.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact hv₂.trans (mul_le_mul_of_nonneg_left hv₁ (norm_nonneg S⁻¹))
  calc
    ‖S⁻¹.toEuclideanLin v₃‖ * ‖φ s‖
        ≤ (‖S⁻¹‖ * ((D ^ 2 / 4) * (‖S⁻¹‖ * (‖U‖ * ‖φ s‖)))) * ‖φ s‖ :=
          mul_le_mul_of_nonneg_right hchain (norm_nonneg (φ s))
    _ = ‖φ s‖ ^ 2 * ((D ^ 2 / 4) * ‖S⁻¹‖ ^ 2 * ‖U‖) := by ring
    _ ≤ B ^ 2 * ((D ^ 2 / 4) * ‖S⁻¹‖ ^ 2 * ‖U‖) :=
          mul_le_mul_of_nonneg_right hφ_sq (by positivity)
    _ = (B ^ 2 * D ^ 2 / 4) * ‖S⁻¹‖ ^ 2 * ‖U‖ := by ring

/-- Specialization of `nuclearNorm_truncGaussScoreDerivCLM_le` to `D = Metric.diam A`. -/
theorem nuclearNorm_truncGaussScoreDerivCLM_le_diam [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) (S : Matrix ι ι ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state) {B : ℝ} (hφ : ‖φ s‖ ≤ B)
    (U : Matrix ι κ ℝ) :
    (truncGaussScoreDerivCLM A S φ W s U).nuclearNorm ≤
      (B ^ 2 * Metric.diam A ^ 2 / 4) * ‖S⁻¹‖ ^ 2 * ‖U‖ :=
  nuclearNorm_truncGaussScoreDerivCLM_le hA_bdd hA_meas hA_pos S φ W s hφ
    (fun x hx y hy ↦ by rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hA_bdd hx hy) U

/-- Nuclear-norm bound on `fderiv ℝ (fun W' ↦ truncGaussScoreFormula A S φ W' s a) W U` for any
pairwise diameter bound `D` on `A`. -/
theorem nuclearNorm_fderiv_truncGaussScoreFormula_le [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state)
    (a : EuclideanSpace ℝ ι) {B D : ℝ} (hφ : ‖φ s‖ ≤ B) (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D)
    (U : Matrix ι κ ℝ) :
    (fderiv ℝ (fun W' ↦ truncGaussScoreFormula A S φ W' s a) W U).nuclearNorm ≤
      (B ^ 2 * D ^ 2 / 4) * ‖S⁻¹‖ ^ 2 * ‖U‖ := by
  rw [fderiv_truncGaussScoreFormula hA_bdd hA_meas hA_pos hS φ W s a]
  exact nuclearNorm_truncGaussScoreDerivCLM_le hA_bdd hA_meas hA_pos S φ W s hφ hD U

/-- Specialization of `nuclearNorm_fderiv_truncGaussScoreFormula_le` to `D = Metric.diam A`. -/
theorem nuclearNorm_fderiv_truncGaussScoreFormula_le_diam [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι)
    {B : ℝ} (hφ : ‖φ s‖ ≤ B) (U : Matrix ι κ ℝ) :
    (fderiv ℝ (fun W' ↦ truncGaussScoreFormula A S φ W' s a) W U).nuclearNorm ≤
      (B ^ 2 * Metric.diam A ^ 2 / 4) * ‖S⁻¹‖ ^ 2 * ‖U‖ := by
  rw [fderiv_truncGaussScoreFormula hA_bdd hA_meas hA_pos hS φ W s a]
  exact nuclearNorm_truncGaussScoreDerivCLM_le_diam hA_bdd hA_meas hA_pos S φ W s hφ U

/-- Nuclear-norm bound on the directional derivative of
`policyScore (truncGaussPolicyDensity A S φ)` for `a ∈ A` and any pairwise diameter bound `D`. -/
theorem nuclearNorm_fderiv_policyScore_truncGauss_le [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ A) {B D : ℝ} (hφ : ‖φ s‖ ≤ B)
    (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) (U : Matrix ι κ ℝ) :
    (fderiv ℝ (fun W' ↦ policyScore (truncGaussPolicyDensity A S φ) W' s a) W U).nuclearNorm ≤
      (B ^ 2 * D ^ 2 / 4) * ‖S⁻¹‖ ^ 2 * ‖U‖ := by
  rw [(hasFDerivAt_policyScore_truncGauss hA_bdd hA_meas hA_pos hS φ W s ha).fderiv]
  exact nuclearNorm_truncGaussScoreDerivCLM_le hA_bdd hA_meas hA_pos S φ W s hφ hD U

/-- Specialization of `nuclearNorm_fderiv_policyScore_truncGauss_le` to `D = Metric.diam A`. -/
theorem nuclearNorm_fderiv_policyScore_truncGauss_le_diam [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ A) {B : ℝ} (hφ : ‖φ s‖ ≤ B) (U : Matrix ι κ ℝ) :
    (fderiv ℝ (fun W' ↦ policyScore (truncGaussPolicyDensity A S φ) W' s a) W U).nuclearNorm ≤
      (B ^ 2 * Metric.diam A ^ 2 / 4) * ‖S⁻¹‖ ^ 2 * ‖U‖ := by
  rw [(hasFDerivAt_policyScore_truncGauss hA_bdd hA_meas hA_pos hS φ W s ha).fderiv]
  exact nuclearNorm_truncGaussScoreDerivCLM_le_diam hA_bdd hA_meas hA_pos S φ W s hφ U

end ScoreDerivative

/-! ### 3. Uniform Score Boundedness and Global Score Lipschitz Continuity -/

section ScoreRegularity

variable {S_state ι κ : Type*}

/-- The uniform nuclear-norm score bound constant
$R_\pi := B D \lVert \Sigma^{-1} \rVert_{\mathrm{op}}$. -/
noncomputable def truncGaussRadius [Fintype ι] [DecidableEq ι]
    (B D : ℝ) (S : Matrix ι ι ℝ) : ℝ := B * D * ‖S⁻¹‖

/-- Definitional expansion of `truncGaussRadius`. -/
theorem truncGaussRadius_def [Fintype ι] [DecidableEq ι] (B D : ℝ) (S : Matrix ι ι ℝ) :
    truncGaussRadius B D S = B * D * ‖S⁻¹‖ := rfl

/-- Nonnegativity of `truncGaussRadius` when `0 ≤ B` and `0 ≤ D`. -/
theorem truncGaussRadius_nonneg [Fintype ι] [DecidableEq ι]
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (S : Matrix ι ι ℝ) : 0 ≤ truncGaussRadius B D S :=
  mul_nonneg (mul_nonneg hB hD) (norm_nonneg S⁻¹)

/-- The global nuclear-to-operator score Lipschitz constant
$L_\pi := \frac{B^2 D^2}{4} \lVert \Sigma^{-1} \rVert_{\mathrm{op}}^2$. -/
noncomputable def truncGaussLipschitzConst [Fintype ι] [DecidableEq ι]
    (B D : ℝ) (S : Matrix ι ι ℝ) : ℝ := (B ^ 2 * D ^ 2 / 4) * ‖S⁻¹‖ ^ 2

/-- Definitional expansion of `truncGaussLipschitzConst`. -/
theorem truncGaussLipschitzConst_def [Fintype ι] [DecidableEq ι] (B D : ℝ) (S : Matrix ι ι ℝ) :
    truncGaussLipschitzConst B D S = (B ^ 2 * D ^ 2 / 4) * ‖S⁻¹‖ ^ 2 := rfl

/-- Nonnegativity of `truncGaussLipschitzConst` for all `B, D : ℝ`. -/
theorem truncGaussLipschitzConst_nonneg [Fintype ι] [DecidableEq ι]
    (B D : ℝ) (S : Matrix ι ι ℝ) : 0 ≤ truncGaussLipschitzConst B D S := by
  rw [truncGaussLipschitzConst_def]; positivity

/-- **Uniform nuclear-norm bound for `truncGaussScoreFormula`**:
for every parameter `W`, state `s` with `‖φ s‖ ≤ B`, and action `a ∈ A` where `A` has pairwise
diameter at most `D`,
$\lVert \Sigma^{-1}(a - m(\mu_W(s)))\phi(s)^\top \rVert_* \le
R_\pi = B D \lVert \Sigma^{-1} \rVert_{\mathrm{op}}$. -/
theorem nuclearNorm_truncGaussScore_le [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) (S : Matrix ι ι ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) {a : EuclideanSpace ℝ ι} (ha : a ∈ A)
    {B D : ℝ} (hφ : ‖φ s‖ ≤ B) (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) :
    (truncGaussScoreFormula A S φ W s a).nuclearNorm ≤ truncGaussRadius B D S := by
  rw [truncGaussScoreFormula_def, nuclearNorm_rankOneMatrix, truncGaussRadius_def]
  have h_inv : ‖S⁻¹.toEuclideanLin (a - truncGaussMean A S (truncGaussLinearMean φ W s))‖ ≤
      ‖S⁻¹‖ * ‖a - truncGaussMean A S (truncGaussLinearMean φ W s)‖ :=
    norm_toEuclideanLin_le S⁻¹ _
  have h_mean : ‖a - truncGaussMean A S (truncGaussLinearMean φ W s)‖ ≤ D :=
    norm_sub_truncGaussMean_le hA_bdd hA_meas hA_pos S (truncGaussLinearMean φ W s) ha hD
  have hD_nonneg : 0 ≤ D :=
    (norm_nonneg (a - truncGaussMean A S (truncGaussLinearMean φ W s))).trans h_mean
  calc
    ‖S⁻¹.toEuclideanLin (a - truncGaussMean A S (truncGaussLinearMean φ W s))‖ * ‖φ s‖
        ≤ (‖S⁻¹‖ * D) * B :=
          mul_le_mul (h_inv.trans (mul_le_mul_of_nonneg_left h_mean (norm_nonneg S⁻¹)))
            hφ (norm_nonneg (φ s)) (mul_nonneg (norm_nonneg S⁻¹) hD_nonneg)
    _ = B * D * ‖S⁻¹‖ := by ring

/-- Specialization of `nuclearNorm_truncGaussScore_le` to `D = Metric.diam A`. -/
theorem nuclearNorm_truncGaussScore_le_diam [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) (S : Matrix ι ι ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ A) {B : ℝ} (hφ : ‖φ s‖ ≤ B) :
    (truncGaussScoreFormula A S φ W s a).nuclearNorm ≤ truncGaussRadius B (Metric.diam A) S :=
  nuclearNorm_truncGaussScore_le hA_bdd hA_meas hA_pos S φ W s ha hφ fun x hx y hy ↦ by
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hA_bdd hx hy

/-- **Uniform nuclear-norm bound for the truncated Gaussian policy score**:
for `a ∈ A` and `‖φ s‖ ≤ B`,
$\lVert S_W(s, a) \rVert_* \le R_\pi = B D \lVert \Sigma^{-1} \rVert_{\mathrm{op}}$. -/
theorem nuclearNorm_policyScore_truncGauss_le [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ A) {B D : ℝ} (hφ : ‖φ s‖ ≤ B)
    (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) :
    (policyScore (truncGaussPolicyDensity A S φ) W s a).nuclearNorm ≤ truncGaussRadius B D S := by
  rw [policyScore_truncGaussPolicyDensity hA_bdd hA_meas hA_pos hS φ W s ha]
  exact nuclearNorm_truncGaussScore_le hA_bdd hA_meas hA_pos S φ W s ha hφ hD

/-- Specialization of `nuclearNorm_policyScore_truncGauss_le` to `D = Metric.diam A`. -/
theorem nuclearNorm_policyScore_truncGauss_le_diam [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ A) {B : ℝ} (hφ : ‖φ s‖ ≤ B) :
    (policyScore (truncGaussPolicyDensity A S φ) W s a).nuclearNorm ≤
      truncGaussRadius B (Metric.diam A) S := by
  rw [policyScore_truncGaussPolicyDensity hA_bdd hA_meas hA_pos hS φ W s ha]
  exact nuclearNorm_truncGaussScore_le_diam hA_bdd hA_meas hA_pos S φ W s ha hφ

/-- The truncated Gaussian policy satisfies `HasUniformScoreBound` with `truncGaussRadius B D S`. -/
theorem hasUniformScoreBound_truncGauss [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef) (φ : S_state → EuclideanSpace ℝ κ)
    {B D : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) :
    HasUniformScoreBound (policyScore (truncGaussPolicyDensity A S φ)) A
      (truncGaussRadius B D S) :=
  fun W s _ ha ↦ nuclearNorm_policyScore_truncGauss_le hA_bdd hA_meas hA_pos hS φ W s ha (hφ s) hD

/-- Specialization of `hasUniformScoreBound_truncGauss` to `D = Metric.diam A`. -/
theorem hasUniformScoreBound_truncGauss_diam [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) {B : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) :
    HasUniformScoreBound (policyScore (truncGaussPolicyDensity A S φ)) A
      (truncGaussRadius B (Metric.diam A) S) :=
  fun W s _ ha ↦ nuclearNorm_policyScore_truncGauss_le_diam hA_bdd hA_meas hA_pos hS φ W s ha (hφ s)

/-- **Global nuclear-to-operator Lipschitz continuity for `truncGaussScoreFormula`**:
for all parameter matrices `W, W'`, state `s` with `‖φ s‖ ≤ B`, and action `a`,
$\lVert S_W(s, a) - S_{W'}(s, a) \rVert_* \le L_\pi \lVert W - W' \rVert_{\mathrm{op}}$. -/
theorem nuclearNorm_truncGaussScore_sub_le [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef) (φ : S_state → EuclideanSpace ℝ κ)
    (W W' : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι)
    {B D : ℝ} (hφ : ‖φ s‖ ≤ B) (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) :
    (truncGaussScoreFormula A S φ W s a - truncGaussScoreFormula A S φ W' s a).nuclearNorm ≤
      truncGaussLipschitzConst B D S * ‖W - W'‖ :=
  nuclearNorm_sub_le_of_hasFDerivAt_le (truncGaussLipschitzConst_nonneg B D S)
    (fun Z ↦ hasFDerivAt_truncGaussScoreFormula hA_bdd hA_meas hA_pos hS φ Z s a)
    (fun Z U ↦ nuclearNorm_truncGaussScoreDerivCLM_le hA_bdd hA_meas hA_pos S φ Z s hφ hD U) W W'

/-- Specialization of `nuclearNorm_truncGaussScore_sub_le` to `D = Metric.diam A`. -/
theorem nuclearNorm_truncGaussScore_sub_le_diam [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) (W W' : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι)
    {B : ℝ} (hφ : ‖φ s‖ ≤ B) :
    (truncGaussScoreFormula A S φ W s a - truncGaussScoreFormula A S φ W' s a).nuclearNorm ≤
      truncGaussLipschitzConst B (Metric.diam A) S * ‖W - W'‖ :=
  nuclearNorm_truncGaussScore_sub_le hA_bdd hA_meas hA_pos hS φ W W' s a hφ fun x hx y hy ↦ by
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hA_bdd hx hy

/-- **Global nuclear-to-operator Lipschitz continuity for the truncated Gaussian policy score**:
for all parameter matrices `W, W'`, state `s` with `‖φ s‖ ≤ B`, and supported action `a ∈ A`,
$\lVert S_W(s, a) - S_{W'}(s, a) \rVert_* \le L_\pi \lVert W - W' \rVert_{\mathrm{op}}$. -/
theorem nuclearNorm_policyScore_truncGauss_sub_le [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) (W W' : Matrix ι κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ A) {B D : ℝ} (hφ : ‖φ s‖ ≤ B)
    (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) :
    (policyScore (truncGaussPolicyDensity A S φ) W s a -
        policyScore (truncGaussPolicyDensity A S φ) W' s a).nuclearNorm ≤
      truncGaussLipschitzConst B D S * ‖W - W'‖ := by
  rw [policyScore_truncGaussPolicyDensity hA_bdd hA_meas hA_pos hS φ W s ha,
    policyScore_truncGaussPolicyDensity hA_bdd hA_meas hA_pos hS φ W' s ha]
  exact nuclearNorm_truncGaussScore_sub_le hA_bdd hA_meas hA_pos hS φ W W' s a hφ hD

/-- Specialization of `nuclearNorm_policyScore_truncGauss_sub_le` to `D = Metric.diam A`. -/
theorem nuclearNorm_policyScore_truncGauss_sub_le_diam [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) (W W' : Matrix ι κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ A) {B : ℝ} (hφ : ‖φ s‖ ≤ B) :
    (policyScore (truncGaussPolicyDensity A S φ) W s a -
        policyScore (truncGaussPolicyDensity A S φ) W' s a).nuclearNorm ≤
      truncGaussLipschitzConst B (Metric.diam A) S * ‖W - W'‖ := by
  rw [policyScore_truncGaussPolicyDensity hA_bdd hA_meas hA_pos hS φ W s ha,
    policyScore_truncGaussPolicyDensity hA_bdd hA_meas hA_pos hS φ W' s ha]
  exact nuclearNorm_truncGaussScore_sub_le_diam hA_bdd hA_meas hA_pos hS φ W W' s a hφ

/-- The truncated Gaussian policy satisfies `HasScoreLipschitz` with
`truncGaussLipschitzConst B D S`. -/
theorem hasScoreLipschitz_truncGauss [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef) (φ : S_state → EuclideanSpace ℝ κ)
    {B D : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) :
    HasScoreLipschitz (policyScore (truncGaussPolicyDensity A S φ)) A
      (truncGaussLipschitzConst B D S) :=
  fun W W' s _ ha ↦
    nuclearNorm_policyScore_truncGauss_sub_le hA_bdd hA_meas hA_pos hS φ W W' s ha (hφ s) hD

/-- Specialization of `hasScoreLipschitz_truncGauss` to `D = Metric.diam A`. -/
theorem hasScoreLipschitz_truncGauss_diam [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef) (φ : S_state → EuclideanSpace ℝ κ)
    {B : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) :
    HasScoreLipschitz (policyScore (truncGaussPolicyDensity A S φ)) A
      (truncGaussLipschitzConst B (Metric.diam A) S) :=
  fun W W' s _ ha ↦
    nuclearNorm_policyScore_truncGauss_sub_le_diam hA_bdd hA_meas hA_pos hS φ W W' s ha (hφ s)

/-- **Combined score regularity (`SatisfiesScoreRegularity`) for the linear-mean truncated
Gaussian policy** with general diameter upper bound `D`. -/
theorem satisfiesScoreRegularity_truncGauss [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) {B D : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B)
    (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D) :
    SatisfiesScoreRegularity (policyScore (truncGaussPolicyDensity A S φ)) A
      (truncGaussRadius B D S) (truncGaussLipschitzConst B D S) :=
  ⟨hasUniformScoreBound_truncGauss hA_bdd hA_meas hA_pos hS φ hφ hD,
    hasScoreLipschitz_truncGauss hA_bdd hA_meas hA_pos hS φ hφ hD⟩

/-- **Combined score regularity (`SatisfiesScoreRegularity`) for the linear-mean truncated
Gaussian policy** with `D = Metric.diam A`. -/
theorem satisfiesScoreRegularity_truncGauss_diam [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (φ : S_state → EuclideanSpace ℝ κ) {B : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) :
    SatisfiesScoreRegularity (policyScore (truncGaussPolicyDensity A S φ)) A
      (truncGaussRadius B (Metric.diam A) S) (truncGaussLipschitzConst B (Metric.diam A) S) :=
  ⟨hasUniformScoreBound_truncGauss_diam hA_bdd hA_meas hA_pos hS φ hφ,
    hasScoreLipschitz_truncGauss_diam hA_bdd hA_meas hA_pos hS φ hφ⟩

/-- **Complete three-part statement of uniform score boundedness and global score Lipschitz
continuity for the linear-mean truncated Gaussian policy** with general diameter bound `D`:
for all parameters `W, W'`, state `s`, and supported action `a ∈ A`,
1. $S_W(s, a) = \Sigma^{-1}(a - m(\mu_W(s)))\phi(s)^\top$,
2. $\lVert S_W(s, a) \rVert_* \le B D \lVert \Sigma^{-1} \rVert_{\mathrm{op}}$, and
3. $\lVert S_W(s, a) - S_{W'}(s, a) \rVert_* \le
   \frac{B^2 D^2}{4}\lVert \Sigma^{-1} \rVert_{\mathrm{op}}^2
   \lVert W - W' \rVert_{\mathrm{op}}$. -/
theorem truncGauss_score_regularity [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef) (φ : S_state → EuclideanSpace ℝ κ)
    {B D : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) (hD : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ D)
    (W W' : Matrix ι κ ℝ) (s : S_state) {a : EuclideanSpace ℝ ι} (ha : a ∈ A) :
    policyScore (truncGaussPolicyDensity A S φ) W s a =
        rankOneMatrix
          (S⁻¹.toEuclideanLin (a - truncGaussMean A S (truncGaussLinearMean φ W s))) (φ s) ∧
      (policyScore (truncGaussPolicyDensity A S φ) W s a).nuclearNorm ≤
        truncGaussRadius B D S ∧
      (policyScore (truncGaussPolicyDensity A S φ) W s a -
          policyScore (truncGaussPolicyDensity A S φ) W' s a).nuclearNorm ≤
        truncGaussLipschitzConst B D S * ‖W - W'‖ :=
  ⟨policyScore_truncGaussPolicyDensity hA_bdd hA_meas hA_pos hS φ W s ha,
    nuclearNorm_policyScore_truncGauss_le hA_bdd hA_meas hA_pos hS φ W s ha (hφ s) hD,
    nuclearNorm_policyScore_truncGauss_sub_le hA_bdd hA_meas hA_pos hS φ W W' s ha (hφ s) hD⟩

/-- Specialization of `truncGauss_score_regularity` to `D = Metric.diam A`. -/
theorem truncGauss_score_regularity_diam [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Set (EuclideanSpace ℝ ι)} (hA_bdd : Bornology.IsBounded A) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < volume A) {S : Matrix ι ι ℝ} (hS : S.PosDef) (φ : S_state → EuclideanSpace ℝ κ)
    {B : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) (W W' : Matrix ι κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ ι} (ha : a ∈ A) :
    policyScore (truncGaussPolicyDensity A S φ) W s a =
        rankOneMatrix
          (S⁻¹.toEuclideanLin (a - truncGaussMean A S (truncGaussLinearMean φ W s))) (φ s) ∧
      (policyScore (truncGaussPolicyDensity A S φ) W s a).nuclearNorm ≤
        truncGaussRadius B (Metric.diam A) S ∧
      (policyScore (truncGaussPolicyDensity A S φ) W s a -
          policyScore (truncGaussPolicyDensity A S φ) W' s a).nuclearNorm ≤
        truncGaussLipschitzConst B (Metric.diam A) S * ‖W - W'‖ :=
  ⟨policyScore_truncGaussPolicyDensity hA_bdd hA_meas hA_pos hS φ W s ha,
    nuclearNorm_policyScore_truncGauss_le_diam hA_bdd hA_meas hA_pos hS φ W s ha (hφ s),
    nuclearNorm_policyScore_truncGauss_sub_le_diam hA_bdd hA_meas hA_pos hS φ W W' s ha (hφ s)⟩

end ScoreRegularity

/-! ### 4. Scalar Interval Specialization -/

section ScalarSpecialization

variable {S_state κ : Type*}

/-- The one-dimensional interval support set
$\mathcal{A} = [\ell, u] \subset \mathbb{R} \cong
\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 1)$. -/
def scalarIntervalSupport (ℓ u : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc ℓ u}

/-- Definitional expansion of `scalarIntervalSupport`. -/
theorem scalarIntervalSupport_def (ℓ u : ℝ) :
    scalarIntervalSupport ℓ u = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc ℓ u} := rfl

/-- Membership characterization for `scalarIntervalSupport ℓ u`. -/
@[simp, grind =] theorem mem_scalarIntervalSupport_iff (ℓ u : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ scalarIntervalSupport ℓ u ↔ x 0 ∈ Set.Icc ℓ u := Iff.rfl

private theorem norm_fin_one_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]
  exact (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0))).mp hsq

/-- For any `x, y ∈ scalarIntervalSupport ℓ u`, their Euclidean distance is at most `u - ℓ`. -/
theorem norm_sub_le_of_mem_scalarIntervalSupport {ℓ u : ℝ} {x y : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ scalarIntervalSupport ℓ u) (hy : y ∈ scalarIntervalSupport ℓ u) :
    ‖x - y‖ ≤ u - ℓ := by
  rw [norm_fin_one_eq_abs, PiLp.sub_apply, abs_le]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- The interval support `scalarIntervalSupport ℓ u` is bounded. -/
theorem isBounded_scalarIntervalSupport (ℓ u : ℝ) :
    Bornology.IsBounded (scalarIntervalSupport ℓ u) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
  refine ⟨max |ℓ| |u|, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_fin_one_eq_abs, abs_le]
  have hℓ : -max |ℓ| |u| ≤ ℓ := by linarith [neg_abs_le ℓ, le_max_left |ℓ| |u|]
  have hu : u ≤ max |ℓ| |u| := (le_abs_self u).trans (le_max_right |ℓ| |u|)
  exact ⟨hℓ.trans hx.1, hx.2.trans hu⟩

/-- The interval support `scalarIntervalSupport ℓ u` is Lebesgue measurable. -/
theorem measurableSet_scalarIntervalSupport (ℓ u : ℝ) :
    MeasurableSet (scalarIntervalSupport ℓ u) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))
  exact measurableSet_Icc.preimage hcont.measurable

/-- The Euclidean diameter of `scalarIntervalSupport ℓ u` equals `u - ℓ` whenever `ℓ ≤ u`. -/
theorem diam_scalarIntervalSupport {ℓ u : ℝ} (hℓu : ℓ ≤ u) :
    Metric.diam (scalarIntervalSupport ℓ u) = u - ℓ := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hℓu) fun x hx y hy ↦ by
      rw [dist_eq_norm]; exact norm_sub_le_of_mem_scalarIntervalSupport hx hy) ?_
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 ℓ
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 u
  have hx₀ : x₀ ∈ scalarIntervalSupport ℓ u := by simp [x₀, hℓu]
  have hx₁ : x₁ ∈ scalarIntervalSupport ℓ u := by simp [x₁, hℓu]
  have hdist : dist x₁ x₀ = u - ℓ := by
    rw [dist_eq_norm, norm_fin_one_eq_abs]; simp [x₀, x₁, abs_of_nonneg (sub_nonneg.mpr hℓu)]
  rw [← hdist]
  exact Metric.dist_le_diam_of_mem (isBounded_scalarIntervalSupport ℓ u) hx₁ hx₀

/-- The Lebesgue measure of `scalarIntervalSupport ℓ u` equals `ENNReal.ofReal (u - ℓ)`. -/
theorem volume_scalarIntervalSupport (ℓ u : ℝ) :
    volume (scalarIntervalSupport ℓ u) = ENNReal.ofReal (u - ℓ) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 1)
  have hpre : (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ⁻¹' (scalarIntervalSupport ℓ u) =
      Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc ℓ u) := by
    ext x; change x 0 ∈ Set.Icc ℓ u ↔ x ∈ Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc ℓ u)
    simp only [mem_univ_pi, Fin.forall_fin_one]
  rw [← hmp.measure_preimage (measurableSet_scalarIntervalSupport ℓ u).nullMeasurableSet,
    hpre, volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

/-- Whenever `ℓ < u`, `scalarIntervalSupport ℓ u` has strictly positive Lebesgue measure. -/
theorem volume_scalarIntervalSupport_pos {ℓ u : ℝ} (hℓu : ℓ < u) :
    0 < volume (scalarIntervalSupport ℓ u) := by
  rw [volume_scalarIntervalSupport]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hℓu)

/-- The `1 × 1` scalar variance matrix $\Sigma = \mathrm{diag}(\sigma^2)$. -/
def scalarVarMatrix (σ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.diagonal (fun _ : Fin 1 ↦ σ ^ 2)

/-- Definitional expansion of `scalarVarMatrix`. -/
theorem scalarVarMatrix_def (σ : ℝ) :
    scalarVarMatrix σ = Matrix.diagonal (fun _ : Fin 1 ↦ σ ^ 2) := rfl

/-- Entrywise evaluation of `scalarVarMatrix σ`. -/
@[simp, grind =] theorem scalarVarMatrix_apply (σ : ℝ) (i j : Fin 1) :
    scalarVarMatrix σ i j = σ ^ 2 := by rw [Fin.eq_zero i, Fin.eq_zero j]; rfl

/-- For `σ ≠ 0`, `scalarVarMatrix σ` is positive definite. -/
theorem posDef_scalarVarMatrix {σ : ℝ} (hσ : σ ≠ 0) : (scalarVarMatrix σ).PosDef := by
  rw [scalarVarMatrix_def, Matrix.posDef_diagonal_iff]; intro _; exact sq_pos_of_ne_zero hσ

/-- Entrywise evaluation of `(scalarVarMatrix σ)⁻¹`. -/
@[simp, grind =] theorem inv_scalarVarMatrix_apply (σ : ℝ) (i j : Fin 1) :
    (scalarVarMatrix σ)⁻¹ i j = (σ ^ 2)⁻¹ := by
  rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
  simp [Ring.inverse_eq_inv]

/-- Inverse of `scalarVarMatrix σ`. -/
theorem inv_scalarVarMatrix (σ : ℝ) :
    (scalarVarMatrix σ)⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ (σ ^ 2)⁻¹) := by
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, inv_scalarVarMatrix_apply, Matrix.diagonal_apply_eq]

/-- Action of `(scalarVarMatrix σ)⁻¹.toEuclideanLin` on `v : EuclideanSpace ℝ (Fin 1)`. -/
theorem inv_scalarVarMatrix_toEuclideanLin_apply (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    (scalarVarMatrix σ)⁻¹.toEuclideanLin v i = v 0 / σ ^ 2 := by
  rw [Fin.eq_zero i]; simp [Matrix.toLpLin_apply, div_eq_inv_mul]

/-- The spectral operator norm of `(scalarVarMatrix σ)⁻¹` equals `(σ ^ 2)⁻¹ = 1 / σ ^ 2`. -/
theorem l2_opNorm_inv_scalarVarMatrix (σ : ℝ) : ‖(scalarVarMatrix σ)⁻¹‖ = (σ ^ 2)⁻¹ := by
  rw [l2_opNorm_fin_one_eq_abs, inv_scalarVarMatrix_apply,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg σ))]

/-- For a row parameter matrix `W : Matrix (Fin 1) κ ℝ`, the `0`-th coordinate of
`truncGaussLinearMean φ W s` equals the inner product `⟪rowVec W, φ s⟫`. -/
theorem truncGaussLinearMean_scalar_zero [Fintype κ] [DecidableEq κ]
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix (Fin 1) κ ℝ) (s : S_state) :
    truncGaussLinearMean φ W s 0 = ⟪rowVec W, φ s⟫ := by
  simp [truncGaussLinearMean_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]

/-- **Scalar policy score formula**: for `A = scalarIntervalSupport ℓ u` with `ℓ < u` and
`S = scalarVarMatrix σ` with `σ ≠ 0`, at any `a ∈ scalarIntervalSupport ℓ u`,
$S_W(s, a) = \frac{a - m_\sigma(\mu_W(s))}{\sigma^2} e_0 \phi(s)^\top$. -/
theorem policyScore_scalar_truncGauss [Fintype κ] [DecidableEq κ] {ℓ u σ : ℝ} (hℓu : ℓ < u)
    (hσ : σ ≠ 0) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix (Fin 1) κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ (Fin 1)} (ha : a ∈ scalarIntervalSupport ℓ u) :
    policyScore
        (truncGaussPolicyDensity (scalarIntervalSupport ℓ u) (scalarVarMatrix σ) φ) W s a =
      ((a 0 - truncGaussMean (scalarIntervalSupport ℓ u) (scalarVarMatrix σ)
          (truncGaussLinearMean φ W s) 0) / σ ^ 2) •
        rankOneMatrix (EuclideanSpace.single 0 (1 : ℝ)) (φ s) := by
  rw [policyScore_truncGaussPolicyDensity (isBounded_scalarIntervalSupport ℓ u)
    (measurableSet_scalarIntervalSupport ℓ u) (volume_scalarIntervalSupport_pos hℓu)
    (posDef_scalarVarMatrix hσ) φ W s ha, truncGaussScoreFormula_def]
  ext i j; rw [Fin.eq_zero i]; simp [rankOneMatrix_apply, div_eq_inv_mul, mul_sub]

/-- Row-vector form of the scalar truncated Gaussian policy score:
$\mathrm{rowVec}(S_W(s, a)) = \frac{a - m_\sigma(\mu_W(s))}{\sigma^2} \phi(s)$. -/
theorem rowVec_policyScore_scalar_truncGauss [Fintype κ] [DecidableEq κ] {ℓ u σ : ℝ} (hℓu : ℓ < u)
    (hσ : σ ≠ 0) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix (Fin 1) κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ (Fin 1)} (ha : a ∈ scalarIntervalSupport ℓ u) :
    rowVec (policyScore
        (truncGaussPolicyDensity (scalarIntervalSupport ℓ u) (scalarVarMatrix σ) φ) W s a) =
      ((a 0 - truncGaussMean (scalarIntervalSupport ℓ u) (scalarVarMatrix σ)
          (truncGaussLinearMean φ W s) 0) / σ ^ 2) • φ s := by
  rw [policyScore_scalar_truncGauss hℓu hσ φ W s ha]
  ext j; simp [rowVec_apply, rankOneMatrix_apply]

/-- The one-dimensional scalar truncated Gaussian mean function
$m_\sigma(\mu) := \mathbb{E}_\mu[X]$ on $[\ell, u]$. -/
noncomputable def scalarTruncGaussMean (ℓ u σ μ : ℝ) : ℝ :=
  truncGaussMean (scalarIntervalSupport ℓ u) (scalarVarMatrix σ) (EuclideanSpace.single 0 μ) 0

/-- Definitional expansion of `scalarTruncGaussMean`. -/
theorem scalarTruncGaussMean_def (ℓ u σ μ : ℝ) :
    scalarTruncGaussMean ℓ u σ μ =
      truncGaussMean (scalarIntervalSupport ℓ u) (scalarVarMatrix σ)
        (EuclideanSpace.single 0 μ) 0 := rfl

/-- The one-dimensional scalar truncated Gaussian variance
$\mathrm{Var}_\mu(X) := C(\mu)_{0, 0} =
\int \pi_\mu(x)(x_0 - m_\sigma(\mu))^2\,dx$ on $[\ell, u]$. -/
noncomputable def scalarTruncGaussVar (ℓ u σ μ : ℝ) : ℝ :=
  truncGaussCov (scalarIntervalSupport ℓ u) (scalarVarMatrix σ) (EuclideanSpace.single 0 μ) 0 0

/-- Definitional expansion of `scalarTruncGaussVar`. -/
theorem scalarTruncGaussVar_def (ℓ u σ μ : ℝ) :
    scalarTruncGaussVar ℓ u σ μ =
      truncGaussCov (scalarIntervalSupport ℓ u) (scalarVarMatrix σ)
        (EuclideanSpace.single 0 μ) 0 0 := rfl

/-- Integral representation of `scalarTruncGaussVar`:
$\mathrm{Var}_\mu(X) = \int \pi_\mu(x) (x_0 - m_\sigma(\mu))^2\,dx$. -/
theorem scalarTruncGaussVar_eq_integral (ℓ u σ μ : ℝ) :
    scalarTruncGaussVar ℓ u σ μ =
      ∫ x, truncGaussDensity (scalarIntervalSupport ℓ u) (scalarVarMatrix σ)
        (EuclideanSpace.single 0 μ) x * (x 0 - scalarTruncGaussMean ℓ u σ μ) ^ 2 := by
  simp [scalarTruncGaussVar_def, scalarTruncGaussMean_def, truncGaussCov_apply, sq]

/-- **Scalar truncated-mean derivative identity**:
for `ℓ < u` and `σ ≠ 0`, $\frac{d m_\sigma(\mu)}{d\mu} = \frac{\mathrm{Var}_\mu(X)}{\sigma^2}$. -/
theorem hasDerivAt_scalarTruncGaussMean {ℓ u σ : ℝ} (hℓu : ℓ < u) (hσ : σ ≠ 0) (μ : ℝ) :
    HasDerivAt (scalarTruncGaussMean ℓ u σ) (scalarTruncGaussVar ℓ u σ μ / σ ^ 2) μ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have h_emb : HasDerivAt (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) e₀ μ := by
    have heq : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) = fun t : ℝ ↦ t • e₀ := by
      ext t i; rw [Fin.eq_zero i]; simp [e₀]
    rw [heq]; simpa using (hasDerivAt_id μ).smul_const e₀
  have h_mean := hasFDerivAt_truncGaussMean (isBounded_scalarIntervalSupport ℓ u)
    (measurableSet_scalarIntervalSupport ℓ u) (volume_scalarIntervalSupport_pos hℓu)
    (posDef_scalarVarMatrix hσ) (EuclideanSpace.single 0 μ)
  have h_comp : HasDerivAt
      (fun t : ℝ ↦ truncGaussMean (scalarIntervalSupport ℓ u) (scalarVarMatrix σ)
        (EuclideanSpace.single 0 t))
      ((Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)
        (truncGaussCov (scalarIntervalSupport ℓ u) (scalarVarMatrix σ)
          (EuclideanSpace.single 0 μ) * (scalarVarMatrix σ)⁻¹)) e₀) μ :=
    h_mean.comp_hasDerivAt μ h_emb
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
  have h_proj := proj₀.hasFDerivAt.comp_hasDerivAt μ h_comp
  refine h_proj.congr_deriv ?_
  change ((truncGaussCov (scalarIntervalSupport ℓ u) (scalarVarMatrix σ)
      (EuclideanSpace.single 0 μ) * (scalarVarMatrix σ)⁻¹).toEuclideanLin e₀) 0 =
    scalarTruncGaussVar ℓ u σ μ / σ ^ 2
  simp [e₀, scalarTruncGaussVar_def, Matrix.toLpLin_apply, div_eq_mul_inv]

/-- `deriv` form of the scalar truncated-mean derivative identity:
$\frac{d m_\sigma(\mu)}{d\mu} = \frac{\mathrm{Var}_\mu(X)}{\sigma^2}$. -/
theorem deriv_scalarTruncGaussMean {ℓ u σ : ℝ} (hℓu : ℓ < u) (hσ : σ ≠ 0) (μ : ℝ) :
    deriv (scalarTruncGaussMean ℓ u σ) μ = scalarTruncGaussVar ℓ u σ μ / σ ^ 2 :=
  (hasDerivAt_scalarTruncGaussMean hℓu hσ μ).deriv

/-- **Scalar uniform score bound constant**:
for `A = scalarIntervalSupport ℓ u` with `ℓ ≤ u` and `S = scalarVarMatrix σ`,
$R_\pi = \frac{B(u - \ell)}{\sigma^2}$. -/
theorem truncGaussRadius_scalar {B ℓ u : ℝ} (hℓu : ℓ ≤ u) (σ : ℝ) :
    truncGaussRadius B (Metric.diam (scalarIntervalSupport ℓ u)) (scalarVarMatrix σ) =
      B * (u - ℓ) / σ ^ 2 := by
  rw [truncGaussRadius_def, diam_scalarIntervalSupport hℓu, l2_opNorm_inv_scalarVarMatrix,
    div_eq_mul_inv]

/-- **Scalar global score Lipschitz constant**:
for `A = scalarIntervalSupport ℓ u` with `ℓ ≤ u` and `S = scalarVarMatrix σ`,
$L_\pi = \frac{B^2 (u - \ell)^2}{4\sigma^4}$. -/
theorem truncGaussLipschitzConst_scalar {B ℓ u : ℝ} (hℓu : ℓ ≤ u) (σ : ℝ) :
    truncGaussLipschitzConst B (Metric.diam (scalarIntervalSupport ℓ u)) (scalarVarMatrix σ) =
      B ^ 2 * (u - ℓ) ^ 2 / (4 * σ ^ 4) := by
  rw [truncGaussLipschitzConst_def, diam_scalarIntervalSupport hℓu,
    l2_opNorm_inv_scalarVarMatrix]; ring

/-- **Score regularity for the scalar truncated Gaussian policy on $[\ell, u]$**:
for `ℓ < u`, `σ ≠ 0`, and `∀ s, ‖φ s‖ ≤ B`, the scalar truncated Gaussian policy satisfies
`SatisfiesScoreRegularity` with constants $R_\pi = \frac{B(u - \ell)}{\sigma^2}$ and
$L_\pi = \frac{B^2(u - \ell)^2}{4\sigma^4}$. -/
theorem satisfiesScoreRegularity_scalar_truncGauss [Fintype κ] [DecidableEq κ]
    {B ℓ u σ : ℝ} (hℓu : ℓ < u) (hσ : σ ≠ 0) (φ : S_state → EuclideanSpace ℝ κ)
    (hφ : ∀ s, ‖φ s‖ ≤ B) :
    SatisfiesScoreRegularity
      (policyScore (truncGaussPolicyDensity (scalarIntervalSupport ℓ u) (scalarVarMatrix σ) φ))
      (scalarIntervalSupport ℓ u) (B * (u - ℓ) / σ ^ 2) (B ^ 2 * (u - ℓ) ^ 2 / (4 * σ ^ 4)) := by
  rw [← truncGaussRadius_scalar hℓu.le σ, ← truncGaussLipschitzConst_scalar hℓu.le σ]
  exact satisfiesScoreRegularity_truncGauss_diam (isBounded_scalarIntervalSupport ℓ u)
    (measurableSet_scalarIntervalSupport ℓ u) (volume_scalarIntervalSupport_pos hℓu)
    (posDef_scalarVarMatrix hσ) φ hφ

/-- **Unit-interval $[-1, 1]$ and $B \le 1$ scalar specialization**:
when $\mathcal{A} = [-1, 1]$, $\sigma \ne 0$, and $\sup_s \lVert \phi(s) \rVert_2 \le B \le 1$,
the scalar truncated Gaussian policy satisfies `SatisfiesScoreRegularity` with
$R_\pi = \frac{2}{\sigma^2}$ and $L_\pi = \frac{1}{\sigma^4}$. -/
theorem satisfiesScoreRegularity_scalar_unitInterval_truncGauss [Fintype κ] [DecidableEq κ]
    {B σ : ℝ} (hB : B ≤ 1) (hσ : σ ≠ 0) (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B) :
    SatisfiesScoreRegularity
      (policyScore
        (truncGaussPolicyDensity (scalarIntervalSupport (-1) 1) (scalarVarMatrix σ) φ))
      (scalarIntervalSupport (-1) 1) (2 / σ ^ 2) (1 / σ ^ 4) := by
  have hφ1 : ∀ s, ‖φ s‖ ≤ 1 := fun s ↦ (hφ s).trans hB
  have hreg := satisfiesScoreRegularity_scalar_truncGauss (by norm_num : (-1 : ℝ) < 1) hσ φ hφ1
  convert hreg using 1 <;> ring

/-- Row-vector Euclidean norm form of the unit-interval $[-1, 1]$ uniform score bound:
$\lVert \mathrm{rowVec}(S_W(s, a)) \rVert_2 \le \frac{2}{\sigma^2}$. -/
theorem norm_rowVec_policyScore_scalar_unitInterval_le [Fintype κ] [DecidableEq κ]
    {B σ : ℝ} (hB : B ≤ 1) (hσ : σ ≠ 0) (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B)
    (W : Matrix (Fin 1) κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ (Fin 1)} (ha : a ∈ scalarIntervalSupport (-1) 1) :
    ‖rowVec (policyScore
        (truncGaussPolicyDensity (scalarIntervalSupport (-1) 1) (scalarVarMatrix σ) φ)
        W s a)‖ ≤ 2 / σ ^ 2 := by
  rw [← nuclearNorm_row_eq_norm]
  exact (satisfiesScoreRegularity_scalar_unitInterval_truncGauss hB hσ φ hφ).1 W s a ha

/-- Row-vector Euclidean norm form of the unit-interval $[-1, 1]$ global score Lipschitz bound:
$\lVert \mathrm{rowVec}(S_W(s, a) - S_{W'}(s, a)) \rVert_2 \le
\frac{1}{\sigma^4} \lVert \mathrm{rowVec}(W - W') \rVert_2$. -/
theorem norm_rowVec_policyScore_scalar_unitInterval_sub_le [Fintype κ] [DecidableEq κ]
    {B σ : ℝ} (hB : B ≤ 1) (hσ : σ ≠ 0) (φ : S_state → EuclideanSpace ℝ κ) (hφ : ∀ s, ‖φ s‖ ≤ B)
    (W W' : Matrix (Fin 1) κ ℝ) (s : S_state)
    {a : EuclideanSpace ℝ (Fin 1)} (ha : a ∈ scalarIntervalSupport (-1) 1) :
    ‖rowVec (policyScore
          (truncGaussPolicyDensity (scalarIntervalSupport (-1) 1) (scalarVarMatrix σ) φ) W s a -
        policyScore
          (truncGaussPolicyDensity (scalarIntervalSupport (-1) 1) (scalarVarMatrix σ) φ)
          W' s a)‖ ≤
      (1 / σ ^ 4) * ‖rowVec (W - W')‖ := by
  rw [← nuclearNorm_row_eq_norm, ← l2_opNorm_row_eq_norm]
  exact (satisfiesScoreRegularity_scalar_unitInterval_truncGauss hB hσ φ hφ).2 W W' s a ha

end ScalarSpecialization

end Papers.arxiv_2610_15690
