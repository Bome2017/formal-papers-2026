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

public import Papers.arxiv_2610_15690.Regularity
public import Mathlib.Probability.Distributions.Cauchy

/-!
# Product Cauchy Policies with a Linear Location: Uniform Score Bounds and Lipschitz Continuity

This module formalizes Section 3 of Yanjie Dong, *"Notes on Uniform Policy Score Bounds and
Lipschitz Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and Softmax Policies"*
(`arXiv:2610.15690v1`), establishing the explicit rank-one score formula, uniform nuclear-norm
score bound, and global nuclear-to-operator score Lipschitz continuity for fixed-scale product
Cauchy policies with a linear location parameter `\mu_W(s) = W \phi(s)`.

## Main declarations

- **One-dimensional Cauchy factor and product Cauchy policy density**:
  `cauchyFactor` (`_def`, `_pos`, `_nonneg`, `_ne_zero`, `cauchyFactor_eq_cauchyPDFReal`,
  `integral_cauchyFactor_eq_one`), `productCauchyDensity` (`_def`, `_pos`, `_nonneg`, `_ne_zero`,
  `productCauchyDensity_eq_prod_cauchyPDFReal`, `log_productCauchyDensity`).
- **Coordinate location-score component, uniform bounds, and derivatives**:
  `cauchyLocationScore` (`_def`), `two_mul_abs_le_sq_add_sq`, `abs_cauchyLocationScore_le`,
  `sq_cauchyLocationScore_le`, `hasDerivAt_cauchyFactor`, `hasDerivAt_log_cauchyFactor`,
  `deriv_log_cauchyFactor`, `hasDerivAt_cauchyLocationScore`, `deriv_cauchyLocationScore`,
  `abs_deriv_cauchyLocationScore_le_inv_sum`, `abs_deriv_cauchyLocationScore_le`.
- **Product Cauchy score matrix, Fréchet derivative, and regularity theorem**:
  `productCauchyScoreVec` (`_def`, `_apply`, `norm_productCauchyScoreVec_le`),
  `productCauchyScoreFormula` (`_def`, `_apply`), `hasEuclideanGradAt_log_prod_cauchyFactor`,
  `hasFrobeniusGradAt_log_productCauchyDensity`, `policyScore_productCauchyDensity`,
  `productCauchyRadius` (`_def`, `_nonneg`), `minScaleSq` (`_def`, `_le`, `_pos`),
  `productCauchyLipschitzConst` (`_def`, `_nonneg`), `nuclearNorm_productCauchyScore_le`,
  `nuclearNorm_policyScore_productCauchy_le`, `productCauchyScoreDerivVec`,
  `productCauchyScoreFDerivCLM`, `hasFDerivAt_productCauchyScoreFormula`,
  `nuclearNorm_productCauchyScoreFDeriv_le_norm_apply`,
  `nuclearNorm_fderiv_productCauchyScoreFormula_le`, `nuclearNorm_productCauchyScore_sub_le`,
  `nuclearNorm_policyScore_productCauchy_sub_le`, `hasUniformScoreBound_productCauchy`,
  `hasScoreLipschitz_productCauchy`, `satisfiesScoreRegularity_productCauchy`,
  `productCauchy_score_regularity`.
- **Scalar-action and common-scale specializations**:
  `productCauchyRadius_fin_one`, `minScaleSq_const`, `productCauchyLipschitzConst_const`,
  `productCauchyLipschitzConst_fin_one`, `toEuclideanLin_fin_one_apply_zero`,
  `productCauchyScoreFormula_fin_one_apply`, `rowVec_policyScore_productCauchy_fin_one`,
  `satisfiesScoreRegularity_productCauchy_fin_one`, `productCauchy_fin_one_score_regularity`,
  `productCauchyRadius_const`, `satisfiesScoreRegularity_productCauchy_const`,
  `productCauchy_const_score_regularity`.

## Source correspondence

- Section 3 (`\section{Product Cauchy with a linear location}`, lines 289–381):
  - Product Cauchy policy density (`\label{eq:cauchy-density}`, Equation (17)):
    `cauchyFactor`, `productCauchyDensity`, `cauchyFactor_eq_cauchyPDFReal`,
    `productCauchyDensity_eq_prod_cauchyPDFReal`.
  - Score matrix formula (`\label{eq:cauchy-score}`, Equation (18)):
    `cauchyLocationScore`, `productCauchyScoreVec`, `productCauchyScoreFormula`,
    `hasFrobeniusGradAt_log_productCauchyDensity`, `policyScore_productCauchyDensity`.
  - Regularity constants (`\label{eq:cauchy-constants}`, Equation (19)):
    `productCauchyRadius`, `minScaleSq`, `productCauchyLipschitzConst`.
  - Coordinate location-score derivative and magnitude bounds (`\label{eq:cauchy-derivative}`,
    Equation (20), lines 335–342): `hasDerivAt_cauchyLocationScore`, `deriv_cauchyLocationScore`,
    `abs_deriv_cauchyLocationScore_le_inv_sum`, `abs_deriv_cauchyLocationScore_le`.
  - Fréchet derivative of the score matrix and nuclear-norm derivative bound (lines 343–355):
    `productCauchyScoreDerivVec`, `productCauchyScoreFDerivCLM`,
    `hasFDerivAt_productCauchyScoreFormula`, `nuclearNorm_productCauchyScoreFDeriv_le_norm_apply`,
    `nuclearNorm_fderiv_productCauchyScoreFormula_le`.
  - Proposition 2 (`\label{prop:cauchy}`, lines 304–356):
    `nuclearNorm_productCauchyScore_le`, `nuclearNorm_policyScore_productCauchy_le`,
    `nuclearNorm_productCauchyScore_sub_le`, `nuclearNorm_policyScore_productCauchy_sub_le`,
    `hasUniformScoreBound_productCauchy`, `hasScoreLipschitz_productCauchy`,
    `satisfiesScoreRegularity_productCauchy`, `productCauchy_score_regularity`.
  - Scalar-action specialization (lines 358–365):
    `productCauchyRadius_fin_one`, `productCauchyLipschitzConst_fin_one`,
    `productCauchyScoreFormula_fin_one_apply`, `rowVec_policyScore_productCauchy_fin_one`,
    `satisfiesScoreRegularity_productCauchy_fin_one`, `productCauchy_fin_one_score_regularity`.
  - Common-scale specialization (lines 367–369):
    `productCauchyRadius_const`, `minScaleSq_const`, `productCauchyLipschitzConst_const`,
    `satisfiesScoreRegularity_productCauchy_const`, `productCauchy_const_score_regularity`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2610_15690

/-! ### 1. One-Dimensional Cauchy Factor and Product Cauchy Policy Density -/

section CauchyDensity

variable {S_state ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- One-dimensional location–scale Cauchy probability density factor
`\gamma_i / (\pi (\gamma_i^2 + (a_i - \mu_i)^2))` at action coordinate `a_i`, location `\mu_i`,
and scale `\gamma_i`. -/
noncomputable def cauchyFactor (γ_i μ_i a_i : ℝ) : ℝ :=
  γ_i / (Real.pi * (γ_i ^ 2 + (a_i - μ_i) ^ 2))

/-- Definitional expansion of `cauchyFactor`. -/
theorem cauchyFactor_def (γ_i μ_i a_i : ℝ) :
    cauchyFactor γ_i μ_i a_i = γ_i / (Real.pi * (γ_i ^ 2 + (a_i - μ_i) ^ 2)) := rfl

private lemma cauchy_denom_pos {γ_i : ℝ} (hγ_i : 0 < γ_i) (μ_i a_i : ℝ) :
    0 < γ_i ^ 2 + (a_i - μ_i) ^ 2 := by positivity

private lemma cauchy_denom_ne_zero {γ_i : ℝ} (hγ_i : 0 < γ_i) (μ_i a_i : ℝ) :
    γ_i ^ 2 + (a_i - μ_i) ^ 2 ≠ 0 := (cauchy_denom_pos hγ_i μ_i a_i).ne'

/-- For positive scale `0 < γ_i`, the one-dimensional Cauchy density factor is strictly positive. -/
theorem cauchyFactor_pos {γ_i : ℝ} (hγ_i : 0 < γ_i) (μ_i a_i : ℝ) :
    0 < cauchyFactor γ_i μ_i a_i := by rw [cauchyFactor_def]; positivity

/-- For positive scale `0 < γ_i`, the one-dimensional Cauchy density factor is nonnegative. -/
theorem cauchyFactor_nonneg {γ_i : ℝ} (hγ_i : 0 < γ_i) (μ_i a_i : ℝ) :
    0 ≤ cauchyFactor γ_i μ_i a_i := (cauchyFactor_pos hγ_i μ_i a_i).le

/-- For positive scale `0 < γ_i`, the one-dimensional Cauchy density factor is nonzero. -/
theorem cauchyFactor_ne_zero {γ_i : ℝ} (hγ_i : 0 < γ_i) (μ_i a_i : ℝ) :
    cauchyFactor γ_i μ_i a_i ≠ 0 := (cauchyFactor_pos hγ_i μ_i a_i).ne'

/-- For positive scale `0 < γ_i`, `cauchyFactor γ_i μ_i a_i` coincides with Mathlib's real Cauchy
probability density `ProbabilityTheory.cauchyPDFReal`. -/
theorem cauchyFactor_eq_cauchyPDFReal {γ_i : ℝ} (hγ_i : 0 < γ_i) (μ_i a_i : ℝ) :
    cauchyFactor γ_i μ_i a_i = ProbabilityTheory.cauchyPDFReal μ_i ⟨γ_i, hγ_i.le⟩ a_i := by
  change γ_i / (Real.pi * (γ_i ^ 2 + (a_i - μ_i) ^ 2)) =
    Real.pi⁻¹ * γ_i * ((a_i - μ_i) ^ 2 + γ_i ^ 2)⁻¹
  rw [div_eq_mul_inv, mul_inv, add_comm (γ_i ^ 2)]; ring

/-- For positive scale `0 < γ_i`, the one-dimensional Cauchy density factor integrates to `1` over
`ℝ`. -/
theorem integral_cauchyFactor_eq_one {γ_i : ℝ} (hγ_i : 0 < γ_i) (μ_i : ℝ) :
    (∫ a_i : ℝ, cauchyFactor γ_i μ_i a_i) = 1 := by
  simp_rw [cauchyFactor_eq_cauchyPDFReal hγ_i μ_i]
  have hne : (⟨γ_i, hγ_i.le⟩ : NNReal) ≠ 0 := fun h ↦ hγ_i.ne' (congrArg NNReal.toReal h)
  exact ProbabilityTheory.integral_cauchyPDFReal_eq_one μ_i hne

/-- The product Cauchy policy density
`\pi_W(a \mid s) = \prod_{i} \gamma_i / (\pi (\gamma_i^2 + (a_i - (W \phi(s))_i)^2))`
with fixed coordinate scales `γ : ι → ℝ` and linear location `\mu_W(s) = W \phi(s)`. -/
noncomputable def productCauchyDensity (γ : ι → ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i : ι, cauchyFactor (γ i) (W.toEuclideanLin (φ s) i) (a i)

/-- Definitional expansion of `productCauchyDensity`. -/
theorem productCauchyDensity_def (γ : ι → ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) :
    productCauchyDensity γ φ W s a =
      ∏ i : ι, cauchyFactor (γ i) (W.toEuclideanLin (φ s) i) (a i) := rfl

/-- When all coordinate scales are positive (`∀ i, 0 < γ i`), the product Cauchy policy density is
strictly positive for every parameter matrix `W`, state `s`, and action `a`. -/
theorem productCauchyDensity_pos {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ)
    (s : S_state) (a : EuclideanSpace ℝ ι) :
    0 < productCauchyDensity γ φ W s a :=
  Finset.prod_pos fun i _ ↦ cauchyFactor_pos (hγ i) _ _

/-- When all coordinate scales are positive (`∀ i, 0 < γ i`), the product Cauchy policy density is
nonnegative. -/
theorem productCauchyDensity_nonneg {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ)
    (s : S_state) (a : EuclideanSpace ℝ ι) :
    0 ≤ productCauchyDensity γ φ W s a :=
  (productCauchyDensity_pos hγ φ W s a).le

/-- When all coordinate scales are positive (`∀ i, 0 < γ i`), the product Cauchy policy density is
nonzero. -/
theorem productCauchyDensity_ne_zero {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ)
    (s : S_state) (a : EuclideanSpace ℝ ι) :
    productCauchyDensity γ φ W s a ≠ 0 :=
  (productCauchyDensity_pos hγ φ W s a).ne'

/-- Product representation of `productCauchyDensity` in terms of Mathlib's
`ProbabilityTheory.cauchyPDFReal`. -/
theorem productCauchyDensity_eq_prod_cauchyPDFReal {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ)
    (s : S_state) (a : EuclideanSpace ℝ ι) :
    productCauchyDensity γ φ W s a =
      ∏ i : ι, ProbabilityTheory.cauchyPDFReal
        (W.toEuclideanLin (φ s) i) ⟨γ i, (hγ i).le⟩ (a i) := by
  rw [productCauchyDensity_def]
  exact Finset.prod_congr rfl fun i _ ↦ cauchyFactor_eq_cauchyPDFReal (hγ i) _ _

/-- For positive coordinate scales, the log-density of the product Cauchy policy decomposes as the
sum of the coordinate log-factors. -/
theorem log_productCauchyDensity {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ)
    (s : S_state) (a : EuclideanSpace ℝ ι) :
    Real.log (productCauchyDensity γ φ W s a) =
      ∑ i : ι, Real.log (cauchyFactor (γ i) (W.toEuclideanLin (φ s) i) (a i)) := by
  rw [productCauchyDensity_def, Real.log_prod fun i _ ↦ cauchyFactor_ne_zero (hγ i) _ _]

end CauchyDensity

/-! ### 2. Coordinate Location-Score Component, Uniform Bounds, and Derivatives -/

section CoordinateScore

/-- The scalar location-score component
`2 (a_i - \mu_i) / (\gamma_i^2 + (a_i - \mu_i)^2)` of a one-dimensional Cauchy factor with scale
`\gamma_i`, location `\mu_i`, and action coordinate `a_i`. -/
noncomputable def cauchyLocationScore (γ_i μ_i a_i : ℝ) : ℝ :=
  2 * (a_i - μ_i) / (γ_i ^ 2 + (a_i - μ_i) ^ 2)

/-- Definitional expansion of `cauchyLocationScore`. -/
theorem cauchyLocationScore_def (γ_i μ_i a_i : ℝ) :
    cauchyLocationScore γ_i μ_i a_i = 2 * (a_i - μ_i) / (γ_i ^ 2 + (a_i - μ_i) ^ 2) := rfl

/-- Elementary AM–GM inequality `2 \gamma_i |r_i| \le \gamma_i^2 + r_i^2` used to bound each
coordinate of the Cauchy location score. -/
theorem two_mul_abs_le_sq_add_sq (γ_i r_i : ℝ) :
    2 * γ_i * |r_i| ≤ γ_i ^ 2 + r_i ^ 2 := by
  linarith [sq_nonneg (γ_i - |r_i|), sq_abs r_i]

/-- Uniform coordinate magnitude bound: for `0 < γ_i`,
`|2 (a_i - \mu_i) / (\gamma_i^2 + (a_i - \mu_i)^2)| \le \gamma_i^{-1}` for all
`\mu_i, a_i \in \mathbb{R}`. -/
theorem abs_cauchyLocationScore_le {γ_i : ℝ} (hγ_i : 0 < γ_i) (μ_i a_i : ℝ) :
    |cauchyLocationScore γ_i μ_i a_i| ≤ (γ_i)⁻¹ := by
  have hden : 0 < γ_i ^ 2 + (a_i - μ_i) ^ 2 := cauchy_denom_pos hγ_i μ_i a_i
  rw [cauchyLocationScore_def, abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hden,
    div_le_iff₀ hden, inv_mul_eq_div, le_div_iff₀ hγ_i]
  calc
    2 * |a_i - μ_i| * γ_i = 2 * γ_i * |a_i - μ_i| := by ring
    _ ≤ γ_i ^ 2 + (a_i - μ_i) ^ 2 := two_mul_abs_le_sq_add_sq γ_i (a_i - μ_i)

/-- Uniform coordinate squared-score bound: for `0 < γ_i`,
`(2 (a_i - \mu_i) / (\gamma_i^2 + (a_i - \mu_i)^2))^2 \le (\gamma_i^2)^{-1}` for all
`\mu_i, a_i \in \mathbb{R}`. -/
theorem sq_cauchyLocationScore_le {γ_i : ℝ} (hγ_i : 0 < γ_i) (μ_i a_i : ℝ) :
    (cauchyLocationScore γ_i μ_i a_i) ^ 2 ≤ (γ_i ^ 2)⁻¹ := by
  have hsq : |cauchyLocationScore γ_i μ_i a_i| ^ 2 ≤ (γ_i⁻¹) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_cauchyLocationScore_le hγ_i μ_i a_i) 2
  rwa [sq_abs, inv_pow] at hsq

private lemma hasDerivAt_cauchy_denom (γ_i a_i μ_i : ℝ) :
    HasDerivAt (fun μ ↦ γ_i ^ 2 + (a_i - μ) ^ 2) (-2 * (a_i - μ_i)) μ_i := by
  have hsub : HasDerivAt (fun μ ↦ a_i - μ) (0 - 1) μ_i :=
    (hasDerivAt_const μ_i a_i).sub (hasDerivAt_id' μ_i)
  have hadd : HasDerivAt (fun μ ↦ γ_i ^ 2 + (a_i - μ) ^ 2)
      (0 + 2 * (a_i - μ_i) ^ (2 - 1) * (0 - 1)) μ_i :=
    (hasDerivAt_const μ_i (γ_i ^ 2)).add (hsub.pow 2)
  exact hadd.congr_deriv (by ring)

/-- Derivative of the 1D Cauchy density factor `μ ↦ cauchyFactor γ_i μ a_i` with respect to the
location parameter `μ` at `μ_i`. -/
theorem hasDerivAt_cauchyFactor {γ_i : ℝ} (hγ_i : 0 < γ_i) (a_i μ_i : ℝ) :
    HasDerivAt (fun μ ↦ cauchyFactor γ_i μ a_i)
      (cauchyFactor γ_i μ_i a_i * cauchyLocationScore γ_i μ_i a_i) μ_i := by
  have hden : HasDerivAt (fun μ ↦ Real.pi * (γ_i ^ 2 + (a_i - μ) ^ 2))
      (Real.pi * (-2 * (a_i - μ_i))) μ_i :=
    (hasDerivAt_cauchy_denom γ_i a_i μ_i).const_mul Real.pi
  have hden_ne : Real.pi * (γ_i ^ 2 + (a_i - μ_i) ^ 2) ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (cauchy_denom_ne_zero hγ_i μ_i a_i)
  have hdiv : HasDerivAt (fun μ ↦ γ_i / (Real.pi * (γ_i ^ 2 + (a_i - μ) ^ 2)))
      ((0 * (Real.pi * (γ_i ^ 2 + (a_i - μ_i) ^ 2)) - γ_i * (Real.pi * (-2 * (a_i - μ_i)))) /
        (Real.pi * (γ_i ^ 2 + (a_i - μ_i) ^ 2)) ^ 2) μ_i :=
    (hasDerivAt_const μ_i γ_i).div hden hden_ne
  refine hdiv.congr_deriv ?_
  rw [cauchyFactor_def, cauchyLocationScore_def]
  have h1 : γ_i ^ 2 + (a_i - μ_i) ^ 2 ≠ 0 := cauchy_denom_ne_zero hγ_i μ_i a_i
  have h2 : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [h1, h2]; ring

/-- Logarithmic derivative of a 1D Cauchy factor with respect to the location parameter `μ` at
`μ_i`: `\frac{\partial}{\partial \mu_i} \log \mathrm{cauchyFactor}(\gamma_i, \mu_i, a_i) =
\frac{2 (a_i - \mu_i)}{\gamma_i^2 + (a_i - \mu_i)^2}`. -/
theorem hasDerivAt_log_cauchyFactor {γ_i : ℝ} (hγ_i : 0 < γ_i) (a_i μ_i : ℝ) :
    HasDerivAt (fun μ ↦ Real.log (cauchyFactor γ_i μ a_i))
      (cauchyLocationScore γ_i μ_i a_i) μ_i := by
  have hlog := (hasDerivAt_cauchyFactor hγ_i a_i μ_i).log (cauchyFactor_ne_zero hγ_i μ_i a_i)
  exact hlog.congr_deriv (mul_div_cancel_left₀ _ (cauchyFactor_ne_zero hγ_i μ_i a_i))

/-- Evaluation of `deriv` for `μ ↦ Real.log (cauchyFactor γ_i μ a_i)`. -/
theorem deriv_log_cauchyFactor {γ_i : ℝ} (hγ_i : 0 < γ_i) (a_i μ_i : ℝ) :
    deriv (fun μ ↦ Real.log (cauchyFactor γ_i μ a_i)) μ_i = cauchyLocationScore γ_i μ_i a_i :=
  (hasDerivAt_log_cauchyFactor hγ_i a_i μ_i).deriv

/-- Derivative of the scalar location-score component `μ ↦ cauchyLocationScore γ_i μ a_i` with
respect to `μ` at `μ_i`:
`\frac{\partial}{\partial \mu_i} \frac{2 (a_i - \mu_i)}{\gamma_i^2 + (a_i - \mu_i)^2} =
-\frac{2 (\gamma_i^2 - (a_i - \mu_i)^2)}{(\gamma_i^2 + (a_i - \mu_i)^2)^2}`. -/
theorem hasDerivAt_cauchyLocationScore {γ_i : ℝ} (hγ_i : 0 < γ_i) (a_i μ_i : ℝ) :
    HasDerivAt (fun μ ↦ cauchyLocationScore γ_i μ a_i)
      (-(2 * (γ_i ^ 2 - (a_i - μ_i) ^ 2) / (γ_i ^ 2 + (a_i - μ_i) ^ 2) ^ 2)) μ_i := by
  have hnum : HasDerivAt (fun μ ↦ 2 * (a_i - μ)) (2 * (0 - 1)) μ_i :=
    ((hasDerivAt_const μ_i a_i).sub (hasDerivAt_id' μ_i)).const_mul 2
  have hdiv : HasDerivAt (fun μ ↦ 2 * (a_i - μ) / (γ_i ^ 2 + (a_i - μ) ^ 2))
      ((2 * (0 - 1) * (γ_i ^ 2 + (a_i - μ_i) ^ 2) - 2 * (a_i - μ_i) * (-2 * (a_i - μ_i))) /
        (γ_i ^ 2 + (a_i - μ_i) ^ 2) ^ 2) μ_i :=
    hnum.div (hasDerivAt_cauchy_denom γ_i a_i μ_i) (cauchy_denom_ne_zero hγ_i μ_i a_i)
  exact hdiv.congr_deriv (by ring)

/-- Evaluation of `deriv` for `μ ↦ cauchyLocationScore γ_i μ a_i`. -/
theorem deriv_cauchyLocationScore {γ_i : ℝ} (hγ_i : 0 < γ_i) (a_i μ_i : ℝ) :
    deriv (fun μ ↦ cauchyLocationScore γ_i μ a_i) μ_i =
      -(2 * (γ_i ^ 2 - (a_i - μ_i) ^ 2) / (γ_i ^ 2 + (a_i - μ_i) ^ 2) ^ 2) :=
  (hasDerivAt_cauchyLocationScore hγ_i a_i μ_i).deriv

/-- Sharp intermediate magnitude bound on the location-score derivative:
`\bigl|-\frac{2 (\gamma_i^2 - (a_i - \mu_i)^2)}{(\gamma_i^2 + (a_i - \mu_i)^2)^2}\bigr| \le
\frac{2}{\gamma_i^2 + (a_i - \mu_i)^2}`. -/
theorem abs_deriv_cauchyLocationScore_le_inv_sum {γ_i : ℝ} (hγ_i : 0 < γ_i) (a_i μ_i : ℝ) :
    |-(2 * (γ_i ^ 2 - (a_i - μ_i) ^ 2) / (γ_i ^ 2 + (a_i - μ_i) ^ 2) ^ 2)| ≤
      2 / (γ_i ^ 2 + (a_i - μ_i) ^ 2) := by
  have hden : 0 < γ_i ^ 2 + (a_i - μ_i) ^ 2 := cauchy_denom_pos hγ_i μ_i a_i
  have hnum_abs : |γ_i ^ 2 - (a_i - μ_i) ^ 2| ≤ γ_i ^ 2 + (a_i - μ_i) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg γ_i, sq_nonneg (a_i - μ_i)]
  rw [abs_neg, abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (sq_pos_of_pos hden)]
  calc
    2 * |γ_i ^ 2 - (a_i - μ_i) ^ 2| / (γ_i ^ 2 + (a_i - μ_i) ^ 2) ^ 2
        ≤ 2 * (γ_i ^ 2 + (a_i - μ_i) ^ 2) / (γ_i ^ 2 + (a_i - μ_i) ^ 2) ^ 2 := by gcongr
    _ = 2 / (γ_i ^ 2 + (a_i - μ_i) ^ 2) := by
          rw [sq (γ_i ^ 2 + (a_i - μ_i) ^ 2), mul_div_mul_right _ _ hden.ne']

/-- Uniform magnitude bound on the location-score derivative:
`\bigl|-\frac{2 (\gamma_i^2 - (a_i - \mu_i)^2)}{(\gamma_i^2 + (a_i - \mu_i)^2)^2}\bigr| \le
\frac{2}{\gamma_i^2}`. -/
theorem abs_deriv_cauchyLocationScore_le {γ_i : ℝ} (hγ_i : 0 < γ_i) (a_i μ_i : ℝ) :
    |-(2 * (γ_i ^ 2 - (a_i - μ_i) ^ 2) / (γ_i ^ 2 + (a_i - μ_i) ^ 2) ^ 2)| ≤
      2 / γ_i ^ 2 :=
  (abs_deriv_cauchyLocationScore_le_inv_sum hγ_i a_i μ_i).trans
    (div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos hγ_i)
      (le_add_of_nonneg_right (sq_nonneg (a_i - μ_i))))

end CoordinateScore

/-! ### 3. Product Cauchy Score Matrix, Fréchet Derivative, and Regularity Theorem -/

section ProductCauchyRegularity

variable {S_state ι κ : Type*}

/-- The location-score vector
`\bigl(2 (a_i - \mu_i) / (\gamma_i^2 + (a_i - \mu_i)^2)\bigr)_{i}` in `EuclideanSpace ℝ ι`. -/
noncomputable def productCauchyScoreVec (γ : ι → ℝ)
    (μ a : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ cauchyLocationScore (γ i) (μ i) (a i))

/-- Definitional expansion of `productCauchyScoreVec`. -/
theorem productCauchyScoreVec_def (γ : ι → ℝ) (μ a : EuclideanSpace ℝ ι) :
    productCauchyScoreVec γ μ a =
      WithLp.toLp 2 (fun i ↦ cauchyLocationScore (γ i) (μ i) (a i)) := rfl

/-- Coordinate evaluation of `productCauchyScoreVec`. -/
@[simp, grind =] theorem productCauchyScoreVec_apply (γ : ι → ℝ)
    (μ a : EuclideanSpace ℝ ι) (i : ι) :
    productCauchyScoreVec γ μ a i = cauchyLocationScore (γ i) (μ i) (a i) := rfl

/-- Explicit rank-one formula for the product Cauchy policy score matrix:
`S_W(s, a) =
\bigl(\frac{2 (a_i - (W \phi(s))_i)}{\gamma_i^2 + (a_i - (W \phi(s))_i)^2}\bigr)_{i}
\phi(s)^\top`. -/
noncomputable def productCauchyScoreFormula [Fintype κ] [DecidableEq κ]
    (γ : ι → ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) : Matrix ι κ ℝ :=
  rankOneMatrix (productCauchyScoreVec γ (W.toEuclideanLin (φ s)) a) (φ s)

/-- Definitional expansion of `productCauchyScoreFormula`. -/
theorem productCauchyScoreFormula_def [Fintype κ] [DecidableEq κ]
    (γ : ι → ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) :
    productCauchyScoreFormula γ φ W s a =
      rankOneMatrix (productCauchyScoreVec γ (W.toEuclideanLin (φ s)) a) (φ s) := rfl

/-- Entrywise evaluation of `productCauchyScoreFormula`. -/
@[simp, grind =] theorem productCauchyScoreFormula_apply [Fintype κ] [DecidableEq κ]
    (γ : ι → ℝ) (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ)
    (s : S_state) (a : EuclideanSpace ℝ ι) (i : ι) (j : κ) :
    productCauchyScoreFormula γ φ W s a i j =
      cauchyLocationScore (γ i) (W.toEuclideanLin (φ s) i) (a i) * φ s j := rfl

/-- Directional derivative vector
`\bigl(-2 (\gamma_i^2 - (a_i - \mu_i)^2) h_i / (\gamma_i^2 + (a_i - \mu_i)^2)^2\bigr)_i`
of the location-score vector `μ ↦ productCauchyScoreVec γ μ a` along `h : EuclideanSpace ℝ ι`. -/
noncomputable def productCauchyScoreDerivVec (γ : ι → ℝ)
    (μ a h : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦
    -(2 * (γ i ^ 2 - (a i - μ i) ^ 2) / (γ i ^ 2 + (a i - μ i) ^ 2) ^ 2) * h i

/-- Definitional expansion of `productCauchyScoreDerivVec`. -/
theorem productCauchyScoreDerivVec_def (γ : ι → ℝ) (μ a h : EuclideanSpace ℝ ι) :
    productCauchyScoreDerivVec γ μ a h =
      WithLp.toLp 2 fun i ↦
        -(2 * (γ i ^ 2 - (a i - μ i) ^ 2) / (γ i ^ 2 + (a i - μ i) ^ 2) ^ 2) * h i := rfl

/-- Coordinate evaluation of `productCauchyScoreDerivVec`. -/
@[simp, grind =] theorem productCauchyScoreDerivVec_apply (γ : ι → ℝ)
    (μ a h : EuclideanSpace ℝ ι) (i : ι) :
    productCauchyScoreDerivVec γ μ a h i =
      -(2 * (γ i ^ 2 - (a i - μ i) ^ 2) / (γ i ^ 2 + (a i - μ i) ^ 2) ^ 2) * h i := rfl

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Uniform Euclidean norm bound on the location-score vector:
`\lVert \mathrm{productCauchyScoreVec}(\gamma, \mu, a) \rVert_2 \le
(\sum_i \gamma_i^{-2})^{1/2}`. -/
theorem norm_productCauchyScoreVec_le {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    (μ a : EuclideanSpace ℝ ι) :
    ‖productCauchyScoreVec γ μ a‖ ≤ Real.sqrt (∑ i : ι, (γ i ^ 2)⁻¹) := by
  rw [← Real.sqrt_sq (norm_nonneg (productCauchyScoreVec γ μ a))]
  refine Real.sqrt_le_sqrt ?_
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [productCauchyScoreVec_apply, RCLike.inner_apply, conj_trivial, ← sq]
  exact Finset.sum_le_sum fun i _ ↦ sq_cauchyLocationScore_le (hγ i) (μ i) (a i)

private lemma inner_single_one_left [DecidableEq ι] (i : ι) (x : EuclideanSpace ℝ ι) :
    ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = x i := by
  rw [PiLp.inner_apply]; simp [EuclideanSpace.single]

private lemma eq_sum_smul_single [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    v = ∑ i : ι, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext i
  rw [← inner_single_one_left i v,
    ← inner_single_one_left i (∑ j : ι, v j • EuclideanSpace.single j (1 : ℝ)),
    inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right, inner_single_one_left]; simp [EuclideanSpace.single]
  · intro j _ hji
    rw [real_inner_smul_right, inner_single_one_left]; simp [EuclideanSpace.single, hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Euclidean gradient of the log-product Cauchy density with respect to the location vector
`μ : EuclideanSpace ℝ ι`. -/
theorem hasEuclideanGradAt_log_prod_cauchyFactor
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) (μ a : EuclideanSpace ℝ ι) :
    HasEuclideanGradAt
      (fun μ' : EuclideanSpace ℝ ι ↦ Real.log (∏ i : ι, cauchyFactor (γ i) (μ' i) (a i)))
      (productCauchyScoreVec γ μ a) μ := by
  classical
  rw [hasEuclideanGradAt_iff]
  have hlog_eq :
      (fun μ' : EuclideanSpace ℝ ι ↦ Real.log (∏ i : ι, cauchyFactor (γ i) (μ' i) (a i))) =
        fun μ' : EuclideanSpace ℝ ι ↦ ∑ i : ι, Real.log (cauchyFactor (γ i) (μ' i) (a i)) := by
    ext μ'; exact Real.log_prod fun i _ ↦ cauchyFactor_ne_zero (hγ i) (μ' i) (a i)
  rw [hlog_eq]
  have hcoord (i : ι) :
      HasFDerivAt (fun μ' : EuclideanSpace ℝ ι ↦ Real.log (cauchyFactor (γ i) (μ' i) (a i)))
        (innerSL ℝ (cauchyLocationScore (γ i) (μ i) (a i) • EuclideanSpace.single i (1 : ℝ)))
        μ := by
    have hproj : HasFDerivAt (fun μ' : EuclideanSpace ℝ ι ↦ μ' i)
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) μ := by
      have heq : (fun μ' : EuclideanSpace ℝ ι ↦ μ' i) =
          innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
        ext μ'; exact (inner_single_one_left i μ').symm
      rw [heq]; exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
    rw [map_smul]
    exact (hasDerivAt_log_cauchyFactor (hγ i) (a i) (μ i)).comp_hasFDerivAt μ hproj
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  have hclm :
      (∑ i : ι,
        innerSL ℝ (cauchyLocationScore (γ i) (μ i) (a i) • EuclideanSpace.single i (1 : ℝ))) =
        innerSL ℝ (productCauchyScoreVec γ μ a) := by
    rw [← map_sum]
    exact congrArg (innerSL ℝ) (eq_sum_smul_single (productCauchyScoreVec γ μ a)).symm
  rwa [← hclm]

/-- The log-density `W ↦ Real.log (productCauchyDensity γ φ W s a)` has Frobenius matrix gradient
`productCauchyScoreFormula γ φ W s a` at every parameter matrix `W`. -/
theorem hasFrobeniusGradAt_log_productCauchyDensity
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) :
    HasFrobeniusGradAt (fun W' ↦ Real.log (productCauchyDensity γ φ W' s a))
      (productCauchyScoreFormula γ φ W s a) W :=
  (hasEuclideanGradAt_log_prod_cauchyFactor hγ (W.toEuclideanLin (φ s)) a).comp_toEuclideanLin
    (φ s) W

/-- **Product Cauchy policy score identity**:
`S_W(s, a) =
\bigl(\frac{2 (a_i - (W \phi(s))_i)}{\gamma_i^2 + (a_i - (W \phi(s))_i)^2}\bigr)_{i}
\phi(s)^\top`. -/
theorem policyScore_productCauchyDensity [DecidableEq ι]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) :
    policyScore (productCauchyDensity γ φ) W s a = productCauchyScoreFormula γ φ W s a :=
  (hasFrobeniusGradAt_log_productCauchyDensity hγ φ W s a).policyScore_eq

/-- The uniform score nuclear-norm bound constant
`R_\pi = B (\sum_{i} \gamma_i^{-2})^{1/2}` for the fixed-scale product Cauchy policy. -/
noncomputable def productCauchyRadius (B : ℝ) (γ : ι → ℝ) : ℝ :=
  B * Real.sqrt (∑ i : ι, (γ i ^ 2)⁻¹)

/-- Definitional expansion of `productCauchyRadius`. -/
theorem productCauchyRadius_def (B : ℝ) (γ : ι → ℝ) :
    productCauchyRadius B γ = B * Real.sqrt (∑ i : ι, (γ i ^ 2)⁻¹) := rfl

/-- Nonnegativity of `productCauchyRadius B γ` for `0 ≤ B`. -/
theorem productCauchyRadius_nonneg {B : ℝ} (hB : 0 ≤ B) (γ : ι → ℝ) :
    0 ≤ productCauchyRadius B γ :=
  mul_nonneg hB (Real.sqrt_nonneg _)

/-- The minimum squared coordinate scale `\min_{i} \gamma_i^2` across all action coordinates
`i : ι`. -/
noncomputable def minScaleSq [Nonempty ι] (γ : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ γ i ^ 2)

/-- Definitional expansion of `minScaleSq`. -/
theorem minScaleSq_def [Nonempty ι] (γ : ι → ℝ) :
    minScaleSq γ = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ γ i ^ 2) := rfl

/-- Each squared coordinate scale `γ i ^ 2` is bounded below by `minScaleSq γ`. -/
theorem minScaleSq_le [Nonempty ι] (γ : ι → ℝ) (i : ι) :
    minScaleSq γ ≤ γ i ^ 2 := Finset.inf'_le _ (Finset.mem_univ i)

/-- When all coordinate scales are positive (`∀ i, 0 < γ i`), `minScaleSq γ` is strictly positive.
-/
theorem minScaleSq_pos [Nonempty ι] {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) :
    0 < minScaleSq γ := by
  rw [minScaleSq_def, Finset.lt_inf'_iff]; intro i _; exact sq_pos_of_pos (hγ i)

/-- The global score Lipschitz constant
`L_\pi = 2 B^2 / \min_{i} \gamma_i^2` for the fixed-scale product Cauchy policy. -/
noncomputable def productCauchyLipschitzConst [Nonempty ι] (B : ℝ) (γ : ι → ℝ) : ℝ :=
  2 * B ^ 2 / minScaleSq γ

/-- Definitional expansion of `productCauchyLipschitzConst`. -/
theorem productCauchyLipschitzConst_def [Nonempty ι] (B : ℝ) (γ : ι → ℝ) :
    productCauchyLipschitzConst B γ = 2 * B ^ 2 / minScaleSq γ := rfl

/-- Nonnegativity of `productCauchyLipschitzConst B γ` when `∀ i, 0 < γ i`. -/
theorem productCauchyLipschitzConst_nonneg [Nonempty ι] {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) (B : ℝ) :
    0 ≤ productCauchyLipschitzConst B γ :=
  div_nonneg (mul_nonneg zero_le_two (sq_nonneg B)) (minScaleSq_pos hγ).le

/-- **Uniform nuclear-norm bound on `productCauchyScoreFormula`**:
if `∀ i, 0 < γ i` and `‖φ s‖ ≤ B`, then
`\lVert S_W(s, a) \rVert_* \le B (\sum_i \gamma_i^{-2})^{1/2}`. -/
theorem nuclearNorm_productCauchyScore_le {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {φ : S_state → EuclideanSpace ℝ κ} {B : ℝ} {s : S_state} (hφs : ‖φ s‖ ≤ B)
    (W : Matrix ι κ ℝ) (a : EuclideanSpace ℝ ι) :
    (productCauchyScoreFormula γ φ W s a).nuclearNorm ≤ productCauchyRadius B γ := by
  rw [productCauchyScoreFormula_def, nuclearNorm_rankOneMatrix, productCauchyRadius_def, mul_comm]
  exact mul_le_mul hφs (norm_productCauchyScoreVec_le hγ (W.toEuclideanLin (φ s)) a)
    (norm_nonneg _) ((norm_nonneg (φ s)).trans hφs)

/-- **Uniform nuclear-norm bound on the product Cauchy policy score**:
if `∀ i, 0 < γ i` and `‖φ s‖ ≤ B`, then
`\lVert S_W(s, a) \rVert_* \le B (\sum_i \gamma_i^{-2})^{1/2}`. -/
theorem nuclearNorm_policyScore_productCauchy_le [DecidableEq ι]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {φ : S_state → EuclideanSpace ℝ κ} {B : ℝ} {s : S_state} (hφs : ‖φ s‖ ≤ B)
    (W : Matrix ι κ ℝ) (a : EuclideanSpace ℝ ι) :
    (policyScore (productCauchyDensity γ φ) W s a).nuclearNorm ≤ productCauchyRadius B γ := by
  rw [policyScore_productCauchyDensity hγ φ W s a]
  exact nuclearNorm_productCauchyScore_le hγ hφs W a

/-- Euclidean norm bound on `productCauchyScoreDerivVec`:
`\lVert \mathrm{productCauchyScoreDerivVec}(\gamma, \mu, a, h) \rVert_2 \le
(2 / \min_i \gamma_i^2) \lVert h \rVert_2`. -/
theorem norm_productCauchyScoreDerivVec_le [Nonempty ι] {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    (μ a h : EuclideanSpace ℝ ι) :
    ‖productCauchyScoreDerivVec γ μ a h‖ ≤ (2 / minScaleSq γ) * ‖h‖ := by
  have hc_pos : 0 < 2 / minScaleSq γ := div_pos zero_lt_two (minScaleSq_pos hγ)
  rw [← Real.sqrt_sq (norm_nonneg (productCauchyScoreDerivVec γ μ a h)),
    ← Real.sqrt_sq (mul_nonneg hc_pos.le (norm_nonneg h))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [productCauchyScoreDerivVec_apply, RCLike.inner_apply, conj_trivial, ← sq]
  have hi_abs :
      |-(2 * (γ i ^ 2 - (a i - μ i) ^ 2) / (γ i ^ 2 + (a i - μ i) ^ 2) ^ 2)| ≤
        2 / minScaleSq γ :=
    (abs_deriv_cauchyLocationScore_le (hγ i) (a i) (μ i)).trans
      (div_le_div_of_nonneg_left zero_le_two (minScaleSq_pos hγ) (minScaleSq_le γ i))
  have hi_sq :
      (-(2 * (γ i ^ 2 - (a i - μ i) ^ 2) / (γ i ^ 2 + (a i - μ i) ^ 2) ^ 2)) ^ 2 ≤
        (2 / minScaleSq γ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi_abs 2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hi_sq (sq_nonneg (h i))

/-- Continuous linear map representing the Fréchet derivative `D_W S_W(s, a)` of the product Cauchy
score matrix `W ↦ productCauchyScoreFormula γ φ W s a` at `W`:
`U ↦ \bigl(-\frac{2 (\gamma_i^2 - r_i^2) (U \phi(s))_i}{(\gamma_i^2 + r_i^2)^2}\bigr)_i
\phi(s)^\top`. -/
noncomputable def productCauchyScoreFDerivCLM (γ : ι → ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) :
    Matrix ι κ ℝ →L[ℝ] Matrix ι κ ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U ↦
        rankOneMatrix
          (productCauchyScoreDerivVec γ (W.toEuclideanLin (φ s)) a (U.toEuclideanLin (φ s)))
          (φ s)
      map_add' := fun U₁ U₂ ↦ by
        ext i j
        have hadd : (U₁ + U₂).toEuclideanLin (φ s) i =
            U₁.toEuclideanLin (φ s) i + U₂.toEuclideanLin (φ s) i := by
          rw [map_add, LinearMap.add_apply, PiLp.add_apply]
        simp only [rankOneMatrix_apply, productCauchyScoreDerivVec_apply, hadd, Matrix.add_apply]
        ring
      map_smul' := fun c U ↦ by
        ext i j
        have hsmul : (c • U).toEuclideanLin (φ s) i = c * U.toEuclideanLin (φ s) i := by
          rw [map_smul, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
        simp only [rankOneMatrix_apply, productCauchyScoreDerivVec_apply, hsmul,
          RingHom.id_apply, Matrix.smul_apply, smul_eq_mul]
        ring }

/-- Evaluation of `productCauchyScoreFDerivCLM` on a perturbation matrix `U`. -/
@[simp, grind =] theorem productCauchyScoreFDerivCLM_apply (γ : ι → ℝ)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ)
    (s : S_state) (a : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ) :
    productCauchyScoreFDerivCLM γ φ W s a U =
      rankOneMatrix
        (productCauchyScoreDerivVec γ (W.toEuclideanLin (φ s)) a (U.toEuclideanLin (φ s)))
        (φ s) := rfl

/-- **Fréchet derivative of the product Cauchy score matrix** with respect to `W`:
`D_W S_W(s, a)[U] =
\bigl(-\frac{2 (\gamma_i^2 - (a_i - (W \phi(s))_i)^2) (U \phi(s))_i}
{(\gamma_i^2 + (a_i - (W \phi(s))_i)^2)^2}\bigr)_i \phi(s)^\top`. -/
theorem hasFDerivAt_productCauchyScoreFormula {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix ι κ ℝ)
    (s : S_state) (a : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun W' : Matrix ι κ ℝ ↦ productCauchyScoreFormula γ φ W' s a)
      (productCauchyScoreFDerivCLM γ φ W s a) W := by
  classical
  have hdecomp :
      (fun W' : Matrix ι κ ℝ ↦ productCauchyScoreFormula γ φ W' s a) =
        fun W' : Matrix ι κ ℝ ↦
          ∑ i : ι,
            cauchyLocationScore (γ i) (W'.toEuclideanLin (φ s) i) (a i) •
              rankOneMatrix (EuclideanSpace.single i (1 : ℝ)) (φ s) := by
    ext W' i j
    rw [productCauchyScoreFormula_apply, Matrix.sum_apply, Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro i' _ hi'; simp [EuclideanSpace.single, hi'.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hdecomp]
  have hcoord (i : ι) :
      HasFDerivAt
        (fun W' : Matrix ι κ ℝ ↦
          cauchyLocationScore (γ i) (W'.toEuclideanLin (φ s) i) (a i) •
            rankOneMatrix (EuclideanSpace.single i (1 : ℝ)) (φ s))
        ((((-(2 * (γ i ^ 2 - (a i - W.toEuclideanLin (φ s) i) ^ 2) /
              (γ i ^ 2 + (a i - W.toEuclideanLin (φ s) i) ^ 2) ^ 2)) •
            ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp
              (toEuclideanLinApplyCLM (φ s)))).smulRight
          (rankOneMatrix (EuclideanSpace.single i (1 : ℝ)) (φ s)))) W := by
    let Li : Matrix ι κ ℝ →L[ℝ] ℝ :=
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp (toEuclideanLinApplyCLM (φ s))
    have hlin : HasFDerivAt (fun W' : Matrix ι κ ℝ ↦ W'.toEuclideanLin (φ s) i) Li W := by
      have heq : (fun W' : Matrix ι κ ℝ ↦ W'.toEuclideanLin (φ s) i) = Li := by
        ext W'; simp [Li, inner_single_one_left]
      rw [heq]; exact Li.hasFDerivAt
    have hcomp :=
      (hasDerivAt_cauchyLocationScore (hγ i) (a i) (W.toEuclideanLin (φ s) i)).comp_hasFDerivAt
        W hlin
    exact hcomp.smul_const (rankOneMatrix (EuclideanSpace.single i (1 : ℝ)) (φ s))
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  have hclm :
      (∑ i : ι,
        (((-(2 * (γ i ^ 2 - (a i - W.toEuclideanLin (φ s) i) ^ 2) /
              (γ i ^ 2 + (a i - W.toEuclideanLin (φ s) i) ^ 2) ^ 2)) •
            ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp
              (toEuclideanLinApplyCLM (φ s)))).smulRight
          (rankOneMatrix (EuclideanSpace.single i (1 : ℝ)) (φ s)))) =
        productCauchyScoreFDerivCLM γ φ W s a := by
    ext U i j
    rw [FunLike.coe_sum, Finset.sum_apply, Matrix.sum_apply, Finset.sum_eq_single i]
    · simp [productCauchyScoreFDerivCLM_apply, inner_single_one_left, EuclideanSpace.single,
        mul_assoc]
    · intro i' _ hi'; simp [EuclideanSpace.single, hi'.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rwa [← hclm]

/-- Intermediate nuclear-norm bound on the score Fréchet derivative:
`\lVert D_W S_W(s, a)[U] \rVert_* \le
(2 / \min_i \gamma_i^2) \lVert U \phi(s) \rVert_2 \lVert \phi(s) \rVert_2`. -/
theorem nuclearNorm_productCauchyScoreFDeriv_le_norm_apply [Nonempty ι]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ) :
    (productCauchyScoreFDerivCLM γ φ W s a U).nuclearNorm ≤
      (2 / minScaleSq γ) * ‖U.toEuclideanLin (φ s)‖ * ‖φ s‖ := by
  rw [productCauchyScoreFDerivCLM_apply, nuclearNorm_rankOneMatrix]
  exact mul_le_mul_of_nonneg_right
    (norm_productCauchyScoreDerivVec_le hγ (W.toEuclideanLin (φ s)) a (U.toEuclideanLin (φ s)))
    (norm_nonneg (φ s))

/-- **Operator-norm nuclear bound on the product Cauchy score Fréchet derivative**:
if `∀ i, 0 < γ i` and `‖φ s‖ ≤ B`, then
`\lVert D_W S_W(s, a)[U] \rVert_* \le (2 B^2 / \min_i \gamma_i^2) \lVert U \rVert_{\mathrm{op}}`.
-/
theorem nuclearNorm_fderiv_productCauchyScoreFormula_le [Nonempty ι]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {φ : S_state → EuclideanSpace ℝ κ} {B : ℝ} {s : S_state} (hφs : ‖φ s‖ ≤ B)
    (W : Matrix ι κ ℝ) (a : EuclideanSpace ℝ ι) (U : Matrix ι κ ℝ) :
    (productCauchyScoreFDerivCLM γ φ W s a U).nuclearNorm ≤
      productCauchyLipschitzConst B γ * ‖U‖ := by
  have hc_nonneg : 0 ≤ 2 / minScaleSq γ := div_nonneg zero_le_two (minScaleSq_pos hγ).le
  have hB_nonneg : 0 ≤ B := (norm_nonneg (φ s)).trans hφs
  have hop : ‖U.toEuclideanLin (φ s)‖ ≤ ‖U‖ * ‖φ s‖ :=
    ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) U).le_opNorm (φ s)
  calc
    (productCauchyScoreFDerivCLM γ φ W s a U).nuclearNorm
        ≤ (2 / minScaleSq γ) * ‖U.toEuclideanLin (φ s)‖ * ‖φ s‖ :=
          nuclearNorm_productCauchyScoreFDeriv_le_norm_apply hγ φ W s a U
    _ ≤ (2 / minScaleSq γ) * (‖U‖ * ‖φ s‖) * ‖φ s‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hop hc_nonneg) (norm_nonneg (φ s))
    _ = (2 / minScaleSq γ) * ‖U‖ * (‖φ s‖ * ‖φ s‖) := by ring
    _ ≤ (2 / minScaleSq γ) * ‖U‖ * (B * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hφs hφs (norm_nonneg (φ s)) hB_nonneg)
            (mul_nonneg hc_nonneg (norm_nonneg U))
    _ = productCauchyLipschitzConst B γ * ‖U‖ := by rw [productCauchyLipschitzConst_def]; ring

/-- **Global nuclear-to-operator Lipschitz continuity of `productCauchyScoreFormula`**:
if `∀ i, 0 < γ i` and `‖φ s‖ ≤ B`, then
`\lVert S_W(s, a) - S_{W'}(s, a) \rVert_* \le
(2 B^2 / \min_i \gamma_i^2) \lVert W - W' \rVert_{\mathrm{op}}`. -/
theorem nuclearNorm_productCauchyScore_sub_le [Nonempty ι]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {φ : S_state → EuclideanSpace ℝ κ} {B : ℝ} {s : S_state} (hφs : ‖φ s‖ ≤ B)
    (W W' : Matrix ι κ ℝ) (a : EuclideanSpace ℝ ι) :
    (productCauchyScoreFormula γ φ W s a -
      productCauchyScoreFormula γ φ W' s a).nuclearNorm ≤
      productCauchyLipschitzConst B γ * ‖W - W'‖ :=
  nuclearNorm_sub_le_of_hasFDerivAt_le (productCauchyLipschitzConst_nonneg hγ B)
    (fun Z ↦ hasFDerivAt_productCauchyScoreFormula hγ φ Z s a)
    (fun Z U ↦ nuclearNorm_fderiv_productCauchyScoreFormula_le hγ hφs Z a U) W W'

/-- **Global nuclear-to-operator Lipschitz continuity of the product Cauchy policy score**:
if `∀ i, 0 < γ i` and `‖φ s‖ ≤ B`, then
`\lVert S_W(s, a) - S_{W'}(s, a) \rVert_* \le
(2 B^2 / \min_i \gamma_i^2) \lVert W - W' \rVert_{\mathrm{op}}`. -/
theorem nuclearNorm_policyScore_productCauchy_sub_le [Nonempty ι] [DecidableEq ι]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {φ : S_state → EuclideanSpace ℝ κ} {B : ℝ} {s : S_state} (hφs : ‖φ s‖ ≤ B)
    (W W' : Matrix ι κ ℝ) (a : EuclideanSpace ℝ ι) :
    (policyScore (productCauchyDensity γ φ) W s a -
      policyScore (productCauchyDensity γ φ) W' s a).nuclearNorm ≤
      productCauchyLipschitzConst B γ * ‖W - W'‖ := by
  rw [policyScore_productCauchyDensity hγ φ W s a,
    policyScore_productCauchyDensity hγ φ W' s a]
  exact nuclearNorm_productCauchyScore_sub_le hγ hφs W W' a

/-- The fixed-scale product Cauchy policy satisfies the first score regularity requirement
(`HasUniformScoreBound`) over the full action space `Set.univ` with constant
`productCauchyRadius B γ`. -/
theorem hasUniformScoreBound_productCauchy [DecidableEq ι]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {φ : S_state → EuclideanSpace ℝ κ} {B : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) :
    HasUniformScoreBound (policyScore (productCauchyDensity γ φ)) Set.univ
      (productCauchyRadius B γ) :=
  fun W s a _ ↦ nuclearNorm_policyScore_productCauchy_le hγ (hφ s) W a

/-- The fixed-scale product Cauchy policy satisfies the second score regularity requirement
(`HasScoreLipschitz`) over the full action space `Set.univ` with constant
`productCauchyLipschitzConst B γ`. -/
theorem hasScoreLipschitz_productCauchy [Nonempty ι] [DecidableEq ι]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {φ : S_state → EuclideanSpace ℝ κ} {B : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) :
    HasScoreLipschitz (policyScore (productCauchyDensity γ φ)) Set.univ
      (productCauchyLipschitzConst B γ) :=
  fun W W' s a _ ↦ nuclearNorm_policyScore_productCauchy_sub_le hγ (hφ s) W W' a

/-- **Combined score regularity (`SatisfiesScoreRegularity`) for fixed-scale product Cauchy
policies** over the full action space `Set.univ` with radius
`R_\pi = B (\sum_i \gamma_i^{-2})^{1/2}` and Lipschitz constant
`L_\pi = 2 B^2 / \min_i \gamma_i^2`. -/
theorem satisfiesScoreRegularity_productCauchy [Nonempty ι] [DecidableEq ι]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {φ : S_state → EuclideanSpace ℝ κ} {B : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) :
    SatisfiesScoreRegularity (policyScore (productCauchyDensity γ φ)) Set.univ
      (productCauchyRadius B γ) (productCauchyLipschitzConst B γ) :=
  ⟨hasUniformScoreBound_productCauchy hγ hφ, hasScoreLipschitz_productCauchy hγ hφ⟩

/-- **Main regularity theorem for fixed-scale product Cauchy policies with a linear location**:
for every parameter pair `W, W'`, state `s`, and action `a`, the policy score is given by the
rank-one location-score formula, its nuclear norm is bounded by
`R_\pi = B (\sum_i \gamma_i^{-2})^{1/2}`, and its score difference is globally Lipschitz in the
operator norm with constant `L_\pi = 2 B^2 / \min_i \gamma_i^2`. -/
theorem productCauchy_score_regularity [Nonempty ι] [DecidableEq ι]
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i)
    {φ : S_state → EuclideanSpace ℝ κ} {B : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) :
    (∀ (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι),
      policyScore (productCauchyDensity γ φ) W s a = productCauchyScoreFormula γ φ W s a) ∧
    (∀ (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι),
      (policyScore (productCauchyDensity γ φ) W s a).nuclearNorm ≤ productCauchyRadius B γ) ∧
    (∀ (W W' : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι),
      (policyScore (productCauchyDensity γ φ) W s a -
        policyScore (productCauchyDensity γ φ) W' s a).nuclearNorm ≤
        productCauchyLipschitzConst B γ * ‖W - W'‖) :=
  ⟨fun W s a ↦ policyScore_productCauchyDensity hγ φ W s a,
   fun W s a ↦ nuclearNorm_policyScore_productCauchy_le hγ (hφ s) W a,
   fun W W' s a ↦ nuclearNorm_policyScore_productCauchy_sub_le hγ (hφ s) W W' a⟩

end ProductCauchyRegularity

/-! ### 4. Scalar-Action and Common-Scale Specializations -/

section Specializations

variable {S_state ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- For a constant scale vector `fun _ : ι ↦ γ₀` on a nonempty index type `ι`, the minimum squared
scale equals `γ₀ ^ 2`. -/
@[simp] theorem minScaleSq_const [Fintype ι] [Nonempty ι] (γ₀ : ℝ) :
    minScaleSq (fun _ : ι ↦ γ₀) = γ₀ ^ 2 := by
  rw [minScaleSq_def, Finset.inf'_const]

/-- For a constant scale vector `fun _ : ι ↦ γ₀` on a nonempty index type `ι`, the product Cauchy
score Lipschitz constant simplifies to `2 * B ^ 2 / γ₀ ^ 2`. -/
@[simp] theorem productCauchyLipschitzConst_const [Fintype ι] [Nonempty ι] (B γ₀ : ℝ) :
    productCauchyLipschitzConst B (fun _ : ι ↦ γ₀) = 2 * B ^ 2 / γ₀ ^ 2 := by
  rw [productCauchyLipschitzConst_def, minScaleSq_const]

/-- In the scalar-action specialization `ι = Fin 1` with scale `γ₀ > 0`, the uniform score bound
constant simplifies to `R_\pi = B / \gamma_0`. -/
theorem productCauchyRadius_fin_one {B γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    productCauchyRadius B (fun _ : Fin 1 ↦ γ₀) = B / γ₀ := by
  rw [productCauchyRadius_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    ← inv_pow, Real.sqrt_sq (inv_nonneg.mpr hγ₀.le), div_eq_mul_inv]

/-- In the scalar-action specialization `ι = Fin 1` with scale `γ₀`, the score Lipschitz constant
simplifies to `L_\pi = 2 B^2 / \gamma_0^2`. -/
theorem productCauchyLipschitzConst_fin_one (B γ₀ : ℝ) :
    productCauchyLipschitzConst B (fun _ : Fin 1 ↦ γ₀) = 2 * B ^ 2 / γ₀ ^ 2 :=
  productCauchyLipschitzConst_const B γ₀

/-- For a `1 × κ` row parameter matrix `W : Matrix (Fin 1) κ ℝ`, the `0`-th coordinate of
`W.toEuclideanLin v` is the Euclidean inner product `⟪rowVec W, v⟫_ℝ`. -/
theorem toEuclideanLin_fin_one_apply_zero (W : Matrix (Fin 1) κ ℝ) (v : EuclideanSpace ℝ κ) :
    W.toEuclideanLin v 0 = ⟪rowVec W, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rowVec_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Entrywise formula for the scalar-action (`ι = Fin 1`) Cauchy policy score matrix in terms of
the parameter row vector `w = rowVec W`:
`S_W(s, a)_{0, j} = \frac{2 (a_0 - \langle w, \phi(s) \rangle)}{\gamma_0^2 +
(a_0 - \langle w, \phi(s) \rangle)^2} \phi(s)_j`. -/
theorem productCauchyScoreFormula_fin_one_apply (γ₀ : ℝ) (φ : S_state → EuclideanSpace ℝ κ)
    (W : Matrix (Fin 1) κ ℝ) (s : S_state) (a : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) (j : κ) :
    productCauchyScoreFormula (fun _ : Fin 1 ↦ γ₀) φ W s a i j =
      (2 * (a 0 - ⟪rowVec W, φ s⟫_ℝ) / (γ₀ ^ 2 + (a 0 - ⟪rowVec W, φ s⟫_ℝ) ^ 2)) * φ s j := by
  rw [Fin.eq_zero i, productCauchyScoreFormula_apply, cauchyLocationScore_def,
    toEuclideanLin_fin_one_apply_zero]

/-- Row-vector form of the scalar-action (`ι = Fin 1`) Cauchy policy score:
`\mathrm{rowVec}(S_W(s, a)) =
\frac{2 (a_0 - \langle w, \phi(s) \rangle)}{\gamma_0^2 + (a_0 - \langle w, \phi(s) \rangle)^2}
\phi(s)`. -/
theorem rowVec_policyScore_productCauchy_fin_one {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (φ : S_state → EuclideanSpace ℝ κ) (W : Matrix (Fin 1) κ ℝ)
    (s : S_state) (a : EuclideanSpace ℝ (Fin 1)) :
    rowVec (policyScore (productCauchyDensity (fun _ : Fin 1 ↦ γ₀) φ) W s a) =
      (2 * (a 0 - ⟪rowVec W, φ s⟫_ℝ) / (γ₀ ^ 2 + (a 0 - ⟪rowVec W, φ s⟫_ℝ) ^ 2)) • φ s := by
  ext j
  rw [rowVec_apply, policyScore_productCauchyDensity (fun _ ↦ hγ₀) φ W s a,
    productCauchyScoreFormula_fin_one_apply, PiLp.smul_apply, smul_eq_mul]

/-- **Scalar-action Cauchy policy score regularity (`SatisfiesScoreRegularity`)** with constants
`R_\pi = B / \gamma_0` and `L_\pi = 2 B^2 / \gamma_0^2`. -/
theorem satisfiesScoreRegularity_productCauchy_fin_one {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {φ : S_state → EuclideanSpace ℝ κ} {B : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) :
    SatisfiesScoreRegularity (policyScore (productCauchyDensity (fun _ : Fin 1 ↦ γ₀) φ))
      Set.univ (B / γ₀) (2 * B ^ 2 / γ₀ ^ 2) := by
  rw [← productCauchyRadius_fin_one (B := B) hγ₀,
    ← productCauchyLipschitzConst_fin_one B γ₀]
  exact satisfiesScoreRegularity_productCauchy (fun _ ↦ hγ₀) hφ

/-- Complete scalar-action (`ι = Fin 1`) Cauchy regularity package combining the explicit row-score
formula with the Euclidean row-norm bounds `‖rowVec (S_W(s, a))‖ ≤ B / γ₀` and
`‖rowVec (S_W(s, a) - S_{W'}(s, a))‖ ≤ (2 B^2 / γ₀^2) ‖rowVec (W - W')‖`. -/
theorem productCauchy_fin_one_score_regularity {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {φ : S_state → EuclideanSpace ℝ κ} {B : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) :
    (∀ (W : Matrix (Fin 1) κ ℝ) (s : S_state) (a : EuclideanSpace ℝ (Fin 1)),
      rowVec (policyScore (productCauchyDensity (fun _ : Fin 1 ↦ γ₀) φ) W s a) =
        (2 * (a 0 - ⟪rowVec W, φ s⟫_ℝ) / (γ₀ ^ 2 + (a 0 - ⟪rowVec W, φ s⟫_ℝ) ^ 2)) • φ s) ∧
    (∀ (W : Matrix (Fin 1) κ ℝ) (s : S_state) (a : EuclideanSpace ℝ (Fin 1)),
      ‖rowVec (policyScore (productCauchyDensity (fun _ : Fin 1 ↦ γ₀) φ) W s a)‖ ≤ B / γ₀) ∧
    (∀ (W W' : Matrix (Fin 1) κ ℝ) (s : S_state) (a : EuclideanSpace ℝ (Fin 1)),
      ‖rowVec (policyScore (productCauchyDensity (fun _ : Fin 1 ↦ γ₀) φ) W s a -
        policyScore (productCauchyDensity (fun _ : Fin 1 ↦ γ₀) φ) W' s a)‖ ≤
        (2 * B ^ 2 / γ₀ ^ 2) * ‖rowVec (W - W')‖) := by
  refine ⟨rowVec_policyScore_productCauchy_fin_one hγ₀ φ, ?_, ?_⟩
  · intro W s a
    rw [← nuclearNorm_row_eq_norm, ← productCauchyRadius_fin_one (B := B) hγ₀]
    exact nuclearNorm_policyScore_productCauchy_le (fun _ ↦ hγ₀) (hφ s) W a
  · intro W W' s a
    rw [← nuclearNorm_row_eq_norm, ← l2_opNorm_row_eq_norm,
      ← productCauchyLipschitzConst_fin_one B γ₀]
    exact nuclearNorm_policyScore_productCauchy_sub_le (fun _ ↦ hγ₀) (hφ s) W W' a

/-- When all `m = Fintype.card ι` coordinates share a common positive scale `γ₀ > 0`, the uniform
score bound constant simplifies to `R_\pi = B \sqrt{m} / \gamma_0`. -/
theorem productCauchyRadius_const [Fintype ι] {B γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    productCauchyRadius B (fun _ : ι ↦ γ₀) = B * Real.sqrt (Fintype.card ι : ℝ) / γ₀ := by
  rw [productCauchyRadius_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), ← inv_pow, Real.sqrt_sq (inv_nonneg.mpr hγ₀.le),
    ← mul_assoc, div_eq_mul_inv]

/-- **Common-scale product Cauchy policy score regularity (`SatisfiesScoreRegularity`)** with
constants `R_\pi = B \sqrt{m} / \gamma_0` and `L_\pi = 2 B^2 / \gamma_0^2`. -/
theorem satisfiesScoreRegularity_productCauchy_const [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {φ : S_state → EuclideanSpace ℝ κ} {B : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) :
    SatisfiesScoreRegularity (policyScore (productCauchyDensity (fun _ : ι ↦ γ₀) φ))
      Set.univ (B * Real.sqrt (Fintype.card ι : ℝ) / γ₀) (2 * B ^ 2 / γ₀ ^ 2) := by
  rw [← productCauchyRadius_const (ι := ι) (B := B) hγ₀,
    ← productCauchyLipschitzConst_const (ι := ι) B γ₀]
  exact satisfiesScoreRegularity_productCauchy (fun _ ↦ hγ₀) hφ

/-- Complete common-scale product Cauchy regularity package with `m = Fintype.card ι` coordinates
and scale `γ₀ > 0`: the bounded-score constant is `B \sqrt{m} / \gamma_0` while the Lipschitz
constant remains `2 B^2 / \gamma_0^2`. -/
theorem productCauchy_const_score_regularity [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {φ : S_state → EuclideanSpace ℝ κ} {B : ℝ} (hφ : ∀ s, ‖φ s‖ ≤ B) :
    (∀ (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι),
      policyScore (productCauchyDensity (fun _ : ι ↦ γ₀) φ) W s a =
        productCauchyScoreFormula (fun _ : ι ↦ γ₀) φ W s a) ∧
    (∀ (W : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι),
      (policyScore (productCauchyDensity (fun _ : ι ↦ γ₀) φ) W s a).nuclearNorm ≤
        B * Real.sqrt (Fintype.card ι : ℝ) / γ₀) ∧
    (∀ (W W' : Matrix ι κ ℝ) (s : S_state) (a : EuclideanSpace ℝ ι),
      (policyScore (productCauchyDensity (fun _ : ι ↦ γ₀) φ) W s a -
        policyScore (productCauchyDensity (fun _ : ι ↦ γ₀) φ) W' s a).nuclearNorm ≤
        (2 * B ^ 2 / γ₀ ^ 2) * ‖W - W'‖) := by
  rw [← productCauchyRadius_const (ι := ι) (B := B) hγ₀,
    ← productCauchyLipschitzConst_const (ι := ι) B γ₀]
  exact productCauchy_score_regularity (fun _ ↦ hγ₀) hφ

end Specializations

end Papers.arxiv_2610_15690
