module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Anh Le, "When can a posterior
   predictive check identify the learning rate? Exact degeneracy in Gaussian models and
   implications for Generalised Bayesian Inerence", arXiv:2606.07169 (v1),
   https://arxiv.org/abs/2606.07169v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Statistics.Bayesian.NormalInverseGamma

/-!
# Core Definitions for PPC Learning-Rate Selection in Gaussian Linear Models

Foundational definitions and bridge identities for the finite-sample analysis of posterior
predictive check (PPC) learning-rate selection in Gaussian linear models, formalizing Section 2
and the model specifications of Sections 3--4 of Nam Anh Le (`arXiv:2606.07169v1`).

## Main declarations

- **OLS and residual sum-of-squares bridges on Euclidean space**:
  `Papers.arxiv_2606_07169.olsBetaHat`, `Papers.arxiv_2606_07169.rss`,
  `Papers.arxiv_2606_07169.rss_nonneg`,
  `Papers.arxiv_2606_07169.rss_eq_norm_sq_sub_olsBetaHat`,
  `Papers.arxiv_2606_07169.norm_sq_sub_toEuclideanLin_eq_rss_add`,
  `Papers.arxiv_2606_07169.rss_eq_norm_sq_starProjection_orthogonal`,
  `Papers.arxiv_2606_07169.rss_smul_add_toEuclideanLin`,
  `Papers.arxiv_2606_07169.leverage`, `Papers.arxiv_2606_07169.leverage_nonneg`.
- **Gaussian linear-model log-likelihood discrepancies**:
  `Papers.arxiv_2606_07169.gaussLogLikKnown`,
  `Papers.arxiv_2606_07169.gaussLogLikUnknown`, density bridges
  `Papers.arxiv_2606_07169.gaussLogLikKnown_eq_log_multivariateGaussianPDFReal`,
  `Papers.arxiv_2606_07169.gaussLogLikUnknown_eq_log_multivariateGaussianPDFReal`, and
  measurability lemmas.
- **Generic PPC $p$-value, learning-rate selector, and effective grid**:
  `Papers.arxiv_2606_07169.ppcPValue`, `Papers.arxiv_2606_07169.ppcPValue_eq_integral`,
  `Papers.arxiv_2606_07169.ppcSelector`, `Papers.arxiv_2606_07169.ppcSelector_eq_top_iff`,
  `Papers.arxiv_2606_07169.ppcSelector_eq_coe_iff`,
  `Papers.arxiv_2606_07169.ppcSelector_eq_min_of_forall_le`,
  `Papers.arxiv_2606_07169.ppcSelector_eq_min'_of_forall_le`,
  `Papers.arxiv_2606_07169.ppcSelector_congr`, `Papers.arxiv_2606_07169.effectiveGrid`.
- **Power posteriors and PPC $p$-values for known-variance, unknown-variance, and ridge models**:
  `Papers.arxiv_2606_07169.powerPosteriorKnown`, `Papers.arxiv_2606_07169.ppcPValueKnown`,
  `Papers.arxiv_2606_07169.refPriorWeight`, `Papers.arxiv_2606_07169.powerPosteriorUnknown`,
  `Papers.arxiv_2606_07169.ppcPValueUnknown`,
  `Papers.arxiv_2606_07169.ppcPValueUnknownExact`,
  `Papers.arxiv_2606_07169.powerPosteriorRidge`, `Papers.arxiv_2606_07169.ppcPValueRidge`,
  `Papers.arxiv_2606_07169.ppcPValueUnknownPlugin`.

## Source correspondence

From `main.tex`:

- Section 2: `ppcPValue`, `ppcPValue_eq_integral`,
  `ppcSelector`, `effectiveGrid`, `olsBetaHat`, `rss`.
- Section 3: `gaussLogLikKnown`, `powerPosteriorKnown`, `ppcPValueKnown`.
- Section 4 (`\label{thm:unknown}`, Prior sensitivity):
  `gaussLogLikUnknown`, `refPriorWeight`, `powerPosteriorUnknown`, `ppcPValueUnknown`,
  `ppcPValueUnknownExact`, `ppcPValueUnknownPlugin`, `powerPosteriorRidge`, `ppcPValueRidge`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_07169

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped RealInnerProductSpace Matrix

/-! ### OLS and RSS Bridges on Euclidean Space -/

section OLSBridges

private lemma norm_sq_euclideanSpace {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ^ 2 = ∑ i : Fin n, (z i) ^ 2 := by
  simpa using EuclideanSpace.real_norm_sq_eq z

private lemma inner_toEuclideanLin_eq_dotProduct {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, M.toEuclideanLin u⟫ = u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact mul_comm _ _

private lemma norm_sq_sub_toEuclideanLin_eq_olsObjective {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) :
    ‖y - X.toEuclideanLin β‖ ^ 2 = olsObjective X y.ofLp β.ofLp := by
  rw [norm_sq_euclideanSpace, olsObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Ordinary least-squares coefficient estimator $\hat{\beta} = (X^\top X)^{-1} X^\top y$ lifted
to `EuclideanSpace ℝ (Fin d)`. -/
def olsBetaHat {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (multipleOlsEstimate X y.ofLp)

/-- Unfolding equation for `olsBetaHat`. -/
lemma olsBetaHat_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    olsBetaHat X y = WithLp.toLp 2 (multipleOlsEstimate X y.ofLp) := rfl

/-- Coordinatewise evaluation of `olsBetaHat`. -/
@[simp, grind =]
lemma olsBetaHat_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin d) :
    olsBetaHat X y j = multipleOlsEstimate X y.ofLp j := rfl

/-- Underlying coordinate vector of `olsBetaHat`. -/
@[simp]
lemma ofLp_olsBetaHat {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    (olsBetaHat X y).ofLp = multipleOlsEstimate X y.ofLp := rfl

private lemma olsBetaHat_eq_toEuclideanLin {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    olsBetaHat X y = ((gramMatrix X)⁻¹ * Xᵀ).toEuclideanLin y := by
  ext j
  simp [olsBetaHat_def, multipleOlsEstimate_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_mulVec]

/-- Continuity of `olsBetaHat X` as a function of the response vector `y`. -/
@[fun_prop]
theorem continuous_olsBetaHat {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Continuous (olsBetaHat X) := by
  have h : olsBetaHat X = ((gramMatrix X)⁻¹ * Xᵀ).toEuclideanLin :=
    funext (olsBetaHat_eq_toEuclideanLin X)
  rw [h]
  exact (((gramMatrix X)⁻¹ * Xᵀ).toEuclideanLin).continuous_of_finiteDimensional

/-- Measurability of `olsBetaHat X` as a function of the response vector `y`. -/
@[fun_prop]
theorem measurable_olsBetaHat {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (olsBetaHat X) :=
  (continuous_olsBetaHat X).measurable

/-- Residual sum of squares $\mathrm{RSS} = \|y - X \hat{\beta}\|^2$ for design matrix `X` and
response vector `y`. -/
def rss {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  olsObjective X y.ofLp (multipleOlsEstimate X y.ofLp)

/-- Unfolding equation for `rss`. -/
lemma rss_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    rss X y = olsObjective X y.ofLp (multipleOlsEstimate X y.ofLp) := rfl

/-- The residual sum of squares is unconditionally nonnegative. -/
lemma rss_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ rss X y :=
  olsObjective_nonneg X y.ofLp (multipleOlsEstimate X y.ofLp)

/-- Squared Euclidean norm representation $\mathrm{RSS}(X, y) = \|y - X \hat{\beta}\|^2$. -/
theorem rss_eq_norm_sq_sub_olsBetaHat {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    rss X y = ‖y - X.toEuclideanLin (olsBetaHat X y)‖ ^ 2 := by
  rw [rss_def, ← ofLp_olsBetaHat X y, ← norm_sq_sub_toEuclideanLin_eq_olsObjective]

/-- Continuity of `rss X` as a function of the response vector `y`. -/
@[fun_prop]
theorem continuous_rss {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Continuous (rss X) := by
  have h : rss X = fun y ↦ ‖y - X.toEuclideanLin (olsBetaHat X y)‖ ^ 2 :=
    funext (rss_eq_norm_sq_sub_olsBetaHat X)
  rw [h]
  have hlin : Continuous (X.toEuclideanLin :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :=
    X.toEuclideanLin.continuous_of_finiteDimensional
  fun_prop

/-- Measurability of `rss X` as a function of the response vector `y`. -/
@[fun_prop]
theorem measurable_rss {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (rss X) :=
  (continuous_rss X).measurable

/-- Exact quadratic decomposition
$\|y - X\beta\|^2 = \mathrm{RSS} + (\beta - \hat{\beta})^\top X^\top X (\beta - \hat{\beta})$
under invertible Gram matrix. -/
theorem norm_sq_sub_toEuclideanLin_eq_rss_add {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) :
    ‖y - X.toEuclideanLin β‖ ^ 2 =
      rss X y + ⟪β - olsBetaHat X y, (gramMatrix X).toEuclideanLin (β - olsBetaHat X y)⟫ := by
  rw [norm_sq_sub_toEuclideanLin_eq_olsObjective, rss_def,
    olsObjective_eq_add_of_normalEq (gramMatrix_mulVec_multipleOlsEstimate hX y.ofLp) β.ofLp,
    inner_toEuclideanLin_eq_dotProduct]
  congr 1
  rw [← ofLp_olsBetaHat X y]
  change ∑ i : Fin n, (X *ᵥ (β - olsBetaHat X y).ofLp) i ^ 2 = _
  rw [dotProduct_gramMatrix_mulVec]

/-- Under invertible Gram matrix, orthogonal projection of `y` onto `range X` recovers the OLS
fitted vector `X.toEuclideanLin (olsBetaHat X y)`. -/
theorem starProjection_range_toEuclideanLin_eq {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : EuclideanSpace ℝ (Fin n)) :
    (LinearMap.range X.toEuclideanLin).starProjection y = X.toEuclideanLin (olsBetaHat X y) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self _ _) ?_
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨v, rfl⟩
  have hres : (y - X.toEuclideanLin (olsBetaHat X y)).ofLp = multipleOlsResidual X y.ofLp := by
    ext i
    simp [multipleOlsResidual_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hinner : ⟪X.toEuclideanLin v, y - X.toEuclideanLin (olsBetaHat X y)⟫ =
      v.ofLp ⬝ᵥ (Xᵀ *ᵥ multipleOlsResidual X y.ofLp) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← hres]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact mul_comm _ _
  rw [hinner, transpose_mulVec_multipleOlsResidual hX y.ofLp, dotProduct_zero]

/-- Under invertible Gram matrix, the OLS residual equals the orthogonal-complement projection of
`y` onto `(range X)ᗮ`. -/
theorem starProjection_orthogonal_range_toEuclideanLin_eq {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : IsUnit (gramMatrix X).det)
    (y : EuclideanSpace ℝ (Fin n)) :
    (LinearMap.range X.toEuclideanLin)ᗮ.starProjection y =
      y - X.toEuclideanLin (olsBetaHat X y) := by
  rw [Submodule.starProjection_orthogonal_val, starProjection_range_toEuclideanLin_eq hX y]

/-- Residual sum of squares equals the squared norm of the orthogonal projection of `y` onto
`(range X)ᗮ` whenever `gramMatrix X` has invertible determinant. -/
theorem rss_eq_norm_sq_starProjection_orthogonal {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : EuclideanSpace ℝ (Fin n)) :
    rss X y = ‖(LinearMap.range X.toEuclideanLin)ᗮ.starProjection y‖ ^ 2 := by
  rw [starProjection_orthogonal_range_toEuclideanLin_eq hX y, rss_eq_norm_sq_sub_olsBetaHat]

/-- Scale-location equivariance of the residual sum of squares under transformations
`y ↦ c • y + X b` when `gramMatrix X` has invertible determinant. -/
theorem rss_smul_add_toEuclideanLin {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : IsUnit (gramMatrix X).det) (c : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin d)) :
    rss X (c • y + X.toEuclideanLin b) = c ^ 2 * rss X y := by
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (LinearMap.range X.toEuclideanLin)ᗮ
  have hzero : K.starProjection (X.toEuclideanLin b) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ b)
  rw [rss_eq_norm_sq_starProjection_orthogonal hX, rss_eq_norm_sq_starProjection_orthogonal hX,
    map_add, map_smul, hzero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Predictive leverage quadratic form $x^\top (X^\top X)^{-1} x$ for a design matrix `X` and
covariate vector `x : EuclideanSpace ℝ (Fin d)`. -/
def leverage {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪x, (gramMatrix X)⁻¹.toEuclideanLin x⟫

/-- Unfolding equation for `leverage`. -/
lemma leverage_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    leverage X = fun x ↦ ⟪x, (gramMatrix X)⁻¹.toEuclideanLin x⟫ := rfl

/-- Pointwise evaluation of `leverage`. -/
@[simp, grind =]
lemma leverage_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    leverage X x = ⟪x, (gramMatrix X)⁻¹.toEuclideanLin x⟫ := rfl

/-- Leverage is nonnegative whenever `gramMatrix X` is positive definite. -/
theorem leverage_nonneg {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hG : (gramMatrix X).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ leverage X x := by
  rw [leverage_apply]
  exact (Matrix.isPositive_toEuclideanLin_iff.mpr hG.inv.posSemidef).inner_nonneg_right x

end OLSBridges

/-! ### Gaussian Linear Model Log-Likelihood Discrepancies -/

section LogLikelihoods

/-- Log-likelihood discrepancy $T(z, \beta) = -\frac{n}{2}\log(2\pi\sigma_0^2) -
\|z - X\beta\|^2 / (2\sigma_0^2)$ in the known-variance Gaussian linear model. -/
def gaussLogLikKnown (σ₀ : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(n : ℝ) / 2 * Real.log (2 * Real.pi * σ₀ ^ 2) - ‖z - X.toEuclideanLin β‖ ^ 2 / (2 * σ₀ ^ 2)

/-- Unfolding equation for `gaussLogLikKnown`. -/
lemma gaussLogLikKnown_def (σ₀ : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    gaussLogLikKnown σ₀ X = fun z β ↦
      -(n : ℝ) / 2 * Real.log (2 * Real.pi * σ₀ ^ 2) -
        ‖z - X.toEuclideanLin β‖ ^ 2 / (2 * σ₀ ^ 2) := rfl

/-- Pointwise evaluation of `gaussLogLikKnown`. -/
@[simp, grind =]
lemma gaussLogLikKnown_apply (σ₀ : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) :
    gaussLogLikKnown σ₀ X z β =
      -(n : ℝ) / 2 * Real.log (2 * Real.pi * σ₀ ^ 2) -
        ‖z - X.toEuclideanLin β‖ ^ 2 / (2 * σ₀ ^ 2) := rfl

/-- Log-likelihood discrepancy $T(z, (\beta, \sigma^2)) = -\frac{n}{2}\log(2\pi\sigma^2) -
\|z - X\beta\|^2 / (2\sigma^2)$ in the unknown-variance Gaussian linear model. -/
def gaussLogLikUnknown {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) (σ2 : ℝ) : ℝ :=
  -(n : ℝ) / 2 * Real.log (2 * Real.pi * σ2) - ‖z - X.toEuclideanLin β‖ ^ 2 / (2 * σ2)

/-- Unfolding equation for `gaussLogLikUnknown`. -/
lemma gaussLogLikUnknown_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    gaussLogLikUnknown X = fun z β σ2 ↦
      -(n : ℝ) / 2 * Real.log (2 * Real.pi * σ2) - ‖z - X.toEuclideanLin β‖ ^ 2 / (2 * σ2) := rfl

/-- Pointwise evaluation of `gaussLogLikUnknown`. -/
@[simp, grind =]
lemma gaussLogLikUnknown_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) (σ2 : ℝ) :
    gaussLogLikUnknown X z β σ2 =
      -(n : ℝ) / 2 * Real.log (2 * Real.pi * σ2) - ‖z - X.toEuclideanLin β‖ ^ 2 / (2 * σ2) := rfl

/-- Known-variance log-likelihood equals `gaussLogLikUnknown` evaluated at `σ₀ ^ 2`. -/
lemma gaussLogLikKnown_eq_gaussLogLikUnknown (σ₀ : ℝ) {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) :
    gaussLogLikKnown σ₀ X z β = gaussLogLikUnknown X z β (σ₀ ^ 2) := rfl

/-- Exact identification of `gaussLogLikUnknown` with the logarithm of the isotropic multivariate
Gaussian probability density for `0 < σ2`. -/
theorem gaussLogLikUnknown_eq_log_multivariateGaussianPDFReal {σ2 : ℝ} (hσ2 : 0 < σ2)
    {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) :
    gaussLogLikUnknown X z β σ2 =
      Real.log (multivariateGaussianPDFReal (X.toEuclideanLin β) (σ2 • 1) z) := by
  rw [multivariateGaussianPDFReal_smul_one (X.toEuclideanLin β) hσ2 z, Fintype.card_fin]
  have h1 : (2 * Real.pi * σ2) ^ (-(n : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h2 : Real.exp (-‖z - X.toEuclideanLin β‖ ^ 2 / (2 * σ2)) ≠ 0 := Real.exp_ne_zero _
  rw [Real.log_mul h1 h2, Real.log_rpow (by positivity), Real.log_exp, gaussLogLikUnknown_apply]
  ring

/-- Exact identification of `gaussLogLikKnown` with the logarithm of the isotropic multivariate
Gaussian probability density for `0 < σ₀`. -/
theorem gaussLogLikKnown_eq_log_multivariateGaussianPDFReal {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) :
    gaussLogLikKnown σ₀ X z β =
      Real.log (multivariateGaussianPDFReal (X.toEuclideanLin β) (σ₀ ^ 2 • 1) z) := by
  rw [gaussLogLikKnown_eq_gaussLogLikUnknown,
    gaussLogLikUnknown_eq_log_multivariateGaussianPDFReal (sq_pos_of_pos hσ₀)]

/-- Evaluated at the OLS estimate `olsBetaHat X y`, `gaussLogLikKnown` depends on `y` only through
`rss X y`. -/
theorem gaussLogLikKnown_olsBetaHat (σ₀ : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    gaussLogLikKnown σ₀ X y (olsBetaHat X y) =
      -(n : ℝ) / 2 * Real.log (2 * Real.pi * σ₀ ^ 2) - rss X y / (2 * σ₀ ^ 2) := by
  rw [gaussLogLikKnown_apply, ← rss_eq_norm_sq_sub_olsBetaHat]

/-- Evaluated at the OLS estimate `olsBetaHat X y`, `gaussLogLikUnknown` depends on `y` only
through `rss X y`. -/
theorem gaussLogLikUnknown_olsBetaHat {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (σ2 : ℝ) :
    gaussLogLikUnknown X y (olsBetaHat X y) σ2 =
      -(n : ℝ) / 2 * Real.log (2 * Real.pi * σ2) - rss X y / (2 * σ2) := by
  rw [gaussLogLikUnknown_apply, ← rss_eq_norm_sq_sub_olsBetaHat]

/-- Measurability of compositions with `gaussLogLikKnown`. -/
@[fun_prop]
theorem measurable_gaussLogLikKnown_comp {α : Type*} [MeasurableSpace α]
    (σ₀ : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {z : α → EuclideanSpace ℝ (Fin n)} {β : α → EuclideanSpace ℝ (Fin d)}
    (hz : Measurable z) (hβ : Measurable β) :
    Measurable (fun a ↦ gaussLogLikKnown σ₀ X (z a) (β a)) := by
  have hlin : Measurable (X.toEuclideanLin :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :=
    X.toEuclideanLin.continuous_of_finiteDimensional.measurable
  simp_rw [gaussLogLikKnown_apply]
  fun_prop

/-- Joint measurability of `gaussLogLikKnown` in `(z, β)`. -/
@[fun_prop]
theorem measurable_gaussLogLikKnown (σ₀ : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) ↦
      gaussLogLikKnown σ₀ X p.1 p.2) :=
  measurable_gaussLogLikKnown_comp σ₀ X measurable_fst measurable_snd

/-- Measurability of compositions with `gaussLogLikUnknown`. -/
@[fun_prop]
theorem measurable_gaussLogLikUnknown_comp {α : Type*} [MeasurableSpace α]
    {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {z : α → EuclideanSpace ℝ (Fin n)} {β : α → EuclideanSpace ℝ (Fin d)} {σ2 : α → ℝ}
    (hz : Measurable z) (hβ : Measurable β) (hσ2 : Measurable σ2) :
    Measurable (fun a ↦ gaussLogLikUnknown X (z a) (β a) (σ2 a)) := by
  have hlin : Measurable (X.toEuclideanLin :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :=
    X.toEuclideanLin.continuous_of_finiteDimensional.measurable
  simp_rw [gaussLogLikUnknown_apply]
  fun_prop

/-- Joint measurability of `gaussLogLikUnknown` in `(z, (β, σ²))`. -/
@[fun_prop]
theorem measurable_gaussLogLikUnknown {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      gaussLogLikUnknown X p.1 p.2.1 p.2.2) :=
  measurable_gaussLogLikUnknown_comp X measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

end LogLikelihoods

/-! ### Generic PPC $p$-Value, Learning-Rate Selector, and Effective Grid -/

section GenericPPC

/-- Posterior predictive check (PPC) $p$-value
$\mathrm{P}(T(y^{\mathrm{rep}}, \theta) < T(y, \hat{\theta}))$ under posterior law `post`,
untempered sampling kernel `samplingLaw`, discrepancy `T`, observed data `y`, and posterior
summary `θhat`. -/
def ppcPValue {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (post : Measure Θ) (samplingLaw : Θ → Measure (EuclideanSpace ℝ (Fin n)))
    (T : EuclideanSpace ℝ (Fin n) → Θ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (θhat : Θ) : ℝ :=
  (post.bind (fun θ ↦ (samplingLaw θ).map (fun z ↦ (θ, z)))).real
    {p | T p.2 p.1 < T y θhat}

/-- Unfolding equation for `ppcPValue`. -/
lemma ppcPValue_def {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (post : Measure Θ) (samplingLaw : Θ → Measure (EuclideanSpace ℝ (Fin n)))
    (T : EuclideanSpace ℝ (Fin n) → Θ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (θhat : Θ) :
    ppcPValue post samplingLaw T y θhat =
      (post.bind (fun θ ↦ (samplingLaw θ).map (fun z ↦ (θ, z)))).real
        {p | T p.2 p.1 < T y θhat} := rfl

/-- Nonnegativity of `ppcPValue`. -/
lemma ppcPValue_nonneg {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (post : Measure Θ) (samplingLaw : Θ → Measure (EuclideanSpace ℝ (Fin n)))
    (T : EuclideanSpace ℝ (Fin n) → Θ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (θhat : Θ) :
    0 ≤ ppcPValue post samplingLaw T y θhat :=
  measureReal_nonneg

private lemma measurable_prodMap_samplingLaw {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (samplingLaw : Θ → Measure (EuclideanSpace ℝ (Fin n)))
    [∀ θ, IsProbabilityMeasure (samplingLaw θ)] (hsamp : Measurable samplingLaw) :
    Measurable (fun θ ↦ (samplingLaw θ).map (fun z ↦ (θ, z))) := by
  let κ : Kernel Θ (EuclideanSpace ℝ (Fin n)) := ⟨samplingLaw, hsamp⟩
  have hmk : IsMarkovKernel κ := ⟨fun θ ↦ inferInstance⟩
  refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
  have hfun : (fun θ ↦ ((samplingLaw θ).map (fun z ↦ (θ, z))) t) =
      fun θ ↦ κ θ (Prod.mk θ ⁻¹' t) := by
    ext θ
    exact Measure.map_apply measurable_prodMk_left ht
  rw [hfun]
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) ht

/-- A PPC $p$-value against probability measures `post` and `samplingLaw` is at most `1`. -/
theorem ppcPValue_le_one {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (post : Measure Θ) [IsProbabilityMeasure post]
    (samplingLaw : Θ → Measure (EuclideanSpace ℝ (Fin n)))
    [∀ θ, IsProbabilityMeasure (samplingLaw θ)] (hsamp : Measurable samplingLaw)
    (T : EuclideanSpace ℝ (Fin n) → Θ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (θhat : Θ) :
    ppcPValue post samplingLaw T y θhat ≤ 1 := by
  let ν : Measure (Θ × EuclideanSpace ℝ (Fin n)) :=
    post.bind (fun θ ↦ (samplingLaw θ).map (fun z ↦ (θ, z)))
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have hm := measurable_prodMap_samplingLaw samplingLaw hsamp
    rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
    have h1 : ∀ θ, ((samplingLaw θ).map (fun z ↦ (θ, z))) Set.univ = 1 := fun θ ↦ by
      rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    simp [h1]
  rw [ppcPValue_def]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Exact disintegration of `ppcPValue` as the posterior expectation of the conditional
tail probability `(samplingLaw θ).real {z | T z θ < T y θhat}`. -/
theorem ppcPValue_eq_integral {Θ : Type*} [MeasurableSpace Θ] {n : ℕ}
    (post : Measure Θ)
    (samplingLaw : Θ → Measure (EuclideanSpace ℝ (Fin n)))
    [∀ θ, IsProbabilityMeasure (samplingLaw θ)] (hsamp : Measurable samplingLaw)
    {T : EuclideanSpace ℝ (Fin n) → Θ → ℝ}
    (hT : Measurable (fun p : Θ × EuclideanSpace ℝ (Fin n) ↦ T p.2 p.1))
    (y : EuclideanSpace ℝ (Fin n)) (θhat : Θ) :
    ppcPValue post samplingLaw T y θhat =
      ∫ θ, (samplingLaw θ).real {z | T z θ < T y θhat} ∂post := by
  let κ : Kernel Θ (EuclideanSpace ℝ (Fin n)) := ⟨samplingLaw, hsamp⟩
  have hmk : IsMarkovKernel κ := ⟨fun θ ↦ inferInstance⟩
  let S : Set (Θ × EuclideanSpace ℝ (Fin n)) := {p | T p.2 p.1 < T y θhat}
  have hS : MeasurableSet S := measurableSet_lt hT measurable_const
  have hm := measurable_prodMap_samplingLaw samplingLaw hsamp
  have hmeas_sec : Measurable (fun θ ↦ κ θ (Prod.mk θ ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left (κ := κ) hS
  have hfin : ∀ᵐ θ ∂post, κ θ (Prod.mk θ ⁻¹' S) < ⊤ :=
    Filter.Eventually.of_forall fun θ ↦ measure_lt_top _ _
  rw [ppcPValue_def, measureReal_def, Measure.bind_apply hS hm.aemeasurable]
  have heq : (fun θ ↦ ((samplingLaw θ).map (fun z ↦ (θ, z))) S) =
      fun θ ↦ κ θ (Prod.mk θ ⁻¹' S) := by
    ext θ
    exact Measure.map_apply measurable_prodMk_left hS
  rw [heq, ← integral_toReal hmeas_sec.aemeasurable hfin]
  rfl

/-- PPC learning-rate selector $\eta^\star = \min\{\eta \in \mathcal{G} : p(\eta) \ge \alpha\}$,
taking the value `⊤ : WithTop ℝ` when no grid point is accepted. -/
def ppcSelector (G : Finset ℝ) (p : ℝ → ℝ) (α : ℝ) : WithTop ℝ :=
  (G.filter (fun η ↦ α ≤ p η)).min

/-- Unfolding equation for `ppcSelector`. -/
lemma ppcSelector_def (G : Finset ℝ) (p : ℝ → ℝ) (α : ℝ) :
    ppcSelector G p α = (G.filter (fun η ↦ α ≤ p η)).min := rfl

/-- `ppcSelector` returns `⊤` if and only if every point of `G` is rejected (`p η < α`). -/
theorem ppcSelector_eq_top_iff (G : Finset ℝ) (p : ℝ → ℝ) (α : ℝ) :
    ppcSelector G p α = ⊤ ↔ ∀ η ∈ G, p η < α := by
  rw [ppcSelector_def, Finset.min_eq_top, Finset.filter_eq_empty_iff]
  simp only [not_le]

/-- `ppcSelector` returns `↑ηStar` if and only if `ηStar` is the minimum accepted grid point in `G`.
-/
theorem ppcSelector_eq_coe_iff (G : Finset ℝ) (p : ℝ → ℝ) (α ηStar : ℝ) :
    ppcSelector G p α = (ηStar : WithTop ℝ) ↔
      ηStar ∈ G ∧ α ≤ p ηStar ∧ ∀ η ∈ G, α ≤ p η → ηStar ≤ η := by
  rw [ppcSelector_def]
  constructor
  · intro h
    have hmem : ηStar ∈ G.filter (fun η ↦ α ≤ p η) := Finset.mem_of_min h
    rw [Finset.mem_filter] at hmem
    refine ⟨hmem.1, hmem.2, fun η hη hpη ↦ ?_⟩
    exact Finset.min_le_of_eq (Finset.mem_filter.mpr ⟨hη, hpη⟩) h
  · rintro ⟨hmem, hp, hmin⟩
    have hfilt : ηStar ∈ G.filter (fun η ↦ α ≤ p η) := Finset.mem_filter.mpr ⟨hmem, hp⟩
    rw [← Finset.coe_min' ⟨ηStar, hfilt⟩]
    congr 1
    exact le_antisymm (Finset.min'_le _ _ hfilt)
      (Finset.le_min' _ _ _ fun η hη ↦
        hmin η (Finset.mem_filter.mp hη).1 (Finset.mem_filter.mp hη).2)

/-- When all grid points in a nonempty grid `G` are accepted, `ppcSelector` returns the grid
minimum `↑(G.min' hne)`. -/
theorem ppcSelector_eq_min'_of_forall_le {G : Finset ℝ} (hne : G.Nonempty) (p : ℝ → ℝ)
    (α : ℝ) (h : ∀ η ∈ G, α ≤ p η) :
    ppcSelector G p α = ↑(G.min' hne) := by
  rw [ppcSelector_def, Finset.filter_eq_self.mpr (fun η hη ↦ h η hη), Finset.coe_min' hne]

/-- When all grid points in a nonempty grid `G` are accepted, `ppcSelector` returns `↑(G.min' hne)`
(companion alias to `ppcSelector_eq_min'_of_forall_le`). -/
theorem ppcSelector_eq_min_of_forall_le {G : Finset ℝ} (hne : G.Nonempty) (p : ℝ → ℝ)
    (α : ℝ) (h : ∀ η ∈ G, α ≤ p η) :
    ppcSelector G p α = ↑(G.min' hne) :=
  ppcSelector_eq_min'_of_forall_le hne p α h

/-- When all grid points in `G` are accepted, `ppcSelector` equals `G.min`. -/
theorem ppcSelector_eq_finset_min_of_forall_le (G : Finset ℝ) (p : ℝ → ℝ) (α : ℝ)
    (h : ∀ η ∈ G, α ≤ p η) :
    ppcSelector G p α = G.min := by
  rw [ppcSelector_def, Finset.filter_eq_self.mpr (fun η hη ↦ h η hη)]

/-- Congruence of `ppcSelector` under pointwise agreement on `G`. -/
theorem ppcSelector_congr {G : Finset ℝ} {p q : ℝ → ℝ} {α : ℝ}
    (hpq : ∀ η ∈ G, p η = q η) :
    ppcSelector G p α = ppcSelector G q α := by
  rw [ppcSelector_def, ppcSelector_def]
  congr 1
  exact Finset.filter_congr fun η hη ↦ by rw [hpq η hη]

/-- Effective admissible grid $\mathcal{G}_+ = \{\eta \in \mathcal{G} : \eta n > d + 2\}$ ensuring
a finite posterior mean of $\sigma^2$ in the unknown-variance reference-prior model. -/
def effectiveGrid (n d : ℕ) (G : Finset ℝ) : Finset ℝ :=
  G.filter (fun η ↦ (d : ℝ) + 2 < η * (n : ℝ))

/-- Unfolding equation for `effectiveGrid`. -/
lemma effectiveGrid_def (n d : ℕ) (G : Finset ℝ) :
    effectiveGrid n d G = G.filter (fun η ↦ (d : ℝ) + 2 < η * (n : ℝ)) := rfl

/-- Membership characterization for `effectiveGrid`. -/
@[simp, grind =]
lemma mem_effectiveGrid {n d : ℕ} {G : Finset ℝ} {η : ℝ} :
    η ∈ effectiveGrid n d G ↔ η ∈ G ∧ (d : ℝ) + 2 < η * (n : ℝ) := by
  rw [effectiveGrid_def, Finset.mem_filter]

end GenericPPC

/-! ### Power Posteriors and PPC $p$-Values across Model Regimes -/

section PowerPosteriors

/-- Known-variance flat-prior power posterior $\pi_\eta(\beta \mid y) \propto
p(y \mid \beta, \sigma_0^2)^\eta$ on `EuclideanSpace ℝ (Fin d)`. -/
def powerPosteriorKnown (σ₀ η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.gibbsPosterior volume (fun β ↦ -η * gaussLogLikKnown σ₀ X y β)

/-- Unfolding equation for `powerPosteriorKnown`. -/
lemma powerPosteriorKnown_def (σ₀ η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    powerPosteriorKnown σ₀ η X y =
      ProbabilityTheory.gibbsPosterior volume (fun β ↦ -η * gaussLogLikKnown σ₀ X y β) := rfl

/-- Known-variance flat-prior PPC $p$-value using the posterior mean
$\hat{\beta}_\eta = \mathbb{E}_{\pi_\eta}[\beta \mid y]$. -/
def ppcPValueKnown (σ₀ η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ppcPValue (powerPosteriorKnown σ₀ η X y)
    (fun β ↦ multivariateGaussian (X.toEuclideanLin β) (σ₀ ^ 2 • 1))
    (gaussLogLikKnown σ₀ X) y (∫ β, β ∂(powerPosteriorKnown σ₀ η X y))

/-- Unfolding equation for `ppcPValueKnown`. -/
lemma ppcPValueKnown_def (σ₀ η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ppcPValueKnown σ₀ η X y =
      ppcPValue (powerPosteriorKnown σ₀ η X y)
        (fun β ↦ multivariateGaussian (X.toEuclideanLin β) (σ₀ ^ 2 • 1))
        (gaussLogLikKnown σ₀ X) y (∫ β, β ∂(powerPosteriorKnown σ₀ η X y)) := rfl

/-- Jeffreys/reference prior weight
$\pi(\beta, \sigma^2) \propto (\sigma^2)^{-1} \mathbf{1}_{\sigma^2 > 0}$. -/
def refPriorWeight {d : ℕ} (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  if 0 < p.2 then p.2⁻¹ else 0

/-- Unfolding equation for `refPriorWeight`. -/
lemma refPriorWeight_def {d : ℕ} :
    (refPriorWeight : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) =
      fun p ↦ if 0 < p.2 then p.2⁻¹ else 0 := rfl

/-- Pointwise evaluation of `refPriorWeight`. -/
@[simp, grind =]
lemma refPriorWeight_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    refPriorWeight p = if 0 < p.2 then p.2⁻¹ else 0 := rfl

/-- On `0 < p.2`, `refPriorWeight p = p.2⁻¹`. -/
lemma refPriorWeight_pos {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × ℝ} (hp : 0 < p.2) :
    refPriorWeight p = p.2⁻¹ := by
  rw [refPriorWeight_apply, ite_eq_left hp]

/-- On `p.2 ≤ 0`, `refPriorWeight p = 0`. -/
lemma refPriorWeight_nonpos {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × ℝ} (hp : p.2 ≤ 0) :
    refPriorWeight p = 0 := by
  rw [refPriorWeight_apply, ite_eq_right (not_lt.mpr hp)]

/-- Nonnegativity of `refPriorWeight`. -/
lemma refPriorWeight_nonneg {d : ℕ} (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    0 ≤ refPriorWeight p := by
  rw [refPriorWeight_apply]
  split_ifs with h
  · positivity
  · exact le_rfl

/-- Measurability of `refPriorWeight`. -/
@[fun_prop]
theorem measurable_refPriorWeight {d : ℕ} :
    Measurable (refPriorWeight : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) := by
  rw [refPriorWeight_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    measurable_snd.inv measurable_const

/-- Unknown-variance reference-prior power posterior
$\pi_\eta(\beta, \sigma^2 \mid y) \propto (\sigma^2)^{-1} \mathbf{1}_{\sigma^2 > 0} \,
p(y \mid \beta, \sigma^2)^\eta$. -/
def powerPosteriorUnknown (η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  ProbabilityTheory.weightedGibbsPosterior (volume.prod volume) refPriorWeight
    (fun p ↦ -η * gaussLogLikUnknown X y p.1 p.2)

/-- Unfolding equation for `powerPosteriorUnknown`. -/
lemma powerPosteriorUnknown_def (η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    powerPosteriorUnknown η X y =
      ProbabilityTheory.weightedGibbsPosterior (volume.prod volume) refPriorWeight
        (fun p ↦ -η * gaussLogLikUnknown X y p.1 p.2) := rfl

/-- Unknown-variance reference-prior PPC $p$-value using the joint posterior mean
$(\mathbb{E}_{\pi_\eta}[\beta \mid y], \mathbb{E}_{\pi_\eta}[\sigma^2 \mid y])$. -/
def ppcPValueUnknown (η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ppcPValue (powerPosteriorUnknown η X y)
    (fun p ↦ multivariateGaussian (X.toEuclideanLin p.1) (p.2 • 1))
    (fun z p ↦ gaussLogLikUnknown X z p.1 p.2) y
    (∫ p, p.1 ∂(powerPosteriorUnknown η X y), ∫ p, p.2 ∂(powerPosteriorUnknown η X y))

/-- Unfolding equation for `ppcPValueUnknown`. -/
lemma ppcPValueUnknown_def (η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ppcPValueUnknown η X y =
      ppcPValue (powerPosteriorUnknown η X y)
        (fun p ↦ multivariateGaussian (X.toEuclideanLin p.1) (p.2 • 1))
        (fun z p ↦ gaussLogLikUnknown X z p.1 p.2) y
        (∫ p, p.1 ∂(powerPosteriorUnknown η X y),
          ∫ p, p.2 ∂(powerPosteriorUnknown η X y)) := rfl

/-- Exact data-free formula
$p_{n, d}(\eta) = \mathrm{P}(W + n \log((\eta n - d - 2) / V) > (\eta n - d - 2) / \eta)$
for independent $W \sim \chi^2_n$ and $V \sim \chi^2_{\eta n - d}$. -/
def ppcPValueUnknownExact (n d : ℕ) (η : ℝ) : ℝ :=
  ((TauCeti.Probability.chiSquaredMeasure n).prod
    (TauCeti.Probability.chiSquaredMeasure (η * (n : ℝ) - d))).real
    {p | (η * (n : ℝ) - d - 2) / η <
      p.1 + (n : ℝ) * Real.log ((η * (n : ℝ) - d - 2) / p.2)}

/-- Unfolding equation for `ppcPValueUnknownExact`. -/
lemma ppcPValueUnknownExact_def (n d : ℕ) (η : ℝ) :
    ppcPValueUnknownExact n d η =
      ((TauCeti.Probability.chiSquaredMeasure n).prod
        (TauCeti.Probability.chiSquaredMeasure (η * (n : ℝ) - d))).real
        {p | (η * (n : ℝ) - d - 2) / η <
          p.1 + (n : ℝ) * Real.log ((η * (n : ℝ) - d - 2) / p.2)} := rfl

/-- Known-variance ridge power posterior under proper prior $\beta \sim N(0, \tau^2 I_d)$. -/
def powerPosteriorRidge (σ₀ τ η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.gibbsPosterior (multivariateGaussian 0 (τ ^ 2 • 1))
    (fun β ↦ -η * gaussLogLikKnown σ₀ X y β)

/-- Unfolding equation for `powerPosteriorRidge`. -/
lemma powerPosteriorRidge_def (σ₀ τ η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    powerPosteriorRidge σ₀ τ η X y =
      ProbabilityTheory.gibbsPosterior (multivariateGaussian 0 (τ ^ 2 • 1))
        (fun β ↦ -η * gaussLogLikKnown σ₀ X y β) := rfl

/-- Known-variance ridge PPC $p$-value under proper prior $\beta \sim N(0, \tau^2 I_d)$. -/
def ppcPValueRidge (σ₀ τ η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ppcPValue (powerPosteriorRidge σ₀ τ η X y)
    (fun β ↦ multivariateGaussian (X.toEuclideanLin β) (σ₀ ^ 2 • 1))
    (gaussLogLikKnown σ₀ X) y (∫ β, β ∂(powerPosteriorRidge σ₀ τ η X y))

/-- Unfolding equation for `ppcPValueRidge`. -/
lemma ppcPValueRidge_def (σ₀ τ η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ppcPValueRidge σ₀ τ η X y =
      ppcPValue (powerPosteriorRidge σ₀ τ η X y)
        (fun β ↦ multivariateGaussian (X.toEuclideanLin β) (σ₀ ^ 2 • 1))
        (gaussLogLikKnown σ₀ X) y (∫ β, β ∂(powerPosteriorRidge σ₀ τ η X y)) := rfl

/-- Unknown-variance reference-prior PPC $p$-value with general scale-equivariant variance
plug-in $\hat{\sigma}^2_\eta = \kappa \cdot \mathrm{RSS}$. -/
def ppcPValueUnknownPlugin (η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (κ : ℝ) : ℝ :=
  ppcPValue (powerPosteriorUnknown η X y)
    (fun p ↦ multivariateGaussian (X.toEuclideanLin p.1) (p.2 • 1))
    (fun z p ↦ gaussLogLikUnknown X z p.1 p.2) y (olsBetaHat X y, κ * rss X y)

/-- Unfolding equation for `ppcPValueUnknownPlugin`. -/
lemma ppcPValueUnknownPlugin_def (η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (κ : ℝ) :
    ppcPValueUnknownPlugin η X y κ =
      ppcPValue (powerPosteriorUnknown η X y)
        (fun p ↦ multivariateGaussian (X.toEuclideanLin p.1) (p.2 • 1))
        (fun z p ↦ gaussLogLikUnknown X z p.1 p.2) y (olsBetaHat X y, κ * rss X y) := rfl

/-- Measurability of the isotropic known-variance Gaussian sampling kernel `β ↦ N(Xβ, σ₀² I)`. -/
@[fun_prop]
theorem measurable_samplingLawKnown (σ₀ : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (fun β : EuclideanSpace ℝ (Fin d) ↦
      multivariateGaussian (X.toEuclideanLin β) (σ₀ ^ 2 • 1)) := by
  have hlin : Measurable (X.toEuclideanLin :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :=
    X.toEuclideanLin.continuous_of_finiteDimensional.measurable
  exact measurable_multivariateGaussian.comp (hlin.prodMk measurable_const)

/-- Measurability of the isotropic unknown-variance Gaussian sampling kernel
`(β, σ²) ↦ N(Xβ, σ² I)`. -/
@[fun_prop]
theorem measurable_samplingLawUnknown {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      multivariateGaussian (X.toEuclideanLin p.1) (p.2 • 1)) := by
  have hlin : Measurable (X.toEuclideanLin :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :=
    X.toEuclideanLin.continuous_of_finiteDimensional.measurable
  exact measurable_multivariateGaussian.comp
    ((hlin.comp measurable_fst).prodMk (measurable_snd.smul_const 1))

/-- Integral representation of `ppcPValueKnown`. -/
theorem ppcPValueKnown_eq_integral (σ₀ η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ppcPValueKnown σ₀ η X y =
      ∫ β, (multivariateGaussian (X.toEuclideanLin β) (σ₀ ^ 2 • 1)).real
        {z | gaussLogLikKnown σ₀ X z β <
          gaussLogLikKnown σ₀ X y (∫ b, b ∂(powerPosteriorKnown σ₀ η X y))}
        ∂(powerPosteriorKnown σ₀ η X y) := by
  rw [ppcPValueKnown_def]
  exact ppcPValue_eq_integral (powerPosteriorKnown σ₀ η X y) _
    (measurable_samplingLawKnown σ₀ X) (by fun_prop) y _

/-- Integral representation of `ppcPValueRidge`. -/
theorem ppcPValueRidge_eq_integral (σ₀ τ η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ppcPValueRidge σ₀ τ η X y =
      ∫ β, (multivariateGaussian (X.toEuclideanLin β) (σ₀ ^ 2 • 1)).real
        {z | gaussLogLikKnown σ₀ X z β <
          gaussLogLikKnown σ₀ X y (∫ b, b ∂(powerPosteriorRidge σ₀ τ η X y))}
        ∂(powerPosteriorRidge σ₀ τ η X y) := by
  rw [ppcPValueRidge_def]
  exact ppcPValue_eq_integral (powerPosteriorRidge σ₀ τ η X y) _
    (measurable_samplingLawKnown σ₀ X) (by fun_prop) y _

/-- Integral representation of `ppcPValueUnknown`. -/
theorem ppcPValueUnknown_eq_integral (η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ppcPValueUnknown η X y =
      ∫ p, (multivariateGaussian (X.toEuclideanLin p.1) (p.2 • 1)).real
        {z | gaussLogLikUnknown X z p.1 p.2 <
          gaussLogLikUnknown X y
            (∫ q, q.1 ∂(powerPosteriorUnknown η X y))
            (∫ q, q.2 ∂(powerPosteriorUnknown η X y))}
        ∂(powerPosteriorUnknown η X y) := by
  rw [ppcPValueUnknown_def]
  exact ppcPValue_eq_integral (powerPosteriorUnknown η X y) _
    (measurable_samplingLawUnknown X) (by fun_prop) y _

/-- Integral representation of `ppcPValueUnknownPlugin`. -/
theorem ppcPValueUnknownPlugin_eq_integral (η : ℝ) {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (κ : ℝ) :
    ppcPValueUnknownPlugin η X y κ =
      ∫ p, (multivariateGaussian (X.toEuclideanLin p.1) (p.2 • 1)).real
        {z | gaussLogLikUnknown X z p.1 p.2 <
          gaussLogLikUnknown X y (olsBetaHat X y) (κ * rss X y)}
        ∂(powerPosteriorUnknown η X y) := by
  rw [ppcPValueUnknownPlugin_def]
  exact ppcPValue_eq_integral (powerPosteriorUnknown η X y) _
    (measurable_samplingLawUnknown X) (by fun_prop) y _

/-- Nonnegativity of `ppcPValueUnknownExact`. -/
lemma ppcPValueUnknownExact_nonneg (n d : ℕ) (η : ℝ) :
    0 ≤ ppcPValueUnknownExact n d η :=
  measureReal_nonneg

/-- Upper bound `ppcPValueUnknownExact n d η ≤ 1` whenever `(d : ℝ) ≤ η * n`. -/
theorem ppcPValueUnknownExact_le_one {n d : ℕ} {η : ℝ} (hη : (d : ℝ) ≤ η * (n : ℝ)) :
    ppcPValueUnknownExact n d η ≤ 1 := by
  have h1 : IsProbabilityMeasure (chiSquaredMeasure n) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  have h2 : IsProbabilityMeasure (chiSquaredMeasure (η * (n : ℝ) - d)) :=
    isProbabilityMeasure_chiSquaredMeasure (sub_nonneg.mpr hη)
  rw [ppcPValueUnknownExact_def]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end PowerPosteriors

end Papers.arxiv_2606_07169

end
