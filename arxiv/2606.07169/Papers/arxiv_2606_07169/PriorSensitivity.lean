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

public import PaperLib.Statistics.Bayesian.RidgePrecision
public import Papers.arxiv_2606_07169.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Quantile

import PaperLib.Statistics.Bayesian.NormalInverseGamma
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Prior Sensitivity under Proper Ridge Priors

Finite-sample analysis of the posterior predictive check (PPC) learning-rate selector in the
known-variance Gaussian linear model equipped with a proper isotropic ridge prior
$\beta \sim N(0, \tau^2 I_d)$, formalizing the prior-sensitivity analysis in Section 4 of
Nam Anh Le (`arXiv:2606.07169v1`).

## Main declarations

- `Papers.arxiv_2606_07169.ridgePriorStrength`, `Papers.arxiv_2606_07169.ridgeBetaHat`:
  effective ridge penalty $\sigma_0^2 / (\eta \tau^2)$ and ridge posterior mean $\hat{\beta}_\eta$,
  with `_def` and `ofLp_ridgeBetaHat` API.
- `Papers.arxiv_2606_07169.powerPosteriorRidge_eq_multivariateGaussian`,
  `Papers.arxiv_2606_07169.isProbabilityMeasure_powerPosteriorRidge`,
  `Papers.arxiv_2606_07169.integral_id_powerPosteriorRidge`: exact conjugate Gaussian power
  posterior
  $N(\hat{\beta}_\eta, (\sigma_0^2 / \eta)(X^\top X + \tfrac{\sigma_0^2}{\eta \tau^2} I_d)^{-1})$
  for arbitrary design matrices without rank assumptions.
- `Papers.arxiv_2606_07169.ppcPValueRidge_eq`: closed-form ridge PPC $p$-value
  $1 - F_{\chi^2_n}(\|y - X\hat{\beta}_\eta\|^2 / \sigma_0^2)$.
- `Papers.arxiv_2606_07169.ppcPValueRidge_eq_of_transpose_mulVec_eq_zero`,
  `Papers.arxiv_2606_07169.norm_sq_sub_ridgeBetaHat_strictAnti_eta`,
  `Papers.arxiv_2606_07169.ppcPValueRidge_strictMono`: exact constancy in $\eta$ when
  $X^\top y = 0$ versus strict monotonicity of $p(\eta)$ when $X^\top y \neq 0$ and $n > 0$.
- `Papers.arxiv_2606_07169.norm_sq_sub_ridgeBetaHat_sub_rss_le`,
  `Papers.arxiv_2606_07169.tendsto_ppcPValueRidge_uniform_on_Ici`,
  `Papers.arxiv_2606_07169.ppcSelector_ppcPValueRidge_eq_min_eventually`: quadratic
  $O((\eta\tau^2)^{-2})$ residual excess bound, uniform convergence to the flat-prior $p$-value on
  $[\eta_0, \infty)$ as $\tau \to \infty$, and eventual collapse of `ppcSelector` to the grid
  floor under diffuse priors when $\mathrm{RSS}/\sigma_0^2 < \chi^2_{n, 1 - \alpha}$.

## Source correspondence

From `main.tex`:

- Section 4 (`Prior sensitivity.` paragraph): `ridgePriorStrength`, `ridgeBetaHat`,
  `powerPosteriorRidge_eq_multivariateGaussian`, `ppcPValueRidge_eq`,
  `ppcPValueRidge_eq_of_transpose_mulVec_eq_zero`, `norm_sq_sub_ridgeBetaHat_strictAnti_eta`,
  `ppcPValueRidge_strictMono`, `norm_sq_sub_ridgeBetaHat_sub_rss_le`,
  `tendsto_ppcPValueRidge_uniform_on_Ici`, `ppcSelector_ppcPValueRidge_eq_min_eventually`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_07169

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

/-! ### Ridge Penalty Strength and Posterior Mean -/

section RidgeDefinitions

/-- Effective ridge penalty strength $\sigma_0^2 / (\eta \tau^2)$ induced by likelihood variance
$\sigma_0^2$, prior scale $\tau$, and learning rate $\eta$. -/
def ridgePriorStrength (σ₀ τ η : ℝ) : ℝ :=
  σ₀ ^ 2 / (η * τ ^ 2)

/-- Unfolding equation for `ridgePriorStrength`. -/
lemma ridgePriorStrength_def (σ₀ τ η : ℝ) :
    ridgePriorStrength σ₀ τ η = σ₀ ^ 2 / (η * τ ^ 2) := rfl

/-- Positivity of `ridgePriorStrength` for strictly positive parameters. -/
lemma ridgePriorStrength_pos {σ₀ τ η : ℝ} (hσ₀ : 0 < σ₀) (hτ : 0 < τ) (hη : 0 < η) :
    0 < ridgePriorStrength σ₀ τ η := by
  rw [ridgePriorStrength_def]
  positivity

/-- Ridge posterior mean
$\hat{\beta}_\eta = (X^\top X + \tfrac{\sigma_0^2}{\eta \tau^2} I_d)^{-1} X^\top y$
lifted to `EuclideanSpace ℝ (Fin d)`. -/
def ridgeBetaHat {n d : ℕ} (σ₀ τ η : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (ridgeMean X (fun _ ↦ σ₀ ^ 2 / (η * τ ^ 2)) y.ofLp)

/-- Unfolding equation for `ridgeBetaHat`. -/
lemma ridgeBetaHat_def {n d : ℕ} (σ₀ τ η : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ridgeBetaHat σ₀ τ η X y =
      WithLp.toLp 2 (ridgeMean X (fun _ ↦ σ₀ ^ 2 / (η * τ ^ 2)) y.ofLp) := rfl

/-- Underlying coordinate vector of `ridgeBetaHat`. -/
@[simp]
lemma ofLp_ridgeBetaHat {n d : ℕ} (σ₀ τ η : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    (ridgeBetaHat σ₀ τ η X y).ofLp = ridgeMean X (fun _ ↦ σ₀ ^ 2 / (η * τ ^ 2)) y.ofLp := rfl

/-- Coordinatewise evaluation of `ridgeBetaHat`. -/
lemma ridgeBetaHat_apply {n d : ℕ} (σ₀ τ η : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin d) :
    ridgeBetaHat σ₀ τ η X y j = ridgeMean X (fun _ ↦ σ₀ ^ 2 / (η * τ ^ 2)) y.ofLp j := rfl

end RidgeDefinitions

/-! ### Private Euclidean and Matrix Helpers -/

section PrivateHelpers

private lemma inner_toEuclideanLin_self_eq_dotProduct {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, M.toEuclideanLin u⟫ = u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
  have hof : (M.toEuclideanLin u).ofLp = M *ᵥ u.ofLp :=
    Matrix.ofLp_toLpLin (p := 2) (q := 2) M u
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (M.toEuclideanLin u) j = (M *ᵥ u.ofLp) j := congrFun hof j
  rw [hj, mul_comm]

private lemma norm_sq_sub_toEuclideanLin_eq_dotProduct {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) :
    ‖y - X.toEuclideanLin β‖ ^ 2 = (y.ofLp - X *ᵥ β.ofLp) ⬝ᵥ (y.ofLp - X *ᵥ β.ofLp) := by
  have hof : (X.toEuclideanLin β).ofLp = X *ᵥ β.ofLp :=
    Matrix.ofLp_toLpLin (p := 2) (q := 2) X β
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, PiLp.sub_apply, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (X.toEuclideanLin β) i = (X *ᵥ β.ofLp) i := congrFun hof i
  rw [hi, sq]

private lemma norm_sq_sub_toEuclideanLin_eq_olsObjective {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) :
    ‖y - X.toEuclideanLin β‖ ^ 2 = olsObjective X y.ofLp β.ofLp := by
  have hof : (X.toEuclideanLin β).ofLp = X *ᵥ β.ofLp :=
    Matrix.ofLp_toLpLin (p := 2) (q := 2) X β
  rw [EuclideanSpace.real_norm_sq_eq, olsObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (X.toEuclideanLin β) i = (X *ᵥ β.ofLp) i := congrFun hof i
  rw [PiLp.sub_apply, hi]

private lemma norm_sq_euclideanSpace_eq_dotProduct {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, sq]

private lemma dotProduct_diagonal_const_mulVec {d : ℕ} (c : ℝ) (u : Fin d → ℝ) :
    u ⬝ᵥ (Matrix.diagonal (fun _ : Fin d ↦ c) *ᵥ u) = c * (u ⬝ᵥ u) := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_sub_mulVec_eq_olsObjective {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (β : Fin d → ℝ) :
    (y - X *ᵥ β) ⬝ᵥ (y - X *ᵥ β) = olsObjective X y β := by
  rw [olsObjective_def]
  simp only [dotProduct, Pi.sub_apply, sq]

private lemma ridgePrecision_mulVec_ridgeMean {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {ψ : Fin d → ℝ} (hψ : ∀ j, 0 < ψ j) (y : Fin n → ℝ) :
    ridgePrecision X ψ *ᵥ ridgeMean X ψ y = Xᵀ *ᵥ y := by
  have hA : (ridgePrecision X ψ).PosDef := posDef_ridgePrecision X hψ
  have hAAinv : ridgePrecision X ψ * (ridgePrecision X ψ)⁻¹ = 1 :=
    (ridgePrecision X ψ).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  rw [ridgeMean_def, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]

end PrivateHelpers

/-! ### Conjugate Ridge Power Posterior and Closed-Form PPC $p$-Value -/

section ConjugatePosteriorAndPPC

/-- **Conjugate ridge power posterior**: under prior $\beta \sim N(0, \tau^2 I_d)$ and tempered
known-variance likelihood $p(y \mid \beta, \sigma_0^2)^\eta$, the power posterior is the exact
multivariate Gaussian
$N(\hat{\beta}_\eta, (\sigma_0^2 / \eta) (X^\top X + \frac{\sigma_0^2}{\eta \tau^2} I_d)^{-1})$
for every design matrix `X` without any rank assumption. -/
theorem powerPosteriorRidge_eq_multivariateGaussian {σ₀ τ η : ℝ}
    (hσ₀ : 0 < σ₀) (hτ : 0 < τ) (hη : 0 < η) {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    powerPosteriorRidge σ₀ τ η X y =
      multivariateGaussian (ridgeBetaHat σ₀ τ η X y)
        ((σ₀ ^ 2 / η) • (ridgePrecision X (fun _ ↦ σ₀ ^ 2 / (η * τ ^ 2)))⁻¹) := by
  let lam : ℝ := σ₀ ^ 2 / (η * τ ^ 2)
  have hlam : 0 < lam := by positivity
  let ψ : Fin d → ℝ := fun _ ↦ lam
  have hψ : ∀ j, 0 < ψ j := fun _ ↦ hlam
  let A : Matrix (Fin d) (Fin d) ℝ := ridgePrecision X ψ
  have hA : A.PosDef := posDef_ridgePrecision X hψ
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  let c : ℝ := σ₀ ^ 2 / η
  have hc : 0 < c := by positivity
  let S : Matrix (Fin d) (Fin d) ℝ := c • A⁻¹
  have hS : S.PosDef := (posDef_inv_ridgePrecision X hψ).smul hc
  let μ : EuclideanSpace ℝ (Fin d) := ridgeBetaHat σ₀ τ η X y
  have hμ_ofLp : μ.ofLp = ridgeMean X ψ y.ofLp := rfl
  let ν₀ : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 (τ ^ 2 • 1)
  have hτ2 : (τ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hτ)
  have hν₀ : ν₀ = volume.withDensity (multivariateGaussianPDF 0 (τ ^ 2 • 1)) :=
    multivariateGaussian_eq_withDensity hτ2 0
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun β ↦ -η * gaussLogLikKnown σ₀ X y β
  have hΦ_meas : Measurable Φ := by
    have hlin : Measurable (X.toEuclideanLin :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :=
      X.toEuclideanLin.continuous_of_finiteDimensional.measurable
    simp only [Φ]
    simp_rw [gaussLogLikKnown_apply]
    fun_prop
  have hS_inv : S⁻¹ = (η / σ₀ ^ 2) • A := by
    have hAinv_unit : IsUnit A⁻¹.det := isUnit_iff_ne_zero.mpr hA.inv.det_pos.ne'
    have h := Matrix.inv_smul' A⁻¹ (Units.mk0 c hc.ne') hAinv_unit
    have hS_eq : (Units.mk0 c hc.ne') • A⁻¹ = S := rfl
    rw [hS_eq, Matrix.nonsing_inv_nonsing_inv A hA_unit] at h
    rw [h]
    ext a b
    simp [Units.smul_def, c, inv_div]
  let K_lik : ℝ := Real.exp (-(η * (n : ℝ) / 2 * Real.log (2 * Real.pi * σ₀ ^ 2)) -
    (η / (2 * σ₀ ^ 2)) * ridgeRss X ψ y.ofLp)
  let K_prior : ℝ := (2 * Real.pi * τ ^ 2) ^ (-(d : ℝ) / 2)
  let K_post : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hK_lik : 0 < K_lik := Real.exp_pos _
  have hK_prior : 0 < K_prior := Real.rpow_pos_of_pos (by positivity) _
  have hK_post : 0 < K_post :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hS.det_pos _)
  let C : ℝ := (K_lik * K_prior) / K_post
  have hC : 0 < C := by positivity
  have hfac : ∀ β : EuclideanSpace ℝ (Fin d),
      Real.exp (-Φ β) * multivariateGaussianPDFReal 0 (τ ^ 2 • 1) β =
        C * multivariateGaussianPDFReal μ S β := by
    intro β
    have hsub_ofLp : (β - μ).ofLp = β.ofLp - μ.ofLp := rfl
    have hquad_S : ⟪β - μ, S⁻¹.toEuclideanLin (β - μ)⟫ =
        (η / σ₀ ^ 2) * ((β.ofLp - μ.ofLp) ⬝ᵥ (A *ᵥ (β.ofLp - μ.ofLp))) := by
      rw [inner_toEuclideanLin_self_eq_dotProduct, hS_inv, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, hsub_ofLp]
    have hcomp := ridge_completion_of_square X hψ y.ofLp β.ofLp
    rw [← norm_sq_sub_toEuclideanLin_eq_dotProduct, dotProduct_diagonal_const_mulVec,
      ← norm_sq_euclideanSpace_eq_dotProduct, ← hμ_ofLp] at hcomp
    have hexp_comb : -Φ β + (-‖β - 0‖ ^ 2 / (2 * τ ^ 2)) =
        -(η * (n : ℝ) / 2 * Real.log (2 * Real.pi * σ₀ ^ 2)) -
          (η / (2 * σ₀ ^ 2)) * ridgeRss X ψ y.ofLp +
          (-⟪β - μ, S⁻¹.toEuclideanLin (β - μ)⟫ / 2) := by
      simp only [Φ, gaussLogLikKnown_apply, sub_zero]
      rw [hquad_S]
      have harg : -(-η * (-(n : ℝ) / 2 * Real.log (2 * Real.pi * σ₀ ^ 2) -
          ‖y - X.toEuclideanLin β‖ ^ 2 / (2 * σ₀ ^ 2))) =
          -(η * (n : ℝ) / 2 * Real.log (2 * Real.pi * σ₀ ^ 2)) -
            (η / (2 * σ₀ ^ 2)) * ‖y - X.toEuclideanLin β‖ ^ 2 := by ring
      have hτ_term : -‖β‖ ^ 2 / (2 * τ ^ 2) = -(η / (2 * σ₀ ^ 2)) * (lam * ‖β‖ ^ 2) := by
        simp only [lam]
        field_simp [hσ₀.ne', hτ.ne', hη.ne']
      rw [harg, hτ_term]
      have hcomp_mul : (η / (2 * σ₀ ^ 2)) *
          (‖y - X.toEuclideanLin β‖ ^ 2 + lam * ‖β‖ ^ 2) =
          (η / (2 * σ₀ ^ 2)) * ((β.ofLp - μ.ofLp) ⬝ᵥ (A *ᵥ (β.ofLp - μ.ofLp))) +
            (η / (2 * σ₀ ^ 2)) * ridgeRss X ψ y.ofLp := by
        rw [hcomp]
        ring
      have hhalf : -((η / σ₀ ^ 2) * ((β.ofLp - μ.ofLp) ⬝ᵥ (A *ᵥ (β.ofLp - μ.ofLp)))) / 2 =
          -((η / (2 * σ₀ ^ 2)) * ((β.ofLp - μ.ofLp) ⬝ᵥ (A *ᵥ (β.ofLp - μ.ofLp)))) := by ring
      rw [hhalf]
      linarith
    rw [multivariateGaussianPDFReal_smul_one 0 (sq_pos_of_pos hτ) β, Fintype.card_fin]
    rw [multivariateGaussianPDFReal_def, Fintype.card_fin]
    calc Real.exp (-Φ β) *
          ((2 * Real.pi * τ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖β - 0‖ ^ 2 / (2 * τ ^ 2)))
        = K_prior * (Real.exp (-Φ β) * Real.exp (-‖β - 0‖ ^ 2 / (2 * τ ^ 2))) := by
            simp only [K_prior]; ring
      _ = K_prior * Real.exp (-Φ β + (-‖β - 0‖ ^ 2 / (2 * τ ^ 2))) := by
            rw [← Real.exp_add]
      _ = K_prior * (K_lik * Real.exp (-⟪β - μ, S⁻¹.toEuclideanLin (β - μ)⟫ / 2)) := by
            rw [hexp_comb, Real.exp_add]
      _ = C * (K_post * Real.exp (-⟪β - μ, S⁻¹.toEuclideanLin (β - μ)⟫ / 2)) := by
            simp only [C]
            field_simp [hK_post.ne']
      _ = C * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪β - μ, S⁻¹.toEuclideanLin (β - μ)⟫ / 2)) := by
            simp only [K_post]
  have h_lint : ∫⁻ β, ENNReal.ofReal (Real.exp (-Φ β)) ∂ν₀ = ENNReal.ofReal C := by
    have hexp_meas : Measurable (fun β ↦ ENNReal.ofReal (Real.exp (-Φ β))) := by fun_prop
    rw [hν₀, lintegral_withDensity_eq_lintegral_mul _
      (measurable_multivariateGaussianPDF 0 (τ ^ 2 • 1)) hexp_meas]
    have heq : (fun β ↦ multivariateGaussianPDF 0 (τ ^ 2 • 1) β *
        ENNReal.ofReal (Real.exp (-Φ β))) =
        fun β ↦ ENNReal.ofReal C * multivariateGaussianPDF μ S β := by
      ext β
      rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def,
        ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
        ← ENNReal.ofReal_mul hC.le, mul_comm (multivariateGaussianPDFReal _ _ _), hfac β]
    simp only [Pi.mul_apply]
    rw [heq, lintegral_const_mul _ (measurable_multivariateGaussianPDF μ S)]
    have hμS_univ : ∫⁻ β, multivariateGaussianPDF μ S β ∂volume = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        ← multivariateGaussian_eq_withDensity hS μ, measure_univ]
    rw [hμS_univ, mul_one]
  have hZ : gibbsPartition ν₀ Φ = C := by
    have hfin : HasFiniteIntegral (fun β ↦ Real.exp (-Φ β)) ν₀ :=
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).mpr
        (h_lint ▸ ENNReal.ofReal_lt_top)
    have hint : Integrable (fun β ↦ Real.exp (-Φ β)) ν₀ :=
      ⟨(by fun_prop : Measurable (fun β ↦ Real.exp (-Φ β))).aestronglyMeasurable, hfin⟩
    rw [gibbsPartition_eq_integral,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
        hint.aestronglyMeasurable,
      h_lint, ENNReal.toReal_ofReal hC.le]
  rw [powerPosteriorRidge_def, gibbsPosterior_def, weightedGibbsPosterior_def]
  have hgd : (fun θ ↦ ENNReal.ofReal (weightedGibbsDensity ν₀ (fun _ ↦ 1) Φ θ)) =
      fun β ↦ ENNReal.ofReal (C⁻¹ * Real.exp (-Φ β)) := by
    ext β
    rw [← gibbsDensity_def, gibbsDensity_apply, hZ]
  have hg_meas : Measurable (fun β ↦ ENNReal.ofReal (C⁻¹ * Real.exp (-Φ β))) := by fun_prop
  have hν₀' : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (τ ^ 2 • 1) = ν₀ := rfl
  rw [hν₀', hgd, hν₀,
    ← withDensity_mul _ (measurable_multivariateGaussianPDF 0 (τ ^ 2 • 1)) hg_meas,
    multivariateGaussian_eq_withDensity hS μ]
  congr 1
  ext β
  simp only [Pi.mul_apply, multivariateGaussianPDF_def]
  rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _)]
  congr 1
  calc multivariateGaussianPDFReal 0 (τ ^ 2 • 1) β * (C⁻¹ * Real.exp (-Φ β))
      = C⁻¹ * (Real.exp (-Φ β) * multivariateGaussianPDFReal 0 (τ ^ 2 • 1) β) := by ring
    _ = C⁻¹ * (C * multivariateGaussianPDFReal μ S β) := by rw [hfac β]
    _ = multivariateGaussianPDFReal μ S β := by field_simp [hC.ne']

/-- For positive parameters `σ₀`, `τ`, `η`, the ridge power posterior `powerPosteriorRidge` is a
probability measure for every design matrix `X`. -/
theorem isProbabilityMeasure_powerPosteriorRidge {σ₀ τ η : ℝ}
    (hσ₀ : 0 < σ₀) (hτ : 0 < τ) (hη : 0 < η) {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (powerPosteriorRidge σ₀ τ η X y) := by
  rw [powerPosteriorRidge_eq_multivariateGaussian hσ₀ hτ hη X y]
  infer_instance

/-- The posterior mean under `powerPosteriorRidge` equals `ridgeBetaHat`. -/
theorem integral_id_powerPosteriorRidge {σ₀ τ η : ℝ}
    (hσ₀ : 0 < σ₀) (hτ : 0 < τ) (hη : 0 < η) {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ∫ β, β ∂(powerPosteriorRidge σ₀ τ η X y) = ridgeBetaHat σ₀ τ η X y := by
  rw [powerPosteriorRidge_eq_multivariateGaussian hσ₀ hτ hη X y, integral_id_multivariateGaussian]

/-- **Closed-form ridge PPC $p$-value**: for all `0 < σ₀`, `0 < τ`, `0 < η` and any design matrix
`X`, `ppcPValueRidge σ₀ τ η X y = 1 - cdf (chiSquaredMeasure n) (‖y - X β̂_η‖² / σ₀²)`. -/
theorem ppcPValueRidge_eq {σ₀ τ η : ℝ} (hσ₀ : 0 < σ₀) (hτ : 0 < τ) (hη : 0 < η)
    {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ppcPValueRidge σ₀ τ η X y =
      1 - cdf (chiSquaredMeasure n)
        (‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η X y)‖ ^ 2 / σ₀ ^ 2) := by
  have hprob : IsProbabilityMeasure (powerPosteriorRidge σ₀ τ η X y) :=
    isProbabilityMeasure_powerPosteriorRidge hσ₀ hτ hη X y
  have hchi : IsProbabilityMeasure (chiSquaredMeasure n) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  rw [ppcPValueRidge_eq_integral σ₀ τ η X y, integral_id_powerPosteriorRidge hσ₀ hτ hη X y]
  let r : ℝ := ‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η X y)‖ ^ 2 / σ₀ ^ 2
  have hterm : ∀ β : EuclideanSpace ℝ (Fin d),
      (multivariateGaussian (X.toEuclideanLin β) (σ₀ ^ 2 • 1)).real
        {z | gaussLogLikKnown σ₀ X z β <
          gaussLogLikKnown σ₀ X y (ridgeBetaHat σ₀ τ η X y)} =
        1 - cdf (chiSquaredMeasure n) r := by
    intro β
    have hset : {z | gaussLogLikKnown σ₀ X z β <
        gaussLogLikKnown σ₀ X y (ridgeBetaHat σ₀ τ η X y)} =
        {z | r < ‖z - X.toEuclideanLin β‖ ^ 2 / σ₀ ^ 2} := by
      ext z
      simp only [Set.mem_ofPred_eq, gaussLogLikKnown_apply, r]
      constructor <;> intro h
      · have h' : ‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η X y)‖ ^ 2 / (2 * σ₀ ^ 2) <
            ‖z - X.toEuclideanLin β‖ ^ 2 / (2 * σ₀ ^ 2) := by linarith
        have h'' : ‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η X y)‖ ^ 2 <
            ‖z - X.toEuclideanLin β‖ ^ 2 :=
          (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * σ₀ ^ 2)).mp h'
        exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos hσ₀)).mpr h''
      · have h'' : ‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η X y)‖ ^ 2 <
            ‖z - X.toEuclideanLin β‖ ^ 2 :=
          (div_lt_div_iff_of_pos_right (sq_pos_of_pos hσ₀)).mp h
        have h' : ‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η X y)‖ ^ 2 / (2 * σ₀ ^ 2) <
            ‖z - X.toEuclideanLin β‖ ^ 2 / (2 * σ₀ ^ 2) :=
          (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * σ₀ ^ 2)).mpr h''
        linarith
    have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun w ↦ X.toEuclideanLin β + σ₀ • w) =
        multivariateGaussian (X.toEuclideanLin β) (σ₀ ^ 2 • 1) := by
      have hm := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Matrix.PosSemidef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
        (X.toEuclideanLin β) σ₀
      simpa only [multivariateGaussian_zero_one, smul_zero, add_zero] using hm
    let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun w ↦ X.toEuclideanLin β + σ₀ • w
    have hf_meas : Measurable f := by fun_prop
    have hpre : f ⁻¹' {z | r < ‖z - X.toEuclideanLin β‖ ^ 2 / σ₀ ^ 2} =
        (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2) ⁻¹' Set.Ioi r := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, f, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hσ₀.le, mul_pow]
      have hdiv : (σ₀ ^ 2 * ‖w‖ ^ 2) / σ₀ ^ 2 = ‖w‖ ^ 2 := by
        field_simp [hσ₀.ne']
      rw [hdiv]
    rw [hset, ← hmap,
      map_measureReal_apply hf_meas (measurableSet_lt measurable_const (by fun_prop)),
      hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Ioi, stdGaussian_map_norm_sq,
      finrank_euclideanSpace_fin, Measure.measureReal_Ioi_eq_one_sub_cdf]
  simp_rw [hterm]
  rw [integral_const, probReal_univ, one_smul]

end ConjugatePosteriorAndPPC

/-! ### Constancy when $X^\top y = 0$ and Strict Monotonicity when $X^\top y \neq 0$ -/

section StrictMonotonicityAndConstancy

/-- When $X^\top y = 0$, the ridge posterior mean vanishes identically. -/
theorem ridgeBetaHat_eq_zero_of_transpose_mulVec_eq_zero {n d : ℕ} (σ₀ τ η : ℝ)
    {X : Matrix (Fin n) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin n)} (hXy : Xᵀ *ᵥ y.ofLp = 0) :
    ridgeBetaHat σ₀ τ η X y = 0 := by
  ext j
  rw [ridgeBetaHat_apply, ridgeMean_def, hXy, Matrix.mulVec_zero, PiLp.zero_apply, Pi.zero_apply]

/-- When $X^\top y = 0$, the ridge PPC $p$-value is constant in the learning rate $\eta$ and
equals $1 - F_{\chi^2_n}(\|y\|^2 / \sigma_0^2)$. -/
theorem ppcPValueRidge_eq_of_transpose_mulVec_eq_zero {σ₀ τ η : ℝ}
    (hσ₀ : 0 < σ₀) (hτ : 0 < τ) (hη : 0 < η) {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (hXy : Xᵀ *ᵥ y.ofLp = 0) :
    ppcPValueRidge σ₀ τ η X y = 1 - cdf (chiSquaredMeasure n) (‖y‖ ^ 2 / σ₀ ^ 2) := by
  rw [ppcPValueRidge_eq hσ₀ hτ hη X y, ridgeBetaHat_eq_zero_of_transpose_mulVec_eq_zero _ _ _ hXy,
    map_zero, sub_zero]

/-- **Strict antitone residual norm in $\eta$**: whenever $X^\top y \neq 0$, increasing the learning
rate from $\eta_1 > 0$ to $\eta_2 > \eta_1$ strictly decreases the ridge residual sum of squares
$\|y - X \hat{\beta}_\eta\|^2$. -/
theorem norm_sq_sub_ridgeBetaHat_strictAnti_eta {σ₀ τ η₁ η₂ : ℝ}
    (hσ₀ : 0 < σ₀) (hτ : 0 < τ) (hη₁ : 0 < η₁) (hη : η₁ < η₂) {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (hXy : Xᵀ *ᵥ y.ofLp ≠ 0) :
    ‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η₂ X y)‖ ^ 2 <
      ‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η₁ X y)‖ ^ 2 := by
  have hη₂ : 0 < η₂ := hη₁.trans hη
  let lam₁ : ℝ := σ₀ ^ 2 / (η₁ * τ ^ 2)
  let lam₂ : ℝ := σ₀ ^ 2 / (η₂ * τ ^ 2)
  have hlam₁ : 0 < lam₁ := by positivity
  have hlam₂ : 0 < lam₂ := by positivity
  have hlam_lt : lam₂ < lam₁ := by
    simp only [lam₁, lam₂]
    exact div_lt_div_of_pos_left (sq_pos_of_pos hσ₀) (by positivity)
      (mul_lt_mul_of_pos_right hη (sq_pos_of_pos hτ))
  let ψ₁ : Fin d → ℝ := fun _ ↦ lam₁
  let ψ₂ : Fin d → ℝ := fun _ ↦ lam₂
  let v₁ : Fin d → ℝ := (ridgeBetaHat σ₀ τ η₁ X y).ofLp
  let v₂ : Fin d → ℝ := (ridgeBetaHat σ₀ τ η₂ X y).ofLp
  have hv₁_eq : v₁ = ridgeMean X ψ₁ y.ofLp := rfl
  have hv₂_eq : v₂ = ridgeMean X ψ₂ y.ofLp := rfl
  have hA₁ : (ridgePrecision X ψ₁).PosDef := posDef_ridgePrecision X fun _ ↦ hlam₁
  have hA₂ : (ridgePrecision X ψ₂).PosDef := posDef_ridgePrecision X fun _ ↦ hlam₂
  have hv_ne : v₁ ≠ v₂ := by
    intro hv
    have heq₁ : ridgePrecision X ψ₁ *ᵥ v₁ = Xᵀ *ᵥ y.ofLp :=
      ridgePrecision_mulVec_ridgeMean X (fun _ ↦ hlam₁) y.ofLp
    have heq₂ : ridgePrecision X ψ₂ *ᵥ v₂ = Xᵀ *ᵥ y.ofLp :=
      ridgePrecision_mulVec_ridgeMean X (fun _ ↦ hlam₂) y.ofLp
    have hdiff : (ridgePrecision X ψ₁ - ridgePrecision X ψ₂) *ᵥ v₁ = 0 := by
      rw [Matrix.sub_mulVec, heq₁, hv, heq₂, sub_self]
    have hmat : ridgePrecision X ψ₁ - ridgePrecision X ψ₂ =
        Matrix.diagonal (fun _ ↦ lam₁ - lam₂) := by
      rw [ridgePrecision_def, ridgePrecision_def]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, ψ₁, ψ₂]
      split_ifs <;> ring
    rw [hmat] at hdiff
    have hcoord : ∀ j : Fin d, (lam₁ - lam₂) * v₁ j = 0 := fun j ↦ by
      have hj := congrFun hdiff j
      simpa only [Matrix.mulVec_diagonal, Pi.zero_apply] using hj
    have hv₀ : v₁ = 0 := by
      ext j
      exact (mul_eq_zero.mp (hcoord j)).resolve_left (sub_ne_zero.mpr hlam_lt.ne')
    rw [hv₀, Matrix.mulVec_zero] at heq₁
    exact hXy heq₁.symm
  have hmin₁ : olsObjective X y.ofLp v₁ + lam₁ * (v₁ ⬝ᵥ v₁) <
      olsObjective X y.ofLp v₂ + lam₁ * (v₂ ⬝ᵥ v₂) := by
    have h1 := ridge_completion_of_square X (fun _ ↦ hlam₁) y.ofLp v₁
    have h2 := ridge_completion_of_square X (fun _ ↦ hlam₁) y.ofLp v₂
    rw [← hv₁_eq, sub_self, Matrix.mulVec_zero, zero_dotProduct, zero_add] at h1
    rw [← hv₁_eq] at h2
    have hpos : 0 < (v₂ - v₁) ⬝ᵥ (ridgePrecision X ψ₁ *ᵥ (v₂ - v₁)) := by
      simpa only [star_trivial] using hA₁.dotProduct_mulVec_pos (sub_ne_zero.mpr hv_ne.symm)
    rw [dotProduct_sub_mulVec_eq_olsObjective, dotProduct_diagonal_const_mulVec] at h1 h2
    linarith
  have hmin₂ : olsObjective X y.ofLp v₂ + lam₂ * (v₂ ⬝ᵥ v₂) <
      olsObjective X y.ofLp v₁ + lam₂ * (v₁ ⬝ᵥ v₁) := by
    have h1 := ridge_completion_of_square X (fun _ ↦ hlam₂) y.ofLp v₂
    have h2 := ridge_completion_of_square X (fun _ ↦ hlam₂) y.ofLp v₁
    rw [← hv₂_eq, sub_self, Matrix.mulVec_zero, zero_dotProduct, zero_add] at h1
    rw [← hv₂_eq] at h2
    have hpos : 0 < (v₁ - v₂) ⬝ᵥ (ridgePrecision X ψ₂ *ᵥ (v₁ - v₂)) := by
      simpa only [star_trivial] using hA₂.dotProduct_mulVec_pos (sub_ne_zero.mpr hv_ne)
    rw [dotProduct_sub_mulVec_eq_olsObjective, dotProduct_diagonal_const_mulVec] at h1 h2
    linarith
  have hnorm_lt : v₁ ⬝ᵥ v₁ < v₂ ⬝ᵥ v₂ := by
    have hsum : (lam₁ - lam₂) * (v₁ ⬝ᵥ v₁) < (lam₁ - lam₂) * (v₂ ⬝ᵥ v₂) := by linarith
    exact lt_of_mul_lt_mul_left hsum (sub_pos.mpr hlam_lt).le
  have hobj_lt : olsObjective X y.ofLp v₂ < olsObjective X y.ofLp v₁ := by
    have hmul : lam₂ * (v₁ ⬝ᵥ v₁) < lam₂ * (v₂ ⬝ᵥ v₂) := mul_lt_mul_of_pos_left hnorm_lt hlam₂
    linarith
  rwa [norm_sq_sub_toEuclideanLin_eq_olsObjective, norm_sq_sub_toEuclideanLin_eq_olsObjective]

/-- **Strict monotonicity of the ridge PPC $p$-value in $\eta$**: whenever $n > 0$ and
$X^\top y \neq 0$, `ppcPValueRidge σ₀ τ · X y` is strictly increasing on $(0, \infty)$. -/
theorem ppcPValueRidge_strictMono {n d : ℕ} (hn : 0 < n) {σ₀ τ η₁ η₂ : ℝ}
    (hσ₀ : 0 < σ₀) (hτ : 0 < τ) (hη₁ : 0 < η₁) (hη : η₁ < η₂)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (hXy : Xᵀ *ᵥ y.ofLp ≠ 0) :
    ppcPValueRidge σ₀ τ η₁ X y < ppcPValueRidge σ₀ τ η₂ X y := by
  have hη₂ : 0 < η₂ := hη₁.trans hη
  rw [ppcPValueRidge_eq hσ₀ hτ hη₁ X y, ppcPValueRidge_eq hσ₀ hτ hη₂ X y]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [cdf_chiSquaredMeasure_eq hn_pos, cdf_chiSquaredMeasure_eq hn_pos]
  have hnorm := norm_sq_sub_ridgeBetaHat_strictAnti_eta hσ₀ hτ hη₁ hη X y hXy
  have hdiv : ‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η₂ X y)‖ ^ 2 / σ₀ ^ 2 / 2 <
      ‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η₁ X y)‖ ^ 2 / σ₀ ^ 2 / 2 := by
    exact div_lt_div_of_pos_right (div_lt_div_of_pos_right hnorm (sq_pos_of_pos hσ₀)) two_pos
  have hreg := TauCeti.strictMonoOn_regularizedGamma (s := (n : ℝ) / 2) (half_pos hn_pos)
    (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) hdiv
  linarith

end StrictMonotonicityAndConstancy

/-! ### Vanishing Prior Sensitivity as $\tau \to \infty$ and Grid-Floor Collapse -/

section LargeTauConvergence

/-- **Quadratic residual excess bound under full column rank**: for injective `X.mulVec` and
positive `σ₀, τ, η`, the ridge residual sum of squares exceeds `rss X y` by at most
$(\sigma_0^2 / (\eta \tau^2))^2 \hat{\beta}^\top (X^\top X)^{-1} \hat{\beta}$. -/
theorem norm_sq_sub_ridgeBetaHat_sub_rss_le {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) {σ₀ τ η : ℝ}
    (hσ₀ : 0 < σ₀) (hτ : 0 < τ) (hη : 0 < η) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η X y)‖ ^ 2 - rss X y ∧
      ‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η X y)‖ ^ 2 - rss X y ≤
        (σ₀ ^ 2 / (η * τ ^ 2)) ^ 2 *
          ⟪olsBetaHat X y, (gramMatrix X)⁻¹.toEuclideanLin (olsBetaHat X y)⟫ := by
  have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have hG_unit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  let lam : ℝ := σ₀ ^ 2 / (η * τ ^ 2)
  have hlam : 0 < lam := by positivity
  let ψ : Fin d → ℝ := fun _ ↦ lam
  have hψ : ∀ j, 0 < ψ j := fun _ ↦ hlam
  let A : Matrix (Fin d) (Fin d) ℝ := ridgePrecision X ψ
  have hA : A.PosDef := posDef_ridgePrecision X hψ
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  let βhat : EuclideanSpace ℝ (Fin d) := olsBetaHat X y
  let βη : EuclideanSpace ℝ (Fin d) := ridgeBetaHat σ₀ τ η X y
  have hdecomp := norm_sq_sub_toEuclideanLin_eq_rss_add hG_unit y βη
  have hdiff_eq : ‖y - X.toEuclideanLin βη‖ ^ 2 - rss X y =
      (βhat.ofLp - βη.ofLp) ⬝ᵥ (gramMatrix X *ᵥ (βhat.ofLp - βη.ofLp)) := by
    have hquad : ⟪βη - βhat, (gramMatrix X).toEuclideanLin (βη - βhat)⟫ =
        (βhat.ofLp - βη.ofLp) ⬝ᵥ (gramMatrix X *ᵥ (βhat.ofLp - βη.ofLp)) := by
      rw [inner_toEuclideanLin_self_eq_dotProduct]
      have hneg : (βη - βhat).ofLp = -(βhat.ofLp - βη.ofLp) := by
        ext j
        simp only [PiLp.sub_apply, Pi.neg_apply, Pi.sub_apply]
        ring
      rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    linarith [hdecomp, hquad]
  refine ⟨?_, ?_⟩
  · rw [hdiff_eq]
    exact hG.posSemidef.dotProduct_mulVec_nonneg _
  · rw [hdiff_eq]
    have hG_le_A : gramMatrix X ≤ A := by
      simpa only [gramMatrix_def] using gram_le_ridgePrecision X (fun _ ↦ hlam.le)
    have hquad_le : (βhat.ofLp - βη.ofLp) ⬝ᵥ (gramMatrix X *ᵥ (βhat.ofLp - βη.ofLp)) ≤
        (βhat.ofLp - βη.ofLp) ⬝ᵥ (A *ᵥ (βhat.ofLp - βη.ofLp)) := by
      have hpsd := Matrix.le_iff.mp hG_le_A
      have hnn := hpsd.dotProduct_mulVec_nonneg (βhat.ofLp - βη.ofLp)
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn
      linarith
    have hA_diff : A *ᵥ (βhat.ofLp - βη.ofLp) = lam • βhat.ofLp := by
      have hGβ : gramMatrix X *ᵥ βhat.ofLp = Xᵀ *ᵥ y.ofLp :=
        gramMatrix_mulVec_multipleOlsEstimate hG_unit y.ofLp
      have hAβ : A *ᵥ βη.ofLp = Xᵀ *ᵥ y.ofLp :=
        ridgePrecision_mulVec_ridgeMean X hψ y.ofLp
      have hA_add : A *ᵥ βhat.ofLp = Xᵀ *ᵥ y.ofLp + lam • βhat.ofLp := by
        simp only [A, ridgePrecision_def, Matrix.add_mulVec, ← gramMatrix_def, hGβ]
        congr 1
        ext j
        simp [ψ, Matrix.mulVec_diagonal]
      rw [Matrix.mulVec_sub, hA_add, hAβ, add_sub_cancel_left]
    have hdiff_sol : βhat.ofLp - βη.ofLp = lam • (A⁻¹ *ᵥ βhat.ofLp) := by
      have hAinvA : A⁻¹ * A = 1 := A.nonsing_inv_mul hA_unit
      calc βhat.ofLp - βη.ofLp
          = A⁻¹ *ᵥ (A *ᵥ (βhat.ofLp - βη.ofLp)) := by
              rw [Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
        _ = A⁻¹ *ᵥ (lam • βhat.ofLp) := by rw [hA_diff]
        _ = lam • (A⁻¹ *ᵥ βhat.ofLp) := Matrix.mulVec_smul _ _ _
    have hA_quad : (βhat.ofLp - βη.ofLp) ⬝ᵥ (A *ᵥ (βhat.ofLp - βη.ofLp)) =
        lam ^ 2 * (βhat.ofLp ⬝ᵥ (A⁻¹ *ᵥ βhat.ofLp)) := by
      rw [hA_diff, hdiff_sol, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm (A⁻¹ *ᵥ βhat.ofLp) βhat.ofLp]
      ring
    have hAinv_le : A⁻¹ ≤ (gramMatrix X)⁻¹ := by
      have hG' : (Xᵀ * X).PosDef := by simpa only [gramMatrix_def] using hG
      simpa only [gramMatrix_def, A] using inv_ridgePrecision_le_inv_gram hG' (fun _ ↦ hlam.le)
    have hquad_inv_le : βhat.ofLp ⬝ᵥ (A⁻¹ *ᵥ βhat.ofLp) ≤
        βhat.ofLp ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ βhat.ofLp) := by
      have hpsd := Matrix.le_iff.mp hAinv_le
      have hnn := hpsd.dotProduct_mulVec_nonneg βhat.ofLp
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn
      linarith
    have hinner_eq : ⟪βhat, (gramMatrix X)⁻¹.toEuclideanLin βhat⟫ =
        βhat.ofLp ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ βhat.ofLp) :=
      inner_toEuclideanLin_self_eq_dotProduct _ _
    calc (βhat.ofLp - βη.ofLp) ⬝ᵥ (gramMatrix X *ᵥ (βhat.ofLp - βη.ofLp))
        ≤ (βhat.ofLp - βη.ofLp) ⬝ᵥ (A *ᵥ (βhat.ofLp - βη.ofLp)) := hquad_le
      _ = lam ^ 2 * (βhat.ofLp ⬝ᵥ (A⁻¹ *ᵥ βhat.ofLp)) := hA_quad
      _ ≤ lam ^ 2 * (βhat.ofLp ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ βhat.ofLp)) :=
          mul_le_mul_of_nonneg_left hquad_inv_le (sq_nonneg lam)
      _ = (σ₀ ^ 2 / (η * τ ^ 2)) ^ 2 *
            ⟪βhat, (gramMatrix X)⁻¹.toEuclideanLin βhat⟫ := by rw [hinner_eq]

/-- **Uniform convergence to the flat-prior $p$-value as $\tau \to \infty$**: under full column
rank and `0 < n`, `ppcPValueRidge σ₀ τ η X y` converges to
$1 - F_{\chi^2_n}(\mathrm{RSS} / \sigma_0^2)$ uniformly over $\eta \in [\eta_0, \infty)$ for any
`0 < η₀`. -/
theorem tendsto_ppcPValueRidge_uniform_on_Ici {n d : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec)
    {σ₀ η₀ : ℝ} (hσ₀ : 0 < σ₀) (hη₀ : 0 < η₀) (y : EuclideanSpace ℝ (Fin n)) :
    ∀ ε > 0, ∃ τ₀ > 0, ∀ τ ≥ τ₀, ∀ η ≥ η₀,
      |ppcPValueRidge σ₀ τ η X y - (1 - cdf (chiSquaredMeasure n) (rss X y / σ₀ ^ 2))| < ε := by
  intro ε hε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcont : Continuous (cdf (chiSquaredMeasure n)) := by
    rw [chiSquaredMeasure_eq_gammaMeasure hn_pos]
    exact continuous_cdf_gammaMeasure (half_pos hn_pos) one_half_pos
  obtain ⟨δ, hδ, hcont_δ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := rss X y / σ₀ ^ 2))
    ε hε
  let C : ℝ := ⟪olsBetaHat X y, (gramMatrix X)⁻¹.toEuclideanLin (olsBetaHat X y)⟫
  have hC : 0 ≤ C := by
    have hG : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
    exact (Matrix.isPositive_toEuclideanLin_iff.mpr hG.inv.posSemidef).inner_nonneg_right _
  let K : ℝ := (σ₀ ^ 2 / η₀ ^ 2) * C
  have hK : 0 ≤ K := by positivity
  let τ₀ : ℝ := max 1 ((K + 1) / δ)
  have hτ₀ : 0 < τ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨τ₀, hτ₀, fun τ hτ η hη ↦ ?_⟩
  have hτ_one : 1 ≤ τ := (le_max_left _ _).trans hτ
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_one
  have hη_pos : 0 < η := lt_of_lt_of_le hη₀ hη
  rw [ppcPValueRidge_eq hσ₀ hτ_pos hη_pos X y]
  have hsub_eq : |(1 - cdf (chiSquaredMeasure n)
        (‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η X y)‖ ^ 2 / σ₀ ^ 2)) -
        (1 - cdf (chiSquaredMeasure n) (rss X y / σ₀ ^ 2))| =
      |cdf (chiSquaredMeasure n) (‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η X y)‖ ^ 2 / σ₀ ^ 2) -
        cdf (chiSquaredMeasure n) (rss X y / σ₀ ^ 2)| := by
    rw [abs_sub_comm]
    congr 1
    ring
  rw [hsub_eq]
  refine hcont_δ ?_
  rw [Real.dist_eq]
  have hbound := norm_sq_sub_ridgeBetaHat_sub_rss_le hX hσ₀ hτ_pos hη_pos y
  have hσ₀2 : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
  have hdiff_nn : 0 ≤ ‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η X y)‖ ^ 2 / σ₀ ^ 2 -
      rss X y / σ₀ ^ 2 := by
    rw [← sub_div]
    exact div_nonneg hbound.1 hσ₀2.le
  have hdiff_le : ‖y - X.toEuclideanLin (ridgeBetaHat σ₀ τ η X y)‖ ^ 2 / σ₀ ^ 2 -
      rss X y / σ₀ ^ 2 ≤ K / τ ^ 4 := by
    rw [← sub_div]
    have h1 := div_le_div_of_nonneg_right hbound.2 hσ₀2.le
    have h_alg : (σ₀ ^ 2 / (η * τ ^ 2)) ^ 2 * C / σ₀ ^ 2 = (σ₀ ^ 2 / η ^ 2) * C / τ ^ 4 := by
      field_simp [hσ₀.ne', hη_pos.ne', hτ_pos.ne']
    have h2 : (σ₀ ^ 2 / η ^ 2) * C / τ ^ 4 ≤ K / τ ^ 4 := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hC) (by positivity)
      exact div_le_div_of_nonneg_left hσ₀2.le (sq_pos_of_pos hη₀)
        (pow_le_pow_left₀ hη₀.le hη 2)
    exact h1.trans (h_alg ▸ h2)
  have hτ_pow4 : τ ≤ τ ^ 4 := by
    have h1 : 1 ≤ τ ^ 3 := one_le_pow₀ hτ_one
    nlinarith
  have hK_lt : K / τ ^ 4 < δ := by
    have hK_le : K / τ ^ 4 ≤ K / τ :=
      div_le_div_of_nonneg_left hK hτ_pos hτ_pow4
    have hτ_ge : (K + 1) / δ ≤ τ := (le_max_right _ _).trans hτ
    have hK1_le : K + 1 ≤ δ * τ := (div_le_iff₀' hδ).mp hτ_ge
    have hK_lt' : K / τ < δ := (div_lt_iff₀ hτ_pos).mpr (by linarith)
    exact hK_le.trans_lt hK_lt'
  rw [abs_of_nonneg hdiff_nn]
  exact hdiff_le.trans_lt hK_lt

/-- **Grid-floor collapse under diffuse ridge priors**: whenever $n > 0$, `X.mulVec` is injective,
`G` is a nonempty finite grid of positive learning rates, $\alpha \in (0, 1)$, and
$\mathrm{RSS} / \sigma_0^2 < \chi^2_{n, 1 - \alpha}$, there exists $\tau_0 > 0$ such that for all
$\tau \ge \tau_0$, `ppcSelector` returns the grid floor `↑(G.min' hne)`. -/
theorem ppcSelector_ppcPValueRidge_eq_min_eventually {n d : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (y : EuclideanSpace ℝ (Fin n))
    {G : Finset ℝ} (hne : G.Nonempty) (hG : ∀ η ∈ G, 0 < η)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hrss : rss X y / σ₀ ^ 2 < (chiSquaredMeasure n).quantile (1 - α)) :
    ∃ τ₀ > 0, ∀ τ ≥ τ₀, ppcSelector G (ppcPValueRidge σ₀ τ · X y) α = ↑(G.min' hne) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h1α' : 1 - α < 1 := sub_lt_self 1 hα.1
  have hcdf : cdf (chiSquaredMeasure n) (rss X y / σ₀ ^ 2) < 1 - α :=
    (Measure.lt_quantile_iff (chiSquaredMeasure n) h1α h1α').mp hrss
  let p₀ : ℝ := 1 - cdf (chiSquaredMeasure n) (rss X y / σ₀ ^ 2)
  have hε : 0 < p₀ - α := by
    simp only [p₀]
    linarith
  let η₀ : ℝ := G.min' hne
  have hη₀ : 0 < η₀ := hG η₀ (Finset.min'_mem G hne)
  obtain ⟨τ₀, hτ₀, h_unif⟩ :=
    tendsto_ppcPValueRidge_uniform_on_Ici hn hX hσ₀ hη₀ y (p₀ - α) hε
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  refine ppcSelector_eq_min'_of_forall_le hne (ppcPValueRidge σ₀ τ · X y) α fun η hη ↦ ?_
  have hη_ge : η₀ ≤ η := Finset.min'_le G η hη
  have h_abs := h_unif τ hτ η hη_ge
  rw [abs_sub_comm] at h_abs
  linarith [le_abs_self (p₀ - ppcPValueRidge σ₀ τ η X y)]

end LargeTauConvergence

end Papers.arxiv_2606_07169

end
