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

public import Papers.arxiv_2606_07169.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Quantile

import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Known-Variance Flat-Prior PPC Degeneracy

Exact finite-sample analysis of the posterior predictive check (PPC) learning-rate selector in the
known-variance Gaussian linear model $y = X\beta + \varepsilon$ with
$\varepsilon \sim N(0, \sigma_0^2 I_n)$, under the flat prior $\pi(\beta) \propto 1$.

## Main declarations

- **Power posterior and posterior mean invariance**:
  `Papers.arxiv_2606_07169.powerPosteriorKnown_eq_multivariateGaussian_of_posDef`,
  `Papers.arxiv_2606_07169.powerPosteriorKnown_eq_multivariateGaussian`,
  `Papers.arxiv_2606_07169.isProbabilityMeasure_powerPosteriorKnown`,
  `Papers.arxiv_2606_07169.integral_id_powerPosteriorKnown`.
- **Replicate chi-squared law and exact PPC $p$-value**:
  `Papers.arxiv_2606_07169.map_norm_sq_sub_div_isotropicGaussian`,
  `Papers.arxiv_2606_07169.map_norm_sq_sub_div_multivariateGaussian`,
  `Papers.arxiv_2606_07169.ppcPValueKnown_eq`,
  `Papers.arxiv_2606_07169.ppcPValueKnown_const_in_eta`.
- **Selector degeneracy and location-model specialization**:
  `Papers.arxiv_2606_07169.le_one_sub_cdf_chiSquaredMeasure_iff`,
  `Papers.arxiv_2606_07169.one_sub_cdf_chiSquaredMeasure_lt_iff`,
  `Papers.arxiv_2606_07169.ppcSelector_ppcPValueKnown_eq_min`,
  `Papers.arxiv_2606_07169.ppcSelector_ppcPValueKnown_eq_min'`,
  `Papers.arxiv_2606_07169.ppcSelector_ppcPValueKnown_eq_top`,
  `Papers.arxiv_2606_07169.ppcSelector_ppcPValueKnown_eq_top_iff`,
  `Papers.arxiv_2606_07169.injective_mulVec_onesCol`,
  `Papers.arxiv_2606_07169.olsBetaHat_onesCol`,
  `Papers.arxiv_2606_07169.rss_onesCol`,
  `Papers.arxiv_2606_07169.ppcPValueKnown_locationModel`,
  `Papers.arxiv_2606_07169.ppcPValueKnown_scale_location_invariant`.

## Source correspondence

From `main.tex`:

- Section 3: exact multivariate Gaussian form of the flat-prior power
  posterior, $\eta$-invariance of the posterior mean $\hat{\theta}_\eta = \hat{\beta}$,
  chi-squared law of the scaled replicate residual norm, closed-form identity
  $p(\eta) = 1 - F_{\chi^2_n}(\mathrm{RSS}/\sigma_0^2)$, grid-floor/all-reject degeneracy of
  `ppcSelector`, and the $d = 1$ constant-vector location-model specialization.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_07169

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Matrix

/-! ### Flat-Prior Known-Variance Power Posterior -/

section PowerPosterior

private lemma inv_smul_inv_gramMatrix {σ₀ η : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 < η)
    {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} (hG : (gramMatrix X).PosDef) :
    ((σ₀ ^ 2 / η) • (gramMatrix X)⁻¹)⁻¹ = (η / σ₀ ^ 2) • gramMatrix X := by
  have hc : σ₀ ^ 2 / η ≠ 0 := (div_pos (sq_pos_of_pos hσ₀) hη).ne'
  have hGinv_unit : IsUnit (gramMatrix X)⁻¹.det := hG.inv.det_pos.ne'.isUnit
  have hinv_smul : ((σ₀ ^ 2 / η) • (gramMatrix X)⁻¹)⁻¹ =
      (σ₀ ^ 2 / η)⁻¹ • ((gramMatrix X)⁻¹)⁻¹ := by
    simpa [Units.smul_def] using
      Matrix.inv_smul' (gramMatrix X)⁻¹ (Units.mk0 (σ₀ ^ 2 / η) hc) hGinv_unit
  let _ : Invertible (gramMatrix X) := hG.isUnit.invertible
  rw [hinv_smul, Matrix.inv_inv_of_invertible (gramMatrix X), inv_div]

private lemma exp_neg_known_potential_eq_mul_pdf {σ₀ η : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 < η)
    {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} (hG : (gramMatrix X).PosDef)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) :
    let S : Matrix (Fin d) (Fin d) ℝ := (σ₀ ^ 2 / η) • (gramMatrix X)⁻¹
    let C : ℝ := Real.exp (η * gaussLogLikKnown σ₀ X y (olsBetaHat X y)) /
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
    Real.exp (-(-η * gaussLogLikKnown σ₀ X y β)) =
      C * multivariateGaussianPDFReal (olsBetaHat X y) S β := by
  intro S C
  have hc_pos : 0 < σ₀ ^ 2 / η := div_pos (sq_pos_of_pos hσ₀) hη
  have hS : S.PosDef := hG.inv.smul hc_pos
  have hK1_ne : (2 * Real.pi) ^ (-(d : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hK2_ne : S.det ^ (-(1 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hS.det_pos _).ne'
  have hdet : IsUnit (gramMatrix X).det := hG.det_pos.ne'.isUnit
  have hSinv : S⁻¹ = (η / σ₀ ^ 2) • gramMatrix X := inv_smul_inv_gramMatrix hσ₀ hη hG
  have hquad : -⟪β - olsBetaHat X y, S⁻¹.toEuclideanLin (β - olsBetaHat X y)⟫ / 2 =
      -(η / (2 * σ₀ ^ 2)) *
        ⟪β - olsBetaHat X y, (gramMatrix X).toEuclideanLin (β - olsBetaHat X y)⟫ := by
    rw [hSinv, map_smul, LinearMap.smul_apply, inner_smul_right]
    ring
  have hexp : -(-η * gaussLogLikKnown σ₀ X y β) =
      η * gaussLogLikKnown σ₀ X y (olsBetaHat X y) +
        (-⟪β - olsBetaHat X y, S⁻¹.toEuclideanLin (β - olsBetaHat X y)⟫ / 2) := by
    rw [gaussLogLikKnown_apply, gaussLogLikKnown_olsBetaHat,
      norm_sq_sub_toEuclideanLin_eq_rss_add hdet y β, hquad]
    have hσ₀_ne : σ₀ ≠ 0 := hσ₀.ne'
    field_simp [hσ₀_ne]
    ring
  rw [hexp, Real.exp_add, multivariateGaussianPDFReal_def, Fintype.card_fin]
  dsimp only [C]
  have hrpow : (-(1 : ℝ) / 2 : ℝ) = -(1 / 2) := by ring
  rw [hrpow] at hK2_ne ⊢
  field_simp [hK1_ne, hK2_ne]

/-- Exact multivariate Gaussian form of the flat-prior known-variance power posterior when
`gramMatrix X` is positive definite:
$\pi_\eta(\beta \mid y) = N(\hat{\beta}, (\sigma_0^2 / \eta)(X^\top X)^{-1})$. -/
theorem powerPosteriorKnown_eq_multivariateGaussian_of_posDef {σ₀ η : ℝ} (hσ₀ : 0 < σ₀)
    (hη : 0 < η) {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} (hG : (gramMatrix X).PosDef)
    (y : EuclideanSpace ℝ (Fin n)) :
    powerPosteriorKnown σ₀ η X y =
      multivariateGaussian (olsBetaHat X y) ((σ₀ ^ 2 / η) • (gramMatrix X)⁻¹) := by
  set S : Matrix (Fin d) (Fin d) ℝ := (σ₀ ^ 2 / η) • (gramMatrix X)⁻¹
  have hS : S.PosDef := hG.inv.smul (div_pos (sq_pos_of_pos hσ₀) hη)
  set C : ℝ := Real.exp (η * gaussLogLikKnown σ₀ X y (olsBetaHat X y)) /
    ((2 * Real.pi) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
  have hC_pos : 0 < C := by
    have h1 : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hS.det_pos _
    exact div_pos (Real.exp_pos _) (mul_pos h1 h2)
  have hwd : multivariateGaussian (olsBetaHat X y) S =
      volume.withDensity (multivariateGaussianPDF (olsBetaHat X y) S) :=
    multivariateGaussian_eq_withDensity hS (olsBetaHat X y)
  have hlint : ∫⁻ β, multivariateGaussianPDF (olsBetaHat X y) S β = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hwd, measure_univ]
  have hint_pdf : ∫ β, multivariateGaussianPDFReal (olsBetaHat X y) S β = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _))
      (measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable]
    simp only [← multivariateGaussianPDF_def, hlint, ENNReal.toReal_one]
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun β ↦ -η * gaussLogLikKnown σ₀ X y β
  have hfac : ∀ β, Real.exp (-Φ β) = C * multivariateGaussianPDFReal (olsBetaHat X y) S β :=
    fun β ↦ exp_neg_known_potential_eq_mul_pdf hσ₀ hη hG y β
  have hZ : gibbsPartition volume Φ = C := by
    rw [gibbsPartition_eq_integral]
    simp_rw [hfac, integral_const_mul, hint_pdf, mul_one]
  rw [powerPosteriorKnown_def, gibbsPosterior_def, weightedGibbsPosterior_def]
  have hdens : (fun β ↦ ENNReal.ofReal (weightedGibbsDensity volume (fun _ ↦ 1) Φ β)) =
      multivariateGaussianPDF (olsBetaHat X y) S := by
    ext β
    rw [← gibbsDensity_def, gibbsDensity_apply, hZ, hfac β, ← mul_assoc,
      inv_mul_cancel₀ hC_pos.ne', one_mul, multivariateGaussianPDF_def]
  rw [hdens, ← hwd]

/-- Exact multivariate Gaussian form of the flat-prior known-variance power posterior under full
column rank (`Function.Injective X.mulVec`):
$\pi_\eta(\beta \mid y) = N(\hat{\beta}, (\sigma_0^2 / \eta)(X^\top X)^{-1})$. -/
theorem powerPosteriorKnown_eq_multivariateGaussian {σ₀ η : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 < η)
    {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec)
    (y : EuclideanSpace ℝ (Fin n)) :
    powerPosteriorKnown σ₀ η X y =
      multivariateGaussian (olsBetaHat X y) ((σ₀ ^ 2 / η) • (gramMatrix X)⁻¹) :=
  powerPosteriorKnown_eq_multivariateGaussian_of_posDef hσ₀ hη
    ((posDef_gramMatrix_iff_injective X).mpr hX) y

/-- The flat-prior known-variance power posterior is a probability measure whenever `0 < σ₀`,
`0 < η`, and `X.mulVec` is injective. -/
theorem isProbabilityMeasure_powerPosteriorKnown {σ₀ η : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 < η)
    {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (powerPosteriorKnown σ₀ η X y) := by
  rw [powerPosteriorKnown_eq_multivariateGaussian hσ₀ hη hX y]
  infer_instance

/-- Invariance of the known-variance flat-prior posterior mean:
$\mathbb{E}_{\pi_\eta}[\beta \mid y] = \hat{\beta}$ for every $\eta > 0$. -/
theorem integral_id_powerPosteriorKnown {σ₀ η : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 < η)
    {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∫ β, β ∂(powerPosteriorKnown σ₀ η X y) = olsBetaHat X y := by
  rw [powerPosteriorKnown_eq_multivariateGaussian hσ₀ hη hX y, integral_id_multivariateGaussian]

end PowerPosterior

/-! ### Replicate Chi-Squared Law and Exact Known-Variance PPC $p$-Value -/

section KnownPValue

/-- Under $z \sim N(m, \sigma_0^2 I_n)$ with $\sigma_0 > 0$, the scaled squared residual norm
$\|z - m\|^2 / \sigma_0^2$ has the $\chi^2_n$ law. -/
theorem map_norm_sq_sub_div_isotropicGaussian {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n)) :
    (multivariateGaussian m (σ₀ ^ 2 • 1)).map (fun z ↦ ‖z - m‖ ^ 2 / σ₀ ^ 2) =
      chiSquaredMeasure n := by
  have hgauss : multivariateGaussian m (σ₀ ^ 2 • 1) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun u ↦ m + σ₀ • u) := by
    have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      Matrix.PosSemidef.one m σ₀
    simpa only [smul_zero, add_zero, multivariateGaussian_zero_one] using h.symm
  have hcomp : ((fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - m‖ ^ 2 / σ₀ ^ 2) ∘
      fun u ↦ m + σ₀ • u) = fun u ↦ ‖u‖ ^ 2 := by
    ext u
    simp only [Function.comp_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    have hσ₀_sq : σ₀ ^ 2 ≠ 0 := (sq_pos_of_pos hσ₀).ne'
    field_simp [hσ₀_sq]
  rw [hgauss, Measure.map_map (by fun_prop) (by fun_prop), hcomp, stdGaussian_map_norm_sq,
    finrank_euclideanSpace_fin]

/-- Under the replicate law $z \mid \beta \sim N(X\beta, \sigma_0^2 I_n)$ with $\sigma_0 > 0$, the
scaled discrepancy $\|z - X\beta\|^2 / \sigma_0^2$ has the $\chi^2_n$ law for every $\beta$. -/
theorem map_norm_sq_sub_div_multivariateGaussian {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (β : EuclideanSpace ℝ (Fin d)) :
    (multivariateGaussian (X.toEuclideanLin β) (σ₀ ^ 2 • 1)).map
        (fun z ↦ ‖z - X.toEuclideanLin β‖ ^ 2 / σ₀ ^ 2) =
      chiSquaredMeasure n :=
  map_norm_sq_sub_div_isotropicGaussian hσ₀ (X.toEuclideanLin β)

/-- Exact closed-form PPC $p$-value in the known-variance flat-prior Gaussian linear model:
$p(\eta) = 1 - F_{\chi^2_n}(\mathrm{RSS}(X, y) / \sigma_0^2)$ for every $\eta > 0$. -/
theorem ppcPValueKnown_eq {σ₀ η : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 < η) {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec)
    (y : EuclideanSpace ℝ (Fin n)) :
    ppcPValueKnown σ₀ η X y = 1 - cdf (chiSquaredMeasure n) (rss X y / σ₀ ^ 2) := by
  let _ : IsProbabilityMeasure (powerPosteriorKnown σ₀ η X y) :=
    isProbabilityMeasure_powerPosteriorKnown hσ₀ hη hX y
  let _ : IsProbabilityMeasure (chiSquaredMeasure n) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n)
  rw [ppcPValueKnown_eq_integral, integral_id_powerPosteriorKnown hσ₀ hη hX y]
  have hinner : ∀ β : EuclideanSpace ℝ (Fin d),
      (multivariateGaussian (X.toEuclideanLin β) (σ₀ ^ 2 • 1)).real
        {z | gaussLogLikKnown σ₀ X z β < gaussLogLikKnown σ₀ X y (olsBetaHat X y)} =
      1 - cdf (chiSquaredMeasure n) (rss X y / σ₀ ^ 2) := by
    intro β
    have hset : {z : EuclideanSpace ℝ (Fin n) |
          gaussLogLikKnown σ₀ X z β < gaussLogLikKnown σ₀ X y (olsBetaHat X y)} =
        (fun z ↦ ‖z - X.toEuclideanLin β‖ ^ 2 / σ₀ ^ 2) ⁻¹' Set.Ioi (rss X y / σ₀ ^ 2) := by
      ext z
      rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, gaussLogLikKnown_apply,
        gaussLogLikKnown_olsBetaHat, sub_lt_sub_iff_left]
      exact (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * σ₀ ^ 2)).trans
        (div_lt_div_iff_of_pos_right (sq_pos_of_pos hσ₀)).symm
    rw [hset, ← MeasureTheory.map_measureReal_apply (by fun_prop) measurableSet_Ioi,
      map_norm_sq_sub_div_multivariateGaussian hσ₀ X β,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
  simp_rw [hinner, integral_const, probReal_univ, one_smul]

/-- Exact invariance of `ppcPValueKnown` with respect to the learning rate $\eta > 0$. -/
theorem ppcPValueKnown_const_in_eta {σ₀ η₁ η₂ : ℝ} (hσ₀ : 0 < σ₀) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) (y : EuclideanSpace ℝ (Fin n)) :
    ppcPValueKnown σ₀ η₁ X y = ppcPValueKnown σ₀ η₂ X y := by
  rw [ppcPValueKnown_eq hσ₀ hη₁ hX y, ppcPValueKnown_eq hσ₀ hη₂ hX y]

end KnownPValue

/-! ### Selector Degeneracy and Location-Model Specialization -/

section SelectorDegeneracy

/-- Galois equivalence between the $\chi^2_n$ upper-tail threshold $\alpha \le 1 - F_{\chi^2_n}(t)$
and the $(1 - \alpha)$-quantile bound $t \le \chi^2_{n, 1 - \alpha}$ for $0 < n$,
$\alpha \in (0, 1)$, and $0 \le t$. -/
theorem le_one_sub_cdf_chiSquaredMeasure_iff {n : ℕ} (hn : 0 < n) {α t : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    α ≤ 1 - cdf (chiSquaredMeasure n) t ↔ t ≤ (chiSquaredMeasure n).quantile (1 - α) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [le_sub_comm, cdf_chiSquaredMeasure_eq hn',
    quantile_chiSquaredMeasure (Nat.cast_nonneg n) h1α]
  have hq_nonneg : 0 ≤ inverseRegularizedGamma ((n : ℝ) / 2) (1 - α) :=
    inverseRegularizedGamma_nonneg _ _
  have hreg : 1 - α =
      regularizedGamma ((n : ℝ) / 2) (inverseRegularizedGamma ((n : ℝ) / 2) (1 - α)) :=
    (regularizedGamma_inverseRegularizedGamma (half_pos hn') h1α).symm
  conv_lhs => rw [hreg]
  rw [(strictMonoOn_regularizedGamma (half_pos hn')).le_iff_le
    (Set.mem_Ici.mpr (div_nonneg ht zero_le_two)) (Set.mem_Ici.mpr hq_nonneg)]
  constructor <;> intro h <;> linarith

/-- Strict negation of `le_one_sub_cdf_chiSquaredMeasure_iff`:
$1 - F_{\chi^2_n}(t) < \alpha \iff \chi^2_{n, 1 - \alpha} < t$. -/
theorem one_sub_cdf_chiSquaredMeasure_lt_iff {n : ℕ} (hn : 0 < n) {α t : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    1 - cdf (chiSquaredMeasure n) t < α ↔ (chiSquaredMeasure n).quantile (1 - α) < t := by
  simpa only [not_le] using (le_one_sub_cdf_chiSquaredMeasure_iff hn hα ht).not

/-- Known-variance selector degeneracy (grid-floor collapse): when $0 < n$ and
$\mathrm{RSS}(X, y) / \sigma_0^2 \le \chi^2_{n, 1 - \alpha}$, every $\eta \in \mathcal{G}$ is
accepted, so `ppcSelector` returns `G.min`. -/
theorem ppcSelector_ppcPValueKnown_eq_min {n d : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec)
    (y : EuclideanSpace ℝ (Fin n)) {G : Finset ℝ} (hG : ∀ η ∈ G, 0 < η)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hle : rss X y / σ₀ ^ 2 ≤ (chiSquaredMeasure n).quantile (1 - α)) :
    ppcSelector G (ppcPValueKnown σ₀ · X y) α = G.min := by
  refine ppcSelector_eq_finset_min_of_forall_le G _ α fun η hη ↦ ?_
  rw [ppcPValueKnown_eq hσ₀ (hG η hη) hX y]
  exact (le_one_sub_cdf_chiSquaredMeasure_iff hn hα
    (div_nonneg (rss_nonneg X y) (sq_nonneg σ₀))).mpr hle

/-- Known-variance selector degeneracy on a nonempty grid: when $0 < n$ and
$\mathrm{RSS}(X, y) / \sigma_0^2 \le \chi^2_{n, 1 - \alpha}$, `ppcSelector` returns
`↑(G.min' hne)`. -/
theorem ppcSelector_ppcPValueKnown_eq_min' {n d : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec)
    (y : EuclideanSpace ℝ (Fin n)) {G : Finset ℝ} (hne : G.Nonempty) (hG : ∀ η ∈ G, 0 < η)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hle : rss X y / σ₀ ^ 2 ≤ (chiSquaredMeasure n).quantile (1 - α)) :
    ppcSelector G (ppcPValueKnown σ₀ · X y) α = ↑(G.min' hne) := by
  rw [ppcSelector_ppcPValueKnown_eq_min hn hσ₀ hX y hG hα hle, Finset.coe_min' hne]

/-- Known-variance selector degeneracy (total rejection): when $0 < n$ and
$\chi^2_{n, 1 - \alpha} < \mathrm{RSS}(X, y) / \sigma_0^2$, every $\eta \in \mathcal{G}$ is
rejected, so `ppcSelector` returns `⊤`. -/
theorem ppcSelector_ppcPValueKnown_eq_top {n d : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec)
    (y : EuclideanSpace ℝ (Fin n)) {G : Finset ℝ} (hG : ∀ η ∈ G, 0 < η)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hlt : (chiSquaredMeasure n).quantile (1 - α) < rss X y / σ₀ ^ 2) :
    ppcSelector G (ppcPValueKnown σ₀ · X y) α = ⊤ := by
  rw [ppcSelector_eq_top_iff]
  intro η hη
  rw [ppcPValueKnown_eq hσ₀ (hG η hη) hX y]
  exact (one_sub_cdf_chiSquaredMeasure_lt_iff hn hα
    (div_nonneg (rss_nonneg X y) (sq_nonneg σ₀))).mpr hlt

/-- Exact threshold characterization of total rejection on a nonempty positive grid:
`ppcSelector G (ppcPValueKnown σ₀ · X y) α = ⊤` if and only if
$\chi^2_{n, 1 - \alpha} < \mathrm{RSS}(X, y) / \sigma_0^2$. -/
theorem ppcSelector_ppcPValueKnown_eq_top_iff {n d : ℕ} (hn : 0 < n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec)
    (y : EuclideanSpace ℝ (Fin n)) {G : Finset ℝ} (hne : G.Nonempty) (hG : ∀ η ∈ G, 0 < η)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ppcSelector G (ppcPValueKnown σ₀ · X y) α = ⊤ ↔
      (chiSquaredMeasure n).quantile (1 - α) < rss X y / σ₀ ^ 2 := by
  refine ⟨fun htop ↦ ?_, ppcSelector_ppcPValueKnown_eq_top hn hσ₀ hX y hG hα⟩
  obtain ⟨η, hη⟩ := hne
  have hlt := (ppcSelector_eq_top_iff G _ α).mp htop η hη
  rw [ppcPValueKnown_eq hσ₀ (hG η hη) hX y] at hlt
  exact (one_sub_cdf_chiSquaredMeasure_lt_iff hn hα
    (div_nonneg (rss_nonneg X y) (sq_nonneg σ₀))).mp hlt

/-- For $n > 0$, the all-ones column design matrix $X = \mathbf{1}_n \in \mathbb{R}^{n \times 1}$
has full column rank (`Function.Injective X.mulVec`). -/
theorem injective_mulVec_onesCol {n : ℕ} (hn : 0 < n) :
    Function.Injective (Matrix.of fun (_ : Fin n) (_ : Fin 1) ↦ (1 : ℝ)).mulVec := by
  intro u v huv
  have h0 := congrFun huv ⟨0, hn⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one, one_mul] at h0
  ext j
  fin_cases j
  exact h0

/-- For $n > 0$ and the location-model design matrix $X = \mathbf{1}_n$, the OLS estimator equals
the sample mean $\bar{y} = \frac{1}{n} \sum_{i=1}^n y_i$. -/
theorem olsBetaHat_onesCol {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    olsBetaHat (Matrix.of fun (_ : Fin n) (_ : Fin 1) ↦ (1 : ℝ)) y 0 =
      (∑ i : Fin n, y i) / (n : ℝ) := by
  let X : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hunit : IsUnit (gramMatrix X).det :=
    (isUnit_det_gramMatrix_iff_injective X).mpr (injective_mulVec_onesCol hn)
  have hnorm := congrFun (gramMatrix_mulVec_multipleOlsEstimate hunit y.ofLp) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, gramMatrix_apply, Matrix.of_apply,
    mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Matrix.transpose_apply,
    one_mul, X] at hnorm
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [olsBetaHat_apply]
  exact (eq_div_iff hn_ne).mpr (by simpa only [mul_comm] using hnorm)

/-- For $n > 0$ and the location-model design matrix $X = \mathbf{1}_n$, the residual sum of
squares equals $\sum_{i=1}^n (y_i - \bar{y})^2$. -/
theorem rss_onesCol {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    rss (Matrix.of fun (_ : Fin n) (_ : Fin 1) ↦ (1 : ℝ)) y =
      ∑ i : Fin n, (y i - (∑ k : Fin n, y k) / (n : ℝ)) ^ 2 := by
  let X : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  rw [rss_eq_norm_sq_sub_olsBetaHat, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfit : (X.toEuclideanLin (olsBetaHat X y)) i = (∑ k : Fin n, y k) / (n : ℝ) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.of_apply, one_mul, X]
    exact olsBetaHat_onesCol hn y
  change (y i - (X.toEuclideanLin (olsBetaHat X y)) i) ^ 2 = _
  rw [hfit]

/-- Constant-vector Gaussian location-model specialization ($d = 1$, $X = \mathbf{1}_n$, $n > 0$)
of the known-variance flat-prior PPC $p$-value identity:
$p(\eta) = 1 - F_{\chi^2_n}\bigl(\sum_{i=1}^n (y_i - \bar{y})^2 / \sigma_0^2\bigr)$. -/
theorem ppcPValueKnown_locationModel {n : ℕ} (hn : 0 < n) {σ₀ η : ℝ} (hσ₀ : 0 < σ₀)
    (hη : 0 < η) (y : EuclideanSpace ℝ (Fin n)) :
    ppcPValueKnown σ₀ η (Matrix.of fun (_ : Fin n) (_ : Fin 1) ↦ (1 : ℝ)) y =
      1 - cdf (chiSquaredMeasure n)
        ((∑ i : Fin n, (y i - (∑ k : Fin n, y k) / (n : ℝ)) ^ 2) / σ₀ ^ 2) := by
  rw [ppcPValueKnown_eq hσ₀ hη (injective_mulVec_onesCol hn) y, rss_onesCol hn y]

/-- **Gaussian scale-location group invariance** of `ppcPValueKnown`: under rescaling and
design-column shift `(y, σ₀) ↦ (c • y + X b, |c| * σ₀)` with `c ≠ 0`, `ppcPValueKnown` is
invariant. -/
theorem ppcPValueKnown_scale_location_invariant {σ₀ η c : ℝ} (hσ₀ : 0 < σ₀) (hc : c ≠ 0)
    (hη : 0 < η) {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec)
    (y : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin d)) :
    ppcPValueKnown (|c| * σ₀) η X (c • y + X.toEuclideanLin b) = ppcPValueKnown σ₀ η X y := by
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hcσ₀ : 0 < |c| * σ₀ := mul_pos (abs_pos.mpr hc) hσ₀
  rw [ppcPValueKnown_eq hcσ₀ hη hX, ppcPValueKnown_eq hσ₀ hη hX y,
    rss_smul_add_toEuclideanLin hunit c y b]
  congr 2
  rw [mul_pow, sq_abs]
  field_simp [hc]

end SelectorDegeneracy

end Papers.arxiv_2606_07169

end
