module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Ditlevsen, Peter Ditlevsen, "Early
   Warning Signals Can Vanish or Amplify: Dimensionality in Complex Systems", arXiv:2609.01164,
   https://arxiv.org/abs/2609.01164. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_01164.ColoredNoise
public import Papers.arxiv_2609_01164.InertialCovarianceAndDuffing
public import Papers.arxiv_2609_01164.MultidimensionalProjection

/-!
# Source Discrepancy Counterexamples for `arXiv:2609.01164v1`

Formal counterexamples on genuine model carriers demonstrating the algebraic sign and factor
discrepancies in compiled `main.tex` (lines 1–642,
`arXiv:2609.01164v1`) documented in `README.md#formalization-notes`.

## Main declarations

* `erratum_sec3_1d_2d_variance_ratio`: `main.tex` line 486 writes
  $\mathrm{Var}(X_t^{[1D]}) = \frac{1}{\eta}\mathrm{Var}(X_t^{[2D]})$ instead of
  $\eta\,\mathrm{Var}(X_t^{[2D]})$.
* `erratum_sec3_overdamped_offdiag_signs`: `main.tex` lines 510–511 swap the signs of the
  $(1,2)$ and $(2,1)$ entries in the overdamped matrix exponential $e^{A\Delta}$.
* `erratum_sec4_eigenvalue_signs`: `main.tex` line 565 states eigenvalues $\alpha, \beta$ instead
  of $-\alpha, -\beta$ for $A(\lambda)$.
* `erratum_sec4_matrix_exp_lower_left`: `main.tex` line 579 prints $\frac{1}{2\beta(\alpha+\beta)}$
  instead of $0$ in the $(2,1)$ entry of $e^{A(\lambda)\Delta}$.
* `erratum_sec4_autocov_entry_12`: `main.tex` line 595 omits $2\beta$ from the denominator of
  $COV_{12}$.
* `erratum_sec4_variance_matching_sign`: `main.tex` line 607 writes $\alpha(\lambda_0) - \beta$
  instead of $\alpha(\lambda_0) + \beta$ in the baseline variance-matching formula.

## Source correspondence

* `main.tex` lines 486, 510–511, 565, 579, 595, and 607. All six items are documented with full
  mathematical explanations in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2609_01164

open Polynomial

/-- **Erratum 1 (`main.tex` line 486)**: For identical $\sigma \neq 0$, potential stiffness
$\alpha > 0$, and damping $\eta > 0$ with $\eta \neq 1$, the 1D stationary variance
$\sigma^2 / (2\alpha)$ equals $\eta\,\mathrm{Var}(X_t^{[2D]})$, not
$\frac{1}{\eta}\mathrm{Var}(X_t^{[2D]})$. -/
theorem erratum_sec3_1d_2d_variance_ratio {alpha eta sigma : ℝ}
    (halpha : 0 < alpha) (heta : 0 < eta) (heta_ne : eta ≠ 1) (hsigma : sigma ≠ 0) :
    sigma ^ 2 / (2 * alpha) ≠ (1 / eta) * inertialPosVar alpha eta sigma := by
  rw [oneDPosVar_eq_eta_mul_inertialPosVar alpha heta.ne' sigma]
  have hvar : 0 < inertialPosVar alpha eta sigma := by
    simp only [inertialPosVar_def]; positivity
  intro heq
  have h1 : eta = 1 / eta := mul_right_cancel₀ hvar.ne' heq
  have hsq : eta ^ 2 = 1 := by
    calc eta ^ 2 = eta * eta := sq eta
      _ = (1 / eta) * eta := by nth_rw 1 [h1]
      _ = 1 := div_mul_cancel₀ 1 heta.ne'
  rcases sq_eq_one_iff.mp hsq with rfl | hneg
  · exact heta_ne rfl
  · linarith

/-- **Erratum 2 (`main.tex` lines 510–511)**: In the overdamped regime $D = \eta^2 - 4\alpha > 0$
with $\alpha > 0$ and $\Delta > 0$, the true $(0,1)$ and $(1,0)$ entries of $e^{\Delta A}$ have
opposite signs to the printed expressions. -/
theorem erratum_sec3_overdamped_offdiag_signs {alpha eta Δ : ℝ}
    (halpha : 0 < alpha) (hD : 0 < inertialDiscriminant alpha eta) (hΔ : 0 < Δ) :
    let D := inertialDiscriminant alpha eta; let γ := Real.sqrt D / 2
    NormedSpace.exp (Δ • inertialDriftMat alpha eta) 0 1 ≠
      Real.exp (-eta * Δ / 2) * (-(2 / Real.sqrt D) * Real.sinh (γ * Δ)) ∧
    NormedSpace.exp (Δ • inertialDriftMat alpha eta) 1 0 ≠
      Real.exp (-eta * Δ / 2) * ((2 * alpha / Real.sqrt D) * Real.sinh (γ * Δ)) := by
  intro D γ
  have hsD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsinh_pos : 0 < Real.sinh (γ * Δ) := Real.sinh_pos_iff.mpr (by positivity)
  have hexp_pos : 0 < Real.exp (-eta * Δ / 2) := Real.exp_pos _
  rw [exp_inertialDriftMat_overdamped_apply hD Δ 0 1,
    exp_inertialDriftMat_overdamped_apply hD Δ 1 0]
  simp only [Fin.isValue, ite_true, ite_false, show ((1 : Fin 2) = 0) = False by decide]
  refine ⟨?_, ?_⟩
  · have hpos : 0 < Real.exp (-eta * Δ / 2) * ((2 / Real.sqrt D) * Real.sinh (γ * Δ)) := by
      positivity
    linarith
  · have hpos : 0 < Real.exp (-eta * Δ / 2) * ((2 * alpha / Real.sqrt D) * Real.sinh (γ * Δ)) := by
      positivity
    linarith

/-- **Erratum 3 (`main.tex` line 565)**: For $\alpha > 0$ and $\beta > 0$, the eigenvalues of
`coloredDriftMat alpha beta` are $-\alpha$ and $-\beta$, not $+\alpha$ and $+\beta$. -/
theorem erratum_sec4_eigenvalue_signs {alpha beta : ℝ} (halpha : 0 < alpha) (hbeta : 0 < beta) :
    Polynomial.aeval alpha (coloredDriftMat alpha beta).charpoly ≠ 0 ∧
      Polynomial.aeval beta (coloredDriftMat alpha beta).charpoly ≠ 0 := by
  rw [coloredDriftMat_charpoly]
  simp only [map_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨mul_ne_zero (by linarith) (by linarith), mul_ne_zero (by linarith) (by linarith)⟩

/-- **Erratum 4 (`main.tex` line 579)**: For $\beta > 0$ and $\alpha + \beta > 0$, the $(1,0)$
entry of `NormedSpace.exp (Δ • coloredDriftMat alpha beta)` is `0` for all `Δ`, not
`1 / (2 * beta * (alpha + beta))`. -/
theorem erratum_sec4_matrix_exp_lower_left {alpha beta : ℝ}
    (hbeta : 0 < beta) (hab : 0 < alpha + beta) (Δ : ℝ) :
    NormedSpace.exp (Δ • coloredDriftMat alpha beta) 1 0 = 0 ∧
      NormedSpace.exp (Δ • coloredDriftMat alpha beta) 1 0 ≠ 1 / (2 * beta * (alpha + beta)) := by
  have h0 : NormedSpace.exp (Δ • coloredDriftMat alpha beta) 1 0 = 0 := by
    by_cases hne : alpha = beta
    · subst hne; rw [exp_coloredDriftMat_eq]; rfl
    · rw [exp_coloredDriftMat_of_ne hne]; rfl
  refine ⟨h0, ?_⟩
  rw [h0]; exact ne_of_lt (by positivity)

/-- **Erratum 5 (`main.tex` line 595)**: At lag $\Delta = 0$, for $\alpha > 0, \beta > 0$,
$\alpha \neq \beta$, $\sigma \neq 0$, and $2\beta \neq 1$, the true $(0,1)$ entry of
`coloredAutoCov alpha beta sigma 0` differs from the printed formula missing $2\beta$ in the
denominator. -/
theorem erratum_sec4_autocov_entry_12 {alpha beta sigma : ℝ}
    (halpha : 0 < alpha) (hbeta : 0 < beta) (hne : alpha ≠ beta) (hb_half : 2 * beta ≠ 1)
    (hsigma : sigma ≠ 0) :
    coloredAutoCov alpha beta sigma 0 0 1 ≠
      sigma ^ 2 * ((alpha + beta) * Real.exp (-beta * 0) - 2 * beta * Real.exp (-alpha * 0)) /
        ((alpha + beta) * (alpha - beta)) := by
  rw [coloredAutoCov_eq_of_ne sigma 0 halpha hbeta hne]
  simp only [Matrix.of_apply, mul_zero, Real.exp_zero, mul_one]
  have hb0 : beta ≠ 0 := hbeta.ne'
  have hab : alpha + beta ≠ 0 := by positivity
  have hsub : alpha - beta ≠ 0 := sub_ne_zero.mpr hne
  have hnum : (alpha + beta) - 2 * beta = alpha - beta := by ring
  rw [hnum]
  intro heq
  have h1 : sigma ^ 2 / (2 * beta * (alpha + beta)) = sigma ^ 2 / (alpha + beta) := by
    calc sigma ^ 2 / (2 * beta * (alpha + beta))
        = sigma ^ 2 * (alpha - beta) / (2 * beta * (alpha + beta) * (alpha - beta)) := by
          field_simp [hb0, hab, hsub]
      _ = sigma ^ 2 * (alpha - beta) / ((alpha + beta) * (alpha - beta)) := heq
      _ = sigma ^ 2 / (alpha + beta) := by field_simp [hab, hsub]
  have h3 : (2 * beta)⁻¹ = 1 := by
    have := mul_left_cancel₀ (pow_ne_zero 2 hsigma)
      (by simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1 :
        sigma ^ 2 * ((2 * beta)⁻¹ * (alpha + beta)⁻¹) = sigma ^ 2 * (alpha + beta)⁻¹)
    exact mul_right_cancel₀ (inv_ne_zero hab)
      (by simpa [mul_assoc] using this : (2 * beta)⁻¹ * (alpha + beta)⁻¹ = 1 * (alpha + beta)⁻¹)
  apply hb_half
  calc 2 * beta = ((2 * beta)⁻¹)⁻¹ := (inv_inv _).symm
    _ = (1 : ℝ)⁻¹ := by rw [h3]
    _ = 1 := inv_one

/-- **Erratum 6 (`main.tex` line 607)**: At baseline $\lambda_0 = -0.8$ (where
$\alpha_0 = 2\sqrt{0.8}$) and $\beta = 2 > \alpha_0$, substituting the printed
$\sigma_{\mathrm{red}}^2 = \beta(\alpha_0 - \beta)$ makes the colored-noise variance negative
rather than matching a positive white-noise variance $\sigma_{\mathrm{white}}^2 / (2\alpha_0)$. -/
theorem erratum_sec4_variance_matching_sign {alpha0 beta sigmaWhite : ℝ}
    (halpha0 : 0 < alpha0) (hlt : alpha0 < beta) (hsigma : sigmaWhite ≠ 0) :
    sigmaWhite ^ 2 * (beta * (alpha0 - beta)) / (2 * alpha0 * beta * (alpha0 + beta)) ≠
      sigmaWhite ^ 2 / (2 * alpha0) := by
  have hbeta : 0 < beta := halpha0.trans hlt
  have hneg : sigmaWhite ^ 2 * (beta * (alpha0 - beta)) /
      (2 * alpha0 * beta * (alpha0 + beta)) < 0 :=
    div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hsigma) (mul_neg_of_pos_of_neg hbeta (by linarith)))
      (by positivity)
  have hpos : 0 < sigmaWhite ^ 2 / (2 * alpha0) := by positivity
  linarith

end Papers.arxiv_2609_01164

end
