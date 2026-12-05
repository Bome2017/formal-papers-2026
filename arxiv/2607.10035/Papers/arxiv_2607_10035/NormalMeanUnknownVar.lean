module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando E. Betancourt, Richard Clare,
   Luis R. Pericchi, "Bounds on Intrinsic Bayes Factors and Least Favorable Intrinsic Priors for
   General Statistical Hypothesis Testing", arXiv:2607.10035, https://arxiv.org/abs/2607.10035.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.InverseGamma.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Normal Mean Hypothesis Testing with Unknown Variance

One-sample normal mean hypothesis test with unknown variance $\sigma^2 > 0$, comparing
$H_0 : \mu = \mu_0$ against $H_1 : \mu \neq \mu_0$ under modified Jeffreys priors
$\pi_0^N(\sigma) = \sigma^{-1}$ and $\pi_1^N(\mu, \sigma) = \sigma^{-2}$, in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2607_10035.unknownVarSampleMean`, `Papers.arxiv_2607_10035.unknownVarS0`,
  `Papers.arxiv_2607_10035.unknownVarS1`: sample mean $\bar y$, sums of squares $S_0^2, S_1^2$,
  and `unknownVarS0_eq_S1_add`.
* `Papers.arxiv_2607_10035.unknownVarLik`, `Papers.arxiv_2607_10035.unknownVarM0N`,
  `Papers.arxiv_2607_10035.unknownVarM1N`, `Papers.arxiv_2607_10035.unknownVarB10N`,
  `Papers.arxiv_2607_10035.unknownVarB01N`: joint normal likelihood, modified-Jeffreys marginals
  and Bayes factors, $n = 2$ specialization, and supremum $(\sqrt{\pi})^{-1}$.
* `Papers.arxiv_2607_10035.unknownVarUBT`, `Papers.arxiv_2607_10035.unknownVarLBT`:
  theoretical bounds $UB_T(y)$ and $LB_T(y)$.
* `Papers.arxiv_2607_10035.unknownVarPrior0LF`, `Papers.arxiv_2607_10035.unknownVarM0LF`,
  `Papers.arxiv_2607_10035.unknownVarPrior1LF`, `Papers.arxiv_2607_10035.unknownVarM1LF`,
  `Papers.arxiv_2607_10035.unknownVarB10LF`: LF intrinsic priors ($D \neq 0$, proper
  normalization and $2$-D integrability), LF marginals, $B_{10}^{\mathrm{LF}}(y; D)$, and
  expanded-sample identity `unknownVarB10LF_eq_expanded`.
* `Papers.arxiv_2607_10035.unknownVarB01LF`, `Papers.arxiv_2607_10035.unknownVarB01IP`,
  `Papers.arxiv_2607_10035.unknownVarB01BIC`: $t$-statistic comparison
  $B_{01}^{\mathrm{IP}} \ge 2 B_{01}^{\mathrm{LF}}$, BIC relation, and Gosset's sleep data.

## Source correspondence (`sn-article.tex`, `arXiv:2607.10035`)

* Section 2.3 (lines 491–535): `unknownVarM0N_eq`, `unknownVarM0N_fin_two_zero`,
  `unknownVarM1N_eq`, `unknownVarM1N_fin_two`, `unknownVarB10N_eq`,
  `unknownVarB01N_fin_two_zero_eq`, `iSup_unknownVarB01N_fin_two`, `unknownVarUBT_eq`,
  `unknownVarLBT_eq`.
* Section 3.4 (lines 1077–1132): `unknownVarM0N_centeredTrainingSample`,
  `unknownVarM1N_centeredTrainingSample`, `unknownVarPrior0LF_eq_inverseGammaPDFReal`,
  `integral_unknownVarPrior0LF_eq_one`, `unknownVarM0LF_eq`, `integral_unknownVarPrior1LF_eq_one`,
  `integral_unknownVarPrior1LF_prod_eq_one`, `unknownVarM1LF_eq`, `unknownVarB10LF_eq`,
  `unknownVarB10LF_eq_expanded`.
* Section 3.4.1 (lines 1134–1254): `two_mul_unknownVarB01LF_le_unknownVarB01IP`,
  `two_mul_unknownVarB01LF_lt_unknownVarB01IP`, `tendsto_unknownVarB01IP_div_unknownVarB01LF`,
  `unknownVarB01BIC_eq_sqrt_two_mul`.
* Section 3.5 (lines 1257–1291): `gossetSleep_B01LF_ss_bounds`,
  `gossetSleep_B01LF_x_bounds`, `gossetSleep_B01IP_bounds`, `gossetSleep_two_mul_B01LF_lt_B01IP`.

## Formalization notes

* In `sn-article.tex` line 499, the displayed alternative minimal-sample marginal reads
  $m_1^N(y^*(\ell)) = (\sqrt{\pi (y_1^* - y_2^*)^2})^{-1}$; under $\pi_1^N(\mu, \sigma) =
  \sigma^{-2}$ the true value is $(\sqrt{\pi}\, (y_1^* - y_2^*)^2)^{-1}$ (`unknownVarM1N_fin_two`,
  matching line 508), differing whenever $y_1^* \neq y_2^*$ and $|y_1^* - y_2^*| \neq 1$
  (`unknownVarM1N_fin_two_ne_printed_sqrt`, `unknownVarM1N_fin_two_counterexample`).
* In `sn-article.tex` lines 1108, 1123–1125, and 1131, $\pi_1^{\mathrm{LF}}(\mu, \sigma)$ is
  printed as $\frac{|D|}{\pi} \sigma^{-3} \exp(-D^2/(4\sigma^2) - (\mu-\mu_0)^2/\sigma^2)$
  (matching $\pi_1^N = \sigma^{-1}$ rather than $\pi_1^N = \sigma^{-2}$, where the true LF prior
  has $\frac{D^2}{2\sqrt{\pi}} \sigma^{-4}$ and yields $m_1^{\mathrm{LF}}$ with exponent
  $-(n+2)/2$ and $\Gamma((n+2)/2)$). Under both the true $\sigma^{-4}$ prior and the printed
  `m1_LF / m0_LF` formulas at lines 1120–1125, $D$ does not cancel and the ratio does not equal
  $\sqrt{2/n}(S_0^2 / S_1^2)^{n/2}$ at line 1131 (`unknownVarPrior1LF_ne_printed`,
  `unknownVarB10LF_erratum_witness`).
-/

@[expose] public section

set_option linter.style.longFile 1700

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology NNReal BigOperators

namespace Papers.arxiv_2607_10035

/-! ### Private integration and supremum helpers -/

private lemma csSup_image_eq_of_attained {α : Type*} {s : Set α} {f : α → ℝ} {M : ℝ}
    {x0 : α} (hx0 : x0 ∈ s) (hfx0 : f x0 = M) (hle : ∀ x ∈ s, f x ≤ M) :
    sSup (f '' s) = M :=
  csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨M, x0, hx0, hfx0⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx) (fun w hw ↦ ⟨M, ⟨x0, hx0, hfx0⟩, hw⟩)

private lemma integral_const_mul_exp_neg_mul_sq_sub (c a m : ℝ) :
    (∫ μ : ℝ, c * exp (-a * (μ - m) ^ 2)) = c * √(π / a) := by
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ exp (-a * u ^ 2)) m, integral_gaussian]

private lemma rpow_neg_two_integrand_eq (a r : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (|(-2 : ℝ)| * σ ^ (-2 - 1 : ℝ)) •
        ((σ ^ (-2 : ℝ)) ^ (a - 1) * exp (-(r * σ ^ (-2 : ℝ)))) =
      2 * (σ ^ (-2 * a - 1) * exp (-r / σ ^ 2)) := by
  simp only [smul_eq_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpow : (σ ^ (-2 : ℝ)) ^ (a - 1) = σ ^ (-2 * a + 2) := by
    rw [← rpow_mul hσ.le]; congr 1; ring
  have hpow2 : σ ^ (-2 - 1 : ℝ) * σ ^ (-2 * a + 2) = σ ^ (-2 * a - 1) := by
    rw [← rpow_add hσ]; congr 1; ring
  have hexp : -(r * σ ^ (-2 : ℝ)) = -r / σ ^ 2 := by
    rw [rpow_neg hσ.le, ← rpow_natCast σ 2]; norm_num; ring
  rw [hpow, hexp, ← hpow2]; ring

private lemma integrableOn_rpow_neg_two_mul_sub_one_exp_neg_div_Ioi {a r : ℝ} (ha : 0 < a)
    (hr : 0 < r) : IntegrableOn (fun σ : ℝ ↦ σ ^ (-2 * a - 1) * exp (-r / σ ^ 2)) (Ioi 0) := by
  have hbase : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * exp (-(r * u))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (by linarith)
      one_pos hr).congr_fun (fun u _ ↦ by simp [neg_mul]) measurableSet_Ioi
  rw [← integrableOn_Ioi_comp_rpow_iff _ (p := -2) (by norm_num)] at hbase
  have hmul : IntegrableOn (fun σ : ℝ ↦ (2 : ℝ)⁻¹ * ((|(-2 : ℝ)| * σ ^ (-2 - 1 : ℝ)) •
      ((σ ^ (-2 : ℝ)) ^ (a - 1) * exp (-(r * σ ^ (-2 : ℝ)))))) (Ioi 0) :=
    hbase.const_mul (2 : ℝ)⁻¹
  refine hmul.congr_fun (fun σ (hσ : 0 < σ) ↦ ?_) measurableSet_Ioi
  dsimp only; rw [rpow_neg_two_integrand_eq a r hσ]; ring

private lemma integral_rpow_neg_two_mul_sub_one_exp_neg_div_Ioi {a r : ℝ} (ha : 0 < a)
    (hr : 0 < r) : (∫ σ : ℝ in Ioi 0, σ ^ (-2 * a - 1) * exp (-r / σ ^ 2)) =
      (1 / 2 : ℝ) * (1 / r) ^ a * Gamma a := by
  have hsub := integral_comp_rpow_Ioi
    (fun u : ℝ ↦ u ^ (a - 1) * exp (-(r * u))) (p := -2) (by norm_num)
  rw [integral_rpow_mul_exp_neg_mul_Ioi ha hr] at hsub
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ hσ ↦ rpow_neg_two_integrand_eq a r hσ),
    integral_const_mul] at hsub; linarith

/-! ### Sample Statistics and Joint Likelihood -/

/-- Sample mean $\bar{y} = \frac{1}{n} \sum_{i=1}^n y_i$ of $n$ real observations. -/
def unknownVarSampleMean {n : ℕ} (y : Fin n → ℝ) : ℝ := (∑ i, y i) / (n : ℝ)

theorem unknownVarSampleMean_def {n : ℕ} (y : Fin n → ℝ) :
    unknownVarSampleMean y = (∑ i, y i) / (n : ℝ) := rfl

theorem unknownVarSampleMean_fin_two (y : Fin 2 → ℝ) :
    unknownVarSampleMean y = (y 0 + y 1) / 2 := by simp [unknownVarSampleMean, Fin.sum_univ_two]

/-- Null sum of squares $S_0^2 = \sum_{i=1}^n (y_i - \mu_0)^2$ around $\mu_0$. -/
def unknownVarS0 {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) : ℝ := ∑ i, (y i - μ0) ^ 2

theorem unknownVarS0_def {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) :
    unknownVarS0 μ0 y = ∑ i, (y i - μ0) ^ 2 := rfl

theorem unknownVarS0_nonneg {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) : 0 ≤ unknownVarS0 μ0 y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem unknownVarS0_fin_two (μ0 : ℝ) (y : Fin 2 → ℝ) :
    unknownVarS0 μ0 y = (y 0 - μ0) ^ 2 + (y 1 - μ0) ^ 2 := by simp [unknownVarS0, Fin.sum_univ_two]

theorem unknownVarS0_fin_two_zero (y : Fin 2 → ℝ) :
    unknownVarS0 0 y = y 0 ^ 2 + y 1 ^ 2 := by simp [unknownVarS0, Fin.sum_univ_two]

/-- Centered sum of squares $S_1^2 = \sum_{i=1}^n (y_i - \bar{y})^2$. -/
def unknownVarS1 {n : ℕ} (y : Fin n → ℝ) : ℝ := ∑ i, (y i - unknownVarSampleMean y) ^ 2

theorem unknownVarS1_def {n : ℕ} (y : Fin n → ℝ) :
    unknownVarS1 y = ∑ i, (y i - unknownVarSampleMean y) ^ 2 := rfl

theorem unknownVarS1_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ unknownVarS1 y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem unknownVarS1_fin_two (y : Fin 2 → ℝ) : unknownVarS1 y = (y 0 - y 1) ^ 2 / 2 := by
  rw [unknownVarS1, Fin.sum_univ_two, unknownVarSampleMean_fin_two]; ring

theorem unknownVarS1_fin_two_pos {y : Fin 2 → ℝ} (hy : y 0 ≠ y 1) : 0 < unknownVarS1 y := by
  rw [unknownVarS1_fin_two]; have := sub_ne_zero.mpr hy; positivity

private lemma sum_sub_unknownVarSampleMean_eq_zero {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) :
    ∑ i, (y i - unknownVarSampleMean y) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, unknownVarSampleMean, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn), sub_self]

/-- Orthogonal decomposition $S_0^2 = S_1^2 + n (\bar{y} - \mu_0)^2$. -/
theorem unknownVarS0_eq_S1_add {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) :
    unknownVarS0 μ0 y = unknownVarS1 y + (n : ℝ) * (unknownVarSampleMean y - μ0) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [unknownVarS0, unknownVarS1]
  · have hpoint : ∀ i : Fin n, (y i - μ0) ^ 2 = (y i - unknownVarSampleMean y) ^ 2 +
        2 * (unknownVarSampleMean y - μ0) * (y i - unknownVarSampleMean y) +
        (unknownVarSampleMean y - μ0) ^ 2 := fun i ↦ by ring
    simp_rw [unknownVarS0, hpoint, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_sub_unknownVarSampleMean_eq_zero hn, mul_zero, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, unknownVarS1]

/-- Monotonicity of sums of squares: $S_1^2 \le S_0^2$. -/
theorem unknownVarS1_le_S0 {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) :
    unknownVarS1 y ≤ unknownVarS0 μ0 y := by
  rw [unknownVarS0_eq_S1_add μ0 y]
  linarith [show 0 ≤ (n : ℝ) * (unknownVarSampleMean y - μ0) ^ 2 by positivity]

theorem unknownVarS0_pos_of_S1_pos {n : ℕ} (μ0 : ℝ) {y : Fin n → ℝ}
    (hS1 : 0 < unknownVarS1 y) : 0 < unknownVarS0 μ0 y :=
  lt_of_lt_of_le hS1 (unknownVarS1_le_S0 μ0 y)

theorem unknownVarS0_div_S1_eq_one_add {n : ℕ} (μ0 : ℝ) {y : Fin n → ℝ}
    (hS1 : 0 < unknownVarS1 y) : unknownVarS0 μ0 y / unknownVarS1 y =
      1 + (n : ℝ) * (unknownVarSampleMean y - μ0) ^ 2 / unknownVarS1 y := by
  rw [unknownVarS0_eq_S1_add μ0 y, add_div, div_self hS1.ne']

/-- Joint normal likelihood $f(y \mid \mu, \sigma) = (2\pi)^{-n/2} \sigma^{-n}
\exp(-\frac{1}{2\sigma^2} \sum_{i=1}^n (y_i - \mu)^2)$ for $n$ independent
$\mathcal{N}(\mu, \sigma^2)$ observations. -/
def unknownVarLik (n : ℕ) (μ σ : ℝ) (y : Fin n → ℝ) : ℝ :=
  (2 * π) ^ (-(n : ℝ) / 2) * σ ^ (-(n : ℝ)) * exp (-(∑ i, (y i - μ) ^ 2) / (2 * σ ^ 2))

theorem unknownVarLik_def (n : ℕ) (μ σ : ℝ) (y : Fin n → ℝ) : unknownVarLik n μ σ y =
    (2 * π) ^ (-(n : ℝ) / 2) * σ ^ (-(n : ℝ)) * exp (-(∑ i, (y i - μ) ^ 2) / (2 * σ ^ 2)) := rfl

theorem unknownVarLik_pos (n : ℕ) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : Fin n → ℝ) :
    0 < unknownVarLik n μ σ y := by rw [unknownVarLik]; positivity

theorem unknownVarLik_nonneg (n : ℕ) (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (y : Fin n → ℝ) :
    0 ≤ unknownVarLik n μ σ y := by rw [unknownVarLik]; positivity

private def sqNNReal (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
private lemma coe_sqNNReal (σ : ℝ) : (sqNNReal σ : ℝ) = σ ^ 2 := rfl

/-- For $\sigma > 0$, `unknownVarLik` coincides with the product of Mathlib Gaussian densities
`gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (y i)`. -/
theorem unknownVarLik_eq_prod_gaussianPDFReal (n : ℕ) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin n → ℝ) :
    unknownVarLik n μ σ y = ∏ i, gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (y i) := by
  change unknownVarLik n μ σ y = ∏ i, gaussianPDFReal μ (sqNNReal σ) (y i)
  have hprod : ∏ i : Fin n, gaussianPDFReal μ (sqNNReal σ) (y i) =
      ∏ i : Fin n, (√(2 * π) * σ)⁻¹ * exp (-(y i - μ) ^ 2 / (2 * σ ^ 2)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [gaussianPDFReal, coe_sqNNReal]; rw [sqrt_mul (by positivity), sqrt_sq hσ.le]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, unknownVarLik, mul_inv, mul_pow, inv_pow, inv_pow,
    ← rpow_natCast (√(2 * π)) n, ← rpow_natCast σ n, sqrt_eq_rpow, ← rpow_mul (by positivity),
    ← rpow_neg (by positivity), ← rpow_neg hσ.le,
    show -(n : ℝ) / 2 = -((1 / 2 : ℝ) * (n : ℝ)) by ring]
  simp only [neg_div, Finset.sum_neg_distrib, Finset.sum_div]

/-! ### Modified Jeffreys Marginals, Bayes Factors, and Theoretical Bounds -/

/-- Null marginal density
$m_0^N(y) = \int_0^\infty f(y \mid \mu_0, \sigma)\, \sigma^{-1} \, d\sigma$
under the modified Jeffreys prior $\pi_0^N(\sigma) = \sigma^{-1}$. -/
def unknownVarM0N {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ σ in Ioi 0, unknownVarLik n μ0 σ y * σ⁻¹

theorem unknownVarM0N_def {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) :
    unknownVarM0N μ0 y = ∫ σ in Ioi 0, unknownVarLik n μ0 σ y * σ⁻¹ := rfl

/-- Exact closed form of the null marginal density for $n \ge 1$ and $S_0^2 > 0$:
$m_0^N(y) = \frac{1}{2} \pi^{-n/2} \Gamma(n/2) (S_0^2)^{-n/2}$. -/
theorem unknownVarM0N_eq {n : ℕ} (hn : 1 ≤ n) (μ0 : ℝ) {y : Fin n → ℝ}
    (hS0 : 0 < unknownVarS0 μ0 y) : unknownVarM0N μ0 y = (1 / 2 : ℝ) * π ^ (-(n : ℝ) / 2) *
      Gamma ((n : ℝ) / 2) * (unknownVarS0 μ0 y) ^ (-(n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcongr : ∀ σ ∈ Ioi (0 : ℝ), unknownVarLik n μ0 σ y * σ⁻¹ = (2 * π) ^ (-(n : ℝ) / 2) *
      (σ ^ (-2 * ((n : ℝ) / 2) - 1) * exp (-(unknownVarS0 μ0 y / 2) / σ ^ 2)) := by
    intro σ (hσ : 0 < σ); rw [unknownVarLik, ← unknownVarS0_def]
    have hpow : σ ^ (-(n : ℝ)) * σ⁻¹ = σ ^ (-2 * ((n : ℝ) / 2) - 1) := by
      rw [← rpow_neg_one σ, ← rpow_add hσ]; congr 1; ring
    rw [show -unknownVarS0 μ0 y / (2 * σ ^ 2) = -(unknownVarS0 μ0 y / 2) / σ ^ 2 by ring,
      ← hpow]; ring
  rw [unknownVarM0N, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_rpow_neg_two_mul_sub_one_exp_neg_div_Ioi (by positivity) (by positivity),
    show (1 : ℝ) / (unknownVarS0 μ0 y / 2) = 2 * (unknownVarS0 μ0 y)⁻¹ by field_simp [hS0.ne'],
    mul_rpow zero_le_two (inv_nonneg.mpr hS0.le), inv_rpow hS0.le, ← rpow_neg hS0.le,
    mul_rpow zero_le_two pi_pos.le, ← show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring]
  have h2 : (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) = 1 := by
    rw [← rpow_add zero_lt_two, show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, rpow_zero]
  calc (2 : ℝ) ^ (-(n : ℝ) / 2) * π ^ (-(n : ℝ) / 2) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ ((n : ℝ) / 2) *
        (unknownVarS0 μ0 y) ^ (-(n : ℝ) / 2)) * Gamma ((n : ℝ) / 2))
      = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2)) * π ^ (-(n : ℝ) / 2) *
          Gamma ((n : ℝ) / 2) * (unknownVarS0 μ0 y) ^ (-(n : ℝ) / 2) := by ring
    _ = _ := by rw [h2, mul_one]

/-- Minimal-sample ($n = 2$, $\mu_0 = 0$) specialization of the null marginal density:
$m_0^N(y_1, y_2) = (2\pi (y_1^2 + y_2^2))^{-1}$. -/
theorem unknownVarM0N_fin_two_zero (y : Fin 2 → ℝ) :
    unknownVarM0N 0 y = (2 * π * (y 0 ^ 2 + y 1 ^ 2))⁻¹ := by
  have hS0_nonneg : 0 ≤ y 0 ^ 2 + y 1 ^ 2 := by positivity
  rcases hS0_nonneg.eq_or_lt with hzero | hpos
  · have hS0_zero : ∑ i : Fin 2, (y i - 0) ^ 2 = 0 := by
      rw [Fin.sum_univ_two]; simpa using hzero.symm
    have hcongr : ∀ σ ∈ Ioi (0 : ℝ), unknownVarLik 2 0 σ y * σ⁻¹ = (2 * π)⁻¹ * σ ^ (-3 : ℝ) := by
      intro σ (hσ : 0 < σ)
      rw [unknownVarLik, hS0_zero, show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, rpow_neg_one]
      have hpow : σ ^ (-((2 : ℕ) : ℝ)) * σ⁻¹ = σ ^ (-3 : ℝ) := by
        rw [← rpow_neg_one σ, ← rpow_add hσ]; congr 1; norm_num
      rw [neg_zero, zero_div, exp_zero, mul_one, mul_assoc, hpow]
    rw [unknownVarM0N, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      setIntegral_Ioi_zero_rpow (-3 : ℝ), mul_zero, ← hzero, mul_zero, inv_zero]
  · have hS0_pos : 0 < unknownVarS0 0 y := by rwa [unknownVarS0_fin_two_zero]
    rw [unknownVarM0N_eq (by omega) 0 hS0_pos, unknownVarS0_fin_two_zero,
      show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
      rpow_neg_one, rpow_neg_one, Gamma_one, mul_one]
    field_simp [pi_ne_zero, hpos.ne']

/-- Alternative marginal density
$m_1^N(y) = \int_0^\infty (\int_{\mathbb{R}} f(y \mid \mu, \sigma)\, d\mu)\, \sigma^{-2}\, d\sigma$
under $\pi_1^N(\mu, \sigma) = \sigma^{-2}$. -/
def unknownVarM1N {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∫ σ in Ioi 0, (∫ μ, unknownVarLik n μ σ y) * σ ^ (-2 : ℝ)

theorem unknownVarM1N_def {n : ℕ} (y : Fin n → ℝ) :
    unknownVarM1N y = ∫ σ in Ioi 0, (∫ μ, unknownVarLik n μ σ y) * σ ^ (-2 : ℝ) := rfl

private lemma integral_unknownVarLik_mu {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin n → ℝ) : (∫ μ : ℝ, unknownVarLik n μ σ y) = (2 * π) ^ (-((n : ℝ) - 1) / 2) *
      (n : ℝ) ^ (-(1 : ℝ) / 2) * σ ^ (-((n : ℝ) - 1)) * exp (-unknownVarS1 y / (2 * σ ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2pi_pos : 0 < 2 * π := by positivity
  set ybar := unknownVarSampleMean y; set S1 := unknownVarS1 y
  have hfun : (fun μ : ℝ ↦ unknownVarLik n μ σ y) =
      fun μ ↦ ((2 * π) ^ (-(n : ℝ) / 2) * σ ^ (-(n : ℝ)) * exp (-S1 / (2 * σ ^ 2))) *
        exp (-((n : ℝ) / (2 * σ ^ 2)) * (μ - ybar) ^ 2) := by
    ext μ; rw [unknownVarLik, ← unknownVarS0_def, unknownVarS0_eq_S1_add μ y]
    rw [show -(S1 + (n : ℝ) * (ybar - μ) ^ 2) / (2 * σ ^ 2) =
      -S1 / (2 * σ ^ 2) + -((n : ℝ) / (2 * σ ^ 2)) * (μ - ybar) ^ 2 by ring, exp_add]; ring
  have hsqrt : √(π / ((n : ℝ) / (2 * σ ^ 2))) =
      (2 * π) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * σ := by
    rw [show π / ((n : ℝ) / (2 * σ ^ 2)) = (2 * π) * (n : ℝ)⁻¹ * σ ^ 2 by
        field_simp [hn_pos.ne', hσ.ne'], sqrt_mul (by positivity), sqrt_mul h2pi_pos.le,
      sqrt_sq hσ.le, sqrt_eq_rpow, sqrt_eq_rpow, inv_rpow hn_pos.le, ← rpow_neg hn_pos.le]; ring_nf
  have h2pi : (2 * π) ^ (-(n : ℝ) / 2) * (2 * π) ^ ((1 : ℝ) / 2) =
      (2 * π) ^ (-((n : ℝ) - 1) / 2) := by rw [← rpow_add h2pi_pos]; congr 1; ring
  have hσpow : σ ^ (-(n : ℝ)) * σ = σ ^ (-((n : ℝ) - 1)) := by
    nth_rw 2 [← rpow_one σ]; rw [← rpow_add hσ]; congr 1; ring
  rw [hfun, integral_const_mul_exp_neg_mul_sq_sub, hsqrt]
  calc (2 * π) ^ (-(n : ℝ) / 2) * σ ^ (-(n : ℝ)) * exp (-S1 / (2 * σ ^ 2)) *
        ((2 * π) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) * σ)
      = ((2 * π) ^ (-(n : ℝ) / 2) * (2 * π) ^ ((1 : ℝ) / 2)) *
          (n : ℝ) ^ (-(1 : ℝ) / 2) * (σ ^ (-(n : ℝ)) * σ) * exp (-S1 / (2 * σ ^ 2)) := by ring
    _ = _ := by rw [h2pi, hσpow]

/-- Exact closed form of the alternative marginal density for $n \ge 2$ and $S_1^2 > 0$:
$m_1^N(y) = \pi^{-(n-1)/2} 2^{-1/2} n^{-1/2} \Gamma(n/2) (S_1^2)^{-n/2}$. -/
theorem unknownVarM1N_eq {n : ℕ} (hn : 2 ≤ n) {y : Fin n → ℝ} (hS1 : 0 < unknownVarS1 y) :
    unknownVarM1N y = π ^ (-((n : ℝ) - 1) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2) *
      (n : ℝ) ^ (-(1 : ℝ) / 2) * Gamma ((n : ℝ) / 2) * (unknownVarS1 y) ^ (-(n : ℝ) / 2) := by
  have hn1 : 1 ≤ n := by omega
  have hcongr : ∀ σ ∈ Ioi (0 : ℝ), (∫ μ, unknownVarLik n μ σ y) * σ ^ (-2 : ℝ) =
      ((2 * π) ^ (-((n : ℝ) - 1) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2)) *
        (σ ^ (-2 * ((n : ℝ) / 2) - 1) * exp (-(unknownVarS1 y / 2) / σ ^ 2)) := by
    intro σ (hσ : 0 < σ); rw [integral_unknownVarLik_mu hn1 hσ y]
    have hpow : σ ^ (-((n : ℝ) - 1)) * σ ^ (-2 : ℝ) = σ ^ (-2 * ((n : ℝ) / 2) - 1) := by
      rw [← rpow_add hσ]; congr 1; ring
    rw [show -unknownVarS1 y / (2 * σ ^ 2) = -(unknownVarS1 y / 2) / σ ^ 2 by ring, ← hpow]; ring
  have ha : 0 < (n : ℝ) / 2 := by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; positivity
  rw [unknownVarM1N, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_rpow_neg_two_mul_sub_one_exp_neg_div_Ioi ha (by positivity),
    show (1 : ℝ) / (unknownVarS1 y / 2) = 2 * (unknownVarS1 y)⁻¹ by field_simp [hS1.ne'],
    mul_rpow zero_le_two (inv_nonneg.mpr hS1.le), inv_rpow hS1.le, ← rpow_neg hS1.le,
    mul_rpow zero_le_two pi_pos.le, ← show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring]
  have h2pow : (2 : ℝ) ^ (-((n : ℝ) - 1) / 2) * (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) =
      (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [one_div, ← rpow_neg_one (2 : ℝ), ← rpow_add zero_lt_two, ← rpow_add zero_lt_two]
    congr 1; ring
  calc (2 : ℝ) ^ (-((n : ℝ) - 1) / 2) * π ^ (-((n : ℝ) - 1) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) *
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ ((n : ℝ) / 2) * (unknownVarS1 y) ^ (-(n : ℝ) / 2)) *
          Gamma ((n : ℝ) / 2))
      = π ^ (-((n : ℝ) - 1) / 2) * ((2 : ℝ) ^ (-((n : ℝ) - 1) / 2) * (1 / 2 : ℝ) *
          (2 : ℝ) ^ ((n : ℝ) / 2)) * (n : ℝ) ^ (-(1 : ℝ) / 2) * Gamma ((n : ℝ) / 2) *
          (unknownVarS1 y) ^ (-(n : ℝ) / 2) := by ring
    _ = _ := by rw [h2pow]

/-- Minimal-sample ($n = 2$) specialization of the alternative marginal density:
$m_1^N(y_1, y_2) = (\sqrt{\pi}\, (y_1 - y_2)^2)^{-1}$. -/
theorem unknownVarM1N_fin_two (y : Fin 2 → ℝ) :
    unknownVarM1N y = (√π * (y 0 - y 1) ^ 2)⁻¹ := by
  rcases eq_or_ne (y 0) (y 1) with heq | hne
  · have hS1_zero : unknownVarS1 y = 0 := by
      rw [unknownVarS1_fin_two, heq, sub_self, sq, mul_zero, zero_div]
    have hcongr : ∀ σ ∈ Ioi (0 : ℝ), (∫ μ, unknownVarLik 2 μ σ y) * σ ^ (-2 : ℝ) =
        ((2 * π) ^ (-(((2 : ℕ) : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) *
          σ ^ (-3 : ℝ) := by
      intro σ (hσ : 0 < σ); rw [integral_unknownVarLik_mu (by omega) hσ y, hS1_zero]
      have hpow : σ ^ (-(((2 : ℕ) : ℝ) - 1)) * σ ^ (-2 : ℝ) = σ ^ (-3 : ℝ) := by
        rw [← rpow_add hσ]; congr 1; norm_num
      rw [neg_zero, zero_div, exp_zero, mul_one, mul_assoc, hpow]
    rw [unknownVarM1N, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      setIntegral_Ioi_zero_rpow (-3 : ℝ), mul_zero, heq, sub_self, sq, mul_zero, mul_zero,
      inv_zero]
  · have hS1_pos : 0 < unknownVarS1 y := unknownVarS1_fin_two_pos hne
    rw [unknownVarM1N_eq (le_refl 2) hS1_pos, unknownVarS1_fin_two,
      show -(((2 : ℕ) : ℝ) - 1) / 2 = -(1 / 2 : ℝ) by norm_num,
      show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num,
      show ((2 : ℕ) : ℝ) = 2 by norm_num, show -(2 : ℝ) / 2 = -1 by norm_num,
      Gamma_one, mul_one, rpow_neg pi_pos.le, ← sqrt_eq_rpow, rpow_neg zero_le_two,
      ← sqrt_eq_rpow, rpow_neg_one, mul_assoc (√π)⁻¹, ← mul_inv, mul_self_sqrt zero_le_two]
    field_simp [pow_ne_zero 2 (sub_ne_zero.mpr hne), (sqrt_pos.mpr pi_pos).ne']

/-- For any non-degenerate minimal sample ($y_0 \neq y_1$) with $|y_0 - y_1| \neq 1$, the true
alternative marginal density $m_1^N(y_0, y_1) = (\sqrt{\pi}\,(y_0 - y_1)^2)^{-1}$ differs from the
expression $(\sqrt{\pi (y_0 - y_1)^2})^{-1}$ printed in the source. -/
theorem unknownVarM1N_fin_two_ne_printed_sqrt {y : Fin 2 → ℝ} (hy : y 0 ≠ y 1)
    (habs : |y 0 - y 1| ≠ 1) : unknownVarM1N y ≠ (√(π * (y 0 - y 1) ^ 2))⁻¹ := by
  rw [unknownVarM1N_fin_two y, sqrt_mul pi_pos.le, sqrt_sq_eq_abs]; intro heq
  have hsq_eq : (y 0 - y 1) ^ 2 = |y 0 - y 1| :=
    mul_left_cancel₀ (sqrt_pos.mpr pi_pos).ne' (inv_inj.mp heq)
  rw [← sq_abs (y 0 - y 1)] at hsq_eq
  rcases mul_eq_zero.mp (by linarith : |y 0 - y 1| * (|y 0 - y 1| - 1) = 0) with h | h
  · exact sub_ne_zero.mpr hy (abs_eq_zero.mp h)
  · exact habs (sub_eq_zero.mp h)

/-- Concrete witness at $y^* = (2, 0)$ showing $y_0^* \neq y_1^*$, $|y_0^* - y_1^*| \neq 1$, and
$m_1^N(y^*) \neq (\sqrt{\pi (y_0^* - y_1^*)^2})^{-1}$. -/
theorem unknownVarM1N_fin_two_counterexample :
    let y : Fin 2 → ℝ := ![2, 0]
    y 0 ≠ y 1 ∧ |y 0 - y 1| ≠ 1 ∧ unknownVarM1N y ≠ (√(π * (y 0 - y 1) ^ 2))⁻¹ := by
  intro y
  have hy : y 0 ≠ y 1 := by simp [y]
  have habs : |y 0 - y 1| ≠ 1 := by simp [y]
  exact ⟨hy, habs, unknownVarM1N_fin_two_ne_printed_sqrt hy habs⟩

/-- Improper-prior Bayes factor $B_{10}^N(y) = m_1^N(y) / m_0^N(y)$ in favor of $H_1$. -/
def unknownVarB10N {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) : ℝ := unknownVarM1N y / unknownVarM0N μ0 y

theorem unknownVarB10N_def {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) :
    unknownVarB10N μ0 y = unknownVarM1N y / unknownVarM0N μ0 y := rfl

/-- Improper-prior Bayes factor $B_{01}^N(y) = m_0^N(y) / m_1^N(y)$ in favor of $H_0$. -/
def unknownVarB01N {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) : ℝ := unknownVarM0N μ0 y / unknownVarM1N y

theorem unknownVarB01N_def {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) :
    unknownVarB01N μ0 y = unknownVarM0N μ0 y / unknownVarM1N y := rfl

/-- Closed-form expression for $B_{10}^N(y)$ when $n \ge 2$ and $S_1^2 > 0$:
$B_{10}^N(y) = \sqrt{2\pi / n} (S_0^2 / S_1^2)^{n/2}$. -/
theorem unknownVarB10N_eq {n : ℕ} (hn : 2 ≤ n) (μ0 : ℝ) {y : Fin n → ℝ}
    (hS1 : 0 < unknownVarS1 y) : unknownVarB10N μ0 y =
      √(2 * π / (n : ℝ)) * (unknownVarS0 μ0 y / unknownVarS1 y) ^ ((n : ℝ) / 2) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hS0 : 0 < unknownVarS0 μ0 y := unknownVarS0_pos_of_S1_pos μ0 hS1
  have hGamma : Gamma ((n : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hpi_split : π ^ (-((n : ℝ) - 1) / 2) / π ^ (-(n : ℝ) / 2) = √π := by
    rw [← rpow_sub pi_pos, sqrt_eq_rpow]; congr 1; ring
  have h2_split : (2 : ℝ) ^ (-(1 : ℝ) / 2) / (1 / 2 : ℝ) = √2 := by
    rw [sqrt_eq_rpow, show (2 : ℝ) ^ (-(1 : ℝ) / 2) / (1 / 2 : ℝ) =
        (2 : ℝ) ^ (-(1 : ℝ) / 2) * (2 : ℝ) ^ (1 : ℝ) by rw [rpow_one]; ring,
      ← rpow_add zero_lt_two]; congr 1; norm_num
  have hS_split : (unknownVarS1 y) ^ (-(n : ℝ) / 2) / (unknownVarS0 μ0 y) ^ (-(n : ℝ) / 2) =
      (unknownVarS0 μ0 y / unknownVarS1 y) ^ ((n : ℝ) / 2) := by
    rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, rpow_neg hS1.le, rpow_neg hS0.le,
      inv_div_inv, div_rpow hS0.le hS1.le]
  have hsqrt_comb : √2 * √π * (n : ℝ) ^ (-(1 : ℝ) / 2) = √(2 * π / (n : ℝ)) := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, rpow_neg hn_pos.le, ← sqrt_eq_rpow,
      ← sqrt_mul zero_le_two, ← sqrt_inv (n : ℝ), ← sqrt_mul (by positivity), div_eq_mul_inv]
  rw [unknownVarB10N, unknownVarM1N_eq hn hS1, unknownVarM0N_eq hn1 μ0 hS0]
  calc π ^ (-((n : ℝ) - 1) / 2) * (2 : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) *
        Gamma ((n : ℝ) / 2) * (unknownVarS1 y) ^ (-(n : ℝ) / 2) / ((1 / 2 : ℝ) *
        π ^ (-(n : ℝ) / 2) * Gamma ((n : ℝ) / 2) * (unknownVarS0 μ0 y) ^ (-(n : ℝ) / 2))
      = (2 ^ (-(1 : ℝ) / 2) / (1 / 2 : ℝ)) * (π ^ (-((n : ℝ) - 1) / 2) / π ^ (-(n : ℝ) / 2)) *
          (n : ℝ) ^ (-(1 : ℝ) / 2) * (Gamma ((n : ℝ) / 2) / Gamma ((n : ℝ) / 2)) *
          ((unknownVarS1 y) ^ (-(n : ℝ) / 2) / (unknownVarS0 μ0 y) ^ (-(n : ℝ) / 2)) := by
        field_simp [hGamma, (by positivity : π ^ (-(n : ℝ) / 2) ≠ 0),
          (by positivity : (unknownVarS0 μ0 y) ^ (-(n : ℝ) / 2) ≠ 0)]
    _ = _ := by rw [h2_split, hpi_split, div_self hGamma, mul_one, hS_split, hsqrt_comb]

/-- Closed-form expression for $B_{01}^N(y)$ when $n \ge 2$ and $S_1^2 > 0$:
$B_{01}^N(y) = \sqrt{n / (2\pi)} (S_1^2 / S_0^2)^{n/2}$. -/
theorem unknownVarB01N_eq {n : ℕ} (hn : 2 ≤ n) (μ0 : ℝ) {y : Fin n → ℝ}
    (hS1 : 0 < unknownVarS1 y) : unknownVarB01N μ0 y =
      √((n : ℝ) / (2 * π)) * (unknownVarS1 y / unknownVarS0 μ0 y) ^ ((n : ℝ) / 2) := by
  have hinv : unknownVarB01N μ0 y = (unknownVarB10N μ0 y)⁻¹ := by
    rw [unknownVarB01N, unknownVarB10N, inv_div]
  have hS0 : 0 < unknownVarS0 μ0 y := unknownVarS0_pos_of_S1_pos μ0 hS1
  rw [hinv, unknownVarB10N_eq hn μ0 hS1, mul_inv, ← sqrt_inv, inv_div,
    ← inv_rpow (div_nonneg hS0.le hS1.le), inv_div]

/-- Minimal-sample ($n = 2$) expression for $B_{01}^N(y)$ around arbitrary $\mu_0$:
$B_{01}^N(y_0, y_1) = (y_0 - y_1)^2 / (2 \sqrt{\pi} ((y_0 - \mu_0)^2 + (y_1 - \mu_0)^2))$. -/
theorem unknownVarB01N_fin_two_eq (μ0 : ℝ) {y : Fin 2 → ℝ} (hy : y 0 ≠ y 1) :
    unknownVarB01N μ0 y = (y 0 - y 1) ^ 2 / (2 * √π * ((y 0 - μ0) ^ 2 + (y 1 - μ0) ^ 2)) := by
  have hS1 : 0 < unknownVarS1 y := unknownVarS1_fin_two_pos hy
  have hsum_pos : 0 < (y 0 - μ0) ^ 2 + (y 1 - μ0) ^ 2 := by
    have hS0 := unknownVarS0_pos_of_S1_pos μ0 hS1; rwa [unknownVarS0_fin_two] at hS0
  rw [unknownVarB01N_eq (le_refl 2) μ0 hS1, unknownVarS1_fin_two, unknownVarS0_fin_two,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, show ((2 : ℕ) : ℝ) = 2 by norm_num, rpow_one,
    sqrt_div (by positivity), sqrt_mul (by positivity)]
  field_simp [hsum_pos.ne', (sqrt_pos.mpr pi_pos).ne', (by positivity : √(2 : ℝ) ≠ 0)]

/-- Minimal-sample ($n = 2, \mu_0 = 0$) specialization:
$B_{01}^N(y_0, y_1) = (y_0 - y_1)^2 / (2 \sqrt{\pi} (y_0^2 + y_1^2))$. -/
theorem unknownVarB01N_fin_two_zero_eq {y : Fin 2 → ℝ} (hy : y 0 ≠ y 1) :
    unknownVarB01N 0 y = (y 0 - y 1) ^ 2 / (2 * √π * (y 0 ^ 2 + y 1 ^ 2)) := by
  simpa using unknownVarB01N_fin_two_eq 0 hy

/-- Pointwise upper bound $B_{01}^N(y_0, y_1) \le (\sqrt{\pi})^{-1}$ for all size-two samples. -/
theorem unknownVarB01N_fin_two_le (μ0 : ℝ) (y : Fin 2 → ℝ) :
    unknownVarB01N μ0 y ≤ (√π)⁻¹ := by
  rcases eq_or_ne (y 0) (y 1) with heq | hne
  · have hm1 : unknownVarM1N y = 0 := by
      rw [unknownVarM1N_fin_two, heq, sub_self, sq, mul_zero]; norm_num
    rw [unknownVarB01N, hm1, div_zero]; positivity
  · rw [unknownVarB01N_fin_two_eq μ0 hne]
    have hsum_pos : 0 < (y 0 - μ0) ^ 2 + (y 1 - μ0) ^ 2 := by
      have hS0 := unknownVarS0_pos_of_S1_pos μ0 (unknownVarS1_fin_two_pos hne)
      rwa [unknownVarS0_fin_two] at hS0
    rw [div_le_iff₀ (by positivity)]
    calc (y 0 - y 1) ^ 2 ≤ 2 * ((y 0 - μ0) ^ 2 + (y 1 - μ0) ^ 2) := by
          nlinarith [sq_nonneg (y 0 + y 1 - 2 * μ0)]
      _ = (√π)⁻¹ * (2 * √π * ((y 0 - μ0) ^ 2 + (y 1 - μ0) ^ 2)) := by
        field_simp [(sqrt_pos.mpr pi_pos).ne']

/-- Attainment condition on non-degenerate size-two samples:
$B_{01}^N(y_0, y_1) = (\sqrt{\pi})^{-1}$ if and only if $y_0 + y_1 = 2 \mu_0$. -/
theorem unknownVarB01N_fin_two_eq_max_iff (μ0 : ℝ) {y : Fin 2 → ℝ} (hy : y 0 ≠ y 1) :
    unknownVarB01N μ0 y = (√π)⁻¹ ↔ y 0 + y 1 = 2 * μ0 := by
  rw [unknownVarB01N_fin_two_eq μ0 hy]
  have hsum_pos : 0 < (y 0 - μ0) ^ 2 + (y 1 - μ0) ^ 2 := by
    have hS0 := unknownVarS0_pos_of_S1_pos μ0 (unknownVarS1_fin_two_pos hy)
    rwa [unknownVarS0_fin_two] at hS0
  have hid : 2 * ((y 0 - μ0) ^ 2 + (y 1 - μ0) ^ 2) - (y 0 - y 1) ^ 2 =
      (y 0 + y 1 - 2 * μ0) ^ 2 := by ring
  have hrhs : (√π)⁻¹ * (2 * √π * ((y 0 - μ0) ^ 2 + (y 1 - μ0) ^ 2)) =
      2 * ((y 0 - μ0) ^ 2 + (y 1 - μ0) ^ 2) := by field_simp [(sqrt_pos.mpr pi_pos).ne']
  rw [div_eq_iff (by positivity), hrhs, ← sub_eq_zero, ← neg_eq_zero, neg_sub, hid,
    sq_eq_zero_iff, sub_eq_zero]

/-- At $\mu_0 = 0$, the upper bound $(\sqrt{\pi})^{-1}$ is attained iff $y_0 + y_1 = 0$. -/
theorem unknownVarB01N_fin_two_zero_eq_max_iff {y : Fin 2 → ℝ} (hy : y 0 ≠ y 1) :
    unknownVarB01N 0 y = (√π)⁻¹ ↔ y 0 + y 1 = 0 := by
  simpa using unknownVarB01N_fin_two_eq_max_iff 0 hy

/-- Global supremum $\sup_{y^* \in \mathbb{R}^2} B_{01}^N(y^*) = (\sqrt{\pi})^{-1}$. -/
theorem iSup_unknownVarB01N_fin_two (μ0 : ℝ) :
    (⨆ yStar : Fin 2 → ℝ, unknownVarB01N μ0 yStar) = (√π)⁻¹ := by
  let y0 : Fin 2 → ℝ := ![μ0 + 1, μ0 - 1]
  have hy0 : y0 0 ≠ y0 1 := by simp [y0]; linarith
  have hmax : unknownVarB01N μ0 y0 = (√π)⁻¹ :=
    (unknownVarB01N_fin_two_eq_max_iff μ0 hy0).mpr (by simp [y0]; ring)
  apply le_antisymm (ciSup_le (unknownVarB01N_fin_two_le μ0))
  rw [← hmax]
  exact le_ciSup ⟨(√π)⁻¹, by rintro _ ⟨y, rfl⟩; exact unknownVarB01N_fin_two_le μ0 y⟩ y0

/-- Constrained supremum over non-degenerate minimal training samples $y_0^* \neq y_1^*$:
$\sup_{y_0^* \neq y_1^*} B_{01}^N(y^*) = (\sqrt{\pi})^{-1}$. -/
theorem sSup_unknownVarB01N_fin_two (μ0 : ℝ) :
    sSup ((fun yStar : Fin 2 → ℝ ↦ unknownVarB01N μ0 yStar) ''
      {yStar : Fin 2 → ℝ | yStar 0 ≠ yStar 1}) = (√π)⁻¹ := by
  let y0 : Fin 2 → ℝ := ![μ0 + 1, μ0 - 1]
  have hy0 : y0 ∈ {yStar : Fin 2 → ℝ | yStar 0 ≠ yStar 1} := by simp [y0]; linarith
  refine csSup_image_eq_of_attained hy0 ?_ (fun y _ ↦ unknownVarB01N_fin_two_le μ0 y)
  exact (unknownVarB01N_fin_two_eq_max_iff μ0 hy0).mpr (by simp [y0]; ring)

/-- Theoretical upper bound $UB_T(y) = B_{10}^N(y) \cdot \sup_{y^*} B_{01}^N(y^*)$ on $B_{10}$. -/
def unknownVarUBT {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  unknownVarB10N μ0 y * ⨆ yStar : Fin 2 → ℝ, unknownVarB01N μ0 yStar

theorem unknownVarUBT_def {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) : unknownVarUBT μ0 y =
    unknownVarB10N μ0 y * ⨆ yStar : Fin 2 → ℝ, unknownVarB01N μ0 yStar := rfl

/-- Theoretical lower bound $LB_T(y) = (UB_T(y))^{-1}$ on $B_{01}$. -/
def unknownVarLBT {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) : ℝ := (unknownVarUBT μ0 y)⁻¹

theorem unknownVarLBT_def {n : ℕ} (μ0 : ℝ) (y : Fin n → ℝ) :
    unknownVarLBT μ0 y = (unknownVarUBT μ0 y)⁻¹ := rfl

/-- Closed form of $UB_T(y) = \sqrt{2 / n} (S_0^2 / S_1^2)^{n/2}$ for $n \ge 2$ and $S_1^2 > 0$. -/
theorem unknownVarUBT_eq {n : ℕ} (hn : 2 ≤ n) (μ0 : ℝ) {y : Fin n → ℝ}
    (hS1 : 0 < unknownVarS1 y) : unknownVarUBT μ0 y =
      √(2 / (n : ℝ)) * (unknownVarS0 μ0 y / unknownVarS1 y) ^ ((n : ℝ) / 2) := by
  rw [unknownVarUBT, iSup_unknownVarB01N_fin_two, unknownVarB10N_eq hn μ0 hS1]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hsqrt : √(2 * π / (n : ℝ)) * (√π)⁻¹ = √(2 / (n : ℝ)) := by
    calc √(2 * π / (n : ℝ)) * (√π)⁻¹ = (√2 * √π / √(n : ℝ)) * (√π)⁻¹ := by
          rw [sqrt_div (by positivity), sqrt_mul zero_le_two]
      _ = √2 / √(n : ℝ) := by field_simp [hpi]
      _ = √(2 / (n : ℝ)) := (sqrt_div zero_le_two _).symm
  rw [mul_assoc, mul_comm ((unknownVarS0 μ0 y / unknownVarS1 y) ^ ((n : ℝ) / 2)), ← mul_assoc,
    hsqrt]

/-- Closed form of $LB_T(y) = \sqrt{n / 2} (S_1^2 / S_0^2)^{n/2}$ for $n \ge 2$ and $S_1^2 > 0$. -/
theorem unknownVarLBT_eq {n : ℕ} (hn : 2 ≤ n) (μ0 : ℝ) {y : Fin n → ℝ}
    (hS1 : 0 < unknownVarS1 y) : unknownVarLBT μ0 y =
      √((n : ℝ) / 2) * (unknownVarS1 y / unknownVarS0 μ0 y) ^ ((n : ℝ) / 2) := by
  have hS0 : 0 < unknownVarS0 μ0 y := unknownVarS0_pos_of_S1_pos μ0 hS1
  rw [unknownVarLBT, unknownVarUBT_eq hn μ0 hS1, mul_inv, ← sqrt_inv, inv_div,
    ← inv_rpow (div_nonneg hS0.le hS1.le), inv_div]

/-- $LB_T(y)$ lower-bounds every minimal-training-sample Bayes factor
$B_{01}^N(y) \cdot B_{10}^N(y^*)$ over $y_0^* \neq y_1^*$. -/
theorem unknownVarLBT_le_ibf_term {n : ℕ} (hn : 2 ≤ n) (μ0 : ℝ) {y : Fin n → ℝ}
    (hS1 : 0 < unknownVarS1 y) {yStar : Fin 2 → ℝ} (hyStar : yStar 0 ≠ yStar 1) :
    unknownVarLBT μ0 y ≤ unknownVarB01N μ0 y * unknownVarB10N μ0 yStar := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hS0 := unknownVarS0_pos_of_S1_pos μ0 hS1
  have hB10_pos : 0 < unknownVarB10N μ0 y := by rw [unknownVarB10N_eq hn μ0 hS1]; positivity
  have hB01s_pos : 0 < unknownVarB01N μ0 yStar := by
    rw [unknownVarB01N_fin_two_eq μ0 hyStar]
    have hS0s := unknownVarS0_pos_of_S1_pos μ0 (unknownVarS1_fin_two_pos hyStar)
    rw [unknownVarS0_fin_two] at hS0s
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hyStar)) (mul_pos (by positivity) hS0s)
  have hrecip : unknownVarB01N μ0 y * unknownVarB10N μ0 yStar =
      (unknownVarB10N μ0 y * unknownVarB01N μ0 yStar)⁻¹ := by
    rw [unknownVarB01N, unknownVarB10N, unknownVarB01N, unknownVarB10N]; field_simp
  rw [unknownVarLBT, unknownVarUBT, hrecip, iSup_unknownVarB01N_fin_two]
  exact inv_anti₀ (mul_pos hB10_pos hB01s_pos)
    (mul_le_mul_of_nonneg_left (unknownVarB01N_fin_two_le μ0 yStar) hB10_pos.le)

/-! ### Least Favorable Priors, Marginals, Expanded Sample, and Discrepancy Analysis -/

/-- Extreme centered minimal training sample $y^* = (\mu_0 + D / 2, \mu_0 - D / 2)$ attaining
$\sup B_{01}^N$. -/
def unknownVarCenteredTrainingSample (μ0 D : ℝ) : Fin 2 → ℝ := ![μ0 + D / 2, μ0 - D / 2]

theorem unknownVarCenteredTrainingSample_def (μ0 D : ℝ) :
    unknownVarCenteredTrainingSample μ0 D = ![μ0 + D / 2, μ0 - D / 2] := rfl

@[simp, grind =] theorem unknownVarCenteredTrainingSample_zero (μ0 D : ℝ) :
    unknownVarCenteredTrainingSample μ0 D 0 = μ0 + D / 2 := by
  simp [unknownVarCenteredTrainingSample]

@[simp, grind =] theorem unknownVarCenteredTrainingSample_one (μ0 D : ℝ) :
    unknownVarCenteredTrainingSample μ0 D 1 = μ0 - D / 2 := by
  simp [unknownVarCenteredTrainingSample]

theorem unknownVarCenteredTrainingSample_mean (μ0 D : ℝ) :
    unknownVarSampleMean (unknownVarCenteredTrainingSample μ0 D) = μ0 := by
  rw [unknownVarSampleMean_fin_two]; simp

theorem unknownVarCenteredTrainingSample_S0 (μ0 D : ℝ) :
    unknownVarS0 μ0 (unknownVarCenteredTrainingSample μ0 D) = D ^ 2 / 2 := by
  rw [unknownVarS0_fin_two]; simp; ring

theorem unknownVarCenteredTrainingSample_S1 (μ0 D : ℝ) :
    unknownVarS1 (unknownVarCenteredTrainingSample μ0 D) = D ^ 2 / 2 := by
  rw [unknownVarS1_fin_two]; simp

/-- Null marginal density on the centered minimal training sample:
$m_0^N(y^*) = (\pi D^2)^{-1}$ for $D \neq 0$. -/
theorem unknownVarM0N_centeredTrainingSample (μ0 : ℝ) {D : ℝ} (hD : D ≠ 0) :
    unknownVarM0N μ0 (unknownVarCenteredTrainingSample μ0 D) = (π * D ^ 2)⁻¹ := by
  have hS0 : 0 < unknownVarS0 μ0 (unknownVarCenteredTrainingSample μ0 D) := by
    rw [unknownVarCenteredTrainingSample_S0]; positivity
  rw [unknownVarM0N_eq (by omega) μ0 hS0, unknownVarCenteredTrainingSample_S0,
    show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
    rpow_neg_one, rpow_neg_one, Gamma_one, mul_one]; field_simp [pi_ne_zero, hD]

/-- Alternative marginal density on the centered minimal training sample:
$m_1^N(y^*) = (\sqrt{\pi}\, D^2)^{-1}$. -/
theorem unknownVarM1N_centeredTrainingSample (μ0 D : ℝ) :
    unknownVarM1N (unknownVarCenteredTrainingSample μ0 D) = (√π * D ^ 2)⁻¹ := by
  rw [unknownVarM1N_fin_two]; simp

/-- The centered training sample achieves the extremal correction factor $(\sqrt{\pi})^{-1}$. -/
theorem unknownVarB01N_centeredTrainingSample (μ0 : ℝ) {D : ℝ} (hD : D ≠ 0) :
    unknownVarB01N μ0 (unknownVarCenteredTrainingSample μ0 D) = (√π)⁻¹ := by
  have hy : unknownVarCenteredTrainingSample μ0 D 0 ≠ unknownVarCenteredTrainingSample μ0 D 1 := by
    rw [unknownVarCenteredTrainingSample_zero, unknownVarCenteredTrainingSample_one]
    exact fun h ↦ hD (by linarith)
  exact (unknownVarB01N_fin_two_eq_max_iff μ0 hy).mpr (by
    rw [unknownVarCenteredTrainingSample_zero, unknownVarCenteredTrainingSample_one]; ring)

/-- Least Favorable intrinsic prior under $H_0$:
$\pi_0^{\mathrm{LF}}(\sigma) = \frac{D^2}{2} \sigma^{-3} \exp(-D^2 / (4\sigma^2))$ on
$(0, \infty)$ (and $0$ for $\sigma \le 0$). -/
def unknownVarPrior0LF (D σ : ℝ) : ℝ :=
  if 0 < σ then (D ^ 2 / 2) * σ ^ (-3 : ℝ) * exp (-D ^ 2 / (4 * σ ^ 2)) else 0

theorem unknownVarPrior0LF_def (D σ : ℝ) : unknownVarPrior0LF D σ =
    if 0 < σ then (D ^ 2 / 2) * σ ^ (-3 : ℝ) * exp (-D ^ 2 / (4 * σ ^ 2)) else 0 := rfl

theorem unknownVarPrior0LF_of_pos {σ : ℝ} (hσ : 0 < σ) (D : ℝ) :
    unknownVarPrior0LF D σ = (D ^ 2 / 2) * σ ^ (-3 : ℝ) * exp (-D ^ 2 / (4 * σ ^ 2)) := by
  rw [unknownVarPrior0LF, ite_eq_left hσ]

theorem unknownVarPrior0LF_nonneg (D σ : ℝ) : 0 ≤ unknownVarPrior0LF D σ := by
  rw [unknownVarPrior0LF]; split_ifs with hσ <;> positivity

/-- Posterior origin of $\pi_0^{\mathrm{LF}}(\sigma)$ given the centered training sample $y^*$
under $\pi_0^N(\sigma) = \sigma^{-1}$. -/
theorem unknownVarPrior0LF_eq_posterior (μ0 : ℝ) {D σ : ℝ} (hD : D ≠ 0) (hσ : 0 < σ) :
    unknownVarLik 2 μ0 σ (unknownVarCenteredTrainingSample μ0 D) * σ⁻¹ /
        unknownVarM0N μ0 (unknownVarCenteredTrainingSample μ0 D) = unknownVarPrior0LF D σ := by
  rw [unknownVarM0N_centeredTrainingSample μ0 hD, unknownVarPrior0LF_of_pos hσ,
    unknownVarLik, ← unknownVarS0_def, unknownVarCenteredTrainingSample_S0,
    show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, rpow_neg_one,
    show -(D ^ 2 / 2) / (2 * σ ^ 2) = -D ^ 2 / (4 * σ ^ 2) by ring]
  have hpow : σ ^ (-((2 : ℕ) : ℝ)) * σ⁻¹ = σ ^ (-3 : ℝ) := by
    rw [← rpow_neg_one σ, ← rpow_add hσ]; congr 1; norm_num
  calc (2 * π)⁻¹ * σ ^ (-((2 : ℕ) : ℝ)) * exp (-D ^ 2 / (4 * σ ^ 2)) * σ⁻¹ / (π * D ^ 2)⁻¹
      = ((π * D ^ 2) / (2 * π)) * (σ ^ (-((2 : ℕ) : ℝ)) * σ⁻¹) * exp (-D ^ 2 / (4 * σ ^ 2)) := by
        field_simp [pi_ne_zero, hD]
    _ = _ := by rw [hpow]; field_simp [pi_ne_zero]

/-- Under the variance transformation $\tau = \sigma^2$, $\pi_0^{\mathrm{LF}}(\sigma)$ agrees
with `TauCeti.Probability.inverseGammaPDFReal 1 (D ^ 2 / 4) (σ ^ 2) * (2 * σ)`. -/
theorem unknownVarPrior0LF_eq_inverseGammaPDFReal {D σ : ℝ} (hD : D ≠ 0) (hσ : 0 < σ) :
    unknownVarPrior0LF D σ =
      TauCeti.Probability.inverseGammaPDFReal 1 (D ^ 2 / 4) (σ ^ 2) * (2 * σ) := by
  rw [unknownVarPrior0LF_of_pos hσ,
    TauCeti.Probability.inverseGammaPDFReal_of_pos zero_lt_one (by positivity) (by positivity),
    rpow_one, Gamma_one, div_one, show -(D ^ 2 / 4) / σ ^ 2 = -D ^ 2 / (4 * σ ^ 2) by ring]
  have hpow : (σ ^ 2) ^ ((-1 : ℝ) - 1) * σ = σ ^ (-3 : ℝ) := by
    rw [show (-1 : ℝ) - 1 = -2 by norm_num, ← rpow_natCast σ 2, ← rpow_mul hσ.le]
    nth_rw 2 [← rpow_one σ]; rw [← rpow_add hσ]; congr 1; norm_num
  calc D ^ 2 / 2 * σ ^ (-3 : ℝ) * exp (-D ^ 2 / (4 * σ ^ 2))
      = D ^ 2 / 2 * ((σ ^ 2) ^ ((-1 : ℝ) - 1) * σ) * exp (-D ^ 2 / (4 * σ ^ 2)) := by rw [hpow]
    _ = _ := by ring

/-- Proper normalization of $\pi_0^{\mathrm{LF}}$: $\int_0^\infty \pi_0^{\mathrm{LF}}(\sigma)\,
d\sigma = 1$ for $D \neq 0$. -/
theorem integral_unknownVarPrior0LF_eq_one {D : ℝ} (hD : D ≠ 0) :
    (∫ σ in Ioi 0, unknownVarPrior0LF D σ) = 1 := by
  have hcongr : ∀ σ ∈ Ioi (0 : ℝ), unknownVarPrior0LF D σ =
      (D ^ 2 / 2) * (σ ^ (-2 * (1 : ℝ) - 1) * exp (-(D ^ 2 / 4) / σ ^ 2)) := by
    intro σ (hσ : 0 < σ)
    rw [unknownVarPrior0LF_of_pos hσ, show (-2 * (1 : ℝ) - 1) = -3 by norm_num,
      show -(D ^ 2 / 4) / σ ^ 2 = -D ^ 2 / (4 * σ ^ 2) by ring, mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_rpow_neg_two_mul_sub_one_exp_neg_div_Ioi zero_lt_one (by positivity),
    rpow_one, Gamma_one, mul_one]; field_simp [hD]; norm_num

/-- Least Favorable null marginal $m_0^{\mathrm{LF}}(y) = \int_0^\infty f(y \mid \mu_0, \sigma)
\pi_0^{\mathrm{LF}}(\sigma)\, d\sigma$. -/
def unknownVarM0LF {n : ℕ} (μ0 D : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ σ in Ioi 0, unknownVarLik n μ0 σ y * unknownVarPrior0LF D σ

theorem unknownVarM0LF_def {n : ℕ} (μ0 D : ℝ) (y : Fin n → ℝ) :
    unknownVarM0LF μ0 D y = ∫ σ in Ioi 0, unknownVarLik n μ0 σ y * unknownVarPrior0LF D σ := rfl

/-- Exact closed form of $m_0^{\mathrm{LF}}(y)$ for $D \neq 0$:
$m_0^{\mathrm{LF}}(y) = \frac{D^2}{4} (2\pi)^{-n/2} \Gamma((n+2)/2)
(S_0^2 / 2 + D^2 / 4)^{-(n+2)/2}$. -/
theorem unknownVarM0LF_eq (n : ℕ) (μ0 : ℝ) {D : ℝ} (hD : D ≠ 0) (y : Fin n → ℝ) :
    unknownVarM0LF μ0 D y = (D ^ 2 / 4) * (2 * π) ^ (-(n : ℝ) / 2) * Gamma (((n : ℝ) + 2) / 2) *
      (unknownVarS0 μ0 y / 2 + D ^ 2 / 4) ^ (-((n : ℝ) + 2) / 2) := by
  have hS0 : 0 ≤ unknownVarS0 μ0 y := unknownVarS0_nonneg μ0 y
  have hr : 0 < unknownVarS0 μ0 y / 2 + D ^ 2 / 4 := by positivity
  have hcongr : ∀ σ ∈ Ioi (0 : ℝ), unknownVarLik n μ0 σ y * unknownVarPrior0LF D σ =
      ((D ^ 2 / 2) * (2 * π) ^ (-(n : ℝ) / 2)) * (σ ^ (-2 * (((n : ℝ) + 2) / 2) - 1) *
        exp (-(unknownVarS0 μ0 y / 2 + D ^ 2 / 4) / σ ^ 2)) := by
    intro σ (hσ : 0 < σ)
    rw [unknownVarLik, ← unknownVarS0_def, unknownVarPrior0LF_of_pos hσ]
    have hpow : σ ^ (-(n : ℝ)) * σ ^ (-3 : ℝ) = σ ^ (-2 * (((n : ℝ) + 2) / 2) - 1) := by
      rw [← rpow_add hσ]; congr 1; ring
    have hexp : exp (-unknownVarS0 μ0 y / (2 * σ ^ 2)) * exp (-D ^ 2 / (4 * σ ^ 2)) =
        exp (-(unknownVarS0 μ0 y / 2 + D ^ 2 / 4) / σ ^ 2) := by rw [← exp_add]; congr 1; ring
    rw [← hpow, ← hexp]; ring
  rw [unknownVarM0LF, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_rpow_neg_two_mul_sub_one_exp_neg_div_Ioi (by positivity) hr,
    one_div (unknownVarS0 μ0 y / 2 + D ^ 2 / 4), inv_rpow hr.le, ← rpow_neg hr.le,
    show -(((n : ℝ) + 2) / 2) = -((n : ℝ) + 2) / 2 by ring]; ring

/-- True Least Favorable intrinsic prior under $H_1$ generated by $\pi_1^N(\mu, \sigma) =
\sigma^{-2}$: $\pi_1^{\mathrm{LF}}(\mu, \sigma) = \frac{D^2}{2\sqrt{\pi}} \sigma^{-4}
\exp(-D^2/(4\sigma^2) - (\mu - \mu_0)^2/\sigma^2)$ for $\sigma > 0$. -/
def unknownVarPrior1LF (μ0 D μ σ : ℝ) : ℝ := if 0 < σ then
    (D ^ 2 / (2 * √π)) * σ ^ (-4 : ℝ) * exp (-D ^ 2 / (4 * σ ^ 2) - (μ - μ0) ^ 2 / σ ^ 2) else 0

theorem unknownVarPrior1LF_def (μ0 D μ σ : ℝ) : unknownVarPrior1LF μ0 D μ σ = if 0 < σ then
    (D ^ 2 / (2 * √π)) * σ ^ (-4 : ℝ) *
      exp (-D ^ 2 / (4 * σ ^ 2) - (μ - μ0) ^ 2 / σ ^ 2) else 0 := rfl

theorem unknownVarPrior1LF_of_pos {σ : ℝ} (hσ : 0 < σ) (μ0 D μ : ℝ) :
    unknownVarPrior1LF μ0 D μ σ = (D ^ 2 / (2 * √π)) * σ ^ (-4 : ℝ) *
      exp (-D ^ 2 / (4 * σ ^ 2) - (μ - μ0) ^ 2 / σ ^ 2) := by
  rw [unknownVarPrior1LF, ite_eq_left hσ]

theorem unknownVarPrior1LF_nonneg (μ0 D μ σ : ℝ) : 0 ≤ unknownVarPrior1LF μ0 D μ σ := by
  rw [unknownVarPrior1LF]; split_ifs with hσ <;> positivity

/-- Posterior origin of $\pi_1^{\mathrm{LF}}(\mu, \sigma)$ given the centered training sample $y^*$
under the modified Jeffreys prior $\pi_1^N(\mu, \sigma) = \sigma^{-2}$. -/
theorem unknownVarPrior1LF_eq_posterior (μ0 : ℝ) {D : ℝ} (hD : D ≠ 0) (μ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) : unknownVarLik 2 μ σ (unknownVarCenteredTrainingSample μ0 D) * σ ^ (-2 : ℝ) /
      unknownVarM1N (unknownVarCenteredTrainingSample μ0 D) = unknownVarPrior1LF μ0 D μ σ := by
  rw [unknownVarM1N_centeredTrainingSample μ0 D, unknownVarPrior1LF_of_pos hσ,
    unknownVarLik, ← unknownVarS0_def, unknownVarS0_eq_S1_add μ,
    unknownVarCenteredTrainingSample_S1, unknownVarCenteredTrainingSample_mean,
    show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, rpow_neg_one,
    show -(D ^ 2 / 2 + ((2 : ℕ) : ℝ) * (μ0 - μ) ^ 2) / (2 * σ ^ 2) =
      -D ^ 2 / (4 * σ ^ 2) - (μ - μ0) ^ 2 / σ ^ 2 by norm_num; ring]
  have hpow : σ ^ (-((2 : ℕ) : ℝ)) * σ ^ (-2 : ℝ) = σ ^ (-4 : ℝ) := by
    rw [← rpow_add hσ]; congr 1; norm_num
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hsq : √π * √π = π := mul_self_sqrt pi_pos.le
  have hpref : (2 * π)⁻¹ / (√π * D ^ 2)⁻¹ = D ^ 2 / (2 * √π) := by
    rw [inv_div_inv, div_eq_div_iff (mul_ne_zero two_ne_zero pi_ne_zero)
      (mul_ne_zero two_ne_zero hpi)]
    calc (√π * D ^ 2) * (2 * √π) = 2 * (√π * √π) * D ^ 2 := by ring
      _ = D ^ 2 * (2 * π) := by rw [hsq]; ring
  have hne : (√π * D ^ 2)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hpi (pow_ne_zero 2 hD))
  calc (2 * π)⁻¹ * σ ^ (-((2 : ℕ) : ℝ)) * exp (-D ^ 2 / (4 * σ ^ 2) - (μ - μ0) ^ 2 / σ ^ 2) *
        σ ^ (-2 : ℝ) / (√π * D ^ 2)⁻¹
      = ((2 * π)⁻¹ / (√π * D ^ 2)⁻¹) * (σ ^ (-((2 : ℕ) : ℝ)) * σ ^ (-2 : ℝ)) *
          exp (-D ^ 2 / (4 * σ ^ 2) - (μ - μ0) ^ 2 / σ ^ 2) := by field_simp [hne]
    _ = _ := by rw [hpref, hpow]

/-- Integrating $\mu \in \mathbb{R}$ out of $\pi_1^{\mathrm{LF}}(\mu, \sigma)$ yields
$\pi_0^{\mathrm{LF}}(\sigma)$ for every $\sigma > 0$. -/
theorem integral_unknownVarPrior1LF_mu_eq (μ0 D : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ μ : ℝ, unknownVarPrior1LF μ0 D μ σ) = unknownVarPrior0LF D σ := by
  have hfun : (fun μ : ℝ ↦ unknownVarPrior1LF μ0 D μ σ) = fun μ ↦
      ((D ^ 2 / (2 * √π)) * σ ^ (-4 : ℝ) * exp (-D ^ 2 / (4 * σ ^ 2))) *
        exp (-(1 / σ ^ 2) * (μ - μ0) ^ 2) := by
    ext μ; rw [unknownVarPrior1LF_of_pos hσ, show -D ^ 2 / (4 * σ ^ 2) - (μ - μ0) ^ 2 / σ ^ 2 =
      -D ^ 2 / (4 * σ ^ 2) + -(1 / σ ^ 2) * (μ - μ0) ^ 2 by ring, exp_add]; ring
  have hsqrt : √(π / (1 / σ ^ 2)) = √π * σ := by
    rw [show π / (1 / σ ^ 2) = π * σ ^ 2 by field_simp [hσ.ne'], sqrt_mul pi_pos.le,
      sqrt_sq hσ.le]
  have hpow : σ ^ (-4 : ℝ) * σ = σ ^ (-3 : ℝ) := by
    nth_rw 2 [← rpow_one σ]; rw [← rpow_add hσ]; congr 1; norm_num
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  rw [hfun, integral_const_mul_exp_neg_mul_sq_sub, unknownVarPrior0LF_of_pos hσ, hsqrt]
  calc D ^ 2 / (2 * √π) * σ ^ (-4 : ℝ) * exp (-D ^ 2 / (4 * σ ^ 2)) * (√π * σ)
      = (D ^ 2 / 2 * (√π / √π)) * (σ ^ (-4 : ℝ) * σ) * exp (-D ^ 2 / (4 * σ ^ 2)) := by
        field_simp [hpi]
    _ = _ := by rw [div_self hpi, mul_one, hpow]

/-- Iterated proper normalization: $\int_0^\infty \int_{\mathbb{R}} \pi_1^{\mathrm{LF}}(\mu, \sigma)
\, d\mu \, d\sigma = 1$ for $D \neq 0$. -/
theorem integral_unknownVarPrior1LF_eq_one (μ0 : ℝ) {D : ℝ} (hD : D ≠ 0) :
    (∫ σ in Ioi 0, ∫ μ : ℝ, unknownVarPrior1LF μ0 D μ σ) = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun _ (hσ : 0 < _) ↦ integral_unknownVarPrior1LF_mu_eq μ0 D hσ),
    integral_unknownVarPrior0LF_eq_one hD]

/-- Joint $2$-dimensional integrability of $\pi_1^{\mathrm{LF}}(\mu, \sigma)$ over
$\mathbb{R} \times (0, \infty)$ for $D \neq 0$. -/
theorem integrableOn_unknownVarPrior1LF_prod (μ0 : ℝ) {D : ℝ} (hD : D ≠ 0) :
    IntegrableOn (Function.uncurry (unknownVarPrior1LF μ0 D)) (univ ×ˢ Ioi 0) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict univ (Ioi (0 : ℝ)),
    Measure.restrict_univ]
  have hmeas : Measurable (Function.uncurry (unknownVarPrior1LF μ0 D)) := by
    unfold Function.uncurry unknownVarPrior1LF
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop)
      measurable_const
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun σ ↦ ?_, ?_⟩
  · dsimp only [Function.uncurry]; by_cases hσ : 0 < σ
    · have heq : (fun μ : ℝ ↦ unknownVarPrior1LF μ0 D μ σ) = fun μ ↦
          ((D ^ 2 / (2 * √π)) * σ ^ (-4 : ℝ) * exp (-D ^ 2 / (4 * σ ^ 2))) *
            exp (-(1 / σ ^ 2) * (μ - μ0) ^ 2) := by
        ext μ; rw [unknownVarPrior1LF_of_pos hσ, show -D ^ 2 / (4 * σ ^ 2) - (μ - μ0) ^ 2 / σ ^ 2 =
          -D ^ 2 / (4 * σ ^ 2) + -(1 / σ ^ 2) * (μ - μ0) ^ 2 by ring, exp_add]; ring
      rw [heq]
      exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2)).comp_sub_right
        μ0).const_mul _
    · have heq : (fun μ : ℝ ↦ unknownVarPrior1LF μ0 D μ σ) = 0 := by
        ext μ; simp [unknownVarPrior1LF, hσ]
      rw [heq]; exact integrable_zero _ _ _
  · have hnorm : IntegrableOn (fun σ : ℝ ↦ ∫ μ : ℝ, ‖unknownVarPrior1LF μ0 D μ σ‖) (Ioi 0) ↔
        IntegrableOn (unknownVarPrior0LF D) (Ioi 0) := by
      refine integrableOn_congr_fun (fun σ (hσ : 0 < σ) ↦ ?_) measurableSet_Ioi
      simp_rw [Real.norm_of_nonneg (unknownVarPrior1LF_nonneg μ0 D _ σ)]
      exact integral_unknownVarPrior1LF_mu_eq μ0 D hσ
    change IntegrableOn (fun σ : ℝ ↦ ∫ μ : ℝ, ‖unknownVarPrior1LF μ0 D μ σ‖) (Ioi 0)
    rw [hnorm]
    have hdom : IntegrableOn (fun σ : ℝ ↦
        (D ^ 2 / 2) * (σ ^ (-2 * (1 : ℝ) - 1) * exp (-(D ^ 2 / 4) / σ ^ 2))) (Ioi 0) :=
      (integrableOn_rpow_neg_two_mul_sub_one_exp_neg_div_Ioi zero_lt_one
        (by positivity : 0 < D ^ 2 / 4)).const_mul (D ^ 2 / 2)
    refine hdom.congr_fun (fun σ (hσ : 0 < σ) ↦ ?_) measurableSet_Ioi
    dsimp only; rw [unknownVarPrior0LF_of_pos hσ, show (-2 * (1 : ℝ) - 1) = -3 by norm_num,
      show -(D ^ 2 / 4) / σ ^ 2 = -D ^ 2 / (4 * σ ^ 2) by ring]; ring

/-- Joint $2$-dimensional proper normalization:
$\int_{\mathbb{R} \times (0, \infty)} \pi_1^{\mathrm{LF}}(\mu, \sigma) \, d(\mu, \sigma) = 1$
for $D \neq 0$. -/
theorem integral_unknownVarPrior1LF_prod_eq_one (μ0 : ℝ) {D : ℝ} (hD : D ≠ 0) :
    (∫ p : ℝ × ℝ in univ ×ˢ Ioi 0, unknownVarPrior1LF μ0 D p.1 p.2) = 1 := by
  have hint := integrableOn_unknownVarPrior1LF_prod μ0 hD
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict univ (Ioi (0 : ℝ)),
    Measure.restrict_univ] at hint
  change (∫ p : ℝ × ℝ in univ ×ˢ Ioi 0, Function.uncurry (unknownVarPrior1LF μ0 D) p) = 1
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict univ (Ioi (0 : ℝ)), Measure.restrict_univ,
    integral_prod_symm _ hint]; exact integral_unknownVarPrior1LF_eq_one μ0 hD

private lemma complete_sq_unknownVarLF (n : ℕ) (μ ybar μ0 : ℝ) :
    (n : ℝ) * (ybar - μ) ^ 2 + 2 * (μ - μ0) ^ 2 = ((n : ℝ) + 2) *
      (μ - ((n : ℝ) * ybar + 2 * μ0) / ((n : ℝ) + 2)) ^ 2 +
      2 * (n : ℝ) / ((n : ℝ) + 2) * (ybar - μ0) ^ 2 := by
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hn2]; ring

/-- Shared 2D Gaussian-and-power integral evaluating both the true and printed $m_1^{\mathrm{LF}}$
marginals against priors $c\, \sigma^{-k} \exp(-r/\sigma^2 - (\mu-\mu_0)^2/\sigma^2)$ on
$\sigma > 0$. -/
private lemma integral_unknownVarLik_mul_centeredPrior (n : ℕ) (μ0 : ℝ) (y : Fin n → ℝ)
    {c k r : ℝ} (hk : 2 < (n : ℝ) + k) (hr : 0 < r) :
    (∫ σ in Ioi (0 : ℝ), ∫ μ : ℝ, unknownVarLik n μ σ y *
        (if 0 < σ then c * σ ^ (-k) * exp (-r / σ ^ 2 - (μ - μ0) ^ 2 / σ ^ 2) else 0)) =
      c * √π * √(2 / ((n : ℝ) + 2)) * (2 * π) ^ (-(n : ℝ) / 2) * (1 / 2 : ℝ) *
        Gamma (((n : ℝ) + k - 2) / 2) * ((unknownVarS1 y + 2 * (n : ℝ) / ((n : ℝ) + 2) *
          (unknownVarSampleMean y - μ0) ^ 2) / 2 + r) ^ (-((n : ℝ) + k - 2) / 2) := by
  set ybar := unknownVarSampleMean y
  set Q1 : ℝ := unknownVarS1 y + 2 * (n : ℝ) / ((n : ℝ) + 2) * (ybar - μ0) ^ 2
  set mHat : ℝ := ((n : ℝ) * ybar + 2 * μ0) / ((n : ℝ) + 2)
  have hn2_pos : 0 < (n : ℝ) + 2 := by positivity
  have hQ1 : 0 ≤ Q1 := by have := unknownVarS1_nonneg y; positivity
  have ha : 0 < ((n : ℝ) + k - 2) / 2 := by linarith
  have hQr : 0 < Q1 / 2 + r := by positivity
  have hcongr : ∀ σ ∈ Ioi (0 : ℝ), (∫ μ : ℝ, unknownVarLik n μ σ y *
      (if 0 < σ then c * σ ^ (-k) * exp (-r / σ ^ 2 - (μ - μ0) ^ 2 / σ ^ 2) else 0)) =
      (c * √π * √(2 / ((n : ℝ) + 2)) * (2 * π) ^ (-(n : ℝ) / 2)) *
        (σ ^ (-2 * (((n : ℝ) + k - 2) / 2) - 1) * exp (-(Q1 / 2 + r) / σ ^ 2)) := by
    intro σ (hσ : 0 < σ)
    have hinner : (fun μ : ℝ ↦ unknownVarLik n μ σ y *
        (if 0 < σ then c * σ ^ (-k) * exp (-r / σ ^ 2 - (μ - μ0) ^ 2 / σ ^ 2) else 0)) =
        fun μ ↦ ((2 * π) ^ (-(n : ℝ) / 2) * σ ^ (-(n : ℝ)) * c * σ ^ (-k) *
          exp (-(Q1 / 2 + r) / σ ^ 2)) * exp (-(((n : ℝ) + 2) / (2 * σ ^ 2)) * (μ - mHat) ^ 2) := by
      ext μ; rw [unknownVarLik, ← unknownVarS0_def, unknownVarS0_eq_S1_add μ y, ite_eq_left hσ]
      have hcomb : -(unknownVarS1 y + (n : ℝ) * (ybar - μ) ^ 2) / (2 * σ ^ 2) +
            (-r / σ ^ 2 - (μ - μ0) ^ 2 / σ ^ 2) =
          -(Q1 / 2 + r) / σ ^ 2 + -(((n : ℝ) + 2) / (2 * σ ^ 2)) * (μ - mHat) ^ 2 := by
        have hcs := complete_sq_unknownVarLF n μ ybar μ0
        simp only [Q1, mHat, ybar] at hcs ⊢; field_simp [hσ.ne']; linarith
      calc (2 * π) ^ (-(n : ℝ) / 2) * σ ^ (-(n : ℝ)) *
            exp (-(unknownVarS1 y + (n : ℝ) * (ybar - μ) ^ 2) / (2 * σ ^ 2)) *
            (c * σ ^ (-k) * exp (-r / σ ^ 2 - (μ - μ0) ^ 2 / σ ^ 2))
          = ((2 * π) ^ (-(n : ℝ) / 2) * σ ^ (-(n : ℝ)) * c * σ ^ (-k)) *
              (exp (-(unknownVarS1 y + (n : ℝ) * (ybar - μ) ^ 2) / (2 * σ ^ 2)) *
                exp (-r / σ ^ 2 - (μ - μ0) ^ 2 / σ ^ 2)) := by ring
        _ = _ := by rw [← exp_add, hcomb, exp_add]; ring
    have hsqrt : √(π / (((n : ℝ) + 2) / (2 * σ ^ 2))) = √π * √(2 / ((n : ℝ) + 2)) * σ := by
      rw [show π / (((n : ℝ) + 2) / (2 * σ ^ 2)) = π * (2 / ((n : ℝ) + 2)) * σ ^ 2 by
          field_simp [hn2_pos.ne', hσ.ne'], sqrt_mul (by positivity), sqrt_mul pi_pos.le,
        sqrt_sq hσ.le]
    have hpow : σ ^ (-(n : ℝ)) * σ ^ (-k) * σ = σ ^ (-2 * (((n : ℝ) + k - 2) / 2) - 1) := by
      nth_rw 3 [← rpow_one σ]; rw [← rpow_add hσ, ← rpow_add hσ]; congr 1; ring
    rw [hinner, integral_const_mul_exp_neg_mul_sq_sub, hsqrt]
    calc (2 * π) ^ (-(n : ℝ) / 2) * σ ^ (-(n : ℝ)) * c * σ ^ (-k) *
          exp (-(Q1 / 2 + r) / σ ^ 2) * (√π * √(2 / ((n : ℝ) + 2)) * σ)
        = (c * √π * √(2 / ((n : ℝ) + 2)) * (2 * π) ^ (-(n : ℝ) / 2)) *
            ((σ ^ (-(n : ℝ)) * σ ^ (-k) * σ) * exp (-(Q1 / 2 + r) / σ ^ 2)) := by ring
      _ = _ := by rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_rpow_neg_two_mul_sub_one_exp_neg_div_Ioi ha hQr, one_div (Q1 / 2 + r),
    inv_rpow hQr.le, ← rpow_neg hQr.le,
    show -(((n : ℝ) + k - 2) / 2) = -((n : ℝ) + k - 2) / 2 by ring]; ring

/-- Least Favorable alternative marginal $m_1^{\mathrm{LF}}(y) = \int_0^\infty \int_{\mathbb{R}}
f(y \mid \mu, \sigma)\, \pi_1^{\mathrm{LF}}(\mu, \sigma)\, d\mu\, d\sigma$. -/
def unknownVarM1LF {n : ℕ} (μ0 D : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ σ in Ioi 0, ∫ μ, unknownVarLik n μ σ y * unknownVarPrior1LF μ0 D μ σ

theorem unknownVarM1LF_def {n : ℕ} (μ0 D : ℝ) (y : Fin n → ℝ) : unknownVarM1LF μ0 D y =
    ∫ σ in Ioi 0, ∫ μ, unknownVarLik n μ σ y * unknownVarPrior1LF μ0 D μ σ := rfl

/-- Exact closed form of $m_1^{\mathrm{LF}}(y)$ for $D \neq 0$:
$m_1^{\mathrm{LF}}(y) = \frac{D^2}{4} \sqrt{\frac{2}{n+2}} (2\pi)^{-n/2} \Gamma((n+2)/2)
\left(\frac{1}{2}\left(S_1^2 + \frac{2n}{n+2}(\bar{y}-\mu_0)^2\right) +
\frac{D^2}{4}\right)^{-(n+2)/2}$. -/
theorem unknownVarM1LF_eq (n : ℕ) (μ0 : ℝ) {D : ℝ} (hD : D ≠ 0) (y : Fin n → ℝ) :
    unknownVarM1LF μ0 D y = (D ^ 2 / 4) * √(2 / ((n : ℝ) + 2)) * (2 * π) ^ (-(n : ℝ) / 2) *
      Gamma (((n : ℝ) + 2) / 2) * ((unknownVarS1 y + 2 * (n : ℝ) / ((n : ℝ) + 2) *
        (unknownVarSampleMean y - μ0) ^ 2) / 2 + D ^ 2 / 4) ^ (-((n : ℝ) + 2) / 2) := by
  have hk : (2 : ℝ) < (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := integral_unknownVarLik_mul_centeredPrior n μ0 y
    (c := D ^ 2 / (2 * √π)) (k := 4) (r := D ^ 2 / 4) hk (by positivity)
  have hneg : ∀ σ : ℝ, -(D ^ 2 / 4) / σ ^ 2 = -D ^ 2 / (4 * σ ^ 2) := fun σ ↦ by ring
  simp_rw [hneg] at h
  rw [show ((n : ℝ) + 4 - 2) / 2 = ((n : ℝ) + 2) / 2 by ring,
    show -((n : ℝ) + 4 - 2) / 2 = -((n : ℝ) + 2) / 2 by ring] at h
  rw [unknownVarM1LF]; simp_rw [unknownVarPrior1LF_def]; rw [h]
  field_simp [(sqrt_pos.mpr pi_pos).ne']; ring

/-- Least Favorable Bayes factor $B_{10}^{\mathrm{LF}}(y; D) =
m_1^{\mathrm{LF}}(y) / m_0^{\mathrm{LF}}(y)$ in favor of $H_1$. -/
def unknownVarB10LF {n : ℕ} (μ0 D : ℝ) (y : Fin n → ℝ) : ℝ :=
  unknownVarM1LF μ0 D y / unknownVarM0LF μ0 D y

theorem unknownVarB10LF_def {n : ℕ} (μ0 D : ℝ) (y : Fin n → ℝ) :
    unknownVarB10LF μ0 D y = unknownVarM1LF μ0 D y / unknownVarM0LF μ0 D y := rfl

/-- Exact closed form of the Least Favorable Bayes factor $B_{10}^{\mathrm{LF}}(y; D)$ for
$D \neq 0$: $B_{10}^{\mathrm{LF}}(y; D) = \sqrt{\frac{2}{n+2}} \left(\frac{S_0^2 / 2 + D^2 / 4}
{\frac{1}{2}(S_1^2 + \frac{2n}{n+2}(\bar{y}-\mu_0)^2) + D^2 / 4}\right)^{(n+2)/2}$. -/
theorem unknownVarB10LF_eq (n : ℕ) (μ0 : ℝ) {D : ℝ} (hD : D ≠ 0) (y : Fin n → ℝ) :
    unknownVarB10LF μ0 D y = √(2 / ((n : ℝ) + 2)) *
      ((unknownVarS0 μ0 y / 2 + D ^ 2 / 4) / ((unknownVarS1 y + 2 * (n : ℝ) / ((n : ℝ) + 2) *
        (unknownVarSampleMean y - μ0) ^ 2) / 2 + D ^ 2 / 4)) ^ (((n : ℝ) + 2) / 2) := by
  set Q1 : ℝ := unknownVarS1 y + 2 * (n : ℝ) / ((n : ℝ) + 2) * (unknownVarSampleMean y - μ0) ^ 2
  have hQ1 : 0 ≤ Q1 := by have := unknownVarS1_nonneg y; positivity
  have hS0 : 0 ≤ unknownVarS0 μ0 y := unknownVarS0_nonneg μ0 y
  have hA : 0 < unknownVarS0 μ0 y / 2 + D ^ 2 / 4 := by positivity
  have hB : 0 < Q1 / 2 + D ^ 2 / 4 := by positivity
  have hGamma_ne : Gamma (((n : ℝ) + 2) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  rw [unknownVarB10LF, unknownVarM1LF_eq n μ0 hD y, unknownVarM0LF_eq n μ0 hD y]
  change (D ^ 2 / 4 * √(2 / ((n : ℝ) + 2)) * (2 * π) ^ (-(n : ℝ) / 2) *
        Gamma (((n : ℝ) + 2) / 2) * (Q1 / 2 + D ^ 2 / 4) ^ (-((n : ℝ) + 2) / 2)) /
      (D ^ 2 / 4 * (2 * π) ^ (-(n : ℝ) / 2) * Gamma (((n : ℝ) + 2) / 2) *
        (unknownVarS0 μ0 y / 2 + D ^ 2 / 4) ^ (-((n : ℝ) + 2) / 2)) = √(2 / ((n : ℝ) + 2)) *
      ((unknownVarS0 μ0 y / 2 + D ^ 2 / 4) / (Q1 / 2 + D ^ 2 / 4)) ^ (((n : ℝ) + 2) / 2)
  rw [show -((n : ℝ) + 2) / 2 = -(((n : ℝ) + 2) / 2) by ring, rpow_neg hB.le, rpow_neg hA.le,
    div_rpow hA.le hB.le]
  field_simp [(by positivity : (D ^ 2 / 4 : ℝ) ≠ 0), (by positivity : (2 * π) ^ (-(n : ℝ) / 2) ≠ 0),
    hGamma_ne, (by positivity : (Q1 / 2 + D ^ 2 / 4) ^ (((n : ℝ) + 2) / 2) ≠ 0),
    (by positivity : (unknownVarS0 μ0 y / 2 + D ^ 2 / 4) ^ (((n : ℝ) + 2) / 2) ≠ 0)]

/-- Expanded sample $(y, y^*) \in \mathbb{R}^{n + 2}$ obtained by appending a minimal training
sample $y^* \in \mathbb{R}^2$ to $y \in \mathbb{R}^n$. -/
def unknownVarExpandSample {n : ℕ} (y : Fin n → ℝ) (yStar : Fin 2 → ℝ) : Fin (n + 2) → ℝ :=
  Fin.append y yStar

theorem unknownVarExpandSample_def {n : ℕ} (y : Fin n → ℝ) (yStar : Fin 2 → ℝ) :
    unknownVarExpandSample y yStar = Fin.append y yStar := rfl

@[simp, grind =] theorem unknownVarExpandSample_castAdd {n : ℕ} (y : Fin n → ℝ)
    (yStar : Fin 2 → ℝ) (i : Fin n) :
    unknownVarExpandSample y yStar (Fin.castAdd 2 i) = y i := Fin.append_left y yStar i

@[simp, grind =] theorem unknownVarExpandSample_natAdd {n : ℕ} (y : Fin n → ℝ)
    (yStar : Fin 2 → ℝ) (j : Fin 2) :
    unknownVarExpandSample y yStar (Fin.natAdd n j) = yStar j := Fin.append_right y yStar j

theorem unknownVarSampleMean_expandSample_centered {n : ℕ} (μ0 D : ℝ) (y : Fin n → ℝ) :
    unknownVarSampleMean (unknownVarExpandSample y (unknownVarCenteredTrainingSample μ0 D)) =
      ((n : ℝ) * unknownVarSampleMean y + 2 * μ0) / ((n : ℝ) + 2) := by
  rw [unknownVarSampleMean, unknownVarExpandSample, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_two,
    unknownVarCenteredTrainingSample_zero, unknownVarCenteredTrainingSample_one, Nat.cast_add,
    Nat.cast_ofNat]
  have hsum : ∑ i : Fin n, y i = (n : ℝ) * unknownVarSampleMean y := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [unknownVarSampleMean, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
  rw [hsum]; ring

theorem unknownVarS0_expandSample_centered {n : ℕ} (μ0 D : ℝ) (y : Fin n → ℝ) :
    unknownVarS0 μ0 (unknownVarExpandSample y (unknownVarCenteredTrainingSample μ0 D)) =
      unknownVarS0 μ0 y + D ^ 2 / 2 := by
  rw [unknownVarS0, unknownVarExpandSample, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← unknownVarS0_def, ← unknownVarS0_def, unknownVarCenteredTrainingSample_S0]

theorem unknownVarS1_expandSample_centered {n : ℕ} (μ0 D : ℝ) (y : Fin n → ℝ) :
    unknownVarS1 (unknownVarExpandSample y (unknownVarCenteredTrainingSample μ0 D)) =
      unknownVarS1 y + 2 * (n : ℝ) / ((n : ℝ) + 2) * (unknownVarSampleMean y - μ0) ^ 2 +
        D ^ 2 / 2 := by
  have h0 := unknownVarS0_eq_S1_add μ0
    (unknownVarExpandSample y (unknownVarCenteredTrainingSample μ0 D))
  rw [unknownVarS0_expandSample_centered, unknownVarSampleMean_expandSample_centered,
    unknownVarS0_eq_S1_add μ0 y, show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring] at h0
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have halg : (n : ℝ) * (unknownVarSampleMean y - μ0) ^ 2 -
      ((n : ℝ) + 2) * (((n : ℝ) * unknownVarSampleMean y + 2 * μ0) / ((n : ℝ) + 2) - μ0) ^ 2 =
      2 * (n : ℝ) / ((n : ℝ) + 2) * (unknownVarSampleMean y - μ0) ^ 2 := by
    field_simp [hn2]; ring
  linarith

/-- Expanded-sample identity: the Least Favorable Bayes factor $B_{10}^{\mathrm{LF}}(y; D)$
equals the improper-prior Bayes factor of the augmented sample $(y, y^*)$ multiplied by the
training-sample correction factor $B_{01}^N(y^*)$. -/
theorem unknownVarB10LF_eq_expanded (n : ℕ) (μ0 : ℝ) {D : ℝ} (hD : D ≠ 0) (y : Fin n → ℝ) :
    unknownVarB10LF μ0 D y =
      unknownVarB10N μ0 (unknownVarExpandSample y (unknownVarCenteredTrainingSample μ0 D)) *
        unknownVarB01N μ0 (unknownVarCenteredTrainingSample μ0 D) := by
  have hS1_exp :
      0 < unknownVarS1 (unknownVarExpandSample y (unknownVarCenteredTrainingSample μ0 D)) := by
    rw [unknownVarS1_expandSample_centered]; have := unknownVarS1_nonneg y; positivity
  rw [unknownVarB10LF_eq n μ0 hD y, unknownVarB10N_eq (by omega : 2 ≤ n + 2) μ0 hS1_exp,
    unknownVarB01N_centeredTrainingSample μ0 hD, unknownVarS0_expandSample_centered,
    unknownVarS1_expandSample_centered, show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring]
  have hn2 : 0 < (n : ℝ) + 2 := by positivity
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hsqrt : √(2 * π / ((n : ℝ) + 2)) * (√π)⁻¹ = √(2 / ((n : ℝ) + 2)) := by
    calc √(2 * π / ((n : ℝ) + 2)) * (√π)⁻¹ = (√2 * √π / √((n : ℝ) + 2)) * (√π)⁻¹ := by
          rw [sqrt_div (by positivity), sqrt_mul zero_le_two]
      _ = √2 / √((n : ℝ) + 2) := by field_simp [hpi]
      _ = √(2 / ((n : ℝ) + 2)) := (sqrt_div zero_le_two _).symm
  have hdiv : (unknownVarS0 μ0 y + D ^ 2 / 2) / (unknownVarS1 y + 2 * (n : ℝ) / ((n : ℝ) + 2) *
        (unknownVarSampleMean y - μ0) ^ 2 + D ^ 2 / 2) = (unknownVarS0 μ0 y / 2 + D ^ 2 / 4) /
        ((unknownVarS1 y + 2 * (n : ℝ) / ((n : ℝ) + 2) *
          (unknownVarSampleMean y - μ0) ^ 2) / 2 + D ^ 2 / 4) := by
    have := unknownVarS1_nonneg y; rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [hdiv, ← hsqrt]; ring

/-- Source-printed $\pi_1^{\mathrm{LF}}(\mu, \sigma) = \frac{|D|}{\pi} \sigma^{-3}
\exp(-D^2/(4\sigma^2) - (\mu-\mu_0)^2/\sigma^2)$ (corresponding to $\pi_1^N = \sigma^{-1}$ rather
than $\sigma^{-2}$). -/
def unknownVarPrintedPrior1LF (μ0 D μ σ : ℝ) : ℝ :=
  if 0 < σ then (|D| / π) * σ ^ (-3 : ℝ) * exp (-D ^ 2 / (4 * σ ^ 2) - (μ - μ0) ^ 2 / σ ^ 2)
  else 0

/-- Source-printed $m_0^{\mathrm{LF}}(y)$ formula. -/
def unknownVarPrintedM0LF (n : ℕ) (μ0 D : ℝ) (y : Fin n → ℝ) : ℝ :=
  (D ^ 2 / 2) * (2 * π) ^ (-(n : ℝ) / 2) * (1 / 2 : ℝ) * Gamma (((n : ℝ) + 2) / 2) *
    (unknownVarS0 μ0 y / 2 + D ^ 2 / 4) ^ (-((n : ℝ) + 2) / 2)

/-- Source-printed $m_1^{\mathrm{LF}}(y)$ formula integrated against `unknownVarPrintedPrior1LF`. -/
def unknownVarPrintedM1LF (n : ℕ) (μ0 D : ℝ) (y : Fin n → ℝ) : ℝ :=
  (|D| / √π) * (√2 / √((n : ℝ) + 2)) * (2 * π) ^ (-(n : ℝ) / 2) * (1 / 2 : ℝ) *
    Gamma (((n : ℝ) + 1) / 2) * ((unknownVarS1 y + 2 * (n : ℝ) / ((n : ℝ) + 2) *
      (unknownVarSampleMean y - μ0) ^ 2) / 2 + D ^ 2 / 4) ^ (-((n : ℝ) + 1) / 2)

theorem unknownVarPrintedM0LF_eq_M0LF (n : ℕ) (μ0 : ℝ) {D : ℝ} (hD : D ≠ 0) (y : Fin n → ℝ) :
    unknownVarPrintedM0LF n μ0 D y = unknownVarM0LF μ0 D y := by
  rw [unknownVarPrintedM0LF, unknownVarM0LF_eq n μ0 hD y]; ring

theorem unknownVarPrintedM1LF_eq_integral (n : ℕ) (μ0 : ℝ) {D : ℝ} (hD : D ≠ 0) (y : Fin n → ℝ) :
    (∫ σ in Ioi 0, ∫ μ, unknownVarLik n μ σ y * unknownVarPrintedPrior1LF μ0 D μ σ) =
      unknownVarPrintedM1LF n μ0 D y := by
  have hk : (2 : ℝ) < (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := integral_unknownVarLik_mul_centeredPrior n μ0 y
    (c := |D| / π) (k := 3) (r := D ^ 2 / 4) hk (div_pos (sq_pos_of_ne_zero hD) (by norm_num))
  have hneg : ∀ σ : ℝ, -(D ^ 2 / 4) / σ ^ 2 = -D ^ 2 / (4 * σ ^ 2) := fun σ ↦ by ring
  simp_rw [hneg] at h
  rw [show ((n : ℝ) + 3 - 2) / 2 = ((n : ℝ) + 1) / 2 by ring,
    show -((n : ℝ) + 3 - 2) / 2 = -((n : ℝ) + 1) / 2 by ring] at h
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hpi_sq : √π * √π = π := mul_self_sqrt pi_pos.le
  have hconst : (|D| / π) * √π = |D| / √π := by
    rw [div_mul_eq_mul_div, div_eq_div_iff pi_ne_zero hpi]
    calc |D| * √π * √π = |D| * (√π * √π) := by ring
      _ = |D| * π := by rw [hpi_sq]
  simp_rw [unknownVarPrintedPrior1LF]; rw [h, unknownVarPrintedM1LF, sqrt_div zero_le_two, hconst]

/-- Under $\pi_1^N(\mu, \sigma) = \sigma^{-2}$, the true LF prior $\pi_1^{\mathrm{LF}}$ differs
from the printed $\sigma^{-3}$ formula for every $\mu_0, \mu \in \mathbb{R}$ and every $D \neq 0$
(witnessed at $\sigma = |D|$). -/
theorem unknownVarPrior1LF_ne_printed (μ0 μ : ℝ) {D : ℝ} (hD : D ≠ 0) :
    unknownVarPrior1LF μ0 D μ |D| ≠ unknownVarPrintedPrior1LF μ0 D μ |D| := by
  have hpos : 0 < |D| := abs_pos.mpr hD
  rw [unknownVarPrior1LF_of_pos hpos, unknownVarPrintedPrior1LF, ite_eq_left hpos]; intro heq
  have h1 := mul_right_cancel₀ (exp_ne_zero _) heq
  have h4 : |D| ^ (-4 : ℝ) = |D|⁻¹ * |D| ^ (-3 : ℝ) := by
    rw [← rpow_neg_one |D|, ← rpow_add hpos]; congr 1; norm_num
  rw [h4, show D ^ 2 / (2 * √π) * (|D|⁻¹ * |D| ^ (-3 : ℝ)) =
    (D ^ 2 / (2 * √π) * |D|⁻¹) * |D| ^ (-3 : ℝ) by ring] at h1
  have h2 := mul_right_cancel₀ (by positivity : |D| ^ (-3 : ℝ) ≠ 0) h1
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hcross : D ^ 2 * π = |D| * |D| * (2 * √π) := by
    field_simp [hpos.ne', hpi, pi_ne_zero] at h2; linarith
  rw [← sq_abs D, sq] at hcross
  have hcancel := mul_left_cancel₀ (mul_ne_zero hpos.ne' hpos.ne') hcross
  have hpi4 : π = 4 := by
    have hsq := congrArg (fun z : ℝ ↦ z ^ 2) hcancel
    rw [mul_pow, sq_sqrt pi_pos.le] at hsq; nlinarith [pi_pos]
  linarith [Real.pi_lt_four]

private lemma sqrt_four_eq : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]

/-- Discrepancy witness at $n = 2$, $\mu_0 = 0$, $y = (1, 3)$, $D \in \{1, 2\}$:
under both the true $\sigma^{-4}$ prior and the source-printed `m1_LF / m0_LF` formulas, the $D$
dependence does not cancel and neither ratio equals $\sqrt{2/n}(S_0^2 / S_1^2)^{n/2}$. -/
theorem unknownVarB10LF_erratum_witness :
    let y : Fin 2 → ℝ := ![1, 3]
    let target := √(2 / (2 : ℝ)) * (unknownVarS0 0 y / unknownVarS1 y) ^ ((2 : ℝ) / 2)
    unknownVarB10LF 0 1 y ≠ unknownVarB10LF 0 2 y ∧ unknownVarB10LF 0 1 y ≠ target ∧
      unknownVarPrintedM1LF 2 0 1 y / unknownVarPrintedM0LF 2 0 1 y ≠
        unknownVarPrintedM1LF 2 0 2 y / unknownVarPrintedM0LF 2 0 2 y ∧
      unknownVarPrintedM1LF 2 0 1 y / unknownVarPrintedM0LF 2 0 1 y ≠ target := by
  intro y target
  have hy_mean : unknownVarSampleMean y = 2 := by
    rw [unknownVarSampleMean_fin_two]; simp [y]; norm_num
  have hy_S0 : unknownVarS0 0 y = 10 := by rw [unknownVarS0_fin_two_zero]; simp [y]; norm_num
  have hy_S1 : unknownVarS1 y = 2 := by rw [unknownVarS1_fin_two]; simp [y]; norm_num
  have htarget : target = 5 := by simp only [target, hy_S0, hy_S1]; norm_num
  have htrue1 : unknownVarB10LF 0 1 y = √(1 / 2) * (21 / 13) ^ 2 := by
    rw [unknownVarB10LF_eq 2 0 one_ne_zero y, hy_S0, hy_S1, hy_mean,
      show (((2 : ℕ) : ℝ) + 2) / 2 = 2 by norm_num, rpow_two]; norm_num
  have htrue2 : unknownVarB10LF 0 2 y = √(1 / 2) * (6 / 4) ^ 2 := by
    rw [unknownVarB10LF_eq 2 0 two_ne_zero y, hy_S0, hy_S1, hy_mean,
      show (((2 : ℕ) : ℝ) + 2) / 2 = 2 by norm_num, rpow_two]; norm_num
  have hGamma32 : Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * √π := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
  have hGamma2 : Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one, mul_one]
  have h13 : (13 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) = 8 / (13 * √13) := by
    rw [rpow_neg (by norm_num), div_rpow (by norm_num) (by norm_num),
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by norm_num), rpow_add (by norm_num),
      rpow_one, rpow_one, ← sqrt_eq_rpow, ← sqrt_eq_rpow, sqrt_four_eq]; ring
  have hpr1 : unknownVarPrintedM1LF 2 0 1 y / unknownVarPrintedM0LF 2 0 1 y =
      (441 * √2) / (52 * √13) := by
    rw [unknownVarPrintedM1LF, unknownVarPrintedM0LF, hy_S0, hy_S1, hy_mean]; norm_num only
    rw [hGamma32, hGamma2, h13, sqrt_four_eq]
    field_simp [(sqrt_pos.mpr pi_pos).ne', (by positivity : (2 * π) ^ (-1 : ℝ) ≠ 0)]; ring
  have hpr2 : unknownVarPrintedM1LF 2 0 2 y / unknownVarPrintedM0LF 2 0 2 y = (9 * √2) / 8 := by
    rw [unknownVarPrintedM1LF, unknownVarPrintedM0LF, hy_S0, hy_S1, hy_mean]; norm_num only
    rw [hGamma32, hGamma2, sqrt_four_eq]
    field_simp [(sqrt_pos.mpr pi_pos).ne', (by positivity : (2 * π) ^ (-1 : ℝ) ≠ 0)]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htrue1, htrue2]; intro h
    have hc := mul_left_cancel₀ (by positivity : √(1 / 2 : ℝ) ≠ 0) h; norm_num at hc
  · rw [htrue1, htarget]; intro h
    have hsq := congrArg (fun z : ℝ ↦ z ^ 2) h; rw [mul_pow, sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · rw [hpr1, hpr2]; intro h
    have hsq := congrArg (fun z : ℝ ↦ z ^ 2) h
    simp only [div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)] at hsq; norm_num at hsq
  · rw [hpr1, htarget]; intro h
    have hsq := congrArg (fun z : ℝ ↦ z ^ 2) h
    simp only [div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)] at hsq; norm_num at hsq

/-! ### IP vs LF, BIC Comparison, and Gosset's Sleep Data -/

/-- Section 3.4.1 lower-bound formula $\sqrt{n / 2} (1 + x)^{-n/2}$ in terms of the sample size
$n$ and $x = t^2 / (n - 1) \ge 0$. Note that this coincides with the theoretical lower bound
`unknownVarLBT` (`unknownVarLBT_eq_unknownVarB01LF`), rather than the reciprocal of the true
$D$-dependent `unknownVarB10LF` (see `unknownVarB10LF_erratum_witness`). -/
def unknownVarB01LF (n : ℕ) (x : ℝ) : ℝ := √((n : ℝ) / 2) * (1 + x) ^ (-(n : ℝ) / 2)

theorem unknownVarB01LF_def (n : ℕ) (x : ℝ) :
    unknownVarB01LF n x = √((n : ℝ) / 2) * (1 + x) ^ (-(n : ℝ) / 2) := rfl

@[simp] theorem unknownVarB01LF_zero (n : ℕ) : unknownVarB01LF n 0 = √((n : ℝ) / 2) := by
  simp [unknownVarB01LF]

theorem unknownVarB01LF_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    0 < unknownVarB01LF n x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [unknownVarB01LF]
  exact mul_pos (sqrt_pos.mpr (by positivity)) (rpow_pos_of_pos (by linarith) _)

/-- Identification of $LB_T(y)$ with `unknownVarB01LF n x` at
$x = n(\bar{y} - \mu_0)^2 / S_1^2$. -/
theorem unknownVarLBT_eq_unknownVarB01LF {n : ℕ} (hn : 2 ≤ n) (μ0 : ℝ) {y : Fin n → ℝ}
    (hS1 : 0 < unknownVarS1 y) : unknownVarLBT μ0 y =
      unknownVarB01LF n ((n : ℝ) * (unknownVarSampleMean y - μ0) ^ 2 / unknownVarS1 y) := by
  rw [unknownVarLBT_eq hn μ0 hS1, unknownVarB01LF, ← unknownVarS0_div_S1_eq_one_add μ0 hS1]
  have hS0 : 0 < unknownVarS0 μ0 y := unknownVarS0_pos_of_S1_pos μ0 hS1
  rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, rpow_neg (div_nonneg hS0.le hS1.le),
    ← inv_rpow (div_nonneg hS0.le hS1.le), inv_div]

/-- Intrinsic prior Bayes factor approximation
$B_{01}^{\mathrm{IP}}(n, x) = \sqrt{2n} (1 + x)^{-n/2} \frac{x}{1 - e^{-x}}$, continuously
extended to $\sqrt{2n}$ at $x = 0$. -/
def unknownVarB01IP (n : ℕ) (x : ℝ) : ℝ := if x = 0 then √(2 * (n : ℝ))
  else √(2 * (n : ℝ)) * (1 + x) ^ (-(n : ℝ) / 2) * (x / (1 - exp (-x)))

theorem unknownVarB01IP_def (n : ℕ) (x : ℝ) : unknownVarB01IP n x = if x = 0 then √(2 * (n : ℝ))
    else √(2 * (n : ℝ)) * (1 + x) ^ (-(n : ℝ) / 2) * (x / (1 - exp (-x))) := rfl

@[simp] theorem unknownVarB01IP_zero (n : ℕ) : unknownVarB01IP n 0 = √(2 * (n : ℝ)) := by
  simp [unknownVarB01IP]

theorem unknownVarB01IP_of_ne_zero (n : ℕ) {x : ℝ} (hx : x ≠ 0) : unknownVarB01IP n x =
    √(2 * (n : ℝ)) * (1 + x) ^ (-(n : ℝ) / 2) * (x / (1 - exp (-x))) := by
  rw [unknownVarB01IP, ite_eq_right hx]

private lemma tendsto_div_one_sub_exp_neg :
    Tendsto (fun x : ℝ ↦ x / (1 - exp (-x))) (𝓝[≠] 0) (𝓝 1) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ 1 - exp (-x)) 1 0 := by
    simpa only [Pi.neg_apply, id_eq, neg_zero, exp_zero, neg_neg, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
  have hslope : Tendsto (fun x : ℝ ↦ (1 - exp (-x)) / x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul, sub_zero] using hderiv.tendsto_slope_zero
  have hinv := hslope.inv₀ one_ne_zero; simp only [inv_one] at hinv
  refine hinv.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x _; simp [inv_div]

/-- `unknownVarB01IP n` is continuous at $x = 0$. -/
theorem continuousAt_unknownVarB01IP_zero (n : ℕ) : ContinuousAt (unknownVarB01IP n) 0 := by
  rw [continuousAt_iff_punctured_nhds, unknownVarB01IP_zero]
  have hpow : Tendsto (fun x : ℝ ↦ √(2 * (n : ℝ)) * (1 + x) ^ (-(n : ℝ) / 2)) (𝓝[≠] 0)
      (𝓝 (√(2 * (n : ℝ)) * (1 + (0 : ℝ)) ^ (-(n : ℝ) / 2))) :=
    (tendsto_const_nhds.mul ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by norm_num : (1 + (0 : ℝ)) ≠ 0))).tendsto).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun x : ℝ ↦ √(2 * (n : ℝ)) * (1 + x) ^ (-(n : ℝ) / 2) *
      (x / (1 - exp (-x)))) (𝓝[≠] 0) (𝓝 (√(2 * (n : ℝ)) * 1 * 1)) := by
    simpa only [add_zero, one_rpow] using hpow.mul tendsto_div_one_sub_exp_neg
  rw [mul_one, mul_one] at hlim; refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  exact (unknownVarB01IP_of_ne_zero n hx).symm

private lemma two_mul_sqrt_div_two (n : ℕ) : 2 * √((n : ℝ) / 2) = √(2 * (n : ℝ)) := by
  nth_rw 1 [← sqrt_sq zero_le_two]; rw [← sqrt_mul (by norm_num)]; congr 1; ring

/-- Proposition 2 (non-strict inequality): $B_{01}^{\mathrm{IP}}(n, x) \ge 2\, LB_T(n, x)$
for all $n$ and $x \ge 0$, where `unknownVarB01LF` denotes the Section 3.4.1 lower-bound formula
`unknownVarLBT` (`unknownVarLBT_eq_unknownVarB01LF`) rather than `(unknownVarB10LF μ0 D y)⁻¹`. -/
theorem two_mul_unknownVarB01LF_le_unknownVarB01IP (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    2 * unknownVarB01LF n x ≤ unknownVarB01IP n x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [unknownVarB01LF_zero, unknownVarB01IP_zero, two_mul_sqrt_div_two, le_refl]
  · rw [unknownVarB01IP_of_ne_zero n hx_pos.ne', unknownVarB01LF]
    have hexp_gt : 1 - x < exp (-x) := by linarith [add_one_lt_exp (neg_ne_zero.mpr hx_pos.ne')]
    have hexp_lt : exp (-x) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos)
    have hratio : 1 ≤ x / (1 - exp (-x)) := (one_le_div (by linarith)).mpr (by linarith)
    calc 2 * (√((n : ℝ) / 2) * (1 + x) ^ (-(n : ℝ) / 2))
        = √(2 * (n : ℝ)) * (1 + x) ^ (-(n : ℝ) / 2) * 1 := by rw [← two_mul_sqrt_div_two]; ring
      _ ≤ √(2 * (n : ℝ)) * (1 + x) ^ (-(n : ℝ) / 2) * (x / (1 - exp (-x))) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)

/-- Proposition 2 (strict inequality): $B_{01}^{\mathrm{IP}}(n, x) > 2\, LB_T(n, x)$
for $n \ge 1$ and $x > 0$, where `unknownVarB01LF` denotes the Section 3.4.1 lower-bound formula
`unknownVarLBT` rather than `(unknownVarB10LF μ0 D y)⁻¹`. -/
theorem two_mul_unknownVarB01LF_lt_unknownVarB01IP {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    2 * unknownVarB01LF n x < unknownVarB01IP n x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [unknownVarB01IP_of_ne_zero n hx.ne', unknownVarB01LF]
  have hexp_gt : 1 - x < exp (-x) := by linarith [add_one_lt_exp (neg_ne_zero.mpr hx.ne')]
  have hexp_lt : exp (-x) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hratio : 1 < x / (1 - exp (-x)) := (one_lt_div (by linarith)).mpr (by linarith)
  calc 2 * (√((n : ℝ) / 2) * (1 + x) ^ (-(n : ℝ) / 2))
      = √(2 * (n : ℝ)) * (1 + x) ^ (-(n : ℝ) / 2) * 1 := by rw [← two_mul_sqrt_div_two]; ring
    _ < √(2 * (n : ℝ)) * (1 + x) ^ (-(n : ℝ) / 2) * (x / (1 - exp (-x))) :=
      mul_lt_mul_of_pos_left hratio (by positivity)

/-- Proposition 2 (equality case): for $n \ge 1$ and $x \ge 0$, equality
$2\, LB_T(n, x) = B_{01}^{\mathrm{IP}}(n, x)$ holds iff $x = 0$, where `unknownVarB01LF` denotes
the Section 3.4.1 lower-bound formula `unknownVarLBT` rather than `(unknownVarB10LF μ0 D y)⁻¹`. -/
theorem two_mul_unknownVarB01LF_eq_unknownVarB01IP_iff {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 ≤ x) : 2 * unknownVarB01LF n x = unknownVarB01IP n x ↔ x = 0 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by
    subst h; simp only [unknownVarB01LF_zero, unknownVarB01IP_zero, two_mul_sqrt_div_two]⟩
  by_contra hne
  exact (two_mul_unknownVarB01LF_lt_unknownVarB01IP hn (lt_of_le_of_ne hx (Ne.symm hne))).ne heq

/-- Proposition 2 (limiting ratio): $B_{01}^{\mathrm{IP}}(n, x) / LB_T(n, x) \to 2$ as
$x \to 0^+$ for fixed $n \ge 1$, where `unknownVarB01LF` denotes the Section 3.4.1 lower-bound
formula `unknownVarLBT` rather than `(unknownVarB10LF μ0 D y)⁻¹`. -/
theorem tendsto_unknownVarB01IP_div_unknownVarB01LF {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦ unknownVarB01IP n x / unknownVarB01LF n x) (𝓝[>] 0) (𝓝 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_div : √(2 * (n : ℝ)) / √((n : ℝ) / 2) = 2 := by
    rw [← two_mul_sqrt_div_two, mul_div_cancel_right₀ _ (by positivity)]
  have hlim : Tendsto (fun x : ℝ ↦ 2 * (x / (1 - exp (-x)))) (𝓝[>] 0) (𝓝 (2 * 1)) :=
    tendsto_const_nhds.mul
      (tendsto_div_one_sub_exp_neg.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h))
  rw [mul_one] at hlim; refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [unknownVarB01IP_of_ne_zero n hx.ne', unknownVarB01LF]
  have hpow_ne : (1 + x) ^ (-(n : ℝ) / 2) ≠ 0 := by positivity
  calc 2 * (x / (1 - exp (-x))) = (√(2 * (n : ℝ)) / √((n : ℝ) / 2)) *
        ((1 + x) ^ (-(n : ℝ) / 2) / (1 + x) ^ (-(n : ℝ) / 2)) * (x / (1 - exp (-x))) := by
        rw [hsqrt_div, div_self hpow_ne, mul_one]
    _ = _ := by field_simp [hpow_ne, (by positivity : √((n : ℝ) / 2) ≠ 0)]

/-- Schwarz BIC Bayes factor $B_{01}^{\mathrm{BIC}}(n, S_0^2, S_1^2) =
\sqrt{n} (S_1^2 / S_0^2)^{n/2}$. -/
def unknownVarB01BIC (n : ℕ) (S0_sq S1_sq : ℝ) : ℝ :=
  √(n : ℝ) * (S1_sq / S0_sq) ^ ((n : ℝ) / 2)

theorem unknownVarB01BIC_def (n : ℕ) (S0_sq S1_sq : ℝ) :
    unknownVarB01BIC n S0_sq S1_sq = √(n : ℝ) * (S1_sq / S0_sq) ^ ((n : ℝ) / 2) := rfl

/-- Proposition 3 (closed-form $\sqrt{2}$ factor):
$B_{01}^{\mathrm{BIC}}(n, S_0^2, S_1^2) = \sqrt{2}\, (\sqrt{n/2} (S_1^2 / S_0^2)^{n/2})$,
comparing BIC to the Section 3.4.1 lower-bound formula `unknownVarLBT` (`unknownVarB01LF`)
rather than the reciprocal of the true $D$-dependent `unknownVarB10LF`. -/
theorem unknownVarB01BIC_eq_sqrt_two_mul (n : ℕ) (S0_sq S1_sq : ℝ) :
    unknownVarB01BIC n S0_sq S1_sq =
      √2 * (√((n : ℝ) / 2) * (S1_sq / S0_sq) ^ ((n : ℝ) / 2)) := by
  rw [unknownVarB01BIC, ← mul_assoc, ← sqrt_mul zero_le_two]; congr 2; ring

/-- Proposition 3 (repaired in terms of `unknownVarLBT`):
$B_{01}^{\mathrm{BIC}}(n, S_0^2, S_1^2) = \sqrt{2}\, LB_T(y)$, relating BIC to the theoretical
lower bound `unknownVarLBT` rather than `(unknownVarB10LF μ0 D y)⁻¹`. -/
theorem unknownVarB01BIC_eq_sqrt_two_mul_LBT {n : ℕ} (hn : 2 ≤ n) (μ0 : ℝ) {y : Fin n → ℝ}
    (hS1 : 0 < unknownVarS1 y) :
    unknownVarB01BIC n (unknownVarS0 μ0 y) (unknownVarS1 y) = √2 * unknownVarLBT μ0 y := by
  rw [unknownVarB01BIC_eq_sqrt_two_mul, unknownVarLBT_eq hn μ0 hS1]

/-! ### Application to Gosset's Sleep Data -/

/-- Sample size $n = 10$ for Gosset's paired sleep-gain differences. -/
def gossetSleepN : ℕ := 10
/-- Centered sum of squares $S_1^2 = 13.616$ for Gosset's sleep data. -/
def gossetSleepS1Sq : ℝ := 13.616
/-- Null sum of squares $S_0^2 = 38.58$ for Gosset's sleep data under $H_0 : \mu_d = 0$. -/
def gossetSleepS0Sq : ℝ := 38.58
/-- Standardized statistic $x = t^2 / (n - 1) = 1.8334$ for Gosset's sleep data. -/
def gossetSleepX : ℝ := 1.8334

/-- Concrete $10$-observation vector realizing $S_1^2 = 13.616$ and $S_0^2 = 38.58$ around $0$. -/
def gossetSleepSample : Fin 10 → ℝ := fun i ↦
  if i.1 = 0 then 1.58 + √6.808 else if i.1 = 1 then 1.58 - √6.808 else 1.58

theorem gossetSleepSample_mean : unknownVarSampleMean gossetSleepSample = 1.58 := by
  rw [unknownVarSampleMean]
  have hsum : ∑ i : Fin 10, gossetSleepSample i = 15.8 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have htail : ∑ i : Fin 8, gossetSleepSample i.succ.succ = 8 * 1.58 := by
      simp [gossetSleepSample]
    have h0 : gossetSleepSample 0 = 1.58 + √6.808 := by simp [gossetSleepSample]
    have h1 : gossetSleepSample (Fin.succ 0) = 1.58 - √6.808 := by simp [gossetSleepSample]
    rw [htail, h0, h1]; ring
  rw [hsum]; norm_num

theorem gossetSleepSample_S1 : unknownVarS1 gossetSleepSample = gossetSleepS1Sq := by
  rw [unknownVarS1, gossetSleepSample_mean, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ i : Fin 8, (gossetSleepSample i.succ.succ - 1.58) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_; simp [gossetSleepSample]
  have h0 : gossetSleepSample 0 = 1.58 + √6.808 := by simp [gossetSleepSample]
  have h1 : gossetSleepSample (Fin.succ 0) = 1.58 - √6.808 := by simp [gossetSleepSample]
  rw [htail, h0, h1]; ring_nf
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 851 / 125)]; norm_num [gossetSleepS1Sq]

theorem gossetSleepSample_S0 : unknownVarS0 0 gossetSleepSample = gossetSleepS0Sq := by
  rw [unknownVarS0_eq_S1_add 0 gossetSleepSample, gossetSleepSample_S1, gossetSleepSample_mean]
  norm_num [gossetSleepS1Sq, gossetSleepS0Sq]

private lemma sqrt_five_gt : (2.236 : ℝ) < √5 := by
  rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_five_lt : √5 < (2.237 : ℝ) := by
  rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.237)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma gosset_pow5 :
    (1 + gossetSleepX) ^ (-(gossetSleepN : ℝ) / 2) = (2.8334 : ℝ)⁻¹ ^ 5 := by
  rw [gossetSleepX, gossetSleepN, show (1 + (1.8334 : ℝ)) = 2.8334 by norm_num,
    show -((10 : ℕ) : ℝ) / 2 = -(5 : ℕ) by norm_num, rpow_neg (by norm_num),
    rpow_natCast, inv_pow]

private lemma gosset_exp_neg_x_bounds :
    (0.1597 : ℝ) < exp (-gossetSleepX) ∧ exp (-gossetSleepX) < (0.1601 : ℝ) := by
  set t : ℝ := 9167 / 20000
  have htabs : |t| ≤ 1 := by rw [abs_of_nonneg (by norm_num [t])]; norm_num [t]
  have hbd := Real.exp_bound htabs (n := 6) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 6, t ^ m / (m.factorial : ℝ) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hbd
  have hlo : (1.5814 : ℝ) < exp t := by
    have h1 := (abs_sub_le_iff.1 hbd).2; norm_num [t] at h1; linarith
  have hhi : exp t < (1.5815 : ℝ) := by
    have h1 := (abs_sub_le_iff.1 hbd).1; norm_num [t] at h1; linarith
  have hexp4 : exp (-gossetSleepX) = (exp t ^ 4)⁻¹ := by
    rw [show -gossetSleepX = -((4 : ℕ) * t) by norm_num [gossetSleepX, t], exp_neg,
      ← exp_nat_mul]
  have hpow_lo : (1.5814 : ℝ) ^ 4 < exp t ^ 4 := by gcongr
  have hpow_hi : exp t ^ 4 < (1.5815 : ℝ) ^ 4 := by gcongr
  have hpos_pow : 0 < exp t ^ 4 := by positivity
  rw [hexp4]
  refine ⟨?_, ?_⟩
  · rw [lt_inv_comm₀ (by norm_num) hpos_pow]
    linarith [show (1.5815 : ℝ) ^ 4 < (0.1597 : ℝ)⁻¹ by norm_num]
  · rw [inv_lt_comm₀ hpos_pow (by norm_num)]
    linarith [show (0.1601 : ℝ)⁻¹ < (1.5814 : ℝ) ^ 4 by norm_num]

/-- Rigorous interval bounds $0.012 < B_{01}^{\mathrm{LF}} < 0.013$ for Gosset's sleep data
using $S_1^2 = 13.616$ and $S_0^2 = 38.58$. -/
theorem gossetSleep_B01LF_ss_bounds : (0.012 : ℝ) < unknownVarLBT 0 gossetSleepSample ∧
    unknownVarLBT 0 gossetSleepSample < (0.013 : ℝ) := by
  have hS1_pos : 0 < unknownVarS1 gossetSleepSample := by
    rw [gossetSleepSample_S1, gossetSleepS1Sq]; norm_num
  rw [unknownVarLBT_eq (by omega) 0 hS1_pos, gossetSleepSample_S1, gossetSleepSample_S0,
    show √(((10 : ℕ) : ℝ) / 2) = √5 by norm_num,
    show ((10 : ℕ) : ℝ) / 2 = (5 : ℕ) by norm_num, rpow_natCast, gossetSleepS1Sq, gossetSleepS0Sq]
  have hrat_pos : (0 : ℝ) < (13.616 / 38.58) ^ 5 := by norm_num
  exact ⟨by linarith [mul_lt_mul_of_pos_right sqrt_five_gt hrat_pos,
      show (0.012 : ℝ) < 2.236 * (13.616 / 38.58) ^ 5 by norm_num],
    by linarith [mul_lt_mul_of_pos_right sqrt_five_lt hrat_pos,
      show 2.237 * (13.616 / 38.58) ^ 5 < (0.013 : ℝ) by norm_num]⟩

/-- Rigorous interval bounds $0.012 < B_{01}^{\mathrm{LF}}(10, 1.8334) < 0.013$ for Gosset's
sleep data using $x = 1.8334$. -/
theorem gossetSleep_B01LF_x_bounds : (0.012 : ℝ) < unknownVarB01LF gossetSleepN gossetSleepX ∧
    unknownVarB01LF gossetSleepN gossetSleepX < (0.013 : ℝ) := by
  rw [unknownVarB01LF, gosset_pow5, gossetSleepN,
    show √(((10 : ℕ) : ℝ) / 2) = √5 by norm_num]
  have hrat_pos : (0 : ℝ) < (2.8334 : ℝ)⁻¹ ^ 5 := by norm_num
  exact ⟨by linarith [mul_lt_mul_of_pos_right sqrt_five_gt hrat_pos,
      show (0.012 : ℝ) < 2.236 * (2.8334 : ℝ)⁻¹ ^ 5 by norm_num],
    by linarith [mul_lt_mul_of_pos_right sqrt_five_lt hrat_pos,
      show 2.237 * (2.8334 : ℝ)⁻¹ ^ 5 < (0.013 : ℝ) by norm_num]⟩

/-- Rigorous interval bounds $0.053 < B_{01}^{\mathrm{IP}}(10, 1.8334) < 0.055$ for Gosset's
sleep data. -/
theorem gossetSleep_B01IP_bounds : (0.053 : ℝ) < unknownVarB01IP gossetSleepN gossetSleepX ∧
    unknownVarB01IP gossetSleepN gossetSleepX < (0.055 : ℝ) := by
  rw [unknownVarB01IP_of_ne_zero gossetSleepN (by norm_num [gossetSleepX]), gosset_pow5]
  have hsqrt20 : √(2 * (gossetSleepN : ℝ)) = 2 * √5 := by
    rw [gossetSleepN, show 2 * ((10 : ℕ) : ℝ) = 4 * 5 by norm_num, sqrt_mul (by norm_num),
      sqrt_four_eq]
  obtain ⟨hexp_lo, hexp_hi⟩ := gosset_exp_neg_x_bounds
  rw [gossetSleepX] at hexp_lo hexp_hi; rw [hsqrt20, gossetSleepX]
  have hden_lo : (0.8399 : ℝ) < 1 - exp (-1.8334) := by linarith
  have hden_hi : 1 - exp (-1.8334) < (0.8403 : ℝ) := by linarith
  have hfrac_lo := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1.8334) (by linarith) hden_hi
  have hfrac_hi := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1.8334) (by linarith) hden_lo
  have h1 : (4.472 : ℝ) < 2 * √5 := by linarith [sqrt_five_gt]
  have h2 : 2 * √5 < (4.474 : ℝ) := by linarith [sqrt_five_lt]
  refine ⟨?_, ?_⟩
  · have hm1 := mul_lt_mul_of_pos_right h1 (by norm_num : (0 : ℝ) < (2.8334 : ℝ)⁻¹ ^ 5)
    have hm2 := mul_lt_mul' hm1.le hfrac_lo (by norm_num) (by positivity)
    linarith [show (0.053 : ℝ) < (4.472 * (2.8334 : ℝ)⁻¹ ^ 5) * (1.8334 / 0.8403) by norm_num]
  · have hm1 := mul_lt_mul_of_pos_right h2 (by norm_num : (0 : ℝ) < (2.8334 : ℝ)⁻¹ ^ 5)
    have hm2 := mul_lt_mul' hm1.le hfrac_hi (by positivity) (by norm_num)
    linarith [show (4.474 * (2.8334 : ℝ)⁻¹ ^ 5) * (1.8334 / 0.8399) < (0.055 : ℝ) by norm_num]

/-- Comparison $2 B_{01}^{\mathrm{LF}} < B_{01}^{\mathrm{IP}}$ on Gosset's sleep data. -/
theorem gossetSleep_two_mul_B01LF_lt_B01IP :
    2 * unknownVarLBT 0 gossetSleepSample < unknownVarB01IP gossetSleepN gossetSleepX ∧
      2 * unknownVarB01LF gossetSleepN gossetSleepX <
        unknownVarB01IP gossetSleepN gossetSleepX :=
  ⟨by linarith [gossetSleep_B01LF_ss_bounds.2, gossetSleep_B01IP_bounds.1],
   two_mul_unknownVarB01LF_lt_unknownVarB01IP (by decide : 1 ≤ gossetSleepN)
     (by norm_num [gossetSleepX])⟩

end Papers.arxiv_2607_10035

end
