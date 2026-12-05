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

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Normal Mean Hypothesis Testing with Known Variance

This module formalizes the normal mean hypothesis test with known variance $\sigma_0^2 > 0$,
comparing $H_0 : \mu = \mu_0$ against $H_1 : \mu \neq \mu_0$ under the flat improper prior
$\pi^N(\mu) = 1$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_10035.normalMeanKnownVarSampleMean`: sample mean $\bar y$ of $n$
  observations.
* `Papers.arxiv_2607_10035.normalMeanKnownVarSS`: centered sum of squares
  $S_1^2 = \sum_{i=1}^n (y_i - \bar y)^2$.
* `Papers.arxiv_2607_10035.normalMeanKnownVarLik`: normal joint likelihood $f(y \mid \mu)$
  for $n$ independent $N(\mu, \sigma_0^2)$ observations.
* `Papers.arxiv_2607_10035.normalMeanKnownVarSingleB01N`: single-observation minimal-training
  Bayes factor $B_{01}^N(y^*)$ and its supremum $(\sqrt{2\pi}\sigma_0)^{-1}$ attained uniquely at
  $y^* = \mu_0$.
* `Papers.arxiv_2607_10035.normalMeanKnownVarM1N` and
  `Papers.arxiv_2607_10035.normalMeanKnownVarB10N`: full-sample marginal $m_1^N(y)$ and
  improper-prior Bayes factor $B_{10}^N(y)$.
* `Papers.arxiv_2607_10035.normalMeanKnownVarUBT` and
  `Papers.arxiv_2607_10035.normalMeanKnownVarLBT`: theoretical upper bound $UB_T(y)$ on
  $B_{10}$ and lower bound $LB_T(y)$ on $B_{01}$, expressed via the $z$-statistic
  $z = \sqrt{n}(\bar y - \mu_0)/\sigma_0$.
* `Papers.arxiv_2607_10035.normalMeanKnownVarLFPrior`,
  `Papers.arxiv_2607_10035.normalMeanKnownVarM1LF`,
  `Papers.arxiv_2607_10035.normalMeanKnownVarB10LF`, and
  `Papers.arxiv_2607_10035.normalMeanKnownVarB01LF`: Least Favorable (LF) intrinsic prior
  $\pi_1^{\mathrm{LF}}(\mu) = N(\mu_0, \sigma_0^2)$, marginal $m_1^{\mathrm{LF}}(y)$, and LF Bayes
  factors $B_{10}^{\mathrm{LF}}(y)$ and $B_{01}^{\mathrm{LF}}(z)$.
* `Papers.arxiv_2607_10035.normalMeanKnownVarB01IP` and
  `Papers.arxiv_2607_10035.tendsto_normalMeanKnownVarB01IP_div_B01LF`: intrinsic prior Bayes
  factor $B_{01}^{\mathrm{IP}}(z)$ and asymptotic limit
  $B_{01}^{\mathrm{IP}}(z) / B_{01}^{\mathrm{LF}}(z) \to \sqrt{2}$ as $n \to \infty$.
* `Papers.arxiv_2607_10035.expandedSample` and
  `Papers.arxiv_2607_10035.normalMeanKnownVarB10N_expandedSample_mul_singleB01N`: expanded-sample
  identity $B_{10}^N(y, \mu_0) \cdot B_{01}^N(\mu_0) = B_{10}^{\mathrm{LF}}(y)$.

## Source correspondence

* Section 2.2 (`sn-article.tex`, lines 434–490): minimal training sample Bayes factor, supremum
  at $y^* = \mu_0$, full-sample marginal, and theoretical bounds $UB_T$, $LB_T$.
* Section 3.3 (`sn-article.tex`, lines 932–1030): Least Favorable intrinsic prior $N(\mu_0,
  \sigma_0^2)$, completing-the-square marginal $m_1^{\mathrm{LF}}(y)$, $B_{10}^{\mathrm{LF}}$,
  $B_{01}^{\mathrm{LF}}$, intrinsic prior Bayes factor $B_{01}^{\mathrm{IP}}$, and the $\sqrt{2}$
  asymptotic ratio proposition.
* Section 4.1 (`sn-article.tex`, lines 1481–1499): expanded-sample verification
  $B_{10}^N(y, \mu_0) B_{01}^N(\mu_0) = B_{10}^{\mathrm{LF}}(y)$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology NNReal BigOperators

namespace Papers.arxiv_2607_10035

/-! ### Variance Helper and Sample Statistics -/

/-- The known variance $\sigma_0^2$ packaged as a nonnegative real `ℝ≥0` for compatibility with
`ProbabilityTheory.gaussianPDFReal`. -/
noncomputable def normalVarNNReal (σ0 : ℝ) : ℝ≥0 :=
  ⟨σ0 ^ 2, by exact sq_nonneg σ0⟩

theorem normalVarNNReal_def (σ0 : ℝ) :
    normalVarNNReal σ0 = ⟨σ0 ^ 2, by exact sq_nonneg σ0⟩ := rfl

@[simp, grind =]
theorem coe_normalVarNNReal (σ0 : ℝ) :
    ((normalVarNNReal σ0 : ℝ≥0) : ℝ) = σ0 ^ 2 := rfl

theorem normalVarNNReal_ne_zero {σ0 : ℝ} (hσ : 0 < σ0) :
    normalVarNNReal σ0 ≠ 0 := by
  intro h
  have h0 : ((normalVarNNReal σ0 : ℝ≥0) : ℝ) = 0 := by rw [h, NNReal.coe_zero]
  simp only [coe_normalVarNNReal, sq_eq_zero_iff] at h0
  linarith

/-- Sample mean $\bar y = \frac{1}{n} \sum_{i=1}^n y_i$ of $n$ real observations. -/
noncomputable def normalMeanKnownVarSampleMean (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  (∑ i, y i) / (n : ℝ)

theorem normalMeanKnownVarSampleMean_def (n : ℕ) (y : Fin n → ℝ) :
    normalMeanKnownVarSampleMean n y = (∑ i, y i) / (n : ℝ) := rfl

/-- Centered sum of squares $S_1^2 = \sum_{i=1}^n (y_i - \bar y)^2$. -/
noncomputable def normalMeanKnownVarSS (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, (y i - normalMeanKnownVarSampleMean n y) ^ 2

theorem normalMeanKnownVarSS_def (n : ℕ) (y : Fin n → ℝ) :
    normalMeanKnownVarSS n y = ∑ i, (y i - normalMeanKnownVarSampleMean n y) ^ 2 := rfl

theorem normalMeanKnownVarSS_nonneg (n : ℕ) (y : Fin n → ℝ) :
    0 ≤ normalMeanKnownVarSS n y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Standardized $z$-statistic $z = \sqrt{n} (\bar y - \mu_0) / \sigma_0$ for testing
$H_0 : \mu = \mu_0$ with known standard deviation $\sigma_0$. -/
noncomputable def normalMeanKnownVarZStat (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  √(n : ℝ) * (normalMeanKnownVarSampleMean n y - μ0) / σ0

theorem normalMeanKnownVarZStat_def (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) :
    normalMeanKnownVarZStat n μ0 σ0 y =
      √(n : ℝ) * (normalMeanKnownVarSampleMean n y - μ0) / σ0 := rfl

/-- Orthogonal decomposition of the sum of squared deviations around an arbitrary parameter $\mu$:
$\sum_{i=1}^n (y_i - \mu)^2 = S_1^2 + n (\bar y - \mu)^2$ for $n \ge 1$. -/
theorem sum_sq_sub_eq_ss_add_mul_sq {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (μ : ℝ) :
    ∑ i, (y i - μ) ^ 2 =
      normalMeanKnownVarSS n y + (n : ℝ) * (normalMeanKnownVarSampleMean n y - μ) ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set ybar := normalMeanKnownVarSampleMean n y
  have hsum_sub : ∑ i : Fin n, (y i - ybar) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ybar, normalMeanKnownVarSampleMean]
    rw [mul_div_cancel₀ _ hnR, sub_self]
  have hpoint : ∀ i : Fin n,
      (y i - μ) ^ 2 =
        (y i - ybar) ^ 2 + 2 * (ybar - μ) * (y i - ybar) + (ybar - μ) ^ 2 := by
    intro i
    ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sub, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

/-! ### Joint Normal Likelihood and Connection to `gaussianPDFReal` -/

/-- Joint normal likelihood
$f(y \mid \mu) = ((\sqrt{2\pi}\sigma_0)^{-1})^n \exp(-(\sum_{i=1}^n (y_i - \mu)^2) / (2\sigma_0^2))$
for $n$ independent $N(\mu, \sigma_0^2)$ observations. -/
noncomputable def normalMeanKnownVarLik (n : ℕ) (μ σ0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  ((√(2 * π) * σ0)⁻¹) ^ n * exp (-(∑ i, (y i - μ) ^ 2) / (2 * σ0 ^ 2))

theorem normalMeanKnownVarLik_def (n : ℕ) (μ σ0 : ℝ) (y : Fin n → ℝ) :
    normalMeanKnownVarLik n μ σ0 y =
      ((√(2 * π) * σ0)⁻¹) ^ n * exp (-(∑ i, (y i - μ) ^ 2) / (2 * σ0 ^ 2)) := rfl

/-- Pointwise agreement between the single-observation normal density and
`ProbabilityTheory.gaussianPDFReal` when $\sigma_0 > 0$. -/
theorem gaussianPDFReal_normalVar_eq {σ0 : ℝ} (hσ : 0 < σ0) (μ x : ℝ) :
    gaussianPDFReal μ (normalVarNNReal σ0) x =
      (√(2 * π) * σ0)⁻¹ * exp (-(x - μ) ^ 2 / (2 * σ0 ^ 2)) := by
  rw [gaussianPDFReal]
  simp only [coe_normalVarNNReal]
  have hsqrt : √(2 * π * σ0 ^ 2) = √(2 * π) * σ0 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hsqrt]

/-- The $n$-observation normal likelihood equals the product of the $n$ marginal Gaussian densities
`gaussianPDFReal μ (normalVarNNReal σ0) (y i)` when $\sigma_0 > 0$. -/
theorem normalMeanKnownVarLik_eq_prod_gaussianPDFReal (n : ℕ) (μ : ℝ) {σ0 : ℝ} (hσ : 0 < σ0)
    (y : Fin n → ℝ) :
    normalMeanKnownVarLik n μ σ0 y =
      ∏ i, gaussianPDFReal μ (normalVarNNReal σ0) (y i) := by
  simp_rw [gaussianPDFReal_normalVar_eq hσ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  simp only [normalMeanKnownVarLik, neg_div, Finset.sum_neg_distrib, Finset.sum_div]

/-- For a single observation ($n = 1$), `normalMeanKnownVarLik` agrees with `gaussianPDFReal`. -/
theorem normalMeanKnownVarLik_one_eq_gaussianPDFReal (μ : ℝ) {σ0 : ℝ} (hσ : 0 < σ0)
    (y : Fin 1 → ℝ) :
    normalMeanKnownVarLik 1 μ σ0 y = gaussianPDFReal μ (normalVarNNReal σ0) (y 0) := by
  rw [normalMeanKnownVarLik_eq_prod_gaussianPDFReal 1 μ hσ y, Fin.prod_univ_one]

theorem normalMeanKnownVarLik_pos (n : ℕ) (μ : ℝ) {σ0 : ℝ} (hσ : 0 < σ0) (y : Fin n → ℝ) :
    0 < normalMeanKnownVarLik n μ σ0 y := by
  rw [normalMeanKnownVarLik]
  positivity

/-! ### Minimal Training Sample ($n = 1$): Marginals, Bayes Factor, and Supremum -/

/-- Null marginal density $m_0^N(y^*) = \phi_{\mu_0, \sigma_0^2}(y^*)$ for a single minimal
training observation $y^* \in \mathbb{R}$, defined directly via `gaussianPDFReal`. -/
noncomputable def normalMeanKnownVarSingleM0N (μ0 σ0 yStar : ℝ) : ℝ :=
  gaussianPDFReal μ0 (normalVarNNReal σ0) yStar

theorem normalMeanKnownVarSingleM0N_def (μ0 σ0 yStar : ℝ) :
    normalMeanKnownVarSingleM0N μ0 σ0 yStar =
      gaussianPDFReal μ0 (normalVarNNReal σ0) yStar := rfl

@[simp]
theorem normalMeanKnownVarSingleM0N_at_mu0 {σ0 : ℝ} (hσ : 0 < σ0) (μ0 : ℝ) :
    normalMeanKnownVarSingleM0N μ0 σ0 μ0 = (√(2 * π) * σ0)⁻¹ := by
  rw [normalMeanKnownVarSingleM0N, gaussianPDFReal_normalVar_eq hσ]
  simp

/-- Alternative marginal density $m_1^N(y^*) = \int_{-\infty}^{\infty} f(y^* \mid \mu) \, d\mu$
under the improper prior $\pi_1^N(\mu) = 1$ for a single minimal training observation $y^*$. -/
noncomputable def normalMeanKnownVarSingleM1N (σ0 yStar : ℝ) : ℝ :=
  ∫ μ : ℝ, gaussianPDFReal μ (normalVarNNReal σ0) yStar

theorem normalMeanKnownVarSingleM1N_def (σ0 yStar : ℝ) :
    normalMeanKnownVarSingleM1N σ0 yStar =
      ∫ μ : ℝ, gaussianPDFReal μ (normalVarNNReal σ0) yStar := rfl

/-- Gaussian symmetry in the location parameter: $\phi_{\mu, v}(y^*) = \phi_{y^*, v}(\mu)$. -/
private theorem gaussianPDFReal_symm (μ : ℝ) (v : ℝ≥0) (yStar : ℝ) :
    gaussianPDFReal μ v yStar = gaussianPDFReal yStar v μ := by
  rw [gaussianPDFReal, gaussianPDFReal, sub_sq_comm]

/-- Under the flat improper prior $\pi_1^N(\mu) = 1$, a single normal observation has unit
marginal density $m_1^N(y^*) = 1$ for every $y^* \in \mathbb{R}$, proved directly from
`integral_gaussian`. -/
theorem normalMeanKnownVarSingleM1N_eq_one {σ0 : ℝ} (hσ : 0 < σ0) (yStar : ℝ) :
    normalMeanKnownVarSingleM1N σ0 yStar = 1 := by
  rw [normalMeanKnownVarSingleM1N]
  have hfun : (fun μ : ℝ => gaussianPDFReal μ (normalVarNNReal σ0) yStar) =
      fun μ : ℝ => (√(2 * π) * σ0)⁻¹ * exp (-(1 / (2 * σ0 ^ 2)) * (μ - yStar) ^ 2) := by
    ext μ
    rw [gaussianPDFReal_symm, gaussianPDFReal_normalVar_eq hσ]
    congr 2
    ring
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ => exp (-(1 / (2 * σ0 ^ 2)) * u ^ 2)) yStar,
    integral_gaussian]
  have hdiv : π / (1 / (2 * σ0 ^ 2)) = 2 * π * σ0 ^ 2 := by
    field_simp [hσ.ne']
  have hsqrt : √(2 * π * σ0 ^ 2) = √(2 * π) * σ0 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hdiv, hsqrt]
  have hpos : √(2 * π) * σ0 ≠ 0 := by positivity
  exact inv_mul_cancel₀ hpos

/-- Minimal-training Bayes factor $B_{01}^N(y^*) = m_0^N(y^*) / m_1^N(y^*)$ in favor of $H_0$
from a single theoretical training observation $y^* \in \mathbb{R}$. -/
noncomputable def normalMeanKnownVarSingleB01N (μ0 σ0 yStar : ℝ) : ℝ :=
  normalMeanKnownVarSingleM0N μ0 σ0 yStar / normalMeanKnownVarSingleM1N σ0 yStar

theorem normalMeanKnownVarSingleB01N_def (μ0 σ0 yStar : ℝ) :
    normalMeanKnownVarSingleB01N μ0 σ0 yStar =
      normalMeanKnownVarSingleM0N μ0 σ0 yStar / normalMeanKnownVarSingleM1N σ0 yStar := rfl

/-- Closed-form expression for the single-observation Bayes factor:
$B_{01}^N(y^*) = (\sqrt{2\pi}\sigma_0)^{-1} \exp(-(y^* - \mu_0)^2 / (2\sigma_0^2))$. -/
theorem normalMeanKnownVarSingleB01N_eq {σ0 : ℝ} (hσ : 0 < σ0) (μ0 yStar : ℝ) :
    normalMeanKnownVarSingleB01N μ0 σ0 yStar =
      (√(2 * π) * σ0)⁻¹ * exp (-(yStar - μ0) ^ 2 / (2 * σ0 ^ 2)) := by
  rw [normalMeanKnownVarSingleB01N, normalMeanKnownVarSingleM1N_eq_one hσ, div_one,
    normalMeanKnownVarSingleM0N, gaussianPDFReal_normalVar_eq hσ]

@[simp]
theorem normalMeanKnownVarSingleB01N_at_mu0 {σ0 : ℝ} (hσ : 0 < σ0) (μ0 : ℝ) :
    normalMeanKnownVarSingleB01N μ0 σ0 μ0 = (√(2 * π) * σ0)⁻¹ := by
  rw [normalMeanKnownVarSingleB01N_eq hσ]
  simp

/-- Pointwise upper bound on the minimal-training Bayes factor:
$B_{01}^N(y^*) \le (\sqrt{2\pi}\sigma_0)^{-1}$ for all $y^* \in \mathbb{R}$. -/
theorem normalMeanKnownVarSingleB01N_le {σ0 : ℝ} (hσ : 0 < σ0) (μ0 yStar : ℝ) :
    normalMeanKnownVarSingleB01N μ0 σ0 yStar ≤ (√(2 * π) * σ0)⁻¹ := by
  rw [normalMeanKnownVarSingleB01N_eq hσ]
  have hexp : exp (-(yStar - μ0) ^ 2 / (2 * σ0 ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  calc
    (√(2 * π) * σ0)⁻¹ * exp (-(yStar - μ0) ^ 2 / (2 * σ0 ^ 2))
        ≤ (√(2 * π) * σ0)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (√(2 * π) * σ0)⁻¹ := mul_one _

/-- The upper bound $(\sqrt{2\pi}\sigma_0)^{-1}$ on $B_{01}^N(y^*)$ is attained if and only if
the training observation equals $\mu_0$. -/
theorem normalMeanKnownVarSingleB01N_eq_max_iff {σ0 : ℝ} (hσ : 0 < σ0) (μ0 yStar : ℝ) :
    normalMeanKnownVarSingleB01N μ0 σ0 yStar = (√(2 * π) * σ0)⁻¹ ↔ yStar = μ0 := by
  rw [normalMeanKnownVarSingleB01N_eq hσ]
  have hc : (√(2 * π) * σ0)⁻¹ ≠ 0 := by positivity
  have h2σ : (2 * σ0 ^ 2 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have hexp : exp (-(yStar - μ0) ^ 2 / (2 * σ0 ^ 2)) = 1 :=
      mul_left_cancel₀ hc (h.trans (mul_one _).symm)
    rw [Real.exp_eq_one_iff, div_eq_zero_iff] at hexp
    rcases hexp with hnum | hden
    · simp only [neg_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hnum
      exact hnum
    · exact absurd hden h2σ
  · rintro rfl
    simp

theorem bddAbove_range_normalMeanKnownVarSingleB01N {σ0 : ℝ} (hσ : 0 < σ0) (μ0 : ℝ) :
    BddAbove (Set.range (normalMeanKnownVarSingleB01N μ0 σ0)) :=
  ⟨(√(2 * π) * σ0)⁻¹, by
    rintro _ ⟨yStar, rfl⟩
    exact normalMeanKnownVarSingleB01N_le hσ μ0 yStar⟩

/-- Supremum of the minimal-training Bayes factor over all theoretical training observations:
$\sup_{y^* \in \mathbb{R}} B_{01}^N(y^*) = (\sqrt{2\pi}\sigma_0)^{-1}$. -/
theorem iSup_normalMeanKnownVarSingleB01N {σ0 : ℝ} (hσ : 0 < σ0) (μ0 : ℝ) :
    (⨆ yStar : ℝ, normalMeanKnownVarSingleB01N μ0 σ0 yStar) = (√(2 * π) * σ0)⁻¹ := by
  apply le_antisymm
  · exact ciSup_le (normalMeanKnownVarSingleB01N_le hσ μ0)
  · rw [← normalMeanKnownVarSingleB01N_at_mu0 hσ μ0]
    exact le_ciSup (bddAbove_range_normalMeanKnownVarSingleB01N hσ μ0) μ0

/-! ### Full Sample ($n \ge 1$): Marginals, Improper Bayes Factor, and Theoretical Bounds -/

/-- Null marginal likelihood $m_0^N(y) = f(y \mid \mu_0)$ for the full sample $y$ of size $n$. -/
noncomputable def normalMeanKnownVarM0N (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  normalMeanKnownVarLik n μ0 σ0 y

theorem normalMeanKnownVarM0N_def (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) :
    normalMeanKnownVarM0N n μ0 σ0 y = normalMeanKnownVarLik n μ0 σ0 y := rfl

/-- Alternative marginal likelihood $m_1^N(y) = \int_{-\infty}^{\infty} f(y \mid \mu) \, d\mu$
under the flat improper prior $\pi_1^N(\mu) = 1$. -/
noncomputable def normalMeanKnownVarM1N (n : ℕ) (σ0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ μ : ℝ, normalMeanKnownVarLik n μ σ0 y

theorem normalMeanKnownVarM1N_def (n : ℕ) (σ0 : ℝ) (y : Fin n → ℝ) :
    normalMeanKnownVarM1N n σ0 y = ∫ μ : ℝ, normalMeanKnownVarLik n μ σ0 y := rfl

/-- Exact evaluation of the full-sample alternative marginal for $n \ge 1$:
$m_1^N(y) = ((\sqrt{2\pi}\sigma_0)^{-1})^n \exp(-S_1^2 / (2\sigma_0^2)) \sqrt{2\pi}\sigma_0 /
\sqrt{n}$. -/
theorem normalMeanKnownVarM1N_eq {n : ℕ} (hn : 0 < n) {σ0 : ℝ} (hσ : 0 < σ0) (y : Fin n → ℝ) :
    normalMeanKnownVarM1N n σ0 y =
      ((√(2 * π) * σ0)⁻¹) ^ n * exp (-normalMeanKnownVarSS n y / (2 * σ0 ^ 2)) *
        √(2 * π) * σ0 / √(n : ℝ) := by
  rw [normalMeanKnownVarM1N]
  set ybar := normalMeanKnownVarSampleMean n y
  set S1 := normalMeanKnownVarSS n y
  have hfun : (fun μ : ℝ => normalMeanKnownVarLik n μ σ0 y) =
      fun μ : ℝ =>
        (((√(2 * π) * σ0)⁻¹) ^ n * exp (-S1 / (2 * σ0 ^ 2))) *
          exp (-((n : ℝ) / (2 * σ0 ^ 2)) * (μ - ybar) ^ 2) := by
    ext μ
    rw [normalMeanKnownVarLik, sum_sq_sub_eq_ss_add_mul_sq hn y μ]
    have hexp :
        -(S1 + (n : ℝ) * (ybar - μ) ^ 2) / (2 * σ0 ^ 2) =
          -S1 / (2 * σ0 ^ 2) + -((n : ℝ) / (2 * σ0 ^ 2)) * (μ - ybar) ^ 2 := by
      ring
    rw [hexp, Real.exp_add, ← mul_assoc]
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ => exp (-((n : ℝ) / (2 * σ0 ^ 2)) * u ^ 2)) ybar,
    integral_gaussian]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv : π / ((n : ℝ) / (2 * σ0 ^ 2)) = (2 * π * σ0 ^ 2) / (n : ℝ) := by
    field_simp [hσ.ne', hnR.ne']
  have hsqrt : √(2 * π * σ0 ^ 2) = √(2 * π) * σ0 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hdiv, Real.sqrt_div (by positivity), hsqrt]
  ring

/-- Full-sample improper-prior Bayes factor $B_{10}^N(y) = m_1^N(y) / m_0^N(y)$ in favor of
$H_1$. -/
noncomputable def normalMeanKnownVarB10N (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  normalMeanKnownVarM1N n σ0 y / normalMeanKnownVarM0N n μ0 σ0 y

theorem normalMeanKnownVarB10N_def (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) :
    normalMeanKnownVarB10N n μ0 σ0 y =
      normalMeanKnownVarM1N n σ0 y / normalMeanKnownVarM0N n μ0 σ0 y := rfl

/-- Full-sample improper-prior Bayes factor $B_{01}^N(y) = m_0^N(y) / m_1^N(y)$ in favor of
$H_0$. -/
noncomputable def normalMeanKnownVarB01N (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  normalMeanKnownVarM0N n μ0 σ0 y / normalMeanKnownVarM1N n σ0 y

theorem normalMeanKnownVarB01N_def (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) :
    normalMeanKnownVarB01N n μ0 σ0 y =
      normalMeanKnownVarM0N n μ0 σ0 y / normalMeanKnownVarM1N n σ0 y := rfl

/-- Closed-form expression for $B_{10}^N(y)$ for $n \ge 1$:
$B_{10}^N(y) = \sqrt{2\pi}(\sigma_0 / \sqrt{n}) \exp(n (\bar y - \mu_0)^2 / (2\sigma_0^2))$. -/
theorem normalMeanKnownVarB10N_eq {n : ℕ} (hn : 0 < n) (μ0 : ℝ) {σ0 : ℝ} (hσ : 0 < σ0)
    (y : Fin n → ℝ) :
    normalMeanKnownVarB10N n μ0 σ0 y =
      √(2 * π) * (σ0 / √(n : ℝ)) *
        exp ((n : ℝ) * (normalMeanKnownVarSampleMean n y - μ0) ^ 2 / (2 * σ0 ^ 2)) := by
  rw [normalMeanKnownVarB10N, normalMeanKnownVarM1N_eq hn hσ y, normalMeanKnownVarM0N,
    normalMeanKnownVarLik, sum_sq_sub_eq_ss_add_mul_sq hn y μ0]
  set S1 := normalMeanKnownVarSS n y
  set Δ := normalMeanKnownVarSampleMean n y - μ0
  have hsplit :
      -(S1 + (n : ℝ) * Δ ^ 2) / (2 * σ0 ^ 2) =
        -S1 / (2 * σ0 ^ 2) + -((n : ℝ) * Δ ^ 2 / (2 * σ0 ^ 2)) := by
    ring
  rw [hsplit, Real.exp_add, Real.exp_neg]
  have hc : ((√(2 * π) * σ0)⁻¹) ^ n ≠ 0 := by positivity
  have hs : exp (-S1 / (2 * σ0 ^ 2)) ≠ 0 := Real.exp_ne_zero _
  have hd : exp ((n : ℝ) * Δ ^ 2 / (2 * σ0 ^ 2)) ≠ 0 := Real.exp_ne_zero _
  have hn0 : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  field_simp [hc, hs, hd, hn0]

/-- Closed-form expression for $B_{01}^N(y)$ for $n \ge 1$:
$B_{01}^N(y) = (\sqrt{n} / (\sqrt{2\pi}\sigma_0)) \exp(-n (\bar y - \mu_0)^2 /
(2\sigma_0^2))$. -/
theorem normalMeanKnownVarB01N_eq {n : ℕ} (hn : 0 < n) (μ0 : ℝ) {σ0 : ℝ} (hσ : 0 < σ0)
    (y : Fin n → ℝ) :
    normalMeanKnownVarB01N n μ0 σ0 y =
      (√(n : ℝ) / (√(2 * π) * σ0)) *
        exp (-(n : ℝ) * (normalMeanKnownVarSampleMean n y - μ0) ^ 2 / (2 * σ0 ^ 2)) := by
  have hinv : normalMeanKnownVarB01N n μ0 σ0 y = (normalMeanKnownVarB10N n μ0 σ0 y)⁻¹ := by
    rw [normalMeanKnownVarB01N, normalMeanKnownVarB10N, inv_div]
  rw [hinv, normalMeanKnownVarB10N_eq hn μ0 hσ y]
  have hexp :
      exp (-(n : ℝ) * (normalMeanKnownVarSampleMean n y - μ0) ^ 2 / (2 * σ0 ^ 2)) =
        (exp ((n : ℝ) * (normalMeanKnownVarSampleMean n y - μ0) ^ 2 / (2 * σ0 ^ 2)))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hexp]
  have h1 : √(2 * π) ≠ 0 := by positivity
  have h2 : σ0 ≠ 0 := hσ.ne'
  have h3 : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  have h4 : exp ((n : ℝ) * (normalMeanKnownVarSampleMean n y - μ0) ^ 2 / (2 * σ0 ^ 2)) ≠ 0 :=
    Real.exp_ne_zero _
  field_simp [h1, h2, h3, h4]

/-- Theoretical upper bound $UB_T(y) = B_{10}^N(y) \cdot \sup_{y^*} B_{01}^N(y^*)$ on the
intrinsic Bayes factor $B_{10}$. -/
noncomputable def normalMeanKnownVarUBT (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  normalMeanKnownVarB10N n μ0 σ0 y * ⨆ yStar : ℝ, normalMeanKnownVarSingleB01N μ0 σ0 yStar

theorem normalMeanKnownVarUBT_def (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) :
    normalMeanKnownVarUBT n μ0 σ0 y =
      normalMeanKnownVarB10N n μ0 σ0 y *
        ⨆ yStar : ℝ, normalMeanKnownVarSingleB01N μ0 σ0 yStar := rfl

/-- Theoretical lower bound $LB_T(y) = (UB_T(y))^{-1}$ on the intrinsic Bayes factor $B_{01}$ in
favor of $H_0$. -/
noncomputable def normalMeanKnownVarLBT (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  (normalMeanKnownVarUBT n μ0 σ0 y)⁻¹

theorem normalMeanKnownVarLBT_def (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) :
    normalMeanKnownVarLBT n μ0 σ0 y = (normalMeanKnownVarUBT n μ0 σ0 y)⁻¹ := rfl

/-- Algebraic relation $z^2 / 2 = n (\bar y - \mu_0)^2 / (2\sigma_0^2)$ for the standardized
$z$-statistic when $n \ge 0$ and $\sigma_0 \neq 0$. -/
theorem normalMeanKnownVarZStat_sq_div_two (n : ℕ) (μ0 : ℝ) {σ0 : ℝ} (hσ : σ0 ≠ 0)
    (y : Fin n → ℝ) :
    (normalMeanKnownVarZStat n μ0 σ0 y) ^ 2 / 2 =
      (n : ℝ) * (normalMeanKnownVarSampleMean n y - μ0) ^ 2 / (2 * σ0 ^ 2) := by
  rw [normalMeanKnownVarZStat, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp [hσ]

/-- The theoretical upper bound $UB_T(y)$ equals $B_{10}^N(y) (\sqrt{2\pi}\sigma_0)^{-1}$ and
simplifies to $(\sqrt{n})^{-1} \exp(z^2 / 2)$ where $z = \sqrt{n}(\bar y - \mu_0)/\sigma_0$. -/
theorem normalMeanKnownVarUBT_eq {n : ℕ} (hn : 0 < n) (μ0 : ℝ) {σ0 : ℝ} (hσ : 0 < σ0)
    (y : Fin n → ℝ) :
    normalMeanKnownVarUBT n μ0 σ0 y =
      (√(n : ℝ))⁻¹ * exp ((normalMeanKnownVarZStat n μ0 σ0 y) ^ 2 / 2) := by
  rw [normalMeanKnownVarUBT, iSup_normalMeanKnownVarSingleB01N hσ μ0,
    normalMeanKnownVarB10N_eq hn μ0 hσ y, ← normalMeanKnownVarZStat_sq_div_two n μ0 hσ.ne' y]
  have h1 : √(2 * π) ≠ 0 := by positivity
  have h2 : σ0 ≠ 0 := hσ.ne'
  have h3 : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  field_simp [h1, h2, h3]

/-- Equivalent factored expression $UB_T(y) = B_{10}^N(y) \cdot (\sqrt{2\pi}\sigma_0)^{-1}$. -/
theorem normalMeanKnownVarUBT_eq_mul_inv (n : ℕ) (μ0 : ℝ) {σ0 : ℝ} (hσ : 0 < σ0)
    (y : Fin n → ℝ) :
    normalMeanKnownVarUBT n μ0 σ0 y =
      normalMeanKnownVarB10N n μ0 σ0 y * (√(2 * π) * σ0)⁻¹ := by
  rw [normalMeanKnownVarUBT, iSup_normalMeanKnownVarSingleB01N hσ μ0]

/-- The theoretical lower bound $LB_T(y)$ on $B_{01}$ simplifies in terms of the $z$-statistic to
$LB_T(y) = \sqrt{n} \exp(-z^2 / 2)$. -/
theorem normalMeanKnownVarLBT_eq {n : ℕ} (hn : 0 < n) (μ0 : ℝ) {σ0 : ℝ} (hσ : 0 < σ0)
    (y : Fin n → ℝ) :
    normalMeanKnownVarLBT n μ0 σ0 y =
      √(n : ℝ) * exp (-(normalMeanKnownVarZStat n μ0 σ0 y) ^ 2 / 2) := by
  rw [normalMeanKnownVarLBT, normalMeanKnownVarUBT_eq hn μ0 hσ y, mul_inv, inv_inv,
    ← Real.exp_neg]
  congr 2
  ring

/-! ### Least Favorable Intrinsic Prior, Marginals, and Asymptotics -/

/-- Least Favorable (LF) intrinsic prior under $H_1$, defined as the posterior density
$\pi_1^{\mathrm{LF}}(\mu) = f(y^s \mid \mu) \pi_1^N(\mu) / m_1^N(y^s)$ given the extremal
training observation $y^s = \mu_0$. -/
noncomputable def normalMeanKnownVarLFPrior (μ0 σ0 μ : ℝ) : ℝ :=
  gaussianPDFReal μ (normalVarNNReal σ0) μ0 / normalMeanKnownVarSingleM1N σ0 μ0

theorem normalMeanKnownVarLFPrior_def (μ0 σ0 μ : ℝ) :
    normalMeanKnownVarLFPrior μ0 σ0 μ =
      gaussianPDFReal μ (normalVarNNReal σ0) μ0 / normalMeanKnownVarSingleM1N σ0 μ0 := rfl

/-- The Least Favorable intrinsic prior $\pi_1^{\mathrm{LF}}(\mu)$ equals the Gaussian density
`gaussianPDFReal μ0 (normalVarNNReal σ0) μ`, i.e., $N(\mu_0, \sigma_0^2)$. -/
theorem normalMeanKnownVarLFPrior_eq_gaussianPDFReal {σ0 : ℝ} (hσ : 0 < σ0) (μ0 μ : ℝ) :
    normalMeanKnownVarLFPrior μ0 σ0 μ = gaussianPDFReal μ0 (normalVarNNReal σ0) μ := by
  rw [normalMeanKnownVarLFPrior, normalMeanKnownVarSingleM1N_eq_one hσ, div_one,
    gaussianPDFReal_symm]

/-- Explicit exponential density formula for $\pi_1^{\mathrm{LF}}(\mu)$:
$\pi_1^{\mathrm{LF}}(\mu) = (\sqrt{2\pi}\sigma_0)^{-1} \exp(-(\mu - \mu_0)^2 / (2\sigma_0^2))$. -/
theorem normalMeanKnownVarLFPrior_eq {σ0 : ℝ} (hσ : 0 < σ0) (μ0 μ : ℝ) :
    normalMeanKnownVarLFPrior μ0 σ0 μ =
      (√(2 * π) * σ0)⁻¹ * exp (-(μ - μ0) ^ 2 / (2 * σ0 ^ 2)) := by
  rw [normalMeanKnownVarLFPrior_eq_gaussianPDFReal hσ, gaussianPDFReal_normalVar_eq hσ]

/-- The Least Favorable intrinsic prior $\pi_1^{\mathrm{LF}}$ is a proper probability density on
$\mathbb{R}$: it is everywhere nonnegative and integrates to $1$. -/
theorem integral_normalMeanKnownVarLFPrior_eq_one {σ0 : ℝ} (hσ : 0 < σ0) (μ0 : ℝ) :
    ∫ μ : ℝ, normalMeanKnownVarLFPrior μ0 σ0 μ = 1 := by
  simp_rw [normalMeanKnownVarLFPrior_eq_gaussianPDFReal hσ]
  exact integral_gaussianPDFReal_eq_one μ0 (normalVarNNReal_ne_zero hσ)

/-- Completing-the-square identity for the Least Favorable marginal exponent:
$S_1^2 + n(\bar y - \mu)^2 + (\mu - \mu_0)^2 = S_1^2 + \frac{n}{n+1}\Delta^2 + (n+1)(\mu - \mu^*)^2$
where $\Delta = \bar y - \mu_0$ and $\mu^* = \frac{n \bar y + \mu_0}{n + 1}$. -/
theorem normalMeanKnownVar_complete_square (n : ℕ) (S1 ybar μ0 μ : ℝ) :
    S1 + (n : ℝ) * (ybar - μ) ^ 2 + (μ - μ0) ^ 2 =
      S1 + ((n : ℝ) / ((n : ℝ) + 1)) * (ybar - μ0) ^ 2 +
        ((n : ℝ) + 1) * (μ - ((n : ℝ) * ybar + μ0) / ((n : ℝ) + 1)) ^ 2 := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn1]
  ring

/-- Least Favorable marginal density $m_1^{\mathrm{LF}}(y) = \int_{-\infty}^{\infty}
f(y \mid \mu) \pi_1^{\mathrm{LF}}(\mu) \, d\mu$ under $H_1$. -/
noncomputable def normalMeanKnownVarM1LF (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ μ : ℝ, normalMeanKnownVarLik n μ σ0 y * normalMeanKnownVarLFPrior μ0 σ0 μ

theorem normalMeanKnownVarM1LF_def (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) :
    normalMeanKnownVarM1LF n μ0 σ0 y =
      ∫ μ : ℝ, normalMeanKnownVarLik n μ σ0 y * normalMeanKnownVarLFPrior μ0 σ0 μ := rfl

/-- Exact closed-form evaluation of the Least Favorable marginal $m_1^{\mathrm{LF}}(y)$ for
$n \ge 1$ via completing the square:
$m_1^{\mathrm{LF}}(y) = ((\sqrt{2\pi}\sigma_0)^{-1})^n (\sqrt{n+1})^{-1}
\exp(-S_1^2 / (2\sigma_0^2) - n (\bar y - \mu_0)^2 / (2\sigma_0^2 (n + 1)))$. -/
theorem normalMeanKnownVarM1LF_eq {n : ℕ} (hn : 0 < n) (μ0 : ℝ) {σ0 : ℝ} (hσ : 0 < σ0)
    (y : Fin n → ℝ) :
    normalMeanKnownVarM1LF n μ0 σ0 y =
      ((√(2 * π) * σ0)⁻¹) ^ n * (√((n : ℝ) + 1))⁻¹ *
        exp (-normalMeanKnownVarSS n y / (2 * σ0 ^ 2) -
          (n : ℝ) * (normalMeanKnownVarSampleMean n y - μ0) ^ 2 /
            (2 * σ0 ^ 2 * ((n : ℝ) + 1))) := by
  rw [normalMeanKnownVarM1LF]
  set ybar := normalMeanKnownVarSampleMean n y
  set S1 := normalMeanKnownVarSS n y
  set Δ := ybar - μ0
  set μStar := ((n : ℝ) * ybar + μ0) / ((n : ℝ) + 1)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfun :
      (fun μ : ℝ => normalMeanKnownVarLik n μ σ0 y * normalMeanKnownVarLFPrior μ0 σ0 μ) =
        fun μ : ℝ =>
          (((√(2 * π) * σ0)⁻¹) ^ (n + 1) *
            exp (-S1 / (2 * σ0 ^ 2) - (n : ℝ) * Δ ^ 2 / (2 * σ0 ^ 2 * ((n : ℝ) + 1)))) *
            exp (-(((n : ℝ) + 1) / (2 * σ0 ^ 2)) * (μ - μStar) ^ 2) := by
    ext μ
    rw [normalMeanKnownVarLik, normalMeanKnownVarLFPrior_eq hσ,
      sum_sq_sub_eq_ss_add_mul_sq hn y μ]
    have hmul :
        ((√(2 * π) * σ0)⁻¹) ^ n * exp (-(S1 + (n : ℝ) * (ybar - μ) ^ 2) / (2 * σ0 ^ 2)) *
            ((√(2 * π) * σ0)⁻¹ * exp (-(μ - μ0) ^ 2 / (2 * σ0 ^ 2))) =
          ((√(2 * π) * σ0)⁻¹) ^ (n + 1) *
            exp (-(S1 + (n : ℝ) * (ybar - μ) ^ 2 + (μ - μ0) ^ 2) / (2 * σ0 ^ 2)) := by
      have harg :
          -(S1 + (n : ℝ) * (ybar - μ) ^ 2 + (μ - μ0) ^ 2) / (2 * σ0 ^ 2) =
            -(S1 + (n : ℝ) * (ybar - μ) ^ 2) / (2 * σ0 ^ 2) + -(μ - μ0) ^ 2 / (2 * σ0 ^ 2) := by
        ring
      rw [harg, Real.exp_add, pow_succ ((√(2 * π) * σ0)⁻¹) n]
      ring
    rw [hmul, normalMeanKnownVar_complete_square n S1 ybar μ0 μ]
    have hexp :
        -(S1 + (n : ℝ) / ((n : ℝ) + 1) * Δ ^ 2 + ((n : ℝ) + 1) * (μ - μStar) ^ 2) /
            (2 * σ0 ^ 2) =
          (-S1 / (2 * σ0 ^ 2) - (n : ℝ) * Δ ^ 2 / (2 * σ0 ^ 2 * ((n : ℝ) + 1))) +
            -(((n : ℝ) + 1) / (2 * σ0 ^ 2)) * (μ - μStar) ^ 2 := by
      have hσ0 : σ0 ≠ 0 := hσ.ne'
      field_simp [hn1_pos.ne', hσ0]
      ring
    rw [hexp, Real.exp_add, ← mul_assoc]
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self
      (fun u : ℝ => exp (-(((n : ℝ) + 1) / (2 * σ0 ^ 2)) * u ^ 2)) μStar,
    integral_gaussian]
  have hdiv : π / (((n : ℝ) + 1) / (2 * σ0 ^ 2)) = (2 * π * σ0 ^ 2) / ((n : ℝ) + 1) := by
    field_simp [hσ.ne', hn1_pos.ne']
  have hsqrt : √(2 * π * σ0 ^ 2) = √(2 * π) * σ0 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hdiv, Real.sqrt_div (by positivity), hsqrt, pow_succ]
  have hc : √(2 * π) * σ0 ≠ 0 := by positivity
  have hsqrt_n1 : √((n : ℝ) + 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hn1_pos
  field_simp [hc, hsqrt_n1]

/-- Least Favorable Bayes factor $B_{10}^{\mathrm{LF}}(y) = m_1^{\mathrm{LF}}(y) / m_0^N(y)$ in
favor of $H_1$. -/
noncomputable def normalMeanKnownVarB10LF (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  normalMeanKnownVarM1LF n μ0 σ0 y / normalMeanKnownVarM0N n μ0 σ0 y

theorem normalMeanKnownVarB10LF_def (n : ℕ) (μ0 σ0 : ℝ) (y : Fin n → ℝ) :
    normalMeanKnownVarB10LF n μ0 σ0 y =
      normalMeanKnownVarM1LF n μ0 σ0 y / normalMeanKnownVarM0N n μ0 σ0 y := rfl

/-- Closed-form expression for the Least Favorable Bayes factor $B_{10}^{\mathrm{LF}}(y)$:
$B_{10}^{\mathrm{LF}}(y) = (\sqrt{n+1})^{-1} \exp(n^2 (\bar y - \mu_0)^2 /
(2\sigma_0^2 (n + 1)))$. -/
theorem normalMeanKnownVarB10LF_eq {n : ℕ} (hn : 0 < n) (μ0 : ℝ) {σ0 : ℝ} (hσ : 0 < σ0)
    (y : Fin n → ℝ) :
    normalMeanKnownVarB10LF n μ0 σ0 y =
      (√((n : ℝ) + 1))⁻¹ *
        exp ((n : ℝ) ^ 2 * (normalMeanKnownVarSampleMean n y - μ0) ^ 2 /
          (2 * σ0 ^ 2 * ((n : ℝ) + 1))) := by
  rw [normalMeanKnownVarB10LF, normalMeanKnownVarM1LF_eq hn μ0 hσ y, normalMeanKnownVarM0N,
    normalMeanKnownVarLik, sum_sq_sub_eq_ss_add_mul_sq hn y μ0]
  set S1 := normalMeanKnownVarSS n y
  set Δ := normalMeanKnownVarSampleMean n y - μ0
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnum :
      -S1 / (2 * σ0 ^ 2) - (n : ℝ) * Δ ^ 2 / (2 * σ0 ^ 2 * ((n : ℝ) + 1)) =
        -(S1 + (n : ℝ) * Δ ^ 2) / (2 * σ0 ^ 2) +
          (n : ℝ) ^ 2 * Δ ^ 2 / (2 * σ0 ^ 2 * ((n : ℝ) + 1)) := by
    field_simp [hσ.ne', hn1_pos.ne']
    ring
  rw [hnum, Real.exp_add]
  have hc : ((√(2 * π) * σ0)⁻¹) ^ n ≠ 0 := by positivity
  have he : exp (-(S1 + (n : ℝ) * Δ ^ 2) / (2 * σ0 ^ 2)) ≠ 0 := Real.exp_ne_zero _
  field_simp [hc, he]

/-- Least Favorable Bayes factor $B_{01}^{\mathrm{LF}}(z) = \sqrt{n + 1} \exp(-\frac{n}{n + 1}
\frac{z^2}{2})$ in favor of $H_0$, parametrized by the standardized $z$-statistic. -/
noncomputable def normalMeanKnownVarB01LF (n : ℕ) (z : ℝ) : ℝ :=
  √((n : ℝ) + 1) * exp (-((n : ℝ) / ((n : ℝ) + 1)) * (z ^ 2 / 2))

theorem normalMeanKnownVarB01LF_def (n : ℕ) (z : ℝ) :
    normalMeanKnownVarB01LF n z =
      √((n : ℝ) + 1) * exp (-((n : ℝ) / ((n : ℝ) + 1)) * (z ^ 2 / 2)) := rfl

@[simp]
theorem normalMeanKnownVarB01LF_pos (n : ℕ) (z : ℝ) :
    0 < normalMeanKnownVarB01LF n z := by
  rw [normalMeanKnownVarB01LF]
  positivity

/-- Reciprocal equivalence between $B_{10}^{\mathrm{LF}}(y)$ and $B_{01}^{\mathrm{LF}}(z)$ where
$z = \sqrt{n}(\bar y - \mu_0)/\sigma_0$:
$m_0^N(y) / m_1^{\mathrm{LF}}(y) = (B_{10}^{\mathrm{LF}}(y))^{-1} = B_{01}^{\mathrm{LF}}(z)$. -/
theorem normalMeanKnownVarB10LF_inv_eq_B01LF {n : ℕ} (hn : 0 < n) (μ0 : ℝ) {σ0 : ℝ}
    (hσ : 0 < σ0) (y : Fin n → ℝ) :
    (normalMeanKnownVarB10LF n μ0 σ0 y)⁻¹ =
      normalMeanKnownVarB01LF n (normalMeanKnownVarZStat n μ0 σ0 y) := by
  rw [normalMeanKnownVarB10LF_eq hn μ0 hσ y, normalMeanKnownVarB01LF, mul_inv, inv_inv,
    ← Real.exp_neg, normalMeanKnownVarZStat_sq_div_two n μ0 hσ.ne' y]
  congr 2
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hσ.ne', hn1]

/-- Intrinsic prior Bayes factor $B_{01}^{\mathrm{IP}}(z) = \sqrt{2n + 1}
\exp(-\frac{2n}{2n + 1} \frac{z^2}{2})$ in favor of $H_0$ from Berger and Pericchi (1996). -/
noncomputable def normalMeanKnownVarB01IP (n : ℕ) (z : ℝ) : ℝ :=
  √(2 * (n : ℝ) + 1) * exp (-(2 * (n : ℝ) / (2 * (n : ℝ) + 1)) * (z ^ 2 / 2))

theorem normalMeanKnownVarB01IP_def (n : ℕ) (z : ℝ) :
    normalMeanKnownVarB01IP n z =
      √(2 * (n : ℝ) + 1) * exp (-(2 * (n : ℝ) / (2 * (n : ℝ) + 1)) * (z ^ 2 / 2)) := rfl

@[simp]
theorem normalMeanKnownVarB01IP_pos (n : ℕ) (z : ℝ) :
    0 < normalMeanKnownVarB01IP n z := by
  rw [normalMeanKnownVarB01IP]
  positivity

/-- Exact quotient formula for $B_{01}^{\mathrm{IP}}(z) / B_{01}^{\mathrm{LF}}(z)$:
$\sqrt{\frac{2n + 1}{n + 1}} \exp(-\frac{z^2}{2} \frac{n}{(2n + 1)(n + 1)})$. -/
theorem normalMeanKnownVarB01IP_div_B01LF_eq (n : ℕ) (z : ℝ) :
    normalMeanKnownVarB01IP n z / normalMeanKnownVarB01LF n z =
      √((2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) *
        exp (-(z ^ 2 / 2) * ((n : ℝ) / ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1)))) := by
  rw [normalMeanKnownVarB01IP, normalMeanKnownVarB01LF, mul_div_mul_comm,
    ← Real.sqrt_div (by positivity), ← Real.exp_sub]
  congr 2
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn1, h2n1]
  ring

/-- Asymptotic limit comparing the intrinsic prior Bayes factor and the Least Favorable Bayes
factor: for every fixed $z \in \mathbb{R}$,
$\lim_{n \to \infty} B_{01}^{\mathrm{IP}}(n, z) / B_{01}^{\mathrm{LF}}(n, z) = \sqrt{2}$. -/
theorem tendsto_normalMeanKnownVarB01IP_div_B01LF (z : ℝ) :
    Tendsto (fun n : ℕ => normalMeanKnownVarB01IP n z / normalMeanKnownVarB01LF n z)
      atTop (𝓝 √2) := by
  simp_rw [normalMeanKnownVarB01IP_div_B01LF_eq]
  have h_inv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h_num1 : Tendsto (fun n : ℕ => (2 : ℝ) + ((n : ℝ))⁻¹) atTop (𝓝 (2 + 0)) :=
    tendsto_const_nhds.add h_inv
  have h_den1 : Tendsto (fun n : ℕ => (1 : ℝ) + ((n : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add h_inv
  have h_rat1_ev :
      (fun n : ℕ => (2 + ((n : ℝ))⁻¹) / (1 + ((n : ℝ))⁻¹)) =ᶠ[atTop]
        fun n : ℕ => (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hnR]
  have h_rat1 :
      Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 2) := by
    have hdiv := h_num1.div h_den1 (by norm_num)
    norm_num at hdiv
    exact hdiv.congr' h_rat1_ev
  have h_sqrt :
      Tendsto (fun n : ℕ => √((2 * (n : ℝ) + 1) / ((n : ℝ) + 1))) atTop (𝓝 √2) :=
    (Real.continuous_sqrt.tendsto 2).comp h_rat1
  have h_rat2_ev :
      (fun n : ℕ => ((n : ℝ))⁻¹ / ((2 + ((n : ℝ))⁻¹) * (1 + ((n : ℝ))⁻¹))) =ᶠ[atTop]
        fun n : ℕ => (n : ℝ) / ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hnR]
  have h_rat2 :
      Tendsto (fun n : ℕ => (n : ℝ) / ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hdiv := h_inv.div (h_num1.mul h_den1) (by norm_num)
    norm_num at hdiv
    exact hdiv.congr' h_rat2_ev
  have h_exp :
      Tendsto
        (fun n : ℕ => exp (-(z ^ 2 / 2) * ((n : ℝ) / ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1)))))
        atTop (𝓝 1) := by
    have hmul :
        Tendsto
          (fun n : ℕ => -(z ^ 2 / 2) * ((n : ℝ) / ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1))))
          atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul h_rat2
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hmul
  simpa only [mul_one] using h_sqrt.mul h_exp

/-! ### Expanded Sample Verification -/

/-- Expanded sample $(y_1, \dots, y_n, y_{\mathrm{ext}}) \in \mathbb{R}^{n+1}$ obtained by
appending a theoretical training observation $y_{\mathrm{ext}}$ to an observed sample $y$ of size
$n$. -/
def expandedSample {n : ℕ} (y : Fin n → ℝ) (y_ext : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc y y_ext

theorem expandedSample_def {n : ℕ} (y : Fin n → ℝ) (y_ext : ℝ) :
    expandedSample y y_ext = Fin.snoc y y_ext := rfl

@[simp, grind =]
theorem expandedSample_castSucc {n : ℕ} (y : Fin n → ℝ) (y_ext : ℝ) (i : Fin n) :
    expandedSample y y_ext i.castSucc = y i := by
  simp [expandedSample]

@[simp, grind =]
theorem expandedSample_last {n : ℕ} (y : Fin n → ℝ) (y_ext : ℝ) :
    expandedSample y y_ext (Fin.last n) = y_ext := by
  simp [expandedSample]

/-- Sample mean of the expanded sample $(y, y_{\mathrm{ext}})$:
$\overline{(y, y_{\mathrm{ext}})} = \frac{n \bar y + y_{\mathrm{ext}}}{n + 1}$ for $n \ge 1$. -/
theorem normalMeanKnownVarSampleMean_expandedSample {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (y_ext : ℝ) :
    normalMeanKnownVarSampleMean (n + 1) (expandedSample y y_ext) =
      ((n : ℝ) * normalMeanKnownVarSampleMean n y + y_ext) / ((n : ℝ) + 1) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [normalMeanKnownVarSampleMean, expandedSample, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_add, Nat.cast_one,
    normalMeanKnownVarSampleMean, mul_div_cancel₀ _ hnR]

/-- Deviation of the expanded sample mean at $y_{\mathrm{ext}} = \mu_0$ from $\mu_0$:
$\overline{(y, \mu_0)} - \mu_0 = \frac{n}{n + 1} (\bar y - \mu_0)$. -/
theorem normalMeanKnownVarSampleMean_expandedSample_sub_mu0 {n : ℕ} (hn : 0 < n)
    (y : Fin n → ℝ) (μ0 : ℝ) :
    normalMeanKnownVarSampleMean (n + 1) (expandedSample y μ0) - μ0 =
      (n : ℝ) / ((n : ℝ) + 1) * (normalMeanKnownVarSampleMean n y - μ0) := by
  rw [normalMeanKnownVarSampleMean_expandedSample hn y μ0]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn1]
  ring

/-- Centered sum-of-squares identity for the expanded sample $(y, y_{\mathrm{ext}})$:
$S_1^2(y, y_{\mathrm{ext}}) = S_1^2(y) + \frac{n}{n + 1} (\bar y - y_{\mathrm{ext}})^2$. -/
theorem normalMeanKnownVarSS_expandedSample {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (y_ext : ℝ) :
    normalMeanKnownVarSS (n + 1) (expandedSample y y_ext) =
      normalMeanKnownVarSS n y +
        ((n : ℝ) / ((n : ℝ) + 1)) * (normalMeanKnownVarSampleMean n y - y_ext) ^ 2 := by
  set ybar_ext := normalMeanKnownVarSampleMean (n + 1) (expandedSample y y_ext)
  have h1 := sum_sq_sub_eq_ss_add_mul_sq (Nat.succ_pos n) (expandedSample y y_ext) y_ext
  have hsum :
      ∑ i : Fin (n + 1), (expandedSample y y_ext i - y_ext) ^ 2 =
        ∑ i : Fin n, (y i - y_ext) ^ 2 := by
    rw [expandedSample, Fin.sum_univ_castSucc]
    simp
  rw [hsum, sum_sq_sub_eq_ss_add_mul_sq hn y y_ext] at h1
  have hmean : ybar_ext - y_ext =
      (n : ℝ) / ((n : ℝ) + 1) * (normalMeanKnownVarSampleMean n y - y_ext) :=
    normalMeanKnownVarSampleMean_expandedSample_sub_mu0 hn y y_ext
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast, hmean] at h1
  have halg :
      (n : ℝ) * (normalMeanKnownVarSampleMean n y - y_ext) ^ 2 -
          ((n : ℝ) + 1) *
            ((n : ℝ) / ((n : ℝ) + 1) * (normalMeanKnownVarSampleMean n y - y_ext)) ^ 2 =
        (n : ℝ) / ((n : ℝ) + 1) * (normalMeanKnownVarSampleMean n y - y_ext) ^ 2 := by
    field_simp [hn1]
    ring
  linarith

/-- Improper-prior Bayes factor $B_{10}^N(y, \mu_0)$ evaluated on the expanded sample
$(y, \mu_0)$:
$B_{10}^N(y, \mu_0) = \frac{\sqrt{2\pi}\sigma_0}{\sqrt{n + 1}}
\exp(\frac{n^2}{2\sigma_0^2 (n + 1)} (\bar y - \mu_0)^2)$. -/
theorem normalMeanKnownVarB10N_expandedSample_mu0 {n : ℕ} (hn : 0 < n) (μ0 : ℝ) {σ0 : ℝ}
    (hσ : 0 < σ0) (y : Fin n → ℝ) :
    normalMeanKnownVarB10N (n + 1) μ0 σ0 (expandedSample y μ0) =
      (√(2 * π) * σ0 / √((n : ℝ) + 1)) *
        exp ((n : ℝ) ^ 2 * (normalMeanKnownVarSampleMean n y - μ0) ^ 2 /
          (2 * σ0 ^ 2 * ((n : ℝ) + 1))) := by
  rw [normalMeanKnownVarB10N_eq (Nat.succ_pos n) μ0 hσ (expandedSample y μ0),
    normalMeanKnownVarSampleMean_expandedSample_sub_mu0 hn y μ0]
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  congr 1
  · ring
  · congr 1
    field_simp [hσ.ne', hn1]

/-- Expanded-sample identity for the normal mean test with known variance:
multiplying the expanded-sample improper Bayes factor $B_{10}^N(y, \mu_0)$ by the extremal
single-observation correction factor $B_{01}^N(\mu_0)$ recovers the exact Least Favorable Bayes
factor $B_{10}^{\mathrm{LF}}(y)$. -/
theorem normalMeanKnownVarB10N_expandedSample_mul_singleB01N {n : ℕ} (hn : 0 < n) (μ0 : ℝ)
    {σ0 : ℝ} (hσ : 0 < σ0) (y : Fin n → ℝ) :
    normalMeanKnownVarB10N (n + 1) μ0 σ0 (expandedSample y μ0) *
        normalMeanKnownVarSingleB01N μ0 σ0 μ0 =
      normalMeanKnownVarB10LF n μ0 σ0 y := by
  rw [normalMeanKnownVarB10N_expandedSample_mu0 hn μ0 hσ y,
    normalMeanKnownVarSingleB01N_at_mu0 hσ μ0, normalMeanKnownVarB10LF_eq hn μ0 hσ y]
  have hc : √(2 * π) * σ0 ≠ 0 := by positivity
  have hn1 : √((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hc, hn1]

end Papers.arxiv_2607_10035
