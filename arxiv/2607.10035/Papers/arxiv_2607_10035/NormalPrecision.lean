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
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.BetaPrime.Basic

/-!
# Normal Precision Hypothesis Testing: Intrinsic Bounds and Least Favorable Priors

This module formalizes the normal precision hypothesis test ($H_0 : h = h_0$ versus
$H_1 : h \neq h_0$ with unknown location $\mu \in \mathbb{R}$ for i.i.d. observations
$y_i \sim \mathcal{N}(\mu, h^{-1})$) under standard Lean axioms.

Starting from the Gaussian likelihood on `Fin n → ℝ` and the independent improper Jeffreys priors
$\pi_0(\mu) = C_0$ and $\pi_1(\mu, h) = C_1 / h$, we integrate out the parameters explicitly to
obtain the marginal densities $m_0^N(\mathbf{y})$ and $m_1^N(\mathbf{y})$ and the undetermined
Bayes factor $B_{10}^N(\mathbf{y})$. Over minimal training samples of size $m = 2$, we prove that
the improper prior constants $C_0, C_1$ cancel, maximize the training-sample correction factor at
$|y_0^* - y_1^*| = \sqrt{2 / h_0}$ with optimal value $(2 \pi e)^{-1/2}$, and derive the closed
form of the theoretical lower bound $LB_T(\mathbf{y})$.

We then formalize the least favorable (LF) joint and marginal priors induced by an optimal minimal
training sample: the $\mathrm{Gamma}(1/2, 1/(2 h_0))$ marginal prior on $h$, the
$\mathrm{Cauchy}(\bar{y}_s, (2 h_0)^{-1/2})$ marginal prior on $\mu$ under $H_1$, the
$\mathcal{N}(\bar{y}_s, (2 h_0)^{-1})$ prior on $\mu$ under $H_0$, and the scaled beta-prime
intrinsic prior $\pi^I(h) = h_0^{-1} \mathrm{BetaPrime}(1/2, 1/2)(h / h_0)$. Integrating the full
sample likelihood against these proper priors yields the closed-form least favorable Bayes factor
$B_{01}^{\mathrm{LF}}(\mathbf{y})$, its translation-invariant centered specialization at
$\bar{y}_s = \bar{y}$, and the asymptotic equivalence
$LB_T(\mathbf{y}_n) / B_{01}^{\mathrm{LF}}(\mathbf{y}_n) \to 1$ whenever
$h_0 S_n^2 / (n - 1) \to 1$ as $n \to \infty$.

## Main declarations

* `Papers.arxiv_2607_10035.sampleMean`, `Papers.arxiv_2607_10035.sampleSS`: sample mean and
  centered sum of squares $S_n^2 = \sum_i (y_i - \bar{y})^2$, with orthogonal decomposition
  `sum_sq_sub_eq_sampleSS_add` and size-two reduction `sampleSS_fin_two`.
* `Papers.arxiv_2607_10035.normalPrecLik`, `Papers.arxiv_2607_10035.normalPrecMarginal0`,
  `Papers.arxiv_2607_10035.normalPrecMarginal1`, `Papers.arxiv_2607_10035.normalPrecB10`:
  Gaussian precision likelihood, marginal integrals, and closed-form Bayes factor
  `normalPrecB10_eq`.
* `Papers.arxiv_2607_10035.normalPrecLBT`, `Papers.arxiv_2607_10035.normalPrecLBT_eq`:
  theoretical lower bound $LB_T(\mathbf{y})$ defined via the supremum over minimal training samples
  and its explicit closed form.
* `Papers.arxiv_2607_10035.normalPrecLR01`, `Papers.arxiv_2607_10035.normalPrecLR01_eq`:
  profile likelihood ratio $\sup_\mu L(\mu, h_0) / \sup_{\mu, h > 0} L(\mu, h)$.
* `Papers.arxiv_2607_10035.normalPrecJointLF`, `Papers.arxiv_2607_10035.normalPrecPriorLFH`,
  `Papers.arxiv_2607_10035.normalPrecPriorLFMu`,
  `Papers.arxiv_2607_10035.normalPrecPriorLF0Mu`,
  `Papers.arxiv_2607_10035.normalPrecIntrinsicPriorH`: least favorable and intrinsic priors
  identified with `gammaPDFReal`, `cauchyPDFReal`, `gaussianPDFReal`, and `betaPrimePDFReal`.
* `Papers.arxiv_2607_10035.normalPrecB01LF`, `Papers.arxiv_2607_10035.normalPrecB01LF_eq`,
  `Papers.arxiv_2607_10035.tendsto_normalPrecLBT_div_normalPrecB01LFCentered`: closed-form least
  favorable Bayes factor, centered translation invariance, and large-sample asymptotic ratio $1$.

## Source correspondence

* Section 2.1 (`sn-article.tex`, lines 359–422, `\label{B10}`, `\label{Doptimal}`):
  `normalPrecMarginal0_eq`, `normalPrecMarginal1_eq`, `normalPrecB10_eq`,
  `normalPrecB01_fin_two_eq`, `normalPrecB10_mul_normalPrecB01_fin_two`,
  `rpow_half_mul_exp_neg_le`, `rpow_half_mul_exp_neg_eq_iff`, `sSup_training_b01_diff`,
  `normalPrecLBT_eq`, `normalPrecLR01_eq`.
* Section 3.2 (`sn-article.tex`, lines 842–897):
  `normalPrecJointLF_eq_posterior`, `normalPrecPriorLFH_eq_gammaPDFReal`,
  `normalPrecPriorLFMu_eq_cauchyPDFReal`, `normalPrecCauchyScale_ne_sqrt`,
  `normalPrecPriorLF0Mu_eq_gaussianPDFReal`, `normalPrecIntrinsicPriorH_eq_betaPrimePDFReal`,
  `normalPrecB01LF_eq`, `normalPrecB01LFCentered_eq`,
  `tendsto_normalPrecLBT_div_normalPrecB01LFCentered`.

## Formalization notes

* In `sn-article.tex` line 420, the displayed likelihood ratio reads
  $(S_n^2 h_0)^{n/2} \exp(-\frac{n}{2}(h_0 S_n^2 - 1))$; maximizing the Gaussian likelihood over
  $\mu \in \mathbb{R}$ and $(\mu, h) \in \mathbb{R} \times (0, \infty)$ gives
  $(h_0 S_n^2 / n)^{n/2} \exp(-\frac{1}{2}(h_0 S_n^2 - n))$ (`normalPrecLR01_eq`), which equals
  $1$ when $h_0 S_n^2 = n$, whereas the displayed expression equals
  $n^{n/2} \exp(-\frac{n}{2}(n - 1)) < 1$ for all $n \ge 2$
  (`normalPrecLR01_discrepancy_of_mul_eq_nat`, `normalPrecLR01_counterexample_fin_two`).
* In `sn-article.tex` lines 871–872, integrating the joint least favorable prior over $h > 0$
  gives $\pi^{\mathrm{LF}}(\mu) = \frac{\sqrt{2 / h_0}}{2\pi ((2 h_0)^{-1} + (\mu - \bar{y}_s)^2)}$,
  which is an exact Cauchy density with scale parameter $\gamma = (2 h_0)^{-1/2}$ rather than
  $\gamma = \sqrt{2 h_0}$ (`normalPrecPriorLFMu_eq_cauchyPDFReal`,
  `normalPrecCauchyScale_ne_sqrt`, `not_exists_const_mul_cauchyPDFReal_sqrt`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal Topology

namespace Papers.arxiv_2607_10035

/-! ### Private integration and supremum helpers -/

private lemma csSup_image_eq_of_attained {α : Type*} {s : Set α} {f : α → ℝ} {M : ℝ}
    {x₀ : α} (hx₀ : x₀ ∈ s) (hfx₀ : f x₀ = M) (hle : ∀ x ∈ s, f x ≤ M) :
    sSup (f '' s) = M :=
  csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨M, x₀, hx₀, hfx₀⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx)
    (fun w hw ↦ ⟨M, ⟨x₀, hx₀, hfx₀⟩, hw⟩)

private lemma integral_const_mul_exp_neg_mul_sq_sub (c a m : ℝ) :
    (∫ μ : ℝ, c * exp (-a * (μ - m) ^ 2)) = c * √(π / a) := by
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ exp (-a * u ^ 2)) m, integral_gaussian]

private lemma setIntegral_const_mul_rpow_exp_neg_mul_Ioi {a r : ℝ} (c : ℝ)
    (ha : 0 < a) (hr : 0 < r) :
    (∫ h : ℝ in Ioi 0, c * (h ^ (a - 1) * exp (-(r * h)))) =
      c * ((1 / r) ^ a * Gamma a) := by
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi ha hr]

private lemma rpow_half_mul_exp_neg_sq {u : ℝ} (hu : 0 ≤ u) :
    (u ^ ((1 : ℝ) / 2) * exp (-u)) ^ 2 = u * exp (-2 * u) := by
  rw [mul_pow, ← rpow_natCast (u ^ ((1 : ℝ) / 2)) 2, ← rpow_mul hu,
    show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num, rpow_one, ← exp_nat_mul,
    show (2 : ℕ) * (-u) = -2 * u by push_cast; ring]

/-! ### Sample mean and centered sum of squares -/

/-- Sample mean $\bar{y} = \frac{1}{n} \sum_{i=1}^n y_i$ of an $n$-observation real vector. -/
def sampleMean {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  (∑ i, y i) / n

theorem sampleMean_def {n : ℕ} (y : Fin n → ℝ) :
    sampleMean y = (∑ i, y i) / n := rfl

/-- Centered sample sum of squares $S_n^2(\mathbf{y}) = \sum_{i=1}^n (y_i - \bar{y})^2$. -/
def sampleSS {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ i, (y i - sampleMean y) ^ 2

theorem sampleSS_def {n : ℕ} (y : Fin n → ℝ) :
    sampleSS y = ∑ i, (y i - sampleMean y) ^ 2 := rfl

/-- The centered sum of squares is always nonnegative. -/
theorem sampleSS_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ sampleSS y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_sub_sampleMean_eq_zero {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) :
    ∑ i, (y i - sampleMean y) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sampleMean, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn), sub_self]

/-- Orthogonal decomposition $\sum_{i=1}^n (y_i - \mu)^2 = S_n^2(\mathbf{y}) + n (\mu - \bar{y})^2$
around the sample mean. -/
theorem sum_sq_sub_eq_sampleSS_add {n : ℕ} (y : Fin n → ℝ) (μ : ℝ) :
    (∑ i, (y i - μ) ^ 2) = sampleSS y + (n : ℝ) * (μ - sampleMean y) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sampleSS]
  · have hpoint : ∀ i : Fin n, (y i - μ) ^ 2 = (y i - sampleMean y) ^ 2 -
        2 * (μ - sampleMean y) * (y i - sampleMean y) + (μ - sampleMean y) ^ 2 := fun _ ↦ by ring
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_sub_sampleMean_eq_zero hn, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sampleSS]

/-- For a sample of size $2$, the sample mean is $(y_0 + y_1) / 2$. -/
theorem sampleMean_fin_two (y : Fin 2 → ℝ) : sampleMean y = (y 0 + y 1) / 2 := by
  simp [sampleMean, Fin.sum_univ_two]

/-- For a sample of size $2$, the centered sum of squares equals $(y_0 - y_1)^2 / 2$. -/
theorem sampleSS_fin_two (y : Fin 2 → ℝ) : sampleSS y = (y 0 - y 1) ^ 2 / 2 := by
  rw [sampleSS, Fin.sum_univ_two, sampleMean_fin_two]; ring

/-- For a size-two sample with distinct observations, $S_2^2(\mathbf{y}) > 0$. -/
theorem sampleSS_fin_two_pos {y : Fin 2 → ℝ} (hd : y 0 - y 1 ≠ 0) : 0 < sampleSS y := by
  rw [sampleSS_fin_two]; positivity

/-- Shifting every observation by $c$ shifts the sample mean by $c$ when $n \ge 1$. -/
theorem sampleMean_add_const {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) (c : ℝ) :
    sampleMean (fun i ↦ y i + c) = sampleMean y + c := by
  rw [sampleMean, sampleMean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr (by omega))]

/-- The centered sum of squares $S_n^2$ is invariant under common location shifts. -/
theorem sampleSS_add_const {n : ℕ} (y : Fin n → ℝ) (c : ℝ) :
    sampleSS (fun i ↦ y i + c) = sampleSS y := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sampleSS]
  · simp only [sampleSS, sampleMean_add_const (Nat.one_le_iff_ne_zero.mpr hn)]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def twoPointSample (n : ℕ) (a : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.1 = 0 then a else if i.1 = 1 then -a else 0

private lemma sampleSS_twoPointSample {n : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    sampleSS (twoPointSample n a) = 2 * a ^ 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have hv : ∀ i ∈ (Finset.univ.erase i0).erase i1, twoPointSample n a i = 0 := by
    intro i hi
    have hv1 : i.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hv0 : i.1 ≠ 0 := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
    simp [twoPointSample, hv0, hv1]
  have hmean : sampleMean (twoPointSample n a) = 0 := by
    rw [sampleMean, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
      Finset.sum_eq_zero hv]
    simp [twoPointSample, i0, i1]
  rw [sampleSS, hmean, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
    Finset.sum_eq_zero (fun i hi ↦ by simp [hv i hi])]
  simp [twoPointSample, i0, i1]
  ring

/-! ### Normal precision likelihood, marginals, and improper Bayes factor -/

/-- Joint Gaussian likelihood for $n$ i.i.d. observations $y_i \sim \mathcal{N}(\mu, h^{-1})$
parameterized by mean $\mu$ and precision $h$:
$(2\pi)^{-n/2} h^{n/2} \exp(-\frac{h}{2} \sum_{i=1}^n (y_i - \mu)^2)$. -/
def normalPrecLik (n : ℕ) (μ h : ℝ) (y : Fin n → ℝ) : ℝ :=
  (2 * π) ^ (-(n : ℝ) / 2) * h ^ ((n : ℝ) / 2) * exp (-h / 2 * ∑ i, (y i - μ) ^ 2)

theorem normalPrecLik_def (n : ℕ) (μ h : ℝ) (y : Fin n → ℝ) :
    normalPrecLik n μ h y =
      (2 * π) ^ (-(n : ℝ) / 2) * h ^ ((n : ℝ) / 2) * exp (-h / 2 * ∑ i, (y i - μ) ^ 2) := rfl

/-- Marginal density $m_0^N(\mathbf{y}) = \int_{\mathbb{R}} L(\mu, h_0; \mathbf{y}) C_0 \, d\mu$
under the null hypothesis $H_0 : h = h_0$ with flat location prior $\pi_0(\mu) = C_0$. -/
def normalPrecMarginal0 (n : ℕ) (h0 C0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ μ, normalPrecLik n μ h0 y * C0

theorem normalPrecMarginal0_def (n : ℕ) (h0 C0 : ℝ) (y : Fin n → ℝ) :
    normalPrecMarginal0 n h0 C0 y = ∫ μ, normalPrecLik n μ h0 y * C0 := rfl

/-- Marginal density
$m_1^N(\mathbf{y}) = \int_0^\infty \int_{\mathbb{R}} L(\mu, h; \mathbf{y}) (C_1 / h) \, d\mu \, dh$
under the alternative hypothesis $H_1 : h \neq h_0$ with independent Jeffreys prior
$\pi_1(\mu, h) = C_1 / h$. -/
def normalPrecMarginal1 (n : ℕ) (C1 : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ h in Ioi 0, ∫ μ, normalPrecLik n μ h y * (C1 / h)

theorem normalPrecMarginal1_def (n : ℕ) (C1 : ℝ) (y : Fin n → ℝ) :
    normalPrecMarginal1 n C1 y = ∫ h in Ioi 0, ∫ μ, normalPrecLik n μ h y * (C1 / h) := rfl

/-- Improper-prior Bayes factor $B_{10}^N(\mathbf{y}) = m_1^N(\mathbf{y}) / m_0^N(\mathbf{y})$ in
favor of $H_1$ against $H_0$. -/
def normalPrecB10 (n : ℕ) (h0 C0 C1 : ℝ) (y : Fin n → ℝ) : ℝ :=
  normalPrecMarginal1 n C1 y / normalPrecMarginal0 n h0 C0 y

/-- Improper-prior Bayes factor $B_{01}^N(\mathbf{y}) = m_0^N(\mathbf{y}) / m_1^N(\mathbf{y})$ in
favor of $H_0$ against $H_1$. -/
def normalPrecB01 (n : ℕ) (h0 C0 C1 : ℝ) (y : Fin n → ℝ) : ℝ :=
  normalPrecMarginal0 n h0 C0 y / normalPrecMarginal1 n C1 y

/-- Exact Gaussian evaluation of the null marginal density $m_0^N(\mathbf{y})$ for $n \ge 1$ and
$h_0 > 0$:
$m_0^N(\mathbf{y}) = C_0 (2\pi)^{-(n-1)/2} n^{-1/2} h_0^{(n-1)/2} \exp(-h_0 S_n^2 / 2)$. -/
theorem normalPrecMarginal0_eq {n : ℕ} {h0 : ℝ} (hn : 1 ≤ n) (hh0 : 0 < h0) (C0 : ℝ)
    (y : Fin n → ℝ) :
    normalPrecMarginal0 n h0 C0 y =
      C0 * (2 * π) ^ (-((n : ℝ) - 1) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) *
        h0 ^ (((n : ℝ) - 1) / 2) * exp (-h0 * sampleSS y / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2pi_pos : 0 < 2 * π := by positivity
  have hrewrite : (fun μ : ℝ ↦ normalPrecLik n μ h0 y * C0) =
      fun μ ↦ (C0 * (2 * π) ^ (-(n : ℝ) / 2) * h0 ^ ((n : ℝ) / 2) *
        exp (-h0 * sampleSS y / 2)) * exp (-(h0 * (n : ℝ) / 2) * (μ - sampleMean y) ^ 2) := by
    ext μ
    rw [normalPrecLik, sum_sq_sub_eq_sampleSS_add, show -h0 / 2 * (sampleSS y + (n : ℝ) *
      (μ - sampleMean y) ^ 2) = -h0 * sampleSS y / 2 + -(h0 * (n : ℝ) / 2) *
        (μ - sampleMean y) ^ 2 by ring, exp_add]
    ring
  rw [normalPrecMarginal0, hrewrite, integral_const_mul_exp_neg_mul_sq_sub]
  have hsqrt : √(π / (h0 * (n : ℝ) / 2)) =
      (2 * π) ^ ((1 : ℝ) / 2) * h0 ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [show π / (h0 * (n : ℝ) / 2) = (2 * π) * h0⁻¹ * (n : ℝ)⁻¹ by
        field_simp [hh0.ne', hn_pos.ne'], sqrt_eq_rpow, mul_rpow (by positivity) (by positivity),
      mul_rpow h2pi_pos.le (by positivity), inv_rpow hh0.le, inv_rpow hn_pos.le,
      ← rpow_neg hh0.le, ← rpow_neg hn_pos.le]
    ring_nf
  rw [hsqrt, show C0 * (2 * π) ^ (-(n : ℝ) / 2) * h0 ^ ((n : ℝ) / 2) * exp (-h0 * sampleSS y / 2) *
      ((2 * π) ^ ((1 : ℝ) / 2) * h0 ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2)) =
    C0 * ((2 * π) ^ (-(n : ℝ) / 2) * (2 * π) ^ ((1 : ℝ) / 2)) * (n : ℝ) ^ (-(1 : ℝ) / 2) *
      (h0 ^ ((n : ℝ) / 2) * h0 ^ (-(1 : ℝ) / 2)) * exp (-h0 * sampleSS y / 2) by ring,
    ← rpow_add h2pi_pos, ← rpow_add hh0, show -(n : ℝ) / 2 + 1 / 2 = -((n : ℝ) - 1) / 2 by ring,
    show (n : ℝ) / 2 + -1 / 2 = ((n : ℝ) - 1) / 2 by ring]

/-- Exact Gaussian-Gamma evaluation of the alternative marginal density $m_1^N(\mathbf{y})$ for
$n \ge 2$ and $S_n^2(\mathbf{y}) > 0$:
$m_1^N(\mathbf{y}) = C_1 (2\pi)^{-(n-1)/2} n^{-1/2} \Gamma((n-1)/2) (2 / S_n^2)^{(n-1)/2}$. -/
theorem normalPrecMarginal1_eq {n : ℕ} (hn : 2 ≤ n) (C1 : ℝ) {y : Fin n → ℝ}
    (hSS : 0 < sampleSS y) :
    normalPrecMarginal1 n C1 y =
      C1 * (2 * π) ^ (-((n : ℝ) - 1) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) *
        Gamma (((n : ℝ) - 1) / 2) * (2 / sampleSS y) ^ (((n : ℝ) - 1) / 2) := by
  have ha : 0 < ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hcongr : ∀ h ∈ Ioi (0 : ℝ), (∫ μ, normalPrecLik n μ h y * (C1 / h)) =
      (C1 * (2 * π) ^ (-((n : ℝ) - 1) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2)) *
        (h ^ (((n : ℝ) - 1) / 2 - 1) * exp (-(sampleSS y / 2 * h))) := by
    intro h hh
    rw [mem_Ioi] at hh
    change normalPrecMarginal0 n h (C1 / h) y = _
    rw [normalPrecMarginal0_eq (by omega) hh (C1 / h) y, div_eq_mul_inv C1 h,
      show -h * sampleSS y / 2 = -(sampleSS y / 2 * h) by ring]
    have hh_pow : h⁻¹ * h ^ (((n : ℝ) - 1) / 2) = h ^ (((n : ℝ) - 1) / 2 - 1) := by
      rw [← rpow_neg_one h, ← rpow_add hh, add_comm]
      rfl
    rw [← hh_pow]
    ring
  rw [normalPrecMarginal1, setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_const_mul_rpow_exp_neg_mul_Ioi _ ha (by positivity),
    show (1 : ℝ) / (sampleSS y / 2) = 2 / sampleSS y by field_simp [hSS.ne']]
  ring

/-- Closed-form expression for the improper Bayes factor $B_{10}^N(\mathbf{y})$ when $n \ge 2$,
$h_0 > 0$, and $S_n^2(\mathbf{y}) > 0$:
$B_{10}^N(\mathbf{y}) = \frac{C_1}{C_0} (2 / (h_0 S_n^2))^{(n-1)/2} \Gamma((n-1)/2)
\exp(h_0 S_n^2 / 2)$. -/
theorem normalPrecB10_eq {n : ℕ} {h0 : ℝ} (hn : 2 ≤ n) (hh0 : 0 < h0) (C0 C1 : ℝ)
    {y : Fin n → ℝ} (hSS : 0 < sampleSS y) :
    normalPrecB10 n h0 C0 C1 y =
      (C1 / C0) * (2 / (h0 * sampleSS y)) ^ (((n : ℝ) - 1) / 2) *
        Gamma (((n : ℝ) - 1) / 2) * exp (h0 * sampleSS y / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2pi_ne : (2 * π) ^ (-((n : ℝ) - 1) / 2) ≠ 0 := by positivity
  have hn_ne : (n : ℝ) ^ (-(1 : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos hn_pos _).ne'
  have hh0_ne : h0 ^ (((n : ℝ) - 1) / 2) ≠ 0 := (rpow_pos_of_pos hh0 _).ne'
  rw [normalPrecB10, normalPrecMarginal1_eq hn C1 hSS, normalPrecMarginal0_eq (by omega) hh0 C0 y,
    show exp (-h0 * sampleSS y / 2) = (exp (h0 * sampleSS y / 2))⁻¹ by
      rw [← exp_neg]; congr 1; ring]
  have hrpow : (2 / sampleSS y) ^ (((n : ℝ) - 1) / 2) / h0 ^ (((n : ℝ) - 1) / 2) =
      (2 / (h0 * sampleSS y)) ^ (((n : ℝ) - 1) / 2) := by
    rw [← div_rpow (by positivity) hh0.le]; congr 1; field_simp [hh0.ne', hSS.ne']
  rw [← hrpow]
  field_simp [h2pi_ne, hn_ne, hh0_ne, (exp_pos (h0 * sampleSS y / 2)).ne']

/-- Closed-form expression for the reciprocal improper Bayes factor $B_{01}^N(\mathbf{y})$ when
$n \ge 2$, $h_0 > 0$, and $S_n^2(\mathbf{y}) > 0$. -/
theorem normalPrecB01_eq {n : ℕ} {h0 : ℝ} (hn : 2 ≤ n) (hh0 : 0 < h0) (C0 C1 : ℝ)
    {y : Fin n → ℝ} (hSS : 0 < sampleSS y) :
    normalPrecB01 n h0 C0 C1 y =
      (C0 / C1) * (h0 * sampleSS y / 2) ^ (((n : ℝ) - 1) / 2) *
        exp (-h0 * sampleSS y / 2) / Gamma (((n : ℝ) - 1) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ha : 0 < ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have h2pi_ne : (2 * π) ^ (-((n : ℝ) - 1) / 2) ≠ 0 := by positivity
  have hn_ne : (n : ℝ) ^ (-(1 : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos hn_pos _).ne'
  have h2S_ne : (2 / sampleSS y) ^ (((n : ℝ) - 1) / 2) ≠ 0 := by positivity
  have hGamma_ne : Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Gamma_pos_of_pos ha).ne'
  rw [normalPrecB01, normalPrecMarginal0_eq (by omega) hh0 C0 y, normalPrecMarginal1_eq hn C1 hSS]
  have hrpow : h0 ^ (((n : ℝ) - 1) / 2) / (2 / sampleSS y) ^ (((n : ℝ) - 1) / 2) =
      (h0 * sampleSS y / 2) ^ (((n : ℝ) - 1) / 2) := by
    rw [← div_rpow hh0.le (by positivity)]; congr 1; field_simp [hSS.ne']
  rw [← hrpow]
  field_simp [h2pi_ne, hn_ne, h2S_ne, hGamma_ne]

/-! ### Minimal training samples ($n = 2$), constant cancellation, and lower bound $LB_T$ -/

/-- On a minimal training sample $\mathbf{y}^* : \mathrm{Fin}\ 2 \to \mathbb{R}$ with
$y_0^* - y_1^* \neq 0$, the reciprocal Bayes factor is
$B_{01}^N(\mathbf{y}^*) = \frac{C_0}{C_1} (h_0 S_2^2 / 2)^{1/2} \exp(-h_0 S_2^2 / 2) /
\Gamma(1/2)$. -/
theorem normalPrecB01_fin_two_eq {h0 : ℝ} (hh0 : 0 < h0) (C0 C1 : ℝ)
    {yStar : Fin 2 → ℝ} (hd : yStar 0 - yStar 1 ≠ 0) :
    normalPrecB01 2 h0 C0 C1 yStar =
      (C0 / C1) * (h0 * sampleSS yStar / 2) ^ ((1 : ℝ) / 2) *
        exp (-h0 * sampleSS yStar / 2) / Gamma (1 / 2) := by
  have h := normalPrecB01_eq (le_refl 2) hh0 C0 C1 (sampleSS_fin_two_pos hd)
  rwa [show (((2 : ℕ) : ℝ) - 1) / 2 = (1 : ℝ) / 2 by norm_num] at h

/-- In the product $B_{10}^N(\mathbf{y}) \cdot B_{01}^N(\mathbf{y}^*)$ with a minimal training
sample $\mathbf{y}^* : \mathrm{Fin}\ 2 \to \mathbb{R}$, the improper prior constants $C_0, C_1 > 0$
cancel completely. -/
theorem normalPrecB10_mul_normalPrecB01_fin_two {n : ℕ} {h0 C0 C1 : ℝ} (hn : 2 ≤ n)
    (hh0 : 0 < h0) (hC0 : 0 < C0) (hC1 : 0 < C1) {y : Fin n → ℝ} (hSS : 0 < sampleSS y)
    {yStar : Fin 2 → ℝ} (hd : yStar 0 - yStar 1 ≠ 0) :
    normalPrecB10 n h0 C0 C1 y * normalPrecB01 2 h0 C0 C1 yStar =
      (2 / (h0 * sampleSS y)) ^ (((n : ℝ) - 1) / 2) *
        Gamma (((n : ℝ) - 1) / 2) * exp (h0 * sampleSS y / 2) *
        ((h0 * sampleSS yStar / 2) ^ ((1 : ℝ) / 2) *
          exp (-h0 * sampleSS yStar / 2) / Gamma (1 / 2)) := by
  rw [normalPrecB10_eq hn hh0 C0 C1 hSS, normalPrecB01_fin_two_eq hh0 C0 C1 hd]
  field_simp [hC0.ne', hC1.ne', (Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']

/-- Consequently, $B_{10}^N(\mathbf{y}) \cdot B_{01}^N(\mathbf{y}^*)$ equals its normalized
$(C_0, C_1) = (1, 1)$ evaluation for all $C_0, C_1 > 0$. -/
theorem normalPrecB10_mul_normalPrecB01_fin_two_indep {n : ℕ} {h0 C0 C1 : ℝ} (hn : 2 ≤ n)
    (hh0 : 0 < h0) (hC0 : 0 < C0) (hC1 : 0 < C1) {y : Fin n → ℝ} (hSS : 0 < sampleSS y)
    {yStar : Fin 2 → ℝ} (hd : yStar 0 - yStar 1 ≠ 0) :
    normalPrecB10 n h0 C0 C1 y * normalPrecB01 2 h0 C0 C1 yStar =
      normalPrecB10 n h0 1 1 y * normalPrecB01 2 h0 1 1 yStar := by
  rw [normalPrecB10_mul_normalPrecB01_fin_two hn hh0 hC0 hC1 hSS hd,
    normalPrecB10_mul_normalPrecB01_fin_two hn hh0 zero_lt_one zero_lt_one hSS hd]

/-- Elementary optimization bound: for all $u > 0$,
$u^{1/2} e^{-u} \le (1/2)^{1/2} e^{-1/2}$. -/
theorem rpow_half_mul_exp_neg_le {u : ℝ} (hu : 0 < u) :
    u ^ ((1 : ℝ) / 2) * exp (-u) ≤ ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * exp (-((1 : ℝ) / 2)) := by
  have hexp_bound : 2 * u ≤ exp (2 * u - 1) := by simpa using add_one_le_exp (2 * u - 1)
  have hmul : u * exp (-2 * u) ≤ (1 / 2 : ℝ) * exp (-2 * (1 / 2 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hexp_bound
      (by positivity : 0 ≤ (1 / 2 : ℝ) * exp (-2 * u))
    have hr : exp (2 * u - 1) * (1 / 2 * exp (-2 * u)) =
        (1 / 2 : ℝ) * exp (-2 * (1 / 2 : ℝ)) := by
      rw [mul_left_comm, ← exp_add]; congr 2; ring
    linarith [show 2 * u * (1 / 2 * exp (-2 * u)) = u * exp (-2 * u) by ring]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp
    (by linarith [rpow_half_mul_exp_neg_sq hu.le,
      rpow_half_mul_exp_neg_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)])

/-- Equality holds in $u^{1/2} e^{-u} \le (1/2)^{1/2} e^{-1/2}$ on $(0, \infty)$ if and only if
$u = 1 / 2$. -/
theorem rpow_half_mul_exp_neg_eq_iff {u : ℝ} (hu : 0 < u) :
    u ^ ((1 : ℝ) / 2) * exp (-u) = ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * exp (-((1 : ℝ) / 2)) ↔
      u = 1 / 2 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  have hlt_exp : 2 * u < exp (2 * u - 1) := by
    simpa using add_one_lt_exp (fun h0 ↦ hne (by linarith) : 2 * u - 1 ≠ 0)
  have hmul : u * exp (-2 * u) < (1 / 2 : ℝ) * exp (-2 * (1 / 2 : ℝ)) := by
    have h1 := mul_lt_mul_of_pos_right hlt_exp (by positivity : 0 < (1 / 2 : ℝ) * exp (-2 * u))
    have hr : exp (2 * u - 1) * (1 / 2 * exp (-2 * u)) =
        (1 / 2 : ℝ) * exp (-2 * (1 / 2 : ℝ)) := by
      rw [mul_left_comm, ← exp_add]; congr 2; ring
    linarith [show 2 * u * (1 / 2 * exp (-2 * u)) = u * exp (-2 * u) by ring]
  have hsq_eq : (u ^ ((1 : ℝ) / 2) * exp (-u)) ^ 2 =
      (((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * exp (-((1 : ℝ) / 2))) ^ 2 := by rw [heq]
  linarith [rpow_half_mul_exp_neg_sq hu.le,
    rpow_half_mul_exp_neg_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma half_rpow_exp_div_gamma_half :
    ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * exp (-((1 : ℝ) / 2)) / Gamma (1 / 2) =
      1 / √(2 * π * exp 1) := by
  rw [Gamma_one_half_eq]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, rpow_half_mul_exp_neg_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), div_pow, one_pow,
    sq_sqrt pi_pos.le, sq_sqrt (by positivity),
    show exp (-2 * (1 / 2 : ℝ)) = (exp 1)⁻¹ by rw [← exp_neg]; congr 1; norm_num]
  field_simp [pi_ne_zero, (exp_pos 1).ne']

/-- Pointwise upper bound on the minimal-training-sample factor: for $h_0 > 0$ and $d \neq 0$,
$(h_0 (d^2 / 2) / 2)^{1/2} \exp(-h_0 (d^2 / 2) / 2) / \Gamma(1/2) \le (2\pi e)^{-1/2}$. -/
theorem training_b01_diff_le_inv_sqrt {h0 d : ℝ} (hh0 : 0 < h0) (hd : d ≠ 0) :
    (h0 * (d ^ 2 / 2) / 2) ^ ((1 : ℝ) / 2) * exp (-h0 * (d ^ 2 / 2) / 2) / Gamma (1 / 2) ≤
      1 / √(2 * π * exp 1) := by
  have hu : 0 < h0 * (d ^ 2 / 2) / 2 := by positivity
  rw [show -h0 * (d ^ 2 / 2) / 2 = -(h0 * (d ^ 2 / 2) / 2) by ring, ← half_rpow_exp_div_gamma_half]
  exact div_le_div_of_nonneg_right (rpow_half_mul_exp_neg_le hu)
    (Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).le

/-- Attainment characterization for the minimal-training-sample factor: for $h_0 > 0$ and
$d \neq 0$, equality with $(2\pi e)^{-1/2}$ holds if and only if $|d| = \sqrt{2 / h_0}$. -/
theorem training_b01_diff_eq_inv_sqrt_iff {h0 d : ℝ} (hh0 : 0 < h0) (hd : d ≠ 0) :
    (h0 * (d ^ 2 / 2) / 2) ^ ((1 : ℝ) / 2) * exp (-h0 * (d ^ 2 / 2) / 2) / Gamma (1 / 2) =
      1 / √(2 * π * exp 1) ↔ |d| = √(2 / h0) := by
  have hu : 0 < h0 * (d ^ 2 / 2) / 2 := by positivity
  have hGamma : Gamma (1 / 2) ≠ 0 := (Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  rw [show -h0 * (d ^ 2 / 2) / 2 = -(h0 * (d ^ 2 / 2) / 2) by ring, ← half_rpow_exp_div_gamma_half,
    div_left_inj₀ hGamma, rpow_half_mul_exp_neg_eq_iff hu]
  refine ⟨fun h ↦ ?_, fun habs ↦ ?_⟩
  · have hd2 : d ^ 2 = 2 / h0 := by field_simp [hh0.ne'] at h ⊢; linarith
    rw [← sqrt_sq_eq_abs, hd2]
  · have hd2 : d ^ 2 = 2 / h0 := by
      calc d ^ 2 = |d| ^ 2 := (sq_abs d).symm
      _ = (√(2 / h0)) ^ 2 := by rw [habs]
      _ = 2 / h0 := sq_sqrt (div_nonneg zero_le_two hh0.le)
    rw [hd2]; field_simp [hh0.ne']

/-- Supremum of the normalized minimal-training-sample Bayes factor over all nonzero differences
$d = y_0^* - y_1^* \neq 0$:
$\sup_{d \neq 0} (h_0 (d^2/2) / 2)^{1/2} \exp(-h_0 (d^2/2) / 2) / \Gamma(1/2) =
(2\pi e)^{-1/2}$. -/
theorem sSup_training_b01_diff {h0 : ℝ} (hh0 : 0 < h0) :
    sSup ((fun d : ℝ ↦
        (h0 * (d ^ 2 / 2) / 2) ^ ((1 : ℝ) / 2) * exp (-h0 * (d ^ 2 / 2) / 2) / Gamma (1 / 2)) ''
      {d : ℝ | d ≠ 0}) = 1 / √(2 * π * exp 1) := by
  have hd0_pos : 0 < √(2 / h0) := by positivity
  exact csSup_image_eq_of_attained (x₀ := √(2 / h0)) hd0_pos.ne'
    ((training_b01_diff_eq_inv_sqrt_iff hh0 hd0_pos.ne').mpr (abs_of_pos hd0_pos))
    (fun _ hd ↦ training_b01_diff_le_inv_sqrt hh0 hd)

private lemma normalPrecB01_fin_two_le {h0 C0 C1 : ℝ} (hh0 : 0 < h0) (hC0 : 0 < C0) (hC1 : 0 < C1)
    {yStar : Fin 2 → ℝ} (hd : yStar 0 - yStar 1 ≠ 0) :
    normalPrecB01 2 h0 C0 C1 yStar ≤ (C0 / C1) / √(2 * π * exp 1) := by
  rw [normalPrecB01_fin_two_eq hh0 C0 C1 hd, sampleSS_fin_two]
  have hmul := mul_le_mul_of_nonneg_left (training_b01_diff_le_inv_sqrt hh0 hd)
    (div_nonneg hC0.le hC1.le)
  linarith [show C0 / C1 * ((h0 * ((yStar 0 - yStar 1) ^ 2 / 2) / 2) ^ ((1 : ℝ) / 2) *
      exp (-h0 * ((yStar 0 - yStar 1) ^ 2 / 2) / 2) / Gamma (1 / 2)) =
    C0 / C1 * (h0 * ((yStar 0 - yStar 1) ^ 2 / 2) / 2) ^ ((1 : ℝ) / 2) *
      exp (-h0 * ((yStar 0 - yStar 1) ^ 2 / 2) / 2) / Gamma (1 / 2) by ring,
    show C0 / C1 * (1 / √(2 * π * exp 1)) = (C0 / C1) / √(2 * π * exp 1) by ring]

/-- Supremum of $B_{01}^N(\mathbf{y}^*)$ over the minimal training sample space
$D^* = \{\mathbf{y}^* : \mathrm{Fin}\ 2 \to \mathbb{R} \mid y_0^* - y_1^* \neq 0\}$ for
$C_0, C_1 > 0$. -/
theorem sSup_normalPrecB01_fin_two {h0 C0 C1 : ℝ} (hh0 : 0 < h0) (hC0 : 0 < C0) (hC1 : 0 < C1) :
    sSup ((fun yStar : Fin 2 → ℝ ↦ normalPrecB01 2 h0 C0 C1 yStar) ''
      {yStar : Fin 2 → ℝ | yStar 0 - yStar 1 ≠ 0}) =
      (C0 / C1) / √(2 * π * exp 1) := by
  let y₀ : Fin 2 → ℝ := ![√(2 / h0), 0]
  have hy₀_diff : y₀ 0 - y₀ 1 = √(2 / h0) := by simp [y₀]
  have hd0_pos : 0 < √(2 / h0) := by positivity
  have hy₀_mem : y₀ ∈ {yStar : Fin 2 → ℝ | yStar 0 - yStar 1 ≠ 0} := by
    change y₀ 0 - y₀ 1 ≠ 0; rw [hy₀_diff]; exact hd0_pos.ne'
  refine csSup_image_eq_of_attained hy₀_mem ?_ (fun _ hz ↦ normalPrecB01_fin_two_le hh0 hC0 hC1 hz)
  rw [normalPrecB01_fin_two_eq hh0 C0 C1 hy₀_mem, sampleSS_fin_two, hy₀_diff]
  have hval := (training_b01_diff_eq_inv_sqrt_iff hh0 hd0_pos.ne').mpr (abs_of_pos hd0_pos)
  calc
    C0 / C1 * (h0 * (√(2 / h0) ^ 2 / 2) / 2) ^ ((1 : ℝ) / 2) *
        exp (-h0 * (√(2 / h0) ^ 2 / 2) / 2) / Gamma (1 / 2)
      = (C0 / C1) * ((h0 * (√(2 / h0) ^ 2 / 2) / 2) ^ ((1 : ℝ) / 2) *
          exp (-h0 * (√(2 / h0) ^ 2 / 2) / 2) / Gamma (1 / 2)) := by ring
    _ = (C0 / C1) / √(2 * π * exp 1) := by rw [hval]; ring

/-- Theoretical lower bound $LB_T(\mathbf{y})$ on the intrinsic Bayes factor in favor of $H_0$,
defined from the supremum of $B_{01}^N(\mathbf{y}^*)$ over the space of minimal training samples
$D^* = \{\mathbf{y}^* : \mathrm{Fin}\ 2 \to \mathbb{R} \mid y_0^* - y_1^* \neq 0\}$. -/
def normalPrecLBT (n : ℕ) (h0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  1 / (normalPrecB10 n h0 1 1 y *
    sSup ((fun yStar : Fin 2 → ℝ ↦ normalPrecB01 2 h0 1 1 yStar) ''
      {yStar : Fin 2 → ℝ | yStar 0 - yStar 1 ≠ 0}))

/-- Independence of $LB_T(\mathbf{y}) = 1 / (B_{10}^N(\mathbf{y}) \cdot \sup_{\mathbf{y}^* \in D^*}
B_{01}^N(\mathbf{y}^*))$ from the positive improper-prior constants $C_0, C_1 > 0$. -/
theorem normalPrecLBT_eq_inv_mul_sSup {n : ℕ} {h0 C0 C1 : ℝ} (hn : 2 ≤ n) (hh0 : 0 < h0)
    (hC0 : 0 < C0) (hC1 : 0 < C1) {y : Fin n → ℝ} (hSS : 0 < sampleSS y) :
    normalPrecLBT n h0 y =
      1 / (normalPrecB10 n h0 C0 C1 y *
        sSup ((fun yStar : Fin 2 → ℝ ↦ normalPrecB01 2 h0 C0 C1 yStar) ''
          {yStar : Fin 2 → ℝ | yStar 0 - yStar 1 ≠ 0})) := by
  rw [normalPrecLBT, sSup_normalPrecB01_fin_two hh0 zero_lt_one zero_lt_one,
    sSup_normalPrecB01_fin_two hh0 hC0 hC1, normalPrecB10_eq hn hh0 1 1 hSS,
    normalPrecB10_eq hn hh0 C0 C1 hSS]
  congr 1; field_simp [hC0.ne', hC1.ne']

/-- Closed-form expression for the theoretical lower bound $LB_T(\mathbf{y})$:
$LB_T(\mathbf{y}) = \sqrt{2\pi e}\, (h_0 S_n^2 / 2)^{(n-1)/2} \exp(-h_0 S_n^2 / 2) /
\Gamma((n-1)/2)$. -/
theorem normalPrecLBT_eq {n : ℕ} {h0 : ℝ} (hn : 2 ≤ n) (hh0 : 0 < h0) {y : Fin n → ℝ}
    (hSS : 0 < sampleSS y) :
    normalPrecLBT n h0 y =
      √(2 * π * exp 1) * (h0 * sampleSS y / 2) ^ (((n : ℝ) - 1) / 2) *
        (exp (-h0 * sampleSS y / 2) / Gamma (((n : ℝ) - 1) / 2)) := by
  have ha : 0 < ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hGamma_ne : Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Gamma_pos_of_pos ha).ne'
  have hsqrt_ne : √(2 * π * exp 1) ≠ 0 := by positivity
  have hprod_ne : (2 / (h0 * sampleSS y)) ^ (((n : ℝ) - 1) / 2) ≠ 0 := by positivity
  rw [normalPrecLBT, sSup_normalPrecB01_fin_two hh0 zero_lt_one zero_lt_one,
    normalPrecB10_eq hn hh0 1 1 hSS]
  have hrpow : ((2 / (h0 * sampleSS y)) ^ (((n : ℝ) - 1) / 2))⁻¹ =
      (h0 * sampleSS y / 2) ^ (((n : ℝ) - 1) / 2) := by
    rw [← inv_rpow (by positivity)]; congr 1; field_simp [hh0.ne', hSS.ne']
  have hexp : (exp (h0 * sampleSS y / 2))⁻¹ = exp (-h0 * sampleSS y / 2) := by
    rw [← exp_neg]; congr 1; ring
  rw [← hrpow, ← hexp]
  field_simp [hprod_ne, hGamma_ne, (exp_pos (h0 * sampleSS y / 2)).ne', hsqrt_ne]

/-- $LB_T(\mathbf{y})$ lower-bounds every single-training-sample Bayes factor
$B_{01}^N(\mathbf{y}) \cdot B_{10}^N(\mathbf{y}^*)$ over $y_0^* - y_1^* \neq 0$. -/
theorem normalPrecLBT_le_ibf_term {n : ℕ} {h0 C0 C1 : ℝ} (hn : 2 ≤ n) (hh0 : 0 < h0)
    (hC0 : 0 < C0) (hC1 : 0 < C1) {y : Fin n → ℝ} (hSS : 0 < sampleSS y)
    {yStar : Fin 2 → ℝ} (hd : yStar 0 - yStar 1 ≠ 0) :
    normalPrecLBT n h0 y ≤ normalPrecB01 n h0 C0 C1 y * normalPrecB10 2 h0 C0 C1 yStar := by
  have ha : 0 < ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hB10_pos : 0 < normalPrecB10 n h0 C0 C1 y := by
    rw [normalPrecB10_eq hn hh0 C0 C1 hSS]; positivity
  have hB01_star_pos : 0 < normalPrecB01 2 h0 C0 C1 yStar := by
    rw [normalPrecB01_fin_two_eq hh0 C0 C1 hd]
    have : 0 < sampleSS yStar := sampleSS_fin_two_pos hd
    positivity
  have hsup_le : normalPrecB01 2 h0 C0 C1 yStar ≤
      sSup ((fun z : Fin 2 → ℝ ↦ normalPrecB01 2 h0 C0 C1 z) ''
        {z : Fin 2 → ℝ | z 0 - z 1 ≠ 0}) :=
    le_csSup ⟨(C0 / C1) / √(2 * π * exp 1),
      by rintro _ ⟨z, hz, rfl⟩; exact normalPrecB01_fin_two_le hh0 hC0 hC1 hz⟩ ⟨yStar, hd, rfl⟩
  rw [normalPrecLBT_eq_inv_mul_sSup hn hh0 hC0 hC1 hSS]
  have hrecip : normalPrecB01 n h0 C0 C1 y * normalPrecB10 2 h0 C0 C1 yStar =
      1 / (normalPrecB10 n h0 C0 C1 y * normalPrecB01 2 h0 C0 C1 yStar) := by
    have hm0_pos : 0 < normalPrecMarginal0 n h0 C0 y := by
      rw [normalPrecMarginal0_eq (by omega) hh0 C0 y]
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      positivity
    have hm1_pos : 0 < normalPrecMarginal1 n C1 y := by
      rw [normalPrecMarginal1_eq hn C1 hSS]
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      positivity
    have hm0s_pos : 0 < normalPrecMarginal0 2 h0 C0 yStar := by
      rw [normalPrecMarginal0_eq (by omega) hh0 C0 yStar]; positivity
    have hm1s_pos : 0 < normalPrecMarginal1 2 C1 yStar := by
      rw [normalPrecMarginal1_eq (le_refl 2) C1 (sampleSS_fin_two_pos hd)]
      have : 0 < Gamma (((2 : ℝ) - 1) / 2) := Gamma_pos_of_pos (by norm_num)
      have : 0 < sampleSS yStar := sampleSS_fin_two_pos hd
      positivity
    simp only [normalPrecB01, normalPrecB10]
    field_simp [hm0_pos.ne', hm1_pos.ne', hm0s_pos.ne', hm1s_pos.ne']
  rw [hrecip]
  exact one_div_le_one_div_of_le (mul_pos hB10_pos hB01_star_pos)
    (mul_le_mul_of_nonneg_left hsup_le hB10_pos.le)

/-! ### Profile likelihood ratio and `sn-article.tex:420` discrepancy -/

/-- Profile likelihood ratio
$LR_{01}(\mathbf{y}) = \frac{\sup_{\mu \in \mathbb{R}} L(\mu, h_0; \mathbf{y})}
{\sup_{\mu \in \mathbb{R},\, h > 0} L(\mu, h; \mathbf{y})}$ for testing $H_0 : h = h_0$. -/
def normalPrecLR01 (n : ℕ) (h0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  sSup (range fun μ ↦ normalPrecLik n μ h0 y) /
    sSup ((fun p : ℝ × ℝ ↦ normalPrecLik n p.1 p.2 y) '' {p : ℝ × ℝ | 0 < p.2})

/-- Maximum of the null likelihood over $\mu \in \mathbb{R}$, attained at $\hat{\mu} = \bar{y}$. -/
theorem sSup_normalPrecLik_null_eq (n : ℕ) {h0 : ℝ} (hh0 : 0 < h0) (y : Fin n → ℝ) :
    sSup (range fun μ ↦ normalPrecLik n μ h0 y) =
      (2 * π) ^ (-(n : ℝ) / 2) * h0 ^ ((n : ℝ) / 2) * exp (-h0 * sampleSS y / 2) := by
  rw [← image_univ]
  refine csSup_image_eq_of_attained (x₀ := sampleMean y) (mem_univ _) ?_ ?_
  · rw [normalPrecLik, sum_sq_sub_eq_sampleSS_add, sub_self, sq, mul_zero, mul_zero, add_zero]
    congr 2; ring
  · intro μ _
    rw [normalPrecLik, sum_sq_sub_eq_sampleSS_add]
    have hexp_le : -h0 / 2 * (sampleSS y + (n : ℝ) * (μ - sampleMean y) ^ 2) ≤
        -h0 * sampleSS y / 2 := by
      have : 0 ≤ h0 / 2 * ((n : ℝ) * (μ - sampleMean y) ^ 2) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp_le) (by positivity)

/-- Maximum of the full likelihood over $(\mu, h) \in \mathbb{R} \times (0, \infty)$ for $n \ge 1$
and $S_n^2(\mathbf{y}) > 0$, attained at $(\hat{\mu}, \hat{h}) = (\bar{y}, n / S_n^2)$. -/
theorem sSup_normalPrecLik_full_eq {n : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ} (hSS : 0 < sampleSS y) :
    sSup ((fun p : ℝ × ℝ ↦ normalPrecLik n p.1 p.2 y) '' {p : ℝ × ℝ | 0 < p.2}) =
      (2 * π) ^ (-(n : ℝ) / 2) * ((n : ℝ) / sampleSS y) ^ ((n : ℝ) / 2) * exp (-(n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine csSup_image_eq_of_attained (x₀ := (sampleMean y, (n : ℝ) / sampleSS y))
      (div_pos hn_pos hSS) ?_ ?_
  · dsimp only
    rw [normalPrecLik, sum_sq_sub_eq_sampleSS_add, sub_self, sq, mul_zero, mul_zero, add_zero]
    congr 2; field_simp [hSS.ne']
  · rintro ⟨μ, h⟩ (hh : 0 < h)
    dsimp only
    rw [normalPrecLik, sum_sq_sub_eq_sampleSS_add]
    have hμ_le : exp (-h / 2 * (sampleSS y + (n : ℝ) * (μ - sampleMean y) ^ 2)) ≤
        exp (-h * sampleSS y / 2) := by
      apply exp_le_exp.mpr
      have : 0 ≤ h / 2 * ((n : ℝ) * (μ - sampleMean y) ^ 2) := by positivity
      linarith
    set t : ℝ := h * sampleSS y / n
    have ht_exp : t * exp (-t) ≤ exp (-1) := by
      have h1 := mul_le_mul_of_nonneg_right
        (by simpa using add_one_le_exp (t - 1) : t ≤ exp (t - 1)) (exp_pos (-t)).le
      rwa [show exp (t - 1) * exp (-t) = exp (-1) by rw [← exp_add]; congr 1; ring] at h1
    have hrpow_le : (t * exp (-t)) ^ ((n : ℝ) / 2) ≤ (exp (-1)) ^ ((n : ℝ) / 2) :=
      rpow_le_rpow (by positivity) ht_exp (by positivity)
    have hlhs_t : ((n : ℝ) / sampleSS y) ^ ((n : ℝ) / 2) * (t * exp (-t)) ^ ((n : ℝ) / 2) =
        h ^ ((n : ℝ) / 2) * exp (-h * sampleSS y / 2) := by
      rw [mul_rpow (by positivity) (exp_pos _).le, ← exp_mul, ← mul_assoc,
        ← mul_rpow (by positivity) (by positivity),
        show (n : ℝ) / sampleSS y * t = h by simp only [t]; field_simp [hSS.ne', hn_pos.ne'],
        show -t * ((n : ℝ) / 2) = -h * sampleSS y / 2 by simp only [t]; field_simp [hn_pos.ne']]
    have hrhs_t : (exp (-1)) ^ ((n : ℝ) / 2) = exp (-(n : ℝ) / 2) := by
      rw [← exp_mul]; congr 1; ring
    have hstep1 := mul_le_mul_of_nonneg_left hμ_le
      (by positivity : 0 ≤ (2 * π) ^ (-(n : ℝ) / 2) * h ^ ((n : ℝ) / 2))
    have hstep2 : h ^ ((n : ℝ) / 2) * exp (-h * sampleSS y / 2) ≤
        ((n : ℝ) / sampleSS y) ^ ((n : ℝ) / 2) * exp (-(n : ℝ) / 2) := by
      rw [← hlhs_t, ← hrhs_t]; exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    exact hstep1.trans
      (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hstep2 (by positivity))

/-- Exact closed form of the profile likelihood ratio for $n \ge 1$, $h_0 > 0$, and
$S_n^2(\mathbf{y}) > 0$:
$LR_{01}(\mathbf{y}) = (h_0 S_n^2 / n)^{n/2} \exp(-\frac{1}{2}(h_0 S_n^2 - n))$. -/
theorem normalPrecLR01_eq {n : ℕ} {h0 : ℝ} (hn : 1 ≤ n) (hh0 : 0 < h0) {y : Fin n → ℝ}
    (hSS : 0 < sampleSS y) :
    normalPrecLR01 n h0 y =
      (h0 * sampleSS y / (n : ℝ)) ^ ((n : ℝ) / 2) *
        exp (-((1 : ℝ) / 2) * (h0 * sampleSS y - (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2pi_ne : (2 * π) ^ (-(n : ℝ) / 2) ≠ 0 := by positivity
  have hnS_ne : ((n : ℝ) / sampleSS y) ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  rw [normalPrecLR01, sSup_normalPrecLik_null_eq n hh0 y, sSup_normalPrecLik_full_eq hn hSS]
  have hrpow : h0 ^ ((n : ℝ) / 2) / ((n : ℝ) / sampleSS y) ^ ((n : ℝ) / 2) =
      (h0 * sampleSS y / (n : ℝ)) ^ ((n : ℝ) / 2) := by
    rw [← div_rpow hh0.le (by positivity)]; congr 1; field_simp [hSS.ne', hn_pos.ne']
  have hexp : exp (-h0 * sampleSS y / 2) / exp (-(n : ℝ) / 2) =
      exp (-((1 : ℝ) / 2) * (h0 * sampleSS y - (n : ℝ))) := by
    rw [← exp_sub]; congr 1; ring
  rw [← hrpow, ← hexp]
  field_simp [h2pi_ne, hnS_ne, (exp_pos (-(n : ℝ) / 2)).ne']

/-- Whenever $h_0 S_n^2(\mathbf{y}) = n$ with $n \ge 2$ and $h_0 > 0$, the true profile likelihood
ratio equals $1$, whereas the formula $(S_n^2 h_0)^{n/2} \exp(-\frac{n}{2}(h_0 S_n^2 - 1))$ equals
$n^{n/2} \exp(-\frac{n}{2}(n - 1)) < 1$ (and in particular is not $1$). -/
theorem normalPrecLR01_discrepancy_of_mul_eq_nat {n : ℕ} {h0 : ℝ} (hn : 2 ≤ n) (hh0 : 0 < h0)
    {y : Fin n → ℝ} (hS : h0 * sampleSS y = n) :
    normalPrecLR01 n h0 y = 1 ∧
      (sampleSS y * h0) ^ ((n : ℝ) / 2) * exp (-((n : ℝ) / 2) * (h0 * sampleSS y - 1)) =
        (n : ℝ) ^ ((n : ℝ) / 2) * exp (-((n : ℝ) / 2) * ((n : ℝ) - 1)) ∧
      (n : ℝ) ^ ((n : ℝ) / 2) * exp (-((n : ℝ) / 2) * ((n : ℝ) - 1)) ≠ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hSS : 0 < sampleSS y := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hh0.le hle]
  refine ⟨?_, by rw [mul_comm (sampleSS y) h0, hS], ?_⟩
  · rw [normalPrecLR01_eq (by omega) hh0 hSS, hS, div_self hn_pos.ne', one_rpow, sub_self,
      mul_zero, exp_zero, mul_one]
  · have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    have hlt_exp : (n : ℝ) < exp ((n : ℝ) - 1) := by
      linarith [add_one_lt_exp (by linarith : (n : ℝ) - 1 ≠ 0)]
    have hbase_lt : (n : ℝ) * exp (-((n : ℝ) - 1)) < 1 := by
      have h := mul_lt_mul_of_pos_right hlt_exp (exp_pos (-((n : ℝ) - 1)))
      rwa [← exp_add, add_neg_cancel, exp_zero] at h
    have hrpow_lt := rpow_lt_rpow (by positivity) hbase_lt (by positivity : 0 < (n : ℝ) / 2)
    rw [one_rpow, mul_rpow hn_pos.le (exp_pos _).le, ← exp_mul,
      show -((n : ℝ) - 1) * ((n : ℝ) / 2) = -((n : ℝ) / 2) * ((n : ℝ) - 1) by ring] at hrpow_lt
    exact hrpow_lt.ne

/-- Concrete witness at $n = 2$, $h_0 = 1$, $\mathbf{y} = (1, -1)$ confirming $h_0 S_2^2 = 2$,
$LR_{01}(\mathbf{y}) = 1$, and $(S_2^2 h_0)^{2/2} \exp(-\frac{2}{2}(h_0 S_2^2 - 1)) = 2 e^{-1} \neq
1$. -/
theorem normalPrecLR01_counterexample_fin_two :
    let y : Fin 2 → ℝ := ![1, -1]
    1 * sampleSS y = (2 : ℕ) ∧
      normalPrecLR01 2 1 y = 1 ∧
      (sampleSS y * 1) ^ ((2 : ℝ) / 2) * exp (-((2 : ℝ) / 2) * (1 * sampleSS y - 1)) ≠
        normalPrecLR01 2 1 y := by
  dsimp only
  have hS : (1 : ℝ) * sampleSS (![1, -1] : Fin 2 → ℝ) = (2 : ℕ) := by
    rw [sampleSS_fin_two]; norm_num
  obtain ⟨hlr, hform, hne⟩ := normalPrecLR01_discrepancy_of_mul_eq_nat (le_refl 2) zero_lt_one hS
  refine ⟨hS, hlr, ?_⟩
  norm_num at hform hne ⊢
  rw [hlr]
  simpa using hform.trans_ne hne

/-! ### Least favorable priors and intrinsic prior -/

/-- Joint least favorable prior density on $(\mu, h)$ induced by a minimal training sample of mean
$\bar{y}_s$ and optimal difference $\hat{d} = \sqrt{2 / h_0}$ (so $\hat{d}^2 / 2 = 1 / h_0$). -/
def normalPrecJointLF (h0 ybarS μ h : ℝ) : ℝ :=
  if 0 < h then exp (-h / 2 * (1 / h0 + 2 * (μ - ybarS) ^ 2)) * √(2 / h0) / (2 * π) else 0

theorem normalPrecJointLF_of_pos {h0 ybarS μ h : ℝ} (hh : 0 < h) :
    normalPrecJointLF h0 ybarS μ h =
      exp (-h / 2 * (1 / h0 + 2 * (μ - ybarS) ^ 2)) * √(2 / h0) / (2 * π) := by
  rw [normalPrecJointLF, ite_eq_left hh]

theorem normalPrecJointLF_of_nonpos {h0 ybarS μ h : ℝ} (hh : h ≤ 0) :
    normalPrecJointLF h0 ybarS μ h = 0 := by
  rw [normalPrecJointLF, ite_eq_right (not_lt.mpr hh)]

/-- For any minimal training sample $\mathbf{y}^* : \mathrm{Fin}\ 2 \to \mathbb{R}$ satisfying
$|y_0^* - y_1^*| = \sqrt{2 / h_0}$, the posterior density of $(\mu, h)$ under
$\pi_1(\mu, h) = C_1 / h$ coincides for $h > 0$ with `normalPrecJointLF`. -/
theorem normalPrecJointLF_eq_posterior {h0 C1 μ h : ℝ} (hh0 : 0 < h0) (hC1 : 0 < C1) (hh : 0 < h)
    {yStar : Fin 2 → ℝ} (hd : |yStar 0 - yStar 1| = √(2 / h0)) :
    normalPrecLik 2 μ h yStar * (C1 / h) / normalPrecMarginal1 2 C1 yStar =
      normalPrecJointLF h0 (sampleMean yStar) μ h := by
  have hd_sq : (yStar 0 - yStar 1) ^ 2 = 2 / h0 := by
    calc (yStar 0 - yStar 1) ^ 2 = |yStar 0 - yStar 1| ^ 2 := (sq_abs _).symm
    _ = (√(2 / h0)) ^ 2 := by rw [hd]
    _ = 2 / h0 := sq_sqrt (div_nonneg zero_le_two hh0.le)
  have hSS_eq : sampleSS yStar = 1 / h0 := by
    rw [sampleSS_fin_two, hd_sq]; field_simp [hh0.ne']
  rw [normalPrecMarginal1_eq (le_refl 2) C1 (by rw [hSS_eq]; positivity),
    normalPrecJointLF_of_pos hh, normalPrecLik, sum_sq_sub_eq_sampleSS_add, hSS_eq]
  push_cast
  rw [show (-(2 : ℝ) / 2) = -1 by norm_num, show ((2 : ℝ) / 2) = 1 by norm_num,
    show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num,
    show -((2 : ℝ) - 1) / 2 = -((1 : ℝ) / 2) by norm_num,
    show (-1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num,
    rpow_neg_one, rpow_one, Gamma_one_half_eq,
    show (2 : ℝ) / (1 / h0) = 2 * h0 by field_simp [hh0.ne']]
  have hunit : (2 * π) ^ (-((1 : ℝ) / 2)) * (2 : ℝ) ^ (-((1 : ℝ) / 2)) * √π *
      (2 * h0) ^ ((1 : ℝ) / 2) = 1 / √(2 / h0) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow, div_pow, one_pow, sq_sqrt pi_pos.le,
      sq_sqrt (div_nonneg zero_le_two hh0.le)]
    rw [← rpow_natCast ((2 * π) ^ (-((1 : ℝ) / 2))) 2, ← rpow_mul (by positivity),
      ← rpow_natCast ((2 : ℝ) ^ (-((1 : ℝ) / 2))) 2, ← rpow_mul zero_le_two,
      ← rpow_natCast ((2 * h0) ^ ((1 : ℝ) / 2)) 2, ← rpow_mul (by positivity),
      show -((1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num,
      show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num, rpow_neg_one, rpow_neg_one, rpow_one]
    field_simp [pi_ne_zero, hh0.ne']
  have hdenom : C1 * (2 * π) ^ (-((1 : ℝ) / 2)) * (2 : ℝ) ^ (-((1 : ℝ) / 2)) * √π *
      (2 * h0) ^ ((1 : ℝ) / 2) = C1 / √(2 / h0) := by
    calc _ = C1 * ((2 * π) ^ (-((1 : ℝ) / 2)) * (2 : ℝ) ^ (-((1 : ℝ) / 2)) * √π *
          (2 * h0) ^ ((1 : ℝ) / 2)) := by ring
      _ = C1 / √(2 / h0) := by rw [hunit]; ring
  rw [hdenom]
  have hsqrt_ne : √(2 / h0) ≠ 0 := by positivity
  field_simp [hh.ne', pi_ne_zero, hC1.ne', hsqrt_ne]

/-- Marginal least favorable prior density $\pi^{\mathrm{LF}}(h) = \int_{\mathbb{R}}
\pi^{\mathrm{LF}}(\mu, h) \, d\mu$ for the precision parameter $h$. -/
def normalPrecPriorLFH (h0 ybarS h : ℝ) : ℝ :=
  ∫ μ, normalPrecJointLF h0 ybarS μ h

/-- Integrating $\mu \in \mathbb{R}$ out of `normalPrecJointLF` gives
$\pi^{\mathrm{LF}}(h) = (2\pi h h_0)^{-1/2} \exp(-h / (2 h_0))$ for $h_0 > 0$ and $h > 0$. -/
theorem normalPrecPriorLFH_eq {h0 : ℝ} (hh0 : 0 < h0) (ybarS : ℝ) {h : ℝ} (hh : 0 < h) :
    normalPrecPriorLFH h0 ybarS h =
      1 / √(2 * π * h * h0) * exp (-h / (2 * h0)) := by
  have hrewrite : (fun μ : ℝ ↦ normalPrecJointLF h0 ybarS μ h) =
      fun μ ↦ (√(2 / h0) / (2 * π) * exp (-h / (2 * h0))) * exp (-h * (μ - ybarS) ^ 2) := by
    ext μ
    rw [normalPrecJointLF_of_pos hh, show -h / 2 * (1 / h0 + 2 * (μ - ybarS) ^ 2) =
      -h / (2 * h0) + -h * (μ - ybarS) ^ 2 by ring, exp_add]
    ring
  rw [normalPrecPriorLFH, hrewrite, integral_const_mul_exp_neg_mul_sq_sub]
  have hpref : √(2 / h0) / (2 * π) * √(π / h) = 1 / √(2 * π * h * h0) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow, div_pow, one_pow]
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt (by positivity)]
    field_simp [pi_ne_zero, hh.ne', hh0.ne']
  rw [← hpref]; ring

/-- For $h_0 > 0$ and $h > 0$, the least favorable marginal precision prior equals the Gamma
density `gammaPDFReal (1 / 2) (1 / (2 * h0)) h` with shape $1/2$ and rate $1 / (2 h_0)$. -/
theorem normalPrecPriorLFH_eq_gammaPDFReal {h0 : ℝ} (hh0 : 0 < h0) (ybarS : ℝ) {h : ℝ}
    (hh : 0 < h) :
    normalPrecPriorLFH h0 ybarS h = gammaPDFReal (1 / 2) (1 / (2 * h0)) h := by
  rw [normalPrecPriorLFH_eq hh0 ybarS hh, gammaPDFReal, ite_eq_left hh.le, Gamma_one_half_eq]
  have hpref : 1 / √(2 * π * h * h0) =
      (1 / (2 * h0)) ^ ((1 : ℝ) / 2) / √π * h ^ ((1 : ℝ) / 2 - 1) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow, div_pow, one_pow]
    rw [sq_sqrt (by positivity), sq_sqrt pi_pos.le,
      ← rpow_natCast ((1 / (2 * h0)) ^ ((1 : ℝ) / 2)) 2, ← rpow_mul (by positivity),
      ← rpow_natCast (h ^ ((1 : ℝ) / 2 - 1)) 2, ← rpow_mul hh.le,
      show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num,
      show ((1 : ℝ) / 2 - 1) * (2 : ℕ) = -1 by norm_num, rpow_one, rpow_neg_one]
    field_simp [pi_ne_zero, hh.ne', hh0.ne']
  rw [hpref, show -h / (2 * h0) = -(1 / (2 * h0) * h) by ring]

/-- The least favorable marginal prior $\pi^{\mathrm{LF}}(h)$ integrates to $1$ over
$(0, \infty)$. -/
theorem integral_normalPrecPriorLFH_Ioi_eq_one {h0 : ℝ} (hh0 : 0 < h0) (ybarS : ℝ) :
    (∫ h in Ioi 0, normalPrecPriorLFH h0 ybarS h) = 1 := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hr : 0 < 1 / (2 * h0) := by positivity
  have hcongr : ∀ h ∈ Ioi (0 : ℝ), normalPrecPriorLFH h0 ybarS h =
      ((1 / (2 * h0)) ^ ((1 : ℝ) / 2) / Gamma (1 / 2)) *
        (h ^ ((1 : ℝ) / 2 - 1) * exp (-(1 / (2 * h0) * h))) := by
    intro h hh
    rw [mem_Ioi] at hh
    rw [normalPrecPriorLFH_eq_gammaPDFReal hh0 ybarS hh, gammaPDFReal, ite_eq_left hh.le]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_const_mul_rpow_exp_neg_mul_Ioi _ ha hr,
    show (1 : ℝ) / (1 / (2 * h0)) = 2 * h0 by field_simp [hh0.ne']]
  calc _ = ((1 / (2 * h0)) ^ ((1 : ℝ) / 2) * (2 * h0) ^ ((1 : ℝ) / 2)) *
        (Gamma (1 / 2) / Gamma (1 / 2)) := by ring
    _ = 1 := by
        rw [← mul_rpow (by positivity) (by positivity), one_div_mul_cancel (by positivity),
          one_rpow, div_self (Gamma_pos_of_pos ha).ne', mul_one]

/-- Marginal least favorable prior density $\pi^{\mathrm{LF}}(\mu) = \int_0^\infty
\pi^{\mathrm{LF}}(\mu, h) \, dh$ for the location parameter $\mu$ under $H_1$. -/
def normalPrecPriorLFMu (h0 ybarS μ : ℝ) : ℝ :=
  ∫ h in Ioi 0, normalPrecJointLF h0 ybarS μ h

/-- Integrating $h > 0$ out of `normalPrecJointLF` yields
$\pi^{\mathrm{LF}}(\mu) = \frac{\sqrt{2 / h_0}}{2\pi ((2 h_0)^{-1} + (\mu - \bar{y}_s)^2)}$ for
$h_0 > 0$. -/
theorem normalPrecPriorLFMu_eq {h0 : ℝ} (hh0 : 0 < h0) (ybarS μ : ℝ) :
    normalPrecPriorLFMu h0 ybarS μ =
      √(2 / h0) / (2 * π * (1 / (2 * h0) + (μ - ybarS) ^ 2)) := by
  set r : ℝ := 1 / (2 * h0) + (μ - ybarS) ^ 2
  have hr : 0 < r := by positivity
  have hcongr : ∀ h ∈ Ioi (0 : ℝ), normalPrecJointLF h0 ybarS μ h =
      (√(2 / h0) / (2 * π)) * (h ^ ((1 : ℝ) - 1) * exp (-(r * h))) := by
    intro h hh
    rw [mem_Ioi] at hh
    rw [normalPrecJointLF_of_pos hh, sub_self, rpow_zero, one_mul,
      show -h / 2 * (1 / h0 + 2 * (μ - ybarS) ^ 2) = -(r * h) by simp only [r]; ring]
    ring
  rw [normalPrecPriorLFMu, setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_const_mul_rpow_exp_neg_mul_Ioi _ zero_lt_one hr, rpow_one, Gamma_one, mul_one]
  change √(2 / h0) / (2 * π) * (1 / r) = √(2 / h0) / (2 * π * r)
  field_simp [pi_ne_zero, hr.ne']

/-- For $h_0 > 0$, the least favorable marginal prior $\pi^{\mathrm{LF}}(\mu)$ is the exact Cauchy
density `cauchyPDFReal ybarS (.mk (1 / √(2 * h0)) _) μ` with location $\bar{y}_s$ and scale
$\gamma = (2 h_0)^{-1/2}$. -/
theorem normalPrecPriorLFMu_eq_cauchyPDFReal {h0 : ℝ} (hh0 : 0 < h0) (ybarS μ : ℝ) :
    normalPrecPriorLFMu h0 ybarS μ =
      cauchyPDFReal ybarS (.mk (1 / √(2 * h0)) (by positivity)) μ := by
  rw [normalPrecPriorLFMu_eq hh0 ybarS μ, cauchyPDFReal_def]
  simp only [NNReal.coe_mk]
  have hsq : (1 / √(2 * h0)) ^ 2 = 1 / (2 * h0) := by
    rw [div_pow, one_pow, sq_sqrt (by positivity)]
  have hpref : √(2 / h0) / (2 * π) = π⁻¹ * (1 / √(2 * h0)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow, div_pow, one_pow]
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
    field_simp [pi_ne_zero, hh0.ne']
  rw [hsq, ← hpref]
  have hden : 0 < 1 / (2 * h0) + (μ - ybarS) ^ 2 := by positivity
  have hden' : (μ - ybarS) ^ 2 + 1 / (2 * h0) ≠ 0 := by linarith
  field_simp [pi_ne_zero, hden.ne', hden']
  ring

/-- At $h_0 = 1$, the Cauchy scale $(2 h_0)^{-1/2} = 1 / \sqrt{2}$ is strictly distinct from
$\sqrt{2 h_0} = \sqrt{2}$. -/
theorem normalPrecCauchyScale_ne_sqrt :
    (1 : ℝ) / √(2 * (1 : ℝ)) ≠ √(2 * (1 : ℝ)) := by
  intro h
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
  norm_num [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq

/-- At $h_0 = 1$ and $\bar{y}_s = 0$, the marginal least favorable prior $\pi^{\mathrm{LF}}(\mu)$
is not proportional (even up to an arbitrary scalar $c \in \mathbb{R}$) to a Cauchy density with
scale $\sqrt{2}$. -/
theorem not_exists_const_mul_cauchyPDFReal_sqrt :
    ¬ ∃ c : ℝ, ∀ μ : ℝ,
      normalPrecPriorLFMu 1 0 μ = c * cauchyPDFReal 0 (.mk √2 (by positivity)) μ := by
  rintro ⟨c, hc⟩
  have h0 := hc 0; have h1 := hc 1
  rw [normalPrecPriorLFMu_eq zero_lt_one, cauchyPDFReal_def] at h0 h1
  simp only [NNReal.coe_mk, sq_sqrt zero_le_two] at h0 h1
  have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
  have hsqrt2 : (√(2 : ℝ)) ≠ 0 := by positivity
  field_simp [hpi, hsqrt2] at h0 h1
  linarith [sq_sqrt zero_le_two]

/-- Canonical minimal training sample of mean $\bar{y}_s$ achieving the optimal spread
$y_0^* - y_1^* = \sqrt{2 / h_0}$. -/
def normalPrecTrainingSampleLF (h0 ybarS : ℝ) : Fin 2 → ℝ :=
  ![ybarS + √(1 / (2 * h0)), ybarS - √(1 / (2 * h0))]

/-- Least favorable location prior $\pi_0^{\mathrm{LF}}(\mu)$ under $H_0$, defined as the posterior
density of $\mu$ given `normalPrecTrainingSampleLF h0 ybarS` under $\pi_0(\mu) = 1$. -/
def normalPrecPriorLF0Mu (h0 ybarS μ : ℝ) : ℝ :=
  normalPrecLik 2 μ h0 (normalPrecTrainingSampleLF h0 ybarS) /
    normalPrecMarginal0 2 h0 1 (normalPrecTrainingSampleLF h0 ybarS)

/-- Under $H_0$, the posterior location density given any minimal training sample
$\mathbf{y}^* : \mathrm{Fin}\ 2 \to \mathbb{R}$ and any $C_0 > 0$ depends on $\mathbf{y}^*$ only
through $\bar{y}_s = \mathrm{sampleMean}\ \mathbf{y}^*$ and equals
$\sqrt{h_0 / \pi} \exp(-h_0 (\mu - \bar{y}_s)^2)$. -/
theorem normalPrecPosterior0_fin_two_eq {h0 C0 : ℝ} (hh0 : 0 < h0) (hC0 : 0 < C0)
    (yStar : Fin 2 → ℝ) (μ : ℝ) :
    normalPrecLik 2 μ h0 yStar * C0 / normalPrecMarginal0 2 h0 C0 yStar =
      √(h0 / π) * exp (-h0 * (μ - sampleMean yStar) ^ 2) := by
  rw [normalPrecMarginal0_eq (by omega) hh0 C0 yStar, normalPrecLik, sum_sq_sub_eq_sampleSS_add]
  push_cast
  rw [show -h0 / 2 * (sampleSS yStar + (2 : ℝ) * (μ - sampleMean yStar) ^ 2) =
      -h0 * sampleSS yStar / 2 + -h0 * (μ - sampleMean yStar) ^ 2 by ring, exp_add,
    show (-(2 : ℝ) / 2) = -1 by norm_num, show ((2 : ℝ) / 2) = 1 by norm_num,
    show -((2 : ℝ) - 1) / 2 = -((1 : ℝ) / 2) by norm_num,
    show ((2 : ℝ) - 1) / 2 = (1 : ℝ) / 2 by norm_num,
    show (-1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, rpow_neg_one, rpow_one]
  have hratio : (2 * π)⁻¹ * h0 /
      ((2 * π) ^ (-((1 : ℝ) / 2)) * (2 : ℝ) ^ (-((1 : ℝ) / 2)) * h0 ^ ((1 : ℝ) / 2)) =
      √(h0 / π) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow, div_pow, sq_sqrt (div_nonneg hh0.le pi_pos.le)]
    rw [← rpow_natCast ((2 * π) ^ (-((1 : ℝ) / 2))) 2, ← rpow_mul (by positivity),
      ← rpow_natCast ((2 : ℝ) ^ (-((1 : ℝ) / 2))) 2, ← rpow_mul zero_le_two,
      ← rpow_natCast (h0 ^ ((1 : ℝ) / 2)) 2, ← rpow_mul hh0.le,
      show -((1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num,
      show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num, rpow_neg_one, rpow_neg_one, rpow_one]
    field_simp [pi_ne_zero, hh0.ne']
  have hden_ne : (2 * π) ^ (-((1 : ℝ) / 2)) * (2 : ℝ) ^ (-((1 : ℝ) / 2)) *
      h0 ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
  rw [← hratio]
  field_simp [hC0.ne', hden_ne, (exp_pos (-h0 * sampleSS yStar / 2)).ne']

/-- Under $H_0$ ($h_0 > 0$), the least favorable location prior $\pi_0^{\mathrm{LF}}(\mu)$ is the
exact Gaussian density `gaussianPDFReal ybarS (.mk (2 * h0)⁻¹ _) μ` with mean $\bar{y}_s$ and
precision $2 h_0$ (variance $(2 h_0)^{-1}$). -/
theorem normalPrecPriorLF0Mu_eq_gaussianPDFReal {h0 : ℝ} (hh0 : 0 < h0) (ybarS μ : ℝ) :
    normalPrecPriorLF0Mu h0 ybarS μ =
      gaussianPDFReal ybarS (.mk (2 * h0)⁻¹ (by positivity)) μ := by
  have hmean : sampleMean (normalPrecTrainingSampleLF h0 ybarS) = ybarS := by
    rw [sampleMean_fin_two, normalPrecTrainingSampleLF]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hpost :=
    normalPrecPosterior0_fin_two_eq hh0 zero_lt_one (normalPrecTrainingSampleLF h0 ybarS) μ
  rw [mul_one, hmean] at hpost
  rw [normalPrecPriorLF0Mu, hpost, gaussianPDFReal]
  simp only [NNReal.coe_mk]
  have hpref : √(h0 / π) = (√(2 * π * (2 * h0)⁻¹))⁻¹ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [inv_pow, sq_sqrt (div_nonneg hh0.le pi_pos.le), sq_sqrt (by positivity)]
    field_simp [pi_ne_zero, hh0.ne']
  rw [hpref, show -h0 * (μ - ybarS) ^ 2 = -(μ - ybarS) ^ 2 / (2 * (2 * h0)⁻¹) by
    field_simp [hh0.ne']]

/-- Intrinsic prior density $\pi^I(h) = \frac{1}{\pi h_0} \frac{(h / h_0)^{-1/2}}{h / h_0 + 1}$
on $(0, \infty)$ for the precision parameter $h$. -/
def normalPrecIntrinsicPriorH (h0 h : ℝ) : ℝ :=
  if 0 < h0 ∧ 0 < h then 1 / (π * h0) * ((h / h0) ^ (-(1 : ℝ) / 2) / (h / h0 + 1)) else 0

theorem normalPrecIntrinsicPriorH_of_pos {h0 h : ℝ} (hh0 : 0 < h0) (hh : 0 < h) :
    normalPrecIntrinsicPriorH h0 h =
      1 / (π * h0) * ((h / h0) ^ (-(1 : ℝ) / 2) / (h / h0 + 1)) := by
  rw [normalPrecIntrinsicPriorH, ite_eq_left ⟨hh0, hh⟩]

/-- Expectation representation of the intrinsic precision prior: integrating the training-sample
conditional posterior `gammaPDFReal (1 / 2) w h` against $w = (y_0^* - y_1^*)^2 / 4 \sim
\mathrm{Gamma}(1/2, h_0)$ under $H_0$ yields `normalPrecIntrinsicPriorH h0 h`. -/
theorem normalPrecIntrinsicPriorH_eq_expectation {h0 h : ℝ} (hh0 : 0 < h0) (hh : 0 < h) :
    (∫ w in Ioi 0, gammaPDFReal (1 / 2) w h * gammaPDFReal (1 / 2) h0 w) =
      normalPrecIntrinsicPriorH h0 h := by
  have hsum_pos : 0 < h + h0 := add_pos hh hh0
  have hcongr : ∀ w ∈ Ioi (0 : ℝ),
      gammaPDFReal (1 / 2) w h * gammaPDFReal (1 / 2) h0 w =
        (h0 ^ ((1 : ℝ) / 2) * h ^ (-(1 : ℝ) / 2) / π) *
          (w ^ ((1 : ℝ) - 1) * exp (-((h + h0) * w))) := by
    intro w hw
    rw [mem_Ioi] at hw
    rw [gammaPDFReal, ite_eq_left hh.le, gammaPDFReal, ite_eq_left hw.le, Gamma_one_half_eq,
      show h ^ ((1 : ℝ) / 2 - 1) = h ^ (-(1 : ℝ) / 2) by norm_num]
    calc _ = (h0 ^ ((1 : ℝ) / 2) * h ^ (-(1 : ℝ) / 2) / (√π * √π)) *
          ((w ^ ((1 : ℝ) / 2) * w ^ ((1 : ℝ) / 2 - 1)) *
            (exp (-(w * h)) * exp (-(h0 * w)))) := by ring
      _ = _ := by
          rw [mul_self_sqrt pi_pos.le, ← rpow_add hw, show (1 : ℝ) / 2 + (1 / 2 - 1) = 1 - 1 by
            norm_num, ← exp_add, show -(w * h) + -(h0 * w) = -((h + h0) * w) by ring]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_const_mul_rpow_exp_neg_mul_Ioi _ zero_lt_one hsum_pos, rpow_one, Gamma_one,
    mul_one, normalPrecIntrinsicPriorH_of_pos hh0 hh,
    show (h / h0) ^ (-(1 : ℝ) / 2) = h ^ (-(1 : ℝ) / 2) * h0 ^ ((1 : ℝ) / 2) by
      rw [div_rpow hh.le hh0.le, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by norm_num,
        rpow_neg hh0.le, div_inv_eq_mul]]
  field_simp [pi_ne_zero, hh0.ne', hsum_pos.ne']

/-- For $h_0 > 0$ and $h > 0$, the intrinsic prior $\pi^I(h)$ is the scaled beta-prime density
$h_0^{-1} \cdot \mathrm{betaPrimePDFReal}\ (1/2)\ (1/2)\ (h / h_0)$. -/
theorem normalPrecIntrinsicPriorH_eq_betaPrimePDFReal {h0 h : ℝ} (hh0 : 0 < h0) (hh : 0 < h) :
    normalPrecIntrinsicPriorH h0 h =
      h0⁻¹ * TauCeti.Probability.betaPrimePDFReal (1 / 2) (1 / 2) (h / h0) := by
  rw [normalPrecIntrinsicPriorH_of_pos hh0 hh,
    TauCeti.Probability.betaPrimePDFReal_of_pos (by norm_num) (by norm_num) (div_pos hh hh0),
    ProbabilityTheory.beta, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Gamma_one, div_one,
    Gamma_one_half_eq, mul_self_sqrt pi_pos.le, show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num,
    show -((1 : ℝ) / 2) - 1 / 2 = -1 by norm_num, rpow_neg_one]
  field_simp [pi_ne_zero, hh0.ne', (by positivity : (1 + h / h0 : ℝ) ≠ 0),
    (by positivity : (h / h0 + 1 : ℝ) ≠ 0)]
  ring

/-! ### Least favorable marginals, Bayes factor, translation invariance, and asymptotics -/

/-- Null marginal density $m_0^{\mathrm{LF}}(\mathbf{y}) = \int_{\mathbb{R}} L(\mu, h_0; \mathbf{y})
\pi_0^{\mathrm{LF}}(\mu) \, d\mu$ under the least favorable prior. -/
def normalPrecMarginalLF0 (n : ℕ) (h0 ybarS : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ μ, normalPrecLik n μ h0 y * normalPrecPriorLF0Mu h0 ybarS μ

/-- Alternative marginal density $m_1^{\mathrm{LF}}(\mathbf{y}) = \int_0^\infty \int_{\mathbb{R}}
L(\mu, h; \mathbf{y}) \pi^{\mathrm{LF}}(\mu, h) \, d\mu \, dh$ under the joint least favorable
prior. -/
def normalPrecMarginalLF1 (n : ℕ) (h0 ybarS : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ h in Ioi 0, ∫ μ, normalPrecLik n μ h y * normalPrecJointLF h0 ybarS μ h

/-- Least favorable Bayes factor $B_{01}^{\mathrm{LF}}(\mathbf{y}) =
m_0^{\mathrm{LF}}(\mathbf{y}) / m_1^{\mathrm{LF}}(\mathbf{y})$ in favor of $H_0$. -/
def normalPrecB01LF (n : ℕ) (h0 ybarS : ℝ) (y : Fin n → ℝ) : ℝ :=
  normalPrecMarginalLF0 n h0 ybarS y / normalPrecMarginalLF1 n h0 ybarS y

/-- Centered least favorable Bayes factor obtained by selecting $\bar{y}_s = \bar{y}$ on the
optimal training-sample orbit. -/
def normalPrecB01LFCentered (n : ℕ) (h0 : ℝ) (y : Fin n → ℝ) : ℝ :=
  normalPrecB01LF n h0 (sampleMean y) y

private lemma complete_sq_lf (n : ℕ) (μ ybar ybarS : ℝ) :
    (n : ℝ) * (μ - ybar) ^ 2 + 2 * (μ - ybarS) ^ 2 =
      ((n : ℝ) + 2) * (μ - ((n : ℝ) * ybar + 2 * ybarS) / ((n : ℝ) + 2)) ^ 2 +
        2 * (n : ℝ) / ((n : ℝ) + 2) * (ybar - ybarS) ^ 2 := by
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hn2]; ring

/-- Closed-form null least favorable marginal $m_0^{\mathrm{LF}}(\mathbf{y})$ for $h_0 > 0$:
$(2\pi)^{-n/2} \sqrt{2 / (n + 2)}\, h_0^{n/2} \exp(-\frac{h_0}{2}[S_n^2 +
\frac{2n}{n+2}(\bar{y} - \bar{y}_s)^2])$. -/
theorem normalPrecMarginalLF0_eq (n : ℕ) {h0 : ℝ} (hh0 : 0 < h0) (ybarS : ℝ)
    (y : Fin n → ℝ) :
    normalPrecMarginalLF0 n h0 ybarS y =
      (2 * π) ^ (-(n : ℝ) / 2) * √(2 / ((n : ℝ) + 2)) * h0 ^ ((n : ℝ) / 2) *
        exp (-(h0 / 2) *
          (sampleSS y + 2 * (n : ℝ) / ((n : ℝ) + 2) * (sampleMean y - ybarS) ^ 2)) := by
  set mHat : ℝ := ((n : ℝ) * sampleMean y + 2 * ybarS) / ((n : ℝ) + 2)
  set Q0 : ℝ := sampleSS y + 2 * (n : ℝ) / ((n : ℝ) + 2) * (sampleMean y - ybarS) ^ 2
  have hn2_pos : 0 < (n : ℝ) + 2 := by positivity
  have hrewrite : (fun μ : ℝ ↦ normalPrecLik n μ h0 y * normalPrecPriorLF0Mu h0 ybarS μ) =
      fun μ ↦ ((2 * π) ^ (-(n : ℝ) / 2) * h0 ^ ((n : ℝ) / 2) * √(h0 / π) *
        exp (-(h0 / 2) * Q0)) * exp (-(h0 * ((n : ℝ) + 2) / 2) * (μ - mHat) ^ 2) := by
    ext μ
    have hpost :=
      normalPrecPosterior0_fin_two_eq hh0 zero_lt_one (normalPrecTrainingSampleLF h0 ybarS) μ
    have hmean : sampleMean (normalPrecTrainingSampleLF h0 ybarS) = ybarS := by
      rw [sampleMean_fin_two, normalPrecTrainingSampleLF]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [mul_one, hmean] at hpost
    rw [normalPrecPriorLF0Mu, hpost, normalPrecLik, sum_sq_sub_eq_sampleSS_add]
    have hexp_comb : -h0 / 2 * (sampleSS y + (n : ℝ) * (μ - sampleMean y) ^ 2) +
        -h0 * (μ - ybarS) ^ 2 =
        -(h0 / 2) * Q0 + -(h0 * ((n : ℝ) + 2) / 2) * (μ - mHat) ^ 2 := by
      have hcs := complete_sq_lf n μ (sampleMean y) ybarS
      have hlin : -h0 / 2 * (sampleSS y + (n : ℝ) * (μ - sampleMean y) ^ 2) +
          -h0 * (μ - ybarS) ^ 2 =
        -h0 / 2 * (sampleSS y + ((n : ℝ) * (μ - sampleMean y) ^ 2 + 2 * (μ - ybarS) ^ 2)) := by
        ring
      rw [hlin, hcs]
      simp only [mHat, Q0]; ring
    calc _ = (2 * π) ^ (-(n : ℝ) / 2) * h0 ^ ((n : ℝ) / 2) * √(h0 / π) *
          (exp (-h0 / 2 * (sampleSS y + (n : ℝ) * (μ - sampleMean y) ^ 2)) *
            exp (-h0 * (μ - ybarS) ^ 2)) := by ring
      _ = _ := by rw [← exp_add, hexp_comb, exp_add]; ring
  rw [normalPrecMarginalLF0, hrewrite, integral_const_mul_exp_neg_mul_sq_sub]
  have hsqrt : √(h0 / π) * √(π / (h0 * ((n : ℝ) + 2) / 2)) = √(2 / ((n : ℝ) + 2)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow]
    rw [sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt (by positivity)]
    field_simp [pi_ne_zero, hh0.ne', hn2_pos.ne']
  rw [show (2 * π) ^ (-(n : ℝ) / 2) * h0 ^ ((n : ℝ) / 2) * √(h0 / π) * exp (-(h0 / 2) * Q0) *
      √(π / (h0 * ((n : ℝ) + 2) / 2)) = (2 * π) ^ (-(n : ℝ) / 2) *
      (√(h0 / π) * √(π / (h0 * ((n : ℝ) + 2) / 2))) * h0 ^ ((n : ℝ) / 2) *
      exp (-(h0 / 2) * Q0) by ring, hsqrt]

/-- Closed-form alternative least favorable marginal $m_1^{\mathrm{LF}}(\mathbf{y})$ for $h_0 > 0$:
$(2\pi)^{-n/2} \sqrt{\frac{2}{n+2}} \frac{1}{\sqrt{2\pi h_0}}\, \Gamma(\frac{n+1}{2})
\left(\frac{2}{S_n^2 + 1/h_0 + \frac{2n}{n+2}(\bar{y} - \bar{y}_s)^2}\right)^{(n+1)/2}$. -/
theorem normalPrecMarginalLF1_eq (n : ℕ) {h0 : ℝ} (hh0 : 0 < h0) (ybarS : ℝ)
    (y : Fin n → ℝ) :
    normalPrecMarginalLF1 n h0 ybarS y =
      (2 * π) ^ (-(n : ℝ) / 2) * √(2 / ((n : ℝ) + 2)) * (1 / √(2 * π * h0)) *
        Gamma (((n : ℝ) + 1) / 2) *
        (2 / (sampleSS y + 1 / h0 +
          2 * (n : ℝ) / ((n : ℝ) + 2) * (sampleMean y - ybarS) ^ 2)) ^
          (((n : ℝ) + 1) / 2) := by
  set mHat : ℝ := ((n : ℝ) * sampleMean y + 2 * ybarS) / ((n : ℝ) + 2)
  set Q1 : ℝ := sampleSS y + 1 / h0 + 2 * (n : ℝ) / ((n : ℝ) + 2) * (sampleMean y - ybarS) ^ 2
  have hn2_pos : 0 < (n : ℝ) + 2 := by positivity
  have hQ1_pos : 0 < Q1 := by
    have : 0 ≤ sampleSS y := sampleSS_nonneg y
    have : 0 < 1 / h0 := by positivity
    have : 0 ≤ 2 * (n : ℝ) / ((n : ℝ) + 2) * (sampleMean y - ybarS) ^ 2 := by positivity
    linarith
  have ha : 0 < ((n : ℝ) + 1) / 2 := by positivity
  have hcongr : ∀ h ∈ Ioi (0 : ℝ),
      (∫ μ, normalPrecLik n μ h y * normalPrecJointLF h0 ybarS μ h) =
        ((2 * π) ^ (-(n : ℝ) / 2) * √(2 / ((n : ℝ) + 2)) * (1 / √(2 * π * h0))) *
          (h ^ (((n : ℝ) + 1) / 2 - 1) * exp (-(Q1 / 2 * h))) := by
    intro h hh
    rw [mem_Ioi] at hh
    have hinner : (fun μ : ℝ ↦ normalPrecLik n μ h y * normalPrecJointLF h0 ybarS μ h) =
        fun μ ↦ ((2 * π) ^ (-(n : ℝ) / 2) * h ^ ((n : ℝ) / 2) * (√(2 / h0) / (2 * π)) *
          exp (-(Q1 / 2 * h))) * exp (-(h * ((n : ℝ) + 2) / 2) * (μ - mHat) ^ 2) := by
      ext μ
      rw [normalPrecJointLF_of_pos hh, normalPrecLik, sum_sq_sub_eq_sampleSS_add]
      have hexp_comb : -h / 2 * (sampleSS y + (n : ℝ) * (μ - sampleMean y) ^ 2) +
          -h / 2 * (1 / h0 + 2 * (μ - ybarS) ^ 2) =
          -(Q1 / 2 * h) + -(h * ((n : ℝ) + 2) / 2) * (μ - mHat) ^ 2 := by
        have hcs := complete_sq_lf n μ (sampleMean y) ybarS
        have hlin : -h / 2 * (sampleSS y + 1 / h0 +
            ((n : ℝ) * (μ - sampleMean y) ^ 2 + 2 * (μ - ybarS) ^ 2)) =
          -h / 2 * (sampleSS y + 1 / h0 + (((n : ℝ) + 2) * (μ - mHat) ^ 2 +
            2 * (n : ℝ) / ((n : ℝ) + 2) * (sampleMean y - ybarS) ^ 2)) := by
          simp only [mHat]; rw [hcs]
        simp only [Q1]; linarith
      calc _ = (2 * π) ^ (-(n : ℝ) / 2) * h ^ ((n : ℝ) / 2) * (√(2 / h0) / (2 * π)) *
            (exp (-h / 2 * (sampleSS y + (n : ℝ) * (μ - sampleMean y) ^ 2)) *
              exp (-h / 2 * (1 / h0 + 2 * (μ - ybarS) ^ 2))) := by ring
        _ = _ := by rw [← exp_add, hexp_comb, exp_add]; ring
    rw [hinner, integral_const_mul_exp_neg_mul_sq_sub]
    have hsqrt_split : (√(2 / h0) / (2 * π)) * √(π / (h * ((n : ℝ) + 2) / 2)) =
        √(2 / ((n : ℝ) + 2)) * (1 / √(2 * π * h0)) * h ^ (-(1 : ℝ) / 2) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      simp only [mul_pow, div_pow, one_pow]
      rw [sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt (by positivity),
        sq_sqrt (by positivity), ← rpow_natCast (h ^ (-(1 : ℝ) / 2)) 2, ← rpow_mul hh.le,
        show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, rpow_neg_one]
      field_simp [pi_ne_zero, hh0.ne', hh.ne', hn2_pos.ne']
    have hh_pow : h ^ ((n : ℝ) / 2) * h ^ (-(1 : ℝ) / 2) = h ^ (((n : ℝ) + 1) / 2 - 1) := by
      rw [← rpow_add hh]; congr 1; ring
    calc _ = (2 * π) ^ (-(n : ℝ) / 2) *
          ((√(2 / h0) / (2 * π)) * √(π / (h * ((n : ℝ) + 2) / 2))) *
          h ^ ((n : ℝ) / 2) * exp (-(Q1 / 2 * h)) := by ring
      _ = _ := by rw [hsqrt_split, ← hh_pow]; ring
  rw [normalPrecMarginalLF1, setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_const_mul_rpow_exp_neg_mul_Ioi _ ha (by positivity),
    show (1 : ℝ) / (Q1 / 2) = 2 / Q1 by field_simp [hQ1_pos.ne']]
  ring

/-- Closed-form expression for the least favorable Bayes factor $B_{01}^{\mathrm{LF}}(\mathbf{y})$
for $h_0 > 0$:
$B_{01}^{\mathrm{LF}}(\mathbf{y}) = \frac{\sqrt{\pi}\, h_0^{(n+1)/2}}{2^{n/2} \Gamma((n+1)/2)}
\frac{(S_n^2 + 1/h_0 + \frac{2n}{n+2}(\bar{y} - \bar{y}_s)^2)^{(n+1)/2}}
{\exp(\frac{h_0}{2}[S_n^2 + \frac{2n}{n+2}(\bar{y} - \bar{y}_s)^2])}$. -/
theorem normalPrecB01LF_eq (n : ℕ) {h0 : ℝ} (hh0 : 0 < h0) (ybarS : ℝ) (y : Fin n → ℝ) :
    normalPrecB01LF n h0 ybarS y =
      √π * h0 ^ (((n : ℝ) + 1) / 2) / ((2 : ℝ) ^ ((n : ℝ) / 2) * Gamma (((n : ℝ) + 1) / 2)) *
        ((sampleSS y + 1 / h0 +
            2 * (n : ℝ) / ((n : ℝ) + 2) * (sampleMean y - ybarS) ^ 2) ^
            (((n : ℝ) + 1) / 2) /
          exp (h0 / 2 *
            (sampleSS y + 2 * (n : ℝ) / ((n : ℝ) + 2) * (sampleMean y - ybarS) ^ 2))) := by
  set Q0 : ℝ := sampleSS y + 2 * (n : ℝ) / ((n : ℝ) + 2) * (sampleMean y - ybarS) ^ 2
  set Q1 : ℝ := sampleSS y + 1 / h0 + 2 * (n : ℝ) / ((n : ℝ) + 2) * (sampleMean y - ybarS) ^ 2
  have hQ1_pos : 0 < Q1 := by
    have : 0 ≤ sampleSS y := sampleSS_nonneg y
    have : 0 < 1 / h0 := by positivity
    have : 0 ≤ 2 * (n : ℝ) / ((n : ℝ) + 2) * (sampleMean y - ybarS) ^ 2 := by positivity
    linarith
  have hGamma_ne : Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hcommon_ne : (2 * π) ^ (-(n : ℝ) / 2) * √(2 / ((n : ℝ) + 2)) ≠ 0 := by positivity
  rw [normalPrecB01LF, normalPrecMarginalLF0_eq n hh0 ybarS y,
    normalPrecMarginalLF1_eq n hh0 ybarS y]
  change (2 * π) ^ (-(n : ℝ) / 2) * √(2 / ((n : ℝ) + 2)) * h0 ^ ((n : ℝ) / 2) *
      exp (-(h0 / 2) * Q0) /
    ((2 * π) ^ (-(n : ℝ) / 2) * √(2 / ((n : ℝ) + 2)) * (1 / √(2 * π * h0)) *
      Gamma (((n : ℝ) + 1) / 2) * (2 / Q1) ^ (((n : ℝ) + 1) / 2)) =
    √π * h0 ^ (((n : ℝ) + 1) / 2) / ((2 : ℝ) ^ ((n : ℝ) / 2) * Gamma (((n : ℝ) + 1) / 2)) *
      (Q1 ^ (((n : ℝ) + 1) / 2) / exp (h0 / 2 * Q0))
  have hconst : h0 ^ ((n : ℝ) / 2) * √(2 * π * h0) / (2 : ℝ) ^ (((n : ℝ) + 1) / 2) =
      √π * h0 ^ (((n : ℝ) + 1) / 2) / (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [show √(2 * π * h0) = (2 : ℝ) ^ ((1 : ℝ) / 2) * √π * h0 ^ ((1 : ℝ) / 2) by
        rw [mul_assoc, sqrt_mul zero_le_two, sqrt_mul pi_pos.le, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
        ring,
      show (2 : ℝ) ^ (((n : ℝ) + 1) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) by
        rw [add_div, rpow_add zero_lt_two],
      show h0 ^ (((n : ℝ) + 1) / 2) = h0 ^ ((n : ℝ) / 2) * h0 ^ ((1 : ℝ) / 2) by
        rw [add_div, rpow_add hh0]]
    field_simp [(by positivity : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0),
      (by positivity : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0)]
  have hmain : (2 * π) ^ (-(n : ℝ) / 2) * √(2 / ((n : ℝ) + 2)) * h0 ^ ((n : ℝ) / 2) *
      (exp (h0 / 2 * Q0))⁻¹ / ((2 * π) ^ (-(n : ℝ) / 2) * √(2 / ((n : ℝ) + 2)) *
      (1 / √(2 * π * h0)) * Gamma (((n : ℝ) + 1) / 2) *
      ((2 : ℝ) ^ (((n : ℝ) + 1) / 2) / Q1 ^ (((n : ℝ) + 1) / 2))) =
    (h0 ^ ((n : ℝ) / 2) * √(2 * π * h0) / (2 : ℝ) ^ (((n : ℝ) + 1) / 2)) /
      Gamma (((n : ℝ) + 1) / 2) * (Q1 ^ (((n : ℝ) + 1) / 2) / exp (h0 / 2 * Q0)) := by
    field_simp [hcommon_ne, (by positivity : √(2 * π * h0) ≠ 0), hGamma_ne,
      (by positivity : Q1 ^ (((n : ℝ) + 1) / 2) ≠ 0),
      (by positivity : (2 : ℝ) ^ (((n : ℝ) + 1) / 2) ≠ 0), (exp_pos (h0 / 2 * Q0)).ne']
  rw [show exp (-(h0 / 2) * Q0) = (exp (h0 / 2 * Q0))⁻¹ by rw [← exp_neg]; congr 1; ring,
    div_rpow zero_le_two hQ1_pos.le _, hmain, hconst, div_div]

/-- Centered simplification ($\bar{y}_s = \bar{y}$) of the least favorable Bayes factor:
$B_{01}^{\mathrm{LF}}(\mathbf{y}) = \frac{\sqrt{\pi}\, h_0^{(n+1)/2}}{2^{n/2} \Gamma((n+1)/2)}
(S_n^2 + 1/h_0)^{(n+1)/2} \exp(-\frac{h_0}{2} S_n^2)$. -/
theorem normalPrecB01LFCentered_eq (n : ℕ) {h0 : ℝ} (hh0 : 0 < h0) (y : Fin n → ℝ) :
    normalPrecB01LFCentered n h0 y =
      √π * h0 ^ (((n : ℝ) + 1) / 2) / ((2 : ℝ) ^ ((n : ℝ) / 2) * Gamma (((n : ℝ) + 1) / 2)) *
        (sampleSS y + 1 / h0) ^ (((n : ℝ) + 1) / 2) * exp (-(h0 / 2) * sampleSS y) := by
  rw [normalPrecB01LFCentered, normalPrecB01LF_eq n hh0 (sampleMean y) y, sub_self, sq,
    mul_zero, mul_zero, add_zero, add_zero, div_eq_mul_inv ((sampleSS y + 1 / h0) ^ _),
    show (exp (h0 / 2 * sampleSS y))⁻¹ = exp (-(h0 / 2) * sampleSS y) by
      rw [← exp_neg]; congr 1; ring, mul_assoc]

/-- The centered least favorable Bayes factor is invariant under common location shifts
$y_i \mapsto y_i + c$ for all $n$ and $h_0 > 0$. -/
theorem normalPrecB01LFCentered_add_const (n : ℕ) {h0 : ℝ} (hh0 : 0 < h0) (y : Fin n → ℝ)
    (c : ℝ) :
    normalPrecB01LFCentered n h0 (fun i ↦ y i + c) = normalPrecB01LFCentered n h0 y := by
  rw [normalPrecB01LFCentered_eq n hh0, normalPrecB01LFCentered_eq n hh0, sampleSS_add_const]

private lemma normalPrecRatio_algebraic_eq {n : ℕ} {h0 S : ℝ} (hn : 2 ≤ n) (hh0 : 0 < h0)
    (hS : 0 < S) :
    (√(2 * π * exp 1) * (h0 * S / 2) ^ (((n : ℝ) - 1) / 2) *
        (exp (-h0 * S / 2) / Gamma (((n : ℝ) - 1) / 2))) /
      (√π * h0 ^ (((n : ℝ) + 1) / 2) / ((2 : ℝ) ^ ((n : ℝ) / 2) * Gamma (((n : ℝ) + 1) / 2)) *
        (S + 1 / h0) ^ (((n : ℝ) + 1) / 2) * exp (-(h0 / 2) * S)) =
      (h0 * S / ((n : ℝ) - 1))⁻¹ * exp (1 / 2) *
        (1 + 1 / (h0 * S)) ^ (-(((n : ℝ) - 1) / 2)) * (1 + 1 / (h0 * S))⁻¹ := by
  set x : ℝ := h0 * S
  set m : ℝ := (n : ℝ) - 1
  have hm_pos : 0 < m := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    simp only [m]; linarith
  have hx_pos : 0 < x := mul_pos hh0 hS
  have hexp_eq : exp (-h0 * S / 2) = exp (-(h0 / 2) * S) := by congr 1; ring
  have hGamma_step : Gamma (((n : ℝ) + 1) / 2) = (m / 2) * Gamma (m / 2) := by
    rw [show ((n : ℝ) + 1) / 2 = m / 2 + 1 by simp only [m]; ring, Gamma_add_one (by positivity)]
  have hh0_combine : h0 ^ (((n : ℝ) + 1) / 2) * (S + 1 / h0) ^ (((n : ℝ) + 1) / 2) =
      (x + 1) ^ (m / 2 + 1) := by
    rw [← mul_rpow hh0.le (by positivity),
      show h0 * (S + 1 / h0) = x + 1 by simp only [x]; field_simp [hh0.ne'],
      show ((n : ℝ) + 1) / 2 = m / 2 + 1 by simp only [m]; ring]
  have hx1_split : (x + 1) ^ (m / 2 + 1) =
      x ^ (m / 2) * x * (1 + 1 / x) ^ (m / 2) * (1 + 1 / x) := by
    rw [rpow_add (by positivity), rpow_one,
      show x + 1 = x * (1 + 1 / x) by field_simp [hx_pos.ne'],
      mul_rpow hx_pos.le (by positivity)]
    ring
  have hsqrt_split : √(2 * π * exp 1) = √2 * √π * exp (1 / 2) := by
    rw [mul_assoc, sqrt_mul zero_le_two, sqrt_mul pi_pos.le,
      show √(exp 1) = exp (1 / 2) by rw [sqrt_eq_rpow, ← exp_mul]; norm_num]
    ring
  have h2_split : (2 : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ (m / 2) * √2 := by
    rw [show (n : ℝ) / 2 = m / 2 + 1 / 2 by simp only [m]; ring, rpow_add zero_lt_two,
      ← sqrt_eq_rpow]
  have hden_combine : √π * h0 ^ (((n : ℝ) + 1) / 2) /
        (((2 : ℝ) ^ (m / 2) * √2) * (m / 2 * Gamma (m / 2))) *
        (S + 1 / h0) ^ (((n : ℝ) + 1) / 2) =
      √π * (h0 ^ (((n : ℝ) + 1) / 2) * (S + 1 / h0) ^ (((n : ℝ) + 1) / 2)) /
        (((2 : ℝ) ^ (m / 2) * √2) * (m / 2 * Gamma (m / 2))) := by ring
  change (√(2 * π * exp 1) * (x / 2) ^ (m / 2) * (exp (-h0 * S / 2) / Gamma (m / 2))) /
      (√π * h0 ^ (((n : ℝ) + 1) / 2) /
        ((2 : ℝ) ^ ((n : ℝ) / 2) * Gamma (((n : ℝ) + 1) / 2)) *
        (S + 1 / h0) ^ (((n : ℝ) + 1) / 2) * exp (-(h0 / 2) * S)) =
    (x / m)⁻¹ * exp (1 / 2) * (1 + 1 / x) ^ (-(m / 2)) * (1 + 1 / x)⁻¹
  rw [hexp_eq, hGamma_step, hsqrt_split, h2_split, div_rpow hx_pos.le zero_le_two _,
    rpow_neg (by positivity) (m / 2), hden_combine, hh0_combine, hx1_split]
  field_simp [(by positivity : (√π : ℝ) ≠ 0), (by positivity : (2 : ℝ) ^ (m / 2) ≠ 0),
    (by positivity : (√(2 : ℝ)) ≠ 0), (Gamma_pos_of_pos (by positivity)).ne',
    (by positivity : x ^ (m / 2) ≠ 0), hx_pos.ne', hm_pos.ne',
    (by positivity : (1 + 1 / x) ^ (m / 2) ≠ 0), (by positivity : (1 + 1 / x) ≠ 0),
    (exp_pos (-(h0 / 2) * S)).ne']
  rw [sq_sqrt zero_le_two]

/-- Exact algebraic decomposition of the ratio $LB_T(\mathbf{y}) / B_{01}^{\mathrm{LF}}(\mathbf{y})$
at $\bar{y}_s = \bar{y}$ for $n \ge 2$, $h_0 > 0$, and $S_n^2(\mathbf{y}) > 0$. -/
theorem normalPrecLBT_div_normalPrecB01LFCentered_eq {n : ℕ} {h0 : ℝ} (hn : 2 ≤ n) (hh0 : 0 < h0)
    {y : Fin n → ℝ} (hSS : 0 < sampleSS y) :
    normalPrecLBT n h0 y / normalPrecB01LFCentered n h0 y =
      (h0 * sampleSS y / ((n : ℝ) - 1))⁻¹ * exp (1 / 2) *
        (1 + 1 / (h0 * sampleSS y)) ^ (-(((n : ℝ) - 1) / 2)) *
        (1 + 1 / (h0 * sampleSS y))⁻¹ := by
  rw [normalPrecLBT_eq hn hh0 hSS, normalPrecB01LFCentered_eq n hh0 y]
  exact normalPrecRatio_algebraic_eq hn hh0 hSS

/-- Asymptotic equivalence of the theoretical lower bound and the centered least favorable Bayes
factor on general positive sequences $S_n$: whenever $h_0 S_n / (n - 1) \to 1$ as $n \to \infty$
with $h_0 > 0$, their ratio converges to $1$. -/
theorem tendsto_normalPrecRatio_of_tendsto_one {h0 : ℝ} (hh0 : 0 < h0) {S : ℕ → ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ h0 * S n / ((n : ℝ) - 1)) atTop (𝓝 1)) :
    Tendsto
      (fun n : ℕ ↦
        (√(2 * π * exp 1) * (h0 * S n / 2) ^ (((n : ℝ) - 1) / 2) *
            (exp (-h0 * S n / 2) / Gamma (((n : ℝ) - 1) / 2))) /
          (√π * h0 ^ (((n : ℝ) + 1) / 2) /
              ((2 : ℝ) ^ ((n : ℝ) / 2) * Gamma (((n : ℝ) + 1) / 2)) *
            (S n + 1 / h0) ^ (((n : ℝ) + 1) / 2) * exp (-(h0 / 2) * S n)))
      atTop (𝓝 1) := by
  set x : ℕ → ℝ := fun n ↦ h0 * S n
  have hm_top : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hx_top : Tendsto x atTop atTop := by
    refine (Filter.Tendsto.pos_mul_atTop zero_lt_one hlim hm_top).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    exact div_mul_cancel₀ (x n) (by linarith)
  have hinv_zero : Tendsto (fun n : ℕ ↦ 1 / x n) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hx_top).congr fun n ↦ (one_div (x n)).symm
  have h1_plus : Tendsto (fun n : ℕ ↦ 1 + 1 / x n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv_zero
  have hxlog_one : Tendsto (fun n : ℕ ↦ x n * log (1 + 1 / x n)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [inv_one] using h1_plus.inv₀ one_ne_zero) tendsto_const_nhds ?_ ?_
    · filter_upwards [hx_top.eventually_gt_atTop 0] with n hxn
      have h1u : 0 < 1 + 1 / x n := by positivity
      have hlog_inv := log_le_sub_one_of_pos (inv_pos.mpr h1u)
      rw [log_inv] at hlog_inv
      have hlower : (1 / x n) / (1 + 1 / x n) ≤ log (1 + 1 / x n) := by
        have hsub : (1 + 1 / x n)⁻¹ - 1 = -((1 / x n) / (1 + 1 / x n)) := by
          field_simp [h1u.ne']; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlower hxn.le
      rwa [show x n * ((1 / x n) / (1 + 1 / x n)) = (1 + 1 / x n)⁻¹ by
        field_simp [hxn.ne', h1u.ne']] at hmul
    · filter_upwards [hx_top.eventually_gt_atTop 0] with n hxn
      have h1u : 0 < 1 + 1 / x n := by positivity
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith [log_le_sub_one_of_pos h1u] : log (1 + 1 / x n) ≤ 1 / x n) hxn.le
      rwa [mul_one_div_cancel hxn.ne'] at hmul
  have hexp_lim :
      Tendsto (fun n : ℕ ↦ (1 + 1 / x n) ^ (-(((n : ℝ) - 1) / 2))) atTop (𝓝 (exp (-(1 / 2)))) := by
    have harg : Tendsto
        (fun n : ℕ ↦ -(1 / 2 : ℝ) * (x n / ((n : ℝ) - 1))⁻¹ * (x n * log (1 + 1 / x n)))
        atTop (𝓝 (-(1 / 2 : ℝ))) := by
      simpa using (tendsto_const_nhds.mul (hlim.inv₀ one_ne_zero)).mul hxlog_one
    refine ((Real.continuous_exp.tendsto _).comp harg).congr' ?_
    filter_upwards [hx_top.eventually_gt_atTop 0, eventually_ge_atTop 2] with n hxn hn
    change exp (-(1 / 2 : ℝ) * (x n / ((n : ℝ) - 1))⁻¹ * (x n * log (1 + 1 / x n))) =
      (1 + 1 / x n) ^ (-(((n : ℝ) - 1) / 2))
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    rw [rpow_def_of_pos (by positivity : 0 < 1 + 1 / x n)]
    congr 1; field_simp [hxn.ne', (by linarith : ((n : ℝ) - 1) ≠ 0)]
  have hprod : Tendsto (fun n : ℕ ↦ (x n / ((n : ℝ) - 1))⁻¹ * exp (1 / 2) *
      (1 + 1 / x n) ^ (-(((n : ℝ) - 1) / 2)) * (1 + 1 / x n)⁻¹) atTop (𝓝 1) := by
    have h := (((hlim.inv₀ one_ne_zero).mul (tendsto_const_nhds (x := exp (1 / 2)))).mul
      hexp_lim).mul (h1_plus.inv₀ one_ne_zero)
    rwa [show (1 : ℝ)⁻¹ * exp (1 / 2) * exp (-(1 / 2)) * 1⁻¹ = 1 by
      rw [inv_one, one_mul, mul_one, ← exp_add, add_neg_cancel, exp_zero]] at h
  refine hprod.congr' ?_
  filter_upwards [hx_top.eventually_gt_atTop 0, eventually_ge_atTop 2] with n hxn hn
  have hSn_pos : 0 < S n := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hh0.le hle]
  exact (normalPrecRatio_algebraic_eq hn hh0 hSn_pos).symm

/-- Asymptotic theorem on sample sequences `y : ∀ n, Fin n → ℝ`: whenever
$h_0 S_n^2(\mathbf{y}_n) / (n - 1) \to 1$ as $n \to \infty$ with $h_0 > 0$, the ratio
$LB_T(\mathbf{y}_n) / B_{01}^{\mathrm{LF}}(\mathbf{y}_n)$ (at $\bar{y}_s = \bar{y}$) converges to
$1$. -/
theorem tendsto_normalPrecLBT_div_normalPrecB01LFCentered {h0 : ℝ} (hh0 : 0 < h0)
    {y : ∀ n : ℕ, Fin n → ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ h0 * sampleSS (y n) / ((n : ℝ) - 1)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ normalPrecLBT n h0 (y n) / normalPrecB01LFCentered n h0 (y n))
      atTop (𝓝 1) := by
  have hm_top : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hx_top : Tendsto (fun n : ℕ ↦ h0 * sampleSS (y n)) atTop atTop := by
    refine (Filter.Tendsto.pos_mul_atTop zero_lt_one hlim hm_top).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    exact div_mul_cancel₀ _ (by linarith)
  refine (tendsto_normalPrecRatio_of_tendsto_one hh0 hlim).congr' ?_
  filter_upwards [hx_top.eventually_gt_atTop 0, eventually_ge_atTop 2] with n hxn hn
  have hSS : 0 < sampleSS (y n) := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hh0.le hle]
  rw [normalPrecLBT_eq hn hh0 hSS, normalPrecB01LFCentered_eq n hh0 (y n)]

/-- Benchmark specialization at the expected null sum of squares $h_0 S_n^2(\mathbf{y}_n) = n - 1$
for all $n \ge 2$: $LB_T(\mathbf{y}_n) / B_{01}^{\mathrm{LF}}(\mathbf{y}_n) \to 1$, together with
existence of genuine samples achieving $h_0 S_n^2(\mathbf{y}_n) = n - 1$ for every $n \ge 2$. -/
theorem tendsto_normalPrecLBT_div_normalPrecB01LFCentered_of_eq_sub_one {h0 : ℝ} (hh0 : 0 < h0) :
    (∃ y : ∀ n : ℕ, Fin n → ℝ, ∀ n : ℕ, 2 ≤ n → h0 * sampleSS (y n) = (n : ℝ) - 1) ∧
      ∀ y : ∀ n : ℕ, Fin n → ℝ,
        (∀ n : ℕ, 2 ≤ n → h0 * sampleSS (y n) = (n : ℝ) - 1) →
          Tendsto (fun n : ℕ ↦ normalPrecLBT n h0 (y n) / normalPrecB01LFCentered n h0 (y n))
            atTop (𝓝 1) := by
  refine ⟨⟨fun n ↦ twoPointSample n (√(((n : ℝ) - 1) / (2 * h0))), fun n hn ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    rw [sampleSS_twoPointSample hn, sq_sqrt (div_nonneg (by linarith) (by positivity))]
    field_simp [hh0.ne']
  · refine tendsto_normalPrecLBT_div_normalPrecB01LFCentered hh0 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    rw [hy n hn, div_self (by linarith)]

end Papers.arxiv_2607_10035

end
