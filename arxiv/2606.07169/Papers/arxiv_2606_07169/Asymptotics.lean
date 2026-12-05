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

public import Papers.arxiv_2606_07169.KnownVariance
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib

import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Known-Variance Two-Sided Non-Identifiability and Asymptotics

Asymptotic concentration and two-sided non-identifiability of the known-variance flat-prior
posterior predictive check (PPC) learning-rate selector as $n \to \infty$ with fixed predictor
dimension $d$, formalizing Corollary 1 and Figure 1(B)
of Nam Anh Le (`arXiv:2606.07169v1`).

## Main declarations

- **Chi-squared tail bounds, quantile asymptotics, and Figure 1(B) limits**:
  `Papers.arxiv_2606_07169.one_sub_cdf_chiSquaredMeasure_le`,
  `Papers.arxiv_2606_07169.le_one_sub_cdf_chiSquaredMeasure`,
  `Papers.arxiv_2606_07169.eventually_quantile_chiSquaredMeasure_lt_mul`,
  `Papers.arxiv_2606_07169.eventually_mul_le_quantile_chiSquaredMeasure`,
  `Papers.arxiv_2606_07169.tendsto_quantile_chiSquaredMeasure_div`,
  `Papers.arxiv_2606_07169.tendsto_one_sub_cdf_chiSquaredMeasure_sub_mul_of_one_lt`,
  `Papers.arxiv_2606_07169.tendsto_one_sub_cdf_chiSquaredMeasure_sub_mul_of_lt_one`,
  `Papers.arxiv_2606_07169.tendsto_one_sub_cdf_chiSquaredMeasure_figure1B`.
- **Gaussian DGP finite-sample RSS law, moments, and concentration**:
  `Papers.arxiv_2606_07169.hasLaw_rss_div_chiSquared_of_multivariateGaussian`,
  `Papers.arxiv_2606_07169.hasLaw_rss_div_chiSquared_of_add_smul_stdGaussian`,
  `Papers.arxiv_2606_07169.memLp_rss_div_of_multivariateGaussian`,
  `Papers.arxiv_2606_07169.integral_rss_div_of_multivariateGaussian`,
  `Papers.arxiv_2606_07169.variance_rss_div_of_multivariateGaussian`,
  `Papers.arxiv_2606_07169.tendstoInMeasure_rss_div_of_multivariateGaussian`,
  `Papers.arxiv_2606_07169.tendstoInMeasure_rss_div_of_add_smul_stdGaussian`.
- **General finite-variance i.i.d. error model**:
  `Papers.arxiv_2606_07169.integrable_rss_of_pairwise_iid`,
  `Papers.arxiv_2606_07169.integral_rss_of_pairwise_iid`,
  `Papers.arxiv_2606_07169.integral_rss_div_of_pairwise_iid`,
  `Papers.arxiv_2606_07169.tendstoInMeasure_rss_div_of_pairwise_iid`.
- **Two-sided non-identifiability of `ppcPValueKnown` and `ppcSelector`**:
  `Papers.arxiv_2606_07169.tendstoInMeasure_ppcPValueKnown_zero_of_tendstoInMeasure`,
  `Papers.arxiv_2606_07169.tendsto_probReal_ppcSelector_eq_top_of_tendstoInMeasure`,
  `Papers.arxiv_2606_07169.tendstoInMeasure_ppcPValueKnown_one_of_tendstoInMeasure`,
  `Papers.arxiv_2606_07169.tendsto_probReal_ppcSelector_eq_min'_of_tendstoInMeasure`,
  and instantiations to the Gaussian DGP (both multivariate Gaussian and additive
  standard-Gaussian parameterizations) and the general finite-variance i.i.d. model.

## Source correspondence

From `main.tex`:

- Section 3: finite-sample $\mathrm{RSS}/\sigma_0^2$ mean $(n - d) r$ and
  concentration $\mathrm{RSS} / (n \sigma_0^2) \to r$ in probability under both Gaussian and
  general finite-variance i.i.d. errors, driving $p(\eta) \to 0$ and total grid rejection for
  $r > 1$, and $p(\eta) \to 1$ and grid-floor collapse for $0 \le r < 1$.
- Section 5, Figure 1(B): deterministic convergence of
  $1 - F_{\chi^2_n}((n - d) r)$ to $0$ ($r > 1$) and $1$ ($r < 1$) as $n \to \infty$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_07169

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Matrix Topology

/-! ### Chi-Squared Tail Concentration and Figure 1(B) Limits -/

section ChiSquaredTails

private lemma memLp_id_chiSquaredMeasure_pos {k : ℝ} (hk : 0 < k) :
    MemLp (id : ℝ → ℝ) 2 (chiSquaredMeasure k) := by
  rw [chiSquaredMeasure_eq_gammaMeasure hk]
  exact memLp_id_gammaMeasure (half_pos hk) one_half_pos

/-- Chebyshev upper bound on the upper tail of $\chi^2_n$: for $0 < n$ and $n < t$,
$1 - F_{\chi^2_n}(t) \le 2n / (t - n)^2$. -/
theorem one_sub_cdf_chiSquaredMeasure_le {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : (n : ℝ) < t) :
    1 - cdf (chiSquaredMeasure n) t ≤ 2 * (n : ℝ) / (t - (n : ℝ)) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let _ : IsProbabilityMeasure (chiSquaredMeasure n) :=
    isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  have hmem : MemLp (id : ℝ → ℝ) 2 (chiSquaredMeasure n) :=
    memLp_id_chiSquaredMeasure_pos hn_pos
  have hc : 0 < t - (n : ℝ) := sub_pos.mpr ht
  have hsub : Set.Ioi t ⊆ {w : ℝ | t - (n : ℝ) ≤ |w - (chiSquaredMeasure n)[id]|} := by
    intro w hw
    rw [Set.mem_Ioi] at hw
    simp only [Set.mem_ofPred_eq, id_eq, integral_id_chiSquaredMeasure hn_pos.le]
    exact le_trans (by linarith) (le_abs_self (w - (n : ℝ)))
  have hcheb := meas_ge_le_variance_div_sq hmem hc
  have hreal : (chiSquaredMeasure n).real {w : ℝ | t - (n : ℝ) ≤ |w - (chiSquaredMeasure n)[id]|} ≤
      2 * (n : ℝ) / (t - (n : ℝ)) ^ 2 := by
    rw [measureReal_def]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [variance_id_chiSquaredMeasure hn_pos.le, ENNReal.toReal_ofReal (by positivity)] at hle
    exact hle
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf]
  exact (measureReal_mono hsub).trans hreal

/-- Chebyshev lower bound on the upper tail of $\chi^2_n$: for $0 < n$ and $t < n$,
$1 - 2n / (n - t)^2 \le 1 - F_{\chi^2_n}(t)$. -/
theorem le_one_sub_cdf_chiSquaredMeasure {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t < (n : ℝ)) :
    1 - 2 * (n : ℝ) / ((n : ℝ) - t) ^ 2 ≤ 1 - cdf (chiSquaredMeasure n) t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let _ : IsProbabilityMeasure (chiSquaredMeasure n) :=
    isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  have hmem : MemLp (id : ℝ → ℝ) 2 (chiSquaredMeasure n) :=
    memLp_id_chiSquaredMeasure_pos hn_pos
  have hc : 0 < (n : ℝ) - t := sub_pos.mpr ht
  have hsub : Set.Iic t ⊆ {w : ℝ | (n : ℝ) - t ≤ |w - (chiSquaredMeasure n)[id]|} := by
    intro w hw
    rw [Set.mem_Iic] at hw
    simp only [Set.mem_ofPred_eq, id_eq, integral_id_chiSquaredMeasure hn_pos.le]
    have hle : (n : ℝ) - t ≤ (n : ℝ) - w := by linarith
    exact hle.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq hmem hc
  have hcdf : cdf (chiSquaredMeasure n) t ≤ 2 * (n : ℝ) / ((n : ℝ) - t) ^ 2 := by
    rw [cdf_eq_real]
    refine (measureReal_mono hsub).trans ?_
    rw [measureReal_def]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [variance_id_chiSquaredMeasure hn_pos.le, ENNReal.toReal_ofReal (by positivity)] at hle
    exact hle
  linarith

/-- For any $\alpha \in (0, 1)$ and $c > 1$, the $(1 - \alpha)$-quantile of $\chi^2_n$ eventually
lies strictly below $c n$. -/
theorem eventually_quantile_chiSquaredMeasure_lt_mul {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {c : ℝ} (hc : 1 < c) :
    ∀ᶠ n : ℕ in atTop, (chiSquaredMeasure n).quantile (1 - α) < (n : ℝ) * c := by
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  have hlim : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) * (c - 1) ^ 2)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (c - 1) ^ 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hc1)
    exact tendsto_const_nhds.div_atTop hmul
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hα.1)] with n hn hlt
  have hn_pos : 0 < n := hn
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hnt : (n : ℝ) < (n : ℝ) * c := lt_mul_of_one_lt_right hn_r hc
  have hbound : 1 - cdf (chiSquaredMeasure n) ((n : ℝ) * c) < α := by
    refine (one_sub_cdf_chiSquaredMeasure_le hn_pos hnt).trans_lt ?_
    have hEq : 2 * (n : ℝ) / ((n : ℝ) * c - (n : ℝ)) ^ 2 =
        2 / ((n : ℝ) * (c - 1) ^ 2) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_r.ne'
      field_simp [hn_ne]
    rwa [hEq]
  exact (one_sub_cdf_chiSquaredMeasure_lt_iff hn_pos hα (by positivity)).mp hbound

/-- For any $\alpha \in (0, 1)$ and $c < 1$, the $(1 - \alpha)$-quantile of $\chi^2_n$ eventually
is at least $c n$. -/
theorem eventually_mul_le_quantile_chiSquaredMeasure {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {c : ℝ} (hc : c < 1) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * c ≤ (chiSquaredMeasure n).quantile (1 - α) := by
  by_cases hc0 : 0 ≤ c
  · have hc1 : 0 < 1 - c := sub_pos.mpr hc
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    have hlim : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) * (1 - c) ^ 2)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - c) ^ 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hc1)
      exact tendsto_const_nhds.div_atTop hmul
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds h1α)] with n hn hlt
    have hn_pos : 0 < n := hn
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have htn : (n : ℝ) * c < (n : ℝ) := mul_lt_of_lt_one_right hn_r hc
    have hbound : α ≤ 1 - cdf (chiSquaredMeasure n) ((n : ℝ) * c) := by
      have hcheb := le_one_sub_cdf_chiSquaredMeasure hn_pos htn
      have hEq : 2 * (n : ℝ) / ((n : ℝ) - (n : ℝ) * c) ^ 2 =
          2 / ((n : ℝ) * (1 - c) ^ 2) := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_r.ne'
        field_simp [hn_ne]
      rw [hEq] at hcheb
      linarith
    exact (le_one_sub_cdf_chiSquaredMeasure_iff hn_pos hα
      (mul_nonneg hn_r.le hc0)).mp hbound
  · have hc_neg : c ≤ 0 := le_of_not_ge hc0
    have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hq_nonneg : 0 ≤ (chiSquaredMeasure n).quantile (1 - α) := by
      rw [quantile_chiSquaredMeasure (Nat.cast_nonneg n) h1α]
      exact mul_nonneg zero_le_two (inverseRegularizedGamma_nonneg _ _)
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hc_neg).trans hq_nonneg

/-- For every $\alpha \in (0, 1)$, the normalized chi-squared quantile
$\chi^2_{n, 1 - \alpha} / n$ converges to $1$ as $n \to \infty$. -/
theorem tendsto_quantile_chiSquaredMeasure_div {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ (chiSquaredMeasure n).quantile (1 - α) / (n : ℝ)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt := eventually_quantile_chiSquaredMeasure_lt_mul hα (lt_add_of_pos_right 1 hε)
  have hge := eventually_mul_le_quantile_chiSquaredMeasure hα (sub_lt_self 1 (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_ge_atTop 1 |>.and (hlt.and hge))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, h1, h2⟩ := hN n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlow : 1 - ε / 2 ≤ (chiSquaredMeasure n).quantile (1 - α) / (n : ℝ) :=
    (le_div_iff₀ hn_pos).mpr (by simpa [mul_comm] using h2)
  have hhigh : (chiSquaredMeasure n).quantile (1 - α) / (n : ℝ) < 1 + ε :=
    (div_lt_iff₀ hn_pos).mpr (by simpa [mul_comm] using h1)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Over-dispersed asymptotic upper-tail limit: for fixed $d$ and $1 < r$,
$1 - F_{\chi^2_n}((n - d) r) \to 0$ as $n \to \infty$. -/
theorem tendsto_one_sub_cdf_chiSquaredMeasure_sub_mul_of_one_lt (d : ℕ) {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ ↦ 1 - cdf (chiSquaredMeasure n) (((n : ℝ) - d) * r)) atTop (𝓝 0) := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hdiff_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((r - 1) / 2) - (d : ℝ) * r) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hr1)).atTop_add tendsto_const_nhds
  have hgap : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * ((r - 1) / 2) ≤ ((n : ℝ) - d) * r - (n : ℝ) := by
    filter_upwards [hdiff_top.eventually_ge_atTop 0] with n hn
    linarith
  have hupper : Tendsto (fun n : ℕ ↦ 8 / ((n : ℝ) * (r - 1) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hr1))
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards with n
    exact sub_nonneg.mpr (cdf_le_one _ _)
  · filter_upwards [eventually_ge_atTop 1, hgap] with n hn hgap_n
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpos_gap : 0 < (n : ℝ) * ((r - 1) / 2) := mul_pos hn_r (half_pos hr1)
    have hlt : (n : ℝ) < ((n : ℝ) - d) * r := by linarith
    refine (one_sub_cdf_chiSquaredMeasure_le hn hlt).trans ?_
    have hsq : ((n : ℝ) * ((r - 1) / 2)) ^ 2 ≤ (((n : ℝ) - d) * r - (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hpos_gap.le hgap_n 2
    have hdiv : 2 * (n : ℝ) / (((n : ℝ) - d) * r - (n : ℝ)) ^ 2 ≤
        2 * (n : ℝ) / ((n : ℝ) * ((r - 1) / 2)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos_gap) hsq
    refine hdiv.trans_eq ?_
    have hn_ne : (n : ℝ) ≠ 0 := hn_r.ne'
    have hr1_ne : r - 1 ≠ 0 := hr1.ne'
    field_simp [hn_ne, hr1_ne]
    ring

/-- Under-dispersed asymptotic upper-tail limit: for fixed $d$ and $r < 1$,
$1 - F_{\chi^2_n}((n - d) r) \to 1$ as $n \to \infty$. -/
theorem tendsto_one_sub_cdf_chiSquaredMeasure_sub_mul_of_lt_one (d : ℕ) {r : ℝ} (hr : r < 1) :
    Tendsto (fun n : ℕ ↦ 1 - cdf (chiSquaredMeasure n) (((n : ℝ) - d) * r)) atTop (𝓝 1) := by
  have hr1 : 0 < 1 - r := sub_pos.mpr hr
  have hdiff_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((1 - r) / 2) + (d : ℝ) * r) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hr1)).atTop_add tendsto_const_nhds
  have hgap : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * ((1 - r) / 2) ≤ (n : ℝ) - ((n : ℝ) - d) * r := by
    filter_upwards [hdiff_top.eventually_ge_atTop 0] with n hn
    linarith
  have hlower : Tendsto (fun n : ℕ ↦ 1 - 8 / ((n : ℝ) * (1 - r) ^ 2)) atTop (𝓝 1) := by
    have hzero : Tendsto (fun n : ℕ ↦ 8 / ((n : ℝ) * (1 - r) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hr1))
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hgap] with n hn hgap_n
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpos_gap : 0 < (n : ℝ) * ((1 - r) / 2) := mul_pos hn_r (half_pos hr1)
    have hlt : ((n : ℝ) - d) * r < (n : ℝ) := by linarith
    refine le_trans ?_ (le_one_sub_cdf_chiSquaredMeasure hn hlt)
    have hsq : ((n : ℝ) * ((1 - r) / 2)) ^ 2 ≤ ((n : ℝ) - ((n : ℝ) - d) * r) ^ 2 :=
      pow_le_pow_left₀ hpos_gap.le hgap_n 2
    have hdiv : 2 * (n : ℝ) / ((n : ℝ) - ((n : ℝ) - d) * r) ^ 2 ≤
        2 * (n : ℝ) / ((n : ℝ) * ((1 - r) / 2)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos_gap) hsq
    have heq : 2 * (n : ℝ) / ((n : ℝ) * ((1 - r) / 2)) ^ 2 = 8 / ((n : ℝ) * (1 - r) ^ 2) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_r.ne'
      have hr1_ne : 1 - r ≠ 0 := hr1.ne'
      field_simp [hn_ne, hr1_ne]
      ring
    linarith
  · filter_upwards with n
    linarith [cdf_nonneg (chiSquaredMeasure n) (((n : ℝ) - d) * r)]

/-- Combined two-sided asymptotic upper-tail dichotomy: for fixed $d$, $0 \le r$, and $r \ne 1$,
$1 - F_{\chi^2_n}((n - d) r)$ converges to $0$ when $1 < r$ and to $1$ when $r < 1$. -/
theorem tendsto_one_sub_cdf_chiSquaredMeasure_figure1B (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≠ 1) :
    Tendsto (fun n : ℕ ↦ 1 - cdf (chiSquaredMeasure n) (((n : ℝ) - d) * r)) atTop
      (𝓝 (if 1 < r then 0 else 1)) := by
  rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
  · rw [ite_eq_right (not_lt.mpr hr_lt.le)]
    have hr1_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    have hdr : 0 ≤ (d : ℝ) * r := mul_nonneg (Nat.cast_nonneg d) hr0
    have hlower : Tendsto (fun n : ℕ ↦ 1 - 2 / ((n : ℝ) * (1 - r) ^ 2)) atTop (𝓝 1) := by
      have hzero : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) * (1 - r) ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hr1_pos))
      simpa only [sub_zero] using tendsto_const_nhds.sub hzero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpos_gap : 0 < (n : ℝ) * (1 - r) := mul_pos hn_r hr1_pos
      have hgap : (n : ℝ) * (1 - r) ≤ (n : ℝ) - ((n : ℝ) - d) * r := by linarith
      have hlt : ((n : ℝ) - d) * r < (n : ℝ) := by linarith
      refine le_trans ?_ (le_one_sub_cdf_chiSquaredMeasure hn hlt)
      have hsq : ((n : ℝ) * (1 - r)) ^ 2 ≤ ((n : ℝ) - ((n : ℝ) - d) * r) ^ 2 :=
        pow_le_pow_left₀ hpos_gap.le hgap 2
      have hdiv : 2 * (n : ℝ) / ((n : ℝ) - ((n : ℝ) - d) * r) ^ 2 ≤
          2 * (n : ℝ) / ((n : ℝ) * (1 - r)) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos_gap) hsq
      have heq : 2 * (n : ℝ) / ((n : ℝ) * (1 - r)) ^ 2 = 2 / ((n : ℝ) * (1 - r) ^ 2) := by
        field_simp [hn_r.ne']
      linarith
    · filter_upwards with n
      linarith [cdf_nonneg (chiSquaredMeasure n) (((n : ℝ) - d) * r)]
  · rw [ite_eq_left hr_gt]
    exact tendsto_one_sub_cdf_chiSquaredMeasure_sub_mul_of_one_lt d hr_gt

end ChiSquaredTails

/-! ### Gaussian DGP Finite-Sample RSS Law, Moments, and Concentration -/

section GaussianDGP

private lemma injective_toEuclideanLin {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) :
    Function.Injective X.toEuclideanLin := by
  intro u v huv
  have hmul : X *ᵥ u.ofLp = X *ᵥ v.ofLp := by
    have h := congrArg WithLp.ofLp huv
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h
  ext j
  exact congrFun (hX hmul) j

private lemma le_of_injective_mulVec {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) : d ≤ n := by
  have hrange : Module.finrank ℝ (LinearMap.range X.toEuclideanLin) = d := by
    rw [LinearMap.finrank_range_of_inj (injective_toEuclideanLin hX), finrank_euclideanSpace_fin]
  have hle : Module.finrank ℝ (LinearMap.range X.toEuclideanLin) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.finrank_le _
  rwa [hrange, finrank_euclideanSpace_fin] at hle

private lemma finrank_range_toEuclideanLin {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) :
    Module.finrank ℝ (LinearMap.range X.toEuclideanLin) = d := by
  rw [LinearMap.finrank_range_of_inj (injective_toEuclideanLin hX), finrank_euclideanSpace_fin]

private lemma finrank_orthogonal_range_toEuclideanLin {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) :
    Module.finrank ℝ ↥(LinearMap.range X.toEuclideanLin)ᗮ = n - d := by
  have hsum := (LinearMap.range X.toEuclideanLin).finrank_add_finrank_orthogonal
  rw [finrank_range_toEuclideanLin hX, finrank_euclideanSpace_fin] at hsum
  omega

/-- Bridge from an additive standard-Gaussian linear model `Y ω = X β₀ + σdgp • U ω` with
`σdgp ^ 2 = r * σ₀ ^ 2` to the centered multivariate Gaussian law of `Y ω - X β₀`. -/
theorem hasLaw_sub_multivariateGaussian_of_add_smul_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin d)) {σ₀ σdgp r : ℝ} (hσ : σdgp ^ 2 = r * σ₀ ^ 2)
    {U : Ω → EuclideanSpace ℝ (Fin n)}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    HasLaw (fun ω ↦ (X.toEuclideanLin β₀ + σdgp • U ω) - X.toEuclideanLin β₀)
      (multivariateGaussian 0 ((r * σ₀ ^ 2) • 1)) P := by
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun u ↦ σdgp • u) =
      multivariateGaussian 0 ((r * σ₀ ^ 2) • 1) := by
    have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      Matrix.PosSemidef.one 0 σdgp
    simpa only [zero_add, smul_zero, multivariateGaussian_zero_one, hσ] using h
  have heq : (fun ω ↦ (X.toEuclideanLin β₀ + σdgp • U ω) - X.toEuclideanLin β₀) =
      fun ω ↦ σdgp • U ω := by
    funext ω
    abel
  rw [heq]
  exact (HasLaw.mk (by fun_prop) hmap).fun_comp hU

/-- Finite-sample chi-squared law of $\mathrm{RSS} / (r \sigma_0^2)$ under the
over/under-dispersed Gaussian data-generating process
$Y - X\beta_0 \sim N(0, r \sigma_0^2 I_n)$ ($0 < r$, $0 < \sigma_0$). -/
theorem hasLaw_rss_div_chiSquared_of_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin d)) {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw (fun ω ↦ Y ω - X.toEuclideanLin β₀)
      (multivariateGaussian 0 ((r * σ₀ ^ 2) • 1)) P) :
    HasLaw (fun ω ↦ rss X (Y ω) / (r * σ₀ ^ 2)) (chiSquaredMeasure ((n : ℝ) - d)) P := by
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (LinearMap.range X.toEuclideanLin)ᗮ
  have hmean_zero : K.starProjection (X.toEuclideanLin β₀) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ β₀)
  have hrss_sub (ω : Ω) :
      rss X (Y ω) / (r * σ₀ ^ 2) =
        ‖K.starProjection (Y ω - X.toEuclideanLin β₀)‖ ^ 2 / (r * σ₀ ^ 2) := by
    rw [rss_eq_norm_sq_starProjection_orthogonal hunit, map_sub, hmean_zero, sub_zero]
  set s : ℝ := Real.sqrt (r * σ₀ ^ 2)
  have hrs_pos : 0 < r * σ₀ ^ 2 := mul_pos hr (sq_pos_of_pos hσ₀)
  have hs_sq : s ^ 2 = r * σ₀ ^ 2 := Real.sq_sqrt hrs_pos.le
  have hgauss : (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun u ↦ s • u) =
      multivariateGaussian 0 ((r * σ₀ ^ 2) • 1) := by
    have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      Matrix.PosSemidef.one 0 s
    simpa only [zero_add, smul_zero, multivariateGaussian_zero_one, hs_sq] using h
  have hdim : Module.finrank ℝ K = n - d := finrank_orthogonal_range_toEuclideanLin hX
  have hmap : (multivariateGaussian 0 ((r * σ₀ ^ 2) • 1)).map
        (fun z ↦ ‖K.starProjection z‖ ^ 2 / (r * σ₀ ^ 2)) =
      chiSquaredMeasure ((n : ℝ) - d) := by
    rw [← hgauss, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun z : EuclideanSpace ℝ (Fin n) ↦ ‖K.starProjection z‖ ^ 2 / (r * σ₀ ^ 2)) ∘
        fun u ↦ s • u) = fun u ↦ ‖K.starProjection u‖ ^ 2 := by
      funext u
      simp only [Function.comp_apply, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hrs_ne : r * σ₀ ^ 2 ≠ 0 := hrs_pos.ne'
      rw [hs_sq]
      field_simp [hrs_ne]
    rw [hcomp, K.map_norm_sq_starProjection_stdGaussian, hdim,
      Nat.cast_sub (le_of_injective_mulVec hX)]
  have hcomp_law := (HasLaw.mk (by fun_prop) hmap).fun_comp hY
  have heq : (fun ω ↦ rss X (Y ω) / (r * σ₀ ^ 2)) =
      fun ω ↦ ‖K.starProjection (Y ω - X.toEuclideanLin β₀)‖ ^ 2 / (r * σ₀ ^ 2) :=
    funext hrss_sub
  rwa [heq]

/-- Finite-sample chi-squared law of $\mathrm{RSS} / (r \sigma_0^2)$ in the additive
standard-Gaussian model $Y = X \beta_0 + \sigma_{\mathrm{dgp}} U$ with
$\sigma_{\mathrm{dgp}}^2 = r \sigma_0^2$. -/
theorem hasLaw_rss_div_chiSquared_of_add_smul_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) {σ₀ σdgp r : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 < r)
    (hσ : σdgp ^ 2 = r * σ₀ ^ 2) (β₀ : EuclideanSpace ℝ (Fin d))
    {U : Ω → EuclideanSpace ℝ (Fin n)}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    HasLaw (fun ω ↦ rss X (X.toEuclideanLin β₀ + σdgp • U ω) / (r * σ₀ ^ 2))
      (chiSquaredMeasure ((n : ℝ) - d)) P :=
  hasLaw_rss_div_chiSquared_of_multivariateGaussian hX hσ₀ hr β₀
    (hasLaw_sub_multivariateGaussian_of_add_smul_stdGaussian X β₀ hσ hU)

private lemma ae_rss_eq_zero_of_multivariateGaussian_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) (σ₀ : ℝ) (β₀ : EuclideanSpace ℝ (Fin d))
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw (fun ω ↦ Y ω - X.toEuclideanLin β₀)
      (multivariateGaussian 0 (((0 : ℝ) * σ₀ ^ 2) • 1)) P) :
    (fun ω ↦ rss X (Y ω) / σ₀ ^ 2) =ᵐ[P] 0 := by
  have hdirac : HasLaw (fun ω ↦ Y ω - X.toEuclideanLin β₀) (Measure.dirac 0) P := by
    simpa only [zero_mul, zero_smul, multivariateGaussian_zero_right] using hY
  have hae := hdirac.ae_eq_of_dirac
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (LinearMap.range X.toEuclideanLin)ᗮ
  have hmean_zero : K.starProjection (X.toEuclideanLin β₀) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ β₀)
  filter_upwards [hae] with ω hω
  change rss X (Y ω) / σ₀ ^ 2 = 0
  rw [rss_eq_norm_sq_starProjection_orthogonal hunit, ← sub_zero (K.starProjection (Y ω)),
    ← hmean_zero, ← map_sub, hω, map_zero, norm_zero, zero_pow two_ne_zero, zero_div]

/-- Under the Gaussian DGP $Y - X\beta_0 \sim N(0, r \sigma_0^2 I_n)$ ($0 \le r$, $0 < \sigma_0$),
$\mathrm{RSS}(X, Y) / \sigma_0^2$ belongs to $L^2(P)$. -/
theorem memLp_rss_div_of_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 ≤ r)
    (β₀ : EuclideanSpace ℝ (Fin d)) {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw (fun ω ↦ Y ω - X.toEuclideanLin β₀)
      (multivariateGaussian 0 ((r * σ₀ ^ 2) • 1)) P) :
    MemLp (fun ω ↦ rss X (Y ω) / σ₀ ^ 2) 2 P := by
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  rcases hr.eq_or_lt' with rfl | hr_pos
  · exact (memLp_const (0 : ℝ)).ae_eq
      (ae_rss_eq_zero_of_multivariateGaussian_zero hX σ₀ β₀ hY).symm
  · have hW := hasLaw_rss_div_chiSquared_of_multivariateGaussian hX hσ₀ hr_pos β₀ hY
    have hnd_nonneg : 0 ≤ (n : ℝ) - d :=
      sub_nonneg.mpr (Nat.cast_le.mpr (le_of_injective_mulVec hX))
    have hmem_chi : MemLp (id : ℝ → ℝ) 2 (chiSquaredMeasure ((n : ℝ) - d)) := by
      rcases hnd_nonneg.eq_or_lt' with h0 | hpos
      · rw [h0, chiSquaredMeasure_zero]
        exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_dirac (by simp))
      · exact memLp_id_chiSquaredMeasure_pos hpos
    have hmul : (fun ω ↦ rss X (Y ω) / σ₀ ^ 2) =
        fun ω ↦ r * (rss X (Y ω) / (r * σ₀ ^ 2)) := by
      funext ω
      have hr_ne : r ≠ 0 := hr_pos.ne'
      field_simp [hr_ne]
    rw [hmul]
    exact (hW.memLp hmem_chi).const_mul r

/-- Exact finite-sample mean under the Gaussian DGP:
$\mathbb{E}[\mathrm{RSS}(X, Y) / \sigma_0^2] = (n - d) r$. -/
theorem integral_rss_div_of_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 ≤ r)
    (β₀ : EuclideanSpace ℝ (Fin d)) {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw (fun ω ↦ Y ω - X.toEuclideanLin β₀)
      (multivariateGaussian 0 ((r * σ₀ ^ 2) • 1)) P) :
    ∫ ω, rss X (Y ω) / σ₀ ^ 2 ∂P = ((n : ℝ) - d) * r := by
  rcases hr.eq_or_lt' with rfl | hr_pos
  · rw [integral_eq_zero_of_ae (ae_rss_eq_zero_of_multivariateGaussian_zero hX σ₀ β₀ hY), mul_zero]
  · have hW := hasLaw_rss_div_chiSquared_of_multivariateGaussian hX hσ₀ hr_pos β₀ hY
    have hnd_nonneg : 0 ≤ (n : ℝ) - d :=
      sub_nonneg.mpr (Nat.cast_le.mpr (le_of_injective_mulVec hX))
    have hmul : (fun ω ↦ rss X (Y ω) / σ₀ ^ 2) =
        fun ω ↦ r * (rss X (Y ω) / (r * σ₀ ^ 2)) := by
      funext ω
      have hr_ne : r ≠ 0 := hr_pos.ne'
      field_simp [hr_ne]
    rw [hmul, integral_const_mul, hW.integral_eq,
      integral_id_chiSquaredMeasure hnd_nonneg, mul_comm]

/-- Exact finite-sample variance under the Gaussian DGP:
$\mathrm{Var}(\mathrm{RSS}(X, Y) / \sigma_0^2) = 2 (n - d) r^2$. -/
theorem variance_rss_div_of_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 ≤ r)
    (β₀ : EuclideanSpace ℝ (Fin d)) {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw (fun ω ↦ Y ω - X.toEuclideanLin β₀)
      (multivariateGaussian 0 ((r * σ₀ ^ 2) • 1)) P) :
    variance (fun ω ↦ rss X (Y ω) / σ₀ ^ 2) P = 2 * ((n : ℝ) - d) * r ^ 2 := by
  rcases hr.eq_or_lt' with rfl | hr_pos
  · rw [variance_congr (ae_rss_eq_zero_of_multivariateGaussian_zero hX σ₀ β₀ hY), variance_zero]
    ring
  · have hW := hasLaw_rss_div_chiSquared_of_multivariateGaussian hX hσ₀ hr_pos β₀ hY
    have hnd_nonneg : 0 ≤ (n : ℝ) - d :=
      sub_nonneg.mpr (Nat.cast_le.mpr (le_of_injective_mulVec hX))
    have hmul : (fun ω ↦ rss X (Y ω) / σ₀ ^ 2) =
        fun ω ↦ r * (rss X (Y ω) / (r * σ₀ ^ 2)) := by
      funext ω
      have hr_ne : r ≠ 0 := hr_pos.ne'
      field_simp [hr_ne]
    rw [hmul, variance_const_mul, hW.variance_eq,
      variance_id_chiSquaredMeasure hnd_nonneg]
    ring

/-- Concentration in probability of $\mathrm{RSS} / (n \sigma_0^2) \to r$ under the Gaussian DGP as
$n \to \infty$ with $d$ fixed. -/
theorem tendstoInMeasure_rss_div_of_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 ≤ r) (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d))
    {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ᶠ n in atTop, HasLaw (fun ω ↦ Y n ω - (X n).toEuclideanLin (β₀ n))
      (multivariateGaussian 0 ((r * σ₀ ^ 2) • 1)) P) :
    TendstoInMeasure P (fun n ω ↦ rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)) atTop (fun _ ↦ r) := by
  obtain ⟨_, hn₀⟩ := hY.exists
  let _ : IsProbabilityMeasure P := hn₀.isProbabilityMeasure
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hmean_err : Tendsto (fun n : ℕ ↦ (d : ℝ) * r / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hvar_lim : Tendsto (fun n : ℕ ↦ (2 * r ^ 2 / (n : ℝ)) / (ε / 2) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 * r ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [zero_div] using h1.div_const ((ε / 2) ^ 2)
  have hlimsup : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 * r ^ 2 / (n : ℝ)) / (ε / 2) ^ 2))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hvar_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimsup
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1, hX, hY, hmean_err.eventually (gt_mem_nhds (half_pos hε))]
    with n hn hXn hYn herr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdn : d ≤ n := le_of_injective_mulVec hXn
  let Z : Ω → ℝ := fun ω ↦ rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)
  have hZ_eq : Z = fun ω ↦ (n : ℝ)⁻¹ * (rss (X n) (Y n ω) / σ₀ ^ 2) := by
    funext ω
    dsimp [Z]
    field_simp [hn_pos.ne']
  have hZ_mem : MemLp Z 2 P := by
    rw [hZ_eq]
    exact (memLp_rss_div_of_multivariateGaussian hXn hσ₀ hr (β₀ n) hYn).const_mul (n : ℝ)⁻¹
  have hZ_int : P[Z] = ((n : ℝ) - d) * r / (n : ℝ) := by
    change ∫ ω, Z ω ∂P = _
    rw [hZ_eq, integral_const_mul, integral_rss_div_of_multivariateGaussian hXn hσ₀ hr (β₀ n) hYn,
      inv_mul_eq_div]
  have hZ_var : variance Z P = 2 * ((n : ℝ) - d) * r ^ 2 / (n : ℝ) ^ 2 := by
    rw [hZ_eq, variance_const_mul, variance_rss_div_of_multivariateGaussian hXn hσ₀ hr (β₀ n) hYn]
    ring
  have hmean_dist : |P[Z] - r| = (d : ℝ) * r / (n : ℝ) := by
    rw [hZ_int]
    have hident : ((n : ℝ) - d) * r / (n : ℝ) - r = -((d : ℝ) * r / (n : ℝ)) := by
      field_simp [hn_pos.ne']
      ring
    rw [hident, abs_neg, abs_of_nonneg (by positivity)]
  have hsub : {ω | ε ≤ dist (Z ω) r} ⊆ {ω | ε / 2 ≤ |Z ω - P[Z]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    have htri := abs_sub_le (Z ω) (P[Z]) r
    linarith [hmean_dist, herr]
  have hcheb := (measure_mono hsub).trans (meas_ge_le_variance_div_sq hZ_mem (half_pos hε))
  refine hcheb.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity)))
  rw [hZ_var]
  have hnd_le : (n : ℝ) - d ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hnd_nonneg : 0 ≤ (n : ℝ) - d := sub_nonneg.mpr (Nat.cast_le.mpr hdn)
  calc
    2 * ((n : ℝ) - d) * r ^ 2 / (n : ℝ) ^ 2
        ≤ 2 * (n : ℝ) * r ^ 2 / (n : ℝ) ^ 2 := by
      gcongr
    _ = 2 * r ^ 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']

/-- Concentration in probability of $\mathrm{RSS} / (n \sigma_0^2) \to r$ in the additive
standard-Gaussian model $Y_n = X_n \beta_{0, n} + \sigma_{\mathrm{dgp}} U_n$ with
$\sigma_{\mathrm{dgp}}^2 = r \sigma_0^2$. -/
theorem tendstoInMeasure_rss_div_of_add_smul_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    {σ₀ σdgp r : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 ≤ r) (hσ : σdgp ^ 2 = r * σ₀ ^ 2)
    (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d))
    {U : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hU : ∀ᶠ n in atTop, HasLaw (U n) (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    TendstoInMeasure P
      (fun n ω ↦ rss (X n) ((X n).toEuclideanLin (β₀ n) + σdgp • U n ω) / ((n : ℝ) * σ₀ ^ 2))
      atTop (fun _ ↦ r) := by
  refine tendstoInMeasure_rss_div_of_multivariateGaussian hX hσ₀ hr β₀ ?_
  filter_upwards [hU] with n hUn
  exact hasLaw_sub_multivariateGaussian_of_add_smul_stdGaussian (X n) (β₀ n) hσ hUn

end GaussianDGP

/-! ### General Finite-Variance I.I.D. Error Model (Corollary 1) -/

section GeneralIID

private lemma norm_sq_starProjection_eq_sum_sq_inner {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    ‖V.starProjection x‖ ^ 2 =
      ∑ k : Fin (Module.finrank ℝ V),
        ⟪(stdOrthonormalBasis ℝ V k : EuclideanSpace ℝ (Fin n)), x⟫ ^ 2 := by
  let b := stdOrthonormalBasis ℝ V
  calc
    ‖V.starProjection x‖ ^ 2 = ‖V.orthogonalProjectionOnto x‖ ^ 2 := by
      rw [Submodule.starProjection_apply, Submodule.norm_coe]
    _ = ∑ k : Fin (Module.finrank ℝ V), ⟪b k, V.orthogonalProjectionOnto x⟫ ^ 2 :=
      (b.sum_sq_inner_right (V.orthogonalProjectionOnto x)).symm
    _ = ∑ k : Fin (Module.finrank ℝ V), ⟪(b k : EuclideanSpace ℝ (Fin n)), x⟫ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

private lemma rss_eq_norm_sq_sub_norm_sq_starProjection {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec)
    (β₀ : EuclideanSpace ℝ (Fin d)) (eps : EuclideanSpace ℝ (Fin n)) :
    rss X (X.toEuclideanLin β₀ + eps) =
      ‖eps‖ ^ 2 - ‖(LinearMap.range X.toEuclideanLin).starProjection eps‖ ^ 2 := by
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range X.toEuclideanLin
  have hzero : Vᗮ.starProjection (X.toEuclideanLin β₀) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ β₀)
  have hrss : rss X (X.toEuclideanLin β₀ + eps) = ‖Vᗮ.starProjection eps‖ ^ 2 := by
    rw [rss_eq_norm_sq_starProjection_orthogonal hunit, map_add, hzero, zero_add]
  have hpyth : ‖eps‖ ^ 2 = ‖V.starProjection eps‖ ^ 2 + ‖Vᗮ.starProjection eps‖ ^ 2 := by
    have hsplit : eps = V.starProjection eps + Vᗮ.starProjection eps :=
      (V.starProjection_add_starProjection_orthogonal eps).symm
    have horth : ⟪V.starProjection eps, Vᗮ.starProjection eps⟫ = 0 :=
      (Submodule.mem_orthogonal V _).mp (Submodule.starProjection_apply_mem Vᗮ eps) _
        (Submodule.starProjection_apply_mem V eps)
    conv_lhs => rw [hsplit, norm_add_sq_real, horth]
    ring
  linarith

private lemma memLp_linearComb_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℕ → Ω → ℝ}
    (hIdent : ∀ i, IdentDistrib (ε i) (ε 0) P P) (hLp : MemLp (ε 0) 2 P)
    {n : ℕ} (c : Fin n → ℝ) :
    MemLp (fun ω ↦ ∑ i : Fin n, c i * ε i.1 ω) 2 P := by
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (fun ω ↦ c i * ε i.1 ω) 2 P :=
    fun i _ ↦ ((hIdent i.1).symm.memLp_snd hLp).const_mul (c i)
  exact memLp_finsetSum Finset.univ hmem

private lemma integral_sq_linearComb_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hIndep : Pairwise fun i j ↦ IndepFun (ε i) (ε j) P)
    (hIdent : ∀ i, IdentDistrib (ε i) (ε 0) P P) (hLp : MemLp (ε 0) 2 P)
    (hMean : ∫ ω, ε 0 ω ∂P = 0) {n : ℕ} (c : Fin n → ℝ) :
    ∫ ω, (∑ i : Fin n, c i * ε i.1 ω) ^ 2 ∂P = (∑ i : Fin n, c i ^ 2) * variance (ε 0) P := by
  let Z : Ω → ℝ := fun ω ↦ ∑ i : Fin n, c i * ε i.1 ω
  have hZ_mem : MemLp Z 2 P := memLp_linearComb_eps hIdent hLp c
  have hZ_int : P[Z] = 0 := by
    change ∫ ω, ∑ i : Fin n, c i * ε i.1 ω ∂P = 0
    rw [integral_finsetSum _ fun i _ ↦ (((hIdent i.1).symm.memLp_snd hLp).integrable
      one_le_two).const_mul (c i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, (hIdent i.1).integral_eq, hMean, mul_zero]
  rw [← variance_of_integral_eq_zero hZ_mem.aemeasurable hZ_int]
  have hZ_eq : Z = ∑ i : Fin n, fun ω ↦ c i * ε i.1 ω := by
    funext ω
    exact (Finset.sum_apply ω Finset.univ fun i ω' ↦ c i * ε i.1 ω').symm
  rw [hZ_eq, IndepFun.variance_sum]
  · simp_rw [variance_const_mul, (hIdent _).variance_eq, ← Finset.sum_mul]
  · intro i _
    exact ((hIdent i.1).symm.memLp_snd hLp).const_mul (c i)
  · intro i _ j _ hij
    exact (hIndep (Fin.val_ne_of_ne hij)).comp (measurable_const_mul (c i))
      (measurable_const_mul (c j))

private lemma integrable_norm_sq_starProjection_eps {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℕ → Ω → ℝ}
    (hIdent : ∀ i, IdentDistrib (ε i) (ε 0) P P) (hLp : MemLp (ε 0) 2 P)
    {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Integrable (fun ω ↦
      ‖V.starProjection (WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω)‖ ^ 2) P := by
  simp_rw [norm_sq_starProjection_eq_sum_sq_inner V]
  refine integrable_finsetSum _ fun k _ ↦ ?_
  let c : Fin n → ℝ := fun i ↦ (stdOrthonormalBasis ℝ V k : EuclideanSpace ℝ (Fin n)) i
  have hinner (ω : Ω) :
      ⟪(stdOrthonormalBasis ℝ V k : EuclideanSpace ℝ (Fin n)),
        WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω⟫ = ∑ i : Fin n, c i * ε i.1 ω := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, c]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simp_rw [hinner]
  exact (memLp_linearComb_eps hIdent hLp c).integrable_sq

private lemma integral_norm_sq_starProjection_eps {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hIndep : Pairwise fun i j ↦ IndepFun (ε i) (ε j) P)
    (hIdent : ∀ i, IdentDistrib (ε i) (ε 0) P P) (hLp : MemLp (ε 0) 2 P)
    (hMean : ∫ ω, ε 0 ω ∂P = 0) {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∫ ω, ‖V.starProjection (WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω)‖ ^ 2 ∂P =
      (Module.finrank ℝ V : ℝ) * variance (ε 0) P := by
  let b := stdOrthonormalBasis ℝ V
  simp_rw [norm_sq_starProjection_eq_sum_sq_inner V]
  have hinner (k : Fin (Module.finrank ℝ V)) (ω : Ω) :
      ⟪(b k : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω⟫ =
        ∑ i : Fin n, (b k : EuclideanSpace ℝ (Fin n)) i * ε i.1 ω := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ V))),
      Integrable (fun ω ↦
        ⟪(b k : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω⟫ ^ 2) P :=
    fun k _ ↦ by
      simp_rw [hinner k]
      exact (memLp_linearComb_eps hIdent hLp _).integrable_sq
  rw [integral_finsetSum _ hint_k]
  have hterm : ∀ k : Fin (Module.finrank ℝ V),
      ∫ ω, ⟪(b k : EuclideanSpace ℝ (Fin n)),
        WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω⟫ ^ 2 ∂P = variance (ε 0) P := by
    intro k
    simp_rw [hinner k]
    rw [integral_sq_linearComb_eps hIndep hIdent hLp hMean]
    have hnorm : ∑ i : Fin n, (b k : EuclideanSpace ℝ (Fin n)) i ^ 2 = 1 := by
      have h1 : ‖(b k : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
        rw [Submodule.norm_coe, b.orthonormal.norm_eq_one k, one_pow]
      rwa [EuclideanSpace.real_norm_sq_eq] at h1
    rw [hnorm, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Integrability of $\mathrm{RSS}(X, Y)$ under general pairwise-independent, identically
distributed, mean-zero finite-variance errors. -/
theorem integrable_rss_of_pairwise_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℕ → Ω → ℝ}
    (hIdent : ∀ i, IdentDistrib (ε i) (ε 0) P P) (hLp : MemLp (ε 0) 2 P)
    {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ} (hX : Function.Injective X.mulVec)
    (β₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ rss X (X.toEuclideanLin β₀ + WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω)) P := by
  have hrss (ω : Ω) :
      rss X (X.toEuclideanLin β₀ + WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω) =
        (∑ i : Fin n, ε i.1 ω ^ 2) -
          ‖(LinearMap.range X.toEuclideanLin).starProjection
            (WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω)‖ ^ 2 := by
    rw [rss_eq_norm_sq_sub_norm_sq_starProjection hX, EuclideanSpace.real_norm_sq_eq]
  simp_rw [hrss]
  have hint_eps : Integrable (fun ω ↦ ∑ i : Fin n, ε i.1 ω ^ 2) P :=
    integrable_finsetSum _ fun i _ ↦ ((hIdent i.1).symm.memLp_snd hLp).integrable_sq
  exact hint_eps.sub (integrable_norm_sq_starProjection_eps hIdent hLp _)

/-- Exact finite-sample mean of $\mathrm{RSS}(X, Y)$ under general pairwise-independent, identically
distributed, mean-zero finite-variance errors:
$\mathbb{E}[\mathrm{RSS}(X, Y)] = (n - d) \mathrm{Var}(\varepsilon_0)$. -/
theorem integral_rss_of_pairwise_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hIndep : Pairwise fun i j ↦ IndepFun (ε i) (ε j) P)
    (hIdent : ∀ i, IdentDistrib (ε i) (ε 0) P P) (hLp : MemLp (ε 0) 2 P)
    (hMean : ∫ ω, ε 0 ω ∂P = 0) {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) (β₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, rss X (X.toEuclideanLin β₀ + WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω) ∂P =
      ((n : ℝ) - d) * variance (ε 0) P := by
  have hrss (ω : Ω) :
      rss X (X.toEuclideanLin β₀ + WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω) =
        (∑ i : Fin n, ε i.1 ω ^ 2) -
          ‖(LinearMap.range X.toEuclideanLin).starProjection
            (WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω)‖ ^ 2 := by
    rw [rss_eq_norm_sq_sub_norm_sq_starProjection hX, EuclideanSpace.real_norm_sq_eq]
  simp_rw [hrss]
  have hint_sq (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (fun ω ↦ ε i.1 ω ^ 2) P :=
    ((hIdent i.1).symm.memLp_snd hLp).integrable_sq
  have hint_eps : Integrable (fun ω ↦ ∑ i : Fin n, ε i.1 ω ^ 2) P :=
    integrable_finsetSum _ hint_sq
  have hint_proj := integrable_norm_sq_starProjection_eps hIdent hLp
    (LinearMap.range X.toEuclideanLin)
  rw [integral_sub hint_eps hint_proj, integral_finsetSum _ hint_sq]
  have hsq_term (i : Fin n) : ∫ ω, ε i.1 ω ^ 2 ∂P = variance (ε 0) P := by
    rw [← variance_of_integral_eq_zero ((hIdent i.1).symm.memLp_snd hLp).aemeasurable
      (by rw [(hIdent i.1).integral_eq, hMean]), (hIdent i.1).variance_eq]
  simp_rw [hsq_term, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    integral_norm_sq_starProjection_eps hIndep hIdent hLp hMean,
    finrank_range_toEuclideanLin hX]
  ring

/-- Exact finite-sample mean of $\mathrm{RSS}(X, Y) / \sigma_0^2$ under general
pairwise-independent, identically distributed, mean-zero errors of variance $r \sigma_0^2$:
$\mathbb{E}[\mathrm{RSS}(X, Y) / \sigma_0^2] = (n - d) r$. -/
theorem integral_rss_div_of_pairwise_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hIndep : Pairwise fun i j ↦ IndepFun (ε i) (ε j) P)
    (hIdent : ∀ i, IdentDistrib (ε i) (ε 0) P P) (hLp : MemLp (ε 0) 2 P)
    (hMean : ∫ ω, ε 0 ω ∂P = 0) {σ₀ r : ℝ} (hσ₀ : 0 < σ₀)
    (hVar : variance (ε 0) P = r * σ₀ ^ 2) {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : Function.Injective X.mulVec) (β₀ : EuclideanSpace ℝ (Fin d))
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ ω, Y ω = X.toEuclideanLin β₀ + WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω) :
    ∫ ω, rss X (Y ω) / σ₀ ^ 2 ∂P = ((n : ℝ) - d) * r := by
  have heq : (fun ω ↦ rss X (Y ω) / σ₀ ^ 2) =
      fun ω ↦ rss X (X.toEuclideanLin β₀ + WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω) / σ₀ ^ 2 := by
    funext ω
    rw [hY ω]
  rw [heq, integral_div, integral_rss_of_pairwise_iid hIndep hIdent hLp hMean hX β₀, hVar]
  have hσ₀_ne : σ₀ ≠ 0 := hσ₀.ne'
  field_simp [hσ₀_ne]

/-- Concentration in probability of $\mathrm{RSS} / (n \sigma_0^2) \to r$ under general
pairwise-independent, identically distributed, mean-zero finite-variance errors. -/
theorem tendstoInMeasure_rss_div_of_pairwise_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hIndep : Pairwise fun i j ↦ IndepFun (ε i) (ε j) P)
    (hIdent : ∀ i, IdentDistrib (ε i) (ε 0) P P) (hLp : MemLp (ε 0) 2 P)
    (hMean : ∫ ω, ε 0 ω ∂P = 0) {σ₀ r : ℝ} (hσ₀ : 0 < σ₀)
    (hVar : variance (ε 0) P = r * σ₀ ^ 2) {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d)) {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ n ω, Y n ω = (X n).toEuclideanLin (β₀ n) + WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω) :
    TendstoInMeasure P (fun n ω ↦ rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)) atTop (fun _ ↦ r) := by
  let A : ℕ → Ω → ℝ := fun n ω ↦ ((∑ i ∈ Finset.range n, ε i ω ^ 2) / (n : ℝ)) / σ₀ ^ 2
  let B : ℕ → Ω → ℝ := fun n ω ↦
    ‖(LinearMap.range (X n).toEuclideanLin).starProjection
        (WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω)‖ ^ 2 /
      ((n : ℝ) * σ₀ ^ 2)
  have hA_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ A n ω) atTop (𝓝 r) := by
    have hslln := strong_law_ae_real (fun i ω ↦ ε i ω ^ 2) hLp.integrable_sq
      (fun i j hij ↦ (hIndep hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2))
      (fun i ↦ (hIdent i).sq)
    have hsq_int : ∫ ω, ε 0 ω ^ 2 ∂P = r * σ₀ ^ 2 := by
      rw [← variance_of_integral_eq_zero hLp.aemeasurable hMean, hVar]
    filter_upwards [hslln] with ω hω
    have hdiv := hω.div_const (σ₀ ^ 2)
    rw [hsq_int, mul_div_cancel_right₀ r (sq_pos_of_pos hσ₀).ne'] at hdiv
    exact hdiv
  have hA_meas (n : ℕ) : AEStronglyMeasurable (A n) P := by
    have hterm : ∀ i : ℕ, AEStronglyMeasurable (fun ω ↦ ε i ω ^ 2) P := fun i ↦
      ((hIdent i).symm.aestronglyMeasurable_snd hLp.aestronglyMeasurable).pow 2
    simpa only [A, div_eq_mul_inv] using AEStronglyMeasurable.mul_const
      (AEStronglyMeasurable.mul_const
        (Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun i _ ↦ hterm i) (n : ℝ)⁻¹)
      (σ₀ ^ 2)⁻¹
  have hA_meas_tend := tendstoInMeasure_of_tendsto_ae hA_meas hA_ae
  rw [tendstoInMeasure_iff_measureReal_dist] at hA_meas_tend ⊢
  intro δ hδ
  have hB_lim : Tendsto (fun n : ℕ ↦ P.real {ω | δ / 2 ≤ B n ω}) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ ↦ (d : ℝ) * r / ((δ / 2) * (n : ℝ))) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ (d : ℝ) * r / ((δ / 2) * (n : ℝ))) =
          fun n : ℕ ↦ ((d : ℝ) * r / (δ / 2)) / (n : ℝ) := by
        funext n
        ring
      rw [heq]
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htop
    filter_upwards [eventually_ge_atTop 1, hX] with n hn hXn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hB_nonneg : 0 ≤ᵐ[P] B n :=
      Eventually.of_forall fun ω ↦ div_nonneg (sq_nonneg _) (by positivity)
    have hB_int : Integrable (B n) P :=
      (integrable_norm_sq_starProjection_eps hIdent hLp _).div_const ((n : ℝ) * σ₀ ^ 2)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hB_nonneg hB_int (δ / 2)
    have hB_integral : ∫ ω, B n ω ∂P = (d : ℝ) * r / (n : ℝ) := by
      change ∫ ω,
        ‖(LinearMap.range (X n).toEuclideanLin).starProjection
            (WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω)‖ ^ 2 /
          ((n : ℝ) * σ₀ ^ 2) ∂P = _
      rw [integral_div, integral_norm_sq_starProjection_eps hIndep hIdent hLp hMean,
        finrank_range_toEuclideanLin hXn, hVar]
      have hσ₀_ne : σ₀ ≠ 0 := hσ₀.ne'
      field_simp [hσ₀_ne]
    rw [hB_integral] at hmarkov
    have hpos_den : 0 < δ / 2 := half_pos hδ
    have hdiv := (le_div_iff₀' hpos_den).mpr hmarkov
    refine hdiv.trans_eq ?_
    ring
  have hsum_zero : Tendsto (fun n : ℕ ↦ P.real {ω | δ / 2 ≤ dist (A n ω) r} +
      P.real {ω | δ / 2 ≤ B n ω}) atTop (𝓝 0) := by
    simpa only [add_zero] using (hA_meas_tend (δ / 2) (half_pos hδ)).add hB_lim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero
  filter_upwards [eventually_ge_atTop 1, hX] with n hn hXn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrss_sub (ω : Ω) :
      rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2) = A n ω - B n ω := by
    rw [hY n ω, rss_eq_norm_sq_sub_norm_sq_starProjection hXn, EuclideanSpace.real_norm_sq_eq]
    have hsum_range : (∑ i : Fin n, (WithLp.toLp 2 (fun j : Fin n ↦ ε j.1 ω)) i ^ 2) =
        ∑ i ∈ Finset.range n, ε i ω ^ 2 := by
      simpa using Fin.sum_univ_eq_sum_range (fun i ↦ ε i ω ^ 2) n
    dsimp [A, B]
    rw [hsum_range, sub_div, div_div]
  have hsub : {ω | δ ≤ dist (rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)) r} ⊆
      {ω | δ / 2 ≤ dist (A n ω) r} ∪ {ω | δ / 2 ≤ B n ω} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq, hrss_sub ω] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hB0 : 0 ≤ B n ω := div_nonneg (sq_nonneg _) (by positivity)
    have htri := abs_sub_le (A n ω - B n ω) (A n ω) r
    have hBA : |(A n ω - B n ω) - A n ω| = B n ω := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hB0]
    linarith [hnot.1, hnot.2]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end GeneralIID

/-! ### Two-Sided Non-Identifiability of `ppcPValueKnown` and `ppcSelector` -/

section NonIdentifiability

private lemma one_sub_measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : Set Ω) :
    1 - P.real Sᶜ ≤ P.real S := by
  have huniv : (1 : ℝ) = P.real (S ∪ Sᶜ) := by rw [Set.union_compl_self, probReal_univ]
  have hsub : P.real (S ∪ Sᶜ) ≤ P.real S + P.real Sᶜ := measureReal_union_le S Sᶜ
  linarith

/-- Under concentration $\mathrm{RSS}(X_n, Y_n) / (n \sigma_0^2) \to r$ with $1 < r$,
the known-variance PPC $p$-value $p_n(\eta)$ converges to $0$ in probability for every
$\eta > 0$. -/
theorem tendstoInMeasure_ppcPValueKnown_zero_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ₀ η r : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 < η) {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    (hr : 1 < r) {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (htend : TendstoInMeasure P
      (fun n ω ↦ rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)) atTop (fun _ ↦ r)) :
    TendstoInMeasure P (fun n ω ↦ ppcPValueKnown σ₀ η (X n) (Y n ω)) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at htend ⊢
  intro ε hε
  set r' : ℝ := (1 + r) / 2
  have hr'1 : 1 < r' := by dsimp [r']; linarith
  have hr'r : r' < r := by dsimp [r']; linarith
  have hδ : 0 < r - r' := sub_pos.mpr hr'r
  have htail_lim : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) * (r' - 1) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos (sub_pos.mpr hr'1)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (htend (r - r') hδ)
  filter_upwards [eventually_ge_atTop 1, hX, htail_lim.eventually (gt_mem_nhds hε)]
    with n hn hXn htail
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  rw [ppcPValueKnown_eq hσ₀ hη hXn (Y n ω),
    abs_of_nonneg (sub_nonneg.mpr (cdf_le_one _ _))] at hω
  by_contra hnot
  have hrss_ge : (n : ℝ) * r' ≤ rss (X n) (Y n ω) / σ₀ ^ 2 := by
    have hlt : r' ≤ rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2) := by
      have h1 := not_le.mp hnot
      have h2 := abs_lt.mp h1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlt hn_pos.le
    refine hmul.trans_eq ?_
    field_simp [hn_pos.ne']
  have hcdf_le : 1 - cdf (chiSquaredMeasure n) (rss (X n) (Y n ω) / σ₀ ^ 2) ≤
      1 - cdf (chiSquaredMeasure n) ((n : ℝ) * r') :=
    sub_le_sub_left (monotone_cdf (chiSquaredMeasure n) hrss_ge) 1
  have hnt : (n : ℝ) < (n : ℝ) * r' := lt_mul_of_one_lt_right hn_pos hr'1
  have hcheb := one_sub_cdf_chiSquaredMeasure_le hn hnt
  have heq : 2 * (n : ℝ) / ((n : ℝ) * r' - (n : ℝ)) ^ 2 = 2 / ((n : ℝ) * (r' - 1) ^ 2) := by
    field_simp [hn_pos.ne']
  rw [heq] at hcheb
  linarith

/-- Under concentration $\mathrm{RSS}(X_n, Y_n) / (n \sigma_0^2) \to r$ with $1 < r$, the
known-variance PPC selector on any positive grid $G$ rejects all grid points (`ppcSelector = ⊤`)
with probability tending to $1$. -/
theorem tendsto_probReal_ppcSelector_eq_top_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) {d : ℕ} {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    (hr : 1 < r) {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (htend : TendstoInMeasure P
      (fun n ω ↦ rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)) atTop (fun _ ↦ r))
    {G : Finset ℝ} (hG : ∀ η ∈ G, 0 < η) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ P.real {ω | ppcSelector G (ppcPValueKnown σ₀ · (X n) (Y n ω)) α = ⊤})
      atTop (𝓝 1) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at htend
  set r' : ℝ := (1 + r) / 2
  have hr'1 : 1 < r' := by dsimp [r']; linarith
  have hr'r : r' < r := by dsimp [r']; linarith
  have hδ : 0 < r - r' := sub_pos.mpr hr'r
  have hq := eventually_quantile_chiSquaredMeasure_lt_mul hα hr'1
  have hlow_lim : Tendsto (fun n ↦ 1 - P.real {ω | r - r' ≤
      dist (rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)) r}) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (htend (r - r') hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hX, hq] with n hn hXn hqn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let E : Set Ω := {ω | r' ≤ rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)}
    have hEc : Eᶜ ⊆ {ω | r - r' ≤ dist (rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)) r} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, E] at hω
      simp only [Set.mem_ofPred_eq, Real.dist_eq]
      calc
        r - r' ≤ r - rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2) := by linarith
        _ ≤ |r - rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)| := le_abs_self _
        _ = |rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2) - r| := abs_sub_comm _ _
    have hE_sub : E ⊆ {ω | ppcSelector G (ppcPValueKnown σ₀ · (X n) (Y n ω)) α = ⊤} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, E] at hω ⊢
      have hrss_gt : (chiSquaredMeasure n).quantile (1 - α) < rss (X n) (Y n ω) / σ₀ ^ 2 := by
        refine hqn.trans_le ?_
        have hmul := mul_le_mul_of_nonneg_left hω hn_pos.le
        refine hmul.trans_eq ?_
        field_simp [hn_pos.ne']
      exact ppcSelector_ppcPValueKnown_eq_top hn hσ₀ hXn (Y n ω) hG hα hrss_gt
    have h1 := one_sub_measureReal_compl_le (P := P) E
    have h2 : P.real Eᶜ ≤ P.real {ω | r - r' ≤
        dist (rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)) r} :=
      measureReal_mono hEc
    linarith [measureReal_mono (μ := P) hE_sub]
  · filter_upwards with n
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Under concentration $\mathrm{RSS}(X_n, Y_n) / (n \sigma_0^2) \to r$ with $r < 1$,
the known-variance PPC $p$-value $p_n(\eta)$ converges to $1$ in probability for every
$\eta > 0$. -/
theorem tendstoInMeasure_ppcPValueKnown_one_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ₀ η r : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 < η) {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    (hr : r < 1) {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (htend : TendstoInMeasure P
      (fun n ω ↦ rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)) atTop (fun _ ↦ r)) :
    TendstoInMeasure P (fun n ω ↦ ppcPValueKnown σ₀ η (X n) (Y n ω)) atTop (fun _ ↦ 1) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at htend ⊢
  intro ε hε
  set r' : ℝ := (r + 1) / 2
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'1 : r' < 1 := by dsimp [r']; linarith
  have hδ : 0 < r' - r := sub_pos.mpr hrr'
  have htail_lim : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) * (1 - r') ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos (sub_pos.mpr hr'1)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (htend (r' - r) hδ)
  filter_upwards [eventually_ge_atTop 1, hX, htail_lim.eventually (gt_mem_nhds hε)]
    with n hn hXn htail
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  rw [ppcPValueKnown_eq hσ₀ hη hXn (Y n ω)] at hω
  have hdist : |1 - cdf (chiSquaredMeasure n) (rss (X n) (Y n ω) / σ₀ ^ 2) - 1| =
      cdf (chiSquaredMeasure n) (rss (X n) (Y n ω) / σ₀ ^ 2) := by
    have hsub1 : 1 - cdf (chiSquaredMeasure n) (rss (X n) (Y n ω) / σ₀ ^ 2) - 1 =
        -cdf (chiSquaredMeasure n) (rss (X n) (Y n ω) / σ₀ ^ 2) := by ring
    rw [hsub1, abs_neg, abs_of_nonneg (cdf_nonneg _ _)]
  rw [hdist] at hω
  by_contra hnot
  have hrss_le : rss (X n) (Y n ω) / σ₀ ^ 2 ≤ (n : ℝ) * r' := by
    have hlt : rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2) ≤ r' := by
      have h1 := not_le.mp hnot
      have h2 := abs_lt.mp h1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlt hn_pos.le
    exact le_trans (by
      have heq : (n : ℝ) * (rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)) =
          rss (X n) (Y n ω) / σ₀ ^ 2 := by field_simp [hn_pos.ne']
      exact heq.ge) hmul
  have hcdf_le : cdf (chiSquaredMeasure n) (rss (X n) (Y n ω) / σ₀ ^ 2) ≤
      cdf (chiSquaredMeasure n) ((n : ℝ) * r') :=
    monotone_cdf (chiSquaredMeasure n) hrss_le
  have htn : (n : ℝ) * r' < (n : ℝ) := mul_lt_of_lt_one_right hn_pos hr'1
  have hcheb := le_one_sub_cdf_chiSquaredMeasure hn htn
  have heq : 2 * (n : ℝ) / ((n : ℝ) - (n : ℝ) * r') ^ 2 = 2 / ((n : ℝ) * (1 - r') ^ 2) := by
    field_simp [hn_pos.ne']
  rw [heq] at hcheb
  linarith

/-- Under concentration $\mathrm{RSS}(X_n, Y_n) / (n \sigma_0^2) \to r$ with $r < 1$, the
known-variance PPC selector on any nonempty positive grid $G$ collapses to the grid floor
`↑(G.min' hne)` with probability tending to $1$. -/
theorem tendsto_probReal_ppcSelector_eq_min'_of_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) {d : ℕ} {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    (hr : r < 1) {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (htend : TendstoInMeasure P
      (fun n ω ↦ rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)) atTop (fun _ ↦ r))
    {G : Finset ℝ} (hne : G.Nonempty) (hG : ∀ η ∈ G, 0 < η)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto
      (fun n ↦ P.real {ω | ppcSelector G (ppcPValueKnown σ₀ · (X n) (Y n ω)) α = ↑(G.min' hne)})
      atTop (𝓝 1) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at htend
  set r' : ℝ := (r + 1) / 2
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'1 : r' < 1 := by dsimp [r']; linarith
  have hδ : 0 < r' - r := sub_pos.mpr hrr'
  have hq := eventually_mul_le_quantile_chiSquaredMeasure hα hr'1
  have hlow_lim : Tendsto (fun n ↦ 1 - P.real {ω | r' - r ≤
      dist (rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)) r}) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (htend (r' - r) hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hX, hq] with n hn hXn hqn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let E : Set Ω := {ω | rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2) ≤ r'}
    have hEc : Eᶜ ⊆ {ω | r' - r ≤ dist (rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)) r} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, E] at hω
      simp only [Set.mem_ofPred_eq, Real.dist_eq]
      exact le_trans (by linarith) (le_abs_self _)
    have hE_sub : E ⊆ {ω |
        ppcSelector G (ppcPValueKnown σ₀ · (X n) (Y n ω)) α = ↑(G.min' hne)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, E] at hω ⊢
      have hrss_le : rss (X n) (Y n ω) / σ₀ ^ 2 ≤ (chiSquaredMeasure n).quantile (1 - α) := by
        refine le_trans ?_ hqn
        have hmul := mul_le_mul_of_nonneg_left hω hn_pos.le
        refine le_trans (le_of_eq ?_) hmul
        field_simp [hn_pos.ne']
      exact ppcSelector_ppcPValueKnown_eq_min' hn hσ₀ hXn (Y n ω) hne hG hα hrss_le
    have h1 := one_sub_measureReal_compl_le (P := P) E
    have h2 : P.real Eᶜ ≤ P.real {ω | r' - r ≤
        dist (rss (X n) (Y n ω) / ((n : ℝ) * σ₀ ^ 2)) r} :=
      measureReal_mono hEc
    linarith [measureReal_mono (μ := P) hE_sub]
  · filter_upwards with n
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-! #### Instantiation to the Gaussian DGP -/

/-- Over-dispersed Gaussian DGP: for $Y_n - X_n \beta_{0, n} \sim N(0, r \sigma_0^2 I_n)$
with $1 < r$, $p_n(\eta) \to 0$ in probability for every $\eta > 0$. -/
theorem tendstoInMeasure_ppcPValueKnown_zero_of_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    {σ₀ η r : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 < η) (hr : 1 < r)
    (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d)) {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ᶠ n in atTop, HasLaw (fun ω ↦ Y n ω - (X n).toEuclideanLin (β₀ n))
      (multivariateGaussian 0 ((r * σ₀ ^ 2) • 1)) P) :
    TendstoInMeasure P (fun n ω ↦ ppcPValueKnown σ₀ η (X n) (Y n ω)) atTop (fun _ ↦ 0) := by
  obtain ⟨_, hn₀⟩ := hY.exists
  let _ : IsProbabilityMeasure P := hn₀.isProbabilityMeasure
  exact tendstoInMeasure_ppcPValueKnown_zero_of_tendstoInMeasure hσ₀ hη hX hr
    (tendstoInMeasure_rss_div_of_multivariateGaussian hX hσ₀ (zero_lt_one.trans hr).le β₀ hY)

/-- Over-dispersed Gaussian DGP selector: for
$Y_n - X_n \beta_{0, n} \sim N(0, r \sigma_0^2 I_n)$ with $1 < r$, the selector returns `⊤` with
probability tending to $1$. -/
theorem tendsto_probReal_ppcSelector_eq_top_of_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) (hr : 1 < r)
    (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d)) {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ᶠ n in atTop, HasLaw (fun ω ↦ Y n ω - (X n).toEuclideanLin (β₀ n))
      (multivariateGaussian 0 ((r * σ₀ ^ 2) • 1)) P)
    {G : Finset ℝ} (hG : ∀ η ∈ G, 0 < η) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ P.real {ω | ppcSelector G (ppcPValueKnown σ₀ · (X n) (Y n ω)) α = ⊤})
      atTop (𝓝 1) := by
  obtain ⟨_, hn₀⟩ := hY.exists
  let _ : IsProbabilityMeasure P := hn₀.isProbabilityMeasure
  exact tendsto_probReal_ppcSelector_eq_top_of_tendstoInMeasure hσ₀ hX hr
    (tendstoInMeasure_rss_div_of_multivariateGaussian hX hσ₀ (zero_lt_one.trans hr).le β₀ hY)
    hG hα

/-- Under-dispersed Gaussian DGP: for $Y_n - X_n \beta_{0, n} \sim N(0, r \sigma_0^2 I_n)$
with $0 \le r < 1$, $p_n(\eta) \to 1$ in probability for every $\eta > 0$. -/
theorem tendstoInMeasure_ppcPValueKnown_one_of_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    {σ₀ η r : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 < η) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d)) {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ᶠ n in atTop, HasLaw (fun ω ↦ Y n ω - (X n).toEuclideanLin (β₀ n))
      (multivariateGaussian 0 ((r * σ₀ ^ 2) • 1)) P) :
    TendstoInMeasure P (fun n ω ↦ ppcPValueKnown σ₀ η (X n) (Y n ω)) atTop (fun _ ↦ 1) := by
  obtain ⟨_, hn₀⟩ := hY.exists
  let _ : IsProbabilityMeasure P := hn₀.isProbabilityMeasure
  exact tendstoInMeasure_ppcPValueKnown_one_of_tendstoInMeasure hσ₀ hη hX hr1
    (tendstoInMeasure_rss_div_of_multivariateGaussian hX hσ₀ hr0 β₀ hY)

/-- Under-dispersed Gaussian DGP selector: for
$Y_n - X_n \beta_{0, n} \sim N(0, r \sigma_0^2 I_n)$ with $0 \le r < 1$, the selector collapses to
the grid floor `↑(G.min' hne)` with probability tending to $1$. -/
theorem tendsto_probReal_ppcSelector_eq_min'_of_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d)) {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ᶠ n in atTop, HasLaw (fun ω ↦ Y n ω - (X n).toEuclideanLin (β₀ n))
      (multivariateGaussian 0 ((r * σ₀ ^ 2) • 1)) P)
    {G : Finset ℝ} (hne : G.Nonempty) (hG : ∀ η ∈ G, 0 < η) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto
      (fun n ↦ P.real {ω | ppcSelector G (ppcPValueKnown σ₀ · (X n) (Y n ω)) α = ↑(G.min' hne)})
      atTop (𝓝 1) := by
  obtain ⟨_, hn₀⟩ := hY.exists
  let _ : IsProbabilityMeasure P := hn₀.isProbabilityMeasure
  exact tendsto_probReal_ppcSelector_eq_min'_of_tendstoInMeasure hσ₀ hX hr1
    (tendstoInMeasure_rss_div_of_multivariateGaussian hX hσ₀ hr0 β₀ hY) hne hG hα

/-- Over-dispersed additive standard-Gaussian model: for
$Y_n = X_n \beta_{0, n} + \sigma_{\mathrm{dgp}} U_n$ with $\sigma_{\mathrm{dgp}}^2 = r \sigma_0^2$
and $1 < r$, $p_n(\eta) \to 0$ in probability for every $\eta > 0$. -/
theorem tendstoInMeasure_ppcPValueKnown_zero_of_add_smul_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    {σ₀ σdgp η r : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 < η) (hr : 1 < r) (hσ : σdgp ^ 2 = r * σ₀ ^ 2)
    (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d)) {U : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hU : ∀ᶠ n in atTop, HasLaw (U n) (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    TendstoInMeasure P
      (fun n ω ↦ ppcPValueKnown σ₀ η (X n) ((X n).toEuclideanLin (β₀ n) + σdgp • U n ω))
      atTop (fun _ ↦ 0) :=
  tendstoInMeasure_ppcPValueKnown_zero_of_multivariateGaussian hX hσ₀ hη hr β₀
    (hU.mono fun n hUn ↦
      hasLaw_sub_multivariateGaussian_of_add_smul_stdGaussian (X n) (β₀ n) hσ hUn)

/-- Over-dispersed additive standard-Gaussian selector: when $1 < r$, the selector returns `⊤`
with probability tending to $1$. -/
theorem tendsto_probReal_ppcSelector_eq_top_of_add_smul_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    {σ₀ σdgp r : ℝ} (hσ₀ : 0 < σ₀) (hr : 1 < r) (hσ : σdgp ^ 2 = r * σ₀ ^ 2)
    (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d)) {U : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hU : ∀ᶠ n in atTop, HasLaw (U n) (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    {G : Finset ℝ} (hG : ∀ η ∈ G, 0 < η) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ P.real {ω |
      ppcSelector G (ppcPValueKnown σ₀ · (X n) ((X n).toEuclideanLin (β₀ n) + σdgp • U n ω)) α =
        ⊤}) atTop (𝓝 1) :=
  tendsto_probReal_ppcSelector_eq_top_of_multivariateGaussian hX hσ₀ hr β₀
    (hU.mono fun n hUn ↦
      hasLaw_sub_multivariateGaussian_of_add_smul_stdGaussian (X n) (β₀ n) hσ hUn)
    hG hα

/-- Under-dispersed additive standard-Gaussian model: for
$Y_n = X_n \beta_{0, n} + \sigma_{\mathrm{dgp}} U_n$ with $\sigma_{\mathrm{dgp}}^2 = r \sigma_0^2$
and $0 \le r < 1$, $p_n(\eta) \to 1$ in probability for every $\eta > 0$. -/
theorem tendstoInMeasure_ppcPValueKnown_one_of_add_smul_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    {σ₀ σdgp η r : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 < η) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hσ : σdgp ^ 2 = r * σ₀ ^ 2) (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d))
    {U : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hU : ∀ᶠ n in atTop, HasLaw (U n) (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    TendstoInMeasure P
      (fun n ω ↦ ppcPValueKnown σ₀ η (X n) ((X n).toEuclideanLin (β₀ n) + σdgp • U n ω))
      atTop (fun _ ↦ 1) :=
  tendstoInMeasure_ppcPValueKnown_one_of_multivariateGaussian hX hσ₀ hη hr0 hr1 β₀
    (hU.mono fun n hUn ↦
      hasLaw_sub_multivariateGaussian_of_add_smul_stdGaussian (X n) (β₀ n) hσ hUn)

/-- Under-dispersed additive standard-Gaussian selector: when $0 \le r < 1$, the selector
collapses to the grid floor `↑(G.min' hne)` with probability tending to $1$. -/
theorem tendsto_probReal_ppcSelector_eq_min'_of_add_smul_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    {σ₀ σdgp r : ℝ} (hσ₀ : 0 < σ₀) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hσ : σdgp ^ 2 = r * σ₀ ^ 2) (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d))
    {U : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hU : ∀ᶠ n in atTop, HasLaw (U n) (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    {G : Finset ℝ} (hne : G.Nonempty) (hG : ∀ η ∈ G, 0 < η) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ P.real {ω |
      ppcSelector G (ppcPValueKnown σ₀ · (X n) ((X n).toEuclideanLin (β₀ n) + σdgp • U n ω)) α =
        ↑(G.min' hne)}) atTop (𝓝 1) :=
  tendsto_probReal_ppcSelector_eq_min'_of_multivariateGaussian hX hσ₀ hr0 hr1 β₀
    (hU.mono fun n hUn ↦
      hasLaw_sub_multivariateGaussian_of_add_smul_stdGaussian (X n) (β₀ n) hσ hUn)
    hne hG hα

/-! #### Instantiation to the General Finite-Variance I.I.D. Error Model -/

/-- Over-dispersed general finite-variance i.i.d. model: under pairwise-independent
mean-zero errors with variance $r \sigma_0^2$ and $1 < r$, $p_n(\eta) \to 0$ in probability for
every $\eta > 0$. -/
theorem tendstoInMeasure_ppcPValueKnown_zero_of_pairwise_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hIndep : Pairwise fun i j ↦ IndepFun (ε i) (ε j) P)
    (hIdent : ∀ i, IdentDistrib (ε i) (ε 0) P P) (hLp : MemLp (ε 0) 2 P)
    (hMean : ∫ ω, ε 0 ω ∂P = 0) {σ₀ η r : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 < η) (hr : 1 < r)
    (hVar : variance (ε 0) P = r * σ₀ ^ 2) {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d)) {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ n ω, Y n ω = (X n).toEuclideanLin (β₀ n) + WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω) :
    TendstoInMeasure P (fun n ω ↦ ppcPValueKnown σ₀ η (X n) (Y n ω)) atTop (fun _ ↦ 0) :=
  tendstoInMeasure_ppcPValueKnown_zero_of_tendstoInMeasure hσ₀ hη hX hr
    (tendstoInMeasure_rss_div_of_pairwise_iid hIndep hIdent hLp hMean hσ₀ hVar hX β₀ hY)

/-- Over-dispersed general finite-variance i.i.d. selector: when $1 < r$, `ppcSelector`
rejects every point of a positive grid $G$ with probability tending to $1$. -/
theorem tendsto_probReal_ppcSelector_eq_top_of_pairwise_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hIndep : Pairwise fun i j ↦ IndepFun (ε i) (ε j) P)
    (hIdent : ∀ i, IdentDistrib (ε i) (ε 0) P P) (hLp : MemLp (ε 0) 2 P)
    (hMean : ∫ ω, ε 0 ω ∂P = 0) {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) (hr : 1 < r)
    (hVar : variance (ε 0) P = r * σ₀ ^ 2) {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d)) {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ n ω, Y n ω = (X n).toEuclideanLin (β₀ n) + WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω)
    {G : Finset ℝ} (hG : ∀ η ∈ G, 0 < η) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto (fun n ↦ P.real {ω | ppcSelector G (ppcPValueKnown σ₀ · (X n) (Y n ω)) α = ⊤})
      atTop (𝓝 1) :=
  tendsto_probReal_ppcSelector_eq_top_of_tendstoInMeasure hσ₀ hX hr
    (tendstoInMeasure_rss_div_of_pairwise_iid hIndep hIdent hLp hMean hσ₀ hVar hX β₀ hY) hG hα

/-- Under-dispersed general finite-variance i.i.d. model: under pairwise-independent
mean-zero errors with variance $r \sigma_0^2$ and $r < 1$, $p_n(\eta) \to 1$ in probability for
every $\eta > 0$. -/
theorem tendstoInMeasure_ppcPValueKnown_one_of_pairwise_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hIndep : Pairwise fun i j ↦ IndepFun (ε i) (ε j) P)
    (hIdent : ∀ i, IdentDistrib (ε i) (ε 0) P P) (hLp : MemLp (ε 0) 2 P)
    (hMean : ∫ ω, ε 0 ω ∂P = 0) {σ₀ η r : ℝ} (hσ₀ : 0 < σ₀) (hη : 0 < η) (hr : r < 1)
    (hVar : variance (ε 0) P = r * σ₀ ^ 2) {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d)) {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ n ω, Y n ω = (X n).toEuclideanLin (β₀ n) + WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω) :
    TendstoInMeasure P (fun n ω ↦ ppcPValueKnown σ₀ η (X n) (Y n ω)) atTop (fun _ ↦ 1) :=
  tendstoInMeasure_ppcPValueKnown_one_of_tendstoInMeasure hσ₀ hη hX hr
    (tendstoInMeasure_rss_div_of_pairwise_iid hIndep hIdent hLp hMean hσ₀ hVar hX β₀ hY)

/-- Under-dispersed general finite-variance i.i.d. selector: when $r < 1$, `ppcSelector`
collapses to the grid floor `↑(G.min' hne)` on any nonempty positive grid $G$ with probability
tending to $1$. -/
theorem tendsto_probReal_ppcSelector_eq_min'_of_pairwise_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hIndep : Pairwise fun i j ↦ IndepFun (ε i) (ε j) P)
    (hIdent : ∀ i, IdentDistrib (ε i) (ε 0) P P) (hLp : MemLp (ε 0) 2 P)
    (hMean : ∫ ω, ε 0 ω ∂P = 0) {σ₀ r : ℝ} (hσ₀ : 0 < σ₀) (hr : r < 1)
    (hVar : variance (ε 0) P = r * σ₀ ^ 2) {d : ℕ}
    {X : (n : ℕ) → Matrix (Fin n) (Fin d) ℝ}
    (hX : ∀ᶠ n in atTop, Function.Injective (X n).mulVec)
    (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin d)) {Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ n ω, Y n ω = (X n).toEuclideanLin (β₀ n) + WithLp.toLp 2 fun i : Fin n ↦ ε i.1 ω)
    {G : Finset ℝ} (hne : G.Nonempty) (hG : ∀ η ∈ G, 0 < η) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto
      (fun n ↦ P.real {ω | ppcSelector G (ppcPValueKnown σ₀ · (X n) (Y n ω)) α = ↑(G.min' hne)})
      atTop (𝓝 1) :=
  tendsto_probReal_ppcSelector_eq_min'_of_tendstoInMeasure hσ₀ hX hr
    (tendstoInMeasure_rss_div_of_pairwise_iid hIndep hIdent hLp hMean hσ₀ hVar hX β₀ hY)
    hne hG hα

end NonIdentifiability

end Papers.arxiv_2606_07169

end
