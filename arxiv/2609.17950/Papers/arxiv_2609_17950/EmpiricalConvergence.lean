module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen, Emily J. King, Hungjui Yu,
   "Taylor Diagram and Wasserstein Distance for Model Evaluation", arXiv:2609.17950 (v1),
   https://arxiv.org/abs/2609.17950v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17950.EmpiricalSorting
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Wasserstein Stability and Almost-Sure Convergence of Empirical Quantile Correlation

This module formalizes Theorem 3.4 from Section 3 of Dongwei Chen,
Emily J. King, and Hungjui Yu, *Taylor Diagram and Wasserstein Distance for Model Evaluation*
(`arXiv:2609.17950v1`), together with concrete intended-domain non-vacuity witnesses instantiating
all main theorems of the paper.

## Main declarations

- `Papers.arxiv_2609_17950.norm_norm_div_norm_smul_sub_le`,
  `Papers.arxiv_2609_17950.norm_inv_norm_smul_sub_inv_norm_smul_le`: the normed-space
  unit-normalization Lipschitz bound
  $\left\|\frac{a}{\|a\|} - \frac{b}{\|b\|}\right\| \le \frac{2\|a - b\|}{\|b\|}$ for nonzero
  vectors $a, b$ (proof of Theorem 3.4, lines 453--462).
- `Papers.arxiv_2609_17950.wassersteinDist2_centeredMeasure_le`,
  `Papers.arxiv_2609_17950.norm_toLp_centeredQuantile_sub_le_wassersteinDist2`,
  `Papers.arxiv_2609_17950.abs_measureMean_sub_le_wassersteinDist2`,
  `Papers.arxiv_2609_17950.abs_measureStdDev_sub_le_wassersteinDist2`: orthogonal-projection
  contraction $\|\widetilde{F}^{-1} - \widetilde{G}^{-1}\|_{L^2(0, 1)} =
  W_2(\widetilde{\mu}, \widetilde{\nu}) \le W_2(\mu, \nu)$ and $1$-Lipschitz stability of the mean
  and standard deviation under $W_2$ (proof of Theorem 3.4, lines 464--468).
- `Papers.arxiv_2609_17950.norm_inv_measureStdDev_smul_toLp_centeredQuantile_sub_le`:
  $\left\|\frac{\widetilde{F}_1^{-1}}{\sigma_{\mu_1}} -
  \frac{\widetilde{F}^{-1}}{\sigma_\mu}\right\|_{L^2(0, 1)} \le
  \frac{2 W_2(\mu_1, \mu)}{\sigma_\mu}$ (proof of Theorem 3.4, line 471).
- `Papers.arxiv_2609_17950.abs_quantileCorr_sub_quantileCorr_le`,
  `Papers.arxiv_2609_17950.abs_quantileCorr_sub_quantileCorr_le_wassersteinSpace`: general
  deterministic Wasserstein stability bound
  $|\rho_q(\mu_1, \nu_1) - \rho_q(\mu, \nu)| \le
  \frac{2 W_2(\mu_1, \mu)}{\sigma_\mu} + \frac{2 W_2(\nu_1, \nu)}{\sigma_\nu}$
  (proof of Theorem 3.4, lines 474--482), also stated on `TauCeti.WassersteinSpace 2 ℝ`.
- `Papers.arxiv_2609_17950.empiricalQuantileCorr`,
  `Papers.arxiv_2609_17950.empiricalQuantileCorr_eq_quantileCorr_sampleEmpiricalMeasure`:
  empirical quantile correlation $\hat{\rho}_{q, N}(X, Y) := \rho(X_\circ, Y_\circ) =
  \rho_q(\mu_N, \nu_N)$ (Theorem 3.4, line 442).
- `Papers.arxiv_2609_17950.abs_empiricalQuantileCorr_sub_quantileCorr_le`,
  `Papers.arxiv_2609_17950.abs_empiricalQuantileCorr_sub_quantileCorr_le_wassersteinSpace`,
  `Papers.arxiv_2609_17950.ae_abs_empiricalQuantileCorr_sub_quantileCorr_le`,
  `Papers.arxiv_2609_17950.tendsto_wassersteinDist2_sampleEmpiricalMeasure_ae`,
  `Papers.arxiv_2609_17950.eventually_sampleEmpiricalMeasure_stdDev_mul_pos_ae`,
  `Papers.arxiv_2609_17950.tendsto_empiricalQuantileCorr_ae`,
  `theorem_3_4_empiricalQuantileCorr_bound_and_tendsto_ae`: Theorem 3.4, establishing the
  finite-sample $W_2$ error bound and almost-sure
  convergence $\hat{\rho}_{q, N} \to \rho_q(\mu, \nu)$ as $N \to \infty$ for i.i.d. samples from
  $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$ with $\sigma_\mu, \sigma_\nu > 0$.
- `Papers.arxiv_2609_17950.proposition_3_2_and_corollary_3_3_nonvacuity_witness`,
  `Papers.arxiv_2609_17950.unequal_sample_size_wasserstein_taylor_witness`,
  `Papers.arxiv_2609_17950.theorem_3_4_iid_nonvacuity_witness`,
  `Papers.arxiv_2609_17950.theorem_3_4_atomless_fixed_N_nonvacuity_witness`: concrete discrete
  and atomless intended-domain non-vacuity witnesses instantiating Lemma 3.1, Proposition 3.2,
  Corollary 3.3, Theorem 3.4, and Section 4.3.

## Source correspondence

From `Wasserstein.tex` (`arXiv:2609.17950v1`):

- `\label{thm:samplestat}` (Theorem 3.4, lines 433--485):
  `norm_norm_div_norm_smul_sub_le`, `norm_inv_norm_smul_sub_inv_norm_smul_le`,
  `wassersteinDist2_centeredMeasure_le`, `norm_toLp_centeredQuantile_sub_le_wassersteinDist2`,
  `norm_inv_measureStdDev_smul_toLp_centeredQuantile_sub_le`,
  `abs_quantileCorr_sub_quantileCorr_le`, `abs_quantileCorr_sub_quantileCorr_le_wassersteinSpace`,
  `empiricalQuantileCorr`, `empiricalQuantileCorr_eq_quantileCorr_sampleEmpiricalMeasure`,
  `abs_empiricalQuantileCorr_sub_quantileCorr_le`,
  `abs_empiricalQuantileCorr_sub_quantileCorr_le_of_sampleStdDev_pos`,
  `abs_empiricalQuantileCorr_sub_quantileCorr_le_wassersteinSpace`,
  `ae_abs_empiricalQuantileCorr_sub_quantileCorr_le`,
  `tendsto_wassersteinDist2_sampleEmpiricalMeasure_ae`,
  `eventually_sampleEmpiricalMeasure_stdDev_mul_pos_ae`,
  `tendsto_empiricalQuantileCorr_ae`, `theorem_3_4_empiricalQuantileCorr_bound_and_tendsto_ae`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_17950

noncomputable section

/-! ### 1. Unit-Normalization Bound and Deterministic Wasserstein Stability -/

section DeterministicStability

/-- Intermediate normed-space estimate in the proof of Theorem 3.4 (`\label{thm:samplestat}`,
lines 459--462): for any vectors $a, b$ in a real normed space with $a \ne 0$,
$\left\|\frac{\|b\|}{\|a\|} a - b\right\| \le 2 \|a - b\|$. -/
theorem norm_norm_div_norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} (ha : a ≠ 0) :
    ‖(‖b‖ / ‖a‖) • a - b‖ ≤ 2 * ‖a - b‖ := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hsplit : (‖b‖ / ‖a‖) • a - b = (‖b‖ / ‖a‖ - 1) • a + (a - b) := by
    rw [sub_smul, one_smul, sub_add_sub_cancel]
  have hnorm_smul : ‖(‖b‖ / ‖a‖ - 1) • a‖ = |‖b‖ - ‖a‖| := by
    calc
      ‖(‖b‖ / ‖a‖ - 1) • a‖
        = |‖b‖ / ‖a‖ - 1| * ‖a‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = |‖b‖ / ‖a‖ - 1| * |‖a‖| := by rw [abs_of_pos ha_pos]
      _ = |(‖b‖ / ‖a‖ - 1) * ‖a‖| := (abs_mul _ _).symm
      _ = |‖b‖ - ‖a‖| := by rw [sub_mul, div_mul_cancel₀ _ ha_pos.ne', one_mul]
  calc
    ‖(‖b‖ / ‖a‖) • a - b‖
      = ‖(‖b‖ / ‖a‖ - 1) • a + (a - b)‖ := by rw [hsplit]
    _ ≤ ‖(‖b‖ / ‖a‖ - 1) • a‖ + ‖a - b‖ := norm_add_le _ _
    _ = |‖b‖ - ‖a‖| + ‖a - b‖ := by rw [hnorm_smul]
    _ = |‖a‖ - ‖b‖| + ‖a - b‖ := by rw [abs_sub_comm]
    _ ≤ ‖a - b‖ + ‖a - b‖ := add_le_add_left (abs_norm_sub_norm_le a b) _
    _ = 2 * ‖a - b‖ := by ring

/-- **Unit-normalization Lipschitz bound** in the proof of Theorem 3.4 (`\label{thm:samplestat}`,
lines 453--462): for any nonzero vectors $a, b$ in a real normed space,
$\left\|\frac{a}{\|a\|} - \frac{b}{\|b\|}\right\| \le \frac{2\|a - b\|}{\|b\|}$. -/
theorem norm_inv_norm_smul_sub_inv_norm_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖(‖a‖)⁻¹ • a - (‖b‖)⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hfactor : (‖a‖)⁻¹ • a - (‖b‖)⁻¹ • b = (‖b‖)⁻¹ • ((‖b‖ / ‖a‖) • a - b) := by
    rw [smul_sub, smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ hb_pos.ne']
  rw [hfactor, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hb_pos, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_norm_div_norm_smul_sub_le ha) hb_pos.le

/-- **Centering contraction in $2$-Wasserstein distance** (proof of Theorem 3.4, lines 464--468):
for any $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$,
$W_2(\widetilde{\mu}, \widetilde{\nu}) \le W_2(\mu, \nu)$. -/
theorem wassersteinDist2_centeredMeasure_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν) ≤ wassersteinDist2 μ ν := by
  have hsq :
      wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν) ^ 2 ≤
        wassersteinDist2 μ ν ^ 2 := by
    rw [wassersteinDist2_sq_eq_location_add_centered hμ hν]
    linarith [sq_nonneg (measureMean μ - measureMean ν)]
  exact le_of_sq_le_sq hsq (wassersteinDist2_nonneg μ ν)

/-- **Orthogonal-projection contraction of centered quantile functions in $L^2(0, 1)$** (proof of
Theorem 3.4, line 467): for any $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$,
$\|\widetilde{F}^{-1} - \widetilde{G}^{-1}\|_{L^2(0, 1)} \le W_2(\mu, \nu)$. -/
theorem norm_toLp_centeredQuantile_sub_le_wassersteinDist2 {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    ‖(memLp_centeredQuantile_of_hasFiniteMoment_two hμ).toLp (centeredQuantile μ) -
      (memLp_centeredQuantile_of_hasFiniteMoment_two hν).toLp (centeredQuantile ν)‖ ≤
      wassersteinDist2 μ ν := by
  rw [← wassersteinDist2_centeredMeasure_eq_norm_toLp_centeredQuantile_sub hμ hν]
  exact wassersteinDist2_centeredMeasure_le hμ hν

/-- **$1$-Lipschitz continuity of the mean under $W_2$**:
for $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$, $|m_\mu - m_\nu| \le W_2(\mu, \nu)$. -/
theorem abs_measureMean_sub_le_wassersteinDist2 {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    |measureMean μ - measureMean ν| ≤ wassersteinDist2 μ ν := by
  have hsq : (measureMean μ - measureMean ν) ^ 2 ≤ wassersteinDist2 μ ν ^ 2 := by
    rw [wassersteinDist2_sq_eq_location_add_centered hμ hν]
    linarith [sq_nonneg (wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν))]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (wassersteinDist2_nonneg μ ν))

/-- **$1$-Lipschitz continuity of the standard deviation under centered $W_2$**:
for $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$,
$|\sigma_\mu - \sigma_\nu| \le W_2(\widetilde{\mu}, \widetilde{\nu})$. -/
theorem abs_measureStdDev_sub_le_wassersteinDist2_centeredMeasure {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    |measureStdDev μ - measureStdDev ν| ≤
      wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν) := by
  have hcorr_le : quantileCorr μ ν ≤ 1 := (abs_le.mp (abs_quantileCorr_le_one hμ hν)).2
  have hterm : 0 ≤ 2 * measureStdDev μ * measureStdDev ν * (1 - quantileCorr μ ν) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (measureStdDev_nonneg μ)) (measureStdDev_nonneg ν))
      (sub_nonneg.mpr hcorr_le)
  have hsq :
      (measureStdDev μ - measureStdDev ν) ^ 2 ≤
        wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν) ^ 2 := by
    rw [wasserstein_taylor_law_of_cosines hμ hν]
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq
    (wassersteinDist2_nonneg (centeredMeasure μ) (centeredMeasure ν)))

/-- **$1$-Lipschitz continuity of the standard deviation under $W_2$**:
for $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$, $|\sigma_\mu - \sigma_\nu| \le W_2(\mu, \nu)$. -/
theorem abs_measureStdDev_sub_le_wassersteinDist2 {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    |measureStdDev μ - measureStdDev ν| ≤ wassersteinDist2 μ ν :=
  (abs_measureStdDev_sub_le_wassersteinDist2_centeredMeasure hμ hν).trans
    (wassersteinDist2_centeredMeasure_le hμ hν)

/-- **Normalized centered quantile $L^2(0, 1)$ distance bound** (proof of Theorem 3.4, line 471):
for $\mu_1, \mu \in \mathcal{P}_2(\mathbb{R})$ with $\sigma_{\mu_1} > 0$ and $\sigma_\mu > 0$,
$\left\|\frac{\widetilde{F}_1^{-1}}{\sigma_{\mu_1}} -
\frac{\widetilde{F}^{-1}}{\sigma_\mu}\right\|_{L^2(0, 1)} \le
\frac{2 W_2(\mu_1, \mu)}{\sigma_\mu}$. -/
theorem norm_inv_measureStdDev_smul_toLp_centeredQuantile_sub_le {μ₁ μ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ]
    (hμ₁ : TauCeti.HasFiniteMoment 2 μ₁) (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hσ₁ : 0 < measureStdDev μ₁) (hσ : 0 < measureStdDev μ) :
    ‖(measureStdDev μ₁)⁻¹ •
        (memLp_centeredQuantile_of_hasFiniteMoment_two hμ₁).toLp (centeredQuantile μ₁) -
      (measureStdDev μ)⁻¹ •
        (memLp_centeredQuantile_of_hasFiniteMoment_two hμ).toLp (centeredQuantile μ)‖ ≤
      2 * wassersteinDist2 μ₁ μ / measureStdDev μ := by
  set q₁ := (memLp_centeredQuantile_of_hasFiniteMoment_two hμ₁).toLp (centeredQuantile μ₁)
  set q := (memLp_centeredQuantile_of_hasFiniteMoment_two hμ).toLp (centeredQuantile μ)
  have hnorm₁ : ‖q₁‖ = measureStdDev μ₁ := norm_toLp_centeredQuantile hμ₁
  have hnorm : ‖q‖ = measureStdDev μ := norm_toLp_centeredQuantile hμ
  have hq₁ : q₁ ≠ 0 := norm_pos_iff.mp (hnorm₁.symm ▸ hσ₁)
  have hq : q ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hσ)
  calc
    ‖(measureStdDev μ₁)⁻¹ • q₁ - (measureStdDev μ)⁻¹ • q‖
      = ‖(‖q₁‖)⁻¹ • q₁ - (‖q‖)⁻¹ • q‖ := by rw [hnorm₁, hnorm]
    _ ≤ 2 * ‖q₁ - q‖ / ‖q‖ := norm_inv_norm_smul_sub_inv_norm_smul_le hq₁ hq
    _ = 2 * ‖q₁ - q‖ / measureStdDev μ := by rw [hnorm]
    _ ≤ 2 * wassersteinDist2 μ₁ μ / measureStdDev μ := by
      refine div_le_div_of_nonneg_right ?_ hσ.le
      exact mul_le_mul_of_nonneg_left
        (norm_toLp_centeredQuantile_sub_le_wassersteinDist2 hμ₁ hμ) zero_le_two

/-- **Deterministic Wasserstein stability bound for quantile correlation** (Theorem 3.4, lines
445 and 474--482): for any probability measures
$\mu_1, \nu_1, \mu, \nu \in \mathcal{P}_2(\mathbb{R})$ with $\sigma_{\mu_1} \sigma_{\nu_1} > 0$,
$\sigma_\mu > 0$, and $\sigma_\nu > 0$,
$|\rho_q(\mu_1, \nu_1) - \rho_q(\mu, \nu)| \le
\frac{2 W_2(\mu_1, \mu)}{\sigma_\mu} + \frac{2 W_2(\nu_1, \nu)}{\sigma_\nu}$. -/
theorem abs_quantileCorr_sub_quantileCorr_le {μ₁ ν₁ μ ν : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ₁ : TauCeti.HasFiniteMoment 2 μ₁) (hν₁ : TauCeti.HasFiniteMoment 2 ν₁)
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hσ₁ : 0 < measureStdDev μ₁ * measureStdDev ν₁)
    (hσμ : 0 < measureStdDev μ) (hσν : 0 < measureStdDev ν) :
    |quantileCorr μ₁ ν₁ - quantileCorr μ ν| ≤
      2 * wassersteinDist2 μ₁ μ / measureStdDev μ +
        2 * wassersteinDist2 ν₁ ν / measureStdDev ν := by
  have hσμ₁ : 0 < measureStdDev μ₁ := by
    by_contra hle
    have h0 : measureStdDev μ₁ = 0 := le_antisymm (not_lt.mp hle) (measureStdDev_nonneg μ₁)
    rw [h0, zero_mul] at hσ₁
    exact lt_irrefl 0 hσ₁
  have hσν₁ : 0 < measureStdDev ν₁ := by
    by_contra hle
    have h0 : measureStdDev ν₁ = 0 := le_antisymm (not_lt.mp hle) (measureStdDev_nonneg ν₁)
    rw [h0, mul_zero] at hσ₁
    exact lt_irrefl 0 hσ₁
  set qμ₁ := (memLp_centeredQuantile_of_hasFiniteMoment_two hμ₁).toLp (centeredQuantile μ₁)
  set qν₁ := (memLp_centeredQuantile_of_hasFiniteMoment_two hν₁).toLp (centeredQuantile ν₁)
  set qμ := (memLp_centeredQuantile_of_hasFiniteMoment_two hμ).toLp (centeredQuantile μ)
  set qν := (memLp_centeredQuantile_of_hasFiniteMoment_two hν).toLp (centeredQuantile ν)
  set u₁ := (measureStdDev μ₁)⁻¹ • qμ₁
  set v₁ := (measureStdDev ν₁)⁻¹ • qν₁
  set u := (measureStdDev μ)⁻¹ • qμ
  set v := (measureStdDev ν)⁻¹ • qν
  have hcorr₁ : quantileCorr μ₁ ν₁ = ⟪u₁, v₁⟫ := by
    dsimp [u₁, v₁]
    rw [real_inner_smul_left, real_inner_smul_right, quantileCorr_def,
      quantileCovariance_eq_inner_toLp hμ₁ hν₁]
    ring
  have hcorr : quantileCorr μ ν = ⟪u, v⟫ := by
    dsimp [u, v]
    rw [real_inner_smul_left, real_inner_smul_right, quantileCorr_def,
      quantileCovariance_eq_inner_toLp hμ hν]
    ring
  have hnorm_u₁ : ‖u₁‖ = 1 := by
    dsimp [u₁]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσμ₁,
      norm_toLp_centeredQuantile hμ₁, inv_mul_cancel₀ hσμ₁.ne']
  have hnorm_v : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσν,
      norm_toLp_centeredQuantile hν, inv_mul_cancel₀ hσν.ne']
  have hdecomp : ⟪u₁, v₁⟫ - ⟪u, v⟫ = ⟪u₁, v₁ - v⟫ + ⟪u₁ - u, v⟫ := by
    rw [inner_sub_right, inner_sub_left]
    ring
  calc
    |quantileCorr μ₁ ν₁ - quantileCorr μ ν|
      = |⟪u₁, v₁⟫ - ⟪u, v⟫| := by rw [hcorr₁, hcorr]
    _ = |⟪u₁, v₁ - v⟫ + ⟪u₁ - u, v⟫| := by rw [hdecomp]
    _ ≤ |⟪u₁, v₁ - v⟫| + |⟪u₁ - u, v⟫| := abs_add_le _ _
    _ ≤ ‖u₁‖ * ‖v₁ - v‖ + ‖u₁ - u‖ * ‖v‖ :=
      add_le_add (abs_real_inner_le_norm u₁ (v₁ - v)) (abs_real_inner_le_norm (u₁ - u) v)
    _ = ‖u₁ - u‖ + ‖v₁ - v‖ := by
      rw [hnorm_u₁, hnorm_v, one_mul, mul_one, add_comm]
    _ ≤ 2 * wassersteinDist2 μ₁ μ / measureStdDev μ +
        2 * wassersteinDist2 ν₁ ν / measureStdDev ν :=
      add_le_add
        (norm_inv_measureStdDev_smul_toLp_centeredQuantile_sub_le hμ₁ hμ hσμ₁ hσμ)
        (norm_inv_measureStdDev_smul_toLp_centeredQuantile_sub_le hν₁ hν hσν₁ hσν)

/-- Canonical `TauCeti.WassersteinSpace 2 ℝ` form of the deterministic stability bound
(Theorem 3.4, line 445): for
$\mu_1, \nu_1, \mu, \nu \in \mathcal{P}_2(\mathbb{R})$ with $\sigma_{\mu_1} \sigma_{\nu_1} > 0$,
$\sigma_\mu > 0$, and $\sigma_\nu > 0$,
$|\rho_q(\mu_1, \nu_1) - \rho_q(\mu, \nu)| \le
\frac{2\,d(\mu_1, \mu)}{\sigma_\mu} + \frac{2\,d(\nu_1, \nu)}{\sigma_\nu}$. -/
theorem abs_quantileCorr_sub_quantileCorr_le_wassersteinSpace
    (μ₁ ν₁ μ ν : TauCeti.WassersteinSpace 2 ℝ)
    (hσ₁ : 0 < measureStdDev ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ) *
      measureStdDev ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ))
    (hσμ : 0 < measureStdDev ((μ : ProbabilityMeasure ℝ) : Measure ℝ))
    (hσν : 0 < measureStdDev ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) :
    |quantileCorr ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
        ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ) -
      quantileCorr ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
        ((ν : ProbabilityMeasure ℝ) : Measure ℝ)| ≤
      2 * dist μ₁ μ / measureStdDev ((μ : ProbabilityMeasure ℝ) : Measure ℝ) +
        2 * dist ν₁ ν / measureStdDev ((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
  rw [← wassersteinDist2_eq_dist μ₁ μ, ← wassersteinDist2_eq_dist ν₁ ν]
  exact abs_quantileCorr_sub_quantileCorr_le μ₁.hasFiniteMoment ν₁.hasFiniteMoment
    μ.hasFiniteMoment ν.hasFiniteMoment hσ₁ hσμ hσν

end DeterministicStability

/-! ### 2. Theorem 3.4: Empirical Quantile Correlation Stability and Almost-Sure Convergence -/

section EmpiricalConvergence

/-- The empirical quantile correlation estimator
$\hat{\rho}_{q, N}(X, Y) := \rho(X_\circ, Y_\circ)$ of paired samples
$X, Y : \mathrm{Fin}\,N \to \mathbb{R}$ (Theorem 3.4, line 442). -/
def empiricalQuantileCorr {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  empiricalCorrelation (sortedVec x) (sortedVec y)

/-- Definitional unfolding of `empiricalQuantileCorr`. -/
lemma empiricalQuantileCorr_def {N : ℕ} (x y : Fin N → ℝ) :
    empiricalQuantileCorr x y = empiricalCorrelation (sortedVec x) (sortedVec y) := by
  rfl

/-- Symmetry of `empiricalQuantileCorr`. -/
theorem empiricalQuantileCorr_comm {N : ℕ} (x y : Fin N → ℝ) :
    empiricalQuantileCorr x y = empiricalQuantileCorr y x :=
  empiricalCorrelation_comm (sortedVec x) (sortedVec y)

/-- **Equation in Theorem 3.4 (`\label{thm:samplestat}`, line 442)**:
for $N > 0$, $\hat{\rho}_{q, N}(X, Y) = \rho(X_\circ, Y_\circ) = \rho_q(\mu_X, \nu_Y)$. -/
theorem empiricalQuantileCorr_eq_quantileCorr_sampleEmpiricalMeasure {N : ℕ} [NeZero N]
    (x y : Fin N → ℝ) :
    empiricalQuantileCorr x y =
      quantileCorr (sampleEmpiricalMeasure x) (sampleEmpiricalMeasure y) :=
  (quantileCorr_sampleEmpiricalMeasure x y).symm

/-- Proposition 3.2 bound in terms of `empiricalQuantileCorr`:
$\rho(X, Y) \le \hat{\rho}_{q, N}(X, Y)$. -/
theorem empiricalCorrelation_le_empiricalQuantileCorr {N : ℕ} (x y : Fin N → ℝ) :
    empiricalCorrelation x y ≤ empiricalQuantileCorr x y :=
  empiricalCorrelation_le_empiricalCorrelation_sortedVec x y

/-- **Theorem 3.4 (`\label{thm:samplestat}`, line 445) — finite-sample stability bound**:
for any samples $X, Y : \mathrm{Fin}\,N \to \mathbb{R}$ ($N > 0$) and any distributions
$\mu, \nu \in \mathcal{P}_2(\mathbb{R})$ with $\sigma_\mu, \sigma_\nu > 0$ and
$\sigma_{\mu_X} \sigma_{\nu_Y} > 0$,
$|\hat{\rho}_{q, N}(X, Y) - \rho_q(\mu, \nu)| \le
\frac{2 W_2(\mu_X, \mu)}{\sigma_\mu} + \frac{2 W_2(\nu_Y, \nu)}{\sigma_\nu}$. -/
theorem abs_empiricalQuantileCorr_sub_quantileCorr_le {N : ℕ} [NeZero N]
    (x y : Fin N → ℝ) {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hσN : 0 < measureStdDev (sampleEmpiricalMeasure x) *
      measureStdDev (sampleEmpiricalMeasure y))
    (hσμ : 0 < measureStdDev μ) (hσν : 0 < measureStdDev ν) :
    |empiricalQuantileCorr x y - quantileCorr μ ν| ≤
      2 * wassersteinDist2 (sampleEmpiricalMeasure x) μ / measureStdDev μ +
        2 * wassersteinDist2 (sampleEmpiricalMeasure y) ν / measureStdDev ν := by
  rw [empiricalQuantileCorr_eq_quantileCorr_sampleEmpiricalMeasure]
  exact abs_quantileCorr_sub_quantileCorr_le
    (hasFiniteMoment_two_sampleEmpiricalMeasure x)
    (hasFiniteMoment_two_sampleEmpiricalMeasure y) hμ hν hσN hσμ hσν

/-- Equivalent form of `abs_empiricalQuantileCorr_sub_quantileCorr_le` phrased directly in terms
of the sample standard deviations $\sigma_X \sigma_Y > 0$. -/
theorem abs_empiricalQuantileCorr_sub_quantileCorr_le_of_sampleStdDev_pos {N : ℕ} [NeZero N]
    (x y : Fin N → ℝ) {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hσN : 0 < sampleStdDev x * sampleStdDev y)
    (hσμ : 0 < measureStdDev μ) (hσν : 0 < measureStdDev ν) :
    |empiricalQuantileCorr x y - quantileCorr μ ν| ≤
      2 * wassersteinDist2 (sampleEmpiricalMeasure x) μ / measureStdDev μ +
        2 * wassersteinDist2 (sampleEmpiricalMeasure y) ν / measureStdDev ν := by
  apply abs_empiricalQuantileCorr_sub_quantileCorr_le x y hμ hν _ hσμ hσν
  rwa [measureStdDev_sampleEmpiricalMeasure, measureStdDev_sampleEmpiricalMeasure]

/-- Canonical `TauCeti.WassersteinSpace 2 ℝ` form of the finite-sample stability bound in
Theorem 3.4 (`\label{thm:samplestat}`, line 445), expressed via
`MeasureTheory.empiricalMeasureToWassersteinSpace`. -/
theorem abs_empiricalQuantileCorr_sub_quantileCorr_le_wassersteinSpace {N : ℕ} [NeZero N]
    (x y : Fin N → ℝ) (μ ν : TauCeti.WassersteinSpace 2 ℝ)
    (hσN : 0 < sampleStdDev x * sampleStdDev y)
    (hσμ : 0 < measureStdDev ((μ : ProbabilityMeasure ℝ) : Measure ℝ))
    (hσν : 0 < measureStdDev ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) :
    |empiricalQuantileCorr x y -
      quantileCorr ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
        ((ν : ProbabilityMeasure ℝ) : Measure ℝ)| ≤
      2 * dist (MeasureTheory.empiricalMeasureToWassersteinSpace 2 x) μ /
          measureStdDev ((μ : ProbabilityMeasure ℝ) : Measure ℝ) +
        2 * dist (MeasureTheory.empiricalMeasureToWassersteinSpace 2 y) ν /
          measureStdDev ((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
  rw [← wassersteinDist2_eq_dist (MeasureTheory.empiricalMeasureToWassersteinSpace 2 x) μ,
    ← wassersteinDist2_eq_dist (MeasureTheory.empiricalMeasureToWassersteinSpace 2 y) ν,
    ← sampleEmpiricalMeasure_eq_coe_empiricalMeasureToWassersteinSpace x,
    ← sampleEmpiricalMeasure_eq_coe_empiricalMeasureToWassersteinSpace y]
  exact abs_empiricalQuantileCorr_sub_quantileCorr_le_of_sampleStdDev_pos x y
    μ.hasFiniteMoment ν.hasFiniteMoment hσN hσμ hσν

/-- **Theorem 3.4 (`\label{thm:samplestat}`, lines 439--445) — almost-sure finite-$N$ bound**:
if $\sigma_{\mu_N} \sigma_{\nu_N} > 0$ holds $P$-almost surely at sample size $N > 0$, then
$|\hat{\rho}_{q, N}(X(\omega), Y(\omega)) - \rho_q(\mu, \nu)| \le
\frac{2 W_2(\mu_N(\omega), \mu)}{\sigma_\mu} + \frac{2 W_2(\nu_N(\omega), \nu)}{\sigma_\nu}$
holds $P$-almost surely. -/
theorem ae_abs_empiricalQuantileCorr_sub_quantileCorr_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} [NeZero N] (X Y : Fin N → Ω → ℝ)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hσN : ∀ᵐ ω ∂P, 0 < measureStdDev (sampleEmpiricalMeasure (fun i ↦ X i ω)) *
      measureStdDev (sampleEmpiricalMeasure (fun i ↦ Y i ω)))
    (hσμ : 0 < measureStdDev μ) (hσν : 0 < measureStdDev ν) :
    ∀ᵐ ω ∂P,
      |empiricalQuantileCorr (fun i ↦ X i ω) (fun i ↦ Y i ω) - quantileCorr μ ν| ≤
        2 * wassersteinDist2 (sampleEmpiricalMeasure (fun i ↦ X i ω)) μ / measureStdDev μ +
          2 * wassersteinDist2 (sampleEmpiricalMeasure (fun i ↦ Y i ω)) ν / measureStdDev ν := by
  filter_upwards [hσN] with ω hω
  exact abs_empiricalQuantileCorr_sub_quantileCorr_le
    (fun i ↦ X i ω) (fun i ↦ Y i ω) hμ hν hω hσμ hσν

/-- The underlying measure of `TauCeti.Probability.empiricalMeasure x n` coincides with
`sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ x i)`. -/
theorem empiricalMeasure_coe_eq_sampleEmpiricalMeasure (x : ℕ → ℝ) (n : ℕ) :
    (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) =
      sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ x i) := by
  rw [TauCeti.Probability.empiricalMeasure_toMeasure, sampleEmpiricalMeasure_def,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range
    (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i)) (n + 1)).symm

/-- **Almost-sure $W_2$-convergence of empirical measures** (proof of Theorem 3.4, line 484):
for an i.i.d. sequence $X_0, X_1, \dots$ on $(\Omega, P)$ with common law
$\mu \in \mathcal{P}_2(\mathbb{R})$, $W_2(\mu_N, \mu) \to 0$ almost surely as
$N = n + 1 \to \infty$. -/
theorem tendsto_wassersteinDist2_sampleEmpiricalMeasure_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ wassersteinDist2 (sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ X i ω)) μ)
      atTop (𝓝 0) := by
  let μProb : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  have hμProb : (μProb : Measure ℝ) = μ := rfl
  have hae := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae
    (μ := μProb) (p := 2) two_ne_zero ENNReal.ofNat_ne_top hμ hindep hX
  filter_upwards [hae] with ω hω
  have htoReal : Tendsto ENNReal.toReal (𝓝 (0 : ℝ≥0∞)) (𝓝 0) := by
    simpa using ENNReal.tendsto_toReal ENNReal.zero_ne_top
  have hω' : Tendsto
      (fun n ↦ TauCeti.wassersteinEDist 2
        (sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ X i ω)) μ)
      atTop (𝓝 0) := by
    simpa only [empiricalMeasure_coe_eq_sampleEmpiricalMeasure, hμProb] using hω
  simpa only [wassersteinDist2_def, Function.comp_def] using htoReal.comp hω'

/-- **Almost-sure convergence of empirical standard deviations**:
for an i.i.d. sequence $X_0, X_1, \dots$ with law $\mu \in \mathcal{P}_2(\mathbb{R})$,
$\sigma_{\mu_N} \to \sigma_\mu$ almost surely as $N = n + 1 \to \infty$. -/
theorem tendsto_measureStdDev_sampleEmpiricalMeasure_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ measureStdDev (sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ X i ω)))
      atTop (𝓝 (measureStdDev μ)) := by
  filter_upwards [tendsto_wassersteinDist2_sampleEmpiricalMeasure_ae hμ hindep hX] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hω
  rw [Real.norm_eq_abs]
  exact abs_measureStdDev_sub_le_wassersteinDist2
    (hasFiniteMoment_two_sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ X i ω)) hμ

/-- For i.i.d. sequences $X$ and $Y$ with laws $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$ satisfying
$\sigma_\mu > 0$ and $\sigma_\nu > 0$, almost surely $\sigma_{\mu_N} \sigma_{\nu_N} > 0$ for all
sufficiently large $N = n + 1$ (validating the standing large-$N$ positivity regime in
Theorem 3.4, line 439). -/
theorem eventually_sampleEmpiricalMeasure_stdDev_mul_pos_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P)
    (hY_indep : iIndepFun Y P) (hY_law : ∀ i, HasLaw (Y i) ν P)
    (hσμ : 0 < measureStdDev μ) (hσν : 0 < measureStdDev ν) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      0 < measureStdDev (sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ X i ω)) *
        measureStdDev (sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ Y i ω)) := by
  filter_upwards [tendsto_measureStdDev_sampleEmpiricalMeasure_ae hμ hX_indep hX_law,
    tendsto_measureStdDev_sampleEmpiricalMeasure_ae hν hY_indep hY_law] with ω hωX hωY
  exact (hωX.mul hωY).eventually (lt_mem_nhds (mul_pos hσμ hσν))

/-- **Theorem 3.4 (`\label{thm:samplestat}`, lines 433--451): almost-sure convergence of empirical
quantile correlation**.
Let $X = (X_i)_{i \in \mathbb{N}}$ and $Y = (Y_i)_{i \in \mathbb{N}}$ be i.i.d. sequences on a
probability space $(\Omega, P)$ with laws $\mu, \nu \in \mathcal{P}_2(\mathbb{R})$ satisfying
$\sigma_\mu > 0$ and $\sigma_\nu > 0$. Then the empirical quantile correlation
$\hat{\rho}_{q, n+1}(\omega) = \rho(X_{(0..n)}(\omega), Y_{(0..n)}(\omega)) =
\rho_q(\mu_{n+1}(\omega), \nu_{n+1}(\omega))$ converges almost surely to $\rho_q(\mu, \nu)$ as
$n \to \infty$. -/
theorem tendsto_empiricalQuantileCorr_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P)
    (hY_indep : iIndepFun Y P) (hY_law : ∀ i, HasLaw (Y i) ν P)
    (hσμ : 0 < measureStdDev μ) (hσν : 0 < measureStdDev ν) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ empiricalQuantileCorr
        (fun i : Fin (n + 1) ↦ X i ω) (fun i : Fin (n + 1) ↦ Y i ω))
      atTop (𝓝 (quantileCorr μ ν)) := by
  filter_upwards [tendsto_wassersteinDist2_sampleEmpiricalMeasure_ae hμ hX_indep hX_law,
    tendsto_wassersteinDist2_sampleEmpiricalMeasure_ae hν hY_indep hY_law,
    eventually_sampleEmpiricalMeasure_stdDev_mul_pos_ae hμ hν
      hX_indep hX_law hY_indep hY_law hσμ hσν] with ω hW_X hW_Y hσ_pos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound_tendsto :
      Tendsto
        (fun n ↦
          2 * wassersteinDist2 (sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ X i ω)) μ /
              measureStdDev μ +
            2 * wassersteinDist2 (sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ Y i ω)) ν /
              measureStdDev ν)
        atTop (𝓝 0) := by
    have h1 :
        Tendsto
          (fun n ↦ 2 * wassersteinDist2
            (sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ X i ω)) μ / measureStdDev μ)
          atTop (𝓝 (2 * 0 / measureStdDev μ)) :=
      (hW_X.const_mul 2).div_const (measureStdDev μ)
    have h2 :
        Tendsto
          (fun n ↦ 2 * wassersteinDist2
            (sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ Y i ω)) ν / measureStdDev ν)
          atTop (𝓝 (2 * 0 / measureStdDev ν)) :=
      (hW_Y.const_mul 2).div_const (measureStdDev ν)
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_tendsto
  filter_upwards [hσ_pos] with n hn
  rw [Real.norm_eq_abs]
  exact abs_empiricalQuantileCorr_sub_quantileCorr_le
    (fun i : Fin (n + 1) ↦ X i ω) (fun i : Fin (n + 1) ↦ Y i ω) hμ hν hn hσμ hσν

/-- **Combined Theorem 3.4 (`\label{thm:samplestat}`, lines 433--451)**:
for i.i.d. sequences $X, Y : \mathbb{N} \to \Omega \to \mathbb{R}$ from
$\mu, \nu \in \mathcal{P}_2(\mathbb{R})$ with $\sigma_\mu, \sigma_\nu > 0$, almost surely both:
1. the Wasserstein stability bound
   $|\hat{\rho}_{q, n+1} - \rho_q(\mu, \nu)| \le
   \frac{2 W_2(\mu_{n+1}, \mu)}{\sigma_\mu} + \frac{2 W_2(\nu_{n+1}, \nu)}{\sigma_\nu}$
   holds for all sufficiently large $n$, and
2. $\hat{\rho}_{q, n+1} \to \rho_q(\mu, \nu)$ as $n \to \infty$. -/
theorem theorem_3_4_empiricalQuantileCorr_bound_and_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P)
    (hY_indep : iIndepFun Y P) (hY_law : ∀ i, HasLaw (Y i) ν P)
    (hσμ : 0 < measureStdDev μ) (hσν : 0 < measureStdDev ν) :
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |empiricalQuantileCorr (fun i : Fin (n + 1) ↦ X i ω)
          (fun i : Fin (n + 1) ↦ Y i ω) - quantileCorr μ ν| ≤
        2 * wassersteinDist2
            (sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ X i ω)) μ / measureStdDev μ +
          2 * wassersteinDist2
            (sampleEmpiricalMeasure (fun i : Fin (n + 1) ↦ Y i ω)) ν / measureStdDev ν) ∧
    (∀ᵐ ω ∂P, Tendsto
      (fun n ↦ empiricalQuantileCorr
        (fun i : Fin (n + 1) ↦ X i ω) (fun i : Fin (n + 1) ↦ Y i ω))
      atTop (𝓝 (quantileCorr μ ν))) := by
  refine ⟨?_, tendsto_empiricalQuantileCorr_ae hμ hν hX_indep hX_law hY_indep hY_law hσμ hσν⟩
  filter_upwards [eventually_sampleEmpiricalMeasure_stdDev_mul_pos_ae hμ hν
    hX_indep hX_law hY_indep hY_law hσμ hσν] with ω hω
  filter_upwards [hω] with n hn
  exact abs_empiricalQuantileCorr_sub_quantileCorr_le
    (fun i : Fin (n + 1) ↦ X i ω) (fun i : Fin (n + 1) ↦ Y i ω) hμ hν hn hσμ hσν

end EmpiricalConvergence

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete $3$-point sample $X = (0, 1, 2)$. -/
def sampleX3 : Fin 3 → ℝ := ![0, 1, 2]

/-- Concrete permuted $3$-point sample $Y = (0, 2, 1)$ (non-comonotone with `sampleX3`, having the
same empirical distribution as `sampleX3`). -/
def sampleY3 : Fin 3 → ℝ := ![0, 2, 1]

/-- Concrete comonotone $3$-point sample $Z = (1, 3, 5)$ (strictly increasing affine image of
`sampleX3`). -/
def sampleZ3 : Fin 3 → ℝ := ![1, 3, 5]

/-- Concrete $2$-point sample $W = (0, 2)$ for unequal-sample-size comparison against `sampleX3`. -/
def sampleW2 : Fin 2 → ℝ := ![0, 2]

/-- `sampleX3` is monotone nondecreasing. -/
theorem monotone_sampleX3 : Monotone sampleX3 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [sampleX3]

/-- `sampleZ3` is monotone nondecreasing. -/
theorem monotone_sampleZ3 : Monotone sampleZ3 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [sampleZ3]

/-- `sampleX3` and `sampleZ3` are comonotone (`IsComonotone sampleX3 sampleZ3`). -/
theorem isComonotone_sampleX3_sampleZ3 : IsComonotone sampleX3 sampleZ3 :=
  isComonotone_of_monotone monotone_sampleX3 monotone_sampleZ3

/-- `sampleX3` and `sampleY3` are **not** comonotone: at $i = 1, j = 2$,
$(x_1 - x_2)(y_1 - y_2) = (1 - 2)(2 - 1) = -1 < 0$. -/
theorem not_isComonotone_sampleX3_sampleY3 : ¬IsComonotone sampleX3 sampleY3 := by
  intro h
  rw [isComonotone_iff] at h
  have h12 := h 1 2
  norm_num [sampleX3, sampleY3] at h12

/-- Exact sample mean of `sampleX3`: $\overline{X} = 1$. -/
theorem sampleMean_sampleX3 : sampleMean sampleX3 = 1 := by
  rw [sampleMean_apply, Fintype.card_fin, Fin.sum_univ_three]
  norm_num [sampleX3]

/-- Exact sample mean of `sampleY3`: $\overline{Y} = 1$. -/
theorem sampleMean_sampleY3 : sampleMean sampleY3 = 1 := by
  rw [sampleMean_apply, Fintype.card_fin, Fin.sum_univ_three]
  norm_num [sampleY3]

/-- Exact sample variance of `sampleX3`: $\sigma_X^2 = \frac{2}{3}$. -/
theorem sampleVariance_sampleX3 : sampleVariance sampleX3 = 2 / 3 := by
  rw [sampleVariance_def, sampleCentralMoment_def, sampleMean_sampleX3,
    Fintype.card_fin, Fin.sum_univ_three]
  norm_num [sampleX3]

/-- Exact sample variance of `sampleY3`: $\sigma_Y^2 = \frac{2}{3}$. -/
theorem sampleVariance_sampleY3 : sampleVariance sampleY3 = 2 / 3 := by
  rw [sampleVariance_def, sampleCentralMoment_def, sampleMean_sampleY3,
    Fintype.card_fin, Fin.sum_univ_three]
  norm_num [sampleY3]

/-- Exact sample mean of `sampleW2`: $\overline{W} = 1$. -/
theorem sampleMean_sampleW2 : sampleMean sampleW2 = 1 := by
  rw [sampleMean_apply, Fintype.card_fin, Fin.sum_univ_two]
  norm_num [sampleW2]

/-- Exact sample variance of `sampleW2`: $\sigma_W^2 = 1$. -/
theorem sampleVariance_sampleW2 : sampleVariance sampleW2 = 1 := by
  rw [sampleVariance_def, sampleCentralMoment_def, sampleMean_sampleW2,
    Fintype.card_fin, Fin.sum_univ_two]
  norm_num [sampleW2]

/-- Non-degeneracy of `sampleX3`: $\sigma_X > 0$. -/
theorem sampleStdDev_sampleX3_pos : 0 < sampleStdDev sampleX3 := by
  rw [sampleStdDev_pos_iff_sampleVariance_pos, sampleVariance_sampleX3]
  norm_num

/-- Non-degeneracy of `sampleY3`: $\sigma_Y > 0$. -/
theorem sampleStdDev_sampleY3_pos : 0 < sampleStdDev sampleY3 := by
  rw [sampleStdDev_pos_iff_sampleVariance_pos, sampleVariance_sampleY3]
  norm_num

/-- Non-degeneracy of `sampleW2`: $\sigma_W > 0$. -/
theorem sampleStdDev_sampleW2_pos : 0 < sampleStdDev sampleW2 := by
  rw [sampleStdDev_pos_iff_sampleVariance_pos, sampleVariance_sampleW2]
  norm_num

/-- **Strict gap witness for Proposition 3.2 and Corollary 3.3**: for the non-comonotone pair
$(X, Y) = ((0, 1, 2), (0, 2, 1))$,
the classical product-moment correlation is strictly smaller than the quantile correlation
($\rho(X, Y) < \rho_q(\mu_X, \nu_Y)$), while for the comonotone pair
$(X, Z) = ((0, 1, 2), (1, 3, 5))$ the Wasserstein-Taylor diagram coincides with the classical
Taylor diagram. -/
theorem proposition_3_2_and_corollary_3_3_nonvacuity_witness :
    0 < sampleStdDev sampleX3 ∧
    0 < sampleStdDev sampleY3 ∧
    empiricalCorrelation sampleX3 sampleY3 <
      quantileCorr (sampleEmpiricalMeasure sampleX3) (sampleEmpiricalMeasure sampleY3) ∧
    quantileCorr (sampleEmpiricalMeasure sampleX3) (sampleEmpiricalMeasure sampleZ3) =
      empiricalCorrelation sampleX3 sampleZ3 ∧
    wassersteinDist2 (centeredMeasure (sampleEmpiricalMeasure sampleX3))
      (centeredMeasure (sampleEmpiricalMeasure sampleZ3)) =
      centeredRMSE sampleX3 sampleZ3 := by
  have hle := empiricalCorrelation_le_quantileCorr_sampleEmpiricalMeasure sampleX3 sampleY3
  have hne : empiricalCorrelation sampleX3 sampleY3 ≠
      quantileCorr (sampleEmpiricalMeasure sampleX3) (sampleEmpiricalMeasure sampleY3) := by
    rw [ne_eq, empiricalCorrelation_eq_quantileCorr_sampleEmpiricalMeasure_iff_isComonotone
      sampleStdDev_sampleX3_pos sampleStdDev_sampleY3_pos]
    exact not_isComonotone_sampleX3_sampleY3
  obtain ⟨hZ1, hZ2, -, -⟩ :=
    wasserstein_taylor_recovers_taylor_of_isComonotone isComonotone_sampleX3_sampleZ3
  exact ⟨sampleStdDev_sampleX3_pos, sampleStdDev_sampleY3_pos, lt_of_le_of_ne hle hne, hZ1, hZ2⟩

/-- **Unequal-sample-size witness for Lemma 3.1 and Section 4.3**: the empirical measures $\mu =
\mu_W$ ($N = 2$) and
$\nu = \mu_X$ ($M = 3$) are non-degenerate probability measures in $\mathcal{P}_2(\mathbb{R})$ of
distinct sample sizes satisfying the Wasserstein-Taylor law of cosines, the Irpino--Romano
decomposition, and the normalized Wasserstein-Taylor law of cosines. -/
theorem unequal_sample_size_wasserstein_taylor_witness :
    let μ := sampleEmpiricalMeasure sampleW2
    let ν := sampleEmpiricalMeasure sampleX3
    0 < measureStdDev μ ∧
    0 < measureStdDev ν ∧
    wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν) ^ 2 =
      measureStdDev μ ^ 2 + measureStdDev ν ^ 2 -
        2 * measureStdDev μ * measureStdDev ν * quantileCorr μ ν ∧
    (wassersteinDist2 (centeredMeasure μ) (centeredMeasure ν) / measureStdDev μ) ^ 2 =
      1 + (measureStdDev ν / measureStdDev μ) ^ 2 -
        2 * (measureStdDev ν / measureStdDev μ) * quantileCorr μ ν := by
  dsimp only
  have hμ := hasFiniteMoment_two_sampleEmpiricalMeasure sampleW2
  have hν := hasFiniteMoment_two_sampleEmpiricalMeasure sampleX3
  have hσμ : 0 < measureStdDev (sampleEmpiricalMeasure sampleW2) := by
    rw [measureStdDev_sampleEmpiricalMeasure]
    exact sampleStdDev_sampleW2_pos
  have hσν : 0 < measureStdDev (sampleEmpiricalMeasure sampleX3) := by
    rw [measureStdDev_sampleEmpiricalMeasure]
    exact sampleStdDev_sampleX3_pos
  exact ⟨hσμ, hσν,
    wasserstein_taylor_law_of_cosines hμ hν,
    normalized_wasserstein_taylor_law_of_cosines hμ hν hσμ⟩

/-- **Intended-domain i.i.d. process witness for Theorem 3.4**:
there exist a probability space $(\Omega, P)$, distinct non-degenerate laws
$\mu, \nu \in \mathcal{P}_2(\mathbb{R})$ with $\sigma_\mu = 1 > 0$ and
$\sigma_\nu = \sqrt{2 / 3} > 0$, and i.i.d. sequences $X, Y : \mathbb{N} \to \Omega \to \mathbb{R}$
with laws $\mu$ and $\nu$ such that $\hat{\rho}_{q, n+1}(X(\omega), Y(\omega)) \to \rho_q(\mu, \nu)$
holds $P$-almost surely as $n \to \infty$. -/
theorem theorem_3_4_iid_nonvacuity_witness :
    let μ : Measure ℝ := sampleEmpiricalMeasure sampleW2
    let ν : Measure ℝ := sampleEmpiricalMeasure sampleX3
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun k : ℕ ↦ if k % 2 = 0 then μ else ν)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (2 * i)
    let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (2 * i + 1)
    TauCeti.HasFiniteMoment 2 μ ∧
    TauCeti.HasFiniteMoment 2 ν ∧
    0 < measureStdDev μ ∧
    0 < measureStdDev ν ∧
    iIndepFun X P ∧
    (∀ i, HasLaw (X i) μ P) ∧
    iIndepFun Y P ∧
    (∀ i, HasLaw (Y i) ν P) ∧
    (∀ᵐ ω ∂P, Tendsto
      (fun n ↦ empiricalQuantileCorr
        (fun i : Fin (n + 1) ↦ X i ω) (fun i : Fin (n + 1) ↦ Y i ω))
      atTop (𝓝 (quantileCorr μ ν))) := by
  intro μ ν P X Y
  have : ∀ k : ℕ, IsProbabilityMeasure (if k % 2 = 0 then μ else ν) := fun k ↦ by
    split_ifs <;> infer_instance
  have hμ : TauCeti.HasFiniteMoment 2 μ := hasFiniteMoment_two_sampleEmpiricalMeasure sampleW2
  have hν : TauCeti.HasFiniteMoment 2 ν := hasFiniteMoment_two_sampleEmpiricalMeasure sampleX3
  have hσμ : 0 < measureStdDev μ := by
    dsimp [μ]
    rw [measureStdDev_sampleEmpiricalMeasure]
    exact sampleStdDev_sampleW2_pos
  have hσν : 0 < measureStdDev ν := by
    dsimp [ν]
    rw [measureStdDev_sampleEmpiricalMeasure]
    exact sampleStdDev_sampleX3_pos
  have hinj_even : Function.Injective (fun i : ℕ ↦ 2 * i) := fun a b hab ↦ by
    dsimp only at hab
    omega
  have hinj_odd : Function.Injective (fun i : ℕ ↦ 2 * i + 1) := fun a b hab ↦ by
    dsimp only at hab
    omega
  have hX_indep : iIndepFun X P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun k : ℕ ↦ if k % 2 = 0 then μ else ν)).precomp hinj_even
  have hY_indep : iIndepFun Y P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun k : ℕ ↦ if k % 2 = 0 then μ else ν)).precomp hinj_odd
  have hX_law : ∀ i, HasLaw (X i) μ P := fun i ↦ by
    refine ⟨(measurable_pi_apply (2 * i)).aemeasurable, ?_⟩
    have hmap := Measure.infinitePi_map_eval (fun k : ℕ ↦ if k % 2 = 0 then μ else ν) (2 * i)
    simpa [X, P] using hmap
  have hY_law : ∀ i, HasLaw (Y i) ν P := fun i ↦ by
    refine ⟨(measurable_pi_apply (2 * i + 1)).aemeasurable, ?_⟩
    have hmap := Measure.infinitePi_map_eval (fun k : ℕ ↦ if k % 2 = 0 then μ else ν) (2 * i + 1)
    have hmod : (2 * i + 1) % 2 ≠ 0 := by omega
    simpa [Y, P, hmod] using hmap
  exact ⟨hμ, hν, hσμ, hσν, hX_indep, hX_law, hY_indep, hY_law,
    tendsto_empiricalQuantileCorr_ae hμ hν hX_indep hX_law hY_indep hY_law hσμ hσν⟩

private lemma measureStdDev_pos_of_nullSingletonClass {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    0 < measureStdDev μ := by
  rw [measureStdDev_pos_iff, measureVariance_eq_variance]
  refine (variance_nonneg id μ).lt_of_ne' fun h0 ↦ ?_
  have hae : ∀ᵐ x : ℝ ∂μ, x = ∫ y, y ∂μ :=
    ae_eq_integral_of_variance_eq_zero (memLp_id_of_hasFiniteMoment_two hμ) h0
  set c : ℝ := ∫ y, y ∂μ
  have hcompl : μ ({c}ᶜ) = 0 := ae_iff.mp hae
  have hsum : μ {c} + μ ({c}ᶜ) = μ univ := measure_add_measure_compl (measurableSet_singleton c)
  rw [measure_singleton c, hcompl, zero_add, measure_univ] at hsum
  exact zero_ne_one hsum

private lemma ae_ne_of_indepFun_of_nullSingletonClass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ X₁ : Ω → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hind : IndepFun X₀ X₁ P)
    (h0 : HasLaw X₀ μ P) (h1 : HasLaw X₁ μ P) :
    ∀ᵐ ω ∂P, X₀ ω ≠ X₁ ω := by
  rw [ae_iff]
  have hs : MeasurableSet (Set.diagonal ℝ) := isClosed_diagonal.measurableSet
  have hpre : {ω : Ω | ¬X₀ ω ≠ X₁ ω} = (fun ω ↦ (X₀ ω, X₁ ω)) ⁻¹' Set.diagonal ℝ := by
    ext ω
    simp [Set.mem_diagonal_iff]
  rw [hpre, ← Measure.map_apply_of_aemeasurable (h0.aemeasurable.prodMk h1.aemeasurable) hs,
    hind.map_prod_eq_prod_map_map h0.aemeasurable h1.aemeasurable, h0.map_eq, h1.map_eq,
    Measure.prod_apply hs]
  have hdiag : ∀ x : ℝ, μ (Prod.mk x ⁻¹' Set.diagonal ℝ) = 0 := fun x ↦ by
    have hpre_x : Prod.mk x ⁻¹' Set.diagonal ℝ = {x} := by
      ext y
      simp [Set.mem_diagonal_iff, eq_comm]
    rw [hpre_x, measure_singleton]
  simp [hdiag]

/-- **Continuous atomless fixed-$N$ non-vacuity witness for Theorem 3.4**: for the uniform law
$\mu = \mathrm{Unif}(0, 1)$ and the nonlinear
pushforward law $\nu = (x \mapsto x^3 + x)_\# \mu$, both laws belong to
$\mathcal{P}_2(\mathbb{R})$ with $\sigma_\mu, \sigma_\nu > 0$, and for **every** finite sample size
$N = n + 2 \ge 2$ the empirical standard-deviation product $\sigma_{\mu_N} \sigma_{\nu_N}$ is almost
surely strictly positive, so both the finite-$N$ Wasserstein bound
`ae_abs_empiricalQuantileCorr_sub_quantileCorr_le` and almost-sure convergence hold
non-vacuously. -/
theorem theorem_3_4_atomless_fixed_N_nonvacuity_witness :
    let f : ℝ → ℝ := fun x ↦ x ^ 3 + x
    let μ : Measure ℝ := ProbabilityTheory.unitUniformMeasure
    let ν : Measure ℝ := ProbabilityTheory.unitUniformMeasure.map f
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun k : ℕ ↦ if k % 2 = 0 then μ else ν)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (2 * i)
    let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω (2 * i + 1)
    TauCeti.HasFiniteMoment 2 μ ∧
    TauCeti.HasFiniteMoment 2 ν ∧
    0 < measureStdDev μ ∧
    0 < measureStdDev ν ∧
    (∀ n : ℕ, ∀ᵐ ω ∂P,
      0 < measureStdDev (sampleEmpiricalMeasure (fun i : Fin (n + 2) ↦ X i ω)) *
        measureStdDev (sampleEmpiricalMeasure (fun i : Fin (n + 2) ↦ Y i ω))) ∧
    (∀ n : ℕ, ∀ᵐ ω ∂P,
      |empiricalQuantileCorr (fun i : Fin (n + 2) ↦ X i ω)
          (fun i : Fin (n + 2) ↦ Y i ω) - quantileCorr μ ν| ≤
        2 * wassersteinDist2
            (sampleEmpiricalMeasure (fun i : Fin (n + 2) ↦ X i ω)) μ / measureStdDev μ +
          2 * wassersteinDist2
            (sampleEmpiricalMeasure (fun i : Fin (n + 2) ↦ Y i ω)) ν / measureStdDev ν) ∧
    (∀ᵐ ω ∂P, Tendsto
      (fun n ↦ empiricalQuantileCorr
        (fun i : Fin (n + 1) ↦ X i ω) (fun i : Fin (n + 1) ↦ Y i ω))
      atTop (𝓝 (quantileCorr μ ν))) := by
  intro f μ ν P X Y
  have hf_strict : StrictMono f := (Odd.strictMono_pow (by decide : Odd 3)).add strictMono_id
  have hf_cont : Continuous f := (continuous_pow 3).add continuous_id
  have hf_meas : Measurable f := hf_cont.measurable
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  have : NullSingletonClass ν :=
    Measure.nullSingletonClass_map_of_strictMono ProbabilityTheory.unitUniformMeasure hf_strict
  have : ∀ k : ℕ, IsProbabilityMeasure (if k % 2 = 0 then μ else ν) := fun k ↦ by
    split_ifs <;> infer_instance
  have hμ : TauCeti.HasFiniteMoment 2 μ :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) (Metric.isBounded_Icc 0 1)
      ProbabilityTheory.ae_mem_Icc_unitUniformMeasure
  have hν_ae : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 2 := by
    have hp : MeasurableSet {y : ℝ | y ∈ Set.Icc (0 : ℝ) 2} := measurableSet_Icc
    rw [show ν = ProbabilityTheory.unitUniformMeasure.map f from rfl,
      ae_map_iff hf_meas.aemeasurable hp]
    filter_upwards [ProbabilityTheory.ae_mem_Icc_unitUniformMeasure] with x hx
    refine ⟨add_nonneg (pow_nonneg hx.1 3) hx.1, ?_⟩
    have hx3 : x ^ 3 ≤ 1 := pow_le_one₀ hx.1 hx.2
    linarith [hx.2]
  have hν : TauCeti.HasFiniteMoment 2 ν :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) (Metric.isBounded_Icc 0 2) hν_ae
  have hσμ : 0 < measureStdDev μ := measureStdDev_pos_of_nullSingletonClass hμ
  have hσν : 0 < measureStdDev ν := measureStdDev_pos_of_nullSingletonClass hν
  have hinj_even : Function.Injective (fun i : ℕ ↦ 2 * i) := fun a b hab ↦ by
    dsimp only at hab
    omega
  have hinj_odd : Function.Injective (fun i : ℕ ↦ 2 * i + 1) := fun a b hab ↦ by
    dsimp only at hab
    omega
  have hX_indep : iIndepFun X P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun k : ℕ ↦ if k % 2 = 0 then μ else ν)).precomp hinj_even
  have hY_indep : iIndepFun Y P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun k : ℕ ↦ if k % 2 = 0 then μ else ν)).precomp hinj_odd
  have hX_law : ∀ i, HasLaw (X i) μ P := fun i ↦ by
    refine ⟨(measurable_pi_apply (2 * i)).aemeasurable, ?_⟩
    have hmap := Measure.infinitePi_map_eval (fun k : ℕ ↦ if k % 2 = 0 then μ else ν) (2 * i)
    simpa [X, P] using hmap
  have hY_law : ∀ i, HasLaw (Y i) ν P := fun i ↦ by
    refine ⟨(measurable_pi_apply (2 * i + 1)).aemeasurable, ?_⟩
    have hmap := Measure.infinitePi_map_eval (fun k : ℕ ↦ if k % 2 = 0 then μ else ν) (2 * i + 1)
    have hmod : (2 * i + 1) % 2 ≠ 0 := by omega
    simpa [Y, P, hmod] using hmap
  have hX01 : ∀ᵐ ω ∂P, X 0 ω ≠ X 1 ω :=
    ae_ne_of_indepFun_of_nullSingletonClass (hX_indep.indepFun (by decide : (0 : ℕ) ≠ 1))
      (hX_law 0) (hX_law 1)
  have hY01 : ∀ᵐ ω ∂P, Y 0 ω ≠ Y 1 ω :=
    ae_ne_of_indepFun_of_nullSingletonClass (hY_indep.indepFun (by decide : (0 : ℕ) ≠ 1))
      (hY_law 0) (hY_law 1)
  have hσ_pos : ∀ n : ℕ, ∀ᵐ ω ∂P,
      0 < measureStdDev (sampleEmpiricalMeasure (fun i : Fin (n + 2) ↦ X i ω)) *
        measureStdDev (sampleEmpiricalMeasure (fun i : Fin (n + 2) ↦ Y i ω)) := by
    intro n
    filter_upwards [hX01, hY01] with ω hωX hωY
    rw [measureStdDev_sampleEmpiricalMeasure, measureStdDev_sampleEmpiricalMeasure]
    refine mul_pos ?_ ?_
    · exact (sampleStdDev_pos_iff _).mpr ⟨0, 1, hωX⟩
    · exact (sampleStdDev_pos_iff _).mpr ⟨0, 1, hωY⟩
  have hbound : ∀ n : ℕ, ∀ᵐ ω ∂P,
      |empiricalQuantileCorr (fun i : Fin (n + 2) ↦ X i ω)
          (fun i : Fin (n + 2) ↦ Y i ω) - quantileCorr μ ν| ≤
        2 * wassersteinDist2
            (sampleEmpiricalMeasure (fun i : Fin (n + 2) ↦ X i ω)) μ / measureStdDev μ +
          2 * wassersteinDist2
            (sampleEmpiricalMeasure (fun i : Fin (n + 2) ↦ Y i ω)) ν / measureStdDev ν :=
    fun n ↦ ae_abs_empiricalQuantileCorr_sub_quantileCorr_le _ _ hμ hν (hσ_pos n) hσμ hσν
  exact ⟨hμ, hν, hσμ, hσν, hσ_pos, hbound,
    tendsto_empiricalQuantileCorr_ae hμ hν hX_indep hX_law hY_indep hY_law hσμ hσν⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2609_17950

end
