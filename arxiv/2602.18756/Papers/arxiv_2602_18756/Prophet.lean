module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieming Kong, Karthyek Murthy, "Multiunit
   I.I.D. Prophet Inequalities via Extreme Value Asymptotics", arXiv:2602.18756,
   https://arxiv.org/abs/2602.18756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2602_18756.Defs
public import Papers.arxiv_2602_18756.EVTQuantiles
public import Papers.arxiv_2602_18756.ProphetBasic
public import Papers.arxiv_2602_18756.Recursions
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Prophet Order-Statistic Asymptotics and Heavy-Tailed Examples

Asymptotics of the multiunit prophet value `μ_{n, k}` across all three extreme-value regimes
(`γ ∈ (0, 1)`, `γ < 0`, and `γ = 0`), non-integrability of Pareto laws for `γ ≥ 1`, and
quantile/prophet asymptotics for the finite-mean `γ = 1` counterexample `logSqParetoMeasure`
(`arXiv:2602.18756`).

## Main declarations

- `Papers.arxiv_2602_18756.tendsto_prophetValue_div_evtQuantile_frechet`,
  `Papers.arxiv_2602_18756.tendsto_prophetValue_sub_div_weibull`,
  `Papers.arxiv_2602_18756.tendsto_prophetValue_weibull`,
  `Papers.arxiv_2602_18756.tendsto_prophetValue_sub_div_gumbel`,
  `Papers.arxiv_2602_18756.tendsto_prophetValue_div_evtQuantile_gumbel`: prophet asymptotics
  (`thm:prophet`).
- `Papers.arxiv_2602_18756.prophetValue_pareto_nonintegrable_of_one_le`: non-integrability of
  `paretoMeasure 1 (1 / γ)` for `1 ≤ γ`.
- `Papers.arxiv_2602_18756.evtQuantile_logSqParetoMeasure_le`,
  `Papers.arxiv_2602_18756.prophetValue_logSqParetoMeasure_one_ge`,
  `Papers.arxiv_2602_18756.tendsto_prophetValue_logSqParetoMeasure_one`: quantile bound and
  exact single-unit prophet asymptotics for `logSqParetoMeasure` (refuting the remark at
  `Main.tex:230` that `γ ≥ 1` implies infinite mean).
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped BigOperators

/-! ### 1. Rescaled Beta Kernel Dominated Convergence -/

private theorem tendsto_betaKernel_integral {r : ℕ} (hr : 1 ≤ r)
    (g : ℕ → ℝ → ℝ) (hlim : ℝ → ℝ) (α₁ α₂ C : ℝ)
    (hC : 0 ≤ C) (hα₁ : -1 < (r : ℝ) - 1 + α₁) (hα₂ : -1 < (r : ℝ) - 1 + α₂) (N₀ : ℕ)
    (hg_meas : ∀ n : ℕ, Measurable (g n))
    (hg_bd : ∀ n ≥ N₀, ∀ y ∈ Set.Ioo (0 : ℝ) n, |g n y| ≤ C * max (y ^ α₁) (y ^ α₂))
    (hg_lim : ∀ y > 0, Tendsto (fun n : ℕ ↦ g n y) atTop (𝓝 (hlim y))) :
    Tendsto
      (fun n : ℕ ↦
        ∫ y in Set.Ioo (0 : ℝ) n,
          ((Nat.factorial n : ℝ) / ((Nat.factorial (n - r) : ℝ) * (n : ℝ) ^ r)) *
            (y ^ ((r : ℝ) - 1) / Real.Gamma r) * (1 - y / n) ^ (n - r) * g n y)
      atTop
      (𝓝 (∫ y in Set.Ioi (0 : ℝ), y ^ ((r : ℝ) - 1) * Real.exp (-y) / Real.Gamma r * hlim y)) := by
  let N : ℕ := max N₀ (2 * r)
  have hGamma_pos : 0 < Real.Gamma (r : ℝ) := Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hr)
  let cfac : ℕ → ℝ := fun n ↦
    (Nat.factorial n : ℝ) / ((Nat.factorial (n - r) : ℝ) * (n : ℝ) ^ r)
  let F : ℕ → ℝ → ℝ := fun k y ↦
    (Set.Ioo (0 : ℝ) ((k + N : ℕ) : ℝ)).indicator
      (fun y ↦ cfac (k + N) * (y ^ ((r : ℝ) - 1) / Real.Gamma r) *
        (1 - y / (k + N : ℕ)) ^ (k + N - r) * g (k + N) y) y
  let bound : ℝ → ℝ := fun y ↦
    (C / Real.Gamma r) * (y ^ ((r : ℝ) - 1 + α₁) + y ^ ((r : ℝ) - 1 + α₂)) * Real.exp (-y / 2)
  have hbound_int : IntegrableOn bound (Set.Ioi 0) := by
    have h1 := (integrableOn_rpow_mul_exp_neg_half_Ioi hα₁).add
      (integrableOn_rpow_mul_exp_neg_half_Ioi hα₂)
    refine MeasureTheory.IntegrableOn.congr_fun (Integrable.const_mul h1 (C / Real.Gamma r))
      (fun y _ ↦ by dsimp [bound]; ring) measurableSet_Ioi
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict (Set.Ioi 0)) := fun k ↦ by
    have hm : Measurable fun y : ℝ ↦ cfac (k + N) * (y ^ ((r : ℝ) - 1) / Real.Gamma r) *
        (1 - y / (k + N : ℕ)) ^ (k + N - r) * g (k + N) y :=
      (((measurable_const.mul ((measurable_id.pow_const _).div_const _)).mul
        ((measurable_const.sub (measurable_id.div_const _)).pow_const _)).mul
        (hg_meas (k + N)))
    exact (hm.indicator measurableSet_Ioo).aestronglyMeasurable
  have hF_bd : ∀ k : ℕ, ∀ᵐ y ∂(volume.restrict (Set.Ioi 0)), ‖F k y‖ ≤ bound y := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy0 : 0 < y)
    let n := k + N
    have hn_ge_N₀ : N₀ ≤ n := (le_max_left N₀ (2 * r)).trans (Nat.le_add_left N k)
    have hn_ge_2r : 2 * r ≤ n := (le_max_right N₀ (2 * r)).trans (Nat.le_add_left N k)
    have hn_ge_r : r ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hy0_nn : 0 ≤ y := hy0.le
    rw [Real.norm_eq_abs]
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) n
    · dsimp [F]
      rw [Set.indicator_of_mem hy, abs_mul, abs_mul, abs_mul]
      have hcf := factorial_div_mul_pow_le_one hn_ge_r hn1
      have hexp := one_sub_div_pow_sub_le_exp hn_ge_2r hy
      have hrpow_nn : 0 ≤ y ^ ((r : ℝ) - 1) / Real.Gamma r :=
        div_nonneg (Real.rpow_nonneg hy0_nn _) hGamma_pos.le
      rw [abs_of_nonneg hcf.1, abs_of_nonneg hrpow_nn, abs_of_nonneg hexp.1]
      have hmax_le : max (y ^ α₁) (y ^ α₂) ≤ y ^ α₁ + y ^ α₂ :=
        max_le (le_add_of_nonneg_right (Real.rpow_nonneg hy0_nn _))
          (le_add_of_nonneg_left (Real.rpow_nonneg hy0_nn _))
      have hg' : |g n y| ≤ C * (y ^ α₁ + y ^ α₂) :=
        (hg_bd n hn_ge_N₀ y hy).trans (mul_le_mul_of_nonneg_left hmax_le hC)
      calc cfac n * (y ^ ((r : ℝ) - 1) / Real.Gamma r) * (1 - y / n) ^ (n - r) * |g n y|
          ≤ 1 * (y ^ ((r : ℝ) - 1) / Real.Gamma r) * Real.exp (-y / 2) *
              (C * (y ^ α₁ + y ^ α₂)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hcf.2 hrpow_nn) hexp.2
              hexp.1 (mul_nonneg zero_le_one hrpow_nn)) hg' (abs_nonneg _)
              (mul_nonneg (mul_nonneg zero_le_one hrpow_nn) (Real.exp_pos _).le)
        _ = (C / Real.Gamma r) *
              (y ^ ((r : ℝ) - 1) * y ^ α₁ + y ^ ((r : ℝ) - 1) * y ^ α₂) *
              Real.exp (-y / 2) := by ring
        _ = bound y := by dsimp [bound]; rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]
    · dsimp [F]
      rw [Set.indicator_of_notMem hy, abs_zero]
      dsimp [bound]
      have hsum_nn : 0 ≤ y ^ ((r : ℝ) - 1 + α₁) + y ^ ((r : ℝ) - 1 + α₂) :=
        add_nonneg (Real.rpow_nonneg hy0_nn _) (Real.rpow_nonneg hy0_nn _)
      positivity
  have hF_lim : ∀ᵐ y ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun k : ℕ ↦ F k y) atTop
        (𝓝 (y ^ ((r : ℝ) - 1) * Real.exp (-y) / Real.Gamma r * hlim y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy0 : 0 < y)
    have hcf_lim : Tendsto (fun k : ℕ ↦ cfac (k + N)) atTop (𝓝 1) :=
      (tendsto_factorial_div_mul_pow r).comp (tendsto_add_atTop_nat N)
    have hexp_lim : Tendsto (fun k : ℕ ↦ (1 - y / (k + N : ℕ)) ^ (k + N - r)) atTop
        (𝓝 (Real.exp (-y))) :=
      (tendsto_one_sub_div_pow_sub r y).comp (tendsto_add_atTop_nat N)
    have hg_lim' : Tendsto (fun k : ℕ ↦ g (k + N) y) atTop (𝓝 (hlim y)) :=
      (hg_lim y hy0).comp (tendsto_add_atTop_nat N)
    have hprod_lim :=
      (((hcf_lim.mul (tendsto_const_nhds (x := y ^ ((r : ℝ) - 1) / Real.Gamma r))).mul
        hexp_lim).mul hg_lim')
    have hlim_eq : 1 * (y ^ ((r : ℝ) - 1) / Real.Gamma r) * Real.exp (-y) * hlim y =
        y ^ ((r : ℝ) - 1) * Real.exp (-y) / Real.Gamma r * hlim y := by ring
    rw [hlim_eq] at hprod_lim
    refine hprod_lim.congr' ?_
    have hcast_top : Tendsto (fun k : ℕ ↦ ((k + N : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)
    filter_upwards [hcast_top.eventually (eventually_gt_atTop y)] with k hkn
    dsimp [F]
    rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hy0, hkn⟩)]
  have hdct := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bd hF_lim
  refine (tendsto_add_atTop_iff_nat N).mp (hdct.congr fun k ↦ ?_)
  have hsub : Set.Ioo (0 : ℝ) ((k + N : ℕ) : ℝ) ⊆ Set.Ioi 0 := fun _ hy ↦ hy.1
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_self_of_subset_right hsub]

/-! ### 2. Theorem `thm:prophet`: Three Extreme-Value Regimes -/

private theorem integral_rpow_mul_exp_neg_div_gamma {γ : ℝ} (hγ1 : γ < 1) {r : ℕ}
    (hr : 1 ≤ r) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ ((r : ℝ) - 1) * Real.exp (-y) / Real.Gamma r * y ^ (-γ) =
      Real.Gamma ((r : ℝ) - γ) / Real.Gamma r := by
  rw [← integral_rpow_mul_exp_neg_Ioi hγ1 hr, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy0 : 0 < y) ↦ ?_
  rw [show y ^ ((r : ℝ) - 1) * Real.exp (-y) / Real.Gamma r * y ^ (-γ) =
    (y ^ ((r : ℝ) - 1) * y ^ (-γ)) * Real.exp (-y) / Real.Gamma r by ring,
    ← Real.rpow_add hy0, show (r : ℝ) - 1 + -γ = (r : ℝ) - 1 - γ by ring]

private theorem tendsto_prophetTerm_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {r : ℕ} (hr : 1 ≤ r) :
    Tendsto
      (fun n : ℕ ↦
        (∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) / evtQuantile μ n)
      atTop (𝓝 (Real.Gamma ((r : ℝ) - γ) / Real.Gamma r)) := by
  let δ : ℝ := (1 - γ) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hγ1)
  obtain ⟨C, hC_pos, N₀, _, _, hpot⟩ := evtQuantile_frechet_div_le μ h0 hγ0 hdoa hδ
  have hrv := isRegularlyVarying_evtQuantile_frechet μ hγ0 hdoa
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hkern := tendsto_betaKernel_integral hr
    (fun n y ↦ evtQuantile μ (n / y) / evtQuantile μ n) (fun y ↦ y ^ (-γ))
    (-γ - δ) (-γ + δ) C hC_pos.le (by dsimp [δ]; linarith) (by linarith) N₀
    (fun n ↦ ((measurable_evtQuantile μ).comp (measurable_const.div measurable_id)).div_const _)
    (fun n hn y hy ↦ by
      rw [abs_of_nonneg (hpot n hn y hy).1]
      exact (hpot n hn y hy).2)
    (fun y hy0 ↦ by
      have h1 := (hrv.tendsto_div_mul_right (inv_pos.mpr hy0)).comp tendsto_natCast_atTop_atTop
      rw [Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le] at h1
      exact h1.congr fun n ↦ by simp only [Function.comp_apply, div_eq_mul_inv])
  rw [integral_rpow_mul_exp_neg_div_gamma hγ1 hr] at hkern
  refine hkern.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hnr
  rw [integral_quantile_one_sub_betaMeasure_eq μ hr hnr, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
  ring

theorem tendsto_prophetValue_div_evtQuantile_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ prophetValue μ n k / evtQuantile μ n) atTop
      (𝓝 (Real.Gamma (k + 1 - γ) / ((1 - γ) * Real.Gamma k))) := by
  have hint : Integrable id μ := integrable_id_of_frechet_lt_one μ h0 hγ0 hγ1 hdoa
  rw [← sum_gamma_div_gamma_eq hγ1 hk]
  have hsum : Tendsto
      (fun n : ℕ ↦ ∑ r ∈ Finset.Icc 1 k,
        (∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) /
          evtQuantile μ n)
      atTop (𝓝 (∑ r ∈ Finset.Icc 1 k, Real.Gamma ((r : ℝ) - γ) / Real.Gamma r)) :=
    tendsto_finsetSum (Finset.Icc 1 k) fun r hr ↦
      tendsto_prophetTerm_frechet μ h0 hγ0 hγ1 hdoa (Finset.mem_Icc.mp hr).1
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hkn
  rw [prophetValue_eq_sum_betaMeasure μ hint hkn, Finset.sum_div]

private theorem tendsto_prophetTerm_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) {r : ℕ} (hr : 1 ≤ r) :
    Tendsto
      (fun n : ℕ ↦
        (xStar - ∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) /
          (xStar - evtQuantile μ n))
      atTop (𝓝 (Real.Gamma ((r : ℝ) - γ) / Real.Gamma r)) := by
  have hint : Integrable id μ := integrable_id_of_weibull μ h0 hγ hdoa
  obtain ⟨C, hC_pos, N₀, _, _, hpot⟩ :=
    evtQuantile_weibull_gap_div_le μ h0 hγ hdoa hxStar (by norm_num : (0 : ℝ) < 1 / 2)
  have hrv := isRegularlyVarying_gap_weibull μ hγ hdoa hxStar
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hkern := tendsto_betaKernel_integral hr
    (fun n y ↦ (xStar - evtQuantile μ (n / y)) / (xStar - evtQuantile μ n)) (fun y ↦ y ^ (-γ))
    (-γ - 1 / 2) (-γ + 1 / 2) C hC_pos.le (by linarith) (by linarith) N₀
    (fun n ↦ (measurable_const.sub
      ((measurable_evtQuantile μ).comp (measurable_const.div measurable_id))).div_const _)
    (fun n hn y hy ↦ by
      rw [abs_of_nonneg (hpot n hn y hy).1]
      exact (hpot n hn y hy).2)
    (fun y hy0 ↦ by
      have h1 := (hrv.tendsto_div_mul_right (inv_pos.mpr hy0)).comp tendsto_natCast_atTop_atTop
      rw [Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le] at h1
      exact h1.congr fun n ↦ by simp only [Function.comp_apply, div_eq_mul_inv])
  rw [integral_rpow_mul_exp_neg_div_gamma (by linarith : γ < 1) hr] at hkern
  refine hkern.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hnr
  have haff := integral_affine_quantile_betaMeasure_eq μ hint hr hnr (-1) xStar
  rw [show (-1 : ℝ) *
      (∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) + xStar =
    xStar - ∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ) by ring] at haff
  rw [haff, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
  ring

theorem tendsto_prophetValue_sub_div_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((k : ℝ) * xStar - prophetValue μ n k) / (xStar - evtQuantile μ n))
      atTop (𝓝 (Real.Gamma (k + 1 - γ) / ((1 - γ) * Real.Gamma k))) := by
  have hint : Integrable id μ := integrable_id_of_weibull μ h0 hγ hdoa
  rw [← sum_gamma_div_gamma_eq (by linarith : γ < 1) hk]
  have hsum : Tendsto
      (fun n : ℕ ↦ ∑ r ∈ Finset.Icc 1 k,
        (xStar - ∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) /
          (xStar - evtQuantile μ n))
      atTop (𝓝 (∑ r ∈ Finset.Icc 1 k, Real.Gamma ((r : ℝ) - γ) / Real.Gamma r)) :=
    tendsto_finsetSum (Finset.Icc 1 k) fun r hr ↦
      tendsto_prophetTerm_weibull μ h0 hγ hdoa hxStar (Finset.mem_Icc.mp hr).1
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hkn
  rw [prophetValue_eq_sum_betaMeasure μ hint hkn, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]

theorem tendsto_prophetValue_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ prophetValue μ n k) atTop (𝓝 ((k : ℝ) * xStar)) := by
  have hratio := tendsto_prophetValue_sub_div_weibull μ h0 hγ hdoa hxStar hk
  have hp_lim : Tendsto (fun t : ℝ ↦ 1 - t⁻¹) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero,
      (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦
        Set.mem_Iio.mpr (sub_lt_self 1 (inv_pos.mpr ht))⟩
  have hq_lim : Tendsto (fun n : ℕ ↦ evtQuantile μ n) atTop (𝓝 xStar) := by
    have h1 := ((tendsto_quantile_nhdsLT_one_rightEndpoint μ).comp hp_lim).comp
      tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (evtQuantile μ n : EReal)) atTop (𝓝 (xStar : EReal)) := by
      rw [← hxStar]
      exact h1.congr fun n ↦ by simp [evtQuantile_def, one_div]
    exact EReal.tendsto_coe.mp h2
  have hgap_lim : Tendsto (fun n : ℕ ↦ xStar - evtQuantile μ n) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := xStar)).sub hq_lim
  have hprod := hratio.mul hgap_lim
  rw [mul_zero] at hprod
  have hdiff : Tendsto (fun n : ℕ ↦ (k : ℝ) * xStar - prophetValue μ n k) atTop (𝓝 0) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n (hn : 2 ≤ n)
    have hlt := evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar
      (one_lt_two.trans_le (Nat.cast_le.mpr hn))
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (k : ℝ) * xStar)).sub hdiff

private theorem tendsto_prophetTerm_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0))
    {r : ℕ} (hr : 1 ≤ r) :
    Tendsto
      (fun n : ℕ ↦
        (∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ) - evtQuantile μ n) /
          gumbelScale μ n)
      atTop (𝓝 (-Real.digamma r)) := by
  have hint : Integrable id μ := integrable_id_of_gumbel μ h0 hdoa
  obtain ⟨C, hC_pos, N₀, _, ha_pos₀, hpot⟩ :=
    evtQuantile_gumbel_abs_sub_div_le μ h0 hdoa (by norm_num : (0 : ℝ) < 1 / 2)
  have hDH := isDeHaan_evtQuantile_gumbel μ hdoa
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hkern := tendsto_betaKernel_integral hr
    (fun n y ↦ (evtQuantile μ (n / y) - evtQuantile μ n) / gumbelScale μ n)
    (fun y ↦ -Real.log y) (-1 / 2) (1 / 2) C hC_pos.le (by linarith) (by linarith) N₀
    (fun n ↦ (((measurable_evtQuantile μ).comp (measurable_const.div measurable_id)).sub
      measurable_const).div_const _)
    (fun n hn y hy ↦ by
      rw [abs_div, abs_of_pos (ha_pos₀ n hn)]
      simpa only [neg_div] using hpot n hn y hy)
    (fun y hy0 ↦ by
      have h1 := (hDH.tendsto_sub_div_mul_right (inv_pos.mpr hy0)).comp tendsto_natCast_atTop_atTop
      rw [one_mul, Real.log_inv] at h1
      exact h1.congr fun n ↦ by simp only [Function.comp_apply, div_eq_mul_inv])
  have hlim_eq :
      ∫ y in Set.Ioi (0 : ℝ),
          y ^ ((r : ℝ) - 1) * Real.exp (-y) / Real.Gamma r * (-Real.log y) =
        -Real.digamma r := by
    rw [← integral_neg_log_mul_rpow_exp_neg_div_gamma hr]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    ring
  rw [hlim_eq] at hkern
  refine hkern.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hnr
  have haff := integral_affine_quantile_betaMeasure_eq μ hint hr hnr 1 (-evtQuantile μ n)
  rw [one_mul, ← sub_eq_add_neg] at haff
  rw [haff, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
  ring

theorem tendsto_prophetValue_sub_div_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ (prophetValue μ n k - (k : ℝ) * evtQuantile μ n) / gumbelScale μ n)
      atTop (𝓝 (∑ r ∈ Finset.Icc 1 k, (-Real.digamma r))) := by
  have hint : Integrable id μ := integrable_id_of_gumbel μ h0 hdoa
  have hsum : Tendsto
      (fun n : ℕ ↦ ∑ r ∈ Finset.Icc 1 k,
        (∫ u, μ.quantile (1 - u) ∂betaMeasure (r : ℝ) ((n - r + 1 : ℕ) : ℝ) - evtQuantile μ n) /
          gumbelScale μ n)
      atTop (𝓝 (∑ r ∈ Finset.Icc 1 k, (-Real.digamma r))) :=
    tendsto_finsetSum (Finset.Icc 1 k) fun r hr ↦
      tendsto_prophetTerm_gumbel μ h0 hdoa (Finset.mem_Icc.mp hr).1
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hkn
  rw [prophetValue_eq_sum_betaMeasure μ hint hkn, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]

theorem tendsto_prophetValue_div_evtQuantile_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ prophetValue μ n k / ((k : ℝ) * evtQuantile μ n)) atTop (𝓝 1) := by
  have hsub := tendsto_prophetValue_sub_div_gumbel μ h0 hdoa hk
  have hscale := tendsto_gumbelScale_div_evtQuantile_nat_zero μ h0 hdoa
  have hlim : Tendsto
      (fun n : ℕ ↦
        1 + ((prophetValue μ n k - (k : ℝ) * evtQuantile μ n) / gumbelScale μ n) *
          (gumbelScale μ n / evtQuantile μ n) / (k : ℝ))
      atTop (𝓝 (1 + (∑ r ∈ Finset.Icc 1 k, (-Real.digamma r)) * 0 / (k : ℝ))) :=
    tendsto_const_nhds.add ((hsub.mul hscale).div_const (k : ℝ))
  rw [mul_zero, zero_div, add_zero] at hlim
  have hpos_U : ∀ᶠ n : ℕ in atTop, 0 < evtQuantile μ n :=
    tendsto_natCast_atTop_atTop.eventually
      (isSlowlyVarying_evtQuantile_gumbel μ h0 hdoa).eventually_pos
  have hpos_a : ∀ᶠ n : ℕ in atTop, 0 < gumbelScale μ n :=
    tendsto_natCast_atTop_atTop.eventually (gumbelScale_eventually_pos μ hdoa)
  refine hlim.congr' ?_
  filter_upwards [hpos_U, hpos_a] with n hUn han
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk_ne, hUn.ne', han.ne']
  ring

/-! ### 3. Pareto Non-Integrability (`γ ≥ 1`) and `logSqParetoMeasure` Asymptotics -/

theorem prophetValue_pareto_nonintegrable_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) :
    IsProbabilityMeasure (paretoMeasure 1 (1 / γ)) ∧
      paretoMeasure 1 (1 / γ) (Set.Iio 0) = 0 ∧
      InMaxDomainOfAttraction (paretoMeasure 1 (1 / γ))
        (generalizedExtremeValueMeasure 0 1 γ) ∧
      ¬ Integrable id (paretoMeasure 1 (1 / γ)) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hα_pos : 0 < 1 / γ := one_div_pos.mpr hγ_pos
  have hα_le : 1 / γ ≤ 1 := div_le_one_of_le₀ hγ hγ_pos.le
  refine ⟨isProbabilityMeasure_paretoMeasure one_pos hα_pos, ?_, ?_,
    not_integrable_id_paretoMeasure one_pos hα_pos hα_le⟩
  · rw [show Set.Iio (0 : ℝ) = {x | ¬ (0 ≤ x)} by ext x; simp, ← ae_iff]
    filter_upwards [ae_paretoMeasure_mem_Ici (1 : ℝ) (1 / γ)] with x hx
    linarith [show (1 : ℝ) ≤ x from hx]
  · have hdoa := inMaxDomainOfAttraction_paretoMeasure (x₀ := 1) (α := 1 / γ) one_pos hα_pos
    rw [inMaxDomainOfAttraction_frechetMeasure_iff_generalizedExtremeValueMeasure _ hα_pos
      one_pos 0] at hdoa
    rwa [show (1 / γ)⁻¹ = γ by simp] at hdoa

private theorem tendsto_log_div_log_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
  exact h1.comp Real.tendsto_log_atTop

private theorem sqrt_le_div_log_sq_of_log_lt {n : ℕ} (hn3 : 3 ≤ n)
    (hq : Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) < 1) :
    (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) ^ 2 ∧
      (n : ℝ) / Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) / Real.log (n : ℝ) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) :=
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).le.trans
        (by exact_mod_cast hn3)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlog_bd : Real.log (n : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) :=
    (div_lt_one (Real.rpow_pos_of_pos hn_pos _)).mp hq
  have hlog_sq_bd : Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : Real.log (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogn_pos.le hlog_bd.le 2
    rwa [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num] at hsq
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (sq_pos_of_pos hlogn_pos)]
    calc (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) ^ 2
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_sq_bd (Real.rpow_nonneg hn_pos.le _)
      _ = n := by rw [← Real.rpow_add hn_pos, add_halves, Real.rpow_one]
  · rw [sq]
    exact div_le_div_of_nonneg_left hn_pos.le hlogn_pos
      (le_mul_of_one_le_right hlogn_pos.le hlog_ge1)

private theorem tendsto_log_div_div_log_pow (p : ℕ) :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / Real.log (n : ℝ) ^ p) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_log_div_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto
      (fun n : ℕ ↦ 1 - (p : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hloglog.const_mul (p : ℝ))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  rw [Real.log_div hn_pos.ne' (pow_pos hlogn_pos p).ne', Real.log_pow]
  field_simp [hlogn_pos.ne']

theorem evtQuantile_logSqParetoMeasure_le :
    ∀ᶠ n : ℕ in atTop,
      evtQuantile logSqParetoMeasure n ≤ 2 * Real.exp 1 * n / Real.log n ^ 2 := by
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_log_div_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq_rpow : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hrpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hconst_lim : Tendsto (fun n : ℕ ↦ Real.log (2 * Real.exp 1) / Real.log (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_nat
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    hq_rpow.eventually (Iio_mem_nhds one_pos),
    hrpow_top.eventually (eventually_gt_atTop (Real.exp 1)),
    hconst_lim.eventually (Ioi_mem_nhds (by norm_num : (-1 / 8 : ℝ) < 0)),
    hloglog.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))]
    with n hn3 hq_lt hexp_lt hc_lo hll_hi
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hp0 : 0 < 1 - 1 / (n : ℝ) := sub_pos.mpr ((div_lt_one hn_pos).mpr (by linarith))
  have hp1 : 1 - 1 / (n : ℝ) < 1 := sub_lt_self 1 (one_div_pos.mpr hn_pos)
  rw [evtQuantile_def, Measure.quantile_le_iff _ hp0 hp1]
  have hS_le : survivalFun logSqParetoMeasure (2 * Real.exp 1 * n / Real.log n ^ 2) ≤
      1 / (n : ℝ) := by
    let x : ℝ := 2 * Real.exp 1 * n / Real.log n ^ 2
    have h2e : (1 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hx_ge_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) ≤ x := by
      have h1 := (sqrt_le_div_log_sq_of_log_lt hn3 hq_lt).1
      calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) ^ 2 := h1
        _ ≤ 2 * Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ) ^ 2) :=
            le_mul_of_one_le_left (div_nonneg hn_pos.le (sq_nonneg _)) h2e
        _ = x := by dsimp [x]; ring
    have hx_gt_e : Real.exp 1 < x := hexp_lt.trans_le hx_ge_sqrt
    have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_gt_e
    have hlogx_eq : Real.log x =
        Real.log (2 * Real.exp 1) + Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) := by
      dsimp [x]
      have h2e_pos : 0 < 2 * Real.exp 1 := by positivity
      rw [Real.log_div (by positivity) (sq_pos_of_pos hlogn_pos).ne',
        Real.log_mul h2e_pos.ne' hn_pos.ne', Real.log_pow]
      push_cast
      ring
    have hlogx_ge : (3 / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log x := by
      have h1 : (-1 / 8 : ℝ) * Real.log (n : ℝ) < Real.log (2 * Real.exp 1) := by
        have := mul_lt_mul_of_pos_right hc_lo hlogn_pos
        rwa [div_mul_cancel₀ _ hlogn_pos.ne'] at this
      have h2 : Real.log (Real.log (n : ℝ)) < (1 / 16 : ℝ) * Real.log (n : ℝ) := by
        have := mul_lt_mul_of_pos_right hll_hi hlogn_pos
        rwa [div_mul_cancel₀ _ hlogn_pos.ne'] at this
      rw [hlogx_eq]
      linarith
    rw [show 2 * Real.exp 1 * n / Real.log n ^ 2 = x by rfl, survivalFun_logSqParetoMeasure,
      ite_eq_right_iff.mpr fun h ↦ absurd hx_gt_e (not_lt.mpr h)]
    have hlog_sq_ge : (9 / 16 : ℝ) * Real.log (n : ℝ) ^ 2 ≤ Real.log x ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hlogx_ge 2
      linarith [hsq]
    have hx_den_ge : 2 * Real.exp 1 * (n : ℝ) * (9 / 16 : ℝ) ≤ x * Real.log x ^ 2 := by
      calc 2 * Real.exp 1 * (n : ℝ) * (9 / 16 : ℝ)
          = x * ((9 / 16 : ℝ) * Real.log (n : ℝ) ^ 2) := by
            dsimp [x]; field_simp [hlogn_pos.ne']
        _ ≤ x * Real.log x ^ 2 := mul_le_mul_of_nonneg_left hlog_sq_ge hx_pos.le
    have hden_pos : 0 < 2 * Real.exp 1 * (n : ℝ) * (9 / 16 : ℝ) := by positivity
    calc Real.exp 1 / (x * Real.log x ^ 2)
        ≤ Real.exp 1 / (2 * Real.exp 1 * (n : ℝ) * (9 / 16 : ℝ)) :=
          div_le_div_of_nonneg_left (Real.exp_pos 1).le hden_pos hx_den_ge
      _ = (8 / 9 : ℝ) * (1 / (n : ℝ)) := by field_simp [Real.exp_ne_zero 1, hn_pos.ne']; ring
      _ ≤ 1 / (n : ℝ) := mul_le_of_le_one_left (one_div_nonneg.mpr hn_pos.le) (by norm_num)
  rw [survivalFun_def] at hS_le
  linarith

private theorem logSqPareto_one_sub_pow_le (n : ℕ) {x : ℝ} (hx : Real.exp 1 < x) :
    1 - (1 - survivalFun logSqParetoMeasure x) ^ n ≤
      Real.exp 1 * n * (x⁻¹ / Real.log x ^ 2) := by
  have hS0 : 0 ≤ survivalFun logSqParetoMeasure x := survivalFun_nonneg _ x
  have hS1 : survivalFun logSqParetoMeasure x ≤ 1 := survivalFun_le_one _ x
  have hbern := one_add_mul_le_pow (a := -survivalFun logSqParetoMeasure x) (by linarith) n
  rw [← sub_eq_add_neg] at hbern
  have hle : 1 - (1 - survivalFun logSqParetoMeasure x) ^ n ≤
      n * survivalFun logSqParetoMeasure x := by linarith
  refine hle.trans_eq ?_
  rw [survivalFun_logSqParetoMeasure, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)]
  ring

private theorem integrableOn_one_sub_one_sub_survivalFun_logSqPareto (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ 1 - (1 - survivalFun logSqParetoMeasure x) ^ n) (Set.Ioi 0) := by
  let μ := logSqParetoMeasure
  let g : ℝ → ℝ := fun x ↦ 1 - (1 - survivalFun μ x) ^ n
  have hm : Measurable g :=
    measurable_const.sub ((measurable_const.sub (measurable_survivalFun μ)).pow_const n)
  have hg_e : IntegrableOn g (Set.Ioi (Real.exp 1)) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ Real.exp 1 * n * (x⁻¹ / Real.log x ^ 2))
        (Set.Ioi (Real.exp 1)) :=
      Integrable.const_mul (integrableOn_inv_div_log_sq_Ioi (Real.one_lt_exp_iff.mpr one_pos)) _
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : Real.exp 1 < x)
    have hg_nn : 0 ≤ g x := sub_nonneg.mpr
      (pow_le_one₀ (sub_nonneg.mpr (survivalFun_le_one μ x))
        (sub_le_self 1 (survivalFun_nonneg μ x)))
    rw [Real.norm_eq_abs, abs_of_nonneg hg_nn]
    exact logSqPareto_one_sub_pow_le n hx
  rw [← Set.Ioc_union_Ioi_eq_Ioi (Real.exp_pos 1).le]
  refine IntegrableOn.union ?_ hg_e
  exact (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      have hS1 : survivalFun μ x ≤ 1 := survivalFun_le_one μ x
      have hg_nn : 0 ≤ g x :=
        sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hS1) (sub_le_self 1 (survivalFun_nonneg μ x)))
      rw [Real.norm_eq_abs, abs_of_nonneg hg_nn]
      dsimp [g]
      linarith [pow_nonneg (sub_nonneg.mpr hS1) n])

theorem tendsto_prophetValue_logSqParetoMeasure_one :
    Tendsto
      (fun n : ℕ ↦ prophetValue logSqParetoMeasure n 1 / (Real.exp 1 * n / Real.log n))
      atTop (𝓝 1) := by
  let μ := logSqParetoMeasure
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq_rpow : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hrpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  let x₀ : ℕ → ℝ := fun n ↦ (n : ℝ) / Real.log n ^ 2
  let x₁ : ℕ → ℝ := fun n ↦ (n : ℝ) / Real.log n
  let hiBd : ℕ → ℝ := fun n ↦
    1 / (Real.exp 1 * Real.log (n : ℝ)) + Real.log (n : ℝ) / Real.log (x₀ n)
  let eps : ℕ → ℝ := fun n ↦
    (Real.exp 1 / Real.log (n : ℝ)) * (Real.log (n : ℝ) / Real.log (x₁ n)) ^ 2
  let loBd : ℕ → ℝ := fun n ↦ (Real.log (n : ℝ) / Real.log (x₁ n)) / (1 + eps n)
  have hx₀_inv : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (x₀ n)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (Real.log (x₀ n) / Real.log (n : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using (tendsto_log_div_div_log_pow 2).inv₀ one_ne_zero
    exact h1.congr fun n ↦ inv_div (Real.log (x₀ n)) (Real.log (n : ℝ))
  have hx₁_inv : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (x₁ n)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (Real.log (x₁ n) / Real.log (n : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa only [x₁, pow_one, inv_one] using (tendsto_log_div_div_log_pow 1).inv₀ one_ne_zero
    exact h1.congr fun n ↦ inv_div (Real.log (x₁ n)) (Real.log (n : ℝ))
  have hhi_lim : Tendsto hiBd atTop (𝓝 1) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop (hlog_nat.const_mul_atTop (Real.exp_pos 1))).add hx₀_inv
  have hlo_lim : Tendsto loBd atTop (𝓝 1) := by
    have heps : Tendsto eps atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_const_nhds.div_atTop hlog_nat).mul (hx₁_inv.pow 2)
    have hdiv := hx₁_inv.div (tendsto_const_nhds.add heps) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [add_zero, div_one] at hdiv
    exact hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℕ),
      hq_rpow.eventually (Iio_mem_nhds one_pos),
      hrpow_top.eventually (eventually_gt_atTop (Real.exp 1))] with n hn3 hq_lt hexp_lt
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hx₁_ge : (n : ℝ) ^ (1 / 2 : ℝ) ≤ x₁ n :=
      (sqrt_le_div_log_sq_of_log_lt hn3 hq_lt).1.trans
        (sqrt_le_div_log_sq_of_log_lt hn3 hq_lt).2
    have hx₁_gt_e : Real.exp 1 < x₁ n := hexp_lt.trans_le hx₁_ge
    have hx₁_gt1 : 1 < x₁ n := (Real.one_lt_exp_iff.mpr one_pos).trans hx₁_gt_e
    have hx₁_pos : 0 < x₁ n := zero_lt_one.trans hx₁_gt1
    have hlogx₁_pos : 0 < Real.log (x₁ n) := Real.log_pos hx₁_gt1
    have heps_nn : 0 ≤ eps n := by dsimp [eps]; positivity
    have hscale_pos : 0 < Real.exp 1 * n / Real.log n := by positivity
    rw [le_div_iff₀ hscale_pos,
      prophetValue_one_eq_integral_survivalFun μ logSqParetoMeasure_Iio_zero
        integrable_id_logSqParetoMeasure hn1]
    let g : ℝ → ℝ := fun x ↦ 1 - (1 - survivalFun μ x) ^ n
    have hg_int_0 : IntegrableOn g (Set.Ioi 0) :=
      integrableOn_one_sub_one_sub_survivalFun_logSqPareto n
    have hlow_int :
        loBd n * (Real.exp 1 * n / Real.log n) =
          ∫ x in Set.Ioi (x₁ n), (Real.exp 1 * n / (1 + eps n)) * (x⁻¹ / Real.log x ^ 2) := by
      rw [integral_const_mul, integral_inv_div_log_sq_Ioi hx₁_gt1]
      dsimp [loBd]
      field_simp [hlogn_pos.ne', hlogx₁_pos.ne', (by positivity : 0 < 1 + eps n).ne']
    rw [hlow_int]
    have hmono_int :
        ∫ x in Set.Ioi (x₁ n), (Real.exp 1 * n / (1 + eps n)) * (x⁻¹ / Real.log x ^ 2) ≤
          ∫ x in Set.Ioi (x₁ n), g x := by
      refine setIntegral_mono_on
        (Integrable.const_mul (integrableOn_inv_div_log_sq_Ioi hx₁_gt1) _)
        (hg_int_0.mono_set (Set.Ioi_subset_Ioi hx₁_pos.le)) measurableSet_Ioi
        fun x (hx : x₁ n < x) ↦ ?_
      have hx_gt_e : Real.exp 1 < x := hx₁_gt_e.trans hx
      have hx0 : 0 < x := hx₁_pos.trans hx
      have hlogx_gt : Real.log (x₁ n) < Real.log x := Real.log_lt_log hx₁_pos hx
      have hp_eq : survivalFun μ x = Real.exp 1 / (x * Real.log x ^ 2) := by
        rw [survivalFun_logSqParetoMeasure,
          ite_eq_right_iff.mpr fun h ↦ absurd hx_gt_e (not_lt.mpr h)]
      have hp_nn : 0 ≤ survivalFun μ x := survivalFun_nonneg μ x
      have hnp_le : n * survivalFun μ x ≤ eps n := by
        rw [hp_eq]
        have hden_le : x₁ n * Real.log (x₁ n) ^ 2 ≤ x * Real.log x ^ 2 :=
          mul_le_mul hx.le (pow_le_pow_left₀ hlogx₁_pos.le hlogx_gt.le 2) (by positivity) hx0.le
        have h1 := div_le_div_of_nonneg_left (Real.exp_pos 1).le
          (by positivity : 0 < x₁ n * Real.log (x₁ n) ^ 2) hden_le
        calc (n : ℝ) * (Real.exp 1 / (x * Real.log x ^ 2))
            ≤ (n : ℝ) * (Real.exp 1 / (x₁ n * Real.log (x₁ n) ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 hn_pos.le
          _ = eps n := by
              dsimp [eps, x₁]; field_simp [hn_pos.ne', hlogn_pos.ne', hlogx₁_pos.ne']
      have h_pow : (1 - survivalFun μ x) ^ n ≤ (1 + n * survivalFun μ x)⁻¹ := by
        have h1 : (1 - survivalFun μ x) ^ n ≤ (Real.exp (-survivalFun μ x)) ^ n :=
          pow_le_pow_left₀ (sub_nonneg.mpr (survivalFun_le_one μ x))
            (by rw [sub_eq_add_neg, add_comm]; exact Real.add_one_le_exp (-survivalFun μ x)) n
        rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg] at h1
        have h2 := Real.add_one_le_exp (n * survivalFun μ x)
        rw [add_comm] at h2
        exact h1.trans (inv_anti₀ (by positivity) h2)
      have h1_sub_ge : (n * survivalFun μ x) / (1 + eps n) ≤ g x := by
        have h_ratio : (n * survivalFun μ x) / (1 + eps n) ≤
            (n * survivalFun μ x) / (1 + n * survivalFun μ x) :=
          div_le_div_of_nonneg_left (mul_nonneg hn_pos.le hp_nn) (by positivity) (by linarith)
        have h_eq : (n * survivalFun μ x) / (1 + n * survivalFun μ x) =
            1 - (1 + n * survivalFun μ x)⁻¹ := by
          field_simp [(by positivity : 0 < 1 + n * survivalFun μ x).ne']; ring
        dsimp [g]; linarith
      refine h1_sub_ge.trans_eq' ?_
      rw [hp_eq]; ring
    refine hmono_int.trans (setIntegral_mono_set hg_int_0 ?_
      (Eventually.of_forall (Set.Ioi_subset_Ioi hx₁_pos.le)))
    filter_upwards with x
    exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (survivalFun_le_one μ x))
      (sub_le_self 1 (survivalFun_nonneg μ x)))
  · filter_upwards [eventually_ge_atTop (3 : ℕ),
      hq_rpow.eventually (Iio_mem_nhds one_pos),
      hrpow_top.eventually (eventually_gt_atTop (Real.exp 1))] with n hn3 hq_lt hexp_lt
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hx₀_ge : (n : ℝ) ^ (1 / 2 : ℝ) ≤ x₀ n := (sqrt_le_div_log_sq_of_log_lt hn3 hq_lt).1
    have hx₀_gt_e : Real.exp 1 < x₀ n := hexp_lt.trans_le hx₀_ge
    have hx₀_gt1 : 1 < x₀ n := (Real.one_lt_exp_iff.mpr one_pos).trans hx₀_gt_e
    have hx₀_pos : 0 < x₀ n := zero_lt_one.trans hx₀_gt1
    have hlogx₀_pos : 0 < Real.log (x₀ n) := Real.log_pos hx₀_gt1
    have hscale_pos : 0 < Real.exp 1 * n / Real.log n := by positivity
    rw [div_le_iff₀ hscale_pos,
      prophetValue_one_eq_integral_survivalFun μ logSqParetoMeasure_Iio_zero
        integrable_id_logSqParetoMeasure hn1]
    let g : ℝ → ℝ := fun x ↦ 1 - (1 - survivalFun μ x) ^ n
    have hg_int_0 : IntegrableOn g (Set.Ioi 0) :=
      integrableOn_one_sub_one_sub_survivalFun_logSqPareto n
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx₀_pos.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_int_0.mono_set Set.Ioc_subset_Ioi_self)
        (hg_int_0.mono_set (Set.Ioi_subset_Ioi hx₀_pos.le))]
    have hI1 : ∫ x in Set.Ioc 0 (x₀ n), g x ≤ x₀ n := by
      have h1 : ∫ x in Set.Ioc 0 (x₀ n), g x ≤ ∫ _ in Set.Ioc 0 (x₀ n), (1 : ℝ) :=
        setIntegral_mono_on (hg_int_0.mono_set Set.Ioc_subset_Ioi_self)
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
          fun x _ ↦ show g x ≤ 1 by
            dsimp [g]; linarith [pow_nonneg (sub_nonneg.mpr (survivalFun_le_one μ x)) n]
      rwa [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hx₀_pos.le,
        sub_zero] at h1
    have hI2 : ∫ x in Set.Ioi (x₀ n), g x ≤ Real.exp 1 * n / Real.log (x₀ n) := by
      have h1 := setIntegral_mono_on (hg_int_0.mono_set (Set.Ioi_subset_Ioi hx₀_pos.le))
        (Integrable.const_mul (integrableOn_inv_div_log_sq_Ioi hx₀_gt1) _) measurableSet_Ioi
        fun x (hx : x₀ n < x) ↦ logSqPareto_one_sub_pow_le n (hx₀_gt_e.trans hx)
      rwa [integral_const_mul, integral_inv_div_log_sq_Ioi hx₀_gt1, ← div_eq_mul_inv] at h1
    calc (∫ x in Set.Ioc 0 (x₀ n), g x) + ∫ x in Set.Ioi (x₀ n), g x
        ≤ x₀ n + Real.exp 1 * n / Real.log (x₀ n) := add_le_add hI1 hI2
      _ = hiBd n * (Real.exp 1 * n / Real.log n) := by
          dsimp [hiBd, x₀]
          field_simp [Real.exp_ne_zero 1, hn_pos.ne', hlogn_pos.ne', hlogx₀_pos.ne']

theorem prophetValue_logSqParetoMeasure_one_ge :
    ∀ᶠ n : ℕ in atTop,
      (3 / 4 : ℝ) * Real.exp 1 * n / Real.log n ≤ prophetValue logSqParetoMeasure n 1 := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    tendsto_prophetValue_logSqParetoMeasure_one.eventually
      (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))] with n hn2 hgt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hscale_pos : 0 < Real.exp 1 * n / Real.log n := by positivity
  have hle := (le_div_iff₀ hscale_pos).mp hgt.le
  have heq : (3 / 4 : ℝ) * Real.exp 1 * n / Real.log n =
      (3 / 4 : ℝ) * (Real.exp 1 * n / Real.log n) := by ring
  linarith

end Papers.arxiv_2602_18756
