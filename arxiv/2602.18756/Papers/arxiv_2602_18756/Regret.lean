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

public import Papers.arxiv_2602_18756.Defs
public import Papers.arxiv_2602_18756.GammaExpansion
public import Papers.arxiv_2602_18756.Prophet
public import Papers.arxiv_2602_18756.ValueAsymptotics
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.ReversedWeibull
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Cdf

/-!
# CE-vs-DP Regret Asymptotics, Weibull Refutations, and Pareto Lower Bound

Third-order regret asymptotics comparing the certainty-equivalent (CE) heuristic against the
optimal dynamic program across all three extreme-value regimes (`thm:regret-ce-dp`, repaired for
`γ ∈ [0, 1)` and for the reversed Weibull endpoint gap on `γ ∈ (-1, 0)`), refutations of the
literal negative-index statement (`tendsto_regret_ce_dp_weibull_literal_zero` and explicit
finite-mean witnesses `betaMeasure 1 2` and `uniformMeasure 0 1`), and the `Ω((n / k)^γ)` Pareto
lower bound for growing budgets `k = o(n)` (`prop:regret-ce-dp-pareto`) for `arXiv:2602.18756`.

## Main declarations

- `Papers.arxiv_2602_18756.tendsto_regret_ce_dp_frechet`: Fréchet regret asymptotics and
  divergence (`γ ∈ (0, 1)`).
- `Papers.arxiv_2602_18756.tendsto_regret_ce_dp_gumbel`: Gumbel zero-regret limit at both
  `gumbelScale` and `evtQuantile` scales (`γ = 0`).
- `Papers.arxiv_2602_18756.tendsto_regret_ce_dp_weibull_repaired`: repaired Weibull regret
  asymptotics using the endpoint gap `xStar - evtQuantile μ n` (`γ ∈ (-1, 0)`).
- `Papers.arxiv_2602_18756.tendsto_regret_ce_dp_weibull_literal_zero`: universal zero limit at
  literal scale `k^(-γ) * evtQuantile μ n` for all `γ < 0`.
- `Papers.arxiv_2602_18756.regret_ce_dp_neg_gamma_counterexample`: explicit finite-mean
  counterexamples (`betaMeasure 1 2` at `γ = -1/2` and `uniformMeasure 0 1` at `γ = -1`).
- `Papers.arxiv_2602_18756.regret_ce_dp_pareto`: Pareto lower bound `Ω((n / k_n)^γ)` for
  `k_n = o(n)` (`prop:regret-ce-dp-pareto`).

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2602.18756`):
- Section 4.2: `tendsto_regret_ce_dp_frechet`,
  `tendsto_regret_ce_dp_gumbel`, `tendsto_regret_ce_dp_weibull_repaired`,
  `tendsto_regret_ce_dp_weibull_literal_zero`, `regret_ce_dp_neg_gamma_counterexample`.
- Section 4.2: `regret_ce_dp_pareto`.

## Formalization Notes

Theorem `thm:regret-ce-dp` in `Main.tex` asserts a positive limit `c_γ > 0` for all `γ ≠ 0` under
the quantile scaling `k^(-γ) * F^←(1 - 1/n)`. That literal statement fails for every `γ < 0`
(`tendsto_regret_ce_dp_weibull_literal_zero`, `regret_ce_dp_neg_gamma_counterexample`); the
repaired reversed Weibull scaling on `γ ∈ (-1, 0)` replaces `F^←(1 - 1/n)` by `x* - F^←(1 - 1/n)`
(`tendsto_regret_ce_dp_weibull_repaired`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability

/-! ### 1. Theorem `thm:regret-ce-dp`: Fréchet, Gumbel, Repaired Weibull, and Refutations -/

theorem tendsto_regret_ce_dp_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    ∃ cγ : ℝ, 0 < cγ ∧
      (∀ k : ℕ, 1 ≤ k → ∃ L_k : ℝ,
        Tendsto
          (fun n : ℕ ↦
            (dpValue μ n k - ceValue μ n k) / ((k : ℝ) ^ (-γ) * evtQuantile μ n))
          atTop (𝓝 L_k) ∧
        0 < L_k ∧
        Tendsto (fun n : ℕ ↦ dpValue μ n k - ceValue μ n k) atTop atTop) ∧
      ∃ L : ℕ → ℝ,
        (∀ k : ℕ, 1 ≤ k →
          Tendsto
            (fun n : ℕ ↦
              (dpValue μ n k - ceValue μ n k) / ((k : ℝ) ^ (-γ) * evtQuantile μ n))
            atTop (𝓝 (L k))) ∧
        Tendsto L atTop (𝓝 cγ) := by
  obtain ⟨cγ, hcγ_pos, hcγ_lim⟩ := exists_pos_tendsto_regret_gap hγ
  let L : ℕ → ℝ := fun k ↦ (k : ℝ) ^ γ * (dpScaleSeq γ k - ceSeq γ k)
  have hlim_k : ∀ k : ℕ, 1 ≤ k →
      Tendsto
        (fun n : ℕ ↦
          (dpValue μ n k - ceValue μ n k) / ((k : ℝ) ^ (-γ) * evtQuantile μ n))
        atTop (𝓝 (L k)) ∧
      0 < L k := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hdp := tendsto_dpValue_div_evtQuantile_frechet μ h0 hγ.1 hγ.2 hdoa hk
    have hce := tendsto_ceValue_div_evtQuantile_frechet μ h0 hγ.1 hγ.2 hdoa hk
    have hdiff := (hdp.sub hce).div_const ((k : ℝ) ^ (-γ))
    have hlim_eq : (dpScaleSeq γ k - ceSeq γ k) / (k : ℝ) ^ (-γ) = L k := by
      dsimp [L]
      rw [Real.rpow_neg hk_pos.le, div_inv_eq_mul, mul_comm]
    rw [hlim_eq] at hdiff
    have htend : Tendsto
        (fun n : ℕ ↦
          (dpValue μ n k - ceValue μ n k) / ((k : ℝ) ^ (-γ) * evtQuantile μ n))
        atTop (𝓝 (L k)) := by
      refine hdiff.congr fun n ↦ ?_
      rw [← sub_div, div_div, mul_comm (evtQuantile μ n) ((k : ℝ) ^ (-γ))]
    have hL_pos : 0 < L k :=
      mul_pos (Real.rpow_pos_of_pos hk_pos γ) (sub_pos.mpr (ceSeq_lt_dpScaleSeq hγ hk))
    exact ⟨htend, hL_pos⟩
  have hdiv_k : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n : ℕ ↦ dpValue μ n k - ceValue μ n k) atTop atTop := fun k hk ↦ by
    obtain ⟨htend, hL_pos⟩ := hlim_k k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by exact_mod_cast hk) (-γ)
    have hU_top : Tendsto (fun n : ℕ ↦ (k : ℝ) ^ (-γ) * evtQuantile μ n) atTop atTop :=
      ((tendsto_evtQuantile_atTop_of_frechet μ hγ.1 hdoa).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hk_pos
    have hprod := htend.pos_mul_atTop hL_pos hU_top
    refine hprod.congr' ((hU_top.eventually (eventually_gt_atTop (0 : ℝ))).mono fun n hn ↦ ?_)
    exact div_mul_cancel₀ _ hn.ne'
  exact ⟨cγ, hcγ_pos, fun k hk ↦ ⟨L k, (hlim_k k hk).1, (hlim_k k hk).2, hdiv_k k hk⟩,
    L, fun k hk ↦ (hlim_k k hk).1, hcγ_lim⟩

theorem tendsto_regret_ce_dp_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n : ℕ ↦ (dpValue μ n k - ceValue μ n k) / gumbelScale μ n) atTop (𝓝 0) ∧
      Tendsto
        (fun n : ℕ ↦
          (dpValue μ n k - ceValue μ n k) / ((k : ℝ) ^ (-(0 : ℝ)) * evtQuantile μ n))
        atTop (𝓝 0) := fun k _ ↦ by
  have ha_lim :
      Tendsto (fun n : ℕ ↦ (dpValue μ n k - ceValue μ n k) / gumbelScale μ n)
        atTop (𝓝 0) := by
    have hdiff := (tendsto_dpValue_gumbel_second_order μ h0 hdoa k).sub
      (tendsto_ceValue_gumbel_second_order μ h0 hdoa k)
    rw [sub_self] at hdiff
    refine hdiff.congr fun n ↦ ?_
    rw [← sub_div]
    congr 1
    ring
  have hU_lim :
      Tendsto
        (fun n : ℕ ↦
          (dpValue μ n k - ceValue μ n k) / ((k : ℝ) ^ (-(0 : ℝ)) * evtQuantile μ n))
        atTop (𝓝 0) := by
    have hprod := ha_lim.mul (tendsto_gumbelScale_div_evtQuantile_nat_zero μ h0 hdoa)
    rw [mul_zero] at hprod
    have ha_pos : ∀ᶠ n : ℕ in atTop, 0 < gumbelScale μ n :=
      tendsto_natCast_atTop_atTop.eventually (gumbelScale_eventually_pos μ hdoa)
    refine hprod.congr' (ha_pos.mono fun n han ↦ ?_)
    dsimp only
    rw [neg_zero, Real.rpow_zero, one_mul]
    field_simp [han.ne']
  exact ⟨ha_lim, hU_lim⟩

theorem tendsto_regret_ce_dp_weibull_repaired (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ : γ ∈ Set.Ioo (-1 : ℝ) 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) :
    ∃ cγ : ℝ, 0 < cγ ∧
      ∃ L : ℕ → ℝ,
        (∀ k : ℕ, 1 ≤ k →
          Tendsto
            (fun n : ℕ ↦
              (dpValue μ n k - ceValue μ n k) /
                ((k : ℝ) ^ (-γ) * (xStar - evtQuantile μ n)))
            atTop (𝓝 (L k)) ∧
          0 < L k) ∧
        Tendsto L atTop (𝓝 cγ) ∧
        ∀ k : ℕ, 1 ≤ k → Tendsto (fun n : ℕ ↦ dpValue μ n k - ceValue μ n k) atTop (𝓝 0) := by
  obtain ⟨cγ, hcγ_pos, hcγ_lim⟩ := exists_pos_tendsto_regret_gap_weibull hγ
  let L : ℕ → ℝ := fun k ↦ (k : ℝ) ^ γ * (ceSeq γ k - dpScaleSeq γ k)
  have hlim_k : ∀ k : ℕ, 1 ≤ k →
      Tendsto
        (fun n : ℕ ↦
          (dpValue μ n k - ceValue μ n k) / ((k : ℝ) ^ (-γ) * (xStar - evtQuantile μ n)))
        atTop (𝓝 (L k)) ∧
      0 < L k := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hce := tendsto_ceValue_sub_div_weibull μ h0 hγ.1 hγ.2 hdoa hxStar hk
    have hdp := tendsto_dpValue_sub_div_weibull μ h0 hγ.2 hdoa hxStar hk
    have hdiff := (hce.sub hdp).div_const ((k : ℝ) ^ (-γ))
    have hlim_eq : (ceSeq γ k - dpScaleSeq γ k) / (k : ℝ) ^ (-γ) = L k := by
      dsimp [L]
      rw [Real.rpow_neg hk_pos.le, div_inv_eq_mul, mul_comm]
    rw [hlim_eq] at hdiff
    have htend : Tendsto
        (fun n : ℕ ↦
          (dpValue μ n k - ceValue μ n k) / ((k : ℝ) ^ (-γ) * (xStar - evtQuantile μ n)))
        atTop (𝓝 (L k)) := by
      refine hdiff.congr fun n ↦ ?_
      rw [← sub_div, div_div, mul_comm (xStar - evtQuantile μ n) ((k : ℝ) ^ (-γ))]
      congr 1
      ring
    have hL_pos : 0 < L k :=
      mul_pos (Real.rpow_pos_of_pos hk_pos γ) (sub_pos.mpr (dpScaleSeq_lt_ceSeq_weibull hγ hk))
    exact ⟨htend, hL_pos⟩
  have hzero_k : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n : ℕ ↦ dpValue μ n k - ceValue μ n k) atTop (𝓝 0) := fun k hk ↦ by
    have h1 := (tendsto_dpValue_weibull μ h0 hγ.2 hdoa hxStar hk).sub
      (tendsto_ceValue_weibull μ h0 hγ.2 hdoa hxStar hk)
    rwa [sub_self] at h1
  exact ⟨cγ, hcγ_pos, L, hlim_k, hcγ_lim, hzero_k⟩

theorem tendsto_regret_ce_dp_weibull_literal_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n : ℕ ↦ (dpValue μ n k - ceValue μ n k) / ((k : ℝ) ^ (-γ) * evtQuantile μ n))
      atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar_pos, hxStar⟩ := exists_rightEndpoint_pos_of_weibull μ h0 hγ hdoa
  have hnum : Tendsto (fun n : ℕ ↦ dpValue μ n k - ceValue μ n k) atTop (𝓝 0) := by
    have h1 := (tendsto_dpValue_weibull μ h0 hγ hdoa hxStar hk).sub
      (tendsto_ceValue_weibull μ h0 hγ hdoa hxStar hk)
    rwa [sub_self] at h1
  have hU : Tendsto (fun n : ℕ ↦ evtQuantile μ n) atTop (𝓝 xStar) :=
    EReal.tendsto_coe.mp (hxStar ▸ (tendsto_quantile_one_sub_inv_rightEndpoint μ).congr fun n ↦ by
      rw [evtQuantile_eq_quantile_one_sub_inv])
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by exact_mod_cast hk) (-γ)
  have hden : Tendsto (fun n : ℕ ↦ (k : ℝ) ^ (-γ) * evtQuantile μ n)
      atTop (𝓝 ((k : ℝ) ^ (-γ) * xStar)) := hU.const_mul _
  have hdiv := hnum.div hden (mul_pos hk_pos hxStar_pos).ne'
  rwa [zero_div] at hdiv

private theorem beta_one_two_eq : beta (1 : ℝ) 2 = 1 / 2 := by
  rw [ProbabilityTheory.beta, Real.Gamma_one, Real.Gamma_two,
    show (1 + 2 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, Real.Gamma_two]
  norm_num

private theorem survivalFun_betaMeasure_one_two {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    survivalFun (betaMeasure 1 2) (1 - u) = u ^ 2 := by
  let _ : IsProbabilityMeasure (betaMeasure 1 2) :=
    isProbabilityMeasureBeta zero_lt_one two_pos
  rw [survivalFun_eq_measureReal_Ioi, ← integral_indicator_one measurableSet_Ioi,
    integral_betaMeasure_eq_one_div_beta_smul zero_lt_one two_pos, beta_one_two_eq]
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi (1 - u) = Set.Ioo (1 - u) 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.2⟩, fun h ↦ ⟨⟨(sub_pos.mpr hu.2).trans h.1, h.2⟩, h.1⟩⟩
  have hsmul : (1 / (1 / 2 : ℝ)) •
      ∫ x in Set.Ioo (0 : ℝ) 1, (x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((2 : ℝ) - 1)) •
        (Set.Ioi (1 - u)).indicator (1 : ℝ → ℝ) x =
      2 * ∫ x in Set.Ioo (1 - u) 1, (1 - x) := by
    rw [one_div_div, div_one, smul_eq_mul]
    congr 1
    calc
      ∫ x in Set.Ioo (0 : ℝ) 1, (x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((2 : ℝ) - 1)) •
          (Set.Ioi (1 - u)).indicator (1 : ℝ → ℝ) x
        = ∫ x in Set.Ioo (0 : ℝ) 1, (Set.Ioi (1 - u)).indicator (fun x : ℝ ↦ 1 - x) x := by
          refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
          rw [sub_self, Real.rpow_zero, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
            smul_eq_mul]
          by_cases hxu : 1 - u < x
          · simp [hxu]
          · simp [hxu]
      _ = ∫ x in Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi (1 - u), (1 - x) :=
          setIntegral_indicator measurableSet_Ioi
      _ = ∫ x in Set.Ioo (1 - u) 1, (1 - x) := by rw [hinter]
  rw [hsmul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [hu.1] : 1 - u ≤ 1)]
  have hderiv : ∀ x ∈ Set.uIcc (1 - u) 1,
      HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ 2 / 2) (1 - x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_id' x).const_sub (1 : ℝ)).congr_deriv (by simp)
    have h2 := ((h1.pow 2).neg).div_const 2
    refine h2.congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) (1 - u) 1)]
  ring

theorem regret_ce_dp_neg_gamma_counterexample :
    (let μ := betaMeasure 1 2
    IsProbabilityMeasure μ ∧
    μ (Set.Iio 0) = 0 ∧
    Integrable id μ ∧
    rightEndpoint μ = (1 : EReal) ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1, survivalFun μ (1 - u) = u ^ 2) ∧
    InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 (-1 / 2)) ∧
    (∀ k : ℕ, 1 ≤ k →
      Tendsto
        (fun n : ℕ ↦
          (dpValue μ n k - ceValue μ n k) / ((k : ℝ) ^ (-(-1 / 2 : ℝ)) * evtQuantile μ n))
        atTop (𝓝 0))) ∧
    (let ν := uniformMeasure 0 1
    IsProbabilityMeasure ν ∧
    ν (Set.Iio 0) = 0 ∧
    Integrable id ν ∧
    rightEndpoint ν = (1 : EReal) ∧
    InMaxDomainOfAttraction ν (generalizedExtremeValueMeasure 0 1 (-1)) ∧
    (∀ k : ℕ, 1 ≤ k →
      Tendsto
        (fun n : ℕ ↦
          (dpValue ν n k - ceValue ν n k) / ((k : ℝ) ^ (-(-1 : ℝ)) * evtQuantile ν n))
        atTop (𝓝 0))) := by
  refine ⟨?_, ?_⟩
  · let μ := betaMeasure 1 2
    have hprob : IsProbabilityMeasure μ := isProbabilityMeasureBeta zero_lt_one two_pos
    have h0 : μ (Set.Iio 0) = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr
        ((ae_mem_Ioo_betaMeasure 1 2).mono fun _ hx hlt ↦ hx.1.not_gt hlt)
    have hint : Integrable id μ :=
      (integrable_pow_betaMeasure zero_lt_one two_pos 1).congr (ae_of_all _ fun _ ↦ pow_one _)
    have hxStar : rightEndpoint μ = (1 : EReal) :=
      rightEndpoint_eq_coe_of_cdf
        (Measure.cdf_eq_one_of_ae_le μ ((ae_mem_Icc_betaMeasure 1 2).mono fun _ hx ↦ hx.2))
        fun x hx ↦
          (Measure.cdf_lt_one_iff_of_support_eq_Icc μ
            (support_betaMeasure zero_lt_one two_pos)).mpr hx
    have hsurv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, survivalFun μ (1 - u) = u ^ 2 :=
      fun _ hu ↦ survivalFun_betaMeasure_one_two hu
    have hrv : Asymptotics.IsRegularlyVaryingAtZero (fun u ↦ survivalFun μ (1 - u)) 2 := by
      refine Asymptotics.isRegularlyVaryingAtZero_iff.mpr ⟨?_, fun c hc ↦ ?_⟩
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
        rw [hsurv u hu]
        exact sq_pos_of_pos hu.1
      · have hcu : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioo (0 : ℝ) (min 1 c⁻¹) :=
          Ioo_mem_nhdsGT (lt_min zero_lt_one (inv_pos.mpr hc))
        refine tendsto_const_nhds.congr' (hcu.mono fun u hu ↦ ?_)
        have hu1 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
        have hcu1 : c * u ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨mul_pos hc hu.1,
            (mul_lt_mul_of_pos_left (hu.2.trans_le (min_le_right _ _)) hc).trans_eq
              (mul_inv_cancel₀ hc.ne')⟩
        dsimp only
        rw [hsurv (c * u) hcu1, hsurv u hu1, Real.rpow_two, mul_pow,
          mul_div_cancel_right₀ _ (sq_pos_of_pos hu.1).ne']
    have hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 (-1 / 2)) := by
      have h1 :=
        (inMaxDomainOfAttraction_reversedWeibullMeasure_iff_generalizedExtremeValueMeasure
          μ two_pos zero_lt_one 0).mp
          ((inMaxDomainOfAttraction_reversedWeibullMeasure_iff_isRegularlyVaryingAtZero
            μ two_pos).mpr ⟨1, hxStar, hrv⟩)
      simpa [neg_div] using h1
    have hlim : ∀ k : ℕ, 1 ≤ k →
        Tendsto
          (fun n : ℕ ↦
            (dpValue μ n k - ceValue μ n k) / ((k : ℝ) ^ (-(-1 / 2 : ℝ)) * evtQuantile μ n))
          atTop (𝓝 0) :=
      fun _ hk ↦ tendsto_regret_ce_dp_weibull_literal_zero μ h0 (by norm_num) hdoa hk
    exact ⟨hprob, h0, hint, hxStar, hsurv, hdoa, hlim⟩
  · let ν := uniformMeasure 0 1
    have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure zero_lt_one
    have h0 : ν (Set.Iio 0) = 0 := by
      simpa [ν] using uniformMeasure_Iio zero_lt_one (zero_le_one : (0 : ℝ) ≤ 1)
    have hxStar : rightEndpoint ν = (1 : EReal) := rightEndpoint_uniformMeasure zero_lt_one
    have hint : Integrable id ν :=
      integrable_id_of_measure_Iio_zero_of_rightEndpoint_coe ν h0 hxStar
    have hdoa : InMaxDomainOfAttraction ν (generalizedExtremeValueMeasure 0 1 (-1)) := by
      have h1 :=
        (inMaxDomainOfAttraction_reversedWeibullMeasure_iff_generalizedExtremeValueMeasure
          ν one_pos zero_lt_one 0).mp (inMaxDomainOfAttraction_uniformMeasure zero_lt_one)
      simpa using h1
    have hlim : ∀ k : ℕ, 1 ≤ k →
        Tendsto
          (fun n : ℕ ↦
            (dpValue ν n k - ceValue ν n k) / ((k : ℝ) ^ (-(-1 : ℝ)) * evtQuantile ν n))
          atTop (𝓝 0) :=
      fun _ hk ↦ tendsto_regret_ce_dp_weibull_literal_zero ν h0 (by norm_num) hdoa hk
    exact ⟨hprob, h0, hint, hxStar, hdoa, hlim⟩

/-! ### 2. Proposition `prop:regret-ce-dp-pareto`: `Ω((n / k)^γ)` Pareto Lower Bound -/

private theorem evtQuantile_paretoMeasure {α : ℝ} (hα : 0 < α) {t : ℕ} (ht : 2 ≤ t) :
    evtQuantile (paretoMeasure 1 α) t = (t : ℝ) ^ α⁻¹ := by
  let μ := paretoMeasure 1 α
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have ht1 : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht1
  have hp0 : 0 < 1 - 1 / (t : ℝ) := sub_pos.mpr ((div_lt_one ht0).mpr ht1)
  have hp1 : 1 - 1 / (t : ℝ) < 1 := sub_lt_self 1 (one_div_pos.mpr ht0)
  have ht_ge1 : 1 ≤ (t : ℝ) ^ α⁻¹ := Real.one_le_rpow ht1.le (inv_pos.mpr hα).le
  have hcdf_eq : cdf μ ((t : ℝ) ^ α⁻¹) = 1 - 1 / (t : ℝ) := by
    rw [cdf_paretoMeasure_eq zero_lt_one hα,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht_ge1)),
      one_div, Real.inv_rpow (zero_le_one.trans ht_ge1),
      ← Real.rpow_neg (zero_le_one.trans ht_ge1),
      ← Real.rpow_mul ht0.le, mul_neg, inv_mul_cancel₀ hα.ne', Real.rpow_neg_one, one_div]
  have hle : evtQuantile μ t ≤ (t : ℝ) ^ α⁻¹ := by
    rw [evtQuantile_def]
    exact (Measure.quantile_le_iff μ hp0 hp1).mpr hcdf_eq.symm.le
  have hq_ge1 : 1 ≤ evtQuantile μ t := by
    rw [evtQuantile_def]
    exact Set.ordConnected_Ici.quantile_mem (ae_paretoMeasure_mem_Ici 1 α) hp0 hp1
  have hcdf_q : 1 - 1 / (t : ℝ) ≤ cdf μ (evtQuantile μ t) := by
    rw [evtQuantile_def]
    exact Measure.le_cdf_quantile μ hp1
  change evtQuantile μ t = (t : ℝ) ^ α⁻¹
  refine le_antisymm hle ?_
  by_contra! hlt
  have hcdf_lt : cdf μ (evtQuantile μ t) < cdf μ ((t : ℝ) ^ α⁻¹) := by
    rw [cdf_paretoMeasure_eq zero_lt_one hα, cdf_paretoMeasure_eq zero_lt_one hα,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hq_ge1)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht_ge1))]
    have hq_pos : 0 < evtQuantile μ t := zero_lt_one.trans_le hq_ge1
    have h1 : (1 / ((t : ℝ) ^ α⁻¹)) ^ α < (1 / evtQuantile μ t) ^ α :=
      Real.rpow_lt_rpow (one_div_nonneg.mpr (zero_le_one.trans ht_ge1))
        (one_div_lt_one_div_of_lt hq_pos hlt) hα
    linarith
  linarith

private theorem pareto_ceThreshold_probs {α : ℝ} (hα : 0 < α) {t j : ℕ}
    (hj : 1 ≤ j) (hjt : j < t) :
    let μ := paretoMeasure 1 α
    μ.real (Set.Ici (ceThreshold μ t j)) = (j : ℝ) / (t : ℝ) ∧
      μ.real (Set.Iio (ceThreshold μ t j)) = 1 - (j : ℝ) / (t : ℝ) := by
  dsimp only
  let μ := paretoMeasure 1 α
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hac : μ ≪ volume := by
    rw [show μ = paretoMeasure 1 α by rfl, paretoMeasure_eq_withDensity_ofReal]
    exact withDensity_absolutelyContinuous volume _
  have hna : NullSingletonClass μ := ⟨fun x ↦ hac (measure_singleton x)⟩
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  have hp0 : 0 < 1 - (j : ℝ) / (t : ℝ) :=
    sub_pos.mpr ((div_lt_one ht_pos).mpr (by exact_mod_cast hjt))
  have hp1 : 1 - (j : ℝ) / (t : ℝ) < 1 := sub_lt_self 1 (div_pos hj_pos ht_pos)
  let q := ceThreshold μ t j
  have hcdf_q : cdf μ q = 1 - (j : ℝ) / (t : ℝ) := by
    dsimp [q]
    rw [ceThreshold_def]
    exact Measure.cdf_quantile_of_noAtoms μ hp0 hp1
  have hsing : μ.real {q} = 0 := by simp [Measure.real, measure_singleton]
  have hIci : μ.real (Set.Ici q) = (j : ℝ) / (t : ℝ) := by
    have hsplit : Set.Ici q = Set.Ioi q ∪ {q} := by ext x; simp [le_iff_lt_or_eq, eq_comm]
    have hdisj : Disjoint (Set.Ioi q) {q} :=
      Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ ne_of_gt hx1 (Set.mem_singleton_iff.mp hx2)
    rw [hsplit, measureReal_union hdisj (measurableSet_singleton q), hsing, add_zero,
      Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_q]
    ring
  have hIio : μ.real (Set.Iio q) = 1 - (j : ℝ) / (t : ℝ) := by
    have hdisj : Disjoint (Set.Ici q) (Set.Iio q) :=
      Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx1 hx2
    have hunion : Set.Ici q ∪ Set.Iio q = Set.univ := by ext x; simp
    have hpart : μ.real (Set.Ici q) + μ.real (Set.Iio q) = 1 := by
      rw [← measureReal_union hdisj measurableSet_Iio, hunion, probReal_univ]
    linarith
  exact ⟨hIci, hIio⟩

private theorem convexOn_rpow_neg_Ioi {γ : ℝ} (hγ : 0 < γ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun p : ℝ ↦ p ^ (-γ)) := by
  have hcont : ContinuousOn (fun p : ℝ ↦ p ^ (-γ)) (Set.Ioi (0 : ℝ)) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.ne'
  have hf1 : ∀ x ∈ interior (Set.Ioi (0 : ℝ)),
      HasDerivWithinAt (fun p : ℝ ↦ p ^ (-γ)) ((-γ) * x ^ (-γ - 1))
        (interior (Set.Ioi (0 : ℝ))) x := fun x hx ↦ by
    rw [interior_Ioi] at hx
    exact (((hasDerivAt_id' x).rpow_const (Or.inl hx.ne')).congr_deriv (by ring)).hasDerivWithinAt
  have hf2 : ∀ x ∈ interior (Set.Ioi (0 : ℝ)),
      HasDerivWithinAt (fun p : ℝ ↦ (-γ) * p ^ (-γ - 1))
        ((-γ) * ((-γ - 1) * x ^ (-γ - 1 - 1))) (interior (Set.Ioi (0 : ℝ))) x := fun x hx ↦ by
    rw [interior_Ioi] at hx
    exact ((((hasDerivAt_id' x).rpow_const (Or.inl hx.ne')).const_mul (-γ)).congr_deriv
      (by ring)).hasDerivWithinAt
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (0 : ℝ)) hcont hf1 hf2 fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hx0 : 0 < x := hx
  rw [show (-γ) * ((-γ - 1) * x ^ (-γ - 1 - 1)) = γ * (γ + 1) * x ^ (-γ - 1 - 1) by ring]
  positivity

theorem regret_ce_dp_pareto {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ) ∧
      Integrable id μ ∧
      ∃ c > 0, ∀ (k : ℕ → ℕ), (∀ n, 1 ≤ k n) →
        Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) →
        ∃ N : ℕ, ∀ n ≥ N,
          c * ((n : ℝ) / (k n : ℝ)) ^ γ ≤ dpValue μ n (k n) - ceValue μ n (k n) := by
  let α : ℝ := 1 / γ
  have hα : 0 < α := one_div_pos.mpr hγ.1
  have hα1 : 1 < α := one_lt_one_div hγ.1 hγ.2
  let μ := paretoMeasure 1 α
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have h0 : μ (Set.Iio 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      ((ae_paretoMeasure_mem_Ici 1 α).mono fun _ hx hlt ↦ (zero_lt_one.trans_le hx).not_gt hlt)
  have hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ) := by
    have h1 := (inMaxDomainOfAttraction_frechetMeasure_iff_generalizedExtremeValueMeasure
      μ hα zero_lt_one 0).mp (inMaxDomainOfAttraction_paretoMeasure zero_lt_one hα)
    simpa [α] using h1
  have hint : Integrable id μ := (integrable_id_paretoMeasure_iff zero_lt_one hα).mpr hα1
  let Δ : ℕ → ℕ → ℝ := fun t j ↦ dpValue μ t j - ceValue μ t j
  have hΔ_nn : ∀ t j : ℕ, 0 ≤ Δ t j := fun t j ↦ sub_nonneg.mpr (ceValue_le_dpValue μ hint t j)
  have hstep : ∀ t j : ℕ, 1 ≤ j → j < t →
      ((j : ℝ) / (t : ℝ)) * Δ (t - 1) (j - 1) +
        (1 - (j : ℝ) / (t : ℝ)) * Δ (t - 1) j ≤ Δ t j := fun t j hj hjt ↦ by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Nat.succ_sub_one, Nat.succ_sub_one]
    let q := ceThreshold μ (t' + 1) (j' + 1)
    have hdp := dpStepObj_le_dpValue_step μ hint (dpValue μ t' (j' + 1)) (dpValue μ t' j') q
    rw [dpStepObj_def, ← dpValue_succ_succ] at hdp
    have hce := ceValue_succ_succ μ t' j'
    dsimp only at hce
    obtain ⟨hIci, hIio⟩ := pareto_ceThreshold_probs hα hj hjt
    have hsub : μ.real (Set.Ici q) * Δ t' j' + μ.real (Set.Iio q) * Δ t' (j' + 1) ≤
        Δ (t' + 1) (j' + 1) := by
      dsimp [Δ, q] at hdp hce ⊢
      linarith
    rwa [hIci, hIio] at hsub
  have h1_lim : Tendsto (fun t : ℕ ↦ Δ t 1 / (t : ℝ) ^ γ) atTop
      (𝓝 (dpScaleSeq γ 1 - ceSeq γ 1)) := by
    have hdiff := (tendsto_dpValue_div_evtQuantile_frechet μ h0 hγ.1 hγ.2 hdoa le_rfl).sub
      (tendsto_ceValue_div_evtQuantile_frechet μ h0 hγ.1 hγ.2 hdoa le_rfl)
    refine hdiff.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun t ht ↦ ?_)
    have hqt : evtQuantile μ t = (t : ℝ) ^ γ := by
      dsimp [μ]
      rw [evtQuantile_paretoMeasure hα ht]
      simp [α]
    dsimp [Δ]
    rw [hqt, ← sub_div]
  let c₁ : ℝ := (dpScaleSeq γ 1 - ceSeq γ 1) / 2
  have hc₁ : 0 < c₁ := half_pos (sub_pos.mpr (ceSeq_lt_dpScaleSeq hγ le_rfl))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (h1_lim.eventually (Ioi_mem_nhds
    (half_lt_self (sub_pos.mpr (ceSeq_lt_dpScaleSeq hγ le_rfl)))))
  let T : ℕ := max T₀ 1
  have hT1 : 1 ≤ T := le_max_right _ _
  have hbase : ∀ t : ℕ, T ≤ t → c₁ * (t : ℝ) ^ γ ≤ Δ t 1 := fun t ht ↦ by
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast (hT1.trans ht)
    have hpow_pos : 0 < (t : ℝ) ^ γ := Real.rpow_pos_of_pos ht_pos γ
    exact (le_div_iff₀ hpow_pos).mp (hT₀ t ((le_max_left _ _).trans ht)).le
  let φ : ℝ → ℝ := fun p ↦ max (p ^ (-γ) - (T : ℝ) ^ γ) 0
  have hφ_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) φ :=
    ((convexOn_rpow_neg_Ioi hγ.1).sub (concaveOn_const ((T : ℝ) ^ γ)
      (convex_Ioi (0 : ℝ)))).sup (convexOn_const 0 (convex_Ioi (0 : ℝ)))
  have h_ind : ∀ t j : ℕ, 1 ≤ j → j ≤ t → c₁ * φ ((j : ℝ) / (t : ℝ)) ≤ Δ t j := by
    intro t
    induction t with
    | zero => intro j hj hjt; omega
    | succ t ih =>
        intro j hj hjt
        rcases eq_or_lt_of_le hjt with rfl | hjt_lt
        · have hdiv1 : (((t + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) = 1 := div_self (by positivity)
          have hTγ : (1 : ℝ) ≤ (T : ℝ) ^ γ :=
            Real.one_le_rpow (by exact_mod_cast hT1) hγ.1.le
          have hφ1 : φ 1 = 0 := by
            dsimp [φ]
            rw [Real.one_rpow]
            exact max_eq_right (by linarith)
          rw [hdiv1, hφ1, mul_zero]
          exact hΔ_nn (t + 1) (t + 1)
        · rcases eq_or_lt_of_le hj with rfl | hj2
          · have ht_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
            have hpow_eq : ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)) ^ (-γ) = ((t + 1 : ℕ) : ℝ) ^ γ := by
              rw [one_div, Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le, neg_neg]
            rcases lt_or_ge (t + 1) T with htT | htT
            · have hle : ((t + 1 : ℕ) : ℝ) ^ γ ≤ (T : ℝ) ^ γ :=
                Real.rpow_le_rpow ht_pos.le (by exact_mod_cast htT.le) hγ.1.le
              have hφ0 : φ (((1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) = 0 := by
                dsimp [φ]
                rw [Nat.cast_one, hpow_eq]
                exact max_eq_right (by linarith)
              rw [hφ0, mul_zero]
              exact hΔ_nn (t + 1) 1
            · have hφ_le : φ (((1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤ ((t + 1 : ℕ) : ℝ) ^ γ := by
                dsimp [φ]
                rw [Nat.cast_one, hpow_eq]
                exact max_le (by linarith [Real.rpow_nonneg (Nat.cast_nonneg T) γ])
                  (Real.rpow_pos_of_pos ht_pos γ).le
              exact (mul_le_mul_of_nonneg_left hφ_le hc₁.le).trans (hbase (t + 1) htT)
          · have ht1 : 1 ≤ t := by omega
            have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
            have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
            let w₁ : ℝ := (j : ℝ) / ((t + 1 : ℕ) : ℝ)
            let w₀ : ℝ := 1 - w₁
            have hw₁ : 0 ≤ w₁ := by positivity
            have hw₀ : 0 ≤ w₀ := sub_nonneg.mpr ((div_le_one ht1_pos).mpr (by exact_mod_cast hjt))
            have hw_sum : w₁ + w₀ = 1 := by dsimp [w₀]; ring
            let p₁ : ℝ := ((j - 1 : ℕ) : ℝ) / (t : ℝ)
            let p₀ : ℝ := (j : ℝ) / (t : ℝ)
            have hp₁_pos : 0 < p₁ := div_pos (by exact_mod_cast (by omega : 0 < j - 1)) ht_pos
            have hp₀_pos : 0 < p₀ := div_pos (by exact_mod_cast hj) ht_pos
            have hp_comb : w₁ * p₁ + w₀ * p₀ = (j : ℝ) / ((t + 1 : ℕ) : ℝ) := by
              have hj_sub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
              dsimp [w₁, w₀, p₁, p₀]
              rw [hj_sub]
              push_cast
              field_simp [ht_pos.ne', (by positivity : (t : ℝ) + 1 ≠ 0)]
              ring
            have hconv : φ ((j : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤ w₁ * φ p₁ + w₀ * φ p₀ := by
              rw [← hp_comb]
              simpa only [smul_eq_mul] using hφ_conv.2 hp₁_pos hp₀_pos hw₁ hw₀ hw_sum
            have ih₁ := ih (j - 1) (by omega) (by omega)
            have ih₀ := ih j hj (by omega)
            calc c₁ * φ ((j : ℝ) / ((t + 1 : ℕ) : ℝ))
                ≤ c₁ * (w₁ * φ p₁ + w₀ * φ p₀) := mul_le_mul_of_nonneg_left hconv hc₁.le
              _ = w₁ * (c₁ * φ p₁) + w₀ * (c₁ * φ p₀) := by ring
              _ ≤ w₁ * Δ t (j - 1) + w₀ * Δ t j :=
                  add_le_add (mul_le_mul_of_nonneg_left ih₁ hw₁)
                    (mul_le_mul_of_nonneg_left ih₀ hw₀)
              _ ≤ Δ (t + 1) j := by
                  simpa [w₁, w₀, p₁, p₀] using hstep (t + 1) j hj hjt_lt
  refine ⟨μ, hprob, h0, hdoa, hint, c₁ / 2, half_pos hc₁, fun k hk1 hk_lim ↦ ?_⟩
  have hpow_lim : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ)) ^ γ) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ γ) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hγ.1.le).continuousAt
    have h : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ)) ^ γ) atTop (𝓝 ((0 : ℝ) ^ γ)) :=
      hcont.tendsto.comp hk_lim
    rwa [Real.zero_rpow hγ.1.ne'] at h
  have hTγ_pos : 0 < (T : ℝ) ^ γ := Real.rpow_pos_of_pos (by exact_mod_cast hT1) γ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_ge_atTop (1 : ℕ) |>.and
    ((hk_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (hpow_lim.eventually (Iio_mem_nhds (by positivity : 0 < (2 * (T : ℝ) ^ γ)⁻¹)))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hkn_lt, hpow_lt⟩ := hN n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hk_pos : (0 : ℝ) < k n := by exact_mod_cast hk1 n
  have hkn_le : k n ≤ n := by
    have : (k n : ℝ) / (n : ℝ) ≤ 1 := hkn_lt.le.trans (by norm_num)
    exact_mod_cast (div_le_one hn_pos).mp this
  have h_inv_pow : ((n : ℝ) / (k n : ℝ)) ^ γ = ((k n : ℝ) / (n : ℝ)) ^ (-γ) := by
    rw [Real.rpow_neg (div_nonneg hk_pos.le hn_pos.le),
      ← Real.inv_rpow (div_nonneg hk_pos.le hn_pos.le), inv_div]
  have hTγ_le : (T : ℝ) ^ γ ≤ (1 / 2 : ℝ) * ((n : ℝ) / (k n : ℝ)) ^ γ := by
    have hq_pos : 0 < ((k n : ℝ) / (n : ℝ)) ^ γ :=
      Real.rpow_pos_of_pos (div_pos hk_pos hn_pos) γ
    have h1 : 2 * (T : ℝ) ^ γ ≤ (((k n : ℝ) / (n : ℝ)) ^ γ)⁻¹ :=
      (le_inv_comm₀ hq_pos (by positivity : 0 < 2 * (T : ℝ) ^ γ)).mp hpow_lt.le
    rw [← Real.rpow_neg (div_nonneg hk_pos.le hn_pos.le), ← h_inv_pow] at h1
    linarith
  have hφ_ge : (1 / 2 : ℝ) * ((n : ℝ) / (k n : ℝ)) ^ γ ≤ φ ((k n : ℝ) / (n : ℝ)) := by
    dsimp [φ]
    rw [← h_inv_pow]
    exact le_max_of_le_left (by linarith)
  calc (c₁ / 2) * ((n : ℝ) / (k n : ℝ)) ^ γ
      = c₁ * ((1 / 2 : ℝ) * ((n : ℝ) / (k n : ℝ)) ^ γ) := by ring
    _ ≤ c₁ * φ ((k n : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hφ_ge hc₁.le
    _ ≤ Δ n (k n) := h_ind n (k n) (hk1 n) hkn_le

end Papers.arxiv_2602_18756
