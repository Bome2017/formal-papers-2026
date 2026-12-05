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

public import Papers.arxiv_2602_18756.ValueAsymptoticsDP
public import Papers.arxiv_2602_18756.ValueAsymptoticsCE

/-!
# Dynamic-Programming and Certainty-Equivalent Value Asymptotics

Unified extreme-value asymptotics for both the optimal dynamic-programming value `dpValue` and
the certainty-equivalent value `ceValue` across all three extreme-value domains of attraction
(`γ ∈ (0, 1)`, `γ < 0`, and `γ = 0`) without assuming CDF continuity, together with the
deterministic stochastic-approximation counterexample (`lem:det-SA`) and its repairs, the
`uniformMeasure 0 1` (`γ = -1`) counterexample to unguarded `prop:ce-value-gamma-le-0`, and
cross-policy `ceValue / dpValue` ratio limits for `arXiv:2602.18756`.

## Main declarations

- Re-exported deterministic SA convergence and counterexample (`ValueAsymptoticsBasic`):
  `detSACounterSeq`, `det_sa_counterexample`, `tendsto_of_trapped_sa_drift`,
  `tendsto_of_linear_sa`.
- Re-exported DP asymptotics (`ValueAsymptoticsDPBasic`, `ValueAsymptoticsDPWeibull`,
  `ValueAsymptoticsDP`): `tendsto_dpValue_div_evtQuantile_frechet`,
  `tendsto_dpValue_sub_div_weibull`, `tendsto_dpValue_weibull`,
  `tendsto_dpValue_gumbel_second_order`, `tendsto_dpValue_div_gumbel`.
- Re-exported CE asymptotics and counterexample (`ValueAsymptoticsCEBasic`,
  `ValueAsymptoticsCE`): `tendsto_ceValue_div_evtQuantile_frechet`,
  `tendsto_ceValue_sub_div_weibull`, `tendsto_ceValue_weibull`,
  `ceValue_gamma_le_neg_one_counterexample`, `tendsto_ceValue_gumbel_second_order`,
  `tendsto_ceValue_div_gumbel`.
- Cross-policy CE-to-DP asymptotic ratios:
  `Papers.arxiv_2602_18756.tendsto_ceValue_div_dpValue_frechet`,
  `Papers.arxiv_2602_18756.tendsto_ceValue_div_dpValue_weibull`,
  `Papers.arxiv_2602_18756.tendsto_ceValue_div_dpValue_gumbel`.
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability

theorem tendsto_ceValue_div_dpValue_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ceValue μ n k / dpValue μ n k) atTop
      (𝓝 (ceSeq γ k / dpScaleSeq γ k)) := by
  have hce := tendsto_ceValue_div_evtQuantile_frechet μ h0 hγ0 hγ1 hdoa hk
  have hdp := tendsto_dpValue_div_evtQuantile_frechet μ h0 hγ0 hγ1 hdoa hk
  have hdp_pos : 0 < dpScaleSeq γ k := by
    rw [dpScaleSeq_def]
    exact div_pos (dpSeq_pos hγ1 hγ0.ne' hk) (Real.rpow_pos_of_pos (sub_pos.mpr hγ1) γ)
  have hU_pos : ∀ᶠ n : ℕ in atTop, 0 < evtQuantile μ n :=
    ((tendsto_evtQuantile_atTop_of_frechet μ hγ0 hdoa).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (0 : ℝ))
  refine (hce.div hdp hdp_pos.ne').congr' (hU_pos.mono fun n hUn ↦ ?_)
  exact div_div_div_cancel_right₀ hUn.ne' _ _

theorem tendsto_ceValue_div_dpValue_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ceValue μ n k / dpValue μ n k) atTop (𝓝 1) := by
  have hce := tendsto_ceValue_weibull μ h0 hγ hdoa hxStar hk
  have hdp := tendsto_dpValue_weibull μ h0 hγ hdoa hxStar hk
  obtain ⟨x₀, hx₀_pos, hx₀⟩ := exists_rightEndpoint_pos_of_weibull μ h0 hγ hdoa
  have hx_pos : 0 < xStar := (EReal.coe_eq_coe_iff.mp (hxStar.symm.trans hx₀)) ▸ hx₀_pos
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlim_ne : (k : ℝ) * xStar ≠ 0 := (mul_pos hk_pos hx_pos).ne'
  have hdiv := hce.div hdp hlim_ne
  rwa [div_self hlim_ne] at hdiv

theorem tendsto_ceValue_div_dpValue_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ceValue μ n k / dpValue μ n k) atTop (𝓝 1) := by
  have hce := tendsto_ceValue_div_gumbel μ h0 hdoa hk
  have hdp := tendsto_dpValue_div_gumbel μ h0 hdoa hk
  have hU_pos : ∀ᶠ n : ℕ in atTop, 0 < evtQuantile μ n :=
    tendsto_natCast_atTop_atTop.eventually
      (isSlowlyVarying_evtQuantile_gumbel μ h0 hdoa).eventually_pos
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hdiv := hce.div hdp one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' (hU_pos.mono fun n hUn ↦ ?_)
  exact div_div_div_cancel_right₀ (mul_ne_zero hk0 hUn.ne') _ _

end Papers.arxiv_2602_18756
